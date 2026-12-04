/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Upper-Triangular Iwahori Matrix Orders

For a commutative ring `R`, an integer `d : ℕ`, and an ideal `r : Ideal R`, this module defines
the upper-triangular Iwahori order
`iwahoriSubalgebra R d r ⊆ Matrix (Fin d) (Fin d) R` consisting of matrices whose strictly
subdiagonal entries lie in `r`, and proves its structural properties:

* Finiteness over Noetherian `R` (`iwahoriSubalgebra_finite`).
* Canonical center isomorphism `R ≃ Subring.center (iwahoriSubalgebra R d r)` when `1 ≤ d`
  (`bijective_algebraMap_center_iwahoriSubalgebra`).
* Residual diagonal quotient `(k ⊗[R] iwahoriSubalgebra R d r) ↠ (Fin c → k)` and
  non-simplicity when `2 ≤ d` and `r ≤ ker (algebraMap R k)`
  (`exists_surjective_iwahoriResidualHom`, `not_isSimpleRing_iwahoriResidual`).
* Explicit matrix splitting `Lx ⊗[R] iwahoriSubalgebra R d r ≃ₐ[Lx] Matrix (Fin d) (Fin d) Lx`
  for every field specialization `Algebra R Lx` with `¬ r ≤ RingHom.ker (algebraMap R Lx)`
  (`iwahoriBaseChangeAlgEquiv`).

## Main declarations
* `PadicLanglands.iwahoriSubalgebra`
* `PadicLanglands.iwahoriSubalgebra_finite`
* `PadicLanglands.bijective_algebraMap_center_iwahoriSubalgebra`
* `PadicLanglands.exists_surjective_iwahoriResidualHom`
* `PadicLanglands.not_isSimpleRing_iwahoriResidual`
* `PadicLanglands.iwahoriBaseChangeAlgEquiv`
-/

@[expose] public section

open scoped TensorProduct

namespace PadicLanglands

section IwahoriDefinition

variable (R : Type*) [CommRing R] (d : ℕ) (r : Ideal R)

/-- The upper-triangular Iwahori `R`-subalgebra of `Matrix (Fin d) (Fin d) R` consisting of
matrices whose strictly subdiagonal entries `(i, j)` with `j < i` lie in `r`. -/
def iwahoriSubalgebra : Subalgebra R (Matrix (Fin d) (Fin d) R) where
  carrier := {M : Matrix (Fin d) (Fin d) R | ∀ i j : Fin d, j < i → M i j ∈ r}
  mul_mem' {A B} hA hB i j hji := by
    rw [Matrix.mul_apply]
    refine r.sum_mem fun k _ ↦ ?_
    by_cases hki : k < i
    · exact r.mul_mem_right _ (hA i k hki)
    · exact r.mul_mem_left _ (hB k j (lt_of_lt_of_le hji (not_lt.mp hki)))
  one_mem' i j hji := by
    rw [Matrix.one_apply_ne (ne_of_gt hji)]
    exact r.zero_mem
  add_mem' {A B} hA hB i j hji := r.add_mem (hA i j hji) (hB i j hji)
  zero_mem' i j _ := r.zero_mem
  algebraMap_mem' a i j hji := by
    change Matrix.diagonal (fun _ : Fin d ↦ a) i j ∈ r
    rw [Matrix.diagonal_apply_ne _ (ne_of_gt hji)]
    exact r.zero_mem

variable {R d r}

/-- Membership characterization for `iwahoriSubalgebra`. -/
@[simp, grind =]
lemma mem_iwahoriSubalgebra_iff {M : Matrix (Fin d) (Fin d) R} :
    M ∈ iwahoriSubalgebra R d r ↔ ∀ i j : Fin d, j < i → M i j ∈ r :=
  Iff.rfl

/-- Upper-triangular and diagonal matrix units lie in `iwahoriSubalgebra R d r`. -/
lemma single_mem_iwahoriSubalgebra_of_le {i j : Fin d} (hij : i ≤ j) (a : R) :
    Matrix.single i j a ∈ iwahoriSubalgebra R d r := by
  intro i' j' hj'i'
  rw [Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact absurd hj'i' (not_lt.mpr hij)
  · exact r.zero_mem

/-- Matrix units with entry in `r` lie in `iwahoriSubalgebra R d r`. -/
lemma single_mem_iwahoriSubalgebra_of_mem (i j : Fin d) {a : R} (ha : a ∈ r) :
    Matrix.single i j a ∈ iwahoriSubalgebra R d r := by
  intro i' j' _
  rw [Matrix.single_apply]
  split_ifs
  · exact ha
  · exact r.zero_mem

/-- Diagonal matrices always lie in `iwahoriSubalgebra R d r`. -/
lemma diagonal_mem_iwahoriSubalgebra (a : Fin d → R) :
    Matrix.diagonal a ∈ iwahoriSubalgebra R d r := by
  intro i j hji
  rw [Matrix.diagonal_apply_ne _ (ne_of_gt hji)]
  exact r.zero_mem

end IwahoriDefinition

section FinitenessAndCenter

variable {R : Type*} [CommRing R] {d : ℕ} {r : Ideal R}

/-- Over a Noetherian ring `R`, `iwahoriSubalgebra R d r` is finitely generated as an `R`-module. -/
theorem iwahoriSubalgebra_finite [IsNoetherianRing R] :
    Module.Finite R (iwahoriSubalgebra R d r) := by
  have hnoeth : IsNoetherian R (Matrix (Fin d) (Fin d) R) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  exact Module.Finite.iff_fg.mpr
    (IsNoetherian.noetherian (iwahoriSubalgebra R d r).toSubmodule)

/-- For `1 ≤ d`, the structure map `R → Subring.center (iwahoriSubalgebra R d r)` is bijective. -/
theorem bijective_algebraMap_center_iwahoriSubalgebra (hd : 1 ≤ d) :
    Function.Bijective (fun a : R ↦
      (⟨algebraMap R (iwahoriSubalgebra R d r) a,
        Subring.mem_center_iff.mpr fun y ↦ (Algebra.commutes a y).symm⟩ :
        Subring.center (iwahoriSubalgebra R d r))) := by
  let i0 : Fin d := ⟨0, hd⟩
  constructor
  · intro a b hab
    have hval := congrArg (fun z : Subring.center (iwahoriSubalgebra R d r) ↦ z.1.1 i0 i0) hab
    simpa [Algebra.algebraMap_eq_smul_one] using hval
  · rintro ⟨M, hM⟩
    refine ⟨M.1 i0 i0, Subtype.ext (Subtype.ext ?_)⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      have h0le : i0 ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.1)
      let u : iwahoriSubalgebra R d r :=
        ⟨Matrix.single i0 i (1 : R), single_mem_iwahoriSubalgebra_of_le h0le 1⟩
      have hcomm : u * M = M * u := Subring.mem_center_iff.mp hM u
      have hentry := congrArg (fun Z : iwahoriSubalgebra R d r ↦ Z.1 i0 i) hcomm
      have hlhs : (u * M).1 i0 i = M.1 i i := by
        change (Matrix.single i0 i (1 : R) * M.1) i0 i = M.1 i i
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          rw [Matrix.single_apply]
          split_ifs with h
          · exact absurd h.2.symm hki
          · exact zero_mul _
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hrhs : (M * u).1 i0 i = M.1 i0 i0 := by
        change (M.1 * Matrix.single i0 i (1 : R)) i0 i = M.1 i0 i0
        rw [Matrix.mul_apply, Finset.sum_eq_single i0]
        · simp
        · intro k _ hki0
          rw [Matrix.single_apply]
          split_ifs with h
          · exact absurd h.1.symm hki0
          · exact mul_zero _
        · intro hi0; exact absurd (Finset.mem_univ i0) hi0
      rw [hlhs, hrhs] at hentry
      simpa [Algebra.algebraMap_eq_smul_one] using hentry.symm
    · let ei : iwahoriSubalgebra R d r :=
        ⟨Matrix.single j j (1 : R), single_mem_iwahoriSubalgebra_of_le le_rfl 1⟩
      have hcomm : ei * M = M * ei := Subring.mem_center_iff.mp hM ei
      have hentry := congrArg (fun Z : iwahoriSubalgebra R d r ↦ Z.1 i j) hcomm
      have hlhs : (ei * M).1 i j = 0 := by
        change (Matrix.single j j (1 : R) * M.1) i j = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.single_apply]
        split_ifs with h
        · exact absurd h.1.symm hij
        · exact zero_mul _
      have hrhs : (M * ei).1 i j = M.1 i j := by
        change (M.1 * Matrix.single j j (1 : R)) i j = M.1 i j
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          rw [Matrix.single_apply]
          split_ifs with h
          · exact absurd h.1.symm hkj
          · exact mul_zero _
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hlhs, hrhs] at hentry
      simpa [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij] using hentry

end FinitenessAndCenter

section ResidualFiber

variable {R k : Type*} [CommRing R] [Field k] [Algebra R k] {d : ℕ} {r : Ideal R}

/-- Diagonal `R`-algebra homomorphism `iwahoriSubalgebra R d r →ₐ[R] (Fin d → k)` when
`r ≤ RingHom.ker (algebraMap R k)`. -/
def iwahoriDiagAlgHom (hr : r ≤ RingHom.ker (algebraMap R k)) :
    iwahoriSubalgebra R d r →ₐ[R] (Fin d → k) where
  toFun M i := algebraMap R k (M.1 i i)
  map_one' := by ext i; simp
  map_mul' A B := by
    ext i
    change algebraMap R k ((A.1 * B.1) i i) =
      algebraMap R k (A.1 i i) * algebraMap R k (B.1 i i)
    rw [Matrix.mul_apply, map_sum, Finset.sum_eq_single i]
    · rw [map_mul]
    · intro j _ hji
      rw [map_mul]
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have h0 : algebraMap R k (A.1 i j) = 0 := hr (A.2 i j hlt)
        rw [h0, zero_mul]
      · have h0 : algebraMap R k (B.1 j i) = 0 := hr (B.2 j i hgt)
        rw [h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_zero' := by ext i; simp
  map_add' A B := by ext i; exact map_add (algebraMap R k) (A.1 i i) (B.1 i i)
  commutes' a := by
    ext i
    change algebraMap R k (algebraMap R (Matrix (Fin d) (Fin d) R) a i i) = algebraMap R k a
    simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `iwahoriDiagAlgHom`. -/
@[simp]
lemma iwahoriDiagAlgHom_apply (hr : r ≤ RingHom.ker (algebraMap R k))
    (M : iwahoriSubalgebra R d r) (i : Fin d) :
    iwahoriDiagAlgHom (k := k) hr M i = algebraMap R k (M.1 i i) :=
  rfl

/-- Base-changed `k`-algebra map `(k ⊗[R] iwahoriSubalgebra R d r) →ₐ[k] (Fin d → k)`. -/
noncomputable def iwahoriResidualDiagHom (hr : r ≤ RingHom.ker (algebraMap R k)) :
    (k ⊗[R] iwahoriSubalgebra R d r) →ₐ[k] (Fin d → k) :=
  Algebra.TensorProduct.lift (Algebra.ofId k (Fin d → k)) (iwahoriDiagAlgHom (d := d) hr)
    (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of `iwahoriResidualDiagHom` on pure tensors. -/
@[simp]
lemma iwahoriResidualDiagHom_tmul (hr : r ≤ RingHom.ker (algebraMap R k))
    (x : k) (M : iwahoriSubalgebra R d r) (i : Fin d) :
    iwahoriResidualDiagHom (k := k) hr (x ⊗ₜ[R] M) i = x * algebraMap R k (M.1 i i) := by
  change (Algebra.ofId k (Fin d → k) x * iwahoriDiagAlgHom (d := d) hr M) i =
    x * algebraMap R k (M.1 i i)
  rfl

/-- If `algebraMap R k` is surjective and vanishes on `r`, then `iwahoriResidualDiagHom` is
surjective onto `Fin d → k`. -/
theorem surjective_iwahoriResidualDiagHom (hsurj : Function.Surjective (algebraMap R k))
    (hr : r ≤ RingHom.ker (algebraMap R k)) :
    Function.Surjective (iwahoriResidualDiagHom (k := k) (d := d) hr) := by
  intro f
  choose a ha using fun i : Fin d ↦ hsurj (f i)
  refine ⟨(1 : k) ⊗ₜ[R] ⟨Matrix.diagonal a, diagonal_mem_iwahoriSubalgebra a⟩, ?_⟩
  ext i
  rw [iwahoriResidualDiagHom_tmul, one_mul]
  change algebraMap R k (Matrix.diagonal a i i) = f i
  rw [Matrix.diagonal_apply_eq, ha i]

/-- For `c ≤ d` and surjective `algebraMap R k` vanishing on `r`, the residual fiber
`k ⊗[R] iwahoriSubalgebra R d r` surjects onto `Fin c → k` as a `k`-algebra. -/
theorem exists_surjective_iwahoriResidualHom (hsurj : Function.Surjective (algebraMap R k))
    (hr : r ≤ RingHom.ker (algebraMap R k)) {c : ℕ} (hcd : c ≤ d) :
    ∃ q : (k ⊗[R] iwahoriSubalgebra R d r) →ₐ[k] (Fin c → k), Function.Surjective q := by
  let proj : (Fin d → k) →ₐ[k] (Fin c → k) :=
    { toFun := fun f i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 hcd⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hproj : Function.Surjective proj := by
    intro g
    refine ⟨fun j ↦ if h : j.1 < c then g ⟨j.1, h⟩ else 0, ?_⟩
    ext i
    change (if h : i.1 < c then g ⟨i.1, h⟩ else 0) = g i
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  exact ⟨proj.comp (iwahoriResidualDiagHom (d := d) hr),
    hproj.comp (surjective_iwahoriResidualDiagHom (d := d) hsurj hr)⟩

/-- For `2 ≤ d`, the residual fiber `k ⊗[R] iwahoriSubalgebra R d r` is not a simple ring when
`r ≤ RingHom.ker (algebraMap R k)`. -/
theorem not_isSimpleRing_iwahoriResidual (hr : r ≤ RingHom.ker (algebraMap R k))
    (hd : 2 ≤ d) :
    ¬ IsSimpleRing (k ⊗[R] iwahoriSubalgebra R d r) := by
  intro hsimp
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let ev0 : (k ⊗[R] iwahoriSubalgebra R d r) →+* k :=
    (Pi.evalRingHom (fun _ : Fin d ↦ k) i0).comp (iwahoriResidualDiagHom (d := d) hr).toRingHom
  let x : k ⊗[R] iwahoriSubalgebra R d r :=
    (1 : k) ⊗ₜ[R] ⟨Matrix.single i1 i1 (1 : R), single_mem_iwahoriSubalgebra_of_le le_rfl 1⟩
  have hx0 : ev0 x = 0 := by
    change iwahoriResidualDiagHom (d := d) hr x i0 = 0
    rw [iwahoriResidualDiagHom_tmul]
    change 1 * algebraMap R k (Matrix.single i1 i1 (1 : R) i0 i0) = 0
    rw [Matrix.single_apply]
    split_ifs with h
    · exact absurd h.1.symm hne
    · simp
  have hxne : x ≠ 0 := by
    intro hx
    have h1 := congrArg (fun z ↦ iwahoriResidualDiagHom (d := d) hr z i1) hx
    rw [iwahoriResidualDiagHom_tmul, map_zero, Pi.zero_apply] at h1
    change 1 * algebraMap R k (Matrix.single i1 i1 (1 : R) i1 i1) = 0 at h1
    simp at h1
  have hinj : Function.Injective ev0 := ev0.injective
  exact hxne (hinj (hx0.trans (map_zero ev0).symm))

end ResidualFiber

section BaseChangeFiber

variable {R Lx : Type*} [CommRing R] [Field Lx] [Algebra R Lx] {d : ℕ} {r : Ideal R}

lemma matrix_eq_sum_single (M : Matrix (Fin d) (Fin d) R) :
    M = ∑ i : Fin d, ∑ j : Fin d, Matrix.single i j (M i j) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      rw [Matrix.single_apply]
      split_ifs with h
      · exact absurd h.2 hjb
      · rfl
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.single_apply]
    split_ifs with h
    · exact absurd h.1 hia
    · rfl
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- For every field specialization `Algebra R Lx` with `¬ r ≤ RingHom.ker (algebraMap R Lx)`, the
base change `Lx ⊗[R] iwahoriSubalgebra R d r` is `Lx`-isomorphic to
`Matrix (Fin d) (Fin d) Lx`. -/
noncomputable def iwahoriBaseChangeAlgEquiv (hnr : ¬ r ≤ RingHom.ker (algebraMap R Lx)) :
    (Lx ⊗[R] iwahoriSubalgebra R d r) ≃ₐ[Lx] Matrix (Fin d) (Fin d) Lx := by
  have hex : ∃ c ∈ r, algebraMap R Lx c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnr fun x hx ↦ hall x hx
  let c0 : R := hex.choose
  have hc0_mem : c0 ∈ r := hex.choose_spec.1
  have hc0_ne : algebraMap R Lx c0 ≠ 0 := hex.choose_spec.2
  let mapMat : iwahoriSubalgebra R d r →ₐ[R] Matrix (Fin d) (Fin d) Lx :=
    { toFun := fun M ↦ M.1.map (algebraMap R Lx)
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := fun A B ↦ by
        ext i j
        change algebraMap R Lx ((A.1 * B.1) i j) =
          (A.1.map (algebraMap R Lx) * B.1.map (algebraMap R Lx)) i j
        simp [Matrix.mul_apply, map_sum, map_mul]
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; exact map_add (algebraMap R Lx) (A.1 i j) (B.1 i j)
      commutes' := fun a ↦ by
        ext i j
        change algebraMap R Lx (Matrix.diagonal (fun _ : Fin d ↦ a) i j) =
          Matrix.diagonal (fun _ : Fin d ↦ algebraMap R Lx a) i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij] }
  let phi : (Lx ⊗[R] iwahoriSubalgebra R d r) →ₐ[Lx] Matrix (Fin d) (Fin d) Lx :=
    Algebra.TensorProduct.lift (Algebra.ofId Lx (Matrix (Fin d) (Fin d) Lx)) mapMat
      (fun a M ↦ Algebra.commutes a (mapMat M))
  have hphi_tmul : ∀ (a : Lx) (M : iwahoriSubalgebra R d r),
      phi (a ⊗ₜ[R] M) = a • M.1.map (algebraMap R Lx) := fun a M ↦ by
    change algebraMap Lx (Matrix (Fin d) (Fin d) Lx) a * mapMat M = a • M.1.map (algebraMap R Lx)
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  let E : Fin d → Fin d → (Lx ⊗[R] iwahoriSubalgebra R d r) := fun i j ↦
    if hij : i ≤ j then
      (1 : Lx) ⊗ₜ[R] ⟨Matrix.single i j (1 : R), single_mem_iwahoriSubalgebra_of_le hij 1⟩
    else
      (algebraMap R Lx c0)⁻¹ ⊗ₜ[R]
        ⟨Matrix.single i j c0, single_mem_iwahoriSubalgebra_of_mem i j hc0_mem⟩
  have hphiE : ∀ i j : Fin d, phi (E i j) = Matrix.single i j (1 : Lx) := fun i j ↦ by
    by_cases hij : i ≤ j
    · simp only [E, hij, ↓reduceDIte, hphi_tmul, one_smul]
      ext a b
      rw [Matrix.map_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs <;> simp
    · simp only [E, hij, ↓reduceDIte, hphi_tmul]
      ext a b
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Matrix.single_apply, Matrix.single_apply]
      split_ifs <;> simp [inv_mul_cancel₀ hc0_ne]
  let psi : Matrix (Fin d) (Fin d) Lx →ₗ[Lx] (Lx ⊗[R] iwahoriSubalgebra R d r) :=
    { toFun := fun N ↦ ∑ i : Fin d, ∑ j : Fin d, N i j • E i j
      map_add' := fun N1 N2 ↦ by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a N ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hright : Function.RightInverse psi phi := fun N ↦ by
    simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hphiE]
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        rw [Matrix.smul_apply, Matrix.single_apply]
        split_ifs with h
        · exact absurd h.2 hjb
        · exact smul_zero _
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.smul_apply, Matrix.single_apply]
      split_ifs with h
      · exact absurd h.1 hia
      · exact smul_zero _
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hleft : Function.LeftInverse psi phi := by
    have hlin : (psi.comp phi.toLinearMap).restrictScalars R =
        (LinearMap.id : (Lx ⊗[R] iwahoriSubalgebra R d r) →ₗ[Lx] _).restrictScalars R := by
      refine TensorProduct.ext' fun a M ↦ ?_
      change psi (phi (a ⊗ₜ[R] M)) = a ⊗ₜ[R] M
      rw [hphi_tmul, map_smul]
      have hdecomp : M = ∑ i : Fin d, ∑ j : Fin d,
          (⟨Matrix.single i j (M.1 i j), by
            by_cases hij : i ≤ j
            · exact single_mem_iwahoriSubalgebra_of_le hij (M.1 i j)
            · exact single_mem_iwahoriSubalgebra_of_mem i j (M.2 i j (not_le.mp hij))⟩ :
            iwahoriSubalgebra R d r) := by
        apply Subtype.ext
        simpa [map_sum] using matrix_eq_sum_single M.1
      have hbase : psi (M.1.map (algebraMap R Lx)) = (1 : Lx) ⊗ₜ[R] M := by
        conv_rhs => rw [hdecomp]
        simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i ≤ j
        · simp only [E, hij, ↓reduceDIte]
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hsmul : algebraMap R Lx (M.1 i j) = M.1 i j • (1 : Lx) := by
            rw [Algebra.smul_def, mul_one]
          rw [hsmul, TensorProduct.smul_tmul]
          congr 1
          apply Subtype.ext
          ext p q
          change M.1 i j * Matrix.single i j (1 : R) p q = Matrix.single i j (M.1 i j) p q
          rw [Matrix.single_apply, Matrix.single_apply]
          split_ifs <;> simp
        · simp only [E, hij, ↓reduceDIte]
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          have hsmul1 : algebraMap R Lx (M.1 i j) * (algebraMap R Lx c0)⁻¹ =
              M.1 i j • (algebraMap R Lx c0)⁻¹ := (Algebra.smul_def _ _).symm
          rw [hsmul1, TensorProduct.smul_tmul]
          have hcomm :
              M.1 i j • (⟨Matrix.single i j c0,
                single_mem_iwahoriSubalgebra_of_mem i j hc0_mem⟩ : iwahoriSubalgebra R d r) =
              c0 • (⟨Matrix.single i j (M.1 i j),
                single_mem_iwahoriSubalgebra_of_mem i j (M.2 i j (not_le.mp hij))⟩ :
                iwahoriSubalgebra R d r) := by
            apply Subtype.ext
            ext p q
            change M.1 i j * Matrix.single i j c0 p q = c0 * Matrix.single i j (M.1 i j) p q
            rw [Matrix.single_apply, Matrix.single_apply]
            split_ifs <;> simp [mul_comm]
          rw [hcomm, ← TensorProduct.smul_tmul]
          have hinv : c0 • (algebraMap R Lx c0)⁻¹ = (1 : Lx) := by
            rw [Algebra.smul_def, mul_inv_cancel₀ hc0_ne]
          rw [hinv]
      rw [hbase, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    intro x
    exact LinearMap.congr_fun hlin x
  exact AlgEquiv.ofBijective phi ⟨hleft.injective, hright.surjective⟩

end BaseChangeFiber

end PadicLanglands
