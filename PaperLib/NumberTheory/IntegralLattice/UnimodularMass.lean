/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.NumberTheory.IntegralLattice.Mass

import TauCeti.Data.Int.SumSquares
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.WeylGroup
import TauCeti.NumberTheory.IntegralLattice.UnimodularGenus

/-!
# Hyperoctahedral Automorphism Groups and Odd Unimodular Masses up to Rank Nine

This module determines the hyperoctahedral (`O(I_ι)`, `SO(I_ι)`), norm-`1`-complement orthogonal
sum (`O(I_ι ⊕ N)`), checkerboard (`O(D_n)` for `5 ≤ n`), and spinor (`O(D_n⁺)` for `8 ∣ n`,
`8 < n`) automorphism groups together with the complete genus class sets, class numbers, and
exact genus masses and proper masses of all odd unimodular positive definite genera of rank
`n ≤ 9`. All declarations live in `namespace PaperLib.IntegralLattice` and are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.IntegralLattice.unitLatticeSignedIsometry`,
  `PaperLib.IntegralLattice.unitLatticeSignedEquiv`: signed coordinate permutations as
  self-isometries of `I_ι`, giving `(ι → ℤˣ) × Equiv.Perm ι ≃ Isometry (unitLattice ι) _`.
* `PaperLib.IntegralLattice.orthogonalSumUnitLatticeAutMulEquiv`: canonical group isomorphism
  `O(I_ι) × O(N) ≃* O(I_ι ⊕ N)` when `N` is positive definite with `N.vectorsOfNorm 1 = ∅`.
* `PaperLib.IntegralLattice.checkerboardSignedIsometry`,
  `PaperLib.IntegralLattice.checkerboardSignedEquiv`: signed-permutation parameterization of
  `O(D_n)` for `5 ≤ n`.
* `PaperLib.IntegralLattice.IsEvenSignTuple`,
  `PaperLib.IntegralLattice.checkerboardPlusSignedIsometry`,
  `PaperLib.IntegralLattice.checkerboardPlusSignedEquiv`: even-product sign tuples and
  signed-permutation parameterization of `O(D_n⁺)` for `8 ∣ n`, `8 < n`.

## Main results

* `PaperLib.IntegralLattice.mem_vectorsOfNorm_one_unitLattice_iff`,
  `PaperLib.IntegralLattice.card_isometry_unitLattice`,
  `PaperLib.IntegralLattice.card_isometry_unitLattice_fin`,
  `PaperLib.IntegralLattice.index_specialOrthogonalGroup_unitLattice`,
  `PaperLib.IntegralLattice.card_specialOrthogonalGroup_unitLattice`: norm-`1` shell of `I_ι`
  and orders of `O(I_ι)` and `SO(I_ι)`.
* `PaperLib.IntegralLattice.card_isometry_unitLattice_orthogonalSum`,
  `PaperLib.IntegralLattice.card_isometry_unitLattice_one_orthogonalSum_typeE₈RootLattice`:
  automorphism order `|O(I_ι ⊕ N)| = 2 ^ #ι * (#ι)! * |O(N)|` and `|O(I₁ ⊕ E₈)| = 1393459200`.
* `PaperLib.IntegralLattice.card_isometry_checkerboardLattice`,
  `PaperLib.IntegralLattice.signedEquiv_mem_checkerboardPlusLattice_carrier_iff`,
  `PaperLib.IntegralLattice.card_isometry_checkerboardPlusLattice`: `|O(D_n)| = 2 ^ n * n!`
  (`5 ≤ n`) and `|O(D_n⁺)| = 2 ^ (n - 1) * n!` (`8 ∣ n`, `8 < n`).
* `PaperLib.IntegralLattice.IsPosDef.nonempty_isometry_unitLattice_of_not_isEven`,
  `PaperLib.IntegralLattice.genusClasses_unitLattice_of_le_eight`,
  `PaperLib.IntegralLattice.classNumber_unitLattice_of_le_eight`,
  `PaperLib.IntegralLattice.properClassNumber_unitLattice_of_le_eight`,
  `PaperLib.IntegralLattice.mass_unitLattice_of_le_eight`,
  `PaperLib.IntegralLattice.properMass_unitLattice_of_le_eight`: odd unimodular classification,
  class number `1`, and exact masses for `n ≤ 8`.
* `PaperLib.IntegralLattice.not_isEven_of_isPosDef_of_isUnimodular_of_finrank_eq_nine`,
  `PaperLib.IntegralLattice.sameGenus_unitLattice_nine`,
  `PaperLib.IntegralLattice.nonempty_isometry_of_isPosDef_of_isUnimodular_of_finrank_eq_nine`,
  `PaperLib.IntegralLattice.isEmpty_isometry_unitLattice_nine_orthogonalSum_typeE₈RootLattice`,
  `PaperLib.IntegralLattice.classNumber_unitLattice_nine`,
  `PaperLib.IntegralLattice.properClassNumber_unitLattice_nine`,
  `PaperLib.IntegralLattice.mass_unitLattice_nine`,
  `PaperLib.IntegralLattice.properMass_unitLattice_nine`: rank-`9` unimodular classification
  (`I₉` and `I₁ ⊕ E₈`), class number `2`, and `m(I₉) = 17 / 2786918400`,
  `m⁺(I₉) = 17 / 1393459200`.

## References

* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 4--6*][bourbaki1968] (2002), Elements of
  Mathematics (Berlin), Ch. IV, §2 and Ch. VI, Plates II, IV, VII, ISBN 3-540-42650-7, MR1890629.
* M. Kneser, *Klassenzahlen definiter quadratischer Formen* (1957), Archiv der Mathematik 8,
  241--250, Sections 1--3.
* [J.-P. Serre, *A Course in Arithmetic*][serre1973] (1973), Graduate Texts in Mathematics 7, Ch. V,
  Sections 2--3, MR344216.
* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula* (1988),
  Proceedings of the Royal Society of London. Series A 419, 259--285, Sections 2--3 and 6.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups* (1999), Grundlehren der
  mathematischen Wissenschaften 290, Ch. 4 (§4.7--4.8) and Ch. 16.
-/

public section

open Module TauCeti TauCeti.IntegralLattice

namespace PaperLib.IntegralLattice

/-! ### Signed coordinate permutations on `ℚ^ι` and hyperoctahedral automorphisms of `I_ι` -/

private theorem two_pow_eq_pred_mul_two {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 ^ (m - 1) * 2 := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]

private theorem signedEquiv_symm_eq {ι : Type*} (u : ι → ℤˣ) (σ : Equiv.Perm ι) :
    (signedEquiv (R := ℚ) u σ).symm = signedEquiv (fun j ↦ (u (σ.symm j))⁻¹) σ.symm := by
  refine LinearEquiv.ext fun y ↦ (signedEquiv (R := ℚ) u σ).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  ext j; simp only [signedEquiv_apply, Equiv.symm_symm]
  rcases Int.units_eq_one_or (u (σ.symm j)) with hu | hu <;> simp [hu]

private theorem signedEquiv_single_rat {ι : Type*} [DecidableEq ι] (u : ι → ℤˣ)
    (σ : Equiv.Perm ι) (i : ι) :
    signedEquiv (R := ℚ) u σ (Pi.single i 1) = (u i : ℤ) • (Pi.single (σ i) 1 : ι → ℚ) := by
  ext j; rw [signedEquiv_apply]
  rcases eq_or_ne j (σ i) with rfl | hj
  · simp
  · simp [hj, show σ.symm j ≠ i from fun h ↦ hj (by rw [← h, σ.apply_symm_apply])]

private theorem signedEquiv_injective_of_single_eq {ι : Type*} [DecidableEq ι]
    {u₁ u₂ : ι → ℤˣ} {σ₁ σ₂ : Equiv.Perm ι}
    (h : ∀ i, (u₁ i : ℤ) • (Pi.single (σ₁ i) 1 : ι → ℚ) =
      (u₂ i : ℤ) • (Pi.single (σ₂ i) 1 : ι → ℚ)) : (u₁, σ₁) = (u₂, σ₂) := by
  have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ by
    by_contra hne
    have hev := congrFun (h i) (σ₁ i)
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, zsmul_eq_mul,
      mul_one, mul_zero] at hev
    exact (u₁ i).ne_zero (Int.cast_eq_zero.mp hev)
  subst hσ
  refine Prod.ext (funext fun i ↦ Units.ext <| Int.cast_injective (α := ℚ) ?_) rfl
  simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun (h i) (σ₁ i)

private noncomputable def isometryOfRestrict {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : IntegralLattice V} (e : Isometry L L) (hform : L.form = M.form)
    (hm : ∀ x ∈ M.carrier, e x ∈ M.carrier) (hm' : ∀ x ∈ M.carrier, e.symm x ∈ M.carrier) :
    Isometry M M where
  toIsometryEquiv :=
    { toLinearEquiv := e
      map_app' x y := by
        rw [LinearEquiv.toFun_eq_coe, Isometry.coe_toLinearEquiv, ← hform]; exact e.map_app x y }
  map_carrier := le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx)
    fun y hy ↦ ⟨e.symm y, hm' y hy, e.apply_symm_apply y⟩

private noncomputable def signedIsometryOfMem {ι : Type*} [Fintype ι] {L : IntegralLattice (ι → ℚ)}
    (hf : ∀ x y, L.form x y = ∑ i, x i * y i) (u : ι → ℤˣ) (σ : Equiv.Perm ι)
    (hm : ∀ x ∈ L.carrier, signedEquiv u σ x ∈ L.carrier)
    (hm' : ∀ x ∈ L.carrier, signedEquiv (fun j ↦ (u (σ.symm j))⁻¹) σ.symm x ∈ L.carrier) :
    Isometry L L where
  toIsometryEquiv :=
    { toLinearEquiv := signedEquiv u σ
      map_app' x y := by
        simpa only [hf, dotProduct, LinearEquiv.toFun_eq_coe] using
          dotProduct_signedEquiv (R := ℚ) u σ x y }
  map_carrier := le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx) fun y hy ↦
    ⟨(signedEquiv (R := ℚ) u σ).symm y, signedEquiv_symm_eq u σ ▸ hm' y hy, by simp⟩

/-- A vector in `unitLattice ι` has norm `1` if and only if all coordinates except a single index
`i` vanish and its `i`-th coordinate equals `(u : ℤ)` for some sign `u : ℤˣ` (`± e_i`). -/
theorem mem_vectorsOfNorm_one_unitLattice_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : unitLattice ι) :
    x ∈ (unitLattice ι).vectorsOfNorm 1 ↔
      ∃ (i : ι) (u : ℤˣ), (x : ι → ℚ) = (u : ℤ) • (Pi.single i (1 : ℚ) : ι → ℚ) := by
  rw [mem_vectorsOfNorm, unitLattice_norm_apply]
  refine ⟨fun hx ↦ ?_, fun ⟨i, u, hx⟩ ↦ ?_⟩
  · choose z hz using (mem_unitLattice_carrier_iff ι x).mp x.2
    have hsum : ∑ i, z i ^ 2 = 1 := by
      have hcast : ((∑ i, z i ^ 2 : ℤ) : ℚ) = 1 := by push_cast; simpa [← hz] using hx
      exact_mod_cast hcast
    obtain ⟨i, hi | hi⟩ := sum_sq_eq_one_iff.mp hsum
    · refine ⟨i, 1, funext fun j ↦ ?_⟩
      rw [← hz j, hi]; rcases eq_or_ne j i with rfl | hj <;> simp [*]
    · refine ⟨i, -1, funext fun j ↦ ?_⟩
      rw [← hz j, hi]; rcases eq_or_ne j i with rfl | hj <;> simp [*]
  · rw [hx, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj]]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem signedEquiv_mem_unitLattice_carrier {ι : Type*} [Fintype ι] (u : ι → ℤˣ)
    (σ : Equiv.Perm ι) {x : ι → ℚ} (hx : x ∈ (unitLattice ι).carrier) :
    signedEquiv u σ x ∈ (unitLattice ι).carrier :=
  (mem_unitLattice_carrier_iff _ _).mpr fun j ↦
    let ⟨z, hz⟩ := (mem_unitLattice_carrier_iff _ _).mp hx (σ.symm j)
    ⟨(u (σ.symm j) : ℤ) * z, by simp [← hz]⟩

/-- The signed coordinate permutation attached to `u : ι → ℤˣ` and `σ : Equiv.Perm ι`, bundled
as a self-isometry of the standard unit lattice `unitLattice ι`. -/
noncomputable def unitLatticeSignedIsometry {ι : Type*} [Fintype ι] (u : ι → ℤˣ)
    (σ : Equiv.Perm ι) : Isometry (unitLattice ι) (unitLattice ι) :=
  signedIsometryOfMem (unitLattice_form_apply ι) u σ
    (fun _ hx ↦ signedEquiv_mem_unitLattice_carrier u σ hx)
    fun _ hy ↦ signedEquiv_mem_unitLattice_carrier _ _ hy

/-- The underlying rational linear equivalence of `unitLatticeSignedIsometry u σ` is
`signedEquiv u σ`. -/
theorem unitLatticeSignedIsometry_def {ι : Type*} [Fintype ι] (u : ι → ℤˣ) (σ : Equiv.Perm ι) :
    (unitLatticeSignedIsometry u σ : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ)) = signedEquiv u σ := (rfl)

/-- Evaluation of `unitLatticeSignedIsometry u σ` on `x` yields `signedEquiv u σ x`. -/
@[simp, grind =] theorem unitLatticeSignedIsometry_apply {ι : Type*} [Fintype ι]
    (u : ι → ℤˣ) (σ : Equiv.Perm ι) (x : ι → ℚ) :
    unitLatticeSignedIsometry u σ x = signedEquiv u σ x := (rfl)

private theorem bijective_unitLatticeSignedIsometry {ι : Type*} [Fintype ι] :
    Function.Bijective (fun p : (ι → ℤˣ) × Equiv.Perm ι ↦ unitLatticeSignedIsometry p.1 p.2) := by
  classical
  refine ⟨fun ⟨u₁, σ₁⟩ ⟨u₂, σ₂⟩ h ↦ signedEquiv_injective_of_single_eq fun i ↦ by
    simpa only [unitLatticeSignedIsometry_apply, signedEquiv_single_rat] using
      congrArg (fun f : Isometry (unitLattice ι) (unitLattice ι) ↦ f (Pi.single i 1)) h, fun e ↦ ?_⟩
  have hex (i : ι) : ∃ (j : ι) (u : ℤˣ),
      e (Pi.single i (1 : ℚ)) = (u : ℤ) • (Pi.single j (1 : ℚ) : ι → ℚ) := by
    have hmem : e.carrierEquiv (unitLatticeBasis ι i) ∈ (unitLattice ι).vectorsOfNorm 1 := by
      rw [Isometry.carrierEquiv_mem_vectorsOfNorm_iff, mem_vectorsOfNorm_one_unitLattice_iff]
      exact ⟨i, 1, by simp [Pi.basisFun_apply]⟩
    obtain ⟨j, u, hju⟩ := (mem_vectorsOfNorm_one_unitLattice_iff _).mp hmem
    exact ⟨j, u, by simpa [Pi.basisFun_apply] using hju⟩
  choose f u hfu using hex
  have hfinj : Function.Injective f := fun i₁ i₂ hf ↦ by
    by_contra hne
    have hpair := e.map_app (Pi.single i₁ (1 : ℚ)) (Pi.single i₂ (1 : ℚ))
    rw [hfu i₁, hfu i₂, hf, unitLattice_form_apply, unitLattice_form_apply,
      Finset.sum_eq_single_of_mem (f i₂) (Finset.mem_univ _) fun k _ hk ↦ by simp [hk],
      Finset.sum_eq_zero fun k _ ↦ by
        rcases eq_or_ne k i₁ with rfl | hk₁
        · simp [Ne.symm hne]
        · simp [hk₁]] at hpair
    simp only [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one] at hpair
    exact (mul_eq_zero.mp hpair).elim (fun h0 ↦ (u i₁).ne_zero (Int.cast_eq_zero.mp h0))
      fun h0 ↦ (u i₂).ne_zero (Int.cast_eq_zero.mp h0)
  let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨(u, σ), Isometry.ext fun x ↦ ?_⟩
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℚ) : ι → ℚ) := funext fun j ↦ by simp [Pi.single_apply]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, map_smul, hfu i, unitLatticeSignedIsometry_apply, signedEquiv_single_rat]; rfl

/-- Canonical equivalence `(ι → ℤˣ) × Equiv.Perm ι ≃ Isometry (unitLattice ι) (unitLattice ι)`. -/
noncomputable def unitLatticeSignedEquiv (ι : Type*) [Fintype ι] :
    (ι → ℤˣ) × Equiv.Perm ι ≃ Isometry (unitLattice ι) (unitLattice ι) :=
  Equiv.ofBijective (fun p ↦ unitLatticeSignedIsometry p.1 p.2) bijective_unitLatticeSignedIsometry

/-- Forward evaluation of `unitLatticeSignedEquiv ι` on `(u, σ)`. -/
@[simp] theorem unitLatticeSignedEquiv_apply {ι : Type*} [Fintype ι]
    (p : (ι → ℤˣ) × Equiv.Perm ι) :
    unitLatticeSignedEquiv ι p = unitLatticeSignedIsometry p.1 p.2 := (rfl)

/-- Left-inverse formula for `(unitLatticeSignedEquiv ι).symm` on `unitLatticeSignedIsometry`. -/
@[simp] theorem unitLatticeSignedEquiv_symm_apply {ι : Type*} [Fintype ι] (u : ι → ℤˣ)
    (σ : Equiv.Perm ι) :
    (unitLatticeSignedEquiv ι).symm (unitLatticeSignedIsometry u σ) = (u, σ) :=
  (unitLatticeSignedEquiv ι).symm_apply_apply (u, σ)

/-- Right-inverse formula recovering `e` from `(unitLatticeSignedEquiv ι).symm e`. -/
@[simp] theorem unitLatticeSignedIsometry_unitLatticeSignedEquiv_symm {ι : Type*} [Fintype ι]
    (e : Isometry (unitLattice ι) (unitLattice ι)) :
    unitLatticeSignedIsometry ((unitLatticeSignedEquiv ι).symm e).1
      ((unitLatticeSignedEquiv ι).symm e).2 = e :=
  (unitLatticeSignedEquiv ι).apply_symm_apply e

/-- The hyperoctahedral group `O(I_ι)` has order `2 ^ Fintype.card ι * (Fintype.card ι)!`. -/
theorem card_isometry_unitLattice (ι : Type*) [Fintype ι] :
    Nat.card (Isometry (unitLattice ι) (unitLattice ι)) =
      2 ^ Fintype.card ι * (Fintype.card ι).factorial := by
  classical
  rw [← Nat.card_congr (unitLatticeSignedEquiv ι), Nat.card_prod, Nat.card_pi,
    Nat.card_eq_fintype_card (α := Equiv.Perm ι), Fintype.card_perm]
  simp [Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The automorphism group of the rank-`n` standard unit lattice `I_n` has order `2 ^ n * n!`. -/
theorem card_isometry_unitLattice_fin (n : ℕ) :
    Nat.card (Isometry (unitLattice (Fin n)) (unitLattice (Fin n))) = 2 ^ n * n.factorial := by
  rw [card_isometry_unitLattice, Fintype.card_fin]

/-- On any nonempty index type `ι`, `SO(I_ι)` has index `2` in `O(I_ι)`, witnessed by a
single-coordinate sign flip of determinant `-1`. -/
theorem index_specialOrthogonalGroup_unitLattice (ι : Type*) [Fintype ι] [Nonempty ι] :
    (specialOrthogonalGroup (unitLattice ι)).index = 2 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e := unitLatticeSignedIsometry (Function.update 1 i (-1)) (Equiv.refl ι)
  refine (index_specialOrthogonalGroup_eq_two_iff _).mpr ⟨e, Units.ext ?_⟩
  rw [Isometry.coe_det, Units.val_neg, Units.val_one]
  have hmat : LinearMap.toMatrix (unitLatticeBasis ι) (unitLatticeBasis ι)
      (e.carrierEquiv : unitLattice ι →ₗ[ℤ] unitLattice ι) =
      Matrix.diagonal (Function.update (1 : ι → ℤ) i (-1)) := by
    ext j k
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, LinearEquiv.coe_coe]
    have hvec : e.carrierEquiv (unitLatticeBasis ι k) =
        (Function.update (1 : ι → ℤˣ) i (-1) k : ℤ) • unitLatticeBasis ι k := Subtype.ext <| by
      simp [e, Isometry.coe_carrierEquiv_apply, Pi.basisFun_apply, signedEquiv_single_rat]
    rw [hvec, map_zsmul, Basis.repr_self, Finsupp.smul_single, zsmul_eq_mul, mul_one,
      Finsupp.single_apply]
    rcases eq_or_ne k j with rfl | hkj
    · rcases eq_or_ne k i with rfl | hki <;> simp [*]
    · simp [hkj, Ne.symm hkj]
  rw [← LinearMap.det_toMatrix (unitLatticeBasis ι), hmat, Matrix.det_diagonal,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj]]
  simp

/-- For nonempty `ι`, `SO(I_ι)` has order `2 ^ (Fintype.card ι - 1) * (Fintype.card ι)!`. -/
theorem card_specialOrthogonalGroup_unitLattice (ι : Type*) [Fintype ι] [Nonempty ι] :
    Nat.card (specialOrthogonalGroup (unitLattice ι)) =
      2 ^ (Fintype.card ι - 1) * (Fintype.card ι).factorial := by
  have hmul := (specialOrthogonalGroup (unitLattice ι)).card_mul_index
  rw [index_specialOrthogonalGroup_unitLattice, card_isometry_unitLattice] at hmul
  have hpow := two_pow_eq_pred_mul_two (Fintype.card_pos (α := ι))
  have hrhs : 2 ^ Fintype.card ι * (Fintype.card ι).factorial =
      (2 ^ (Fintype.card ι - 1) * (Fintype.card ι).factorial) * 2 := by rw [hpow]; ring
  exact Nat.mul_right_cancel (by positivity) (hmul.trans hrhs)

/-! ### Automorphism group of `I_ι ⊕ N` when `N` has no vectors of norm `1` -/

section OrthogonalSumUnitLattice

variable {ι : Type*} [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] {N : IntegralLattice W}

private theorem eq_orthogonalSumInl_of_mem_vectorsOfNorm_one' (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) {z : (unitLattice ι).orthogonalSum N}
    (hz : z ∈ ((unitLattice ι).orthogonalSum N).vectorsOfNorm 1) :
    z = orthogonalSumInl _ N (orthogonalSumFst _ N z) := by
  rw [mem_vectorsOfNorm_one_iff, ← integralNorm_apply, integralNorm_orthogonalSum] at hz
  have hfst_nonneg := (isPosDef_unitLattice ι).isPosSemidef.integralNorm_nonneg
    (orthogonalSumFst _ N z)
  have hsnd_zero : orthogonalSumSnd _ N z = 0 := by
    by_contra hsnd_ne
    have hsnd_pos := hN.posDef_integralNorm _ hsnd_ne
    have hsnd_ne_one : N.integralNorm (orthogonalSumSnd _ N z) ≠ 1 := fun hnorm ↦
      Set.eq_empty_iff_forall_notMem.mp hN1 _ ((mem_vectorsOfNorm_intCast _ (n := 1)).mpr hnorm)
    omega
  conv_lhs => rw [← orthogonalSumInl_fst_add_inr_snd_eq _ N z, hsnd_zero, map_zero, add_zero]

private theorem unitNormSubmodule_unitLattice_eq_top (κ : Type*) [Fintype κ] :
    (unitLattice κ).unitNormSubmodule = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ ↦ (unitLatticeBasis κ).sum_repr x ▸ sum_mem fun i _ ↦
    Submodule.smul_mem _ _ ((unitLattice κ).vectorsOfNorm_one_subset_unitNormSubmodule ?_)
  rw [mem_vectorsOfNorm_one_iff]; simp [← gramMatrix_apply, gramMatrix_unitLatticeBasis]

private theorem unitNormSubmodule_unitLattice_orthogonalSum (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) :
    ((unitLattice ι).orthogonalSum N).unitNormSubmodule =
      LinearMap.range (orthogonalSumInl (unitLattice ι) N) := by
  classical
  refine le_antisymm (unitNormSubmodule_le_iff _ |>.mpr fun z hz ↦
    eq_orthogonalSumInl_of_mem_vectorsOfNorm_one' hN hN1 hz ▸ ⟨orthogonalSumFst _ N z, rfl⟩) ?_
  rintro _ ⟨a, rfl⟩
  rw [← (unitLatticeBasis ι).sum_repr a, map_sum]
  refine sum_mem fun i _ ↦ map_smul (orthogonalSumInl (unitLattice ι) N) _ _ ▸
    Submodule.smul_mem _ _
      (((unitLattice ι).orthogonalSum N).vectorsOfNorm_one_subset_unitNormSubmodule ?_)
  rw [mem_vectorsOfNorm_one_iff]; simp [← gramMatrix_apply, gramMatrix_unitLatticeBasis]

private theorem bijective_orthogonalSumHom_unitLattice (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) :
    Function.Bijective (Isometry.orthogonalSumHom (unitLattice ι) N) := by
  refine ⟨Isometry.orthogonalSumHom_injective (unitLattice ι) N, fun e ↦ ?_⟩
  -- Step 1: Extract the induced automorphism `e₂` on the norm-`1`-free complement `N`.
  let uIso := unitNormComplementOrthogonalSumIsometry (ι := ι) hN hN1
  let e₂ : Isometry N N := (uIso.trans e.unitNormComplement).trans uIso.symm
  -- Step 2: Restrict `e` to the unit-norm sublattice `I_ι ⊕ 0` to obtain `e₁ : O(I_ι)`.
  have hmap_inl (g : Isometry ((unitLattice ι).orthogonalSum N) ((unitLattice ι).orthogonalSum N))
      (a : unitLattice ι) : g.carrierEquiv (orthogonalSumInl _ N a) =
        orthogonalSumInl _ N (orthogonalSumFst _ N (g.carrierEquiv (orthogonalSumInl _ N a))) := by
    have hmem : g.carrierEquiv (orthogonalSumInl _ N a) ∈
        LinearMap.range (orthogonalSumInl (unitLattice ι) N) := by
      rw [← unitNormSubmodule_unitLattice_orthogonalSum hN hN1, ← g.map_unitNormSubmodule]
      refine Submodule.mem_map_of_mem ?_
      rw [unitNormSubmodule_unitLattice_orthogonalSum hN hN1]; exact ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := LinearMap.mem_range.mp hmem; rw [← ha', orthogonalSumFst_inl]
  let proj (g : Isometry ((unitLattice ι).orthogonalSum N)
      ((unitLattice ι).orthogonalSum N)) : unitLattice ι →ₗ[ℤ] unitLattice ι :=
    (orthogonalSumFst (unitLattice ι) N).comp
      (g.carrierEquiv.toLinearMap.comp (orthogonalSumInl (unitLattice ι) N))
  let l₁ : unitLattice ι ≃ₗ[ℤ] unitLattice ι := LinearEquiv.ofLinearMap (proj e) (proj e.symm)
    (LinearMap.ext fun a ↦ by
      simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [← hmap_inl e.symm a, Isometry.carrierEquiv_symm, LinearEquiv.apply_symm_apply,
        orthogonalSumFst_inl])
    (LinearMap.ext fun a ↦ by
      simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [← hmap_inl e a, Isometry.carrierEquiv_symm, LinearEquiv.symm_apply_apply,
        orthogonalSumFst_inl])
  let e₁ : Isometry (unitLattice ι) (unitLattice ι) := Isometry.ofCarrierEquiv l₁ fun a b ↦ by
    have h := e.carrierEquiv_map_integralForm (orthogonalSumInl _ N a) (orthogonalSumInl _ N b)
    rw [hmap_inl e a, hmap_inl e b] at h
    simpa only [l₁, proj, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      integralForm_orthogonalSum, orthogonalSumFst_inl, orthogonalSumSnd_inl, map_zero,
      add_zero] using h
  -- Step 3: Verify `e` agrees with `e₁ ⊕ e₂` on both direct summands.
  have he₂_inr (b : N) :
      e.carrierEquiv (orthogonalSumInr _ N b) = orthogonalSumInr _ N (e₂.carrierEquiv b) := by
    have hcomp := coe_unitNormComplementEquiv_symm_unitNormComplementOrthogonalSumIsometry_apply
      (ι := ι) hN hN1 (e₂.carrierEquiv b)
    let t := ((unitLattice ι).orthogonalSum N).unitNormComplementEquiv.symm (uIso.carrierEquiv b)
    rw [show uIso.carrierEquiv (e₂.carrierEquiv b) = e.unitNormComplement.carrierEquiv
          (((unitLattice ι).orthogonalSum N).unitNormComplementEquiv t) by simp [e₂, t],
      Isometry.coe_unitNormComplementEquiv_symm_unitNormComplement_apply] at hcomp
    rwa [coe_unitNormComplementEquiv_symm_unitNormComplementOrthogonalSumIsometry_apply (ι := ι)
      hN hN1 b] at hcomp
  refine ⟨(e₁, e₂), Isometry.carrierEquiv_injective (LinearEquiv.ext fun p ↦ ?_)⟩
  rw [← orthogonalSumInl_fst_add_inr_snd_eq _ N p, map_add, map_add,
    Isometry.orthogonalSumHom_apply, Isometry.orthogonalSum_carrierEquiv_inl,
    Isometry.orthogonalSum_carrierEquiv_inr, he₂_inr, hmap_inl e]
  congr 2; simp [e₁, l₁, proj]

/-- When `N` is positive definite and has no vectors of norm `1`, componentwise action identifies
`O(I_ι) × O(N)` isomorphically with `O(I_ι ⊕ N)`. -/
noncomputable def orthogonalSumUnitLatticeAutMulEquiv (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) :
    Isometry (unitLattice ι) (unitLattice ι) × Isometry N N ≃*
      Isometry ((unitLattice ι).orthogonalSum N) ((unitLattice ι).orthogonalSum N) :=
  MulEquiv.ofBijective (Isometry.orthogonalSumHom (unitLattice ι) N)
    (bijective_orthogonalSumHom_unitLattice hN hN1)

/-- Forward evaluation of `orthogonalSumUnitLatticeAutMulEquiv hN hN1` on `(e₁, e₂)` yields
`e₁.orthogonalSum e₂`. -/
@[simp] theorem orthogonalSumUnitLatticeAutMulEquiv_apply (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) (p : Isometry (unitLattice ι) (unitLattice ι) × Isometry N N) :
    orthogonalSumUnitLatticeAutMulEquiv hN hN1 p = p.1.orthogonalSum p.2 :=
  Isometry.orthogonalSumHom_apply (unitLattice ι) N p

/-- Inverse evaluation of `(orthogonalSumUnitLatticeAutMulEquiv hN hN1).symm` on
`e₁.orthogonalSum e₂`. -/
@[simp] theorem orthogonalSumUnitLatticeAutMulEquiv_symm_apply (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) (e₁ : Isometry (unitLattice ι) (unitLattice ι))
    (e₂ : Isometry N N) :
    (orthogonalSumUnitLatticeAutMulEquiv hN hN1).symm (e₁.orthogonalSum e₂) = (e₁, e₂) := by
  rw [← orthogonalSumUnitLatticeAutMulEquiv_apply hN hN1 (e₁, e₂), MulEquiv.symm_apply_apply]

/-- When `N` is positive definite with `N.vectorsOfNorm 1 = ∅`, the automorphism group of
`I_ι ⊕ N` has order `2 ^ Fintype.card ι * (Fintype.card ι)! * |O(N)|`. -/
theorem card_isometry_unitLattice_orthogonalSum (hN : N.IsPosDef)
    (hN1 : N.vectorsOfNorm 1 = ∅) :
    Nat.card (Isometry ((unitLattice ι).orthogonalSum N) ((unitLattice ι).orthogonalSum N)) =
      2 ^ Fintype.card ι * (Fintype.card ι).factorial * Nat.card (Isometry N N) := by
  rw [← Nat.card_congr (orthogonalSumUnitLatticeAutMulEquiv (ι := ι) hN hN1).toEquiv,
    Nat.card_prod, card_isometry_unitLattice]

/-- The automorphism group of `I₁ ⊕ E₈` has exact order `2 * 696729600 = 1393459200`. -/
theorem card_isometry_unitLattice_one_orthogonalSum_typeE₈RootLattice :
    Nat.card (Isometry ((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice)
      ((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice)) = 1393459200 := by
  have hE1 : typeE₈RootLattice.vectorsOfNorm 1 = ∅ := by
    exact_mod_cast IsEven.vectorsOfNorm_eq_empty_of_not_even typeE₈RootLattice
      isEven_typeE₈RootLattice (n := 1) (by decide)
  rw [card_isometry_unitLattice_orthogonalSum isPosDef_typeE₈RootLattice hE1,
    Fintype.card_fin, card_isometry_typeE₈RootLattice]
  norm_num

end OrthogonalSumUnitLattice

/-! ### Automorphism groups of `D_n` (`5 ≤ n`) and `D_n⁺` (`8 ∣ n`, `8 < n`) -/

section CheckerboardAndSpinor

private theorem signedEquiv_mem_checkerboardCarrier_perm {n : ℕ} (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) {x : Fin n → ℚ} (hx : x ∈ checkerboardCarrier n) :
    signedEquiv u σ x ∈ checkerboardCarrier n := by
  obtain ⟨hZ, m, hm⟩ := (mem_checkerboardCarrier_iff _).mp
    (signedEquiv_mem_checkerboardCarrier u hx)
  refine (mem_checkerboardCarrier_iff _).mpr ⟨fun j ↦ ?_, m, ?_⟩
  · obtain ⟨z, hz⟩ := hZ (σ.symm j); exact ⟨z, by simpa using hz⟩
  · simp only [signedEquiv_apply, Equiv.refl_symm, Equiv.refl_apply] at hm ⊢
    rw [← hm]; exact Equiv.sum_comp σ.symm (fun i ↦ (u i : ℚ) * x i)

/-- Signed coordinate permutation `(u, σ)` bundled as a self-isometry of `D_n`. -/
noncomputable def checkerboardSignedIsometry {n : ℕ} (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) : Isometry (checkerboardLattice n) (checkerboardLattice n) :=
  signedIsometryOfMem (checkerboardLattice_form_apply n) u σ
    (fun _ hx ↦ checkerboardLattice_carrier n ▸
      signedEquiv_mem_checkerboardCarrier_perm u σ (checkerboardLattice_carrier n ▸ hx))
    fun _ hy ↦ checkerboardLattice_carrier n ▸
      signedEquiv_mem_checkerboardCarrier_perm _ _ (checkerboardLattice_carrier n ▸ hy)

/-- The underlying rational linear equivalence of `checkerboardSignedIsometry u σ` is
`signedEquiv u σ`. -/
theorem checkerboardSignedIsometry_def {n : ℕ} (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) :
    (checkerboardSignedIsometry u σ : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) = signedEquiv u σ := (rfl)

/-- Evaluation of `checkerboardSignedIsometry u σ` on `x` yields `signedEquiv u σ x`. -/
@[simp, grind =] theorem checkerboardSignedIsometry_apply {n : ℕ}
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℚ) :
    checkerboardSignedIsometry u σ x = signedEquiv u σ x := (rfl)

private theorem mem_unitLattice_of_mem_checkerboard_dualCarrier_of_norm_eq_one {n : ℕ} (hn : 5 ≤ n)
    {y : Fin n → ℚ} (hy : y ∈ (checkerboardLattice n).dualCarrier)
    (hnorm : (checkerboardLattice n).form y y = 1) : y ∈ (unitLattice (Fin n)).carrier := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hdiff, t, ht⟩ := (mem_checkerboardLattice_dualCarrier_iff y).mp hy
  choose d hd using hdiff
  rcases Int.even_or_odd t with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine (mem_unitLattice_carrier_iff _ _).mpr fun i ↦ ⟨d i + a, ?_⟩
    rw [ha] at ht; push_cast at ht ⊢; linarith [hd i]
  · exfalso
    have hge := div_four_le_checkerboardLattice_form_self (x := y) fun i ↦
      ⟨d i + a, by rw [ha] at ht; push_cast at ht ⊢; linarith [hd i]⟩
    linarith [show (5 : ℚ) ≤ n from Nat.cast_le.mpr hn]

private theorem isometry_checkerboard_mem_unitLattice_carrier {n : ℕ} (hn : 5 ≤ n)
    (e : Isometry (checkerboardLattice n) (checkerboardLattice n)) {x : Fin n → ℚ}
    (hx : x ∈ (unitLattice (Fin n)).carrier) : e x ∈ (unitLattice (Fin n)).carrier := by
  have hspan : (unitLattice (Fin n)).carrier ≤
      (unitLattice (Fin n)).carrier.comap e.ambientEquiv.toLinearMap := by
    conv_lhs => rw [unitLattice_carrier_eq_span_basisFun]
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, Isometry.ambientEquiv_apply,
      Pi.basisFun_apply]
    refine mem_unitLattice_of_mem_checkerboard_dualCarrier_of_norm_eq_one hn
      ((e.apply_mem_dualCarrier_iff _).mpr fun z hz ↦
        let ⟨zi, hzi⟩ := ((mem_checkerboardCarrier_iff z).mp
          (checkerboardLattice_carrier n ▸ hz)).1 i
        Submodule.mem_one.mpr ⟨zi, by
          rw [(checkerboardLattice n).isSymm.eq, checkerboardLattice_form_single, mul_one, hzi]
          rfl⟩)
      (by rw [e.map_app, checkerboardLattice_form_single, Pi.single_eq_same, mul_one])
  simpa using hspan hx

private theorem bijective_checkerboardSignedIsometry {n : ℕ} (hn : 5 ≤ n) :
    Function.Bijective
      (fun p : (Fin n → ℤˣ) × Equiv.Perm (Fin n) ↦ checkerboardSignedIsometry p.1 p.2) := by
  refine ⟨fun ⟨u₁, σ₁⟩ ⟨u₂, σ₂⟩ h ↦ signedEquiv_injective_of_single_eq fun i ↦ by
    simpa only [checkerboardSignedIsometry_apply, signedEquiv_single_rat] using
      congrArg (fun f : Isometry (checkerboardLattice n) _ ↦ f (Pi.single i 1)) h, fun e ↦ ?_⟩
  let eI : Isometry (unitLattice (Fin n)) (unitLattice (Fin n)) :=
    isometryOfRestrict e (checkerboardLattice_form_eq_unitLattice_form n)
      (fun _ hx ↦ isometry_checkerboard_mem_unitLattice_carrier hn e hx)
      fun _ hy ↦ isometry_checkerboard_mem_unitLattice_carrier hn e.symm hy
  exact ⟨(unitLatticeSignedEquiv (Fin n)).symm eI, Isometry.ext fun x ↦
    congrArg (fun f : Isometry (unitLattice (Fin n)) _ ↦ f x)
      (unitLatticeSignedIsometry_unitLatticeSignedEquiv_symm eI)⟩

/-- For `5 ≤ n`, every self-isometry of `D_n` is uniquely a signed coordinate permutation. -/
noncomputable def checkerboardSignedEquiv {n : ℕ} (hn : 5 ≤ n) :
    (Fin n → ℤˣ) × Equiv.Perm (Fin n) ≃
      Isometry (checkerboardLattice n) (checkerboardLattice n) :=
  Equiv.ofBijective (fun p ↦ checkerboardSignedIsometry p.1 p.2)
    (bijective_checkerboardSignedIsometry hn)

/-- Forward evaluation of `checkerboardSignedEquiv hn` on `(u, σ)`. -/
@[simp] theorem checkerboardSignedEquiv_apply {n : ℕ} (hn : 5 ≤ n)
    (p : (Fin n → ℤˣ) × Equiv.Perm (Fin n)) :
    checkerboardSignedEquiv hn p = checkerboardSignedIsometry p.1 p.2 := (rfl)

/-- Left-inverse formula for `(checkerboardSignedEquiv hn).symm` on
`checkerboardSignedIsometry`. -/
@[simp] theorem checkerboardSignedEquiv_symm_apply {n : ℕ} (hn : 5 ≤ n) (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    (checkerboardSignedEquiv hn).symm (checkerboardSignedIsometry u σ) = (u, σ) :=
  (checkerboardSignedEquiv hn).symm_apply_apply (u, σ)

/-- Right-inverse formula recovering `e` from `(checkerboardSignedEquiv hn).symm e`. -/
@[simp] theorem checkerboardSignedIsometry_checkerboardSignedEquiv_symm {n : ℕ} (hn : 5 ≤ n)
    (e : Isometry (checkerboardLattice n) (checkerboardLattice n)) :
    checkerboardSignedIsometry ((checkerboardSignedEquiv hn).symm e).1
      ((checkerboardSignedEquiv hn).symm e).2 = e :=
  (checkerboardSignedEquiv hn).apply_symm_apply e

/-- In rank `5 ≤ n`, the automorphism group `O(D_n)` has order `2 ^ n * n!`. -/
theorem card_isometry_checkerboardLattice {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (Isometry (checkerboardLattice n) (checkerboardLattice n)) = 2 ^ n * n.factorial := by
  rw [← Nat.card_congr (checkerboardSignedEquiv hn), Nat.card_prod, Nat.card_pi,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]
  simp [Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- A sign tuple `u : ι → ℤˣ` on a finite index type flips evenly many signs when the product of
its entries equals `1`. -/
def IsEvenSignTuple {ι : Type*} [Fintype ι] (u : ι → ℤˣ) : Prop :=
  ∏ i, u i = 1

/-- A sign tuple `u : ι → ℤˣ` satisfies `IsEvenSignTuple u` iff `∏ i, u i = 1`. -/
@[simp, grind =] theorem isEvenSignTuple_iff {ι : Type*} [Fintype ι] {u : ι → ℤˣ} :
    IsEvenSignTuple u ↔ ∏ i, u i = 1 := Iff.rfl

private theorem exists_nontrivial_isEvenSignTuple :
    ∃ u : Fin 2 → ℤˣ, u ≠ 1 ∧ IsEvenSignTuple u := by
  refine ⟨fun _ ↦ -1, fun h ↦ absurd (congrArg Units.val (congrFun h 0)) (by decide), ?_⟩
  rw [isEvenSignTuple_iff, Fin.prod_univ_two]; decide

private theorem exists_not_isEvenSignTuple : ∃ u : Fin 2 → ℤˣ, ¬ IsEvenSignTuple u := by
  refine ⟨![1, -1], ?_⟩; rw [isEvenSignTuple_iff, Fin.prod_univ_two]; decide

private theorem signedEquiv_checkerboardSpinor_sub_mem_iff {n : ℕ} (u : Fin n → ℤˣ)
    (σ : Equiv.Perm (Fin n)) :
    signedEquiv u σ (checkerboardSpinor n) - checkerboardSpinor n ∈ checkerboardCarrier n ↔
      IsEvenSignTuple u := by
  let w : Fin n → ℤ := fun j ↦ if u (σ.symm j) = -1 then -1 else 0
  have hcoord (j : Fin n) :
      (signedEquiv (R := ℚ) u σ (checkerboardSpinor n) - checkerboardSpinor n) j = (w j : ℚ) := by
    rw [Pi.sub_apply, signedEquiv_apply, checkerboardSpinor_apply]
    rcases Int.units_eq_one_or (u (σ.symm j)) with hu | hu
    · simp [w, hu]
    · dsimp only [w]; rw [hu, ite_eq_left rfl]; push_cast; norm_num
  rw [mem_checkerboardCarrier_iff_even_sum w hcoord]
  set k : ℕ := (Finset.univ.filter fun i : Fin n ↦ u i = -1).card
  have hsum : ∑ j : Fin n, w j = -(k : ℤ) := by
    rw [Equiv.sum_comp σ.symm (fun i ↦ if u i = -1 then (-1 : ℤ) else 0)]; simp [k, Finset.sum_ite]
  have hprod : ((∏ i : Fin n, u i : ℤˣ) : ℤ) = (-1 : ℤ) ^ k := by
    rw [show ((∏ i : Fin n, u i : ℤˣ) : ℤ) = ∏ i, (u i : ℤ) from map_prod (Units.coeHom ℤ) u _]
    rw [Finset.prod_congr rfl fun i _ ↦ show (u i : ℤ) = if u i = -1 then -1 else 1 by
      rcases Int.units_eq_one_or (u i) with hu | hu <;> simp [hu]]
    simp [k, Finset.prod_ite]
  rw [hsum, even_neg, Int.even_natCast, isEvenSignTuple_iff, Units.ext_iff, Units.val_one, hprod,
    neg_one_pow_eq_one_iff_even (by norm_num)]

/-- For `8 ∣ n`, a signed coordinate permutation `(u, σ)` maps `(checkerboardPlusLattice n hn)`
into itself if and only if `u` flips evenly many signs (`IsEvenSignTuple u`). -/
theorem signedEquiv_mem_checkerboardPlusLattice_carrier_iff {n : ℕ} (hn : 8 ∣ n)
    (u : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)) :
    (∀ x ∈ (checkerboardPlusLattice n hn).carrier,
      signedEquiv u σ x ∈ (checkerboardPlusLattice n hn).carrier) ↔
      IsEvenSignTuple u := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hn)
  refine ⟨fun h ↦ ?_, fun hu x hx ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hs_in : checkerboardSpinor n ∈ (checkerboardPlusLattice n hn).carrier := by
        rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n heven, sub_self]
        exact Or.inr (zero_mem _)
      have himg := h _ hs_in
      rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n heven,
        checkerboardLattice_carrier] at himg
      rcases himg with hD | hS
      · exfalso
        obtain ⟨z, hz⟩ := ((mem_checkerboardCarrier_iff _).mp hD).1 ⟨0, hpos⟩
        rw [signedEquiv_apply, checkerboardSpinor_apply] at hz
        rcases Int.units_eq_one_or (u (σ.symm ⟨0, hpos⟩)) with hu | hu
        · rw [hu] at hz
          have : (1 : ℤ) = 2 * z := Int.cast_injective (α := ℚ) (by push_cast at hz ⊢; linarith)
          omega
        · rw [hu] at hz
          have : (-1 : ℤ) = 2 * z := Int.cast_injective (α := ℚ) (by push_cast at hz ⊢; linarith)
          omega
      · exact (signedEquiv_checkerboardSpinor_sub_mem_iff u σ).mp hS
  · rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n heven,
      checkerboardLattice_carrier] at hx ⊢
    refine hx.imp (signedEquiv_mem_checkerboardCarrier_perm u σ) fun hxS ↦ ?_
    rw [show signedEquiv (R := ℚ) u σ x - checkerboardSpinor n =
        signedEquiv u σ (x - checkerboardSpinor n) +
          (signedEquiv u σ (checkerboardSpinor n) - checkerboardSpinor n) by rw [map_sub]; abel]
    exact add_mem (signedEquiv_mem_checkerboardCarrier_perm u σ hxS)
      ((signedEquiv_checkerboardSpinor_sub_mem_iff u σ).mpr hu)

private theorem IsEvenSignTuple.symm_perm {n : ℕ} {u : Fin n → ℤˣ} (hu : IsEvenSignTuple u)
    (σ : Equiv.Perm (Fin n)) : IsEvenSignTuple (fun j ↦ (u (σ.symm j))⁻¹) := by
  rw [isEvenSignTuple_iff, Finset.prod_inv_distrib, Equiv.prod_comp σ.symm u,
    isEvenSignTuple_iff.mp hu, inv_one]

/-- An even-product signed coordinate permutation `(u, σ)` bundled as a self-isometry of the
spinor lattice `D_n⁺` (`8 ∣ n`). -/
noncomputable def checkerboardPlusSignedIsometry {n : ℕ} (hn : 8 ∣ n)
    (u : {u : Fin n → ℤˣ // IsEvenSignTuple u}) (σ : Equiv.Perm (Fin n)) :
    Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn) :=
  signedIsometryOfMem
    (fun x y ↦ by rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply]) u.1 σ
    ((signedEquiv_mem_checkerboardPlusLattice_carrier_iff hn u.1 σ).mpr u.2)
    ((signedEquiv_mem_checkerboardPlusLattice_carrier_iff hn _ σ.symm).mpr (u.2.symm_perm σ))

/-- The underlying rational linear equivalence of `checkerboardPlusSignedIsometry hn u σ` is
`signedEquiv u.1 σ`. -/
theorem checkerboardPlusSignedIsometry_def {n : ℕ} (hn : 8 ∣ n)
    (u : {u : Fin n → ℤˣ // IsEvenSignTuple u}) (σ : Equiv.Perm (Fin n)) :
    (checkerboardPlusSignedIsometry hn u σ : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) =
      signedEquiv u.1 σ := (rfl)

/-- Evaluation of `checkerboardPlusSignedIsometry hn u σ` on `x` yields `signedEquiv u.1 σ x`. -/
@[simp, grind =] theorem checkerboardPlusSignedIsometry_apply {n : ℕ} (hn : 8 ∣ n)
    (u : {u : Fin n → ℤˣ // IsEvenSignTuple u}) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℚ) :
    checkerboardPlusSignedIsometry hn u σ x = signedEquiv u.1 σ x := (rfl)

private theorem isometry_checkerboardPlus_mem_checkerboardCarrier {n : ℕ} (hn : 8 ∣ n)
    (hn8 : 8 < n) (e : Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn))
    {x : Fin n → ℚ} (hx : x ∈ (checkerboardLattice n).carrier) :
    e x ∈ (checkerboardLattice n).carrier := by
  have hn4 : 4 ≤ n := by omega
  have hspan : (checkerboardLattice n).carrier ≤
      (checkerboardLattice n).carrier.comap e.ambientEquiv.toLinearMap := by
    conv_lhs => rw [checkerboardLattice_carrier, ← span_range_checkerboardSimpleRoot hn4]
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hi_mem : checkerboardSimpleRoot n hn4 i ∈ (checkerboardPlusLattice n hn).carrier := by
      rw [checkerboardPlusLattice_carrier,
        mem_checkerboardPlusCarrier_iff n (even_iff_two_dvd.mpr (dvd_trans (by decide) hn)),
        checkerboardLattice_carrier]
      exact Or.inl (checkerboardSimpleRoot_mem_checkerboardCarrier hn4 i)
    let r : checkerboardPlusLattice n hn := ⟨checkerboardSimpleRoot n hn4 i, hi_mem⟩
    have hr2 : r ∈ (checkerboardPlusLattice n hn).vectorsOfNorm 2 := by
      have hdiag := DynkinType.cartanMatrix_apply_same (.D n) i
      rw [DynkinType.cartanMatrix_D] at hdiag
      rw [mem_vectorsOfNorm, norm_apply, checkerboardPlusLattice_form,
        checkerboardLattice_form_checkerboardSimpleRoot_checkerboardSimpleRoot hn4 i i, hdiag]
      norm_num
    simpa using mem_checkerboardLattice_carrier_of_mem_vectorsOfNorm_two n hn hn8
      ((e.carrierEquiv_mem_vectorsOfNorm_iff r 2).mpr hr2)
  simpa using hspan hx

private theorem bijective_checkerboardPlusSignedIsometry {n : ℕ} (hn : 8 ∣ n) (hn8 : 8 < n) :
    Function.Bijective
      (fun p : {u : Fin n → ℤˣ // IsEvenSignTuple u} × Equiv.Perm (Fin n) ↦
        checkerboardPlusSignedIsometry hn p.1 p.2) := by
  have hn5 : 5 ≤ n := by omega
  refine ⟨fun ⟨⟨u₁, _⟩, σ₁⟩ ⟨⟨u₂, _⟩, σ₂⟩ h ↦ ?_, fun e ↦ ?_⟩
  · have heq : (u₁, σ₁) = (u₂, σ₂) := signedEquiv_injective_of_single_eq fun i ↦ by
      simpa only [checkerboardPlusSignedIsometry_apply, signedEquiv_single_rat] using
        congrArg (fun f : Isometry (checkerboardPlusLattice n hn) _ ↦ f (Pi.single i 1)) h
    exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  · let eD : Isometry (checkerboardLattice n) (checkerboardLattice n) :=
      isometryOfRestrict e (checkerboardPlusLattice_form n hn)
        (fun _ hx ↦ isometry_checkerboardPlus_mem_checkerboardCarrier hn hn8 e hx)
        fun _ hy ↦ isometry_checkerboardPlus_mem_checkerboardCarrier hn hn8 e.symm hy
    let p := (checkerboardSignedEquiv hn5).symm eD
    have hp (x : Fin n → ℚ) : signedEquiv p.1 p.2 x = e x :=
      congrArg (· x) (checkerboardSignedIsometry_checkerboardSignedEquiv_symm hn5 eD)
    exact ⟨(⟨p.1, (signedEquiv_mem_checkerboardPlusLattice_carrier_iff hn p.1 p.2).mp fun x hx ↦
      hp x ▸ (e.apply_mem_carrier_iff x).mpr hx⟩, p.2), Isometry.ext hp⟩

/-- For `8 ∣ n` and `8 < n`, every self-isometry of the spinor lattice `D_n⁺` is uniquely an
even-product signed coordinate permutation. -/
noncomputable def checkerboardPlusSignedEquiv {n : ℕ} (hn : 8 ∣ n) (hn8 : 8 < n) :
    {u : Fin n → ℤˣ // IsEvenSignTuple u} × Equiv.Perm (Fin n) ≃
      Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn) :=
  Equiv.ofBijective (fun p ↦ checkerboardPlusSignedIsometry hn p.1 p.2)
    (bijective_checkerboardPlusSignedIsometry hn hn8)

/-- Forward evaluation of `checkerboardPlusSignedEquiv hn hn8` on `(u, σ)`. -/
@[simp] theorem checkerboardPlusSignedEquiv_apply {n : ℕ} (hn : 8 ∣ n) (hn8 : 8 < n)
    (p : {u : Fin n → ℤˣ // IsEvenSignTuple u} × Equiv.Perm (Fin n)) :
    checkerboardPlusSignedEquiv hn hn8 p = checkerboardPlusSignedIsometry hn p.1 p.2 := (rfl)

/-- Left-inverse formula for `(checkerboardPlusSignedEquiv hn hn8).symm` on
`checkerboardPlusSignedIsometry`. -/
@[simp] theorem checkerboardPlusSignedEquiv_symm_apply {n : ℕ} (hn : 8 ∣ n) (hn8 : 8 < n)
    (u : {u : Fin n → ℤˣ // IsEvenSignTuple u}) (σ : Equiv.Perm (Fin n)) :
    (checkerboardPlusSignedEquiv hn hn8).symm (checkerboardPlusSignedIsometry hn u σ) = (u, σ) :=
  (checkerboardPlusSignedEquiv hn hn8).symm_apply_apply (u, σ)

/-- Right-inverse formula recovering `e` from `(checkerboardPlusSignedEquiv hn hn8).symm e`. -/
@[simp] theorem checkerboardPlusSignedIsometry_checkerboardPlusSignedEquiv_symm {n : ℕ} (hn : 8 ∣ n)
    (hn8 : 8 < n) (e : Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn)) :
    checkerboardPlusSignedIsometry hn ((checkerboardPlusSignedEquiv hn hn8).symm e).1
      ((checkerboardPlusSignedEquiv hn hn8).symm e).2 = e :=
  (checkerboardPlusSignedEquiv hn hn8).apply_symm_apply e

private theorem card_isEvenSignTuple {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {u : Fin n → ℤˣ // IsEvenSignTuple u} = 2 ^ (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  let φ : (Fin n → ℤˣ) →* ℤˣ :=
    ⟨⟨fun u ↦ ∏ i, u i, by simp⟩, fun _ _ ↦ by simp [Finset.prod_mul_distrib]⟩
  have hrange : φ.range = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨Function.update 1 (0 : Fin n) v, by
    change ∏ i : Fin n, Function.update (1 : Fin n → ℤˣ) 0 v i = v
    rw [Finset.prod_eq_single_of_mem (0 : Fin n) (Finset.mem_univ _) fun i _ hi ↦ by simp [hi]]
    simp⟩
  have hidx : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, hrange, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hmul : Nat.card φ.ker * 2 = 2 ^ (n - 1) * 2 := by
    have h := φ.ker.card_mul_index; rw [hidx, Nat.card_pi] at h
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int, two_pow_eq_pred_mul_two hn] using h
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isEvenSignTuple_iff)]
  exact Nat.mul_right_cancel (by positivity) hmul

/-- For `8 ∣ n` and `8 < n`, `O(D_n⁺)` has order `2 ^ (n - 1) * n!`. -/
theorem card_isometry_checkerboardPlusLattice {n : ℕ} (hn : 8 ∣ n) (hn8 : 8 < n) :
    Nat.card (Isometry (checkerboardPlusLattice n hn) (checkerboardPlusLattice n hn)) =
      2 ^ (n - 1) * n.factorial := by
  rw [← Nat.card_congr (checkerboardPlusSignedEquiv hn hn8), Nat.card_prod,
    card_isEvenSignTuple (by omega), Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end CheckerboardAndSpinor

/-! ### Odd unimodular genera, class numbers, and exact masses up to rank nine -/

/-- Every odd positive definite unimodular lattice of rank at most `8` is isometric to the
standard unit lattice `I_n` of its rank (`E₈` being even and `I₁ ⊕ E₈` having rank `9`). -/
theorem IsPosDef.nonempty_isometry_unitLattice_of_not_isEven {V : Type*} [AddCommGroup V]
    [Module ℚ V] {L : IntegralLattice V} (hL : L.IsPosDef) (hU : L.IsUnimodular)
    (hodd : ¬ L.IsEven) (hn : finrank ℤ L ≤ 8) :
    Nonempty (Isometry (unitLattice (Fin (finrank ℤ L))) L) := by
  rcases hL.nonempty_isometry_of_isUnimodular_of_finrank_le_nine hU (by omega) with
    hI | hE | hIE
  · exact hI
  · obtain ⟨e⟩ := hE; exact (hodd (e.isEven_iff.mp isEven_typeE₈RootLattice)).elim
  · obtain ⟨e⟩ := hIE; have hrank := e.finrank_carrier_eq
    rw [finrank_orthogonalSum, finrank_unitLattice, Fintype.card_fin,
      typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun] at hrank; omega

/-- For `n ≤ 8`, `(unitLattice (Fin n)).genusClasses` is the singleton `{[I_n]}`. -/
theorem genusClasses_unitLattice_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    (unitLattice (Fin n)).genusClasses = {(unitLattice (Fin n)).isometryClass} := by
  ext c
  obtain ⟨M, rfl⟩ := isometryClass_surjective c
  rw [isometryClass_mem_genusClasses_iff, Set.mem_singleton_iff, eq_comm,
    isometryClass_eq_isometryClass_iff]
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ e.sameGenus⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact nonempty_isometry_of_finrank_le_one h.finrank_eq (by simp) h.determinant_eq
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hpos
    have hM := h.isPosDef_iff.mp (isPosDef_unitLattice (Fin n))
    have : M.IsNondegenerate := ⟨(M.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hM).2⟩
    have hMU : M.IsUnimodular := M.isUnimodular_iff_isUnit_determinant.mpr <| by
      rw [← h.determinant_eq, unitLattice_determinant]; exact isUnit_one
    have hModd : ¬ M.IsEven := fun he ↦ not_isEven_unitLattice (Fin n) (h.isEven_iff.mpr he)
    have hMrank : finrank ℤ M = n := by rw [← h.finrank_eq, finrank_unitLattice, Fintype.card_fin]
    have hiso := IsPosDef.nonempty_isometry_unitLattice_of_not_isEven hM hMU hModd (by omega)
    rwa [hMrank] at hiso

/-- For `n ≤ 8`, the standard unit lattice `I_n` has class number `1`. -/
theorem classNumber_unitLattice_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    (unitLattice (Fin n)).classNumber = 1 := by
  rw [classNumber_def, genusClasses_unitLattice_of_le_eight hn, Nat.card_unique]

/-- For `n ≤ 8`, the standard unit lattice `I_n` has proper class number `1`. -/
theorem properClassNumber_unitLattice_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    (unitLattice (Fin n)).properClassNumber = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact properClassNumber_eq_one_of_finrank_le_one (by simp)
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hpos
    have hproper : (unitLattice (Fin n)).genusProperClasses =
        {(unitLattice (Fin n)).properIsometryClass} := Set.ext fun c ↦ by
      rw [mem_genusProperClasses_iff, genusClasses_unitLattice_of_le_eight hn]
      exact Set.ext_iff.mp (preimage_toIsometryQuotient_eq_singleton_of_index_eq_two
        (index_specialOrthogonalGroup_unitLattice (Fin n))) c
    rw [properClassNumber_def, hproper, Nat.card_unique]

/-- For `n ≤ 8`, the genus mass of `I_n` equals `(2 ^ n * n!)⁻¹`. -/
theorem mass_unitLattice_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    (unitLattice (Fin n)).mass = ((2 ^ n * n.factorial : ℕ) : ℚ)⁻¹ := by
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp
    (isometryClass_out (unitLattice (Fin n)).isometryClass)
  rw [mass_def, genusClasses_unitLattice_of_le_eight hn, finsum_mem_singleton,
    e.natCard_isometry_eq, card_isometry_unitLattice_fin]

/-- For `1 ≤ n ≤ 8`, the proper genus mass of `I_n` equals `(2 ^ (n - 1) * n!)⁻¹`. -/
theorem properMass_unitLattice_of_le_eight {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    (unitLattice (Fin n)).properMass = ((2 ^ (n - 1) * n.factorial : ℕ) : ℚ)⁻¹ := by
  rw [properMass_eq_two_mul_mass (isPosDef_unitLattice (Fin n)).finite_genusClasses
      (by rw [finrank_unitLattice, Fintype.card_fin]; omega), mass_unitLattice_of_le_eight hn8]
  have h2pow := two_pow_eq_pred_mul_two hn1
  rw [show 2 ^ n * n.factorial = (2 ^ (n - 1) * n.factorial) * 2 by rw [h2pow]; ring,
    Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- Every positive definite unimodular lattice of rank `9` is odd (`8 ∤ 9`). -/
theorem not_isEven_of_isPosDef_of_isUnimodular_of_finrank_eq_nine {V : Type*} [AddCommGroup V]
    [Module ℚ V] {L : IntegralLattice V} (hL : L.IsPosDef) (hU : L.IsUnimodular)
    (hn : finrank ℤ L = 9) : ¬ L.IsEven := fun he ↦ by
  have hdvd := eight_dvd_finrank_of_isEven_isUnimodular_isPosDef L he hU hL
  rw [← L.finrank_carrier, hn] at hdvd; omega

/-- Every positive definite unimodular lattice of rank `9` lies in the genus of `I₉`. -/
theorem sameGenus_unitLattice_nine {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hL : L.IsPosDef) (hU : L.IsUnimodular) (hn : finrank ℤ L = 9) :
    (unitLattice (Fin 9)).SameGenus L :=
  (sameGenus_iff_of_isUnimodular (isUnimodular_unitLattice (Fin 9)) hU).mpr
    ⟨by rw [unitLattice_signature, hL.signature_eq, Fintype.card_fin, hn],
      iff_of_false (not_isEven_unitLattice _)
        (not_isEven_of_isPosDef_of_isUnimodular_of_finrank_eq_nine hL hU hn)⟩

/-- Every positive definite unimodular lattice of rank `9` is isometric to `I₉` or `I₁ ⊕ E₈`. -/
theorem nonempty_isometry_of_isPosDef_of_isUnimodular_of_finrank_eq_nine {V : Type*}
    [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} (hL : L.IsPosDef) (hU : L.IsUnimodular)
    (hn : finrank ℤ L = 9) :
    Nonempty (Isometry (unitLattice (Fin 9)) L) ∨
      Nonempty (Isometry ((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice) L) := by
  rcases hL.nonempty_isometry_of_isUnimodular_of_finrank_le_nine hU hn.le with
    hI | hE | hIE
  · exact Or.inl (hn ▸ hI)
  · obtain ⟨e⟩ := hE; have hrank := e.finrank_carrier_eq
    rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun, hn] at hrank; omega
  · exact Or.inr hIE

/-- The rank-`9` unimodular lattices `I₉` and `I₁ ⊕ E₈` are not isometric: the norm-`1` shell
spans `I₉`, whereas in `I₁ ⊕ E₈` every norm-`1` vector has zero `E₈`-component. -/
theorem isEmpty_isometry_unitLattice_nine_orthogonalSum_typeE₈RootLattice :
    IsEmpty (Isometry (unitLattice (Fin 9))
      ((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice)) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 : typeE₈RootLattice.vectorsOfNorm 1 = ∅ := by
    exact_mod_cast IsEven.vectorsOfNorm_eq_empty_of_not_even typeE₈RootLattice
      isEven_typeE₈RootLattice (n := 1) (by decide)
  have hrange : LinearMap.range (orthogonalSumInl (unitLattice (Fin 1)) typeE₈RootLattice) = ⊤ := by
    rw [← unitNormSubmodule_unitLattice_orthogonalSum isPosDef_typeE₈RootLattice h0,
      ← e.map_unitNormSubmodule, unitNormSubmodule_unitLattice_eq_top (Fin 9), Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.carrierEquiv.surjective
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top
    (x := orthogonalSumInr (unitLattice (Fin 1)) typeE₈RootLattice (typeE₈RootVector 0)))
  have hk := congrArg (orthogonalSumSnd (unitLattice (Fin 1)) typeE₈RootLattice) ha
  rw [orthogonalSumSnd_inl, orthogonalSumSnd_inr] at hk
  have hn := integralNorm_typeE₈RootVector 0
  rw [← hk, integralNorm_zero] at hn; omega

private noncomputable def finNineLinearEquiv : ((Fin 1 → ℚ) × (Fin 8 → ℚ)) ≃ₗ[ℚ] (Fin 9 → ℚ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin 8) ℚ ℚ).symm.trans
    (LinearEquiv.funCongrLeft ℚ ℚ (finSumFinEquiv (m := 1) (n := 8)).symm)

private noncomputable def i1E8InFinNine : IntegralLattice (Fin 9 → ℚ) :=
  ((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice).transport finNineLinearEquiv

private theorem sameGenus_i1E8InFinNine : (unitLattice (Fin 9)).SameGenus i1E8InFinNine := by
  set S := (unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice
  have h18 : (unitLattice (Fin 9)).SameGenus S := by
    refine (sameGenus_iff_of_isUnimodular (isUnimodular_unitLattice (Fin 9)) ?_).mpr ⟨?_, ?_⟩
    · rw [S.isUnimodular_iff_discriminant_eq_one, discriminant_orthogonalSum,
        unitLattice_discriminant, one_mul]
      exact typeE₈RootLattice.isUnimodular_iff_discriminant_eq_one.mp isUnimodular_typeE₈RootLattice
    · rw [unitLattice_signature, signature_orthogonalSum]
      have h1 := unitLattice_signature (Fin 1)
      have h8 := isPosDef_typeE₈RootLattice.signature_eq
      rw [typeE₈RootLattice.finrank_carrier, Module.finrank_fin_fun] at h8
      simp only [signature, Prod.mk.injEq, Fintype.card_fin] at h1 h8 ⊢; omega
    · refine iff_of_false (not_isEven_unitLattice (Fin 9)) ?_
      rw [isEven_orthogonalSum_iff]; exact fun ⟨h1, _⟩ ↦ not_isEven_unitLattice (Fin 1) h1
  exact h18.trans (S.transportIsometry finNineLinearEquiv).sameGenus

private theorem genusClasses_unitLattice_nine_eq :
    (unitLattice (Fin 9)).genusClasses =
      {(unitLattice (Fin 9)).isometryClass, i1E8InFinNine.isometryClass} := by
  ext c
  obtain ⟨M, rfl⟩ := isometryClass_surjective c
  rw [isometryClass_mem_genusClasses_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    isometryClass_eq_isometryClass_iff, isometryClass_eq_isometryClass_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hM := h.isPosDef_iff.mp (isPosDef_unitLattice (Fin 9))
    have : M.IsNondegenerate := ⟨(M.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hM).2⟩
    have hMU : M.IsUnimodular := M.isUnimodular_iff_isUnit_determinant.mpr <| by
      rw [← h.determinant_eq, unitLattice_determinant]; exact isUnit_one
    have hMrank : finrank ℤ M = 9 := by rw [← h.finrank_eq, finrank_unitLattice, Fintype.card_fin]
    rcases nonempty_isometry_of_isPosDef_of_isUnimodular_of_finrank_eq_nine hM hMU hMrank with
      hI | hIE
    · obtain ⟨e⟩ := hI; exact Or.inl ⟨e.symm⟩
    · obtain ⟨e⟩ := hIE; exact Or.inr ⟨e.symm.trans
        (((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice).transportIsometry
          finNineLinearEquiv)⟩
  · rintro (hI | hIE)
    · obtain ⟨e⟩ := hI; exact e.symm.sameGenus
    · obtain ⟨e⟩ := hIE; exact sameGenus_i1E8InFinNine.trans e.symm.sameGenus

private theorem ne_isometryClass_unitLattice_nine_i1E8InFinNine :
    (unitLattice (Fin 9)).isometryClass ≠ i1E8InFinNine.isometryClass := by
  rw [Ne, isometryClass_eq_isometryClass_iff, not_nonempty_iff]
  exact ⟨fun e ↦ isEmpty_isometry_unitLattice_nine_orthogonalSum_typeE₈RootLattice.false <|
    e.trans (((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice).transportIsometry
      finNineLinearEquiv).symm⟩

/-- The genus of `I₉` has exact class number `2`, represented by `I₉` and `I₁ ⊕ E₈`. -/
theorem classNumber_unitLattice_nine : (unitLattice (Fin 9)).classNumber = 2 := by
  rw [classNumber_def, genusClasses_unitLattice_nine_eq, Nat.card_coe_set_eq,
    Set.ncard_pair ne_isometryClass_unitLattice_nine_i1E8InFinNine]

/-- The genus of `I₉` has exact proper class number `2`, since in odd rank `9` negation `-1` is an
improper self-isometry of every lattice in the genus. -/
theorem properClassNumber_unitLattice_nine :
    (unitLattice (Fin 9)).properClassNumber = 2 := by
  have hfin := (isPosDef_unitLattice (Fin 9)).finite_genusClasses
  have hall : (hfin.toFinset.filter fun c ↦ (specialOrthogonalGroup c.out).index = 2) =
      hfin.toFinset := Finset.filter_eq_self.mpr fun c hc ↦ by
    have hrank : finrank ℤ c.out = 9 := by
      rw [← (mem_genusClasses_iff.mp (hfin.mem_toFinset.mp hc)).finrank_eq, finrank_unitLattice,
        Fintype.card_fin]
    exact (index_specialOrthogonalGroup_eq_two_iff _).mpr ⟨Isometry.neg c.out, by
      rw [Isometry.det_neg, hrank]; decide⟩
  have h := properClassNumber_add_card_eq_two_mul_classNumber
    (show 0 < finrank ℚ (Fin 9 → ℚ) by simp) hfin
  rw [hall, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq, ← classNumber_def,
    classNumber_unitLattice_nine] at h
  omega

/-- The genus mass of `I₉` equals `1 / (2^9 * 9!) + 1 / 1393459200 = 17 / 2786918400`. -/
theorem mass_unitLattice_nine : (unitLattice (Fin 9)).mass = 17 / 2786918400 := by
  let f (b : Bool) : IntegralLattice (Fin 9 → ℚ) := if b then unitLattice (Fin 9) else i1E8InFinNine
  have hO (M : IntegralLattice (Fin 9 → ℚ)) (hM : (unitLattice (Fin 9)).SameGenus M) :
      Finite (Isometry M M) := (hM.isPosDef_iff.mp (isPosDef_unitLattice (Fin 9))).finite_isometry
  have hgen (b) : (unitLattice (Fin 9)).SameGenus (f b) := b.rec sameGenus_i1E8InFinNine (.refl _)
  have hf : Pairwise fun b₁ b₂ : Bool ↦ IsEmpty (Isometry (f b₁) (f b₂)) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact ⟨fun e ↦ ne_isometryClass_unitLattice_nine_i1E8InFinNine e.symm.isometryClass_eq⟩
    · exact ⟨fun e ↦ ne_isometryClass_unitLattice_nine_i1E8InFinNine e.isometryClass_eq⟩
    · exact (hne rfl).elim
  have hsum := (sum_inv_natCard_isometry_eq_mass_iff hO hgen hf).mpr
    (by simp [classNumber_unitLattice_nine])
  rw [← hsum, Fintype.sum_bool]
  have hcard_false : Nat.card (Isometry i1E8InFinNine i1E8InFinNine) = 1393459200 :=
    (((unitLattice (Fin 1)).orthogonalSum typeE₈RootLattice).transportIsometry
      finNineLinearEquiv).natCard_isometry_eq.symm.trans
      card_isometry_unitLattice_one_orthogonalSum_typeE₈RootLattice
  simp only [f, ↓reduceIte, Bool.false_eq_true, card_isometry_unitLattice_fin, hcard_false]
  norm_num [Nat.factorial]

/-- The proper genus mass of `I₉` equals `2 * m(I₉) = 17 / 1393459200`. -/
theorem properMass_unitLattice_nine :
    (unitLattice (Fin 9)).properMass = 17 / 1393459200 := by
  rw [properMass_eq_two_mul_mass (isPosDef_unitLattice (Fin 9)).finite_genusClasses (by simp),
    mass_unitLattice_nine]; norm_num

end PaperLib.IntegralLattice
