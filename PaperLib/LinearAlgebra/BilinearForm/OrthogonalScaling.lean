/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Algebra.GaloisActionSymplectic.GeneralSymplectic
public import PaperLib.Topology.Algebra.GaloisActionSymplectic.Similitude
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Galois.Basic

/-!
# Orthogonality-Preserving Equivalences, Symplectic Similitudes, and Finite-Field Automorphisms

For a nondegenerate alternating bilinear form `B₁` over a field `K`, any alternating form `B₂` whose
orthogonality relation contains that of `B₁` (`∀ u v, B₁ u v = 0 → B₂ u v = 0`) is a scalar
multiple `c • B₁` (with `c ∈ Kˣ` unique whenever `B₂ ≠ 0`). Pulling back along a semilinear
equivalence `e : V ≃ₛₗ[σ] W` over an isomorphism of fields shows that every orthogonality-preserving
semilinear equivalence between alternating spaces (with `B₁` nondegenerate and `B₂ ≠ 0`) is a
semilinear symplectic similitude `B₂ (e u) (e v) = c * σ (B₁ u v)` for a unique unit `c`, and in
particular every `K`-linear orthogonality-preserving automorphism of `(V, B)` lies in
`similitudeAutSubgroup B`.

Specializing to the standard alternating matrix `Matrix.J l K` on `(l ⊕ l) → K` yields the matrix
criterion: an invertible matrix `T` over a field `K` (`Nonempty l`) preserving `J`-orthogonality
under right row-vector multiplication (`u ᵥ* T`) is a matrix symplectic similitude
`T * J l K * Tᵀ = c • J l K` (`PaperLib.SymplecticMatrix.IsSymplecticSimilitude l K c T`) for a
unique `c : Kˣ`, and scales the symplectic pairing by `c`. Complementarily, for any finite field
`F` of characteristic `p = ringChar F`, the ring automorphism group `F ≃+* F` identifies with
`F ≃ₐ[ZMod p] F`, so its cardinality equals `Module.finrank (ZMod p) F`.

## Main definitions

* `FiniteField.ringEquivMulEquivAlgEquiv`: multiplicative isomorphism
  `(R ≃+* R) ≃* (R ≃ₐ[ZMod p] R)` for any `(ZMod p)`-algebra `R`, with API lemmas
  `FiniteField.ringEquivMulEquivAlgEquiv_def`,
  `FiniteField.coe_ringEquivMulEquivAlgEquiv_apply`,
  `FiniteField.coe_ringEquivMulEquivAlgEquiv_symm_apply`, and
  `FiniteField.toRingEquiv_ringEquivMulEquivAlgEquiv`.

## Main results

* `LinearMap.BilinForm.IsAlt.exists_smul_eq_of_orthogonal_subset`,
  `LinearMap.BilinForm.IsAlt.existsUnique_smul_eq_of_orthogonal_subset`,
  `LinearMap.BilinForm.IsAlt.exists_unit_smul_eq_of_orthogonal_subset`,
  `LinearMap.BilinForm.IsAlt.existsUnique_unit_smul_eq_of_orthogonal_subset`:
  proportionality of alternating bilinear forms from inclusion of orthogonality relations, with
  unit upgrade and uniqueness.
* `LinearMap.BilinForm.IsAlt.exists_unit_smul_of_semilinear_orthogonal`,
  `LinearMap.BilinForm.IsAlt.exists_unit_isSimilitudeWith_of_orthogonal`,
  `LinearMap.BilinForm.IsAlt.mem_similitudeAutSubgroup_of_orthogonal`:
  semilinear symplectic similitude characterization of orthogonality-preserving equivalences,
  specialization to `PaperLib.LinearMap.BilinForm.IsSimilitudeWith`, and membership in
  `similitudeAutSubgroup B`.
* `Matrix.isAlt_toBilin'_J`, `Matrix.nondegenerate_toBilin'_J`,
  `Matrix.vecMul_dotProduct_J_mulVec_eq`, `Matrix.isSymplecticSimilitude_iff_vecMul_dotProduct`,
  `Matrix.IsSymplecticSimilitude.vecMul_dotProduct_J_mulVec`,
  `Matrix.isSymplecticSimilitude_of_vecMul_orthogonal`,
  `Matrix.existsUnique_isSymplecticSimilitude_of_vecMul_orthogonal`:
  matrix `vecMul` characterization of `PaperLib.SymplecticMatrix.IsSymplecticSimilitude` from
  `J`-orthogonality preservation.
* `FiniteField.natCard_ringEquiv_eq_finrank_of_algebra`,
  `FiniteField.natCard_ringEquiv_eq_finrank`:
  Galois cardinality formula `Nat.card (F ≃+* F) = Module.finrank (ZMod p) F`.
* `Matrix.siegelDiag_finTwo_rat_isUnit`, `Matrix.siegelDiag_finTwo_rat_vecMul_orthogonal`,
  `Matrix.isSymplecticSimilitude_siegelDiag_finTwo_rat`,
  `Matrix.siegelDiag_finTwo_rat_not_mem_symplecticGroup`,
  `Matrix.isUnit_fromBlocks_diag_two_one_rat`,
  `Matrix.not_vecMul_orthogonal_fromBlocks_diag_two_one_rat`,
  `Matrix.not_isSymplecticSimilitude_fromBlocks_diag_two_one_rat`,
  `FiniteField.natCard_ringEquiv_galoisField_two_two`:
  explicit non-isometry and non-similitude examples over `ℚ`, and the automorphism count of
  `GaloisField 2 2`.

## References

* [N. Bourbaki, *Algebra. II. Chapters 4–7*][bourbaki1981] (1990), Elements of Mathematics, Ch. V
  (§11, Finite Fields), ISBN 3-540-19375-8, MR1080964.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI (§5) and Ch. XV
  (§8–§9), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [N. Bourbaki, *Algèbre. Chapitre IX*][bourbaki2007] (2007), Springer, §5 (Formes alternées), ISBN
  978-3-540-35338-6.

## Tags

alternating bilinear form, orthogonality preservation, symplectic similitude, finite field
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm (IsSimilitudeWith similitudeAutSubgroup
  mem_similitudeAutSubgroup_iff)

/-! ### Part 1: Alternating Bilinear Proportionality and Semilinear Similitudes -/

section Proportionality

private lemma exists_smul_eq_of_ker_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {φ₁ φ₂ : V →ₗ[K] K} (hker : ∀ v, φ₁ v = 0 → φ₂ v = 0) {w : V} (hw : φ₁ w ≠ 0) :
    ∃ c : K, ∀ v, φ₂ v = c * φ₁ v := by
  refine ⟨φ₂ w / φ₁ w, fun v ↦ ?_⟩
  have hz : φ₁ (v - (φ₁ v / φ₁ w) • w) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have h2 := hker _ hz
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  rw [h2]
  ring

private lemma smul_const_eq_of_apply_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B₁ B₂ : BilinForm K V} (hAlt₁ : B₁.IsAlt) (hAlt₂ : B₂.IsAlt)
    {x y : V} (hxy : B₁ x y ≠ 0) {cx cy : K} (hx : ∀ z, B₂ x z = cx * B₁ x z)
    (hy : ∀ z, B₂ y z = cy * B₁ y z) :
    cx = cy := by
  have h1 : cx * B₁ x y = cy * B₁ x y := by
    calc cx * B₁ x y = B₂ x y := (hx y).symm
      _ = -B₂ y x := (hAlt₂.neg_eq y x).symm
      _ = -(cy * B₁ y x) := by rw [hy x]
      _ = cy * (-B₁ y x) := by rw [mul_neg]
      _ = cy * B₁ x y := by rw [hAlt₁.neg_eq y x]
  exact mul_right_cancel₀ hxy h1

private lemma smul_const_eq_of_common_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B₁ B₂ : BilinForm K V} (hAlt₁ : B₁.IsAlt) (hAlt₂ : B₂.IsAlt)
    (horth : ∀ u v, B₁ u v = 0 → B₂ u v = 0) {x y z : V}
    (hxz : B₁ x z ≠ 0) (hyz : B₁ y z ≠ 0) {cx cy : K}
    (hx : ∀ v, B₂ x v = cx * B₁ x v) (hy : ∀ v, B₂ y v = cy * B₁ y v) :
    cx = cy := by
  have hzx : B₁ z x ≠ 0 := by rwa [← hAlt₁.neg_eq x z, neg_ne_zero]
  obtain ⟨cz, hcz⟩ := exists_smul_eq_of_ker_le (horth z) hzx
  exact (smul_const_eq_of_apply_ne_zero hAlt₁ hAlt₂ hxz hx hcz).trans
    (smul_const_eq_of_apply_ne_zero hAlt₁ hAlt₂ hyz hy hcz).symm

/-- If `B₁` and `B₂` are alternating `K`-bilinear forms on `V` with `B₁` nondegenerate and
`B₁ u v = 0 → B₂ u v = 0` for all `u, v : V`, then `B₂ = c • B₁` for some scalar `c : K`. -/
theorem IsAlt.exists_smul_eq_of_orthogonal_subset
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B₁ B₂ : BilinForm K V} (hAlt₁ : B₁.IsAlt) (hAlt₂ : B₂.IsAlt) (hnd₁ : B₁.Nondegenerate)
    (horth : ∀ u v, B₁ u v = 0 → B₂ u v = 0) :
    ∃ c : K, B₂ = c • B₁ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, LinearMap.ext₂ fun u v ↦ ?_⟩
    simp [Subsingleton.elim u 0]
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
    have ex_ne : ∀ u : V, u ≠ 0 → ∃ w : V, B₁ u w ≠ 0 := fun u hu ↦ by
      by_contra! h
      exact hu (hnd₁.1 u h)
    obtain ⟨v₀, hv₀⟩ := ex_ne u₀ hu₀
    obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le (horth u₀) hv₀
    refine ⟨c, LinearMap.ext₂ fun u v ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · obtain ⟨w₁, hw₁⟩ := ex_ne u hu
      obtain ⟨cu, hcu⟩ := exists_smul_eq_of_ker_le (horth u) hw₁
      have hc_eq : cu = c := by
        by_cases hu₀w₁ : B₁ u₀ w₁ = 0
        · by_cases huv₀ : B₁ u v₀ = 0
          · have hu_sum : B₁ u (w₁ + v₀) ≠ 0 := by
              rw [map_add, huv₀, add_zero]; exact hw₁
            have hu₀_sum : B₁ u₀ (w₁ + v₀) ≠ 0 := by
              rw [map_add, hu₀w₁, zero_add]; exact hv₀
            exact smul_const_eq_of_common_ne_zero hAlt₁ hAlt₂ horth hu_sum hu₀_sum hcu hc
          · exact smul_const_eq_of_common_ne_zero hAlt₁ hAlt₂ horth huv₀ hv₀ hcu hc
        · exact smul_const_eq_of_common_ne_zero hAlt₁ hAlt₂ horth hw₁ hu₀w₁ hcu hc
      simpa [hc_eq] using hcu v

/-- If `B₁` and `B₂` are alternating `K`-bilinear forms on `V` with `B₁` nondegenerate and nonzero,
and `B₁ u v = 0 → B₂ u v = 0` for all `u, v : V`, then there exists a unique scalar `c : K` such
that `B₂ = c • B₁`. -/
theorem IsAlt.existsUnique_smul_eq_of_orthogonal_subset
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B₁ B₂ : BilinForm K V} (hAlt₁ : B₁.IsAlt) (hAlt₂ : B₂.IsAlt) (hnd₁ : B₁.Nondegenerate)
    (hB₁ : B₁ ≠ 0) (horth : ∀ u v, B₁ u v = 0 → B₂ u v = 0) :
    ∃! c : K, B₂ = c • B₁ := by
  obtain ⟨c, hc⟩ := hAlt₁.exists_smul_eq_of_orthogonal_subset hAlt₂ hnd₁ horth
  exact ⟨c, hc, fun c' hc' ↦ smul_left_injective K (m := B₁) hB₁ (hc'.symm.trans hc)⟩

/-- If `B₁` and `B₂` are alternating `K`-bilinear forms on `V` with `B₁` nondegenerate, `B₂ ≠ 0`,
and `B₁ u v = 0 → B₂ u v = 0` for all `u, v : V`, then `B₂ = (c : K) • B₁` for some unit
`c : Kˣ`. -/
theorem IsAlt.exists_unit_smul_eq_of_orthogonal_subset
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B₁ B₂ : BilinForm K V} (hAlt₁ : B₁.IsAlt) (hAlt₂ : B₂.IsAlt) (hnd₁ : B₁.Nondegenerate)
    (hB₂ : B₂ ≠ 0) (horth : ∀ u v, B₁ u v = 0 → B₂ u v = 0) :
    ∃ c : Kˣ, B₂ = (c : K) • B₁ := by
  obtain ⟨c, hc⟩ := hAlt₁.exists_smul_eq_of_orthogonal_subset hAlt₂ hnd₁ horth
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hB₂
    simpa using hc
  exact ⟨Units.mk0 c hc0, hc⟩

/-- If `B₁` and `B₂` are alternating `K`-bilinear forms on `V` with `B₁` nondegenerate, `B₂ ≠ 0`,
and `B₁ u v = 0 → B₂ u v = 0` for all `u, v : V`, then there exists a unique unit `c : Kˣ` such
that `B₂ = (c : K) • B₁`. -/
theorem IsAlt.existsUnique_unit_smul_eq_of_orthogonal_subset
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B₁ B₂ : BilinForm K V} (hAlt₁ : B₁.IsAlt) (hAlt₂ : B₂.IsAlt) (hnd₁ : B₁.Nondegenerate)
    (hB₂ : B₂ ≠ 0) (horth : ∀ u v, B₁ u v = 0 → B₂ u v = 0) :
    ∃! c : Kˣ, B₂ = (c : K) • B₁ := by
  obtain ⟨c, hc⟩ := hAlt₁.exists_unit_smul_eq_of_orthogonal_subset hAlt₂ hnd₁ hB₂ horth
  have hV : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hB₂ (LinearMap.ext₂ fun u v ↦ by simp [Subsingleton.elim u 0])
  exact ⟨c, hc, fun c' hc' ↦
    Units.ext (smul_left_injective K (m := B₁) hnd₁.ne_zero (hc'.symm.trans hc))⟩

end Proportionality

section Semilinear

private def semilinearPullback
    {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V ≃ₛₗ[σ] W) (B₂ : BilinForm L W) : BilinForm K V :=
  LinearMap.mk₂ K (fun u v ↦ σ' (B₂ (e u) (e v)))
    (fun u₁ u₂ v ↦ by simp only [map_add, LinearMap.add_apply])
    (fun a u v ↦ by
      rw [LinearEquiv.map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
        RingHomInvPair.comp_apply_eq, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun a u v ↦ by
      rw [LinearEquiv.map_smulₛₗ, map_smul, smul_eq_mul, map_mul,
        RingHomInvPair.comp_apply_eq, smul_eq_mul])

/-- Every semilinear equivalence `e : V ≃ₛₗ[σ] W` (over a field isomorphism `σ`) carrying
`B₁`-orthogonal pairs to `B₂`-orthogonal pairs scales `B₁` up to `σ` by a unit `c : Lˣ`:
`B₂ (e u) (e v) = (c : L) * σ (B₁ u v)` for all `u, v : V`. -/
theorem IsAlt.exists_unit_smul_of_semilinear_orthogonal
    {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
    {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V ≃ₛₗ[σ] W) {B₁ : BilinForm K V} {B₂ : BilinForm L W}
    (hAlt₁ : B₁.IsAlt) (hnd₁ : B₁.Nondegenerate) (hAlt₂ : B₂.IsAlt) (hB₂ : B₂ ≠ 0)
    (horth : ∀ u v, B₁ u v = 0 → B₂ (e u) (e v) = 0) :
    ∃ c : Lˣ, ∀ u v : V, B₂ (e u) (e v) = (c : L) * σ (B₁ u v) := by
  let B₂' : BilinForm K V := semilinearPullback e B₂
  have hAlt₂' : B₂'.IsAlt := fun u ↦ by
    change σ' (B₂ (e u) (e u)) = 0
    rw [hAlt₂.self_eq_zero, map_zero]
  have hB₂' : B₂' ≠ 0 := by
    intro h0
    apply hB₂
    refine LinearMap.ext₂ fun x y ↦ ?_
    have hxy := congr_arg σ (LinearMap.congr_fun₂ h0 (e.symm x) (e.symm y))
    change σ (σ' (B₂ (e (e.symm x)) (e (e.symm y)))) = σ 0 at hxy
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      RingHomInvPair.comp_apply_eq₂, map_zero] at hxy
    exact hxy
  have horth' : ∀ u v, B₁ u v = 0 → B₂' u v = 0 := fun u v huv ↦ by
    change σ' (B₂ (e u) (e v)) = 0
    rw [horth u v huv, map_zero]
  obtain ⟨c₀, hc₀⟩ := hAlt₁.exists_unit_smul_eq_of_orthogonal_subset hAlt₂' hnd₁ hB₂' horth'
  refine ⟨Units.map σ.toMonoidHom c₀, fun u v ↦ ?_⟩
  have hval := congr_arg σ (LinearMap.congr_fun₂ hc₀ u v)
  change σ (σ' (B₂ (e u) (e v))) = σ ((c₀ : K) * B₁ u v) at hval
  rw [RingHomInvPair.comp_apply_eq₂, map_mul] at hval
  simpa using hval

/-- Every `K`-linear automorphism `e : V ≃ₗ[K] V` preserving orthogonality of a nondegenerate
alternating form `B` is a similitude of `B` with a unit multiplier `c : Kˣ`. -/
theorem IsAlt.exists_unit_isSimilitudeWith_of_orthogonal
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} (e : V ≃ₗ[K] V) (hAlt : B.IsAlt) (hnd : B.Nondegenerate)
    (horth : ∀ u v, B u v = 0 → B (e u) (e v) = 0) :
    ∃ c : Kˣ, IsSimilitudeWith B (c : K) e.toLinearMap := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨1, fun x y ↦ ?_⟩
    simp [Subsingleton.elim x 0]
  · obtain ⟨c, hc⟩ := hAlt.exists_unit_smul_of_semilinear_orthogonal
      (e : V ≃ₛₗ[RingHom.id K] V) hnd hAlt hnd.ne_zero horth
    exact ⟨c, fun u v ↦ by simpa using hc u v⟩

/-- Every `K`-linear automorphism `e : V ≃ₗ[K] V` preserving orthogonality of a nondegenerate
alternating form `B` belongs to `similitudeAutSubgroup B`. -/
theorem IsAlt.mem_similitudeAutSubgroup_of_orthogonal
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} (e : V ≃ₗ[K] V) (hAlt : B.IsAlt) (hnd : B.Nondegenerate)
    (horth : ∀ u v, B u v = 0 → B (e u) (e v) = 0) :
    e ∈ similitudeAutSubgroup B :=
  mem_similitudeAutSubgroup_iff.mpr
    (hAlt.exists_unit_isSimilitudeWith_of_orthogonal e hnd horth)

end Semilinear

end LinearMap.BilinForm

/-! ### Part 2: Matrix `vecMul` Symplectic Similitude Characterization -/

namespace Matrix

open PaperLib.SymplecticMatrix

section SymplecticBilin

/-- The bilinear form `Matrix.toBilin' (J l R)` on `(l ⊕ l) → R` is alternating over any
commutative ring `R`. -/
theorem isAlt_toBilin'_J (l : Type*) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R] :
    (toBilin' (J l R)).IsAlt := by
  intro v
  rw [toBilin'_apply', dotProduct, Fintype.sum_sum_type]
  have hL : ∀ i : l, (J l R *ᵥ v) (Sum.inl i) = -v (Sum.inr i) := fun i ↦ by
    simp [mulVec, J, dotProduct, Matrix.one_apply]
  have hR : ∀ i : l, (J l R *ᵥ v) (Sum.inr i) = v (Sum.inl i) := fun i ↦ by
    simp [mulVec, J, dotProduct, Matrix.one_apply]
  simp only [hL, hR, mul_neg, Finset.sum_neg_distrib]
  have hcomm : ∑ x : l, v (Sum.inr x) * v (Sum.inl x) = ∑ x : l, v (Sum.inl x) * v (Sum.inr x) :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hcomm, neg_add_cancel]

/-- The bilinear form `Matrix.toBilin' (J l R)` on `(l ⊕ l) → R` is nondegenerate over any
commutative ring `R`. -/
theorem nondegenerate_toBilin'_J (l : Type*) [Fintype l] [DecidableEq l]
    (R : Type*) [CommRing R] :
    (toBilin' (J l R)).Nondegenerate :=
  nondegenerate_toBilin'_iff.mpr
    (Nondegenerate.of_det_mem_nonZeroDivisors (isUnit_det_J l R).mem_nonZeroDivisors)

/-- Evaluating `u ᵥ* T` and `v ᵥ* T` in `J l R` agrees with the pairing `T * J l R * Tᵀ`. -/
theorem vecMul_dotProduct_J_mulVec_eq
    {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]
    (T : Matrix (l ⊕ l) (l ⊕ l) R) (u v : (l ⊕ l) → R) :
    (u ᵥ* T) ⬝ᵥ (J l R *ᵥ (v ᵥ* T)) = u ⬝ᵥ ((T * J l R * Tᵀ) *ᵥ v) := by
  calc (u ᵥ* T) ⬝ᵥ (J l R *ᵥ (v ᵥ* T))
      = (u ᵥ* T) ⬝ᵥ (J l R *ᵥ (Tᵀ *ᵥ v)) := by rw [mulVec_transpose]
    _ = (u ᵥ* T) ⬝ᵥ ((J l R * Tᵀ) *ᵥ v) := by rw [mulVec_mulVec]
    _ = ((u ᵥ* T) ᵥ* (J l R * Tᵀ)) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = (u ᵥ* (T * (J l R * Tᵀ))) ⬝ᵥ v := by rw [vecMul_vecMul]
    _ = u ⬝ᵥ ((T * J l R * Tᵀ) *ᵥ v) := by rw [← dotProduct_mulVec, Matrix.mul_assoc]

/-- `T` is a symplectic similitude of multiplier `c` if and only if right-multiplying row vectors
by `T` scales the standard symplectic pairing `u ⬝ᵥ (J l R *ᵥ v)` by `c`. -/
theorem isSymplecticSimilitude_iff_vecMul_dotProduct
    {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]
    {c : R} {T : Matrix (l ⊕ l) (l ⊕ l) R} :
    IsSymplecticSimilitude l R c T ↔
      ∀ u v : (l ⊕ l) → R, (u ᵥ* T) ⬝ᵥ (J l R *ᵥ (v ᵥ* T)) = c * (u ⬝ᵥ (J l R *ᵥ v)) := by
  rw [isSymplecticSimilitude_iff]
  constructor
  · intro hT u v
    rw [vecMul_dotProduct_J_mulVec_eq, hT, smul_mulVec, dotProduct_smul, smul_eq_mul]
  · intro hT
    refine (toBilin' (R₁ := R) (n := l ⊕ l)).injective (LinearMap.ext₂ fun u v ↦ ?_)
    rw [toBilin'_apply', toBilin'_apply', ← vecMul_dotProduct_J_mulVec_eq, hT, smul_mulVec,
      dotProduct_smul, smul_eq_mul]

/-- A symplectic similitude `T` of multiplier `c` scales the standard symplectic pairing under
right row-vector multiplication by `T`. -/
theorem IsSymplecticSimilitude.vecMul_dotProduct_J_mulVec
    {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]
    {c : R} {T : Matrix (l ⊕ l) (l ⊕ l) R} (hT : IsSymplecticSimilitude l R c T)
    (u v : (l ⊕ l) → R) :
    (u ᵥ* T) ⬝ᵥ (J l R *ᵥ (v ᵥ* T)) = c * (u ⬝ᵥ (J l R *ᵥ v)) :=
  isSymplecticSimilitude_iff_vecMul_dotProduct.mp hT u v

/-- An invertible matrix `T` over a field `K` (`Nonempty l`) preserving `J`-orthogonality under
right row-vector multiplication `u ᵥ* T` is a matrix symplectic similitude of some unit multiplier
`c : Kˣ`. -/
theorem isSymplecticSimilitude_of_vecMul_orthogonal
    {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l] {K : Type*} [Field K]
    {T : Matrix (l ⊕ l) (l ⊕ l) K} (hT : IsUnit T)
    (horth : ∀ u v : (l ⊕ l) → K,
      u ⬝ᵥ (J l K *ᵥ v) = 0 → (u ᵥ* T) ⬝ᵥ (J l K *ᵥ (v ᵥ* T)) = 0) :
    ∃ c : Kˣ, IsSymplecticSimilitude l K (c : K) T := by
  let u := hT.unit
  let e : ((l ⊕ l) → K) ≃ₗ[K] ((l ⊕ l) → K) :=
    { toFun := fun v ↦ v ᵥ* T
      invFun := fun v ↦ v ᵥ* (↑(u⁻¹) : Matrix (l ⊕ l) (l ⊕ l) K)
      map_add' := fun x y ↦ add_vecMul T x y
      map_smul' := fun a x ↦ smul_vecMul a x T
      left_inv := fun v ↦ by
        change (v ᵥ* (u : Matrix (l ⊕ l) (l ⊕ l) K)) ᵥ*
          (↑(u⁻¹) : Matrix (l ⊕ l) (l ⊕ l) K) = v
        rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
      right_inv := fun v ↦ by
        change (v ᵥ* (↑(u⁻¹) : Matrix (l ⊕ l) (l ⊕ l) K)) ᵥ*
          (u : Matrix (l ⊕ l) (l ⊕ l) K) = v
        rw [vecMul_vecMul, Units.inv_mul, vecMul_one] }
  let B : LinearMap.BilinForm K ((l ⊕ l) → K) := toBilin' (J l K)
  have hAlt : B.IsAlt := isAlt_toBilin'_J l K
  have hnd : B.Nondegenerate := nondegenerate_toBilin'_J l K
  have hnt : Nontrivial ((l ⊕ l) → K) := by
    obtain ⟨i⟩ := ‹Nonempty l›
    exact Function.nontrivial
  have horth' : ∀ x y, B x y = 0 → B (e x) (e y) = 0 := fun x y hxy ↦ by
    dsimp only [B]
    rw [toBilin'_apply']
    exact horth x y (by simpa [B, toBilin'_apply'] using hxy)
  obtain ⟨c, hc⟩ := hAlt.exists_unit_smul_of_semilinear_orthogonal
    e hnd hAlt hnd.ne_zero horth'
  refine ⟨c, isSymplecticSimilitude_iff_vecMul_dotProduct.mpr fun x y ↦ ?_⟩
  simpa [B, e, toBilin'_apply'] using hc x y

/-- Uniqueness upgrade of `Matrix.isSymplecticSimilitude_of_vecMul_orthogonal`: when `[Nonempty l]`,
the unit multiplier `c : Kˣ` is unique. -/
theorem existsUnique_isSymplecticSimilitude_of_vecMul_orthogonal
    {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l] {K : Type*} [Field K]
    {T : Matrix (l ⊕ l) (l ⊕ l) K} (hT : IsUnit T)
    (horth : ∀ u v : (l ⊕ l) → K,
      u ⬝ᵥ (J l K *ᵥ v) = 0 → (u ᵥ* T) ⬝ᵥ (J l K *ᵥ (v ᵥ* T)) = 0) :
    ∃! c : Kˣ, IsSymplecticSimilitude l K (c : K) T := by
  obtain ⟨c, hc⟩ := isSymplecticSimilitude_of_vecMul_orthogonal hT horth
  exact ⟨c, hc, fun c' hc' ↦ Units.ext (hc'.eq_of_nonempty hc)⟩

end SymplecticBilin

end Matrix

/-! ### Part 3: Finite-Field Ring-Automorphism Cardinality -/

namespace FiniteField

section AutomorphismCardinality

/-- Every ring automorphism of a `(ZMod p)`-algebra `R` commutes with the structural homomorphism
from `ZMod p`, yielding a multiplicative equivalence `(R ≃+* R) ≃* (R ≃ₐ[ZMod p] R)`. -/
@[expose]
def ringEquivMulEquivAlgEquiv (p : ℕ) (R : Type*) [Semiring R] [Algebra (ZMod p) R] :
    (R ≃+* R) ≃* (R ≃ₐ[ZMod p] R) where
  toFun σ :=
    { σ with
      commutes' := fun r ↦ RingHom.congr_fun
        (Subsingleton.elim ((σ : R →+* R).comp (algebraMap (ZMod p) R))
          (algebraMap (ZMod p) R)) r }
  invFun σ := σ.toRingEquiv
  left_inv σ := by ext x; rfl
  right_inv σ := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

/-- Explicit definition of `FiniteField.ringEquivMulEquivAlgEquiv`. -/
lemma ringEquivMulEquivAlgEquiv_def (p : ℕ) (R : Type*) [Semiring R] [Algebra (ZMod p) R]
    (σ : R ≃+* R) :
    ringEquivMulEquivAlgEquiv p R σ =
      { σ with
        commutes' := fun r ↦ RingHom.congr_fun
          (Subsingleton.elim ((σ : R →+* R).comp (algebraMap (ZMod p) R))
            (algebraMap (ZMod p) R)) r } := rfl

/-- Applying `FiniteField.ringEquivMulEquivAlgEquiv` preserves pointwise evaluation. -/
@[simp, grind =]
lemma coe_ringEquivMulEquivAlgEquiv_apply (p : ℕ) (R : Type*) [Semiring R] [Algebra (ZMod p) R]
    (σ : R ≃+* R) (x : R) :
    ringEquivMulEquivAlgEquiv p R σ x = σ x := rfl

/-- Applying the inverse of `FiniteField.ringEquivMulEquivAlgEquiv` preserves pointwise
evaluation. -/
@[simp, grind =]
lemma coe_ringEquivMulEquivAlgEquiv_symm_apply (p : ℕ) (R : Type*) [Semiring R]
    [Algebra (ZMod p) R] (σ : R ≃ₐ[ZMod p] R) (x : R) :
    (ringEquivMulEquivAlgEquiv p R).symm σ x = σ x := rfl

/-- Converting the result of `FiniteField.ringEquivMulEquivAlgEquiv` back to `R ≃+* R` recovers
the original ring automorphism. -/
@[simp]
lemma toRingEquiv_ringEquivMulEquivAlgEquiv (p : ℕ) (R : Type*) [Semiring R]
    [Algebra (ZMod p) R] (σ : R ≃+* R) :
    (ringEquivMulEquivAlgEquiv p R σ).toRingEquiv = σ := rfl

/-- For a finite field `F` equipped with a `(ZMod p)`-algebra structure (`p` prime), the
cardinality of the ring automorphism group `F ≃+* F` equals `Module.finrank (ZMod p) F`. -/
theorem natCard_ringEquiv_eq_finrank_of_algebra (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F] :
    Nat.card (F ≃+* F) = Module.finrank (ZMod p) F := by
  rw [Nat.card_congr (ringEquivMulEquivAlgEquiv p F).toEquiv,
    IsGalois.card_aut_eq_finrank (ZMod p) F]

section RingCharFinrank

attribute [local instance] ZMod.algebra in
/-- For any finite field `F` of characteristic `p = ringChar F`, the cardinality of the ring
automorphism group `F ≃+* F` equals the extension degree `Module.finrank (ZMod p) F`. -/
theorem natCard_ringEquiv_eq_finrank (F : Type*) [Field F] [Finite F] :
    Nat.card (F ≃+* F) = Module.finrank (ZMod (ringChar F)) F := by
  have hprime : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  exact natCard_ringEquiv_eq_finrank_of_algebra (ringChar F) F

end RingCharFinrank

end AutomorphismCardinality

end FiniteField

/-! ### Part 4: Explicit Examples over `ℚ` and `GaloisField 2 2` -/

namespace Matrix

open PaperLib.SymplecticMatrix

section RationalExamples

/-- `PaperLib.SymplecticMatrix.siegelDiag (Fin 2) (2 : ℚ)` is invertible in
`Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ`. -/
theorem siegelDiag_finTwo_rat_isUnit : IsUnit (siegelDiag (Fin 2) (2 : ℚ)) :=
  (isUnit_iff_isUnit_det _).mpr (by rw [det_siegelDiag]; norm_num)

/-- `PaperLib.SymplecticMatrix.siegelDiag (Fin 2) (2 : ℚ)` is a symplectic similitude of
multiplier `2`. -/
theorem isSymplecticSimilitude_siegelDiag_finTwo_rat :
    IsSymplecticSimilitude (Fin 2) ℚ (2 : ℚ) (siegelDiag (Fin 2) (2 : ℚ)) :=
  isSymplecticSimilitude_siegelDiag (2 : ℚ)

/-- `PaperLib.SymplecticMatrix.siegelDiag (Fin 2) (2 : ℚ)` preserves `J`-orthogonality under right
row-vector multiplication. -/
theorem siegelDiag_finTwo_rat_vecMul_orthogonal (u v : (Fin 2 ⊕ Fin 2) → ℚ)
    (huv : u ⬝ᵥ (J (Fin 2) ℚ *ᵥ v) = 0) :
    (u ᵥ* siegelDiag (Fin 2) (2 : ℚ)) ⬝ᵥ (J (Fin 2) ℚ *ᵥ (v ᵥ* siegelDiag (Fin 2) (2 : ℚ))) =
      0 := by
  rw [IsSymplecticSimilitude.vecMul_dotProduct_J_mulVec
    isSymplecticSimilitude_siegelDiag_finTwo_rat, huv, mul_zero]

/-- `PaperLib.SymplecticMatrix.siegelDiag (Fin 2) (2 : ℚ)` is not in
`Matrix.symplecticGroup (Fin 2) ℚ`. -/
theorem siegelDiag_finTwo_rat_not_mem_symplecticGroup :
    siegelDiag (Fin 2) (2 : ℚ) ∉ symplecticGroup (Fin 2) ℚ := by
  intro h
  have h1 : IsSymplecticSimilitude (Fin 2) ℚ (1 : ℚ) (siegelDiag (Fin 2) (2 : ℚ)) :=
    isSymplecticSimilitude_one_iff.mpr h
  have h21 : (2 : ℚ) = 1 :=
    isSymplecticSimilitude_siegelDiag_finTwo_rat.eq_of_nonempty h1
  norm_num at h21

/-- `fromBlocks (Matrix.diagonal ![2, 1]) 0 0 1` is invertible over `ℚ`. -/
theorem isUnit_fromBlocks_diag_two_one_rat :
    IsUnit (fromBlocks (Matrix.diagonal ![2, 1]) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine (isUnit_iff_isUnit_det _).mpr ?_
  rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_diagonal]
  norm_num [Fin.prod_univ_two]

/-- `fromBlocks (Matrix.diagonal ![2, 1]) 0 0 1` fails to preserve `J`-orthogonality on the pair
`u = Sum.elim ![0, 0] ![1, 1]`, `v = Sum.elim ![1, -1] ![0, 0]`. -/
theorem not_vecMul_orthogonal_fromBlocks_diag_two_one_rat :
    let T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
      fromBlocks (Matrix.diagonal ![2, 1]) 0 0 1
    let u : (Fin 2 ⊕ Fin 2) → ℚ := Sum.elim ![0, 0] ![1, 1]
    let v : (Fin 2 ⊕ Fin 2) → ℚ := Sum.elim ![1, -1] ![0, 0]
    u ⬝ᵥ (J (Fin 2) ℚ *ᵥ v) = 0 ∧ (u ᵥ* T) ⬝ᵥ (J (Fin 2) ℚ *ᵥ (v ᵥ* T)) ≠ 0 := by
  intro T u v
  constructor
  · simp [u, v, dotProduct, mulVec, J, Fin.sum_univ_two]
  · simp only [dotProduct, vecMul, Fintype.sum_sum_type, Sum.elim_inl, Fin.sum_univ_two,
      Fin.isValue, cons_val_zero, zero_mul, cons_val_one, cons_val_fin_one, add_zero, Sum.elim_inr,
      one_mul, zero_add, mulVec, J, neg_mul, fromBlocks_apply₁₁, diagonal_apply_eq, ne_eq,
      one_ne_zero, not_false_eq_true, diagonal_apply_ne, neg_zero, zero_ne_one, mul_neg, mul_one,
      fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, one_apply_eq, one_apply_ne, u, T, v]
    norm_num

/-- `fromBlocks (Matrix.diagonal ![2, 1]) 0 0 1` is not a symplectic similitude of `(Fin 2) ℚ` for
any multiplier `c : ℚ`. -/
theorem not_isSymplecticSimilitude_fromBlocks_diag_two_one_rat (c : ℚ) :
    ¬ IsSymplecticSimilitude (Fin 2) ℚ c
        (fromBlocks (Matrix.diagonal ![2, 1]) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro h
  obtain ⟨h0, hne⟩ := not_vecMul_orthogonal_fromBlocks_diag_two_one_rat
  apply hne
  rw [IsSymplecticSimilitude.vecMul_dotProduct_J_mulVec h, h0, mul_zero]

end RationalExamples

end Matrix

namespace FiniteField

section GaloisExample

/-- `GaloisField 2 2` has exactly `2` ring automorphisms. -/
theorem natCard_ringEquiv_galoisField_two_two :
    Nat.card (GaloisField 2 2 ≃+* GaloisField 2 2) = 2 := by
  rw [natCard_ringEquiv_eq_finrank_of_algebra 2 (GaloisField 2 2)]
  exact GaloisField.finrank 2 (by decide)

end GaloisExample

end FiniteField
