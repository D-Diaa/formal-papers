module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Kneser's Extension Theorem over Local Domains and Discrete Valuation Rings

This module establishes **Kneser's extension theorem** (Kitaoka, *Arithmetic of Quadratic Forms*,
Theorem 1.2.2) over arbitrary local integral domains (uniformly valid in all residue and fraction
field characteristics, including `2`) and derives the local orbit classification for saturated
embeddings into dual lattices over discrete valuation rings.

## Main declarations

### Single-vector and multi-vector Kneser extension over local domains
* `QuadraticMap.exists_isometryEquiv_single_kneser`: single-vector Kneser step over a local
  commutative ring `R` with fraction field `F`. Given `R`-submodules `H, L` of an `F`-vector space
  `U` with `Q(H) ⊆ R` and `B(L, H) ⊆ R`, equal-norm vectors `x, y ∈ L` with `y - x ∈ H` agreeing on
  a submodule `S` and admitting dual vectors `u₁, u₂ ∈ H ∩ S⊥`, there exists
  `g : Q.IsometryEquiv Q` sending `x` to `y`, fixing `S` pointwise, and satisfying `g z - z ∈ H`
  and `g.symm z - z ∈ H` for all `z ∈ L`.
* `QuadraticMap.exists_isometryEquiv_kneser_extension`: full multi-vector Kneser extension theorem
  for finite tuples `x, y : Fin r → U` in `L` with matching Gram and quadratic values,
  `y i - x i ∈ H`, and dual basis vectors in `H`.
* `QuadraticMap.exists_isometryEquiv_kneser_extension_dual`: strengthens
  `exists_isometryEquiv_kneser_extension` when `H` is the polar dual of `L`, concluding in addition
  that `g` and `g.symm` preserve `H`.

### Dual-lattice saturation and local orbit classification over PIDs and DVRs
* `QuadraticMap.isLattice_dualSubmodule_polarBilin`: for a full `R`-lattice `H` over a PID `R`
  with nondegenerate `Q.polarBilin`, its dual `LinearMap.BilinForm.dualSubmodule Q.polarBilin H` is
  again a full `R`-lattice (hence finite free).
* `QuadraticMap.dualSubmodule_dualSubmodule_polarBilin`: double duality for the symmetric polar
  bilinear form `Q.polarBilin` on a full `R`-lattice over a PID `R`.
* `QuadraticMap.exists_dual_vectors_of_isTorsionFree_quotient_range`: for a saturated `R`-linear
  embedding `X : (Fin r → R) →ₗ[R] L_dual` into the dual lattice `L_dual` of a full lattice `H`
  over a PID `R`, there exist dual vectors `u : Fin r → U` in `H` satisfying
  `Q.polarBilin (X (Pi.single i 1)) (u j) = if i = j then 1 else 0`.
* `QuadraticMap.exists_isometryEquiv_local_orbit_iff`: local orbit criterion over a DVR `R`: two
  saturated embeddings `X, Y : (Fin r → R) →ₗ[R] LinearMap.BilinForm.dualSubmodule Q.polarBilin H`
  lie in the same orbit of the congruence subgroup of `Q.IsometryEquiv Q` preserving `H` and acting
  trivially on `L_dual / H` if and only if `∀ a, Q (X a) = Q (Y a) ∧ (X a : U) - (Y a : U) ∈ H`.

### Concrete `[Nontrivial]` positive and negative witnesses
* `QuadraticMap.hyperbolicRatForm`, `QuadraticMap.hyperbolicRatForm_def`: the binary hyperbolic
  quadratic form `Q(a, b) = a * b` on `Fin 2 → ℚ`.
* `QuadraticMap.twoPrimeIdeal`, `QuadraticMap.TwoLocal`: the dyadic DVR
  `Localization.AtPrime (Ideal.span {(2 : ℤ)})` of residue characteristic `2`.
* `QuadraticMap.exists_isometryEquiv_local_orbit_twoLocal_witness`: positive witness over `ℤ_(2)`
  exhibiting distinct saturated rank-`1` embeddings mapped to each other by an `H`-preserving
  congruence isometry.
* `QuadraticMap.not_exists_isometryEquiv_local_orbit_norm_mismatch_witness` and
  `QuadraticMap.not_exists_isometryEquiv_local_orbit_coset_mismatch_witness`: negative witnesses
  over `ℤ_(2)` showing sharpness of both the quadratic-value and modulo-`H` congruence conditions.
-/

@[expose] public section

namespace QuadraticMap

open Module

/-! ### Helper algebraic constructions for Kneser's single-vector step -/

section FieldHelpers

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

private noncomputable def reflectionMap (Q : QuadraticForm F U) (v : U) : U →ₗ[F] U :=
  LinearMap.id - ((Q v)⁻¹ • Q.polarBilin.flip v).smulRight v

/-- Reflection along an anisotropic vector `v` with `Q v ≠ 0`:
`g z = z - (Q v)⁻¹ * B(z, v) • v`. -/
private noncomputable def reflectionIsometryEquiv (Q : QuadraticForm F U) (v : U) (hqv : Q v ≠ 0) :
    Q.IsometryEquiv Q := by
  let f := reflectionMap Q v
  have hf (z : U) : f z = z - ((Q v)⁻¹ * Q.polarBilin z v) • v := by simp [f, reflectionMap]
  have hBvv : Q.polarBilin v v = 2 * Q v := by
    rw [polarBilin_apply_apply, polar_self, two_smul, two_mul]
  have hinv : ∀ z, f (f z) = z := fun z ↦ by
    rw [hf, hf, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hBvv, smul_eq_mul]
    have hc : (Q v)⁻¹ * (Q.polarBilin z v - (Q v)⁻¹ * Q.polarBilin z v * (2 * Q v)) =
        -((Q v)⁻¹ * Q.polarBilin z v) := by field_simp [hqv]; ring
    rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hQ : ∀ z, Q (f z) = Q z := fun z ↦ by
    rw [hf, sub_eq_add_neg, QuadraticMap.map_add Q, ← neg_smul, QuadraticMap.map_smul, smul_eq_mul,
      polar_smul_right, smul_eq_mul, ← polarBilin_apply_apply]
    have hz : -((Q v)⁻¹ * Q.polarBilin z v) * -((Q v)⁻¹ * Q.polarBilin z v) * Q v +
        -((Q v)⁻¹ * Q.polarBilin z v) * Q.polarBilin z v = 0 := by field_simp [hqv]; ring
    rw [add_assoc, hz, add_zero]
  exact ⟨LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv), hQ⟩

private lemma reflectionIsometryEquiv_apply (Q : QuadraticForm F U) (v : U) (hqv : Q v ≠ 0)
    (z : U) : reflectionIsometryEquiv Q v hqv z = z - ((Q v)⁻¹ * Q.polarBilin z v) • v := by
  change reflectionMap Q v z = _
  simp [reflectionMap]

private lemma reflectionIsometryEquiv_symm_apply (Q : QuadraticForm F U) (v : U) (hqv : Q v ≠ 0)
    (z : U) :
    (reflectionIsometryEquiv Q v hqv).symm z = z - ((Q v)⁻¹ * Q.polarBilin z v) • v := by
  change reflectionMap Q v z = _
  simp [reflectionMap]

private noncomputable def rankTwoMap (Q : QuadraticForm F U) (u v : U) (a11 a12 a21 a22 : F) :
    U →ₗ[F] U :=
  LinearMap.id +
    (a11 • Q.polarBilin.flip u + a12 • Q.polarBilin.flip v).smulRight u +
    (a21 • Q.polarBilin.flip u + a22 • Q.polarBilin.flip v).smulRight v

private lemma rankTwoMap_apply (Q : QuadraticForm F U) (u v : U) (a11 a12 a21 a22 : F) (z : U) :
    rankTwoMap Q u v a11 a12 a21 a22 z =
      z + (a11 * Q.polarBilin z u + a12 * Q.polarBilin z v) • u +
          (a21 * Q.polarBilin z u + a22 * Q.polarBilin z v) • v := by
  simp [rankTwoMap]

private lemma rankTwoMap_comp_eq_id (Q : QuadraticForm F U) (u v : U)
    (a11 a12 a21 a22 b11 b12 b21 b22 : F)
    (h11 : a11 + b11 + b11 * a11 * (2 * Q u) + b11 * a21 * Q.polarBilin u v +
      b12 * a11 * Q.polarBilin u v + b12 * a21 * (2 * Q v) = 0)
    (h12 : a12 + b12 + b11 * a12 * (2 * Q u) + b11 * a22 * Q.polarBilin u v +
      b12 * a12 * Q.polarBilin u v + b12 * a22 * (2 * Q v) = 0)
    (h21 : a21 + b21 + b21 * a11 * (2 * Q u) + b21 * a21 * Q.polarBilin u v +
      b22 * a11 * Q.polarBilin u v + b22 * a21 * (2 * Q v) = 0)
    (h22 : a22 + b22 + b21 * a12 * (2 * Q u) + b21 * a22 * Q.polarBilin u v +
      b22 * a12 * Q.polarBilin u v + b22 * a22 * (2 * Q v) = 0)
    (z : U) :
    rankTwoMap Q u v b11 b12 b21 b22 (rankTwoMap Q u v a11 a12 a21 a22 z) = z := by
  set α : F := Q.polarBilin z u; set β : F := Q.polarBilin z v
  set c1 : F := a11 * α + a12 * β; set c2 : F := a21 * α + a22 * β
  have hfz : rankTwoMap Q u v a11 a12 a21 a22 z = z + c1 • u + c2 • v := rankTwoMap_apply ..
  have hBuu : Q.polarBilin u u = 2 * Q u := by
    rw [polarBilin_apply_apply, polar_self, two_smul, two_mul]
  have hBvv : Q.polarBilin v v = 2 * Q v := by
    rw [polarBilin_apply_apply, polar_self, two_smul, two_mul]
  have hBvu : Q.polarBilin v u = Q.polarBilin u v := polar_comm Q v u
  have hBu : Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) u =
      α + c1 * (2 * Q u) + c2 * Q.polarBilin u v := by
    rw [hfz, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, hBuu, hBvu, smul_eq_mul, smul_eq_mul]
  have hBv : Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) v =
      β + c1 * Q.polarBilin u v + c2 * (2 * Q v) := by
    rw [hfz, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, hBvv, smul_eq_mul, smul_eq_mul]
  have hgu : c1 + (b11 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) u +
      b12 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) v) = 0 := by
    rw [hBu, hBv]; linear_combination α * h11 + β * h12
  have hgv : c2 + (b21 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) u +
      b22 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) v) = 0 := by
    rw [hBu, hBv]; linear_combination α * h21 + β * h22
  calc
    rankTwoMap Q u v b11 b12 b21 b22 (rankTwoMap Q u v a11 a12 a21 a22 z) =
        z + (c1 + (b11 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) u +
            b12 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) v)) • u +
          (c2 + (b21 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) u +
            b22 * Q.polarBilin (rankTwoMap Q u v a11 a12 a21 a22 z) v)) • v := by
      rw [rankTwoMap_apply, hfz]; simp only [add_smul]; abel
    _ = z := by rw [hgu, hgv, zero_smul, zero_smul, add_zero, add_zero]

/-- Rank-`2` Eichler-Kneser orthogonal transformation supported on `span {u, v}` when
`D = Q u * Q v + bxu * byu` is nonzero, mapping `x` to `y = x + v`. -/
private noncomputable def rankTwoKneserIsometryEquiv (Q : QuadraticForm F U)
    (u v : U) (bxu byu : F) (hBuv : Q.polarBilin u v = byu - bxu)
    (hD : Q u * Q v + bxu * byu ≠ 0) :
    Q.IsometryEquiv Q := by
  let D : F := Q u * Q v + bxu * byu
  let a11 : F := -D⁻¹ * Q v; let a12 : F := -D⁻¹ * bxu
  let a21 : F := D⁻¹ * byu; let a22 : F := -D⁻¹ * Q u
  let f := rankTwoMap Q u v a11 a12 a21 a22
  let g := rankTwoMap Q u v a11 a21 a12 a22
  have hgf : ∀ z, g (f z) = z := fun z ↦
    rankTwoMap_comp_eq_id Q u v a11 a12 a21 a22 a11 a21 a12 a22
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring)
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring)
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring)
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring) z
  have hfg : ∀ z, f (g z) = z := fun z ↦
    rankTwoMap_comp_eq_id Q u v a11 a21 a12 a22 a11 a12 a21 a22
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring)
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring)
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring)
      (by rw [hBuv]; dsimp only [a11, a12, a21, a22, D]; field_simp [hD]; ring) z
  have hQ : ∀ z, Q (f z) = Q z := fun z ↦ by
    set α : F := Q.polarBilin z u; set β : F := Q.polarBilin z v
    set c1 : F := a11 * α + a12 * β; set c2 : F := a21 * α + a22 * β
    rw [show f z = z + c1 • u + c2 • v from rankTwoMap_apply ..,
      QuadraticMap.map_add Q, QuadraticMap.map_add Q,
      QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul,
      polar_smul_right, smul_eq_mul, ← polarBilin_apply_apply,
      polar_add_left, polar_smul_right, polar_smul_left, polar_smul_right,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← polarBilin_apply_apply,
      ← polarBilin_apply_apply, hBuv]
    have hdiff : c1 * c1 * Q u + c1 * α + (c2 * c2 * Q v + (c2 * β + c1 * (c2 * (byu - bxu)))) =
        0 := by dsimp only [c1, c2, a11, a12, a21, a22, D]; field_simp [hD]; ring
    linear_combination hdiff
  exact ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf), hQ⟩

private lemma rankTwoKneserIsometryEquiv_apply (Q : QuadraticForm F U)
    (u v : U) (bxu byu : F) (hBuv : Q.polarBilin u v = byu - bxu)
    (hD : Q u * Q v + bxu * byu ≠ 0) (z : U) :
    rankTwoKneserIsometryEquiv Q u v bxu byu hBuv hD z =
      rankTwoMap Q u v (-(Q u * Q v + bxu * byu)⁻¹ * Q v) (-(Q u * Q v + bxu * byu)⁻¹ * bxu)
        ((Q u * Q v + bxu * byu)⁻¹ * byu) (-(Q u * Q v + bxu * byu)⁻¹ * Q u) z := rfl

private lemma rankTwoKneserIsometryEquiv_symm_apply (Q : QuadraticForm F U)
    (u v : U) (bxu byu : F) (hBuv : Q.polarBilin u v = byu - bxu)
    (hD : Q u * Q v + bxu * byu ≠ 0) (z : U) :
    (rankTwoKneserIsometryEquiv Q u v bxu byu hBuv hD).symm z =
      rankTwoMap Q u v (-(Q u * Q v + bxu * byu)⁻¹ * Q v) ((Q u * Q v + bxu * byu)⁻¹ * byu)
        (-(Q u * Q v + bxu * byu)⁻¹ * bxu) (-(Q u * Q v + bxu * byu)⁻¹ * Q u) z := rfl

end FieldHelpers

/-! ### Kneser's extension theorem over local integral domains -/

section LocalDomain

variable {R F U : Type*} [CommRing R] [IsLocalRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [AddCommGroup U] [Module R U] [Module F U] [IsScalarTower R F U]

omit [IsLocalRing R] [IsFractionRing R F] in
private lemma rankTwoMap_sub_mem (Q : QuadraticForm F U) {L H : Submodule R U} {u v : U}
    (huH : u ∈ H) (hvH : v ∈ H)
    (hB_LH : ∀ z ∈ L, ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q.polarBilin z h)
    (c11 c12 c21 c22 : R) {z : U} (hz : z ∈ L) :
    rankTwoMap Q u v (algebraMap R F c11) (algebraMap R F c12)
      (algebraMap R F c21) (algebraMap R F c22) z - z ∈ H := by
  obtain ⟨ru, hru⟩ := hB_LH z hz u huH
  obtain ⟨rv, hrv⟩ := hB_LH z hz v hvH
  rw [rankTwoMap_apply, ← hru, ← hrv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, ← map_add, algebraMap_smul, algebraMap_smul, add_assoc, add_sub_cancel_left]
  exact H.add_mem (H.smul_mem _ huH) (H.smul_mem _ hvH)

private lemma isUnit_add_of_not_isUnit_left {a b : R} (ha : ¬ IsUnit a) (hb : IsUnit b) :
    IsUnit (a + b) := by
  by_contra h
  have h1 : -a ∈ nonunits R := by rw [mem_nonunits_iff, IsUnit.neg_iff]; exact ha
  have h3 := IsLocalRing.nonunits_add (mem_nonunits_iff.mpr h) h1
  rw [show (a + b) + (-a) = b by ring] at h3
  exact (mem_nonunits_iff.mp h3) hb

omit [IsFractionRing R F] [IsScalarTower R F U] in
private lemma exists_joint_unit_dual {Q : QuadraticForm F U} {H S : Submodule R U}
    {x y u₁ u₂ : U}
    (hu₁H : u₁ ∈ H) (hxu₁ : Q.polarBilin x u₁ = 1) (hSu₁ : ∀ s ∈ S, Q.polarBilin s u₁ = 0)
    (hu₂H : u₂ ∈ H) (hyu₂ : Q.polarBilin y u₂ = 1) (hSu₂ : ∀ s ∈ S, Q.polarBilin s u₂ = 0)
    (hB_xH : ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q.polarBilin x h)
    (hB_yH : ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q.polarBilin y h) :
    ∃ u ∈ H, (∀ s ∈ S, Q.polarBilin s u = 0) ∧
      ∃ bxu byu : R, IsUnit bxu ∧ IsUnit byu ∧
        algebraMap R F bxu = Q.polarBilin x u ∧ algebraMap R F byu = Q.polarBilin y u := by
  obtain ⟨r₁, hr₁⟩ := hB_yH u₁ hu₁H
  obtain ⟨r₂, hr₂⟩ := hB_xH u₂ hu₂H
  by_cases h1 : IsUnit r₁
  · exact ⟨u₁, hu₁H, hSu₁, 1, r₁, isUnit_one, h1, by rw [map_one, hxu₁], hr₁⟩
  · by_cases h2 : IsUnit r₂
    · exact ⟨u₂, hu₂H, hSu₂, r₂, 1, h2, isUnit_one, hr₂, by rw [map_one, hyu₂]⟩
    · refine ⟨u₁ + u₂, H.add_mem hu₁H hu₂H,
        fun s hs ↦ by rw [map_add, hSu₁ s hs, hSu₂ s hs, add_zero],
        1 + r₂, r₁ + 1, by rw [add_comm]; exact isUnit_add_of_not_isUnit_left h2 isUnit_one,
        isUnit_add_of_not_isUnit_left h1 isUnit_one,
        by rw [map_add, map_one, hr₂, map_add, hxu₁],
        by rw [map_add, map_one, hr₁, map_add, hyu₂]⟩

/-- **Single-vector Kneser extension step** over an arbitrary local commutative ring `R` with
fraction field `F`, uniformly valid in all characteristics including `2`. Given `R`-submodules
`H, L` with `Q(H) ⊆ R` and `B(L, H) ⊆ R`, vectors `x, y ∈ L` with `Q x = Q y`, `y - x ∈ H`, equal
pairings against a submodule `S`, and dual vectors `u₁, u₂ ∈ H ∩ S⊥`, there exists a self-isometry
`g : Q.IsometryEquiv Q` carrying `x` to `y`, fixing `S` pointwise, and acting trivially on `L`
modulo `H` (for both `g` and `g.symm`). -/
theorem exists_isometryEquiv_single_kneser (Q : QuadraticForm F U)
    {L H S : Submodule R U}
    (hQ_H : ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q h)
    (hB_LH : ∀ z ∈ L, ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q.polarBilin z h)
    {x y : U} (hxL : x ∈ L) (hyL : y ∈ L) (hQxy : Q x = Q y) (hvH : y - x ∈ H)
    (hBxyS : ∀ s ∈ S, Q.polarBilin x s = Q.polarBilin y s)
    (hu₁ : ∃ u₁ ∈ H, Q.polarBilin x u₁ = 1 ∧ ∀ s ∈ S, Q.polarBilin s u₁ = 0)
    (hu₂ : ∃ u₂ ∈ H, Q.polarBilin y u₂ = 1 ∧ ∀ s ∈ S, Q.polarBilin s u₂ = 0) :
    ∃ g : Q.IsometryEquiv Q,
      g x = y ∧ (∀ s ∈ S, g s = s) ∧ (∀ z ∈ L, g z - z ∈ H) ∧ (∀ z ∈ L, g.symm z - z ∈ H) := by
  set v : U := y - x
  have hBxv : Q.polarBilin x v = -Q v := by
    have hy : Q y = Q x + Q v + Q.polarBilin x v := by
      rw [show y = x + v by simp [v], QuadraticMap.map_add Q, polarBilin_apply_apply]
    rw [hQxy] at hy; linear_combination -hy
  have hBSv : ∀ s ∈ S, Q.polarBilin s v = 0 := fun s hs ↦ by
    have h1 : Q.polarBilin s y = Q.polarBilin y s := polar_comm Q s y
    have h2 : Q.polarBilin s x = Q.polarBilin x s := polar_comm Q s x
    rw [show v = y - x by rfl, map_sub, h1, h2, hBxyS s hs, sub_self]
  obtain ⟨qv, hqv⟩ := hQ_H v hvH
  by_cases hunit : IsUnit qv
  · obtain ⟨qvU, rfl⟩ := hunit
    have hqv_ne : Q v ≠ 0 := by
      rw [← hqv]
      exact (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr qvU.ne_zero
    have hinv_qvU : (algebraMap R F (qvU : R))⁻¹ = algebraMap R F (↑qvU⁻¹ : R) := by
      symm; exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    have hmemH : ∀ z ∈ L, z - ((Q v)⁻¹ * Q.polarBilin z v) • v - z ∈ H := fun z hz ↦ by
      obtain ⟨r, hr⟩ := hB_LH z hz v hvH
      rw [sub_sub_cancel_left, ← neg_smul,
        show -((Q v)⁻¹ * Q.polarBilin z v) = algebraMap R F (-((↑qvU⁻¹ : R) * r)) by
          rw [← hqv, ← hr, map_neg, map_mul, hinv_qvU], algebraMap_smul]
      exact H.smul_mem _ hvH
    refine ⟨reflectionIsometryEquiv Q v hqv_ne, ?_, fun s hs ↦ ?_,
      fun z hz ↦ by rw [reflectionIsometryEquiv_apply]; exact hmemH z hz,
      fun z hz ↦ by rw [reflectionIsometryEquiv_symm_apply]; exact hmemH z hz⟩
    · rw [reflectionIsometryEquiv_apply, hBxv, mul_neg, inv_mul_cancel₀ hqv_ne,
        neg_one_smul, sub_neg_eq_add]; simp [v]
    · rw [reflectionIsometryEquiv_apply, hBSv s hs, mul_zero, zero_smul, sub_zero]
  · obtain ⟨u₁, hu₁H, hxu₁, hSu₁⟩ := hu₁
    obtain ⟨u₂, hu₂H, hyu₂, hSu₂⟩ := hu₂
    obtain ⟨u, huH, hSu, bxu, byu, hbxu_u, hbyu_u, hbxu, hbyu⟩ :=
      exists_joint_unit_dual hu₁H hxu₁ hSu₁ hu₂H hyu₂ hSu₂ (hB_LH x hxL) (hB_LH y hyL)
    obtain ⟨qu, hqu⟩ := hQ_H u huH
    obtain ⟨DU, hDU⟩ : IsUnit (qu * qv + bxu * byu) :=
      isUnit_add_of_not_isUnit_left (fun h ↦ hunit (isUnit_of_mul_isUnit_right h))
        (hbxu_u.mul hbyu_u)
    have hD_map : algebraMap R F (DU : R) = Q u * Q v + Q.polarBilin x u * Q.polarBilin y u := by
      rw [hDU, map_add, map_mul, map_mul, hqu, hqv, hbxu, hbyu]
    have hD_ne : Q u * Q v + Q.polarBilin x u * Q.polarBilin y u ≠ 0 := by
      rw [← hD_map]
      exact (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr DU.ne_zero
    have hBuv : Q.polarBilin u v = Q.polarBilin y u - Q.polarBilin x u := by
      have h1 : Q.polarBilin u y = Q.polarBilin y u := polar_comm Q u y
      have h2 : Q.polarBilin u x = Q.polarBilin x u := polar_comm Q u x
      rw [show v = y - x by rfl, map_sub, h1, h2]
    have hinvD : (Q u * Q v + Q.polarBilin x u * Q.polarBilin y u)⁻¹ = algebraMap R F (↑DU⁻¹) := by
      rw [← hD_map]; symm
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    refine ⟨rankTwoKneserIsometryEquiv Q u v (Q.polarBilin x u) (Q.polarBilin y u) hBuv hD_ne,
      ?_, fun s hs ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [rankTwoKneserIsometryEquiv_apply, rankTwoMap_apply, hBxv]
      have hc1 :
          (-(Q u * Q v + Q.polarBilin x u * Q.polarBilin y u)⁻¹ * Q v) * Q.polarBilin x u +
          (-(Q u * Q v + Q.polarBilin x u * Q.polarBilin y u)⁻¹ * Q.polarBilin x u) * (-Q v) =
            0 := by ring
      have hc2 :
          ((Q u * Q v + Q.polarBilin x u * Q.polarBilin y u)⁻¹ * Q.polarBilin y u) *
            Q.polarBilin x u +
          (-(Q u * Q v + Q.polarBilin x u * Q.polarBilin y u)⁻¹ * Q u) * (-Q v) = 1 := by
        field_simp [hD_ne]; ring
      rw [hc1, hc2, zero_smul, one_smul, add_zero]; simp [v]
    · rw [rankTwoKneserIsometryEquiv_apply, rankTwoMap_apply, hSu s hs, hBSv s hs]; simp
    · rw [rankTwoKneserIsometryEquiv_apply, hinvD, ← hqu, ← hqv, ← hbxu, ← hbyu,
        ← map_neg, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact rankTwoMap_sub_mem Q huH hvH hB_LH _ _ _ _ hz
    · rw [rankTwoKneserIsometryEquiv_symm_apply, hinvD, ← hqu, ← hqv, ← hbxu, ← hbyu,
        ← map_neg, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact rankTwoMap_sub_mem Q huH hvH hB_LH _ _ _ _ hz

/-- **Kneser's extension theorem** over an arbitrary local commutative ring `R` with fraction field
`F`, uniformly valid in all characteristics including `2`. Given `R`-submodules `H ≤ L` with
`Q(H) ⊆ R` and `B(L, H) ⊆ R`, finite families `x, y : Fin r → U` inside `L` with matching quadratic
values and polar pairings, `y i - x i ∈ H`, and dual families in `H`, there exists
`g : Q.IsometryEquiv Q` sending `x i` to `y i` for all `i` and acting trivially on `L` modulo `H`
(together with its inverse). -/
theorem exists_isometryEquiv_kneser_extension (Q : QuadraticForm F U)
    {L H : Submodule R U} (hH_le : H ≤ L)
    (hQ_H : ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q h)
    (hB_LH : ∀ z ∈ L, ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q.polarBilin z h)
    {r : ℕ} {x y : Fin r → U}
    (hxL : ∀ i, x i ∈ L) (hyL : ∀ i, y i ∈ L)
    (hQxy : ∀ i, Q (x i) = Q (y i))
    (hBxy : ∀ i j, Q.polarBilin (x i) (x j) = Q.polarBilin (y i) (y j))
    (hvH : ∀ i, y i - x i ∈ H)
    (hdux : ∀ i, ∃ u ∈ H, Q.polarBilin (x i) u = 1 ∧ ∀ j, j ≠ i → Q.polarBilin (x j) u = 0)
    (hduy : ∀ i, ∃ u ∈ H, Q.polarBilin (y i) u = 1 ∧ ∀ j, j ≠ i → Q.polarBilin (y j) u = 0) :
    ∃ g : Q.IsometryEquiv Q,
      (∀ i, g (x i) = y i) ∧ (∀ z ∈ L, g z - z ∈ H) ∧ (∀ z ∈ L, g.symm z - z ∈ H) := by
  induction r with
  | zero =>
    refine ⟨IsometryEquiv.refl Q, fun i ↦ Fin.elim0 i,
      fun z _ ↦ by change z - z ∈ H; rw [sub_self]; exact H.zero_mem,
      fun z _ ↦ by change z - z ∈ H; rw [sub_self]; exact H.zero_mem⟩
  | succ n ih =>
    let y' : Fin n → U := fun i ↦ y i.castSucc
    obtain ⟨g₁, hg₁_xy, hg₁_L, hg₁_symm_L⟩ := ih
      (fun i ↦ hxL i.castSucc) (fun i ↦ hyL i.castSucc)
      (fun i ↦ hQxy i.castSucc) (fun i j ↦ hBxy i.castSucc j.castSucc) (fun i ↦ hvH i.castSucc)
      (fun i ↦ let ⟨u, huH, h1, h0⟩ := hdux i.castSucc
        ⟨u, huH, h1, fun j hji ↦ h0 j.castSucc fun h ↦ hji (Fin.castSucc_injective n h)⟩)
      (fun i ↦ let ⟨u, huH, h1, h0⟩ := hduy i.castSucc
        ⟨u, huH, h1, fun j hji ↦ h0 j.castSucc fun h ↦ hji (Fin.castSucc_injective n h)⟩)
    have hg₁_mem_L : ∀ z ∈ L, g₁ z ∈ L := fun z hz ↦ by
      rw [show g₁ z = z + (g₁ z - z) by abel]; exact L.add_mem hz (hH_le (hg₁_L z hz))
    have hg₁_mem_H : ∀ h ∈ H, g₁ h ∈ H := fun h hh ↦ by
      rw [show g₁ h = h + (g₁ h - h) by abel]; exact H.add_mem hh (hg₁_L h (hH_le hh))
    set xn : U := g₁ (x (Fin.last n))
    set yn : U := y (Fin.last n)
    set S : Submodule R U := Submodule.span R (Set.range y')
    have hB_S : ∀ s ∈ S, Q.polarBilin xn s = Q.polarBilin yn s := fun s hs ↦ by
      induction hs using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        dsimp only [y', xn, yn]; conv_lhs => rw [← hg₁_xy i]
        simpa only [polarBilin_apply_apply] using
          (g₁.polar_apply (x (Fin.last n)) (x i.castSucc)).trans (hBxy (Fin.last n) i.castSucc)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | smul c a _ ha => rw [← IsScalarTower.algebraMap_smul F c a, map_smul, map_smul, ha]
    have hS_orth (u : U) (h0 : ∀ i : Fin n, Q.polarBilin (y' i) u = 0) :
        ∀ s ∈ S, Q.polarBilin s u = 0 := fun s hs ↦ by
      induction hs using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h0 i
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha =>
        rw [← IsScalarTower.algebraMap_smul F c a, map_smul, LinearMap.smul_apply, ha, smul_zero]
    have hu₁ : ∃ u₁ ∈ H, Q.polarBilin xn u₁ = 1 ∧ ∀ s ∈ S, Q.polarBilin s u₁ = 0 := by
      obtain ⟨u, huH, h1, h0⟩ := hdux (Fin.last n)
      refine ⟨g₁ u, hg₁_mem_H u huH,
        by simpa only [xn, polarBilin_apply_apply] using
          (g₁.polar_apply (x (Fin.last n)) u).trans h1, hS_orth (g₁ u) fun i ↦ by
        dsimp only [y']; rw [← hg₁_xy i]
        simpa only [polarBilin_apply_apply] using
          (g₁.polar_apply (x i.castSucc) u).trans (h0 i.castSucc (Fin.castSucc_ne_last i))⟩
    have hu₂ : ∃ u₂ ∈ H, Q.polarBilin yn u₂ = 1 ∧ ∀ s ∈ S, Q.polarBilin s u₂ = 0 := by
      obtain ⟨u, huH, h1, h0⟩ := hduy (Fin.last n)
      exact ⟨u, huH, h1, hS_orth u fun i ↦ h0 i.castSucc (Fin.castSucc_ne_last i)⟩
    have hvnH : yn - xn ∈ H := by
      rw [show yn - xn = (y (Fin.last n) - x (Fin.last n)) -
        (g₁ (x (Fin.last n)) - x (Fin.last n)) by dsimp only [xn, yn]; abel]
      exact H.sub_mem (hvH (Fin.last n)) (hg₁_L _ (hxL (Fin.last n)))
    obtain ⟨g₂, hg₂_xy, hg₂_S, hg₂_L, hg₂_symm_L⟩ :=
      exists_isometryEquiv_single_kneser Q hQ_H hB_LH (hg₁_mem_L _ (hxL (Fin.last n)))
        (hyL (Fin.last n)) (by rw [g₁.map_app, hQxy (Fin.last n)]) hvnH hB_S hu₁ hu₂
    refine ⟨g₁.trans g₂, fun i ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · refine Fin.lastCases hg₂_xy (fun j ↦ ?_) i
      change g₂ (g₁ (x j.castSucc)) = y j.castSucc
      rw [hg₁_xy j]; exact hg₂_S (y' j) (Submodule.subset_span ⟨j, rfl⟩)
    · change g₂ (g₁ z) - z ∈ H
      rw [show g₂ (g₁ z) - z = (g₂ (g₁ z) - g₁ z) + (g₁ z - z) by abel]
      exact H.add_mem (hg₂_L (g₁ z) (hg₁_mem_L z hz)) (hg₁_L z hz)
    · change g₁.symm (g₂.symm z) - z ∈ H
      have hg₂_symm_L' : g₂.symm z ∈ L := by
        rw [show g₂.symm z = z + (g₂.symm z - z) by abel]
        exact L.add_mem hz (hH_le (hg₂_symm_L z hz))
      rw [show g₁.symm (g₂.symm z) - z =
        (g₁.symm (g₂.symm z) - g₂.symm z) + (g₂.symm z - z) by abel]
      exact H.add_mem (hg₁_symm_L (g₂.symm z) hg₂_symm_L') (hg₂_symm_L z hz)

/-- **Kneser's extension theorem with dual-lattice preservation**: when `H` is characterized as the
polar dual of `L` (`w ∈ H ↔ ∀ z ∈ L, B(w, z) ∈ R`), the Kneser extension `g` automatically
preserves `H` in both directions. -/
theorem exists_isometryEquiv_kneser_extension_dual (Q : QuadraticForm F U)
    {L H : Submodule R U} (hH_le : H ≤ L)
    (hQ_H : ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q h)
    (hH_dual : ∀ w : U, w ∈ H ↔ ∀ z ∈ L, ∃ r : R, algebraMap R F r = Q.polarBilin w z)
    {r : ℕ} {x y : Fin r → U}
    (hxL : ∀ i, x i ∈ L) (hyL : ∀ i, y i ∈ L)
    (hQxy : ∀ i, Q (x i) = Q (y i))
    (hBxy : ∀ i j, Q.polarBilin (x i) (x j) = Q.polarBilin (y i) (y j))
    (hvH : ∀ i, y i - x i ∈ H)
    (hdux : ∀ i, ∃ u ∈ H, Q.polarBilin (x i) u = 1 ∧ ∀ j, j ≠ i → Q.polarBilin (x j) u = 0)
    (hduy : ∀ i, ∃ u ∈ H, Q.polarBilin (y i) u = 1 ∧ ∀ j, j ≠ i → Q.polarBilin (y j) u = 0) :
    ∃ g : Q.IsometryEquiv Q,
      (∀ i, g (x i) = y i) ∧ (∀ z ∈ L, g z - z ∈ H) ∧
      (∀ z ∈ L, g.symm z - z ∈ H) ∧ (∀ h ∈ H, g h ∈ H ∧ g.symm h ∈ H) := by
  have hB_LH : ∀ z ∈ L, ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q.polarBilin z h := fun z hz h hh ↦ by
    obtain ⟨r, hr⟩ := (hH_dual h).mp hh z hz
    exact ⟨r, by simpa only [polarBilin_apply_apply, polar_comm Q h z] using hr⟩
  obtain ⟨g, hxy, hgL, hgsymmL⟩ :=
    exists_isometryEquiv_kneser_extension Q hH_le hQ_H hB_LH hxL hyL hQxy hBxy hvH hdux hduy
  refine ⟨g, hxy, hgL, hgsymmL, fun h hh ↦ ⟨?_, ?_⟩⟩
  · rw [show g h = h + (g h - h) by abel]; exact H.add_mem hh (hgL h (hH_le hh))
  · rw [show g.symm h = h + (g.symm h - h) by abel]; exact H.add_mem hh (hgsymmL h (hH_le hh))

end LocalDomain

/-! ### Dual-lattice saturation and local orbits over PIDs and DVRs -/

section DualLatticePID

variable {R F U : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [AddCommGroup U] [Module R U] [Module F U] [IsScalarTower R F U]

/-- For a full `R`-lattice `H ≤ U` over a PID `R` and a quadratic form `Q` with nondegenerate polar
bilinear form `Q.polarBilin`, the dual lattice `LinearMap.BilinForm.dualSubmodule Q.polarBilin H` is
again a full `R`-lattice in `U` (and hence finite free over `R`). -/
theorem isLattice_dualSubmodule_polarBilin (Q : QuadraticForm F U)
    (hB : Q.polarBilin.Nondegenerate) (H : Submodule R U) [H.IsFullLattice F] :
    (LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H).IsFullLattice F := by
  classical
  have : Module.Finite F U := Module.Finite.of_isFullLattice (R := R) (A := F) H
  have : Module.Free R H := Submodule.IsLattice.free F H
  have : Module.Finite R H := Submodule.IsLattice.finite F H
  let bH := Module.Free.chooseBasis R H
  let bF := bH.extendOfIsFullLattice F
  have hdual : LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H =
      Submodule.span R (Set.range (LinearMap.BilinForm.dualBasis Q.polarBilin hB bF)) := by
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis Q.polarBilin hB bF,
      bH.span_range_extendOfIsFullLattice]
  rw [hdual]
  refine { toIsLattice := Submodule.IsLattice.of_fg F (Submodule.fg_span (Set.finite_range _))
           span_eq_top := ?_ }
  rw [Submodule.span_span_of_tower R]
  exact (LinearMap.BilinForm.dualBasis Q.polarBilin hB bF).span_eq

/-- Double duality for the symmetric polar bilinear form `Q.polarBilin`: if `H` is a full
`R`-lattice over a PID `R` and `Q.polarBilin` is nondegenerate, then the dual of the dual lattice
equals `H`. -/
theorem dualSubmodule_dualSubmodule_polarBilin (Q : QuadraticForm F U)
    (hB : Q.polarBilin.Nondegenerate) (H : Submodule R U) [H.IsFullLattice F] :
    LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin
      (LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H) = H := by
  have : Module.Free R H := Submodule.IsLattice.free F H
  have hsymm : LinearMap.BilinForm.flip Q.polarBilin = Q.polarBilin := by
    ext x y
    exact polar_comm Q y x
  have hdd := LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip (R := R) Q.polarBilin hB H
  rwa [hsymm] at hdd

/-- **Existence of dual basis vectors in `H` for a saturated embedding into `L_dual`**:
over a PID `R`, if `H ≤ U` is a full `R`-lattice, `Q.polarBilin` is nondegenerate, and
`X : (Fin r → R) →ₗ[R] LinearMap.BilinForm.dualSubmodule Q.polarBilin H` is an injective `R`-linear
map with torsion-free quotient, then there exist vectors `u : Fin r → U` in `H` satisfying
`Q.polarBilin (X (Pi.single i 1)) (u j) = δ_{ij}`. -/
theorem exists_dual_vectors_of_isTorsionFree_quotient_range (Q : QuadraticForm F U)
    (hB : Q.polarBilin.Nondegenerate) (H : Submodule R U) [H.IsFullLattice F]
    {r : ℕ} (X : (Fin r → R) →ₗ[R] LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H)
    (hX_inj : Function.Injective X)
    (hX_sat : Module.IsTorsionFree R
      ((LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H) ⧸ LinearMap.range X)) :
    ∀ i : Fin r, ∃ u ∈ H,
      Q.polarBilin (X (Pi.single i 1) : U) u = 1 ∧
      ∀ j : Fin r, j ≠ i → Q.polarBilin (X (Pi.single j 1) : U) u = 0 := by
  classical
  let Ldual : Submodule R U := LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H
  have hLlat : Ldual.IsFullLattice F := isLattice_dualSubmodule_polarBilin Q hB H
  have : Module.Finite R Ldual := Submodule.IsLattice.finite F Ldual
  have : Module.IsTorsionFree R Ldual := by
    have : Module.IsTorsionFree R U := Module.IsTorsionFree.trans_faithfulSMul R F U
    exact Ldual.subtype_injective.moduleIsTorsionFree Ldual.subtype (fun _ _ ↦ rfl)
  obtain ⟨T, hT⟩ :=
    (Submodule.exists_isCompl_iff_isTorsionFree_quotient (LinearMap.range X)).mpr hX_sat
  let p : Ldual →ₗ[R] LinearMap.range X := (LinearMap.range X).projectionOnto T hT
  let eX : (Fin r → R) ≃ₗ[R] LinearMap.range X := LinearEquiv.ofInjective X hX_inj
  have hdualH : LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin Ldual = H :=
    dualSubmodule_dualSubmodule_polarBilin Q hB H
  have hsurj := LinearMap.BilinForm.dualSubmoduleToDual_surjective (R := R) Q.polarBilin hB Ldual
  intro i
  let φ : Module.Dual R Ldual := (LinearMap.proj i).comp (eX.symm.toLinearMap.comp p)
  obtain ⟨⟨u, hu⟩, hφ⟩ := hsurj φ
  have hval (k : Fin r) : Q.polarBilin (X (Pi.single k 1) : U) u =
      algebraMap R F (if k = i then 1 else 0) := by
    have hmap := congrArg (algebraMap R F) (DFunLike.congr_fun hφ (X (Pi.single k 1)))
    simp only [LinearMap.BilinForm.dualSubmoduleToDual_apply_apply,
      LinearMap.BilinForm.dualSubmodulePairing_spec] at hmap
    have hp_eq : p (X (Pi.single k 1)) = eX (Pi.single k 1) :=
      Submodule.projectionOnto_apply_left hT ⟨X (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩
    have hφk : φ (X (Pi.single k 1)) = if k = i then 1 else 0 := by
      by_cases hki : k = i
      · subst hki; simp [φ, hp_eq]
      · simp [φ, hp_eq, hki]
    rw [hφk] at hmap
    simpa only [polarBilin_apply_apply, polar_comm Q u _] using hmap
  refine ⟨u, hdualH ▸ hu, by simpa using hval i, fun j hji ↦ by simpa [hji] using hval j⟩

end DualLatticePID

section LocalOrbitsDVR

variable {R F U : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [AddCommGroup U] [Module R U] [Module F U] [IsScalarTower R F U]

/-- **Local orbit classification for saturated embeddings into dual lattices over a DVR**
(uniformly valid in all residue and fraction-field characteristics, including `ℤ₂`).
Let `H ≤ U` be a full `R`-lattice with `Q(H) ⊆ R` and nondegenerate polar bilinear form
`B = Q.polarBilin`, and let `L_dual = LinearMap.BilinForm.dualSubmodule B H`. For any two saturated
`R`-linear embeddings `X, Y : (Fin r → R) →ₗ[R] L_dual` (injective with torsion-free quotient),
there exists an ambient isometry `g : Q.IsometryEquiv Q` preserving `H`, acting trivially on
`L_dual` modulo `H`, and intertwining `X` and `Y` (`∀ a, g (X a) = Y a`) if and only if
`∀ a, Q (X a) = Q (Y a) ∧ (X a : U) - (Y a : U) ∈ H`. -/
theorem exists_isometryEquiv_local_orbit_iff (Q : QuadraticForm F U)
    (hB : Q.polarBilin.Nondegenerate) (H : Submodule R U) [H.IsFullLattice F]
    (hQ_H : ∀ h ∈ H, ∃ r : R, algebraMap R F r = Q h)
    {r : ℕ} (X Y : (Fin r → R) →ₗ[R] LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H)
    (hX_inj : Function.Injective X)
    (hX_sat : Module.IsTorsionFree R
      ((LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H) ⧸ LinearMap.range X))
    (hY_inj : Function.Injective Y)
    (hY_sat : Module.IsTorsionFree R
      ((LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H) ⧸ LinearMap.range Y)) :
    (∃ g : Q.IsometryEquiv Q,
      (∀ h ∈ H, g h ∈ H ∧ g.symm h ∈ H) ∧
      (∀ z ∈ LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H, g z - z ∈ H) ∧
      (∀ a : Fin r → R, g (X a : U) = (Y a : U))) ↔
    (∀ a : Fin r → R, Q (X a : U) = Q (Y a : U) ∧ (X a : U) - (Y a : U) ∈ H) := by
  classical
  let Ldual : Submodule R U := LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin H
  constructor
  · rintro ⟨g, -, hgL, hXY⟩ a
    refine ⟨by rw [← hXY a, g.map_app], ?_⟩
    have hmem : g (X a : U) - (X a : U) ∈ H := hgL (X a : U) (X a).2
    rw [hXY a] at hmem
    have : (X a : U) - (Y a : U) = -((Y a : U) - (X a : U)) := by abel
    rw [this]
    exact H.neg_mem hmem
  · intro hcond
    have hH_le : H ≤ Ldual := fun h hh k hk ↦ by
      obtain ⟨r₁, hr₁⟩ := hQ_H (h + k) (H.add_mem hh hk)
      obtain ⟨r₂, hr₂⟩ := hQ_H h hh
      obtain ⟨r₃, hr₃⟩ := hQ_H k hk
      refine Submodule.mem_one.mpr ⟨r₁ - r₂ - r₃, ?_⟩
      rw [map_sub, map_sub, hr₁, hr₂, hr₃, polarBilin_apply_apply, polar]
    have hH_dual : ∀ w : U, w ∈ H ↔ ∀ z ∈ Ldual, ∃ c : R, algebraMap R F c = Q.polarBilin w z := by
      have hdd : LinearMap.BilinForm.dualSubmodule (R := R) Q.polarBilin Ldual = H :=
        dualSubmodule_dualSubmodule_polarBilin (R := R) Q hB H
      intro w
      rw [← hdd, LinearMap.BilinForm.mem_dualSubmodule]
      simp only [Submodule.mem_one]
    have hBxy : ∀ i j,
        Q.polarBilin (X (Pi.single i 1) : U) (X (Pi.single j 1) : U) =
        Q.polarBilin (Y (Pi.single i 1) : U) (Y (Pi.single j 1) : U) := fun i j ↦ by
      have hadd := (hcond (Pi.single i 1 + Pi.single j 1)).1
      simp only [map_add, Submodule.coe_add] at hadd
      simp only [polarBilin_apply_apply, polar, hadd,
        (hcond (Pi.single i 1)).1, (hcond (Pi.single j 1)).1]
    have hvH : ∀ i, (Y (Pi.single i 1) : U) - (X (Pi.single i 1) : U) ∈ H := fun i ↦ by
      have : (Y (Pi.single i 1) : U) - (X (Pi.single i 1) : U) =
          -((X (Pi.single i 1) : U) - (Y (Pi.single i 1) : U)) := by abel
      rw [this]
      exact H.neg_mem (hcond (Pi.single i 1)).2
    obtain ⟨g, hxy, hgL, -, hgH⟩ := exists_isometryEquiv_kneser_extension_dual Q hH_le hQ_H hH_dual
      (fun i ↦ (X (Pi.single i 1)).2) (fun i ↦ (Y (Pi.single i 1)).2)
      (fun i ↦ (hcond (Pi.single i 1)).1) hBxy hvH
      (exists_dual_vectors_of_isTorsionFree_quotient_range Q hB H X hX_inj hX_sat)
      (exists_dual_vectors_of_isTorsionFree_quotient_range Q hB H Y hY_inj hY_sat)
    refine ⟨g, hgH, hgL, fun a ↦ ?_⟩
    have ha : a = ∑ i : Fin r, a i • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← IsScalarTower.algebraMap_smul F (a i) (X (Pi.single i 1) : U),
      ← IsScalarTower.algebraMap_smul F (a i) (Y (Pi.single i 1) : U), map_smul, hxy i]

end LocalOrbitsDVR

/-! ### Concrete `[Nontrivial]` witnesses over the dyadic DVR `ℤ_(2)` -/

section Witnesses

/-- The standard binary hyperbolic quadratic form `Q(a, b) = a * b` on `Fin 2 → ℚ`. -/
def hyperbolicRatForm : QuadraticForm ℚ (Fin 2 → ℚ) where
  toFun v := v 0 * v 1
  toFun_smul a v := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ ℚ (fun v w ↦ v 0 * w 1 + v 1 * w 0)
      (fun x y z ↦ by simp only [Pi.add_apply]; ring)
      (fun a x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y z ↦ by simp only [Pi.add_apply]; ring)
      (fun a x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring),
      fun v w ↦ by simp only [Pi.add_apply, LinearMap.mk₂_apply]; ring⟩

/-- Explicit formula for `hyperbolicRatForm`. -/
theorem hyperbolicRatForm_def (v : Fin 2 → ℚ) : hyperbolicRatForm v = v 0 * v 1 := rfl

@[simp]
theorem hyperbolicRatForm_apply (v : Fin 2 → ℚ) : hyperbolicRatForm v = v 0 * v 1 := rfl

theorem hyperbolicRatForm_polarBilin_apply (v w : Fin 2 → ℚ) :
    hyperbolicRatForm.polarBilin v w = v 0 * w 1 + v 1 * w 0 := by
  simp only [polarBilin_apply_apply, polar, hyperbolicRatForm_apply, Pi.add_apply]; ring

private theorem hyperbolicRatForm_polarBilin_nondegenerate :
    hyperbolicRatForm.polarBilin.Nondegenerate := by
  have hsep : ∀ v : Fin 2 → ℚ, (∀ w, hyperbolicRatForm.polarBilin v w = 0) → v = 0 := fun v hv ↦ by
    ext i; fin_cases i
    · have h1 := hv ![0, 1]; rw [hyperbolicRatForm_polarBilin_apply] at h1; simpa using h1
    · have h0 := hv ![1, 0]; rw [hyperbolicRatForm_polarBilin_apply] at h0; simpa using h0
  exact ⟨hsep, fun v hv ↦ hsep v fun w ↦ by
    simpa only [polarBilin_apply_apply, polar_comm hyperbolicRatForm v w] using hv w⟩

/-- The prime ideal `(2) ⊂ ℤ`. -/
abbrev twoPrimeIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

/-- Primality of the ideal `(2) ⊂ ℤ`. -/
instance : twoPrimeIdeal.IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two

private lemma twoPrimeIdeal_ne_bot : twoPrimeIdeal ≠ ⊥ := fun h ↦
  (by norm_num : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton 2)))

/-- The dyadic localization `ℤ_(2) = Localization.AtPrime (Ideal.span {(2 : ℤ)})`, a DVR of residue
characteristic `2` with fraction field `ℚ`. -/
abbrev TwoLocal : Type := Localization.AtPrime twoPrimeIdeal

/-- Discrete valuation ring structure on `TwoLocal`. -/
noncomputable instance : IsDiscreteValuationRing TwoLocal :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ twoPrimeIdeal_ne_bot _

/-- Canonical `TwoLocal`-algebra structure on `ℚ`. -/
noncomputable instance : Algebra TwoLocal ℚ :=
  (IsLocalization.liftAlgHom
    (M := twoPrimeIdeal.primeCompl) (S := TwoLocal) (f := Algebra.ofId ℤ ℚ)
    (fun y ↦ isUnit_iff_ne_zero.mpr <| by
      have hy0 : (y : ℤ) ≠ 0 := fun h ↦ y.2 (h.symm ▸ twoPrimeIdeal.zero_mem)
      simpa using hy0)).toRingHom.toAlgebra

/-- Compatibility of scalar multiplication along `ℤ → TwoLocal → ℚ`. -/
instance : IsScalarTower ℤ TwoLocal ℚ :=
  ⟨fun z a q ↦ by
    simp only [Algebra.smul_def, zsmul_eq_mul, map_mul, map_intCast, eq_intCast, mul_assoc]⟩

/-- Identification of `ℚ` as the fraction field of `TwoLocal`. -/
instance : IsFractionRing TwoLocal ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization twoPrimeIdeal.primeCompl TwoLocal ℚ

/-- Coordinatewise `TwoLocal`-module structure on `Fin 2 → ℚ`. -/
noncomputable instance : Module TwoLocal (Fin 2 → ℚ) :=
  Module.compHom (Fin 2 → ℚ) (algebraMap TwoLocal ℚ)

/-- Compatibility of scalar multiplication along `TwoLocal → ℚ` on `Fin 2 → ℚ`. -/
instance : IsScalarTower TwoLocal ℚ (Fin 2 → ℚ) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private lemma twoLocal_smul_apply (r : TwoLocal) (v : Fin 2 → ℚ) (i : Fin 2) :
    (r • v) i = algebraMap TwoLocal ℚ r * v i := rfl

private lemma half_not_mem_range_twoLocal :
    ¬ ∃ r : TwoLocal, algebraMap TwoLocal ℚ r = (1 / 2 : ℚ) := by
  rintro ⟨r, hr⟩
  obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq twoPrimeIdeal.primeCompl r
  have hmul : algebraMap TwoLocal ℚ (IsLocalization.mk' TwoLocal z s) *
      algebraMap ℤ ℚ (s : ℤ) = algebraMap ℤ ℚ z := by
    rw [IsScalarTower.algebraMap_apply ℤ TwoLocal ℚ (s : ℤ), ← map_mul, mul_comm,
      IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply ℤ TwoLocal ℚ z]
  rw [hr] at hmul
  have h2z : (s : ℤ) = 2 * z := by
    have : (1 / 2 : ℚ) * (s : ℤ) = z := by simpa using hmul
    exact_mod_cast (by linarith : ((s : ℤ) : ℚ) = 2 * (z : ℚ))
  exact s.2 (h2z ▸ Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)

/-- Full `ℤ_(2)`-lattice `H = ℤ_(2)(2, 0) ⊕ ℤ_(2)(0, 1)` inside `ℚ²` for `Q(a, b) = a * b`. -/
private noncomputable def twoLocalHyperbolicLattice : Submodule TwoLocal (Fin 2 → ℚ) :=
  Submodule.span TwoLocal ({![2, 0], ![0, 1]} : Set (Fin 2 → ℚ))

private lemma twoLocalHyperbolicLattice_isLattice :
    twoLocalHyperbolicLattice.IsFullLattice ℚ where
  toIsLattice := Submodule.IsLattice.of_fg ℚ (Submodule.fg_span (Set.toFinite _))
  span_eq_top := by
    rw [twoLocalHyperbolicLattice, Submodule.span_span_of_tower TwoLocal, eq_top_iff]
    intro v _
    rw [show v = (v 0 / 2) • (![2, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) by
      ext i; fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_twoLocalHyperbolicLattice_iff (v : Fin 2 → ℚ) :
    v ∈ twoLocalHyperbolicLattice ↔
      (∃ r : TwoLocal, algebraMap TwoLocal ℚ r = v 0 / 2) ∧
      (∃ s : TwoLocal, algebraMap TwoLocal ℚ s = v 1) := by
  rw [twoLocalHyperbolicLattice, Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ?_⟩⟩
  · have h0 := congrFun hab 0
    simp only [Pi.add_apply, twoLocal_smul_apply, Matrix.cons_val_zero, mul_zero, add_zero] at h0
    linarith
  · simpa [Algebra.smul_def] using congrFun hab 1
  · ext i; fin_cases i
    · change algebraMap TwoLocal ℚ a * 2 + algebraMap TwoLocal ℚ b * 0 = v 0; rw [ha]; ring
    · change algebraMap TwoLocal ℚ a * 0 + algebraMap TwoLocal ℚ b * 1 = v 1; rw [hb]; ring

private lemma twoLocalHyperbolicLattice_Q_integral :
    ∀ h ∈ twoLocalHyperbolicLattice,
      ∃ r : TwoLocal, algebraMap TwoLocal ℚ r = hyperbolicRatForm h := fun h hh ↦ by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_twoLocalHyperbolicLattice_iff h).mp hh
  exact ⟨2 * a * b, by rw [map_mul, map_mul, map_ofNat, ha, hb, hyperbolicRatForm_apply]; ring⟩

private lemma mem_twoLocalDual_iff (v : Fin 2 → ℚ) :
    v ∈ LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin
      twoLocalHyperbolicLattice ↔
      (∃ r : TwoLocal, algebraMap TwoLocal ℚ r = v 0) ∧
      (∃ s : TwoLocal, algebraMap TwoLocal ℚ s = 2 * v 1) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  refine ⟨fun hv ↦ ?_, fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ y hy ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_one.mp (hv ![0, 1] (Submodule.subset_span (by simp)))
    obtain ⟨s, hs⟩ := Submodule.mem_one.mp (hv ![2, 0] (Submodule.subset_span (by simp)))
    rw [hyperbolicRatForm_polarBilin_apply] at hr hs
    exact ⟨⟨r, by simpa using hr⟩, ⟨s, by simp at hs; linarith⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_twoLocalHyperbolicLattice_iff y).mp hy
    exact Submodule.mem_one.mpr ⟨r * b + s * a, by
      rw [map_add, map_mul, map_mul, hr, hs, ha, hb, hyperbolicRatForm_polarBilin_apply]; ring⟩

/-- Injectivity and saturation of a rank-`1` embedding `a ↦ a 0 • v` into `L_dual` when `v 0` is a
unit in `ℤ_(2)`. -/
private lemma rankOne_twoLocal_inj_sat
    (v : LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin
      twoLocalHyperbolicLattice)
    (u : TwoLocalˣ) (hu : algebraMap TwoLocal ℚ (u : TwoLocal) = (v : Fin 2 → ℚ) 0) :
    let X : (Fin 1 → TwoLocal) →ₗ[TwoLocal]
        LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin
          twoLocalHyperbolicLattice :=
      (LinearMap.proj (0 : Fin 1)).smulRight v
    Function.Injective X ∧
    Module.IsTorsionFree TwoLocal
      ((LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin
        twoLocalHyperbolicLattice) ⧸ LinearMap.range X) := by
  intro X
  have hv0_ne : (v : Fin 2 → ℚ) 0 ≠ 0 := by
    rw [← hu]
    exact (map_ne_zero_iff (algebraMap TwoLocal ℚ) (IsFractionRing.injective TwoLocal ℚ)).mpr
      u.ne_zero
  have hu_inv : algebraMap TwoLocal ℚ (↑u⁻¹ : TwoLocal) * (v : Fin 2 → ℚ) 0 = 1 := by
    rw [← hu, ← map_mul, Units.inv_mul, map_one]
  refine ⟨fun a b hab ↦ ?_, Submodule.isTorsionFree_quotient_of_smul_mem _ fun c z hc ⟨a, ha⟩ ↦ ?_⟩
  · ext i; fin_cases i
    have h0 : algebraMap TwoLocal ℚ (a 0) * (v : Fin 2 → ℚ) 0 =
        algebraMap TwoLocal ℚ (b 0) * (v : Fin 2 → ℚ) 0 := by
      simpa [X, Algebra.smul_def] using congrFun (congrArg Subtype.val hab) 0
    exact IsFractionRing.injective TwoLocal ℚ (mul_right_cancel₀ hv0_ne h0)
  · have hc_ne : algebraMap TwoLocal ℚ c ≠ 0 :=
      (map_ne_zero_iff (algebraMap TwoLocal ℚ) (IsFractionRing.injective TwoLocal ℚ)).mpr hc
    have h0 : algebraMap TwoLocal ℚ (a 0) * (v : Fin 2 → ℚ) 0 =
        algebraMap TwoLocal ℚ c * (z : Fin 2 → ℚ) 0 := by
      simpa [X, Algebra.smul_def] using congrFun (congrArg Subtype.val ha) 0
    have h1 : algebraMap TwoLocal ℚ (a 0) * (v : Fin 2 → ℚ) 1 =
        algebraMap TwoLocal ℚ c * (z : Fin 2 → ℚ) 1 := by
      simpa [X, Algebra.smul_def] using congrFun (congrArg Subtype.val ha) 1
    obtain ⟨r, hr⟩ := ((mem_twoLocalDual_iff z.1).mp z.2).1
    refine ⟨fun _ ↦ (↑u⁻¹ : TwoLocal) * r, Subtype.ext <| funext fun i ↦ ?_⟩
    fin_cases i
    · change algebraMap TwoLocal ℚ ((↑u⁻¹ : TwoLocal) * r) * (v : Fin 2 → ℚ) 0 = (z : Fin 2 → ℚ) 0
      rw [map_mul, hr]; linear_combination (z : Fin 2 → ℚ) 0 * hu_inv
    · have hz1 : (z : Fin 2 → ℚ) 1 * (v : Fin 2 → ℚ) 0 = (z : Fin 2 → ℚ) 0 * (v : Fin 2 → ℚ) 1 :=
        mul_left_cancel₀ hc_ne
          (by linear_combination (v : Fin 2 → ℚ) 1 * h0 - (v : Fin 2 → ℚ) 0 * h1)
      change algebraMap TwoLocal ℚ ((↑u⁻¹ : TwoLocal) * r) * (v : Fin 2 → ℚ) 1 = (z : Fin 2 → ℚ) 1
      rw [map_mul, hr]
      have hmul := congrArg (algebraMap TwoLocal ℚ (↑u⁻¹ : TwoLocal) * ·) hz1
      linear_combination (z : Fin 2 → ℚ) 1 * hu_inv - hmul

/-- **Positive dyadic witness (residue characteristic `2`)**: on `(ℚ², Q(a, b) = a * b)` over
`ℤ_(2)`, for `H = ℤ_(2)(2, 0) ⊕ ℤ_(2)(0, 1)` and `L_dual = ℤ_(2)(1, 0) ⊕ ℤ_(2)(0, 1/2)`, the two
distinct saturated rank-`1` embeddings `a ↦ a • (1, 1/2)` and `a ↦ a • (3, 1/6)` share the same
quadratic form `a ↦ (1/2) a²` and satisfy `(3, 1/6) - (1, 1/2) = (2, -1/3) ∈ H`, so Kneser's
local orbit theorem produces an `H`-preserving congruence isometry `g` intertwining them. -/
theorem exists_isometryEquiv_local_orbit_twoLocal_witness :
    ∃ (H : Submodule TwoLocal (Fin 2 → ℚ))
      (X Y : (Fin 1 → TwoLocal) →ₗ[TwoLocal]
        LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H),
      H.IsLattice ℚ ∧ Function.Injective X ∧
      Module.IsTorsionFree TwoLocal
        ((LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H) ⧸
          LinearMap.range X) ∧
      Function.Injective Y ∧
      Module.IsTorsionFree TwoLocal
        ((LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H) ⧸
          LinearMap.range Y) ∧
      X ≠ Y ∧
      ∃ g : hyperbolicRatForm.IsometryEquiv hyperbolicRatForm,
        (∀ h ∈ H, g h ∈ H ∧ g.symm h ∈ H) ∧
        (∀ z ∈ LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H,
          g z - z ∈ H) ∧
        (∀ a : Fin 1 → TwoLocal, g (X a : Fin 2 → ℚ) = (Y a : Fin 2 → ℚ)) := by
  let H := twoLocalHyperbolicLattice
  let Ldual := LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H
  have h3_mem : (3 : ℤ) ∈ twoPrimeIdeal.primeCompl := fun h3 ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3; omega
  obtain ⟨u3, hu3⟩ := IsLocalization.map_units TwoLocal (⟨3, h3_mem⟩ : twoPrimeIdeal.primeCompl)
  have hu3_val : algebraMap TwoLocal ℚ (u3 : TwoLocal) = (3 : ℚ) := by
    rw [hu3, ← IsScalarTower.algebraMap_apply ℤ TwoLocal ℚ 3]; norm_num
  have hu3_inv : algebraMap TwoLocal ℚ (↑u3⁻¹ : TwoLocal) = (1 / 3 : ℚ) := by
    have hmul : algebraMap TwoLocal ℚ (↑u3⁻¹ : TwoLocal) * (3 : ℚ) = 1 := by
      rw [← hu3_val, ← map_mul, Units.inv_mul, map_one]
    linarith
  let v1 : Ldual := ⟨![1, 1 / 2], (mem_twoLocalDual_iff _).mpr ⟨⟨1, by simp⟩, ⟨1, by norm_num⟩⟩⟩
  let v2 : Ldual := ⟨![3, 1 / 6],
    (mem_twoLocalDual_iff _).mpr ⟨⟨3, map_ofNat _ 3⟩, ⟨↑u3⁻¹, by rw [hu3_inv]; norm_num⟩⟩⟩
  let X : (Fin 1 → TwoLocal) →ₗ[TwoLocal] Ldual := (LinearMap.proj (0 : Fin 1)).smulRight v1
  let Y : (Fin 1 → TwoLocal) →ₗ[TwoLocal] Ldual := (LinearMap.proj (0 : Fin 1)).smulRight v2
  obtain ⟨hX_inj, hX_sat⟩ := rankOne_twoLocal_inj_sat v1 1 (by simp [v1])
  obtain ⟨hY_inj, hY_sat⟩ := rankOne_twoLocal_inj_sat v2 u3 (by simpa [v2] using hu3_val)
  have hXY_ne : X ≠ Y := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val (LinearMap.congr_fun h (fun _ ↦ 1))) 0
    simp only [X, Y, v1, v2, LinearMap.smulRight_apply, LinearMap.proj_apply, one_smul,
      Matrix.cons_val_zero] at h0
    norm_num at h0
  have hcond : ∀ a : Fin 1 → TwoLocal,
      hyperbolicRatForm (X a : Fin 2 → ℚ) = hyperbolicRatForm (Y a : Fin 2 → ℚ) ∧
      (X a : Fin 2 → ℚ) - (Y a : Fin 2 → ℚ) ∈ H := fun a ↦ by
    refine ⟨?_, (mem_twoLocalHyperbolicLattice_iff _).mpr ⟨⟨-a 0, ?_⟩, ⟨↑u3⁻¹ * a 0, ?_⟩⟩⟩
    · simp only [X, Y, v1, v2, hyperbolicRatForm_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, Submodule.coe_smul_of_tower, twoLocal_smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [X, Y, v1, v2, Pi.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Submodule.coe_smul_of_tower, twoLocal_smul_apply, Matrix.cons_val_zero, map_neg]; ring
    · simp only [X, Y, v1, v2, Pi.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Submodule.coe_smul_of_tower, twoLocal_smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_mul, hu3_inv]; ring
  have hHlat : H.IsFullLattice ℚ := twoLocalHyperbolicLattice_isLattice
  obtain ⟨g, hgH, hgL, hgXY⟩ :=
    (exists_isometryEquiv_local_orbit_iff hyperbolicRatForm
      hyperbolicRatForm_polarBilin_nondegenerate
      H twoLocalHyperbolicLattice_Q_integral X Y hX_inj hX_sat hY_inj hY_sat).mpr hcond
  exact ⟨H, X, Y, hHlat.toIsLattice, hX_inj, hX_sat, hY_inj, hY_sat, hXY_ne, g, hgH, hgL, hgXY⟩

/-- **Negative dyadic witness (quadratic-norm obstruction)**: over `ℤ_(2)` on the same hyperbolic
lattice `H`, the saturated rank-`1` embeddings generated by `(1, 1/2)` and `(1, -1/2)` agree modulo
`H` yet have distinct quadratic values `1/2 ≠ -1/2`, so no ambient isometry intertwines them. -/
theorem not_exists_isometryEquiv_local_orbit_norm_mismatch_witness :
    ∃ (H : Submodule TwoLocal (Fin 2 → ℚ))
      (X Y : (Fin 1 → TwoLocal) →ₗ[TwoLocal]
        LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H),
      H.IsLattice ℚ ∧
      (∀ a : Fin 1 → TwoLocal, (X a : Fin 2 → ℚ) - (Y a : Fin 2 → ℚ) ∈ H) ∧
      ¬ ∃ g : hyperbolicRatForm.IsometryEquiv hyperbolicRatForm,
          ∀ a : Fin 1 → TwoLocal, g (X a : Fin 2 → ℚ) = (Y a : Fin 2 → ℚ) := by
  let H := twoLocalHyperbolicLattice
  let Ldual := LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H
  let X : (Fin 1 → TwoLocal) →ₗ[TwoLocal] Ldual := (LinearMap.proj (0 : Fin 1)).smulRight
    ⟨![1, 1 / 2], (mem_twoLocalDual_iff _).mpr ⟨⟨1, by simp⟩, ⟨1, by norm_num⟩⟩⟩
  let Y : (Fin 1 → TwoLocal) →ₗ[TwoLocal] Ldual := (LinearMap.proj (0 : Fin 1)).smulRight
    ⟨![1, -1 / 2], (mem_twoLocalDual_iff _).mpr ⟨⟨1, by simp⟩, ⟨-1, by norm_num⟩⟩⟩
  refine ⟨H, X, Y, twoLocalHyperbolicLattice_isLattice.toIsLattice, fun a ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · refine (mem_twoLocalHyperbolicLattice_iff _).mpr ⟨⟨0, by simp [X, Y]⟩, ⟨a 0, ?_⟩⟩
    simp only [X, Y, Pi.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Submodule.coe_smul_of_tower, twoLocal_smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · have hQ := congrArg hyperbolicRatForm (hg (fun _ ↦ 1))
    rw [g.map_app] at hQ
    simp only [X, Y, hyperbolicRatForm_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at hQ
    norm_num at hQ

/-- **Negative dyadic witness (congruence-coset obstruction)**: over `ℤ_(2)` on the same hyperbolic
lattice `H`, the saturated rank-`1` embeddings generated by `(1, 0)` and `(0, 1/2)` share quadratic
value `0`, yet `(1, 0) - (0, 1/2) ∉ H`, so no congruence isometry intertwines them. -/
theorem not_exists_isometryEquiv_local_orbit_coset_mismatch_witness :
    ∃ (H : Submodule TwoLocal (Fin 2 → ℚ))
      (X Y : (Fin 1 → TwoLocal) →ₗ[TwoLocal]
        LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H),
      H.IsLattice ℚ ∧
      (∀ a : Fin 1 → TwoLocal,
        hyperbolicRatForm (X a : Fin 2 → ℚ) = hyperbolicRatForm (Y a : Fin 2 → ℚ)) ∧
      ¬ ∃ g : hyperbolicRatForm.IsometryEquiv hyperbolicRatForm,
          (∀ z ∈ LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H,
            g z - z ∈ H) ∧
          (∀ a : Fin 1 → TwoLocal, g (X a : Fin 2 → ℚ) = (Y a : Fin 2 → ℚ)) := by
  let H := twoLocalHyperbolicLattice
  let Ldual := LinearMap.BilinForm.dualSubmodule (R := TwoLocal) hyperbolicRatForm.polarBilin H
  let X : (Fin 1 → TwoLocal) →ₗ[TwoLocal] Ldual := (LinearMap.proj (0 : Fin 1)).smulRight
    ⟨![1, 0], (mem_twoLocalDual_iff _).mpr ⟨⟨1, by simp⟩, ⟨0, by norm_num⟩⟩⟩
  let Y : (Fin 1 → TwoLocal) →ₗ[TwoLocal] Ldual := (LinearMap.proj (0 : Fin 1)).smulRight
    ⟨![0, 1 / 2], (mem_twoLocalDual_iff _).mpr ⟨⟨0, by simp⟩, ⟨1, by norm_num⟩⟩⟩
  refine ⟨H, X, Y, twoLocalHyperbolicLattice_isLattice.toIsLattice,
    fun a ↦ by simp [X, Y, hyperbolicRatForm_apply], fun ⟨g, hgL, hgXY⟩ ↦ ?_⟩
  have hmem : g (X (fun _ ↦ 1) : Fin 2 → ℚ) - (X (fun _ ↦ 1) : Fin 2 → ℚ) ∈ H :=
    hgL _ (X (fun _ ↦ 1)).2
  rw [hgXY (fun _ ↦ 1), mem_twoLocalHyperbolicLattice_iff] at hmem
  obtain ⟨⟨r, hr⟩, -⟩ := hmem
  refine half_not_mem_range_twoLocal ⟨-r, ?_⟩
  rw [map_neg, hr]
  simp only [X, Y, Pi.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, one_smul,
    Matrix.cons_val_zero]
  norm_num

end Witnesses

end QuadraticMap
