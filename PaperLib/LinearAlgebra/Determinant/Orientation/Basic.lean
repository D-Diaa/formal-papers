/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Exact
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Ray
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Determinant-Line Rays, Intrinsic Positivity Pairing, and Short Exact Bridges

For a finite free module $M$ of rank $n = \mathrm{rank}_R(M)$ over a strictly linearly ordered
commutative ring $R$, orientations of $M$ admit both a dual determinant-line ray realization in
$(\det_R M)^* = \mathrm{Hom}_R(\bigwedge_R^n M, R)$ via `exteriorPower.alternatingMapLinearEquiv`
(`PaperLib.Orientation.detLineDualRayEquiv`, valid for any $R$-module $M$) and a primal
determinant-line ray realization in $\det_R M = \bigwedge_R^n M$
(`PaperLib.Orientation.toDetLineRay`, bundled as `PaperLib.Orientation.detLineRayEquiv`),
including rank zero where $\bigwedge_R^0 M \simeq_R R$ carries two distinct rays $+[1]$ and
$-[1]$. All results are proved unconditionally under standard Lean axioms.

We establish the relative orientation sign (`PaperLib.Orientation.relSign`), the intrinsic
positivity pairing (`PaperLib.Orientation.rayOfNeZero_eq_toDetLineRay_iff`), covariance under
`LinearEquiv.detLineCongr` (`PaperLib.Orientation.map_detLineCongr_toDetLineRay`), and unification
of field-level and ring-level short exact orientations
(`PaperLib.Orientation.shortExactLeft_eq_kerOfExact`, alongside `Orientation.shortExact_eq_ofExact`
from `TauCeti.LinearAlgebra.Orientation.ShortExact`) with the `TauCeti.detLineShortExactEquiv` ray
bridge (`PaperLib.Orientation.rayOfNeZero_detLineShortExactEquiv_tmul`).

## Main declarations

- `PaperLib.Module.Basis.exteriorPower_ιMulti_ne_zero`: the top exterior product of any
  `Fin n`-indexed basis over a nontrivial commutative ring is nonzero (including $n = 0$).
- `PaperLib.Orientation.relSign`: relative sign in $\mathbb{Z}^\times$ comparing two orientations.
- `PaperLib.Orientation.detLineDualRayEquiv`: equivalence between orientations of $M$ and rays in
  $(\det_R M)^*$.
- `PaperLib.Orientation.toDetLineRay`, `PaperLib.Orientation.detLineRayEquiv`: primal
  determinant-line ray of an orientation of a finite free module and its equivalence with
  $\mathrm{Ray}_R(\det_R M)$.
- `PaperLib.Orientation.rayOfNeZero_eq_toDetLineRay_iff`: intrinsic positivity pairing
  characterization.
- `PaperLib.Orientation.map_detLineCongr_toDetLineRay`: covariance under
  `LinearEquiv.detLineCongr`.
- `PaperLib.Orientation.shortExactLeft_eq_kerOfExact`,
  `PaperLib.Orientation.rayOfNeZero_detLineShortExactEquiv_tmul`: short exact unification and
  `TauCeti.detLineShortExactEquiv` bridge.

## References

* [W. Greub, *Multilinear Algebra*][greub_1978] (1978), Springer,
  doi:10.1007/978-1-4613-9425-9.
* [F. F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves. I:
  Preliminaries on det and Div*][knudsen_mumford_1976] (1976), Mathematica Scandinavica,
  doi:10.7146/math.scand.a-11642.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer, doi:10.1007/978-1-4613-0041-0.
* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer,
  doi:10.1007/978-1-4419-9982-5.

## Tags

determinant line, exterior power, orientation, positive ray, short exact sequence
-/

public section
noncomputable section

open Module TensorProduct

namespace PaperLib

section BasisTopWedge

variable {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Over a nontrivial commutative ring $R$, the pure exterior product $b_0 \wedge \dots \wedge
b_{n-1} \in \bigwedge_R^n M$ of any $\mathrm{Fin}\,n$-indexed basis $b$ of $M$ is nonzero
(including in rank $n = 0$). -/
theorem Module.Basis.exteriorPower_ιMulti_ne_zero (b : Basis (Fin n) R M) :
    exteriorPower.ιMulti R n ⇑b ≠ 0 := by
  intro h
  have h1 : b.exteriorPowerTopEquiv (exteriorPower.ιMulti R n ⇑b) = 0 := by rw [h, map_zero]
  rw [Basis.exteriorPowerTopEquiv_apply_ιMulti, Basis.det_self] at h1
  exact one_ne_zero h1

end BasisTopWedge

namespace Orientation

/-! ### Relative orientation signs -/

section RelSignSemiring

variable {R M N : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {ι ι' : Type*}

/-- The relative sign in $\mathbb{Z}^\times$ comparing two orientations $o_1, o_2$ of $M$ on the
same index type $\iota$: equal to $+1$ when $o_1 = o_2$ and $-1$ otherwise. -/
def relSign (o₁ o₂ : _root_.Orientation R M ι) : ℤˣ := by
  classical
  exact if o₁ = o₂ then 1 else -1

/-- Classical definition of `PaperLib.Orientation.relSign` via equality of orientations. -/
theorem relSign_def (o₁ o₂ : _root_.Orientation R M ι) [Decidable (o₁ = o₂)] :
    relSign o₁ o₂ = if o₁ = o₂ then 1 else -1 := by
  dsimp only [relSign]
  split_ifs <;> rfl

/-- `relSign o₁ o₂ = 1` if and only if `o₁ = o₂`. -/
@[simp, grind =]
theorem relSign_eq_one_iff {o₁ o₂ : _root_.Orientation R M ι} :
    relSign o₁ o₂ = 1 ↔ o₁ = o₂ := by
  classical
  rw [relSign_def]
  split_ifs with h
  · simp [h]
  · exact iff_of_false (by decide) h

/-- `relSign o₁ o₂ = -1` if and only if `o₁ ≠ o₂`. -/
@[simp, grind =]
theorem relSign_eq_neg_one_iff {o₁ o₂ : _root_.Orientation R M ι} :
    relSign o₁ o₂ = -1 ↔ o₁ ≠ o₂ := by
  classical
  rw [relSign_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · simp [h]

/-- Every orientation has relative sign `1` against itself. -/
@[simp]
theorem relSign_self (o : _root_.Orientation R M ι) : relSign o o = 1 :=
  relSign_eq_one_iff.mpr rfl

/-- Relative orientation sign is symmetric in its two arguments. -/
theorem relSign_comm (o₁ o₂ : _root_.Orientation R M ι) : relSign o₁ o₂ = relSign o₂ o₁ := by
  by_cases h : o₁ = o₂
  · subst h; rfl
  · rw [relSign_eq_neg_one_iff.mpr h, relSign_eq_neg_one_iff.mpr (Ne.symm h)]

/-- Relative orientation sign is invariant under linear equivalences `e : M ≃ₗ[R] N`. -/
@[simp]
theorem relSign_map (e : M ≃ₗ[R] N) (o₁ o₂ : _root_.Orientation R M ι) :
    relSign (_root_.Orientation.map ι e o₁) (_root_.Orientation.map ι e o₂) =
      relSign o₁ o₂ := by
  classical
  rw [relSign_def, relSign_def, (_root_.Orientation.map ι e).injective.eq_iff]

/-- Relative orientation sign is invariant under index reindexing along `e : ι ≃ ι'`. -/
@[simp]
theorem relSign_reindex (e : ι ≃ ι') (o₁ o₂ : _root_.Orientation R M ι) :
    relSign (_root_.Orientation.reindex R M e o₁) (_root_.Orientation.reindex R M e o₂) =
      relSign o₁ o₂ := by
  classical
  rw [relSign_def, relSign_def, (_root_.Orientation.reindex R M e).injective.eq_iff]

end RelSignSemiring

section RelSignLinearOrder

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- Against the orientation of a finite basis $b$, `PaperLib.Orientation.relSign` agrees with
`Orientation.signBasis`. -/
@[simp]
theorem relSign_basis_orientation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (o : _root_.Orientation R M ι) (b : Basis ι R M) :
    relSign o b.orientation = o.signBasis b := by
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · simp
  · rw [_root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation,
      relSign_eq_neg_one_iff]
    exact (Module.Ray.ne_neg_self b.orientation).symm

/-- For any finite basis $b$ of $M$, the relative sign between two orientations factors as the
product of their relative signs against $b$. -/
theorem relSign_eq_signBasis_mul_signBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (o₁ o₂ : _root_.Orientation R M ι) (b : Basis ι R M) :
    relSign o₁ o₂ = o₁.signBasis b * o₂.signBasis b := by
  rcases b.orientation_eq_or_eq_neg o₁ with rfl | rfl <;>
    rcases b.orientation_eq_or_eq_neg o₂ with rfl | rfl
  · simp
  · rw [_root_.Orientation.signBasis_orientation, _root_.Orientation.signBasis_neg,
      _root_.Orientation.signBasis_orientation, mul_neg, mul_one, relSign_eq_neg_one_iff]
    exact Module.Ray.ne_neg_self b.orientation
  · rw [_root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation,
      neg_mul, one_mul, relSign_eq_neg_one_iff]
    exact (Module.Ray.ne_neg_self b.orientation).symm
  · simp

section FiniteFreeRelSign

variable [Module.Free R M] [Module.Finite R M] {n : ℕ}

/-- Reversing the left orientation negates `PaperLib.Orientation.relSign` when
`finrank R M = n`. -/
theorem relSign_neg_left_of_finrank_eq (o₁ o₂ : _root_.Orientation R M (Fin n))
    (hm : finrank R M = n) :
    relSign (-o₁) o₂ = -relSign o₁ o₂ := by
  let b := finBasisOfFinrankEq R M hm
  rw [relSign_eq_signBasis_mul_signBasis (-o₁) o₂ b,
    relSign_eq_signBasis_mul_signBasis o₁ o₂ b, _root_.Orientation.signBasis_neg, neg_mul]

/-- Reversing the right orientation negates `PaperLib.Orientation.relSign` when
`finrank R M = n`. -/
theorem relSign_neg_right_of_finrank_eq (o₁ o₂ : _root_.Orientation R M (Fin n))
    (hm : finrank R M = n) :
    relSign o₁ (-o₂) = -relSign o₁ o₂ := by
  rw [relSign_comm, relSign_neg_left_of_finrank_eq o₂ o₁ hm, relSign_comm]

/-- Reversing the left orientation negates `PaperLib.Orientation.relSign`. -/
@[simp]
theorem relSign_neg_left (o₁ o₂ : _root_.Orientation R M (Fin (finrank R M))) :
    relSign (-o₁) o₂ = -relSign o₁ o₂ :=
  relSign_neg_left_of_finrank_eq o₁ o₂ rfl

/-- Reversing the right orientation negates `PaperLib.Orientation.relSign`. -/
@[simp]
theorem relSign_neg_right (o₁ o₂ : _root_.Orientation R M (Fin (finrank R M))) :
    relSign o₁ (-o₂) = -relSign o₁ o₂ :=
  relSign_neg_right_of_finrank_eq o₁ o₂ rfl

end FiniteFreeRelSign

end RelSignLinearOrder

/-! ### Dual determinant-line rays -/

section DualDetLineRay

variable {R M N : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Canonical equivalence between orientations of an $R$-module $M$ indexed by
$\mathrm{Fin}(\mathrm{rank}_R M)$ and positive rays in the dual determinant line
$(\det_R M)^* = \mathrm{Hom}_R(\det_R M, R)$, induced by `exteriorPower.alternatingMapLinearEquiv`.
-/
def detLineDualRayEquiv :
    _root_.Orientation R M (Fin (finrank R M)) ≃ Module.Ray R (Dual R (TauCeti.detLine R M)) :=
  Module.Ray.map exteriorPower.alternatingMapLinearEquiv

/-- Definitional formula for `PaperLib.Orientation.detLineDualRayEquiv`. -/
theorem detLineDualRayEquiv_def :
    (detLineDualRayEquiv (R := R) (M := M)) =
      Module.Ray.map exteriorPower.alternatingMapLinearEquiv := by
  rfl

/-- Applying `PaperLib.Orientation.detLineDualRayEquiv` maps `rayOfNeZero` via
`exteriorPower.alternatingMapLinearEquiv`. -/
@[simp, grind =]
theorem detLineDualRayEquiv_apply (α : M [⋀^Fin (finrank R M)]→ₗ[R] R) (hα : α ≠ 0) :
    detLineDualRayEquiv (rayOfNeZero R α hα) =
      rayOfNeZero R (exteriorPower.alternatingMapLinearEquiv α)
        (exteriorPower.alternatingMapLinearEquiv.map_ne_zero_iff.2 hα) := by
  rfl

/-- Applying `PaperLib.Orientation.detLineDualRayEquiv.symm` maps `rayOfNeZero` via
`exteriorPower.alternatingMapLinearEquiv.symm`. -/
@[simp, grind =]
theorem detLineDualRayEquiv_symm_apply (ψ : Dual R (TauCeti.detLine R M)) (hψ : ψ ≠ 0) :
    detLineDualRayEquiv.symm (rayOfNeZero R ψ hψ) =
      rayOfNeZero R (exteriorPower.alternatingMapLinearEquiv.symm ψ)
        (exteriorPower.alternatingMapLinearEquiv.symm.map_ne_zero_iff.2 hψ) := by
  rfl

/-- `PaperLib.Orientation.detLineDualRayEquiv` commutes with negation. -/
@[simp]
theorem detLineDualRayEquiv_neg (o : _root_.Orientation R M (Fin (finrank R M))) :
    detLineDualRayEquiv (-o) = -detLineDualRayEquiv o := by
  rw [detLineDualRayEquiv_def, Module.Ray.map_neg]

/-- `PaperLib.Orientation.detLineDualRayEquiv.symm` commutes with negation. -/
@[simp]
theorem detLineDualRayEquiv_symm_neg (r : Module.Ray R (Dual R (TauCeti.detLine R M))) :
    detLineDualRayEquiv.symm (-r) = -detLineDualRayEquiv.symm r := by
  rw [detLineDualRayEquiv_def, Module.Ray.map_symm, Module.Ray.map_neg]

/-- `PaperLib.Orientation.detLineDualRayEquiv` commutes with scaling by a unit `u : Rˣ`. -/
@[simp]
theorem detLineDualRayEquiv_units_smul (u : Rˣ)
    (o : _root_.Orientation R M (Fin (finrank R M))) :
    detLineDualRayEquiv (u • o) = u • detLineDualRayEquiv o := by
  rw [detLineDualRayEquiv_def, Module.Ray.map_units_smul]

/-- `PaperLib.Orientation.detLineDualRayEquiv.symm` commutes with scaling by a unit `u : Rˣ`. -/
@[simp]
theorem detLineDualRayEquiv_symm_units_smul (u : Rˣ)
    (r : Module.Ray R (Dual R (TauCeti.detLine R M))) :
    detLineDualRayEquiv.symm (u • r) = u • detLineDualRayEquiv.symm r := by
  rw [detLineDualRayEquiv_def, Module.Ray.map_symm, Module.Ray.map_units_smul]

/-- Naturality of `PaperLib.Orientation.detLineDualRayEquiv` under an $R$-linear equivalence
$e : M \simeq_R N$. -/
theorem map_detLineCongr_symm_dualMap_detLineDualRayEquiv (e : M ≃ₗ[R] N)
    (o : _root_.Orientation R M (Fin (finrank R M))) :
    Module.Ray.map (LinearEquiv.detLineCongr e).symm.dualMap (detLineDualRayEquiv o) =
      detLineDualRayEquiv (_root_.Orientation.reindex R N (finCongr e.finrank_eq)
        (_root_.Orientation.map (Fin (finrank R M)) e o)) := by
  induction o using Module.Ray.ind with
  | h α hα =>
    simp only [detLineDualRayEquiv_apply, Module.Ray.map_apply, _root_.Orientation.map_apply,
      _root_.Orientation.reindex_apply]
    congr 1
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.dualMap_apply,
      LinearEquiv.detLineCongr_symm, LinearEquiv.detLineCongr_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.domDomCongr_apply,
      AlternatingMap.compLinearMap_apply]
    rfl

end DualDetLineRay

/-! ### Primal determinant-line rays, intrinsic positivity pairing, and covariance -/

section BasisAltDetLine

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def basisAltDetLineEquiv {n : ℕ} (b : Basis (Fin n) R M) :
    (M [⋀^Fin n]→ₗ[R] R) ≃ₗ[R] ⋀[R]^n M :=
  LinearEquiv.ofLinearMap
    (b.exteriorPowerTopEquiv.symm.toLinearMap.comp
      ((LinearMap.applyₗ (R := R) (exteriorPower.ιMulti R n ⇑b)).comp
        exteriorPower.alternatingMapLinearEquiv.toLinearMap))
    ((LinearMap.toSpanSingleton R (M [⋀^Fin n]→ₗ[R] R) b.det).comp
      b.exteriorPowerTopEquiv.toLinearMap)
    (by
      refine LinearMap.ext fun η ↦ ?_
      obtain ⟨c, rfl⟩ := b.exists_smul_ιMulti_eq η
      simp [Basis.det_self])
    (by
      refine LinearMap.ext fun α ↦ ?_
      simpa [LinearMap.toSpanSingleton_apply, Basis.det_self] using
        (α.eq_smul_basis_det b).symm)

private lemma basisAltDetLineEquiv_apply {n : ℕ} (b : Basis (Fin n) R M)
    (α : M [⋀^Fin n]→ₗ[R] R) :
    basisAltDetLineEquiv b α = (α ⇑b) • exteriorPower.ιMulti R n ⇑b := by
  simp [basisAltDetLineEquiv]

end BasisAltDetLine

section PrimalDetLineRay

variable {R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The signed top wedge $\varepsilon(o, b) \cdot (b_0 \wedge \dots \wedge b_{n-1})$ of any
$\mathrm{Fin}\,n$-basis $b$ is nonzero. -/
theorem signBasis_smul_ιMulti_ne_zero {n : ℕ} (o : _root_.Orientation R M (Fin n))
    (b : Basis (Fin n) R M) :
    ((o.signBasis b : ℤ) : R) • exteriorPower.ιMulti R n ⇑b ≠ 0 := by
  intro h
  have h1 : b.exteriorPowerTopEquiv (((o.signBasis b : ℤ) : R) • exteriorPower.ιMulti R n ⇑b) =
      0 := by rw [h, map_zero]
  rw [map_smul, Basis.exteriorPowerTopEquiv_apply_ιMulti, Basis.det_self, smul_eq_mul,
    mul_one] at h1
  exact Int.cast_ne_zero.mpr (Units.ne_zero (o.signBasis b)) h1

/-- The signed determinant form $\varepsilon(o, b) \cdot \det_b$ of any $\mathrm{Fin}\,n$-basis $b$
is nonzero. -/
theorem signBasis_smul_det_ne_zero {n : ℕ} (o : _root_.Orientation R M (Fin n))
    (b : Basis (Fin n) R M) :
    ((o.signBasis b : ℤ) : R) • b.det ≠ 0 :=
  smul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero (o.signBasis b))) b.det_ne_zero

/-- The ray generated by the signed determinant form $\varepsilon(o, b) \cdot \det_b$ equals the
orientation $o$. -/
theorem rayOfNeZero_signBasis_smul_det {n : ℕ} (o : _root_.Orientation R M (Fin n))
    (b : Basis (Fin n) R M) :
    rayOfNeZero R (((o.signBasis b : ℤ) : R) • b.det) (signBasis_smul_det_ne_zero o b) = o := by
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · simp only [_root_.Orientation.signBasis_orientation, Units.val_one, Int.cast_one]
    dsimp only [Basis.orientation]
    rw [ray_eq_iff]
    simpa using SameRay.rfl
  · simp only [_root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    dsimp only [Basis.orientation]
    rw [neg_rayOfNeZero, ray_eq_iff, neg_smul, one_smul]

section FiniteFreePrimal

variable [Module.Free R M] [Module.Finite R M]

/-- The **primal determinant-line ray** $\rho_M(o) \in \mathrm{Ray}_R(\det_R M)$ of an orientation
$o$ of a finite free $R$-module $M$, generated by
$\varepsilon(o, b) \cdot (b_0 \wedge \dots \wedge b_{n-1})$ for any basis $b$ of $M$. -/
def toDetLineRay (o : _root_.Orientation R M (Fin (finrank R M))) :
    Module.Ray R (TauCeti.detLine R M) :=
  rayOfNeZero R
    (((o.signBasis (finBasis R M) : ℤ) : R) • exteriorPower.ιMulti R (finrank R M) ⇑(finBasis R M))
    (signBasis_smul_ιMulti_ne_zero o (finBasis R M))

/-- Definitional formula for `PaperLib.Orientation.toDetLineRay` in `Module.finBasis R M`. -/
theorem toDetLineRay_def (o : _root_.Orientation R M (Fin (finrank R M))) :
    toDetLineRay o =
      rayOfNeZero R
        (((o.signBasis (finBasis R M) : ℤ) : R) •
          exteriorPower.ιMulti R (finrank R M) ⇑(finBasis R M))
        (signBasis_smul_ιMulti_ne_zero o (finBasis R M)) := by
  rfl

/-- **Basis-independence of the primal determinant-line ray**: for every basis $b$ of $M$ indexed by
$\mathrm{Fin}(\mathrm{rank}_R M)$, $\rho_M(o)$ is the ray generated by
$\varepsilon(o, b) \cdot (b_0 \wedge \dots \wedge b_{n-1})$. -/
theorem toDetLineRay_eq_rayOfNeZero (o : _root_.Orientation R M (Fin (finrank R M)))
    (b : Basis (Fin (finrank R M)) R M) :
    toDetLineRay o =
      rayOfNeZero R (((o.signBasis b : ℤ) : R) • exteriorPower.ιMulti R (finrank R M) ⇑b)
        (signBasis_smul_ιMulti_ne_zero o b) := by
  let b₀ := finBasis R M
  rw [toDetLineRay_def, ray_eq_iff, b₀.exteriorPower_ιMulti_eq_det_smul ⇑b, smul_smul]
  refine sameRay_smul_smul_of_mul_nonneg ?_
  have hpos := o.signBasis_mul_det_mul_pos b₀ b
  convert hpos.le using 1
  ring

private lemma toDetLineRay_eq_rayMap_basisAltDetLineEquiv
    (b : Basis (Fin (finrank R M)) R M) (o : _root_.Orientation R M (Fin (finrank R M))) :
    toDetLineRay o = Module.Ray.map (basisAltDetLineEquiv b) o := by
  conv_rhs => rw [← rayOfNeZero_signBasis_smul_det o b]
  rw [toDetLineRay_eq_rayOfNeZero o b, Module.Ray.map_apply]
  congr 1
  rw [basisAltDetLineEquiv_apply, smul_apply, Basis.det_self, smul_eq_mul, mul_one]

/-- The primal determinant-line ray of a basis orientation $[b]$ is the ray of the basis wedge
$b_0 \wedge \dots \wedge b_{n-1}$. -/
@[simp]
theorem toDetLineRay_basis_orientation (b : Basis (Fin (finrank R M)) R M) :
    toDetLineRay b.orientation =
      rayOfNeZero R (exteriorPower.ιMulti R (finrank R M) ⇑b)
        (PaperLib.Module.Basis.exteriorPower_ιMulti_ne_zero b) := by
  rw [toDetLineRay_eq_rayOfNeZero b.orientation b]
  simp

/-- Reversing an orientation negates its primal determinant-line ray. -/
@[simp, grind =]
theorem toDetLineRay_neg (o : _root_.Orientation R M (Fin (finrank R M))) :
    toDetLineRay (-o) = -toDetLineRay o := by
  rw [toDetLineRay_eq_rayMap_basisAltDetLineEquiv (finBasis R M),
    toDetLineRay_eq_rayMap_basisAltDetLineEquiv (finBasis R M), Module.Ray.map_neg]

/-- Scaling an orientation by a unit scales its primal determinant-line ray. -/
@[simp, grind =]
theorem toDetLineRay_units_smul (u : Rˣ) (o : _root_.Orientation R M (Fin (finrank R M))) :
    toDetLineRay (u • o) = u • toDetLineRay o :=
  Module.Ray.units_smul_of_map_neg (F := toDetLineRay) toDetLineRay_neg u o

/-- Canonical equivalence between orientations of a finite free $R$-module $M$ indexed by
$\mathrm{Fin}(\mathrm{rank}_R M)$ and rays in its primal determinant line $\det_R M$. -/
def detLineRayEquiv :
    _root_.Orientation R M (Fin (finrank R M)) ≃ Module.Ray R (TauCeti.detLine R M) where
  toFun := toDetLineRay
  invFun := (Module.Ray.map (basisAltDetLineEquiv (finBasis R M))).symm
  left_inv o := by
    rw [toDetLineRay_eq_rayMap_basisAltDetLineEquiv (finBasis R M)]
    exact (Module.Ray.map (basisAltDetLineEquiv (finBasis R M))).left_inv o
  right_inv r := by
    rw [toDetLineRay_eq_rayMap_basisAltDetLineEquiv (finBasis R M)]
    exact (Module.Ray.map (basisAltDetLineEquiv (finBasis R M))).right_inv r

/-- Applying `PaperLib.Orientation.detLineRayEquiv` evaluates
`PaperLib.Orientation.toDetLineRay`. -/
@[simp, grind =]
theorem detLineRayEquiv_apply (o : _root_.Orientation R M (Fin (finrank R M))) :
    detLineRayEquiv o = toDetLineRay o := by
  rfl

/-- Explicit inverse evaluation of `PaperLib.Orientation.detLineRayEquiv` in an arbitrary basis $b$
of $M$. -/
theorem detLineRayEquiv_symm_apply_of_basis (b : Basis (Fin (finrank R M)) R M)
    (η : TauCeti.detLine R M) (hη : η ≠ 0) :
    detLineRayEquiv.symm (rayOfNeZero R η hη) =
      rayOfNeZero R (b.exteriorPowerTopEquiv η • b.det)
        (smul_ne_zero (b.exteriorPowerTopEquiv.map_ne_zero_iff.2 hη) b.det_ne_zero) := by
  apply detLineRayEquiv.injective
  rw [Equiv.apply_symm_apply, detLineRayEquiv_apply,
    toDetLineRay_eq_rayMap_basisAltDetLineEquiv b, Module.Ray.map_apply]
  congr 1
  simpa [basisAltDetLineEquiv_apply, Basis.det_self] using
    ((Basis.exteriorPowerTopEquiv_symm_apply b (b.exteriorPowerTopEquiv η)).symm.trans
      (b.exteriorPowerTopEquiv.symm_apply_apply η)).symm

/-- Explicit inverse evaluation of `PaperLib.Orientation.detLineRayEquiv` on
`rayOfNeZero R η hη`. -/
theorem detLineRayEquiv_symm_apply (η : TauCeti.detLine R M) (hη : η ≠ 0) :
    detLineRayEquiv.symm (rayOfNeZero R η hη) =
      rayOfNeZero R ((finBasis R M).exteriorPowerTopEquiv η • (finBasis R M).det)
        (smul_ne_zero ((finBasis R M).exteriorPowerTopEquiv.map_ne_zero_iff.2 hη)
          (finBasis R M).det_ne_zero) :=
  detLineRayEquiv_symm_apply_of_basis (finBasis R M) η hη

/-- Applying `PaperLib.Orientation.detLineRayEquiv.symm` to `toDetLineRay o` recovers `o`. -/
@[simp]
theorem detLineRayEquiv_symm_toDetLineRay (o : _root_.Orientation R M (Fin (finrank R M))) :
    detLineRayEquiv.symm (toDetLineRay o) = o :=
  detLineRayEquiv.symm_apply_apply o

/-- Applying `PaperLib.Orientation.detLineRayEquiv.symm` to the ray of the top wedge of a basis `b`
recovers `b.orientation`. -/
@[simp]
theorem detLineRayEquiv_symm_rayOfNeZero_ιMulti (b : Basis (Fin (finrank R M)) R M)
    (hb : exteriorPower.ιMulti R (finrank R M) ⇑b ≠ 0) :
    detLineRayEquiv.symm (rayOfNeZero R (exteriorPower.ιMulti R (finrank R M) ⇑b) hb) =
      b.orientation := by
  have hray :
      rayOfNeZero R (exteriorPower.ιMulti R (finrank R M) ⇑b) hb =
        toDetLineRay b.orientation := by
    rw [toDetLineRay_basis_orientation]
  rw [hray, detLineRayEquiv_symm_toDetLineRay]

/-- `PaperLib.Orientation.detLineRayEquiv.symm` commutes with negation. -/
@[simp]
theorem detLineRayEquiv_symm_neg (r : Module.Ray R (TauCeti.detLine R M)) :
    detLineRayEquiv.symm (-r) = -detLineRayEquiv.symm r := by
  apply detLineRayEquiv.injective
  rw [Equiv.apply_symm_apply, detLineRayEquiv_apply, toDetLineRay_neg, ← detLineRayEquiv_apply,
    Equiv.apply_symm_apply]

/-- `PaperLib.Orientation.detLineRayEquiv.symm` commutes with scaling by a unit `u : Rˣ`. -/
@[simp]
theorem detLineRayEquiv_symm_units_smul (u : Rˣ) (r : Module.Ray R (TauCeti.detLine R M)) :
    detLineRayEquiv.symm (u • r) = u • detLineRayEquiv.symm r :=
  Module.Ray.units_smul_of_map_neg (F := detLineRayEquiv.symm) detLineRayEquiv_symm_neg u r

/-- **Intrinsic positivity pairing characterization**: for any orientation $o$ of a finite free
$R$-module $M$, any nonzero alternating form $\alpha$ representing $o$, and any nonzero top exterior
element $\eta \in \det_R M$, $\mathrm{ray}(\eta) = \rho_M(o)$ if and only if
$0 < \Lambda_M(\alpha)(\eta)$. -/
theorem rayOfNeZero_eq_toDetLineRay_iff (o : _root_.Orientation R M (Fin (finrank R M)))
    {α : M [⋀^Fin (finrank R M)]→ₗ[R] R} (hα : α ≠ 0) (ho : rayOfNeZero R α hα = o)
    {η : TauCeti.detLine R M} (hη : η ≠ 0) :
    rayOfNeZero R η hη = toDetLineRay o ↔ 0 < exteriorPower.alternatingMapLinearEquiv α η := by
  let b := finBasis R M
  have hs0 : ((o.signBasis b : ℤ) : R) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero (o.signBasis b))
  have hss : ((o.signBasis b : ℤ) : R) * ((o.signBasis b : ℤ) : R) = 1 :=
    o.signBasis_cast_mul_self b
  have hαb : SameRay R α (((o.signBasis b : ℤ) : R) • b.det) :=
    (ray_eq_iff hα (signBasis_smul_det_ne_zero o b)).1
      (ho.trans (rayOfNeZero_signBasis_smul_det o b).symm)
  obtain ⟨r₁, r₂, hr₁, hr₂, hrα⟩ := hαb.exists_pos hα (signBasis_smul_det_ne_zero o b)
  obtain ⟨c, rfl⟩ := b.exists_smul_ιMulti_eq η
  have hc0 : c ≠ 0 := fun hc ↦ hη (by simp [hc])
  have hsc0 : ((o.signBasis b : ℤ) : R) * c ≠ 0 := mul_ne_zero hs0 hc0
  have hpair : r₁ * exteriorPower.alternatingMapLinearEquiv α (c • exteriorPower.ιMulti R _ ⇑b) =
      r₂ * (((o.signBasis b : ℤ) : R) * c) := by
    have heval := congrArg
      (fun φ : M [⋀^Fin (finrank R M)]→ₗ[R] R ↦
        exteriorPower.alternatingMapLinearEquiv φ (c • exteriorPower.ιMulti R _ ⇑b)) hrα
    simpa [Basis.det_self, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using heval
  have hpos_iff :
      0 < exteriorPower.alternatingMapLinearEquiv α (c • exteriorPower.ιMulti R _ ⇑b) ↔
        0 < ((o.signBasis b : ℤ) : R) * c := by
    rw [← mul_pos_iff_of_pos_left hr₁, hpair, mul_pos_iff_of_pos_left hr₂]
  rw [toDetLineRay_eq_rayOfNeZero o b, ray_eq_iff,
    ← SameRay.sameRay_map_iff b.exteriorPowerTopEquiv, map_smul, map_smul,
    Basis.exteriorPowerTopEquiv_apply_ιMulti, Basis.det_self, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, hpos_iff]
  have hcs : c = (((o.signBasis b : ℤ) : R) * c) • ((o.signBasis b : ℤ) : R) := by
    calc c = 1 * c := (one_mul c).symm
      _ = (((o.signBasis b : ℤ) : R) * ((o.signBasis b : ℤ) : R)) * c := by rw [hss]
      _ = (((o.signBasis b : ℤ) : R) * c) • ((o.signBasis b : ℤ) : R) := by
        rw [smul_eq_mul]; ring
  conv_lhs => rw [hcs]
  exact sameRay_smul_left_iff_of_ne hs0 hsc0

/-- Dual-ray form of the intrinsic positivity pairing: if $\psi \in (\det_R M)^*$ represents
`PaperLib.Orientation.detLineDualRayEquiv o`, then $\eta \neq 0$ represents `toDetLineRay o` iff
$0 < \psi(\eta)$. -/
theorem rayOfNeZero_eq_toDetLineRay_iff_dual (o : _root_.Orientation R M (Fin (finrank R M)))
    {ψ : Dual R (TauCeti.detLine R M)} (hψ : ψ ≠ 0)
    (hψo : rayOfNeZero R ψ hψ = detLineDualRayEquiv o) {η : TauCeti.detLine R M} (hη : η ≠ 0) :
    rayOfNeZero R η hη = toDetLineRay o ↔ 0 < ψ η := by
  have hα : exteriorPower.alternatingMapLinearEquiv.symm ψ ≠ 0 :=
    exteriorPower.alternatingMapLinearEquiv.symm.map_ne_zero_iff.2 hψ
  have ho : rayOfNeZero R (exteriorPower.alternatingMapLinearEquiv.symm ψ) hα = o := by
    simpa [detLineDualRayEquiv_symm_apply] using congrArg detLineDualRayEquiv.symm hψo
  simpa using rayOfNeZero_eq_toDetLineRay_iff o hα ho hη

/-- Converse dual-primal positivity pairing: if $\eta \in \det_R M$ represents `toDetLineRay o`,
then $\psi \neq 0$ represents `PaperLib.Orientation.detLineDualRayEquiv o` iff
$0 < \psi(\eta)$. -/
theorem rayOfNeZero_eq_detLineDualRayEquiv_iff (o : _root_.Orientation R M (Fin (finrank R M)))
    {η : TauCeti.detLine R M} (hη : η ≠ 0) (hηo : rayOfNeZero R η hη = toDetLineRay o)
    {ψ : Dual R (TauCeti.detLine R M)} (hψ : ψ ≠ 0) :
    rayOfNeZero R ψ hψ = detLineDualRayEquiv o ↔ 0 < ψ η := by
  let o' := detLineDualRayEquiv.symm (rayOfNeZero R ψ hψ)
  have hψo' : rayOfNeZero R ψ hψ = detLineDualRayEquiv o' :=
    (detLineDualRayEquiv.apply_symm_apply _).symm
  refine ⟨fun hψo ↦ (rayOfNeZero_eq_toDetLineRay_iff_dual o hψ hψo hη).1 hηo, fun hpos ↦ ?_⟩
  have hηo' : rayOfNeZero R η hη = toDetLineRay o' :=
    (rayOfNeZero_eq_toDetLineRay_iff_dual o' hψ hψo' hη).2 hpos
  exact detLineRayEquiv.injective (hηo.symm.trans hηo') ▸ hψo'

end FiniteFreePrimal

section Covariance

variable [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

/-- **Covariance of primal determinant-line rays under linear equivalences**: for every $R$-linear
isomorphism $e : M \simeq_R N$, `LinearEquiv.detLineCongr e` maps `toDetLineRay o` to the primal
determinant-line ray of the transported and reindexed orientation on $N$. -/
theorem map_detLineCongr_toDetLineRay (e : M ≃ₗ[R] N)
    (o : _root_.Orientation R M (Fin (finrank R M))) :
    Module.Ray.map (LinearEquiv.detLineCongr e) (toDetLineRay o) =
      toDetLineRay (_root_.Orientation.reindex R N (finCongr e.finrank_eq)
        (_root_.Orientation.map (Fin (finrank R M)) e o)) := by
  let b := finBasis R M
  have hbase : Module.Ray.map (LinearEquiv.detLineCongr e) (toDetLineRay b.orientation) =
      toDetLineRay (_root_.Orientation.reindex R N (finCongr e.finrank_eq)
        (_root_.Orientation.map (Fin (finrank R M)) e b.orientation)) := by
    let bN : Basis (Fin (finrank R N)) R N := (b.map e).reindex (finCongr e.finrank_eq)
    have hbN_orient : bN.orientation = _root_.Orientation.reindex R N (finCongr e.finrank_eq)
        (_root_.Orientation.map (Fin (finrank R M)) e b.orientation) := by
      rw [Basis.orientation_reindex, Basis.orientation_map]
    have hbN_coe : ⇑bN = ⇑e ∘ ⇑b ∘ Fin.cast e.finrank_eq.symm := by funext i; simp [bN]
    rw [← hbN_orient, toDetLineRay_basis_orientation, toDetLineRay_basis_orientation,
      Module.Ray.map_apply]
    congr 1
    rw [LinearEquiv.detLineCongr_ιMulti, hbN_coe]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact hbase
  · simp only [toDetLineRay_neg, Module.Ray.map_neg, _root_.Orientation.map_neg,
      _root_.Orientation.reindex_neg, hbase]

end Covariance

end PrimalDetLineRay

/-! ### Short exact unification and the `TauCeti.detLineShortExactEquiv` bridge -/

section ShortExactBridge

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K U] [FiniteDimensional K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} {a c : ℕ}
  (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)

private lemma coe_ιMulti_reindex_finCongr {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m n : ℕ} (hmn : m = n) (B : Basis (Fin m) R M) :
    (exteriorPower.ιMulti R n ⇑(B.reindex (finCongr hmn)) : ExteriorAlgebra R M) =
      ExteriorAlgebra.ιMulti R m ⇑B := by
  have hcoe : ⇑(B.reindex (finCongr hmn)) = ⇑B ∘ Fin.cast hmn.symm := by funext k; simp
  rw [exteriorPower.ιMulti_apply_coe, hcoe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]

/-- For nonzero $\eta_U \in \det_K U$ and $\eta_W \in \det_K W$, their image under
`TauCeti.detLineShortExactEquiv` is nonzero. -/
theorem detLineShortExactEquiv_tmul_ne_zero {ηU : TauCeti.detLine K U} {ηW : TauCeti.detLine K W}
    (hηU : ηU ≠ 0) (hηW : ηW ≠ 0) :
    TauCeti.detLineShortExactEquiv hf hfg hg (ηU ⊗ₜ ηW) ≠ 0 :=
  (TauCeti.detLineShortExactEquiv hf hfg hg).map_ne_zero_iff.2 (TauCeti.tmul_ne_zero hηU hηW)

section ShortExactOrdered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Unification of subspace short exact orientations**: `Orientation.shortExactLeft` coincides
with `Orientation.kerOfExact`. -/
theorem shortExactLeft_eq_kerOfExact (ha : finrank K U = a) (hc : finrank K W = c)
    (oV : _root_.Orientation K V (Fin (a + c))) (oW : _root_.Orientation K W (Fin c)) :
    _root_.Orientation.shortExactLeft hf hfg hg ha hc oV oW =
      _root_.Orientation.kerOfExact hf hfg hg oV oW ha hc := by
  rw [_root_.Orientation.shortExactLeft_eq_iff, _root_.Orientation.shortExact_eq_ofExact,
    _root_.Orientation.ofExact_kerOfExact]

/-- **Determinant-line bridge for short exact sequences**: if $\eta_U \in \det_K U$ represents
`toDetLineRay oU` and $\eta_W \in \det_K W$ represents `toDetLineRay oW`, then the ray of
`TauCeti.detLineShortExactEquiv hf hfg hg (ηU ⊗ₜ ηW)` in $\det_K V$ equals the primal
determinant-line ray of the reindexed subspace-first orientation `Orientation.shortExact`. -/
theorem rayOfNeZero_detLineShortExactEquiv_tmul [FiniteDimensional K V]
    (oU : _root_.Orientation K U (Fin (finrank K U)))
    (oW : _root_.Orientation K W (Fin (finrank K W)))
    {ηU : TauCeti.detLine K U} (hηU : ηU ≠ 0) (hoU : rayOfNeZero K ηU hηU = toDetLineRay oU)
    {ηW : TauCeti.detLine K W} (hηW : ηW ≠ 0) (hoW : rayOfNeZero K ηW hηW = toDetLineRay oW) :
    rayOfNeZero K (TauCeti.detLineShortExactEquiv hf hfg hg (ηU ⊗ₜ ηW))
        (detLineShortExactEquiv_tmul_ne_zero hf hfg hg hηU hηW) =
      toDetLineRay (_root_.Orientation.reindex K V (finCongr (hfg.finrank_eq_add hf hg).symm)
        (_root_.Orientation.shortExact hf hfg hg oU oW rfl rfl)) := by
  let bU := finBasis K U
  let bW := finBasis K W
  obtain ⟨s, B, hs, hB⟩ := Basis.exists_coe_eq_append_lift hf hfg hg bU bW
  have hB₁ (i : Fin (finrank K U)) : B (Fin.castAdd (finrank K W) i) = f (bU i) := by
    simpa using congrFun hB (Fin.castAdd (finrank K W) i)
  have hB₂ (j : Fin (finrank K W)) : g (B (Fin.natAdd (finrank K U) j)) = bW j := by
    simpa [Function.comp_apply, ← hs] using congrArg g (congrFun hB (Fin.natAdd (finrank K U) j))
  have hdim : finrank K U + finrank K W = finrank K V := (hfg.finrank_eq_add hf hg).symm
  let B' : Basis (Fin (finrank K V)) K V := B.reindex (finCongr hdim)
  have hB' : TauCeti.detLineShortExactEquiv hf hfg hg
      (exteriorPower.ιMulti K _ ⇑bU ⊗ₜ exteriorPower.ιMulti K _ ⇑bW) =
        exteriorPower.ιMulti K _ ⇑B' := Subtype.ext <| by
    rw [← hs, TauCeti.coe_detLineShortExactEquiv_tmul, coe_ιMulti_reindex_finCongr, hB]
  obtain ⟨cU, hcU, hcU_eq⟩ := ((ray_eq_iff (signBasis_smul_ιMulti_ne_zero oU bU) hηU).1
    ((toDetLineRay_def oU).symm.trans hoU.symm)).exists_pos_left
      (signBasis_smul_ιMulti_ne_zero oU bU) hηU
  obtain ⟨cW, hcW, hcW_eq⟩ := ((ray_eq_iff (signBasis_smul_ιMulti_ne_zero oW bW) hηW).1
    ((toDetLineRay_def oW).symm.trans hoW.symm)).exists_pos_left
      (signBasis_smul_ιMulti_ne_zero oW bW) hηW
  have hsign : (((_root_.Orientation.reindex K V (finCongr hdim)
      (_root_.Orientation.shortExact hf hfg hg oU oW rfl rfl)).signBasis B' : ℤ) : K) =
      ((oU.signBasis bU : ℤ) : K) * ((oW.signBasis bW : ℤ) : K) := by
    have h1 : (_root_.Orientation.reindex K V (finCongr hdim)
        (_root_.Orientation.shortExact hf hfg hg oU oW rfl rfl)).signBasis B' =
        oU.signBasis bU * oW.signBasis bW := by
      rw [_root_.Orientation.signBasis_reindex, _root_.Orientation.shortExact_eq_ofExact,
        _root_.Orientation.signBasis_ofExact hf hfg hg oU oW rfl rfl bU bW B hB₁ hB₂]
    exact_mod_cast h1
  rw [toDetLineRay_eq_rayOfNeZero _ B', ray_eq_iff]
  rw [← hcU_eq, ← hcW_eq, smul_smul, smul_smul, smul_tmul_smul, map_smul, hB', hsign]
  have hmul : (cU * ((oU.signBasis bU : ℤ) : K)) * (cW * ((oW.signBasis bW : ℤ) : K)) =
      (cU * cW) * (((oU.signBasis bU : ℤ) : K) * ((oW.signBasis bW : ℤ) : K)) := by ring
  rw [hmul, mul_smul]
  exact SameRay.sameRay_pos_smul_left _ (mul_pos hcU hcW)

end ShortExactOrdered

end ShortExactBridge

/-! ### Non-vacuity and separation witnesses over `ℤ` -/

section IntWitnesses

/-- Rank-zero separation witness over $\mathbb{Z}$: on the zero-rank module `Unit`, the canonical
basis orientation and its negation map to distinct rays in $\det_{\mathbb{Z}}(\mathrm{Unit})$. -/
theorem int_unit_toDetLineRay_ne_neg :
    toDetLineRay (finBasis ℤ Unit).orientation ≠
      toDetLineRay (-(finBasis ℤ Unit).orientation) := by
  rw [toDetLineRay_neg]
  exact Module.Ray.ne_neg_self _

/-- Positive-rank `[Nontrivial]` separation witness on `ℤ × ℤ`: opposite orientations map to
distinct rays in $\det_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem int_prod_toDetLineRay_ne_neg :
    Nontrivial (ℤ × ℤ) ∧
      toDetLineRay (finBasis ℤ (ℤ × ℤ)).orientation ≠
        toDetLineRay (-(finBasis ℤ (ℤ × ℤ)).orientation) :=
  ⟨inferInstance, by rw [toDetLineRay_neg]; exact Module.Ray.ne_neg_self _⟩

end IntWitnesses

end Orientation

end PaperLib
