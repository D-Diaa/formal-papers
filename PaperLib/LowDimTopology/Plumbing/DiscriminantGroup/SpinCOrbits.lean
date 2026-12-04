module

public import PaperLib.LowDimTopology.Plumbing.Basic
public import PaperLib.LowDimTopology.Plumbing.DiscriminantGroup.Basic
public import TauCeti.LowDimTopology.Plumbing.E8

import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Torsion $\mathrm{Spin}^c$ Orbits, Conjugation, and `E₈`/`A₂` Plumbing Witnesses

For a finite plumbing graph `P : PlumbingGraph V`, characteristic covectors modulo twice the
image of `P.intersectionMatrix` form `P.characteristicOrbits` (indexing torsion $\mathrm{Spin}^c$
structures on the plumbed boundary three-manifold when `P` is negative definite).

This module constructs the affine torsor parametrization of characteristic covectors, identifies
`P.BoundaryH1 ≃ P.characteristicOrbits`, computes the cardinality of `P.characteristicOrbits` and
uniqueness in the unimodular case, descends covector conjugation to an involution on orbits, and
provides domain-authentic witnesses on `e8Plumbing` and `a2Plumbing`:

1. **Characteristic vector torsor:** constructs
   `P.characteristicVectorEquiv : (V → ℤ) ≃ P.characteristicVectors` centered at
   `P.canonicalCharacteristic`.
2. **Orbit classification and conjugation:** builds
   `P.boundaryH1EquivCharacteristicOrbits : P.BoundaryH1 ≃ P.characteristicOrbits`, proves
   `Nat.card P.characteristicOrbits = P.intersectionMatrix.det.natAbs` and uniqueness when
   `P.IsUnimodular`, and descends covector negation to `P.conjugateOrbit` (`P.conjugateOrbitEquiv`)
   with a characterization of self-conjugate orbits.
3. **Concrete witnesses on `e8Plumbing` and `a2Plumbing`:** certifies unimodularity and unique
   characteristic orbit for `e8Plumbing` ($\det = 1$) alongside non-unimodularity and three
   distinct characteristic orbits for `a2Plumbing` ($\det = 3$).

## Main declarations

* `TauCeti.PlumbingGraph.characteristicVectorEquiv`,
  `TauCeti.PlumbingGraph.boundaryH1EquivCharacteristicOrbits`,
  `TauCeti.PlumbingGraph.natCard_characteristicOrbits_of_det_ne_zero`,
  `TauCeti.PlumbingGraph.IsNegativeDefinite.natCard_characteristicOrbits`,
  `TauCeti.PlumbingGraph.IsUnimodular.uniqueCharacteristicOrbits`.
* `TauCeti.PlumbingGraph.conjugateOrbit`, `TauCeti.PlumbingGraph.conjugateOrbitEquiv`,
  `TauCeti.PlumbingGraph.conjugateOrbit_characteristicOrbit_eq_self_iff`,
  `TauCeti.PlumbingGraph.conjugateOrbit_boundaryH1EquivCharacteristicOrbits_eq_self_iff`.
* `TauCeti.e8Plumbing_intersectionMatrix_det`, `TauCeti.e8Plumbing_isUnimodular`,
  `TauCeti.e8Plumbing_subsingleton_boundaryH1`, `TauCeti.e8Plumbing_natCard_characteristicOrbits`,
  `TauCeti.instUniqueCharacteristicOrbitsE8Plumbing`, `TauCeti.a2Plumbing_intersectionMatrix_det`,
  `TauCeti.a2Plumbing_not_isUnimodular`, `TauCeti.a2Plumbing_natCard_boundaryH1`,
  `TauCeti.a2Plumbing_natCard_characteristicOrbits`,
  `TauCeti.a2Plumbing_nontrivial_characteristicOrbits`.
-/

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### 1. Affine Torsor on Characteristic Covectors -/

section CharacteristicVectorTorsor

variable {V : Type*} (P : PlumbingGraph V)

/-- Explicit bijection `(V → ℤ) ≃ P.characteristicVectors` parametrizing characteristic covectors
as `l ↦ P.canonicalCharacteristic + 2 • l` with inverse `k ↦ (k - P.canonicalCharacteristic) / 2`.
-/
def characteristicVectorEquiv : (V → ℤ) ≃ P.characteristicVectors where
  toFun l := ⟨fun v ↦ P.canonicalCharacteristic v + 2 * l v,
    P.isCharacteristicVector_canonical_add_two_mul l⟩
  invFun k := fun v ↦ (k.val v - P.canonicalCharacteristic v) / 2
  left_inv l := by
    funext v
    dsimp only
    omega
  right_inv k := by
    apply Subtype.ext
    funext v
    dsimp only
    obtain ⟨m, hm⟩ := IsCharacteristicVector.even_sub_canonical P k.property v
    omega

/-- Defining formula for `P.characteristicVectorEquiv`. -/
theorem characteristicVectorEquiv_def :
    (P.characteristicVectorEquiv : (V → ℤ) → P.characteristicVectors) =
      fun l ↦ ⟨fun v ↦ P.canonicalCharacteristic v + 2 * l v,
        P.isCharacteristicVector_canonical_add_two_mul l⟩ :=
  (rfl)

/-- Coordinate evaluation of `P.characteristicVectorEquiv l` at a vertex `v`. -/
@[simp, grind =]
theorem characteristicVectorEquiv_apply (l : V → ℤ) (v : V) :
    (P.characteristicVectorEquiv l).val v = P.canonicalCharacteristic v + 2 * l v :=
  (rfl)

/-- Coordinate evaluation of the inverse `P.characteristicVectorEquiv.symm k` at a vertex `v`. -/
@[simp, grind =]
theorem characteristicVectorEquiv_symm_apply (k : P.characteristicVectors) (v : V) :
    P.characteristicVectorEquiv.symm k v = (k.val v - P.canonicalCharacteristic v) / 2 :=
  (rfl)

/-- `P.characteristicVectorEquiv` sends the zero vector to the canonical characteristic covector. -/
@[simp]
theorem characteristicVectorEquiv_zero :
    P.characteristicVectorEquiv 0 =
      ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ := by
  apply Subtype.ext
  funext v
  simp

end CharacteristicVectorTorsor

/-! ### 2. Characteristic Orbits, Cardinality, and Conjugation -/

section CharacteristicOrbits

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

/-- Under `P.characteristicVectorEquiv`, two parameter vectors `l₁, l₂ : V → ℤ` define
$\mathrm{Spin}^c$-equivalent covectors if and only if `l₂ - l₁ ∈ P.intersectionRange`. -/
@[simp, grind =]
theorem isSpinCEquivalent_characteristicVectorEquiv_iff (l₁ l₂ : V → ℤ) :
    P.IsSpinCEquivalent (P.characteristicVectorEquiv l₁) (P.characteristicVectorEquiv l₂) ↔
      l₂ - l₁ ∈ P.intersectionRange := by
  rw [P.isSpinCEquivalent_iff, P.mem_intersectionRange_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun v ↦ ?_⟩
    have hv := congrFun hx v
    simp only [characteristicVectorEquiv_apply] at hv
    simp only [Pi.sub_apply]
    omega
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun v ↦ ?_⟩
    have hv := congrFun hx v
    simp only [Pi.sub_apply] at hv
    simp only [characteristicVectorEquiv_apply]
    omega

/-- Explicit bijection `P.BoundaryH1 ≃ P.characteristicOrbits` induced by centering characteristic
covectors at `P.canonicalCharacteristic` via `P.characteristicVectorEquiv`. -/
def boundaryH1EquivCharacteristicOrbits : P.BoundaryH1 ≃ P.characteristicOrbits where
  toFun := Quotient.lift (fun l ↦ P.characteristicOrbit (P.characteristicVectorEquiv l))
    fun l₁ l₂ h ↦ by
      rw [P.characteristicOrbit_eq_iff, P.isSpinCEquivalent_characteristicVectorEquiv_iff]
      have h' : l₁ - l₂ ∈ P.intersectionRange := (Submodule.Quotient.eq P.intersectionRange).mp
        (Quotient.sound h)
      simpa only [neg_sub] using P.intersectionRange.neg_mem h'
  invFun := Quotient.lift (fun k ↦ P.mkBoundaryH1 (P.characteristicVectorEquiv.symm k))
    fun k₁ k₂ h ↦ by
      rw [P.mkBoundaryH1_eq_iff]
      have hEq : P.IsSpinCEquivalent k₁ k₂ := (P.spinCSetoid_equiv_iff k₁ k₂).mp h
      have hk : P.IsSpinCEquivalent
          (P.characteristicVectorEquiv (P.characteristicVectorEquiv.symm k₁))
          (P.characteristicVectorEquiv (P.characteristicVectorEquiv.symm k₂)) := by
        simpa only [Equiv.apply_symm_apply] using hEq
      have hmem := (P.isSpinCEquivalent_characteristicVectorEquiv_iff _ _).mp hk
      simpa only [neg_sub] using P.intersectionRange.neg_mem hmem
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | _ l =>
      change Quotient.lift _ _ (P.characteristicOrbit (P.characteristicVectorEquiv l)) =
        Submodule.Quotient.mk l
      rw [P.characteristicOrbit_eq_mk, Quotient.lift_mk, Equiv.symm_apply_apply, mkBoundaryH1_def,
        Submodule.mkQ_apply]
  right_inv s := by
    induction s using Quotient.inductionOn with
    | _ k =>
      change Quotient.lift (fun l ↦ P.characteristicOrbit (P.characteristicVectorEquiv l)) _
        (P.mkBoundaryH1 (P.characteristicVectorEquiv.symm k)) = Quotient.mk P.spinCSetoid k
      rw [mkBoundaryH1_def, Submodule.mkQ_apply]
      change P.characteristicOrbit
        (P.characteristicVectorEquiv (P.characteristicVectorEquiv.symm k)) =
        Quotient.mk P.spinCSetoid k
      rw [Equiv.apply_symm_apply, P.characteristicOrbit_eq_mk]

/-- Evaluating `P.boundaryH1EquivCharacteristicOrbits` on a coset `P.mkBoundaryH1 l` yields the
orbit of `P.characteristicVectorEquiv l`. -/
@[simp, grind =]
theorem boundaryH1EquivCharacteristicOrbits_apply (l : V → ℤ) :
    P.boundaryH1EquivCharacteristicOrbits (P.mkBoundaryH1 l) =
      P.characteristicOrbit (P.characteristicVectorEquiv l) := by
  rw [mkBoundaryH1_def, Submodule.mkQ_apply]
  rfl

/-- Evaluating `P.boundaryH1EquivCharacteristicOrbits.symm` on an orbit `[k]` yields the coset of
`P.characteristicVectorEquiv.symm k` in `P.BoundaryH1`. -/
@[simp, grind =]
theorem boundaryH1EquivCharacteristicOrbits_symm_apply (k : P.characteristicVectors) :
    P.boundaryH1EquivCharacteristicOrbits.symm (P.characteristicOrbit k) =
      P.mkBoundaryH1 (P.characteristicVectorEquiv.symm k) := by
  rw [P.characteristicOrbit_eq_mk]
  rfl

/-- Whenever `P.intersectionMatrix.det ≠ 0`, `P.characteristicOrbits` is finite. -/
theorem finite_characteristicOrbits_of_det_ne_zero (hdet : P.intersectionMatrix.det ≠ 0) :
    Finite P.characteristicOrbits := by
  have := P.finite_boundaryH1_of_det_ne_zero hdet
  exact Finite.of_equiv P.BoundaryH1 P.boundaryH1EquivCharacteristicOrbits

/-- For a negative-definite plumbing `P`, `P.characteristicOrbits` is finite. -/
theorem IsNegativeDefinite.finite_characteristicOrbits {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) :
    Finite P.characteristicOrbits :=
  P.finite_characteristicOrbits_of_det_ne_zero hP.det_intersectionMatrix_ne_zero

/-- When `P.intersectionMatrix.det ≠ 0`, the number of characteristic orbits equals
`P.intersectionMatrix.det.natAbs`. -/
theorem natCard_characteristicOrbits_of_det_ne_zero (hdet : P.intersectionMatrix.det ≠ 0) :
    Nat.card P.characteristicOrbits = P.intersectionMatrix.det.natAbs := by
  rw [← Nat.card_congr P.boundaryH1EquivCharacteristicOrbits,
    P.natCard_boundaryH1_of_det_ne_zero hdet]

/-- For a negative-definite plumbing `P`, the number of torsion $\mathrm{Spin}^c$ orbits is
`P.intersectionMatrix.det.natAbs`. -/
theorem IsNegativeDefinite.natCard_characteristicOrbits {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) :
    Nat.card P.characteristicOrbits = P.intersectionMatrix.det.natAbs :=
  P.natCard_characteristicOrbits_of_det_ne_zero hP.det_intersectionMatrix_ne_zero

/-- On a unimodular plumbing graph, `P.characteristicOrbits` has a unique element, represented by
the canonical characteristic covector. -/
@[instance_reducible]
noncomputable def IsUnimodular.uniqueCharacteristicOrbits {P : PlumbingGraph V}
    (hP : P.IsUnimodular) :
    Unique P.characteristicOrbits where
  default := P.characteristicOrbit
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩
  uniq s := by
    have hsub : Subsingleton P.BoundaryH1 := P.isUnimodular_iff_subsingleton_boundaryH1.mp hP
    exact P.boundaryH1EquivCharacteristicOrbits.symm.injective (hsub.elim _ _)

/-- Negating characteristic covectors preserves and reflects `IsSpinCEquivalent`. -/
@[simp]
theorem isSpinCEquivalent_conjugate_iff {k l : P.characteristicVectors} :
    P.IsSpinCEquivalent (P.conjugate k) (P.conjugate l) ↔ P.IsSpinCEquivalent k l := by
  rw [P.isSpinCEquivalent_iff, P.isSpinCEquivalent_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, funext fun v ↦ ?_⟩
    have hv := congrFun hx v
    simp only [conjugate_val, Pi.neg_apply] at hv
    simp only [Matrix.mulVec_neg, Pi.neg_apply]
    omega
  · rintro ⟨x, hx⟩
    refine ⟨-x, funext fun v ↦ ?_⟩
    have hv := congrFun hx v
    simp only [conjugate_val, Pi.neg_apply, Matrix.mulVec_neg]
    omega

/-- $\mathrm{Spin}^c$ conjugation descended to `P.characteristicOrbits`. -/
def conjugateOrbit : P.characteristicOrbits → P.characteristicOrbits :=
  Quotient.lift (fun k ↦ P.characteristicOrbit (P.conjugate k)) fun k l h ↦
    (P.characteristicOrbit_eq_iff _ _).mpr
      (P.isSpinCEquivalent_conjugate_iff.mpr ((P.spinCSetoid_equiv_iff k l).mp h))

/-- Defining quotient-lift formula for `P.conjugateOrbit`. -/
theorem conjugateOrbit_def :
    P.conjugateOrbit =
      Quotient.lift (fun k ↦ P.characteristicOrbit (P.conjugate k)) (fun k l h ↦
        (P.characteristicOrbit_eq_iff _ _).mpr
          (P.isSpinCEquivalent_conjugate_iff.mpr ((P.spinCSetoid_equiv_iff k l).mp h))) :=
  (rfl)

/-- Evaluating `P.conjugateOrbit` on the orbit of `k` gives the orbit of `P.conjugate k`. -/
@[simp, grind =]
theorem conjugateOrbit_characteristicOrbit (k : P.characteristicVectors) :
    P.conjugateOrbit (P.characteristicOrbit k) = P.characteristicOrbit (P.conjugate k) := by
  rw [P.characteristicOrbit_eq_mk]
  rfl

/-- `P.conjugateOrbit` is an involution on `P.characteristicOrbits`. -/
@[simp]
theorem conjugateOrbit_conjugateOrbit (s : P.characteristicOrbits) :
    P.conjugateOrbit (P.conjugateOrbit s) = s := by
  obtain ⟨k, rfl⟩ := P.characteristicOrbit_surjective s
  rw [conjugateOrbit_characteristicOrbit, conjugateOrbit_characteristicOrbit, conjugate_conjugate]

/-- $\mathrm{Spin}^c$ conjugation on `P.characteristicOrbits` packaged as a self-equivalence. -/
def conjugateOrbitEquiv : P.characteristicOrbits ≃ P.characteristicOrbits where
  toFun := P.conjugateOrbit
  invFun := P.conjugateOrbit
  left_inv := P.conjugateOrbit_conjugateOrbit
  right_inv := P.conjugateOrbit_conjugateOrbit

/-- Evaluating `P.conjugateOrbitEquiv` on an orbit agrees with `P.conjugateOrbit`. -/
@[simp]
theorem conjugateOrbitEquiv_apply (s : P.characteristicOrbits) :
    P.conjugateOrbitEquiv s = P.conjugateOrbit s :=
  (rfl)

/-- `P.conjugateOrbitEquiv` is its own inverse equivalence. -/
@[simp]
theorem conjugateOrbitEquiv_symm :
    P.conjugateOrbitEquiv.symm = P.conjugateOrbitEquiv := by
  ext s
  rfl

/-- A characteristic orbit `[k]` is self-conjugate if and only if `k` is
$\mathrm{Spin}^c$-equivalent to `-k`, equivalently when `k.val ∈ P.intersectionRange`. -/
theorem conjugateOrbit_characteristicOrbit_eq_self_iff (k : P.characteristicVectors) :
    P.conjugateOrbit (P.characteristicOrbit k) = P.characteristicOrbit k ↔
      k.val ∈ P.intersectionRange := by
  rw [conjugateOrbit_characteristicOrbit, P.characteristicOrbit_eq_iff,
    P.isSpinCEquivalent_iff, P.mem_intersectionRange_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun v ↦ ?_⟩
    have hv := congrFun hx v
    simp only [conjugate_val, Pi.neg_apply] at hv
    omega
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun v ↦ ?_⟩
    have hv := congrFun hx v
    simp only [conjugate_val, Pi.neg_apply]
    omega

/-- Under `P.boundaryH1EquivCharacteristicOrbits`, the orbit indexed by `P.mkBoundaryH1 l` is
fixed by `P.conjugateOrbit` if and only if `P.canonicalCharacteristic + 2 • l` lies in
`P.intersectionRange`. -/
theorem conjugateOrbit_boundaryH1EquivCharacteristicOrbits_eq_self_iff (l : V → ℤ) :
    P.conjugateOrbit (P.boundaryH1EquivCharacteristicOrbits (P.mkBoundaryH1 l)) =
      P.boundaryH1EquivCharacteristicOrbits (P.mkBoundaryH1 l) ↔
      P.canonicalCharacteristic + 2 • l ∈ P.intersectionRange := by
  rw [boundaryH1EquivCharacteristicOrbits_apply,
    P.conjugateOrbit_characteristicOrbit_eq_self_iff]
  have hval : (P.characteristicVectorEquiv l).val = P.canonicalCharacteristic + 2 • l := by
    funext v
    simp [two_smul]
    ring
  rw [hval]

end CharacteristicOrbits

end PlumbingGraph

/-! ### 3. Domain-Authentic Witnesses on `e8Plumbing` and `a2Plumbing` -/

/-- The negative-definite `E₈` plumbing has intersection determinant `1`: reindexing its eight
vertices to Bourbaki's `E₈` numbering identifies `e8Plumbing.intersectionMatrix` with a principal
permutation of `-CartanMatrix.E 8`. -/
@[simp]
theorem e8Plumbing_intersectionMatrix_det : e8Plumbing.intersectionMatrix.det = 1 := by
  let σ : Fin 8 ≃ Fin 8 :=
    { toFun := ![0, 2, 3, 4, 5, 6, 7, 1]
      invFun := ![0, 7, 1, 2, 3, 4, 5, 6]
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hsub : e8Plumbing.intersectionMatrix = (-CartanMatrix.E 8).submatrix σ σ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, PlumbingGraph.intersectionMatrix_apply, CartanMatrix.E]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_neg, Fintype.card_fin, CartanMatrix.E₈_det]
  norm_num

/-- The `E₈` plumbing is unimodular, corresponding to the Poincaré integral homology sphere at its
boundary. -/
theorem e8Plumbing_isUnimodular : e8Plumbing.IsUnimodular := by
  rw [PlumbingGraph.isUnimodular_iff, e8Plumbing_intersectionMatrix_det]
  exact isUnit_one

/-- The boundary first homology module `e8Plumbing.BoundaryH1` is trivial. -/
theorem e8Plumbing_subsingleton_boundaryH1 : Subsingleton e8Plumbing.BoundaryH1 :=
  e8Plumbing.isUnimodular_iff_subsingleton_boundaryH1.mp e8Plumbing_isUnimodular

/-- The `E₈` plumbing has exactly one characteristic orbit. -/
@[simp]
theorem e8Plumbing_natCard_characteristicOrbits :
    Nat.card e8Plumbing.characteristicOrbits = 1 := by
  rw [e8Plumbing_isNegativeDefinite.natCard_characteristicOrbits,
    e8Plumbing_intersectionMatrix_det]
  rfl

/-- `e8Plumbing.characteristicOrbits` has a unique element. -/
@[instance_reducible]
noncomputable def instUniqueCharacteristicOrbitsE8Plumbing :
    Unique e8Plumbing.characteristicOrbits :=
  e8Plumbing_isUnimodular.uniqueCharacteristicOrbits

/-- The `A₂` plumbing has intersection determinant `3`. -/
theorem a2Plumbing_intersectionMatrix_det : a2Plumbing.intersectionMatrix.det = 3 := by
  rw [a2Plumbing_intersectionMatrix, Matrix.det_fin_two]
  norm_num

/-- The `A₂` plumbing is not unimodular (its boundary is the lens space $L(3, 2)$). -/
theorem a2Plumbing_not_isUnimodular : ¬ a2Plumbing.IsUnimodular := by
  rw [a2Plumbing.isUnimodular_iff_natAbs_det_eq_one, a2Plumbing_intersectionMatrix_det]
  decide

/-- The boundary first homology module `a2Plumbing.BoundaryH1` has order `3`. -/
@[simp]
theorem a2Plumbing_natCard_boundaryH1 : Nat.card a2Plumbing.BoundaryH1 = 3 := by
  have hdet : a2Plumbing.intersectionMatrix.det ≠ 0 := by
    rw [a2Plumbing_intersectionMatrix_det]; decide
  rw [a2Plumbing.natCard_boundaryH1_of_det_ne_zero hdet, a2Plumbing_intersectionMatrix_det]
  rfl

/-- The `A₂` plumbing has exactly `3` characteristic orbits (indexing the three $\mathrm{Spin}^c$
structures on $L(3, 2)$). -/
@[simp]
theorem a2Plumbing_natCard_characteristicOrbits :
    Nat.card a2Plumbing.characteristicOrbits = 3 := by
  have hdet : a2Plumbing.intersectionMatrix.det ≠ 0 := by
    rw [a2Plumbing_intersectionMatrix_det]; decide
  rw [a2Plumbing.natCard_characteristicOrbits_of_det_ne_zero hdet,
    a2Plumbing_intersectionMatrix_det]
  rfl

/-- `a2Plumbing.characteristicOrbits` is nontrivial. -/
theorem a2Plumbing_nontrivial_characteristicOrbits :
    Nontrivial a2Plumbing.characteristicOrbits := by
  have hdet : a2Plumbing.intersectionMatrix.det ≠ 0 := by
    rw [a2Plumbing_intersectionMatrix_det]; decide
  have := a2Plumbing.finite_characteristicOrbits_of_det_ne_zero hdet
  exact Finite.one_lt_card_iff_nontrivial.mp
    (by rw [a2Plumbing_natCard_characteristicOrbits]; decide)

end TauCeti
