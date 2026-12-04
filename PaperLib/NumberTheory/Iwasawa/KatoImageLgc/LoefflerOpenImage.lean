/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoImageLgc.InnerTwistCocycle
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Loeffler Adelic Open-Image Gauge Groups, Reduced-Norm Fibers, and Kato Big-Image Invariants

Given a non-CM cuspidal newform with inner-twist fixed field `F` and Momose–Ribet quaternion
algebra `B` over `F`, Loeffler (2017, *Glasgow Math. J.* **59**, Theorem 2.5 & Lemma 3.1.1) shows
that the Galois representation restricted to `H_Γ = ⋂_γ ker χ_γ` lands with open image inside the
reduced-norm multiplier gauge group of `B^\times` whose reduced norms belong to the base subring
units (`ℚ_ℓˣ`, `ℤ_ℓˣ`, or `ℤ̂ˣ`). At split primes of `B`, open image furnishes a principal
congruence subgroup `Γ(I) ≤ SL₂(R)`, delivering Kato's big-image hypotheses (*Astérisque* **295**,
2004, Theorem 14.2): vanishing invariants, scalar centralizer, and a rank-`1` unipotent fixed line.

All constructions and theorems in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.KatoImageLgc.quatReducedNormUnits` and
  `PaperLib.NumberTheory.KatoImageLgc.quatNormOneSubgroup`: reduced-norm unit homomorphism
  `ℍ[R, a, b]ˣ →* Rˣ` and norm-one subgroup `SL₁(ℍ[R, a, b])`.
* `PaperLib.NumberTheory.KatoImageLgc.baseUnitSubgroup`,
  `PaperLib.NumberTheory.KatoImageLgc.quaternionicGaugeSubgroup`, and
  `PaperLib.NumberTheory.KatoImageLgc.gl2GaugeSubgroup`: Loeffler's quaternionic and `GL₂`
  multiplier gauge subgroups `{q ∈ Bˣ | Nrd(q) ∈ im(R₀ˣ → Rˣ)}` and
  `{g ∈ GL₂(R) | det(g) ∈ im(R₀ˣ → Rˣ)}`.
* `PaperLib.NumberTheory.KatoImageLgc.quaternionicGaugeMulEquiv`: canonical group isomorphism
  `quaternionicGaugeSubgroup R₀ R a b ≃* gl2GaugeSubgroup R₀ R` induced by any `R`-algebra
  splitting `ℍ[R, a, b] ≃ₐ[R] M₂(R)`.
* `PaperLib.NumberTheory.KatoImageLgc.HasOpenGaugeImage`: open-image predicate
  `IsOpen (ρ.range : Set K)` for group homomorphisms into topological gauge groups.
* `PaperLib.NumberTheory.KatoImageLgc.sl2PrincipalCongruence`,
  `PaperLib.NumberTheory.KatoImageLgc.sl2UpperShear`, and
  `PaperLib.NumberTheory.KatoImageLgc.sl2LowerShear`: level-`I` principal congruence subgroup
  `ker(SL₂(R) → SL₂(R ⧸ I))` and its elementary unipotent shears.

## Main results

* `PaperLib.NumberTheory.KatoImageLgc.quatNormOneSubgroup_le_quaternionicGaugeSubgroup` and
  `PaperLib.NumberTheory.KatoImageLgc.det_gl2GaugeSubgroup_range_eq`: norm-one containment in
  `quaternionicGaugeSubgroup` and full base-multiplier surjectivity for `gl2GaugeSubgroup`.
* `PaperLib.NumberTheory.KatoImageLgc.quatReducedNorm_nonneg_of_neg` and
  `PaperLib.NumberTheory.KatoImageLgc.not_exists_quatReducedNorm_eq_neg_one_of_neg`: Momose–Loeffler
  ordered-ring sign obstruction excluding reduced norm `-1` on totally definite quaternion algebras
  (`a < 0, b < 0`), contrasted with `exists_quatReducedNorm_eq_neg_one_indefinite` for `a = 1`.
* `PaperLib.NumberTheory.KatoImageLgc.exists_quatGaugeLift_of_intertwined`: descent of quadratic
  inner-twist intertwined `GL₂(E)` representations on `ker χ` into `quaternionicGaugeSubgroup`.
* `PaperLib.NumberTheory.KatoImageLgc.finiteIndex_range_of_hasOpenGaugeImage` and
  `PaperLib.NumberTheory.KatoImageLgc.hasOpenGaugeImage_comp_subtype_iff`: finite index in compact
  ambient groups and Loeffler's equivalence between open image on a compact group `G` and open
  image on an open subgroup `H ≤ G`.
* `PaperLib.NumberTheory.KatoImageLgc.mulVec_fixed_eq_zero_of_sl2PrincipalCongruence`,
  `PaperLib.NumberTheory.KatoImageLgc.centralizer_sl2PrincipalCongruence_iff`, and
  `PaperLib.NumberTheory.KatoImageLgc.exists_unipotent_fixed_equiv_ring_in_sl2PrincipalCongruence`:
  Kato's Theorem 14.2 big-image consequences for `sl2PrincipalCongruence I` (`I ≠ ⊥`) over any
  integral domain `R`.

## References

* D. Loeffler, *Images of adelic Galois representations for modular forms*, Glasgow Mathematical
  Journal **59** (2017), no. 1, 11–25, doi:10.1017/S0017089516000021, MR3576322, Zbl 1409.11038.
* F. Momose, *On the `ℓ`-adic representations attached to modular forms*, Journal of the Faculty
  of Science, the University of Tokyo, Section IA, Mathematics **28** (1981), no. 1, 89–109,
  MR0617867, Zbl 0483.10025.
* K. Kato, *`p`-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, MR2104361, Zbl 1142.11336, §12.4 & Theorem 14.2.

## Tags

open image, Galois representations, quaternion algebras, reduced norm, congruence subgroup,
Kato Euler system, Iwasawa theory, Loeffler
-/

public section

open scoped Quaternion

namespace PaperLib.NumberTheory.KatoImageLgc

/-! ### 1. Reduced-Norm Unit Homomorphisms and Loeffler's Multiplier Gauge Subgroups -/

section GaugeSubgroups

/-- Reduced-norm group homomorphism `ℍ[R, a, b]ˣ →* Rˣ` sending a quaternion unit `q` to its
reduced norm `normForm a 0 b q`. -/
def quatReducedNormUnits {R : Type*} [CommRing R] (a b : R) : ℍ[R,a,b]ˣ →* Rˣ where
  toFun q :=
    { val := QuaternionAlgebra.normForm a 0 b (q : ℍ[R,a,b])
      inv := QuaternionAlgebra.normForm a 0 b (↑q⁻¹ : ℍ[R,a,b])
      val_inv := by
        rw [← QuaternionAlgebra.normForm_mul, Units.mul_inv]
        simp [QuaternionAlgebra.normForm_apply_coordinates]
      inv_val := by
        rw [← QuaternionAlgebra.normForm_mul, Units.inv_mul]
        simp [QuaternionAlgebra.normForm_apply_coordinates] }
  map_one' := by
    ext
    simp [QuaternionAlgebra.normForm_apply_coordinates]
  map_mul' x y := by
    ext
    exact QuaternionAlgebra.normForm_mul a 0 b (x : ℍ[R,a,b]) (y : ℍ[R,a,b])

/-- Coercion of `quatReducedNormUnits a b q` to `R` equals `normForm a 0 b q`. -/
@[simp]
theorem val_quatReducedNormUnits {R : Type*} [CommRing R] (a b : R) (q : ℍ[R,a,b]ˣ) :
    (quatReducedNormUnits a b q : R) = QuaternionAlgebra.normForm a 0 b (q : ℍ[R,a,b]) := by
  rfl

/-- Norm-one quaternion subgroup `SL₁(ℍ[R, a, b]) = ker(quatReducedNormUnits a b)`. -/
def quatNormOneSubgroup (R : Type*) [CommRing R] (a b : R) : Subgroup ℍ[R,a,b]ˣ :=
  (quatReducedNormUnits a b).ker

/-- Subgroup `im(R₀ˣ → Rˣ) ≤ Rˣ` of multipliers coming from a base subring/ring `R₀`. -/
def baseUnitSubgroup (R₀ R : Type*) [CommRing R₀] [CommRing R] [Algebra R₀ R] : Subgroup Rˣ :=
  (Units.map (algebraMap R₀ R).toMonoidHom).range

/-- Loeffler's quaternionic multiplier gauge subgroup
`{q ∈ ℍ[R, a, b]ˣ | Nrd(q) ∈ im(R₀ˣ → Rˣ)}`. -/
def quaternionicGaugeSubgroup (R₀ R : Type*) [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (a b : R) : Subgroup ℍ[R,a,b]ˣ :=
  (baseUnitSubgroup R₀ R).comap (quatReducedNormUnits a b)

/-- Loeffler's `GL₂` multiplier gauge subgroup `{g ∈ GL₂(R) | det(g) ∈ im(R₀ˣ → Rˣ)}`. -/
def gl2GaugeSubgroup (R₀ R : Type*) [CommRing R₀] [CommRing R] [Algebra R₀ R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) :=
  (baseUnitSubgroup R₀ R).comap Matrix.GeneralLinearGroup.det

/-- Membership characterization for `quaternionicGaugeSubgroup`. -/
theorem mem_quaternionicGaugeSubgroup_iff {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    {a b : R} {q : ℍ[R,a,b]ˣ} :
    q ∈ quaternionicGaugeSubgroup R₀ R a b ↔
      ∃ u : R₀ˣ, Units.map (algebraMap R₀ R).toMonoidHom u = quatReducedNormUnits a b q := by
  rfl

/-- Membership characterization for `gl2GaugeSubgroup`. -/
theorem mem_gl2GaugeSubgroup_iff {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    {g : Matrix.GeneralLinearGroup (Fin 2) R} :
    g ∈ gl2GaugeSubgroup R₀ R ↔
      ∃ u : R₀ˣ, Units.map (algebraMap R₀ R).toMonoidHom u = Matrix.GeneralLinearGroup.det g := by
  rfl

/-- `SL₁(ℍ[R, a, b])` is a normal subgroup inside `quaternionicGaugeSubgroup R₀ R a b` (and all
elements of reduced norm `1` belong to `quaternionicGaugeSubgroup`). -/
theorem quatNormOneSubgroup_le_quaternionicGaugeSubgroup (R₀ R : Type*) [CommRing R₀] [CommRing R]
    [Algebra R₀ R] (a b : R) :
    quatNormOneSubgroup R a b ≤ quaternionicGaugeSubgroup R₀ R a b := by
  intro q hq
  rw [mem_quaternionicGaugeSubgroup_iff]
  refine ⟨1, ?_⟩
  rw [map_one]
  exact (MonoidHom.mem_ker.mp hq).symm

/-- Central base-unit embedding `R₀ˣ →* ℍ[R, a, b]ˣ` sending `u` to `algebraMap R₀ ℍ[R, a, b] u`. -/
def quatScalarUnits (R₀ R : Type*) [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (a b : R) : R₀ˣ →* ℍ[R,a,b]ˣ :=
  Units.map ((algebraMap R ℍ[R,a,b]).comp (algebraMap R₀ R)).toMonoidHom

/-- Reduced norm of a central scalar unit `quatScalarUnits R₀ R a b u` equals `(algebraMap u)²`. -/
theorem quatReducedNormUnits_quatScalarUnits (R₀ R : Type*) [CommRing R₀] [CommRing R]
    [Algebra R₀ R] (a b : R) (u : R₀ˣ) :
    quatReducedNormUnits a b (quatScalarUnits R₀ R a b u) =
      (Units.map (algebraMap R₀ R).toMonoidHom u) ^ 2 := by
  ext
  change QuaternionAlgebra.normForm a 0 b (algebraMap R ℍ[R,a,b] (algebraMap R₀ R u)) =
    (algebraMap R₀ R u) ^ 2
  rw [QuaternionAlgebra.coe_algebraMap, QuaternionAlgebra.normForm_coe]

/-- Central scalar units from `R₀ˣ` always belong to `quaternionicGaugeSubgroup R₀ R a b`. -/
theorem quatScalarUnits_mem_quaternionicGaugeSubgroup (R₀ R : Type*) [CommRing R₀] [CommRing R]
    [Algebra R₀ R] (a b : R) (u : R₀ˣ) :
    quatScalarUnits R₀ R a b u ∈ quaternionicGaugeSubgroup R₀ R a b := by
  rw [mem_quaternionicGaugeSubgroup_iff]
  exact ⟨u ^ 2, by rw [map_pow, quatReducedNormUnits_quatScalarUnits]⟩

private def diagUnitOneGL2 {R : Type*} [CommRing R] (v : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![(v : R), 0], ![0, 1]]
  inv := Matrix.of ![![(↑v⁻¹ : R), 0], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In the split `GL₂` case, `det` maps `gl2GaugeSubgroup R₀ R` surjectively onto all of
`baseUnitSubgroup R₀ R`. -/
theorem det_gl2GaugeSubgroup_range_eq (R₀ R : Type*) [CommRing R₀] [CommRing R] [Algebra R₀ R] :
    Subgroup.map Matrix.GeneralLinearGroup.det (gl2GaugeSubgroup R₀ R) =
      baseUnitSubgroup R₀ R := by
  refine le_antisymm (Subgroup.map_comap_le _ _) ?_
  rintro _ ⟨u, rfl⟩
  let v : Rˣ := Units.map (algebraMap R₀ R).toMonoidHom u
  have hdet : Matrix.GeneralLinearGroup.det (diagUnitOneGL2 v) = v := by
    ext
    simp [diagUnitOneGL2, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  exact ⟨diagUnitOneGL2 v, ⟨u, hdet.symm⟩, hdet⟩

/-- Any `R`-algebra splitting `e : ℍ[R, a, b] ≃ₐ[R] M₂(R)` induces a canonical group isomorphism
between `quaternionicGaugeSubgroup R₀ R a b` and `gl2GaugeSubgroup R₀ R`. -/
def quaternionicGaugeMulEquiv (R₀ : Type*) {R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    {a b : R} (e : ℍ[R,a,b] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R) :
    quaternionicGaugeSubgroup R₀ R a b ≃* gl2GaugeSubgroup R₀ R := by
  refine ((Units.mapEquiv e.toMulEquiv).subgroupMap (quaternionicGaugeSubgroup R₀ R a b)).trans
    (MulEquiv.subgroupCongr ?_)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_quaternionicGaugeSubgroup_iff.mp hp with ⟨u, hu⟩
    refine mem_gl2GaugeSubgroup_iff.mpr ⟨u, ?_⟩
    ext
    rw [hu, val_quatReducedNormUnits, Matrix.GeneralLinearGroup.val_det_apply]
    exact (QuaternionAlgebra.det_algEquiv_matrix e (p : ℍ[R,a,b])).symm
  · intro hq
    rcases mem_gl2GaugeSubgroup_iff.mp hq with ⟨u, hu⟩
    let p : ℍ[R,a,b]ˣ := (Units.mapEquiv e.toMulEquiv).symm q
    refine ⟨p, mem_quaternionicGaugeSubgroup_iff.mpr ⟨u, ?_⟩,
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply q⟩
    ext
    have hval : e (p : ℍ[R,a,b]) = (q : Matrix (Fin 2) (Fin 2) R) :=
      e.apply_symm_apply (q : Matrix (Fin 2) (Fin 2) R)
    rw [hu, Matrix.GeneralLinearGroup.val_det_apply, ← hval,
      QuaternionAlgebra.det_algEquiv_matrix, val_quatReducedNormUnits]

/-- Over a strictly ordered commutative ring `F`, when `a < 0` and `b < 0`, every quaternion in
`ℍ[F, a, b]` has nonnegative reduced norm. -/
theorem quatReducedNorm_nonneg_of_neg {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {a b : F} (ha : a < 0) (hb : b < 0) (q : ℍ[F,a,b]) :
    0 ≤ QuaternionAlgebra.normForm a 0 b q := by
  have hcoord :
      QuaternionAlgebra.normForm a 0 b q =
        q.re ^ 2 + (-a) * q.imI ^ 2 + (-b) * q.imJ ^ 2 + ((-a) * (-b)) * q.imK ^ 2 := by
    simp only [QuaternionAlgebra.normForm_apply_coordinates]
    ring
  rw [hcoord]
  have ha' : 0 < -a := neg_pos.mpr ha
  have hb' : 0 < -b := neg_pos.mpr hb
  positivity

/-- Momose–Loeffler definite sign obstruction: over a nontrivial strictly ordered commutative ring
`F`, when `a < 0` and `b < 0`, no unit of `ℍ[F, a, b]` has reduced norm `-1` (so an odd complex
conjugation element with determinant `-1` forces the quaternion algebra to be indefinite at real
places where all inner-twist characters are even). -/
theorem not_exists_quatReducedNorm_eq_neg_one_of_neg {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {a b : F} (ha : a < 0) (hb : b < 0) :
    ¬ ∃ q : ℍ[F,a,b]ˣ, (quatReducedNormUnits a b q : F) = -1 := by
  rintro ⟨q, hq⟩
  have hnonneg : 0 ≤ (quatReducedNormUnits a b q : F) :=
    quatReducedNorm_nonneg_of_neg ha hb (q : ℍ[F,a,b])
  rw [hq] at hnonneg
  linarith [one_pos (α := F)]

/-- Indefinite sign witness: in `ℍ[F, 1, b]`, the generator `i = ⟨0, 1, 0, 0⟩` is a unit of
reduced norm `-1`. -/
theorem exists_quatReducedNorm_eq_neg_one_indefinite (F : Type*) [CommRing F] (b : F) :
    ∃ q : ℍ[F,(1 : F),b]ˣ, (quatReducedNormUnits (1 : F) b q : F) = -1 := by
  have hnm : QuaternionAlgebra.normForm (1 : F) 0 b (⟨0, 1, 0, 0⟩ : ℍ[F,(1 : F),b]) =
      ((-1 : Fˣ) : F) := by
    simp [QuaternionAlgebra.normForm_apply_coordinates]
  refine ⟨QuaternionAlgebra.unitOfNormUnit ⟨0, 1, 0, 0⟩ (-1 : Fˣ) hnm, ?_⟩
  rw [val_quatReducedNormUnits, QuaternionAlgebra.val_unitOfNormUnit, hnm,
    Units.val_neg, Units.val_one]

end GaugeSubgroups

/-! ### 2. Descent of Quadratic Inner-Twist Representations into `quaternionicGaugeSubgroup` -/

section GaugeDescent

/-- Unit homomorphism `ℍ[F, a, b]ˣ →* GL₂(E)` induced by `quatToMatrixAlgHom`. -/
def quatToMatrixUnitsHom {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a) (b : F) :
    ℍ[F,a,b]ˣ →* Matrix.GeneralLinearGroup (Fin 2) E :=
  Units.map (quatToMatrixAlgHom u hu b).toMonoidHom

/-- Underlying matrix of `quatToMatrixUnitsHom u hu b q`. -/
@[simp]
theorem coe_quatToMatrixUnitsHom {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a) (b : F) (q : ℍ[F,a,b]ˣ) :
    (quatToMatrixUnitsHom u hu b q : Matrix (Fin 2) (Fin 2) E) =
      quatToMatrixAlgHom u hu b (q : ℍ[F,a,b]) := by
  rfl

/-- Determinant compatibility
`det (quatToMatrixUnitsHom q) = algebraMap (quatReducedNormUnits q)`. -/
theorem det_quatToMatrixUnitsHom {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a) (b : F) (q : ℍ[F,a,b]ˣ) :
    Matrix.GeneralLinearGroup.det (quatToMatrixUnitsHom u hu b q) =
      Units.map (algebraMap F E).toMonoidHom (quatReducedNormUnits a b q) := by
  ext
  exact det_quatToMatrixAlgHom u hu b (q : ℍ[F,a,b])

/-- Invertible quadratic intertwiner `J_b = [[0, b], [1, 0]] ∈ GL₂(E)` attached to `b : Fˣ`. -/
def quatIntertwinerGL2 (E : Type*) {F : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (b : Fˣ) : Matrix.GeneralLinearGroup (Fin 2) E where
  val := quatIntertwinerMat (b : F)
  inv := Matrix.scalar (Fin 2) (algebraMap F E (↑b⁻¹ : F)) * quatIntertwinerMat (b : F)
  val_inv := by
    have hcomm : quatIntertwinerMat (b : F) *
        Matrix.scalar (Fin 2) (algebraMap F E (↑b⁻¹ : F)) =
        Matrix.scalar (Fin 2) (algebraMap F E (↑b⁻¹ : F)) * quatIntertwinerMat (b : F) := by
      rw [mul_scalar_fin2, scalar_mul_fin2]
    rw [← mul_assoc, hcomm, mul_assoc, quatIntertwinerMat_mul_self,
      ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  inv_val := by
    rw [mul_assoc, quatIntertwinerMat_mul_self, ← map_mul, ← map_mul,
      Units.inv_mul, map_one, map_one]

/-- Quaternionic gauge descent: if `ρ : G →* GL₂(E)` is intertwined by `quatIntertwinerGL2 E b`
under an `F`-involution `σ` of `E = F + F · u` (`u² = a`) up to `χ : G →* Eˣ`, and on `ker χ` the
determinant of `ρ` comes from `F₀ˣ` (with `F` a field and `algebraMap F E` injective), then every
`ρ h` (`h ∈ ker χ`) lifts to an element of Loeffler's gauge group
`quaternionicGaugeSubgroup F₀ F a b`. -/
theorem exists_quatGaugeLift_of_intertwined {G F₀ F E : Type*} [Group G] [CommRing F₀] [Field F]
    [CommRing E] [Algebra F₀ F] [Algebra F E] [Algebra F₀ E] [IsScalarTower F₀ F E]
    (hinj : Function.Injective (algebraMap F E))
    {a : F} (u : E) (hu : u ^ 2 = algebraMap F E a) (b : Fˣ)
    (σ : E ≃ₐ[F] E) (hσ2 : Function.Involutive σ) (hσu : σ u = -u)
    (hspan : ∀ x : E, ∃ c₀ c₁ : F, x = algebraMap F E c₀ + algebraMap F E c₁ * u)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) E} {χ : G →* Eˣ}
    (hInt : ∀ g : G,
      Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (ρ g) =
        scalarGL2 (χ g) * (quatIntertwinerGL2 E b * ρ g * (quatIntertwinerGL2 E b)⁻¹))
    {h : G} (hh : h ∈ χ.ker)
    {m : F₀ˣ} (hm : Units.map (algebraMap F₀ E).toMonoidHom m =
      Matrix.GeneralLinearGroup.det (ρ h)) :
    ∃ q ∈ quaternionicGaugeSubgroup F₀ F a (b : F),
      quatToMatrixUnitsHom u hu (b : F) q = ρ h := by
  have hh1 : χ h = 1 := MonoidHom.mem_ker.mp hh
  have hconj :
      Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (ρ h) * quatIntertwinerGL2 E b =
        quatIntertwinerGL2 E b * ρ h := by
    rw [hInt h, hh1, map_one, one_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hmat :
      Matrix.map (ρ h : Matrix (Fin 2) (Fin 2) E) σ * quatIntertwinerMat (b : F) =
        quatIntertwinerMat (b : F) * (ρ h : Matrix (Fin 2) (Fin 2) E) :=
    congrArg Units.val hconj
  rcases (mem_range_quatToMatrixAlgHom_iff u hu (b : F) σ hσ2 hσu hspan
      (ρ h : Matrix (Fin 2) (Fin 2) E)).mpr hmat with ⟨q₀, hq₀⟩
  let mF : Fˣ := Units.map (algebraMap F₀ F).toMonoidHom m
  have hnm : QuaternionAlgebra.normForm a 0 (b : F) q₀ = (mF : F) := by
    apply hinj
    rw [← det_quatToMatrixAlgHom u hu (b : F) q₀, hq₀]
    calc
      Matrix.det (ρ h : Matrix (Fin 2) (Fin 2) E)
          = (Matrix.GeneralLinearGroup.det (ρ h) : E) := rfl
      _ = (Units.map (algebraMap F₀ E).toMonoidHom m : E) := by rw [← hm]
      _ = algebraMap F₀ E (m : F₀) := rfl
      _ = algebraMap F E (algebraMap F₀ F (m : F₀)) := IsScalarTower.algebraMap_apply F₀ F E _
      _ = algebraMap F E (mF : F) := rfl
  let q : ℍ[F,a,(b : F)]ˣ := QuaternionAlgebra.unitOfNormUnit q₀ mF hnm
  have hq_mem : q ∈ quaternionicGaugeSubgroup F₀ F a (b : F) := by
    rw [mem_quaternionicGaugeSubgroup_iff]
    refine ⟨m, ?_⟩
    ext
    rw [val_quatReducedNormUnits, QuaternionAlgebra.val_unitOfNormUnit, hnm]
  refine ⟨q, hq_mem, ?_⟩
  ext i j
  rw [coe_quatToMatrixUnitsHom, QuaternionAlgebra.val_unitOfNormUnit, hq₀]

end GaugeDescent

/-! ### 3. Topological Open-Image Transfer (`HasOpenGaugeImage`) and Compact Restriction -/

section OpenImageTopology

/-- Open-image predicate `IsOpen (ρ.range : Set K)` for a homomorphism `ρ : G →* K` into a
topological group `K`. -/
def HasOpenGaugeImage {G K : Type*} [Group G] [Group K] [TopologicalSpace K]
    (ρ : G →* K) : Prop :=
  IsOpen ((ρ.range : Subgroup K) : Set K)

/-- Containing an open subgroup `U ≤ ρ.range` suffices for `HasOpenGaugeImage ρ`. -/
theorem hasOpenGaugeImage_of_isOpen_le {G K : Type*} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {ρ : G →* K} {U : Subgroup K}
    (hU : IsOpen (U : Set K)) (hle : U ≤ ρ.range) :
    HasOpenGaugeImage ρ :=
  Subgroup.isOpen_mono hle hU

/-- Every open-image subgroup is also closed in `K`. -/
theorem isClosed_range_of_hasOpenGaugeImage {G K : Type*} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {ρ : G →* K} (hOpen : HasOpenGaugeImage ρ) :
    IsClosed ((ρ.range : Subgroup K) : Set K) :=
  Subgroup.isClosed_of_isOpen ρ.range hOpen

/-- When the ambient gauge group `K` is compact, any open-image subgroup `ρ.range` has finite
index in `K`. -/
theorem finiteIndex_range_of_hasOpenGaugeImage {G K : Type*} [Group G] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    {ρ : G →* K} (hOpen : HasOpenGaugeImage ρ) :
    ρ.range.FiniteIndex :=
  @Subgroup.finiteIndex_of_finite_quotient K _ ρ.range (ρ.range.quotient_finite_of_isOpen hOpen)

/-- Loeffler's open-subgroup restriction principle (Loeffler 2017, Lemma 3.1.1): for a continuous
homomorphism `ρ : G →* K` from a compact topological group `G` to a Hausdorff topological group
`K` and any open subgroup `H ≤ G` (such as `innerTwistKernel χ`), `ρ` has open image in `K` if and
only if its restriction `ρ|_H` has open image in `K`. -/
theorem hasOpenGaugeImage_comp_subtype_iff {G K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K]
    {ρ : G →* K} (hρ : Continuous ρ) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    HasOpenGaugeImage (ρ.comp H.subtype) ↔ HasOpenGaugeImage ρ := by
  have hrange : (ρ.comp H.subtype).range = Subgroup.map ρ H := by
    ext x
    simp [MonoidHom.mem_range, Subgroup.mem_map]
  refine ⟨fun hsub ↦ ?_, fun hG ↦ ?_⟩
  · have hle : (ρ.comp H.subtype).range ≤ ρ.range := by
      rw [hrange]
      rintro _ ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    exact Subgroup.isOpen_mono hle hsub
  · rw [HasOpenGaugeImage, hrange]
    have hH_closed : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hH
    have hH_compact : IsCompact (H : Set G) := hH_closed.isCompact
    have hL_closed_K : IsClosed ((Subgroup.map ρ H : Subgroup K) : Set K) := by
      rw [Subgroup.coe_map]
      exact (hH_compact.image hρ).isClosed
    let M : Subgroup K := ρ.range
    let Lsub : Subgroup M := (Subgroup.map ρ H).subgroupOf M
    have hLsub_closed : IsClosed (Lsub : Set M) :=
      hL_closed_K.preimage continuous_subtype_val
    have hquot_fin : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
    let qMap : G ⧸ H → M ⧸ Lsub :=
      Quotient.lift (fun g ↦ QuotientGroup.mk ⟨ρ g, ⟨g, rfl⟩⟩) (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf]
        change (ρ a)⁻¹ * ρ b ∈ Subgroup.map ρ H
        rw [← map_inv, ← map_mul]
        exact ⟨a⁻¹ * b, hmem, rfl⟩)
    have hqMap_surj : Function.Surjective qMap := by
      intro qm
      refine Quotient.inductionOn' qm fun ⟨_, g, rfl⟩ ↦ ?_
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hMquot_fin : Finite (M ⧸ Lsub) := @Finite.of_surjective _ _ hquot_fin qMap hqMap_surj
    have hLsub_open : IsOpen (Lsub : Set M) :=
      @Subgroup.isOpen_of_isClosed_of_finiteIndex M _ _ _ Lsub
        (@Subgroup.finiteIndex_of_finite_quotient M _ Lsub hMquot_fin) hLsub_closed
    have himg : Subtype.val '' (Lsub : Set M) = ((Subgroup.map ρ H : Subgroup K) : Set K) := by
      ext k
      constructor
      · rintro ⟨⟨x, _⟩, hxL, rfl⟩
        exact Subgroup.mem_subgroupOf.mp hxL
      · rintro ⟨g, hgH, rfl⟩
        exact ⟨⟨ρ g, ⟨g, rfl⟩⟩, ⟨g, hgH, rfl⟩, rfl⟩
    rw [← himg]
    exact IsOpen.isOpenMap_subtype_val hG (Lsub : Set M) hLsub_open

end OpenImageTopology

/-! ### 4. Kato's Big-Image Principal Congruence Consequences (`Astérisque 295`, Theorem 14.2) -/

section KatoCongruence

/-- Level-`I` principal congruence subgroup `ker(SL₂(R) → SL₂(R ⧸ I))` inside `SL₂(R)`. -/
def sl2PrincipalCongruence {R : Type*} [CommRing R] (I : Ideal R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

/-- `sl2PrincipalCongruence I` is a normal subgroup of `SL₂(R)`. -/
instance instNormalSl2PrincipalCongruence {R : Type*} [CommRing R] (I : Ideal R) :
    (sl2PrincipalCongruence I).Normal := by
  unfold sl2PrincipalCongruence
  infer_instance

/-- Upper unipotent shear `[[1, t], [0, 1]]` in `SL₂(R)`. -/
def sl2UpperShear {R : Type*} [CommRing R] (t : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Lower unipotent shear `[[1, 0], [t, 1]]` in `SL₂(R)`. -/
def sl2LowerShear {R : Type*} [CommRing R] (t : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by simp [Matrix.det_fin_two]⟩

/-- For every `t ∈ I`, `sl2UpperShear t` lies in `sl2PrincipalCongruence I`. -/
theorem sl2UpperShear_mem_principalCongruence {R : Type*} [CommRing R] {I : Ideal R}
    {t : R} (ht : t ∈ I) :
    sl2UpperShear t ∈ sl2PrincipalCongruence I := by
  rw [sl2PrincipalCongruence, MonoidHom.mem_ker]
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases i
  · fin_cases j
    · simp [sl2UpperShear]
    · simpa [sl2UpperShear] using Ideal.Quotient.eq_zero_iff_mem.mpr ht
  · fin_cases j
    · simp [sl2UpperShear]
    · simp [sl2UpperShear]

/-- For every `t ∈ I`, `sl2LowerShear t` lies in `sl2PrincipalCongruence I`. -/
theorem sl2LowerShear_mem_principalCongruence {R : Type*} [CommRing R] {I : Ideal R}
    {t : R} (ht : t ∈ I) :
    sl2LowerShear t ∈ sl2PrincipalCongruence I := by
  rw [sl2PrincipalCongruence, MonoidHom.mem_ker]
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases i
  · fin_cases j
    · simp [sl2LowerShear]
    · simp [sl2LowerShear]
  · fin_cases j
    · simpa [sl2LowerShear] using Ideal.Quotient.eq_zero_iff_mem.mpr ht
    · simp [sl2LowerShear]

private theorem exists_ne_zero_mem_of_ne_bot {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊥) : ∃ t ∈ I, t ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hI
  rw [eq_bot_iff]
  intro x hx
  exact Ideal.mem_bot.mpr (hall x hx)

/-- Kato vanishing of invariants: over an integral domain `R`, for any nonzero ideal `I`, the only
vector in `R²` fixed by all of `sl2PrincipalCongruence I` is `0`. -/
theorem mulVec_fixed_eq_zero_of_sl2PrincipalCongruence {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) {v : Fin 2 → R}
    (hfix : ∀ g ∈ sl2PrincipalCongruence I,
      Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) R) v = v) :
    v = 0 := by
  rcases exists_ne_zero_mem_of_ne_bot hI with ⟨t, htI, ht0⟩
  have hu := congrFun (hfix (sl2UpperShear t) (sl2UpperShear_mem_principalCongruence htI)) 0
  simp only [sl2UpperShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hu
  have hv1 : v 1 = 0 := (mul_eq_zero.mp (add_eq_left.mp hu)).resolve_left ht0
  have hl := congrFun (hfix (sl2LowerShear t) (sl2LowerShear_mem_principalCongruence htI)) 1
  simp only [sl2LowerShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hv1,
    add_zero] at hl
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hl).resolve_left ht0
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- Kato congruence centralizer rigidity: over an integral domain `R`, for any nonzero ideal `I`,
a matrix `M ∈ M₂(R)` commutes with `sl2PrincipalCongruence I` if and only if `M` is scalar. -/
theorem centralizer_sl2PrincipalCongruence_iff {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) (M : Matrix (Fin 2) (Fin 2) R) :
    (∀ g ∈ sl2PrincipalCongruence I,
        M * (g : Matrix (Fin 2) (Fin 2) R) = (g : Matrix (Fin 2) (Fin 2) R) * M) ↔
      ∃ c : R, M = Matrix.scalar (Fin 2) c := by
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · rcases exists_ne_zero_mem_of_ne_bot hI with ⟨t, htI, ht0⟩
    have hMu := hcomm (sl2UpperShear t) (sl2UpperShear_mem_principalCongruence htI)
    have hMl := hcomm (sl2LowerShear t) (sl2LowerShear_mem_principalCongruence htI)
    have h10 : M 1 0 = 0 := by
      have e00 := congrFun (congrFun hMu 0) 0
      simp only [sl2UpperShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
        add_zero] at e00
      have htM10 : t * M 1 0 = 0 := by linear_combination -e00
      exact (mul_eq_zero.mp htM10).resolve_left ht0
    have hdiag : M 0 0 = M 1 1 := by
      have e01 := congrFun (congrFun hMu 0) 1
      simp only [sl2UpperShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
        one_mul] at e01
      have hdiff : (M 0 0 - M 1 1) * t = 0 := by linear_combination e01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ht0)
    have h01 : M 0 1 = 0 := by
      have e00 := congrFun (congrFun hMl 0) 0
      simp only [sl2LowerShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_mul,
        zero_mul, add_zero] at e00
      exact (mul_eq_zero.mp (add_eq_left.mp e00)).resolve_right ht0
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simpa using h01
    · fin_cases j
      · simpa using h10
      · simpa using hdiag.symm
  · rintro ⟨c, rfl⟩ g _
    rw [scalar_mul_fin2, mul_scalar_fin2]

/-- Kato Theorem 14.2(2) rank-`1` unipotent witness: for any nonzero ideal `I` of an integral
domain `R`, `sl2PrincipalCongruence I` contains an element `τ` whose fixed submodule
`ker(toLin'(τ - 1))` in `R²` is `R`-linearly isomorphic to `R` (free of rank `1`). -/
theorem exists_unipotent_fixed_equiv_ring_in_sl2PrincipalCongruence {R : Type*} [CommRing R]
    [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ τ ∈ sl2PrincipalCongruence I,
      Nonempty (LinearMap.ker (Matrix.toLin' ((τ : Matrix (Fin 2) (Fin 2) R) - 1)) ≃ₗ[R] R) := by
  rcases exists_ne_zero_mem_of_ne_bot hI with ⟨t, htI, ht0⟩
  refine ⟨sl2UpperShear t, sl2UpperShear_mem_principalCongruence htI, ?_⟩
  let K := LinearMap.ker (Matrix.toLin' ((sl2UpperShear t : Matrix (Fin 2) (Fin 2) R) - 1))
  have hmem_iff : ∀ v : Fin 2 → R, v ∈ K ↔ v 1 = 0 := by
    intro v
    simp only [K, LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · intro hv
      have h0 := congrFun hv 0
      have ht : t * v 1 = 0 := by
        simpa [sl2UpperShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      exact (mul_eq_zero.mp ht).resolve_left ht0
    · intro hv1
      ext i
      fin_cases i
      · simp [sl2UpperShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
      · simp [sl2UpperShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
  refine ⟨{
    toFun := fun x ↦ x.1 0
    invFun := fun r ↦ ⟨![r, 0], (hmem_iff ![r, 0]).mpr rfl⟩
    left_inv := fun ⟨v, hv⟩ ↦ by
      ext i
      fin_cases i
      · rfl
      · exact ((hmem_iff v).mp hv).symm
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }⟩

-- Concrete non-vacuity check on `SL₂(ℤ)` at prime ideal `(5) ≠ ⊥`.
example : ∃ τ ∈ sl2PrincipalCongruence (Ideal.span {(5 : ℤ)}),
    Nonempty (LinearMap.ker (Matrix.toLin' ((τ : Matrix (Fin 2) (Fin 2) ℤ) - 1)) ≃ₗ[ℤ] ℤ) := by
  refine exists_unipotent_fixed_equiv_ring_in_sl2PrincipalCongruence ?_
  intro hbot
  have hmem : (5 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span (Set.mem_singleton (5 : ℤ))
  norm_num [Ideal.mem_bot] at hmem

end KatoCongruence

end PaperLib.NumberTheory.KatoImageLgc
