module

public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.Algebra.Quaternion.SplittingCriterion
public import TauCeti.NumberTheory.HilbertSymbol.Basic

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Torus Embeddings into Quaternion and Matrix Algebras

Gross-Prasad and Eichler theory of quadratic torus embeddings into `ℍ[F,a,b]` and `M₂(R)` for
Saito-Tunnell dichotomy and Waldspurger's toric period formula:
1. Pure-quaternion torus parametrization (`pureQuatSquareSet`, `pureTorusEmbed`,
   `pureTorusUnitsHom`, `pureTorusEmbedEquiv`).
2. Companion matrix torus, Eichler optimality, and Heegner embeddings (`companionTorusHom`,
   `IsOptimalEmbedding`, `eichlerSubring`, `heegnerOptimalEmbed`, `algebraMap_heegner_rel`).
3. Hasse sign and base-change splitting (`hasseSign`, `hilbertSymbol_baseChange_eq_one_of_embed`,
   `nonempty_algHom_iff_hasseSign_baseChange_eq_one`).
4. Noncentral Skolem-Noether conjugacy and Galois normalizer (`exists_unit_conj_algHom`,
   `exists_galoisNormalizer`).
5. Unconditional witnesses and sharpness counterexamples (`gaussLipschitzEmbed`,
   `gaussHeegnerFiveEmbed`, `not_isOptimalEmbedding_conductorTwoGaussSubring`,
   `isEmpty_algHom_rat_two_hamilton`).
-/

@[expose] public section

open scoped QuadraticAlgebra Quaternion TensorProduct

namespace Automorphic.OptimalTorus

/-! ### 1. Pure-quaternion square locus and torus algebra homomorphisms -/

section PureTorus

/-- The locus of pure quaternions `u ∈ ℍ[R,a,b]` (`u.re = 0`) satisfying `u² = d`. -/
def pureQuatSquareSet (R : Type*) [CommRing R] (a b d : R) : Set ℍ[R,a,b] :=
  {u : ℍ[R,a,b] | u.re = 0 ∧ u * u = algebraMap R ℍ[R,a,b] d}

/-- Membership in `pureQuatSquareSet R a b d` means vanishing real part and square `d`. -/
theorem mem_pureQuatSquareSet_iff {R : Type*} [CommRing R] {a b d : R} {u : ℍ[R,a,b]} :
    u ∈ pureQuatSquareSet R a b d ↔ u.re = 0 ∧ u * u = algebraMap R ℍ[R,a,b] d := Iff.rfl

private lemma sq_coords_of_re_eq_zero {R : Type*} [CommRing R] {a b d : R} {u : ℍ[R,a,b]}
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) :
    a * u.imI ^ 2 + b * u.imJ ^ 2 - a * b * u.imK ^ 2 = d := by
  have hre := congrArg QuaternionAlgebra.re hu_sq
  simp only [QuaternionAlgebra.re_mul, hu_re, QuaternionAlgebra.algebraMap_eq] at hre
  linear_combination hre

/-- Coordinate characterization of `pureQuatSquareSet R a b d`. -/
theorem mem_pureQuatSquareSet_iff_coords {R : Type*} [CommRing R] {a b d : R} {u : ℍ[R,a,b]} :
    u ∈ pureQuatSquareSet R a b d ↔
      u.re = 0 ∧ a * u.imI ^ 2 + b * u.imJ ^ 2 - a * b * u.imK ^ 2 = d := by
  rw [mem_pureQuatSquareSet_iff]
  refine ⟨fun ⟨hre, hsq⟩ ↦ ⟨hre, sq_coords_of_re_eq_zero hre hsq⟩, fun ⟨hre, hc⟩ ↦ ⟨hre, ?_⟩⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · simp only [QuaternionAlgebra.re_mul, hre, QuaternionAlgebra.algebraMap_eq]
    linear_combination hc
  · simp only [QuaternionAlgebra.imI_mul, hre, QuaternionAlgebra.algebraMap_eq]
    ring
  · simp only [QuaternionAlgebra.imJ_mul, hre, QuaternionAlgebra.algebraMap_eq]
    ring
  · simp only [QuaternionAlgebra.imK_mul, hre, QuaternionAlgebra.algebraMap_eq]
    ring

/-- Quaternion conjugation negates every element of `pureQuatSquareSet`. -/
theorem star_eq_neg_of_mem_pureQuatSquareSet {R : Type*} [CommRing R] {a b d : R}
    {u : ℍ[R,a,b]} (hu : u ∈ pureQuatSquareSet R a b d) : star u = -u :=
  QuaternionAlgebra.ext (by simp [hu.1]) rfl rfl rfl

/-- Every pure square root `u` of `d` has reduced norm `-d`. -/
theorem normForm_eq_neg_of_mem_pureQuatSquareSet {R : Type*} [CommRing R] {a b d : R}
    {u : ℍ[R,a,b]} (hu : u ∈ pureQuatSquareSet R a b d) :
    QuaternionAlgebra.normForm a 0 b u = -d := by
  obtain ⟨hre, hc⟩ := mem_pureQuatSquareSet_iff_coords.mp hu
  rw [QuaternionAlgebra.normForm_apply_coordinates, hre]
  linear_combination -hc

/-- Negation preserves `pureQuatSquareSet`. -/
theorem neg_mem_pureQuatSquareSet {R : Type*} [CommRing R] {a b d : R} {u : ℍ[R,a,b]}
    (hu : u ∈ pureQuatSquareSet R a b d) : -u ∈ pureQuatSquareSet R a b d :=
  ⟨by simp [hu.1], (neg_mul_neg u u).trans hu.2⟩

/-- Pure quaternion `u` (`u.re = 0`, `u² = d`) induces `QuadraticAlgebra R d 0 →ₐ[R] ℍ[R,a,b]`. -/
def pureTorusEmbed {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) :
    QuadraticAlgebra R d 0 →ₐ[R] ℍ[R,a,b] where
  toFun z := ⟨z.re, z.im * u.imI, z.im * u.imJ, z.im * u.imK⟩
  map_one' := by exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  map_mul' z w := by
    have hc := sq_coords_of_re_eq_zero hu_re hu_sq
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · simp only [QuadraticAlgebra.re_mul, QuaternionAlgebra.re_mul]
      linear_combination -(z.im * w.im) * hc
    · simp only [QuadraticAlgebra.im_mul, QuaternionAlgebra.imI_mul]
      ring
    · simp only [QuadraticAlgebra.im_mul, QuaternionAlgebra.imJ_mul]
      ring
    · simp only [QuadraticAlgebra.im_mul, QuaternionAlgebra.imK_mul]
      ring
  map_zero' := by exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  map_add' z w := by
    exact QuaternionAlgebra.ext (by simp) (by simp [add_mul])
      (by simp [add_mul]) (by simp [add_mul])
  commutes' r := by
    exact QuaternionAlgebra.ext (by simp [QuaternionAlgebra.algebraMap_eq])
      (by simp [QuaternionAlgebra.algebraMap_eq]) (by simp [QuaternionAlgebra.algebraMap_eq])
      (by simp [QuaternionAlgebra.algebraMap_eq])

/-- Expansion of `pureTorusEmbed` in `{1, u}`: `z ↦ algebraMap R _ z.re + z.im • u`. -/
theorem pureTorusEmbed_apply {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) (z : QuadraticAlgebra R d 0) :
    pureTorusEmbed u hu_re hu_sq z = algebraMap R ℍ[R,a,b] z.re + z.im • u :=
  QuaternionAlgebra.ext (by simp [pureTorusEmbed, QuaternionAlgebra.algebraMap_eq, hu_re])
    (by simp [pureTorusEmbed, QuaternionAlgebra.algebraMap_eq])
    (by simp [pureTorusEmbed, QuaternionAlgebra.algebraMap_eq])
    (by simp [pureTorusEmbed, QuaternionAlgebra.algebraMap_eq])

/-- The real part of `pureTorusEmbed u hu_re hu_sq z` equals `z.re`. -/
theorem re_pureTorusEmbed {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) (z : QuadraticAlgebra R d 0) :
    (pureTorusEmbed u hu_re hu_sq z).re = z.re := rfl

/-- `pureTorusEmbed` sends the canonical generator `ω = ⟨0, 1⟩` to `u`. -/
@[simp]
theorem pureTorusEmbed_omega {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) :
    pureTorusEmbed u hu_re hu_sq QuadraticAlgebra.omega = u :=
  QuaternionAlgebra.ext (by simp [pureTorusEmbed, hu_re]) (by simp [pureTorusEmbed])
    (by simp [pureTorusEmbed]) (by simp [pureTorusEmbed])

/-- `pureTorusEmbed` intertwines quadratic `star` with quaternion `star`. -/
@[simp]
theorem pureTorusEmbed_star {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) (z : QuadraticAlgebra R d 0) :
    pureTorusEmbed u hu_re hu_sq (star z) = star (pureTorusEmbed u hu_re hu_sq z) :=
  QuaternionAlgebra.ext (by simp [pureTorusEmbed]) (by simp [pureTorusEmbed])
    (by simp [pureTorusEmbed]) (by simp [pureTorusEmbed])

/-- Twice the quaternion real part of `pureTorusEmbed u hu_re hu_sq z` is the quadratic trace. -/
theorem two_mul_re_pureTorusEmbed {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) (z : QuadraticAlgebra R d 0) :
    2 * (pureTorusEmbed u hu_re hu_sq z).re = QuadraticAlgebra.trace z := by
  rw [re_pureTorusEmbed, QuadraticAlgebra.trace_def]
  ring

/-- Reduced trace compatibility: `φ(z) + star (φ(z)) = algebraMap R _ (trace z)`. -/
theorem add_star_pureTorusEmbed {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) (z : QuadraticAlgebra R d 0) :
    pureTorusEmbed u hu_re hu_sq z + star (pureTorusEmbed u hu_re hu_sq z) =
      algebraMap R ℍ[R,a,b] (QuadraticAlgebra.trace z) := by
  rw [← pureTorusEmbed_star, ← map_add, ← QuadraticAlgebra.algebraMap_trace_eq_add_star,
    AlgHom.commutes]

/-- Reduced norm compatibility along `pureTorusEmbed`. -/
theorem normForm_pureTorusEmbed {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) (z : QuadraticAlgebra R d 0) :
    QuaternionAlgebra.normForm a 0 b (pureTorusEmbed u hu_re hu_sq z) = z.norm := by
  have hc := sq_coords_of_re_eq_zero hu_re hu_sq
  rw [QuaternionAlgebra.normForm_apply_coordinates, QuadraticAlgebra.norm_def]
  dsimp [pureTorusEmbed]
  linear_combination -(z.im ^ 2) * hc

/-- Induced group homomorphism on unit groups `(QuadraticAlgebra R d 0)ˣ →* ℍ[R,a,b]ˣ`. -/
def pureTorusUnitsHom {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d) :
    (QuadraticAlgebra R d 0)ˣ →* ℍ[R,a,b]ˣ :=
  Units.map (pureTorusEmbed u hu_re hu_sq).toMonoidHom

/-- Coercion compatibility for `pureTorusUnitsHom`. -/
@[simp]
theorem val_pureTorusUnitsHom {R : Type*} [CommRing R] {a b d : R} (u : ℍ[R,a,b])
    (hu_re : u.re = 0) (hu_sq : u * u = algebraMap R ℍ[R,a,b] d)
    (z : (QuadraticAlgebra R d 0)ˣ) :
    (pureTorusUnitsHom u hu_re hu_sq z : ℍ[R,a,b]) =
      pureTorusEmbed u hu_re hu_sq (z : QuadraticAlgebra R d 0) := rfl

/-- Over `[Field F] [Invertible (2 : F)]` with `¬ IsSquare d`, any `u` with `u² = d` is pure. -/
theorem re_eq_zero_of_mul_self_eq_algebraMap {F : Type*} [Field F] [Invertible (2 : F)]
    {a b d : F} (hd : ¬ IsSquare d) {u : ℍ[F,a,b]}
    (hu : u * u = algebraMap F ℍ[F,a,b] d) : u.re = 0 := by
  by_contra hre
  have h2re : (2 : F) * u.re ≠ 0 := mul_ne_zero (isUnit_of_invertible (2 : F)).ne_zero hre
  have himI : (2 : F) * u.re * u.imI = 0 := by
    have h := congrArg QuaternionAlgebra.imI hu
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.algebraMap_eq] at h
    linear_combination h
  have himJ : (2 : F) * u.re * u.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hu
    simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.algebraMap_eq] at h
    linear_combination h
  have himK : (2 : F) * u.re * u.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imK hu
    simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq] at h
    linear_combination h
  have hI : u.imI = 0 := (mul_eq_zero.mp himI).resolve_left h2re
  have hJ : u.imJ = 0 := (mul_eq_zero.mp himJ).resolve_left h2re
  have hK : u.imK = 0 := (mul_eq_zero.mp himK).resolve_left h2re
  have hsq_re := congrArg QuaternionAlgebra.re hu
  simp only [QuaternionAlgebra.re_mul, hI, hJ, hK, QuaternionAlgebra.algebraMap_eq] at hsq_re
  exact hd ⟨u.re, by linear_combination -hsq_re⟩

/-- Every `F`-algebra homomorphism `QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]` (`¬ IsSquare d`) maps
`ω = ⟨0, 1⟩` into `pureQuatSquareSet F a b d`. -/
theorem omega_mem_pureQuatSquareSet_of_algHom {F : Type*} [Field F] [Invertible (2 : F)]
    {a b d : F} (hd : ¬ IsSquare d) (ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) :
    ι QuadraticAlgebra.omega ∈ pureQuatSquareSet F a b d := by
  have hsq : ι QuadraticAlgebra.omega * ι QuadraticAlgebra.omega = algebraMap F ℍ[F,a,b] d := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  exact ⟨re_eq_zero_of_mul_self_eq_algebraMap hd hsq, hsq⟩

/-- Every `ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]` (`¬ IsSquare d`) equals `pureTorusEmbed`
at `ι ω`. -/
theorem algHom_eq_pureTorusEmbed {F : Type*} [Field F] [Invertible (2 : F)]
    {a b d : F} (hd : ¬ IsSquare d) (ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) :
    ι = pureTorusEmbed (ι QuadraticAlgebra.omega)
      (omega_mem_pureQuatSquareSet_of_algHom hd ι).1
      (omega_mem_pureQuatSquareSet_of_algHom hd ι).2 := by
  apply QuadraticAlgebra.algHom_ext
  rw [pureTorusEmbed_omega]

/-- When `¬ IsSquare d`, every `ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]` is injective. -/
theorem algHom_injective_of_not_isSquare {F : Type*} [Field F] {a b d : F}
    (hd : ¬ IsSquare d) (ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) :
    Function.Injective ι := by
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  exact ι.toRingHom.injective

/-- Bijection `pureQuatSquareSet F a b d ≃ (QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b])`. -/
def pureTorusEmbedEquiv {F : Type*} [Field F] [Invertible (2 : F)] (a b : F) {d : F}
    (hd : ¬ IsSquare d) :
    pureQuatSquareSet F a b d ≃ (QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) where
  toFun u := pureTorusEmbed u.1 u.2.1 u.2.2
  invFun ι := ⟨ι QuadraticAlgebra.omega, omega_mem_pureQuatSquareSet_of_algHom hd ι⟩
  left_inv u := Subtype.ext (pureTorusEmbed_omega u.1 u.2.1 u.2.2)
  right_inv ι := (algHom_eq_pureTorusEmbed hd ι).symm

/-- Forward application of `pureTorusEmbedEquiv`. -/
@[simp]
theorem pureTorusEmbedEquiv_apply {F : Type*} [Field F] [Invertible (2 : F)] (a b : F) {d : F}
    (hd : ¬ IsSquare d) (u : pureQuatSquareSet F a b d) :
    pureTorusEmbedEquiv a b hd u = pureTorusEmbed u.1 u.2.1 u.2.2 := rfl

/-- Inverse of `pureTorusEmbedEquiv` evaluates the homomorphism at `ω = ⟨0, 1⟩`. -/
@[simp]
theorem coe_pureTorusEmbedEquiv_symm {F : Type*} [Field F] [Invertible (2 : F)] (a b : F) {d : F}
    (hd : ¬ IsSquare d) (ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) :
    ((pureTorusEmbedEquiv a b hd).symm ι : ℍ[F,a,b]) = ι QuadraticAlgebra.omega := rfl

end PureTorus

/-! ### 2. Companion matrix torus, optimal embeddings, and Heegner Eichler orders -/

section OptimalAndHeegner

private lemma matrix_fin_two_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]

private lemma matrix_of_mul_of {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] :=
  matrix_fin_two_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Companion matrix `R`-algebra homomorphism `⟨x, y⟩ ↦ [[x, d * y], [y, x]]`. -/
def companionTorusHom {R : Type*} [CommRing R] (d : R) :
    QuadraticAlgebra R d 0 →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun z := Matrix.of ![![z.re, d * z.im], ![z.im, z.re]]
  map_one' := by exact matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
  map_mul' z w := by
    rw [matrix_of_mul_of]
    exact matrix_fin_two_ext (by simp [QuadraticAlgebra.re_mul])
      (by simp [QuadraticAlgebra.im_mul, mul_add, mul_left_comm, mul_comm, add_comm])
      (by simp [QuadraticAlgebra.im_mul, add_comm])
      (by simp [QuadraticAlgebra.re_mul, mul_left_comm, mul_comm, add_comm])
  map_zero' := by exact matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
  map_add' z w := by exact matrix_fin_two_ext (by simp) (by simp [mul_add]) (by simp) (by simp)
  commutes' r := by
    exact matrix_fin_two_ext (by simp [Algebra.algebraMap_eq_smul_one])
      (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
      (by simp [Algebra.algebraMap_eq_smul_one])

/-- Matrix entries of `companionTorusHom d z`. -/
theorem companionTorusHom_apply {R : Type*} [CommRing R] (d : R) (z : QuadraticAlgebra R d 0) :
    companionTorusHom d z = Matrix.of ![![z.re, d * z.im], ![z.im, z.re]] := rfl

/-- `companionTorusHom d` sends `ω = ⟨0, 1⟩` to `[[0, d], [1, 0]]`. -/
@[simp]
theorem companionTorusHom_omega {R : Type*} [CommRing R] (d : R) :
    companionTorusHom d QuadraticAlgebra.omega = Matrix.of ![![0, d], ![1, 0]] :=
  matrix_fin_two_ext (by simp [companionTorusHom]) (by simp [companionTorusHom])
    (by simp [companionTorusHom]) (by simp [companionTorusHom])

/-- Determinant of `companionTorusHom d z` equals `QuadraticAlgebra.norm z`. -/
theorem det_companionTorusHom {R : Type*} [CommRing R] (d : R) (z : QuadraticAlgebra R d 0) :
    Matrix.det (companionTorusHom d z) = z.norm := by
  rw [companionTorusHom_apply, Matrix.det_fin_two_of, QuadraticAlgebra.norm_def]
  ring

/-- Trace of `companionTorusHom d z` equals `2 * z.re`. -/
theorem trace_companionTorusHom {R : Type*} [CommRing R] (d : R) (z : QuadraticAlgebra R d 0) :
    Matrix.trace (companionTorusHom d z) = 2 * z.re := by
  rw [companionTorusHom_apply, Matrix.trace_fin_two_of]
  ring

/-- `companionTorusHom d` is unconditionally injective over every commutative ring `R`. -/
theorem companionTorusHom_injective {R : Type*} [CommRing R] (d : R) :
    Function.Injective (companionTorusHom d :
      QuadraticAlgebra R d 0 → Matrix (Fin 2) (Fin 2) R) := fun _ _ h ↦
  QuadraticAlgebra.ext (by simpa [companionTorusHom_apply] using congrFun₂ h 0 0)
    (by simpa [companionTorusHom_apply] using congrFun₂ h 1 0)

/-- Eichler's optimality predicate: `ι : E →+* B` satisfies `ι⁻¹(R_B) = O_E`. -/
def IsOptimalEmbedding {E B : Type*} [Ring E] [Ring B]
    (O_E : Subring E) (R_B : Subring B) (ι : E →+* B) : Prop :=
  (∀ z ∈ O_E, ι z ∈ R_B) ∧ (∀ z : E, ι z ∈ R_B → z ∈ O_E)

/-- Unfolding characterization of `IsOptimalEmbedding`. -/
theorem isOptimalEmbedding_def {E B : Type*} [Ring E] [Ring B]
    (O_E : Subring E) (R_B : Subring B) (ι : E →+* B) :
    IsOptimalEmbedding O_E R_B ι =
      ((∀ z ∈ O_E, ι z ∈ R_B) ∧ (∀ z : E, ι z ∈ R_B → z ∈ O_E)) := rfl

/-- `IsOptimalEmbedding O_E R_B ι` is equivalent to `R_B.comap ι = O_E`. -/
theorem isOptimalEmbedding_iff_comap_eq {E B : Type*} [Ring E] [Ring B]
    (O_E : Subring E) (R_B : Subring B) (ι : E →+* B) :
    IsOptimalEmbedding O_E R_B ι ↔ R_B.comap ι = O_E := by
  rw [isOptimalEmbedding_def, Subring.ext_iff]
  exact ⟨fun ⟨h₁, h₂⟩ z ↦ ⟨h₂ z, h₁ z⟩,
    fun h ↦ ⟨fun z hz ↦ (h z).mpr hz, fun z hz ↦ (h z).mp hz⟩⟩

/-- Inner conjugation of a ring homomorphism `ι : E →+* B` by a unit `u : Bˣ`. -/
def unitConjRingHom {E B : Type*} [Ring E] [Ring B] (u : Bˣ) (ι : E →+* B) : E →+* B where
  toFun z := (u : B) * ι z * ((u⁻¹ : Bˣ) : B)
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [map_add, mul_add, add_mul]

/-- Pointwise formula for `unitConjRingHom`. -/
@[simp]
theorem unitConjRingHom_apply {E B : Type*} [Ring E] [Ring B] (u : Bˣ) (ι : E →+* B) (z : E) :
    unitConjRingHom u ι z = (u : B) * ι z * ((u⁻¹ : Bˣ) : B) := rfl

/-- Conjugating `ι` by `1 : Bˣ` leaves `ι` unchanged. -/
@[simp]
theorem unitConjRingHom_one {E B : Type*} [Ring E] [Ring B] (ι : E →+* B) :
    unitConjRingHom (1 : Bˣ) ι = ι := by
  ext z
  simp

/-- Group-action law for `unitConjRingHom`. -/
theorem unitConjRingHom_mul {E B : Type*} [Ring E] [Ring B] (u v : Bˣ) (ι : E →+* B) :
    unitConjRingHom (u * v) ι = unitConjRingHom u (unitConjRingHom v ι) := by
  ext z
  simp [mul_assoc]

/-- Optimality into `R_B` is invariant under conjugation by `u : Bˣ` when `u, u⁻¹ ∈ R_B`. -/
theorem isOptimalEmbedding_unitConjRingHom_iff {E B : Type*} [Ring E] [Ring B]
    (O_E : Subring E) (R_B : Subring B) (ι : E →+* B) {u : Bˣ}
    (hu : (u : B) ∈ R_B) (hu_inv : ((u⁻¹ : Bˣ) : B) ∈ R_B) :
    IsOptimalEmbedding O_E R_B (unitConjRingHom u ι) ↔ IsOptimalEmbedding O_E R_B ι := by
  have hmem : ∀ z : E, unitConjRingHom u ι z ∈ R_B ↔ ι z ∈ R_B := fun z ↦
    ⟨fun hz ↦ by simpa [unitConjRingHom_apply, mul_assoc] using
      R_B.mul_mem (R_B.mul_mem hu_inv hz) hu,
     fun hz ↦ R_B.mul_mem (R_B.mul_mem hu hz) hu_inv⟩
  simp only [isOptimalEmbedding_def, hmem]

/-- `IsOptimalEmbedding O_E R_B` is invariant under conjugation by units `w : R_Bˣ`. -/
theorem isOptimalEmbedding_conj_subringUnit_iff {E B : Type*} [Ring E] [Ring B]
    (O_E : Subring E) (R_B : Subring B) (ι : E →+* B) (w : R_Bˣ) :
    IsOptimalEmbedding O_E R_B (unitConjRingHom (Units.map R_B.subtype.toMonoidHom w) ι) ↔
      IsOptimalEmbedding O_E R_B ι :=
  isOptimalEmbedding_unitConjRingHom_iff O_E R_B ι (w : R_B).2 ((w⁻¹ : R_Bˣ) : R_B).2

/-- The standard Eichler subring `R₀(N) ⊆ M₂(R)` of level `N` (`N ∣ M 1 0`). -/
def eichlerSubring (R : Type*) [CommRing R] (N : R) : Subring (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M : Matrix (Fin 2) (Fin 2) R | N ∣ M 1 0}
  mul_mem' {A B} hA hB := by
    change N ∣ (A * B) 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
  one_mem' := by simp
  add_mem' hA hB := dvd_add hA hB
  zero_mem' := by simp
  neg_mem' hA := dvd_neg.mpr hA

/-- Membership in `eichlerSubring R N` is divisibility `N ∣ M 1 0`. -/
theorem mem_eichlerSubring_iff {R : Type*} [CommRing R] {N : R} {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ eichlerSubring R N ↔ N ∣ M 1 0 := Iff.rfl

/-- At level `N = 1`, the Eichler subring is the full matrix ring `M₂(R)`. -/
@[simp]
theorem eichlerSubring_one (R : Type*) [CommRing R] : eichlerSubring R 1 = ⊤ := by
  ext M
  simp [mem_eichlerSubring_iff]

/-- The integral quadratic order `R[√d]` inside `QuadraticAlgebra K (algebraMap R K d) 0`. -/
def quadOrderSubring (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (d : R) :
    Subring (QuadraticAlgebra K (algebraMap R K d) 0) where
  carrier := {z | ∃ x y : R, z.re = algebraMap R K x ∧ z.im = algebraMap R K y}
  mul_mem' := by
    rintro _ _ ⟨x₁, y₁, hx₁, hy₁⟩ ⟨x₂, y₂, hx₂, hy₂⟩
    exact ⟨x₁ * x₂ + d * y₁ * y₂, x₁ * y₂ + y₁ * x₂,
      by simp [hx₁, hy₁, hx₂, hy₂], by simp [hx₁, hy₁, hx₂, hy₂]⟩
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, hx₁, hy₁⟩ ⟨x₂, y₂, hx₂, hy₂⟩
    exact ⟨x₁ + x₂, y₁ + y₂, by simp [hx₁, hx₂], by simp [hy₁, hy₂]⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, y, hx, hy⟩
    exact ⟨-x, -y, by simp [hx], by simp [hy]⟩

/-- The level-`N` integral Eichler order inside `Matrix (Fin 2) (Fin 2) K`. -/
def eichlerOrderSubring (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (N : R) :
    Subring (Matrix (Fin 2) (Fin 2) K) :=
  (eichlerSubring R N).map (RingHom.mapMatrix (algebraMap R K))

/-- Heegner `K`-algebra embedding `⟨x, y⟩ ↦ [[x + t * y, -(m * y)], [N * y, x - t * y]]`
associated to `t² - d = N * m`. -/
def heegnerOptimalEmbed {K : Type*} [CommRing K] {d t N m : K} (ht : t ^ 2 - d = N * m) :
    QuadraticAlgebra K d 0 →ₐ[K] Matrix (Fin 2) (Fin 2) K where
  toFun z := Matrix.of ![![z.re + t * z.im, -(m * z.im)], ![N * z.im, z.re - t * z.im]]
  map_one' := by exact matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
  map_mul' z w := by
    rw [matrix_of_mul_of]
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_
    · dsimp
      linear_combination -(z.im * w.im) * ht
    · dsimp
      ring
    · dsimp
      ring
    · dsimp
      linear_combination -(z.im * w.im) * ht
  map_zero' := by exact matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
  map_add' z w := by
    exact matrix_fin_two_ext (by simp [mul_add, add_add_add_comm]) (by simp [mul_add, add_comm])
      (by simp [mul_add]) (by simp [mul_add, sub_add_sub_comm])
  commutes' r := by
    exact matrix_fin_two_ext (by simp [Algebra.algebraMap_eq_smul_one])
      (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
      (by simp [Algebra.algebraMap_eq_smul_one])

/-- Matrix entries of `heegnerOptimalEmbed ht z`. -/
theorem heegnerOptimalEmbed_apply {K : Type*} [CommRing K] {d t N m : K}
    (ht : t ^ 2 - d = N * m) (z : QuadraticAlgebra K d 0) :
    heegnerOptimalEmbed ht z =
      Matrix.of ![![z.re + t * z.im, -(m * z.im)], ![N * z.im, z.re - t * z.im]] := rfl

/-- Value of `heegnerOptimalEmbed ht` on `ω = ⟨0, 1⟩`. -/
@[simp]
theorem heegnerOptimalEmbed_omega {K : Type*} [CommRing K] {d t N m : K}
    (ht : t ^ 2 - d = N * m) :
    heegnerOptimalEmbed ht QuadraticAlgebra.omega = Matrix.of ![![t, -m], ![N, -t]] :=
  matrix_fin_two_ext (by simp [heegnerOptimalEmbed]) (by simp [heegnerOptimalEmbed])
    (by simp [heegnerOptimalEmbed]) (by simp [heegnerOptimalEmbed])

/-- Determinant of `heegnerOptimalEmbed ht z` equals `QuadraticAlgebra.norm z`. -/
theorem det_heegnerOptimalEmbed {K : Type*} [CommRing K] {d t N m : K}
    (ht : t ^ 2 - d = N * m) (z : QuadraticAlgebra K d 0) :
    Matrix.det (heegnerOptimalEmbed ht z) = z.norm := by
  rw [heegnerOptimalEmbed_apply, Matrix.det_fin_two_of, QuadraticAlgebra.norm_def]
  linear_combination -(z.im ^ 2) * ht

/-- Trace of `heegnerOptimalEmbed ht z` equals `2 * z.re`. -/
theorem trace_heegnerOptimalEmbed {K : Type*} [CommRing K] {d t N m : K}
    (ht : t ^ 2 - d = N * m) (z : QuadraticAlgebra K d 0) :
    Matrix.trace (heegnerOptimalEmbed ht z) = 2 * z.re := by
  rw [heegnerOptimalEmbed_apply, Matrix.trace_fin_two_of]
  ring

/-- Pushing the Heegner norm relation `t² - d = N * m` along `algebraMap R K`. -/
theorem algebraMap_heegner_rel {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {d t N m : R} (ht : t ^ 2 - d = N * m) :
    (algebraMap R K t) ^ 2 - algebraMap R K d = algebraMap R K N * algebraMap R K m := by
  rw [← map_pow, ← map_sub, ht, map_mul]

/-- **Heegner Optimal Embedding Theorem**: when `t² - d = N * m` in `R` and `algebraMap R K N` is
left-regular in `K`, `heegnerOptimalEmbed` optimally embeds `quadOrderSubring R K d` into
`eichlerOrderSubring R K N`. -/
theorem isOptimalEmbedding_heegnerOptimalEmbed {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {d t N m : R} (ht : t ^ 2 - d = N * m) (hN : IsLeftRegular (algebraMap R K N)) :
    IsOptimalEmbedding (quadOrderSubring R K d) (eichlerOrderSubring R K N)
      (heegnerOptimalEmbed (algebraMap_heegner_rel (K := K) ht)).toRingHom := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨x, y, hx, hy⟩
    refine ⟨Matrix.of ![![x + t * y, -(m * y)], ![N * y, x - t * y]], ⟨y, rfl⟩, ?_⟩
    exact matrix_fin_two_ext (by simp [heegnerOptimalEmbed, hx, hy])
      (by simp [heegnerOptimalEmbed, hy]) (by simp [heegnerOptimalEmbed, hy])
      (by simp [heegnerOptimalEmbed, hx, hy])
  · rintro z ⟨A, ⟨k, hk⟩, hA⟩
    have h10 : algebraMap R K N * z.im = algebraMap R K N * algebraMap R K k := by
      simpa [heegnerOptimalEmbed, hk, map_mul] using (congrFun₂ hA 1 0).symm
    have him : z.im = algebraMap R K k := hN h10
    have h00 : z.re + algebraMap R K t * z.im = algebraMap R K (A 0 0) := by
      simpa [heegnerOptimalEmbed] using (congrFun₂ hA 0 0).symm
    refine ⟨A 0 0 - t * k, k, ?_, him⟩
    rw [map_sub, map_mul, ← h00, him]
    ring

/-- Specialization over `FractionRing R` of an integral domain `R` for `N ≠ 0`. -/
theorem isOptimalEmbedding_heegnerOptimalEmbed_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    {d t N m : R} (ht : t ^ 2 - d = N * m) (hN : N ≠ 0) :
    IsOptimalEmbedding (quadOrderSubring R (FractionRing R) d)
      (eichlerOrderSubring R (FractionRing R) N)
      (heegnerOptimalEmbed (algebraMap_heegner_rel (K := FractionRing R) ht)).toRingHom :=
  isOptimalEmbedding_heegnerOptimalEmbed ht (mul_right_injective₀
    ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing R)).not.mpr hN))

/-- Arithmetic specialization over `(ℤ, ℚ)` for `d t N m : ℤ` with `t² - d = N * m` and `N ≠ 0`. -/
theorem isOptimalEmbedding_heegnerOptimalEmbed_int {d t N m : ℤ} (ht : t ^ 2 - d = N * m)
    (hN : N ≠ 0) :
    IsOptimalEmbedding (quadOrderSubring ℤ ℚ d) (eichlerOrderSubring ℤ ℚ N)
      (heegnerOptimalEmbed (algebraMap_heegner_rel (K := ℚ) ht)).toRingHom :=
  isOptimalEmbedding_heegnerOptimalEmbed ht (mul_right_injective₀ (by simpa using hN))

end OptimalAndHeegner

/-! ### 3. Hasse sign, base-change splitting, and quadratic field embeddability -/

section BaseChangeSplitting

@[instance_reducible]
private def invertibleTwoOfAlgebra (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Invertible (2 : F)] : Invertible (2 : E) where
  invOf := algebraMap F E (⅟(2 : F))
  invOf_mul_self := by rw [← map_ofNat (algebraMap F E) 2, ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by rw [← map_ofNat (algebraMap F E) 2, ← map_mul, mul_invOf_self, map_one]

/-- The Hasse / Hilbert splitting sign of `ℍ[F,a,b]`, taking values in `ℤˣ = {+1, -1}`. -/
noncomputable def hasseSign {F : Type*} [Field F] (a b : Fˣ) : ℤˣ := TauCeti.hilbertSymbol a b

/-- Definitional bridge from `hasseSign` to `TauCeti.hilbertSymbol`. -/
theorem hasseSign_def {F : Type*} [Field F] (a b : Fˣ) :
    hasseSign a b = TauCeti.hilbertSymbol a b := rfl

/-- Triviality of `hasseSign` at `b = 1`. -/
@[simp]
theorem hasseSign_one_right {F : Type*} [Field F] (a : Fˣ) : hasseSign a 1 = 1 :=
  TauCeti.hilbertSymbol_one_right a

/-- `hasseSign a (-a) = 1` over every field. -/
@[simp]
theorem hasseSign_neg_self {F : Type*} [Field F] (a : Fˣ) : hasseSign a (-a) = 1 :=
  TauCeti.hilbertSymbol_neg_self a

/-- Symmetry of `hasseSign` when `2` is invertible in `F`. -/
theorem hasseSign_comm {F : Type*} [Field F] [Invertible (2 : F)] (a b : Fˣ) :
    hasseSign a b = hasseSign b a := TauCeti.hilbertSymbol_comm a b

/-- Triviality of `hasseSign` at `a = 1` when `2` is invertible in `F`. -/
@[simp]
theorem hasseSign_one_left {F : Type*} [Field F] [Invertible (2 : F)] (b : Fˣ) :
    hasseSign 1 b = 1 := (hasseSign_comm 1 b).trans (hasseSign_one_right b)

/-- `hasseSign a b = 1` if and only if `ℍ[F,a,b]` splits as `M₂(F)`. -/
theorem hasseSign_eq_one_iff_splits {F : Type*} [Field F] [Invertible (2 : F)] (a b : Fˣ) :
    hasseSign a b = 1 ↔ Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
  TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix a b

/-- `hasseSign a b = -1` if and only if `ℍ[F,a,b]` is a division algebra. -/
theorem hasseSign_eq_neg_one_iff_division {F : Type*} [Field F] [Invertible (2 : F)] (a b : Fˣ) :
    hasseSign a b = -1 ↔ ∀ x : ℍ[F,(a : F),(b : F)], x ≠ 0 → IsUnit x :=
  TauCeti.hilbertSymbol_eq_neg_one_iff_forall_isUnit a b

/-- If `u ∈ pureQuatSquareSet F a b d` and `d` is a square in `E / F`, then `ℍ[E,a,b]` splits. -/
theorem hilbertSymbol_baseChange_eq_one_of_pureQuatSquare {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Invertible (2 : F)] (a b d : Fˣ) {u : ℍ[F,(a : F),(b : F)]}
    (hu : u ∈ pureQuatSquareSet F (a : F) (b : F) (d : F))
    (hdE : IsSquare (algebraMap F E (d : F))) :
    TauCeti.hilbertSymbol (Units.map (algebraMap F E).toMonoidHom a)
      (Units.map (algebraMap F E).toMonoidHom b) = 1 := by
  let : Invertible (2 : E) := invertibleTwoOfAlgebra F E
  obtain ⟨s, hs⟩ := hdE
  obtain ⟨_, hc⟩ := mem_pureQuatSquareSet_iff_coords.mp hu
  rw [TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix,
    TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_anisotropic_normForm]
  intro haniso
  let q : ℍ[E,(Units.map (algebraMap F E).toMonoidHom a : E),
      (Units.map (algebraMap F E).toMonoidHom b : E)] :=
    ⟨s, algebraMap F E u.imI, algebraMap F E u.imJ, algebraMap F E u.imK⟩
  have hq_norm : QuaternionAlgebra.normForm (Units.map (algebraMap F E).toMonoidHom a : E) 0
      (Units.map (algebraMap F E).toMonoidHom b : E) q = 0 := by
    rw [QuaternionAlgebra.normForm_apply_coordinates]
    dsimp [q]
    have hcE := congrArg (algebraMap F E) hc
    simp only [map_add, map_sub, map_mul, map_pow] at hcE
    linear_combination -hs - hcE
  have hs_ne : s ≠ 0 := fun hs0 ↦ (Units.map (algebraMap F E).toMonoidHom d).ne_zero (by
    rw [hs0, mul_zero] at hs
    exact hs)
  exact hs_ne (congrArg QuaternionAlgebra.re (haniso q hq_norm))

/-- Tensor-product base-change splitting `E ⊗[F] ℍ[F,a,b] ≃ₐ[E] Matrix (Fin 2) (Fin 2) E`. -/
theorem nonempty_algEquiv_matrix_baseChange_of_pureQuatSquare {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Invertible (2 : F)] (a b d : Fˣ) {u : ℍ[F,(a : F),(b : F)]}
    (hu : u ∈ pureQuatSquareSet F (a : F) (b : F) (d : F))
    (hdE : IsSquare (algebraMap F E (d : F))) :
    Nonempty (E ⊗[F] ℍ[F,(a : F),(b : F)] ≃ₐ[E] Matrix (Fin 2) (Fin 2) E) := by
  let : Invertible (2 : E) := invertibleTwoOfAlgebra F E
  have hsym := hilbertSymbol_baseChange_eq_one_of_pureQuatSquare (E := E) a b d hu hdE
  rw [TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix] at hsym
  obtain ⟨e⟩ := hsym
  exact ⟨(TauCeti.QuaternionAlgebra.baseChangeTwoParams F E (a : F) (b : F)).trans e⟩

/-- **Base-Change Splitting (Forward)**: if `E = QuadraticAlgebra F d 0` (`¬ IsSquare d`) embeds
into `ℍ[F,a,b]`, then `ℍ[E,a,b]` splits (`TauCeti.hilbertSymbol = 1` over `E`). -/
theorem hilbertSymbol_baseChange_eq_one_of_embed {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) [hd : Fact (¬ IsSquare (d : F))]
    (ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) :
    TauCeti.hilbertSymbol
      (Units.map (algebraMap F (QuadraticAlgebra F (d : F) 0)).toMonoidHom a)
      (Units.map (algebraMap F (QuadraticAlgebra F (d : F) 0)).toMonoidHom b) = 1 :=
  hilbertSymbol_baseChange_eq_one_of_pureQuatSquare a b d
    (omega_mem_pureQuatSquareSet_of_algHom hd.out ι)
    ⟨QuadraticAlgebra.omega, by
      simpa using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := F) (a := (d : F))
        (b := 0)).symm⟩

/-- **Albert-Brauer-Hasse-Noether Local Criterion**: for `a b d : Fˣ` (`Invertible 2`,
`¬ IsSquare d`), `QuadraticAlgebra F d 0` embeds into `ℍ[F,a,b]` iff `hasseSign = 1` over it. -/
theorem nonempty_algHom_iff_hasseSign_baseChange_eq_one {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) [hd : Fact (¬ IsSquare (d : F))] :
    Nonempty (QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) ↔
      hasseSign
        (Units.map (algebraMap F (QuadraticAlgebra F (d : F) 0)).toMonoidHom a)
        (Units.map (algebraMap F (QuadraticAlgebra F (d : F) 0)).toMonoidHom b) = 1 := by
  refine ⟨fun ⟨ι⟩ ↦ hilbertSymbol_baseChange_eq_one_of_embed a b d ι, fun hsplit ↦ ?_⟩
  rw [hasseSign_def, TauCeti.hilbertSymbol_eq_one_iff] at hsplit
  obtain ⟨x, y, hxy_eq⟩ := hsplit
  have hre : (b : F) = x.re ^ 2 + (d : F) * x.im ^ 2 -
      (a : F) * (y.re ^ 2 + (d : F) * y.im ^ 2) := by
    have h := congrArg QuadraticAlgebra.re hxy_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_sub, pow_two, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.algebraMap_im] at h
    linear_combination h
  have him : x.re * x.im - (a : F) * y.re * y.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hxy_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_sub, pow_two, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re] at h
    have h2 : (2 : F) * (x.re * x.im - (a : F) * y.re * y.im) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (isUnit_of_invertible (2 : F)).ne_zero
  by_cases hD : x.im ^ 2 - (a : F) * y.im ^ 2 = 0
  · have hmat : Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
      rw [← TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix]
      by_cases hy1 : y.im = 0
      · have hx1 : x.im = 0 := by
          rw [hy1] at hD
          simpa using hD
        rw [TauCeti.hilbertSymbol_eq_one_iff]
        refine ⟨x.re, y.re, ?_⟩
        rw [hx1, hy1] at hre
        linear_combination hre
      · have ha_sq : IsSquare a := by
          have hratio : (a : F) = (x.im / y.im) * (x.im / y.im) := by
            field_simp [hy1]
            linear_combination -hD
          have hne : x.im / y.im ≠ 0 := fun h0 ↦ a.ne_zero (by
            rw [h0, mul_zero] at hratio
            exact hratio)
          exact ⟨Units.mk0 (x.im / y.im) hne, Units.ext (by simpa using hratio)⟩
        exact TauCeti.hilbertSymbol_eq_one_of_isSquare_left ha_sq b
    obtain ⟨e⟩ := hmat
    exact ⟨e.symm.toAlgHom.comp (companionTorusHom (d : F))⟩
  · let D : F := x.im ^ 2 - (a : F) * y.im ^ 2
    let u : ℍ[F,(a : F),(b : F)] :=
      ⟨0, (x.re * y.im - x.im * y.re) / D, x.im / D, y.im / D⟩
    have hu : u ∈ pureQuatSquareSet F (a : F) (b : F) (d : F) := by
      rw [mem_pureQuatSquareSet_iff_coords]
      refine ⟨rfl, ?_⟩
      dsimp [u, D]
      field_simp [hD]
      linear_combination (x.im ^ 2 - (a : F) * y.im ^ 2) * hre +
        (x.re * x.im - (a : F) * y.re * y.im) * him
    exact ⟨pureTorusEmbed u hu.1 hu.2⟩

end BaseChangeSplitting

/-! ### 4. Noncentral Skolem-Noether conjugacy and Galois normalizer -/

section SkolemNoetherAndNormalizer

private lemma pure_anticommute_of_ortho {R : Type*} [CommRing R] {a b : R}
    {q u : ℍ[R,a,b]} (hq : q.re = 0) (hu : u.re = 0)
    (hortho : a * q.imI * u.imI + b * q.imJ * u.imJ - a * b * q.imK * u.imK = 0) :
    q * u = -u * q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, hq, hu]
    linear_combination 2 * hortho
  · simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, hq, hu]
    ring
  · simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, hq, hu]
    ring
  · simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, hq, hu]
    ring

/-- Every `u ∈ pureQuatSquareSet F a b d` (`a b d : Fˣ`, `¬ IsSquare d`) admits an anticommuting
quaternion unit `j ∈ ℍ[F,a,b]ˣ` satisfying `j * u * j⁻¹ = -u`. -/
theorem exists_unit_anticommute_of_mem_pureQuatSquareSet {F : Type*} [Field F]
    (a b d : Fˣ) (hd : ¬ IsSquare (d : F))
    {u : ℍ[F,(a : F),(b : F)]} (hu : u ∈ pureQuatSquareSet F (a : F) (b : F) (d : F)) :
    ∃ j : ℍ[F,(a : F),(b : F)]ˣ,
      (j : ℍ[F,(a : F),(b : F)]) * u * ((j⁻¹ : ℍ[F,(a : F),(b : F)]ˣ) : _) = -u := by
  obtain ⟨hre, hc⟩ := mem_pureQuatSquareSet_iff_coords.mp hu
  have hconj : ∀ q : ℍ[F,(a : F),(b : F)], IsUnit q → q * u = -u * q →
      ∃ j : ℍ[F,(a : F),(b : F)]ˣ,
        (j : ℍ[F,(a : F),(b : F)]) * u * ((j⁻¹ : ℍ[F,(a : F),(b : F)]ˣ) : _) = -u := by
    rintro q ⟨j, rfl⟩ hanti
    exact ⟨j, by rw [hanti, mul_assoc, j.mul_inv, mul_one]⟩
  by_cases h12 : (a : F) * u.imI ^ 2 + (b : F) * u.imJ ^ 2 ≠ 0
  · let q₁ : ℍ[F,(a : F),(b : F)] := ⟨0, -(b : F) * u.imJ, (a : F) * u.imI, 0⟩
    have hnorm₁ : QuaternionAlgebra.normForm (a : F) 0 (b : F) q₁ ≠ 0 := by
      rw [QuaternionAlgebra.normForm_apply_coordinates]
      dsimp [q₁]
      intro h0
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr a.ne_zero) b.ne_zero) h12
        (by linear_combination h0)
    exact hconj q₁ ((QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _).mpr hnorm₁.isUnit)
      (pure_anticommute_of_ortho rfl hre (by
        dsimp [q₁]
        ring))
  · push Not at h12
    have hd_u3 : -(a : F) * (b : F) * u.imK ^ 2 = (d : F) := by linear_combination hc - h12
    have hu3_ne : u.imK ≠ 0 := fun h0 ↦ d.ne_zero (by
      rw [h0] at hd_u3
      simpa using hd_u3.symm)
    by_cases hu1 : u.imI = 0
    · have hu2 : u.imJ = 0 := by
        rw [hu1] at h12
        simpa [b.ne_zero] using h12
      let q₂ : ℍ[F,(a : F),(b : F)] := ⟨0, 1, 0, 0⟩
      have hunit₂ : IsUnit q₂ := by
        rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit,
          QuaternionAlgebra.normForm_apply_coordinates]
        simp [q₂]
      exact hconj q₂ hunit₂ (pure_anticommute_of_ortho rfl hre (by simp [q₂, hu1, hu2]))
    · let q₃ : ℍ[F,(a : F),(b : F)] := ⟨0, (b : F) * u.imK, 0, u.imI⟩
      have hnorm₃ : QuaternionAlgebra.normForm (a : F) 0 (b : F) q₃ ≠ 0 := by
        rw [QuaternionAlgebra.normForm_apply_coordinates]
        dsimp [q₃]
        intro h0
        have hb_sq : u.imI ^ 2 - (b : F) * u.imK ^ 2 = 0 :=
          (mul_eq_zero.mp (show (a : F) * (b : F) * (u.imI ^ 2 - (b : F) * u.imK ^ 2) = 0 by
            linear_combination h0)).resolve_left (mul_ne_zero a.ne_zero b.ne_zero)
        apply hd ⟨u.imI * u.imJ / u.imK, ?_⟩
        field_simp [hu3_ne]
        linear_combination -u.imK ^ 2 * hd_u3 - u.imK ^ 2 * h12 +
          ((a : F) * u.imK ^ 2 - u.imJ ^ 2) * hb_sq
      exact hconj q₃ ((QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _).mpr hnorm₃.isUnit)
        (pure_anticommute_of_ortho rfl hre (by
          dsimp [q₃]
          ring))

/-- Transitivity of `ℍ[F,a,b]ˣ`-conjugation on `pureQuatSquareSet F a b d` when `¬ IsSquare d`. -/
theorem exists_unit_conj_of_mem_pureQuatSquareSet {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) (hd : ¬ IsSquare (d : F))
    {u v : ℍ[F,(a : F),(b : F)]}
    (hu : u ∈ pureQuatSquareSet F (a : F) (b : F) (d : F))
    (hv : v ∈ pureQuatSquareSet F (a : F) (b : F) (d : F)) :
    ∃ w : ℍ[F,(a : F),(b : F)]ˣ,
      (w : ℍ[F,(a : F),(b : F)]) * u * ((w⁻¹ : ℍ[F,(a : F),(b : F)]ˣ) : _) = v := by
  have hpar : QuaternionAlgebra.normForm (a : F) 0 (b : F) (u + v) +
      QuaternionAlgebra.normForm (a : F) 0 (b : F) (u - v) = -4 * (d : F) := by
    obtain ⟨hure, huc⟩ := mem_pureQuatSquareSet_iff_coords.mp hu
    obtain ⟨hvre, hvc⟩ := mem_pureQuatSquareSet_iff_coords.mp hv
    simp only [QuaternionAlgebra.normForm_apply_coordinates, QuaternionAlgebra.re_add,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
      QuaternionAlgebra.imK_sub, hure, hvre]
    linear_combination -2 * huc - 2 * hvc
  have h4d_ne : (-4 : F) * (d : F) ≠ 0 := by
    have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
    rw [show (-4 : F) * (d : F) = -(2 * (2 * (d : F))) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2 (mul_ne_zero h2 d.ne_zero))
  by_cases hsum_zero : QuaternionAlgebra.normForm (a : F) 0 (b : F) (u + v) ≠ 0
  · obtain ⟨w, hw⟩ := (QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _).mpr hsum_zero.isUnit
    have hcomm : (u + v) * u = v * (u + v) := by rw [add_mul, mul_add, hu.2, hv.2, add_comm]
    exact ⟨w, by rw [hw, hcomm, ← hw, mul_assoc, w.mul_inv, mul_one]⟩
  · push Not at hsum_zero
    have hdiff_ne : QuaternionAlgebra.normForm (a : F) 0 (b : F) (u - v) ≠ 0 := fun h0 ↦
      h4d_ne (by
        rw [hsum_zero, h0, add_zero] at hpar
        exact hpar.symm)
    obtain ⟨w₁, hw₁⟩ := (QuaternionAlgebra.isUnit_iff_normForm_isUnit _ _ _ _).mpr hdiff_ne.isUnit
    obtain ⟨jv, hjv⟩ := exists_unit_anticommute_of_mem_pureQuatSquareSet a b d hd hv
    have hsub_rel : (u - v) * u = (-v) * (u - v) := by
      rw [sub_mul, mul_sub, hu.2, neg_mul, neg_mul, sub_neg_eq_add, hv.2, sub_eq_add_neg, add_comm]
    have hw₁_conj : (w₁ : ℍ[F,(a : F),(b : F)]) * u * ((w₁⁻¹ : _) : _) = -v := by
      rw [hw₁, hsub_rel, ← hw₁, mul_assoc, w₁.mul_inv, mul_one]
    refine ⟨jv * w₁, ?_⟩
    calc ((jv * w₁ : ℍ[F,(a : F),(b : F)]ˣ) : ℍ[F,(a : F),(b : F)]) * u *
          (((jv * w₁)⁻¹ : ℍ[F,(a : F),(b : F)]ˣ) : _)
        = (jv : _) * ((w₁ : _) * u * ((w₁⁻¹ : _) : _)) * ((jv⁻¹ : _) : _) := by simp [mul_assoc]
      _ = (jv : _) * (-v) * ((jv⁻¹ : _) : _) := by rw [hw₁_conj]
      _ = v := by rw [mul_neg, neg_mul, hjv, neg_neg]

private def unitConjAlgHom {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {d : R}
    (w : Bˣ) (ι : QuadraticAlgebra R d 0 →ₐ[R] B) : QuadraticAlgebra R d 0 →ₐ[R] B :=
  { unitConjRingHom w ι.toRingHom with
    commutes' r := by
      change (w : B) * ι (algebraMap R (QuadraticAlgebra R d 0) r) * ((w⁻¹ : Bˣ) : B) =
        algebraMap R B r
      rw [ι.commutes, ← Algebra.commutes r (w : B), mul_assoc, w.mul_inv, mul_one] }

/-- **Noncentral Skolem-Noether Conjugacy**: any two `F`-algebra embeddings
`ι₁, ι₂ : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]` (`¬ IsSquare d`) are `ℍ[F,a,b]ˣ`-conjugate. -/
theorem exists_unit_conj_algHom {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) (hd : ¬ IsSquare (d : F))
    (ι₁ ι₂ : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) :
    ∃ w : ℍ[F,(a : F),(b : F)]ˣ, ∀ z : QuadraticAlgebra F (d : F) 0,
      (w : ℍ[F,(a : F),(b : F)]) * ι₁ z * ((w⁻¹ : ℍ[F,(a : F),(b : F)]ˣ) : _) = ι₂ z := by
  obtain ⟨w, hw⟩ := exists_unit_conj_of_mem_pureQuatSquareSet a b d hd
    (omega_mem_pureQuatSquareSet_of_algHom hd ι₁) (omega_mem_pureQuatSquareSet_of_algHom hd ι₂)
  have heq : unitConjAlgHom w ι₁ = ι₂ := QuadraticAlgebra.algHom_ext hw
  exact ⟨w, fun z ↦ congrArg (fun φ : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)] ↦
    φ z) heq⟩

/-- **Galois Normalizer**: every `ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,a,b]` (`¬ IsSquare d`)
admits `j_E : ℍ[F,a,b]ˣ` realizing `star` by conjugation and not commuting with `ι ω`. -/
theorem exists_galoisNormalizer {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) (hd : ¬ IsSquare (d : F))
    (ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) :
    ∃ j_E : ℍ[F,(a : F),(b : F)]ˣ,
      (∀ z : QuadraticAlgebra F (d : F) 0,
        (j_E : ℍ[F,(a : F),(b : F)]) * ι z * ((j_E⁻¹ : _) : _) = ι (star z)) ∧
      (j_E : ℍ[F,(a : F),(b : F)]) * ι QuadraticAlgebra.omega ≠
        ι QuadraticAlgebra.omega * (j_E : ℍ[F,(a : F),(b : F)]) := by
  have hu := omega_mem_pureQuatSquareSet_of_algHom hd ι
  obtain ⟨j_E, hj⟩ := exists_unit_anticommute_of_mem_pureQuatSquareSet a b d hd hu
  refine ⟨j_E, ?_, ?_⟩
  · have heq : unitConjAlgHom j_E ι = ι.comp QuadraticAlgebra.starAlgEquiv.toAlgHom := by
      apply QuadraticAlgebra.algHom_ext
      have hstar_omega : (star (QuadraticAlgebra.omega : QuadraticAlgebra F (d : F) 0)) =
          -QuadraticAlgebra.omega :=
        QuadraticAlgebra.ext (by simp [QuadraticAlgebra.omega]) (by simp [QuadraticAlgebra.omega])
      change (j_E : ℍ[F,(a : F),(b : F)]) * ι QuadraticAlgebra.omega * ((j_E⁻¹ : _) : _) =
        ι (star QuadraticAlgebra.omega)
      rw [hstar_omega, map_neg, hj]
    exact fun z ↦ congrArg (fun φ : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)] ↦
      φ z) heq
  · intro hcomm
    have hneg : ι QuadraticAlgebra.omega = -ι QuadraticAlgebra.omega := by
      rw [← hj, hcomm, mul_assoc, j_E.mul_inv, mul_one]
    have h2u : (2 : F) • ι QuadraticAlgebra.omega = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    have hu_zero : ι QuadraticAlgebra.omega = 0 :=
      (smul_eq_zero.mp h2u).resolve_left (isUnit_of_invertible (2 : F)).ne_zero
    have hre_zero := congrArg QuaternionAlgebra.re (hu.2.symm.trans (by rw [hu_zero, mul_zero]))
    simp only [QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.re_zero] at hre_zero
    exact d.ne_zero hre_zero

end SkolemNoetherAndNormalizer

/-! ### 5. Unconditional witnesses and hypothesis-sharpness counterexamples -/

section WitnessesAndSharpness

/-- Hamilton's real quaternion algebra `ℍ[ℝ,-1,-1]` is nonsplit (`hasseSign = -1`). -/
theorem hasseSign_real_hamilton : hasseSign (-1 : ℝˣ) (-1 : ℝˣ) = -1 := by
  rw [hasseSign_def, TauCeti.hilbertSymbol_eq_neg_one_iff]
  rintro ⟨x, y, h⟩
  have h' : (-1 : ℝ) = x ^ 2 + y ^ 2 := by simpa using h
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- The rational Hamilton quaternion algebra `ℍ[ℚ,-1,-1]` has `hasseSign = -1`. -/
theorem hasseSign_rat_hamilton : hasseSign (-1 : ℚˣ) (-1 : ℚˣ) = -1 := by
  rw [hasseSign_def, TauCeti.hilbertSymbol_eq_neg_one_iff]
  rintro ⟨x, y, h⟩
  have h' : (-1 : ℚ) = x ^ 2 + y ^ 2 := by simpa using h
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- The Lipschitz integer order `ℤ[i, j, k] ⊆ ℍ[ℚ,-1,-1]`. -/
def lipschitzSubring : Subring ℍ[ℚ,-1,-1] where
  carrier := {q : ℍ[ℚ,-1,-1] | ∃ a b c d : ℤ, q.re = a ∧ q.imI = b ∧ q.imJ = c ∧ q.imK = d}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁⟩ ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂⟩
    refine ⟨a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂, a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂,
      a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂, a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂,
      ?_, ?_, ?_, ?_⟩
    · rw [QuaternionAlgebra.re_mul, ha₁, hb₁, hc₁, hd₁, ha₂, hb₂, hc₂, hd₂]
      push_cast
      ring
    · rw [QuaternionAlgebra.imI_mul, ha₁, hb₁, hc₁, hd₁, ha₂, hb₂, hc₂, hd₂]
      push_cast
      ring
    · rw [QuaternionAlgebra.imJ_mul, ha₁, hb₁, hc₁, hd₁, ha₂, hb₂, hc₂, hd₂]
      push_cast
      ring
    · rw [QuaternionAlgebra.imK_mul, ha₁, hb₁, hc₁, hd₁, ha₂, hb₂, hc₂, hd₂]
      push_cast
      ring
  one_mem' := ⟨1, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁⟩ ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, by simp [ha₁, ha₂], by simp [hb₁, hb₂],
      by simp [hc₁, hc₂], by simp [hd₁, hd₂]⟩
  zero_mem' := ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, ha, hb, hc, hd⟩
    exact ⟨-a, -b, -c, -d, by simp [ha], by simp [hb], by simp [hc], by simp [hd]⟩

/-- Witness 1: Explicit `ℚ`-algebra embedding of `ℚ(i)` into `ℍ[ℚ,-1,-1]`. -/
def gaussLipschitzEmbed :
    QuadraticAlgebra ℚ (algebraMap ℤ ℚ (-1 : ℤ)) 0 →ₐ[ℚ] ℍ[ℚ,-1,-1] :=
  pureTorusEmbed (⟨0, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]) rfl
    (by exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp))

/-- `gaussLipschitzEmbed` sends `ω = i` to `⟨0, 1, 0, 0⟩`. -/
theorem gaussLipschitzEmbed_omega :
    gaussLipschitzEmbed QuadraticAlgebra.omega = (⟨0, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]) :=
  pureTorusEmbed_omega _ _ _

/-- `gaussLipschitzEmbed` optimally embeds `ℤ[i]` into `lipschitzSubring`. -/
theorem isOptimalEmbedding_gaussLipschitzEmbed :
    IsOptimalEmbedding (quadOrderSubring ℤ ℚ (-1)) lipschitzSubring
      gaussLipschitzEmbed.toRingHom := by
  have hval : ∀ z : QuadraticAlgebra ℚ (algebraMap ℤ ℚ (-1 : ℤ)) 0,
      gaussLipschitzEmbed.toRingHom z = (⟨z.re, z.im, 0, 0⟩ : ℍ[ℚ,-1,-1]) := fun z ↦ by
    change gaussLipschitzEmbed z = ⟨z.re, z.im, 0, 0⟩
    rw [gaussLipschitzEmbed, pureTorusEmbed_apply]
    exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  refine ⟨?_, ?_⟩
  · rintro z ⟨x, y, hx, hy⟩
    rw [hval z]
    exact ⟨x, y, 0, 0, by simpa using hx, by simpa using hy, by simp, by simp⟩
  · rintro z ⟨a, b, _, _, ha, hb, _, _⟩
    rw [hval z] at ha hb
    exact ⟨a, b, by simpa using ha, by simpa using hb⟩

/-- Explicit quaternion unit `j = ⟨0, 0, 1, 0⟩ ∈ ℍ[ℚ,-1,-1]ˣ` normalizing `ℚ(i)`. -/
def jHamiltonRatUnit : ℍ[ℚ,-1,-1]ˣ where
  val := ⟨0, 0, 1, 0⟩
  inv := ⟨0, 0, -1, 0⟩
  val_inv := by exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  inv_val := by exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)

/-- Explicit Lipschitz Galois normalizer identity for `jHamiltonRatUnit`. -/
theorem conj_jHamiltonRatUnit_gaussLipschitzEmbed :
    (jHamiltonRatUnit : ℍ[ℚ,-1,-1]) ∈ lipschitzSubring ∧
      ∀ z : QuadraticAlgebra ℚ (algebraMap ℤ ℚ (-1 : ℤ)) 0,
        (jHamiltonRatUnit : ℍ[ℚ,-1,-1]) * gaussLipschitzEmbed z *
          ((jHamiltonRatUnit⁻¹ : ℍ[ℚ,-1,-1]ˣ) : ℍ[ℚ,-1,-1]) =
          gaussLipschitzEmbed (star z) := by
  refine ⟨⟨0, 0, 1, 0, by simp [jHamiltonRatUnit], by simp [jHamiltonRatUnit],
    by simp [jHamiltonRatUnit], by simp [jHamiltonRatUnit]⟩, fun z ↦ ?_⟩
  rw [gaussLipschitzEmbed, pureTorusEmbed_star, pureTorusEmbed_apply]
  exact QuaternionAlgebra.ext (by simp [jHamiltonRatUnit]) (by simp [jHamiltonRatUnit])
    (by simp [jHamiltonRatUnit]) (by simp [jHamiltonRatUnit])

/-- Witness 2: Explicit Heegner embedding of `ℚ(i)` at split level `N = 5` (`2² - (-1) = 5 * 1`). -/
def gaussHeegnerFiveEmbed :
    QuadraticAlgebra ℚ (algebraMap ℤ ℚ (-1 : ℤ)) 0 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  heegnerOptimalEmbed (algebraMap_heegner_rel (K := ℚ)
    (show (2 : ℤ) ^ 2 - (-1) = 5 * 1 by norm_num))

/-- `gaussHeegnerFiveEmbed` maps `ω = i` to `[[2, -1], [5, -2]]`. -/
theorem gaussHeegnerFiveEmbed_omega :
    gaussHeegnerFiveEmbed QuadraticAlgebra.omega = Matrix.of ![![2, -1], ![5, -2]] := by
  rw [gaussHeegnerFiveEmbed, heegnerOptimalEmbed_omega]
  exact matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)

/-- `gaussHeegnerFiveEmbed` optimally embeds `ℤ[i]` into `R₀(5) ⊆ M₂(ℤ)`. -/
theorem isOptimalEmbedding_gaussHeegnerFiveEmbed :
    IsOptimalEmbedding (quadOrderSubring ℤ ℚ (-1)) (eichlerOrderSubring ℤ ℚ 5)
      gaussHeegnerFiveEmbed.toRingHom :=
  isOptimalEmbedding_heegnerOptimalEmbed_int (by norm_num) (by norm_num)

/-- The non-maximal order `ℤ[2i] = {a + 2 b i | a, b ∈ ℤ}` of conductor `2` inside `ℚ(i)`. -/
def conductorTwoGaussSubring : Subring (QuadraticAlgebra ℚ (algebraMap ℤ ℚ (-1 : ℤ)) 0) where
  carrier := {z | ∃ a b : ℤ, z.re = a ∧ z.im = 2 * b}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, ha₁, hb₁⟩ ⟨a₂, b₂, ha₂, hb₂⟩
    refine ⟨a₁ * a₂ - 4 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_, ?_⟩
    · rw [QuadraticAlgebra.re_mul, ha₁, hb₁, ha₂, hb₂]
      push_cast
      ring
    · rw [QuadraticAlgebra.im_mul, ha₁, hb₁, ha₂, hb₂]
      push_cast
      ring
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, ha₁, hb₁⟩ ⟨a₂, b₂, ha₂, hb₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, by rw [QuadraticAlgebra.re_add, ha₁, ha₂, Int.cast_add], ?_⟩
    rw [QuadraticAlgebra.im_add, hb₁, hb₂, Int.cast_add]
    ring
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb⟩
    refine ⟨-a, -b, by rw [QuadraticAlgebra.re_neg, ha, Int.cast_neg], ?_⟩
    rw [QuadraticAlgebra.im_neg, hb, Int.cast_neg]
    ring

/-- Sharpness 1: `companionTorusHom (-1)` maps `ℤ[2i]` into `M₂(ℤ)`, yet FAILS `IsOptimalEmbedding`
for `ℤ[2i]` because `ω = i ∉ ℤ[2i]` maps into `M₂(ℤ)`. -/
theorem not_isOptimalEmbedding_conductorTwoGaussSubring :
    (∀ z ∈ conductorTwoGaussSubring,
      companionTorusHom (algebraMap ℤ ℚ (-1 : ℤ)) z ∈ eichlerOrderSubring ℤ ℚ 1) ∧
    ¬ IsOptimalEmbedding conductorTwoGaussSubring (eichlerOrderSubring ℤ ℚ 1)
      (companionTorusHom (algebraMap ℤ ℚ (-1 : ℤ))).toRingHom := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨a, b, ha, hb⟩
    refine ⟨Matrix.of ![![a, -(2 * b)], ![2 * b, a]], one_dvd _, ?_⟩
    rw [companionTorusHom_apply]
    refine matrix_fin_two_ext (by simp [ha]) ?_ (by simp [hb]) (by simp [ha])
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hb, eq_intCast, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
    ring
  · intro hopt
    have homega_in : (companionTorusHom (algebraMap ℤ ℚ (-1 : ℤ))).toRingHom
        QuadraticAlgebra.omega ∈ eichlerOrderSubring ℤ ℚ 1 := by
      refine ⟨Matrix.of ![![0, -1], ![1, 0]], one_dvd _, ?_⟩
      change (RingHom.mapMatrix (algebraMap ℤ ℚ)) (Matrix.of ![![0, -1], ![1, 0]]) =
        companionTorusHom (algebraMap ℤ ℚ (-1 : ℤ)) QuadraticAlgebra.omega
      rw [companionTorusHom_omega]
      exact matrix_fin_two_ext (by simp) (by simp) (by simp) (by simp)
    obtain ⟨_, b, _, hb⟩ := hopt.2 QuadraticAlgebra.omega homega_in
    have hb_rat : (1 : ℚ) = ((2 * b : ℤ) : ℚ) := by simpa [QuadraticAlgebra.omega] using hb
    have hb_int : (1 : ℤ) = 2 * b := Int.cast_injective hb_rat
    omega

/-- Sharpness 2a: No pure quaternion in `ℍ[ℝ,-1,-1]` squares to a positive real scalar `c > 0`. -/
theorem pureQuatSquareSet_real_hamilton_eq_empty_of_pos {c : ℝ} (hc : 0 < c) :
    pureQuatSquareSet ℝ (-1) (-1) c = ∅ := by
  ext u
  simp only [mem_pureQuatSquareSet_iff_coords, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hsq
  nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]

/-- Sharpness 2b: `QuadraticAlgebra ℝ 2 0` admits NO injective `ℝ`-algebra homomorphism into
Hamilton's division algebra `ℍ[ℝ,-1,-1]`. -/
theorem not_exists_injective_algHom_real_two_hamilton :
    ¬ ∃ ι : QuadraticAlgebra ℝ 2 0 →ₐ[ℝ] ℍ[ℝ,-1,-1], Function.Injective ι := by
  rintro ⟨ι, hinj⟩
  let zplus : QuadraticAlgebra ℝ 2 0 := ⟨Real.sqrt 2, 1⟩
  let zminus : QuadraticAlgebra ℝ 2 0 := ⟨Real.sqrt 2, -1⟩
  have hprod : zplus * zminus = 0 := by
    refine QuadraticAlgebra.ext ?_ (by
      simp only [zplus, zminus, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero]
      ring)
    simp only [zplus, zminus, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hmap_prod : ι zplus * ι zminus = 0 := by rw [← map_mul, hprod, map_zero]
  have hzplus_ne : ι zplus ≠ 0 := fun h0 ↦ by
    have him : (1 : ℝ) = 0 := congrArg QuadraticAlgebra.im (hinj (h0.trans (map_zero ι).symm))
    norm_num at him
  have hzminus_ne : ι zminus ≠ 0 := fun h0 ↦ by
    have him : (-1 : ℝ) = 0 := congrArg QuadraticAlgebra.im (hinj (h0.trans (map_zero ι).symm))
    norm_num at him
  have hdiv := (hasseSign_eq_neg_one_iff_division (-1 : ℝˣ) (-1 : ℝˣ)).mp hasseSign_real_hamilton
  obtain ⟨u, hu⟩ := hdiv (ι zplus) hzplus_ne
  apply hzminus_ne
  calc ι zminus = ((u⁻¹ : ℍ[ℝ,-1,-1]ˣ) : _) * ((u : _) * ι zminus) := by simp
    _ = ((u⁻¹ : ℍ[ℝ,-1,-1]ˣ) : _) * 0 := by rw [hu, hmap_prod]
    _ = 0 := mul_zero _

/-- Sharpness 2c (necessity of `¬ IsSquare d` in `pureTorusEmbedEquiv`): since `2 = (√2)²` in `ℝ`,
there exists a non-injective `ℝ`-algebra homomorphism `QuadraticAlgebra ℝ 2 0 →ₐ[ℝ] ℍ[ℝ,-1,-1]`
sending `ω ↦ √2` with nonzero real part. -/
theorem exists_noninjective_algHom_real_two_hamilton :
    ∃ ι : QuadraticAlgebra ℝ 2 0 →ₐ[ℝ] ℍ[ℝ,-1,-1],
      (ι QuadraticAlgebra.omega).re ≠ 0 ∧ ¬ Function.Injective ι := by
  have hsq_real : (algebraMap ℝ ℍ[ℝ,-1,-1] (Real.sqrt 2)) *
      (algebraMap ℝ ℍ[ℝ,-1,-1] (Real.sqrt 2)) = (2 : ℝ) • 1 + (0 : ℝ) •
      (algebraMap ℝ ℍ[ℝ,-1,-1] (Real.sqrt 2)) := by
    rw [← map_mul, Real.mul_self_sqrt (by norm_num), zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one]
  let ι : QuadraticAlgebra ℝ 2 0 →ₐ[ℝ] ℍ[ℝ,-1,-1] :=
    QuadraticAlgebra.lift ⟨algebraMap ℝ ℍ[ℝ,-1,-1] (Real.sqrt 2), hsq_real⟩
  refine ⟨ι, ?_, fun hinj ↦ not_exists_injective_algHom_real_two_hamilton ⟨ι, hinj⟩⟩
  have hre : (ι QuadraticAlgebra.omega).re = Real.sqrt 2 := by simp [ι, QuadraticAlgebra.omega]
  rw [hre]
  positivity

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨r, hr⟩
  have hnum_den : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    have hq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      have hd_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [(Rat.num_div_den r).symm] at hr
      field_simp [hd_ne] at hr
      linear_combination -hr
    exact_mod_cast hq
  obtain ⟨k, hk⟩ := (Int.even_pow.mp (show Even (r.num ^ 2) from ⟨(r.den : ℤ) ^ 2, by linarith⟩)).1
  have hden_sq : (r.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnum_den
    linarith [show (k + k) ^ 2 = 4 * k ^ 2 by ring]
  obtain ⟨m, hm⟩ := (Int.even_pow.mp (show Even ((r.den : ℤ) ^ 2) from ⟨k ^ 2, by linarith⟩)).1
  have h2_num : 2 ∣ r.num.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (show (2 : ℤ) ∣ r.num from ⟨k, by omega⟩)
  have h2_den : 2 ∣ r.den := by
    have h2_int : (2 : ℤ) ∣ (r.den : ℤ) := ⟨m, by omega⟩
    exact_mod_cast h2_int
  have h2_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2_num h2_den
  rw [r.reduced] at h2_gcd
  omega

/-- Sharpness 2d (Global-to-archimedean Hasse obstruction): `ℚ(√2) = QuadraticAlgebra ℚ 2 0` admits
NO `ℚ`-algebra homomorphism into the definite quaternion algebra `ℍ[ℚ,-1,-1]`. -/
theorem isEmpty_algHom_rat_two_hamilton :
    IsEmpty (QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℍ[ℚ,-1,-1]) := by
  refine ⟨fun ι ↦ ?_⟩
  obtain ⟨_, hc⟩ := mem_pureQuatSquareSet_iff_coords.mp
    (omega_mem_pureQuatSquareSet_of_algHom not_isSquare_two_rat ι)
  nlinarith [sq_nonneg (ι QuadraticAlgebra.omega).imI,
    sq_nonneg (ι QuadraticAlgebra.omega).imJ, sq_nonneg (ι QuadraticAlgebra.omega).imK]

end WitnessesAndSharpness

end Automorphic.OptimalTorus
