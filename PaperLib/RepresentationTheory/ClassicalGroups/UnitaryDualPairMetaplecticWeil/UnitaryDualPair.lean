/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Star.Sesquilinear
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DoubledSpace
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DiagonalLagrangian
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.EpsilonWitt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Unitary Reductive Dual Pairs in Symplectic Groups

Algebraic theory of unitary reductive dual pairs
$(U(V, h_V), U(W, h_W)) \subset \mathrm{Sp}(\mathrm{Res}_{E/F}(V \otimes_E W))$ over a quadratic
star-extension $E / F$ of fields with $\mathrm{char}(F) \neq 2$.

## Main definitions

* `PaperLib.UnitaryDualPairWeil.QuadraticStarExtension`: quadratic star-extension `E / F` with
  standard instances `quadraticStarExtensionQuadraticAlgebra` and `quadraticStarExtensionComplex`.
* `PaperLib.UnitaryDualPairWeil.tensorSesqForm`, `PaperLib.UnitaryDualPairWeil.traceSympForm`:
  tensor sesquilinear form and trace symplectic `F`-bilinear form on `V ⊗[E] W`.
* `PaperLib.UnitaryDualPairWeil.sympIsometrySubgroup`, `leftDualEmbed`, `rightDualEmbed`,
  `dualPairEmbed`: symplectic isometry group and unitary dual pair embeddings.
* `PaperLib.UnitaryDualPairWeil.IsSympLagrangian`, `SympPolarization`, `tensorRightSubmodule`,
  `tensorRightSubmoduleF`, `tensorSympPolarization`, `doubledTensorSympPolarization`: symplectic
  polarizations and doubled-space specialization.

## Main results

* `QuadraticStarExtension.eq_zero_of_forall_tr_mul_eq_zero`, `normOneGen_mul_star`,
  `map_smul_of_commute_normOneGen`, `exists_add_norm_mul_ne_zero`: trace nondegeneracy, norm-one
  generator, `E`-linearity criterion, and two-distinct-norms lemmas.
* `isSkewHermitian_tensorSesqForm`, `nondegenerate_tensorSesqForm`, `isAlt_traceSympForm`,
  `nondegenerate_traceSympForm`: alternating nondegenerate symplectic structure on `V ⊗[E] W`.
* `commute_leftDualEmbed_rightDualEmbed`, `leftDualEmbed_injective`, `rightDualEmbed_injective`:
  commuting faithful dual pair embeddings.
* `exists_isOrthoᵢ_finBasis_of_isSymm`, `span_unitaryIsometrySubgroup_eq_top`,
  `centralizer_leftDualEmbed_eq_rightDualEmbed`, `centralizer_rightDualEmbed_eq_leftDualEmbed`:
  orthogonal bases, unitary endomorphism span, and mutual centralizer theorems.
* `isSympLagrangian_tensorRightSubmoduleF`, `map_leftDualEmbed_tensorRightSubmoduleF`,
  `map_rightDualEmbed_diagUnitaryEmbed_doubledDiagLagr`: polarization compatibility and
  stabilization.

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren Math. Wiss. 270, Springer, 1985.
-/

public section

namespace PaperLib

open PaperLib
open scoped TensorProduct

namespace UnitaryDualPairWeil

/-! ### 1. Quadratic Star-Extensions, Trace Nondegeneracy, and Norm-One Generator -/

section QuadraticStarExt

/-- A **quadratic star-extension** `E / F` with an `F`-linear trace `tr : E →ₗ[F] F` satisfying
`algebraMap F E (tr z) = z + star z`, a skew-adjoint generator `δ` (`star δ = -δ`,
`δ * δ = algebraMap F E d`, `d ≠ 0`), `F`-invariance of `star`, and `E = F + F · δ`. -/
@[ext]
structure QuadraticStarExtension (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    [StarRing E] where
  /-- The `F`-linear trace map `E →ₗ[F] F`. -/
  tr : E →ₗ[F] F
  /-- Compatibility of `tr` with `z ↦ z + star z`. -/
  algebraMap_tr : ∀ z : E, algebraMap F E (tr z) = z + star z
  /-- Elements of `F` are fixed by `star`. -/
  star_algebraMap : ∀ a : F, star (algebraMap F E a) = algebraMap F E a
  /-- Skew-adjoint quadratic generator `δ ∈ E`. -/
  delta : E
  /-- Base-ring square `d = δ² ∈ F`. -/
  d : F
  /-- `star δ = -δ`. -/
  star_delta : star delta = -delta
  /-- `δ² = algebraMap F E d`. -/
  delta_mul_delta : delta * delta = algebraMap F E d
  /-- `d ≠ 0`. -/
  d_ne_zero : d ≠ 0
  /-- Every `z : E` decomposes as `algebraMap F E a + algebraMap F E b * δ`. -/
  exists_decomp : ∀ z : E, ∃ a b : F, z = algebraMap F E a + algebraMap F E b * delta

namespace QuadraticStarExtension

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma two_ne_zero_of_base (h2 : (2 : F) ≠ 0) : (2 : E) ≠ 0 := fun h20 ↦
  h2 ((algebraMap F E).injective (by rw [map_ofNat, map_zero, h20]))

variable [StarRing E]

/-- The skew-adjoint generator `δ` is nonzero. -/
theorem delta_ne_zero (Q : QuadraticStarExtension F E) : Q.delta ≠ 0 := fun h0 ↦
  Q.d_ne_zero ((algebraMap F E).injective (by rw [← Q.delta_mul_delta, h0, mul_zero, map_zero]))

private lemma star_delta_ne_delta (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) :
    star Q.delta ≠ Q.delta := fun hfix ↦
  Q.delta_ne_zero <| (mul_eq_zero.mp (show (2 : E) * Q.delta = 0 by
    rw [two_mul]; calc Q.delta + Q.delta = Q.delta + star Q.delta := by rw [hfix]
      _ = 0 := by rw [Q.star_delta, add_neg_cancel])).resolve_left (two_ne_zero_of_base h2)

/-- When `2 ≠ 0` in `F`, the star involution on `E` is nontrivial. -/
theorem starRingEnd_ne_id (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) :
    starRingEnd E ≠ RingHom.id E := fun heq ↦
  star_delta_ne_delta Q h2 (DFunLike.congr_fun heq Q.delta)

variable (Q : QuadraticStarExtension F E)

/-- Trace is invariant under `star`: `tr (star z) = tr z`. -/
@[simp]
theorem tr_star (z : E) : Q.tr (star z) = Q.tr z :=
  (algebraMap F E).injective (by rw [Q.algebraMap_tr, Q.algebraMap_tr, star_star, add_comm])

/-- Trace of `algebraMap F E a` equals `2 * a`. -/
@[simp]
theorem tr_algebraMap (a : F) : Q.tr (algebraMap F E a) = 2 * a :=
  (algebraMap F E).injective
    (by rw [Q.algebraMap_tr, Q.star_algebraMap, map_mul, map_ofNat, two_mul])

/-- The skew-adjoint generator `δ` has trace zero. -/
@[simp]
theorem tr_delta : Q.tr Q.delta = 0 :=
  (algebraMap F E).injective (by rw [Q.algebraMap_tr, Q.star_delta, add_neg_cancel, map_zero])

/-- Explicit trace formula on `a + b · δ`. -/
theorem tr_decomp (a b : F) : Q.tr (algebraMap F E a + algebraMap F E b * Q.delta) = 2 * a := by
  rw [map_add, ← Algebra.smul_def, map_smul, Q.tr_algebraMap, Q.tr_delta, smul_zero, add_zero]

/-- `tr z = 0` if and only if `star z = -z`. -/
theorem tr_eq_zero_iff {z : E} : Q.tr z = 0 ↔ star z = -z :=
  ⟨fun hz ↦ eq_neg_of_add_eq_zero_right (by rw [← Q.algebraMap_tr, hz, map_zero]),
    fun hz ↦ (algebraMap F E).injective (by rw [Q.algebraMap_tr, hz, add_neg_cancel, map_zero])⟩

/-- Every skew-adjoint element (`star z = -z`) has trace zero. -/
theorem tr_eq_zero_of_star_eq_neg {z : E} (hz : star z = -z) : Q.tr z = 0 :=
  Q.tr_eq_zero_iff.mpr hz

/-- When `2 ≠ 0` in `F`, `d = δ²` is not a square in `F`. -/
theorem not_isSquare_d (h2 : (2 : F) ≠ 0) (t : F) : t * t ≠ Q.d := fun ht ↦
  star_delta_ne_delta Q h2 <| by
    have hfac : (Q.delta - algebraMap F E t) * (Q.delta + algebraMap F E t) = 0 := by
      calc (Q.delta - algebraMap F E t) * (Q.delta + algebraMap F E t)
          = Q.delta * Q.delta - algebraMap F E (t * t) := by rw [map_mul]; ring
        _ = 0 := by rw [Q.delta_mul_delta, ht, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · rw [sub_eq_zero.mp h1, Q.star_algebraMap]
    · rw [eq_neg_of_add_eq_zero_left h2', star_neg, Q.star_algebraMap]

/-- **Nondegeneracy of the trace pairing**: when `2 ≠ 0` in `F`, `(∀ a, tr (a * z) = 0) → z = 0`. -/
theorem eq_zero_of_forall_tr_mul_eq_zero (h2 : (2 : F) ≠ 0) {z : E}
    (hz : ∀ a : E, Q.tr (a * z) = 0) : z = 0 := by
  obtain ⟨a, b, rfl⟩ := Q.exists_decomp z
  have ha : a = 0 := (mul_eq_zero.mp (by rw [← Q.tr_decomp a b]; simpa using hz 1)).resolve_left h2
  subst ha; simp only [map_zero, zero_add] at hz ⊢
  have hd : Q.tr (Q.delta * (algebraMap F E b * Q.delta)) = 0 := hz Q.delta
  rw [mul_comm Q.delta, mul_assoc, Q.delta_mul_delta, ← map_mul, Q.tr_algebraMap] at hd
  simp [(mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h2)).resolve_right Q.d_ne_zero]

/-- **Nondegeneracy of the Hermitian trace pairing**: `(∀ x, tr (star x * z) = 0) → z = 0`. -/
theorem eq_zero_of_forall_tr_star_mul_eq_zero (h2 : (2 : F) ≠ 0) {z : E}
    (hz : ∀ x : E, Q.tr (star x * z) = 0) : z = 0 :=
  Q.eq_zero_of_forall_tr_mul_eq_zero h2 fun a ↦ by simpa using hz (star a)

/-- `1 - δ ≠ 0` whenever `2 ≠ 0` in `F`. -/
theorem one_sub_delta_ne_zero (h2 : (2 : F) ≠ 0) : 1 - Q.delta ≠ 0 := fun h0 ↦
  Q.not_isSquare_d h2 1 <| (algebraMap F E).injective <| by
    rw [← Q.delta_mul_delta, (sub_eq_zero.mp h0).symm, mul_one, mul_one, map_one]

/-- `1 + δ ≠ 0` whenever `2 ≠ 0` in `F`. -/
theorem one_add_delta_ne_zero (h2 : (2 : F) ≠ 0) : 1 + Q.delta ≠ 0 := fun h0 ↦
  Q.not_isSquare_d h2 (-1) <| (algebraMap F E).injective <| by
    rw [← Q.delta_mul_delta, eq_neg_of_add_eq_zero_right h0, neg_mul_neg, mul_one, neg_mul_neg,
      mul_one, map_one]

/-- The universal **norm-one generator** `u₁ = (1 + δ) / (1 - δ) ∈ E`. -/
noncomputable def normOneGen : E := (1 + Q.delta) / (1 - Q.delta)

/-- `u₁ = (1 + δ) / (1 - δ)` has star-norm `1`: `u₁ * star u₁ = 1`. -/
theorem normOneGen_mul_star (h2 : (2 : F) ≠ 0) : Q.normOneGen * star Q.normOneGen = 1 := by
  have hm := Q.one_sub_delta_ne_zero h2; have hp := Q.one_add_delta_ne_zero h2
  have hstar : star Q.normOneGen = (1 - Q.delta) / (1 + Q.delta) := by
    simp only [normOneGen, star_div₀, star_add, star_sub, star_one, Q.star_delta,
      sub_neg_eq_add, ← sub_eq_add_neg]
  rw [hstar, normOneGen]; field_simp [hm, hp]

/-- `u₁` belongs to `unitary E`. -/
theorem normOneGen_mem_unitary (h2 : (2 : F) ≠ 0) : Q.normOneGen ∈ unitary E := by
  rw [StarAlgebra.mem_unitary_iff_starNorm_eq_one, StarAlgebra.starNorm_apply]
  exact Q.normOneGen_mul_star h2

/-- `u₁ ≠ 1` whenever `2 ≠ 0` in `F`. -/
theorem normOneGen_ne_one (h2 : (2 : F) ≠ 0) : Q.normOneGen ≠ 1 := fun h1 ↦ by
  have heq : 1 + Q.delta = 1 - Q.delta := (div_eq_one_iff_eq (Q.one_sub_delta_ne_zero h2)).mp h1
  exact Q.delta_ne_zero ((mul_eq_zero.mp (by linear_combination heq :
    (2 : E) * Q.delta = 0)).resolve_left (two_ne_zero_of_base (E := E) h2))

/-- Explicit expression `δ = ((1 - d) / 2) • u₁ - ((1 + d) / 2)`. -/
theorem delta_eq_linear_normOneGen (h2 : (2 : F) ≠ 0) :
    Q.delta = algebraMap F E ((1 - Q.d) / 2) * Q.normOneGen - algebraMap F E ((1 + Q.d) / 2) := by
  have hm := Q.one_sub_delta_ne_zero h2; have h2E := two_ne_zero_of_base (E := E) h2
  have hd_sq : Q.delta ^ 2 = algebraMap F E Q.d := by rw [sq, Q.delta_mul_delta]
  rw [normOneGen, map_div₀, map_div₀, map_sub, map_add, map_one, map_ofNat]
  field_simp [hm, h2E]; linear_combination -2 * hd_sq

/-- **Norm-one generation criterion for `E`-linearity**: an `F`-linear endomorphism commuting with
`Q.normOneGen • ·` is `E`-linear. -/
theorem map_smul_of_commute_normOneGen {M : Type*} [AddCommGroup M] [Module F M] [Module E M]
    [IsScalarTower F E M] (h2 : (2 : F) ≠ 0) (T : M →ₗ[F] M)
    (hcomm : ∀ m : M, T (Q.normOneGen • m) = Q.normOneGen • T m) (z : E) (m : M) :
    T (z • m) = z • T m := by
  have hdelta : ∀ x : M, T (Q.delta • x) = Q.delta • T x := fun x ↦ by
    simp only [Q.delta_eq_linear_normOneGen h2, sub_smul, mul_smul, algebraMap_smul,
      map_sub, T.map_smul, hcomm x]
  obtain ⟨a, b, rfl⟩ := Q.exists_decomp z
  simp only [add_smul, mul_smul, algebraMap_smul, map_add, T.map_smul, hdelta m]

/-- **Two-distinct-norms lemma** (in `E`): for `a, b : E` with `b ≠ 0`, there exists
`c ∈ {1, 1 + δ}` with `c ≠ 0` and `a + (c * star c) * b ≠ 0`. -/
theorem exists_add_norm_mul_ne_zero (h2 : (2 : F) ≠ 0) (a : E) {b : E} (hb : b ≠ 0) :
    ∃ c : E, (c = 1 ∨ c = 1 + Q.delta) ∧ c ≠ 0 ∧ a + (c * star c) * b ≠ 0 := by
  by_cases h1 : a + ((1 : E) * star (1 : E)) * b ≠ 0
  · exact ⟨1, Or.inl rfl, one_ne_zero, h1⟩
  · push Not at h1
    refine ⟨1 + Q.delta, Or.inr rfl, Q.one_add_delta_ne_zero h2, fun h2' ↦ ?_⟩
    have hnorm : (1 + Q.delta) * star (1 + Q.delta) = 1 - algebraMap F E Q.d := by
      rw [star_add, star_one, Q.star_delta]; linear_combination -Q.delta_mul_delta
    rw [hnorm] at h2'; rw [star_one, mul_one, one_mul] at h1
    exact hb ((mul_eq_zero.mp (by linear_combination h1 - h2' :
      algebraMap F E Q.d * b = 0)).resolve_left fun h0 ↦
        Q.d_ne_zero ((algebraMap F E).injective (by rwa [map_zero])))

/-- **Two-distinct-norms lemma** (in `F`): for `a, b : F` with `b ≠ 0`, there exists
`c ∈ {1, 1 + δ}` with nonzero norm `n ∈ F` (`algebraMap F E n = c * star c`) and `a + n * b ≠ 0`. -/
theorem exists_base_add_norm_mul_ne_zero (h2 : (2 : F) ≠ 0) (a : F) {b : F} (hb : b ≠ 0) :
    ∃ c : E, (c = 1 ∨ c = 1 + Q.delta) ∧ c ≠ 0 ∧
      ∃ n : F, algebraMap F E n = c * star c ∧ a + n * b ≠ 0 := by
  by_cases h1 : a + 1 * b ≠ 0
  · exact ⟨1, Or.inl rfl, one_ne_zero, 1, by simp, h1⟩
  · push Not at h1
    refine ⟨1 + Q.delta, Or.inr rfl, Q.one_add_delta_ne_zero h2, 1 - Q.d, ?_, fun h2' ↦
      hb ((mul_eq_zero.mp (by linear_combination h1 - h2' : Q.d * b = 0)).resolve_left Q.d_ne_zero)⟩
    rw [map_sub, map_one, star_add, star_one, Q.star_delta]; linear_combination Q.delta_mul_delta

end QuadraticStarExtension

/-- Canonical `QuadraticStarExtension` on `QuadraticAlgebra F d 0`. -/
def quadraticStarExtensionQuadraticAlgebra (F : Type*) [Field F] (d : F) (hd : d ≠ 0) :
    QuadraticStarExtension F (QuadraticAlgebra F d 0) where
  tr := { toFun := fun z ↦ 2 * z.re, map_add' := fun _ _ ↦ by simp [mul_add],
          map_smul' := fun _ _ ↦ by simp [Algebra.smul_def]; ring }
  algebraMap_tr z := QuadraticAlgebra.ext (by change 2 * z.re = z.re + (z.re + 0 * z.im); ring)
    (by change (0 : F) = z.im + -z.im; ring)
  star_algebraMap a := QuadraticAlgebra.ext (by change a + 0 * (0 : F) = a; ring)
    (by change -(0 : F) = 0; ring)
  delta := QuadraticAlgebra.omega
  d := d
  star_delta := QuadraticAlgebra.ext (by change (0 : F) + 0 * 1 = -0; ring) rfl
  delta_mul_delta := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]; refine QuadraticAlgebra.ext ?_ ?_ <;> rfl
  d_ne_zero := hd
  exists_decomp z := ⟨z.re, z.im, QuadraticAlgebra.ext
    (by simp [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one])
    (by simp [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.im_one])⟩

/-- Canonical `QuadraticStarExtension ℝ ℂ` with `tr z = 2 * z.re` and `δ = I`. -/
def quadraticStarExtensionComplex : QuadraticStarExtension ℝ ℂ where
  tr := { toFun := fun z ↦ 2 * z.re, map_add' := fun _ _ ↦ by simp [mul_add],
          map_smul' := fun _ _ ↦ by simp [Complex.real_smul]; ring }
  algebraMap_tr z := Complex.ext (by change 2 * z.re = z.re + z.re; ring)
    (by change (0 : ℝ) = z.im + -z.im; ring)
  star_algebraMap _ := by simp
  delta := Complex.I
  d := -1
  star_delta := by simp
  delta_mul_delta := by simp [Complex.I_mul_I]
  d_ne_zero := neg_ne_zero.mpr one_ne_zero
  exists_decomp z := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩

end QuadraticStarExt

/-! ### 2. Tensor Sesquilinear Form and Trace Symplectic Space -/

section TensorSesq

variable {E V W : Type*} [CommRing E] [StarRing E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)

private def tensorSesqAuxRight (v₁ : V) (w₁ : W) : (V ⊗[E] W) →ₗ[E] E :=
  TensorProduct.lift (LinearMap.mk₂ E (fun v₂ w₂ ↦ hV v₁ v₂ * hW w₁ w₂)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring))

private def tensorSesqAuxLeft (y : V ⊗[E] W) : (V ⊗[E] W) →ₗ[E] E :=
  TensorProduct.lift (LinearMap.mk₂ E (fun v₁ w₁ ↦ star (tensorSesqAuxRight hV hW v₁ w₁ y))
    (fun v₁ v₁' w₁ ↦ by
      rw [show tensorSesqAuxRight hV hW (v₁ + v₁') w₁ =
          tensorSesqAuxRight hV hW v₁ w₁ + tensorSesqAuxRight hV hW v₁' w₁ from
        TensorProduct.ext' fun _ _ ↦ by simp [tensorSesqAuxRight, add_mul],
        LinearMap.add_apply, star_add])
    (fun c v₁ w₁ ↦ by
      rw [show tensorSesqAuxRight hV hW (c • v₁) w₁ = star c • tensorSesqAuxRight hV hW v₁ w₁ from
        TensorProduct.ext' fun _ _ ↦ by simp [tensorSesqAuxRight, starRingEnd_apply, mul_assoc],
        LinearMap.smul_apply, smul_eq_mul, star_mul, star_star, mul_comm]; rfl)
    (fun v₁ w₁ w₁' ↦ by
      rw [show tensorSesqAuxRight hV hW v₁ (w₁ + w₁') =
          tensorSesqAuxRight hV hW v₁ w₁ + tensorSesqAuxRight hV hW v₁ w₁' from
        TensorProduct.ext' fun _ _ ↦ by simp [tensorSesqAuxRight, mul_add],
        LinearMap.add_apply, star_add])
    (fun c v₁ w₁ ↦ by
      rw [show tensorSesqAuxRight hV hW v₁ (c • w₁) = star c • tensorSesqAuxRight hV hW v₁ w₁ from
        TensorProduct.ext' fun _ _ ↦ by simp [tensorSesqAuxRight, starRingEnd_apply]; ring,
        LinearMap.smul_apply, smul_eq_mul, star_mul, star_star, mul_comm]; rfl))

/-- The **tensor sesquilinear form** `hV ⊗ hW` on `V ⊗[E] W`, characterized on pure tensors by
`(hV ⊗ hW) (v₁ ⊗ₜ w₁) (v₂ ⊗ₜ w₂) = hV v₁ v₂ * hW w₁ w₂`. -/
def tensorSesqForm : (V ⊗[E] W) →ₗ⋆[E] (V ⊗[E] W) →ₗ[E] E :=
  LinearMap.mk₂'ₛₗ (starRingEnd E) (RingHom.id E) (fun x y ↦ star (tensorSesqAuxLeft hV hW y x))
    (fun _ _ _ ↦ by rw [map_add, star_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, star_mul, starRingEnd_apply, mul_comm]; rfl)
    (fun _ y₁ y₂ ↦ by
      rw [show tensorSesqAuxLeft hV hW (y₁ + y₂) =
          tensorSesqAuxLeft hV hW y₁ + tensorSesqAuxLeft hV hW y₂ from
        TensorProduct.ext' fun _ _ ↦ by simp [tensorSesqAuxLeft, map_add],
        LinearMap.add_apply, star_add])
    (fun c _ y ↦ by
      rw [show tensorSesqAuxLeft hV hW (c • y) = star c • tensorSesqAuxLeft hV hW y from
        TensorProduct.ext' fun _ _ ↦ by simp [tensorSesqAuxLeft, map_smul],
        LinearMap.smul_apply, smul_eq_mul, star_mul, star_star, RingHom.id_apply, mul_comm]; rfl)

/-- Evaluation of `tensorSesqForm hV hW` on pure tensors. -/
@[simp, grind =]
theorem tensorSesqForm_tmul (v₁ v₂ : V) (w₁ w₂ : W) :
    tensorSesqForm hV hW (v₁ ⊗ₜ[E] w₁) (v₂ ⊗ₜ[E] w₂) = hV v₁ v₂ * hW w₁ w₂ := by
  change star (star (hV v₁ v₂ * hW w₁ w₂)) = hV v₁ v₂ * hW w₁ w₂; exact star_star _

/-- If `hV` is `ε₁`-Hermitian and `hW` is `ε₂`-Hermitian, then `tensorSesqForm hV hW` is
`(ε₁ * ε₂)`-Hermitian. -/
theorem epsilonHermitian_tensorSesqForm {hV hW} {ε₁ ε₂ : E}
    (hhV : ∀ x y : V, star (hV x y) = ε₁ * hV y x) (hhW : ∀ x y : W, star (hW x y) = ε₂ * hW y x)
    (x y : V ⊗[E] W) : star (tensorSesqForm hV hW x y) = (ε₁ * ε₂) * tensorSesqForm hV hW y x := by
  induction x using TensorProduct.inductionOn with
  | tmul v₁ w₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul v₂ w₂ =>
      rw [tensorSesqForm_tmul, tensorSesqForm_tmul, star_mul, hhV v₁ v₂, hhW w₁ w₂]; ring
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, star_add, ih₁, ih₂, mul_add]
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, star_add, ih₁, ih₂, mul_add]

/-- If `hV` is `ε`-Hermitian and `hW` is `(-ε)`-Hermitian with `ε * ε = 1`, then
`tensorSesqForm hV hW` is skew-Hermitian. -/
theorem isSkewHermitian_tensorSesqForm {hV hW} {ε : E}
    (hhV : ∀ x y : V, star (hV x y) = ε * hV y x) (hhW : ∀ x y : W, star (hW x y) = (-ε) * hW y x)
    (hε : ε * ε = 1) : (tensorSesqForm hV hW).IsSkewHermitian := fun x y ↦ by
  rw [epsilonHermitian_tensorSesqForm hhV hhW x y, mul_neg, hε, neg_one_mul]

/-- `g ⊗ h` preserves `tensorSesqForm hV hW` for `g ∈ U(V, hV)` and `h ∈ U(W, hW)`. -/
theorem tensorSesqForm_congr {hV hW} (g : hV.unitaryIsometrySubgroup)
    (h : hW.unitaryIsometrySubgroup) (x y : V ⊗[E] W) :
    tensorSesqForm hV hW (TensorProduct.congr g.1 h.1 x) (TensorProduct.congr g.1 h.1 y) =
      tensorSesqForm hV hW x y := by
  induction x using TensorProduct.inductionOn with
  | tmul v₁ w₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul v₂ w₂ =>
      simp only [TensorProduct.congr_tmul, tensorSesqForm_tmul, g.2 v₁ v₂, h.2 w₁ w₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

end TensorSesq

section TensorNondegenerate

variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

private lemma tmul_decomp_of_basis {ιV ιW : Type*} (bV : Module.Basis ιV E V)
    (bW : Module.Basis ιW E W) (x : V ⊗[E] W) :
    ∃ (sV : Finset ιV) (sW : Finset ιW) (c : ιV → ιW → E),
      x = ∑ i ∈ sV, ∑ j ∈ sW, c i j • (bV i ⊗ₜ[E] bW j) := by
  classical
  let bVW := bV.tensorProduct bW; let r := bVW.repr x
  refine ⟨r.support.image Prod.fst, r.support.image Prod.snd, fun i j ↦ r (i, j), ?_⟩
  have h1 : x = ∑ p ∈ r.support, r p • (bV p.1 ⊗ₜ[E] bW p.2) := by
    have hlin := bVW.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    exact hlin.symm.trans (Finset.sum_congr rfl fun p _ ↦ by rw [Module.Basis.tensorProduct_apply])
  rw [h1, ← Finset.sum_product']
  refine Finset.sum_subset (fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩) fun p _ hp ↦ by
    simp [Finsupp.notMem_support_iff.mp hp]

private lemma basis_sum_coeff_eq_zero {ι : Type*} (b : Module.Basis ι E V) {s : Finset ι}
    {f : ι → E} (h : ∑ i ∈ s, f i • b i = 0) {i : ι} (hi : i ∈ s) : f i = 0 := by
  classical
  have hc := congrArg (b.coord i) h; rw [map_sum, map_zero] at hc
  have hterm : ∀ j ∈ s, b.coord i (f j • b j) = if j = i then f j else 0 := fun j _ ↦ by
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i] at hc; simpa [hi] using hc

private lemma nondegenerate_tensorSesqForm_of_basis [StarRing E] {ιV ιW : Type*}
    (bV : Module.Basis ιV E V) (bW : Module.Basis ιW E W)
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate) :
    (tensorSesqForm hV hW).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨sV, sW, c, hx_eq⟩ := tmul_decomp_of_basis bV bW x
    have hcoeff : ∀ i ∈ sV, ∀ j ∈ sW, c i j = 0 := fun i hi j hj ↦ by
      have hW0 : ∀ w : W, ∑ j' ∈ sW, c i j' * star (hW (bW j') w) = 0 := fun w ↦ by
        let z : V := ∑ i' ∈ sV, (∑ j' ∈ sW, c i' j' * star (hW (bW j') w)) • bV i'
        exact basis_sum_coeff_eq_zero bV (hndV.1 z fun v ↦ by
          have hv := hx (v ⊗ₜ[E] w); rw [hx_eq] at hv
          simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
            starRingEnd_apply, smul_eq_mul, tensorSesqForm_tmul] at hv
          simp only [z, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
            starRingEnd_apply, smul_eq_mul, star_mul, star_star, Finset.sum_mul]
          rw [← hv]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring) hi
      let u : W := ∑ j' ∈ sW, c i j' • bW j'
      exact basis_sum_coeff_eq_zero bW (hndW.1 u fun w ↦ by
        have h := congrArg star (hW0 w); simp only [star_sum, star_mul, star_star, star_zero] at h
        simp only [u, map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
          starRingEnd_apply, smul_eq_mul]
        rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) hj
    rw [hx_eq]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by rw [hcoeff i hi j hj,
      zero_smul]
  · obtain ⟨sV, sW, c, hy_eq⟩ := tmul_decomp_of_basis bV bW y
    have hcoeff : ∀ i ∈ sV, ∀ j ∈ sW, c i j = 0 := fun i hi j hj ↦ by
      have hV0 : ∀ v : V, ∑ i' ∈ sV, hV v (bV i') * c i' j = 0 := fun v ↦ by
        let z : W := ∑ j' ∈ sW, (∑ i' ∈ sV, hV v (bV i') * c i' j') • bW j'
        exact basis_sum_coeff_eq_zero bW (hndW.2 z fun w ↦ by
          have hw := hy (v ⊗ₜ[E] w); rw [hy_eq] at hw
          simp only [map_sum, map_smul, smul_eq_mul, tensorSesqForm_tmul] at hw
          simp only [z, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm, ← hw]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring) hj
      let u : V := ∑ i' ∈ sV, c i' j • bV i'
      exact basis_sum_coeff_eq_zero bV (hndV.2 u fun v ↦ by
        simp only [u, map_sum, map_smul, smul_eq_mul]
        rw [← hV0 v]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) hi
    rw [hy_eq]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by rw [hcoeff i hi j hj,
      zero_smul]

/-- Over a field `E`, if `hV` and `hW` are nondegenerate, then `tensorSesqForm hV hW` is
nondegenerate. -/
theorem nondegenerate_tensorSesqForm [StarRing E]
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate) :
    (tensorSesqForm hV hW).Nondegenerate :=
  nondegenerate_tensorSesqForm_of_basis (Module.Basis.ofVectorSpace E V)
    (Module.Basis.ofVectorSpace E W) hndV hndW

end TensorNondegenerate

section TraceSymp

variable {F E V W : Type*} [CommRing F] [CommRing E] [Algebra F E] [StarRing E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]

/-- The **trace symplectic form** `ω = tr ∘ (hV ⊗ hW)` as an `F`-bilinear form on `V ⊗[E] W`. -/
def traceSympForm (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) : LinearMap.BilinForm F (V ⊗[E] W) :=
  LinearMap.mk₂ F (fun x y ↦ tr (tensorSesqForm hV hW x y)) (fun _ _ _ ↦ by simp)
    (fun a x y ↦ by
      rw [← algebraMap_smul E a x, LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
        hstar a, smul_eq_mul, ← Algebra.smul_def, map_smul, smul_eq_mul])
    (fun _ _ _ ↦ by simp)
    (fun a x y ↦ by
      rw [← algebraMap_smul E a y, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul,
        smul_eq_mul])

variable (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
  (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)

/-- Pointwise evaluation formula for `traceSympForm`. -/
theorem traceSympForm_apply (x y : V ⊗[E] W) :
    traceSympForm tr hstar hV hW x y = tr (tensorSesqForm hV hW x y) := by rfl

/-- Evaluation of `traceSympForm` on pure tensors. -/
@[simp, grind =]
theorem traceSympForm_tmul (v₁ v₂ : V) (w₁ w₂ : W) :
    traceSympForm tr hstar hV hW (v₁ ⊗ₜ[E] w₁) (v₂ ⊗ₜ[E] w₂) = tr (hV v₁ v₂ * hW w₁ w₂) := by
  rw [traceSympForm_apply, tensorSesqForm_tmul]

variable {tr hstar hV hW}

/-- **Alternation of `traceSympForm`**: skew-Hermitian `hV ⊗ hW` and skew-vanishing `tr` yield
an alternating form. -/
theorem isAlt_traceSympForm (hskew : (tensorSesqForm hV hW).IsSkewHermitian)
    (htr_skew : ∀ z : E, star z = -z → tr z = 0) :
    (traceSympForm tr hstar hV hW).IsAlt := fun x ↦
  htr_skew (tensorSesqForm hV hW x x) (hskew x x)

/-- Skew-symmetry `ω y x = -ω x y` for `traceSympForm`. -/
theorem traceSympForm_skew (hskew : (tensorSesqForm hV hW).IsSkewHermitian)
    (htr_skew : ∀ z : E, star z = -z → tr z = 0) (x y : V ⊗[E] W) :
    traceSympForm tr hstar hV hW y x = -traceSympForm tr hstar hV hW x y := by
  have halt := isAlt_traceSympForm (hstar := hstar) hskew htr_skew
  have hsum := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

end TraceSymp

/-- **Nondegeneracy of `traceSympForm`** over a field `E` with nondegenerate `hV`, `hW`, `tr`. -/
theorem nondegenerate_traceSympForm {F E V W : Type*} [CommRing F] [Field E] [Algebra F E]
    [StarRing E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [AddCommGroup W] [Module E W] {tr : E →ₗ[F] F}
    {hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a}
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (htr : ∀ z : E, (∀ a : E, tr (a * z) = 0) → z = 0) :
    (traceSympForm tr hstar hV hW).Nondegenerate := by
  have hnd := nondegenerate_tensorSesqForm hndV hndW
  refine ⟨fun x hx ↦ hnd.1 x fun y ↦ htr _ fun a ↦ ?_,
    fun y hy ↦ hnd.2 y fun x ↦ htr _ fun a ↦ ?_⟩
  · have h := hx (a • y); rwa [traceSympForm_apply, map_smul, smul_eq_mul] at h
  · have h := hy (star a • x)
    rwa [traceSympForm_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
      star_star, smul_eq_mul] at h

/-! ### 3. Symplectic Isometry Group and Reductive Dual Pair Embeddings -/

section SympIsometry

variable {F M : Type*} [CommSemiring F] [AddCommMonoid M] [Module F M]

/-- The **symplectic isometry subgroup** `Sp(M, ω) ≤ (M ≃ₗ[F] M)`. -/
@[expose]
def sympIsometrySubgroup (ω : LinearMap.BilinForm F M) : Subgroup (M ≃ₗ[F] M) where
  carrier := {g : M ≃ₗ[F] M | ∀ x y : M, ω (g x) (g y) = ω x y}
  one_mem' _ _ := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ x y := (hg₁ (g₂ x) (g₂ y)).trans (hg₂ x y)
  inv_mem' {g} hg x y := by simpa using (hg (g.symm x) (g.symm y)).symm

/-- Membership characterization for `sympIsometrySubgroup`. -/
theorem mem_sympIsometrySubgroup_iff {ω : LinearMap.BilinForm F M} {g : M ≃ₗ[F] M} :
    g ∈ sympIsometrySubgroup ω ↔ ∀ x y : M, ω (g x) (g y) = ω x y := Iff.rfl

end SympIsometry

section DualPairEmbeddings

variable {F E V W : Type*} [CommRing F] [CommRing E] [Algebra F E] [StarRing E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]
  (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
  (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)

/-- The **joint dual pair embedding** `U(V, hV) × U(W, hW) →* Sp(V ⊗_E W, ω)` sending
`(g, h) ↦ g ⊗ h`. -/
def dualPairEmbed :
    hV.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup →*
      sympIsometrySubgroup (traceSympForm tr hstar hV hW) where
  toFun p :=
    ⟨(TensorProduct.congr p.1.1 p.2.1).restrictScalars F, fun x y ↦
      congrArg tr (tensorSesqForm_congr p.1 p.2 x y)⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun x ↦ LinearMap.congr_fun
    (TensorProduct.ext' fun _ _ ↦ rfl :
      (TensorProduct.congr (1 : V ≃ₗ[E] V) (1 : W ≃ₗ[E] W)).toLinearMap = LinearMap.id) x
  map_mul' p q := Subtype.ext <| LinearEquiv.ext fun x ↦ LinearMap.congr_fun
    (TensorProduct.ext' fun _ _ ↦ rfl :
      (TensorProduct.congr (p.1.1 * q.1.1) (p.2.1 * q.2.1)).toLinearMap =
        (TensorProduct.congr p.1.1 p.2.1).toLinearMap ∘ₗ
          (TensorProduct.congr q.1.1 q.2.1).toLinearMap) x

/-- Action of `dualPairEmbed` on pure tensors. -/
@[simp, grind =]
theorem dualPairEmbed_tmul (p : hV.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup)
    (v : V) (w : W) :
    (dualPairEmbed tr hstar hV hW p).1 (v ⊗ₜ[E] w) = p.1.1 v ⊗ₜ[E] p.2.1 w := by rfl

/-- The **left dual pair embedding** `U(V, hV) →* Sp(V ⊗_E W, ω)` sending `g ↦ g ⊗ id_W`. -/
def leftDualEmbed :
    hV.unitaryIsometrySubgroup →* sympIsometrySubgroup (traceSympForm tr hstar hV hW) :=
  (dualPairEmbed tr hstar hV hW).comp (MonoidHom.inl _ _)

/-- Action of `leftDualEmbed` on pure tensors. -/
@[simp, grind =]
theorem leftDualEmbed_tmul (g : hV.unitaryIsometrySubgroup) (v : V) (w : W) :
    (leftDualEmbed tr hstar hV hW g).1 (v ⊗ₜ[E] w) = g.1 v ⊗ₜ[E] w := by rfl

/-- The **right dual pair embedding** `U(W, hW) →* Sp(V ⊗_E W, ω)` sending `h ↦ id_V ⊗ h`. -/
def rightDualEmbed :
    hW.unitaryIsometrySubgroup →* sympIsometrySubgroup (traceSympForm tr hstar hV hW) :=
  (dualPairEmbed tr hstar hV hW).comp (MonoidHom.inr _ _)

/-- Action of `rightDualEmbed` on pure tensors. -/
@[simp, grind =]
theorem rightDualEmbed_tmul (h : hW.unitaryIsometrySubgroup) (v : V) (w : W) :
    (rightDualEmbed tr hstar hV hW h).1 (v ⊗ₜ[E] w) = v ⊗ₜ[E] h.1 w := by rfl

/-- Elements of `U(V, hV)` and `U(W, hW)` commute inside `Sp(V ⊗_E W, ω)`. -/
theorem commute_leftDualEmbed_rightDualEmbed (g : hV.unitaryIsometrySubgroup)
    (h : hW.unitaryIsometrySubgroup) :
    Commute (leftDualEmbed tr hstar hV hW g) (rightDualEmbed tr hstar hV hW h) := by
  change dualPairEmbed tr hstar hV hW (g, 1) * dualPairEmbed tr hstar hV hW (1, h) =
    dualPairEmbed tr hstar hV hW (1, h) * dualPairEmbed tr hstar hV hW (g, 1)
  rw [← map_mul, ← map_mul]; simp

end DualPairEmbeddings

section DualPairInjectivity

variable {F E V W : Type*} [CommRing F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]

private lemma exists_dual_apply_eq_one {M : Type*} [AddCommGroup M] [Module E M] [Nontrivial M] :
    ∃ (m₀ : M) (φ : M →ₗ[E] E), φ m₀ = 1 := by
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M); let b := Module.Basis.ofVectorSpace E M
  obtain ⟨i, hi⟩ : ∃ i, b.repr m₀ i ≠ 0 := by
    by_contra! hall; have hrep : b.repr m₀ = 0 := Finsupp.ext hall
    exact hm₀ (b.repr.injective (by simpa using hrep))
  exact ⟨m₀, (b.repr m₀ i)⁻¹ • b.coord i, by simp [Module.Basis.coord_apply, inv_mul_cancel₀ hi]⟩

variable [StarRing E] (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
  (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)

/-- `leftDualEmbed` is injective whenever `E` is a field and `W` is nontrivial. -/
theorem leftDualEmbed_injective [Nontrivial W] :
    Function.Injective (leftDualEmbed tr hstar hV hW) := fun _ _ hEq ↦ by
  obtain ⟨w₀, φ, hφ⟩ := exists_dual_apply_eq_one (E := E) (M := W)
  let proj : (V ⊗[E] W) →ₗ[E] V := TensorProduct.lift (LinearMap.mk₂ E (fun v w ↦ φ w • v)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul]))
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  simpa [proj, hφ] using congrArg (fun k ↦ proj (k.1 (v ⊗ₜ[E] w₀))) hEq

/-- `rightDualEmbed` is injective whenever `E` is a field and `V` is nontrivial. -/
theorem rightDualEmbed_injective [Nontrivial V] :
    Function.Injective (rightDualEmbed tr hstar hV hW) := fun _ _ hEq ↦ by
  obtain ⟨v₀, φ, hφ⟩ := exists_dual_apply_eq_one (E := E) (M := V)
  let proj : (V ⊗[E] W) →ₗ[E] W := TensorProduct.lift (LinearMap.mk₂ E (fun v w ↦ φ v • w)
    (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  simpa [proj, hφ] using congrArg (fun k ↦ proj (k.1 (v₀ ⊗ₜ[E] w))) hEq

end DualPairInjectivity

/-! ### 4. Orthogonal Basis, Unitary Span, and Mutual Centralizer Theorems -/

section OrthBasis

universe uV

variable {E : Type*} [Field E] [StarRing E]

private lemma exists_apply_self_ne_zero_of_isSymm {V : Type*} [AddCommGroup V] [Module E V]
    (hσ : starRingEnd E ≠ RingHom.id E) {B : V →ₗ⋆[E] V →ₗ[E] E} (hne : B ≠ 0) :
    ∃ x : V, B x x ≠ 0 := by
  by_contra! halt; apply hne
  obtain ⟨α, hα⟩ : ∃ α : E, star α ≠ α := by by_contra! h; exact hσ (RingHom.ext h)
  refine LinearMap.ext₂ fun x y ↦ ?_
  have hskew : B y x = -B x y := eq_neg_of_add_eq_zero_left <| by
    have hxy := halt (x + y)
    simpa only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] using hxy
  have hexp := halt (α • x + y)
  simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    starRingEnd_apply, map_smul, smul_eq_mul, halt x, halt y, hskew, mul_zero, zero_add,
    add_zero] at hexp
  exact (mul_eq_zero.mp (by linear_combination hexp : (star α - α) * B x y = 0)).resolve_left
    (sub_ne_zero.mpr hα)

/-- Every finite-dimensional Hermitian space `(V, B)` over a field `E` with nontrivial star
involution admits an orthogonal `E`-basis. -/
theorem exists_isOrthoᵢ_finBasis_of_isSymm {V : Type uV} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (hσ : starRingEnd E ≠ RingHom.id E) {B : V →ₗ⋆[E] V →ₗ[E] E}
    (hB : B.IsSymm) : ∃ b : Module.Basis (Fin (Module.finrank E V)) E V, B.IsOrthoᵢ b := by
  suffices ∀ n : ℕ, ∀ {U : Type uV} [AddCommGroup U] [Module E U] [FiniteDimensional E U],
      Module.finrank E U = n → ∀ (C : U →ₗ⋆[E] U →ₗ[E] E), C.IsSymm →
        ∃ b : Module.Basis (Fin n) E U, C.IsOrthoᵢ b from
    this (Module.finrank E V) rfl B hB
  intro n; induction n with
  | zero => intro U _ _ _ hdim _ _; exact ⟨Module.finBasisOfFinrankEq E U hdim,
    fun i _ _ ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro U _ _ _ hdim C hC
    by_cases hC0 : C = 0
    · subst hC0; exact ⟨Module.finBasisOfFinrankEq E U hdim, fun _ _ _ ↦ rfl⟩
    · obtain ⟨x, hx⟩ := exists_apply_self_ne_zero_of_isSymm hσ hC0
      have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero])
      let W : Submodule E U := (E ∙ x).orthogonalBilin C
      have hsp : ∀ z : U, ∃ c : E, z + c • x ∈ W := fun z ↦ by
        refine ⟨-((C x x)⁻¹ * C x z), ?_⟩; dsimp only [W]
        rw [Submodule.orthogonalBilin_span_singleton, LinearMap.mem_ker, map_add, map_smul,
          smul_eq_mul]
        calc C x z + -((C x x)⁻¹ * C x z) * C x x = C x z - C x z * ((C x x)⁻¹ * C x x) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hx, mul_one, sub_self]
      have hc : IsCompl (E ∙ x) W := IsCompl.of_eq
        (eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
          have hcx : c * C x x = 0 := by
            have h := hy2 x (Submodule.mem_span_singleton_self x); rwa [map_smul, smul_eq_mul] at h
          rw [Submodule.mem_bot, (mul_eq_zero.mp hcx).resolve_right hx, zero_smul])
        (eq_top_iff.mpr fun z _ ↦ by
          obtain ⟨c, hcW⟩ := hsp z
          exact Submodule.mem_sup.mpr ⟨(-c) • x,
            Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), z +
              c • x, hcW, by module⟩)
      have hdim_sum := Submodule.finrank_add_eq_of_isCompl hc
      rw [finrank_span_singleton hx0] at hdim_sum
      obtain ⟨w, hw⟩ := ih (by dsimp only [W] at hdim_sum ⊢; omega : Module.finrank E W = d)
        (C.domRestrict₁₂ W W) (hC.domRestrict W)
      have hli : ∀ c : E, ∀ y ∈ W, c • x + y = 0 → c = 0 := fun c y hy hcy ↦
        (mul_eq_zero.mp (by
          simpa [map_smul, smul_eq_mul] using congrArg (C x)
            (Submodule.disjoint_def.mp hc.disjoint (c • x)
              (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x))
              (by rw [eq_neg_of_add_eq_zero_left hcy]; exact neg_mem hy)))).resolve_right hx
      refine ⟨Module.Basis.mkFinCons x w hli hsp, ?_⟩
      rw [LinearMap.isOrthoᵢ_def, Module.Basis.coe_mkFinCons]; intro i j
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> intro hij <;>
        simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      · exact (hij rfl).elim
      · exact (w j).2 x (Submodule.mem_span_singleton_self x)
      · exact hC.isRefl.eq_zero ((w i).2 x (Submodule.mem_span_singleton_self x))
      · exact LinearMap.isOrthoᵢ_def.mp hw i j fun h ↦ hij (congrArg Fin.succ h)

end OrthBasis

section UnitarySpan

variable {F E V : Type*} [Field E] [AddCommGroup V] [Module E V]

private noncomputable def basisMatrixUnit {n : ℕ} (b : Module.Basis (Fin n) E V)
    (i j : Fin n) : Module.End E V := (b.coord j).smulRight (b i)

private lemma basisMatrixUnit_apply_basis {n : ℕ} (b : Module.Basis (Fin n) E V)
    (i j k : Fin n) : basisMatrixUnit b i j (b k) = if k = j then b i else 0 := by
  simp only [basisMatrixUnit, LinearMap.smulRight_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> simp

variable [StarRing E]

private noncomputable def diagBasisUnitary {n : ℕ} (b : Module.Basis (Fin n) E V) (i : Fin n)
    (u : E) (hu : u * star u = 1) : V ≃ₗ[E] V :=
  LinearEquiv.ofLinearMap
    (b.constr E fun k ↦ if k = i then u • b k else b k)
    (b.constr E fun k ↦ if k = i then star u • b k else b k)
    (b.ext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis]
      split_ifs with h
      · simp only [map_smul, Module.Basis.constr_basis, h, ↓reduceIte, smul_smul, mul_comm (star u),
          hu, one_smul]
      · simp only [Module.Basis.constr_basis, h, ↓reduceIte])
    (b.ext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis]
      split_ifs with h
      · simp only [map_smul, Module.Basis.constr_basis, h, ↓reduceIte, smul_smul, hu, one_smul]
      · simp only [Module.Basis.constr_basis, h, ↓reduceIte])

private lemma diagBasisUnitary_mem_unitaryIsometrySubgroup {n : ℕ} {B : V →ₗ⋆[E] V →ₗ[E] E}
    {b : Module.Basis (Fin n) E V} (hb : B.IsOrthoᵢ b) (i : Fin n) (u : E) (hu : u * star u = 1) :
    diagBasisUnitary b i u hu ∈ B.unitaryIsometrySubgroup := fun x y ↦ by
  have hbasis : ∀ k l : Fin n,
      B (diagBasisUnitary b i u hu (b k)) (diagBasisUnitary b i u hu (b l)) = B (b k) (b l) := by
    intro k l
    change B (b.constr E (fun m ↦ if m = i then u • b m else b m) (b k))
      (b.constr E (fun m ↦ if m = i then u • b m else b m) (b l)) = B (b k) (b l)
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
    by_cases hkl : k = l
    · subst hkl; by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
          starRingEnd_apply, map_smul, smul_eq_mul]
        calc u * (star u * B (b k) (b k)) = (u * star u) * B (b k) (b k) := by ring
          _ = B (b k) (b k) := by rw [hu, one_mul]
      · simp [hki]
    · by_cases h1 : k = i <;> by_cases h2 : l = i
      · exact (hkl (h1.trans h2.symm)).elim
      · subst h1; simp [h2, hb hkl]
      · subst h2; simp [h1, hb hkl]
      · simp [h1, h2]
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    starRingEnd_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ ↦
    congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [hbasis k l])

private noncomputable def hermReflection (B : V →ₗ⋆[E] V →ₗ[E] E) (w : V) (hw : B w w ≠ 0) :
    V ≃ₗ[E] V :=
  let f : V →ₗ[E] V :=
    { toFun := fun x ↦ x - (2 * (B w w)⁻¹ * B w x) • w
      map_add' := fun _ _ ↦ by simp only [map_add]; module
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring }
  have hf : f ∘ₗ f = LinearMap.id := LinearMap.ext fun x ↦ by
    change x - (2 * (B w w)⁻¹ * B w x) • w -
      (2 * (B w w)⁻¹ * B w (x - (2 * (B w w)⁻¹ * B w x) • w)) • w = x
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [show (2 * (B w w)⁻¹ * B w x) * B w w = 2 * B w x by field_simp [hw]]; module
  LinearEquiv.ofLinearMap f f hf hf

private lemma hermReflection_mem_unitaryIsometrySubgroup {B : V →ₗ⋆[E] V →ₗ[E] E}
    (hB : B.IsSymm) (w : V) (hw : B w w ≠ 0) :
    hermReflection B w hw ∈ B.unitaryIsometrySubgroup := fun x y ↦ by
  have hstar_ww : star (B w w) = B w w := hB.eq w w
  have hstar_wx : star (B w x) = B x w := hB.eq w x
  set lam : E := 2 * (B w w)⁻¹ with hlam_def
  have hstar_lam : star lam = lam := by
    rw [hlam_def, star_mul, star_inv₀, star_ofNat, hstar_ww, mul_comm]
  have hlam : lam + star lam = lam * star lam * B w w := by
    rw [hstar_lam, hlam_def]; field_simp [hw]; ring
  change B (x - (lam * B w x) • w) (y - (lam * B w y) • w) = B x y
  simp only [map_sub, map_smul, LinearMap.map_smulₛₗ, LinearMap.sub_apply,
    LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul, star_mul, hstar_wx]
  linear_combination -(B x w * B w y) * (sub_eq_zero.mpr hlam)

private lemma span_unitary_comp_mem (B : V →ₗ⋆[E] V →ₗ[E] E) {f g : Module.End E V}
    (hf : f ∈ Submodule.span E
      (Set.range fun u : B.unitaryIsometrySubgroup ↦ (u : V ≃ₗ[E] V).toLinearMap))
    (hg : g ∈ Submodule.span E
      (Set.range fun u : B.unitaryIsometrySubgroup ↦ (u : V ≃ₗ[E] V).toLinearMap)) :
    f ∘ₗ g ∈ Submodule.span E
      (Set.range fun u : B.unitaryIsometrySubgroup ↦ (u : V ≃ₗ[E] V).toLinearMap) := by
  set S := Submodule.span E
    (Set.range fun u : B.unitaryIsometrySubgroup ↦ (u : V ≃ₗ[E] V).toLinearMap)
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem _ hy => obtain ⟨v, rfl⟩ := hy; exact Submodule.subset_span ⟨u * v, rfl⟩
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [LinearMap.comp_add]; exact S.add_mem ihx ihy
    | smul c _ _ ihx => rw [LinearMap.comp_smul]; exact S.smul_mem c ihx
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [LinearMap.add_comp]; exact S.add_mem ihx ihy
  | smul c _ _ ihx => rw [LinearMap.smul_comp]; exact S.smul_mem c ihx

private lemma span_unitaryIsometrySubgroup_eq_top_of_isSymm [Field F] [Algebra F E]
    [FiniteDimensional E V] (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {B : V →ₗ⋆[E] V →ₗ[E] E} (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    Submodule.span E
      (Set.range fun g : B.unitaryIsometrySubgroup ↦ (g : V ≃ₗ[E] V).toLinearMap) = ⊤ := by
  set S : Submodule E (Module.End E V) := Submodule.span E
    (Set.range fun g : B.unitaryIsometrySubgroup ↦ (g : V ≃ₗ[E] V).toLinearMap)
  have h1S : (1 : Module.End E V) ∈ S := Submodule.subset_span ⟨1, rfl⟩
  obtain ⟨b, hb⟩ := exists_isOrthoᵢ_finBasis_of_isSymm (Q.starRingEnd_ne_id h2) hB
  have hb_ne : ∀ i, B (b i) (b i) ≠ 0 := fun i h0 ↦ b.ne_zero i <| hnd.1 (b i) fun y ↦ by
    rw [← b.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [h0, mul_zero]
    · rw [hb hij, mul_zero]
  have hdiag : ∀ i, basisMatrixUnit b i i ∈ S := fun i ↦ by
    let u₁ := Q.normOneGen; have hu₁ := Q.normOneGen_mul_star h2
    let D := diagBasisUnitary b i u₁ hu₁
    have hDS : D.toLinearMap ∈ S :=
      Submodule.subset_span ⟨⟨D, diagBasisUnitary_mem_unitaryIsometrySubgroup hb i u₁ hu₁⟩, rfl⟩
    have hdiff : D.toLinearMap - 1 = (u₁ - 1) • basisMatrixUnit b i i := b.ext fun k ↦ by
      simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, one_apply_eq_self,
        LinearMap.smul_apply, basisMatrixUnit_apply_basis]
      change b.constr E (fun m ↦ if m = i then u₁ • b m else b m) (b k) - b k = _
      rw [Module.Basis.constr_basis]; split_ifs with h
      · subst h; rw [sub_smul, one_smul]
      · simp
    have hu₁_ne : u₁ - 1 ≠ 0 := sub_ne_zero.mpr (Q.normOneGen_ne_one h2)
    have hsmul : (u₁ - 1) • basisMatrixUnit b i i ∈ S := hdiff ▸ S.sub_mem hDS h1S
    simpa [smul_smul, inv_mul_cancel₀ hu₁_ne] using S.smul_mem (u₁ - 1)⁻¹ hsmul
  have hoff : ∀ i j, i ≠ j → basisMatrixUnit b i j ∈ S := fun i j hij ↦ by
    obtain ⟨c, -, hc0, hww_ne⟩ := Q.exists_add_norm_mul_ne_zero h2 (B (b i) (b i)) (hb_ne j)
    let w : V := b i + c • b j
    have hw_ne : B w w ≠ 0 := by
      have hBww : B w w = B (b i) (b i) + (c * star c) * B (b j) (b j) := by
        simp only [w, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
          starRingEnd_apply, map_smul, smul_eq_mul, hb hij, hb hij.symm, mul_zero, add_zero,
          zero_add]; ring
      exact hBww ▸ hww_ne
    let R := hermReflection B w hw_ne
    have hcompS := span_unitary_comp_mem B (hdiag i) (span_unitary_comp_mem B
      (S.sub_mem h1S (Submodule.subset_span
        ⟨⟨R, hermReflection_mem_unitaryIsometrySubgroup hB w hw_ne⟩, rfl⟩)) (hdiag j))
    set coeff : E := 2 * (B w w)⁻¹ * (star c * B (b j) (b j))
    have h2E : (2 : E) ≠ 0 := fun h20 ↦
      h2 ((algebraMap F E).injective (by rw [map_ofNat, map_zero, h20]))
    have hcoeff_ne : coeff ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2E (inv_ne_zero hw_ne))
        (mul_ne_zero (star_ne_zero.mpr hc0) (hb_ne j))
    have hcomp_eq : basisMatrixUnit b i i ∘ₗ ((1 - R.toLinearMap) ∘ₗ basisMatrixUnit b j j) =
        coeff • basisMatrixUnit b i j := b.ext fun k ↦ by
      simp only [LinearMap.comp_apply, basisMatrixUnit_apply_basis, LinearMap.smul_apply]
      split_ifs with hkj
      · subst hkj
        have hBwj : B w (b k) = star c * B (b k) (b k) := by
          simp only [w, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
            starRingEnd_apply, smul_eq_mul, hb hij, zero_add]
        have h1Rj : (1 - R.toLinearMap) (b k) = coeff • w := by
          change b k - (b k - (2 * (B w w)⁻¹ * B w (b k)) • w) = coeff • w
          rw [sub_sub_cancel, hBwj]
        rw [h1Rj, map_smul]
        simp only [w, map_add, map_smul, basisMatrixUnit_apply_basis, ↓reduceIte, hij.symm,
          smul_zero, add_zero]
      · simp
    rw [hcomp_eq] at hcompS
    simpa [smul_smul, inv_mul_cancel₀ hcoeff_ne] using S.smul_mem coeff⁻¹ hcompS
  rw [eq_top_iff]; intro T _
  rw [show T = ∑ i, ∑ j, b.repr (T (b j)) i • basisMatrixUnit b i j from b.ext fun k ↦ by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, basisMatrixUnit_apply_basis, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact (b.sum_repr (T (b k))).symm]
  exact Submodule.sum_mem S fun i _ ↦ Submodule.sum_mem S fun j _ ↦
    S.smul_mem _ (if hij : i = j then hij ▸ hdiag i else hoff i j hij)

/-- **Unitary span theorem**: over a quadratic star-extension `E / F` with `2 ≠ 0`, for any
finite-dimensional nondegenerate `ε`-Hermitian space `(V, hV)` (`star ε * ε = 1`), the `E`-linear
span of `U(V, hV)` in `Module.End E V` is `⊤`. -/
theorem span_unitaryIsometrySubgroup_eq_top [Field F] [Algebra F E] [FiniteDimensional E V]
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) {hV : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hhV : ∀ x y : V, star (hV x y) = ε * hV y x) (hε : star ε * ε = 1) (hnd : hV.Nondegenerate) :
    Submodule.span E
      (Set.range fun g : hV.unitaryIsometrySubgroup ↦ (g : V ≃ₗ[E] V).toLinearMap) = ⊤ := by
  obtain ⟨s, hs⟩ := DoubledUnitary.exists_unit_isSymm_smul (star_involutive (R := E))
    (Q.starRingEnd_ne_id h2) hhV hε
  have hspan := span_unitaryIsometrySubgroup_eq_top_of_isSymm Q h2 hs
    ((LinearMap.nondegenerate_smul_unit_iff hV s).mpr hnd)
  have hsub := LinearMap.unitaryIsometrySubgroup_smul_unit hV s
  have hrange :
      (Set.range fun g : ((s : E) • hV).unitaryIsometrySubgroup ↦ (g : V ≃ₗ[E] V).toLinearMap) =
        Set.range fun g : hV.unitaryIsometrySubgroup ↦ (g : V ≃ₗ[E] V).toLinearMap := by
    ext f; simp only [Set.mem_range]
    exact ⟨fun ⟨⟨g, hg⟩, hf⟩ ↦ ⟨⟨g, hsub ▸ hg⟩, hf⟩, fun ⟨⟨g, hg⟩, hf⟩ ↦ ⟨⟨g, hsub.symm ▸ hg⟩, hf⟩⟩
  rwa [hrange] at hspan

end UnitarySpan

section TensorCommuteFactor

variable {E V W : Type*} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

private lemma exists_tensor_right_equiv_of_commute [FiniteDimensional E V] [Nontrivial V]
    (gE : (V ⊗[E] W) ≃ₗ[E] (V ⊗[E] W))
    (hcommT : ∀ (T : Module.End E V) (x : V ⊗[E] W),
      gE (TensorProduct.map T (LinearMap.id : W →ₗ[E] W) x) =
        TensorProduct.map T (LinearMap.id : W →ₗ[E] W) (gE x)) :
    ∃ hEquiv : W ≃ₗ[E] W, ∀ (v : V) (w : W), gE (v ⊗ₜ[E] w) = v ⊗ₜ[E] hEquiv w := by
  let bV := Module.finBasis E V; let i₀ : Fin (Module.finrank E V) := ⟨0, Module.finrank_pos⟩
  let π : Fin (Module.finrank E V) → (V ⊗[E] W) →ₗ[E] W := fun i ↦
    TensorProduct.lift (LinearMap.mk₂ E (fun v w ↦ (bV.coord i v) • w)
      (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
  have hmap : ∀ i j (x : V ⊗[E] W),
      TensorProduct.map (basisMatrixUnit bV i j) (LinearMap.id : W →ₗ[E] W) x = bV i ⊗ₜ[E] π j x :=
    fun i j x ↦ LinearMap.congr_fun (TensorProduct.ext' fun v w ↦ by
      change (bV.coord j v • bV i) ⊗ₜ[E] w = bV i ⊗ₜ[E] (bV.coord j v • w)
      rw [TensorProduct.smul_tmul] :
      TensorProduct.map (basisMatrixUnit bV i j) LinearMap.id =
        (TensorProduct.mk E V W (bV i)).comp (π j)) x
  have hstep : ∀ i (w : W), bV i ⊗ₜ[E] w =
      TensorProduct.map (basisMatrixUnit bV i i₀) LinearMap.id (bV i₀ ⊗ₜ[E] w) := fun i w ↦ by
    simp only [TensorProduct.map_tmul, basisMatrixUnit_apply_basis, ↓reduceIte, LinearMap.id_apply]
  let hFwd : W →ₗ[E] W := (π i₀).comp (gE.toLinearMap.comp (TensorProduct.mk E V W (bV i₀)))
  let hInv : W →ₗ[E] W := (π i₀).comp (gE.symm.toLinearMap.comp (TensorProduct.mk E V W (bV i₀)))
  have hgE_b : ∀ i w, gE (bV i ⊗ₜ[E] w) = bV i ⊗ₜ[E] hFwd w := fun i w ↦ by
    rw [hstep i w, hcommT, hmap]; rfl
  have hgE_s : ∀ i w, gE.symm (bV i ⊗ₜ[E] w) = bV i ⊗ₜ[E] hInv w := fun i w ↦ by
    have hs : ∀ T x, gE.symm (TensorProduct.map T (LinearMap.id : W →ₗ[E] W) x) =
        TensorProduct.map T LinearMap.id (gE.symm x) := fun T x ↦
      gE.injective (by rw [gE.apply_symm_apply, hcommT T (gE.symm x), gE.apply_symm_apply])
    rw [hstep i w, hs, hmap]; rfl
  refine ⟨LinearEquiv.ofLinearMap hFwd hInv
    (LinearMap.ext fun w ↦ by
      simpa [π, Module.Basis.coord_apply] using congrArg (π i₀) <| (hgE_b i₀ (hInv w)).symm.trans <|
        (congrArg gE (hgE_s i₀ w).symm).trans (gE.apply_symm_apply _))
    (LinearMap.ext fun w ↦ by
      simpa [π, Module.Basis.coord_apply] using congrArg (π i₀) <| (hgE_s i₀ (hFwd w)).symm.trans <|
        (congrArg gE.symm (hgE_b i₀ w).symm).trans (gE.symm_apply_apply _)),
    fun v w ↦ ?_⟩
  rw [← bV.sum_repr v, TensorProduct.sum_tmul, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul', gE.map_smul, hgE_b, TensorProduct.smul_tmul']; rfl

end TensorCommuteFactor

section MutualCentralizer

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]

private lemma subsingleton_centralizer_eq_range {G : Type*} [Group G]
    {ω : LinearMap.BilinForm F (V ⊗[E] W)} (hzero : ∀ v : V, ∀ w : W, v ⊗ₜ[E] w = 0)
    (s : Set (sympIsometrySubgroup ω)) (f : G →* sympIsometrySubgroup ω) :
    Subgroup.centralizer s = f.range := by
  have h0 : ∀ z : V ⊗[E] W, z = 0 := fun z ↦ LinearMap.congr_fun
    (TensorProduct.ext' hzero : (LinearMap.id : (V ⊗[E] W) →ₗ[E] (V ⊗[E] W)) = 0) z
  ext g; have hg1 : g = 1 := Subtype.ext (LinearEquiv.ext fun _ ↦ (h0 _).trans (h0 _).symm)
  subst hg1; simp

variable [StarRing E]

private def scalarUnitaryEquiv {M : Type*} [AddCommGroup M] [Module E M] (u : E)
    (hu : u * star u = 1) : M ≃ₗ[E] M where
  toFun v := u • v; invFun v := star u • v; map_add' := smul_add u
  map_smul' _ _ := by simp [smul_smul, mul_comm]
  left_inv _ := by dsimp only; rw [smul_smul, mul_comm (star u) u, hu, one_smul]
  right_inv _ := by dsimp only; rw [smul_smul, hu, one_smul]

private lemma scalarUnitaryEquiv_mem {M : Type*} [AddCommGroup M] [Module E M]
    (B : M →ₗ⋆[E] M →ₗ[E] E) (u : E) (hu : u * star u = 1) :
    scalarUnitaryEquiv (M := M) u hu ∈ B.unitaryIsometrySubgroup := fun v₁ v₂ ↦ by
  change B (u • v₁) (u • v₂) = B v₁ v₂
  simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, map_smul, smul_eq_mul]
  calc u * (star u * B v₁ v₂) = (u * star u) * B v₁ v₂ := by ring
    _ = B v₁ v₂ := by rw [hu, one_mul]

private lemma tensorSesqForm_eq_of_eLinear_symp {tr : E →ₗ[F] F}
    {hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a}
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (htr : ∀ z : E, (∀ a : E, tr (a * z) = 0) → z = 0) (gE : (V ⊗[E] W) ≃ₗ[E] (V ⊗[E] W))
    (hpres : ∀ x y, traceSympForm tr hstar hV hW (gE x) (gE y) = traceSympForm tr hstar hV hW x y)
    (x y : V ⊗[E] W) : tensorSesqForm hV hW (gE x) (gE y) = tensorSesqForm hV hW x y := by
  apply sub_eq_zero.mp; apply htr; intro a; have ha := hpres x (a • y)
  rw [traceSympForm_apply, traceSympForm_apply, gE.map_smul,
    (tensorSesqForm hV hW (gE x)).map_smul, (tensorSesqForm hV hW x).map_smul,
    smul_eq_mul, smul_eq_mul] at ha
  rw [mul_sub, map_sub, ha, sub_self]

/-- **Mutual centralizer theorem (left-to-right)**: in `Sp(V ⊗_E W, ω)`, the centralizer of
`U(V, hV)` equals the embedded image of `U(W, hW)`. -/
theorem centralizer_leftDualEmbed_eq_rightDualEmbed [FiniteDimensional E V]
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) {hV : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hhV : ∀ x y : V, star (hV x y) = ε * hV y x) (hε : star ε * ε = 1)
    (hndV : hV.Nondegenerate) (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    Subgroup.centralizer (Set.range (leftDualEmbed Q.tr Q.star_algebraMap hV hW)) =
      (rightDualEmbed Q.tr Q.star_algebraMap hV hW).range := by
  by_cases hntV : Nontrivial V
  · refine le_antisymm ?_ (fun _ ⟨h, hh⟩ _ ⟨g, hg⟩ ↦
      hh ▸ hg ▸ (commute_leftDualEmbed_rightDualEmbed Q.tr Q.star_algebraMap hV hW g h).eq)
    intro g hg
    have hcomm_all : ∀ u : hV.unitaryIsometrySubgroup, ∀ x : V ⊗[E] W,
        g.1 (TensorProduct.congr u.1 (LinearEquiv.refl E W) x) =
          TensorProduct.congr u.1 (LinearEquiv.refl E W) (g.1 x) := fun u x ↦
      (congrArg (fun k : sympIsometrySubgroup (traceSympForm Q.tr Q.star_algebraMap hV hW) ↦
        (k : (V ⊗[E] W) ≃ₗ[F] (V ⊗[E] W)) x)
        (hg (leftDualEmbed Q.tr Q.star_algebraMap hV hW u) ⟨u, rfl⟩)).symm
    let u₁ := Q.normOneGen; have hu₁ := Q.normOneGen_mul_star h2
    have hsu₁ : ∀ x : V ⊗[E] W,
        TensorProduct.congr (scalarUnitaryEquiv u₁ hu₁) (LinearEquiv.refl E W) x = u₁ • x :=
      fun x ↦ LinearMap.congr_fun (TensorProduct.ext' fun v w ↦ by
        change (u₁ • v) ⊗ₜ[E] w = u₁ • (v ⊗ₜ[E] w); rw [TensorProduct.smul_tmul'] :
        (TensorProduct.congr (scalarUnitaryEquiv u₁ hu₁) (LinearEquiv.refl E W)).toLinearMap =
          u₁ • LinearMap.id) x
    let gE : (V ⊗[E] W) ≃ₗ[E] (V ⊗[E] W) :=
      { toFun := g.1, invFun := g.1.symm, map_add' := g.1.map_add,
        map_smul' := Q.map_smul_of_commute_normOneGen h2 g.1.toLinearMap fun x ↦ by
          have h := hcomm_all ⟨scalarUnitaryEquiv u₁ hu₁, scalarUnitaryEquiv_mem hV u₁ hu₁⟩ x
          rwa [hsu₁ x, hsu₁ (g.1 x)] at h,
        left_inv := g.1.left_inv, right_inv := g.1.right_inv }
    have hcommT : ∀ (T : Module.End E V) (x : V ⊗[E] W),
        gE (TensorProduct.map T (LinearMap.id : W →ₗ[E] W) x) =
          TensorProduct.map T (LinearMap.id : W →ₗ[E] W) (gE x) := fun T ↦ by
      have hT : T ∈ Submodule.span E
          (Set.range fun u : hV.unitaryIsometrySubgroup ↦ (u : V ≃ₗ[E] V).toLinearMap) := by
        rw [span_unitaryIsometrySubgroup_eq_top Q h2 hhV hε hndV]; trivial
      induction hT using Submodule.span_induction with
      | mem _ hx => obtain ⟨u, rfl⟩ := hx; exact hcomm_all u
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => intro x; simp [TensorProduct.map_add_left, ih₁ x, ih₂ x]
      | smul _ _ _ ih => intro x; simp [TensorProduct.map_smul_left, ih x]
    obtain ⟨hEquiv, hgE_tmul⟩ := exists_tensor_right_equiv_of_commute gE hcommT
    have hsesq := tensorSesqForm_eq_of_eLinear_symp
      (fun _ ↦ Q.eq_zero_of_forall_tr_mul_eq_zero h2) gE g.2
    obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
    obtain ⟨v₂, hv₁₂⟩ : ∃ v₂ : V, hV v₁ v₂ ≠ 0 := by by_contra! hall; exact hv₁ (hndV.1 v₁ hall)
    have hhEquiv_mem : hEquiv ∈ hW.unitaryIsometrySubgroup := fun w₁ w₂ ↦ by
      have h := hsesq (v₁ ⊗ₜ[E] w₁) (v₂ ⊗ₜ[E] w₂)
      rw [hgE_tmul, hgE_tmul, tensorSesqForm_tmul, tensorSesqForm_tmul] at h
      exact mul_left_cancel₀ hv₁₂ h
    exact ⟨⟨hEquiv, hhEquiv_mem⟩, Subtype.ext <| LinearEquiv.ext fun x ↦ LinearMap.congr_fun
      (TensorProduct.ext' fun v w ↦ (hgE_tmul v w).symm :
        (TensorProduct.congr (LinearEquiv.refl E V) hEquiv).toLinearMap = gE.toLinearMap) x⟩
  · have _ := not_nontrivial_iff_subsingleton.mp hntV
    exact subsingleton_centralizer_eq_range (fun v _ ↦ by rw [Subsingleton.elim v 0]; simp) _ _

/-- **Mutual centralizer theorem (right-to-left)**: in `Sp(V ⊗_E W, ω)`, the centralizer of
`U(W, hW)` equals the embedded image of `U(V, hV)`. -/
theorem centralizer_rightDualEmbed_eq_leftDualEmbed [FiniteDimensional E W]
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) (hV : V →ₗ⋆[E] V →ₗ[E] E)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} {ε : E} (hhW : ∀ x y : W, star (hW x y) = ε * hW y x)
    (hε : star ε * ε = 1) (hndW : hW.Nondegenerate) :
    Subgroup.centralizer (Set.range (rightDualEmbed Q.tr Q.star_algebraMap hV hW)) =
      (leftDualEmbed Q.tr Q.star_algebraMap hV hW).range := by
  let _ : Module F W := Module.compHom W (algebraMap F E)
  have _ : IsScalarTower F E W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let swE : (V ⊗[E] W) ≃ₗ[E] (W ⊗[E] V) := TensorProduct.comm E V W
  let sw : (V ⊗[E] W) ≃ₗ[F] (W ⊗[E] V) := swE.restrictScalars F
  have hsw_sesq : ∀ x y : V ⊗[E] W,
      tensorSesqForm hW hV (swE x) (swE y) = tensorSesqForm hV hW x y := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul v₁ w₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul v₂ w₂ => simp [swE, mul_comm]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  let conj : sympIsometrySubgroup (traceSympForm Q.tr Q.star_algebraMap hV hW) →*
      sympIsometrySubgroup (traceSympForm Q.tr Q.star_algebraMap hW hV) :=
    { toFun := fun g ↦ ⟨sw.symm.trans (g.1.trans sw), fun x y ↦ by
        have h := g.2 (sw.symm x) (sw.symm y)
        change Q.tr (tensorSesqForm hW hV (swE (g.1 (swE.symm x))) (swE (g.1 (swE.symm y)))) =
          Q.tr (tensorSesqForm hW hV x y)
        rw [hsw_sesq, show Q.tr (tensorSesqForm hV hW (g.1 (swE.symm x)) (g.1 (swE.symm y))) =
            Q.tr (tensorSesqForm hV hW (swE.symm x) (swE.symm y)) from h,
          ← hsw_sesq (swE.symm x) (swE.symm y), swE.apply_symm_apply, swE.apply_symm_apply]⟩
      map_one' := Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp }
  have hconj_inj : Function.Injective conj := fun g₁ g₂ hEq ↦ Subtype.ext <| LinearEquiv.ext fun x ↦
    sw.injective <| by simpa [conj] using congrArg (fun k ↦ k.1 (sw x)) hEq
  have hconj_right : ∀ u : hW.unitaryIsometrySubgroup,
      conj (rightDualEmbed Q.tr Q.star_algebraMap hV hW u) =
        leftDualEmbed Q.tr Q.star_algebraMap hW hV u := fun u ↦
    Subtype.ext <| LinearEquiv.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ rfl :
      swE.toLinearMap ∘ₗ (TensorProduct.congr (LinearEquiv.refl E V) u.1).toLinearMap ∘ₗ
        swE.symm.toLinearMap = (TensorProduct.congr u.1 (LinearEquiv.refl E V)).toLinearMap) x
  have hconj_left : ∀ u : hV.unitaryIsometrySubgroup,
      conj (leftDualEmbed Q.tr Q.star_algebraMap hV hW u) =
        rightDualEmbed Q.tr Q.star_algebraMap hW hV u := fun u ↦
    Subtype.ext <| LinearEquiv.ext fun x ↦ LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ rfl :
      swE.toLinearMap ∘ₗ (TensorProduct.congr u.1 (LinearEquiv.refl E W)).toLinearMap ∘ₗ
        swE.symm.toLinearMap = (TensorProduct.congr (LinearEquiv.refl E W) u.1).toLinearMap) x
  have hmain := centralizer_leftDualEmbed_eq_rightDualEmbed Q h2 hhW hε hndW hV
  ext g
  refine ⟨fun hg ↦ ?_, fun ⟨u, hu⟩ _ ⟨v, hv⟩ ↦
    hu ▸ hv ▸ (commute_leftDualEmbed_rightDualEmbed Q.tr Q.star_algebraMap hV hW u v).symm.eq⟩
  have hcg : conj g ∈ Subgroup.centralizer
      (Set.range (leftDualEmbed Q.tr Q.star_algebraMap hW hV)) := by
    rintro _ ⟨u, rfl⟩; rw [← hconj_right u, ← map_mul, ← map_mul, hg _ ⟨u, rfl⟩]
  rw [hmain] at hcg; obtain ⟨u, hu⟩ := hcg
  exact ⟨u, hconj_inj ((hconj_left u).trans hu)⟩

end MutualCentralizer

/-! ### 5. Compatibility of Complete Polarizations and Doubled-Space Specialization -/

section SympLagrangianDefs

variable {F M : Type*} [CommSemiring F] [AddCommMonoid M] [Module F M]

/-- A submodule `L ≤ M` is a **symplectic Lagrangian** for `ω` if `L = L.orthogonalBilin ω`. -/
@[expose]
def IsSympLagrangian (ω : LinearMap.BilinForm F M) (L : Submodule F M) : Prop :=
  L = L.orthogonalBilin ω

/-- Characterization of `IsSympLagrangian` as isotropy plus `L⊥ ≤ L`. -/
theorem isSympLagrangian_iff {ω : LinearMap.BilinForm F M} {L : Submodule F M} :
    IsSympLagrangian ω L ↔ L.IsIsotropic ω ∧ L.orthogonalBilin ω ≤ L := by
  rw [IsSympLagrangian, Submodule.isIsotropic_iff]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩

theorem IsSympLagrangian.orthogonalBilin_eq {ω : LinearMap.BilinForm F M} {L : Submodule F M}
    (hL : IsSympLagrangian ω L) : L.orthogonalBilin ω = L := hL.symm

theorem IsSympLagrangian.isIsotropic {ω : LinearMap.BilinForm F M} {L : Submodule F M}
    (hL : IsSympLagrangian ω L) : L.IsIsotropic ω := (isSympLagrangian_iff.mp hL).1

/-- A **complete symplectic polarization** of `(M, ω)`: complementary Lagrangians `lagr₁, lagr₂`. -/
@[ext]
structure SympPolarization (ω : LinearMap.BilinForm F M) where
  /-- The first Lagrangian submodule. -/
  lagr₁ : Submodule F M
  /-- The second (complementary) Lagrangian submodule. -/
  lagr₂ : Submodule F M
  /-- `lagr₁` is symplectic Lagrangian for `ω`. -/
  isLagr₁ : IsSympLagrangian ω lagr₁
  /-- `lagr₂` is symplectic Lagrangian for `ω`. -/
  isLagr₂ : IsSympLagrangian ω lagr₂
  /-- `lagr₁` and `lagr₂` are complementary in `M`. -/
  isCompl : IsCompl lagr₁ lagr₂

end SympLagrangianDefs

section TensorSubmoduleBasic

variable {E W : Type*} [CommRing E] [AddCommGroup W] [Module E W]

/-- The `E`-submodule `V ⊗_E X ≤ V ⊗[E] W` given by the image of `id_V ⊗ X.subtype`. -/
@[expose]
def tensorRightSubmodule (V : Type*) [AddCommMonoid V] [Module E V] (X : Submodule E W) :
    Submodule E (V ⊗[E] W) :=
  LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[E] V) X.subtype)

/-- The `F`-submodule `V ⊗_E X ≤ V ⊗[E] W` obtained by restricting scalars to `F`. -/
@[expose]
def tensorRightSubmoduleF (F V : Type*) [CommRing F] [Algebra F E] [AddCommGroup V]
    [Module F V] [Module E V] [IsScalarTower F E V] (X : Submodule E W) :
    Submodule F (V ⊗[E] W) := (tensorRightSubmodule V X).restrictScalars F

variable {F V : Type*} [CommRing F] [Algebra F E] [AddCommGroup V] [Module F V] [Module E V]
  [IsScalarTower F E V]

/-- Pure tensors `v ⊗ₜ w` with `w ∈ X` belong to `tensorRightSubmodule V X`. -/
theorem tmul_mem_tensorRightSubmodule {X : Submodule E W} (v : V) {w : W} (hw : w ∈ X) :
    v ⊗ₜ[E] w ∈ tensorRightSubmodule V X := ⟨v ⊗ₜ[E] ⟨w, hw⟩, rfl⟩

/-- Pure tensors `v ⊗ₜ w` with `w ∈ X` belong to `tensorRightSubmoduleF F V X`. -/
theorem tmul_mem_tensorRightSubmoduleF {X : Submodule E W} (v : V) {w : W} (hw : w ∈ X) :
    v ⊗ₜ[E] w ∈ tensorRightSubmoduleF F V X := tmul_mem_tensorRightSubmodule v hw

/-- Complementary `E`-submodules `X, Y ≤ W` induce complementary `E`-submodules in `V ⊗[E] W`. -/
theorem isCompl_tensorRightSubmodule {X Y : Submodule E W} (hXY : IsCompl X Y) :
    IsCompl (tensorRightSubmodule V X) (tensorRightSubmodule V Y) := by
  let pX := X.projectionOnto Y hXY; let pY := Y.projectionOnto X hXY.symm
  let PX : (V ⊗[E] W) →ₗ[E] (V ⊗[E] W) := TensorProduct.map LinearMap.id (X.subtype.comp pX)
  let PY : (V ⊗[E] W) →ₗ[E] (V ⊗[E] W) := TensorProduct.map LinearMap.id (Y.subtype.comp pY)
  have hP_sum : PX + PY = LinearMap.id := TensorProduct.ext' fun v w ↦ by
    have hw : w ∈ X ⊔ Y := by rw [hXY.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    change v ⊗ₜ[E] (pX (x + y) : W) + v ⊗ₜ[E] (pY (x + y) : W) = v ⊗ₜ[E] (x + y)
    rw [← TensorProduct.tmul_add, map_add, map_add,
      show pX x = ⟨x, hx⟩ from Submodule.projectionOnto_apply_left hXY ⟨x, hx⟩,
      show pX y = 0 from Submodule.projectionOnto_apply_right hXY ⟨y, hy⟩,
      show pY x = 0 from Submodule.projectionOnto_apply_right hXY.symm ⟨x, hx⟩,
      show pY y = ⟨y, hy⟩ from Submodule.projectionOnto_apply_left hXY.symm ⟨y, hy⟩,
      add_zero, zero_add]
  have hPX_X : PX ∘ₗ TensorProduct.map LinearMap.id X.subtype =
      TensorProduct.map LinearMap.id X.subtype := TensorProduct.ext' fun v x ↦ by
    change v ⊗ₜ[E] (pX (x : W) : W) = v ⊗ₜ[E] (x : W); rw [Submodule.projectionOnto_apply_left hXY]
  have hPX_Y : PX ∘ₗ TensorProduct.map LinearMap.id Y.subtype = 0 := TensorProduct.ext' fun v y ↦ by
    change v ⊗ₜ[E] (pX (y : W) : W) = 0
    rw [Submodule.projectionOnto_apply_right hXY, ZeroMemClass.coe_zero, TensorProduct.tmul_zero]
  refine IsCompl.of_eq (eq_bot_iff.mpr fun z ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩ ↦ ?_)
    (eq_top_iff.mpr fun z _ ↦ ?_)
  · rw [Submodule.mem_bot, ← hux, ← LinearMap.congr_fun hPX_X ux, LinearMap.comp_apply,
      hux, ← huy, ← LinearMap.comp_apply, hPX_Y, LinearMap.zero_apply]
  · rw [← LinearMap.id_apply (R := E) z, ← hP_sum, LinearMap.add_apply]
    exact Submodule.add_mem_sup
      ⟨TensorProduct.map LinearMap.id pX z, by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]⟩
      ⟨TensorProduct.map LinearMap.id pY z, by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]⟩

/-- Complementary `E`-submodules `X, Y ≤ W` induce complementary `F`-submodules in `V ⊗[E] W`. -/
theorem isCompl_tensorRightSubmoduleF {X Y : Submodule E W} (hXY : IsCompl X Y) :
    IsCompl (tensorRightSubmoduleF F V X) (tensorRightSubmoduleF F V Y) := by
  have hc := isCompl_tensorRightSubmodule (V := V) hXY
  refine IsCompl.of_eq (eq_bot_iff.mpr fun z ⟨hzX, hzY⟩ ↦ ?_) (eq_top_iff.mpr fun z _ ↦ ?_)
  · have hmem : z ∈ tensorRightSubmodule V X ⊓ tensorRightSubmodule V Y := ⟨hzX, hzY⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hmem; rw [Submodule.mem_bot]; exact hmem
  · have hz : z ∈ tensorRightSubmodule V X ⊔ tensorRightSubmodule V Y := by
      rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz; exact Submodule.add_mem_sup ha hb

end TensorSubmoduleBasic

section TensorPolarizationStab

variable {F E V W : Type*} [CommRing F] [CommRing E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]

private lemma map_congr_tensorRightSubmoduleF (X : Submodule E W) (kV : V ≃ₗ[E] V) (kW : W ≃ₗ[E] W)
    (hX : X.map kW.toLinearMap = X) :
    (tensorRightSubmoduleF F V X).map
        ((TensorProduct.congr kV kW).restrictScalars F).toLinearMap =
      tensorRightSubmoduleF F V X := by
  have hmem : ∀ w ∈ X, kW w ∈ X := fun _ hw ↦ hX ▸ Submodule.mem_map_of_mem hw
  have hmem_inv : ∀ w ∈ X, kW.symm w ∈ X := fun w hw ↦ by
    rw [← hX] at hw; obtain ⟨u, hu, huEq⟩ := Submodule.mem_map.mp hw
    rwa [kW.symm_apply_eq.mpr huEq.symm]
  have hle : ∀ (aV : V ≃ₗ[E] V) (aW : W ≃ₗ[E] W), (∀ w ∈ X, aW w ∈ X) →
      ∀ z ∈ tensorRightSubmoduleF F V X,
        TensorProduct.congr aV aW z ∈ tensorRightSubmoduleF F V X := by
    rintro aV aW haW _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | tmul v x => exact tmul_mem_tensorRightSubmoduleF (aV v) (haW x.1 x.2)
    | add _ _ ih₁ ih₂ => rw [map_add, map_add]; exact (tensorRightSubmoduleF F V X).add_mem ih₁ ih₂
  refine le_antisymm (fun _ ⟨z, hz, hzEq⟩ ↦ hzEq ▸ hle kV kW hmem z hz) fun z hz ↦
    ⟨(TensorProduct.congr kV.symm kW.symm) z, hle kV.symm kW.symm hmem_inv z hz,
      LinearMap.congr_fun (TensorProduct.ext' fun v w ↦ by simp :
        (TensorProduct.congr kV kW).toLinearMap ∘ₗ
          (TensorProduct.congr kV.symm kW.symm).toLinearMap = LinearMap.id) z⟩

variable [StarRing E] (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
  (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)

/-- Every `g ∈ U(V, hV)` (embedded via `leftDualEmbed`) stabilizes `V ⊗_E X`. -/
theorem map_leftDualEmbed_tensorRightSubmoduleF (X : Submodule E W)
    (g : hV.unitaryIsometrySubgroup) :
    (tensorRightSubmoduleF F V X).map (leftDualEmbed tr hstar hV hW g).1.toLinearMap =
      tensorRightSubmoduleF F V X :=
  map_congr_tensorRightSubmoduleF X g.1 (LinearEquiv.refl E W) (Submodule.map_id X)

/-- If `h ∈ U(W, hW)` stabilizes `X ≤ W`, then `rightDualEmbed h` stabilizes `V ⊗_E X`. -/
theorem map_rightDualEmbed_tensorRightSubmoduleF {X : Submodule E W}
    {h : hW.unitaryIsometrySubgroup} (hX : X.map h.1.toLinearMap = X) :
    (tensorRightSubmoduleF F V X).map (rightDualEmbed tr hstar hV hW h).1.toLinearMap =
      tensorRightSubmoduleF F V X :=
  map_congr_tensorRightSubmoduleF X (LinearEquiv.refl E V) h.1 hX

/-- `leftDualEmbed` stabilizes the diagonal Lagrangian `V ⊗_E W^Δ` in the doubled space. -/
theorem map_leftDualEmbed_doubledDiagLagr (g : hV.unitaryIsometrySubgroup) :
    (tensorRightSubmoduleF F V (DoubledUnitary.diagSubmodule E W)).map
        (leftDualEmbed tr hstar hV (DoubledUnitary.doubledForm hW) g).1.toLinearMap =
      tensorRightSubmoduleF F V (DoubledUnitary.diagSubmodule E W) :=
  map_leftDualEmbed_tensorRightSubmoduleF tr hstar hV (DoubledUnitary.doubledForm hW) _ g

/-- `leftDualEmbed` stabilizes the anti-diagonal Lagrangian `V ⊗_E W^∇` in the doubled space. -/
theorem map_leftDualEmbed_doubledAntiDiagLagr (g : hV.unitaryIsometrySubgroup) :
    (tensorRightSubmoduleF F V (DoubledUnitary.antiDiagSubmodule E W)).map
        (leftDualEmbed tr hstar hV (DoubledUnitary.doubledForm hW) g).1.toLinearMap =
      tensorRightSubmoduleF F V (DoubledUnitary.antiDiagSubmodule E W) :=
  map_leftDualEmbed_tensorRightSubmoduleF tr hstar hV (DoubledUnitary.doubledForm hW) _ g

/-- The diagonal unitary embedding `diagUnitaryEmbed hW h` stabilizes `V ⊗_E W^Δ`. -/
theorem map_rightDualEmbed_diagUnitaryEmbed_doubledDiagLagr (hsepW : hW.SeparatingRight)
    (h : hW.unitaryIsometrySubgroup) :
    (tensorRightSubmoduleF F V (DoubledUnitary.diagSubmodule E W)).map
        (rightDualEmbed tr hstar hV (DoubledUnitary.doubledForm hW)
          (DoubledUnitary.diagUnitaryEmbed hW h)).1.toLinearMap =
      tensorRightSubmoduleF F V (DoubledUnitary.diagSubmodule E W) :=
  map_rightDualEmbed_tensorRightSubmoduleF tr hstar hV (DoubledUnitary.doubledForm hW)
    (congrArg DoubledUnitary.LagrSubmodule.toSubmodule
      ((DoubledUnitary.doubledIsometryEmbed_smul_diagLagr_eq_self_iff hW hsepW h h).mpr rfl))

/-- The diagonal unitary embedding `diagUnitaryEmbed hW h` stabilizes `V ⊗_E W^∇`. -/
theorem map_rightDualEmbed_diagUnitaryEmbed_doubledAntiDiagLagr (hsepW : hW.SeparatingRight)
    (h : hW.unitaryIsometrySubgroup) :
    (tensorRightSubmoduleF F V (DoubledUnitary.antiDiagSubmodule E W)).map
        (rightDualEmbed tr hstar hV (DoubledUnitary.doubledForm hW)
          (DoubledUnitary.diagUnitaryEmbed hW h)).1.toLinearMap =
      tensorRightSubmoduleF F V (DoubledUnitary.antiDiagSubmodule E W) :=
  map_rightDualEmbed_tensorRightSubmoduleF tr hstar hV (DoubledUnitary.doubledForm hW)
    (congrArg DoubledUnitary.LagrSubmodule.toSubmodule
      ((DoubledUnitary.doubledIsometryEmbed_smul_antiDiagLagr_eq_self_iff hW hsepW h h).mpr rfl))

end TensorPolarizationStab

section TensorPolarizationField

variable {F E V W : Type*} [CommRing F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]
  {tr : E →ₗ[F] F} {hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a}
  {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}

private lemma orthogonalBilin_tensorRightSubmoduleF_le_of_basis {ιV ιW : Type*}
    (bV : Module.Basis ιV E V) (bW : Module.Basis ιW E W) (hsepV : hV.SeparatingRight)
    (htr : ∀ z : E, (∀ a : E, tr (a * z) = 0) → z = 0) {X : Submodule E W}
    (hX : DoubledUnitary.IsSesqLagrangian hW X) :
    (tensorRightSubmoduleF F V X).orthogonalBilin (traceSympForm tr hstar hV hW) ≤
      tensorRightSubmoduleF F V X := fun z hz ↦ by
  have hH0 : ∀ (v : V) (w : W), w ∈ X → tensorSesqForm hV hW (v ⊗ₜ[E] w) z = 0 :=
    fun v w hw ↦ htr _ fun a ↦ by
      have ha := hz (star a • (v ⊗ₜ[E] w))
        ((tensorRightSubmodule V X).smul_mem (star a) (tmul_mem_tensorRightSubmodule v hw))
      rwa [traceSympForm_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
        star_star, smul_eq_mul] at ha
  obtain ⟨sV, sW, c, hz_eq⟩ := tmul_decomp_of_basis bV bW z
  let wVec : ιV → W := fun i ↦ ∑ j ∈ sW, c i j • bW j
  have hz_eq' : z = ∑ i ∈ sV, bV i ⊗ₜ[E] wVec i := hz_eq.trans <|
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [wVec, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  rw [hz_eq']
  refine Submodule.sum_mem _ fun i hi ↦ tmul_mem_tensorRightSubmoduleF (bV i) ?_
  rw [← hX.orthogonalBilin_eq, Submodule.mem_orthogonalBilin]; intro w hw
  let u : V := ∑ i' ∈ sV, hW w (wVec i') • bV i'
  exact basis_sum_coeff_eq_zero bV (hsepV u fun v ↦ by
    have hv := hH0 v w hw; rw [hz_eq'] at hv
    simp only [map_sum, tensorSesqForm_tmul] at hv; simp only [u, map_sum, map_smul, smul_eq_mul]
    rw [← hv]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) hi

/-- **Symplectic Lagrangian transfer**: if `X ≤ W` is a sesquilinear Lagrangian for `hW`, then
`V ⊗_E X` is a symplectic Lagrangian for `traceSympForm tr hstar hV hW`. -/
theorem isSympLagrangian_tensorRightSubmoduleF (hsepV : hV.SeparatingRight)
    (htr : ∀ z : E, (∀ a : E, tr (a * z) = 0) → z = 0) {X : Submodule E W}
    (hX : DoubledUnitary.IsSesqLagrangian hW X) :
    IsSympLagrangian (traceSympForm tr hstar hV hW) (tensorRightSubmoduleF F V X) := by
  rw [isSympLagrangian_iff]
  refine ⟨?_, orthogonalBilin_tensorRightSubmoduleF_le_of_basis
    (Module.Basis.ofVectorSpace E V) (Module.Basis.ofVectorSpace E W) hsepV htr hX⟩
  rw [Submodule.isIsotropic_iff]; rintro _ ⟨u, rfl⟩ _ ⟨t, rfl⟩
  suffices h0 : tensorSesqForm hV hW (TensorProduct.map LinearMap.id X.subtype t)
      (TensorProduct.map LinearMap.id X.subtype u) = 0 by
    change tr _ = 0; rw [h0, map_zero]
  induction t using TensorProduct.inductionOn with
  | tmul v₁ x₁ =>
    induction u using TensorProduct.inductionOn with
    | tmul v₂ x₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype,
        tensorSesqForm_tmul,
        Submodule.mem_orthogonalBilin.mp (hX.isIsotropic x₂.2) (x₁ : W) x₁.2, mul_zero]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]

/-- **Complete polarization compatibility**: a complete sesquilinear polarization `W = X ⊕ Y`
induces a complete symplectic polarization `V ⊗_E W = (V ⊗_E X) ⊕ (V ⊗_E Y)`. -/
def tensorSympPolarization (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) (hsepV : hV.SeparatingRight)
    (htr : ∀ z : E, (∀ a : E, tr (a * z) = 0) → z = 0) {X Y : Submodule E W} (hXY : IsCompl X Y)
    (hX : DoubledUnitary.IsSesqLagrangian hW X) (hY : DoubledUnitary.IsSesqLagrangian hW Y) :
    SympPolarization (traceSympForm tr hstar hV hW) where
  lagr₁ := tensorRightSubmoduleF F V X
  lagr₂ := tensorRightSubmoduleF F V Y
  isLagr₁ := isSympLagrangian_tensorRightSubmoduleF hsepV htr hX
  isLagr₂ := isSympLagrangian_tensorRightSubmoduleF hsepV htr hY
  isCompl := isCompl_tensorRightSubmoduleF hXY

/-- **Doubled-space polarization specialization**: on `V ⊗_E (W × W)` with `doubledForm hW`,
`DoubledUnitary.diagLagr` and `DoubledUnitary.antiDiagLagr` induce a complete symplectic
polarization `V ⊗_E W^Δ ⊕ V ⊗_E W^∇`. -/
def doubledTensorSympPolarization [Invertible (2 : E)] (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) (hsepV : hV.SeparatingRight)
    (hsepW : hW.SeparatingRight) (htr : ∀ z : E, (∀ a : E, tr (a * z) = 0) → z = 0) :
    SympPolarization (traceSympForm tr hstar hV (DoubledUnitary.doubledForm hW)) :=
  tensorSympPolarization tr hstar hV (DoubledUnitary.doubledForm hW) hsepV htr
    (DoubledUnitary.isCompl_diagSubmodule_antiDiagSubmodule (E := E) (W := W))
    (DoubledUnitary.diagLagr hW hsepW).isSesqLagrangian
    (DoubledUnitary.antiDiagLagr hW hsepW).isSesqLagrangian

end TensorPolarizationField

/-! ### 6. Concrete Non-Vacuity Instantiations (`𝔽_9/𝔽_3` and `ℂ/ℝ`) -/

section ConcreteNonVacuity

private def StdDualPairNonVacuity {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    (Q : QuadraticStarExtension F E) : Prop :=
  let hV := DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
  let hW := Q.delta • hV
  (traceSympForm Q.tr Q.star_algebraMap hV hW).IsAlt ∧
    (traceSympForm Q.tr Q.star_algebraMap hV hW).Nondegenerate ∧
    Function.Injective (leftDualEmbed Q.tr Q.star_algebraMap hV hW) ∧
    Function.Injective (rightDualEmbed Q.tr Q.star_algebraMap hV hW) ∧
    Subgroup.centralizer (Set.range (leftDualEmbed Q.tr Q.star_algebraMap hV hW)) =
      (rightDualEmbed Q.tr Q.star_algebraMap hV hW).range ∧
    Subgroup.centralizer (Set.range (rightDualEmbed Q.tr Q.star_algebraMap hV hW)) =
      (leftDualEmbed Q.tr Q.star_algebraMap hV hW).range ∧
    Nonempty (SympPolarization
      (traceSympForm Q.tr Q.star_algebraMap hV (DoubledUnitary.doubledForm hW)))

private lemma stdDualPairNonVacuity_of_two_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) : StdDualPairNonVacuity Q := by
  dsimp only [StdDualPairNonVacuity]
  let hV := DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
  let hW := Q.delta • hV
  have hhV : ∀ x y : Fin 2 → E, star (hV x y) = (1 : E) * hV y x :=
    (DoubledUnitary.epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E) star_involutive
      (1 : Matrix (Fin 2) (Fin 2) E) (1 : E)).mpr (by simp)
  have hhW : ∀ x y : Fin 2 → E, star (hW x y) = (-1 : E) * hW y x := fun x y ↦ by
    change star (Q.delta * hV x y) = (-1 : E) * (Q.delta * hV y x)
    rw [star_mul, Q.star_delta, hhV x y]; ring
  have hndV : hV.Nondegenerate := (DoubledUnitary.nondegenerate_matrixSesqForm_iff 1).mpr isUnit_one
  have hndW : hW.Nondegenerate :=
    (LinearMap.nondegenerate_smul_unit_iff hV (Units.mk0 Q.delta Q.delta_ne_zero)).mpr hndV
  have htr : ∀ z : E, (∀ a : E, Q.tr (a * z) = 0) → z = 0 :=
    fun _ ↦ Q.eq_zero_of_forall_tr_mul_eq_zero h2
  let _ : Invertible (2 : E) := invertibleOfNonzero fun h20 ↦
    h2 ((algebraMap F E).injective (by rw [map_ofNat, map_zero, h20]))
  exact ⟨isAlt_traceSympForm (isSkewHermitian_tensorSesqForm hhV hhW (mul_one (1 : E)))
      (fun _ hz ↦ Q.tr_eq_zero_of_star_eq_neg hz),
    nondegenerate_traceSympForm hndV hndW htr,
    leftDualEmbed_injective Q.tr Q.star_algebraMap hV hW,
    rightDualEmbed_injective Q.tr Q.star_algebraMap hV hW,
    centralizer_leftDualEmbed_eq_rightDualEmbed Q h2 hhV (by simp : star (1 : E) * 1 = 1) hndV hW,
    centralizer_rightDualEmbed_eq_leftDualEmbed Q h2 hV hhW
      (by simp : star (-1 : E) * (-1) = 1) hndW,
    ⟨doubledTensorSympPolarization Q.tr Q.star_algebraMap hV hW hndV.2 hndW.2 htr⟩⟩

private theorem finiteField_dualPair_nonvacuity :
    ∃ (inst : Fact (¬ IsSquare (-1 : ZMod 3))),
      let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := inst
      StdDualPairNonVacuity (quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)) :=
  ⟨⟨by decide⟩, by
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨by decide⟩
    exact stdDualPairNonVacuity_of_two_ne_zero
      (quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)) (by decide)⟩

private theorem complex_dualPair_nonvacuity :
    StdDualPairNonVacuity quadraticStarExtensionComplex :=
  stdDualPairNonVacuity_of_two_ne_zero quadraticStarExtensionComplex two_ne_zero

end ConcreteNonVacuity

end UnitaryDualPairWeil

end PaperLib
