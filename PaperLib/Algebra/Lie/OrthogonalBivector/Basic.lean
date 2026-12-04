/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.SkewAdjoint

/-!
# Orthogonal Bivectors, Simplicity of `𝔰𝔬(V, B)`, and Rank-One Parabolic Dichotomy

Decomposable bivector endomorphisms `v ∧_B w` in `skewAdjointLieSubalgebra B` (`𝔰𝔬(M, B)`),
commutator formula, nilpotency, orthogonal-basis expansion, module irreducibility, simplicity of
`𝔰𝔬(V, B)` (`dim V ≥ 5`, with `𝔰𝔬₄(ℚ)` non-simplicity witness), and horospherical/Eichler/parabolic
subalgebras with the rank-one parabolic dichotomy.

## Main declarations

* `PaperLib.LinearMap.BilinForm.bivectorEnd`, `PaperLib.LinearMap.BilinForm.bivectorLie`,
  `PaperLib.LinearMap.BilinForm.bivectorLieLinear`: decomposable bivectors and Lie realization.
* `PaperLib.LinearMap.BilinForm.lie_bivectorLie`, `PaperLib.LinearMap.BilinForm.bivectorLie_lie`:
  derivation and four-term commutator formula.
* `PaperLib.LinearMap.BilinForm.bivectorEnd_sq_apply`,
  `PaperLib.LinearMap.BilinForm.bivectorEnd_sq_eq_zero`,
  `PaperLib.LinearMap.BilinForm.bivectorEnd_cubed_eq_zero`: square and cube nilpotency.
* `PaperLib.LinearMap.BilinForm.eq_sum_bivectorLie_of_iIsOrtho`,
  `PaperLib.LinearMap.BilinForm.span_bivectorLie_eq_top`: orthogonal-basis expansion and spanning.
* `PaperLib.LinearMap.BilinForm.isIrreducible_of_skewAdjointLieSubalgebra`,
  `PaperLib.LinearMap.BilinForm.isSimple_skewAdjointLieSubalgebra`: irreducibility
  (`dim V = 1` or `≥ 3`) and simplicity (`dim V ≥ 5`, with `𝔰𝔬₅(ℚ)` and `𝔰𝔬₄(ℚ)` witnesses).
* `PaperLib.LinearMap.BilinForm.isotropicHorospherical`,
  `PaperLib.LinearMap.BilinForm.eichlerRadical`,
  `PaperLib.LinearMap.BilinForm.isotropicParabolic`: horospherical, Eichler, and parabolic
  subalgebras.
* `PaperLib.LinearMap.BilinForm.mem_span_singleton_of_forall_isotropicHorospherical_mem_span`,
  `PaperLib.LinearMap.BilinForm.eq_top_or_le_isotropicParabolic_of_anisotropic_orthogonal`,
  `PaperLib.LinearMap.BilinForm.isCoatom_isotropicParabolic`: unique invariant line, rank-one
  dichotomy, and parabolic maximality.

## References

* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer-Verlag, New York, 1972, DOI `10.1007/978-1-4612-6398-2`.
* Martin Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften **63**, Springer-Verlag, Berlin, 1974, DOI `10.1007/978-3-642-80764-0`.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics **67**,
  American Mathematical Society, 2004, DOI `10.1090/gsm/067`.
-/

public section

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm (mem_orthogonal_iff isSymm_iff exists_orthogonal_basis
  orthogonal_span_singleton_eq_toLin_ker orthogonal)
open Module

section Bivector

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The decomposable bivector endomorphism `x ↦ B x w • v - B x v • w`. -/
def bivectorEnd (B : BilinForm R M) (v w : M) : Module.End R M :=
  (B.flip w).smulRight v - (B.flip v).smulRight w

theorem bivectorEnd_def (B : BilinForm R M) (v w : M) :
    bivectorEnd B v w = (B.flip w).smulRight v - (B.flip v).smulRight w := by rfl

@[simp, grind =] theorem bivectorEnd_apply (B : BilinForm R M) (v w x : M) :
    bivectorEnd B v w x = B x w • v - B x v • w := by rfl

@[simp] theorem bivectorEnd_self (B : BilinForm R M) (v : M) : bivectorEnd B v v = 0 :=
  sub_self _

theorem bivectorEnd_swap (B : BilinForm R M) (v w : M) :
    bivectorEnd B w v = -bivectorEnd B v w := (neg_sub _ _).symm

@[simp] theorem bivectorEnd_zero_left (B : BilinForm R M) (w : M) : bivectorEnd B 0 w = 0 := by
  ext x; simp

@[simp] theorem bivectorEnd_zero_right (B : BilinForm R M) (v : M) : bivectorEnd B v 0 = 0 := by
  ext x; simp

@[simp] theorem bivectorEnd_neg_left (B : BilinForm R M) (v w : M) :
    bivectorEnd B (-v) w = -bivectorEnd B v w := by
  ext x; simp [sub_eq_add_neg, add_comm]

@[simp] theorem bivectorEnd_neg_right (B : BilinForm R M) (v w : M) :
    bivectorEnd B v (-w) = -bivectorEnd B v w := by
  ext x; simp [sub_eq_add_neg, add_comm]

theorem bivectorEnd_add_left (B : BilinForm R M) (v₁ v₂ w : M) :
    bivectorEnd B (v₁ + v₂) w = bivectorEnd B v₁ w + bivectorEnd B v₂ w := by
  ext x; simp only [bivectorEnd_apply, map_add, LinearMap.add_apply, smul_add, add_smul]; abel

theorem bivectorEnd_add_right (B : BilinForm R M) (v w₁ w₂ : M) :
    bivectorEnd B v (w₁ + w₂) = bivectorEnd B v w₁ + bivectorEnd B v w₂ := by
  ext x; simp only [bivectorEnd_apply, map_add, LinearMap.add_apply, smul_add, add_smul]; abel

theorem bivectorEnd_sub_left (B : BilinForm R M) (v₁ v₂ w : M) :
    bivectorEnd B (v₁ - v₂) w = bivectorEnd B v₁ w - bivectorEnd B v₂ w := by
  rw [sub_eq_add_neg, bivectorEnd_add_left, bivectorEnd_neg_left, ← sub_eq_add_neg]

theorem bivectorEnd_sub_right (B : BilinForm R M) (v w₁ w₂ : M) :
    bivectorEnd B v (w₁ - w₂) = bivectorEnd B v w₁ - bivectorEnd B v w₂ := by
  rw [sub_eq_add_neg, bivectorEnd_add_right, bivectorEnd_neg_right, ← sub_eq_add_neg]

theorem bivectorEnd_smul_left (B : BilinForm R M) (r : R) (v w : M) :
    bivectorEnd B (r • v) w = r • bivectorEnd B v w := by
  ext x; simp only [bivectorEnd_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub,
    smul_comm r, mul_smul]

theorem bivectorEnd_smul_right (B : BilinForm R M) (r : R) (v w : M) :
    bivectorEnd B v (r • w) = r • bivectorEnd B v w := by
  ext x; simp only [bivectorEnd_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub,
    smul_comm r, mul_smul]

/-- For symmetric `B`, `bivectorEnd B v w` is skew-adjoint for `B`. -/
theorem bivectorEnd_mem_skewAdjointSubmodule {B : BilinForm R M} (hB : B.IsSymm) (v w : M) :
    bivectorEnd B v w ∈ B.skewAdjointSubmodule := by
  rw [LinearMap.mem_skewAdjointSubmodule]; intro x y
  simp only [Pi.neg_apply, bivectorEnd_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, map_neg, hB.eq v y, hB.eq w y, hB.eq x w, hB.eq x v]
  ring

/-- A decomposable bivector `v ∧_B w` realized inside `skewAdjointLieSubalgebra B`. -/
def bivectorLie (B : BilinForm R M) (hB : B.IsSymm) (v w : M) : skewAdjointLieSubalgebra B :=
  ⟨bivectorEnd B v w, bivectorEnd_mem_skewAdjointSubmodule hB v w⟩

theorem bivectorLie_def (B : BilinForm R M) (hB : B.IsSymm) (v w : M) :
    bivectorLie B hB v w = ⟨bivectorEnd B v w, bivectorEnd_mem_skewAdjointSubmodule hB v w⟩ := by
  rfl

@[simp, grind =] theorem coe_bivectorLie (B : BilinForm R M) (hB : B.IsSymm) (v w : M) :
    ((bivectorLie B hB v w : skewAdjointLieSubalgebra B) : Module.End R M) =
      bivectorEnd B v w := by rfl

theorem bivectorLie_apply (B : BilinForm R M) (hB : B.IsSymm) (v w x : M) :
    (bivectorLie B hB v w : Module.End R M) x = B x w • v - B x v • w := by rfl

@[simp] theorem bivectorLie_self (B : BilinForm R M) (hB : B.IsSymm) (v : M) :
    bivectorLie B hB v v = 0 := Subtype.ext (bivectorEnd_self B v)

theorem bivectorLie_swap (B : BilinForm R M) (hB : B.IsSymm) (v w : M) :
    bivectorLie B hB w v = -bivectorLie B hB v w := Subtype.ext (bivectorEnd_swap B v w)

@[simp] theorem bivectorLie_zero_left (B : BilinForm R M) (hB : B.IsSymm) (w : M) :
    bivectorLie B hB 0 w = 0 := Subtype.ext (bivectorEnd_zero_left B w)

@[simp] theorem bivectorLie_zero_right (B : BilinForm R M) (hB : B.IsSymm) (v : M) :
    bivectorLie B hB v 0 = 0 := Subtype.ext (bivectorEnd_zero_right B v)

@[simp] theorem bivectorLie_neg_left (B : BilinForm R M) (hB : B.IsSymm) (v w : M) :
    bivectorLie B hB (-v) w = -bivectorLie B hB v w := Subtype.ext (bivectorEnd_neg_left B v w)

@[simp] theorem bivectorLie_neg_right (B : BilinForm R M) (hB : B.IsSymm) (v w : M) :
    bivectorLie B hB v (-w) = -bivectorLie B hB v w := Subtype.ext (bivectorEnd_neg_right B v w)

theorem bivectorLie_add_left (B : BilinForm R M) (hB : B.IsSymm) (v₁ v₂ w : M) :
    bivectorLie B hB (v₁ + v₂) w = bivectorLie B hB v₁ w + bivectorLie B hB v₂ w :=
  Subtype.ext (bivectorEnd_add_left B v₁ v₂ w)

theorem bivectorLie_add_right (B : BilinForm R M) (hB : B.IsSymm) (v w₁ w₂ : M) :
    bivectorLie B hB v (w₁ + w₂) = bivectorLie B hB v w₁ + bivectorLie B hB v w₂ :=
  Subtype.ext (bivectorEnd_add_right B v w₁ w₂)

theorem bivectorLie_sub_left (B : BilinForm R M) (hB : B.IsSymm) (v₁ v₂ w : M) :
    bivectorLie B hB (v₁ - v₂) w = bivectorLie B hB v₁ w - bivectorLie B hB v₂ w :=
  Subtype.ext (bivectorEnd_sub_left B v₁ v₂ w)

theorem bivectorLie_sub_right (B : BilinForm R M) (hB : B.IsSymm) (v w₁ w₂ : M) :
    bivectorLie B hB v (w₁ - w₂) = bivectorLie B hB v w₁ - bivectorLie B hB v w₂ :=
  Subtype.ext (bivectorEnd_sub_right B v w₁ w₂)

theorem bivectorLie_smul_left (B : BilinForm R M) (hB : B.IsSymm) (r : R) (v w : M) :
    bivectorLie B hB (r • v) w = r • bivectorLie B hB v w :=
  Subtype.ext (bivectorEnd_smul_left B r v w)

theorem bivectorLie_smul_right (B : BilinForm R M) (hB : B.IsSymm) (r : R) (v w : M) :
    bivectorLie B hB v (r • w) = r • bivectorLie B hB v w :=
  Subtype.ext (bivectorEnd_smul_right B r v w)

/-- The `R`-bilinear map `(v, w) ↦ bivectorLie B hB v w` into `skewAdjointLieSubalgebra B`. -/
def bivectorLieLinear (B : BilinForm R M) (hB : B.IsSymm) :
    M →ₗ[R] M →ₗ[R] skewAdjointLieSubalgebra B :=
  LinearMap.mk₂ R (bivectorLie B hB) (bivectorLie_add_left B hB) (bivectorLie_smul_left B hB)
    (bivectorLie_add_right B hB) (bivectorLie_smul_right B hB)

theorem bivectorLieLinear_def (B : BilinForm R M) (hB : B.IsSymm) :
    bivectorLieLinear B hB =
      LinearMap.mk₂ R (bivectorLie B hB) (bivectorLie_add_left B hB) (bivectorLie_smul_left B hB)
        (bivectorLie_add_right B hB) (bivectorLie_smul_right B hB) := by rfl

@[simp, grind =] theorem bivectorLieLinear_apply_apply (B : BilinForm R M) (hB : B.IsSymm)
    (v w : M) : bivectorLieLinear B hB v w = bivectorLie B hB v w := by rfl

/-- **Adjoint derivation on decomposable bivectors**: `[X, v ∧_B w] = (X v) ∧_B w + v ∧_B (X w)`. -/
theorem lie_bivectorLie (B : BilinForm R M) (hB : B.IsSymm)
    (X : skewAdjointLieSubalgebra B) (v w : M) :
    ⁅X, bivectorLie B hB v w⁆ =
      bivectorLie B hB ((X : Module.End R M) v) w +
        bivectorLie B hB v ((X : Module.End R M) w) := by
  ext x
  change (X : Module.End R M) (bivectorEnd B v w x) -
      bivectorEnd B v w ((X : Module.End R M) x) =
    bivectorEnd B ((X : Module.End R M) v) w x + bivectorEnd B v ((X : Module.End R M) w) x
  simp only [bivectorEnd_apply, map_sub, map_smul]
  rw [skewAdjointLieSubalgebra.apply_left X x w, skewAdjointLieSubalgebra.apply_left X x v]; module

/-- **Four-term commutator formula for decomposable bivectors**: `[a ∧_B b, c ∧_B d]` equals
`B b c • (a ∧_B d) - B a c • (b ∧_B d) + B a d • (b ∧_B c) - B b d • (a ∧_B c)`. -/
theorem bivectorLie_lie (B : BilinForm R M) (hB : B.IsSymm) (a b c d : M) :
    ⁅bivectorLie B hB a b, bivectorLie B hB c d⁆ =
      B b c • bivectorLie B hB a d - B a c • bivectorLie B hB b d +
        B a d • bivectorLie B hB b c - B b d • bivectorLie B hB a c := by
  rw [lie_bivectorLie B hB (bivectorLie B hB a b) c d, coe_bivectorLie, bivectorEnd_apply,
    bivectorEnd_apply, sub_eq_add_neg, sub_eq_add_neg, bivectorLie_add_left, bivectorLie_add_right,
    ← neg_smul (B c a), ← neg_smul (B d a), bivectorLie_smul_left, bivectorLie_smul_left,
    bivectorLie_smul_right, bivectorLie_smul_right, bivectorLie_swap B hB c a,
    bivectorLie_swap B hB c b, hB.eq c b, hB.eq c a, hB.eq d b, hB.eq d a]
  simp only [smul_neg, neg_smul]; abel

/-- Square evaluation formula for a decomposable bivector endomorphism. -/
theorem bivectorEnd_sq_apply (B : BilinForm R M) (v w x : M) :
    (bivectorEnd B v w ^ 2) x =
      (B x w * B v w - B x v * B w w) • v - (B x w * B v v - B x v * B w v) • w := by
  simp only [sq, mul_apply_eq_comp, bivectorEnd_apply, map_sub, map_smul, sub_smul, mul_smul]
  module

/-- For symmetric `B`, isotropic `u`, and `w ∈ u^⊥`, `(u ∧_B w)^2 x = -(B x u * B w w) • u`. -/
theorem bivectorEnd_sq_apply_of_isotropic (B : BilinForm R M) (hB : B.IsSymm) {u w : M}
    (hu : B u u = 0) (huw : B u w = 0) (x : M) :
    (bivectorEnd B u w ^ 2) x = -(B x u * B w w) • u := by
  rw [bivectorEnd_sq_apply, hu, huw, hB.eq w u, huw]; simp

/-- A totally isotropic bivector (`B u u = 0`, `B w w = 0`, `B u w = 0`) squares to zero. -/
theorem bivectorEnd_sq_eq_zero (B : BilinForm R M) (hB : B.IsSymm) {u w : M}
    (hu : B u u = 0) (hw : B w w = 0) (huw : B u w = 0) : bivectorEnd B u w ^ 2 = 0 := by
  ext x; rw [bivectorEnd_sq_apply_of_isotropic B hB hu huw x, hw, mul_zero, neg_zero, zero_smul,
    LinearMap.zero_apply]

/-- For any isotropic `u` and any `w ∈ u^⊥`, `bivectorEnd B u w` is nilpotent of index `≤ 3`. -/
theorem bivectorEnd_cubed_eq_zero (B : BilinForm R M) (hB : B.IsSymm) {u w : M}
    (hu : B u u = 0) (huw : B u w = 0) : bivectorEnd B u w ^ 3 = 0 := by
  ext x; rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_apply_eq_comp,
    bivectorEnd_sq_apply_of_isotropic B hB hu huw, bivectorEnd_apply]; simp [hu, huw]

end Bivector

section BasisSpanIrredSimple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem le_orthogonal_self_of_forall_self_eq_zero [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) {U : Submodule K V} (h0 : ∀ x ∈ U, B x x = 0) :
    U ≤ B.orthogonal U := fun x hx y hy ↦ by
  have h2 : (2 : K) * B y x = 0 := by
    have hxy := h0 (x + y) (U.add_mem hx hy)
    simp only [map_add, LinearMap.add_apply, h0 x hx, h0 y hy, hB.eq x y] at hxy
    linear_combination hxy
  exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero (2 : K))

/-- **Orthogonal-basis expansion in `𝔰𝔬(V, B)`**: when `2` is invertible in `K`, `B` is symmetric
and nondegenerate, and `b` is a finite orthogonal basis of `(V, B)`, every `X ∈ 𝔰𝔬(V, B)` expands
as an explicit linear combination of `b i ∧_B b j`. -/
theorem eq_sum_bivectorLie_of_iIsOrtho {ι : Type*} [Fintype ι]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) [Invertible (2 : K)]
    (b : Basis ι K V) (hb : B.iIsOrtho b) (X : skewAdjointLieSubalgebra B) :
    X = ∑ i : ι, ∑ j : ι,
      (⅟(2 : K) * (B ((X : Module.End K V) (b j)) (b i) /
        (B (b i) (b i) * B (b j) (b j)))) • bivectorLie B hB (b i) (b j) := by
  classical
  have hd : ∀ i, B (b i) (b i) ≠ 0 := hb.not_isOrtho_basis_self_of_nondegenerate hnd
  have ho := _root_.LinearMap.BilinForm.iIsOrtho_def.1 hb
  apply Subtype.ext; apply b.ext; intro k
  have hsum : ∀ c : ι → ι → K,
      ((∑ i : ι, ∑ j : ι, c i j • bivectorLie B hB (b i) (b j) :
          skewAdjointLieSubalgebra B) : Module.End K V) (b k) =
        ∑ i : ι, ∑ j : ι, c i j • bivectorEnd B (b i) (b j) (b k) := fun c ↦ by simp
  rw [hsum]
  have h1 : ∀ i j : ι,
      (⅟(2 : K) * (B ((X : Module.End K V) (b j)) (b i) / (B (b i) (b i) * B (b j) (b j)))) •
          bivectorEnd B (b i) (b j) (b k) =
        (if j = k then
          (⅟(2 : K) * (B ((X : Module.End K V) (b k)) (b i) / B (b i) (b i))) • b i else 0) -
        (if i = k then
          (⅟(2 : K) * (B ((X : Module.End K V) (b j)) (b k) / B (b j) (b j))) • b j else 0) := by
    intro i j; simp only [bivectorEnd_apply]; have hdk := hd k
    by_cases hjk : j = k <;> by_cases hik : i = k
    · simp [hjk, hik]
    · simp only [hjk, hik, ↓reduceIte, ho k i (Ne.symm hik), zero_smul, sub_zero, smul_smul]
      congr 1; field_simp
    · simp only [hjk, hik, ↓reduceIte, ho k j (Ne.symm hjk), zero_smul, zero_sub,
        smul_neg, smul_smul]; congr 2; field_simp
    · simp only [hjk, hik, ↓reduceIte, ho k j (Ne.symm hjk), ho k i (Ne.symm hik), zero_smul,
        smul_zero, sub_self]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i j ↦ if i = k then _ else 0)]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hskew : ∀ j : ι, B ((X : Module.End K V) (b j)) (b k) =
      -B ((X : Module.End K V) (b k)) (b j) := fun j ↦ by
    rw [skewAdjointLieSubalgebra.apply_left X (b j) (b k), hB.eq (b j) ((X : Module.End K V) (b k))]
  simp_rw [hskew, neg_div, mul_neg, neg_smul, ← Finset.sum_sub_distrib, sub_neg_eq_add, ← add_smul]
  have htwo : ∀ i : ι, ⅟(2 : K) * (B ((X : Module.End K V) (b k)) (b i) / B (b i) (b i)) +
      ⅟(2 : K) * (B ((X : Module.End K V) (b k)) (b i) / B (b i) (b i)) =
      B ((X : Module.End K V) (b k)) (b i) / B (b i) (b i) := fun i ↦ by
    rw [← two_mul, ← mul_assoc, mul_invOf_self, one_mul]
  simp_rw [htwo]; conv_lhs => rw [← b.sum_repr ((X : Module.End K V) (b k))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hcoord : B ((X : Module.End K V) (b k)) (b i) =
      b.repr ((X : Module.End K V) (b k)) i * B (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr ((X : Module.End K V) (b k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [ho j i hji, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hcoord, mul_div_cancel_right₀ _ (hd i)]

/-- When `2` is invertible in `K`, `V` is finite-dimensional, and `B` is symmetric and
nondegenerate, the decomposable bivectors span `skewAdjointLieSubalgebra B` over `K`. -/
theorem span_bivectorLie_eq_top [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    Submodule.span K (Set.range (Function.uncurry (bivectorLie B hB))) = ⊤ := by
  rw [eq_top_iff]; intro X _; obtain ⟨b, hb⟩ := exists_orthogonal_basis (isSymm_iff.mp hB)
  rw [eq_sum_bivectorLie_of_iIsOrtho hB hnd b hb X]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b i, b j), rfl⟩)

/-- When `2` is invertible in `K`, `V` is finite-dimensional, and `B` is symmetric and
nondegenerate, the decomposable bivectors Lie-generate `skewAdjointLieSubalgebra B`. -/
theorem lieSpan_bivectorLie_eq_top [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    LieSubalgebra.lieSpan K (skewAdjointLieSubalgebra B)
      (Set.range (Function.uncurry (bivectorLie B hB))) = ⊤ := by
  rw [eq_top_iff]; intro X _
  have hmem : X ∈ Submodule.span K (Set.range (Function.uncurry (bivectorLie B hB))) := by
    rw [span_bivectorLie_eq_top hB hnd]; trivial
  exact Submodule.span_le.mpr (fun _ hx ↦ LieSubalgebra.subset_lieSpan hx) hmem

private theorem eq_top_of_forall_bivectorLie_mem [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)}
    (hall : ∀ a b : V, bivectorLie B hB a b ∈ g) : g = ⊤ := by
  rw [eq_top_iff]; intro Y _
  have hY : Y ∈ Submodule.span K (Set.range (Function.uncurry (bivectorLie B hB))) := by
    rw [span_bivectorLie_eq_top hB hnd]; trivial
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hall a b) hY

/-- For `dim V = 1` or `dim V ≥ 3`, `V` is an irreducible `𝔰𝔬(V, B)`-module when `2` is
invertible and `B` is symmetric and nondegenerate. -/
theorem isIrreducible_of_skewAdjointLieSubalgebra [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hdim : finrank K V = 1 ∨ 3 ≤ finrank K V) :
    LieModule.IsIrreducible K (skewAdjointLieSubalgebra B) V := by
  have hposV : 0 < finrank K V := by rcases hdim with h1 | h3 <;> omega
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos hposV
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  obtain ⟨w, hwN, hw0⟩ : ∃ w ∈ N, w ≠ 0 := by
    by_contra! hzero; exact hN ((LieSubmodule.eq_bot_iff _).mpr hzero)
  rcases hdim with h1 | h3
  · have hpos : 0 < finrank K (N : Submodule K V) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hwN⟩, Subtype.coe_ne_coe.mp hw0⟩
    have hle : finrank K (N : Submodule K V) ≤ finrank K V := Submodule.finrank_le _
    have hNtop : (N : Submodule K V) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact eq_top_iff.mpr fun x _ ↦ by change x ∈ (N : Submodule K V); rw [hNtop]; trivial
  · obtain ⟨y, hwy⟩ : ∃ y : V, B w y ≠ 0 := by by_contra! hzero; exact hw0 (hnd.1 w hzero)
    have hbiv_mem : ∀ a c : V, B w c • a - B w a • c ∈ N := fun a c ↦ by
      simpa [LieSubalgebra.coe_bracket_of_module] using N.lie_mem (x := bivectorLie B hB a c) hwN
    have horth_le : B.orthogonal (K ∙ w) ≤ (N : Submodule K V) := fun x hx ↦ by
      have hwx : B w x = 0 := (mem_orthogonal_iff.mp hx) w (Submodule.mem_span_singleton_self w)
      have hmem := hbiv_mem x y; rw [hwx, zero_smul, sub_zero] at hmem
      exact (Submodule.smul_mem_iff _ hwy).mp hmem
    have horth_dim : finrank K (B.orthogonal (K ∙ w)) = finrank K V - 1 := by
      rw [B.finrank_orthogonal hnd, finrank_span_singleton hw0]
    have hhyper : ∀ v : V, v ∉ B.orthogonal (K ∙ w) → v ∈ N → N = ⊤ := fun v hv horth_v ↦ by
      have hlt : finrank K (B.orthogonal (K ∙ w)) < finrank K (N : Submodule K V) :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne horth_le fun heq ↦ hv (heq ▸ horth_v))
      have hNtop : (N : Submodule K V) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
      exact eq_top_iff.mpr fun x _ ↦ by change x ∈ (N : Submodule K V); rw [hNtop]; trivial
    by_cases hww : B w w = 0
    · obtain ⟨z, hz, hzz⟩ : ∃ z ∈ B.orthogonal (K ∙ w), B z z ≠ 0 := by
        by_contra! hzero; have hle := le_orthogonal_self_of_forall_self_eq_zero hB hzero
        rw [B.orthogonal_orthogonal hnd hB.isRefl] at hle
        have hfm := Submodule.finrank_mono hle
        rw [horth_dim, finrank_span_singleton hw0] at hfm; omega
      have hzy_mem : B z y • z - B z z • y ∈ N := by
        simpa [LieSubalgebra.coe_bracket_of_module] using
          N.lie_mem (x := bivectorLie B hB z y) (horth_le hz)
      have hyN : y ∈ N := (Submodule.smul_mem_iff _ hzz).mp (by
        simpa using (N : Submodule K V).sub_mem
          ((N : Submodule K V).smul_mem (B z y) (horth_le hz)) hzy_mem)
      exact hhyper y (fun hy ↦
        hwy ((mem_orthogonal_iff.mp hy) w (Submodule.mem_span_singleton_self w))) hyN
    · exact hhyper w (fun hw ↦
        hww ((mem_orthogonal_iff.mp hw) w (Submodule.mem_span_singleton_self w))) hwN

/-- **Dim-2 sharpness witness**: over `ℚ²` with the hyperbolic form
`B x y = x 0 * y 1 + x 1 * y 0`, `ℚ²` is reducible as an `𝔰𝔬(V, B)`-module. -/
theorem not_isIrreducible_skewAdjointLieSubalgebra_fin_two :
    let B : BilinForm ℚ (Fin 2 → ℚ) :=
      LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 1 + x 1 * y 0)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    ¬ LieModule.IsIrreducible ℚ (skewAdjointLieSubalgebra B) (Fin 2 → ℚ) := by
  intro B hirr; let u : Fin 2 → ℚ := ![1, 0]
  let L : LieSubmodule ℚ (skewAdjointLieSubalgebra B) (Fin 2 → ℚ) :=
    { toSubmodule := ℚ ∙ u
      lie_mem := by
        rintro X v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        change (X : Module.End ℚ (Fin 2 → ℚ)) (c • u) ∈ ℚ ∙ u
        rw [map_smul]; refine Submodule.smul_mem _ c ?_
        have hskew := skewAdjointLieSubalgebra.apply_left X u u
        have hsymm : B u ((X : Module.End ℚ (Fin 2 → ℚ)) u) =
            B ((X : Module.End ℚ (Fin 2 → ℚ)) u) u := by
          simp only [B, LinearMap.mk₂_apply]; ring
        have h1 : (X : Module.End ℚ (Fin 2 → ℚ)) u 1 = 0 := by
          simpa [B, u] using show B ((X : Module.End ℚ (Fin 2 → ℚ)) u) u = 0 by linarith
        refine Submodule.mem_span_singleton.mpr ⟨(X : Module.End ℚ (Fin 2 → ℚ)) u 0, ?_⟩
        ext i; fin_cases i <;> simp [u, h1] }
  have htop : L = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top L).resolve_left fun hbot ↦ by
    have hu : u ∈ L := Submodule.mem_span_singleton_self u
    rw [hbot] at hu; simpa [u] using congrFun hu 0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (![0, 1] : Fin 2 → ℚ) ∈ L from htop ▸ trivial)
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [u] at h0 h1

private theorem bivectorLie_mem_ideal_of_apply_ne_zero {ι : Type*}
    {B : BilinForm K V} (hB : B.IsSymm) (b : Basis ι K V) (hb : B.iIsOrtho b)
    (I : LieIdeal K (skewAdjointLieSubalgebra B))
    {X : skewAdjointLieSubalgebra B} (hX : X ∈ I) {p q r s t : ι}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hpt : p ≠ t) (hqr : q ≠ r)
    (hqs : q ≠ s) (hqt : q ≠ t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hXr : B ((X : Module.End K V) (b q)) (b r) ≠ 0)
    (hdp : B (b p) (b p) ≠ 0) (hds : B (b s) (b s) ≠ 0) :
    bivectorLie B hB (b t) (b q) ∈ I := by
  have ho := _root_.LinearMap.BilinForm.iIsOrtho_def.1 hb
  have hstep : ∀ {A C : skewAdjointLieSubalgebra B}, A ∈ I → ⁅A, C⁆ ∈ I := fun {A C} hA ↦ by
    rw [← lie_skew]; exact I.neg_mem (I.lie_mem hA)
  have h1 := hstep hX (C := bivectorLie B hB (b p) (b q))
  rw [lie_bivectorLie B hB] at h1
  have h2 := hstep h1 (C := bivectorLie B hB (b r) (b s))
  rw [add_lie, bivectorLie_lie B hB, bivectorLie_lie B hB,
    ho q r hqr, ho q s hqs, ho p r hpr, ho p s hps] at h2
  simp only [zero_smul, sub_zero, zero_sub, add_zero] at h2
  have h3 := hstep h2 (C := bivectorLie B hB (b p) (b t))
  simp only [sub_lie, add_lie, neg_lie, smul_lie, bivectorLie_lie B hB, ho s p hps.symm,
    ho q p hpq.symm, ho q t hqt, ho s t hst, ho r p hpr.symm, ho r t hrt, ho p t hpt,
    zero_smul, sub_zero, zero_sub, add_zero, zero_add, smul_neg, smul_smul, smul_zero,
    neg_zero] at h3
  have h4 := hstep h3 (C := bivectorLie B hB (b s) (b q))
  simp only [sub_lie, neg_lie, smul_lie, bivectorLie_lie B hB, ho t s hst.symm,
    ho t q hqt.symm, ho s q hqs.symm, ho r s hrs, ho r q hqr.symm,
    zero_smul, sub_zero, zero_sub, add_zero, smul_neg, smul_smul, smul_zero, neg_zero] at h4
  have h4' : (B ((X : Module.End K V) (b q)) (b r) * B (b p) (b p) * B (b s) (b s)) •
      bivectorLie B hB (b t) (b q) ∈ I := by convert h4 using 1; module
  exact (I.smul_mem_iff (mul_ne_zero (mul_ne_zero hXr hdp) hds)).mp h4'

/-- **Simplicity of `𝔰𝔬(V, B)` in dimension at least `5`**: when `2` is invertible in `K`,
`5 ≤ finrank K V`, and `B` is symmetric and nondegenerate, `skewAdjointLieSubalgebra B` is a
simple Lie algebra over `K`. -/
theorem isSimple_skewAdjointLieSubalgebra [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 5 ≤ finrank K V) :
    LieAlgebra.IsSimple K (skewAdjointLieSubalgebra B) := by
  obtain ⟨b, hb'⟩ := exists_orthogonal_basis (isSymm_iff.mp hB)
  have hb : B.iIsOrtho b := hb'; have ho := _root_.LinearMap.BilinForm.iIsOrtho_def.1 hb
  have hdiag : ∀ i, B (b i) (b i) ≠ 0 := hb.not_isOrtho_basis_self_of_nondegenerate hnd
  let i0 : Fin (finrank K V) := ⟨0, by omega⟩
  let i1 : Fin (finrank K V) := ⟨1, by omega⟩
  let i2 : Fin (finrank K V) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by simp [i0, i2])
  have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by simp [i1, i2])
  refine ⟨fun I ↦ ?_, fun hab ↦ ?_⟩
  · by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨X, hXI, hX0⟩ : ∃ X ∈ I, X ≠ 0 := by
        by_contra! hzero; exact hI ((LieSubmodule.eq_bot_iff _).mpr hzero)
      obtain ⟨q, r, hqr_val⟩ : ∃ q r, B ((X : Module.End K V) (b q)) (b r) ≠ 0 := by
        by_contra! hzero; apply hX0; apply Subtype.ext; apply b.ext; intro q; apply hnd.1; intro y
        rw [← b.sum_repr y]; simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [hzero q r, mul_zero]
      have hqr : q ≠ r := by
        rintro rfl; have hskew := skewAdjointLieSubalgebra.apply_left X (b q) (b q)
        rw [hB.eq (b q) ((X : Module.End K V) (b q))] at hskew
        have h2 : (2 : K) * B ((X : Module.End K V) (b q)) (b q) = 0 := by linear_combination hskew
        exact hqr_val ((mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero (2 : K)))
      have hcard : 3 ≤ ({q, r}ᶜ : Finset (Fin (finrank K V))).card := by
        have := Finset.card_compl_add_card ({q, r} : Finset (Fin (finrank K V)))
        rw [Fintype.card_fin, Finset.card_pair hqr] at this; omega
      obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hcard
      rcases Finset.card_eq_three.mp hs'_card with ⟨p, s, t, hps, hpt, hst, hs'_eq⟩
      have hsub : ∀ x ∈ ({p, s, t} : Finset (Fin (finrank K V))), x ≠ q ∧ x ≠ r := fun x hx ↦ by
        simpa [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using
          hs'_sub (hs'_eq ▸ hx)
      obtain ⟨hpq, hpr⟩ := hsub p (by simp); obtain ⟨hsq, hsr⟩ := hsub s (by simp)
      obtain ⟨htq, htr⟩ := hsub t (by simp)
      have htq_mem := bivectorLie_mem_ideal_of_apply_ne_zero hB b hb I hXI hpq hpr hps hpt
        hqr hsq.symm htq.symm hsr.symm htr.symm hst hqr_val (hdiag p) (hdiag s)
      have hmove : ∀ a c d : Fin (finrank K V), a ≠ c → a ≠ d → c ≠ d →
          bivectorLie B hB (b a) (b c) ∈ I → bivectorLie B hB (b a) (b d) ∈ I := by
        intro a c d hac had hcd hmem
        have hbr : ⁅bivectorLie B hB (b a) (b c), bivectorLie B hB (b c) (b d)⁆ ∈ I := by
          rw [← lie_skew]; exact I.neg_mem (I.lie_mem hmem)
        rw [bivectorLie_lie B hB, ho a c hac, ho a d had, ho c d hcd] at hbr
        simp only [zero_smul, sub_zero, add_zero] at hbr
        exact (I.smul_mem_iff (hdiag c)).mp hbr
      have hswap : ∀ a c : Fin (finrank K V),
          bivectorLie B hB (b a) (b c) ∈ I → bivectorLie B hB (b c) (b a) ∈ I :=
        fun a c hmem ↦ by rw [bivectorLie_swap B hB]; exact I.neg_mem hmem
      have hwith_t : ∀ x, bivectorLie B hB (b t) (b x) ∈ I := fun x ↦ by
        by_cases hxt : x = t
        · rw [hxt]; simp [I.zero_mem]
        · by_cases hxq : x = q
          · rw [hxq]; exact htq_mem
          · exact hmove t q x htq (Ne.symm hxt) (Ne.symm hxq) htq_mem
      have hall : ∀ x y, bivectorLie B hB (b x) (b y) ∈ I := fun x y ↦ by
        by_cases hxy : x = y
        · rw [hxy]; simp [I.zero_mem]
        · by_cases hxt : x = t
          · rw [hxt]; exact hwith_t y
          · by_cases hyt : y = t
            · rw [hyt]; exact hswap t x (hwith_t x)
            · exact hmove x t y hxt hxy (Ne.symm hyt) (hswap t x (hwith_t x))
      rw [eq_top_iff]; intro Y _; rw [eq_sum_bivectorLie_of_iIsOrtho hB hnd b hb Y]
      exact I.sum_mem fun x _ ↦ I.sum_mem fun y _ ↦ I.smul_mem _ (hall x y)
  · have hbr : ⁅bivectorLie B hB (b i0) (b i1), bivectorLie B hB (b i1) (b i2)⁆ = 0 :=
      hab.trivial _ _
    rw [bivectorLie_lie B hB, ho i0 i1 h01, ho i0 i2 h02, ho i1 i2 h12] at hbr
    simp only [zero_smul, sub_zero, add_zero] at hbr
    have hev := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hbr)) (b i2)
    simp only [SetLike.val_smul, coe_bivectorLie, bivectorEnd_apply, ho i2 i0 h02.symm,
      zero_smul, sub_zero, LinearMap.smul_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      smul_smul] at hev
    have hmul : B (b i1) (b i1) * B (b i2) (b i2) = 0 := by
      simpa using congrArg (fun v ↦ b.repr v i0) hev
    exact (mul_eq_zero.mp hmul).elim (hdiag i1) (hdiag i2)

private theorem nondegenerate_dotProductBilin_rat {ι : Type*} [Fintype ι] :
    (dotProductBilin ℚ ℚ : BilinForm ℚ (ι → ℚ)).Nondegenerate := by
  classical
  let B : BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ; let hb := Pi.basisFun ℚ ι
  have ho : B.iIsOrtho hb := fun i j hij ↦ by
    change (Pi.basisFun ℚ ι i) ⬝ᵥ (Pi.basisFun ℚ ι j) = 0
    simp [Pi.basisFun_apply, dotProduct_single, hij]
  exact (ho.nondegenerate_iff_not_isOrtho_basis_self B hb).mpr fun i ↦ by
    change (Pi.basisFun ℚ ι i) ⬝ᵥ (Pi.basisFun ℚ ι i) ≠ 0
    simp [Pi.basisFun_apply, dotProduct_single]

/-- **`[Nontrivial]` simplicity witness `𝔰𝔬₅(ℚ)`**: `skewAdjointLieSubalgebra` for the standard
Euclidean dot product on `ℚ⁵` is nontrivial and simple. -/
theorem isSimple_skewAdjointLieSubalgebra_fin_five_rat :
    Nontrivial (skewAdjointLieSubalgebra (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin 5 → ℚ))) ∧
      LieAlgebra.IsSimple ℚ
        (skewAdjointLieSubalgebra (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin 5 → ℚ))) :=
  have hs : LieAlgebra.IsSimple ℚ
      (skewAdjointLieSubalgebra (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin 5 → ℚ))) :=
    isSimple_skewAdjointLieSubalgebra ⟨fun x y ↦ dotProduct_comm x y⟩
      nondegenerate_dotProductBilin_rat (by simp)
  ⟨LieAlgebra.IsSimple.nontrivial ℚ _, hs⟩

/-- **Dim-4 non-simplicity witness `𝔰𝔬₄(ℚ)`**: the standard four-dimensional orthogonal Lie
algebra over `ℚ` admits a proper nonzero self-dual Lie ideal and is therefore not simple. -/
theorem not_isSimple_skewAdjointLieSubalgebra_fin_four_rat :
    ¬ LieAlgebra.IsSimple ℚ
        (skewAdjointLieSubalgebra (dotProductBilin ℚ ℚ : BilinForm ℚ (Fin 4 → ℚ))) := by
  intro hsimple
  let B : BilinForm ℚ (Fin 4 → ℚ) := dotProductBilin ℚ ℚ
  let hB : B.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  let b : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i 1
  let ent (Z : skewAdjointLieSubalgebra B) (p q : Fin 4) : ℚ :=
    (Z : Module.End ℚ (Fin 4 → ℚ)) (b p) q
  have hskew : ∀ Z p q, ent Z p q = -ent Z q p := fun Z p q ↦ by
    simpa [ent, B, b, dotProduct_single, single_dotProduct] using
      skewAdjointLieSubalgebra.apply_left Z (b p) (b q)
  have hdiag : ∀ Z i, ent Z i i = 0 := fun Z i ↦ by linarith [hskew Z i i]
  have hexpand : ∀ (T : Module.End ℚ (Fin 4 → ℚ)) (v : Fin 4 → ℚ) (q : Fin 4),
      T v q = v 0 * T (b 0) q + v 1 * T (b 1) q + v 2 * T (b 2) q + v 3 * T (b 3) q := by
    intro T v q
    have hv : v = v 0 • b 0 + v 1 • b 1 + v 2 • b 2 + v 3 • b 3 := by
      ext i; fin_cases i <;> simp [b]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let I : LieIdeal ℚ (skewAdjointLieSubalgebra B) :=
    { carrier := {X | ent X 0 1 = ent X 2 3 ∧ ent X 0 2 = -ent X 1 3 ∧ ent X 0 3 = ent X 1 2}
      add_mem' := fun {X Y} hX hY ↦
        ⟨by simp only [ent, AddMemClass.coe_add, LinearMap.add_apply, Pi.add_apply]
            linarith [hX.1, hY.1],
         by simp only [ent, AddMemClass.coe_add, LinearMap.add_apply, Pi.add_apply]
            linarith [hX.2.1, hY.2.1],
         by simp only [ent, AddMemClass.coe_add, LinearMap.add_apply, Pi.add_apply]
            linarith [hX.2.2, hY.2.2]⟩
      zero_mem' := ⟨rfl, neg_zero.symm, rfl⟩
      smul_mem' := fun c {X} hX ↦
        ⟨by simp only [ent, SetLike.val_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
              hX.1],
         by simp only [ent, SetLike.val_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
              hX.2.1, mul_neg],
         by simp only [ent, SetLike.val_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
              hX.2.2]⟩
      lie_mem := fun {Y X} ⟨hX01, hX02, hX03⟩ ↦ by
        have hbr : ∀ p q : Fin 4, ent ⁅Y, X⁆ p q =
            (ent X p 0 * ent Y 0 q + ent X p 1 * ent Y 1 q +
             ent X p 2 * ent Y 2 q + ent X p 3 * ent Y 3 q) -
            (ent Y p 0 * ent X 0 q + ent Y p 1 * ent X 1 q +
             ent Y p 2 * ent X 2 q + ent Y p 3 * ent X 3 q) := fun p q ↦ by
          change (Y : Module.End ℚ (Fin 4 → ℚ)) ((X : Module.End ℚ (Fin 4 → ℚ)) (b p)) q -
            (X : Module.End ℚ (Fin 4 → ℚ)) ((Y : Module.End ℚ (Fin 4 → ℚ)) (b p)) q = _
          rw [hexpand _ (X.val (b p)) q, hexpand _ (Y.val (b p)) q]
        refine ⟨?_, ?_, ?_⟩
        · simp only [hbr, hdiag, hskew _ 2 0, hskew _ 2 1, hskew _ 3 1, hX01, hX02, hX03]; ring
        · simp only [hbr, hdiag, hskew _ 1 0, hskew _ 3 2, hX01, hX02, hX03]; ring
        · simp only [hbr, hdiag, hskew _ 1 0, hskew _ 3 2, hX01, hX02, hX03]; ring }
  rcases hsimple.eq_bot_or_eq_top I with hbot | htop
  · let J₁ := bivectorLie B hB (b 0) (b 1) + bivectorLie B hB (b 2) (b 3)
    have hJ₁ : J₁ ∈ I := by refine ⟨?_, ?_, ?_⟩ <;> simp [ent, J₁, B, b, dotProduct_single]
    rw [hbot] at hJ₁
    have hev := congrFun (congrFun (congrArg DFunLike.coe (congrArg Subtype.val hJ₁)) (b 0)) 1
    simp [J₁, B, b, dotProduct_single] at hev
  · have h01 := (show bivectorLie B hB (b 0) (b 1) ∈ I from htop ▸ trivial).1
    simp [ent, B, b, dotProduct_single] at h01

end BasisSpanIrredSimple

section ParabolicDichotomy

section RingSubalgebras

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem bivectorLie_lie_bivectorLie_of_orthogonal {B : BilinForm R M} (hB : B.IsSymm)
    {W : Submodule R M} {u : M} (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u))
    {w₁ w₂ : M} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ⁅bivectorLie B hB u w₁, bivectorLie B hB u w₂⁆ = 0 := by
  have h1 : B u w₁ = 0 := (mem_orthogonal_iff.mp (hW hw₁)) u (Submodule.mem_span_singleton_self u)
  have h2 : B u w₂ = 0 := (mem_orthogonal_iff.mp (hW hw₂)) u (Submodule.mem_span_singleton_self u)
  rw [bivectorLie_lie B hB, hB.eq w₁ u, h1, h2, hu]; simp

/-- **Isotropic horospherical Lie subalgebra** `u ∧_B W ≤ 𝔰𝔬(M, B)` for isotropic `u` and
`W ≤ B.orthogonal (R ∙ u)`. -/
def isotropicHorospherical (B : BilinForm R M) (hB : B.IsSymm) (W : Submodule R M) (u : M)
    (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u)) :
    LieSubalgebra R (skewAdjointLieSubalgebra B) where
  toSubmodule := W.map (bivectorLieLinear B hB u)
  lie_mem' := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    change ⁅bivectorLie B hB u w₁, bivectorLie B hB u w₂⁆ ∈ W.map (bivectorLieLinear B hB u)
    rw [bivectorLie_lie_bivectorLie_of_orthogonal hB hu hW hw₁ hw₂]; exact Submodule.zero_mem _

theorem isotropicHorospherical_def (B : BilinForm R M) (hB : B.IsSymm) (W : Submodule R M)
    (u : M) (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u)) :
    (isotropicHorospherical B hB W u hu hW : Submodule R (skewAdjointLieSubalgebra B)) =
      W.map (bivectorLieLinear B hB u) := by rfl

@[grind =] theorem mem_isotropicHorospherical_iff (B : BilinForm R M) (hB : B.IsSymm)
    (W : Submodule R M) (u : M) (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u))
    (X : skewAdjointLieSubalgebra B) :
    X ∈ isotropicHorospherical B hB W u hu hW ↔ ∃ w ∈ W, bivectorLie B hB u w = X := Iff.rfl

theorem bivectorLie_mem_isotropicHorospherical (B : BilinForm R M) (hB : B.IsSymm)
    (W : Submodule R M) (u : M) (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u))
    {w : M} (hw : w ∈ W) :
    bivectorLie B hB u w ∈ isotropicHorospherical B hB W u hu hW := ⟨w, hw, rfl⟩

/-- Every isotropic horospherical Lie subalgebra `u ∧_B W` is abelian. -/
instance isLieAbelian_isotropicHorospherical (B : BilinForm R M) (hB : B.IsSymm)
    (W : Submodule R M) (u : M) (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u)) :
    IsLieAbelian (isotropicHorospherical B hB W u hu hW) where
  trivial := by
    rintro ⟨_, w₁, hw₁, rfl⟩ ⟨_, w₂, hw₂, rfl⟩
    exact Subtype.ext (bivectorLie_lie_bivectorLie_of_orthogonal hB hu hW hw₁ hw₂)

/-- **Eichler (parabolic) radical** `r_B(L, u) = u ∧_B (L + R u)^⊥` attached to `L` and
isotropic `u`. -/
def eichlerRadical (B : BilinForm R M) (hB : B.IsSymm) (L : Submodule R M) (u : M)
    (hu : B u u = 0) : LieSubalgebra R (skewAdjointLieSubalgebra B) :=
  isotropicHorospherical B hB (B.orthogonal (L ⊔ R ∙ u)) u hu (B.orthogonal_le le_sup_right)

theorem eichlerRadical_def (B : BilinForm R M) (hB : B.IsSymm) (L : Submodule R M) (u : M)
    (hu : B u u = 0) : eichlerRadical B hB L u hu =
      isotropicHorospherical B hB (B.orthogonal (L ⊔ R ∙ u)) u hu (B.orthogonal_le le_sup_right) :=
  by rfl

@[grind =] theorem mem_eichlerRadical_iff (B : BilinForm R M) (hB : B.IsSymm)
    (L : Submodule R M) (u : M) (hu : B u u = 0) (X : skewAdjointLieSubalgebra B) :
    X ∈ eichlerRadical B hB L u hu ↔
      ∃ w ∈ B.orthogonal (L ⊔ R ∙ u), bivectorLie B hB u w = X := Iff.rfl

theorem bivectorLie_mem_eichlerRadical (B : BilinForm R M) (hB : B.IsSymm)
    (L : Submodule R M) (u : M) (hu : B u u = 0) {w : M} (hw : w ∈ B.orthogonal (L ⊔ R ∙ u)) :
    bivectorLie B hB u w ∈ eichlerRadical B hB L u hu := ⟨w, hw, rfl⟩

/-- Every Eichler radical `r_B(L, u) = u ∧_B (L + R u)^⊥` is an abelian Lie subalgebra. -/
instance isLieAbelian_eichlerRadical (B : BilinForm R M) (hB : B.IsSymm) (L : Submodule R M)
    (u : M) (hu : B u u = 0) : IsLieAbelian (eichlerRadical B hB L u hu) :=
  isLieAbelian_isotropicHorospherical B hB (B.orthogonal (L ⊔ R ∙ u)) u hu
    (B.orthogonal_le le_sup_right)

/-- **Isotropic line parabolic Lie subalgebra** `p_B(u) = {X ∈ 𝔰𝔬(M, B) | X(u) ∈ R ∙ u}`. -/
def isotropicParabolic (B : BilinForm R M) (u : M) :
    LieSubalgebra R (skewAdjointLieSubalgebra B) where
  toSubmodule :=
    { carrier := {X : skewAdjointLieSubalgebra B | (X : Module.End R M) u ∈ R ∙ u}
      add_mem' := fun {X Y} hX hY ↦ (R ∙ u).add_mem hX hY
      zero_mem' := (R ∙ u).zero_mem
      smul_mem' := fun r {X} hX ↦ (R ∙ u).smul_mem r hX }
  lie_mem' := by
    intro X Y hX hY; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hX
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hY
    change ((X : Module.End R M) ((Y : Module.End R M) u) -
      (Y : Module.End R M) ((X : Module.End R M) u)) ∈ R ∙ u
    rw [← hb, ← ha, map_smul, map_smul, ← hb, ← ha, smul_smul, smul_smul, mul_comm a b, sub_self]
    exact (R ∙ u).zero_mem

theorem isotropicParabolic_def (B : BilinForm R M) (u : M) :
    (isotropicParabolic B u : Set (skewAdjointLieSubalgebra B)) =
      {X : skewAdjointLieSubalgebra B | (X : Module.End R M) u ∈ R ∙ u} := by rfl

@[simp, grind =] theorem mem_isotropicParabolic_iff (B : BilinForm R M) (u : M)
    (X : skewAdjointLieSubalgebra B) :
    X ∈ isotropicParabolic B u ↔ (X : Module.End R M) u ∈ R ∙ u := Iff.rfl

/-- For isotropic `u`, every bivector `u ∧_B y` stabilizes the line `R ∙ u`. -/
theorem bivectorLie_mem_isotropicParabolic_of_isotropic (B : BilinForm R M) (hB : B.IsSymm)
    {u : M} (hu : B u u = 0) (y : M) : bivectorLie B hB u y ∈ isotropicParabolic B u := by
  rw [mem_isotropicParabolic_iff, bivectorLie_apply, hu, zero_smul, sub_zero]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-- Every isotropic horospherical subalgebra `u ∧_B W` is contained in `isotropicParabolic B u`. -/
theorem isotropicHorospherical_le_isotropicParabolic (B : BilinForm R M) (hB : B.IsSymm)
    (W : Submodule R M) (u : M) (hu : B u u = 0) (hW : W ≤ B.orthogonal (R ∙ u)) :
    isotropicHorospherical B hB W u hu hW ≤ isotropicParabolic B u := by
  rintro _ ⟨w, _, rfl⟩; exact bivectorLie_mem_isotropicParabolic_of_isotropic B hB hu w

/-- Every Eichler radical `r_B(L, u)` is contained in `isotropicParabolic B u`. -/
theorem eichlerRadical_le_isotropicParabolic (B : BilinForm R M) (hB : B.IsSymm)
    (L : Submodule R M) (u : M) (hu : B u u = 0) :
    eichlerRadical B hB L u hu ≤ isotropicParabolic B u :=
  isotropicHorospherical_le_isotropicParabolic B hB _ u hu _

end RingSubalgebras

section FieldDichotomy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem exists_bilin_eq_one {B : BilinForm K V} (hnd : B.Nondegenerate) {u : V}
    (hu0 : u ≠ 0) : ∃ z : V, B u z = 1 := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : V, B u z₀ ≠ 0 := by by_contra! hzero; exact hu0 (hnd.1 u hzero)
  exact ⟨(B u z₀)⁻¹ • z₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz₀]⟩

private theorem mem_orthogonal_span_singleton_iff {B : BilinForm K V} {u x : V} :
    x ∈ B.orthogonal (K ∙ u) ↔ B u x = 0 := by
  rw [orthogonal_span_singleton_eq_toLin_ker, LinearMap.mem_ker]; rfl

/-- **Uniqueness of the invariant isotropic line**: when `3 ≤ finrank K V`, `B` is symmetric
and nondegenerate, and `u ≠ 0` is isotropic, any vector `v` whose line `K ∙ v` is stabilized by
`u ∧_B u^⊥` must lie in `K ∙ u`. -/
theorem mem_span_singleton_of_forall_isotropicHorospherical_mem_span [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 3 ≤ finrank K V)
    {u : V} (hu0 : u ≠ 0) (hu : B u u = 0) {v : V}
    (hv : ∀ X ∈ isotropicHorospherical B hB (B.orthogonal (K ∙ u)) u hu le_rfl,
      (X : Module.End K V) v ∈ K ∙ v) : v ∈ K ∙ u := by
  have hbiv : ∀ w ∈ B.orthogonal (K ∙ u), B v w • u - B v u • w ∈ K ∙ v := fun w hw ↦ by
    simpa [bivectorLie_apply] using
      hv (bivectorLie B hB u w) (bivectorLie_mem_isotropicHorospherical B hB _ u hu le_rfl hw)
  by_cases hvu : B v u = 0
  · by_contra hnot
    have hu_not : u ∉ K ∙ v := fun hmem ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 : c ≠ 0 := by rintro rfl; exact hu0 (by simpa using hc.symm)
      exact hnot (Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩)
    have hv_orth : v ∈ B.orthogonal (B.orthogonal (K ∙ u)) :=
      mem_orthogonal_iff.mpr fun w hw ↦ hB.eq v w ▸ by
        have hmem := hbiv w hw; rw [hvu, zero_smul, sub_zero] at hmem
        by_contra hvw; exact hu_not ((Submodule.smul_mem_iff _ hvw).mp hmem)
    rw [B.orthogonal_orthogonal hnd hB.isRefl] at hv_orth; exact hnot hv_orth
  · exfalso; have hv0 : v ≠ 0 := fun h ↦ hvu (by simp [h])
    have hinter : B.orthogonal (K ∙ u) ⊓ B.orthogonal (K ∙ v) ≤ K ∙ v := fun w hw ↦ by
      have hmem := hbiv w hw.1
      rw [mem_orthogonal_span_singleton_iff.mp hw.2, zero_smul, zero_sub, neg_mem_iff] at hmem
      exact (Submodule.smul_mem_iff _ hvu).mp hmem
    have hdu : finrank K (B.orthogonal (K ∙ u)) = finrank K V - 1 := by
      rw [B.finrank_orthogonal hnd, finrank_span_singleton hu0]
    have hdv : finrank K (B.orthogonal (K ∙ v)) = finrank K V - 1 := by
      rw [B.finrank_orthogonal hnd, finrank_span_singleton hv0]
    have hs :=
      Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal (K ∙ u)) (B.orthogonal (K ∙ v))
    have hle : finrank K (B.orthogonal (K ∙ u) ⊔ B.orthogonal (K ∙ v) : Submodule K V) ≤
        finrank K V := Submodule.finrank_le _
    have hkv : finrank K (K ∙ v) = 1 := finrank_span_singleton hv0
    have heq : B.orthogonal (K ∙ u) ⊓ B.orthogonal (K ∙ v) = K ∙ v :=
      Submodule.eq_of_le_of_finrank_le hinter (by omega)
    have hv_in : v ∈ B.orthogonal (K ∙ u) := (heq.symm ▸ Submodule.mem_span_singleton_self v).1
    exact hvu (hB.eq u v ▸ mem_orthogonal_span_singleton_iff.mp hv_in)

/-- **Dim-2 sharpness witness for unique invariant line**: over `ℚ²` with the hyperbolic form
`B x y = x 0 * y 1 + x 1 * y 0`, `u = ![1, 0]` is nonzero and isotropic, while `v = ![0, 1]`
satisfies `X v ∈ ℚ ∙ v` for every `X ∈ u ∧_B u^⊥` yet `v ∉ ℚ ∙ u`. -/
theorem exists_notMem_span_singleton_forall_isotropicHorospherical_mem_span_fin_two :
    let B : BilinForm ℚ (Fin 2 → ℚ) :=
      LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 1 + x 1 * y 0)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    let hB : B.IsSymm := ⟨fun _ _ ↦ by simp only [B, LinearMap.mk₂_apply]; ring⟩
    let u : Fin 2 → ℚ := ![1, 0]
    ∃ hu : B u u = 0, ∃ v : Fin 2 → ℚ, u ≠ 0 ∧
      (∀ X ∈ isotropicHorospherical B hB (B.orthogonal (ℚ ∙ u)) u hu le_rfl,
        (X : Module.End ℚ (Fin 2 → ℚ)) v ∈ ℚ ∙ v) ∧ v ∉ ℚ ∙ u := by
  intro B hB u; have hu : B u u = 0 := by simp [B, u]
  refine ⟨hu, ![0, 1], by simp [u], fun X hX ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hX
    have hw1 : w 1 = 0 := by simpa [B, u] using mem_orthogonal_span_singleton_iff.mp hw
    have hw_eq : w = w 0 • u := by ext i; fin_cases i <;> simp [u, hw1]
    rw [bivectorLieLinear_apply_apply, hw_eq, bivectorLie_smul_right, SetLike.val_smul,
      LinearMap.smul_apply, bivectorLie_self, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      smul_zero]; exact (ℚ ∙ ![0, 1]).zero_mem
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp [u] at h0 h1

private theorem apply_mem_orthogonal_span_singleton [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (X : skewAdjointLieSubalgebra B) (u : V) :
    (X : Module.End K V) u ∈ B.orthogonal (K ∙ u) := by
  rw [mem_orthogonal_span_singleton_iff]
  have hskew := skewAdjointLieSubalgebra.apply_left X u u
  rw [hB.eq ((X : Module.End K V) u) u] at hskew
  have h2 : (2 : K) * B u ((X : Module.End K V) u) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hskew
  exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero (2 : K))

private theorem bivectorLie_apply_left_mem {B : BilinForm K V} (hB : B.IsSymm)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {X : skewAdjointLieSubalgebra B}
    (hXg : X ∈ g) {u : V} (hu_all : ∀ y : V, bivectorLie B hB u y ∈ g) (y : V) :
    bivectorLie B hB ((X : Module.End K V) u) y ∈ g := by
  have hbr : ⁅X, bivectorLie B hB u y⁆ ∈ g := g.lie_mem hXg (hu_all y)
  rw [lie_bivectorLie B hB] at hbr; simpa using g.sub_mem hbr (hu_all ((X : Module.End K V) y))

private theorem eq_top_of_bivectorLie_v_all [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)} {v : V} (hvv : B v v ≠ 0)
    (hvy : ∀ y : V, bivectorLie B hB v y ∈ g) : g = ⊤ :=
  eq_top_of_forall_bivectorLie_mem hB hnd fun a b ↦ by
    have hbr : ⁅bivectorLie B hB v a, bivectorLie B hB v b⁆ ∈ g := g.lie_mem (hvy a) (hvy b)
    rw [bivectorLie_lie B hB, bivectorLie_self B, smul_zero, sub_zero,
      bivectorLie_swap B hB v a, smul_neg] at hbr
    have hmem : B v v • bivectorLie B hB a b ∈ g := by
      convert g.sub_mem (g.sub_mem (g.smul_mem (B a v) (hvy b))
        (g.smul_mem (B v b) (hvy a))) hbr using 1
      module
    exact (g.smul_mem_iff hvv).mp hmem

/-- **Rank-one horospherical Lie subalgebra dichotomy**: when `2` is invertible in `K`, `B` is
symmetric and nondegenerate on finite-dimensional `V`, `u` is isotropic, and `B.orthogonal (K ∙ u)`
contains no isotropic vectors outside `K ∙ u`, every Lie subalgebra `g ≤ 𝔰𝔬(V, B)` containing
`u ∧_B u^⊥` satisfies either `g = ⊤` or `g ≤ isotropicParabolic B u`. -/
theorem eq_top_or_le_isotropicParabolic_of_anisotropic_orthogonal [FiniteDimensional K V]
    [Invertible (2 : K)] {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {u : V} (hu : B u u = 0)
    (hani : ∀ w ∈ B.orthogonal (K ∙ u), B w w = 0 → w ∈ K ∙ u)
    {g : LieSubalgebra K (skewAdjointLieSubalgebra B)}
    (hg : isotropicHorospherical B hB (B.orthogonal (K ∙ u)) u hu le_rfl ≤ g) :
    g = ⊤ ∨ g ≤ isotropicParabolic B u := by
  by_cases hle : g ≤ isotropicParabolic B u
  · exact Or.inr hle
  · left
    obtain ⟨X, hXg, hXnot⟩ := Set.not_subset.mp hle
    set v : V := (X : Module.End K V) u
    have hv_not_ku : v ∉ K ∙ u := by simpa [mem_isotropicParabolic_iff, v] using hXnot
    have hv_orth : v ∈ B.orthogonal (K ∙ u) := apply_mem_orthogonal_span_singleton hB X u
    have hvv : B v v ≠ 0 := fun h0 ↦ hv_not_ku (hani v hv_orth h0)
    have huXv_mem : bivectorLie B hB u ((X : Module.End K V) v) ∈ g := by
      have hbr : ⁅X, bivectorLie B hB u v⁆ ∈ g :=
        g.lie_mem hXg (hg (bivectorLie_mem_isotropicHorospherical B hB _ u hu le_rfl hv_orth))
      rw [lie_bivectorLie B hB] at hbr; simpa [v] using hbr
    have hBuXv : B u ((X : Module.End K V) v) ≠ 0 := by
      have hskew := skewAdjointLieSubalgebra.apply_left X u v
      intro heq; simp only [v] at hskew; rw [heq, neg_zero] at hskew; exact hvv hskew
    have hu_all : ∀ y : V, bivectorLie B hB u y ∈ g := fun y ↦ by
      let c : K := B u y / B u ((X : Module.End K V) v); let w : V := y - c • (X : Module.End K V) v
      have hw_orth : w ∈ B.orthogonal (K ∙ u) := by
        rw [mem_orthogonal_span_singleton_iff]; simp only [w, c, map_sub, map_smul, smul_eq_mul]
        field_simp; ring
      rw [show y = w + c • (X : Module.End K V) v by simp [w], bivectorLie_add_right B,
        bivectorLie_smul_right B]
      exact g.add_mem (hg (bivectorLie_mem_isotropicHorospherical B hB _ u hu le_rfl hw_orth))
        (g.smul_mem c huXv_mem)
    exact eq_top_of_bivectorLie_v_all hB hnd hvv (bivectorLie_apply_left_mem hB hXg hu_all)

/-- When `3 ≤ finrank K V`, `B` is symmetric and nondegenerate, and `u ≠ 0`, the isotropic line
parabolic `isotropicParabolic B u` is a proper Lie subalgebra of `skewAdjointLieSubalgebra B`. -/
theorem isotropicParabolic_lt_top [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 3 ≤ finrank K V) {u : V} (hu0 : u ≠ 0) :
    isotropicParabolic B u < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hdo : finrank K (B.orthogonal (K ∙ u)) = finrank K V - 1 := by
    rw [B.finrank_orthogonal hnd, finrank_span_singleton hu0]
  have hdk : finrank K (K ∙ u) = 1 := finrank_span_singleton hu0
  obtain ⟨w, hw_orth, hw_not⟩ : ∃ w ∈ B.orthogonal (K ∙ u), w ∉ K ∙ u := by
    by_contra! hle
    have := Submodule.finrank_mono (show B.orthogonal (K ∙ u) ≤ K ∙ u from hle); omega
  obtain ⟨z, huz⟩ := exists_bilin_eq_one hnd hu0
  have hmem : bivectorLie B hB z w ∈ isotropicParabolic B u := htop ▸ trivial
  rw [mem_isotropicParabolic_iff, bivectorLie_apply, mem_orthogonal_span_singleton_iff.mp hw_orth,
    zero_smul, zero_sub, neg_mem_iff, huz, one_smul] at hmem
  exact hw_not hmem

/-- Maximality (`IsCoatom`) of `isotropicParabolic B u` when `3 ≤ finrank K V` and
`B.orthogonal (K ∙ u)` contains no isotropic vectors outside `K ∙ u`. -/
theorem isCoatom_isotropicParabolic_of_anisotropic [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 3 ≤ finrank K V)
    {u : V} (hu0 : u ≠ 0) (hu : B u u = 0)
    (hani : ∀ w ∈ B.orthogonal (K ∙ u), B w w = 0 → w ∈ K ∙ u) :
    IsCoatom (isotropicParabolic B u) := by
  refine ⟨(isotropicParabolic_lt_top hB hnd hd hu0).ne, fun g hg ↦ ?_⟩
  have hhor : isotropicHorospherical B hB (B.orthogonal (K ∙ u)) u hu le_rfl ≤ g :=
    (isotropicHorospherical_le_isotropicParabolic B hB _ u hu le_rfl).trans hg.le
  rcases eq_top_or_le_isotropicParabolic_of_anisotropic_orthogonal hB hnd hu hani hhor with
    rfl | hle
  · rfl
  · exact absurd hle (not_le_of_gt hg)

/-- **Unconditional parabolic maximality in dimension at least `5`**: when `2` is invertible,
`5 ≤ finrank K V`, `B` is symmetric and nondegenerate, and `u ≠ 0` is isotropic,
`isotropicParabolic B u` is a maximal proper Lie subalgebra (`IsCoatom`) of `𝔰𝔬(V, B)`. -/
theorem isCoatom_isotropicParabolic [FiniteDimensional K V] [Invertible (2 : K)]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) (hd : 5 ≤ finrank K V)
    {u : V} (hu0 : u ≠ 0) (hu : B u u = 0) : IsCoatom (isotropicParabolic B u) := by
  refine ⟨(isotropicParabolic_lt_top hB hnd (by omega) hu0).ne, fun g hg ↦ ?_⟩
  obtain ⟨X, hXg, hXnot⟩ := Set.not_subset.mp (not_le_of_gt hg)
  set v : V := (X : Module.End K V) u
  have hv_not_ku : v ∉ K ∙ u := by simpa [mem_isotropicParabolic_iff, v] using hXnot
  have hv_orth : v ∈ B.orthogonal (K ∙ u) := apply_mem_orthogonal_span_singleton hB X u
  have hu_all : ∀ y : V, bivectorLie B hB u y ∈ g := fun y ↦
    hg.le (bivectorLie_mem_isotropicParabolic_of_isotropic B hB hu y)
  have hv_all := bivectorLie_apply_left_mem hB hXg hu_all
  by_cases hvv : B v v = 0
  · have horth_orth : ∀ w₁ w₂ : V, w₁ ∈ B.orthogonal (K ∙ u) → w₂ ∈ B.orthogonal (K ∙ u) →
        bivectorLie B hB w₁ w₂ ∈ g := fun w₁ w₂ hw₁ hw₂ ↦ by
      apply hg.le; rw [mem_isotropicParabolic_iff, bivectorLie_apply,
        mem_orthogonal_span_singleton_iff.mp hw₁, mem_orthogonal_span_singleton_iff.mp hw₂,
        zero_smul, zero_smul, sub_zero]; exact (K ∙ u).zero_mem
    obtain ⟨w, hw_orth, hvw⟩ : ∃ w ∈ B.orthogonal (K ∙ u), B v w = 1 := by
      have hv_no : v ∉ B.orthogonal (B.orthogonal (K ∙ u)) := by
        rwa [B.orthogonal_orthogonal hnd hB.isRefl]
      obtain ⟨w₀, hw₀, hvw₀⟩ : ∃ w₀ ∈ B.orthogonal (K ∙ u), B w₀ v ≠ 0 := by
        by_contra! hzero; exact hv_no (mem_orthogonal_iff.mpr hzero)
      exact ⟨(B v w₀)⁻¹ • w₀, (B.orthogonal (K ∙ u)).smul_mem _ hw₀,
        by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hB.eq w₀ v ▸ hvw₀)]⟩
    obtain ⟨z, huz⟩ := exists_bilin_eq_one hnd hu0
    have hz_orth_v : ∀ w₁ ∈ B.orthogonal (K ∙ u) ⊓ B.orthogonal (K ∙ v),
        bivectorLie B hB z w₁ ∈ g := fun w₁ hw₁ ↦ by
      have hbr := g.lie_mem (hv_all z) (horth_orth w₁ w hw₁.1 hw_orth)
      rw [bivectorLie_lie B hB, hvw, mem_orthogonal_span_singleton_iff.mp hw₁.2,
        zero_smul, one_smul, sub_zero] at hbr
      have hmem : bivectorLie B hB z w₁ ∈ g := by
        convert g.sub_mem (g.sub_mem hbr (g.smul_mem (B z w₁) (horth_orth v w hv_orth hw_orth)))
          (g.neg_mem (g.smul_mem (B z w) (horth_orth v w₁ hv_orth hw₁.1))) using 1
        module
      exact hmem
    let Su : Submodule K V := K ∙ u; let Sv : Submodule K V := K ∙ v
    let Sw : Submodule K V := K ∙ w; let S : Submodule K V := Su ⊔ Sv ⊔ Sw
    let U : Submodule K V := B.orthogonal S
    have hU_eq : U = B.orthogonal (K ∙ u) ⊓ B.orthogonal (K ∙ v) ⊓ B.orthogonal (K ∙ w) := by
      simp only [U, S, Su, Sv, Sw, orthogonal, Submodule.orthogonalBilin_sup]
    have hU_dim : 2 ≤ finrank K U := by
      have hv0 : v ≠ 0 := fun h ↦ hv_not_ku (h ▸ Submodule.zero_mem _)
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hvw
      have hs1 := Submodule.finrank_sup_add_finrank_inf_eq Su Sv
      have hs2 := Submodule.finrank_sup_add_finrank_inf_eq (Su ⊔ Sv) Sw
      have hu1 : finrank K Su = 1 := finrank_span_singleton hu0
      have hv1 : finrank K Sv = 1 := finrank_span_singleton hv0
      have hw1 : finrank K Sw = 1 := finrank_span_singleton hw0
      have hS : finrank K S ≤ 3 := by dsimp [S]; omega
      rw [show finrank K U = finrank K V - finrank K S from B.finrank_orthogonal hnd S]; omega
    obtain ⟨a, haU, haa⟩ : ∃ a ∈ U, B a a ≠ 0 := by
      by_contra! hzero
      have hle := le_orthogonal_self_of_forall_self_eq_zero hB hzero
      dsimp only [U] at hle; rw [B.orthogonal_orthogonal hnd hB.isRefl S] at hle
      have hU_le_ku : U ≤ K ∙ u := fun x hx ↦ by
        obtain ⟨y, hy12, z', hz', rfl⟩ := Submodule.mem_sup.mp (hle hx)
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hy12
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
        obtain ⟨c₃, rfl⟩ := Submodule.mem_span_singleton.mp hz'
        have hxU := hU_eq ▸ hx
        have hvu : B v u = 0 := hB.eq u v ▸ mem_orthogonal_span_singleton_iff.mp hv_orth
        have hwu : B w u = 0 := hB.eq u w ▸ mem_orthogonal_span_singleton_iff.mp hw_orth
        have hc₃ : c₃ = 0 := by
          simpa [map_add, map_smul, hvu, hvv, hvw] using
            mem_orthogonal_span_singleton_iff.mp hxU.1.2
        have hc₂ : c₂ = 0 := by
          simpa [hc₃, map_add, map_smul, hwu, hB.eq w v, hvw] using
            mem_orthogonal_span_singleton_iff.mp hxU.2
        rw [hc₂, hc₃, zero_smul, zero_smul, add_zero, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
      have := Submodule.finrank_mono hU_le_ku; rw [finrank_span_singleton hu0] at this; omega
    have haU' := hU_eq ▸ haU
    have haw : bivectorLie B hB a w ∈ g := horth_orth a w haU'.1.1 hw_orth
    have hzw : bivectorLie B hB z w ∈ g := by
      have hbr := g.lie_mem (hz_orth_v a haU'.1) haw
      have haw_val : B a w = 0 := hB.eq w a ▸ mem_orthogonal_span_singleton_iff.mp haU'.2
      rw [bivectorLie_lie B hB, haw_val, zero_smul, sub_zero, bivectorLie_self B, smul_zero,
        add_zero] at hbr
      have hmem : B a a • bivectorLie B hB z w ∈ g := by
        convert g.sub_mem hbr (g.smul_mem (-(B z a)) haw) using 1; module
      exact (g.smul_mem_iff haa).mp hmem
    have hz_orth : ∀ y ∈ B.orthogonal (K ∙ u), bivectorLie B hB z y ∈ g := fun y hy ↦ by
      let c : K := B v y; let y' : V := y - c • w
      have hy'_mem : y' ∈ B.orthogonal (K ∙ u) ⊓ B.orthogonal (K ∙ v) :=
        ⟨(B.orthogonal (K ∙ u)).sub_mem hy ((B.orthogonal (K ∙ u)).smul_mem c hw_orth),
          mem_orthogonal_span_singleton_iff.mpr (by simp [y', c, hvw])⟩
      rw [show y = y' + c • w by simp [y'], bivectorLie_add_right B, bivectorLie_smul_right B]
      exact g.add_mem (hz_orth_v y' hy'_mem) (g.smul_mem c hzw)
    exact eq_top_of_forall_bivectorLie_mem hB hnd fun a b ↦ by
      let ca := B u a; let cb := B u b; let a' := a - ca • z; let b' := b - cb • z
      have ha' : a' ∈ B.orthogonal (K ∙ u) :=
        mem_orthogonal_span_singleton_iff.mpr (by simp [a', ca, huz])
      have hb' : b' ∈ B.orthogonal (K ∙ u) :=
        mem_orthogonal_span_singleton_iff.mpr (by simp [b', cb, huz])
      rw [show a = a' + ca • z by simp [a'], show b = b' + cb • z by simp [b']]
      simp only [bivectorLie_add_left B, bivectorLie_add_right B, bivectorLie_smul_left B,
        bivectorLie_smul_right B, bivectorLie_self B, smul_zero, add_zero]
      exact g.add_mem (g.add_mem (horth_orth a' b' ha' hb')
        (g.smul_mem cb (by rw [bivectorLie_swap B]; exact g.neg_mem (hz_orth a' ha'))))
        (g.smul_mem ca (hz_orth b' hb'))
  · exact eq_top_of_bivectorLie_v_all hB hnd hvv hv_all

private theorem lorentz_parabolic_dichotomy_witness :
    let B : BilinForm ℚ (Fin 4 → ℚ) :=
      LinearMap.mk₂ ℚ (fun x y ↦ x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
        (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    let hB : B.IsSymm := ⟨fun _ _ ↦ by simp only [B, LinearMap.mk₂_apply]; ring⟩
    let u : Fin 4 → ℚ := ![1, 1, 0, 0]
    ∃ hu : B u u = 0,
      isotropicParabolic B u < ⊤ ∧
      (∀ w ∈ B.orthogonal (ℚ ∙ u), B w w = 0 → w ∈ ℚ ∙ u) ∧
      (∀ g : LieSubalgebra ℚ (skewAdjointLieSubalgebra B),
        isotropicHorospherical B hB (B.orthogonal (ℚ ∙ u)) u hu le_rfl ≤ g →
          g = ⊤ ∨ g ≤ isotropicParabolic B u) := by
  intro B hB u; have hu : B u u = 0 := by simp [B, u]
  have hnd : B.Nondegenerate := by
    let hb := Pi.basisFun ℚ (Fin 4)
    have ho : B.iIsOrtho hb := fun i j hij ↦ by
      change B (Pi.basisFun ℚ (Fin 4) i) (Pi.basisFun ℚ (Fin 4) j) = 0
      fin_cases i <;> fin_cases j <;> simp_all [B, Pi.basisFun_apply]
    exact (ho.nondegenerate_iff_not_isOrtho_basis_self B hb).mpr fun i ↦ by
      change B (Pi.basisFun ℚ (Fin 4) i) (Pi.basisFun ℚ (Fin 4) i) ≠ 0
      fin_cases i <;> norm_num [B, Pi.basisFun_apply]
  have hani : ∀ w ∈ B.orthogonal (ℚ ∙ u), B w w = 0 → w ∈ ℚ ∙ u := fun w hw hww ↦ by
    have h01 : w 0 = w 1 :=
      sub_eq_zero.mp (by simpa [B, u] using mem_orthogonal_span_singleton_iff.mp hw)
    have hsq : w 2 ^ 2 + w 3 ^ 2 = 0 := by
      have hww' : w 0 * w 0 - w 1 * w 1 - w 2 * w 2 - w 3 * w 3 = 0 := by simpa [B] using hww
      rw [h01] at hww'; linear_combination -hww'
    have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
    have hw3 : w 3 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
    refine Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩
    ext i; fin_cases i <;> simp [u, h01, hw2, hw3]
  refine ⟨hu, isotropicParabolic_lt_top hB hnd (by simp) (by simp [u]), hani, fun g hg ↦
    eq_top_or_le_isotropicParabolic_of_anisotropic_orthogonal hB hnd hu hani hg⟩

end FieldDichotomy

end ParabolicDichotomy

end PaperLib.LinearMap.BilinForm
