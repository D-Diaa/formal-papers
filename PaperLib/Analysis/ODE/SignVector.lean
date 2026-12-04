/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Sign Vectors, Positive-Orthant Logarithms, and Log-Linear Subspace Intersections

Coordinatewise positive-orthant logarithm and exponential maps, integer-valued coordinate sign
vectors, standard `dotProduct` orthogonal complements on finite species spaces `σ → ℝ`, linearly
independent subspace coset intersections, and the Birch--Feinberg--Craciun--Müller--Regensburger
sign-vector criterion characterizing when an affine coset `c* + S` and a log-linear manifold
`{c > 0 | log c - log c* ∈ W}` intersect in more than one strictly positive state:

1. **Positive orthant, `posLog`, and `posExp`**: `PaperLib.ODE.posOrthant`, `PaperLib.ODE.posLog`,
   `PaperLib.ODE.posExp`, mutual inverse laws between `ℝ^σ` and `ℝ_{>0}^σ`,
   multiplicative-to-additive homomorphism identities, and injectivity on
   `PaperLib.ODE.posOrthant`.
2. **Coordinatewise sign vectors and subspace sign sets**: `PaperLib.ODE.realSignInt`,
   `PaperLib.ODE.signVec`, `PaperLib.ODE.subspaceSignSet`, positive-scalar invariance, strict
   monotonicity preservation between `posLog c - posLog c*` and `c - c*` on
   `PaperLib.ODE.posOrthant`, and positive product lemmas.
3. **Standard `dotProduct` orthogonal complement and independent coset intersections**:
   `PaperLib.ODE.orthCompl` on `σ → ℝ` (`[Fintype σ]`), dimension formula, direct-sum
   complementation `IsCompl W (orthCompl W)`, double-orthogonal involution
   `orthCompl (orthCompl W) = W`, De Morgan lattice duality
   `orthCompl (⨆ i, U i) = ⨅ i, orthCompl (U i)`, dimension-sum characterization
   `PaperLib.ODE.iSupIndep_iff_sum_finrank_eq`, and simultaneous orthogonal-coset solvability
   `PaperLib.ODE.exists_forall_sub_mem_orthCompl_of_iSupIndep`.
4. **Secant scaling and sign-vector log-linear intersection theorem**: coordinatewise positive
   secant factor `PaperLib.ODE.exists_pos_mul_sub_eq_posLog_sub` and the exact necessary and
   sufficient sign-vector criteria `PaperLib.ODE.exists_pos_ne_sub_mem_and_posLog_sub_mem_iff` and
   `PaperLib.ODE.forall_pos_eq_of_sub_mem_of_posLog_sub_mem_iff`.
5. **Concrete `Fin 2` sharpness**: `PaperLib.ODE.subspaceSignSet_inf_ne_inter_fin2` showing
   `subspaceSignSet (W₁ ⊓ W₂) ≠ subspaceSignSet W₁ ∩ subspaceSignSet W₂` on `span {(1, 1)}` and
   `span {(2, 1)}` (with private `Fin 2` non-uniqueness and uniqueness sanity checks).

## Main definitions

- `PaperLib.ODE.posOrthant`, `PaperLib.ODE.posLog`, `PaperLib.ODE.posExp`.
- `PaperLib.ODE.realSignInt`, `PaperLib.ODE.signVec`, `PaperLib.ODE.subspaceSignSet`.
- `PaperLib.ODE.orthCompl`.

## Main results

- `PaperLib.ODE.posOrthant_def`, `PaperLib.ODE.mem_posOrthant_iff`,
  `PaperLib.ODE.one_mem_posOrthant`.
- `PaperLib.ODE.posLog_def`, `PaperLib.ODE.posLog_apply`, `PaperLib.ODE.posExp_def`,
  `PaperLib.ODE.posExp_apply`, `PaperLib.ODE.posExp_mem_posOrthant`,
  `PaperLib.ODE.posLog_posExp`, `PaperLib.ODE.posExp_posLog`, `PaperLib.ODE.posLog_one`,
  `PaperLib.ODE.posExp_zero`, `PaperLib.ODE.posExp_add`, `PaperLib.ODE.posLog_mul`,
  `PaperLib.ODE.posLog_div`, `PaperLib.ODE.posLog_injOn`, `PaperLib.ODE.posLog_eq_iff`.
- `PaperLib.ODE.realSignInt_def`, `PaperLib.ODE.realSignInt_of_pos`,
  `PaperLib.ODE.realSignInt_of_neg`, `PaperLib.ODE.realSignInt_zero`,
  `PaperLib.ODE.realSignInt_eq_zero_iff`, `PaperLib.ODE.realSignInt_eq_one_iff`,
  `PaperLib.ODE.realSignInt_eq_neg_one_iff`, `PaperLib.ODE.realSignInt_neg`,
  `PaperLib.ODE.realSignInt_mul_pos`, `PaperLib.ODE.mul_pos_of_realSignInt_eq_of_ne_zero`.
- `PaperLib.ODE.signVec_def`, `PaperLib.ODE.signVec_apply`, `PaperLib.ODE.signVec_zero`,
  `PaperLib.ODE.signVec_eq_zero_iff`, `PaperLib.ODE.signVec_neg`,
  `PaperLib.ODE.signVec_smul_of_pos`, `PaperLib.ODE.signVec_posLog_sub_eq_signVec_sub`.
- `PaperLib.ODE.subspaceSignSet_def`, `PaperLib.ODE.mem_subspaceSignSet_iff`,
  `PaperLib.ODE.zero_mem_subspaceSignSet`.
- `PaperLib.ODE.orthCompl_def`, `PaperLib.ODE.mem_orthCompl_iff`, `PaperLib.ODE.orthCompl_bot`,
  `PaperLib.ODE.orthCompl_top`, `PaperLib.ODE.orthCompl_antitone`,
  `PaperLib.ODE.inf_orthCompl_eq_bot`, `PaperLib.ODE.finrank_add_finrank_orthCompl`,
  `PaperLib.ODE.sup_orthCompl_eq_top`, `PaperLib.ODE.isCompl_orthCompl`,
  `PaperLib.ODE.orthCompl_orthCompl`, `PaperLib.ODE.orthCompl_sup`,
  `PaperLib.ODE.orthCompl_iSup`, `PaperLib.ODE.iSupIndep_iff_sum_finrank_eq`,
  `PaperLib.ODE.exists_forall_sub_mem_orthCompl_of_iSupIndep`.
- `PaperLib.ODE.exists_pos_mul_sub_eq_posLog_sub`,
  `PaperLib.ODE.exists_pos_ne_sub_mem_and_posLog_sub_mem_iff`,
  `PaperLib.ODE.forall_pos_eq_of_sub_mem_of_posLog_sub_mem_iff`.
- `PaperLib.ODE.subspaceSignSet_inf_ne_inter_fin2`.

## References

- Martin Feinberg, *Chemical reaction network structure and the stability of complex isothermal
  reactors - I. The deficiency zero and deficiency one theorems*, Chemical Engineering Science
  **42** (1987), no. 10, 2229–2268. DOI `10.1016/0009-2509(87)80099-4`.
- Martin Feinberg, *Multiple steady states for chemical reaction networks of deficiency one*,
  Archive for Rational Mechanics and Analysis **132** (1995), no. 4, 371–406.
  DOI `10.1007/bf00375615`.
- Stefan Müller and Georg Regensburger, *Generalized Mass Action Systems: Complex Balancing
  Equilibria and Sign Vectors of the Stoichiometric and Kinetic-Order Subspaces*, SIAM Journal
  on Applied Mathematics **72** (2012), no. 6, 1926–1947. DOI `10.1137/110847056`.
- Martin Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer, 2019.
  DOI `10.1007/978-3-030-03858-8`.
-/

public section

open Finset Matrix Set

namespace PaperLib.ODE

/-! ## Positive Orthant, Coordinatewise `posLog`, and Coordinatewise `posExp` -/

section PosOrthant

/-- The strictly positive orthant `ℝ_{>0}^σ = {c : σ → ℝ | ∀ i, 0 < c i}`. -/
@[expose]
def posOrthant (σ : Type*) : Set (σ → ℝ) := {c | ∀ i, 0 < c i}

/-- Definitional unfolding of `PaperLib.ODE.posOrthant`. -/
theorem posOrthant_def (σ : Type*) : posOrthant σ = {c | ∀ i, 0 < c i} := rfl

/-- Membership in `PaperLib.ODE.posOrthant σ` is coordinatewise strict positivity. -/
@[grind =]
theorem mem_posOrthant_iff {σ : Type*} {c : σ → ℝ} : c ∈ posOrthant σ ↔ ∀ i, 0 < c i := Iff.rfl

/-- The constant-one vector `i ↦ 1` lies in `PaperLib.ODE.posOrthant σ`. -/
theorem one_mem_posOrthant {σ : Type*} : (fun _ : σ ↦ (1 : ℝ)) ∈ posOrthant σ :=
  fun _ ↦ zero_lt_one

/-- Coordinatewise natural logarithm `i ↦ Real.log (c i)` on `σ → ℝ`. -/
@[expose]
noncomputable def posLog {σ : Type*} (c : σ → ℝ) : σ → ℝ := fun i ↦ Real.log (c i)

/-- Coordinatewise exponential `i ↦ Real.exp (u i)` mapping `σ → ℝ` into
`PaperLib.ODE.posOrthant σ`. -/
@[expose]
noncomputable def posExp {σ : Type*} (u : σ → ℝ) : σ → ℝ := fun i ↦ Real.exp (u i)

/-- Definitional unfolding of `PaperLib.ODE.posLog`. -/
theorem posLog_def {σ : Type*} (c : σ → ℝ) : posLog c = fun i ↦ Real.log (c i) := rfl

/-- Coordinate evaluation of `PaperLib.ODE.posLog`. -/
@[simp, grind =]
theorem posLog_apply {σ : Type*} (c : σ → ℝ) (i : σ) : posLog c i = Real.log (c i) := rfl

/-- Definitional unfolding of `PaperLib.ODE.posExp`. -/
theorem posExp_def {σ : Type*} (u : σ → ℝ) : posExp u = fun i ↦ Real.exp (u i) := rfl

/-- Coordinate evaluation of `PaperLib.ODE.posExp`. -/
@[simp, grind =]
theorem posExp_apply {σ : Type*} (u : σ → ℝ) (i : σ) : posExp u i = Real.exp (u i) := rfl

/-- Every coordinatewise exponential vector `posExp u` belongs to `PaperLib.ODE.posOrthant σ`. -/
theorem posExp_mem_posOrthant {σ : Type*} (u : σ → ℝ) : posExp u ∈ posOrthant σ :=
  fun i ↦ Real.exp_pos (u i)

/-- `posLog` is a left inverse to `posExp` on all of `σ → ℝ`. -/
@[simp, grind =]
theorem posLog_posExp {σ : Type*} (u : σ → ℝ) : posLog (posExp u) = u :=
  funext fun i ↦ Real.log_exp (u i)

/-- `posExp` is a right inverse to `posLog` on the strictly positive orthant
`PaperLib.ODE.posOrthant σ`. -/
@[grind =]
theorem posExp_posLog {σ : Type*} {c : σ → ℝ} (hc : c ∈ posOrthant σ) : posExp (posLog c) = c :=
  funext fun i ↦ Real.exp_log (hc i)

/-- Coordinatewise logarithm of the all-ones vector `1 : σ → ℝ` is `0`. -/
@[simp, grind =]
theorem posLog_one {σ : Type*} : posLog (1 : σ → ℝ) = 0 :=
  funext fun _ ↦ Real.log_one

/-- Coordinatewise exponential of `0 : σ → ℝ` is the all-ones vector `1`. -/
@[simp, grind =]
theorem posExp_zero {σ : Type*} : posExp (0 : σ → ℝ) = 1 :=
  funext fun _ ↦ Real.exp_zero

/-- Coordinatewise exponential converts vector addition into pointwise multiplication. -/
@[grind =]
theorem posExp_add {σ : Type*} (u v : σ → ℝ) : posExp (u + v) = posExp u * posExp v :=
  funext fun i ↦ Real.exp_add (u i) (v i)

/-- Coordinatewise logarithm converts pointwise multiplication on `PaperLib.ODE.posOrthant σ` into
vector addition. -/
@[grind =]
theorem posLog_mul {σ : Type*} {a b : σ → ℝ} (ha : a ∈ posOrthant σ) (hb : b ∈ posOrthant σ) :
    posLog (a * b) = posLog a + posLog b :=
  funext fun i ↦ Real.log_mul (ha i).ne' (hb i).ne'

/-- Coordinatewise logarithm converts pointwise division on `PaperLib.ODE.posOrthant σ` into
vector subtraction. -/
@[grind =]
theorem posLog_div {σ : Type*} {a b : σ → ℝ} (ha : a ∈ posOrthant σ) (hb : b ∈ posOrthant σ) :
    posLog (a / b) = posLog a - posLog b :=
  funext fun i ↦ Real.log_div (ha i).ne' (hb i).ne'

/-- `PaperLib.ODE.posLog` is injective on `PaperLib.ODE.posOrthant σ`. -/
theorem posLog_injOn {σ : Type*} : Set.InjOn (posLog (σ := σ)) (posOrthant σ) :=
  fun _ ha _ hb hab ↦ by rw [← posExp_posLog ha, ← posExp_posLog hb, hab]

/-- On `PaperLib.ODE.posOrthant σ`, two vectors have equal `posLog` if and only if they are
equal. -/
@[grind =]
theorem posLog_eq_iff {σ : Type*} {a b : σ → ℝ} (ha : a ∈ posOrthant σ) (hb : b ∈ posOrthant σ) :
    posLog a = posLog b ↔ a = b :=
  ⟨fun h ↦ posLog_injOn ha hb h, fun h ↦ h ▸ rfl⟩

end PosOrthant

/-! ## Coordinatewise Sign Vectors and Subspace Sign Sets -/

section SignVectors

/-- Integer sign `{ -1, 0, 1 } ⊆ ℤ` of a real scalar `x : ℝ`. -/
@[expose]
noncomputable def realSignInt (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `PaperLib.ODE.realSignInt`. -/
theorem realSignInt_def (x : ℝ) :
    realSignInt x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- A strictly positive real number has integer sign `1`. -/
@[grind =]
theorem realSignInt_of_pos {x : ℝ} (hx : 0 < x) : realSignInt x = 1 := by
  simp [realSignInt_def, hx]

/-- A strictly negative real number has integer sign `-1`. -/
@[grind =]
theorem realSignInt_of_neg {x : ℝ} (hx : x < 0) : realSignInt x = -1 := by
  simp [realSignInt_def, not_lt_of_gt hx, hx]

/-- Zero has integer sign `0`. -/
@[simp, grind =]
theorem realSignInt_zero : realSignInt 0 = 0 := by
  simp [realSignInt_def]

/-- `realSignInt x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem realSignInt_eq_zero_iff {x : ℝ} : realSignInt x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSignInt_of_neg hx, hx.ne]
  · simp
  · simp [realSignInt_of_pos hx, hx.ne']

/-- `realSignInt x = 1` if and only if `0 < x`. -/
@[simp, grind =]
theorem realSignInt_eq_one_iff {x : ℝ} : realSignInt x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSignInt_of_neg hx, not_lt_of_gt hx]
  · simp
  · simp [realSignInt_of_pos hx, hx]

/-- `realSignInt x = -1` if and only if `x < 0`. -/
@[simp, grind =]
theorem realSignInt_eq_neg_one_iff {x : ℝ} : realSignInt x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSignInt_of_neg hx, hx]
  · simp
  · simp [realSignInt_of_pos hx, not_lt_of_gt hx]

/-- `realSignInt` commutes with negation. -/
@[simp, grind =]
theorem realSignInt_neg (x : ℝ) : realSignInt (-x) = -realSignInt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSignInt_of_neg hx, realSignInt_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [realSignInt_of_pos hx, realSignInt_of_neg (neg_lt_zero.mpr hx)]

/-- Scaling by a strictly positive real constant `0 < a` preserves `realSignInt`. -/
@[grind =]
theorem realSignInt_mul_pos {a x : ℝ} (ha : 0 < a) : realSignInt (a * x) = realSignInt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSignInt_of_neg hx, realSignInt_of_neg (mul_neg_of_pos_of_neg ha hx)]
  · simp
  · rw [realSignInt_of_pos hx, realSignInt_of_pos (mul_pos ha hx)]

/-- Two reals with identical integer sign and `x ≠ 0` have strictly positive product `0 < x * y`. -/
theorem mul_pos_of_realSignInt_eq_of_ne_zero {x y : ℝ} (hs : realSignInt x = realSignInt y)
    (hx : x ≠ 0) : 0 < x * y := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hy_neg : y < 0 := realSignInt_eq_neg_one_iff.mp (hs.symm.trans (realSignInt_of_neg hx_neg))
    exact mul_pos_of_neg_of_neg hx_neg hy_neg
  · have hy_pos : 0 < y := realSignInt_eq_one_iff.mp (hs.symm.trans (realSignInt_of_pos hx_pos))
    exact mul_pos hx_pos hy_pos

/-- Coordinatewise integer sign vector `i ↦ realSignInt (v i) ∈ {-1, 0, 1}^σ`. -/
@[expose]
noncomputable def signVec {σ : Type*} (v : σ → ℝ) : σ → ℤ := fun i ↦ realSignInt (v i)

/-- Definitional unfolding of `PaperLib.ODE.signVec`. -/
theorem signVec_def {σ : Type*} (v : σ → ℝ) : signVec v = fun i ↦ realSignInt (v i) := rfl

/-- Coordinate evaluation of `PaperLib.ODE.signVec`. -/
@[simp, grind =]
theorem signVec_apply {σ : Type*} (v : σ → ℝ) (i : σ) : signVec v i = realSignInt (v i) := rfl

/-- The zero vector has zero sign vector. -/
@[simp, grind =]
theorem signVec_zero {σ : Type*} : signVec (0 : σ → ℝ) = 0 :=
  funext fun _ ↦ realSignInt_zero

/-- A vector has zero sign vector if and only if it is the zero vector. -/
@[simp, grind =]
theorem signVec_eq_zero_iff {σ : Type*} {v : σ → ℝ} : signVec v = 0 ↔ v = 0 := by
  simp [funext_iff]

/-- `signVec` commutes with vector negation. -/
@[simp, grind =]
theorem signVec_neg {σ : Type*} (v : σ → ℝ) : signVec (-v) = -signVec v :=
  funext fun i ↦ realSignInt_neg (v i)

/-- Positive scalar multiplication preserves `signVec`. -/
@[grind =]
theorem signVec_smul_of_pos {σ : Type*} {a : ℝ} (ha : 0 < a) (v : σ → ℝ) :
    signVec (a • v) = signVec v :=
  funext fun _ ↦ realSignInt_mul_pos ha

/-- Strict monotonicity of `Real.log` on `(0, ∞)` ensures that `posLog c - posLog cStar` and
`c - cStar` have identical coordinatewise sign vectors for all `c, cStar ∈ posOrthant σ`. -/
theorem signVec_posLog_sub_eq_signVec_sub {σ : Type*} {c cStar : σ → ℝ}
    (hc : c ∈ posOrthant σ) (hcStar : cStar ∈ posOrthant σ) :
    signVec (posLog c - posLog cStar) = signVec (c - cStar) := by
  ext i
  simp only [signVec_apply, Pi.sub_apply, posLog_apply]
  rcases lt_trichotomy (c i) (cStar i) with hlt | heq | hgt
  · have hlog : Real.log (c i) < Real.log (cStar i) := Real.log_lt_log (hc i) hlt
    rw [realSignInt_of_neg (sub_neg.mpr hlog), realSignInt_of_neg (sub_neg.mpr hlt)]
  · simp [heq]
  · have hlog : Real.log (cStar i) < Real.log (c i) := Real.log_lt_log (hcStar i) hgt
    rw [realSignInt_of_pos (sub_pos.mpr hlog), realSignInt_of_pos (sub_pos.mpr hgt)]

/-- The set of coordinatewise sign vectors realized by elements of a linear subspace
`W ≤ (σ → ℝ)`. -/
@[expose]
noncomputable def subspaceSignSet {σ : Type*} (W : Submodule ℝ (σ → ℝ)) : Set (σ → ℤ) :=
  signVec '' (W : Set (σ → ℝ))

/-- Definitional unfolding of `PaperLib.ODE.subspaceSignSet`. -/
theorem subspaceSignSet_def {σ : Type*} (W : Submodule ℝ (σ → ℝ)) :
    subspaceSignSet W = signVec '' (W : Set (σ → ℝ)) := rfl

/-- Membership in `PaperLib.ODE.subspaceSignSet W` means realization as `signVec w` for some
`w ∈ W`. -/
@[grind =]
theorem mem_subspaceSignSet_iff {σ : Type*} {W : Submodule ℝ (σ → ℝ)} {s : σ → ℤ} :
    s ∈ subspaceSignSet W ↔ ∃ w ∈ W, signVec w = s :=
  Set.mem_image _ _ _

/-- Every linear subspace realizes the zero sign vector `0 : σ → ℤ`. -/
theorem zero_mem_subspaceSignSet {σ : Type*} (W : Submodule ℝ (σ → ℝ)) :
    (0 : σ → ℤ) ∈ subspaceSignSet W :=
  ⟨0, W.zero_mem, signVec_zero⟩

end SignVectors

/-! ## Standard `dotProduct` Orthogonal Complement and Independent Subspaces -/

section OrthCompl

variable {σ : Type*} [Fintype σ]

/-- The orthogonal complement `{u : σ → ℝ | ∀ w ∈ W, w ⬝ᵥ u = 0}` of a subspace
`W : Submodule ℝ (σ → ℝ)` with respect to the standard Euclidean `dotProduct`. -/
@[expose]
def orthCompl (W : Submodule ℝ (σ → ℝ)) : Submodule ℝ (σ → ℝ) where
  carrier := {u : σ → ℝ | ∀ w ∈ W, w ⬝ᵥ u = 0}
  add_mem' {u v} hu hv w hw := by rw [dotProduct_add, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := dotProduct_zero w
  smul_mem' c {u} hu w hw := by rw [dotProduct_smul, hu w hw, smul_zero]

/-- Underlying set of `PaperLib.ODE.orthCompl W`. -/
theorem orthCompl_def (W : Submodule ℝ (σ → ℝ)) :
    (orthCompl W : Set (σ → ℝ)) = {u : σ → ℝ | ∀ w ∈ W, w ⬝ᵥ u = 0} := rfl

/-- Membership in `PaperLib.ODE.orthCompl W` means vanishing `dotProduct` against all `w ∈ W`. -/
@[grind =]
theorem mem_orthCompl_iff {W : Submodule ℝ (σ → ℝ)} {u : σ → ℝ} :
    u ∈ orthCompl W ↔ ∀ w ∈ W, w ⬝ᵥ u = 0 := Iff.rfl

private lemma eq_zero_of_dotProduct_self_eq_zero {u : σ → ℝ} (hu : u ⬝ᵥ u = 0) : u = 0 := by
  have hsum : ∀ i ∈ (Finset.univ : Finset σ), u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp hu
  exact funext fun i ↦ mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

private def dotBilin : LinearMap.BilinForm ℝ (σ → ℝ) :=
  LinearMap.mk₂ ℝ dotProduct add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

private lemma orthCompl_eq_bilinOrthogonal (W : Submodule ℝ (σ → ℝ)) :
    orthCompl W = (dotBilin (σ := σ)).orthogonal W := by
  ext u
  rfl

/-- The orthogonal complement of the zero subspace `⊥` is the whole space `⊤`. -/
@[simp, grind =]
theorem orthCompl_bot : orthCompl (⊥ : Submodule ℝ (σ → ℝ)) = ⊤ := by
  ext u
  simp [mem_orthCompl_iff]

/-- The orthogonal complement of the whole space `⊤` is the zero subspace `⊥`. -/
@[simp, grind =]
theorem orthCompl_top : orthCompl (⊤ : Submodule ℝ (σ → ℝ)) = ⊥ := by
  ext u
  simp only [mem_orthCompl_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ eq_zero_of_dotProduct_self_eq_zero (h u), fun h ↦ by simp [h]⟩

/-- `PaperLib.ODE.orthCompl` reverses submodule inclusion. -/
theorem orthCompl_antitone : Antitone (orthCompl (σ := σ)) :=
  fun _ _ hUV _ hu w hw ↦ hu w (hUV hw)

/-- Any subspace `W ≤ (σ → ℝ)` has trivial intersection with its `dotProduct` orthogonal
complement. -/
theorem inf_orthCompl_eq_bot (W : Submodule ℝ (σ → ℝ)) : W ⊓ orthCompl W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro u ⟨huW, huO⟩
  exact eq_zero_of_dotProduct_self_eq_zero (huO u huW)

/-- Dimension-sum identity `dim W + dim W^⊥ = |σ|` on `σ → ℝ`. -/
theorem finrank_add_finrank_orthCompl (W : Submodule ℝ (σ → ℝ)) :
    Module.finrank ℝ W + Module.finrank ℝ (orthCompl W) = Fintype.card σ := by
  have hker : LinearMap.ker (dotBilin (σ := σ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have huu : u ⬝ᵥ u = 0 := by simpa [dotBilin] using DFunLike.congr_fun hu u
    exact eq_zero_of_dotProduct_self_eq_zero huu
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := dotBilin (σ := σ)) W
  rw [← orthCompl_eq_bilinOrthogonal W, hker, inf_bot_eq, Module.finrank_pi ℝ] at hdim
  simpa using hdim

/-- Every subspace `W ≤ (σ → ℝ)` and its orthogonal complement span `⊤`. -/
theorem sup_orthCompl_eq_top (W : Submodule ℝ (σ → ℝ)) : W ⊔ orthCompl W = ⊤ := by
  refine Submodule.eq_top_of_disjoint W (orthCompl W) ?_
    (disjoint_iff.mpr (inf_orthCompl_eq_bot W))
  rw [Module.finrank_pi ℝ, finrank_add_finrank_orthCompl W]

/-- Every subspace `W ≤ (σ → ℝ)` and `orthCompl W` form complementary submodules (`IsCompl`). -/
theorem isCompl_orthCompl (W : Submodule ℝ (σ → ℝ)) : IsCompl W (orthCompl W) :=
  IsCompl.of_eq (inf_orthCompl_eq_bot W) (sup_orthCompl_eq_top W)

/-- Double orthogonal complement involution `(W^⊥)^⊥ = W` on `σ → ℝ`. -/
@[simp, grind =]
theorem orthCompl_orthCompl (W : Submodule ℝ (σ → ℝ)) : orthCompl (orthCompl W) = W := by
  have hle : W ≤ orthCompl (orthCompl W) := fun w hw u hu ↦ by
    rw [dotProduct_comm, hu w hw]
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (orthCompl (orthCompl W)) := by
    have h1 := finrank_add_finrank_orthCompl W
    have h2 := finrank_add_finrank_orthCompl (orthCompl W)
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

private def kerDotRight (z : σ → ℝ) : Submodule ℝ (σ → ℝ) where
  carrier := {w : σ → ℝ | w ⬝ᵥ z = 0}
  add_mem' {u v} hu hv := by change (u + v) ⬝ᵥ z = 0; rw [add_dotProduct, hu, hv, add_zero]
  zero_mem' := zero_dotProduct z
  smul_mem' c {u} hu := by change (c • u) ⬝ᵥ z = 0; rw [smul_dotProduct, hu, smul_zero]

private lemma mem_orthCompl_iff_le_kerDotRight {W : Submodule ℝ (σ → ℝ)} {z : σ → ℝ} :
    z ∈ orthCompl W ↔ W ≤ kerDotRight z :=
  Iff.rfl

/-- Orthogonal complement converts binary submodule supremum `U ⊔ V` into infimum. -/
theorem orthCompl_sup (U V : Submodule ℝ (σ → ℝ)) :
    orthCompl (U ⊔ V) = orthCompl U ⊓ orthCompl V := by
  ext z
  simp only [Submodule.mem_inf, mem_orthCompl_iff_le_kerDotRight, sup_le_iff]

/-- Orthogonal complement converts an indexed submodule supremum `⨆ i, U i` into an indexed
infimum `⨅ i, orthCompl (U i)`. -/
theorem orthCompl_iSup {ι : Type*} (U : ι → Submodule ℝ (σ → ℝ)) :
    orthCompl (⨆ i, U i) = ⨅ i, orthCompl (U i) := by
  ext z
  simp only [Submodule.mem_iInf, mem_orthCompl_iff_le_kerDotRight, iSup_le_iff]

end OrthCompl

section IndepSubspaces

variable {σ : Type*} [Finite σ]

/-- A finite family of subspaces `U : ι → Submodule ℝ (σ → ℝ)` on a finite species type `σ` is
independent (`iSupIndep U`) if and only if the sum of the dimensions of the summands equals the
dimension of their supremum. -/
theorem iSupIndep_iff_sum_finrank_eq {ι : Type*} [Fintype ι]
    (U : ι → Submodule ℝ (σ → ℝ)) :
    iSupIndep U ↔ (∑ i, Module.finrank ℝ (U i)) = Module.finrank ℝ ↥(⨆ i, U i) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let f : (∀ i : ι, U i) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun x ↦ ∑ i : ι, (x i : σ → ℝ)
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.smul_sum] }
  have hrange : LinearMap.range f = ⨆ i, U i := by
    refine le_antisymm ?_ (iSup_le fun i u hu ↦ ?_)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun i _ ↦ le_iSup U i (x i).2
    · refine ⟨Pi.single (M := fun k ↦ U k) i ⟨u, hu⟩, ?_⟩
      change (∑ j : ι, (Pi.single (M := fun k ↦ U k) i ⟨u, hu⟩ j : σ → ℝ)) = u
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  have hinj_iff : iSupIndep U ↔ Function.Injective f := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    refine ⟨fun h ↦ ?_, fun h s v hv hsum i hi ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hx0 := h Finset.univ (fun i ↦ (x i : σ → ℝ)) (fun i _ ↦ (x i).2) hx
      ext i : 1
      exact Subtype.ext (hx0 i (Finset.mem_univ i))
    · let x : ∀ j : ι, U j := fun j ↦ if hj : j ∈ s then ⟨v j, hv j hj⟩ else 0
      have hfx : f x = 0 := by
        change (∑ j : ι, (x j : σ → ℝ)) = 0
        rw [← hsum, ← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [x, hj]
        · intro j _ hjs
          simp [x, hjs]
      have hx0 : x = 0 := h (hfx.trans f.map_zero.symm)
      have hxi : (x i : σ → ℝ) = 0 := congrArg (fun y : ∀ j : ι, U j ↦ (y i : σ → ℝ)) hx0
      simpa [x, hi] using hxi
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, Module.finrank_pi_fintype ℝ] at hdim
  rw [hinj_iff, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (S := LinearMap.ker f)]
  omega

end IndepSubspaces

section OrthComplCosets

variable {σ : Type*} [Fintype σ]

/-- If `U : ι → Submodule ℝ (σ → ℝ)` is an independent family of subspaces (`iSupIndep U`), then
for any family of shift vectors `w : ι → (σ → ℝ)` the affine orthogonal cosets
`w i + orthCompl (U i)` have nonempty simultaneous intersection. -/
theorem exists_forall_sub_mem_orthCompl_of_iSupIndep {ι : Type*}
    {U : ι → Submodule ℝ (σ → ℝ)} (hInd : iSupIndep U) (w : ι → (σ → ℝ)) :
    ∃ z : σ → ℝ, ∀ i, z - w i ∈ orthCompl (U i) := by
  classical
  let J := {i : ι // U i ≠ ⊥}
  let _ : Fintype J := hInd.fintypeNeBotOfFiniteDimensional
  let UJ : J → Submodule ℝ (σ → ℝ) := fun j ↦ U j.1
  have hind_dim : (∑ j : J, Module.finrank ℝ (UJ j)) = Module.finrank ℝ ↥(⨆ j, UJ j) :=
    (iSupIndep_iff_sum_finrank_eq UJ).mp (hInd.comp Subtype.val_injective)
  let π : (σ → ℝ) →ₗ[ℝ] ∀ j : J, (σ → ℝ) ⧸ orthCompl (UJ j) :=
    LinearMap.pi fun j ↦ (orthCompl (UJ j)).mkQ
  have hker_π : LinearMap.ker π = orthCompl (⨆ j, UJ j) := by
    rw [orthCompl_iSup]
    ext z
    simp [π, LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero]
  have hcod_dim :
      Module.finrank ℝ (∀ j : J, (σ → ℝ) ⧸ orthCompl (UJ j)) = ∑ j, Module.finrank ℝ (UJ j) := by
    rw [Module.finrank_pi_fintype ℝ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq := (orthCompl (UJ j)).finrank_quotient_add_finrank
    rw [Module.finrank_pi ℝ, ← finrank_add_finrank_orthCompl (UJ j)] at hq
    omega
  have hran_dim :
      Module.finrank ℝ (LinearMap.range π) =
        Module.finrank ℝ (∀ j : J, (σ → ℝ) ⧸ orthCompl (UJ j)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    have horth := finrank_add_finrank_orthCompl (⨆ j, UJ j)
    rw [hker_π, Module.finrank_pi ℝ] at hrn
    omega
  have hmem : (fun j : J ↦ Submodule.Quotient.mk (w j.1)) ∈ LinearMap.range π := by
    rw [Submodule.eq_top_of_finrank_eq hran_dim]
    trivial
  rcases hmem with ⟨z, hz⟩
  refine ⟨z, fun i ↦ ?_⟩
  by_cases hi : U i = ⊥
  · simp [hi]
  · have hzi := congrFun hz ⟨i, hi⟩
    simpa only [π, UJ, LinearMap.pi_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] using hzi

end OrthComplCosets

/-! ## Secant Scaling and the Sign-Vector Log-Linear Intersection Theorem -/

section SignVectorTheorem

/-- Coordinatewise secant scaling between `posLog c - posLog cStar` and `c - cStar` on the strictly
positive orthant: there exists a strictly positive weight vector `d : σ → ℝ` (`∀ i, 0 < d i`) such
that `posLog c i - posLog cStar i = d i * (c i - cStar i)` for every species `i : σ`. -/
theorem exists_pos_mul_sub_eq_posLog_sub {σ : Type*} {c cStar : σ → ℝ}
    (hc : c ∈ posOrthant σ) (hcStar : cStar ∈ posOrthant σ) :
    ∃ d : σ → ℝ, (∀ i, 0 < d i) ∧ ∀ i, posLog c i - posLog cStar i = d i * (c i - cStar i) := by
  classical
  refine ⟨fun i ↦ if c i = cStar i then (cStar i)⁻¹
      else (Real.log (c i) - Real.log (cStar i)) / (c i - cStar i),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    split_ifs with heq
    · exact inv_pos.mpr (hcStar i)
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact div_pos_of_neg_of_neg
          (sub_neg.mpr (Real.log_lt_log (hc i) hlt)) (sub_neg.mpr hlt)
      · exact div_pos
          (sub_pos.mpr (Real.log_lt_log (hcStar i) hgt)) (sub_pos.mpr hgt)
  · simp only [posLog_apply]
    split_ifs with heq
    · simp [heq]
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr heq)).symm

/-- **Birch--Feinberg--Craciun--Müller--Regensburger Sign-Vector Log-Linear Intersection Theorem**:
for any linear subspaces `S, W ≤ (σ → ℝ)`, there exist distinct strictly positive vectors
`c, cStar ∈ posOrthant σ` (`c ≠ cStar`) satisfying `c - cStar ∈ S` and
`posLog c - posLog cStar ∈ W` if and only if `subspaceSignSet S ∩ subspaceSignSet W ≠ {0}`. -/
theorem exists_pos_ne_sub_mem_and_posLog_sub_mem_iff {σ : Type*}
    (S W : Submodule ℝ (σ → ℝ)) :
    (∃ c ∈ posOrthant σ, ∃ cStar ∈ posOrthant σ,
      c ≠ cStar ∧ c - cStar ∈ S ∧ posLog c - posLog cStar ∈ W) ↔
      subspaceSignSet S ∩ subspaceSignSet W ≠ {(0 : σ → ℤ)} := by
  classical
  constructor
  · rintro ⟨c, hc, cStar, hcStar, hne, hS, hW⟩ h_eq
    have hs_mem : signVec (c - cStar) ∈ subspaceSignSet S ∩ subspaceSignSet W :=
      ⟨⟨c - cStar, hS, rfl⟩,
        ⟨posLog c - posLog cStar, hW, signVec_posLog_sub_eq_signVec_sub hc hcStar⟩⟩
    rw [h_eq, Set.mem_singleton_iff, signVec_eq_zero_iff, sub_eq_zero] at hs_mem
    exact hne hs_mem
  · intro h_ne_zero
    have h_sub : {(0 : σ → ℤ)} ⊆ subspaceSignSet S ∩ subspaceSignSet W :=
      Set.singleton_subset_iff.mpr ⟨zero_mem_subspaceSignSet S, zero_mem_subspaceSignSet W⟩
    obtain ⟨s, ⟨⟨v, hvS, hvs⟩, ⟨u, huW, hus⟩⟩, hs0⟩ :=
      Set.exists_of_ssubset (ssubset_of_subset_of_ne h_sub h_ne_zero.symm)
    rw [Set.mem_singleton_iff] at hs0
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hs0 (hvs.symm.trans signVec_zero)
    have hsign : ∀ i, realSignInt (v i) = realSignInt (u i) := fun i ↦
      (congrFun hvs i).trans (congrFun hus i).symm
    let cStar : σ → ℝ := fun i ↦ if v i = 0 then 1 else v i / (Real.exp (u i) - 1)
    let c : σ → ℝ := fun i ↦ if v i = 0 then 1 else Real.exp (u i) * cStar i
    have hcStar_pos : cStar ∈ posOrthant σ := fun i ↦ by
      dsimp only [cStar]
      split_ifs with hvi
      · exact zero_lt_one
      · rcases lt_or_gt_of_ne hvi with hv_neg | hv_pos
        · have hu_neg : u i < 0 :=
            realSignInt_eq_neg_one_iff.mp ((hsign i).symm.trans (realSignInt_of_neg hv_neg))
          exact div_pos_of_neg_of_neg hv_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hu_neg))
        · have hu_pos : 0 < u i :=
            realSignInt_eq_one_iff.mp ((hsign i).symm.trans (realSignInt_of_pos hv_pos))
          exact div_pos hv_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos))
    have hc_pos : c ∈ posOrthant σ := fun i ↦ by
      dsimp only [c]
      split_ifs with hvi
      · exact zero_lt_one
      · exact mul_pos (Real.exp_pos (u i)) (hcStar_pos i)
    have hdiff : c - cStar = v := by
      ext i
      simp only [Pi.sub_apply, c, cStar]
      split_ifs with hvi
      · simp [hvi]
      · have hu0 : u i ≠ 0 := by
          intro hu0
          have hvz : v i = 0 := by
            simpa [hu0] using hsign i
          exact hvi hvz
        have hexp_ne : Real.exp (u i) - 1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hu0 (Real.exp_injective (h.trans Real.exp_zero.symm))
        calc
          Real.exp (u i) * (v i / (Real.exp (u i) - 1)) - v i / (Real.exp (u i) - 1)
              = (Real.exp (u i) - 1) * (v i / (Real.exp (u i) - 1)) := by ring
          _ = v i := mul_div_cancel₀ (v i) hexp_ne
    have hlog_diff : posLog c - posLog cStar = u := by
      ext i
      simp only [Pi.sub_apply, posLog_apply, c]
      split_ifs with hvi
      · have hui : u i = 0 := by
          have h0 := (hsign i).symm
          rwa [hvi, realSignInt_zero, realSignInt_eq_zero_iff] at h0
        simp [cStar, hvi, hui]
      · rw [Real.log_mul (Real.exp_ne_zero (u i)) (hcStar_pos i).ne', Real.log_exp]
        ring
    refine ⟨c, hc_pos, cStar, hcStar_pos, ?_, hdiff.symm ▸ hvS, hlog_diff.symm ▸ huW⟩
    intro h_eq
    exact hv0 (hdiff.symm.trans (sub_eq_zero.mpr h_eq))

/-- Uniqueness form of the sign-vector log-linear intersection theorem: every pair
`c, cStar ∈ posOrthant σ` with `c - cStar ∈ S` and `posLog c - posLog cStar ∈ W` satisfies
`c = cStar` if and only if `subspaceSignSet S ∩ subspaceSignSet W = {0}`. -/
theorem forall_pos_eq_of_sub_mem_of_posLog_sub_mem_iff {σ : Type*}
    (S W : Submodule ℝ (σ → ℝ)) :
    (∀ c ∈ posOrthant σ, ∀ cStar ∈ posOrthant σ,
      c - cStar ∈ S → posLog c - posLog cStar ∈ W → c = cStar) ↔
      subspaceSignSet S ∩ subspaceSignSet W = {(0 : σ → ℤ)} := by
  rw [← not_ne_iff (a := subspaceSignSet S ∩ subspaceSignSet W),
    ← exists_pos_ne_sub_mem_and_posLog_sub_mem_iff]
  push Not
  refine forall₂_congr fun c _ ↦ forall₂_congr fun cStar _ ↦ ?_
  tauto

end SignVectorTheorem

/-! ## Concrete `Fin 2` Sharpness and Private Sanity-Check Witnesses -/

section Witnesses

private lemma span_singleton_one_one_inf_eq_bot {b₀ b₁ : ℝ} (hb : b₀ ≠ b₁) :
    Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![b₀, b₁]} = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨⟨a, rfl⟩, ⟨t, ht⟩⟩
  have h0 : t * b₀ = a := by simpa using congrFun ht 0
  have h1 : t * b₁ = a := by simpa using congrFun ht 1
  have ht0 : t = 0 := by
    have hdiff : t * (b₀ - b₁) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hb)
  have ha0 : a = 0 := by simp [← h0, ht0]
  simp [ha0]

private theorem signVec_posLog_inter_fin2_witness :
    Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![(1 : ℝ), 2]} = ⊥ ∧
      subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]}) ∩
          subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 2]}) ≠ {(0 : Fin 2 → ℤ)} ∧
      ![(6 : ℝ), 4] ∈ posOrthant (Fin 2) ∧
      ![(3 : ℝ), 1] ∈ posOrthant (Fin 2) ∧
      ![(6 : ℝ), 4] ≠ ![(3 : ℝ), 1] ∧
      ![(6 : ℝ), 4] - ![(3 : ℝ), 1] ∈ Submodule.span ℝ {![(1 : ℝ), 1]} ∧
      posLog ![(6 : ℝ), 4] - posLog ![(3 : ℝ), 1] ∈ Submodule.span ℝ {![(1 : ℝ), 2]} := by
  have hbot : Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![(1 : ℝ), 2]} = ⊥ :=
    span_singleton_one_one_inf_eq_bot (by norm_num)
  have hc : ![(6 : ℝ), 4] ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant_iff, Fin.forall_fin_two]
    norm_num
  have hcStar : ![(3 : ℝ), 1] ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant_iff, Fin.forall_fin_two]
    norm_num
  have hne : ![(6 : ℝ), 4] ≠ ![(3 : ℝ), 1] := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have hS : ![(6 : ℝ), 4] - ![(3 : ℝ), 1] ∈ Submodule.span ℝ {![(1 : ℝ), 1]} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨3, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    norm_num
  have hW : posLog ![(6 : ℝ), 4] - posLog ![(3 : ℝ), 1] ∈ Submodule.span ℝ {![(1 : ℝ), 2]} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨Real.log 2, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, posLog_apply, cons_val_zero]
      have h6 : (6 : ℝ) = 2 * 3 := by norm_num
      rw [h6, Real.log_mul (by norm_num) (by norm_num)]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, posLog_apply, cons_val_one,
        cons_val_zero]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow, Real.log_one]
      ring
  have hinter : subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]}) ∩
      subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 2]}) ≠ {(0 : Fin 2 → ℤ)} :=
    (exists_pos_ne_sub_mem_and_posLog_sub_mem_iff _ _).mp ⟨_, hc, _, hcStar, hne, hS, hW⟩
  exact ⟨hbot, hinter, hc, hcStar, hne, hS, hW⟩

/-- Sharpness result on `Fin 2` demonstrating that `subspaceSignSet` does not commute with
subspace intersection: for `W₁ = span {(1, 1)}` and `W₂ = span {(2, 1)}`, `W₁ ⊓ W₂ = ⊥` whereas
`![1, 1] ∈ subspaceSignSet W₁ ∩ subspaceSignSet W₂`, so
`subspaceSignSet (W₁ ⊓ W₂) ≠ subspaceSignSet W₁ ∩ subspaceSignSet W₂`. -/
theorem subspaceSignSet_inf_ne_inter_fin2 :
    Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![(2 : ℝ), 1]} = ⊥ ∧
      subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![(2 : ℝ), 1]}) ≠
        subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]}) ∩
          subspaceSignSet (Submodule.span ℝ {![(2 : ℝ), 1]}) := by
  have hbot : Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![(2 : ℝ), 1]} = ⊥ :=
    span_singleton_one_one_inf_eq_bot (by norm_num)
  refine ⟨hbot, fun h_eq ↦ ?_⟩
  have hs₁ : ![(1 : ℤ), 1] ∈ subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]}) := by
    refine ⟨![(1 : ℝ), 1], Submodule.mem_span_singleton_self _, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    simp [realSignInt_of_pos zero_lt_one]
  have hs₂ : ![(1 : ℤ), 1] ∈ subspaceSignSet (Submodule.span ℝ {![(2 : ℝ), 1]}) := by
    refine ⟨![(2 : ℝ), 1], Submodule.mem_span_singleton_self _, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    simp [realSignInt_of_pos (by norm_num : (0 : ℝ) < 2), realSignInt_of_pos zero_lt_one]
  have hmem : ![(1 : ℤ), 1] ∈
      subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]} ⊓ Submodule.span ℝ {![(2 : ℝ), 1]}) := by
    rw [h_eq]
    exact ⟨hs₁, hs₂⟩
  rw [hbot, mem_subspaceSignSet_iff] at hmem
  rcases hmem with ⟨w, hw, hws⟩
  rw [Submodule.mem_bot] at hw
  subst hw
  have h0 := congrFun hws 0
  simp at h0

private theorem eq_of_sub_mem_and_posLog_sub_mem_fin2_witness :
    subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]}) ∩
        subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), -1]}) = {(0 : Fin 2 → ℤ)} ∧
      ∀ c ∈ posOrthant (Fin 2), ∀ cStar ∈ posOrthant (Fin 2),
        c - cStar ∈ Submodule.span ℝ {![(1 : ℝ), 1]} →
          posLog c - posLog cStar ∈ Submodule.span ℝ {![(1 : ℝ), -1]} → c = cStar := by
  have hinter : subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), 1]}) ∩
      subspaceSignSet (Submodule.span ℝ {![(1 : ℝ), -1]}) = {(0 : Fin 2 → ℤ)} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨zero_mem_subspaceSignSet _, zero_mem_subspaceSignSet _⟩)
    rintro s ⟨⟨v, hv, rfl⟩, ⟨u, hu, hus⟩⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv hu
    rcases hv with ⟨a, rfl⟩
    rcases hu with ⟨b, rfl⟩
    have h0 : realSignInt b = realSignInt a := by simpa using congrFun hus 0
    have h1 : -realSignInt b = realSignInt a := by simpa using congrFun hus 1
    have ha0 : realSignInt a = 0 := by omega
    rw [Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
    exact ⟨by simpa using ha0, by simpa using ha0⟩
  exact ⟨hinter, (forall_pos_eq_of_sub_mem_of_posLog_sub_mem_iff _ _).mpr hinter⟩

end Witnesses

end PaperLib.ODE
