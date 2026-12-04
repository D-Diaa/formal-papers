/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Trace, Character Peeling, and Biquadratic Covering Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), this carrier module
formalizes matrix traces (`matrixTraceFun`), reversed characteristic polynomial evaluations
(`revCharPolyEval`), dense-locus trace/Euler rigidity, matrix character twisting (`twistMatrixRep`),
and biquadratic Klein-$V_4$ quadratic base-change covering and sign pinning.
-/

public noncomputable section

open Matrix (GeneralLinearGroup)

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace CharacterPeelingCore

/-! ### 1. Matrix Trace, Reversed Characteristic Polynomial, and Dense-Frobenius Rigidity -/

section TraceAndRevCharPoly

variable {G L : Type*} [Group G] [CommRing L] {n : ℕ}

/-- The trace function `g ↦ Matrix.trace (ρ g)` attached to an `n`-dimensional matrix
representation `ρ : G →* Matrix.GeneralLinearGroup (Fin n) L`. -/
@[expose] def matrixTraceFun (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) : G → L :=
  fun g ↦ Matrix.trace (ρ g : Matrix (Fin n) (Fin n) L)

/-- Pointwise evaluation of `matrixTraceFun`. -/
@[grind =]
theorem matrixTraceFun_apply (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    matrixTraceFun ρ g = Matrix.trace (ρ g : Matrix (Fin n) (Fin n) L) := rfl

/-- At the group identity `1 : G`, `matrixTraceFun ρ 1` equals the dimension `(n : L)`. -/
@[simp]
theorem matrixTraceFun_one (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    matrixTraceFun ρ 1 = (n : L) := by simp [matrixTraceFun]

/-- For the trivial representation `1`, `matrixTraceFun 1` is constantly `(n : L)`. -/
@[simp]
theorem matrixTraceFun_trivial (g : G) :
    matrixTraceFun (1 : G →* Matrix.GeneralLinearGroup (Fin n) L) g = (n : L) := by
  simp [matrixTraceFun]

/-- Restriction of `matrixTraceFun ρ` along a group homomorphism `f : H →* G`. -/
@[simp]
theorem matrixTraceFun_comp {H : Type*} [Group H] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (f : H →* G) (h : H) :
    matrixTraceFun (ρ.comp f) h = matrixTraceFun ρ (f h) := rfl

/-- Cyclic invariance of `matrixTraceFun` on products: `tr ρ(g h) = tr ρ(h g)`. -/
theorem matrixTraceFun_mul_comm (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g h : G) :
    matrixTraceFun ρ (g * h) = matrixTraceFun ρ (h * g) := by
  simp only [matrixTraceFun_apply, map_mul, Units.val_mul]
  exact Matrix.trace_mul_comm _ _

/-- Group-conjugation invariance of `matrixTraceFun`: `tr ρ(x g x⁻¹) = tr ρ(g)`. -/
theorem matrixTraceFun_conj (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (x g : G) :
    matrixTraceFun ρ (x * g * x⁻¹) = matrixTraceFun ρ g := by
  rw [matrixTraceFun_mul_comm]
  simp

/-- Evaluation `g ↦ det (1 - T • ρ g)` of the reversed characteristic polynomial (reciprocal
Frobenius Euler factor) of `ρ : G →* Matrix.GeneralLinearGroup (Fin n) L` at parameter `T : L`. -/
@[expose] def revCharPolyEval (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) : G → L :=
  fun g ↦ Matrix.det (1 - T • (ρ g : Matrix (Fin n) (Fin n) L))

/-- Pointwise evaluation of `revCharPolyEval`. -/
@[grind =]
theorem revCharPolyEval_apply (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) (g : G) :
    revCharPolyEval ρ T g = Matrix.det (1 - T • (ρ g : Matrix (Fin n) (Fin n) L)) := rfl

/-- At `T = 0`, the reversed characteristic polynomial evaluates to `1` for every `g : G`. -/
@[simp]
theorem revCharPolyEval_zero (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    revCharPolyEval ρ 0 g = 1 := by simp [revCharPolyEval]

/-- At the identity `1 : G`, `revCharPolyEval ρ T 1 = (1 - T) ^ n`. -/
@[simp]
theorem revCharPolyEval_one_elem (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) :
    revCharPolyEval ρ T 1 = (1 - T) ^ n := by
  simp only [revCharPolyEval_apply, map_one, Units.val_one]
  have hmat : (1 - T • (1 : Matrix (Fin n) (Fin n) L)) =
      Matrix.diagonal (fun _ : Fin n ↦ 1 - T) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij, hij]
  rw [hmat, Matrix.det_diagonal]
  simp

/-- For the trivial representation `1`, `revCharPolyEval 1 T g = (1 - T) ^ n`. -/
@[simp]
theorem revCharPolyEval_trivial (T : L) (g : G) :
    revCharPolyEval (1 : G →* Matrix.GeneralLinearGroup (Fin n) L) T g = (1 - T) ^ n := by
  have h1 : (1 : G →* Matrix.GeneralLinearGroup (Fin n) L) g =
      (1 : G →* Matrix.GeneralLinearGroup (Fin n) L) 1 := rfl
  simp only [revCharPolyEval_apply, h1]
  exact revCharPolyEval_one_elem 1 T

/-- Restriction of `revCharPolyEval ρ T` along a group homomorphism `f : H →* G`. -/
@[simp]
theorem revCharPolyEval_comp {H : Type*} [Group H] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (f : H →* G) (T : L) (h : H) :
    revCharPolyEval (ρ.comp f) T h = revCharPolyEval ρ T (f h) := rfl

/-- Bridge to `Matrix.charpolyRev`: `revCharPolyEval ρ T g` coincides with evaluating
`((ρ g : Matrix (Fin n) (Fin n) L).charpolyRev)` at `T`. -/
theorem revCharPolyEval_eq_eval_charpolyRev
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) (g : G) :
    revCharPolyEval ρ T g = ((ρ g : Matrix (Fin n) (Fin n) L).charpolyRev).eval T := by
  rw [revCharPolyEval_apply, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs
  · simp
  · simp

/-- Group-conjugation invariance of `revCharPolyEval`:
`det(1 - T • ρ(x g x⁻¹)) = det(1 - T • ρ g)`. -/
theorem revCharPolyEval_conj (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) (x g : G) :
    revCharPolyEval ρ T (x * g * x⁻¹) = revCharPolyEval ρ T g := by
  simp only [revCharPolyEval_eq_eval_charpolyRev, map_mul, map_inv, Units.val_mul]
  rw [Matrix.charpolyRev_mul_comm]
  simp only [← Units.val_mul, inv_mul_cancel_left]

/-- Matrix-basis conjugation `(MulAut.conj A).toMonoidHom.comp ρ` of `ρ` by `A : GL_n(L)`. -/
@[expose] def conjMatrixRep (A : Matrix.GeneralLinearGroup (Fin n) L)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    G →* Matrix.GeneralLinearGroup (Fin n) L :=
  (MulAut.conj A).toMonoidHom.comp ρ

/-- Pointwise evaluation of `conjMatrixRep`. -/
@[simp]
theorem conjMatrixRep_apply (A : Matrix.GeneralLinearGroup (Fin n) L)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    conjMatrixRep A ρ g = A * ρ g * A⁻¹ := rfl

/-- Conjugating a representation by `A : GL_n(L)` preserves `matrixTraceFun`. -/
@[simp]
theorem matrixTraceFun_conjMatrixRep (A : Matrix.GeneralLinearGroup (Fin n) L)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    matrixTraceFun (conjMatrixRep A ρ) = matrixTraceFun ρ := by
  funext g
  simp only [matrixTraceFun_apply, conjMatrixRep_apply, Units.val_mul]
  rw [Matrix.trace_mul_comm]
  simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, one_mul]

/-- Conjugating a representation by `A : GL_n(L)` preserves `revCharPolyEval`. -/
@[simp]
theorem revCharPolyEval_conjMatrixRep (A : Matrix.GeneralLinearGroup (Fin n) L)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) :
    revCharPolyEval (conjMatrixRep A ρ) T = revCharPolyEval ρ T := by
  funext g
  simp only [revCharPolyEval_eq_eval_charpolyRev, conjMatrixRep_apply, Units.val_mul]
  rw [Matrix.charpolyRev_mul_comm]
  simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, one_mul]

end TraceAndRevCharPoly

section TopologicalRigidity

variable {G L : Type*} [Group G] [TopologicalSpace G] [CommRing L] [TopologicalSpace L] {n : ℕ}

/-- If `g ↦ (ρ g : Matrix (Fin n) (Fin n) L)` is continuous and `L` has continuous addition, then
`matrixTraceFun ρ` is continuous. -/
theorem continuous_matrixTraceFun [ContinuousAdd L]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ : Continuous fun g ↦ (ρ g : Matrix (Fin n) (Fin n) L)) :
    Continuous (matrixTraceFun ρ) :=
  hρ.matrix_trace

/-- Continuity of `matrixTraceFun ρ` from unit-group continuity `Continuous ρ`. -/
theorem continuous_matrixTraceFun_of_continuous [ContinuousAdd L]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L} (hρ : Continuous ρ) :
    Continuous (matrixTraceFun ρ) :=
  continuous_matrixTraceFun (Units.continuous_val.comp hρ)

/-- If `g ↦ (ρ g : Matrix (Fin n) (Fin n) L)` is continuous into a topological commutative ring
`L`, then `revCharPolyEval ρ T` is continuous for every `T : L`. -/
theorem continuous_revCharPolyEval [IsTopologicalRing L]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ : Continuous fun g ↦ (ρ g : Matrix (Fin n) (Fin n) L)) (T : L) :
    Continuous (revCharPolyEval ρ T) := by
  have hT : Continuous fun _ : G ↦ T := continuous_const
  exact (continuous_const.sub (hT.smul hρ)).matrix_det

/-- Continuity of `revCharPolyEval ρ T` from unit-group continuity `Continuous ρ`. -/
theorem continuous_revCharPolyEval_of_continuous [IsTopologicalRing L]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L} (hρ : Continuous ρ) (T : L) :
    Continuous (revCharPolyEval ρ T) :=
  continuous_revCharPolyEval (Units.continuous_val.comp hρ) T

/-- **Dense-Frobenius Trace Rigidity**: if two continuous matrix representations `ρ₁` and `ρ₂` into
a Hausdorff ring `L` have equal traces on a dense subset `D ⊆ G`, then
`matrixTraceFun ρ₁ = matrixTraceFun ρ₂` on all of `G`. -/
theorem matrixTraceFun_eq_of_eqOn_dense [ContinuousAdd L] [T2Space L]
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (matrixTraceFun ρ₁) (matrixTraceFun ρ₂) D) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ := by
  have huniv : Set.EqOn (matrixTraceFun ρ₁) (matrixTraceFun ρ₂) Set.univ :=
    heq.of_subset_closure (continuous_matrixTraceFun hρ₁).continuousOn
      (continuous_matrixTraceFun hρ₂).continuousOn (Set.subset_univ D) (by rw [hD.closure_eq])
  funext g
  exact huniv (Set.mem_univ g)

/-- **Dense-Frobenius Reversed Characteristic-Polynomial Rigidity**: if two continuous matrix
representations `ρ₁` and `ρ₂` into a Hausdorff topological commutative ring `L` have equal
reversed characteristic-polynomial evaluations on a dense subset `D ⊆ G` for every `T : L`, then
`revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g` for all `T : L` and all `g : G`. -/
theorem revCharPolyEval_eq_of_eqOn_dense [IsTopologicalRing L] [T2Space L]
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D : Set G} (hD : Dense D)
    (heq : ∀ T : L, Set.EqOn (revCharPolyEval ρ₁ T) (revCharPolyEval ρ₂ T) D) :
    ∀ (T : L) (g : G), revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g := by
  intro T g
  have huniv : Set.EqOn (revCharPolyEval ρ₁ T) (revCharPolyEval ρ₂ T) Set.univ :=
    (heq T).of_subset_closure (continuous_revCharPolyEval hρ₁ T).continuousOn
      (continuous_revCharPolyEval hρ₂ T).continuousOn (Set.subset_univ D) (by rw [hD.closure_eq])
  exact huniv (Set.mem_univ g)

/-- **Newton Upgrade from Dense Frobenius Traces to Full Reversed Characteristic Polynomials**:
over an additive-torsion-free Hausdorff ring `L`, agreement of `matrixTraceFun ρ₁` and
`matrixTraceFun ρ₂` on a dense subset `D ⊆ G` (not assumed closed under powers) implies
`(ρ₁ g).charpolyRev = (ρ₂ g).charpolyRev` for every `g : G`. -/
theorem charpolyRev_eq_of_matrixTraceFun_eqOn_dense
    [ContinuousAdd L] [T2Space L] [IsAddTorsionFree L]
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (matrixTraceFun ρ₁) (matrixTraceFun ρ₂) D) (g : G) :
    (ρ₁ g : Matrix (Fin n) (Fin n) L).charpolyRev =
      (ρ₂ g : Matrix (Fin n) (Fin n) L).charpolyRev := by
  have htr : matrixTraceFun ρ₁ = matrixTraceFun ρ₂ :=
    matrixTraceFun_eq_of_eqOn_dense hρ₁ hρ₂ hD heq
  rw [Matrix.charpolyRev_eq_iff_trace_pow_eq]
  intro j _hj
  have hpow₁ : ((ρ₁ g : Matrix (Fin n) (Fin n) L) ^ j).trace = matrixTraceFun ρ₁ (g ^ j) := by
    simp [matrixTraceFun, map_pow, Units.val_pow_eq_pow_val]
  have hpow₂ : ((ρ₂ g : Matrix (Fin n) (Fin n) L) ^ j).trace = matrixTraceFun ρ₂ (g ^ j) := by
    simp [matrixTraceFun, map_pow, Units.val_pow_eq_pow_val]
  rw [hpow₁, hpow₂, htr]

/-- Over an additive-torsion-free Hausdorff ring `L`, dense trace agreement on `D ⊆ G` implies
global equality of `revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g` for all `T : L` and `g : G`. -/
theorem revCharPolyEval_eq_of_matrixTraceFun_eqOn_dense
    [ContinuousAdd L] [T2Space L] [IsAddTorsionFree L]
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (matrixTraceFun ρ₁) (matrixTraceFun ρ₂) D) (T : L) (g : G) :
    revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g := by
  rw [revCharPolyEval_eq_eval_charpolyRev, revCharPolyEval_eq_eval_charpolyRev,
    charpolyRev_eq_of_matrixTraceFun_eqOn_dense hρ₁ hρ₂ hD heq g]

end TopologicalRigidity

/-! ### 2. Untwisting and Character Peeling on Dense Frobenius Places -/

section CharacterTwistAndPeeling

variable {G L : Type*} [Group G] [CommRing L] {n : ℕ}

/-- Scalar character twist `χ ⊗ ρ : G →* Matrix.GeneralLinearGroup (Fin n) L` of an
`n`-dimensional matrix representation `ρ` by a unit character `χ : G →* Lˣ`, acting at `g : G` via
the central scalar multiplication `(χ g : L) • (ρ g : Matrix (Fin n) (Fin n) L)`. -/
@[expose] def twistMatrixRep (χ : G →* Lˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    G →* Matrix.GeneralLinearGroup (Fin n) L where
  toFun g :=
    { val := (χ g : L) • (ρ g : Matrix (Fin n) (Fin n) L)
      inv := (((χ g)⁻¹ : Lˣ) : L) • (((ρ g)⁻¹ : Matrix.GeneralLinearGroup (Fin n) L) :
        Matrix (Fin n) (Fin n) L)
      val_inv := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, Units.mul_inv, one_smul]
      inv_val := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, Units.inv_mul, one_smul] }
  map_one' := by
    apply Units.ext
    simp
  map_mul' g₁ g₂ := by
    apply Units.ext
    simp only [map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (χ g₁ : L) (χ g₂ : L)]

/-- Coercing `twistMatrixRep χ ρ g` to `Matrix (Fin n) (Fin n) L` yields `(χ g : L) • ρ g`. -/
@[simp, grind =]
theorem coe_twistMatrixRep (χ : G →* Lˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    ((twistMatrixRep χ ρ g : Matrix.GeneralLinearGroup (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      (χ g : L) • (ρ g : Matrix (Fin n) (Fin n) L) := rfl

/-- Twisting by the trivial character `1 : G →* Lˣ` acts as the identity. -/
@[simp]
theorem twistMatrixRep_one (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    twistMatrixRep (1 : G →* Lˣ) ρ = ρ := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp

/-- Associativity of character twisting:
`twistMatrixRep (χ₁ * χ₂) ρ = twistMatrixRep χ₁ (twistMatrixRep χ₂ ρ)`. -/
theorem twistMatrixRep_mul (χ₁ χ₂ : G →* Lˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    twistMatrixRep (χ₁ * χ₂) ρ = twistMatrixRep χ₁ (twistMatrixRep χ₂ ρ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp [smul_smul]

/-- Untwisting `twistMatrixRep χ ρ` by `χ⁻¹` recovers `ρ`. -/
@[simp]
theorem twistMatrixRep_inv_self (χ : G →* Lˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    twistMatrixRep χ⁻¹ (twistMatrixRep χ ρ) = ρ := by
  rw [← twistMatrixRep_mul,
    show χ⁻¹ * χ = 1 from MonoidHom.ext fun g ↦ inv_mul_cancel (χ g), twistMatrixRep_one]

/-- Twisting `twistMatrixRep χ⁻¹ ρ` by `χ` recovers `ρ`. -/
@[simp]
theorem twistMatrixRep_self_inv (χ : G →* Lˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    twistMatrixRep χ (twistMatrixRep χ⁻¹ ρ) = ρ := by
  rw [← twistMatrixRep_mul,
    show χ * χ⁻¹ = 1 from MonoidHom.ext fun g ↦ mul_inv_cancel (χ g), twistMatrixRep_one]

/-- Compatibility of `twistMatrixRep` with restriction along `f : H →* G`. -/
theorem twistMatrixRep_comp {H : Type*} [Group H] (χ : G →* Lˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (f : H →* G) :
    (twistMatrixRep χ ρ).comp f = twistMatrixRep (χ.comp f) (ρ.comp f) := rfl

/-- Compatibility of `twistMatrixRep` with matrix conjugation `conjMatrixRep`. -/
theorem conjMatrixRep_twistMatrixRep (A : Matrix.GeneralLinearGroup (Fin n) L) (χ : G →* Lˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    conjMatrixRep A (twistMatrixRep χ ρ) = twistMatrixRep χ (conjMatrixRep A ρ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp [conjMatrixRep]

/-- Trace scaling under character twist: `tr((χ ⊗ ρ)(g)) = χ(g) * tr(ρ(g))`. -/
@[simp]
theorem matrixTraceFun_twistMatrixRep (χ : G →* Lˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    matrixTraceFun (twistMatrixRep χ ρ) g = (χ g : L) * matrixTraceFun ρ g := by
  simp [matrixTraceFun, Matrix.trace_smul, smul_eq_mul]

/-- Pointwise algebraic character peeling on traces: multiplying `tr((χ ⊗ ρ)(g))` by `χ(g⁻¹)`
recovers `tr(ρ(g))`. -/
theorem inv_mul_matrixTraceFun_twistMatrixRep (χ : G →* Lˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    (χ g⁻¹ : L) * matrixTraceFun (twistMatrixRep χ ρ) g = matrixTraceFun ρ g := by
  rw [matrixTraceFun_twistMatrixRep, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel,
    map_one, Units.val_one, one_mul]

/-- Shifted reversed characteristic-polynomial identity under character twist:
`det(1 - T • (χ ⊗ ρ)(g)) = det(1 - (χ(g) * T) • ρ(g))`. -/
@[simp]
theorem revCharPolyEval_twistMatrixRep (χ : G →* Lˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) (g : G) :
    revCharPolyEval (twistMatrixRep χ ρ) T g = revCharPolyEval ρ ((χ g : L) * T) g := by
  simp only [revCharPolyEval_apply, coe_twistMatrixRep, smul_smul, mul_comm]

/-- Pointwise algebraic character peeling on reversed characteristic polynomials: evaluating
`revCharPolyEval (twistMatrixRep χ ρ)` at `(χ g⁻¹ : L) * T` recovers `revCharPolyEval ρ T g`. -/
theorem revCharPolyEval_twistMatrixRep_inv_mul (χ : G →* Lˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (T : L) (g : G) :
    revCharPolyEval (twistMatrixRep χ ρ) ((χ g⁻¹ : L) * T) g = revCharPolyEval ρ T g := by
  rw [revCharPolyEval_twistMatrixRep, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel,
    map_one, Units.val_one, one_mul]

/-- Determinant scaling under character twist: `det((χ ⊗ ρ)(g)) = χ(g) ^ n * det(ρ(g))`. -/
theorem det_twistMatrixRep (χ : G →* Lˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (g : G) :
    ((twistMatrixRep χ ρ g : Matrix.GeneralLinearGroup (Fin n) L) : Matrix (Fin n) (Fin n) L).det =
      (χ g : L) ^ n * (ρ g : Matrix (Fin n) (Fin n) L).det := by simp

/-- Pointwise scalar character cancellation on a subset `D ⊆ G` where `matrixTraceFun ρ` is
nonzero over a cancellative ring with zero. -/
theorem char_eqOn_of_twistMatrixRep_trace_eqOn [IsCancelMulZero L]
    {χ₁ χ₂ : G →* Lˣ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L} {D : Set G}
    (heq : Set.EqOn (matrixTraceFun (twistMatrixRep χ₁ ρ))
      (matrixTraceFun (twistMatrixRep χ₂ ρ)) D)
    (htr : ∀ g ∈ D, matrixTraceFun ρ g ≠ 0) :
    Set.EqOn χ₁ χ₂ D := by
  intro g hg
  apply Units.ext
  have hmul : (χ₁ g : L) * matrixTraceFun ρ g = (χ₂ g : L) * matrixTraceFun ρ g := by
    simpa only [matrixTraceFun_twistMatrixRep] using heq hg
  exact mul_right_cancel₀ (htr g hg) hmul

section TopologicalPeeling

variable [TopologicalSpace G] [TopologicalSpace L]

/-- Continuity of `twistMatrixRep χ ρ` into `GL_n(L)` from continuity of `χ` and `ρ`. -/
theorem continuous_twistMatrixRep [ContinuousMul L]
    {χ : G →* Lˣ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hχ : Continuous χ) (hρ : Continuous ρ) :
    Continuous (twistMatrixRep χ ρ) := by
  rw [Units.continuous_iff]
  obtain ⟨hχ_val, hχ_inv⟩ := Units.continuous_iff.mp hχ
  obtain ⟨hρ_val, hρ_inv⟩ := Units.continuous_iff.mp hρ
  exact ⟨hχ_val.smul hρ_val, hχ_inv.smul hρ_inv⟩

/-- Continuity of `g ↦ (χ g⁻¹ : L)` from continuity of `χ : G →* Lˣ`. -/
theorem continuous_coe_apply_inv_of_continuous {χ : G →* Lˣ} (hχ : Continuous χ) :
    Continuous fun g ↦ (χ g⁻¹ : L) := by
  have heq : (fun g ↦ (χ g⁻¹ : L)) = fun g ↦ (((χ g)⁻¹ : Lˣ) : L) := by
    funext g
    rw [map_inv]
  rw [heq]
  exact (Units.continuous_iff.mp hχ).2

/-- **Character Peeling Theorem for Frobenius Traces**: suppose `σ₁ = twistMatrixRep χ₁ ρ₁` and
`σ₂ = twistMatrixRep χ₂ ρ₂` have continuous matrix maps into a Hausdorff ring `L`,
`χ₁, χ₂ : G →* Lˣ` are continuous unit characters, and on a dense subset `D ⊆ G` the untwisted
traces agree (`(χ₁ g⁻¹ : L) * matrixTraceFun σ₁ g = (χ₂ g⁻¹ : L) * matrixTraceFun σ₂ g`). Then
`matrixTraceFun ρ₁ = matrixTraceFun ρ₂` identically on all of `G`. -/
theorem peel_character_trace_on_dense [ContinuousAdd L] [ContinuousMul L] [T2Space L]
    {σ₁ σ₂ ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L} {χ₁ χ₂ : G →* Lˣ}
    (hσ₁ : σ₁ = twistMatrixRep χ₁ ρ₁) (hσ₂ : σ₂ = twistMatrixRep χ₂ ρ₂)
    (hcont₁ : Continuous fun g ↦ (σ₁ g : Matrix (Fin n) (Fin n) L))
    (hcont₂ : Continuous fun g ↦ (σ₂ g : Matrix (Fin n) (Fin n) L))
    (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {D : Set G} (hD : Dense D)
    (heq : ∀ g ∈ D, (χ₁ g⁻¹ : L) * matrixTraceFun σ₁ g = (χ₂ g⁻¹ : L) * matrixTraceFun σ₂ g) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ := by
  have hf₁ : Continuous fun g ↦ (χ₁ g⁻¹ : L) * matrixTraceFun σ₁ g :=
    (continuous_coe_apply_inv_of_continuous hχ₁).mul (continuous_matrixTraceFun hcont₁)
  have hf₂ : Continuous fun g ↦ (χ₂ g⁻¹ : L) * matrixTraceFun σ₂ g :=
    (continuous_coe_apply_inv_of_continuous hχ₂).mul (continuous_matrixTraceFun hcont₂)
  have huniv : Set.EqOn (fun g ↦ (χ₁ g⁻¹ : L) * matrixTraceFun σ₁ g)
      (fun g ↦ (χ₂ g⁻¹ : L) * matrixTraceFun σ₂ g) Set.univ :=
    Set.EqOn.of_subset_closure heq hf₁.continuousOn hf₂.continuousOn (Set.subset_univ D)
      (by rw [hD.closure_eq])
  funext g
  have hg : (χ₁ g⁻¹ : L) * matrixTraceFun σ₁ g = (χ₂ g⁻¹ : L) * matrixTraceFun σ₂ g :=
    huniv (Set.mem_univ g)
  rw [hσ₁, hσ₂, inv_mul_matrixTraceFun_twistMatrixRep, inv_mul_matrixTraceFun_twistMatrixRep] at hg
  exact hg

/-- **Character Peeling Theorem for Reversed Characteristic Polynomials**: if
`σ₁ = twistMatrixRep χ₁ ρ₁` and `σ₂ = twistMatrixRep χ₂ ρ₂` have continuous matrix maps,
`χ₁, χ₂ : G →* Lˣ` are continuous, and on a dense subset `D ⊆ G` the untwisted Euler factors agree
(`revCharPolyEval σ₁ ((χ₁ g⁻¹ : L) * T) g = revCharPolyEval σ₂ ((χ₂ g⁻¹ : L) * T) g`), then
`revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g` for all `T : L` and all `g : G`. -/
theorem peel_character_revCharPolyEval_on_dense [IsTopologicalRing L] [T2Space L]
    {σ₁ σ₂ ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L} {χ₁ χ₂ : G →* Lˣ}
    (hσ₁ : σ₁ = twistMatrixRep χ₁ ρ₁) (hσ₂ : σ₂ = twistMatrixRep χ₂ ρ₂)
    (hcont₁ : Continuous fun g ↦ (σ₁ g : Matrix (Fin n) (Fin n) L))
    (hcont₂ : Continuous fun g ↦ (σ₂ g : Matrix (Fin n) (Fin n) L))
    (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {D : Set G} (hD : Dense D)
    (heq : ∀ (T : L), ∀ g ∈ D,
      revCharPolyEval σ₁ ((χ₁ g⁻¹ : L) * T) g = revCharPolyEval σ₂ ((χ₂ g⁻¹ : L) * T) g) :
    ∀ (T : L) (g : G), revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g := by
  intro T g
  have hT : Continuous fun _ : G ↦ T := continuous_const
  have hf₁ : Continuous fun x ↦ revCharPolyEval σ₁ ((χ₁ x⁻¹ : L) * T) x :=
    (continuous_const.sub
      (((continuous_coe_apply_inv_of_continuous hχ₁).mul hT).smul hcont₁)).matrix_det
  have hf₂ : Continuous fun x ↦ revCharPolyEval σ₂ ((χ₂ x⁻¹ : L) * T) x :=
    (continuous_const.sub
      (((continuous_coe_apply_inv_of_continuous hχ₂).mul hT).smul hcont₂)).matrix_det
  have huniv : Set.EqOn (fun x ↦ revCharPolyEval σ₁ ((χ₁ x⁻¹ : L) * T) x)
      (fun x ↦ revCharPolyEval σ₂ ((χ₂ x⁻¹ : L) * T) x) Set.univ :=
    Set.EqOn.of_subset_closure (heq T) hf₁.continuousOn hf₂.continuousOn (Set.subset_univ D)
      (by rw [hD.closure_eq])
  have hg : revCharPolyEval σ₁ ((χ₁ g⁻¹ : L) * T) g =
      revCharPolyEval σ₂ ((χ₂ g⁻¹ : L) * T) g := huniv (Set.mem_univ g)
  rw [hσ₁, hσ₂, revCharPolyEval_twistMatrixRep_inv_mul,
    revCharPolyEval_twistMatrixRep_inv_mul] at hg
  exact hg

/-- **Scalar Character Determination from Non-Vanishing Dense Trace**: over a Hausdorff ring `L`
satisfying `[IsCancelMulZero L]`, if `twistMatrixRep χ₁ ρ` and `twistMatrixRep χ₂ ρ` have equal
traces on a dense subset `D ⊆ G` where `matrixTraceFun ρ` is nonzero, and `χ₁, χ₂` are continuous,
then `χ₁ = χ₂` on all of `G`. -/
theorem char_eq_of_twistMatrixRep_trace_eqOn_dense [IsCancelMulZero L] [T2Space L]
    {χ₁ χ₂ : G →* Lˣ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (matrixTraceFun (twistMatrixRep χ₁ ρ))
      (matrixTraceFun (twistMatrixRep χ₂ ρ)) D)
    (htr : ∀ g ∈ D, matrixTraceFun ρ g ≠ 0) :
    χ₁ = χ₂ := by
  have hD_eq : Set.EqOn (fun g ↦ (χ₁ g : L)) (fun g ↦ (χ₂ g : L)) D :=
    fun g hg ↦ congrArg Units.val (char_eqOn_of_twistMatrixRep_trace_eqOn heq htr hg)
  have huniv : Set.EqOn (fun g ↦ (χ₁ g : L)) (fun g ↦ (χ₂ g : L)) Set.univ :=
    hD_eq.of_subset_closure (Units.continuous_val.comp hχ₁).continuousOn
      (Units.continuous_val.comp hχ₂).continuousOn (Set.subset_univ D) (by rw [hD.closure_eq])
  apply MonoidHom.ext
  intro g
  apply Units.ext
  exact huniv (Set.mem_univ g)

/-- Ring-general **Scalar Character Determination**: over any Hausdorff commutative ring `L`, if
`twistMatrixRep χ₁ ρ` and `twistMatrixRep χ₂ ρ` have equal traces on a dense `D ⊆ G` where
`IsUnit (matrixTraceFun ρ g)`, then `χ₁ = χ₂` on all of `G`. -/
theorem char_eq_of_twistMatrixRep_trace_eqOn_dense_isUnit [T2Space L]
    {χ₁ χ₂ : G →* Lˣ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {D : Set G} (hD : Dense D)
    (heq : Set.EqOn (matrixTraceFun (twistMatrixRep χ₁ ρ))
      (matrixTraceFun (twistMatrixRep χ₂ ρ)) D)
    (htr : ∀ g ∈ D, IsUnit (matrixTraceFun ρ g)) :
    χ₁ = χ₂ := by
  have hD_eq : Set.EqOn (fun g ↦ (χ₁ g : L)) (fun g ↦ (χ₂ g : L)) D := by
    intro g hg
    have hmul : (χ₁ g : L) * matrixTraceFun ρ g = (χ₂ g : L) * matrixTraceFun ρ g := by
      simpa only [matrixTraceFun_twistMatrixRep] using heq hg
    exact (htr g hg).mul_right_cancel hmul
  have huniv : Set.EqOn (fun g ↦ (χ₁ g : L)) (fun g ↦ (χ₂ g : L)) Set.univ :=
    hD_eq.of_subset_closure (Units.continuous_val.comp hχ₁).continuousOn
      (Units.continuous_val.comp hχ₂).continuousOn (Set.subset_univ D) (by rw [hD.closure_eq])
  apply MonoidHom.ext
  intro g
  apply Units.ext
  exact huniv (Set.mem_univ g)

end TopologicalPeeling

end CharacterTwistAndPeeling

/-! ### 3. Biquadratic Klein-$V_4$ Quadratic Base-Change Covering and Sign Pinning -/

section BiquadraticKleinCovering

variable {G : Type*} [Group G]

/-- Every quadratic character `ε : G →* ℤˣ` has trivial square (`ε g * ε g = 1`). -/
theorem quadratic_char_mul_self_apply (ε : G →* ℤˣ) (g : G) :
    ε g * ε g = 1 := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · rw [h, mul_one]
  · rw [h]
    rfl

/-- Every quadratic character `ε : G →* ℤˣ` satisfies `ε * ε = 1` and `ε⁻¹ = ε`. -/
theorem quadratic_char_mul_self (ε : G →* ℤˣ) : ε * ε = 1 := by
  apply MonoidHom.ext
  exact quadratic_char_mul_self_apply ε

/-- An element `g : G` fails to lie in `ε.ker` if and only if `ε g = -1`. -/
theorem not_mem_ker_iff_eq_neg_one (ε : G →* ℤˣ) (g : G) :
    g ∉ ε.ker ↔ ε g = -1 := by
  rw [MonoidHom.mem_ker]
  rcases Int.units_eq_one_or (ε g) with h | h
  · rw [h]
    decide
  · rw [h]
    decide

/-- An element `g : G` lies in `(ε₁ * ε₂).ker` if and only if `ε₁ g = ε₂ g`. -/
theorem mem_mul_ker_iff_eq (ε₁ ε₂ : G →* ℤˣ) (g : G) :
    g ∈ (ε₁ * ε₂).ker ↔ ε₁ g = ε₂ g := by
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply]
  rcases Int.units_eq_one_or (ε₁ g) with h₁ | h₁
  · rcases Int.units_eq_one_or (ε₂ g) with h₂ | h₂
    · rw [h₁, h₂]
      decide
    · rw [h₁, h₂]
      decide
  · rcases Int.units_eq_one_or (ε₂ g) with h₂ | h₂
    · rw [h₁, h₂]
      decide
    · rw [h₁, h₂]
      decide

/-- Pointwise Klein-$V_4$ trichotomy: for any `ε₁, ε₂ : G →* ℤˣ`, every `g : G` belongs to
`ε₁.ker`, `ε₂.ker`, or `(ε₁ * ε₂).ker`. -/
theorem mem_quadratic_kers (ε₁ ε₂ : G →* ℤˣ) (g : G) :
    g ∈ ε₁.ker ∨ g ∈ ε₂.ker ∨ g ∈ (ε₁ * ε₂).ker := by
  rcases Int.units_eq_one_or (ε₁ g) with h₁ | h₁
  · exact Or.inl h₁
  · rcases Int.units_eq_one_or (ε₂ g) with h₂ | h₂
    · exact Or.inr (Or.inl h₂)
    · refine Or.inr (Or.inr ?_)
      rw [mem_mul_ker_iff_eq, h₁, h₂]

/-- **Three-Extension Covering Theorem**: for any group `G` and any two quadratic characters
`ε₁, ε₂ : G →* ℤˣ`, the union of `ε₁.ker`, `ε₂.ker`, and `(ε₁ * ε₂).ker` covers all of `G`. -/
theorem univ_eq_union_quadratic_kers (ε₁ ε₂ : G →* ℤˣ) :
    (ε₁.ker : Set G) ∪ (ε₂.ker : Set G) ∪ ((ε₁ * ε₂).ker : Set G) = Set.univ := by
  ext g
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
  rcases mem_quadratic_kers ε₁ ε₂ g with h₁ | h₂ | h₁₂
  · exact Or.inl (Or.inl h₁)
  · exact Or.inl (Or.inr h₂)
  · exact Or.inr h₁₂

/-- **Biquadratic Trace Descent Uniqueness**: if `ρ₁` and `ρ₂` have identical traces on `ε₁.ker`,
`ε₂.ker`, and `(ε₁ * ε₂).ker`, then `matrixTraceFun ρ₁ = matrixTraceFun ρ₂` on all of `G`. -/
theorem matrixTraceFun_eq_of_biquadratic_ker_eq {L : Type*} [CommRing L] {n : ℕ}
    (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (h₁ : matrixTraceFun (ρ₁.comp ε₁.ker.subtype) = matrixTraceFun (ρ₂.comp ε₁.ker.subtype))
    (h₂ : matrixTraceFun (ρ₁.comp ε₂.ker.subtype) = matrixTraceFun (ρ₂.comp ε₂.ker.subtype))
    (h₁₂ : matrixTraceFun (ρ₁.comp (ε₁ * ε₂).ker.subtype) =
      matrixTraceFun (ρ₂.comp (ε₁ * ε₂).ker.subtype)) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ := by
  funext g
  rcases mem_quadratic_kers ε₁ ε₂ g with hg₁ | hg₂ | hg₁₂
  · exact congrFun h₁ ⟨g, hg₁⟩
  · exact congrFun h₂ ⟨g, hg₂⟩
  · exact congrFun h₁₂ ⟨g, hg₁₂⟩

/-- **Biquadratic Reversed Characteristic-Polynomial Descent Uniqueness**: agreement of
`revCharPolyEval` on `ε₁.ker`, `ε₂.ker`, and `(ε₁ * ε₂).ker` implies global agreement on `G`. -/
theorem revCharPolyEval_eq_of_biquadratic_ker_eq {L : Type*} [CommRing L] {n : ℕ}
    (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (h₁ : ∀ T : L, revCharPolyEval (ρ₁.comp ε₁.ker.subtype) T =
      revCharPolyEval (ρ₂.comp ε₁.ker.subtype) T)
    (h₂ : ∀ T : L, revCharPolyEval (ρ₁.comp ε₂.ker.subtype) T =
      revCharPolyEval (ρ₂.comp ε₂.ker.subtype) T)
    (h₁₂ : ∀ T : L, revCharPolyEval (ρ₁.comp (ε₁ * ε₂).ker.subtype) T =
      revCharPolyEval (ρ₂.comp (ε₁ * ε₂).ker.subtype) T) :
    ∀ (T : L) (g : G), revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g := by
  intro T g
  rcases mem_quadratic_kers ε₁ ε₂ g with hg₁ | hg₂ | hg₁₂
  · exact congrFun (h₁ T) ⟨g, hg₁⟩
  · exact congrFun (h₂ T) ⟨g, hg₂⟩
  · exact congrFun (h₁₂ T) ⟨g, hg₁₂⟩

private lemma continuous_comp_ker {L : Type*} [TopologicalSpace G] [CommRing L]
    [TopologicalSpace L] {n : ℕ} (H : Subgroup G) {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ : Continuous fun g ↦ (ρ g : Matrix (Fin n) (Fin n) L)) :
    Continuous fun x : H ↦ ((ρ.comp H.subtype) x : Matrix (Fin n) (Fin n) L) :=
  hρ.comp continuous_subtype_val

/-- **Unified Biquadratic Chebotarev-Dense Trace Patching**: trace agreement of continuous `ρ₁, ρ₂`
on dense subsets `D₁ ⊆ ε₁.ker`, `D₂ ⊆ ε₂.ker`, and `D₁₂ ⊆ (ε₁ * ε₂).ker` implies global equality
`matrixTraceFun ρ₁ = matrixTraceFun ρ₂` on all of `G`. -/
theorem matrixTraceFun_eq_of_biquadratic_eqOn_dense
    [TopologicalSpace G] {L : Type*} [CommRing L] [TopologicalSpace L] [ContinuousAdd L]
    [T2Space L] {n : ℕ} (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D₁ : Set ε₁.ker} {D₂ : Set ε₂.ker} {D₁₂ : Set (ε₁ * ε₂).ker}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) (hD₁₂ : Dense D₁₂)
    (heq₁ : Set.EqOn (matrixTraceFun (ρ₁.comp ε₁.ker.subtype))
      (matrixTraceFun (ρ₂.comp ε₁.ker.subtype)) D₁)
    (heq₂ : Set.EqOn (matrixTraceFun (ρ₁.comp ε₂.ker.subtype))
      (matrixTraceFun (ρ₂.comp ε₂.ker.subtype)) D₂)
    (heq₁₂ : Set.EqOn (matrixTraceFun (ρ₁.comp (ε₁ * ε₂).ker.subtype))
      (matrixTraceFun (ρ₂.comp (ε₁ * ε₂).ker.subtype)) D₁₂) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ :=
  matrixTraceFun_eq_of_biquadratic_ker_eq ε₁ ε₂
    (matrixTraceFun_eq_of_eqOn_dense (continuous_comp_ker ε₁.ker hρ₁)
      (continuous_comp_ker ε₁.ker hρ₂) hD₁ heq₁)
    (matrixTraceFun_eq_of_eqOn_dense (continuous_comp_ker ε₂.ker hρ₁)
      (continuous_comp_ker ε₂.ker hρ₂) hD₂ heq₂)
    (matrixTraceFun_eq_of_eqOn_dense (continuous_comp_ker (ε₁ * ε₂).ker hρ₁)
      (continuous_comp_ker (ε₁ * ε₂).ker hρ₂) hD₁₂ heq₁₂)

/-- **Unified Biquadratic Chebotarev-Dense Reversed Characteristic-Polynomial Patching**: agreement
of `revCharPolyEval` on dense subsets of `ε₁.ker`, `ε₂.ker`, and `(ε₁ * ε₂).ker` implies global
equality on all of `G`. -/
theorem revCharPolyEval_eq_of_biquadratic_eqOn_dense
    [TopologicalSpace G] {L : Type*} [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    [T2Space L] {n : ℕ} (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hρ₁ : Continuous fun g ↦ (ρ₁ g : Matrix (Fin n) (Fin n) L))
    (hρ₂ : Continuous fun g ↦ (ρ₂ g : Matrix (Fin n) (Fin n) L))
    {D₁ : Set ε₁.ker} {D₂ : Set ε₂.ker} {D₁₂ : Set (ε₁ * ε₂).ker}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) (hD₁₂ : Dense D₁₂)
    (heq₁ : ∀ T : L, Set.EqOn (revCharPolyEval (ρ₁.comp ε₁.ker.subtype) T)
      (revCharPolyEval (ρ₂.comp ε₁.ker.subtype) T) D₁)
    (heq₂ : ∀ T : L, Set.EqOn (revCharPolyEval (ρ₁.comp ε₂.ker.subtype) T)
      (revCharPolyEval (ρ₂.comp ε₂.ker.subtype) T) D₂)
    (heq₁₂ : ∀ T : L, Set.EqOn (revCharPolyEval (ρ₁.comp (ε₁ * ε₂).ker.subtype) T)
      (revCharPolyEval (ρ₂.comp (ε₁ * ε₂).ker.subtype) T) D₁₂) :
    ∀ (T : L) (g : G), revCharPolyEval ρ₁ T g = revCharPolyEval ρ₂ T g := by
  refine revCharPolyEval_eq_of_biquadratic_ker_eq ε₁ ε₂ ?_ ?_ ?_
  · exact fun T ↦ funext (revCharPolyEval_eq_of_eqOn_dense (continuous_comp_ker ε₁.ker hρ₁)
      (continuous_comp_ker ε₁.ker hρ₂) hD₁ heq₁ T)
  · exact fun T ↦ funext (revCharPolyEval_eq_of_eqOn_dense (continuous_comp_ker ε₂.ker hρ₁)
      (continuous_comp_ker ε₂.ker hρ₂) hD₂ heq₂ T)
  · exact fun T ↦ funext (revCharPolyEval_eq_of_eqOn_dense
      (continuous_comp_ker (ε₁ * ε₂).ker hρ₁) (continuous_comp_ker (ε₁ * ε₂).ker hρ₂) hD₁₂ heq₁₂ T)

/-- Canonical ring-cast promotion `(Units.map ↑(Int.castRingHom L)).comp ε : G →* Lˣ` of a
quadratic character `ε : G →* ℤˣ` into `Lˣ`. -/
@[expose] def intUnitsCharToRing (L : Type*) [CommRing L] (ε : G →* ℤˣ) : G →* Lˣ :=
  (Units.map (Int.castRingHom L : ℤ →* L)).comp ε

/-- Definitional unfolding of `intUnitsCharToRing`. -/
theorem intUnitsCharToRing_def (L : Type*) [CommRing L] (ε : G →* ℤˣ) :
    intUnitsCharToRing L ε = (Units.map (Int.castRingHom L : ℤ →* L)).comp ε := rfl

/-- Coercing `intUnitsCharToRing L ε g` to `L` yields `((ε g : ℤ) : L)`. -/
@[simp]
theorem coe_intUnitsCharToRing_apply {L : Type*} [CommRing L] (ε : G →* ℤˣ) (g : G) :
    ((intUnitsCharToRing L ε g : Lˣ) : L) = ((ε g : ℤ) : L) := rfl

/-- On `ε.ker`, `intUnitsCharToRing L ε` evaluates to `1`. -/
theorem intUnitsCharToRing_apply_of_mem_ker {L : Type*} [CommRing L] {ε : G →* ℤˣ} {g : G}
    (hg : g ∈ ε.ker) : intUnitsCharToRing L ε g = 1 := by
  simp [intUnitsCharToRing, MonoidHom.mem_ker.mp hg]

/-- Outside `ε.ker`, the underlying ring value of `intUnitsCharToRing L ε g` is `-1 : L`. -/
theorem coe_intUnitsCharToRing_apply_of_not_mem_ker {L : Type*} [CommRing L] {ε : G →* ℤˣ} {g : G}
    (hg : g ∉ ε.ker) : ((intUnitsCharToRing L ε g : Lˣ) : L) = -1 := by
  rw [coe_intUnitsCharToRing_apply, (not_mem_ker_iff_eq_neg_one ε g).mp hg]
  simp

/-- Restricting `twistMatrixRep (intUnitsCharToRing L ε) ρ` to `ε.ker` equals
`ρ.comp ε.ker.subtype`. -/
@[simp]
theorem comp_ker_subtype_twistMatrixRep_intUnitsCharToRing {L : Type*} [CommRing L] {n : ℕ}
    (ε : G →* ℤˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    (twistMatrixRep (intUnitsCharToRing L ε) ρ).comp ε.ker.subtype = ρ.comp ε.ker.subtype := by
  apply MonoidHom.ext
  intro ⟨g, hg⟩
  apply Units.ext
  simp [intUnitsCharToRing_apply_of_mem_ker hg]

/-- **Two-Extension Sign Pinning (`eq_or_twist_pinning`)**: over a field `L` with `(2 : L) ≠ 0`,
if `ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep ((Units.map ↑(Int.castRingHom L)).comp ε₁) ρ₁`, traces of `ρ₁`
and `ρ₂` agree on `ε₂.ker`, and there exists `g₀ ∈ ε₂.ker \ ε₁.ker` with
`matrixTraceFun ρ₁ g₀ ≠ 0`, then `ρ₂ = ρ₁` and `matrixTraceFun ρ₂ = matrixTraceFun ρ₁` on `G`. -/
theorem eq_or_twist_pinning {L : Type*} [Field L] {n : ℕ}
    {ε₁ ε₂ : G →* ℤˣ} {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hchar : (2 : L) ≠ 0)
    (hamb : ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep ((Units.map (Int.castRingHom L : ℤ →* L)).comp ε₁) ρ₁)
    (hker₂ : matrixTraceFun (ρ₂.comp ε₂.ker.subtype) = matrixTraceFun (ρ₁.comp ε₂.ker.subtype))
    (hwit : ∃ g₀ ∈ (ε₂.ker : Set G) \ (ε₁.ker : Set G), matrixTraceFun ρ₁ g₀ ≠ 0) :
    ρ₂ = ρ₁ ∧ matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  rcases hamb with rfl | htwist
  · exact ⟨rfl, rfl⟩
  · exfalso
    obtain ⟨g₀, ⟨hg₀_in, hg₀_out⟩, htr₀⟩ := hwit
    have heq₀ : matrixTraceFun ρ₂ g₀ = matrixTraceFun ρ₁ g₀ := congrFun hker₂ ⟨g₀, hg₀_in⟩
    have hneg₀ : matrixTraceFun ρ₂ g₀ = -matrixTraceFun ρ₁ g₀ := by
      rw [htwist, ← intUnitsCharToRing_def, matrixTraceFun_twistMatrixRep,
        coe_intUnitsCharToRing_apply_of_not_mem_ker hg₀_out, neg_one_mul]
    have htwo : (2 : L) * matrixTraceFun ρ₁ g₀ = 0 := by
      calc
        (2 : L) * matrixTraceFun ρ₁ g₀ = matrixTraceFun ρ₁ g₀ + matrixTraceFun ρ₁ g₀ :=
          two_mul (matrixTraceFun ρ₁ g₀)
        _ = matrixTraceFun ρ₂ g₀ + matrixTraceFun ρ₁ g₀ := by rw [← heq₀]
        _ = -matrixTraceFun ρ₁ g₀ + matrixTraceFun ρ₁ g₀ := by rw [hneg₀]
        _ = 0 := neg_add_cancel (matrixTraceFun ρ₁ g₀)
    exact mul_ne_zero hchar htr₀ htwo

/-- Trace-level **Two-Extension Sign Pinning**: if `matrixTraceFun ρ₂` equals `matrixTraceFun ρ₁`
or `matrixTraceFun (twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁)`, trace agreement on `ε₂.ker` and
a witness `g₀ ∈ ε₂.ker \ ε₁.ker` with `matrixTraceFun ρ₁ g₀ ≠ 0` force
`matrixTraceFun ρ₂ = matrixTraceFun ρ₁` on all of `G`. -/
theorem trace_eq_or_twist_pinning {L : Type*} [Field L] {n : ℕ}
    {ε₁ ε₂ : G →* ℤˣ} {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    (hchar : (2 : L) ≠ 0)
    (hamb : matrixTraceFun ρ₂ = matrixTraceFun ρ₁ ∨
      matrixTraceFun ρ₂ = matrixTraceFun (twistMatrixRep (intUnitsCharToRing L ε₁) ρ₁))
    (hker₂ : matrixTraceFun (ρ₂.comp ε₂.ker.subtype) = matrixTraceFun (ρ₁.comp ε₂.ker.subtype))
    (hwit : ∃ g₀ ∈ (ε₂.ker : Set G) \ (ε₁.ker : Set G), matrixTraceFun ρ₁ g₀ ≠ 0) :
    matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  rcases hamb with hsame | htwist
  · exact hsame
  · exfalso
    obtain ⟨g₀, ⟨hg₀_in, hg₀_out⟩, htr₀⟩ := hwit
    have heq₀ : matrixTraceFun ρ₂ g₀ = matrixTraceFun ρ₁ g₀ := congrFun hker₂ ⟨g₀, hg₀_in⟩
    have hneg₀ : matrixTraceFun ρ₂ g₀ = -matrixTraceFun ρ₁ g₀ := by
      rw [htwist, matrixTraceFun_twistMatrixRep,
        coe_intUnitsCharToRing_apply_of_not_mem_ker hg₀_out, neg_one_mul]
    have htwo : (2 : L) * matrixTraceFun ρ₁ g₀ = 0 := by
      calc
        (2 : L) * matrixTraceFun ρ₁ g₀ = matrixTraceFun ρ₁ g₀ + matrixTraceFun ρ₁ g₀ :=
          two_mul (matrixTraceFun ρ₁ g₀)
        _ = matrixTraceFun ρ₂ g₀ + matrixTraceFun ρ₁ g₀ := by rw [← heq₀]
        _ = -matrixTraceFun ρ₁ g₀ + matrixTraceFun ρ₁ g₀ := by rw [hneg₀]
        _ = 0 := neg_add_cancel (matrixTraceFun ρ₁ g₀)
    exact mul_ne_zero hchar htr₀ htwo

end BiquadraticKleinCovering

end CharacterPeelingCore

namespace CharacterPeeling
export CharacterPeelingCore (
  matrixTraceFun
  matrixTraceFun_apply
  matrixTraceFun_one
  matrixTraceFun_trivial
  matrixTraceFun_comp
  matrixTraceFun_mul_comm
  matrixTraceFun_conj
  revCharPolyEval
  revCharPolyEval_apply
  revCharPolyEval_zero
  revCharPolyEval_one_elem
  revCharPolyEval_trivial
  revCharPolyEval_comp
  revCharPolyEval_eq_eval_charpolyRev
  revCharPolyEval_conj
  conjMatrixRep
  conjMatrixRep_apply
  matrixTraceFun_conjMatrixRep
  revCharPolyEval_conjMatrixRep
  continuous_matrixTraceFun
  continuous_matrixTraceFun_of_continuous
  continuous_revCharPolyEval
  continuous_revCharPolyEval_of_continuous
  matrixTraceFun_eq_of_eqOn_dense
  revCharPolyEval_eq_of_eqOn_dense
  charpolyRev_eq_of_matrixTraceFun_eqOn_dense
  revCharPolyEval_eq_of_matrixTraceFun_eqOn_dense
  twistMatrixRep
  coe_twistMatrixRep
  twistMatrixRep_one
  twistMatrixRep_mul
  twistMatrixRep_inv_self
  twistMatrixRep_self_inv
  twistMatrixRep_comp
  conjMatrixRep_twistMatrixRep
  matrixTraceFun_twistMatrixRep
  inv_mul_matrixTraceFun_twistMatrixRep
  revCharPolyEval_twistMatrixRep
  revCharPolyEval_twistMatrixRep_inv_mul
  det_twistMatrixRep
  char_eqOn_of_twistMatrixRep_trace_eqOn
  continuous_twistMatrixRep
  continuous_coe_apply_inv_of_continuous
  peel_character_trace_on_dense
  peel_character_revCharPolyEval_on_dense
  char_eq_of_twistMatrixRep_trace_eqOn_dense
  char_eq_of_twistMatrixRep_trace_eqOn_dense_isUnit
  quadratic_char_mul_self_apply
  quadratic_char_mul_self
  not_mem_ker_iff_eq_neg_one
  mem_mul_ker_iff_eq
  mem_quadratic_kers
  univ_eq_union_quadratic_kers
  matrixTraceFun_eq_of_biquadratic_ker_eq
  revCharPolyEval_eq_of_biquadratic_ker_eq
  matrixTraceFun_eq_of_biquadratic_eqOn_dense
  revCharPolyEval_eq_of_biquadratic_eqOn_dense
  intUnitsCharToRing
  intUnitsCharToRing_def
  coe_intUnitsCharToRing_apply
  intUnitsCharToRing_apply_of_mem_ker
  coe_intUnitsCharToRing_apply_of_not_mem_ker
  comp_ker_subtype_twistMatrixRep_intUnitsCharToRing
  eq_or_twist_pinning
  trace_eq_or_twist_pinning
)
end CharacterPeeling

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
