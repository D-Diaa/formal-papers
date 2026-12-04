module

public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.SymmetricPairing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deligne Arithmetic Intersection Pairing and Fubini--Study Self-Intersection

This module develops an axiomatic symmetric multilinear arithmetic intersection pairing
`PaperLib.AlgebraicGeometry.Arakelov.IsArithmeticPairing` connecting arithmetic Picard spaces with
generic-fiber Picard spaces and constant-metric twists, together with:

1. Exact flat-fiber metric-twist identities, flat-fiber Stokes vanishing
   (`pairing_constTwist_update_constTwist`),
   and projection formulas for pullback and adjoint pushforward-pullback pairs.
2. Vertical and horizontal decompositions relative to a splitting of the restriction map, and
   the full multilinear subset-sum expansion (`pairing_add_eq_sum_finset`, including the explicit
   surface decomposition).
3. The canonical bridge from `AlgebraicGeometry.Arakelov.IsArithmeticChowRing` to
   `IsArithmeticPairing`.
4. Non-tautological Bost--Gillet--Soule / Zhang inductive hypersurface slicing
   (`HasEffectiveSlicing` and `HasApproxEffectiveSlicing`), arithmetic nef cones
   (`IsArithNefCone`), and multilinear order and metric-twist monotonicity.
5. An analytic Fundamental Theorem of Calculus and boundary-limit evaluation of the radial
   Fubini--Study Green integral to `(1 / 2) * harmonic n`, closed forms for the Fubini--Study
   top self-intersection on projective space over the integers, and concrete positive and
   negative sharpness witnesses on `ProjectiveArithChowRing`.

All declarations in this module are proved under standard Lean axioms.
-/

open scoped Topology
open Filter MeasureTheory

namespace PaperLib.AlgebraicGeometry.Arakelov

open _root_.AlgebraicGeometry.Arakelov

public section

/-! ### Section 1: Symmetric Multilinear Arithmetic Intersection Pairing -/

section ArithmeticPairing

variable {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- An arithmetic intersection pairing of relative dimension `d`: a symmetric `(d + 1)`-linear
arithmetic pairing `B` on `P`, a symmetric `d`-linear generic-fiber pairing `BK` on `PK`, a
restriction map `res : P →ₗ[ℝ] PK`, and a constant-metric twist `constTwist : ℝ →ₗ[ℝ] P`
vanishing on the generic fiber and satisfying `B (constTwist c, L) = c * BK (res ∘ L)`. -/
structure IsArithmeticPairing (d : ℕ)
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (BK : (Fin d → PK) →ₘₗ[ℝ] ℝ)
    (res : P →ₗ[ℝ] PK) (constTwist : ℝ →ₗ[ℝ] P) : Prop where
  /-- Symmetry of the `(d + 1)`-multilinear arithmetic intersection pairing. -/
  isSymmetric : B.IsSymmetric
  /-- Symmetry of the `d`-multilinear generic-fiber intersection pairing. -/
  isSymmetric_generic : BK.IsSymmetric
  /-- Constant-metric twists restrict to zero on the generic fiber. -/
  res_constTwist : ∀ c : ℝ, res (constTwist c) = 0
  /-- Flat-fiber metric-twist identity `B (constTwist c, L) = c * BK (res ∘ L)`. -/
  pairing_constTwist : ∀ (c : ℝ) (L : Fin d → P),
    B (Fin.cons (constTwist c) L) = c * BK (res ∘ L)

/-- Characterization of `IsArithmeticPairing` in terms of its four defining axioms. -/
theorem isArithmeticPairing_iff (d : ℕ)
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (BK : (Fin d → PK) →ₘₗ[ℝ] ℝ)
    (res : P →ₗ[ℝ] PK) (constTwist : ℝ →ₗ[ℝ] P) :
    IsArithmeticPairing d B BK res constTwist ↔
      B.IsSymmetric ∧ BK.IsSymmetric ∧
        (∀ c : ℝ, res (constTwist c) = 0) ∧
        (∀ (c : ℝ) (L : Fin d → P), B (Fin.cons (constTwist c) L) = c * BK (res ∘ L)) :=
  ⟨fun h ↦ ⟨h.isSymmetric, h.isSymmetric_generic, h.res_constTwist, h.pairing_constTwist⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section PairingAPI

variable {d : ℕ}
  {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
  {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
  {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}

/-- Permuting arguments leaves an arithmetic intersection pairing unchanged. -/
theorem IsArithmeticPairing.apply_comp (h : IsArithmeticPairing d B BK res constTwist)
    (σ : Equiv.Perm (Fin (d + 1))) (L : Fin (d + 1) → P) :
    B (L ∘ σ) = B L :=
  h.isSymmetric.apply_comp σ L

/-- Permuting arguments leaves the generic-fiber pairing unchanged. -/
theorem IsArithmeticPairing.generic_apply_comp (h : IsArithmeticPairing d B BK res constTwist)
    (σ : Equiv.Perm (Fin d)) (L : Fin d → PK) :
    BK (L ∘ σ) = BK L :=
  h.isSymmetric_generic.apply_comp σ L

/-- Adding a constant-metric twist does not alter the generic-fiber restriction. -/
theorem IsArithmeticPairing.res_add_constTwist (h : IsArithmeticPairing d B BK res constTwist)
    (L : P) (c : ℝ) :
    res (L + constTwist c) = res L := by
  rw [map_add, h.res_constTwist, add_zero]

/-- Replacing slot `j` by a constant-metric twist `constTwist c` evaluates to `c` times the
generic-fiber pairing of the remaining `d` slots. -/
theorem pairing_update_constTwist (h : IsArithmeticPairing d B BK res constTwist)
    (L : Fin (d + 1) → P) (j : Fin (d + 1)) (c : ℝ) :
    B (Function.update L j (constTwist c)) =
      c * BK (fun i : Fin d ↦ res (L (j.succAbove i))) := by
  rw [apply_update_eq_cons_of_isSymmetric h.isSymmetric L j (constTwist c),
    h.pairing_constTwist]
  rfl

/-- Twisting slot `j` by `constTwist c` shifts the arithmetic pairing by `c` times the
generic-fiber pairing of the remaining `d` entries. -/
theorem pairing_update_add_constTwist (h : IsArithmeticPairing d B BK res constTwist)
    (L : Fin (d + 1) → P) (j : Fin (d + 1)) (c : ℝ) :
    B (Function.update L j (L j + constTwist c)) =
      B L + c * BK (fun i : Fin d ↦ res (L (j.succAbove i))) := by
  rw [B.map_update_add, Function.update_eq_self, pairing_update_constTwist h]

private theorem pairing_add_constTwist_finset (h : IsArithmeticPairing d B BK res constTwist)
    (L : Fin (d + 1) → P) (c : Fin (d + 1) → ℝ) (t : Finset (Fin (d + 1))) :
    B (fun i ↦ if i ∈ t then L i + constTwist (c i) else L i) =
      B L + ∑ j ∈ t, c j * BK (fun i : Fin d ↦ res (L (j.succAbove i))) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hupd :
        (fun i ↦ if i ∈ insert a s then L i + constTwist (c i) else L i) =
          Function.update (fun i ↦ if i ∈ s then L i + constTwist (c i) else L i)
            a ((fun i ↦ if i ∈ s then L i + constTwist (c i) else L i) a + constTwist (c a)) := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [Function.update, hia]
    rw [hupd, pairing_update_add_constTwist h, ih, Finset.sum_insert ha]
    have hres :
        (fun i : Fin d ↦
          res ((fun k ↦ if k ∈ s then L k + constTwist (c k) else L k) (a.succAbove i))) =
        (fun i : Fin d ↦ res (L (a.succAbove i))) := by
      ext i
      dsimp only
      split_ifs
      · exact h.res_add_constTwist (L (a.succAbove i)) (c (a.succAbove i))
      · rfl
    rw [hres]
    ring

/-- Twisting every slot `i` of a tuple `L` by `constTwist (c i)` shifts the pairing linearly by
the sum of `c j` times the generic-fiber pairing of the remaining entries. -/
theorem pairing_add_constTwist_tuple (h : IsArithmeticPairing d B BK res constTwist)
    (L : Fin (d + 1) → P) (c : Fin (d + 1) → ℝ) :
    B (fun i ↦ L i + constTwist (c i)) =
      B L + ∑ j : Fin (d + 1), c j * BK (fun i : Fin d ↦ res (L (j.succAbove i))) := by
  simpa using pairing_add_constTwist_finset h L c Finset.univ

/-- Flat-fiber metric-twist identity on top arithmetic self-intersection: shifting `L` by a
constant metric `constTwist c` adds `(d + 1) * c * BK.evalDiag (res L)`. -/
theorem evalDiag_add_constTwist (h : IsArithmeticPairing d B BK res constTwist)
    (L : P) (c : ℝ) :
    B.evalDiag (L + constTwist c) =
      B.evalDiag L + ((d + 1 : ℕ) : ℝ) * c * BK.evalDiag (res L) := by
  rw [MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply]
  have htuple := pairing_add_constTwist_tuple h (fun _ : Fin (d + 1) ↦ L) (fun _ : Fin (d + 1) ↦ c)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using htuple

/-- Flat-fiber Stokes vanishing: pairing a constant-metric twist `constTwist c` with a tuple
containing another constant-metric twist `constTwist ψ` in any slot vanishes identically. -/
theorem pairing_constTwist_update_constTwist (h : IsArithmeticPairing d B BK res constTwist)
    (c : ℝ) (k : Fin d) (ψ : ℝ) (D : Fin d → P) :
    B (Fin.cons (constTwist c) (Function.update D k (constTwist ψ))) = 0 := by
  rw [h.pairing_constTwist]
  have hz : (res ∘ Function.update D k (constTwist ψ)) k = 0 := by simp [h.res_constTwist]
  rw [BK.map_coord_zero k hz, mul_zero]

end PairingAPI

/-- Two constant-metric twists in an arithmetic intersection pairing annihilate each other. -/
theorem pairing_constTwist_cons_constTwist {m : ℕ}
    {B : (Fin (m + 2) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin (m + 1) → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (h : IsArithmeticPairing (m + 1) B BK res constTwist)
    (c₁ c₂ : ℝ) (L : Fin m → P) :
    B (Fin.cons (constTwist c₁) (Fin.cons (constTwist c₂) L)) = 0 := by
  rw [h.pairing_constTwist]
  have hz : (res ∘ Fin.cons (constTwist c₂) L) 0 = 0 := by simp [h.res_constTwist]
  rw [BK.map_coord_zero (0 : Fin (m + 1)) hz, mul_zero]

end ArithmeticPairing

/-! ### Projection Formulas -/

section ProjectionFormula

variable {PX PKX PY PKY : Type*}
  [AddCommGroup PX] [Module ℝ PX] [AddCommGroup PKX] [Module ℝ PKX]
  [AddCommGroup PY] [Module ℝ PY] [AddCommGroup PKY] [Module ℝ PKY]
  {d : ℕ}
  {BX : (Fin (d + 1) → PX) →ₘₗ[ℝ] ℝ}
  {BKX : (Fin d → PKX) →ₘₗ[ℝ] ℝ}
  {resX : PX →ₗ[ℝ] PKX} {constTwistX : ℝ →ₗ[ℝ] PX}
  {BY : (Fin (d + 1) → PY) →ₘₗ[ℝ] ℝ}
  {BKY : (Fin d → PKY) →ₘₗ[ℝ] ℝ}
  {resY : PY →ₗ[ℝ] PKY} {constTwistY : ℝ →ₗ[ℝ] PY}

/-- A pullback map `pullback : PY →ₗ[ℝ] PX` satisfies the arithmetic projection formula of degree
`deg` if `BX (pullback ∘ L) = deg * BY L` for every `(d + 1)`-tuple `L`. -/
def IsArithmeticProjectionFormula (BX : (Fin (d + 1) → PX) →ₘₗ[ℝ] ℝ)
    (BY : (Fin (d + 1) → PY) →ₘₗ[ℝ] ℝ)
    (pullback : PY →ₗ[ℝ] PX) (deg : ℝ) : Prop :=
  ∀ L : Fin (d + 1) → PY, BX (pullback ∘ L) = deg * BY L

/-- Definitional unfolding of `IsArithmeticProjectionFormula`. -/
theorem isArithmeticProjectionFormula_def (BX : (Fin (d + 1) → PX) →ₘₗ[ℝ] ℝ)
    (BY : (Fin (d + 1) → PY) →ₘₗ[ℝ] ℝ)
    (pullback : PY →ₗ[ℝ] PX) (deg : ℝ) :
    IsArithmeticProjectionFormula BX BY pullback deg =
      (∀ L : Fin (d + 1) → PY, BX (pullback ∘ L) = deg * BY L) := by rfl

/-- Characterization of `IsArithmeticProjectionFormula`. -/
theorem isArithmeticProjectionFormula_iff {pullback : PY →ₗ[ℝ] PX} {deg : ℝ} :
    IsArithmeticProjectionFormula BX BY pullback deg ↔
      ∀ L : Fin (d + 1) → PY, BX (pullback ∘ L) = deg * BY L := by rfl

/-- Top self-intersection scales by `deg` under a pullback satisfying the projection formula. -/
theorem IsArithmeticProjectionFormula.evalDiag {pullback : PY →ₗ[ℝ] PX} {deg : ℝ}
    (hproj : IsArithmeticProjectionFormula BX BY pullback deg) (L : PY) :
    BX.evalDiag (pullback L) = deg * BY.evalDiag L := by
  simpa [Function.comp_def] using hproj (fun _ ↦ L)

/-- The arithmetic projection formula descends to the generic-fiber pairing whenever pullback
commutes with restriction and preserves the unit constant-metric twist. -/
theorem IsArithmeticProjectionFormula.generic_pairing
    (hX : IsArithmeticPairing d BX BKX resX constTwistX)
    (hY : IsArithmeticPairing d BY BKY resY constTwistY)
    {pullback : PY →ₗ[ℝ] PX} {pullbackK : PKY →ₗ[ℝ] PKX} {deg : ℝ}
    (hproj : IsArithmeticProjectionFormula BX BY pullback deg)
    (hres : resX.comp pullback = pullbackK.comp resY)
    (htwist : pullback (constTwistY 1) = constTwistX 1) (L : Fin d → PY) :
    BKX (pullbackK ∘ (resY ∘ L)) = deg * BKY (resY ∘ L) := by
  have h1 := hproj (Fin.cons (constTwistY 1) L)
  have hcomp : pullback ∘ Fin.cons (constTwistY 1) L =
      Fin.cons (constTwistX 1) (pullback ∘ L) := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [htwist]
  rw [hcomp, hX.pairing_constTwist, hY.pairing_constTwist, one_mul, one_mul] at h1
  have hres' : resX ∘ (pullback ∘ L) = pullbackK ∘ (resY ∘ L) := by
    ext i
    exact LinearMap.congr_fun hres (L i)
  rwa [hres'] at h1

/-- Generic-fiber self-intersection projection identity deduced from an arithmetic projection
formula. -/
theorem IsArithmeticProjectionFormula.generic_evalDiag
    (hX : IsArithmeticPairing d BX BKX resX constTwistX)
    (hY : IsArithmeticPairing d BY BKY resY constTwistY)
    {pullback : PY →ₗ[ℝ] PX} {pullbackK : PKY →ₗ[ℝ] PKX} {deg : ℝ}
    (hproj : IsArithmeticProjectionFormula BX BY pullback deg)
    (hres : resX.comp pullback = pullbackK.comp resY)
    (htwist : pullback (constTwistY 1) = constTwistX 1) (L : PY) :
    BKX.evalDiag (pullbackK (resY L)) = deg * BKY.evalDiag (resY L) := by
  simpa [Function.comp_def] using
    hproj.generic_pairing hX hY hres htwist (fun _ ↦ L)

/-- An adjoint pushforward-pullback pair `(pullback, pushforward)` satisfies the projection
identity `BX (α, pullback L₁, ..., pullback L_d) = BY (pushforward α, L₁, ..., L_d)`. -/
def IsAdjointProjectionPair (BX : (Fin (d + 1) → PX) →ₘₗ[ℝ] ℝ)
    (BY : (Fin (d + 1) → PY) →ₘₗ[ℝ] ℝ)
    (pullback : PY →ₗ[ℝ] PX) (pushforward : PX →ₗ[ℝ] PY) : Prop :=
  ∀ (α : PX) (L : Fin d → PY), BX (Fin.cons α (pullback ∘ L)) = BY (Fin.cons (pushforward α) L)

/-- Definitional unfolding of `IsAdjointProjectionPair`. -/
theorem isAdjointProjectionPair_def (BX : (Fin (d + 1) → PX) →ₘₗ[ℝ] ℝ)
    (BY : (Fin (d + 1) → PY) →ₘₗ[ℝ] ℝ)
    (pullback : PY →ₗ[ℝ] PX) (pushforward : PX →ₗ[ℝ] PY) :
    IsAdjointProjectionPair BX BY pullback pushforward =
      (∀ (α : PX) (L : Fin d → PY),
        BX (Fin.cons α (pullback ∘ L)) = BY (Fin.cons (pushforward α) L)) := by rfl

/-- Characterization of `IsAdjointProjectionPair`. -/
theorem isAdjointProjectionPair_iff {pullback : PY →ₗ[ℝ] PX} {pushforward : PX →ₗ[ℝ] PY} :
    IsAdjointProjectionPair BX BY pullback pushforward ↔
      ∀ (α : PX) (L : Fin d → PY),
        BX (Fin.cons α (pullback ∘ L)) = BY (Fin.cons (pushforward α) L) := by rfl

/-- When pushforward scales constant-metric twists by `deg`, an adjoint projection pair yields
the generic-fiber degree-scaling identity on pulled-back classes. -/
theorem IsAdjointProjectionPair.generic_pairing_pullback
    (hX : IsArithmeticPairing d BX BKX resX constTwistX)
    (hY : IsArithmeticPairing d BY BKY resY constTwistY)
    {pullback : PY →ₗ[ℝ] PX} {pushforward : PX →ₗ[ℝ] PY} {deg : ℝ}
    (hadj : IsAdjointProjectionPair BX BY pullback pushforward)
    (htwist : ∀ c : ℝ, pushforward (constTwistX c) = constTwistY (deg * c))
    (L : Fin d → PY) :
    BKX (resX ∘ (pullback ∘ L)) = deg * BKY (resY ∘ L) := by
  have h1 := hadj (constTwistX 1) L
  rw [htwist 1, mul_one, hX.pairing_constTwist, hY.pairing_constTwist, one_mul] at h1
  exact h1

/-- If `pushforward (pullback L) = deg • L` in an adjoint projection pair, then top
self-intersection of `pullback L` equals `deg * BY.evalDiag L`. -/
theorem IsAdjointProjectionPair.evalDiag_pullback
    {pullback : PY →ₗ[ℝ] PX} {pushforward : PX →ₗ[ℝ] PY} {deg : ℝ}
    (hadj : IsAdjointProjectionPair BX BY pullback pushforward)
    {L : PY} (hpush : pushforward (pullback L) = deg • L) :
    BX.evalDiag (pullback L) = deg * BY.evalDiag L := by
  rw [MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply]
  have hconsX : (fun _ : Fin (d + 1) ↦ pullback L) =
      Fin.cons (pullback L) (pullback ∘ fun _ : Fin d ↦ L) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  have hconsY : Fin.cons (deg • L) (fun _ : Fin d ↦ L) =
      Function.update (fun _ : Fin (d + 1) ↦ L) 0 (deg • L) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  rw [hconsX, hadj, hpush, hconsY, BY.map_update_smul, Function.update_eq_self, smul_eq_mul,
    RingHom.id_apply]

/-- Exact self-intersection projection identity with a constant-metric twist for an adjoint
pushforward-pullback pair. -/
theorem IsAdjointProjectionPair.evalDiag_pullback_add_constTwist
    (hX : IsArithmeticPairing d BX BKX resX constTwistX)
    (hY : IsArithmeticPairing d BY BKY resY constTwistY)
    {pullback : PY →ₗ[ℝ] PX} {pushforward : PX →ₗ[ℝ] PY} {deg : ℝ}
    (hadj : IsAdjointProjectionPair BX BY pullback pushforward)
    (htwist : ∀ c : ℝ, pushforward (constTwistX c) = constTwistY (deg * c))
    {L : PY} (hpush : pushforward (pullback L) = deg • L) (c : ℝ) :
    BX.evalDiag (pullback L + constTwistX c) = deg * BY.evalDiag (L + constTwistY c) := by
  rw [evalDiag_add_constTwist hX, evalDiag_add_constTwist hY, hadj.evalDiag_pullback hpush]
  have hgen : BKX.evalDiag (resX (pullback L)) = deg * BKY.evalDiag (resY L) := by
    simpa [Function.comp_def] using
      hadj.generic_pairing_pullback hX hY htwist (fun _ ↦ L)
  rw [hgen]
  ring

end ProjectionFormula

/-! ### Section 2: Vertical / Horizontal Decomposition -/

section VerticalHorizontal

variable {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- The subspace of vertical arithmetic classes, defined as the kernel of restriction `res` to
the generic fiber. -/
def verticalSubspace (res : P →ₗ[ℝ] PK) : Submodule ℝ P :=
  LinearMap.ker res

/-- Definitional unfolding of `verticalSubspace`. -/
theorem verticalSubspace_def (res : P →ₗ[ℝ] PK) :
    verticalSubspace res = LinearMap.ker res := by
  rfl

/-- Membership in `verticalSubspace res` is equivalent to vanishing under `res`. -/
@[simp]
theorem mem_verticalSubspace_iff (res : P →ₗ[ℝ] PK) (x : P) :
    x ∈ verticalSubspace res ↔ res x = 0 := by
  rfl

/-- Every constant-metric twist lies in the vertical subspace. -/
theorem constTwist_mem_verticalSubspace {d : ℕ}
    {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
    {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
    {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P}
    (h : IsArithmeticPairing d B BK res constTwist) (c : ℝ) :
    constTwist c ∈ verticalSubspace res :=
  h.res_constTwist c

/-- The horizontal projection associated to a splitting `horiz : PK →ₗ[ℝ] P` of `res`. -/
def horizontalPart (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) : P →ₗ[ℝ] P :=
  horiz.comp res

/-- Definitional unfolding of `horizontalPart`. -/
theorem horizontalPart_def (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) :
    horizontalPart horiz res = horiz.comp res := by
  rfl

/-- Evaluation of `horizontalPart`. -/
@[simp]
theorem horizontalPart_apply (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) (L : P) :
    horizontalPart horiz res L = horiz (res L) := by
  rfl

/-- The vertical projection `L ↦ L - horiz (res L)` associated to a splitting `horiz` of `res`.
-/
def verticalPart (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) : P →ₗ[ℝ] P :=
  LinearMap.id - horiz.comp res

/-- Definitional unfolding of `verticalPart`. -/
theorem verticalPart_def (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) :
    verticalPart horiz res = LinearMap.id - horiz.comp res := by
  rfl

/-- Evaluation of `verticalPart`. -/
@[simp]
theorem verticalPart_apply (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) (L : P) :
    verticalPart horiz res L = L - horiz (res L) := by
  rfl

/-- Every class is the sum of its horizontal and vertical parts. -/
theorem horizontalPart_add_verticalPart (horiz : PK →ₗ[ℝ] P) (res : P →ₗ[ℝ] PK) (L : P) :
    horizontalPart horiz res L + verticalPart horiz res L = L := by
  simp

/-- When `horiz` is a right inverse to `res`, `verticalPart horiz res L` is vertical. -/
theorem verticalPart_mem_verticalSubspace {horiz : PK →ₗ[ℝ] P} {res : P →ₗ[ℝ] PK}
    (hsplit : res.comp horiz = LinearMap.id) (L : P) :
    verticalPart horiz res L ∈ verticalSubspace res := by
  rw [mem_verticalSubspace_iff, verticalPart_apply, map_sub]
  have h1 : res (horiz (res L)) = res L := LinearMap.congr_fun hsplit (res L)
  rw [h1, sub_self]

/-- Every class admits a unique decomposition `L = horiz x + v` with `x : PK` and
`v ∈ verticalSubspace res`. -/
theorem existsUnique_horizontal_vertical_decomp {horiz : PK →ₗ[ℝ] P} {res : P →ₗ[ℝ] PK}
    (hsplit : res.comp horiz = LinearMap.id) (L : P) :
    ∃! p : PK × verticalSubspace res, L = horiz p.1 + (p.2 : P) := by
  refine ⟨(res L, ⟨verticalPart horiz res L, verticalPart_mem_verticalSubspace hsplit L⟩),
    ?_, ?_⟩
  · simp
  · rintro ⟨x, ⟨v, hv⟩⟩ hL
    dsimp only at hL
    have hx : x = res L := by
      have hresL := congrArg res hL
      have hrh : res (horiz x) = x := LinearMap.congr_fun hsplit x
      rw [map_add, hrh, (mem_verticalSubspace_iff res v).mp hv, add_zero] at hresL
      exact hresL.symm
    subst hx
    refine Prod.ext rfl (Subtype.ext ?_)
    simp only [verticalPart_apply]
    exact eq_sub_of_add_eq' hL.symm

private theorem multilinear_add_finset {ι : Type*} [DecidableEq ι]
    (B : (ι → P) →ₘₗ[ℝ] ℝ) (h v : ι → P) (t : Finset ι) :
    B (fun i ↦ if i ∈ t then h i + v i else v i) =
      ∑ s ∈ t.powerset, B (fun i ↦ if i ∈ s then h i else v i) := by
  induction t using Finset.induction_on generalizing v with
  | empty => simp
  | @insert a t hat ih =>
    have hupd :
        (fun i ↦ if i ∈ insert a t then h i + v i else v i) =
          Function.update (fun i ↦ if i ∈ t then h i + v i else v i) a (h a + v a) := by
      ext i
      by_cases hia : i = a
      · subst hia; simp
      · simp [Function.update, hia]
    rw [hupd, B.map_update_add]
    have hv_eq :
        Function.update (fun i ↦ if i ∈ t then h i + v i else v i) a (v a) =
          fun i ↦ if i ∈ t then h i + v i else v i := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [hat]
      · simp [Function.update, hia]
    have hh_eq :
        Function.update (fun i ↦ if i ∈ t then h i + v i else v i) a (h a) =
          fun i ↦ if i ∈ t then h i + Function.update v a (h a) i
            else Function.update v a (h a) i := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [hat]
      · simp [Function.update, hia]
    rw [hv_eq, hh_eq, ih v, ih (Function.update v a (h a)), Finset.powerset_insert]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun s hs hsi ↦ by
      rw [Finset.mem_image] at hsi
      rcases hsi with ⟨u, _, rfl⟩
      exact hat (Finset.mem_powerset.mp hs (Finset.mem_insert_self a u)))]
    rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have h1 : a ∉ s₁ := fun ha ↦ hat (Finset.mem_powerset.mp hs₁ ha)
      have h2 : a ∉ s₂ := fun ha ↦ hat (Finset.mem_powerset.mp hs₂ ha)
      have := congrArg (fun u ↦ u.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    ext i
    by_cases hia : i = a
    · subst hia; simp
    · simp [Function.update, hia]

/-- Full multilinear expansion of `B (fun i ↦ h i + v i)` as a sum over subsets `s` of slots
receiving `h i` and complementary slots receiving `v i`. -/
theorem pairing_add_eq_sum_finset {d : ℕ}
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ) (h v : Fin (d + 1) → P) :
    B (fun i ↦ h i + v i) =
      ∑ s : Finset (Fin (d + 1)), B (fun i ↦ if i ∈ s then h i else v i) := by
  simpa [Finset.powerset_univ] using multilinear_add_finset B h v Finset.univ

/-- Explicit bilinear horizontal-vertical expansion on an arithmetic surface (`d = 1`). -/
theorem pairing_surface_decomp
    (B : (Fin 2 → P) →ₘₗ[ℝ] ℝ) (h₁ v₁ h₂ v₂ : P) :
    B ![h₁ + v₁, h₂ + v₂] =
      B ![h₁, h₂] + B ![h₁, v₂] + B ![v₁, h₂] + B ![v₁, v₂] := by
  have h0 : ![h₁ + v₁, h₂ + v₂] = Function.update ![h₁, h₂ + v₂] 0 (h₁ + v₁) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![h₁, h₂ + v₂] 0 h₁ = Function.update ![h₁, h₂] 1 (h₂ + v₂) := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![h₁, h₂ + v₂] 0 v₁ = Function.update ![v₁, h₂] 1 (h₂ + v₂) := by
    ext i; fin_cases i <;> rfl
  have h1a : Function.update ![h₁, h₂] 1 h₂ = ![h₁, h₂] := by ext i; fin_cases i <;> rfl
  have h1b : Function.update ![h₁, h₂] 1 v₂ = ![h₁, v₂] := by ext i; fin_cases i <;> rfl
  have h2a : Function.update ![v₁, h₂] 1 h₂ = ![v₁, h₂] := by ext i; fin_cases i <;> rfl
  have h2b : Function.update ![v₁, h₂] 1 v₂ = ![v₁, v₂] := by ext i; fin_cases i <;> rfl
  rw [h0, B.map_update_add, h1, h2, B.map_update_add, B.map_update_add, h1a, h1b, h2a, h2b]
  ring

/-- Symmetric surface self-intersection expansion `B.evalDiag (h + v) = B.evalDiag h +
2 * B ![h, v] + B.evalDiag v`. -/
theorem pairing_surface_evalDiag_add
    {B : (Fin 2 → P) →ₘₗ[ℝ] ℝ} (hB : B.IsSymmetric) (h v : P) :
    B.evalDiag (h + v) = B.evalDiag h + 2 * B ![h, v] + B.evalDiag v := by
  have heq : (fun _ : Fin 2 ↦ h + v) = ![h + v, h + v] := by ext i; fin_cases i <;> rfl
  have hhh : (fun _ : Fin 2 ↦ h) = ![h, h] := by ext i; fin_cases i <;> rfl
  have hvv : (fun _ : Fin 2 ↦ v) = ![v, v] := by ext i; fin_cases i <;> rfl
  have hswap : B ![v, h] = B ![h, v] := by
    have hcomp : ![v, h] = ![h, v] ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
    rw [hcomp, hB.apply_comp]
  rw [MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply,
    heq, hhh, hvv, pairing_surface_decomp, hswap]
  ring

end VerticalHorizontal

/-! ### Section 3: Canonical Bridge from `IsArithmeticChowRing` -/

section ChowRingBridge

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]

/-- The `(d + 1)`-linear arithmetic intersection pairing induced by `arithDeg : R →ₗ[ℝ] ℝ`. -/
def chowArithmeticPairing (d : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) :
    (Fin (d + 1) → R) →ₘₗ[ℝ] ℝ :=
  arithDeg.compMultilinearMap (MultilinearMap.mkPiAlgebra ℝ (Fin (d + 1)) R)

/-- Definitional unfolding of `chowArithmeticPairing`. -/
theorem chowArithmeticPairing_def (d : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) :
    chowArithmeticPairing d arithDeg =
      arithDeg.compMultilinearMap (MultilinearMap.mkPiAlgebra ℝ (Fin (d + 1)) R) := by
  rfl

/-- Evaluation of `chowArithmeticPairing`. -/
@[simp]
theorem chowArithmeticPairing_apply (d : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) (L : Fin (d + 1) → R) :
    chowArithmeticPairing d arithDeg L = arithDeg (∏ i : Fin (d + 1), L i) := by
  simp [chowArithmeticPairing_def]

/-- The `d`-linear generic-fiber intersection pairing induced by `complexInt : Ω →ₗ[ℝ] ℝ`. -/
def chowGenericPairing (d : ℕ) (complexInt : Ω →ₗ[ℝ] ℝ) :
    (Fin d → Ω) →ₘₗ[ℝ] ℝ :=
  complexInt.compMultilinearMap (MultilinearMap.mkPiAlgebra ℝ (Fin d) Ω)

/-- Definitional unfolding of `chowGenericPairing`. -/
theorem chowGenericPairing_def (d : ℕ) (complexInt : Ω →ₗ[ℝ] ℝ) :
    chowGenericPairing d complexInt =
      complexInt.compMultilinearMap (MultilinearMap.mkPiAlgebra ℝ (Fin d) Ω) := by rfl

/-- Evaluation of `chowGenericPairing`. -/
@[simp]
theorem chowGenericPairing_apply (d : ℕ) (complexInt : Ω →ₗ[ℝ] ℝ) (ω : Fin d → Ω) :
    chowGenericPairing d complexInt ω = complexInt (∏ i : Fin d, ω i) := by
  simp [chowGenericPairing_def]

/-- Constant-metric twists packaged as an `ℝ`-linear map `ℝ →ₗ[ℝ] R`. -/
def constMetricLinearMap (pureArchClosed : Ω →ₗ[ℝ] R) : ℝ →ₗ[ℝ] R :=
  pureArchClosed.comp ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (1 : Ω))

/-- Definitional unfolding of `constMetricLinearMap`. -/
theorem constMetricLinearMap_def (pureArchClosed : Ω →ₗ[ℝ] R) :
    constMetricLinearMap pureArchClosed =
      pureArchClosed.comp ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (1 : Ω)) := by rfl

/-- Evaluation of `constMetricLinearMap` recovers `constMetric`. -/
@[simp]
theorem constMetricLinearMap_apply (pureArchClosed : Ω →ₗ[ℝ] R) (c : ℝ) :
    constMetricLinearMap pureArchClosed c = constMetric pureArchClosed c := by rfl

/-- `chowArithmeticPairing` is symmetric by commutativity of multiplication in `R`. -/
theorem chowArithmeticPairing_isSymmetric (d : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) :
    (chowArithmeticPairing d arithDeg).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ L
  simp only [chowArithmeticPairing_apply, Function.comp_apply]
  exact congrArg arithDeg (Fintype.prod_equiv σ _ _ fun _ ↦ rfl)

/-- `chowGenericPairing` is symmetric by commutativity of multiplication in `Ω`. -/
theorem chowGenericPairing_isSymmetric (d : ℕ) (complexInt : Ω →ₗ[ℝ] ℝ) :
    (chowGenericPairing d complexInt).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ ω
  simp only [chowGenericPairing_apply, Function.comp_apply]
  exact congrArg complexInt (Fintype.prod_equiv σ _ _ fun _ ↦ rfl)

/-- Diagonal evaluation of `chowArithmeticPairing` coincides with `arithVol`. -/
theorem chowArithmeticPairing_evalDiag (d : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) (L : R) :
    (chowArithmeticPairing d arithDeg).evalDiag L = arithVol arithDeg (d + 1) L := by
  simp [arithVol_def]

/-- Diagonal evaluation of `chowGenericPairing` on `chern L` coincides with `complexVol`. -/
theorem chowGenericPairing_evalDiag (d : ℕ) (chern : R →ₐ[ℝ] Ω)
    (complexInt : Ω →ₗ[ℝ] ℝ) (L : R) :
    (chowGenericPairing d complexInt).evalDiag (chern L) =
      complexVol chern complexInt (d + 1) L := by
  simp [complexVol_def]

/-- Pairing a purely archimedean closed class `pureArchClosed α` against `L₁, ..., L_d` evaluates
to `complexInt (α * ∏ i, chern (L i))`. -/
theorem chowArithmeticPairing_pureArchClosed {d : ℕ}
    {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed]
    (α : Ω) (L : Fin d → R) :
    chowArithmeticPairing d arithDeg (Fin.cons (pureArchClosed α) L) =
      complexInt (α * ∏ i : Fin d, chern (L i)) := by
  rw [chowArithmeticPairing_apply, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := d + 1) (arithDeg := arithDeg)
    (complexInt := complexInt),
    IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := d + 1) (chern := chern),
    map_prod]

/-- Every arithmetic Chow ring of dimension `d + 1` canonically defines an `IsArithmeticPairing`
of relative dimension `d`. -/
theorem isArithmeticPairing_of_isArithmeticChowRing {d : ℕ}
    {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing (d + 1) arithDeg chern complexInt pureArchClosed] :
    IsArithmeticPairing d (chowArithmeticPairing d arithDeg) (chowGenericPairing d complexInt)
      chern.toLinearMap (constMetricLinearMap pureArchClosed) := by
  refine ⟨chowArithmeticPairing_isSymmetric d arithDeg,
    chowGenericPairing_isSymmetric d complexInt, ?_, ?_⟩
  · intro c
    exact chern_constMetric (dim := d + 1) (arithDeg := arithDeg) (chern := chern)
      (complexInt := complexInt) (pureArchClosed := pureArchClosed) c
  · intro c L
    rw [constMetricLinearMap_apply, constMetric_def,
      chowArithmeticPairing_pureArchClosed (d := d) (arithDeg := arithDeg) (chern := chern)
        (complexInt := complexInt) (pureArchClosed := pureArchClosed),
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    simp [chowGenericPairing_apply]

end ChowRingBridge

/-! ### Section 4: Inductive Arithmetic Nefness, Slicing, and Monotonicity -/

section ArithmeticNefCone

universe u v

/-- A dimension-graded tower of arithmetic intersection spaces with multilinear pairings and
candidate nef cones for Bost--Gillet--Soule / Zhang hypersurface slicing. -/
structure ArithSlicingTower where
  /-- Indexing type of relative-dimension-`d` arithmetic spaces in the tower. -/
  Space : ℕ → Type u
  /-- Real arithmetic Picard group of each space `x : Space d`. -/
  Pic : (d : ℕ) → Space d → Type v
  /-- Additive group structure on each real arithmetic Picard group. -/
  addCommGroup : ∀ d x, AddCommGroup (Pic d x)
  /-- Real vector space structure on each real arithmetic Picard group. -/
  module : ∀ d x, Module ℝ (Pic d x)
  /-- Symmetric `(d + 1)`-multilinear arithmetic intersection pairing on `Pic d x`. -/
  pairing : ∀ d x, (Fin (d + 1) → Pic d x) →ₘₗ[ℝ] ℝ
  /-- Candidate arithmetically nef convex cone inside `Pic d x`. -/
  cone : ∀ d x, ConvexCone ℝ (Pic d x)

attribute [local instance] ArithSlicingTower.addCommGroup ArithSlicingTower.module

/-- Exact Bost--Gillet--Soule / Zhang effective hypersurface slicing on a tower. -/
def HasEffectiveSlicing (T : ArithSlicingTower.{u, v}) : Prop :=
  (∀ (x : T.Space 0) (L : Fin 1 → T.Pic 0 x),
    (∀ i, L i ∈ T.cone 0 x) → 0 ≤ T.pairing 0 x L) ∧
  (∀ (d : ℕ) (x : T.Space (d + 1)) (L : Fin (d + 2) → T.Pic (d + 1) x),
    (∀ i, L i ∈ T.cone (d + 1) x) →
    ∃ (m g : ℝ) (n : ℕ) (Y : Fin n → T.Space d) (c : Fin n → ℝ)
      (Lres : ∀ j : Fin n, Fin (d + 1) → T.Pic d (Y j)),
      0 < m ∧ 0 ≤ g ∧ (∀ j, 0 ≤ c j) ∧ (∀ j i, Lres j i ∈ T.cone d (Y j)) ∧
      m * T.pairing (d + 1) x L = g + ∑ j : Fin n, c j * T.pairing d (Y j) (Lres j))

/-- Definitional unfolding of `HasEffectiveSlicing`. -/
theorem hasEffectiveSlicing_def (T : ArithSlicingTower.{u, v}) :
    HasEffectiveSlicing T =
      ((∀ (x : T.Space 0) (L : Fin 1 → T.Pic 0 x),
        (∀ i, L i ∈ T.cone 0 x) → 0 ≤ T.pairing 0 x L) ∧
      (∀ (d : ℕ) (x : T.Space (d + 1)) (L : Fin (d + 2) → T.Pic (d + 1) x),
        (∀ i, L i ∈ T.cone (d + 1) x) →
        ∃ (m g : ℝ) (n : ℕ) (Y : Fin n → T.Space d) (c : Fin n → ℝ)
          (Lres : ∀ j : Fin n, Fin (d + 1) → T.Pic d (Y j)),
          0 < m ∧ 0 ≤ g ∧ (∀ j, 0 ≤ c j) ∧ (∀ j i, Lres j i ∈ T.cone d (Y j)) ∧
          m * T.pairing (d + 1) x L = g + ∑ j : Fin n, c j * T.pairing d (Y j) (Lres j))) := by
  rfl

/-- Approximate (perturbation) effective slicing on a tower, modeling nef classes as limits of
effective/ample classes. -/
def HasApproxEffectiveSlicing (T : ArithSlicingTower.{u, v}) : Prop :=
  (∀ (x : T.Space 0) (L : Fin 1 → T.Pic 0 x),
    (∀ i, L i ∈ T.cone 0 x) → 0 ≤ T.pairing 0 x L) ∧
  (∀ (d : ℕ) (x : T.Space (d + 1)) (L : Fin (d + 2) → T.Pic (d + 1) x),
    (∀ i, L i ∈ T.cone (d + 1) x) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (m g : ℝ) (n : ℕ) (Y : Fin n → T.Space d) (c : Fin n → ℝ)
      (Lres : ∀ j : Fin n, Fin (d + 1) → T.Pic d (Y j)),
      0 < m ∧ 0 ≤ g ∧ (∀ j, 0 ≤ c j) ∧ (∀ j i, Lres j i ∈ T.cone d (Y j)) ∧
      g + ∑ j : Fin n, c j * T.pairing d (Y j) (Lres j) ≤
        m * (T.pairing (d + 1) x L + ε))

/-- Definitional unfolding of `HasApproxEffectiveSlicing`. -/
theorem hasApproxEffectiveSlicing_def (T : ArithSlicingTower.{u, v}) :
    HasApproxEffectiveSlicing T =
      ((∀ (x : T.Space 0) (L : Fin 1 → T.Pic 0 x),
        (∀ i, L i ∈ T.cone 0 x) → 0 ≤ T.pairing 0 x L) ∧
      (∀ (d : ℕ) (x : T.Space (d + 1)) (L : Fin (d + 2) → T.Pic (d + 1) x),
        (∀ i, L i ∈ T.cone (d + 1) x) →
        ∀ ε : ℝ, 0 < ε →
        ∃ (m g : ℝ) (n : ℕ) (Y : Fin n → T.Space d) (c : Fin n → ℝ)
          (Lres : ∀ j : Fin n, Fin (d + 1) → T.Pic d (Y j)),
          0 < m ∧ 0 ≤ g ∧ (∀ j, 0 ≤ c j) ∧ (∀ j i, Lres j i ∈ T.cone d (Y j)) ∧
          g + ∑ j : Fin n, c j * T.pairing d (Y j) (Lres j) ≤
            m * (T.pairing (d + 1) x L + ε))) := by
  rfl

/-- Exact effective slicing implies approximate effective slicing. -/
theorem HasEffectiveSlicing.toApprox {T : ArithSlicingTower.{u, v}}
    (h : HasEffectiveSlicing T) : HasApproxEffectiveSlicing T := by
  refine ⟨h.1, fun d x L hL ε hε ↦ ?_⟩
  rcases h.2 d x L hL with ⟨m, g, n, Y, c, Lres, hm, hg, hc, hres, heq⟩
  refine ⟨m, g, n, Y, c, Lres, hm, hg, hc, hres, ?_⟩
  rw [← heq]
  nlinarith

/-- Nonnegativity of all multilinear pairings of nef classes follows by induction on dimension
from approximate effective slicing. -/
theorem pairing_nonneg_of_hasApproxEffectiveSlicing {T : ArithSlicingTower.{u, v}}
    (h : HasApproxEffectiveSlicing T) (d : ℕ) (x : T.Space d)
    (L : Fin (d + 1) → T.Pic d x) (hL : ∀ i, L i ∈ T.cone d x) :
    0 ≤ T.pairing d x L := by
  induction d with
  | zero => exact h.1 x L hL
  | succ d ih =>
    by_contra hneg
    push Not at hneg
    let ε : ℝ := -(T.pairing (d + 1) x L) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    rcases h.2 d x L hL ε hε with ⟨m, g, n, Y, c, Lres, hm, hg, hc, hres, hineq⟩
    have hsum : 0 ≤ ∑ j : Fin n, c j * T.pairing d (Y j) (Lres j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (ih (Y j) (Lres j) (hres j))
    have hpos : 0 ≤ m * (T.pairing (d + 1) x L + ε) := le_trans (add_nonneg hg hsum) hineq
    have hval : T.pairing (d + 1) x L + ε < 0 := by dsimp [ε]; linarith
    have hneg_prod : m * (T.pairing (d + 1) x L + ε) < 0 := mul_neg_of_pos_of_neg hm hval
    exact absurd hneg_prod (not_lt_of_ge hpos)

/-- Nonnegativity of all multilinear pairings of nef classes follows by induction on dimension
from exact Bost--Gillet--Soule / Zhang hypersurface slicing. -/
theorem pairing_nonneg_of_hasEffectiveSlicing {T : ArithSlicingTower.{u, v}}
    (h : HasEffectiveSlicing T) (d : ℕ) (x : T.Space d)
    (L : Fin (d + 1) → T.Pic d x) (hL : ∀ i, L i ∈ T.cone d x) :
    0 ≤ T.pairing d x L :=
  pairing_nonneg_of_hasApproxEffectiveSlicing h.toApprox d x L hL

variable {P PK : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- An arithmetic nef cone `S : ConvexCone ℝ P` relative to `(B, BK, res, constTwist)` contains
nonnegative constant-metric twists and has nonnegative generic and arithmetic pairings. -/
structure IsArithNefCone (d : ℕ)
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (BK : (Fin d → PK) →ₘₗ[ℝ] ℝ)
    (res : P →ₗ[ℝ] PK) (constTwist : ℝ →ₗ[ℝ] P)
    (S : ConvexCone ℝ P) : Prop where
  /-- Nonnegative constant-metric twists belong to the arithmetic nef cone. -/
  constTwist_mem : ∀ c : ℝ, 0 ≤ c → constTwist c ∈ S
  /-- Generic-fiber multilinear intersections of classes in `S` are nonnegative. -/
  generic_nonneg : ∀ L : Fin d → P, (∀ i, L i ∈ S) → 0 ≤ BK (res ∘ L)
  /-- Arithmetic multilinear intersections of classes in `S` are nonnegative. -/
  pairing_nonneg : ∀ L : Fin (d + 1) → P, (∀ i, L i ∈ S) → 0 ≤ B L

/-- Characterization of `IsArithNefCone`. -/
theorem isArithNefCone_iff (d : ℕ)
    (B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ)
    (BK : (Fin d → PK) →ₘₗ[ℝ] ℝ)
    (res : P →ₗ[ℝ] PK) (constTwist : ℝ →ₗ[ℝ] P) (S : ConvexCone ℝ P) :
    IsArithNefCone d B BK res constTwist S ↔
      (∀ c : ℝ, 0 ≤ c → constTwist c ∈ S) ∧
      (∀ L : Fin d → P, (∀ i, L i ∈ S) → 0 ≤ BK (res ∘ L)) ∧
      (∀ L : Fin (d + 1) → P, (∀ i, L i ∈ S) → 0 ≤ B L) :=
  ⟨fun h ↦ ⟨h.constTwist_mem, h.generic_nonneg, h.pairing_nonneg⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Construct an `IsArithNefCone` from an arithmetic pairing and an effective slicing tower,
deriving both multilinear arithmetic nonnegativity and generic-fiber nonnegativity. -/
theorem isArithNefCone_of_hasEffectiveSlicing {T : ArithSlicingTower.{u, v}}
    (hslice : HasEffectiveSlicing T) {d : ℕ} {x : T.Space d}
    {PK' : Type*} [AddCommGroup PK'] [Module ℝ PK']
    {BK : (Fin d → PK') →ₘₗ[ℝ] ℝ}
    {res : T.Pic d x →ₗ[ℝ] PK'} {constTwist : ℝ →ₗ[ℝ] T.Pic d x}
    (hP : IsArithmeticPairing d (T.pairing d x) BK res constTwist)
    (htwist : ∀ c : ℝ, 0 ≤ c → constTwist c ∈ T.cone d x) :
    IsArithNefCone d (T.pairing d x) BK res constTwist (T.cone d x) := by
  have hnonneg : ∀ L : Fin (d + 1) → T.Pic d x, (∀ i, L i ∈ T.cone d x) → 0 ≤ T.pairing d x L :=
    fun L hL ↦ pairing_nonneg_of_hasEffectiveSlicing hslice d x L hL
  refine ⟨htwist, ?_, hnonneg⟩
  intro L hL
  let Lc : Fin (d + 1) → T.Pic d x := Fin.cons (constTwist 1) L
  have hcons : ∀ i : Fin (d + 1), Lc i ∈ T.cone d x := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [Lc] using htwist 1 zero_le_one
    · intro j; simpa [Lc] using hL j
  have h0 := hnonneg Lc hcons
  rw [hP.pairing_constTwist, one_mul] at h0
  exact h0

section NefConeAPI

variable {d : ℕ}
  {B : (Fin (d + 1) → P) →ₘₗ[ℝ] ℝ}
  {BK : (Fin d → PK) →ₘₗ[ℝ] ℝ}
  {res : P →ₗ[ℝ] PK} {constTwist : ℝ →ₗ[ℝ] P} {S : ConvexCone ℝ P}

/-- The zero class belongs to every arithmetic nef cone (via `constTwist 0 = 0`). -/
theorem zero_mem_of_isArithNefCone (hS : IsArithNefCone d B BK res constTwist S) :
    (0 : P) ∈ S := by
  simpa using hS.constTwist_mem 0 le_rfl

/-- Multilinear nonnegativity on an arithmetic nef cone. -/
theorem pairing_nonneg_of_mem_arithNefCone (hS : IsArithNefCone d B BK res constTwist S)
    {L : Fin (d + 1) → P} (hL : ∀ i, L i ∈ S) :
    0 ≤ B L :=
  hS.pairing_nonneg L hL

/-- Top self-intersection of any class in an arithmetic nef cone is nonnegative. -/
theorem evalDiag_nonneg_of_mem_arithNefCone (hS : IsArithNefCone d B BK res constTwist S)
    {L : P} (hL : L ∈ S) :
    0 ≤ B.evalDiag L := by
  rw [MultilinearMap.evalDiag_apply]
  exact hS.pairing_nonneg (fun _ ↦ L) (fun _ ↦ hL)

/-- Generic-fiber self-intersection of any class in an arithmetic nef cone is nonnegative. -/
theorem generic_evalDiag_nonneg_of_mem_arithNefCone (hS : IsArithNefCone d B BK res constTwist S)
    {L : P} (hL : L ∈ S) :
    0 ≤ BK.evalDiag (res L) := by
  rw [MultilinearMap.evalDiag_apply]
  exact hS.generic_nonneg (fun _ ↦ L) (fun _ ↦ hL)

/-- Order monotonicity of multilinear arithmetic pairings on an arithmetic nef cone:
if `L i ∈ S` and `M i - L i ∈ S` for every slot `i`, then `B L ≤ B M`. -/
theorem pairing_mono_of_sub_mem (hS : IsArithNefCone d B BK res constTwist S)
    {L M : Fin (d + 1) → P} (hL : ∀ i, L i ∈ S) (hsub : ∀ i, M i - L i ∈ S) :
    B L ≤ B M := by
  have hM : M = fun i ↦ L i + (M i - L i) := by ext i; abel
  rw [hM, pairing_add_eq_sum_finset]
  have hterm : B L = B (fun i ↦ if i ∈ (Finset.univ : Finset (Fin (d + 1)))
      then L i else M i - L i) := by simp
  rw [hterm]
  refine Finset.single_le_sum (f := fun s : Finset (Fin (d + 1)) ↦
      B (fun i ↦ if i ∈ s then L i else M i - L i)) ?_ (Finset.mem_univ _)
  intro s _
  refine hS.pairing_nonneg _ fun i ↦ ?_
  split_ifs
  · exact hL i
  · exact hsub i

/-- Order monotonicity of top self-intersection on an arithmetic nef cone:
if `L ∈ S` and `M - L ∈ S`, then `B.evalDiag L ≤ B.evalDiag M`. -/
theorem evalDiag_le_of_sub_mem (hS : IsArithNefCone d B BK res constTwist S)
    {L M : P} (hL : L ∈ S) (hsub : M - L ∈ S) :
    B.evalDiag L ≤ B.evalDiag M := by
  rw [MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply]
  exact pairing_mono_of_sub_mem hS (L := fun _ ↦ L) (M := fun _ ↦ M) (fun _ ↦ hL) (fun _ ↦ hsub)

/-- Nonnegative constant-metric twists increase top self-intersection on an arithmetic nef cone.
-/
theorem evalDiag_add_constTwist_ge (hP : IsArithmeticPairing d B BK res constTwist)
    (hS : IsArithNefCone d B BK res constTwist S)
    {L : P} (hL : L ∈ S) {c : ℝ} (hc : 0 ≤ c) :
    B.evalDiag L ≤ B.evalDiag (L + constTwist c) := by
  rw [evalDiag_add_constTwist hP]
  have hgen : 0 ≤ BK.evalDiag (res L) := generic_evalDiag_nonneg_of_mem_arithNefCone hS hL
  have hnn : 0 ≤ ((d + 1 : ℕ) : ℝ) * c * BK.evalDiag (res L) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc) hgen
  linarith

end NefConeAPI

end ArithmeticNefCone

/-! ### Section 5: Fubini--Study Green Integral, Harmonic Induction, and Witnesses -/

section FubiniStudy

noncomputable section

/-- The radial Fubini--Study Green-integral integrand on `[0, 1)` for `ℙⁿ`:
`t ↦ -(1 / 2) * log (1 - t) * (n * t ^ (n - 1))`. -/
def fubiniStudyGreenIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - t) * ((n : ℝ) * t ^ (n - 1))

/-- Evaluation of `fubiniStudyGreenIntegrand`. -/
theorem fubiniStudyGreenIntegrand_apply (n : ℕ) (t : ℝ) :
    fubiniStudyGreenIntegrand n t = -(1 / 2 : ℝ) * Real.log (1 - t) * ((n : ℝ) * t ^ (n - 1)) := by
  rfl

private def fubiniStudyGreenAntideriv (n : ℕ) (t : ℝ) : ℝ :=
  ((1 - t ^ n) / 2) * Real.log (1 - t) +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)

private theorem hasDerivAt_fubiniStudyGreenAntideriv {n : ℕ} {t : ℝ} (ht : t < 1) :
    HasDerivAt (fubiniStudyGreenAntideriv n) (fubiniStudyGreenIntegrand n t) t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (1 - x ^ n) / 2)
      (-((n : ℝ) * t ^ (n - 1)) / 2) t :=
    ((hasDerivAt_pow n t).const_sub (1 : ℝ)).div_const (2 : ℝ)
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - t)⁻¹) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t
  have hd_term1 :
      HasDerivAt (fun x : ℝ ↦ ((1 - x ^ n) / 2) * Real.log (1 - x))
        ((-((n : ℝ) * t ^ (n - 1)) / 2) * Real.log (1 - t) +
          ((1 - t ^ n) / 2) * (-(1 - t)⁻¹)) t :=
    hd_pow.fun_mul hd_log
  have hd_sum :
      HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range n, t ^ k) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.range n)
      (A := fun k (x : ℝ) ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (A' := fun k ↦ t ^ k) (x := t) fun k _ ↦ by
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hpow := (hasDerivAt_pow (k + 1) t).div_const ((k + 1 : ℕ) : ℝ)
        convert hpow using 1
        push_cast
        field_simp [hk]
    exact hsum
  have hd_term2 :
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range n, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        ((1 / 2 : ℝ) * ∑ k ∈ Finset.range n, t ^ k) t :=
    hd_sum.const_mul (1 / 2 : ℝ)
  have hd_total := hd_term1.fun_add hd_term2
  have hgeom : (∑ k ∈ Finset.range n, t ^ k) = (1 - t ^ n) * (1 - t)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff h1t]
    exact geom_sum_mul_neg t n
  have hval :
      (-((n : ℝ) * t ^ (n - 1)) / 2) * Real.log (1 - t) + ((1 - t ^ n) / 2) * (-(1 - t)⁻¹) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, t ^ k = fubiniStudyGreenIntegrand n t := by
    rw [fubiniStudyGreenIntegrand_apply, hgeom]
    ring
  rw [← hval]
  exact hd_total

private theorem fubiniStudyGreenAntideriv_zero {n : ℕ} (hn : 1 ≤ n) :
    fubiniStudyGreenAntideriv n 0 = 0 := by
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  simp [fubiniStudyGreenAntideriv, h0n]

private theorem harmonic_cast_eq_sum_range (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)⁻¹ := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih, Finset.sum_range_succ]

/-- Exact finite-cutoff evaluation of the Fubini--Study Green integral on `[0, b]` for
`0 ≤ b < 1`. -/
theorem intervalIntegral_fubiniStudyGreenIntegrand_eq {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∫ t in (0 : ℝ)..b, fubiniStudyGreenIntegrand n t =
      ((1 - b ^ n) / 2) * Real.log (1 - b) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, b ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fubiniStudyGreenAntideriv n) (fubiniStudyGreenIntegrand n x) x := by
    intro x hx
    rw [Set.uIcc_of_le hb0] at hx
    exact hasDerivAt_fubiniStudyGreenAntideriv (lt_of_le_of_lt hx.2 hb1)
  have hcont : ContinuousOn (fubiniStudyGreenIntegrand n) (Set.uIcc (0 : ℝ) b) := by
    intro x hx
    rw [Set.uIcc_of_le hb0] at hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 hb1))
    have hc1 : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) x :=
      (Real.continuousAt_log h1x).comp (continuousAt_const.sub continuousAt_id)
    have hc2 : ContinuousAt (fun t : ℝ ↦ (n : ℝ) * t ^ (n - 1)) x :=
      continuousAt_const.mul (continuousAt_id.pow _)
    exact ((continuousAt_const.mul hc1).mul hc2).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    fubiniStudyGreenAntideriv_zero hn, sub_zero]
  rfl

/-- Genuine analytic FTC and boundary-limit evaluation of the radial Fubini--Study Green integral:
as `b → 1⁻`, `∫ t in 0..b, fubiniStudyGreenIntegrand n t → (1 / 2) * harmonic n`. -/
theorem tendsto_intervalIntegral_fubiniStudyGreenIntegrand {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, fubiniStudyGreenIntegrand n t)
      (𝓝[<] 1) (𝓝 ((1 / 2 : ℝ) * (harmonic n : ℝ))) := by
  have hev : (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, fubiniStudyGreenIntegrand n t) =ᶠ[𝓝[<] 1]
      fubiniStudyGreenAntideriv n := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with b hb
    exact intervalIntegral_fubiniStudyGreenIntegrand_eq hn (le_of_lt hb.1) hb.2
  rw [tendsto_congr' hev]
  have hsub_tendsto : Tendsto (fun b : ℝ ↦ 1 - b) (𝓝[<] 1) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun b : ℝ ↦ 1 - b) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact sub_pos.mpr hb
  have hlog_mul : Tendsto (fun b : ℝ ↦ Real.log (1 - b) * (1 - b)) (𝓝[<] 1) (𝓝 0) := by
    have hbase := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).comp hsub_tendsto
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b _
    simp
  have hgeom_tendsto :
      Tendsto (fun b : ℝ ↦ (∑ k ∈ Finset.range n, b ^ k) / 2) (𝓝[<] 1) (𝓝 ((n : ℝ) / 2)) := by
    have hcont : Continuous (fun b : ℝ ↦ (∑ k ∈ Finset.range n, b ^ k) / 2) := by fun_prop
    simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hterm1 :
      Tendsto (fun b : ℝ ↦ ((1 - b ^ n) / 2) * Real.log (1 - b)) (𝓝[<] 1) (𝓝 0) := by
    have hprod := hgeom_tendsto.mul hlog_mul
    rw [mul_zero] at hprod
    refine hprod.congr fun b ↦ ?_
    have hg := geom_sum_mul_neg b n
    calc
      ((∑ k ∈ Finset.range n, b ^ k) / 2) * (Real.log (1 - b) * (1 - b))
          = (((∑ k ∈ Finset.range n, b ^ k) * (1 - b)) / 2) * Real.log (1 - b) := by ring
      _ = ((1 - b ^ n) / 2) * Real.log (1 - b) := by rw [hg]
  have hterm2 :
      Tendsto (fun b : ℝ ↦ (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range n, b ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (𝓝[<] 1) (𝓝 ((1 / 2 : ℝ) * (harmonic n : ℝ))) := by
    have hcont : Continuous (fun b : ℝ ↦ (1 / 2 : ℝ) *
        ∑ k ∈ Finset.range n, b ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by fun_prop
    have h1 : Tendsto (fun b : ℝ ↦ (1 / 2 : ℝ) *
        ∑ k ∈ Finset.range n, b ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (𝓝[<] 1) (𝓝 ((1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
          (1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) :=
      (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hval : (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (harmonic n : ℝ) := by
      rw [harmonic_cast_eq_sum_range]
      simp [one_div]
    rwa [hval] at h1
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  exact hsum

/-- Exact inductive Fubini--Study top arithmetic self-intersection sequence on `ℙⁿ_ℤ`,
satisfying `FS(0) = 0` and `FS(n + 1) = FS(n) + (1 / 2) * harmonic (n + 1)`. -/
def fubiniStudySelfIntersection : ℕ → ℝ
  | 0 => 0
  | n + 1 => fubiniStudySelfIntersection n + (1 / 2 : ℝ) * (harmonic (n + 1) : ℝ)

/-- Base case `fubiniStudySelfIntersection 0 = 0`. -/
@[simp]
theorem fubiniStudySelfIntersection_zero : fubiniStudySelfIntersection 0 = 0 := by
  rfl

/-- Inductive step `fubiniStudySelfIntersection (n + 1) = FS(n) + (1 / 2) * harmonic (n + 1)`. -/
@[simp]
theorem fubiniStudySelfIntersection_succ (n : ℕ) :
    fubiniStudySelfIntersection (n + 1) =
      fubiniStudySelfIntersection n + (1 / 2 : ℝ) * (harmonic (n + 1) : ℝ) := by
  rfl

/-- Sum-of-harmonics formula for `fubiniStudySelfIntersection n`. -/
theorem fubiniStudySelfIntersection_eq_half_sum_harmonic (n : ℕ) :
    fubiniStudySelfIntersection n = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (harmonic k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fubiniStudySelfIntersection_succ, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring

/-- Exact closed form `fubiniStudySelfIntersection n = (1 / 2) * ((n + 1) * H_n - n)`. -/
theorem fubiniStudySelfIntersection_eq_closed_form (n : ℕ) :
    fubiniStudySelfIntersection n =
      (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * (harmonic n : ℝ) - (n : ℝ)) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [fubiniStudySelfIntersection_succ, ih, harmonic_succ]
    push_cast
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
    ring

/-- Explicit value on `ℙ¹_ℤ`: `fubiniStudySelfIntersection 1 = 1 / 2`. -/
theorem fubiniStudySelfIntersection_one : fubiniStudySelfIntersection 1 = 1 / 2 := by
  simp [harmonic_succ, harmonic_zero]

/-- Explicit value on `ℙ²_ℤ`: `fubiniStudySelfIntersection 2 = 5 / 4`. -/
theorem fubiniStudySelfIntersection_two : fubiniStudySelfIntersection 2 = 5 / 4 := by
  simp [harmonic_succ, harmonic_zero]
  norm_num

/-- Explicit value on `ℙ³_ℤ`: `fubiniStudySelfIntersection 3 = 13 / 6`. -/
theorem fubiniStudySelfIntersection_three : fubiniStudySelfIntersection 3 = 13 / 6 := by
  simp [harmonic_succ, harmonic_zero]
  norm_num

private theorem harmonic_cast_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [harmonic_cast_eq_sum_range]
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem harmonic_cast_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (harmonic n : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have h1 : 0 ≤ (harmonic m : ℝ) := harmonic_cast_nonneg m
    have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
    linarith

/-- `fubiniStudySelfIntersection n` is nonnegative for all `n`. -/
theorem fubiniStudySelfIntersection_nonneg (n : ℕ) : 0 ≤ fubiniStudySelfIntersection n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fubiniStudySelfIntersection_succ]
    exact add_nonneg ih (mul_nonneg (by norm_num) (harmonic_cast_nonneg (n + 1)))

/-- `fubiniStudySelfIntersection n` is strictly positive for all `n ≥ 1`. -/
theorem fubiniStudySelfIntersection_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < fubiniStudySelfIntersection n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [fubiniStudySelfIntersection_succ]
    have h1 : 0 ≤ fubiniStudySelfIntersection m := fubiniStudySelfIntersection_nonneg m
    have h2 : 0 < (1 / 2 : ℝ) * (harmonic (m + 1) : ℝ) :=
      mul_pos (by norm_num) (harmonic_cast_pos (Nat.succ_pos m))
    linarith

/-! ### Instantiation on `ProjectiveArithChowRing` and Sharpness Witnesses -/

/-- The Fubini--Study metrized hyperplane class on `ProjectiveArithChowRing (n + 1)`,
normalized so that its top arithmetic self-intersection equals `fubiniStudySelfIntersection n`. -/
def fubiniStudyHyperplaneClass (n : ℕ) : ProjectiveArithChowRing (n + 1) :=
  projectiveHyperplaneClass (n + 1) (fubiniStudySelfIntersection n / ((n + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `fubiniStudyHyperplaneClass`. -/
theorem fubiniStudyHyperplaneClass_def (n : ℕ) :
    fubiniStudyHyperplaneClass n =
      projectiveHyperplaneClass (n + 1) (fubiniStudySelfIntersection n / ((n + 1 : ℕ) : ℝ)) := by
  rfl

/-- Top arithmetic self-intersection of `fubiniStudyHyperplaneClass n` equals
`fubiniStudySelfIntersection n`. -/
theorem chowArithmeticPairing_fubiniStudyHyperplaneClass_evalDiag (n : ℕ) :
    (chowArithmeticPairing n (projectiveArithDeg (n + 1) 0)).evalDiag
        (fubiniStudyHyperplaneClass n) =
      fubiniStudySelfIntersection n := by
  rw [chowArithmeticPairing_evalDiag, fubiniStudyHyperplaneClass_def,
    arithVol_projectiveHyperplaneClass (Nat.succ_pos n)]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- On `ℙ¹_ℤ`, the Fubini--Study top self-intersection equals `1 / 2`. -/
theorem chowArithmeticPairing_fubiniStudyHyperplaneClass_one :
    (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1) = 1 / 2 := by
  rw [chowArithmeticPairing_fubiniStudyHyperplaneClass_evalDiag, fubiniStudySelfIntersection_one]

/-- Positive non-vacuity witness for `IsArithmeticPairing` on `ProjectiveArithChowRing (n + 1)`.
-/
theorem isArithmeticPairing_projective (n : ℕ) :
    IsArithmeticPairing n (chowArithmeticPairing n (projectiveArithDeg (n + 1) 0))
      (chowGenericPairing n (truncatedComplexInt (n + 1)))
      (projectiveChern (n + 1)).toLinearMap
      (constMetricLinearMap (projectivePureArchClosed (n + 1))) := by
  have : IsArithmeticChowRing (n + 1) (projectiveArithDeg (n + 1) 0)
      (projectiveChern (n + 1)) (truncatedComplexInt (n + 1))
      (projectivePureArchClosed (n + 1)) :=
    isArithmeticChowRing_projective (n + 1) 0
  exact isArithmeticPairing_of_isArithmeticChowRing

/-- Shifting `fubiniStudyHyperplaneClass n` by a constant metric `c` changes its top
self-intersection by `(n + 1) * c`. -/
theorem chowArithmeticPairing_fubiniStudyHyperplaneClass_add_constTwist (n : ℕ) (c : ℝ) :
    (chowArithmeticPairing n (projectiveArithDeg (n + 1) 0)).evalDiag
        (fubiniStudyHyperplaneClass n + constMetric (projectivePureArchClosed (n + 1)) c) =
      fubiniStudySelfIntersection n + ((n + 1 : ℕ) : ℝ) * c := by
  have htwist := evalDiag_add_constTwist (isArithmeticPairing_projective n)
    (fubiniStudyHyperplaneClass n) c
  rw [constMetricLinearMap_apply] at htwist
  rw [htwist, chowArithmeticPairing_fubiniStudyHyperplaneClass_evalDiag]
  have hvol : (chowGenericPairing n (truncatedComplexInt (n + 1))).evalDiag
      ((projectiveChern (n + 1)).toLinearMap (fubiniStudyHyperplaneClass n)) = 1 := by
    change (chowGenericPairing n (truncatedComplexInt (n + 1))).evalDiag
      (projectiveChern (n + 1) (fubiniStudyHyperplaneClass n)) = 1
    rw [chowGenericPairing_evalDiag, fubiniStudyHyperplaneClass_def,
      complexVol_projectiveHyperplaneClass (Nat.succ_pos n)]
  rw [hvol, mul_one]

/-- The Fubini--Study nef cone on `ProjectiveArithChowRing (n + 1)`, consisting of nonnegative
combinations `a • fubiniStudyHyperplaneClass n + constMetric c` (`0 ≤ a`, `0 ≤ c`). -/
def fubiniStudyNefCone (n : ℕ) : ConvexCone ℝ (ProjectiveArithChowRing (n + 1)) where
  carrier := {x | ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧
    x = a • fubiniStudyHyperplaneClass n + constMetric (projectivePureArchClosed (n + 1)) c}
  smul_mem' := by
    rintro t ht _ ⟨a, c, ha, hc, rfl⟩
    refine ⟨t * a, t * c, mul_nonneg (le_of_lt ht) ha, mul_nonneg (le_of_lt ht) hc, ?_⟩
    rw [smul_add, smul_smul, constMetric_eq_smul, constMetric_eq_smul, smul_smul]
  add_mem' := by
    rintro _ ⟨a₁, c₁, ha₁, hc₁, rfl⟩ _ ⟨a₂, c₂, ha₂, hc₂, rfl⟩
    refine ⟨a₁ + a₂, c₁ + c₂, add_nonneg ha₁ ha₂, add_nonneg hc₁ hc₂, ?_⟩
    rw [add_smul, constMetric_add]
    abel

/-- Characterization of membership in `fubiniStudyNefCone n`. -/
theorem mem_fubiniStudyNefCone_iff (n : ℕ) (x : ProjectiveArithChowRing (n + 1)) :
    x ∈ fubiniStudyNefCone n ↔
      ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧
        x = a • fubiniStudyHyperplaneClass n +
          constMetric (projectivePureArchClosed (n + 1)) c := by
  rfl

/-- The Fubini--Study hyperplane class belongs to `fubiniStudyNefCone n`. -/
theorem fubiniStudyHyperplaneClass_mem_fubiniStudyNefCone (n : ℕ) :
    fubiniStudyHyperplaneClass n ∈ fubiniStudyNefCone n :=
  ⟨1, 0, zero_le_one, le_rfl, by simp [constMetric_zero]⟩

/-- Every nonnegative constant-metric twist belongs to `fubiniStudyNefCone n`. -/
theorem constMetric_mem_fubiniStudyNefCone (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    constMetric (projectivePureArchClosed (n + 1)) c ∈ fubiniStudyNefCone n :=
  ⟨0, c, le_rfl, hc, by simp⟩

private theorem multilinear_smul_finset {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    [Module ℝ M] (B : (ι → M) →ₘₗ[ℝ] ℝ)
    (a : ι → ℝ) (x : M) (s : Finset ι) :
    B (fun i ↦ if i ∈ s then a i • x else x) = (∏ i ∈ s, a i) * B (fun _ ↦ x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hupd :
        (fun i ↦ if i ∈ insert b s then a i • x else x) =
          Function.update (fun i ↦ if i ∈ s then a i • x else x) b (a b • x) := by
      ext i
      by_cases h : i = b
      · subst h; simp
      · simp [Function.update, h]
    have hupd1 :
        Function.update (fun i ↦ if i ∈ s then a i • x else x) b x =
          fun i ↦ if i ∈ s then a i • x else x := by
      ext i
      by_cases h : i = b
      · subst h; simp [hb]
      · simp [Function.update, h]
    rw [hupd, B.map_update_smul, hupd1, ih, Finset.prod_insert hb, smul_eq_mul, RingHom.id_apply,
      mul_assoc]

private theorem multilinear_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ}
    (B : (Fin k → M) →ₘₗ[ℝ] ℝ) (a : Fin k → ℝ) (x : M) :
    B (fun i ↦ a i • x) = (∏ i : Fin k, a i) * B.evalDiag x := by
  simpa using multilinear_smul_finset B a x (Finset.univ : Finset (Fin k))

private theorem chowArithmeticPairing_fubiniStudy_tuple (n : ℕ) (a c : Fin (n + 1) → ℝ) :
    chowArithmeticPairing n (projectiveArithDeg (n + 1) 0)
        (fun i ↦ a i • fubiniStudyHyperplaneClass n +
          constMetric (projectivePureArchClosed (n + 1)) (c i)) =
      (∏ i : Fin (n + 1), a i) * fubiniStudySelfIntersection n +
        ∑ j : Fin (n + 1), c j * ∏ i : Fin n, a (j.succAbove i) := by
  have h1 := pairing_add_constTwist_tuple (isArithmeticPairing_projective n)
    (fun i ↦ a i • fubiniStudyHyperplaneClass n) c
  simp only [constMetricLinearMap_apply] at h1
  rw [h1]
  congr 1
  · rw [multilinear_smul, chowArithmeticPairing_fubiniStudyHyperplaneClass_evalDiag]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hterm :
        (fun i : Fin n ↦
          (projectiveChern (n + 1)).toLinearMap
            (a (j.succAbove i) • fubiniStudyHyperplaneClass n)) =
        (fun i : Fin n ↦ a (j.succAbove i) • truncatedHyperplane (n + 1)) := by
      ext i
      change projectiveChern (n + 1) (a (j.succAbove i) • fubiniStudyHyperplaneClass n) = _
      rw [map_smul, fubiniStudyHyperplaneClass_def, projectiveChern_hyperplaneClass]
    rw [hterm, multilinear_smul]
    have hint : (chowGenericPairing n (truncatedComplexInt (n + 1))).evalDiag
        (truncatedHyperplane (n + 1)) = 1 := by
      rw [MultilinearMap.evalDiag_apply, chowGenericPairing_apply, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      simpa using truncatedComplexInt_hyperplane_pow (n := n + 1) (Nat.succ_pos n)
    rw [hint, mul_one]

/-- The concrete projective tower `ℙ⁰_ℤ ⊂ ℙ¹_ℤ ⊂ ⋯ ⊂ ℙⁿ_ℤ` equipped with its Fubini--Study
arithmetic intersection pairings and nef cones. -/
def fubiniStudySlicingTower : ArithSlicingTower.{0, 0} where
  Space _ := PUnit
  Pic d _ := ProjectiveArithChowRing (d + 1)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  pairing d _ := chowArithmeticPairing d (projectiveArithDeg (d + 1) 0)
  cone d _ := fubiniStudyNefCone d

/-- The projective Fubini--Study tower satisfies exact Bost--Gillet--Soule / Zhang hypersurface
slicing, with the Archimedean Green term supplied by `(1 / 2) * harmonic (d + 1)`. -/
theorem hasEffectiveSlicing_fubiniStudySlicingTower :
    HasEffectiveSlicing fubiniStudySlicingTower := by
  constructor
  · intro _ L hL
    rcases (mem_fubiniStudyNefCone_iff 0 (L 0)).mp (hL 0) with ⟨a0, c0, _, hc0, hL0⟩
    have hfun : L = fun _ : Fin 1 ↦
        a0 • fubiniStudyHyperplaneClass 0 + constMetric (projectivePureArchClosed 1) c0 := by
      ext i; fin_cases i; exact hL0
    change 0 ≤ chowArithmeticPairing 0 (projectiveArithDeg 1 0) L
    rw [hfun, chowArithmeticPairing_fubiniStudy_tuple 0 (fun _ ↦ a0) (fun _ ↦ c0)]
    simpa [Fin.sum_univ_one] using hc0
  · intro d _ L hL
    have hex : ∀ i : Fin (d + 2), ∃ ac : ℝ × ℝ,
        0 ≤ ac.1 ∧ 0 ≤ ac.2 ∧
        L i = ac.1 • fubiniStudyHyperplaneClass (d + 1) +
          constMetric (projectivePureArchClosed (d + 2)) ac.2 := by
      intro i
      rcases (mem_fubiniStudyNefCone_iff (d + 1) (L i)).mp (hL i) with ⟨a, c, ha, hc, hLi⟩
      exact ⟨(a, c), ha, hc, hLi⟩
    choose ac hac1 hac2 hLac using hex
    let a : Fin (d + 2) → ℝ := fun i ↦ (ac i).1
    let c : Fin (d + 2) → ℝ := fun i ↦ (ac i).2
    let a' : Fin (d + 1) → ℝ := fun i ↦ a i.succ
    let c' : Fin (d + 1) → ℝ := fun i ↦ c i.succ
    let Lres : Fin 1 → Fin (d + 1) → ProjectiveArithChowRing (d + 1) :=
      fun _ i ↦ a' i • fubiniStudyHyperplaneClass d +
        constMetric (projectivePureArchClosed (d + 1)) (c' i)
    let g : ℝ :=
      (∏ i : Fin (d + 2), a i) * ((1 / 2 : ℝ) * (harmonic (d + 1) : ℝ)) +
        c 0 * ∏ i : Fin (d + 1), a' i
    refine ⟨1, g, 1, fun _ ↦ PUnit.unit, fun _ ↦ a 0, Lres, zero_lt_one, ?_, ?_, ?_, ?_⟩
    · exact add_nonneg
        (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hac1 i)
          (mul_nonneg (by norm_num) (harmonic_cast_nonneg (d + 1))))
        (mul_nonneg (hac2 0) (Finset.prod_nonneg fun i _ ↦ hac1 i.succ))
    · intro _; exact hac1 0
    · intro _ i; exact ⟨a' i, c' i, hac1 i.succ, hac2 i.succ, rfl⟩
    · change 1 * chowArithmeticPairing (d + 1) (projectiveArithDeg (d + 2) 0) L =
        g + ∑ _ : Fin 1, a 0 * chowArithmeticPairing d (projectiveArithDeg (d + 1) 0) (Lres 0)
      have hL_eq : L = fun i ↦ a i • fubiniStudyHyperplaneClass (d + 1) +
          constMetric (projectivePureArchClosed (d + 2)) (c i) := funext hLac
      rw [one_mul, hL_eq, chowArithmeticPairing_fubiniStudy_tuple (d + 1) a c,
        Fin.sum_univ_one, chowArithmeticPairing_fubiniStudy_tuple d a' c',
        fubiniStudySelfIntersection_succ, mul_add, Fin.sum_univ_succ]
      have hprod_succ : (∏ i : Fin (d + 2), a i) = a 0 * ∏ i : Fin (d + 1), a' i :=
        Fin.prod_univ_succ a
      have hsum_succ :
          ∑ j : Fin (d + 1), c j.succ * ∏ i : Fin (d + 1), a (j.succ.succAbove i) =
            a 0 * ∑ j : Fin (d + 1), c' j * ∏ i : Fin d, a' (j.succAbove i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hprod_j :
            ∏ i : Fin (d + 1), a (j.succ.succAbove i) =
              a 0 * ∏ i : Fin d, a' (j.succAbove i) := by
          rw [Fin.prod_univ_succ]
          congr 1
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          dsimp only [a']
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
        rw [hprod_j]
        dsimp [c']
        ring
      have hzero_term :
          c 0 * ∏ i : Fin (d + 1), a ((0 : Fin (d + 2)).succAbove i) =
            c 0 * ∏ i : Fin (d + 1), a' i := rfl
      rw [hzero_term, hsum_succ, hprod_succ]
      dsimp [g]
      rw [hprod_succ]
      ring

/-- Non-vacuity witness: `fubiniStudyNefCone n` is an `IsArithNefCone` for every `n : ℕ`,
proved via `isArithNefCone_of_hasEffectiveSlicing`. -/
theorem isArithNefCone_fubiniStudyNefCone (n : ℕ) :
    IsArithNefCone n (chowArithmeticPairing n (projectiveArithDeg (n + 1) 0))
      (chowGenericPairing n (truncatedComplexInt (n + 1)))
      (projectiveChern (n + 1)).toLinearMap
      (constMetricLinearMap (projectivePureArchClosed (n + 1)))
      (fubiniStudyNefCone n) := by
  exact @isArithNefCone_of_hasEffectiveSlicing fubiniStudySlicingTower
    hasEffectiveSlicing_fubiniStudySlicingTower n PUnit.unit
    (TruncatedFormRing (n + 1)) _ _
    (chowGenericPairing n (truncatedComplexInt (n + 1)))
    (projectiveChern (n + 1)).toLinearMap
    (constMetricLinearMap (projectivePureArchClosed (n + 1)))
    (isArithmeticPairing_projective n)
    (fun c hc ↦ constMetric_mem_fubiniStudyNefCone n hc)

/-- Negative sharpness witness: a non-symmetric bilinear pairing
(`MultilinearMap.asymBilinearFinTwo ℝ`) fails `IsArithmeticPairing` for every choice of generic
pairing, restriction, and constant twist. -/
theorem not_isArithmeticPairing_asymBilinearFinTwo {PK : Type*} [AddCommGroup PK] [Module ℝ PK]
    (BK : (Fin 1 → PK) →ₘₗ[ℝ] ℝ)
    (res : (Fin 2 → ℝ) →ₗ[ℝ] PK) (constTwist : ℝ →ₗ[ℝ] (Fin 2 → ℝ)) :
    ¬ IsArithmeticPairing 1 (MultilinearMap.asymBilinearFinTwo ℝ) BK res constTwist :=
  fun h ↦ MultilinearMap.not_isSymmetric_asymBilinearFinTwo h.isSymmetric

/-- Negative sharpness witness on `ℙ¹_ℤ`: a negative constant-metric twist `c = -1` produces a
strictly negative self-intersection `-3 / 2 < 0` and exits `fubiniStudyNefCone 1`. -/
theorem fubiniStudyHyperplaneClass_one_neg_twist :
    (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1 + constMetric (projectivePureArchClosed 2) (-1)) =
      -(3 / 2 : ℝ) ∧
    (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
        (fubiniStudyHyperplaneClass 1 + constMetric (projectivePureArchClosed 2) (-1)) < 0 ∧
    (fubiniStudyHyperplaneClass 1 + constMetric (projectivePureArchClosed 2) (-1)) ∉
      fubiniStudyNefCone 1 := by
  have heq :
      (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
          (fubiniStudyHyperplaneClass 1 + constMetric (projectivePureArchClosed 2) (-1)) =
        -(3 / 2 : ℝ) := by
    rw [chowArithmeticPairing_fubiniStudyHyperplaneClass_add_constTwist,
      fubiniStudySelfIntersection_one]
    norm_num
  have hlt :
      (chowArithmeticPairing 1 (projectiveArithDeg 2 0)).evalDiag
          (fubiniStudyHyperplaneClass 1 + constMetric (projectivePureArchClosed 2) (-1)) < 0 := by
    rw [heq]; norm_num
  have hnotmem :
      (fubiniStudyHyperplaneClass 1 + constMetric (projectivePureArchClosed 2) (-1)) ∉
        fubiniStudyNefCone 1 := by
    intro hmem
    have hnn := evalDiag_nonneg_of_mem_arithNefCone (isArithNefCone_fubiniStudyNefCone 1) hmem
    linarith
  exact ⟨heq, hlt, hnotmem⟩

/-- Non-degenerate joint-hypothesis witness for `IsArithmeticProjectionFormula` and
`IsAdjointProjectionPair` of degree `2` on `ProjectiveArithChowRing (n + 1)`, with doubled
pairing `BX = 2 • BY`, `BKX = 2 • BKY`, `pullback = id`, and `pushforward = 2 • id`. -/
private theorem projective_projection_and_adjoint_witness (n : ℕ) :
    let BY := chowArithmeticPairing n (projectiveArithDeg (n + 1) 0)
    let BKY := chowGenericPairing n (truncatedComplexInt (n + 1))
    let res := (projectiveChern (n + 1)).toLinearMap
    let twist := constMetricLinearMap (projectivePureArchClosed (n + 1))
    let BX := (2 : ℝ) • BY
    let BKX := (2 : ℝ) • BKY
    let pullback : ProjectiveArithChowRing (n + 1) →ₗ[ℝ] ProjectiveArithChowRing (n + 1) :=
      LinearMap.id
    let pushforward : ProjectiveArithChowRing (n + 1) →ₗ[ℝ] ProjectiveArithChowRing (n + 1) :=
      (2 : ℝ) • LinearMap.id
    IsArithmeticPairing n BX BKX res twist ∧
    IsArithmeticPairing n BY BKY res twist ∧
    IsArithmeticProjectionFormula BX BY pullback 2 ∧
    IsAdjointProjectionPair BX BY pullback pushforward ∧
    res.comp pullback = LinearMap.id.comp res ∧
    pullback (twist 1) = twist 1 ∧
    (∀ c : ℝ, pushforward (twist c) = twist (2 * c)) ∧
    pushforward (pullback (fubiniStudyHyperplaneClass n)) =
      (2 : ℝ) • fubiniStudyHyperplaneClass n := by
  intro BY BKY res twist BX BKX pullback pushforward
  have hY : IsArithmeticPairing n BY BKY res twist := isArithmeticPairing_projective n
  have hX : IsArithmeticPairing n BX BKX res twist :=
    ⟨hY.isSymmetric.smul 2, hY.isSymmetric_generic.smul 2, hY.res_constTwist, fun c L ↦ by
      change (2 : ℝ) * BY (Fin.cons (twist c) L) = c * ((2 : ℝ) * BKY (res ∘ L))
      rw [hY.pairing_constTwist]; ring⟩
  refine ⟨hX, hY, fun L ↦ rfl, fun α L ↦ ?_, rfl, rfl, fun c ↦ ?_, rfl⟩
  · change (2 : ℝ) * BY (Fin.cons α L) = BY (Fin.cons ((2 : ℝ) • α) L)
    have hupd : (Fin.cons ((2 : ℝ) • α) L : Fin (n + 1) → ProjectiveArithChowRing (n + 1)) =
        Function.update (Fin.cons α L : Fin (n + 1) → ProjectiveArithChowRing (n + 1))
          (0 : Fin (n + 1)) ((2 : ℝ) • α) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hupd0 :
        Function.update (Fin.cons α L : Fin (n + 1) → ProjectiveArithChowRing (n + 1))
          (0 : Fin (n + 1)) α = Fin.cons α L := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hupd, BY.map_update_smul, hupd0, smul_eq_mul, RingHom.id_apply]
  · change (2 : ℝ) • twist c = twist (2 * c)
    rw [← map_smul, smul_eq_mul]

end

end FubiniStudy

end

end PaperLib.AlgebraicGeometry.Arakelov
