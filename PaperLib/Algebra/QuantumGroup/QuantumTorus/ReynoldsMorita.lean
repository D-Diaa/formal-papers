/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.CrossedProduct.Basic
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.TwistedHochschild
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reynolds Corner and Morita Invariance for Twisted Zeroth Hochschild Homology

For a finite group `W` with `|W| ∈ Rˣ` acting on an `R`-algebra `D` via `α : W →* (D ≃ₐ[R] D)` and
a `W`-equivariant `R`-algebra endomorphism `γ : D →ₐ[R] D`, this module constructs the Reynolds
idempotent corner in the skew group algebra `D ⋊ W` and proves full-corner Morita invariance for
`γ`-twisted zeroth Hochschild homology:

1. **Fixed subalgebra and equivariant extensions (`QuantumTorus`)**: the `W`-fixed `R`-subalgebra
   `QuantumTorus.algAutFixedSubalgebra α`, restriction `QuantumTorus.fixedSubalgebraAlgHom α γ` to
   `D^W`, and extension `QuantumTorus.crossedAlgHom α γ` to the skew group algebra.
2. **Reynolds idempotent and corner projection (`QuantumTorus`)**: the Reynolds idempotent
   `QuantumTorus.reynoldsIdempotent α hu`, the Reynolds projection
   `QuantumTorus.crossedReynolds α hu`, corner compression
   `QuantumTorus.reynoldsIdempotent_mul_mul_reynoldsIdempotent`, and corner multiplicativity
   `QuantumTorus.crossedReynolds_mul_reynoldsIdempotent_mul`.
3. **Full-idempotent Morita isomorphism (`QuantumTorus`)**: characterization of fullness via
   `Fin n`-indexed decompositions `QuantumTorus.mem_span_reynoldsIdempotent_iff`, automatic
   fullness for simple skew group algebras
   `QuantumTorus.exists_mul_reynoldsIdempotent_mul_of_isSimpleRing`, and the `R`-linear
   isomorphism `QuantumTorus.twistedHH0FixedEquivCrossed` (with characteristic-zero simplicity
   specialization `QuantumTorus.twistedHH0FixedEquivCrossedOfSimple`).
4. **Concrete positive and sharpness witnesses (`QuantumTorus`)**: `ℤˣ` coordinate swap on
   `ℚ × ℚ` realizes a two-term full Reynolds corner with `finrank ℚ (TwistedHH0 ...) = 1`, whereas
   the trivial `ℤˣ`-action on `ℚ` fails fullness.

## Main declarations

* `QuantumTorus.algAutFixedSubalgebra`, `QuantumTorus.fixedSubalgebraAlgHom`,
  `QuantumTorus.crossedAlgHom`.
* `QuantumTorus.reynoldsIdempotent`, `QuantumTorus.crossedReynolds`,
  `QuantumTorus.reynoldsIdempotent_mul_mul_reynoldsIdempotent`,
  `QuantumTorus.crossedReynolds_mul_reynoldsIdempotent_mul`.
* `QuantumTorus.mem_span_reynoldsIdempotent_iff`,
  `QuantumTorus.exists_mul_reynoldsIdempotent_mul_of_mem_span`,
  `QuantumTorus.exists_mul_reynoldsIdempotent_mul_of_isSimpleRing`,
  `QuantumTorus.twistedHH0FixedEquivCrossed`, `QuantumTorus.twistedHH0FixedEquivCrossedOfSimple`.
* `QuantumTorus.unitsIntRatProdAut`,
  `QuantumTorus.exists_mul_reynoldsIdempotent_mul_unitsIntRatProdAut`,
  `QuantumTorus.finrank_twistedHH0_crossed_unitsIntRatProdAut`,
  `QuantumTorus.not_exists_mul_reynoldsIdempotent_mul_trivial_rat`.
-/

public section

namespace QuantumTorus

open PaperLib.CrossedSystem (ofAlgAutHom ofAlgAutHom_action ofAlgAutHom_factor)
open TauCeti.CrossedSystem.Algebra
  (inc basis inc_apply smul_def basis_one basis_mul_inc basis_mul_basis induction_on)

/-! ### 1. Fixed subalgebra and equivariant algebra homomorphisms -/

section FixedSubalgebraAndHom

variable {R D W : Type*} [CommRing R] [Ring D] [Algebra R D] [Monoid W]

/-- The `W`-fixed `R`-subalgebra `{ d : D | ∀ w : W, α w d = d }` associated to
`α : W →* (D ≃ₐ[R] D)`. -/
def algAutFixedSubalgebra (α : W →* (D ≃ₐ[R] D)) : Subalgebra R D where
  carrier := { d : D | ∀ w : W, α w d = d }
  algebraMap_mem' r w := (α w).commutes r
  mul_mem' hx hy w := by rw [map_mul, hx w, hy w]
  add_mem' hx hy w := by rw [map_add, hx w, hy w]

/-- Definitional carrier unfolding of `QuantumTorus.algAutFixedSubalgebra`. -/
theorem algAutFixedSubalgebra_def (α : W →* (D ≃ₐ[R] D)) :
    (algAutFixedSubalgebra α : Set D) = { d : D | ∀ w : W, α w d = d } := by
  rfl

/-- Membership in `algAutFixedSubalgebra α`: `d` is fixed by `α w` for every `w : W`. -/
@[simp, grind =]
theorem mem_algAutFixedSubalgebra_iff {α : W →* (D ≃ₐ[R] D)} {d : D} :
    d ∈ algAutFixedSubalgebra α ↔ ∀ w : W, α w d = d :=
  Iff.rfl

/-- Restriction of a `W`-equivariant `R`-algebra endomorphism `γ : D →ₐ[R] D` to
`algAutFixedSubalgebra α`. -/
def fixedSubalgebraAlgHom (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ) :
    algAutFixedSubalgebra α →ₐ[R] algAutFixedSubalgebra α where
  toFun d := ⟨γ d.1, fun w ↦ by
    have hc := (AlgHom.congr_fun (hcomm w) d.1).symm
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, d.2 w] using hc⟩
  map_one' := Subtype.ext (map_one γ)
  map_mul' x y := Subtype.ext (map_mul γ x.1 y.1)
  map_zero' := Subtype.ext (map_zero γ)
  map_add' x y := Subtype.ext (map_add γ x.1 y.1)
  commutes' r := Subtype.ext (γ.commutes r)

/-- Definitional unfolding of `QuantumTorus.fixedSubalgebraAlgHom` on underlying elements. -/
theorem fixedSubalgebraAlgHom_def (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (d : algAutFixedSubalgebra α) :
    (fixedSubalgebraAlgHom α γ hcomm d : D) = γ (d : D) := by
  rfl

/-- Coercion of `fixedSubalgebraAlgHom α γ hcomm d` to `D` equals `γ d`. -/
@[simp, grind =]
theorem fixedSubalgebraAlgHom_apply_coe (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (d : algAutFixedSubalgebra α) :
    (fixedSubalgebraAlgHom α γ hcomm d : D) = γ (d : D) := by
  rfl

/-- Extension of a `W`-equivariant `R`-algebra endomorphism `γ : D →ₐ[R] D` to the skew group
algebra `TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)`, sending `inc d * basis w` to
`inc (γ d) * basis w`. -/
noncomputable def crossedAlgHom (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ) :
    TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) →ₐ[R]
      TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) :=
  TauCeti.CrossedSystem.Algebra.lift ((inc (ofAlgAutHom α)).comp γ) (basis (ofAlgAutHom α))
    (fun w d ↦ by
      have hc := AlgHom.congr_fun (hcomm w) d
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hc
      rw [AlgHom.comp_apply, basis_mul_inc, ofAlgAutHom_action, ← hc, AlgHom.comp_apply])
    (fun _ _ ↦ by simp) basis_one

/-- Definitional unfolding of `QuantumTorus.crossedAlgHom` via `CrossedSystem.Algebra.lift`. -/
theorem crossedAlgHom_def (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ) :
    crossedAlgHom α γ hcomm =
      TauCeti.CrossedSystem.Algebra.lift ((inc (ofAlgAutHom α)).comp γ) (basis (ofAlgAutHom α))
        (fun w d ↦ by
          have hc := AlgHom.congr_fun (hcomm w) d
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hc
          rw [AlgHom.comp_apply, basis_mul_inc, ofAlgAutHom_action, ← hc, AlgHom.comp_apply])
        (fun _ _ ↦ by simp) basis_one := by
  rfl

/-- `crossedAlgHom α γ hcomm` maps `inc _ d` to `inc _ (γ d)`. -/
@[simp, grind =]
theorem crossedAlgHom_inc {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ} (d : D) :
    crossedAlgHom α γ hcomm (inc (ofAlgAutHom α) d) = inc (ofAlgAutHom α) (γ d) := by
  rw [crossedAlgHom, TauCeti.CrossedSystem.Algebra.lift_inc, AlgHom.comp_apply]

/-- `crossedAlgHom α γ hcomm` fixes every group basis element `basis _ w`. -/
@[simp, grind =]
theorem crossedAlgHom_basis {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ} (w : W) :
    crossedAlgHom α γ hcomm (basis (ofAlgAutHom α) w) = basis (ofAlgAutHom α) w := by
  rw [crossedAlgHom, TauCeti.CrossedSystem.Algebra.lift_basis]

/-- `crossedAlgHom α γ hcomm` maps `d • basis _ w` to `γ d • basis _ w`. -/
@[simp, grind =]
theorem crossedAlgHom_smul_basis {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ} (w : W) (d : D) :
    crossedAlgHom α γ hcomm (d • basis (ofAlgAutHom α) w) = γ d • basis (ofAlgAutHom α) w := by
  rw [smul_def, map_mul, crossedAlgHom_inc, crossedAlgHom_basis, ← smul_def]

end FixedSubalgebraAndHom

/-! ### 2. Reynolds idempotent and corner compression -/

section ReynoldsCorner

variable {R D W : Type*} [CommRing R] [Ring D] [Algebra R D] [Group W] [Fintype W]

/-- The Reynolds idempotent `|W|⁻¹ • ∑ w : W, basis _ w` in the skew group algebra
`TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)`. -/
noncomputable def reynoldsIdempotent (α : W →* (D ≃ₐ[R] D)) (hu : IsUnit (Fintype.card W : R)) :
    TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) :=
  (↑hu.unit⁻¹ : R) • ∑ w : W, basis _ w

/-- Definitional formula for `QuantumTorus.reynoldsIdempotent`. -/
theorem reynoldsIdempotent_def (α : W →* (D ≃ₐ[R] D)) (hu : IsUnit (Fintype.card W : R)) :
    reynoldsIdempotent α hu = (↑hu.unit⁻¹ : R) • ∑ w : W, basis _ w := by
  rfl

private lemma basis_mul_sum_basis (α : W →* (D ≃ₐ[R] D)) (g : W) :
    basis (ofAlgAutHom α) g * ∑ w : W, basis (ofAlgAutHom α) w =
      ∑ w : W, basis (ofAlgAutHom α) w := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w ↦ by simp

/-- The Reynolds element is idempotent: `e * e = e`. -/
@[simp]
theorem reynoldsIdempotent_mul_self {α : W →* (D ≃ₐ[R] D)} {hu : IsUnit (Fintype.card W : R)} :
    reynoldsIdempotent α hu * reynoldsIdempotent α hu = reynoldsIdempotent α hu := by
  rw [reynoldsIdempotent_def, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
  have hsum :
      ∑ g : W, (basis (ofAlgAutHom α) g * ∑ w : W, basis (ofAlgAutHom α) w) =
        (Fintype.card W : R) • ∑ w : W, basis (ofAlgAutHom α) w := by
    simp_rw [basis_mul_sum_basis, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, mul_assoc (↑hu.unit⁻¹ : R), IsUnit.val_inv_mul, mul_one]

/-- Every element of `algAutFixedSubalgebra α` commutes with `reynoldsIdempotent α hu`. -/
theorem inc_fixed_comm_reynoldsIdempotent {α : W →* (D ≃ₐ[R] D)}
    {hu : IsUnit (Fintype.card W : R)} (a : algAutFixedSubalgebra α) :
    inc (ofAlgAutHom α) (a : D) * reynoldsIdempotent α hu =
      reynoldsIdempotent α hu * inc (ofAlgAutHom α) (a : D) := by
  rw [reynoldsIdempotent_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [basis_mul_inc, ofAlgAutHom_action, a.2 w]

/-- `crossedAlgHom α γ hcomm` fixes `reynoldsIdempotent α hu`. -/
@[simp]
theorem crossedAlgHom_reynoldsIdempotent {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ}
    {hu : IsUnit (Fintype.card W : R)} :
    crossedAlgHom α γ hcomm (reynoldsIdempotent α hu) = reynoldsIdempotent α hu := by
  rw [reynoldsIdempotent_def, map_smul, map_sum]
  simp only [crossedAlgHom_basis]

/-- When `D` is nontrivial, `reynoldsIdempotent α hu` is nonzero. -/
theorem reynoldsIdempotent_ne_zero [Nontrivial D] (α : W →* (D ≃ₐ[R] D))
    (hu : IsUnit (Fintype.card W : R)) : reynoldsIdempotent α hu ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun x ↦ (basis (ofAlgAutHom α)).repr x 1) h0
  rw [reynoldsIdempotent_def, ← algebraMap_smul D (↑hu.unit⁻¹ : R), map_smul, map_sum,
    Finsupp.smul_apply, Finset.sum_apply', map_zero, Finsupp.zero_apply, smul_eq_mul] at hcoord
  have hsum : ∑ w : W, (basis (ofAlgAutHom α)).repr (basis (ofAlgAutHom α) w) 1 = (1 : D) := by
    rw [Finset.sum_eq_single (1 : W)]
    · rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    · intro w _ hw
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hw.symm]
    · intro hnot; exact absurd (Finset.mem_univ 1) hnot
  rw [hsum, mul_one] at hcoord
  exact ((hu.unit⁻¹.isUnit).map (algebraMap R D)).ne_zero hcoord

private lemma sum_algAut_mem_fixed {α : W →* (D ≃ₐ[R] D)} (r : R) (d : D) :
    r • ∑ g : W, α g d ∈ algAutFixedSubalgebra α := by
  intro w
  rw [map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun g ↦ by rw [← AlgEquiv.mul_apply, ← map_mul]; rfl

/-- The Reynolds `R`-linear projection `B →ₗ[R] algAutFixedSubalgebra α` sending
`d • basis _ w` (`= inc d * basis w`) to `|W|⁻¹ • ∑ g : W, α g d`. -/
noncomputable def crossedReynolds (α : W →* (D ≃ₐ[R] D)) (hu : IsUnit (Fintype.card W : R)) :
    TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) →ₗ[R] algAutFixedSubalgebra α where
  toFun b :=
    ⟨(↑hu.unit⁻¹ : R) • ∑ g : W, α g (∑ w : W, (basis (ofAlgAutHom α)).repr b w),
      sum_algAut_mem_fixed _ _⟩
  map_add' b₁ b₂ := Subtype.ext <| by
    simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, smul_add, Subalgebra.coe_add]
  map_smul' r b := Subtype.ext <| by
    have hrepr : ∀ w, (basis (ofAlgAutHom α)).repr (r • b) w =
        r • (basis (ofAlgAutHom α)).repr b w := fun w ↦ by
      rw [← algebraMap_smul D r, map_smul, Finsupp.smul_apply, algebraMap_smul]
    simp only [hrepr, ← Finset.smul_sum, map_smul, smul_comm r (↑hu.unit⁻¹ : R),
      RingHom.id_apply, SetLike.val_smul]

/-- Definitional formula for `QuantumTorus.crossedReynolds` on underlying elements of `D`. -/
theorem crossedReynolds_def (α : W →* (D ≃ₐ[R] D)) (hu : IsUnit (Fintype.card W : R))
    (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
    (crossedReynolds α hu b : D) =
      (↑hu.unit⁻¹ : R) • ∑ g : W, α g (∑ w : W, (basis (ofAlgAutHom α)).repr b w) := by
  rfl

/-- Evaluating `crossedReynolds α hu` on a monomial `d • basis _ w`. -/
@[simp]
theorem crossedReynolds_smul_basis {α : W →* (D ≃ₐ[R] D)} {hu : IsUnit (Fintype.card W : R)}
    (w : W) (d : D) :
    (crossedReynolds α hu (d • basis (ofAlgAutHom α) w) : D) =
      (↑hu.unit⁻¹ : R) • ∑ g : W, α g d := by
  rw [crossedReynolds_def]
  have hsum : ∑ u : W, (basis (ofAlgAutHom α)).repr (d • basis (ofAlgAutHom α) w) u = d := by
    rw [Finset.sum_eq_single w]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro u _ huw
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne huw,
        smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ w) hnot
  rw [hsum]

/-- Evaluating `crossedReynolds α hu` on `inc d * basis w`. -/
theorem crossedReynolds_inc_mul_basis {α : W →* (D ≃ₐ[R] D)} {hu : IsUnit (Fintype.card W : R)}
    (d : D) (w : W) :
    (crossedReynolds α hu (inc (ofAlgAutHom α) d * basis (ofAlgAutHom α) w) : D) =
      (↑hu.unit⁻¹ : R) • ∑ g : W, α g d := by
  rw [← smul_def, crossedReynolds_smul_basis]

/-- Corner compression identity: `e * b * e = inc (crossedReynolds α hu b) * e`. -/
theorem reynoldsIdempotent_mul_mul_reynoldsIdempotent {α : W →* (D ≃ₐ[R] D)}
    {hu : IsUnit (Fintype.card W : R)}
    (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
    reynoldsIdempotent α hu * b * reynoldsIdempotent α hu =
      inc (ofAlgAutHom α) (crossedReynolds α hu b : D) * reynoldsIdempotent α hu := by
  induction b using induction_on with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ =>
    simp only [mul_add, add_mul, map_add, Subalgebra.coe_add, hb₁, hb₂]
  | smul_basis w d =>
    nth_rw 1 [reynoldsIdempotent_def]
    rw [smul_mul_assoc, smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
    have hterm : ∀ g : W,
        basis (ofAlgAutHom α) g * (d • basis (ofAlgAutHom α) w) * reynoldsIdempotent α hu =
          inc (ofAlgAutHom α) (α g d) * reynoldsIdempotent α hu := fun g ↦ by
      rw [smul_def, ← mul_assoc, basis_mul_inc, ofAlgAutHom_action,
        mul_assoc (inc (ofAlgAutHom α) (α g d)), basis_mul_basis, ofAlgAutHom_factor,
        Units.val_one, map_one, one_mul, mul_assoc, reynoldsIdempotent_def, mul_smul_comm,
        basis_mul_sum_basis]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← map_sum, ← smul_mul_assoc, ← map_smul,
      ← crossedReynolds_smul_basis w d]

/-- Left multiplication by `reynoldsIdempotent α hu` embeds `algAutFixedSubalgebra α` injectively
into the skew group algebra. -/
theorem inc_mul_reynoldsIdempotent_injective (α : W →* (D ≃ₐ[R] D))
    (hu : IsUnit (Fintype.card W : R)) :
    Function.Injective (fun a : algAutFixedSubalgebra α ↦
      inc (ofAlgAutHom α) (a : D) * reynoldsIdempotent α hu) := by
  intro a₁ a₂ ha
  have hrepr : ∀ a : algAutFixedSubalgebra α,
      (basis (ofAlgAutHom α)).repr (inc (ofAlgAutHom α) (a : D) * reynoldsIdempotent α hu) 1 =
        (↑hu.unit⁻¹ : R) • (a : D) := fun a ↦ by
    rw [reynoldsIdempotent_def, mul_smul_comm, Finset.mul_sum,
      ← algebraMap_smul D (↑hu.unit⁻¹ : R), map_smul, map_sum, Finsupp.smul_apply,
      Finset.sum_apply']
    have hsum : ∑ w : W, (basis (ofAlgAutHom α)).repr
        (inc (ofAlgAutHom α) (a : D) * basis (ofAlgAutHom α) w) 1 = (a : D) := by
      rw [Finset.sum_eq_single (1 : W)]
      · rw [← smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro w _ hw
        rw [← smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hw.symm, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ 1) hnot
    rw [hsum, algebraMap_smul]
  have h1 := congrArg (fun x ↦ (basis (ofAlgAutHom α)).repr x 1) ha
  rw [hrepr a₁, hrepr a₂] at h1
  have h2 := congrArg (fun x : D ↦ (Fintype.card W : R) • x) h1
  simp only [smul_smul, IsUnit.mul_val_inv, one_smul] at h2
  exact Subtype.ext h2

/-- `crossedReynolds α hu` is a left inverse to `inc` on `algAutFixedSubalgebra α`. -/
@[simp]
theorem crossedReynolds_inc_fixed {α : W →* (D ≃ₐ[R] D)} {hu : IsUnit (Fintype.card W : R)}
    (a : algAutFixedSubalgebra α) :
    crossedReynolds α hu (inc (ofAlgAutHom α) (a : D)) = a := by
  apply Subtype.ext
  rw [inc_apply, crossedReynolds_smul_basis]
  have hsum : ∑ g : W, α g (a : D) = (Fintype.card W : R) • (a : D) := by
    calc
      ∑ g : W, α g (a : D) = ∑ _g : W, (a : D) := Finset.sum_congr rfl fun g _ ↦ a.2 g
      _ = (Fintype.card W : R) • (a : D) := by
        rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Multiplicativity of `crossedReynolds` across the Reynolds idempotent `e`:
`crossedReynolds (b₁ * e * b₂) = crossedReynolds b₁ * crossedReynolds b₂`. -/
theorem crossedReynolds_mul_reynoldsIdempotent_mul {α : W →* (D ≃ₐ[R] D)}
    {hu : IsUnit (Fintype.card W : R)}
    (b₁ b₂ : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
    crossedReynolds α hu (b₁ * reynoldsIdempotent α hu * b₂) =
      crossedReynolds α hu b₁ * crossedReynolds α hu b₂ := by
  apply inc_mul_reynoldsIdempotent_injective α hu
  dsimp only
  have hL := reynoldsIdempotent_mul_mul_reynoldsIdempotent (α := α) (hu := hu)
    (b₁ * reynoldsIdempotent α hu * b₂)
  have h1 := reynoldsIdempotent_mul_mul_reynoldsIdempotent (α := α) (hu := hu) b₁
  have h2 := reynoldsIdempotent_mul_mul_reynoldsIdempotent (α := α) (hu := hu) b₂
  rw [← hL]
  calc
    reynoldsIdempotent α hu * (b₁ * reynoldsIdempotent α hu * b₂) * reynoldsIdempotent α hu
        = (reynoldsIdempotent α hu * b₁ * reynoldsIdempotent α hu) *
            (reynoldsIdempotent α hu * b₂ * reynoldsIdempotent α hu) := by
          simp only [mul_assoc]
          rw [← mul_assoc (reynoldsIdempotent α hu) (reynoldsIdempotent α hu),
            reynoldsIdempotent_mul_self]
    _ = (inc (ofAlgAutHom α) (crossedReynolds α hu b₁ : D) * reynoldsIdempotent α hu) *
          (inc (ofAlgAutHom α) (crossedReynolds α hu b₂ : D) * reynoldsIdempotent α hu) := by
        rw [h1, h2]
    _ = inc (ofAlgAutHom α) (crossedReynolds α hu b₁ : D) *
          (reynoldsIdempotent α hu * inc (ofAlgAutHom α) (crossedReynolds α hu b₂ : D)) *
          reynoldsIdempotent α hu := by
        simp only [mul_assoc]
    _ = inc (ofAlgAutHom α)
          ((crossedReynolds α hu b₁ * crossedReynolds α hu b₂ : algAutFixedSubalgebra α) : D) *
          reynoldsIdempotent α hu := by
        rw [← inc_fixed_comm_reynoldsIdempotent, mul_assoc, mul_assoc, reynoldsIdempotent_mul_self,
          ← mul_assoc, ← map_mul]
        rfl

/-- `crossedReynolds` intertwines `crossedAlgHom α γ hcomm` and
`fixedSubalgebraAlgHom α γ hcomm`. -/
@[simp]
theorem crossedReynolds_crossedAlgHom {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ}
    {hu : IsUnit (Fintype.card W : R)}
    (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
    crossedReynolds α hu (crossedAlgHom α γ hcomm b) =
      fixedSubalgebraAlgHom α γ hcomm (crossedReynolds α hu b) := by
  induction b using induction_on with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ => simp only [map_add, hb₁, hb₂]
  | smul_basis w d =>
    apply Subtype.ext
    rw [crossedAlgHom_smul_basis, crossedReynolds_smul_basis, fixedSubalgebraAlgHom_apply_coe,
      crossedReynolds_smul_basis, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hc := (AlgHom.congr_fun (hcomm g) d).symm
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using hc

end ReynoldsCorner

/-! ### 3. Full-idempotent Morita invariance for twisted zeroth Hochschild homology -/

section MoritaTwistedHH0

variable {R D W : Type*} [CommRing R] [Ring D] [Algebra R D] [Group W] [Fintype W]

/-- A full-corner decomposition `1 = ∑ i : Fin n, u i * e * v i` exists iff `1` lies in the
two-sided ideal generated by the Reynolds idempotent `e`. -/
theorem mem_span_reynoldsIdempotent_iff (α : W →* (D ≃ₐ[R] D))
    (hu : IsUnit (Fintype.card W : R)) :
    (1 : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) ∈
        TwoSidedIdeal.span {reynoldsIdempotent α hu} ↔
      ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
        ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1 := by
  constructor
  · intro h1
    rw [TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at h1
    refine AddSubgroup.closure_induction (fun z hz ↦ ?_)
      ⟨0, Fin.elim0, Fin.elim0, rfl⟩ ?_ ?_ h1
    · rcases hz with ⟨-, ⟨u, -, y, hy, rfl⟩, v, -, rfl⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨1, fun _ ↦ u, fun _ ↦ v, Fin.sum_univ_one _⟩
    · rintro _ _ _ _ ⟨n₁, u₁, v₁, h₁⟩ ⟨n₂, u₂, v₂, h₂⟩
      refine ⟨n₁ + n₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, h₁, h₂]
    · rintro _ _ ⟨n, u, v, hn⟩
      refine ⟨n, fun i ↦ -u i, v, ?_⟩
      simp only [neg_mul, Finset.sum_neg_distrib, hn]
  · rintro ⟨n, u, v, hsum⟩
    rw [← hsum]
    refine sum_mem (S := TwoSidedIdeal.span {reynoldsIdempotent α hu}) fun i _ ↦ ?_
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))

/-- If `1` lies in the two-sided ideal generated by `reynoldsIdempotent α hu`, then there exists a
finite full-corner decomposition `∑ i : Fin n, u i * e * v i = 1`. -/
theorem exists_mul_reynoldsIdempotent_mul_of_mem_span {α : W →* (D ≃ₐ[R] D)}
    {hu : IsUnit (Fintype.card W : R)}
    (hspan : (1 : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) ∈
      TwoSidedIdeal.span {reynoldsIdempotent α hu}) :
    ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1 :=
  (mem_span_reynoldsIdempotent_iff α hu).mp hspan

/-- Whenever the skew group algebra `B` is simple and `D` is nontrivial, the Reynolds idempotent
is full: `∃ (n : ℕ) (u v : Fin n → B), ∑ i : Fin n, u i * e * v i = 1`. -/
theorem exists_mul_reynoldsIdempotent_mul_of_isSimpleRing [Nontrivial D]
    (α : W →* (D ≃ₐ[R] D)) (hu : IsUnit (Fintype.card W : R))
    [IsSimpleRing (TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))] :
    ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1 :=
  exists_mul_reynoldsIdempotent_mul_of_mem_span <|
    IsSimpleRing.one_mem_of_ne_zero_mem _ (reynoldsIdempotent_ne_zero α hu)
      (TwoSidedIdeal.subset_span rfl)

private noncomputable def fixedToCrossedTwistedHH0 (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (hu : IsUnit (Fintype.card W : R)) :
    Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm) →ₗ[R]
      Algebra.TwistedHH0 (crossedAlgHom α γ hcomm) :=
  let f : algAutFixedSubalgebra α →ₗ[R] TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) :=
    { toFun := fun a ↦ inc (ofAlgAutHom α) (a : D) * reynoldsIdempotent α hu
      map_add' := fun a₁ a₂ ↦ by simp only [Subalgebra.coe_add, map_add, add_mul]
      map_smul' := fun r a ↦ by
        simp only [SetLike.val_smul, map_smul, smul_mul_assoc, RingHom.id_apply] }
  Algebra.twistedHH0Lift (fixedSubalgebraAlgHom α γ hcomm)
    ((Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm)).comp f) fun a₁ a₂ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, f]
      have hmul :
          inc (ofAlgAutHom α) ((a₁ * a₂ : algAutFixedSubalgebra α) : D) * reynoldsIdempotent α hu =
            (inc (ofAlgAutHom α) (a₁ : D) * reynoldsIdempotent α hu) *
              (inc (ofAlgAutHom α) (a₂ : D) * reynoldsIdempotent α hu) := by
        calc
          inc (ofAlgAutHom α) ((a₁ * a₂ : algAutFixedSubalgebra α) : D) * reynoldsIdempotent α hu
              = inc (ofAlgAutHom α) (a₁ : D) * inc (ofAlgAutHom α) (a₂ : D) *
                  (reynoldsIdempotent α hu * reynoldsIdempotent α hu) := by
                rw [Subalgebra.coe_mul, map_mul, reynoldsIdempotent_mul_self]
          _ = inc (ofAlgAutHom α) (a₁ : D) *
                (reynoldsIdempotent α hu * inc (ofAlgAutHom α) (a₂ : D)) *
                reynoldsIdempotent α hu := by
              rw [← inc_fixed_comm_reynoldsIdempotent]; simp only [mul_assoc]
          _ = (inc (ofAlgAutHom α) (a₁ : D) * reynoldsIdempotent α hu) *
                (inc (ofAlgAutHom α) (a₂ : D) * reynoldsIdempotent α hu) := by
              simp only [mul_assoc]
      rw [hmul, Algebra.twistedHH0Mk_mul_eq]
      congr 1
      rw [map_mul, crossedAlgHom_inc, ← fixedSubalgebraAlgHom_apply_coe α γ hcomm,
        crossedAlgHom_reynoldsIdempotent, mul_assoc, inc_fixed_comm_reynoldsIdempotent]
      rw [← mul_assoc (reynoldsIdempotent α hu) (reynoldsIdempotent α hu),
        reynoldsIdempotent_mul_self, ← inc_fixed_comm_reynoldsIdempotent, ← mul_assoc,
        ← map_mul, ← Subalgebra.coe_mul]

private noncomputable def crossedToFixedTwistedHH0 (α : W →* (D ≃ₐ[R] D))
    (γ : D →ₐ[R] D) (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (hu : IsUnit (Fintype.card W : R)) (n : ℕ)
    (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))
    (hsum : ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1) :
    Algebra.TwistedHH0 (crossedAlgHom α γ hcomm) →ₗ[R]
      Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm) :=
  let g : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α) →ₗ[R]
      Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm) :=
    ∑ i : Fin n, (Algebra.twistedHH0Mk (fixedSubalgebraAlgHom α γ hcomm)).comp
      ((crossedReynolds α hu).comp
        ((LinearMap.mulRight R (crossedAlgHom α γ hcomm (u i))).comp (LinearMap.mulLeft R (v i))))
  have hg (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
      g b = ∑ i : Fin n, Algebra.twistedHH0Mk (fixedSubalgebraAlgHom α γ hcomm)
        (crossedReynolds α hu (v i * b * crossedAlgHom α γ hcomm (u i))) := by
    simp [g]
  Algebra.twistedHH0Lift (crossedAlgHom α γ hcomm) g fun x y ↦ by
    rw [hg, hg]
    have hsumγ :
        ∑ i : Fin n, crossedAlgHom α γ hcomm (u i) * reynoldsIdempotent α hu *
          crossedAlgHom α γ hcomm (v i) = 1 := by
      have h := congrArg (crossedAlgHom α γ hcomm) hsum
      simpa only [map_sum, map_mul, map_one, crossedAlgHom_reynoldsIdempotent] using h
    calc
      ∑ i : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
          (v i * (x * y) * crossedAlgHom α γ hcomm (u i)))
          = ∑ i : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
              (v i * (x * (∑ j : Fin n, u j * reynoldsIdempotent α hu * v j) * y) *
                crossedAlgHom α γ hcomm (u i))) := by
            rw [hsum, mul_one]
      _ = ∑ i : Fin n, ∑ j : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
            ((v i * x * u j) * reynoldsIdempotent α hu *
              (v j * y * crossedAlgHom α γ hcomm (u i)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_assoc]
      _ = ∑ i : Fin n, ∑ j : Fin n, Algebra.twistedHH0Mk _
            (crossedReynolds α hu (v j * y * crossedAlgHom α γ hcomm (u i)) *
              fixedSubalgebraAlgHom α γ hcomm (crossedReynolds α hu (v i * x * u j))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [crossedReynolds_mul_reynoldsIdempotent_mul, Algebra.twistedHH0Mk_mul_eq]
      _ = ∑ j : Fin n, ∑ i : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
            ((v j * y) *
              (crossedAlgHom α γ hcomm (u i) * reynoldsIdempotent α hu *
                crossedAlgHom α γ hcomm (v i)) *
              (crossedAlgHom α γ hcomm x * crossedAlgHom α γ hcomm (u j)))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← crossedReynolds_crossedAlgHom, ← crossedReynolds_mul_reynoldsIdempotent_mul]
          simp only [map_mul, mul_assoc]
      _ = ∑ j : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
            (v j * (y * crossedAlgHom α γ hcomm x) * crossedAlgHom α γ hcomm (u j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← map_sum, ← map_sum]
          congr 2
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsumγ, mul_one]
          simp only [mul_assoc]

private lemma crossedToFixed_fixedToCrossed (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (hu : IsUnit (Fintype.card W : R)) (n : ℕ)
    (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))
    (hsum : ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1)
    (x : Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm)) :
    crossedToFixedTwistedHH0 α γ hcomm hu n u v hsum
        (fixedToCrossedTwistedHH0 α γ hcomm hu x) =
      x := by
  obtain ⟨a, rfl⟩ := Algebra.twistedHH0Mk_surjective _ x
  simp only [fixedToCrossedTwistedHH0, crossedToFixedTwistedHH0, Algebra.twistedHH0Lift_mk,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  calc
    ∑ i : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
        (v i * (inc (ofAlgAutHom α) (a : D) * reynoldsIdempotent α hu) *
          crossedAlgHom α γ hcomm (u i)))
        = ∑ i : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
            (v i * inc (ofAlgAutHom α) (a : D)) *
              fixedSubalgebraAlgHom α γ hcomm (crossedReynolds α hu (u i))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc (v i), crossedReynolds_mul_reynoldsIdempotent_mul,
            crossedReynolds_crossedAlgHom]
    _ = ∑ i : Fin n, Algebra.twistedHH0Mk _ (crossedReynolds α hu
          (u i * reynoldsIdempotent α hu * (v i * inc (ofAlgAutHom α) (a : D)))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Algebra.twistedHH0Mk_mul_eq, crossedReynolds_mul_reynoldsIdempotent_mul]
    _ = Algebra.twistedHH0Mk _ (crossedReynolds α hu
          ((∑ i : Fin n, u i * reynoldsIdempotent α hu * v i) * inc (ofAlgAutHom α) (a : D))) := by
        rw [← map_sum, ← map_sum, Finset.sum_mul]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [mul_assoc]
    _ = Algebra.twistedHH0Mk _ a := by
        rw [hsum, one_mul, crossedReynolds_inc_fixed]

private lemma fixedToCrossed_sum_eq (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (hu : IsUnit (Fintype.card W : R)) (n : ℕ)
    (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))
    (hsum : ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1)
    (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
    ∑ i : Fin n, Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm)
        (inc (ofAlgAutHom α)
          (crossedReynolds α hu (v i * b * crossedAlgHom α γ hcomm (u i)) : D) *
            reynoldsIdempotent α hu) =
      Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm) b := by
  calc
    ∑ i : Fin n, Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm)
        (inc (ofAlgAutHom α)
          (crossedReynolds α hu (v i * b * crossedAlgHom α γ hcomm (u i)) : D) *
            reynoldsIdempotent α hu)
        = ∑ i : Fin n, Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm)
            ((reynoldsIdempotent α hu * v i * b) *
              crossedAlgHom α γ hcomm (u i * reynoldsIdempotent α hu)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← reynoldsIdempotent_mul_mul_reynoldsIdempotent,
            map_mul (crossedAlgHom α γ hcomm), crossedAlgHom_reynoldsIdempotent]
          simp only [mul_assoc]
    _ = ∑ i : Fin n, Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm)
          (u i * reynoldsIdempotent α hu * v i * b) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Algebra.twistedHH0Mk_mul_eq]
        simp only [mul_assoc]
        rw [← mul_assoc (reynoldsIdempotent α hu) (reynoldsIdempotent α hu),
          reynoldsIdempotent_mul_self]
    _ = Algebra.twistedHH0Mk (crossedAlgHom α γ hcomm) b := by
        rw [← map_sum, ← Finset.sum_mul, hsum, one_mul]

private lemma fixedToCrossed_crossedToFixed (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (hu : IsUnit (Fintype.card W : R)) (n : ℕ)
    (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))
    (hsum : ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1)
    (y : Algebra.TwistedHH0 (crossedAlgHom α γ hcomm)) :
    fixedToCrossedTwistedHH0 α γ hcomm hu
        (crossedToFixedTwistedHH0 α γ hcomm hu n u v hsum y) =
      y := by
  obtain ⟨b, rfl⟩ := Algebra.twistedHH0Mk_surjective _ y
  simp only [crossedToFixedTwistedHH0, fixedToCrossedTwistedHH0, Algebra.twistedHH0Lift_mk,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, map_sum, LinearMap.coe_mk, AddHom.coe_mk]
  exact fixedToCrossed_sum_eq α γ hcomm hu n u v hsum b

/-- **Full-idempotent Morita invariance for twisted zeroth Hochschild homology**: given a full
corner decomposition `∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1`, the map
`[a] ↦ [inc a * e]` is an `R`-linear equivalence
`TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm) ≃ₗ[R] TwistedHH0 (crossedAlgHom α γ hcomm)`. -/
noncomputable def twistedHH0FixedEquivCrossed (α : W →* (D ≃ₐ[R] D)) (γ : D →ₐ[R] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    (hu : IsUnit (Fintype.card W : R))
    (hfull : ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1) :
    Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm) ≃ₗ[R]
      Algebra.TwistedHH0 (crossedAlgHom α γ hcomm) :=
  let n := hfull.choose
  let u := hfull.choose_spec.choose
  let v := hfull.choose_spec.choose_spec.choose
  let hsum := hfull.choose_spec.choose_spec.choose_spec
  LinearEquiv.ofLinearMap
    (fixedToCrossedTwistedHH0 α γ hcomm hu)
    (crossedToFixedTwistedHH0 α γ hcomm hu n u v hsum)
    (LinearMap.ext fun y ↦ fixedToCrossed_crossedToFixed α γ hcomm hu n u v hsum y)
    (LinearMap.ext fun x ↦ crossedToFixed_fixedToCrossed α γ hcomm hu n u v hsum x)

/-- Forward action of `twistedHH0FixedEquivCrossed` on classes `[a]`. -/
@[simp, grind =]
theorem twistedHH0FixedEquivCrossed_mk {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ}
    {hu : IsUnit (Fintype.card W : R)}
    (hfull : ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1)
    (a : algAutFixedSubalgebra α) :
    twistedHH0FixedEquivCrossed α γ hcomm hu hfull (Algebra.twistedHH0Mk _ a) =
      Algebra.twistedHH0Mk _ (inc (ofAlgAutHom α) (a : D) * reynoldsIdempotent α hu) := by
  simp [twistedHH0FixedEquivCrossed, fixedToCrossedTwistedHH0]

/-- Explicit inverse formula for `twistedHH0FixedEquivCrossed` along any full-corner
decomposition `∑ i : Fin n, u i * e * v i = 1`. -/
theorem twistedHH0FixedEquivCrossed_symm_mk {α : W →* (D ≃ₐ[R] D)} {γ : D →ₐ[R] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ}
    {hu : IsUnit (Fintype.card W : R)}
    (hfull : ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)),
      ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1)
    (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))
    (hsum : ∑ i : Fin n, u i * reynoldsIdempotent α hu * v i = 1)
    (b : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)) :
    (twistedHH0FixedEquivCrossed α γ hcomm hu hfull).symm (Algebra.twistedHH0Mk _ b) =
      ∑ i : Fin n, Algebra.twistedHH0Mk _
        (crossedReynolds α hu (v i * b * crossedAlgHom α γ hcomm (u i))) := by
  refine (twistedHH0FixedEquivCrossed α γ hcomm hu hfull).symm_apply_eq.mpr ?_
  symm
  rw [map_sum]
  simp only [twistedHH0FixedEquivCrossed_mk]
  exact fixedToCrossed_sum_eq α γ hcomm hu n u v hsum b

end MoritaTwistedHH0

section MoritaSimple

variable {K D W : Type*} [Field K] [CharZero K] [Ring D] [Algebra K D] [Nontrivial D]
  [Group W] [Fintype W]

/-- Morita isomorphism for twisted zeroth Hochschild homology over a characteristic-`0` field `K`
whenever the skew group algebra `TauCeti.CrossedSystem.Algebra (ofAlgAutHom α)` is simple. -/
noncomputable def twistedHH0FixedEquivCrossedOfSimple (α : W →* (D ≃ₐ[K] D)) (γ : D →ₐ[K] D)
    (hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ)
    [IsSimpleRing (TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))] :
    Algebra.TwistedHH0 (fixedSubalgebraAlgHom α γ hcomm) ≃ₗ[K]
      Algebra.TwistedHH0 (crossedAlgHom α γ hcomm) :=
  have hu : IsUnit (Fintype.card W : K) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  twistedHH0FixedEquivCrossed α γ hcomm hu
    (exists_mul_reynoldsIdempotent_mul_of_isSimpleRing α hu)

/-- Forward evaluation of `twistedHH0FixedEquivCrossedOfSimple` on `[a]`. -/
@[simp, grind =]
theorem twistedHH0FixedEquivCrossedOfSimple_mk (α : W →* (D ≃ₐ[K] D)) {γ : D →ₐ[K] D}
    {hcomm : ∀ w : W, γ.comp (α w).toAlgHom = (α w).toAlgHom.comp γ}
    [IsSimpleRing (TauCeti.CrossedSystem.Algebra (ofAlgAutHom α))]
    (a : algAutFixedSubalgebra α) :
    twistedHH0FixedEquivCrossedOfSimple α γ hcomm (Algebra.twistedHH0Mk _ a) =
      Algebra.twistedHH0Mk _
        (inc (ofAlgAutHom α) (a : D) *
          reynoldsIdempotent α (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))) := by
  simp [twistedHH0FixedEquivCrossedOfSimple]

end MoritaSimple

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Action of `ℤˣ = {±1}` on `ℚ × ℚ` by `ℚ`-algebra automorphisms fixing `(a, b)` at `1` and
swapping `(a, b) ↦ (b, a)` at `-1`. -/
noncomputable def unitsIntRatProdAut : ℤˣ →* ((ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) where
  toFun u :=
    { toFun := fun p ↦ ((1 + ((u : ℤ) : ℚ)) / 2 * p.1 + (1 - ((u : ℤ) : ℚ)) / 2 * p.2,
                        (1 - ((u : ℤ) : ℚ)) / 2 * p.1 + (1 + ((u : ℤ) : ℚ)) / 2 * p.2)
      invFun := fun p ↦ ((1 + ((u : ℤ) : ℚ)) / 2 * p.1 + (1 - ((u : ℤ) : ℚ)) / 2 * p.2,
                         (1 - ((u : ℤ) : ℚ)) / 2 * p.1 + (1 + ((u : ℤ) : ℚ)) / 2 * p.2)
      left_inv := fun p ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> ext <;> simp
      right_inv := fun p ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> ext <;> simp
      map_mul' := fun p q ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      commutes' := fun r ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> ext <;> simp }
  map_one' := by ext p <;> simp
  map_mul' u₁ u₂ := by
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;> ext p <;> simp

/-- At `u = -1`, `unitsIntRatProdAut` swaps `(a, b)` to `(b, a)`. -/
@[simp, grind =]
theorem unitsIntRatProdAut_neg_one (p : ℚ × ℚ) :
    unitsIntRatProdAut (-1) p = (p.2, p.1) := by
  ext <;> simp [unitsIntRatProdAut]

private lemma univ_unitsInt_eq : (Finset.univ : Finset ℤˣ) = {1, -1} := by
  ext u
  simp [Int.units_eq_one_or u]

private lemma card_unitsInt_eq_two : Fintype.card ℤˣ = 2 := by
  rw [Fintype.card, univ_unitsInt_eq, Finset.card_pair (by decide)]

/-- Positive fullness witness: for `ℤˣ` acting by coordinate swap on `ℚ × ℚ`, the Reynolds
idempotent generates the unit two-sided ideal via an explicit `2`-term decomposition. -/
theorem exists_mul_reynoldsIdempotent_mul_unitsIntRatProdAut :
    let hu : IsUnit (Fintype.card ℤˣ : ℚ) :=
      IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ∃ (n : ℕ)
      (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom unitsIntRatProdAut)),
      ∑ i : Fin n, u i * reynoldsIdempotent unitsIntRatProdAut hu * v i = 1 := by
  intro hu
  let S := ofAlgAutHom unitsIntRatProdAut
  let p₁ : TauCeti.CrossedSystem.Algebra S := inc S ((1 : ℚ), (0 : ℚ))
  let p₂ : TauCeti.CrossedSystem.Algebra S := inc S ((0 : ℚ), (1 : ℚ))
  let s : TauCeti.CrossedSystem.Algebra S := basis S (-1 : ℤˣ)
  have hu_inv : (↑hu.unit⁻¹ : ℚ) = 1 / 2 := by
    apply mul_left_cancel₀ (hu.ne_zero)
    rw [IsUnit.mul_val_inv, card_unitsInt_eq_two]
    norm_num
  have he : reynoldsIdempotent unitsIntRatProdAut hu = (1 / 2 : ℚ) • (1 + s) := by
    rw [reynoldsIdempotent_def, hu_inv]
    congr 1
    rw [univ_unitsInt_eq, Finset.sum_pair (by decide), basis_one]
  have hp1_mul_p1 : p₁ * p₁ = p₁ := by
    dsimp only [p₁]; rw [← map_mul]; congr 1; ext <;> simp
  have hp1_mul_p2 : p₁ * p₂ = 0 := by
    dsimp only [p₁, p₂]; rw [← map_mul]; convert map_zero (inc S); ext <;> simp
  have hs_p1 : s * p₁ = p₂ * s := by
    dsimp only [s, p₁, p₂]
    rw [basis_mul_inc, ofAlgAutHom_action, unitsIntRatProdAut_neg_one]
  have hs_sq : s * s = 1 := by
    dsimp only [s]
    rw [basis_mul_basis, ofAlgAutHom_factor, Units.val_one, map_one, one_mul]
    have hm : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
    rw [hm, basis_one]
  have hp_sum : p₁ + p₂ = 1 := by
    dsimp only [p₁, p₂]; rw [← map_add]; convert map_one (inc S); ext <;> simp
  have hterm0 : ((2 : ℚ) • p₁) * reynoldsIdempotent unitsIntRatProdAut hu * p₁ = p₁ := by
    rw [he, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h2 : (2 : ℚ) * (1 / 2 : ℚ) = 1 := by norm_num
    rw [h2, one_smul, mul_add, mul_one, add_mul, hp1_mul_p1, mul_assoc, hs_p1,
      ← mul_assoc p₁ p₂ s, hp1_mul_p2, zero_mul, add_zero]
  have hterm1 :
      ((2 : ℚ) • (s * p₁)) * reynoldsIdempotent unitsIntRatProdAut hu * (p₁ * s) = p₂ := by
    calc
      ((2 : ℚ) • (s * p₁)) * reynoldsIdempotent unitsIntRatProdAut hu * (p₁ * s)
          = s * (((2 : ℚ) • p₁) * reynoldsIdempotent unitsIntRatProdAut hu * p₁) * s := by
            rw [← mul_smul_comm (2 : ℚ) s p₁]
            simp only [mul_assoc]
      _ = s * p₁ * s := by rw [hterm0]
      _ = p₂ := by rw [hs_p1, mul_assoc, hs_sq, mul_one]
  refine ⟨2, ![((2 : ℚ) • p₁), ((2 : ℚ) • (s * p₁))], ![p₁, p₁ * s], ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hterm0, hterm1, hp_sum]

/-- Positive Morita witness: untwisted zeroth Hochschild homology of `(ℚ × ℚ) ⋊ ℤˣ` has
`ℚ`-dimension `1`. -/
theorem finrank_twistedHH0_crossed_unitsIntRatProdAut :
    let hcomm : ∀ w : ℤˣ, (AlgHom.id ℚ (ℚ × ℚ)).comp (unitsIntRatProdAut w).toAlgHom =
        (unitsIntRatProdAut w).toAlgHom.comp (AlgHom.id ℚ (ℚ × ℚ)) := fun _ ↦ rfl
    Module.finrank ℚ
      (Algebra.TwistedHH0 (crossedAlgHom unitsIntRatProdAut (AlgHom.id ℚ (ℚ × ℚ)) hcomm)) = 1 := by
  intro hcomm
  let hu : IsUnit (Fintype.card ℤˣ : ℚ) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have heq := (twistedHH0FixedEquivCrossed unitsIntRatProdAut (AlgHom.id ℚ (ℚ × ℚ)) hcomm hu
    exists_mul_reynoldsIdempotent_mul_unitsIntRatProdAut).finrank_eq
  rw [← heq]
  let diagEquiv : algAutFixedSubalgebra unitsIntRatProdAut ≃ₐ[ℚ] ℚ :=
    AlgEquiv.ofAlgHom
      { toFun := fun x ↦ x.1.1
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
      (Algebra.ofId ℚ (algAutFixedSubalgebra unitsIntRatProdAut))
      (AlgHom.ext fun _ ↦ rfl)
      (AlgHom.ext fun x ↦ Subtype.ext <| by
        have hx := congrArg Prod.fst (x.2 (-1))
        rw [unitsIntRatProdAut_neg_one] at hx
        ext
        · rfl
        · exact hx.symm)
  have hfixed_id : fixedSubalgebraAlgHom unitsIntRatProdAut (AlgHom.id ℚ (ℚ × ℚ)) hcomm =
      AlgHom.id ℚ (algAutFixedSubalgebra unitsIntRatProdAut) :=
    AlgHom.ext fun _ ↦ rfl
  rw [hfixed_id,
    (Algebra.twistedHH0IdEquivOfComm ℚ (algAutFixedSubalgebra unitsIntRatProdAut)).finrank_eq,
    diagEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Negative sharpness witness: for the trivial action `1 : ℤˣ →* (ℚ ≃ₐ[ℚ] ℚ)`, even though
`|ℤˣ| = 2` is a unit in the field `ℚ`, the Reynolds idempotent is not full. -/
theorem not_exists_mul_reynoldsIdempotent_mul_trivial_rat :
    let α₀ : ℤˣ →* (ℚ ≃ₐ[ℚ] ℚ) := 1
    let hu : IsUnit (Fintype.card ℤˣ : ℚ) :=
      IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ¬ ∃ (n : ℕ) (u v : Fin n → TauCeti.CrossedSystem.Algebra (ofAlgAutHom α₀)),
      ∑ i : Fin n, u i * reynoldsIdempotent α₀ hu * v i = 1 := by
  rintro α₀ hu ⟨n, u, v, hsum⟩
  let signHom : TauCeti.CrossedSystem.Algebra (ofAlgAutHom α₀) →ₐ[ℚ] ℚ :=
    TauCeti.CrossedSystem.Algebra.lift (AlgHom.id ℚ ℚ) (fun w : ℤˣ ↦ ((w : ℤ) : ℚ))
      (fun w d ↦ by
        simp only [AlgHom.id_apply, ofAlgAutHom_action, α₀, MonoidHom.one_apply,
          AlgEquiv.one_apply, mul_comm])
      (fun w₁ w₂ ↦ by simp) (by simp)
  have hsign_e : signHom (reynoldsIdempotent α₀ hu) = 0 := by
    rw [reynoldsIdempotent_def, map_smul, map_sum]
    have hsum_sign : ∑ w : ℤˣ, signHom (basis (ofAlgAutHom α₀) w) = 0 := by
      rw [univ_unitsInt_eq, Finset.sum_pair (by decide)]
      simp only [signHom, TauCeti.CrossedSystem.Algebra.lift_basis]
      norm_num
    rw [hsum_sign, smul_zero]
  have h1 : signHom 1 = (0 : ℚ) := by
    rw [← hsum, map_sum]
    simp only [map_mul, hsign_e, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [map_one] at h1
  exact one_ne_zero h1

end Witnesses

end QuantumTorus
