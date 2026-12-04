module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Two-Torus Lifts, Periodic Observables, and Invariant Expectations

This module develops planar integer lattice shifts, the open quotient projection onto the
two-dimensional unit additive torus `UnitAddTorus (Fin 2)`, degree-one lifts of continuous torus
self-maps, $\mathbb{Z}^2$-periodic real observables together with their continuous torus descent
and lift, displacement and $n$-step average displacement functions (linked to `birkhoffSum` and
`birkhoffAverage`), invariant expectation functionals, empirical orbit expectations, empirical
Dirac probability measures, and the Riesz–Markov–Kakutani equivalence between $F$-invariant
expectations and $\bar{F}$-invariant Borel probability measures on `UnitAddTorus (Fin 2)`.

## Main declarations

- `Dynamics.intShift2D`, `Dynamics.homeomorphIntShift2D`, `Dynamics.torusProj2D`: planar integer
  lattice shifts as maps and homeomorphisms of $\mathbb{R} \times \mathbb{R}$, and the open
  quotient projection onto `UnitAddTorus (Fin 2)`.
- `Dynamics.IsTorusLift2D`, `Dynamics.IsTorusLift2D.descendMap`: continuous
  $\mathbb{Z}^2$-commuting degree-one two-torus lifts and their unique descended continuous
  self-maps of `UnitAddTorus (Fin 2)`.
- `Dynamics.IsZ2Periodic`, `Dynamics.descendTorus2D`, `Dynamics.liftTorusObs`:
  $\mathbb{Z}^2$-periodic planar observables and their continuous torus quotient descent and
  pullback.
- `Dynamics.torusLiftDisplacement`, `Dynamics.avgDisplacement2D`: the displacement function
  $\varphi_F(x) = F(x) - x$ and $n$-step average displacement $\Phi_F^{(n)}(x)$, together with
  their Birkhoff sum and Birkhoff average representations.
- `Dynamics.IsInvariantExpectation2D`, `Dynamics.periodicOrbitExpectation2D`,
  `Dynamics.torusMeasureExpectation2D`, `Dynamics.empiricalDiracProb`: $F$-invariant expectation
  functionals, $q$-step empirical orbit expectations, probability-measure expectations, and
  empirical Dirac probability measures on `UnitAddTorus (Fin 2)`.
- `Dynamics.IsTorusLift2D.isInvariantExpectation2D_torusMeasureExpectation2D_iff`,
  `Dynamics.exists_probabilityMeasure_of_isInvariantExpectation2D`,
  `Dynamics.IsTorusLift2D.exists_measurePreserving_of_isInvariantExpectation2D`:
  Riesz–Markov–Kakutani representation and measure-preservation equivalence on
  `UnitAddTorus (Fin 2)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Dynamics

section ProjectionAndShifts

/-- Planar translation by an integer lattice vector $k = (k_1, k_2) \in \mathbb{Z} \times
\mathbb{Z}$ on $\mathbb{R} \times \mathbb{R}$. -/
def intShift2D (k : ℤ × ℤ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ))

/-- Definitional formula for `Dynamics.intShift2D`. -/
theorem intShift2D_def (k : ℤ × ℤ) (x : ℝ × ℝ) :
    intShift2D k x = (x.1 + (k.1 : ℝ), x.2 + (k.2 : ℝ)) := rfl

/-- First coordinate of `Dynamics.intShift2D k x`. -/
@[simp, grind =] theorem intShift2D_fst (k : ℤ × ℤ) (x : ℝ × ℝ) :
    (intShift2D k x).1 = x.1 + (k.1 : ℝ) := rfl

/-- Second coordinate of `Dynamics.intShift2D k x`. -/
@[simp, grind =] theorem intShift2D_snd (k : ℤ × ℤ) (x : ℝ × ℝ) :
    (intShift2D k x).2 = x.2 + (k.2 : ℝ) := rfl

/-- The zero integer shift `Dynamics.intShift2D 0` acts as the identity. -/
@[simp, grind =] theorem intShift2D_zero (x : ℝ × ℝ) : intShift2D 0 x = x := by ext <;> simp

/-- Planar integer lattice shifts compose additively in the shift vector. -/
theorem intShift2D_add (k l : ℤ × ℤ) (x : ℝ × ℝ) :
    intShift2D (k + l) x = intShift2D k (intShift2D l x) := by
  ext <;> simp only [intShift2D_fst, intShift2D_snd, Prod.fst_add, Prod.snd_add, Int.cast_add] <;>
    ring

/-- Shifting by `-k` followed by `k` cancels back to `x`. -/
@[simp, grind =] theorem intShift2D_cancel_neg (k : ℤ × ℤ) (x : ℝ × ℝ) :
    intShift2D k (intShift2D (-k) x) = x := by
  rw [← intShift2D_add, add_neg_cancel, intShift2D_zero]

/-- Every planar integer lattice shift `Dynamics.intShift2D` is continuous. -/
@[fun_prop] theorem continuous_intShift2D (k : ℤ × ℤ) : Continuous (intShift2D k) :=
  (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)

/-- Homeomorphism of $\mathbb{R} \times \mathbb{R}$ given by the integer lattice shift
`Dynamics.intShift2D`. -/
def homeomorphIntShift2D (k : ℤ × ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := intShift2D k
  invFun := intShift2D (-k)
  left_inv x := by rw [← intShift2D_add, neg_add_cancel, intShift2D_zero]
  right_inv := intShift2D_cancel_neg k
  continuous_toFun := continuous_intShift2D k
  continuous_invFun := continuous_intShift2D (-k)

/-- Underlying function of `Dynamics.homeomorphIntShift2D k`. -/
theorem homeomorphIntShift2D_def (k : ℤ × ℤ) : ⇑(homeomorphIntShift2D k) = intShift2D k := rfl

/-- Forward evaluation of `Dynamics.homeomorphIntShift2D k` agrees with `Dynamics.intShift2D k`. -/
@[simp, grind =] theorem homeomorphIntShift2D_apply (k : ℤ × ℤ) (x : ℝ × ℝ) :
    homeomorphIntShift2D k x = intShift2D k x := rfl

/-- Inverse evaluation of `Dynamics.homeomorphIntShift2D k` shifts by `-k`. -/
@[simp, grind =] theorem homeomorphIntShift2D_symm_apply (k : ℤ × ℤ) (x : ℝ × ℝ) :
    (homeomorphIntShift2D k).symm x = intShift2D (-k) x := rfl

/-- The zero shift homeomorphism `Dynamics.homeomorphIntShift2D 0` is the identity homeomorphism. -/
@[simp] theorem homeomorphIntShift2D_zero : homeomorphIntShift2D 0 = Homeomorph.refl (ℝ × ℝ) := by
  ext x <;> simp

/-- Addition of integer lattice vectors corresponds to composition of shift homeomorphisms. -/
theorem homeomorphIntShift2D_add (k l : ℤ × ℤ) :
    homeomorphIntShift2D (k + l) = (homeomorphIntShift2D l).trans (homeomorphIntShift2D k) := by
  ext x <;> simp [intShift2D_add]

/-- Canonical quotient projection from the product plane $\mathbb{R} \times \mathbb{R}$ onto the
two-dimensional unit additive torus `UnitAddTorus (Fin 2)`. -/
def torusProj2D (p : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  fun i ↦ (((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p) i : UnitAddCircle)

/-- Definitional formula for `Dynamics.torusProj2D`. -/
theorem torusProj2D_def (p : ℝ × ℝ) :
    torusProj2D p = fun i ↦ (((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p) i : UnitAddCircle) :=
  rfl

/-- First coordinate (`0 : Fin 2`) of `Dynamics.torusProj2D p`. -/
@[simp, grind =] theorem torusProj2D_apply_zero (p : ℝ × ℝ) :
    torusProj2D p 0 = (p.1 : UnitAddCircle) := rfl

/-- Second coordinate (`1 : Fin 2`) of `Dynamics.torusProj2D p`. -/
@[simp, grind =] theorem torusProj2D_apply_one (p : ℝ × ℝ) :
    torusProj2D p 1 = (p.2 : UnitAddCircle) := rfl

/-- `Dynamics.torusProj2D` maps the origin `(0, 0)` to `0` on `UnitAddTorus (Fin 2)`. -/
@[simp, grind =] theorem torusProj2D_zero : torusProj2D 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- The planar torus projection `Dynamics.torusProj2D` is additive. -/
theorem torusProj2D_add (p q : ℝ × ℝ) :
    torusProj2D (p + q) = torusProj2D p + torusProj2D q := by
  ext i; fin_cases i <;> simp [QuotientAddGroup.mk_add]

/-- The planar torus projection `Dynamics.torusProj2D` is continuous. -/
@[fun_prop] theorem continuous_torusProj2D : Continuous torusProj2D :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous.comp
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.continuous

/-- Every point of `UnitAddTorus (Fin 2)` lifts to a point of $\mathbb{R} \times \mathbb{R}$ along
`Dynamics.torusProj2D`. -/
theorem surjective_torusProj2D : Function.Surjective torusProj2D :=
  TauCeti.UnitAddTorus.surjective_coe.comp (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.surjective

/-- The planar torus projection `Dynamics.torusProj2D` is an open quotient map onto
`UnitAddTorus (Fin 2)`. -/
theorem isOpenQuotientMap_torusProj2D : IsOpenQuotientMap torusProj2D :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.comp
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toHomeomorph.isOpenQuotientMap

/-- `Dynamics.torusProj2D` is invariant under every planar integer lattice shift. -/
@[simp, grind =] theorem torusProj2D_intShift2D (k : ℤ × ℤ) (x : ℝ × ℝ) :
    torusProj2D (intShift2D k x) = torusProj2D x := by
  have hx : (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (intShift2D k x) =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm x + fun i ↦ (![k.1, k.2] i : ℝ) := by
    ext i; fin_cases i <;> simp
  exact (TauCeti.UnitAddTorus.coe_eq_coe_iff.mpr ⟨![k.1, k.2], hx⟩).symm

/-- Two points of $\mathbb{R} \times \mathbb{R}$ have the same image in `UnitAddTorus (Fin 2)` if
and only if they differ by a planar integer lattice shift `Dynamics.intShift2D`. -/
theorem torusProj2D_eq_iff {p q : ℝ × ℝ} :
    torusProj2D p = torusProj2D q ↔ ∃ k : ℤ × ℤ, q = intShift2D k p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp h
    refine ⟨(m 0, m 1), Prod.ext ?_ ?_⟩
    · simpa using congr_fun hm 0
    · simpa using congr_fun hm 1
  · rintro ⟨k, rfl⟩
    exact (torusProj2D_intShift2D k p).symm

end ProjectionAndShifts

section TorusLifts

/-- A map $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ is a degree-one
two-dimensional torus lift if $F$ is continuous and commutes with all planar integer lattice shifts
`Dynamics.intShift2D`. -/
def IsTorusLift2D (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous F ∧ ∀ k : ℤ × ℤ, ∀ x : ℝ × ℝ, F (intShift2D k x) = intShift2D k (F x)

/-- Definitional equality for `Dynamics.IsTorusLift2D`. -/
theorem isTorusLift2D_def (F : ℝ × ℝ → ℝ × ℝ) :
    IsTorusLift2D F =
      (Continuous F ∧ ∀ k : ℤ × ℤ, ∀ x : ℝ × ℝ, F (intShift2D k x) = intShift2D k (F x)) := rfl

/-- Characterization of `Dynamics.IsTorusLift2D F` by continuity and commutation with all planar
integer lattice shifts. -/
@[simp, grind =] theorem isTorusLift2D_iff (F : ℝ × ℝ → ℝ × ℝ) :
    IsTorusLift2D F ↔
      Continuous F ∧ ∀ k : ℤ × ℤ, ∀ x : ℝ × ℝ, F (intShift2D k x) = intShift2D k (F x) :=
  Iff.rfl

/-- Every degree-one two-dimensional torus lift is continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem IsTorusLift2D.continuous {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) : Continuous F := hF.1

/-- Every degree-one two-dimensional torus lift commutes with `Dynamics.intShift2D`. -/
theorem IsTorusLift2D.map_intShift2D {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    (k : ℤ × ℤ) (x : ℝ × ℝ) : F (intShift2D k x) = intShift2D k (F x) := hF.2 k x

/-- The identity map on $\mathbb{R} \times \mathbb{R}$ is a degree-one two-dimensional torus
lift. -/
theorem isTorusLift2D_id : IsTorusLift2D id := ⟨continuous_id, fun _ _ ↦ rfl⟩

/-- For any vector $v \in \mathbb{R} \times \mathbb{R}$, the planar translation $x \mapsto x + v$
is a degree-one two-dimensional torus lift. -/
theorem isTorusLift2D_add_const (v : ℝ × ℝ) : IsTorusLift2D (fun x : ℝ × ℝ ↦ x + v) :=
  ⟨(continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const),
    fun _ _ ↦ by
      ext <;> simp only [intShift2D_fst, intShift2D_snd, Prod.fst_add, Prod.snd_add] <;> ring⟩

/-- Nonlinear shear map $(x_1, x_2) \mapsto (x_1 + \sin(2\pi x_2), x_2)$ as a degree-one
two-dimensional torus lift. -/
theorem isTorusLift2D_add_sin_snd :
    IsTorusLift2D (fun x : ℝ × ℝ ↦ (x.1 + Real.sin (2 * Real.pi * x.2), x.2)) := by
  refine ⟨(continuous_fst.add
    (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).prodMk continuous_snd,
    fun k x ↦ ?_⟩
  ext
  · dsimp only [intShift2D_fst, intShift2D_snd]
    have harg : 2 * Real.pi * (x.2 + (k.2 : ℝ)) =
        2 * Real.pi * x.2 + (k.2 : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_int_mul_two_pi]; ring
  · rfl

/-- The horizontal doubling map $(x_1, x_2) \mapsto (2 x_1, x_2)$ is not a degree-one
two-dimensional torus lift. -/
theorem not_isTorusLift2D_mul_two_fst : ¬ IsTorusLift2D (fun x : ℝ × ℝ ↦ (2 * x.1, x.2)) :=
  fun hF ↦ by have h := congr_arg Prod.fst (hF.map_intShift2D (1, 0) (0, 0)); simp at h

/-- The composition of two degree-one two-dimensional torus lifts is a torus lift. -/
theorem IsTorusLift2D.comp {F G : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (hG : IsTorusLift2D G) : IsTorusLift2D (F ∘ G) :=
  ⟨hF.continuous.comp hG.continuous,
    fun k x ↦ by simp only [Function.comp_apply, hG.map_intShift2D, hF.map_intShift2D]⟩

/-- Every iterate $F^{[n]}$ of a degree-one two-dimensional torus lift $F$ is a torus lift. -/
theorem IsTorusLift2D.iterate {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) (n : ℕ) :
    IsTorusLift2D (F^[n]) := by
  induction n with
  | zero => exact isTorusLift2D_id
  | succ n ih => exact Function.iterate_succ F n ▸ ih.comp hF

/-- Postcomposing a degree-one two-dimensional torus lift $F$ with `Dynamics.intShift2D` yields a
torus lift. -/
theorem IsTorusLift2D.intShift2D_comp {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) (k : ℤ × ℤ) :
    IsTorusLift2D (intShift2D k ∘ F) :=
  ⟨(continuous_intShift2D k).comp hF.continuous, fun l x ↦ by
    simp only [Function.comp_apply, hF.map_intShift2D, ← intShift2D_add, add_comm]⟩

/-- Iterates at multiples $k q$ of a $(\bmod\,\mathbb{Z}^2)$-period $q$ shift by $k \cdot p$. -/
theorem IsTorusLift2D.iterate_mul_eq_intShift2D {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    {q : ℕ} {p : ℤ × ℤ} {x₀ : ℝ × ℝ} (hper : F^[q] x₀ = intShift2D p x₀) (k : ℕ) :
    F^[k * q] x₀ = intShift2D ((k : ℤ) • p) x₀ := by
  induction k with
  | zero =>
    rw [zero_mul, Function.iterate_zero_apply, Nat.cast_zero, zero_smul]
    exact (intShift2D_zero x₀).symm
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, (hF.iterate q).map_intShift2D,
      hper, ← intShift2D_add]
    congr 1; ext <;> simp [add_mul, add_comm]

/-- Iterates of an integer-shifted torus lift `intShift2D k ∘ F` shift by $n \cdot k$. -/
theorem IsTorusLift2D.iterate_intShift2D_comp {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    (k : ℤ × ℤ) (n : ℕ) (x : ℝ × ℝ) :
    (intShift2D k ∘ F)^[n] x = intShift2D ((n : ℤ) • k) (F^[n] x) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Nat.cast_zero, zero_smul]
    exact (intShift2D_zero x).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Function.comp_apply,
      hF.map_intShift2D, ← intShift2D_add]
    congr 1; ext <;> simp [add_mul, add_comm]

/-- For a degree-one two-dimensional torus lift $F$, `torusProj2D ∘ F` factors through
`Dynamics.torusProj2D`. -/
theorem IsTorusLift2D.factorsThrough_torusProj2D {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    Function.FactorsThrough (torusProj2D ∘ F) torusProj2D := by
  intro p q hpq
  obtain ⟨k, rfl⟩ := torusProj2D_eq_iff.mp hpq
  simp only [Function.comp_apply, hF.map_intShift2D, torusProj2D_intShift2D]

/-- Continuous self-map $\bar{F} : \mathbb{T}^2 \to \mathbb{T}^2$ on `UnitAddTorus (Fin 2)`
descended from a degree-one two-dimensional torus lift $F$. -/
noncomputable def IsTorusLift2D.descendMap {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    C(UnitAddTorus (Fin 2), UnitAddTorus (Fin 2)) :=
  isOpenQuotientMap_torusProj2D.isQuotientMap.lift
    (f := ⟨torusProj2D, continuous_torusProj2D⟩)
    ⟨torusProj2D ∘ F, continuous_torusProj2D.comp hF.continuous⟩
    hF.factorsThrough_torusProj2D

/-- Definitional formula for `Dynamics.IsTorusLift2D.descendMap`. -/
theorem IsTorusLift2D.descendMap_def {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) :
    hF.descendMap =
      isOpenQuotientMap_torusProj2D.isQuotientMap.lift
        (f := ⟨torusProj2D, continuous_torusProj2D⟩)
        ⟨torusProj2D ∘ F, continuous_torusProj2D.comp hF.continuous⟩
        hF.factorsThrough_torusProj2D := rfl

/-- Semiconjugacy identity $\bar{F}(\pi(p)) = \pi(F(p))$ for `Dynamics.IsTorusLift2D.descendMap`. -/
@[simp, grind =] theorem IsTorusLift2D.descendMap_torusProj2D {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (p : ℝ × ℝ) :
    hF.descendMap (torusProj2D p) = torusProj2D (F p) :=
  DFunLike.congr_fun
    (isOpenQuotientMap_torusProj2D.isQuotientMap.lift_comp
      (f := ⟨torusProj2D, continuous_torusProj2D⟩)
      ⟨torusProj2D ∘ F, continuous_torusProj2D.comp hF.continuous⟩
      hF.factorsThrough_torusProj2D) p

/-- Uniqueness of the descended continuous torus map: any continuous self-map of
`UnitAddTorus (Fin 2)` semiconjugate to $F$ via `Dynamics.torusProj2D` equals
`Dynamics.IsTorusLift2D.descendMap`. -/
theorem IsTorusLift2D.eq_descendMap_of_comp_torusProj2D {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) {g : C(UnitAddTorus (Fin 2), UnitAddTorus (Fin 2))}
    (hg : ∀ p : ℝ × ℝ, g (torusProj2D p) = torusProj2D (F p)) :
    g = hF.descendMap := by
  ext z i
  obtain ⟨p, rfl⟩ := surjective_torusProj2D z
  rw [hg p, hF.descendMap_torusProj2D]

end TorusLifts

section PeriodicObservables

/-- A real-valued observable $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is
$\mathbb{Z}^2$-periodic if it is invariant under all planar integer lattice shifts
`Dynamics.intShift2D`. -/
def IsZ2Periodic (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ k : ℤ × ℤ, ∀ x : ℝ × ℝ, g (intShift2D k x) = g x

/-- Definitional equality for `Dynamics.IsZ2Periodic`. -/
theorem isZ2Periodic_def (g : ℝ × ℝ → ℝ) :
    IsZ2Periodic g = ∀ k : ℤ × ℤ, ∀ x : ℝ × ℝ, g (intShift2D k x) = g x := rfl

/-- Characterization of `Dynamics.IsZ2Periodic g` by invariance under all planar integer shifts. -/
@[simp, grind =] theorem isZ2Periodic_iff (g : ℝ × ℝ → ℝ) :
    IsZ2Periodic g ↔ ∀ k : ℤ × ℤ, ∀ x : ℝ × ℝ, g (intShift2D k x) = g x := Iff.rfl

/-- Every constant real function on $\mathbb{R} \times \mathbb{R}$ is $\mathbb{Z}^2$-periodic. -/
theorem isZ2Periodic_const (c : ℝ) : IsZ2Periodic (fun _ : ℝ × ℝ ↦ c) := fun _ _ ↦ rfl

/-- The trigonometric observable $(x_1, x_2) \mapsto \cos(2\pi x_1)$ is $\mathbb{Z}^2$-periodic. -/
theorem isZ2Periodic_cos_two_pi_fst :
    IsZ2Periodic (fun x : ℝ × ℝ ↦ Real.cos (2 * Real.pi * x.1)) := fun k x ↦ by
  dsimp only [intShift2D_fst]
  have harg : 2 * Real.pi * (x.1 + (k.1 : ℝ)) =
      2 * Real.pi * x.1 + (k.1 : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Existence of a non-constant continuous $\mathbb{Z}^2$-periodic observable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem exists_isZ2Periodic_ne_const :
    ∃ g : ℝ × ℝ → ℝ, IsZ2Periodic g ∧ Continuous g ∧ g (0, 0) ≠ g (1 / 2, 0) := by
  refine ⟨fun x ↦ Real.cos (2 * Real.pi * x.1), isZ2Periodic_cos_two_pi_fst,
    Real.continuous_cos.comp (continuous_const.mul continuous_fst), ?_⟩
  dsimp only
  have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [mul_zero, Real.cos_zero, hpi, Real.cos_pi]; norm_num

/-- The first coordinate projection $\mathrm{Prod.fst}$ is not $\mathbb{Z}^2$-periodic. -/
theorem not_isZ2Periodic_fst : ¬ IsZ2Periodic Prod.fst :=
  fun hg ↦ by have h := hg (1, 0) (0, 0); simp at h

/-- Pointwise sums of $\mathbb{Z}^2$-periodic observables are $\mathbb{Z}^2$-periodic. -/
theorem IsZ2Periodic.add {f g : ℝ × ℝ → ℝ} (hf : IsZ2Periodic f) (hg : IsZ2Periodic g) :
    IsZ2Periodic (f + g) := fun k x ↦ by simp only [Pi.add_apply, hf k x, hg k x]

/-- Scalar multiples of $\mathbb{Z}^2$-periodic observables are $\mathbb{Z}^2$-periodic. -/
theorem IsZ2Periodic.smul {f : ℝ × ℝ → ℝ} (hf : IsZ2Periodic f) (c : ℝ) :
    IsZ2Periodic (c • f) := fun k x ↦ by simp only [Pi.smul_apply, hf k x]

/-- Finite sums of $\mathbb{Z}^2$-periodic observables are $\mathbb{Z}^2$-periodic. -/
theorem IsZ2Periodic.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, IsZ2Periodic (f i)) :
    IsZ2Periodic (fun x ↦ ∑ i ∈ s, f i x) :=
  fun k x ↦ Finset.sum_congr rfl fun i hi ↦ hf i hi k x

/-- Precomposing a $\mathbb{Z}^2$-periodic observable with a degree-one two-dimensional torus lift
preserves $\mathbb{Z}^2$-periodicity. -/
theorem IsZ2Periodic.comp_isTorusLift2D {g : ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hg : IsZ2Periodic g) (hF : IsTorusLift2D F) : IsZ2Periodic (g ∘ F) :=
  fun k x ↦ by simp only [Function.comp_apply, hF.map_intShift2D k x, hg k (F x)]

/-- Every $\mathbb{Z}^2$-periodic observable factors through `Dynamics.torusProj2D`. -/
theorem IsZ2Periodic.factorsThrough_torusProj2D {g : ℝ × ℝ → ℝ} (hgp : IsZ2Periodic g) :
    Function.FactorsThrough g torusProj2D := by
  intro p q hpq; obtain ⟨k, rfl⟩ := torusProj2D_eq_iff.mp hpq; exact (hgp k p).symm

/-- Continuous descent $\bar{g} \in C(\mathbb{T}^2, \mathbb{R})$ on `UnitAddTorus (Fin 2)` of a
continuous $\mathbb{Z}^2$-periodic observable $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def descendTorus2D (g : ℝ × ℝ → ℝ) (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    C(UnitAddTorus (Fin 2), ℝ) :=
  isOpenQuotientMap_torusProj2D.isQuotientMap.lift
    (f := ⟨torusProj2D, continuous_torusProj2D⟩) ⟨g, hgc⟩ hgp.factorsThrough_torusProj2D

/-- Definitional formula for `Dynamics.descendTorus2D`. -/
theorem descendTorus2D_def (g : ℝ × ℝ → ℝ) (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    descendTorus2D g hgp hgc =
      isOpenQuotientMap_torusProj2D.isQuotientMap.lift
        (f := ⟨torusProj2D, continuous_torusProj2D⟩) ⟨g, hgc⟩ hgp.factorsThrough_torusProj2D := rfl

/-- Evaluation of `Dynamics.descendTorus2D g` on a projected point `torusProj2D p` recovers `g p`.
-/
@[simp, grind =] theorem descendTorus2D_torusProj2D (g : ℝ × ℝ → ℝ) (hgp : IsZ2Periodic g)
    (hgc : Continuous g) (p : ℝ × ℝ) : descendTorus2D g hgp hgc (torusProj2D p) = g p :=
  DFunLike.congr_fun
    (isOpenQuotientMap_torusProj2D.isQuotientMap.lift_comp
      (f := ⟨torusProj2D, continuous_torusProj2D⟩) ⟨g, hgc⟩ hgp.factorsThrough_torusProj2D) p

/-- Every continuous $\mathbb{Z}^2$-periodic observable on $\mathbb{R} \times \mathbb{R}$ is
uniformly bounded in absolute value. -/
theorem IsZ2Periodic.exists_abs_le {g : ℝ × ℝ → ℝ} (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ × ℝ, |g x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (descendTorus2D g hgp hgc).continuous.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  have hx := hC (torusProj2D x) (mem_univ _)
  rw [descendTorus2D_torusProj2D, Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left C 0)

/-- Planar pullback $p \mapsto \psi(\pi(p))$ of a continuous torus observable
$\psi \in C(\mathbb{T}^2, \mathbb{R})$ along `Dynamics.torusProj2D`. -/
def liftTorusObs (ψ : C(UnitAddTorus (Fin 2), ℝ)) (p : ℝ × ℝ) : ℝ := ψ (torusProj2D p)

/-- Evaluation of `Dynamics.liftTorusObs ψ` at `p : ℝ × ℝ`. -/
@[simp, grind =] theorem liftTorusObs_apply (ψ : C(UnitAddTorus (Fin 2), ℝ)) (p : ℝ × ℝ) :
    liftTorusObs ψ p = ψ (torusProj2D p) := rfl

/-- The planar lift `Dynamics.liftTorusObs` of any $\psi \in C(\mathbb{T}^2, \mathbb{R})$ is
$\mathbb{Z}^2$-periodic. -/
theorem isZ2Periodic_liftTorusObs (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    IsZ2Periodic (liftTorusObs ψ) := fun k x ↦ by simp [torusProj2D_intShift2D k x]

/-- The planar lift `Dynamics.liftTorusObs` of any $\psi \in C(\mathbb{T}^2, \mathbb{R})$ is
continuous. -/
@[fun_prop] theorem continuous_liftTorusObs (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    Continuous (liftTorusObs ψ) := ψ.continuous.comp continuous_torusProj2D

/-- Descending `Dynamics.liftTorusObs` back to `UnitAddTorus (Fin 2)` recovers $\psi$. -/
@[simp, grind =] theorem descendTorus2D_liftTorusObs (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    descendTorus2D (liftTorusObs ψ) (isZ2Periodic_liftTorusObs ψ) (continuous_liftTorusObs ψ) =
      ψ := by
  ext z; obtain ⟨p, rfl⟩ := surjective_torusProj2D z; simp

/-- Lifting `Dynamics.descendTorus2D` back to $\mathbb{R} \times \mathbb{R}$ recovers the original
continuous $\mathbb{Z}^2$-periodic observable $g$. -/
theorem liftTorusObs_descendTorus2D (g : ℝ × ℝ → ℝ) (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    liftTorusObs (descendTorus2D g hgp hgc) = g := by ext p; simp

end PeriodicObservables

section Displacements

/-- The displacement function $\varphi_F(x) = F(x) - x$ of a planar map
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$. -/
def torusLiftDisplacement (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ := F x - x

/-- Evaluation of `Dynamics.torusLiftDisplacement F` at `x : ℝ × ℝ`. -/
@[simp, grind =] theorem torusLiftDisplacement_apply (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    torusLiftDisplacement F x = F x - x := rfl

/-- The displacement of the identity map vanishes identically. -/
theorem torusLiftDisplacement_id (x : ℝ × ℝ) : torusLiftDisplacement id x = 0 := sub_self x

/-- The displacement of the planar translation $y \mapsto y + v$ equals $v$ everywhere. -/
theorem torusLiftDisplacement_add_const (v x : ℝ × ℝ) :
    torusLiftDisplacement (fun y : ℝ × ℝ ↦ y + v) x = v := add_sub_cancel_left x v

/-- For any degree-one two-dimensional torus lift $F$, `Dynamics.torusLiftDisplacement` is
invariant under `Dynamics.intShift2D`. -/
theorem torusLiftDisplacement_intShift2D {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    (k : ℤ × ℤ) (x : ℝ × ℝ) :
    torusLiftDisplacement F (intShift2D k x) = torusLiftDisplacement F x := by
  ext <;> simp [hF.map_intShift2D]

/-- The first coordinate of `Dynamics.torusLiftDisplacement` of a torus lift is
$\mathbb{Z}^2$-periodic. -/
theorem IsTorusLift2D.isZ2Periodic_torusLiftDisplacement_fst {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : IsZ2Periodic (fun x ↦ (torusLiftDisplacement F x).1) :=
  fun k x ↦ congr_arg Prod.fst (torusLiftDisplacement_intShift2D hF k x)

/-- The second coordinate of `Dynamics.torusLiftDisplacement` of a torus lift is
$\mathbb{Z}^2$-periodic. -/
theorem IsTorusLift2D.isZ2Periodic_torusLiftDisplacement_snd {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : IsZ2Periodic (fun x ↦ (torusLiftDisplacement F x).2) :=
  fun k x ↦ congr_arg Prod.snd (torusLiftDisplacement_intShift2D hF k x)

/-- Continuity of the first coordinate of `Dynamics.torusLiftDisplacement` for a torus lift. -/
theorem IsTorusLift2D.continuous_torusLiftDisplacement_fst {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : Continuous (fun x ↦ (torusLiftDisplacement F x).1) :=
  continuous_fst.comp (hF.continuous.sub continuous_id)

/-- Continuity of the second coordinate of `Dynamics.torusLiftDisplacement` for a torus lift. -/
theorem IsTorusLift2D.continuous_torusLiftDisplacement_snd {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : Continuous (fun x ↦ (torusLiftDisplacement F x).2) :=
  continuous_snd.comp (hF.continuous.sub continuous_id)

/-- Uniform product-norm bound on `Dynamics.torusLiftDisplacement` for any degree-one
two-dimensional torus lift. -/
theorem IsTorusLift2D.exists_norm_torusLiftDisplacement_le {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ × ℝ, ‖torusLiftDisplacement F x‖ ≤ M := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hF.isZ2Periodic_torusLiftDisplacement_fst.exists_abs_le
    hF.continuous_torusLiftDisplacement_fst
  obtain ⟨M₂, _, hM₂⟩ := hF.isZ2Periodic_torusLiftDisplacement_snd.exists_abs_le
    hF.continuous_torusLiftDisplacement_snd
  refine ⟨max M₁ M₂, hM₁0.trans (le_max_left M₁ M₂), fun x ↦ ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le_max (hM₁ x) (hM₂ x)

/-- Telescoping identity expressing $F^{[n]}(x) - x$ as the Birkhoff sum of
`Dynamics.torusLiftDisplacement`. -/
theorem iterate_sub_eq_birkhoffSum_torusLiftDisplacement (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ)
    (x : ℝ × ℝ) : F^[n] x - x = birkhoffSum F (torusLiftDisplacement F) n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ← ih, Function.iterate_succ_apply', torusLiftDisplacement_apply]
    abel

/-- Coordinatewise telescoping identity expressing $F^{[n]}(x) - x$ as sums of displacements along
the orbit. -/
theorem iterate_sub_eq_sum_torusLiftDisplacement (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    F^[n] x - x = (∑ i ∈ Finset.range n, (torusLiftDisplacement F (F^[i] x)).1,
      ∑ i ∈ Finset.range n, (torusLiftDisplacement F (F^[i] x)).2) := by
  rw [iterate_sub_eq_birkhoffSum_torusLiftDisplacement, birkhoffSum]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- Telescoping sum identity for differences $g(F(F^{[i]}(x))) - g(F^{[i]}(x))$ along an orbit. -/
theorem sum_comp_iterate_sub (F : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (m : ℕ) (x : ℝ × ℝ) :
    (∑ i ∈ Finset.range m, (g (F (F^[i] x)) - g (F^[i] x))) = g (F^[m] x) - g x := by
  simpa [Function.iterate_succ_apply'] using Finset.sum_range_sub (fun i ↦ g (F^[i] x)) m

/-- The $n$-step average displacement $\Phi_F^{(n)}(x) = n^{-1}(F^{[n]}(x) - x)$ on
$\mathbb{R} \times \mathbb{R}$, with convention $0^{-1} = 0$ at $n = 0$. -/
noncomputable def avgDisplacement2D (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((n : ℝ)⁻¹ * (F^[n] x - x).1, (n : ℝ)⁻¹ * (F^[n] x - x).2)

/-- Definitional formula for `Dynamics.avgDisplacement2D`. -/
theorem avgDisplacement2D_def (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    avgDisplacement2D F n x = ((n : ℝ)⁻¹ * (F^[n] x - x).1, (n : ℝ)⁻¹ * (F^[n] x - x).2) := rfl

/-- First coordinate of `Dynamics.avgDisplacement2D F n x`. -/
@[simp, grind =] theorem avgDisplacement2D_fst (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    (avgDisplacement2D F n x).1 = (n : ℝ)⁻¹ * (F^[n] x - x).1 := rfl

/-- Second coordinate of `Dynamics.avgDisplacement2D F n x`. -/
@[simp, grind =] theorem avgDisplacement2D_snd (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    (avgDisplacement2D F n x).2 = (n : ℝ)⁻¹ * (F^[n] x - x).2 := rfl

/-- At `n = 0`, `Dynamics.avgDisplacement2D F 0 x` vanishes by the convention `0⁻¹ = 0`. -/
@[simp, grind =] theorem avgDisplacement2D_zero (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    avgDisplacement2D F 0 x = 0 := by ext <;> simp

/-- Representation of `Dynamics.avgDisplacement2D` as scalar multiplication of $F^{[n]}(x) - x$ by
$n^{-1}$. -/
theorem avgDisplacement2D_eq_smul_sub (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    avgDisplacement2D F n x = (n : ℝ)⁻¹ • (F^[n] x - x) := rfl

/-- Identification of `Dynamics.avgDisplacement2D` with the Birkhoff average `birkhoffAverage` of
`Dynamics.torusLiftDisplacement`. -/
theorem avgDisplacement2D_eq_birkhoffAverage (F : ℝ × ℝ → ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) :
    avgDisplacement2D F n x = birkhoffAverage ℝ F (torusLiftDisplacement F) n x := by
  rw [avgDisplacement2D_eq_smul_sub, iterate_sub_eq_birkhoffSum_torusLiftDisplacement,
    birkhoffAverage]

/-- For any degree-one two-dimensional torus lift $F$, `Dynamics.avgDisplacement2D` is invariant
under `Dynamics.intShift2D`. -/
theorem avgDisplacement2D_intShift2D {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    (n : ℕ) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    avgDisplacement2D F n (intShift2D k x) = avgDisplacement2D F n x := by
  have hiter := (hF.iterate n).map_intShift2D k x
  ext <;> simp [hiter]

/-- The first coordinate of `Dynamics.avgDisplacement2D` of a torus lift is
$\mathbb{Z}^2$-periodic. -/
theorem IsTorusLift2D.isZ2Periodic_avgDisplacement2D_fst {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (n : ℕ) : IsZ2Periodic (fun x ↦ (avgDisplacement2D F n x).1) :=
  fun k x ↦ congr_arg Prod.fst (avgDisplacement2D_intShift2D hF n k x)

/-- The second coordinate of `Dynamics.avgDisplacement2D` of a torus lift is
$\mathbb{Z}^2$-periodic. -/
theorem IsTorusLift2D.isZ2Periodic_avgDisplacement2D_snd {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (n : ℕ) : IsZ2Periodic (fun x ↦ (avgDisplacement2D F n x).2) :=
  fun k x ↦ congr_arg Prod.snd (avgDisplacement2D_intShift2D hF n k x)

/-- Continuity of the first coordinate of `Dynamics.avgDisplacement2D` for a torus lift. -/
theorem IsTorusLift2D.continuous_avgDisplacement2D_fst {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (n : ℕ) : Continuous (fun x ↦ (avgDisplacement2D F n x).1) :=
  continuous_const.mul (continuous_fst.comp ((hF.iterate n).continuous.sub continuous_id))

/-- Continuity of the second coordinate of `Dynamics.avgDisplacement2D` for a torus lift. -/
theorem IsTorusLift2D.continuous_avgDisplacement2D_snd {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (n : ℕ) : Continuous (fun x ↦ (avgDisplacement2D F n x).2) :=
  continuous_const.mul (continuous_snd.comp ((hF.iterate n).continuous.sub continuous_id))

/-- Uniform product-norm bound on `Dynamics.avgDisplacement2D` from any uniform bound $M \ge 0$ on
`Dynamics.torusLiftDisplacement`. -/
theorem IsTorusLift2D.norm_avgDisplacement2D_le {F : ℝ × ℝ → ℝ × ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ × ℝ, ‖torusLiftDisplacement F x‖ ≤ M)
    (n : ℕ) (x : ℝ × ℝ) : ‖avgDisplacement2D F n x‖ ≤ M := by
  by_cases hn : n = 0
  · subst hn; simp [hM0]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [avgDisplacement2D_eq_birkhoffAverage, birkhoffAverage, birkhoffSum, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, torusLiftDisplacement F (F^[i] x)‖
      _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖torusLiftDisplacement F (F^[i] x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hM (F^[i] x))
          (inv_nonneg.mpr hn_pos.le)
      _ = M := by simp [hn_pos.ne']

/-- Shifting a torus lift $F$ by $k \in \mathbb{Z} \times \mathbb{Z}$ shifts its $n$-step average
displacement ($n \neq 0$) by `Dynamics.intShift2D`. -/
theorem IsTorusLift2D.avgDisplacement2D_intShift2D_comp {F : ℝ × ℝ → ℝ × ℝ}
    (hF : IsTorusLift2D F) (k : ℤ × ℤ) {n : ℕ} (hn : n ≠ 0) (x : ℝ × ℝ) :
    avgDisplacement2D (intShift2D k ∘ F) n x = intShift2D k (avgDisplacement2D F n x) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [avgDisplacement2D_def, hF.iterate_intShift2D_comp]
  refine Prod.ext ?_ ?_ <;> dsimp only [intShift2D_fst, intShift2D_snd, avgDisplacement2D_fst,
    avgDisplacement2D_snd, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;>
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  · calc (n : ℝ)⁻¹ * ((F^[n] x).1 + (n : ℝ) * (k.1 : ℝ) - x.1)
      _ = (n : ℝ)⁻¹ * ((F^[n] x).1 - x.1) + (n : ℝ)⁻¹ * ((n : ℝ) * (k.1 : ℝ)) := by ring
      _ = (n : ℝ)⁻¹ * ((F^[n] x).1 - x.1) + (k.1 : ℝ) := by rw [inv_mul_cancel_left₀ hnR]
  · calc (n : ℝ)⁻¹ * ((F^[n] x).2 + (n : ℝ) * (k.2 : ℝ) - x.2)
      _ = (n : ℝ)⁻¹ * ((F^[n] x).2 - x.2) + (n : ℝ)⁻¹ * ((n : ℝ) * (k.2 : ℝ)) := by ring
      _ = (n : ℝ)⁻¹ * ((F^[n] x).2 - x.2) + (k.2 : ℝ) := by rw [inv_mul_cancel_left₀ hnR]

/-- For $n \neq 0$, the $n$-step average displacement of the planar translation $y \mapsto y + v$
equals $v$ everywhere. -/
theorem avgDisplacement2D_add_const (v : ℝ × ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ × ℝ) :
    avgDisplacement2D (fun y ↦ y + v) n x = v := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext <;> simp [add_right_iterate_apply, inv_mul_cancel_left₀ hnR]

end Displacements

section InvariantExpectations

/-- An $F$-invariant expectation functional $E : (\mathbb{R} \times \mathbb{R} \to \mathbb{R}) \to
\mathbb{R}$: normalized ($E(1) = 1$) and positive, $\mathbb{R}$-linear, and $F$-invariant
($E(g \circ F) = E(g)$) on continuous $\mathbb{Z}^2$-periodic observables. -/
def IsInvariantExpectation2D (F : ℝ × ℝ → ℝ × ℝ) (E : (ℝ × ℝ → ℝ) → ℝ) : Prop :=
  E (fun _ ↦ 1) = 1 ∧
    (∀ f : ℝ × ℝ → ℝ, IsZ2Periodic f → Continuous f → (∀ x, 0 ≤ f x) → 0 ≤ E f) ∧
    (∀ (a b : ℝ) (f g : ℝ × ℝ → ℝ), IsZ2Periodic f → Continuous f →
      IsZ2Periodic g → Continuous g → E (a • f + b • g) = a * E f + b * E g) ∧
    (∀ g : ℝ × ℝ → ℝ, IsZ2Periodic g → Continuous g → E (g ∘ F) = E g)

/-- Definitional equality for `Dynamics.IsInvariantExpectation2D`. -/
theorem isInvariantExpectation2D_def (F : ℝ × ℝ → ℝ × ℝ) (E : (ℝ × ℝ → ℝ) → ℝ) :
    IsInvariantExpectation2D F E = (E (fun _ ↦ 1) = 1 ∧
      (∀ f : ℝ × ℝ → ℝ, IsZ2Periodic f → Continuous f → (∀ x, 0 ≤ f x) → 0 ≤ E f) ∧
      (∀ (a b : ℝ) (f g : ℝ × ℝ → ℝ), IsZ2Periodic f → Continuous f →
        IsZ2Periodic g → Continuous g → E (a • f + b • g) = a * E f + b * E g) ∧
      (∀ g : ℝ × ℝ → ℝ, IsZ2Periodic g → Continuous g → E (g ∘ F) = E g)) := rfl

/-- Characterization of `Dynamics.IsInvariantExpectation2D F E` by normalization, positivity,
$\mathbb{R}$-linearity, and $F$-invariance on continuous $\mathbb{Z}^2$-periodic observables. -/
@[simp, grind =] theorem isInvariantExpectation2D_iff (F : ℝ × ℝ → ℝ × ℝ)
    (E : (ℝ × ℝ → ℝ) → ℝ) :
    IsInvariantExpectation2D F E ↔ E (fun _ ↦ 1) = 1 ∧
      (∀ f : ℝ × ℝ → ℝ, IsZ2Periodic f → Continuous f → (∀ x, 0 ≤ f x) → 0 ≤ E f) ∧
      (∀ (a b : ℝ) (f g : ℝ × ℝ → ℝ), IsZ2Periodic f → Continuous f →
        IsZ2Periodic g → Continuous g → E (a • f + b • g) = a * E f + b * E g) ∧
      (∀ g : ℝ × ℝ → ℝ, IsZ2Periodic g → Continuous g → E (g ∘ F) = E g) := Iff.rfl

/-- Normalization $E(1) = 1$ of an $F$-invariant expectation. -/
theorem IsInvariantExpectation2D.map_one {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hE : IsInvariantExpectation2D F E) : E (fun _ ↦ 1) = 1 := hE.1

/-- Positivity of an $F$-invariant expectation on nonnegative continuous $\mathbb{Z}^2$-periodic
observables. -/
theorem IsInvariantExpectation2D.nonneg {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hE : IsInvariantExpectation2D F E) {f : ℝ × ℝ → ℝ} (hfp : IsZ2Periodic f)
    (hfc : Continuous f) (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := hE.2.1 f hfp hfc hf

/-- $\mathbb{R}$-linearity of an $F$-invariant expectation on continuous $\mathbb{Z}^2$-periodic
observables. -/
theorem IsInvariantExpectation2D.linear {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hE : IsInvariantExpectation2D F E) (a b : ℝ) {f g : ℝ × ℝ → ℝ}
    (hfp : IsZ2Periodic f) (hfc : Continuous f) (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    E (a • f + b • g) = a * E f + b * E g := hE.2.2.1 a b f g hfp hfc hgp hgc

/-- $F$-invariance $E(g \circ F) = E(g)$ of an $F$-invariant expectation on continuous
$\mathbb{Z}^2$-periodic observables. -/
theorem IsInvariantExpectation2D.map_comp {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hE : IsInvariantExpectation2D F E) {g : ℝ × ℝ → ℝ}
    (hgp : IsZ2Periodic g) (hgc : Continuous g) : E (g ∘ F) = E g := hE.2.2.2 g hgp hgc

/-- The identically zero functional is never an $F$-invariant expectation. -/
theorem not_isInvariantExpectation2D_zero (F : ℝ × ℝ → ℝ × ℝ) :
    ¬ IsInvariantExpectation2D F (fun _ ↦ 0) := fun hE ↦ zero_ne_one hE.map_one

/-- The normalized positive $\mathbb{R}$-linear point-evaluation functional $g \mapsto g(0, 0)$ is
not invariant under the horizontal half-integer translation $(x_1, x_2) \mapsto (x_1 + 1/2, x_2)$.
-/
theorem not_isInvariantExpectation2D_eval_zero_add_half :
    ¬ IsInvariantExpectation2D (fun x : ℝ × ℝ ↦ (x.1 + 1 / 2, x.2)) (fun g ↦ g (0, 0)) := by
  intro hE
  let g : ℝ × ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x.1)
  have hgc : Continuous g := Real.continuous_cos.comp (continuous_const.mul continuous_fst)
  have hinv := hE.map_comp isZ2Periodic_cos_two_pi_fst hgc
  dsimp only [g, Function.comp_apply] at hinv
  have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [zero_add, mul_zero, Real.cos_zero, hpi, Real.cos_pi] at hinv; linarith

/-- For a degree-one two-dimensional torus lift $F$, every $F$-invariant expectation is invariant
under every iterate $F^{[j]}$. -/
theorem IsInvariantExpectation2D.map_comp_iterate {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hF : IsTorusLift2D F) (hE : IsInvariantExpectation2D F E) (j : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : IsZ2Periodic g) (hgc : Continuous g) : E (g ∘ F^[j]) = E g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc]
    exact (hE.map_comp (hg.comp_isTorusLift2D (hF.iterate j))
      (hgc.comp (hF.iterate j).continuous)).trans ih

/-- First coordinate of $F^{[j]}$-iterated displacement under an $F$-invariant expectation. -/
theorem IsInvariantExpectation2D.map_torusLiftDisplacement_iterate_fst {F : ℝ × ℝ → ℝ × ℝ}
    {E : (ℝ × ℝ → ℝ) → ℝ} (hF : IsTorusLift2D F) (hE : IsInvariantExpectation2D F E) (j : ℕ) :
    E (fun x ↦ (torusLiftDisplacement F (F^[j] x)).1) =
      E (fun x ↦ (torusLiftDisplacement F x).1) :=
  hE.map_comp_iterate hF j hF.isZ2Periodic_torusLiftDisplacement_fst
    hF.continuous_torusLiftDisplacement_fst

/-- Second coordinate of $F^{[j]}$-iterated displacement under an $F$-invariant expectation. -/
theorem IsInvariantExpectation2D.map_torusLiftDisplacement_iterate_snd {F : ℝ × ℝ → ℝ × ℝ}
    {E : (ℝ × ℝ → ℝ) → ℝ} (hF : IsTorusLift2D F) (hE : IsInvariantExpectation2D F E) (j : ℕ) :
    E (fun x ↦ (torusLiftDisplacement F (F^[j] x)).2) =
      E (fun x ↦ (torusLiftDisplacement F x).2) :=
  hE.map_comp_iterate hF j hF.isZ2Periodic_torusLiftDisplacement_snd
    hF.continuous_torusLiftDisplacement_snd

/-- Linearity of an $F$-invariant expectation over finite range sums of continuous
$\mathbb{Z}^2$-periodic observables. -/
theorem IsInvariantExpectation2D.map_sum {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hE : IsInvariantExpectation2D F E) :
    ∀ (m : ℕ) (f : ℕ → ℝ × ℝ → ℝ), (∀ i < m, IsZ2Periodic (f i)) →
      (∀ i < m, Continuous (f i)) →
      E (fun x ↦ ∑ i ∈ Finset.range m, f i x) = ∑ i ∈ Finset.range m, E (f i) := by
  intro m; induction m with
  | zero =>
    intro _ _ _
    have h0 : (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = (0 : ℝ) • (fun _ ↦ 1) + (0 : ℝ) • (fun _ ↦ 1) := by
      ext; simp
    simpa [h0] using hE.linear 0 0 (isZ2Periodic_const 1) continuous_const
      (isZ2Periodic_const 1) continuous_const
  | succ m ih =>
    intro f hfp hfc
    have hsum_per : IsZ2Periodic (fun x ↦ ∑ i ∈ Finset.range m, f i x) :=
      IsZ2Periodic.sum fun i hi ↦ hfp i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hsum_cont : Continuous (fun x ↦ ∑ i ∈ Finset.range m, f i x) :=
      continuous_finsetSum _ fun i hi ↦ hfc i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hlin := hE.linear 1 1 hsum_per hsum_cont
      (hfp m (Nat.lt_succ_self m)) (hfc m (Nat.lt_succ_self m))
    simp only [one_smul, one_mul] at hlin
    have hfun : (fun x ↦ ∑ i ∈ Finset.range (m + 1), f i x) =
        (fun x ↦ ∑ i ∈ Finset.range m, f i x) + f m := by ext x; simp [Finset.sum_range_succ]
    rw [hfun, hlin, ih f (fun i hi ↦ hfp i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hfc i (Nat.lt_succ_of_lt hi)), Finset.sum_range_succ]

/-- For a torus lift $F$ and $n \neq 0$, expectations of the coordinates of
`Dynamics.avgDisplacement2D` agree with expectations of `Dynamics.torusLiftDisplacement`. -/
theorem IsInvariantExpectation2D.map_avgDisplacement2D {F : ℝ × ℝ → ℝ × ℝ} {E : (ℝ × ℝ → ℝ) → ℝ}
    (hF : IsTorusLift2D F) (hE : IsInvariantExpectation2D F E) {n : ℕ} (hn : n ≠ 0) :
    (E (fun x ↦ (avgDisplacement2D F n x).1), E (fun x ↦ (avgDisplacement2D F n x).2)) =
      (E (fun x ↦ (torusLiftDisplacement F x).1), E (fun x ↦ (torusLiftDisplacement F x).2)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsmul (c : ℝ) {f : ℝ × ℝ → ℝ} (hfp : IsZ2Periodic f) (hfc : Continuous f) :
      E (fun x ↦ c * f x) = c * E f := by
    have h := hE.linear c 0 hfp hfc (isZ2Periodic_const 1) continuous_const
    have hfun : (fun x ↦ c * f x) = c • f + (0 : ℝ) • (fun _ ↦ 1) := by ext; simp
    rw [hfun, h]; ring
  have h1_per : ∀ i < n, IsZ2Periodic (fun x ↦ (torusLiftDisplacement F (F^[i] x)).1) :=
    fun i _ ↦ hF.isZ2Periodic_torusLiftDisplacement_fst.comp_isTorusLift2D (hF.iterate i)
  have h1_cont : ∀ i < n, Continuous (fun x ↦ (torusLiftDisplacement F (F^[i] x)).1) :=
    fun i _ ↦ hF.continuous_torusLiftDisplacement_fst.comp (hF.iterate i).continuous
  have h2_per : ∀ i < n, IsZ2Periodic (fun x ↦ (torusLiftDisplacement F (F^[i] x)).2) :=
    fun i _ ↦ hF.isZ2Periodic_torusLiftDisplacement_snd.comp_isTorusLift2D (hF.iterate i)
  have h2_cont : ∀ i < n, Continuous (fun x ↦ (torusLiftDisplacement F (F^[i] x)).2) :=
    fun i _ ↦ hF.continuous_torusLiftDisplacement_snd.comp (hF.iterate i).continuous
  have h1 : (fun x ↦ (avgDisplacement2D F n x).1) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (torusLiftDisplacement F (F^[i] x)).1 := by
    ext x; rw [avgDisplacement2D_fst,
      congr_arg Prod.fst (iterate_sub_eq_sum_torusLiftDisplacement F n x)]
  have h2 : (fun x ↦ (avgDisplacement2D F n x).2) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (torusLiftDisplacement F (F^[i] x)).2 := by
    ext x; rw [avgDisplacement2D_snd,
      congr_arg Prod.snd (iterate_sub_eq_sum_torusLiftDisplacement F n x)]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [h1, hsmul (n : ℝ)⁻¹
      (IsZ2Periodic.sum fun i hi ↦ h1_per i (Finset.mem_range.mp hi))
      (continuous_finsetSum _ fun i hi ↦ h1_cont i (Finset.mem_range.mp hi)),
      hE.map_sum n _ h1_per h1_cont,
      Finset.sum_congr rfl fun i _ ↦ hE.map_torusLiftDisplacement_iterate_fst hF i,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hnR]
  · rw [h2, hsmul (n : ℝ)⁻¹
      (IsZ2Periodic.sum fun i hi ↦ h2_per i (Finset.mem_range.mp hi))
      (continuous_finsetSum _ fun i hi ↦ h2_cont i (Finset.mem_range.mp hi)),
      hE.map_sum n _ h2_per h2_cont,
      Finset.sum_congr rfl fun i _ ↦ hE.map_torusLiftDisplacement_iterate_snd hF i,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hnR]

/-- The $q$-step empirical orbit expectation
$E_{F, q, x_0}(g) = q^{-1} \sum_{j=0}^{q-1} g(F^{[j]}(x_0))$, with convention $0^{-1} = 0$ at
$q = 0$. -/
noncomputable def periodicOrbitExpectation2D (F : ℝ × ℝ → ℝ × ℝ) (q : ℕ) (x₀ : ℝ × ℝ)
    (g : ℝ × ℝ → ℝ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, g (F^[j] x₀)

/-- Evaluation of `Dynamics.periodicOrbitExpectation2D F q x₀` on an observable `g`. -/
@[simp, grind =] theorem periodicOrbitExpectation2D_apply (F : ℝ × ℝ → ℝ × ℝ) (q : ℕ)
    (x₀ : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    periodicOrbitExpectation2D F q x₀ g = (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, g (F^[j] x₀) := rfl

/-- Identification of `Dynamics.periodicOrbitExpectation2D` with `birkhoffAverage`. -/
theorem periodicOrbitExpectation2D_eq_birkhoffAverage (F : ℝ × ℝ → ℝ × ℝ) (q : ℕ) (x₀ : ℝ × ℝ)
    (g : ℝ × ℝ → ℝ) : periodicOrbitExpectation2D F q x₀ g = birkhoffAverage ℝ F g q x₀ := rfl

/-- If $F^{[q]}(x_0) = \mathrm{intShift2D}(p, x_0)$ with $q \neq 0$, then
`Dynamics.periodicOrbitExpectation2D` is an $F$-invariant expectation. -/
theorem isInvariantExpectation2D_periodicOrbitExpectation2D {F : ℝ × ℝ → ℝ × ℝ}
    {q : ℕ} (hq : q ≠ 0) {p : ℤ × ℤ} {x₀ : ℝ × ℝ} (hper : F^[q] x₀ = intShift2D p x₀) :
    IsInvariantExpectation2D F (periodicOrbitExpectation2D F q x₀) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  refine ⟨?_, fun f _ _ hf ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q))
    (Finset.sum_nonneg fun j _ ↦ hf (F^[j] x₀)), fun a b f g _ _ _ _ ↦ ?_, fun g hgp _ ↦ ?_⟩
  · dsimp only [periodicOrbitExpectation2D]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hqR]
  · dsimp only [periodicOrbitExpectation2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  · dsimp only [periodicOrbitExpectation2D, Function.comp_apply]
    congr 1
    have hdiff := sum_comp_iterate_sub F g q x₀
    rw [Finset.sum_sub_distrib, hper, hgp p x₀, sub_self] at hdiff; linarith

/-- Point evaluation at a $(\bmod\,\mathbb{Z}^2)$-fixed point $x_0$ ($F(x_0) = T_p(x_0)$) is an
$F$-invariant expectation. -/
theorem isInvariantExpectation2D_eval_of_fixedModZ2 {F : ℝ × ℝ → ℝ × ℝ}
    {p : ℤ × ℤ} {x₀ : ℝ × ℝ} (hfix : F x₀ = intShift2D p x₀) :
    IsInvariantExpectation2D F (fun g ↦ g x₀) := by
  simpa [periodicOrbitExpectation2D] using
    isInvariantExpectation2D_periodicOrbitExpectation2D one_ne_zero (q := 1) hfix

/-- Positive non-vacuity witness: point evaluation at $(0, 0)$ is an invariant expectation for the
nonlinear shear torus lift $(x_1, x_2) \mapsto (x_1 + \sin(2\pi x_2), x_2)$. -/
theorem isInvariantExpectation2D_eval_zero_add_sin_snd :
    IsInvariantExpectation2D (fun x : ℝ × ℝ ↦ (x.1 + Real.sin (2 * Real.pi * x.2), x.2))
      (fun g ↦ g (0, 0)) :=
  isInvariantExpectation2D_eval_of_fixedModZ2 (p := 0) (by simp)

/-- Quantitative $2 M / n$ telescoping bound on the $F$-invariance defect of
`Dynamics.periodicOrbitExpectation2D` for observables bounded by $M$. -/
theorem abs_periodicOrbitExpectation2D_comp_sub_le (F : ℝ × ℝ → ℝ × ℝ) {g : ℝ × ℝ → ℝ}
    {M : ℝ} (hM : ∀ x : ℝ × ℝ, |g x| ≤ M) {n : ℕ} (hn : 0 < n) (x₀ : ℝ × ℝ) :
    |periodicOrbitExpectation2D F n x₀ (g ∘ F) - periodicOrbitExpectation2D F n x₀ g| ≤
      2 * M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : periodicOrbitExpectation2D F n x₀ (g ∘ F) - periodicOrbitExpectation2D F n x₀ g =
      (n : ℝ)⁻¹ * (g (F^[n] x₀) - g x₀) := by
    dsimp only [periodicOrbitExpectation2D, Function.comp_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib, sum_comp_iterate_sub]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), div_eq_mul_inv, mul_comm (2 * M)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  have h1 := hM (F^[n] x₀); have h2 := hM x₀
  exact (abs_sub _ _).trans (by linarith)

/-- Any pointwise limit of empirical orbit expectations with orbit lengths $m_k \to \infty$ along a
degree-one two-dimensional torus lift $F$ is an $F$-invariant expectation. -/
theorem IsTorusLift2D.isInvariantExpectation2D_of_tendsto_periodicOrbitExpectation2D
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (x : ℕ → ℝ × ℝ) {E : (ℝ × ℝ → ℝ) → ℝ}
    (hlim : ∀ g : ℝ × ℝ → ℝ, IsZ2Periodic g → Continuous g →
      Tendsto (fun k ↦ periodicOrbitExpectation2D F (m k) (x k) g) atTop (𝓝 (E g))) :
    IsInvariantExpectation2D F E := by
  have hm_ev : ∀ᶠ k in atTop, 0 < m k := hm.eventually_gt_atTop 0
  refine ⟨?_, fun f hfp hfc hf0 ↦ ?_, fun a b f g hfp hfc hgp hgc ↦ ?_, fun g hgp hgc ↦ ?_⟩
  · refine tendsto_nhds_unique (hlim _ (isZ2Periodic_const 1) continuous_const) ?_
    refine tendsto_const_nhds.congr' (hm_ev.mono fun k hk ↦ ?_)
    have hkR : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    dsimp only [periodicOrbitExpectation2D]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hkR]
  · refine ge_of_tendsto (hlim f hfp hfc) (Eventually.of_forall fun k ↦ ?_)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ hf0 _)
  · have hab_p : IsZ2Periodic (a • f + b • g) := (hfp.smul a).add (hgp.smul b)
    have hab_c : Continuous (a • f + b • g) :=
      (continuous_const.smul hfc).add (continuous_const.smul hgc)
    refine tendsto_nhds_unique (hlim _ hab_p hab_c) ?_
    have hlin : (fun k ↦ periodicOrbitExpectation2D F (m k) (x k) (a • f + b • g)) =
        fun k ↦ a * periodicOrbitExpectation2D F (m k) (x k) f +
          b * periodicOrbitExpectation2D F (m k) (x k) g := by
      ext k; dsimp only [periodicOrbitExpectation2D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hlin]; exact ((hlim f hfp hfc).const_mul a).add ((hlim g hgp hgc).const_mul b)
  · obtain ⟨M, _, hM⟩ := hgp.exists_abs_le hgc
    have hdiff_zero : Tendsto (fun k ↦
        periodicOrbitExpectation2D F (m k) (x k) (g ∘ F) -
          periodicOrbitExpectation2D F (m k) (x k) g) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (hm_ev.mono fun k hk ↦ ?_)
        ((tendsto_const_nhds (x := 2 * M)).div_atTop (tendsto_natCast_atTop_atTop.comp hm))
      rw [Real.norm_eq_abs]; exact abs_periodicOrbitExpectation2D_comp_sub_le F hM hk (x k)
    have hlim_sub := (hlim (g ∘ F) (hgp.comp_isTorusLift2D hF) (hgc.comp hF.continuous)).sub
      (hlim g hgp hgc)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim_sub hdiff_zero)

/-- Expectation functional on planar observables $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
induced by integrating their torus descent against a Borel probability measure
$\mu \in \mathcal{P}(\mathbb{T}^2)$, extended by $0$ outside continuous $\mathbb{Z}^2$-periodic
observables. -/
noncomputable def torusMeasureExpectation2D (μ : ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (g : ℝ × ℝ → ℝ) : ℝ :=
  @dite ℝ (IsZ2Periodic g ∧ Continuous g) (Classical.propDecidable _)
    (fun h ↦ ∫ z, descendTorus2D g h.1 h.2 z ∂(μ : Measure (UnitAddTorus (Fin 2))))
    (fun _ ↦ 0)

/-- Definitional formula for `Dynamics.torusMeasureExpectation2D`. -/
theorem torusMeasureExpectation2D_def (μ : ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (g : ℝ × ℝ → ℝ) :
    torusMeasureExpectation2D μ g =
      @dite ℝ (IsZ2Periodic g ∧ Continuous g) (Classical.propDecidable _)
        (fun h ↦ ∫ z, descendTorus2D g h.1 h.2 z ∂(μ : Measure (UnitAddTorus (Fin 2))))
        (fun _ ↦ 0) := rfl

/-- On continuous $\mathbb{Z}^2$-periodic observables, `Dynamics.torusMeasureExpectation2D` equals
the Bochner integral of `Dynamics.descendTorus2D` against $\mu$. -/
theorem torusMeasureExpectation2D_of_isZ2Periodic (μ : ProbabilityMeasure (UnitAddTorus (Fin 2)))
    {g : ℝ × ℝ → ℝ} (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    torusMeasureExpectation2D μ g =
      ∫ z, descendTorus2D g hgp hgc z ∂(μ : Measure (UnitAddTorus (Fin 2))) := by
  simp only [torusMeasureExpectation2D, hgp, hgc, and_self, ↓reduceDIte]

/-- Evaluation of `Dynamics.torusMeasureExpectation2D μ` on a constant observable `fun _ ↦ c`. -/
@[simp] theorem torusMeasureExpectation2D_const
    (μ : ProbabilityMeasure (UnitAddTorus (Fin 2))) (c : ℝ) :
    torusMeasureExpectation2D μ (fun _ ↦ c) = c := by
  rw [torusMeasureExpectation2D_of_isZ2Periodic μ (isZ2Periodic_const c) continuous_const]
  have hc : ∀ z, descendTorus2D (fun _ ↦ c) (isZ2Periodic_const c) continuous_const z = c :=
    fun z ↦ by obtain ⟨p, rfl⟩ := surjective_torusProj2D z; rw [descendTorus2D_torusProj2D]
  simp [hc]

/-- For a degree-one two-dimensional torus lift $F$ and $\mu \in \mathcal{P}(\mathbb{T}^2)$,
`Dynamics.torusMeasureExpectation2D` is an $F$-invariant expectation if and only if $\mu$ is
preserved by `Dynamics.IsTorusLift2D.descendMap`. -/
theorem IsTorusLift2D.isInvariantExpectation2D_torusMeasureExpectation2D_iff
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    (μ : ProbabilityMeasure (UnitAddTorus (Fin 2))) :
    IsInvariantExpectation2D F (torusMeasureExpectation2D μ) ↔
      MeasurePreserving hF.descendMap (μ : Measure (UnitAddTorus (Fin 2)))
        (μ : Measure (UnitAddTorus (Fin 2))) := by
  have hcomp_eq : ∀ (g : ℝ × ℝ → ℝ) (hgp : IsZ2Periodic g) (hgc : Continuous g),
      descendTorus2D (g ∘ F) (hgp.comp_isTorusLift2D hF) (hgc.comp hF.continuous) =
        (descendTorus2D g hgp hgc).comp hF.descendMap := fun g hgp hgc ↦ by
    ext z; obtain ⟨p, rfl⟩ := surjective_torusProj2D z; simp
  refine ⟨fun hE ↦ ⟨hF.descendMap.continuous.measurable,
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_⟩, fun hmp ↦ ?_⟩
  · rw [integral_map hF.descendMap.continuous.aemeasurable (map_continuous f).aestronglyMeasurable]
    let ψ : C(UnitAddTorus (Fin 2), ℝ) := f.toContinuousMap
    have hinv := hE.map_comp (isZ2Periodic_liftTorusObs ψ) (continuous_liftTorusObs ψ)
    rwa [torusMeasureExpectation2D_of_isZ2Periodic μ
      ((isZ2Periodic_liftTorusObs ψ).comp_isTorusLift2D hF)
      ((continuous_liftTorusObs ψ).comp hF.continuous),
      torusMeasureExpectation2D_of_isZ2Periodic μ (isZ2Periodic_liftTorusObs ψ)
      (continuous_liftTorusObs ψ),
      hcomp_eq (liftTorusObs ψ) (isZ2Periodic_liftTorusObs ψ) (continuous_liftTorusObs ψ),
      descendTorus2D_liftTorusObs] at hinv
  · refine ⟨torusMeasureExpectation2D_const μ 1, fun f hfp hfc hf0 ↦ ?_,
      fun a b f g hfp hfc hgp hgc ↦ ?_, fun g hgp hgc ↦ ?_⟩
    · rw [torusMeasureExpectation2D_of_isZ2Periodic μ hfp hfc]
      refine integral_nonneg fun z ↦ ?_
      obtain ⟨p, rfl⟩ := surjective_torusProj2D z; rw [descendTorus2D_torusProj2D]; exact hf0 p
    · have hab_p : IsZ2Periodic (a • f + b • g) := (hfp.smul a).add (hgp.smul b)
      have hab_c : Continuous (a • f + b • g) :=
        (continuous_const.smul hfc).add (continuous_const.smul hgc)
      rw [torusMeasureExpectation2D_of_isZ2Periodic μ hab_p hab_c,
        torusMeasureExpectation2D_of_isZ2Periodic μ hfp hfc,
        torusMeasureExpectation2D_of_isZ2Periodic μ hgp hgc]
      have hlin : ∀ z, descendTorus2D (a • f + b • g) hab_p hab_c z =
          a * descendTorus2D f hfp hfc z + b * descendTorus2D g hgp hgc z := fun z ↦ by
        obtain ⟨p, rfl⟩ := surjective_torusProj2D z; simp
      simp_rw [hlin]
      rw [integral_add (((descendTorus2D f hfp hfc).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul a)
          (((descendTorus2D g hgp hgc).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul b), integral_const_mul,
        integral_const_mul]
    · rw [torusMeasureExpectation2D_of_isZ2Periodic μ (hgp.comp_isTorusLift2D hF)
        (hgc.comp hF.continuous), torusMeasureExpectation2D_of_isZ2Periodic μ hgp hgc,
        hcomp_eq g hgp hgc]
      dsimp only [ContinuousMap.comp_apply]
      rw [← integral_map hF.descendMap.continuous.aemeasurable
        (descendTorus2D g hgp hgc).continuous.aestronglyMeasurable, hmp.map_eq]

/-- Riesz–Markov–Kakutani representation for $F$-invariant expectations: every $F$-invariant
expectation $E$ is represented on continuous $\mathbb{Z}^2$-periodic observables by a Borel
probability measure $\mu \in \mathcal{P}(\mathbb{T}^2)$ on `UnitAddTorus (Fin 2)`. -/
theorem exists_probabilityMeasure_of_isInvariantExpectation2D {F : ℝ × ℝ → ℝ × ℝ}
    {E : (ℝ × ℝ → ℝ) → ℝ} (hE : IsInvariantExpectation2D F E) :
    ∃ μ : ProbabilityMeasure (UnitAddTorus (Fin 2)),
      ∀ (g : ℝ × ℝ → ℝ), IsZ2Periodic g → Continuous g →
        torusMeasureExpectation2D μ g = E g := by
  let Λ : C_c(UnitAddTorus (Fin 2), ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ E (liftTorusObs f.toContinuousMap)
      map_add' := fun f g ↦ by
        have hfg : liftTorusObs (f + g).toContinuousMap =
            (1 : ℝ) • liftTorusObs f.toContinuousMap +
              (1 : ℝ) • liftTorusObs g.toContinuousMap := by ext p; simp
        rw [hfg, hE.linear 1 1 (isZ2Periodic_liftTorusObs _) (continuous_liftTorusObs _)
          (isZ2Periodic_liftTorusObs _) (continuous_liftTorusObs _), one_mul, one_mul]
      map_smul' := fun c f ↦ by
        have hcf : liftTorusObs (c • f).toContinuousMap =
            c • liftTorusObs f.toContinuousMap + (0 : ℝ) • fun _ ↦ (1 : ℝ) := by ext p; simp
        rw [hcf, hE.linear c 0 (isZ2Periodic_liftTorusObs _) (continuous_liftTorusObs _)
          (isZ2Periodic_const 1) continuous_const]; simp
      monotone' := fun f g hfg ↦ by
        dsimp only
        have hd_p : IsZ2Periodic (liftTorusObs (g.toContinuousMap - f.toContinuousMap)) :=
          isZ2Periodic_liftTorusObs _
        have hd_c : Continuous (liftTorusObs (g.toContinuousMap - f.toContinuousMap)) :=
          continuous_liftTorusObs _
        have hdecomp : liftTorusObs g.toContinuousMap =
            (1 : ℝ) • liftTorusObs (g.toContinuousMap - f.toContinuousMap) +
              (1 : ℝ) • liftTorusObs f.toContinuousMap := by ext p; simp
        have hnonneg : 0 ≤ E (liftTorusObs (g.toContinuousMap - f.toContinuousMap)) :=
          hE.nonneg hd_p hd_c fun p ↦ sub_nonneg.mpr (hfg _)
        have hlin := hE.linear 1 1 hd_p hd_c (isZ2Periodic_liftTorusObs f.toContinuousMap)
          (continuous_liftTorusObs f.toContinuousMap)
        rw [← hdecomp, one_mul, one_mul] at hlin; linarith }
  have huniv : RealRMK.rieszMeasure Λ univ = 1 := by
    let o : C_c(UnitAddTorus (Fin 2), ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
    have hint := RealRMK.integral_rieszMeasure Λ o
    have hΛo : Λ o = 1 := hE.map_one
    have ho : ∀ x : UnitAddTorus (Fin 2), o x = 1 := fun _ ↦ rfl
    simp only [hΛo, ho, integral_const, measureReal_def, smul_eq_mul, mul_one] at hint
    exact (ENNReal.toReal_eq_one_iff _).mp hint
  let μ : ProbabilityMeasure (UnitAddTorus (Fin 2)) := ⟨RealRMK.rieszMeasure Λ, ⟨huniv⟩⟩
  refine ⟨μ, fun g hgp hgc ↦ ?_⟩
  rw [torusMeasureExpectation2D_of_isZ2Periodic μ hgp hgc]
  let ψ : C(UnitAddTorus (Fin 2), ℝ) := descendTorus2D g hgp hgc
  let f : C_c(UnitAddTorus (Fin 2), ℝ) := ⟨ψ, HasCompactSupport.of_compactSpace ψ⟩
  exact (RealRMK.integral_rieszMeasure Λ f).trans
    (congr_arg E (liftTorusObs_descendTorus2D g hgp hgc))

/-- Every $F$-invariant expectation for a degree-one two-dimensional torus lift $F$ is represented
on continuous $\mathbb{Z}^2$-periodic observables by a
`Dynamics.IsTorusLift2D.descendMap`-invariant Borel probability measure on
`UnitAddTorus (Fin 2)`. -/
theorem IsTorusLift2D.exists_measurePreserving_of_isInvariantExpectation2D
    {F : ℝ × ℝ → ℝ × ℝ} (hF : IsTorusLift2D F)
    {E : (ℝ × ℝ → ℝ) → ℝ} (hE : IsInvariantExpectation2D F E) :
    ∃ μ : ProbabilityMeasure (UnitAddTorus (Fin 2)),
      MeasurePreserving hF.descendMap (μ : Measure (UnitAddTorus (Fin 2)))
        (μ : Measure (UnitAddTorus (Fin 2))) ∧
      ∀ (g : ℝ × ℝ → ℝ), IsZ2Periodic g → Continuous g →
        torusMeasureExpectation2D μ g = E g := by
  obtain ⟨μ, hμ⟩ := exists_probabilityMeasure_of_isInvariantExpectation2D hE
  refine ⟨μ, (hF.isInvariantExpectation2D_torusMeasureExpectation2D_iff μ).mp ?_, hμ⟩
  refine ⟨?_, fun f hfp hfc hf0 ↦ ?_, fun a b f g hfp hfc hgp hgc ↦ ?_, fun g hgp hgc ↦ ?_⟩
  · rw [hμ _ (isZ2Periodic_const 1) continuous_const]; exact hE.map_one
  · rw [hμ f hfp hfc]; exact hE.nonneg hfp hfc hf0
  · rw [hμ _ ((hfp.smul a).add (hgp.smul b))
      ((continuous_const.smul hfc).add (continuous_const.smul hgc)), hμ f hfp hfc, hμ g hgp hgc]
    exact hE.linear a b hfp hfc hgp hgc
  · rw [hμ _ (hgp.comp_isTorusLift2D hF) (hgc.comp hF.continuous), hμ g hgp hgc]
    exact hE.map_comp hgp hgc

/-- Empirical Dirac Borel probability measure $\nu_n = n^{-1}\sum_{i=0}^{n-1} \delta_{y_i}$ on
`UnitAddTorus (Fin 2)` for $n \neq 0$. -/
noncomputable def empiricalDiracProb (n : ℕ) (hn : n ≠ 0)
    (y : ℕ → UnitAddTorus (Fin 2)) : ProbabilityMeasure (UnitAddTorus (Fin 2)) :=
  ⟨((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range n, Measure.dirac (y i), ⟨by
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)]⟩⟩

/-- Underlying Borel measure of `Dynamics.empiricalDiracProb n hn y`. -/
@[simp, grind =] theorem coe_empiricalDiracProb (n : ℕ) (hn : n ≠ 0)
    (y : ℕ → UnitAddTorus (Fin 2)) :
    (empiricalDiracProb n hn y : Measure (UnitAddTorus (Fin 2))) =
      ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range n, Measure.dirac (y i) := rfl

/-- Integrating a continuous torus observable against `Dynamics.empiricalDiracProb` yields the
$n$-point empirical average. -/
theorem integral_empiricalDiracProb (n : ℕ) (hn : n ≠ 0) (y : ℕ → UnitAddTorus (Fin 2))
    (ψ : C(UnitAddTorus (Fin 2), ℝ)) :
    ∫ z, ψ z ∂(empiricalDiracProb n hn y : Measure (UnitAddTorus (Fin 2))) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (y i) := by
  have hd : ∀ i ∈ Finset.range n, Integrable ψ (Measure.dirac (y i)) :=
    fun i _ ↦ ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [coe_empiricalDiracProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure hd]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_dirac _ (y i)

/-- Integrating `Dynamics.descendTorus2D` against the empirical Dirac probability measure along the
projected orbit `fun i ↦ torusProj2D (F^[i] x₀)` coincides with
`Dynamics.periodicOrbitExpectation2D`. -/
theorem integral_empiricalDiracProb_descendTorus2D (F : ℝ × ℝ → ℝ × ℝ) {n : ℕ} (hn : n ≠ 0)
    (x₀ : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (hgp : IsZ2Periodic g) (hgc : Continuous g) :
    ∫ z, descendTorus2D g hgp hgc z ∂(empiricalDiracProb n hn
      (fun i ↦ torusProj2D (F^[i] x₀)) : Measure (UnitAddTorus (Fin 2))) =
      periodicOrbitExpectation2D F n x₀ g := by
  rw [integral_empiricalDiracProb, periodicOrbitExpectation2D_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ descendTorus2D_torusProj2D g hgp hgc (F^[i] x₀)

end InvariantExpectations

end Dynamics
