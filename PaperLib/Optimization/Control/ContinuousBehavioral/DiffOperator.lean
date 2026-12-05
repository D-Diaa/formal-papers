module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Smooth Trajectories and Polynomial Differential Operators

Foundational operator calculus for continuous-time linear time-invariant behavioral systems acting
on spaces of $C^\infty$ trajectories `SmoothTrajectory E`:

1. **Smooth trajectories (`SmoothTrajectory`)**: bundled $C^\infty$ maps `ℝ → E` (`ContDiff ℝ ∞`)
   with `FunLike`, `AddCommGroup`, `Module ℝ` instances, differentiation endomorphism
   `SmoothTrajectory.derivLM`, polynomial differential operators `SmoothTrajectory.evalPoly`,
   coordinate/product equivalences `coord`, `ofFn`, `piEquiv`, and block concatenation `append`,
   `splitLeft`, `splitRight`, `appendEquiv`.
2. **Polynomial matrix differential operators (`polyDiffOp`)**: `ℝ`-linear operators
   `SmoothTrajectory (Fin k → ℝ) →ₗ[ℝ] SmoothTrajectory (Fin r → ℝ)` induced by polynomial matrices
   `R : Matrix (Fin r) (Fin k) ℝ[X]`, algebra and composition laws, constant and first-order
   state-space identities (`polyDiffOp_map_C`, `polyDiffOp_X_smul_one_sub`), block helpers
   (`polyDiffOp_fromCols_append`, `polyDiffOp_fromRows_eq_zero_iff`, `polyDiffOp_reindex`), and
   unimodular equivalences `polyDiffOpEquiv`.
3. **Scalar surjectivity, prescribed initial jets, and kernel divisibility**: exponential test
   trajectories `expTraj`, faithfulness (`eq_zero_of_forall_evalPoly_eq_zero`,
   `matrix_eq_zero_of_forall_polyDiffOp_eq_zero`), prescribed initial jets in `ker (evalPoly p)`
   via companion-matrix flows (`exists_evalPoly_eq_zero_iteratedDeriv_single`), kernel inclusion
   implies divisibility (`dvd_of_ker_evalPoly_le`), global surjectivity via Duhamel's formula
   (`surjective_evalPoly_of_ne_zero`), and concrete witnesses over `ℝ`.

## Main declarations

* `PaperLib.ContinuousBehavioral.SmoothTrajectory`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.contDiff`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.derivLM`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.iterate_derivLM_apply`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.evalPoly`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.evalPoly_apply`
* `PaperLib.ContinuousBehavioral.SmoothTrajectory.coord`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.ofFn`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.piEquiv`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.append`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.splitLeft`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.splitRight`,
  `PaperLib.ContinuousBehavioral.SmoothTrajectory.appendEquiv`
* `PaperLib.ContinuousBehavioral.polyDiffOp`, `PaperLib.ContinuousBehavioral.polyDiffOp_mul`,
  `PaperLib.ContinuousBehavioral.polyDiffOp_map_C`,
  `PaperLib.ContinuousBehavioral.polyDiffOp_X_smul_one_sub`,
  `PaperLib.ContinuousBehavioral.polyDiffOp_fromCols_append`,
  `PaperLib.ContinuousBehavioral.polyDiffOp_fromRows_eq_zero_iff`,
  `PaperLib.ContinuousBehavioral.polyDiffOp_reindex`,
  `PaperLib.ContinuousBehavioral.polyDiffOp_reindex_eq_zero_iff`,
  `PaperLib.ContinuousBehavioral.polyDiffOpEquiv`
* `PaperLib.ContinuousBehavioral.expTraj`, `PaperLib.ContinuousBehavioral.evalPoly_expTraj`,
  `PaperLib.ContinuousBehavioral.eq_zero_of_forall_evalPoly_eq_zero`,
  `PaperLib.ContinuousBehavioral.matrix_eq_zero_of_forall_polyDiffOp_eq_zero`,
  `PaperLib.ContinuousBehavioral.exists_evalPoly_eq_zero_iteratedDeriv_single`,
  `PaperLib.ContinuousBehavioral.dvd_of_ker_evalPoly_le`,
  `PaperLib.ContinuousBehavioral.surjective_evalPoly_of_ne_zero`
-/

public section

open scoped ContDiff Matrix Polynomial

namespace PaperLib.ContinuousBehavioral

/-! ### Smooth trajectories and scalar differential operators -/

/-- A $C^\infty$ trajectory `ℝ → E` into a real normed space `E`. -/
structure SmoothTrajectory (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- Infinite differentiability (`ContDiff ℝ ∞`) of `toFun`. -/
  contDiff' : ContDiff ℝ ∞ toFun

namespace SmoothTrajectory

section Basic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` coercion viewing a `SmoothTrajectory E` as a function `ℝ → E`. -/
instance : FunLike (SmoothTrajectory E) ℝ E where
  coe w := w.toFun
  coe_injective w₁ w₂ h := by cases w₁; cases w₂; congr

@[ext]
theorem ext {w₁ w₂ : SmoothTrajectory E} (h : ∀ t, w₁ t = w₂ t) : w₁ = w₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : ℝ → E) (hf : ContDiff ℝ ∞ f) :
    ((⟨f, hf⟩ : SmoothTrajectory E) : ℝ → E) = f := rfl

/-- Smoothness (`ContDiff ℝ ∞`) of a `SmoothTrajectory`. -/
protected theorem contDiff (w : SmoothTrajectory E) : ContDiff ℝ ∞ w := w.contDiff'

/-- Continuity of a `SmoothTrajectory`. -/
protected theorem continuous (w : SmoothTrajectory E) : Continuous w := w.contDiff.continuous

/-- Global differentiability of a `SmoothTrajectory`. -/
protected theorem differentiable (w : SmoothTrajectory E) : Differentiable ℝ w :=
  w.contDiff.differentiable (by simp)

/-- Pointwise zero trajectory. -/
instance : Zero (SmoothTrajectory E) where zero := ⟨0, contDiff_zero_fun⟩

instance : IsZeroApply (SmoothTrajectory E) where zero_apply _ := rfl

/-- Pointwise sum of smooth trajectories. -/
instance : Add (SmoothTrajectory E) where
  add w₁ w₂ := ⟨w₁ + w₂, w₁.contDiff.add w₂.contDiff⟩

instance : IsAddApply (SmoothTrajectory E) where add_apply _ _ _ := rfl

/-- Pointwise negation of a smooth trajectory. -/
instance : Neg (SmoothTrajectory E) where neg w := ⟨-w, w.contDiff.neg⟩

instance : IsNegApply (SmoothTrajectory E) where neg_apply _ _ := rfl

/-- Pointwise difference of smooth trajectories. -/
instance : Sub (SmoothTrajectory E) where
  sub w₁ w₂ := ⟨w₁ - w₂, w₁.contDiff.sub w₂.contDiff⟩

instance : IsSubApply (SmoothTrajectory E) where sub_apply _ _ _ := rfl

/-- Pointwise scalar action on smooth trajectories. -/
instance {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E] :
    SMul R (SmoothTrajectory E) where
  smul c w := ⟨c • (w : ℝ → E), w.contDiff.const_smul c⟩

instance {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E] :
    IsSMulApply R (SmoothTrajectory E) where smul_apply _ _ _ := rfl

/-- Pointwise additive commutative group structure on `SmoothTrajectory E`. -/
instance : AddCommGroup (SmoothTrajectory E) := FunLike.addCommGroup

/-- Pointwise `ℝ`-module structure on `SmoothTrajectory E`. -/
instance : Module ℝ (SmoothTrajectory E) := FunLike.module

/-- Differentiation `w ↦ deriv w` as an `ℝ`-linear endomorphism of `SmoothTrajectory E`. -/
@[expose] noncomputable def derivLM : SmoothTrajectory E →ₗ[ℝ] SmoothTrajectory E where
  toFun w := ⟨_root_.deriv w, (contDiff_infty_iff_deriv.mp w.contDiff).2⟩
  map_add' w₁ w₂ := by ext t; exact deriv_add (w₁.differentiable t) (w₂.differentiable t)
  map_smul' c w := by ext t; exact deriv_const_smul c (w.differentiable t)

/-- Definitional equation for `SmoothTrajectory.derivLM`. -/
theorem derivLM_def (w : SmoothTrajectory E) :
    (derivLM (E := E) w : ℝ → E) = _root_.deriv w := rfl

@[simp, grind =] theorem derivLM_apply (w : SmoothTrajectory E) (t : ℝ) :
    derivLM (E := E) w t = _root_.deriv w t := rfl

/-- Iterating `derivLM` `k` times computes the `k`-th iterated derivative `iteratedDeriv k w t`. -/
theorem iterate_derivLM_apply (k : ℕ) (w : SmoothTrajectory E) (t : ℝ) :
    (derivLM^[k] w) t = iteratedDeriv k w t := by
  induction k generalizing w with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (derivLM w), derivLM_def, iteratedDeriv_succ']

/-- Polynomial differential operator `p(d/dt)` acting `ℝ`-linearly on `SmoothTrajectory E`. -/
@[expose] noncomputable def evalPoly (p : ℝ[X]) :
    SmoothTrajectory E →ₗ[ℝ] SmoothTrajectory E :=
  Polynomial.aeval (derivLM (E := E)) p

/-- Definitional equation for `SmoothTrajectory.evalPoly`. -/
theorem evalPoly_def (p : ℝ[X]) :
    evalPoly (E := E) p = Polynomial.aeval (derivLM (E := E)) p := rfl

@[simp] theorem evalPoly_zero (w : SmoothTrajectory E) : evalPoly (0 : ℝ[X]) w = 0 := by
  rw [evalPoly_def, map_zero, LinearMap.zero_apply]

@[simp] theorem evalPoly_one (w : SmoothTrajectory E) : evalPoly (1 : ℝ[X]) w = w := by
  rw [evalPoly_def, map_one, one_apply_eq_self]

@[simp] theorem evalPoly_C (c : ℝ) (w : SmoothTrajectory E) :
    evalPoly (Polynomial.C c) w = c • w := by
  rw [evalPoly_def, Polynomial.aeval_C, Module.algebraMap_end_apply]

@[simp] theorem evalPoly_X (w : SmoothTrajectory E) : evalPoly Polynomial.X w = derivLM w := by
  rw [evalPoly_def, Polynomial.aeval_X]

/-- Additivity of `SmoothTrajectory.evalPoly` in the polynomial argument. -/
theorem evalPoly_add (p q : ℝ[X]) (w : SmoothTrajectory E) :
    evalPoly (p + q) w = evalPoly p w + evalPoly q w := by
  rw [evalPoly_def, map_add, LinearMap.add_apply, ← evalPoly_def, ← evalPoly_def]

/-- Subtraction law for `SmoothTrajectory.evalPoly` in the polynomial argument. -/
theorem evalPoly_sub (p q : ℝ[X]) (w : SmoothTrajectory E) :
    evalPoly (p - q) w = evalPoly p w - evalPoly q w := by
  rw [evalPoly_def, map_sub, LinearMap.sub_apply, ← evalPoly_def, ← evalPoly_def]

/-- Negation law for `SmoothTrajectory.evalPoly` in the polynomial argument. -/
theorem evalPoly_neg (p : ℝ[X]) (w : SmoothTrajectory E) :
    evalPoly (-p) w = -evalPoly p w := by
  rw [← zero_sub p, evalPoly_sub, evalPoly_zero, zero_sub]

/-- Scalar multiplication law for `SmoothTrajectory.evalPoly` in the polynomial argument. -/
theorem evalPoly_smul (c : ℝ) (p : ℝ[X]) (w : SmoothTrajectory E) :
    evalPoly (c • p) w = c • evalPoly p w := by
  rw [evalPoly_def, map_smul, LinearMap.smul_apply, ← evalPoly_def]

/-- Polynomial multiplication corresponds to composition of differential operators. -/
theorem evalPoly_mul (p q : ℝ[X]) (w : SmoothTrajectory E) :
    evalPoly (p * q) w = evalPoly p (evalPoly q w) := by
  rw [evalPoly_def, map_mul, mul_apply_eq_comp, ← evalPoly_def, ← evalPoly_def]

/-- Pointwise finite-sum expansion of `evalPoly p w t`. -/
theorem evalPoly_apply (p : ℝ[X]) (w : SmoothTrajectory E) (t : ℝ) :
    evalPoly p w t = ∑ k ∈ p.support, p.coeff k • iteratedDeriv k w t := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [evalPoly_def, map_sum, LinearMap.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp,
    Module.algebraMap_end_apply, _root_.smul_apply, pow_apply_eq_iterate, iterate_derivLM_apply]

end Basic

/-! ### Coordinate projections, finite products, and block concatenation -/

section Coordinates

/-- Extract the `j`-th scalar coordinate of a vector-valued smooth trajectory. -/
@[expose] noncomputable def coord {k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    SmoothTrajectory ℝ where
  toFun t := w t j
  contDiff' := (contDiff_pi.mp w.contDiff) j

@[simp, grind =]
theorem coord_apply {k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) (t : ℝ) :
    w.coord j t = w t j := rfl

@[simp] theorem coord_zero {k : ℕ} (j : Fin k) :
    (0 : SmoothTrajectory (Fin k → ℝ)).coord j = 0 := by ext t; rfl

@[simp] theorem coord_add {k : ℕ} (w₁ w₂ : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    (w₁ + w₂).coord j = w₁.coord j + w₂.coord j := by ext t; rfl

@[simp] theorem coord_sub {k : ℕ} (w₁ w₂ : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    (w₁ - w₂).coord j = w₁.coord j - w₂.coord j := by ext t; rfl

@[simp] theorem coord_neg {k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    (-w).coord j = -(w.coord j) := by ext t; rfl

@[simp] theorem coord_smul {k : ℕ} (c : ℝ) (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    (c • w).coord j = c • w.coord j := by ext t; rfl

/-- Coordinate projection commutes with differentiation `derivLM`. -/
theorem coord_derivLM {k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    (derivLM w).coord j = derivLM (w.coord j) := by
  ext t
  rw [coord_apply, derivLM_apply, derivLM_apply]
  let π : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) j
  have h : HasDerivAt (π ∘ w) ((_root_.deriv w t) j) t :=
    π.hasFDerivAt.comp_hasDerivAt t (w.differentiable t).hasDerivAt
  change _root_.deriv w t j = _root_.deriv (π ∘ w) t
  exact h.deriv.symm

/-- Coordinate projection commutes with polynomial differential operators `evalPoly`. -/
theorem coord_evalPoly {k : ℕ} (p : ℝ[X]) (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    (evalPoly p w).coord j = evalPoly p (w.coord j) := by
  induction p using Polynomial.induction_on' generalizing w with
  | add p q hp hq => simp only [evalPoly_add, coord_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
      rw [hmul, evalPoly_mul (Polynomial.C a * Polynomial.X ^ n) Polynomial.X w,
        evalPoly_mul (Polynomial.C a * Polynomial.X ^ n) Polynomial.X (w.coord j),
        evalPoly_X, evalPoly_X, ih (derivLM w), coord_derivLM]

/-- Assemble a `Fin k`-indexed family of scalar smooth trajectories into a vector trajectory. -/
@[expose] noncomputable def ofFn {k : ℕ} (f : Fin k → SmoothTrajectory ℝ) :
    SmoothTrajectory (Fin k → ℝ) where
  toFun t i := f i t
  contDiff' := contDiff_pi.mpr fun i ↦ (f i).contDiff

@[simp, grind =] theorem ofFn_apply {k : ℕ} (f : Fin k → SmoothTrajectory ℝ) (t : ℝ) (i : Fin k) :
    ofFn f t i = f i t := rfl

@[simp] theorem coord_ofFn {k : ℕ} (f : Fin k → SmoothTrajectory ℝ) (i : Fin k) :
    (ofFn f).coord i = f i := by ext t; rfl

@[simp] theorem ofFn_coord {k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) : ofFn w.coord = w := by
  ext t i; rfl

@[simp] theorem ofFn_zero {k : ℕ} : ofFn (0 : Fin k → SmoothTrajectory ℝ) = 0 := by ext t i; rfl

@[simp] theorem ofFn_add {k : ℕ} (f g : Fin k → SmoothTrajectory ℝ) :
    ofFn (f + g) = ofFn f + ofFn g := by ext t i; rfl

@[simp] theorem ofFn_sub {k : ℕ} (f g : Fin k → SmoothTrajectory ℝ) :
    ofFn (f - g) = ofFn f - ofFn g := by ext t i; rfl

@[simp] theorem ofFn_neg {k : ℕ} (f : Fin k → SmoothTrajectory ℝ) :
    ofFn (-f) = -ofFn f := by ext t i; rfl

@[simp] theorem ofFn_smul {k : ℕ} (c : ℝ) (f : Fin k → SmoothTrajectory ℝ) :
    ofFn (c • f) = c • ofFn f := by ext t i; rfl

/-- `ℝ`-linear equivalence between vector smooth trajectories and `Fin k`-tuples of scalar ones. -/
@[expose] noncomputable def piEquiv (k : ℕ) :
    SmoothTrajectory (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → SmoothTrajectory ℝ) where
  toFun w j := w.coord j
  invFun := ofFn
  map_add' _ _ := by ext j t; rfl
  map_smul' _ _ := by ext j t; rfl
  left_inv w := ofFn_coord w
  right_inv f := by ext i t; rfl

@[simp] theorem piEquiv_apply {k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) :
    piEquiv k w j = w.coord j := rfl

@[simp] theorem piEquiv_symm_apply {k : ℕ} (f : Fin k → SmoothTrajectory ℝ) :
    (piEquiv k).symm f = ofFn f := rfl

/-- Concatenate two smooth vector trajectories along `Fin.append`. -/
@[expose] noncomputable def append {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) : SmoothTrajectory (Fin (m + p) → ℝ) where
  toFun t := Fin.append (u t) (y t)
  contDiff' := by
    refine contDiff_pi.mpr fun i ↦ ?_
    refine Fin.addCases (motive := fun j ↦ ContDiff ℝ ∞ (fun t ↦ Fin.append (u t) (y t) j))
      (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [Fin.append_left] using (contDiff_pi.mp u.contDiff) i₁
    · simpa [Fin.append_right] using (contDiff_pi.mp y.contDiff) i₂

@[simp] theorem append_apply {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) (t : ℝ) : u.append y t = Fin.append (u t) (y t) := rfl

/-- Left `Fin m`-component of a smooth trajectory on `Fin (m + p) → ℝ`. -/
@[expose] noncomputable def splitLeft {m p : ℕ} (w : SmoothTrajectory (Fin (m + p) → ℝ)) :
    SmoothTrajectory (Fin m → ℝ) := ofFn fun i ↦ w.coord (Fin.castAdd p i)

/-- Right `Fin p`-component of a smooth trajectory on `Fin (m + p) → ℝ`. -/
@[expose] noncomputable def splitRight {m p : ℕ} (w : SmoothTrajectory (Fin (m + p) → ℝ)) :
    SmoothTrajectory (Fin p → ℝ) := ofFn fun i ↦ w.coord (Fin.natAdd m i)

@[simp] theorem splitLeft_apply {m p : ℕ} (w : SmoothTrajectory (Fin (m + p) → ℝ))
    (t : ℝ) (i : Fin m) : w.splitLeft t i = w t (Fin.castAdd p i) := rfl

@[simp] theorem splitRight_apply {m p : ℕ} (w : SmoothTrajectory (Fin (m + p) → ℝ))
    (t : ℝ) (i : Fin p) : w.splitRight t i = w t (Fin.natAdd m i) := rfl

@[simp] theorem splitLeft_append {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) : (u.append y).splitLeft = u := by
  ext t i; simp [Fin.append_left]

@[simp] theorem splitRight_append {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) : (u.append y).splitRight = y := by
  ext t i; simp [Fin.append_right]

@[simp] theorem append_splitLeft_splitRight {m p : ℕ} (w : SmoothTrajectory (Fin (m + p) → ℝ)) :
    w.splitLeft.append w.splitRight = w := by
  ext t i
  refine Fin.addCases (motive := fun j ↦ (w.splitLeft.append w.splitRight) t j = w t j)
    (fun i₁ ↦ by simp [Fin.append_left]) (fun i₂ ↦ by simp [Fin.append_right]) i

@[simp] theorem coord_append_castAdd {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) (i : Fin m) :
    (u.append y).coord (Fin.castAdd p i) = u.coord i := by ext t; simp [Fin.append_left]

@[simp] theorem coord_append_natAdd {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) (i : Fin p) :
    (u.append y).coord (Fin.natAdd m i) = y.coord i := by ext t; simp [Fin.append_right]

/-- `ℝ`-linear equivalence splitting `SmoothTrajectory (Fin (m + p) → ℝ)` into product pairs. -/
@[expose] noncomputable def appendEquiv (m p : ℕ) :
    (SmoothTrajectory (Fin m → ℝ) × SmoothTrajectory (Fin p → ℝ)) ≃ₗ[ℝ]
      SmoothTrajectory (Fin (m + p) → ℝ) where
  toFun xy := xy.1.append xy.2
  invFun w := (w.splitLeft, w.splitRight)
  map_add' xy₁ xy₂ := by
    ext t i
    refine Fin.addCases (motive := fun j ↦
      ((xy₁.1 + xy₂.1).append (xy₁.2 + xy₂.2)) t j =
        (xy₁.1.append xy₁.2 + xy₂.1.append xy₂.2) t j)
      (fun i₁ ↦ by simp [Fin.append_left]) (fun i₂ ↦ by simp [Fin.append_right]) i
  map_smul' c xy := by
    ext t i
    refine Fin.addCases (motive := fun j ↦
      ((c • xy.1).append (c • xy.2)) t j = (c • (xy.1.append xy.2)) t j)
      (fun i₁ ↦ by simp [Fin.append_left]) (fun i₂ ↦ by simp [Fin.append_right]) i
  left_inv xy := by ext t i <;> simp
  right_inv w := append_splitLeft_splitRight w

@[simp] theorem appendEquiv_apply {m p : ℕ} (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) : appendEquiv m p (u, y) = u.append y := rfl

@[simp] theorem appendEquiv_symm_apply {m p : ℕ} (w : SmoothTrajectory (Fin (m + p) → ℝ)) :
    (appendEquiv m p).symm w = (w.splitLeft, w.splitRight) := rfl

end Coordinates
end SmoothTrajectory

/-! ### Polynomial matrix differential operators -/

section PolyDiffOp
open SmoothTrajectory

/-- Polynomial matrix differential operator `R(d/dt)` acting `ℝ`-linearly on smooth trajectories
`SmoothTrajectory (Fin k → ℝ) →ₗ[ℝ] SmoothTrajectory (Fin r → ℝ)`. -/
@[expose] noncomputable def polyDiffOp {r k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X]) :
    SmoothTrajectory (Fin k → ℝ) →ₗ[ℝ] SmoothTrajectory (Fin r → ℝ) where
  toFun w := ofFn fun i ↦ ∑ j : Fin k, evalPoly (R i j) (w.coord j)
  map_add' w₁ w₂ := by
    ext t i
    simp [Finset.sum_add_distrib]
  map_smul' c w := by
    ext t i
    simp [Finset.mul_sum]

/-- Definitional equation for `PaperLib.ContinuousBehavioral.polyDiffOp`. -/
theorem polyDiffOp_def {r k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp R w = ofFn fun i ↦ ∑ j : Fin k, evalPoly (R i j) (w.coord j) := rfl

@[simp, grind =]
theorem polyDiffOp_apply {r k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) (t : ℝ) (i : Fin r) :
    polyDiffOp R w t i = ∑ j : Fin k, evalPoly (R i j) (w.coord j) t := by
  simp [polyDiffOp_def]

@[simp]
theorem polyDiffOp_zero {r k : ℕ} (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (0 : Matrix (Fin r) (Fin k) ℝ[X]) w = 0 := by
  ext t i; simp

@[simp]
theorem polyDiffOp_one {r : ℕ} (w : SmoothTrajectory (Fin r → ℝ)) :
    polyDiffOp (1 : Matrix (Fin r) (Fin r) ℝ[X]) w = w := by
  ext t i
  rw [polyDiffOp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Additivity of `polyDiffOp` in the polynomial matrix argument. -/
theorem polyDiffOp_add {r k : ℕ} (A B : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (A + B) w = polyDiffOp A w + polyDiffOp B w := by
  ext t i; simp [evalPoly_add, Finset.sum_add_distrib]

/-- Subtraction law for `polyDiffOp` in the polynomial matrix argument. -/
theorem polyDiffOp_sub {r k : ℕ} (A B : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (A - B) w = polyDiffOp A w - polyDiffOp B w := by
  ext t i; simp [evalPoly_sub, Finset.sum_sub_distrib]

/-- Negation law for `polyDiffOp` in the polynomial matrix argument. -/
theorem polyDiffOp_neg {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (-A) w = -polyDiffOp A w := by
  ext t i; simp [evalPoly_neg]

/-- Scalar multiplication law for `polyDiffOp` in the polynomial matrix argument. -/
theorem polyDiffOp_smul {r k : ℕ} (c : ℝ) (A : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (c • A) w = c • polyDiffOp A w := by
  ext t i; simp [evalPoly_smul, Finset.mul_sum]

/-- Multiplication of polynomial matrices corresponds to composition of differential operators. -/
theorem polyDiffOp_mul {r m k : ℕ} (M : Matrix (Fin r) (Fin m) ℝ[X])
    (N : Matrix (Fin m) (Fin k) ℝ[X]) (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (M * N) w = polyDiffOp M (polyDiffOp N w) := by
  ext t i
  simp only [polyDiffOp_apply, Matrix.mul_apply]
  have hrow (j : Fin k) :
      evalPoly (∑ l : Fin m, M i l * N l j) (w.coord j) t =
        ∑ l : Fin m, evalPoly (M i l) (evalPoly (N l j) (w.coord j)) t := by
    rw [evalPoly_def, map_sum, LinearMap.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← evalPoly_def, evalPoly_mul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcoord : (polyDiffOp N w).coord l = ∑ j : Fin k, evalPoly (N l j) (w.coord j) := by
    ext s; simp
  rw [hcoord, map_sum, _root_.sum_apply]

/-- Constant-matrix differential operators act pointwise by matrix-vector multiplication
`A *ᵥ w t`. -/
theorem polyDiffOp_map_C {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (w : SmoothTrajectory (Fin k → ℝ)) (t : ℝ) :
    polyDiffOp (A.map Polynomial.C) w t = A *ᵥ w t := by
  ext i; simp [polyDiffOp_apply, Matrix.mulVec, dotProduct]

/-- First-order state-space differential operator `(X • I - C(A))` computes
`deriv x t - A *ᵥ x t`. -/
theorem polyDiffOp_X_smul_one_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : SmoothTrajectory (Fin n → ℝ)) (t : ℝ) :
    polyDiffOp ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) - A.map Polynomial.C)
        x t =
      _root_.deriv x t - A *ᵥ x t := by
  rw [polyDiffOp_sub, _root_.sub_apply, polyDiffOp_map_C]
  congr 1; ext i
  rw [polyDiffOp_apply, Finset.sum_eq_single i]
  · simp [Matrix.smul_apply, ← coord_derivLM, derivLM_apply]
  · intro j _ hji; simp [Matrix.smul_apply, hji.symm]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Block-column differential operators evaluate on concatenated trajectories `u.append y`
as sums. -/
theorem polyDiffOp_fromCols_append {r m p : ℕ} (A : Matrix (Fin r) (Fin m) ℝ[X])
    (B : Matrix (Fin r) (Fin p) ℝ[X]) (u : SmoothTrajectory (Fin m → ℝ))
    (y : SmoothTrajectory (Fin p → ℝ)) :
    polyDiffOp (Matrix.of fun (i : Fin r) (j : Fin (m + p)) ↦ Fin.addCases (A i) (B i) j)
        (u.append y) =
      polyDiffOp A u + polyDiffOp B y := by
  ext t i; simp [polyDiffOp_apply, Fin.sum_univ_add]

/-- Vanishing of a vertically stacked block-row differential operator splits into row vanishings. -/
theorem polyDiffOp_fromRows_eq_zero_iff {r₁ r₂ k : ℕ} (R₁ : Matrix (Fin r₁) (Fin k) ℝ[X])
    (R₂ : Matrix (Fin r₂) (Fin k) ℝ[X]) (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ R₁ i₁ j) (fun i₂ ↦ R₂ i₂ j) i) w = 0 ↔
      polyDiffOp R₁ w = 0 ∧ polyDiffOp R₂ w = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext t j
    · simpa [polyDiffOp_apply] using congrFun (congrArg (· t) h) (Fin.castAdd r₂ j)
    · simpa [polyDiffOp_apply] using congrFun (congrArg (· t) h) (Fin.natAdd r₁ j)
  · rintro ⟨h₁, h₂⟩; ext t i
    refine Fin.addCases (motive := fun idx ↦
      polyDiffOp (Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ R₁ i₁ j) (fun i₂ ↦ R₂ i₂ j) i) w t
        idx = 0) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [polyDiffOp_apply] using congrFun (congrArg (· t) h₁) i₁
    · simpa [polyDiffOp_apply] using congrFun (congrArg (· t) h₂) i₂

/-- Reindexing rows and columns of a polynomial matrix shifts coordinates of `polyDiffOp` via
`e₁.symm` and `e₂`. -/
theorem polyDiffOp_reindex {r r' k k' : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (e₁ : Fin r ≃ Fin r') (e₂ : Fin k ≃ Fin k') (w : SmoothTrajectory (Fin k' → ℝ)) :
    polyDiffOp (R.reindex e₁ e₂) w =
      ofFn fun i' ↦ (polyDiffOp R (ofFn fun j ↦ w.coord (e₂ j))).coord (e₁.symm i') := by
  ext t i'
  simp only [polyDiffOp_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ofFn_apply,
    coord_apply, coord_ofFn]
  simpa using (Equiv.sum_comp e₂
    fun j' ↦ evalPoly (R (e₁.symm i') (e₂.symm j')) (w.coord j') t).symm

/-- Kernel membership for a reindexed polynomial matrix `R.reindex e₁ e₂` reduces to kernel
membership for `R`. -/
theorem polyDiffOp_reindex_eq_zero_iff {r r' k k' : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (e₁ : Fin r ≃ Fin r') (e₂ : Fin k ≃ Fin k') (w : SmoothTrajectory (Fin k' → ℝ)) :
    polyDiffOp (R.reindex e₁ e₂) w = 0 ↔ polyDiffOp R (ofFn fun j ↦ w.coord (e₂ j)) = 0 := by
  rw [polyDiffOp_reindex]
  constructor
  · intro h; ext t i
    simpa using congrFun (congrArg (· t) h) (e₁ i)
  · intro h; ext t i'
    simpa using congrFun (congrArg (· t) h) (e₁.symm i')

/-- Linear automorphism on `SmoothTrajectory (Fin r → ℝ)` induced by a unimodular polynomial
matrix `U : GL (Fin r) ℝ[X]`. -/
@[expose] noncomputable def polyDiffOpEquiv {r : ℕ} (U : GL (Fin r) ℝ[X]) :
    SmoothTrajectory (Fin r → ℝ) ≃ₗ[ℝ] SmoothTrajectory (Fin r → ℝ) :=
  LinearEquiv.ofLinearMap
    (polyDiffOp (U : Matrix (Fin r) (Fin r) ℝ[X]))
    (polyDiffOp (↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ[X]))
    (LinearMap.ext fun w ↦ by simp [LinearMap.comp_apply, ← polyDiffOp_mul])
    (LinearMap.ext fun w ↦ by simp [LinearMap.comp_apply, ← polyDiffOp_mul])

@[simp] theorem polyDiffOpEquiv_apply {r : ℕ} (U : GL (Fin r) ℝ[X])
    (w : SmoothTrajectory (Fin r → ℝ)) :
    polyDiffOpEquiv U w = polyDiffOp (U : Matrix (Fin r) (Fin r) ℝ[X]) w := rfl

@[simp] theorem polyDiffOpEquiv_symm_apply {r : ℕ} (U : GL (Fin r) ℝ[X])
    (w : SmoothTrajectory (Fin r → ℝ)) :
    (polyDiffOpEquiv U).symm w = polyDiffOp (↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ[X]) w := rfl

end PolyDiffOp

/-! ### Scalar ODE surjectivity, prescribed initial jets, and kernel divisibility -/

section ScalarODE
open SmoothTrajectory

/-- Exponential smooth trajectory `t ↦ Real.exp (lam * t)`. -/
@[expose] noncomputable def expTraj (lam : ℝ) : SmoothTrajectory ℝ where
  toFun t := Real.exp (lam * t)
  contDiff' := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

@[simp, grind =]
theorem expTraj_apply (lam t : ℝ) : expTraj lam t = Real.exp (lam * t) := rfl

private lemma iteratedDeriv_expTraj (lam : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (expTraj lam) t = lam ^ k * Real.exp (lam * t) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (expTraj lam) = fun s ↦
      lam ^ k * Real.exp (lam * s) from funext ih]
    have hderiv : HasDerivAt (fun s ↦ lam ^ k * Real.exp (lam * s))
        (lam ^ k * (Real.exp (lam * t) * lam)) t := by
      simpa using ((Real.hasDerivAt_exp (lam * t)).comp t
        ((hasDerivAt_id t).const_mul lam)).const_mul (lam ^ k)
    rw [hderiv.deriv, pow_succ]; ring

/-- Polynomial differential operators act on `expTraj lam` by multiplication by `p.eval lam`. -/
theorem evalPoly_expTraj (p : ℝ[X]) (lam t : ℝ) :
    evalPoly p (expTraj lam) t = p.eval lam * Real.exp (lam * t) := by
  rw [evalPoly_apply, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_expTraj, smul_eq_mul, mul_assoc]

/-- Faithfulness of scalar polynomial differential operators on `SmoothTrajectory ℝ`. -/
theorem eq_zero_of_forall_evalPoly_eq_zero {p : ℝ[X]}
    (h : ∀ w : SmoothTrajectory ℝ, evalPoly p w = 0) : p = 0 := by
  by_contra hp
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  have hev := congrArg (fun w : SmoothTrajectory ℝ ↦ w 0) (h (expTraj lam))
  rw [evalPoly_expTraj, mul_zero, Real.exp_zero, mul_one] at hev
  exact hlam (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hev))

/-- Faithfulness of polynomial matrix differential operators on `SmoothTrajectory (Fin k → ℝ)`. -/
theorem matrix_eq_zero_of_forall_polyDiffOp_eq_zero {r k : ℕ} {R : Matrix (Fin r) (Fin k) ℝ[X]}
    (h : ∀ w : SmoothTrajectory (Fin k → ℝ), polyDiffOp R w = 0) : R = 0 := by
  funext i j
  refine eq_zero_of_forall_evalPoly_eq_zero fun u ↦ ?_
  ext t
  let w : SmoothTrajectory (Fin k → ℝ) := ofFn fun m ↦ if m = j then u else 0
  have hi := congrFun (congrArg (fun z : SmoothTrajectory (Fin r → ℝ) ↦ z t) (h w)) i
  rw [polyDiffOp_apply, Finset.sum_eq_single j] at hi
  · simpa [w] using hi
  · intro m _ hmj; have hm0 : w.coord m = 0 := by ext s; simp [w, hmj]
    simp [hm0]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private noncomputable def companionMat (n : ℕ) (q : ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -q.coeff j

private lemma companionMat_mulVec_lt {n : ℕ} (q : ℝ[X]) (v : Fin n → ℝ) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) : (companionMat n q *ᵥ v) i = v ⟨(i : ℕ) + 1, hi⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
  · simp [companionMat, hi]
  · intro j _ hj; simp [companionMat, hi, show (j : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hj (Fin.ext h)]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma companionMat_mulVec_last {n : ℕ} (hn : 0 < n) (q : ℝ[X]) (v : Fin n → ℝ) :
    (companionMat n q *ᵥ v) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      -∑ j : Fin n, q.coeff j * v j := by
  have hnot : ¬ (n - 1) + 1 < n := by omega
  simp [Matrix.mulVec, dotProduct, companionMat, hnot, Finset.sum_neg_distrib]

private lemma companionMat_pow_mulVec_apply_lt {n : ℕ} (q : ℝ[X]) (v : Fin n → ℝ)
    (k : ℕ) (i : Fin n) (hik : (i : ℕ) + k < n) :
    ((companionMat n q ^ k) *ᵥ v) i = v ⟨(i : ℕ) + k, hik⟩ := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hi1 : (i : ℕ) + 1 < n := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, companionMat_mulVec_lt q _ i hi1,
      ih ⟨(i : ℕ) + 1, hi1⟩ (by simp; omega)]
    congr 1; exact Fin.ext (by simp; omega)

private lemma companionMat_pow_mulVec_top {n : ℕ} (hn : 0 < n) (q : ℝ[X]) (v : Fin n → ℝ) :
    ((companionMat n q ^ n) *ᵥ v) ⟨0, hn⟩ = -∑ j : Fin n, q.coeff j * v j := by
  have hpow : companionMat n q ^ n = companionMat n q ^ (n - 1) * companionMat n q := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  rw [hpow, ← Matrix.mulVec_mulVec]
  rw [companionMat_pow_mulVec_apply_lt q (companionMat n q *ᵥ v) (n - 1) ⟨0, hn⟩ (by simp; omega)]
  simpa using companionMat_mulVec_last hn q v

private lemma iteratedDeriv_proj_apply {n : ℕ} {z : ℝ → (Fin n → ℝ)}
    (hz : ContDiff ℝ ∞ z) (k : ℕ) (i : Fin n) (t : ℝ) :
    iteratedDeriv k (fun s ↦ z s i) t = iteratedDeriv k z t i := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s ↦ z s i) = fun s ↦
      iteratedDeriv k z s i from funext ih, iteratedDeriv_succ]
    let π : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) i
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k z) t :=
      (hz.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))).differentiableAt
    change deriv (π ∘ iteratedDeriv k z) t = deriv (iteratedDeriv k z) t i
    exact (π.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv

private lemma iteratedDeriv_eq_of_tower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → ℝ → E) (hF : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (F 0) t = F k t := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (F 0) = F k from funext ih]
    exact (hF k t).deriv

private noncomputable def companionCLM (n : ℕ) (q : ℝ[X]) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.toLin' (companionMat n q)).toContinuousLinearMap

private lemma companionCLM_pow_eq {n : ℕ} (q : ℝ[X]) (k : ℕ) (v : Fin n → ℝ) :
    (companionCLM n q ^ k) v = (companionMat n q ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, companionCLM, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, pow_succ', Matrix.mulVec_mulVec]

private lemma evalPoly_monic_eq {q : ℝ[X]} (hq : q.Monic) (w : SmoothTrajectory ℝ) (t : ℝ) :
    evalPoly q w t = iteratedDeriv q.natDegree w t +
      ∑ j : Fin q.natDegree, q.coeff j * iteratedDeriv j w t := by
  rw [evalPoly_apply]
  have hsub : q.support ⊆ Finset.range (q.natDegree + 1) :=
    fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range]; simp [hq.coeff_natDegree]
  · intro k _ hnot; simp [Polynomial.notMem_support_iff.mp hnot]

private noncomputable def monicNorm (p : ℝ[X]) : ℝ[X] := (p.leadingCoeff)⁻¹ • p

private lemma monicNorm_natDegree {p : ℝ[X]} (hp : p ≠ 0) :
    (monicNorm p).natDegree = p.natDegree :=
  Polynomial.natDegree_smul p (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))

private lemma monicNorm_monic {p : ℝ[X]} (hp : p ≠ 0) : (monicNorm p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicNorm_natDegree hp, monicNorm,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma evalPoly_eq_leadingCoeff_smul_monicNorm {p : ℝ[X]} (hp : p ≠ 0)
    (w : SmoothTrajectory ℝ) :
    evalPoly p w = p.leadingCoeff • evalPoly (monicNorm p) w := by
  rw [← evalPoly_smul, monicNorm, smul_smul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp), one_smul]

/-- For a polynomial `p` of positive degree `n` and any `d < n`, there exists a smooth solution
`w` of `p(d/dt) w = 0` whose initial `n`-jet at `0` is the `d`-th standard basis vector. -/
theorem exists_evalPoly_eq_zero_iteratedDeriv_single {p : ℝ[X]} (hp : 0 < p.natDegree)
    {d : ℕ} (hd : d < p.natDegree) :
    ∃ w : SmoothTrajectory ℝ, evalPoly p w = 0 ∧
      ∀ j < p.natDegree, iteratedDeriv j w 0 = if j = d then 1 else 0 := by
  set n := p.natDegree
  have hp_ne : p ≠ 0 := fun h ↦ by simp [n, h] at hp
  let q := monicNorm p; let A := companionMat n q; let B := companionCLM n q
  let v₀ : Fin n → ℝ := Pi.single ⟨d, hd⟩ 1
  let z : ℝ → (Fin n → ℝ) := fun t ↦ NormedSpace.exp (t • B) v₀
  have hz_deriv (t : ℝ) : HasDerivAt z (B (z t)) t := by
    simpa [z, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t v₀)
  let F : ℕ → ℝ → (Fin n → ℝ) := fun k t ↦ (B ^ k) (z t)
  have hF0 : F 0 = z := by ext t i; simp [F]
  have hF (k : ℕ) (t : ℝ) : HasDerivAt (F k) (F (k + 1) t) t := by
    simpa [F, pow_succ, mul_apply_eq_comp] using
      (hasDerivAt_const t (B ^ k)).clm_apply (hz_deriv t)
  have hz_smooth : ContDiff ℝ ∞ z := by
    simpa [hF0] using TauCeti.contDiff_of_derivative_tower F hF
  let w : SmoothTrajectory ℝ := ⟨fun t ↦ z t ⟨0, hp⟩, (contDiff_pi.mp hz_smooth) ⟨0, hp⟩⟩
  have hw_deriv (k : ℕ) (t : ℝ) : iteratedDeriv k w t = ((A ^ k) *ᵥ z t) ⟨0, hp⟩ := by
    change iteratedDeriv k (fun s ↦ z s ⟨0, hp⟩) t = ((A ^ k) *ᵥ z t) ⟨0, hp⟩
    rw [iteratedDeriv_proj_apply hz_smooth,
      show iteratedDeriv k z t = iteratedDeriv k (F 0) t by rw [hF0],
      iteratedDeriv_eq_of_tower F hF k t]
    dsimp [F, B, A]; rw [companionCLM_pow_eq]
  have hw_lt {j : ℕ} (hj : j < n) (t : ℝ) : iteratedDeriv j w t = z t ⟨j, hj⟩ := by
    rw [hw_deriv j t]
    simpa using companionMat_pow_mulVec_apply_lt q (z t) j ⟨0, hp⟩ (by simpa using hj)
  refine ⟨w, ?_, fun j hj ↦ ?_⟩
  · have hq_zero : evalPoly q w = 0 := by
      ext t
      rw [evalPoly_monic_eq (monicNorm_monic hp_ne), monicNorm_natDegree hp_ne, hw_deriv n t,
        companionMat_pow_mulVec_top hp q (z t)]
      have hsum : ∑ j : Fin n, q.coeff j * iteratedDeriv j w t =
          ∑ j : Fin n, q.coeff j * z t j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hw_lt j.isLt t]
      rw [hsum, neg_add_cancel, _root_.zero_apply]
    rw [evalPoly_eq_leadingCoeff_smul_monicNorm hp_ne w, hq_zero, smul_zero]
  · rw [hw_lt hj 0]; simp [z, v₀, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- Kernel inclusion of scalar polynomial differential operators implies divisibility in `ℝ[X]`. -/
theorem dvd_of_ker_evalPoly_le {p q : ℝ[X]} (hp : p ≠ 0)
    (hle : LinearMap.ker (evalPoly p : SmoothTrajectory ℝ →ₗ[ℝ] SmoothTrajectory ℝ) ≤
      LinearMap.ker (evalPoly q)) :
    p ∣ q := by
  refine EuclideanDomain.mod_eq_zero.mp ?_
  by_contra hrem
  set r := q % p
  have hlt_deg : r.degree < p.degree := EuclideanDomain.mod_lt q hp
  have hlt_nat : r.natDegree < p.natDegree := by
    by_cases hp0 : p.natDegree = 0
    · rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero] at hp0
      exact False.elim (not_lt_of_ge (hp0.trans (Polynomial.zero_le_degree_iff.mpr hrem)) hlt_deg)
    · exact (Polynomial.natDegree_lt_natDegree_iff hrem).mpr hlt_deg
  obtain ⟨w, hpw, hjet⟩ :=
    exists_evalPoly_eq_zero_iteratedDeriv_single (Nat.zero_lt_of_lt hlt_nat) hlt_nat
  have hqw : evalPoly q w = 0 := hle (LinearMap.mem_ker.mpr hpw)
  have hsplit : evalPoly q w = evalPoly (q / p) (evalPoly p w) + evalPoly r w := by
    conv_lhs => rw [← EuclideanDomain.div_add_mod q p, evalPoly_add, mul_comm, evalPoly_mul]
  rw [hqw, hpw, map_zero, zero_add] at hsplit
  have h0 := congrArg (fun u : SmoothTrajectory ℝ ↦ u 0) hsplit
  rw [evalPoly_apply, _root_.zero_apply] at h0
  have hsum : ∑ k ∈ r.support, r.coeff k • iteratedDeriv k w 0 = r.coeff r.natDegree := by
    rw [Finset.sum_eq_single r.natDegree]
    · simp [hjet r.natDegree hlt_nat]
    · intro k hk hkne
      simp [hjet k ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt hlt_nat), hkne]
    · exact fun hnot ↦ False.elim (hnot (Polynomial.natDegree_mem_support_of_ne_zero hrem))
  rw [hsum] at h0
  exact Polynomial.leadingCoeff_ne_zero.mpr hrem h0.symm

/-- Global $C^\infty$ surjectivity: for every nonzero `p : ℝ[X]`, `evalPoly p` is surjective on
`SmoothTrajectory ℝ`. -/
theorem surjective_evalPoly_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    Function.Surjective (evalPoly p : SmoothTrajectory ℝ →ₗ[ℝ] SmoothTrajectory ℝ) := by
  intro f
  by_cases hdeg : p.natDegree = 0
  · set c := p.coeff 0
    have hpC : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc : c ≠ 0 := fun hc0 ↦ hp (by simp [hpC, hc0])
    exact ⟨c⁻¹ • f, by rw [hpC, evalPoly_C, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  · have hn : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
    set n := p.natDegree
    have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    let q := monicNorm p; let A := companionMat n q; let B := companionCLM n q
    let b : Fin n → ℝ := (p.leadingCoeff)⁻¹ • Pi.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1
    let g : ℝ → (Fin n → ℝ) := fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • B) (f s • b)
    have hint_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • B) (f s • b) :=
      ((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).clm_apply
        (f.continuous.smul continuous_const)
    let z : ℝ → (Fin n → ℝ) := fun t ↦ NormedSpace.exp (t • B) (g t)
    have hinv (t : ℝ) (v : Fin n → ℝ) :
        NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) v) = v := by
      rw [← ContinuousLinearMap.exp_add_smul_apply]; simp
    have hcomm (t : ℝ) (v : Fin n → ℝ) :
        NormedSpace.exp (t • B) (B v) = B (NormedSpace.exp (t • B) v) :=
      congrArg (fun C : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) ↦ C v)
        (((Commute.refl B).smul_left t).exp_left.eq)
    have hz_deriv (t : ℝ) : HasDerivAt z (B (z t) + f t • b) t := by
      have hg := intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
        hint_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hint_cont.continuousAt
      simpa only [z, g, mul_apply_eq_comp, hcomm, hinv] using
        (hasDerivAt_exp_smul_const' B t).clm_apply hg
    let F : ℕ → ℝ → (Fin n → ℝ) := fun k t ↦
      (B ^ k) (z t) + ∑ j ∈ Finset.range k, (B ^ (k - 1 - j)) (iteratedDeriv j f t • b)
    have hF0 : F 0 = z := by ext t i; simp [F]
    have hF (k : ℕ) (t : ℝ) : HasDerivAt (F k) (F (k + 1) t) t := by
      have h1 : HasDerivAt (fun s ↦ (B ^ k) (z s))
          ((B ^ (k + 1)) (z t) + (B ^ k) (f t • b)) t := by
        simpa [map_add, pow_succ, mul_apply_eq_comp] using
          (hasDerivAt_const t (B ^ k)).clm_apply (hz_deriv t)
      have h2 : HasDerivAt
          (fun s ↦ ∑ j ∈ Finset.range k, (B ^ (k - 1 - j)) (iteratedDeriv j f s • b))
          (∑ j ∈ Finset.range k, (B ^ (k - 1 - j)) (iteratedDeriv (j + 1) f t • b)) t := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hf_diff : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
          rw [iteratedDeriv_succ]
          exact (f.contDiff.differentiable_iteratedDeriv j
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))).differentiableAt.hasDerivAt
        exact (B ^ (k - 1 - j)).hasFDerivAt.comp_hasDerivAt t (hf_diff.smul_const b)
      convert h1.add h2 using 1
      dsimp [F]; rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.sub_add_eq]
      have hsub_eq : ∑ x ∈ Finset.range k, (B ^ (k - x - 1)) (iteratedDeriv (x + 1) f t • b) =
          ∑ x ∈ Finset.range k, (B ^ (k - 1 - x)) (iteratedDeriv (x + 1) f t • b) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Nat.sub_right_comm]
      rw [hsub_eq, add_assoc, add_comm ((B ^ k) (f t • b))]
    have hz_smooth : ContDiff ℝ ∞ z := by
      simpa [hF0] using TauCeti.contDiff_of_derivative_tower F hF
    let w : SmoothTrajectory ℝ := ⟨fun t ↦ z t ⟨0, hn⟩, (contDiff_pi.mp hz_smooth) ⟨0, hn⟩⟩
    have hw_deriv (k : ℕ) (t : ℝ) : iteratedDeriv k w t = ((A ^ k) *ᵥ z t +
        ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ (iteratedDeriv j f t • b)) ⟨0, hn⟩ := by
      change iteratedDeriv k (fun s ↦ z s ⟨0, hn⟩) t = _
      rw [iteratedDeriv_proj_apply hz_smooth,
        show iteratedDeriv k z t = iteratedDeriv k (F 0) t by rw [hF0],
        iteratedDeriv_eq_of_tower F hF k t]
      dsimp [F, B, A]; simp only [companionCLM_pow_eq]
    have hb_lt {m : ℕ} (hm : m < n - 1) : ((A ^ m) *ᵥ b) ⟨0, hn⟩ = 0 := by
      rw [companionMat_pow_mulVec_apply_lt q b m ⟨0, hn⟩ (by dsimp; omega)]
      simp [b, Fin.ext_iff, Nat.ne_of_lt hm]
    have hw_lt {j : ℕ} (hj : j < n) (t : ℝ) : iteratedDeriv j w t = z t ⟨j, hj⟩ := by
      have hsum0 : ∑ m ∈ Finset.range j,
          ((A ^ (j - 1 - m)) *ᵥ (iteratedDeriv m f t • b)) ⟨0, hn⟩ = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hm_lt : m < j := Finset.mem_range.mp hm
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hb_lt (by omega), mul_zero]
      rw [hw_deriv j t, Pi.add_apply, companionMat_pow_mulVec_apply_lt q (z t) j ⟨0, hn⟩
        (by simpa using hj), Finset.sum_apply, hsum0, add_zero]
      congr 1; exact Fin.ext (by simp)
    refine ⟨w, ?_⟩
    ext t
    have hq_val : evalPoly q w t = (p.leadingCoeff)⁻¹ * f t := by
      rw [evalPoly_monic_eq (monicNorm_monic hp), monicNorm_natDegree hp, hw_deriv n t,
        Pi.add_apply, companionMat_pow_mulVec_top hn q (z t), Finset.sum_apply,
        show Finset.range n = Finset.range ((n - 1) + 1) by rw [Nat.sub_add_cancel hn],
        Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range (n - 1),
          ((A ^ (n - 1 - (j + 1))) *ᵥ (iteratedDeriv (j + 1) f t • b)) ⟨0, hn⟩ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj_lt : j < n - 1 := Finset.mem_range.mp hj
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hb_lt (by omega), mul_zero]
      have hhead : ((A ^ (n - 1 - 0)) *ᵥ (iteratedDeriv 0 f t • b)) ⟨0, hn⟩ =
          (p.leadingCoeff)⁻¹ * f t := by
        rw [Nat.sub_zero, iteratedDeriv_zero, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          companionMat_pow_mulVec_apply_lt q b (n - 1) ⟨0, hn⟩ (by dsimp; omega)]
        simp [b, mul_comm]
      have hsum_w : ∑ j : Fin n, q.coeff j * iteratedDeriv j w t =
          ∑ j : Fin n, q.coeff j * z t j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hw_lt j.isLt t]
      rw [htail, zero_add, hhead, hsum_w]; ring
    rw [evalPoly_eq_leadingCoeff_smul_monicNorm hp w, _root_.smul_apply, smul_eq_mul, hq_val,
      mul_inv_cancel_left₀ hlead]

end ScalarODE

/-! ### Concrete witnesses over `ℝ` -/

section Witnesses
open SmoothTrajectory

/-- Positive surjectivity witness: `evalPoly (X - 1)` is surjective on `SmoothTrajectory ℝ`. -/
theorem surjective_evalPoly_X_sub_one_real :
    Function.Surjective
      (evalPoly (Polynomial.X - 1 : ℝ[X]) : SmoothTrajectory ℝ →ₗ[ℝ] SmoothTrajectory ℝ) :=
  surjective_evalPoly_of_ne_zero (Polynomial.X_sub_C_ne_zero 1)

/-- Positive kernel witness: `expTraj 1` is a nonzero element of `ker (evalPoly (X - 1))`. -/
theorem evalPoly_X_sub_one_expTraj_real :
    evalPoly (Polynomial.X - 1 : ℝ[X]) (expTraj 1) = 0 ∧ expTraj 1 ≠ 0 := by
  refine ⟨?_, fun h0 ↦ ?_⟩
  · ext t; rw [evalPoly_expTraj]; simp
  · have h := congrArg (fun w : SmoothTrajectory ℝ ↦ w 0) h0; simp at h

/-- Kernel separation witness: `ker (evalPoly X)` is not contained in `ker (evalPoly 1)`. -/
theorem not_ker_evalPoly_X_le_one_real :
    ¬ (LinearMap.ker
        (evalPoly (Polynomial.X : ℝ[X]) : SmoothTrajectory ℝ →ₗ[ℝ] SmoothTrajectory ℝ) ≤
      LinearMap.ker (evalPoly (1 : ℝ[X]))) := by
  intro hle
  have hmem : expTraj 0 ∈ LinearMap.ker
      (evalPoly (Polynomial.X : ℝ[X]) : SmoothTrajectory ℝ →ₗ[ℝ] SmoothTrajectory ℝ) := by
    rw [LinearMap.mem_ker]; ext t; rw [evalPoly_expTraj]; simp
  have h1 := congrArg (fun w : SmoothTrajectory ℝ ↦ w 0) (hle hmem); simp at h1

/-- Negative divisibility witness matching `dvd_of_ker_evalPoly_le`: `¬ (X ∣ 1)` in `ℝ[X]`. -/
theorem not_X_dvd_one_real : ¬ ((Polynomial.X : ℝ[X]) ∣ 1) := fun hdvd ↦
  not_ker_evalPoly_X_le_one_real fun w hw ↦ by
    obtain ⟨q, hq⟩ := hdvd
    rw [LinearMap.mem_ker, hq, mul_comm, evalPoly_mul, LinearMap.mem_ker.mp hw, map_zero]

end Witnesses

end PaperLib.ContinuousBehavioral
