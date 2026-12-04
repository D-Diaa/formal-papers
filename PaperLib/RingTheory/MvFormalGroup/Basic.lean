module

public import PaperLib.RingTheory.MvPowerSeries.InverseFunction

/-!
# Multivariate Formal Group Laws

This module develops the foundations of `σ`-dimensional formal group laws over an arbitrary
commutative ring `R`, building directly on the multivariate formal inverse and implicit function
theorems in `PaperLib.RingTheory.MvPowerSeries.InverseFunction`.

A `σ`-dimensional formal group law `F : MvFormalGroup σ R` consists of a family
`F.toSeries : σ → MvPowerSeries (σ ⊕ σ) R` of formal power series `F_i(X, Y)` with vanishing
constant terms, linear part `X_i + Y_i`, and formal associativity `F(F(X, Y), Z) = F(X, F(Y, Z))`.
Over finite index types `σ`, the two-sided unit laws `F(X, 0) = X` and `F(0, X) = X` and the
unique formal inverse series `F.invSeries` (satisfying `F(X, i(X)) = 0`, `F(i(X), X) = 0`,
`J(i) = -1`, and `i ∘ i = X`) follow automatically from the multivariate formal inverse and
implicit function theorems.

## Main declarations

- `MvFormalGroup`: `σ`-dimensional formal group laws over a commutative ring `R`, with
  `MvFormalGroup.evalPair`, `MvFormalGroup.constantCoeff_evalPair`, `MvFormalGroup.evalPair_assoc`,
  `MvFormalGroup.horizontalOriginJacobian_toSeries`, and
  `MvFormalGroup.verticalOriginJacobian_toSeries`.
- `MvFormalGroup.evalPair_zero_right`, `MvFormalGroup.evalPair_zero_left`,
  `MvFormalGroup.evalPair_zero_right'`, `MvFormalGroup.evalPair_zero_left'`: automatic right and
  left unit laws for formal group laws over finite index types.
- `MvFormalGroup.invSeries`, `MvFormalGroup.evalPair_invSeries_right`,
  `MvFormalGroup.evalPair_invSeries_left`, `MvFormalGroup.originJacobian_invSeries`,
  `MvFormalGroup.substComp_invSeries_invSeries`, `MvFormalGroup.existsUnique_invSeries`,
  `MvFormalGroup.evalPair_invSeries_right'`, `MvFormalGroup.evalPair_invSeries_left'`: unique
  two-sided formal inverse series via `MvPowerSeries.implicitSolution`.
- `MvFormalGroup.IsComm`, `MvFormalGroup.evalPair_comm`: commutativity of formal group laws.
- `MvFormalGroup.map`, `MvFormalGroup.map_id`, `MvFormalGroup.map_comp`,
  `MvFormalGroup.map_evalPair`, `MvFormalGroup.map_invSeries`, `MvFormalGroup.IsComm.map`:
  functorial base change along ring homomorphisms.
- `MvFormalGroup.additive`, `MvFormalGroup.multiplicative`, `MvFormalGroup.twistQuad`,
  `MvFormalGroup.affineTwo`, `MvFormalGroup.not_isComm_affineTwo`: canonical commutative and
  noncommutative examples of multivariate formal group laws.
-/

public section

open MvPowerSeries

/-! ### Definition of multivariate formal group laws -/

/-- A `σ`-dimensional **formal group law** over a commutative ring `R`, given by a family
`toSeries : σ → MvPowerSeries (σ ⊕ σ) R` of formal power series `F_i(X, Y)` with vanishing constant
terms, linear part `X_i + Y_i`, and formal associativity `F(F(X, Y), Z) = F(X, F(Y, Z))`. -/
@[ext]
structure MvFormalGroup (σ R : Type*) [CommRing R] [DecidableEq σ] where
  /-- The underlying family of power series `F_i(X, Y)` indexed by `i : σ`. -/
  toSeries : σ → MvPowerSeries (σ ⊕ σ) R
  /-- Each component `F_i(X, Y)` has zero constant coefficient. -/
  zero_constantCoeff : ∀ i, MvPowerSeries.constantCoeff (toSeries i) = 0
  /-- The coefficient of `X_j` in `F_i(X, Y)` is the Kronecker delta `δ_{ij}`. -/
  lin_coeff_left : ∀ i j,
    MvPowerSeries.coeff (Finsupp.single (Sum.inl j) 1) (toSeries i) = if i = j then 1 else 0
  /-- The coefficient of `Y_j` in `F_i(X, Y)` is the Kronecker delta `δ_{ij}`. -/
  lin_coeff_right : ∀ i j,
    MvPowerSeries.coeff (Finsupp.single (Sum.inr j) 1) (toSeries i) = if i = j then 1 else 0
  /-- Formal associativity `F(F(X, Y), Z) = F(X, F(Y, Z))` in `MvPowerSeries ((σ ⊕ σ) ⊕ σ) R`. -/
  assoc :
    MvPowerSeries.substComp toSeries
        (Sum.elim
          (MvPowerSeries.substComp toSeries
            (Sum.elim (fun i ↦ X (Sum.inl (Sum.inl i))) (fun i ↦ X (Sum.inl (Sum.inr i)))))
          (fun i ↦ X (Sum.inr i))) =
      MvPowerSeries.substComp toSeries
        (Sum.elim (fun i ↦ X (Sum.inl (Sum.inl i)))
          (MvPowerSeries.substComp toSeries
            (Sum.elim (fun i ↦ X (Sum.inl (Sum.inr i))) (fun i ↦ X (Sum.inr i)))))

namespace MvFormalGroup

/-! ### Pair evaluation, associativity, and origin Jacobians -/

section BasicAPI

variable {σ τ υ R : Type*} [CommRing R] [DecidableEq σ]

/-- Evaluate a formal group law `F` on a pair of power series families `(f, g)` by formal
substitution: `(F.evalPair f g) i = subst (Sum.elim f g) (F.toSeries i)`. -/
noncomputable def evalPair (F : MvFormalGroup σ R) (f g : σ → MvPowerSeries τ R) :
    σ → MvPowerSeries τ R :=
  MvPowerSeries.substComp F.toSeries (Sum.elim f g)

/-- Definitional formula for `MvFormalGroup.evalPair`. -/
theorem evalPair_def (F : MvFormalGroup σ R) (f g : σ → MvPowerSeries τ R) :
    F.evalPair f g = MvPowerSeries.substComp F.toSeries (Sum.elim f g) := by rfl

/-- Componentwise evaluation formula for `MvFormalGroup.evalPair`. -/
@[simp, grind =] theorem evalPair_apply (F : MvFormalGroup σ R) (f g : σ → MvPowerSeries τ R)
    (i : σ) : F.evalPair f g i = MvPowerSeries.subst (Sum.elim f g) (F.toSeries i) := by
  rw [evalPair_def, substComp_apply]

/-- Evaluating `F` at the canonical variables `(X ∘ Sum.inl, X ∘ Sum.inr)` recovers `F.toSeries`. -/
@[simp] theorem evalPair_X_inl_X_inr (F : MvFormalGroup σ R) :
    F.evalPair (fun i ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R)) (fun i ↦ X (Sum.inr i)) =
      F.toSeries := by
  have hsum : Sum.elim (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R))
      (fun i ↦ X (Sum.inr i)) = X := funext fun s ↦ by rcases s with i | i <;> rfl
  rw [evalPair_def, hsum, substComp_X_right]

/-- Evaluating `F` on constant-free families over finite `σ` yields a constant-free family. -/
theorem constantCoeff_evalPair [Finite σ] (F : MvFormalGroup σ R)
    {f g : σ → MvPowerSeries τ R} (hf : ∀ i, constantCoeff (f i) = 0)
    (hg : ∀ i, constantCoeff (g i) = 0) (i : σ) :
    constantCoeff (F.evalPair f g i) = 0 := by
  have hfg : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim f g s) = 0 := by rintro (j | j) <;> simp [hf, hg]
  rw [evalPair_def, constantCoeff_substComp F.toSeries hfg, F.zero_constantCoeff]

/-- Composition distributes over `evalPair`:
`(F.evalPair f g) ∘_subst h = F.evalPair (f ∘ h) (g ∘ h)`. -/
theorem substComp_evalPair [Finite σ] [Finite τ] (F : MvFormalGroup σ R)
    {f g : σ → MvPowerSeries τ R} {h : τ → MvPowerSeries υ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0)
    (hh : ∀ j, constantCoeff (h j) = 0) :
    substComp (F.evalPair f g) h = F.evalPair (substComp f h) (substComp g h) := by
  have hfg : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim f g s) = 0 := by rintro (j | j) <;> simp [hf, hg]
  rw [evalPair_def, substComp_assoc F.toSeries hfg hh, evalPair_def]
  congr 1; funext s; rcases s with j | j <;> simp [substComp_apply]

/-- General formal associativity `F(F(f, g), h) = F(f, F(g, h))` for constant-free families over
finite `σ`. -/
theorem evalPair_assoc [Finite σ] (F : MvFormalGroup σ R) {f g h : σ → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0)
    (hh : ∀ i, constantCoeff (h i) = 0) :
    F.evalPair (F.evalPair f g) h = F.evalPair f (F.evalPair g h) := by
  let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inl i))
  let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inr i))
  let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inr i)
  let Φ : (σ ⊕ σ) ⊕ σ → MvPowerSeries τ R := Sum.elim (Sum.elim f g) h
  have hΦ₀ : ∀ s, constantCoeff (Φ s) = 0 := by rintro ((i | i) | i) <;> simp [Φ, hf, hg, hh]
  have hΦs : HasSubst Φ := hasSubst_of_constantCoeff_zero hΦ₀
  have hx₀ : ∀ i, constantCoeff (x i) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ i, constantCoeff (y i) = 0 := fun _ ↦ constantCoeff_X _
  have hz₀ : ∀ i, constantCoeff (z i) = 0 := fun _ ↦ constantCoeff_X _
  have hxf : substComp x Φ = f := funext fun i ↦ by simp [x, Φ, substComp_apply, subst_X hΦs]
  have hyg : substComp y Φ = g := funext fun i ↦ by simp [y, Φ, substComp_apply, subst_X hΦs]
  have hzh : substComp z Φ = h := funext fun i ↦ by simp [z, Φ, substComp_apply, subst_X hΦs]
  have hlhs : substComp (F.evalPair (F.evalPair x y) z) Φ = F.evalPair (F.evalPair f g) h := by
    rw [F.substComp_evalPair (F.constantCoeff_evalPair hx₀ hy₀) hz₀ hΦ₀,
      F.substComp_evalPair hx₀ hy₀ hΦ₀, hxf, hyg, hzh]
  have hrhs : substComp (F.evalPair x (F.evalPair y z)) Φ = F.evalPair f (F.evalPair g h) := by
    rw [F.substComp_evalPair hx₀ (F.constantCoeff_evalPair hy₀ hz₀) hΦ₀,
      F.substComp_evalPair hy₀ hz₀ hΦ₀, hxf, hyg, hzh]
  rw [← hlhs, ← hrhs]
  exact congrArg (fun u ↦ substComp u Φ) F.assoc

/-- The horizontal origin Jacobian matrix `J_X(F)` of any formal group law `F` is `1`. -/
@[simp] theorem horizontalOriginJacobian_toSeries (F : MvFormalGroup σ R) :
    horizontalOriginJacobian F.toSeries = 1 := by
  ext i j; rw [horizontalOriginJacobian_eq_coeff_single, F.lin_coeff_left, Matrix.one_apply]

/-- The vertical origin Jacobian matrix `J_Y(F)` of any formal group law `F` is `1`. -/
@[simp] theorem verticalOriginJacobian_toSeries (F : MvFormalGroup σ R) :
    verticalOriginJacobian F.toSeries = 1 := by
  ext i j; rw [verticalOriginJacobian_eq_coeff_single, F.lin_coeff_right, Matrix.one_apply]

/-- Evaluating `F` at `(0, 0)` vanishes identically. -/
@[simp] theorem evalPair_zero_zero (F : MvFormalGroup σ R) :
    F.evalPair (0 : σ → MvPowerSeries τ R) 0 = 0 := by
  funext i
  have hsum : Sum.elim (0 : σ → MvPowerSeries τ R) (0 : σ → MvPowerSeries τ R) = 0 :=
    funext fun s ↦ by rcases s with j | j <;> rfl
  rw [evalPair_apply, hsum, subst_zero_of_constantCoeff_zero (F.zero_constantCoeff i)]; rfl

/-- Origin Jacobian chain rule for `F.evalPair f g`: `J(F(f, g)) = J(f) + J(g)` for constant-free
families over finite `σ`. -/
theorem originJacobian_evalPair [Finite σ] (F : MvFormalGroup σ R)
    {f g : σ → MvPowerSeries τ R} (hf : ∀ i, constantCoeff (f i) = 0)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    originJacobian (F.evalPair f g) = originJacobian f + originJacobian g := by
  cases nonempty_fintype σ
  have hfg : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim f g s) = 0 := by rintro (j | j) <;> simp [hf, hg]
  rw [evalPair_def, originJacobian_substComp F.toSeries hfg]
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply]
  have hL : ∑ j : σ, originJacobian F.toSeries i (Sum.inl j) *
      originJacobian (Sum.elim f g) (Sum.inl j) k = originJacobian f i k := by
    rw [Finset.sum_eq_single i]
    · rw [originJacobian_eq_coeff_single, F.lin_coeff_left, ite_eq_left rfl, one_mul,
        originJacobian_apply, Sum.elim_inl, originJacobian_apply]
    · intro j _ hji
      rw [originJacobian_eq_coeff_single, F.lin_coeff_left, ite_eq_right (Ne.symm hji), zero_mul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hR : ∑ j : σ, originJacobian F.toSeries i (Sum.inr j) *
      originJacobian (Sum.elim f g) (Sum.inr j) k = originJacobian g i k := by
    rw [Finset.sum_eq_single i]
    · rw [originJacobian_eq_coeff_single, F.lin_coeff_right, ite_eq_left rfl, one_mul,
        originJacobian_apply, Sum.elim_inr, originJacobian_apply]
    · intro j _ hji
      rw [originJacobian_eq_coeff_single, F.lin_coeff_right, ite_eq_right (Ne.symm hji), zero_mul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hL, hR]

end BasicAPI

/-! ### Automatic unit laws and unique formal inverse -/

private lemma substComp_zero_left {σ τ R : Type*} [CommRing R] [Finite σ]
    {f : σ → MvPowerSeries τ R} (hf : ∀ i, constantCoeff (f i) = 0) :
    substComp (0 : σ → MvPowerSeries σ R) f = 0 := funext fun _ ↦ by
  rw [substComp_apply, Pi.zero_apply, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hf),
    map_zero, Pi.zero_apply]

section UnitLaws

variable {σ τ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]

/-- **Automatic right unit law** `F(X, 0) = X` for a formal group law over finite `σ`. -/
@[simp] theorem evalPair_zero_right (F : MvFormalGroup σ R) :
    F.evalPair (X : σ → MvPowerSeries σ R) 0 = X := by
  cases nonempty_fintype σ
  set u : σ → MvPowerSeries σ R := F.evalPair X 0
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have h0₀ : ∀ i, constantCoeff ((0 : σ → MvPowerSeries σ R) i) = 0 := fun _ ↦ map_zero _
  have hu₀ : ∀ i, constantCoeff (u i) = 0 := F.constantCoeff_evalPair hX₀ h0₀
  have hJu : originJacobian u = 1 := by
    rw [F.originJacobian_evalPair hX₀ h0₀, originJacobian_X, originJacobian_zero, add_zero]
  have hdet : IsUnit (originJacobian u).det := by rw [hJu, Matrix.det_one]; exact isUnit_one
  have hidem : substComp u u = u := by
    calc
      substComp u u = F.evalPair (substComp X u) (substComp 0 u) :=
        F.substComp_evalPair hX₀ h0₀ hu₀
      _ = F.evalPair u 0 := by rw [X_substComp hu₀, substComp_zero_left hu₀]
      _ = F.evalPair X (F.evalPair 0 0) := F.evalPair_assoc hX₀ h0₀ h0₀
      _ = u := by rw [F.evalPair_zero_zero]
  calc
    u = substComp X u := (X_substComp hu₀).symm
    _ = substComp (substComp (formalCoordInv u) u) u := by
      rw [substComp_formalCoordInv_left hu₀ hdet]
    _ = substComp (formalCoordInv u) (substComp u u) := substComp_assoc _ hu₀ hu₀
    _ = substComp (formalCoordInv u) u := by rw [hidem]
    _ = X := substComp_formalCoordInv_left hu₀ hdet

/-- **Automatic left unit law** `F(0, X) = X` for a formal group law over finite `σ`. -/
@[simp] theorem evalPair_zero_left (F : MvFormalGroup σ R) :
    F.evalPair 0 (X : σ → MvPowerSeries σ R) = X := by
  cases nonempty_fintype σ
  set v : σ → MvPowerSeries σ R := F.evalPair 0 X
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have h0₀ : ∀ i, constantCoeff ((0 : σ → MvPowerSeries σ R) i) = 0 := fun _ ↦ map_zero _
  have hv₀ : ∀ i, constantCoeff (v i) = 0 := F.constantCoeff_evalPair h0₀ hX₀
  have hJv : originJacobian v = 1 := by
    rw [F.originJacobian_evalPair h0₀ hX₀, originJacobian_zero, originJacobian_X, zero_add]
  have hdet : IsUnit (originJacobian v).det := by rw [hJv, Matrix.det_one]; exact isUnit_one
  have hidem : substComp v v = v := by
    calc
      substComp v v = F.evalPair (substComp 0 v) (substComp X v) :=
        F.substComp_evalPair h0₀ hX₀ hv₀
      _ = F.evalPair 0 v := by rw [X_substComp hv₀, substComp_zero_left hv₀]
      _ = F.evalPair (F.evalPair 0 0) X := (F.evalPair_assoc h0₀ h0₀ hX₀).symm
      _ = v := by rw [F.evalPair_zero_zero]
  calc
    v = substComp X v := (X_substComp hv₀).symm
    _ = substComp (substComp (formalCoordInv v) v) v := by
      rw [substComp_formalCoordInv_left hv₀ hdet]
    _ = substComp (formalCoordInv v) (substComp v v) := substComp_assoc _ hv₀ hv₀
    _ = substComp (formalCoordInv v) v := by rw [hidem]
    _ = X := substComp_formalCoordInv_left hv₀ hdet

/-- General right unit law `F(f, 0) = f` for any constant-free family `f`. -/
theorem evalPair_zero_right' (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) : F.evalPair f 0 = f := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have h0₀ : ∀ i, constantCoeff ((0 : σ → MvPowerSeries σ R) i) = 0 := fun _ ↦ map_zero _
  calc
    F.evalPair f 0 = F.evalPair (substComp X f) (substComp 0 f) := by
      rw [X_substComp hf, substComp_zero_left hf]
    _ = substComp (F.evalPair X 0) f := (F.substComp_evalPair hX₀ h0₀ hf).symm
    _ = f := by rw [F.evalPair_zero_right, X_substComp hf]

/-- General left unit law `F(0, f) = f` for any constant-free family `f`. -/
theorem evalPair_zero_left' (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) : F.evalPair 0 f = f := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have h0₀ : ∀ i, constantCoeff ((0 : σ → MvPowerSeries σ R) i) = 0 := fun _ ↦ map_zero _
  calc
    F.evalPair 0 f = F.evalPair (substComp 0 f) (substComp X f) := by
      rw [X_substComp hf, substComp_zero_left hf]
    _ = substComp (F.evalPair 0 X) f := (F.substComp_evalPair h0₀ hX₀ hf).symm
    _ = f := by rw [F.evalPair_zero_left, X_substComp hf]

end UnitLaws

section FormalInverse

variable {σ τ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The **formal inverse series** `i_F : σ → MvPowerSeries σ R` of a formal group law `F`, defined
as the unique implicit solution `MvPowerSeries.implicitSolution F.toSeries` to `F(X, Y) = 0`. -/
noncomputable def invSeries (F : MvFormalGroup σ R) : σ → MvPowerSeries σ R :=
  MvPowerSeries.implicitSolution F.toSeries

/-- Definitional formula for `MvFormalGroup.invSeries`. -/
theorem invSeries_def (F : MvFormalGroup σ R) :
    F.invSeries = MvPowerSeries.implicitSolution F.toSeries := by rfl

/-- Every component of `F.invSeries` has zero constant coefficient. -/
@[simp] theorem constantCoeff_invSeries (F : MvFormalGroup σ R) (i : σ) :
    constantCoeff (F.invSeries i) = 0 := by
  have hdet : IsUnit (verticalOriginJacobian F.toSeries).det := by
    rw [F.verticalOriginJacobian_toSeries, Matrix.det_one]; exact isUnit_one
  exact constantCoeff_implicitSolution F.zero_constantCoeff hdet i

/-- Right inverse identity `F(X, i_F(X)) = 0`. -/
@[simp] theorem evalPair_invSeries_right (F : MvFormalGroup σ R) :
    F.evalPair X F.invSeries = 0 := by
  have hdet : IsUnit (verticalOriginJacobian F.toSeries).det := by
    rw [F.verticalOriginJacobian_toSeries, Matrix.det_one]; exact isUnit_one
  funext i
  rw [evalPair_apply, invSeries_def, Pi.zero_apply]
  exact subst_sumElim_implicitSolution F.zero_constantCoeff hdet i

/-- General right inverse identity `F(f, i_F ∘ f) = 0` for any constant-free family `f`. -/
theorem evalPair_invSeries_right' (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) :
    F.evalPair f (substComp F.invSeries f) = 0 := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  calc
    F.evalPair f (substComp F.invSeries f) =
        F.evalPair (substComp X f) (substComp F.invSeries f) := by rw [X_substComp hf]
    _ = substComp (F.evalPair X F.invSeries) f :=
      (F.substComp_evalPair hX₀ F.constantCoeff_invSeries hf).symm
    _ = substComp 0 f := by rw [F.evalPair_invSeries_right]
    _ = 0 := substComp_zero_left hf

/-- Left inverse identity `F(i_F(X), X) = 0`. -/
@[simp] theorem evalPair_invSeries_left (F : MvFormalGroup σ R) :
    F.evalPair F.invSeries X = 0 := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have hi₀ : ∀ i, constantCoeff (F.invSeries i) = 0 := F.constantCoeff_invSeries
  have hii₀ : ∀ i, constantCoeff (substComp F.invSeries F.invSeries i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp F.invSeries hi₀, hi₀]
  have hleft_eq : F.evalPair F.invSeries X =
      F.evalPair (F.evalPair F.invSeries X)
        (F.evalPair F.invSeries (substComp F.invSeries F.invSeries)) := by
    rw [F.evalPair_invSeries_right' hi₀,
      F.evalPair_zero_right' (F.constantCoeff_evalPair hi₀ hX₀)]
  calc
    F.evalPair F.invSeries X =
        F.evalPair (F.evalPair F.invSeries X)
          (F.evalPair F.invSeries (substComp F.invSeries F.invSeries)) := hleft_eq
    _ = F.evalPair F.invSeries
          (F.evalPair X (F.evalPair F.invSeries (substComp F.invSeries F.invSeries))) :=
      F.evalPair_assoc hi₀ hX₀ (F.constantCoeff_evalPair hi₀ hii₀)
    _ = F.evalPair F.invSeries
          (F.evalPair (F.evalPair X F.invSeries) (substComp F.invSeries F.invSeries)) := by
      rw [← F.evalPair_assoc hX₀ hi₀ hii₀]
    _ = F.evalPair F.invSeries (substComp F.invSeries F.invSeries) := by
      rw [F.evalPair_invSeries_right, F.evalPair_zero_left' hii₀]
    _ = 0 := F.evalPair_invSeries_right' hi₀

/-- General left inverse identity `F(i_F ∘ f, f) = 0` for any constant-free family `f`. -/
theorem evalPair_invSeries_left' (F : MvFormalGroup σ R) {f : σ → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) :
    F.evalPair (substComp F.invSeries f) f = 0 := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  calc
    F.evalPair (substComp F.invSeries f) f =
        F.evalPair (substComp F.invSeries f) (substComp X f) := by rw [X_substComp hf]
    _ = substComp (F.evalPair F.invSeries X) f :=
      (F.substComp_evalPair F.constantCoeff_invSeries hX₀ hf).symm
    _ = substComp 0 f := by rw [F.evalPair_invSeries_left]
    _ = 0 := substComp_zero_left hf

/-- The origin Jacobian matrix of the formal inverse series `F.invSeries` is `-1`. -/
@[simp] theorem originJacobian_invSeries (F : MvFormalGroup σ R) :
    originJacobian F.invSeries = -1 := by
  have hdet : IsUnit (verticalOriginJacobian F.toSeries).det := by
    rw [F.verticalOriginJacobian_toSeries, Matrix.det_one]; exact isUnit_one
  rw [invSeries_def, originJacobian_implicitSolution F.zero_constantCoeff hdet,
    F.verticalOriginJacobian_toSeries, F.horizontalOriginJacobian_toSeries, inv_one,
    Matrix.mul_one]

/-- The formal inverse series is an involution under formal composition: `i_F ∘_subst i_F = X`. -/
@[simp] theorem substComp_invSeries_invSeries (F : MvFormalGroup σ R) :
    substComp F.invSeries F.invSeries = X := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have hi₀ : ∀ i, constantCoeff (F.invSeries i) = 0 := F.constantCoeff_invSeries
  have hii₀ : ∀ i, constantCoeff (substComp F.invSeries F.invSeries i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp F.invSeries hi₀, hi₀]
  calc
    substComp F.invSeries F.invSeries =
        F.evalPair 0 (substComp F.invSeries F.invSeries) := (F.evalPair_zero_left' hii₀).symm
    _ = F.evalPair (F.evalPair X F.invSeries) (substComp F.invSeries F.invSeries) := by
      rw [F.evalPair_invSeries_right]
    _ = F.evalPair X (F.evalPair F.invSeries (substComp F.invSeries F.invSeries)) :=
      F.evalPair_assoc hX₀ hi₀ hii₀
    _ = F.evalPair X 0 := by rw [F.evalPair_invSeries_right' hi₀]
    _ = X := F.evalPair_zero_right

/-- Any constant-free right inverse `g` satisfying `F(X, g) = 0` equals `F.invSeries`. -/
theorem eq_invSeries_of_evalPair_right (F : MvFormalGroup σ R) {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hFg : F.evalPair X g = 0) : g = F.invSeries := by
  have hdet : IsUnit (verticalOriginJacobian F.toSeries).det := by
    rw [F.verticalOriginJacobian_toSeries, Matrix.det_one]; exact isUnit_one
  refine eq_implicitSolution_of_subst_sumElim_eq_zero F.zero_constantCoeff hdet hg fun i ↦ ?_
  simpa [evalPair_apply] using congrFun hFg i

/-- Any constant-free left inverse `g` satisfying `F(g, X) = 0` equals `F.invSeries`. -/
theorem eq_invSeries_of_evalPair_left (F : MvFormalGroup σ R) {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hFg : F.evalPair g X = 0) : g = F.invSeries := by
  have hX₀ : ∀ i, constantCoeff (X i : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have hi₀ : ∀ i, constantCoeff (F.invSeries i) = 0 := F.constantCoeff_invSeries
  calc
    g = F.evalPair g 0 := (F.evalPair_zero_right' hg).symm
    _ = F.evalPair g (F.evalPair X F.invSeries) := by rw [F.evalPair_invSeries_right]
    _ = F.evalPair (F.evalPair g X) F.invSeries := (F.evalPair_assoc hg hX₀ hi₀).symm
    _ = F.evalPair 0 F.invSeries := by rw [hFg]
    _ = F.invSeries := F.evalPair_zero_left' hi₀

end FormalInverse

/-- **Uniqueness of the formal inverse**: over finite `σ`, there exists a unique constant-free
family `g` satisfying `F(X, g) = 0` and `F(g, X) = 0`. -/
theorem existsUnique_invSeries {σ R : Type*} [CommRing R] [Finite σ] [DecidableEq σ]
    (F : MvFormalGroup σ R) :
    ∃! g : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (g i) = 0) ∧ F.evalPair X g = 0 ∧ F.evalPair g X = 0 := by
  cases nonempty_fintype σ
  refine ⟨F.invSeries, ⟨F.constantCoeff_invSeries, F.evalPair_invSeries_right,
    F.evalPair_invSeries_left⟩, ?_⟩
  rintro g ⟨hg, hright, -⟩
  exact F.eq_invSeries_of_evalPair_right hg hright

/-! ### Commutativity and functorial base change -/

section CommAndMap

variable {σ τ R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [DecidableEq σ]

/-- A formal group law `F` is **commutative** if `F(Y, X) = F(X, Y)`. -/
class IsComm (F : MvFormalGroup σ R) : Prop where
  /-- Commutativity identity `F(Y, X) = F(X, Y)` in `MvPowerSeries (σ ⊕ σ) R`. -/
  comm : F.evalPair (fun i ↦ X (Sum.inr i)) (fun i ↦ X (Sum.inl i)) = F.toSeries

/-- For a commutative formal group law `F` over finite `σ`, `F.evalPair g f = F.evalPair f g` for
all constant-free families `f` and `g`. -/
theorem evalPair_comm [Finite σ] (F : MvFormalGroup σ R) [F.IsComm]
    {f g : σ → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0) :
    F.evalPair g f = F.evalPair f g := by
  let x : σ → MvPowerSeries (σ ⊕ σ) R := fun i ↦ X (Sum.inl i)
  let y : σ → MvPowerSeries (σ ⊕ σ) R := fun i ↦ X (Sum.inr i)
  have hx₀ : ∀ i, constantCoeff (x i) = 0 := fun _ ↦ constantCoeff_X _
  have hy₀ : ∀ i, constantCoeff (y i) = 0 := fun _ ↦ constantCoeff_X _
  have hfg₀ : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim f g s) = 0 := by rintro (i | i) <;> simp [hf, hg]
  have hfgs : HasSubst (Sum.elim f g) := hasSubst_of_constantCoeff_zero hfg₀
  have hxf : substComp x (Sum.elim f g) = f := funext fun i ↦ by
    simp [x, substComp_apply, subst_X hfgs]
  have hyg : substComp y (Sum.elim f g) = g := funext fun i ↦ by
    simp [y, substComp_apply, subst_X hfgs]
  calc
    F.evalPair g f = F.evalPair (substComp y (Sum.elim f g)) (substComp x (Sum.elim f g)) := by
      rw [hxf, hyg]
    _ = substComp (F.evalPair y x) (Sum.elim f g) := (F.substComp_evalPair hy₀ hx₀ hfg₀).symm
    _ = substComp F.toSeries (Sum.elim f g) := by rw [IsComm.comm (F := F)]
    _ = F.evalPair f g := rfl

private lemma hasSubst_X_comp_injective {α β γ : Type*} [CommRing α] {e : β → γ}
    (he : Function.Injective e) :
    HasSubst (fun i : β ↦ (X (e i) : MvPowerSeries γ α)) where
  const_coeff _ := by simp [IsNilpotent.zero]
  coeff_zero d := by
    classical
    refine Set.Finite.subset (d.support.preimage e he.injOn).finite_toSet fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, coeff_X] at hi
    have hd : d = Finsupp.single (e i) 1 := by by_contra hne; exact hi (ite_eq_right hne)
    simp only [Finset.mem_coe, Finset.mem_preimage, Finsupp.mem_support_iff, hd,
      Finsupp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true]

/-- Base change `F.map φ : MvFormalGroup σ S` of a formal group law `F` over finite `σ` along a
ring homomorphism `φ : R →+* S`, obtained by applying `MvPowerSeries.map φ` componentwise. -/
noncomputable def map [Finite σ] (φ : R →+* S) (F : MvFormalGroup σ R) : MvFormalGroup σ S where
  toSeries i := MvPowerSeries.map φ (F.toSeries i)
  zero_constantCoeff i := by rw [constantCoeff_map, F.zero_constantCoeff, map_zero]
  lin_coeff_left i j := by rw [coeff_map, F.lin_coeff_left]; split_ifs <;> simp
  lin_coeff_right i j := by rw [coeff_map, F.lin_coeff_right]; split_ifs <;> simp
  assoc := by
    let xR : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inl i))
    let yR : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inr i))
    let zR : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inr i)
    have hxyR : HasSubst (Sum.elim xR yR) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [xR, yR])
    have hyzR : HasSubst (Sum.elim yR zR) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [yR, zR])
    have hL : HasSubst (Sum.elim (substComp F.toSeries (Sum.elim xR yR)) zR) :=
      hasSubst_of_constantCoeff_zero fun s ↦ by
        rcases s with j | j
        · rw [Sum.elim_inl,
            constantCoeff_substComp F.toSeries (by rintro (k | k) <;> simp [xR, yR]),
            F.zero_constantCoeff]
        · exact constantCoeff_X _
    have hR : HasSubst (Sum.elim xR (substComp F.toSeries (Sum.elim yR zR))) :=
      hasSubst_of_constantCoeff_zero fun s ↦ by
        rcases s with j | j
        · exact constantCoeff_X _
        · rw [Sum.elim_inr,
            constantCoeff_substComp F.toSeries (by rintro (k | k) <;> simp [yR, zR]),
            F.zero_constantCoeff]
    funext i
    have hassoc := congrArg (MvPowerSeries.map φ) (congrFun F.assoc i)
    simp only [substComp_apply] at hassoc ⊢
    rw [map_subst hL, map_subst hR] at hassoc
    convert hassoc using 2
    · funext s; rcases s with j | j
      · simp only [Sum.elim_inl, substComp_apply, map_subst hxyR]
        congr 1; funext t; rcases t with k | k <;> simp [xR, yR]
      · simp [zR]
    · funext s; rcases s with j | j
      · simp [xR]
      · simp only [Sum.elim_inr, substComp_apply, map_subst hyzR]
        congr 1; funext t; rcases t with k | k <;> simp [yR, zR]

/-- Underlying series of `F.map φ` at component `i`. -/
@[simp, grind =] theorem map_toSeries [Finite σ] (φ : R →+* S) (F : MvFormalGroup σ R) (i : σ) :
    (F.map φ).toSeries i = MvPowerSeries.map φ (F.toSeries i) := by rfl

/-- Base change along the identity ring homomorphism is the identity. -/
@[simp] theorem map_id [Finite σ] (F : MvFormalGroup σ R) : F.map (RingHom.id R) = F := by
  ext i d; simp

/-- Base change is functorial with respect to ring homomorphism composition. -/
@[simp] theorem map_comp [Finite σ] (ψ : S →+* T) (φ : R →+* S) (F : MvFormalGroup σ R) :
    (F.map φ).map ψ = F.map (ψ.comp φ) := by
  ext i d; simp

/-- Applying `MvPowerSeries.map φ` commutes with `F.evalPair` on constant-free families. -/
theorem map_evalPair [Finite σ] (φ : R →+* S) (F : MvFormalGroup σ R)
    {f g : σ → MvPowerSeries τ R} (hf : ∀ i, constantCoeff (f i) = 0)
    (hg : ∀ i, constantCoeff (g i) = 0) (i : σ) :
    MvPowerSeries.map φ (F.evalPair f g i) =
      (F.map φ).evalPair (fun j ↦ MvPowerSeries.map φ (f j))
        (fun j ↦ MvPowerSeries.map φ (g j)) i := by
  have hfg : HasSubst (Sum.elim f g) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hf, hg])
  rw [evalPair_apply, map_subst hfg, evalPair_apply, map_toSeries]
  congr 1; funext s; rcases s with j | j <;> rfl

/-- Base change commutes with the formal inverse series:
`(F.map φ).invSeries i = MvPowerSeries.map φ (F.invSeries i)`. -/
@[simp] theorem map_invSeries [Fintype σ] (φ : R →+* S) (F : MvFormalGroup σ R) (i : σ) :
    (F.map φ).invSeries i = MvPowerSeries.map φ (F.invSeries i) := by
  have hinv_eq : (fun j ↦ MvPowerSeries.map φ (F.invSeries j)) = (F.map φ).invSeries := by
    refine (F.map φ).eq_invSeries_of_evalPair_right
      (fun j ↦ by rw [constantCoeff_map, F.constantCoeff_invSeries, map_zero]) ?_
    funext j
    have hX₀ : ∀ k, constantCoeff (X k : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
    have hmap := F.map_evalPair φ hX₀ F.constantCoeff_invSeries j
    have hXmap : (fun k : σ ↦ MvPowerSeries.map φ (X k : MvPowerSeries σ R)) = X :=
      funext fun k ↦ map_X φ k
    rw [hXmap, congrFun F.evalPair_invSeries_right j, Pi.zero_apply, map_zero] at hmap
    exact hmap.symm
  exact (congrFun hinv_eq i).symm

/-- Base change preserves commutativity of formal group laws. -/
instance IsComm.map [Finite σ] (φ : R →+* S) (F : MvFormalGroup σ R) [F.IsComm] :
    (F.map φ).IsComm where
  comm := by
    have hcomm := IsComm.comm (F := F)
    funext i
    have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hmap := F.map_evalPair φ hy₀ hx₀ i
    rw [congrFun hcomm i] at hmap
    simpa [map_X] using hmap.symm

end CommAndMap

/-! ### Canonical commutative and noncommutative examples -/

section ExampleHelpers

variable {R : Type*} [CommRing R]

private lemma coeff_single_X_mul_X {ι : Type*} (p q r : ι) :
    coeff (Finsupp.single r 1) ((X p : MvPowerSeries ι R) * X q) = 0 := by
  have hp : ((1 : ℕ) : ℕ∞) ≤ (X p : MvPowerSeries ι R).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X p)
  have hq : ((1 : ℕ) : ℕ∞) ≤ (X q : MvPowerSeries ι R).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X q)
  exact coeff_of_lt_order (lt_of_lt_of_le (by norm_num) ((add_le_add hp hq).trans le_order_mul))

private lemma hasSubst_assoc_left {α : Type*} [Finite α]
    {F0 : α → MvPowerSeries (α ⊕ α) R} (hF0 : ∀ i, constantCoeff (F0 i) = 0) :
    HasSubst (Sum.elim (substComp F0 (Sum.elim
        (fun i : α ↦ (X (Sum.inl (Sum.inl i)) : MvPowerSeries ((α ⊕ α) ⊕ α) R))
        (fun i ↦ X (Sum.inl (Sum.inr i)))))
      (fun i ↦ X (Sum.inr i))) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by
    rcases s with j | j
    · rw [Sum.elim_inl, constantCoeff_substComp F0 (by rintro (k | k) <;> simp), hF0]
    · exact constantCoeff_X _

private lemma hasSubst_assoc_right {α : Type*} [Finite α]
    {F0 : α → MvPowerSeries (α ⊕ α) R} (hF0 : ∀ i, constantCoeff (F0 i) = 0) :
    HasSubst (Sum.elim (fun i : α ↦ (X (Sum.inl (Sum.inl i)) : MvPowerSeries ((α ⊕ α) ⊕ α) R))
      (substComp F0 (Sum.elim (fun i ↦ X (Sum.inl (Sum.inr i))) (fun i ↦ X (Sum.inr i))))) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by
    rcases s with j | j
    · exact constantCoeff_X _
    · rw [Sum.elim_inr, constantCoeff_substComp F0 (by rintro (k | k) <;> simp), hF0]

private lemma hasSubst_xy {α : Type*} [Finite α] :
    HasSubst (Sum.elim
      (fun i : α ↦ (X (Sum.inl (Sum.inl i)) : MvPowerSeries ((α ⊕ α) ⊕ α) R))
      (fun i ↦ X (Sum.inl (Sum.inr i)))) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

private lemma hasSubst_yz {α : Type*} [Finite α] :
    HasSubst (Sum.elim
      (fun i : α ↦ (X (Sum.inl (Sum.inr i)) : MvPowerSeries ((α ⊕ α) ⊕ α) R))
      (fun i ↦ X (Sum.inr i))) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

end ExampleHelpers

/-- The `σ`-dimensional **additive formal group law** `G_a^{(σ)}`, with `i`-th component
`X_i + Y_i`. -/
noncomputable def additive (σ R : Type*) [CommRing R] [DecidableEq σ] : MvFormalGroup σ R where
  toSeries i := X (Sum.inl i) + X (Sum.inr i)
  zero_constantCoeff i := by simp
  lin_coeff_left i j := by
    rw [map_add, coeff_X, coeff_X]
    have hne : Finsupp.single (Sum.inl j : σ ⊕ σ) 1 ≠ Finsupp.single (Sum.inr i) 1 :=
      fun h ↦ Sum.inl_ne_inr ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    rw [ite_eq_right hne, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne' : Finsupp.single (Sum.inl j : σ ⊕ σ) 1 ≠ Finsupp.single (Sum.inl i) 1 := fun h ↦
        hij ((Sum.inl_injective ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)).symm)
      simp [hij, hne']
  lin_coeff_right i j := by
    rw [map_add, coeff_X, coeff_X]
    have hne : Finsupp.single (Sum.inr j : σ ⊕ σ) 1 ≠ Finsupp.single (Sum.inl i) 1 :=
      fun h ↦ Sum.inr_ne_inl ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    rw [ite_eq_right hne, zero_add]
    by_cases hij : i = j
    · subst hij; simp
    · have hne' : Finsupp.single (Sum.inr j : σ ⊕ σ) 1 ≠ Finsupp.single (Sum.inr i) 1 := fun h ↦
        hij ((Sum.inr_injective ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)).symm)
      simp [hij, hne']
  assoc := by
    let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inl i))
    let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inr i))
    let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inr i)
    have hx : HasSubst x := hasSubst_X_comp_injective (Sum.inl_injective.comp Sum.inl_injective)
    have hy : HasSubst y := hasSubst_X_comp_injective (Sum.inl_injective.comp Sum.inr_injective)
    have hz : HasSubst z := hasSubst_X_comp_injective Sum.inr_injective
    have hxy : HasSubst (Sum.elim x y) := hx.sumElim hy
    have hyz : HasSubst (Sum.elim y z) := hy.sumElim hz
    have hL_inner : substComp (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R) +
        X (Sum.inr i)) (Sum.elim x y) = x + y := funext fun i ↦ by
      rw [substComp_apply, subst_add hxy, subst_X hxy, subst_X hxy, Sum.elim_inl, Sum.elim_inr]
      rfl
    have hR_inner : substComp (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R) +
        X (Sum.inr i)) (Sum.elim y z) = y + z := funext fun i ↦ by
      rw [substComp_apply, subst_add hyz, subst_X hyz, subst_X hyz, Sum.elim_inl, Sum.elim_inr]
      rfl
    have hL : HasSubst (Sum.elim (x + y) z) := (hx.add hy).sumElim hz
    have hR : HasSubst (Sum.elim x (y + z)) := hx.sumElim (hy.add hz)
    change substComp (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R) + X (Sum.inr i))
        (Sum.elim (substComp _ (Sum.elim x y)) z) =
      substComp (fun i : σ ↦ (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ) R) + X (Sum.inr i))
        (Sum.elim x (substComp _ (Sum.elim y z)))
    rw [hL_inner, hR_inner]
    funext i
    rw [substComp_apply, substComp_apply, subst_add hL, subst_add hR, subst_X hL, subst_X hL,
      subst_X hR, subst_X hR, Sum.elim_inl, Sum.elim_inr, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Pi.add_apply, add_assoc]

/-- The 1-dimensional **multiplicative formal group law** `G_m(x, y) = x + y + x * y` indexed by
`Fin 1`. -/
noncomputable def multiplicative (R : Type*) [CommRing R] : MvFormalGroup (Fin 1) R where
  toSeries _ := X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0)
  zero_constantCoeff _ := by simp
  lin_coeff_left i j := by
    fin_cases i; fin_cases j
    have hmul : coeff (Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1)
        ((X (Sum.inl 0) : MvPowerSeries (Fin 1 ⊕ Fin 1) R) * X (Sum.inr 0)) = 0 :=
      coeff_single_X_mul_X _ _ _
    have hne : Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1 ≠
        Finsupp.single (Sum.inr 0) 1 :=
      fun h ↦ Sum.inl_ne_inr ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    simp [map_add, hmul, coeff_X, hne]
  lin_coeff_right i j := by
    fin_cases i; fin_cases j
    have hmul : coeff (Finsupp.single (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1)
        ((X (Sum.inl 0) : MvPowerSeries (Fin 1 ⊕ Fin 1) R) * X (Sum.inr 0)) = 0 :=
      coeff_single_X_mul_X _ _ _
    have hne : Finsupp.single (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1 ≠
        Finsupp.single (Sum.inl 0) 1 :=
      fun h ↦ Sum.inr_ne_inl ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    simp [map_add, hmul, coeff_X, hne]
  assoc := by
    have hxy := hasSubst_xy (R := R) (α := Fin 1)
    have hyz := hasSubst_yz (R := R) (α := Fin 1)
    have hL := hasSubst_assoc_left (R := R) (F0 := fun _ : Fin 1 ↦
      X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0)) (fun _ ↦ by simp)
    have hR := hasSubst_assoc_right (R := R) (F0 := fun _ : Fin 1 ↦
      X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0)) (fun _ ↦ by simp)
    funext i
    simp only [substComp_apply, subst_add hL, subst_mul hL, subst_X hL, subst_add hR, subst_mul hR,
      subst_X hR, Sum.elim_inl, Sum.elim_inr, subst_add hxy, subst_mul hxy, subst_X hxy,
      subst_add hyz, subst_mul hyz, subst_X hyz]
    ring

/-- The 2-dimensional **quadratic twist formal group law** `(x_0 + y_0 + x_1 y_1, x_1 + y_1)`
indexed by `Fin 2`. -/
noncomputable def twistQuad (R : Type*) [CommRing R] : MvFormalGroup (Fin 2) R where
  toSeries := ![X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1),
    X (Sum.inl 1) + X (Sum.inr 1)]
  zero_constantCoeff i := by fin_cases i <;> simp
  lin_coeff_left i j := by
    have hmul : ∀ s : Fin 2 ⊕ Fin 2, coeff (Finsupp.single s 1)
        ((X (Sum.inl (1 : Fin 2)) : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X (Sum.inr 1)) = 0 :=
      fun s ↦ coeff_single_X_mul_X _ _ s
    fin_cases i <;> fin_cases j <;> simp [map_add, hmul, coeff_X,
      Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  lin_coeff_right i j := by
    have hmul : ∀ s : Fin 2 ⊕ Fin 2, coeff (Finsupp.single s 1)
        ((X (Sum.inl (1 : Fin 2)) : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X (Sum.inr 1)) = 0 :=
      fun s ↦ coeff_single_X_mul_X _ _ s
    fin_cases i <;> fin_cases j <;> simp [map_add, hmul, coeff_X,
      Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  assoc := by
    let F0 : Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) R :=
      ![X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1),
        X (Sum.inl 1) + X (Sum.inr 1)]
    have hxy := hasSubst_xy (R := R) (α := Fin 2)
    have hyz := hasSubst_yz (R := R) (α := Fin 2)
    have hF0 : ∀ i, constantCoeff (F0 i) = 0 := fun i ↦ by fin_cases i <;> simp [F0]
    have hL := hasSubst_assoc_left hF0
    have hR := hasSubst_assoc_right hF0
    change substComp F0 _ = substComp F0 _
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, substComp_apply, F0, Matrix.cons_val_zero,
        subst_add hL, subst_mul hL, subst_X hL, subst_add hR, subst_mul hR, subst_X hR,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        subst_add hxy, subst_mul hxy, subst_X hxy, subst_add hyz, subst_mul hyz, subst_X hyz]
      ring
    · simp only [Fin.mk_one, Fin.isValue, substComp_apply, F0, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, subst_add hL, subst_X hL, subst_add hR, subst_X hR,
        Sum.elim_inl, Sum.elim_inr, subst_add hxy, subst_X hxy, subst_add hyz, subst_X hyz]
      ring

/-- The 2-dimensional **formal affine group law** `(x_0 + y_0 + x_0 y_0, x_1 + y_1 + x_0 y_1)`
indexed by `Fin 2`, modelling the semidirect product `G_m ⋉ G_a` of affine transformations
`t ↦ (1 + x_0) t + x_1`. -/
noncomputable def affineTwo (R : Type*) [CommRing R] : MvFormalGroup (Fin 2) R where
  toSeries := ![X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0),
    X (Sum.inl 1) + X (Sum.inr 1) + X (Sum.inl 0) * X (Sum.inr 1)]
  zero_constantCoeff i := by fin_cases i <;> simp
  lin_coeff_left i j := by
    have hmul0 : ∀ s : Fin 2 ⊕ Fin 2, coeff (Finsupp.single s 1)
        ((X (Sum.inl (0 : Fin 2)) : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X (Sum.inr 0)) = 0 :=
      fun s ↦ coeff_single_X_mul_X _ _ s
    have hmul1 : ∀ s : Fin 2 ⊕ Fin 2, coeff (Finsupp.single s 1)
        ((X (Sum.inl (0 : Fin 2)) : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X (Sum.inr 1)) = 0 :=
      fun s ↦ coeff_single_X_mul_X _ _ s
    fin_cases i <;> fin_cases j <;> simp [map_add, hmul0, hmul1, coeff_X,
      Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  lin_coeff_right i j := by
    have hmul0 : ∀ s : Fin 2 ⊕ Fin 2, coeff (Finsupp.single s 1)
        ((X (Sum.inl (0 : Fin 2)) : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X (Sum.inr 0)) = 0 :=
      fun s ↦ coeff_single_X_mul_X _ _ s
    have hmul1 : ∀ s : Fin 2 ⊕ Fin 2, coeff (Finsupp.single s 1)
        ((X (Sum.inl (0 : Fin 2)) : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X (Sum.inr 1)) = 0 :=
      fun s ↦ coeff_single_X_mul_X _ _ s
    fin_cases i <;> fin_cases j <;> simp [map_add, hmul0, hmul1, coeff_X,
      Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  assoc := by
    let F0 : Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) R :=
      ![X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0),
        X (Sum.inl 1) + X (Sum.inr 1) + X (Sum.inl 0) * X (Sum.inr 1)]
    have hxy := hasSubst_xy (R := R) (α := Fin 2)
    have hyz := hasSubst_yz (R := R) (α := Fin 2)
    have hF0 : ∀ i, constantCoeff (F0 i) = 0 := fun i ↦ by fin_cases i <;> simp [F0]
    have hL := hasSubst_assoc_left hF0
    have hR := hasSubst_assoc_right hF0
    change substComp F0 _ = substComp F0 _
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, substComp_apply, F0, Matrix.cons_val_zero,
        subst_add hL, subst_mul hL, subst_X hL, subst_add hR, subst_mul hR, subst_X hR,
        Sum.elim_inl, Sum.elim_inr, subst_add hxy, subst_mul hxy, subst_X hxy,
        subst_add hyz, subst_mul hyz, subst_X hyz]
      ring
    · simp only [Fin.mk_one, Fin.isValue, substComp_apply, F0, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, subst_add hL, subst_mul hL, subst_X hL, subst_add hR,
        subst_mul hR, subst_X hR, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        subst_add hxy, subst_mul hxy, subst_X hxy, subst_add hyz, subst_mul hyz, subst_X hyz]
      ring

section ExamplesAPI

variable {σ τ R S : Type*} [CommRing R] [CommRing S]

/-- Componentwise formula for `(additive σ R).toSeries`. -/
@[simp, grind =] theorem additive_toSeries [DecidableEq σ] (i : σ) :
    (additive σ R).toSeries i = X (Sum.inl i) + X (Sum.inr i) := by rfl

/-- Evaluating the additive formal group law on constant-free families over finite `σ` is
componentwise addition. -/
@[simp] theorem additive_evalPair [Finite σ] [DecidableEq σ]
    {f g : σ → MvPowerSeries τ R} (hf : ∀ i, constantCoeff (f i) = 0)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    (additive σ R).evalPair f g = f + g := by
  have hfg : HasSubst (Sum.elim f g) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hf, hg])
  funext i
  rw [evalPair_apply, additive_toSeries, subst_add hfg, subst_X hfg, subst_X hfg,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply]

/-- The additive formal group law is commutative. -/
instance instIsCommAdditive [DecidableEq σ] : (additive σ R).IsComm where
  comm := by
    have hsw : HasSubst (Sum.elim (fun i : σ ↦ (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ) R))
        (fun i ↦ X (Sum.inl i))) :=
      (hasSubst_X_comp_injective Sum.inr_injective).sumElim
        (hasSubst_X_comp_injective Sum.inl_injective)
    funext i
    rw [evalPair_apply, additive_toSeries, subst_add hsw, subst_X hsw, subst_X hsw,
      Sum.elim_inl, Sum.elim_inr, add_comm]

/-- The formal inverse series of `additive σ R` is `-X`. -/
@[simp] theorem additive_invSeries [Fintype σ] [DecidableEq σ] :
    (additive σ R).invSeries = -X := by
  symm
  refine (additive σ R).eq_invSeries_of_evalPair_right (fun i ↦ by simp) ?_
  rw [additive_evalPair (fun _ ↦ constantCoeff_X _) (fun i ↦ by simp), add_neg_cancel]

/-- Base change preserves the additive formal group law. -/
@[simp] theorem map_additive [Finite σ] [DecidableEq σ] (φ : R →+* S) :
    (additive σ R).map φ = additive σ S := by ext i d; simp [additive_toSeries]

/-- Componentwise formula for `(multiplicative R).toSeries`. -/
@[simp, grind =] theorem multiplicative_toSeries (i : Fin 1) :
    (multiplicative R).toSeries i =
      X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0) := by rfl

/-- Evaluating the multiplicative formal group law on constant-free families gives
`f 0 + g 0 + f 0 * g 0`. -/
theorem multiplicative_evalPair {f g : Fin 1 → MvPowerSeries τ R}
    (hf : ∀ i, constantCoeff (f i) = 0) (hg : ∀ i, constantCoeff (g i) = 0) (i : Fin 1) :
    (multiplicative R).evalPair f g i = f 0 + g 0 + f 0 * g 0 := by
  have hfg : HasSubst (Sum.elim f g) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hf, hg])
  rw [evalPair_apply, multiplicative_toSeries, subst_add hfg, subst_add hfg, subst_mul hfg,
    subst_X hfg, subst_X hfg, Sum.elim_inl, Sum.elim_inr]

/-- The multiplicative formal group law is commutative. -/
instance instIsCommMultiplicative : (multiplicative R).IsComm where
  comm := by
    have hsw : HasSubst (Sum.elim
        (fun i : Fin 1 ↦ (X (Sum.inr i) : MvPowerSeries (Fin 1 ⊕ Fin 1) R))
        (fun i ↦ X (Sum.inl i))) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    funext i
    rw [evalPair_apply, multiplicative_toSeries, subst_add hsw, subst_add hsw, subst_mul hsw,
      subst_X hsw, subst_X hsw, Sum.elim_inl, Sum.elim_inr]
    ring

/-- Base change preserves the multiplicative formal group law. -/
@[simp] theorem map_multiplicative (φ : R →+* S) :
    (multiplicative R).map φ = multiplicative S := by ext i d; simp [multiplicative_toSeries]

/-- First component of `(twistQuad R).toSeries`. -/
@[simp, grind =] theorem twistQuad_toSeries_zero :
    (twistQuad R).toSeries 0 =
      X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1) := by rfl

/-- Second component of `(twistQuad R).toSeries`. -/
@[simp, grind =] theorem twistQuad_toSeries_one :
    (twistQuad R).toSeries 1 = X (Sum.inl 1) + X (Sum.inr 1) := by rfl

/-- The quadratic twist formal group law is commutative. -/
instance instIsCommTwistQuad : (twistQuad R).IsComm where
  comm := by
    have hsw : HasSubst (Sum.elim
        (fun i : Fin 2 ↦ (X (Sum.inr i) : MvPowerSeries (Fin 2 ⊕ Fin 2) R))
        (fun i ↦ X (Sum.inl i))) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, evalPair_apply, twistQuad_toSeries_zero,
        subst_add hsw, subst_mul hsw, subst_X hsw, Sum.elim_inl, Sum.elim_inr]; ring
    · simp only [Fin.mk_one, Fin.isValue, evalPair_apply, twistQuad_toSeries_one,
        subst_add hsw, subst_X hsw, Sum.elim_inl, Sum.elim_inr]; ring

/-- Explicit formal inverse of `twistQuad R`: `i(x_0, x_1) = (-x_0 + x_1 ^ 2, -x_1)`. -/
@[simp] theorem twistQuad_invSeries :
    (twistQuad R).invSeries = ![-X 0 + X 1 ^ 2, -X 1] := by
  symm
  let g : Fin 2 → MvPowerSeries (Fin 2) R := ![-X 0 + X 1 ^ 2, -X 1]
  have hg₀ : ∀ i, constantCoeff (g i) = 0 := fun i ↦ by fin_cases i <;> simp [g]
  have hXg : HasSubst (Sum.elim (X : Fin 2 → MvPowerSeries (Fin 2) R) g) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [hg₀])
  refine (twistQuad R).eq_invSeries_of_evalPair_right hg₀ ?_
  funext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, evalPair_apply, twistQuad_toSeries_zero,
      subst_add hXg, subst_mul hXg, subst_X hXg, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, g,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · simp only [Fin.mk_one, Fin.isValue, evalPair_apply, twistQuad_toSeries_one,
      subst_add hXg, subst_X hXg, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, g,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Base change preserves the quadratic twist formal group law. -/
@[simp] theorem map_twistQuad (φ : R →+* S) : (twistQuad R).map φ = twistQuad S := by
  ext i d; fin_cases i <;> simp

/-- First component of `(affineTwo R).toSeries`. -/
@[simp, grind =] theorem affineTwo_toSeries_zero :
    (affineTwo R).toSeries 0 =
      X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0) := by rfl

/-- Second component of `(affineTwo R).toSeries`. -/
@[simp, grind =] theorem affineTwo_toSeries_one :
    (affineTwo R).toSeries 1 =
      X (Sum.inl 1) + X (Sum.inr 1) + X (Sum.inl 0) * X (Sum.inr 1) := by rfl

/-- Base change preserves the 2-dimensional formal affine group law. -/
@[simp] theorem map_affineTwo (φ : R →+* S) : (affineTwo R).map φ = affineTwo S := by
  ext i d; fin_cases i <;> simp

/-- Over any nontrivial commutative ring `R`, the 2-dimensional formal affine group law
`affineTwo R` is **not** commutative. -/
theorem not_isComm_affineTwo [Nontrivial R] : ¬ (affineTwo R).IsComm := by
  intro hcomm
  have hsw : HasSubst (Sum.elim
      (fun i : Fin 2 ↦ (X (Sum.inr i) : MvPowerSeries (Fin 2 ⊕ Fin 2) R))
      (fun i ↦ X (Sum.inl i))) :=
    hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
  have h1 := congrFun (IsComm.comm (F := affineTwo R)) 1
  simp only [evalPair_apply, affineTwo_toSeries_one, subst_add hsw, subst_mul hsw, subst_X hsw,
    Sum.elim_inl, Sum.elim_inr] at h1
  let d : Fin 2 ⊕ Fin 2 →₀ ℕ := Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 1) 1
  have hd_eq := congrArg (coeff d) h1
  have hX_mul : ∀ (p q : Fin 2 ⊕ Fin 2),
      (X p : MvPowerSeries (Fin 2 ⊕ Fin 2) R) * X q =
        monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := fun p q ↦ by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hd_ne_inl1 : d ≠ Finsupp.single (Sum.inl 1) 1 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 ⊕ Fin 2 →₀ ℕ ↦ f (Sum.inl 0)) h; simp [d] at h0
  have hd_ne_inr1 : d ≠ Finsupp.single (Sum.inr 1) 1 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 ⊕ Fin 2 →₀ ℕ ↦ f (Sum.inl 0)) h; simp [d] at h0
  have hd_ne_sw : d ≠ Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inl 1) 1 := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 ⊕ Fin 2 →₀ ℕ ↦ f (Sum.inl 0)) h; simp [d] at h0
  simp only [map_add, coeff_X, hX_mul, coeff_monomial] at hd_eq
  rw [ite_eq_right hd_ne_inr1, ite_eq_right hd_ne_inl1, ite_eq_right hd_ne_sw,
    ite_eq_left rfl, add_zero, zero_add, zero_add] at hd_eq
  exact zero_ne_one hd_eq

end ExamplesAPI

end MvFormalGroup
