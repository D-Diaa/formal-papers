/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.HopfAlgebroid.Basic
public import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The Shift-Operator $\mathcal{H}$-Algebra $\mathcal{D}$

This module constructs the canonical shift-operator $\mathcal{H}$-algebra
$\mathcal{D} = \bigoplus_{\alpha \in W} M \cdot T_{-\alpha}$ over $(R, W, M, T)$,
with twisted multiplication $(f \cdot T_{-\alpha})(g \cdot T_{-\beta}) =
(f \cdot T_{-\alpha}(g)) \cdot T_{-(\alpha + \beta)}$, diagonal $W \times W$-bigrading
$\mathcal{D}_{\alpha, \alpha} = M \cdot T_{-\alpha}$ and $\mathcal{D}_{\alpha, \beta} = 0$
for $\alpha \ne \beta$, equal moment maps $\mu_l^{\mathcal{D}} = \mu_r^{\mathcal{D}}$,
and involutive antipode $S(f \cdot T_{-\alpha}) = (T_\alpha f) \cdot T_\alpha$.

## Main declarations

* `HopfAlgebroid.ShiftAlgebra`: the shift-operator algebra $\mathcal{D}$.
* `HopfAlgebroid.ShiftAlgebra.single`, `HopfAlgebroid.ShiftAlgebra.coeff`: elementary shift
  operators $f \cdot T_{-\alpha}$ and coefficient extraction.
* `HopfAlgebroid.ShiftAlgebra.momentMap`: the canonical moment map $f \mapsto f \cdot T_0$.
* `HopfAlgebroid.ShiftAlgebra.instHAlgebra`: the $\mathcal{H}$-algebra structure on $\mathcal{D}$.
* `HopfAlgebroid.ShiftAlgebra.antipode`, `HopfAlgebroid.ShiftAlgebra.antipode_involutive`:
  the canonical involutive antipode on $\mathcal{D}$.
-/

@[expose] public section

open scoped DirectSum

namespace HopfAlgebroid

/-- The shift-operator `H`-algebra `𝒟 = ⨁_{α : W} M · T_{-α}` associated with `(R, W, M, T)`.
An element `∑ α, f_α · T_{-α}` is represented by its finitely supported coefficient function
`toFinsupp : W →₀ M`, where `single α f` stands for `f · T_{-α}` of bidegree `(α, α)`. -/
@[ext]
structure ShiftAlgebra (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    (M : Type*) [CommRing M] [Algebra R M]
    (T : Multiplicative W →* (M ≃ₐ[R] M)) where
  /-- The underlying finitely supported function `W →₀ M`. -/
  toFinsupp : W →₀ M

namespace ShiftAlgebra

section Basic

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}

/-- The elementary shift operator `f · T_{-α}` of bidegree `(α, α)`. -/
noncomputable def single (α : W) (f : M) : ShiftAlgebra R W M T :=
  ⟨Finsupp.single α f⟩

theorem single_def (α : W) (f : M) :
    (single (R := R) (T := T) α f).toFinsupp = Finsupp.single α f := rfl

/-- The coefficient of `T_{-α}` in a shift operator. -/
def coeff (x : ShiftAlgebra R W M T) (α : W) : M :=
  x.toFinsupp α

theorem coeff_def (x : ShiftAlgebra R W M T) (α : W) : x.coeff α = x.toFinsupp α := rfl

@[simp, grind =]
theorem coeff_single_same (α : W) (f : M) :
    (single (R := R) (T := T) α f).coeff α = f :=
  Finsupp.single_eq_same

theorem coeff_single_ne {α β : W} (h : α ≠ β) (f : M) :
    (single (R := R) (T := T) α f).coeff β = 0 :=
  Finsupp.single_eq_of_ne h.symm

instance : Zero (ShiftAlgebra R W M T) := ⟨⟨0⟩⟩

noncomputable instance : Add (ShiftAlgebra R W M T) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

noncomputable instance : Neg (ShiftAlgebra R W M T) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

noncomputable instance : Sub (ShiftAlgebra R W M T) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

noncomputable instance : SMul ℕ (ShiftAlgebra R W M T) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance : SMul ℤ (ShiftAlgebra R W M T) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance : SMul R (ShiftAlgebra R W M T) := ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : ShiftAlgebra R W M T).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add (x y : ShiftAlgebra R W M T) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_neg (x : ShiftAlgebra R W M T) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_sub (x y : ShiftAlgebra R W M T) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_smul (r : R) (x : ShiftAlgebra R W M T) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

noncomputable instance : AddCommGroup (ShiftAlgebra R W M T) where
  add_assoc x y z := by ext α; exact add_assoc _ _ _
  zero_add x := by ext α; exact zero_add _
  add_zero x := by ext α; exact add_zero _
  sub_eq_add_neg x y := by ext α; exact sub_eq_add_neg _ _
  nsmul n x := n • x
  nsmul_zero x := by ext α; exact zero_nsmul _
  nsmul_succ n x := by ext α; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by ext α; exact zero_zsmul _
  zsmul_succ' n x := by
    ext α
    change ((n.succ : ℕ) : ℤ) • x.toFinsupp α = ((n : ℕ) : ℤ) • x.toFinsupp α + x.toFinsupp α
    push_cast
    rw [add_smul, one_smul]
  zsmul_neg' n x := by
    ext α
    change Int.negSucc n • x.toFinsupp α = -(((n.succ : ℕ) : ℤ) • x.toFinsupp α)
    rw [Int.negSucc_eq, neg_smul]
    rfl
  neg_add_cancel x := by ext α; exact neg_add_cancel _
  add_comm x y := by ext α; exact add_comm _ _

noncomputable instance : Module R (ShiftAlgebra R W M T) where
  one_smul x := by ext α; exact one_smul R _
  mul_smul r s x := by ext α; exact mul_smul r s _
  smul_zero r := by ext α; change r • (0 : M) = 0; exact smul_zero r
  smul_add r x y := by
    ext α; change r • (x.toFinsupp α + y.toFinsupp α) = _; exact smul_add r _ _
  add_smul r s x := by
    ext α; change (r + s) • x.toFinsupp α = _; exact add_smul r s _
  zero_smul x := by
    ext α; change (0 : R) • x.toFinsupp α = 0; exact zero_smul R _

@[simp, grind =]
theorem single_zero (α : W) : single (R := R) (T := T) α (0 : M) = 0 := by
  ext β; simp [single_def]

@[simp, grind =]
theorem single_add (α : W) (f g : M) :
    single (R := R) (T := T) α (f + g) = single α f + single α g := by
  ext β; simp [single_def]

@[simp, grind =]
theorem single_smul (r : R) (α : W) (f : M) :
    single (R := R) (T := T) α (r • f) = r • single α f := by
  ext β; simp [single_def]

@[simp, grind =] theorem coeff_zero (α : W) : (0 : ShiftAlgebra R W M T).coeff α = 0 := rfl

@[simp, grind =] theorem coeff_add (x y : ShiftAlgebra R W M T) (α : W) :
    (x + y).coeff α = x.coeff α + y.coeff α := rfl

@[simp, grind =] theorem coeff_smul (r : R) (x : ShiftAlgebra R W M T) (α : W) :
    (r • x).coeff α = r • x.coeff α := rfl

/-- Induction principle for `ShiftAlgebra` on elementary terms `single α f`. -/
@[elab_as_elim]
theorem induction_on {P : ShiftAlgebra R W M T → Prop} (h0 : P 0)
    (hsingle : ∀ (α : W) (f : M), P (single α f))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : ShiftAlgebra R W M T) : P x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f₁ f₂ h₁ h₂ => exact hadd ⟨f₁⟩ ⟨f₂⟩ h₁ h₂
  | single α m => exact hsingle α m

noncomputable instance : One (ShiftAlgebra R W M T) := ⟨single 0 1⟩

/-- Twisted multiplication `(f · T_{-α})(g · T_{-β}) = (f · T_{-α}(g)) · T_{-(α + β)}`. -/
noncomputable instance : Mul (ShiftAlgebra R W M T) where
  mul x y :=
    ⟨x.toFinsupp.sum fun α f ↦
      y.toFinsupp.sum fun β g ↦
        Finsupp.single (α + β) (f * shift T (-α) g)⟩

@[simp, grind =]
theorem one_eq_single : (1 : ShiftAlgebra R W M T) = single 0 1 := rfl

@[simp, grind =]
theorem single_mul_single (α β : W) (f g : M) :
    single (R := R) (T := T) α f * single β g = single (α + β) (f * shift T (-α) g) := by
  change (⟨(Finsupp.single α f).sum fun α' f' ↦
    (Finsupp.single β g).sum fun β' g' ↦
      Finsupp.single (α' + β') (f' * shift T (-α') g')⟩ : ShiftAlgebra R W M T) = _
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rfl

private theorem left_distrib_shift (x y z : ShiftAlgebra R W M T) :
    x * (y + z) = x * y + x * z := by
  change (⟨x.toFinsupp.sum fun α f ↦ (y.toFinsupp + z.toFinsupp).sum _⟩ : ShiftAlgebra R W M T) = _
  have h1 : ∀ (α : W) (f : M),
      (y.toFinsupp + z.toFinsupp).sum (fun β g ↦ Finsupp.single (α + β) (f * shift T (-α) g)) =
      y.toFinsupp.sum (fun β g ↦ Finsupp.single (α + β) (f * shift T (-α) g)) +
      z.toFinsupp.sum (fun β g ↦ Finsupp.single (α + β) (f * shift T (-α) g)) := fun α f ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])
  ext γ
  simp only [toFinsupp_add, Finsupp.coe_add, Pi.add_apply]
  simp_rw [h1]
  rw [Finsupp.sum_add]
  rfl

private theorem right_distrib_shift (x y z : ShiftAlgebra R W M T) :
    (x + y) * z = x * z + y * z := by
  change (⟨(x.toFinsupp + y.toFinsupp).sum _⟩ : ShiftAlgebra R W M T) = _
  ext γ
  simp only [toFinsupp_add, Finsupp.coe_add, Pi.add_apply]
  rw [Finsupp.sum_add_index']
  · rfl
  · intro α
    simp [Finsupp.sum]
  · intro α f₁ f₂
    have : (fun β g ↦ Finsupp.single (α + β) ((f₁ + f₂) * shift T (-α) g)) =
      fun β g ↦ Finsupp.single (α + β) (f₁ * shift T (-α) g) +
        Finsupp.single (α + β) (f₂ * shift T (-α) g) := by
      funext β g; simp [add_mul]
    rw [this, Finsupp.sum_add]

private theorem zero_mul_shift (x : ShiftAlgebra R W M T) : (0 : ShiftAlgebra R W M T) * x = 0 := by
  change (⟨(0 : W →₀ M).sum _⟩ : ShiftAlgebra R W M T) = ⟨0⟩
  simp

private theorem mul_zero_shift (x : ShiftAlgebra R W M T) : x * (0 : ShiftAlgebra R W M T) = 0 := by
  change (⟨x.toFinsupp.sum fun _ _ ↦ (0 : W →₀ M).sum _⟩ : ShiftAlgebra R W M T) = ⟨0⟩
  simp

private theorem one_mul_shift (x : ShiftAlgebra R W M T) : (1 : ShiftAlgebra R W M T) * x = x := by
  induction x using induction_on with
  | h0 => exact mul_zero_shift 1
  | hsingle α f => simp
  | hadd x y hx hy => rw [left_distrib_shift, hx, hy]

private theorem mul_one_shift (x : ShiftAlgebra R W M T) : x * (1 : ShiftAlgebra R W M T) = x := by
  induction x using induction_on with
  | h0 => exact zero_mul_shift 1
  | hsingle α f => simp
  | hadd x y hx hy => rw [right_distrib_shift, hx, hy]

private theorem mul_assoc_shift (x y z : ShiftAlgebra R W M T) : x * y * z = x * (y * z) := by
  induction x using induction_on with
  | h0 => simp [zero_mul_shift]
  | hadd x₁ x₂ h₁ h₂ => simp [right_distrib_shift, h₁, h₂]
  | hsingle α f =>
    induction y using induction_on with
    | h0 => simp [zero_mul_shift, mul_zero_shift]
    | hadd y₁ y₂ h₁ h₂ => simp [left_distrib_shift, right_distrib_shift, h₁, h₂]
    | hsingle β g =>
      induction z using induction_on with
      | h0 => simp [mul_zero_shift]
      | hadd z₁ z₂ h₁ h₂ =>
        rw [left_distrib_shift, left_distrib_shift, left_distrib_shift, h₁, h₂]
      | hsingle γ h =>
        simp only [single_mul_single, map_mul, ← shift_add_apply, add_assoc, mul_assoc, neg_add]

noncomputable instance : Ring (ShiftAlgebra R W M T) where
  left_distrib := by exact left_distrib_shift
  right_distrib := by exact right_distrib_shift
  zero_mul := by exact zero_mul_shift
  mul_zero := by exact mul_zero_shift
  mul_assoc := by exact mul_assoc_shift
  one_mul := by exact one_mul_shift
  mul_one := by exact mul_one_shift

noncomputable instance : Algebra R (ShiftAlgebra R W M T) where
  algebraMap :=
    { toFun := fun r ↦ single 0 (algebraMap R M r)
      map_one' := by simp
      map_mul' := fun r s ↦ by simp
      map_zero' := by change single 0 (algebraMap R M 0) = 0; simp
      map_add' := fun r s ↦ by
        change single 0 (algebraMap R M (r + s)) =
          single 0 (algebraMap R M r) + single 0 (algebraMap R M s)
        simp }
  commutes' r x := by
    change single 0 (algebraMap R M r) * x = x * single 0 (algebraMap R M r)
    induction x using induction_on with
    | h0 => simp
    | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
    | hsingle α f =>
      simp only [single_mul_single, zero_add, add_zero, neg_zero, shift_zero, AlgEquiv.one_apply,
        AlgEquiv.commutes, mul_comm]
  smul_def' r x := by
    change r • x = single 0 (algebraMap R M r) * x
    induction x using induction_on with
    | h0 => rw [smul_zero, mul_zero]
    | hadd x y hx hy => rw [smul_add, mul_add, hx, hy]
    | hsingle α f =>
      simp only [single_mul_single, zero_add, neg_zero, shift_zero, AlgEquiv.one_apply,
        ← Algebra.smul_def, single_smul]

instance [Nontrivial M] : Nontrivial (ShiftAlgebra R W M T) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h0 : (1 : ShiftAlgebra R W M T).coeff 0 = (0 : ShiftAlgebra R W M T).coeff 0 :=
    congrArg (fun x ↦ x.coeff 0) h
  rw [one_eq_single, coeff_single_same, coeff_zero] at h0
  exact one_ne_zero h0

@[simp, grind =]
theorem coeff_single_zero_mul (f : M) (d : ShiftAlgebra R W M T) (γ : W) :
    (single (R := R) (T := T) 0 f * d).coeff γ = f * d.coeff γ := by
  classical
  induction d using induction_on with
  | h0 => simp [mul_zero]
  | hadd x y hx hy => simp [mul_add, hx, hy]
  | hsingle α g =>
    by_cases h : α = γ
    · subst h; simp
    · simp [coeff_single_ne h]

end Basic

/-- The `R`-linear embedding `f ↦ f · T_{-α}` of `M` into `ShiftAlgebra R W M T`. -/
noncomputable def singleLinearMap (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M)) (α : W) :
    M →ₗ[R] ShiftAlgebra R W M T where
  toFun := single α
  map_add' := single_add α
  map_smul' r f := single_smul r α f

/-- The moment map `f ↦ f · T_0 : M →ₐ[R] ShiftAlgebra R W M T` (used for both `μ_l` and `μ_r`). -/
noncomputable def momentMap (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M)) :
    M →ₐ[R] ShiftAlgebra R W M T where
  toFun := single 0
  map_one' := rfl
  map_mul' f g := by simp
  map_zero' := single_zero 0
  map_add' := single_add 0
  commutes' _ := rfl

section Grading

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}

@[simp, grind =]
theorem singleLinearMap_apply (α : W) (f : M) :
    singleLinearMap R W M T α f = single α f := rfl

theorem momentMap_def (f : M) : momentMap R W M T f = single 0 f := rfl

@[simp, grind =]
theorem momentMap_apply (f : M) : momentMap R W M T f = single 0 f := rfl

theorem momentMap_injective : Function.Injective (momentMap R W M T) := by
  intro f g h
  have h0 := congrArg (fun x ↦ x.coeff 0) h
  simpa [momentMap_apply] using h0

/-- The `(α, β)`-graded component of `ShiftAlgebra`: `M · T_{-α}` when `α = β`, and `0`
otherwise. -/
noncomputable def grade [DecidableEq W] (α β : W) : Submodule R (ShiftAlgebra R W M T) :=
  if α = β then LinearMap.range (singleLinearMap R W M T α) else ⊥

theorem grade_def [DecidableEq W] (α β : W) :
    grade (R := R) (T := T) α β =
      if α = β then LinearMap.range (singleLinearMap R W M T α) else ⊥ := rfl

@[simp, grind =]
theorem mem_grade_self_iff [DecidableEq W] (α : W) (x : ShiftAlgebra R W M T) :
    x ∈ grade (R := R) (T := T) α α ↔ ∃ f : M, single α f = x := by
  simp [grade_def, singleLinearMap_apply]

@[simp, grind =]
theorem mem_grade_of_ne_iff [DecidableEq W] {α β : W} (h : α ≠ β) (x : ShiftAlgebra R W M T) :
    x ∈ grade (R := R) (T := T) α β ↔ x = 0 := by
  simp [grade_def, h]

theorem single_mem_grade [DecidableEq W] (α : W) (f : M) :
    single (R := R) (T := T) α f ∈ grade (R := R) (T := T) α α := by
  rw [mem_grade_self_iff]
  exact ⟨f, rfl⟩

private theorem lof_single_zero_eq [DecidableEq W] (α : W) :
    DirectSum.lof R (W × W)
      (fun p : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) p))
      (α, α) ⟨single α (0 : M), single_mem_grade α 0⟩ = 0 := by
  have h0 : (⟨single α (0 : M), single_mem_grade α 0⟩ :
      ↥(Function.uncurry (grade (R := R) (T := T)) (α, α))) = 0 := by
    ext; simp
  rw [h0, map_zero]

/-- The `ShiftAlgebra` is canonically an `H`-algebra. -/
noncomputable instance instHAlgebra [DecidableEq W] : HAlgebra R W M T (ShiftAlgebra R W M T) where
  grade := grade
  isInternal := by
    let decomp : ShiftAlgebra R W M T →ₗ[R]
        ⨁ p : W × W, ↥(Function.uncurry (grade (R := R) (T := T)) p) :=
      { toFun := fun x ↦ x.toFinsupp.sum fun α f ↦
          DirectSum.lof R (W × W)
            (fun p : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) p))
            (α, α) ⟨single α f, single_mem_grade α f⟩
        map_add' := fun x y ↦ by
          change (x.toFinsupp + y.toFinsupp).sum _ = _
          exact Finsupp.sum_add_index' (fun α ↦ lof_single_zero_eq α)
            (fun α f g ↦ by rw [← map_add]; congr 1; apply Subtype.ext; exact single_add α f g)
        map_smul' := fun r x ↦ by
          induction x using induction_on with
          | h0 => simp
          | hsingle α f =>
            simp only [RingHom.id_apply, ← single_smul, single_def]
            rw [Finsupp.sum_single_index (lof_single_zero_eq α),
              Finsupp.sum_single_index (lof_single_zero_eq α), ← map_smul]
            congr 1; apply Subtype.ext; exact single_smul r α f
          | hadd x y hx hy =>
            simp only [RingHom.id_apply] at hx hy ⊢
            have hadd1 : ∀ a b : ShiftAlgebra R W M T,
                ((a + b).toFinsupp.sum fun α f ↦
                  DirectSum.lof R (W × W)
                    (fun p : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) p))
                    (α, α) ⟨single α f, single_mem_grade α f⟩) =
                (a.toFinsupp.sum fun α f ↦
                  DirectSum.lof R (W × W)
                    (fun p : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) p))
                    (α, α) ⟨single α f, single_mem_grade α f⟩) +
                (b.toFinsupp.sum fun α f ↦
                  DirectSum.lof R (W × W)
                    (fun p : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) p))
                    (α, α) ⟨single α f, single_mem_grade α f⟩) := fun a b ↦
              Finsupp.sum_add_index' (fun α ↦ lof_single_zero_eq α)
                (fun α f g ↦ by rw [← map_add]; congr 1; apply Subtype.ext; exact single_add α f g)
            rw [smul_add, hadd1, hadd1, hx, hy, smul_add] }
    have hleft : Function.LeftInverse decomp
        (DirectSum.coeLinearMap (Function.uncurry (grade (R := R) (T := T)))) := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of p x =>
        rcases p with ⟨α, β⟩
        rcases x with ⟨x, hx⟩
        have hcoe : DirectSum.coeLinearMap (Function.uncurry (grade (R := R) (T := T)))
            (DirectSum.of
              (fun q : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) q)) (α, β)
              ⟨x, hx⟩) = x :=
          DirectSum.coeLinearMap_of (Function.uncurry (grade (R := R) (T := T))) (α, β) ⟨x, hx⟩
        rw [hcoe]
        by_cases hαβ : α = β
        · subst hαβ
          obtain ⟨f, rfl⟩ := (mem_grade_self_iff α x).mp hx
          change (Finsupp.single α f).sum (fun α f ↦
            DirectSum.lof R (W × W)
              (fun p : W × W ↦ ↥(Function.uncurry (grade (R := R) (T := T)) p))
              (α, α) ⟨single α f, single_mem_grade α f⟩) = _
          rw [Finsupp.sum_single_index (lof_single_zero_eq α)]
          rfl
        · have hx0 : x = 0 := (mem_grade_of_ne_iff hαβ x).mp hx
          subst hx0
          change decomp 0 = _
          rw [map_zero]
          have : (⟨0, hx⟩ : ↥(Function.uncurry (grade (R := R) (T := T)) (α, β))) = 0 := rfl
          rw [this, map_zero]
      | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    have hright : Function.RightInverse decomp
        (DirectSum.coeLinearMap (Function.uncurry (grade (R := R) (T := T)))) := by
      intro x
      induction x using induction_on with
      | h0 => simp
      | hsingle α f =>
        change DirectSum.coeLinearMap _ ((Finsupp.single α f).sum _) = _
        rw [Finsupp.sum_single_index (lof_single_zero_eq α)]
        exact DirectSum.coeLinearMap_lof _ (α, α) ⟨single α f, single_mem_grade α f⟩
      | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    exact ⟨hleft.injective, hright.surjective⟩
  one_mem_grade := single_mem_grade 0 1
  mul_mem_grade := by
    intro α₁ β₁ α₂ β₂ a b ha hb
    by_cases h1 : α₁ = β₁
    · subst h1
      by_cases h2 : α₂ = β₂
      · subst h2
        obtain ⟨f, rfl⟩ := (mem_grade_self_iff α₁ a).mp ha
        obtain ⟨g, rfl⟩ := (mem_grade_self_iff α₂ b).mp hb
        rw [single_mul_single]
        exact single_mem_grade (α₁ + α₂) _
      · rw [(mem_grade_of_ne_iff h2 b).mp hb, mul_zero]; exact zero_mem _
    · rw [(mem_grade_of_ne_iff h1 a).mp ha, zero_mul]; exact zero_mem _
  μL := momentMap R W M T
  μR := momentMap R W M T
  μL_injective := momentMap_injective
  μR_injective := momentMap_injective
  μL_mem_grade f := single_mem_grade 0 f
  μR_mem_grade f := single_mem_grade 0 f
  μL_mul_eq := by
    intro α β a ha f
    by_cases h : α = β
    · subst h
      obtain ⟨g, rfl⟩ := (mem_grade_self_iff α a).mp ha
      simp [momentMap_apply, mul_comm]
    · rw [(mem_grade_of_ne_iff h a).mp ha, mul_zero, zero_mul]
  μR_mul_eq := by
    intro α β a ha f
    by_cases h : α = β
    · subst h
      obtain ⟨g, rfl⟩ := (mem_grade_self_iff α a).mp ha
      simp [momentMap_apply, mul_comm]
    · rw [(mem_grade_of_ne_iff h a).mp ha, mul_zero, zero_mul]

@[simp, grind =]
theorem μL_apply [DecidableEq W] (f : M) :
    HAlgebra.μL (R := R) (W := W) (M := M) (T := T) (A := ShiftAlgebra R W M T) f =
      single 0 f := rfl

@[simp, grind =]
theorem μR_apply [DecidableEq W] (f : M) :
    HAlgebra.μR (R := R) (W := W) (M := M) (T := T) (A := ShiftAlgebra R W M T) f =
      single 0 f := rfl

end Grading

/-- The canonical antipode `S(f · T_{-α}) = (T_α f) · T_α` on `ShiftAlgebra R W M T`,
as an `R`-algebra homomorphism into the opposite algebra. -/
noncomputable def antipode (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M)) :
    ShiftAlgebra R W M T →ₐ[R] (ShiftAlgebra R W M T)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨x.toFinsupp.sum fun α f ↦ Finsupp.single (-α) (shift T α f)⟩
  map_one' := by
    apply MulOpposite.unop_injective
    change (⟨(Finsupp.single (0 : W) (1 : M)).sum _⟩ : ShiftAlgebra R W M T) = single 0 1
    rw [Finsupp.sum_single_index (by simp)]
    simp [single]
  map_mul' x y := by
    apply MulOpposite.unop_injective
    let S0 (a : ShiftAlgebra R W M T) : ShiftAlgebra R W M T :=
      ⟨a.toFinsupp.sum fun α f ↦ Finsupp.single (-α) (shift T α f)⟩
    have hsum : ∀ a b : ShiftAlgebra R W M T, S0 (a + b) = S0 a + S0 b := fun a b ↦ by
      ext γ
      dsimp only [S0, toFinsupp_add]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)]
    have h0 : S0 0 = 0 := by
      ext γ
      simp [S0]
    change S0 (x * y) = S0 y * S0 x
    induction x using induction_on with
    | h0 => simp [h0]
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, hsum, hsum, mul_add, h₁, h₂]
    | hsingle α f =>
      induction y using induction_on with
      | h0 => simp [h0]
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, hsum, hsum, add_mul, h₁, h₂]
      | hsingle β g =>
        have hS : ∀ (γ : W) (h : M), S0 (single γ h) = single (-γ) (shift T γ h) := fun γ h ↦ by
          change (⟨(Finsupp.single γ h).sum _⟩ : ShiftAlgebra R W M T) = _
          rw [Finsupp.sum_single_index (by simp)]
          rfl
        rw [single_mul_single, hS, hS, hS, single_mul_single, neg_neg, map_mul,
          ← shift_add_apply, ← shift_add_apply,
          show α + β + -α = β from by abel,
          show -(α + β) = -β + -α from by abel,
          show β + α = α + β from add_comm β α, mul_comm]
  map_zero' := by
    apply MulOpposite.unop_injective
    change (⟨(0 : W →₀ M).sum _⟩ : ShiftAlgebra R W M T) = 0
    ext γ; simp
  map_add' x y := by
    apply MulOpposite.unop_injective
    change (⟨(x.toFinsupp + y.toFinsupp).sum _⟩ : ShiftAlgebra R W M T) = _
    ext γ
    simp only [MulOpposite.unop_add, MulOpposite.unop_op, toFinsupp_add]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)]
  commutes' r := by
    apply MulOpposite.unop_injective
    change (⟨(Finsupp.single (0 : W) (algebraMap R M r)).sum _⟩ : ShiftAlgebra R W M T) =
      single 0 (algebraMap R M r)
    rw [Finsupp.sum_single_index (by simp)]
    simp [single]

section Antipode

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}

theorem antipode_def (x : ShiftAlgebra R W M T) :
    antipode R W M T x =
      MulOpposite.op ⟨x.toFinsupp.sum fun α f ↦ Finsupp.single (-α) (shift T α f)⟩ := rfl

@[simp, grind =]
theorem antipode_single (α : W) (f : M) :
    antipode R W M T (single α f) = MulOpposite.op (single (-α) (shift T α f)) := by
  apply MulOpposite.unop_injective
  change (⟨(Finsupp.single α f).sum _⟩ : ShiftAlgebra R W M T) = single (-α) (shift T α f)
  rw [Finsupp.sum_single_index (by simp)]
  rfl

/-- The antipode on `ShiftAlgebra` is involutive: `S(S(x)) = x`. -/
theorem antipode_involutive (x : ShiftAlgebra R W M T) :
    MulOpposite.unop (antipode R W M T (MulOpposite.unop (antipode R W M T x))) = x := by
  induction x using induction_on with
  | h0 => simp
  | hsingle α f => simp
  | hadd x y hx hy => simp [hx, hy]

end Antipode

end ShiftAlgebra

end HopfAlgebroid
