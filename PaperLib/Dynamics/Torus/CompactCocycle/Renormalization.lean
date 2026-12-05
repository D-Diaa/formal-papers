module

public import PaperLib.Dynamics.Torus.CompactCocycle.Basic
public import PaperLib.Dynamics.IntervalMap.GaussMap.RecurrentDiophantine
public import PaperLib.Dynamics.Hamiltonian.TameBounds
public import PaperLib.Algebra.ContinuedFractions.Evaluation
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.RepresentationTheory.SU2.TorusConjugacy
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Continued-Fraction Renormalization of Smooth Quasiperiodic `SO(3)` Cocycles

Develops `SL(2, ℤ)` continued-fraction renormalization for commuting pairs
`(step₀, map₀, step₁, map₁)` in `SO(3)` and `SU(2)`, projective `SU(2)` anti-commutation
invariants, the `2 × 2` normal form for almost anti-commuting pairs in `SU(2)`, polynomial $C^r$
growth of `cocycleIterate`, and $C^r$ convergence of the continued-fraction renormalization
sequence for zero-degree `SO(3)` cocycles, under standard Lean axioms.
-/

public section

namespace Dynamics

open scoped Matrix
open Topology Filter

/-! ### Section 1: Commuting `CocycleAction` and `SL(2, ℤ)` Renormalization -/

section CocycleActionSection

/-- A pair of cocycle actions over `ℝ` with step lengths `step₀, step₁` and maps `map₀, map₁`. -/
@[ext]
structure CocycleAction (G : Type*) where
  /-- First translation step length. -/
  step₀ : ℝ
  /-- First cocycle map `ℝ → G`. -/
  map₀ : ℝ → G
  /-- Second translation step length. -/
  step₁ : ℝ
  /-- Second cocycle map `ℝ → G`. -/
  map₁ : ℝ → G

namespace CocycleAction

section
variable {G : Type*}

/-- Commutation relation `map₀ (x + step₁) * map₁ x = map₁ (x + step₀) * map₀ x` for all `x`. -/
def Commutes [Mul G] (Φ : CocycleAction G) : Prop :=
  ∀ x : ℝ, Φ.map₀ (x + Φ.step₁) * Φ.map₁ x = Φ.map₁ (x + Φ.step₀) * Φ.map₀ x

theorem commutes_def [Mul G] (Φ : CocycleAction G) : Φ.Commutes =
    (∀ x : ℝ, Φ.map₀ (x + Φ.step₁) * Φ.map₁ x = Φ.map₁ (x + Φ.step₀) * Φ.map₀ x) := by rfl

theorem commutes_iff [Mul G] (Φ : CocycleAction G) : Φ.Commutes ↔
    ∀ x : ℝ, Φ.map₀ (x + Φ.step₁) * Φ.map₁ x = Φ.map₁ (x + Φ.step₀) * Φ.map₀ x := Iff.rfl

/-- Canonical `CocycleAction` attached to a periodic cocycle `(1, 1)` and `(α, A)`. -/
def ofPeriodic [Monoid G] (α : ℝ) (A : ℝ → G) : CocycleAction G := ⟨1, fun _ ↦ 1, α, A⟩

section
variable [Monoid G] (α : ℝ) (A : ℝ → G)
theorem ofPeriodic_def : ofPeriodic α A = ⟨1, fun _ ↦ 1, α, A⟩ := by rfl

@[simp, grind =] theorem ofPeriodic_step₀ : (ofPeriodic α A).step₀ = 1 := by rfl

theorem ofPeriodic_map₀ : (ofPeriodic α A).map₀ = fun _ ↦ 1 := by rfl

@[simp, grind =] theorem ofPeriodic_map₀_apply (x : ℝ) : (ofPeriodic α A).map₀ x = 1 := by rfl

@[simp, grind =] theorem ofPeriodic_step₁ : (ofPeriodic α A).step₁ = α := by rfl

theorem ofPeriodic_map₁ : (ofPeriodic α A).map₁ = A := by rfl

@[simp, grind =] theorem ofPeriodic_map₁_apply (x : ℝ) : (ofPeriodic α A).map₁ x = A x := by rfl

/-- `ofPeriodic α A` commutes if and only if `A` is `1`-periodic. -/
theorem ofPeriodic_commutes_iff : (ofPeriodic α A).Commutes ↔ Function.Periodic A 1 := by
  simp [commutes_iff, Function.Periodic, eq_comm]
end

/-- Swap the two components of a `CocycleAction`. -/
def swap (Φ : CocycleAction G) : CocycleAction G := ⟨Φ.step₁, Φ.map₁, Φ.step₀, Φ.map₀⟩

section
variable (Φ : CocycleAction G)
theorem swap_def : Φ.swap = ⟨Φ.step₁, Φ.map₁, Φ.step₀, Φ.map₀⟩ := by rfl

@[simp, grind =] theorem swap_step₀ : Φ.swap.step₀ = Φ.step₁ := by rfl

theorem swap_map₀ : Φ.swap.map₀ = Φ.map₁ := by rfl

@[simp, grind =] theorem swap_map₀_apply (x : ℝ) : Φ.swap.map₀ x = Φ.map₁ x := by rfl

@[simp, grind =] theorem swap_step₁ : Φ.swap.step₁ = Φ.step₀ := by rfl

theorem swap_map₁ : Φ.swap.map₁ = Φ.map₀ := by rfl

@[simp, grind =] theorem swap_map₁_apply (x : ℝ) : Φ.swap.map₁ x = Φ.map₀ x := by rfl

@[simp, grind =] theorem swap_swap : Φ.swap.swap = Φ := by ext <;> simp [swap_def]

theorem swap_commutes_iff [Mul G] : Φ.swap.Commutes ↔ Φ.Commutes := by
  simp only [commutes_iff, swap_step₀, swap_step₁, swap_map₀_apply, swap_map₁_apply, eq_comm]
end

/-- Single `SL(2, ℤ)` continued-fraction reduction step by integer quotient `a : ℤ`. -/
noncomputable def cfStep [Group G] (a : ℤ) (Φ : CocycleAction G) : CocycleAction G where
  step₀ := Φ.step₁
  map₀ := Φ.map₁
  step₁ := Φ.step₀ - (a : ℝ) * Φ.step₁
  map₁ := fun x ↦ cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₀) * Φ.map₀ x

section
variable [Group G] (a : ℤ) (Φ : CocycleAction G)
theorem cfStep_def : Φ.cfStep a = ⟨Φ.step₁, Φ.map₁, Φ.step₀ - (a : ℝ) * Φ.step₁,
    fun x ↦ cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₀) * Φ.map₀ x⟩ := by rfl

@[simp, grind =] theorem cfStep_step₀ : (Φ.cfStep a).step₀ = Φ.step₁ := by rfl

theorem cfStep_map₀ : (Φ.cfStep a).map₀ = Φ.map₁ := by rfl

@[simp, grind =] theorem cfStep_map₀_apply (x : ℝ) : (Φ.cfStep a).map₀ x = Φ.map₁ x := by rfl

@[simp, grind =] theorem cfStep_step₁ : (Φ.cfStep a).step₁ = Φ.step₀ - (a : ℝ) * Φ.step₁ := by rfl

theorem cfStep_map₁ : (Φ.cfStep a).map₁ =
    fun x ↦ cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₀) * Φ.map₀ x := by rfl

@[simp, grind =] theorem cfStep_map₁_apply (x : ℝ) :
    (Φ.cfStep a).map₁ x = cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₀) * Φ.map₀ x := by rfl

/-- `cfStep` preserves the cocycle commutation relation for every `a : ℤ`. -/
theorem cfStep_commutes {Φ : CocycleAction G} (h : Φ.Commutes) :
    (Φ.cfStep a).Commutes := fun x ↦ by
  simp only [cfStep_step₀, cfStep_step₁, cfStep_map₀_apply, cfStep_map₁_apply]
  have hL : Φ.map₁ (x + (Φ.step₀ - (a : ℝ) * Φ.step₁)) *
      (cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₀) * Φ.map₀ x) =
      cocycleIterate Φ.step₁ Φ.map₁ (-a + 1) (x + Φ.step₀) * Φ.map₀ x := by
    rw [← mul_assoc, show x + (Φ.step₀ - (a : ℝ) * Φ.step₁) =
        (x + Φ.step₀) + ((-a : ℤ) : ℝ) * Φ.step₁ by push_cast; ring, ← cocycleIterate_add_one]
  rw [hL, mul_assoc, h x, ← mul_assoc, ← cocycleIterate_one Φ.step₁ Φ.map₁ (x + Φ.step₀),
    show x + Φ.step₁ + Φ.step₀ = (x + Φ.step₀) + ((1 : ℤ) : ℝ) * Φ.step₁ by push_cast; ring,
    ← cocycleIterate_add]

/-- Explicit inverse reconstruction of `Φ` from `Φ.cfStep a`. -/
theorem cfStep_inv :
    let Ψ := Φ.cfStep a
    (⟨Ψ.step₁ + (a : ℝ) * Ψ.step₀,
      fun x ↦ cocycleIterate Ψ.step₀ Ψ.map₀ a (x + Ψ.step₁) * Ψ.map₁ x,
      Ψ.step₀, Ψ.map₀⟩ : CocycleAction G) = Φ := by
  refine CocycleAction.ext (by simp) (funext fun x ↦ ?_) rfl rfl
  simp only [cfStep_step₀, cfStep_step₁, cfStep_map₀, cfStep_map₁_apply]
  rw [← mul_assoc, show x + (Φ.step₀ - (a : ℝ) * Φ.step₁) =
      (x + Φ.step₀) + ((-a : ℤ) : ℝ) * Φ.step₁ by push_cast; ring,
    ← cocycleIterate_add, add_neg_cancel, cocycleIterate_zero, one_mul]
end

/-- Rescale spatial coordinates and step lengths of a `CocycleAction` by `c : ℝ`. -/
noncomputable def rescale (c : ℝ) (Φ : CocycleAction G) : CocycleAction G :=
  ⟨Φ.step₀ / c, fun x ↦ Φ.map₀ (c * x), Φ.step₁ / c, fun x ↦ Φ.map₁ (c * x)⟩

section
variable (c : ℝ) (Φ : CocycleAction G)
theorem rescale_def : Φ.rescale c =
    ⟨Φ.step₀ / c, fun x ↦ Φ.map₀ (c * x), Φ.step₁ / c, fun x ↦ Φ.map₁ (c * x)⟩ := by rfl

@[simp, grind =] theorem rescale_step₀ : (Φ.rescale c).step₀ = Φ.step₀ / c := by rfl

theorem rescale_map₀ : (Φ.rescale c).map₀ = fun x ↦ Φ.map₀ (c * x) := by rfl

@[simp, grind =] theorem rescale_map₀_apply (x : ℝ) :
    (Φ.rescale c).map₀ x = Φ.map₀ (c * x) := by rfl

@[simp, grind =] theorem rescale_step₁ : (Φ.rescale c).step₁ = Φ.step₁ / c := by rfl

theorem rescale_map₁ : (Φ.rescale c).map₁ = fun x ↦ Φ.map₁ (c * x) := by rfl

@[simp, grind =] theorem rescale_map₁_apply (x : ℝ) :
    (Φ.rescale c).map₁ x = Φ.map₁ (c * x) := by rfl

/-- Rescaling by a nonzero factor `c ≠ 0` preserves `Commutes`. -/
theorem rescale_commutes [Mul G] {c : ℝ} (hc : c ≠ 0) {Φ : CocycleAction G} (h : Φ.Commutes) :
    (Φ.rescale c).Commutes := fun x ↦ by
  simp only [rescale_step₀, rescale_step₁, rescale_map₀_apply, rescale_map₁_apply]
  rw [mul_add, mul_div_cancel₀ _ hc, mul_add, mul_div_cancel₀ _ hc]; exact h (c * x)
end

/-- Simultaneous cocycle conjugation of both components of a `CocycleAction` by `B : ℝ → G`. -/
noncomputable def conjugate [Group G] (B : ℝ → G) (Φ : CocycleAction G) : CocycleAction G :=
  ⟨Φ.step₀, conjugateCocycle Φ.step₀ B Φ.map₀, Φ.step₁, conjugateCocycle Φ.step₁ B Φ.map₁⟩

section
variable [Group G] (B : ℝ → G) (Φ : CocycleAction G)
theorem conjugate_def : Φ.conjugate B = ⟨Φ.step₀, conjugateCocycle Φ.step₀ B Φ.map₀,
    Φ.step₁, conjugateCocycle Φ.step₁ B Φ.map₁⟩ := by rfl

@[simp, grind =] theorem conjugate_step₀ : (Φ.conjugate B).step₀ = Φ.step₀ := by rfl

theorem conjugate_map₀ : (Φ.conjugate B).map₀ = conjugateCocycle Φ.step₀ B Φ.map₀ := by rfl

@[simp, grind =] theorem conjugate_map₀_apply (x : ℝ) :
    (Φ.conjugate B).map₀ x = conjugateCocycle Φ.step₀ B Φ.map₀ x := by rfl

@[simp, grind =] theorem conjugate_step₁ : (Φ.conjugate B).step₁ = Φ.step₁ := by rfl

theorem conjugate_map₁ : (Φ.conjugate B).map₁ = conjugateCocycle Φ.step₁ B Φ.map₁ := by rfl

@[simp, grind =] theorem conjugate_map₁_apply (x : ℝ) :
    (Φ.conjugate B).map₁ x = conjugateCocycle Φ.step₁ B Φ.map₁ x := by rfl

/-- Simultaneous cocycle conjugation preserves `Commutes`. -/
theorem conjugate_commutes {Φ : CocycleAction G} (h : Φ.Commutes) :
    (Φ.conjugate B).Commutes := fun x ↦ by
  simp only [conjugate_step₀, conjugate_step₁, conjugate_map₀_apply, conjugate_map₁_apply,
    conjugateCocycle_apply, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (Φ.map₀ _), h x, add_right_comm x]; simp only [mul_assoc]

/-- `cfStep` commutes with simultaneous cocycle conjugation. -/
theorem cfStep_conjugate (a : ℤ) : (Φ.conjugate B).cfStep a = (Φ.cfStep a).conjugate B := by
  refine CocycleAction.ext rfl rfl rfl (funext fun x ↦ ?_)
  simp only [cfStep_map₁_apply, conjugate_step₀, conjugate_step₁, conjugate_map₀_apply,
    conjugate_map₁]
  rw [cocycleIterate_conjugate, show x + Φ.step₀ + ((-a : ℤ) : ℝ) * Φ.step₁ =
      x + (Φ.step₀ - (a : ℝ) * Φ.step₁) by push_cast; ring]
  simp only [conjugateCocycle_apply, cfStep_step₁, cfStep_map₁_apply]; group

/-- `rescale` intertwines with simultaneous cocycle conjugation (`c ≠ 0`). -/
theorem rescale_conjugate {c : ℝ} (hc : c ≠ 0) :
    (Φ.conjugate B).rescale c = (Φ.rescale c).conjugate (fun x ↦ B (c * x)) := by
  refine CocycleAction.ext rfl (funext fun x ↦ ?_) rfl (funext fun x ↦ ?_) <;>
    simp only [rescale_step₀, rescale_step₁, rescale_map₀_apply, rescale_map₁_apply,
      conjugate_map₀_apply, conjugate_map₁_apply, conjugateCocycle_apply] <;>
    rw [mul_add, mul_div_cancel₀ _ hc]
end

end

/-- Project an `SU(2)` `CocycleAction` to `SO(3)` via `TauCeti.SU2.toSO3`. -/
noncomputable def toSO3 (Φ : CocycleAction TauCeti.SU2) :
    CocycleAction (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  ⟨Φ.step₀, TauCeti.SU2.toSO3 ∘ Φ.map₀, Φ.step₁, TauCeti.SU2.toSO3 ∘ Φ.map₁⟩

section
variable (Φ : CocycleAction TauCeti.SU2)
theorem toSO3_def : Φ.toSO3 =
    ⟨Φ.step₀, TauCeti.SU2.toSO3 ∘ Φ.map₀, Φ.step₁, TauCeti.SU2.toSO3 ∘ Φ.map₁⟩ := by rfl

@[simp, grind =] theorem toSO3_step₀ : Φ.toSO3.step₀ = Φ.step₀ := by rfl

theorem toSO3_map₀ : Φ.toSO3.map₀ = TauCeti.SU2.toSO3 ∘ Φ.map₀ := by rfl

@[simp, grind =] theorem toSO3_map₀_apply (x : ℝ) :
    Φ.toSO3.map₀ x = TauCeti.SU2.toSO3 (Φ.map₀ x) := by rfl

@[simp, grind =] theorem toSO3_step₁ : Φ.toSO3.step₁ = Φ.step₁ := by rfl

theorem toSO3_map₁ : Φ.toSO3.map₁ = TauCeti.SU2.toSO3 ∘ Φ.map₁ := by rfl

@[simp, grind =] theorem toSO3_map₁_apply (x : ℝ) :
    Φ.toSO3.map₁ x = TauCeti.SU2.toSO3 (Φ.map₁ x) := by rfl

theorem toSO3_ofPeriodic (α : ℝ) (A : ℝ → TauCeti.SU2) :
    (ofPeriodic α A).toSO3 = ofPeriodic α (TauCeti.SU2.toSO3 ∘ A) :=
  CocycleAction.ext rfl (funext fun _ ↦ by simp) rfl rfl

theorem toSO3_cfStep (a : ℤ) : (Φ.cfStep a).toSO3 = Φ.toSO3.cfStep a := by
  refine CocycleAction.ext rfl rfl rfl (funext fun x ↦ ?_)
  simp [map_mul, cocycleIterate_mul_toSO3, toSO3_map₁]

theorem toSO3_rescale (c : ℝ) : (Φ.rescale c).toSO3 = Φ.toSO3.rescale c := by rfl

theorem toSO3_conjugate (B : ℝ → TauCeti.SU2) :
    (Φ.conjugate B).toSO3 = Φ.toSO3.conjugate (TauCeti.SU2.toSO3 ∘ B) :=
  CocycleAction.ext rfl (funext fun _ ↦ by simp) rfl (funext fun _ ↦ by simp)

theorem toSO3_commutes {Φ : CocycleAction TauCeti.SU2} (h : Φ.Commutes) :
    Φ.toSO3.Commutes := fun x ↦ by
  simp only [toSO3_step₀, toSO3_step₁, toSO3_map₀_apply, toSO3_map₁_apply, ← map_mul, h x]
end

end CocycleAction

end CocycleActionSection

/-! ### Section 2: Projective `SU(2)` Anti-Commutation Invariant -/

section ProjectiveSign

private theorem neg_one_mem_su2 :
    (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      neg_mul_neg, one_mul]), by simp [Matrix.det_fin_two]⟩

/-- The nontrivial central element `-I₂ ∈ SU(2)`. -/
def su2NegOne : TauCeti.SU2 := ⟨(-1 : Matrix (Fin 2) (Fin 2) ℂ), neg_one_mem_su2⟩

@[simp, grind =] theorem coe_su2NegOne : (su2NegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by rfl

@[simp, grind =] theorem su2NegOne_mul_self : su2NegOne * su2NegOne = 1 := Subtype.ext (by simp)

@[simp, grind =] theorem su2NegOne_inv : su2NegOne⁻¹ = su2NegOne :=
  inv_eq_of_mul_eq_one_left su2NegOne_mul_self

theorem su2NegOne_comm (g : TauCeti.SU2) : g * su2NegOne = su2NegOne * g := Subtype.ext (by simp)

theorem mul_su2NegOne (g : TauCeti.SU2) :
    ((g * su2NegOne : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(g : Matrix (Fin 2) (Fin 2) ℂ) := by simp

theorem su2NegOne_mul (g : TauCeti.SU2) :
    ((su2NegOne * g : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(g : Matrix (Fin 2) (Fin 2) ℂ) := by simp

@[simp, grind =] theorem toSO3_su2NegOne : TauCeti.SU2.toSO3 su2NegOne = 1 :=
  (TauCeti.SU2.toSO3_eq_one_iff su2NegOne).mpr (Or.inr coe_su2NegOne)

namespace CocycleAction

/-- Projective `SU(2)` commutator sign: `σ ∈ {1, -1}` and
`map₀ (x + step₁) * map₁ x = σ * map₁ (x + step₀) * map₀ x` for all `x`. -/
def HasCommutatorSign (Φ : CocycleAction TauCeti.SU2) (σ : TauCeti.SU2) : Prop :=
  (σ = 1 ∨ σ = su2NegOne) ∧
    ∀ x : ℝ, Φ.map₀ (x + Φ.step₁) * Φ.map₁ x = σ * Φ.map₁ (x + Φ.step₀) * Φ.map₀ x

theorem hasCommutatorSign_def (Φ : CocycleAction TauCeti.SU2) (σ : TauCeti.SU2) :
    Φ.HasCommutatorSign σ = ((σ = 1 ∨ σ = su2NegOne) ∧
      ∀ x : ℝ, Φ.map₀ (x + Φ.step₁) * Φ.map₁ x =
        σ * Φ.map₁ (x + Φ.step₀) * Φ.map₀ x) := by rfl

theorem hasCommutatorSign_iff (Φ : CocycleAction TauCeti.SU2) (σ : TauCeti.SU2) :
    Φ.HasCommutatorSign σ ↔ (σ = 1 ∨ σ = su2NegOne) ∧
      ∀ x : ℝ, Φ.map₀ (x + Φ.step₁) * Φ.map₁ x = σ * Φ.map₁ (x + Φ.step₀) * Φ.map₀ x := Iff.rfl

private lemma central_sign_sq {σ : TauCeti.SU2} (hσ : σ = 1 ∨ σ = su2NegOne) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma central_sign_comm {σ : TauCeti.SU2} (hσ : σ = 1 ∨ σ = su2NegOne)
    (g : TauCeti.SU2) : g * σ = σ * g := by
  rcases hσ with rfl | rfl <;> [simp; exact su2NegOne_comm g]

/-- An antiperiodic `SU(2)` lift induces `HasCommutatorSign su2NegOne` on `(1, 1)` & `(α, At)`. -/
theorem hasCommutatorSign_of_hasAntiperiodicSU2Lift (α : ℝ) {At : ℝ → TauCeti.SU2}
    (hanti : Function.Antiperiodic (fun x ↦ (At x : Matrix (Fin 2) (Fin 2) ℂ)) 1) :
    (⟨1, fun _ ↦ 1, α, At⟩ : CocycleAction TauCeti.SU2).HasCommutatorSign su2NegOne :=
  ⟨Or.inr rfl, fun x ↦ Subtype.ext (by
    simpa [su2NegOne_mul] using (congrArg Neg.neg (hanti x)).symm)⟩

/-- `cfStep` preserves `HasCommutatorSign σ` for every `a : ℤ`. -/
theorem HasCommutatorSign.cfStep {Φ : CocycleAction TauCeti.SU2} {σ : TauCeti.SU2}
    (h : Φ.HasCommutatorSign σ) (a : ℤ) : (Φ.cfStep a).HasCommutatorSign σ := by
  refine ⟨h.1, fun x ↦ ?_⟩
  simp only [cfStep_step₀, cfStep_step₁, cfStep_map₀_apply, cfStep_map₁_apply]
  have hL : Φ.map₁ (x + (Φ.step₀ - (a : ℝ) * Φ.step₁)) *
      (cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₀) * Φ.map₀ x) =
      cocycleIterate Φ.step₁ Φ.map₁ (-a + 1) (x + Φ.step₀) * Φ.map₀ x := by
    rw [← mul_assoc, show x + (Φ.step₀ - (a : ℝ) * Φ.step₁) =
        (x + Φ.step₀) + ((-a : ℤ) : ℝ) * Φ.step₁ by push_cast; ring, ← cocycleIterate_add_one]
  have hR : cocycleIterate Φ.step₁ Φ.map₁ (-a) (x + Φ.step₁ + Φ.step₀) *
      Φ.map₀ (x + Φ.step₁) * Φ.map₁ x =
      σ * cocycleIterate Φ.step₁ Φ.map₁ (-a + 1) (x + Φ.step₀) * Φ.map₀ x := by
    rw [mul_assoc, h.2 x, ← mul_assoc _ (σ * _), ← mul_assoc _ σ, central_sign_comm h.1,
      mul_assoc σ, mul_assoc σ, ← cocycleIterate_one Φ.step₁ Φ.map₁ (x + Φ.step₀),
      show x + Φ.step₁ + Φ.step₀ = (x + Φ.step₀) + ((1 : ℤ) : ℝ) * Φ.step₁ by
        push_cast; ring, ← cocycleIterate_add, mul_assoc σ]
  rw [hL, show cocycleIterate Φ.step₁ Φ.map₁ (-a + 1) (x + Φ.step₀) * Φ.map₀ x =
      σ * (σ * cocycleIterate Φ.step₁ Φ.map₁ (-a + 1) (x + Φ.step₀) * Φ.map₀ x) by
    rw [← mul_assoc, ← mul_assoc, central_sign_sq h.1, one_mul], ← hR]; group

/-- Rescaling by `c ≠ 0` preserves `HasCommutatorSign σ`. -/
theorem HasCommutatorSign.rescale {Φ : CocycleAction TauCeti.SU2} {σ : TauCeti.SU2}
    (h : Φ.HasCommutatorSign σ) {c : ℝ} (hc : c ≠ 0) : (Φ.rescale c).HasCommutatorSign σ := by
  refine ⟨h.1, fun x ↦ ?_⟩
  simp only [rescale_step₀, rescale_step₁, rescale_map₀_apply, rescale_map₁_apply]
  rw [mul_add, mul_div_cancel₀ _ hc, mul_add, mul_div_cancel₀ _ hc]; exact h.2 (c * x)

/-- Simultaneous cocycle conjugation preserves `HasCommutatorSign σ`. -/
theorem HasCommutatorSign.conjugate {Φ : CocycleAction TauCeti.SU2} {σ : TauCeti.SU2}
    (h : Φ.HasCommutatorSign σ) (B : ℝ → TauCeti.SU2) :
    (Φ.conjugate B).HasCommutatorSign σ := by
  refine ⟨h.1, fun x ↦ ?_⟩
  simp only [conjugate_step₀, conjugate_step₁, conjugate_map₀_apply, conjugate_map₁_apply,
    conjugateCocycle_apply, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (Φ.map₀ _), h.2 x, add_right_comm x]; simp only [mul_assoc]
  rw [← mul_assoc (B _), central_sign_comm h.1, mul_assoc]

/-- Projecting a `HasCommutatorSign σ` action via `TauCeti.SU2.toSO3` gives a commuting `SO(3)`
action. -/
theorem HasCommutatorSign.commutes_toSO3 {Φ : CocycleAction TauCeti.SU2} {σ : TauCeti.SU2}
    (h : Φ.HasCommutatorSign σ) : Φ.toSO3.Commutes := fun x ↦ by
  have hσ : TauCeti.SU2.toSO3 σ = 1 := by rcases h.1 with rfl | rfl <;> simp
  simpa [map_mul, hσ] using congrArg TauCeti.SU2.toSO3 (h.2 x)

end CocycleAction

end ProjectiveSign

/-! ### Section 3: `2 × 2` `SU(2)` Classification of Almost Anti-Commuting Pairs -/

section SU2NormalForm

/-- Every element of `SU(2)` is conjugate in `SU(2)` to `TauCeti.SU2.torusExp θ` for some `θ`. -/
theorem su2_exists_diag_conj (X : TauCeti.SU2) :
    ∃ (P : TauCeti.SU2) (θ : ℝ), P * X * P⁻¹ = TauCeti.SU2.torusExp θ := by
  obtain ⟨θ, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp X
  obtain ⟨P, hP⟩ := isConj_iff.mp hconj; exact ⟨P, θ, hP⟩

private lemma su2AntiDiag_conj_torusExp (θ : ℝ) :
    su2AntiDiag * TauCeti.SU2.torusExp θ * su2AntiDiag⁻¹ = TauCeti.SU2.torusExp (-θ) := by
  rw [show TauCeti.SU2.torusExp θ = su2Geodesic 1 (θ / (2 * Real.pi)) by
      rw [su2Geodesic_def]; congr 1; field_simp [Real.two_pi_pos.ne'],
    show TauCeti.SU2.torusExp (-θ) = su2Geodesic 1 (-(θ / (2 * Real.pi))) by
      rw [su2Geodesic_def]; congr 1; field_simp [Real.two_pi_pos.ne'],
    su2AntiDiag_conj_su2Geodesic]

section L2OperatorNormalForm

open scoped Matrix.Norms.L2Operator

private lemma norm_coe_su2 (U : TauCeti.SU2) : ‖(U : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have hsq : ‖(U : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(U : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose, U.2.1.1,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  nlinarith [norm_nonneg (U : Matrix (Fin 2) (Fin 2) ℂ)]

private lemma norm_su2_mul_left (U : TauCeti.SU2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) * M‖ = ‖M‖ :=
  le_antisymm ((norm_mul_le _ _).trans (by rw [norm_coe_su2, one_mul])) <| by
    have h := (norm_mul_le ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * M)).trans (by rw [norm_coe_su2, one_mul])
    rwa [← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul] at h

private lemma norm_su2_mul_right (M : Matrix (Fin 2) (Fin 2) ℂ) (U : TauCeti.SU2) :
    ‖M * (U : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖M‖ :=
  le_antisymm ((norm_mul_le _ _).trans (by rw [norm_coe_su2, mul_one])) <| by
    have h := (norm_mul_le (M * (U : Matrix (Fin 2) (Fin 2) ℂ))
      ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)).trans (by rw [norm_coe_su2, mul_one])
    rwa [mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, mul_one] at h

/-- Entrywise `ℓ²`-operator norm bound for `2 × 2` complex matrices. -/
theorem norm_le_sum_entries_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M‖ ≤ ‖M 0 0‖ + ‖M 0 1‖ + ‖M 1 0‖ + ‖M 1 1‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : EuclideanSpace ℂ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M x
  have hsq : ‖y‖ ^ 2 = ‖y.ofLp 0‖ ^ 2 + ‖y.ofLp 1‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hy_sum : ‖y‖ ≤ ‖y.ofLp 0‖ + ‖y.ofLp 1‖ := (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp <|
    by nlinarith [norm_nonneg (y.ofLp 0), norm_nonneg (y.ofLp 1)]
  have hrow (i : Fin 2) : ‖y.ofLp i‖ ≤ (‖M i 0‖ + ‖M i 1‖) * ‖x‖ := by
    rw [show y.ofLp i = M i 0 * x.ofLp 0 + M i 1 * x.ofLp 1 by
      simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    refine (norm_add_le _ _).trans ?_
    simpa [norm_mul, add_mul] using add_le_add
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 1) (norm_nonneg _))
  linarith [hrow 0, hrow 1, hy_sum]

private lemma coe_su2_entries (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∧
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 = 1 := by
  have hadj := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_apply, Complex.star_def] using
      (congrFun (congrFun hadj 0) 0).symm
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      -starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    have h := congrFun (congrFun hadj 0) 1
    simp only [Matrix.star_apply, Complex.star_def, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    simpa using congrArg (starRingEnd ℂ) h
  have hu : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have h00 := congrArg Complex.re (congrFun (congrFun hu 0) 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re,
    Complex.normSq_eq_norm_sq] at h00
  exact ⟨h11, h10, h00⟩

private lemma coe_su2Geodesic_half_half :
    (su2Geodesic (1 / 2) (1 / 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.I, -Complex.I] := by
  rw [coe_su2Geodesic]; congr 1; ext i; fin_cases i <;> [
    rw [show ((2 * Real.pi * (1 / 2) * (1 / 2) : ℝ) : ℂ) * Complex.I =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I];
    rw [show -(((2 * Real.pi * (1 / 2) * (1 / 2) : ℝ) : ℂ) * Complex.I) =
        ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]] <;>
    simp [Complex.ofReal_div, Complex.ofReal_neg]

/-- Quantitative normal form for almost anti-commuting pairs `(X, Y)` in `SU(2)`. -/
theorem su2_almost_antiCommute_normalForm {X Y : TauCeti.SU2} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hanti : ‖(X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ) +
      (Y : Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ε) :
    ∃ P : TauCeti.SU2,
      ‖((P * X * P⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) -
        (su2Geodesic (1 / 2) (1 / 2) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 8 * ε ∧
      ‖((P * Y * P⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) -
        (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 8 * ε := by
  obtain ⟨P₀, θ₀, hP₀⟩ := su2_exists_diag_conj X
  have hP₁ : ∃ (P₁ : TauCeti.SU2) (θ : ℝ),
      P₁ * X * P₁⁻¹ = TauCeti.SU2.torusExp θ ∧ 0 ≤ (Circle.exp θ : ℂ).im := by
    by_cases him : 0 ≤ (Circle.exp θ₀ : ℂ).im
    · exact ⟨P₀, θ₀, hP₀, him⟩
    · refine ⟨su2AntiDiag * P₀, -θ₀, by rw [show (su2AntiDiag * P₀) * X * (su2AntiDiag * P₀)⁻¹ =
          su2AntiDiag * (P₀ * X * P₀⁻¹) * su2AntiDiag⁻¹ by group, hP₀, su2AntiDiag_conj_torusExp],
        ?_⟩
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him; linarith
  obtain ⟨P₁, θ, hX₁, hzim⟩ := hP₁
  set X₁ : TauCeti.SU2 := P₁ * X * P₁⁻¹; set Y₁ : TauCeti.SU2 := P₁ * Y * P₁⁻¹
  set z : ℂ := (Circle.exp θ : ℂ)
  set S : Matrix (Fin 2) (Fin 2) ℂ :=
    (X₁ : Matrix (Fin 2) (Fin 2) ℂ) * (Y₁ : Matrix (Fin 2) (Fin 2) ℂ) +
    (Y₁ : Matrix (Fin 2) (Fin 2) ℂ) * (X₁ : Matrix (Fin 2) (Fin 2) ℂ)
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz_inv : z⁻¹ = starRingEnd ℂ z := by
    simpa [z, Complex.star_def, Circle.coe_inv] using Circle.coe_inv_eq_conj (Circle.exp θ)
  have hanti₁ : ‖S‖ ≤ ε := by
    rw [show S = (P₁ : Matrix (Fin 2) (Fin 2) ℂ) * ((X : Matrix (Fin 2) (Fin 2) ℂ) *
        (Y : Matrix (Fin 2) (Fin 2) ℂ) + (Y : Matrix (Fin 2) (Fin 2) ℂ) *
        (X : Matrix (Fin 2) (Fin 2) ℂ)) * ((P₁⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) by
      dsimp only [S]
      rw [← Submonoid.coe_mul, show X₁ * Y₁ = P₁ * (X * Y) * P₁⁻¹ by simp only [X₁, Y₁]; group,
        ← Submonoid.coe_mul, show Y₁ * X₁ = P₁ * (Y * X) * P₁⁻¹ by simp only [X₁, Y₁]; group]
      simp only [Submonoid.coe_mul, mul_add, add_mul, mul_assoc],
      norm_su2_mul_right, norm_su2_mul_left]; exact hanti
  have hdiag_torus (t : ℝ) : (TauCeti.SU2.torusExp t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(Circle.exp t : ℂ), (Circle.exp t : ℂ)⁻¹] := by
    rw [TauCeti.SU2.coe_torusExp]; congr 1; ext i; fin_cases i <;>
      simp [Circle.coe_exp, Complex.exp_neg]
  set a : ℂ := (Y₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b : ℂ := (Y₁ : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  obtain ⟨hY11, hY10, hrow⟩ := coe_su2_entries Y₁
  have hX₁_mat : (X₁ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![z, z⁻¹] := by
    simpa [z] using hX₁ ▸ hdiag_torus θ
  have ha_bd : ‖a‖ ≤ ε / 2 := by
    have h00 := Matrix.norm_apply_le_l2_opNorm S 0 0
    rw [show S 0 0 = 2 * z * a by dsimp only [S]; rw [Matrix.add_apply, hX₁_mat,
      Matrix.diagonal_mul, Matrix.mul_diagonal]; simp [a]; ring, norm_mul, norm_mul,
      Complex.norm_ofNat, hz_norm, mul_one] at h00
    linarith [h00.trans hanti₁]
  have hb_sq : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith [hrow]
  have hb_ge : 1 / Real.sqrt 2 ≤ ‖b‖ := (sq_le_sq₀ (by positivity) (norm_nonneg b)).mp <| by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, hb_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg a) (by linarith : ‖a‖ ≤ 1 / 8) 2]
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hb_ge
  have hz_sum_bd : ‖z + z⁻¹‖ * ‖b‖ ≤ ε := by
    have h01 := Matrix.norm_apply_le_l2_opNorm S 0 1
    rw [show S 0 1 = (z + z⁻¹) * b by dsimp only [S]; rw [Matrix.add_apply, hX₁_mat,
      Matrix.diagonal_mul, Matrix.mul_diagonal]; simp [b]; ring, norm_mul] at h01
    exact h01.trans hanti₁
  have hz_add_I : Real.sqrt 2 ≤ ‖z + Complex.I‖ := by
    have hzsq : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz_norm, one_pow]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp <| by
      rw [Real.sq_sqrt zero_le_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]; nlinarith
  have hz_sub_I : ‖z - Complex.I‖ ≤ ε := by
    have hprod : ‖z - Complex.I‖ * ‖z + Complex.I‖ = ‖z + z⁻¹‖ := by
      rw [← norm_mul, show (z - Complex.I) * (z + Complex.I) = z * (z + z⁻¹) by
        have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero (Circle.exp θ))
        linear_combination -hzz - Complex.I_sq, norm_mul, hz_norm, one_mul]
    have h3 := (mul_le_mul_of_nonneg_left (show Real.sqrt 2 * ‖z - Complex.I‖ ≤ ‖z + z⁻¹‖ by
      rw [mul_comm, ← hprod]; exact mul_le_mul_of_nonneg_left hz_add_I (norm_nonneg _))
      (by positivity)).trans (show (1 / Real.sqrt 2) * ‖z + z⁻¹‖ ≤ ε by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hb_ge (norm_nonneg _)).trans hz_sum_bd)
    rwa [← mul_assoc, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two), one_mul] at h3
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective ⟨(‖b‖ : ℂ)⁻¹ * b, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
      inv_mul_cancel₀ hb_pos.ne'])⟩
  let D : TauCeti.SU2 := TauCeti.SU2.torusExp (-φ / 2)
  refine ⟨D * P₁, ?_, ?_⟩
  · have hDX : D * P₁ * X * (D * P₁)⁻¹ = TauCeti.SU2.torusExp θ := by
      rw [show D * P₁ * X * (D * P₁)⁻¹ = D * X₁ * D⁻¹ by simp only [X₁]; group, hX₁]
      dsimp only [D]; rw [← TauCeti.SU2.torusExp_neg, ← TauCeti.SU2.torusExp_add,
        ← TauCeti.SU2.torusExp_add]; congr 1; ring
    rw [hDX, TauCeti.SU2.coe_torusExp, coe_su2Geodesic_half_half, Matrix.diagonal_sub,
      show (fun i : Fin 2 ↦ ![Complex.exp ((θ : ℂ) * Complex.I),
        Complex.exp (-((θ : ℂ) * Complex.I))] i - ![Complex.I, -Complex.I] i) =
        ![z - Complex.I, starRingEnd ℂ (z - Complex.I)] by
        ext i; fin_cases i
        · simp [z, Circle.coe_exp]
        · change Complex.exp (-((θ : ℂ) * Complex.I)) - (-Complex.I) =
            starRingEnd ℂ (z - Complex.I)
          rw [show Complex.exp (-((θ : ℂ) * Complex.I)) = z⁻¹ by
            simp [z, Circle.coe_exp, Complex.exp_neg], hz_inv, map_sub, Complex.conj_I],
      Matrix.l2_opNorm_diagonal]
    have hnorm : ‖![z - Complex.I, starRingEnd ℂ (z - Complex.I)]‖ ≤ ‖z - Complex.I‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        fin_cases i <;> [exact le_rfl; exact (Complex.norm_conj _).le]
    linarith [hnorm.trans hz_sub_I]
  · set w : ℂ := (Circle.exp (-φ / 2) : ℂ)
    have hw0 : w ≠ 0 := Circle.coe_ne_zero _
    have hw_inv : w⁻¹ = starRingEnd ℂ w := by
      simpa [w, Complex.star_def, Circle.coe_inv] using
        Circle.coe_inv_eq_conj (Circle.exp (-φ / 2))
    have hw_sq : w ^ 2 * b = (‖b‖ : ℂ) := by
      have hexp : w ^ 2 = (Circle.exp φ : ℂ)⁻¹ := by
        rw [sq, ← Circle.coe_mul, ← Circle.exp_add, ← Circle.coe_inv]
        congr 2; rw [← Circle.exp_neg]; congr 1; ring
      rw [hexp, congrArg Subtype.val hφ, mul_inv_rev, inv_inv, mul_assoc, mul_left_comm,
        inv_mul_cancel₀ (norm_pos_iff.mp hb_pos), mul_one]
    have hDY : ((D * P₁ * Y * (D * P₁)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![a, (‖b‖ : ℂ)], ![-(‖b‖ : ℂ), starRingEnd ℂ a]] := by
      rw [show D * P₁ * Y * (D * P₁)⁻¹ = D * Y₁ * D⁻¹ by simp only [Y₁]; group,
        Submonoid.coe_mul, Submonoid.coe_mul, hdiag_torus (-φ / 2),
        show (D⁻¹ : TauCeti.SU2) = TauCeti.SU2.torusExp (φ / 2) by
          dsimp only [D]; rw [← TauCeti.SU2.torusExp_neg]; congr 1; ring,
        hdiag_torus (φ / 2), show (Circle.exp (φ / 2) : ℂ) = w⁻¹ by
          rw [show φ / 2 = -(-φ / 2) by ring, Circle.exp_neg, Circle.coe_inv], inv_inv]
      ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; fin_cases i <;> fin_cases j
      · change w * a * w⁻¹ = a; rw [mul_right_comm, mul_inv_cancel₀ hw0, one_mul]
      · change w * b * w = (‖b‖ : ℂ); rw [mul_right_comm, ← sq]; exact hw_sq
      · change w⁻¹ * (Y₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * w⁻¹ = -(‖b‖ : ℂ)
        have hconj : (starRingEnd ℂ w) ^ 2 * (-starRingEnd ℂ b) = -(‖b‖ : ℂ) := by
          have h := congrArg (starRingEnd ℂ) hw_sq
          simp only [map_mul, map_pow, Complex.conj_ofReal] at h; linear_combination -h
        rw [hY10, hw_inv, mul_right_comm, ← sq]; exact hconj
      · change w⁻¹ * (Y₁ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * w = starRingEnd ℂ a
        rw [hY11, mul_right_comm, inv_mul_cancel₀ hw0, one_mul]
    have hsub := norm_le_sum_entries_fin_two
      (((D * P₁ * Y * (D * P₁)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) -
        (su2AntiDiag : Matrix (Fin 2) (Fin 2) ℂ))
    rw [hDY, coe_su2AntiDiag] at hsub
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, Complex.norm_conj] at hsub
    have hb_le : ‖b‖ ≤ 1 := by nlinarith [hb_sq, sq_nonneg ‖a‖]
    have hnb : ‖(‖b‖ : ℂ) - 1‖ = 1 - ‖b‖ := by
      rw [show (‖b‖ : ℂ) - 1 = ((‖b‖ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    have hnnb : ‖-(‖b‖ : ℂ) - -1‖ = 1 - ‖b‖ := by
      rw [show -(‖b‖ : ℂ) - -1 = -((‖b‖ : ℂ) - 1) by ring, norm_neg, hnb]
    have : 1 - ‖b‖ ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
    have : ‖a‖ ^ 2 ≤ ε := by nlinarith [norm_nonneg a]
    rw [hnb, hnnb] at hsub; rw [← hDY, ← coe_su2AntiDiag] at hsub; linarith

end L2OperatorNormalForm

end SU2NormalForm

/-! ### Section 4: $C^r$ Polynomial Growth of `cocycleIterate` -/

section CocycleIteratedDeriv

open scoped Matrix.Norms.L2Operator

private lemma norm_coe_so3 (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
  have hsq : ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ * ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose, U.2.1.1,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  nlinarith [norm_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ)]

private lemma norm_so3_mul_left (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : ‖(U : Matrix (Fin 3) (Fin 3) ℝ) * M‖ = ‖M‖ :=
  le_antisymm ((norm_mul_le _ _).trans (by rw [norm_coe_so3, one_mul])) <| by
    have h := (norm_mul_le ((U⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) ((U : Matrix (Fin 3) (Fin 3) ℝ) * M)).trans
      (by rw [norm_coe_so3, one_mul])
    rwa [← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul] at h

private noncomputable def transposeLI :
    Matrix (Fin 3) (Fin 3) ℝ →ₗᵢ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun M := Mᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma norm_iteratedDeriv_cocycleIterate_neg_eq {p : ℝ} {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A)
    (r n : ℕ) (x : ℝ) :
    ‖iteratedDeriv r (fun y ↦ (↑(cocycleIterate α A (-(n : ℤ)) y) :
        Matrix (Fin 3) (Fin 3) ℝ)) x‖ =
      ‖iteratedDeriv r (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) :
        Matrix (Fin 3) (Fin 3) ℝ)) (x + -((n : ℝ) * α))‖ := by
  have hfun : (fun y ↦ (↑(cocycleIterate α A (-(n : ℤ)) y) : Matrix (Fin 3) (Fin 3) ℝ)) =
      transposeLI ∘ fun y ↦ (↑(cocycleIterate α A (n : ℤ) (y + -((n : ℝ) * α))) :
        Matrix (Fin 3) (Fin 3) ℝ) := by
    ext y i j; rw [cocycleIterate_neg_natCast]; simp [transposeLI, sub_eq_add_neg]; rfl
  have hcd : ContDiffAt ℝ r (fun y ↦ (↑(cocycleIterate α A (n : ℤ) (y + -((n : ℝ) * α))) :
      Matrix (Fin 3) (Fin 3) ℝ)) x :=
    (((hA.cocycleIterate α _).contDiff.comp (contDiff_id.add contDiff_const)).of_le
      (by simp)).contDiffAt
  rw [hfun, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    transposeLI.norm_iteratedFDeriv_comp_left hcd le_rfl,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, congrFun (iteratedDeriv_comp_add_const r
      (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) (-((n : ℝ) * α))) x]

private lemma norm_iteratedDeriv_periodic_bound {p : ℝ} (hp : 0 < p)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      ‖iteratedDeriv j (fun y ↦ (A y : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤ K := by
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ (A y : Matrix (Fin 3) (Fin 3) ℝ)
  let g : ℝ → ℝ := fun x ↦ ‖iteratedDeriv j f x‖
  have hg_per : Function.Periodic g p := fun x ↦ by
    have hfun : (fun y ↦ f (y + p)) = f := funext fun y ↦ congrArg Subtype.val (hA.periodic y)
    dsimp only [g]; rw [← congrFun (iteratedDeriv_comp_add_const j f p) x, hfun]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image
    (Continuous.norm (hA.contDiff.continuous_iteratedDeriv j (by simp)))).bddAbove
  refine ⟨max 1 M, by positivity, fun x ↦ ?_⟩
  let t : ℝ := Int.fract (x / p) * p
  have hgx : g x = g t := by
    rw [show x = t + (⌊x / p⌋ : ℤ) * p by
      dsimp only [t]; rw [Int.fract, sub_mul, div_mul_cancel₀ _ hp.ne']; ring]
    simpa [zsmul_eq_mul] using hg_per.zsmul ⌊x / p⌋ t
  change g x ≤ max 1 M; rw [hgx]
  exact (hM ⟨t, ⟨mul_nonneg (Int.fract_nonneg _) hp.le,
    mul_le_of_le_one_left hp.le (Int.fract_lt_one _).le⟩, rfl⟩).trans (le_max_right 1 M)

private lemma norm_iteratedDeriv_cocycleIterate_nat_le {p : ℝ} (hp : 0 < p)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A) :
    ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (n : ℕ) (x : ℝ),
      ‖iteratedDeriv r (fun y ↦ (↑(cocycleIterate α A (n : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤
        C * ((n : ℝ) + 1) ^ r := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | s
    · exact ⟨1, zero_lt_one, fun α n x ↦ by
        simpa using (norm_coe_so3 (cocycleIterate α A (n : ℤ) x)).le⟩
    · choose Csub hCsub_pos hCsub using fun i (hi : i < s + 1) ↦ ih i hi
      choose K hK_pos hK using fun j ↦ norm_iteratedDeriv_periodic_bound hp hA j
      let D : ℝ := max 1 (∑ i ∈ Finset.range (s + 1),
        ((s + 1).choose (i + 1) : ℝ) * K (i + 1) * Csub (s - i) (by omega))
      have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨D, hD_pos, fun α n ↦ ?_⟩
      let F : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
        fun k y ↦ (↑(cocycleIterate α A (k : ℤ) y) : Matrix (Fin 3) (Fin 3) ℝ)
      let B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ (A y : Matrix (Fin 3) (Fin 3) ℝ)
      have hstep : ∀ k x, ‖iteratedDeriv (s + 1) (F (k + 1)) x‖ ≤
          ‖iteratedDeriv (s + 1) (F k) x‖ + D * ((k : ℝ) + 1) ^ s := by
        intro k x; let Bsh : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ B (y + (k : ℝ) * α)
        have hF_fun : F (k + 1) = Bsh * F k := by
          ext y i j; simp [F, B, Bsh, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
            cocycleIterate_add_one]
        have hB_cd : ContDiffAt ℝ (s + 1) Bsh x :=
          ((hA.contDiff.comp (contDiff_id.add contDiff_const)).of_le (by simp)).contDiffAt
        have hF_cd : ContDiffAt ℝ (s + 1) (F k) x :=
          ((hA.cocycleIterate α (k : ℤ)).contDiff.of_le (by simp)).contDiffAt
        rw [hF_fun, iteratedDeriv_mul hB_cd hF_cd, Finset.sum_range_succ']
        have h0 : ‖((s + 1).choose 0 : Matrix (Fin 3) (Fin 3) ℝ) *
            iteratedDeriv 0 Bsh x * iteratedDeriv (s + 1 - 0) (F k) x‖ =
            ‖iteratedDeriv (s + 1) (F k) x‖ := by
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
            iteratedDeriv_zero]
          exact norm_so3_mul_left (A (x + (k : ℝ) * α)) _
        have hsum : ‖∑ i ∈ Finset.range (s + 1),
            ((s + 1).choose (i + 1) : Matrix (Fin 3) (Fin 3) ℝ) *
              iteratedDeriv (i + 1) Bsh x * iteratedDeriv (s + 1 - (i + 1)) (F k) x‖ ≤
            D * ((k : ℝ) + 1) ^ s := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (by positivity)))
          have hB_bd : ‖iteratedDeriv (i + 1) Bsh x‖ ≤ K (i + 1) := by
            rw [congrFun (iteratedDeriv_comp_add_const (i + 1) B ((k : ℝ) * α)) x]; exact hK _ _
          have hF_bd : ‖iteratedDeriv (s - i) (F k) x‖ ≤
              Csub (s - i) (by omega) * ((k : ℝ) + 1) ^ s :=
            (hCsub (s - i) (by omega) α k x).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.sub_le s i))
              (hCsub_pos _ _).le)
          rw [Nat.succ_sub_succ_eq_sub, mul_assoc, ← nsmul_eq_mul]
          refine norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul hB_bd hF_bd (norm_nonneg _) (hK_pos _).le))
            (Nat.cast_nonneg _)).trans_eq (by ring))
        exact (norm_add_le _ _).trans (by rw [add_comm]; exact add_le_add h0.le hsum)
      have hind : ∀ k x, ‖iteratedDeriv (s + 1) (F k) x‖ ≤ (k : ℝ) * D * ((k : ℝ) + 1) ^ s := by
        intro k; induction k with
        | zero =>
          intro x; rw [show F 0 = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) by
            ext y i j; simp [F], iteratedDeriv_const]; simp
        | succ k ihk =>
          intro x
          have h1 : ‖iteratedDeriv (s + 1) (F (k + 1)) x‖ ≤
              ((k + 1 : ℕ) : ℝ) * D * ((k : ℝ) + 1) ^ s :=
            ((hstep k x).trans (add_le_add (ihk x) le_rfl)).trans_eq (by push_cast; ring)
          have hpow : ((k : ℝ) + 1) ^ s ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ s :=
            pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg k) zero_le_one) (by push_cast; linarith) s
          exact h1.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hD_pos.le))
      intro x
      have hle : (n : ℝ) * D * ((n : ℝ) + 1) ^ s ≤ ((n : ℝ) + 1) * D * ((n : ℝ) + 1) ^ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hD_pos.le) (by positivity)
      exact (hind n x).trans (hle.trans_eq (by rw [pow_succ']; ring))

/-- Polynomial growth `O((|m| + 1)^r)` in `C^r` for two-sided cocycle iterates of any smooth
`p`-periodic `SO(3)` cocycle (`0 < p`), uniform over all frequencies `α : ℝ` and `x : ℝ`. -/
theorem norm_iteratedDeriv_cocycleIterate_le {p : ℝ} (hp : 0 < p)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hA : IsSmoothPeriodicSO3 p A) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (m : ℤ) (x : ℝ),
      ‖iteratedDeriv r
        (fun y ↦ (↑(cocycleIterate α A m y) : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤
        C * ((m.natAbs : ℝ) + 1) ^ r := by
  obtain ⟨C, hC_pos, hnat⟩ := norm_iteratedDeriv_cocycleIterate_nat_le hp hA r
  refine ⟨C, hC_pos, fun α m x ↦ ?_⟩
  cases m with
  | ofNat n => simpa using hnat α n x
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by rfl,
      norm_iteratedDeriv_cocycleIterate_neg_eq hA r (k + 1) x, Int.natAbs_neg, Int.natAbs_natCast]
    exact hnat α (k + 1) _

end CocycleIteratedDeriv

/-! ### Section 5: Continued-Fraction Renormalization Sequence & Convergence -/

section CFRenormalization

/-- Continued-fraction rescaling sequence `Qₙ(α) = |q_{n-1} α - p_{n-1}|` with `Q₀(α) = 1`. -/
noncomputable def cfScaleQ (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => |(GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℝ) * α -
      (GenContFract.cfNumSeq (GenContFract.cfDigit α) n : ℝ)|

theorem cfScaleQ_def (α : ℝ) (n : ℕ) : cfScaleQ α n = match n with
    | 0 => 1
    | k + 1 => |(GenContFract.cfDenSeq (GenContFract.cfDigit α) k : ℝ) * α -
        (GenContFract.cfNumSeq (GenContFract.cfDigit α) k : ℝ)| := by cases n <;> rfl

@[simp, grind =] theorem cfScaleQ_zero (α : ℝ) : cfScaleQ α 0 = 1 := by rfl

@[simp, grind =] theorem cfScaleQ_succ (α : ℝ) (n : ℕ) : cfScaleQ α (n + 1) =
    |(GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℝ) * α -
      (GenContFract.cfNumSeq (GenContFract.cfDigit α) n : ℝ)| := by rfl

private lemma cfDigit_one_le {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) :
    ∀ k, 1 ≤ k → 1 ≤ GenContFract.cfDigit α k :=
  (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨h0.le, h1⟩).mp hα

private lemma iterate_gaussMap_pos {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (n : ℕ) : 0 < GenContFract.gaussMap^[n] α :=
  GenContFract.gaussMap_pos_of_mem_Ico ⟨h0.le, h1⟩ (cfDigit_one_le hα h0 h1 (n + 1) (by omega))

private lemma iterate_gaussMap_lt_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    GenContFract.gaussMap^[n] α < 1 :=
  (GenContFract.iterate_gaussMap_mem_Ico ⟨h0.le, h1⟩ n).2

private lemma iterate_gaussMap_succ {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (n : ℕ) : GenContFract.gaussMap^[n + 1] α =
      (1 - (GenContFract.cfDigit α (n + 1) : ℝ) * GenContFract.gaussMap^[n] α) /
        GenContFract.gaussMap^[n] α := by
  have ht := iterate_gaussMap_pos hα h0 h1 n
  have hmul := congrArg (· * GenContFract.gaussMap^[n] α)
    (GenContFract.gaussDigit_add_gaussMap (GenContFract.gaussMap^[n] α))
  rw [add_mul, inv_mul_cancel₀ ht.ne',
    ← GenContFract.cfDigit_succ_cast_real ⟨h0.le, h1⟩ n] at hmul
  rw [Function.iterate_succ_apply', eq_div_iff ht.ne']; linarith

/-- Positivity `0 < cfScaleQ α n` for irrational `α ∈ (0, 1)`. -/
theorem cfScaleQ_pos {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    0 < cfScaleQ α n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [cfScaleQ_succ, abs_pos, sub_ne_zero]; intro heq
    have hq : (GenContFract.cfDenSeq (GenContFract.cfDigit α) k : ℝ) ≠ 0 := by
      exact_mod_cast (GenContFract.cfDenSeq_pos (fun j hj _ ↦ cfDigit_one_le hα h0 h1 j hj)).ne'
    exact hα ⟨(GenContFract.cfNumSeq (GenContFract.cfDigit α) k : ℚ) /
      (GenContFract.cfDenSeq (GenContFract.cfDigit α) k : ℚ),
      by push_cast; exact (eq_div_of_mul_eq hq (by linarith)).symm⟩

/-- Exact signed error identity
`((-1)^n qₙ) α - ((-1)^n pₙ) = Q_{n+1}(α)` for irrational `α ∈ (0, 1)`. -/
theorem cfScaleQ_signed_eq {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ((-1 : ℤ) ^ n * (GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℤ) : ℝ) * α -
      ((-1 : ℤ) ^ n * (GenContFract.cfNumSeq (GenContFract.cfDigit α) n : ℤ) : ℝ) =
      cfScaleQ α (n + 1) := by
  have hd := cfDigit_one_le hα h0 h1
  cases n with
  | zero => simp [cfScaleQ_succ, abs_of_pos h0]
  | succ k =>
    have hsub := GenContFract.sub_cfNumSeq_div_cfDenSeq_eq_gaussMap ⟨h0.le, h1⟩
      (n := k + 1) (Nat.succ_pos k) (fun j hj _ ↦ hd j hj)
    rw [Nat.add_sub_cancel] at hsub
    set q := GenContFract.cfDenSeq (GenContFract.cfDigit α)
    set p := GenContFract.cfNumSeq (GenContFract.cfDigit α)
    have hq : (0 : ℝ) < q (k + 1) :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hd j hj)
    have ht1 := iterate_gaussMap_pos hα h0 h1 (k + 1)
    have hden : 0 < (q (k + 1) : ℝ) + GenContFract.gaussMap^[k + 1] α * q k := by positivity
    have hhmul := congrArg (· * (q (k + 1) : ℝ)) hsub
    rw [sub_mul, div_mul_cancel₀ _ hq.ne'] at hhmul
    have hpos : 0 < (-1 : ℝ) ^ (k + 1) * ((q (k + 1) : ℝ) * α - p (k + 1)) := by
      have hdiff : (q (k + 1) : ℝ) * α - p (k + 1) = (-1 : ℝ) ^ (k + 1) *
          GenContFract.gaussMap^[k + 1] α /
            ((q (k + 1) : ℝ) + GenContFract.gaussMap^[k + 1] α * q k) := by
        rw [mul_comm _ α, hhmul]; field_simp [hq.ne', hden.ne']
      rw [hdiff, ← mul_div_assoc', ← mul_assoc, ← pow_add,
        show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
      exact div_pos ht1 hden
    rw [show ((-1 : ℤ) ^ (k + 1) * (q (k + 1) : ℤ) : ℝ) * α -
        ((-1 : ℤ) ^ (k + 1) * (p (k + 1) : ℤ) : ℝ) =
        (-1 : ℝ) ^ (k + 1) * ((q (k + 1) : ℝ) * α - p (k + 1)) by push_cast; ring,
      cfScaleQ_succ, ← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Gauss-map recurrence `Q_{n+1}(α) = Tⁿ(α) * Qₙ(α)` for irrational `α ∈ (0, 1)`. -/
theorem cfScaleQ_succ_eq_gaussMap_mul {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (n : ℕ) : cfScaleQ α (n + 1) = GenContFract.gaussMap^[n] α * cfScaleQ α n := by
  have hd := cfDigit_one_le hα h0 h1
  cases n with
  | zero => simp [cfScaleQ_succ, abs_of_pos h0]
  | succ k =>
    have hmob := GenContFract.eq_mobius_gaussMap ⟨h0.le, h1⟩ (n := k + 1) (Nat.succ_pos k)
      (fun j hj _ ↦ hd j hj)
    rw [Nat.add_sub_cancel] at hmob
    set q := GenContFract.cfDenSeq (GenContFract.cfDigit α)
    set p := GenContFract.cfNumSeq (GenContFract.cfDigit α)
    have hq1 : (0 : ℝ) < q (k + 1) :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hd j hj)
    have ht := iterate_gaussMap_pos hα h0 h1 (k + 1)
    have hcross := (eq_div_iff (show 0 < (q (k + 1) : ℝ) +
      GenContFract.gaussMap^[k + 1] α * q k by positivity).ne').mp hmob
    rw [cfScaleQ_succ, show (q (k + 1) : ℝ) * α - p (k + 1) =
        -(GenContFract.gaussMap^[k + 1] α * ((q k : ℝ) * α - p k)) by linarith,
      abs_neg, abs_mul, abs_of_pos ht, cfScaleQ_succ]

/-- Fundamental Diophantine product bound `qₙ * Qₙ(α) ≤ 1` for irrational `α ∈ (0, 1)`. -/
theorem cfDenSeq_mul_cfScaleQ_le_one {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (n : ℕ) : (GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℝ) * cfScaleQ α n ≤ 1 := by
  have hd := cfDigit_one_le hα h0 h1
  cases n with
  | zero => simp
  | succ k =>
    have hlt := GenContFract.abs_infEvalInt_sub_finEvalInt_lt 0 hd k
    rw [← GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨h0.le, h1⟩ hd,
      GenContFract.finEvalInt_eq_div 0 (a := GenContFract.cfDigit α) (n := k)
        (fun j hj _ ↦ hd j hj),
      show GenContFract.cfNumSeqInt 0 (GenContFract.cfDigit α) k =
          (GenContFract.cfNumSeq (GenContFract.cfDigit α) k : ℤ) by
        rw [show (0 : ℤ) = (GenContFract.cfDigit α 0 : ℤ) by simp,
          GenContFract.cfNumSeqInt_natCast],
      Int.cast_natCast] at hlt
    set q := GenContFract.cfDenSeq (GenContFract.cfDigit α)
    set p := GenContFract.cfNumSeq (GenContFract.cfDigit α)
    have hqk : (0 : ℝ) < q k := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hd j hj)
    have hqk1 : (0 : ℝ) < q (k + 1) :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ hd j hj)
    have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hqk1 hqk)
    have hq_abs : (q k : ℝ) * |α - (p k : ℝ) / q k| = cfScaleQ α (k + 1) := by
      conv_lhs => arg 1; rw [← abs_of_pos hqk]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hqk.ne', cfScaleQ_succ]
    rw [mul_assoc, hq_abs, show (q (k + 1) : ℝ) * q k * (1 / ((q k : ℝ) * q (k + 1))) = 1 by
      field_simp [hqk.ne', hqk1.ne']] at hmul
    exact hmul.le

/-- Monotonicity `q_{n-1} ≤ qₙ` for `n ≥ 1` and irrational `α ∈ (0, 1)`. -/
theorem cfDenSeq_pred_le_cfDenSeq {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {n : ℕ} (_hn : 1 ≤ n) :
    GenContFract.cfDenSeq (GenContFract.cfDigit α) (n - 1) ≤
      GenContFract.cfDenSeq (GenContFract.cfDigit α) n :=
  GenContFract.cfDenSeq_mono (fun j hj _ ↦ cfDigit_one_le hα h0 h1 j hj) (Nat.sub_le n 1)

theorem cfScaleQ_le_one {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    cfScaleQ α n ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [cfScaleQ_succ_eq_gaussMap_mul hα h0 h1]
    exact (mul_le_of_le_one_left (cfScaleQ_pos hα h0 h1 k).le
      (iterate_gaussMap_lt_one h0 h1 k).le).trans ih

private lemma cfDenSeq_mul_cfScaleQ_succ_le_one {α : ℝ} (hα : Irrational α) (h0 : 0 < α)
    (h1 : α < 1) (k : ℕ) :
    (GenContFract.cfDenSeq (GenContFract.cfDigit α) k : ℝ) * cfScaleQ α (k + 1) ≤ 1 := by
  rw [cfScaleQ_succ_eq_gaussMap_mul hα h0 h1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (cfScaleQ_pos hα h0 h1 k).le
    (iterate_gaussMap_lt_one h0 h1 k).le) (Nat.cast_nonneg _)).trans
    (cfDenSeq_mul_cfScaleQ_le_one hα h0 h1 k)

/-- The `n`-th continued-fraction renormalized `SO(3)` cocycle action at frequency `α`. -/
noncomputable def renormalizedAction (α : ℝ)
    (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (n : ℕ) :
    CocycleAction (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  step₀ := 1
  map₀ := fun x ↦ cocycleIterate α A (if n = 0 then 0 else (-1 : ℤ) ^ (n - 1) *
    (GenContFract.cfDenSeq (GenContFract.cfDigit α) (n - 1) : ℤ)) (cfScaleQ α n * x)
  step₁ := GenContFract.gaussMap^[n] α
  map₁ := fun x ↦ cocycleIterate α A ((-1 : ℤ) ^ n *
    (GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℤ)) (cfScaleQ α n * x)

section
variable (α : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (n : ℕ)
theorem renormalizedAction_def : renormalizedAction α A n =
    ⟨1, fun x ↦ cocycleIterate α A (if n = 0 then 0 else (-1 : ℤ) ^ (n - 1) *
        (GenContFract.cfDenSeq (GenContFract.cfDigit α) (n - 1) : ℤ)) (cfScaleQ α n * x),
      GenContFract.gaussMap^[n] α, fun x ↦ cocycleIterate α A ((-1 : ℤ) ^ n *
        (GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℤ)) (cfScaleQ α n * x)⟩ := by rfl

@[simp, grind =] theorem renormalizedAction_step₀ : (renormalizedAction α A n).step₀ = 1 := by rfl

theorem renormalizedAction_map₀ : (renormalizedAction α A n).map₀ = fun x ↦ cocycleIterate α A
    (if n = 0 then 0 else (-1 : ℤ) ^ (n - 1) *
      (GenContFract.cfDenSeq (GenContFract.cfDigit α) (n - 1) : ℤ)) (cfScaleQ α n * x) := by rfl

@[simp, grind =] theorem renormalizedAction_map₀_apply (x : ℝ) :
    (renormalizedAction α A n).map₀ x = cocycleIterate α A (if n = 0 then 0 else
      (-1 : ℤ) ^ (n - 1) * (GenContFract.cfDenSeq (GenContFract.cfDigit α) (n - 1) : ℤ))
      (cfScaleQ α n * x) := by rfl

@[simp, grind =] theorem renormalizedAction_step₁ :
    (renormalizedAction α A n).step₁ = GenContFract.gaussMap^[n] α := by rfl

theorem renormalizedAction_map₁ : (renormalizedAction α A n).map₁ = fun x ↦ cocycleIterate α A
    ((-1 : ℤ) ^ n * (GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℤ))
    (cfScaleQ α n * x) := by rfl

@[simp, grind =] theorem renormalizedAction_map₁_apply (x : ℝ) :
    (renormalizedAction α A n).map₁ x = cocycleIterate α A ((-1 : ℤ) ^ n *
      (GenContFract.cfDenSeq (GenContFract.cfDigit α) n : ℤ)) (cfScaleQ α n * x) := by rfl
end

/-- At `n = 0`, `renormalizedAction α A 0` coincides with `CocycleAction.ofPeriodic α A`. -/
theorem renormalizedAction_zero (α : ℝ) (A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    renormalizedAction α A 0 = CocycleAction.ofPeriodic α A :=
  CocycleAction.ext rfl (funext fun _ ↦ by simp) rfl (funext fun _ ↦ by simp)

private lemma cocycleIterate_neg {G : Type*} [Group G] (α : ℝ) (A : ℝ → G) (m : ℤ) (x : ℝ) :
    cocycleIterate α A (-m) x = (cocycleIterate α A m (x - (m : ℝ) * α))⁻¹ := by
  have h := cocycleIterate_add α A m (-m) x
  rw [add_neg_cancel, cocycleIterate_zero,
    show x + ((-m : ℤ) : ℝ) * α = x - (m : ℝ) * α by push_cast; ring] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma cocycleIterate_rescaled_eq {G : Type*} [Group G] (α : ℝ) {A : ℝ → G}
    (hper : Function.Periodic A 1) (k M : ℤ) (s t : ℝ)
    (hst : s * t = (k : ℝ) * α - (M : ℝ)) (j : ℤ) (z : ℝ) :
    cocycleIterate t (fun y ↦ cocycleIterate α A k (s * y)) j z =
      cocycleIterate α A (j * k) (s * z) := by
  have hper_shift (N m : ℤ) (w : ℝ) : cocycleIterate α A N (s * (w + (m : ℝ) * t)) =
      cocycleIterate α A N (s * w + ((m * k : ℤ) : ℝ) * α) := by
    rw [show s * (w + (m : ℝ) * t) = s * w + (m : ℝ) * (s * t) by ring, hst,
      show s * w + (m : ℝ) * ((k : ℝ) * α - (M : ℝ)) = (s * w + ((m * k : ℤ) : ℝ) * α) +
        (-(m * M) : ℤ) • (1 : ℝ) by simp only [zsmul_eq_mul, mul_one]; push_cast; ring]
    exact (cocycleIterate_periodic α hper N).zsmul (-(m * M)) _
  have hnat (u : ℕ) : ∀ w : ℝ, cocycleIterate t (fun y ↦ cocycleIterate α A k (s * y)) (u : ℤ) w =
      cocycleIterate α A ((u : ℤ) * k) (s * w) := by
    induction u with
    | zero => intro w; simp
    | succ u ih =>
      intro w; rw [Nat.cast_add, Nat.cast_one, cocycleIterate_add_one, ih w,
        show (((u : ℤ) + 1 : ℤ) * k) = k + (u : ℤ) * k by ring,
        cocycleIterate_add, ← hper_shift k (u : ℤ) w]
  cases j with
  | ofNat u => exact hnat u z
  | negSucc u =>
    rw [show Int.negSucc u = -((u + 1 : ℕ) : ℤ) by rfl, cocycleIterate_neg_natCast, hnat (u + 1),
      show -((u + 1 : ℕ) : ℤ) * k = -(((u + 1 : ℕ) : ℤ) * k) by ring, cocycleIterate_neg,
      show s * (z - ((u + 1 : ℕ) : ℝ) * t) =
        s * (z + ((-((u + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t) by push_cast; ring, hper_shift]
    congr 2; push_cast; ring

/-- Inductive renormalization relation: `renormalizedAction α A (n + 1)` is obtained from
`renormalizedAction α A n` by one `cfStep` at digit `cfDigit α (n + 1)` followed by rescaling by
`gaussMap^[n] α`. -/
theorem renormalizedAction_succ {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hper : Function.Periodic A 1)
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    renormalizedAction α A (n + 1) =
      ((renormalizedAction α A n).cfStep (GenContFract.cfDigit α (n + 1) : ℤ)).rescale
        (GenContFract.gaussMap^[n] α) := by
  let q := GenContFract.cfDenSeq (GenContFract.cfDigit α)
  let p := GenContFract.cfNumSeq (GenContFract.cfDigit α)
  have ht_pos := iterate_gaussMap_pos hα h0 h1 n
  have hQ_mul := cfScaleQ_succ_eq_gaussMap_mul hα h0 h1 n
  let k : ℤ := (-1 : ℤ) ^ n * (q n : ℤ); let M : ℤ := (-1 : ℤ) ^ n * (p n : ℤ)
  have hst : cfScaleQ α n * GenContFract.gaussMap^[n] α = (k : ℝ) * α - (M : ℝ) := by
    rw [mul_comm, ← hQ_mul]; simpa [k, M, q, p] using (cfScaleQ_signed_eq hα h0 h1 n).symm
  refine CocycleAction.ext (by simp [ht_pos.ne']) (funext fun x ↦ ?_)
    (iterate_gaussMap_succ hα h0 h1 n) (funext fun x ↦ ?_)
  · simp only [renormalizedAction_map₀_apply, CocycleAction.rescale_map₀_apply,
      CocycleAction.cfStep_map₀_apply, renormalizedAction_map₁_apply, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hQ_mul]
    congr 1; ring
  · simp only [renormalizedAction_map₁_apply, CocycleAction.rescale_map₁_apply,
      CocycleAction.cfStep_map₁_apply, renormalizedAction_step₁, renormalizedAction_step₀,
      renormalizedAction_map₁, renormalizedAction_map₀_apply]
    rw [cocycleIterate_rescaled_eq α hper k M (cfScaleQ α n) (GenContFract.gaussMap^[n] α) hst,
      show cfScaleQ α n * (GenContFract.gaussMap^[n] α * x) = cfScaleQ α (n + 1) * x by
        rw [← mul_assoc, mul_comm (cfScaleQ α n), ← hQ_mul],
      show cfScaleQ α n * (GenContFract.gaussMap^[n] α * x + 1) =
        cfScaleQ α (n + 1) * x + cfScaleQ α n by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (cfScaleQ α n), ← hQ_mul]]
    cases n with
    | zero =>
      simp only [↓reduceIte, cocycleIterate_zero, mul_one, cfScaleQ_zero]
      rw [cocycleIterate_periodic α hper _ (cfScaleQ α 1 * x)]
      congr 1; simp [k, q, GenContFract.cfDenSeq_one]
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      let m_prev : ℤ := (-1 : ℤ) ^ r * (q r : ℤ); let p_prev : ℤ := (-1 : ℤ) ^ r * (p r : ℤ)
      rw [show cfScaleQ α (r + 1) = (m_prev : ℝ) * α - (p_prev : ℝ) by
          simpa [m_prev, p_prev, q, p] using (cfScaleQ_signed_eq hα h0 h1 r).symm,
        show cfScaleQ α (r + 2) * x + ((m_prev : ℝ) * α - (p_prev : ℝ)) =
          (cfScaleQ α (r + 2) * x + (m_prev : ℝ) * α) + (-p_prev : ℤ) • (1 : ℝ) by
          simp only [zsmul_eq_mul, mul_one]; push_cast; ring,
        (cocycleIterate_periodic α hper _).zsmul (-p_prev) _, ← cocycleIterate_add]
      congr 1; simp only [k, m_prev, q, GenContFract.cfDenSeq_add_two]; push_cast
      rw [pow_succ (-1 : ℤ) (r + 1), pow_succ (-1 : ℤ) r]; ring

/-- Every renormalized cocycle action `renormalizedAction α A n` commutes when `A` is
`1`-periodic and `α ∈ (0, 1)` is irrational. -/
theorem renormalizedAction_commutes {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hper : Function.Periodic A 1)
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    (renormalizedAction α A n).Commutes := by
  induction n with
  | zero => rw [renormalizedAction_zero, CocycleAction.ofPeriodic_commutes_iff]; exact hper
  | succ n ih =>
    rw [renormalizedAction_succ hper hα h0 h1 n]
    exact CocycleAction.rescale_commutes (iterate_gaussMap_pos hα h0 h1 n).ne'
      (CocycleAction.cfStep_commutes _ ih)

private lemma continuous_cocycleIterate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (α : ℝ) {B : ℝ → G} (hB : Continuous B) (m : ℤ) :
    Continuous (cocycleIterate α B m) := by
  have hnat (n : ℕ) : Continuous (cocycleIterate α B (n : ℤ)) := by
    induction n with
    | zero =>
      have h0 : cocycleIterate α B ((0 : ℕ) : ℤ) = fun _ ↦ (1 : G) := funext fun x ↦ by simp
      rw [h0]; exact continuous_const
    | succ k ih =>
      have hs : cocycleIterate α B ((k + 1 : ℕ) : ℤ) =
          fun x ↦ B (x + (k : ℝ) * α) * cocycleIterate α B (k : ℤ) x :=
        funext fun x ↦ cocycleIterate_succ_natCast α B k x
      rw [hs]; exact (hB.comp (continuous_id.add continuous_const)).mul ih
  cases m with
  | ofNat n => exact hnat n
  | negSucc k =>
    have hneg : cocycleIterate α B (Int.negSucc k) =
        fun x ↦ (cocycleIterate α B ((k + 1 : ℕ) : ℤ) (x - ((k + 1 : ℕ) : ℝ) * α))⁻¹ :=
      funext fun x ↦ cocycleIterate_neg_natCast α B (k + 1) x
    rw [hneg]; exact ((hnat (k + 1)).comp (continuous_id.sub continuous_const)).inv

private lemma hasAntiperiodicSU2Lift_periodic {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hanti : HasAntiperiodicSU2Lift A) : Function.Periodic A 1 := by
  rw [hasAntiperiodicSU2Lift_def] at hanti; obtain ⟨At, _, hAt_lift, hAt_anti⟩ := hanti; intro x
  rw [← hAt_lift (x + 1), ← hAt_lift x, show At (x + 1) = su2NegOne * At x from
    Subtype.ext (by rw [su2NegOne_mul]; exact hAt_anti x), map_mul, toSO3_su2NegOne, one_mul]

/-- Every renormalized pair of an antiperiodic-lift `SO(3)` cocycle admits continuous `SU(2)`
lifts `Ft, Gt` satisfying `HasCommutatorSign su2NegOne`. -/
theorem renormalizedAction_hasSU2Lift_antiCommute {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hanti : HasAntiperiodicSU2Lift A) (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ (Ft Gt : ℝ → TauCeti.SU2), Continuous Ft ∧ Continuous Gt ∧
      (∀ x : ℝ, TauCeti.SU2.toSO3 (Ft x) = (renormalizedAction α A n).map₀ x) ∧
      (∀ x : ℝ, TauCeti.SU2.toSO3 (Gt x) = (renormalizedAction α A n).map₁ x) ∧
      (⟨1, Ft, GenContFract.gaussMap^[n] α, Gt⟩ : CocycleAction TauCeti.SU2).HasCommutatorSign
        su2NegOne := by
  have hper := hasAntiperiodicSU2Lift_periodic hanti
  have hex : ∀ m : ℕ, ∃ Ψ : CocycleAction TauCeti.SU2,
      Ψ.step₀ = 1 ∧ Ψ.step₁ = GenContFract.gaussMap^[m] α ∧ Continuous Ψ.map₀ ∧
      Continuous Ψ.map₁ ∧ Ψ.HasCommutatorSign su2NegOne ∧ Ψ.toSO3 = renormalizedAction α A m := by
    intro m; induction m with
    | zero =>
      rw [hasAntiperiodicSU2Lift_def] at hanti; obtain ⟨At, hcAt, hAt_lift, hAt_anti⟩ := hanti
      refine ⟨⟨1, fun _ ↦ 1, α, At⟩, rfl, rfl, continuous_const, hcAt,
        CocycleAction.hasCommutatorSign_of_hasAntiperiodicSU2Lift α hAt_anti, ?_⟩
      rw [renormalizedAction_zero]
      exact CocycleAction.ext rfl (funext fun _ ↦ by simp) rfl
        (funext fun x ↦ by simp [hAt_lift x])
    | succ k ih =>
      obtain ⟨Ψ, hs0, hs1, hc0, hc1, hsign, hto⟩ := ih
      have ht_pos := iterate_gaussMap_pos hα h0 h1 k
      let d : ℤ := (GenContFract.cfDigit α (k + 1) : ℤ)
      refine ⟨(Ψ.cfStep d).rescale (GenContFract.gaussMap^[k] α),
        by simp [hs1, ht_pos.ne'], ?_, hc1.comp (continuous_const.mul continuous_id),
        ((continuous_cocycleIterate Ψ.step₁ hc1 (-d)).comp
          ((continuous_const.mul continuous_id).add continuous_const)).mul
          (hc0.comp (continuous_const.mul continuous_id)),
        (hsign.cfStep d).rescale ht_pos.ne', by rw [renormalizedAction_succ hper hα h0 h1 k,
          ← hto, CocycleAction.toSO3_rescale, CocycleAction.toSO3_cfStep]⟩
      simp only [CocycleAction.rescale_step₁, CocycleAction.cfStep_step₁, hs0, hs1, d,
        Int.cast_natCast]
      exact (iterate_gaussMap_succ hα h0 h1 k).symm
  obtain ⟨Ψ, hs0, hs1, hc0, hc1, hsign, hto⟩ := hex n
  exact ⟨Ψ.map₀, Ψ.map₁, hc0, hc1, fun x ↦ by rw [← hto]; rfl,
    fun x ↦ by rw [← hto]; rfl, hs0 ▸ hs1 ▸ hsign⟩

section RenormalizedConvergence

open scoped Matrix.Norms.L2Operator

private lemma neg_one_pow_mul_abs (k n : ℕ) :
    (-1 : ℤ) ^ k * (n : ℤ) = (n : ℤ) ∨ (-1 : ℤ) ^ k * (n : ℤ) = -(n : ℤ) := by
  induction k with
  | zero => left; simp
  | succ k ih => rcases ih with h | h <;> [right; left] <;> simp [pow_succ, h]

private lemma tendsto_renormalizedAction_deriv_one {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : IsSmoothPeriodicSO3 1 A) (hdeg : HasZeroDegreeSO3 α A)
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) :
    Filter.Tendsto (fun n ↦ ⨆ x : ℝ, ‖iteratedDeriv 1
      (fun y ↦ ((renormalizedAction α A n).map₀ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun n ↦ ⨆ x : ℝ, ‖iteratedDeriv 1
      (fun y ↦ ((renormalizedAction α A n).map₁ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
      Filter.atTop (𝓝 0) := by
  rw [hasZeroDegreeSO3_def] at hdeg
  let q := GenContFract.cfDenSeq (GenContFract.cfDigit α)
  let F : ℤ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s y ↦ (↑(cocycleIterate α A s y) : Matrix (Fin 3) (Fin 3) ℝ)
  let ratio : ℕ → ℝ := fun m ↦ (⨆ z : ℝ, ‖deriv (F m) z‖) / (m : ℝ)
  have hratio : Filter.Tendsto (fun n ↦ ratio (q n)) Filter.atTop (𝓝 0) := hdeg.comp
    (Filter.tendsto_atTop_mono (fun n ↦ GenContFract.le_cfDenSeq fun j hj _ ↦
      cfDigit_one_le hα h0 h1 j hj) Filter.tendsto_id)
  have hbd_gen : ∀ (m : ℕ) (s : ℤ) (c : ℝ), 0 ≤ c → (m : ℝ) * c ≤ 1 →
      (s = (m : ℤ) ∨ s = -(m : ℤ)) →
      ⨆ x : ℝ, ‖iteratedDeriv 1 (fun y ↦ F s (c * y)) x‖ ≤ ratio m := by
    intro m s c hc0 hmc hs; refine ciSup_le fun x ↦ ?_
    rw [congrFun (iteratedDeriv_comp_const_smul ((hA.cocycleIterate α s).contDiff.of_le (by simp))
      c) x, norm_smul, pow_one, Real.norm_of_nonneg hc0, iteratedDeriv_one]
    have hder : ‖deriv (F s) (c * x)‖ ≤ ⨆ z : ℝ, ‖deriv (F m) z‖ := by
      rcases hs with rfl | rfl
      · exact le_ciSup (bddAbove_norm_deriv_cocycleIterate zero_lt_one α hA (m : ℤ)) _
      · rw [← iteratedDeriv_one, norm_iteratedDeriv_cocycleIterate_neg_eq hA 1 m _,
          iteratedDeriv_one]
        exact le_ciSup (bddAbove_norm_deriv_cocycleIterate zero_lt_one α hA (m : ℤ)) _
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases hs with rfl | rfl <;> simp [F, ratio]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hmul_le : c * ‖deriv (F s) (c * x)‖ ≤ c * ((m : ℝ) * ratio m) := by
        rw [show (m : ℝ) * ratio m = ⨆ z : ℝ, ‖deriv (F m) z‖ by
          dsimp only [ratio]; exact mul_div_cancel₀ _ hm_pos.ne']
        exact mul_le_mul_of_nonneg_left hder hc0
      have hratio_nn : 0 ≤ ratio m :=
        div_nonneg (Real.iSup_nonneg fun z ↦ norm_nonneg (deriv (F m) z)) hm_pos.le
      refine hmul_le.trans ?_
      rw [← mul_assoc, mul_comm c (m : ℝ)]
      exact (mul_le_mul_of_nonneg_right hmc hratio_nn).trans_eq (one_mul _)
  refine ⟨squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hratio.comp (Filter.tendsto_sub_atTop_nat 1)),
      squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hratio⟩
  · rcases n with _ | k
    · simpa [iteratedDeriv_const] using
        div_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Nat.cast_nonneg (α := ℝ) (q 0))
    · simpa [F, q] using hbd_gen (q k) ((-1 : ℤ) ^ k * (q k : ℤ)) (cfScaleQ α (k + 1))
        (cfScaleQ_pos hα h0 h1 (k + 1)).le (cfDenSeq_mul_cfScaleQ_succ_le_one hα h0 h1 k)
        (neg_one_pow_mul_abs k (q k))
  · simpa [F, q] using hbd_gen (q n) ((-1 : ℤ) ^ n * (q n : ℤ)) (cfScaleQ α n)
      (cfScaleQ_pos hα h0 h1 n).le (cfDenSeq_mul_cfScaleQ_le_one hα h0 h1 n)
      (neg_one_pow_mul_abs n (q n))

private lemma tendsto_higher_of_one_and_bound
    {F : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hF_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (F n))
    (hF_bdd : ∀ n j, 1 ≤ j → BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv j (F n) x‖))
    (hF_one : Filter.Tendsto (fun n ↦ ⨆ x : ℝ, ‖iteratedDeriv 1 (F n) x‖) Filter.atTop (𝓝 0))
    {r : ℕ} (hr : 1 ≤ r) {M : ℝ}
    (hF_hi : ∀ n x, ‖iteratedDeriv (2 * (r + 1)) (F n) x‖ ≤ M) :
    Filter.Tendsto (fun n ↦ ⨆ x : ℝ, ‖iteratedDeriv (r + 1) (F n) x‖) Filter.atTop (𝓝 0) := by
  have h1_ds : Filter.Tendsto (fun n ↦ derivSup 1 (F n)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ derivSup_nonneg 1 (F n)) (fun n ↦ derivSup_le fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact le_ciSup (hF_bdd n 1 le_rfl) x) hF_one
  have hsup_pow : Filter.Tendsto (fun n ↦ derivSup (r + 1) (F n) ^ (2 * r + 1))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ pow_nonneg (derivSup_nonneg _ _) _) (fun n ↦ ?_) (by
      simpa [zero_pow (Nat.succ_ne_zero r), mul_zero, zero_mul] using ((tendsto_const_nhds
        (x := (3 : ℝ) ^ (r * (r + 1) * (2 * r + 1)))).mul (h1_ds.pow (r + 1))).mul
        (tendsto_const_nhds (x := M ^ r)))
    have hlk := landau_kolmogorov_multistep (hF_cd n) (a := 1) (j := r + 1) (b := 2 * (r + 1))
      (fun k hk _ ↦ by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hF_bdd n k hk)
      (by omega) (by omega)
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show 2 * (r + 1) - (r + 1) = r + 1 by omega,
      show (r + 1) - 1 = r by omega] at hlk
    exact hlk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (derivSup_nonneg _ _)
      (derivSup_le fun x ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hF_hi n x) r)
      (mul_nonneg (by positivity) (pow_nonneg (derivSup_nonneg _ _) _)))
  have hrt := hsup_pow.rpow_const (p := (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) (Or.inr (by positivity))
  rw [Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))] at hrt
  refine squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ ciSup_le fun x ↦ by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact norm_iteratedFDeriv_le_derivSup (by
        simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hF_bdd n (r + 1) (by omega)) x)
    (hrt.congr fun n ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (derivSup_nonneg _ _),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : 2 * r + 1 ≠ 0)), Real.rpow_one])

/-- Every higher derivative `r + 1` (`r : ℕ`) of `(renormalizedAction α A n).map₀` and `.map₁`
converges uniformly on `ℝ` to `0` as `n → ∞` when `A` is smooth `1`-periodic with zero degree
and `α ∈ (0, 1)` is irrational. -/
theorem tendsto_renormalizedAction_iteratedDeriv {α : ℝ}
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : IsSmoothPeriodicSO3 1 A) (hdeg : HasZeroDegreeSO3 α A)
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (r : ℕ) :
    Filter.Tendsto (fun n ↦ ⨆ x : ℝ, ‖iteratedDeriv (r + 1)
      (fun y ↦ ((renormalizedAction α A n).map₀ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun n ↦ ⨆ x : ℝ, ‖iteratedDeriv (r + 1)
      (fun y ↦ ((renormalizedAction α A n).map₁ y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
      Filter.atTop (𝓝 0) := by
  obtain ⟨h1_0, h1_1⟩ := tendsto_renormalizedAction_deriv_one hA hdeg hα h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨h1_0, h1_1⟩
  · let q := GenContFract.cfDenSeq (GenContFract.cfDigit α)
    let m₀ : ℕ → ℤ := fun n ↦ if n = 0 then 0 else (-1 : ℤ) ^ (n - 1) * (q (n - 1) : ℤ)
    let m₁ : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ n * (q n : ℤ)
    let F : ℤ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun m y ↦ (↑(cocycleIterate α A m y) : Matrix (Fin 3) (Fin 3) ℝ)
    have hstep_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (m : ℤ),
        (m.natAbs : ℝ) * cfScaleQ α n ≤ 1 → ∀ x,
        ‖iteratedDeriv k (fun y ↦ F m (cfScaleQ α n * y)) x‖ ≤ C * 2 ^ k := by
      intro k; obtain ⟨C, hC_pos, hC⟩ := norm_iteratedDeriv_cocycleIterate_le zero_lt_one hA k
      refine ⟨C, hC_pos, fun n m hmQ x ↦ ?_⟩
      have hQp := cfScaleQ_pos hα h0 h1 n
      have hmul : cfScaleQ α n * ((m.natAbs : ℝ) + 1) ≤ 2 := by
        have := cfScaleQ_le_one hα h0 h1 n; linarith
      rw [congrFun (iteratedDeriv_comp_const_smul ((hA.cocycleIterate α m).contDiff.of_le
        (by simp)) (cfScaleQ α n)) x, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hQp]
      exact (mul_le_mul_of_nonneg_left (hC α m _) (pow_nonneg hQp.le _)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hQp.le (by positivity)) hmul k)
          hC_pos.le).trans_eq' (by rw [mul_pow]; ring))
    have hm₀_Q (n : ℕ) : ((m₀ n).natAbs : ℝ) * cfScaleQ α n ≤ 1 := by
      cases n with
      | zero => simp [m₀]
      | succ k => simpa [m₀, Int.natAbs_mul, Int.natAbs_pow] using
          cfDenSeq_mul_cfScaleQ_succ_le_one hα h0 h1 k
    have hm₁_Q (n : ℕ) : ((m₁ n).natAbs : ℝ) * cfScaleQ α n ≤ 1 := by
      simpa [m₁, Int.natAbs_mul, Int.natAbs_pow] using cfDenSeq_mul_cfScaleQ_le_one hα h0 h1 n
    obtain ⟨C_hi, _, hbd_hi⟩ := hstep_bd (2 * (r + 1))
    have hconv (m : ℕ → ℤ) (hmQ : ∀ n, ((m n).natAbs : ℝ) * cfScaleQ α n ≤ 1)
        (h1_m : Filter.Tendsto (fun n ↦ ⨆ x : ℝ,
          ‖iteratedDeriv 1 (fun y ↦ F (m n) (cfScaleQ α n * y)) x‖) Filter.atTop (𝓝 0)) :
        Filter.Tendsto (fun n ↦ ⨆ x : ℝ,
          ‖iteratedDeriv (r + 1) (fun y ↦ F (m n) (cfScaleQ α n * y)) x‖) Filter.atTop (𝓝 0) :=
      tendsto_higher_of_one_and_bound
        (fun n ↦ (hA.cocycleIterate α (m n)).contDiff.comp (contDiff_const.mul contDiff_id))
        (fun n k _ ↦ by
          obtain ⟨C, _, hC⟩ := hstep_bd k
          exact ⟨C * 2 ^ k, by rintro _ ⟨x, rfl⟩; exact hC n (m n) (hmQ n) x⟩)
        h1_m hr (fun n x ↦ hbd_hi n (m n) (hmQ n) x)
    exact ⟨hconv m₀ hm₀_Q h1_0, hconv m₁ hm₁_Q h1_1⟩

end RenormalizedConvergence

end CFRenormalization

end Dynamics
