module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Quotient
public import PaperLib.RepresentationTheory.Crystal.PathCrystal
public import PaperLib.RepresentationTheory.QuantumGroup.CrystalClebschGordan
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
public import TauCeti.RepresentationTheory.Crystal.Basic
public import TauCeti.RepresentationTheory.Crystal.Component
public import TauCeti.RepresentationTheory.Crystal.Tensor

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract Kashiwara Crystals, Crystal Lattices, and Positive Geometric Crystals

Kashiwara's abstract crystals with `WithBot ℤ`-valued string functions (covering $T_\lambda$,
$R_\lambda$, $B_i$, polyhedral realizations $B_{\mathbf{i}}$, and $B(\infty)$), algebraic crystal
lattices and crystal bases at $q = 0$ over $A_0 = K[q]_{(q)}$, and Berenstein--Kazhdan positive
geometric crystals with analytic tropicalization to Kashiwara's tensor product rule. Every result
is proved unconditionally under standard Lean axioms.
-/

@[expose] public section

namespace KashiwaraCrystal

section WithBotAux
private lemma wb_coe_add (a b : ℤ) : (a : WithBot ℤ) + (b : WithBot ℤ) = ((a + b : ℤ) : _) := rfl
private lemma wb_add_assoc (x : WithBot ℤ) (a b : ℤ) :
    x + (a : WithBot ℤ) + (b : WithBot ℤ) = x + ((a + b : ℤ) : WithBot ℤ) := by
  cases x with | bot => rfl | coe n => exact congrArg WithBot.some (add_assoc n a b)
private lemma wb_add_le_iff {x y : WithBot ℤ} {z : ℤ} :
    x + (z : WithBot ℤ) ≤ y ↔ x ≤ y + ((-z : ℤ) : WithBot ℤ) := by
  cases x <;> cases y <;> simp [← WithBot.coe_add]
private lemma wb_add_lt_iff {x y : WithBot ℤ} {z : ℤ} :
    x + (z : WithBot ℤ) < y ↔ x < y + ((-z : ℤ) : WithBot ℤ) := by
  cases x <;> cases y <;> simp [← WithBot.coe_add]
private lemma wb_le_add_iff {x y : WithBot ℤ} {z : ℤ} :
    x ≤ y + (z : WithBot ℤ) ↔ x + ((-z : ℤ) : WithBot ℤ) ≤ y := by
  simpa [neg_neg] using (@wb_add_le_iff x y (-z)).symm
private lemma wb_lt_add_iff {x y : WithBot ℤ} {z : ℤ} :
    x < y + (z : WithBot ℤ) ↔ x + ((-z : ℤ) : WithBot ℤ) < y := by
  simpa [neg_neg] using (@wb_add_lt_iff x y (-z)).symm
private lemma wb_max_add (x y : WithBot ℤ) (z : ℤ) :
    max x y + (z : WithBot ℤ) = max (x + (z : WithBot ℤ)) (y + (z : WithBot ℤ)) := by
  cases x with | bot => simp | coe a => cases y with
    | bot => simp | coe b => exact congrArg WithBot.some (max_add_add_right a b z).symm
private lemma wb_lt_add_one {x : WithBot ℤ} (hx : x ≠ ⊥) : x < x + ((1 : ℤ) : WithBot ℤ) := by
  cases x with | bot => exact absurd rfl hx | coe _ => rw [wb_coe_add, WithBot.coe_lt_coe]; omega
private lemma wb_le_of_lt_add_one {x y : WithBot ℤ} (hy : y ≠ ⊥)
    (h : x < y + ((1 : ℤ) : WithBot ℤ)) : x ≤ y := by
  cases y with | bot => exact absurd rfl hy | coe _ => cases x with
    | bot => exact bot_le
    | coe _ => rw [wb_coe_add, WithBot.coe_lt_coe] at h; rw [WithBot.coe_le_coe]; omega
private lemma wb_add_eq_bot_iff {x : WithBot ℤ} {z : ℤ} : x + (z : WithBot ℤ) = ⊥ ↔ x = ⊥ := by
  cases x <;> simp [← WithBot.coe_add]
end WithBotAux

/-! ### Section 1: Abstract Kashiwara Crystals, Morphisms, and Graph Components -/
/-- Abstract Kashiwara crystal over `(alpha, coroot)` with `WithBot ℤ` string functions. -/
structure AbstractCrystal {I X : Type*} [AddCommGroup X]
    (alpha : I → X) (coroot : I → X →+ ℤ) (B : Type*) where
  /-- Weight map into `X`. -/
  wt : B → X
  /-- Partial raising Kashiwara operators (`none` denotes `0`). -/
  e : I → B → Option B
  /-- Partial lowering Kashiwara operators (`none` denotes `0`). -/
  f : I → B → Option B
  /-- Raising string function valued in `WithBot ℤ`. -/
  ε : I → B → WithBot ℤ
  /-- Lowering string function valued in `WithBot ℤ`. -/
  φ : I → B → WithBot ℤ
  /-- Compatibility $\varphi_i(b) = \varepsilon_i(b) + \langle \mathrm{wt}(b), h_i \rangle$. -/
  φ_eq_ε_add (i : I) (b : B) : φ i b = ε i b + ((coroot i (wt b) : ℤ) : WithBot ℤ)
  /-- Lowering and raising are partial inverses. -/
  f_eq_some_iff {i : I} {b b' : B} : f i b = some b' ↔ e i b' = some b
  /-- Raising adds `alpha i` to the weight. -/
  wt_of_e_eq_some {i : I} {b b' : B} : e i b = some b' → wt b' = wt b + alpha i
  /-- Raising decreases `ε i` by `1`. -/
  ε_of_e_eq_some {i : I} {b b' : B} : e i b = some b' → ε i b' + ((1 : ℤ) : WithBot ℤ) = ε i b
  /-- Raising increases `φ i` by `1`. -/
  φ_of_e_eq_some {i : I} {b b' : B} : e i b = some b' → φ i b' = φ i b + ((1 : ℤ) : WithBot ℤ)
  /-- If `ε i b = ⊥`, then `e i b = none`. -/
  e_eq_none_of_ε_eq_bot {i : I} {b : B} : ε i b = ⊥ → e i b = none
  /-- If `φ i b = ⊥`, then `f i b = none`. -/
  f_eq_none_of_φ_eq_bot {i : I} {b : B} : φ i b = ⊥ → f i b = none

namespace AbstractCrystal
variable {I X : Type*} [AddCommGroup X] {alpha : I → X} {coroot : I → X →+ ℤ}
  {B B₁ B₂ B₃ : Type*} (c : AbstractCrystal alpha coroot B)
/-- Extensionality for abstract crystals on `(wt, e, ε)` (`ε` distinguishes $T_\lambda$). -/
@[ext] theorem ext {c₁ c₂ : AbstractCrystal alpha coroot B}
    (hwt : c₁.wt = c₂.wt) (he : c₁.e = c₂.e) (hε : c₁.ε = c₂.ε) : c₁ = c₂ := by
  have hf : c₁.f = c₂.f := funext fun _ ↦ funext fun _ ↦ Option.ext fun _ ↦ by
    rw [c₁.f_eq_some_iff, c₂.f_eq_some_iff, he]
  have hφ : c₁.φ = c₂.φ := funext fun _ ↦ funext fun _ ↦ by
    rw [c₁.φ_eq_ε_add, c₂.φ_eq_ε_add, hε, hwt]
  cases c₁; cases c₂; simp only [mk.injEq]; exact ⟨hwt, he, hf, hε, hφ⟩
/-- Raising and lowering are partial inverses. -/
theorem e_eq_some_iff {i : I} {b b' : B} : c.e i b = some b' ↔ c.f i b' = some b :=
  c.f_eq_some_iff.symm
/-- Lowering subtracts `alpha i` from the weight. -/
theorem wt_of_f_eq_some {i : I} {b b' : B} (h : c.f i b = some b') :
    c.wt b' = c.wt b - alpha i := eq_sub_of_add_eq (c.wt_of_e_eq_some (c.f_eq_some_iff.mp h)).symm
/-- Lowering increases `ε i` by `1`. -/
theorem ε_of_f_eq_some {i : I} {b b' : B} (h : c.f i b = some b') :
    c.ε i b' = c.ε i b + ((1 : ℤ) : WithBot ℤ) := (c.ε_of_e_eq_some (c.f_eq_some_iff.mp h)).symm
/-- Lowering decreases `φ i` by `1`. -/
theorem φ_of_f_eq_some {i : I} {b b' : B} (h : c.f i b = some b') :
    c.φ i b' + ((1 : ℤ) : WithBot ℤ) = c.φ i b := (c.φ_of_e_eq_some (c.f_eq_some_iff.mp h)).symm
/-- If `e i b = some b'`, then `ε i b` and `ε i b'` are finite. -/
theorem ε_ne_bot_of_e_eq_some {i : I} {b b' : B} (h : c.e i b = some b') :
    c.ε i b ≠ ⊥ ∧ c.ε i b' ≠ ⊥ := by
  have hb : c.ε i b ≠ ⊥ := fun hb ↦ by rw [c.e_eq_none_of_ε_eq_bot hb] at h; cases h
  exact ⟨hb, fun hb' ↦ hb (by simpa [hb'] using (c.ε_of_e_eq_some h).symm)⟩
/-- If `f i b = some b'`, then `φ i b` and `φ i b'` are finite. -/
theorem φ_ne_bot_of_f_eq_some {i : I} {b b' : B} (h : c.f i b = some b') :
    c.φ i b ≠ ⊥ ∧ c.φ i b' ≠ ⊥ := by
  have hb : c.φ i b ≠ ⊥ := fun hb ↦ by rw [c.f_eq_none_of_φ_eq_bot hb] at h; cases h
  exact ⟨hb, fun hb' ↦ hb (by simpa [hb'] using (c.φ_of_f_eq_some h).symm)⟩
/-- If `e i b = some b'`, then `φ i b` and `φ i b'` are finite. -/
theorem φ_ne_bot_of_e_eq_some {i : I} {b b' : B} (h : c.e i b = some b') :
    c.φ i b ≠ ⊥ ∧ c.φ i b' ≠ ⊥ := (c.φ_ne_bot_of_f_eq_some (c.e_eq_some_iff.mp h)).symm
/-- Raising cannot fix an element: `e i b = some b'` implies `b ≠ b'`. -/
theorem ne_of_e_eq_some {i : I} {b b' : B} (h : c.e i b = some b') : b ≠ b' := by
  rintro rfl; obtain ⟨hne, _⟩ := c.ε_ne_bot_of_e_eq_some h; have hε := c.ε_of_e_eq_some h
  cases hx : c.ε i b with
  | bot => exact hne hx | coe _ => rw [hx, wb_coe_add, WithBot.coe_inj] at hε; omega
/-- Iterated raising operator `e i`. -/
def eIter (i : I) : ℕ → B → Option B | 0, b => some b | n + 1, b => (c.e i b).bind (eIter i n)
/-- Iterated lowering operator `f i`. -/
def fIter (i : I) : ℕ → B → Option B | 0, b => some b | n + 1, b => (c.f i b).bind (fIter i n)
/-- Seminormality: `ε` and `φ` are nonnegative integers matching exact string lengths. -/
def IsSeminormal : Prop := ∀ i b, (∃ n : ℕ, c.ε i b = ((n : ℤ) : WithBot ℤ)) ∧
  (∃ m : ℕ, c.φ i b = ((m : ℤ) : WithBot ℤ)) ∧
  (c.e i b = none ↔ c.ε i b = ((0 : ℤ) : WithBot ℤ)) ∧
  (c.f i b = none ↔ c.φ i b = ((0 : ℤ) : WithBot ℤ))
private lemma wb_succ_le_add_one (k : ℕ) (x : WithBot ℤ) :
    (((k + 1 : ℕ) : ℤ) : WithBot ℤ) ≤ x + ((1 : ℤ) : WithBot ℤ) ↔ ((k : ℤ) : WithBot ℤ) ≤ x := by
  cases x with
  | bot => simp | coe _ => rw [wb_coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe]; omega
/-- In a seminormal crystal, `eIter i k b` is defined iff `k ≤ ε i b`. -/
theorem IsSeminormal.isSome_eIter_iff {c : AbstractCrystal alpha coroot B}
    (hc : c.IsSeminormal) (i : I) (k : ℕ) (b : B) :
    (c.eIter i k b).isSome ↔ ((k : ℤ) : WithBot ℤ) ≤ c.ε i b := by
  induction k generalizing b with
  | zero => obtain ⟨⟨n, hn⟩, _⟩ := hc i b; simp [eIter, hn]
  | succ k ih =>
    obtain ⟨_, _, he0, _⟩ := hc i b; cases he : c.e i b with
    | none => simp only [eIter, he, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
        false_iff, he0.mp he, WithBot.coe_le_coe]; omega
    | some b' => rw [eIter, he, Option.bind_some, ih, ← c.ε_of_e_eq_some he, wb_succ_le_add_one]
/-- In a seminormal crystal, `fIter i k b` is defined iff `k ≤ φ i b`. -/
theorem IsSeminormal.isSome_fIter_iff {c : AbstractCrystal alpha coroot B}
    (hc : c.IsSeminormal) (i : I) (k : ℕ) (b : B) :
    (c.fIter i k b).isSome ↔ ((k : ℤ) : WithBot ℤ) ≤ c.φ i b := by
  induction k generalizing b with
  | zero => obtain ⟨_, ⟨m, hm⟩, _⟩ := hc i b; simp [fIter, hm]
  | succ k ih =>
    obtain ⟨_, _, _, hf0⟩ := hc i b; cases hf : c.f i b with
    | none => simp only [fIter, hf, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
        false_iff, hf0.mp hf, WithBot.coe_le_coe]; omega
    | some b' => rw [fIter, hf, Option.bind_some, ih, ← c.φ_of_f_eq_some hf, wb_succ_le_add_one]
/-- A **crystal embedding** (injective Kashiwara crystal morphism). -/
structure CrystalEmbedding (c₁ : AbstractCrystal alpha coroot B₁)
    (c₂ : AbstractCrystal alpha coroot B₂) where
  /-- Underlying map. -/
  toFun : B₁ → B₂
  /-- Preservation of weights. -/
  wt_toFun (b : B₁) : c₂.wt (toFun b) = c₁.wt b
  /-- Preservation of `ε`. -/
  ε_toFun (i : I) (b : B₁) : c₂.ε i (toFun b) = c₁.ε i b
  /-- Preservation of defined raising arrows. -/
  e_of_eq_some {i : I} {b b' : B₁} : c₁.e i b = some b' → c₂.e i (toFun b) = some (toFun b')
  /-- Injectivity. -/
  injective : Function.Injective toFun
/-- A **strict morphism** of abstract crystals commuting with `e` and `f`. -/
structure StrictHom (c₁ : AbstractCrystal alpha coroot B₁)
    (c₂ : AbstractCrystal alpha coroot B₂) where
  /-- Underlying map. -/
  toFun : B₁ → B₂
  /-- Preservation of weights. -/
  wt_toFun (b : B₁) : c₂.wt (toFun b) = c₁.wt b
  /-- Preservation of `ε`. -/
  ε_toFun (i : I) (b : B₁) : c₂.ε i (toFun b) = c₁.ε i b
  /-- Strict commutation with `e`. -/
  e_toFun (i : I) (b : B₁) : c₂.e i (toFun b) = (c₁.e i b).map toFun
  /-- Strict commutation with `f`. -/
  f_toFun (i : I) (b : B₁) : c₂.f i (toFun b) = (c₁.f i b).map toFun
/-- A **strict isomorphism** of abstract crystals (`f`-commutation follows from bijectivity). -/
structure StrictIso (c₁ : AbstractCrystal alpha coroot B₁)
    (c₂ : AbstractCrystal alpha coroot B₂) extends B₁ ≃ B₂ where
  /-- Preservation of weights. -/
  wt_toFun (b : B₁) : c₂.wt (toFun b) = c₁.wt b
  /-- Preservation of `ε`. -/
  ε_toFun (i : I) (b : B₁) : c₂.ε i (toFun b) = c₁.ε i b
  /-- Strict commutation with `e`. -/
  e_toFun (i : I) (b : B₁) : c₂.e i (toFun b) = (c₁.e i b).map toFun
variable {c₁ : AbstractCrystal alpha coroot B₁} {c₂ : AbstractCrystal alpha coroot B₂}
  {c₃ : AbstractCrystal alpha coroot B₃}
instance instFunLikeCrystalEmbedding : FunLike (CrystalEmbedding c₁ c₂) B₁ B₂ where
  coe := CrystalEmbedding.toFun; coe_injective f g h := by cases f; cases g; congr
instance instFunLikeStrictHom : FunLike (StrictHom c₁ c₂) B₁ B₂ where
  coe := StrictHom.toFun; coe_injective f g h := by cases f; cases g; congr
instance instEquivLikeStrictIso : EquivLike (StrictIso c₁ c₂) B₁ B₂ where
  coe ψ := ψ.toEquiv; inv ψ := ψ.toEquiv.symm
  left_inv ψ := ψ.toEquiv.left_inv; right_inv ψ := ψ.toEquiv.right_inv
  coe_injective' f g h _ := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- Extensionality for strict isomorphisms. -/
@[ext] theorem StrictIso.ext {ψ χ : StrictIso c₁ c₂} (h : ∀ b, ψ b = χ b) : ψ = χ :=
  DFunLike.ext _ _ h
/-- Strict isomorphisms preserve `wt`. -/
@[simp, grind =] theorem StrictIso.wt_apply (ψ : StrictIso c₁ c₂) (b : B₁) :
    c₂.wt (ψ b) = c₁.wt b := ψ.wt_toFun b
/-- Strict isomorphisms preserve `ε`. -/
@[simp, grind =] theorem StrictIso.ε_apply (ψ : StrictIso c₁ c₂) (i : I) (b : B₁) :
    c₂.ε i (ψ b) = c₁.ε i b := ψ.ε_toFun i b
/-- Strict isomorphisms preserve `φ`. -/
@[simp, grind =] theorem StrictIso.φ_apply (ψ : StrictIso c₁ c₂) (i : I) (b : B₁) :
    c₂.φ i (ψ b) = c₁.φ i b := by rw [c₂.φ_eq_ε_add, c₁.φ_eq_ε_add, ψ.ε_apply, ψ.wt_apply]
/-- Strict isomorphisms commute with `e`. -/
@[simp, grind =] theorem StrictIso.e_apply (ψ : StrictIso c₁ c₂) (i : I) (b : B₁) :
    c₂.e i (ψ b) = (c₁.e i b).map ψ := ψ.e_toFun i b
/-- Strict isomorphisms automatically commute with `f`. -/
@[simp, grind =] theorem StrictIso.f_apply (ψ : StrictIso c₁ c₂) (i : I) (b : B₁) :
    c₂.f i (ψ b) = (c₁.f i b).map ψ := Option.ext fun y ↦ by
  rw [c₂.f_eq_some_iff, Option.map_eq_some_iff]; constructor
  · intro h; refine ⟨ψ.toEquiv.symm y, ?_, ψ.toEquiv.apply_symm_apply y⟩
    have h' : c₂.e i (ψ (ψ.toEquiv.symm y)) = some (ψ b) := by
      change c₂.e i (ψ.toEquiv (ψ.toEquiv.symm y)) = some (ψ b); rwa [Equiv.apply_symm_apply]
    obtain ⟨_, hx, heq⟩ := Option.map_eq_some_iff.mp (ψ.e_apply i _ ▸ h')
    exact c₁.f_eq_some_iff.mpr (EquivLike.injective ψ heq ▸ hx)
  · rintro ⟨_, hx, rfl⟩; rw [ψ.e_apply, c₁.f_eq_some_iff.mp hx]; rfl
/-- Inverse strict isomorphism. -/
def StrictIso.symm (ψ : StrictIso c₁ c₂) : StrictIso c₂ c₁ where
  toEquiv := ψ.toEquiv.symm
  wt_toFun y := by simpa using (ψ.wt_toFun (ψ.toEquiv.symm y)).symm
  ε_toFun i y := by simpa using (ψ.ε_toFun i (ψ.toEquiv.symm y)).symm
  e_toFun i y := by
    have h0 : c₂.e i y = (c₁.e i (ψ.toEquiv.symm y)).map ψ.toEquiv := by
      simpa using ψ.e_toFun i (ψ.toEquiv.symm y)
    simpa [Option.map_map, Function.comp_def] using (congrArg (Option.map ψ.toEquiv.symm) h0).symm
/-- Composition of strict isomorphisms. -/
def StrictIso.trans (ψ : StrictIso c₁ c₂) (χ : StrictIso c₂ c₃) : StrictIso c₁ c₃ where
  toEquiv := ψ.toEquiv.trans χ.toEquiv
  wt_toFun b := by change c₃.wt (χ (ψ b)) = c₁.wt b; rw [χ.wt_apply, ψ.wt_apply]
  ε_toFun i b := by change c₃.ε i (χ (ψ b)) = c₁.ε i b; rw [χ.ε_apply, ψ.ε_apply]
  e_toFun i b := by change c₃.e i (χ (ψ b)) = (c₁.e i b).map (χ ∘ ψ)
                    rw [χ.e_apply, ψ.e_apply, Option.map_map]
/-- Transport an abstract crystal along `σ : B ≃ B₁`. -/
def transport (σ : B ≃ B₁) : AbstractCrystal alpha coroot B₁ where
  wt y := c.wt (σ.symm y); e i y := (c.e i (σ.symm y)).map σ
  f i y := (c.f i (σ.symm y)).map σ; ε i y := c.ε i (σ.symm y); φ i y := c.φ i (σ.symm y)
  φ_eq_ε_add i y := c.φ_eq_ε_add i (σ.symm y)
  f_eq_some_iff {i y y'} := by
    constructor <;> intro h <;> obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    · exact Option.map_eq_some_iff.mpr
        ⟨_, by simpa using c.f_eq_some_iff.mp hx, σ.apply_symm_apply _⟩
    · exact Option.map_eq_some_iff.mpr
        ⟨_, by simpa using c.e_eq_some_iff.mp hx, σ.apply_symm_apply _⟩
  wt_of_e_eq_some h := by
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp h; simpa using c.wt_of_e_eq_some hx
  ε_of_e_eq_some h := by
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp h; simpa using c.ε_of_e_eq_some hx
  φ_of_e_eq_some h := by
    obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp h; simpa using c.φ_of_e_eq_some hx
  e_eq_none_of_ε_eq_bot h := by simp [c.e_eq_none_of_ε_eq_bot h]
  f_eq_none_of_φ_eq_bot h := by simp [c.f_eq_none_of_φ_eq_bot h]
/-- Underlying undirected crystal graph of `c`. -/
def graph : SimpleGraph B where
  Adj x y := x ≠ y ∧ ∃ i, c.e i x = some y ∨ c.e i y = some x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ↦ Or.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Lift an `Option B` whose value lies in `S` to `Option S`. -/
def optSub {S : Set B} : (o : Option B) → (∀ y, o = some y → y ∈ S) → Option S
  | none, _ => none | some y, h => some ⟨y, h y rfl⟩
/-- Characterization of `optSub o h = some y`. -/
theorem optSub_eq_some_iff {S : Set B} {o : Option B} {h : ∀ y, o = some y → y ∈ S}
    {y : S} : optSub o h = some y ↔ o = some y.1 := by cases o <;> simp [optSub, Subtype.ext_iff]
/-- Connected component subcrystal of `c`. -/
def component (C : c.graph.ConnectedComponent) : AbstractCrystal alpha coroot C.supp where
  wt x := c.wt x.1; ε i x := c.ε i x.1; φ i x := c.φ i x.1
  e i x := optSub (c.e i x.1) fun _ hxy ↦
    C.mem_supp_of_adj_mem_supp x.2 ⟨c.ne_of_e_eq_some hxy, i, Or.inl hxy⟩
  f i x := optSub (c.f i x.1) fun _ hxy ↦ C.mem_supp_of_adj_mem_supp x.2
    ⟨(c.ne_of_e_eq_some (c.f_eq_some_iff.mp hxy)).symm, i, Or.inr (c.f_eq_some_iff.mp hxy)⟩
  φ_eq_ε_add i x := c.φ_eq_ε_add i x.1
  f_eq_some_iff {_ _ _} := by rw [optSub_eq_some_iff, optSub_eq_some_iff]; exact c.f_eq_some_iff
  wt_of_e_eq_some h := c.wt_of_e_eq_some (optSub_eq_some_iff.mp h)
  ε_of_e_eq_some h := c.ε_of_e_eq_some (optSub_eq_some_iff.mp h)
  φ_of_e_eq_some h := c.φ_of_e_eq_some (optSub_eq_some_iff.mp h)
  e_eq_none_of_ε_eq_bot {i x} h := Option.eq_none_iff_forall_ne_some.mpr fun _ h' ↦ by
    rw [optSub_eq_some_iff, c.e_eq_none_of_ε_eq_bot h] at h'; cases h'
  f_eq_none_of_φ_eq_bot {i x} h := Option.eq_none_iff_forall_ne_some.mpr fun _ h' ↦ by
    rw [optSub_eq_some_iff, c.f_eq_none_of_φ_eq_bot h] at h'; cases h'
/-- Raising characterization on a connected component. -/
@[simp, grind =] theorem component_e_eq_some_iff (C : c.graph.ConnectedComponent) (i : I)
    (x y : C.supp) : (c.component C).e i x = some y ↔ c.e i x.1 = some y.1 := optSub_eq_some_iff
/-- Lowering characterization on a connected component. -/
@[simp, grind =] theorem component_f_eq_some_iff (C : c.graph.ConnectedComponent) (i : I)
    (x y : C.supp) : (c.component C).f i x = some y ↔ c.f i x.1 = some y.1 := optSub_eq_some_iff

/-! ### Section 2: Kashiwara Tensor Product, Associativity, and Upstream Bridges -/
section Tensor
variable (c₁ : AbstractCrystal alpha coroot B₁) (c₂ : AbstractCrystal alpha coroot B₂)
  (c₃ : AbstractCrystal alpha coroot B₃)
/-- Kashiwara's **tensor product** of two abstract crystals over `WithBot ℤ`. -/
def tensor : AbstractCrystal alpha coroot (B₁ × B₂) where
  wt p := c₁.wt p.1 + c₂.wt p.2
  e i p :=
    if c₂.ε i p.2 ≤ c₁.φ i p.1 then (c₁.e i p.1).map (·, p.2) else (c₂.e i p.2).map (p.1, ·)
  f i p :=
    if c₂.ε i p.2 < c₁.φ i p.1 then (c₁.f i p.1).map (·, p.2) else (c₂.f i p.2).map (p.1, ·)
  ε i p := max (c₁.ε i p.1) (c₂.ε i p.2 + ((-coroot i (c₁.wt p.1) : ℤ) : WithBot ℤ))
  φ i p := max (c₂.φ i p.2) (c₁.φ i p.1 + ((coroot i (c₂.wt p.2) : ℤ) : WithBot ℤ))
  φ_eq_ε_add i p := by
    rw [map_add, wb_max_add, c₁.φ_eq_ε_add, c₂.φ_eq_ε_add, wb_add_assoc, wb_add_assoc,
      show (-coroot i (c₁.wt p.1) : ℤ) + (coroot i (c₁.wt p.1) + coroot i (c₂.wt p.2)) =
        coroot i (c₂.wt p.2) by ring, max_comm]
  f_eq_some_iff {i p q} := by
    rcases p with ⟨b₁, b₂⟩; rcases q with ⟨b₁', b₂'⟩
    constructor <;> intro h <;> split_ifs at h with hc <;>
      obtain ⟨_, hx, hp⟩ := Option.map_eq_some_iff.mp h <;> cases hp
    · simp [wb_le_of_lt_add_one (c₁.φ_ne_bot_of_f_eq_some hx).2
        ((c₁.φ_of_f_eq_some hx).symm ▸ hc), c₁.f_eq_some_iff.mp hx]
    · simp [not_le.mpr (lt_of_le_of_lt (not_lt.mp hc) ((c₂.ε_of_f_eq_some hx).symm ▸
        wb_lt_add_one (c₂.ε_ne_bot_of_e_eq_some (c₂.f_eq_some_iff.mp hx)).2)),
        c₂.f_eq_some_iff.mp hx]
    · simp [lt_of_le_of_lt hc ((c₁.φ_of_e_eq_some hx).symm ▸
        wb_lt_add_one (c₁.φ_ne_bot_of_e_eq_some hx).1), c₁.e_eq_some_iff.mp hx]
    · simp [not_lt.mpr (wb_le_of_lt_add_one (c₂.ε_ne_bot_of_e_eq_some hx).2
        ((c₂.ε_of_e_eq_some hx).symm ▸ not_le.mp hc)), c₂.e_eq_some_iff.mp hx]
  wt_of_e_eq_some {i p q} h := by
    rcases p with ⟨b₁, b₂⟩; rcases q with ⟨b₁', b₂'⟩
    split_ifs at h <;> obtain ⟨_, hx, hp⟩ := Option.map_eq_some_iff.mp h <;> cases hp
    · rw [c₁.wt_of_e_eq_some hx]; abel
    · rw [c₂.wt_of_e_eq_some hx]; abel
  ε_of_e_eq_some {i p q} h := by
    rcases p with ⟨b₁, b₂⟩; rcases q with ⟨b₁', b₂'⟩
    split_ifs at h with hle <;> obtain ⟨_, hx, hp⟩ := Option.map_eq_some_iff.mp h <;> cases hp
    · have hle' := le_trans hle (c₁.φ_of_e_eq_some hx ▸
        le_of_lt (wb_lt_add_one (c₁.φ_ne_bot_of_e_eq_some hx).1))
      rw [max_eq_left (wb_add_le_iff.mpr (by rw [neg_neg, ← c₁.φ_eq_ε_add]; exact hle')),
        max_eq_left (wb_add_le_iff.mpr (by rw [neg_neg, ← c₁.φ_eq_ε_add]; exact hle)),
        c₁.ε_of_e_eq_some hx]
    · have hlt := not_le.mp hle
      have hle' := wb_le_of_lt_add_one (c₂.ε_ne_bot_of_e_eq_some hx).2
        ((c₂.ε_of_e_eq_some hx).symm ▸ hlt)
      rw [max_eq_right (wb_le_add_iff.mpr (by rw [neg_neg, ← c₁.φ_eq_ε_add]; exact hle')),
        max_eq_right (le_of_lt (wb_lt_add_iff.mpr (by rw [neg_neg, ← c₁.φ_eq_ε_add]; exact hlt))),
        wb_add_assoc, add_comm (-coroot i (c₁.wt b₁)), ← wb_add_assoc, c₂.ε_of_e_eq_some hx]
  φ_of_e_eq_some {i p q} h := by
    rcases p with ⟨b₁, b₂⟩; rcases q with ⟨b₁', b₂'⟩
    split_ifs at h with hle <;> obtain ⟨_, hx, hp⟩ := Option.map_eq_some_iff.mp h <;> cases hp
    · have hle' := le_trans hle (c₁.φ_of_e_eq_some hx ▸
        le_of_lt (wb_lt_add_one (c₁.φ_ne_bot_of_e_eq_some hx).1))
      rw [max_eq_right (by rw [c₂.φ_eq_ε_add]; exact add_le_add hle' le_rfl),
        max_eq_right (by rw [c₂.φ_eq_ε_add]; exact add_le_add hle le_rfl),
        c₁.φ_of_e_eq_some hx, wb_add_assoc, wb_add_assoc, add_comm (1 : ℤ)]
    · have hlt := not_le.mp hle
      have hle' := wb_le_of_lt_add_one (c₂.ε_ne_bot_of_e_eq_some hx).2
        ((c₂.ε_of_e_eq_some hx).symm ▸ hlt)
      rw [max_eq_left (by rw [c₂.φ_eq_ε_add]; exact add_le_add hle' le_rfl),
        max_eq_left (by rw [c₂.φ_eq_ε_add]; exact add_le_add (le_of_lt hlt) le_rfl),
        c₂.φ_of_e_eq_some hx]
  e_eq_none_of_ε_eq_bot h := by have hm := max_eq_bot.mp h; split_ifs <;>
    simp [c₁.e_eq_none_of_ε_eq_bot hm.1, c₂.e_eq_none_of_ε_eq_bot (wb_add_eq_bot_iff.mp hm.2)]
  f_eq_none_of_φ_eq_bot h := by have hm := max_eq_bot.mp h; split_ifs <;>
    simp [c₂.f_eq_none_of_φ_eq_bot hm.1, c₁.f_eq_none_of_φ_eq_bot (wb_add_eq_bot_iff.mp hm.2)]
/-- Weight formula on a tensor product. -/
@[simp, grind =] theorem tensor_wt (p : B₁ × B₂) : (c₁.tensor c₂).wt p = c₁.wt p.1 + c₂.wt p.2 :=
  rfl
/-- `ε` formula on a tensor product. -/
@[simp, grind =] theorem tensor_ε (i : I) (p : B₁ × B₂) : (c₁.tensor c₂).ε i p =
    max (c₁.ε i p.1) (c₂.ε i p.2 + ((-coroot i (c₁.wt p.1) : ℤ) : WithBot ℤ)) := rfl
/-- `φ` formula on a tensor product. -/
@[simp, grind =] theorem tensor_φ (i : I) (p : B₁ × B₂) : (c₁.tensor c₂).φ i p =
    max (c₂.φ i p.2) (c₁.φ i p.1 + ((coroot i (c₂.wt p.2) : ℤ) : WithBot ℤ)) := rfl
/-- Raising formula on a tensor product. -/
@[simp, grind =] theorem tensor_e (i : I) (p : B₁ × B₂) : (c₁.tensor c₂).e i p =
  if c₂.ε i p.2 ≤ c₁.φ i p.1 then (c₁.e i p.1).map (·, p.2) else (c₂.e i p.2).map (p.1, ·) := rfl
/-- Lowering formula on a tensor product. -/
@[simp, grind =] theorem tensor_f (i : I) (p : B₁ × B₂) : (c₁.tensor c₂).f i p =
  if c₂.ε i p.2 < c₁.φ i p.1 then (c₁.f i p.1).map (·, p.2) else (c₂.f i p.2).map (p.1, ·) := rfl
/-- Strict associativity isomorphism for Kashiwara's tensor product of abstract crystals. -/
def tensorAssocIso : StrictIso ((c₁.tensor c₂).tensor c₃) (c₁.tensor (c₂.tensor c₃)) where
  toEquiv := Equiv.prodAssoc B₁ B₂ B₃
  wt_toFun p := (add_assoc (c₁.wt p.1.1) (c₂.wt p.1.2) (c₃.wt p.2)).symm
  ε_toFun i := fun ⟨⟨b₁, b₂⟩, b₃⟩ ↦ by
    simp only [Equiv.prodAssoc, tensor_ε, tensor_wt, map_add, neg_add, wb_max_add, wb_add_assoc]
    rw [max_assoc, add_comm (-coroot i (c₂.wt b₂)) (-coroot i (c₁.wt b₁))]
  e_toFun i := fun ⟨⟨b₁, b₂⟩, b₃⟩ ↦ by
    simp only [Equiv.prodAssoc, tensor_e, tensor_ε, tensor_φ, max_le_iff, le_max_iff]
    by_cases h12 : c₂.ε i b₂ ≤ c₁.φ i b₁
    · by_cases h13 : c₃.ε i b₃ + ((-coroot i (c₂.wt b₂) : ℤ) : WithBot ℤ) ≤ c₁.φ i b₁
      · simp only [h12, h13, wb_le_add_iff.mpr h13, and_self, or_true, ↓reduceIte, Option.map_map]
        rfl
      · have h23 : ¬ c₃.ε i b₃ ≤ c₂.φ i b₂ := fun h ↦ h13 (wb_add_le_iff.mpr (by
          rw [neg_neg]; exact le_trans h (c₂.φ_eq_ε_add i b₂ ▸ add_le_add h12 le_rfl)))
        have h13' : ¬ c₃.ε i b₃ ≤ c₁.φ i b₁ + ((coroot i (c₂.wt b₂) : ℤ) : WithBot ℤ) :=
          fun h ↦ h13 (wb_le_add_iff.mp h)
        simp only [h13, h23, h13', and_false, or_self, ↓reduceIte, Option.map_map]; rfl
    · by_cases h23 : c₃.ε i b₃ ≤ c₂.φ i b₂
      · simp only [h12, h23, false_and, true_or, ↓reduceIte, Option.map_map]; rfl
      · have h13' : ¬ c₃.ε i b₃ ≤ c₁.φ i b₁ + ((coroot i (c₂.wt b₂) : ℤ) : WithBot ℤ) :=
          fun h ↦ h23 (le_trans h (c₂.φ_eq_ε_add i b₂ ▸
            add_le_add (le_of_lt (not_le.mp h12)) le_rfl))
        simp only [h12, h23, h13', false_and, or_self, ↓reduceIte, Option.map_map]; rfl
end Tensor
end AbstractCrystal
section UpstreamBridges
variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
/-- Coroot pairing extracted from a `TauCeti.CartanDatum`. -/
def cartanCoroot (D : TauCeti.CartanDatum ι X Y) (i : ι) : X →+ ℤ :=
  (D.pairing.flip (D.coroot i)).toAddMonoidHom
/-- Diagonal pairing identity for `TauCeti.CartanDatum`. -/
theorem cartanCoroot_root_self (D : TauCeti.CartanDatum ι X Y) (i : ι) :
    cartanCoroot D i (D.root i) = 2 := by
  change D.pairing (D.root i) (D.coroot i) = 2; rw [D.pairing_root_coroot, D.cartan_apply_self]
/-- Abstract crystals over a `TauCeti.CartanDatum`. -/
abbrev ofCartanDatum (D : TauCeti.CartanDatum ι X Y) (B : Type*) : Type _ :=
  AbstractCrystal D.root (cartanCoroot D) B
/-- Simple root map on `b.support` extracted from a `RootDatum`. -/
abbrev rootDatumAlpha (P : RootDatum ι X Y) (b : P.Base) (i : b.support) : X := P.root i
/-- Simple coroot pairing on `b.support` extracted from a `RootDatum`. -/
def rootDatumCoroot (P : RootDatum ι X Y) (b : P.Base) (i : b.support) : X →+ ℤ :=
  (P.toLinearMap.flip (P.coroot i)).toAddMonoidHom
/-- Evaluation of `rootDatumCoroot`. -/
@[simp, grind =] theorem rootDatumCoroot_apply (P : RootDatum ι X Y) (b : P.Base)
    (i : b.support) (x : X) : rootDatumCoroot P b i x = P.toLinearMap x (P.coroot i) := rfl
/-- Diagonal pairing identity for `RootDatum`. -/
theorem rootDatumCoroot_root_self (P : RootDatum ι X Y) (b : P.Base) (i : b.support) :
    rootDatumCoroot P b i (rootDatumAlpha P b i) = 2 := by simp [rootDatumCoroot_apply]
variable {P : RootDatum ι X Y} {b : P.Base} {B B₁ B₂ : Type*}
/-- Canonical bridge embedding `TauCeti.NormalCrystal` into `AbstractCrystal`. -/
def ofNormalCrystal (c : TauCeti.NormalCrystal P b B) :
    AbstractCrystal (rootDatumAlpha P b) (rootDatumCoroot P b) B where
  wt := c.wt; e := c.e; f := c.f
  ε i x := ((c.ε i x : ℤ) : WithBot ℤ); φ i x := ((c.φ i x : ℤ) : WithBot ℤ)
  φ_eq_ε_add i x := by
    rw [wb_coe_add]; exact congrArg WithBot.some (by have := c.φ_sub_ε i x; simp at this ⊢; omega)
  f_eq_some_iff := c.f_eq_some_iff; wt_of_e_eq_some := c.wt_of_e_eq_some
  ε_of_e_eq_some h := by
    rw [wb_coe_add]; exact congrArg WithBot.some (by exact_mod_cast c.ε_of_e_eq_some h)
  φ_of_e_eq_some h := by
    rw [wb_coe_add]; exact congrArg WithBot.some (by exact_mod_cast c.φ_of_e_eq_some h)
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot
  f_eq_none_of_φ_eq_bot h := absurd h WithBot.coe_ne_bot
/-- Every `TauCeti.NormalCrystal` yields a seminormal `AbstractCrystal`. -/
theorem isSeminormal_ofNormalCrystal (c : TauCeti.NormalCrystal P b B) :
    (ofNormalCrystal c).IsSeminormal := fun i x ↦ ⟨⟨c.ε i x, rfl⟩, ⟨c.φ i x, rfl⟩,
  by simp [ofNormalCrystal, c.ε_eq_zero_iff], by simp [ofNormalCrystal, c.φ_eq_zero_iff]⟩
/-- `ofNormalCrystal` strictly preserves tensor products. -/
def ofNormalCrystalTensor (c₁ : TauCeti.NormalCrystal P b B₁)
    (c₂ : TauCeti.NormalCrystal P b B₂) : AbstractCrystal.StrictIso
      (ofNormalCrystal (c₁.tensor c₂)) ((ofNormalCrystal c₁).tensor (ofNormalCrystal c₂)) where
  toEquiv := Equiv.refl (B₁ × B₂); wt_toFun p := (c₁.tensor_wt p).symm
  ε_toFun i p := by
    simp only [AbstractCrystal.tensor_ε, ofNormalCrystal, rootDatumCoroot_apply, wb_coe_add,
      ← WithBot.coe_max]
    exact congrArg WithBot.some (by simpa [sub_eq_add_neg] using (c₁.tensor_ε_eq_max i p).symm)
  e_toFun i p := by
    change (if ((c₂.ε i p.2 : ℤ) : WithBot ℤ) ≤ ((c₁.φ i p.1 : ℤ) : WithBot ℤ) then
      (c₁.e i p.1).map (·, p.2) else (c₂.e i p.2).map (p.1, ·)) = ((c₁.tensor c₂).e i p).map id
    simp only [TauCeti.NormalCrystal.tensor_e, Option.map_id_fun, id_eq,
      WithBot.coe_le_coe, Nat.cast_le]
/-- Bridge lifting Littelmann's path crystal `PaperLib.LSPath.crystal` to `AbstractCrystal`. -/
noncomputable def ofLSPath [Finite ι] [P.IsReduced] {lam : X} (hlam : lam ∈ P.dominantChamber b) :
    AbstractCrystal (rootDatumAlpha P b) (rootDatumCoroot P b) (TauCeti.LSPath P b lam) :=
  ofNormalCrystal (PaperLib.LSPath.crystal hlam)
end UpstreamBridges

/-! ### Section 3: Elementary Crystals $T_\lambda$, $R_\lambda$, $B_i$, and Polyhedral Crystals -/
section ElementaryCrystals
variable {I X : Type*} [AddCommGroup X] (alpha : I → X) (coroot : I → X →+ ℤ)
/-- Kashiwara's translation crystal $T_\lambda$ ($\mathrm{wt}=\lambda$, $\varepsilon=\bot$). -/
def tCrystal (lam : X) : AbstractCrystal alpha coroot PUnit where
  wt _ := lam; e _ _ := none; f _ _ := none; ε _ _ := ⊥; φ _ _ := ⊥
  φ_eq_ε_add _ _ := rfl; f_eq_some_iff := by simp
  wt_of_e_eq_some h := nomatch h; ε_of_e_eq_some h := nomatch h; φ_of_e_eq_some h := nomatch h
  e_eq_none_of_ε_eq_bot _ := rfl; f_eq_none_of_φ_eq_bot _ := rfl
/-- Kashiwara's truncation crystal $R_\lambda$ ($\mathrm{wt}=\lambda$, $\varphi_i=0$). -/
def rCrystal (lam : X) : AbstractCrystal alpha coroot PUnit where
  wt _ := lam; e _ _ := none; f _ _ := none
  ε i _ := ((-coroot i lam : ℤ) : WithBot ℤ); φ _ _ := ((0 : ℤ) : WithBot ℤ)
  φ_eq_ε_add i _ := by rw [wb_coe_add]; exact congrArg WithBot.some (neg_add_cancel _).symm
  f_eq_some_iff := by simp
  wt_of_e_eq_some h := nomatch h; ε_of_e_eq_some h := nomatch h; φ_of_e_eq_some h := nomatch h
  e_eq_none_of_ε_eq_bot _ := rfl; f_eq_none_of_φ_eq_bot _ := rfl
section TRRules
variable {alpha coroot} {B : Type*} (c : AbstractCrystal alpha coroot B) (lam : X) (i : I) (b : B)
/-- Tensoring with $T_\lambda$ shifts weights by $\lambda$. -/
theorem tensor_tCrystal_wt :
    (c.tensor (tCrystal alpha coroot lam)).wt (b, PUnit.unit) = c.wt b + lam := rfl
/-- Tensoring with $T_\lambda$ preserves `ε`. -/
theorem tensor_tCrystal_ε :
    (c.tensor (tCrystal alpha coroot lam)).ε i (b, PUnit.unit) = c.ε i b := by simp [tCrystal]
/-- Tensoring with $T_\lambda$ shifts `φ` by $\langle \lambda, \alpha_i^\vee \rangle$. -/
theorem tensor_tCrystal_φ : (c.tensor (tCrystal alpha coroot lam)).φ i (b, PUnit.unit) =
    c.φ i b + ((coroot i lam : ℤ) : WithBot ℤ) := by simp [tCrystal]
/-- In $B \otimes T_\lambda$, raising always acts on the first factor. -/
theorem tensor_tCrystal_e : (c.tensor (tCrystal alpha coroot lam)).e i (b, PUnit.unit) =
    (c.e i b).map (·, PUnit.unit) := by simp [tCrystal]
/-- In $B \otimes T_\lambda$, lowering always acts on the first factor. -/
theorem tensor_tCrystal_f : (c.tensor (tCrystal alpha coroot lam)).f i (b, PUnit.unit) =
    (c.f i b).map (·, PUnit.unit) := by
  simp only [AbstractCrystal.tensor_f, tCrystal, Option.map_none]; split_ifs with h
  · rfl
  · rw [c.f_eq_none_of_φ_eq_bot (eq_bot_iff.mpr (not_lt.mp h)), Option.map_none]
/-- In $B \otimes R_\lambda$, lowering acts on `B` iff $-\langle\lambda,h_i\rangle<\varphi_i$. -/
theorem tensor_rCrystal_f : (c.tensor (rCrystal alpha coroot lam)).f i (b, PUnit.unit) =
    if ((-coroot i lam : ℤ) : WithBot ℤ) < c.φ i b then (c.f i b).map (·, PUnit.unit)
    else none := by simp [rCrystal]
/-- Lowering in $B \otimes R_\lambda$ vanishes when $\varphi_i(b) \le -\lambda(h_i)$. -/
theorem tensor_rCrystal_f_eq_none_of_le (h : c.φ i b ≤ ((-coroot i lam : ℤ) : WithBot ℤ)) :
    (c.tensor (rCrystal alpha coroot lam)).f i (b, PUnit.unit) = none := by
  rw [tensor_rCrystal_f, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim]
/-- In $B \otimes R_\lambda$, raising acts on `B` iff $-\langle\lambda,h_i\rangle\le\varphi_i$. -/
theorem tensor_rCrystal_e : (c.tensor (rCrystal alpha coroot lam)).e i (b, PUnit.unit) =
    if ((-coroot i lam : ℤ) : WithBot ℤ) ≤ c.φ i b then (c.e i b).map (·, PUnit.unit)
    else none := by simp [rCrystal]
end TRRules
section Polyhedral
variable {alpha coroot} [DecidableEq I] (hdiag : ∀ j, coroot j (alpha j) = 2)
/-- Kashiwara's elementary crystal $B_i$ on $\mathbb{Z}$ when $\langle\alpha_i,h_i\rangle=2$. -/
def elemCrystal (i : I) : AbstractCrystal alpha coroot ℤ where
  wt x := x • alpha i
  e j x := if j = i then some (x + 1) else none
  f j x := if j = i then some (x - 1) else none
  ε j x := if j = i then ((-x : ℤ) : WithBot ℤ) else ⊥
  φ j x := if j = i then ((x : ℤ) : WithBot ℤ) else ⊥
  φ_eq_ε_add j x := by
    split_ifs with h
    · subst h; rw [wb_coe_add, map_zsmul, hdiag, smul_eq_mul]
      exact congrArg WithBot.some (by omega)
    · rfl
  f_eq_some_iff {j x y} := by split_ifs <;> simp; omega
  wt_of_e_eq_some h := by split_ifs at h with hj; subst hj; cases h; rw [add_zsmul, one_zsmul]
  ε_of_e_eq_some h := by
    split_ifs at h with hj; subst hj; cases h
    simp only [↓reduceIte, wb_coe_add]; exact congrArg WithBot.some (by omega)
  φ_of_e_eq_some h := by
    split_ifs at h with hj; subst hj; cases h; simp only [↓reduceIte, wb_coe_add]
  e_eq_none_of_ε_eq_bot {j _} h := by by_cases hj : j = i <;> simp [hj] at h ⊢
  f_eq_none_of_φ_eq_bot {j _} h := by by_cases hj : j = i <;> simp [hj] at h ⊢
/-- Nakashima--Zelevinsky **polyhedral crystal** $B_{\mathbf{i}}$ on `Fin word.length → ℤ`. -/
def polyhedralCrystal : (word : List I) → AbstractCrystal alpha coroot (Fin word.length → ℤ)
  | [] => (tCrystal alpha coroot 0 : AbstractCrystal alpha coroot Unit).transport
      { toFun := fun _ k ↦ Fin.elim0 k, invFun := fun _ ↦ (),
        left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun _ ↦ funext fun k ↦ Fin.elim0 k }
  | i :: rest => ((elemCrystal hdiag i).tensor (polyhedralCrystal rest)).transport
      (Fin.consEquiv (fun _ : Fin (rest.length + 1) ↦ ℤ))
/-- Closed-form weight formula on $B_{\mathbf{i}}$. -/
theorem polyhedralCrystal_wt : ∀ (word : List I) (v : Fin word.length → ℤ),
    (polyhedralCrystal hdiag word).wt v = ∑ k : Fin word.length, v k • alpha (word.get k)
  | [], _ => by simp [polyhedralCrystal, AbstractCrystal.transport, tCrystal]
  | i :: rest, v => by
    simp only [polyhedralCrystal, AbstractCrystal.transport, AbstractCrystal.tensor_wt,
      elemCrystal, Fin.consEquiv_symm_apply, List.length_cons]
    rw [Fin.sum_univ_succ, polyhedralCrystal_wt rest (Fin.tail v)]; rfl
private lemma finset_sup_add_coe {α : Type*} (s : Finset α) (f : α → WithBot ℤ) (z : ℤ) :
    s.sup f + (z : WithBot ℤ) = s.sup (fun a ↦ f a + (z : WithBot ℤ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp | insert _ _ _ ih => simp only [Finset.sup_insert, ← ih]; exact wb_max_add _ _ z
private lemma fin_sup_succ {n : ℕ} (f : Fin (n + 1) → WithBot ℤ) :
    Finset.univ.sup f = max (f 0) (Finset.univ.sup fun k : Fin n ↦ f k.succ) := by
  rw [show (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) by
    ext m; cases m using Fin.cases <;> simp, Finset.sup_insert, Finset.sup_image]; rfl
/-- Nakashima--Zelevinsky closed-form string coordinate formula for `ε` on $B_{\mathbf{i}}$. -/
theorem polyhedralCrystal_ε : ∀ (word : List I) (j : I) (v : Fin word.length → ℤ),
    (polyhedralCrystal hdiag word).ε j v = Finset.univ.sup fun k : Fin word.length ↦
      if word.get k = j then
        ((-v k - ∑ m ∈ Finset.univ.filter (· < k),
          v m * coroot j (alpha (word.get m)) : ℤ) : WithBot ℤ)
      else ⊥
  | [], _, _ => by simp [polyhedralCrystal, AbstractCrystal.transport, tCrystal]
  | i :: rest, j, v => by
    simp only [polyhedralCrystal, AbstractCrystal.transport, AbstractCrystal.tensor_ε,
      elemCrystal, Fin.consEquiv_symm_apply]
    rw [polyhedralCrystal_ε rest j (Fin.tail v), finset_sup_add_coe]
    change max _ _ = Finset.univ.sup (fun k : Fin (rest.length + 1) ↦ _); rw [fin_sup_succ]
    congr 1
    · change (if j = i then ((-v 0 : ℤ) : WithBot ℤ) else ⊥) = if i = j then _ else ⊥
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    · apply Finset.sup_congr rfl; intro k _
      change (if rest.get k = j then _ else ⊥) + _ = if rest.get k = j then _ else ⊥
      split_ifs with hk
      · rw [wb_coe_add, map_zsmul, smul_eq_mul]; apply congrArg WithBot.some
        have hfilt : Finset.univ.filter (fun m : Fin (rest.length + 1) ↦ m < k.succ) =
            insert 0 ((Finset.univ.filter (fun m : Fin rest.length ↦ m < k)).image Fin.succ) := by
          ext m; cases m using Fin.cases with
          | zero => simp [Fin.succ_pos] | succ m' => simp [Fin.succ_lt_succ_iff]
        have hget (x : Fin rest.length) : (i :: rest).get x.succ = rest.get x := rfl
        dsimp only [List.length_cons]
        rw [hfilt, Finset.sum_insert (by simp),
          Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
        simp only [Fin.tail, List.get_cons_zero, hget]; ring
      · rfl
/-- Recursive raising formula on a cons-word polyhedral crystal. -/
theorem polyhedralCrystal_e_cons (i : I) (rest : List I) (j : I) (x : ℤ)
    (u : Fin rest.length → ℤ) : (polyhedralCrystal hdiag (i :: rest)).e j (Fin.cons x u) =
      if (polyhedralCrystal hdiag rest).ε j u ≤ (if j = i then ((x : ℤ) : WithBot ℤ) else ⊥) then
        if j = i then some (Fin.cons (x + 1) u) else none
      else ((polyhedralCrystal hdiag rest).e j u).map (Fin.cons x) := by
  simp only [polyhedralCrystal, AbstractCrystal.transport, AbstractCrystal.tensor_e,
    elemCrystal, Fin.consEquiv_symm_apply, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp only [Option.map_map] <;> rfl
/-- Recursive lowering formula on a cons-word polyhedral crystal. -/
theorem polyhedralCrystal_f_cons (i : I) (rest : List I) (j : I) (x : ℤ)
    (u : Fin rest.length → ℤ) : (polyhedralCrystal hdiag (i :: rest)).f j (Fin.cons x u) =
      if (polyhedralCrystal hdiag rest).ε j u < (if j = i then ((x : ℤ) : WithBot ℤ) else ⊥) then
        if j = i then some (Fin.cons (x - 1) u) else none
      else ((polyhedralCrystal hdiag rest).f j u).map (Fin.cons x) := by
  simp only [polyhedralCrystal, AbstractCrystal.transport, AbstractCrystal.tensor_f,
    elemCrystal, Fin.consEquiv_symm_apply, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp only [Option.map_map] <;> rfl
/-- If `j ∉ word`, then `f j` vanishes identically on $B_{\mathbf{i}}$. -/
theorem polyhedralCrystal_f_eq_none_of_not_mem (word : List I) (j : I) (hj : j ∉ word)
    (v : Fin word.length → ℤ) : (polyhedralCrystal hdiag word).f j v = none := by
  have hε : (polyhedralCrystal hdiag word).ε j v = ⊥ := by
    rw [polyhedralCrystal_ε, Finset.sup_eq_bot_iff]
    exact fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ (hj (h ▸ List.get_mem word k)).elim
  exact (polyhedralCrystal hdiag word).f_eq_none_of_φ_eq_bot
    (by rw [(polyhedralCrystal hdiag word).φ_eq_ε_add, hε, WithBot.bot_add])
end Polyhedral
end ElementaryCrystals

/-! ### Section 4: Rank-One $B(\infty)$ and Kashiwara's $B(\lambda)$ Realization -/
section RankOneBInfinity
open TauCeti.DynkinType TauCeti.NormalCrystal PaperLib.DynkinType PaperLib.NormalCrystal
/-- Simple root map for the simply-connected type $A_1$ root datum. -/
abbrev rankOneAlpha :=
  rootDatumAlpha (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
/-- Simple coroot pairing for the simply-connected type $A_1$ root datum. -/
abbrev rankOneCoroot :=
  rootDatumCoroot (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
/-- Rank-one infinity crystal $B(\infty) = \{ \tilde{f}^n u_\infty \mid n \in \mathbb{N} \}$. -/
def bInfinityRankOne : AbstractCrystal rankOneAlpha rankOneCoroot ℕ where
  wt n := fun _ ↦ -(2 * (n : ℤ))
  e _ | 0 => none | n + 1 => some n
  f _ n := some (n + 1); ε _ n := ((n : ℤ) : WithBot ℤ); φ _ n := ((-(n : ℤ) : ℤ) : WithBot ℤ)
  φ_eq_ε_add i n := by
    rw [wb_coe_add, rootDatumCoroot_apply, pairing_coroot_typeASimplyConnectedBase_support_one]
    exact congrArg WithBot.some (by omega)
  f_eq_some_iff {i a b} := by cases b <;> simp [eq_comm]
  wt_of_e_eq_some {i a b} h := by
    cases a with | zero => cases h | succ a =>
      cases h; ext k; simp only [Pi.add_apply, rankOneAlpha,
        root_typeASimplyConnectedBase_support_one]; push_cast; omega
  ε_of_e_eq_some {i a b} h := by
    cases a with | zero => cases h | succ a =>
      cases h; rw [wb_coe_add]; exact congrArg WithBot.some (by push_cast; omega)
  φ_of_e_eq_some {i a b} h := by
    cases a with | zero => cases h | succ a =>
      cases h; rw [wb_coe_add]; exact congrArg WithBot.some (by push_cast; omega)
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot
  f_eq_none_of_φ_eq_bot h := absurd h WithBot.coe_ne_bot
/-- Kashiwara's rank-one embedding $B(\infty) \hookrightarrow B_i$ sending $n \mapsto -n$. -/
def bInfinityRankOneToElem : AbstractCrystal.CrystalEmbedding bInfinityRankOne
    (elemCrystal (rootDatumCoroot_root_self _ _) rankOneSimpleRoot) where
  toFun n := -(n : ℤ)
  wt_toFun n := by ext k; simp only [elemCrystal, Pi.smul_apply, smul_eq_mul, rankOneAlpha,
                     root_typeASimplyConnectedBase_support_one, bInfinityRankOne]; ring
  ε_toFun i n := by simp [elemCrystal, bInfinityRankOne, eq_rankOneSimpleRoot i]
  e_of_eq_some {i a b} h := by
    cases a with | zero => cases h | succ a =>
      cases h; simp only [elemCrystal, eq_rankOneSimpleRoot i, ↓reduceIte, Option.some.injEq]
      push_cast; omega
  injective a b h := by dsimp only at h; omega
/-- Kashiwara's embedding $B(\infty) \hookrightarrow B_i$ is strict on lowering operators. -/
theorem bInfinityRankOneToElem_f (i : (typeASimplyConnectedBase 1).support) (n : ℕ) :
    (elemCrystal (rootDatumCoroot_root_self _ _) rankOneSimpleRoot).f i
      (bInfinityRankOneToElem n) = (bInfinityRankOne.f i n).map bInfinityRankOneToElem := by
  simp only [elemCrystal, eq_rankOneSimpleRoot i, ↓reduceIte, bInfinityRankOne, Option.map_some,
    Option.some.injEq]
  change -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ); push_cast; omega
/-- The tensor product crystal $B(\infty) \otimes R_{m\omega}$ in rank one. -/
abbrev bInfinityTruncCrystal (m : ℕ) : AbstractCrystal rankOneAlpha rankOneCoroot (ℕ × Unit) :=
  bInfinityRankOne.tensor (rCrystal rankOneAlpha rankOneCoroot (fun _ ↦ (m : ℤ)))
private lemma bInfinityTruncCrystal_e (m : ℕ) (i : (typeASimplyConnectedBase 1).support) (n : ℕ) :
    (bInfinityTruncCrystal m).e i (n, ()) =
      if n ≤ m then (bInfinityRankOne.e i n).map (·, ()) else none := by
  simp only [bInfinityTruncCrystal, tensor_rCrystal_e, bInfinityRankOne, rootDatumCoroot_apply,
    pairing_coroot_typeASimplyConnectedBase_support_one, WithBot.coe_le_coe, neg_le_neg_iff,
    Int.ofNat_le]
/-- Reachability from `(0, ())` in $B(\infty) \otimes R_{m\omega}$ cuts out `n ≤ m`. -/
theorem bInfinityTensorRCrystal_reachable_zero_iff (m : ℕ) (p : ℕ × Unit) :
    (bInfinityTruncCrystal m).graph.Reachable (0, ()) p ↔ p.1 ≤ m := by
  have hstep (i : (typeASimplyConnectedBase 1).support) (a b : ℕ)
      (h : (bInfinityTruncCrystal m).e i (a, ()) = some (b, ())) : a ≤ m ∧ b + 1 = a := by
    rw [bInfinityTruncCrystal_e] at h; split_ifs at h with ha
    cases a with | zero => cases h | succ a =>
      simp only [bInfinityRankOne, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; omega
  constructor
  · rintro ⟨w⟩
    have hinv : ∀ {u v : ℕ × Unit},
        (bInfinityTruncCrystal m).graph.Walk u v → u.1 ≤ m → v.1 ≤ m := by
      intro u v w; induction w with
      | nil => exact id
      | cons h _ ih =>
        rcases h with ⟨_, i, h | h⟩ <;> intro hu <;> (have := hstep i _ _ h; exact ih (by omega))
    exact hinv w (Nat.zero_le m)
  · rcases p with ⟨n, ⟨⟩⟩; intro hn; induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨by simp, rankOneSimpleRoot,
        Or.inr (by simp only [bInfinityTruncCrystal_e, hn, ↓reduceIte]; rfl)⟩)
/-- Rank-one truncation theorem: the `(0, ())` component of $B(\infty) \otimes R_{m\omega}$
is strictly isomorphic to `ofNormalCrystal (rankOneStd m)`. -/
def bInfinityTruncationIso (m : ℕ) : AbstractCrystal.StrictIso (ofNormalCrystal (rankOneStd m))
    ((bInfinityTruncCrystal m).component
      ((bInfinityTruncCrystal m).graph.connectedComponentMk (0, ()))) where
  toEquiv := {
    toFun := fun k ↦ ⟨(k.1, ()), by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        using ((bInfinityTensorRCrystal_reachable_zero_iff m _).mpr (by omega)).symm⟩,
    invFun := fun p ↦ ⟨p.1.1, by
      have hp := SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp p.2)
      have := (bInfinityTensorRCrystal_reachable_zero_iff m p.1).mp hp.symm; omega⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl }
  wt_toFun k := by
    ext j; simp [AbstractCrystal.component, bInfinityTruncCrystal, bInfinityRankOne, rCrystal,
      ofNormalCrystal, rankOneStd_wt_apply]; omega
  ε_toFun i k := by
    simp only [AbstractCrystal.component, bInfinityTruncCrystal, AbstractCrystal.tensor_ε,
      bInfinityRankOne, rCrystal, rootDatumCoroot_apply,
      pairing_coroot_typeASimplyConnectedBase_support_one, ofNormalCrystal, rankOneStd_ε,
      wb_coe_add, ← WithBot.coe_max]
    exact congrArg WithBot.some (by have := k.isLt; omega)
  e_toFun i k := by
    simp only [ofNormalCrystal, rankOneStd_e]; split_ifs with hk
    · rw [Option.map_some, AbstractCrystal.component_e_eq_some_iff]
      simp only [bInfinityTruncCrystal_e, show k.1 ≤ m by omega, ↓reduceIte]
      cases hval : k.1 with | zero => omega | succ n => simp [bInfinityRankOne]
    · rw [Option.map_none]
      exact Option.eq_none_iff_forall_ne_some.mpr fun _ he ↦ by
        rw [AbstractCrystal.component_e_eq_some_iff, bInfinityTruncCrystal_e] at he
        simp [bInfinityRankOne, show k.1 = 0 by omega] at he
end RankOneBInfinity

/-! ### Section 5: Algebraic Crystal Lattices and Crystal Bases over $A_0 = K[q]_{(q)}$ -/
section AlgebraicCrystalLattice
open TauCeti.DynkinType TauCeti.NormalCrystal PaperLib.DynkinType PaperLib.NormalCrystal
/-- The maximal ideal $(X) \subset K[X]$ corresponding to evaluation at $q = 0$. -/
noncomputable def idealSpanX (K : Type*) [CommRing K] : Ideal (Polynomial K) :=
  Ideal.span {Polynomial.X}
/-- `idealSpanX K` equals `Ideal.span {X - C 0}`. -/
theorem idealSpanX_eq_sub_zero (K : Type*) [CommRing K] :
    idealSpanX K = Ideal.span {Polynomial.X - Polynomial.C (0 : K)} := by simp [idealSpanX]
section LocalRing
variable (K : Type*) [Field K]
/-- Over a field `K`, the ideal `(X)` in `K[X]` is maximal. -/
instance instIsMaximalIdealSpanX : (idealSpanX K).IsMaximal := by
  rw [idealSpanX_eq_sub_zero, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField K)
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv.toMulEquiv
/-- Over a field `K`, the ideal `(X)` in `K[X]` is prime. -/
instance instIsPrimeIdealSpanX : (idealSpanX K).IsPrime := (instIsMaximalIdealSpanX K).isPrime
/-- Kashiwara's local ring $A_0 = \{ f/g \in K(q) \mid g(0) \neq 0 \} = K[q]_{(q)}$. -/
abbrev CrystalLocalRing : Type _ := Localization.AtPrime (idealSpanX K)
/-- The uniformizer $q \in A_0$. -/
noncomputable def crystalQ : CrystalLocalRing K := algebraMap (Polynomial K) _ Polynomial.X
/-- The principal maximal ideal $(q) \subset A_0$. -/
noncomputable def qIdeal : Ideal (CrystalLocalRing K) := Ideal.span {crystalQ K}
/-- The ideal `(q)` equals the unique maximal ideal of `CrystalLocalRing K`. -/
theorem qIdeal_eq_maximalIdeal : qIdeal K = IsLocalRing.maximalIdeal (CrystalLocalRing K) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (idealSpanX K) (CrystalLocalRing K)]
  simp [qIdeal, crystalQ, idealSpanX, Ideal.map_span]
/-- Residue field isomorphism $A_0 / q A_0 \simeq K$ induced by evaluation at $q = 0$. -/
noncomputable def crystalResidueEquiv : (CrystalLocalRing K ⧸ qIdeal K) ≃+* K :=
  (Ideal.quotEquivOfEq (qIdeal_eq_maximalIdeal K)).trans <|
    (IsLocalization.AtPrime.equivQuotMaximalIdeal (idealSpanX K)
      (CrystalLocalRing K)).symm.toRingEquiv.trans <|
    (Ideal.quotEquivOfEq (idealSpanX_eq_sub_zero K)).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : K)).toRingEquiv
/-- Evaluation ring homomorphism $A_0 \to K$ sending $q \mapsto 0$. -/
noncomputable def evalAtZero : CrystalLocalRing K →+* K :=
  (crystalResidueEquiv K).toRingHom.comp (Ideal.Quotient.mk (qIdeal K))
/-- `evalAtZero` evaluates polynomials at $0$. -/
@[simp, grind =] theorem evalAtZero_algebraMap (p : Polynomial K) :
    evalAtZero K (algebraMap (Polynomial K) (CrystalLocalRing K) p) = p.eval 0 := by
  simp only [evalAtZero, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    crystalResidueEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, AlgEquiv.coe_toRingEquiv]
  rw [← IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk (idealSpanX K)
      (CrystalLocalRing K) p,
    AlgEquiv.symm_apply_apply, Ideal.quotEquivOfEq_mk, Polynomial.quotientSpanXSubCAlgEquiv_mk]
/-- `evalAtZero` acts as the identity on constant scalars $a \in K$. -/
@[simp, grind =] theorem evalAtZero_algebraMap_K (a : K) :
    evalAtZero K (algebraMap K (CrystalLocalRing K) a) = a := by
  change evalAtZero K (algebraMap (Polynomial K) (CrystalLocalRing K) (Polynomial.C a)) = a
  rw [evalAtZero_algebraMap, Polynomial.eval_C]
/-- The kernel of `evalAtZero K` is precisely `qIdeal K`. -/
theorem evalAtZero_eq_zero_iff (r : CrystalLocalRing K) :
    evalAtZero K r = 0 ↔ r ∈ qIdeal K := by simp [evalAtZero, Ideal.Quotient.eq_zero_iff_mem]
/-- Canonical $K[q]$-algebra embedding of $A_0$ into the rational function field $K(q)$. -/
noncomputable def crystalToFractionRing :
    CrystalLocalRing K →ₐ[Polynomial K] FractionRing (Polynomial K) :=
  Localization.mapToFractionRing (FractionRing (Polynomial K)) (idealSpanX K).primeCompl
    (CrystalLocalRing K) (idealSpanX K).primeCompl_le_nonZeroDivisors
/-- Compatibility of `crystalToFractionRing` with `algebraMap`. -/
@[grind =] theorem crystalToFractionRing_algebraMap (p : Polynomial K) :
    crystalToFractionRing K (algebraMap (Polynomial K) (CrystalLocalRing K) p) =
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) p :=
  (crystalToFractionRing K).commutes p
/-- Injectivity of `crystalToFractionRing K`. -/
theorem crystalToFractionRing_injective : Function.Injective (crystalToFractionRing K) :=
  (IsLocalization.lift_injective_iff _).2 fun _ _ ↦
    ⟨fun h ↦ congrArg _ (IsLocalization.injective (CrystalLocalRing K)
        (idealSpanX K).primeCompl_le_nonZeroDivisors h),
      fun h ↦ congrArg _ (IsFractionRing.injective (Polynomial K) _ h)⟩
/-- Scoped algebra making `FractionRing (Polynomial K)` a `CrystalLocalRing K`-algebra. -/
noncomputable scoped instance instAlgebraCrystalFractionRing :
    Algebra (CrystalLocalRing K) (FractionRing (Polynomial K)) :=
  (crystalToFractionRing K).toRingHom.toAlgebra
/-- Scalar tower `K → CrystalLocalRing K → FractionRing (Polynomial K)`. -/
scoped instance instScalarTowerKCrystalFractionRing :
    IsScalarTower K (CrystalLocalRing K) (FractionRing (Polynomial K)) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (crystalToFractionRing_algebraMap K (Polynomial.C a)).symm
/-- The submodule $q L \subseteq L$ for an $A_0$-submodule $L \subseteq M$. -/
noncomputable def qSubmodule {M : Type*} [AddCommGroup M] [Module (CrystalLocalRing K) M]
    (L : Submodule (CrystalLocalRing K) M) : Submodule (CrystalLocalRing K) L := qIdeal K • ⊤
end LocalRing

section LatticeDefs
variable {I X K M : Type*} [Field K] [AddCommGroup M]
  [Module (FractionRing (Polynomial K)) M] [Module (CrystalLocalRing K) M]
  [IsScalarTower (CrystalLocalRing K) (FractionRing (Polynomial K)) M]
/-- Kashiwara operator induced on $L / q L$ by a stable $K(q)$-linear operator on $M$. -/
noncomputable def inducedCrystalOp {L : Submodule (CrystalLocalRing K) M}
    (T : M →ₗ[FractionRing (Polynomial K)] M) (hT : ∀ x ∈ L, T x ∈ L) :
    (L ⧸ qSubmodule K L) →ₗ[CrystalLocalRing K] (L ⧸ qSubmodule K L) :=
  let f : L →ₗ[CrystalLocalRing K] L := (T.restrictScalars (CrystalLocalRing K)).restrict hT
  Submodule.mapQ (qSubmodule K L) (qSubmodule K L) f fun _ hx ↦ Submodule.smul_induction_on hx
    (fun r hr y _ ↦ show f (r • y) ∈ qSubmodule K L by
      rw [f.map_smul]; exact Submodule.smul_mem_smul hr trivial)
    (fun y z hy hz ↦ show f (y + z) ∈ qSubmodule K L by
      rw [f.map_add]; exact Submodule.add_mem _ hy hz)
/-- Evaluation of `inducedCrystalOp` on a quotient class in $L / q L$. -/
@[simp, grind =] theorem inducedCrystalOp_mk {L : Submodule (CrystalLocalRing K) M}
    (T : M →ₗ[FractionRing (Polynomial K)] M) (hT : ∀ x ∈ L, T x ∈ L) (x : L) :
    inducedCrystalOp T hT (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨T x.1, hT x.1 x.2⟩ := rfl
/-- An $A_0$-submodule $L \subseteq M$ is a **crystal lattice** if it is free over $A_0$,
spans $M$ over $K(q)$, decomposes into weight intersections, and is stable under `eOp`/`fOp`. -/
structure IsCrystalLattice (wtSpace : X → Submodule (FractionRing (Polynomial K)) M)
    (eOp fOp : I → M →ₗ[FractionRing (Polynomial K)] M)
    (L : Submodule (CrystalLocalRing K) M) : Prop where
  /-- $L$ is a free $A_0$-module. -/
  free : Module.Free (CrystalLocalRing K) L
  /-- $L$ spans $M$ over $K(q)$. -/
  span_eq_top : Submodule.span (FractionRing (Polynomial K)) (L : Set M) = ⊤
  /-- Weight-space decomposition of $L$. -/
  weight_decomp : ⨆ μ : X, L ⊓ (wtSpace μ).restrictScalars (CrystalLocalRing K) = L
  /-- Stability under $\tilde{e}_i$. -/
  e_stable : ∀ i, ∀ x ∈ L, eOp i x ∈ L
  /-- Stability under $\tilde{f}_i$. -/
  f_stable : ∀ i, ∀ x ∈ L, fOp i x ∈ L
/-- A pair $(L, B)$ is a **crystal basis** at $q = 0$ if $L$ is a crystal lattice and $B$ is a
homogeneous $K$-basis of $L / q L$ stabilized in $B \cup \{0\}$ by `eOp` and `fOp`. -/
structure IsCrystalBasis {ι : Type*} [Module K M] [IsScalarTower K (CrystalLocalRing K) M]
    (wtSpace : X → Submodule (FractionRing (Polynomial K)) M)
    (eOp fOp : I → M →ₗ[FractionRing (Polynomial K)] M)
    (L : Submodule (CrystalLocalRing K) M)
    (B : Module.Basis ι K (L ⧸ qSubmodule K L)) (wtB : ι → X) : Prop where
  /-- $L$ is a crystal lattice. -/
  isLattice : IsCrystalLattice wtSpace eOp fOp L
  /-- Each basis element lifts to a homogeneous weight vector in $L \cap M_{\mathrm{wt}(b)}$. -/
  wt_mem : ∀ b : ι, ∃ x : L, x.1 ∈ wtSpace (wtB b) ∧ Submodule.Quotient.mk x = B b
  /-- Induced raising operators preserve $B \cup \{0\}$. -/
  e_mem : ∀ i (b : ι), inducedCrystalOp (eOp i) (isLattice.e_stable i) (B b) = 0 ∨
      ∃ b' : ι, inducedCrystalOp (eOp i) (isLattice.e_stable i) (B b) = B b'
  /-- Induced lowering operators preserve $B \cup \{0\}$. -/
  f_mem : ∀ i (b : ι), inducedCrystalOp (fOp i) (isLattice.f_stable i) (B b) = 0 ∨
      ∃ b' : ι, inducedCrystalOp (fOp i) (isLattice.f_stable i) (B b) = B b'
  /-- Partial-inverse symmetry between $\tilde{f}_i$ and $\tilde{e}_i$ on $B$. -/
  f_eq_iff_e_eq : ∀ i (b b' : ι),
    inducedCrystalOp (fOp i) (isLattice.f_stable i) (B b) = B b' ↔
      inducedCrystalOp (eOp i) (isLattice.e_stable i) (B b') = B b
end LatticeDefs

section BasisOps
variable {R K V ι : Type*} [Ring R] [Field K] [AddCommGroup V] [Module R V] [Module K V]
/-- Partial crystal operator extracted on a basis `B` from an operator `T` on $L / q L$. -/
noncomputable def crystalOpOnBasis (B : Module.Basis ι K V) (T : V →ₗ[R] V) (b : ι) : Option ι :=
  have := Classical.propDecidable
  if h : ∃ b' : ι, T (B b) = B b' then some h.choose else none
/-- Characterization of `crystalOpOnBasis B T b = some b'`. -/
theorem crystalOpOnBasis_eq_some_iff (B : Module.Basis ι K V) (T : V →ₗ[R] V) (b b' : ι) :
    crystalOpOnBasis B T b = some b' ↔ T (B b) = B b' := by
  classical
  simp only [crystalOpOnBasis]; split_ifs with h
  · exact ⟨fun heq ↦ Option.some.inj heq ▸ h.choose_spec,
      fun heq ↦ congrArg some (B.injective (h.choose_spec.symm.trans heq))⟩
  · exact ⟨False.elim, fun heq ↦ (h ⟨b', heq⟩).elim⟩
/-- If `T (B b) = 0`, then `crystalOpOnBasis B T b = none`. -/
theorem crystalOpOnBasis_eq_none_of_zero (B : Module.Basis ι K V) (T : V →ₗ[R] V) (b : ι)
    (h0 : T (B b) = 0) : crystalOpOnBasis B T b = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun b' h ↦
    B.ne_zero b' (((crystalOpOnBasis_eq_some_iff B T b b').mp h).symm.trans h0)
end BasisOps

section RankOneBasis
variable (K : Type*) [Field K] (m : ℕ)
/-- Weight space of weight `μ` in $V(m) = K(q)^{m+1}$ (basis $v_k = F^{(k)} v_0$). -/
noncomputable def rankOneWtSpace (μ : Fin 1 → ℤ) :
    Submodule (FractionRing (Polynomial K)) (Fin (m + 1) → FractionRing (Polynomial K)) :=
  Submodule.span (FractionRing (Polynomial K))
    {v | ∃ k : Fin (m + 1), (fun _ : Fin 1 ↦ (m : ℤ) - 2 * (k : ℤ)) = μ ∧
      v = Pi.single k (1 : FractionRing (Polynomial K))}
/-- Raising Kashiwara operator $\tilde{e}$ on $V(m)$ sending $v_k \mapsto v_{k-1}$. -/
noncomputable def rankOneEOp (_ : (typeASimplyConnectedBase 1).support) :
    (Fin (m + 1) → FractionRing (Polynomial K)) →ₗ[FractionRing (Polynomial K)]
      (Fin (m + 1) → FractionRing (Polynomial K)) where
  toFun v k := if h : (k : ℕ) + 1 < m + 1 then v ⟨k.1 + 1, h⟩ else 0
  map_add' _ _ := by ext k; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
/-- Lowering Kashiwara operator $\tilde{f}$ on $V(m)$ sending $v_k \mapsto v_{k+1}$. -/
noncomputable def rankOneFOp (_ : (typeASimplyConnectedBase 1).support) :
    (Fin (m + 1) → FractionRing (Polynomial K)) →ₗ[FractionRing (Polynomial K)]
      (Fin (m + 1) → FractionRing (Polynomial K)) where
  toFun v k := if h : 0 < (k : ℕ) then v ⟨k.1 - 1, by omega⟩ else 0
  map_add' _ _ := by ext k; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext k; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
/-- The standard crystal lattice $L(m) = \bigoplus_{k=0}^m A_0 v_k \subset V(m)$. -/
noncomputable def rankOneCrystalLattice :
    Submodule (CrystalLocalRing K) (Fin (m + 1) → FractionRing (Polynomial K)) where
  carrier := {v | ∀ k, v k ∈ Set.range (crystalToFractionRing K)}
  zero_mem' _ := ⟨0, map_zero _⟩
  add_mem' hu hv k := by obtain ⟨a, ha⟩ := hu k; obtain ⟨b, hb⟩ := hv k
                         exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  smul_mem' r _ hv k := by obtain ⟨a, ha⟩ := hv k; exact ⟨r * a, by rw [map_mul, ha]; rfl⟩
/-- Stability of $L(m)$ under $\tilde{e}$. -/
theorem rankOneEOp_stable (i : (typeASimplyConnectedBase 1).support) :
    ∀ x ∈ rankOneCrystalLattice K m, rankOneEOp K m i x ∈ rankOneCrystalLattice K m := by
  intro x hx k; dsimp only [rankOneEOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hk; exacts [hx ⟨k.1 + 1, hk⟩, ⟨0, map_zero _⟩]
/-- Stability of $L(m)$ under $\tilde{f}$. -/
theorem rankOneFOp_stable (i : (typeASimplyConnectedBase 1).support) :
    ∀ x ∈ rankOneCrystalLattice K m, rankOneFOp K m i x ∈ rankOneCrystalLattice K m := by
  intro x hx k; dsimp only [rankOneFOp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hk; exacts [hx ⟨k.1 - 1, by omega⟩, ⟨0, map_zero _⟩]
/-- Linear equivalence $A_0^{m+1} \simeq_{A_0} L(m)$. -/
noncomputable def rankOneLatticeEquiv :
    (Fin (m + 1) → CrystalLocalRing K) ≃ₗ[CrystalLocalRing K] rankOneCrystalLattice K m where
  toFun w := ⟨fun k ↦ crystalToFractionRing K (w k), fun k ↦ ⟨w k, rfl⟩⟩
  invFun v k := (v.2 k).choose
  left_inv w := funext fun k ↦ crystalToFractionRing_injective K <|
    (⟨w k, rfl⟩ : crystalToFractionRing K (w k) ∈ Set.range (crystalToFractionRing K)).choose_spec
  right_inv v := Subtype.ext (funext fun k ↦ (v.2 k).choose_spec)
  map_add' _ _ := by ext k; exact map_add _ _ _
  map_smul' _ _ := by ext k; exact map_mul _ _ _
private lemma rankOneLatticeEquiv_single_val (k : Fin (m + 1)) :
    (rankOneLatticeEquiv K m (Pi.single k 1)).1 =
      Pi.single k (1 : FractionRing (Polynomial K)) := by
  ext j; simp only [rankOneLatticeEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_apply]; split_ifs <;> simp
/-- $K$-linear isomorphism $L(m) / q L(m) \simeq_K K^{m+1}$ via evaluation at $q = 0$. -/
noncomputable def rankOneQuotEquiv :
    (rankOneCrystalLattice K m ⧸ qSubmodule K (rankOneCrystalLattice K m)) ≃ₗ[K]
      (Fin (m + 1) → K) := by
  let e := rankOneLatticeEquiv K m
  let φ : rankOneCrystalLattice K m →ₗ[K] (Fin (m + 1) → K) :=
    { toFun := fun v k ↦ evalAtZero K (e.symm v k)
      map_add' := fun u v ↦ funext fun k ↦ by change evalAtZero K (e.symm (u + v) k) = _
                                              rw [map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun a v ↦ funext fun k ↦ by
        change evalAtZero K (e.symm (a • v) k) = a * _
        rw [← IsScalarTower.algebraMap_smul (CrystalLocalRing K) a v, e.symm.map_smul,
          Pi.smul_apply, smul_eq_mul, map_mul, evalAtZero_algebraMap_K] }
  have hker : LinearMap.ker φ = (qSubmodule K (rankOneCrystalLattice K m)).restrictScalars K := by
    ext v; simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, funext_iff, Pi.zero_apply]
    refine ⟨fun hv ↦ ?_, fun hv k ↦ Submodule.smul_induction_on hv (fun r hr y _ ↦ ?_)
      (fun y z hy hz ↦ by change φ (y + z) k = 0; rw [map_add, Pi.add_apply, hy, hz, add_zero])⟩
    · rw [show v = ∑ k : Fin (m + 1), e.symm v k • e (Pi.single k 1) from e.symm.injective (by
        change e.symm.toLinearMap v = e.symm.toLinearMap _; rw [map_sum]; ext j
        simp [Pi.single_apply])]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem_smul ((evalAtZero_eq_zero_iff K _).mp (hv k)) trivial
    · change evalAtZero K (e.symm (r • y) k) = 0
      rw [e.symm.map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
        (evalAtZero_eq_zero_iff K r).mpr hr, zero_mul]
  exact LinearEquiv.ofBijective
    (Submodule.liftQ ((qSubmodule K (rankOneCrystalLattice K m)).restrictScalars K) φ hker.ge)
    ⟨LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]),
      fun w ↦ ⟨Submodule.Quotient.mk (e (fun k ↦ algebraMap K (CrystalLocalRing K) (w k))),
        funext fun k ↦ by change evalAtZero K (e.symm _ k) = w k
                          rw [LinearEquiv.symm_apply_apply, evalAtZero_algebraMap_K]⟩⟩
/-- Explicit $K$-basis $B(m)$ of $L(m) / q L(m)$ indexed by `Fin (m + 1)`. -/
noncomputable def rankOneCrystalBasis : Module.Basis (Fin (m + 1)) K
    (rankOneCrystalLattice K m ⧸ qSubmodule K (rankOneCrystalLattice K m)) :=
  (Pi.basisFun K (Fin (m + 1))).map (rankOneQuotEquiv K m).symm
/-- Each basis element $B(m)_k$ is the class of the standard vector $v_k \in L(m)$. -/
theorem rankOneCrystalBasis_apply (k : Fin (m + 1)) : rankOneCrystalBasis K m k =
    Submodule.Quotient.mk (rankOneLatticeEquiv K m (Pi.single k 1)) := by
  apply (rankOneQuotEquiv K m).injective
  simp only [rankOneCrystalBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.apply_symm_apply]
  ext j; change Pi.single (M := fun _ : Fin (m + 1) ↦ K) k 1 j =
    evalAtZero K ((rankOneLatticeEquiv K m).symm (rankOneLatticeEquiv K m (Pi.single k 1)) j)
  rw [LinearEquiv.symm_apply_apply]; by_cases h : j = k <;> simp [h]
private lemma induced_rankOneOp_basis {T : (Fin (m + 1) → FractionRing (Polynomial K)) →ₗ[_] _}
    (hT : ∀ x ∈ rankOneCrystalLattice K m, T x ∈ rankOneCrystalLattice K m)
    {p : Prop} [Decidable p] {k : Fin (m + 1)} {k' : p → Fin (m + 1)}
    (h0 : T (Pi.single k 1) = if hp : p then Pi.single (k' hp) 1 else 0) :
    inducedCrystalOp T hT (rankOneCrystalBasis K m k) =
      if hp : p then rankOneCrystalBasis K m (k' hp) else 0 := by
  rw [rankOneCrystalBasis_apply, inducedCrystalOp_mk]; split_ifs with hp
  · rw [rankOneCrystalBasis_apply]; congr 1; apply Subtype.ext
    simp [rankOneLatticeEquiv_single_val, h0, hp]
  · rw [show (⟨T _, _⟩ : rankOneCrystalLattice K m) = 0 from Subtype.ext
      (by simp [rankOneLatticeEquiv_single_val, h0, hp]), Submodule.Quotient.mk_zero]
private lemma inducedCrystalOp_rankOneEOp_basis (i : (typeASimplyConnectedBase 1).support)
    (k : Fin (m + 1)) :
    inducedCrystalOp (rankOneEOp K m i) (rankOneEOp_stable K m i) (rankOneCrystalBasis K m k) =
      if h : 0 < (k : ℕ) then rankOneCrystalBasis K m ⟨k.1 - 1, by omega⟩ else 0 :=
  induced_rankOneOp_basis K m (rankOneEOp_stable K m i) <| by
    ext j; have := j.isLt; have := k.isLt
    dsimp only [rankOneEOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
    · split_ifs <;> first | rfl | omega
    · exact ite_eq_right_iff.mpr fun _ ↦ by omega
    · exact (ite_eq_right_iff.mpr fun _ ↦ by omega).symm
private lemma inducedCrystalOp_rankOneFOp_basis (i : (typeASimplyConnectedBase 1).support)
    (k : Fin (m + 1)) :
    inducedCrystalOp (rankOneFOp K m i) (rankOneFOp_stable K m i) (rankOneCrystalBasis K m k) =
      if h : (k : ℕ) < m then rankOneCrystalBasis K m ⟨k.1 + 1, by omega⟩ else 0 :=
  induced_rankOneOp_basis K m (rankOneFOp_stable K m i) <| by
    ext j; have := j.isLt; have := k.isLt
    dsimp only [rankOneFOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
    · split_ifs <;> first | rfl | omega
    · exact ite_eq_right_iff.mpr fun _ ↦ by omega
    · exact (ite_eq_right_iff.mpr fun _ ↦ by omega).symm
/-- Unconditional proof that $(L(m), B(m))$ is a crystal basis at $q = 0$ for $V(m)$. -/
theorem isCrystalBasis_rankOne : IsCrystalBasis (rankOneWtSpace K m) (rankOneEOp K m)
    (rankOneFOp K m) (rankOneCrystalLattice K m) (rankOneCrystalBasis K m)
    (fun k _ ↦ (m : ℤ) - 2 * (k : ℤ)) := by
  have hsum (u : Fin (m + 1) → FractionRing (Polynomial K)) :
      u = ∑ k : Fin (m + 1), u k • Pi.single k (1 : FractionRing (Polynomial K)) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hlat : IsCrystalLattice (rankOneWtSpace K m) (rankOneEOp K m) (rankOneFOp K m)
      (rankOneCrystalLattice K m) :=
    ⟨Module.Free.of_equiv (rankOneLatticeEquiv K m), eq_top_iff.mpr fun v _ ↦ by
      rw [hsum v]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (rankOneLatticeEquiv_single_val K m k ▸
          (rankOneLatticeEquiv K m (Pi.single k 1)).2)),
      le_antisymm (iSup_le fun _ ↦ inf_le_left) fun v hv ↦ by
        rw [hsum v]; refine Submodule.sum_mem _ fun k _ ↦
          Submodule.mem_iSup_of_mem (fun _ : Fin 1 ↦ (m : ℤ) - 2 * (k : ℤ)) ⟨fun j ↦ ?_,
            Submodule.smul_mem (rankOneWtSpace K m _) _ (Submodule.subset_span ⟨k, rfl, rfl⟩)⟩
        obtain ⟨a, ha⟩ := hv k; by_cases h : j = k
        · subst h; exact ⟨a, by simp [ha]⟩
        · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩,
      rankOneEOp_stable K m, rankOneFOp_stable K m⟩
  refine ⟨hlat, fun k ↦ ⟨rankOneLatticeEquiv K m (Pi.single k 1),
      rankOneLatticeEquiv_single_val K m k ▸ Submodule.subset_span ⟨k, rfl, rfl⟩,
      (rankOneCrystalBasis_apply K m k).symm⟩,
    fun i k ↦ by rw [inducedCrystalOp_rankOneEOp_basis]; split_ifs
                 exacts [Or.inr ⟨⟨k.1 - 1, by omega⟩, rfl⟩, Or.inl rfl],
    fun i k ↦ by rw [inducedCrystalOp_rankOneFOp_basis]; split_ifs
                 exacts [Or.inr ⟨⟨k.1 + 1, by omega⟩, rfl⟩, Or.inl rfl],
    fun i k k' ↦ by
      rw [inducedCrystalOp_rankOneFOp_basis, inducedCrystalOp_rankOneEOp_basis]; split_ifs
      · simp only [(rankOneCrystalBasis K m).injective.eq_iff, Fin.ext_iff]; omega
      all_goals refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        first | exact ((rankOneCrystalBasis K m).ne_zero _ h.symm).elim
              | (have := congrArg Fin.val ((rankOneCrystalBasis K m).injective h)
                 dsimp at this; omega)⟩
private lemma rankOneBasis_e_eq (i : (typeASimplyConnectedBase 1).support) (k : Fin (m + 1)) :
    crystalOpOnBasis (rankOneCrystalBasis K m)
      (inducedCrystalOp (rankOneEOp K m i) (rankOneEOp_stable K m i)) k =
      (rankOneStd m).e i k := by
  rw [rankOneStd_e]; split_ifs
  exacts [(crystalOpOnBasis_eq_some_iff _ _ _ _).mpr
      (by rw [inducedCrystalOp_rankOneEOp_basis]; split_ifs; rfl),
    crystalOpOnBasis_eq_none_of_zero _ _ _
      (by rw [inducedCrystalOp_rankOneEOp_basis]; split_ifs; rfl)]
/-- Abstract crystal on `Fin (m + 1)` induced directly by the crystal basis $(L(m), B(m))$. -/
noncomputable def rankOneBasisCrystal :
    AbstractCrystal rankOneAlpha rankOneCoroot (Fin (m + 1)) where
  wt := (ofNormalCrystal (rankOneStd m)).wt
  e i := crystalOpOnBasis (rankOneCrystalBasis K m)
    (inducedCrystalOp (rankOneEOp K m i) (rankOneEOp_stable K m i))
  f i := crystalOpOnBasis (rankOneCrystalBasis K m)
    (inducedCrystalOp (rankOneFOp K m i) (rankOneFOp_stable K m i))
  ε := (ofNormalCrystal (rankOneStd m)).ε; φ := (ofNormalCrystal (rankOneStd m)).φ
  φ_eq_ε_add := (ofNormalCrystal (rankOneStd m)).φ_eq_ε_add
  f_eq_some_iff {i k k'} := by
    rw [crystalOpOnBasis_eq_some_iff, crystalOpOnBasis_eq_some_iff]
    exact (isCrystalBasis_rankOne K m).f_eq_iff_e_eq i k k'
  wt_of_e_eq_some h := by rw [rankOneBasis_e_eq] at h; exact (rankOneStd m).wt_of_e_eq_some h
  ε_of_e_eq_some h := by
    rw [rankOneBasis_e_eq] at h; exact (ofNormalCrystal (rankOneStd m)).ε_of_e_eq_some h
  φ_of_e_eq_some h := by
    rw [rankOneBasis_e_eq] at h; exact (ofNormalCrystal (rankOneStd m)).φ_of_e_eq_some h
  e_eq_none_of_ε_eq_bot h := absurd h WithBot.coe_ne_bot
  f_eq_none_of_φ_eq_bot h := absurd h WithBot.coe_ne_bot
/-- Strict isomorphism between the crystal on $B(m) \subset L(m)/qL(m)$ and `rankOneStd m`. -/
noncomputable def rankOneBasisCrystalIso :
    AbstractCrystal.StrictIso (rankOneBasisCrystal K m) (ofNormalCrystal (rankOneStd m)) where
  toEquiv := Equiv.refl (Fin (m + 1)); wt_toFun _ := rfl; ε_toFun _ _ := rfl
  e_toFun i k := by
    change (rankOneStd m).e i k = ((rankOneBasisCrystal K m).e i k).map id
    rw [Option.map_id_fun, id_eq]; exact (rankOneBasis_e_eq K m i k).symm
end RankOneBasis
end AlgebraicCrystalLattice

/-! ### Section 6: Berenstein--Kazhdan Positive Geometric Crystals and Tropicalization -/
section PositiveGeometricCrystal
/-- Strictly positive real numbers $\mathbb{R}_{> 0}$. -/
abbrev PosReal := {x : ℝ // 0 < x}
/-- Berenstein--Kazhdan **positive geometric crystal** over a Cartan matrix on `X`. -/
structure PositiveGeometricCrystal {I : Type*} (cartan : I → I → ℤ) (X : Type*) where
  /-- Positive weight coordinates $\gamma_i : X \to \mathbb{R}_{>0}$. -/
  gamma : I → X → PosReal
  /-- Positive string functions $\varepsilon_i : X \to \mathbb{R}_{>0}$. -/
  eps : I → X → PosReal
  /-- Positive $\mathbb{R}_{>0}$-action $e_i : \mathbb{R}_{>0} \times X \to X$. -/
  e : I → PosReal → X → X
  /-- Unit action law $e_i(1, x) = x$. -/
  e_one (i : I) (x : X) : e i ⟨1, zero_lt_one⟩ x = x
  /-- Multiplicative action law $e_i(c_1 c_2, x) = e_i(c_1, e_i(c_2, x))$. -/
  e_mul (i : I) (c₁ c₂ : PosReal) (x : X) :
    e i ⟨c₁.1 * c₂.1, mul_pos c₁.2 c₂.2⟩ x = e i c₁ (e i c₂ x)
  /-- Weight equivariance $\gamma_j(e_i(c, x)) = c^{a_{ji}} \gamma_j(x)$. -/
  gamma_e (i j : I) (c : PosReal) (x : X) :
    (gamma j (e i c x)).1 = c.1 ^ (cartan j i) * (gamma j x).1
  /-- String equivariance $\varepsilon_i(e_i(c, x)) = c^{-1} \varepsilon_i(x)$. -/
  eps_e (i : I) (c : PosReal) (x : X) : (eps i (e i c x)).1 = c.1⁻¹ * (eps i x).1

namespace PositiveGeometricCrystal
variable {I X₁ X₂ : Type*} {cartan : I → I → ℤ}
  (G₁ : PositiveGeometricCrystal cartan X₁) (G₂ : PositiveGeometricCrystal cartan X₂)
/-- Dual string function $\varphi_i(x) = \varepsilon_i(x) \gamma_i(x)$. -/
def phi (i : I) (x : X₁) : PosReal :=
  ⟨(G₁.eps i x).1 * (G₁.gamma i x).1, mul_pos (G₁.eps i x).2 (G₁.gamma i x).2⟩
/-- Evaluation of `phi`. -/
@[simp, grind =] theorem phi_val (i : I) (x : X₁) :
    (G₁.phi i x).1 = (G₁.eps i x).1 * (G₁.gamma i x).1 := rfl
/-- Equivariance $\varphi_i(e_i(c, x)) = c \varphi_i(x)$ when $a_{ii} = 2$. -/
theorem phi_e (hdiag : ∀ i, cartan i i = 2) (i : I) (c : PosReal) (x : X₁) :
    (G₁.phi i (G₁.e i c x)).1 = c.1 * (G₁.phi i x).1 := by
  have hc := ne_of_gt c.2; rw [phi_val, G₁.eps_e, G₁.gamma_e, hdiag i, phi_val, zpow_two]
  field_simp [hc]
/-- Left shift factor $c_1(c; x_1, x_2)$ in the Berenstein--Kazhdan geometric product. -/
noncomputable def prodShiftLeft (i : I) (c : PosReal) (x₁ : X₁) (x₂ : X₂) : PosReal :=
  ⟨(c.1 * (G₁.phi i x₁).1 + (G₂.eps i x₂).1) / ((G₁.phi i x₁).1 + (G₂.eps i x₂).1),
    div_pos (add_pos (mul_pos c.2 (G₁.phi i x₁).2) (G₂.eps i x₂).2)
      (add_pos (G₁.phi i x₁).2 (G₂.eps i x₂).2)⟩
/-- Right shift factor $c_2(c; x_1, x_2)$ in the Berenstein--Kazhdan geometric product. -/
noncomputable def prodShiftRight (i : I) (c : PosReal) (x₁ : X₁) (x₂ : X₂) : PosReal :=
  ⟨(c.1 * ((G₁.phi i x₁).1 + (G₂.eps i x₂).1)) / (c.1 * (G₁.phi i x₁).1 + (G₂.eps i x₂).1),
    div_pos (mul_pos c.2 (add_pos (G₁.phi i x₁).2 (G₂.eps i x₂).2))
      (add_pos (mul_pos c.2 (G₁.phi i x₁).2) (G₂.eps i x₂).2)⟩
/-- Berenstein--Kazhdan **product** $X_1 \times X_2$ of two positive geometric crystals. -/
noncomputable def prod (hdiag : ∀ i, cartan i i = 2) :
    PositiveGeometricCrystal cartan (X₁ × X₂) where
  gamma i p := ⟨(G₁.gamma i p.1).1 * (G₂.gamma i p.2).1,
    mul_pos (G₁.gamma i p.1).2 (G₂.gamma i p.2).2⟩
  eps i p := ⟨(G₁.eps i p.1).1 + (G₂.eps i p.2).1 * (G₁.gamma i p.1).1⁻¹,
    add_pos (G₁.eps i p.1).2 (mul_pos (G₂.eps i p.2).2 (inv_pos.mpr (G₁.gamma i p.1).2))⟩
  e i c p := (G₁.e i (G₁.prodShiftLeft G₂ i c p.1 p.2) p.1,
    G₂.e i (G₁.prodShiftRight G₂ i c p.1 p.2) p.2)
  e_one i p := by
    have hd := ne_of_gt (add_pos (G₁.phi i p.1).2 (G₂.eps i p.2).2)
    rw [show G₁.prodShiftLeft G₂ i ⟨1, zero_lt_one⟩ p.1 p.2 = ⟨1, zero_lt_one⟩ from
        Subtype.ext (by simp only [prodShiftLeft, one_mul]; exact div_self hd),
      show G₁.prodShiftRight G₂ i ⟨1, zero_lt_one⟩ p.1 p.2 = ⟨1, zero_lt_one⟩ from
        Subtype.ext (by simp only [prodShiftRight, one_mul]; exact div_self hd),
      G₁.e_one, G₂.e_one]
  e_mul i c₁ c₂ p := by
    have hφ := (G₁.phi i p.1).2; have hε := (G₂.eps i p.2).2; have hc₂ := ne_of_gt c₂.2
    have hd0 := ne_of_gt (add_pos hφ hε); have hd2 := ne_of_gt (add_pos (mul_pos c₂.2 hφ) hε)
    have hd12 := ne_of_gt (add_pos (mul_pos (mul_pos c₁.2 c₂.2) hφ) hε)
    apply Prod.ext
    · dsimp only; rw [← G₁.e_mul]; congr 1; apply Subtype.ext
      simp only [prodShiftLeft, prodShiftRight, G₁.phi_e hdiag, G₂.eps_e]
      field_simp [hd0, hd2, hc₂]
    · dsimp only; rw [← G₂.e_mul]; congr 1; apply Subtype.ext
      simp only [prodShiftLeft, prodShiftRight, G₁.phi_e hdiag, G₂.eps_e]
      field_simp [hd0, hd2, hd12, hc₂]
  gamma_e i j c p := by
    have hd0 := ne_of_gt (add_pos (G₁.phi i p.1).2 (G₂.eps i p.2).2)
    have hdc := ne_of_gt (add_pos (mul_pos c.2 (G₁.phi i p.1).2) (G₂.eps i p.2).2)
    have hp : (G₁.prodShiftLeft G₂ i c p.1 p.2).1 *
        (G₁.prodShiftRight G₂ i c p.1 p.2).1 = c.1 := by
      simp only [prodShiftLeft, prodShiftRight]; field_simp [hd0, hdc]
    simp only [G₁.gamma_e, G₂.gamma_e]; rw [← hp, mul_zpow]; ring
  eps_e i c p := by
    have hg₁ := ne_of_gt (G₁.gamma i p.1).2; have hc := ne_of_gt c.2
    have hd0 := ne_of_gt (add_pos (mul_pos (G₁.eps i p.1).2 (G₁.gamma i p.1).2) (G₂.eps i p.2).2)
    have hdc := ne_of_gt (add_pos (mul_pos (mul_pos c.2 (G₁.eps i p.1).2) (G₁.gamma i p.1).2)
      (G₂.eps i p.2).2)
    have hdc' : c.1 * ((G₁.eps i p.1).1 * (G₁.gamma i p.1).1) + (G₂.eps i p.2).1 ≠ 0 := by
      rwa [← mul_assoc]
    simp only [G₁.eps_e, G₂.eps_e, G₁.gamma_e, hdiag i, zpow_two, prodShiftLeft, prodShiftRight,
      phi_val]; field_simp [hg₁, hc, hd0, hdc, hdc']
/-- Multiplicative tensor rule for `ε` on a product of positive geometric crystals. -/
@[simp, grind =] theorem prod_eps_val (hdiag : ∀ i, cartan i i = 2) (i : I) (p : X₁ × X₂) :
    ((G₁.prod G₂ hdiag).eps i p).1 = (G₁.eps i p.1).1 + (G₂.eps i p.2).1 * (G₁.gamma i p.1).1⁻¹ :=
  rfl
/-- Multiplicative tensor rule for `φ` on a product of positive geometric crystals. -/
theorem prod_phi_val (hdiag : ∀ i, cartan i i = 2) (i : I) (p : X₁ × X₂) :
    ((G₁.prod G₂ hdiag).phi i p).1 =
      (G₂.phi i p.2).1 + (G₁.phi i p.1).1 * (G₂.gamma i p.2).1 := by
  have hg₁ := ne_of_gt (G₁.gamma i p.1).2; simp only [phi_val, prod]; field_simp [hg₁]; ring
end PositiveGeometricCrystal

/-- Type-$A_1$ positive geometric crystal on $\mathbb{R}_{>0}$ with $\gamma(x)=x^2$,
$\varepsilon(x)=x^{-1}$, $\varphi(x)=x$, and $e(c,x)=cx$. -/
noncomputable def posGeomCrystalA1 :
    PositiveGeometricCrystal (fun _ _ : Unit ↦ (2 : ℤ)) PosReal where
  gamma _ x := ⟨x.1 ^ (2 : ℤ), zpow_pos x.2 2⟩; eps _ x := ⟨x.1⁻¹, inv_pos.mpr x.2⟩
  e _ c x := ⟨c.1 * x.1, mul_pos c.2 x.2⟩
  e_one _ _ := by ext; simp
  e_mul _ _ _ _ := by ext; simp [mul_assoc]
  gamma_e _ _ c x := mul_zpow c.1 x.1 2; eps_e _ c x := by simp [mul_comm]
/-- On `posGeomCrystalA1`, $\varphi(x) = x$. -/
theorem posGeomCrystalA1_phi_val (x : PosReal) : (posGeomCrystalA1.phi () x).1 = x.1 := by
  have hx := ne_of_gt x.2; simp only [PositiveGeometricCrystal.phi_val, posGeomCrystalA1]
  field_simp [hx]
/-- Maslov tropicalization limit: $\lim_{t \to \infty} \log_t(t^a + t^b) = \max(a, b)$. -/
theorem tendsto_trop_add (a b : ℝ) : Filter.Tendsto
    (fun t : ℝ ↦ Real.log (t ^ a + t ^ b) / Real.log t) Filter.atTop (nhds (max a b)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop) :
      Filter.Tendsto (fun t : ℝ ↦ max a b + Real.log 2 / Real.log t)
        Filter.atTop (nhds (max a b))) ?_ ?_ <;>
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht <;>
    (have ht0 := lt_trans zero_lt_one ht; have hlog := Real.log_pos ht)
  · rw [le_div_iff₀ hlog, ← Real.log_rpow ht0]
    refine Real.log_le_log (Real.rpow_pos_of_pos ht0 _) ?_
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_pos_of_pos ht0 a]
    · rw [max_eq_left h]; linarith [Real.rpow_pos_of_pos ht0 b]
  · rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ (ne_of_gt hlog), ← Real.log_rpow ht0,
      add_comm (Real.log (t ^ max a b)),
      ← Real.log_mul two_ne_zero (ne_of_gt (Real.rpow_pos_of_pos ht0 _))]
    exact Real.log_le_log (add_pos (Real.rpow_pos_of_pos ht0 a) (Real.rpow_pos_of_pos ht0 b)) (by
      linarith [Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (le_max_left a b),
        Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (le_max_right a b)])
/-- Tropicalization of the geometric product formula for $\varepsilon_i$. -/
theorem tropicalize_posGeomCrystal_prod_eps (e₁ e₂ w₁ : ℤ) : Filter.Tendsto
    (fun t : ℝ ↦ Real.log (t ^ (e₁ : ℝ) + t ^ (e₂ : ℝ) * (t ^ (w₁ : ℝ))⁻¹) / Real.log t)
    Filter.atTop (nhds ((max e₁ (e₂ - w₁) : ℤ) : ℝ)) := by
  refine ((Int.cast_max (R := ℝ) (a := e₁) (b := e₂ - w₁)).symm ▸
    tendsto_trop_add (e₁ : ℝ) ((e₂ - w₁ : ℤ) : ℝ)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← Real.rpow_neg (le_of_lt ht), ← Real.rpow_add ht]; push_cast; rw [sub_eq_add_neg]
/-- Tropicalization of the left shift factor $c_1(t)$ recovering Kashiwara's raising rule. -/
theorem tropicalize_posGeomCrystal_prod_e_shift (p q : ℤ) : Filter.Tendsto
    (fun t : ℝ ↦ Real.log ((t ^ (1 : ℝ) * t ^ (p : ℝ) + t ^ (q : ℝ)) /
      (t ^ (p : ℝ) + t ^ (q : ℝ))) / Real.log t)
    Filter.atTop (nhds (if q ≤ p then (1 : ℝ) else 0)) := by
  have hlim := (tendsto_trop_add ((p + 1 : ℤ) : ℝ) (q : ℝ)).sub (tendsto_trop_add (p : ℝ) (q : ℝ))
  rw [show max ((p + 1 : ℤ) : ℝ) (q : ℝ) - max (p : ℝ) (q : ℝ) =
      if q ≤ p then (1 : ℝ) else 0 from by
    split_ifs with hqp
    · rw [max_eq_left (by exact_mod_cast (by omega : q ≤ p + 1)),
        max_eq_left (by exact_mod_cast hqp)]; push_cast; ring
    · rw [max_eq_right (by exact_mod_cast (by omega : p + 1 ≤ q)),
        max_eq_right (by exact_mod_cast (by omega : p ≤ q)), sub_self]] at hlim
  refine hlim.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.log_div (ne_of_gt (add_pos (mul_pos (Real.rpow_pos_of_pos ht 1)
        (Real.rpow_pos_of_pos ht p)) (Real.rpow_pos_of_pos ht q)))
      (ne_of_gt (add_pos (Real.rpow_pos_of_pos ht p) (Real.rpow_pos_of_pos ht q))),
    sub_div, ← Real.rpow_add ht, show (1 : ℝ) + (p : ℝ) = ((p + 1 : ℤ) : ℝ) by push_cast; ring]
/-- Tropicalization of `posGeomCrystalA1` recovers Kashiwara's elementary crystal $B_i$. -/
theorem tropicalize_posGeomCrystalA1 (k : ℤ) :
    (Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then Real.log (posGeomCrystalA1.gamma ()
        ⟨t ^ (k : ℝ), Real.rpow_pos_of_pos ht k⟩).1 / Real.log t else 0)
      Filter.atTop (nhds ((2 * k : ℤ) : ℝ))) ∧
    (Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then Real.log (posGeomCrystalA1.eps ()
        ⟨t ^ (k : ℝ), Real.rpow_pos_of_pos ht k⟩).1 / Real.log t else 0)
      Filter.atTop (nhds ((-k : ℤ) : ℝ))) ∧
    (Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then Real.log (posGeomCrystalA1.phi ()
        ⟨t ^ (k : ℝ), Real.rpow_pos_of_pos ht k⟩).1 / Real.log t else 0)
      Filter.atTop (nhds ((k : ℤ) : ℝ))) ∧
    (Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then Real.log (posGeomCrystalA1.e () ⟨t, ht⟩
        ⟨t ^ (k : ℝ), Real.rpow_pos_of_pos ht k⟩).1 / Real.log t else 0)
      Filter.atTop (nhds ((k + 1 : ℤ) : ℝ))) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_,
    tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩ <;>
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht <;>
    (have ht0 := lt_trans zero_lt_one ht; have hl := ne_of_gt (Real.log_pos ht)) <;>
    simp only [ht0, ↓reduceDIte]
  · simp only [posGeomCrystalA1, Real.log_zpow, Real.log_rpow ht0]; push_cast; field_simp [hl]
  · simp only [posGeomCrystalA1, Real.log_inv, Real.log_rpow ht0]; push_cast; field_simp [hl]
  · rw [posGeomCrystalA1_phi_val, Real.log_rpow ht0]; field_simp [hl]
  · simp only [posGeomCrystalA1,
      Real.log_mul (ne_of_gt ht0) (ne_of_gt (Real.rpow_pos_of_pos ht0 k)), Real.log_rpow ht0]
    push_cast; field_simp [hl]; ring
end PositiveGeometricCrystal

/-! ### Section 7: Non-Degenerate Intended-Domain Witnesses -/
section Witnesses
/-- Simple roots for type $A_2$ encoded via `CartanMatrix.A 2`. -/
def typeA2Alpha (i : Fin 2) : Fin 2 → ℤ := fun j ↦ CartanMatrix.A 2 j i
/-- Simple coroot pairings for type $A_2$. -/
def typeA2Coroot (i : Fin 2) : (Fin 2 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ℤ) i
/-- Diagonal pairing identity for type $A_2$. -/
theorem typeA2Coroot_alpha_self (i : Fin 2) : typeA2Coroot i (typeA2Alpha i) = 2 :=
  congrFun (CartanMatrix.A_diag (n := 2)) i
/-- Non-degenerate 3-dimensional type-$A_2$ polyhedral crystal witness on `[0, 1, 0]`:
$\tilde{e}_1(\tilde{e}_0(0)) \neq \tilde{e}_0(\tilde{e}_1(0))$. -/
theorem typeA2_polyhedralCrystal_noncommute :
    let B := polyhedralCrystal typeA2Coroot_alpha_self [(0 : Fin 2), 1, 0]
    (B.e 0 0).bind (B.e 1) ≠ (B.e 1 0).bind (B.e 0) := by decide
/-- Rank-one truncation witness: $B(\infty)$ is infinite while the `(0, ())` component of
$B(\infty) \otimes R_{2\omega}$ has exact cardinality $3$. -/
theorem bInfinityRankOne_infinite_and_truncation_card : Infinite ℕ ∧
    Nat.card (((bInfinityTruncCrystal 2).graph.connectedComponentMk (0, ())).supp) = 3 :=
  ⟨inferInstance, by
    rw [Nat.card_congr (bInfinityTruncationIso 2).toEquiv.symm, Nat.card_eq_fintype_card,
      Fintype.card_fin]⟩
/-- Concrete positive geometric crystal witness: $e(3, (1, 2)) = (7/3, 18/7)$. -/
theorem posGeomCrystalA1_prod_witness :
    let G := posGeomCrystalA1.prod posGeomCrystalA1 (fun _ ↦ rfl)
    let p := G.e () ⟨3, by norm_num⟩ (⟨1, zero_lt_one⟩, ⟨2, by norm_num⟩)
    p.1.1 = 7 / 3 ∧ p.2.1 = 18 / 7 := by
  dsimp only [PositiveGeometricCrystal.prod, PositiveGeometricCrystal.prodShiftLeft,
    PositiveGeometricCrystal.prodShiftRight, posGeomCrystalA1, PositiveGeometricCrystal.phi_val]
  constructor <;> norm_num
end Witnesses

end KashiwaraCrystal
