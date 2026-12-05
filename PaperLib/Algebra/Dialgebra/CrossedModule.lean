module

public import PaperLib.Algebra.Dialgebra.Extension
public import PaperLib.Algebra.Dialgebra.LeftSymmetric

/-!
# Dialgebra Actions, Semidirect Products, and Crossed Modules

Reusable theory of dialgebra actions, semidirect products, crossed modules, and crossed module
morphisms and equivalences over commutative rings `R`, under standard Lean axioms.

## Main declarations
- `DialgebraAction`, `DialgebraAction.{ext,trivial,self,comap}`
- `Submodule.{instDiassociativeRing,IsDialgebraIdeal.dialgebraAction}`
- `DialgebraSemidirectProduct`, `DialgebraSemidirectProduct.{of,toProd,ext,inl,inr,snd,
  snd_comp_inl,snd_comp_inr}`
- `DialgebraCrossedModule`, `DialgebraCrossedModule.{ext,ker_le_annihilator,
  range_isDialgebraIdeal,id}`, `Submodule.IsDialgebraIdeal.crossedModule`,
  `NullDialgebra.crossedModule`
- `DialgebraCrossedModuleHom`, `DialgebraCrossedModuleHom.{ext,id,comp}`
- `DialgebraCrossedModuleEquiv`, `DialgebraCrossedModuleEquiv.{toDialgebraCrossedModuleHom,ext,
  refl,symm,trans}`
-/

public section

universe u v w u' v' w' u'' v''

/-! ### 1. Dialgebra actions -/

open DialgebraRing in
/-- A *dialgebra action* of a dialgebra `D` on a dialgebra `L` over a commutative ring `R`
consists of four `R`-bilinear maps `dashvLeft`, `dashvRight`, `vdashLeft`, `vdashRight` satisfying
the thirty diassociative action identities obtained by placing one variable in `D` and two in `L`
(15 identities) or one variable in `L` and two in `D` (15 identities) in Loday's five axioms. -/
structure DialgebraAction (R : Type u) (D : Type v) (L : Type w) [CommRing R]
    [DialgebraRing D] [DialgebraModule R D] [DialgebraRing L] [DialgebraModule R L] where
  /-- Left action for `dashv`: `(x, a) ↦ x ⊣ a`. -/
  dashvLeft : D →ₗ[R] L →ₗ[R] L
  /-- Right action for `dashv`: `(a, x) ↦ a ⊣ x`. -/
  dashvRight : L →ₗ[R] D →ₗ[R] L
  /-- Left action for `vdash`: `(x, a) ↦ x ⊢ a`. -/
  vdashLeft : D →ₗ[R] L →ₗ[R] L
  /-- Right action for `vdash`: `(a, x) ↦ a ⊢ x`. -/
  vdashRight : L →ₗ[R] D →ₗ[R] L
  /-- `(x ⊣ a) ⊣ b = x ⊣ (a ⊣ b)` for `x ∈ D`, `a, b ∈ L`. -/
  dashv_left_dashv : ∀ (x : D) (a b : L), dashv (dashvLeft x a) b = dashvLeft x (dashv a b)
  /-- `(a ⊣ x) ⊣ b = a ⊣ (x ⊣ b)` for `x ∈ D`, `a, b ∈ L`. -/
  dashv_right_dashv : ∀ (a : L) (x : D) (b : L), dashv (dashvRight a x) b = dashv a (dashvLeft x b)
  /-- `(a ⊣ b) ⊣ x = a ⊣ (b ⊣ x)` for `x ∈ D`, `a, b ∈ L`. -/
  dashv_dashv_right : ∀ (a b : L) (x : D), dashvRight (dashv a b) x = dashv a (dashvRight b x)
  /-- `x ⊣ (a ⊣ b) = x ⊣ (a ⊢ b)` for `x ∈ D`, `a, b ∈ L`. -/
  dashv_left_dashv_eq_vdash : ∀ (x : D) (a b : L), dashvLeft x (dashv a b) = dashvLeft x (vdash a b)
  /-- `a ⊣ (x ⊣ b) = a ⊣ (x ⊢ b)` for `x ∈ D`, `a, b ∈ L`. -/
  dashv_dashv_left_eq_vdash_left : ∀ (a : L) (x : D) (b : L),
    dashv a (dashvLeft x b) = dashv a (vdashLeft x b)
  /-- `a ⊣ (b ⊣ x) = a ⊣ (b ⊢ x)` for `x ∈ D`, `a, b ∈ L`. -/
  dashv_dashv_right_eq_vdash_right : ∀ (a b : L) (x : D),
    dashv a (dashvRight b x) = dashv a (vdashRight b x)
  /-- `(x ⊢ a) ⊣ b = x ⊢ (a ⊣ b)` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_left_dashv : ∀ (x : D) (a b : L), dashv (vdashLeft x a) b = vdashLeft x (dashv a b)
  /-- `(a ⊢ x) ⊣ b = a ⊢ (x ⊣ b)` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_right_dashv : ∀ (a : L) (x : D) (b : L), dashv (vdashRight a x) b = vdash a (dashvLeft x b)
  /-- `(a ⊢ b) ⊣ x = a ⊢ (b ⊣ x)` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_dashv_right : ∀ (a b : L) (x : D), dashvRight (vdash a b) x = vdash a (dashvRight b x)
  /-- `(x ⊢ a) ⊢ b = (x ⊣ a) ⊢ b` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_left_vdash_eq_dashv_left : ∀ (x : D) (a b : L),
    vdash (vdashLeft x a) b = vdash (dashvLeft x a) b
  /-- `(a ⊢ x) ⊢ b = (a ⊣ x) ⊢ b` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_right_vdash_eq_dashv_right : ∀ (a : L) (x : D) (b : L),
    vdash (vdashRight a x) b = vdash (dashvRight a x) b
  /-- `(a ⊢ b) ⊢ x = (a ⊣ b) ⊢ x` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_vdash_right_eq_dashv : ∀ (a b : L) (x : D),
    vdashRight (vdash a b) x = vdashRight (dashv a b) x
  /-- `(x ⊢ a) ⊢ b = x ⊢ (a ⊢ b)` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_left_vdash : ∀ (x : D) (a b : L), vdash (vdashLeft x a) b = vdashLeft x (vdash a b)
  /-- `(a ⊢ x) ⊢ b = a ⊢ (x ⊢ b)` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_right_vdash : ∀ (a : L) (x : D) (b : L), vdash (vdashRight a x) b = vdash a (vdashLeft x b)
  /-- `(a ⊢ b) ⊢ x = a ⊢ (b ⊢ x)` for `x ∈ D`, `a, b ∈ L`. -/
  vdash_vdash_right : ∀ (a b : L) (x : D), vdashRight (vdash a b) x = vdash a (vdashRight b x)
  /-- `(a ⊣ x) ⊣ y = a ⊣ (x ⊣ y)` for `a ∈ L`, `x, y ∈ D`. -/
  dashv_right_dashv_right : ∀ (a : L) (x y : D),
    dashvRight (dashvRight a x) y = dashvRight a (dashv x y)
  /-- `(x ⊣ a) ⊣ y = x ⊣ (a ⊣ y)` for `a ∈ L`, `x, y ∈ D`. -/
  dashv_left_dashv_right : ∀ (x : D) (a : L) (y : D),
    dashvRight (dashvLeft x a) y = dashvLeft x (dashvRight a y)
  /-- `(x ⊣ y) ⊣ a = x ⊣ (y ⊣ a)` for `a ∈ L`, `x, y ∈ D`. -/
  dashv_dashv_left : ∀ (x y : D) (a : L), dashvLeft (dashv x y) a = dashvLeft x (dashvLeft y a)
  /-- `a ⊣ (x ⊣ y) = a ⊣ (x ⊢ y)` for `a ∈ L`, `x, y ∈ D`. -/
  dashv_right_dashv_eq_vdash : ∀ (a : L) (x y : D),
    dashvRight a (dashv x y) = dashvRight a (vdash x y)
  /-- `x ⊣ (a ⊣ y) = x ⊣ (a ⊢ y)` for `a ∈ L`, `x, y ∈ D`. -/
  dashv_left_dashv_right_eq_vdash_right : ∀ (x : D) (a : L) (y : D),
    dashvLeft x (dashvRight a y) = dashvLeft x (vdashRight a y)
  /-- `x ⊣ (y ⊣ a) = x ⊣ (y ⊢ a)` for `a ∈ L`, `x, y ∈ D`. -/
  dashv_left_dashv_left_eq_vdash_left : ∀ (x y : D) (a : L),
    dashvLeft x (dashvLeft y a) = dashvLeft x (vdashLeft y a)
  /-- `(a ⊢ x) ⊣ y = a ⊢ (x ⊣ y)` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_right_dashv_right : ∀ (a : L) (x y : D),
    dashvRight (vdashRight a x) y = vdashRight a (dashv x y)
  /-- `(x ⊢ a) ⊣ y = x ⊢ (a ⊣ y)` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_left_dashv_right : ∀ (x : D) (a : L) (y : D),
    dashvRight (vdashLeft x a) y = vdashLeft x (dashvRight a y)
  /-- `(x ⊢ y) ⊣ a = x ⊢ (y ⊣ a)` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_dashv_left : ∀ (x y : D) (a : L), dashvLeft (vdash x y) a = vdashLeft x (dashvLeft y a)
  /-- `(a ⊢ x) ⊢ y = (a ⊣ x) ⊢ y` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_right_vdash_right_eq_dashv_right : ∀ (a : L) (x y : D),
    vdashRight (vdashRight a x) y = vdashRight (dashvRight a x) y
  /-- `(x ⊢ a) ⊢ y = (x ⊣ a) ⊢ y` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_left_vdash_right_eq_dashv_left : ∀ (x : D) (a : L) (y : D),
    vdashRight (vdashLeft x a) y = vdashRight (dashvLeft x a) y
  /-- `(x ⊢ y) ⊢ a = (x ⊣ y) ⊢ a` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_vdash_left_eq_dashv : ∀ (x y : D) (a : L),
    vdashLeft (vdash x y) a = vdashLeft (dashv x y) a
  /-- `(a ⊢ x) ⊢ y = a ⊢ (x ⊢ y)` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_right_vdash_right : ∀ (a : L) (x y : D),
    vdashRight (vdashRight a x) y = vdashRight a (vdash x y)
  /-- `(x ⊢ a) ⊢ y = x ⊢ (a ⊢ y)` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_left_vdash_right : ∀ (x : D) (a : L) (y : D),
    vdashRight (vdashLeft x a) y = vdashLeft x (vdashRight a y)
  /-- `(x ⊢ y) ⊢ a = x ⊢ (y ⊢ a)` for `a ∈ L`, `x, y ∈ D`. -/
  vdash_vdash_left : ∀ (x y : D) (a : L), vdashLeft (vdash x y) a = vdashLeft x (vdashLeft y a)

namespace DialgebraAction

section Basic
variable {R : Type u} {D : Type v} {L : Type w} [CommRing R]
variable [DialgebraRing D] [DialgebraModule R D] [DialgebraRing L] [DialgebraModule R L]

/-- Two dialgebra actions are equal when all four bilinear action maps agree pointwise. -/
@[ext] theorem ext {act₁ act₂ : DialgebraAction R D L}
    (h1 : ∀ x a, act₁.dashvLeft x a = act₂.dashvLeft x a)
    (h2 : ∀ a x, act₁.dashvRight a x = act₂.dashvRight a x)
    (h3 : ∀ x a, act₁.vdashLeft x a = act₂.vdashLeft x a)
    (h4 : ∀ a x, act₁.vdashRight a x = act₂.vdashRight a x) :
    act₁ = act₂ := by
  have hdL : act₁.dashvLeft = act₂.dashvLeft := LinearMap.ext fun x ↦ LinearMap.ext (h1 x)
  have hdR : act₁.dashvRight = act₂.dashvRight := LinearMap.ext fun a ↦ LinearMap.ext (h2 a)
  have hvL : act₁.vdashLeft = act₂.vdashLeft := LinearMap.ext fun x ↦ LinearMap.ext (h3 x)
  have hvR : act₁.vdashRight = act₂.vdashRight := LinearMap.ext fun a ↦ LinearMap.ext (h4 a)
  cases act₁; cases act₂; cases hdL; cases hdR; cases hvL; cases hvR; rfl

end Basic

section Trivial
variable (R : Type u) (D : Type v) (L : Type w) [CommRing R]
variable [DialgebraRing D] [DialgebraModule R D] [DialgebraRing L] [DialgebraModule R L]

/-- The trivial dialgebra action of `D` on `L`, where all four action maps are zero. -/
def trivial : DialgebraAction R D L where
  dashvLeft := 0; dashvRight := 0; vdashLeft := 0; vdashRight := 0
  dashv_left_dashv _ _ _ := (by simp); dashv_right_dashv _ _ _ := (by simp)
  dashv_dashv_right _ _ _ := (by simp); dashv_left_dashv_eq_vdash _ _ _ := (by simp)
  dashv_dashv_left_eq_vdash_left _ _ _ := (by simp)
  dashv_dashv_right_eq_vdash_right _ _ _ := (by simp)
  vdash_left_dashv _ _ _ := (by simp); vdash_right_dashv _ _ _ := (by simp)
  vdash_dashv_right _ _ _ := (by simp); vdash_left_vdash_eq_dashv_left _ _ _ := (by simp)
  vdash_right_vdash_eq_dashv_right _ _ _ := (by simp); vdash_vdash_right_eq_dashv _ _ _ := (by simp)
  vdash_left_vdash _ _ _ := (by simp); vdash_right_vdash _ _ _ := (by simp)
  vdash_vdash_right _ _ _ := (by simp); dashv_right_dashv_right _ _ _ := (by simp)
  dashv_left_dashv_right _ _ _ := (by simp); dashv_dashv_left _ _ _ := (by simp)
  dashv_right_dashv_eq_vdash _ _ _ := (by simp)
  dashv_left_dashv_right_eq_vdash_right _ _ _ := (by simp)
  dashv_left_dashv_left_eq_vdash_left _ _ _ := (by simp)
  vdash_right_dashv_right _ _ _ := (by simp); vdash_left_dashv_right _ _ _ := (by simp)
  vdash_dashv_left _ _ _ := (by simp); vdash_right_vdash_right_eq_dashv_right _ _ _ := (by simp)
  vdash_left_vdash_right_eq_dashv_left _ _ _ := (by simp)
  vdash_vdash_left_eq_dashv _ _ _ := (by simp)
  vdash_right_vdash_right _ _ _ := (by simp); vdash_left_vdash_right _ _ _ := (by simp)
  vdash_vdash_left _ _ _ := (by simp)

@[simp] theorem trivial_dashvLeft (x : D) (a : L) :
    (trivial R D L).dashvLeft x a = 0 := by unfold trivial; rfl

@[simp] theorem trivial_dashvRight (a : L) (x : D) :
    (trivial R D L).dashvRight a x = 0 := by unfold trivial; rfl

@[simp] theorem trivial_vdashLeft (x : D) (a : L) :
    (trivial R D L).vdashLeft x a = 0 := by unfold trivial; rfl

@[simp] theorem trivial_vdashRight (a : L) (x : D) :
    (trivial R D L).vdashRight a x = 0 := by unfold trivial; rfl

end Trivial

section Self
variable (R : Type u) (D : Type v) [CommRing R] [DiassociativeRing D] [DialgebraModule R D]

open DiassociativeRing in
/-- The regular (adjoint) dialgebra action of a diassociative algebra `D` on itself. -/
def self : DialgebraAction R D D where
  dashvLeft := DialgebraModule.dashvMap R D; dashvRight := DialgebraModule.dashvMap R D
  vdashLeft := DialgebraModule.vdashMap R D; vdashRight := DialgebraModule.vdashMap R D
  dashv_left_dashv := dashv_assoc; dashv_right_dashv := dashv_assoc
  dashv_dashv_right := dashv_assoc
  dashv_left_dashv_eq_vdash := dashv_dashv_eq_dashv_vdash'
  dashv_dashv_left_eq_vdash_left := dashv_dashv_eq_dashv_vdash'
  dashv_dashv_right_eq_vdash_right := dashv_dashv_eq_dashv_vdash'
  vdash_left_dashv := vdash_dashv; vdash_right_dashv := vdash_dashv
  vdash_dashv_right := vdash_dashv
  vdash_left_vdash_eq_dashv_left := vdash_vdash_eq_dashv_vdash'
  vdash_right_vdash_eq_dashv_right := vdash_vdash_eq_dashv_vdash'
  vdash_vdash_right_eq_dashv := vdash_vdash_eq_dashv_vdash'
  vdash_left_vdash := vdash_assoc; vdash_right_vdash := vdash_assoc
  vdash_vdash_right := vdash_assoc; dashv_right_dashv_right := dashv_assoc
  dashv_left_dashv_right := dashv_assoc; dashv_dashv_left := dashv_assoc
  dashv_right_dashv_eq_vdash := dashv_dashv_eq_dashv_vdash'
  dashv_left_dashv_right_eq_vdash_right := dashv_dashv_eq_dashv_vdash'
  dashv_left_dashv_left_eq_vdash_left := dashv_dashv_eq_dashv_vdash'
  vdash_right_dashv_right := vdash_dashv; vdash_left_dashv_right := vdash_dashv
  vdash_dashv_left := vdash_dashv
  vdash_right_vdash_right_eq_dashv_right := vdash_vdash_eq_dashv_vdash'
  vdash_left_vdash_right_eq_dashv_left := vdash_vdash_eq_dashv_vdash'
  vdash_vdash_left_eq_dashv := vdash_vdash_eq_dashv_vdash'
  vdash_right_vdash_right := vdash_assoc; vdash_left_vdash_right := vdash_assoc
  vdash_vdash_left := vdash_assoc

@[simp] theorem self_dashvLeft (x a : D) :
    (self R D).dashvLeft x a = DialgebraRing.dashv x a := by unfold self; rfl

@[simp] theorem self_dashvRight (a x : D) :
    (self R D).dashvRight a x = DialgebraRing.dashv a x := by unfold self; rfl

@[simp] theorem self_vdashLeft (x a : D) :
    (self R D).vdashLeft x a = DialgebraRing.vdash x a := by unfold self; rfl

@[simp] theorem self_vdashRight (a x : D) :
    (self R D).vdashRight a x = DialgebraRing.vdash a x := by unfold self; rfl

end Self

section Comap
variable {R : Type u} {D : Type v} {D' : Type v'} {L : Type w} [CommRing R]
variable [DialgebraRing D] [DialgebraModule R D] [DialgebraRing D'] [DialgebraModule R D']
variable [DialgebraRing L] [DialgebraModule R L]

/-- Pullback of a dialgebra action along a dialgebra homomorphism `f : DialgebraHom R D' D`. -/
def comap (act : DialgebraAction R D L) (f : DialgebraHom R D' D) : DialgebraAction R D' L where
  dashvLeft := act.dashvLeft.comp (f : D' →ₗ[R] D)
  dashvRight := LinearMap.compl₂ act.dashvRight (f : D' →ₗ[R] D)
  vdashLeft := act.vdashLeft.comp (f : D' →ₗ[R] D)
  vdashRight := LinearMap.compl₂ act.vdashRight (f : D' →ₗ[R] D)
  dashv_left_dashv x := act.dashv_left_dashv (f x)
  dashv_right_dashv a x := act.dashv_right_dashv a (f x)
  dashv_dashv_right a b x := act.dashv_dashv_right a b (f x)
  dashv_left_dashv_eq_vdash x := act.dashv_left_dashv_eq_vdash (f x)
  dashv_dashv_left_eq_vdash_left a x := act.dashv_dashv_left_eq_vdash_left a (f x)
  dashv_dashv_right_eq_vdash_right a b x := act.dashv_dashv_right_eq_vdash_right a b (f x)
  vdash_left_dashv x := act.vdash_left_dashv (f x)
  vdash_right_dashv a x := act.vdash_right_dashv a (f x)
  vdash_dashv_right a b x := act.vdash_dashv_right a b (f x)
  vdash_left_vdash_eq_dashv_left x := act.vdash_left_vdash_eq_dashv_left (f x)
  vdash_right_vdash_eq_dashv_right a x := act.vdash_right_vdash_eq_dashv_right a (f x)
  vdash_vdash_right_eq_dashv a b x := act.vdash_vdash_right_eq_dashv a b (f x)
  vdash_left_vdash x := act.vdash_left_vdash (f x)
  vdash_right_vdash a x := act.vdash_right_vdash a (f x)
  vdash_vdash_right a b x := act.vdash_vdash_right a b (f x)
  dashv_right_dashv_right a x y := by
    simpa [f.map_dashv] using act.dashv_right_dashv_right a (f x) (f y)
  dashv_left_dashv_right x a y := act.dashv_left_dashv_right (f x) a (f y)
  dashv_dashv_left x y a := by
    simpa [f.map_dashv] using act.dashv_dashv_left (f x) (f y) a
  dashv_right_dashv_eq_vdash a x y := by
    simpa [f.map_dashv, f.map_vdash] using act.dashv_right_dashv_eq_vdash a (f x) (f y)
  dashv_left_dashv_right_eq_vdash_right x a y :=
    act.dashv_left_dashv_right_eq_vdash_right (f x) a (f y)
  dashv_left_dashv_left_eq_vdash_left x y := act.dashv_left_dashv_left_eq_vdash_left (f x) (f y)
  vdash_right_dashv_right a x y := by
    simpa [f.map_dashv] using act.vdash_right_dashv_right a (f x) (f y)
  vdash_left_dashv_right x a y := act.vdash_left_dashv_right (f x) a (f y)
  vdash_dashv_left x y a := by
    simpa [f.map_vdash] using act.vdash_dashv_left (f x) (f y) a
  vdash_right_vdash_right_eq_dashv_right a x y :=
    act.vdash_right_vdash_right_eq_dashv_right a (f x) (f y)
  vdash_left_vdash_right_eq_dashv_left x a y :=
    act.vdash_left_vdash_right_eq_dashv_left (f x) a (f y)
  vdash_vdash_left_eq_dashv x y a := by
    simpa [f.map_dashv, f.map_vdash] using act.vdash_vdash_left_eq_dashv (f x) (f y) a
  vdash_right_vdash_right a x y := by
    simpa [f.map_vdash] using act.vdash_right_vdash_right a (f x) (f y)
  vdash_left_vdash_right x a y := act.vdash_left_vdash_right (f x) a (f y)
  vdash_vdash_left x y a := by
    simpa [f.map_vdash] using act.vdash_vdash_left (f x) (f y) a

@[simp] theorem comap_dashvLeft (act : DialgebraAction R D L) (f : DialgebraHom R D' D)
    (x : D') (a : L) : (act.comap f).dashvLeft x a = act.dashvLeft (f x) a := by unfold comap; rfl

@[simp] theorem comap_dashvRight (act : DialgebraAction R D L) (f : DialgebraHom R D' D)
    (a : L) (x : D') : (act.comap f).dashvRight a x = act.dashvRight a (f x) := by unfold comap; rfl

@[simp] theorem comap_vdashLeft (act : DialgebraAction R D L) (f : DialgebraHom R D' D)
    (x : D') (a : L) : (act.comap f).vdashLeft x a = act.vdashLeft (f x) a := by unfold comap; rfl

@[simp] theorem comap_vdashRight (act : DialgebraAction R D L) (f : DialgebraHom R D' D)
    (a : L) (x : D') : (act.comap f).vdashRight a x = act.vdashRight a (f x) := by unfold comap; rfl

end Comap

end DialgebraAction

namespace Submodule

section DiassocSubalgebra
variable {R : Type u} {D : Type v} [CommRing R] [DiassociativeRing D] [DialgebraModule R D]
variable (B : Submodule R D) [B.IsDialgebraSubalgebra]

/-- Diassociative ring structure inherited by a dialgebra subalgebra `B ≤ D`. -/
instance instDiassociativeRing : DiassociativeRing B where
  dashv_assoc x y z := Subtype.ext (DiassociativeRing.dashv_assoc x.1 y.1 z.1)
  dashv_dashv_eq_dashv_vdash' x y z :=
    Subtype.ext (DiassociativeRing.dashv_dashv_eq_dashv_vdash' x.1 y.1 z.1)
  vdash_dashv x y z := Subtype.ext (DiassociativeRing.vdash_dashv x.1 y.1 z.1)
  vdash_vdash_eq_dashv_vdash' x y z :=
    Subtype.ext (DiassociativeRing.vdash_vdash_eq_dashv_vdash' x.1 y.1 z.1)
  vdash_assoc x y z := Subtype.ext (DiassociativeRing.vdash_assoc x.1 y.1 z.1)

end DiassocSubalgebra

section IdealAction
variable {R : Type u} {D : Type v} [CommRing R] [DiassociativeRing D] [DialgebraModule R D]
variable (I : Submodule R D) [I.IsDialgebraIdeal]

open DiassociativeRing in
/-- The canonical dialgebra action of a diassociative algebra `D` on a two-sided dialgebra
ideal `I ≤ D` by left and right multiplication. -/
def IsDialgebraIdeal.dialgebraAction : DialgebraAction R D I where
  dashvLeft := LinearMap.mk₂ R
    (fun x a ↦ ⟨DialgebraRing.dashv x a.1, IsDialgebraIdeal.dashv_mem_right x a.2⟩)
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.add_dashv _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.smul_dashv _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.dashv_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.dashv_smul _ _ _))
  dashvRight := LinearMap.mk₂ R
    (fun a x ↦ ⟨DialgebraRing.dashv a.1 x, IsDialgebraIdeal.dashv_mem_left x a.2⟩)
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.add_dashv _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.smul_dashv _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.dashv_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.dashv_smul _ _ _))
  vdashLeft := LinearMap.mk₂ R
    (fun x a ↦ ⟨DialgebraRing.vdash x a.1, IsDialgebraIdeal.vdash_mem_right x a.2⟩)
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.add_vdash _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.smul_vdash _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.vdash_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.vdash_smul _ _ _))
  vdashRight := LinearMap.mk₂ R
    (fun a x ↦ ⟨DialgebraRing.vdash a.1 x, IsDialgebraIdeal.vdash_mem_left x a.2⟩)
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.add_vdash _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.smul_vdash _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraRing.vdash_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (DialgebraModule.vdash_smul _ _ _))
  dashv_left_dashv x a b := Subtype.ext (dashv_assoc x a.1 b.1)
  dashv_right_dashv a x b := Subtype.ext (dashv_assoc a.1 x b.1)
  dashv_dashv_right a b x := Subtype.ext (dashv_assoc a.1 b.1 x)
  dashv_left_dashv_eq_vdash x a b := Subtype.ext (dashv_dashv_eq_dashv_vdash' x a.1 b.1)
  dashv_dashv_left_eq_vdash_left a x b := Subtype.ext (dashv_dashv_eq_dashv_vdash' a.1 x b.1)
  dashv_dashv_right_eq_vdash_right a b x := Subtype.ext (dashv_dashv_eq_dashv_vdash' a.1 b.1 x)
  vdash_left_dashv x a b := Subtype.ext (vdash_dashv x a.1 b.1)
  vdash_right_dashv a x b := Subtype.ext (vdash_dashv a.1 x b.1)
  vdash_dashv_right a b x := Subtype.ext (vdash_dashv a.1 b.1 x)
  vdash_left_vdash_eq_dashv_left x a b := Subtype.ext (vdash_vdash_eq_dashv_vdash' x a.1 b.1)
  vdash_right_vdash_eq_dashv_right a x b := Subtype.ext (vdash_vdash_eq_dashv_vdash' a.1 x b.1)
  vdash_vdash_right_eq_dashv a b x := Subtype.ext (vdash_vdash_eq_dashv_vdash' a.1 b.1 x)
  vdash_left_vdash x a b := Subtype.ext (vdash_assoc x a.1 b.1)
  vdash_right_vdash a x b := Subtype.ext (vdash_assoc a.1 x b.1)
  vdash_vdash_right a b x := Subtype.ext (vdash_assoc a.1 b.1 x)
  dashv_right_dashv_right a x y := Subtype.ext (dashv_assoc a.1 x y)
  dashv_left_dashv_right x a y := Subtype.ext (dashv_assoc x a.1 y)
  dashv_dashv_left x y a := Subtype.ext (dashv_assoc x y a.1)
  dashv_right_dashv_eq_vdash a x y := Subtype.ext (dashv_dashv_eq_dashv_vdash' a.1 x y)
  dashv_left_dashv_right_eq_vdash_right x a y := Subtype.ext (dashv_dashv_eq_dashv_vdash' x a.1 y)
  dashv_left_dashv_left_eq_vdash_left x y a := Subtype.ext (dashv_dashv_eq_dashv_vdash' x y a.1)
  vdash_right_dashv_right a x y := Subtype.ext (vdash_dashv a.1 x y)
  vdash_left_dashv_right x a y := Subtype.ext (vdash_dashv x a.1 y)
  vdash_dashv_left x y a := Subtype.ext (vdash_dashv x y a.1)
  vdash_right_vdash_right_eq_dashv_right a x y := Subtype.ext (vdash_vdash_eq_dashv_vdash' a.1 x y)
  vdash_left_vdash_right_eq_dashv_left x a y := Subtype.ext (vdash_vdash_eq_dashv_vdash' x a.1 y)
  vdash_vdash_left_eq_dashv x y a := Subtype.ext (vdash_vdash_eq_dashv_vdash' x y a.1)
  vdash_right_vdash_right a x y := Subtype.ext (vdash_assoc a.1 x y)
  vdash_left_vdash_right x a y := Subtype.ext (vdash_assoc x a.1 y)
  vdash_vdash_left x y a := Subtype.ext (vdash_assoc x y a.1)

@[simp] theorem IsDialgebraIdeal.dialgebraAction_dashvLeft_coe (x : D) (a : I) :
    ((IsDialgebraIdeal.dialgebraAction I).dashvLeft x a : D) = DialgebraRing.dashv x a.1 := by
  unfold IsDialgebraIdeal.dialgebraAction; rfl

@[simp] theorem IsDialgebraIdeal.dialgebraAction_dashvRight_coe (a : I) (x : D) :
    ((IsDialgebraIdeal.dialgebraAction I).dashvRight a x : D) = DialgebraRing.dashv a.1 x := by
  unfold IsDialgebraIdeal.dialgebraAction; rfl

@[simp] theorem IsDialgebraIdeal.dialgebraAction_vdashLeft_coe (x : D) (a : I) :
    ((IsDialgebraIdeal.dialgebraAction I).vdashLeft x a : D) = DialgebraRing.vdash x a.1 := by
  unfold IsDialgebraIdeal.dialgebraAction; rfl

@[simp] theorem IsDialgebraIdeal.dialgebraAction_vdashRight_coe (a : I) (x : D) :
    ((IsDialgebraIdeal.dialgebraAction I).vdashRight a x : D) = DialgebraRing.vdash a.1 x := by
  unfold IsDialgebraIdeal.dialgebraAction; rfl

end IdealAction

end Submodule

/-! ### 2. Semidirect product of dialgebras -/

/-- The semidirect product `L ⋊ D` of two dialgebras `L` and `D` along a dialgebra action
`act : DialgebraAction R D L`, carried by `L × D` with products
`(a₁, x₁) ⊣ (a₂, x₂) = (a₁ ⊣ a₂ + x₁ ⊣ a₂ + a₁ ⊣ x₂, x₁ ⊣ x₂)` and
`(a₁, x₁) ⊢ (a₂, x₂) = (a₁ ⊢ a₂ + x₁ ⊢ a₂ + a₁ ⊢ x₂, x₁ ⊢ x₂)`. -/
structure DialgebraSemidirectProduct (R : Type u) (L : Type v) (D : Type w) [CommRing R]
    [DialgebraRing L] [DialgebraModule R L] [DialgebraRing D] [DialgebraModule R D]
    (_act : DialgebraAction R D L) where
  /-- Wraps a pair `(a, x) : L × D` into `DialgebraSemidirectProduct R L D act`. -/
  of ::
  /-- Extracts the underlying pair `(a, x) : L × D`. -/
  toProd : L × D

namespace DialgebraSemidirectProduct

section Basic
variable {R : Type u} {L : Type v} {D : Type w} [CommRing R]
variable [DialgebraRing L] [DialgebraModule R L] [DialgebraRing D] [DialgebraModule R D]
variable {act : DialgebraAction R D L}

@[simp] theorem toProd_of (p : L × D) :
    (of p : DialgebraSemidirectProduct R L D act).toProd = p := rfl

@[simp] theorem of_toProd (x : DialgebraSemidirectProduct R L D act) : of x.toProd = x := rfl

/-- Extensionality for elements of `DialgebraSemidirectProduct R L D act`. -/
@[ext] theorem ext {x y : DialgebraSemidirectProduct R L D act}
    (h1 : x.toProd.1 = y.toProd.1) (h2 : x.toProd.2 = y.toProd.2) : x = y := by
  cases x; cases y; congr 1; exact Prod.ext h1 h2

/-- Componentwise additive commutative group structure on `DialgebraSemidirectProduct R L D act`. -/
instance instAddCommGroup : AddCommGroup (DialgebraSemidirectProduct R L D act) where
  add x y := of (x.toProd + y.toProd); zero := of 0; neg x := of (-x.toProd)
  sub x y := of (x.toProd - y.toProd); nsmul n x := of (n • x.toProd)
  zsmul n x := of (n • x.toProd)
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _); add_zero _ := ext (add_zero _) (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

/-- Componentwise `R`-module structure on `DialgebraSemidirectProduct R L D act`. -/
instance instModule : Module R (DialgebraSemidirectProduct R L D act) where
  smul r x := of (r • x.toProd)
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

@[simp] theorem toProd_zero :
    (0 : DialgebraSemidirectProduct R L D act).toProd = 0 := rfl

@[simp] theorem toProd_add (x y : DialgebraSemidirectProduct R L D act) :
    (x + y).toProd = x.toProd + y.toProd := rfl

@[simp] theorem toProd_neg (x : DialgebraSemidirectProduct R L D act) :
    (-x).toProd = -x.toProd := rfl

@[simp] theorem toProd_sub (x y : DialgebraSemidirectProduct R L D act) :
    (x - y).toProd = x.toProd - y.toProd := rfl

@[simp] theorem toProd_smul (r : R) (x : DialgebraSemidirectProduct R L D act) :
    (r • x).toProd = r • x.toProd := rfl

/-- Dialgebra ring structure on `DialgebraSemidirectProduct R L D act`. -/
instance instDialgebraRing : DialgebraRing (DialgebraSemidirectProduct R L D act) where
  dashv x y := of
    (DialgebraRing.dashv x.toProd.1 y.toProd.1 +
      act.dashvLeft x.toProd.2 y.toProd.1 +
      act.dashvRight x.toProd.1 y.toProd.2,
     DialgebraRing.dashv x.toProd.2 y.toProd.2)
  vdash x y := of
    (DialgebraRing.vdash x.toProd.1 y.toProd.1 +
      act.vdashLeft x.toProd.2 y.toProd.1 +
      act.vdashRight x.toProd.1 y.toProd.2,
     DialgebraRing.vdash x.toProd.2 y.toProd.2)
  add_dashv x y z := by
    apply ext
    · simp only [toProd_add, Prod.fst_add, Prod.snd_add, DialgebraRing.add_dashv, map_add,
        LinearMap.add_apply]; abel
    · exact DialgebraRing.add_dashv x.toProd.2 y.toProd.2 z.toProd.2
  dashv_add x y z := by
    apply ext
    · simp only [toProd_add, Prod.fst_add, Prod.snd_add, DialgebraRing.dashv_add, map_add]; abel
    · exact DialgebraRing.dashv_add x.toProd.2 y.toProd.2 z.toProd.2
  add_vdash x y z := by
    apply ext
    · simp only [toProd_add, Prod.fst_add, Prod.snd_add, DialgebraRing.add_vdash, map_add,
        LinearMap.add_apply]; abel
    · exact DialgebraRing.add_vdash x.toProd.2 y.toProd.2 z.toProd.2
  vdash_add x y z := by
    apply ext
    · simp only [toProd_add, Prod.fst_add, Prod.snd_add, DialgebraRing.vdash_add, map_add]; abel
    · exact DialgebraRing.vdash_add x.toProd.2 y.toProd.2 z.toProd.2

@[simp] theorem toProd_dashv (x y : DialgebraSemidirectProduct R L D act) :
    (DialgebraRing.dashv x y).toProd =
      (DialgebraRing.dashv x.toProd.1 y.toProd.1 +
        act.dashvLeft x.toProd.2 y.toProd.1 +
        act.dashvRight x.toProd.1 y.toProd.2,
       DialgebraRing.dashv x.toProd.2 y.toProd.2) := rfl

@[simp] theorem toProd_vdash (x y : DialgebraSemidirectProduct R L D act) :
    (DialgebraRing.vdash x y).toProd =
      (DialgebraRing.vdash x.toProd.1 y.toProd.1 +
        act.vdashLeft x.toProd.2 y.toProd.1 +
        act.vdashRight x.toProd.1 y.toProd.2,
       DialgebraRing.vdash x.toProd.2 y.toProd.2) := rfl

/-- `R`-dialgebra module structure on `DialgebraSemidirectProduct R L D act`. -/
instance instDialgebraModule : DialgebraModule R (DialgebraSemidirectProduct R L D act) where
  smul_dashv r x y := ext (by simp [DialgebraModule.smul_dashv, smul_add])
    (DialgebraModule.smul_dashv r x.toProd.2 y.toProd.2)
  dashv_smul r x y := ext (by simp [DialgebraModule.dashv_smul, smul_add])
    (DialgebraModule.dashv_smul r x.toProd.2 y.toProd.2)
  smul_vdash r x y := ext (by simp [DialgebraModule.smul_vdash, smul_add])
    (DialgebraModule.smul_vdash r x.toProd.2 y.toProd.2)
  vdash_smul r x y := ext (by simp [DialgebraModule.vdash_smul, smul_add])
    (DialgebraModule.vdash_smul r x.toProd.2 y.toProd.2)

/-- Canonical inclusion `L → L ⋊ D` as a dialgebra homomorphism. -/
def inl : DialgebraHom R L (DialgebraSemidirectProduct R L D act) where
  toFun a := of (a, 0)
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_smul' r _ := ext rfl (smul_zero r).symm
  map_dashv' _ _ := ext (by simp) (DialgebraRing.dashv_zero 0).symm
  map_vdash' _ _ := ext (by simp) (DialgebraRing.vdash_zero 0).symm

@[simp] theorem inl_apply (a : L) :
    (inl (act := act) a) = of (a, 0) := by unfold inl; rfl

/-- Canonical inclusion `D → L ⋊ D` as a dialgebra homomorphism. -/
def inr : DialgebraHom R D (DialgebraSemidirectProduct R L D act) where
  toFun x := of (0, x)
  map_add' _ _ := ext (add_zero 0).symm rfl
  map_smul' r _ := ext (smul_zero r).symm rfl
  map_dashv' _ _ := ext (by simp) rfl
  map_vdash' _ _ := ext (by simp) rfl

@[simp] theorem inr_apply (x : D) :
    (inr (act := act) x) = of (0, x) := by unfold inr; rfl

/-- Canonical projection `L ⋊ D → D` as a dialgebra homomorphism. -/
def snd : DialgebraHom R (DialgebraSemidirectProduct R L D act) D where
  toFun p := p.toProd.2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

@[simp] theorem snd_apply (p : DialgebraSemidirectProduct R L D act) :
    snd p = p.toProd.2 := by unfold snd; rfl

/-- Pointwise vanishing of `snd.comp inl`. -/
theorem snd_comp_inl_apply (a : L) :
    (snd (act := act)).comp inl a = 0 := by unfold snd inl; rfl

/-- The projection `snd` vanishes on the image of `inl`. -/
theorem snd_comp_inl :
    (((snd (act := act)).comp inl : DialgebraHom R L D) : L →ₗ[R] D) = 0 :=
  LinearMap.ext snd_comp_inl_apply

/-- The projection `snd` is a left inverse to `inr`. -/
@[simp] theorem snd_comp_inr :
    (snd (act := act)).comp inr = DialgebraHom.id :=
  DialgebraHom.ext fun _ ↦ by unfold snd inr; rfl

/-- Pointwise left-inverse property of `snd.comp inr`. -/
theorem snd_comp_inr_apply (x : D) :
    (snd (act := act)).comp inr x = x := by unfold snd inr; rfl

end Basic

section Diassoc
variable {R : Type u} {L : Type v} {D : Type w} [CommRing R]
variable [DiassociativeRing L] [DialgebraModule R L] [DiassociativeRing D] [DialgebraModule R D]
variable {act : DialgebraAction R D L}

open DiassociativeRing in
/-- The semidirect product `L ⋊ D` of two diassociative algebras along a dialgebra action is a
diassociative ring. -/
instance instDiassociativeRing : DiassociativeRing (DialgebraSemidirectProduct R L D act) where
  dashv_assoc u v w := by
    apply ext
    · simp only [toProd_dashv, DialgebraRing.add_dashv, DialgebraRing.dashv_add, map_add,
        LinearMap.add_apply]
      rw [dashv_assoc, act.dashv_left_dashv, act.dashv_right_dashv, act.dashv_dashv_right,
        act.dashv_right_dashv_right, act.dashv_left_dashv_right, act.dashv_dashv_left]; abel
    · exact dashv_assoc u.toProd.2 v.toProd.2 w.toProd.2
  dashv_dashv_eq_dashv_vdash' u v w := by
    apply ext
    · simp only [toProd_dashv, toProd_vdash, DialgebraRing.dashv_add, map_add]
      rw [dashv_dashv_eq_dashv_vdash', act.dashv_left_dashv_eq_vdash,
        act.dashv_dashv_left_eq_vdash_left, act.dashv_dashv_right_eq_vdash_right,
        act.dashv_right_dashv_eq_vdash, act.dashv_left_dashv_right_eq_vdash_right,
        act.dashv_left_dashv_left_eq_vdash_left]
    · exact dashv_dashv_eq_dashv_vdash' u.toProd.2 v.toProd.2 w.toProd.2
  vdash_dashv u v w := by
    apply ext
    · simp only [toProd_dashv, toProd_vdash, DialgebraRing.add_dashv, DialgebraRing.vdash_add,
        map_add, LinearMap.add_apply]
      rw [vdash_dashv, act.vdash_left_dashv, act.vdash_right_dashv, act.vdash_dashv_right,
        act.vdash_right_dashv_right, act.vdash_left_dashv_right, act.vdash_dashv_left]; abel
    · exact vdash_dashv u.toProd.2 v.toProd.2 w.toProd.2
  vdash_vdash_eq_dashv_vdash' u v w := by
    apply ext
    · simp only [toProd_dashv, toProd_vdash, DialgebraRing.add_vdash, map_add,
        LinearMap.add_apply]
      rw [vdash_vdash_eq_dashv_vdash', act.vdash_left_vdash_eq_dashv_left,
        act.vdash_right_vdash_eq_dashv_right, act.vdash_vdash_right_eq_dashv,
        act.vdash_right_vdash_right_eq_dashv_right, act.vdash_left_vdash_right_eq_dashv_left,
        act.vdash_vdash_left_eq_dashv]
    · exact vdash_vdash_eq_dashv_vdash' u.toProd.2 v.toProd.2 w.toProd.2
  vdash_assoc u v w := by
    apply ext
    · simp only [toProd_vdash, DialgebraRing.add_vdash, DialgebraRing.vdash_add, map_add,
        LinearMap.add_apply]
      rw [vdash_assoc, act.vdash_left_vdash, act.vdash_right_vdash, act.vdash_vdash_right,
        act.vdash_right_vdash_right, act.vdash_left_vdash_right, act.vdash_vdash_left]; abel
    · exact vdash_assoc u.toProd.2 v.toProd.2 w.toProd.2

end Diassoc

end DialgebraSemidirectProduct

/-! ### 3. Crossed modules of dialgebras -/

open DialgebraRing in
/-- A *crossed module of dialgebras* over a commutative ring `R` consists of a dialgebra
homomorphism `mu : DialgebraHom R L D` between diassociative algebras together with a dialgebra
action `action : DialgebraAction R D L` satisfying equivariance and the four Peiffer identities. -/
structure DialgebraCrossedModule (R : Type u) (L : Type v) (D : Type w) [CommRing R]
    [DiassociativeRing L] [DialgebraModule R L] [DiassociativeRing D] [DialgebraModule R D] where
  /-- The boundary dialgebra homomorphism `μ : L → D`. -/
  mu : DialgebraHom R L D
  /-- The dialgebra action of `D` on `L`. -/
  action : DialgebraAction R D L
  /-- Left equivariance for `dashv`: `μ(x ⊣ a) = x ⊣ μ(a)`. -/
  mu_dashv_left : ∀ (x : D) (a : L), mu (action.dashvLeft x a) = dashv x (mu a)
  /-- Left equivariance for `vdash`: `μ(x ⊢ a) = x ⊢ μ(a)`. -/
  mu_vdash_left : ∀ (x : D) (a : L), mu (action.vdashLeft x a) = vdash x (mu a)
  /-- Right equivariance for `dashv`: `μ(a ⊣ x) = μ(a) ⊣ x`. -/
  mu_dashv_right : ∀ (a : L) (x : D), mu (action.dashvRight a x) = dashv (mu a) x
  /-- Right equivariance for `vdash`: `μ(a ⊢ x) = μ(a) ⊢ x`. -/
  mu_vdash_right : ∀ (a : L) (x : D), mu (action.vdashRight a x) = vdash (mu a) x
  /-- Left Peiffer identity for `dashv`: `μ(a) ⊣ b = a ⊣ b`. -/
  peiffer_dashv_left : ∀ (a b : L), action.dashvLeft (mu a) b = dashv a b
  /-- Right Peiffer identity for `dashv`: `a ⊣ μ(b) = a ⊣ b`. -/
  peiffer_dashv_right : ∀ (a b : L), action.dashvRight a (mu b) = dashv a b
  /-- Left Peiffer identity for `vdash`: `μ(a) ⊢ b = a ⊢ b`. -/
  peiffer_vdash_left : ∀ (a b : L), action.vdashLeft (mu a) b = vdash a b
  /-- Right Peiffer identity for `vdash`: `a ⊢ μ(b) = a ⊢ b`. -/
  peiffer_vdash_right : ∀ (a b : L), action.vdashRight a (mu b) = vdash a b

namespace DialgebraCrossedModule

section Basic
variable {R : Type u} {L : Type v} {D : Type w} [CommRing R]
variable [DiassociativeRing L] [DialgebraModule R L] [DiassociativeRing D] [DialgebraModule R D]

/-- Two dialgebra crossed modules are equal when their boundary homomorphisms and actions
agree. -/
@[ext] theorem ext {cm₁ cm₂ : DialgebraCrossedModule R L D}
    (hmu : cm₁.mu = cm₂.mu) (hact : cm₁.action = cm₂.action) : cm₁ = cm₂ := by
  cases cm₁; cases cm₂; cases hmu; cases hact; rfl

/-- The kernel of `cm.mu` lies in the two-sided annihilator of `L`. -/
theorem ker_le_annihilator (cm : DialgebraCrossedModule R L D) :
    LinearMap.ker (cm.mu : L →ₗ[R] D) ≤ DialgebraModule.annihilator R L := by
  intro a ha
  rw [DialgebraModule.mem_annihilator_iff]
  have h0 : cm.mu a = 0 := ha
  intro b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← cm.peiffer_dashv_left a b, h0, map_zero, LinearMap.zero_apply]
  · rw [← cm.peiffer_dashv_right b a, h0, map_zero]
  · rw [← cm.peiffer_vdash_left a b, h0, map_zero, LinearMap.zero_apply]
  · rw [← cm.peiffer_vdash_right b a, h0, map_zero]

/-- The image of `cm.mu` is a two-sided dialgebra ideal of `D`. -/
instance range_isDialgebraIdeal (cm : DialgebraCrossedModule R L D) :
    (LinearMap.range (cm.mu : L →ₗ[R] D)).IsDialgebraIdeal where
  dashv_mem_left' {_ x} := by
    rintro ⟨a, rfl⟩; exact ⟨cm.action.dashvRight a x, cm.mu_dashv_right a x⟩
  dashv_mem_right' {x _} := by
    rintro ⟨a, rfl⟩; exact ⟨cm.action.dashvLeft x a, cm.mu_dashv_left x a⟩
  vdash_mem_left' {_ x} := by
    rintro ⟨a, rfl⟩; exact ⟨cm.action.vdashRight a x, cm.mu_vdash_right a x⟩
  vdash_mem_right' {x _} := by
    rintro ⟨a, rfl⟩; exact ⟨cm.action.vdashLeft x a, cm.mu_vdash_left x a⟩

end Basic

section Id
variable (R : Type u) (D : Type v) [CommRing R] [DiassociativeRing D] [DialgebraModule R D]

/-- The identity crossed module `id_D : D → D` with the regular action of `D` on itself. -/
def id : DialgebraCrossedModule R D D where
  mu := DialgebraHom.id; action := DialgebraAction.self R D
  mu_dashv_left _ _ := rfl; mu_vdash_left _ _ := rfl
  mu_dashv_right _ _ := rfl; mu_vdash_right _ _ := rfl
  peiffer_dashv_left _ _ := rfl; peiffer_dashv_right _ _ := rfl
  peiffer_vdash_left _ _ := rfl; peiffer_vdash_right _ _ := rfl

@[simp] theorem id_mu : (id R D).mu = DialgebraHom.id := by unfold id; rfl

@[simp] theorem id_action : (id R D).action = DialgebraAction.self R D := by unfold id; rfl

end Id

end DialgebraCrossedModule

section CanonicalCrossedModules
variable {R : Type u} {D : Type v} [CommRing R] [DiassociativeRing D] [DialgebraModule R D]

/-- The inclusion `I ↪ D` of a two-sided dialgebra ideal `I ≤ D`, equipped with the canonical
multiplication action of `D` on `I`, forms a dialgebra crossed module. -/
def Submodule.IsDialgebraIdeal.crossedModule (I : Submodule R D) [I.IsDialgebraIdeal] :
    DialgebraCrossedModule R I D where
  mu := ⟨I.subtype, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  action := Submodule.IsDialgebraIdeal.dialgebraAction I
  mu_dashv_left _ _ := rfl; mu_vdash_left _ _ := rfl
  mu_dashv_right _ _ := rfl; mu_vdash_right _ _ := rfl
  peiffer_dashv_left _ _ := Subtype.ext rfl; peiffer_dashv_right _ _ := Subtype.ext rfl
  peiffer_vdash_left _ _ := Subtype.ext rfl; peiffer_vdash_right _ _ := Subtype.ext rfl

@[simp] theorem Submodule.IsDialgebraIdeal.crossedModule_mu_apply
    (I : Submodule R D) [I.IsDialgebraIdeal] (a : I) :
    (Submodule.IsDialgebraIdeal.crossedModule I).mu a = (a : D) := by
  unfold Submodule.IsDialgebraIdeal.crossedModule; rfl

@[simp] theorem Submodule.IsDialgebraIdeal.crossedModule_action
    (I : Submodule R D) [I.IsDialgebraIdeal] :
    (Submodule.IsDialgebraIdeal.crossedModule I).action =
      Submodule.IsDialgebraIdeal.dialgebraAction I := by
  unfold Submodule.IsDialgebraIdeal.crossedModule; rfl

/-- Any dialgebra action of `D` on `NullDialgebra M` yields a crossed module with zero boundary
homomorphism `0 : NullDialgebra M → D`. -/
def NullDialgebra.crossedModule {M : Type w} [AddCommGroup M] [Module R M]
    (act : DialgebraAction R D (NullDialgebra M)) :
    DialgebraCrossedModule R (NullDialgebra M) D where
  mu := ⟨0, fun _ _ ↦ (DialgebraRing.zero_dashv (0 : D)).symm,
    fun _ _ ↦ (DialgebraRing.zero_vdash (0 : D)).symm⟩
  action := act
  mu_dashv_left x _ := (DialgebraRing.dashv_zero x).symm
  mu_vdash_left x _ := (DialgebraRing.vdash_zero x).symm
  mu_dashv_right _ x := (DialgebraRing.zero_dashv x).symm
  mu_vdash_right _ x := (DialgebraRing.zero_vdash x).symm
  peiffer_dashv_left _ _ := by change act.dashvLeft 0 _ = 0; simp
  peiffer_dashv_right _ _ := by change act.dashvRight _ 0 = 0; simp
  peiffer_vdash_left _ _ := by change act.vdashLeft 0 _ = 0; simp
  peiffer_vdash_right _ _ := by change act.vdashRight _ 0 = 0; simp

@[simp] theorem NullDialgebra.crossedModule_mu_apply {M : Type w} [AddCommGroup M] [Module R M]
    (act : DialgebraAction R D (NullDialgebra M)) (a : NullDialgebra M) :
    (NullDialgebra.crossedModule act).mu a = 0 := by unfold NullDialgebra.crossedModule; rfl

@[simp] theorem NullDialgebra.crossedModule_action {M : Type w} [AddCommGroup M] [Module R M]
    (act : DialgebraAction R D (NullDialgebra M)) :
    (NullDialgebra.crossedModule act).action = act := by unfold NullDialgebra.crossedModule; rfl

end CanonicalCrossedModules

/-! ### 4. Morphisms and equivalences of dialgebra crossed modules -/

/-- A *morphism of dialgebra crossed modules* from `(L₁, D₁, μ₁)` to `(L₂, D₂, μ₂)` is a pair of
dialgebra homomorphisms `(fst : L₁ → L₂, snd : D₁ → D₂)` commuting with the boundary maps and
intertwining the four action maps. -/
structure DialgebraCrossedModuleHom {R : Type u} {L₁ : Type v} {D₁ : Type w}
    {L₂ : Type v'} {D₂ : Type w'} [CommRing R]
    [DiassociativeRing L₁] [DialgebraModule R L₁] [DiassociativeRing D₁] [DialgebraModule R D₁]
    [DiassociativeRing L₂] [DialgebraModule R L₂] [DiassociativeRing D₂] [DialgebraModule R D₂]
    (cm₁ : DialgebraCrossedModule R L₁ D₁) (cm₂ : DialgebraCrossedModule R L₂ D₂) where
  /-- The homomorphism on the acting-upon dialgebras `L₁ → L₂`. -/
  fst : DialgebraHom R L₁ L₂
  /-- The homomorphism on the acting dialgebras `D₁ → D₂`. -/
  snd : DialgebraHom R D₁ D₂
  /-- Compatibility with the boundary maps: `snd (μ₁ a) = μ₂ (fst a)`. -/
  comm_mu : ∀ a : L₁, snd (cm₁.mu a) = cm₂.mu (fst a)
  /-- Intertwining of `dashvLeft`. -/
  map_dashv_left : ∀ (x : D₁) (a : L₁),
    fst (cm₁.action.dashvLeft x a) = cm₂.action.dashvLeft (snd x) (fst a)
  /-- Intertwining of `vdashLeft`. -/
  map_vdash_left : ∀ (x : D₁) (a : L₁),
    fst (cm₁.action.vdashLeft x a) = cm₂.action.vdashLeft (snd x) (fst a)
  /-- Intertwining of `dashvRight`. -/
  map_dashv_right : ∀ (a : L₁) (x : D₁),
    fst (cm₁.action.dashvRight a x) = cm₂.action.dashvRight (fst a) (snd x)
  /-- Intertwining of `vdashRight`. -/
  map_vdash_right : ∀ (a : L₁) (x : D₁),
    fst (cm₁.action.vdashRight a x) = cm₂.action.vdashRight (fst a) (snd x)

namespace DialgebraCrossedModuleHom
variable {R : Type u} {L₁ : Type v} {D₁ : Type w} {L₂ : Type v'} {D₂ : Type w'}
variable {L₃ : Type u''} {D₃ : Type v''} [CommRing R]
variable [DiassociativeRing L₁] [DialgebraModule R L₁] [DiassociativeRing D₁] [DialgebraModule R D₁]
variable [DiassociativeRing L₂] [DialgebraModule R L₂] [DiassociativeRing D₂] [DialgebraModule R D₂]
variable [DiassociativeRing L₃] [DialgebraModule R L₃] [DiassociativeRing D₃] [DialgebraModule R D₃]

/-- Two crossed module morphisms are equal when their component homomorphisms agree. -/
@[ext] theorem ext {cm₁ : DialgebraCrossedModule R L₁ D₁} {cm₂ : DialgebraCrossedModule R L₂ D₂}
    {f g : DialgebraCrossedModuleHom cm₁ cm₂} (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) :
    f = g := by
  cases f; cases g; cases h1; cases h2; rfl

/-- Boundary commutativity stated as an equality of `DialgebraHom` compositions. -/
theorem snd_comp_mu {cm₁ : DialgebraCrossedModule R L₁ D₁} {cm₂ : DialgebraCrossedModule R L₂ D₂}
    (f : DialgebraCrossedModuleHom cm₁ cm₂) :
    f.snd.comp cm₁.mu = cm₂.mu.comp f.fst :=
  DialgebraHom.ext f.comm_mu

/-- The identity morphism on a dialgebra crossed module. -/
def id (cm : DialgebraCrossedModule R L₁ D₁) : DialgebraCrossedModuleHom cm cm where
  fst := DialgebraHom.id; snd := DialgebraHom.id
  comm_mu _ := rfl; map_dashv_left _ _ := rfl; map_vdash_left _ _ := rfl
  map_dashv_right _ _ := rfl; map_vdash_right _ _ := rfl

@[simp] theorem id_fst (cm : DialgebraCrossedModule R L₁ D₁) :
    (id cm).fst = DialgebraHom.id := by unfold id; rfl

@[simp] theorem id_snd (cm : DialgebraCrossedModule R L₁ D₁) :
    (id cm).snd = DialgebraHom.id := by unfold id; rfl

/-- Composition of morphisms of dialgebra crossed modules. -/
def comp {cm₁ : DialgebraCrossedModule R L₁ D₁} {cm₂ : DialgebraCrossedModule R L₂ D₂}
    {cm₃ : DialgebraCrossedModule R L₃ D₃}
    (g : DialgebraCrossedModuleHom cm₂ cm₃) (f : DialgebraCrossedModuleHom cm₁ cm₂) :
    DialgebraCrossedModuleHom cm₁ cm₃ where
  fst := g.fst.comp f.fst; snd := g.snd.comp f.snd
  comm_mu a := by simp [f.comm_mu, g.comm_mu]
  map_dashv_left x a := by simp [f.map_dashv_left, g.map_dashv_left]
  map_vdash_left x a := by simp [f.map_vdash_left, g.map_vdash_left]
  map_dashv_right a x := by simp [f.map_dashv_right, g.map_dashv_right]
  map_vdash_right a x := by simp [f.map_vdash_right, g.map_vdash_right]

@[simp] theorem comp_fst {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} {cm₃ : DialgebraCrossedModule R L₃ D₃}
    (g : DialgebraCrossedModuleHom cm₂ cm₃) (f : DialgebraCrossedModuleHom cm₁ cm₂) :
    (g.comp f).fst = g.fst.comp f.fst := by unfold comp; rfl

@[simp] theorem comp_snd {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} {cm₃ : DialgebraCrossedModule R L₃ D₃}
    (g : DialgebraCrossedModuleHom cm₂ cm₃) (f : DialgebraCrossedModuleHom cm₁ cm₂) :
    (g.comp f).snd = g.snd.comp f.snd := by unfold comp; rfl

@[simp] theorem comp_id {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (f : DialgebraCrossedModuleHom cm₁ cm₂) :
    f.comp (id cm₁) = f := by ext <;> simp

@[simp] theorem id_comp {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (f : DialgebraCrossedModuleHom cm₁ cm₂) :
    (id cm₂).comp f = f := by ext <;> simp

end DialgebraCrossedModuleHom

/-- An *equivalence (isomorphism) of dialgebra crossed modules* from `(L₁, D₁, μ₁)` to
`(L₂, D₂, μ₂)` is a pair of dialgebra equivalences `(fst : L₁ ≃ L₂, snd : D₁ ≃ D₂)` commuting
with the boundary maps and intertwining the four action maps. -/
structure DialgebraCrossedModuleEquiv {R : Type u} {L₁ : Type v} {D₁ : Type w}
    {L₂ : Type v'} {D₂ : Type w'} [CommRing R]
    [DiassociativeRing L₁] [DialgebraModule R L₁] [DiassociativeRing D₁] [DialgebraModule R D₁]
    [DiassociativeRing L₂] [DialgebraModule R L₂] [DiassociativeRing D₂] [DialgebraModule R D₂]
    (cm₁ : DialgebraCrossedModule R L₁ D₁) (cm₂ : DialgebraCrossedModule R L₂ D₂) where
  /-- The equivalence on the acting-upon dialgebras `L₁ ≃ L₂`. -/
  fst : DialgebraEquiv R L₁ L₂
  /-- The equivalence on the acting dialgebras `D₁ ≃ D₂`. -/
  snd : DialgebraEquiv R D₁ D₂
  /-- Compatibility with the boundary maps: `snd (μ₁ a) = μ₂ (fst a)`. -/
  comm_mu : ∀ a : L₁, snd (cm₁.mu a) = cm₂.mu (fst a)
  /-- Intertwining of `dashvLeft`. -/
  map_dashv_left : ∀ (x : D₁) (a : L₁),
    fst (cm₁.action.dashvLeft x a) = cm₂.action.dashvLeft (snd x) (fst a)
  /-- Intertwining of `vdashLeft`. -/
  map_vdash_left : ∀ (x : D₁) (a : L₁),
    fst (cm₁.action.vdashLeft x a) = cm₂.action.vdashLeft (snd x) (fst a)
  /-- Intertwining of `dashvRight`. -/
  map_dashv_right : ∀ (a : L₁) (x : D₁),
    fst (cm₁.action.dashvRight a x) = cm₂.action.dashvRight (fst a) (snd x)
  /-- Intertwining of `vdashRight`. -/
  map_vdash_right : ∀ (a : L₁) (x : D₁),
    fst (cm₁.action.vdashRight a x) = cm₂.action.vdashRight (fst a) (snd x)

namespace DialgebraCrossedModuleEquiv
variable {R : Type u} {L₁ : Type v} {D₁ : Type w} {L₂ : Type v'} {D₂ : Type w'}
variable {L₃ : Type u''} {D₃ : Type v''} [CommRing R]
variable [DiassociativeRing L₁] [DialgebraModule R L₁] [DiassociativeRing D₁] [DialgebraModule R D₁]
variable [DiassociativeRing L₂] [DialgebraModule R L₂] [DiassociativeRing D₂] [DialgebraModule R D₂]
variable [DiassociativeRing L₃] [DialgebraModule R L₃] [DiassociativeRing D₃] [DialgebraModule R D₃]

/-- Reinterprets a crossed module equivalence as a crossed module homomorphism. -/
def toDialgebraCrossedModuleHom {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    DialgebraCrossedModuleHom cm₁ cm₂ where
  fst := e.fst.toDialgebraHom; snd := e.snd.toDialgebraHom
  comm_mu := e.comm_mu; map_dashv_left := e.map_dashv_left
  map_vdash_left := e.map_vdash_left; map_dashv_right := e.map_dashv_right
  map_vdash_right := e.map_vdash_right

@[simp] theorem toDialgebraCrossedModuleHom_fst {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    e.toDialgebraCrossedModuleHom.fst = e.fst.toDialgebraHom := by
  unfold toDialgebraCrossedModuleHom; rfl

@[simp] theorem toDialgebraCrossedModuleHom_snd {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    e.toDialgebraCrossedModuleHom.snd = e.snd.toDialgebraHom := by
  unfold toDialgebraCrossedModuleHom; rfl

/-- Two crossed module equivalences are equal when their component equivalences agree. -/
@[ext] theorem ext {cm₁ : DialgebraCrossedModule R L₁ D₁} {cm₂ : DialgebraCrossedModule R L₂ D₂}
    {e₁ e₂ : DialgebraCrossedModuleEquiv cm₁ cm₂} (h1 : e₁.fst = e₂.fst) (h2 : e₁.snd = e₂.snd) :
    e₁ = e₂ := by
  cases e₁; cases e₂; cases h1; cases h2; rfl

/-- The identity equivalence on a dialgebra crossed module. -/
def refl (cm : DialgebraCrossedModule R L₁ D₁) : DialgebraCrossedModuleEquiv cm cm where
  fst := DialgebraEquiv.refl; snd := DialgebraEquiv.refl
  comm_mu _ := rfl; map_dashv_left _ _ := rfl; map_vdash_left _ _ := rfl
  map_dashv_right _ _ := rfl; map_vdash_right _ _ := rfl

@[simp] theorem refl_fst (cm : DialgebraCrossedModule R L₁ D₁) :
    (refl cm).fst = DialgebraEquiv.refl := by unfold refl; rfl

@[simp] theorem refl_snd (cm : DialgebraCrossedModule R L₁ D₁) :
    (refl cm).snd = DialgebraEquiv.refl := by unfold refl; rfl

/-- Inverse of an equivalence of dialgebra crossed modules. -/
@[symm] def symm {cm₁ : DialgebraCrossedModule R L₁ D₁} {cm₂ : DialgebraCrossedModule R L₂ D₂}
    (e : DialgebraCrossedModuleEquiv cm₁ cm₂) : DialgebraCrossedModuleEquiv cm₂ cm₁ where
  fst := e.fst.symm; snd := e.snd.symm
  comm_mu a := by
    have h := congrArg e.snd.symm (e.comm_mu (e.fst.symm a)); simpa using h.symm
  map_dashv_left x a := by
    have h := congrArg e.fst.symm (e.map_dashv_left (e.snd.symm x) (e.fst.symm a))
    simpa using h.symm
  map_vdash_left x a := by
    have h := congrArg e.fst.symm (e.map_vdash_left (e.snd.symm x) (e.fst.symm a))
    simpa using h.symm
  map_dashv_right a x := by
    have h := congrArg e.fst.symm (e.map_dashv_right (e.fst.symm a) (e.snd.symm x))
    simpa using h.symm
  map_vdash_right a x := by
    have h := congrArg e.fst.symm (e.map_vdash_right (e.fst.symm a) (e.snd.symm x))
    simpa using h.symm

@[simp] theorem symm_fst {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    e.symm.fst = e.fst.symm := by unfold symm; rfl

@[simp] theorem symm_snd {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    e.symm.snd = e.snd.symm := by unfold symm; rfl

/-- Composition of equivalences of dialgebra crossed modules. -/
@[trans] def trans {cm₁ : DialgebraCrossedModule R L₁ D₁} {cm₂ : DialgebraCrossedModule R L₂ D₂}
    {cm₃ : DialgebraCrossedModule R L₃ D₃}
    (e₁ : DialgebraCrossedModuleEquiv cm₁ cm₂) (e₂ : DialgebraCrossedModuleEquiv cm₂ cm₃) :
    DialgebraCrossedModuleEquiv cm₁ cm₃ where
  fst := e₁.fst.trans e₂.fst; snd := e₁.snd.trans e₂.snd
  comm_mu a := by simp [e₁.comm_mu, e₂.comm_mu]
  map_dashv_left x a := by simp [e₁.map_dashv_left, e₂.map_dashv_left]
  map_vdash_left x a := by simp [e₁.map_vdash_left, e₂.map_vdash_left]
  map_dashv_right a x := by simp [e₁.map_dashv_right, e₂.map_dashv_right]
  map_vdash_right a x := by simp [e₁.map_vdash_right, e₂.map_vdash_right]

@[simp] theorem trans_fst {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} {cm₃ : DialgebraCrossedModule R L₃ D₃}
    (e₁ : DialgebraCrossedModuleEquiv cm₁ cm₂) (e₂ : DialgebraCrossedModuleEquiv cm₂ cm₃) :
    (e₁.trans e₂).fst = e₁.fst.trans e₂.fst := by unfold trans; rfl

@[simp] theorem trans_snd {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} {cm₃ : DialgebraCrossedModule R L₃ D₃}
    (e₁ : DialgebraCrossedModuleEquiv cm₁ cm₂) (e₂ : DialgebraCrossedModuleEquiv cm₂ cm₃) :
    (e₁.trans e₂).snd = e₁.snd.trans e₂.snd := by unfold trans; rfl

@[simp] theorem symm_trans_self {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    e.symm.trans e = refl cm₂ := by ext <;> simp

@[simp] theorem self_trans_symm {cm₁ : DialgebraCrossedModule R L₁ D₁}
    {cm₂ : DialgebraCrossedModule R L₂ D₂} (e : DialgebraCrossedModuleEquiv cm₁ cm₂) :
    e.trans e.symm = refl cm₁ := by ext <;> simp

end DialgebraCrossedModuleEquiv
