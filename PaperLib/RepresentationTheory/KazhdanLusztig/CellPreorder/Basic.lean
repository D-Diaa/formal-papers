module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Kazhdan--Lusztig Cell Preorders, Filtration Ideals, and Anti-Involution Duality

This module develops Kazhdan--Lusztig left, right, and two-sided cell preorders, cell equivalence
classes and quotients, cell filtration submodules and ideal stability, and anti-involution duality
directly on canonical `Mathlib` `Module.Basis` and `AlgEquiv` carriers:

1. **Cell preorders, quotients, and filtration submodules (`LeftCellStep`, `RightCellStep`,
   `TwoSidedCellStep`, `LeftCellLe`, `RightCellLe`, `TwoSidedCellLe`, `LeftCellEquiv`,
   `RightCellEquiv`, `TwoSidedCellEquiv`, `LeftCellQuot`, `RightCellQuot`, `TwoSidedCellQuot`,
   `leftCellSubmodule`, `rightCellSubmodule`, `twoSidedCellSubmodule`)**: elementary multiplication
   steps, reflexive-transitive cell preorders, cell setoids and quotients, and filtration spans.
2. **Ideal stability and anti-involution duality (`mul_mem_leftCellSubmodule`,
   `mem_rightCellSubmodule_mul`, `mul_mem_twoSidedCellSubmodule`, `mem_twoSidedCellSubmodule_mul`,
   `leftCellIdeal`, `twoSidedCellIdeal`, `leftCellLe_iff_rightCellLe_of_antiInvolution`)**: left,
   right, and two-sided ideal invariance, bundled ideals, and anti-involution cell exchange.

## Main declarations

* `LeftCellStep`, `RightCellStep`, `TwoSidedCellStep`, `LeftCellLe`, `RightCellLe`,
  `TwoSidedCellLe`: elementary multiplication steps and Kazhdan--Lusztig cell preorders.
* `LeftCellEquiv`, `RightCellEquiv`, `TwoSidedCellEquiv`, `leftCellSetoid`, `rightCellSetoid`,
  `twoSidedCellSetoid`, `LeftCellQuot`, `RightCellQuot`, `TwoSidedCellQuot`: cell equivalence
  relations, setoids, and cell quotient types.
* `leftCellSubmodule`, `rightCellSubmodule`, `twoSidedCellSubmodule`: cell filtration `R`-submodules
  `A(≤_L w)`, `A(≤_R w)`, and `A(≤_{LR} w)`.
* `mul_mem_leftCellSubmodule`, `mem_rightCellSubmodule_mul`, `mul_mem_twoSidedCellSubmodule`,
  `mem_twoSidedCellSubmodule_mul`, `leftCellIdeal`, `twoSidedCellIdeal`: left, right, and two-sided
  ideal stability of cell filtration submodules.
* `leftCellStep_iff_rightCellStep_of_antiInvolution`,
  `leftCellLe_iff_rightCellLe_of_antiInvolution`,
  `leftCellEquiv_iff_rightCellEquiv_of_antiInvolution`: anti-involution duality between left and
  right cells.
-/

@[expose] public section

section CellPreordersAndIdeals

variable {R A W : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Elementary left multiplication step `y ←_L x` with respect to an `R`-basis `C` of `A`:
`C y` appears with non-zero coefficient in `h * C x` for some `h : A`. -/
def LeftCellStep (C : Module.Basis W R A) (y x : W) : Prop := ∃ h : A, C.repr (h * C x) y ≠ 0

/-- Definitional characterization of `LeftCellStep C y x`. -/
@[simp, grind =]
theorem leftCellStep_iff (C : Module.Basis W R A) (y x : W) :
    LeftCellStep C y x ↔ ∃ h : A, C.repr (h * C x) y ≠ 0 := Iff.rfl

/-- Elementary right multiplication step `y ←_R x` with respect to an `R`-basis `C` of `A`:
`C y` appears with non-zero coefficient in `C x * h` for some `h : A`. -/
def RightCellStep (C : Module.Basis W R A) (y x : W) : Prop := ∃ h : A, C.repr (C x * h) y ≠ 0

/-- Definitional characterization of `RightCellStep C y x`. -/
@[simp, grind =]
theorem rightCellStep_iff (C : Module.Basis W R A) (y x : W) :
    RightCellStep C y x ↔ ∃ h : A, C.repr (C x * h) y ≠ 0 := Iff.rfl

/-- Elementary two-sided multiplication step `y ←_{LR} x` with respect to an `R`-basis `C` of `A`:
`C y` appears with non-zero coefficient in `h₁ * C x * h₂` for some `h₁, h₂ : A`. -/
def TwoSidedCellStep (C : Module.Basis W R A) (y x : W) : Prop :=
  ∃ h₁ h₂ : A, C.repr (h₁ * C x * h₂) y ≠ 0

/-- Definitional characterization of `TwoSidedCellStep C y x`. -/
@[simp, grind =]
theorem twoSidedCellStep_iff (C : Module.Basis W R A) (y x : W) :
    TwoSidedCellStep C y x ↔ ∃ h₁ h₂ : A, C.repr (h₁ * C x * h₂) y ≠ 0 := Iff.rfl

/-- Over a nontrivial ring `R`, `LeftCellStep C` is reflexive (via `h = 1`). -/
theorem LeftCellStep.refl [Nontrivial R] (C : Module.Basis W R A) (x : W) : LeftCellStep C x x :=
  ⟨1, by simp⟩

/-- Over a nontrivial ring `R`, `RightCellStep C` is reflexive (via `h = 1`). -/
theorem RightCellStep.refl [Nontrivial R] (C : Module.Basis W R A) (x : W) : RightCellStep C x x :=
  ⟨1, by simp⟩

/-- Over a nontrivial ring `R`, `TwoSidedCellStep C` is reflexive (via `h₁ = 1`, `h₂ = 1`). -/
theorem TwoSidedCellStep.refl [Nontrivial R] (C : Module.Basis W R A) (x : W) :
    TwoSidedCellStep C x x :=
  ⟨1, 1, by simp⟩

/-- Every elementary left step is an elementary two-sided step (taking `h₂ = 1`). -/
theorem LeftCellStep.to_twoSidedCellStep {C : Module.Basis W R A} {y x : W}
    (h : LeftCellStep C y x) : TwoSidedCellStep C y x := by
  rcases h with ⟨a, ha⟩
  exact ⟨a, 1, by simpa using ha⟩

/-- Every elementary right step is an elementary two-sided step (taking `h₁ = 1`). -/
theorem RightCellStep.to_twoSidedCellStep {C : Module.Basis W R A} {y x : W}
    (h : RightCellStep C y x) : TwoSidedCellStep C y x := by
  rcases h with ⟨a, ha⟩
  exact ⟨1, a, by simpa using ha⟩

/-- The Kazhdan--Lusztig left cell preorder `y ≤_L x`, defined as the reflexive-transitive closure
of `LeftCellStep C`. -/
def LeftCellLe (C : Module.Basis W R A) : W → W → Prop := Relation.ReflTransGen (LeftCellStep C)

/-- Definitional expansion of `LeftCellLe C y x` as the reflexive-transitive closure of
`LeftCellStep C`. -/
theorem leftCellLe_def (C : Module.Basis W R A) (y x : W) :
    LeftCellLe C y x ↔ Relation.ReflTransGen (LeftCellStep C) y x := Iff.rfl

/-- The Kazhdan--Lusztig right cell preorder `y ≤_R x`, defined as the reflexive-transitive closure
of `RightCellStep C`. -/
def RightCellLe (C : Module.Basis W R A) : W → W → Prop := Relation.ReflTransGen (RightCellStep C)

/-- Definitional expansion of `RightCellLe C y x` as the reflexive-transitive closure of
`RightCellStep C`. -/
theorem rightCellLe_def (C : Module.Basis W R A) (y x : W) :
    RightCellLe C y x ↔ Relation.ReflTransGen (RightCellStep C) y x := Iff.rfl

/-- The Kazhdan--Lusztig two-sided cell preorder `y ≤_{LR} x`, defined as the reflexive-transitive
closure of `TwoSidedCellStep C`. -/
def TwoSidedCellLe (C : Module.Basis W R A) : W → W → Prop :=
  Relation.ReflTransGen (TwoSidedCellStep C)

/-- Definitional expansion of `TwoSidedCellLe C y x` as the reflexive-transitive closure of
`TwoSidedCellStep C`. -/
theorem twoSidedCellLe_def (C : Module.Basis W R A) (y x : W) :
    TwoSidedCellLe C y x ↔ Relation.ReflTransGen (TwoSidedCellStep C) y x := Iff.rfl

/-- Reflexivity of `LeftCellLe`. -/
@[simp]
theorem LeftCellLe.refl (C : Module.Basis W R A) (x : W) : LeftCellLe C x x :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion `LeftCellStep C y x → LeftCellLe C y x`. -/
theorem LeftCellStep.to_leftCellLe {C : Module.Basis W R A} {y x : W}
    (h : LeftCellStep C y x) : LeftCellLe C y x := Relation.ReflTransGen.single h

/-- Transitivity of `LeftCellLe`. -/
theorem LeftCellLe.trans {C : Module.Basis W R A} {z y x : W}
    (hzy : LeftCellLe C z y) (hyx : LeftCellLe C y x) : LeftCellLe C z x :=
  Relation.ReflTransGen.trans hzy hyx

/-- Reflexivity of `RightCellLe`. -/
@[simp]
theorem RightCellLe.refl (C : Module.Basis W R A) (x : W) : RightCellLe C x x :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion `RightCellStep C y x → RightCellLe C y x`. -/
theorem RightCellStep.to_rightCellLe {C : Module.Basis W R A} {y x : W}
    (h : RightCellStep C y x) : RightCellLe C y x := Relation.ReflTransGen.single h

/-- Transitivity of `RightCellLe`. -/
theorem RightCellLe.trans {C : Module.Basis W R A} {z y x : W}
    (hzy : RightCellLe C z y) (hyx : RightCellLe C y x) : RightCellLe C z x :=
  Relation.ReflTransGen.trans hzy hyx

/-- Reflexivity of `TwoSidedCellLe`. -/
@[simp]
theorem TwoSidedCellLe.refl (C : Module.Basis W R A) (x : W) : TwoSidedCellLe C x x :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion `TwoSidedCellStep C y x → TwoSidedCellLe C y x`. -/
theorem TwoSidedCellStep.to_twoSidedCellLe {C : Module.Basis W R A} {y x : W}
    (h : TwoSidedCellStep C y x) : TwoSidedCellLe C y x := Relation.ReflTransGen.single h

/-- Transitivity of `TwoSidedCellLe`. -/
theorem TwoSidedCellLe.trans {C : Module.Basis W R A} {z y x : W}
    (hzy : TwoSidedCellLe C z y) (hyx : TwoSidedCellLe C y x) : TwoSidedCellLe C z x :=
  Relation.ReflTransGen.trans hzy hyx

/-- Inclusion `LeftCellLe C y x → TwoSidedCellLe C y x`. -/
theorem LeftCellLe.to_twoSidedCellLe {C : Module.Basis W R A} {y x : W}
    (h : LeftCellLe C y x) : TwoSidedCellLe C y x :=
  Relation.ReflTransGen.mono (fun _ _ ↦ LeftCellStep.to_twoSidedCellStep) y x h

/-- Inclusion `RightCellLe C y x → TwoSidedCellLe C y x`. -/
theorem RightCellLe.to_twoSidedCellLe {C : Module.Basis W R A} {y x : W}
    (h : RightCellLe C y x) : TwoSidedCellLe C y x :=
  Relation.ReflTransGen.mono (fun _ _ ↦ RightCellStep.to_twoSidedCellStep) y x h

/-! ### Cell Equivalences, Setoids, and Quotients -/

/-- Kazhdan--Lusztig left cell equivalence `x ∼_L y` (`x ≤_L y ∧ y ≤_L x`). -/
def LeftCellEquiv (C : Module.Basis W R A) (x y : W) : Prop := LeftCellLe C x y ∧ LeftCellLe C y x

/-- Definitional characterization of `LeftCellEquiv C x y`. -/
@[simp, grind =]
theorem leftCellEquiv_iff (C : Module.Basis W R A) (x y : W) :
    LeftCellEquiv C x y ↔ LeftCellLe C x y ∧ LeftCellLe C y x := Iff.rfl

/-- Kazhdan--Lusztig right cell equivalence `x ∼_R y` (`x ≤_R y ∧ y ≤_R x`). -/
def RightCellEquiv (C : Module.Basis W R A) (x y : W) : Prop :=
  RightCellLe C x y ∧ RightCellLe C y x

/-- Definitional characterization of `RightCellEquiv C x y`. -/
@[simp, grind =]
theorem rightCellEquiv_iff (C : Module.Basis W R A) (x y : W) :
    RightCellEquiv C x y ↔ RightCellLe C x y ∧ RightCellLe C y x := Iff.rfl

/-- Kazhdan--Lusztig two-sided cell equivalence `x ∼_{LR} y` (`x ≤_{LR} y ∧ y ≤_{LR} x`). -/
def TwoSidedCellEquiv (C : Module.Basis W R A) (x y : W) : Prop :=
  TwoSidedCellLe C x y ∧ TwoSidedCellLe C y x

/-- Definitional characterization of `TwoSidedCellEquiv C x y`. -/
@[simp, grind =]
theorem twoSidedCellEquiv_iff (C : Module.Basis W R A) (x y : W) :
    TwoSidedCellEquiv C x y ↔ TwoSidedCellLe C x y ∧ TwoSidedCellLe C y x := Iff.rfl

/-- Reflexivity of `LeftCellEquiv`. -/
theorem LeftCellEquiv.refl (C : Module.Basis W R A) (x : W) : LeftCellEquiv C x x :=
  ⟨LeftCellLe.refl C x, LeftCellLe.refl C x⟩

/-- Symmetry of `LeftCellEquiv`. -/
theorem LeftCellEquiv.symm {C : Module.Basis W R A} {x y : W}
    (h : LeftCellEquiv C x y) : LeftCellEquiv C y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `LeftCellEquiv`. -/
theorem LeftCellEquiv.trans {C : Module.Basis W R A} {x y z : W}
    (hxy : LeftCellEquiv C x y) (hyz : LeftCellEquiv C y z) : LeftCellEquiv C x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- `LeftCellEquiv C` is an equivalence relation on `W`. -/
theorem equivalence_leftCellEquiv (C : Module.Basis W R A) :
    Equivalence (LeftCellEquiv C) where
  refl := LeftCellEquiv.refl C
  symm := LeftCellEquiv.symm
  trans := LeftCellEquiv.trans

/-- Reflexivity of `RightCellEquiv`. -/
theorem RightCellEquiv.refl (C : Module.Basis W R A) (x : W) : RightCellEquiv C x x :=
  ⟨RightCellLe.refl C x, RightCellLe.refl C x⟩

/-- Symmetry of `RightCellEquiv`. -/
theorem RightCellEquiv.symm {C : Module.Basis W R A} {x y : W}
    (h : RightCellEquiv C x y) : RightCellEquiv C y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `RightCellEquiv`. -/
theorem RightCellEquiv.trans {C : Module.Basis W R A} {x y z : W}
    (hxy : RightCellEquiv C x y) (hyz : RightCellEquiv C y z) : RightCellEquiv C x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- `RightCellEquiv C` is an equivalence relation on `W`. -/
theorem equivalence_rightCellEquiv (C : Module.Basis W R A) :
    Equivalence (RightCellEquiv C) where
  refl := RightCellEquiv.refl C
  symm := RightCellEquiv.symm
  trans := RightCellEquiv.trans

/-- Reflexivity of `TwoSidedCellEquiv`. -/
theorem TwoSidedCellEquiv.refl (C : Module.Basis W R A) (x : W) : TwoSidedCellEquiv C x x :=
  ⟨TwoSidedCellLe.refl C x, TwoSidedCellLe.refl C x⟩

/-- Symmetry of `TwoSidedCellEquiv`. -/
theorem TwoSidedCellEquiv.symm {C : Module.Basis W R A} {x y : W}
    (h : TwoSidedCellEquiv C x y) : TwoSidedCellEquiv C y x :=
  ⟨h.2, h.1⟩

/-- Transitivity of `TwoSidedCellEquiv`. -/
theorem TwoSidedCellEquiv.trans {C : Module.Basis W R A} {x y z : W}
    (hxy : TwoSidedCellEquiv C x y) (hyz : TwoSidedCellEquiv C y z) : TwoSidedCellEquiv C x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- `TwoSidedCellEquiv C` is an equivalence relation on `W`. -/
theorem equivalence_twoSidedCellEquiv (C : Module.Basis W R A) :
    Equivalence (TwoSidedCellEquiv C) where
  refl := TwoSidedCellEquiv.refl C
  symm := TwoSidedCellEquiv.symm
  trans := TwoSidedCellEquiv.trans

/-- Every left cell is contained in a single two-sided cell (`x ∼_L y → x ∼_{LR} y`). -/
theorem LeftCellEquiv.to_twoSidedCellEquiv {C : Module.Basis W R A} {x y : W}
    (h : LeftCellEquiv C x y) : TwoSidedCellEquiv C x y :=
  ⟨h.1.to_twoSidedCellLe, h.2.to_twoSidedCellLe⟩

/-- Every right cell is contained in a single two-sided cell (`x ∼_R y → x ∼_{LR} y`). -/
theorem RightCellEquiv.to_twoSidedCellEquiv {C : Module.Basis W R A} {x y : W}
    (h : RightCellEquiv C x y) : TwoSidedCellEquiv C x y :=
  ⟨h.1.to_twoSidedCellLe, h.2.to_twoSidedCellLe⟩

/-- `Setoid W` structure induced by `LeftCellEquiv C`. -/
def leftCellSetoid (C : Module.Basis W R A) : Setoid W where
  r := LeftCellEquiv C
  iseqv := equivalence_leftCellEquiv C

/-- The equivalence relation of `leftCellSetoid C` is `LeftCellEquiv C`. -/
@[simp]
theorem leftCellSetoid_rel_iff (C : Module.Basis W R A) (x y : W) :
    (leftCellSetoid C).r x y ↔ LeftCellEquiv C x y := Iff.rfl

/-- `Setoid W` structure induced by `RightCellEquiv C`. -/
def rightCellSetoid (C : Module.Basis W R A) : Setoid W where
  r := RightCellEquiv C
  iseqv := equivalence_rightCellEquiv C

/-- The equivalence relation of `rightCellSetoid C` is `RightCellEquiv C`. -/
@[simp]
theorem rightCellSetoid_rel_iff (C : Module.Basis W R A) (x y : W) :
    (rightCellSetoid C).r x y ↔ RightCellEquiv C x y := Iff.rfl

/-- `Setoid W` structure induced by `TwoSidedCellEquiv C`. -/
def twoSidedCellSetoid (C : Module.Basis W R A) : Setoid W where
  r := TwoSidedCellEquiv C
  iseqv := equivalence_twoSidedCellEquiv C

/-- The equivalence relation of `twoSidedCellSetoid C` is `TwoSidedCellEquiv C`. -/
@[simp]
theorem twoSidedCellSetoid_rel_iff (C : Module.Basis W R A) (x y : W) :
    (twoSidedCellSetoid C).r x y ↔ TwoSidedCellEquiv C x y := Iff.rfl

/-- Quotient type of Kazhdan--Lusztig left cells of `W` with respect to `C`. -/
abbrev LeftCellQuot (C : Module.Basis W R A) : Type _ := Quotient (leftCellSetoid C)

/-- Quotient type of Kazhdan--Lusztig right cells of `W` with respect to `C`. -/
abbrev RightCellQuot (C : Module.Basis W R A) : Type _ := Quotient (rightCellSetoid C)

/-- Quotient type of Kazhdan--Lusztig two-sided cells of `W` with respect to `C`. -/
abbrev TwoSidedCellQuot (C : Module.Basis W R A) : Type _ := Quotient (twoSidedCellSetoid C)

/-! ### Cell Filtration Submodules and Ideal Stability -/

/-- The left cell filtration submodule `A(≤_L w) = span_R {C y | y ≤_L w}`. -/
noncomputable def leftCellSubmodule (C : Module.Basis W R A) (w : W) : Submodule R A :=
  Submodule.span R (C '' {y : W | LeftCellLe C y w})

/-- Definitional expansion of `leftCellSubmodule C w`. -/
theorem leftCellSubmodule_def (C : Module.Basis W R A) (w : W) :
    leftCellSubmodule C w = Submodule.span R (C '' {y : W | LeftCellLe C y w}) := rfl

/-- The right cell filtration submodule `A(≤_R w) = span_R {C y | y ≤_R w}`. -/
noncomputable def rightCellSubmodule (C : Module.Basis W R A) (w : W) : Submodule R A :=
  Submodule.span R (C '' {y : W | RightCellLe C y w})

/-- Definitional expansion of `rightCellSubmodule C w`. -/
theorem rightCellSubmodule_def (C : Module.Basis W R A) (w : W) :
    rightCellSubmodule C w = Submodule.span R (C '' {y : W | RightCellLe C y w}) := rfl

/-- The two-sided cell filtration submodule `A(≤_{LR} w) = span_R {C y | y ≤_{LR} w}`. -/
noncomputable def twoSidedCellSubmodule (C : Module.Basis W R A) (w : W) : Submodule R A :=
  Submodule.span R (C '' {y : W | TwoSidedCellLe C y w})

/-- Definitional expansion of `twoSidedCellSubmodule C w`. -/
theorem twoSidedCellSubmodule_def (C : Module.Basis W R A) (w : W) :
    twoSidedCellSubmodule C w = Submodule.span R (C '' {y : W | TwoSidedCellLe C y w}) := rfl

/-- Coordinate characterization of membership in `leftCellSubmodule C w`. -/
theorem mem_leftCellSubmodule_iff (C : Module.Basis W R A) {w : W} {a : A} :
    a ∈ leftCellSubmodule C w ↔ ∀ y : W, ¬ LeftCellLe C y w → C.repr a y = 0 := by
  rw [leftCellSubmodule_def, C.mem_span_image]
  exact ⟨fun h y hy ↦ by_contra fun hne ↦ hy (h (Finsupp.mem_support_iff.mpr hne)),
    fun h y hy ↦ by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hy (h y hnot)⟩

/-- Coordinate characterization of membership in `rightCellSubmodule C w`. -/
theorem mem_rightCellSubmodule_iff (C : Module.Basis W R A) {w : W} {a : A} :
    a ∈ rightCellSubmodule C w ↔ ∀ y : W, ¬ RightCellLe C y w → C.repr a y = 0 := by
  rw [rightCellSubmodule_def, C.mem_span_image]
  exact ⟨fun h y hy ↦ by_contra fun hne ↦ hy (h (Finsupp.mem_support_iff.mpr hne)),
    fun h y hy ↦ by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hy (h y hnot)⟩

/-- Coordinate characterization of membership in `twoSidedCellSubmodule C w`. -/
theorem mem_twoSidedCellSubmodule_iff (C : Module.Basis W R A) {w : W} {a : A} :
    a ∈ twoSidedCellSubmodule C w ↔ ∀ y : W, ¬ TwoSidedCellLe C y w → C.repr a y = 0 := by
  rw [twoSidedCellSubmodule_def, C.mem_span_image]
  exact ⟨fun h y hy ↦ by_contra fun hne ↦ hy (h (Finsupp.mem_support_iff.mpr hne)),
    fun h y hy ↦ by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hy (h y hnot)⟩

/-- Basis element membership `C y ∈ leftCellSubmodule C w` when `LeftCellLe C y w`. -/
theorem basis_mem_leftCellSubmodule {C : Module.Basis W R A} {y w : W}
    (h : LeftCellLe C y w) : C y ∈ leftCellSubmodule C w := Submodule.subset_span ⟨y, h, rfl⟩

/-- Self-membership `C w ∈ leftCellSubmodule C w`. -/
@[simp]
theorem self_basis_mem_leftCellSubmodule (C : Module.Basis W R A) (w : W) :
    C w ∈ leftCellSubmodule C w := basis_mem_leftCellSubmodule (LeftCellLe.refl C w)

/-- Basis element membership `C y ∈ rightCellSubmodule C w` when `RightCellLe C y w`. -/
theorem basis_mem_rightCellSubmodule {C : Module.Basis W R A} {y w : W}
    (h : RightCellLe C y w) : C y ∈ rightCellSubmodule C w := Submodule.subset_span ⟨y, h, rfl⟩

/-- Self-membership `C w ∈ rightCellSubmodule C w`. -/
@[simp]
theorem self_basis_mem_rightCellSubmodule (C : Module.Basis W R A) (w : W) :
    C w ∈ rightCellSubmodule C w := basis_mem_rightCellSubmodule (RightCellLe.refl C w)

/-- Basis element membership `C y ∈ twoSidedCellSubmodule C w` when `TwoSidedCellLe C y w`. -/
theorem basis_mem_twoSidedCellSubmodule {C : Module.Basis W R A} {y w : W}
    (h : TwoSidedCellLe C y w) : C y ∈ twoSidedCellSubmodule C w :=
  Submodule.subset_span ⟨y, h, rfl⟩

/-- Self-membership `C w ∈ twoSidedCellSubmodule C w`. -/
@[simp]
theorem self_basis_mem_twoSidedCellSubmodule (C : Module.Basis W R A) (w : W) :
    C w ∈ twoSidedCellSubmodule C w := basis_mem_twoSidedCellSubmodule (TwoSidedCellLe.refl C w)

/-- Over a nontrivial ring `R`, `C y ∈ leftCellSubmodule C w` holds if and only if
`LeftCellLe C y w`. -/
@[simp]
theorem basis_mem_leftCellSubmodule_iff [Nontrivial R] (C : Module.Basis W R A) (y w : W) :
    C y ∈ leftCellSubmodule C w ↔ LeftCellLe C y w := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, basis_mem_leftCellSubmodule⟩
  have h0 := (mem_leftCellSubmodule_iff C).mp h y hnot
  simp at h0

/-- Over a nontrivial ring `R`, `C y ∈ rightCellSubmodule C w` holds if and only if
`RightCellLe C y w`. -/
@[simp]
theorem basis_mem_rightCellSubmodule_iff [Nontrivial R] (C : Module.Basis W R A) (y w : W) :
    C y ∈ rightCellSubmodule C w ↔ RightCellLe C y w := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, basis_mem_rightCellSubmodule⟩
  have h0 := (mem_rightCellSubmodule_iff C).mp h y hnot
  simp at h0

/-- Over a nontrivial ring `R`, `C y ∈ twoSidedCellSubmodule C w` holds if and only if
`TwoSidedCellLe C y w`. -/
@[simp]
theorem basis_mem_twoSidedCellSubmodule_iff [Nontrivial R] (C : Module.Basis W R A) (y w : W) :
    C y ∈ twoSidedCellSubmodule C w ↔ TwoSidedCellLe C y w := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, basis_mem_twoSidedCellSubmodule⟩
  have h0 := (mem_twoSidedCellSubmodule_iff C).mp h y hnot
  simp at h0

/-- Inclusion `leftCellSubmodule C w ≤ twoSidedCellSubmodule C w`. -/
theorem leftCellSubmodule_le_twoSidedCellSubmodule (C : Module.Basis W R A) (w : W) :
    leftCellSubmodule C w ≤ twoSidedCellSubmodule C w :=
  Submodule.span_mono <| Set.image_mono fun _ h ↦ h.to_twoSidedCellLe

/-- Inclusion `rightCellSubmodule C w ≤ twoSidedCellSubmodule C w`. -/
theorem rightCellSubmodule_le_twoSidedCellSubmodule (C : Module.Basis W R A) (w : W) :
    rightCellSubmodule C w ≤ twoSidedCellSubmodule C w :=
  Submodule.span_mono <| Set.image_mono fun _ h ↦ h.to_twoSidedCellLe

/-- Monotonicity of `leftCellSubmodule` along `LeftCellLe`. -/
theorem leftCellSubmodule_mono {C : Module.Basis W R A} {v w : W}
    (h : LeftCellLe C v w) : leftCellSubmodule C v ≤ leftCellSubmodule C w :=
  Submodule.span_mono <| Set.image_mono fun _ hy ↦ hy.trans h

/-- Monotonicity of `rightCellSubmodule` along `RightCellLe`. -/
theorem rightCellSubmodule_mono {C : Module.Basis W R A} {v w : W}
    (h : RightCellLe C v w) : rightCellSubmodule C v ≤ rightCellSubmodule C w :=
  Submodule.span_mono <| Set.image_mono fun _ hy ↦ hy.trans h

/-- Monotonicity of `twoSidedCellSubmodule` along `TwoSidedCellLe`. -/
theorem twoSidedCellSubmodule_mono {C : Module.Basis W R A} {v w : W}
    (h : TwoSidedCellLe C v w) : twoSidedCellSubmodule C v ≤ twoSidedCellSubmodule C w :=
  Submodule.span_mono <| Set.image_mono fun _ hy ↦ hy.trans h

/-- Equality of left cell filtration submodules across `LeftCellEquiv`. -/
theorem LeftCellEquiv.leftCellSubmodule_eq {C : Module.Basis W R A} {v w : W}
    (h : LeftCellEquiv C v w) : leftCellSubmodule C v = leftCellSubmodule C w :=
  le_antisymm (leftCellSubmodule_mono h.1) (leftCellSubmodule_mono h.2)

/-- Equality of right cell filtration submodules across `RightCellEquiv`. -/
theorem RightCellEquiv.rightCellSubmodule_eq {C : Module.Basis W R A} {v w : W}
    (h : RightCellEquiv C v w) : rightCellSubmodule C v = rightCellSubmodule C w :=
  le_antisymm (rightCellSubmodule_mono h.1) (rightCellSubmodule_mono h.2)

/-- Equality of two-sided cell filtration submodules across `TwoSidedCellEquiv`. -/
theorem TwoSidedCellEquiv.twoSidedCellSubmodule_eq {C : Module.Basis W R A} {v w : W}
    (h : TwoSidedCellEquiv C v w) : twoSidedCellSubmodule C v = twoSidedCellSubmodule C w :=
  le_antisymm (twoSidedCellSubmodule_mono h.1) (twoSidedCellSubmodule_mono h.2)

private lemma mul_mem_span_basis_image {C : Module.Basis W R A} {P : W → Prop}
    (hclosed : ∀ {y z : W}, P y → LeftCellStep C z y → P z) (h : A) {a : A}
    (ha : a ∈ Submodule.span R (C '' {y : W | P y})) :
    h * a ∈ Submodule.span R (C '' {y : W | P y}) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩
    rw [← C.linearCombination_repr (h * C y), Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨z, hclosed hy ⟨h, Finsupp.mem_support_iff.mp hz⟩, rfl⟩
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [mul_add]
    exact Submodule.add_mem _ hx₁ hx₂
  | smul r x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

private lemma mem_span_basis_image_mul {C : Module.Basis W R A} {P : W → Prop}
    (hclosed : ∀ {y z : W}, P y → RightCellStep C z y → P z) (h : A) {a : A}
    (ha : a ∈ Submodule.span R (C '' {y : W | P y})) :
    a * h ∈ Submodule.span R (C '' {y : W | P y}) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩
    rw [← C.linearCombination_repr (C y * h), Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨z, hclosed hy ⟨h, Finsupp.mem_support_iff.mp hz⟩, rfl⟩
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ hx₁ hx₂
  | smul r x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

/-- **Left ideal stability**: `leftCellSubmodule C w` is stable under left multiplication by every
`h : A`. -/
theorem mul_mem_leftCellSubmodule {C : Module.Basis W R A} (h : A) {w : W} {a : A}
    (ha : a ∈ leftCellSubmodule C w) : h * a ∈ leftCellSubmodule C w :=
  mul_mem_span_basis_image (fun hyw hstep ↦ Relation.ReflTransGen.head hstep hyw) h ha

/-- **Right ideal stability**: `rightCellSubmodule C w` is stable under right multiplication by
every `h : A`. -/
theorem mem_rightCellSubmodule_mul {C : Module.Basis W R A} (h : A) {w : W} {a : A}
    (ha : a ∈ rightCellSubmodule C w) : a * h ∈ rightCellSubmodule C w :=
  mem_span_basis_image_mul (fun hyw hstep ↦ Relation.ReflTransGen.head hstep hyw) h ha

/-- **Two-sided ideal left stability**: `twoSidedCellSubmodule C w` is stable under left
multiplication by every `h : A`. -/
theorem mul_mem_twoSidedCellSubmodule {C : Module.Basis W R A} (h : A) {w : W} {a : A}
    (ha : a ∈ twoSidedCellSubmodule C w) : h * a ∈ twoSidedCellSubmodule C w :=
  mul_mem_span_basis_image
    (fun hyw hstep ↦ Relation.ReflTransGen.head hstep.to_twoSidedCellStep hyw) h ha

/-- **Two-sided ideal right stability**: `twoSidedCellSubmodule C w` is stable under right
multiplication by every `h : A`. -/
theorem mem_twoSidedCellSubmodule_mul {C : Module.Basis W R A} (h : A) {w : W} {a : A}
    (ha : a ∈ twoSidedCellSubmodule C w) : a * h ∈ twoSidedCellSubmodule C w :=
  mem_span_basis_image_mul
    (fun hyw hstep ↦ Relation.ReflTransGen.head hstep.to_twoSidedCellStep hyw) h ha

/-- Bundled left `A`-submodule (left ideal) on `leftCellSubmodule C w`. -/
noncomputable def leftCellIdeal (C : Module.Basis W R A) (w : W) : Submodule A A where
  carrier := leftCellSubmodule C w
  zero_mem' := (leftCellSubmodule C w).zero_mem
  add_mem' ha hb := (leftCellSubmodule C w).add_mem ha hb
  smul_mem' h _ ha := mul_mem_leftCellSubmodule h ha

/-- Membership in `leftCellIdeal C w` coincides with membership in `leftCellSubmodule C w`. -/
@[simp, grind =]
theorem mem_leftCellIdeal_iff (C : Module.Basis W R A) (w : W) (a : A) :
    a ∈ leftCellIdeal C w ↔ a ∈ leftCellSubmodule C w := Iff.rfl

/-- Bundled left `A`-ideal (`Submodule A A`) on `twoSidedCellSubmodule C w`, which is also closed
under right `A`-multiplication (`mem_twoSidedCellSubmodule_mul`). -/
noncomputable def twoSidedCellIdeal (C : Module.Basis W R A) (w : W) : Submodule A A where
  carrier := twoSidedCellSubmodule C w
  zero_mem' := (twoSidedCellSubmodule C w).zero_mem
  add_mem' ha hb := (twoSidedCellSubmodule C w).add_mem ha hb
  smul_mem' h _ ha := mul_mem_twoSidedCellSubmodule h ha

/-- Membership in `twoSidedCellIdeal C w` coincides with membership in
`twoSidedCellSubmodule C w`. -/
@[simp, grind =]
theorem mem_twoSidedCellIdeal_iff (C : Module.Basis W R A) (w : W) (a : A) :
    a ∈ twoSidedCellIdeal C w ↔ a ∈ twoSidedCellSubmodule C w := Iff.rfl

/-! ### Anti-Involution Duality -/

/-- Coordinate permutation identity under an `R`-algebra anti-involution `ι : A ≃ₐ[R] Aᵐᵒᵖ`
permuting the basis `C` by an involution `starIdx : W → W`. -/
theorem repr_unop_antiInvolution (C : Module.Basis W R A) (ι : A ≃ₐ[R] Aᵐᵒᵖ)
    (starIdx : W → W) (hinv : Function.Involutive starIdx)
    (hbasis : ∀ w : W, (ι (C w)).unop = C (starIdx w)) (a : A) (y : W) :
    C.repr (ι a).unop y = C.repr a (starIdx y) := by
  classical
  let f : A →ₗ[R] A := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ ι.toLinearMap
  have hlin : (C.coord y).comp f = C.coord (starIdx y) := by
    refine C.ext fun w ↦ ?_
    have heq : starIdx w = y ↔ w = starIdx y :=
      ⟨fun h ↦ by rw [← hinv w, h], fun h ↦ by rw [h, hinv y]⟩
    change C.repr (ι (C w)).unop y = C.repr (C w) (starIdx y)
    rw [hbasis]
    simp [Finsupp.single_apply, heq]
  exact LinearMap.congr_fun hlin a

/-- **Anti-involution step duality**: if `ι : A ≃ₐ[R] Aᵐᵒᵖ` permutes the basis `C` via an
involution `starIdx : W → W`, `LeftCellStep C y x ↔ RightCellStep C (starIdx y) (starIdx x)`. -/
theorem leftCellStep_iff_rightCellStep_of_antiInvolution (C : Module.Basis W R A)
    (ι : A ≃ₐ[R] Aᵐᵒᵖ) (starIdx : W → W) (hinv : Function.Involutive starIdx)
    (hbasis : ∀ w : W, (ι (C w)).unop = C (starIdx w)) (y x : W) :
    LeftCellStep C y x ↔ RightCellStep C (starIdx y) (starIdx x) := by
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨(ι h).unop, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨(ι h).unop, ?_⟩⟩
  · have hcoord := repr_unop_antiInvolution C ι starIdx hinv hbasis (h * C x) (starIdx y)
    rw [map_mul, MulOpposite.unop_mul, hbasis x, hinv y] at hcoord
    rwa [hcoord]
  · have hcoord := repr_unop_antiInvolution C ι starIdx hinv hbasis
      (C (starIdx x) * h) y
    rw [map_mul, MulOpposite.unop_mul, hbasis (starIdx x), hinv x] at hcoord
    rwa [hcoord]

/-- **Anti-involution preorder duality**: under a basis-permuting anti-involution `ι`,
`LeftCellLe C y x ↔ RightCellLe C (starIdx y) (starIdx x)`. -/
theorem leftCellLe_iff_rightCellLe_of_antiInvolution (C : Module.Basis W R A)
    (ι : A ≃ₐ[R] Aᵐᵒᵖ) (starIdx : W → W) (hinv : Function.Involutive starIdx)
    (hbasis : ∀ w : W, (ι (C w)).unop = C (starIdx w)) (y x : W) :
    LeftCellLe C y x ↔ RightCellLe C (starIdx y) (starIdx x) :=
  ⟨Relation.ReflTransGen.lift starIdx (fun _ _ h ↦
      (leftCellStep_iff_rightCellStep_of_antiInvolution C ι starIdx hinv hbasis _ _).mp h) y x,
    fun h ↦ by
      have h' : LeftCellLe C (starIdx (starIdx y)) (starIdx (starIdx x)) :=
        Relation.ReflTransGen.lift starIdx
          (fun u v (huv : RightCellStep C u v) ↦
            (leftCellStep_iff_rightCellStep_of_antiInvolution C ι starIdx hinv hbasis
              (starIdx u) (starIdx v)).mpr (by rwa [hinv u, hinv v]))
          _ _ h
      rwa [hinv y, hinv x] at h'⟩

/-- **Anti-involution cell duality**: under a basis-permuting anti-involution `ι`,
`LeftCellEquiv C x y ↔ RightCellEquiv C (starIdx x) (starIdx y)`. -/
theorem leftCellEquiv_iff_rightCellEquiv_of_antiInvolution (C : Module.Basis W R A)
    (ι : A ≃ₐ[R] Aᵐᵒᵖ) (starIdx : W → W) (hinv : Function.Involutive starIdx)
    (hbasis : ∀ w : W, (ι (C w)).unop = C (starIdx w)) (x y : W) :
    LeftCellEquiv C x y ↔ RightCellEquiv C (starIdx x) (starIdx y) := by
  rw [leftCellEquiv_iff, rightCellEquiv_iff,
    leftCellLe_iff_rightCellLe_of_antiInvolution C ι starIdx hinv hbasis x y,
    leftCellLe_iff_rightCellLe_of_antiInvolution C ι starIdx hinv hbasis y x]

end CellPreordersAndIdeals
