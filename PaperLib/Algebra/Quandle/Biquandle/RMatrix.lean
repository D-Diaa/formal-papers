module

public import PaperLib.Algebra.Quandle.Biquandle.Basic
public import PaperLib.Algebra.LeftBrace.YangBaxter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Biquandle $R$-Matrices, Yang--Baxter Equivalence, and Linear/Wada Families

This module formalizes the set-theoretic Yang--Baxter $R$-matrix correspondence for biquandles,
proving on arbitrary carrier types (without finiteness hypotheses) that biquandle structures
correspond bijectively to non-degenerate bijective set-theoretic solutions of the Yang--Baxter
equation satisfying the left (equivalently right) Type~I uniqueness condition, and constructs the
Wada group biquandles and linear matrix/scalar biquandles together with nontrivial positive and
negative witnesses.

## Main declarations

- `PaperLib.Biquandle.ybeOp₁`, `PaperLib.Biquandle.ybeOp₂`, `PaperLib.Biquandle.ybeOp`,
  `PaperLib.Biquandle.ybeOpInv₁`, `PaperLib.Biquandle.ybeOpInv₂`, `PaperLib.Biquandle.ybeOpInv`,
  `PaperLib.Biquandle.ybeEquiv`: the forward and inverse crossing $R$-matrices
  $R(x, y) = (R_1(x, y), R_2(x, y))$ and $\overline{R}(x, y)$ associated to a biquandle, together
  with `BiquandleHom` and `BiquandleEquiv` preservation lemmas.
- `PaperLib.Biquandle.IsYBEBiquandle`, `PaperLib.Biquandle.IsAltTypeIYBERel`,
  `PaperLib.Biquandle.typeI_left_iff_typeI_right`, `PaperLib.Biquandle.isYBEBiquandle_iff`,
  `PaperLib.Biquandle.isYBEBiquandle_iff_alt`, `PaperLib.Biquandle.isYBEBiquandle_ybeOp`,
  `PaperLib.Biquandle.toBiquandleOfYBE`, `PaperLib.Biquandle.isYBEBiquandle_iff_exists_biquandle`:
  equivalence of left and right Type~I conditions and exact correspondence between `Biquandle`
  instances and `IsYBEBiquandle` solutions.
- `PaperLib.Biquandle.Wada`, `PaperLib.Biquandle.Wada.instBiquandle`,
  `PaperLib.Biquandle.Wada.ybeOp_eq`: Wada's biquandle on any group $G$ with
  $R(x, y) = (x^{-1} y^{-1} x, y^2 x)$.
- `PaperLib.Biquandle.LinearMatrix`, `PaperLib.Biquandle.LinearMatrix.instBiquandle`,
  `PaperLib.Biquandle.LinearMatrix.ybeOp_eq`, `PaperLib.Biquandle.LinearScalar`,
  `PaperLib.Biquandle.LinearScalar.instBiquandle`, `PaperLib.Biquandle.LinearScalar.ybeOp_eq`,
  `PaperLib.Biquandle.linearScalarYBE`,
  `PaperLib.Biquandle.not_isYBESolution_linearScalarYBE_of_ne_zero`: linear matrix and scalar
  biquandles and necessity of $(1 - \alpha)(1 - \beta) = 0$.
- `PaperLib.Biquandle.exists_nontrivial_isYBEBiquandle`,
  `PaperLib.Biquandle.exists_nontrivial_not_isYBESolution_linearScalar`,
  `PaperLib.Biquandle.exists_nontrivial_nondegenerate_bijective_not_typeI`: positive and negative
  `[Nontrivial]` witnesses.
-/

public section

namespace PaperLib.Biquandle

/-! ### Yang--Baxter $R$-Matrix Operators of a Biquandle -/

section YBEPair

variable {X : Type*} [Biquandle X]

/-- First component $R_1(x, y)$ of the Yang--Baxter $R$-matrix associated to a biquandle, defined
as the unique $u$ with $u_x = y$. -/
@[expose] noncomputable def ybeOp₁ (x y : X) : X := (underEquiv x).symm y

/-- Definitional unfolding of `PaperLib.Biquandle.ybeOp₁`. -/
theorem ybeOp₁_def (x y : X) : ybeOp₁ x y = (underEquiv x).symm y := rfl

/-- Second component $R_2(x, y) = x^{R_1(x, y)}$ of the Yang--Baxter $R$-matrix associated to a
biquandle. -/
@[expose] noncomputable def ybeOp₂ (x y : X) : X := overAct x (ybeOp₁ x y)

/-- Definitional unfolding of `PaperLib.Biquandle.ybeOp₂`. -/
theorem ybeOp₂_def (x y : X) : ybeOp₂ x y = overAct x ((underEquiv x).symm y) := rfl

/-- Expression of `PaperLib.Biquandle.ybeOp₂` in terms of `overAct` and
`PaperLib.Biquandle.ybeOp₁`. -/
theorem ybeOp₂_eq_overAct (x y : X) : ybeOp₂ x y = overAct x (ybeOp₁ x y) := rfl

/-- The Yang--Baxter $R$-matrix $R(x, y) = (R_1(x, y), R_2(x, y))$ associated to a biquandle. -/
@[expose] noncomputable def ybeOp (p : X × X) : X × X := (ybeOp₁ p.1 p.2, ybeOp₂ p.1 p.2)

/-- Definitional unfolding of `PaperLib.Biquandle.ybeOp`. -/
theorem ybeOp_def (p : X × X) : ybeOp p = (ybeOp₁ p.1 p.2, ybeOp₂ p.1 p.2) := rfl

/-- Pair evaluation formula for `PaperLib.Biquandle.ybeOp`. -/
theorem ybeOp_pair (x y : X) : ybeOp (x, y) = (ybeOp₁ x y, ybeOp₂ x y) := rfl

/-- First coordinate of `PaperLib.Biquandle.ybeOp p`. -/
@[simp, grind =] theorem fst_ybeOp (p : X × X) : (ybeOp p).1 = ybeOp₁ p.1 p.2 := rfl

/-- Second coordinate of `PaperLib.Biquandle.ybeOp p`. -/
@[simp, grind =] theorem snd_ybeOp (p : X × X) : (ybeOp p).2 = ybeOp₂ p.1 p.2 := rfl

/-- First component $\overline{R}_1(x, y)$ of the inverse Yang--Baxter $R$-matrix associated to a
biquandle, defined as the unique $u$ with $u^x = y$. -/
@[expose] noncomputable def ybeOpInv₁ (x y : X) : X := (overEquiv x).symm y

/-- Definitional unfolding of `PaperLib.Biquandle.ybeOpInv₁`. -/
theorem ybeOpInv₁_def (x y : X) : ybeOpInv₁ x y = (overEquiv x).symm y := rfl

/-- Second component $\overline{R}_2(x, y) = x_{\overline{R}_1(x, y)}$ of the inverse
Yang--Baxter $R$-matrix associated to a biquandle. -/
@[expose] noncomputable def ybeOpInv₂ (x y : X) : X := underAct x (ybeOpInv₁ x y)

/-- Definitional unfolding of `PaperLib.Biquandle.ybeOpInv₂`. -/
theorem ybeOpInv₂_def (x y : X) : ybeOpInv₂ x y = underAct x ((overEquiv x).symm y) := rfl

/-- Expression of `PaperLib.Biquandle.ybeOpInv₂` in terms of `underAct` and
`PaperLib.Biquandle.ybeOpInv₁`. -/
theorem ybeOpInv₂_eq_underAct (x y : X) : ybeOpInv₂ x y = underAct x (ybeOpInv₁ x y) := rfl

/-- The inverse Yang--Baxter $R$-matrix $\overline{R}(x, y) = (\overline{R}_1(x, y),
\overline{R}_2(x, y))$ associated to a biquandle. -/
@[expose]
noncomputable def ybeOpInv (p : X × X) : X × X := (ybeOpInv₁ p.1 p.2, ybeOpInv₂ p.1 p.2)

/-- Definitional unfolding of `PaperLib.Biquandle.ybeOpInv`. -/
theorem ybeOpInv_def (p : X × X) :
    ybeOpInv p = (ybeOpInv₁ p.1 p.2, ybeOpInv₂ p.1 p.2) := rfl

/-- Pair evaluation formula for `PaperLib.Biquandle.ybeOpInv`. -/
theorem ybeOpInv_pair (x y : X) : ybeOpInv (x, y) = (ybeOpInv₁ x y, ybeOpInv₂ x y) := rfl

/-- First coordinate of `PaperLib.Biquandle.ybeOpInv p`. -/
@[simp, grind =] theorem fst_ybeOpInv (p : X × X) : (ybeOpInv p).1 = ybeOpInv₁ p.1 p.2 := rfl

/-- Second coordinate of `PaperLib.Biquandle.ybeOpInv p`. -/
@[simp, grind =] theorem snd_ybeOpInv (p : X × X) : (ybeOpInv p).2 = ybeOpInv₂ p.1 p.2 := rfl

/-- Defining relation $(R_1(x, y))_x = y$. -/
@[simp, grind =] theorem underAct_ybeOp₁ (x y : X) : underAct (ybeOp₁ x y) x = y :=
  underAct_underEquiv_symm y x

/-- Cancellation $R_1(x, y_x) = y$. -/
@[simp, grind =] theorem ybeOp₁_underAct (x y : X) : ybeOp₁ x (underAct y x) = y :=
  underEquiv_symm_underAct y x

/-- Defining relation $(\overline{R}_1(x, y))^x = y$. -/
@[simp, grind =] theorem overAct_ybeOpInv₁ (x y : X) : overAct (ybeOpInv₁ x y) x = y :=
  overAct_overEquiv_symm y x

/-- Cancellation $\overline{R}_1(x, y^x) = y$. -/
@[simp, grind =] theorem ybeOpInv₁_overAct (x y : X) : ybeOpInv₁ x (overAct y x) = y :=
  overEquiv_symm_overAct y x

/-- First coordinate cancellation for `ybeOp (ybeOpInv (x, y))`. -/
@[simp, grind =] theorem ybeOp₁_ybeOpInv (x y : X) :
    ybeOp₁ (ybeOpInv₁ x y) (ybeOpInv₂ x y) = x := by simp [ybeOpInv₂_eq_underAct]
/-- Second coordinate cancellation for `ybeOp (ybeOpInv (x, y))`. -/
@[simp, grind =] theorem ybeOp₂_ybeOpInv (x y : X) :
    ybeOp₂ (ybeOpInv₁ x y) (ybeOpInv₂ x y) = y := by simp [ybeOp₂_eq_overAct]
/-- First coordinate cancellation for `ybeOpInv (ybeOp (x, y))`. -/
@[simp, grind =] theorem ybeOpInv₁_ybeOp (x y : X) :
    ybeOpInv₁ (ybeOp₁ x y) (ybeOp₂ x y) = x := by simp [ybeOp₂_eq_overAct]
/-- Second coordinate cancellation for `ybeOpInv (ybeOp (x, y))`. -/
@[simp, grind =] theorem ybeOpInv₂_ybeOp (x y : X) :
    ybeOpInv₂ (ybeOp₁ x y) (ybeOp₂ x y) = y := by simp [ybeOpInv₂_eq_underAct]
/-- Right inverse cancellation $R(\overline{R}(p)) = p$. -/
@[simp, grind =] theorem ybeOp_ybeOpInv (p : X × X) : ybeOp (ybeOpInv p) = p := by ext <;> simp
/-- Left inverse cancellation $\overline{R}(R(p)) = p$. -/
@[simp, grind =] theorem ybeOpInv_ybeOp (p : X × X) : ybeOpInv (ybeOp p) = p := by ext <;> simp

variable (X) in
/-- The Yang--Baxter $R$-matrix of a biquandle `X` packaged as a self-equivalence of `X × X`. -/
@[expose] noncomputable def ybeEquiv : X × X ≃ X × X where
  toFun := ybeOp
  invFun := ybeOpInv
  left_inv := ybeOpInv_ybeOp
  right_inv := ybeOp_ybeOpInv

/-- Evaluation of `PaperLib.Biquandle.ybeEquiv X` on `p`. -/
@[simp, grind =] theorem ybeEquiv_apply (p : X × X) : ybeEquiv X p = ybeOp p := rfl
/-- Evaluation of `(PaperLib.Biquandle.ybeEquiv X).symm` on `p`. -/
@[simp, grind =] theorem ybeEquiv_symm_apply (p : X × X) : (ybeEquiv X).symm p = ybeOpInv p := rfl
/-- Explicit pair formula for `PaperLib.Biquandle.ybeEquiv X (x, y)`. -/
theorem ybeEquiv_pair (x y : X) :
    ybeEquiv X (x, y) = ((underEquiv x).symm y, overAct x ((underEquiv x).symm y)) := rfl
/-- Explicit pair formula for `(PaperLib.Biquandle.ybeEquiv X).symm (x, y)`. -/
theorem ybeEquiv_symm_pair (x y : X) :
    (ybeEquiv X).symm (x, y) = ((overEquiv x).symm y, underAct x ((overEquiv x).symm y)) := rfl
/-- Function coercion of `PaperLib.Biquandle.ybeEquiv X` is `PaperLib.Biquandle.ybeOp`. -/
theorem coe_ybeEquiv : ⇑(ybeEquiv X) = ybeOp := rfl
/-- Function coercion of `(PaperLib.Biquandle.ybeEquiv X).symm` is `PaperLib.Biquandle.ybeOpInv`. -/
theorem coe_ybeEquiv_symm : ⇑(ybeEquiv X).symm = ybeOpInv := rfl
/-- Left component map `YangBaxter.ybeLeft` of `PaperLib.Biquandle.ybeOp`. -/
@[simp, grind =] theorem ybeLeft_ybeOp (x y : X) :
    YangBaxter.ybeLeft (ybeOp (X := X)) x y = ybeOp₁ x y := rfl
/-- Right component map `YangBaxter.ybeRight` of `PaperLib.Biquandle.ybeOp`. -/
@[simp, grind =] theorem ybeRight_ybeOp (y x : X) :
    YangBaxter.ybeRight (ybeOp (X := X)) y x = ybeOp₂ x y := rfl

/-- For every `x : X`, $y \mapsto R_1(x, y)$ is bijective. -/
theorem bijective_ybeOp₁ (x : X) : Function.Bijective (fun y ↦ ybeOp₁ x y) :=
  (underEquiv x).symm.bijective

/-- For every `y : X`, $x \mapsto R_2(x, y)$ is bijective. -/
theorem bijective_ybeOp₂ (y : X) : Function.Bijective (fun x ↦ ybeOp₂ x y) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun v ↦ ((switchEquiv X).symm (y, v)).1, fun x ↦ ?_, fun v ↦ ?_⟩
  · have hsw : switchEquiv X (x, ybeOp₁ x y) = (y, ybeOp₂ x y) := by
      simp [switchEquiv_apply, ybeOp₂_eq_overAct]
    have hinj := congrArg (switchEquiv X).symm hsw
    rw [Equiv.symm_apply_apply] at hinj
    exact (congrArg Prod.fst hinj).symm
  · set p := (switchEquiv X).symm (y, v)
    have h1 : underAct p.2 p.1 = y := underAct_switchEquiv_symm (y, v)
    have h2 : overAct p.1 p.2 = v := overAct_switchEquiv_symm (y, v)
    have hu : ybeOp₁ p.1 y = p.2 := by rw [← h1, ybeOp₁_underAct]
    change ybeOp₂ p.1 y = v
    rw [ybeOp₂_eq_overAct, hu]
    exact h2

/-- The Yang--Baxter $R$-matrix `PaperLib.Biquandle.ybeOp` is bijective on `X × X`. -/
theorem bijective_ybeOp : Function.Bijective (ybeOp (X := X)) :=
  (ybeEquiv X).bijective

/-- Fixed-point characterization `ybeOp (x, y) = (x, y)` in terms of `underAct` and `overAct`. -/
theorem ybeOp_eq_self_iff (x y : X) :
    ybeOp (x, y) = (x, y) ↔ underAct x x = y ∧ overAct x x = y := by
  constructor
  · intro h
    have h1 : ybeOp₁ x y = x := congrArg Prod.fst h
    have h2 : ybeOp₂ x y = y := congrArg Prod.snd h
    exact ⟨by calc underAct x x = underAct (ybeOp₁ x y) x := by rw [h1]
        _ = y := underAct_ybeOp₁ x y,
      by calc overAct x x = overAct x (ybeOp₁ x y) := by rw [h1]
        _ = ybeOp₂ x y := rfl
        _ = y := h2⟩
  · rintro ⟨rfl, _⟩
    ext <;> simp [ybeOp₂_eq_overAct, diag_eq x]

/-- Diagonal fixed-point identity $R(x, x_x) = (x, x_x)$. -/
theorem ybeOp_diag_underAct (x : X) : ybeOp (x, underAct x x) = (x, underAct x x) :=
  (ybeOp_eq_self_iff x (underAct x x)).mpr ⟨rfl, diag_eq x⟩

/-- Unique left fixed-point property: for every `a : X`, there is a unique `x : X` with
$R(x, a) = (x, a)$. -/
theorem exists_unique_ybeOp_fix_left (a : X) : ∃! x : X, ybeOp (x, a) = (x, a) := by
  refine ⟨(diagEquiv X).symm a,
    (ybeOp_eq_self_iff _ a).mpr ⟨underAct_diagEquiv_symm a, overAct_diagEquiv_symm a⟩,
    fun x hx ↦ ?_⟩
  exact (diagEquiv X).injective (by
    rw [diagEquiv_apply, Equiv.apply_symm_apply, ((ybeOp_eq_self_iff x a).mp hx).2])

/-- Unique right fixed-point property: for every `a : X`, there is a unique `y : X` with
$R(a, y) = (a, y)$. -/
theorem exists_unique_ybeOp_fix_right (a : X) : ∃! y : X, ybeOp (a, y) = (a, y) :=
  ⟨underAct a a, ybeOp_diag_underAct a, fun y hy ↦ ((ybeOp_eq_self_iff a y).mp hy).1.symm⟩

/-- For every biquandle `X`, `PaperLib.Biquandle.ybeOp` is a set-theoretic solution of the
Yang--Baxter equation. -/
theorem isYBESolution_ybeOp : YangBaxter.IsYBESolution (ybeOp (X := X)) := by
  rw [YangBaxter.isYBESolution_iff_forall]
  intro a b c
  set z := ybeOp₁ a b
  set y := ybeOp₁ z (ybeOp₁ (overAct a z) c)
  have hb : b = underAct z a := (underAct_ybeOp₁ a b).symm
  have hc : c = underAct (underAct y z) (overAct a z) := by
    have h1 : underAct (ybeOp₁ (overAct a z) c) (overAct a z) = c := underAct_ybeOp₁ _ c
    have h2 : underAct y z = ybeOp₁ (overAct a z) c := underAct_ybeOp₁ z _
    rw [h2, h1]
  rw [hb, hc]
  have hy1 : ybeOp₁ (underAct z a) (underAct (underAct y z) (overAct a z)) = underAct y a := by
    rw [← exchange_under_under y a z, ybeOp₁_underAct]
  have hy2 : ybeOp₂ (underAct z a) (underAct (underAct y z) (overAct a z)) =
      underAct (overAct z y) (overAct a y) := by
    rw [ybeOp₂_eq_overAct, hy1, exchange_over_under z y a]
  have hy3 : ybeOp₁ (overAct a y) (underAct (overAct z y) (overAct a y)) = overAct z y :=
    ybeOp₁_underAct _ _
  have hy4 : ybeOp₂ (overAct a y) (underAct (overAct z y) (overAct a y)) =
      overAct (overAct a z) (underAct y z) := by
    rw [ybeOp₂_eq_overAct, hy3, exchange_over_over a y z]
  have hlhs : YangBaxter.map12 (ybeOp (X := X)) (YangBaxter.map23 (ybeOp (X := X))
      (YangBaxter.map12 (ybeOp (X := X))
        (a, underAct z a, underAct (underAct y z) (overAct a z)))) =
      (y, overAct z y, overAct (overAct a z) (underAct y z)) := by
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, ybeOp_pair]
    rw [ybeOp₁_underAct, ybeOp₂_eq_overAct, ybeOp₁_underAct, ybeOp₁_underAct, ybeOp₁_underAct,
      ybeOp₂_eq_overAct, ybeOp₁_underAct, ybeOp₂_eq_overAct, ybeOp₁_underAct]
  have hrhs : YangBaxter.map23 (ybeOp (X := X)) (YangBaxter.map12 (ybeOp (X := X))
      (YangBaxter.map23 (ybeOp (X := X))
        (a, underAct z a, underAct (underAct y z) (overAct a z)))) =
      (y, overAct z y, overAct (overAct a z) (underAct y z)) := by
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, ybeOp_pair]
    rw [hy1, hy2, ybeOp₁_underAct, ybeOp₂_eq_overAct, ybeOp₁_underAct, hy3, hy4]
  exact hlhs.trans hrhs.symm

/-- For every biquandle `X`, `PaperLib.Biquandle.ybeOp` is a non-degenerate set-theoretic solution
of the Yang--Baxter equation. -/
theorem isNondegenerateYBESolution_ybeOp :
    YangBaxter.IsNondegenerateYBESolution (ybeOp (X := X)) :=
  (YangBaxter.isNondegenerateYBESolution_iff (ybeOp (X := X))).mpr
    ⟨isYBESolution_ybeOp, bijective_ybeOp₁, bijective_ybeOp₂⟩

end YBEPair

namespace BiquandleHom

variable {X Y : Type*} [Biquandle X] [Biquandle Y]

/-- Every biquandle homomorphism commutes with `PaperLib.Biquandle.ybeOp₁`. -/
@[simp, grind =] theorem map_ybeOp₁ (f : BiquandleHom X Y) (x y : X) :
    f (ybeOp₁ x y) = ybeOp₁ (f x) (f y) := by
  have h := f.map_underEquiv_symm y x; simpa only [ybeOp₁_def] using h
/-- Every biquandle homomorphism commutes with `PaperLib.Biquandle.ybeOp₂`. -/
@[simp, grind =] theorem map_ybeOp₂ (f : BiquandleHom X Y) (x y : X) :
    f (ybeOp₂ x y) = ybeOp₂ (f x) (f y) := by simp [ybeOp₂_eq_overAct]
/-- Every biquandle homomorphism commutes with `PaperLib.Biquandle.ybeOp`. -/
theorem map_ybeOp (f : BiquandleHom X Y) (p : X × X) :
    (f (ybeOp p).1, f (ybeOp p).2) = ybeOp (f p.1, f p.2) := by simp [ybeOp_pair]
/-- Every biquandle homomorphism commutes with `PaperLib.Biquandle.ybeOpInv₁`. -/
@[simp, grind =] theorem map_ybeOpInv₁ (f : BiquandleHom X Y) (x y : X) :
    f (ybeOpInv₁ x y) = ybeOpInv₁ (f x) (f y) := by
  have h := f.map_overEquiv_symm y x; simpa only [ybeOpInv₁_def] using h
/-- Every biquandle homomorphism commutes with `PaperLib.Biquandle.ybeOpInv₂`. -/
@[simp, grind =] theorem map_ybeOpInv₂ (f : BiquandleHom X Y) (x y : X) :
    f (ybeOpInv₂ x y) = ybeOpInv₂ (f x) (f y) := by simp [ybeOpInv₂_eq_underAct]
/-- Every biquandle homomorphism commutes with `PaperLib.Biquandle.ybeOpInv`. -/
theorem map_ybeOpInv (f : BiquandleHom X Y) (p : X × X) :
    (f (ybeOpInv p).1, f (ybeOpInv p).2) = ybeOpInv (f p.1, f p.2) := by simp [ybeOpInv_pair]

end BiquandleHom

namespace BiquandleEquiv

variable {X Y : Type*} [Biquandle X] [Biquandle Y]

/-- Every biquandle equivalence commutes with `PaperLib.Biquandle.ybeOp₁`. -/
@[simp, grind =] theorem map_ybeOp₁ (e : BiquandleEquiv X Y) (x y : X) :
    e (ybeOp₁ x y) = ybeOp₁ (e x) (e y) := e.toBiquandleHom.map_ybeOp₁ x y
/-- Every biquandle equivalence commutes with `PaperLib.Biquandle.ybeOp₂`. -/
@[simp, grind =] theorem map_ybeOp₂ (e : BiquandleEquiv X Y) (x y : X) :
    e (ybeOp₂ x y) = ybeOp₂ (e x) (e y) := e.toBiquandleHom.map_ybeOp₂ x y
/-- Every biquandle equivalence commutes with `PaperLib.Biquandle.ybeOp`. -/
theorem map_ybeOp (e : BiquandleEquiv X Y) (p : X × X) :
    (e (ybeOp p).1, e (ybeOp p).2) = ybeOp (e p.1, e p.2) := e.toBiquandleHom.map_ybeOp p
/-- Every biquandle equivalence commutes with `PaperLib.Biquandle.ybeOpInv₁`. -/
@[simp, grind =] theorem map_ybeOpInv₁ (e : BiquandleEquiv X Y) (x y : X) :
    e (ybeOpInv₁ x y) = ybeOpInv₁ (e x) (e y) := e.toBiquandleHom.map_ybeOpInv₁ x y
/-- Every biquandle equivalence commutes with `PaperLib.Biquandle.ybeOpInv₂`. -/
@[simp, grind =] theorem map_ybeOpInv₂ (e : BiquandleEquiv X Y) (x y : X) :
    e (ybeOpInv₂ x y) = ybeOpInv₂ (e x) (e y) := e.toBiquandleHom.map_ybeOpInv₂ x y
/-- Every biquandle equivalence commutes with `PaperLib.Biquandle.ybeOpInv`. -/
theorem map_ybeOpInv (e : BiquandleEquiv X Y) (p : X × X) :
    (e (ybeOpInv p).1, e (ybeOpInv p).2) = ybeOpInv (e p.1, e p.2) :=
  e.toBiquandleHom.map_ybeOpInv p

end BiquandleEquiv

/-! ### Yang--Baxter Biquandle Solutions and Equivalence with Biquandles -/

section YBECharacterization

variable {X : Type*}

/-- Predicate asserting that $r : X \times X \to X \times X$ is a **Yang--Baxter biquandle
operator**: a non-degenerate, bijective set-theoretic solution of the Yang--Baxter equation
satisfying the left Type~I condition $\forall a,\ \exists! x,\ r(x, a) = (x, a)$. -/
@[expose] def IsYBEBiquandle (r : X × X → X × X) : Prop :=
  YangBaxter.IsNondegenerateYBESolution r ∧ Function.Bijective r ∧
    ∀ a : X, ∃! x : X, r (x, a) = (x, a)

/-- Definitional unfolding of `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem isYBEBiquandle_def (r : X × X → X × X) :
    IsYBEBiquandle r =
      (YangBaxter.IsNondegenerateYBESolution r ∧ Function.Bijective r ∧
        ∀ a : X, ∃! x : X, r (x, a) = (x, a)) := rfl

/-- Characterization of `PaperLib.Biquandle.IsYBEBiquandle`. -/
@[grind =] theorem isYBEBiquandle_iff (r : X × X → X × X) :
    IsYBEBiquandle r ↔
      YangBaxter.IsNondegenerateYBESolution r ∧ Function.Bijective r ∧
        ∀ a : X, ∃! x : X, r (x, a) = (x, a) := Iff.rfl

/-- Alternative right-handed Type~I condition on $r : X \times X \to X \times X$:
$\forall a,\ \exists! y,\ r(a, y) = (a, y)$. -/
@[expose] def IsAltTypeIYBERel (r : X × X → X × X) : Prop :=
  ∀ a : X, ∃! y : X, r (a, y) = (a, y)

/-- Definitional unfolding of `PaperLib.Biquandle.IsAltTypeIYBERel`. -/
theorem isAltTypeIYBERel_def (r : X × X → X × X) :
    IsAltTypeIYBERel r = (∀ a : X, ∃! y : X, r (a, y) = (a, y)) := rfl

/-- Characterization of `PaperLib.Biquandle.IsAltTypeIYBERel`. -/
@[grind =] theorem isAltTypeIYBERel_iff (r : X × X → X × X) :
    IsAltTypeIYBERel r ↔ ∀ a : X, ∃! y : X, r (a, y) = (a, y) := Iff.rfl

/-- Non-degeneracy projection from `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem IsYBEBiquandle.isNondegenerateYBESolution {r : X × X → X × X} (hr : IsYBEBiquandle r) :
    YangBaxter.IsNondegenerateYBESolution r := hr.1

/-- Yang--Baxter equation projection from `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem IsYBEBiquandle.isYBESolution {r : X × X → X × X} (hr : IsYBEBiquandle r) :
    YangBaxter.IsYBESolution r := ((YangBaxter.isNondegenerateYBESolution_iff r).mp hr.1).1

/-- Bijectivity projection from `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem IsYBEBiquandle.bijective {r : X × X → X × X} (hr : IsYBEBiquandle r) :
    Function.Bijective r := hr.2.1

/-- Left-invertibility projection from `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem IsYBEBiquandle.bijective_ybeLeft {r : X × X → X × X} (hr : IsYBEBiquandle r) (x : X) :
    Function.Bijective (YangBaxter.ybeLeft r x) :=
  ((YangBaxter.isNondegenerateYBESolution_iff r).mp hr.1).2.1 x

/-- Right-invertibility projection from `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem IsYBEBiquandle.bijective_ybeRight {r : X × X → X × X} (hr : IsYBEBiquandle r) (y : X) :
    Function.Bijective (YangBaxter.ybeRight r y) :=
  ((YangBaxter.isNondegenerateYBESolution_iff r).mp hr.1).2.2 y

/-- Left Type~I projection from `PaperLib.Biquandle.IsYBEBiquandle`. -/
theorem IsYBEBiquandle.exists_unique_fix_left {r : X × X → X × X} (hr : IsYBEBiquandle r)
    (a : X) : ∃! x : X, r (x, a) = (x, a) := hr.2.2 a

/-- On an arbitrary type (without finiteness), for any non-degenerate Yang--Baxter solution `r`,
the left Type~I condition $\forall a,\ \exists! x,\ r(x, a) = (x, a)$ holds if and only if the
right Type~I condition `IsAltTypeIYBERel r` ($\forall a,\ \exists! y,\ r(a, y) = (a, y)$) holds. -/
theorem typeI_left_iff_typeI_right {r : X × X → X × X}
    (hr : YangBaxter.IsNondegenerateYBESolution r) :
    (∀ a : X, ∃! x : X, r (x, a) = (x, a)) ↔ IsAltTypeIYBERel r := by
  obtain ⟨hybe0, hLbij, hRbij⟩ := (YangBaxter.isNondegenerateYBESolution_iff r).mp hr
  have hybe := (YangBaxter.isYBESolution_iff_forall r).mp hybe0
  constructor
  · intro hL x
    obtain ⟨y, hy1⟩ := (hLbij x).2 x
    set a := (r (x, y)).2
    have hxy : r (x, y) = (x, a) := Prod.ext hy1 rfl
    obtain ⟨w, hw, _⟩ := hL x
    have heq := hybe w x y
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, hw, hxy] at heq
    have hra : r (x, a) = (x, a) :=
      Prod.ext (congrArg (fun t : X × X × X ↦ t.2.1) heq).symm
        (congrArg (fun t : X × X × X ↦ t.2.2) heq).symm
    have hya : y = a := (hLbij x).1 (hy1.trans (congrArg Prod.fst hra).symm)
    exact ⟨y, hya ▸ hxy, fun y' hy' ↦ (hLbij x).1 ((congrArg Prod.fst hy').trans hy1.symm)⟩
  · intro hR a
    obtain ⟨x, hx2⟩ := (hRbij a).2 a
    set b := (r (x, a)).1
    have hxa : r (x, a) = (b, a) := Prod.ext rfl hx2
    obtain ⟨w, hw, _⟩ := hR a
    have heq := hybe x a w
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, hw, hxa] at heq
    have hrb : r (b, a) = (b, a) :=
      Prod.ext (congrArg (fun t : X × X × X ↦ t.1) heq)
        (congrArg (fun t : X × X × X ↦ t.2.1) heq)
    have hbx : b = x := (hRbij a).1 ((congrArg Prod.snd hrb).trans hx2.symm)
    exact ⟨x, hbx ▸ hxa, fun x' hx' ↦ (hRbij a).1 ((congrArg Prod.snd hx').trans hx2.symm)⟩

/-- Alternative characterization of `PaperLib.Biquandle.IsYBEBiquandle` replacing left Type~I by
right Type~I `IsAltTypeIYBERel`. -/
theorem isYBEBiquandle_iff_alt (r : X × X → X × X) :
    IsYBEBiquandle r ↔
      YangBaxter.IsNondegenerateYBESolution r ∧ Function.Bijective r ∧ IsAltTypeIYBERel r := by
  rw [isYBEBiquandle_iff]
  exact and_congr_right fun hnd ↦ and_congr_right fun _ ↦ typeI_left_iff_typeI_right hnd

/-- Every biquandle `X` yields a Yang--Baxter biquandle operator `PaperLib.Biquandle.ybeOp`. -/
theorem isYBEBiquandle_ybeOp (X : Type*) [Biquandle X] : IsYBEBiquandle (ybeOp (X := X)) :=
  ⟨isNondegenerateYBESolution_ybeOp, bijective_ybeOp, exists_unique_ybeOp_fix_left⟩

/-- Constructs a `Biquandle X` instance from a Yang--Baxter biquandle operator
`r : X × X → X × X` (`hr : IsYBEBiquandle r`) on an arbitrary carrier type `X`. -/
@[expose, instance_reducible]
noncomputable def toBiquandleOfYBE (r : X × X → X × X) (hr : IsYBEBiquandle r) : Biquandle X where
  overAct x y := (r (x, (Equiv.ofBijective (YangBaxter.ybeLeft r x)
    (hr.bijective_ybeLeft x)).symm y)).2
  underAct y x := (Equiv.ofBijective (YangBaxter.ybeLeft r x)
    (hr.bijective_ybeLeft x)).symm y
  isBiquandle := by
    let eL : X → (X ≃ X) := fun x ↦
      Equiv.ofBijective (YangBaxter.ybeLeft r x) (hr.bijective_ybeLeft x)
    let eR : X → (X ≃ X) := fun y ↦
      Equiv.ofBijective (YangBaxter.ybeRight r y) (hr.bijective_ybeRight y)
    let eAll : X × X ≃ X × X := Equiv.ofBijective r hr.bijective
    let uAct : X → X → X := fun y x ↦ (eL x).symm y
    let oAct : X → X → X := fun x y ↦ (r (x, uAct y x)).2
    have hru : ∀ x y : X, r (x, uAct y x) = (y, oAct x y) := fun x y ↦
      Prod.ext ((eL x).apply_symm_apply y) rfl
    have hdiag : ∀ x : X, oAct x x = uAct x x := fun x ↦ by
      set y := uAct x x
      set a := (r (x, y)).2
      have hy1 : (r (x, y)).1 = x := (eL x).apply_symm_apply x
      have hxy : r (x, y) = (x, a) := Prod.ext hy1 rfl
      obtain ⟨w, hw, _⟩ := hr.exists_unique_fix_left x
      have hybe := (YangBaxter.isYBESolution_iff_forall r).mp hr.isYBESolution w x y
      simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, hw, hxy] at hybe
      have hra : (r (x, a)).1 = x := (congrArg (fun t : X × X × X ↦ t.2.1) hybe).symm
      exact (hr.bijective_ybeLeft x).1 (hra.trans hy1.symm)
    have ho_bij : ∀ y : X, Function.Bijective (fun x ↦ oAct x y) := fun y ↦ by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun v ↦ (eAll.symm (y, v)).1, fun x ↦ ?_,
        fun v ↦ ?_⟩
      · have hinv := congrArg eAll.symm (hru x y)
        change eAll.symm (eAll (x, uAct y x)) = eAll.symm (y, oAct x y) at hinv
        rw [Equiv.symm_apply_apply] at hinv
        exact (congrArg Prod.fst hinv).symm
      · have happ : r (eAll.symm (y, v)) = (y, v) := eAll.apply_symm_apply (y, v)
        have h1 : (r (eAll.symm (y, v))).1 = y := congrArg Prod.fst happ
        have hu : uAct y (eAll.symm (y, v)).1 = (eAll.symm (y, v)).2 :=
          (eL _).symm_apply_eq.mpr h1.symm
        change (r ((eAll.symm (y, v)).1, uAct y (eAll.symm (y, v)).1)).2 = v
        rw [hu]
        exact congrArg Prod.snd happ
    have hu_bij : ∀ x : X, Function.Bijective (fun y ↦ uAct y x) := fun x ↦ (eL x).symm.bijective
    have hsw_bij : Function.Bijective (fun p : X × X ↦ (uAct p.2 p.1, oAct p.1 p.2)) := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun p ↦ ((eR p.1).symm p.2, (r ((eR p.1).symm p.2, p.1)).1), ?_, ?_⟩
      · rintro ⟨x, y⟩
        have hx : (eR (uAct y x)).symm (oAct x y) = x :=
          (eR (uAct y x)).symm_apply_eq.mpr (congrArg Prod.snd (hru x y)).symm
        refine Prod.ext hx ?_
        change (r ((eR (uAct y x)).symm (oAct x y), uAct y x)).1 = y
        rw [hx]
        exact congrArg Prod.fst (hru x y)
      · rintro ⟨a, b⟩
        set x := (eR a).symm b
        have hb : (r (x, a)).2 = b := (eR a).apply_symm_apply b
        have hua : uAct (r (x, a)).1 x = a := (eL x).symm_apply_apply a
        refine Prod.ext hua ?_
        change (r (x, uAct (r (x, a)).1 x)).2 = b
        rw [hua]
        exact hb
    have hexch_aux : ∀ x y z : X,
        oAct (oAct x y) (oAct z y) = oAct (oAct x z) (uAct y z) ∧
        uAct (oAct z y) (oAct x y) = oAct (uAct z x) (uAct y x) ∧
        uAct (uAct y x) (uAct z x) = uAct (uAct y z) (oAct x z) := by
      intro x y z
      have hybe := (YangBaxter.isYBESolution_iff_forall r).mp hr.isYBESolution
        x (uAct z x) (uAct (uAct y z) (oAct x z))
      simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, hru] at hybe
      set qs := r (uAct z x, uAct (uAct y z) (oAct x z))
      have hq1 : qs.1 = uAct y x := by
        have h1 : (eL x) qs.1 = y := (congrArg (fun t : X × X × X ↦ t.1) hybe).symm
        exact ((eL x).symm_apply_eq.mpr h1.symm).symm
      have hq2 : qs.2 = uAct (oAct z y) (oAct x y) := by
        have h2 : (r ((r (x, qs.1)).2, qs.2)).1 = oAct z y :=
          (congrArg (fun t : X × X × X ↦ t.2.1) hybe).symm
        have hr1 : r (x, qs.1) = (y, oAct x y) := by rw [hq1, hru]
        rw [hr1] at h2
        exact ((eL (oAct x y)).symm_apply_eq.mpr h2.symm).symm
      have h3 : oAct (oAct x z) (uAct y z) = oAct (oAct x y) (oAct z y) := by
        have h3raw := congrArg (fun t : X × X × X ↦ t.2.2) hybe
        have hr1 : r (x, qs.1) = (y, oAct x y) := by rw [hq1, hru]
        have hr2 : r (oAct x y, qs.2) = (oAct z y, oAct (oAct x y) (oAct z y)) := by
          rw [hq2, hru]
        change (r (oAct x z, uAct (uAct y z) (oAct x z))).2 = (r ((r (x, qs.1)).2, qs.2)).2 at h3raw
        rwa [hr1, hr2, hru] at h3raw
      have hrs : r (uAct z x, uAct (uAct y z) (oAct x z)) =
          (uAct y x, uAct (oAct z y) (oAct x y)) := Prod.ext hq1 hq2
      have hfst : uAct (uAct y x) (uAct z x) = uAct (uAct y z) (oAct x z) :=
        (eL (uAct z x)).symm_apply_eq.mpr (congrArg Prod.fst hrs).symm
      have hsnd : oAct (uAct z x) (uAct y x) = uAct (oAct z y) (oAct x y) := by
        have hru' : r (uAct z x, uAct (uAct y x) (uAct z x)) =
            (uAct y x, oAct (uAct z x) (uAct y x)) := hru (uAct z x) (uAct y x)
        rw [hfst] at hru'
        exact congrArg Prod.snd (hru'.symm.trans hrs)
      exact ⟨h3.symm, hsnd.symm, hfst⟩
    exact ⟨hdiag, ⟨ho_bij, hu_bij, hsw_bij⟩,
      ⟨fun x y z ↦ (hexch_aux x y z).1,
        fun x y z ↦ (hexch_aux z y x).2.1,
        fun x y z ↦ (hexch_aux y x z).2.2⟩⟩

/-- Evaluating `PaperLib.Biquandle.ybeOp` on the biquandle `toBiquandleOfYBE r hr` recovers `r`. -/
@[simp] theorem toBiquandleOfYBE_ybeOp (r : X × X → X × X) (hr : IsYBEBiquandle r) :
    @ybeOp X (toBiquandleOfYBE r hr) = r := by
  let eL : X → (X ≃ X) := fun x ↦
    Equiv.ofBijective (YangBaxter.ybeLeft r x) (hr.bijective_ybeLeft x)
  have h1 : ∀ x y : X, (@underEquiv X (toBiquandleOfYBE r hr) x).symm y = (r (x, y)).1 := by
    intro x y
    apply (@underEquiv X (toBiquandleOfYBE r hr) x).injective
    rw [Equiv.apply_symm_apply]
    change y = (eL x).symm (eL x y)
    exact ((eL x).symm_apply_apply y).symm
  ext ⟨x, y⟩
  · exact h1 x y
  · change (@toBiquandleOfYBE X r hr).overAct x
      ((@underEquiv X (toBiquandleOfYBE r hr) x).symm y) = (r (x, y)).2
    rw [h1 x y]
    change (r (x, (eL x).symm (eL x y))).2 = (r (x, y)).2
    rw [(eL x).symm_apply_apply y]

/-- A map $r : X \times X \to X \times X$ satisfies `IsYBEBiquandle r` if and only if it is the
Yang--Baxter $R$-matrix `PaperLib.Biquandle.ybeOp` of some biquandle structure on `X`. -/
theorem isYBEBiquandle_iff_exists_biquandle (r : X × X → X × X) :
    IsYBEBiquandle r ↔ ∃ inst : Biquandle X, @ybeOp X inst = r :=
  ⟨fun hr ↦ ⟨toBiquandleOfYBE r hr, toBiquandleOfYBE_ybeOp r hr⟩,
    fun ⟨inst, h⟩ ↦ h ▸ @isYBEBiquandle_ybeOp X inst⟩

/-- Uniqueness of the biquandle structure realizing a given Yang--Baxter $R$-matrix: two
biquandle structures on `X` with the same `PaperLib.Biquandle.ybeOp` are identical. -/
theorem biquandle_ext_ybeOp {inst₁ inst₂ : Biquandle X}
    (h : @ybeOp X inst₁ = @ybeOp X inst₂) : inst₁ = inst₂ := by
  have hu : inst₁.underAct = inst₂.underAct := by
    funext y x
    have hy : @ybeOp₁ X inst₁ x (inst₁.underAct y x) = @ybeOp₁ X inst₂ x (inst₁.underAct y x) :=
      congrArg Prod.fst (congrFun h (x, inst₁.underAct y x))
    rw [@ybeOp₁_underAct X inst₁ x y] at hy
    have hy2 := congrArg (fun t ↦ @underAct X inst₂ t x) hy
    rw [@underAct_ybeOp₁ X inst₂ x (inst₁.underAct y x)] at hy2
    exact hy2.symm
  have ho : inst₁.overAct = inst₂.overAct := by
    funext x u
    have h2 : @ybeOp₂ X inst₁ x (inst₁.underAct u x) =
        @ybeOp₂ X inst₂ x (inst₁.underAct u x) :=
      congrArg Prod.snd (congrFun h (x, inst₁.underAct u x))
    rw [@ybeOp₂_eq_overAct X inst₁, @ybeOp₁_underAct X inst₁, hu,
      @ybeOp₂_eq_overAct X inst₂, @ybeOp₁_underAct X inst₂] at h2
    exact h2
  cases inst₁; cases inst₂; cases hu; cases ho; rfl

end YBECharacterization

/-! ### Wada Group Biquandles -/

/-- Type wrapper equipping a group `G` with **Wada's biquandle** ($x^y = x y^{-2}$,
$y_x = x y^{-1} x^{-1}$), whose Yang--Baxter $R$-matrix is
$R(x, y) = (x^{-1} y^{-1} x,\; y^2 x)$. -/
@[ext]
structure Wada (G : Type*) [Group G] where
  /-- Wraps an element of `G` into `PaperLib.Biquandle.Wada G`. -/
  ofVal ::
  /-- Extracts the underlying element of `G`. -/
  val : G

namespace Wada

variable {G : Type*} [Group G]

/-- Extracting `val` after `ofVal` returns the original element of `G`. -/
@[simp] theorem val_ofVal (g : G) : (ofVal g : Wada G).val = g := rfl
/-- Wrapping `val` in `ofVal` recovers the element of `Wada G`. -/
@[simp] theorem ofVal_val (x : Wada G) : ofVal x.val = x := rfl

variable (G) in
/-- Canonical bijection between `PaperLib.Biquandle.Wada G` and `G`. -/
@[expose] def equiv : Wada G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Wada.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : Wada G) : equiv G x = x.val := rfl
/-- Evaluation of `(Wada.equiv).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofVal g := rfl

/-- `Wada G` is nonempty. -/
instance instNonempty : Nonempty (Wada G) := ⟨ofVal 1⟩
/-- `Wada G` is inhabited by `ofVal 1`. -/
instance instInhabited : Inhabited (Wada G) := ⟨ofVal 1⟩
/-- `Wada G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (Wada G) :=
  (equiv G).symm.injective.nontrivial
/-- `Wada G` is finite whenever `G` is finite. -/
instance instFinite [Finite G] : Finite (Wada G) := Finite.of_equiv G (equiv G).symm
/-- `Fintype` instance on `Wada G` inherited from `G`. -/
instance instFintype [Fintype G] : Fintype (Wada G) := Fintype.ofEquiv G (equiv G).symm
/-- `DecidableEq` instance on `Wada G` inherited from `G`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (Wada G) := (equiv G).decidableEq

/-- Wada biquandle structure on `PaperLib.Biquandle.Wada G`. -/
instance instBiquandle : Biquandle (Wada G) where
  overAct x y := ofVal (x.val * (y.val ^ 2)⁻¹)
  underAct y x := ofVal (x.val * y.val⁻¹ * x.val⁻¹)
  isBiquandle := by
    refine ⟨fun x ↦ Wada.ext (by dsimp; simp only [sq]; group),
      ⟨fun y ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun x ↦ ofVal (x.val * y.val ^ 2),
            fun x ↦ Wada.ext (by dsimp; group),
            fun x ↦ Wada.ext (by dsimp; group)⟩,
        fun x ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun y ↦ ofVal (x.val⁻¹ * y.val⁻¹ * x.val),
            fun y ↦ Wada.ext (by dsimp; group),
            fun y ↦ Wada.ext (by dsimp; group)⟩,
        Function.bijective_iff_has_inverse.mpr
          ⟨fun p ↦ (ofVal ((p.1.val ^ 2)⁻¹ * p.2.val),
              ofVal (p.2.val⁻¹ * p.1.val⁻¹ * p.2.val)),
            fun ⟨x, y⟩ ↦ Prod.ext
              (Wada.ext (by dsimp; simp only [sq]; group))
              (Wada.ext (by dsimp; simp only [sq]; group)),
            fun ⟨u, v⟩ ↦ Prod.ext
              (Wada.ext (by dsimp; simp only [sq]; group))
              (Wada.ext (by dsimp; simp only [sq]; group))⟩⟩,
      ⟨fun x y z ↦ Wada.ext (by dsimp; simp only [sq]; group),
        fun x y z ↦ Wada.ext (by dsimp; simp only [sq]; group),
        fun x y z ↦ Wada.ext (by dsimp; simp only [sq]; group)⟩⟩

/-- Formula for `overAct` on `Wada G`. -/
@[simp, grind =] theorem overAct_eq (x y : Wada G) :
    overAct x y = ofVal (x.val * (y.val ^ 2)⁻¹) := rfl
/-- Formula for `underAct` on `Wada G`. -/
@[simp, grind =] theorem underAct_eq (y x : Wada G) :
    underAct y x = ofVal (x.val * y.val⁻¹ * x.val⁻¹) := rfl

/-- First $R$-matrix component of `PaperLib.Biquandle.Wada G`: $R_1(x, y) = x^{-1} y^{-1} x$. -/
@[simp, grind =] theorem ybeOp₁_eq (x y : Wada G) :
    ybeOp₁ x y = ofVal (x.val⁻¹ * y.val⁻¹ * x.val) := by
  apply (underEquiv x).injective
  rw [underEquiv_apply, underAct_ybeOp₁]
  ext; simp

/-- Second $R$-matrix component of `PaperLib.Biquandle.Wada G`: $R_2(x, y) = y^2 x$. -/
@[simp, grind =] theorem ybeOp₂_eq (x y : Wada G) :
    ybeOp₂ x y = ofVal (y.val ^ 2 * x.val) := by
  rw [ybeOp₂_eq_overAct, ybeOp₁_eq]
  ext; simp only [overAct_eq, val_ofVal, sq]; group; rw [zpow_two]

/-- Yang--Baxter $R$-matrix of `PaperLib.Biquandle.Wada G`: $R(x, y) = (x^{-1} y^{-1} x, y^2 x)$. -/
@[simp, grind =] theorem ybeOp_eq (x y : Wada G) :
    ybeOp (x, y) = (ofVal (x.val⁻¹ * y.val⁻¹ * x.val), ofVal (y.val ^ 2 * x.val)) :=
  Prod.ext (ybeOp₁_eq x y) (ybeOp₂_eq x y)

/-- First inverse $R$-matrix component of `PaperLib.Biquandle.Wada G`:
$\overline{R}_1(x, y) = y x^2$. -/
@[simp, grind =] theorem ybeOpInv₁_eq (x y : Wada G) :
    ybeOpInv₁ x y = ofVal (y.val * x.val ^ 2) := by
  apply (overEquiv x).injective
  rw [overEquiv_apply, overAct_ybeOpInv₁]
  ext; simp

/-- Second inverse $R$-matrix component of `PaperLib.Biquandle.Wada G`:
$\overline{R}_2(x, y) = y x^{-1} y^{-1}$. -/
@[simp, grind =] theorem ybeOpInv₂_eq (x y : Wada G) :
    ybeOpInv₂ x y = ofVal (y.val * x.val⁻¹ * y.val⁻¹) := by
  rw [ybeOpInv₂_eq_underAct, ybeOpInv₁_eq]
  ext; simp only [underAct_eq, val_ofVal, sq]; group

/-- Inverse Yang--Baxter $R$-matrix of `PaperLib.Biquandle.Wada G`:
$\overline{R}(x, y) = (y x^2, y x^{-1} y^{-1})$. -/
@[simp, grind =] theorem ybeOpInv_eq (x y : Wada G) :
    ybeOpInv (x, y) = (ofVal (y.val * x.val ^ 2), ofVal (y.val * x.val⁻¹ * y.val⁻¹)) :=
  Prod.ext (ybeOpInv₁_eq x y) (ybeOpInv₂_eq x y)

end Wada

/-! ### Linear Matrix and Linear Scalar Biquandles -/

/-- Type wrapper equipping `m → k` with the linear matrix biquandle determined by commuting
invertible matrices `A B : Matrix m m k` satisfying `(1 - A) * (1 - B) = 0`, whose
Yang--Baxter $R$-matrix is $R(x, y) = ((1 - A) x + A y,\; B x + (1 - B) y)$. -/
@[ext]
structure LinearMatrix (k : Type*) [CommRing k] (m : Type*) [Fintype m] [DecidableEq m]
    (A B : Matrix m m k) (hA : IsUnit A) (hB : IsUnit B) (hcomm : A * B = B * A)
    (hrel : (1 - A) * (1 - B) = 0) where
  /-- Wraps a vector in `m → k` into `PaperLib.Biquandle.LinearMatrix`. -/
  ofVal ::
  /-- Extracts the underlying vector in `m → k`. -/
  val : m → k

namespace LinearMatrix

open Matrix

section Carrier

variable {k : Type*} [CommRing k] {m : Type*} [Fintype m] [DecidableEq m]
  {A B : Matrix m m k} {hA : IsUnit A} {hB : IsUnit B} {hcomm : A * B = B * A}
  {hrel : (1 - A) * (1 - B) = 0}

/-- Extracting `val` after `ofVal` returns the original vector. -/
@[simp] theorem val_ofVal (v : m → k) :
    (ofVal v : LinearMatrix k m A B hA hB hcomm hrel).val = v := rfl
/-- Wrapping `val` in `ofVal` recovers the element of `LinearMatrix`. -/
@[simp] theorem ofVal_val (x : LinearMatrix k m A B hA hB hcomm hrel) : ofVal x.val = x := rfl

variable (k m A B hA hB hcomm hrel) in
/-- Canonical bijection between `PaperLib.Biquandle.LinearMatrix k m A B hA hB hcomm hrel` and
`m → k`. -/
@[expose] def equiv : LinearMatrix k m A B hA hB hcomm hrel ≃ (m → k) :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `LinearMatrix.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : LinearMatrix k m A B hA hB hcomm hrel) :
    equiv k m A B hA hB hcomm hrel x = x.val := rfl
/-- Evaluation of `(LinearMatrix.equiv).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (v : m → k) :
    (equiv k m A B hA hB hcomm hrel).symm v = ofVal v := rfl

/-- `LinearMatrix` is nonempty. -/
instance instNonempty : Nonempty (LinearMatrix k m A B hA hB hcomm hrel) := ⟨ofVal 0⟩
/-- `LinearMatrix` is inhabited by `ofVal 0`. -/
instance instInhabited : Inhabited (LinearMatrix k m A B hA hB hcomm hrel) := ⟨ofVal 0⟩
/-- `LinearMatrix` is nontrivial when `m` is nonempty and `k` is nontrivial. -/
instance instNontrivial [Nonempty m] [Nontrivial k] :
    Nontrivial (LinearMatrix k m A B hA hB hcomm hrel) :=
  (equiv k m A B hA hB hcomm hrel).symm.injective.nontrivial
/-- `LinearMatrix` is finite when `k` is finite. -/
instance instFinite [Finite k] : Finite (LinearMatrix k m A B hA hB hcomm hrel) :=
  Finite.of_equiv (m → k) (equiv k m A B hA hB hcomm hrel).symm
/-- `Fintype` instance on `LinearMatrix` inherited from `m → k`. -/
instance instFintype [Fintype k] : Fintype (LinearMatrix k m A B hA hB hcomm hrel) :=
  Fintype.ofEquiv (m → k) (equiv k m A B hA hB hcomm hrel).symm
/-- `DecidableEq` instance on `LinearMatrix` inherited from `m → k`. -/
instance instDecidableEq [DecidableEq k] : DecidableEq (LinearMatrix k m A B hA hB hcomm hrel) :=
  (equiv k m A B hA hB hcomm hrel).decidableEq

end Carrier

section Algebra

variable {k : Type*} [CommRing k] {m : Type*} [Fintype m] [DecidableEq m]
  {A B : Matrix m m k} {hA : IsUnit A} {hB : IsUnit B} {hcomm : A * B = B * A}
  {hrel : (1 - A) * (1 - B) = 0}

private lemma mat_one_sub_comm {X Y : Matrix m m k} (hc : X * Y = Y * X)
    (hr : (1 - X) * (1 - Y) = 0) : (1 - Y) * (1 - X) = 0 := by
  have h1 : (1 - Y) * (1 - X) = (1 - X) * (1 - Y) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hc]; abel
  rwa [h1]

private lemma mat_one_sub_mul_right {X Y : Matrix m m k} (hr : (1 - X) * (1 - Y) = 0) :
    (1 - X) * Y = 1 - X := by
  have h0 : 1 - X - (1 - X) * Y = (1 - X) * (1 - Y) := by rw [mul_sub, mul_one]
  rw [hr] at h0; exact (sub_eq_zero.mp h0).symm

private lemma mat_mul_one_sub_left {X Y : Matrix m m k} (hr : (1 - X) * (1 - Y) = 0) :
    X * (1 - Y) = 1 - Y := by
  have h0 : 1 - Y - X * (1 - Y) = (1 - X) * (1 - Y) := by rw [sub_mul, one_mul]
  rw [hr] at h0; exact (sub_eq_zero.mp h0).symm

private lemma mat_inv_comm (U : (Matrix m m k)ˣ) (Y : Matrix m m k)
    (hc : (U : Matrix m m k) * Y = Y * (U : Matrix m m k)) :
    ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) * Y =
      Y * ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) := by
  let Ui : Matrix m m k := ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)
  have h1 : (U : Matrix m m k) * (Y * Ui) = Y := by
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  calc Ui * Y = Ui * ((U : Matrix m m k) * (Y * Ui)) := by rw [h1]
    _ = (Ui * (U : Matrix m m k)) * (Y * Ui) := by rw [Matrix.mul_assoc]
    _ = Y * Ui := by rw [Units.inv_mul, Matrix.one_mul]

private lemma mat_one_sub_inv_rel (U : (Matrix m m k)ˣ) (Y : Matrix m m k)
    (hr : (1 - (U : Matrix m m k)) * (1 - Y) = 0) :
    (1 - ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) * (1 - Y) = 0 := by
  let Ui : Matrix m m k := ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)
  have h1 : Ui * (1 - Y) = 1 - Y := by
    calc Ui * (1 - Y) = Ui * ((U : Matrix m m k) * (1 - Y)) := by rw [mat_mul_one_sub_left hr]
      _ = (Ui * (U : Matrix m m k)) * (1 - Y) := by rw [Matrix.mul_assoc]
      _ = 1 - Y := by rw [Units.inv_mul, Matrix.one_mul]
  rw [sub_mul, one_mul, h1, sub_self]

private lemma linearMatrix_aff_cancel (U : (Matrix m m k)ˣ) (x y : m → k) :
    (U : Matrix m m k) *ᵥ (((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ x +
      (1 - ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ y) +
      (1 - (U : Matrix m m k)) *ᵥ y = x := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_sub, mul_one,
    Units.mul_inv, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  abel

private lemma linearMatrix_comb2 (M₁ M₂ N₁ N₂ P₁ P₂ : Matrix m m k)
    (h1 : M₁ * N₁ + M₂ * P₁ = 1) (h2 : M₁ * N₂ + M₂ * P₂ = 0) (x y : m → k) :
    M₁ *ᵥ (N₁ *ᵥ x + N₂ *ᵥ y) + M₂ *ᵥ (P₁ *ᵥ x + P₂ *ᵥ y) = x := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  calc (M₁ * N₁) *ᵥ x + (M₁ * N₂) *ᵥ y + ((M₂ * P₁) *ᵥ x + (M₂ * P₂) *ᵥ y)
      = (M₁ * N₁ + M₂ * P₁) *ᵥ x + (M₁ * N₂ + M₂ * P₂) *ᵥ y := by
        simp only [Matrix.add_mulVec]; abel
    _ = x := by rw [h1, h2, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

omit [DecidableEq m] in
private lemma linearMatrix_comb3 (M₁ M₂ N₁ N₂ P₁ P₂ Q₁ Q₂ R₁ R₂ S₁ S₂ : Matrix m m k)
    (hx : M₁ * N₁ = Q₁ * R₁) (hy : M₁ * N₂ + M₂ * P₂ = Q₂ * S₁)
    (hz : M₂ * P₁ = Q₁ * R₂ + Q₂ * S₂) (x y z : m → k) :
    M₁ *ᵥ (N₁ *ᵥ x + N₂ *ᵥ y) + M₂ *ᵥ (P₁ *ᵥ z + P₂ *ᵥ y) =
      Q₁ *ᵥ (R₁ *ᵥ x + R₂ *ᵥ z) + Q₂ *ᵥ (S₁ *ᵥ y + S₂ *ᵥ z) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  calc (M₁ * N₁) *ᵥ x + (M₁ * N₂) *ᵥ y + ((M₂ * P₁) *ᵥ z + (M₂ * P₂) *ᵥ y)
      = (M₁ * N₁) *ᵥ x + (M₁ * N₂ + M₂ * P₂) *ᵥ y + (M₂ * P₁) *ᵥ z := by
        simp only [Matrix.add_mulVec]; abel
    _ = (Q₁ * R₁) *ᵥ x + (Q₂ * S₁) *ᵥ y + (Q₁ * R₂ + Q₂ * S₂) *ᵥ z := by rw [hx, hy, hz]
    _ = (Q₁ * R₁) *ᵥ x + (Q₁ * R₂) *ᵥ z + ((Q₂ * S₁) *ᵥ y + (Q₂ * S₂) *ᵥ z) := by
        simp only [Matrix.add_mulVec]; abel

private lemma linearMatrix_aff_cancel_left (U : (Matrix m m k)ˣ) (M : Matrix m m k)
    (hM : (U : Matrix m m k) = M) (x y : m → k) :
    ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ (M *ᵥ x + (1 - M) *ᵥ y) +
      (1 - ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ y = x := by
  subst hM; exact linearMatrix_aff_cancel U⁻¹ x y

private lemma linearMatrix_aff_cancel_right (U : (Matrix m m k)ˣ) (M : Matrix m m k)
    (hM : (U : Matrix m m k) = M) (x y : m → k) :
    M *ᵥ (((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ x +
      (1 - ((U⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ y) + (1 - M) *ᵥ y = x := by
  subst hM; exact linearMatrix_aff_cancel U x y

private lemma linearMatrix_sw_raw (A B iA iB : Matrix m m k)
    (hAi : A * iA = 1) (hiB : iB * B = 1) (hr : (1 - A) * (1 - B) = 0)
    (hr_iB_iA : (1 - iB) * (1 - iA) = 0) (x y : m → k) :
    iB *ᵥ (B *ᵥ x + (1 - B) *ᵥ y) +
        (1 - iB) *ᵥ (iA *ᵥ y + (1 - iA) *ᵥ x) = x ∧
      A *ᵥ (iA *ᵥ y + (1 - iA) *ᵥ x) +
        (1 - A) *ᵥ (B *ᵥ x + (1 - B) *ᵥ y) = y := by
  have h1 : iB * B + (1 - iB) * (1 - iA) = 1 := by rw [hiB, hr_iB_iA, add_zero]
  have h2 : iB * (1 - B) + (1 - iB) * iA = 0 := by
    have hmul : (1 - iB) * iA = 1 - iB := mat_one_sub_mul_right hr_iB_iA
    rw [hmul, mul_sub, mul_one, hiB]; abel
  have h3 : A * iA + (1 - A) * (1 - B) = 1 := by rw [hAi, hr, add_zero]
  have h4 : A * (1 - iA) + (1 - A) * B = 0 := by
    have hmul : (1 - A) * B = 1 - A := mat_one_sub_mul_right hr
    rw [hmul, mul_sub, mul_one, hAi]; abel
  refine ⟨?_, ?_⟩
  · rw [add_comm (iA *ᵥ y)]
    exact linearMatrix_comb2 iB (1 - iB) B (1 - B) (1 - iA) iA h1 h2 x y
  · rw [add_comm (B *ᵥ x)]
    exact linearMatrix_comb2 A (1 - A) iA (1 - iA) (1 - B) B h3 h4 y x

private lemma linearMatrix_exch_raw (iA B' : Matrix m m k)
    (hc : iA * B' = B' * iA) (hr : (1 - iA) * (1 - B') = 0) (x y z : m → k) :
    B' *ᵥ (B' *ᵥ x + (1 - B') *ᵥ y) + (1 - B') *ᵥ (B' *ᵥ z + (1 - B') *ᵥ y) =
        B' *ᵥ (B' *ᵥ x + (1 - B') *ᵥ z) + (1 - B') *ᵥ (iA *ᵥ y + (1 - iA) *ᵥ z) ∧
      iA *ᵥ (B' *ᵥ x + (1 - B') *ᵥ y) + (1 - iA) *ᵥ (B' *ᵥ z + (1 - B') *ᵥ y) =
        B' *ᵥ (iA *ᵥ x + (1 - iA) *ᵥ z) + (1 - B') *ᵥ (iA *ᵥ y + (1 - iA) *ᵥ z) ∧
      iA *ᵥ (iA *ᵥ x + (1 - iA) *ᵥ y) + (1 - iA) *ᵥ (iA *ᵥ z + (1 - iA) *ᵥ y) =
        iA *ᵥ (iA *ᵥ x + (1 - iA) *ᵥ z) + (1 - iA) *ᵥ (B' *ᵥ y + (1 - B') *ᵥ z) := by
  have hrev : (1 - B') * (1 - iA) = 0 := mat_one_sub_comm hc hr
  have h1y : B' * (1 - B') + (1 - B') * (1 - B') = (1 - B') * iA := by
    rw [← add_mul, add_sub_cancel, one_mul, mat_one_sub_mul_right hrev]
  have h1z : (1 - B') * B' = B' * (1 - B') + (1 - B') * (1 - iA) := by
    rw [hrev, add_zero, sub_mul, one_mul, mul_sub, mul_one]
  have h2y : iA * (1 - B') + (1 - iA) * (1 - B') = (1 - B') * iA := by
    rw [← add_mul, add_sub_cancel, one_mul, mat_one_sub_mul_right hrev]
  have h2z : (1 - iA) * B' = B' * (1 - iA) + (1 - B') * (1 - iA) := by
    rw [hrev, add_zero, mat_one_sub_mul_right hr, mat_mul_one_sub_left hrev]
  have h3y : iA * (1 - iA) + (1 - iA) * (1 - iA) = (1 - iA) * B' := by
    rw [← add_mul, add_sub_cancel, one_mul, mat_one_sub_mul_right hr]
  have h3z : (1 - iA) * iA = iA * (1 - iA) + (1 - iA) * (1 - B') := by
    rw [hr, add_zero, sub_mul, one_mul, mul_sub, mul_one]
  exact ⟨linearMatrix_comb3 B' (1 - B') B' (1 - B') B' (1 - B') B' (1 - B') B' (1 - B')
      iA (1 - iA) rfl h1y h1z x y z,
    linearMatrix_comb3 iA (1 - iA) B' (1 - B') B' (1 - B') B' (1 - B') iA (1 - iA)
      iA (1 - iA) hc h2y h2z x y z,
    linearMatrix_comb3 iA (1 - iA) iA (1 - iA) iA (1 - iA) iA (1 - iA) iA (1 - iA)
      B' (1 - B') rfl h3y h3z x y z⟩

/-- Linear matrix biquandle structure on `PaperLib.Biquandle.LinearMatrix k m A B hA hB hcomm hrel`
($x^y = B x + (1 - B) y$, $y_x = A^{-1} y + (1 - A^{-1}) x$). -/
@[instance_reducible]
noncomputable instance instBiquandle : Biquandle (LinearMatrix k m A B hA hB hcomm hrel) where
  overAct x y := ofVal (B *ᵥ x.val + (1 - B) *ᵥ y.val)
  underAct y x :=
    ofVal (((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ y.val +
      (1 - ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val)
  isBiquandle := by
    let L := LinearMatrix k m A B hA hB hcomm hrel
    let wrap : (m → k) → L := ofVal
    let uA := hA.unit
    let uB := hB.unit
    let iA : Matrix m m k := ((uA⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)
    let iB : Matrix m m k := ((uB⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)
    have hAiA : A * iA = 1 := by rw [← hA.unit_spec]; exact Units.mul_inv uA
    have hiAA : iA * A = 1 := by rw [← hA.unit_spec]; exact Units.inv_mul uA
    have hBiB : B * iB = 1 := by rw [← hB.unit_spec]; exact Units.mul_inv uB
    have hiBB : iB * B = 1 := by rw [← hB.unit_spec]; exact Units.inv_mul uB
    have hcomm_iA_B : iA * B = B * iA := mat_inv_comm uA B (by rw [hA.unit_spec, hcomm])
    have hrel_iA_B : (1 - iA) * (1 - B) = 0 :=
      mat_one_sub_inv_rel uA B (by rw [hA.unit_spec, hrel])
    have hrel_B_iA : (1 - B) * (1 - iA) = 0 := mat_one_sub_comm hcomm_iA_B hrel_iA_B
    have hrel_iB_iA : (1 - iB) * (1 - iA) = 0 :=
      mat_one_sub_inv_rel uB iA (by rw [hB.unit_spec]; exact hrel_B_iA)
    have hcomm_iB_A : iB * A = A * iB := mat_inv_comm uB A (by rw [hB.unit_spec, hcomm.symm])
    have hrel_rev : (1 - B) * (1 - A) = 0 := mat_one_sub_comm hcomm hrel
    have hcomm_iA_iB : iA * iB = iB * iA :=
      mat_inv_comm uA iB (by rw [hA.unit_spec]; exact hcomm_iB_A.symm)
    have hrel_iA_iB : (1 - iA) * (1 - iB) = 0 := mat_one_sub_comm hcomm_iA_iB.symm hrel_iB_iA
    have hdiag : ∀ x : L, wrap (B *ᵥ x.val + (1 - B) *ᵥ x.val) =
        wrap (iA *ᵥ x.val + (1 - iA) *ᵥ x.val) := fun x ↦ LinearMatrix.ext (by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, add_sub_cancel, add_sub_cancel])
    have ho_bij : ∀ y : L, Function.Bijective (fun x : L ↦ wrap (B *ᵥ x.val + (1 - B) *ᵥ y.val)) :=
      fun y ↦ Function.bijective_iff_has_inverse.mpr
        ⟨fun x ↦ wrap (iB *ᵥ x.val + (1 - iB) *ᵥ y.val),
          fun x ↦ LinearMatrix.ext (linearMatrix_aff_cancel_left uB B hB.unit_spec x.val y.val),
          fun x ↦ LinearMatrix.ext (linearMatrix_aff_cancel_right uB B hB.unit_spec x.val y.val)⟩
    have hu_bij : ∀ x : L,
        Function.Bijective (fun y : L ↦ wrap (iA *ᵥ y.val + (1 - iA) *ᵥ x.val)) :=
      fun x ↦ Function.bijective_iff_has_inverse.mpr
        ⟨fun y ↦ wrap (A *ᵥ y.val + (1 - A) *ᵥ x.val),
          fun y ↦ LinearMatrix.ext (linearMatrix_aff_cancel_right uA A hA.unit_spec y.val x.val),
          fun y ↦ LinearMatrix.ext (linearMatrix_aff_cancel_left uA A hA.unit_spec y.val x.val)⟩
    have hsw_bij : Function.Bijective (fun p : L × L ↦
        (wrap (iA *ᵥ p.2.val + (1 - iA) *ᵥ p.1.val), wrap (B *ᵥ p.1.val + (1 - B) *ᵥ p.2.val))) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨fun p ↦ (wrap (iB *ᵥ p.2.val + (1 - iB) *ᵥ p.1.val),
            wrap (A *ᵥ p.1.val + (1 - A) *ᵥ p.2.val)),
          fun ⟨x, y⟩ ↦ by
            have hs := linearMatrix_sw_raw A B iA iB hAiA hiBB hrel hrel_iB_iA x.val y.val
            exact Prod.ext (LinearMatrix.ext hs.1) (LinearMatrix.ext hs.2),
          fun ⟨u, v⟩ ↦ by
            have hs := linearMatrix_sw_raw B A iB iA hBiB hiAA hrel_rev hrel_iA_iB u.val v.val
            exact Prod.ext (LinearMatrix.ext hs.1) (LinearMatrix.ext hs.2)⟩
    have hexch := fun (x y z : L) ↦
      linearMatrix_exch_raw iA B hcomm_iA_B hrel_iA_B x.val y.val z.val
    exact ⟨hdiag, ⟨ho_bij, hu_bij, hsw_bij⟩,
      ⟨fun x y z ↦ LinearMatrix.ext (hexch x y z).1,
        fun x y z ↦ LinearMatrix.ext (hexch x y z).2.1,
        fun x y z ↦ LinearMatrix.ext (hexch x y z).2.2⟩⟩

/-- Formula for `overAct` on `LinearMatrix`. -/
@[simp, grind =] theorem overAct_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    overAct x y = ofVal (B *ᵥ x.val + (1 - B) *ᵥ y.val) := rfl

/-- Formula for `underAct` on `LinearMatrix`. -/
@[simp, grind =] theorem underAct_eq (y x : LinearMatrix k m A B hA hB hcomm hrel) :
    underAct y x =
      ofVal (((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ y.val +
        (1 - ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val) := rfl

/-- First $R$-matrix component of `LinearMatrix`: $R_1(x, y) = (1 - A) x + A y$. -/
@[simp, grind =] theorem ybeOp₁_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    ybeOp₁ x y = ofVal ((1 - A) *ᵥ x.val + A *ᵥ y.val) := by
  apply (underEquiv x).injective
  rw [underEquiv_apply, underAct_ybeOp₁]
  refine LinearMatrix.ext (Eq.symm ?_)
  change ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ ((1 - A) *ᵥ x.val + A *ᵥ y.val) +
      (1 - ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val = y.val
  rw [add_comm ((1 - A) *ᵥ x.val)]
  exact linearMatrix_aff_cancel_left hA.unit A hA.unit_spec y.val x.val

/-- Second $R$-matrix component of `LinearMatrix`: $R_2(x, y) = B x + (1 - B) y$. -/
@[simp, grind =] theorem ybeOp₂_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    ybeOp₂ x y = ofVal (B *ᵥ x.val + (1 - B) *ᵥ y.val) := by
  rw [ybeOp₂_eq_overAct, ybeOp₁_eq]
  apply LinearMatrix.ext
  change B *ᵥ x.val + (1 - B) *ᵥ ((1 - A) *ᵥ x.val + A *ᵥ y.val) = B *ᵥ x.val + (1 - B) *ᵥ y.val
  have hrev := mat_one_sub_comm hcomm hrel
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hrev, Matrix.zero_mulVec, zero_add, mat_one_sub_mul_right hrev]

/-- Yang--Baxter $R$-matrix of `LinearMatrix`:
$R(x, y) = ((1 - A) x + A y,\; B x + (1 - B) y)$. -/
@[simp, grind =] theorem ybeOp_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    ybeOp (x, y) =
      (ofVal ((1 - A) *ᵥ x.val + A *ᵥ y.val), ofVal (B *ᵥ x.val + (1 - B) *ᵥ y.val)) :=
  Prod.ext (ybeOp₁_eq x y) (ybeOp₂_eq x y)

/-- First inverse $R$-matrix component of `LinearMatrix`:
$\overline{R}_1(x, y) = (1 - B^{-1}) x + B^{-1} y$. -/
@[simp, grind =] theorem ybeOpInv₁_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    ybeOpInv₁ x y =
      ofVal ((1 - ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val +
        ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ y.val) := by
  apply (overEquiv x).injective
  rw [overEquiv_apply, overAct_ybeOpInv₁]
  refine LinearMatrix.ext (Eq.symm ?_)
  change B *ᵥ ((1 - ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val +
    ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ y.val) + (1 - B) *ᵥ x.val = y.val
  rw [add_comm ((1 - ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val)]
  exact linearMatrix_aff_cancel_right hB.unit B hB.unit_spec y.val x.val

/-- Second inverse $R$-matrix component of `LinearMatrix`:
$\overline{R}_2(x, y) = A^{-1} x + (1 - A^{-1}) y$. -/
@[simp, grind =] theorem ybeOpInv₂_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    ybeOpInv₂ x y =
      ofVal (((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ x.val +
        (1 - ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ y.val) := by
  rw [ybeOpInv₂_eq_underAct, ybeOpInv₁_eq]
  apply LinearMatrix.ext
  let iA : Matrix m m k := ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)
  let iB : Matrix m m k := ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)
  have hcomm_iA_B : iA * B = B * iA := mat_inv_comm hA.unit B (by rw [hA.unit_spec, hcomm])
  have hrel_iA_B : (1 - iA) * (1 - B) = 0 :=
    mat_one_sub_inv_rel hA.unit B (by rw [hA.unit_spec, hrel])
  have hrel_B_iA : (1 - B) * (1 - iA) = 0 := mat_one_sub_comm hcomm_iA_B hrel_iA_B
  have hrel_iB_iA : (1 - iB) * (1 - iA) = 0 :=
    mat_one_sub_inv_rel hB.unit iA (by rw [hB.unit_spec]; exact hrel_B_iA)
  have hcomm_iB_iA : iB * iA = iA * iB :=
    mat_inv_comm hB.unit iA (by rw [hB.unit_spec, hcomm_iA_B])
  have hrel_iA_iB : (1 - iA) * (1 - iB) = 0 := mat_one_sub_comm hcomm_iB_iA hrel_iB_iA
  change iA *ᵥ x.val + (1 - iA) *ᵥ ((1 - iB) *ᵥ x.val + iB *ᵥ y.val) =
    iA *ᵥ x.val + (1 - iA) *ᵥ y.val
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hrel_iA_iB, Matrix.zero_mulVec, zero_add, mat_one_sub_mul_right hrel_iA_iB]

/-- Inverse Yang--Baxter $R$-matrix of `LinearMatrix`:
$\overline{R}(x, y) = ((1 - B^{-1}) x + B^{-1} y,\; A^{-1} x + (1 - A^{-1}) y)$. -/
@[simp, grind =] theorem ybeOpInv_eq (x y : LinearMatrix k m A B hA hB hcomm hrel) :
    ybeOpInv (x, y) =
      (ofVal ((1 - ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ x.val +
          ((hB.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ y.val),
        ofVal (((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k) *ᵥ x.val +
          (1 - ((hA.unit⁻¹ : (Matrix m m k)ˣ) : Matrix m m k)) *ᵥ y.val)) :=
  Prod.ext (ybeOpInv₁_eq x y) (ybeOpInv₂_eq x y)

end Algebra

end LinearMatrix

/-- Type wrapper equipping a commutative ring `k` with the scalar linear biquandle determined by
units `α β : k` satisfying `(1 - α) * (1 - β) = 0`, whose Yang--Baxter $R$-matrix is
$R(x, y) = ((1 - \alpha) x + \alpha y,\; \beta x + (1 - \beta) y)$. -/
@[ext]
structure LinearScalar (k : Type*) [CommRing k] (α β : k) (hα : IsUnit α) (hβ : IsUnit β)
    (hαβ : (1 - α) * (1 - β) = 0) where
  /-- Wraps an element of `k` into `PaperLib.Biquandle.LinearScalar`. -/
  ofVal ::
  /-- Extracts the underlying element of `k`. -/
  val : k

namespace LinearScalar

section Carrier

variable {k : Type*} [CommRing k] {α β : k} {hα : IsUnit α} {hβ : IsUnit β}
  {hαβ : (1 - α) * (1 - β) = 0}

/-- Extracting `val` after `ofVal` returns the original element of `k`. -/
@[simp] theorem val_ofVal (a : k) : (ofVal a : LinearScalar k α β hα hβ hαβ).val = a := rfl
/-- Wrapping `val` in `ofVal` recovers the element of `LinearScalar`. -/
@[simp] theorem ofVal_val (x : LinearScalar k α β hα hβ hαβ) : ofVal x.val = x := rfl

variable (k α β hα hβ hαβ) in
/-- Canonical bijection between `PaperLib.Biquandle.LinearScalar k α β hα hβ hαβ` and `k`. -/
@[expose] def equiv : LinearScalar k α β hα hβ hαβ ≃ k := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `LinearScalar.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : LinearScalar k α β hα hβ hαβ) :
    equiv k α β hα hβ hαβ x = x.val := rfl
/-- Evaluation of `(LinearScalar.equiv).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (a : k) :
    (equiv k α β hα hβ hαβ).symm a = ofVal a := rfl

/-- `LinearScalar` is nonempty. -/
instance instNonempty : Nonempty (LinearScalar k α β hα hβ hαβ) := ⟨ofVal 0⟩
/-- `LinearScalar` is inhabited by `ofVal 0`. -/
instance instInhabited : Inhabited (LinearScalar k α β hα hβ hαβ) := ⟨ofVal 0⟩
/-- `LinearScalar` is nontrivial whenever `k` is nontrivial. -/
instance instNontrivial [Nontrivial k] : Nontrivial (LinearScalar k α β hα hβ hαβ) :=
  (equiv k α β hα hβ hαβ).symm.injective.nontrivial
/-- `LinearScalar` is finite whenever `k` is finite. -/
instance instFinite [Finite k] : Finite (LinearScalar k α β hα hβ hαβ) :=
  Finite.of_equiv k (equiv k α β hα hβ hαβ).symm
/-- `Fintype` instance on `LinearScalar` inherited from `k`. -/
instance instFintype [Fintype k] : Fintype (LinearScalar k α β hα hβ hαβ) :=
  Fintype.ofEquiv k (equiv k α β hα hβ hαβ).symm
/-- `DecidableEq` instance on `LinearScalar` inherited from `k`. -/
instance instDecidableEq [DecidableEq k] : DecidableEq (LinearScalar k α β hα hβ hαβ) :=
  (equiv k α β hα hβ hαβ).decidableEq

end Carrier

section Algebra

variable {k : Type*} [CommRing k] {α β : k} {hα : IsUnit α} {hβ : IsUnit β}
  {hαβ : (1 - α) * (1 - β) = 0}

private lemma scalar_inv_mul {a : k} (ha : IsUnit a) : (↑ha.unit⁻¹ : k) * a = 1 := by
  calc (↑ha.unit⁻¹ : k) * a = ↑ha.unit⁻¹ * ↑ha.unit := by rw [ha.unit_spec]
    _ = 1 := Units.inv_mul ha.unit

private lemma scalar_one_sub_inv_left {a b ia : k} (hm : ia * a = 1)
    (h : (1 - a) * (1 - b) = 0) : (1 - ia) * (1 - b) = 0 := by
  calc (1 - ia) * (1 - b) = (ia * a) * ((1 - ia) * (1 - b)) := by rw [hm, one_mul]
    _ = (ia * a - ia * (ia * a)) * (1 - b) := by ring
    _ = (ia * a - ia) * (1 - b) := by rw [hm, mul_one]
    _ = -ia * ((1 - a) * (1 - b)) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma scalar_aff_cancel {a ia : k} (hm : ia * a = 1) (x y : k) :
    a * (ia * x + (1 - ia) * y) + (1 - a) * y = x := by
  calc a * (ia * x + (1 - ia) * y) + (1 - a) * y
      = (ia * a) * x + (1 - ia * a) * y := by ring
    _ = x := by rw [hm]; ring

private lemma scalar_aff_cancel' {a ia : k} (hm : ia * a = 1) (x y : k) :
    ia * (a * x + (1 - a) * y) + (1 - ia) * y = x := by
  calc ia * (a * x + (1 - a) * y) + (1 - ia) * y
      = (ia * a) * x + (1 - ia * a) * y := by ring
    _ = x := by rw [hm]; ring

private lemma scalar_sw_fwd (b ia ib : k) (hm : ib * b = 1)
    (hir : (1 - ia) * (1 - ib) = 0) (x y : k) :
    ib * (b * x + (1 - b) * y) + (1 - ib) * (ia * y + (1 - ia) * x) = x := by
  calc ib * (b * x + (1 - b) * y) + (1 - ib) * (ia * y + (1 - ia) * x)
      = (ib * b + (1 - ia) * (1 - ib)) * x +
          (ib - ib * b + (1 - ib) - (1 - ia) * (1 - ib)) * y := by ring
    _ = x := by rw [hm, hir]; ring

private lemma scalar_sw_fwd2 {a ia b : k} (hm : ia * a = 1)
    (hr : (1 - a) * (1 - b) = 0) (x y : k) :
    a * (ia * y + (1 - ia) * x) + (1 - a) * (b * x + (1 - b) * y) = y := by
  calc a * (ia * y + (1 - ia) * x) + (1 - a) * (b * x + (1 - b) * y)
      = (a - ia * a + (1 - a) - (1 - a) * (1 - b)) * x +
          (ia * a + (1 - a) * (1 - b)) * y := by ring
    _ = y := by rw [hm, hr]; ring

private lemma scalar_exch1 (b ia : k) (hia : (1 - ia) * (1 - b) = 0) (x y z : k) :
    b * (b * x + (1 - b) * y) + (1 - b) * (b * z + (1 - b) * y) =
      b * (b * x + (1 - b) * z) + (1 - b) * (ia * y + (1 - ia) * z) := by
  calc b * (b * x + (1 - b) * y) + (1 - b) * (b * z + (1 - b) * y)
      = b * (b * x + (1 - b) * z) + (1 - b) * (ia * y + (1 - ia) * z) +
          (1 - ia) * (1 - b) * (y - z) := by ring
    _ = _ := by rw [hia, zero_mul, add_zero]

private lemma scalar_exch2 (b ia : k) (hia : (1 - ia) * (1 - b) = 0) (x y z : k) :
    ia * (b * x + (1 - b) * y) + (1 - ia) * (b * z + (1 - b) * y) =
      b * (ia * x + (1 - ia) * z) + (1 - b) * (ia * y + (1 - ia) * z) := by
  calc ia * (b * x + (1 - b) * y) + (1 - ia) * (b * z + (1 - b) * y)
      = b * (ia * x + (1 - ia) * z) + (1 - b) * (ia * y + (1 - ia) * z) +
          (1 - ia) * (1 - b) * (y - z) := by ring
    _ = _ := by rw [hia, zero_mul, add_zero]

private lemma scalar_exch3 (b ia : k) (hia : (1 - ia) * (1 - b) = 0) (x y z : k) :
    ia * (ia * x + (1 - ia) * y) + (1 - ia) * (ia * z + (1 - ia) * y) =
      ia * (ia * x + (1 - ia) * z) + (1 - ia) * (b * y + (1 - b) * z) := by
  calc ia * (ia * x + (1 - ia) * y) + (1 - ia) * (ia * z + (1 - ia) * y)
      = ia * (ia * x + (1 - ia) * z) + (1 - ia) * (b * y + (1 - b) * z) +
          (1 - ia) * (1 - b) * (y - z) := by ring
    _ = _ := by rw [hia, zero_mul, add_zero]

/-- Linear scalar biquandle structure on `PaperLib.Biquandle.LinearScalar k α β hα hβ hαβ`
($x^y = \beta x + (1 - \beta) y$, $y_x = \alpha^{-1} y + (1 - \alpha^{-1}) x$). -/
@[instance_reducible]
noncomputable instance instBiquandle : Biquandle (LinearScalar k α β hα hβ hαβ) where
  overAct x y := ofVal (β * x.val + (1 - β) * y.val)
  underAct y x := ofVal ((↑hα.unit⁻¹ : k) * y.val + (1 - (↑hα.unit⁻¹ : k)) * x.val)
  isBiquandle := by
    have hα_mul : (↑hα.unit⁻¹ : k) * α = 1 := scalar_inv_mul hα
    have hβ_mul : (↑hβ.unit⁻¹ : k) * β = 1 := scalar_inv_mul hβ
    have hia_b : (1 - (↑hα.unit⁻¹ : k)) * (1 - β) = 0 :=
      scalar_one_sub_inv_left hα_mul hαβ
    have hib_a : (1 - (↑hβ.unit⁻¹ : k)) * (1 - (↑hα.unit⁻¹ : k)) = 0 :=
      scalar_one_sub_inv_left hβ_mul (by rw [mul_comm]; exact hia_b)
    have hinv_rel : (1 - (↑hα.unit⁻¹ : k)) * (1 - (↑hβ.unit⁻¹ : k)) = 0 := by
      rw [mul_comm]; exact hib_a
    refine ⟨fun x ↦ LinearScalar.ext (by ring),
      ⟨fun y ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun x ↦ ofVal ((↑hβ.unit⁻¹ : k) * x.val + (1 - (↑hβ.unit⁻¹ : k)) * y.val),
            fun x ↦ LinearScalar.ext (scalar_aff_cancel' hβ_mul x.val y.val),
            fun x ↦ LinearScalar.ext (scalar_aff_cancel hβ_mul x.val y.val)⟩,
        fun x ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun y ↦ ofVal (α * y.val + (1 - α) * x.val),
            fun y ↦ LinearScalar.ext (scalar_aff_cancel hα_mul y.val x.val),
            fun y ↦ LinearScalar.ext (scalar_aff_cancel' hα_mul y.val x.val)⟩,
        Function.bijective_iff_has_inverse.mpr
          ⟨fun p ↦ (ofVal ((↑hβ.unit⁻¹ : k) * p.2.val + (1 - (↑hβ.unit⁻¹ : k)) * p.1.val),
              ofVal (α * p.1.val + (1 - α) * p.2.val)),
            fun ⟨x, y⟩ ↦ Prod.ext
              (LinearScalar.ext
                (scalar_sw_fwd β (↑hα.unit⁻¹) (↑hβ.unit⁻¹) hβ_mul hinv_rel x.val y.val))
              (LinearScalar.ext (scalar_sw_fwd2 hα_mul hαβ x.val y.val)),
            fun ⟨u, v⟩ ↦ Prod.ext
              (LinearScalar.ext
                (scalar_sw_fwd α (↑hβ.unit⁻¹) (↑hα.unit⁻¹) hα_mul hib_a u.val v.val))
              (LinearScalar.ext (scalar_sw_fwd2 hβ_mul
                (by rw [mul_comm]; exact hαβ) u.val v.val))⟩⟩,
      ⟨fun x y z ↦ LinearScalar.ext (scalar_exch1 β (↑hα.unit⁻¹) hia_b x.val y.val z.val),
        fun x y z ↦ LinearScalar.ext (scalar_exch2 β (↑hα.unit⁻¹) hia_b x.val y.val z.val),
        fun x y z ↦ LinearScalar.ext (scalar_exch3 β (↑hα.unit⁻¹) hia_b x.val y.val z.val)⟩⟩

/-- Formula for `overAct` on `LinearScalar`. -/
@[simp, grind =] theorem overAct_eq (x y : LinearScalar k α β hα hβ hαβ) :
    overAct x y = ofVal (β * x.val + (1 - β) * y.val) := rfl

/-- Formula for `underAct` on `LinearScalar`. -/
@[simp, grind =] theorem underAct_eq (y x : LinearScalar k α β hα hβ hαβ) :
    underAct y x = ofVal ((↑hα.unit⁻¹ : k) * y.val + (1 - (↑hα.unit⁻¹ : k)) * x.val) := rfl

/-- First $R$-matrix component of `LinearScalar`: $R_1(x, y) = (1 - \alpha) x + \alpha y$. -/
@[simp, grind =] theorem ybeOp₁_eq (x y : LinearScalar k α β hα hβ hαβ) :
    ybeOp₁ x y = ofVal ((1 - α) * x.val + α * y.val) := by
  apply (underEquiv x).injective
  rw [underEquiv_apply, underAct_ybeOp₁]
  refine LinearScalar.ext (Eq.symm ?_)
  change (↑hα.unit⁻¹ : k) * ((1 - α) * x.val + α * y.val) + (1 - (↑hα.unit⁻¹ : k)) * x.val =
    y.val
  rw [add_comm ((1 - α) * x.val)]
  exact scalar_aff_cancel' (scalar_inv_mul hα) y.val x.val

/-- Second $R$-matrix component of `LinearScalar`: $R_2(x, y) = \beta x + (1 - \beta) y$. -/
@[simp, grind =] theorem ybeOp₂_eq (x y : LinearScalar k α β hα hβ hαβ) :
    ybeOp₂ x y = ofVal (β * x.val + (1 - β) * y.val) := by
  rw [ybeOp₂_eq_overAct, ybeOp₁_eq]
  ext
  calc β * x.val + (1 - β) * ((1 - α) * x.val + α * y.val)
      = β * x.val + (1 - β) * y.val + (1 - α) * (1 - β) * (x.val - y.val) := by ring
    _ = β * x.val + (1 - β) * y.val := by rw [hαβ]; ring

/-- Yang--Baxter $R$-matrix of `LinearScalar`:
$R(x, y) = ((1 - \alpha) x + \alpha y,\; \beta x + (1 - \beta) y)$. -/
@[simp, grind =] theorem ybeOp_eq (x y : LinearScalar k α β hα hβ hαβ) :
    ybeOp (x, y) =
      (ofVal ((1 - α) * x.val + α * y.val), ofVal (β * x.val + (1 - β) * y.val)) :=
  Prod.ext (ybeOp₁_eq x y) (ybeOp₂_eq x y)

/-- First inverse $R$-matrix component of `LinearScalar`:
$\overline{R}_1(x, y) = (1 - \beta^{-1}) x + \beta^{-1} y$. -/
@[simp, grind =] theorem ybeOpInv₁_eq (x y : LinearScalar k α β hα hβ hαβ) :
    ybeOpInv₁ x y =
      ofVal ((1 - (↑hβ.unit⁻¹ : k)) * x.val + (↑hβ.unit⁻¹ : k) * y.val) := by
  apply (overEquiv x).injective
  rw [overEquiv_apply, overAct_ybeOpInv₁]
  refine LinearScalar.ext (Eq.symm ?_)
  change β * ((1 - (↑hβ.unit⁻¹ : k)) * x.val + (↑hβ.unit⁻¹ : k) * y.val) + (1 - β) * x.val =
    y.val
  rw [add_comm ((1 - (↑hβ.unit⁻¹ : k)) * x.val)]
  exact scalar_aff_cancel (scalar_inv_mul hβ) y.val x.val

/-- Second inverse $R$-matrix component of `LinearScalar`:
$\overline{R}_2(x, y) = \alpha^{-1} x + (1 - \alpha^{-1}) y$. -/
@[simp, grind =] theorem ybeOpInv₂_eq (x y : LinearScalar k α β hα hβ hαβ) :
    ybeOpInv₂ x y =
      ofVal ((↑hα.unit⁻¹ : k) * x.val + (1 - (↑hα.unit⁻¹ : k)) * y.val) := by
  rw [ybeOpInv₂_eq_underAct, ybeOpInv₁_eq]
  ext
  have h1 : (1 - (↑hα.unit⁻¹ : k)) * (1 - (↑hβ.unit⁻¹ : k)) = 0 := by
    have hia_b := scalar_one_sub_inv_left (scalar_inv_mul hα) hαβ
    rw [mul_comm]; exact scalar_one_sub_inv_left (scalar_inv_mul hβ) (by rw [mul_comm]; exact hia_b)
  calc (↑hα.unit⁻¹ : k) * x.val + (1 - (↑hα.unit⁻¹ : k)) *
        ((1 - (↑hβ.unit⁻¹ : k)) * x.val + (↑hβ.unit⁻¹ : k) * y.val)
      = (↑hα.unit⁻¹ : k) * x.val + (1 - (↑hα.unit⁻¹ : k)) * y.val +
          (1 - (↑hα.unit⁻¹ : k)) * (1 - (↑hβ.unit⁻¹ : k)) * (x.val - y.val) := by ring
    _ = (↑hα.unit⁻¹ : k) * x.val + (1 - (↑hα.unit⁻¹ : k)) * y.val := by rw [h1]; ring

/-- Inverse Yang--Baxter $R$-matrix of `LinearScalar`:
$\overline{R}(x, y) = ((1 - \beta^{-1}) x + \beta^{-1} y,\;
\alpha^{-1} x + (1 - \alpha^{-1}) y)$. -/
@[simp, grind =] theorem ybeOpInv_eq (x y : LinearScalar k α β hα hβ hαβ) :
    ybeOpInv (x, y) =
      (ofVal ((1 - (↑hβ.unit⁻¹ : k)) * x.val + (↑hβ.unit⁻¹ : k) * y.val),
        ofVal ((↑hα.unit⁻¹ : k) * x.val + (1 - (↑hα.unit⁻¹ : k)) * y.val)) :=
  Prod.ext (ybeOpInv₁_eq x y) (ybeOpInv₂_eq x y)

end Algebra

end LinearScalar

/-- Raw linear scalar operator $R_{\alpha, \beta}(x, y) = ((1 - \alpha) x + \alpha y,\;
\beta x + (1 - \beta) y)$ on a commutative ring `k`. -/
@[expose] def linearScalarYBE {k : Type*} [CommRing k] (α β : k) (p : k × k) : k × k :=
  ((1 - α) * p.1 + α * p.2, β * p.1 + (1 - β) * p.2)

/-- Definitional unfolding of `PaperLib.Biquandle.linearScalarYBE`. -/
theorem linearScalarYBE_def {k : Type*} [CommRing k] (α β : k) (p : k × k) :
    linearScalarYBE α β p = ((1 - α) * p.1 + α * p.2, β * p.1 + (1 - β) * p.2) := rfl

/-- Pair evaluation formula for `PaperLib.Biquandle.linearScalarYBE`. -/
@[simp, grind =] theorem linearScalarYBE_apply {k : Type*} [CommRing k] (α β x y : k) :
    linearScalarYBE α β (x, y) = ((1 - α) * x + α * y, β * x + (1 - β) * y) := rfl

/-- Necessity of $(1 - \alpha)(1 - \beta) = 0$: if `α` is a unit in `k` and
`(1 - α) * (1 - β) ≠ 0`, then `PaperLib.Biquandle.linearScalarYBE α β` is not a set-theoretic
solution of the Yang--Baxter equation. -/
theorem not_isYBESolution_linearScalarYBE_of_ne_zero {k : Type*} [CommRing k] {α β : k}
    (hα : IsUnit α) (hne : (1 - α) * (1 - β) ≠ 0) :
    ¬ YangBaxter.IsYBESolution (linearScalarYBE α β) := by
  intro hybe
  have h010 := congrArg Prod.fst ((YangBaxter.isYBESolution_iff_forall _).mp hybe 0 1 0)
  simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, linearScalarYBE_apply] at h010
  have hmul : α * ((1 - α) * (1 - β)) = 0 := by
    have hsub := sub_eq_zero.mpr h010
    calc α * ((1 - α) * (1 - β))
        = (1 - α) * ((1 - α) * 0 + α * 1) +
            α * ((1 - α) * (β * 0 + (1 - β) * 1) + α * 0) -
            ((1 - α) * 0 + α * ((1 - α) * 1 + α * 0)) := by ring
      _ = 0 := hsub
  have hzero : (1 - α) * (1 - β) = 0 := by
    calc (1 - α) * (1 - β)
        = (↑hα.unit⁻¹ * ↑hα.unit) * ((1 - α) * (1 - β)) := by simp
      _ = (↑hα.unit⁻¹ : k) * (α * ((1 - α) * (1 - β))) := by
        rw [hα.unit_spec]; ring
      _ = 0 := by rw [hmul, mul_zero]
  exact hne hzero

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

/-- Positive witness of a nontrivial non-quandle linear scalar Yang--Baxter biquandle (`ZMod 4`
with $\alpha = 3$, $\beta = 3$, where $(1 - 3)(1 - 3) = 4 = 0$ and `overAct ≠ fun x _ ↦ x` and
`underAct ≠ fun y _ ↦ y`), plus a non-scalar `2 × 2` matrix witness over `ZMod 3`. -/
theorem exists_nontrivial_isYBEBiquandle :
    (∃ (X : Type) (instB : Biquandle X) (_ : Nontrivial X),
      IsYBEBiquandle (@ybeOp X instB) ∧
        (∃ x y : X, overAct x y ≠ x) ∧ (∃ y x : X, underAct y x ≠ y)) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) (ZMod 3))
      (hA : IsUnit A) (hB : IsUnit B) (hcomm : A * B = B * A) (hrel : (1 - A) * (1 - B) = 0),
      IsYBEBiquandle (ybeOp (X := LinearMatrix (ZMod 3) (Fin 2) A B hA hB hcomm hrel))) := by
  have h3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  have h33 : (1 - (3 : ZMod 4)) * (1 - 3) = 0 := by decide
  have hnt4 : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨⟨LinearScalar (ZMod 4) 3 3 h3 h3 h33, inferInstance, inferInstance,
      isYBEBiquandle_ybeOp _,
      ⟨LinearScalar.ofVal 0, LinearScalar.ofVal 1, fun h ↦ by
        have hval := congrArg LinearScalar.val h
        rw [LinearScalar.overAct_eq, LinearScalar.val_ofVal, LinearScalar.val_ofVal,
          LinearScalar.val_ofVal] at hval
        exact absurd hval (by decide)⟩,
      ⟨LinearScalar.ofVal 0, LinearScalar.ofVal 1, fun h ↦ by
        have hval := congrArg LinearScalar.val h
        have hu : (↑h3.unit⁻¹ : ZMod 4) = 3 := by
          have h1 : (↑h3.unit⁻¹ : ZMod 4) * 3 = 1 := by
            calc (↑h3.unit⁻¹ : ZMod 4) * 3 = ↑h3.unit⁻¹ * ↑h3.unit := by rw [h3.unit_spec]
              _ = 1 := Units.inv_mul h3.unit
          generalize (↑h3.unit⁻¹ : ZMod 4) = u at h1 ⊢
          revert u h1; decide
        rw [LinearScalar.underAct_eq, LinearScalar.val_ofVal, LinearScalar.val_ofVal,
          LinearScalar.val_ofVal, hu] at hval
        exact absurd hval (by decide)⟩⟩, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![2, 1]
  have hAA : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]; decide)
  have hBB : B * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]; decide)
  have hA : IsUnit A := ⟨⟨A, A, hAA, hAA⟩, rfl⟩
  have hB : IsUnit B := ⟨⟨B, B, hBB, hBB⟩, rfl⟩
  have hcomm : A * B = B * A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two]; decide)
  have hrel : (1 - A) * (1 - B) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.sum_univ_two]; decide)
  exact ⟨A, B, hA, hB, hcomm, hrel, isYBEBiquandle_ybeOp _⟩

/-- Negative witness on a nontrivial carrier (`ZMod 5` with $\alpha = 2, \beta = 2$): the map
$r(x, y) = (4 x + 2 y,\; 2 x + 4 y)$ is bijective and left/right invertible, yet
$(1 - \alpha)(1 - \beta) = 1 \ne 0$ so `r` fails the Yang--Baxter equation (and hence
`¬ IsYBEBiquandle r`). -/
theorem exists_nontrivial_not_isYBESolution_linearScalar :
    ∃ (k : Type) (_ : CommRing k) (_ : Nontrivial k) (α β : k),
      IsUnit α ∧ IsUnit β ∧ (1 - α) * (1 - β) ≠ 0 ∧
        Function.Bijective (linearScalarYBE α β) ∧
        (∀ x : k, Function.Bijective (YangBaxter.ybeLeft (linearScalarYBE α β) x)) ∧
        (∀ y : k, Function.Bijective (YangBaxter.ybeRight (linearScalarYBE α β) y)) ∧
        ¬ YangBaxter.IsYBESolution (linearScalarYBE α β) ∧
        ¬ IsYBEBiquandle (linearScalarYBE α β) := by
  have h2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have hne : (1 - (2 : ZMod 5)) * (1 - 2) ≠ 0 := by decide
  have hnot : ¬ YangBaxter.IsYBESolution (linearScalarYBE (2 : ZMod 5) 2) :=
    not_isYBESolution_linearScalarYBE_of_ne_zero h2 hne
  have hnt5 : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨ZMod 5, inferInstance, hnt5, 2, 2, h2, h2, hne, ?_, ?_, ?_, hnot,
    fun h ↦ hnot h.isYBESolution⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p ↦ (2 * p.1 + 4 * p.2, 4 * p.1 + 2 * p.2), ?_, ?_⟩
    · rintro ⟨x, y⟩; simp only [linearScalarYBE_apply]; revert x y; decide
    · rintro ⟨u, v⟩; simp only [linearScalarYBE_apply]; revert u v; decide
  · intro x
    refine Function.bijective_iff_has_inverse.mpr ⟨fun u ↦ 3 * (u + x), fun y ↦ ?_, fun u ↦ ?_⟩
    · simp only [YangBaxter.ybeLeft_apply, linearScalarYBE_apply]
      revert x y; decide
    · simp only [YangBaxter.ybeLeft_apply, linearScalarYBE_apply]
      revert x u; decide
  · intro y
    refine Function.bijective_iff_has_inverse.mpr ⟨fun v ↦ 3 * (v + y), fun x ↦ ?_, fun v ↦ ?_⟩
    · simp only [YangBaxter.ybeRight_apply, linearScalarYBE_apply]
      revert y x; decide
    · simp only [YangBaxter.ybeRight_apply, linearScalarYBE_apply]
      revert y v; decide

/-- Negative witness showing the Type~I condition in `IsYBEBiquandle` is independent of
non-degeneracy and bijectivity: on `Fin 2`, `r (x, y) = (y, x + 1)` is a non-degenerate, bijective
Yang--Baxter solution that fails the Type~I fixed-point condition. -/
theorem exists_nontrivial_nondegenerate_bijective_not_typeI :
    ∃ (X : Type) (_ : Nontrivial X) (r : X × X → X × X),
      YangBaxter.IsNondegenerateYBESolution r ∧ Function.Bijective r ∧ ¬ IsYBEBiquandle r := by
  let r : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun p ↦ (p.2, p.1 + 1)
  have hybe : YangBaxter.IsYBESolution r :=
    (YangBaxter.isYBESolution_iff_forall r).mpr (by decide)
  have hL : ∀ x : Fin 2, Function.Bijective (YangBaxter.ybeLeft r x) := fun _ ↦
    Function.bijective_id
  have hR : ∀ y : Fin 2, Function.Bijective (YangBaxter.ybeRight r y) := fun y ↦
    Function.bijective_iff_has_inverse.mpr
      ⟨(· + 1), fun x ↦ by revert x y; decide, fun x ↦ by revert x y; decide⟩
  have hnd : YangBaxter.IsNondegenerateYBESolution r :=
    (YangBaxter.isNondegenerateYBESolution_iff r).mpr ⟨hybe, hL, hR⟩
  have hbij : Function.Bijective r :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun p ↦ (p.2 + 1, p.1), by decide, by decide⟩
  refine ⟨Fin 2, inferInstance, r, hnd, hbij, fun h ↦ ?_⟩
  obtain ⟨x, hx, _⟩ := h.exists_unique_fix_left 0
  revert x hx
  decide

end PaperLib.Biquandle
