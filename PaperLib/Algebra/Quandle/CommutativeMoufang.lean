/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Loop.CommMoufang
public import PaperLib.Algebra.Quandle.Midpoint

/-!
# Commutative Quandles, Commutative Moufang Loops, and the Ježek--Kepka Theorem

Building on `PaperLib.Algebra.Quandle.Midpoint` and `PaperLib.Algebra.Loop.CommMoufang`,
this module formalizes the Belousov--Kepka--Němec correspondence associating a commutative Moufang
loop `Quandle.BasepointLoop Q e` to every commutative rack or quandle `Q` and basepoint `e : Q`,
proves the Ježek--Kepka theorem (`Quandle.medial_of_isCommutative_subrackClosure_le_three`) stating
that every commutative quandle generated as a subrack by at most three elements is medial, and
constructs the Kepka--Němec 81-element 4-generated non-medial commutative involutory quandle
`Quandle.KepkaNemec81` witnessing that the bound `3` is sharp.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Quandle.BasepointLoop`, `Quandle.BasepointLoop.equiv`, `Quandle.BasepointLoop.basepointAut`,
  `Quandle.BasepointLoop.loop`: the Belousov--Kepka--Němec basepoint loop on a commutative rack or
  quandle `Q` around `e : Q`, its canonical squaring-inverse automorphism, and its `Loop`
  structure.
* `Quandle.KepkaNemec81`, `Quandle.KepkaNemec81.equiv`, `Quandle.KepkaNemec81.instQuandle`,
  `Quandle.KepkaNemec81.gen₀`, `Quandle.KepkaNemec81.gen₁`, `Quandle.KepkaNemec81.gen₂`,
  `Quandle.KepkaNemec81.gen₃`, `Quandle.KepkaNemec81.genSet`: the Kepka--Němec 81-element
  4-generated non-medial commutative kei built on `Loop.CommMoufang81`.

## Main results

* `Shelf.IsCommutative.act_act_eq_of_act_eq`: four-variable diagonal identity
  `x ◃ u = y ◃ v → (x ◃ y) ◃ (u ◃ v) = x ◃ u` in any commutative rack.
* `Quandle.BasepointLoop.leftInv_mul`, `Quandle.BasepointLoop.sq_mul_mul`,
  `Quandle.BasepointLoop.hasInverseProperty`, `Quandle.BasepointLoop.isMoufang`,
  `Quandle.BasepointLoop.mul_assoc_iff_medial`: properties of `Quandle.BasepointLoop Q e`, showing
  it is a commutative Moufang loop that is associative if and only if `Q` is medial.
* `Quandle.medial_of_isCommutative_subrackClosure_triple`,
  `Quandle.medial_of_isCommutative_subrackClosure_le_three`,
  `Quandle.medial_of_isCommutative_subrackClosure_range_le_three`: the Ježek--Kepka theorem for
  commutative quandles generated as a subrack by at most three elements.
* `Loop.CommMoufang81.leftInv_eq_inv`, `Quandle.KepkaNemec81.card_eq`,
  `Quandle.KepkaNemec81.isCommutative`, `Quandle.KepkaNemec81.isInvolutory`,
  `Quandle.KepkaNemec81.isCocommutative`, `Quandle.KepkaNemec81.isLatin`,
  `Quandle.KepkaNemec81.not_medial`, `Quandle.KepkaNemec81.encard_genSet`,
  `Quandle.KepkaNemec81.subrackClosure_genSet`,
  `Quandle.exists_four_gen_isCommutative_isInvolutory_not_medial`: verification that
  `Quandle.KepkaNemec81` is an 81-element 4-generated non-medial commutative kei, showing the
  3-generator bound in the Ježek--Kepka theorem is sharp.

## References

* R. H. Bruck, *A Survey of Binary Systems* (1958), Springer.
* V. D. Belousov, *Foundations of the Theory of Quasigroups and Loops* (1967), Nauka.
* J. Ježek and T. Kepka, *Medial Groupoids* (1983), Rozpravy Československé Akademie Věd.
* T. Kepka and P. Němec, *Commutative Moufang loops and distributive groupoids of small orders*
  (1981), Czechoslovak Mathematical Journal 31(4), 633--669.

## Tags

quandle, rack, commutative quandle, commutative Moufang loop, Ježek--Kepka theorem, kei
-/

public section

open scoped Quandles

/-! ### Belousov--Kepka--Němec Commutative Moufang Loop of a Commutative Quandle -/

namespace Shelf

/-- Four-variable diagonal identity in any commutative rack `R`: whenever `x ◃ u = y ◃ v`, one has
`(x ◃ y) ◃ (u ◃ v) = x ◃ u`. -/
theorem IsCommutative.act_act_eq_of_act_eq {R : Type*} [Rack R] (hc : IsCommutative R)
    {x y u v : R} (h : x ◃ u = y ◃ v) : (x ◃ y) ◃ (u ◃ v) = x ◃ u := by
  apply (Rack.left_cancel x).mp
  calc x ◃ ((x ◃ y) ◃ (u ◃ v))
      = (x ◃ (x ◃ y)) ◃ (x ◃ (u ◃ v)) := Shelf.self_distrib
    _ = (x ◃ (x ◃ y)) ◃ ((x ◃ u) ◃ (x ◃ v)) := congrArg ((x ◃ (x ◃ y)) ◃ ·) Shelf.self_distrib
    _ = (x ◃ (x ◃ y)) ◃ ((y ◃ v) ◃ (x ◃ v)) := by rw [h]
    _ = (x ◃ (x ◃ y)) ◃ ((v ◃ y) ◃ (v ◃ x)) := by rw [hc y v, hc x v]
    _ = (x ◃ (x ◃ y)) ◃ (v ◃ (y ◃ x)) := by rw [← Shelf.self_distrib]
    _ = ((x ◃ y) ◃ x) ◃ ((x ◃ y) ◃ v) := by rw [hc x (x ◃ y), hc y x, hc v (x ◃ y)]
    _ = (x ◃ y) ◃ (x ◃ v) := by rw [← Shelf.self_distrib]
    _ = x ◃ (y ◃ v) := by rw [← Shelf.self_distrib]
    _ = x ◃ (x ◃ u) := by rw [← h]

end Shelf

namespace Quandle

/-- Carrier of the Belousov--Kepka--Němec basepoint loop on a commutative rack or quandle `Q`
around a chosen basepoint `e : Q`, with identity `⟨e⟩` and multiplication
`x * y = ⟨e ◃⁻¹ (x.val ◃ y.val)⟩`. -/
@[ext]
structure BasepointLoop (Q : Type*) (e : Q) where
  /-- Wraps an element of `Q` into `Quandle.BasepointLoop Q e`. -/
  ofVal ::
  /-- Extracts the underlying element of `Q`. -/
  val : Q

namespace BasepointLoop

section Carrier
variable {Q : Type*} {e : Q}

/-- Extracting `.val` after `Quandle.BasepointLoop.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : Q) : (ofVal x : BasepointLoop Q e).val = x := rfl

/-- Wrapping `x.val` via `Quandle.BasepointLoop.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : BasepointLoop Q e) : ofVal x.val = x := rfl

variable (Q e) in
/-- Canonical bijection between `Quandle.BasepointLoop Q e` and `Q`. -/
@[expose] def equiv : BasepointLoop Q e ≃ Q := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.BasepointLoop.equiv Q e`. -/
@[simp, grind =] theorem equiv_apply (x : BasepointLoop Q e) : equiv Q e x = x.val := rfl

/-- Evaluation of `(Quandle.BasepointLoop.equiv Q e).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : Q) : (equiv Q e).symm x = ofVal x := rfl

/-- `Quandle.BasepointLoop Q e` is always nonempty (`ofVal e`). -/
instance instNonempty : Nonempty (BasepointLoop Q e) := ⟨ofVal e⟩

/-- `Quandle.BasepointLoop Q e` is inhabited by `ofVal e`. -/
instance instInhabited : Inhabited (BasepointLoop Q e) := ⟨ofVal e⟩

/-- `Quandle.BasepointLoop Q e` is a subsingleton whenever `Q` is a subsingleton. -/
instance instSubsingleton [Subsingleton Q] : Subsingleton (BasepointLoop Q e) :=
  (equiv Q e).injective.subsingleton

/-- `Quandle.BasepointLoop Q e` is nontrivial whenever `Q` is nontrivial. -/
instance instNontrivial [Nontrivial Q] : Nontrivial (BasepointLoop Q e) :=
  (equiv Q e).symm.injective.nontrivial

/-- `Quandle.BasepointLoop Q e` is finite whenever `Q` is finite. -/
instance instFinite [Finite Q] : Finite (BasepointLoop Q e) :=
  Finite.of_equiv Q (equiv Q e).symm

/-- `Quandle.BasepointLoop Q e` carries a canonical `Fintype` structure whenever `Q` does. -/
instance instFintype [Fintype Q] : Fintype (BasepointLoop Q e) :=
  Fintype.ofEquiv Q (equiv Q e).symm

/-- `Quandle.BasepointLoop Q e` inherits decidable equality from `Q`. -/
instance instDecidableEq [DecidableEq Q] : DecidableEq (BasepointLoop Q e) :=
  (equiv Q e).decidableEq

/-- Identity element `⟨e⟩` of `Quandle.BasepointLoop Q e`. -/
instance instOne : One (BasepointLoop Q e) := ⟨⟨e⟩⟩

/-- Underlying element of `1 : BasepointLoop Q e` is `e`. -/
@[simp, grind =] theorem val_one : (1 : BasepointLoop Q e).val = e := rfl

end Carrier

section RackOps
variable {Q : Type*} [Rack Q] {e : Q}

/-- Multiplication `x * y = ⟨e ◃⁻¹ (x.val ◃ y.val)⟩` on `Quandle.BasepointLoop Q e`. -/
instance instMul : Mul (BasepointLoop Q e) where
  mul x y := ⟨e ◃⁻¹ (x.val ◃ y.val)⟩

/-- Underlying element of `x * y` in `BasepointLoop Q e` is `e ◃⁻¹ (x.val ◃ y.val)`. -/
@[simp, grind =] theorem val_mul (x y : BasepointLoop Q e) :
    (x * y).val = e ◃⁻¹ (x.val ◃ y.val) := rfl

/-- Applying `e ◃ ·` to `(x * y).val` recovers `x.val ◃ y.val`. -/
theorem act_basepoint_val_mul (x y : BasepointLoop Q e) :
    e ◃ (x * y).val = x.val ◃ y.val :=
  Rack.act_invAct_eq e (x.val ◃ y.val)

/-- Applying `z ↦ e ◃ (e ◃ z)` to `((x * y) * (z * w)).val` yields
`(x.val ◃ y.val) ◃ (z.val ◃ w.val)`. -/
theorem act_act_basepoint_val_mul_mul (x y z w : BasepointLoop Q e) :
    e ◃ (e ◃ ((x * y) * (z * w)).val) = (x.val ◃ y.val) ◃ (z.val ◃ w.val) := by
  have hinv := (Rack.innerAut e).symm.map_act (x.val ◃ y.val) (z.val ◃ w.val)
  simp only [Rack.innerAut_symm_apply] at hinv
  rw [act_basepoint_val_mul, val_mul, val_mul, ← hinv, Rack.act_invAct_eq]

variable (e) in
/-- Canonical multiplicative automorphism `x ↦ ⟨e ◃ x.val⟩` of `BasepointLoop Q e`, with inverse
`x ↦ ⟨e ◃⁻¹ x.val⟩`. -/
@[expose] def basepointAut : BasepointLoop Q e ≃* BasepointLoop Q e where
  toFun x := ⟨e ◃ x.val⟩
  invFun y := ⟨e ◃⁻¹ y.val⟩
  left_inv x := BasepointLoop.ext (Rack.invAct_act_eq e x.val)
  right_inv y := BasepointLoop.ext (Rack.act_invAct_eq e y.val)
  map_mul' x y := BasepointLoop.ext <| by
    simp only [val_mul, Rack.act_invAct_eq, ← Shelf.self_distrib, Rack.invAct_act_eq]

/-- Evaluation of `BasepointLoop.basepointAut e`. -/
@[simp, grind =] theorem basepointAut_apply (x : BasepointLoop Q e) :
    basepointAut e x = ⟨e ◃ x.val⟩ := rfl

/-- Evaluation of `(BasepointLoop.basepointAut e).symm`. -/
@[simp, grind =] theorem basepointAut_symm_apply (y : BasepointLoop Q e) :
    (basepointAut e).symm y = ⟨e ◃⁻¹ y.val⟩ := rfl

/-- Reconstruction of the rack operation from loop multiplication and `basepointAut e`:
`x.val ◃ y.val = (basepointAut e (x * y)).val`. -/
theorem act_eq_val_basepointAut_mul (x y : BasepointLoop Q e) :
    x.val ◃ y.val = (basepointAut e (x * y)).val :=
  (Rack.act_invAct_eq e (x.val ◃ y.val)).symm

end RackOps

section QuandleAut
variable {Q : Type*} [Quandle Q] {e : Q}

/-- `basepointAut e` preserves the loop identity `1`. -/
@[grind =] theorem basepointAut_one : basepointAut e 1 = 1 :=
  BasepointLoop.ext Quandle.fix

/-- `basepointAut e` inverts squaring: `basepointAut e (x * x) = x`. -/
@[grind =] theorem basepointAut_mul_self (x : BasepointLoop Q e) :
    basepointAut e (x * x) = x :=
  BasepointLoop.ext ((Rack.act_invAct_eq e (x.val ◃ x.val)).trans Quandle.fix)

/-- `(basepointAut e).symm` coincides with squaring `x ↦ x * x` in `BasepointLoop Q e`. -/
theorem basepointAut_symm_eq_sq (x : BasepointLoop Q e) :
    (basepointAut e).symm x = x * x :=
  BasepointLoop.ext (congrArg (e ◃⁻¹ ·) Quandle.fix.symm)

/-- Squaring `basepointAut e x` recovers `x`: `basepointAut e x * basepointAut e x = x`. -/
@[grind =] theorem mul_self_basepointAut (x : BasepointLoop Q e) :
    basepointAut e x * basepointAut e x = x := by
  rw [← (basepointAut e).map_mul, basepointAut_mul_self]

end QuandleAut

section CommutativeLoop
variable {Q : Type*} [Rack Q]

/-- Constructive `Loop` structure on `Quandle.BasepointLoop Q e` for any commutative rack `Q`, with
`ldiv x w = ⟨x.val ◃⁻¹ (e ◃ w.val)⟩` and `rdiv w y = ⟨y.val ◃⁻¹ (e ◃ w.val)⟩`. -/
@[expose, instance_reducible]
def loop (hc : Shelf.IsCommutative Q) (e : Q) : Loop (BasepointLoop Q e) where
  one := 1
  mul := (· * ·)
  ldiv x w := ⟨x.val ◃⁻¹ (e ◃ w.val)⟩
  rdiv w y := ⟨y.val ◃⁻¹ (e ◃ w.val)⟩
  one_mul y := BasepointLoop.ext (Rack.invAct_act_eq e y.val)
  mul_one x := BasepointLoop.ext <| by
    change e ◃⁻¹ (x.val ◃ e) = x.val
    rw [hc x.val e, Rack.invAct_act_eq]
  mul_ldiv_cancel x w := BasepointLoop.ext <| by
    change e ◃⁻¹ (x.val ◃ (x.val ◃⁻¹ (e ◃ w.val))) = w.val
    rw [Rack.act_invAct_eq, Rack.invAct_act_eq]
  ldiv_mul_cancel x y := BasepointLoop.ext <| by
    change x.val ◃⁻¹ (e ◃ (e ◃⁻¹ (x.val ◃ y.val))) = y.val
    rw [Rack.act_invAct_eq, Rack.invAct_act_eq]
  rdiv_mul_cancel w y := BasepointLoop.ext <| by
    change e ◃⁻¹ ((y.val ◃⁻¹ (e ◃ w.val)) ◃ y.val) = w.val
    rw [hc _ y.val, Rack.act_invAct_eq, Rack.invAct_act_eq]
  mul_rdiv_cancel x y := BasepointLoop.ext <| by
    change y.val ◃⁻¹ (e ◃ (e ◃⁻¹ (x.val ◃ y.val))) = x.val
    rw [Rack.act_invAct_eq, hc x.val y.val, Rack.invAct_act_eq]

/-- Formula for left division in `BasepointLoop.loop hc e`. -/
theorem val_ldiv (hc : Shelf.IsCommutative Q) (e : Q) (x w : BasepointLoop Q e) :
    (@Quasigroup.ldiv _ (loop hc e).toQuasigroup x w).val = x.val ◃⁻¹ (e ◃ w.val) := rfl

/-- Formula for right division in `BasepointLoop.loop hc e`. -/
theorem val_rdiv (hc : Shelf.IsCommutative Q) (e : Q) (w y : BasepointLoop Q e) :
    (@Quasigroup.rdiv _ (loop hc e).toQuasigroup w y).val = y.val ◃⁻¹ (e ◃ w.val) := rfl

/-- `BasepointLoop Q e` is a commutative loop whenever `Q` is a commutative rack. -/
theorem isCommutative (hc : Shelf.IsCommutative Q) (e : Q) :
    @Loop.IsCommutative (BasepointLoop Q e) (loop hc e) :=
  fun x y ↦ BasepointLoop.ext (congrArg (e ◃⁻¹ ·) (hc x.val y.val))

/-- Left inverse in `BasepointLoop.loop hc e` is `⟨x.val ◃⁻¹ e⟩`. -/
theorem val_leftInv (hc : Shelf.IsCommutative Q) (e : Q) (x : BasepointLoop Q e) :
    (@Loop.leftInv _ (loop hc e) x).val = x.val ◃⁻¹ e := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  change (x.val ◃⁻¹ (e ◃ e)) = x.val ◃⁻¹ e
  rw [hc.act_self e]

/-- Right inverse in `BasepointLoop.loop hc e` is `⟨x.val ◃⁻¹ e⟩`. -/
theorem val_rightInv (hc : Shelf.IsCommutative Q) (e : Q) (x : BasepointLoop Q e) :
    (@Loop.rightInv _ (loop hc e) x).val = x.val ◃⁻¹ e := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  change (x.val ◃⁻¹ (e ◃ e)) = x.val ◃⁻¹ e
  rw [hc.act_self e]

/-- Left inversion on `BasepointLoop Q e` is a loop homomorphism:
`leftInv (x * y) = leftInv x * leftInv y`. -/
theorem leftInv_mul (hc : Shelf.IsCommutative Q) (e : Q) (x y : BasepointLoop Q e) :
    @Loop.leftInv _ (loop hc e) (x * y) =
      @Loop.leftInv _ (loop hc e) x * @Loop.leftInv _ (loop hc e) y := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  apply Loop.leftInv_eq_iff.mpr
  apply BasepointLoop.ext
  let u : Q := (Loop.leftInv x).val
  let v : Q := (Loop.leftInv y).val
  have hxu : x.val ◃ u = e := by
    dsimp [u]; rw [val_leftInv hc e x, Rack.act_invAct_eq]
  have hyv : y.val ◃ v = e := by
    dsimp [v]; rw [val_leftInv hc e y, Rack.act_invAct_eq]
  have hdiag : (x.val ◃ y.val) ◃ (u ◃ v) = e :=
    (hc.act_act_eq_of_act_eq (hxu.trans hyv.symm)).trans hxu
  have hinv := (Rack.innerAut e).symm.map_act (u ◃ v) (x.val ◃ y.val)
  simp only [Rack.innerAut_symm_apply] at hinv
  have hee : e ◃⁻¹ e = e :=
    (Rack.left_cancel e).mp ((Rack.act_invAct_eq e e).trans (hc.act_self e).symm)
  change e ◃⁻¹ ((e ◃⁻¹ (u ◃ v)) ◃ (e ◃⁻¹ (x.val ◃ y.val))) = e
  rw [← hinv, hc (u ◃ v) (x.val ◃ y.val), hdiag, hee, hee]

/-- Square-product law in `BasepointLoop Q e`: `(a * b) * (a * c) = (a * a) * (b * c)`. -/
theorem sq_mul_mul (hc : Shelf.IsCommutative Q) (e : Q) (a b c : BasepointLoop Q e) :
    (a * b) * (a * c) = (a * a) * (b * c) := by
  apply BasepointLoop.ext
  apply (Rack.left_cancel e).mp
  apply (Rack.left_cancel e).mp
  rw [act_act_basepoint_val_mul_mul, act_act_basepoint_val_mul_mul, ← Shelf.self_distrib,
    hc.act_self a.val]

/-- `BasepointLoop Q e` satisfies `Loop.HasLeftInverseProperty`. -/
theorem hasLeftInverseProperty (hc : Shelf.IsCommutative Q) (e : Q) :
    @Loop.HasLeftInverseProperty (BasepointLoop Q e) (loop hc e) := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  intro a p
  have hal : a * Loop.leftInv a = 1 := by
    rw [isCommutative hc e a (Loop.leftInv a), Loop.leftInv_mul]
  have h1 := sq_mul_mul hc e a (Loop.leftInv a) (a * p)
  rw [hal, one_mul] at h1
  have h2 := sq_mul_mul hc e a 1 p
  rw [mul_one, one_mul] at h2
  exact Quasigroup.mul_left_cancel (h1.symm.trans h2)

/-- `BasepointLoop Q e` satisfies `Loop.HasRightInverseProperty`. -/
theorem hasRightInverseProperty (hc : Shelf.IsCommutative Q) (e : Q) :
    @Loop.HasRightInverseProperty (BasepointLoop Q e) (loop hc e) := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  have hlip := hasLeftInverseProperty hc e
  have h2 := hlip.hasTwoSidedInverses
  intro a p
  rw [isCommutative hc e (p * a) (Loop.rightInv a), ← h2 a, isCommutative hc e p a]
  exact hlip a p

/-- `BasepointLoop Q e` satisfies `Loop.HasInverseProperty`. -/
theorem hasInverseProperty (hc : Shelf.IsCommutative Q) (e : Q) :
    @Loop.HasInverseProperty (BasepointLoop Q e) (loop hc e) :=
  ⟨hasLeftInverseProperty hc e, hasRightInverseProperty hc e⟩

/-- **Belousov--Kepka--Němec Theorem**: for every commutative rack (or quandle) `Q` and basepoint
`e : Q`, `BasepointLoop Q e` is a Moufang loop (and hence a commutative Moufang loop). -/
theorem isMoufang (hc : Shelf.IsCommutative Q) (e : Q) :
    @Loop.IsMoufang (BasepointLoop Q e) (loop hc e) := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  have hip := hasInverseProperty hc e
  intro a w z
  let v : BasepointLoop Q e := Loop.leftInv (a * z)
  let u : BasepointLoop Q e := w * (a * z)
  have huv : u * v = w := by
    dsimp [u, v]
    rw [hip.leftInv_eq_rightInv (a * z)]
    exact hip.2 (a * z) w
  have hav : Loop.rightInv (a * v) = z := by
    rw [← hip.leftInv_eq_rightInv (a * v), leftInv_mul hc e a v]
    dsimp [v]
    rw [hip.leftInv_leftInv (a * z)]
    exact hip.1 a z
  have hsq : (a * u) * (a * v) = (a * a) * w := by
    rw [sq_mul_mul hc e a u v, huv]
  have hflex : (a * w) * a = (a * a) * w := by
    simpa only [mul_one] using sq_mul_mul hc e a w 1
  calc a * (w * (a * z)) = a * u := rfl
    _ = ((a * u) * (a * v)) * Loop.rightInv (a * v) := (hip.2 (a * v) (a * u)).symm
    _ = ((a * a) * w) * z := by rw [hsq, hav]
    _ = ((a * w) * a) * z := by rw [← hflex]

/-- Multiplication on `BasepointLoop Q e` is associative if and only if `Q` is medial
(`Shelf.Medial Q`). -/
theorem mul_assoc_iff_medial (hc : Shelf.IsCommutative Q) (e : Q) :
    (∀ x y z : BasepointLoop Q e, (x * y) * z = x * (y * z)) ↔ Shelf.Medial Q := by
  let _ : Loop (BasepointLoop Q e) := loop hc e
  have hcomm := isCommutative hc e
  refine ⟨fun hassoc ↦ ⟨fun x y z w ↦ ?_⟩, fun hmed x y z ↦ ?_⟩
  · have h4 : (ofVal (e := e) x * ofVal y) * (ofVal z * ofVal w) =
        (ofVal x * ofVal z) * (ofVal y * ofVal w) := by
      rw [← hassoc, hassoc (ofVal x) (ofVal y) (ofVal z), hcomm (ofVal y) (ofVal z),
        ← hassoc (ofVal x) (ofVal z) (ofVal y), hassoc]
    simpa only [act_act_basepoint_val_mul_mul] using
      congrArg (fun t : BasepointLoop Q e ↦ e ◃ (e ◃ t.val)) h4
  · have hmed' : (x * y) * (1 * z) = (x * 1) * (y * z) := by
      apply BasepointLoop.ext
      apply (Rack.left_cancel e).mp
      apply (Rack.left_cancel e).mp
      rw [act_act_basepoint_val_mul_mul, act_act_basepoint_val_mul_mul]
      exact hmed.medial x.val y.val e z.val
    simpa only [one_mul, mul_one] using hmed'

end CommutativeLoop

end BasepointLoop

/-! ### The Ježek--Kepka Theorem for 3-Generated Commutative Quandles -/

/-- **Ježek--Kepka Theorem** (explicit 3-element cover form): if a commutative quandle `Q` is
generated as a subrack by a subset `S ⊆ {e, a, b}`, then `Q` is medial (`Shelf.Medial Q`). -/
theorem medial_of_isCommutative_subrackClosure_triple {Q : Type*} [Quandle Q]
    (hc : Shelf.IsCommutative Q) {S : Set Q} (hS : Subrack.closure S = ⊤)
    (e a b : Q) (hsub : S ⊆ {e, a, b}) : Shelf.Medial Q := by
  -- Step 1: Work in the basepoint commutative Moufang loop `L` with `φ = basepointAut e`.
  let L := BasepointLoop Q e
  let _ : Loop L := BasepointLoop.loop hc e
  let φ : L ≃* L := BasepointLoop.basepointAut e
  let φHom : L →* L :=
    { toFun := φ
      map_one' := BasepointLoop.basepointAut_one
      map_mul' := φ.map_mul }
  have hpre_subloop : ∀ {K : Set L}, Loop.IsSubloop K → Loop.IsSubloop (φ ⁻¹' K) := by
    intro K hK
    refine ⟨by change φ 1 ∈ K; rw [BasepointLoop.basepointAut_one]; exact hK.one_mem,
      fun u v hu hv ↦ by change φ (u * v) ∈ K; rw [φ.map_mul]; exact hK.mul_mem hu hv,
      fun u v hu hv ↦ by
        change φHom (Quasigroup.ldiv u v) ∈ K
        rw [Loop.map_ldiv]
        exact hK.ldiv_mem hu hv,
      fun u v hu hv ↦ by
        change φHom (Quasigroup.rdiv u v) ∈ K
        rw [Loop.map_rdiv]
        exact hK.rdiv_mem hu hv⟩
  -- Step 2: Build the ascending chain of associative 2-generated subloops `H k` closed under `φ`.
  let H : ℕ → Set L := fun k ↦
    Loop.subloopClosure ({(⇑φ)^[k] ⟨a⟩, (⇑φ)^[k] ⟨b⟩} : Set L)
  have hH_sub : ∀ k, Loop.IsSubloop (H k) := fun k ↦ Loop.isSubloop_subloopClosure _
  have hH_assoc : ∀ k {x y z : L}, x ∈ H k → y ∈ H k → z ∈ H k → (x * y) * z = x * (y * z) :=
    fun k {_ _ _} hx hy hz ↦
      Loop.mul_assoc_on_subloopClosure_pair (BasepointLoop.isCommutative hc e)
        (BasepointLoop.isMoufang hc e) ((⇑φ)^[k] ⟨a⟩) ((⇑φ)^[k] ⟨b⟩) hx hy hz
  have hH_succ : ∀ k, H k ⊆ H (k + 1) := fun k ↦ by
    apply Loop.subloopClosure_minimal (hH_sub (k + 1))
    rintro u (rfl | rfl)
    · have ha' : φ ((⇑φ)^[k] ⟨a⟩) ∈ H (k + 1) := by
        rw [← Function.iterate_succ_apply' (⇑φ) k]
        exact Loop.subset_subloopClosure _ (Set.mem_insert _ _)
      rw [← BasepointLoop.mul_self_basepointAut ((⇑φ)^[k] ⟨a⟩)]
      exact (hH_sub (k + 1)).mul_mem ha' ha'
    · have hb' : φ ((⇑φ)^[k] ⟨b⟩) ∈ H (k + 1) := by
        rw [← Function.iterate_succ_apply' (⇑φ) k]
        exact Loop.subset_subloopClosure _ (Set.mem_insert_of_mem _ rfl)
      rw [← BasepointLoop.mul_self_basepointAut ((⇑φ)^[k] ⟨b⟩)]
      exact (hH_sub (k + 1)).mul_mem hb' hb'
  have hH_mono : Monotone H := monotone_nat_of_le_succ hH_succ
  have hφ_mem : ∀ k {u : L}, u ∈ H k → φ u ∈ H (k + 1) := fun k {u} hu ↦ by
    refine Loop.subloopClosure_minimal (hpre_subloop (hH_sub (k + 1))) ?_ hu
    rintro w (rfl | rfl)
    · change φ ((⇑φ)^[k] ⟨a⟩) ∈ H (k + 1)
      rw [← Function.iterate_succ_apply' (⇑φ) k]
      exact Loop.subset_subloopClosure _ (Set.mem_insert _ _)
    · change φ ((⇑φ)^[k] ⟨b⟩) ∈ H (k + 1)
      rw [← Function.iterate_succ_apply' (⇑φ) k]
      exact Loop.subset_subloopClosure _ (Set.mem_insert_of_mem _ rfl)
  -- Step 3: Show `⋃ k, H k` forms a subrack `U` of `Q` containing `{e, a, b}`, hence `U = ⊤`.
  let U : Subrack Q :=
    { carrier := {q : Q | (⟨q⟩ : L) ∈ ⋃ k : ℕ, H k}
      act_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
        let m := max i j
        have h₁m : (⟨q₁⟩ : L) ∈ H m := hH_mono (le_max_left i j) hi
        have h₂m : (⟨q₂⟩ : L) ∈ H m := hH_mono (le_max_right i j) hj
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        have hmul : φ ((⟨q₁⟩ : L) * ⟨q₂⟩) = ⟨q₁ ◃ q₂⟩ :=
          BasepointLoop.ext (Rack.act_invAct_eq e (q₁ ◃ q₂))
        rw [← hmul]
        exact hφ_mem m ((hH_sub m).mul_mem h₁m h₂m)
      invAct_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
        let m := max i j
        have h₁m : (⟨q₁⟩ : L) ∈ H m := hH_mono (le_max_left i j) hi
        have h₂m : (⟨q₂⟩ : L) ∈ H m := hH_mono (le_max_right i j) hj
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        have hsq : φ.symm (⟨q₂⟩ : L) ∈ H m := by
          rw [BasepointLoop.basepointAut_symm_eq_sq]
          exact (hH_sub m).mul_mem h₂m h₂m
        have hldiv : Quasigroup.ldiv (⟨q₁⟩ : L) (φ.symm ⟨q₂⟩) = ⟨q₁ ◃⁻¹ q₂⟩ :=
          BasepointLoop.ext (congrArg (q₁ ◃⁻¹ ·) (Rack.act_invAct_eq e q₂))
        rw [← hldiv]
        exact (hH_sub m).ldiv_mem h₁m hsq }
  have htriple : ({e, a, b} : Set Q) ⊆ U := by
    rintro q (rfl | rfl | rfl)
    · exact Set.mem_iUnion.mpr ⟨0, (hH_sub 0).one_mem⟩
    · exact Set.mem_iUnion.mpr ⟨0, Loop.subset_subloopClosure _ (Set.mem_insert _ _)⟩
    · exact Set.mem_iUnion.mpr ⟨0, Loop.subset_subloopClosure _ (Set.mem_insert_of_mem _ rfl)⟩
  have hU_top : U = ⊤ := top_unique (hS ▸ Subrack.closure_le.mpr (hsub.trans htriple))
  -- Step 4: Every triple in `L` lies in a common `H m`, so `L` is associative and `Q` is medial.
  have huniv : ∀ u : L, ∃ k : ℕ, u ∈ H k := fun u ↦ by
    have hu : u.val ∈ U := hU_top ▸ Subrack.mem_top u.val
    exact Set.mem_iUnion.mp hu
  refine (BasepointLoop.mul_assoc_iff_medial hc e).mp fun x y z ↦ ?_
  obtain ⟨i, hi⟩ := huniv x
  obtain ⟨j, hj⟩ := huniv y
  obtain ⟨l, hl⟩ := huniv z
  let m := max (max i j) l
  exact hH_assoc m
    (hH_mono ((le_max_left i j).trans (le_max_left _ l)) hi)
    (hH_mono ((le_max_right i j).trans (le_max_left _ l)) hj)
    (hH_mono (le_max_right _ l) hl)

/-- **Ježek--Kepka Theorem**: every commutative quandle `Q` generated as a subrack by a subset
`S : Set Q` of extended cardinality `S.encard ≤ 3` is medial (`Shelf.Medial Q`). -/
theorem medial_of_isCommutative_subrackClosure_le_three {Q : Type*} [Quandle Q]
    (hc : Shelf.IsCommutative Q) {S : Set Q} (hS : Subrack.closure S = ⊤)
    (hcard : S.encard ≤ 3) : Shelf.Medial Q := by
  by_cases hne : Nonempty Q
  · obtain ⟨e₀⟩ := hne
    have hcard' : S.encard ≤ (3 : ℕ) := hcard
    obtain ⟨_, n, hn, hn3⟩ := Set.encard_le_coe_iff.mp hcard'
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have h0 : S = ∅ := Set.encard_eq_zero.mp hn
      exact medial_of_isCommutative_subrackClosure_triple hc hS e₀ e₀ e₀
        (h0 ▸ Set.empty_subset _)
    · obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hn
      exact medial_of_isCommutative_subrackClosure_triple hc hS x x x
        (by simp)
    · obtain ⟨x, y, _, rfl⟩ := Set.encard_eq_two.mp hn
      exact medial_of_isCommutative_subrackClosure_triple hc hS x y y
        (by intro u hu; simpa using hu)
    · obtain ⟨x, y, z, _, _, _, rfl⟩ := Set.encard_eq_three.mp hn
      exact medial_of_isCommutative_subrackClosure_triple hc hS x y z Set.Subset.rfl
  · exact ⟨fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- Indexed finite-generator corollary of the Ježek--Kepka theorem: if `X` is a `Fintype` with
`Fintype.card X ≤ 3` and `f : X → Q` generates a commutative quandle `Q` as a subrack, then `Q` is
medial. -/
theorem medial_of_isCommutative_subrackClosure_range_le_three {Q X : Type*} [Quandle Q]
    [Fintype X] (hc : Shelf.IsCommutative Q) (hcard : Fintype.card X ≤ 3)
    (f : X → Q) (hf : Subrack.closure (Set.range f) = ⊤) : Shelf.Medial Q := by
  refine medial_of_isCommutative_subrackClosure_le_three hc hf ?_
  calc (Set.range f).encard = (f '' Set.univ).encard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set X).encard := Set.encard_image_le f Set.univ
    _ = Fintype.card X := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    _ ≤ 3 := Nat.cast_le.mpr hcard

end Quandle

/-! ### The Kepka--Němec Order-81 Non-Medial 4-Generated Commutative Kei -/

namespace Loop.CommMoufang81

/-- On `Loop.CommMoufang81`, `Loop.leftInv` coincides with coordinate negation
`Loop.CommMoufang81.inv`. -/
@[simp, grind =] theorem leftInv_eq_inv (u : Loop.CommMoufang81) :
    Loop.leftInv u = inv u := by
  rw [Loop.leftInv_def, rdiv_eq_mul_inv, one_mul]

end Loop.CommMoufang81

namespace Quandle

/-- The Kepka--Němec 81-element non-medial commutative involutory quandle (kei), realized on the
exponent-3 commutative Moufang loop `Loop.CommMoufang81` with operation
`x ◃ y = ⟨Loop.leftInv (x.val * y.val)⟩`. -/
@[ext]
structure KepkaNemec81 where
  /-- Wraps an element of `Loop.CommMoufang81` into `Quandle.KepkaNemec81`. -/
  ofLoop ::
  /-- Extracts the underlying element of `Loop.CommMoufang81`. -/
  val : Loop.CommMoufang81
  deriving DecidableEq

namespace KepkaNemec81

/-- Extracting `.val` after `Quandle.KepkaNemec81.ofLoop` recovers `u`. -/
@[simp] theorem val_ofLoop (u : Loop.CommMoufang81) : (ofLoop u).val = u := rfl

/-- Wrapping `x.val` via `Quandle.KepkaNemec81.ofLoop` recovers `x`. -/
@[simp] theorem ofLoop_val (x : KepkaNemec81) : ofLoop x.val = x := rfl

/-- Canonical bijection between `Quandle.KepkaNemec81` and `Loop.CommMoufang81`. -/
@[expose] def equiv : KepkaNemec81 ≃ Loop.CommMoufang81 := ⟨val, ofLoop, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.KepkaNemec81.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : KepkaNemec81) : equiv x = x.val := rfl

/-- Evaluation of `(Quandle.KepkaNemec81.equiv).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (u : Loop.CommMoufang81) : equiv.symm u = ofLoop u := rfl

/-- `Fintype` structure on `Quandle.KepkaNemec81` inherited from `Loop.CommMoufang81`. -/
instance instFintype : Fintype KepkaNemec81 :=
  Fintype.ofEquiv Loop.CommMoufang81 equiv.symm

/-- `Quandle.KepkaNemec81` has cardinality `81`. -/
theorem card_eq : Fintype.card KepkaNemec81 = 81 :=
  (Fintype.card_congr equiv).trans Loop.CommMoufang81.card_eq

/-- `Quandle.KepkaNemec81` is inhabited by `ofLoop 1`. -/
instance instInhabited : Inhabited KepkaNemec81 := ⟨ofLoop 1⟩

/-- `Quandle.KepkaNemec81` is nontrivial. -/
instance instNontrivial : Nontrivial KepkaNemec81 :=
  equiv.symm.injective.nontrivial

/-- Quandle structure on `Quandle.KepkaNemec81` with `x ◃ y = ofLoop (Loop.leftInv (x.val * y.val))`
and `x ◃⁻¹ y = ofLoop (Loop.leftInv (x.val * y.val))`. -/
instance instQuandle : Quandle KepkaNemec81 where
  act x y := ofLoop (Loop.leftInv (x.val * y.val))
  invAct x y := ofLoop (Loop.leftInv (x.val * y.val))
  self_distrib {x y z} := KepkaNemec81.ext <| by
    have hm := Loop.CommMoufang81.isMoufang
    have hc := Loop.CommMoufang81.isCommutative
    dsimp
    rw [← hm.leftInv_mul_of_isCommutative hc, hm.leftInv_leftInv,
      Loop.commMoufang_sq_mul_mul hc hm x.val y.val z.val, Loop.CommMoufang81.sq_eq_leftInv,
      hm.leftInv_mul_of_isCommutative hc x.val, hm.leftInv_leftInv]
  left_inv x y := KepkaNemec81.ext <| by
    have hm := Loop.CommMoufang81.isMoufang
    have hc := Loop.CommMoufang81.isCommutative
    dsimp
    rw [hm.leftInv_mul_of_isCommutative hc, hm.leftInv_leftInv]
    exact hm.hasInverseProperty.1 x.val y.val
  right_inv x y := KepkaNemec81.ext <| by
    have hm := Loop.CommMoufang81.isMoufang
    have hc := Loop.CommMoufang81.isCommutative
    dsimp
    rw [hm.leftInv_mul_of_isCommutative hc, hm.leftInv_leftInv]
    exact hm.hasInverseProperty.1 x.val y.val
  fix {x} := KepkaNemec81.ext <| by
    dsimp
    rw [Loop.CommMoufang81.sq_eq_leftInv, Loop.CommMoufang81.isMoufang.leftInv_leftInv]

/-- Forward quandle operation on `Quandle.KepkaNemec81`. -/
@[simp, grind =] theorem act_eq (x y : KepkaNemec81) :
    x ◃ y = ofLoop (Loop.leftInv (x.val * y.val)) := rfl

/-- Inverse quandle operation on `Quandle.KepkaNemec81`. -/
@[simp, grind =] theorem invAct_eq (x y : KepkaNemec81) :
    x ◃⁻¹ y = ofLoop (Loop.leftInv (x.val * y.val)) := rfl

/-- Fourfold product formula `((x ◃ y) ◃ (z ◃ w)).val = (x.val * y.val) * (z.val * w.val)` in
`Quandle.KepkaNemec81`. -/
theorem val_act_act (x y z w : KepkaNemec81) :
    ((x ◃ y) ◃ (z ◃ w)).val = (x.val * y.val) * (z.val * w.val) := by
  have hm := Loop.CommMoufang81.isMoufang
  have hc := Loop.CommMoufang81.isCommutative
  simp only [act_eq, val_ofLoop, ← hm.leftInv_mul_of_isCommutative hc, hm.leftInv_leftInv]

/-- `Quandle.KepkaNemec81` is a commutative quandle. -/
theorem isCommutative : Shelf.IsCommutative KepkaNemec81 :=
  fun x y ↦ KepkaNemec81.ext (congrArg Loop.leftInv (Loop.CommMoufang81.isCommutative x.val y.val))

/-- `Quandle.KepkaNemec81` is Latin. -/
theorem isLatin : Shelf.IsLatin KepkaNemec81 :=
  isCommutative.isLatin

/-- `Quandle.KepkaNemec81` is involutory (a kei). -/
theorem isInvolutory : Rack.IsInvolutory KepkaNemec81 :=
  fun x y ↦ Rack.right_inv x y

/-- `Quandle.KepkaNemec81` is cocommutative. -/
theorem isCocommutative : Rack.IsCocommutative KepkaNemec81 :=
  (Rack.isCocommutative_iff_isInvolutory isCommutative).mpr isInvolutory

/-- `Quandle.KepkaNemec81` is not medial (`¬ Shelf.Medial KepkaNemec81`). -/
theorem not_medial : ¬ Shelf.Medial KepkaNemec81 := by
  intro hmed
  refine Loop.CommMoufang81.not_mul_assoc fun u v w ↦ ?_
  have h := congrArg val (hmed.medial (ofLoop u) (ofLoop v) (ofLoop 1) (ofLoop w))
  simpa only [val_act_act, val_ofLoop, one_mul, mul_one] using h

/-- `Quandle.KepkaNemec81` does not satisfy `Rack.IsAbelian`. -/
theorem not_isAbelian : ¬ Rack.IsAbelian KepkaNemec81 :=
  fun h ↦ not_medial (Shelf.Medial.of_isAbelian h)

/-- Basepoint generator `⟨0, 0, 0, 0⟩` of `Quandle.KepkaNemec81`. -/
@[expose] def gen₀ : KepkaNemec81 := ofLoop ⟨0, 0, 0, 0⟩

/-- First coordinate generator `⟨1, 0, 0, 0⟩` of `Quandle.KepkaNemec81`. -/
@[expose] def gen₁ : KepkaNemec81 := ofLoop ⟨1, 0, 0, 0⟩

/-- Second coordinate generator `⟨0, 1, 0, 0⟩` of `Quandle.KepkaNemec81`. -/
@[expose] def gen₂ : KepkaNemec81 := ofLoop ⟨0, 1, 0, 0⟩

/-- Third coordinate generator `⟨0, 0, 1, 0⟩` of `Quandle.KepkaNemec81`. -/
@[expose] def gen₃ : KepkaNemec81 := ofLoop ⟨0, 0, 1, 0⟩

/-- The canonical 4-element generating set `{gen₀, gen₁, gen₂, gen₃}` of `Quandle.KepkaNemec81`. -/
@[expose] def genSet : Set KepkaNemec81 := {gen₀, gen₁, gen₂, gen₃}

/-- `Quandle.KepkaNemec81.genSet` has extended cardinality `4`. -/
theorem encard_genSet : genSet.encard = 4 := by
  refine Set.encard_eq_four.mpr
    ⟨gen₀, gen₁, gen₂, gen₃, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

private theorem gen₀_act_ofLoop (u : Loop.CommMoufang81) :
    gen₀ ◃ ofLoop u = ofLoop (Loop.leftInv u) := by
  apply KepkaNemec81.ext
  change Loop.leftInv (1 * u) = Loop.leftInv u
  rw [one_mul]

private def scaleLoop (r : ZMod 3) (w : Loop.CommMoufang81) : Loop.CommMoufang81 :=
  if r = 0 then 1 else if r = 1 then w else Loop.leftInv w

private theorem scaleLoop_mem_closure {U : Subrack KepkaNemec81}
    (h0 : gen₀ ∈ U) {w : Loop.CommMoufang81} (hw : ofLoop w ∈ U) (r : ZMod 3) :
    ofLoop (scaleLoop r w) ∈ U := by
  unfold scaleLoop
  split_ifs
  · exact h0
  · exact hw
  · rw [← gen₀_act_ofLoop w]
    exact U.act_mem h0 hw

private theorem scaleLoop_e₀ :
    ∀ r : ZMod 3, scaleLoop r ⟨1, 0, 0, 0⟩ = ⟨r, 0, 0, 0⟩ := by decide

private theorem scaleLoop_e₁ :
    ∀ r : ZMod 3, scaleLoop r ⟨0, 1, 0, 0⟩ = ⟨0, r, 0, 0⟩ := by decide

private theorem scaleLoop_e₂ :
    ∀ r : ZMod 3, scaleLoop r ⟨0, 0, 1, 0⟩ = ⟨0, 0, r, 0⟩ := by decide

private theorem scaleLoop_e₃ :
    ∀ r : ZMod 3, scaleLoop r ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, r⟩ := by decide

/-- The 4-element set `Quandle.KepkaNemec81.genSet` generates the entire 81-element quandle
`Quandle.KepkaNemec81` as a subrack. -/
theorem subrackClosure_genSet : Subrack.closure genSet = ⊤ := by
  let U := Subrack.closure genSet
  have h0 : gen₀ ∈ U := Subrack.subset_closure (Or.inl rfl)
  have h1 : gen₁ ∈ U := Subrack.subset_closure (Or.inr (Or.inl rfl))
  have h2 : gen₂ ∈ U := Subrack.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have h3 : gen₃ ∈ U := Subrack.subset_closure (Or.inr (Or.inr (Or.inr rfl)))
  -- Step 1: Close `U` under loop inversion and multiplication via `gen₀ = ofLoop 1`.
  have hinv_mem : ∀ {u : Loop.CommMoufang81}, ofLoop u ∈ U → ofLoop (Loop.leftInv u) ∈ U := by
    intro u hu
    rw [← gen₀_act_ofLoop u]
    exact U.act_mem h0 hu
  have hmul_mem : ∀ {u v : Loop.CommMoufang81},
      ofLoop u ∈ U → ofLoop v ∈ U → ofLoop (u * v) ∈ U := by
    intro u v hu hv
    have heq : gen₀ ◃ (ofLoop u ◃ ofLoop v) = ofLoop (u * v) := by
      have huv : ofLoop u ◃ ofLoop v = ofLoop (Loop.leftInv (u * v)) := rfl
      rw [huv, gen₀_act_ofLoop, Loop.CommMoufang81.isMoufang.leftInv_leftInv]
    rw [← heq]
    exact U.act_mem h0 (U.act_mem hu hv)
  -- Step 2: Recover the fourth basis vector `⟨0, 0, 0, 1⟩` via the associator.
  have h4 : ofLoop ⟨0, 0, 0, 1⟩ ∈ U := by
    let u := (gen₁.val * gen₂.val) * gen₃.val
    let v := gen₁.val * (gen₂.val * gen₃.val)
    have hu : ofLoop u ∈ U := hmul_mem (hmul_mem h1 h2) h3
    have hv : ofLoop (Loop.leftInv v) ∈ U := hinv_mem (hmul_mem h1 (hmul_mem h2 h3))
    have heq : u * Loop.leftInv v = ⟨0, 0, 0, 1⟩ := by decide
    rw [← heq]
    exact hmul_mem hu hv
  -- Step 3: Express an arbitrary element `⟨a, b, c, d⟩` as a product of scaled basis generators.
  rw [eq_top_iff]
  rintro ⟨⟨a, b, c, d⟩⟩ _
  have ha : ofLoop ⟨a, 0, 0, 0⟩ ∈ U := by
    rw [← scaleLoop_e₀ a]; exact scaleLoop_mem_closure h0 h1 a
  have hb : ofLoop ⟨0, b, 0, 0⟩ ∈ U := by
    rw [← scaleLoop_e₁ b]; exact scaleLoop_mem_closure h0 h2 b
  have hc : ofLoop ⟨0, 0, c, 0⟩ ∈ U := by
    rw [← scaleLoop_e₂ c]; exact scaleLoop_mem_closure h0 h3 c
  have hd : ofLoop ⟨0, 0, 0, d⟩ ∈ U := by
    rw [← scaleLoop_e₃ d]; exact scaleLoop_mem_closure h0 h4 d
  have hprod : ((⟨a, 0, 0, 0⟩ : Loop.CommMoufang81) * ⟨0, b, 0, 0⟩) *
      (⟨0, 0, c, 0⟩ * ⟨0, 0, 0, d⟩) = ⟨a, b, c, d⟩ := by
    apply Loop.CommMoufang81.ext <;> simp
  rw [← hprod]
  exact hmul_mem (hmul_mem ha hb) (hmul_mem hc hd)

end KepkaNemec81

/-- Sharpness of the bound `3` in the Ježek--Kepka theorem
(`Quandle.medial_of_isCommutative_subrackClosure_le_three`): there exists a finite `[Nontrivial]`
commutative, involutory, cocommutative, Latin quandle of cardinality `81` generated as a subrack by
a `4`-element subset `S` that is not medial. -/
theorem exists_four_gen_isCommutative_isInvolutory_not_medial :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Fintype Q) (_ : Nontrivial Q) (S : Set Q),
      Fintype.card Q = 81 ∧
      Shelf.IsCommutative Q ∧
      Rack.IsInvolutory Q ∧
      Rack.IsCocommutative Q ∧
      Shelf.IsLatin Q ∧
      S.encard = 4 ∧
      Subrack.closure S = ⊤ ∧
      ¬ Shelf.Medial Q :=
  ⟨KepkaNemec81, inferInstance, inferInstance, inferInstance, KepkaNemec81.genSet,
    KepkaNemec81.card_eq, KepkaNemec81.isCommutative, KepkaNemec81.isInvolutory,
    KepkaNemec81.isCocommutative, KepkaNemec81.isLatin, KepkaNemec81.encard_genSet,
    KepkaNemec81.subrackClosure_genSet, KepkaNemec81.not_medial⟩

end Quandle

end
