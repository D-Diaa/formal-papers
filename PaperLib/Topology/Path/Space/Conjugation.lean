module

public import PaperLib.Topology.Path.Reparam
public import TauCeti.Topology.PathSpace.Moore.Between.Basic
public import TauCeti.Topology.PathSpace.Moore.Comparison.FundamentalGroup
public import TauCeti.Topology.PathSpace.Prepend

import TauCeti.Topology.PathSpace.Moore.Between.Append

/-!
# Path Reversal, Right Concatenation, Monoid Rigidity, and Loop Conjugation

Reversal homeomorphisms, right concatenation, prepend--append homotopy bimodule coherence, and
change-of-basepoint loop conjugation on unit-interval path spaces, together with reversal
topological-monoid anti-automorphisms, conical monoid unit rigidity, equal-duration fiber products,
and Moore loop conjugation on stopped Moore path and loop spaces. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Path.append`, `PaperLib.Path.appendHomotopyEquiv`, `PaperLib.Path.conjLoopLeft`,
  `PaperLib.Path.conjLoopHomotopyEquiv`: right concatenation and change-of-basepoint loop
  conjugation on unit-interval path spaces.
- `PaperLib.MoorePath.EqualLengthProd`, `PaperLib.MoorePath.equalLengthProdHomeomorph`,
  `PaperLib.MoorePath.prodHomotopyEquiv`: equal-duration fiber product and product homotopy
  equivalence on unbased Moore path spaces.
- `PaperLib.MooreLoopSpace.symm`, `PaperLib.MooreLoopSpace.symmHomeomorph`,
  `PaperLib.MooreLoopSpace.symmMulEquiv`, `PaperLib.MooreLoopSpace.symmContinuousMulEquiv`,
  `PaperLib.MooreLoopSpace.EqualLengthProd`, `PaperLib.MooreLoopSpace.equalLengthProdHomeomorph`,
  `PaperLib.MooreLoopSpace.equalLengthProdMulEquiv`,
  `PaperLib.MooreLoopSpace.equalLengthProdContinuousMulEquiv`,
  `PaperLib.MooreLoopSpace.prodHomotopyEquiv`: reversal topological-monoid anti-automorphisms and
  equal-duration fiber-product monoid isomorphisms on based Moore loop spaces.
- `PaperLib.MoorePathBetween.conjLoop`, `PaperLib.MoorePathBetween.conjLoopHomotopyEquiv`:
  change-of-basepoint conjugation on based Moore loop spaces.

## Main results

- `PaperLib.Path.symmHomeomorph_refl_path`, `PaperLib.Path.symmHomeomorph_comp_append`,
  `PaperLib.Path.symmHomeomorph_comp_prepend`, `PaperLib.Path.homotopic_append_comp_append`,
  `PaperLib.Path.homotopic_append_comp_prepend`, `PaperLib.Path.homotopic_conjLoop_trans`,
  `PaperLib.Path.conjLoop_real_unit_refl_ne_refl`, `PaperLib.ContinuousMap.loopMap_symm`,
  `PaperLib.ContinuousMap.loopMap_comp_symmHomeomorph`,
  `PaperLib.ContinuousMap.loopMap_comp_conjLoop`: duality, homotopy coherence, naturality, and
  non-strictness witness for unit-interval reversal, appending, and conjugation.
- `PaperLib.MooreLoopSpace.mul_eq_one_iff`, `PaperLib.MooreLoopSpace.isUnit_iff_eq_one`,
  `PaperLib.MooreLoopSpace.joined_one_mul_symm`, `PaperLib.MooreLoopSpace.joined_one_symm_mul`,
  `PaperLib.MooreLoopSpace.exists_ne_one_mul_symm_ne_one_joined_real`: conical monoid unit
  rigidity versus homotopy inverses on based Moore loop spaces.
- `PaperLib.MoorePathBetween.homotopic_conjLoop_mul`,
  `PaperLib.MoorePathBetween.conjLoop_one_eq_one_iff`: homotopy multiplicativity and strict unit
  preservation rigidity for Moore loop conjugation.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0.
- George W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer,
  1978, doi:10.1007/978-1-4612-6318-0.
- Edwin H. Spanier, *Algebraic Topology*, Springer, 1981, doi:10.1007/978-1-4684-9322-1.

## Tags

path space, Moore loop space, path reversal, loop conjugation, monoid rigidity, homotopy equivalence
-/

public noncomputable section

open scoped NNReal unitInterval
open Topology unitInterval _root_.ContinuousMap MulOpposite

namespace PaperLib

/-! ### 1. Unit-interval reversal, appending, and loop conjugation -/

namespace Path

open _root_.Path (symmHomeomorph prepend prepend_apply homotopic_prepend_refl
  homotopic_prepend_comp_prepend delayReflRight continuous_delayReflRight delayReflRight_zero
  delayReflRight_one delayReflLeft continuous_delayReflLeft delayReflLeft_zero delayReflLeft_one
  reparamHomotopy)

variable {X : Type*} [TopologicalSpace X] {w x y z : X}

/-- Reversal fixes the constant loop `_root_.Path.refl x`. -/
@[grind =] theorem symmHomeomorph_refl_path (x : X) :
    symmHomeomorph (_root_.Path.refl x) = _root_.Path.refl x := by rfl

private theorem homotopic_trans_assoc {A : Type*} [TopologicalSpace A] {a b c d : X}
    {f : A → _root_.Path a b} {g : A → _root_.Path b c} {k : A → _root_.Path c d}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    (⟨fun u ↦ ((f u).trans (g u)).trans (k u),
      (hf.path_trans hg).path_trans hk⟩ : C(A, _root_.Path a d)).Homotopic
      ⟨fun u ↦ (f u).trans ((g u).trans (k u)), hf.path_trans (hg.path_trans hk)⟩ := by
  let φ : I → I := fun t ↦
    ⟨_root_.Path.Homotopy.transAssocReparamAux t,
      _root_.Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hφ : Continuous φ := by fun_prop
  have hφ₀ : φ 0 = 0 := Subtype.ext _root_.Path.Homotopy.transAssocReparamAux_zero
  have hφ₁ : φ 1 = 1 := Subtype.ext _root_.Path.Homotopy.transAssocReparamAux_one
  let rhs : C(A, _root_.Path a d) := ⟨fun u ↦ (f u).trans ((g u).trans (k u)),
    hf.path_trans (hg.path_trans hk)⟩
  have h : (⟨fun γ ↦ γ.reparam φ hφ hφ₀ hφ₁, by fun_prop⟩ :
        C(_root_.Path a d, _root_.Path a d)).comp rhs =
      ⟨fun u ↦ ((f u).trans (g u)).trans (k u), (hf.path_trans hg).path_trans hk⟩ :=
    _root_.ContinuousMap.ext fun u ↦
      (_root_.Path.Homotopy.trans_assoc_reparam (f u) (g u) (k u)).symm
  have H := (reparamHomotopy φ hφ hφ₀ hφ₁).compContinuousMap rhs
  rw [_root_.ContinuousMap.id_comp, h] at H; exact ⟨H.symm⟩

private theorem homotopic_path_trans {A : Type*} [TopologicalSpace A] {a b c : X}
    {P P' : C(A, _root_.Path a b)} {Q Q' : C(A, _root_.Path b c)}
    (hP : P.Homotopic P') (hQ : Q.Homotopic Q') :
    (⟨fun u ↦ (P u).trans (Q u),
        P.continuous.path_trans Q.continuous⟩ : C(A, _root_.Path a c)).Homotopic
      ⟨fun u ↦ (P' u).trans (Q' u), P'.continuous.path_trans Q'.continuous⟩ := by
  obtain ⟨FP⟩ := hP; obtain ⟨FQ⟩ := hQ
  exact ⟨{ toFun su := (FP su).trans (FQ su),
           continuous_toFun := FP.continuous.path_trans FQ.continuous,
           map_zero_left _ := by simp, map_one_left _ := by simp }⟩

/-- Right concatenation (appending) a fixed path `β : _root_.Path y z`, sending `γ` to
`γ.trans β`. -/
def append (x : X) (β : _root_.Path y z) : C(_root_.Path x y, _root_.Path x z) :=
  ⟨fun γ ↦ γ.trans β, continuous_id.path_trans continuous_const⟩

/-- The underlying function of `PaperLib.Path.append x β` is `fun γ ↦ γ.trans β`. -/
theorem append_def (x : X) (β : _root_.Path y z) :
    (append x β : _root_.Path x y → _root_.Path x z) = fun γ ↦ γ.trans β := by rfl

/-- Evaluating `PaperLib.Path.append x β` on `γ : _root_.Path x y` yields `γ.trans β`. -/
@[simp, grind =] theorem append_apply (β : _root_.Path y z) (γ : _root_.Path x y) :
    append x β γ = γ.trans β := by rfl

/-- Path reversal intertwines right concatenation by `β` strictly with left concatenation by
`β.symm`. -/
theorem symmHomeomorph_comp_append (x : X) (β : _root_.Path y z) :
    ((symmHomeomorph : _root_.Path x z ≃ₜ _root_.Path z x) :
        C(_root_.Path x z, _root_.Path z x)).comp (append x β) =
      (prepend β.symm x).comp
        ((symmHomeomorph : _root_.Path x y ≃ₜ _root_.Path y x) :
          C(_root_.Path x y, _root_.Path y x)) := by
  ext γ : 1; simp [_root_.Path.trans_symm]

/-- Path reversal intertwines left concatenation by `α` strictly with right concatenation by
`α.symm`. -/
theorem symmHomeomorph_comp_prepend (α : _root_.Path x y) (z : X) :
    ((symmHomeomorph : _root_.Path x z ≃ₜ _root_.Path z x) :
        C(_root_.Path x z, _root_.Path z x)).comp (prepend α z) =
      (append z α.symm).comp ((symmHomeomorph : _root_.Path y z ≃ₜ _root_.Path z y) :
        C(_root_.Path y z, _root_.Path z y)) := by
  ext γ : 1; simp [_root_.Path.trans_symm]

/-- Appending `β` and then appending `δ` is homotopic to appending `β.trans δ`. -/
theorem homotopic_append_comp_append (x : X) (β : _root_.Path y z) (δ : _root_.Path z w) :
    ((append x δ).comp (append x β)).Homotopic (append x (β.trans δ)) := by
  have hL : (append x δ).comp (append x β) = ⟨fun γ : _root_.Path x y ↦ (γ.trans β).trans δ,
      (continuous_id.path_trans continuous_const).path_trans continuous_const⟩ := by ext; simp
  have hR : append x (β.trans δ) = ⟨fun γ : _root_.Path x y ↦ γ.trans (β.trans δ),
      continuous_id.path_trans (continuous_const.path_trans continuous_const)⟩ := by ext; simp
  rw [hL, hR]; exact homotopic_trans_assoc continuous_id continuous_const continuous_const

/-- Prepending `α` and then appending `β` is homotopic to appending `β` and then prepending `α`. -/
theorem homotopic_append_comp_prepend (α : _root_.Path w x) (β : _root_.Path y z) :
    ((append w β).comp (prepend α y)).Homotopic ((prepend α z).comp (append x β)) := by
  have hL : (append w β).comp (prepend α y) = ⟨fun γ : _root_.Path x y ↦ (α.trans γ).trans β,
      (continuous_const.path_trans continuous_id).path_trans continuous_const⟩ := by ext; simp
  have hR : (prepend α z).comp (append x β) = ⟨fun γ : _root_.Path x y ↦ α.trans (γ.trans β),
      continuous_const.path_trans (continuous_id.path_trans continuous_const)⟩ := by ext; simp
  rw [hL, hR]; exact homotopic_trans_assoc continuous_const continuous_id continuous_const

/-- Right concatenation depends up to homotopy only on the relative path-homotopy class of `β`. -/
theorem Homotopic.append (x : X) {β β' : _root_.Path y z} (h : β.Homotopic β') :
    (PaperLib.Path.append x β).Homotopic (PaperLib.Path.append x β') := by
  obtain ⟨F⟩ := h
  have hF : Continuous F.eval := _root_.Path.continuous_uncurry_iff.mp F.continuous
  exact ⟨{ toFun q := q.2.trans (F.eval q.1),
           continuous_toFun := continuous_snd.path_trans (hF.comp continuous_fst),
           map_zero_left _ := by simp, map_one_left _ := by simp }⟩

/-- Appending `_root_.Path.refl y` is homotopic to the identity of `_root_.Path x y` via Serre's
right delay. -/
theorem homotopic_append_refl (x y : X) :
    (append x (_root_.Path.refl y)).Homotopic (_root_.ContinuousMap.id (_root_.Path x y)) :=
  ⟨{ toFun q := delayReflRight q.1 q.2, continuous_toFun := continuous_delayReflRight,
     map_zero_left := delayReflRight_zero, map_one_left := delayReflRight_one }⟩

/-- Right concatenation by `β : _root_.Path y z` is a homotopy equivalence
`_root_.Path x y ≃ₕ _root_.Path x z` with explicit homotopy inverse given by appending `β.symm`. -/
def appendHomotopyEquiv (x : X) (β : _root_.Path y z) : _root_.Path x y ≃ₕ _root_.Path x z where
  toFun := append x β
  invFun := append x β.symm
  left_inv := (homotopic_append_comp_append x β β.symm).trans <|
    (Homotopic.append x ⟨(_root_.Path.Homotopy.reflTransSymm β).symm⟩).trans
      (homotopic_append_refl x y)
  right_inv := (homotopic_append_comp_append x β.symm β).trans <|
    (Homotopic.append x ⟨(_root_.Path.Homotopy.reflSymmTrans β).symm⟩).trans
      (homotopic_append_refl x z)

/-- The forward map of `PaperLib.Path.appendHomotopyEquiv x β` is `PaperLib.Path.append x β`. -/
theorem appendHomotopyEquiv_def (x : X) (β : _root_.Path y z) :
    (appendHomotopyEquiv x β).toFun = append x β := by rfl

/-- Applying `PaperLib.Path.appendHomotopyEquiv x β` to `γ : _root_.Path x y` yields `γ.trans β`.
-/
@[simp, grind =] theorem appendHomotopyEquiv_apply (β : _root_.Path y z) (γ : _root_.Path x y) :
    appendHomotopyEquiv x β γ = γ.trans β := by rfl

/-- Applying the homotopy inverse of `PaperLib.Path.appendHomotopyEquiv x β` to `γ` yields
`γ.trans β.symm`. -/
@[simp, grind =] theorem appendHomotopyEquiv_symm_apply (β : _root_.Path y z)
    (γ : _root_.Path x z) :
    (appendHomotopyEquiv x β).symm γ = γ.trans β.symm := by rfl

/-- Appending `β : _root_.Path x y` to `_root_.Path.refl x` lies in the path component of `β` in
`_root_.Path x y`. -/
theorem joined_appendHomotopyEquiv_refl (β : _root_.Path x y) :
    Joined (appendHomotopyEquiv x β (_root_.Path.refl x)) β :=
  ⟨{ toFun s := delayReflLeft s β,
     continuous_toFun := continuous_delayReflLeft.comp (continuous_id.prodMk continuous_const),
     source' := delayReflLeft_zero β, target' := delayReflLeft_one β }⟩

/-- Change-of-basepoint loop conjugation along `α : _root_.Path x y`, sending `ω` to
`(α.trans ω).trans α.symm`. -/
def conjLoopLeft (α : _root_.Path x y) : C(_root_.Path y y, _root_.Path x x) :=
  (append x α.symm).comp (prepend α y)

/-- Definitional factorization of `PaperLib.Path.conjLoopLeft α` as
`(append x α.symm).comp (prepend α y)`. -/
theorem conjLoop_def (α : _root_.Path x y) :
    conjLoopLeft α = (append x α.symm).comp (prepend α y) := by rfl

/-- Evaluating `PaperLib.Path.conjLoopLeft α` on a loop `ω : _root_.Path y y` yields
`(α.trans ω).trans α.symm`. -/
@[simp, grind =] theorem conjLoopLeft_apply (α : _root_.Path x y) (ω : _root_.Path y y) :
    conjLoopLeft α ω = (α.trans ω).trans α.symm := by
  rw [conjLoop_def, _root_.ContinuousMap.comp_apply, prepend_apply, append_apply]

/-- Loop conjugation depends up to homotopy only on the relative path-homotopy class of `α`. -/
theorem Homotopic.conjLoop {α α' : _root_.Path x y} (h : α.Homotopic α') :
    (PaperLib.Path.conjLoopLeft α).Homotopic (PaperLib.Path.conjLoopLeft α') :=
  (Homotopic.append x h.symm₂).comp (_root_.Path.Homotopic.prepend h y)

/-- Conjugating loops by `_root_.Path.refl x` is homotopic to the identity of `_root_.Path x x`. -/
theorem homotopic_conjLoop_refl (x : X) :
    (conjLoopLeft (_root_.Path.refl x)).Homotopic (_root_.ContinuousMap.id (_root_.Path x x)) := by
  simpa [conjLoop_def] using (homotopic_append_refl x x).comp (homotopic_prepend_refl x x)

/-- Conjugating by `β : _root_.Path y z` and then by `α : _root_.Path x y` is homotopic to
conjugating by `α.trans β`. -/
theorem homotopic_conjLoop_comp_conjLoop (α : _root_.Path x y) (β : _root_.Path y z) :
    ((conjLoopLeft α).comp (conjLoopLeft β)).Homotopic (conjLoopLeft (α.trans β)) := by
  have h1 : (conjLoopLeft α).comp (conjLoopLeft β) =
      (append x α.symm).comp (((prepend α y).comp (append y β.symm)).comp (prepend β z)) := by rfl
  have h2 : ((conjLoopLeft α).comp (conjLoopLeft β)).Homotopic
      (((append x α.symm).comp (append x β.symm)).comp ((prepend α z).comp (prepend β z))) := by
    rw [h1]
    exact (_root_.ContinuousMap.Homotopic.refl (append x α.symm)).comp
      ((homotopic_append_comp_prepend α β.symm).symm.comp
        (_root_.ContinuousMap.Homotopic.refl (prepend β z)))
  have happ : ((append x α.symm).comp (append x β.symm)).Homotopic
      (append x (α.trans β).symm) := by
    rw [_root_.Path.trans_symm]; exact homotopic_append_comp_append x β.symm α.symm
  exact h2.trans (happ.comp (homotopic_prepend_comp_prepend α β z))

/-- Loop conjugation by `α : _root_.Path x y` is a homotopy equivalence
`_root_.Path y y ≃ₕ _root_.Path x x` with explicit homotopy inverse
`PaperLib.Path.conjLoopLeft α.symm`. -/
def conjLoopHomotopyEquiv (α : _root_.Path x y) : _root_.Path y y ≃ₕ _root_.Path x x where
  toFun := conjLoopLeft α
  invFun := conjLoopLeft α.symm
  left_inv := (homotopic_conjLoop_comp_conjLoop α.symm α).trans <|
    (Homotopic.conjLoop ⟨(_root_.Path.Homotopy.reflSymmTrans α).symm⟩).trans
      (homotopic_conjLoop_refl y)
  right_inv := (homotopic_conjLoop_comp_conjLoop α α.symm).trans <|
    (Homotopic.conjLoop ⟨(_root_.Path.Homotopy.reflTransSymm α).symm⟩).trans
      (homotopic_conjLoop_refl x)

/-- The forward map of `PaperLib.Path.conjLoopHomotopyEquiv α` is
`PaperLib.Path.conjLoopLeft α`. -/
theorem conjLoopHomotopyEquiv_def (α : _root_.Path x y) :
    (conjLoopHomotopyEquiv α).toFun = conjLoopLeft α := by rfl

/-- Applying `PaperLib.Path.conjLoopHomotopyEquiv α` to `ω : _root_.Path y y` yields
`(α.trans ω).trans α.symm`. -/
@[simp, grind =] theorem conjLoopHomotopyEquiv_apply (α : _root_.Path x y)
    (ω : _root_.Path y y) :
    conjLoopHomotopyEquiv α ω = (α.trans ω).trans α.symm := by change conjLoopLeft α ω = _; simp

/-- Applying the homotopy inverse of `PaperLib.Path.conjLoopHomotopyEquiv α` to `ω` yields
`(α.symm.trans ω).trans α`. -/
@[simp, grind =] theorem conjLoopHomotopyEquiv_symm_apply (α : _root_.Path x y)
    (ω : _root_.Path x x) :
    (conjLoopHomotopyEquiv α).symm ω = (α.symm.trans ω).trans α := by
  change conjLoopLeft α.symm ω = _; simp

/-- Conjugating `_root_.Path.refl y` by `α : _root_.Path x y` yields a loop homotopic rel `{0, 1}`
to `_root_.Path.refl x`. -/
theorem homotopic_conjLoop_apply_refl (α : _root_.Path x y) :
    (conjLoopLeft α (_root_.Path.refl y)).Homotopic (_root_.Path.refl x) := by
  rw [conjLoopLeft_apply]
  exact (_root_.Path.Homotopic.hcomp (_root_.Path.Homotopic.trans_refl α) (.refl α.symm)).trans
    (_root_.Path.Homotopic.trans_symm α)

/-- Conjugating `_root_.Path.refl y` by `α : _root_.Path x y` yields a loop joined in
`_root_.Path x x` to `_root_.Path.refl x`. -/
theorem joined_conjLoop_refl (α : _root_.Path x y) :
    Joined (conjLoopLeft α (_root_.Path.refl y)) (_root_.Path.refl x) :=
  _root_.Path.joined_iff_homotopic.mpr (homotopic_conjLoop_apply_refl α)

/-- Loop conjugation `PaperLib.Path.conjLoopLeft α` is homotopy-multiplicative uniformly across
pairs of loops in `_root_.Path y y × _root_.Path y y`. -/
theorem homotopic_conjLoop_trans (α : _root_.Path x y) :
    (⟨fun pq : _root_.Path y y × _root_.Path y y ↦ conjLoopLeft α (pq.1.trans pq.2),
      (conjLoopLeft α).continuous.comp (continuous_fst.path_trans continuous_snd)⟩ :
        C(_root_.Path y y × _root_.Path y y, _root_.Path x x)).Homotopic
      ⟨fun pq : _root_.Path y y × _root_.Path y y ↦
          (conjLoopLeft α pq.1).trans (conjLoopLeft α pq.2),
        ((conjLoopLeft α).continuous.comp continuous_fst).path_trans
          ((conjLoopLeft α).continuous.comp continuous_snd)⟩ := by
  let A := _root_.Path y y × _root_.Path y y
  let P₁ : C(A, _root_.Path y y) := _root_.ContinuousMap.fst
  let P₂ : C(A, _root_.Path y y) := _root_.ContinuousMap.snd
  let cα : C(A, _root_.Path x y) := _root_.ContinuousMap.const A α
  let cαs : C(A, _root_.Path y x) := _root_.ContinuousMap.const A α.symm
  let U₁ : C(A, _root_.Path x x) := ⟨fun pq : A ↦ (α.trans pq.1).trans α.symm,
    (cα.continuous.path_trans P₁.continuous).path_trans cαs.continuous⟩
  let V₂ : C(A, _root_.Path x y) := ⟨fun pq : A ↦ α.trans pq.2,
    cα.continuous.path_trans P₂.continuous⟩
  have hcancel : (⟨fun pq : A ↦ (α.symm.trans α).trans pq.2,
      continuous_const.path_trans P₂.continuous⟩ : C(A, _root_.Path y y)).Homotopic P₂ := by
    have hcomp := ((_root_.Path.Homotopic.prepend
        ⟨(_root_.Path.Homotopy.reflSymmTrans α).symm⟩ y).trans
      (homotopic_prepend_refl y y)).comp (.refl P₂)
    have heq : (prepend (α.symm.trans α) y).comp P₂ =
        ⟨fun pq : A ↦ (α.symm.trans α).trans pq.2,
          continuous_const.path_trans P₂.continuous⟩ := by
      ext pq : 1
      simp only [_root_.ContinuousMap.comp_apply, prepend_apply, _root_.ContinuousMap.coe_mk]
      rfl
    rwa [heq, _root_.ContinuousMap.id_comp] at hcomp
  have hmid₁ := (homotopic_trans_assoc cαs.continuous cα.continuous P₂.continuous).symm.trans
    hcancel
  have hmid₂ := (homotopic_trans_assoc (cα.continuous.path_trans P₁.continuous) cαs.continuous
    V₂.continuous).trans <| (homotopic_path_trans (.refl ⟨fun pq : A ↦ α.trans pq.1,
      cα.continuous.path_trans P₁.continuous⟩) hmid₁).trans <|
      homotopic_trans_assoc cα.continuous P₁.continuous P₂.continuous
  have hfull := ((homotopic_trans_assoc U₁.continuous V₂.continuous cαs.continuous).symm.trans
    (homotopic_path_trans hmid₂ (.refl cαs))).symm
  have hL : (⟨fun pq : A ↦ conjLoopLeft α (pq.1.trans pq.2),
      (conjLoopLeft α).continuous.comp (continuous_fst.path_trans continuous_snd)⟩ :
        C(A, _root_.Path x x)) =
      ⟨fun pq : A ↦ (α.trans (pq.1.trans pq.2)).trans (cαs pq),
        (cα.continuous.path_trans (P₁.continuous.path_trans P₂.continuous)).path_trans
          cαs.continuous⟩ := by
    ext pq : 1; simp only [_root_.ContinuousMap.coe_mk, conjLoopLeft_apply]; rfl
  have hR : (⟨fun pq : A ↦ (conjLoopLeft α pq.1).trans (conjLoopLeft α pq.2),
      ((conjLoopLeft α).continuous.comp continuous_fst).path_trans
        ((conjLoopLeft α).continuous.comp continuous_snd)⟩ : C(A, _root_.Path x x)) =
      ⟨fun pq : A ↦ (U₁ pq).trans ((V₂ pq).trans (cαs pq)),
        U₁.continuous.path_trans (V₂.continuous.path_trans cαs.continuous)⟩ := by
    ext pq : 1; simp only [_root_.ContinuousMap.coe_mk, conjLoopLeft_apply]; rfl
  rw [hL, hR]; exact hfull

/-- Non-strictness witness on `ℝ`: conjugating `_root_.Path.refl 1` by `t ↦ t` from `0` to `1` is
not strictly equal to `_root_.Path.refl 0`, even though it is homotopic rel `{0, 1}` to
`_root_.Path.refl 0`. -/
theorem conjLoop_real_unit_refl_ne_refl :
    conjLoopLeft (⟨⟨Subtype.val, continuous_subtype_val⟩, rfl, rfl⟩ : _root_.Path (0 : ℝ) 1)
        (_root_.Path.refl 1) ≠ _root_.Path.refl 0 ∧
    (conjLoopLeft (⟨⟨Subtype.val, continuous_subtype_val⟩, rfl, rfl⟩ : _root_.Path (0 : ℝ) 1)
      (_root_.Path.refl 1)).Homotopic (_root_.Path.refl 0) := by
  refine ⟨fun h ↦ ?_, homotopic_conjLoop_apply_refl _⟩
  have heval := congrArg (fun γ : _root_.Path (0 : ℝ) 0 ↦ γ ⟨1 / 4, by norm_num⟩) h
  simp only [conjLoopLeft_apply, _root_.Path.trans_apply, _root_.Path.refl_apply] at heval
  norm_num at heval

end Path

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X} {x' y' : Y}

/-- Based loop maps commute strictly with path reversal. -/
@[scoped simp, grind =] theorem loopMap_symm (f : C(X, Y)) (hf : f x = x')
    (γ : _root_.Path x x) :
    f.loopMap hf γ.symm = (f.loopMap hf γ).symm := by ext t; simp

/-- Based loop maps intertwine the reversal homeomorphisms on `_root_.Path x x` and
`_root_.Path x' x'`. -/
theorem loopMap_comp_symmHomeomorph (f : C(X, Y)) (hf : f x = x') :
    (f.loopMap hf).comp ((_root_.Path.symmHomeomorph : _root_.Path x x ≃ₜ _root_.Path x x) :
        C(_root_.Path x x, _root_.Path x x)) =
      ((_root_.Path.symmHomeomorph : _root_.Path x' x' ≃ₜ _root_.Path x' x') :
          C(_root_.Path x' x', _root_.Path x' x')).comp
        (f.loopMap hf) := by
  ext γ : 1; simp

/-- Based loop maps intertwine unit-interval loop conjugation strictly. -/
theorem loopMap_comp_conjLoop (f : C(X, Y)) (hx : f x = x') (hy : f y = y')
    (α : _root_.Path x y) :
    (f.loopMap hx).comp (Path.conjLoopLeft α) =
      (Path.conjLoopLeft ((α.map f.continuous).cast hx.symm hy.symm)).comp (f.loopMap hy) := by
  ext ω t
  simp only [_root_.ContinuousMap.comp_apply, _root_.ContinuousMap.loopMap_apply,
    Path.conjLoopLeft_apply, _root_.Path.trans_apply, _root_.Path.symm_apply,
    _root_.Path.cast_coe, _root_.Path.map_coe, Function.comp_apply]
  split_ifs <;> rfl

end ContinuousMap

/-! ### 2. Moore loop reversal, conical unit rigidity, products, and conjugation -/

namespace MoorePath

/-- The equal-duration fiber product `P^M(X) ×_ℓ P^M(Y)` of unbased Moore path spaces. -/
@[ext] structure EqualLengthProd (X : Type*) (Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The first factor Moore path. -/
  fst : TauCeti.MoorePath X
  /-- The second factor Moore path. -/
  snd : TauCeti.MoorePath Y
  /-- Equality of the two factor durations. -/
  length_eq : fst.length = snd.length

namespace EqualLengthProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Forgetful projection from `EqualLengthProd X Y` to
`TauCeti.MoorePath X × TauCeti.MoorePath Y`. -/
@[expose] def toProd (p : EqualLengthProd X Y) : TauCeti.MoorePath X × TauCeti.MoorePath Y :=
  (p.fst, p.snd)

/-- The first coordinate of `p.toProd` is `p.fst`. -/
@[simp, grind =] theorem fst_toProd (p : EqualLengthProd X Y) : p.toProd.1 = p.fst := rfl

/-- The second coordinate of `p.toProd` is `p.snd`. -/
@[simp, grind =] theorem snd_toProd (p : EqualLengthProd X Y) : p.toProd.2 = p.snd := rfl

/-- `EqualLengthProd.toProd` is injective. -/
theorem toProd_injective :
    Function.Injective (toProd : EqualLengthProd X Y →
      TauCeti.MoorePath X × TauCeti.MoorePath Y) :=
  fun _ _ h ↦ EqualLengthProd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end EqualLengthProd

/-- The subspace topology on `EqualLengthProd X Y` induced by `EqualLengthProd.toProd`. -/
instance instTopologicalSpaceEqualLengthProd {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace (EqualLengthProd X Y) :=
  TopologicalSpace.induced EqualLengthProd.toProd inferInstance

namespace EqualLengthProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `EqualLengthProd.toProd` is a topological embedding into
`TauCeti.MoorePath X × TauCeti.MoorePath Y`. -/
theorem isEmbedding_toProd :
    Topology.IsEmbedding (toProd : EqualLengthProd X Y →
      TauCeti.MoorePath X × TauCeti.MoorePath Y) where
  eq_induced := rfl
  injective := toProd_injective

/-- `EqualLengthProd.toProd` is continuous. -/
@[fun_prop] theorem continuous_toProd :
    Continuous (toProd : EqualLengthProd X Y → TauCeti.MoorePath X × TauCeti.MoorePath Y) :=
  isEmbedding_toProd.continuous

/-- The first factor projection `EqualLengthProd.fst` is continuous. -/
@[fun_prop] theorem continuous_fst :
    Continuous (fst : EqualLengthProd X Y → TauCeti.MoorePath X) :=
  _root_.continuous_fst.comp continuous_toProd

/-- The second factor projection `EqualLengthProd.snd` is continuous. -/
@[fun_prop] theorem continuous_snd :
    Continuous (snd : EqualLengthProd X Y → TauCeti.MoorePath Y) :=
  _root_.continuous_snd.comp continuous_toProd

end EqualLengthProd

section MapAndProd

open TauCeti.MoorePath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def equalLengthToProd (p : EqualLengthProd X Y) : TauCeti.MoorePath (X × Y) where
  toContinuousMap := ⟨fun t ↦ (p.fst t, p.snd t), p.fst.continuous.prodMk p.snd.continuous⟩
  length := p.fst.length
  apply_of_length_le' _ ht := Prod.ext ((p.fst.apply_of_length_le ht).trans p.fst.target_def)
    (((p.snd.apply_of_length_le (p.length_eq ▸ ht)).trans p.snd.target_def).trans
      (congrArg p.snd p.length_eq.symm))

/-- Pairing trajectories of equal duration defines a homeomorphism
`EqualLengthProd X Y ≃ₜ TauCeti.MoorePath (X × Y)`, with inverse projecting to the two factors. -/
def equalLengthProdHomeomorph : EqualLengthProd X Y ≃ₜ TauCeti.MoorePath (X × Y) where
  toFun := equalLengthToProd
  invFun γ := ⟨γ.map _root_.ContinuousMap.fst, γ.map _root_.ContinuousMap.snd, by simp⟩
  left_inv p := EqualLengthProd.ext
    (ext (by simp [equalLengthToProd]) fun _ ↦ by simp [equalLengthToProd])
    (ext (by simp [equalLengthToProd, p.length_eq]) fun _ ↦ by simp [equalLengthToProd])
  right_inv γ := ext (by simp [equalLengthToProd]) fun _ ↦ by simp [equalLengthToProd]
  continuous_toFun := continuous_iff.2
    ⟨(continuous_length (X := X)).comp EqualLengthProd.continuous_fst,
      ((EqualLengthProd.continuous_fst.comp _root_.continuous_fst).moorePath_eval
        _root_.continuous_snd).prodMk
      ((EqualLengthProd.continuous_snd.comp _root_.continuous_fst).moorePath_eval
        _root_.continuous_snd)⟩
  continuous_invFun := EqualLengthProd.isEmbedding_toProd.continuous_iff.2 <|
    (continuous_map _root_.ContinuousMap.fst).prodMk (continuous_map _root_.ContinuousMap.snd)

/-- Evaluating `equalLengthProdHomeomorph p` at `t` pairs `p.fst t` and `p.snd t`. -/
@[simp, grind =] theorem equalLengthProdHomeomorph_apply (p : EqualLengthProd X Y) (t : ℝ≥0) :
    equalLengthProdHomeomorph p t = (p.fst t, p.snd t) := by
  dsimp [equalLengthProdHomeomorph, equalLengthToProd]

/-- The duration of `equalLengthProdHomeomorph p` equals the common duration `p.fst.length`. -/
@[simp, grind =] theorem length_equalLengthProdHomeomorph (p : EqualLengthProd X Y) :
    (equalLengthProdHomeomorph p).length = p.fst.length := by
  dsimp [equalLengthProdHomeomorph, equalLengthToProd]

/-- The source of `equalLengthProdHomeomorph p` is `(p.fst.source, p.snd.source)`. -/
@[simp, grind =] theorem source_equalLengthProdHomeomorph (p : EqualLengthProd X Y) :
    (equalLengthProdHomeomorph p).source = (p.fst.source, p.snd.source) := by
  rw [source_def, equalLengthProdHomeomorph_apply, ← source_def, ← source_def]

/-- The target of `equalLengthProdHomeomorph p` is `(p.fst.target, p.snd.target)`. -/
@[simp, grind =] theorem target_equalLengthProdHomeomorph (p : EqualLengthProd X Y) :
    (equalLengthProdHomeomorph p).target = (p.fst.target, p.snd.target) := by
  rw [target_def, length_equalLengthProdHomeomorph, equalLengthProdHomeomorph_apply, ← target_def,
    p.length_eq, ← target_def]

/-- The inverse of `equalLengthProdHomeomorph` projects a Moore path in `X × Y` to both factors.
-/
@[simp, grind =] theorem equalLengthProdHomeomorph_symm_apply
    (γ : TauCeti.MoorePath (X × Y)) :
    equalLengthProdHomeomorph.symm γ =
      ⟨γ.map _root_.ContinuousMap.fst, γ.map _root_.ContinuousMap.snd, by simp⟩ := by
  dsimp [equalLengthProdHomeomorph]

/-- Unbased Moore paths in `X × Y` are homotopy equivalent to
`TauCeti.MoorePath X × TauCeti.MoorePath Y`. -/
def prodHomotopyEquiv :
    TauCeti.MoorePath (X × Y) ≃ₕ TauCeti.MoorePath X × TauCeti.MoorePath Y where
  toFun := ⟨fun γ ↦ (γ.map _root_.ContinuousMap.fst, γ.map _root_.ContinuousMap.snd),
    (continuous_map _root_.ContinuousMap.fst).prodMk (continuous_map _root_.ContinuousMap.snd)⟩
  invFun := ⟨fun p ↦ ofUnitPath (p.1.toUnitPath.prodMk p.2.toUnitPath),
    continuous_ofUnitPath.comp <| _root_.ContinuousMap.continuous_of_continuous_uncurry _ <|
      ((continuous_toUnitPath.comp (_root_.continuous_fst.comp _root_.continuous_fst)).eval
        _root_.continuous_snd).prodMk
      ((continuous_toUnitPath.comp (_root_.continuous_snd.comp _root_.continuous_fst)).eval
        _root_.continuous_snd)⟩
  left_inv := by
    refine ⟨{ toFun sp := unitHomotopy sp,
              continuous_toFun := (unitHomotopy (X := X × Y)).continuous,
              map_zero_left γ := ?_, map_one_left := unitHomotopy_apply_one }⟩
    have hpair : (γ.map _root_.ContinuousMap.fst).toUnitPath.prodMk
        (γ.map _root_.ContinuousMap.snd).toUnitPath = γ.toUnitPath := by ext s <;> simp
    exact (unitHomotopy_apply_zero γ).trans (congrArg ofUnitPath hpair.symm)
  right_inv := by
    refine ⟨{ toFun sp := (unitHomotopy (sp.1, sp.2.1), unitHomotopy (sp.1, sp.2.2)),
              continuous_toFun := ((unitHomotopy (X := X)).continuous.comp
                (_root_.continuous_fst.prodMk
                  (_root_.continuous_fst.comp _root_.continuous_snd))).prodMk
                ((unitHomotopy (X := Y)).continuous.comp
                  (_root_.continuous_fst.prodMk
                    (_root_.continuous_snd.comp _root_.continuous_snd))),
              map_zero_left p := ?_,
              map_one_left p := Prod.ext (unitHomotopy_apply_one p.1)
                (unitHomotopy_apply_one p.2) }⟩
    have h₁ : (ofUnitPath (p.1.toUnitPath.prodMk p.2.toUnitPath)).map
        _root_.ContinuousMap.fst = ofUnitPath p.1.toUnitPath := ext (by simp) fun _ ↦ by simp
    have h₂ : (ofUnitPath (p.1.toUnitPath.prodMk p.2.toUnitPath)).map
        _root_.ContinuousMap.snd = ofUnitPath p.2.toUnitPath := ext (by simp) fun _ ↦ by simp
    exact Prod.ext ((unitHomotopy_apply_zero p.1).trans h₁.symm)
      ((unitHomotopy_apply_zero p.2).trans h₂.symm)

/-- Applying `PaperLib.MoorePath.prodHomotopyEquiv` to `γ` projects `γ` to the two factors. -/
@[simp, grind =] theorem prodHomotopyEquiv_apply (γ : TauCeti.MoorePath (X × Y)) :
    prodHomotopyEquiv γ = (γ.map _root_.ContinuousMap.fst, γ.map _root_.ContinuousMap.snd) := by
  rfl

/-- Applying the homotopy inverse of `PaperLib.MoorePath.prodHomotopyEquiv` normalizes and pairs
the two factor paths into a duration-one Moore path in `X × Y`. -/
@[simp, grind =] theorem prodHomotopyEquiv_symm_apply
    (p : TauCeti.MoorePath X × TauCeti.MoorePath Y) :
    prodHomotopyEquiv.symm p = ofUnitPath (p.1.toUnitPath.prodMk p.2.toUnitPath) := by rfl

end MapAndProd

end MoorePath

namespace MooreLoopSpace

/-- The equal-duration fiber product `Ω_x^M(X) ×_ℓ Ω_y^M(Y)` of based Moore loop spaces. -/
@[ext] structure EqualLengthProd (X : Type*) (Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) where
  /-- The first factor based Moore loop. -/
  fst : TauCeti.MooreLoopSpace X x
  /-- The second factor based Moore loop. -/
  snd : TauCeti.MooreLoopSpace Y y
  /-- Equality of the two factor durations. -/
  length_eq : fst.length = snd.length

namespace EqualLengthProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- Forgetful projection from `EqualLengthProd X Y x y` to
`TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y`. -/
@[expose] def toProd (p : EqualLengthProd X Y x y) :
    TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y :=
  (p.fst, p.snd)

/-- The first coordinate of `p.toProd` is `p.fst`. -/
@[simp, grind =] theorem fst_toProd (p : EqualLengthProd X Y x y) : p.toProd.1 = p.fst := rfl

/-- The second coordinate of `p.toProd` is `p.snd`. -/
@[simp, grind =] theorem snd_toProd (p : EqualLengthProd X Y x y) : p.toProd.2 = p.snd := rfl

/-- `EqualLengthProd.toProd` is injective. -/
theorem toProd_injective :
    Function.Injective (toProd : EqualLengthProd X Y x y →
      TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y) :=
  fun _ _ h ↦ EqualLengthProd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end EqualLengthProd

/-- The subspace topology on `EqualLengthProd X Y x y` induced by `EqualLengthProd.toProd`. -/
instance instTopologicalSpaceEqualLengthProd {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) :
    TopologicalSpace (EqualLengthProd X Y x y) :=
  TopologicalSpace.induced EqualLengthProd.toProd inferInstance

namespace EqualLengthProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- `EqualLengthProd.toProd` is a topological embedding into
`TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y`. -/
theorem isEmbedding_toProd :
    Topology.IsEmbedding (toProd : EqualLengthProd X Y x y →
      TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y) where
  eq_induced := rfl
  injective := toProd_injective

/-- `EqualLengthProd.toProd` is continuous. -/
@[fun_prop] theorem continuous_toProd :
    Continuous (toProd : EqualLengthProd X Y x y →
      TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y) :=
  isEmbedding_toProd.continuous

/-- The first factor projection `EqualLengthProd.fst` is continuous. -/
@[fun_prop] theorem continuous_fst :
    Continuous (fst : EqualLengthProd X Y x y → TauCeti.MooreLoopSpace X x) :=
  _root_.continuous_fst.comp continuous_toProd

/-- The second factor projection `EqualLengthProd.snd` is continuous. -/
@[fun_prop] theorem continuous_snd :
    Continuous (snd : EqualLengthProd X Y x y → TauCeti.MooreLoopSpace Y y) :=
  _root_.continuous_snd.comp continuous_toProd

end EqualLengthProd

section SymmAndRigidity

open TauCeti.MooreLoopSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- Reversal of a based Moore loop at `x`, running backwards over the same duration
`ω.length`. -/
def symm (ω : TauCeti.MooreLoopSpace X x) : TauCeti.MooreLoopSpace X x where
  toMoorePath := ω.toMoorePath.symm
  source_eq := by simp
  target_eq := by simp

/-- Definitional characterization of `PaperLib.MooreLoopSpace.symm` via
`TauCeti.MoorePath.symm`. -/
theorem symm_def (ω : TauCeti.MooreLoopSpace X x) :
    symm ω = ⟨ω.toMoorePath.symm, by simp, by simp⟩ := by rfl

/-- The underlying Moore path of `symm ω` is `ω.toMoorePath.symm`. -/
@[simp, grind =] theorem toMoorePath_symm (ω : TauCeti.MooreLoopSpace X x) :
    (symm ω).toMoorePath = ω.toMoorePath.symm := by rfl

/-- Reversal of a based Moore loop preserves duration. -/
@[simp, grind =] theorem length_symm (ω : TauCeti.MooreLoopSpace X x) :
    (symm ω).length = ω.length := by
  rw [← length_toMoorePath, toMoorePath_symm, TauCeti.MoorePath.length_symm, length_toMoorePath]

/-- Reversal of based Moore loops is an involution. -/
@[simp, grind =] theorem symm_symm (ω : TauCeti.MooreLoopSpace X x) :
    symm (symm ω) = ω := ext (by simp)

/-- Reversal fixes the duration-zero unit loop `1`. -/
@[simp, grind =] theorem symm_one : symm (1 : TauCeti.MooreLoopSpace X x) = 1 := ext (by simp)

/-- Reversal of based Moore loops reverses binary concatenation. -/
@[simp, grind =] theorem symm_mul (ω η : TauCeti.MooreLoopSpace X x) :
    symm (ω * η) = symm η * symm ω := ext (by simp)

/-- Reversal of based Moore loops is continuous. -/
@[fun_prop] theorem continuous_symm :
    Continuous (symm : TauCeti.MooreLoopSpace X x → TauCeti.MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.continuous_iff.2 continuous_toMoorePath.moorePath_symm

/-- Reversal as an involutive homeomorphism of `TauCeti.MooreLoopSpace X x`. -/
def symmHomeomorph (x : X) : TauCeti.MooreLoopSpace X x ≃ₜ TauCeti.MooreLoopSpace X x where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm
  continuous_toFun := continuous_symm
  continuous_invFun := continuous_symm

/-- The underlying function of `PaperLib.MooreLoopSpace.symmHomeomorph x` is
`PaperLib.MooreLoopSpace.symm`. -/
theorem symmHomeomorph_def (x : X) :
    (symmHomeomorph x : TauCeti.MooreLoopSpace X x → TauCeti.MooreLoopSpace X x) = symm := by rfl

/-- Applying `symmHomeomorph x` reverses `ω`. -/
@[simp, grind =] theorem symmHomeomorph_apply (ω : TauCeti.MooreLoopSpace X x) :
    symmHomeomorph x ω = symm ω := by rfl

/-- Applying `(symmHomeomorph x).symm` reverses `ω`. -/
@[grind =] theorem symmHomeomorph_symm_apply (ω : TauCeti.MooreLoopSpace X x) :
    (symmHomeomorph x).symm ω = symm ω := by rfl

/-- `symmHomeomorph x` is its own inverse homeomorphism. -/
@[simp] theorem symmHomeomorph_symm (x : X) :
    (symmHomeomorph x).symm = symmHomeomorph x := by rfl

/-- Reversal induces a monoid isomorphism
`TauCeti.MooreLoopSpace X x ≃* (TauCeti.MooreLoopSpace X x)ᵐᵒᵖ`. -/
def symmMulEquiv (x : X) : TauCeti.MooreLoopSpace X x ≃* (TauCeti.MooreLoopSpace X x)ᵐᵒᵖ where
  toFun ω := op (symm ω)
  invFun ω := symm ω.unop
  left_inv ω := by simp
  right_inv ω := by simp
  map_mul' ω η := by simp [← op_mul]

/-- Applying `symmMulEquiv x` sends `ω` to `op (symm ω)`. -/
@[simp, grind =] theorem symmMulEquiv_apply (ω : TauCeti.MooreLoopSpace X x) :
    symmMulEquiv x ω = op (symm ω) := by rfl

/-- Applying `(symmMulEquiv x).symm` sends `ω` to `symm ω.unop`. -/
@[simp, grind =] theorem symmMulEquiv_symm_apply (ω : (TauCeti.MooreLoopSpace X x)ᵐᵒᵖ) :
    (symmMulEquiv x).symm ω = symm ω.unop := by rfl

/-- Reversal induces an isomorphism of topological monoids
`TauCeti.MooreLoopSpace X x ≃ₜ* (TauCeti.MooreLoopSpace X x)ᵐᵒᵖ`. -/
def symmContinuousMulEquiv (x : X) :
    TauCeti.MooreLoopSpace X x ≃ₜ* (TauCeti.MooreLoopSpace X x)ᵐᵒᵖ where
  toMulEquiv := symmMulEquiv x
  continuous_toFun := continuous_op.comp continuous_symm
  continuous_invFun := continuous_symm.comp continuous_unop

/-- Applying `symmContinuousMulEquiv x` sends `ω` to `op (symm ω)`. -/
@[simp, grind =] theorem symmContinuousMulEquiv_apply (ω : TauCeti.MooreLoopSpace X x) :
    symmContinuousMulEquiv x ω = op (symm ω) := by rfl

/-- Applying `(symmContinuousMulEquiv x).symm` sends `ω` to `symm ω.unop`. -/
@[simp, grind =] theorem symmContinuousMulEquiv_symm_apply
    (ω : (TauCeti.MooreLoopSpace X x)ᵐᵒᵖ) :
    (symmContinuousMulEquiv x).symm ω = symm ω.unop := by rfl

/-- Induced based Moore loop homomorphisms commute strictly with loop reversal. -/
@[simp, grind =] theorem map_symm (f : C(X, Y)) (hf : f x = y)
    (ω : TauCeti.MooreLoopSpace X x) :
    map f hf (symm ω) = symm (map f hf ω) := ext (by simp)

/-- Unit-interval normalization commutes with Moore loop reversal. -/
@[simp, grind =] theorem toPath_symm (ω : TauCeti.MooreLoopSpace X x) :
    (symm ω).toPath = ω.toPath.symm := by
  ext s
  rw [toPath_apply, _root_.Path.symm_apply, Function.comp_apply, toPath_apply, toMoorePath_symm,
    TauCeti.MoorePath.symm_apply, TauCeti.MoorePath.length_symm]
  congr 1; ext
  have hle : ω.toMoorePath.length * toNNReal s ≤ ω.toMoorePath.length :=
    mul_le_of_le_one_right zero_le (toNNReal_le_one s)
  simp only [NNReal.coe_sub hle, NNReal.coe_mul, coe_toNNReal, coe_symm_eq]; ring

/-- Reversing a based Moore loop inverts its multiplicative class in `FundamentalGroup X x`. -/
@[grind =] theorem fundamentalGroupHom_symm (ω : TauCeti.MooreLoopSpace X x) :
    fundamentalGroupHom x (symm ω) = (fundamentalGroupHom x ω)⁻¹ := by
  rw [fundamentalGroupHom_apply, fundamentalGroupHom_apply, toPath_symm,
    _root_.Path.Homotopic.Quotient.mk_symm]; rfl

/-- Conical monoid rigidity: `ω * η = 1` holds if and only if `ω = 1` and `η = 1`. -/
@[grind =] theorem mul_eq_one_iff {ω η : TauCeti.MooreLoopSpace X x} :
    ω * η = 1 ↔ ω = 1 ∧ η = 1 where
  mp h := by
    have hL : (ω * η).length = (1 : TauCeti.MooreLoopSpace X x).length := congrArg length h
    rw [length_mul, length_one, add_eq_zero] at hL
    exact ⟨length_eq_zero_iff.mp hL.1, length_eq_zero_iff.mp hL.2⟩
  mpr := by rintro ⟨rfl, rfl⟩; exact mul_one 1

/-- The group of strict monoid units `(TauCeti.MooreLoopSpace X x)ˣ` is trivial. -/
scoped instance instUniqueUnits : Unique (TauCeti.MooreLoopSpace X x)ˣ where
  default := 1
  uniq u := Units.ext (mul_eq_one_iff.mp u.val_inv).1

/-- A based Moore loop is a strict monoid unit if and only if it equals `1`. -/
@[grind =] theorem isUnit_iff_eq_one {ω : TauCeti.MooreLoopSpace X x} : IsUnit ω ↔ ω = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ congrArg Units.val (Subsingleton.elim u 1), fun h ↦ h ▸ isUnit_one⟩

/-- For every based Moore loop `ω`, `ω * symm ω` is joined by a continuous path to `1`. -/
theorem joined_one_mul_symm (ω : TauCeti.MooreLoopSpace X x) : Joined 1 (ω * symm ω) := by
  let γ : TauCeti.MoorePathBetween X x x := TauCeti.MoorePathBetween.loopHomeomorph x ω
  refine ⟨{ toFun s := γ.retrace (toNNReal s * ω.length),
            continuous_toFun := TauCeti.MoorePathBetween.continuous_retrace.comp
              (continuous_const.prodMk (toNNReal_continuous.mul continuous_const)),
            source' := by simp [γ], target' := ?_ }⟩
  apply TauCeti.MooreLoopSpace.ext
  have hγ := TauCeti.MoorePathBetween.toMoorePath_loopHomeomorph ω
  simp [γ, hγ, ← length_toMoorePath]

/-- For every based Moore loop `ω`, `symm ω * ω` is joined by a continuous path to `1`. -/
theorem joined_one_symm_mul (ω : TauCeti.MooreLoopSpace X x) : Joined 1 (symm ω * ω) := by
  simpa using joined_one_mul_symm (symm ω)

/-- Nontrivial witness on `ℝ`: there exists `ω : TauCeti.MooreLoopSpace ℝ 0` with `ω ≠ 1` and
`ω * symm ω ≠ 1` strictly, while `Joined 1 (ω * symm ω)`. -/
theorem exists_ne_one_mul_symm_ne_one_joined_real :
    ∃ ω : TauCeti.MooreLoopSpace ℝ 0, ω ≠ 1 ∧ ω * symm ω ≠ 1 ∧ Joined 1 (ω * symm ω) := by
  let p : _root_.Path (0 : ℝ) 0 :=
    ⟨⟨fun t : I ↦ (t : ℝ) * (1 - (t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  have hne : p.toMooreLoop ≠ 1 := fun h ↦ by
    have hL := congrArg (fun η ↦ η.toMoorePath.length) h; simp at hL
  exact ⟨p.toMooreLoop, hne, fun h ↦ hne (mul_eq_one_iff.mp h).1,
    joined_one_mul_symm p.toMooreLoop⟩

end SymmAndRigidity

section Products

open TauCeti.MooreLoopSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The duration-zero constant loop pair `(1, 1)` in `EqualLengthProd X Y x y`. -/
instance instOneEqualLengthProd (x : X) (y : Y) : One (EqualLengthProd X Y x y) :=
  ⟨⟨1, 1, by simp⟩⟩

/-- Componentwise concatenation on `EqualLengthProd X Y x y`. -/
instance instMulEqualLengthProd (x : X) (y : Y) : Mul (EqualLengthProd X Y x y) :=
  ⟨fun p q ↦ ⟨p.fst * q.fst, p.snd * q.snd,
    by rw [length_mul, length_mul, p.length_eq, q.length_eq]⟩⟩

namespace EqualLengthProd

variable {x : X} {y : Y}

/-- The first factor of the unit element `1 : EqualLengthProd X Y x y` is `1`. -/
@[simp, grind =] theorem fst_one (x : X) (y : Y) : (1 : EqualLengthProd X Y x y).fst = 1 := rfl

/-- The second factor of the unit element `1 : EqualLengthProd X Y x y` is `1`. -/
@[simp, grind =] theorem snd_one (x : X) (y : Y) : (1 : EqualLengthProd X Y x y).snd = 1 := rfl

/-- The first factor of `p * q` in `EqualLengthProd X Y x y` is `p.fst * q.fst`. -/
@[simp, grind =] theorem fst_mul (p q : EqualLengthProd X Y x y) :
    (p * q).fst = p.fst * q.fst := rfl

/-- The second factor of `p * q` in `EqualLengthProd X Y x y` is `p.snd * q.snd`. -/
@[simp, grind =] theorem snd_mul (p q : EqualLengthProd X Y x y) :
    (p * q).snd = p.snd * q.snd := rfl

end EqualLengthProd

/-- `EqualLengthProd X Y x y` is a strict monoid under componentwise concatenation. -/
instance instMonoidEqualLengthProd (x : X) (y : Y) : Monoid (EqualLengthProd X Y x y) where
  mul_assoc _ _ _ := EqualLengthProd.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := EqualLengthProd.ext (one_mul _) (one_mul _)
  mul_one _ := EqualLengthProd.ext (mul_one _) (mul_one _)

/-- Componentwise multiplication on `EqualLengthProd X Y x y` is jointly continuous. -/
instance instContinuousMulEqualLengthProd (x : X) (y : Y) :
    ContinuousMul (EqualLengthProd X Y x y) where
  continuous_mul := EqualLengthProd.isEmbedding_toProd.continuous_iff.2 <|
    ((EqualLengthProd.continuous_fst.comp _root_.continuous_fst).mul
      (EqualLengthProd.continuous_fst.comp _root_.continuous_snd)).prodMk
    ((EqualLengthProd.continuous_snd.comp _root_.continuous_fst).mul
      (EqualLengthProd.continuous_snd.comp _root_.continuous_snd))

private def equalLengthLoopToProd (x : X) (y : Y) (p : EqualLengthProd X Y x y) :
    TauCeti.MooreLoopSpace (X × Y) (x, y) where
  toMoorePath := MoorePath.equalLengthProdHomeomorph
    ⟨p.fst.toMoorePath, p.snd.toMoorePath, by simp [p.length_eq]⟩
  source_eq := by simp
  target_eq := by simp

/-- Pairing equal-duration Moore loops defines a homeomorphism
`EqualLengthProd X Y x y ≃ₜ TauCeti.MooreLoopSpace (X × Y) (x, y)`. -/
def equalLengthProdHomeomorph (x : X) (y : Y) :
    EqualLengthProd X Y x y ≃ₜ TauCeti.MooreLoopSpace (X × Y) (x, y) where
  toFun := equalLengthLoopToProd x y
  invFun Ω := ⟨map _root_.ContinuousMap.fst (y := x) (by simp) Ω,
    map _root_.ContinuousMap.snd (y := y) (by simp) Ω, by simp⟩
  left_inv p := EqualLengthProd.ext
    (ext <| TauCeti.MoorePath.ext (by simp [equalLengthLoopToProd])
      fun _ ↦ by simp [equalLengthLoopToProd])
    (ext <| TauCeti.MoorePath.ext (by simp [equalLengthLoopToProd, p.length_eq]) fun _ ↦
      by simp [equalLengthLoopToProd])
  right_inv Ω := ext <| TauCeti.MoorePath.ext (by simp [equalLengthLoopToProd]) fun _ ↦
    by simp [equalLengthLoopToProd]
  continuous_toFun := isEmbedding_toMoorePath.continuous_iff.2 <|
    MoorePath.equalLengthProdHomeomorph.continuous.comp <|
      MoorePath.EqualLengthProd.isEmbedding_toProd.continuous_iff.2 <|
        (continuous_toMoorePath.comp EqualLengthProd.continuous_fst).prodMk
          (continuous_toMoorePath.comp EqualLengthProd.continuous_snd)
  continuous_invFun := EqualLengthProd.isEmbedding_toProd.continuous_iff.2 <|
    (map _root_.ContinuousMap.fst (y := x) (by simp)).continuous.prodMk
      (map _root_.ContinuousMap.snd (y := y) (by simp)).continuous

/-- The underlying Moore path of `equalLengthProdHomeomorph x y p` is given by
`PaperLib.MoorePath.equalLengthProdHomeomorph` on the underlying Moore paths. -/
@[simp, grind =] theorem toMoorePath_equalLengthProdHomeomorph (x : X) (y : Y)
    (p : EqualLengthProd X Y x y) :
    (equalLengthProdHomeomorph x y p).toMoorePath =
      MoorePath.equalLengthProdHomeomorph
        ⟨p.fst.toMoorePath, p.snd.toMoorePath, by simp [p.length_eq]⟩ := by
  dsimp [equalLengthProdHomeomorph, equalLengthLoopToProd]

/-- The inverse of `equalLengthProdHomeomorph x y` projects a based Moore loop in `X × Y` to its
two factors. -/
@[simp, grind =] theorem equalLengthProdHomeomorph_symm_apply (x : X) (y : Y)
    (Ω : TauCeti.MooreLoopSpace (X × Y) (x, y)) :
    (equalLengthProdHomeomorph x y).symm Ω =
      ⟨map _root_.ContinuousMap.fst (y := x) (by simp) Ω,
        map _root_.ContinuousMap.snd (y := y) (by simp) Ω, by simp⟩ := by
  dsimp [equalLengthProdHomeomorph]

/-- Pairing equal-duration Moore loops is a monoid isomorphism
`EqualLengthProd X Y x y ≃* TauCeti.MooreLoopSpace (X × Y) (x, y)`. -/
def equalLengthProdMulEquiv (x : X) (y : Y) :
    EqualLengthProd X Y x y ≃* TauCeti.MooreLoopSpace (X × Y) (x, y) where
  toEquiv := (equalLengthProdHomeomorph x y).toEquiv
  map_mul' p q := by
    apply TauCeti.MooreLoopSpace.ext
    have hp : p.snd.toMoorePath.length = p.fst.toMoorePath.length := by simp [p.length_eq]
    refine TauCeti.MoorePath.ext (by simp) fun t ↦ ?_
    simp only [Equiv.toFun_as_coe, Homeomorph.coe_toEquiv, toMoorePath_equalLengthProdHomeomorph,
      MoorePath.equalLengthProdHomeomorph_apply, EqualLengthProd.fst_mul, EqualLengthProd.snd_mul,
      toMoorePath_mul, TauCeti.MoorePath.trans_apply, MoorePath.length_equalLengthProdHomeomorph]
    rw [hp]; split_ifs <;> rfl

/-- Applying `equalLengthProdMulEquiv x y` agrees with `equalLengthProdHomeomorph x y`. -/
@[simp, grind =] theorem equalLengthProdMulEquiv_apply (x : X) (y : Y)
    (p : EqualLengthProd X Y x y) :
    equalLengthProdMulEquiv x y p = equalLengthProdHomeomorph x y p := by rfl

/-- Applying `(equalLengthProdMulEquiv x y).symm` agrees with
`(equalLengthProdHomeomorph x y).symm`. -/
@[simp, grind =] theorem equalLengthProdMulEquiv_symm_apply (x : X) (y : Y)
    (Ω : TauCeti.MooreLoopSpace (X × Y) (x, y)) :
    (equalLengthProdMulEquiv x y).symm Ω = (equalLengthProdHomeomorph x y).symm Ω := by
  dsimp [equalLengthProdMulEquiv]

/-- Pairing equal-duration Moore loops is an isomorphism of topological monoids
`EqualLengthProd X Y x y ≃ₜ* TauCeti.MooreLoopSpace (X × Y) (x, y)`. -/
def equalLengthProdContinuousMulEquiv (x : X) (y : Y) :
    EqualLengthProd X Y x y ≃ₜ* TauCeti.MooreLoopSpace (X × Y) (x, y) where
  toMulEquiv := equalLengthProdMulEquiv x y
  continuous_toFun := (equalLengthProdHomeomorph x y).continuous_toFun
  continuous_invFun := (equalLengthProdHomeomorph x y).continuous_invFun

/-- Applying `equalLengthProdContinuousMulEquiv x y` agrees with `equalLengthProdHomeomorph x y`.
-/
@[simp, grind =] theorem equalLengthProdContinuousMulEquiv_apply (x : X) (y : Y)
    (p : EqualLengthProd X Y x y) :
    equalLengthProdContinuousMulEquiv x y p = equalLengthProdHomeomorph x y p := by rfl

/-- Applying `(equalLengthProdContinuousMulEquiv x y).symm` agrees with
`(equalLengthProdHomeomorph x y).symm`. -/
@[simp, grind =] theorem equalLengthProdContinuousMulEquiv_symm_apply (x : X) (y : Y)
    (Ω : TauCeti.MooreLoopSpace (X × Y) (x, y)) :
    (equalLengthProdContinuousMulEquiv x y).symm Ω = (equalLengthProdHomeomorph x y).symm Ω := by
  rfl

/-- `TauCeti.MooreLoopSpace (X × Y) (x, y)` is homotopy equivalent to
`TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y`. -/
def prodHomotopyEquiv (x : X) (y : Y) :
    TauCeti.MooreLoopSpace (X × Y) (x, y) ≃ₕ
      TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y where
  toFun := ⟨fun Ω ↦ (map _root_.ContinuousMap.fst (y := x) (by simp) Ω,
      map _root_.ContinuousMap.snd (y := y) (by simp) Ω),
    (map _root_.ContinuousMap.fst (y := x) (by simp)).continuous.prodMk
      (map _root_.ContinuousMap.snd (y := y) (by simp)).continuous⟩
  invFun := ⟨fun p ↦ (p.1.toPath.prod p.2.toPath).toMooreLoop,
    _root_.Path.continuous_toMooreLoop.comp <| _root_.Path.continuous_uncurry_iff.mp <|
      ((continuous_toPath.comp (_root_.continuous_fst.comp _root_.continuous_fst)).eval
        _root_.continuous_snd).prodMk
      ((continuous_toPath.comp (_root_.continuous_snd.comp _root_.continuous_fst)).eval
        _root_.continuous_snd)⟩
  left_inv := by
    refine ⟨{ toFun sΩ := unitHomotopy sΩ,
              continuous_toFun := (unitHomotopy (X := X × Y) (x := (x, y))).continuous,
              map_zero_left Ω := ?_, map_one_left := unitHomotopy_apply_one }⟩
    have hpath : (map _root_.ContinuousMap.fst (y := x) (by simp) Ω).toPath.prod
        (map _root_.ContinuousMap.snd (y := y) (by simp) Ω).toPath = Ω.toPath := by
      ext s <;> simp [toPath_apply]
    exact (unitHomotopy_apply_zero Ω).trans (congrArg _root_.Path.toMooreLoop hpath.symm)
  right_inv := by
    refine ⟨{ toFun sp := (unitHomotopy (sp.1, sp.2.1), unitHomotopy (sp.1, sp.2.2)),
              continuous_toFun := ((unitHomotopy (X := X) (x := x)).continuous.comp
                (_root_.continuous_fst.prodMk
                  (_root_.continuous_fst.comp _root_.continuous_snd))).prodMk
                ((unitHomotopy (X := Y) (x := y)).continuous.comp
                  (_root_.continuous_fst.prodMk
                    (_root_.continuous_snd.comp _root_.continuous_snd))),
              map_zero_left p := ?_,
              map_one_left p := Prod.ext (unitHomotopy_apply_one p.1)
                (unitHomotopy_apply_one p.2) }⟩
    have h₁ : map _root_.ContinuousMap.fst (y := x) (by simp)
        (p.1.toPath.prod p.2.toPath).toMooreLoop = p.1.toPath.toMooreLoop :=
      ext <| TauCeti.MoorePath.ext (by simp) fun _ ↦ by simp; rfl
    have h₂ : map _root_.ContinuousMap.snd (y := y) (by simp)
        (p.1.toPath.prod p.2.toPath).toMooreLoop = p.2.toPath.toMooreLoop :=
      ext <| TauCeti.MoorePath.ext (by simp) fun _ ↦ by simp; rfl
    exact Prod.ext ((unitHomotopy_apply_zero p.1).trans h₁.symm)
      ((unitHomotopy_apply_zero p.2).trans h₂.symm)

/-- Applying `PaperLib.MooreLoopSpace.prodHomotopyEquiv x y` projects `Ω` to the two factor loop
spaces. -/
@[simp, grind =] theorem prodHomotopyEquiv_apply (x : X) (y : Y)
    (Ω : TauCeti.MooreLoopSpace (X × Y) (x, y)) :
    prodHomotopyEquiv x y Ω =
      (map _root_.ContinuousMap.fst (y := x) (by simp) Ω,
        map _root_.ContinuousMap.snd (y := y) (by simp) Ω) := by rfl

/-- Applying the homotopy inverse of `PaperLib.MooreLoopSpace.prodHomotopyEquiv x y` normalizes
and pairs the two factor loops into a duration-one Moore loop in `X × Y`. -/
@[simp, grind =] theorem prodHomotopyEquiv_symm_apply (x : X) (y : Y)
    (p : TauCeti.MooreLoopSpace X x × TauCeti.MooreLoopSpace Y y) :
    (prodHomotopyEquiv x y).symm p = (p.1.toPath.prod p.2.toPath).toMooreLoop := by rfl

end Products

end MooreLoopSpace

namespace MoorePathBetween

open TauCeti.MoorePathBetween

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- Change-of-basepoint Moore loop conjugation along `γ : TauCeti.MoorePathBetween X a b`,
sending `ω` to `(γ · ω) · γ⁻¹ : TauCeti.MooreLoopSpace X a`. -/
def conjLoop (γ : TauCeti.MoorePathBetween X a b) :
    C(TauCeti.MooreLoopSpace X b, TauCeti.MooreLoopSpace X a) where
  toFun ω :=
    { toMoorePath := (γ.toMoorePath.trans ω.toMoorePath (by simp)).trans
        γ.toMoorePath.symm (by simp)
      source_eq := by simp
      target_eq := by simp }
  continuous_toFun := TauCeti.MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 <|
    (continuous_const.moorePath_trans TauCeti.MooreLoopSpace.continuous_toMoorePath
      fun _ ↦ by simp).moorePath_trans continuous_const fun _ ↦ by simp

/-- The underlying Moore path of `conjLoop γ ω` is `(γ · ω) · γ⁻¹`. -/
@[simp, grind =] theorem toMoorePath_conjLoop (γ : TauCeti.MoorePathBetween X a b)
    (ω : TauCeti.MooreLoopSpace X b) :
    (conjLoop γ ω).toMoorePath =
      (γ.toMoorePath.trans ω.toMoorePath (by simp)).trans γ.toMoorePath.symm (by simp) := by rfl

/-- The duration of `conjLoop γ ω` is
`γ.toMoorePath.length + ω.length + γ.toMoorePath.length`. -/
@[simp, grind =] theorem length_conjLoop (γ : TauCeti.MoorePathBetween X a b)
    (ω : TauCeti.MooreLoopSpace X b) :
    (conjLoop γ ω).length = γ.toMoorePath.length + ω.length + γ.toMoorePath.length := by
  rw [← TauCeti.MooreLoopSpace.length_toMoorePath, toMoorePath_conjLoop,
    TauCeti.MoorePath.length_trans, TauCeti.MoorePath.length_trans,
    TauCeti.MoorePath.length_symm, TauCeti.MooreLoopSpace.length_toMoorePath]

private theorem conjLoop_eq_trans_toFun (γ : TauCeti.MoorePathBetween X a b) :
    conjLoop γ = ((loopPrependHomotopyEquiv γ).trans (loopAppendHomotopyEquiv γ).symm).toFun ∧
    conjLoop γ.symm =
      ((loopPrependHomotopyEquiv γ).trans (loopAppendHomotopyEquiv γ).symm).invFun := by
  refine ⟨_root_.ContinuousMap.ext fun ω ↦
      TauCeti.MooreLoopSpace.ext (by simp [_root_.ContinuousMap.HomotopyEquiv.trans_apply]),
    _root_.ContinuousMap.ext fun η ↦ TauCeti.MooreLoopSpace.ext ?_⟩
  change _ = ((loopPrependHomotopyEquiv γ).symm (loopAppendHomotopyEquiv γ η)).toMoorePath
  simp [TauCeti.MoorePath.trans_assoc]

/-- Moore loop conjugation by `γ : TauCeti.MoorePathBetween X a b` is a homotopy equivalence
`TauCeti.MooreLoopSpace X b ≃ₕ TauCeti.MooreLoopSpace X a` with explicit homotopy inverse
`conjLoop γ.symm`. -/
def conjLoopHomotopyEquiv (γ : TauCeti.MoorePathBetween X a b) :
    TauCeti.MooreLoopSpace X b ≃ₕ TauCeti.MooreLoopSpace X a where
  toFun := conjLoop γ
  invFun := conjLoop γ.symm
  left_inv := by
    rw [(conjLoop_eq_trans_toFun γ).1, (conjLoop_eq_trans_toFun γ).2]
    exact ((loopPrependHomotopyEquiv γ).trans (loopAppendHomotopyEquiv γ).symm).left_inv
  right_inv := by
    rw [(conjLoop_eq_trans_toFun γ).1, (conjLoop_eq_trans_toFun γ).2]
    exact ((loopPrependHomotopyEquiv γ).trans (loopAppendHomotopyEquiv γ).symm).right_inv

/-- The forward map of `PaperLib.MoorePathBetween.conjLoopHomotopyEquiv γ` is `conjLoop γ`. -/
theorem conjLoopHomotopyEquiv_def (γ : TauCeti.MoorePathBetween X a b) :
    (conjLoopHomotopyEquiv γ).toFun = conjLoop γ := by rfl

/-- Applying `PaperLib.MoorePathBetween.conjLoopHomotopyEquiv γ` to `ω` yields `conjLoop γ ω`. -/
@[simp, grind =] theorem conjLoopHomotopyEquiv_apply (γ : TauCeti.MoorePathBetween X a b)
    (ω : TauCeti.MooreLoopSpace X b) : conjLoopHomotopyEquiv γ ω = conjLoop γ ω := by rfl

/-- Applying the homotopy inverse of `PaperLib.MoorePathBetween.conjLoopHomotopyEquiv γ` to `ω`
yields `conjLoop γ.symm ω`. -/
@[simp, grind =] theorem conjLoopHomotopyEquiv_symm_apply (γ : TauCeti.MoorePathBetween X a b)
    (ω : TauCeti.MooreLoopSpace X a) :
    (conjLoopHomotopyEquiv γ).symm ω = conjLoop γ.symm ω := by rfl

/-- Moore loop conjugation `conjLoop γ` is multiplicative up to a homotopy continuous in
`(ω₁, ω₂)`. -/
theorem homotopic_conjLoop_mul (γ : TauCeti.MoorePathBetween X a b) :
    (⟨fun pq : TauCeti.MooreLoopSpace X b × TauCeti.MooreLoopSpace X b ↦
        conjLoop γ (pq.1 * pq.2),
      (conjLoop γ).continuous.comp continuous_mul⟩ :
        C(TauCeti.MooreLoopSpace X b × TauCeti.MooreLoopSpace X b,
          TauCeti.MooreLoopSpace X a)).Homotopic
      ⟨fun pq : TauCeti.MooreLoopSpace X b × TauCeti.MooreLoopSpace X b ↦
          conjLoop γ pq.1 * conjLoop γ pq.2,
        ((conjLoop γ).continuous.comp continuous_fst).mul
          ((conjLoop γ).continuous.comp continuous_snd)⟩ := by
  refine ⟨{
    toFun sp := conjLoop γ
      (sp.2.1 * γ.symm.retrace (toNNReal sp.1 * γ.toMoorePath.length) * sp.2.2)
    continuous_toFun := (conjLoop γ).continuous.comp <|
      (((continuous_fst.comp continuous_snd).mul
        (continuous_retrace.comp (continuous_const.prodMk
          ((toNNReal_continuous.comp continuous_fst).mul continuous_const)))).mul
        (continuous_snd.comp continuous_snd))
    map_zero_left pq := by simp
    map_one_left pq := ?_ }⟩
  apply TauCeti.MooreLoopSpace.ext
  have htrunc : γ.toMoorePath.symm.truncate γ.toMoorePath.length = γ.toMoorePath.symm := by
    simpa only [TauCeti.MoorePath.length_symm] using γ.toMoorePath.symm.truncate_length
  simp [htrunc, TauCeti.MoorePath.trans_assoc]

/-- Strict unit preservation rigidity: `conjLoop γ 1 = 1` holds iff `γ` has duration zero. -/
@[simp, grind =] theorem conjLoop_one_eq_one_iff (γ : TauCeti.MoorePathBetween X a b) :
    conjLoop γ 1 = 1 ↔ γ.toMoorePath.length = 0 := by
  rw [← TauCeti.MooreLoopSpace.length_eq_zero_iff, length_conjLoop,
    TauCeti.MooreLoopSpace.length_one, add_zero, add_eq_zero, and_self]

end MoorePathBetween

end PaperLib

end
