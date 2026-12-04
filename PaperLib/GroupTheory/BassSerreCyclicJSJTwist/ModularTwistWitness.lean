module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.BrittonNormalForm
public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.CyclicDehnTwist
public import PaperLib.NumberTheory.Modular.FreeProduct

import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.Modular.Relations

/-!
# Canonical Witnesses for Cyclic Splittings, `SL(2, ℤ)`, and `F₂ *_{ℤ} F₂` Dehn Twists

This module constructs non-vacuity and sharpness witnesses for `CyclicSplitting`, `EdgeDehnTwist`,
and `CyclicDehnTwist` on genuine canonical groups:

1. **Modular Amalgam `SL(2, ℤ) ≃* (ℤ/4ℤ) *_{ℤ/2ℤ} (ℤ/6ℤ)`**: exhibits the Bass–Serre `(4, 6; 2)`
   biregular cyclic JSJ tree of `SL(2, ℤ)` with vertex stabilizers of orders `4` and `6`,
   elliptic torsion generators (`S`, `T * S`), the hyperbolic Anosov matrix `!![2, 1; 1, 1]` of
   translation length `4`, finite centralizer twist subgroups, and a nontrivial order-`2` inner
   `edgeDehnTwist` with trivial outer class at `Group.sl2zLeftTwistParam`.
2. **Free-by-Free Amalgam `F₂ *_{[a, b]} F₂`**: exhibits a genuine cyclic splitting over `ℤ` with
   hyperbolic element `of false a * of true a` of translation length `2`, an infinite-order outer
   Dehn twist via `Monoid.PushoutI.not_isOfFinOrder_mk'_dehnTwist_of_not_isOfFinOrder` at
   `Group.freeGroupCommTwistParam`, and virtually abelian centralizer twist subgroups via
   `IsFreeGroup.isMulCommutative_centralizer`.
-/

public section

open scoped MatrixGroups

universe u

/-! ### Section 0: Bass–Serre 2-Step and 4-Step Hyperbolic Path Criteria on the Segment Tree -/

namespace Monoid.PushoutI

open TauCeti.SerreGraph TauCeti.GraphOfGroups

private theorem of_false_smul_baseDart_ne {A B : Type u} {C : Type u} [Group A] [Group B] [Group C]
    {f : C →* A} {g : C →* B} (hf : Function.Injective f) (hg : Function.Injective g)
    {a : A} (ha : a ∉ f.range) :
    Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (false : segment.V) a •
        segmentBassSerreBaseDart hf hg ≠
      segmentBassSerreBaseDart hf hg := by
  intro hsmul
  have hmem : Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (false : segment.V) a ∈
      MulAction.stabilizer (Monoid.PushoutI (segmentMaps f g hf hg))
        (segmentBassSerreBaseDart hf hg) := hsmul
  rw [stabilizer_segmentBassSerre_baseDart] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 : Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (false : segment.V) a =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (false : segment.V) (f c) := by
    rw [← hc]
    erw [← Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) (false : segment.V) c,
      segmentMaps_false]
    rfl
  have hφ : ∀ b : segment.V, Function.Injective (segmentMaps f g hf hg b) := by
    intro b
    cases b
    · rw [segmentMaps_false]
      exact hf
    · rw [segmentMaps_true]
      exact hg
  exact ha ⟨c, (Monoid.PushoutI.of_injective hφ (false : segment.V) h1).symm⟩

private theorem of_true_smul_rev_baseDart_ne {A B : Type u} {C : Type u} [Group A] [Group B]
    [Group C] {f : C →* A} {g : C →* B} (hf : Function.Injective f) (hg : Function.Injective g)
    {b : B} (hb : b ∉ g.range) :
    Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (true : segment.V) b •
        (segmentBassSerreGTree hf hg).rev (segmentBassSerreBaseDart hf hg) ≠
      (segmentBassSerreGTree hf hg).rev (segmentBassSerreBaseDart hf hg) := by
  intro hsmul
  rw [← TauCeti.GTree.rev_smul] at hsmul
  have hsmul' : Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (true : segment.V) b •
      segmentBassSerreBaseDart hf hg = segmentBassSerreBaseDart hf hg :=
    (segmentBassSerreGTree hf hg).rev_injective hsmul
  have hmem : Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (true : segment.V) b ∈
      MulAction.stabilizer (Monoid.PushoutI (segmentMaps f g hf hg))
        (segmentBassSerreBaseDart hf hg) := hsmul'
  rw [stabilizer_segmentBassSerre_baseDart] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 : Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (true : segment.V) b =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) (true : segment.V) (g c) := by
    rw [← hc]
    erw [← Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) (true : segment.V) c,
      segmentMaps_true]
    rfl
  have hφ : ∀ v : segment.V, Function.Injective (segmentMaps f g hf hg v) := by
    intro v
    cases v
    · rw [segmentMaps_false]
      exact hf
    · rw [segmentMaps_true]
      exact hg
  exact hb ⟨c, (Monoid.PushoutI.of_injective hφ (true : segment.V) h1).symm⟩

private theorem isHyperbolic_four_step_segmentBassSerre {A B C : Type u} [Group A] [Group B]
    [Group C] {f : C →* A} {g : C →* B} (hf : Function.Injective f) (hg : Function.Injective g)
    {s₁ s₂ : A} (hs₁ : s₁ ∉ f.range) (hs₂ : s₂ ∉ f.range)
    {u₁ u₂ : B} (hu₁ : u₁ ∉ g.range) (hu₂ : u₂ ∉ g.range) :
    let ψ := segmentMaps f g hf hg
    let T := segmentBassSerreGTree hf hg
    let w := Monoid.PushoutI.of (φ := ψ) (true : segment.V) u₁ *
      Monoid.PushoutI.of (φ := ψ) (false : segment.V) s₁ *
      Monoid.PushoutI.of (φ := ψ) (true : segment.V) u₂ *
      Monoid.PushoutI.of (φ := ψ) (false : segment.V) s₂
    T.IsHyperbolic w ∧ T.translationLength w = 4 := by
  intro ψ T w
  let vL := segmentBassSerreLeftVertex hf hg
  let vR := segmentBassSerreRightVertex hf hg
  let e₀ := segmentBassSerreBaseDart hf hg
  let x₁ := Monoid.PushoutI.of (φ := ψ) (true : segment.V) u₁
  let y₁ := Monoid.PushoutI.of (φ := ψ) (false : segment.V) s₁
  let x₂ := Monoid.PushoutI.of (φ := ψ) (true : segment.V) u₂
  let y₂ := Monoid.PushoutI.of (φ := ψ) (false : segment.V) s₂
  have hx₁v : x₁ • vR = vR := (MulAction.mem_stabilizer_iff).mp (by
    rw [stabilizer_segmentBassSerre_rightVertex]; exact ⟨u₁, rfl⟩)
  have hx₂v : x₂ • vR = vR := (MulAction.mem_stabilizer_iff).mp (by
    rw [stabilizer_segmentBassSerre_rightVertex]; exact ⟨u₂, rfl⟩)
  have hy₁v : y₁ • vL = vL := (MulAction.mem_stabilizer_iff).mp (by
    rw [stabilizer_segmentBassSerre_leftVertex]; exact ⟨s₁, rfl⟩)
  have hy₂v : y₂ • vL = vL := (MulAction.mem_stabilizer_iff).mp (by
    rw [stabilizer_segmentBassSerre_leftVertex]; exact ⟨s₂, rfl⟩)
  have hsrc : T.src e₀ = vL := segmentBassSerre_src_baseDart hf hg
  have htgt : T.tgt e₀ = vR := segmentBassSerre_tgt_baseDart hf hg
  have hrev_src : T.src (T.rev e₀) = vR := by rw [T.src_rev, htgt]
  have hrev_tgt : T.tgt (T.rev e₀) = vL := by rw [T.tgt_rev, hsrc]
  let a₀ : @Quiver.Hom T.V T.toSerreGraph.toQuiver vL vR := ⟨e₀, hsrc, htgt⟩
  let a₁ : @Quiver.Hom T.V T.toSerreGraph.toQuiver vR (x₁ • vL) :=
    ⟨x₁ • T.rev e₀, by rw [T.src_smul, hrev_src, hx₁v], by rw [T.tgt_smul, hrev_tgt]⟩
  let a₂ : @Quiver.Hom T.V T.toSerreGraph.toQuiver (x₁ • vL) ((x₁ * y₁) • vR) :=
    ⟨(x₁ * y₁) • e₀, by rw [T.src_smul, hsrc, mul_smul, hy₁v], by rw [T.tgt_smul, htgt]⟩
  let a₃ : @Quiver.Hom T.V T.toSerreGraph.toQuiver ((x₁ * y₁) • vR) (w • vL) :=
    ⟨(x₁ * y₁ * x₂) • T.rev e₀, by rw [T.src_smul, hrev_src, mul_smul, hx₂v],
      by rw [T.tgt_smul, hrev_tgt, show w = x₁ * y₁ * x₂ * y₂ from rfl,
        mul_smul (x₁ * y₁ * x₂) y₂, hy₂v]⟩
  let p : T.toSerreGraph.Path vL (w • vL) := (((Quiver.Path.nil.cons a₀).cons a₁).cons a₂).cons a₃
  have h01 : a₁.1 ≠ T.rev a₀.1 := of_true_smul_rev_baseDart_ne hf hg hu₁
  have h12 : a₂.1 ≠ T.rev a₁.1 := fun h ↦ by
    dsimp only [a₂, a₁] at h; rw [TauCeti.GTree.rev_smul, T.rev_rev, mul_smul] at h
    exact of_false_smul_baseDart_ne hf hg hs₁ (MulAction.injective x₁ h)
  have h23 : a₃.1 ≠ T.rev a₂.1 := fun h ↦ by
    dsimp only [a₃, a₂] at h; rw [TauCeti.GTree.rev_smul, mul_smul] at h
    exact of_true_smul_rev_baseDart_ne hf hg hu₂ (MulAction.injective (x₁ * y₁) h)
  have hp_red : TauCeti.SerreGraph.Path.IsReduced T.toSerreGraph p := by
    refine (TauCeti.SerreGraph.Path.isReduced_cons_cons _ _ a₂ a₃).mpr ⟨?_, h23⟩
    refine (TauCeti.SerreGraph.Path.isReduced_cons_cons _ _ a₁ a₂).mpr ⟨?_, h12⟩
    exact (TauCeti.SerreGraph.Path.isReduced_cons_cons _ _ a₀ a₁).mpr
      ⟨TauCeti.SerreGraph.Path.isReduced_toPath T.toSerreGraph a₀, h01⟩
  have hgeo : T.isTree.geodesicPath vL (w • vL) = p :=
    (T.isTree.eq_geodesicPath_of_isReduced hp_red).symm
  have hnb : vL ∈ T.axis w := by
    rw [TauCeti.GTree.mem_axis_iff_no_backtrack, hgeo]
    intro e he f hf_head hbad
    simp only [p, TauCeti.SerreGraph.Path.darts_cons, TauCeti.SerreGraph.Path.darts_nil,
      List.nil_append, List.cons_append, List.getLast?_cons_cons, List.getLast?_singleton,
      List.head?_cons, Option.mem_def, Option.some.injEq] at he hf_head
    subst he; subst hf_head; dsimp only [a₃, a₀] at hbad
    change (x₁ * y₁ * x₂ * y₂) • e₀ = T.rev ((x₁ * y₁ * x₂) • T.rev e₀) at hbad
    rw [TauCeti.GTree.rev_smul, T.rev_rev, mul_smul (x₁ * y₁ * x₂) y₂] at hbad
    exact of_false_smul_baseDart_ne hf hg hs₂ (MulAction.injective (x₁ * y₁ * x₂) hbad)
  have hlen : T.translationLength w = 4 := by
    rw [← (TauCeti.GTree.mem_axis_iff).mp hnb, ← T.isTree.length_geodesicPath, hgeo]; rfl
  exact ⟨(TauCeti.GTree.translationLength_pos_iff).mp (by omega), hlen⟩

private theorem isHyperbolic_two_step_segmentBassSerre {A B C : Type u} [Group A] [Group B]
    [Group C] {f : C →* A} {g : C →* B} (hf : Function.Injective f) (hg : Function.Injective g)
    {s : A} (hs : s ∉ f.range) {u : B} (hu : u ∉ g.range) :
    let ψ := segmentMaps f g hf hg
    let T := segmentBassSerreGTree hf hg
    let w := Monoid.PushoutI.of (φ := ψ) (false : segment.V) s *
      Monoid.PushoutI.of (φ := ψ) (true : segment.V) u
    T.IsHyperbolic w ∧ T.translationLength w = 2 := by
  intro ψ T w
  let vL := segmentBassSerreLeftVertex hf hg
  let vR := segmentBassSerreRightVertex hf hg
  let e₀ := segmentBassSerreBaseDart hf hg
  let y := Monoid.PushoutI.of (φ := ψ) (false : segment.V) s
  let x := Monoid.PushoutI.of (φ := ψ) (true : segment.V) u
  have hy_v : y • vL = vL := (MulAction.mem_stabilizer_iff).mp (by
    rw [stabilizer_segmentBassSerre_leftVertex]; exact ⟨s, rfl⟩)
  have hx_v : x • vR = vR := (MulAction.mem_stabilizer_iff).mp (by
    rw [stabilizer_segmentBassSerre_rightVertex]; exact ⟨u, rfl⟩)
  have hsrc : T.src e₀ = vL := segmentBassSerre_src_baseDart hf hg
  have htgt : T.tgt e₀ = vR := segmentBassSerre_tgt_baseDart hf hg
  have hrev_src : T.src (T.rev e₀) = vR := by rw [T.src_rev, htgt]
  have hrev_tgt : T.tgt (T.rev e₀) = vL := by rw [T.tgt_rev, hsrc]
  let a₀ : @Quiver.Hom T.V T.toSerreGraph.toQuiver vR vL := ⟨T.rev e₀, hrev_src, hrev_tgt⟩
  let a₁ : @Quiver.Hom T.V T.toSerreGraph.toQuiver vL (w • vR) :=
    ⟨y • e₀, by rw [T.src_smul, hsrc, hy_v],
      by rw [T.tgt_smul, htgt]; change y • vR = (y * x) • vR; rw [mul_smul, hx_v]⟩
  let p : T.toSerreGraph.Path vR (w • vR) := (Quiver.Path.nil.cons a₀).cons a₁
  have h01 : a₁.1 ≠ T.rev a₀.1 := fun h ↦ by
    dsimp only [a₁, a₀] at h; rw [T.rev_rev] at h; exact of_false_smul_baseDart_ne hf hg hs h
  have hp_red : TauCeti.SerreGraph.Path.IsReduced T.toSerreGraph p :=
    (TauCeti.SerreGraph.Path.isReduced_cons_cons T.toSerreGraph Quiver.Path.nil a₀ a₁).mpr
      ⟨TauCeti.SerreGraph.Path.isReduced_toPath T.toSerreGraph a₀, h01⟩
  have hgeo : T.isTree.geodesicPath vR (w • vR) = p :=
    (T.isTree.eq_geodesicPath_of_isReduced hp_red).symm
  have hnb : vR ∈ T.axis w := by
    rw [TauCeti.GTree.mem_axis_iff_no_backtrack, hgeo]
    intro e he f hf_head hbad
    simp only [p, TauCeti.SerreGraph.Path.darts_cons, TauCeti.SerreGraph.Path.darts_nil,
      List.nil_append, List.cons_append, List.getLast?_cons_cons, List.getLast?_singleton,
      List.head?_cons, Option.mem_def, Option.some.injEq] at he hf_head
    subst he; subst hf_head; dsimp only [a₁, a₀] at hbad
    change (y * x) • T.rev e₀ = T.rev (y • e₀) at hbad
    rw [TauCeti.GTree.rev_smul, mul_smul] at hbad
    exact of_true_smul_rev_baseDart_ne hf hg hu (MulAction.injective y hbad)
  have hlen : T.translationLength w = 2 := by
    rw [← (TauCeti.GTree.mem_axis_iff).mp hnb, ← T.isTree.length_geodesicPath, hgeo]; rfl
  exact ⟨(TauCeti.GTree.translationLength_pos_iff).mp (by omega), hlen⟩

end Monoid.PushoutI

/-! ### Section 1: The Modular Group Amalgam `SL(2, ℤ) ≃* (ℤ/4ℤ) *_{ℤ/2ℤ} (ℤ/6ℤ)` -/

namespace Group

open TauCeti.SerreGraph TauCeti.GraphOfGroups

/-- Embedding `ℤ/2ℤ ↪ ℤ/4ℤ` (`1 ↦ 2`) for the left edge-group inclusion of `SL(2, ℤ)`. -/
def sl2zLeftMap : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) where
  toFun x := Multiplicative.ofAdd (2 * ((Multiplicative.toAdd x).val : ZMod 4))
  map_one' := by decide
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    fin_cases a <;> fin_cases b <;> decide

/-- Definitional unfolding of `Group.sl2zLeftMap`. -/
theorem sl2zLeftMap_def :
    (sl2zLeftMap : Multiplicative (ZMod 2) → Multiplicative (ZMod 4)) =
      fun x ↦ Multiplicative.ofAdd (2 * ((Multiplicative.toAdd x).val : ZMod 4)) := by
  rfl

/-- Evaluation of `Group.sl2zLeftMap`. -/
@[simp] theorem sl2zLeftMap_apply (x : Multiplicative (ZMod 2)) :
    sl2zLeftMap x = Multiplicative.ofAdd (2 * ((Multiplicative.toAdd x).val : ZMod 4)) := by
  rfl

/-- Value of `Group.sl2zLeftMap` on the generator `ofAdd 1`. -/
theorem sl2zLeftMap_ofAdd_one :
    sl2zLeftMap (Multiplicative.ofAdd (1 : ZMod 2)) =
      Multiplicative.ofAdd (2 : ZMod 4) := by
  decide

/-- Injectivity of `Group.sl2zLeftMap`. -/
theorem sl2zLeftMap_injective : Function.Injective sl2zLeftMap := by
  intro x y h
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The image of `Group.sl2zLeftMap` is a proper subgroup of `Multiplicative (ZMod 4)`. -/
theorem sl2zLeftMap_range_ne_top : sl2zLeftMap.range ≠ ⊤ := by
  intro htop
  have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈ sl2zLeftMap.range := by
    rw [htop]
    trivial
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  fin_cases a <;> exact absurd hx (by decide)

/-- Embedding `ℤ/2ℤ ↪ ℤ/6ℤ` (`1 ↦ 3`) for the right edge-group inclusion of `SL(2, ℤ)`. -/
def sl2zRightMap : Multiplicative (ZMod 2) →* Multiplicative (ZMod 6) where
  toFun x := Multiplicative.ofAdd (3 * ((Multiplicative.toAdd x).val : ZMod 6))
  map_one' := by decide
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    fin_cases a <;> fin_cases b <;> decide

/-- Definitional unfolding of `Group.sl2zRightMap`. -/
theorem sl2zRightMap_def :
    (sl2zRightMap : Multiplicative (ZMod 2) → Multiplicative (ZMod 6)) =
      fun x ↦ Multiplicative.ofAdd (3 * ((Multiplicative.toAdd x).val : ZMod 6)) := by
  rfl

/-- Evaluation of `Group.sl2zRightMap`. -/
@[simp] theorem sl2zRightMap_apply (x : Multiplicative (ZMod 2)) :
    sl2zRightMap x = Multiplicative.ofAdd (3 * ((Multiplicative.toAdd x).val : ZMod 6)) := by
  rfl

/-- Value of `Group.sl2zRightMap` on the generator `ofAdd 1`. -/
theorem sl2zRightMap_ofAdd_one :
    sl2zRightMap (Multiplicative.ofAdd (1 : ZMod 2)) =
      Multiplicative.ofAdd (3 : ZMod 6) := by
  decide

/-- Injectivity of `Group.sl2zRightMap`. -/
theorem sl2zRightMap_injective : Function.Injective sl2zRightMap := by
  intro x y h
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- The image of `Group.sl2zRightMap` is a proper subgroup of `Multiplicative (ZMod 6)`. -/
theorem sl2zRightMap_range_ne_top : sl2zRightMap.range ≠ ⊤ := by
  intro htop
  have hmem : Multiplicative.ofAdd (1 : ZMod 6) ∈ sl2zRightMap.range := by
    rw [htop]
    trivial
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  fin_cases a <;> exact absurd hx (by decide)

private theorem sl2z_T_mul_S_pow_six :
    (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ^ 6 = 1 := by
  have h3 := TauCeti.ModularGroup.T_mul_S_pow_three
  calc (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ^ 6
      = ((_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ^ 3) ^ 2 := by
          rw [← pow_mul]
    _ = (-1 : SL(2, ℤ)) ^ 2 := by rw [h3]
    _ = 1 := by simp

private def sl2zAmalgamHomV :
    ∀ v : segment.V,
      (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective).vertexGroup
        v →* SL(2, ℤ)
  | false => _root_.ModularGroup.cyclicZModHom 4 _root_.ModularGroup.S
      TauCeti.ModularGroup.S_pow_four
  | true => _root_.ModularGroup.cyclicZModHom 6
      (_root_.ModularGroup.T * _root_.ModularGroup.S) sl2z_T_mul_S_pow_six

private def sl2zAmalgamBaseHom : Multiplicative (ZMod 2) →* SL(2, ℤ) :=
  _root_.ModularGroup.cyclicZModHom 2 (-1 : SL(2, ℤ)) (by simp)

private noncomputable def sl2zAmalgamHom :
    Monoid.PushoutI
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) →*
      SL(2, ℤ) :=
  Monoid.PushoutI.lift sl2zAmalgamHomV sl2zAmalgamBaseHom fun v ↦ by
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    cases v <;> rcases hc with rfl | rfl
    · erw [segmentMaps_false]; simp only [ofAdd_zero, map_one]
    · erw [segmentMaps_false]
      change _root_.ModularGroup.cyclicZModHom 4 _ _
          (sl2zLeftMap (Multiplicative.ofAdd (1 : ZMod 2))) =
        _root_.ModularGroup.cyclicZModHom 2 _ _ (Multiplicative.ofAdd (1 : ZMod 2))
      rw [sl2zLeftMap_ofAdd_one, _root_.ModularGroup.cyclicZModHom_apply,
        _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd, toAdd_ofAdd]
      change (_root_.ModularGroup.S : SL(2, ℤ)) ^ 2 = (-1 : SL(2, ℤ)) ^ 1
      rw [pow_one, TauCeti.ModularGroup.S_sq]
    · erw [segmentMaps_true]; simp only [ofAdd_zero, map_one]
    · erw [segmentMaps_true]
      change _root_.ModularGroup.cyclicZModHom 6 _ _
          (sl2zRightMap (Multiplicative.ofAdd (1 : ZMod 2))) =
        _root_.ModularGroup.cyclicZModHom 2 _ _ (Multiplicative.ofAdd (1 : ZMod 2))
      rw [sl2zRightMap_ofAdd_one, _root_.ModularGroup.cyclicZModHom_apply,
        _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd, toAdd_ofAdd]
      change (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ^ 3 = (-1 : SL(2, ℤ)) ^ 1
      rw [pow_one, TauCeti.ModularGroup.T_mul_S_pow_three]

private theorem sl2zAmalgamHom_of_false (a : Multiplicative (ZMod 4)) :
    sl2zAmalgamHom
        (Monoid.PushoutI.of
          (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          (false : segment.V) a) =
      (_root_.ModularGroup.S : SL(2, ℤ)) ^ (Multiplicative.toAdd a).val := by
  rw [sl2zAmalgamHom]
  exact (Monoid.PushoutI.lift_of sl2zAmalgamHomV _ _ (i := (false : segment.V)) a).trans
    (_root_.ModularGroup.cyclicZModHom_apply 4 _ _ a)

private theorem sl2zAmalgamHom_of_true (b : Multiplicative (ZMod 6)) :
    sl2zAmalgamHom
        (Monoid.PushoutI.of
          (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          (true : segment.V) b) =
      (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2,
        ℤ)) ^ (Multiplicative.toAdd b).val := by
  rw [sl2zAmalgamHom]
  exact (Monoid.PushoutI.lift_of sl2zAmalgamHomV _ _ (i := (true : segment.V)) b).trans
    (_root_.ModularGroup.cyclicZModHom_apply 6 _ _ b)

private theorem sl2zAmalgamHom_base (c : Multiplicative (ZMod 2)) :
    sl2zAmalgamHom
        (Monoid.PushoutI.base
          (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) c) =
      (-1 : SL(2, ℤ)) ^ (Multiplicative.toAdd c).val := by
  rw [sl2zAmalgamHom, Monoid.PushoutI.lift_base]
  exact _root_.ModularGroup.cyclicZModHom_apply 2 _ _ c

private theorem sl2zAmalgamHom_surjective : Function.Surjective sl2zAmalgamHom := by
  intro g
  have hcl : g ∈ Subgroup.closure
      {(_root_.ModularGroup.S : SL(2, ℤ)), _root_.ModularGroup.T * _root_.ModularGroup.S} := by
    rw [TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S]; trivial
  refine Subgroup.closure_induction (fun s hs ↦ ?_) ⟨1, map_one _⟩
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, ha ▸ hb ▸ map_mul _ _ _⟩)
    (fun _ _ ⟨a, ha⟩ ↦ ⟨a⁻¹, ha ▸ map_inv _ _⟩) hcl
  rcases hs with rfl | rfl
  · refine ⟨Monoid.PushoutI.of
        (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        (false : segment.V) (Multiplicative.ofAdd (1 : ZMod 4)), ?_⟩
    exact (sl2zAmalgamHom_of_false (Multiplicative.ofAdd (1 : ZMod 4))).trans (by
      rw [toAdd_ofAdd, show (1 : ZMod 4).val = 1 from rfl, pow_one])
  · refine ⟨Monoid.PushoutI.of
        (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        (true : segment.V) (Multiplicative.ofAdd (1 : ZMod 6)), ?_⟩
    exact (sl2zAmalgamHom_of_true (Multiplicative.ofAdd (1 : ZMod 6))).trans (by
      rw [toAdd_ofAdd, show (1 : ZMod 6).val = 1 from rfl, pow_one])

private noncomputable def sl2zToCoprodLeft :
    Multiplicative (ZMod 4) →*
      Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  Monoid.Coprod.inl.comp
    (_root_.ModularGroup.cyclicZModHom 4 (Multiplicative.ofAdd (1 : ZMod 2)) (by decide))

private noncomputable def sl2zToCoprodRight :
    Multiplicative (ZMod 6) →*
      Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  Monoid.Coprod.inr.comp
    (_root_.ModularGroup.cyclicZModHom 6 (Multiplicative.ofAdd (1 : ZMod 3)) (by decide))

private noncomputable def sl2zToCoprodV :
    ∀ v : segment.V,
      (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective).vertexGroup
        v →* Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
  | false => sl2zToCoprodLeft
  | true => sl2zToCoprodRight

private noncomputable def sl2zToCoprod :
    Monoid.PushoutI
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) →*
      Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  Monoid.PushoutI.lift sl2zToCoprodV (1 : Multiplicative (ZMod 2) →* _) fun v ↦ by
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    cases v <;> rcases hc with rfl | rfl
    · erw [segmentMaps_false]; simp only [ofAdd_zero, map_one]
    · erw [segmentMaps_false]
      change Monoid.Coprod.inl (_root_.ModularGroup.cyclicZModHom 4 _ _
          (sl2zLeftMap (Multiplicative.ofAdd (1 : ZMod 2)))) = 1
      rw [sl2zLeftMap_ofAdd_one, _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd,
        show (2 : ZMod 4).val = 2 from rfl,
        show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 from by decide, map_one]
    · erw [segmentMaps_true]; simp only [ofAdd_zero, map_one]
    · erw [segmentMaps_true]
      change Monoid.Coprod.inr (_root_.ModularGroup.cyclicZModHom 6 _ _
          (sl2zRightMap (Multiplicative.ofAdd (1 : ZMod 2)))) = 1
      rw [sl2zRightMap_ofAdd_one, _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd,
        show (3 : ZMod 6).val = 3 from rfl,
        show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 from by decide, map_one]

private theorem sl2zToCoprod_of_false (a : Multiplicative (ZMod 4)) :
    sl2zToCoprod
        (Monoid.PushoutI.of
          (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          (false : segment.V) a) =
      Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd a).val) := by
  rw [sl2zToCoprod]
  exact (Monoid.PushoutI.lift_of sl2zToCoprodV _ _ (i := (false : segment.V)) a).trans
    (congrArg Monoid.Coprod.inl (_root_.ModularGroup.cyclicZModHom_apply 4 _ _ a))

private theorem sl2zToCoprod_of_true (b : Multiplicative (ZMod 6)) :
    sl2zToCoprod
        (Monoid.PushoutI.of
          (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          (true : segment.V) b) =
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3) ^ (Multiplicative.toAdd b).val) := by
  rw [sl2zToCoprod]
  exact (Monoid.PushoutI.lift_of sl2zToCoprodV _ _ (i := (true : segment.V)) b).trans
    (congrArg Monoid.Coprod.inr (_root_.ModularGroup.cyclicZModHom_apply 6 _ _ b))

private theorem sl2zToCoprod_base (c : Multiplicative (ZMod 2)) :
    sl2zToCoprod
        (Monoid.PushoutI.base
          (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) c) =
      1 := by
  rw [sl2zToCoprod, Monoid.PushoutI.lift_base]
  rfl

private noncomputable def sl2zOfFalse :
    Multiplicative (ZMod 4) →* Monoid.PushoutI
      (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) :=
  Monoid.PushoutI.of (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
    sl2zRightMap_injective) (false : segment.V)

private noncomputable def sl2zOfTrue :
    Multiplicative (ZMod 6) →* Monoid.PushoutI
      (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) :=
  Monoid.PushoutI.of (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
    sl2zRightMap_injective) (true : segment.V)

private theorem sl2zAmalgam_base_le_center :
    (Monoid.PushoutI.base
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)).range ≤
      Subgroup.center (Monoid.PushoutI
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)) := by
  let ψ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective
  rintro _ ⟨c, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro x
  refine Monoid.PushoutI.induction_on (motive := fun y ↦
    y * Monoid.PushoutI.base ψ c = Monoid.PushoutI.base ψ c * y)
    x (fun v g ↦ ?_) (fun d ↦ ?_) (fun u w hu hw ↦ ?_)
  · cases v
    · have h1 : Monoid.PushoutI.base ψ c = sl2zOfFalse (sl2zLeftMap c) := by
        dsimp only [ψ, sl2zOfFalse]
        erw [← Monoid.PushoutI.of_apply_eq_base (segmentMaps sl2zLeftMap sl2zRightMap
          sl2zLeftMap_injective sl2zRightMap_injective) (false : segment.V) c, segmentMaps_false]
        rfl
      have hcomm : ∀ a : Multiplicative (ZMod 4),
          sl2zOfFalse a * Monoid.PushoutI.base ψ c = Monoid.PushoutI.base ψ c * sl2zOfFalse a :=
        fun a ↦ by rw [h1, ← sl2zOfFalse.map_mul, ← sl2zOfFalse.map_mul, mul_comm]
      exact hcomm (g : Multiplicative (ZMod 4))
    · have h1 : Monoid.PushoutI.base ψ c = sl2zOfTrue (sl2zRightMap c) := by
        dsimp only [ψ, sl2zOfTrue]
        erw [← Monoid.PushoutI.of_apply_eq_base (segmentMaps sl2zLeftMap sl2zRightMap
          sl2zLeftMap_injective sl2zRightMap_injective) (true : segment.V) c, segmentMaps_true]
        rfl
      have hcomm : ∀ b : Multiplicative (ZMod 6),
          sl2zOfTrue b * Monoid.PushoutI.base ψ c = Monoid.PushoutI.base ψ c * sl2zOfTrue b :=
        fun b ↦ by rw [h1, ← sl2zOfTrue.map_mul, ← sl2zOfTrue.map_mul, mul_comm]
      exact hcomm (g : Multiplicative (ZMod 6))
  · rw [← map_mul, ← map_mul, mul_comm]
  · calc u * w * Monoid.PushoutI.base ψ c
        = u * (w * Monoid.PushoutI.base ψ c) := mul_assoc _ _ _
      _ = u * (Monoid.PushoutI.base ψ c * w) := by rw [hw]
      _ = (u * Monoid.PushoutI.base ψ c) * w := (mul_assoc _ _ _).symm
      _ = Monoid.PushoutI.base ψ c * u * w := by rw [hu]
      _ = Monoid.PushoutI.base ψ c * (u * w) := mul_assoc _ _ _

private theorem sl2zToCoprod_eq_one_iff
    {x : Monoid.PushoutI
      (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)} :
    sl2zToCoprod x = 1 ↔
      x ∈ (Monoid.PushoutI.base
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
          sl2zRightMap_injective)).range := by
  let ψ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective
  let K : Subgroup (Monoid.PushoutI ψ) := (Monoid.PushoutI.base ψ).range
  have : K.Normal := Subgroup.normal_of_le_center sl2zAmalgam_base_le_center
  have hker : K ≤ sl2zToCoprod.ker := fun _ ⟨c, hc⟩ ↦ hc ▸ sl2zToCoprod_base c
  let qToC := QuotientGroup.lift K sl2zToCoprod hker
  have hleft_sq : (QuotientGroup.mk (sl2zOfFalse (Multiplicative.ofAdd (1 : ZMod 4))) :
      Monoid.PushoutI ψ ⧸ K) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
    have hbase : Monoid.PushoutI.base ψ (Multiplicative.ofAdd (1 : ZMod 2)) =
        sl2zOfFalse (sl2zLeftMap (Multiplicative.ofAdd (1 : ZMod 2))) := by
      dsimp only [ψ, sl2zOfFalse]
      erw [← Monoid.PushoutI.of_apply_eq_base (segmentMaps sl2zLeftMap sl2zRightMap
        sl2zLeftMap_injective sl2zRightMap_injective) (false : segment.V)
        (Multiplicative.ofAdd (1 : ZMod 2)), segmentMaps_false]
      rfl
    rw [hbase, sl2zLeftMap_ofAdd_one, show Multiplicative.ofAdd (2 : ZMod 4) =
      (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 from by decide, sl2zOfFalse.map_pow]
  have hright_cube : (QuotientGroup.mk (sl2zOfTrue (Multiplicative.ofAdd (1 : ZMod 6))) :
      Monoid.PushoutI ψ ⧸ K) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
    have hbase : Monoid.PushoutI.base ψ (Multiplicative.ofAdd (1 : ZMod 2)) =
        sl2zOfTrue (sl2zRightMap (Multiplicative.ofAdd (1 : ZMod 2))) := by
      dsimp only [ψ, sl2zOfTrue]
      erw [← Monoid.PushoutI.of_apply_eq_base (segmentMaps sl2zLeftMap sl2zRightMap
        sl2zLeftMap_injective sl2zRightMap_injective) (true : segment.V)
        (Multiplicative.ofAdd (1 : ZMod 2)), segmentMaps_true]
      rfl
    rw [hbase, sl2zRightMap_ofAdd_one, show Multiplicative.ofAdd (3 : ZMod 6) =
      (Multiplicative.ofAdd (1 : ZMod 6)) ^ 3 from by decide, sl2zOfTrue.map_pow]
  let cToQ : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →*
      Monoid.PushoutI ψ ⧸ K :=
    Monoid.Coprod.lift
      (_root_.ModularGroup.cyclicZModHom 2 _ hleft_sq)
      (_root_.ModularGroup.cyclicZModHom 3 _ hright_cube)
  have hcToQ_qToC : ∀ q : Monoid.PushoutI ψ ⧸ K, cToQ (qToC q) = q := by
    intro q
    refine QuotientGroup.induction_on q fun y ↦ ?_
    refine Monoid.PushoutI.induction_on (motive := fun z ↦
        cToQ (qToC (QuotientGroup.mk z)) = QuotientGroup.mk z)
      y (fun v g ↦ ?_) (fun d ↦ ?_) (fun u w hu hw ↦ by simp only [map_mul, QuotientGroup.mk_mul,
        hu, hw])
    · cases v
      · have hleft : ∀ a : ZMod 4,
            cToQ (qToC (QuotientGroup.mk (sl2zOfFalse (Multiplicative.ofAdd a)))) =
              QuotientGroup.mk (sl2zOfFalse (Multiplicative.ofAdd a)) := by
          intro a
          have hpow : ∀ n : ℕ, cToQ (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2) ^ n)) =
              QuotientGroup.mk (sl2zOfFalse (Multiplicative.ofAdd (1 : ZMod 4)) ^ n) := fun n ↦ by
            dsimp only [cToQ]
            rw [map_pow, map_pow, Monoid.Coprod.lift_apply_inl,
              _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd,
              show (1 : ZMod 2).val = 1 from rfl, pow_one, QuotientGroup.mk_pow]
          have hq : qToC (QuotientGroup.mk (sl2zOfFalse (Multiplicative.ofAdd a))) =
              Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2) ^ a.val) := by
            change sl2zToCoprod (sl2zOfFalse (Multiplicative.ofAdd a)) = _
            dsimp only [sl2zOfFalse]; erw [sl2zToCoprod_of_false]; rfl
          have ha : (Multiplicative.ofAdd (1 : ZMod 4)) ^ a.val = Multiplicative.ofAdd a := by
            fin_cases a <;> decide
          rw [hq, hpow, ← sl2zOfFalse.map_pow, ha]
        exact hleft (Multiplicative.toAdd (g : Multiplicative (ZMod 4)))
      · have hright : ∀ b : ZMod 6,
            cToQ (qToC (QuotientGroup.mk (sl2zOfTrue (Multiplicative.ofAdd b)))) =
              QuotientGroup.mk (sl2zOfTrue (Multiplicative.ofAdd b)) := by
          intro b
          have hpow : ∀ n : ℕ, cToQ (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3) ^ n)) =
              QuotientGroup.mk (sl2zOfTrue (Multiplicative.ofAdd (1 : ZMod 6)) ^ n) := fun n ↦ by
            dsimp only [cToQ]
            rw [map_pow, map_pow, Monoid.Coprod.lift_apply_inr,
              _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd,
              show (1 : ZMod 3).val = 1 from rfl, pow_one, QuotientGroup.mk_pow]
          have hq : qToC (QuotientGroup.mk (sl2zOfTrue (Multiplicative.ofAdd b))) =
              Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3) ^ b.val) := by
            change sl2zToCoprod (sl2zOfTrue (Multiplicative.ofAdd b)) = _
            dsimp only [sl2zOfTrue]; erw [sl2zToCoprod_of_true]; rfl
          have hb : (Multiplicative.ofAdd (1 : ZMod 6)) ^ b.val = Multiplicative.ofAdd b := by
            fin_cases b <;> decide
          rw [hq, hpow, ← sl2zOfTrue.map_pow, hb]
        exact hright (Multiplicative.toAdd (g : Multiplicative (ZMod 6)))
    · have hq : qToC (QuotientGroup.mk (Monoid.PushoutI.base ψ d)) =
          sl2zToCoprod (Monoid.PushoutI.base ψ d) := rfl
      rw [hq, sl2zToCoprod_base, map_one]
      exact ((QuotientGroup.eq_one_iff (N := K) (Monoid.PushoutI.base ψ d)).mpr ⟨d, rfl⟩).symm
  constructor
  · intro hx
    have hq : qToC (QuotientGroup.mk x) = 1 := hx
    have hq2 := congrArg cToQ hq
    rw [hcToQ_qToC, map_one] at hq2
    exact (QuotientGroup.eq_one_iff (N := K) x).mp hq2
  · rintro ⟨c, rfl⟩
    exact sl2zToCoprod_base c

private theorem sl2zToPSL2R_comp_sl2zAmalgamHom :
    sl2zToPSL2R.comp sl2zAmalgamHom =
      psl2zToPSL2R.comp
        ((_root_.ModularGroup.psl2zCoprodEquiv :
            Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃*
              PSL(2, ℤ)).toMonoidHom.comp sl2zToCoprod) := by
  have : Nonempty segment.V := ⟨(false : segment.V)⟩
  refine Monoid.PushoutI.hom_ext_nonempty fun v ↦ MonoidHom.ext fun g ↦ ?_
  cases v
  · have hleft : ∀ a : ZMod 4,
        sl2zToPSL2R (sl2zAmalgamHom (sl2zOfFalse (Multiplicative.ofAdd a))) =
          psl2zToPSL2R (_root_.ModularGroup.psl2zCoprodEquiv
            (sl2zToCoprod (sl2zOfFalse (Multiplicative.ofAdd a)))) := by
      intro a
      dsimp only [sl2zOfFalse]
      erw [sl2zAmalgamHom_of_false, sl2zToCoprod_of_false]; rw [toAdd_ofAdd]
      have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
      rcases ha with rfl | rfl | rfl | rfl
      · simp only [ZMod.val_zero, pow_zero, map_one]
      · rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, pow_one,
          _root_.ModularGroup.psl2zCoprodEquiv_inl, toAdd_ofAdd,
          show (1 : ZMod 2).val = 1 from rfl, pow_one, psl2zToPSL2R_mk]
      · rw [show (2 : ZMod 4).val = 2 from rfl, TauCeti.ModularGroup.S_sq, sl2zToPSL2R_neg,
          map_one, show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 from by decide,
          map_one, map_one, map_one]
      · rw [show (3 : ZMod 4).val = 3 from rfl, pow_succ, TauCeti.ModularGroup.S_sq, neg_one_mul]
        have hneg := sl2zToPSL2R_neg (_root_.ModularGroup.S : SL(2, ℤ))
        change sl2zToPSL2R (-_root_.ModularGroup.S) = _
        rw [hneg, show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 3 = Multiplicative.ofAdd 1 from by
            decide, _root_.ModularGroup.psl2zCoprodEquiv_inl, toAdd_ofAdd,
          show (1 : ZMod 2).val = 1 from rfl, pow_one, psl2zToPSL2R_mk]
    exact hleft (Multiplicative.toAdd (g : Multiplicative (ZMod 4)))
  · have hright : ∀ b : ZMod 6,
        sl2zToPSL2R (sl2zAmalgamHom (sl2zOfTrue (Multiplicative.ofAdd b))) =
          psl2zToPSL2R (_root_.ModularGroup.psl2zCoprodEquiv
            (sl2zToCoprod (sl2zOfTrue (Multiplicative.ofAdd b)))) := by
      intro b
      dsimp only [sl2zOfTrue]
      erw [sl2zAmalgamHom_of_true, sl2zToCoprod_of_true]; rw [toAdd_ofAdd]
      have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by revert b; decide
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [ZMod.val_zero, pow_zero, map_one]
      · rw [show (1 : ZMod 6).val = 1 from rfl, pow_one, pow_one,
          _root_.ModularGroup.psl2zCoprodEquiv_inr, toAdd_ofAdd,
          show (1 : ZMod 3).val = 1 from rfl, pow_one]
        erw [psl2zToPSL2R_mk]
      · rw [show (2 : ZMod 6).val = 2 from rfl,
          show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 = Multiplicative.ofAdd 2 from by decide,
          _root_.ModularGroup.psl2zCoprodEquiv_inr, toAdd_ofAdd,
          show (2 : ZMod 3).val = 2 from rfl]
        erw [psl2zToPSL2R_mk]
      · rw [show (3 : ZMod 6).val = 3 from rfl, TauCeti.ModularGroup.T_mul_S_pow_three,
          sl2zToPSL2R_neg, map_one,
          show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 from by decide,
          map_one, map_one, map_one]
      · rw [show (4 : ZMod 6).val = 4 from rfl, show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one,
          TauCeti.ModularGroup.T_mul_S_pow_three, neg_one_mul, sl2zToPSL2R_neg,
          show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 4 = Multiplicative.ofAdd 1 from by decide,
          _root_.ModularGroup.psl2zCoprodEquiv_inr, toAdd_ofAdd,
          show (1 : ZMod 3).val = 1 from rfl, pow_one]
        erw [psl2zToPSL2R_mk]
      · rw [show (5 : ZMod 6).val = 5 from rfl, show (5 : ℕ) = 3 + 2 from rfl, pow_add,
          TauCeti.ModularGroup.T_mul_S_pow_three, neg_one_mul, sl2zToPSL2R_neg,
          show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 5 = Multiplicative.ofAdd 2 from by decide,
          _root_.ModularGroup.psl2zCoprodEquiv_inr, toAdd_ofAdd,
          show (2 : ZMod 3).val = 2 from rfl]
        erw [psl2zToPSL2R_mk]
    exact hright (Multiplicative.toAdd (g : Multiplicative (ZMod 6)))

private theorem sl2zAmalgamHom_injective : Function.Injective sl2zAmalgamHom := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : sl2zToPSL2R (sl2zAmalgamHom x) = 1 := by rw [hx, map_one]
  have h2 := DFunLike.congr_fun sl2zToPSL2R_comp_sl2zAmalgamHom x
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h2
  rw [h1, ← map_one psl2zToPSL2R, ← map_one _root_.ModularGroup.psl2zCoprodEquiv] at h2
  have hcop : sl2zToCoprod x = 1 :=
    _root_.ModularGroup.psl2zCoprodEquiv.injective (psl2zToPSL2R_injective h2.symm)
  obtain ⟨y, rfl⟩ := sl2zToCoprod_eq_one_iff.mp hcop
  obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases c
  · exact map_one _
  · exfalso
    rw [sl2zAmalgamHom_base] at hx
    have h00 : ((-1 : SL(2, ℤ)) ^ (1 : ℕ)) 0 0 = (1 : SL(2, ℤ)) 0 0 := by
      have h' : ((-1 : SL(2, ℤ)) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val) =
          1 := hx
      rw [toAdd_ofAdd, show (1 : ZMod 2).val = 1 from rfl] at h'
      exact congrArg (fun M : SL(2, ℤ) ↦ M 0 0) h'
    revert h00
    decide

/-- Canonical amalgamated-free-product isomorphism
`(ℤ/4ℤ) *_{ℤ/2ℤ} (ℤ/6ℤ) ≃* SL(2, ℤ)`. -/
noncomputable def sl2zAmalgamEquiv :
    Monoid.PushoutI
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective) ≃*
      SL(2, ℤ) :=
  MulEquiv.ofBijective sl2zAmalgamHom ⟨sl2zAmalgamHom_injective, sl2zAmalgamHom_surjective⟩

/-- Definitional unfolding of the forward homomorphism of `Group.sl2zAmalgamEquiv`. -/
theorem sl2zAmalgamEquiv_def :
    sl2zAmalgamEquiv.toMonoidHom =
      Monoid.PushoutI.lift
        (fun v : TauCeti.SerreGraph.segment.V ↦ match v with
          | false => _root_.ModularGroup.cyclicZModHom 4 _root_.ModularGroup.S
              (by ext i j; fin_cases i <;> fin_cases j <;>
                simp [_root_.ModularGroup.coe_S, pow_succ])
          | true => _root_.ModularGroup.cyclicZModHom 6
              (_root_.ModularGroup.T * _root_.ModularGroup.S)
              (by ext i j; fin_cases i <;> fin_cases j <;>
                simp [_root_.ModularGroup.coe_T, _root_.ModularGroup.coe_S, pow_succ]))
        (_root_.ModularGroup.cyclicZModHom 2 (-1 : SL(2, ℤ)) (by simp))
        (fun v ↦ MonoidHom.ext fun x ↦ by
          obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
          have hc : c = 0 ∨ c = 1 := by revert c; decide
          cases v <;> rcases hc with rfl | rfl
          · erw [segmentMaps_false]; simp only [ofAdd_zero, map_one]
          · erw [segmentMaps_false]
            change _root_.ModularGroup.cyclicZModHom 4 _ _
                (sl2zLeftMap (Multiplicative.ofAdd (1 : ZMod 2))) =
              _root_.ModularGroup.cyclicZModHom 2 _ _ (Multiplicative.ofAdd (1 : ZMod 2))
            rw [sl2zLeftMap_ofAdd_one, _root_.ModularGroup.cyclicZModHom_apply,
              _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd, toAdd_ofAdd,
              show (2 : ZMod 4).val = 2 from rfl, show (1 : ZMod 2).val = 1 from rfl]
            ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.ModularGroup.coe_S, sq]
          · erw [segmentMaps_true]; simp only [ofAdd_zero, map_one]
          · erw [segmentMaps_true]
            change _root_.ModularGroup.cyclicZModHom 6 _ _
                (sl2zRightMap (Multiplicative.ofAdd (1 : ZMod 2))) =
              _root_.ModularGroup.cyclicZModHom 2 _ _ (Multiplicative.ofAdd (1 : ZMod 2))
            rw [sl2zRightMap_ofAdd_one, _root_.ModularGroup.cyclicZModHom_apply,
              _root_.ModularGroup.cyclicZModHom_apply, toAdd_ofAdd, toAdd_ofAdd,
              show (3 : ZMod 6).val = 3 from rfl, show (1 : ZMod 2).val = 1 from rfl]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [_root_.ModularGroup.coe_T, _root_.ModularGroup.coe_S, pow_succ]) := by
  rfl

/-- Evaluation of `Group.sl2zAmalgamEquiv` on the `ℤ/4ℤ` factor. -/
@[simp] theorem sl2zAmalgamEquiv_of_false (a : Multiplicative (ZMod 4)) :
    sl2zAmalgamEquiv
        (Monoid.PushoutI.of
          (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          (false : TauCeti.SerreGraph.segment.V) a) =
      (_root_.ModularGroup.S : SL(2, ℤ)) ^ (Multiplicative.toAdd a).val :=
  sl2zAmalgamHom_of_false a

/-- Evaluation of `Group.sl2zAmalgamEquiv` on the `ℤ/6ℤ` factor. -/
@[simp] theorem sl2zAmalgamEquiv_of_true (b : Multiplicative (ZMod 6)) :
    sl2zAmalgamEquiv
        (Monoid.PushoutI.of
          (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          (true : TauCeti.SerreGraph.segment.V) b) =
      (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ^ (Multiplicative.toAdd b).val :=
  sl2zAmalgamHom_of_true b

/-- Evaluation of `Group.sl2zAmalgamEquiv.symm` on `S`. -/
@[simp] theorem sl2zAmalgamEquiv_symm_S :
    sl2zAmalgamEquiv.symm (_root_.ModularGroup.S : SL(2, ℤ)) =
      Monoid.PushoutI.of
        (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        (false : TauCeti.SerreGraph.segment.V) (Multiplicative.ofAdd (1 : ZMod 4)) :=
  (MulEquiv.symm_apply_eq sl2zAmalgamEquiv).mpr
    ((sl2zAmalgamEquiv_of_false (Multiplicative.ofAdd (1 : ZMod 4))).trans (by
      rw [toAdd_ofAdd, show (1 : ZMod 4).val = 1 from rfl, pow_one])).symm

/-- Evaluation of `Group.sl2zAmalgamEquiv.symm` on `T * S`. -/
@[simp] theorem sl2zAmalgamEquiv_symm_TS :
    sl2zAmalgamEquiv.symm (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) =
      Monoid.PushoutI.of
        (φ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        (true : TauCeti.SerreGraph.segment.V) (Multiplicative.ofAdd (1 : ZMod 6)) :=
  (MulEquiv.symm_apply_eq sl2zAmalgamEquiv).mpr
    ((sl2zAmalgamEquiv_of_true (Multiplicative.ofAdd (1 : ZMod 6))).trans (by
      rw [toAdd_ofAdd, show (1 : ZMod 6).val = 1 from rfl, pow_one])).symm

/-- Bass–Serre `(4, 6; 2)` tree of `SL(2, ℤ)` induced across `Group.sl2zAmalgamEquiv`. -/
noncomputable def sl2zAmalgamTree : TauCeti.GTree SL(2, ℤ) :=
  (Monoid.PushoutI.segmentBassSerreGTree sl2zLeftMap_injective sl2zRightMap_injective).mapGroupEquiv
    sl2zAmalgamEquiv

/-- Definitional unfolding of `Group.sl2zAmalgamTree`. -/
theorem sl2zAmalgamTree_def :
    sl2zAmalgamTree =
      (Monoid.PushoutI.segmentBassSerreGTree sl2zLeftMap_injective
        sl2zRightMap_injective).mapGroupEquiv sl2zAmalgamEquiv := by
  rfl

/-- Underlying Serre graph of `Group.sl2zAmalgamTree`. -/
@[simp] theorem sl2zAmalgamTree_toSerreGraph :
    sl2zAmalgamTree.toSerreGraph =
      (Monoid.PushoutI.segmentBassSerreGTree sl2zLeftMap_injective
        sl2zRightMap_injective).toSerreGraph := by
  rfl

private theorem sl2z_segmentMaps_injective :
    ∀ b : TauCeti.SerreGraph.segment.V,
      Function.Injective
        (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective b) :=
  fun b ↦ by
    cases b
    · rw [segmentMaps_false]; exact sl2zLeftMap_injective
    · rw [segmentMaps_true]; exact sl2zRightMap_injective

private theorem sl2zAmalgamTree_stabilizer_four_of_orbit (v : sl2zAmalgamTree.V)
    (γ : Monoid.PushoutI
      (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective))
    (hleft : γ • Monoid.PushoutI.segmentBassSerreLeftVertex
        sl2zLeftMap_injective sl2zRightMap_injective =
      (v : (Monoid.PushoutI.segmentBassSerreGTree
        sl2zLeftMap_injective sl2zRightMap_injective).V)) :
    Finite (MulAction.stabilizer SL(2, ℤ) v) ∧
      Nat.card (MulAction.stabilizer SL(2, ℤ) v) = 4 := by
  let T₀ := Monoid.PushoutI.segmentBassSerreGTree sl2zLeftMap_injective sl2zRightMap_injective
  have hstab : MulAction.stabilizer SL(2, ℤ) v =
      Subgroup.map sl2zAmalgamEquiv.toMonoidHom
        (Subgroup.map (MulAut.conj γ).toMonoidHom sl2zOfFalse.range) := by
    have h0 : @MulAction.stabilizer _ T₀.V _ T₀.instMulActionV v =
        Subgroup.map (MulAut.conj γ).toMonoidHom sl2zOfFalse.range := by
      rw [← hleft, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      erw [Monoid.PushoutI.stabilizer_segmentBassSerre_leftVertex]; rfl
    exact (TauCeti.GTree.stabilizer_mapGroupEquiv_vertex T₀ sl2zAmalgamEquiv v).trans
      (congrArg (Subgroup.map sl2zAmalgamEquiv.toMonoidHom) h0)
  let e : Multiplicative (ZMod 4) ≃ ↥(MulAction.stabilizer SL(2, ℤ) v) :=
    Equiv.ofBijective
      (fun a ↦ ⟨sl2zAmalgamEquiv ((MulAut.conj γ) (sl2zOfFalse a)),
        hstab ▸ ⟨(MulAut.conj γ) (sl2zOfFalse a), ⟨sl2zOfFalse a, ⟨a, rfl⟩, rfl⟩, rfl⟩⟩)
      ⟨fun _ _ h ↦ Monoid.PushoutI.of_injective sl2z_segmentMaps_injective (false : segment.V)
          ((MulAut.conj γ).injective (sl2zAmalgamEquiv.injective (Subtype.ext_iff.mp h))),
        fun ⟨_, hx⟩ ↦ by rw [hstab] at hx; rcases hx with ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩; exact ⟨a,
          rfl⟩⟩
  exact ⟨Finite.of_equiv _ e,
    (Nat.card_congr (e.symm.trans Multiplicative.toAdd)).trans (Nat.card_zmod 4)⟩

private theorem sl2zAmalgamTree_stabilizer_six_of_orbit (v : sl2zAmalgamTree.V)
    (γ : Monoid.PushoutI
      (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective))
    (hright : γ • Monoid.PushoutI.segmentBassSerreRightVertex
        sl2zLeftMap_injective sl2zRightMap_injective =
      (v : (Monoid.PushoutI.segmentBassSerreGTree
        sl2zLeftMap_injective sl2zRightMap_injective).V)) :
    Finite (MulAction.stabilizer SL(2, ℤ) v) ∧
      Nat.card (MulAction.stabilizer SL(2, ℤ) v) = 6 := by
  let T₀ := Monoid.PushoutI.segmentBassSerreGTree sl2zLeftMap_injective sl2zRightMap_injective
  have hstab : MulAction.stabilizer SL(2, ℤ) v =
      Subgroup.map sl2zAmalgamEquiv.toMonoidHom
        (Subgroup.map (MulAut.conj γ).toMonoidHom sl2zOfTrue.range) := by
    have h0 : @MulAction.stabilizer _ T₀.V _ T₀.instMulActionV v =
        Subgroup.map (MulAut.conj γ).toMonoidHom sl2zOfTrue.range := by
      rw [← hright, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      erw [Monoid.PushoutI.stabilizer_segmentBassSerre_rightVertex]; rfl
    exact (TauCeti.GTree.stabilizer_mapGroupEquiv_vertex T₀ sl2zAmalgamEquiv v).trans
      (congrArg (Subgroup.map sl2zAmalgamEquiv.toMonoidHom) h0)
  let e : Multiplicative (ZMod 6) ≃ ↥(MulAction.stabilizer SL(2, ℤ) v) :=
    Equiv.ofBijective
      (fun b ↦ ⟨sl2zAmalgamEquiv ((MulAut.conj γ) (sl2zOfTrue b)),
        hstab ▸ ⟨(MulAut.conj γ) (sl2zOfTrue b), ⟨sl2zOfTrue b, ⟨b, rfl⟩, rfl⟩, rfl⟩⟩)
      ⟨fun _ _ h ↦ Monoid.PushoutI.of_injective sl2z_segmentMaps_injective (true : segment.V)
          ((MulAut.conj γ).injective (sl2zAmalgamEquiv.injective (Subtype.ext_iff.mp h))),
        fun ⟨_, hx⟩ ↦ by rw [hstab] at hx; rcases hx with ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩; exact ⟨b,
          rfl⟩⟩
  exact ⟨Finite.of_equiv _ e,
    (Nat.card_congr (e.symm.trans Multiplicative.toAdd)).trans (Nat.card_zmod 6)⟩

/-- `Group.sl2zAmalgamTree` is a cyclic splitting and a cyclic JSJ tree of `SL(2, ℤ)` whose
vertex stabilizers are all finite of orders `4` and `6`, with both orders realized. -/
theorem isCyclicSplitting_sl2zAmalgamTree :
    sl2zAmalgamTree.IsCyclicSplitting ∅ ∧
      Group.IsCyclicJSJTree SL(2, ℤ) ∅ sl2zAmalgamTree ∧
      (∀ v : sl2zAmalgamTree.V,
        Finite (MulAction.stabilizer SL(2, ℤ) v) ∧
          (Nat.card (MulAction.stabilizer SL(2, ℤ) v) = 4 ∨
            Nat.card (MulAction.stabilizer SL(2, ℤ) v) = 6)) ∧
      (∃ v₄ : sl2zAmalgamTree.V, Nat.card (MulAction.stabilizer SL(2, ℤ) v₄) = 4) ∧
      (∃ v₆ : sl2zAmalgamTree.V, Nat.card (MulAction.stabilizer SL(2, ℤ) v₆) = 6) := by
  have hcyc : (Monoid.PushoutI.segmentBassSerreGTree sl2zLeftMap_injective
      sl2zRightMap_injective).IsCyclicSplitting ∅ :=
    Monoid.PushoutI.isCyclicSplitting_segmentBassSerreGTree sl2zLeftMap_injective
      sl2zRightMap_injective sl2zLeftMap_range_ne_top sl2zRightMap_range_ne_top (fun _ h ↦ h.elim)
  have hsp : sl2zAmalgamTree.IsCyclicSplitting ∅ := by
    simpa [sl2zAmalgamTree, Set.image_empty] using hcyc.mapGroupEquiv sl2zAmalgamEquiv
  have hstab_card : ∀ v : sl2zAmalgamTree.V,
      Finite (MulAction.stabilizer SL(2, ℤ) v) ∧
        (Nat.card (MulAction.stabilizer SL(2, ℤ) v) = 4 ∨
          Nat.card (MulAction.stabilizer SL(2, ℤ) v) = 6) := fun v ↦ by
    rcases Monoid.PushoutI.exists_smul_segmentBassSerre_vertex sl2zLeftMap_injective
        sl2zRightMap_injective v with ⟨γ, hleft⟩ | ⟨γ, hright⟩
    · have h4 := sl2zAmalgamTree_stabilizer_four_of_orbit v γ hleft; exact ⟨h4.1, Or.inl h4.2⟩
    · have h6 := sl2zAmalgamTree_stabilizer_six_of_orbit v γ hright; exact ⟨h6.1, Or.inr h6.2⟩
  let v₄ : sl2zAmalgamTree.V :=
    Monoid.PushoutI.segmentBassSerreLeftVertex sl2zLeftMap_injective sl2zRightMap_injective
  let v₆ : sl2zAmalgamTree.V :=
    Monoid.PushoutI.segmentBassSerreRightVertex sl2zLeftMap_injective sl2zRightMap_injective
  exact ⟨hsp, Group.IsCyclicJSJTree.of_forall_finite_stabilizer hsp (fun v ↦ (hstab_card v).1),
    hstab_card, ⟨v₄, (sl2zAmalgamTree_stabilizer_four_of_orbit v₄ 1 (one_smul _ _)).2⟩,
    ⟨v₆, (sl2zAmalgamTree_stabilizer_six_of_orbit v₆ 1 (one_smul _ _)).2⟩⟩

/-- Hyperbolic Anosov element `!![2, 1; 1, 1]` in `SL(2, ℤ)`. -/
def sl2zHyperbolicMatrix : SL(2, ℤ) :=
  ⟨!![2, 1; 1, 1], by decide⟩

/-- Definitional unfolding of `Group.sl2zHyperbolicMatrix`. -/
theorem sl2zHyperbolicMatrix_def :
    sl2zHyperbolicMatrix = (⟨!![2, 1; 1, 1], by decide⟩ : SL(2, ℤ)) := by
  rfl

private theorem sl2zHyperbolicMatrix_eq_prod :
    sl2zHyperbolicMatrix =
      (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) * _root_.ModularGroup.S *
        ((_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ^ 2) *
        _root_.ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2zHyperbolicMatrix, _root_.ModularGroup.coe_T, _root_.ModularGroup.coe_S, sq]

/-- On `Group.sl2zAmalgamTree`, torsion generators `S` and `T * S` are elliptic while
`Group.sl2zHyperbolicMatrix` is hyperbolic of exact translation length `4`. -/
theorem sl2zHyperbolic_translationLength :
    sl2zAmalgamTree.IsElliptic (_root_.ModularGroup.S : SL(2, ℤ)) ∧
      sl2zAmalgamTree.IsElliptic (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) ∧
      sl2zAmalgamTree.IsHyperbolic sl2zHyperbolicMatrix ∧
      sl2zAmalgamTree.translationLength sl2zHyperbolicMatrix = 4 := by
  let ψ := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective
  have hS_ell : sl2zAmalgamTree.IsElliptic (_root_.ModularGroup.S : SL(2, ℤ)) := by
    rw [sl2zAmalgamTree, TauCeti.GTree.mapGroupEquiv_isElliptic_iff, TauCeti.GTree.isElliptic_iff]
    refine ⟨Monoid.PushoutI.segmentBassSerreLeftVertex sl2zLeftMap_injective sl2zRightMap_injective,
      ?_⟩
    rw [sl2zAmalgamEquiv_symm_S]
    exact (MulAction.mem_stabilizer_iff).mp (by
      rw [Monoid.PushoutI.stabilizer_segmentBassSerre_leftVertex]; exact ⟨_, rfl⟩)
  have hTS_ell : sl2zAmalgamTree.IsElliptic
      (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) := by
    rw [sl2zAmalgamTree, TauCeti.GTree.mapGroupEquiv_isElliptic_iff, TauCeti.GTree.isElliptic_iff]
    refine ⟨Monoid.PushoutI.segmentBassSerreRightVertex sl2zLeftMap_injective
      sl2zRightMap_injective, ?_⟩
    rw [sl2zAmalgamEquiv_symm_TS]
    exact (MulAction.mem_stabilizer_iff).mp (by
      rw [Monoid.PushoutI.stabilizer_segmentBassSerre_rightVertex]; exact ⟨_, rfl⟩)
  have h1_4 : Multiplicative.ofAdd (1 : ZMod 4) ∉ sl2zLeftMap.range := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases c <;> exact absurd hx (by decide)
  have h1_6 : Multiplicative.ofAdd (1 : ZMod 6) ∉ sl2zRightMap.range := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases c <;> exact absurd hx (by decide)
  have h2_6 : Multiplicative.ofAdd (2 : ZMod 6) ∉ sl2zRightMap.range := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases c <;> exact absurd hx (by decide)
  have h4 := Monoid.PushoutI.isHyperbolic_four_step_segmentBassSerre sl2zLeftMap_injective
    sl2zRightMap_injective h1_4 h1_4 h1_6 h2_6
  let w :=
    Monoid.PushoutI.of (φ := ψ) (true : TauCeti.SerreGraph.segment.V)
        (Multiplicative.ofAdd (1 : ZMod 6)) *
      Monoid.PushoutI.of (φ := ψ) (false : TauCeti.SerreGraph.segment.V)
        (Multiplicative.ofAdd (1 : ZMod 4)) *
      Monoid.PushoutI.of (φ := ψ) (true : TauCeti.SerreGraph.segment.V)
        (Multiplicative.ofAdd (2 : ZMod 6)) *
      Monoid.PushoutI.of (φ := ψ) (false : TauCeti.SerreGraph.segment.V)
        (Multiplicative.ofAdd (1 : ZMod 4))
  have h2pow :
      (Monoid.PushoutI.of (φ := ψ) (true : TauCeti.SerreGraph.segment.V)
          (Multiplicative.ofAdd (1 : ZMod 6))) ^ 2 =
        Monoid.PushoutI.of (φ := ψ) (true : TauCeti.SerreGraph.segment.V)
          (Multiplicative.ofAdd (2 : ZMod 6)) :=
    (sl2zOfTrue.map_pow (Multiplicative.ofAdd (1 : ZMod 6)) 2).symm.trans
      (congrArg sl2zOfTrue
        (by decide : (Multiplicative.ofAdd (1 : ZMod 6)) ^ 2 = Multiplicative.ofAdd (2 : ZMod 6)))
  have hw_eq : sl2zAmalgamEquiv.symm sl2zHyperbolicMatrix = w := by
    rw [sl2zHyperbolicMatrix_eq_prod, map_mul, map_mul, map_mul, map_pow,
      sl2zAmalgamEquiv_symm_S, sl2zAmalgamEquiv_symm_TS, h2pow]
  have hhyp : sl2zAmalgamTree.IsHyperbolic sl2zHyperbolicMatrix := by
    rw [sl2zAmalgamTree, TauCeti.GTree.mapGroupEquiv_isHyperbolic_iff, hw_eq]
    exact h4.1
  have hlen : sl2zAmalgamTree.translationLength sl2zHyperbolicMatrix = 4 := by
    rw [sl2zAmalgamTree, TauCeti.GTree.mapGroupEquiv_translationLength, hw_eq]
    exact h4.2
  exact ⟨hS_ell, hTS_ell, hhyp, hlen⟩

/-- Canonical order-`4` twist parameter `1 ∈ ℤ/4ℤ` in the segment vertex centralizer at
`Monoid.PushoutI.segmentSpanningTree.orientDart false default`. -/
noncomputable def sl2zLeftTwistParam :
    Subgroup.centralizer
      (((segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective).α
          (Monoid.PushoutI.segmentSpanningTree.orientDart
            (false : TauCeti.SerreGraph.segment.V) default)).range :
        Set ((segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
          sl2zRightMap_injective).vertexGroup
          (TauCeti.SerreGraph.segment.src
            (Monoid.PushoutI.segmentSpanningTree.orientDart
              (false : TauCeti.SerreGraph.segment.V) default)))) :=
  let e : (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
      sl2zRightMap_injective).vertexGroup
      (TauCeti.SerreGraph.segment.src
        (Monoid.PushoutI.segmentSpanningTree.orientDart
          (false : TauCeti.SerreGraph.segment.V) default)) ≃* Multiplicative (ZMod 4) :=
    MulEquiv.cast (M := (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
      sl2zRightMap_injective).vertexGroup)
      (congrArg TauCeti.SerreGraph.segment.src
        (Monoid.PushoutI.segmentSpanningTree_orientDart_false default))
  ⟨e.symm (Multiplicative.ofAdd (1 : ZMod 4)), Subgroup.mem_centralizer_iff.mpr fun _ _ ↦
    e.injective ((e.map_mul _ _).trans ((mul_comm _ _).trans (e.map_mul _ _).symm))⟩

/-- Definitional unfolding of `Group.sl2zLeftTwistParam`. -/
theorem sl2zLeftTwistParam_def :
    sl2zLeftTwistParam =
      let e : (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
          sl2zRightMap_injective).vertexGroup
          (TauCeti.SerreGraph.segment.src
            (Monoid.PushoutI.segmentSpanningTree.orientDart
              (false : TauCeti.SerreGraph.segment.V) default)) ≃* Multiplicative (ZMod 4) :=
        MulEquiv.cast (M := (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
          sl2zRightMap_injective).vertexGroup)
          (congrArg TauCeti.SerreGraph.segment.src
            (Monoid.PushoutI.segmentSpanningTree_orientDart_false default))
      ⟨e.symm (Multiplicative.ofAdd (1 : ZMod 4)), Subgroup.mem_centralizer_iff.mpr fun _ _ ↦
        e.injective ((e.map_mul _ _).trans ((mul_comm _ _).trans (e.map_mul _ _).symm))⟩ := by
  rfl

/-- Underlying vertex-group element of `Group.sl2zLeftTwistParam`. -/
@[simp] theorem sl2zLeftTwistParam_coe :
    (sl2zLeftTwistParam :
      (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
        sl2zRightMap_injective).vertexGroup
        (TauCeti.SerreGraph.segment.src
          (Monoid.PushoutI.segmentSpanningTree.orientDart
            (false : TauCeti.SerreGraph.segment.V) default))) =
      (MulEquiv.cast (M := (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective
          sl2zRightMap_injective).vertexGroup)
          (congrArg TauCeti.SerreGraph.segment.src
            (Monoid.PushoutI.segmentSpanningTree_orientDart_false default)) :
        _ ≃* Multiplicative (ZMod 4)).symm (Multiplicative.ofAdd (1 : ZMod 4)) := by
  rfl

/-- `SL(2, ℤ)` has finite centralizer twist subgroups on the `(4, 6; 2)` segment, and the edge
Dehn twist associated to `Group.sl2zLeftTwistParam` is nontrivial of order `2` in `MulAut` while
mapping to `1` in `MulAut.OutAut`. -/
theorem sl2zInnerTwist_nontrivial_outer_one :
    Finite (centralizerTwistSubgroup
        (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V)) ∧
      Finite (centralizerOuterTwistSubgroup
        (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V)) ∧
      let τ := edgeDehnTwist
        (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
        Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V) default
        sl2zLeftTwistParam
      τ ≠ 1 ∧ τ ^ 2 = 1 ∧
        edgeOuterDehnTwistHom
          (segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
          Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V) default
          sl2zLeftTwistParam = 1 := by
  let 𝔸 := segment sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective
  have hfin_v : ∀ v : TauCeti.SerreGraph.segment.V, Finite (𝔸.vertexGroup v) := fun v ↦ by
    cases v
    · exact inferInstanceAs (Finite (Multiplicative (ZMod 4)))
    · exact inferInstanceAs (Finite (Multiplicative (ZMod 6)))
  have hfin_cent : ∀ g : TauCeti.SerreGraph.segment.GeomEdge,
      Finite (Subgroup.centralizer
        ((𝔸.α (Monoid.PushoutI.segmentSpanningTree.orientDart
          (false : TauCeti.SerreGraph.segment.V) g)).range :
          Set (𝔸.vertexGroup
            (TauCeti.SerreGraph.segment.src (Monoid.PushoutI.segmentSpanningTree.orientDart
              (false : TauCeti.SerreGraph.segment.V) g))))) := fun g ↦ by
    have : Finite (𝔸.vertexGroup
        (TauCeti.SerreGraph.segment.src (Monoid.PushoutI.segmentSpanningTree.orientDart
          (false : TauCeti.SerreGraph.segment.V) g))) := hfin_v _
    exact Subtype.finite
  have hfin := finite_centralizerTwistSubgroup 𝔸 Monoid.PushoutI.segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V) hfin_cent
  let G_bool : Bool → Type := fun
    | false => Multiplicative (ZMod 4)
    | true => Multiplicative (ZMod 6)
  let instG : ∀ b : Bool, Group (G_bool b)
    | false => inferInstance
    | true => inferInstance
  let φ : ∀ b : Bool, Multiplicative (ZMod 2) →* G_bool b
    | false => sl2zLeftMap
    | true => sl2zRightMap
  have hφ : ∀ b : Bool, Function.Injective (φ b)
    | false => sl2zLeftMap_injective
    | true => sl2zRightMap_injective
  let cast := Monoid.PushoutI.orientFalseCast φ hφ default
  let z' : Subgroup.centralizer (Set.range (φ false)) :=
    ⟨Multiplicative.ofAdd (1 : ZMod 4), Subgroup.mem_centralizer_iff.mpr fun y _ ↦ mul_comm _ _⟩
  have hz' : (z' : Multiplicative (ZMod 4)) = cast sl2zLeftTwistParam.1 := by
    dsimp only [cast]
    rw [sl2zLeftTwistParam_coe, Monoid.PushoutI.orientFalseCast_def]
    exact (MulEquiv.apply_symm_apply _ _).symm
  have hbridge := Monoid.PushoutI.leftDehnTwist_eq_mulAutCongr_edgeDehnTwist φ hφ default
    sl2zLeftTwistParam z' hz'
  let Φ := Monoid.PushoutI.segmentEquivBoolPushoutI φ hφ
  let τ := edgeDehnTwist 𝔸 Monoid.PushoutI.segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V) default sl2zLeftTwistParam
  let e_bool := Monoid.PushoutI.segmentPushoutIBoolEquiv φ hφ
  have hcomm_false :
      Monoid.PushoutI.leftDehnTwist φ z'⁻¹ ≠ (1 : MulAut (Monoid.PushoutI φ)) := by
    intro h1
    have happ := DFunLike.congr_fun h1
      (Monoid.PushoutI.of (φ := φ) true (Multiplicative.ofAdd (1 : ZMod 6)))
    rw [Monoid.PushoutI.leftDehnTwist_of_true, MulAut.one_apply] at happ
    let ψ_seg := segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective
    have happ_sl : sl2zAmalgamEquiv (e_bool.symm
          (Monoid.PushoutI.of (φ := φ) false (z'⁻¹ : Multiplicative (ZMod 4)) *
            Monoid.PushoutI.of (φ := φ) true (Multiplicative.ofAdd (1 : ZMod 6)) *
            (Monoid.PushoutI.of (φ := φ) false (z'⁻¹ : Multiplicative (ZMod 4)))⁻¹)) =
        sl2zAmalgamEquiv (e_bool.symm
          (Monoid.PushoutI.of (φ := φ) true (Multiplicative.ofAdd (1 : ZMod 6)))) :=
      congrArg (fun x ↦ sl2zAmalgamEquiv (e_bool.symm x)) happ
    have he_f : ∀ a, e_bool.symm (Monoid.PushoutI.of (φ := φ) false a) =
        Monoid.PushoutI.of (φ := ψ_seg) (false : TauCeti.SerreGraph.segment.V) a := fun a ↦
      (MulEquiv.symm_apply_eq e_bool).mpr
        (Monoid.PushoutI.segmentPushoutIBoolEquiv_of_false φ hφ a).symm
    have he_t : ∀ b, e_bool.symm (Monoid.PushoutI.of (φ := φ) true b) =
        Monoid.PushoutI.of (φ := ψ_seg) (true : TauCeti.SerreGraph.segment.V) b := fun b ↦
      (MulEquiv.symm_apply_eq e_bool).mpr
        (Monoid.PushoutI.segmentPushoutIBoolEquiv_of_true φ hφ b).symm
    simp only [map_mul, map_inv, he_f, he_t] at happ_sl
    erw [sl2zAmalgamEquiv_of_false, sl2zAmalgamEquiv_of_true] at happ_sl
    have hval1 : (Multiplicative.toAdd (z' : Multiplicative (ZMod 4))).val = 1 := rfl
    simp only [hval1,
      show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 6))).val = 1 from rfl,
      pow_one, inv_inv] at happ_sl
    have hdet : ((_root_.ModularGroup.S : SL(2, ℤ))⁻¹ *
          (_root_.ModularGroup.T * _root_.ModularGroup.S) *
          (_root_.ModularGroup.S : SL(2, ℤ)) : SL(2, ℤ)) 1 1 =
        (_root_.ModularGroup.T * _root_.ModularGroup.S : SL(2, ℤ)) 1 1 :=
      congrArg (fun M : SL(2, ℤ) ↦ M 1 1) happ_sl
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      _root_.ModularGroup.coe_T, _root_.ModularGroup.coe_S] at hdet
    revert hdet
    decide
  have hτ_ne : τ ≠ 1 := by
    intro h1
    apply hcomm_false
    rw [hbridge]
    have h1' : (TauCeti.GraphOfGroups.segment (φ false) (φ true) (hφ false)
        (hφ true)).edgeDehnTwist Monoid.PushoutI.segmentSpanningTree
        (false : TauCeti.SerreGraph.segment.V) default sl2zLeftTwistParam = 1 := h1
    rw [h1', map_one]
  let z'_inv : G_bool false := (z'⁻¹ : Subgroup.centralizer (Set.range (φ false))).1
  have hconj : Monoid.PushoutI.leftDehnTwist φ z'⁻¹ =
      MulAut.conj (Monoid.PushoutI.of (φ := φ) false z'_inv) := by
    ext y
    refine Monoid.PushoutI.induction_on (motive := fun x ↦
        Monoid.PushoutI.leftDehnTwist φ z'⁻¹ x =
          MulAut.conj (Monoid.PushoutI.of (φ := φ) false z'_inv) x)
      y (fun b a ↦ ?_) (fun c ↦ ?_) (fun u v hu hv ↦ by simp only [map_mul, hu, hv])
    · cases b
      · rw [Monoid.PushoutI.leftDehnTwist_of_false, MulAut.conj_apply, ← map_inv, ← map_mul,
          ← map_mul]
        dsimp only [G_bool] at a z'_inv ⊢
        rw [mul_comm z'_inv a, mul_assoc, mul_inv_cancel, mul_one]
      · rw [Monoid.PushoutI.leftDehnTwist_of_true, MulAut.conj_apply]
    · rw [Monoid.PushoutI.leftDehnTwist_base, MulAut.conj_apply,
        ← Monoid.PushoutI.of_apply_eq_base φ false c, ← map_inv, ← map_mul, ← map_mul]
      have hcomm : z'_inv * φ false c * z'_inv⁻¹ = φ false c := by
        dsimp only [G_bool] at z'_inv ⊢
        rw [mul_comm z'_inv (φ false c), mul_assoc, mul_inv_cancel, mul_one]
      rw [hcomm, Monoid.PushoutI.of_apply_eq_base]
  have hτ_sq : τ ^ 2 = 1 := by
    have hsq_left : Monoid.PushoutI.leftDehnTwist φ z'⁻¹ ^ 2 = 1 := by
      rw [hconj, ← map_pow, ← map_pow]
      have hpow2 : z'_inv ^ 2 = sl2zLeftMap (Multiplicative.ofAdd 1) := by
        change (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ^ 2 = Multiplicative.ofAdd 2
        decide
      have hcent : Monoid.PushoutI.of (φ := φ) false (sl2zLeftMap (Multiplicative.ofAdd 1)) ∈
          Subgroup.center (Monoid.PushoutI φ) := by
        change Monoid.PushoutI.of (φ := φ) false (φ false (Multiplicative.ofAdd 1)) ∈
          Subgroup.center (Monoid.PushoutI φ)
        rw [Monoid.PushoutI.of_apply_eq_base φ false (Multiplicative.ofAdd 1),
          Subgroup.mem_center_iff]
        intro u
        have h0 := Subgroup.mem_center_iff.mp
          (sl2zAmalgam_base_le_center ⟨Multiplicative.ofAdd (1 : ZMod 2), rfl⟩) (e_bool.symm u)
        have hbase : Monoid.PushoutI.segmentPushoutIBoolEquiv φ hφ
            (Monoid.PushoutI.base
              (segmentMaps sl2zLeftMap sl2zRightMap sl2zLeftMap_injective sl2zRightMap_injective)
              (Multiplicative.ofAdd (1 : ZMod 2))) =
            Monoid.PushoutI.base φ (Multiplicative.ofAdd (1 : ZMod 2)) :=
          Monoid.PushoutI.segmentPushoutIBoolEquiv_base φ hφ (Multiplicative.ofAdd 1)
        have h0' := congrArg (Monoid.PushoutI.segmentPushoutIBoolEquiv φ hφ) h0
        simpa only [map_mul, hbase,
          show Monoid.PushoutI.segmentPushoutIBoolEquiv φ hφ (e_bool.symm u) = u from
            e_bool.apply_symm_apply u] using h0'
      rw [hpow2]
      ext u
      rw [MulAut.conj_apply, ← Subgroup.mem_center_iff.mp hcent u, mul_inv_cancel_right,
        MulAut.one_apply]
    apply (MulAut.congr Φ).injective
    rw [map_pow, map_one]
    erw [← hbridge, hsq_left]
  have houter : edgeOuterDehnTwistHom 𝔸 Monoid.PushoutI.segmentSpanningTree
      (false : TauCeti.SerreGraph.segment.V) default sl2zLeftTwistParam = 1 := by
    erw [TauCeti.GraphOfGroups.edgeOuterDehnTwistHom_apply]
    rw [← QuotientGroup.mk'_apply
      (MulAut.innerAut (𝔸.π₁Tree Monoid.PushoutI.segmentSpanningTree.darts)) τ]
    have hτ_eq : τ = MulAut.conj (Φ.symm (Monoid.PushoutI.of (φ := φ) false z'_inv)) := by
      apply (MulAut.congr Φ).injective
      erw [← hbridge, hconj]
      ext y
      simp [MulAut.congr_apply, MulAut.conj_apply]
    rw [hτ_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', MulAut.mem_innerAut_iff]
    exact ⟨_, rfl⟩
  exact ⟨hfin.1, hfin.2, hτ_ne, hτ_sq, houter⟩

end Group

/-! ### Section 2: Free-by-Free Amalgam `F₂ *_{[a, b]} F₂` and Twist Subgroups -/

namespace Group

open TauCeti.SerreGraph TauCeti.GraphOfGroups

/-- Commutator `[a, b] = a * b * a⁻¹ * b⁻¹` in `FreeGroup (Fin 2)`. -/
def freeGroupComm : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- Definitional unfolding of `Group.freeGroupComm`. -/
theorem freeGroupComm_def :
    freeGroupComm =
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ := by
  rfl

/-- `Group.freeGroupComm ≠ 1` in `FreeGroup (Fin 2)`. -/
theorem freeGroupComm_ne_one : freeGroupComm ≠ 1 := by
  let ρ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  intro h1
  have h0 : ρ freeGroupComm 0 = ρ 1 0 := congrArg (fun f ↦ ρ f 0) h1
  have hval : ρ freeGroupComm 0 = 2 := by
    simp only [freeGroupComm, map_mul, map_inv, ρ, FreeGroup.lift_apply_of, Fin.isValue,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply]
    decide
  rw [hval, map_one, Equiv.Perm.one_apply] at h0
  exact absurd h0 (by decide)

/-- `Group.freeGroupComm` has infinite order in `FreeGroup (Fin 2)`. -/
theorem not_isOfFinOrder_freeGroupComm : ¬ IsOfFinOrder freeGroupComm := by
  intro hfin
  have hell := (TauCeti.GTree.translationLength_eq_zero_iff).mpr
    (TauCeti.GTree.isElliptic_of_isOfFinOrder (T := TauCeti.GTree.cayley (Fin 2)) hfin)
  have hhyp := (TauCeti.GTree.translationLength_pos_iff).mpr
    (TauCeti.GTree.cayley_isHyperbolic_iff.mpr freeGroupComm_ne_one)
  omega

/-- Infinite-cyclic embedding `ℤ ↪ F₂` sending `n ↦ [a, b]^n`. -/
def freeGroupAmalgamBaseMap : Multiplicative ℤ →* FreeGroup (Fin 2) where
  toFun n := freeGroupComm ^ (Multiplicative.toAdd n)
  map_one' := zpow_zero freeGroupComm
  map_mul' m n := zpow_add freeGroupComm (Multiplicative.toAdd m) (Multiplicative.toAdd n)

/-- Definitional unfolding of `Group.freeGroupAmalgamBaseMap`. -/
theorem freeGroupAmalgamBaseMap_def :
    (freeGroupAmalgamBaseMap : Multiplicative ℤ → FreeGroup (Fin 2)) =
      fun n ↦ freeGroupComm ^ (Multiplicative.toAdd n) := by
  rfl

/-- Evaluation of `Group.freeGroupAmalgamBaseMap`. -/
@[simp] theorem freeGroupAmalgamBaseMap_apply (n : Multiplicative ℤ) :
    freeGroupAmalgamBaseMap n = freeGroupComm ^ (Multiplicative.toAdd n) := by
  rfl

/-- Injectivity of `Group.freeGroupAmalgamBaseMap`. -/
theorem freeGroupAmalgamBaseMap_injective : Function.Injective freeGroupAmalgamBaseMap := by
  have hn0 : ∀ x, freeGroupAmalgamBaseMap x = 1 → x = 1 := by
    intro x hn
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
    change freeGroupComm ^ n = 1 at hn
    have h0 : n = 0 := by
      by_contra hne
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
      have hpow : freeGroupComm ^ n.natAbs = 1 := by
        rcases Int.natAbs_eq n with h | h
        · rw [h, zpow_natCast] at hn; exact hn
        · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hn; exact hn
      exact not_isOfFinOrder_freeGroupComm
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨n.natAbs, hpos, hpow⟩)
    rw [h0, ofAdd_zero]
  exact (injective_iff_map_eq_one _).mpr hn0

private theorem freeGroup_conj_of_zero_notMem_range (d : FreeGroup (Fin 2)) :
    d * FreeGroup.of 0 * d⁻¹ ∉ freeGroupAmalgamBaseMap.range := by
  let ab : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
    FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Pi.single i 1)
  have hab_comm : ab freeGroupComm = 1 := by
    simp only [freeGroupComm, map_mul, map_inv]
    rw [mul_comm (ab (FreeGroup.of 0)) (ab (FreeGroup.of 1))]
    group
  rintro ⟨x, hn⟩
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
  have h1 : ab (freeGroupAmalgamBaseMap (Multiplicative.ofAdd n)) =
      ab (d * FreeGroup.of 0 * d⁻¹) := congrArg ab hn
  have hl : ab (freeGroupAmalgamBaseMap (Multiplicative.ofAdd n)) = 1 := by
    change ab (freeGroupComm ^ n) = 1
    rw [map_zpow, hab_comm, one_zpow]
  have hr : ab (d * FreeGroup.of 0 * d⁻¹) = ab (FreeGroup.of 0) := by
    simp only [map_mul, map_inv]
    rw [mul_comm (ab d) (ab (FreeGroup.of 0)), mul_assoc, mul_inv_cancel, mul_one]
  rw [hl, hr] at h1
  have h0 : (Multiplicative.ofAdd (0 : Fin 2 → ℤ) : Multiplicative (Fin 2 → ℤ)) =
      Multiplicative.ofAdd (Pi.single (0 : Fin 2) (1 : ℤ)) := by
    simpa [ab] using h1
  have h00 : (0 : ℤ) = 1 :=
    congrArg (fun x : Multiplicative (Fin 2 → ℤ) ↦ Multiplicative.toAdd x 0) h0
  omega

/-- The amalgamated free product `F₂ *_{[a, b]} F₂` over `ℤ`. -/
abbrev freeGroupAmalgamSplit :=
  Monoid.PushoutI (fun _ : Bool ↦ freeGroupAmalgamBaseMap)

/-- The Bass–Serre tree of `F₂ *_{[a, b]} F₂` is a cyclic splitting over `ℤ`. -/
theorem isCyclicSplitting_freeGroupAmalgamSplit :
    (Monoid.PushoutI.segmentBassSerreGTree
      freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective).IsCyclicSplitting ∅ :=
  Monoid.PushoutI.isCyclicSplitting_segmentBassSerreGTree freeGroupAmalgamBaseMap_injective
    freeGroupAmalgamBaseMap_injective
    (fun h ↦ freeGroup_conj_of_zero_notMem_range 1 (by
      have hmem : FreeGroup.of (0 : Fin 2) ∈ freeGroupAmalgamBaseMap.range := by rw [h]; trivial
      simpa only [one_mul, inv_one, mul_one] using hmem))
    (fun h ↦ freeGroup_conj_of_zero_notMem_range 1 (by
      have hmem : FreeGroup.of (0 : Fin 2) ∈ freeGroupAmalgamBaseMap.range := by rw [h]; trivial
      simpa only [one_mul, inv_one, mul_one] using hmem))
    (fun _ h ↦ h.elim)

/-- The commutator `[a, b]` viewed inside the right-factor edge centralizer
`Subgroup.centralizer (Set.range ((fun _ : Bool ↦ freeGroupAmalgamBaseMap) true))`. -/
def freeGroupCommTwistParam :
    Subgroup.centralizer (Set.range ((fun _ : Bool ↦ freeGroupAmalgamBaseMap) true)) :=
  ⟨freeGroupComm, Subgroup.mem_centralizer_iff.mpr (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
    change freeGroupComm ^ n * freeGroupComm = freeGroupComm * freeGroupComm ^ n
    exact Commute.zpow_self freeGroupComm n)⟩

/-- Definitional unfolding of `Group.freeGroupCommTwistParam`. -/
theorem freeGroupCommTwistParam_def :
    freeGroupCommTwistParam =
      ⟨freeGroupComm, Subgroup.mem_centralizer_iff.mpr (by
        rintro _ ⟨x, rfl⟩
        obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
        change freeGroupComm ^ n * freeGroupComm = freeGroupComm * freeGroupComm ^ n
        exact Commute.zpow_self freeGroupComm n)⟩ := by
  rfl

/-- Underlying element of `FreeGroup (Fin 2)` for `Group.freeGroupCommTwistParam`. -/
@[simp] theorem freeGroupCommTwistParam_coe :
    (freeGroupCommTwistParam : FreeGroup (Fin 2)) = freeGroupComm := by
  rfl

/-- In `F₂ *_{[a, b]} F₂`, `[.inl (FreeGroup.of 0), .inr (FreeGroup.of 0)]` is pinch-free and
evaluates to a nontrivial element outside both `F₂` factors. -/
theorem freeGroupAmalgam_reduced_word_witness :
    let w : List (FreeGroup (Fin 2) ⊕ FreeGroup (Fin 2)) :=
      [.inl (FreeGroup.of 0), .inr (FreeGroup.of 0)]
    let jL := Monoid.PushoutI.of (φ := fun _ : Bool ↦ freeGroupAmalgamBaseMap) false
    let jR := Monoid.PushoutI.of (φ := fun _ : Bool ↦ freeGroupAmalgamBaseMap) true
    ¬ Monoid.PushoutI.HasAmalgamPinch freeGroupAmalgamBaseMap freeGroupAmalgamBaseMap w ∧
      Monoid.PushoutI.evalAmalgam jL jR w ∉ jL.range ∧
      Monoid.PushoutI.evalAmalgam jL jR w ∉ jR.range ∧
      Monoid.PushoutI.evalAmalgam jL jR w ≠ 1 := by
  intro w jL jR
  have ha0 : FreeGroup.of (0 : Fin 2) ∉ freeGroupAmalgamBaseMap.range := by
    simpa only [one_mul, inv_one, mul_one] using freeGroup_conj_of_zero_notMem_range 1
  have hnp : ¬ Monoid.PushoutI.HasAmalgamPinch freeGroupAmalgamBaseMap
      freeGroupAmalgamBaseMap w := by
    simp only [w, Monoid.PushoutI.hasAmalgamPinch_cons_cons,
      Monoid.PushoutI.hasAmalgamPinch_singleton, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.true_eq_false, Sum.elim_inl, Sum.elim_inr, false_or, or_false, not_or]
    exact ⟨ha0, ha0⟩
  have hnot := Monoid.PushoutI.evalAmalgam_notMem_range_of (φ := fun _ : Bool ↦
    freeGroupAmalgamBaseMap) (fun _ ↦ freeGroupAmalgamBaseMap_injective) (by simp [w]) hnp
  exact ⟨hnp, hnot.1, hnot.2, fun h1 ↦ hnot.1 (h1 ▸ jL.range.one_mem)⟩

/-- Hyperbolic element `of false a * of true a` in `F₂ *_{[a, b]} F₂` with exact translation length
`2`, infinite-order outer Dehn twist at `Group.freeGroupCommTwistParam`, and virtually abelian
centralizer twist subgroups. -/
theorem freeGroupAmalgam_hyperbolic_and_twists :
    let ψ := segmentMaps freeGroupAmalgamBaseMap freeGroupAmalgamBaseMap
      freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective
    let T := Monoid.PushoutI.segmentBassSerreGTree
      freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective
    let g := Monoid.PushoutI.of (φ := ψ) (false : TauCeti.SerreGraph.segment.V) (FreeGroup.of 0) *
      Monoid.PushoutI.of (φ := ψ) (true : TauCeti.SerreGraph.segment.V) (FreeGroup.of 0)
    T.IsHyperbolic g ∧ T.translationLength g = 2 ∧
      ¬ IsOfFinOrder
        (QuotientGroup.mk' (MulAut.innerAut freeGroupAmalgamSplit)
          (Monoid.PushoutI.dehnTwist (fun _ : Bool ↦ freeGroupAmalgamBaseMap)
            freeGroupCommTwistParam)) ∧
      Group.IsVirtuallyAbelian
        (centralizerTwistSubgroup
          (segment freeGroupAmalgamBaseMap freeGroupAmalgamBaseMap
            freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective)
          Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V)) ∧
      Group.IsVirtuallyAbelian
        (centralizerOuterTwistSubgroup
          (segment freeGroupAmalgamBaseMap freeGroupAmalgamBaseMap
            freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective)
          Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V)) := by
  intro ψ T g
  have ha0 : FreeGroup.of (0 : Fin 2) ∉ freeGroupAmalgamBaseMap.range := by
    simpa only [one_mul, inv_one, mul_one] using freeGroup_conj_of_zero_notMem_range 1
  have h2 := Monoid.PushoutI.isHyperbolic_two_step_segmentBassSerre
    freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective ha0 ha0
  have hne : freeGroupAmalgamBaseMap.range ≠ ⊤ := fun htop ↦ ha0 (by rw [htop]; trivial)
  have hZ : Subgroup.center (FreeGroup (Fin 2)) = ⊥ := FreeGroup.center_eq_bot_of_nontrivial
  have hinf := Monoid.PushoutI.not_isOfFinOrder_mk'_dehnTwist_of_not_isOfFinOrder
    (φ := fun _ : Bool ↦ freeGroupAmalgamBaseMap) (fun _ ↦ freeGroupAmalgamBaseMap_injective)
    hne hZ hZ freeGroupCommTwistParam not_isOfFinOrder_freeGroupComm
  let 𝔸 := segment freeGroupAmalgamBaseMap freeGroupAmalgamBaseMap
    freeGroupAmalgamBaseMap_injective freeGroupAmalgamBaseMap_injective
  have hva : ∀ e₀ : TauCeti.SerreGraph.segment.GeomEdge, Group.IsVirtuallyAbelian
      (Subgroup.centralizer
        ((𝔸.α (Monoid.PushoutI.segmentSpanningTree.orientDart
          (false : TauCeti.SerreGraph.segment.V) e₀)).range :
          Set (𝔸.vertexGroup
            (TauCeti.SerreGraph.segment.src (Monoid.PushoutI.segmentSpanningTree.orientDart
              (false : TauCeti.SerreGraph.segment.V) e₀))))) := fun e₀ ↦ by
    have hcomm_cent := IsFreeGroup.isMulCommutative_centralizer freeGroupComm_ne_one
    have hgen : freeGroupAmalgamBaseMap (Multiplicative.ofAdd (1 : ℤ)) = freeGroupComm := by
      rw [freeGroupAmalgamBaseMap_apply, toAdd_ofAdd, zpow_one]
    have hs := Monoid.PushoutI.segmentSpanningTree_orientDart_false e₀
    generalize Monoid.PushoutI.segmentSpanningTree.orientDart
      (false : TauCeti.SerreGraph.segment.V) e₀ = d at hs
    subst hs
    have hmem : ∀ {x : 𝔸.vertexGroup (TauCeti.SerreGraph.segment.src
        (false : TauCeti.SerreGraph.segment.E))}, x ∈ Subgroup.centralizer
        ((𝔸.α (false : TauCeti.SerreGraph.segment.E)).range :
          Set (𝔸.vertexGroup (TauCeti.SerreGraph.segment.src
            (false : TauCeti.SerreGraph.segment.E)))) →
        (x : FreeGroup (Fin 2)) ∈
          Subgroup.centralizer ({freeGroupComm} : Set (FreeGroup (Fin 2))) :=
      fun hx _ hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hx freeGroupComm
        ⟨Multiplicative.ofAdd (1 : ℤ), by
          dsimp only [𝔸]; erw [TauCeti.GraphOfGroups.segment_α_false]; exact hgen⟩
    exact ⟨⊤, ⟨⟨fun x y ↦ Subtype.ext (Subtype.ext (congrArg
      (fun a : Subgroup.centralizer ({freeGroupComm} : Set (FreeGroup (Fin 2))) ↦ a.1)
      (hcomm_cent.is_comm.comm ⟨x.1.1, hmem x.1.2⟩ ⟨y.1.1, hmem y.1.2⟩)))⟩⟩, inferInstance⟩
  have htw := isVirtuallyAbelian_centralizerTwistSubgroup 𝔸
    Monoid.PushoutI.segmentSpanningTree (false : TauCeti.SerreGraph.segment.V) hva
  exact ⟨h2.1, h2.2, hinf, htw.1, htw.2⟩

end Group
