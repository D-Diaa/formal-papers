/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Analysis.Complex.ClosedAnnulus

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Radial.Extension

/-!
# Planar Jordan Annulus Straightening and Concentric Collar Gluing

This module proves that the closure of the planar Jordan annulus between any two strictly nested
planar Jordan curves $C_1, C_2 \subseteq \mathbb{C}$ ($C_1 \subseteq \mathrm{Int}(C_2)$) is
homeomorphic to any round closed annulus $\{z \in \mathbb{C} \mid r_1 \le \lVert z \rVert \le r_2\}$
($0 < r_1 < r_2$), carrying $C_1$ onto the inner circle of radius $r_1$ and $C_2$ onto the outer
circle of radius $r_2$. Combining this straightening theorem with radial boundary-matching gluing
along shared Jordan curves yields a general boundary-gluing theorem for nested annuli and an
induction for arbitrary finite sequences of strictly nested planar Jordan curves mapped onto
concentric circles of arbitrary strictly increasing positive radii.

The proof proceeds under standard Lean axioms using the Schoenflies theorem, the radial extension
of sphere homeomorphisms, and two applications of the planar crosscut domain-splitting theorem along
disjoint horizontal straight-line crosscuts from $C_1$ to $S(0, 2)$.

## Main declarations

- `PaperLib.Topology.JordanCurve.exists_homeomorph_filledHull_of_boundary_homeomorph`: any
  homeomorphism between two planar Jordan curves extends to a homeomorphism between their filled
  hulls.
- `PaperLib.Topology.JordanCurve.exists_homeomorph_closure_jordanAnnulus_closedAnnulus`: planar
  Jordan annulus straightening onto `Complex.closedAnnulus r₁ r₂`.
- `PaperLib.Topology.JordanCurve.exists_homeomorph_closure_jordanAnnulus_glue`: boundary-matching
  gluing of two nested planar Jordan annuli along a shared middle Jordan curve.
- `PaperLib.Topology.JordanCurve.exists_homeomorph_nested_jordanCurves_closedAnnulus`: straightening
  for any finite sequence of strictly nested planar Jordan curves onto concentric circles of
  strictly increasing positive radii.
- `PaperLib.Topology.JordanCurve.exists_homeomorph_collar_closedAnnulus`: four-curve collar
  straightening for strictly nested planar Jordan curves onto concentric circles of radii
  `r₀ < r₁ < r₂ < r₃`.
-/

noncomputable section

namespace PaperLib.Topology.JordanCurve

open Bornology Function Metric Set _root_.Topology
open scoped unitInterval

/-! ### Compact-Hausdorff gluing, path concatenation, and Jordan-curve splitting -/

section GluingAndPaths

private lemma exists_homeomorph_union_of_agree
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {A B : Set X} {C D : Set Y}
    (hA : IsCompact A) (hB : IsCompact B) (e₁ : A ≃ₜ C) (e₂ : B ≃ₜ D)
    (hagree : ∀ x (hxA : x ∈ A) (hxB : x ∈ B), (e₁ ⟨x, hxA⟩ : Y) = (e₂ ⟨x, hxB⟩ : Y))
    (hinter : ∀ x (hxA : x ∈ A), (e₁ ⟨x, hxA⟩ : Y) ∈ D → x ∈ B) :
    ∃ e : ↥(A ∪ B) ≃ₜ ↥(C ∪ D),
      (∀ x (hx : x ∈ A), (e ⟨x, Or.inl hx⟩ : Y) = e₁ ⟨x, hx⟩) ∧
      (∀ x (hx : x ∈ B), (e ⟨x, Or.inr hx⟩ : Y) = e₂ ⟨x, hx⟩) := by
  classical
  have : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.mp (hA.union hB)
  let f : ↥(A ∪ B) → ↥(C ∪ D) := fun x ↦
    if hx : (x : X) ∈ A then ⟨e₁ ⟨x, hx⟩, Or.inl (e₁ ⟨x, hx⟩).2⟩
    else ⟨e₂ ⟨x, x.2.resolve_left hx⟩, Or.inr (e₂ ⟨x, x.2.resolve_left hx⟩).2⟩
  have hfA (x : ↥(A ∪ B)) (hx : (x : X) ∈ A) : (f x : Y) = e₁ ⟨x, hx⟩ := by simp [f, hx]
  have hfB (x : ↥(A ∪ B)) (hx : (x : X) ∈ B) : (f x : Y) = e₂ ⟨x, hx⟩ := by
    by_cases hxA : (x : X) ∈ A
    · simp [f, hxA, hagree x hxA hx]
    · simp [f, hxA]
  have injB {x y : ↥(A ∪ B)} (hx : (x : X) ∈ B) (hy : (y : X) ∈ B)
      (h : (e₂ ⟨x, hx⟩ : Y) = e₂ ⟨y, hy⟩) : x = y :=
    Subtype.ext (congrArg (Subtype.val : B → X) (e₂.injective (Subtype.ext h)))
  have hbij : Bijective f := ⟨fun x y hxy ↦ by
    have hval : (f x : Y) = (f y : Y) := congrArg Subtype.val hxy
    by_cases hxA : (x : X) ∈ A <;> by_cases hyA : (y : X) ∈ A
    · rw [hfA x hxA, hfA y hyA] at hval
      exact Subtype.ext (congrArg (Subtype.val : A → X) (e₁.injective (Subtype.ext hval)))
    · have hyB := y.2.resolve_left hyA; rw [hfA x hxA, hfB y hyB] at hval
      have hxB := hinter x hxA (hval ▸ (e₂ ⟨y, hyB⟩).2)
      exact injB hxB hyB ((hagree x hxA hxB).symm.trans hval)
    · have hxB := x.2.resolve_left hxA; rw [hfB x hxB, hfA y hyA] at hval
      have hyB := hinter y hyA (hval.symm ▸ (e₂ ⟨x, hxB⟩).2)
      exact injB hxB hyB (hval.trans (hagree y hyA hyB))
    · have hxB := x.2.resolve_left hxA; have hyB := y.2.resolve_left hyA
      rw [hfB x hxB, hfB y hyB] at hval; exact injB hxB hyB hval,
    fun y ↦ y.2.elim
      (fun hyC ↦ ⟨⟨e₁.symm ⟨y, hyC⟩, Or.inl (e₁.symm ⟨y, hyC⟩).2⟩, Subtype.ext <| by
        rw [hfA _ (e₁.symm ⟨y, hyC⟩).2]; exact congrArg Subtype.val (e₁.apply_symm_apply _)⟩)
      (fun hyD ↦ ⟨⟨e₂.symm ⟨y, hyD⟩, Or.inr (e₂.symm ⟨y, hyD⟩).2⟩, Subtype.ext <| by
        rw [hfB _ (e₂.symm ⟨y, hyD⟩).2]; exact congrArg Subtype.val (e₂.apply_symm_apply _)⟩)⟩
  have hcont : Continuous f := by
    let SA : Set ↥(A ∪ B) := ((↑) : ↥(A ∪ B) → X) ⁻¹' A
    let SB : Set ↥(A ∪ B) := ((↑) : ↥(A ∪ B) → X) ⁻¹' B
    have hcov : SA ∪ SB = univ := by ext ⟨x, hx⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hA.isClosed.preimage continuous_subtype_val) (hB.isClosed.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict, show SA.domRestrict f =
          fun x : SA ↦ ⟨e₁ ⟨x.1.1, x.2⟩, Or.inl (e₁ ⟨x.1.1, x.2⟩).2⟩ by ext x; exact hfA x.1 x.2]
      exact (continuous_subtype_val.comp (e₁.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _))).subtype_mk _
    · rw [continuousOn_iff_continuous_domRestrict, show SB.domRestrict f =
          fun x : SB ↦ ⟨e₂ ⟨x.1.1, x.2⟩, Or.inr (e₂ ⟨x.1.1, x.2⟩).2⟩ by ext x; exact hfB x.1 x.2]
      exact (continuous_subtype_val.comp (e₂.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _))).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont,
    fun x hx ↦ hfA ⟨x, Or.inl hx⟩ hx, fun x hx ↦ hfB ⟨x, Or.inr hx⟩ hx⟩

private lemma injective_trans_of_inter_eq_singleton {X : Type*} [TopologicalSpace X]
    {a b c : X} {γ₁ : Path a b} {γ₂ : Path b c}
    (h₁ : Injective γ₁) (h₂ : Injective γ₂) (hmeet : range γ₁ ∩ range γ₂ = {b}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · exact Subtype.ext (by linarith [congrArg Subtype.val (h₁ hst)])
  · have hm : γ₁ ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ ∈ ({b} : Set X) :=
      hmeet ▸ ⟨mem_range_self _, hst ▸ mem_range_self _⟩
    have h2 : (2 * (t : ℝ) - 1 : ℝ) = 0 :=
      congrArg Subtype.val (h₂ (hst.symm.trans (hm.trans γ₂.source.symm)))
    exact (ht (by linarith)).elim
  · have hm : γ₁ ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ ∈ ({b} : Set X) :=
      hmeet ▸ ⟨mem_range_self _, hst.symm ▸ mem_range_self _⟩
    have h2 : (2 * (s : ℝ) - 1 : ℝ) = 0 :=
      congrArg Subtype.val (h₂ (hst.trans (hm.trans γ₂.source.symm)))
    exact (hs (by linarith)).elim
  · exact Subtype.ext (by linarith [congrArg Subtype.val (h₂ hst)])

private lemma exists_pair_paths_of_isJordanCurve {C : Set ℂ} (hC : TauCeti.IsJordanCurve C)
    {p q : ℂ} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ (γ₁ γ₂ : Path p q), Injective γ₁ ∧ Injective γ₂ ∧
      range γ₁ ∪ range γ₂ = C ∧ range γ₁ ∩ range γ₂ = {p, q} := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  let u : Circle := e ⟨p, hp⟩; let v : Circle := e ⟨q, hq⟩
  have huv : u ≠ v := fun h ↦ hpq (congrArg Subtype.val (e.injective h))
  have hgi := TauCeti.jordanParam_injective e
  have hgu : TauCeti.jordanParam e u = p := TauCeti.jordanParam_apply_apply e hp
  have hgv : TauCeti.jordanParam e v = q := TauCeti.jordanParam_apply_apply e hq
  let γ₁ : Path p q := ((Circle.path u v).map (TauCeti.continuous_jordanParam e)).cast
    hgu.symm hgv.symm
  let γ₂ : Path p q := ((Circle.path v u).symm.map (TauCeti.continuous_jordanParam e)).cast
    hgu.symm hgv.symm
  have hr₁ : range γ₁ = TauCeti.jordanParam e '' range (Circle.path u v) := by
    change range (TauCeti.jordanParam e ∘ Circle.path u v) = _; rw [range_comp]
  have hr₂ : range γ₂ = TauCeti.jordanParam e '' range (Circle.path v u) := by
    change range (TauCeti.jordanParam e ∘ (Circle.path v u).symm) = _
    rw [range_comp, Path.symm_range]
  refine ⟨γ₁, γ₂, hgi.comp (Circle.path_injective_of_ne huv),
    hgi.comp ((Path.injective_symm_iff _).mpr (Circle.path_injective_of_ne huv.symm)), ?_, ?_⟩
  · rw [hr₁, hr₂, ← image_union, Circle.range_path_union_range_path huv, image_univ,
      TauCeti.range_jordanParam]
  · rw [hr₁, hr₂, ← image_inter hgi, Circle.range_path_inter_range_path huv, image_pair, hgu, hgv]

private lemma quad_union_inter_union {A B C D : Set ℂ} {p q : ℂ}
    (hAC : A ∩ C = {p}) (hBD : B ∩ D = {q}) (hAD : Disjoint A D) (hBC : Disjoint B C) :
    (A ∪ B) ∩ (C ∪ D) = {p, q} := by
  have hp : p ∈ A ∩ C := hAC ▸ mem_singleton p
  have hq : q ∈ B ∩ D := hBD ▸ mem_singleton q
  ext z; constructor
  · rintro ⟨hA | hB, hC | hD⟩
    · exact Or.inl (by have hm : z ∈ A ∩ C := ⟨hA, hC⟩; rwa [hAC, mem_singleton_iff] at hm)
    · exact (disjoint_left.mp hAD hA hD).elim
    · exact (disjoint_left.mp hBC hB hC).elim
    · exact Or.inr (by have hm : z ∈ B ∩ D := ⟨hB, hD⟩; rwa [hBD, mem_singleton_iff] at hm)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl hp.1, Or.inl hp.2⟩
    · exact ⟨Or.inr hq.1, Or.inr hq.2⟩

private lemma exists_homeomorph_two_arcs
    {a b c a' b' c' : ℂ} {u₁ : Path a b} {v₁ : Path b c} {u₂ : Path a' b'} {v₂ : Path b' c'}
    (hu₁ : Injective u₁) (hv₁ : Injective v₁) (hu₂ : Injective u₂) (hv₂ : Injective v₂)
    (hm₁ : range u₁ ∩ range v₁ = {b}) (hm₂ : range u₂ ∩ range v₂ = {b'}) :
    ∃ e : ↥(range u₁ ∪ range v₁) ≃ₜ ↥(range u₂ ∪ range v₂),
      (∀ t : I, (e ⟨u₁ t, Or.inl (mem_range_self t)⟩ : ℂ) = u₂ t) ∧
      (∀ t : I, (e ⟨v₁ t, Or.inr (mem_range_self t)⟩ : ℂ) = v₂ t) := by
  let eu : range u₁ ≃ₜ range u₂ := (u₁.rangeHomeomorph hu₁).symm.trans (u₂.rangeHomeomorph hu₂)
  let ev : range v₁ ≃ₜ range v₂ := (v₁.rangeHomeomorph hv₁).symm.trans (v₂.rangeHomeomorph hv₂)
  have heu : ∀ t : I, (eu ⟨u₁ t, mem_range_self t⟩ : ℂ) = u₂ t := fun t ↦ by
    have h1 : (u₁.rangeHomeomorph hu₁).symm ⟨u₁ t, mem_range_self t⟩ = t := by
      rw [← Path.rangeHomeomorph_apply u₁ hu₁ t, (u₁.rangeHomeomorph hu₁).symm_apply_apply]
    change (u₂.rangeHomeomorph hu₂ ((u₁.rangeHomeomorph hu₁).symm ⟨u₁ t, mem_range_self t⟩) : ℂ) = _
    rw [h1, Path.coe_rangeHomeomorph_apply]
  have hev : ∀ t : I, (ev ⟨v₁ t, mem_range_self t⟩ : ℂ) = v₂ t := fun t ↦ by
    have h1 : (v₁.rangeHomeomorph hv₁).symm ⟨v₁ t, mem_range_self t⟩ = t := by
      rw [← Path.rangeHomeomorph_apply v₁ hv₁ t, (v₁.rangeHomeomorph hv₁).symm_apply_apply]
    change (v₂.rangeHomeomorph hv₂ ((v₁.rangeHomeomorph hv₁).symm ⟨v₁ t, mem_range_self t⟩) : ℂ) = _
    rw [h1, Path.coe_rangeHomeomorph_apply]
  obtain ⟨e, heL, heR⟩ := exists_homeomorph_union_of_agree
    (isCompact_range u₁.continuous) (isCompact_range v₁.continuous) eu ev
    (fun x hx1 hx2 ↦ by
      have hxb : x = b := by have hm : x ∈ range u₁ ∩ range v₁ := ⟨hx1, hx2⟩; rwa [hm₁] at hm
      subst hxb
      simpa only [u₁.target, v₁.source] using ((heu 1).trans u₂.target).trans
        ((hev 0).trans v₂.source).symm)
    (fun x hx1 hxD ↦ by
      rcases hx1 with ⟨t, rfl⟩
      have hm : u₂ t = b' := by
        have h : u₂ t ∈ range u₂ ∩ range v₂ := ⟨mem_range_self t, heu t ▸ hxD⟩
        rwa [hm₂, mem_singleton_iff] at h
      have ht : t = 1 := hu₂ (hm.trans u₂.target.symm)
      subst ht; rw [u₁.target]; exact v₁.source_mem_range)
  exact ⟨e, fun t ↦ (heL (u₁ t) (mem_range_self t)).trans (heu t),
    fun t ↦ (heR (v₁ t) (mem_range_self t)).trans (hev t)⟩

private lemma exists_homeomorph_quadLoop
    {p₁ q₁ p₂ q₂ p₁' q₁' p₂' q₂' : ℂ}
    {α₁ : Path p₁ q₁} {γ₁ : Path q₁ q₂} {β₁ : Path p₂ q₂} {δ₁ : Path p₁ p₂}
    {α₂ : Path p₁' q₁'} {γ₂ : Path q₁' q₂'} {β₂ : Path p₂' q₂'} {δ₂ : Path p₁' p₂'}
    (hα₁ : Injective α₁) (hγ₁ : Injective γ₁) (hβ₁ : Injective β₁) (hδ₁ : Injective δ₁)
    (hα₂ : Injective α₂) (hγ₂ : Injective γ₂) (hβ₂ : Injective β₂) (hδ₂ : Injective δ₂)
    (hαγ₁ : range α₁ ∩ range γ₁ = {q₁}) (hδβ₁ : range δ₁ ∩ range β₁ = {p₂})
    (hαβ₁ : Disjoint (range α₁) (range β₁)) (hγδ₁ : Disjoint (range γ₁) (range δ₁))
    (hαδ₁ : range α₁ ∩ range δ₁ = {p₁}) (hγβ₁ : range γ₁ ∩ range β₁ = {q₂})
    (hαγ₂ : range α₂ ∩ range γ₂ = {q₁'}) (hδβ₂ : range δ₂ ∩ range β₂ = {p₂'})
    (hαβ₂ : Disjoint (range α₂) (range β₂)) (hγδ₂ : Disjoint (range γ₂) (range δ₂))
    (hαδ₂ : range α₂ ∩ range δ₂ = {p₁'}) (hγβ₂ : range γ₂ ∩ range β₂ = {q₂'}) :
    ∃ b : ↥(range α₁ ∪ range γ₁ ∪ range β₁ ∪ range δ₁) ≃ₜ
        ↥(range α₂ ∪ range γ₂ ∪ range β₂ ∪ range δ₂),
      (∀ t : I, (b ⟨α₁ t, Or.inl (Or.inl (Or.inl (mem_range_self t)))⟩ : ℂ) = α₂ t) ∧
      (∀ t : I, (b ⟨γ₁ t, Or.inl (Or.inl (Or.inr (mem_range_self t)))⟩ : ℂ) = γ₂ t) ∧
      (∀ t : I, (b ⟨β₁ t, Or.inl (Or.inr (mem_range_self t))⟩ : ℂ) = β₂ t) ∧
      (∀ t : I, (b ⟨δ₁ t, Or.inr (mem_range_self t)⟩ : ℂ) = δ₂ t) := by
  obtain ⟨e₁, h1α, h1γ⟩ := exists_homeomorph_two_arcs hα₁ hγ₁ hα₂ hγ₂ hαγ₁ hαγ₂
  obtain ⟨e₂, h2δ, h2β⟩ := exists_homeomorph_two_arcs hδ₁ hβ₁ hδ₂ hβ₂ hδβ₁ hδβ₂
  have hinter₁ := quad_union_inter_union hαδ₁ hγβ₁ hαβ₁ hγδ₁
  have hinter₂ := quad_union_inter_union hαδ₂ hγβ₂ hαβ₂ hγδ₂
  have hp₁_e1 : (e₁ ⟨p₁, Or.inl α₁.source_mem_range⟩ : ℂ) = p₁' := by
    simpa only [α₁.source, α₂.source] using h1α 0
  have hq₂_e1 : (e₁ ⟨q₂, Or.inr γ₁.target_mem_range⟩ : ℂ) = q₂' := by
    simpa only [γ₁.target, γ₂.target] using h1γ 1
  have hp₁_e2 : (e₂ ⟨p₁, Or.inl δ₁.source_mem_range⟩ : ℂ) = p₁' := by
    simpa only [δ₁.source, δ₂.source] using h2δ 0
  have hq₂_e2 : (e₂ ⟨q₂, Or.inr β₁.target_mem_range⟩ : ℂ) = q₂' := by
    simpa only [β₁.target, β₂.target] using h2β 1
  obtain ⟨e, heL, heR⟩ := exists_homeomorph_union_of_agree
    ((isCompact_range α₁.continuous).union (isCompact_range γ₁.continuous))
    ((isCompact_range δ₁.continuous).union (isCompact_range β₁.continuous)) e₁ e₂
    (fun x hx1 hx2 ↦ by
      rcases (hinter₁ ▸ ⟨hx1, hx2⟩ : x ∈ ({p₁, q₂} : Set ℂ)) with rfl | rfl
      · exact hp₁_e1.trans hp₁_e2.symm
      · exact hq₂_e1.trans hq₂_e2.symm)
    (fun x hx1 hxD ↦ by
      rcases (hinter₂ ▸ ⟨(e₁ ⟨x, hx1⟩).2, hxD⟩ : (e₁ ⟨x, hx1⟩ : ℂ) ∈ ({p₁', q₂'} : Set ℂ)) with
        h | h
      · have hx : x = p₁ := congrArg Subtype.val (e₁.injective (Subtype.ext (h.trans hp₁_e1.symm)))
        rw [hx]; exact Or.inl δ₁.source_mem_range
      · have hx : x = q₂ := congrArg Subtype.val
          (e₁.injective (Subtype.ext ((mem_singleton_iff.mp h).trans hq₂_e1.symm)))
        rw [hx]; exact Or.inr β₁.target_mem_range)
  have hset₁ : range α₁ ∪ range γ₁ ∪ range β₁ ∪ range δ₁ =
      (range α₁ ∪ range γ₁) ∪ (range δ₁ ∪ range β₁) := by ext z; simp only [mem_union]; tauto
  have hset₂ : (range α₂ ∪ range γ₂) ∪ (range δ₂ ∪ range β₂) =
      range α₂ ∪ range γ₂ ∪ range β₂ ∪ range δ₂ := by ext z; simp only [mem_union]; tauto
  refine ⟨(Homeomorph.setCongr hset₁).trans (e.trans (Homeomorph.setCongr hset₂)),
    fun t ↦ (heL (α₁ t) (Or.inl (mem_range_self t))).trans (h1α t),
    fun t ↦ (heL (γ₁ t) (Or.inr (mem_range_self t))).trans (h1γ t),
    fun t ↦ (heR (β₁ t) (Or.inr (mem_range_self t))).trans (h2β t),
    fun t ↦ (heR (δ₁ t) (Or.inl (mem_range_self t))).trans (h2δ t)⟩

end GluingAndPaths

/-! ### Prescribed-boundary Schoenflies disk equivalence, rescaling, and boundary circles -/

section SchoenfliesAndRescaling

/-- **Prescribed-boundary closed Schoenflies equivalence.** Any homeomorphism `b : J ≃ₜ K` between
two planar Jordan curves `J, K ⊆ ℂ` extends to a homeomorphism `filledHull J ≃ₜ filledHull K`
between their filled hulls. -/
public theorem exists_homeomorph_filledHull_of_boundary_homeomorph
    {J K : Set ℂ} (hJ : TauCeti.IsJordanCurve J) (hK : TauCeti.IsJordanCurve K) (b : J ≃ₜ K) :
    ∃ e : TauCeti.filledHull J ≃ₜ TauCeti.filledHull K,
      ∀ z : J, (e ⟨z, TauCeti.subset_filledHull z.2⟩ : ℂ) = b z := by
  obtain ⟨φJ, hφJS, -, hφJD⟩ := hJ.exists_homeomorph_image_sphere
  obtain ⟨φK, hφKS, -, hφKD⟩ := hK.exists_homeomorph_image_sphere
  let sJ : sphere (0 : ℂ) 1 ≃ₜ J := (φJ.image _).trans (Homeomorph.setCongr hφJS)
  let sK : sphere (0 : ℂ) 1 ≃ₜ K := (φK.image _).trans (Homeomorph.setCongr hφKS)
  let dJ : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull J :=
    (φJ.image _).trans (Homeomorph.setCongr hφJD)
  let dK : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull K :=
    (φK.image _).trans (Homeomorph.setCongr hφKD)
  let τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := (sJ.trans b).trans sK.symm
  let dR : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (Homeomorph.radialExtension τ).subtype fun z ↦ by simp
  refine ⟨dJ.symm.trans (dR.trans dK), fun z ↦ ?_⟩
  let u : sphere (0 : ℂ) 1 := sJ.symm z
  have hdJ' : dJ.symm ⟨z, TauCeti.subset_filledHull z.2⟩ =
      ⟨(u : ℂ), sphere_subset_closedBall u.2⟩ := by
    have hu : φJ u = z := congrArg Subtype.val (sJ.apply_symm_apply z)
    rw [← show dJ ⟨(u : ℂ), sphere_subset_closedBall u.2⟩ =
        ⟨z, TauCeti.subset_filledHull z.2⟩ from Subtype.ext hu, dJ.symm_apply_apply]
  change (dK (dR (dJ.symm ⟨z, TauCeti.subset_filledHull z.2⟩)) : ℂ) = b z
  rw [hdJ']
  change φK (Homeomorph.radialExtension τ (u : ℂ)) = b z
  rw [Homeomorph.radialExtension_coe_sphere τ u, show τ u = sK.symm (b z) by simp [τ, u]]
  exact congrArg Subtype.val (sK.apply_symm_apply (b z))

private noncomputable def radialAnnulusHomeomorph {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    Complex.closedAnnulus 1 2 ≃ₜ Complex.closedAnnulus r₁ r₂ :=
  let _ : CompactSpace (Complex.closedAnnulus (1 : ℝ) 2) :=
    isCompact_iff_compactSpace.mp (Complex.isCompact_closedAnnulus 1 2)
  let hsub : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  let toF : Complex.closedAnnulus 1 2 → Complex.closedAnnulus r₁ r₂ := fun z ↦
    ⟨((r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1)) / ‖(z : ℂ)‖) • (z : ℂ), by
      have ⟨hz1, hz2⟩ := Complex.mem_closedAnnulus.mp z.2
      have hpos : 0 < r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1) := by nlinarith
      have hzn : 0 < ‖(z : ℂ)‖ := by linarith
      rw [Complex.mem_closedAnnulus, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hpos hzn), div_mul_cancel₀ _ hzn.ne']
      constructor <;> nlinarith⟩
  let invF : Complex.closedAnnulus r₁ r₂ → Complex.closedAnnulus 1 2 := fun w ↦
    ⟨((1 + (‖(w : ℂ)‖ - r₁) / (r₂ - r₁)) / ‖(w : ℂ)‖) • (w : ℂ), by
      have ⟨hw1, hw2⟩ := Complex.mem_closedAnnulus.mp w.2
      have hq0 : 0 ≤ (‖(w : ℂ)‖ - r₁) / (r₂ - r₁) := div_nonneg (sub_nonneg.mpr hw1) hsub.le
      have hq1 : (‖(w : ℂ)‖ - r₁) / (r₂ - r₁) ≤ 1 := (div_le_one hsub).mpr (by linarith)
      have hwn : 0 < ‖(w : ℂ)‖ := lt_of_lt_of_le hr₁ hw1
      rw [Complex.mem_closedAnnulus, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) hwn), div_mul_cancel₀ _ hwn.ne']
      exact ⟨by linarith, by linarith⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := toF, invFun := invF
      left_inv z := Subtype.ext <| by
        have ⟨hz1, _⟩ := Complex.mem_closedAnnulus.mp z.2
        have hpos : 0 < r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1) := by nlinarith
        have hzn : 0 < ‖(z : ℂ)‖ := by linarith
        have hn : ‖(toF z : ℂ)‖ = r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1) := by
          dsimp only [toF]; rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hpos hzn), div_mul_cancel₀ _ hzn.ne']
        change ((1 + (‖(toF z : ℂ)‖ - r₁) / (r₂ - r₁)) / ‖(toF z : ℂ)‖) • (toF z : ℂ) = z
        rw [hn, show 1 + (r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1) - r₁) / (r₂ - r₁) = ‖(z : ℂ)‖ by
          field_simp [hsub.ne']; ring, show (toF z : ℂ) = _ from rfl, smul_smul,
          div_mul_div_cancel₀ hpos.ne', div_self hzn.ne', one_smul]
      right_inv w := Subtype.ext <| by
        have ⟨hw1, _⟩ := Complex.mem_closedAnnulus.mp w.2
        have hq0 : 0 ≤ (‖(w : ℂ)‖ - r₁) / (r₂ - r₁) := div_nonneg (sub_nonneg.mpr hw1) hsub.le
        have hpos : 0 < 1 + (‖(w : ℂ)‖ - r₁) / (r₂ - r₁) := by linarith
        have hwn : 0 < ‖(w : ℂ)‖ := lt_of_lt_of_le hr₁ hw1
        have hn : ‖(invF w : ℂ)‖ = 1 + (‖(w : ℂ)‖ - r₁) / (r₂ - r₁) := by
          dsimp only [invF]; rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hpos hwn), div_mul_cancel₀ _ hwn.ne']
        change ((r₁ + (r₂ - r₁) * (‖(invF w : ℂ)‖ - 1)) / ‖(invF w : ℂ)‖) • (invF w : ℂ) = w
        rw [hn, show r₁ + (r₂ - r₁) * (1 + (‖(w : ℂ)‖ - r₁) / (r₂ - r₁) - 1) = ‖(w : ℂ)‖ by
          field_simp [hsub.ne']; ring, show (invF w : ℂ) = _ from rfl, smul_smul,
          div_mul_div_cancel₀ hpos.ne', div_self hwn.ne', one_smul] })
    (Continuous.subtype_mk (Continuous.smul (Continuous.div (by fun_prop)
      continuous_subtype_val.norm fun z ↦ by linarith [(Complex.mem_closedAnnulus.mp z.2).1])
      continuous_subtype_val) _)

private lemma norm_radialAnnulusHomeomorph {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (z : Complex.closedAnnulus 1 2) :
    ‖(radialAnnulusHomeomorph hr₁ hr₁₂ z : ℂ)‖ = r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1) := by
  have hz1 := (Complex.mem_closedAnnulus.mp z.2).1
  have hzpos : 0 < ‖(z : ℂ)‖ := by linarith
  have hpos : 0 < r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1) := by nlinarith
  change ‖((r₁ + (r₂ - r₁) * (‖(z : ℂ)‖ - 1)) / ‖(z : ℂ)‖) • (z : ℂ)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hzpos), div_mul_cancel₀ _ hzpos.ne']

private lemma exists_boundaryCircleHomeomorph {A C : Set ℂ} {r₁ r₂ r : ℝ}
    (hC : IsCompact C) (hr : 0 < r) (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) (hCA : C ⊆ A)
    (e : A ≃ₜ Complex.closedAnnulus r₁ r₂)
    (heC : ∀ z : A, (z : ℂ) ∈ C ↔ ‖(e z : ℂ)‖ = r) :
    ∃ s : C ≃ₜ sphere (0 : ℂ) 1,
      ∀ z : C, (s z : ℂ) = r⁻¹ • (e ⟨z, hCA z.2⟩ : ℂ) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : C → sphere (0 : ℂ) 1 := fun z ↦ ⟨r⁻¹ • (e ⟨z, hCA z.2⟩ : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      (heC ⟨z, hCA z.2⟩).mp z.2, inv_mul_cancel₀ hr.ne']⟩
  have hbij : Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
    · have h1 : r⁻¹ • (e ⟨x, hCA x.2⟩ : ℂ) = r⁻¹ • (e ⟨y, hCA y.2⟩ : ℂ) :=
        congrArg Subtype.val hxy
      have h2 := congrArg (r • ·) h1
      simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h2
      exact Subtype.ext (congrArg (Subtype.val : A → ℂ) (e.injective (Subtype.ext h2)))
    · have hnu : ‖r • (u : ℂ)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
      have hmem : r • (u : ℂ) ∈ Complex.closedAnnulus r₁ r₂ :=
        Complex.mem_closedAnnulus.mpr ⟨hnu.symm ▸ hr₁, hnu.symm ▸ hr₂⟩
      let w := e.symm ⟨r • (u : ℂ), hmem⟩
      have hwC : (w : ℂ) ∈ C := (heC w).mpr (by rw [e.apply_symm_apply]; exact hnu)
      refine ⟨⟨w, hwC⟩, Subtype.ext ?_⟩
      change r⁻¹ • (e w : ℂ) = u
      rw [show (e w : ℂ) = r • (u : ℂ) from congrArg Subtype.val (e.apply_symm_apply _),
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hcont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const : Continuous fun _ : C ↦ r⁻¹).smul
      (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk fun z ↦ hCA z.2)))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont, fun _ ↦ rfl⟩

end SchoenfliesAndRescaling

/-! ### Model upper and lower closed half-annuli -/

section ModelHalfAnnuli

private noncomputable def upperHalfAnnulus : Set ℂ := {z ∈ Complex.closedAnnulus 1 2 | 0 ≤ z.im}
private noncomputable def lowerHalfAnnulus : Set ℂ := {z ∈ Complex.closedAnnulus 1 2 | z.im ≤ 0}

private noncomputable def mRight : Path (1 : ℂ) (2 : ℂ) :=
  ⟨⟨fun t ↦ ((1 + (t : ℝ) : ℝ) : ℂ), by fun_prop⟩, by norm_num, by norm_num⟩

private noncomputable def mLeft : Path (-1 : ℂ) (-2 : ℂ) :=
  ⟨⟨fun t ↦ ((-(1 + (t : ℝ)) : ℝ) : ℂ), by fun_prop⟩, by norm_num, by norm_num⟩

private noncomputable def mInnerU : Path (1 : ℂ) (-1 : ℂ) :=
  ⟨⟨fun t ↦ Complex.exp (((t : ℝ) * Real.pi : ℝ) * Complex.I), by fun_prop⟩,
    by simp, by simp [Complex.exp_pi_mul_I]⟩

private noncomputable def mOuterU : Path (2 : ℂ) (-2 : ℂ) :=
  ⟨⟨fun t ↦ (2 : ℂ) * Complex.exp (((t : ℝ) * Real.pi : ℝ) * Complex.I), by fun_prop⟩,
    by simp, by simp [Complex.exp_pi_mul_I]⟩

private lemma mRight_injective : Injective mRight := fun _ _ h ↦ by
  have hre := congrArg Complex.re h; simp only [mRight, Path.coe_mk_mk, Complex.ofReal_re] at hre
  exact Subtype.ext (by linarith)

private lemma mLeft_injective : Injective mLeft := fun _ _ h ↦ by
  have hre := congrArg Complex.re h; simp only [mLeft, Path.coe_mk_mk, Complex.ofReal_re] at hre
  exact Subtype.ext (by linarith)

private lemma mInnerU_injective : Injective mInnerU := fun s t h ↦ by
  have hre := congrArg Complex.re h
  simp only [mInnerU, Path.coe_mk_mk, Complex.exp_ofReal_mul_I_re] at hre
  exact Subtype.ext (mul_right_cancel₀ Real.pi_ne_zero (Real.strictAntiOn_cos.injOn
    ⟨mul_nonneg s.2.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le s.2.2⟩
    ⟨mul_nonneg t.2.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le t.2.2⟩ hre))

private lemma mOuterU_injective : Injective mOuterU := fun _ _ h ↦
  mInnerU_injective (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h)

private lemma mem_range_mRight_iff {z : ℂ} :
    z ∈ range mRight ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = 0 :=
  ⟨fun ⟨t, ht⟩ ↦ by
      subst ht; simp only [mRight, Path.coe_mk_mk, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith [t.2.1], by linarith [t.2.2], trivial⟩,
    fun ⟨h1, h2, him⟩ ↦ ⟨⟨z.re - 1, by linarith, by linarith⟩,
      Complex.ext (by simp [mRight]) (by simp [mRight, him])⟩⟩

private lemma mem_range_mLeft_iff {z : ℂ} :
    z ∈ range mLeft ↔ -2 ≤ z.re ∧ z.re ≤ -1 ∧ z.im = 0 :=
  ⟨fun ⟨t, ht⟩ ↦ by
      subst ht; simp only [mLeft, Path.coe_mk_mk, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by linarith [t.2.2], by linarith [t.2.1], trivial⟩,
    fun ⟨h1, h2, him⟩ ↦ ⟨⟨-z.re - 1, by linarith, by linarith⟩,
      Complex.ext (by simp [mLeft]) (by simp [mLeft, him])⟩⟩

private lemma mem_range_mInnerU_iff {z : ℂ} : z ∈ range mInnerU ↔ ‖z‖ = 1 ∧ 0 ≤ z.im :=
  ⟨fun ⟨t, ht⟩ ↦ by
      subst ht; refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩
      simp only [mInnerU, Path.coe_mk_mk, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
        (mul_le_of_le_one_left Real.pi_pos.le t.2.2),
    fun ⟨hn, him⟩ ↦ ⟨⟨Complex.arg z / Real.pi, div_nonneg (Complex.arg_nonneg_iff.mpr him)
      Real.pi_pos.le, (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi z)⟩, by
      change Complex.exp (((Complex.arg z / Real.pi * Real.pi : ℝ) : ℂ) * Complex.I) = z
      rw [div_mul_cancel₀ _ Real.pi_ne_zero]
      have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hn, Complex.ofReal_one, one_mul] at h⟩⟩
private lemma mem_range_mOuterU_iff {z : ℂ} : z ∈ range mOuterU ↔ ‖z‖ = 2 ∧ 0 ≤ z.im :=
  ⟨fun ⟨t, ht⟩ ↦ by
      subst ht
      refine ⟨by change ‖(2 : ℂ) * Complex.exp _‖ = 2; rw [norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one]; norm_num, ?_⟩
      change 0 ≤ ((2 : ℂ) * Complex.exp (((t : ℝ) * Real.pi : ℝ) * Complex.I)).im
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      exact mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg t.2.1 Real.pi_pos.le) (mul_le_of_le_one_left Real.pi_pos.le t.2.2)),
    fun ⟨hn, him⟩ ↦ by
      have ⟨t, ht⟩ : z / 2 ∈ range mInnerU := mem_range_mInnerU_iff.mpr
        ⟨by rw [norm_div, hn]; norm_num, by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
          exact div_nonneg him zero_le_two⟩
      exact ⟨t, by change (2 : ℂ) * mInnerU t = z; rw [ht, mul_div_cancel₀ _ two_ne_zero]⟩⟩
private lemma norm_eq_abs_re_of_im_zero {z : ℂ} (him : z.im = 0) : ‖z‖ = |z.re| := by
  rw [← Complex.re_add_im z, him]; simp
private lemma inter_mRight_of_norm {S : Set ℂ} {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hS : ∀ z, z ∈ S → ‖z‖ = r) (hrS : (r : ℂ) ∈ S) : range mRight ∩ S = {(r : ℂ)} := by
  ext z; refine ⟨fun ⟨hR, hmem⟩ ↦ ?_, by rintro rfl; exact ⟨mem_range_mRight_iff.mpr
    ⟨by simpa using hr1, by simpa using hr2, by simp⟩, hrS⟩⟩
  rcases mem_range_mRight_iff.mp hR with ⟨h1, _, him⟩
  have hn := hS z hmem; rw [norm_eq_abs_re_of_im_zero him, abs_of_nonneg (by linarith)] at hn
  exact Complex.ext (by simpa using hn) (by simpa using him)
private lemma inter_mLeft_of_norm {S : Set ℂ} {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hS : ∀ z, z ∈ S → ‖z‖ = r) (hrS : (-(r : ℂ)) ∈ S) : S ∩ range mLeft = {(-(r : ℂ))} := by
  ext z; refine ⟨fun ⟨hmem, hL⟩ ↦ ?_, by rintro rfl; exact ⟨hrS, mem_range_mLeft_iff.mpr
    ⟨by simp; linarith, by simp; linarith, by simp⟩⟩⟩
  rcases mem_range_mLeft_iff.mp hL with ⟨_, h2, him⟩
  have hn := hS z hmem; rw [norm_eq_abs_re_of_im_zero him, abs_of_nonpos (by linarith)] at hn
  exact Complex.ext (by simp; linarith) (by simpa using him)
private lemma mRight_inter_mOuterU : range mRight ∩ range mOuterU = {2} := by
  simpa using inter_mRight_of_norm (r := 2) (by norm_num) le_rfl
    (fun _ h ↦ (mem_range_mOuterU_iff.mp h).1) (mem_range_mOuterU_iff.mpr (by norm_num))
private lemma mInnerU_inter_mLeft : range mInnerU ∩ range mLeft = {-1} := by
  simpa using inter_mLeft_of_norm (r := 1) le_rfl (by norm_num)
    (fun _ h ↦ (mem_range_mInnerU_iff.mp h).1) (mem_range_mInnerU_iff.mpr (by norm_num))
private lemma disjoint_mRight_mLeft : Disjoint (range mRight) (range mLeft) :=
  disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_range_mRight_iff] at h1; rw [mem_range_mLeft_iff] at h2; linarith
private lemma disjoint_mOuterU_mInnerU : Disjoint (range mOuterU) (range mInnerU) :=
  disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_range_mOuterU_iff] at h1; rw [mem_range_mInnerU_iff] at h2; linarith
private lemma mRight_inter_mInnerU : range mRight ∩ range mInnerU = {1} := by
  simpa using inter_mRight_of_norm (r := 1) le_rfl (by norm_num)
    (fun _ h ↦ (mem_range_mInnerU_iff.mp h).1) (mem_range_mInnerU_iff.mpr (by norm_num))
private lemma mOuterU_inter_mLeft : range mOuterU ∩ range mLeft = {-2} := by
  simpa using inter_mLeft_of_norm (r := 2) (by norm_num) le_rfl
    (fun _ h ↦ (mem_range_mOuterU_iff.mp h).1) (mem_range_mOuterU_iff.mpr (by norm_num))
private noncomputable def upperBoundary : Set ℂ :=
  range mRight ∪ range mOuterU ∪ range mLeft ∪ range mInnerU
private lemma isJordanCurve_upperBoundary : TauCeti.IsJordanCurve upperBoundary := by
  have h1 := injective_trans_of_inter_eq_singleton mRight_injective mOuterU_injective
    mRight_inter_mOuterU
  have h2 := injective_trans_of_inter_eq_singleton mInnerU_injective mLeft_injective
    mInnerU_inter_mLeft
  have hmeet : range (mRight.trans mOuterU) ∩ range (mInnerU.trans mLeft) = {1, -2} := by
    rw [Path.trans_range, Path.trans_range]
    exact quad_union_inter_union mRight_inter_mInnerU mOuterU_inter_mLeft
      disjoint_mRight_mLeft disjoint_mOuterU_mInnerU
  have hunion : range (mRight.trans mOuterU) ∪ range (mInnerU.trans mLeft) = upperBoundary := by
    rw [Path.trans_range, Path.trans_range, upperBoundary]; ext z; simp only [mem_union]; tauto
  rw [← hunion]; exact TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair h1 h2 hmeet
private lemma filledHull_upperBoundary_eq :
    TauCeti.filledHull upperBoundary = upperHalfAnnulus := by
  let U : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2 ∧ 0 < z.im}
  have hUopen : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))
  have hUbd : IsBounded U := isBounded_ball.subset fun _ hz ↦ mem_ball_zero_iff.mpr hz.2.1
  let polar : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hpolar_sub : polar '' (Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi) ⊆ U := by
    rintro _ ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, ⟨hθ0, hθπ⟩⟩, rfl⟩
    have hrpos : 0 < r := by linarith
    refine ⟨?_, ?_, ?_⟩
    · simpa [polar, abs_of_pos hrpos] using hr1
    · simpa [polar, abs_of_pos hrpos] using hr2
    · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      exact mul_pos hrpos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hclU : closure U = upperHalfAnnulus := by
    refine Subset.antisymm (closure_minimal (fun z hz ↦ ⟨Complex.mem_closedAnnulus.mpr
      ⟨hz.1.le, hz.2.1.le⟩, hz.2.2.le⟩) ((Complex.isCompact_closedAnnulus 1 2).isClosed.inter
        (isClosed_le continuous_const Complex.continuous_im))) fun z hz ↦ ?_
    have hmem : (‖z‖, Complex.arg z) ∈ closure (Ioo (1 : ℝ) 2 ×ˢ Ioo 0 Real.pi) := by
      rw [closure_prod_eq, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), closure_Ioo Real.pi_pos.ne]
      exact ⟨Complex.mem_closedAnnulus.mp hz.1,
        ⟨Complex.arg_nonneg_iff.mpr hz.2, Complex.arg_le_pi z⟩⟩
    exact closure_mono hpolar_sub ((Complex.norm_mul_exp_arg_mul_I z) ▸
      image_closure_subset_closure_image (by fun_prop : Continuous polar) (mem_image_of_mem _ hmem))
  have hfrU : frontier U = upperBoundary := by
    rw [hUopen.frontier_eq, hclU]; ext z
    simp only [mem_sdiff, upperHalfAnnulus, mem_ofPred_eq, Complex.mem_closedAnnulus, U,
      upperBoundary, mem_union, mem_range_mRight_iff, mem_range_mOuterU_iff, mem_range_mLeft_iff,
      mem_range_mInnerU_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, him⟩, hnot⟩
      by_cases hn1 : ‖z‖ = 1
      · exact Or.inr ⟨hn1, him⟩
      by_cases hn2 : ‖z‖ = 2
      · exact Or.inl (Or.inl (Or.inr ⟨hn2, him⟩))
      have him0 : z.im = 0 := by_contra fun hne ↦
        hnot ⟨lt_of_le_of_ne h1 (Ne.symm hn1), lt_of_le_of_ne h2 hn2,
          lt_of_le_of_ne him (Ne.symm hne)⟩
      rw [norm_eq_abs_re_of_im_zero him0] at h1 h2
      rcases le_or_gt 0 z.re with hre | hre
      · rw [abs_of_nonneg hre] at h1 h2; exact Or.inl (Or.inl (Or.inl ⟨h1, h2, him0⟩))
      · rw [abs_of_neg hre] at h1 h2; exact Or.inl (Or.inr ⟨by linarith, by linarith, him0⟩)
    · rintro (((⟨h1, h2, him0⟩ | ⟨hn2, him⟩) | ⟨h1, h2, him0⟩) | ⟨hn1, him⟩)
      · rw [norm_eq_abs_re_of_im_zero him0, abs_of_nonneg (by linarith)]
        exact ⟨⟨⟨h1, h2⟩, him0.ge⟩, fun h ↦ by linarith [h.2.2]⟩
      · exact ⟨⟨⟨by linarith, hn2.le⟩, him⟩, fun h ↦ by linarith [h.2.1]⟩
      · rw [norm_eq_abs_re_of_im_zero him0, abs_of_nonpos (by linarith)]
        exact ⟨⟨⟨by linarith, by linarith⟩, him0.ge⟩, fun h ↦ by linarith [h.2.2]⟩
      · exact ⟨⟨⟨hn1.ge, by linarith⟩, him⟩, fun h ↦ by linarith [h.1]⟩
  have hUeq : U = TauCeti.filledHull upperBoundary \ upperBoundary := by
    have h := (hfrU ▸ isJordanCurve_upperBoundary).eq_filledHull_sdiff_of_isOpen_of_isBounded
      hUopen hUbd
    rwa [hfrU] at h
  rw [← isJordanCurve_upperBoundary.closure_filledHull_sdiff, ← hUeq, hclU]

private noncomputable def upperToLowerHalfAnnulus : upperHalfAnnulus ≃ₜ lowerHalfAnnulus where
  toFun z := ⟨Complex.conjCLE z, ⟨Complex.mem_closedAnnulus.mpr (by
    simpa [Complex.mem_closedAnnulus] using z.2.1), by simpa using z.2.2⟩⟩
  invFun z := ⟨Complex.conjCLE z, ⟨Complex.mem_closedAnnulus.mpr (by
    simpa [Complex.mem_closedAnnulus] using z.2.1), by simpa using z.2.2⟩⟩
  left_inv z := Subtype.ext (Complex.conj_conj (z : ℂ))
  right_inv z := Subtype.ext (Complex.conj_conj (z : ℂ))
  continuous_toFun :=
    Continuous.subtype_mk (Complex.conjCLE.continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Complex.conjCLE.continuous.comp continuous_subtype_val) _

end ModelHalfAnnuli

/-! ### Horizontal crosscuts and double theta-triad annulus decomposition -/

section HorizontalCrosscutsAndSplitting

private lemma mem_jordanOutside_of_re_gt {C : Set ℂ} {M : ℝ}
    (hM : ∀ w ∈ C, w.re ≤ M) {z : ℂ} (hz : M < z.re) : z ∈ TauCeti.jordanOutside C := by
  rw [TauCeti.mem_jordanOutside_iff, TauCeti.mem_filledHull_iff]
  let R : Set ℂ := (fun s : ℝ ↦ z + (s : ℂ)) '' Ici 0
  have hRsub : R ⊆ connectedComponentIn Cᶜ z :=
    ((isConnected_Ici (a := (0 : ℝ))).image _ (by fun_prop)).isPreconnected
      |>.subset_connectedComponentIn ⟨0, le_rfl, by simp⟩ fun _ ⟨s, hs, hEq⟩ hmem ↦ by
        have hle := hM _ (hEq ▸ hmem); simp only [Complex.add_re, Complex.ofReal_re] at hle
        linarith [mem_Ici.mp hs]
  intro hbd; obtain ⟨B, hB⟩ := (hbd.subset hRsub).subset_closedBall 0
  let s : ℝ := max 0 (B + |z.re| + 1)
  have hmem := mem_closedBall_zero_iff.mp (hB ⟨s, le_max_left _ _, rfl⟩)
  have hre : z.re + s ≤ ‖z + (s : ℂ)‖ := by simpa using Complex.re_le_norm (z + (s : ℂ))
  linarith [le_max_right (0 : ℝ) (B + |z.re| + 1), neg_abs_le z.re]

private lemma mem_jordanOutside_of_re_lt {C : Set ℂ} {m : ℝ}
    (hm : ∀ w ∈ C, m ≤ w.re) {z : ℂ} (hz : z.re < m) : z ∈ TauCeti.jordanOutside C := by
  have hneg := mem_jordanOutside_of_re_gt (C := Homeomorph.neg ℂ '' C) (M := -m)
    (fun _ ⟨w, hw, hEq⟩ ↦ by rw [← hEq]; change (-w).re ≤ -m; simpa using hm w hw)
    (show -m < (-z).re by simpa using hz)
  rw [TauCeti.mem_jordanOutside_iff] at hneg ⊢
  intro hmem; apply hneg; rw [← TauCeti.image_filledHull_homeomorph]; exact ⟨z, hmem, rfl⟩

private lemma notMem_ball_of_mem_sphere {z : ℂ} {r : ℝ} (hzS : z ∈ sphere (0 : ℂ) r)
    (hzB : z ∈ ball (0 : ℂ) r) : False := by
  linarith [mem_sphere_zero_iff_norm.mp hzS, mem_ball_zero_iff.mp hzB]

private lemma exists_horizontal_crosscuts {C₁ : Set ℂ} (h₁ : TauCeti.IsJordanCurve C₁)
    (henc : TauCeti.JordanStrictlyEncloses C₁ (sphere 0 2)) :
    ∃ (p₁ q₁ p₂ q₂ : ℂ) (α : Path p₁ q₁) (β : Path p₂ q₂),
      p₁ ∈ C₁ ∧ p₂ ∈ C₁ ∧ p₁ ≠ p₂ ∧
      q₁ ∈ sphere (0 : ℂ) 2 ∧ q₂ ∈ sphere (0 : ℂ) 2 ∧ q₁ ≠ q₂ ∧
      Injective α ∧ Injective β ∧ Disjoint (range α) (range β) ∧
      range α ∩ C₁ = {p₁} ∧ range β ∩ C₁ = {p₂} ∧
      range α ∩ sphere (0 : ℂ) 2 = {q₁} ∧ range β ∩ sphere (0 : ℂ) 2 = {q₂} ∧
      (∀ t : I, t < 1 → α t ∈ ball (0 : ℂ) 2) ∧ (∀ t : I, t < 1 → β t ∈ ball (0 : ℂ) 2) ∧
      (∀ t : I, 0 < t → α t ∈ TauCeti.jordanOutside C₁) ∧
      (∀ t : I, 0 < t → β t ∈ TauCeti.jordanOutside C₁) := by
  have hC₁_ball : C₁ ⊆ ball (0 : ℂ) 2 := by
    have := TauCeti.jordanStrictlyEncloses_iff.mp henc
    rwa [TauCeti.jordanInside_sphere (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 2)] at this
  obtain ⟨p₁, hp₁C, hp₁max⟩ :=
    h₁.isCompact.exists_isMaxOn h₁.nonempty Complex.continuous_re.continuousOn
  obtain ⟨p₂, hp₂C, hp₂min⟩ :=
    h₁.isCompact.exists_isMinOn h₁.nonempty Complex.continuous_re.continuousOn
  have hp₂_lt_p₁ : p₂.re < p₁.re := lt_of_le_of_ne (hp₁max hp₂C) fun heq ↦ by
    obtain ⟨z, hz⟩ := h₁.jordanInside_nonempty
    rcases lt_trichotomy z.re p₁.re with hlt | hre | hgt
    · exact TauCeti.mem_jordanOutside_iff.mp (mem_jordanOutside_of_re_lt hp₂min (heq ▸ hlt))
        (TauCeti.mem_jordanInside_iff.mp hz).1
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h₁.isOpen_jordanInside z hz
      have hw : z + ((ε / 2 : ℝ) : ℂ) ∈ TauCeti.jordanInside C₁ := hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]; linarith)
      exact TauCeti.mem_jordanOutside_iff.mp (mem_jordanOutside_of_re_gt hp₁max
        (by rw [Complex.add_re, Complex.ofReal_re, hre]; linarith))
        (TauCeti.mem_jordanInside_iff.mp hw).1
    · exact TauCeti.mem_jordanOutside_iff.mp (mem_jordanOutside_of_re_gt hp₁max hgt)
        (TauCeti.mem_jordanInside_iff.mp hz).1
  have hsq_lt : ∀ w ∈ C₁, w.re ^ 2 + w.im ^ 2 < 4 := fun w hw ↦ by
    have hsq : ‖w‖ ^ 2 < 2 ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg w]) (mem_ball_zero_iff.mp (hC₁_ball hw))
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq; nlinarith
  have hp₁n := hsq_lt p₁ hp₁C; have hp₂n := hsq_lt p₂ hp₂C
  let x₁ : ℝ := √(4 - p₁.im ^ 2); let x₂ : ℝ := -√(4 - p₂.im ^ 2)
  have hx₁_sq : x₁ ^ 2 = 4 - p₁.im ^ 2 := Real.sq_sqrt (by nlinarith)
  have hx₂_sq : x₂ ^ 2 = 4 - p₂.im ^ 2 := by dsimp [x₂]; rw [neg_sq, Real.sq_sqrt (by nlinarith)]
  have hx₁_pos : 0 < x₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hx₂_neg : x₂ < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by nlinarith))
  have hp₁_lt_x₁ : p₁.re < x₁ := by nlinarith
  have hnx₁_lt_p₁ : -x₁ < p₁.re := by nlinarith
  have hx₂_lt_p₂ : x₂ < p₂.re := by nlinarith
  have hp₂_lt_nx₂ : p₂.re < -x₂ := by nlinarith
  let q₁ : ℂ := ⟨x₁, p₁.im⟩; let q₂ : ℂ := ⟨x₂, p₂.im⟩
  let α : Path p₁ q₁ :=
    { toFun t := p₁ + (((t : ℝ) * (x₁ - p₁.re) : ℝ) : ℂ), continuous_toFun := by fun_prop
      source' := by simp, target' := Complex.ext (by simp [q₁]) (by simp [q₁]) }
  let β : Path p₂ q₂ :=
    { toFun t := p₂ - (((t : ℝ) * (p₂.re - x₂) : ℝ) : ℂ), continuous_toFun := by fun_prop
      source' := by simp, target' := Complex.ext (by simp [q₂]) (by simp [q₂]) }
  have hαre (t : I) : (α t).re = p₁.re + (t : ℝ) * (x₁ - p₁.re) := by simp [α]
  have hαim (t : I) : (α t).im = p₁.im := by simp [α]
  have hβre (t : I) : (β t).re = p₂.re - (t : ℝ) * (p₂.re - x₂) := by simp [β]
  have hβim (t : I) : (β t).im = p₂.im := by simp [β]
  have hq₁S : q₁ ∈ sphere (0 : ℂ) 2 := mem_sphere_zero_iff_norm.mpr <| by
    have : ‖q₁‖ ^ 2 = 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; change x₁ * x₁ + p₁.im * p₁.im = 4; nlinarith
    nlinarith [norm_nonneg q₁]
  have hq₂S : q₂ ∈ sphere (0 : ℂ) 2 := mem_sphere_zero_iff_norm.mpr <| by
    have : ‖q₂‖ ^ 2 = 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; change x₂ * x₂ + p₂.im * p₂.im = 4; nlinarith
    nlinarith [norm_nonneg q₂]
  have hα_inj : Injective α := fun s t h ↦ by
    have hre := congrArg Complex.re h; rw [hαre, hαre] at hre
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hp₁_lt_x₁.ne') (by linarith))
  have hβ_inj : Injective β := fun s t h ↦ by
    have hre := congrArg Complex.re h; rw [hβre, hβre] at hre
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hx₂_lt_p₂.ne') (by linarith))
  have hdisj : Disjoint (range α) (range β) := disjoint_left.mpr fun _ ⟨s, hs⟩ ⟨t, ht⟩ ↦ by
    have hre := congrArg Complex.re (hs.trans ht.symm); rw [hαre, hβre] at hre
    nlinarith [s.2.1, t.2.1]
  have hα_ball : ∀ t : I, t < 1 → α t ∈ ball (0 : ℂ) 2 := fun t ht ↦ mem_ball_zero_iff.mpr <| by
    have ht1 : (t : ℝ) < 1 := ht
    have hu1 : (α t).re < x₁ := by rw [hαre]; nlinarith
    have hu2 : -x₁ < (α t).re := by rw [hαre]; nlinarith [t.2.1]
    have : ‖α t‖ ^ 2 < 4 := by rw [Complex.sq_norm, Complex.normSq_apply, hαim]; nlinarith
    nlinarith [norm_nonneg (α t)]
  have hβ_ball : ∀ t : I, t < 1 → β t ∈ ball (0 : ℂ) 2 := fun t ht ↦ mem_ball_zero_iff.mpr <| by
    have ht1 : (t : ℝ) < 1 := ht
    have hu1 : x₂ < (β t).re := by rw [hβre]; nlinarith
    have hu2 : (β t).re < -x₂ := by rw [hβre]; nlinarith [t.2.1]
    have : ‖β t‖ ^ 2 < 4 := by rw [Complex.sq_norm, Complex.normSq_apply, hβim]; nlinarith
    nlinarith [norm_nonneg (β t)]
  have hα_out : ∀ t : I, 0 < t → α t ∈ TauCeti.jordanOutside C₁ := fun t ht ↦
    mem_jordanOutside_of_re_gt hp₁max (by rw [hαre]; nlinarith [show (0 : ℝ) < t from ht])
  have hβ_out : ∀ t : I, 0 < t → β t ∈ TauCeti.jordanOutside C₁ := fun t ht ↦
    mem_jordanOutside_of_re_lt hp₂min (by rw [hβre]; nlinarith [show (0 : ℝ) < t from ht])
  have hinter_out {a b : ℂ} (γ : Path a b) (ha : a ∈ C₁)
      (hout : ∀ t : I, 0 < t → γ t ∈ TauCeti.jordanOutside C₁) : range γ ∩ C₁ = {a} := by
    ext z; refine ⟨fun ⟨⟨t, ht⟩, hzC⟩ ↦ (eq_or_lt_of_le t.2.1).elim
      (fun ht0 ↦ by rw [← ht, show t = 0 from Subtype.ext ht0.symm]; exact γ.source)
      (fun ht0 ↦ (TauCeti.mem_jordanOutside_iff.mp (hout t ht0)
        (TauCeti.subset_filledHull (ht ▸ hzC))).elim),
      by rintro rfl; exact ⟨γ.source_mem_range, ha⟩⟩
  have hinter_sph {a b : ℂ} (γ : Path a b) (hb : b ∈ sphere (0 : ℂ) 2)
      (hball : ∀ t : I, t < 1 → γ t ∈ ball (0 : ℂ) 2) : range γ ∩ sphere (0 : ℂ) 2 = {b} := by
    ext z; refine ⟨fun ⟨⟨t, ht⟩, hzS⟩ ↦ (eq_or_lt_of_le t.2.2).elim
      (fun ht1 ↦ by rw [← ht, show t = 1 from Subtype.ext ht1]; exact γ.target)
      (fun ht1 ↦ (notMem_ball_of_mem_sphere (ht ▸ hzS) (hball t ht1)).elim),
      by rintro rfl; exact ⟨γ.target_mem_range, hb⟩⟩
  exact ⟨p₁, q₁, p₂, q₂, α, β, hp₁C, hp₂C, fun h ↦ hp₂_lt_p₁.ne (by rw [h]),
    hq₁S, hq₂S, fun h ↦ disjoint_left.mp hdisj α.target_mem_range (h.symm ▸ β.target_mem_range),
    hα_inj, hβ_inj, hdisj, hinter_out α hp₁C hα_out, hinter_out β hp₂C hβ_out,
    hinter_sph α hq₁S hα_ball, hinter_sph β hq₂S hβ_ball, hα_ball, hβ_ball, hα_out, hβ_out⟩

private lemma double_theta_oriented
    {C₁ : Set ℂ} {p₁ q₁ p₂ q₂ : ℂ} {α : Path p₁ q₁} {β : Path p₂ q₂}
    {γ₁p γ₁m : Path p₁ p₂} {γ₂p γ₂m : Path q₁ q₂}
    (h₁ : TauCeti.IsJordanCurve C₁) (henc : TauCeti.JordanStrictlyEncloses C₁ (sphere 0 2))
    (hα_inj : Injective α) (hβ_inj : Injective β) (hdisj : Disjoint (range α) (range β))
    (hαC : range α ∩ C₁ = {p₁}) (hβC : range β ∩ C₁ = {p₂})
    (hαS : range α ∩ sphere (0 : ℂ) 2 = {q₁}) (hβS : range β ∩ sphere (0 : ℂ) 2 = {q₂})
    (hα_out : ∀ t : I, 0 < t → α t ∈ TauCeti.jordanOutside C₁)
    (hβ_out : ∀ t : I, 0 < t → β t ∈ TauCeti.jordanOutside C₁)
    (hγ₁p_inj : Injective γ₁p) (hγ₁m_inj : Injective γ₁m)
    (hγ₁_un : range γ₁p ∪ range γ₁m = C₁) (hγ₁_in : range γ₁p ∩ range γ₁m = {p₁, p₂})
    (hγ₂m_inj : Injective γ₂m)
    (hγ₂_un : range γ₂p ∪ range γ₂m = sphere (0 : ℂ) 2) (hγ₂_in : range γ₂p ∩ range γ₂m = {q₁, q₂})
    (hμ₁_triad : TauCeti.IsThetaTriad γ₂p (α.symm.trans (γ₁p.trans β)) γ₂m)
    (hcross₁ : (α.symm.trans (γ₁p.trans β)) '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₂p ∪ range γ₂m) \ (range γ₂p ∪ range γ₂m))
    (hγ₁m_in_K₂ : γ₁m '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₂m ∪ range (α.symm.trans (γ₁p.trans β))) \
        (range γ₂m ∪ range (α.symm.trans (γ₁p.trans β)))) :
    let Jp := range α ∪ range γ₂p ∪ range β ∪ range γ₁p
    let Jm := range α ∪ range γ₂m ∪ range β ∪ range γ₁m
    TauCeti.IsJordanCurve Jp ∧ TauCeti.IsJordanCurve Jm ∧
    closure (TauCeti.jordanAnnulus C₁ (sphere 0 2)) =
      TauCeti.filledHull Jp ∪ TauCeti.filledHull Jm ∧
    TauCeti.filledHull Jp ∩ TauCeti.filledHull Jm = range α ∪ range β ∧
    (∀ z ∈ TauCeti.filledHull Jp, z ∈ C₁ ↔ z ∈ range γ₁p) ∧
    (∀ z ∈ TauCeti.filledHull Jp, z ∈ sphere (0 : ℂ) 2 ↔ z ∈ range γ₂p) ∧
    (∀ z ∈ TauCeti.filledHull Jm, z ∈ C₁ ↔ z ∈ range γ₁m) ∧
    (∀ z ∈ TauCeti.filledHull Jm, z ∈ sphere (0 : ℂ) 2 ↔ z ∈ range γ₂m) := by
  intro Jp Jm
  have hS_jc : TauCeti.IsJordanCurve (sphere (0 : ℂ) 2) :=
    TauCeti.isJordanCurve_sphere 0 (by norm_num)
  have hC₁_sub : C₁ ⊆ ball (0 : ℂ) 2 := by
    have := TauCeti.jordanStrictlyEncloses_iff.mp henc
    rwa [TauCeti.jordanInside_sphere (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hdisj_CS : Disjoint C₁ (sphere (0 : ℂ) 2) :=
    disjoint_left.mpr fun _ hzC hzS ↦ notMem_ball_of_mem_sphere hzS (hC₁_sub hzC)
  have hγ₁p_sub : range γ₁p ⊆ C₁ := hγ₁_un ▸ subset_union_left
  have hγ₁m_sub : range γ₁m ⊆ C₁ := hγ₁_un ▸ subset_union_right
  have hγ₂p_sub : range γ₂p ⊆ sphere (0 : ℂ) 2 := hγ₂_un ▸ subset_union_left
  have hγ₂m_sub : range γ₂m ⊆ sphere (0 : ℂ) 2 := hγ₂_un ▸ subset_union_right
  let μ₁ : Path q₁ q₂ := α.symm.trans (γ₁p.trans β)
  let ν : Path p₁ p₂ := α.trans (γ₂m.trans β.symm)
  have hμ₁_range : range μ₁ = range α ∪ range γ₁p ∪ range β := by
    simp only [μ₁, Path.trans_range, Path.symm_range]; ext z; simp only [mem_union]; tauto
  have hJp_eq : range γ₂p ∪ range μ₁ = Jp := by
    rw [hμ₁_range]; ext z; simp only [Jp, mem_union]; tauto
  have hJm_eq : range γ₁m ∪ range ν = Jm := by
    simp only [ν, Path.trans_range, Path.symm_range]; ext z; simp only [Jm, mem_union]; tauto
  have hJm_eq' : range ν ∪ range γ₁m = Jm := (union_comm _ _).trans hJm_eq
  have hK₂_eq : range γ₁p ∪ range ν = range γ₂m ∪ range μ₁ := by
    rw [hμ₁_range]; simp only [ν, Path.trans_range, Path.symm_range]; ext z; simp only [mem_union]
    tauto
  have hν_inj : Injective ν := by
    have hγ₂m_β : range γ₂m ∩ range β.symm = {q₂} := by
      rw [Path.symm_range]; ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ hβS ▸ ⟨h2, hγ₂m_sub h1⟩,
        by rintro rfl; exact ⟨γ₂m.target_mem_range, β.target_mem_range⟩⟩
    have h23 := injective_trans_of_inter_eq_singleton hγ₂m_inj
      ((Path.injective_symm_iff _).mpr hβ_inj) hγ₂m_β
    refine injective_trans_of_inter_eq_singleton hα_inj h23 ?_
    rw [Path.trans_range, Path.symm_range]; ext z; constructor
    · rintro ⟨hzα, hzγ | hzβ⟩
      · exact hαS ▸ ⟨hzα, hγ₂m_sub hzγ⟩
      · exact (disjoint_left.mp hdisj hzα hzβ).elim
    · rintro rfl; exact ⟨α.target_mem_range, Or.inl γ₂m.source_mem_range⟩
  have hν_inter : ∀ {δ : Path p₁ p₂}, range δ ⊆ C₁ → range δ ∩ range ν = {p₁, p₂} := by
    intro δ hδC; simp only [ν, Path.trans_range, Path.symm_range]; ext z; constructor
    · rintro ⟨hzδ, hzα | hzγ | hzβ⟩
      · exact Or.inl (by have hm : z ∈ range α ∩ C₁ := ⟨hzα, hδC hzδ⟩; rwa [hαC] at hm)
      · exact (disjoint_left.mp hdisj_CS (hδC hzδ) (hγ₂m_sub hzγ)).elim
      · exact Or.inr (by have hm : z ∈ range β ∩ C₁ := ⟨hzβ, hδC hzδ⟩; rwa [hβC] at hm)
    · rintro (rfl | rfl)
      · exact ⟨δ.source_mem_range, Or.inl α.source_mem_range⟩
      · exact ⟨δ.target_mem_range, Or.inr (Or.inr β.source_mem_range)⟩
  have hν_triad : TauCeti.IsThetaTriad γ₁p γ₁m ν := TauCeti.isThetaTriad_iff.mpr
    ⟨hγ₁p_inj, hγ₁m_inj, hν_inj, hγ₁_in, hν_inter hγ₁m_sub, hν_inter hγ₁p_sub⟩
  have hcross₂ : γ₁m '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₁p ∪ range ν) \ (range γ₁p ∪ range ν) := by
    simpa only [hK₂_eq] using hγ₁m_in_K₂
  have hJp_jc : TauCeti.IsJordanCurve Jp := hJp_eq ▸ hμ₁_triad.isJordanCurve_union_left
  have hJm_jc : TauCeti.IsJordanCurve Jm := hJm_eq ▸ hν_triad.isJordanCurve_union_mid
  have hFH₁ : closedBall (0 : ℂ) 2 =
      TauCeti.filledHull Jp ∪ TauCeti.filledHull (range γ₂m ∪ range μ₁) := by
    have h := hμ₁_triad.filledHull_eq_union_of_crosscut hcross₁
    rw [hγ₂_un, TauCeti.filledHull_sphere (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact hJp_eq ▸ h
  have hFH₂ : TauCeti.filledHull (range γ₂m ∪ range μ₁) =
      TauCeti.filledHull C₁ ∪ TauCeti.filledHull Jm := by
    have h := hν_triad.filledHull_eq_union_of_crosscut hcross₂
    rwa [hK₂_eq, hγ₁_un, hJm_eq'] at h
  have hdisj_in₁ : Disjoint (TauCeti.jordanInside Jp)
      (TauCeti.jordanInside (range γ₂m ∪ range μ₁)) := by
    have h := hμ₁_triad.disjoint_inside_of_crosscut hcross₁
    rw [TauCeti.jordanInside_def, TauCeti.jordanInside_def]; exact hJp_eq ▸ h
  have hdisj_in₂ : Disjoint (TauCeti.jordanInside C₁) (TauCeti.jordanInside Jm) := by
    have h := hν_triad.disjoint_inside_of_crosscut hcross₂
    rw [hγ₁_un, hJm_eq'] at h; rwa [TauCeti.jordanInside_def, TauCeti.jordanInside_def]
  have hcut₁ : (ball (0 : ℂ) 2) \ range μ₁ =
      TauCeti.jordanInside Jp ∪ TauCeti.jordanInside (range γ₂m ∪ range μ₁) := by
    have h := hμ₁_triad.inside_sdiff_range_eq_union_of_crosscut hcross₁
    rw [hγ₂_un, ← TauCeti.jordanInside_def, TauCeti.jordanInside_sphere 0 (by norm_num)] at h
    rw [TauCeti.jordanInside_def, TauCeti.jordanInside_def]; exact hJp_eq ▸ h
  have hcut₂ : TauCeti.jordanInside (range γ₂m ∪ range μ₁) \ range γ₁m =
      TauCeti.jordanInside C₁ ∪ TauCeti.jordanInside Jm := by
    have h := hν_triad.inside_sdiff_range_eq_union_of_crosscut hcross₂
    rw [hK₂_eq, hγ₁_un, hJm_eq'] at h; simpa only [TauCeti.jordanInside_def] using h
  have hnot_in_C₁ : ∀ z, z ∈ range α ∪ range β ∪ sphere (0 : ℂ) 2 ∪ C₁ →
      z ∉ TauCeti.jordanInside C₁ := by
    intro z hz hzI
    have ⟨hzH, hznC⟩ := TauCeti.mem_jordanInside_iff.mp hzI
    rcases hz with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | hzS) | hzC
    · rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · have : t = 0 := Subtype.ext ht0.symm; subst this
        exact hznC (α.source.symm ▸ (hαC ▸ mem_singleton p₁ : p₁ ∈ range α ∩ C₁).2)
      · exact TauCeti.mem_jordanOutside_iff.mp (hα_out t ht0) hzH
    · rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · have : t = 0 := Subtype.ext ht0.symm; subst this
        exact hznC (β.source.symm ▸ (hβC ▸ mem_singleton p₂ : p₂ ∈ range β ∩ C₁).2)
      · exact TauCeti.mem_jordanOutside_iff.mp (hβ_out t ht0) hzH
    · have hB := henc.filledHull_subset_jordanInside h₁ hS_jc hzH
      rw [TauCeti.jordanInside_sphere 0 (by norm_num)] at hB
      exact notMem_ball_of_mem_sphere hzS hB
    · exact hznC hzC
  have hJp_sub_cl : TauCeti.filledHull Jp ⊆ closedBall (0 : ℂ) 2 \ TauCeti.jordanInside C₁ := by
    refine fun z hz ↦ ⟨hFH₁ ▸ Or.inl hz, fun hzI ↦ ?_⟩
    by_cases hzJ : z ∈ Jp
    · refine hnot_in_C₁ z ?_ hzI
      rcases hzJ with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (hγ₂p_sub h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (hγ₁p_sub h)
    · have hzK₂ : z ∈ TauCeti.jordanInside (range γ₂m ∪ range μ₁) \ range γ₁m := hcut₂ ▸ Or.inl hzI
      exact disjoint_left.mp hdisj_in₁ (TauCeti.mem_jordanInside_iff.mpr ⟨hz, hzJ⟩) hzK₂.1
  have hJm_sub_cl : TauCeti.filledHull Jm ⊆ closedBall (0 : ℂ) 2 \ TauCeti.jordanInside C₁ := by
    refine fun z hz ↦ ⟨hFH₁ ▸ Or.inr (hFH₂ ▸ Or.inr hz), fun hzI ↦ ?_⟩
    by_cases hzJ : z ∈ Jm
    · refine hnot_in_C₁ z ?_ hzI
      rcases hzJ with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (hγ₂m_sub h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (hγ₁m_sub h)
    · exact disjoint_left.mp hdisj_in₂ hzI (TauCeti.mem_jordanInside_iff.mpr ⟨hz, hzJ⟩)
  have hcl_eq : closure (TauCeti.jordanAnnulus C₁ (sphere 0 2)) =
      TauCeti.filledHull Jp ∪ TauCeti.filledHull Jm := by
    rw [henc.closure_jordanAnnulus h₁ hS_jc, TauCeti.filledHull_sphere 0 (by norm_num)]
    refine Subset.antisymm (fun z ⟨hzB, hznI⟩ ↦ ?_) (union_subset hJp_sub_cl hJm_sub_cl)
    rcases (hFH₁ ▸ hzB : z ∈ TauCeti.filledHull Jp ∪ TauCeti.filledHull (range γ₂m ∪ range μ₁))
      with hzJp | hzK₂
    · exact Or.inl hzJp
    · rcases (hFH₂ ▸ hzK₂ : z ∈ TauCeti.filledHull C₁ ∪ TauCeti.filledHull Jm) with hzC₁ | hzJm
      · have hzC : z ∈ C₁ := by_contra fun h ↦ hznI (TauCeti.mem_jordanInside_iff.mpr ⟨hzC₁, h⟩)
        rcases (hγ₁_un.symm ▸ hzC : z ∈ range γ₁p ∪ range γ₁m) with hp | hm
        · exact Or.inl (TauCeti.subset_filledHull (Or.inr hp))
        · exact Or.inr (TauCeti.subset_filledHull (Or.inr hm))
      · exact Or.inr hzJm
  have hdisj_inJp_K₂ : Disjoint (TauCeti.jordanInside Jp)
      (TauCeti.filledHull (range γ₂m ∪ range μ₁)) := disjoint_left.mpr fun z hzJp hzK₂ ↦ by
    by_cases hzB : z ∈ range γ₂m ∪ range μ₁
    · have hcut : z ∈ ball (0 : ℂ) 2 \ range μ₁ := hcut₁ ▸ Or.inl hzJp
      rcases hzB with hγ | hμ
      · exact notMem_ball_of_mem_sphere (hγ₂m_sub hγ) hcut.1
      · exact hcut.2 hμ
    · exact disjoint_left.mp hdisj_in₁ hzJp (TauCeti.mem_jordanInside_iff.mpr ⟨hzK₂, hzB⟩)
  have hdisj_inK₂_Jp : Disjoint (TauCeti.jordanInside (range γ₂m ∪ range μ₁))
      (TauCeti.filledHull Jp) := disjoint_left.mpr fun z hzK₂ hzJp ↦ by
    by_cases hzB : z ∈ Jp
    · have hcut : z ∈ ball (0 : ℂ) 2 \ range μ₁ := hcut₁ ▸ Or.inr hzK₂
      rcases (hJp_eq.symm ▸ hzB : z ∈ range γ₂p ∪ range μ₁) with hγ | hμ
      · exact notMem_ball_of_mem_sphere (hγ₂p_sub hγ) hcut.1
      · exact hcut.2 hμ
    · exact disjoint_right.mp hdisj_in₁ hzK₂ (TauCeti.mem_jordanInside_iff.mpr ⟨hzJp, hzB⟩)
  have hinter_eq : TauCeti.filledHull Jp ∩ TauCeti.filledHull Jm = range α ∪ range β := by
    refine Subset.antisymm (fun z ⟨hzJp, hzJm⟩ ↦ ?_) (subset_inter
      ((union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
        (subset_union_right.trans subset_union_left)).trans TauCeti.subset_filledHull)
      ((union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
        (subset_union_right.trans subset_union_left)).trans TauCeti.subset_filledHull))
    have hz_in_Jp : z ∈ Jp := by_contra fun hnot ↦
      disjoint_left.mp hdisj_inJp_K₂ (TauCeti.mem_jordanInside_iff.mpr ⟨hzJp, hnot⟩)
        (hFH₂.symm ▸ Or.inr hzJm)
    have hz_in_Jm : z ∈ Jm := by_contra fun hnot ↦ by
      have hcut : z ∈ TauCeti.jordanInside (range γ₂m ∪ range μ₁) \ range γ₁m :=
        hcut₂ ▸ Or.inr (TauCeti.mem_jordanInside_iff.mpr ⟨hzJm, hnot⟩)
      exact disjoint_left.mp hdisj_inK₂_Jp hcut.1 hzJp
    by_cases hzαβ : z ∈ range α ∪ range β
    · exact hzαβ
    · rcases hz_in_Jp with ((h | hγ₂p) | h) | hγ₁p
      · exact (hzαβ (Or.inl h)).elim
      · rcases hz_in_Jm with ((h | hγ₂m) | h) | hγ₁m
        · exact (hzαβ (Or.inl h)).elim
        · rcases (hγ₂_in ▸ ⟨hγ₂p, hγ₂m⟩ : z ∈ ({q₁, q₂} : Set ℂ)) with rfl | rfl
          · exact Or.inl α.target_mem_range
          · exact Or.inr β.target_mem_range
        · exact (hzαβ (Or.inr h)).elim
        · exact (disjoint_left.mp hdisj_CS (hγ₁m_sub hγ₁m) (hγ₂p_sub hγ₂p)).elim
      · exact (hzαβ (Or.inr h)).elim
      · rcases hz_in_Jm with ((h | hγ₂m) | h) | hγ₁m
        · exact (hzαβ (Or.inl h)).elim
        · exact (disjoint_left.mp hdisj_CS (hγ₁p_sub hγ₁p) (hγ₂m_sub hγ₂m)).elim
        · exact (hzαβ (Or.inr h)).elim
        · rcases (hγ₁_in ▸ ⟨hγ₁p, hγ₁m⟩ : z ∈ ({p₁, p₂} : Set ℂ)) with rfl | rfl
          · exact Or.inl α.source_mem_range
          · exact Or.inr β.source_mem_range
  refine ⟨hJp_jc, hJm_jc, hcl_eq, hinter_eq, ?_, ?_, ?_, ?_⟩
  · intro z hzJp; refine ⟨fun hzC ↦ ?_, fun hz ↦ hγ₁p_sub hz⟩
    rcases (hγ₁_un.symm ▸ hzC : z ∈ range γ₁p ∪ range γ₁m) with hp | hm
    · exact hp
    · by_cases hend : z ∈ ({p₁, p₂} : Set ℂ)
      · rcases hend with rfl | rfl
        · exact γ₁p.source_mem_range
        · exact γ₁p.target_mem_range
      · have hioo : z ∈ γ₁m '' Ioo (0 : I) 1 :=
          (Path.range_sdiff_endpoints_eq_image_Ioo hγ₁m_inj) ▸ ⟨hm, hend⟩
        exact (disjoint_left.mp hdisj_inK₂_Jp
          (TauCeti.mem_jordanInside_iff.mpr (hγ₁m_in_K₂ hioo)) hzJp).elim
  · intro z hzJp; refine ⟨fun hzS ↦ ?_, fun hz ↦ hγ₂p_sub hz⟩
    have hzJ : z ∈ Jp := by_contra fun hnot ↦ by
      have hcut : z ∈ ball (0 : ℂ) 2 \ range μ₁ :=
        hcut₁ ▸ Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hzJp, hnot⟩)
      exact notMem_ball_of_mem_sphere hzS hcut.1
    rcases hzJ with ((hα | hγ₂p) | hβ) | hγ₁p
    · exact (show z = q₁ by have hm : z ∈ range α ∩ sphere 0 2 := ⟨hα, hzS⟩; rwa [hαS] at hm) ▸
        γ₂p.source_mem_range
    · exact hγ₂p
    · exact (show z = q₂ by have hm : z ∈ range β ∩ sphere 0 2 := ⟨hβ, hzS⟩; rwa [hβS] at hm) ▸
        γ₂p.target_mem_range
    · exact (disjoint_left.mp hdisj_CS (hγ₁p_sub hγ₁p) hzS).elim
  · intro z hzJm; refine ⟨fun hzC ↦ ?_, fun hz ↦ hγ₁m_sub hz⟩
    have hzJ : z ∈ Jm := by_contra fun hnot ↦ by
      have hcut : z ∈ TauCeti.jordanInside (range γ₂m ∪ range μ₁) \ range γ₁m :=
        hcut₂ ▸ Or.inr (TauCeti.mem_jordanInside_iff.mpr ⟨hzJm, hnot⟩)
      have hsub : z ∈ ball (0 : ℂ) 2 \ range μ₁ := hcut₁ ▸ Or.inr hcut.1
      rcases (hγ₁_un.symm ▸ hzC : z ∈ range γ₁p ∪ range γ₁m) with hp | hm
      · exact hsub.2 (hμ₁_range ▸ Or.inl (Or.inr hp))
      · exact hcut.2 hm
    rcases hzJ with ((hα | hγ₂m) | hβ) | hγ₁m
    · exact (show z = p₁ by have hm : z ∈ range α ∩ C₁ := ⟨hα, hzC⟩; rwa [hαC] at hm) ▸
        γ₁m.source_mem_range
    · exact (disjoint_left.mp hdisj_CS hzC (hγ₂m_sub hγ₂m)).elim
    · exact (show z = p₂ by have hm : z ∈ range β ∩ C₁ := ⟨hβ, hzC⟩; rwa [hβC] at hm) ▸
        γ₁m.target_mem_range
    · exact hγ₁m
  · intro z hzJm; refine ⟨fun hzS ↦ ?_, fun hz ↦ hγ₂m_sub hz⟩
    have hzJ : z ∈ Jm := by_contra fun hnot ↦ by
      have hcut : z ∈ TauCeti.jordanInside (range γ₂m ∪ range μ₁) \ range γ₁m :=
        hcut₂ ▸ Or.inr (TauCeti.mem_jordanInside_iff.mpr ⟨hzJm, hnot⟩)
      have hsub : z ∈ ball (0 : ℂ) 2 \ range μ₁ := hcut₁ ▸ Or.inr hcut.1
      exact notMem_ball_of_mem_sphere hzS hsub.1
    rcases hzJ with ((hα | hγ₂m) | hβ) | hγ₁m
    · exact (show z = q₁ by have hm : z ∈ range α ∩ sphere 0 2 := ⟨hα, hzS⟩; rwa [hαS] at hm) ▸
        γ₂m.source_mem_range
    · exact hγ₂m
    · exact (show z = q₂ by have hm : z ∈ range β ∩ sphere 0 2 := ⟨hβ, hzS⟩; rwa [hβS] at hm) ▸
        γ₂m.target_mem_range
    · exact (disjoint_left.mp hdisj_CS (hγ₁m_sub hγ₁m) hzS).elim

private lemma exists_homeomorph_halfAnnulus
    {C₁ : Set ℂ} {p₁ q₁ p₂ q₂ : ℂ} {α : Path p₁ q₁} {β : Path p₂ q₂}
    {δ₁ : Path p₁ p₂} {δ₂ : Path q₁ q₂}
    (hdisj_CS : Disjoint C₁ (sphere (0 : ℂ) 2))
    (hα_inj : Injective α) (hβ_inj : Injective β) (hdisj : Disjoint (range α) (range β))
    (hαC : range α ∩ C₁ = {p₁}) (hβC : range β ∩ C₁ = {p₂})
    (hαS : range α ∩ sphere (0 : ℂ) 2 = {q₁}) (hβS : range β ∩ sphere (0 : ℂ) 2 = {q₂})
    (hδ₁i : Injective δ₁) (hδ₂i : Injective δ₂)
    (hδ₁C : range δ₁ ⊆ C₁) (hδ₂S : range δ₂ ⊆ sphere (0 : ℂ) 2)
    (hJ : TauCeti.IsJordanCurve (range α ∪ range δ₂ ∪ range β ∪ range δ₁)) :
    let J := range α ∪ range δ₂ ∪ range β ∪ range δ₁
    ∃ e : TauCeti.filledHull J ≃ₜ upperHalfAnnulus,
      (∀ t : I, (e ⟨α t, TauCeti.subset_filledHull
        (Or.inl (Or.inl (Or.inl (mem_range_self t))))⟩ : ℂ) = mRight t) ∧
      (∀ t : I, (e ⟨β t, TauCeti.subset_filledHull
        (Or.inl (Or.inr (mem_range_self t)))⟩ : ℂ) = mLeft t) ∧
      (∀ z : TauCeti.filledHull J, (z : ℂ) ∈ range δ₁ ↔ ‖(e z : ℂ)‖ = 1) ∧
      (∀ z : TauCeti.filledHull J, (z : ℂ) ∈ range δ₂ ↔ ‖(e z : ℂ)‖ = 2) ∧
      (∀ z : TauCeti.filledHull J, (e z : ℂ).im = 0 → (z : ℂ) ∈ range α ∪ range β) := by
  intro J
  have hαδ₂ : range α ∩ range δ₂ = {q₁} := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ hαS ▸ ⟨h1, hδ₂S h2⟩,
      by rintro rfl; exact ⟨α.target_mem_range, δ₂.source_mem_range⟩⟩
  have hδ₁β : range δ₁ ∩ range β = {p₂} := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ hβC ▸ ⟨h2, hδ₁C h1⟩,
      by rintro rfl; exact ⟨δ₁.target_mem_range, β.source_mem_range⟩⟩
  have hαδ₁ : range α ∩ range δ₁ = {p₁} := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ hαC ▸ ⟨h1, hδ₁C h2⟩,
      by rintro rfl; exact ⟨α.source_mem_range, δ₁.source_mem_range⟩⟩
  have hδ₂β : range δ₂ ∩ range β = {q₂} := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ hβS ▸ ⟨h2, hδ₂S h1⟩,
      by rintro rfl; exact ⟨δ₂.target_mem_range, β.target_mem_range⟩⟩
  obtain ⟨b, hbα, hbδ₂, hbβ, hbδ₁⟩ := exists_homeomorph_quadLoop hα_inj hδ₂i hβ_inj hδ₁i
    mRight_injective mOuterU_injective mLeft_injective mInnerU_injective
    hαδ₂ hδ₁β hdisj (hdisj_CS.symm.mono hδ₂S hδ₁C) hαδ₁ hδ₂β
    mRight_inter_mOuterU mInnerU_inter_mLeft disjoint_mRight_mLeft disjoint_mOuterU_mInnerU
    mRight_inter_mInnerU mOuterU_inter_mLeft
  obtain ⟨e0, he0⟩ :=
    exists_homeomorph_filledHull_of_boundary_homeomorph hJ isJordanCurve_upperBoundary b
  let e : TauCeti.filledHull J ≃ₜ upperHalfAnnulus :=
    e0.trans (Homeomorph.setCongr filledHull_upperBoundary_eq)
  have he_bd : ∀ z : J, (e ⟨z, TauCeti.subset_filledHull z.2⟩ : ℂ) = b z := he0
  have he_mem_bd (z : TauCeti.filledHull J) (hmem : (e z : ℂ) ∈ upperBoundary) : (z : ℂ) ∈ J :=
    let w : J := b.symm ⟨e z, hmem⟩
    have heq : (e ⟨w, TauCeti.subset_filledHull w.2⟩ : ℂ) = e z :=
      (he_bd w).trans (congrArg Subtype.val (b.apply_symm_apply ⟨e z, hmem⟩))
    (congrArg Subtype.val (e.injective (Subtype.ext heq))) ▸ w.2
  have pull {z : TauCeti.filledHull J} (hzJ : (z : ℂ) ∈ J) {x : ℂ} (hxJ : x ∈ J)
      (h : (b ⟨x, hxJ⟩ : ℂ) = e z) : x = z :=
    congrArg Subtype.val (b.injective (Subtype.ext (h.trans (he_bd ⟨z, hzJ⟩))))
  refine ⟨e, fun t ↦ (he_bd _).trans (hbα t), fun t ↦ (he_bd _).trans (hbβ t),
    fun z ↦ ⟨fun ⟨t, ht⟩ ↦ by
        have h1 : (e z : ℂ) = mInnerU t := by
          have hz : z = ⟨δ₁ t, TauCeti.subset_filledHull (Or.inr (mem_range_self t))⟩ :=
            Subtype.ext ht.symm
          rw [hz, he_bd ⟨δ₁ t, Or.inr (mem_range_self t)⟩, hbδ₁ t]
        rw [h1]; exact (mem_range_mInnerU_iff.mp (mem_range_self t)).1,
      fun hn ↦ let ⟨t, ht⟩ := mem_range_mInnerU_iff.mpr ⟨hn, (e z).2.2⟩
        (pull (he_mem_bd z (Or.inr ⟨t, ht⟩)) (Or.inr (mem_range_self t))
          ((hbδ₁ t).trans ht)).symm ▸ mem_range_self t⟩,
    fun z ↦ ⟨fun ⟨t, ht⟩ ↦ by
        have h1 : (e z : ℂ) = mOuterU t := by
          have hz : z = ⟨δ₂ t, TauCeti.subset_filledHull
              (Or.inl (Or.inl (Or.inr (mem_range_self t))))⟩ := Subtype.ext ht.symm
          rw [hz, he_bd ⟨δ₂ t, Or.inl (Or.inl (Or.inr (mem_range_self t)))⟩, hbδ₂ t]
        rw [h1]; exact (mem_range_mOuterU_iff.mp (mem_range_self t)).1,
      fun hn ↦ let ⟨t, ht⟩ := mem_range_mOuterU_iff.mpr ⟨hn, (e z).2.2⟩
        (pull (he_mem_bd z (Or.inl (Or.inl (Or.inr ⟨t, ht⟩))))
          (Or.inl (Or.inl (Or.inr (mem_range_self t)))) ((hbδ₂ t).trans ht)).symm ▸
          mem_range_self t⟩,
    fun z him0 ↦ by
      have ⟨hn1, hn2⟩ := Complex.mem_closedAnnulus.mp (e z).2.1
      rw [norm_eq_abs_re_of_im_zero him0] at hn1 hn2
      have hRL : (e z : ℂ) ∈ range mRight ∪ range mLeft := (le_or_gt 0 (e z : ℂ).re).elim
        (fun hre ↦ by rw [abs_of_nonneg hre] at hn1 hn2
                      exact Or.inl (mem_range_mRight_iff.mpr ⟨hn1, hn2, him0⟩))
        (fun hre ↦ by rw [abs_of_neg hre] at hn1 hn2
                      exact Or.inr (mem_range_mLeft_iff.mpr ⟨by linarith, by linarith, him0⟩))
      have hzJ := he_mem_bd z (hRL.elim (fun h ↦ Or.inl (Or.inl (Or.inl h)))
        (fun h ↦ Or.inl (Or.inr h)))
      exact hRL.elim
        (fun ⟨t, ht⟩ ↦ Or.inl ((pull hzJ (Or.inl (Or.inl (Or.inl (mem_range_self t))))
          ((hbα t).trans ht)).symm ▸ mem_range_self t))
        (fun ⟨t, ht⟩ ↦ Or.inr ((pull hzJ (Or.inl (Or.inr (mem_range_self t)))
          ((hbβ t).trans ht)).symm ▸ mem_range_self t))⟩

private lemma exists_homeomorph_closure_jordanAnnulus_sphere_two
    {C₁ : Set ℂ} (h₁ : TauCeti.IsJordanCurve C₁)
    (henc : TauCeti.JordanStrictlyEncloses C₁ (sphere 0 2)) :
    ∃ h : closure (TauCeti.jordanAnnulus C₁ (sphere 0 2)) ≃ₜ Complex.closedAnnulus 1 2,
      (∀ z : closure (TauCeti.jordanAnnulus C₁ (sphere 0 2)), (z : ℂ) ∈ C₁ ↔ ‖(h z : ℂ)‖ = 1) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₁ (sphere 0 2)),
        (z : ℂ) ∈ sphere (0 : ℂ) 2 ↔ ‖(h z : ℂ)‖ = 2) := by
  have hS_jc : TauCeti.IsJordanCurve (sphere (0 : ℂ) 2) :=
    TauCeti.isJordanCurve_sphere 0 (by norm_num)
  have hC₁_sub : C₁ ⊆ ball (0 : ℂ) 2 := by
    have := TauCeti.jordanStrictlyEncloses_iff.mp henc
    rwa [TauCeti.jordanInside_sphere (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hdisj_CS : Disjoint C₁ (sphere (0 : ℂ) 2) :=
    disjoint_left.mpr fun _ hzC hzS ↦ notMem_ball_of_mem_sphere hzS (hC₁_sub hzC)
  obtain ⟨p₁, q₁, p₂, q₂, α, β, hp₁C, hp₂C, hp₁₂, hq₁S, hq₂S, hq₁₂,
    hα_inj, hβ_inj, hdisj, hαC, hβC, hαS, hβS, hα_ball, hβ_ball, hα_out, hβ_out⟩ :=
    exists_horizontal_crosscuts h₁ henc
  obtain ⟨γ₁p, γ₁m, hγ₁p_inj, hγ₁m_inj, hγ₁_un, hγ₁_in⟩ :=
    exists_pair_paths_of_isJordanCurve h₁ hp₁C hp₂C hp₁₂
  obtain ⟨γ₂a, γ₂b, hγ₂a_inj, hγ₂b_inj, hγ₂_un0, hγ₂_in0⟩ :=
    exists_pair_paths_of_isJordanCurve hS_jc hq₁S hq₂S hq₁₂
  have hγ₁p_sub : range γ₁p ⊆ C₁ := hγ₁_un ▸ subset_union_left
  have hγ₁m_sub : range γ₁m ⊆ C₁ := hγ₁_un ▸ subset_union_right
  let μ₁ : Path q₁ q₂ := α.symm.trans (γ₁p.trans β)
  have hμ₁_range : range μ₁ = range α ∪ range γ₁p ∪ range β := by
    simp only [μ₁, Path.trans_range, Path.symm_range]; ext z; simp only [mem_union]; tauto
  have hμ₁_inj : Injective μ₁ := by
    have hγ₁p_β : range γ₁p ∩ range β = {p₂} := by
      ext z; exact ⟨fun ⟨h1, h2⟩ ↦ hβC ▸ ⟨h2, hγ₁p_sub h1⟩,
        by rintro rfl; exact ⟨γ₁p.target_mem_range, β.source_mem_range⟩⟩
    refine injective_trans_of_inter_eq_singleton ((Path.injective_symm_iff _).mpr hα_inj)
      (injective_trans_of_inter_eq_singleton hγ₁p_inj hβ_inj hγ₁p_β) ?_
    rw [Path.symm_range, Path.trans_range]; ext z; refine ⟨?_, by rintro rfl; exact
      ⟨α.source_mem_range, Or.inl γ₁p.source_mem_range⟩⟩
    rintro ⟨hzα, hzγ | hzβ⟩
    · exact hαC ▸ ⟨hzα, hγ₁p_sub hzγ⟩
    · exact (disjoint_left.mp hdisj hzα hzβ).elim
  have hμ₁_inter {δ : Path q₁ q₂} (hδS : range δ ⊆ sphere (0 : ℂ) 2) :
      range δ ∩ range μ₁ = {q₁, q₂} := by
    rw [hμ₁_range]; ext z; constructor
    · rintro ⟨hzδ, (hzα | hzγ) | hzβ⟩
      · exact Or.inl (by have hm : z ∈ range α ∩ sphere 0 2 := ⟨hzα, hδS hzδ⟩; rwa [hαS] at hm)
      · exact (disjoint_left.mp hdisj_CS (hγ₁p_sub hzγ) (hδS hzδ)).elim
      · exact Or.inr (by have hm : z ∈ range β ∩ sphere 0 2 := ⟨hzβ, hδS hzδ⟩; rwa [hβS] at hm)
    · rintro (rfl | rfl)
      · exact ⟨δ.source_mem_range, Or.inl (Or.inl α.target_mem_range)⟩
      · exact ⟨δ.target_mem_range, Or.inr β.target_mem_range⟩
  have htriad0 : TauCeti.IsThetaTriad γ₂a μ₁ γ₂b := TauCeti.isThetaTriad_iff.mpr
    ⟨hγ₂a_inj, hμ₁_inj, hγ₂b_inj, hμ₁_inter (hγ₂_un0 ▸ subset_union_left),
      (inter_comm _ _).trans (hμ₁_inter (hγ₂_un0 ▸ subset_union_right)), hγ₂_in0⟩
  have hcross0 : μ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₂a ∪ range γ₂b) \ (range γ₂a ∪ range γ₂b) := by
    rw [hγ₂_un0, ← TauCeti.jordanInside_def, TauCeti.jordanInside_sphere 0 (by norm_num),
      ← Path.range_sdiff_endpoints_eq_image_Ioo hμ₁_inj, hμ₁_range]
    rintro z ⟨(⟨t, rfl⟩ | hγ) | ⟨t, rfl⟩, hnot⟩
    · exact hα_ball t (lt_of_le_of_ne t.2.2 fun ht1 ↦ hnot (Or.inl (ht1 ▸ α.target)))
    · exact hC₁_sub (hγ₁p_sub hγ)
    · exact hβ_ball t (lt_of_le_of_ne t.2.2 fun ht1 ↦ hnot (Or.inr (ht1 ▸ β.target)))
  have hγ₁m_or : γ₁m '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₂a ∪ range μ₁) \ (range γ₂a ∪ range μ₁) ∨
      γ₁m '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₂b ∪ range μ₁) \ (range γ₂b ∪ range μ₁) := by
    refine (isPreconnected_Ioo.image γ₁m γ₁m.continuous.continuousOn).subset_or_subset
      htriad0.isJordanCurve_union_left.isClosed.isOpen_filledHull_sdiff
      htriad0.symm₂₃.isJordanCurve_union_mid.isClosed.isOpen_filledHull_sdiff
      (htriad0.disjoint_inside_of_crosscut hcross0) ?_
    rw [← htriad0.inside_sdiff_range_eq_union_of_crosscut hcross0, hγ₂_un0,
      ← TauCeti.jordanInside_def, TauCeti.jordanInside_sphere 0 (by norm_num),
      ← Path.range_sdiff_endpoints_eq_image_Ioo hγ₁m_inj]
    rintro z ⟨hzγ, hnot⟩; refine ⟨hC₁_sub (hγ₁m_sub hzγ), fun hzμ ↦ ?_⟩
    rw [hμ₁_range] at hzμ; rcases hzμ with (hzα | hzγp) | hzβ
    · exact hnot (Or.inl (by have hm : z ∈ range α ∩ C₁ := ⟨hzα, hγ₁m_sub hzγ⟩; rwa [hαC] at hm))
    · exact hnot (hγ₁_in ▸ ⟨hzγp, hzγ⟩)
    · exact hnot (Or.inr (by have hm : z ∈ range β ∩ C₁ := ⟨hzβ, hγ₁m_sub hzγ⟩; rwa [hβC] at hm))
  obtain ⟨γ₂p, γ₂m, hγ₂p_inj, hγ₂m_inj, hγ₂_un, hγ₂_in, htriad, hcross, hγ₁m_in⟩ :
      ∃ (γ₂p γ₂m : Path q₁ q₂), Injective γ₂p ∧ Injective γ₂m ∧
        range γ₂p ∪ range γ₂m = sphere (0 : ℂ) 2 ∧ range γ₂p ∩ range γ₂m = {q₁, q₂} ∧
        TauCeti.IsThetaTriad γ₂p μ₁ γ₂m ∧
        (μ₁ '' Ioo (0 : I) 1 ⊆
          TauCeti.filledHull (range γ₂p ∪ range γ₂m) \ (range γ₂p ∪ range γ₂m)) ∧
        (γ₁m '' Ioo (0 : I) 1 ⊆
          TauCeti.filledHull (range γ₂m ∪ range μ₁) \ (range γ₂m ∪ range μ₁)) := hγ₁m_or.elim
    (fun hA ↦ ⟨γ₂b, γ₂a, hγ₂b_inj, hγ₂a_inj, union_comm _ _ ▸ hγ₂_un0, inter_comm _ _ ▸ hγ₂_in0,
      htriad0.symm₁₃, by simpa only [union_comm (range γ₂b) (range γ₂a)] using hcross0, hA⟩)
    (fun hB ↦ ⟨γ₂a, γ₂b, hγ₂a_inj, hγ₂b_inj, hγ₂_un0, hγ₂_in0, htriad0, hcross0, hB⟩)
  let Jp := range α ∪ range γ₂p ∪ range β ∪ range γ₁p
  let Jm := range α ∪ range γ₂m ∪ range β ∪ range γ₁m
  obtain ⟨hJp_jc, hJm_jc, hcl_eq, hinter_eq, hJpC, hJpS, hJmC, hJmS⟩ :=
    double_theta_oriented h₁ henc hα_inj hβ_inj hdisj hαC hβC hαS hβS hα_out hβ_out hγ₁p_inj
      hγ₁m_inj hγ₁_un hγ₁_in hγ₂m_inj hγ₂_un hγ₂_in htriad hcross hγ₁m_in
  obtain ⟨ep, hep_α, hep_β, hep_1, hep_2, hep_im⟩ := exists_homeomorph_halfAnnulus hdisj_CS hα_inj
    hβ_inj hdisj hαC hβC hαS hβS hγ₁p_inj hγ₂p_inj hγ₁p_sub (hγ₂_un ▸ subset_union_left) hJp_jc
  obtain ⟨em0, hem0_α, hem0_β, hem0_1, hem0_2, -⟩ := exists_homeomorph_halfAnnulus hdisj_CS hα_inj
    hβ_inj hdisj hαC hβC hαS hβS hγ₁m_inj hγ₂m_inj hγ₁m_sub (hγ₂_un ▸ subset_union_right) hJm_jc
  let em := em0.trans upperToLowerHalfAnnulus
  have hem_norm (z) : ‖(em z : ℂ)‖ = ‖(em0 z : ℂ)‖ := Complex.norm_conj (em0 z)
  obtain ⟨eg, heg_L, heg_R⟩ := exists_homeomorph_union_of_agree
    hJp_jc.isCompact_filledHull hJm_jc.isCompact_filledHull ep em
    (fun z hzJp hzJm ↦ by
      rcases (hinter_eq ▸ ⟨hzJp, hzJm⟩ : z ∈ range α ∪ range β) with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · change (ep _ : ℂ) = Complex.conjCLE (em0 _)
        rw [hep_α t, hem0_α t]; exact (Complex.conj_ofReal _).symm
      · change (ep _ : ℂ) = Complex.conjCLE (em0 _)
        rw [hep_β t, hem0_β t]; exact (Complex.conj_ofReal _).symm)
    (fun z hzJp hzL ↦ (hinter_eq.symm ▸ hep_im ⟨z, hzJp⟩ (le_antisymm hzL.2 (ep ⟨z, hzJp⟩).2.2)).2)
  have hH_union : upperHalfAnnulus ∪ lowerHalfAnnulus = Complex.closedAnnulus 1 2 := by
    ext w; exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1),
      fun hw ↦ (le_total 0 w.im).elim (fun h ↦ Or.inl ⟨hw, h⟩) (fun h ↦ Or.inr ⟨hw, h⟩)⟩
  let h : closure (TauCeti.jordanAnnulus C₁ (sphere 0 2)) ≃ₜ Complex.closedAnnulus 1 2 :=
    (Homeomorph.setCongr hcl_eq).trans (eg.trans (Homeomorph.setCongr hH_union))
  refine ⟨h, fun z ↦ by
      rcases (hcl_eq ▸ z.2 : (z : ℂ) ∈ TauCeti.filledHull Jp ∪ TauCeti.filledHull Jm) with hz | hz
      · rw [show (h z : ℂ) = ep ⟨z, hz⟩ from heg_L z hz, hJpC z hz]; exact hep_1 ⟨z, hz⟩
      · rw [show (h z : ℂ) = em ⟨z, hz⟩ from heg_R z hz, hem_norm, hJmC z hz]; exact hem0_1 ⟨z, hz⟩,
    fun z ↦ by
      rcases (hcl_eq ▸ z.2 : (z : ℂ) ∈ TauCeti.filledHull Jp ∪ TauCeti.filledHull Jm) with hz | hz
      · rw [show (h z : ℂ) = ep ⟨z, hz⟩ from heg_L z hz, hJpS z hz]; exact hep_2 ⟨z, hz⟩
      · rw [show (h z : ℂ) = em ⟨z, hz⟩ from heg_R z hz, hem_norm, hJmS z hz]; exact hem0_2 ⟨z, hz⟩⟩

end HorizontalCrosscutsAndSplitting

/-! ### Planar Jordan annulus straightening, boundary gluing, and nested collar chains -/

section MainTheorems

/-- **Planar Jordan annulus straightening.** Given two strictly nested planar Jordan curves
`C₁, C₂ ⊆ ℂ` (`C₁ ⊆ jordanInside C₂`) and radii `0 < r₁ < r₂`, the closure of the Jordan annulus
`TauCeti.jordanAnnulus C₁ C₂` is homeomorphic to `Complex.closedAnnulus r₁ r₂`, sending `C₁` onto
the inner circle of radius `r₁` and `C₂` onto the outer circle of radius `r₂`. -/
public theorem exists_homeomorph_closure_jordanAnnulus_closedAnnulus
    {C₁ C₂ : Set ℂ} (h₁ : TauCeti.IsJordanCurve C₁) (h₂ : TauCeti.IsJordanCurve C₂)
    (henc : TauCeti.JordanStrictlyEncloses C₁ C₂) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ h : closure (TauCeti.jordanAnnulus C₁ C₂) ≃ₜ Complex.closedAnnulus r₁ r₂,
      (∀ z : closure (TauCeti.jordanAnnulus C₁ C₂), (z : ℂ) ∈ C₁ ↔ ‖(h z : ℂ)‖ = r₁) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₁ C₂), (z : ℂ) ∈ C₂ ↔ ‖(h z : ℂ)‖ = r₂) := by
  obtain ⟨φ, hφS, -, -⟩ := h₂.exists_homeomorph_image_sphere
  let s₂ : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  let ψ : ℂ ≃ₜ ℂ := φ.symm.trans s₂
  have hψC₂ : ψ '' C₂ = sphere (0 : ℂ) 2 := by
    have hff : φ.symm '' (φ '' sphere (0 : ℂ) 1) = sphere (0 : ℂ) 1 := by ext z; simp
    have himg : ψ '' C₂ = s₂ '' (φ.symm '' C₂) := by ext z; simp [ψ, Homeomorph.trans_apply]
    rw [himg, ← hφS, hff]; ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      change ‖(2 : ℝ) • w‖ = 2; rw [norm_smul, hw]; norm_num
    · intro hz; refine ⟨(2 : ℝ)⁻¹ • z, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm] at hz ⊢; rw [norm_smul, hz]; norm_num
      · change (2 : ℝ) • ((2 : ℝ)⁻¹ • z) = z; rw [smul_smul]; norm_num
  have h₁' : TauCeti.IsJordanCurve (ψ '' C₁) := h₁.image_homeomorph ψ
  have henc' : TauCeti.JordanStrictlyEncloses (ψ '' C₁) (sphere (0 : ℂ) 2) :=
    hψC₂ ▸ (TauCeti.jordanStrictlyEncloses_image_homeomorph_iff ψ).mpr henc
  obtain ⟨h0, h0₁, h0₂⟩ := exists_homeomorph_closure_jordanAnnulus_sphere_two h₁' henc'
  have hcl_img : ψ '' closure (TauCeti.jordanAnnulus C₁ C₂) =
      closure (TauCeti.jordanAnnulus (ψ '' C₁) (sphere (0 : ℂ) 2)) := by
    rw [ψ.image_closure, TauCeti.image_jordanAnnulus_homeomorph, hψC₂]
  let eψ := (ψ.image _).trans (Homeomorph.setCongr hcl_img)
  let rad := radialAnnulusHomeomorph hr₁ hr₁₂
  let h := eψ.trans (h0.trans rad)
  have hsub : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  refine ⟨h, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hnorm := norm_radialAnnulusHomeomorph hr₁ hr₁₂ (h0 (eψ z))
    rw [show ‖(h z : ℂ)‖ = r₁ ↔ ‖(h0 (eψ z) : ℂ)‖ = 1 from by
      change ‖(rad (h0 (eψ z)) : ℂ)‖ = r₁ ↔ _; rw [hnorm]; constructor <;> intro hm <;> nlinarith,
      ← h0₁ (eψ z)]
    exact ψ.injective.mem_set_image.symm
  · have hnorm := norm_radialAnnulusHomeomorph hr₁ hr₁₂ (h0 (eψ z))
    rw [show ‖(h z : ℂ)‖ = r₂ ↔ ‖(h0 (eψ z) : ℂ)‖ = 2 from by
      change ‖(rad (h0 (eψ z)) : ℂ)‖ = r₂ ↔ _; rw [hnorm]; constructor <;> intro hm <;> nlinarith,
      ← h0₂ (eψ z)]
    change (z : ℂ) ∈ C₂ ↔ ψ z ∈ sphere 0 2
    rw [← hψC₂]; exact ψ.injective.mem_set_image.symm

private lemma closure_jordanAnnulus_subset_of_encloses {C₁ C₂ C₃ : Set ℂ}
    (h₂ : TauCeti.IsJordanCurve C₂) (h₃ : TauCeti.IsJordanCurve C₃)
    (h₂₃ : TauCeti.JordanStrictlyEncloses C₂ C₃) :
    closure (TauCeti.jordanAnnulus C₁ C₂) ⊆ closure (TauCeti.jordanAnnulus C₁ C₃) :=
  closure_mono fun _ hw ↦ TauCeti.mem_jordanAnnulus_iff.mpr
    ⟨h₂₃.filledHull_subset_jordanInside h₂ h₃
      (TauCeti.jordanInside_subset_filledHull C₂ (TauCeti.mem_jordanAnnulus_iff.mp hw).1),
      (TauCeti.mem_jordanAnnulus_iff.mp hw).2⟩

private lemma jordanStrictlyEncloses_chain_trans {n : ℕ} {C : Fin (n + 1) → Set ℂ}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (henc : ∀ i : Fin n, TauCeti.JordanStrictlyEncloses (C i.castSucc) (C i.succ)) :
    ∀ {i j : Fin (n + 1)}, i < j → TauCeti.JordanStrictlyEncloses (C i) (C j) := by
  intro i j hij
  induction j using Fin.induction with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ k ih =>
    rcases lt_or_eq_of_le (show i ≤ k.castSucc from Nat.lt_succ_iff.mp hij) with hik | rfl
    · exact (ih hik).trans (hC k.castSucc) (hC k.succ) (henc k)
    · exact henc k

/-- **Two-annulus boundary-matching gluing.** Given three strictly nested planar Jordan curves
`C₁ ⊆ Int(C₂)` and `C₂ ⊆ Int(C₃)`, strictly increasing radii `0 < r₁ < r₂ < r₃`, and two annulus
straightening homeomorphisms `e₁ : closure (jordanAnnulus C₁ C₂) ≃ₜ closedAnnulus r₁ r₂` and
`e₂ : closure (jordanAnnulus C₂ C₃) ≃ₜ closedAnnulus r₂ r₃` matching boundary circles, adjusting
`e₂` on the outer annulus via the radial extension of the mismatch homeomorphism on `sphere 0 1`
glues them to `e : closure (jordanAnnulus C₁ C₃) ≃ₜ closedAnnulus r₁ r₃` extending `e₁` on the inner
annulus and carrying `C₁, C₂, C₃` onto circles of radii `r₁, r₂, r₃`. -/
public theorem exists_homeomorph_closure_jordanAnnulus_glue
    {C₁ C₂ C₃ : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve C₁) (h₂ : TauCeti.IsJordanCurve C₂) (h₃ : TauCeti.IsJordanCurve C₃)
    (h₁₂ : TauCeti.JordanStrictlyEncloses C₁ C₂) (h₂₃ : TauCeti.JordanStrictlyEncloses C₂ C₃)
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (e₁ : closure (TauCeti.jordanAnnulus C₁ C₂) ≃ₜ Complex.closedAnnulus r₁ r₂)
    (he₁₁ : ∀ z : closure (TauCeti.jordanAnnulus C₁ C₂), (z : ℂ) ∈ C₁ ↔ ‖(e₁ z : ℂ)‖ = r₁)
    (he₁₂ : ∀ z : closure (TauCeti.jordanAnnulus C₁ C₂), (z : ℂ) ∈ C₂ ↔ ‖(e₁ z : ℂ)‖ = r₂)
    (e₂ : closure (TauCeti.jordanAnnulus C₂ C₃) ≃ₜ Complex.closedAnnulus r₂ r₃)
    (he₂₂ : ∀ z : closure (TauCeti.jordanAnnulus C₂ C₃), (z : ℂ) ∈ C₂ ↔ ‖(e₂ z : ℂ)‖ = r₂)
    (he₂₃ : ∀ z : closure (TauCeti.jordanAnnulus C₂ C₃), (z : ℂ) ∈ C₃ ↔ ‖(e₂ z : ℂ)‖ = r₃) :
    ∃ e : closure (TauCeti.jordanAnnulus C₁ C₃) ≃ₜ Complex.closedAnnulus r₁ r₃,
      (∀ z : closure (TauCeti.jordanAnnulus C₁ C₂),
        ∀ hz : (z : ℂ) ∈ closure (TauCeti.jordanAnnulus C₁ C₃), (e ⟨z, hz⟩ : ℂ) = e₁ z) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₁ C₃), (z : ℂ) ∈ C₁ ↔ ‖(e z : ℂ)‖ = r₁) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₁ C₃), (z : ℂ) ∈ C₂ ↔ ‖(e z : ℂ)‖ = r₂) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₁ C₃), (z : ℂ) ∈ C₃ ↔ ‖(e z : ℂ)‖ = r₃) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have h₁₃ : TauCeti.JordanStrictlyEncloses C₁ C₃ := h₁₂.trans h₂ h₃ h₂₃
  let A₁₂ := closure (TauCeti.jordanAnnulus C₁ C₂)
  let A₂₃ := closure (TauCeti.jordanAnnulus C₂ C₃)
  let A₁₃ := closure (TauCeti.jordanAnnulus C₁ C₃)
  have hA₁₂_eq : A₁₂ = TauCeti.filledHull C₂ \ TauCeti.jordanInside C₁ :=
    h₁₂.closure_jordanAnnulus h₁ h₂
  have hA₂₃_eq : A₂₃ = TauCeti.filledHull C₃ \ TauCeti.jordanInside C₂ :=
    h₂₃.closure_jordanAnnulus h₂ h₃
  have hA₁₃_eq : A₁₃ = TauCeti.filledHull C₃ \ TauCeti.jordanInside C₁ :=
    h₁₃.closure_jordanAnnulus h₁ h₃
  have hC₁_sub_I₂ := h₁₂.filledHull_subset_jordanInside h₁ h₂
  have hC₂_sub_I₃ := h₂₃.filledHull_subset_jordanInside h₂ h₃
  have hC₂_sub_A₁₂ : C₂ ⊆ A₁₂ := fun z hz ↦ hA₁₂_eq ▸ ⟨TauCeti.subset_filledHull hz, fun hzI ↦
    (TauCeti.mem_jordanInside_iff.mp (hC₁_sub_I₂ (TauCeti.mem_jordanInside_iff.mp hzI).1)).2 hz⟩
  have hC₂_sub_A₂₃ : C₂ ⊆ A₂₃ := fun z hz ↦ hA₂₃_eq ▸
    ⟨TauCeti.jordanInside_subset_filledHull C₃ (TauCeti.jordanStrictlyEncloses_iff.mp h₂₃ hz),
      fun hzI ↦ (TauCeti.mem_jordanInside_iff.mp hzI).2 hz⟩
  have hA_union : A₁₂ ∪ A₂₃ = A₁₃ := by
    rw [hA₁₂_eq, hA₂₃_eq, hA₁₃_eq]; ext z; constructor
    · rintro (⟨hH₂, hnI₁⟩ | ⟨hH₃, hnI₂⟩)
      · exact ⟨TauCeti.jordanInside_subset_filledHull C₃ (hC₂_sub_I₃ hH₂), hnI₁⟩
      · exact ⟨hH₃, fun hzI₁ ↦ hnI₂ (hC₁_sub_I₂ (TauCeti.mem_jordanInside_iff.mp hzI₁).1)⟩
    · rintro ⟨hH₃, hnI₁⟩
      exact (em (z ∈ TauCeti.filledHull C₂)).elim (fun h ↦ Or.inl ⟨h, hnI₁⟩)
        (fun h ↦ Or.inr ⟨hH₃, fun hzI₂ ↦ h (TauCeti.mem_jordanInside_iff.mp hzI₂).1⟩)
  have hA_inter : A₁₂ ∩ A₂₃ = C₂ := by
    rw [hA₁₂_eq, hA₂₃_eq]; ext z; refine ⟨fun ⟨⟨hH₂, _⟩, ⟨_, hnI₂⟩⟩ ↦
      by_contra fun h ↦ hnI₂ (TauCeti.mem_jordanInside_iff.mpr ⟨hH₂, h⟩),
      fun hz ↦ ⟨hA₁₂_eq ▸ hC₂_sub_A₁₂ hz, hA₂₃_eq ▸ hC₂_sub_A₂₃ hz⟩⟩
  have hR_union : Complex.closedAnnulus r₁ r₂ ∪ Complex.closedAnnulus r₂ r₃ =
      Complex.closedAnnulus r₁ r₃ := by
    ext w; simp only [mem_union, Complex.mem_closedAnnulus]; refine ⟨?_, fun ⟨h1, h2⟩ ↦
      (le_total ‖w‖ r₂).elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩)⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  obtain ⟨s₁, hs₁⟩ := exists_boundaryCircleHomeomorph h₂.isCompact hr₂ hr₁₂.le le_rfl
    hC₂_sub_A₁₂ e₁ he₁₂
  obtain ⟨s₂, hs₂⟩ := exists_boundaryCircleHomeomorph h₂.isCompact hr₂ le_rfl hr₂₃.le
    hC₂_sub_A₂₃ e₂ he₂₂
  let τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := s₂.symm.trans s₁
  let R : ℂ ≃ₜ ℂ := Homeomorph.radialExtension τ
  let e₂' : A₂₃ ≃ₜ Complex.closedAnnulus r₂ r₃ :=
    e₂.trans (R.subtype fun w ↦ by simp [R, Complex.mem_closedAnnulus])
  have he₂'_norm (z : A₂₃) : ‖(e₂' z : ℂ)‖ = ‖(e₂ z : ℂ)‖ := Homeomorph.norm_radialExtension τ _
  have hcomp₁₂ : IsCompact A₁₂ :=
    h₂.isCompact_filledHull.of_isClosed_subset isClosed_closure (hA₁₂_eq ▸ sdiff_subset)
  have hcomp₂₃ : IsCompact A₂₃ :=
    h₃.isCompact_filledHull.of_isClosed_subset isClosed_closure (hA₂₃_eq ▸ sdiff_subset)
  obtain ⟨eg, heg_L, heg_R⟩ := exists_homeomorph_union_of_agree hcomp₁₂ hcomp₂₃ e₁ e₂'
    (fun x hx1 hx2 ↦ by
      have hxC₂ : x ∈ C₂ := hA_inter ▸ ⟨hx1, hx2⟩
      let u : sphere (0 : ℂ) 1 := s₂ ⟨x, hxC₂⟩
      have hu : r₂ • (u : ℂ) = e₂ ⟨x, hx2⟩ := by
        rw [show (u : ℂ) = r₂⁻¹ • (e₂ ⟨x, hx2⟩ : ℂ) from hs₂ ⟨x, hxC₂⟩,
          smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul]
      change (e₁ ⟨x, hx1⟩ : ℂ) = R (e₂ ⟨x, hx2⟩)
      rw [← hu, Homeomorph.radialExtension_smul τ u hr₂.le, show τ u = s₁ ⟨x, hxC₂⟩ by simp [τ, u],
        hs₁ ⟨x, hxC₂⟩, smul_smul, mul_inv_cancel₀ hr₂.ne', one_smul])
    (fun x hx1 hxD ↦ hC₂_sub_A₂₃ <| (he₁₂ ⟨x, hx1⟩).mpr <| le_antisymm
      (Complex.mem_closedAnnulus.mp (e₁ ⟨x, hx1⟩).2).2 (Complex.mem_closedAnnulus.mp hxD).1)
  let e : A₁₃ ≃ₜ Complex.closedAnnulus r₁ r₃ :=
    (Homeomorph.setCongr hA_union.symm).trans (eg.trans (Homeomorph.setCongr hR_union))
  refine ⟨e, fun z _ ↦ heg_L z z.2, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases (hA_union.symm ▸ z.2 : (z : ℂ) ∈ A₁₂ ∪ A₂₃) with hz1 | hz2
    · rw [show (e z : ℂ) = e₁ ⟨z, hz1⟩ from heg_L z hz1]; exact he₁₁ ⟨z, hz1⟩
    · rw [show (e z : ℂ) = e₂' ⟨z, hz2⟩ from heg_R z hz2, he₂'_norm]
      have hge := (Complex.mem_closedAnnulus.mp (e₂ ⟨z, hz2⟩).2).1
      exact iff_of_false (fun h ↦ (hA₂₃_eq ▸ hz2).2 (hC₁_sub_I₂ (TauCeti.subset_filledHull h)))
        (by linarith)
  · rcases (hA_union.symm ▸ z.2 : (z : ℂ) ∈ A₁₂ ∪ A₂₃) with hz1 | hz2
    · rw [show (e z : ℂ) = e₁ ⟨z, hz1⟩ from heg_L z hz1]; exact he₁₂ ⟨z, hz1⟩
    · rw [show (e z : ℂ) = e₂' ⟨z, hz2⟩ from heg_R z hz2, he₂'_norm]; exact he₂₂ ⟨z, hz2⟩
  · rcases (hA_union.symm ▸ z.2 : (z : ℂ) ∈ A₁₂ ∪ A₂₃) with hz1 | hz2
    · rw [show (e z : ℂ) = e₁ ⟨z, hz1⟩ from heg_L z hz1]
      have hle := (Complex.mem_closedAnnulus.mp (e₁ ⟨z, hz1⟩).2).2
      exact iff_of_false (fun h ↦ (TauCeti.mem_jordanInside_iff.mp
        (hC₂_sub_I₃ (hA₁₂_eq ▸ hz1).1)).2 h) (by linarith)
    · rw [show (e z : ℂ) = e₂' ⟨z, hz2⟩ from heg_R z hz2, he₂'_norm]; exact he₂₃ ⟨z, hz2⟩

/-- **Arbitrary nested Jordan-curve chain straightening.** Given `n + 2` strictly nested planar
Jordan curves `C₀ ⊆ Int(C₁), ..., Cₙ ⊆ Int(Cₙ₊₁)` and strictly increasing radii
`0 < r₀ < r₁ < ... < rₙ₊₁`, there is a homeomorphism from
`closure (jordanAnnulus (C 0) (C (Fin.last (n + 1))))` onto
`Complex.closedAnnulus (r 0) (r (Fin.last (n + 1)))` carrying every `C i` onto the concentric
circle of radius `r i`. -/
public theorem exists_homeomorph_nested_jordanCurves_closedAnnulus
    {n : ℕ} {C : Fin (n + 2) → Set ℂ} {r : Fin (n + 2) → ℝ}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (henc : ∀ i : Fin (n + 1), TauCeti.JordanStrictlyEncloses (C i.castSucc) (C i.succ))
    (hr0 : 0 < r 0) (hr_inc : ∀ i : Fin (n + 1), r i.castSucc < r i.succ) :
    ∃ h : closure (TauCeti.jordanAnnulus (C 0) (C (Fin.last (n + 1)))) ≃ₜ
        Complex.closedAnnulus (r 0) (r (Fin.last (n + 1))),
      ∀ i : Fin (n + 2), ∀ z : closure (TauCeti.jordanAnnulus (C 0) (C (Fin.last (n + 1)))),
        (z : ℂ) ∈ C i ↔ ‖(h z : ℂ)‖ = r i := by
  induction n with
  | zero =>
    obtain ⟨h, h0, h1⟩ := exists_homeomorph_closure_jordanAnnulus_closedAnnulus
      (hC 0) (hC 1) (henc 0) hr0 (hr_inc 0)
    exact ⟨h, fun i z ↦ by fin_cases i <;> [exact h0 z; exact h1 z]⟩
  | succ n ih =>
    obtain ⟨e_pre, he_pre⟩ := ih (C := fun i ↦ C i.castSucc) (r := fun i ↦ r i.castSucc)
      (fun i ↦ hC i.castSucc) (fun i ↦ henc i.castSucc) hr0 (fun i ↦ hr_inc i.castSucc)
    let m : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    have hml_eq : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.succ_last (n + 1)
    have h0m : TauCeti.JordanStrictlyEncloses (C 0) (C m) :=
      jordanStrictlyEncloses_chain_trans hC henc (Nat.zero_lt_succ n : (0 : Fin (n + 3)) < m)
    have hml : TauCeti.JordanStrictlyEncloses (C m) (C (Fin.last (n + 2))) :=
      hml_eq ▸ henc (Fin.last (n + 1))
    have hr_mono : StrictMono r := Fin.strictMono_iff_lt_succ.mpr hr_inc
    have hr0m : r 0 < r m := hr_mono (show (0 : Fin (n + 3)) < m from Nat.zero_lt_succ n)
    obtain ⟨e_tail, he_tail_m, he_tail_l⟩ := exists_homeomorph_closure_jordanAnnulus_closedAnnulus
      (hC m) (hC (Fin.last (n + 2))) hml (lt_trans hr0 hr0m) (hml_eq ▸ hr_inc (Fin.last (n + 1)))
    obtain ⟨e, he_ext, -, he_m, he_l⟩ := exists_homeomorph_closure_jordanAnnulus_glue
      (hC 0) (hC m) (hC (Fin.last (n + 2))) h0m hml hr0 hr0m
      (hml_eq ▸ hr_inc (Fin.last (n + 1))) e_pre (he_pre 0) (he_pre (Fin.last (n + 1)))
      e_tail he_tail_m he_tail_l
    refine ⟨e, fun i z ↦ ?_⟩
    rcases lt_trichotomy i m with him | rfl | hmi
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 2), j.castSucc = i :=
        ⟨⟨i.1, Nat.lt_trans him (Nat.lt_succ_self _)⟩, Fin.ext rfl⟩
      by_cases hz_pre : (z : ℂ) ∈ closure (TauCeti.jordanAnnulus (C 0) (C m))
      · rw [he_ext ⟨z, hz_pre⟩ z.2]; exact he_pre j ⟨z, hz_pre⟩
      · refine iff_of_false (fun hzC ↦ hz_pre <| ?_) (fun hn ↦ ?_)
        · have hcl_l := Eq.mp (congrArg (fun S : Set ℂ ↦ (z : ℂ) ∈ S)
            ((h0m.trans (hC m) (hC (Fin.last (n + 2))) hml).closure_jordanAnnulus
              (hC 0) (hC (Fin.last (n + 2))))) z.2
          rw [h0m.closure_jordanAnnulus (hC 0) (hC m)]
          exact ⟨TauCeti.jordanInside_subset_filledHull (C m)
            (TauCeti.jordanStrictlyEncloses_iff.mp
              (jordanStrictlyEncloses_chain_trans hC henc him) hzC), hcl_l.2⟩
        · have hmem : (e z : ℂ) ∈ Complex.closedAnnulus (r 0) (r m) :=
            Complex.mem_closedAnnulus.mpr
              (hn ▸ ⟨hr_mono.monotone (Fin.zero_le _), (hr_mono him).le⟩)
          let w := e_pre.symm ⟨e z, hmem⟩
          have hw_eq : (e ⟨w, closure_jordanAnnulus_subset_of_encloses (hC m)
              (hC (Fin.last (n + 2))) hml w.2⟩ : ℂ) = e z :=
            (he_ext w _).trans (congrArg Subtype.val (e_pre.apply_symm_apply _))
          exact hz_pre ((congrArg Subtype.val (e.injective (Subtype.ext hw_eq))) ▸ w.2)
    · exact he_m z
    · have hil : i = Fin.last (n + 2) := Fin.ext (by
        have h1 : n + 1 < (i : ℕ) := hmi; have h2 : (i : ℕ) < n + 3 := i.isLt
        change (i : ℕ) = n + 2; omega)
      subst hil; exact he_l z

/-- **Three-annulus collar straightening.** Given four strictly nested planar Jordan curves
`C₀, C₁, C₂, C₃ ⊆ ℂ` (`C₀ ⊆ Int(C₁)`, `C₁ ⊆ Int(C₂)`, `C₂ ⊆ Int(C₃)`) and strictly increasing
radii `0 < r₀ < r₁ < r₂ < r₃`, the closure of the outer Jordan annulus `TauCeti.jordanAnnulus C₀ C₃`
is homeomorphic to `Complex.closedAnnulus r₀ r₃`, carrying `C₀, C₁, C₂, C₃` onto the concentric
circles of radii `r₀, r₁, r₂, r₃` respectively. -/
public theorem exists_homeomorph_collar_closedAnnulus
    {C₀ C₁ C₂ C₃ : Set ℂ}
    (h₀ : TauCeti.IsJordanCurve C₀) (h₁ : TauCeti.IsJordanCurve C₁)
    (h₂ : TauCeti.IsJordanCurve C₂) (h₃ : TauCeti.IsJordanCurve C₃)
    (h₀₁ : TauCeti.JordanStrictlyEncloses C₀ C₁)
    (h₁₂ : TauCeti.JordanStrictlyEncloses C₁ C₂)
    (h₂₃ : TauCeti.JordanStrictlyEncloses C₂ C₃)
    {r₀ r₁ r₂ r₃ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) :
    ∃ h : closure (TauCeti.jordanAnnulus C₀ C₃) ≃ₜ Complex.closedAnnulus r₀ r₃,
      (∀ z : closure (TauCeti.jordanAnnulus C₀ C₃), (z : ℂ) ∈ C₀ ↔ ‖(h z : ℂ)‖ = r₀) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₀ C₃), (z : ℂ) ∈ C₁ ↔ ‖(h z : ℂ)‖ = r₁) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₀ C₃), (z : ℂ) ∈ C₂ ↔ ‖(h z : ℂ)‖ = r₂) ∧
      (∀ z : closure (TauCeti.jordanAnnulus C₀ C₃), (z : ℂ) ∈ C₃ ↔ ‖(h z : ℂ)‖ = r₃) := by
  let C : Fin 4 → Set ℂ := ![C₀, C₁, C₂, C₃]; let r : Fin 4 → ℝ := ![r₀, r₁, r₂, r₃]
  obtain ⟨h, hh⟩ := exists_homeomorph_nested_jordanCurves_closedAnnulus (n := 2) (C := C) (r := r)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption) hr₀
    (fun i ↦ by fin_cases i <;> assumption)
  exact ⟨h, hh 0, hh 1, hh 2, hh 3⟩

example :
    ∃ h : closure (TauCeti.jordanAnnulus (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 4)) ≃ₜ
        Complex.closedAnnulus 2 8,
      ∀ z : closure (TauCeti.jordanAnnulus (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 4)),
        (z : ℂ) ∈ sphere (0 : ℂ) 2 ↔ ‖(h z : ℂ)‖ = 4 := by
  have henc {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      TauCeti.JordanStrictlyEncloses (sphere (0 : ℂ) a) (sphere (0 : ℂ) b) :=
    TauCeti.jordanStrictlyEncloses_iff.mpr fun z hz ↦ by
      rw [TauCeti.jordanInside_sphere 0 (ha.trans hab).le, mem_ball_zero_iff,
        mem_sphere_zero_iff_norm.mp hz]; exact hab
  obtain ⟨h, -, h1, -, -⟩ := exists_homeomorph_collar_closedAnnulus
    (TauCeti.isJordanCurve_sphere 0 zero_lt_one) (TauCeti.isJordanCurve_sphere 0 zero_lt_two)
    (TauCeti.isJordanCurve_sphere (r := 3) 0 (by norm_num))
    (TauCeti.isJordanCurve_sphere (r := 4) 0 (by norm_num))
    (henc zero_lt_one one_lt_two) (henc zero_lt_two (by norm_num))
    (henc (by norm_num : (0 : ℝ) < 3) (by norm_num))
    (r₀ := 2) (r₁ := 4) (r₂ := 6) (r₃ := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h, h1⟩

end MainTheorems

end PaperLib.Topology.JordanCurve

end
