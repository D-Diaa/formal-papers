/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.FractionalDuality

import PaperLib.Combinatorics.HypergraphMatching.NibblePadding
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Basic

/-!
# Frankl–Rödl Near-Perfect Matching Lemma for Regular Small-Codegree Hypergraphs

Proves the Frankl–Rödl / Pippenger–Spencer near-perfect matching theorem for nearly regular
`k`-uniform hypergraphs (`k ≥ 2`) whose maximum pair codegree `Δ₂(H)` is much smaller than the
vertex degree scale `D`. Unlike global union-bound formulations that require `D = Ω(log n)`, this
theorem holds uniformly for all `D ≥ d₀(k, ε)` and arbitrarily large vertex sets `V` by combining
the single-round nibble and `k`-partite degree-padding gadgets from `NibblePadding` across `T`
deterministic nibble rounds.

## Main declarations

* `TauCeti.UniformHypergraph.exists_almost_perfect_matching_of_regular_small_codegree`:
  for every `k ≥ 2` and `ε > 0`, there exist `τ > 0` and `d₀ > 0` depending only on `(k, ε)` such
  that for every `D ≥ d₀`, every finite `k`-uniform hypergraph `H` on `V` satisfying
  `(1 - τ) * D < deg_H(v) < (1 + τ) * D` for all `v` and `Δ₂(H) < τ * D` contains a matching
  covering all but at most `ε * |V|` vertices.
-/

public section

namespace TauCeti

namespace UniformHypergraph

open Finset
open PaperLib.Combinatorics.HypergraphMatching

/-! ### Section 1: Embedding Deficit-Padding Gadgets onto Surviving Hypergraphs -/

section PaddedHypergraph

private def PadAtom (k M_pad : ℕ) : Type := ℕ × ℕ × Fin k × Fin M_pad

private instance instDecidableEqPadAtom (k M_pad : ℕ) : DecidableEq (PadAtom k M_pad) :=
  inferInstanceAs (DecidableEq (ℕ × ℕ × Fin k × Fin M_pad))

private def padEmb {V : Type*} {k M_pad : ℕ} (s : ℕ) (Def : Finset (V ⊕ PadAtom k M_pad))
    (eDef : ↥Def ≃ Fin Def.card) (X' : Finset (V ⊕ PadAtom k M_pad)) (hDefX : Def ⊆ X')
    (hround : ∀ r idx j m, Sum.inr (r, idx, j, m) ∈ X' → r < s)
    (z : ↥Def) : GadgetVert k M_pad ↪ V ⊕ PadAtom k M_pad :=
  { toFun := fun u ↦ match u with
      | Sum.inl () => z.1
      | Sum.inr (j, m) => Sum.inr (s, (eDef z).1, j, m)
    inj' := by
      rintro (⟨⟩ | ⟨j₁, m₁⟩) (⟨⟩ | ⟨j₂, m₂⟩) h
      · rfl
      · exfalso
        dsimp only at h
        have hzX : z.1 ∈ X' := hDefX z.2
        rw [h] at hzX
        exact Nat.lt_irrefl s (hround s (eDef z).1 j₂ m₂ hzX)
      · exfalso
        dsimp only at h
        have hzX : z.1 ∈ X' := hDefX z.2
        rw [← h] at hzX
        exact Nat.lt_irrefl s (hround s (eDef z).1 j₁ m₁ hzX)
      · rcases Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2 with ⟨_, hjm⟩
        rw [hjm] }

private lemma pad_degrees_in_interval {V : Type*} [DecidableEq V]
    {k M M_pad : ℕ} (hk : 2 ≤ k) (hMp : 2 ≤ M_pad) (s : ℕ)
    (X' Def : Finset (V ⊕ PadAtom k M_pad)) (hDefX : Def ⊆ X')
    (hround : ∀ r idx j m, Sum.inr (r, idx, j, m) ∈ X' → r < s)
    (eDef : ↥Def ≃ Fin Def.card)
    (inc : Fin M → Finset (V ⊕ PadAtom k M_pad)) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {S_scale ε_next : ℝ} (hS0 : 0 < S_scale) (hε0 : 0 ≤ ε_next)
    (hdeg_good : ∀ z ∈ X' \ Def,
      1 - ε_next ≤ S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ∧
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1 + ε_next)
    (hdeg_def : ∀ z ∈ Def,
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1) :
    let emb := padEmb s Def eDef X' hDefX hround
    let Dummies : Finset (V ⊕ PadAtom k M_pad) :=
      (Finset.univ : Finset (↥Def × Fin k × Fin M_pad)).image
        fun p ↦ Sum.inr (s, (eDef p.1).1, p.2.1, p.2.2)
    let Kept := Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X')
    let deg_kept (z : V ⊕ PadAtom k M_pad) : ℝ :=
      S_scale * ∑ e ∈ Kept.filter (fun e ↦ z ∈ inc e), w e
    let Δf (z : ↥Def) : ℝ := 1 - deg_kept z.1
    ∀ x ∈ X' ∪ Dummies,
      1 - ε_next ≤ (∑ e : ↥Kept, if x ∈ inc e.1 then S_scale * w e.1 else 0) +
        (∑ p : ↥Def × GadgetIdx k M_pad,
          if x ∈ (gadgetEdge p.2).map (emb p.1) then gadgetWeight (Δf p.1) p.2 else 0) ∧
      (∑ e : ↥Kept, if x ∈ inc e.1 then S_scale * w e.1 else 0) +
        (∑ p : ↥Def × GadgetIdx k M_pad,
          if x ∈ (gadgetEdge p.2).map (emb p.1) then gadgetWeight (Δf p.1) p.2 else 0) ≤
        1 + ε_next := by
  intro emb Dummies Kept deg_kept Δf x hx
  have hkept_eq : ∀ z, Kept.filter (fun e ↦ z ∈ inc e) =
      Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e) := fun z ↦ by
    ext e; simp [Kept]
  have hΔ_bds : ∀ z : ↥Def, 0 ≤ Δf z ∧ Δf z ≤ 1 := fun z ↦ by
    have hle : deg_kept z.1 ≤ 1 := by
      dsimp only [deg_kept]; rw [hkept_eq]; exact hdeg_def z.1 z.2
    have hnn : 0 ≤ deg_kept z.1 := mul_nonneg hS0.le (Finset.sum_nonneg fun e _ ↦ hw0 e)
    dsimp only [Δf]; exact ⟨by linarith, by linarith⟩
  have hkept_part : (∑ e : ↥Kept, if x ∈ inc e.1 then S_scale * w e.1 else 0) = deg_kept x := by
    dsimp only [deg_kept]
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_coe_sort Kept (fun e ↦ if x ∈ inc e then S_scale * w e else 0)
  rw [hkept_part, Fintype.sum_prod_type]
  have hX'_disj_D : Disjoint X' Dummies := by
    refine Finset.disjoint_right.mpr fun u huD huX ↦ ?_
    rcases Finset.mem_image.mp huD with ⟨⟨z, j, m⟩, _, rfl⟩
    exact Nat.lt_irrefl s (hround s (eDef z).1 j m huX)
  rcases Finset.mem_union.mp hx with hxX' | hxD
  · by_cases hxDef : x ∈ Def
    · let z₀ : ↥Def := ⟨x, hxDef⟩
      have hz_sum : ∀ z : ↥Def,
          (∑ g : GadgetIdx k M_pad,
            if x ∈ (gadgetEdge g).map (emb z) then gadgetWeight (Δf z) g else 0) =
            if z = z₀ then Δf z₀ else 0 := fun z ↦ by
        by_cases hzz : z = z₀
        · subst hzz; simp only [↓reduceIte]; rw [← Finset.sum_filter]
          have hfeq : (Finset.univ.filter fun g : GadgetIdx k M_pad ↦
              z₀.1 ∈ (gadgetEdge g).map (emb z₀)) =
              Finset.univ.filter (fun g ↦ Sum.inl () ∈ gadgetEdge g) := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hm ↦ by
                rcases Finset.mem_map.mp hm with ⟨v, hv, hEq⟩
                have : v = Sum.inl () := (emb z₀).injective hEq
                rwa [← this],
              fun hm ↦ Finset.mem_map.mpr ⟨Sum.inl (), hm, rfl⟩⟩
          rw [hfeq]
          exact (gadget_basic_and_degrees hk hMp (hΔ_bds z₀).1 (hΔ_bds z₀).2).2.2.1
        · simp only [hzz, ↓reduceIte]
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          split_ifs with hm; swap; · rfl
          exfalso
          rcases Finset.mem_map.mp hm with ⟨⟨⟩ | ⟨j, m⟩, _, hEq⟩
          · exact hzz (Subtype.ext hEq)
          · change Sum.inr (s, (eDef z).1, j, m) = x at hEq
            exact Nat.lt_irrefl s (hround s (eDef z).1 j m (hEq ▸ hxX'))
      simp_rw [hz_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [Δf]; exact ⟨by linarith, by linarith⟩
    · have hz0 : ∀ z : ↥Def,
          (∑ g : GadgetIdx k M_pad,
            if x ∈ (gadgetEdge g).map (emb z) then gadgetWeight (Δf z) g else 0) = 0 :=
        fun z ↦ Finset.sum_eq_zero fun g _ ↦ by
          split_ifs with hm; swap; · rfl
          exfalso
          rcases Finset.mem_map.mp hm with ⟨⟨⟩ | ⟨j, m⟩, _, hEq⟩
          · change z.1 = x at hEq; exact hxDef (hEq ▸ z.2)
          · change Sum.inr (s, (eDef z).1, j, m) = x at hEq
            exact Nat.lt_irrefl s (hround s (eDef z).1 j m (hEq ▸ hxX'))
      simp_rw [hz0, Finset.sum_const_zero, add_zero]
      dsimp only [deg_kept]; rw [hkept_eq]
      exact hdeg_good x (Finset.mem_sdiff.mpr ⟨hxX', hxDef⟩)
  · have hx_notX' : x ∉ X' := Finset.disjoint_right.mp hX'_disj_D hxD
    have hdk0 : deg_kept x = 0 := by
      dsimp only [deg_kept]; rw [hkept_eq]
      rw [Finset.sum_eq_zero fun e he ↦ ?_, mul_zero]
      exfalso; exact hx_notX' ((Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2)
    rcases Finset.mem_image.mp hxD with ⟨⟨z₀, j₀, m₀⟩, _, hx_eq⟩
    dsimp only at hx_eq
    subst hx_eq
    have hz_sum : ∀ z : ↥Def,
        (∑ g : GadgetIdx k M_pad,
          if (Sum.inr ((s, (eDef z₀).1, j₀, m₀) : PadAtom k M_pad) : V ⊕ PadAtom k M_pad) ∈
              (gadgetEdge g).map (emb z) then
            gadgetWeight (Δf z) g else 0) = if z = z₀ then 1 else 0 := fun z ↦ by
      by_cases hzz : z = z₀
      · subst z; simp only [↓reduceIte]; rw [← Finset.sum_filter]
        have hfeq : (Finset.univ.filter fun g : GadgetIdx k M_pad ↦
            (emb z₀) (Sum.inr (j₀, m₀)) ∈ (gadgetEdge g).map (emb z₀)) =
            Finset.univ.filter (fun g ↦ Sum.inr (j₀, m₀) ∈ gadgetEdge g) := by ext g; simp
        change (∑ g ∈ Finset.univ.filter (fun g ↦
            (emb z₀) (Sum.inr (j₀, m₀)) ∈ (gadgetEdge g).map (emb z₀)),
            gadgetWeight (Δf z₀) g) = 1
        rw [hfeq]
        exact (gadget_basic_and_degrees hk hMp (hΔ_bds z₀).1 (hΔ_bds z₀).2).2.2.2 j₀ m₀
      · simp only [hzz, ↓reduceIte]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        split_ifs with hm; swap; · rfl
        exfalso
        rcases Finset.mem_map.mp hm with ⟨⟨⟩ | ⟨j, m⟩, _, hEq⟩
        · change z.1 = Sum.inr (s, (eDef z₀).1, j₀, m₀) at hEq
          exact Nat.lt_irrefl s (hround s (eDef z₀).1 j₀ m₀ (hEq ▸ hDefX z.2))
        · change Sum.inr (s, (eDef z).1, j, m) = Sum.inr (s, (eDef z₀).1, j₀, m₀) at hEq
          have hidx : (eDef z).1 = (eDef z₀).1 :=
            (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hEq)).2).1
          exact hzz (eDef.injective (Fin.ext hidx))
    rw [hdk0, zero_add]
    simp_rw [hz_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩

private lemma pad_codegrees_le {V : Type*} [DecidableEq V]
    {k M M_pad : ℕ} (hk : 2 ≤ k) (hMp : 2 ≤ M_pad) (s : ℕ)
    (X' Def : Finset (V ⊕ PadAtom k M_pad)) (hDefX : Def ⊆ X')
    (hround : ∀ r idx j m, Sum.inr (r, idx, j, m) ∈ X' → r < s)
    (eDef : ↥Def ≃ Fin Def.card)
    (inc : Fin M → Finset (V ⊕ PadAtom k M_pad)) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {S_scale γ_next : ℝ} (hS0 : 0 < S_scale) (hγ0 : 0 < γ_next)
    (hMp_γ : 2 / (M_pad : ℝ) ≤ γ_next)
    (hdeg_def : ∀ z ∈ Def,
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1)
    (hcodeg : ∀ x ∈ X', ∀ y ∈ X', x ≠ y →
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ x ∈ inc e ∧ y ∈ inc e), w e ≤
        γ_next) :
    let emb := padEmb s Def eDef X' hDefX hround
    let Dummies : Finset (V ⊕ PadAtom k M_pad) :=
      (Finset.univ : Finset (↥Def × Fin k × Fin M_pad)).image
        fun p ↦ Sum.inr (s, (eDef p.1).1, p.2.1, p.2.2)
    let Kept := Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X')
    let Δf (z : ↥Def) : ℝ := 1 - S_scale * ∑ e ∈ Kept.filter (fun e ↦ z.1 ∈ inc e), w e
    ∀ x ∈ X' ∪ Dummies, ∀ y ∈ X' ∪ Dummies, x ≠ y →
      (∑ e : ↥Kept, if x ∈ inc e.1 ∧ y ∈ inc e.1 then S_scale * w e.1 else 0) +
        (∑ p : ↥Def × GadgetIdx k M_pad,
          if x ∈ (gadgetEdge p.2).map (emb p.1) ∧ y ∈ (gadgetEdge p.2).map (emb p.1) then
            gadgetWeight (Δf p.1) p.2 else 0) ≤ γ_next := by
  intro emb Dummies Kept Δf x hx y hy hxy
  have hkept_eq : ∀ z, Kept.filter (fun e ↦ z ∈ inc e) =
      Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e) := fun z ↦ by
    ext e; simp [Kept]
  have hΔ_bds : ∀ z : ↥Def, 0 ≤ Δf z ∧ Δf z ≤ 1 := fun z ↦ by
    have hle : S_scale * ∑ e ∈ Kept.filter (fun e ↦ z.1 ∈ inc e), w e ≤ 1 := by
      rw [hkept_eq]; exact hdeg_def z.1 z.2
    have hnn : 0 ≤ S_scale * ∑ e ∈ Kept.filter (fun e ↦ z.1 ∈ inc e), w e :=
      mul_nonneg hS0.le (Finset.sum_nonneg fun e _ ↦ hw0 e)
    dsimp only [Δf]; exact ⟨by linarith, by linarith⟩
  rw [Fintype.sum_prod_type]
  by_cases hboth : x ∈ X' ∧ y ∈ X'
  · have hgad0 : ∀ z : ↥Def,
        (∑ g : GadgetIdx k M_pad,
          if x ∈ (gadgetEdge g).map (emb z) ∧ y ∈ (gadgetEdge g).map (emb z) then
            gadgetWeight (Δf z) g else 0) = 0 := fun z ↦
      Finset.sum_eq_zero fun g _ ↦ by
        split_ifs with hbothG; swap; · rfl
        exfalso; rcases hbothG with ⟨hxG, hyG⟩
        rcases Finset.mem_map.mp hxG with ⟨⟨⟩ | ⟨j₁, m₁⟩, _, hEq1⟩
        · rcases Finset.mem_map.mp hyG with ⟨⟨⟩ | ⟨j₂, m₂⟩, _, hEq2⟩
          · exact hxy (hEq1.symm.trans hEq2)
          · change Sum.inr (s, (eDef z).1, j₂, m₂) = y at hEq2
            exact Nat.lt_irrefl s (hround s (eDef z).1 j₂ m₂ (hEq2 ▸ hboth.2))
        · change Sum.inr (s, (eDef z).1, j₁, m₁) = x at hEq1
          exact Nat.lt_irrefl s (hround s (eDef z).1 j₁ m₁ (hEq1 ▸ hboth.1))
    simp_rw [hgad0, Finset.sum_const_zero, add_zero]
    have hkept_c : (∑ e : ↥Kept, if x ∈ inc e.1 ∧ y ∈ inc e.1 then S_scale * w e.1 else 0) =
        S_scale *
          ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ x ∈ inc e ∧ y ∈ inc e), w e := by
      have hfeq : Kept.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e) =
          Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ x ∈ inc e ∧ y ∈ inc e) := by
        ext e; simp [Kept]
      rw [← hfeq, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_coe_sort Kept
        (fun e ↦ if x ∈ inc e ∧ y ∈ inc e then S_scale * w e else 0)
    rw [hkept_c]; exact hcodeg x hboth.1 y hboth.2 hxy
  · have hkept0 : (∑ e : ↥Kept, if x ∈ inc e.1 ∧ y ∈ inc e.1 then S_scale * w e.1 else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        split_ifs with hxye; swap; · rfl
        exact (hboth ⟨(Finset.mem_filter.mp e.2).2 hxye.1,
          (Finset.mem_filter.mp e.2).2 hxye.2⟩).elim
    rw [hkept0, zero_add]
    have hex_dummy : ∃ z₀ : ↥Def, ∀ z : ↥Def, z ≠ z₀ →
        ∀ g : GadgetIdx k M_pad,
          ¬ (x ∈ (gadgetEdge g).map (emb z) ∧ y ∈ (gadgetEdge g).map (emb z)) := by
      by_cases hxX' : x ∈ X'
      · have hyX' : y ∉ X' := fun hy' ↦ hboth ⟨hxX', hy'⟩
        have hyD : y ∈ Dummies := (Finset.mem_union.mp hy).resolve_left hyX'
        rcases Finset.mem_image.mp hyD with ⟨⟨z₀, j₀, m₀⟩, _, rfl⟩
        refine ⟨z₀, fun z hzz g ⟨_, hyG⟩ ↦ hzz ?_⟩
        rcases Finset.mem_map.mp hyG with ⟨⟨⟩ | ⟨j, m⟩, _, hEq⟩
        · change z.1 = Sum.inr (s, (eDef z₀).1, j₀, m₀) at hEq
          exact (Nat.lt_irrefl s (hround s (eDef z₀).1 j₀ m₀ (hEq ▸ hDefX z.2))).elim
        · change Sum.inr (s, (eDef z).1, j, m) = Sum.inr (s, (eDef z₀).1, j₀, m₀) at hEq
          exact eDef.injective (Fin.ext (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hEq)).2).1)
      · have hxD : x ∈ Dummies := (Finset.mem_union.mp hx).resolve_left hxX'
        rcases Finset.mem_image.mp hxD with ⟨⟨z₀, j₀, m₀⟩, _, rfl⟩
        refine ⟨z₀, fun z hzz g ⟨hxG, _⟩ ↦ hzz ?_⟩
        rcases Finset.mem_map.mp hxG with ⟨⟨⟩ | ⟨j, m⟩, _, hEq⟩
        · change z.1 = Sum.inr (s, (eDef z₀).1, j₀, m₀) at hEq
          exact (Nat.lt_irrefl s (hround s (eDef z₀).1 j₀ m₀ (hEq ▸ hDefX z.2))).elim
        · change Sum.inr (s, (eDef z).1, j, m) = Sum.inr (s, (eDef z₀).1, j₀, m₀) at hEq
          exact eDef.injective (Fin.ext (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hEq)).2).1)
    rcases hex_dummy with ⟨z₀, hother0⟩
    have hsingle : (∑ z : ↥Def, ∑ g : GadgetIdx k M_pad,
          if x ∈ (gadgetEdge g).map (emb z) ∧ y ∈ (gadgetEdge g).map (emb z) then
            gadgetWeight (Δf z) g else 0) =
        ∑ g : GadgetIdx k M_pad,
          if x ∈ (gadgetEdge g).map (emb z₀) ∧ y ∈ (gadgetEdge g).map (emb z₀) then
            gadgetWeight (Δf z₀) g else 0 :=
      Fintype.sum_eq_single z₀ fun z hzz ↦
        Finset.sum_eq_zero fun g _ ↦ by
          split_ifs with h
          · exact (hother0 z hzz g h).elim
          · rfl
    rw [hsingle]
    by_cases hmem : (∃ ux, emb z₀ ux = x) ∧ (∃ uy, emb z₀ uy = y)
    · rcases hmem with ⟨⟨ux, rfl⟩, ⟨uy, rfl⟩⟩
      have huv : ux ≠ uy := fun h ↦ hxy (congrArg (emb z₀) h)
      have hsum_g : (∑ g : GadgetIdx k M_pad,
            if emb z₀ ux ∈ (gadgetEdge g).map (emb z₀) ∧
                emb z₀ uy ∈ (gadgetEdge g).map (emb z₀) then
              gadgetWeight (Δf z₀) g else 0) =
          ∑ g ∈ Finset.univ.filter (fun g : GadgetIdx k M_pad ↦
            ux ∈ gadgetEdge g ∧ uy ∈ gadgetEdge g), gadgetWeight (Δf z₀) g := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp
      rw [hsum_g]
      exact (gadget_codegree_le hk hMp (hΔ_bds z₀).1 (hΔ_bds z₀).2 huv).trans hMp_γ
    · rw [Finset.sum_eq_zero]
      · exact hγ0.le
      · intro g _; split_ifs with hG; swap; · rfl
        exfalso; rcases hG with ⟨hxG, hyG⟩; refine hmem ⟨?_, ?_⟩
        · rcases Finset.mem_map.mp hxG with ⟨ux, _, h1⟩; exact ⟨ux, h1⟩
        · rcases Finset.mem_map.mp hyG with ⟨uy, _, h2⟩; exact ⟨uy, h2⟩

private lemma exists_padded_hypergraph {V : Type*} [DecidableEq V]
    {k M M_pad : ℕ} (hk : 2 ≤ k) (hMp : 2 ≤ M_pad) (s : ℕ)
    (H : UniformHypergraph k V)
    (X' Def : Finset (V ⊕ PadAtom k M_pad)) (hDefX : Def ⊆ X')
    (hround : ∀ r idx j m, Sum.inr (r, idx, j, m) ∈ X' → r < s)
    (inc : Fin M → Finset (V ⊕ PadAtom k M_pad)) (hinc_card : ∀ e, (inc e).card = k)
    (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {S_scale ε_next γ_next : ℝ} (hS0 : 0 < S_scale) (hε0 : 0 ≤ ε_next) (hγ0 : 0 < γ_next)
    (hMp_γ : 2 / (M_pad : ℝ) ≤ γ_next)
    (hw_le : ∀ e, S_scale * w e ≤ γ_next)
    (hcodeg : ∀ x ∈ X', ∀ y ∈ X', x ≠ y →
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ x ∈ inc e ∧ y ∈ inc e), w e ≤
        γ_next)
    (hdeg_good : ∀ z ∈ X' \ Def,
      1 - ε_next ≤ S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ∧
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1 + ε_next)
    (hdeg_def : ∀ z ∈ Def,
      S_scale * ∑ e ∈ Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z ∈ inc e), w e ≤ 1)
    (R' : Finset V) (hR'_disj : ∀ v ∈ R', Sum.inl v ∈ X' \ Def)
    (hreal_orig : ∀ e, inc e ⊆ X' → (∃ v ∈ R', Sum.inl v ∈ inc e) →
      ∃ f ∈ H.edges, inc e = f.map Function.Embedding.inl) :
    ∃ (X_next : Finset (V ⊕ PadAtom k M_pad)) (M_next : ℕ)
      (inc_next : Fin M_next → Finset (V ⊕ PadAtom k M_pad)) (w_next : Fin M_next → ℝ),
      X' ⊆ X_next ∧
      (∀ v : V, Sum.inl v ∈ X_next ↔ Sum.inl v ∈ X') ∧
      (∀ r idx j m, Sum.inr (r, idx, j, m) ∈ X_next → r < s + 1) ∧
      (X_next.card : ℝ) ≤ (1 + (k : ℝ) * (M_pad : ℝ)) * (X'.card : ℝ) ∧
      (∀ i, inc_next i ⊆ X_next) ∧ (∀ i, (inc_next i).card = k) ∧
      (∀ i, 0 ≤ w_next i) ∧ (∀ i, w_next i ≤ γ_next) ∧
      (∀ x ∈ X_next,
        1 - ε_next ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ inc_next i), w_next i ∧
        ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ inc_next i), w_next i ≤ 1 + ε_next) ∧
      (∀ x ∈ X_next, ∀ y ∈ X_next, x ≠ y →
        ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ inc_next i ∧ y ∈ inc_next i), w_next i ≤ γ_next) ∧
      (∀ i, (∃ v ∈ R', Sum.inl v ∈ inc_next i) →
        ∃ f ∈ H.edges, inc_next i = f.map Function.Embedding.inl) := by
  let eDef : ↥Def ≃ Fin Def.card :=
    (Fintype.equivFin ↥Def).trans (finCongr (Fintype.card_coe Def))
  let emb := padEmb s Def eDef X' hDefX hround
  let Dummies : Finset (V ⊕ PadAtom k M_pad) :=
    (Finset.univ : Finset (↥Def × Fin k × Fin M_pad)).image
      fun p ↦ Sum.inr (s, (eDef p.1).1, p.2.1, p.2.2)
  let X_next := X' ∪ Dummies
  let Kept := Finset.univ.filter (fun e : Fin M ↦ inc e ⊆ X')
  let Δf (z : ↥Def) : ℝ := 1 - S_scale * ∑ e ∈ Kept.filter (fun e ↦ z.1 ∈ inc e), w e
  have hΔ_bds : ∀ z : ↥Def, 0 ≤ Δf z ∧ Δf z ≤ 1 := fun z ↦ by
    have hkept_eq : Kept.filter (fun e ↦ z.1 ∈ inc e) =
        Finset.univ.filter (fun e ↦ inc e ⊆ X' ∧ z.1 ∈ inc e) := by ext e; simp [Kept]
    have hle : S_scale * ∑ e ∈ Kept.filter (fun e ↦ z.1 ∈ inc e), w e ≤ 1 := by
      rw [hkept_eq]; exact hdeg_def z.1 z.2
    have hnn : 0 ≤ S_scale * ∑ e ∈ Kept.filter (fun e ↦ z.1 ∈ inc e), w e :=
      mul_nonneg hS0.le (Finset.sum_nonneg fun e _ ↦ hw0 e)
    dsimp only [Δf]; exact ⟨by linarith, by linarith⟩
  let EType := ↥Kept ⊕ (↥Def × GadgetIdx k M_pad)
  let eIdx : EType ≃ Fin (Fintype.card EType) := Fintype.equivFin EType
  let incE : EType → Finset (V ⊕ PadAtom k M_pad)
    | Sum.inl e => inc e.1
    | Sum.inr (z, g) => (gadgetEdge g).map (emb z)
  let wE : EType → ℝ
    | Sum.inl e => S_scale * w e.1
    | Sum.inr (z, g) => gadgetWeight (Δf z) g
  refine ⟨X_next, Fintype.card EType, fun i ↦ incE (eIdx.symm i), fun i ↦ wE (eIdx.symm i),
    Finset.subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [X_next, Finset.mem_union, Dummies, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, or_false]
  · intro r idx j m hm
    rcases Finset.mem_union.mp hm with hX | hD
    · exact (hround r idx j m hX).trans (Nat.lt_succ_self s)
    · rcases Finset.mem_image.mp hD with ⟨_, _, hEq⟩
      have hrs : s = r := (Prod.mk.inj (Sum.inr.inj hEq)).1
      omega
  · have hcardD : (Dummies.card : ℝ) ≤ (k : ℝ) * (M_pad : ℝ) * (X'.card : ℝ) := by
      have h1 : Dummies.card ≤ Fintype.card (↥Def × Fin k × Fin M_pad) :=
        Finset.card_image_le.trans_eq Finset.card_univ
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin] at h1
      have h2 := Nat.mul_le_mul_right (k * M_pad) (Finset.card_le_card hDefX)
      have hcast : (Dummies.card : ℝ) ≤ ((X'.card * (k * M_pad) : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      push_cast at hcast; linarith
    have hcardU : (X_next.card : ℝ) ≤ (X'.card : ℝ) + (Dummies.card : ℝ) := by
      exact_mod_cast Finset.card_union_le X' Dummies
    linarith
  · intro i; dsimp only
    rcases hx : eIdx.symm i with e | ⟨z, g⟩
    · dsimp only [incE]; exact (Finset.mem_filter.mp e.2).2.trans Finset.subset_union_left
    · dsimp only [incE]; intro u hu
      rcases Finset.mem_map.mp hu with ⟨⟨⟩ | ⟨j, m⟩, _, rfl⟩
      · exact Finset.mem_union_left _ (hDefX z.2)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(z, j, m), Finset.mem_univ _, rfl⟩)
  · intro i; dsimp only
    rcases hx : eIdx.symm i with e | ⟨z, g⟩
    · dsimp only [incE]; exact hinc_card e.1
    · dsimp only [incE]
      rw [Finset.card_map, (gadget_basic_and_degrees hk hMp (hΔ_bds z).1 (hΔ_bds z).2).1 g]
  · intro i; dsimp only
    rcases hx : eIdx.symm i with e | ⟨z, g⟩
    · dsimp only [wE]; exact mul_nonneg hS0.le (hw0 e.1)
    · dsimp only [wE]; exact ((gadget_basic_and_degrees hk hMp (hΔ_bds z).1 (hΔ_bds z).2).2.1 g).1
  · intro i; dsimp only
    rcases hx : eIdx.symm i with e | ⟨z, g⟩
    · dsimp only [wE]; exact hw_le e.1
    · dsimp only [wE]
      exact (((gadget_basic_and_degrees hk hMp (hΔ_bds z).1 (hΔ_bds z).2).2.1 g).2).trans hMp_γ
  · intro x hx
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ incE (eIdx.symm i)), wE (eIdx.symm i) =
        ∑ q : EType, if x ∈ incE q then wE q else 0 := by
      rw [Finset.sum_filter]
      exact eIdx.symm.sum_comp (fun q ↦ if x ∈ incE q then wE q else 0)
    rw [hsum_eq, Fintype.sum_sum_type]
    exact pad_degrees_in_interval hk hMp s X' Def hDefX hround eDef inc w hw0
      hS0 hε0 hdeg_good hdeg_def x hx
  · intro x hx y hy hxy
    have hsum_eq : ∑ i ∈ Finset.univ.filter
          (fun i ↦ x ∈ incE (eIdx.symm i) ∧ y ∈ incE (eIdx.symm i)), wE (eIdx.symm i) =
        ∑ q : EType, if x ∈ incE q ∧ y ∈ incE q then wE q else 0 := by
      rw [Finset.sum_filter]
      exact eIdx.symm.sum_comp (fun q ↦ if x ∈ incE q ∧ y ∈ incE q then wE q else 0)
    rw [hsum_eq, Fintype.sum_sum_type]
    exact pad_codegrees_le hk hMp s X' Def hDefX hround eDef inc w hw0
      hS0 hγ0 hMp_γ hdeg_def hcodeg x hx y hy hxy
  · intro i ⟨v, hvR', hvi⟩
    dsimp only at hvi ⊢
    rcases hx : eIdx.symm i with e | ⟨z, g⟩
    · rw [hx] at hvi
      exact hreal_orig e.1 (Finset.mem_filter.mp e.2).2 ⟨v, hvR', hvi⟩
    · rw [hx] at hvi; exfalso
      rcases Finset.mem_map.mp hvi with ⟨⟨⟩ | ⟨j, m⟩, _, hEq⟩
      · change z.1 = Sum.inl v at hEq
        exact (Finset.mem_sdiff.mp (hR'_disj v hvR')).2 (hEq ▸ z.2)
      · change Sum.inr (s, (eDef z).1, j, m) = Sum.inl v at hEq; cases hEq

end PaddedHypergraph

/-! ### Section 2: Multi-Round Iteration and Frankl–Rödl Near-Perfect Matching Lemma -/

section MainTheorem

private lemma exp_neg_le_pow_div {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) (T : ℕ) :
    Real.exp (-C / τ) ≤ (((T + 1 : ℕ) : ℝ) / C) ^ (T + 1) * τ ^ (T + 1) := by
  let x : ℝ := C / τ
  have hx_pos : 0 < x := div_pos hC hτ
  have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have h1 : x / ((T + 1 : ℕ) : ℝ) ≤ Real.exp (x / ((T + 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (x / ((T + 1 : ℕ) : ℝ))]
  have hpow : (x / ((T + 1 : ℕ) : ℝ)) ^ (T + 1) ≤ Real.exp x := by
    calc (x / ((T + 1 : ℕ) : ℝ)) ^ (T + 1)
        ≤ (Real.exp (x / ((T + 1 : ℕ) : ℝ))) ^ (T + 1) :=
          pow_le_pow_left₀ (by positivity) h1 (T + 1)
      _ = Real.exp (((T + 1 : ℕ) : ℝ) * (x / ((T + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp x := by congr 1; field_simp [hT_pos.ne']
  have hpos_pow : 0 < (x / ((T + 1 : ℕ) : ℝ)) ^ (T + 1) := pow_pos (div_pos hx_pos hT_pos) _
  have hinv : 1 / Real.exp x ≤ 1 / (x / ((T + 1 : ℕ) : ℝ)) ^ (T + 1) :=
    one_div_le_one_div_of_le hpos_pow hpow
  rw [show -C / τ = -x by dsimp only [x]; ring, Real.exp_neg, ← one_div]
  refine hinv.trans_eq ?_
  dsimp only [x]
  rw [← one_div_pow, ← mul_pow]; congr 1
  have := hC.ne'; have := hτ.ne'; have := hT_pos.ne'
  field_simp

private structure NibbleState {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (M_pad s : ℕ) (δ η W_mult ε_s γ_s : ℝ) where
  M_acc : Finset (Finset V)
  R : Finset V
  U_acc : Finset V
  X : Finset (V ⊕ PadAtom k M_pad)
  M_ed : ℕ
  inc : Fin M_ed → Finset (V ⊕ PadAtom k M_pad)
  w : Fin M_ed → ℝ
  isMatch : H.IsMatching M_acc
  cov : ∀ v : V, v ∈ matchingVerts M_acc ∨ v ∈ R ∨ v ∈ U_acc
  card_R : (R.card : ℝ) ≤ (1 - δ / 4) ^ s * (Fintype.card V : ℝ) +
    (s : ℝ) * η * (Fintype.card V : ℝ)
  pot_RU : (R.card : ℝ) + W_mult * (U_acc.card : ℝ) ≤
    (Fintype.card V : ℝ) + (s : ℝ) * η * (Fintype.card V : ℝ)
  sub_R : R.map Function.Embedding.inl ⊆ X
  disj_M : Disjoint ((matchingVerts M_acc).map Function.Embedding.inl) X
  round_lt : ∀ r idx j m, Sum.inr (r, idx, j, m) ∈ X → r < s
  card_X : (X.card : ℝ) ≤ (1 + (k : ℝ) * (M_pad : ℝ)) ^ s * (Fintype.card V : ℝ)
  inc_sub : ∀ i, inc i ⊆ X
  inc_card : ∀ i, (inc i).card = k
  w_nonneg : ∀ i, 0 ≤ w i
  w_le : ∀ i, w i ≤ γ_s
  deg_bds : ∀ x ∈ X,
    1 - ε_s ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ inc i), w i ∧
    ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ inc i), w i ≤ 1 + ε_s
  codeg_le : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ inc i ∧ y ∈ inc i), w i ≤ γ_s
  real_orig : ∀ i, (∃ v ∈ R, Sum.inl v ∈ inc i) →
    ∃ f ∈ H.edges, inc i = f.map Function.Embedding.inl

private lemma nibble_init_state {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (M_pad : ℕ) {δ η W_mult ε₀ τ D : ℝ}
    (hD_pos : 0 < D) (hD_inv : 1 / D ≤ τ) (hτ_ε₀ : τ ≤ ε₀)
    (hdeg_H : ∀ v : V, (1 - τ) * D < (H.degree v : ℝ) ∧ (H.degree v : ℝ) < (1 + τ) * D)
    (hcodeg_H : (H.maxPairCodegree : ℝ) < τ * D) :
    Nonempty (NibbleState H M_pad 0 δ η W_mult ε₀ τ) := by
  let eH : ↥H.edges ≃ Fin H.edges.card :=
    (Fintype.equivFin ↥H.edges).trans (finCongr (Fintype.card_coe H.edges))
  refine ⟨{
    M_acc := ∅
    R := Finset.univ
    U_acc := ∅
    X := Finset.univ.map Function.Embedding.inl
    M_ed := H.edges.card
    inc := fun i ↦ (eH.symm i).1.map Function.Embedding.inl
    w := fun _ ↦ 1 / D
    isMatch := H.isMatching_empty
    cov := fun v ↦ Or.inr (Or.inl (Finset.mem_univ v))
    card_R := by simp
    pot_RU := by simp
    sub_R := Subset.rfl
    disj_M := by simp [matchingVerts_empty]
    round_lt := by intro r idx j m hm; rcases Finset.mem_map.mp hm with ⟨v, _, h⟩; cases h
    card_X := by simp
    inc_sub := fun i u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨v, _, rfl⟩
      exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
    inc_card := fun i ↦ by rw [Finset.card_map]; exact H.edge_card _ (eH.symm i).2
    w_nonneg := fun _ ↦ by positivity
    w_le := fun _ ↦ hD_inv
    deg_bds := ?_
    codeg_le := ?_
    real_orig := fun i _ ↦ ⟨(eH.symm i).1, (eH.symm i).2, rfl⟩ }⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨v, _, rfl⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcnt : #(Finset.univ.filter fun i : Fin H.edges.card ↦
        (Sum.inl v : V ⊕ PadAtom k M_pad) ∈ (eH.symm i).1.map Function.Embedding.inl) =
        H.degree v := by
      rw [degree_def, incEdges_def]
      refine Finset.card_bij (fun i _ ↦ (eH.symm i).1)
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨(eH.symm i).2, by simpa using (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ h ↦ eH.symm.injective (Subtype.ext h))
        (fun e he ↦ ⟨eH ⟨e, (Finset.mem_filter.mp he).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩,
          by simp⟩)
    simp only [Function.Embedding.inl_apply]
    rw [hcnt]
    have hd1 := (hdeg_H v).1; have hd2 := (hdeg_H v).2
    have hτD := mul_le_mul_of_nonneg_right hτ_ε₀ hD_pos.le
    exact ⟨by rw [mul_one_div, le_div_iff₀ hD_pos]; linarith,
      by rw [mul_one_div, div_le_iff₀ hD_pos]; linarith⟩
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcnt : #(Finset.univ.filter fun i : Fin H.edges.card ↦
        (Sum.inl u : V ⊕ PadAtom k M_pad) ∈ (eH.symm i).1.map Function.Embedding.inl ∧
          (Sum.inl v : V ⊕ PadAtom k M_pad) ∈ (eH.symm i).1.map Function.Embedding.inl) =
        H.codegree {u, v} := by
      rw [codegree_def]
      refine Finset.card_bij (fun i _ ↦ (eH.symm i).1)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(eH.symm i).2, ?_⟩)
        (fun i₁ _ i₂ _ h ↦ eH.symm.injective (Subtype.ext h))
        (fun e he ↦ ⟨eH ⟨e, (Finset.mem_filter.mp he).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩)
      · rcases (Finset.mem_filter.mp hi).2 with ⟨hu_m, hv_m⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzv
        · simpa using hu_m
        · rw [Finset.mem_singleton.mp hzv]; simpa using hv_m
      · have hsub := (Finset.mem_filter.mp he).2
        simp only [eH.symm_apply_apply, Finset.mem_map, Function.Embedding.inl_apply,
          Sum.inl.injEq, exists_eq_right]
        exact ⟨hsub (Finset.mem_insert_self u {v}),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    simp only [Function.Embedding.inl_apply]
    rw [hcnt, mul_one_div, div_le_iff₀ hD_pos]
    have hc_le : (H.codegree {u, v} : ℝ) ≤ (H.maxPairCodegree : ℝ) := by
      exact_mod_cast H.codegree_pair_le_maxPairCodegree huv
    linarith

private lemma nibble_tail_error_le {k M_pad s T : ℕ} (hs_lt : s < T)
    {δ ε₀ S_scale τ η X_card n : ℝ}
    (hk_pos : 0 < (k : ℝ)) (hδ_pos : 0 < δ) (hε₀_pos : 0 < ε₀)
    (hS_ge1 : 1 ≤ S_scale) (hτ_pos : 0 < τ) (hn_nn : 0 ≤ n)
    (h1kMp : 1 + (k : ℝ) * (M_pad : ℝ) ≤ 5 * (k : ℝ) / τ)
    (hX_bd : X_card ≤ (1 + (k : ℝ) * (M_pad : ℝ)) ^ s * n)
    (hX_nn : 0 ≤ X_card)
    (hτ_K : τ ≤ η /
      (2 * (1 / (8 * (k : ℝ) * δ)) * (1 + 4 * (k : ℝ) / ε₀) * (5 * (k : ℝ)) ^ T *
        (((T + 1 : ℕ) : ℝ) / (δ * ε₀ ^ 2 / (20 * S_scale ^ T))) ^ (T + 1))) :
    let W_mult := 1 / (8 * (k : ℝ) * δ)
    let ε_s := (4 : ℝ) ^ s * ε₀
    let γ_s := S_scale ^ s * τ
    W_mult * (1 + 4 * (k : ℝ) / ε_s) * X_card *
      (2 * Real.exp (-δ * ε_s ^ 2 / (20 * γ_s))) ≤ η * n := by
  intro W_mult ε_s γ_s
  let B_mult : ℝ := 1 + 4 * (k : ℝ) / ε₀
  let C_exp : ℝ := δ * ε₀ ^ 2 / (20 * S_scale ^ T)
  let K_const : ℝ :=
    2 * W_mult * B_mult * (5 * (k : ℝ)) ^ T * (((T + 1 : ℕ) : ℝ) / C_exp) ^ (T + 1)
  have hW_pos : 0 < W_mult := by dsimp only [W_mult]; positivity
  have hB_pos : 0 < B_mult := by dsimp only [B_mult]; positivity
  have hC_pos : 0 < C_exp := by dsimp only [C_exp]; positivity
  have hK_pos : 0 < K_const := by dsimp only [K_const]; positivity
  have hB_le : 1 + 4 * (k : ℝ) / ε_s ≤ B_mult := by
    dsimp only [B_mult, ε_s]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    exact add_le_add_right
      (div_le_div_of_nonneg_left (by positivity) hε₀_pos (by nlinarith)) 1
  have hX_5k : X_card ≤ (5 * (k : ℝ) / τ) ^ T * n := by
    have hp1 : (1 + (k : ℝ) * (M_pad : ℝ)) ^ s ≤ (5 * (k : ℝ) / τ) ^ s :=
      pow_le_pow_left₀ (by positivity) h1kMp s
    have h5_ge1 : 1 ≤ 5 * (k : ℝ) / τ := by
      have h1 : (1 : ℝ) ≤ 1 + (k : ℝ) * (M_pad : ℝ) := le_add_of_nonneg_right (by positivity)
      exact h1.trans h1kMp
    have hp2 : (5 * (k : ℝ) / τ) ^ s ≤ (5 * (k : ℝ) / τ) ^ T :=
      pow_le_pow_right₀ h5_ge1 hs_lt.le
    exact hX_bd.trans (mul_le_mul_of_nonneg_right (hp1.trans hp2) hn_nn)
  have hexp_le : Real.exp (-δ * ε_s ^ 2 / (20 * γ_s)) ≤
      (((T + 1 : ℕ) : ℝ) / C_exp) ^ (T + 1) * τ ^ (T + 1) := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_le_pow_div hC_pos hτ_pos T)
    have h1 : C_exp / τ ≤ δ * ε_s ^ 2 / (20 * γ_s) := by
      dsimp only [C_exp, ε_s, γ_s]
      have he1 : ε₀ ^ 2 ≤ ((4 : ℝ) ^ s * ε₀) ^ 2 :=
        pow_le_pow_left₀ hε₀_pos.le
          (by have : (1 : ℝ) ≤ (4 : ℝ) ^ s := one_le_pow₀ (by norm_num); nlinarith) 2
      have hs1 : S_scale ^ s ≤ S_scale ^ T := pow_le_pow_right₀ hS_ge1 hs_lt.le
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : δ * ε₀ ^ 2 ≤ δ * ((4 : ℝ) ^ s * ε₀) ^ 2 :=
        mul_le_mul_of_nonneg_left he1 hδ_pos.le
      have hden : 20 * (S_scale ^ s * τ) ≤ 20 * S_scale ^ T * τ := by
        linarith [mul_le_mul_of_nonneg_right hs1 hτ_pos.le]
      calc δ * ε₀ ^ 2 * (20 * (S_scale ^ s * τ))
          ≤ δ * ε₀ ^ 2 * (20 * S_scale ^ T * τ) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ ≤ δ * ((4 : ℝ) ^ s * ε₀) ^ 2 * (20 * S_scale ^ T * τ) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith [show -C_exp / τ = -(C_exp / τ) by ring,
      show -δ * ε_s ^ 2 / (20 * γ_s) = -(δ * ε_s ^ 2 / (20 * γ_s)) by ring]
  calc W_mult * (1 + 4 * (k : ℝ) / ε_s) * X_card *
        (2 * Real.exp (-δ * ε_s ^ 2 / (20 * γ_s)))
      ≤ W_mult * B_mult * ((5 * (k : ℝ) / τ) ^ T * n) *
          (2 * ((((T + 1 : ℕ) : ℝ) / C_exp) ^ (T + 1) * τ ^ (T + 1))) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB_le hW_pos.le) hX_5k
          hX_nn (by positivity))
          (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
          (by positivity) (by positivity)
    _ = K_const * τ * n := by
        dsimp only [K_const]; rw [div_pow, pow_succ τ T]
        have hτT_ne : τ ^ T ≠ 0 := pow_ne_zero T hτ_pos.ne'
        field_simp [hτT_ne]
    _ ≤ η * n := by
        change τ ≤ η / K_const at hτ_K
        have hKτ : K_const * τ ≤ η := by
          have h1 : τ * K_const ≤ η := (le_div_iff₀ hK_pos).mp hτ_K
          linarith
        exact mul_le_mul_of_nonneg_right hKτ hn_nn

private lemma nibble_union_isMatching {k M_pad M : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) {M_acc : Finset (Finset V)} (hM_acc : H.IsMatching M_acc)
    {X : Finset (V ⊕ PadAtom k M_pad)} {R : Finset V}
    (hdisj_M : Disjoint ((matchingVerts M_acc).map Function.Embedding.inl) X)
    {inc : Fin M → Finset (V ⊕ PadAtom k M_pad)} (hinc_sub : ∀ i, inc i ⊆ X)
    (hreal_orig : ∀ i, (∃ v ∈ R, Sum.inl v ∈ inc i) →
      ∃ f ∈ H.edges, inc i = f.map Function.Embedding.inl)
    {ℳ : Finset (Fin M)}
    (hℳ_pw : ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) :
    let ℳ_real := ℳ.filter (fun i ↦ ∃ v ∈ R, Sum.inl v ∈ inc i)
    let M_step := ℳ_real.image (fun i ↦ Finset.univ.filter (fun v : V ↦ Sum.inl v ∈ inc i))
    H.IsMatching (M_acc ∪ M_step) := by
  intro ℳ_real M_step
  have hMa := (H.isMatching_def M_acc).mp hM_acc
  refine (H.isMatching_def _).mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Finset.mem_union.mp he with h1 | h2
    · exact hMa.1 h1
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      rcases hreal_orig i (Finset.mem_filter.mp hi).2 with ⟨f, hfH, hinc_f⟩
      have hfeq : Finset.univ.filter (fun v : V ↦ Sum.inl v ∈ inc i) = f := by
        ext v; simp [hinc_f]
      exact hfeq ▸ hfH
  · change Disjoint e₁ e₂
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2 | h2
    · exact hMa.2 h1 h2 hne
    · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        Finset.disjoint_left.mp hdisj_M
          (Finset.mem_map.mpr ⟨v, mem_matchingVerts_iff.mpr ⟨e₁, h1, hv1⟩, rfl⟩)
          (hinc_sub i (Finset.mem_filter.mp hv2).2)
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      exact Finset.disjoint_right.mpr fun v hv2 hv1 ↦
        Finset.disjoint_left.mp hdisj_M
          (Finset.mem_map.mpr ⟨v, mem_matchingVerts_iff.mpr ⟨e₂, h2, hv2⟩, rfl⟩)
          (hinc_sub i (Finset.mem_filter.mp hv1).2)
    · rcases Finset.mem_image.mp h1 with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, hi₂, hEq⟩
      have hd := hℳ_pw i₁ (Finset.mem_filter.mp hi₁).1 i₂ (Finset.mem_filter.mp hi₂).1
        (fun h ↦ hne (h ▸ hEq))
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      have hv2' : v ∈ Finset.univ.filter (fun u : V ↦ Sum.inl u ∈ inc i₂) := hEq ▸ hv2
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hv1).2
        (Finset.mem_filter.mp hv2').2

private lemma nibble_advance_state {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (H : UniformHypergraph k V) {M_pad s T : ℕ} (hMp2 : 2 ≤ M_pad) (hs_lt : s < T)
    {δ η ε₀ τ : ℝ} (hδ_pos : 0 < δ) (hδ_k : δ ≤ 1 / (16 * (k : ℝ))) (hδ_le1 : δ ≤ 1)
    (hη_pos : 0 < η) (hε₀_pos : 0 < ε₀) (hε₀_def : ε₀ = 1 / (8 * (4 : ℝ) ^ T))
    (hτ_pos : 0 < τ)
    (hMp_γ₀ : 2 / (M_pad : ℝ) ≤ τ)
    (h1kMp : 1 + (k : ℝ) * (M_pad : ℝ) ≤ 5 * (k : ℝ) / τ)
    (hτ_nibble : τ ≤ ε₀ / ((k : ℝ) ^ 2 * (Real.exp (((k - 1 : ℕ) : ℝ) * δ)) ^ T))
    (hτ_K : τ ≤ η /
      (2 * (1 / (8 * (k : ℝ) * δ)) * (1 + 4 * (k : ℝ) / ε₀) * (5 * (k : ℝ)) ^ T *
        (((T + 1 : ℕ) : ℝ) /
          (δ * ε₀ ^ 2 / (20 * (Real.exp (((k - 1 : ℕ) : ℝ) * δ)) ^ T))) ^ (T + 1)))
    (st : NibbleState H M_pad s δ η (1 / (8 * (k : ℝ) * δ))
      ((4 : ℝ) ^ s * ε₀) ((Real.exp (((k - 1 : ℕ) : ℝ) * δ)) ^ s * τ)) :
    Nonempty (NibbleState H M_pad (s + 1) δ η (1 / (8 * (k : ℝ) * δ))
      ((4 : ℝ) ^ (s + 1) * ε₀)
      ((Real.exp (((k - 1 : ℕ) : ℝ) * δ)) ^ (s + 1) * τ)) := by
  let n : ℕ := Fintype.card V
  let S_scale : ℝ := Real.exp (((k - 1 : ℕ) : ℝ) * δ)
  let W_mult : ℝ := 1 / (8 * (k : ℝ) * δ)
  let ε_s : ℝ := (4 : ℝ) ^ s * ε₀
  let γ_s : ℝ := S_scale ^ s * τ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hS_ge1 : 1 ≤ S_scale := Real.one_le_exp (by positivity)
  have hW_pos : 0 < W_mult := by dsimp only [W_mult]; positivity
  have hεs_pos : 0 < ε_s := by dsimp only [ε_s]; positivity
  have hεs_le8 : ε_s ≤ 1 / 8 := by
    dsimp only [ε_s]; rw [hε₀_def]
    have hp : (4 : ℝ) ^ s ≤ (4 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hs_lt.le
    calc (4 : ℝ) ^ s * (1 / (8 * (4 : ℝ) ^ T))
        ≤ (4 : ℝ) ^ T * (1 / (8 * (4 : ℝ) ^ T)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = 1 / 8 := by field_simp
  have hγs_pos : 0 < γ_s := by dsimp only [γ_s]; positivity
  have hγ_ε : (k : ℝ) ^ 2 * γ_s ≤ ε_s := by
    have hp : S_scale ^ s ≤ S_scale ^ T := pow_le_pow_right₀ hS_ge1 hs_lt.le
    have h1 : (k : ℝ) ^ 2 * γ_s ≤ (k : ℝ) ^ 2 * S_scale ^ T * τ := by
      dsimp only [γ_s]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by positivity)) hτ_pos.le
    have h2 : (k : ℝ) ^ 2 * S_scale ^ T * τ ≤ ε₀ := by
      have := (le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2 * S_scale ^ T)).mp hτ_nibble
      linarith
    have h3 : ε₀ ≤ ε_s := by
      dsimp only [ε_s]
      have : (1 : ℝ) ≤ (4 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hγ_δ : 4 * δ * (k : ℝ) * γ_s ≤ ε_s := by
    have h4δk : 4 * δ * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hδ_k (by positivity : 0 ≤ 4 * (k : ℝ))
      field_simp [hk_pos.ne'] at hmul; linarith
    exact (mul_le_mul_of_nonneg_right h4δk hγs_pos.le).trans hγ_ε
  rcases exists_nibble_deficit_step hk st.X (st.R.map Function.Embedding.inl) st.sub_R
    st.inc st.inc_sub st.inc_card st.w
    st.w_nonneg hεs_pos hεs_le8 hδ_k hδ_pos hγs_pos st.w_le hγ_ε hγ_δ st.deg_bds st.codeg_le with
    ⟨ℳ, X', Def, hℳ_pw, hX'X, hDefX', hℳ_disj_X', hdeg_good, hdeg_def, hobj_bd⟩
  let ℳ_real := ℳ.filter (fun i ↦ ∃ v ∈ st.R, Sum.inl v ∈ st.inc i)
  let M_step : Finset (Finset V) :=
    ℳ_real.image (fun i ↦ Finset.univ.filter (fun v : V ↦ Sum.inl v ∈ st.inc i))
  have hM_union : H.IsMatching (st.M_acc ∪ M_step) :=
    nibble_union_isMatching H st.isMatch st.disj_M st.inc_sub st.real_orig hℳ_pw
  let R' := st.R.filter (fun v ↦ Sum.inl v ∈ X' \ Def)
  let U_step := st.R.filter (fun v ↦ (∀ e ∈ ℳ, Sum.inl v ∉ st.inc e) ∧ Sum.inl v ∉ X' \ Def)
  have herr_le := nibble_tail_error_le hs_lt hk_pos hδ_pos hε₀_pos hS_ge1 hτ_pos
    (Nat.cast_nonneg n) h1kMp st.card_X (Nat.cast_nonneg st.X.card) hτ_K
  have hR'_eq : ((st.R.map Function.Embedding.inl).filter (fun u ↦ u ∈ X' \ Def)).card =
      R'.card := by
    rw [Finset.filter_map, Finset.card_map]; rfl
  have hU_eq : ((st.R.map Function.Embedding.inl).filter
      (fun u ↦ (∀ e ∈ ℳ, u ∉ st.inc e) ∧ u ∉ X' \ Def)).card = U_step.card := by
    rw [Finset.filter_map, Finset.card_map]; rfl
  have hR_eq : (st.R.map (Function.Embedding.inl : V ↪ V ⊕ PadAtom k M_pad)).card =
      st.R.card := Finset.card_map _
  have hcomb : (R'.card : ℝ) + W_mult * (U_step.card : ℝ) ≤
      (1 - δ / 4) * (st.R.card : ℝ) + η * (n : ℝ) := by
    dsimp only at hobj_bd
    rw [hR'_eq, hU_eq, hR_eq] at hobj_bd
    dsimp only [R', U_step, W_mult, ε_s, γ_s, S_scale, n] at hobj_bd herr_le ⊢
    linarith
  have hR'_bd : (R'.card : ℝ) ≤
      (1 - δ / 4) ^ (s + 1) * (n : ℝ) + ((s + 1 : ℕ) : ℝ) * η * (n : ℝ) := by
    have h1 : (R'.card : ℝ) ≤ (1 - δ / 4) * (st.R.card : ℝ) + η * (n : ℝ) := by
      have : 0 ≤ W_mult * (U_step.card : ℝ) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left st.card_R (by linarith : 0 ≤ 1 - δ / 4)
    have h3 : (1 - δ / 4) * ((s : ℝ) * η * (n : ℝ)) ≤ (s : ℝ) * η * (n : ℝ) :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    push_cast; rw [pow_succ']; linarith
  have hpot_next : (R'.card : ℝ) + W_mult * ((st.U_acc ∪ U_step).card : ℝ) ≤
      (n : ℝ) + ((s + 1 : ℕ) : ℝ) * η * (n : ℝ) := by
    have hcu : ((st.U_acc ∪ U_step).card : ℝ) ≤ (st.U_acc.card : ℝ) + (U_step.card : ℝ) := by
      exact_mod_cast Finset.card_union_le st.U_acc U_step
    have hWu := mul_le_mul_of_nonneg_left hcu hW_pos.le
    have h1R : (1 - δ / 4) * (st.R.card : ℝ) ≤ (st.R.card : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    have hprev := st.pot_RU
    dsimp only [W_mult, n] at hprev hWu hcomb ⊢
    push_cast; linarith
  have hMp_γnext : 2 / (M_pad : ℝ) ≤ S_scale ^ (s + 1) * τ :=
    hMp_γ₀.trans (by
      have : (1 : ℝ) ≤ S_scale ^ (s + 1) := one_le_pow₀ hS_ge1; nlinarith)
  rcases exists_padded_hypergraph (S_scale := S_scale) (ε_next := (4 : ℝ) ^ (s + 1) * ε₀)
    (γ_next := S_scale ^ (s + 1) * τ) hk hMp2 s H X' Def hDefX'
    (fun r idx j m hm ↦ st.round_lt r idx j m (hX'X hm)) st.inc st.inc_card st.w st.w_nonneg
    (Real.exp_pos (((k - 1 : ℕ) : ℝ) * δ)) (by positivity) (by positivity) hMp_γnext
    (fun e ↦ by
      dsimp only [S_scale]; rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (st.w_le e)
        (Real.exp_pos (((k - 1 : ℕ) : ℝ) * δ)).le).trans_eq (mul_assoc _ _ _).symm)
    (fun x hx y hy hxy ↦ by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
        fun e _ _ ↦ st.w_nonneg e).trans (st.codeg_le x (hX'X hx) y (hX'X hy) hxy))
        (Real.exp_pos (((k - 1 : ℕ) : ℝ) * δ)).le).trans_eq (mul_assoc _ _ _).symm)
    (by rw [pow_succ', mul_assoc]; exact hdeg_good)
    hdeg_def R' (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    (fun e _ ⟨v, hvR', hve⟩ ↦ st.real_orig e ⟨v, (Finset.mem_filter.mp hvR').1, hve⟩) with
    ⟨X_next, M_next, inc_next, w_next, hX'_sub, hXin_iff, hround_next, hXnext_card,
      hinc_n_sub, hinc_n_card, hw_n0, hw_n_γ, hdeg_n, hcodeg_n, hreal_n⟩
  refine ⟨{
    M_acc := st.M_acc ∪ M_step, R := R', U_acc := st.U_acc ∪ U_step, X := X_next
    M_ed := M_next, inc := inc_next, w := w_next, isMatch := hM_union
    cov := fun v ↦ by
      rcases st.cov v with hMa | hvR | hvU
      · rcases mem_matchingVerts_iff.mp hMa with ⟨e, he, hve⟩
        exact Or.inl (mem_matchingVerts_iff.mpr ⟨e, Finset.mem_union_left _ he, hve⟩)
      · by_cases hvR' : Sum.inl v ∈ X' \ Def
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hvR, hvR'⟩))
        · by_cases hhit : ∃ i ∈ ℳ, Sum.inl v ∈ st.inc i
          · rcases hhit with ⟨i, hiℳ, hvi⟩
            have hi_r : i ∈ ℳ_real := Finset.mem_filter.mpr ⟨hiℳ, v, hvR, hvi⟩
            exact Or.inl (mem_matchingVerts_iff.mpr
              ⟨Finset.univ.filter (fun u : V ↦ Sum.inl u ∈ st.inc i),
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi_r),
                Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvi⟩⟩)
          · push Not at hhit
            exact Or.inr (Or.inr (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hvR, hhit, hvR'⟩)))
      · exact Or.inr (Or.inr (Finset.mem_union_left _ hvU))
    card_R := hR'_bd
    pot_RU := hpot_next
    sub_R := fun u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
      exact hX'_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2).1
    disj_M := Finset.disjoint_left.mpr fun u huM huXn ↦ by
      rcases Finset.mem_map.mp huM with ⟨v, hvM, rfl⟩
      have hvX' : (Sum.inl v : V ⊕ PadAtom k M_pad) ∈ X' := (hXin_iff v).mp huXn
      rcases mem_matchingVerts_iff.mp hvM with ⟨e, heU, hve⟩
      rcases Finset.mem_union.mp heU with h1 | h2
      · exact Finset.disjoint_left.mp st.disj_M
          (Finset.mem_map.mpr ⟨v, mem_matchingVerts_iff.mpr ⟨e, h1, hve⟩, rfl⟩) (hX'X hvX')
      · rcases Finset.mem_image.mp h2 with ⟨i, hi_r, rfl⟩
        exact Finset.disjoint_left.mp (hℳ_disj_X' i (Finset.mem_filter.mp hi_r).1)
          (Finset.mem_filter.mp hve).2 hvX'
    round_lt := hround_next
    card_X := by
      calc (X_next.card : ℝ)
          ≤ (1 + (k : ℝ) * (M_pad : ℝ)) * (X'.card : ℝ) := hXnext_card
        _ ≤ (1 + (k : ℝ) * (M_pad : ℝ)) * (st.X.card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hX'X) (by positivity)
        _ ≤ (1 + (k : ℝ) * (M_pad : ℝ)) * ((1 + (k : ℝ) * (M_pad : ℝ)) ^ s * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left st.card_X (by positivity)
        _ = (1 + (k : ℝ) * (M_pad : ℝ)) ^ (s + 1) * (n : ℝ) := by rw [pow_succ']; ring
    inc_sub := hinc_n_sub, inc_card := hinc_n_card, w_nonneg := hw_n0
    w_le := hw_n_γ, deg_bds := hdeg_n, codeg_le := hcodeg_n, real_orig := hreal_n }⟩

/-- **Frankl–Rödl Near-Perfect Matching Lemma**:
for every integer `k ≥ 2` and real `ε > 0`, there exist `τ > 0` and `d₀ > 0` depending only on
`(k, ε)` such that for every `D ≥ d₀` and every finite `k`-uniform hypergraph `H` on `V` satisfying
`(1 - τ) * D < deg_H(v) < (1 + τ) * D` for all `v : V` and `Δ₂(H) < τ * D`, `H` contains a matching
`M_alm` covering all but at most `ε * |V|` vertices. -/
theorem exists_almost_perfect_matching_of_regular_small_codegree.{u}
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ d₀ : ℝ, 0 < τ ∧ 0 < d₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {D : ℝ},
        d₀ ≤ D →
        (∀ v : V, (1 - τ) * D < (H.degree v : ℝ) ∧ (H.degree v : ℝ) < (1 + τ) * D) →
        (H.maxPairCodegree : ℝ) < τ * D →
        ∃ M_alm : Finset (Finset V),
          H.IsMatching M_alm ∧
          (((Finset.univ \ matchingVerts M_alm).card : ℝ) ≤ ε * (Fintype.card V : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let ε₁ : ℝ := min (ε / 2) (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (by norm_num)
  have hε₁_le4 : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hε₁_le_ε : ε₁ ≤ ε := (min_le_left _ _).trans (by linarith)
  have h4ε₁_ge1 : 1 ≤ 4 / ε₁ := (one_le_div hε₁_pos).mpr (by linarith)
  let L : ℝ := Real.log (4 / ε₁) + 1
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg h4ε₁_ge1]
  let δ : ℝ := min (1 / (16 * (k : ℝ))) (ε₁ / (256 * (k : ℝ) * L))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_k : δ ≤ 1 / (16 * (k : ℝ)) := min_le_left _ _
  have hδ_L : δ ≤ ε₁ / (256 * (k : ℝ) * L) := min_le_right _ _
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hδ_le1 : δ ≤ 1 := hδ_k.trans ((div_le_one (by positivity)).mpr (by linarith))
  let T : ℕ := Nat.ceil ((4 / δ) * Real.log (4 / ε₁)) + 1
  have hT_pos : 0 < (T : ℝ) := by dsimp only [T]; positivity
  have hT_ub : (T : ℝ) ≤ (4 / δ) * L := by
    have hc := Nat.ceil_lt_add_one
      (mul_nonneg (by positivity : 0 ≤ 4 / δ) (Real.log_nonneg h4ε₁_ge1))
    have h4δ : 2 ≤ 4 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    dsimp only [T, L]; push_cast; linarith
  let ε₀ : ℝ := 1 / (8 * (4 : ℝ) ^ T)
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  let S_scale : ℝ := Real.exp (((k - 1 : ℕ) : ℝ) * δ)
  let W_mult : ℝ := 1 / (8 * (k : ℝ) * δ)
  have hW_pos : 0 < W_mult := by dsimp only [W_mult]; positivity
  let K_const : ℝ := 2 * W_mult * (1 + 4 * (k : ℝ) / ε₀) * (5 * (k : ℝ)) ^ T *
    (((T + 1 : ℕ) : ℝ) / (δ * ε₀ ^ 2 / (20 * S_scale ^ T))) ^ (T + 1)
  let η : ℝ := ε₁ / (4 * (T : ℝ))
  let τ : ℝ := min (min (1 / 2) ε₀) (min (ε₀ / ((k : ℝ) ^ 2 * S_scale ^ T)) (η / K_const))
  have hτ_pos : 0 < τ :=
    lt_min (lt_min (by norm_num) hε₀_pos) (lt_min (by positivity) (by positivity))
  have hτ_half : τ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ_ε₀ : τ ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_nibble : τ ≤ ε₀ / ((k : ℝ) ^ 2 * S_scale ^ T) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hτ_K : τ ≤ η / K_const := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ, max 1 (1 / τ), hτ_pos, by positivity, ?_⟩
  intro V _ _ H D hD hdeg_H hcodeg_H
  let n : ℕ := Fintype.card V
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hD_inv_le : 1 / D ≤ τ := by
    have : 1 / τ ≤ D := (le_max_right 1 (1 / τ)).trans hD
    exact (div_le_iff₀ hD_pos).mpr (((div_le_iff₀ hτ_pos).mp this).trans_eq (mul_comm _ _))
  let M_pad : ℕ := max 2 (Nat.ceil (2 / τ))
  have hMp_γ₀ : 2 / (M_pad : ℝ) ≤ τ := by
    have hc : 2 / τ ≤ (M_pad : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (2 / τ)))
    have hMp_pos : (0 : ℝ) < (M_pad : ℝ) := by
      exact_mod_cast (by dsimp only [M_pad]; omega : 0 < M_pad)
    exact (div_le_iff₀ hMp_pos).mpr (((div_le_iff₀ hτ_pos).mp hc).trans_eq (mul_comm _ _))
  have h1kMp : 1 + (k : ℝ) * (M_pad : ℝ) ≤ 5 * (k : ℝ) / τ := by
    have hMp_ub : (M_pad : ℝ) ≤ 4 / τ := by
      have hceil_lt : (Nat.ceil (2 / τ) : ℝ) < 2 / τ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_le : 1 ≤ 2 / τ := (one_le_div hτ_pos).mpr (by linarith)
      have h2_le : (2 : ℝ) ≤ 4 / τ := (le_div_iff₀ hτ_pos).mpr (by linarith)
      have h24 : 2 / τ + 2 / τ = 4 / τ := by ring
      dsimp only [M_pad]; rw [Nat.cast_max, Nat.cast_ofNat]
      exact max_le h2_le (by linarith)
    have h1_div : (1 : ℝ) ≤ (k : ℝ) / τ := (one_le_div hτ_pos).mpr (by linarith)
    have hkm := mul_le_mul_of_nonneg_left hMp_ub hk_pos.le
    linarith [show (k : ℝ) * (4 / τ) = 4 * (k : ℝ) / τ by ring,
      show (k : ℝ) / τ + 4 * (k : ℝ) / τ = 5 * (k : ℝ) / τ by ring]
  have hloop : ∀ s ≤ T, Nonempty (NibbleState H M_pad s δ η W_mult
      ((4 : ℝ) ^ s * ε₀) (S_scale ^ s * τ)) := by
    intro s hsT
    induction s with
    | zero =>
      simpa using nibble_init_state H M_pad hD_pos hD_inv_le hτ_ε₀ hdeg_H hcodeg_H
    | succ s ih =>
      rcases ih (Nat.le_of_succ_le hsT) with ⟨st⟩
      exact nibble_advance_state hk H (le_max_left 2 _) (Nat.lt_of_succ_le hsT)
        hδ_pos hδ_k hδ_le1 (by dsimp only [η]; positivity) hε₀_pos rfl hτ_pos
        hMp_γ₀ h1kMp hτ_nibble hτ_K st
  rcases hloop T le_rfl with ⟨stT⟩
  refine ⟨stT.M_acc, stT.isMatch, ?_⟩
  have hsub_uncov : Finset.univ \ matchingVerts stT.M_acc ⊆ stT.R ∪ stT.U_acc := fun v hv ↦ by
    rcases stT.cov v with hM | hR | hU
    · exact ((Finset.mem_sdiff.mp hv).2 hM).elim
    · exact Finset.mem_union_left _ hR
    · exact Finset.mem_union_right _ hU
  have huncov_card : ((Finset.univ \ matchingVerts stT.M_acc).card : ℝ) ≤
      (stT.R.card : ℝ) + (stT.U_acc.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_uncov).trans (Finset.card_union_le _ _)
  have hpow_T : (1 - δ / 4) ^ T ≤ ε₁ / 4 := by
    have h1 : 1 - δ / 4 ≤ Real.exp (-δ / 4) := by
      linarith [Real.add_one_le_exp (-δ / 4), show 1 + (-δ / 4) = 1 - δ / 4 by ring]
    calc (1 - δ / 4) ^ T
        ≤ (Real.exp (-δ / 4)) ^ T := pow_le_pow_left₀ (by linarith) h1 T
      _ = Real.exp ((T : ℝ) * (-δ / 4)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (4 / ε₁)) := by
          refine Real.exp_le_exp.mpr ?_
          have hT_ge : (4 / δ) * Real.log (4 / ε₁) ≤ (T : ℝ) := by
            have hc := Nat.le_ceil ((4 / δ) * Real.log (4 / ε₁))
            dsimp only [T]; push_cast; linarith
          have hmul := mul_le_mul_of_nonneg_right hT_ge (by positivity : 0 ≤ δ / 4)
          have hcan : ((4 / δ) * Real.log (4 / ε₁)) * (δ / 4) = Real.log (4 / ε₁) := by
            field_simp [hδ_pos.ne']
          linarith
      _ = ε₁ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hRT_final : (stT.R.card : ℝ) ≤ (ε₁ / 2) * (n : ℝ) := by
    have hTη : (T : ℝ) * η = ε₁ / 4 := by dsimp only [η]; field_simp [hT_pos.ne']
    have h1 := mul_le_mul_of_nonneg_right hpow_T (Nat.cast_nonneg n)
    have h2 := stT.card_R; dsimp only [n] at *; nlinarith
  have hUT_final : (stT.U_acc.card : ℝ) ≤ (ε₁ / 2) * (n : ℝ) := by
    have hTη : (T : ℝ) * η = ε₁ / 4 := by dsimp only [η]; field_simp [hT_pos.ne']
    have hWU : W_mult * (stT.U_acc.card : ℝ) ≤ 2 * (n : ℝ) := by
      have hp : (stT.R.card : ℝ) + W_mult * (stT.U_acc.card : ℝ) ≤
          (n : ℝ) + (T : ℝ) * η * (n : ℝ) := stT.pot_RU
      have hR0 : 0 ≤ (stT.R.card : ℝ) := Nat.cast_nonneg _
      have h1 : (T : ℝ) * η * (n : ℝ) ≤ (n : ℝ) := by
        rw [hTη]; exact mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith)
      linarith
    have hU2W : (stT.U_acc.card : ℝ) ≤ (2 / W_mult) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hW_pos]; linarith
    have h2W : 2 / W_mult ≤ ε₁ / 2 := by
      have heq : 2 / W_mult = 16 * (k : ℝ) * δ := by
        dsimp only [W_mult]; field_simp [hk_pos.ne', hδ_pos.ne']; ring
      rw [heq]
      have h1 := (le_div_iff₀ (by positivity : 0 < 256 * (k : ℝ) * L)).mp hδ_L
      have h2 : (k : ℝ) * δ ≤ (k : ℝ) * δ * L := by
        nlinarith [mul_pos hk_pos hδ_pos]
      linarith
    exact hU2W.trans (mul_le_mul_of_nonneg_right h2W (Nat.cast_nonneg n))
  calc ((Finset.univ \ matchingVerts stT.M_acc).card : ℝ)
      ≤ (stT.R.card : ℝ) + (stT.U_acc.card : ℝ) := huncov_card
    _ ≤ (ε₁ / 2) * (n : ℝ) + (ε₁ / 2) * (n : ℝ) := add_le_add hRT_final hUT_final
    _ = ε₁ * (n : ℝ) := by ring
    _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right hε₁_le_ε (Nat.cast_nonneg n)

end MainTheorem

end UniformHypergraph

end TauCeti
