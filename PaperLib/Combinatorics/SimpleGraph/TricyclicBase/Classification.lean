module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Sufficiency
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Shapes
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Geng–Li Classification of Pendant-Free Tricyclic Graphs

This module proves Geng–Li's structural classification of pendant-free tricyclic graphs: a finite
simple graph `H` is tricyclic with minimum degree at least `2` if and only if `H` belongs to one
of the eight canonical tricyclic base families `SimpleGraph.IsTricyclicBase1` through
`SimpleGraph.IsTricyclicBase8` defined in
`PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs` (with sufficiency proved in
`PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Sufficiency`).

## Main declarations

* `SimpleGraph.isTricyclic_minDegree_two_iff`: Geng–Li's classification theorem.
* `SimpleGraph.completeGraph_four_isTricyclicBase8`: positive witness (`K₄ ∈ 𝒯₈`).
* `SimpleGraph.not_isTricyclicBase6_completeGraph_four`: negative separation witness (`K₄ ∉ 𝒯₆`).
-/

namespace SimpleGraph

section TricyclicBaseClassification

/-! ### 1. Finite Multigraph Classification on `r ∈ {1, 2, 3, 4}` Branch Vertices -/

private theorem deg_eq_pairCard_sum {r m : ℕ} (src dst : Fin m → Fin r) (b : Fin r) :
    (Finset.univ.filter fun e : Fin m ↦ src e = b).card +
      (Finset.univ.filter fun e : Fin m ↦ dst e = b).card =
    2 * pairCard src dst b b +
      ∑ u ∈ Finset.univ.erase b, pairCard src dst b u := by
  classical
  have h1 : ∀ e : Fin m,
      (if src e = b then 1 else 0) + (if dst e = b then 1 else 0) =
      2 * (if s(src e, dst e) = s(b, b) then 1 else 0) +
        ∑ u ∈ Finset.univ.erase b, (if s(src e, dst e) = s(b, u) then 1 else 0) := by
    intro e
    by_cases hs : src e = b <;> by_cases hd : dst e = b
    · have h0 : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          rw [ite_eq_right_iff]; intro h
          rw [hs, hd, Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h2.symm (Finset.ne_of_mem_erase hu)
          · exact absurd h1.symm (Finset.ne_of_mem_erase hu)
      rw [h0]; simp [hs, hd]
    · have h1' : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (dst e)]
        · simp [hs]
        · intro u _ hne
          rw [ite_eq_right_iff]; intro h
          rw [hs, Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd h2.symm hne
          · exact absurd h2 hd
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩) h
      rw [h1']; simp [hs, hd]
    · have h1' : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single (src e)]
        · simp [hd, Sym2.eq_swap]
        · intro u _ hne
          rw [ite_eq_right_iff]; intro h
          rw [hd, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hs
          · exact absurd h1.symm hne
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩) h
      rw [h1']; simp [hs, hd]
    · have hnot : s(src e, dst e) ≠ s(b, b) := fun h ↦ by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hs h1
        · exact hd h2
      have h0 : ∑ u ∈ Finset.univ.erase b,
          (if s(src e, dst e) = s(b, u) then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          rw [ite_eq_right_iff]; intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hs
          · exact absurd h2 hd
      rw [h0]; simp [hs, hd, hnot]
  simp only [pairCard_def, Finset.card_filter]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (s := Finset.univ.erase b),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ h1 e

private theorem sum_pairCard_eq {r m : ℕ} (src dst : Fin m → Fin r) :
    ∑ p : Sym2 (Fin r), (Finset.univ.filter fun e : Fin m ↦ s(src e, dst e) = p).card = m := by
  simpa using (Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m ↦ s(src e, dst e))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

private theorem pairCard_pos_of_cut {r m : ℕ} {src dst : Fin m → Fin r}
    (hConn : ∀ u v : Fin r, Relation.ReflTransGen
      (fun x y : Fin r ↦ ∃ e, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v)
    (S : Finset (Fin r)) (hS : S.Nonempty) (hSc : ∃ v : Fin r, v ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, 0 < pairCard src dst u v := by
  obtain ⟨u₀, hu₀⟩ := hS; obtain ⟨v₀, hv₀⟩ := hSc
  suffices ∀ {x y : Fin r}, Relation.ReflTransGen
      (fun a b : Fin r ↦ ∃ e, (src e = a ∧ dst e = b) ∨ (dst e = a ∧ src e = b)) x y →
      x ∈ S → y ∉ S → ∃ u ∈ S, ∃ v ∉ S, 0 < pairCard src dst u v from this (hConn u₀ v₀) hu₀ hv₀
  intro x y h; induction h with
  | refl => intro h1 h2; exact absurd h1 h2
  | @tail b c _ hbc ih =>
    intro hx hc; by_cases hb : b ∈ S
    · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hbc
      · exact ⟨src e, hb, dst e, hc, Finset.card_pos.mpr ⟨e, by simp⟩⟩
      · exact ⟨dst e, hb, src e, hc, Finset.card_pos.mpr ⟨e, by simp [Sym2.eq_swap]⟩⟩
    · exact ih hx hb

private abbrev TricyclicBaseUnion {V : Type*} (H : SimpleGraph V) : Prop :=
  H.IsTricyclicBase1 ∨ H.IsTricyclicBase2 ∨ H.IsTricyclicBase3 ∨ H.IsTricyclicBase4 ∨
  H.IsTricyclicBase5 ∨ H.IsTricyclicBase6 ∨ H.IsTricyclicBase7 ∨ H.IsTricyclicBase8

private theorem tricyclic_union_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : TricyclicBaseUnion H) : TricyclicBaseUnion G := by
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (e.isTricyclicBase1_iff.mpr h)
  · exact Or.inr <| Or.inl (e.isTricyclicBase2_iff.mpr h)
  · exact Or.inr <| Or.inr <| Or.inl (e.isTricyclicBase3_iff.mpr h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl (e.isTricyclicBase4_iff.mpr h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (e.isTricyclicBase5_iff.mpr h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (e.isTricyclicBase6_iff.mpr h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (e.isTricyclicBase7_iff.mpr h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      (e.isTricyclicBase8_iff.mpr h)

/-- Helper: sort the branch vertices `Fin r` by a permutation so that `pairCard` self-loop counts
become non-decreasing. -/
private theorem exists_perm_mono_loops {r m : ℕ} (src dst : Fin m → Fin r) :
    ∃ π : Equiv.Perm (Fin r),
      ∀ u v : Fin r, u.1 ≤ v.1 →
        pairCard (fun e ↦ π (src e)) (fun e ↦ π (dst e)) u u ≤
          pairCard (fun e ↦ π (src e)) (fun e ↦ π (dst e)) v v := by
  let g : Fin r → ℕ := fun b ↦ pairCard src dst b b
  refine ⟨(Tuple.sort g).symm, fun u v huv ↦ ?_⟩
  rw [pairCard_perm, pairCard_perm, Equiv.symm_symm]
  exact Tuple.monotone_sort g huv

private theorem transport_perm {r m : ℕ} {src dst : Fin m → Fin r} {len : Fin m → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (hD : ∀ b : Fin r, 3 ≤ (Finset.univ.filter fun e ↦ src e = b).card +
        (Finset.univ.filter fun e ↦ dst e = b).card)
    (hC : ∀ u v : Fin r, Relation.ReflTransGen
      (fun x y : Fin r ↦ ∃ e, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v)
    (π : Equiv.Perm (Fin r)) :
    let src' := fun e ↦ π (src e)
    let dst' := fun e ↦ π (dst e)
    IsSimpleSubdivision src' dst' len ∧
    (∀ b : Fin r, 3 ≤ (Finset.univ.filter fun e ↦ src' e = b).card +
        (Finset.univ.filter fun e ↦ dst' e = b).card) ∧
    (∀ u v : Fin r, Relation.ReflTransGen
      (fun x y : Fin r ↦ ∃ e, (src' e = x ∧ dst' e = y) ∨ (dst' e = x ∧ src' e = y)) u v) ∧
    Nonempty (chainGraph src dst len ≃g chainGraph src' dst' len) := by
  refine ⟨?_, ?_, ?_, ⟨chainGraphReindexIso π (Equiv.refl (Fin m)) (fun _ ↦ false)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩⟩
  · refine ⟨hV.1, fun e h ↦ hV.2.1 e (π.injective h), fun e₁ e₂ hne h1 h2 hs ↦ ?_⟩
    rw [Sym2.eq_iff] at hs
    refine hV.2.2 e₁ e₂ hne h1 h2 ?_
    rw [Sym2.eq_iff]
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨π.injective ha, π.injective hb⟩
    · exact Or.inr ⟨π.injective ha, π.injective hb⟩
  · intro b
    have h1 : (Finset.univ.filter fun e : Fin m ↦ π (src e) = b).card =
        (Finset.univ.filter fun e : Fin m ↦ src e = π.symm b).card := by
      congr 1; ext e; simp [Equiv.eq_symm_apply]
    have h2 : (Finset.univ.filter fun e : Fin m ↦ π (dst e) = b).card =
        (Finset.univ.filter fun e : Fin m ↦ dst e = π.symm b).card := by
      congr 1; ext e; simp [Equiv.eq_symm_apply]
    rw [h1, h2]; exact hD (π.symm b)
  · intro u v
    have hpath := hC (π.symm u) (π.symm v)
    suffices ∀ {x y : Fin r}, Relation.ReflTransGen
        (fun a b : Fin r ↦ ∃ e, (src e = a ∧ dst e = b) ∨ (dst e = a ∧ src e = b)) x y →
        Relation.ReflTransGen
          (fun a b : Fin r ↦ ∃ e, (π (src e) = a ∧ π (dst e) = b) ∨ (π (dst e) = a ∧ π (src e) = b))
          (π x) (π y) by
      simpa only [π.apply_symm_apply] using this hpath
    intro x y h; induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
      · exact ih.tail ⟨e, Or.inl ⟨congrArg π h1, congrArg π h2⟩⟩
      · exact ih.tail ⟨e, Or.inr ⟨congrArg π h1, congrArg π h2⟩⟩

private theorem transport_pairCard_r2 {src dst : Fin 4 → Fin 2} {len : Fin 4 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (src₂ dst₂ : Fin 4 → Fin 2) (π : Equiv.Perm (Fin 2))
    (h00 : pairCard src dst (π.symm 0) (π.symm 0) = pairCard src₂ dst₂ 0 0)
    (h11 : pairCard src dst (π.symm 1) (π.symm 1) = pairCard src₂ dst₂ 1 1)
    (h01 : pairCard src dst (π.symm 0) (π.symm 1) = pairCard src₂ dst₂ 0 1) :
    ∃ len₂, IsSimpleSubdivision src₂ dst₂ len₂ ∧
      Nonempty (chainGraph src dst len ≃g chainGraph src₂ dst₂ len₂) := by
  refine transport_by_pairCard hV src₂ dst₂ π fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v
  · exact h00
  · exact h01
  · exact absurd huv (by decide)
  · exact h11

private theorem transport_pairCard_r3 {src dst : Fin 5 → Fin 3} {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (src₂ dst₂ : Fin 5 → Fin 3) (π : Equiv.Perm (Fin 3))
    (h00 : pairCard src dst (π.symm 0) (π.symm 0) = pairCard src₂ dst₂ 0 0)
    (h11 : pairCard src dst (π.symm 1) (π.symm 1) = pairCard src₂ dst₂ 1 1)
    (h22 : pairCard src dst (π.symm 2) (π.symm 2) = pairCard src₂ dst₂ 2 2)
    (h01 : pairCard src dst (π.symm 0) (π.symm 1) = pairCard src₂ dst₂ 0 1)
    (h02 : pairCard src dst (π.symm 0) (π.symm 2) = pairCard src₂ dst₂ 0 2)
    (h12 : pairCard src dst (π.symm 1) (π.symm 2) = pairCard src₂ dst₂ 1 2) :
    ∃ len₂, IsSimpleSubdivision src₂ dst₂ len₂ ∧
      Nonempty (chainGraph src dst len ≃g chainGraph src₂ dst₂ len₂) := by
  refine transport_by_pairCard hV src₂ dst₂ π fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v
  · exact h00
  · exact h01
  · exact h02
  · exact absurd huv (by decide)
  · exact h11
  · exact h12
  · exact absurd huv (by decide)
  · exact absurd huv (by decide)
  · exact h22

private theorem transport_pairCard_r4 {src dst : Fin 6 → Fin 4} {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (src₂ dst₂ : Fin 6 → Fin 4) (π : Equiv.Perm (Fin 4))
    (h00 : pairCard src dst (π.symm 0) (π.symm 0) = pairCard src₂ dst₂ 0 0)
    (h11 : pairCard src dst (π.symm 1) (π.symm 1) = pairCard src₂ dst₂ 1 1)
    (h22 : pairCard src dst (π.symm 2) (π.symm 2) = pairCard src₂ dst₂ 2 2)
    (h33 : pairCard src dst (π.symm 3) (π.symm 3) = pairCard src₂ dst₂ 3 3)
    (h01 : pairCard src dst (π.symm 0) (π.symm 1) = pairCard src₂ dst₂ 0 1)
    (h02 : pairCard src dst (π.symm 0) (π.symm 2) = pairCard src₂ dst₂ 0 2)
    (h03 : pairCard src dst (π.symm 0) (π.symm 3) = pairCard src₂ dst₂ 0 3)
    (h12 : pairCard src dst (π.symm 1) (π.symm 2) = pairCard src₂ dst₂ 1 2)
    (h13 : pairCard src dst (π.symm 1) (π.symm 3) = pairCard src₂ dst₂ 1 3)
    (h23 : pairCard src dst (π.symm 2) (π.symm 3) = pairCard src₂ dst₂ 2 3) :
    ∃ len₂, IsSimpleSubdivision src₂ dst₂ len₂ ∧
      Nonempty (chainGraph src dst len ≃g chainGraph src₂ dst₂ len₂) := by
  refine transport_by_pairCard hV src₂ dst₂ π fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact absurd huv (by decide)
  · exact h11
  · exact h12
  · exact h13
  · exact absurd huv (by decide)
  · exact absurd huv (by decide)
  · exact h22
  · exact h23
  · exact absurd huv (by decide)
  · exact absurd huv (by decide)
  · exact absurd huv (by decide)
  · exact h33

private theorem classify_r2_sorted {src dst : Fin 4 → Fin 2} {len : Fin 4 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (hD : ∀ b : Fin 2, 3 ≤ (Finset.univ.filter fun e ↦ src e = b).card +
        (Finset.univ.filter fun e ↦ dst e = b).card)
    (hC : ∀ u v : Fin 2, Relation.ReflTransGen
      (fun x y : Fin 2 ↦ ∃ e, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v)
    (hMono : pairCard src dst 0 0 ≤ pairCard src dst 1 1) :
    TricyclicBaseUnion (chainGraph src dst len) := by
  set a0 := pairCard src dst 0 0; set a1 := pairCard src dst 1 1; set p := pairCard src dst 0 1
  have hsum : a0 + a1 + p = 4 := by
    have hs := sum_pairCard_eq src dst
    have huniv : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(1, 1), s(0, 1)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hs
    change a0 + (a1 + p) = 4 at hs; omega
  have hd0 : 3 ≤ 2 * a0 + p := by
    have := hD 0; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.sum_singleton] at this; exact this
  have hd1 : 3 ≤ 2 * a1 + p := by
    have := hD 1; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.sum_singleton, pairCard_symm src dst 1 0] at this; exact this
  have hp : 0 < p := by
    obtain ⟨u, hu, v, hv, hpos⟩ := pairCard_pos_of_cut hC {0} ⟨0, by simp⟩ ⟨1, by decide⟩
    simp only [Finset.mem_singleton] at hu; subst hu
    have hv1 : v = 1 := by
      fin_cases v
      · exact absurd (by simp) hv
      · rfl
    subst hv1; exact hpos
  have hcases : (a0 = 0 ∧ a1 = 0 ∧ p = 4) ∨ (a0 = 0 ∧ a1 = 1 ∧ p = 3) ∨
      (a0 = 1 ∧ a1 = 1 ∧ p = 2) ∨ (a0 = 1 ∧ a1 = 2 ∧ p = 1) := by omega
  rcases hcases with ⟨h0, h1, hp4⟩ | ⟨h0, h1, hp3⟩ | ⟨h0, h1, hp2⟩ | ⟨h0, h1, hp1⟩
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r2 hV (fun _ : Fin 4 ↦ (0 : Fin 2))
      (fun _ ↦ 1) 1 h0 h1 hp4
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase6_iff.mpr (shape_6 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r2 hV ![0, 0, 0, 1] ![1, 1, 1, 1] 1 h0 h1 hp3
    exact Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase3_iff.mpr (shape_3a hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r2 hV ![0, 0, 0, 1] ![1, 1, 0, 1] 1 h0 h1 hp2
    exact Or.inr <| Or.inl <| iso.isTricyclicBase2_iff.mpr (shape_2a hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r2 hV ![0, 0, 0, 1] ![0, 0, 1, 1]
      (Equiv.swap 0 1) h1 h0 (by rw [pairCard_symm]; exact hp1)
    exact Or.inl <| iso.isTricyclicBase1_iff.mpr (shape_1b hV₂)

private theorem r3_multigraph_cases {a0 a1 a2 m01 m02 m12 : ℕ}
    (hM01 : a0 ≤ a1) (hM12 : a1 ≤ a2)
    (hsum : a0 + a1 + a2 + m01 + m02 + m12 = 5)
    (hd0 : 3 ≤ 2 * a0 + m01 + m02) (hd1 : 3 ≤ 2 * a1 + m01 + m12)
    (hd2 : 3 ≤ 2 * a2 + m02 + m12)
    (hc0 : 0 < m01 + m02) (hc1 : 0 < m01 + m12) (hc2 : 0 < m02 + m12) :
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ ((m01 = 1 ∧ m02 = 2 ∧ m12 = 2) ∨
      (m01 = 2 ∧ m02 = 1 ∧ m12 = 2) ∨ (m01 = 2 ∧ m02 = 2 ∧ m12 = 1))) ∨
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ ((m01 = 2 ∧ m02 = 1 ∧ m12 = 1) ∨
      (m01 = 3 ∧ m02 = 0 ∧ m12 = 1) ∨ (m01 = 3 ∧ m02 = 1 ∧ m12 = 0))) ∨
    (a0 = 0 ∧ a1 = 1 ∧ a2 = 1 ∧ ((m01 = 1 ∧ m02 = 2 ∧ m12 = 0) ∨
      (m01 = 2 ∧ m02 = 1 ∧ m12 = 0))) ∨
    (a0 = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ ((m01 = 0 ∧ m02 = 1 ∧ m12 = 1) ∨
      (m01 = 1 ∧ m02 = 0 ∧ m12 = 1) ∨ (m01 = 1 ∧ m02 = 1 ∧ m12 = 0))) := by
  have ha : (a0 = 0 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1) ∨
      (a0 = 0 ∧ a1 = 1 ∧ a2 = 1) ∨ (a0 = 1 ∧ a1 = 1 ∧ a2 = 1) := by omega
  rcases ha with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; refine ⟨h0, h1, h2, ?_⟩; omega
  · right; left; refine ⟨h0, h1, h2, ?_⟩; omega
  · right; right; left; refine ⟨h0, h1, h2, ?_⟩; omega
  · right; right; right; refine ⟨h0, h1, h2, ?_⟩; omega

private theorem classify_r3_sorted {src dst : Fin 5 → Fin 3} {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (hD : ∀ b : Fin 3, 3 ≤ (Finset.univ.filter fun e ↦ src e = b).card +
        (Finset.univ.filter fun e ↦ dst e = b).card)
    (hC : ∀ u v : Fin 3, Relation.ReflTransGen
      (fun x y : Fin 3 ↦ ∃ e, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v)
    (hM01 : pairCard src dst 0 0 ≤ pairCard src dst 1 1)
    (hM12 : pairCard src dst 1 1 ≤ pairCard src dst 2 2) :
    TricyclicBaseUnion (chainGraph src dst len) := by
  set a0 := pairCard src dst 0 0; set a1 := pairCard src dst 1 1; set a2 := pairCard src dst 2 2
  set m01 := pairCard src dst 0 1; set m02 := pairCard src dst 0 2; set m12 := pairCard src dst 1 2
  have hsum : a0 + a1 + a2 + m01 + m02 + m12 = 5 := by
    have hs := sum_pairCard_eq src dst
    have huniv : (Finset.univ : Finset (Sym2 (Fin 3))) =
        {s(0, 0), s(1, 1), s(2, 2), s(0, 1), s(0, 2), s(1, 2)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hs
    change a0 + (a1 + (a2 + (m01 + (m02 + m12)))) = 5 at hs; omega
  have hd0 : 3 ≤ 2 * a0 + m01 + m02 := by
    have := hD 0; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [he, Finset.sum_pair (by decide)] at this; omega
  have hd1 : 3 ≤ 2 * a1 + m01 + m12 := by
    have := hD 1; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [he, Finset.sum_pair (by decide), pairCard_symm src dst 1 0] at this; omega
  have hd2 : 3 ≤ 2 * a2 + m02 + m12 := by
    have := hD 2; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [he, Finset.sum_pair (by decide), pairCard_symm src dst 2 0,
      pairCard_symm src dst 2 1] at this; omega
  have hc0 : 0 < m01 + m02 := by
    obtain ⟨u, hu, v, hv, hpos⟩ := pairCard_pos_of_cut hC {0} ⟨0, by simp⟩ ⟨1, by decide⟩
    simp only [Finset.mem_singleton] at hu; subst hu
    fin_cases v
    · exact absurd (by simp) hv
    · change 0 < m01 at hpos; omega
    · change 0 < m02 at hpos; omega
  have hc1 : 0 < m01 + m12 := by
    obtain ⟨u, hu, v, hv, hpos⟩ := pairCard_pos_of_cut hC {1} ⟨1, by simp⟩ ⟨0, by decide⟩
    simp only [Finset.mem_singleton] at hu; subst hu
    fin_cases v
    · rw [pairCard_symm] at hpos; change 0 < m01 at hpos; omega
    · exact absurd (by simp) hv
    · change 0 < m12 at hpos; omega
  have hc2 : 0 < m02 + m12 := by
    obtain ⟨u, hu, v, hv, hpos⟩ := pairCard_pos_of_cut hC {2} ⟨2, by simp⟩ ⟨0, by decide⟩
    simp only [Finset.mem_singleton] at hu; subst hu
    fin_cases v
    · rw [pairCard_symm] at hpos; change 0 < m02 at hpos; omega
    · rw [pairCard_symm] at hpos; change 0 < m12 at hpos; omega
    · exact absurd (by simp) hv
  have h11 := r3_multigraph_cases hM01 hM12 hsum hd0 hd1 hd2 hc0 hc1 hc2
  rcases h11 with ⟨h0, h1, h2, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩⟩ |
      ⟨h0, h1, h2, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩⟩ |
      ⟨h0, h1, h2, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩⟩ |
      ⟨h0, h1, h2, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩⟩
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 1] ![1, 2, 2, 2, 2] 1
      h0 h1 h2 k1 k2 k3
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase5_iff.mpr (shape_5 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 1] ![1, 2, 2, 2, 2]
      (Equiv.swap 1 2) h0 h2 h1 k2 k1 (by rw [pairCard_symm]; exact k3)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase5_iff.mpr (shape_5 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 1] ![1, 2, 2, 2, 2]
      (Equiv.swap 0 2) h2 h1 h0 (by rw [pairCard_symm]; exact k3)
      (by rw [pairCard_symm]; exact k2) (by rw [pairCard_symm]; exact k1)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase5_iff.mpr (shape_5 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 2] ![1, 1, 2, 2, 2] 1
      h0 h1 h2 k1 k2 k3
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase4_iff.mpr (shape_4a hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 2] ![1, 1, 1, 2, 2] 1
      h0 h1 h2 k1 k2 k3
    exact Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase3_iff.mpr (shape_3b hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 2] ![1, 1, 1, 2, 2]
      (Equiv.swap 0 1) h1 h0 h2 (by rw [pairCard_symm]; exact k1) k3 k2
    exact Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase3_iff.mpr (shape_3b hV₂)
  · let π : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)
    have hp0 : π.symm 0 = 2 := by decide
    have hp1 : π.symm 1 = 0 := by decide
    have hp2 : π.symm 2 = 1 := by decide
    obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 2] ![1, 1, 0, 2, 2] π
      (by rw [hp0]; exact h2) (by rw [hp1]; exact h0) (by rw [hp2]; exact h1)
      (by rw [hp0, hp1, pairCard_symm]; exact k2) (by rw [hp0, hp2, pairCard_symm]; exact k3)
      (by rw [hp1, hp2]; exact k1)
    exact Or.inr <| Or.inl <| iso.isTricyclicBase2_iff.mpr (shape_2b hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 0, 1, 2] ![1, 1, 0, 2, 2]
      (Equiv.swap 0 1) h1 h0 h2 (by rw [pairCard_symm]; exact k1) k3 k2
    exact Or.inr <| Or.inl <| iso.isTricyclicBase2_iff.mpr (shape_2b hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 1, 0, 2] ![0, 1, 1, 2, 2]
      (Equiv.swap 0 2) h2 h1 h0 (by rw [pairCard_symm]; exact k3)
      (by rw [pairCard_symm]; exact k2) (by rw [pairCard_symm]; exact k1)
    exact Or.inl <| iso.isTricyclicBase1_iff.mpr (shape_1c hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 1, 0, 2] ![0, 1, 1, 2, 2]
      (Equiv.swap 0 1) h1 h0 h2 (by rw [pairCard_symm]; exact k1) k3 k2
    exact Or.inl <| iso.isTricyclicBase1_iff.mpr (shape_1c hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r3 hV ![0, 0, 1, 0, 2] ![0, 1, 1, 2, 2] 1
      h0 h1 h2 k1 k2 k3
    exact Or.inl <| iso.isTricyclicBase1_iff.mpr (shape_1c hV₂)

private theorem r4_pair_cut {src dst : Fin 6 → Fin 4}
    (hC : ∀ u v : Fin 4, Relation.ReflTransGen
      (fun x y : Fin 4 ↦ ∃ e, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v)
    {x y z w : Fin 4} (hxz : z ≠ x) (hyz : z ≠ y)
    (hmem : ∀ v : Fin 4, v = x ∨ v = y ∨ v = z ∨ v = w) :
    0 < pairCard src dst x z + pairCard src dst x w +
        pairCard src dst y z + pairCard src dst y w := by
  obtain ⟨u, hu, v, hv, hpos⟩ := pairCard_pos_of_cut hC {x, y} ⟨x, by simp⟩
    ⟨z, by simp [hxz, hyz]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  push Not at hv
  rcases hu with rfl | rfl
  · rcases hmem v with rfl | rfl | rfl | rfl
    · exact absurd rfl hv.1
    · exact absurd rfl hv.2
    · omega
    · omega
  · rcases hmem v with rfl | rfl | rfl | rfl
    · exact absurd rfl hv.1
    · exact absurd rfl hv.2
    · omega
    · omega

private theorem r4_multigraph_cases_zero {m01 m02 m03 m12 m13 m23 : ℕ}
    (h0 : m01 + m02 + m03 = 3) (h1 : m01 + m12 + m13 = 3)
    (h2 : m02 + m12 + m23 = 3) (h3 : m03 + m13 + m23 = 3)
    (hc01 : 0 < m02 + m03 + m12 + m13) (hc02 : 0 < m01 + m03 + m12 + m23)
    (hc03 : 0 < m01 + m02 + m13 + m23) :
    (m01 = 1 ∧ m02 = 1 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 1 ∧ m23 = 1) ∨
    (m01 = 2 ∧ m02 = 1 ∧ m03 = 0 ∧ m12 = 0 ∧ m13 = 1 ∧ m23 = 2) ∨
    (m01 = 2 ∧ m02 = 0 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 0 ∧ m23 = 2) ∨
    (m01 = 1 ∧ m02 = 2 ∧ m03 = 0 ∧ m12 = 0 ∧ m13 = 2 ∧ m23 = 1) ∨
    (m01 = 0 ∧ m02 = 2 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 2 ∧ m23 = 0) ∨
    (m01 = 1 ∧ m02 = 0 ∧ m03 = 2 ∧ m12 = 2 ∧ m13 = 0 ∧ m23 = 1) ∨
    (m01 = 0 ∧ m02 = 1 ∧ m03 = 2 ∧ m12 = 2 ∧ m13 = 1 ∧ m23 = 0) := by
  have hm23 : m23 = m01 := by omega
  have hm13 : m13 = m02 := by omega
  have hm12 : m12 = m03 := by omega
  subst m23 m13 m12
  rcases (by omega : m01 = 0 ∨ m01 = 1 ∨ m01 = 2) with rfl | rfl | rfl
  · rcases (by omega : m02 = 1 ∨ m02 = 2) with rfl | rfl
    · right; right; right; right; right; right
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
    · right; right; right; right; left
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
  · rcases (by omega : m02 = 0 ∨ m02 = 1 ∨ m02 = 2) with rfl | rfl | rfl
    · right; right; right; right; right; left
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
    · left
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
    · right; right; right; left
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
  · rcases (by omega : m02 = 0 ∨ m02 = 1) with rfl | rfl
    · right; right; left
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
    · right; left
      refine ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩

private theorem r4_deg_sum_identity (a0 a1 a2 a3 m01 m02 m03 m12 m13 m23 : ℕ) :
    (2 * a0 + m01 + m02 + m03) + (2 * a1 + m01 + m12 + m13) +
      (2 * a2 + m02 + m12 + m23) + (2 * a3 + m03 + m13 + m23) =
    2 * (a0 + a1 + a2 + a3 + m01 + m02 + m03 + m12 + m13 + m23) := by
  simp only [Nat.two_mul, Nat.add_assoc, Nat.add_left_comm]

private theorem r4_four_eq_three {x y z w s : ℕ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) (hw : 3 ≤ w)
    (hid : x + y + z + w = 2 * s) (hs : s = 6) :
    x = 3 ∧ y = 3 ∧ z = 3 ∧ w = 3 := by omega

private theorem r4_case_a1_1 {m01 m02 m03 m12 m13 m23 : ℕ}
    (hd0 : 2 * 0 + m01 + m02 + m03 = 3) (hd1 : 2 * 1 + m01 + m12 + m13 = 3)
    (hd2 : 2 * 1 + m02 + m12 + m23 = 3) (hd3 : 2 * 1 + m03 + m13 + m23 = 3) :
    m01 = 1 ∧ m02 = 1 ∧ m03 = 1 ∧ m12 = 0 ∧ m13 = 0 ∧ m23 = 0 := by omega

private theorem r4_case_a2_1 {m01 m02 m03 m12 m13 m23 : ℕ}
    (hd0 : 2 * 0 + m01 + m02 + m03 = 3) (hd1 : 2 * 0 + m01 + m12 + m13 = 3)
    (hd2 : 2 * 1 + m02 + m12 + m23 = 3) (hd3 : 2 * 1 + m03 + m13 + m23 = 3)
    (hcut01 : 0 < m02 + m03 + m12 + m13) :
    (m01 = 2 ∧ m02 = 1 ∧ m03 = 0 ∧ m12 = 0 ∧ m13 = 1 ∧ m23 = 0) ∨
    (m01 = 2 ∧ m02 = 0 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 0 ∧ m23 = 0) := by omega

private theorem r4_case_a3_1 {m01 m02 m03 m12 m13 m23 : ℕ}
    (hd0 : 2 * 0 + m01 + m02 + m03 = 3) (hd1 : 2 * 0 + m01 + m12 + m13 = 3)
    (hd2 : 2 * 0 + m02 + m12 + m23 = 3) (hd3 : 2 * 1 + m03 + m13 + m23 = 3) :
    (m01 = 2 ∧ m02 = 1 ∧ m03 = 0 ∧ m12 = 1 ∧ m13 = 0 ∧ m23 = 1) ∨
    (m01 = 1 ∧ m02 = 2 ∧ m03 = 0 ∧ m12 = 1 ∧ m13 = 1 ∧ m23 = 0) ∨
    (m01 = 1 ∧ m02 = 1 ∧ m03 = 1 ∧ m12 = 2 ∧ m13 = 0 ∧ m23 = 0) := by omega

private theorem r4_case_a0_1_false {m01 m02 m03 m12 m13 m23 : ℕ}
    (hd0 : 2 * 1 + m01 + m02 + m03 = 3) (hd1 : 2 * 1 + m01 + m12 + m13 = 3)
    (hd2 : 2 * 1 + m02 + m12 + m23 = 3) (hd3 : 2 * 1 + m03 + m13 + m23 = 3)
    (hcut01 : 0 < m02 + m03 + m12 + m13) (hcut02 : 0 < m01 + m03 + m12 + m23)
    (hcut03 : 0 < m01 + m02 + m13 + m23) : False := by omega

private theorem r4_multigraph_cases {a0 a1 a2 a3 m01 m02 m03 m12 m13 m23 : ℕ}
    (hM01 : a0 ≤ a1) (hM12 : a1 ≤ a2) (hM23 : a2 ≤ a3)
    (hsum : a0 + a1 + a2 + a3 + m01 + m02 + m03 + m12 + m13 + m23 = 6)
    (hd0 : 3 ≤ 2 * a0 + m01 + m02 + m03) (hd1 : 3 ≤ 2 * a1 + m01 + m12 + m13)
    (hd2 : 3 ≤ 2 * a2 + m02 + m12 + m23) (hd3 : 3 ≤ 2 * a3 + m03 + m13 + m23)
    (hcut01 : 0 < m02 + m03 + m12 + m13) (hcut02 : 0 < m01 + m03 + m12 + m23)
    (hcut03 : 0 < m01 + m02 + m13 + m23) :
    (a0 = 0 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧
      m01 = 1 ∧ m02 = 1 ∧ m03 = 1 ∧ m12 = 0 ∧ m13 = 0 ∧ m23 = 0) ∨
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 1 ∧
      ((m01 = 2 ∧ m02 = 1 ∧ m03 = 0 ∧ m12 = 0 ∧ m13 = 1 ∧ m23 = 0) ∨
       (m01 = 2 ∧ m02 = 0 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 0 ∧ m23 = 0))) ∨
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 1 ∧
      ((m01 = 2 ∧ m02 = 1 ∧ m03 = 0 ∧ m12 = 1 ∧ m13 = 0 ∧ m23 = 1) ∨
       (m01 = 1 ∧ m02 = 2 ∧ m03 = 0 ∧ m12 = 1 ∧ m13 = 1 ∧ m23 = 0) ∨
       (m01 = 1 ∧ m02 = 1 ∧ m03 = 1 ∧ m12 = 2 ∧ m13 = 0 ∧ m23 = 0))) ∨
    (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧
      ((m01 = 1 ∧ m02 = 1 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 1 ∧ m23 = 1) ∨
       (m01 = 2 ∧ m02 = 1 ∧ m03 = 0 ∧ m12 = 0 ∧ m13 = 1 ∧ m23 = 2) ∨
       (m01 = 2 ∧ m02 = 0 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 0 ∧ m23 = 2) ∨
       (m01 = 1 ∧ m02 = 2 ∧ m03 = 0 ∧ m12 = 0 ∧ m13 = 2 ∧ m23 = 1) ∨
       (m01 = 0 ∧ m02 = 2 ∧ m03 = 1 ∧ m12 = 1 ∧ m13 = 2 ∧ m23 = 0) ∨
       (m01 = 1 ∧ m02 = 0 ∧ m03 = 2 ∧ m12 = 2 ∧ m13 = 0 ∧ m23 = 1) ∨
       (m01 = 0 ∧ m02 = 1 ∧ m03 = 2 ∧ m12 = 2 ∧ m13 = 1 ∧ m23 = 0))) := by
  obtain ⟨hd0', hd1', hd2', hd3'⟩ := r4_four_eq_three hd0 hd1 hd2 hd3
    (r4_deg_sum_identity a0 a1 a2 a3 m01 m02 m03 m12 m13 m23) hsum
  have ha3 : a3 = 0 ∨ a3 = 1 := by clear hd0 hd1 hd2 hd3 hsum hd0' hd1' hd2'; omega
  rcases ha3 with rfl | rfl
  · have ha2 : a2 = 0 := Nat.eq_zero_of_le_zero hM23
    have ha1 : a1 = 0 := Nat.eq_zero_of_le_zero (hM12.trans hM23)
    have ha0 : a0 = 0 := Nat.eq_zero_of_le_zero (hM01.trans (hM12.trans hM23))
    subst ha2 ha1 ha0
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl,
      r4_multigraph_cases_zero (by simpa using hd0') (by simpa using hd1')
        (by simpa using hd2') (by simpa using hd3') hcut01 hcut02 hcut03⟩))
  · have ha2 : a2 = 0 ∨ a2 = 1 := by clear hd0 hd1 hd2 hd3 hsum hd0' hd1' hd2' hd3'; omega
    rcases ha2 with rfl | rfl
    · have ha1 : a1 = 0 := Nat.eq_zero_of_le_zero hM12
      have ha0 : a0 = 0 := Nat.eq_zero_of_le_zero (hM01.trans hM12)
      subst ha1 ha0
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, r4_case_a3_1 hd0' hd1' hd2' hd3'⟩))
    · have ha1 : a1 = 0 ∨ a1 = 1 := by clear hd0 hd1 hd2 hd3 hsum hd0' hd1' hd2' hd3'; omega
      rcases ha1 with rfl | rfl
      · have ha0 : a0 = 0 := Nat.eq_zero_of_le_zero hM01
        subst ha0
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, r4_case_a2_1 hd0' hd1' hd2' hd3' hcut01⟩)
      · have ha0 : a0 = 0 ∨ a0 = 1 := by clear hd0 hd1 hd2 hd3 hsum hd0' hd1' hd2' hd3'; omega
        rcases ha0 with rfl | rfl
        · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := r4_case_a1_1 hd0' hd1' hd2' hd3'
          exact Or.inl ⟨rfl, rfl, rfl, rfl, k1, k2, k3, k4, k5, k6⟩
        · exact (r4_case_a0_1_false hd0' hd1' hd2' hd3' hcut01 hcut02 hcut03).elim

private theorem classify_r4_no_loops {src dst : Fin 6 → Fin 4} {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (h0 : pairCard src dst 0 0 = 0) (h1 : pairCard src dst 1 1 = 0)
    (h2 : pairCard src dst 2 2 = 0) (h3 : pairCard src dst 3 3 = 0)
    (hcases :
      (pairCard src dst 0 1 = 1 ∧ pairCard src dst 0 2 = 1 ∧ pairCard src dst 0 3 = 1 ∧
        pairCard src dst 1 2 = 1 ∧ pairCard src dst 1 3 = 1 ∧ pairCard src dst 2 3 = 1) ∨
      (pairCard src dst 0 1 = 2 ∧ pairCard src dst 0 2 = 1 ∧ pairCard src dst 0 3 = 0 ∧
        pairCard src dst 1 2 = 0 ∧ pairCard src dst 1 3 = 1 ∧ pairCard src dst 2 3 = 2) ∨
      (pairCard src dst 0 1 = 2 ∧ pairCard src dst 0 2 = 0 ∧ pairCard src dst 0 3 = 1 ∧
        pairCard src dst 1 2 = 1 ∧ pairCard src dst 1 3 = 0 ∧ pairCard src dst 2 3 = 2) ∨
      (pairCard src dst 0 1 = 1 ∧ pairCard src dst 0 2 = 2 ∧ pairCard src dst 0 3 = 0 ∧
        pairCard src dst 1 2 = 0 ∧ pairCard src dst 1 3 = 2 ∧ pairCard src dst 2 3 = 1) ∨
      (pairCard src dst 0 1 = 0 ∧ pairCard src dst 0 2 = 2 ∧ pairCard src dst 0 3 = 1 ∧
        pairCard src dst 1 2 = 1 ∧ pairCard src dst 1 3 = 2 ∧ pairCard src dst 2 3 = 0) ∨
      (pairCard src dst 0 1 = 1 ∧ pairCard src dst 0 2 = 0 ∧ pairCard src dst 0 3 = 2 ∧
        pairCard src dst 1 2 = 2 ∧ pairCard src dst 1 3 = 0 ∧ pairCard src dst 2 3 = 1) ∨
      (pairCard src dst 0 1 = 0 ∧ pairCard src dst 0 2 = 1 ∧ pairCard src dst 0 3 = 2 ∧
        pairCard src dst 1 2 = 2 ∧ pairCard src dst 1 3 = 1 ∧ pairCard src dst 2 3 = 0)) :
    TricyclicBaseUnion (chainGraph src dst len) := by
  rcases hcases with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ |
      ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ |
      ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 0, 3, 3, 1] ![1, 2, 3, 2, 1, 2] 1
      h0 h1 h2 h3 k1 k2 k3 k4 k5 k6
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      iso.isTricyclicBase8_iff.mpr (shape_8 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3] 1
      h0 h1 h2 h3 k1 k2 k3 k4 k5 k6
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase7_iff.mpr (shape_7 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3]
      (Equiv.swap 2 3) h0 h1 h3 h2 k1 k3 k2 k5 k4 (by rw [pairCard_symm]; exact k6)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase7_iff.mpr (shape_7 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3]
      (Equiv.swap 1 2) h0 h2 h1 h3 k2 k1 k3 (by rw [pairCard_symm]; exact k4) k6 k5
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase7_iff.mpr (shape_7 hV₂)
  · let π : Equiv.Perm (Fin 4) := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap 2 3)
    have hp0 : π.symm 0 = 0 := by decide
    have hp1 : π.symm 1 = 2 := by decide
    have hp2 : π.symm 2 = 3 := by decide
    have hp3 : π.symm 3 = 1 := by decide
    obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3] π
      (by rw [hp0]; exact h0) (by rw [hp1]; exact h2) (by rw [hp2]; exact h3)
      (by rw [hp3]; exact h1) (by rw [hp0, hp1]; exact k2) (by rw [hp0, hp2]; exact k3)
      (by rw [hp0, hp3]; exact k1) (by rw [hp1, hp2]; exact k6)
      (by rw [hp1, hp3, pairCard_symm]; exact k4) (by rw [hp2, hp3, pairCard_symm]; exact k5)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase7_iff.mpr (shape_7 hV₂)
  · let π : Equiv.Perm (Fin 4) := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 2)
    have hp0 : π.symm 0 = 0 := by decide
    have hp1 : π.symm 1 = 3 := by decide
    have hp2 : π.symm 2 = 1 := by decide
    have hp3 : π.symm 3 = 2 := by decide
    obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3] π
      (by rw [hp0]; exact h0) (by rw [hp1]; exact h3) (by rw [hp2]; exact h1)
      (by rw [hp3]; exact h2) (by rw [hp0, hp1]; exact k3) (by rw [hp0, hp2]; exact k1)
      (by rw [hp0, hp3]; exact k2) (by rw [hp1, hp2, pairCard_symm]; exact k5)
      (by rw [hp1, hp3, pairCard_symm]; exact k6) (by rw [hp2, hp3]; exact k4)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase7_iff.mpr (shape_7 hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3]
      (Equiv.swap 1 3) h0 h3 h2 h1 k3 k2 k1 (by rw [pairCard_symm]; exact k6)
      (by rw [pairCard_symm]; exact k5) (by rw [pairCard_symm]; exact k4)
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
      iso.isTricyclicBase7_iff.mpr (shape_7 hV₂)

private theorem classify_r4_sorted {src dst : Fin 6 → Fin 4} {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision src dst len)
    (hD : ∀ b : Fin 4, 3 ≤ (Finset.univ.filter fun e ↦ src e = b).card +
        (Finset.univ.filter fun e ↦ dst e = b).card)
    (hC : ∀ u v : Fin 4, Relation.ReflTransGen
      (fun x y : Fin 4 ↦ ∃ e, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) u v)
    (hM01 : pairCard src dst 0 0 ≤ pairCard src dst 1 1)
    (hM12 : pairCard src dst 1 1 ≤ pairCard src dst 2 2)
    (hM23 : pairCard src dst 2 2 ≤ pairCard src dst 3 3) :
    TricyclicBaseUnion (chainGraph src dst len) := by
  set a0 := pairCard src dst 0 0; set a1 := pairCard src dst 1 1
  set a2 := pairCard src dst 2 2; set a3 := pairCard src dst 3 3
  set m01 := pairCard src dst 0 1; set m02 := pairCard src dst 0 2; set m03 := pairCard src dst 0 3
  set m12 := pairCard src dst 1 2; set m13 := pairCard src dst 1 3; set m23 := pairCard src dst 2 3
  have hsum : a0 + a1 + a2 + a3 + m01 + m02 + m03 + m12 + m13 + m23 = 6 := by
    have hs := sum_pairCard_eq src dst
    have huniv : (Finset.univ : Finset (Sym2 (Fin 4))) =
        {s(0, 0), s(1, 1), s(2, 2), s(3, 3),
         s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hs
    change a0 + (a1 + (a2 + (a3 + (m01 + (m02 + (m03 + (m12 + (m13 + m23)))))))) = 6 at hs
    omega
  have hd0 : 3 ≤ 2 * a0 + m01 + m02 + m03 := by
    have := hD 0; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at this; omega
  have hd1 : 3 ≤ 2 * a1 + m01 + m12 + m13 := by
    have := hD 1; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      pairCard_symm src dst 1 0] at this; omega
  have hd2 : 3 ≤ 2 * a2 + m02 + m12 + m23 := by
    have := hD 2; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      pairCard_symm src dst 2 0, pairCard_symm src dst 2 1] at this; omega
  have hd3 : 3 ≤ 2 * a3 + m03 + m13 + m23 := by
    have := hD 3; rw [deg_eq_pairCard_sum] at this
    have he : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [he, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      pairCard_symm src dst 3 0, pairCard_symm src dst 3 1, pairCard_symm src dst 3 2] at this
    omega
  have hcut01 : 0 < m02 + m03 + m12 + m13 :=
    r4_pair_cut hC (x := 0) (y := 1) (z := 2) (w := 3) (by decide) (by decide) (by decide)
  have hcut02 : 0 < m01 + m03 + m12 + m23 := by
    have h := r4_pair_cut hC (x := 0) (y := 2) (z := 1) (w := 3) (by decide) (by decide) (by decide)
    rw [pairCard_symm src dst 2 1] at h; exact h
  have hcut03 : 0 < m01 + m02 + m13 + m23 := by
    have h := r4_pair_cut hC (x := 0) (y := 3) (z := 1) (w := 2) (by decide) (by decide) (by decide)
    rw [pairCard_symm src dst 3 1, pairCard_symm src dst 3 2] at h; exact h
  have h13 := r4_multigraph_cases hM01 hM12 hM23 hsum hd0 hd1 hd2 hd3 hcut01 hcut02 hcut03
  rcases h13 with ⟨h0, h1, h2, h3, k1, k2, k3, k4, k5, k6⟩ |
      ⟨h0, h1, h2, h3, ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩⟩ |
      ⟨h0, h1, h2, h3, ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k1, k2, k3, k4, k5, k6⟩ |
        ⟨k1, k2, k3, k4, k5, k6⟩⟩ |
      ⟨h0, h1, h2, h3, h7⟩
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 1, 0, 2, 0, 3] ![1, 1, 2, 2, 3, 3] 1
      h0 h1 h2 h3 k1 k2 k3 k4 k5 k6
    exact Or.inl <| iso.isTricyclicBase1_iff.mpr (shape_1d hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 0, 2, 1, 3] ![1, 1, 2, 2, 3, 3] 1
      h0 h1 h2 h3 k1 k2 k3 k4 k5 k6
    exact Or.inr <| Or.inl <| iso.isTricyclicBase2_iff.mpr (shape_2c hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 0, 2, 1, 3] ![1, 1, 2, 2, 3, 3]
      (Equiv.swap 2 3) h0 h1 h3 h2 k1 k3 k2 k5 k4 (by rw [pairCard_symm]; exact k6)
    exact Or.inr <| Or.inl <| iso.isTricyclicBase2_iff.mpr (shape_2c hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 0, 1, 2, 3] ![1, 1, 2, 2, 3, 3] 1
      h0 h1 h2 h3 k1 k2 k3 k4 k5 k6
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase4_iff.mpr (shape_4b hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 0, 1, 2, 3] ![1, 1, 2, 2, 3, 3]
      (Equiv.swap 1 2) h0 h2 h1 h3 k2 k1 k3 (by rw [pairCard_symm]; exact k4) k6 k5
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase4_iff.mpr (shape_4b hV₂)
  · obtain ⟨_, hV₂, ⟨iso⟩⟩ := transport_pairCard_r4 hV ![0, 0, 0, 1, 2, 3] ![1, 1, 2, 2, 3, 3]
      (Equiv.swap 0 2) h2 h1 h0 h3 (by rw [pairCard_symm]; exact k4)
      (by rw [pairCard_symm]; exact k2) k6 (by rw [pairCard_symm]; exact k1) k5 k3
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| iso.isTricyclicBase4_iff.mpr (shape_4b hV₂)
  · exact classify_r4_no_loops hV h0 h1 h2 h3 h7

/-! ### 2. Main Theorem: Geng–Li's Classification of Tricyclic Bases -/

/-- **Geng–Li's Classification Theorem for Tricyclic Bases.** A finite simple graph `H` is tricyclic
and has minimum degree at least `2` if and only if `H` belongs to one of the eight canonical
tricyclic base families `IsTricyclicBase1` through `IsTricyclicBase8`. -/
public theorem isTricyclic_minDegree_two_iff {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v) ↔
      H.IsTricyclicBase1 ∨ H.IsTricyclicBase2 ∨ H.IsTricyclicBase3 ∨ H.IsTricyclicBase4 ∨
      H.IsTricyclicBase5 ∨ H.IsTricyclicBase6 ∨ H.IsTricyclicBase7 ∨ H.IsTricyclicBase8 := by
  classical
  constructor
  · rintro ⟨hTri, hMin⟩
    have hConn : H.Connected := hTri.1
    have hCardE : H.edgeFinset.card = Fintype.card V + 2 := hTri.2
    have hBranch : ∃ v : V, 3 ≤ H.degree v := by
      by_contra hno; push Not at hno
      have hsum := H.sum_degrees_eq_twice_card_edges
      have hle : ∑ v : V, H.degree v ≤ ∑ v : V, 2 :=
        Finset.sum_le_sum fun v _ ↦ by have := hno v; omega
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle; omega
    obtain ⟨m, src, dst, len, hValid, hDegM, hConnCG, ⟨isoH⟩⟩ :=
      exists_iso_chainGraph hConn hMin hBranch
    let B := {v : V // 3 ≤ H.degree v}
    have hB_nonempty : Nonempty B := let ⟨v, hv⟩ := hBranch; ⟨⟨v, hv⟩⟩
    have hCardCG := card_edgeFinset_chainGraph_add_card_branch hValid
    have hVeq : Fintype.card V = Fintype.card (B ⊕ Σ e : Fin m, Fin (len e - 1)) :=
      Fintype.card_congr isoH.toEquiv
    have hEeq : H.edgeFinset.card = (chainGraph src dst len).edgeFinset.card :=
      isoH.card_edgeFinset_eq
    have hm_eq : m = Fintype.card B + 2 := by
      change (chainGraph src dst len).edgeFinset.card + Fintype.card B =
        Fintype.card (B ⊕ Σ e : Fin m, Fin (len e - 1)) + Fintype.card (Fin m) at hCardCG
      simp only [Fintype.card_fin] at hCardCG; omega
    have hsum_deg : ∑ b : B, ((Finset.univ.filter fun e ↦ src e = b).card +
        (Finset.univ.filter fun e ↦ dst e = b).card) = 2 * m := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ src e = b).card = m := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := src) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      have h2 : ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ dst e = b).card = m := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := dst) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      rw [h1, h2]; omega
    have hB_le4 : Fintype.card B ≤ 4 := by
      have hge : 3 * Fintype.card B ≤ ∑ b : B, ((Finset.univ.filter fun e ↦ src e = b).card +
          (Finset.univ.filter fun e ↦ dst e = b).card) := by
        calc 3 * Fintype.card B = ∑ b : B, 3 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun b _ ↦ by rw [hDegM b]; exact b.2
      omega
    have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr hB_nonempty
    have hStep : ∀ (r : ℕ), Fintype.card B = r → 1 ≤ r → r ≤ 4 → TricyclicBaseUnion H := by
      intro r hr hpos hle4
      let eB : B ≃ Fin r := Fintype.equivFinOfCardEq hr
      let eE : Fin m ≃ Fin (r + 2) := finCongr (hm_eq.trans (congrArg (· + 2) hr))
      let src' : Fin (r + 2) → Fin r := fun e ↦ eB (src (eE.symm e))
      let dst' : Fin (r + 2) → Fin r := fun e ↦ eB (dst (eE.symm e))
      let len' : Fin (r + 2) → ℕ := fun e ↦ len (eE.symm e)
      let isoR : chainGraph src dst len ≃g chainGraph src' dst' len' :=
        chainGraphReindexIso eB eE (fun _ ↦ false)
          (fun e ↦ by simp [len']) (fun e ↦ by simp [src']) (fun e ↦ by simp [dst'])
      let isoAll : H ≃g chainGraph src' dst' len' := isoH.trans isoR
      have hV' : IsSimpleSubdivision src' dst' len' := by
        refine ⟨fun e ↦ hValid.1 (eE.symm e), fun e heq ↦ hValid.2.1 _ (eB.injective heq),
          fun e₁ e₂ hne hl1 hl2 hsym ↦
            hValid.2.2 _ _ (fun h ↦ hne (eE.symm.injective h)) hl1 hl2 ?_⟩
        rw [Sym2.eq_iff] at hsym ⊢
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨eB.injective h1, eB.injective h2⟩
        · exact Or.inr ⟨eB.injective h1, eB.injective h2⟩
      have hD' : ∀ b : Fin r, 3 ≤ (Finset.univ.filter fun e ↦ src' e = b).card +
          (Finset.univ.filter fun e ↦ dst' e = b).card := fun b ↦ by
        have hCard : ∀ f : Fin m → B,
            (Finset.univ.filter fun e : Fin (r + 2) ↦ eB (f (eE.symm e)) = b).card =
            (Finset.univ.filter fun e : Fin m ↦ f e = eB.symm b).card := fun f ↦
          Finset.card_bij (fun e _ ↦ eE.symm e)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact eB.injective (he.trans (eB.apply_symm_apply b).symm))
            (fun _ _ _ _ h ↦ eE.symm.injective h)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              exact ⟨eE e, by simp [he], eE.symm_apply_apply e⟩)
        rw [hCard src, hCard dst, hDegM (eB.symm b)]; exact (eB.symm b).2
      have hR' : ∀ u v : Fin r, Relation.ReflTransGen
          (fun x y : Fin r ↦ ∃ e, (src' e = x ∧ dst' e = y) ∨ (dst' e = x ∧ src' e = y)) u v := by
        have : Nonempty (Fin r) := ⟨eB (Classical.arbitrary B)⟩
        exact (connected_chainGraph_iff hV').mp (isoR.connected_iff.mp hConnCG)
      obtain ⟨π, hMono⟩ := exists_perm_mono_loops src' dst'
      obtain ⟨hVs, hDs, hRs, ⟨isoP⟩⟩ := transport_perm hV' hD' hR' π
      let isoF := isoAll.trans isoP
      have hrc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hrc with rfl | rfl | rfl | rfl
      · have hsrc0 : (fun e : Fin 3 ↦ π (src' e)) = fun _ ↦ 0 :=
          funext fun _ ↦ Subsingleton.elim _ _
        have hdst0 : (fun e : Fin 3 ↦ π (dst' e)) = fun _ ↦ 0 :=
          funext fun _ ↦ Subsingleton.elim _ _
        let isoF' : H ≃g chainGraph (fun _ : Fin 3 ↦ (0 : Fin 1)) (fun _ ↦ 0) len' :=
          isoF.trans (chainGraphReindexIso (Equiv.refl _) (Equiv.refl _) (fun _ ↦ false)
            (fun _ ↦ rfl) (fun e ↦ (congrFun hsrc0 e).symm) (fun e ↦ (congrFun hdst0 e).symm))
        rw [hsrc0, hdst0] at hVs
        exact Or.inl <| isoF'.isTricyclicBase1_iff.mpr (shape_1a hVs)
      · exact tricyclic_union_of_iso isoF (classify_r2_sorted hVs hDs hRs (hMono 0 1 (by decide)))
      · exact tricyclic_union_of_iso isoF
          (classify_r3_sorted hVs hDs hRs (hMono 0 1 (by decide)) (hMono 1 2 (by decide)))
      · exact tricyclic_union_of_iso isoF
          (classify_r4_sorted hVs hDs hRs (hMono 0 1 (by decide)) (hMono 1 2 (by decide))
            (hMono 2 3 (by decide)))
    exact hStep (Fintype.card B) rfl hB_pos hB_le4
  · rintro (h | h | h | h | h | h | h | h) <;> exact h.isTricyclic_and_two_le_degree

/-! ### 3. Concrete Positive and Negative Witnesses -/

/-- Positive witness: `K₄` belongs to tricyclic base family `𝒯₈` (realized by
`tricyclicBase8 2 2 2 2 2 2`, all six chains of length `1`). -/
public theorem completeGraph_four_isTricyclicBase8 :
    (completeGraph (Fin 4)).IsTricyclicBase8 := by
  refine ⟨2, 2, 2, 2, 2, 2, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ⟨?_⟩⟩
  have hzero : ∀ (e : Fin 6) (i : Fin ((![2 - 1, 2 - 1, 2 - 1, 2 - 1, 2 - 1, 2 - 1] :
      Fin 6 → ℕ) e - 1)), False := fun e i ↦ by
    have hlt := i.2; fin_cases e <;> simp at hlt
  refine
    { toEquiv :=
        { toFun := Sum.inl
          invFun := fun | Sum.inl u => u | Sum.inr ⟨e, i⟩ => (hzero e i).elim
          left_inv := fun _ ↦ rfl
          right_inv := by
            rintro (u | ⟨e, i⟩)
            · rfl
            · exact (hzero e i).elim }
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_fn_mk, chainGraph_adj_inl_inl, top_adj]
        constructor
        · intro h; exact h.1
        · intro huv
          refine ⟨huv, ?_⟩
          fin_cases u <;> fin_cases v
          · exact absurd rfl huv
          · exact ⟨0, rfl, rfl⟩
          · exact ⟨1, rfl, rfl⟩
          · exact ⟨2, rfl, rfl⟩
          · exact ⟨0, rfl, Sym2.eq_swap⟩
          · exact absurd rfl huv
          · exact ⟨5, rfl, rfl⟩
          · exact ⟨4, rfl, Sym2.eq_swap⟩
          · exact ⟨1, rfl, Sym2.eq_swap⟩
          · exact ⟨5, rfl, Sym2.eq_swap⟩
          · exact absurd rfl huv
          · exact ⟨3, rfl, Sym2.eq_swap⟩
          · exact ⟨2, rfl, Sym2.eq_swap⟩
          · exact ⟨4, rfl, rfl⟩
          · exact ⟨3, rfl, rfl⟩
          · exact absurd rfl huv }

/-- Negative separation witness: `K₄` does not belong to tricyclic base family `𝒯₆` (every graph in
`𝒯₆` has at least `5` vertices since `3 ≤ p ≤ m ≤ n`, whereas `K₄` has `4` vertices). -/
public theorem not_isTricyclicBase6_completeGraph_four :
    ¬(completeGraph (Fin 4)).IsTricyclicBase6 := by
  rintro ⟨n, m, p, k, hk, hkp, hpm, hmn, hp, ⟨φ⟩⟩
  have hcard : Fintype.card (Fin 4) =
      Fintype.card (Fin 2 ⊕ Σ e : Fin 4, Fin ((![n - 1, m - 1, p - 1, k - 1] : Fin 4 → ℕ) e - 1)) :=
    Fintype.card_congr φ.toEquiv
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin,
    Fin.sum_univ_four] at hcard
  simp only [Fintype.card_fin] at hcard
  change 4 = 2 + ((n - 1 - 1) + (m - 1 - 1) + (p - 1 - 1) + (k - 1 - 1)) at hcard
  omega

end TricyclicBaseClassification

end SimpleGraph
