/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CollarCutoff
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Discrete Harmonic Functions, Mixed Neumann Solvers, and Interior Gradient Bounds

This module builds the finite-difference potential theory on `ℤ × ℤ` used in Treil's proof:

1. **Discrete Laplacians**: `nbrs4`, `discLap`, `nbrsNeu`, and `discLapNeu`.
2. **Existence & Uniqueness**: SPD energy identity and bijectivity for mixed Dirichlet–Neumann
   problems (`exists_unique_discLapNeu`) and pure Dirichlet problems (`exists_discLap_dirichlet`).
3. **Discrete Maximum Principles**: nonnegativity (`discLapNeu_nonneg_of_nonpos`), maximum attained
   on support (`discLapNeu_le_of_support`), and Dirichlet comparison (`discLap_le_of_ge`).
4. **Discrete Interior & Boundary Gradient Bounds**: pure `Finset.sum` discrete Caccioppoli
   inequality (`discCaccioppoli`), 2D telescoping Sobolev lemma (`discSobolev2D`), universal
   interior gradient estimate (`abs_discDx_le_of_discLap_zero`, `abs_discDy_le_of_discLap_zero`),
   even reflection across flat Neumann edges (`abs_discGrad_le_of_discLapNeu_halfRight`, etc.),
   and inhomogeneous local splitting (`abs_discGrad_le_of_discLap_bound`).
-/

noncomputable section

open Complex Metric Set Filter Topology

namespace Complex

/-! ### Section 1: Grid Neighborhoods and Discrete Laplacians -/

/-- The 4 cardinal neighbors of `p : ℤ × ℤ`. -/
@[expose] public def nbrs4 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

/-- Standard 5-point discrete Laplacian `∑_{q ~ p} (u q - u p)`. -/
@[expose] public def discLap (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ := ∑ q ∈ nbrs4 p, (u q - u p)

/-- Neumann neighbors of `p` outside an excluded obstacle `Ω`. -/
@[expose] public def nbrsNeu (Ω : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (nbrs4 p).filter (· ∉ Ω)

/-- Discrete Laplacian with homogeneous Neumann condition on edges meeting `Ω`. -/
@[expose] public def discLapNeu (Ω : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ∑ q ∈ nbrsNeu Ω p, (u q - u p)

/-- Forward `x`-difference on `ℤ × ℤ`. -/
@[expose] public def discDx (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ := u (p.1 + 1, p.2) - u p

/-- Forward `y`-difference on `ℤ × ℤ`. -/
@[expose] public def discDy (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ := u (p.1, p.2 + 1) - u p

/-- Discrete closed Chebyshev box `[c.1 - R, c.1 + R] × [c.2 - R, c.2 + R]`. -/
@[expose] public def discBox (c : ℤ × ℤ) (R : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - R) (c.1 + R) ×ˢ Finset.Icc (c.2 - R) (c.2 + R)

/-- Every vertex in `V` has a 4-path inside `V` to a vertex with a Neumann neighbor outside `V`. -/
@[expose] public def VReachBdry (Ω V : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ V, ∃ p' ∈ V, GridPath4 (fun a ↦ a ∈ V) p p' ∧ ∃ q ∈ nbrsNeu Ω p', q ∉ V

public lemma nbrs4_def (p : ℤ × ℤ) :
    nbrs4 p = {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} := rfl
public lemma discLap_def (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap u p = ∑ q ∈ nbrs4 p, (u q - u p) := rfl
public lemma nbrsNeu_def (Ω : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    nbrsNeu Ω p = (nbrs4 p).filter (· ∉ Ω) := rfl
public lemma discLapNeu_def (Ω : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLapNeu Ω u p = ∑ q ∈ nbrsNeu Ω p, (u q - u p) := rfl
public lemma discDx_def (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discDx u p = u (p.1 + 1, p.2) - u p := rfl
public lemma discDy_def (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discDy u p = u (p.1, p.2 + 1) - u p := rfl
public lemma discBox_def (c : ℤ × ℤ) (R : ℤ) :
    discBox c R = Finset.Icc (c.1 - R) (c.1 + R) ×ˢ Finset.Icc (c.2 - R) (c.2 + R) := rfl
@[simp] public lemma discDx_const (c : ℝ) (p : ℤ × ℤ) : discDx (fun _ ↦ c) p = 0 := by
  simp [discDx]

private lemma discBox_mono {c : ℤ × ℤ} {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) :
    discBox c r₁ ⊆ discBox c r₂ := fun p hp ↦ by
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Finset.mem_Icc] at h1 h2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

public lemma gridAdj4_symm {p q : ℤ × ℤ} : gridAdj4 p q ↔ gridAdj4 q p := by
  rw [gridAdj4_def, gridAdj4_def]; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩
  · exact Or.inl ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩

public lemma mem_nbrs4_iff {p q : ℤ × ℤ} : q ∈ nbrs4 p ↔ gridAdj4 p q := by
  rw [nbrs4_def, gridAdj4_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h1]; norm_num, h2.symm⟩
    · exact Or.inl ⟨by rw [h1]; norm_num, h2.symm⟩
    · exact Or.inr ⟨h1.symm, by rw [h2]; norm_num⟩
    · exact Or.inr ⟨h1.symm, by rw [h2]; norm_num⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h1 | h1
      · exact Or.inr (Or.inl ⟨by omega, h2.symm⟩)
      · exact Or.inl ⟨by omega, h2.symm⟩
    · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, by omega⟩))

public lemma discLap_eq (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap u p = u (p.1 + 1, p.2) + u (p.1 - 1, p.2) +
      u (p.1, p.2 + 1) + u (p.1, p.2 - 1) - 4 * u p := by
  unfold discLap nbrs4
  have h1 : (p.1 + 1, p.2) ∉ ({(p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} :
      Finset (ℤ × ℤ)) := by simp [Prod.ext_iff]; omega
  have h2 : (p.1 - 1, p.2) ∉ ({(p.1, p.2 + 1), (p.1, p.2 - 1)} :
      Finset (ℤ × ℤ)) := by simp [Prod.ext_iff]
  have h3 : (p.1, p.2 + 1) ∉ ({(p.1, p.2 - 1)} : Finset (ℤ × ℤ)) := by
    simp [Prod.ext_iff]; omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]; ring

public lemma discLapNeu_empty (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : discLapNeu ∅ u p = discLap u p := by
  simp [discLapNeu, nbrsNeu, discLap]

public lemma discLapNeu_add (Ω : Finset (ℤ × ℤ)) (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLapNeu Ω (fun x ↦ u x + v x) p = discLapNeu Ω u p + discLapNeu Ω v p := by
  unfold discLapNeu; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

public lemma discLapNeu_sub (Ω : Finset (ℤ × ℤ)) (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLapNeu Ω (fun x ↦ u x - v x) p = discLapNeu Ω u p - discLapNeu Ω v p := by
  unfold discLapNeu; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

public lemma discLapNeu_smul (Ω : Finset (ℤ × ℤ)) (c : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLapNeu Ω (fun x ↦ c * u x) p = c * discLapNeu Ω u p := by
  unfold discLapNeu; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

public lemma discLap_add (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap (fun x ↦ u x + v x) p = discLap u p + discLap v p := by
  simpa [discLapNeu_empty] using discLapNeu_add ∅ u v p

public lemma discLap_sub (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap (fun x ↦ u x - v x) p = discLap u p - discLap v p := by
  simpa [discLapNeu_empty] using discLapNeu_sub ∅ u v p

public lemma discLap_smul (c : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap (fun x ↦ c * u x) p = c * discLap u p := by
  simpa [discLapNeu_empty] using discLapNeu_smul ∅ c u p

public lemma discLap_const (c : ℝ) (p : ℤ × ℤ) : discLap (fun _ ↦ c) p = 0 := by simp [discLap]

public lemma discLap_quad (c : ℤ × ℤ) (p : ℤ × ℤ) :
    discLap (fun q ↦ ((q.1 - c.1 : ℤ) : ℝ) ^ 2 + ((q.2 - c.2 : ℤ) : ℝ) ^ 2) p = 4 := by
  rw [discLap_eq]
  push_cast
  ring

/-! ### Section 2: SPD Energy Identity and Unique Solvability -/

/-- Discrete Green's first identity for `discLapNeu Ω` with zero Dirichlet boundary outside `V`. -/
public theorem discLapNeu_energy {Ω V : Finset (ℤ × ℤ)} (hdisj : Disjoint Ω V)
    {u : ℤ × ℤ → ℝ} (hu : ∀ p ∉ V, u p = 0) :
    2 * (- ∑ p ∈ V, u p * discLapNeu Ω u p) =
      ∑ p ∈ V, ∑ q ∈ nbrsNeu Ω p,
        if q ∈ V then (u p - u q) ^ 2 else 2 * u p ^ 2 := by
  classical
  have hneg : - ∑ p ∈ V, u p * discLapNeu Ω u p =
      ∑ p ∈ V, ∑ q ∈ nbrsNeu Ω p, u p * (u p - u q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold discLapNeu
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hneg]
  have hsplit : ∀ p ∈ V, ∑ q ∈ nbrsNeu Ω p, u p * (u p - u q) =
      (∑ q ∈ (nbrsNeu Ω p).filter (· ∈ V), u p * (u p - u q)) +
      (∑ q ∈ (nbrsNeu Ω p).filter (· ∉ V), u p ^ 2) := by
    intro p _
    rw [← Finset.sum_filter_add_sum_filter_not (nbrsNeu Ω p) (· ∈ V)]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hu q (Finset.mem_filter.mp hq).2]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]
  have hsplit_rhs : ∀ p ∈ V,
      (∑ q ∈ nbrsNeu Ω p, if q ∈ V then (u p - u q) ^ 2 else 2 * u p ^ 2) =
      (∑ q ∈ (nbrsNeu Ω p).filter (· ∈ V), (u p - u q) ^ 2) +
      (∑ q ∈ (nbrsNeu Ω p).filter (· ∉ V), 2 * u p ^ 2) := by
    intro p _
    rw [← Finset.sum_filter_add_sum_filter_not (nbrsNeu Ω p) (· ∈ V)]
    congr 1
    · refine Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
    · refine Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
  rw [Finset.sum_congr rfl hsplit_rhs, Finset.sum_add_distrib]
  have hbdry : 2 * ∑ p ∈ V, ∑ q ∈ (nbrsNeu Ω p).filter (· ∉ V), u p ^ 2 =
      ∑ p ∈ V, ∑ q ∈ (nbrsNeu Ω p).filter (· ∉ V), 2 * u p ^ 2 := by
    simp_rw [Finset.mul_sum]
  rw [hbdry]
  congr 1
  let E : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (V ×ˢ V).filter fun e ↦ gridAdj4 e.1 e.2
  have hconv : ∀ f : (ℤ × ℤ) → (ℤ × ℤ) → ℝ,
      (∑ p ∈ V, ∑ q ∈ (nbrsNeu Ω p).filter (· ∈ V), f p q) =
        ∑ e ∈ E, f e.1 e.2 := by
    intro f
    have h1 : (∑ e ∈ E, f e.1 e.2) =
        ∑ p ∈ V, ∑ q ∈ V, if gridAdj4 p q then f p q else 0 := by
      dsimp [E]
      rw [Finset.sum_filter, Finset.sum_product]
    rw [h1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp only [Finset.mem_filter, nbrsNeu, mem_nbrs4_iff]
    constructor
    · rintro ⟨⟨hadj, _⟩, hqV⟩; exact ⟨hqV, hadj⟩
    · rintro ⟨hqV, hadj⟩
      exact ⟨⟨hadj, Finset.disjoint_right.mp hdisj hqV⟩, hqV⟩
  rw [hconv (fun p q ↦ u p * (u p - u q)), hconv (fun p q ↦ (u p - u q) ^ 2)]
  have hswap : (∑ e ∈ E, u e.1 * (u e.1 - u e.2)) = ∑ e ∈ E, u e.2 * (u e.2 - u e.1) := by
    refine Finset.sum_bij (fun e _ ↦ e.swap) ?_ ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hprod, hadj⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, gridAdj4_symm.mp hadj⟩
    · intro a _ b _ hab; exact Prod.swap_injective hab
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hprod, hadj⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      refine ⟨e.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h2, h1⟩, gridAdj4_symm.mp hadj⟩, Prod.swap_swap e⟩
    · intro e _; rfl
  have h2 : 2 * ∑ e ∈ E, u e.1 * (u e.1 - u e.2) =
      (∑ e ∈ E, u e.1 * (u e.1 - u e.2)) + (∑ e ∈ E, u e.2 * (u e.2 - u e.1)) := by
    rw [← hswap]; ring
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Uniqueness for the mixed Dirichlet–Neumann problem on `V`. -/
public theorem discLapNeu_eq_zero_of_zero {Ω V : Finset (ℤ × ℤ)} (hdisj : Disjoint Ω V)
    (hreach : VReachBdry Ω V) {u : ℤ × ℤ → ℝ}
    (hu0 : ∀ p ∉ V, u p = 0) (hlap : ∀ p ∈ V, discLapNeu Ω u p = 0) :
    ∀ p, u p = 0 := by
  have henergy : ∑ p ∈ V, ∑ q ∈ nbrsNeu Ω p,
      (if q ∈ V then (u p - u q) ^ 2 else 2 * u p ^ 2) = 0 := by
    rw [← discLapNeu_energy hdisj hu0]
    have hsum : ∑ p ∈ V, u p * discLapNeu Ω u p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hlap p hp, mul_zero]
    rw [hsum]; ring
  have hnonneg : ∀ p ∈ V, ∀ q ∈ nbrsNeu Ω p,
      0 ≤ (if q ∈ V then (u p - u q) ^ 2 else 2 * u p ^ 2) := by
    intro p _ q _
    split_ifs <;> positivity
  have hterm : ∀ p ∈ V, ∀ q ∈ nbrsNeu Ω p,
      (if q ∈ V then (u p - u q) ^ 2 else 2 * u p ^ 2) = 0 := by
    intro p hp q hq
    have hp0 : ∑ r ∈ nbrsNeu Ω p, (if r ∈ V then (u p - u r) ^ 2 else 2 * u p ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
        Finset.sum_nonneg fun s hs ↦ hnonneg r hr s hs).mp henergy p hp
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦ hnonneg p hp s hs).mp hp0 q hq
  have hadj_eq : ∀ {a b : ℤ × ℤ}, a ∈ V → b ∈ V → gridAdj4 a b → u a = u b := by
    intro a b ha hb hadj
    have hbn : b ∈ nbrsNeu Ω a := Finset.mem_filter.mpr
      ⟨mem_nbrs4_iff.mpr hadj, Finset.disjoint_right.mp hdisj hb⟩
    have hsq := hterm a ha b hbn
    simp only [hb, ↓reduceIte] at hsq
    linarith [sq_eq_zero_iff.mp hsq]
  have hpath_eq : ∀ {a b : ℤ × ℤ}, GridPath4 (fun x ↦ x ∈ V) a b → u a = u b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hadj_eq hstep.1 hstep.2.1 hstep.2.2)
  intro p
  by_cases hpV : p ∈ V
  · obtain ⟨p', hp'V, hpath, q, hqneu, hqnotV⟩ := hreach p hpV
    have hq0 := hterm p' hp'V q hqneu
    simp only [hqnotV, ↓reduceIte] at hq0
    have hup' : u p' = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hpath_eq hpath, hup']
  · exact hu0 p hpV

/-- Unique existence of solutions to the mixed Dirichlet–Neumann discrete Poisson equation. -/
public theorem exists_unique_discLapNeu {Ω V : Finset (ℤ × ℤ)} (hdisj : Disjoint Ω V)
    (hreach : VReachBdry Ω V) (f : ℤ × ℤ → ℝ) :
    ∃! u : ℤ × ℤ → ℝ,
      (∀ p ∉ V, u p = 0) ∧ (∀ p ∈ V, discLapNeu Ω u p = f p) := by
  classical
  let ext0 : (V → ℝ) → (ℤ × ℤ → ℝ) :=
    fun v p ↦ if hp : p ∈ V then v ⟨p, hp⟩ else 0
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun v p ↦ discLapNeu Ω (ext0 v) p.1
      map_add' := fun v w ↦ by
        ext p
        have heq : ext0 (v + w) = fun x ↦ ext0 v x + ext0 w x := by
          ext x; dsimp [ext0]; split_ifs <;> simp
        rw [heq, discLapNeu_add]; rfl
      map_smul' := fun c v ↦ by
        ext p
        have heq : ext0 (c • v) = fun x ↦ c * ext0 v x := by
          ext x; dsimp [ext0]; split_ifs <;> simp
        rw [heq, discLapNeu_smul]; rfl }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hzero := discLapNeu_eq_zero_of_zero hdisj hreach (u := ext0 v)
      (fun p hp ↦ by simp [ext0, hp])
      (fun p hp ↦ congr_fun hv ⟨p, hp⟩)
    ext ⟨p, hp⟩
    have := hzero p
    simpa [ext0, hp] using this
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨v, hv⟩ := hsurj (fun p ↦ f p.1)
  have hv_eq : ∀ p ∈ V, discLapNeu Ω (ext0 v) p = f p :=
    fun p hp ↦ congr_fun hv ⟨p, hp⟩
  refine ⟨ext0 v, ⟨fun p hp ↦ by simp [ext0, hp], hv_eq⟩, ?_⟩
  rintro w ⟨hw0, hwlap⟩
  have hdiff : ∀ p, (w p - ext0 v p) = 0 :=
    discLapNeu_eq_zero_of_zero hdisj hreach
      (fun p hp ↦ by simp [hw0 p hp, ext0, hp])
      (fun p hp ↦ by rw [discLapNeu_sub, hwlap p hp, hv_eq p hp, sub_self])
  ext p; linarith [hdiff p]

/-- Every finite set `V` satisfies `VReachBdry ∅ V` (walk east to escape). -/
public lemma vReachBdry_empty (V : Finset (ℤ × ℤ)) : VReachBdry ∅ V := by
  intro p hp
  by_cases hne : V.Nonempty
  · let M : ℤ := (V.image Prod.fst).max' (hne.image Prod.fst) + 1
    have hltM : ∀ r ∈ V, r.1 < M := fun r hr ↦
      Int.lt_add_one_iff.mpr (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr))
    suffices h : ∀ (n : ℕ) (r : ℤ × ℤ), r ∈ V → (M - r.1).toNat ≤ n →
        ∃ p' ∈ V, GridPath4 (fun a ↦ a ∈ V) r p' ∧ ∃ q ∈ nbrsNeu ∅ p', q ∉ V by
      exact h (M - p.1).toNat p hp le_rfl
    intro n
    induction n with
    | zero =>
      intro r hr hle
      have := hltM r hr
      omega
    | succ n ih =>
      intro r hr hle
      let r1 : ℤ × ℤ := (r.1 + 1, r.2)
      have hadj : gridAdj4 r r1 := Or.inl ⟨by dsimp [r1]; norm_num, rfl⟩
      by_cases hr1 : r1 ∈ V
      · obtain ⟨p', hp'V, hpath, q, hq⟩ := ih r1 hr1 (by have := hltM r hr; dsimp [r1]; omega)
        exact ⟨p', hp'V, Relation.ReflTransGen.head ⟨hr, hr1, hadj⟩ hpath, q, hq⟩
      · refine ⟨r, hr, Relation.ReflTransGen.refl, r1, ?_, hr1⟩
        exact Finset.mem_filter.mpr ⟨mem_nbrs4_iff.mpr hadj, by simp⟩
  · exfalso; exact hne ⟨p, hp⟩

/-- Unique existence of solutions to the discrete Dirichlet problem on any finite `V`. -/
public theorem exists_discLap_dirichlet (V : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℝ) :
    ∃ u : ℤ × ℤ → ℝ, (∀ p ∉ V, u p = g p) ∧ (∀ p ∈ V, discLap u p = f p) := by
  obtain ⟨v, ⟨hv0, hvlap⟩, _⟩ :=
    exists_unique_discLapNeu (Finset.disjoint_empty_left V) (vReachBdry_empty V)
      (fun p ↦ f p - discLap g p)
  refine ⟨fun p ↦ v p + g p, fun p hp ↦ by simp [hv0 p hp], fun p hp ↦ ?_⟩
  rw [discLap_add, ← discLapNeu_empty, hvlap p hp]; ring

/-! ### Section 3: Discrete Maximum Principles -/

/-- Discrete minimum principle for `discLapNeu Ω`: superharmonic + nonnegative Dirichlet boundary
implies nonnegative everywhere on `V`. -/
public theorem discLapNeu_nonneg_of_nonpos {Ω V : Finset (ℤ × ℤ)} (hdisj : Disjoint Ω V)
    (hreach : VReachBdry Ω V) {u : ℤ × ℤ → ℝ}
    (hsuper : ∀ p ∈ V, discLapNeu Ω u p ≤ 0)
    (hbdry : ∀ q, q ∉ Ω → q ∉ V → 0 ≤ u q) :
    ∀ p ∈ V, 0 ≤ u p := by
  intro p0 hp0
  by_contra hneg
  push Not at hneg
  have hne : V.Nonempty := ⟨p0, hp0⟩
  obtain ⟨pm, hpmV, hpm_min⟩ := V.exists_min_image u hne
  have hm_neg : u pm < 0 := lt_of_le_of_lt (hpm_min p0 hp0) hneg
  have hstep_min : ∀ {a : ℤ × ℤ}, a ∈ V → u a = u pm →
      ∀ q ∈ nbrsNeu Ω a, u q = u pm := by
    intro a ha hau q hq
    have hall : ∀ r ∈ nbrsNeu Ω a, 0 ≤ u r - u a := by
      intro r hr
      by_cases hrV : r ∈ V
      · linarith [hpm_min r hrV]
      · have hrΩ : r ∉ Ω := (Finset.mem_filter.mp hr).2
        linarith [hbdry r hrΩ hrV]
    have hsum0 : ∑ r ∈ nbrsNeu Ω a, (u r - u a) = 0 :=
      le_antisymm (hsuper a ha) (Finset.sum_nonneg hall)
    have hq0 := (Finset.sum_eq_zero_iff_of_nonneg hall).mp hsum0 q hq
    linarith
  have hpath_min : ∀ {a : ℤ × ℤ}, GridPath4 (fun x ↦ x ∈ V) pm a → u a = u pm := by
    intro a h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      have hqn : _ ∈ nbrsNeu Ω _ := Finset.mem_filter.mpr
        ⟨mem_nbrs4_iff.mpr hstep.2.2, Finset.disjoint_right.mp hdisj hstep.2.1⟩
      exact hstep_min hstep.1 ih _ hqn
  obtain ⟨p', hp'V, hpath, q, hqneu, hqnotV⟩ := hreach pm hpmV
  have huq : u q = u pm := hstep_min hp'V (hpath_min hpath) q hqneu
  have hq0 : 0 ≤ u q := hbdry q (Finset.mem_filter.mp hqneu).2 hqnotV
  linarith

/-- Discrete maximum principle on the support of the negative Laplacian: if `discLapNeu Ω u ≤ 0`
on `V`, `u ≤ M` on Dirichlet boundary, and `u ≤ M` where `discLapNeu Ω u < 0`, then `u ≤ M`
everywhere on `V`. -/
public theorem discLapNeu_le_of_support {Ω V : Finset (ℤ × ℤ)} (hdisj : Disjoint Ω V)
    (hreach : VReachBdry Ω V) {u : ℤ × ℤ → ℝ} {M : ℝ}
    (hsuper : ∀ p ∈ V, discLapNeu Ω u p ≤ 0)
    (hbdry : ∀ q, q ∉ Ω → q ∉ V → u q ≤ M)
    (hsupp : ∀ p ∈ V, discLapNeu Ω u p < 0 → u p ≤ M) :
    ∀ p ∈ V, u p ≤ M := by
  intro p0 hp0
  by_contra hgt
  push Not at hgt
  have hne : V.Nonempty := ⟨p0, hp0⟩
  obtain ⟨pm, hpmV, hpm_max⟩ := V.exists_max_image u hne
  have hm_gt : M < u pm := lt_of_lt_of_le hgt (hpm_max p0 hp0)
  have hstep_max : ∀ {a : ℤ × ℤ}, a ∈ V → u a = u pm →
      ∀ q ∈ nbrsNeu Ω a, u q = u pm := by
    intro a ha hau q hq
    have hlap0 : discLapNeu Ω u a = 0 := by
      rcases lt_or_eq_of_le (hsuper a ha) with hlt | heq
      · linarith [hsupp a ha hlt]
      · exact heq
    have hall : ∀ r ∈ nbrsNeu Ω a, 0 ≤ u a - u r := by
      intro r hr
      by_cases hrV : r ∈ V
      · linarith [hpm_max r hrV]
      · have hrΩ : r ∉ Ω := (Finset.mem_filter.mp hr).2
        linarith [hbdry r hrΩ hrV]
    have hsum0 : ∑ r ∈ nbrsNeu Ω a, (u a - u r) = 0 := by
      have : ∑ r ∈ nbrsNeu Ω a, (u a - u r) = - discLapNeu Ω u a := by
        unfold discLapNeu; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, hlap0, neg_zero]
    have hq0 := (Finset.sum_eq_zero_iff_of_nonneg hall).mp hsum0 q hq
    linarith
  have hpath_max : ∀ {a : ℤ × ℤ}, GridPath4 (fun x ↦ x ∈ V) pm a → u a = u pm := by
    intro a h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      have hqn : _ ∈ nbrsNeu Ω _ := Finset.mem_filter.mpr
        ⟨mem_nbrs4_iff.mpr hstep.2.2, Finset.disjoint_right.mp hdisj hstep.2.1⟩
      exact hstep_max hstep.1 ih _ hqn
  obtain ⟨p', hp'V, hpath, q, hqneu, hqnotV⟩ := hreach pm hpmV
  have huq : u q = u pm := hstep_max hp'V (hpath_max hpath) q hqneu
  have hqM : u q ≤ M := hbdry q (Finset.mem_filter.mp hqneu).2 hqnotV
  linarith

/-- Discrete Dirichlet comparison principle on any finite `V`. -/
public theorem discLap_le_of_ge {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ → ℝ}
    (hlap : ∀ p ∈ V, discLap v p ≤ discLap u p)
    (hbdry : ∀ q ∉ V, u q ≤ v q) :
    ∀ p ∈ V, u p ≤ v p := by
  intro p hp
  have h0 := discLapNeu_nonneg_of_nonpos (Finset.disjoint_empty_left V) (vReachBdry_empty V)
    (u := fun x ↦ v x - u x)
    (fun q hq ↦ by rw [discLapNeu_sub, discLapNeu_empty, discLapNeu_empty]; linarith [hlap q hq])
    (fun q _ hqV ↦ by linarith [hbdry q hqV]) p hp
  linarith

/-! ### Section 4: Discrete Caccioppoli, 2D Sobolev, and Interior Gradient Estimate -/

/-- Algebraic core of the discrete Caccioppoli inequality. -/
private lemma caccioppoli_alg (a b x y : ℝ) :
    ((a ^ 2 + b ^ 2) / 4) * (y - x) ^ 2 ≤
      (b ^ 2 * y - a ^ 2 * x) * (y - x) + (b - a) ^ 2 * (x ^ 2 + y ^ 2) := by
  have h1 : 0 ≤ ((b + a) * (y - x) + 2 * (b - a) * (x + y)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b - a) ^ 2 * (x - y) ^ 2 := by positivity
  nlinarith [sq_nonneg ((b - a) * (y - x))]

/-- 1D summation by parts on `Icc A B` when `w A = 0` and `w B = 0`. -/
private lemma sum_Icc_sbp_1D {A B : ℤ} (hAB : A ≤ B) (w u : ℤ → ℝ)
    (hA : w A = 0) (hB : w B = 0) :
    - ∑ i ∈ Finset.Icc A B, w i * (u (i + 1) + u (i - 1) - 2 * u i) =
      ∑ i ∈ Finset.Icc A (B - 1), (w (i + 1) - w i) * (u (i + 1) - u i) := by
  have hsplit : ∑ i ∈ Finset.Icc A B, w i * (u (i + 1) + u (i - 1) - 2 * u i) =
      (∑ i ∈ Finset.Icc A B, w i * (u (i + 1) - u i)) -
      (∑ i ∈ Finset.Icc A B, w i * (u i - u (i - 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  have hfirst : ∑ i ∈ Finset.Icc A B, w i * (u (i + 1) - u i) =
      ∑ i ∈ Finset.Icc A (B - 1), w i * (u (i + 1) - u i) := by
    have hins : Finset.Icc A B = insert B (Finset.Icc A (B - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hB, zero_mul, zero_add]
  have hsecond : ∑ i ∈ Finset.Icc A B, w i * (u i - u (i - 1)) =
      ∑ i ∈ Finset.Icc A (B - 1), w (i + 1) * (u (i + 1) - u i) := by
    have hins : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hA, zero_mul, zero_add]
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro i _; conv_rhs => rw [show i - 1 + 1 = i by omega]
  rw [hfirst, hsecond, neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- 2D summation by parts on `discBox c R` when `w = 0` on the boundary of `discBox c R`. -/
private lemma sum_box_sbp_2D {c : ℤ × ℤ} {R : ℤ} (hR : 1 ≤ R) (w u : ℤ × ℤ → ℝ)
    (hw_x1 : ∀ j, w (c.1 - R, j) = 0) (hw_x2 : ∀ j, w (c.1 + R, j) = 0)
    (hw_y1 : ∀ i, w (i, c.2 - R) = 0) (hw_y2 : ∀ i, w (i, c.2 + R) = 0) :
    - ∑ p ∈ discBox c R, w p * discLap u p =
      (∑ j ∈ Finset.Icc (c.2 - R) (c.2 + R), ∑ i ∈ Finset.Icc (c.1 - R) (c.1 + R - 1),
        (w (i + 1, j) - w (i, j)) * (u (i + 1, j) - u (i, j))) +
      (∑ i ∈ Finset.Icc (c.1 - R) (c.1 + R), ∑ j ∈ Finset.Icc (c.2 - R) (c.2 + R - 1),
        (w (i, j + 1) - w (i, j)) * (u (i, j + 1) - u (i, j))) := by
  have hdecomp : ∑ p ∈ discBox c R, w p * discLap u p =
      (∑ p ∈ discBox c R, w p * (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) - 2 * u p)) +
      (∑ p ∈ discBox c R, w p * (u (p.1, p.2 + 1) + u (p.1, p.2 - 1) - 2 * u p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [discLap_eq]; ring
  rw [hdecomp, neg_add]
  congr 1
  · unfold discBox
    rw [Finset.sum_product_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact sum_Icc_sbp_1D (by omega) (fun i ↦ w (i, j)) (fun i ↦ u (i, j)) (hw_x1 j) (hw_x2 j)
  · unfold discBox
    rw [Finset.sum_product, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_Icc_sbp_1D (by omega) (fun j ↦ w (i, j)) (fun j ↦ u (i, j)) (hw_y1 i) (hw_y2 i)

private lemma abs_max_zero_sub_le (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  have h0 := abs_nonneg (x - y)
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_le]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_le]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact h0

private lemma abs_min_one_sub_le (x y : ℝ) : |min 1 x - min 1 y| ≤ |x - y| := by
  have h0 := abs_nonneg (x - y)
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
  · rw [min_eq_right hx, min_eq_right hy]
  · rw [min_eq_right hx, min_eq_left hy, abs_le]; constructor <;> linarith
  · rw [min_eq_left hx, min_eq_right hy, abs_le]; constructor <;> linarith
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact h0

private lemma sq_add4_le (x₁ x₂ x₃ x₄ : ℝ) :
    (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
    sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]

private lemma sum_Icc_sq_pair_le (A B : ℤ) (g : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc A (B - 1), (g i ^ 2 + g (i + 1) ^ 2) ≤
      2 * ∑ i ∈ Finset.Icc A B, g i ^ 2 := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.Icc A (B - 1), g i ^ 2 ≤ ∑ i ∈ Finset.Icc A B, g i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ ↦ sq_nonneg _)
  have h2 :
      ∑ i ∈ Finset.Icc A (B - 1), g (i + 1) ^ 2 ≤ ∑ i ∈ Finset.Icc A B, g i ^ 2 := by
    have hbij : ∑ i ∈ Finset.Icc A (B - 1), g (i + 1) ^ 2 =
        ∑ i ∈ Finset.Icc (A + 1) B, g i ^ 2 := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro a _ b _ h; omega
      · intro i hi; refine ⟨i - 1, ?_, by omega⟩; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro _ _; rfl
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ ↦ sq_nonneg _)
  linarith

/-- **Discrete Caccioppoli inequality**: for `u` discrete harmonic on `discBox c (2 * k)`
(`k ≥ 1`), the discrete Dirichlet energy on `discBox c k` is at most `(32 / k^2)` times the
`ℓ²` energy on `discBox c (2 * k)`. -/
public theorem discCaccioppoli {c : ℤ × ℤ} {k : ℤ} (hk : 1 ≤ k) {u : ℤ × ℤ → ℝ}
    (hharm : ∀ p ∈ discBox c (2 * k), discLap u p = 0) :
    ∑ p ∈ discBox c k, (discDx u p ^ 2 + discDy u p ^ 2) ≤
      (32 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k)
  let ψ : ℤ → ℝ := fun t ↦ max 0 (min 1 ((2 * (k : ℝ) - |(t : ℝ)|) / (k : ℝ)))
  let φ : ℤ × ℤ → ℝ := fun p ↦ ψ (p.1 - c.1) * ψ (p.2 - c.2)
  have hψ_01 : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_one : ∀ t, |t| ≤ k → ψ t = 1 := by
    intro t ht
    have htr : |(t : ℝ)| ≤ (k : ℝ) := by exact_mod_cast ht
    have hge : 1 ≤ (2 * (k : ℝ) - |(t : ℝ)|) / (k : ℝ) :=
      (one_le_div hk_pos).mpr (by linarith)
    dsimp [ψ]; rw [min_eq_left hge, max_eq_right zero_le_one]
  have hψ_zero : ∀ t, 2 * k ≤ |t| → ψ t = 0 := by
    intro t ht
    have htr : 2 * (k : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast ht
    have hle : (2 * (k : ℝ) - |(t : ℝ)|) / (k : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hk_pos.le
    dsimp [ψ]; rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hψ_lip : ∀ t : ℤ, |ψ (t + 1) - ψ t| ≤ 1 / (k : ℝ) := by
    intro t
    have hf : |(2 * (k : ℝ) - |((t + 1 : ℤ) : ℝ)|) / (k : ℝ) -
        (2 * (k : ℝ) - |(t : ℝ)|) / (k : ℝ)| ≤ 1 / (k : ℝ) := by
      have hdiff : (2 * (k : ℝ) - |((t + 1 : ℤ) : ℝ)|) / (k : ℝ) -
          (2 * (k : ℝ) - |(t : ℝ)|) / (k : ℝ) =
          (|(t : ℝ)| - |((t + 1 : ℤ) : ℝ)|) / (k : ℝ) := by ring
      rw [hdiff, abs_div, abs_of_pos hk_pos]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have h1 := abs_abs_sub_abs_le_abs_sub (t : ℝ) ((t + 1 : ℤ) : ℝ)
      have h2 : (t : ℝ) - ((t + 1 : ℤ) : ℝ) = -1 := by push_cast; ring
      rw [h2, abs_neg, abs_one] at h1; exact h1
    exact ((abs_max_zero_sub_le _ _).trans (abs_min_one_sub_le _ _)).trans hf
  have hφ_x : ∀ i j, (φ (i + 1, j) - φ (i, j)) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
    intro i j
    have h1 : φ (i + 1, j) - φ (i, j) = (ψ (i + 1 - c.1) - ψ (i - c.1)) * ψ (j - c.2) := by
      dsimp [φ]; ring
    have h2 : |φ (i + 1, j) - φ (i, j)| ≤ 1 / (k : ℝ) := by
      rw [h1, abs_mul, abs_of_nonneg (hψ_01 _).1]
      have h3 : |ψ (i + 1 - c.1) - ψ (i - c.1)| ≤ 1 / (k : ℝ) := by
        simpa [show i + 1 - c.1 = (i - c.1) + 1 by omega] using hψ_lip (i - c.1)
      exact (mul_le_mul h3 (hψ_01 _).2 (hψ_01 _).1 (by positivity)).trans_eq (mul_one _)
    calc (φ (i + 1, j) - φ (i, j)) ^ 2 = |φ (i + 1, j) - φ (i, j)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = 1 / (k : ℝ) ^ 2 := by ring
  have hφ_y : ∀ i j, (φ (i, j + 1) - φ (i, j)) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
    intro i j
    have h1 : φ (i, j + 1) - φ (i, j) = ψ (i - c.1) * (ψ (j + 1 - c.2) - ψ (j - c.2)) := by
      dsimp [φ]; ring
    have h2 : |φ (i, j + 1) - φ (i, j)| ≤ 1 / (k : ℝ) := by
      rw [h1, abs_mul, abs_of_nonneg (hψ_01 _).1]
      have h3 : |ψ (j + 1 - c.2) - ψ (j - c.2)| ≤ 1 / (k : ℝ) := by
        simpa [show j + 1 - c.2 = (j - c.2) + 1 by omega] using hψ_lip (j - c.2)
      exact (mul_le_mul (hψ_01 _).2 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc (φ (i, j + 1) - φ (i, j)) ^ 2 = |φ (i, j + 1) - φ (i, j)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = 1 / (k : ℝ) ^ 2 := by ring
  let w : ℤ × ℤ → ℝ := fun p ↦ φ p ^ 2 * u p
  have hψ_neg2k : ψ (-(2 * k)) = 0 := hψ_zero _ (by rw [abs_neg, abs_of_nonneg (by omega)])
  have hψ_pos2k : ψ (2 * k) = 0 := hψ_zero _ (by rw [abs_of_nonneg (by omega)])
  have hsbp := sum_box_sbp_2D (c := c) (R := 2 * k) (by omega) w u
    (fun j ↦ by dsimp [w, φ]; rw [show c.1 - 2 * k - c.1 = -(2 * k) by omega, hψ_neg2k]; ring)
    (fun j ↦ by dsimp [w, φ]; rw [show c.1 + 2 * k - c.1 = 2 * k by omega, hψ_pos2k]; ring)
    (fun i ↦ by dsimp [w, φ]; rw [show c.2 - 2 * k - c.2 = -(2 * k) by omega, hψ_neg2k]; ring)
    (fun i ↦ by dsimp [w, φ]; rw [show c.2 + 2 * k - c.2 = 2 * k by omega, hψ_pos2k]; ring)
  have hzero : - ∑ p ∈ discBox c (2 * k), w p * discLap u p = 0 := by
    rw [Finset.sum_eq_zero fun p hp ↦ by rw [hharm p hp, mul_zero], neg_zero]
  rw [hzero] at hsbp
  have hx_bound :
      (∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k),
        ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k - 1),
          ((φ (i, j) ^ 2 + φ (i + 1, j) ^ 2) / 4) * discDx u (i, j) ^ 2) ≤
      (∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k),
        ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k - 1),
          (w (i + 1, j) - w (i, j)) * (u (i + 1, j) - u (i, j))) +
      (2 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
    have hstep :
        (∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k),
          ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k - 1),
            ((φ (i, j) ^ 2 + φ (i + 1, j) ^ 2) / 4) * discDx u (i, j) ^ 2) ≤
        (∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k),
          ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k - 1),
            ((w (i + 1, j) - w (i, j)) * (u (i + 1, j) - u (i, j)) +
              (1 / (k : ℝ) ^ 2) * (u (i, j) ^ 2 + u (i + 1, j) ^ 2))) := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have hc := caccioppoli_alg (φ (i, j)) (φ (i + 1, j)) (u (i, j)) (u (i + 1, j))
      have hlip := mul_le_mul_of_nonneg_right (hφ_x i j)
        (add_nonneg (sq_nonneg (u (i, j))) (sq_nonneg (u (i + 1, j))))
      dsimp [w, discDx] at *; linarith
    refine hstep.trans ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    have htot :
        (∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k),
          ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k - 1),
            (u (i, j) ^ 2 + u (i + 1, j) ^ 2)) ≤
        2 * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
      rw [discBox, Finset.sum_product_right, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        sum_Icc_sq_pair_le (c.1 - 2 * k) (c.1 + 2 * k) (fun i ↦ u (i, j))
    calc (1 / (k : ℝ) ^ 2) * _
        ≤ (1 / (k : ℝ) ^ 2) * (2 * ∑ p ∈ discBox c (2 * k), u p ^ 2) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (2 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by ring
  have hy_bound :
      (∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k),
        ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k - 1),
          ((φ (i, j) ^ 2 + φ (i, j + 1) ^ 2) / 4) * discDy u (i, j) ^ 2) ≤
      (∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k),
        ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k - 1),
          (w (i, j + 1) - w (i, j)) * (u (i, j + 1) - u (i, j))) +
      (2 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
    have hstep :
        (∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k),
          ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k - 1),
            ((φ (i, j) ^ 2 + φ (i, j + 1) ^ 2) / 4) * discDy u (i, j) ^ 2) ≤
        (∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k),
          ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k - 1),
            ((w (i, j + 1) - w (i, j)) * (u (i, j + 1) - u (i, j)) +
              (1 / (k : ℝ) ^ 2) * (u (i, j) ^ 2 + u (i, j + 1) ^ 2))) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hc := caccioppoli_alg (φ (i, j)) (φ (i, j + 1)) (u (i, j)) (u (i, j + 1))
      have hlip := mul_le_mul_of_nonneg_right (hφ_y i j)
        (add_nonneg (sq_nonneg (u (i, j))) (sq_nonneg (u (i, j + 1))))
      dsimp [w, discDy] at *; linarith
    refine hstep.trans ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    have htot :
        (∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k),
          ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k - 1),
            (u (i, j) ^ 2 + u (i, j + 1) ^ 2)) ≤
        2 * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
      rw [discBox, Finset.sum_product, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        sum_Icc_sq_pair_le (c.2 - 2 * k) (c.2 + 2 * k) (fun j ↦ u (i, j))
    calc (1 / (k : ℝ) ^ 2) * _
        ≤ (1 / (k : ℝ) ^ 2) * (2 * ∑ p ∈ discBox c (2 * k), u p ^ 2) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (2 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by ring
  have hφ_one : ∀ i j, i ∈ Finset.Icc (c.1 - k) (c.1 + k) →
      j ∈ Finset.Icc (c.2 - k) (c.2 + k) → φ (i, j) = 1 := fun i j hi hj ↦ by
    rw [Finset.mem_Icc] at hi hj
    dsimp [φ]
    rw [hψ_one (i - c.1) (abs_le.mpr ⟨by omega, by omega⟩),
      hψ_one (j - c.2) (abs_le.mpr ⟨by omega, by omega⟩), mul_one]
  have hlhs_x : (1 / 4 : ℝ) * ∑ p ∈ discBox c k, discDx u p ^ 2 ≤
      ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k),
        ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k - 1),
          ((φ (i, j) ^ 2 + φ (i + 1, j) ^ 2) / 4) * discDx u (i, j) ^ 2 := by
    rw [discBox, Finset.sum_product_right, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ ↦ by positivity))
    rw [hφ_one i j hi hj]
    nlinarith [sq_nonneg (φ (i + 1, j)), sq_nonneg (discDx u (i, j))]
  have hlhs_y : (1 / 4 : ℝ) * ∑ p ∈ discBox c k, discDy u p ^ 2 ≤
      ∑ i ∈ Finset.Icc (c.1 - 2 * k) (c.1 + 2 * k),
        ∑ j ∈ Finset.Icc (c.2 - 2 * k) (c.2 + 2 * k - 1),
          ((φ (i, j) ^ 2 + φ (i, j + 1) ^ 2) / 4) * discDy u (i, j) ^ 2 := by
    rw [discBox, Finset.sum_product, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ ↦ by positivity))
    rw [hφ_one i j hi hj]
    nlinarith [sq_nonneg (φ (i, j + 1)), sq_nonneg (discDy u (i, j))]
  rw [Finset.sum_add_distrib]
  have hnn_u : 0 ≤ ∑ p ∈ discBox c (2 * k), u p ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hqtr : (1 / 4 : ℝ) * (∑ p ∈ discBox c k, discDx u p ^ 2 +
      ∑ p ∈ discBox c k, discDy u p ^ 2) ≤
      (4 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
    have h4 : (4 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 =
        (2 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 +
        (2 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by ring
    linarith [hsbp, hx_bound, hy_bound, hlhs_x, hlhs_y, h4]
  have h16 : 4 * ((4 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2) ≤
      (32 / (k : ℝ) ^ 2) * ∑ p ∈ discBox c (2 * k), u p ^ 2 := by
    have hmul : 4 * (4 / (k : ℝ) ^ 2) ≤ 32 / (k : ℝ) ^ 2 := by
      have : 4 * (4 / (k : ℝ) ^ 2) = 16 / (k : ℝ) ^ 2 := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    calc 4 * ((4 / (k : ℝ) ^ 2) * _) = (4 * (4 / (k : ℝ) ^ 2)) * _ := by ring
      _ ≤ (32 / (k : ℝ) ^ 2) * _ := mul_le_mul_of_nonneg_right hmul hnn_u
  linarith

/-- 2D discrete telescoping Sobolev inequality: bounds `w c ^ 2` by `ℓ²` norms of `w`, `dx w`,
`dy w`, and `dx (dy w)` on `discBox c k`. -/
public theorem discSobolev2D {c : ℤ × ℤ} {k : ℤ} (hk : 1 ≤ k) (w : ℤ × ℤ → ℝ) :
    w c ^ 2 ≤ 4 * (k : ℝ) ^ 2 * ∑ p ∈ discBox c k,
      (discDx (discDy w) p ^ 2 + (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 +
        (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 + (1 / (k : ℝ) ^ 4) * w p ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k)
  let ψ : ℤ → ℝ := fun t ↦ max 0 (1 - |(t : ℝ)| / (k : ℝ))
  let v : ℤ × ℤ → ℝ := fun p ↦ ψ (p.1 - c.1) * ψ (p.2 - c.2) * w p
  have hψ0 : ψ 0 = 1 := by dsimp [ψ]; norm_num
  have hψk : ψ (-k) = 0 := by
    dsimp [ψ]
    rw [Int.cast_neg, abs_neg, abs_of_pos hk_pos, div_self hk_pos.ne', sub_self, max_self]
  have hψ_01 : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hk_pos.le))⟩
  have hψ_lip : ∀ t : ℤ, |ψ (t + 1) - ψ t| ≤ 1 / (k : ℝ) := by
    intro t
    have hf : |(1 - |((t + 1 : ℤ) : ℝ)| / (k : ℝ)) -
        (1 - |(t : ℝ)| / (k : ℝ))| ≤ 1 / (k : ℝ) := by
      have hdiff : (1 - |((t + 1 : ℤ) : ℝ)| / (k : ℝ)) - (1 - |(t : ℝ)| / (k : ℝ)) =
          (|(t : ℝ)| - |((t + 1 : ℤ) : ℝ)|) / (k : ℝ) := by ring
      rw [hdiff, abs_div, abs_of_pos hk_pos]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have h1 := abs_abs_sub_abs_le_abs_sub (t : ℝ) ((t + 1 : ℤ) : ℝ)
      have h2 : (t : ℝ) - ((t + 1 : ℤ) : ℝ) = -1 := by push_cast; ring
      rw [h2, abs_neg, abs_one] at h1; exact h1
    exact (abs_max_zero_sub_le _ _).trans hf
  have htele : ∀ (a : ℤ) (g : ℤ → ℝ),
      ∑ i ∈ Finset.Icc (a - k) (a - 1), (g (i + 1) - g i) = g a - g (a - k) := by
    intro a g
    have hsub : ∀ n : ℕ, ∑ i ∈ Finset.Icc (a - k) (a - k + n - 1), (g (i + 1) - g i) =
        g (a - k + n) - g (a - k) := by
      intro n
      induction n with
      | zero =>
        have hempty : Finset.Icc (a - k) (a - k + (0 : ℕ) - 1) = ∅ := by
          ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty]; simp
      | succ n ih =>
        have hins : Finset.Icc (a - k) (a - k + (n + 1 : ℕ) - 1) =
            insert (a - k + (n : ℕ)) (Finset.Icc (a - k) (a - k + (n : ℕ) - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        have h1 : a - k + (n : ℕ) + 1 = a - k + ((n + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [h1]; ring
    have hk_eq : (a - k) + (k.toNat : ℤ) = a := by omega
    have := hsub k.toNat
    rwa [hk_eq] at this
  let Q : Finset (ℤ × ℤ) := Finset.Icc (c.1 - k) (c.1 - 1) ×ˢ Finset.Icc (c.2 - k) (c.2 - 1)
  have hwc : w c = ∑ p ∈ Q, discDx (discDy v) p := by
    have hsum : ∑ p ∈ Q, discDx (discDy v) p =
        ∑ i ∈ Finset.Icc (c.1 - k) (c.1 - 1),
          (∑ j ∈ Finset.Icc (c.2 - k) (c.2 - 1),
            ((v (i + 1, j + 1) - v (i + 1, j)) - (v (i, j + 1) - v (i, j)))) := by
      dsimp [Q]; rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [discDx, discDy]
    rw [hsum]
    have hinner : ∀ i : ℤ,
        (∑ j ∈ Finset.Icc (c.2 - k) (c.2 - 1),
          ((v (i + 1, j + 1) - v (i + 1, j)) - (v (i, j + 1) - v (i, j)))) =
        (v (i + 1, c.2) - v (i, c.2)) - (v (i + 1, c.2 - k) - v (i, c.2 - k)) := by
      intro i
      rw [Finset.sum_sub_distrib, htele c.2 (fun j ↦ v (i + 1, j)),
        htele c.2 (fun j ↦ v (i, j))]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    have hv_bot : ∀ i : ℤ, v (i, c.2 - k) = 0 := fun i ↦ by
      dsimp [v]; rw [show c.2 - k - c.2 = -k by omega, hψk]; ring
    have hv_left : v (c.1 - k, c.2) = 0 := by
      dsimp [v]; rw [show c.1 - k - c.1 = -k by omega, hψk]; ring
    have hsimp : ∑ i ∈ Finset.Icc (c.1 - k) (c.1 - 1),
        ((v (i + 1, c.2) - v (i, c.2)) - (v (i + 1, c.2 - k) - v (i, c.2 - k))) =
        ∑ i ∈ Finset.Icc (c.1 - k) (c.1 - 1), (v (i + 1, c.2) - v (i, c.2)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hv_bot, hv_bot]; ring
    rw [hsimp, htele c.1 (fun i ↦ v (i, c.2)), hv_left, sub_zero]
    dsimp [v]; rw [sub_self, sub_self, hψ0]; ring
  have hpt : ∀ p : ℤ × ℤ, discDx (discDy v) p ^ 2 ≤
      4 * (discDx (discDy w) p ^ 2 + (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 +
        (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 + (1 / (k : ℝ) ^ 4) * w p ^ 2) := by
    intro p
    let ax := ψ (p.1 + 1 - c.1)
    let bx := ψ (p.1 + 1 - c.1) - ψ (p.1 - c.1)
    let ay := ψ (p.2 + 1 - c.2)
    let by_ := ψ (p.2 + 1 - c.2) - ψ (p.2 - c.2)
    have hident : discDx (discDy v) p =
        ax * ay * discDx (discDy w) p + bx * ay * discDy w p +
        ax * by_ * discDx w p + bx * by_ * w p := by
      dsimp [discDx, discDy, v, ax, bx, ay, by_]; ring
    have hax : ax ^ 2 ≤ 1 := by have h := hψ_01 (p.1 + 1 - c.1); nlinarith
    have hay : ay ^ 2 ≤ 1 := by have h := hψ_01 (p.2 + 1 - c.2); nlinarith
    have hbx : bx ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
      have h' : |bx| ≤ 1 / (k : ℝ) := by
        dsimp [bx]; simpa [show p.1 + 1 - c.1 = (p.1 - c.1) + 1 by omega] using hψ_lip (p.1 - c.1)
      calc bx ^ 2 = |bx| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
        _ = 1 / (k : ℝ) ^ 2 := by ring
    have hby : by_ ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
      have h' : |by_| ≤ 1 / (k : ℝ) := by
        dsimp [by_]; simpa [show p.2 + 1 - c.2 = (p.2 - c.2) + 1 by omega] using hψ_lip (p.2 - c.2)
      calc by_ ^ 2 = |by_| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
        _ = 1 / (k : ℝ) ^ 2 := by ring
    have ht1 : (ax * ay * discDx (discDy w) p) ^ 2 ≤ discDx (discDy w) p ^ 2 := by
      have hmul : ax ^ 2 * ay ^ 2 ≤ 1 :=
        (mul_le_mul hax hay (sq_nonneg _) zero_le_one).trans_eq (mul_one _)
      calc (ax * ay * discDx (discDy w) p) ^ 2 = (ax ^ 2 * ay ^ 2) * discDx (discDy w) p ^ 2 := by
            ring
        _ ≤ 1 * discDx (discDy w) p ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = discDx (discDy w) p ^ 2 := one_mul _
    have ht2 : (bx * ay * discDy w p) ^ 2 ≤ (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 := by
      have hmul : bx ^ 2 * ay ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
        (mul_le_mul hbx hay (sq_nonneg _) (by positivity)).trans_eq (mul_one _)
      calc (bx * ay * discDy w p) ^ 2 = (bx ^ 2 * ay ^ 2) * discDy w p ^ 2 := by ring
        _ ≤ (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    have ht3 : (ax * by_ * discDx w p) ^ 2 ≤ (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 := by
      have hmul : ax ^ 2 * by_ ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
        (mul_le_mul hax hby (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc (ax * by_ * discDx w p) ^ 2 = (ax ^ 2 * by_ ^ 2) * discDx w p ^ 2 := by ring
        _ ≤ (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    have ht4 : (bx * by_ * w p) ^ 2 ≤ (1 / (k : ℝ) ^ 4) * w p ^ 2 := by
      have hmul : bx ^ 2 * by_ ^ 2 ≤ 1 / (k : ℝ) ^ 4 :=
        (mul_le_mul hbx hby (sq_nonneg _) (by positivity)).trans_eq (by ring)
      calc (bx * by_ * w p) ^ 2 = (bx ^ 2 * by_ ^ 2) * w p ^ 2 := by ring
        _ ≤ (1 / (k : ℝ) ^ 4) * w p ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    rw [hident]
    exact (sq_add4_le _ _ _ _).trans (by linarith)
  have hcard : (Q.card : ℝ) = (k : ℝ) ^ 2 := by
    dsimp [Q]
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : (c.1 - 1 + 1 - (c.1 - k)).toNat = k.toNat := by omega
    have h2 : (c.2 - 1 + 1 - (c.2 - k)).toNat = k.toNat := by omega
    rw [h1, h2]
    have h3 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : (k.toNat : ℤ) = k := by omega
      exact_mod_cast this
    push_cast; rw [h3]; ring
  have hQ_sub : Q ⊆ discBox c k := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_Icc] at h1 h2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1.1, by omega⟩,
      Finset.mem_Icc.mpr ⟨h2.1, by omega⟩⟩
  rw [hwc]
  have hcs : (∑ p ∈ Q, discDx (discDy v) p) ^ 2 ≤
      (Q.card : ℝ) * ∑ p ∈ Q, discDx (discDy v) p ^ 2 := by
    have hnn : 0 ≤ ∑ p ∈ Q, ∑ q ∈ Q, (discDx (discDy v) p - discDx (discDy v) q) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ p ∈ Q, ∑ q ∈ Q, (discDx (discDy v) p - discDx (discDy v) q) ^ 2 =
        2 * ((Q.card : ℝ) * ∑ p ∈ Q, discDx (discDy v) p ^ 2 -
          (∑ p ∈ Q, discDx (discDy v) p) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    linarith
  calc (∑ p ∈ Q, discDx (discDy v) p) ^ 2
      ≤ (k : ℝ) ^ 2 * ∑ p ∈ Q, discDx (discDy v) p ^ 2 := by rwa [hcard] at hcs
    _ ≤ (k : ℝ) ^ 2 * ∑ p ∈ Q, 4 * (discDx (discDy w) p ^ 2 +
          (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 + (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 +
          (1 / (k : ℝ) ^ 4) * w p ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (sq_nonneg _)
    _ = 4 * (k : ℝ) ^ 2 * ∑ p ∈ Q, (discDx (discDy w) p ^ 2 +
          (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 + (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 +
          (1 / (k : ℝ) ^ 4) * w p ^ 2) := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (k : ℝ) ^ 2 * ∑ p ∈ discBox c k, (discDx (discDy w) p ^ 2 +
          (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 + (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 +
          (1 / (k : ℝ) ^ 4) * w p ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity) (by positivity)

private lemma card_discBox (c : ℤ × ℤ) {R : ℤ} (hR : 0 ≤ R) :
    ((discBox c R).card : ℝ) = (2 * (R : ℝ) + 1) ^ 2 := by
  unfold discBox
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (c.1 + R + 1 - (c.1 - R)).toNat = (2 * R + 1).toNat := by omega
  have h2 : (c.2 + R + 1 - (c.2 - R)).toNat = (2 * R + 1).toNat := by omega
  rw [h1, h2]
  have h3 : (((2 * R + 1).toNat : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
    have : ((2 * R + 1).toNat : ℤ) = 2 * R + 1 := by omega
    exact_mod_cast this
  push_cast; rw [h3]; ring

private lemma discLap_discDx (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap (discDx u) p = discLap u (p.1 + 1, p.2) - discLap u p := by
  simp only [discLap_eq, discDx]
  have h1 : p.1 + 1 - 1 = p.1 := by omega
  have h2 : p.1 - 1 + 1 = p.1 := by omega
  rw [h1, h2]; ring

private lemma discLap_discDy (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLap (discDy u) p = discLap u (p.1, p.2 + 1) - discLap u p := by
  simp only [discLap_eq, discDy]
  have h1 : p.2 + 1 - 1 = p.2 := by omega
  have h2 : p.2 - 1 + 1 = p.2 := by omega
  rw [h1, h2]; ring

/-- **Universal discrete interior `x`-gradient estimate**: if `u` is discrete harmonic on
`discBox c R` (`R ≥ 1`) with `|u| ≤ M` on `discBox c R`, then
`|discDx u c| ≤ 15000 * M / R`. -/
public theorem abs_discDx_le_of_discLap_zero {c : ℤ × ℤ} {R : ℤ} (hR : 1 ≤ R)
    {u : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ p ∈ discBox c R, |u p| ≤ M)
    (hharm : ∀ p ∈ discBox c R, discLap u p = 0) :
    |discDx u c| ≤ 15000 * M / (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < R)
  by_cases hR18 : R < 18
  · have hc0 : c ∈ discBox c R := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hc1 : (c.1 + 1, c.2) ∈ discBox c R := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have htri : |discDx u c| ≤ 2 * M := by
      calc |u (c.1 + 1, c.2) - u c| ≤ |u (c.1 + 1, c.2)| + |u c| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbd _ hc1) (hbd _ hc0)
        _ = 2 * M := by ring
    have hRr : (R : ℝ) ≤ 18 := by exact_mod_cast hR18.le
    rw [le_div_iff₀ hR_pos]; nlinarith
  · push Not at hR18
    set k : ℤ := R / 18
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k)
    have h16k : 16 * k ≤ R := by dsimp [k]; omega
    have hE0 : ∑ p ∈ discBox c (16 * k), u p ^ 2 ≤ (33 * (k : ℝ)) ^ 2 * M ^ 2 := by
      have hcard := card_discBox c (R := 16 * k) (by omega)
      have h1 : ∑ p ∈ discBox c (16 * k), u p ^ 2 ≤ ∑ _p ∈ discBox c (16 * k), M ^ 2 :=
        Finset.sum_le_sum fun p hp ↦ by
          have := hbd p (discBox_mono h16k hp)
          calc u p ^ 2 = |u p| ^ 2 := (sq_abs _).symm
            _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at h1
      have h33 : 2 * ((16 * k : ℤ) : ℝ) + 1 ≤ 33 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      have hsq : (2 * ((16 * k : ℤ) : ℝ) + 1) ^ 2 ≤ (33 * (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by push_cast; linarith) h33 2
      exact h1.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg M))
    have hE1 : ∑ p ∈ discBox c (8 * k), discDx u p ^ 2 ≤ 550 * M ^ 2 := by
      have hc1 := discCaccioppoli (c := c) (k := 8 * k) (by omega) (u := u)
        (fun p hp ↦ hharm p (discBox_mono (by omega) hp))
      have hle : ∑ p ∈ discBox c (8 * k), discDx u p ^ 2 ≤
          ∑ p ∈ discBox c (8 * k), (discDx u p ^ 2 + discDy u p ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ le_add_of_nonneg_right (sq_nonneg _)
      have h2k : 2 * (8 * k) = 16 * k := by omega
      rw [h2k] at hc1
      have hcalc : (32 / ((8 * k : ℤ) : ℝ) ^ 2) * ((33 * (k : ℝ)) ^ 2 * M ^ 2) =
          (544.5 : ℝ) * M ^ 2 := by push_cast; field_simp; ring
      have hstep := hle.trans (hc1.trans (mul_le_mul_of_nonneg_left hE0 (by positivity)))
      rw [hcalc] at hstep
      linarith [sq_nonneg M]
    set w := discDx u
    have hw_harm : ∀ p ∈ discBox c (8 * k), discLap w p = 0 := by
      intro p hp
      rw [discLap_discDx]
      have hp1 : (p.1 + 1, p.2) ∈ discBox c R := by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_Icc] at h1 h2
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [hharm _ hp1, hharm p (discBox_mono (by omega) hp), sub_self]
    have hE2 : ∑ p ∈ discBox c (4 * k), (discDx w p ^ 2 + discDy w p ^ 2) ≤
        1100 * M ^ 2 / (k : ℝ) ^ 2 := by
      have hc2 := discCaccioppoli (c := c) (k := 4 * k) (by omega) (u := w)
        (fun p hp ↦ hw_harm p (by rwa [show 2 * (4 * k) = 8 * k by omega] at hp))
      rw [show 2 * (4 * k) = 8 * k by omega] at hc2
      have hstep := hc2.trans (mul_le_mul_of_nonneg_left hE1 (by positivity))
      have hcalc : (32 / ((4 * k : ℤ) : ℝ) ^ 2) * (550 * M ^ 2) =
          1100 * M ^ 2 / (k : ℝ) ^ 2 := by push_cast; field_simp; ring
      rwa [hcalc] at hstep
    have hdw_harm : ∀ p ∈ discBox c (2 * k), discLap (discDy w) p = 0 := by
      intro p hp
      rw [discLap_discDy]
      have hp1 : (p.1, p.2 + 1) ∈ discBox c (8 * k) := by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_Icc] at h1 h2
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [hw_harm _ hp1, hw_harm p (discBox_mono (by omega) hp), sub_self]
    have hE3 : ∑ p ∈ discBox c k, discDx (discDy w) p ^ 2 ≤
        35200 * M ^ 2 / (k : ℝ) ^ 4 := by
      have hc3 := discCaccioppoli (c := c) (k := k) hk (u := discDy w) hdw_harm
      have hle : ∑ p ∈ discBox c k, discDx (discDy w) p ^ 2 ≤
          ∑ p ∈ discBox c k, (discDx (discDy w) p ^ 2 + discDy (discDy w) p ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ le_add_of_nonneg_right (sq_nonneg _)
      have hdy2 : ∑ p ∈ discBox c (2 * k), discDy w p ^ 2 ≤ 1100 * M ^ 2 / (k : ℝ) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (discBox_mono (by omega))
          (fun _ _ _ ↦ sq_nonneg _)).trans
          ((Finset.sum_le_sum fun p _ ↦ le_add_of_nonneg_left (sq_nonneg (discDx w p))).trans hE2)
      have hstep := hle.trans (hc3.trans (mul_le_mul_of_nonneg_left hdy2 (by positivity)))
      have hcalc : (32 / (k : ℝ) ^ 2) * (1100 * M ^ 2 / (k : ℝ) ^ 2) =
          35200 * M ^ 2 / (k : ℝ) ^ 4 := by field_simp; ring
      rwa [hcalc] at hstep
    have hsob := discSobolev2D (c := c) hk w
    have hsum_split : ∑ p ∈ discBox c k,
        (discDx (discDy w) p ^ 2 + (1 / (k : ℝ) ^ 2) * discDy w p ^ 2 +
          (1 / (k : ℝ) ^ 2) * discDx w p ^ 2 + (1 / (k : ℝ) ^ 4) * w p ^ 2) =
        (∑ p ∈ discBox c k, discDx (discDy w) p ^ 2) +
        (1 / (k : ℝ) ^ 2) * (∑ p ∈ discBox c k, (discDx w p ^ 2 + discDy w p ^ 2)) +
        (1 / (k : ℝ) ^ 4) * (∑ p ∈ discBox c k, w p ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_split] at hsob
    have hsub2 : ∑ p ∈ discBox c k, (discDx w p ^ 2 + discDy w p ^ 2) ≤
        1100 * M ^ 2 / (k : ℝ) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (discBox_mono (by omega))
        (fun _ _ _ ↦ by positivity)).trans hE2
    have hsub1 : ∑ p ∈ discBox c k, w p ^ 2 ≤ 550 * M ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (discBox_mono (by omega))
        (fun _ _ _ ↦ sq_nonneg _)).trans hE1
    have hwc_sq : w c ^ 2 ≤ (400 * M / (k : ℝ)) ^ 2 := by
      have hbound : 4 * (k : ℝ) ^ 2 *
          ((∑ p ∈ discBox c k, discDx (discDy w) p ^ 2) +
           (1 / (k : ℝ) ^ 2) * (∑ p ∈ discBox c k, (discDx w p ^ 2 + discDy w p ^ 2)) +
           (1 / (k : ℝ) ^ 4) * (∑ p ∈ discBox c k, w p ^ 2)) ≤
          4 * (k : ℝ) ^ 2 * (35200 * M ^ 2 / (k : ℝ) ^ 4 +
            (1 / (k : ℝ) ^ 2) * (1100 * M ^ 2 / (k : ℝ) ^ 2) +
            (1 / (k : ℝ) ^ 4) * (550 * M ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine add_le_add (add_le_add hE3
          (mul_le_mul_of_nonneg_left hsub2 (by positivity)))
          (mul_le_mul_of_nonneg_left hsub1 (by positivity))
      have hsimp : 4 * (k : ℝ) ^ 2 * (35200 * M ^ 2 / (k : ℝ) ^ 4 +
            (1 / (k : ℝ) ^ 2) * (1100 * M ^ 2 / (k : ℝ) ^ 2) +
            (1 / (k : ℝ) ^ 4) * (550 * M ^ 2)) = 147400 * M ^ 2 / (k : ℝ) ^ 2 := by
        field_simp; ring
      have h160 : 147400 * M ^ 2 / (k : ℝ) ^ 2 ≤ (400 * M / (k : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M]) (sq_nonneg _)
      exact (hsob.trans hbound).trans (by rw [hsimp]; exact h160)
    have hwc_abs : |w c| ≤ 400 * M / (k : ℝ) := by
      have h1 : |w c| ^ 2 ≤ (400 * M / (k : ℝ)) ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (w c), show (0 : ℝ) ≤ 400 * M / (k : ℝ) by positivity]
    have hRk : (R : ℝ) ≤ 36 * (k : ℝ) := by
      have : R ≤ 36 * k := by dsimp [k]; omega
      exact_mod_cast this
    calc |w c| ≤ 400 * M / (k : ℝ) := hwc_abs
      _ = 14400 * M / (36 * (k : ℝ)) := by field_simp; ring
      _ ≤ 14400 * M / (R : ℝ) := div_le_div_of_nonneg_left (by positivity) hR_pos hRk
      _ ≤ 15000 * M / (R : ℝ) := div_le_div_of_nonneg_right (by linarith) hR_pos.le

/-- **Universal discrete interior `y`-gradient estimate** (by coordinate swap symmetry). -/
public theorem abs_discDy_le_of_discLap_zero {c : ℤ × ℤ} {R : ℤ} (hR : 1 ≤ R)
    {u : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ p ∈ discBox c R, |u p| ≤ M)
    (hharm : ∀ p ∈ discBox c R, discLap u p = 0) :
    |discDy u c| ≤ 15000 * M / (R : ℝ) := by
  let v : ℤ × ℤ → ℝ := fun p ↦ u p.swap
  have hv_box : ∀ p ∈ discBox c.swap R, p.swap ∈ discBox c R := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨h2, h1⟩
  have hv_lap : ∀ p ∈ discBox c.swap R, discLap v p = 0 := fun p hp ↦ by
    have h1 : discLap v p = discLap u p.swap := by
      simp only [discLap_eq, v, Prod.swap]; ring
    rw [h1]; exact hharm _ (hv_box p hp)
  have hdx := abs_discDx_le_of_discLap_zero (c := c.swap) hR hM
    (fun p hp ↦ hbd _ (hv_box p hp)) hv_lap
  simpa [discDx, discDy, v] using hdx

/-! ### Section 5: Even Reflection at Flat Neumann Edges and Local Splitting -/

private lemma mem_discBox_iff {c p : ℤ × ℤ} {R : ℤ} :
    p ∈ discBox c R ↔
      c.1 - R ≤ p.1 ∧ p.1 ≤ c.1 + R ∧ c.2 - R ≤ p.2 ∧ p.2 ≤ c.2 + R := by
  simp only [discBox, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma mem_discBox_step {c p q : ℤ × ℤ} {R : ℤ} (hp : p ∈ discBox c (R - 1))
    (hx : p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1) (hy : p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1) :
    q ∈ discBox c R := by
  rcases mem_discBox_iff.mp hp with ⟨hx1, hx2, hy1, hy2⟩
  exact mem_discBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩

private lemma mem_image_swap {Ω : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ Ω.image Prod.swap ↔ p.swap ∈ Ω := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ by simpa using hq,
    fun h ↦ ⟨p.swap, h, Prod.swap_swap p⟩⟩

private lemma swap_mem_discBox {c p : ℤ × ℤ} {R : ℤ} (hp : p ∈ discBox c.swap R) :
    p.swap ∈ discBox c R := by
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact Finset.mem_product.mpr ⟨h2, h1⟩

/-- Even reflection gradient estimate on a right half-box `{p.1 ≥ x₀}` with Neumann boundary
along the vertical line `p.1 = x₀` (obstacle on `p.1 = x₀ - 1`). -/
public theorem abs_discGrad_le_of_discLapNeu_halfRight {Ω : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ} {x₀ R : ℤ} (hR : 2 ≤ R) (hcx : x₀ ≤ c.1)
    {u : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΩ_left : ∀ j, c.2 - R ≤ j → j ≤ c.2 + R → (x₀ - 1, j) ∈ Ω)
    (hΩ_right : ∀ p ∈ discBox c R, x₀ ≤ p.1 → p ∉ Ω)
    (hbd : ∀ p ∈ discBox c R, x₀ ≤ p.1 → |u p| ≤ M)
    (hharm : ∀ p ∈ discBox c R, x₀ ≤ p.1 → discLapNeu Ω u p = 0) :
    |discDx u c| ≤ 30000 * M / (R : ℝ) ∧ |discDy u c| ≤ 30000 * M / (R : ℝ) := by
  let refl : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * x₀ - 1 - p.1, p.2)
  let v : ℤ × ℤ → ℝ := fun p ↦ if x₀ ≤ p.1 then u p else u (refl p)
  have hv_refl : ∀ p : ℤ × ℤ, v (refl p) = v p := fun p ↦ by
    dsimp [v, refl]
    have heq : 2 * x₀ - 1 - (2 * x₀ - 1 - p.1) = p.1 := by omega
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · congr 1; exact Prod.ext heq rfl
    · omega
  have hv_in : ∀ p ∈ discBox c (R - 1),
      (if x₀ ≤ p.1 then p else refl p) ∈ discBox c (R - 1) ∧
      x₀ ≤ (if x₀ ≤ p.1 then p else refl p).1 := by
    intro p hp
    rcases mem_discBox_iff.mp hp with ⟨hx1, hx2, hy1, hy2⟩
    split_ifs with h
    · exact ⟨hp, h⟩
    · exact ⟨mem_discBox_iff.mpr ⟨by dsimp [refl]; omega, by dsimp [refl]; omega, hy1, hy2⟩,
        by dsimp [refl]; omega⟩
  have hsub : discBox c (R - 1) ⊆ discBox c R := discBox_mono (by omega)
  have hv_bd : ∀ p ∈ discBox c (R - 1), |v p| ≤ M := fun p hp ↦ by
    have hin := hv_in p hp
    dsimp [v]; split_ifs with h
    · exact hbd p (hsub (by simpa [h] using hin.1)) h
    · exact hbd _ (hsub (by simpa [h] using hin.1)) (by simpa [h] using hin.2)
  have hlap_ge : ∀ p ∈ discBox c (R - 1), x₀ ≤ p.1 → discLap v p = 0 := by
    intro p hp hpx
    rcases mem_discBox_iff.mp hp with ⟨hx1, hx2, hy1, hy2⟩
    have hnR : (p.1 + 1, p.2) ∉ Ω :=
      hΩ_right _ (mem_discBox_step hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) (by omega)
    have hnU : (p.1, p.2 + 1) ∉ Ω :=
      hΩ_right _ (mem_discBox_step hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) (by omega)
    have hnD : (p.1, p.2 - 1) ∉ Ω :=
      hΩ_right _ (mem_discBox_step hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) (by omega)
    have hv_p : v p = u p := by simp only [v, hpx, ↓reduceIte]
    have hv_R : v (p.1 + 1, p.2) = u (p.1 + 1, p.2) := by
      simp only [v, show x₀ ≤ p.1 + 1 by omega, ↓reduceIte]
    have hv_U : v (p.1, p.2 + 1) = u (p.1, p.2 + 1) := by simp only [v, hpx, ↓reduceIte]
    have hv_D : v (p.1, p.2 - 1) = u (p.1, p.2 - 1) := by simp only [v, hpx, ↓reduceIte]
    by_cases heq : p.1 = x₀
    · have hmem : (p.1 - 1, p.2) ∈ Ω := by rw [heq]; exact hΩ_left p.2 (by omega) (by omega)
      have hset : nbrsNeu Ω p = {(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} := by
        ext q
        simp only [nbrsNeu, nbrs4, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h | h | h | h, hqΩ⟩
          · exact Or.inl h
          · exact False.elim (hqΩ (h ▸ hmem))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hnR⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hnU⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hnD⟩
      have hne1 : (p.1 + 1, p.2) ∉ ({(p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset (ℤ × ℤ)) := by
        simp [Prod.ext_iff]
      have hne2 : (p.1, p.2 + 1) ∉ ({(p.1, p.2 - 1)} : Finset (ℤ × ℤ)) := by
        simp [Prod.ext_iff]; omega
      have hneu : discLapNeu Ω u p =
          u (p.1 + 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) - 3 * u p := by
        unfold discLapNeu; rw [hset, Finset.sum_insert hne1, Finset.sum_insert hne2,
          Finset.sum_singleton]; ring
      have hv_L : v (p.1 - 1, p.2) = u p := by
        dsimp [v, refl]; simp only [show ¬x₀ ≤ p.1 - 1 by omega, ↓reduceIte]
        congr 1; exact Prod.ext (by omega) rfl
      rw [discLap_eq, hv_R, hv_L, hv_U, hv_D, hv_p]
      linarith [hharm p (hsub hp) hpx, hneu]
    · have hgt : x₀ ≤ p.1 - 1 := by omega
      have hnL : (p.1 - 1, p.2) ∉ Ω :=
        hΩ_right _ (mem_discBox_step hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) hgt
      have hset : nbrsNeu Ω p = nbrs4 p := by
        ext q; simp only [nbrsNeu, Finset.mem_filter, and_iff_left_iff_imp, nbrs4,
          Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl) <;> assumption
      have hv_L : v (p.1 - 1, p.2) = u (p.1 - 1, p.2) := by simp only [v, hgt, ↓reduceIte]
      have hneu : discLapNeu Ω u p = discLap u p := by unfold discLapNeu discLap; rw [hset]
      rw [discLap_eq, hv_R, hv_L, hv_U, hv_D, hv_p, ← discLap_eq, ← hneu]
      exact hharm p (hsub hp) hpx
  have hv_harm : ∀ p ∈ discBox c (R - 1), discLap v p = 0 := by
    intro p hp
    by_cases hpx : x₀ ≤ p.1
    · exact hlap_ge p hp hpx
    · have hin := hv_in p hp
      have hlap_eq : discLap v p = discLap v (refl p) := by
        rw [discLap_eq, discLap_eq, hv_refl p]
        have h1 : v (p.1 + 1, p.2) = v ((refl p).1 - 1, (refl p).2) := by
          rw [← hv_refl (p.1 + 1, p.2)]; congr 1; dsimp [refl]; exact Prod.ext (by omega) rfl
        have h2 : v (p.1 - 1, p.2) = v ((refl p).1 + 1, (refl p).2) := by
          rw [← hv_refl (p.1 - 1, p.2)]; congr 1; dsimp [refl]; exact Prod.ext (by omega) rfl
        have h3 : v (p.1, p.2 + 1) = v ((refl p).1, (refl p).2 + 1) :=
          (hv_refl (p.1, p.2 + 1)).symm
        have h4 : v (p.1, p.2 - 1) = v ((refl p).1, (refl p).2 - 1) :=
          (hv_refl (p.1, p.2 - 1)).symm
        rw [h1, h2, h3, h4]; ring
      rw [hlap_eq]
      exact hlap_ge (refl p) (by simpa [hpx] using hin.1) (by simpa [hpx] using hin.2)
  have hdx_v := abs_discDx_le_of_discLap_zero (by omega) hM hv_bd hv_harm
  have hdy_v := abs_discDy_le_of_discLap_zero (by omega) hM hv_bd hv_harm
  have hdx_eq : discDx v c = discDx u c := by
    dsimp [discDx, v]; simp only [show x₀ ≤ c.1 + 1 by omega, hcx, ↓reduceIte]
  have hdy_eq : discDy v c = discDy u c := by
    dsimp [discDy, v]; simp only [hcx, ↓reduceIte]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < R)
  have hR1 : (0 : ℝ) < (R - 1 : ℤ) := by exact_mod_cast (by omega : (0 : ℤ) < R - 1)
  have hratio : 15000 * M / ((R - 1 : ℤ) : ℝ) ≤ 30000 * M / (R : ℝ) := by
    rw [div_le_div_iff₀ hR1 hR_pos]
    have h2 : (R : ℝ) ≤ 2 * (R - 1 : ℤ) := by exact_mod_cast (by omega : R ≤ 2 * (R - 1))
    nlinarith
  rw [hdx_eq] at hdx_v; rw [hdy_eq] at hdy_v
  exact ⟨hdx_v.trans hratio, hdy_v.trans hratio⟩

/-- Even reflection gradient estimate on a left half-box `{p.1 ≤ x₀}` with Neumann boundary
along `p.1 = x₀` (obstacle on `p.1 = x₀ + 1`), bounding `|u (c.1 - 1, c.2) - u c|` and
`|discDy u c|`. -/
public theorem abs_discGrad_le_of_discLapNeu_halfLeft {Ω : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ} {x₀ R : ℤ} (hR : 2 ≤ R) (hcx : c.1 ≤ x₀)
    {u : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΩ_right : ∀ j, c.2 - R ≤ j → j ≤ c.2 + R → (x₀ + 1, j) ∈ Ω)
    (hΩ_left : ∀ p ∈ discBox c R, p.1 ≤ x₀ → p ∉ Ω)
    (hbd : ∀ p ∈ discBox c R, p.1 ≤ x₀ → |u p| ≤ M)
    (hharm : ∀ p ∈ discBox c R, p.1 ≤ x₀ → discLapNeu Ω u p = 0) :
    |u (c.1 - 1, c.2) - u c| ≤ 30000 * M / (R : ℝ) ∧
    |discDy u c| ≤ 30000 * M / (R : ℝ) := by
  let flip : ℤ × ℤ → ℤ × ℤ := fun p ↦ (-p.1, p.2)
  let Ω' : Finset (ℤ × ℤ) := Ω.image flip
  let u' : ℤ × ℤ → ℝ := fun p ↦ u (flip p)
  have hflip_invol : ∀ p : ℤ × ℤ, flip (flip p) = p :=
    fun p ↦ Prod.ext (by dsimp [flip]; omega) rfl
  have hmem_Ω' : ∀ p : ℤ × ℤ, p ∈ Ω' ↔ flip p ∈ Ω := fun p ↦ by
    dsimp [Ω']; rw [Finset.mem_image]
    exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ by rwa [hflip_invol],
      fun h ↦ ⟨flip p, h, hflip_invol p⟩⟩
  have hbox_flip : ∀ p ∈ discBox (flip c) R, flip p ∈ discBox c R := fun p hp ↦ by
    rcases mem_discBox_iff.mp hp with ⟨hx1, hx2, hy1, hy2⟩
    exact mem_discBox_iff.mpr
      ⟨by dsimp [flip] at *; omega, by dsimp [flip] at *; omega, hy1, hy2⟩
  have hlap_eq : ∀ p : ℤ × ℤ, discLapNeu Ω' u' p = discLapNeu Ω u (flip p) := by
    intro p; unfold discLapNeu
    refine Finset.sum_bij (fun q _ ↦ flip q) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq4, hqΩ'⟩
      refine Finset.mem_filter.mpr ⟨mem_nbrs4_iff.mpr ?_, fun h ↦ hqΩ' ((hmem_Ω' q).mpr h)⟩
      rcases mem_nbrs4_iff.mp hq4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨?_, h2⟩; dsimp [flip]
        rw [show -p.1 - -q.1 = -(p.1 - q.1) by omega, abs_neg]; exact h1
      · right; exact ⟨by dsimp [flip]; omega, h2⟩
    · intro a _ b _ h; simpa [hflip_invol] using congr_arg flip h
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq4, hqΩ⟩
      refine ⟨flip q, Finset.mem_filter.mpr ⟨mem_nbrs4_iff.mpr ?_,
        fun h ↦ hqΩ (by rwa [hmem_Ω', hflip_invol] at h)⟩, hflip_invol q⟩
      rcases mem_nbrs4_iff.mp hq4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨?_, h2⟩; dsimp [flip] at h1 ⊢
        rw [show p.1 - -q.1 = -(-p.1 - q.1) by omega, abs_neg]; exact h1
      · right; exact ⟨by dsimp [flip] at h1 ⊢; omega, h2⟩
  have hres := abs_discGrad_le_of_discLapNeu_halfRight (Ω := Ω') (c := flip c) (x₀ := -x₀) hR
    (by dsimp [flip]; omega) hM
    (fun j hj1 hj2 ↦ (hmem_Ω' _).mpr (by
      rw [show flip (-x₀ - 1, j) = (x₀ + 1, j) from Prod.ext (by dsimp [flip]; omega) rfl]
      exact hΩ_right j hj1 hj2))
    (fun p hp _ h ↦
      hΩ_left (flip p) (hbox_flip p hp) (by dsimp [flip]; omega) ((hmem_Ω' p).mp h))
    (fun p hp _ ↦ hbd (flip p) (hbox_flip p hp) (by dsimp [flip]; omega))
    (fun p hp _ ↦ by
      rw [hlap_eq]; exact hharm (flip p) (hbox_flip p hp) (by dsimp [flip]; omega))
  have h1 : discDx u' (flip c) = u (c.1 - 1, c.2) - u c := by
    dsimp [discDx, u', flip]; congr 1 <;> congr 1 <;> exact Prod.ext (by omega) rfl
  have h2 : discDy u' (flip c) = discDy u c := by
    dsimp [discDy, u', flip]; congr 1 <;> congr 1 <;> exact Prod.ext (by omega) rfl
  rwa [h1, h2] at hres

private lemma discLapNeu_swap (Ω : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    discLapNeu (Ω.image Prod.swap) (fun q ↦ u q.swap) p = discLapNeu Ω u p.swap := by
  unfold discLapNeu
  refine Finset.sum_bij (fun q _ ↦ q.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
    (fun _ _ ↦ rfl)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq4, hqΩ'⟩
    refine Finset.mem_filter.mpr ⟨mem_nbrs4_iff.mpr ?_, fun h ↦ hqΩ' (mem_image_swap.mpr h)⟩
    rcases mem_nbrs4_iff.mp hq4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq4, hqΩ⟩
    refine ⟨q.swap, Finset.mem_filter.mpr ⟨mem_nbrs4_iff.mpr ?_,
      fun h ↦ hqΩ (by rwa [mem_image_swap, Prod.swap_swap] at h)⟩, Prod.swap_swap q⟩
    rcases mem_nbrs4_iff.mp hq4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

/-- Even reflection gradient estimate on an upper half-box `{p.2 ≥ y₀}` with Neumann boundary
along `p.2 = y₀` (obstacle on `p.2 = y₀ - 1`). -/
public theorem abs_discGrad_le_of_discLapNeu_halfUp {Ω : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ} {y₀ R : ℤ} (hR : 2 ≤ R) (hcy : y₀ ≤ c.2)
    {u : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΩ_bot : ∀ i, c.1 - R ≤ i → i ≤ c.1 + R → (i, y₀ - 1) ∈ Ω)
    (hΩ_top : ∀ p ∈ discBox c R, y₀ ≤ p.2 → p ∉ Ω)
    (hbd : ∀ p ∈ discBox c R, y₀ ≤ p.2 → |u p| ≤ M)
    (hharm : ∀ p ∈ discBox c R, y₀ ≤ p.2 → discLapNeu Ω u p = 0) :
    |discDx u c| ≤ 30000 * M / (R : ℝ) ∧ |discDy u c| ≤ 30000 * M / (R : ℝ) := by
  have hres := abs_discGrad_le_of_discLapNeu_halfRight (Ω := Ω.image Prod.swap)
    (c := c.swap) (x₀ := y₀) hR hcy hM (u := fun q ↦ u q.swap)
    (fun i hi1 hi2 ↦ mem_image_swap.mpr (hΩ_bot i hi1 hi2))
    (fun p hp hpx h ↦ hΩ_top p.swap (swap_mem_discBox hp) hpx (mem_image_swap.mp h))
    (fun p hp hpx ↦ hbd p.swap (swap_mem_discBox hp) hpx)
    (fun p hp hpx ↦ by rw [discLapNeu_swap]; exact hharm p.swap (swap_mem_discBox hp) hpx)
  exact ⟨by simpa [discDx, discDy] using hres.2, by simpa [discDx, discDy] using hres.1⟩

/-- Even reflection gradient estimate on a lower half-box `{p.2 ≤ y₀}` with Neumann boundary
along `p.2 = y₀` (obstacle on `p.2 = y₀ + 1`). -/
public theorem abs_discGrad_le_of_discLapNeu_halfDown {Ω : Finset (ℤ × ℤ)}
    {c : ℤ × ℤ} {y₀ R : ℤ} (hR : 2 ≤ R) (hcy : c.2 ≤ y₀)
    {u : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΩ_top : ∀ i, c.1 - R ≤ i → i ≤ c.1 + R → (i, y₀ + 1) ∈ Ω)
    (hΩ_bot : ∀ p ∈ discBox c R, p.2 ≤ y₀ → p ∉ Ω)
    (hbd : ∀ p ∈ discBox c R, p.2 ≤ y₀ → |u p| ≤ M)
    (hharm : ∀ p ∈ discBox c R, p.2 ≤ y₀ → discLapNeu Ω u p = 0) :
    |discDx u c| ≤ 30000 * M / (R : ℝ) ∧
    |u (c.1, c.2 - 1) - u c| ≤ 30000 * M / (R : ℝ) := by
  have hres := abs_discGrad_le_of_discLapNeu_halfLeft (Ω := Ω.image Prod.swap)
    (c := c.swap) (x₀ := y₀) hR hcy hM (u := fun q ↦ u q.swap)
    (fun i hi1 hi2 ↦ mem_image_swap.mpr (hΩ_top i hi1 hi2))
    (fun p hp hpx h ↦ hΩ_bot p.swap (swap_mem_discBox hp) hpx (mem_image_swap.mp h))
    (fun p hp hpx ↦ hbd p.swap (swap_mem_discBox hp) hpx)
    (fun p hp hpx ↦ by rw [discLapNeu_swap]; exact hharm p.swap (swap_mem_discBox hp) hpx)
  exact ⟨by simpa [discDx, discDy] using hres.2, by simpa using hres.1⟩

/-- **Inhomogeneous local gradient estimate**: if `|u| ≤ M` and `|discLap u| ≤ D` on
`discBox c R` (`R ≥ 2`), then `|discDx u c|, |discDy u c| ≤ 30000 * M / R + 16000 * D * R^2`. -/
public theorem abs_discGrad_le_of_discLap_bound {c : ℤ × ℤ} {R : ℤ} (hR : 2 ≤ R)
    {u : ℤ × ℤ → ℝ} {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbd : ∀ p ∈ discBox c R, |u p| ≤ M)
    (hlap : ∀ p ∈ discBox c R, |discLap u p| ≤ D) :
    |discDx u c| ≤ 30000 * M / (R : ℝ) + 16000 * D * (R : ℝ) ^ 2 ∧
    |discDy u c| ≤ 30000 * M / (R : ℝ) + 16000 * D * (R : ℝ) ^ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < R)
  have hR1 : (0 : ℝ) < (R - 1 : ℤ) := by exact_mod_cast (by omega : (0 : ℤ) < R - 1)
  have hsub : discBox c (R - 1) ⊆ discBox c R := discBox_mono (by omega)
  obtain ⟨u₂, hu₂_out, hu₂_lap⟩ :=
    exists_discLap_dirichlet (discBox c (R - 1)) (discLap u) (fun _ ↦ 0)
  let bar : ℤ × ℤ → ℝ := fun p ↦
    (D / 4) * (2 * (R : ℝ) ^ 2 - (((p.1 - c.1 : ℤ) : ℝ) ^ 2 + ((p.2 - c.2 : ℤ) : ℝ) ^ 2))
  have hbar_lap : ∀ p, discLap bar p = -D := fun p ↦ by
    have heq : bar = fun q ↦ (D / 4) * (2 * (R : ℝ) ^ 2) +
        (-(D / 4)) * (((q.1 - c.1 : ℤ) : ℝ) ^ 2 + ((q.2 - c.2 : ℤ) : ℝ) ^ 2) := by
      ext q; dsimp [bar]; ring
    rw [heq, discLap_add, discLap_const, discLap_smul, discLap_quad]; ring
  have hbar_nn : ∀ p ∈ discBox c R, 0 ≤ bar p := fun p hp ↦ by
    rcases mem_discBox_iff.mp hp with ⟨hx1, hx2, hy1, hy2⟩
    have hx : |((p.1 - c.1 : ℤ) : ℝ)| ≤ (R : ℝ) := by
      exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
    have hy : |((p.2 - c.2 : ℤ) : ℝ)| ≤ (R : ℝ) := by
      exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
    have hx2' : ((p.1 - c.1 : ℤ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2' : ((p.2 - c.2 : ℤ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    dsimp [bar]; nlinarith
  have hbar_le : ∀ p, bar p ≤ (D / 2) * (R : ℝ) ^ 2 := fun p ↦ by
    dsimp [bar]
    nlinarith [sq_nonneg ((p.1 - c.1 : ℤ) : ℝ), sq_nonneg ((p.2 - c.2 : ℤ) : ℝ)]
  let bar' : ℤ × ℤ → ℝ := fun q ↦ if q ∈ discBox c R then bar q else 0
  have hbar'_lap : ∀ q ∈ discBox c (R - 1), discLap bar' q = -D := fun q hq ↦ by
    have hR' : (q.1 + 1, q.2) ∈ discBox c R :=
      mem_discBox_step hq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hL' : (q.1 - 1, q.2) ∈ discBox c R :=
      mem_discBox_step hq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hU' : (q.1, q.2 + 1) ∈ discBox c R :=
      mem_discBox_step hq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hD' : (q.1, q.2 - 1) ∈ discBox c R :=
      mem_discBox_step hq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have heq : discLap bar' q = discLap bar q := by
      rw [discLap_eq, discLap_eq]; simp only [bar', hR', hL', hU', hD', hsub hq, ↓reduceIte]
    rw [heq, hbar_lap]
  have hbar'_nn : ∀ q, 0 ≤ bar' q := fun q ↦ by
    dsimp [bar']; split_ifs with hq
    · exact hbar_nn q hq
    · exact le_rfl
  have hu₂_abs : ∀ p ∈ discBox c R, |u₂ p| ≤ (D / 2) * (R : ℝ) ^ 2 := fun p hp ↦ by
    by_cases hp1 : p ∈ discBox c (R - 1)
    · have hup : u₂ p ≤ bar' p := discLap_le_of_ge (V := discBox c (R - 1))
        (fun q hq ↦ by
          rw [hbar'_lap q hq, hu₂_lap q hq]; exact (abs_le.mp (hlap q (hsub hq))).1)
        (fun q hq ↦ by rw [hu₂_out q hq]; exact hbar'_nn q) p hp1
      have hlo : -u₂ p ≤ bar' p := discLap_le_of_ge (V := discBox c (R - 1))
        (u := fun x ↦ -u₂ x)
        (fun q hq ↦ by
          have hneg : discLap (fun x ↦ -u₂ x) q = -discLap u₂ q := by
            simpa using discLap_smul (-1) u₂ q
          rw [hbar'_lap q hq, hneg, hu₂_lap q hq]; linarith [(abs_le.mp (hlap q (hsub hq))).2])
        (fun q hq ↦ by rw [hu₂_out q hq, neg_zero]; exact hbar'_nn q) p hp1
      have hbp : bar' p ≤ (D / 2) * (R : ℝ) ^ 2 := by
        simp only [bar', hp, ↓reduceIte]; exact hbar_le p
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hu₂_out p hp1, abs_zero]; positivity
  let u₁ : ℤ × ℤ → ℝ := fun p ↦ u p - u₂ p
  have hu₁_bd : ∀ p ∈ discBox c (R - 1), |u₁ p| ≤ M + (D / 2) * (R : ℝ) ^ 2 :=
    fun p hp ↦ (abs_sub _ _).trans (add_le_add (hbd p (hsub hp)) (hu₂_abs p (hsub hp)))
  have hu₁_harm : ∀ p ∈ discBox c (R - 1), discLap u₁ p = 0 := fun p hp ↦ by
    dsimp [u₁]; rw [discLap_sub, hu₂_lap p hp, sub_self]
  have hM1 : 0 ≤ M + (D / 2) * (R : ℝ) ^ 2 := by positivity
  have hdx1 := abs_discDx_le_of_discLap_zero (by omega) hM1 hu₁_bd hu₁_harm
  have hdy1 := abs_discDy_le_of_discLap_zero (by omega) hM1 hu₁_bd hu₁_harm
  have hratio : 15000 * (M + (D / 2) * (R : ℝ) ^ 2) / ((R - 1 : ℤ) : ℝ) ≤
      30000 * M / (R : ℝ) + 15000 * D * (R : ℝ) := by
    have h2 : (R : ℝ) ≤ 2 * (R - 1 : ℤ) := by exact_mod_cast (by omega : R ≤ 2 * (R - 1))
    have heq : 30000 * M / (R : ℝ) + 15000 * D * (R : ℝ) =
        (30000 * (M + (D / 2) * (R : ℝ) ^ 2)) / (R : ℝ) := by field_simp; ring
    rw [heq, div_le_div_iff₀ hR1 hR_pos]; nlinarith
  have hc0 : c ∈ discBox c R := mem_discBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hcx : (c.1 + 1, c.2) ∈ discBox c R :=
    mem_discBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hcy : (c.1, c.2 + 1) ∈ discBox c R :=
    mem_discBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hdx2 : |discDx u₂ c| ≤ D * (R : ℝ) ^ 2 :=
    (abs_sub _ _).trans ((add_le_add (hu₂_abs _ hcx) (hu₂_abs _ hc0)).trans (by linarith))
  have hdy2 : |discDy u₂ c| ≤ D * (R : ℝ) ^ 2 :=
    (abs_sub _ _).trans ((add_le_add (hu₂_abs _ hcy) (hu₂_abs _ hc0)).trans (by linarith))
  have hR_le_sq : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
    nlinarith
  have hdx_eq : discDx u c = discDx u₁ c + discDx u₂ c := by dsimp [discDx, u₁]; ring
  have hdy_eq : discDy u c = discDy u₁ c + discDy u₂ c := by dsimp [discDy, u₁]; ring
  exact ⟨by
      rw [hdx_eq]
      exact (abs_add_le _ _).trans ((add_le_add (hdx1.trans hratio) hdx2).trans (by nlinarith)),
    by
      rw [hdy_eq]
      exact (abs_add_le _ _).trans ((add_le_add (hdy1.trans hratio) hdy2).trans (by nlinarith))⟩

end Complex
