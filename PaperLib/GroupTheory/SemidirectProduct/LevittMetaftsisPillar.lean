/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.AbelianTorusRank
public import PaperLib.LinearAlgebra.Matrix.EntryGcd
public import Mathlib.Computability.RE

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.GroupTheory.SemidirectProduct.CompanionDecidability

/-!
# Levitt–Metaftsis Decidability Theorem for Rank-Two Free Abelian Mapping Tori

This module proves the published decidability theorem of G. Levitt and V. Metaftsis
(*Rank of mapping tori and companion matrices*, Enseign. Math. 58 (2012), 189–203, Theorem 1.1)
for recognizing unimodular integer matrices whose free abelian mapping torus
$\mathbb{Z}^n \rtimes_g \mathbb{Z}$ has rank `2`, together with fixed-dimension corollaries and
low-dimension base-case and sharpness theorems, all under standard Lean axioms.
-/

public section

namespace FreeByCyclic

open scoped Matrix PaperLib.Matrix

/-- **Levitt–Metaftsis Decidability Theorem for Rank-Two Free Abelian Mapping Tori**
(G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*, Enseign. Math. 58
(2012), 189–203, Theorem 1.1): given a list-encoded integer matrix `L : List (List ℤ)`, it is
decidable (`ComputablePred`) whether `L` encodes a unimodular matrix `g : GL (Fin n) ℤ` whose
free abelian mapping torus `PaperLib.FreeByCyclic.freeAbelianMappingTorus g`
($\mathbb{Z}^n \rtimes_g \mathbb{Z}$) has rank `2`. -/
theorem levittMetaftsis_computablePred_rank_eq_two :
    ComputablePred fun L : List (List ℤ) ↦
      ∃ (n : ℕ) (g : GL (Fin n) ℤ),
        PaperLib.Matrix.toListList (g : Matrix (Fin n) (Fin n) ℤ) = L ∧
        Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2 :=
  PaperLib.FreeByCyclic.computablePred_rank_eq_two

/-- For every fixed dimension `n`, recognizing `n × n` integer matrices that belong to
`GL (Fin n) ℤ` and yield a rank-`2` free abelian mapping torus is decidable (`ComputablePred`). -/
theorem computablePred_rank_eq_two_fixed (n : ℕ) :
    ComputablePred fun A : Matrix (Fin n) (Fin n) ℤ ↦
      ∃ g : GL (Fin n) ℤ,
        (g : Matrix (Fin n) (Fin n) ℤ) = A ∧
        Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2 := by
  obtain ⟨f, hf, hpf⟩ := ComputablePred.computable_iff.mp levittMetaftsis_computablePred_rank_eq_two
  refine ComputablePred.computable_iff.mpr
    ⟨fun A ↦ f (PaperLib.Matrix.toListList A),
      hf.comp (PaperLib.Matrix.primrec_toListList n n).to_comp, ?_⟩
  funext A
  have hA := congrFun hpf (PaperLib.Matrix.toListList A)
  rw [← hA]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨g, rfl, hr⟩
    exact ⟨n, g, rfl, hr⟩
  · rintro ⟨m, g, hL, hr⟩
    obtain ⟨hm, hheq⟩ := PaperLib.Matrix.toListList_eq_iff_square.mp hL
    subst hm
    exact ⟨g, eq_of_heq hheq, hr⟩

/-- For every fixed dimension `n`, there exists a computable Boolean decision procedure on
`Matrix (Fin n) (Fin n) ℤ` that returns `true` on unimodular matrices `g : GL (Fin n) ℤ`
precisely when `Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2`. -/
theorem exists_computable_decide_rank_eq_two (n : ℕ) :
    ∃ f : Matrix (Fin n) (Fin n) ℤ → Bool,
      Computable f ∧
      ∀ g : GL (Fin n) ℤ,
        f (g : Matrix (Fin n) (Fin n) ℤ) = true ↔
          Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2 := by
  obtain ⟨f, hf, hpf⟩ := ComputablePred.computable_iff.mp (computablePred_rank_eq_two_fixed n)
  refine ⟨f, hf, fun g ↦ ?_⟩
  have hg := congrFun hpf (g : Matrix (Fin n) (Fin n) ℤ)
  rw [← hg]
  constructor
  · rintro ⟨g', hg', hr⟩
    have hgg' : g' = g := Units.ext hg'
    rwa [← hgg']
  · intro hr
    exact ⟨g, rfl, hr⟩

/-- In dimension `0`, the rank-`2` predicate on `Matrix (Fin 0) (Fin 0) ℤ` is unconditionally
decidable (it is identically `False`, since every `0`-dimensional mapping torus has rank `1`). -/
theorem computablePred_rank_eq_two_dim_zero :
    ComputablePred fun A : Matrix (Fin 0) (Fin 0) ℤ ↦
      ∃ g : GL (Fin 0) ℤ,
        (g : Matrix (Fin 0) (Fin 0) ℤ) = A ∧
        Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2 := by
  refine ComputablePred.computable_iff.mpr ⟨fun _ ↦ false, Computable.const false, ?_⟩
  funext A
  refine propext ⟨?_, by simp⟩
  rintro ⟨g, _, hr⟩
  rw [PaperLib.FreeByCyclic.rank_freeAbelianMappingTorus_finZero] at hr
  omega

/-- In dimension `1`, the rank-`2` predicate on `Matrix (Fin 1) (Fin 1) ℤ` is unconditionally
decidable (it coincides with unimodularity, since every `1`-dimensional mapping torus has
rank `2`). -/
theorem computablePred_rank_eq_two_dim_one :
    ComputablePred fun A : Matrix (Fin 1) (Fin 1) ℤ ↦
      ∃ g : GL (Fin 1) ℤ,
        (g : Matrix (Fin 1) (Fin 1) ℤ) = A ∧
        Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2 := by
  refine (PaperLib.Matrix.primrecPred_isUnit_det 1).computablePred.of_eq fun A ↦ ⟨?_, ?_⟩
  · intro hdet
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    exact ⟨g, hg, PaperLib.FreeByCyclic.rank_freeAbelianMappingTorus_finOne g⟩
  · rintro ⟨g, rfl, _⟩
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit

/-- Sharpness in dimension `2`: there exist both unimodular `2 × 2` integer matrices whose
mapping torus has rank `2` and unimodular `2 × 2` integer matrices whose mapping torus does not
have rank `2`. -/
theorem exists_finTwo_rank_eq_two_and_ne_two :
    (∃ g : GL (Fin 2) ℤ, Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) = 2) ∧
    (∃ g : GL (Fin 2) ℤ, Group.rank (PaperLib.FreeByCyclic.freeAbelianMappingTorus g) ≠ 2) :=
  ⟨PaperLib.FreeByCyclic.exists_finTwo_rank_eq_two, 1,
    by simp [PaperLib.FreeByCyclic.rank_freeAbelianMappingTorus_one]⟩

/-- Sharpness of unimodularity: in every positive dimension `n > 0`, the zero matrix does not
belong to `GL (Fin n) ℤ`. -/
theorem not_exists_gl_zero_matrix (n : ℕ) (hn : 0 < n) :
    ¬ ∃ g : GL (Fin n) ℤ, (g : Matrix (Fin n) (Fin n) ℤ) = 0 := by
  rintro ⟨g, hg⟩
  have h1 : (g : Matrix (Fin n) (Fin n) ℤ) * (↑g⁻¹ : Matrix (Fin n) (Fin n) ℤ) = 1 := by simp
  rw [hg, Matrix.zero_mul] at h1
  have h01 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h01

end FreeByCyclic
