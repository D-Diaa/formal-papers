/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete Maximum Principles, Dirichlet Solver, and Divergence Theorem

This module builds on `PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs` to establish the core
potential-theoretic properties of the discrete Laplacian on lattice boxes and periodic strips:

* discrete maximum and minimum principles on boxes `{0, ..., N}^d` for `1 ≤ d`, yielding
  uniqueness of the discrete Dirichlet problem,
* the unique linear Dirichlet solution operator `dirichletSolveBox (d N : ℕ) (hd : 1 ≤ d)`,
* discrete maximum and minimum principles and uniqueness on `2L`-periodic lattice strips
  `{x : Fin d → ℤ | 0 ≤ x k ≤ N}`,
* the discrete divergence theorem (summation by parts) over an arbitrary ring `𝕜` (including
  characteristic `2`) and the normal-flux conservation law for discrete harmonic functions.

## Main definitions

* `PaperLib.DiscreteBox.extendBoxZero`
* `PaperLib.DiscreteBox.dirichletSystemMap`
* `PaperLib.DiscreteBox.dirichletSolveBox`

## Main results

* `PaperLib.DiscreteBox.discreteHarmonic_box_max_on_boundary`
* `PaperLib.DiscreteBox.discreteHarmonic_box_min_on_boundary`
* `PaperLib.DiscreteBox.discreteHarmonic_box_eq_of_eq_on_boundary`
* `PaperLib.DiscreteBox.dirichletSolveBox_boundary`,
  `PaperLib.DiscreteBox.dirichletSolveBox_harmonic`,
  `PaperLib.DiscreteBox.dirichletSolveBox_unique`
* `PaperLib.DiscreteBox.discreteHarmonic_periodicStrip_max_on_boundary`
* `PaperLib.DiscreteBox.discreteHarmonic_periodicStrip_min_on_boundary`
* `PaperLib.DiscreteBox.discreteHarmonic_periodicStrip_eq_of_eq_on_boundary`
* `PaperLib.DiscreteBox.sum_discreteLaplacian_boxInterior`
* `PaperLib.DiscreteBox.sum_edgeDiff_boxNormEdges_eq_zero_of_harmonic`

## References

* Richard J. Duffin, *Discrete potential theory*, Duke Mathematical Journal (1953),
  DOI `10.1215/s0012-7094-53-02023-7`.
* Joseph L. Doob, *Discrete Potential Theory and Boundaries*, Journal of Mathematics and Mechanics
  (1959), DOI `10.1512/iumj.1959.8.58032`.
-/

public section

open scoped BigOperators

namespace PaperLib.DiscreteBox

/-! ### Discrete maximum principle and Dirichlet operator on boxes -/

section BoxMaximumPrinciple

/-- Discrete maximum principle on `boxVerts d N` (`1 ≤ d`): a function discrete harmonic on
`boxInterior d N` attains its maximum on `boxBoundary d N`. -/
theorem discreteHarmonic_box_max_on_boundary {d N : ℕ} (hd : 1 ≤ d)
    {u : (Fin d → ℤ) → ℝ} (hu : ∀ x ∈ boxInterior d N, discreteLaplacian u x = 0) :
    ∀ x ∈ boxVerts d N, ∃ y ∈ boxBoundary d N, u x ≤ u y := by
  classical
  have hne : (boxVerts d N).Nonempty := boxVerts_nonempty d N
  obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image (boxVerts d N) u hne
  let M : ℝ := u xm
  let S : Finset (Fin d → ℤ) := (boxVerts d N).filter fun z ↦ u z = M
  have hSne : S.Nonempty := ⟨xm, Finset.mem_filter.mpr ⟨hxm, rfl⟩⟩
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨x0, hx0S, hx0min⟩ := Finset.exists_min_image S (fun z ↦ z i0) hSne
  have hx0V : x0 ∈ boxVerts d N := (Finset.mem_filter.mp hx0S).1
  have hx0M : u x0 = M := (Finset.mem_filter.mp hx0S).2
  have hx0B : x0 ∈ boxBoundary d N := by
    by_contra hx0nB
    have hx0I : x0 ∈ boxInterior d N := by
      have hmem : x0 ∈ boxBoundary d N ∪ boxInterior d N := by
        rwa [boxBoundary_union_boxInterior d N]
      exact (Finset.mem_union.mp hmem).resolve_left hx0nB
    have hlap : discreteLaplacian u x0 = 0 := hu x0 hx0I
    rw [discreteLaplacian_eq_sum_sub] at hlap
    have hle : ∀ i : Fin d,
        (u (x0 + Pi.single i (1 : ℤ)) - u x0) + (u (x0 - Pi.single i (1 : ℤ)) - u x0) ≤ 0 := by
      intro i
      have h1 : u (x0 + Pi.single i (1 : ℤ)) ≤ M := hmax _ (add_single_mem_boxVerts hx0I i)
      have h2 : u (x0 - Pi.single i (1 : ℤ)) ≤ M := hmax _ (sub_single_mem_boxVerts hx0I i)
      linarith
    have hsum0 : ∑ j : Fin d,
        -((u (x0 + Pi.single j (1 : ℤ)) - u x0) + (u (x0 - Pi.single j (1 : ℤ)) - u x0)) = 0 := by
      rw [Finset.sum_neg_distrib, hlap, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hle j)).mp hsum0 i0
      (Finset.mem_univ i0)
    have h1 : u (x0 + Pi.single i0 (1 : ℤ)) ≤ M := hmax _ (add_single_mem_boxVerts hx0I i0)
    have h2 : u (x0 - Pi.single i0 (1 : ℤ)) ≤ M := hmax _ (sub_single_mem_boxVerts hx0I i0)
    have hsubM : u (x0 - Pi.single i0 (1 : ℤ)) = M := by linarith
    have hsubS : x0 - Pi.single i0 (1 : ℤ) ∈ S :=
      Finset.mem_filter.mpr ⟨sub_single_mem_boxVerts hx0I i0, hsubM⟩
    have hmin := hx0min _ hsubS
    simp at hmin
  intro x hx
  exact ⟨x0, hx0B, (hmax x hx).trans_eq hx0M.symm⟩

/-- Discrete minimum principle on `boxVerts d N` (`1 ≤ d`): a function discrete harmonic on
`boxInterior d N` attains its minimum on `boxBoundary d N`. -/
theorem discreteHarmonic_box_min_on_boundary {d N : ℕ} (hd : 1 ≤ d)
    {u : (Fin d → ℤ) → ℝ} (hu : ∀ x ∈ boxInterior d N, discreteLaplacian u x = 0) :
    ∀ x ∈ boxVerts d N, ∃ y ∈ boxBoundary d N, u y ≤ u x := by
  have hneg : ∀ x ∈ boxInterior d N, discreteLaplacian (-u) x = 0 := fun x hx ↦ by
    rw [discreteLaplacian_neg, hu x hx, neg_zero]
  intro x hx
  obtain ⟨y, hy, hle⟩ := discreteHarmonic_box_max_on_boundary hd hneg x hx
  simp only [Pi.neg_apply, neg_le_neg_iff] at hle
  exact ⟨y, hy, hle⟩

/-- Dirichlet uniqueness on discrete boxes (`1 ≤ d`): two functions harmonic on `boxInterior d N`
that agree on `boxBoundary d N` coincide on all of `boxVerts d N`. -/
theorem discreteHarmonic_box_eq_of_eq_on_boundary {d N : ℕ} (hd : 1 ≤ d)
    {u v : (Fin d → ℤ) → ℝ}
    (hu : ∀ x ∈ boxInterior d N, discreteLaplacian u x = 0)
    (hv : ∀ x ∈ boxInterior d N, discreteLaplacian v x = 0)
    (hb : ∀ x ∈ boxBoundary d N, u x = v x) :
    ∀ x ∈ boxVerts d N, u x = v x := by
  have hdiff : ∀ x ∈ boxInterior d N, discreteLaplacian (u - v) x = 0 := fun x hx ↦ by
    rw [discreteLaplacian_sub, hu x hx, hv x hx, sub_self]
  intro x hx
  obtain ⟨y1, hy1, hmax⟩ := discreteHarmonic_box_max_on_boundary hd hdiff x hx
  obtain ⟨y2, hy2, hmin⟩ := discreteHarmonic_box_min_on_boundary hd hdiff x hx
  simp only [Pi.sub_apply] at hmax hmin
  have h1 : u y1 = v y1 := hb y1 hy1
  have h2 : u y2 = v y2 := hb y2 hy2
  linarith

private lemma witness_dirichlet_nonunique_dim_zero (N : ℕ) :
    (∀ x ∈ boxInterior 0 N, discreteLaplacian (fun _ : Fin 0 → ℤ ↦ (0 : ℝ)) x = 0) ∧
      (∀ x ∈ boxInterior 0 N, discreteLaplacian (fun _ : Fin 0 → ℤ ↦ (1 : ℝ)) x = 0) ∧
      (∀ x ∈ boxBoundary 0 N, (0 : ℝ) = 1) ∧
      ∃ x ∈ boxVerts 0 N, (0 : ℝ) ≠ 1 := by
  refine ⟨fun x _ ↦ discreteLaplacian_const 0 x, fun x _ ↦ discreteLaplacian_const 1 x, ?_, ?_⟩
  · intro x hx
    rw [mem_boxBoundary] at hx
    exact Fin.elim0 hx.2.choose
  · exact ⟨0, mem_boxVerts.mpr fun i ↦ Fin.elim0 i, zero_ne_one⟩

/-- Zero-extension of a function on `boxVerts d N` to `Fin d → ℤ`. -/
@[expose] def extendBoxZero (d N : ℕ) (u : boxVerts d N → ℝ) (x : Fin d → ℤ) : ℝ :=
  if h : x ∈ boxVerts d N then u ⟨x, h⟩ else 0

lemma extendBoxZero_def (d N : ℕ) (u : boxVerts d N → ℝ) (x : Fin d → ℤ) :
    extendBoxZero d N u x = if h : x ∈ boxVerts d N then u ⟨x, h⟩ else 0 :=
  rfl

@[simp]
lemma extendBoxZero_mem {d N : ℕ} (u : boxVerts d N → ℝ) {x : Fin d → ℤ}
    (hx : x ∈ boxVerts d N) : extendBoxZero d N u x = u ⟨x, hx⟩ := by
  simp [extendBoxZero_def, hx]

@[simp]
lemma extendBoxZero_notMem {d N : ℕ} (u : boxVerts d N → ℝ) {x : Fin d → ℤ}
    (hx : x ∉ boxVerts d N) : extendBoxZero d N u x = 0 := by
  simp [extendBoxZero_def, hx]

lemma extendBoxZero_add {d N : ℕ} (u v : boxVerts d N → ℝ) :
    extendBoxZero d N (u + v) = extendBoxZero d N u + extendBoxZero d N v := by
  ext x
  by_cases hx : x ∈ boxVerts d N <;> simp [hx]

lemma extendBoxZero_smul {d N : ℕ} (c : ℝ) (u : boxVerts d N → ℝ) :
    extendBoxZero d N (c • u) = c • extendBoxZero d N u := by
  ext x
  by_cases hx : x ∈ boxVerts d N <;> simp [hx]

/-- The linear boundary-and-Laplacian evaluation map on `boxVerts d N → ℝ`. -/
@[expose] def dirichletSystemMap (d N : ℕ) :
    (boxVerts d N → ℝ) →ₗ[ℝ] (boxBoundary d N → ℝ) × (boxInterior d N → ℝ) where
  toFun u :=
    (fun x ↦ u ⟨x.1, boxBoundary_subset_boxVerts d N x.2⟩,
     fun x ↦ discreteLaplacian (extendBoxZero d N u) x.1)
  map_add' u v := by
    ext x
    · rfl
    · simp [extendBoxZero_add, discreteLaplacian_add]
  map_smul' c u := by
    ext x
    · rfl
    · simp [extendBoxZero_smul, discreteLaplacian_smul]

@[simp]
lemma dirichletSystemMap_apply_fst (d N : ℕ) (u : boxVerts d N → ℝ) (x : boxBoundary d N) :
    (dirichletSystemMap d N u).1 x = u ⟨x.1, boxBoundary_subset_boxVerts d N x.2⟩ :=
  rfl

@[simp]
lemma dirichletSystemMap_apply_snd (d N : ℕ) (u : boxVerts d N → ℝ) (x : boxInterior d N) :
    (dirichletSystemMap d N u).2 x = discreteLaplacian (extendBoxZero d N u) x.1 :=
  rfl

lemma dirichletSystemMap_injective {d N : ℕ} (hd : 1 ≤ d) :
    Function.Injective (dirichletSystemMap d N) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : ∀ x : boxBoundary d N, u ⟨x.1, boxBoundary_subset_boxVerts d N x.2⟩ = 0 :=
    fun x ↦ congr_fun (Prod.mk.inj hu).1 x
  have h2 : ∀ x : boxInterior d N, discreteLaplacian (extendBoxZero d N u) x.1 = 0 :=
    fun x ↦ congr_fun (Prod.mk.inj hu).2 x
  have heq := discreteHarmonic_box_eq_of_eq_on_boundary hd
    (u := extendBoxZero d N u) (v := 0)
    (fun x hx ↦ h2 ⟨x, hx⟩)
    (fun x _ ↦ discreteLaplacian_zero x)
    (fun x hx ↦ by
      rw [extendBoxZero_mem u (boxBoundary_subset_boxVerts d N hx)]
      exact h1 ⟨x, hx⟩)
  ext ⟨x, hx⟩
  simpa [extendBoxZero_mem u hx] using heq x hx

lemma dirichletSystemMap_bijective {d N : ℕ} (hd : 1 ≤ d) :
    Function.Bijective (dirichletSystemMap d N) := by
  have hinj := dirichletSystemMap_injective (N := N) hd
  have hfin : Module.finrank ℝ (boxVerts d N → ℝ) =
      Module.finrank ℝ ((boxBoundary d N → ℝ) × (boxInterior d N → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      ← Finset.card_union_of_disjoint (disjoint_boxBoundary_boxInterior d N),
      boxBoundary_union_boxInterior d N]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- The unique linear Dirichlet solution operator on `boxVerts d N` (`1 ≤ d`). Given boundary
values `g : boxBoundary d N → ℝ`, `dirichletSolveBox d N hd g` is the unique function on
`boxVerts d N` matching `g` on `boxBoundary d N` and discrete harmonic on `boxInterior d N`. -/
noncomputable def dirichletSolveBox (d N : ℕ) (hd : 1 ≤ d) :
    (boxBoundary d N → ℝ) →ₗ[ℝ] (boxVerts d N → ℝ) :=
  (LinearEquiv.ofBijective (dirichletSystemMap d N)
    (dirichletSystemMap_bijective hd)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (boxBoundary d N → ℝ) (boxInterior d N → ℝ))

lemma dirichletSolveBox_boundary {d N : ℕ} (hd : 1 ≤ d) (g : boxBoundary d N → ℝ)
    (x : boxBoundary d N) :
    dirichletSolveBox d N hd g ⟨x.1, boxBoundary_subset_boxVerts d N x.2⟩ = g x := by
  let e := LinearEquiv.ofBijective (dirichletSystemMap d N) (dirichletSystemMap_bijective hd)
  have happ : e (e.symm (g, (0 : boxInterior d N → ℝ))) = (g, 0) := e.apply_symm_apply (g, 0)
  exact congr_fun (Prod.mk.inj happ).1 x

lemma dirichletSolveBox_harmonic {d N : ℕ} (hd : 1 ≤ d) (g : boxBoundary d N → ℝ)
    {x : Fin d → ℤ} (hx : x ∈ boxInterior d N) :
    discreteLaplacian (extendBoxZero d N (dirichletSolveBox d N hd g)) x = 0 := by
  let e := LinearEquiv.ofBijective (dirichletSystemMap d N) (dirichletSystemMap_bijective hd)
  have happ : e (e.symm (g, (0 : boxInterior d N → ℝ))) = (g, 0) := e.apply_symm_apply (g, 0)
  exact congr_fun (Prod.mk.inj happ).2 ⟨x, hx⟩

lemma dirichletSolveBox_unique {d N : ℕ} (hd : 1 ≤ d) (g : boxBoundary d N → ℝ)
    {u : (Fin d → ℤ) → ℝ}
    (hu : ∀ x ∈ boxInterior d N, discreteLaplacian u x = 0)
    (hb : ∀ x : boxBoundary d N, u x.1 = g x) :
    ∀ x : boxVerts d N, u x.1 = dirichletSolveBox d N hd g x := by
  have heq := discreteHarmonic_box_eq_of_eq_on_boundary hd
    hu
    (fun x hx ↦ dirichletSolveBox_harmonic hd g hx)
    (fun x hx ↦ by
      rw [extendBoxZero_mem _ (boxBoundary_subset_boxVerts d N hx),
        dirichletSolveBox_boundary hd g ⟨x, hx⟩, hb ⟨x, hx⟩])
  intro ⟨x, hx⟩
  simpa [extendBoxZero_mem _ hx] using heq x hx

end BoxMaximumPrinciple

/-! ### Discrete maximum principle on periodic lattice strips -/

section PeriodicStrip

private lemma periodic_shift_coord {d L : ℕ} (k : Fin d) {u : (Fin d → ℤ) → ℝ}
    (hper : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, u (x + Pi.single i (2 * (L : ℤ))) = u x)
    (i : Fin d) (hik : i ≠ k) (m : ℤ) (x : Fin d → ℤ) :
    u (x + Pi.single i (m * (2 * (L : ℤ)))) = u x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + Pi.single i (((n : ℤ) + 1) * (2 * (L : ℤ))) =
        (x + Pi.single i ((n : ℤ) * (2 * (L : ℤ)))) + Pi.single i (2 * (L : ℤ)) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [Pi.single_eq_of_ne hji]
    rw [h1, hper i hik, ih]
  | pred n ih =>
    have h1 : x + Pi.single i ((-(n : ℤ) - 1) * (2 * (L : ℤ))) + Pi.single i (2 * (L : ℤ)) =
        x + Pi.single i (-(n : ℤ) * (2 * (L : ℤ))) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [Pi.single_eq_of_ne hji]
    have hstep := hper i hik (x + Pi.single i ((-(n : ℤ) - 1) * (2 * (L : ℤ))))
    rw [h1] at hstep
    exact hstep.symm.trans ih

private lemma periodic_reduce_aux {d L : ℕ} (k : Fin d) {u : (Fin d → ℤ) → ℝ}
    (hper : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, u (x + Pi.single i (2 * (L : ℤ))) = u x)
    (s : Finset (Fin d)) (q : Fin d → ℤ) (x : Fin d → ℤ) :
    u (fun j ↦ if j ∈ s ∧ j ≠ k then x j + q j * (2 * (L : ℤ)) else x j) = u x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    by_cases hak : a = k
    · refine Eq.trans ?_ ih
      congr 1; ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hja : j ≠ a := by rwa [hak]
        simp [hja, hjk]
    · have hstep :
          (fun j ↦ if j ∈ insert a s ∧ j ≠ k then x j + q j * (2 * (L : ℤ)) else x j) =
          (fun j ↦ if j ∈ s ∧ j ≠ k then x j + q j * (2 * (L : ℤ)) else x j) +
            Pi.single a (q a * (2 * (L : ℤ))) := by
        ext j
        by_cases hja : j = a
        · subst hja; simp [ha, hak]
        · simp [hja]
      rw [hstep, periodic_shift_coord k hper a hak (q a), ih]

private lemma exists_strip_fundamental_rep {d L N : ℕ} (hL : 1 ≤ L) (k : Fin d)
    {u : (Fin d → ℤ) → ℝ}
    (hper : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, u (x + Pi.single i (2 * (L : ℤ))) = u x)
    {x : Fin d → ℤ} (hx0 : 0 ≤ x k) (hxN : x k ≤ (N : ℤ)) :
    ∃ y ∈ Fintype.piFinset (fun i : Fin d ↦
        if i = k then Finset.Icc (0 : ℤ) (N : ℤ) else Finset.Ico (0 : ℤ) (2 * (L : ℤ))),
      y k = x k ∧ u y = u x := by
  have h2L : (0 : ℤ) < 2 * (L : ℤ) := by omega
  let q : Fin d → ℤ := fun i ↦ -(x i / (2 * (L : ℤ)))
  let y : Fin d → ℤ := fun i ↦ if i = k then x i else x i % (2 * (L : ℤ))
  have hy_eq :
      y = fun i ↦ if i ∈ Finset.univ ∧ i ≠ k then x i + q i * (2 * (L : ℤ)) else x i := by
    ext i
    by_cases hik : i = k
    · simp [y, hik]
    · simp only [y, q, hik, ↓reduceIte, Finset.mem_univ, ne_eq, not_false_eq_true, and_self]
      have := Int.emod_add_mul_ediv (x i) (2 * (L : ℤ))
      linarith
  refine ⟨y, ?_, by simp [y], ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    by_cases hik : i = k
    · subst hik; simp [y, hx0, hxN]
    · simp only [hik, ↓reduceIte, Finset.mem_Ico, y]
      exact ⟨Int.emod_nonneg (x i) h2L.ne', Int.emod_lt_of_pos (x i) h2L⟩
  · rw [hy_eq]
    exact periodic_reduce_aux k hper Finset.univ q x

/-- Discrete maximum principle on a `2L`-periodic strip `{x : 0 ≤ x k ≤ N}`: a function periodic
in all coordinates `i ≠ k` and discrete harmonic for `1 ≤ x k ≤ N - 1` is bounded above by its
values on `{x | x k = 0 ∨ x k = N}`. -/
theorem discreteHarmonic_periodicStrip_max_on_boundary {d L N : ℕ} (hL : 1 ≤ L) (k : Fin d)
    {u : (Fin d → ℤ) → ℝ}
    (hper : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, u (x + Pi.single i (2 * (L : ℤ))) = u x)
    (hu : ∀ x : Fin d → ℤ, 1 ≤ x k → x k ≤ (N : ℤ) - 1 → discreteLaplacian u x = 0) :
    ∀ x : Fin d → ℤ, 0 ≤ x k → x k ≤ (N : ℤ) →
      ∃ y : Fin d → ℤ, (y k = 0 ∨ y k = (N : ℤ)) ∧ u x ≤ u y := by
  classical
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun i : Fin d ↦
    if i = k then Finset.Icc (0 : ℤ) (N : ℤ) else Finset.Ico (0 : ℤ) (2 * (L : ℤ))
  have hFne : F.Nonempty := by
    refine ⟨0, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hik : i = k
    · simp [hik]
    · simp [hik]; omega
  obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image F u hFne
  let M : ℝ := u xm
  have hall_le : ∀ z : Fin d → ℤ, 0 ≤ z k → z k ≤ (N : ℤ) → u z ≤ M := by
    intro z hz0 hzN
    obtain ⟨w, hwF, _, hwEq⟩ := exists_strip_fundamental_rep hL k hper hz0 hzN
    rw [← hwEq]
    exact hmax w hwF
  let S : Finset (Fin d → ℤ) := F.filter fun z ↦ u z = M
  have hSne : S.Nonempty := ⟨xm, Finset.mem_filter.mpr ⟨hxm, rfl⟩⟩
  obtain ⟨x0, hx0S, hx0min⟩ := Finset.exists_min_image S (fun z ↦ z k) hSne
  have hx0F : x0 ∈ F := (Finset.mem_filter.mp hx0S).1
  have hx0M : u x0 = M := (Finset.mem_filter.mp hx0S).2
  have hx0k_mem : 0 ≤ x0 k ∧ x0 k ≤ (N : ℤ) := by
    have := Fintype.mem_piFinset.mp hx0F k
    simpa using this
  have hx0_bdry : x0 k = 0 ∨ x0 k = (N : ℤ) := by
    by_contra hnb
    push Not at hnb
    have h1 : 1 ≤ x0 k := by omega
    have h2 : x0 k ≤ (N : ℤ) - 1 := by omega
    have hlap : discreteLaplacian u x0 = 0 := hu x0 h1 h2
    rw [discreteLaplacian_eq_sum_sub] at hlap
    have hnb_le : ∀ i : Fin d,
        u (x0 + Pi.single i (1 : ℤ)) ≤ M ∧ u (x0 - Pi.single i (1 : ℤ)) ≤ M := by
      intro i
      by_cases hik : i = k
      · subst hik
        exact ⟨hall_le _ (by simp; omega) (by simp; omega),
               hall_le _ (by simp; omega) (by simp; omega)⟩
      · exact ⟨hall_le _ (by simp [Pi.single_eq_of_ne (Ne.symm hik)]; omega)
                  (by simp [Pi.single_eq_of_ne (Ne.symm hik)]; omega),
               hall_le _ (by simp [Pi.single_eq_of_ne (Ne.symm hik)]; omega)
                  (by simp [Pi.single_eq_of_ne (Ne.symm hik)]; omega)⟩
    have hterm_le : ∀ i : Fin d,
        (u (x0 + Pi.single i (1 : ℤ)) - u x0) + (u (x0 - Pi.single i (1 : ℤ)) - u x0) ≤ 0 :=
      fun i ↦ by linarith [(hnb_le i).1, (hnb_le i).2]
    have hsum0 : ∑ i : Fin d,
        -((u (x0 + Pi.single i (1 : ℤ)) - u x0) + (u (x0 - Pi.single i (1 : ℤ)) - u x0)) = 0 := by
      rw [Finset.sum_neg_distrib, hlap, neg_zero]
    have hk_eq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.mpr (hterm_le i)).mp
      hsum0 k (Finset.mem_univ k)
    have hsubM : u (x0 - Pi.single k (1 : ℤ)) = M := by linarith [(hnb_le k).1, (hnb_le k).2]
    have hsubF : x0 - Pi.single k (1 : ℤ) ∈ F := by
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hik : i = k
      · subst hik; simp; omega
      · have hi := Fintype.mem_piFinset.mp hx0F i
        simpa [hik, Pi.single_eq_of_ne hik] using hi
    have hsubS : x0 - Pi.single k (1 : ℤ) ∈ S := Finset.mem_filter.mpr ⟨hsubF, hsubM⟩
    have hmin := hx0min _ hsubS
    simp at hmin
  intro x hx0 hxN
  exact ⟨x0, hx0_bdry, (hall_le x hx0 hxN).trans_eq hx0M.symm⟩

/-- Discrete minimum principle on a `2L`-periodic strip `{x : 0 ≤ x k ≤ N}`. -/
theorem discreteHarmonic_periodicStrip_min_on_boundary {d L N : ℕ} (hL : 1 ≤ L) (k : Fin d)
    {u : (Fin d → ℤ) → ℝ}
    (hper : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, u (x + Pi.single i (2 * (L : ℤ))) = u x)
    (hu : ∀ x : Fin d → ℤ, 1 ≤ x k → x k ≤ (N : ℤ) - 1 → discreteLaplacian u x = 0) :
    ∀ x : Fin d → ℤ, 0 ≤ x k → x k ≤ (N : ℤ) →
      ∃ y : Fin d → ℤ, (y k = 0 ∨ y k = (N : ℤ)) ∧ u y ≤ u x := by
  have hper' : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ,
      (-u) (x + Pi.single i (2 * (L : ℤ))) = (-u) x :=
    fun i hik x ↦ by simp [hper i hik x]
  have hu' : ∀ x : Fin d → ℤ, 1 ≤ x k → x k ≤ (N : ℤ) - 1 → discreteLaplacian (-u) x = 0 :=
    fun x h1 h2 ↦ by rw [discreteLaplacian_neg, hu x h1 h2, neg_zero]
  intro x hx0 hxN
  obtain ⟨y, hy, hle⟩ := discreteHarmonic_periodicStrip_max_on_boundary hL k hper' hu' x hx0 hxN
  simp only [Pi.neg_apply, neg_le_neg_iff] at hle
  exact ⟨y, hy, hle⟩

/-- Uniqueness for discrete harmonic functions on a `2L`-periodic strip `{x : 0 ≤ x k ≤ N}`. -/
theorem discreteHarmonic_periodicStrip_eq_of_eq_on_boundary {d L N : ℕ} (hL : 1 ≤ L) (k : Fin d)
    {u v : (Fin d → ℤ) → ℝ}
    (hperu : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, u (x + Pi.single i (2 * (L : ℤ))) = u x)
    (hperv : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ, v (x + Pi.single i (2 * (L : ℤ))) = v x)
    (hu : ∀ x : Fin d → ℤ, 1 ≤ x k → x k ≤ (N : ℤ) - 1 → discreteLaplacian u x = 0)
    (hv : ∀ x : Fin d → ℤ, 1 ≤ x k → x k ≤ (N : ℤ) - 1 → discreteLaplacian v x = 0)
    (hb : ∀ x : Fin d → ℤ, x k = 0 ∨ x k = (N : ℤ) → u x = v x) :
    ∀ x : Fin d → ℤ, 0 ≤ x k → x k ≤ (N : ℤ) → u x = v x := by
  have hper : ∀ i : Fin d, i ≠ k → ∀ x : Fin d → ℤ,
      (u - v) (x + Pi.single i (2 * (L : ℤ))) = (u - v) x :=
    fun i hik x ↦ by simp [hperu i hik x, hperv i hik x]
  have hdiff : ∀ x : Fin d → ℤ, 1 ≤ x k → x k ≤ (N : ℤ) - 1 → discreteLaplacian (u - v) x = 0 :=
    fun x h1 h2 ↦ by rw [discreteLaplacian_sub, hu x h1 h2, hv x h1 h2, sub_self]
  intro x hx0 hxN
  obtain ⟨y1, hy1, hmax⟩ := discreteHarmonic_periodicStrip_max_on_boundary hL k hper hdiff x hx0 hxN
  obtain ⟨y2, hy2, hmin⟩ := discreteHarmonic_periodicStrip_min_on_boundary hL k hper hdiff x hx0 hxN
  simp only [Pi.sub_apply] at hmax hmin
  have h1 : u y1 = v y1 := hb y1 hy1
  have h2 : u y2 = v y2 := hb y2 hy2
  linarith

end PeriodicStrip

/-! ### Discrete divergence theorem on boxes -/

section DiscreteDivergence

private lemma discreteLaplacian_eq_sum_neighbors {d N : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (u : (Fin d → ℤ) → 𝕜) {x : Fin d → ℤ} (hx : x ∈ boxInterior d N) :
    discreteLaplacian u x =
      ∑ z ∈ (boxVerts d N).filter (IsLatticeEdge x), (u z - u x) := by
  let f : Fin d × Bool → Fin d → ℤ :=
    fun p ↦ if p.2 then x + Pi.single p.1 (1 : ℤ) else x - Pi.single p.1 (1 : ℤ)
  have hset : (boxVerts d N).filter (IsLatticeEdge x) = Finset.univ.image f := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
      Bool.exists_bool, f]
    constructor
    · rintro ⟨_, hedge⟩
      rw [isLatticeEdge_iff_exists] at hedge
      obtain ⟨i, rfl | rfl⟩ := hedge
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨sub_single_mem_boxVerts hx i, isLatticeEdge_sub_single x i⟩
      · exact ⟨add_single_mem_boxVerts hx i, isLatticeEdge_add_single x i⟩
  rw [hset, Finset.sum_image (fun a _ b _ h ↦ lattice_neighbor_injective x h),
    discreteLaplacian_eq_sum_sub, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]

/-- Discrete divergence theorem (summation by parts) on a box `{0, ..., N}^d`: the sum of
`discreteLaplacian u` over the interior equals minus the sum of inward normal edge differences.
Holds over any ring `𝕜` (including characteristic `2`) and for all `d, N : ℕ`. -/
theorem sum_discreteLaplacian_boxInterior {d N : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (u : (Fin d → ℤ) → 𝕜) :
    ∑ x ∈ boxInterior d N, discreteLaplacian u x =
      - ∑ e ∈ boxNormEdges d N, edgeDiff u e := by
  let E_in : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    (boxInterior d N ×ˢ boxVerts d N).filter fun e ↦ IsLatticeEdge e.1 e.2
  let E_ii : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    (boxInterior d N ×ˢ boxInterior d N).filter fun e ↦ IsLatticeEdge e.1 e.2
  let E_ib : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    (boxInterior d N ×ˢ boxBoundary d N).filter fun e ↦ IsLatticeEdge e.1 e.2
  have h1 : ∑ x ∈ boxInterior d N, discreteLaplacian u x = ∑ e ∈ E_in, edgeDiff u e := by
    calc
      ∑ x ∈ boxInterior d N, discreteLaplacian u x
        = ∑ x ∈ boxInterior d N, ∑ z ∈ (boxVerts d N).filter (IsLatticeEdge x), (u z - u x) :=
          Finset.sum_congr rfl fun x hx ↦ discreteLaplacian_eq_sum_neighbors u hx
      _ = ∑ x ∈ boxInterior d N, ∑ z ∈ boxVerts d N,
            if IsLatticeEdge x z then u z - u x else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_filter _ _
      _ = ∑ e ∈ boxInterior d N ×ˢ boxVerts d N,
            if IsLatticeEdge e.1 e.2 then edgeDiff u e else 0 := by
          rw [Finset.sum_product]
          rfl
      _ = ∑ e ∈ E_in, edgeDiff u e := by
          rw [← Finset.sum_filter]
  have hpart : E_in = E_ii ∪ E_ib := by
    ext ⟨x, z⟩
    simp only [E_in, E_ii, E_ib, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hz⟩, hedge⟩
      rw [← boxBoundary_union_boxInterior d N, Finset.mem_union] at hz
      rcases hz with hzB | hzI
      · exact Or.inr ⟨⟨hx, hzB⟩, hedge⟩
      · exact Or.inl ⟨⟨hx, hzI⟩, hedge⟩
    · rintro (⟨⟨hx, hzI⟩, hedge⟩ | ⟨⟨hx, hzB⟩, hedge⟩)
      · exact ⟨⟨hx, boxInterior_subset_boxVerts d N hzI⟩, hedge⟩
      · exact ⟨⟨hx, boxBoundary_subset_boxVerts d N hzB⟩, hedge⟩
  have hdisj : Disjoint E_ii E_ib := by
    rw [Finset.disjoint_left]
    intro ⟨x, z⟩ hI hB
    simp only [E_ii, E_ib, Finset.mem_filter, Finset.mem_product] at hI hB
    exact Finset.disjoint_left.mp (disjoint_boxBoundary_boxInterior d N) hB.1.2 hI.1.2
  have hii_zero : ∑ e ∈ E_ii, edgeDiff u e = 0 := by
    have hsub : ∑ e ∈ E_ii, edgeDiff u e = (∑ e ∈ E_ii, u e.2) - ∑ e ∈ E_ii, u e.1 := by
      simp only [edgeDiff_def, Finset.sum_sub_distrib]
    rw [hsub, sub_eq_zero]
    refine Finset.sum_bij (fun e _ ↦ e.swap) ?_ ?_ ?_ ?_
    · intro e he
      simp only [E_ii, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, isLatticeEdge_symm he.2⟩
    · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    · intro e he
      refine ⟨e.swap, ?_, Prod.swap_swap e⟩
      simp only [E_ii, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, isLatticeEdge_symm he.2⟩
    · intro _ _; rfl
  have hib_eq : ∑ e ∈ E_ib, edgeDiff u e = - ∑ e ∈ boxNormEdges d N, edgeDiff u e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun e _ ↦ e.swap) ?_ ?_ ?_ ?_
    · intro e he
      simp only [E_ib, Finset.mem_filter, Finset.mem_product] at he
      exact mem_boxNormEdges.mpr ⟨he.1.2, he.1.1, isLatticeEdge_symm he.2⟩
    · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    · intro e he
      rw [mem_boxNormEdges] at he
      refine ⟨e.swap, ?_, Prod.swap_swap e⟩
      simp only [E_ib, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨he.2.1, he.1⟩, isLatticeEdge_symm he.2.2⟩
    · intro _ _
      simp [edgeDiff_def, neg_sub]
  rw [h1, hpart, Finset.sum_union hdisj, hii_zero, zero_add, hib_eq]

/-- Conservation law for discrete harmonic functions on boxes: the total inward normal flux
vanishes. -/
theorem sum_edgeDiff_boxNormEdges_eq_zero_of_harmonic {d N : ℕ} {𝕜 : Type*} [Ring 𝕜]
    {u : (Fin d → ℤ) → 𝕜} (hu : ∀ x ∈ boxInterior d N, discreteLaplacian u x = 0) :
    ∑ e ∈ boxNormEdges d N, edgeDiff u e = 0 := by
  have h := sum_discreteLaplacian_boxInterior (d := d) (N := N) u
  have h0 : ∑ x ∈ boxInterior d N, discreteLaplacian u x = 0 := Finset.sum_eq_zero hu
  rw [h0] at h
  exact neg_eq_zero.mp h.symm

end DiscreteDivergence

end PaperLib.DiscreteBox
