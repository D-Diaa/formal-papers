module

public import PaperLib.Probability.RandomWalk.LatticeWalk.Harnack.Basic

import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Annulus Killed-Green Comparison and Transient Ball Escape on `ℤᵈ`

Building on the finite-domain discrete harmonic analysis and Euclidean-ball Harnack inequality in
`PaperLib.Probability.RandomWalk.LatticeWalk.Harnack.Basic`, we establish:

1. **Annulus killed-Green comparison**: uniform Harnack comparison of
   `(latticeWalk d).killedGreen A x₁ x₃` and `(latticeWalk d).killedGreen A x₂ x₃` across
   `ℓ₁`-spheres in all dimensions `d ≥ 2`.
2. **Transient `ℓ₁`-ball escape lower bound**: uniform lower bound on the probability
   that `latticeWalk d` (`3 ≤ d`) started from the `ℓ₁`-sphere of radius `⌊lam * N⌋₊` (`1 < lam`)
   never enters the `ℓ₁`-ball of radius `N`.
3. **Basic examples and low-dimensional instantiations**: discrete harmonicity of coordinate
   projections, non-harmonicity of the coordinate square at the origin, and explicit `d = 2` and
   `d = 3` instantiations of `exists_lattice_harnack_ball`.

## Main declarations

* `ProbabilityTheory.exists_lattice_killedGreen_annulus_compare`: uniform annulus killed-Green
  comparison across `ℓ₁`-spheres (`d ≥ 2`).
* `ProbabilityTheory.exists_lattice_escape_l1Ball_lower`: transient `ℓ₁`-ball escape lower bound
  for `3 ≤ d` and `1 < lam`.
* `ProbabilityTheory.isLatticeHarmonicOn_coord`,
  `ProbabilityTheory.not_isLatticeHarmonicOn_sq_zero`,
  `ProbabilityTheory.exists_lattice_harnack_ball_two`,
  `ProbabilityTheory.exists_lattice_harnack_ball_three`: basic discrete harmonicity examples and
  explicit `d = 2`, `d = 3` instantiations.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Real Topology

namespace ProbabilityTheory

/-! ### Section 1: Annulus Green Function Comparison -/

section AnnulusGreenComparison

private lemma exists_l1Sphere_path_to_signed_axis {d : ℕ} [NeZero d] (m : ℕ) :
    ∀ k : ℕ, ∀ x : Fin d → ℤ,
      Combinatorics.Grid.intL1Norm x = m →
      ∑ j ∈ Finset.univ.erase (0 : Fin d), (x j).natAbs = k →
      ∃ p : Fin (k + 1) → (Fin d → ℤ),
        p 0 = x ∧
        p (Fin.last k) = Pi.single 0 (if 0 ≤ x 0 then (m : ℤ) else -(m : ℤ)) ∧
        (∀ t, Combinatorics.Grid.intL1Norm (p t) = m) ∧
        (∀ t : Fin k, latticeNorm (p t.succ - p t.castSucc) ≤ 2) := by
  intro k
  induction k with
  | zero =>
    intro x hxm hk0
    have hrest : ∀ j : Fin d, j ≠ 0 → x j = 0 := fun j hj ↦
      Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hk0) j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    have hx0_abs : (x 0).natAbs = m := by
      rw [← hxm, Combinatorics.Grid.intL1Norm_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hk0, add_zero]
    refine ⟨fun _ ↦ x, rfl, ?_, fun _ ↦ hxm, fun t ↦ Fin.elim0 t⟩
    ext j
    by_cases hj : j = 0
    · subst hj; simp only [Pi.single_eq_same]; split_ifs with h0 <;> omega
    · simp [hj, hrest j hj]
  | succ k ih =>
    intro x hxm hk1
    have hex : ∃ j ∈ Finset.univ.erase (0 : Fin d), (x j).natAbs ≠ 0 := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero hall; omega
    obtain ⟨j, hj_mem, hj_ne0⟩ := hex
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj_mem).1
    let s0 : ℤ := if 0 ≤ x 0 then 1 else -1
    let sj : ℤ := if 0 ≤ x j then -1 else 1
    let x' : Fin d → ℤ := x + Pi.single 0 s0 + Pi.single j sj
    have hx'_0 : x' 0 = x 0 + s0 := by simp [x', hj0.symm]
    have hx'_j : x' j = x j + sj := by simp [x', hj0]
    have hx'_other (i : Fin d) (hi0 : i ≠ 0) (hij : i ≠ j) : x' i = x i := by
      simp [x', hi0, hij]
    have hx'_sign : (0 ≤ x' 0) ↔ (0 ≤ x 0) := by
      rw [hx'_0]; dsimp only [s0]; split_ifs <;> omega
    have hx'_0_abs : (x' 0).natAbs = (x 0).natAbs + 1 := by
      rw [hx'_0]; dsimp only [s0]; split_ifs <;> omega
    have hx'_j_abs : (x' j).natAbs + 1 = (x j).natAbs := by
      rw [hx'_j]; dsimp only [sj]; split_ifs <;> omega
    have hx'_rest : ∑ i ∈ Finset.univ.erase (0 : Fin d), (x' i).natAbs = k := by
      have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : Fin d))
        (fun i ↦ (x' i).natAbs) hj_mem
      have h2 := Finset.add_sum_erase (Finset.univ.erase (0 : Fin d))
        (fun i ↦ (x i).natAbs) hj_mem
      have hcongr : ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase j, (x' i).natAbs =
          ∑ i ∈ (Finset.univ.erase (0 : Fin d)).erase j, (x i).natAbs :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx'_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            (Finset.mem_erase.mp hi).1]
      omega
    have hx'_norm : Combinatorics.Grid.intL1Norm x' = m := by
      rw [Combinatorics.Grid.intL1Norm_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hx'_0_abs, hx'_rest]
      rw [Combinatorics.Grid.intL1Norm_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hk1] at hxm
      omega
    have hstep_norm : latticeNorm (x' - x) ≤ 2 := by
      refine (latticeNorm_le_intL1Norm (x' - x)).trans ?_
      have hsub : x' - x = Pi.single 0 s0 + Pi.single j sj := by simp [x', add_assoc]
      rw [hsub]
      have hle := Combinatorics.Grid.intL1Norm_add_le (Pi.single (0 : Fin d) s0) (Pi.single j sj)
      have hs0_abs : s0.natAbs = 1 := by dsimp only [s0]; split_ifs <;> decide
      have hsj_abs : sj.natAbs = 1 := by dsimp only [sj]; split_ifs <;> decide
      have h0 : Combinatorics.Grid.intL1Norm (Pi.single (0 : Fin d) s0) = 1 := by
        rw [← Combinatorics.Grid.intAxisPoint_def, Combinatorics.Grid.intL1Norm_intAxisPoint,
          hs0_abs]
      have hj1 : Combinatorics.Grid.intL1Norm (Pi.single j sj) = 1 := by
        rw [← Combinatorics.Grid.intAxisPoint_def, Combinatorics.Grid.intL1Norm_intAxisPoint,
          hsj_abs]
      have h2 : Combinatorics.Grid.intL1Norm (Pi.single (0 : Fin d) s0 + Pi.single j sj) ≤ 2 := by
        omega
      exact_mod_cast h2
    obtain ⟨q, hq0, hqlast, hqnorm, hqstep⟩ := ih x' hx'_norm hx'_rest
    refine ⟨Fin.cons x q, rfl, ?_, ?_, ?_⟩
    · simp only [Fin.cons_last, hqlast, hx'_sign]
    · intro t; refine Fin.cases ?_ ?_ t
      · exact hxm
      · intro i; exact hqnorm i
    · intro t; refine Fin.cases ?_ ?_ t
      · simpa [hq0] using hstep_norm
      · intro i
        change latticeNorm
          ((Fin.cons x q : Fin (k + 2) → Fin d → ℤ) i.succ.succ -
            (Fin.cons x q : Fin (k + 2) → Fin d → ℤ) i.succ.castSucc) ≤ 2
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hqstep i

private lemma exists_l1Sphere_path_neg_axis_to_pos {d : ℕ} [NeZero d] (hd : 2 ≤ d) (m : ℕ) :
    ∃ p : Fin (2 * m + 1) → (Fin d → ℤ),
      p 0 = Pi.single 0 (-(m : ℤ)) ∧
      p (Fin.last (2 * m)) = Pi.single 0 (m : ℤ) ∧
      (∀ t, Combinatorics.Grid.intL1Norm (p t) = m) ∧
      (∀ t : Fin (2 * m), latticeNorm (p t.succ - p t.castSucc) ≤ 2) := by
  let i1 : Fin d := ⟨1, by omega⟩
  have hi10 : i1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [i1] at this
  let p (t : Fin (2 * m + 1)) : Fin d → ℤ :=
    if t.1 ≤ m then
      Pi.single 0 (-((m - t.1 : ℕ) : ℤ)) + Pi.single i1 (t.1 : ℤ)
    else
      Pi.single 0 ((t.1 - m : ℕ) : ℤ) + Pi.single i1 ((2 * m - t.1 : ℕ) : ℤ)
  have hnorm_pair (a b : ℤ) :
      Combinatorics.Grid.intL1Norm ((Pi.single (0 : Fin d) a : Fin d → ℤ) + Pi.single i1 b) =
        a.natAbs + b.natAbs := by
    let v : Fin d → ℤ := Pi.single (0 : Fin d) a + Pi.single i1 b
    change Combinatorics.Grid.intL1Norm v = a.natAbs + b.natAbs
    rw [Combinatorics.Grid.intL1Norm_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin d)).erase i1, (v j).natAbs = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [v, hj0, hj1]
    rw [hrest, add_zero]
    simp [v, hi10]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p]
  · simp only [p, Fin.val_last]
    split_ifs with h
    · have hm0 : m = 0 := by omega
      subst hm0; simp
    · simp [show 2 * m - m = m by omega]
  · intro t; dsimp only [p]; split_ifs with h <;> rw [hnorm_pair] <;> omega
  · intro t
    refine (latticeNorm_le_intL1Norm _).trans ?_
    have hdiff : Combinatorics.Grid.intL1Norm (p t.succ - p t.castSucc) ≤ 2 := by
      have h1 : p t.succ - p t.castSucc =
          (Pi.single (0 : Fin d) (p t.succ 0 - p t.castSucc 0) : Fin d → ℤ) +
          Pi.single i1 (p t.succ i1 - p t.castSucc i1) := by
        ext j
        by_cases hj0 : j = 0
        · subst hj0; simp [hi10.symm]
        · by_cases hji : j = i1
          · subst hji; simp [hi10]
          · dsimp only [p]; simp only [Pi.sub_apply, Pi.add_apply]; split_ifs <;> simp [hj0, hji]
      rw [h1, hnorm_pair]
      dsimp only [p]
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> simp [hi10, hi10.symm] <;> omega
    exact_mod_cast hdiff

private lemma exists_l1Sphere_path_to_pos_axis {d : ℕ} [NeZero d] (hd : 2 ≤ d) (m : ℕ)
    (x : Fin d → ℤ) (hxm : Combinatorics.Grid.intL1Norm x = m) :
    ∃ L ≤ 3 * m, ∃ p : Fin (L + 1) → (Fin d → ℤ),
      p 0 = x ∧ p (Fin.last L) = Pi.single 0 (m : ℤ) ∧
      (∀ t, Combinatorics.Grid.intL1Norm (p t) = m) ∧
      (∀ t : Fin L, latticeNorm (p t.succ - p t.castSucc) ≤ 2) := by
  set k : ℕ := ∑ j ∈ Finset.univ.erase (0 : Fin d), (x j).natAbs
  have hk_le : k ≤ m := by
    rw [← hxm, Combinatorics.Grid.intL1Norm_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    omega
  obtain ⟨p₁, hp₁0, hp₁last, hp₁norm, hp₁step⟩ :=
    exists_l1Sphere_path_to_signed_axis m k x hxm rfl
  by_cases hx0 : 0 ≤ x 0
  · simp only [hx0, ↓reduceIte] at hp₁last
    exact ⟨k, by omega, p₁, hp₁0, hp₁last, hp₁norm, hp₁step⟩
  · simp only [hx0, ↓reduceIte] at hp₁last
    obtain ⟨p₂, hp₂0, hp₂last, hp₂norm, hp₂step⟩ := exists_l1Sphere_path_neg_axis_to_pos hd m
    let p (t : Fin (k + 2 * m + 1)) : Fin d → ℤ :=
      if h : t.1 ≤ k then p₁ ⟨t.1, by omega⟩ else p₂ ⟨t.1 - k, by omega⟩
    refine ⟨k + 2 * m, by omega, p, ?_, ?_, ?_, ?_⟩
    · simp [p, hp₁0]
    · dsimp only [p, Fin.val_last]
      split_ifs with h
      · have hm0 : m = 0 := by omega
        subst hm0
        rw [show (⟨k + 2 * 0, by omega⟩ : Fin (k + 1)) = Fin.last k by ext; simp, hp₁last]
        simp
      · rw [show (⟨k + 2 * m - k, by omega⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) by ext; simp]
        exact hp₂last
    · intro t; dsimp only [p]; split_ifs with h
      · exact hp₁norm _
      · exact hp₂norm _
    · intro t; dsimp only [p, Fin.val_succ, Fin.val_castSucc]
      split_ifs with h1 h2
      · exact hp₁step ⟨t.1, by omega⟩
      · omega
      · have htk : t.1 = k := by omega
        have h1' : p₁ ⟨t.1, by omega⟩ = p₂ (⟨0, by omega⟩ : Fin (2 * m)).castSucc := by
          rw [show (⟨t.1, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext htk, hp₁last]
          exact hp₂0.symm
        rw [h1', show (⟨t.1 + 1 - k, by omega⟩ : Fin (2 * m + 1)) =
          (⟨0, by omega⟩ : Fin (2 * m)).succ by ext; simp; omega]
        exact hp₂step ⟨0, by omega⟩
      · rw [show (⟨t.1 + 1 - k, by omega⟩ : Fin (2 * m + 1)) =
            (⟨t.1 - k, by omega⟩ : Fin (2 * m)).succ by ext; simp; omega,
          show (⟨t.1 - k, by omega⟩ : Fin (2 * m + 1)) =
            (⟨t.1 - k, by omega⟩ : Fin (2 * m)).castSucc by ext; simp]
        exact hp₂step ⟨t.1 - k, by omega⟩

private lemma exists_l1Sphere_path_between {d : ℕ} [NeZero d] (hd : 2 ≤ d) (m : ℕ)
    {x₁ x₂ : Fin d → ℤ} (h₁ : Combinatorics.Grid.intL1Norm x₁ = m)
    (h₂ : Combinatorics.Grid.intL1Norm x₂ = m) :
    ∃ L ≤ 6 * m, ∃ p : Fin (L + 1) → (Fin d → ℤ),
      p 0 = x₁ ∧ p (Fin.last L) = x₂ ∧
      (∀ t, Combinatorics.Grid.intL1Norm (p t) = m) ∧
      (∀ t : Fin L, latticeNorm (p t.succ - p t.castSucc) ≤ 2) := by
  obtain ⟨L₁, hL₁, p₁, hp₁0, hp₁last, hp₁norm, hp₁step⟩ :=
    exists_l1Sphere_path_to_pos_axis hd m x₁ h₁
  obtain ⟨L₂, hL₂, p₂, hp₂0, hp₂last, hp₂norm, hp₂step⟩ :=
    exists_l1Sphere_path_to_pos_axis hd m x₂ h₂
  let p (t : Fin (L₁ + L₂ + 1)) : Fin d → ℤ :=
    if h : t.1 ≤ L₁ then p₁ ⟨t.1, by omega⟩ else p₂ ⟨L₁ + L₂ - t.1, by omega⟩
  refine ⟨L₁ + L₂, by omega, p, ?_, ?_, ?_, ?_⟩
  · simp [p, hp₁0]
  · dsimp only [p, Fin.val_last]
    split_ifs with h
    · have hL₂0 : L₂ = 0 := by omega
      subst hL₂0; rw [show (⟨L₁ + 0, _⟩ : Fin (L₁ + 1)) = Fin.last L₁ by ext; simp, hp₁last,
        ← hp₂0]; simpa using hp₂last.symm
    · simpa [Nat.sub_self] using hp₂0
  · intro t; dsimp only [p]; split_ifs with h
    · exact hp₁norm _
    · exact hp₂norm _
  · intro t; dsimp only [p, Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact hp₁step ⟨t.1, by omega⟩
    · omega
    · have htk : t.1 = L₁ := by omega
      have hL₂_pos : 0 < L₂ := by omega
      have h1' : p₁ ⟨t.1, by omega⟩ = p₂ (⟨L₂ - 1, by omega⟩ : Fin L₂).succ := by
        rw [show (⟨t.1, by omega⟩ : Fin (L₁ + 1)) = Fin.last L₁ from Fin.ext htk, hp₁last,
          show (⟨L₂ - 1, by omega⟩ : Fin L₂).succ = Fin.last L₂ by ext; simp; omega, hp₂last]
      rw [h1', show (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin (L₂ + 1)) =
          (⟨L₂ - 1, by omega⟩ : Fin L₂).castSucc by ext; simp; omega,
        show p₂ (⟨L₂ - 1, by omega⟩ : Fin L₂).castSucc - p₂ (⟨L₂ - 1, by omega⟩ : Fin L₂).succ =
          -(p₂ (⟨L₂ - 1, by omega⟩ : Fin L₂).succ - p₂ (⟨L₂ - 1, by omega⟩ : Fin L₂).castSucc)
          by abel, latticeNorm_neg]
      exact hp₂step ⟨L₂ - 1, by omega⟩
    · rw [show (⟨L₁ + L₂ - t.1, by omega⟩ : Fin (L₂ + 1)) =
          (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin L₂).succ by ext; simp; omega,
        show (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin (L₂ + 1)) =
          (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin L₂).castSucc by ext; simp,
        show p₂ (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin L₂).castSucc -
            p₂ (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin L₂).succ =
          -(p₂ (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin L₂).succ -
            p₂ (⟨L₁ + L₂ - (t.1 + 1), by omega⟩ : Fin L₂).castSucc) by abel, latticeNorm_neg]
      exact hp₂step ⟨L₁ + L₂ - (t.1 + 1), by omega⟩

private lemma latticeNorm_path_step_le {d L : ℕ} (p : Fin (L + 1) → (Fin d → ℤ))
    (hstep : ∀ t : Fin L, latticeNorm (p t.succ - p t.castSucc) ≤ 2) :
    ∀ a b : ℕ, (ha : a ≤ b) → (hb : b ≤ L) →
      latticeNorm (p ⟨b, by omega⟩ - p ⟨a, by omega⟩) ≤ 2 * ((b - a : ℕ) : ℝ) := by
  intro a b ha hb
  obtain ⟨r, rfl⟩ : ∃ r, b = a + r := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp [sub_self]
  | succ r ih =>
    have htri := latticeNorm_add_le
      (p ⟨a + r + 1, by omega⟩ - p ⟨a + r, by omega⟩)
      (p ⟨a + r, by omega⟩ - p ⟨a, by omega⟩)
    rw [sub_add_sub_cancel] at htri
    have h1 : latticeNorm (p ⟨a + r + 1, by omega⟩ - p ⟨a + r, by omega⟩) ≤ 2 :=
      hstep ⟨a + r, by omega⟩
    have h2 := ih (by omega) (by omega)
    have hidx : (⟨a + (r + 1), by omega⟩ : Fin (L + 1)) = ⟨a + r + 1, by omega⟩ := by
      ext; simp [Nat.add_assoc]
    rw [hidx]; push_cast; linarith

/-- **Annulus killed-Green comparison**: in any dimension `d ≥ 2`, for
`0 < lam₁ < lam₂ < lam₃`, there exist `N₀ > 0` and `c > 0` such that for all `N > N₀`, every
nonempty killing set `A` outside the open `ℓ₁`-annulus `(lam₁ N, lam₃ N]`, any `x₁, x₂` on the
`ℓ₁`-sphere of radius `⌊lam₂ N⌋₊`, and any `x₃` on the `ℓ₁`-sphere of radius `⌊lam₃ N⌋₊`,
`c * G_A(x₂, x₃) ≤ G_A(x₁, x₃)`. -/
theorem exists_lattice_killedGreen_annulus_compare {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {lam₁ lam₂ lam₃ : ℝ} (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) (h23 : lam₂ < lam₃) :
    ∃ N₀ > 0, ∃ c > 0,
      ∀ N : ℝ, N₀ < N →
        ∀ A : Set (Fin d → ℤ), A.Nonempty →
          A ⊆ {x | (Combinatorics.Grid.intL1Norm x : ℝ) ≤ lam₁ * N} ∪
              {x | lam₃ * N < (Combinatorics.Grid.intL1Norm x : ℝ)} →
          ∀ x₁ x₂ x₃ : Fin d → ℤ,
            Combinatorics.Grid.intL1Norm x₁ = ⌊lam₂ * N⌋₊ →
            Combinatorics.Grid.intL1Norm x₂ = ⌊lam₂ * N⌋₊ →
            Combinatorics.Grid.intL1Norm x₃ = ⌊lam₃ * N⌋₊ →
            c * (latticeWalk d).killedGreen A x₂ x₃ ≤ (latticeWalk d).killedGreen A x₁ x₃ := by
  obtain ⟨R₀, _, c_H, hc_H, hharnack⟩ := exists_lattice_harnack_ball (d := d) hd
  have hlam₂_pos : 0 < lam₂ := lt_trans h1 h12
  have hlam₃_pos : 0 < lam₃ := lt_trans hlam₂_pos h23
  set δ : ℝ := min (lam₂ - lam₁) (lam₃ - lam₂)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set K : ℕ := ⌈1248 * (d : ℝ) * lam₂ / δ⌉₊ + 1
  set N₀ : ℝ := max (52 * (d : ℝ) * max R₀ 2 / δ) (4 / δ)
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨N₀, hN₀_pos, c_H ^ K, pow_pos hc_H.1 K,
    fun N hN A hA_ne hA_sub x₁ x₂ x₃ hx₁ hx₂ hx₃ ↦ ?_⟩
  have hN_big1 : 52 * (d : ℝ) * max R₀ 2 / δ < N := (le_max_left _ _).trans_lt hN
  have hN_big2 : 4 / δ < N := (le_max_right _ _).trans_lt hN
  have hN_pos : 0 < N := lt_trans (by positivity) hN_big2
  set R : ℝ := δ * N / (52 * (d : ℝ))
  have hR_ge_max : max R₀ 2 ≤ R := by
    have hmul := (div_lt_iff₀ hδ_pos).mp hN_big1
    dsimp only [R]; rw [le_div_iff₀ (by positivity)]; linarith
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge_max
  have hR_ge_2 : 2 ≤ R := (le_max_right _ _).trans hR_ge_max
  have h4_lt_δN : 4 < δ * N := by linarith [(div_lt_iff₀ hδ_pos).mp hN_big2]
  set m : ℕ := ⌊lam₂ * N⌋₊
  obtain ⟨L, hL_le, p, hp0, hplast, hpnorm, hpstep⟩ :=
    exists_l1Sphere_path_between hd m hx₁ hx₂
  set s : ℕ := ⌊R / 2⌋₊
  have hs_pos : 1 ≤ s := Nat.le_floor (by norm_num; linarith)
  have hs_le : (s : ℝ) ≤ R / 2 := Nat.floor_le (by linarith)
  have hs_ge : R / 4 ≤ (s : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (R / 2)
    have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    linarith
  have hL_le_Ks : L ≤ K * s := by
    have hL_real : (L : ℝ) ≤ 6 * lam₂ * N := by
      have hm_le : (m : ℝ) ≤ lam₂ * N := Nat.floor_le (by positivity)
      have hL_cast : (L : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hL_le
      linarith
    have hKs_ge : (1248 * (d : ℝ) * lam₂ / δ) * (R / 4) ≤ (K : ℝ) * (s : ℝ) := by
      have hK_ge : 1248 * (d : ℝ) * lam₂ / δ ≤ (K : ℝ) := by
        have := Nat.le_ceil (1248 * (d : ℝ) * lam₂ / δ)
        dsimp only [K]; push_cast; linarith
      exact mul_le_mul hK_ge hs_ge (by linarith) (by positivity)
    have heq : (1248 * (d : ℝ) * lam₂ / δ) * (R / 4) = 6 * lam₂ * N := by
      dsimp only [R]; field_simp [hδ_pos.ne', hd_pos.ne']; ring
    have hcast : (L : ℝ) ≤ ((K * s : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; linarith
    exact_mod_cast hcast
  let c (j : Fin (K + 1)) : Fin d → ℤ := p ⟨min (j.1 * s) L, by omega⟩
  let u (x : Fin d → ℤ) : ℝ := (latticeWalk d).killedGreen A x x₃
  have hchain := lattice_harnack_chain (R := R) (c_H := c_H) hc_H.1.le (u := u)
    (fun x₀ hnn hharm y₁ y₂ hy₁ hy₂ ↦ hharnack R hR_ge_R₀ x₀ u hnn hharm y₁ y₂ hy₁ hy₂)
    c
    (fun i ↦ by
      dsimp only [c, Fin.val_succ, Fin.val_castSucc]
      have hstep_le := latticeNorm_path_step_le p hpstep (min (i.1 * s) L) (min ((i.1 + 1) * s) L)
        (min_le_min_right L (Nat.mul_le_mul_right s (Nat.le_succ i.1))) (min_le_right _ _)
      have hdiff_le : min ((i.1 + 1) * s) L - min (i.1 * s) L ≤ s := by
        have : (i.1 + 1) * s = i.1 * s + s := by ring
        omega
      have hdiff_real : ((min ((i.1 + 1) * s) L - min (i.1 * s) L : ℕ) : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast hdiff_le
      linarith)
    (fun _ y _ ↦ ProbabilityTheory.Kernel.killedGreen_nonneg _ _ _ _)
    (fun i ↦ (isLatticeHarmonicOn_iff d _ u).mpr fun y hy ↦ by
      have hci_norm : Combinatorics.Grid.intL1Norm (c i.castSucc) = m := hpnorm _
      have hy_diff : (Combinatorics.Grid.intL1Norm (y - c i.castSucc) : ℝ) ≤ (δ / 2) * N := by
        calc (Combinatorics.Grid.intL1Norm (y - c i.castSucc) : ℝ)
            ≤ (d : ℝ) * latticeNorm (y - c i.castSucc) := intL1Norm_le_mul_latticeNorm _
          _ ≤ (d : ℝ) * (26 * R) := mul_le_mul_of_nonneg_left hy hd_pos.le
          _ = (δ / 2) * N := by dsimp only [R]; field_simp [hd_pos.ne']; ring
      have hy_lo : lam₁ * N < (Combinatorics.Grid.intL1Norm y : ℝ) := by
        have htri_nat : Combinatorics.Grid.intL1Norm (c i.castSucc) ≤
            Combinatorics.Grid.intL1Norm (y - c i.castSucc) + Combinatorics.Grid.intL1Norm y := by
          have := Combinatorics.Grid.intL1Dist_triangle (c i.castSucc) y 0
          rwa [Combinatorics.Grid.intL1Dist_zero_right, Combinatorics.Grid.intL1Dist_zero_right,
            Combinatorics.Grid.intL1Dist_comm, Combinatorics.Grid.intL1Dist_def] at this
        have htri : (Combinatorics.Grid.intL1Norm (c i.castSucc) : ℝ) ≤
            (Combinatorics.Grid.intL1Norm (y - c i.castSucc) : ℝ) +
            (Combinatorics.Grid.intL1Norm y : ℝ) := by exact_mod_cast htri_nat
        have hm_gt : lam₂ * N - 1 < (m : ℝ) := Nat.sub_one_lt_floor (lam₂ * N)
        have hδ1 : δ ≤ lam₂ - lam₁ := min_le_left _ _
        nlinarith [hci_norm ▸ htri]
      have hy_hi : (Combinatorics.Grid.intL1Norm y : ℝ) < (⌊lam₃ * N⌋₊ : ℝ) := by
        have htri_nat : Combinatorics.Grid.intL1Norm y ≤
            Combinatorics.Grid.intL1Norm (y - c i.castSucc) +
            Combinatorics.Grid.intL1Norm (c i.castSucc) := by
          have := Combinatorics.Grid.intL1Dist_triangle y (c i.castSucc) 0
          rwa [Combinatorics.Grid.intL1Dist_zero_right, Combinatorics.Grid.intL1Dist_zero_right,
            Combinatorics.Grid.intL1Dist_def] at this
        have htri : (Combinatorics.Grid.intL1Norm y : ℝ) ≤
            (Combinatorics.Grid.intL1Norm (y - c i.castSucc) : ℝ) +
            (Combinatorics.Grid.intL1Norm (c i.castSucc) : ℝ) := by exact_mod_cast htri_nat
        have hm_le : (m : ℝ) ≤ lam₂ * N := Nat.floor_le (by positivity)
        have h3_gt : lam₃ * N - 1 < (⌊lam₃ * N⌋₊ : ℝ) := Nat.sub_one_lt_floor (lam₃ * N)
        have hδ2 : δ ≤ lam₃ - lam₂ := min_le_right _ _
        nlinarith [hci_norm ▸ htri]
      have hy_notA : y ∉ A := fun hyA ↦ by
        rcases hA_sub hyA with hle | hgt
        · have hle' : (Combinatorics.Grid.intL1Norm y : ℝ) ≤ lam₁ * N := hle
          linarith
        · have hgt' : lam₃ * N < (Combinatorics.Grid.intL1Norm y : ℝ) := hgt
          have h3_le : (⌊lam₃ * N⌋₊ : ℝ) ≤ lam₃ * N := Nat.floor_le (by positivity)
          linarith
      have hy_ne_x3 : y ≠ x₃ := fun h ↦ by
        rw [h, hx₃] at hy_hi; exact lt_irrefl _ hy_hi
      rw [← tsum_latticeWalk_real_mul]
      exact (latticeWalk d).killedGreen_eq_tsum_step_of_ne hy_notA hy_ne_x3
        (latticeWalk_killedGreenENNReal_ne_top_of_nonempty d hA_ne y x₃))
  have hc0 : c 0 = x₁ := by simp [c, hp0]
  have hclast : c (Fin.last K) = x₂ := by
    dsimp only [c, Fin.val_last]
    rw [show (⟨min (K * s) L, _⟩ : Fin (L + 1)) = Fin.last L from
      Fin.ext (min_eq_right hL_le_Ks)]
    exact hplast
  rw [hc0, hclast] at hchain
  exact hchain

end AnnulusGreenComparison

/-! ### Section 2: Transient `ℓ₁`-Ball Escape Lower Bound -/

section TransientBallEscape

private lemma latticeGreen_pos_of_three_le {d : ℕ} [NeZero d] (hd : 3 ≤ d) (x : Fin d → ℤ) :
    0 < latticeGreen d x := by
  have htr : ProbabilityTheory.Kernel.IsTransientChain (SimpleGraph.latticeGraph d).srwMatrix :=
    (SimpleGraph.isTransientChain_srwMatrix_latticeGraph_iff d).mpr hd
  have heq : latticeGreen d x = (latticeWalk d).killedGreen ∅ x 0 := by
    simpa only [sub_zero] using (latticeWalk_killedGreen_empty_eq_latticeGreen_sub hd x 0).symm
  rw [heq, latticeWalk_killedGreen_empty_eq_greenFun]
  exact (SimpleGraph.latticeGraph d).greenFun_srwMatrix_pos
    (SimpleGraph.connected_latticeGraph d) htr x 0

private lemma exists_outer_escape_half {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    ∃ N₀ ≥ (1 : ℝ), ∀ N ≥ N₀, ∀ y : Fin d → ℤ,
      6 * N ≤ latticeNorm y →
      (1 / 2 : ℝ) ≤ (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k)
          {z | (Combinatorics.Grid.intL1Norm z : ℝ) ≤ N} 0 ω = ⊤} := by
  obtain ⟨R_u, hRu2, huch⟩ := exists_latticeGreen_leading_sandwich hd
  have hc1 : 0 < latticeGreenLeadingConst d := latticeGreenLeadingConst_pos hd
  have hfin_F : {z : Fin d → ℤ | latticeNorm z ≤ R_u}.Finite := finite_setOf_latticeNorm_le d R_u
  set F : Finset (Fin d → ℤ) := hfin_F.toFinset
  have hF_ne : F.Nonempty := ⟨0, hfin_F.mem_toFinset.mpr (by simp; linarith)⟩
  obtain ⟨w_min, _, hw_min⟩ := F.exists_min_image (latticeGreen d) hF_ne
  set g_min : ℝ := latticeGreen d w_min
  have hg_min_pos : 0 < g_min := latticeGreen_pos_of_three_le hd w_min
  set N₀ : ℝ := max (max R_u 1) ((1 / 2 : ℝ) * latticeGreenLeadingConst d / g_min + 1)
  refine ⟨N₀, (le_max_right R_u 1).trans (le_max_left _ _), fun N hN y hy ↦ ?_⟩
  have hNRu : R_u ≤ N := ((le_max_left R_u 1).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N := ((le_max_right R_u 1).trans (le_max_left _ _)).trans hN
  have hN_pos : 0 < N := by linarith
  have hN_gmin : (1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2) ≤ g_min := by
    have hpow : N ≤ N ^ (d - 2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hN1 (by omega : 1 ≤ d - 2)
    have h1 : (1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2) ≤
        (1 / 2 : ℝ) * latticeGreenLeadingConst d / N :=
      div_le_div_of_nonneg_left (by positivity) hN_pos hpow
    have h2 : (1 / 2 : ℝ) * latticeGreenLeadingConst d / g_min ≤ N := by
      linarith [(le_max_right _ _).trans hN]
    have h3 : (1 / 2 : ℝ) * latticeGreenLeadingConst d / N ≤ g_min := by
      rw [div_le_iff₀ hN_pos]; linarith [(div_le_iff₀ hg_min_pos).mp h2]
    exact h1.trans h3
  set BN : Set (Fin d → ℤ) := {z | (Combinatorics.Grid.intL1Norm z : ℝ) ≤ N}
  have hBN_fin : BN.Finite :=
    (Combinatorics.Grid.intL1Ball (0 : Fin d → ℤ) ⌊N⌋₊).finite_toSet.subset
      fun z hz ↦ by
        rw [Finset.mem_coe, Combinatorics.Grid.mem_intL1Ball,
          Combinatorics.Grid.intL1Dist_zero_left]
        exact Nat.le_floor hz
  set Bfin : Finset (Fin d → ℤ) := hBN_fin.toFinset
  have h0_mem : (0 : Fin d → ℤ) ∈ BN := by simp [BN, hN_pos.le]
  have hexp := (latticeWalk d).killedGreen_eq_add_tsum_of_subset (Set.empty_subset BN)
    (latticeWalk_killedGreenENNReal_ne_top_of_three_le hd ∅ y 0)
  rw [Set.sdiff_empty, latticeWalk_killedGreen_empty_eq_latticeGreen_sub hd y 0, sub_zero,
    (latticeWalk d).killedGreen_of_mem_right y h0_mem, zero_add] at hexp
  have htsum : (∑' w : Fin d → ℤ, BN.indicator (fun w ↦
      (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) BN 0) ω = w} *
        (latticeWalk d).killedGreen ∅ w 0) w) =
      ∑ w ∈ Bfin, (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) BN 0) ω = w} *
        latticeGreen d w := by
    rw [tsum_eq_sum (s := Bfin)]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Set.indicator_of_mem (hBN_fin.mem_toFinset.mp hw),
        latticeWalk_killedGreen_empty_eq_latticeGreen_sub hd w 0, sub_zero]
    · intro w hw
      exact Set.indicator_of_notMem (fun h ↦ hw (hBN_fin.mem_toFinset.mpr h)) _
  rw [htsum] at hexp
  have hGw_lo (w : Fin d → ℤ) (hw : w ∈ Bfin) :
      (1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2) ≤ latticeGreen d w := by
    by_cases hwR : R_u ≤ latticeNorm w
    · have hwN : latticeNorm w ≤ N :=
        (latticeNorm_le_intL1Norm w).trans (hBN_fin.mem_toFinset.mp hw)
      exact (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
        (pow_le_pow_left₀ (by linarith) hwN _)).trans (huch w hwR).1
    · exact hN_gmin.trans (hw_min w (hfin_F.mem_toFinset.mpr (le_of_not_ge hwR)))
  have hGy_hi :
      latticeGreen d y ≤ (3 / 2 : ℝ) * latticeGreenLeadingConst d / (6 * N) ^ (d - 2) :=
    (huch y (by linarith)).2.trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _)
        (pow_le_pow_left₀ (by linarith) hy _))
  have hsum_hit : ∑ w ∈ Bfin, (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) BN 0) ω = w} =
      (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤} := by
    let E (w : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
      {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) BN 0) ω = w}
    have hτ := Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (n := 0) BN.to_countable.measurableSet
    have hY : Measurable (stoppedValue (fun k (z : ℕ → Fin d → ℤ) ↦ z k)
        (hittingAfter (fun k z ↦ z k) BN 0)) :=
      (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    have hEm (w : Fin d → ℤ) : MeasurableSet (E w) :=
      (measurableSet_hittingAfter_coord_ne_top BN.to_countable.measurableSet 0).inter
        ((measurableSet_singleton w).preimage hY)
    have hdisj : Set.PairwiseDisjoint (Bfin : Set (Fin d → ℤ)) E := fun w₁ _ w₂ _ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hunion : (⋃ w ∈ Bfin, E w) = {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤} := by
      ext ω; simp only [E, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨_, _, hne, _⟩ ↦ hne, fun hne ↦ ?_⟩
      have hmem : stoppedValue (fun k (z : ℕ → Fin d → ℤ) ↦ z k)
          (hittingAfter (fun k z ↦ z k) BN 0) ω ∈ BN := hittingAfter_mem_set_of_ne_top hne
      exact ⟨stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) BN 0) ω,
        hBN_fin.mem_toFinset.mpr hmem, hne, rfl⟩
    rw [← hunion, measureReal_biUnion_finset hdisj fun w _ ↦ hEm w]
  have hhit_le : (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤} ≤ 1 / 2 := by
    have hmul : (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
          {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤} *
          ((1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2)) ≤
        (3 / 2 : ℝ) * latticeGreenLeadingConst d / (6 * N) ^ (d - 2) := by
      rw [← hsum_hit, Finset.sum_mul]
      calc _ ≤ ∑ w ∈ Bfin, (markovChainLaw (Measure.dirac y) (latticeWalk d)).real
              {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤ ∧
                stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) BN 0) ω = w} *
              latticeGreen d w :=
            Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hGw_lo w hw) measureReal_nonneg
        _ = latticeGreen d y := hexp.symm
        _ ≤ _ := hGy_hi
    have h6ge : (6 : ℝ) ≤ (6 : ℝ) ^ (d - 2) := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (by omega : 1 ≤ d - 2)
    have hpos_fac : 0 < (1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2) := by positivity
    have hrhs_le : (3 / 2 : ℝ) * latticeGreenLeadingConst d / (6 * N) ^ (d - 2) ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2)) := by
      rw [mul_pow,
        show (3 / 2 : ℝ) * latticeGreenLeadingConst d / ((6 : ℝ) ^ (d - 2) * N ^ (d - 2)) =
          (3 / (6 : ℝ) ^ (d - 2)) * ((1 / 2 : ℝ) * latticeGreenLeadingConst d / N ^ (d - 2))
          by ring]
      refine mul_le_mul_of_nonneg_right ?_ hpos_fac.le
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (6 : ℝ) ^ (d - 2))]; linarith
    exact le_of_mul_le_mul_right (hmul.trans hrhs_le) hpos_fac
  have hcompl : {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) BN 0 ω = ⊤} =
      {ω | hittingAfter (fun k z ↦ z k) BN 0 ω ≠ ⊤}ᶜ := by
    ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub
    (measurableSet_hittingAfter_coord_ne_top BN.to_countable.measurableSet 0)]
  linarith

private lemma halfspace_hitBeforeProb_eq {d : ℕ} [NeZero d] (σ : Fin d → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {a b : ℤ} (hab : a < b) (x : Fin d → ℤ)
    (hxa : a < ∑ i : Fin d, σ i * x i) (hxb : ∑ i : Fin d, σ i * x i < b) :
    let φ (y : Fin d → ℤ) : ℤ := ∑ i : Fin d, σ i * y i
    (latticeWalk d).hitBeforeProb {y | b ≤ φ y} {y | φ y ≤ a} x =
      ((φ x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
  intro φ
  set B : Set (Fin d → ℤ) := {y | b ≤ φ y}
  set C : Set (Fin d → ℤ) := {y | φ y ≤ a}
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun y hB hC ↦ by
    have : b ≤ φ y := hB; have : φ y ≤ a := hC; omega
  have hstep_φ (y : Fin d → ℤ) (i : Fin d) :
      φ (y + Pi.single i 1) = φ y + σ i ∧ φ (y - Pi.single i 1) = φ y - σ i := by
    let yp : Fin d → ℤ := y + Pi.single i 1
    let ym : Fin d → ℤ := y - Pi.single i 1
    change φ yp = φ y + σ i ∧ φ ym = φ y - σ i
    constructor
    · dsimp only [φ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, σ j * yp j =
          ∑ j ∈ Finset.univ.erase i, σ j * y j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [yp, hji]
      rw [hrest]; simp [yp]; ring
    · dsimp only [φ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, σ j * ym j =
          ∑ j ∈ Finset.univ.erase i, σ j * y j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [ym, hji]
      rw [hrest]; simp [ym]; ring
  have hσ_sq (i : Fin d) : (σ i : ℝ) ^ 2 = 1 := by
    rcases hσ i with h | h <;> simp [h]
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  let v (y : Fin d → ℤ) : ℝ :=
    if a < φ y ∧ φ y < b then ((b : ℝ) - (φ y : ℝ)) * ((φ y : ℝ) - (a : ℝ)) else 0
  have hv_nn (y : Fin d → ℤ) : 0 ≤ v y := by
    dsimp only [v]; split_ifs with h
    · have h1 : (a : ℝ) < (φ y : ℝ) := by exact_mod_cast h.1
      have h2 : (φ y : ℝ) < (b : ℝ) := by exact_mod_cast h.2
      nlinarith
    · exact le_rfl
  have hv_strip_eq (y : Fin d → ℤ) (hy1 : a ≤ φ y) (hy2 : φ y ≤ b) :
      v y = ((b : ℝ) - (φ y : ℝ)) * ((φ y : ℝ) - (a : ℝ)) := by
    dsimp only [v]
    split_ifs with h
    · rfl
    · rcases eq_or_lt_of_le hy1 with rfl | ha'
      · simp
      · have : φ y = b := by omega
        subst this; simp
  have hmean_fin : ∀ y : Fin d → ℤ, (latticeWalk d).meanSetHittingTime (B ∪ C) y ≠ ⊤ := fun y ↦ by
    have hle := (latticeWalk d).meanSetHittingTime_le_of_superharmonic
      (B ∪ C).to_countable.measurableSet (g := fun z ↦ ENNReal.ofReal (v z))
      Measurable.of_discrete (fun z hz ↦ by
        have hza : a < φ z := by
          by_contra hle; exact hz (Or.inr (not_lt.mp hle))
        have hzb : φ z < b := by
          by_contra hle; exact hz (Or.inl (not_lt.mp hle))
        have hint : Integrable v (latticeWalk d z) := integrable_latticeWalk d v z
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hv_nn),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (integral_nonneg hv_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_latticeWalk_eq_sum_neighborFinset, sum_neighborFinset_latticeGraph_eq_sum_fin]
        have hsum_v : ∑ i : Fin d, (v (z + Pi.single i 1) + v (z - Pi.single i 1)) =
            2 * (d : ℝ) * (((b : ℝ) - (φ z : ℝ)) * ((φ z : ℝ) - (a : ℝ)) - 1) := by
          have hterm (i : Fin d) : v (z + Pi.single i 1) + v (z - Pi.single i 1) =
              2 * (((b : ℝ) - (φ z : ℝ)) * ((φ z : ℝ) - (a : ℝ)) - 1) := by
            obtain ⟨hp, hm⟩ := hstep_φ z i
            have hpm : σ i = 1 ∨ σ i = -1 := hσ i
            rw [hv_strip_eq _ (by omega) (by omega), hv_strip_eq _ (by omega) (by omega),
              hp, hm, Int.cast_add, Int.cast_sub]
            have hsq := hσ_sq i
            linear_combination -2 * hsq
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hsum_v, inv_mul_cancel_left₀ hd_pos.ne', hv_strip_eq z hza.le hzb.le]
        linarith) y
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hhit : ∀ y : Fin d → ℤ, markovChainLaw (Measure.dirac y) (latticeWalk d)
      {ω | hittingAfter (fun k w ↦ w k) (B ∪ C) 0 ω ≠ ⊤} = 1 := fun y ↦
    (latticeWalk d).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
      (B ∪ C).to_countable.measurableSet (hmean_fin y)
  have hab_real : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by linarith
  let u (y : Fin d → ℤ) : ℝ :=
    if b ≤ φ y then 1 else if φ y ≤ a then 0 else ((φ y : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have hu_strip (y : Fin d → ℤ) (hy1 : a ≤ φ y) (hy2 : φ y ≤ b) :
      u y = ((φ y : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
    dsimp only [u]
    split_ifs with h1 h2
    · have : φ y = b := by omega
      subst this; exact (div_self hba_pos.ne').symm
    · have : φ y = a := by omega
      subst this; simp
    · rfl
  have heq := (latticeWalk d).eq_hitBeforeProb_of_bounded
    B.to_countable.measurableSet C.to_countable.measurableSet hBC hhit (u := u)
    Measurable.of_discrete
    ⟨1, fun y ↦ by
      dsimp only [u]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · have hy1 : (a : ℝ) < (φ y : ℝ) := by exact_mod_cast (not_le.mp h2)
        have hy2 : (φ y : ℝ) < (b : ℝ) := by exact_mod_cast (not_le.mp h1)
        rw [abs_of_nonneg (div_nonneg (by linarith) hba_pos.le)]
        exact div_le_one_of_le₀ (by linarith) hba_pos.le⟩
    (fun y hyB ↦ by dsimp only [u]; exact ite_eq_left (show b ≤ φ y from hyB))
    (fun y hyC ↦ by
      have hnb : ¬ b ≤ φ y := fun h ↦ Set.disjoint_left.mp hBC h hyC
      dsimp only [u]; rw [ite_eq_right hnb, ite_eq_left (show φ y ≤ a from hyC)])
    (fun y hy ↦ by
      have hya : a < φ y := by by_contra hle; exact hy (Or.inr (not_lt.mp hle))
      have hyb : φ y < b := by by_contra hle; exact hy (Or.inl (not_lt.mp hle))
      rw [integral_latticeWalk_eq_sum_neighborFinset, sum_neighborFinset_latticeGraph_eq_sum_fin]
      have hsum_u : ∑ i : Fin d, (u (y + Pi.single i 1) + u (y - Pi.single i 1)) =
          2 * (d : ℝ) * (((φ y : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) := by
        have hterm (i : Fin d) : u (y + Pi.single i 1) + u (y - Pi.single i 1) =
            2 * (((φ y : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) := by
          obtain ⟨hp, hm⟩ := hstep_φ y i
          have hpm := hσ i
          rw [hu_strip _ (by omega) (by omega), hu_strip _ (by omega) (by omega),
            hp, hm, Int.cast_add, Int.cast_sub]
          ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_u, inv_mul_cancel_left₀ hd_pos.ne', hu_strip y hya.le hyb.le])
    x
  rw [← heq, hu_strip x hxa.le hxb.le]

/-- **Transient `ℓ₁`-ball escape lower bound**: in any transient dimension `3 ≤ d`,
for every `1 < lam`, there exist `N₀ > 0` and `c ∈ (0, 1)` such that for all `N > N₀` and every
`x` with `intL1Norm x = ⌊lam * N⌋₊`, the probability of never entering the `ℓ₁`-ball of radius `N`
is at least `c`. -/
theorem exists_lattice_escape_l1Ball_lower {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ N₀ > 0, ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ N : ℝ, N₀ < N → ∀ x : Fin d → ℤ,
        Combinatorics.Grid.intL1Norm x = ⌊lam * N⌋₊ →
        c ≤ (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | hittingAfter (fun k z ↦ z k)
            {y | (Combinatorics.Grid.intL1Norm y : ℝ) ≤ N} 0 ω = ⊤} := by
  obtain ⟨M₀, _, houter⟩ := exists_outer_escape_half hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by linarith
  set c : ℝ := min ((lam - 1) / (4 * (6 * (d : ℝ) + lam))) (1 / 2)
  have hc_pos : 0 < c := lt_min (div_pos (by linarith) (by positivity)) (by norm_num)
  have hc_lt1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set N₀ : ℝ := max (max M₀ (2 / (lam - 1))) 4
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
  refine ⟨N₀, hN₀_pos, c, ⟨hc_pos, hc_lt1⟩, fun N hN x hx ↦ ?_⟩
  have hN_M₀ : M₀ ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN).le
  have hN_lam : 2 / (lam - 1) < N := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN
  have hN4 : 4 < N := (le_max_right _ _).trans_lt hN
  have hN_pos : 0 < N := by linarith
  let σ : Fin d → ℤ := fun i ↦ if 0 ≤ x i then 1 else -1
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by dsimp [σ]; split_ifs <;> simp
  let φ (y : Fin d → ℤ) : ℤ := ∑ i : Fin d, σ i * y i
  have hφx : φ x = (Combinatorics.Grid.intL1Norm x : ℤ) := by
    rw [Combinatorics.Grid.natCast_intL1Norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hφ_le_L1 (y : Fin d → ℤ) : φ y ≤ (Combinatorics.Grid.intL1Norm y : ℤ) := by
    rw [Combinatorics.Grid.natCast_intL1Norm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hσ i with h | h <;> rw [h]
    · simpa using le_abs_self (y i)
    · simpa using neg_le_abs (y i)
  set a : ℤ := (⌊N⌋₊ : ℤ)
  set b : ℤ := (⌈6 * (d : ℝ) * N + lam * N⌉₊ : ℤ) + 1
  have h2_lt_lamN : 2 < (lam - 1) * N := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < lam - 1)).mp hN_lam
    linarith
  have hxa : a < φ x := by
    rw [hφx, hx]
    have h1 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN_pos.le
    have h2 : lam * N - 1 < (⌊lam * N⌋₊ : ℝ) := Nat.sub_one_lt_floor (lam * N)
    have h4 : (⌊N⌋₊ : ℝ) < (⌊lam * N⌋₊ : ℝ) := by linarith
    dsimp only [a]; exact_mod_cast h4
  have hxb : φ x < b := by
    rw [hφx, hx]
    have h1 : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
    have h2 : 6 * (d : ℝ) * N + lam * N ≤ (⌈6 * (d : ℝ) * N + lam * N⌉₊ : ℝ) := Nat.le_ceil _
    have h6dN : 0 < 6 * (d : ℝ) * N := by positivity
    have h3 : (⌊lam * N⌋₊ : ℝ) < (⌈6 * (d : ℝ) * N + lam * N⌉₊ : ℝ) + 1 := by linarith
    dsimp only [b]; exact_mod_cast h3
  have hab : a < b := lt_trans hxa hxb
  set B : Set (Fin d → ℤ) := {y | b ≤ φ y}
  set C : Set (Fin d → ℤ) := {y | φ y ≤ a}
  set BN : Set (Fin d → ℤ) := {y | (Combinatorics.Grid.intL1Norm y : ℝ) ≤ N}
  have hBN_sub_C : BN ⊆ C := fun y hy ↦ by
    have h1 : Combinatorics.Grid.intL1Norm y ≤ ⌊N⌋₊ := Nat.le_floor hy
    have h1z : (Combinatorics.Grid.intL1Norm y : ℤ) ≤ a := by dsimp only [a]; exact_mod_cast h1
    exact (hφ_le_L1 y).trans h1z
  have hB_outer : ∀ y ∈ B, 6 * N ≤ latticeNorm y := fun y hyB ↦ by
    have h1 : (b : ℝ) ≤ (φ y : ℝ) := by exact_mod_cast hyB
    have h2 : (φ y : ℝ) ≤ (d : ℝ) * latticeNorm y :=
      (by exact_mod_cast hφ_le_L1 y : (φ y : ℝ) ≤ (Combinatorics.Grid.intL1Norm y : ℝ)).trans
        (intL1Norm_le_mul_latticeNorm y)
    have h3 : 6 * (d : ℝ) * N ≤ (b : ℝ) := by
      have hceil : 6 * (d : ℝ) * N + lam * N ≤ (⌈6 * (d : ℝ) * N + lam * N⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hlamN_nn : 0 ≤ lam * N := by positivity
      dsimp only [b]; push_cast; linarith
    nlinarith
  have hhitB_eq := halfspace_hitBeforeProb_eq σ hσ hab x hxa hxb
  let τB : (ℕ → Fin d → ℤ) → WithTop ℕ := hittingAfter (fun k z ↦ z k) B 0
  let τC : (ℕ → Fin d → ℤ) → WithTop ℕ := hittingAfter (fun k z ↦ z k) C 0
  let D_esc : Set (ℕ → Fin d → ℤ) := {η | hittingAfter (fun k z ↦ z k) BN 0 η = ⊤}
  have hτB : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin d → ℤ)) τB :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) B.to_countable.measurableSet
  have hτC : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin d → ℤ)) τC :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) C.to_countable.measurableSet
  have hA_meas : MeasurableSet[hτB.measurableSpace] (hitBeforeEvent B C) := by
    rw [show hitBeforeEvent B C = {ω | τC ω ≤ τB ω}ᶜ by ext ω; simp [τB, τC]]
    exact (hτC.measurableSet_stopping_time_le hτB).compl
  have hD_meas : MeasurableSet D_esc :=
    (measurableSet_singleton (⊤ : WithTop ℕ)).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        BN.to_countable.measurableSet).measurable'
  have hsub_esc : hitBeforeEvent B C ∩ {ω | τB ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (Fin d → ℤ))^[n]) τB ⁻¹' D_esc ⊆ D_esc := by
    rintro ω ⟨⟨hlt, hne⟩, hshift⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hτB_eq : τB ω = (m : WithTop ℕ) := hm.symm
    have hlt_C : (m : WithTop ℕ) < τC ω := by
      have := mem_hitBeforeEvent_iff.mp hlt; rwa [← hτB_eq]
    have hshift_top : hittingAfter (fun k z ↦ z k) BN 0 ((shift (Fin d → ℤ))^[m] ω) = ⊤ := by
      have hst : stoppedValue (fun n ↦ (shift (Fin d → ℤ))^[n]) τB ω =
          (shift (Fin d → ℤ))^[m] ω := by
        simp only [stoppedValue, hτB_eq]; rfl
      exact hst ▸ hshift
    change hittingAfter (fun k z ↦ z k) BN 0 ω = ⊤
    by_contra hne_BN
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_BN
    have hk_mem : ω k ∈ BN := (ProbabilityTheory.Kernel.hittingAfter_zero_eq_coe_iff.mp hk.symm).2
    by_cases hkm : k < m
    · have hle_C : τC ω ≤ (k : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le k) (hBN_sub_C hk_mem)
      exact not_lt_of_ge hle_C (lt_trans (Nat.cast_lt.mpr hkm) hlt_C)
    · have hle_sh : hittingAfter (fun j z ↦ z j) BN 0 ((shift (Fin d → ℤ))^[m] ω) ≤
          ((k - m : ℕ) : WithTop ℕ) :=
        hittingAfter_le_of_mem (i := k - m) (Nat.zero_le (k - m)) (by
          rw [shift_iterate_apply, Nat.sub_add_cancel (not_lt.mp hkm)]
          exact hk_mem)
      rw [hshift_top] at hle_sh
      exact (WithTop.coe_lt_top (k - m)).not_ge hle_sh
  have hstrong := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac x) (latticeWalk d) hτB hA_meas hD_meas
  have hA_inter : hitBeforeEvent B C ∩ {ω | τB ω ≠ ⊤} = hitBeforeEvent B C :=
    Set.inter_eq_left.mpr fun ω hlt ↦ ne_top_of_lt (mem_hitBeforeEvent_iff.mp hlt)
  have hSM_enn : ENNReal.ofReal (1 / 2) *
        (latticeWalk d).ennrealHitBeforeProb B C x ≤
      markovChainLaw (Measure.dirac x) (latticeWalk d) D_esc := by
    have hmeas_rhs : AEMeasurable
        (fun ω ↦ markovChainLaw (Measure.dirac (stoppedValue (fun n z ↦ z n) τB ω))
          (latticeWalk d) D_esc)
        ((markovChainLaw (Measure.dirac x) (latticeWalk d)).restrict
          (hitBeforeEvent B C ∩ {ω | τB ω ≠ ⊤})) := by
      have hfn : (fun ω ↦ markovChainLaw (Measure.dirac (stoppedValue (fun n z ↦ z n) τB ω))
            (latticeWalk d) D_esc) =
          (fun a ↦ (latticeWalk d).markovChainKernel a D_esc) ∘
            stoppedValue (fun n (z : ℕ → Fin d → ℤ) ↦ z n) τB :=
        funext fun ω ↦ by rw [Function.comp_apply, Kernel.markovChainKernel_apply]
      rw [hfn]
      exact ((latticeWalk d).markovChainKernel.measurable_coe hD_meas |>.comp
        ((Filtration.adapted_piLE.measurable_stoppedValue hτB).mono
          hτB.measurableSpace_le le_rfl)).aemeasurable
    calc ENNReal.ofReal (1 / 2) * (latticeWalk d).ennrealHitBeforeProb B C x
        = ∫⁻ _ in hitBeforeEvent B C ∩ {ω | τB ω ≠ ⊤}, ENNReal.ofReal (1 / 2)
            ∂markovChainLaw (Measure.dirac x) (latticeWalk d) := by
          rw [setLIntegral_const, hA_inter, ProbabilityTheory.Kernel.ennrealHitBeforeProb_def]
      _ ≤ ∫⁻ ω in hitBeforeEvent B C ∩ {ω | τB ω ≠ ⊤},
            markovChainLaw (Measure.dirac (stoppedValue (fun n z ↦ z n) τB ω)) (latticeWalk d) D_esc
            ∂markovChainLaw (Measure.dirac x) (latticeWalk d) := by
          refine setLIntegral_mono_ae hmeas_rhs (ae_of_all _ fun ω hω ↦ ?_)
          have hyB : stoppedValue (fun n z ↦ z n) τB ω ∈ B :=
            hittingAfter_mem_set_of_ne_top hω.2
          have hout := houter N hN_M₀ _ (hB_outer _ hyB)
          rw [measureReal_def] at hout
          exact (ENNReal.ofReal_le_ofReal hout).trans_eq
            (ENNReal.ofReal_toReal (measure_ne_top _ _))
      _ = markovChainLaw (Measure.dirac x) (latticeWalk d)
            (hitBeforeEvent B C ∩ {ω | τB ω ≠ ⊤} ∩
              stoppedValue (fun n ↦ (shift (Fin d → ℤ))^[n]) τB ⁻¹' D_esc) := hstrong.symm
      _ ≤ markovChainLaw (Measure.dirac x) (latticeWalk d) D_esc := measure_mono hsub_esc
  have hSM_real : (1 / 2 : ℝ) * (latticeWalk d).hitBeforeProb B C x ≤
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real D_esc := by
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hSM_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ← ProbabilityTheory.Kernel.hitBeforeProb_eq_toReal_ennrealHitBeforeProb,
      ← measureReal_def] at hto
  have hratio_ge : (lam - 1) / (2 * (6 * (d : ℝ) + lam)) ≤
      ((φ x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
    have hnum_ge : ((lam - 1) / 2) * N ≤ (φ x : ℝ) - (a : ℝ) := by
      have h1 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN_pos.le
      have h2 : lam * N - 1 < (⌊lam * N⌋₊ : ℝ) := Nat.sub_one_lt_floor (lam * N)
      rw [hφx, hx]; dsimp only [a]; push_cast; linarith
    have hab_real : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hden_pos : 0 < (b : ℝ) - (a : ℝ) := by linarith
    have hden_le : (b : ℝ) - (a : ℝ) ≤ (6 * (d : ℝ) + lam) * N := by
      have hceil_lt : (⌈6 * (d : ℝ) * N + lam * N⌉₊ : ℝ) < 6 * (d : ℝ) * N + lam * N + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have ha_gt : N - 1 < (a : ℝ) := by
        dsimp only [a]; push_cast; exact Nat.sub_one_lt_floor N
      dsimp only [b]; push_cast; linarith
    have hnum_nn : 0 ≤ ((lam - 1) / 2) * N := by
      have : 0 ≤ (lam - 1) / 2 := by linarith
      positivity
    calc (lam - 1) / (2 * (6 * (d : ℝ) + lam))
        = (((lam - 1) / 2) * N) / ((6 * (d : ℝ) + lam) * N) := by
          have hpos_d : (0 : ℝ) < 6 * (d : ℝ) + lam := by positivity
          field_simp [hN_pos.ne', hpos_d.ne']
      _ ≤ ((φ x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) :=
          div_le_div₀ (hnum_nn.trans hnum_ge) hnum_ge hden_pos hden_le
  have hpos_d : (0 : ℝ) < 6 * (d : ℝ) + lam := by positivity
  calc c ≤ (lam - 1) / (4 * (6 * (d : ℝ) + lam)) := min_le_left _ _
    _ = (1 / 2 : ℝ) * ((lam - 1) / (2 * (6 * (d : ℝ) + lam))) := by
        field_simp [hpos_d.ne']; norm_num
    _ ≤ (1 / 2 : ℝ) * (latticeWalk d).hitBeforeProb B C x := by
        rw [hhitB_eq]; exact mul_le_mul_of_nonneg_left hratio_ge (by norm_num)
    _ ≤ _ := hSM_real

end TransientBallEscape

/-! ### Section 3: Basic Examples and Low-Dimensional Instantiations -/

section Examples

/-- The first coordinate projection `x ↦ (x 0 : ℝ)` is discrete harmonic on all of `ℤᵈ`
(`[NeZero d]`). -/
theorem isLatticeHarmonicOn_coord (d : ℕ) [NeZero d] :
    IsLatticeHarmonicOn d Set.univ (fun x : Fin d → ℤ ↦ (x 0 : ℝ)) := by
  rw [isLatticeHarmonicOn_iff]
  intro x _
  rw [sum_neighborFinset_latticeGraph_eq_sum_fin]
  have hsum : ∑ i : Fin d,
      ((((x + Pi.single i 1 : Fin d → ℤ) 0 : ℤ) : ℝ) +
        (((x - Pi.single i 1 : Fin d → ℤ) 0 : ℤ) : ℝ)) =
      2 * (d : ℝ) * (x 0 : ℝ) := by
    have hterm (i : Fin d) :
        ((((x + Pi.single i 1 : Fin d → ℤ) 0 : ℤ) : ℝ) +
          (((x - Pi.single i 1 : Fin d → ℤ) 0 : ℤ) : ℝ)) = 2 * (x 0 : ℝ) := by
      by_cases hi : i = 0
      · subst hi; simp; ring
      · simp [Ne.symm hi]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  rw [hsum, inv_mul_cancel_left₀ hd_pos.ne']

/-- The quadratic function `x ↦ (x 0 : ℝ) ^ 2` is not discrete harmonic on `{0}` in any dimension
`d ≥ 1` (`[NeZero d]`). -/
theorem not_isLatticeHarmonicOn_sq_zero (d : ℕ) [NeZero d] :
    ¬ IsLatticeHarmonicOn d {(0 : Fin d → ℤ)} (fun x : Fin d → ℤ ↦ (x 0 : ℝ) ^ 2) := by
  intro h
  have h0 := (isLatticeHarmonicOn_iff d _ _).mp h 0 rfl
  rw [sum_neighborFinset_latticeGraph_eq_sum_fin] at h0
  have hsum : ∑ i : Fin d,
      (((((0 : Fin d → ℤ) + Pi.single i 1 : Fin d → ℤ) 0 : ℤ) : ℝ) ^ 2 +
        ((((0 : Fin d → ℤ) - Pi.single i 1 : Fin d → ℤ) 0 : ℤ) : ℝ) ^ 2) = 2 := by
    rw [Finset.sum_eq_single (0 : Fin d)]
    · norm_num
    · intro i _ hi; simp [Ne.symm hi]
    · intro hi; exact (hi (Finset.mem_univ 0)).elim
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  rw [hsum] at h0
  simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  have hpos : (0 : ℝ) < (2 * (d : ℝ))⁻¹ * 2 := by positivity
  linarith

/-- Instantiation of `exists_lattice_harnack_ball` in dimension `d = 2`. -/
theorem exists_lattice_harnack_ball_two :
    ∃ R₀ > 0, ∃ c_H ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R ≥ R₀, ∀ x₀ : Fin 2 → ℤ, ∀ u : (Fin 2 → ℤ) → ℝ,
        (∀ y, latticeNorm (y - x₀) ≤ 26 * R + 1 → 0 ≤ u y) →
        IsLatticeHarmonicOn 2 {y | latticeNorm (y - x₀) ≤ 26 * R} u →
        ∀ x₁ x₂ : Fin 2 → ℤ,
          latticeNorm (x₁ - x₀) ≤ R →
          latticeNorm (x₂ - x₀) ≤ R →
          c_H * u x₂ ≤ u x₁ :=
  exists_lattice_harnack_ball (d := 2) le_rfl

/-- Instantiation of `exists_lattice_harnack_ball` in dimension `d = 3`. -/
theorem exists_lattice_harnack_ball_three :
    ∃ R₀ > 0, ∃ c_H ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R ≥ R₀, ∀ x₀ : Fin 3 → ℤ, ∀ u : (Fin 3 → ℤ) → ℝ,
        (∀ y, latticeNorm (y - x₀) ≤ 26 * R + 1 → 0 ≤ u y) →
        IsLatticeHarmonicOn 3 {y | latticeNorm (y - x₀) ≤ 26 * R} u →
        ∀ x₁ x₂ : Fin 3 → ℤ,
          latticeNorm (x₁ - x₀) ≤ R →
          latticeNorm (x₂ - x₀) ≤ R →
          c_H * u x₂ ≤ u x₁ :=
  exists_lattice_harnack_ball (d := 3) (by decide)

end Examples

end ProbabilityTheory
