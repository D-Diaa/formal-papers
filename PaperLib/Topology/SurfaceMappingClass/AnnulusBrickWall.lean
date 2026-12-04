module

public import PaperLib.Topology.SurfaceMappingClass.BrickWall

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Segment

/-!
# Brick-Wall Separation on the Closed Annulus

Combinatorial cyclic brick-wall separation on closed annuli `{z : ℂ | r₁ ≤ ‖z‖ ≤ r₂}`:

- `TopologicalSpace.exists_jordanCurve_annulus_disjoint`: given compact `B, T, K ⊆ ℂ` with
  `sphere 0 r₁ ⊆ B`, `sphere 0 r₂ ⊆ T`, `Disjoint B (T ∪ K)`, constructs a Jordan curve
  `Γ ⊆ openAnnulus r₁ r₂` disjoint from `B ∪ T ∪ K` enclosing `closedBall 0 r₁`.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

section AnnulusBrickWall

private def cycCell (r₁ r₂ : ℝ) (N : ℕ) (j r : Fin (2 * N)) : Set ℂ :=
  annulusMap r₁ r₂ ''
    {z : ℂ | z.re ∈ Icc ((j.val : ℝ) / (2 * N)) (((j.val : ℝ) + 1) / (2 * N)) ∧
             z.im ∈ Icc ((r.val : ℝ) / (2 * N)) (((r.val : ℝ) + 1) / (2 * N))}

private def cycBrickId (N j r : ℕ) : ℕ :=
  if r % 2 = 0 then j / 2 else ((j + 1) % (2 * N)) / 2

private lemma cycBrickId_interior_eq {N : ℕ} (hN : 2 ≤ N) (k r : ℕ) (hk : k < 2 * N)
    (hr : 0 < r) :
    cycBrickId N ((k + 2 * N - 1) % (2 * N)) (r - 1) = cycBrickId N k (r - 1) ∨
    cycBrickId N ((k + 2 * N - 1) % (2 * N)) r = cycBrickId N k r := by
  have hprev : (k + 2 * N - 1) % (2 * N) = if k = 0 then 2 * N - 1 else k - 1 := by
    split_ifs with hk0
    · subst hk0; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show k + 2 * N - 1 = (k - 1) + 2 * N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hodd : ∀ m, m % 2 ≠ 0 → k % 2 = 0 →
      cycBrickId N ((k + 2 * N - 1) % (2 * N)) m = cycBrickId N k m := by
    intro m hm hke; simp only [cycBrickId, hm, ↓reduceIte, hprev]
    split_ifs with hk0
    · subst hk0
      rw [show 2 * N - 1 + 1 = 2 * N by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    · rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]; omega
  have heven : ∀ m, m % 2 = 0 → k % 2 ≠ 0 →
      cycBrickId N ((k + 2 * N - 1) % (2 * N)) m = cycBrickId N k m := by
    intro m hm hko; simp only [cycBrickId, hm, ↓reduceIte, hprev]
    rw [show (if k = 0 then 2 * N - 1 else k - 1) = k - 1 by simp [show k ≠ 0 by omega]]; omega
  by_cases hre : r % 2 = 0 <;> by_cases hke : k % 2 = 0
  · exact Or.inl (hodd (r - 1) (by omega) hke)
  · exact Or.inr (heven r hre hke)
  · exact Or.inr (hodd r hre hke)
  · exact Or.inl (heven (r - 1) (by omega) hke)

private def cycBrick (r₁ r₂ : ℝ) (N : ℕ) (j r : Fin (2 * N)) : Set ℂ :=
  ⋃ (j' : Fin (2 * N)) (_ : cycBrickId N j'.val r.val = cycBrickId N j.val r.val),
    cycCell r₁ r₂ N j' r

private lemma cycCell_subset_cycBrick (r₁ r₂ : ℝ) (N : ℕ) (j r : Fin (2 * N)) :
    cycCell r₁ r₂ N j r ⊆ cycBrick r₁ r₂ N j r :=
  Set.subset_iUnion₂ (s := fun j' _ ↦ cycCell r₁ r₂ N j' r) j rfl

private lemma cycBrickId_eq_cases {N : ℕ} (_hN : 2 ≤ N) {j₁ j₂ : Fin (2 * N)} {r : ℕ}
    (h : cycBrickId N j₁.val r = cycBrickId N j₂.val r) :
    j₁ = j₂ ∨ (j₁.val + 1) % (2 * N) = j₂.val ∨
      (j₂.val + 1) % (2 * N) = j₁.val := by
  unfold cycBrickId at h
  split_ifs at h with hr
  · by_cases heq : j₁.val = j₂.val
    · exact Or.inl (Fin.ext heq)
    · have hdiff : j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val := by omega
      rcases hdiff with h1 | h2
      · right; left; rw [h1]; exact Nat.mod_eq_of_lt j₂.isLt
      · right; right; rw [h2]; exact Nat.mod_eq_of_lt j₁.isLt
  · by_cases heq : j₁.val = j₂.val
    · exact Or.inl (Fin.ext heq)
    · have h1 : j₁.val < 2 * N := j₁.isLt
      have h2 : j₂.val < 2 * N := j₂.isLt
      by_cases hj1 : j₁.val + 1 = 2 * N
      · rw [hj1, Nat.mod_self] at h
        have hj2_lt : j₂.val + 1 < 2 * N := by omega
        rw [Nat.mod_eq_of_lt hj2_lt] at h
        right; left; rw [hj1, Nat.mod_self]; omega
      · by_cases hj2 : j₂.val + 1 = 2 * N
        · rw [hj2, Nat.mod_self] at h
          have hj1_lt : j₁.val + 1 < 2 * N := by omega
          rw [Nat.mod_eq_of_lt hj1_lt] at h
          right; right; rw [hj2, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          have hdiff : j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val := by omega
          rcases hdiff with ha | hb
          · right; left; rw [ha]; exact Nat.mod_eq_of_lt j₂.isLt
          · right; right; rw [hb]; exact Nat.mod_eq_of_lt j₁.isLt

private lemma dist_le_of_mem_cycBrick {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {N : ℕ} (hN : 2 ≤ N) {j r : Fin (2 * N)} {z w : ℂ}
    (hz : z ∈ cycBrick r₁ r₂ N j r) (hw : w ∈ cycBrick r₁ r₂ N j r) :
    dist z w ≤ (4 * π * r₂) / (N : ℝ) + (r₂ - r₁) / (2 * N : ℝ) := by
  simp only [cycBrick, mem_iUnion] at hz hw
  obtain ⟨j₁, hj₁, z₁, hz₁, rfl⟩ := hz
  obtain ⟨j₂, hj₂, w₂, hw₂, rfl⟩ := hw
  have hNpos : (0 : ℝ) < 2 * N := by positivity
  have hz₁_im : z₁.im ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_trans (by positivity) hz₁.2.1, le_trans hz₁.2.2 ?_⟩
    rw [div_le_one hNpos]; exact_mod_cast (by omega : r.val + 1 ≤ 2 * N)
  have him_diff : |z₁.im - w₂.im| ≤ 1 / (2 * N : ℝ) := by
    rw [abs_le]; constructor
    · calc -(1 / (2 * N : ℝ)) = ((r.val : ℝ) - ((r.val : ℝ) + 1)) / (2 * N) := by ring
        _ = (r.val : ℝ) / (2 * N) - ((r.val : ℝ) + 1) / (2 * N) := sub_div _ _ _
        _ ≤ z₁.im - w₂.im := by linarith [hz₁.2.1, hw₂.2.2]
    · calc z₁.im - w₂.im ≤ ((r.val : ℝ) + 1) / (2 * N) - (r.val : ℝ) / (2 * N) := by
            linarith [hz₁.2.2, hw₂.2.1]
        _ = ((r.val : ℝ) + 1 - (r.val : ℝ)) / (2 * N) := (sub_div _ _ _).symm
        _ = 1 / (2 * N : ℝ) := by ring
  have hstep : ∀ {a b : Fin (2 * N)} {u v : ℝ},
      u ∈ Icc ((a.val : ℝ) / (2 * N)) (((a.val : ℝ) + 1) / (2 * N)) →
      v ∈ Icc ((b.val : ℝ) / (2 * N)) (((b.val : ℝ) + 1) / (2 * N)) →
      (a.val + 1) % (2 * N) = b.val → ∃ m : ℤ, |u - (v + (m : ℝ))| ≤ 1 / (N : ℝ) := by
    intro a b u v hu hv hab
    have hhalf : 1 / (2 * N : ℝ) + 1 / (2 * N : ℝ) = 1 / (N : ℝ) := by field_simp; ring
    by_cases hwrap : a.val + 1 = 2 * N
    · have hb0 : b.val = 0 := by rw [hwrap, Nat.mod_self] at hab; exact hab.symm
      refine ⟨1, abs_le.mpr ?_⟩
      have ha1 : ((a.val : ℝ) + 1) / (2 * N) = 1 := by
        rw [show (a.val : ℝ) + 1 = (2 * N : ℝ) by exact_mod_cast hwrap, div_self hNpos.ne']
      have ha0 : (a.val : ℝ) / (2 * N) = 1 - 1 / (2 * N : ℝ) := by
        have h1 : (a.val : ℝ) + 1 = (2 * N : ℝ) := by exact_mod_cast hwrap
        rw [show (a.val : ℝ) = (2 * N : ℝ) - 1 by linarith]; field_simp
      rw [hb0] at hv; simp only [Nat.cast_zero, zero_div, zero_add] at hv
      rw [ha0, ha1] at hu; push_cast; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hhalf]
    · have hbeq : (b.val : ℝ) = (a.val : ℝ) + 1 := by
        exact_mod_cast (by rw [Nat.mod_eq_of_lt (by omega)] at hab; exact hab.symm)
      refine ⟨0, abs_le.mpr ?_⟩
      have hdiff1 : (a.val : ℝ) / (2 * N) - ((b.val : ℝ) + 1) / (2 * N) = -(1 / (N : ℝ)) := by
        rw [hbeq]; field_simp; ring
      have hdiff2 : ((a.val : ℝ) + 1) / (2 * N) - (b.val : ℝ) / (2 * N) = 0 := by
        rw [hbeq]; ring
      have hNnonneg : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      push_cast; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hdiff1, hdiff2, hNnonneg]
  have hex_shift : ∃ m : ℤ, |z₁.re - (w₂ + (m : ℝ)).re| ≤ 1 / (N : ℝ) := by
    rcases cycBrickId_eq_cases hN (hj₁.trans hj₂.symm) with rfl | h12 | h21
    · refine ⟨0, ?_⟩
      simp only [Int.cast_zero, Complex.ofReal_zero, add_zero, abs_le]
      have hdiff : ((j₁.val : ℝ) + 1) / (2 * N) - (j₁.val : ℝ) / (2 * N) = 1 / (2 * N : ℝ) := by
        field_simp; ring
      have hle : 1 / (2 * N : ℝ) ≤ 1 / (N : ℝ) := by
        have : 1 / (2 * N : ℝ) + 1 / (2 * N : ℝ) = 1 / (N : ℝ) := by field_simp; ring
        have : (0 : ℝ) ≤ 1 / (2 * N : ℝ) := by positivity
        linarith
      constructor <;> linarith [hz₁.1.1, hz₁.1.2, hw₂.1.1, hw₂.1.2, hdiff, hle]
    · obtain ⟨m, hm⟩ := hstep hz₁.1 hw₂.1 h12
      exact ⟨m, by simpa only [add_re, ofReal_re] using hm⟩
    · obtain ⟨m, hm⟩ := hstep hw₂.1 hz₁.1 h21
      refine ⟨-m, ?_⟩
      have h1 : z₁.re - (w₂ + ((-m : ℤ) : ℝ)).re = -(w₂.re - (z₁.re + (m : ℝ))) := by
        simp only [Int.cast_neg, Complex.ofReal_neg, add_re, neg_re, ofReal_re]; ring
      rw [h1, abs_neg]; exact hm
  obtain ⟨m, hm⟩ := hex_shift
  rw [← annulusMap_add_int r₁ r₂ w₂ m]
  have hd := dist_annulusMap_le hr₁ hr₁₂ (z := z₁) (w := w₂ + (m : ℝ)) hz₁_im
  have him' : (w₂ + (m : ℝ)).im = w₂.im := by simp
  rw [him'] at hd
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have h1 : (4 * π * r₂) * |z₁.re - (w₂ + (m : ℝ)).re| ≤
      (4 * π * r₂) / (N : ℝ) := by
    calc (4 * π * r₂) * |z₁.re - (w₂ + (m : ℝ)).re|
        ≤ (4 * π * r₂) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (4 * π * r₂) / (N : ℝ) := by ring
  have h2 : (r₂ - r₁) * |z₁.im - w₂.im| ≤ (r₂ - r₁) / (2 * N : ℝ) := by
    calc (r₂ - r₁) * |z₁.im - w₂.im|
        ≤ (r₂ - r₁) * (1 / (2 * N : ℝ)) :=
          mul_le_mul_of_nonneg_left him_diff (by linarith)
      _ = (r₂ - r₁) / (2 * N : ℝ) := by ring
  linarith

private def cycCellAdj {N : ℕ} (p q : Fin (2 * N) × Fin (2 * N)) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ ((p.1.val + 1) % (2 * N) = q.1.val ∨ (q.1.val + 1) % (2 * N) = p.1.val))

private lemma cycCellAdj_symm {N : ℕ} {p q : Fin (2 * N) × Fin (2 * N)}
    (h : cycCellAdj p q) : cycCellAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private def cycDx (N k₁ k₂ : ℕ) : ℤ :=
  if k₂ = k₁ + 1 then 1
  else if k₁ = k₂ + 1 then -1
  else if k₁ = 2 * N - 1 ∧ k₂ = 0 then 1
  else if k₁ = 0 ∧ k₂ = 2 * N - 1 then -1
  else 0

private lemma cycDx_of_succ {N k₁ k₂ : ℕ} (hN : 2 ≤ N) (hk₁ : k₁ < 2 * N)
    (h1 : (k₁ + 1) % (2 * N) = k₂) : cycDx N k₁ k₂ = 1 := by
  unfold cycDx
  by_cases htop : k₁ + 1 = 2 * N
  · have hk2 : k₂ = 0 := by rw [htop, Nat.mod_self] at h1; exact h1.symm
    have hk1' : k₁ = 2 * N - 1 := by omega
    simp [hk1', hk2, show ¬ (2 * N - 1 = 0 + 1) by omega]
  · have hk2 : k₂ = k₁ + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    simp [hk2]

private lemma cycDx_of_pred {N k₁ k₂ : ℕ} (hN : 2 ≤ N) (hk₂ : k₂ < 2 * N)
    (h1 : (k₂ + 1) % (2 * N) = k₁) : cycDx N k₁ k₂ = -1 := by
  unfold cycDx
  by_cases htop : k₂ + 1 = 2 * N
  · have hk1 : k₁ = 0 := by rw [htop, Nat.mod_self] at h1; exact h1.symm
    have hk2' : k₂ = 2 * N - 1 := by omega
    simp [hk1, hk2', show ¬ (2 * N - 1 = 0 + 1) by omega,
      show ¬ (0 = 2 * N - 1 ∧ 2 * N - 1 = 0) by omega]
  · have hk1 : k₁ = k₂ + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    simp [hk1, show ¬ (k₂ = k₂ + 1 + 1) by omega]

private lemma cycDx_of_eq {N k₁ k₂ : ℕ} (hN : 2 ≤ N) (heq : k₁ = k₂) :
    cycDx N k₁ k₂ = 0 := by
  subst heq; unfold cycDx
  simp [show ¬ (k₁ = 2 * N - 1 ∧ k₁ = 0) by omega,
    show ¬ (k₁ = 0 ∧ k₁ = 2 * N - 1) by omega]

private def cycWrap (N k₁ k₂ : ℕ) : ℤ :=
  if k₁ = 2 * N - 1 ∧ k₂ = 0 then 1
  else if k₁ = 0 ∧ k₂ = 2 * N - 1 then -1
  else 0

private lemma cycDx_eq_sub_add_wrap {N : ℕ} (hN : 2 ≤ N) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < 2 * N) (hk₂ : k₂ < 2 * N)
    (hadj : k₁ = k₂ ∨ (k₁ + 1) % (2 * N) = k₂ ∨ (k₂ + 1) % (2 * N) = k₁) :
    (k₁ : ℤ) + cycDx N k₁ k₂ = (k₂ : ℤ) + cycWrap N k₁ k₂ * (2 * (N : ℤ)) := by
  unfold cycDx cycWrap
  rcases hadj with rfl | h12 | h21
  · simp [show ¬ (k₁ = 2 * N - 1 ∧ k₁ = 0) by omega,
      show ¬ (k₁ = 0 ∧ k₁ = 2 * N - 1) by omega]
  · by_cases htop : k₁ + 1 = 2 * N
    · have hk20 : k₂ = 0 := by rw [htop, Nat.mod_self] at h12; exact h12.symm
      have hk1 : k₁ = 2 * N - 1 := by omega
      subst hk20
      simp only [hk1, show ¬ (0 = 2 * N - 1 + 1) by omega, show ¬ (2 * N - 1 = 0 + 1) by omega,
        and_self, ↓reduceIte]
      omega
    · have hk2 : k₂ = k₁ + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at h12; exact h12.symm
      subst hk2
      simp only [↓reduceIte, show ¬ (k₁ = 2 * N - 1 ∧ k₁ + 1 = 0) by omega,
        show ¬ (k₁ = 0 ∧ k₁ + 1 = 2 * N - 1) by omega]
      omega
  · by_cases htop : k₂ + 1 = 2 * N
    · have hk10 : k₁ = 0 := by rw [htop, Nat.mod_self] at h21; exact h21.symm
      have hk2 : k₂ = 2 * N - 1 := by omega
      subst hk10
      simp only [hk2, show ¬ (2 * N - 1 = 0 + 1) by omega, show ¬ (0 = 2 * N - 1 + 1) by omega,
        show ¬ (0 = 2 * N - 1 ∧ 2 * N - 1 = 0) by omega, and_self, ↓reduceIte]
      omega
    · have hk1 : k₁ = k₂ + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at h21; exact h21.symm
      subst hk1
      simp only [show ¬ (k₂ = k₂ + 1 + 1) by omega, ↓reduceIte,
        show ¬ (k₂ + 1 = 2 * N - 1 ∧ k₂ = 0) by omega,
        show ¬ (k₂ + 1 = 0 ∧ k₂ = 2 * N - 1) by omega]
      omega

private def cycBoundaryGraph (N : ℕ) (col : Fin (2 * N) → Fin (2 * N) → Bool) :
    SimpleGraph (Fin (2 * N) × Fin (2 * N + 1)) where
  Adj p q :=
    (p.2 = q.2 ∧ ∃ (hr0 : 0 < p.2.val) (hrM : p.2.val < 2 * N),
      ((p.1.val + 1) % (2 * N) = q.1.val ∧
        col p.1 ⟨p.2.val - 1, by omega⟩ ≠ col p.1 ⟨p.2.val, hrM⟩) ∨
      ((q.1.val + 1) % (2 * N) = p.1.val ∧
        col q.1 ⟨p.2.val - 1, by omega⟩ ≠ col q.1 ⟨p.2.val, hrM⟩)) ∨
    (p.1 = q.1 ∧
      ((∃ (hr : p.2.val < 2 * N), q.2.val = p.2.val + 1 ∧
        col ⟨(p.1.val + 2 * N - 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ ⟨p.2.val, hr⟩ ≠
        col p.1 ⟨p.2.val, hr⟩) ∨
       (∃ (hr : q.2.val < 2 * N), p.2.val = q.2.val + 1 ∧
        col ⟨(p.1.val + 2 * N - 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ ⟨q.2.val, hr⟩ ≠
        col p.1 ⟨q.2.val, hr⟩)))
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨hy, hr0, hrM, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩ |
                  ⟨hx, ⟨hr, hq, hc⟩ | ⟨hr, hp, hc⟩⟩
    · exact Or.inl ⟨hy.symm, hy ▸ hr0, hy ▸ hrM, Or.inr ⟨h1, by simpa [hy] using hc⟩⟩
    · exact Or.inl ⟨hy.symm, hy ▸ hr0, hy ▸ hrM, Or.inl ⟨h1, by simpa [hy] using hc⟩⟩
    · exact Or.inr ⟨hx.symm, Or.inr ⟨hr, hq, by simpa [hx] using hc⟩⟩
    · exact Or.inr ⟨hx.symm, Or.inl ⟨hr, hp, by simpa [hx] using hc⟩⟩⟩
  loopless := ⟨fun p h ↦ by
    have hp1 : p.1.val < 2 * N := p.1.isLt
    rcases h with ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
      ⟨_, ⟨_, hq, _⟩ | ⟨_, hp, _⟩⟩
    · by_cases htop : p.1.val + 1 = 2 * N
      · rw [htop, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases htop : p.1.val + 1 = 2 * N
      · rw [htop, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · omega
    · omega⟩

private lemma cycBoundaryGraph_deg_bot_top {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (cycBoundaryGraph N col).Adj]
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false)
    (k : Fin (2 * N)) (r : Fin (2 * N + 1)) (hr : r.val = 0 ∨ r.val = 2 * N) :
    (cycBoundaryGraph N col).degree (k, r) = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext q
  simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
  intro hq
  rcases hq with ⟨_, hr0, hrM, _⟩ | ⟨_, ⟨hr', _, hc⟩ | ⟨hr', hp1, hc⟩⟩
  · dsimp at hr0 hrM; omega
  · have hr0 : r.val = 0 := by dsimp at hr'; omega
    have h1 : (⟨r.val, hr'⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := Fin.ext hr0
    rw [h1] at hc
    exact hc ((hbot _).trans (hbot _).symm)
  · have hq1 : q.2.val = 2 * N - 1 := by dsimp at hr' hp1; omega
    have h1 : (⟨q.2.val, hr'⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := Fin.ext hq1
    rw [h1] at hc
    exact hc ((htop _).trans (htop _).symm)

private lemma cycBoundaryGraph_deg_zero_or_two {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (cycBoundaryGraph N col).Adj]
    (hbrick : ∀ {j₁ j₂ r : Fin (2 * N)},
      cycBrickId N j₁.val r.val = cycBrickId N j₂.val r.val → col j₁ r = col j₂ r)
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false)
    (v : Fin (2 * N) × Fin (2 * N + 1)) :
    (cycBoundaryGraph N col).degree v = 0 ∨ (cycBoundaryGraph N col).degree v = 2 := by
  rcases v with ⟨k, r⟩
  by_cases hr : r.val = 0 ∨ r.val = 2 * N
  · exact Or.inl (cycBoundaryGraph_deg_bot_top hN col hbot htop k r hr)
  · have hr0 : 0 < r.val := by omega
    have hrM : r.val < 2 * N := by omega
    let jL : Fin (2 * N) := ⟨(k.val + 2 * N - 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
    let jR : Fin (2 * N) := ⟨(k.val + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
    have hjL_succ : (jL.val + 1) % (2 * N) = k.val := by
      dsimp [jL]
      by_cases hk0 : k.val = 0
      · have h1 : (k.val + 2 * N - 1) % (2 * N) = 2 * N - 1 := by
          rw [hk0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show 2 * N - 1 + 1 = 2 * N by omega, Nat.mod_self, hk0]
      · have h1 : (k.val + 2 * N - 1) % (2 * N) = k.val - 1 := by
          have : k.val + 2 * N - 1 = (k.val - 1) + 2 * N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
    have hjL_ne_k : jL.val ≠ k.val := by
      intro heq; dsimp [jL] at heq
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · have : k.val + 2 * N - 1 = (k.val - 1) + 2 * N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hjR_ne_k : jR.val ≠ k.val := by
      intro heq; dsimp [jR] at heq
      by_cases htop' : k.val + 1 = 2 * N
      · rw [htop', Nat.mod_self] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hjL_ne_jR : jL.val ≠ jR.val := by
      intro heq; dsimp [jL, jR] at heq
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · have h1 : (k.val + 2 * N - 1) % (2 * N) = k.val - 1 := by
          have : k.val + 2 * N - 1 = (k.val - 1) + 2 * N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at heq
        by_cases htop' : k.val + 1 = 2 * N
        · rw [htop', Nat.mod_self] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    let pL : Fin (2 * N) × Fin (2 * N + 1) := (jL, r)
    let pR : Fin (2 * N) × Fin (2 * N + 1) := (jR, r)
    let pD : Fin (2 * N) × Fin (2 * N + 1) := (k, ⟨r.val - 1, by omega⟩)
    let pU : Fin (2 * N) × Fin (2 * N + 1) := (k, ⟨r.val + 1, by omega⟩)
    have hnb : (cycBoundaryGraph N col).neighborFinset (k, r) =
        ({pL, pR, pD, pU} : Finset _).filter ((cycBoundaryGraph N col).Adj (k, r)) := by
      ext q
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, iff_and_self]
      intro hq
      rcases hq with ⟨hy, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
        ⟨hx, ⟨_, hq2, _⟩ | ⟨_, hp2, _⟩⟩
      · exact Or.inr (Or.inl (Prod.ext (Fin.ext h1.symm) hy.symm))
      · have hqjL : q.1 = jL := by
          apply Fin.ext; dsimp [jL]
          by_cases hqtop : q.1.val + 1 = 2 * N
          · have hk0 : k.val = 0 := by rw [hqtop, Nat.mod_self] at h1; exact h1.symm
            rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have hk1 : k.val = q.1.val + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
            have : k.val + 2 * N - 1 = q.1.val + 2 * N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt q.1.isLt]
        exact Or.inl (Prod.ext hqjL hy.symm)
      · exact Or.inr (Or.inr (Or.inr (Prod.ext hx.symm (Fin.ext hq2))))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hx.symm
          (Fin.ext (by dsimp [pD] at hp2 ⊢; omega)))))
    have hneLR : pL ≠ pR := fun h ↦ hjL_ne_jR (congrArg (fun p ↦ p.1.val) h)
    have hneLD : pL ≠ pD := fun h ↦ hjL_ne_k (congrArg (fun p ↦ p.1.val) h)
    have hneLU : pL ≠ pU := fun h ↦ hjL_ne_k (congrArg (fun p ↦ p.1.val) h)
    have hneRD : pR ≠ pD := fun h ↦ hjR_ne_k (congrArg (fun p ↦ p.1.val) h)
    have hneRU : pR ≠ pU := fun h ↦ hjR_ne_k (congrArg (fun p ↦ p.1.val) h)
    have hneDU : pD ≠ pU := fun h ↦ by
      have := congrArg (fun p ↦ p.2.val) h; dsimp [pD, pU] at this; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      card_filter_four_distinct _ hneLR hneLD hneLU hneRD hneRU hneDU]
    let cBL := col jL ⟨r.val - 1, by omega⟩
    let cBR := col k ⟨r.val - 1, by omega⟩
    let cTL := col jL ⟨r.val, hrM⟩
    let cTR := col k ⟨r.val, hrM⟩
    have hL_iff : (cycBoundaryGraph N col).Adj (k, r) pL ↔ cBL ≠ cTL := by
      constructor
      · rintro (⟨_, _, _, ⟨h1, _⟩ | ⟨_, hc⟩⟩ | ⟨hx, _⟩)
        · exact absurd h1.symm hjL_ne_jR
        · exact hc
        · exact absurd (congrArg Fin.val hx).symm hjL_ne_k
      · intro hc; exact Or.inl ⟨rfl, hr0, hrM, Or.inr ⟨hjL_succ, hc⟩⟩
    have hR_iff : (cycBoundaryGraph N col).Adj (k, r) pR ↔ cBR ≠ cTR := by
      constructor
      · rintro (⟨_, _, _, ⟨_, hc⟩ | ⟨h1, _⟩⟩ | ⟨hx, _⟩)
        · exact hc
        · have hjR_eq_jL : jR.val = jL.val := by
            have hklt := k.isLt
            have : (jR.val + 1) % (2 * N) = k.val := h1
            dsimp [jR, jL] at this ⊢
            by_cases htop' : k.val + 1 = 2 * N
            · rw [htop', Nat.mod_self] at this
              rw [Nat.mod_eq_of_lt (by omega)] at this; omega
            · have hinner : (k.val + 1) % (2 * N) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hinner] at this
              by_cases htop2 : k.val + 2 = 2 * N
              · rw [show k.val + 1 + 1 = 2 * N by omega, Nat.mod_self] at this; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
          exact absurd hjR_eq_jL.symm hjL_ne_jR
        · exact absurd (congrArg Fin.val hx).symm hjR_ne_k
      · intro hc; exact Or.inl ⟨rfl, hr0, hrM, Or.inl ⟨rfl, hc⟩⟩
    have hD_iff : (cycBoundaryGraph N col).Adj (k, r) pD ↔ cBL ≠ cBR := by
      constructor
      · rintro (⟨hy, _⟩ | ⟨_, ⟨_, hq2, _⟩ | ⟨_, _, hc⟩⟩)
        · dsimp [pD] at hy; have := congrArg Fin.val hy; dsimp at this; omega
        · dsimp [pD] at hq2; omega
        · exact hc
      · intro hc
        exact Or.inr ⟨rfl, Or.inr ⟨by dsimp [pD]; omega, by dsimp [pD]; omega, hc⟩⟩
    have hU_iff : (cycBoundaryGraph N col).Adj (k, r) pU ↔ cTL ≠ cTR := by
      constructor
      · rintro (⟨hy, _⟩ | ⟨_, ⟨_, _, hc⟩ | ⟨_, hp2, _⟩⟩)
        · dsimp [pU] at hy; have := congrArg Fin.val hy; dsimp at this; omega
        · exact hc
        · dsimp [pU] at hp2; omega
      · intro hc; exact Or.inr ⟨rfl, Or.inl ⟨hrM, by dsimp [pU], hc⟩⟩
    simp only [hL_iff, hR_iff, hD_iff, hU_iff]
    have hbr : cBL = cBR ∨ cTL = cTR := by
      rcases cycBrickId_interior_eq hN k.val r.val k.isLt hr0 with h1 | h2
      · exact Or.inl (hbrick h1)
      · exact Or.inr (hbrick h2)
    exact bool_four_deg_zero_or_two cBL cBR cTL cTR hbr

private def cycWrapPred (N : ℕ) (hN : 2 ≤ N)
    (e : Sym2 (Fin (2 * N) × Fin (2 * N + 1))) : Prop :=
  ∃ r : Fin (2 * N + 1), e = s((⟨2 * N - 1, by omega⟩, r), (⟨0, by omega⟩, r))

private lemma cycBoundaryGraph_odd_wrap {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (cycBoundaryGraph N col).Adj]
    [DecidablePred (cycWrapPred N hN)]
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false) :
    Odd ((cycBoundaryGraph N col).edgeFinset.filter (cycWrapPred N hN)).card := by
  let G := cycBoundaryGraph N col
  let b : ℕ → Bool := fun r ↦
    if h : r < 2 * N then col ⟨2 * N - 1, by omega⟩ ⟨r, h⟩ else false
  let S : Finset ℕ := (Finset.range (2 * N - 1)).filter (fun r ↦ b r ≠ b (r + 1))
  have hS_mod : S.card % 2 = 1 := by
    have h := card_flips_mod_two (2 * N - 1) b
    have hb0 : b 0 = true := by
      simp only [b, show 0 < 2 * N by omega, ↓reduceDIte]; exact hbot _
    have hbm : b (2 * N - 1) = false := by
      simp only [b, show 2 * N - 1 < 2 * N by omega, ↓reduceDIte]; exact htop _
    simpa [S, hb0, hbm] using h
  let f : ℕ → Sym2 (Fin (2 * N) × Fin (2 * N + 1)) := fun r ↦
    if h : r + 1 < 2 * N + 1 then
      s((⟨2 * N - 1, by omega⟩, ⟨r + 1, h⟩), (⟨0, by omega⟩, ⟨r + 1, h⟩))
    else
      s((⟨2 * N - 1, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))
  have hbij : G.edgeFinset.filter (cycWrapPred N hN) = S.image f := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image]
    constructor
    · rintro ⟨heG, ⟨r, rfl⟩⟩
      have hadj : G.Adj (⟨2 * N - 1, by omega⟩, r) (⟨0, by omega⟩, r) := heG
      rcases hadj with ⟨_, hr0, hrM, ⟨_, hc⟩ | ⟨h1, _⟩⟩ | ⟨hx, _⟩
      · dsimp at hr0 hrM
        refine ⟨r.val - 1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          simp only [b, show r.val - 1 < 2 * N by omega, show r.val - 1 + 1 < 2 * N by omega,
            ↓reduceDIte]
          have hsub : (⟨r.val - 1 + 1, by omega⟩ : Fin (2 * N)) = ⟨r.val, hrM⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hsub]
        · simp only [f, show r.val - 1 + 1 < 2 * N + 1 by omega, ↓reduceDIte]
          have hr_eq : (⟨r.val - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = r :=
            Fin.ext (by dsimp; omega)
          rw [hr_eq]
      · dsimp at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have := congrArg Fin.val hx; dsimp at this; omega
    · rintro ⟨r, hrS, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_range] at hrS
      have hrlt : r + 1 < 2 * N + 1 := by omega
      simp only [f, hrlt, ↓reduceDIte]
      refine ⟨?_, ⟨⟨r + 1, hrlt⟩, rfl⟩⟩
      left
      refine ⟨rfl, by dsimp; omega, by dsimp; omega, Or.inl ⟨?_, ?_⟩⟩
      · simp only [show 2 * N - 1 + 1 = 2 * N by omega, Nat.mod_self]
      · have hne := hrS.2
        simp only [b, show r < 2 * N by omega, show r + 1 < 2 * N by omega, ↓reduceDIte] at hne
        simpa [show r + 1 - 1 = r by omega] using hne
  have hfinj : Set.InjOn f (S : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    simp only [f, show r₁ + 1 < 2 * N + 1 by omega, show r₂ + 1 < 2 * N + 1 by omega,
      ↓reduceDIte] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg (fun p : Fin (2 * N) × Fin (2 * N + 1) ↦ p.2.val) h1
      dsimp at this; omega
    · have := congrArg (fun p : Fin (2 * N) × Fin (2 * N + 1) ↦ p.1.val) h1
      dsimp at this; omega
  rw [hbij, Finset.card_image_of_injOn hfinj, Nat.odd_iff]
  exact hS_mod

private def cycStepPt {N : ℕ} (L : List (Fin (2 * N) × Fin (2 * N + 1)))
    (hlen : 3 ≤ L.length) (m : ℕ) : Fin (2 * N) × Fin (2 * N + 1) :=
  L[m % L.length]'(Nat.mod_lt _ (by omega))

private def cycWrapSum {N : ℕ} (L : List (Fin (2 * N) × Fin (2 * N + 1)))
    (hlen : 3 ≤ L.length) : ℕ → ℤ
  | 0 => 0
  | m + 1 => cycWrapSum L hlen m +
      cycWrap N (cycStepPt L hlen m).1.val (cycStepPt L hlen (m + 1)).1.val

private def cycLiftPt {N : ℕ} (L : List (Fin (2 * N) × Fin (2 * N + 1)))
    (hlen : 3 ≤ L.length) (m : ℕ) : ℤ × ℤ :=
  (((cycStepPt L hlen m).1.val : ℤ) + cycWrapSum L hlen m * (2 * (N : ℤ)),
   ((cycStepPt L hlen m).2.val : ℤ))

private lemma cycWrap_eq_iff_wrapPred {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    {p q : Fin (2 * N) × Fin (2 * N + 1)} (hadj : (cycBoundaryGraph N col).Adj p q) :
    (cycWrapPred N hN s(p, q) →
      cycWrap N p.1.val q.1.val = 1 ∨ cycWrap N p.1.val q.1.val = -1) ∧
    (¬ cycWrapPred N hN s(p, q) → cycWrap N p.1.val q.1.val = 0) := by
  have h1 : p.1.val < 2 * N := p.1.isLt
  have h2 : q.1.val < 2 * N := q.1.isLt
  constructor
  · rintro ⟨r, hr⟩
    rcases Sym2.eq_iff.mp hr with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · left
      have hp1 : p.1.val = 2 * N - 1 := congrArg (fun x ↦ x.1.val) hp
      have hq1 : q.1.val = 0 := congrArg (fun x ↦ x.1.val) hq
      unfold cycWrap; simp [hp1, hq1]
    · right
      have hp1 : p.1.val = 0 := congrArg (fun x ↦ x.1.val) hp
      have hq1 : q.1.val = 2 * N - 1 := congrArg (fun x ↦ x.1.val) hq
      unfold cycWrap; simp [hp1, hq1, show ¬ (0 = 2 * N - 1) by omega]
  · intro hnot
    unfold cycWrap
    have hy : p.1.val ≠ q.1.val → p.2 = q.2 := fun hne ↦ by
      rcases hadj with ⟨hy, _⟩ | ⟨hx, _⟩
      · exact hy
      · exact absurd (congrArg Fin.val hx) hne
    split_ifs with h12 h21
    · exfalso; apply hnot
      have heq2 : p.2 = q.2 := hy (by omega)
      refine ⟨p.2, ?_⟩
      apply Sym2.eq_iff.mpr; left
      exact ⟨Prod.ext (Fin.ext h12.1) rfl, Prod.ext (Fin.ext h12.2) heq2.symm⟩
    · exfalso; apply hnot
      have heq2 : p.2 = q.2 := hy (by omega)
      refine ⟨p.2, ?_⟩
      apply Sym2.eq_iff.mpr; right
      exact ⟨Prod.ext (Fin.ext h21.1) rfl, Prod.ext (Fin.ext h21.2) heq2.symm⟩
    · rfl

private lemma cycWrapSum_ne_zero {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidablePred (cycWrapPred N hN)]
    (L : List (Fin (2 * N) × Fin (2 * N + 1))) (hlen : 3 ≤ L.length)
    (hadj : ∀ i : Fin L.length,
      (cycBoundaryGraph N col).Adj (L[i]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))
    (hodd : Odd ((Finset.univ : Finset (Fin L.length)).filter
      (fun i ↦ cycWrapPred N hN
        s(L[i], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))).card) :
    cycWrapSum L hlen L.length ≠ 0 := by
  have hparity : ∀ m ≤ L.length,
      Even (cycWrapSum L hlen m +
        (((Finset.range m).filter (fun i ↦
          cycWrapPred N hN s(cycStepPt L hlen i, cycStepPt L hlen (i + 1)))).card : ℤ)) := by
    intro m hm
    induction m with
    | zero => simp [cycWrapSum]
    | succ m ih =>
      have hstep_adj : (cycBoundaryGraph N col).Adj
          (cycStepPt L hlen m) (cycStepPt L hlen (m + 1)) := by
        have hm' : m % L.length = m := Nat.mod_eq_of_lt (by omega)
        simpa [cycStepPt, hm'] using hadj ⟨m, by omega⟩
      have hwrap := cycWrap_eq_iff_wrapPred hN col hstep_adj
      obtain ⟨k, hk⟩ := ih (by omega)
      rw [cycWrapSum, Finset.range_add_one, Finset.filter_insert]
      by_cases hp : cycWrapPred N hN s(cycStepPt L hlen m, cycStepPt L hlen (m + 1))
      · have hnot : m ∉ (Finset.range m).filter (fun i ↦
            cycWrapPred N hN s(cycStepPt L hlen i, cycStepPt L hlen (i + 1))) := by simp
        simp only [hp, ↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
        rcases hwrap.1 hp with hw | hw
        · rw [hw]; exact ⟨k + 1, by linarith⟩
        · rw [hw]; exact ⟨k, by linarith⟩
      · simp only [hp, ↓reduceIte, hwrap.2 hp, add_zero]
        exact ⟨k, hk⟩
  have hcard_eq :
      ((Finset.range L.length).filter (fun i ↦
        cycWrapPred N hN s(cycStepPt L hlen i, cycStepPt L hlen (i + 1)))).card =
      ((Finset.univ : Finset (Fin L.length)).filter (fun i ↦
        cycWrapPred N hN s(L[i], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))).card := by
    refine Finset.card_bij (fun (i : ℕ) (hi : _) ↦
      (⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩ : Fin L.length)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
      simpa [cycStepPt, Nat.mod_eq_of_lt hi.1] using hi.2
    · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
    · intro ⟨i, hi⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi, by simpa [cycStepPt, Nat.mod_eq_of_lt hi] using hmem⟩
  intro hW0
  obtain ⟨k, hk⟩ := hparity L.length le_rfl
  rw [hW0, zero_add, hcard_eq] at hk
  obtain ⟨m, hm⟩ := hodd
  omega

private lemma cycLift_step {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    (L : List (Fin (2 * N) × Fin (2 * N + 1))) (hlen : 3 ≤ L.length)
    (hadj : ∀ i : Fin L.length,
      (cycBoundaryGraph N col).Adj (L[i]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))
    (i : ℕ) (hi : i < L.length) :
    (cycLiftPt L hlen (i + 1)).1 =
      (cycLiftPt L hlen i).1 + cycDx N (cycStepPt L hlen i).1.val
        (cycStepPt L hlen (i + 1)).1.val ∧
    IntGridAdj (cycLiftPt L hlen i) (cycLiftPt L hlen (i + 1)) := by
  have himod : i % L.length = i := Nat.mod_eq_of_lt hi
  have hstep : (cycBoundaryGraph N col).Adj
      (cycStepPt L hlen i) (cycStepPt L hlen (i + 1)) := by
    simpa [cycStepPt, himod] using hadj ⟨i, hi⟩
  let p := cycStepPt L hlen i
  let q := cycStepPt L hlen (i + 1)
  have hrel : p.1.val = q.1.val ∨ (p.1.val + 1) % (2 * N) = q.1.val ∨
      (q.1.val + 1) % (2 * N) = p.1.val := by
    rcases hstep with ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨hx, _⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl (congrArg Fin.val hx)
  have hdx := cycDx_eq_sub_add_wrap hN p.1.isLt q.1.isLt hrel
  have hxstep : (cycLiftPt L hlen (i + 1)).1 =
      (cycLiftPt L hlen i).1 + cycDx N p.1.val q.1.val := by
    dsimp [cycLiftPt, cycWrapSum, p, q]
    linarith
  refine ⟨hxstep, ?_⟩
  rcases hstep with ⟨hy, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
    ⟨hx, ⟨_, hq2, _⟩ | ⟨_, hp2, _⟩⟩
  · right
    have hdx1 : cycDx N p.1.val q.1.val = 1 := cycDx_of_succ hN p.1.isLt h1
    exact ⟨by simp [cycLiftPt, hy], Or.inl (by linarith)⟩
  · right
    have hdx1 : cycDx N p.1.val q.1.val = -1 := cycDx_of_pred hN q.1.isLt h1
    exact ⟨by simp [cycLiftPt, hy], Or.inr (by linarith)⟩
  · left
    have hdx0 : cycDx N p.1.val q.1.val = 0 := cycDx_of_eq hN (congrArg Fin.val hx)
    exact ⟨by linarith, Or.inl (by dsimp [cycLiftPt, p, q]; omega)⟩
  · left
    have hdx0 : cycDx N p.1.val q.1.val = 0 := cycDx_of_eq hN (congrArg Fin.val hx)
    exact ⟨by linarith, Or.inr (by dsimp [cycLiftPt, p, q]; omega)⟩

private lemma cycEdge_sep {r₁ r₂ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    (L : List (Fin (2 * N) × Fin (2 * N + 1))) (hlen : 3 ≤ L.length)
    (hadj : ∀ i : Fin L.length,
      (cycBoundaryGraph N col).Adj (L[i]) (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega))))
    (i : ℕ) (hi : i < L.length) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let w : ℂ := ((1 / (2 * N : ℝ) : ℝ) : ℂ) *
      ((1 - θ) • intGridPt (cycLiftPt L hlen i) + θ • intGridPt (cycLiftPt L hlen (i + 1)))
    ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N),
      cycCellAdj c₁ c₂ ∧ col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
      annulusMap r₁ r₂ w ∈ cycCell r₁ r₂ N c₁.1 c₁.2 ∧
      annulusMap r₁ r₂ w ∈ cycCell r₁ r₂ N c₂.1 c₂.2 := by
  intro w
  have hNposR : (0 : ℝ) < N := by positivity
  have himod : i % L.length = i := Nat.mod_eq_of_lt hi
  have hstep : (cycBoundaryGraph N col).Adj
      (cycStepPt L hlen i) (cycStepPt L hlen (i + 1)) := by
    simpa [cycStepPt, himod] using hadj ⟨i, hi⟩
  have hlift := (cycLift_step hN col L hlen hadj i hi).1
  let p := cycStepPt L hlen i
  let q := cycStepPt L hlen (i + 1)
  have hw_re : w.re =
      ((1 - θ) * ((cycLiftPt L hlen i).1 : ℝ) + θ * ((cycLiftPt L hlen (i + 1)).1 : ℝ)) /
        (2 * N) := by
    simp only [w, Complex.real_smul, mul_re, add_re, ofReal_re, ofReal_im, intGridPt_re,
      intGridPt_im, zero_mul, sub_zero]
    ring
  have hw_im : w.im =
      ((1 - θ) * (p.2.val : ℝ) + θ * (q.2.val : ℝ)) / (2 * N) := by
    simp only [w, cycLiftPt, Complex.real_smul, mul_im, add_im, ofReal_re, ofReal_im,
      intGridPt_re, intGridPt_im, zero_mul, add_zero, Int.cast_natCast]
    ring
  rcases hstep with ⟨hy, hr0, hrM, ⟨h1, hc⟩ | ⟨h1, hc⟩⟩ | ⟨hx, hv⟩
  · have hdx1 : cycDx N p.1.val q.1.val = 1 := cycDx_of_succ hN p.1.isLt h1
    let z : ℂ := w + ((-(cycWrapSum L hlen i) : ℤ) : ℝ)
    have hmap : annulusMap r₁ r₂ z = annulusMap r₁ r₂ w := annulusMap_add_int r₁ r₂ w _
    have hz_re : z.re = ((p.1.val : ℝ) + θ) / (2 * N) := by
      simp only [z, add_re, ofReal_re, Int.cast_neg, hw_re]
      have hli : ((cycLiftPt L hlen i).1 : ℝ) =
          (p.1.val : ℝ) + (cycWrapSum L hlen i : ℝ) * (2 * N) := by
        dsimp [cycLiftPt, p]; push_cast; rfl
      have hli1 : ((cycLiftPt L hlen (i + 1)).1 : ℝ) = ((cycLiftPt L hlen i).1 : ℝ) + 1 := by
        rw [hlift, hdx1]; push_cast; rfl
      rw [hli1, hli]; field_simp; ring
    have hz_im : z.im = (p.2.val : ℝ) / (2 * N) := by
      have hpq2 : p.2.val = q.2.val := congrArg Fin.val hy
      simp only [z, add_im, ofReal_im, add_zero, hw_im, ← hpq2]; ring
    have hre_in : z.re ∈ Icc ((p.1.val : ℝ) / (2 * N)) (((p.1.val : ℝ) + 1) / (2 * N)) := by
      rw [hz_re]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hθ.1]) (by positivity),
             div_le_div_of_nonneg_right (by linarith [hθ.2]) (by positivity)⟩
    have hr0' : 0 < p.2.val := hr0
    have h1r : (((p.2.val - 1 : ℕ) : ℝ) + 1) / (2 * N) = (p.2.val : ℝ) / (2 * N) := by
      have : ((p.2.val - 1 : ℕ) : ℝ) + 1 = (p.2.val : ℝ) := by
        exact_mod_cast (by omega : p.2.val - 1 + 1 = p.2.val)
      rw [this]
    refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), (p.1, ⟨p.2.val, hrM⟩),
      Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, hc, ?_, ?_⟩
    · exact ⟨z, ⟨hre_in, by rw [hz_im, h1r]; exact
        ⟨div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.sub_le _ 1) (by positivity), le_rfl⟩⟩, hmap⟩
    · exact ⟨z, ⟨hre_in, by rw [hz_im]; exact
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩, hmap⟩
  · have hdx1 : cycDx N p.1.val q.1.val = -1 := cycDx_of_pred hN q.1.isLt h1
    let z : ℂ := w + ((-(cycWrapSum L hlen (i + 1)) : ℤ) : ℝ)
    have hmap : annulusMap r₁ r₂ z = annulusMap r₁ r₂ w := annulusMap_add_int r₁ r₂ w _
    have hz_re : z.re = ((q.1.val : ℝ) + (1 - θ)) / (2 * N) := by
      simp only [z, add_re, ofReal_re, Int.cast_neg, hw_re]
      have hli1 : ((cycLiftPt L hlen (i + 1)).1 : ℝ) =
          (q.1.val : ℝ) + (cycWrapSum L hlen (i + 1) : ℝ) * (2 * N) := by
        dsimp [cycLiftPt, q]; push_cast; rfl
      have hli : ((cycLiftPt L hlen i).1 : ℝ) = ((cycLiftPt L hlen (i + 1)).1 : ℝ) + 1 := by
        have : (cycLiftPt L hlen (i + 1)).1 = (cycLiftPt L hlen i).1 + (-1) := by
          rw [hlift, hdx1]
        have h' : (cycLiftPt L hlen i).1 = (cycLiftPt L hlen (i + 1)).1 + 1 := by omega
        rw [h']; push_cast; rfl
      rw [hli, hli1]; field_simp; ring
    have hz_im : z.im = (p.2.val : ℝ) / (2 * N) := by
      have hpq2 : p.2.val = q.2.val := congrArg Fin.val hy
      simp only [z, add_im, ofReal_im, add_zero, hw_im, ← hpq2]; ring
    have hre_in : z.re ∈ Icc ((q.1.val : ℝ) / (2 * N)) (((q.1.val : ℝ) + 1) / (2 * N)) := by
      rw [hz_re]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hθ.2]) (by positivity),
             div_le_div_of_nonneg_right (by linarith [hθ.1]) (by positivity)⟩
    have hr0' : 0 < p.2.val := hr0
    have h1r : (((p.2.val - 1 : ℕ) : ℝ) + 1) / (2 * N) = (p.2.val : ℝ) / (2 * N) := by
      have : ((p.2.val - 1 : ℕ) : ℝ) + 1 = (p.2.val : ℝ) := by
        exact_mod_cast (by omega : p.2.val - 1 + 1 = p.2.val)
      rw [this]
    refine ⟨(q.1, ⟨p.2.val - 1, by omega⟩), (q.1, ⟨p.2.val, hrM⟩),
      Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, hc, ?_, ?_⟩
    · exact ⟨z, ⟨hre_in, by rw [hz_im, h1r]; exact
        ⟨div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.sub_le _ 1) (by positivity), le_rfl⟩⟩, hmap⟩
    · exact ⟨z, ⟨hre_in, by rw [hz_im]; exact
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩, hmap⟩
  · have hdx0 : cycDx N p.1.val q.1.val = 0 := cycDx_of_eq hN (congrArg Fin.val hx)
    let z₁ : ℂ := w + ((-(cycWrapSum L hlen i) : ℤ) : ℝ)
    have hmap₁ := annulusMap_add_int r₁ r₂ w (-(cycWrapSum L hlen i))
    have hz₁_re : z₁.re = (p.1.val : ℝ) / (2 * N) := by
      simp only [z₁, add_re, ofReal_re, Int.cast_neg, hw_re]
      have hli : ((cycLiftPt L hlen i).1 : ℝ) =
          (p.1.val : ℝ) + (cycWrapSum L hlen i : ℝ) * (2 * N) := by
        dsimp [cycLiftPt, p]; push_cast; rfl
      have hli1 : ((cycLiftPt L hlen (i + 1)).1 : ℝ) = ((cycLiftPt L hlen i).1 : ℝ) := by
        rw [hlift, hdx0, add_zero]
      rw [hli1, hli]; field_simp; ring
    let jL : Fin (2 * N) := ⟨(p.1.val + 2 * N - 1) % (2 * N), Nat.mod_lt _ (by omega)⟩
    have hjL_succ : (jL.val + 1) % (2 * N) = p.1.val := by
      have hp1lt := p.1.isLt
      dsimp [jL]
      by_cases hp0 : p.1.val = 0
      · have h1 : (p.1.val + 2 * N - 1) % (2 * N) = 2 * N - 1 := by
          rw [hp0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show 2 * N - 1 + 1 = 2 * N by omega, Nat.mod_self, hp0]
      · have h1 : (p.1.val + 2 * N - 1) % (2 * N) = p.1.val - 1 := by
          have : p.1.val + 2 * N - 1 = (p.1.val - 1) + 2 * N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show p.1.val - 1 + 1 = p.1.val by omega, Nat.mod_eq_of_lt hp1lt]
    have hvert : ∀ (rCell : Fin (2 * N)),
        col jL rCell ≠ col p.1 rCell →
        z₁.im ∈ Icc ((rCell.val : ℝ) / (2 * N)) (((rCell.val : ℝ) + 1) / (2 * N)) →
        ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N), cycCellAdj c₁ c₂ ∧
          col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
          annulusMap r₁ r₂ w ∈ cycCell r₁ r₂ N c₁.1 c₁.2 ∧
          annulusMap r₁ r₂ w ∈ cycCell r₁ r₂ N c₂.1 c₂.2 := by
      intro rCell hc hz₁_im
      refine ⟨(jL, rCell), (p.1, rCell), Or.inr ⟨rfl, Or.inl hjL_succ⟩, hc, ?_, ?_⟩
      · by_cases hp0 : p.1.val = 0
        · have hjLval : jL.val = 2 * N - 1 := by
            dsimp [jL]; rw [hp0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          let z₂ : ℂ := z₁ + ((1 : ℤ) : ℝ)
          have hmap₂ : annulusMap r₁ r₂ z₂ = annulusMap r₁ r₂ w :=
            (annulusMap_add_int r₁ r₂ z₁ 1).trans hmap₁
          have hz₂_re : z₂.re = 1 := by simp [z₂, hz₁_re, hp0]
          have hz₂_im : z₂.im = z₁.im := by simp [z₂]
          have h1j : ((jL.val : ℝ) + 1) / (2 * N) = 1 := by
            have h' : (jL.val : ℝ) + 1 = (2 * N : ℝ) := by
              exact_mod_cast (by omega : jL.val + 1 = 2 * N)
            rw [h', div_self (by positivity)]
          have hloj : (jL.val : ℝ) / (2 * N) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast jL.isLt.le
          exact ⟨z₂, ⟨by rw [hz₂_re, h1j]; exact ⟨hloj, le_rfl⟩,
            hz₂_im ▸ hz₁_im⟩, hmap₂⟩
        · have hjLval : jL.val = p.1.val - 1 := by
            dsimp [jL]
            have : p.1.val + 2 * N - 1 = (p.1.val - 1) + 2 * N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h1j : ((jL.val : ℝ) + 1) / (2 * N) = (p.1.val : ℝ) / (2 * N) := by
            have h' : (jL.val : ℝ) + 1 = (p.1.val : ℝ) := by
              exact_mod_cast (by omega : jL.val + 1 = p.1.val)
            rw [h']
          exact ⟨z₁, ⟨by rw [hz₁_re, ← h1j]; exact
            ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), le_rfl⟩,
            hz₁_im⟩, hmap₁⟩
      · exact ⟨z₁, ⟨by rw [hz₁_re]; exact
          ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩,
          hz₁_im⟩, hmap₁⟩
    rcases hv with ⟨hr, hq2, hc⟩ | ⟨hr, hp2, hc⟩
    · refine hvert ⟨p.2.val, hr⟩ hc ?_
      have hq2' : q.2.val = p.2.val + 1 := hq2
      have him : z₁.im = ((p.2.val : ℝ) + θ) / (2 * N) := by
        simp only [z₁, add_im, ofReal_im, add_zero, hw_im, hq2']; push_cast; ring
      rw [him]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hθ.1]) (by positivity),
             div_le_div_of_nonneg_right (by linarith [hθ.2]) (by positivity)⟩
    · refine hvert ⟨q.2.val, hr⟩ hc ?_
      have hp2' : p.2.val = q.2.val + 1 := hp2
      have him : z₁.im = ((q.2.val : ℝ) + (1 - θ)) / (2 * N) := by
        simp only [z₁, add_im, ofReal_im, add_zero, hw_im, hp2']; push_cast; ring
      rw [him]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hθ.2]) (by positivity),
             div_le_div_of_nonneg_right (by linarith [hθ.1]) (by positivity)⟩

private lemma cycLift_mod_eq {N : ℕ} (hN : 2 ≤ N)
    (L : List (Fin (2 * N) × Fin (2 * N + 1))) (hlen : 3 ≤ L.length)
    (hnd : L.Nodup) {a b : ℕ} (_ha : a ≤ L.length) (_hb : b ≤ L.length)
    {m : ℤ} (hx : (cycLiftPt L hlen a).1 = (cycLiftPt L hlen b).1 + m * (2 * (N : ℤ)))
    (hy : (cycLiftPt L hlen a).2 = (cycLiftPt L hlen b).2) :
    a % L.length = b % L.length := by
  have h2Npos : (0 : ℤ) < 2 * (N : ℤ) := by omega
  have hmod : ∀ k, (cycLiftPt L hlen k).1 % (2 * (N : ℤ)) =
      ((cycStepPt L hlen k).1.val : ℤ) := by
    intro k
    dsimp [cycLiftPt]
    rw [Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (cycStepPt L hlen k).1.isLt)
  have hxmod : ((cycStepPt L hlen a).1.val : ℤ) = ((cycStepPt L hlen b).1.val : ℤ) := by
    rw [← hmod a, ← hmod b, hx, Int.add_mul_emod_self_right]
  have h1 : (cycStepPt L hlen a).1 = (cycStepPt L hlen b).1 :=
    Fin.ext (Int.ofNat.inj hxmod)
  have h2 : (cycStepPt L hlen a).2 = (cycStepPt L hlen b).2 :=
    Fin.ext (Int.ofNat.inj hy)
  have hpt : L[a % L.length]'(Nat.mod_lt _ (by omega)) =
      L[b % L.length]'(Nat.mod_lt _ (by omega)) := Prod.ext h1 h2
  exact (List.Nodup.getElem_inj_iff hnd).mp hpt

private theorem cycLoop_of_col {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {N : ℕ} (hN : 2 ≤ N) (col : Fin (2 * N) → Fin (2 * N) → Bool)
    (hbrick : ∀ {j₁ j₂ r : Fin (2 * N)},
      cycBrickId N j₁.val r.val = cycBrickId N j₂.val r.val → col j₁ r = col j₂ r)
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false) :
    ∃ (x₀ : ℂ) (γ : Path x₀ x₀) (Lℤ : List (ℤ × ℤ)),
      2 ≤ Lℤ.length ∧ Lℤ.Nodup ∧ Lℤ.IsChain IntGridAdj ∧
      (∀ k (hk : k < Lℤ.length), 0 < (Lℤ[k]'hk).2 ∧ (Lℤ[k]'hk).2 < 2 * (N : ℤ)) ∧
      IsJordanCurve (range γ) ∧
      range γ ⊆ openAnnulus r₁ r₂ ∧
      closedBall (0 : ℂ) r₁ ⊆ jordanInside (range γ) ∧
      (let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
        annulusMap r₁ r₂ ''
          ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
            segment ℝ (intGridPt (Lℤ[i.val]'(by omega)))
              (intGridPt (Lℤ[i.val + 1]'(by omega))))
       range γ = (⋃ i : Fin (Lℤ.length - 1), edge i) ∧
       ∀ i j : Fin (Lℤ.length - 1), i ≠ j →
         edge i ∩ edge j ⊆
           {annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val]'(by omega))),
            annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val + 1]'(by omega)))}) ∧
      ∀ t : I, ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N),
        cycCellAdj c₁ c₂ ∧ col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
        γ t ∈ cycCell r₁ r₂ N c₁.1 c₁.2 ∧
        γ t ∈ cycCell r₁ r₂ N c₂.1 c₂.2 := by
  classical
  let G := cycBoundaryGraph N col
  obtain ⟨L, hlen, hnd, hadj, hodd⟩ := exists_odd_edge_cycle_of_deg_zero_or_two G
    (cycBoundaryGraph_deg_zero_or_two hN col hbrick hbot htop)
    (cycWrapPred N hN) (cycBoundaryGraph_odd_wrap hN col hbot htop)
  have hW_ne : cycWrapSum L hlen L.length ≠ 0 :=
    cycWrapSum_ne_zero hN col L hlen hadj hodd
  let W : ℤ := cycWrapSum L hlen L.length
  let Lℤ : List (ℤ × ℤ) := List.ofFn (fun i : Fin (L.length + 1) ↦ cycLiftPt L hlen i.val)
  have hLℤ_len : Lℤ.length = L.length + 1 := List.length_ofFn
  have hLℤ_get : ∀ (k : ℕ) (hk : k < Lℤ.length), Lℤ[k]'hk = cycLiftPt L hlen k := by
    intro k hk; simp only [Lℤ, List.getElem_ofFn]
  have hstep0 : cycStepPt L hlen L.length = cycStepPt L hlen 0 := by
    simp [cycStepPt]
  have hlift_end_x : (cycLiftPt L hlen L.length).1 =
      (cycLiftPt L hlen 0).1 + W * (2 * (N : ℤ)) := by
    dsimp [cycLiftPt, W]
    rw [hstep0, show cycWrapSum L hlen 0 = 0 from rfl]
    simp
  have hlift_end_y : (cycLiftPt L hlen L.length).2 = (cycLiftPt L hlen 0).2 := by
    dsimp [cycLiftPt]; rw [hstep0]
  have hLℤ_nodup : Lℤ.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    rw [hLℤ_get a ha, hLℤ_get b hb] at hab
    have hmod := cycLift_mod_eq hN L hlen hnd (by omega) (by omega)
      (by rw [congrArg Prod.fst hab, zero_mul, add_zero]) (congrArg Prod.snd hab)
    have h1 : a = b ∨ (a = 0 ∧ b = L.length) ∨ (a = L.length ∧ b = 0) := by
      by_cases haL : a = L.length <;> by_cases hbL : b = L.length
      · exact Or.inl (haL.trans hbL.symm)
      · rw [haL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
        exact Or.inr (Or.inr ⟨haL, hmod.symm⟩)
      · rw [hbL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
        exact Or.inr (Or.inl ⟨hmod, hbL⟩)
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Or.inl hmod
    rcases h1 with heq | hcase
    · exact Fin.ext heq
    · exfalso
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> {
        have hx := congrArg Prod.fst hab
        rw [hlift_end_x] at hx
        have : W * (2 * (N : ℤ)) = 0 := by linarith
        rcases mul_eq_zero.mp this with hW | h2N
        · exact hW_ne hW
        · omega }
  have hLℤ_chain : Lℤ.IsChain IntGridAdj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hLℤ_get i (by omega), hLℤ_get (i + 1) hi]
    exact (cycLift_step hN col L hlen hadj i (by omega)).2
  obtain ⟨γ₀, hγ₀_inj, hγ₀_rng⟩ :=
    exists_path_of_intGrid_chain Lℤ hLℤ_nodup hLℤ_chain (by omega)
  have hNposR : (0 : ℝ) < N := by positivity
  let scale : ℂ → ℂ := fun z ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z
  have hscale_re : ∀ z, (scale z).re = z.re / (2 * N) := fun z ↦ by
    simp only [scale, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; ring
  have hscale_im : ∀ z, (scale z).im = z.im / (2 * N) := fun z ↦ by
    simp only [scale, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; ring
  have hL_im_open : ∀ k : ℕ, 0 < (cycStepPt L hlen k).2.val ∧
      (cycStepPt L hlen k).2.val < 2 * N := by
    intro k
    let idx : Fin L.length := ⟨k % L.length, Nat.mod_lt _ (by omega)⟩
    have hdeg_pos : 0 < (cycBoundaryGraph N col).degree (L[idx].1, L[idx].2) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj idx)⟩
    have hne : ¬ (L[idx].2.val = 0 ∨ L[idx].2.val = 2 * N) := fun h ↦ by
      have := cycBoundaryGraph_deg_bot_top hN col hbot htop L[idx].1 L[idx].2 h; omega
    have hlt := L[idx].2.isLt
    change 0 < L[idx].2.val ∧ L[idx].2.val < 2 * N
    omega
  have hseg_of_t : ∀ t : I, ∃ (i : ℕ) (hiL : i < L.length) (θ : ℝ),
      θ ∈ Icc (0 : ℝ) 1 ∧
      γ₀ t = (1 - θ) • intGridPt (cycLiftPt L hlen i) +
             θ • intGridPt (cycLiftPt L hlen (i + 1)) := by
    intro t
    have hmem : γ₀ t ∈ range γ₀ := mem_range_self t
    rw [hγ₀_rng, mem_iUnion] at hmem
    obtain ⟨⟨i, hi⟩, hseg⟩ := hmem
    rw [segment_eq_image] at hseg
    obtain ⟨θ, hθ, hθeq⟩ := hseg
    have hiL : i < L.length := by omega
    refine ⟨i, hiL, θ, hθ, ?_⟩
    rw [← hθeq, hLℤ_get i (by omega), hLℤ_get (i + 1) (by omega)]
  have hγ₀_im_open : ∀ t : I, (scale (γ₀ t)).im ∈ Ioo (0 : ℝ) 1 := by
    intro t
    obtain ⟨i, hiL, θ, hθ, hγ₀_eq⟩ := hseg_of_t t
    have him : (scale (γ₀ t)).im =
        ((1 - θ) * ((cycStepPt L hlen i).2.val : ℝ) +
          θ * ((cycStepPt L hlen (i + 1)).2.val : ℝ)) / (2 * N) := by
      rw [hscale_im, hγ₀_eq]
      simp only [cycLiftPt, Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im,
        intGridPt_re, intGridPt_im, zero_mul, add_zero, Int.cast_natCast]
    have h1 := hL_im_open i; have h2 := hL_im_open (i + 1)
    rw [him]
    constructor
    · apply div_pos _ (by positivity)
      have ha : (1 : ℝ) ≤ ((cycStepPt L hlen i).2.val : ℝ) := by exact_mod_cast h1.1
      have hb : (1 : ℝ) ≤ ((cycStepPt L hlen (i + 1)).2.val : ℝ) := by exact_mod_cast h2.1
      nlinarith [hθ.1, hθ.2]
    · rw [div_lt_one (by positivity)]
      have ha : ((cycStepPt L hlen i).2.val : ℝ) ≤ 2 * N - 1 := by
        have : ((cycStepPt L hlen i).2.val : ℝ) + 1 ≤ 2 * N := by exact_mod_cast h1.2
        linarith
      have hb : ((cycStepPt L hlen (i + 1)).2.val : ℝ) ≤ 2 * N - 1 := by
        have : ((cycStepPt L hlen (i + 1)).2.val : ℝ) + 1 ≤ 2 * N := by exact_mod_cast h2.2
        linarith
      nlinarith [hθ.1, hθ.2]
  have hscale_end : scale (intGridPt (Lℤ[Lℤ.length - 1]'(by omega))) =
      scale (intGridPt (Lℤ[0]'(by omega))) + (W : ℝ) := by
    have h0 : Lℤ[0]'(by omega) = cycLiftPt L hlen 0 := hLℤ_get 0 (by omega)
    have h1 : Lℤ[Lℤ.length - 1]'(by omega) = cycLiftPt L hlen L.length := by
      rw [hLℤ_get (Lℤ.length - 1) (by omega), show Lℤ.length - 1 = L.length by omega]
    rw [h0, h1]
    apply Complex.ext
    · rw [hscale_re, add_re, hscale_re, ofReal_re, intGridPt_re, intGridPt_re, hlift_end_x]
      push_cast; field_simp
    · rw [hscale_im, add_im, hscale_im, ofReal_im, add_zero, intGridPt_im, intGridPt_im,
        hlift_end_y]
  let x₀ : ℂ := annulusMap r₁ r₂ (scale (intGridPt (Lℤ[0]'(by omega))))
  have hend_eq :
      annulusMap r₁ r₂ (scale (intGridPt (Lℤ[Lℤ.length - 1]'(by omega)))) = x₀ := by
    rw [hscale_end, annulusMap_add_int]
  let γ : Path x₀ x₀ :=
    (γ₀.map ((continuous_annulusMap r₁ r₂).comp (by fun_prop : Continuous scale))).cast
      rfl hend_eq.symm
  have hγ_apply : ∀ t, γ t = annulusMap r₁ r₂ (scale (γ₀ t)) := fun _ ↦ rfl
  have hγ_simple : ∀ ⦃s t : I⦄,
      γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t hst
    have heq :=
      (annulusMap_eq_iff hr₁ hr₁₂ (hγ₀_im_open s).1.le (hγ₀_im_open t).1.le).mp hst
    obtain ⟨him_sc, m, hre_sc⟩ := heq
    rw [hscale_im, hscale_im] at him_sc
    rw [hscale_re, hscale_re] at hre_sc
    have h2Nne : (2 * (N : ℝ)) ≠ 0 := by positivity
    have him : (γ₀ s).im = (γ₀ t).im := by field_simp at him_sc; linarith
    have hre : (γ₀ s).re = (γ₀ t).re + (m : ℝ) * (2 * N) := by
      field_simp at hre_sc; linarith
    by_cases hm0 : m = 0
    · left
      apply hγ₀_inj
      apply Complex.ext
      · rw [hm0] at hre; simpa using hre
      · exact him
    · right
      obtain ⟨i, hiL, θ₁, hθ₁, hγs_eq⟩ := hseg_of_t s
      obtain ⟨j, hjL, θ₂, hθ₂, hγt_eq⟩ := hseg_of_t t
      let shift : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + m * (2 * (N : ℤ)), p.2)
      let p₁ := cycLiftPt L hlen i; let q₁ := cycLiftPt L hlen (i + 1)
      let p₂ := shift (cycLiftPt L hlen j); let q₂ := shift (cycLiftPt L hlen (j + 1))
      have hadj₁ : IntGridAdj p₁ q₁ := (cycLift_step hN col L hlen hadj i hiL).2
      have hadj₂ : IntGridAdj p₂ q₂ := by
        rcases (cycLift_step hN col L hlen hadj j hjL).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact Or.inl ⟨by dsimp [p₂, q₂, shift]; omega, hy⟩
        · exact Or.inr ⟨hy, by dsimp [p₂, q₂, shift]; omega⟩
      have hne_set : ({p₁, q₁} : Set (ℤ × ℤ)) ≠ {p₂, q₂} := by
        intro hset
        have hmem_p : p₁ ∈ ({p₂, q₂} : Set (ℤ × ℤ)) := hset ▸ Or.inl rfl
        have hmem_q : q₁ ∈ ({p₂, q₂} : Set (ℤ × ℤ)) := hset ▸ Or.inr rfl
        have hstep_mod : ∀ a b, a ≤ L.length → b ≤ L.length →
            cycLiftPt L hlen a = shift (cycLiftPt L hlen b) → a % L.length = b % L.length := by
          intro a b ha hb heq
          exact cycLift_mod_eq hN L hlen hnd ha hb
            (by simpa [shift] using congrArg Prod.fst heq)
            (by simpa [shift] using congrArg Prod.snd heq)
        rcases hmem_p with hp | hp <;> rcases hmem_q with hq | hq
        · have := hstep_mod i j (by omega) (by omega) hp
          have := hstep_mod (i + 1) j (by omega) (by omega) hq
          have : i % L.length = (i + 1) % L.length := by omega
          rw [Nat.mod_eq_of_lt hiL] at this
          by_cases htop : i + 1 = L.length
          · rw [htop, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · have hij : i % L.length = j % L.length := hstep_mod i j (by omega) (by omega) hp
          rw [Nat.mod_eq_of_lt hiL, Nat.mod_eq_of_lt hjL] at hij
          subst hij
          have hx := congrArg Prod.fst hp
          dsimp [p₁, p₂, shift] at hx
          have : m * (2 * (N : ℤ)) = 0 := by omega
          rcases mul_eq_zero.mp this with hm | h2N
          · exact hm0 hm
          · omega
        · have h1 := hstep_mod i (j + 1) (by omega) (by omega) hp
          have h2 := hstep_mod (i + 1) j (by omega) (by omega) hq
          rw [Nat.mod_eq_of_lt hiL] at h1
          rw [Nat.mod_eq_of_lt hjL] at h2
          by_cases hjtop : j + 1 = L.length
          · rw [hjtop, Nat.mod_self] at h1
            have : i + 1 < L.length := by omega
            rw [Nat.mod_eq_of_lt this] at h2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1
            by_cases hitop : i + 1 = L.length
            · rw [hitop, Nat.mod_self] at h2; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have := hstep_mod i (j + 1) (by omega) (by omega) hp
          have := hstep_mod (i + 1) (j + 1) (by omega) (by omega) hq
          have : i % L.length = (i + 1) % L.length := by omega
          rw [Nat.mod_eq_of_lt hiL] at this
          by_cases htop : i + 1 = L.length
          · rw [htop, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have hz₁ : γ₀ s ∈ segment ℝ (intGridPt p₁) (intGridPt q₁) := by
        rw [segment_eq_image]; exact ⟨θ₁, hθ₁, hγs_eq.symm⟩
      have hz₂ : γ₀ s ∈ segment ℝ (intGridPt p₂) (intGridPt q₂) := by
        rw [segment_eq_image]
        refine ⟨θ₂, hθ₂, ?_⟩
        apply Complex.ext
        · rw [hre, hγt_eq]
          simp only [p₂, q₂, shift, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
            intGridPt_re, intGridPt_im, zero_mul, sub_zero, Int.cast_add, Int.cast_mul,
            Int.cast_ofNat, Int.cast_natCast]
          ring
        · rw [him, hγt_eq]
          simp only [p₂, q₂, shift, Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im,
            intGridPt_re, intGridPt_im, zero_mul, add_zero]
      obtain ⟨hA, hB⟩ := segment_intGridPt_inter hadj₁ hadj₂ hne_set hz₁ hz₂
      have hex_ab : ∃ a b, a ≤ L.length ∧ b ≤ L.length ∧
          γ₀ s = intGridPt (cycLiftPt L hlen a) ∧ γ₀ t = intGridPt (cycLiftPt L hlen b) ∧
          cycLiftPt L hlen a = shift (cycLiftPt L hlen b) := by
        have hshift_pt : ∀ v : ℤ × ℤ,
            γ₀ s = intGridPt (shift v) → γ₀ t = intGridPt v := by
          intro v hv
          apply Complex.ext
          · have := congrArg Complex.re hv
            simp only [shift, intGridPt_re, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
              Int.cast_natCast] at this
            rw [intGridPt_re]; linarith
          · have := congrArg Complex.im hv
            simp only [shift, intGridPt_im] at this
            rw [intGridPt_im]; linarith
        rcases hA with ha | ha <;> rcases hB with hb | hb
        · exact ⟨i, j, by omega, by omega, ha, hshift_pt _ hb,
            intGridPt_injective (ha.symm.trans hb)⟩
        · exact ⟨i, j + 1, by omega, by omega, ha, hshift_pt _ hb,
            intGridPt_injective (ha.symm.trans hb)⟩
        · exact ⟨i + 1, j, by omega, by omega, ha, hshift_pt _ hb,
            intGridPt_injective (ha.symm.trans hb)⟩
        · exact ⟨i + 1, j + 1, by omega, by omega, ha, hshift_pt _ hb,
            intGridPt_injective (ha.symm.trans hb)⟩
      obtain ⟨a, b, ha, hb, hγsa, hγtb, hab⟩ := hex_ab
      have hmod := cycLift_mod_eq hN L hlen hnd ha hb
        (by simpa [shift] using congrArg Prod.fst hab)
        (by simpa [shift] using congrArg Prod.snd hab)
      have hab_ne : a ≠ b := by
        rintro rfl
        have hx := congrArg Prod.fst hab; dsimp [shift] at hx
        have : m * (2 * (N : ℤ)) = 0 := by omega
        rcases mul_eq_zero.mp this with hm | h2N
        · exact hm0 hm
        · omega
      have hγ₀_0 : γ₀ 0 = intGridPt (cycLiftPt L hlen 0) := by
        rw [γ₀.source, hLℤ_get 0 (by omega)]
      have hγ₀_1 : γ₀ 1 = intGridPt (cycLiftPt L hlen L.length) := by
        rw [γ₀.target, hLℤ_get (Lℤ.length - 1) (by omega),
          show Lℤ.length - 1 = L.length by omega]
      by_cases haL : a = L.length
      · have hb0 : b = 0 := by
          have hbLt : b < L.length := by omega
          rw [haL, Nat.mod_self, Nat.mod_eq_of_lt hbLt] at hmod; exact hmod.symm
        subst haL; subst hb0
        exact Or.inr
          ⟨hγ₀_inj (hγsa.trans hγ₀_1.symm), hγ₀_inj (hγtb.trans hγ₀_0.symm)⟩
      · have hbL : b = L.length := by
          by_contra hbne
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          exact hab_ne hmod
        have ha0 : a = 0 := by
          rw [hbL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        subst ha0; subst hbL
        exact Or.inl
          ⟨hγ₀_inj (hγsa.trans hγ₀_0.symm), hγ₀_inj (hγtb.trans hγ₀_1.symm)⟩
  have hJ : IsJordanCurve (range γ) := isJordanCurve_range_of_eq_or_eq_endpoints γ hγ_simple
  have hopen : range γ ⊆ openAnnulus r₁ r₂ := by
    rintro z ⟨t, rfl⟩
    rw [mem_openAnnulus_iff, hγ_apply, norm_annulusMap hr₁ hr₁₂ (hγ₀_im_open t).1.le]
    have him := hγ₀_im_open t
    exact ⟨by nlinarith [him.1], by nlinarith [him.2]⟩
  have h0_ne : ∀ t, γ t ≠ 0 := fun t h0 ↦ by
    have hmem := hopen (mem_range_self t)
    rw [mem_openAnnulus_iff, h0, norm_zero] at hmem
    linarith
  let θ : I → ℝ := fun t ↦ 2 * π * (scale (γ₀ t)).re
  have hθ_cont : Continuous θ := by
    unfold θ scale; fun_prop
  have hθ_end : θ 1 - θ 0 = (W : ℝ) * (2 * π) := by
    dsimp [θ]
    have h1 : (scale (γ₀ 1)).re = (scale (γ₀ 0)).re + (W : ℝ) := by
      rw [γ₀.target, γ₀.source, hscale_end, add_re, ofReal_re]
    rw [h1]; ring
  have hu_end : Circle.exp (θ 1) = Circle.exp (θ 0) := by
    have : θ 1 = θ 0 + (W : ℝ) * (2 * π) := by linarith [hθ_end]
    rw [this, Circle.exp_add]
    have hexpW : Circle.exp ((W : ℝ) * (2 * π)) = 1 := by
      apply Subtype.ext
      rw [Circle.coe_exp, Circle.coe_one]
      have harg : (((W : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
          (W : ℤ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexpW, mul_one]
  let u : Path (Circle.exp (θ 0)) (Circle.exp (θ 0)) :=
    ⟨⟨fun t ↦ Circle.exp (θ t), Circle.exp.continuous.comp hθ_cont⟩, rfl, hu_end⟩
  have hu_eq : ∀ t, (u t : ℂ) = γ t / ‖γ t‖ := fun t ↦ by
    change (Circle.exp (θ t) : ℂ) = γ t / ‖γ t‖
    rw [hγ_apply, annulusMap_div_norm hr₁ hr₁₂ (hγ₀_im_open t).1.le, Circle.coe_exp]
    congr 1; dsimp [θ]; push_cast; ring
  have hdeg : Circle.degree u ≠ 0 := by
    have hdegW : Circle.degree u = W :=
      Circle.degree_eq_of_sub_eq u hθ_cont (fun _ ↦ rfl) hθ_end
    rw [hdegW]; exact hW_ne
  have h0_in : (0 : ℂ) ∈ jordanInside (range γ) :=
    mem_jordanInside_of_degree_ne_zero γ hJ h0_ne u hu_eq hdeg
  have hball_in : closedBall (0 : ℂ) r₁ ⊆ jordanInside (range γ) := by
    have hdisj_ball : Disjoint (closedBall (0 : ℂ) r₁) (range γ) := by
      rw [Set.disjoint_left]
      intro z hz hzr
      rw [mem_closedBall_zero_iff] at hz
      have := hopen hzr
      rw [mem_openAnnulus_iff] at this
      linarith
    have hconn : IsPreconnected (closedBall (0 : ℂ) r₁) :=
      (convex_closedBall (0 : ℂ) r₁).isPreconnected
    rcases hJ.subset_jordanInside_or_jordanOutside hconn hdisj_ball with hin | hout
    · exact hin
    · exfalso
      exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside (range γ))
        h0_in (hout (mem_closedBall_self hr₁.le))
  have hsep : ∀ t : I, ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N),
      cycCellAdj c₁ c₂ ∧ col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
      γ t ∈ cycCell r₁ r₂ N c₁.1 c₁.2 ∧
      γ t ∈ cycCell r₁ r₂ N c₂.1 c₂.2 := by
    intro t
    obtain ⟨i, hiL, θ', hθ', hγ₀_eq⟩ := hseg_of_t t
    rw [hγ_apply, hγ₀_eq]
    exact cycEdge_sep hN col L hlen hadj i hiL hθ'
  have hLℤ_im : ∀ k (hk : k < Lℤ.length), 0 < (Lℤ[k]'hk).2 ∧ (Lℤ[k]'hk).2 < 2 * (N : ℤ) := by
    intro k hk
    rw [hLℤ_get k hk]; dsimp only [cycLiftPt]
    have := hL_im_open k; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hγ_rng_edge : range γ = ⋃ i : Fin (Lℤ.length - 1),
      annulusMap r₁ r₂ '' (scale ''
        segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega)))) := by
    have hcomp : range γ = annulusMap r₁ r₂ '' (scale '' range γ₀) := by
      ext z; simp only [mem_range, mem_image, hγ_apply]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨scale (γ₀ t), ⟨γ₀ t, ⟨t, rfl⟩, rfl⟩, ht⟩,
        fun ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hz⟩ ↦ ⟨t, hz⟩⟩
    rw [hcomp, hγ₀_rng, image_iUnion, image_iUnion]
  have hedge_inter : ∀ i j : Fin (Lℤ.length - 1), i ≠ j →
      (annulusMap r₁ r₂ '' (scale ''
          segment ℝ (intGridPt (Lℤ[i.val]'(by omega))) (intGridPt (Lℤ[i.val + 1]'(by omega))))) ∩
      (annulusMap r₁ r₂ '' (scale ''
          segment ℝ (intGridPt (Lℤ[j.val]'(by omega))) (intGridPt (Lℤ[j.val + 1]'(by omega))))) ⊆
      {annulusMap r₁ r₂ (scale (intGridPt (Lℤ[i.val]'(by omega)))),
       annulusMap r₁ r₂ (scale (intGridPt (Lℤ[i.val + 1]'(by omega))))} := by
    have hgrid_end : ∀ {p q v : ℤ × ℤ}, IntGridAdj p q →
        intGridPt v ∈ segment ℝ (intGridPt p) (intGridPt q) →
        intGridPt v = intGridPt p ∨ intGridPt v = intGridPt q := by
      intro p q v hadj hv
      have hstep : ∀ {a b c : ℤ} {θ : ℝ}, θ ∈ Icc 0 1 → (a + 1 = b ∨ b + 1 = a) →
          (1 - θ) * (a : ℝ) + θ * (b : ℝ) = (c : ℝ) → θ = 0 ∨ θ = 1 :=
        fun {a b c θ} hθ hab hc ↦ by
        by_contra h; push Not at h
        have hlt : 0 < θ ∧ θ < 1 := ⟨lt_of_le_of_ne hθ.1 h.1.symm, lt_of_le_of_ne hθ.2 h.2⟩
        rcases hab with rfl | rfl
        · have h1 : (a : ℝ) < (c : ℝ) ∧ (c : ℝ) < ((a + 1 : ℤ) : ℝ) := by
            push_cast at hc ⊢; constructor <;> nlinarith
          have := Int.cast_lt.mp h1.1; have := Int.cast_lt.mp h1.2; omega
        · have h1 : (b : ℝ) < (c : ℝ) ∧ (c : ℝ) < ((b + 1 : ℤ) : ℝ) := by
            push_cast at hc ⊢; constructor <;> nlinarith
          have := Int.cast_lt.mp h1.1; have := Int.cast_lt.mp h1.2; omega
      rw [segment_eq_image] at hv; obtain ⟨θ, hθ, hθeq⟩ := hv
      have hθ01 : θ = 0 ∨ θ = 1 := by
        rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact hstep hθ h2 (by
            simpa only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, intGridPt_re,
              intGridPt_im, zero_mul, add_zero] using congrArg Complex.im hθeq)
        · exact hstep hθ h1 (by
            simpa only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, intGridPt_re,
              intGridPt_im, zero_mul, sub_zero] using congrArg Complex.re hθeq)
      rcases hθ01 with rfl | rfl <;> [left; right] <;> simp [← hθeq]
    intro i j hij w ⟨⟨_, ⟨z₁, hz₁, rfl⟩, hw₁⟩, ⟨_, ⟨z₂, hz₂, rfl⟩, hw₂⟩⟩
    subst hw₁
    obtain ⟨s, hs⟩ : z₁ ∈ range γ₀ := hγ₀_rng ▸ mem_iUnion.mpr ⟨i, hz₁⟩
    obtain ⟨t, ht⟩ : z₂ ∈ range γ₀ := hγ₀_rng ▸ mem_iUnion.mpr ⟨j, hz₂⟩
    have hadj₁ : IntGridAdj (Lℤ[i.val]'(by omega)) (Lℤ[i.val + 1]'(by omega)) :=
      (List.isChain_iff_getElem.mp hLℤ_chain) i.val (by omega)
    have hst : γ s = γ t := by rw [hγ_apply, hγ_apply, hs, ht, hw₂]
    have hz₁_end : z₁ = intGridPt (Lℤ[i.val]'(by omega)) ∨
        z₁ = intGridPt (Lℤ[i.val + 1]'(by omega)) := by
      rcases hγ_simple hst with rfl | ⟨hs0, _⟩ | ⟨hs1, _⟩
      · have hadj₂ := (List.isChain_iff_getElem.mp hLℤ_chain) j.val (by omega)
        have hne_set : ({Lℤ[i.val]'(by omega), Lℤ[i.val + 1]'(by omega)} : Set (ℤ × ℤ)) ≠
            {Lℤ[j.val]'(by omega), Lℤ[j.val + 1]'(by omega)} := fun hset ↦ by
          have h1 : (Lℤ[i.val]'(by omega)) ∈ ({Lℤ[j.val]'(by omega),
              Lℤ[j.val + 1]'(by omega)} : Set (ℤ × ℤ)) := hset ▸ Or.inl rfl
          have h2 : (Lℤ[i.val + 1]'(by omega)) ∈ ({Lℤ[j.val]'(by omega),
              Lℤ[j.val + 1]'(by omega)} : Set (ℤ × ℤ)) := hset ▸ Or.inr rfl
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            have ha := (List.Nodup.getElem_inj_iff hLℤ_nodup).mp h1 <;>
            have hb := (List.Nodup.getElem_inj_iff hLℤ_nodup).mp h2
          · exact hij (Fin.ext ha)
          · exact hij (Fin.ext ha)
          · omega
          · omega
        exact (segment_intGridPt_inter hadj₁ hadj₂ hne_set hz₁ ((hs.symm.trans ht) ▸ hz₂)).1
      · have hv : z₁ = intGridPt (Lℤ[0]'(by omega)) := by rw [← hs, hs0, γ₀.source]
        exact hv ▸ hgrid_end hadj₁ (hv ▸ hz₁)
      · have hv : z₁ = intGridPt (Lℤ[Lℤ.length - 1]'(by omega)) := by rw [← hs, hs1, γ₀.target]
        exact hv ▸ hgrid_end hadj₁ (hv ▸ hz₁)
    rcases hz₁_end with h | h <;> simp [h]
  exact ⟨x₀, γ, Lℤ, by omega, hLℤ_nodup, hLℤ_chain, hLℤ_im, hJ, hopen, hball_in,
    ⟨hγ_rng_edge, hedge_inter⟩, hsep⟩

/-- **Annulus brick-wall grid separation**: strengthens `exists_jordanCurve_annulus_disjoint` by
also exposing the integer brick-wall grid chain `Lℤ` whose scaled `annulusMap r₁ r₂` edges form
`Γ`, with distinct edges meeting only at their shared grid endpoints. -/
theorem exists_jordanCurve_annulus_grid_disjoint
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {B T K : Set ℂ} (hB_comp : IsCompact B) (hT_comp : IsCompact T) (hK_comp : IsCompact K)
    (hinner : Metric.sphere (0 : ℂ) r₁ ⊆ B)
    (houter : Metric.sphere (0 : ℂ) r₂ ⊆ T)
    (hdisj : Disjoint B (T ∪ K)) :
    ∃ (N : ℕ) (Lℤ : List (ℤ × ℤ)) (Γ : Set ℂ),
      2 ≤ N ∧ 2 ≤ Lℤ.length ∧ Lℤ.Nodup ∧ Lℤ.IsChain IntGridAdj ∧
      (∀ k (hk : k < Lℤ.length), 0 < (Lℤ[k]'hk).2 ∧ (Lℤ[k]'hk).2 < 2 * (N : ℤ)) ∧
      IsJordanCurve Γ ∧ Γ ⊆ openAnnulus r₁ r₂ ∧
      closedBall (0 : ℂ) r₁ ⊆ jordanInside Γ ∧ Disjoint Γ (B ∪ T ∪ K) ∧
      (let edge (i : Fin (Lℤ.length - 1)) : Set ℂ :=
        annulusMap r₁ r₂ ''
          ((fun z : ℂ ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z) ''
            segment ℝ (intGridPt (Lℤ[i.val]'(by omega)))
              (intGridPt (Lℤ[i.val + 1]'(by omega))))
       Γ = (⋃ i : Fin (Lℤ.length - 1), edge i) ∧
       ∀ i j : Fin (Lℤ.length - 1), i ≠ j →
         edge i ∩ edge j ⊆
           {annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val]'(by omega))),
            annulusMap r₁ r₂ (((1 / (2 * N : ℝ) : ℝ) : ℂ) *
              intGridPt (Lℤ[i.val + 1]'(by omega)))}) := by
  classical
  obtain ⟨δ, hδ, hdist⟩ :=
    exists_pos_dist_of_isCompact_disjoint hB_comp (hT_comp.union hK_comp) hdisj
  obtain ⟨N, hN_ge, hdiam_lt⟩ :
      ∃ N : ℕ, 2 ≤ N ∧ (4 * π * r₂) / (N : ℝ) + (r₂ - r₁) / (2 * N : ℝ) < δ := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((4 * π * r₂ + (r₂ - r₁) / 2) / δ)
    refine ⟨max N0 2, le_max_right _ _, ?_⟩
    have hNpos : (0 : ℝ) < (max N0 2 : ℕ) := by positivity
    have hN0_le : (N0 : ℝ) ≤ (max N0 2 : ℕ) := by exact_mod_cast le_max_left N0 2
    have hNgt := (div_lt_iff₀ hδ).mp (hN0.trans_le hN0_le)
    rw [show (4 * π * r₂) / ((max N0 2 : ℕ) : ℝ) + (r₂ - r₁) / (2 * ((max N0 2 : ℕ) : ℝ)) =
      (4 * π * r₂ + (r₂ - r₁) / 2) / ((max N0 2 : ℕ) : ℝ) by field_simp, div_lt_iff₀ hNpos]
    linarith
  let Cell := Fin (2 * N) × Fin (2 * N)
  let UB : Set Cell := {q | (cycBrick r₁ r₂ N q.1 q.2 ∩ B).Nonempty}
  have hUB_brick : ∀ {j₁ j₂ r : Fin (2 * N)},
      cycBrickId N j₁.val r.val = cycBrickId N j₂.val r.val →
      ((j₁, r) ∈ UB ↔ (j₂, r) ∈ UB) := fun {j₁ j₂ r} hid ↦ by
    have hbeq : cycBrick r₁ r₂ N j₁ r = cycBrick r₁ r₂ N j₂ r := by unfold cycBrick; simp only [hid]
    change (cycBrick r₁ r₂ N j₁ r ∩ B).Nonempty ↔ (cycBrick r₁ r₂ N j₂ r ∩ B).Nonempty; rw [hbeq]
  have hbot_UB : ∀ j : Fin (2 * N), (j, ⟨0, by omega⟩) ∈ UB := fun j ↦ by
    let x : ℝ := (j.val : ℝ) / (2 * N)
    have hw_sph : annulusMap r₁ r₂ (x : ℂ) ∈ Metric.sphere (0 : ℂ) r₁ := by
      simpa [mem_sphere_zero_iff_norm] using norm_annulusMap hr₁ hr₁₂ (z := (x : ℂ)) (by simp)
    refine ⟨_, cycCell_subset_cycBrick r₁ r₂ N j ⟨0, by omega⟩ ?_, hinner hw_sph⟩
    exact ⟨(x : ℂ), ⟨⟨by rw [Complex.ofReal_re], by
        rw [Complex.ofReal_re]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩,
      ⟨by simp, by simp⟩⟩, rfl⟩
  have htop_notUB : ∀ j : Fin (2 * N), (j, ⟨2 * N - 1, by omega⟩) ∉ UB := by
    intro j ⟨z, hzBrick, hzB⟩
    let x : ℝ := (j.val : ℝ) / (2 * N); let w : ℂ := annulusMap r₁ r₂ ((x : ℂ) + Complex.I)
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) r₂ := by
      simpa [w, mem_sphere_zero_iff_norm] using
        norm_annulusMap hr₁ hr₁₂ (z := (x : ℂ) + Complex.I) (by simp)
    have hwCell : w ∈ cycCell r₁ r₂ N j ⟨2 * N - 1, by omega⟩ := by
      have h1 : (((2 * N - 1 : ℕ) : ℝ) + 1) / (2 * N : ℝ) = 1 := by
        rw [show ((2 * N - 1 : ℕ) : ℝ) + 1 = (2 * N : ℝ) by
          exact_mod_cast (by omega : 2 * N - 1 + 1 = 2 * N), div_self (by positivity)]
      have hlo : ((2 * N - 1 : ℕ) : ℝ) / (2 * N : ℝ) ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < 2 * N)).mpr (by exact_mod_cast Nat.sub_le (2 * N) 1)
      exact ⟨(x : ℂ) + Complex.I,
        ⟨⟨by simp only [add_re, ofReal_re, I_re, add_zero]; exact le_rfl,
          by simp only [add_re, ofReal_re, I_re, add_zero]
             exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩,
         ⟨by simp [hlo], by simp [h1]⟩⟩, rfl⟩
    have hd1 : δ ≤ dist z w := hdist z hzB w (Or.inl (houter hw_sph))
    have hd2 := dist_le_of_mem_cycBrick hr₁ hr₁₂ hN_ge hzBrick
      (cycCell_subset_cycBrick r₁ r₂ N _ _ hwCell)
    linarith
  let stepRel : Cell → Cell → Prop := fun p q ↦ cycCellAdj p q ∧ p ∉ UB ∧ q ∉ UB
  let Wtop : Set Cell :=
    {q | Relation.ReflTransGen stepRel (⟨0, by omega⟩, ⟨2 * N - 1, by omega⟩) q}
  have htop_Wtop : ∀ j : Fin (2 * N), (j, ⟨2 * N - 1, by omega⟩) ∈ Wtop := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      exact Relation.ReflTransGen.tail (ih (by omega))
        ⟨Or.inr ⟨rfl, Or.inl (Nat.mod_eq_of_lt hj)⟩,
         htop_notUB ⟨j, by omega⟩, htop_notUB ⟨j + 1, hj⟩⟩
  have hWtop_notUB : ∀ {q}, q ∈ Wtop → q ∉ UB := by
    intro q hq
    induction hq with
    | refl => exact htop_notUB ⟨0, by omega⟩
    | tail _ hstep => exact hstep.2.2
  have hWtop_brick : ∀ {j₁ j₂ r : Fin (2 * N)},
      cycBrickId N j₁.val r.val = cycBrickId N j₂.val r.val →
      ((j₁, r) ∈ Wtop ↔ (j₂, r) ∈ Wtop) := by
    intro j₁ j₂ r hid
    rcases cycBrickId_eq_cases hN_ge hid with rfl | h12 | h21
    · rfl
    · have hadj : cycCellAdj (j₁, r) (j₂, r) := Or.inr ⟨rfl, Or.inl h12⟩
      exact ⟨fun h1 ↦ .tail h1 ⟨hadj, hWtop_notUB h1, (hUB_brick hid).not.mp (hWtop_notUB h1)⟩,
        fun h2 ↦ .tail h2
          ⟨cycCellAdj_symm hadj, hWtop_notUB h2, (hUB_brick hid).not.mpr (hWtop_notUB h2)⟩⟩
    · have hadj : cycCellAdj (j₁, r) (j₂, r) := Or.inr ⟨rfl, Or.inr h21⟩
      exact ⟨fun h1 ↦ .tail h1 ⟨hadj, hWtop_notUB h1, (hUB_brick hid).not.mp (hWtop_notUB h1)⟩,
        fun h2 ↦ .tail h2
          ⟨cycCellAdj_symm hadj, hWtop_notUB h2, (hUB_brick hid).not.mpr (hWtop_notUB h2)⟩⟩
  let col : Fin (2 * N) → Fin (2 * N) → Bool := fun j r ↦ decide ((j, r) ∉ Wtop)
  have hcol_brick : ∀ {j₁ j₂ r : Fin (2 * N)},
      cycBrickId N j₁.val r.val = cycBrickId N j₂.val r.val → col j₁ r = col j₂ r := fun hid ↦ by
    simp only [col, hWtop_brick hid]
  have hcol_bot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true := fun j ↦ by
    simp only [col, decide_eq_true_eq]; exact fun hW ↦ hWtop_notUB hW (hbot_UB j)
  have hcol_top : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false := fun j ↦ by
    simp only [col, decide_eq_false_iff_not, not_not]; exact htop_Wtop j
  obtain ⟨x₀, γ, Lℤ, hlen, hnd, hch, him, hJ, hopen, hball, hedge, hsep⟩ :=
    cycLoop_of_col hr₁ hr₁₂ hN_ge col hcol_brick hcol_bot hcol_top
  refine ⟨N, Lℤ, range γ, hN_ge, hlen, hnd, hch, him, hJ, hopen, hball, ?_, hedge⟩
  rw [Set.disjoint_left]
  rintro z ⟨t, rfl⟩ hzBTK
  obtain ⟨c₁, c₂, hadj, hcol, h1, h2⟩ := hsep t
  have hpair : (c₁ ∈ Wtop ∧ c₂ ∈ UB) ∨ (c₂ ∈ Wtop ∧ c₁ ∈ UB) := by
    by_cases hW1 : c₁ ∈ Wtop
    · left; refine ⟨hW1, ?_⟩
      have hW2 : c₂ ∉ Wtop := fun hW2 ↦ hcol (by simp [col, hW1, hW2])
      by_contra hnotUB2
      exact hW2 (.tail hW1 ⟨hadj, hWtop_notUB hW1, hnotUB2⟩)
    · right
      have hW2 : c₂ ∈ Wtop := by by_contra hW2; exact hcol (by simp [col, hW1, hW2])
      refine ⟨hW2, ?_⟩
      by_contra hnotUB1
      exact hW1 (.tail hW2 ⟨cycCellAdj_symm hadj, hWtop_notUB hW2, hnotUB1⟩)
  have hkill : ∀ cW cX : Cell, cW ∈ Wtop → cX ∈ UB →
      γ t ∈ cycCell r₁ r₂ N cW.1 cW.2 → γ t ∈ cycCell r₁ r₂ N cX.1 cX.2 → False := by
    intro cW cX hW hX hzW hzX
    have hkillTK : γ t ∈ T ∪ K → False := fun hTK ↦ by
      obtain ⟨w, hwBr, hwB⟩ := hX
      have hd1 := hdist w hwB (γ t) hTK
      have hd2 := dist_le_of_mem_cycBrick hr₁ hr₁₂ hN_ge hwBr
        (cycCell_subset_cycBrick r₁ r₂ N _ _ hzX)
      linarith
    rcases hzBTK with (hzB | hzT) | hzK
    · exact hWtop_notUB hW ⟨γ t, cycCell_subset_cycBrick r₁ r₂ N _ _ hzW, hzB⟩
    · exact hkillTK (Or.inl hzT)
    · exact hkillTK (Or.inr hzK)
  rcases hpair with ⟨hW, hX⟩ | ⟨hW, hX⟩
  · exact hkill c₁ c₂ hW hX h1 h2
  · exact hkill c₂ c₁ hW hX h2 h1

/-- **Annulus brick-wall separation**: given compact sets `B, T, K ⊆ ℂ` with
`sphere 0 r₁ ⊆ B`, `sphere 0 r₂ ⊆ T`, and `Disjoint B (T ∪ K)`, constructs a Jordan curve
`Γ ⊆ openAnnulus r₁ r₂` disjoint from `B ∪ T ∪ K` enclosing `closedBall 0 r₁`. -/
theorem exists_jordanCurve_annulus_disjoint {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {B T K : Set ℂ} (hB_comp : IsCompact B) (hT_comp : IsCompact T) (hK_comp : IsCompact K)
    (hinner : Metric.sphere (0 : ℂ) r₁ ⊆ B) (houter : Metric.sphere (0 : ℂ) r₂ ⊆ T)
    (hdisj : Disjoint B (T ∪ K)) :
    ∃ Γ : Set ℂ, IsJordanCurve Γ ∧ Γ ⊆ openAnnulus r₁ r₂ ∧
      closedBall (0 : ℂ) r₁ ⊆ jordanInside Γ ∧ Disjoint Γ (B ∪ T ∪ K) := by
  obtain ⟨_, _, Γ, _, _, _, _, _, hJ, hopen, hball, hdisj', _⟩ :=
    exists_jordanCurve_annulus_grid_disjoint hr₁ hr₁₂ hB_comp hT_comp hK_comp hinner houter hdisj
  exact ⟨Γ, hJ, hopen, hball, hdisj'⟩

end AnnulusBrickWall
end TopologicalSpace
