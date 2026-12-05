module

public import PaperLib.AlgebraicTopology.DiscreteMorse.LexicographicMatching
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv

import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Homotopy Type of Circular Arc Nerve Complexes

Formalizes the cyclic circular-arc nerve complex `circularArcNerve n k` (`𝒩(n, k)`) on `Fin n`
and proves Theorem 3.5 of Adamaszek, Adams, Frick, Peterson, and Previte-Johnson (2016)
(*Nerve complexes of circular arcs*, Discrete & Computational Geometry 56(2), 251–273) strictly
under standard Lean axioms.

Applying the sequential vertex-by-vertex (lexicographic) discrete Morse matching
`DiscreteVectorField.lexMatching` from
`PaperLib.AlgebraicTopology.DiscreteMorse.LexicographicMatching` to `circularArcNerve n k`
yields an exact inductive characterization of the surviving unmatched faces at every stage
`1 ≤ v ≤ n`, determining the exact set of critical simplices at stage `v = n`:
- When `k * (ℓ + 1) = n * ℓ` (equivalently `(n - k) ∣ n`), the critical simplices consist of `{0}`
  together with `n - k - 1` simplices of dimension `2 * ℓ`, so
  `(circularArcNerve n k).Realization ≃ₕ TopCat.sphereBouquet (n - k - 1) (2 * ℓ)`.
- When `n * ℓ < k * (ℓ + 1)` and `k * (ℓ + 2) < n * (ℓ + 1)`, the critical simplices consist of
  `{0}` together with a single simplex of dimension `2 * ℓ + 1`, so
  `(circularArcNerve n k).Realization ≃ₕ TopCat.sphere (2 * ℓ + 1)`.

## Main declarations

- `PreAbstractSimplicialComplex.cyclicArc`, `PreAbstractSimplicialComplex.mem_cyclicArc_iff`:
  cyclic arcs of length `k + 1` in `Fin n`.
- `PreAbstractSimplicialComplex.circularArcNerve`,
  `PreAbstractSimplicialComplex.mem_circularArcNerve_iff`,
  `PreAbstractSimplicialComplex.mem_circularArcNerve_iff_subset_cyclicArc`,
  `PreAbstractSimplicialComplex.mem_circularArcNerve_iff_exists_missing_block`: the cyclic arc
  nerve complex `𝒩(n, k)` and its cyclic-arc and missing-block characterizations.
- `PreAbstractSimplicialComplex.circularArcNerve_homotopyEquiv_sphereBouquet`: even-dimensional
  sphere-bouquet case of Theorem 3.5 (`k * (ℓ + 1) = n * ℓ`).
- `PreAbstractSimplicialComplex.circularArcNerve_homotopyEquiv_sphereBouquet_odd`,
  `PreAbstractSimplicialComplex.circularArcNerve_homotopyEquiv_sphere`: odd-dimensional sphere
  case of Theorem 3.5 (`n * ℓ < k * (ℓ + 1)` and `k * (ℓ + 2) < n * (ℓ + 1)`).
- `PreAbstractSimplicialComplex.circularArcNerveZeroHomeomorphFin`,
  `PreAbstractSimplicialComplex.circularArcNerve_zero_homotopyEquiv_fin`,
  `PreAbstractSimplicialComplex.circularArcNerve_zero_homotopyEquiv_sphereBouquet`: the `k = 0`
  discrete-space characterization.
- Concrete witnesses on `(n, k) = (6, 3)`, `(5, 2)`, and `(7, 4)`.
-/

public section

open scoped ContinuousMap

universe u

namespace PreAbstractSimplicialComplex

/-! ### 1. Cyclic arcs and the circular arc nerve complex -/

section Defs

/-- The cyclic arc of `k + 1` consecutive vertices in `Fin n` starting at `i : Fin n`: all
`x : Fin n` with cyclic forward distance `(x.1 + n - i.1) % n ≤ k`. -/
def cyclicArc (n k : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ (x.1 + n - i.1) % n ≤ k

/-- Membership characterization for `cyclicArc n k i`. -/
@[simp, grind =]
theorem mem_cyclicArc_iff {n k : ℕ} {i x : Fin n} :
    x ∈ cyclicArc n k i ↔ (x.1 + n - i.1) % n ≤ k := by
  change x ∈ Finset.univ.filter (fun y : Fin n ↦ (y.1 + n - i.1) % n ≤ k) ↔ _
  simp

/-- The cyclic circular-arc nerve complex `𝒩(n, k)` on `Fin n`: a nonempty subset `σ ⊆ Fin n` is
a face if and only if it is contained in some cyclic arc `cyclicArc n k i`. -/
def circularArcNerve (n k : ℕ) : PreAbstractSimplicialComplex (Fin n) where
  faces := { σ : Finset (Fin n) | σ.Nonempty ∧ ∃ i : Fin n, ∀ x ∈ σ, (x.1 + n - i.1) % n ≤ k }
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, i, hi⟩
    exact ⟨hσ, fun τ hτσ hτne ↦ ⟨hτne, i, fun x hx ↦ hi x (hτσ hx)⟩⟩

/-- Membership characterization for `circularArcNerve n k` via cyclic forward distances. -/
@[simp, grind =]
theorem mem_circularArcNerve_iff {n k : ℕ} {σ : Finset (Fin n)} :
    σ ∈ circularArcNerve n k ↔
      σ.Nonempty ∧ ∃ i : Fin n, ∀ x ∈ σ, (x.1 + n - i.1) % n ≤ k := Iff.rfl

/-- Membership characterization for `circularArcNerve n k` via containment in a cyclic arc. -/
theorem mem_circularArcNerve_iff_subset_cyclicArc {n k : ℕ} {σ : Finset (Fin n)} :
    σ ∈ circularArcNerve n k ↔ σ.Nonempty ∧ ∃ i : Fin n, σ ⊆ cyclicArc n k i := by
  simp only [mem_circularArcNerve_iff, Finset.subset_iff, mem_cyclicArc_iff]

/-- Missing-block characterization of `circularArcNerve n k`: when `0 < n` and `k < n`, a nonempty
subset `σ ⊆ Fin n` lies in `circularArcNerve n k` if and only if it avoids some cyclic block of
`n - 1 - k` consecutive vertices. -/
theorem mem_circularArcNerve_iff_exists_missing_block {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {σ : Finset (Fin n)} :
    σ ∈ circularArcNerve n k ↔
      σ.Nonempty ∧ ∃ i : Fin n, ∀ j < n - 1 - k,
        (⟨(i.1 + j) % n, Nat.mod_lt _ hn⟩ : Fin n) ∉ σ := by
  rw [mem_circularArcNerve_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i₀, hi₀⟩
    refine ⟨⟨(i₀.1 + k + 1) % n, Nat.mod_lt _ hn⟩, fun j hj hmem ↦ ?_⟩
    have hle := hi₀ _ hmem
    dsimp only at hle
    have hsum_mod : ((i₀.1 + k + 1) % n + j) % n = (i₀.1 + (k + 1 + j)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hsum_mod] at hle
    have hdist : ((i₀.1 + (k + 1 + j)) % n + n - i₀.1) % n = k + 1 + j := by
      have hilt : i₀.1 < n := i₀.2
      by_cases hlt : i₀.1 + (k + 1 + j) < n
      · rw [Nat.mod_eq_of_lt hlt]
        have : i₀.1 + (k + 1 + j) + n - i₀.1 = (k + 1 + j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (i₀.1 + (k + 1 + j)) % n = i₀.1 + (k + 1 + j) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : i₀.1 + (k + 1 + j) - n + n - i₀.1 = k + 1 + j := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hdist] at hle; omega
  · rintro ⟨i, hi⟩
    set m := n - 1 - k
    refine ⟨⟨(i.1 + m) % n, Nat.mod_lt _ hn⟩, fun x hx ↦ ?_⟩
    set r := (x.1 + n - i.1) % n
    have hr_lt : r < n := Nat.mod_lt _ hn
    have hi_lt : i.1 < n := i.2
    have hx_lt : x.1 < n := x.2
    have hr_le : i.1 ≤ x.1 → r = x.1 - i.1 := fun hix ↦ by
      have : x.1 + n - i.1 = (x.1 - i.1) + n := by omega
      simp only [r, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.1 - i.1 < n)]
    have hr_gt : x.1 < i.1 → r = x.1 + n - i.1 := fun hix ↦ by
      simp only [r, Nat.mod_eq_of_lt (by omega : x.1 + n - i.1 < n)]
    have hxr : x = ⟨(i.1 + r) % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext; dsimp only
      by_cases hix : i.1 ≤ x.1
      · rw [hr_le hix, show i.1 + (x.1 - i.1) = x.1 by omega, Nat.mod_eq_of_lt hx_lt]
      · rw [hr_gt (by omega), show i.1 + (x.1 + n - i.1) = x.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
    have hmr : m ≤ r := by by_contra hlt; exact hi r (Nat.lt_of_not_ge hlt) (hxr ▸ hx)
    dsimp only
    have hdist : (x.1 + n - (i.1 + m) % n) % n = r - m := by
      by_cases hsum : i.1 + m < n
      · rw [Nat.mod_eq_of_lt hsum]
        by_cases hix : i.1 ≤ x.1
        · have := hr_le hix
          rw [show x.1 + n - (i.1 + m) = (r - m) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have := hr_gt (by omega)
          rw [show x.1 + n - (i.1 + m) = r - m by omega, Nat.mod_eq_of_lt (by omega)]
      · have hmod_eq : (i.1 + m) % n = i.1 + m - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]
        have hix : x.1 < i.1 := by by_contra hge; have := hr_le (by omega); omega
        have := hr_gt hix
        rw [show x.1 + n - (i.1 + m - n) = (r - m) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdist]; omega

end Defs

/-! ### 2. Inductive characterization of `lexUnmatched (circularArcNerve n k) v` -/

section LexicographicInvariant

private theorem min'_insert_eq_of_lt {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hu : u.1 < (s.min' hne).1) :
    ((insert u s).min' (Finset.insert_nonempty u s)).1 = u.1 :=
  le_antisymm (Finset.min'_le _ u (Finset.mem_insert_self u s))
    (Finset.le_min' _ _ u fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_rfl)
      fun hx' ↦ le_of_lt (lt_of_lt_of_le hu (Finset.min'_le s x hx')))

private theorem min'_insert_eq_of_le {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hu : (s.min' hne).1 ≤ u.1) :
    ((insert u s).min' (Finset.insert_nonempty u s)).1 = (s.min' hne).1 :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem s hne)))
    (Finset.le_min' _ _ _ fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hu) (Finset.min'_le s x))

private theorem max'_insert_eq_of_le {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hu : u.1 ≤ (s.max' hne).1) :
    ((insert u s).max' (Finset.insert_nonempty u s)).1 = (s.max' hne).1 :=
  le_antisymm (Finset.max'_le _ _ _ fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hu) (Finset.le_max' s x))
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.max'_mem s hne)))

private theorem max'_insert_eq_of_gt {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hu : (s.max' hne).1 < u.1) :
    ((insert u s).max' (Finset.insert_nonempty u s)).1 = u.1 :=
  le_antisymm (Finset.max'_le _ _ u fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_rfl)
      fun hx' ↦ le_of_lt (lt_of_le_of_lt (Finset.le_max' s x hx') hu))
    (Finset.le_max' _ u (Finset.mem_insert_self u s))

private theorem min'_erase_eq_of_ne {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hne' : (s.erase u).Nonempty) (hu : u.1 ≠ (s.min' hne).1) :
    ((s.erase u).min' hne').1 = (s.min' hne).1 :=
  le_antisymm (Finset.min'_le _ _
      (Finset.mem_erase.mpr ⟨fun h ↦ hu (congrArg Fin.val h).symm, Finset.min'_mem s hne⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ Finset.min'_le s x (Finset.mem_of_mem_erase hx))

private theorem max'_erase_eq_of_ne {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hne' : (s.erase u).Nonempty) (hu : u.1 ≠ (s.max' hne).1) :
    ((s.erase u).max' hne').1 = (s.max' hne).1 :=
  le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ Finset.le_max' s x (Finset.mem_of_mem_erase hx))
    (Finset.le_max' _ _
      (Finset.mem_erase.mpr ⟨fun h ↦ hu (congrArg Fin.val h).symm, Finset.max'_mem s hne⟩))

private theorem min'_erase_gt_of_eq {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hne' : (s.erase u).Nonempty) (hu : u.1 = (s.min' hne).1) :
    u.1 < ((s.erase u).min' hne').1 := by
  have hm := Finset.min'_mem (s.erase u) hne'
  exact lt_of_le_of_ne (hu ▸ Finset.min'_le s _ (Finset.mem_of_mem_erase hm))
    (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm)).symm

private theorem max'_erase_lt_of_eq {n : ℕ} {s : Finset (Fin n)} (hne : s.Nonempty)
    {u : Fin n} (hne' : (s.erase u).Nonempty) (hu : u.1 = (s.max' hne).1) :
    ((s.erase u).max' hne').1 < u.1 := by
  have hm := Finset.max'_mem (s.erase u) hne'
  exact lt_of_le_of_ne (hu ▸ Finset.le_max' s _ (Finset.mem_of_mem_erase hm))
    (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm))

/-- Inductive invariant characterizing `lexUnmatched (circularArcNerve n k) v` for `1 ≤ v ≤ n`,
where `m = n - 1 - k` and `d = m + 1`. -/
private def InUnmatched (n m v : ℕ) (hn : 2 ≤ n) (s : Finset (Fin n)) : Prop :=
  s = {⟨0, by omega⟩} ∨
  ∃ (hne : s.Nonempty),
    (⟨0, by omega⟩ : Fin n) ∉ s ∧
    let a := (s.min' hne).1
    let b := (s.max' hne).1
    let d := m + 1
    (1 ≤ a ∧ a ≤ m ∧ n - m ≤ b ∧ b ≤ n - 1 ∧ b - a ≤ n - d) ∧
    (∀ x ∈ s, x.1 < b → ∃ y ∈ s, x.1 < y.1 ∧ y.1 ≤ x.1 + m) ∧
    (let u := min (v - 1) m
     if u < a then n - d + u + 1 ≤ b
     else b = n - d + a ∧ ∀ x ∈ s, ¬ (a < x.1 ∧ x.1 ≤ m)) ∧
    (∀ w, d ≤ w → w < v → w ≤ b →
      (w % d = 0 → ∃ hw : w < n, ⟨w, hw⟩ ∈ s ∧
        ∀ x ∈ s, ¬ (w < x.1 ∧ x.1 < w + a ∧ x.1 ≤ b)) ∧
      (w % d = a → ∃ hw : w < n, ⟨w, hw⟩ ∈ s ∧
        ∀ x ∈ s, ¬ (w < x.1 ∧ x.1 < (w / d + 1) * d ∧ x.1 ≤ b)))

private theorem notMem_circularArcNerve_insert_zero_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    {s : Finset (Fin n)} (hne : s.Nonempty) (h0 : (⟨0, by omega⟩ : Fin n) ∉ s) :
    insert (⟨0, by omega⟩ : Fin n) s ∉ circularArcNerve n k ↔
      (s.min' hne).1 ≤ n - 1 - k ∧ n - (n - 1 - k) ≤ (s.max' hne).1 ∧
      ∀ x ∈ s, x.1 < (s.max' hne).1 → ∃ y ∈ s, x.1 < y.1 ∧ y.1 ≤ x.1 + (n - 1 - k) := by
  set m := n - 1 - k
  have hm_pos : 1 ≤ m := by omega
  have h0_lt : 0 < n := by omega
  rw [mem_circularArcNerve_iff_exists_missing_block h0_lt (by omega)]
  simp only [Finset.insert_nonempty, true_and, not_exists, not_forall, not_not]
  set a := (s.min' hne).1
  set b := (s.max' hne).1
  have ha_pos : 1 ≤ a := by
    by_contra hlt
    exact h0 ((Fin.ext (by dsimp only; omega) : s.min' hne = ⟨0, h0_lt⟩) ▸ Finset.min'_mem s hne)
  have hb_lt : b < n := (s.max' hne).2
  constructor
  · intro hall
    have ha_le : a ≤ m := by
      obtain ⟨j, hj, hmem⟩ := hall ⟨1, by omega⟩
      dsimp only at hmem
      have hmod : (1 + j) % n = 1 + j := Nat.mod_eq_of_lt (by omega)
      have hne0 : (⟨(1 + j) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) ≠ ⟨0, h0_lt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hmem' := (Finset.mem_insert.mp hmem).resolve_left hne0
      have hmin : a ≤ (1 + j) % n := Finset.min'_le s _ hmem'
      omega
    have hb_ge : n - m ≤ b := by
      obtain ⟨j, hj, hmem⟩ := hall ⟨n - m, by omega⟩
      dsimp only at hmem
      have hmod : (n - m + j) % n = n - m + j := Nat.mod_eq_of_lt (by omega)
      have hne0 : (⟨(n - m + j) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) ≠ ⟨0, h0_lt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hmem' := (Finset.mem_insert.mp hmem).resolve_left hne0
      have hmax : (n - m + j) % n ≤ b := Finset.le_max' s _ hmem'
      omega
    refine ⟨ha_le, hb_ge, fun x hx hxb ↦ ?_⟩
    by_cases hxm : x.1 + m < n
    · obtain ⟨j, hj, hmem⟩ := hall ⟨x.1 + 1, by omega⟩
      dsimp only at hmem
      have hmod : (x.1 + 1 + j) % n = x.1 + 1 + j := Nat.mod_eq_of_lt (by omega)
      have hne0 : (⟨(x.1 + 1 + j) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) ≠ ⟨0, h0_lt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hmem' := (Finset.mem_insert.mp hmem).resolve_left hne0
      exact ⟨⟨(x.1 + 1 + j) % n, Nat.mod_lt _ h0_lt⟩, hmem',
        by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨s.max' hne, Finset.max'_mem s hne, hxb, by omega⟩
  · rintro ⟨ha_le, hb_ge, hjump⟩ i
    by_cases hi0 : i.1 = 0
    · refine ⟨0, hm_pos, ?_⟩
      have heq : (⟨(i.1 + 0) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = ⟨0, h0_lt⟩ :=
        Fin.ext (by simp [hi0])
      rw [heq]; exact Finset.mem_insert_self _ _
    · by_cases hia : i.1 ≤ a
      · refine ⟨a - i.1, by omega, ?_⟩
        have heq : (⟨(i.1 + (a - i.1)) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = s.min' hne := by
          apply Fin.ext; dsimp only
          rw [show i.1 + (a - i.1) = a by omega, Nat.mod_eq_of_lt (s.min' hne).2]
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.min'_mem s hne)
      · by_cases hib : i.1 ≤ b
        · let S := s.filter fun z : Fin n ↦ z.1 < i.1
          have hSne : S.Nonempty := ⟨s.min' hne,
            Finset.mem_filter.mpr ⟨Finset.min'_mem s hne, by omega⟩⟩
          let x := S.max' hSne
          have hxS := Finset.max'_mem S hSne
          obtain ⟨y, hy_in, hxy, hy_le⟩ :=
            hjump x (Finset.mem_filter.mp hxS).1 (by have := (Finset.mem_filter.mp hxS).2; omega)
          have hiy : i.1 ≤ y.1 := by
            by_contra hlt
            have hle := Finset.le_max' S y (Finset.mem_filter.mpr ⟨hy_in, by omega⟩)
            omega
          refine ⟨y.1 - i.1, by have := (Finset.mem_filter.mp hxS).2; omega, ?_⟩
          have heq : (⟨(i.1 + (y.1 - i.1)) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = y := by
            apply Fin.ext; dsimp only
            rw [show i.1 + (y.1 - i.1) = y.1 by omega, Nat.mod_eq_of_lt y.2]
          rw [heq]; exact Finset.mem_insert_of_mem hy_in
        · refine ⟨n - i.1, by omega, ?_⟩
          have heq : (⟨(i.1 + (n - i.1)) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = ⟨0, h0_lt⟩ := by
            apply Fin.ext; dsimp only
            rw [show i.1 + (n - i.1) = n by omega, Nat.mod_self]
          rw [heq]; exact Finset.mem_insert_self _ _

private theorem mem_lexUnmatched_one_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    {s : Finset (Fin n)} :
    s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve n k) 1 ↔
      InUnmatched n (n - 1 - k) 1 hn s := by
  set m := n - 1 - k
  have h0_lt : 0 < n := by omega
  rw [DiscreteVectorField.mem_lexUnmatched_succ (circularArcNerve n k) h0_lt]
  simp only [DiscreteVectorField.mem_lexUnmatched_zero]
  split_ifs with h0s
  · constructor
    · rintro ⟨hsK, herase⟩
      left
      by_contra hne_sing
      have hne_er : (s.erase ⟨0, h0_lt⟩).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne_sing; ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx; by_contra hx0
          have : x ∈ s.erase ⟨0, h0_lt⟩ := Finset.mem_erase.mpr ⟨hx0, hx⟩
          rw [hemp] at this; exact Finset.notMem_empty x this
        · rintro rfl; exact h0s
      exact herase (((circularArcNerve n k).isRelLowerSet_faces hsK).2
        (Finset.erase_subset _ s) hne_er)
    · rintro (rfl | ⟨_, h0not, _⟩)
      · refine ⟨(mem_circularArcNerve_iff).mpr ⟨Finset.singleton_nonempty _, ⟨0, h0_lt⟩, ?_⟩, ?_⟩
        · intro x hx; rw [Finset.mem_singleton.mp hx]; simp
        · intro h; have := ((circularArcNerve n k).isRelLowerSet_faces h).1; simp at this
      · exact absurd h0s h0not
  · constructor
    · rintro ⟨hsK, hins⟩
      right
      have hne : s.Nonempty := ((circularArcNerve n k).isRelLowerSet_faces hsK).1
      obtain ⟨ha_le, hb_ge, hjump⟩ :=
        (notMem_circularArcNerve_insert_zero_iff hn hk hne h0s).mp hins
      set a := (s.min' hne).1
      set b := (s.max' hne).1
      have ha_pos : 1 ≤ a := by
        by_contra hlt
        exact h0s ((Fin.ext (by dsimp only; omega) : s.min' hne = ⟨0, h0_lt⟩) ▸
          Finset.min'_mem s hne)
      have hb_le : b ≤ n - 1 := by have := (s.max' hne).2; omega
      have hba : b - a ≤ n - (m + 1) := by
        obtain ⟨_, i, hi⟩ :=
          (mem_circularArcNerve_iff_exists_missing_block h0_lt (by omega)).mp hsK
        have hex0 : ∃ j < m, (⟨(i.1 + j) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = ⟨0, h0_lt⟩ := by
          by_contra hno; push Not at hno; apply hins
          rw [mem_circularArcNerve_iff_exists_missing_block h0_lt (by omega)]
          refine ⟨Finset.insert_nonempty _ _, i, fun j hj hmem ↦ ?_⟩
          rcases Finset.mem_insert.mp hmem with h0eq | hsin
          · exact hno j hj h0eq
          · exact hi j hj hsin
        obtain ⟨j₀, hj₀, hj₀_eq⟩ := hex0
        have hj₀_val : (i.1 + j₀) % n = 0 := congrArg Fin.val hj₀_eq
        by_cases hi0 : i.1 = 0
        · have ham : m ≤ a := by
            by_contra hlt
            have heq : (⟨(i.1 + a) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = s.min' hne := by
              apply Fin.ext; dsimp only
              rw [hi0, zero_add, Nat.mod_eq_of_lt (s.min' hne).2]
            exact hi a (by omega) (heq ▸ Finset.min'_mem s hne)
          omega
        · have hij₀ : i.1 + j₀ = n := by
            have hilt : i.1 < n := i.2
            obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hj₀_val
            rcases c with _ | _ | c
            · omega
            · omega
            · have : i.1 + j₀ < 2 * n := by omega
              nlinarith
          have hb_lt_i : b < i.1 := by
            by_contra hge
            have heq : (⟨(i.1 + (b - i.1)) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) = s.max' hne := by
              apply Fin.ext; dsimp only
              rw [show i.1 + (b - i.1) = b by omega, Nat.mod_eq_of_lt (s.max' hne).2]
            exact hi (b - i.1) (by omega) (heq ▸ Finset.max'_mem s hne)
          have ha_ge : m - (n - i.1) ≤ a := by
            by_contra hlt
            have heq : (⟨(i.1 + ((n - i.1) + a)) % n, Nat.mod_lt _ h0_lt⟩ : Fin n) =
                s.min' hne := by
              apply Fin.ext; dsimp only
              rw [show i.1 + ((n - i.1) + a) = a + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (s.min' hne).2]
            exact hi ((n - i.1) + a) (by omega) (heq ▸ Finset.min'_mem s hne)
          omega
      refine ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, ?_, fun w _ hw ↦ by omega⟩
      dsimp only
      rw [Nat.sub_self, Nat.zero_min, ite_eq_left_iff.mpr (by omega)]
      omega
    · rintro (rfl | ⟨hne, _, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, _, _⟩)
      · exact absurd (Finset.mem_singleton_self _) h0s
      · refine ⟨?_, (notMem_circularArcNerve_insert_zero_iff hn hk hne h0s).mpr
          ⟨ha_le, hb_ge, hjump⟩⟩
        rw [mem_circularArcNerve_iff_exists_missing_block h0_lt (by omega)]
        set a := (s.min' hne).1
        set b := (s.max' hne).1
        refine ⟨hne, ⟨(b + 1) % n, Nat.mod_lt _ h0_lt⟩, fun j hj hmem ↦ ?_⟩
        dsimp only at hmem
        have hmod : ((b + 1) % n + j) % n = (b + 1 + j) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hmin_le : a ≤ (b + 1 + j) % n := by
          have : a ≤ ((b + 1) % n + j) % n := Finset.min'_le s _ hmem; rwa [hmod] at this
        have hle_max : (b + 1 + j) % n ≤ b := by
          have : ((b + 1) % n + j) % n ≤ b := Finset.le_max' s _ hmem; rwa [hmod] at this
        by_cases hlt : b + 1 + j < n
        · rw [Nat.mod_eq_of_lt hlt] at hle_max; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmin_le; omega

private theorem inUnmatched_step_head {n m v : ℕ} (hn : 2 ≤ n) (hmn : m < n)
    (hv1 : 1 ≤ v) (hvm : v ≤ m) {s : Finset (Fin n)} (hs : InUnmatched n m v hn s) :
    (if (⟨v, by omega⟩ : Fin n) ∈ s then ¬ InUnmatched n m v hn (s.erase ⟨v, by omega⟩)
     else ¬ InUnmatched n m v hn (insert ⟨v, by omega⟩ s)) ↔
      InUnmatched n m (v + 1) hn s := by
  set u : Fin n := ⟨v, by omega⟩
  have hu_val : u.1 = v := rfl
  rcases hs with rfl | ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, hhead, _⟩
  · have hu_not : u ∉ ({⟨0, by omega⟩} : Finset (Fin n)) := by
      simp only [Finset.mem_singleton]
      intro h; have := congrArg Fin.val h; dsimp only [u] at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
    refine ⟨fun _ ↦ Or.inl rfl, fun _ h ↦ ?_⟩
    rcases h with heq | ⟨_, h0not, _⟩
    · exact hu_not (heq ▸ Finset.mem_insert_self u _)
    · exact h0not (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · set a := (s.min' hne).1
    set b := (s.max' hne).1
    have humin_v : min (v - 1) m = v - 1 := by omega
    have humin_s : min v m = v := by omega
    have hne_zero : s ≠ {⟨0, by omega⟩} := fun h ↦ h0s (h ▸ Finset.mem_singleton_self _)
    rcases lt_trichotomy v a with hva | hva | hav
    · have hu_not : u ∉ s := fun h ↦ by have := Finset.min'_le s u h; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
      have hhead_v : n - (m + 1) + (v - 1) + 1 ≤ b := by
        dsimp only at hhead; rw [humin_v, ite_eq_left_iff.mpr (by omega)] at hhead; exact hhead
      have hins_iff : InUnmatched n m v hn (insert u s) ↔ b ≤ n - (m + 1) + v := by
        constructor
        · rintro (heq | ⟨hne', _, ⟨_, _, _, _, hba'⟩, _, _, _⟩)
          · have hmem : s.min' hne ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.min'_mem s hne)
            have := congrArg Fin.val (Finset.mem_singleton.mp hmem); dsimp only at this; omega
          · have hmin' : ((insert u s).min' hne').1 = v := min'_insert_eq_of_lt hne hva
            have hmax' : ((insert u s).max' hne').1 = b :=
              max'_insert_eq_of_le hne (le_of_lt (lt_of_lt_of_le hva
                (Finset.min'_le s _ (Finset.max'_mem s hne))))
            rw [hmin', hmax'] at hba'; omega
        · intro hb_le'; right
          have hne' : (insert u s).Nonempty := Finset.insert_nonempty u s
          have h0' : (⟨0, by omega⟩ : Fin n) ∉ insert u s := by
            simp only [Finset.mem_insert, not_or]
            refine ⟨fun h ↦ ?_, h0s⟩
            have := congrArg Fin.val h; dsimp only [u] at this; omega
          have hmin' : ((insert u s).min' hne').1 = v := min'_insert_eq_of_lt hne hva
          have hmax' : ((insert u s).max' hne').1 = b :=
            max'_insert_eq_of_le hne (le_of_lt (lt_of_lt_of_le hva
              (Finset.min'_le s _ (Finset.max'_mem s hne))))
          refine ⟨hne', h0', by rw [hmin', hmax']; omega, ?_, ?_, fun w _ hw ↦ by omega⟩
          · rw [hmax']; intro x hx hxb
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact ⟨s.min' hne, Finset.mem_insert_of_mem (Finset.min'_mem s hne), hva, by omega⟩
            · obtain ⟨y, hys, hxy, hyle⟩ := hjump x hxs hxb
              exact ⟨y, Finset.mem_insert_of_mem hys, hxy, hyle⟩
          · dsimp only; rw [hmin', hmax', humin_v, ite_eq_left_iff.mpr (by omega)]; omega
      rw [hins_iff]
      constructor
      · intro hnot; right
        refine ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, ?_, fun w _ hw _ ↦ by omega⟩
        dsimp only; rw [Nat.add_sub_cancel, humin_s, ite_eq_left_iff.mpr (by omega)]; omega
      · rintro (heq | ⟨hne', _, _, _, hhead', _⟩)
        · exact absurd heq hne_zero
        · dsimp only at hhead'
          rw [Nat.add_sub_cancel, humin_s, ite_eq_left_iff.mpr (by omega)] at hhead'; omega
    · have hu_in : u ∈ s := (Fin.ext hva : u = s.min' hne) ▸ Finset.min'_mem s hne
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_in h]
      have hhead_v : n - (m + 1) + (v - 1) + 1 ≤ b := by
        dsimp only at hhead; rw [humin_v, ite_eq_left_iff.mpr (by omega)] at hhead; exact hhead
      have hb_eq : b = n - (m + 1) + a := by omega
      have her_iff : InUnmatched n m v hn (s.erase u) ↔ ∃ x ∈ s, v < x.1 ∧ x.1 ≤ m := by
        constructor
        · rintro (heq | ⟨hne', _, ⟨_, ha'le, _, _, _⟩, _, _, _⟩)
          · exact absurd (Finset.mem_of_mem_erase (heq ▸ Finset.mem_singleton_self _)) h0s
          · exact ⟨(s.erase u).min' hne', Finset.mem_of_mem_erase (Finset.min'_mem _ hne'),
              min'_erase_gt_of_eq hne hne' hva, ha'le⟩
        · rintro ⟨x₀, hx₀s, hx₀gt, hx₀le⟩; right
          have hx₀er : x₀ ∈ s.erase u := Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; omega, hx₀s⟩
          have hne' : (s.erase u).Nonempty := ⟨x₀, hx₀er⟩
          have hmin_gt : v < ((s.erase u).min' hne').1 := min'_erase_gt_of_eq hne hne' hva
          have hmin_le : ((s.erase u).min' hne').1 ≤ m :=
            le_trans (Finset.min'_le _ x₀ hx₀er) hx₀le
          have hmax_ne : u.1 ≠ (s.max' hne).1 := by
            have := Finset.le_max' s x₀ hx₀s; omega
          have hmax' : ((s.erase u).max' hne').1 = b := max'_erase_eq_of_ne hne hne' hmax_ne
          refine ⟨hne', fun h ↦ h0s (Finset.mem_of_mem_erase h),
            by rw [hmax']; omega, ?_, ?_, fun w _ hw ↦ by omega⟩
          · rw [hmax']; intro x hx hxb
            have hxs := Finset.mem_of_mem_erase hx
            obtain ⟨y, hys, hxy, hyle⟩ := hjump x hxs hxb
            have hxu : v < x.1 := lt_of_lt_of_le hmin_gt (Finset.min'_le _ x hx)
            exact ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; omega, hys⟩,
              hxy, hyle⟩
          · dsimp only; rw [hmax', humin_v, ite_eq_left_iff.mpr (by omega)]; omega
      rw [her_iff]
      constructor
      · intro hnot; push Not at hnot; right
        refine ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, ?_, fun w _ hw _ ↦ by omega⟩
        dsimp only; rw [Nat.add_sub_cancel, humin_s, ite_eq_right_iff.mpr (by omega)]
        exact ⟨hb_eq, fun x hx ⟨h1, h2⟩ ↦ Nat.not_le.mpr (hnot x hx (by omega)) h2⟩
      · rintro (heq | ⟨hne', _, _, _, hhead', _⟩)
        · exact absurd heq hne_zero
        · dsimp only at hhead'
          rw [Nat.add_sub_cancel, humin_s, ite_eq_right_iff.mpr (by omega)] at hhead'
          rintro ⟨x, hxs, h1, h2⟩; exact hhead'.2 x hxs ⟨by omega, h2⟩
    · have hle_prev : ¬ (v - 1 < a) := by omega
      dsimp only at hhead; rw [humin_v, ite_eq_right_iff.mpr (fun h ↦ absurd h hle_prev)] at hhead
      obtain ⟨hb_eq, hno_mid⟩ := hhead
      have hu_not : u ∉ s := fun h ↦ hno_mid u h ⟨hav, hvm⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
      have hins_not : ¬ InUnmatched n m v hn (insert u s) := by
        rintro (heq | ⟨hne', _, ⟨_, _, _, _, hba'⟩, _, hhead', _⟩)
        · have hmem : s.min' hne ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.min'_mem s hne)
          have := congrArg Fin.val (Finset.mem_singleton.mp hmem); dsimp only at this; omega
        · have hmin' : ((insert u s).min' hne').1 = a := min'_insert_eq_of_le hne (le_of_lt hav)
          by_cases hvb : v ≤ b
          · dsimp only at hhead'
            rw [hmin', humin_v, ite_eq_right_iff.mpr (fun h ↦ absurd h hle_prev)] at hhead'
            exact hhead'.2 u (Finset.mem_insert_self u s) ⟨hav, hvm⟩
          · have hmax' : ((insert u s).max' hne').1 = v := max'_insert_eq_of_gt hne (by omega)
            rw [hmin', hmax'] at hba'; omega
      refine ⟨fun _ ↦ Or.inr ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, ?_,
        fun w _ hw _ ↦ by omega⟩, fun _ ↦ hins_not⟩
      dsimp only; rw [Nat.add_sub_cancel, humin_s, ite_eq_right_iff.mpr (by omega)]
      exact ⟨hb_eq, hno_mid⟩

/-- Unified helper for active periodic stages (`v % d = 0` or `v % d = a`) when `v < b`. -/
private theorem inUnmatched_step_periodic_active {n m v p : ℕ} (hn : 2 ≤ n)
    (hvd : m + 1 ≤ v) (hvn : v < n) {s : Finset (Fin n)} (hne : s.Nonempty)
    (h0s : (⟨0, by omega⟩ : Fin n) ∉ s)
    (hs_core :
      let a := (s.min' hne).1
      let b := (s.max' hne).1
      (1 ≤ a ∧ a ≤ m ∧ n - m ≤ b ∧ b ≤ n - 1 ∧ b - a ≤ n - (m + 1)) ∧
      (∀ x ∈ s, x.1 < b → ∃ y ∈ s, x.1 < y.1 ∧ y.1 ≤ x.1 + m) ∧
      (b = n - (m + 1) + a ∧ ∀ x ∈ s, ¬ (a < x.1 ∧ x.1 ≤ m)) ∧
      (∀ w, m + 1 ≤ w → w < v → w ≤ b →
        (w % (m + 1) = 0 → ∃ hw : w < n, ⟨w, hw⟩ ∈ s ∧
          ∀ x ∈ s, ¬ (w < x.1 ∧ x.1 < w + a ∧ x.1 ≤ b)) ∧
        (w % (m + 1) = a → ∃ hw : w < n, ⟨w, hw⟩ ∈ s ∧
          ∀ x ∈ s, ¬ (w < x.1 ∧ x.1 < (w / (m + 1) + 1) * (m + 1) ∧ x.1 ≤ b))))
    (hv_lt_b : v < (s.max' hne).1) (hp_lt_v : p < v)
    (hp_in : (⟨p, by omega⟩ : Fin n) ∈ s)
    (hp_gap : ∀ x ∈ s, ¬ (p < x.1 ∧ x.1 < v))
    (hno_forb : ∀ w, m + 1 ≤ w → w < v → w ≤ (s.max' hne).1 →
      (w % (m + 1) = 0 → ¬ (w < v ∧ v < w + (s.min' hne).1)) ∧
      (w % (m + 1) = (s.min' hne).1 → ¬ (w < v ∧ v < (w / (m + 1) + 1) * (m + 1)))) :
    (if (⟨v, hvn⟩ : Fin n) ∈ s then ¬ InUnmatched n m v hn (s.erase ⟨v, hvn⟩)
     else ¬ InUnmatched n m v hn (insert ⟨v, hvn⟩ s)) ↔
      (⟨v, hvn⟩ : Fin n) ∈ s ∧ ∀ x ∈ s, ¬ (v < x.1 ∧ x.1 < p + m + 1 ∧ x.1 ≤ (s.max' hne).1) := by
  set u : Fin n := ⟨v, hvn⟩
  have hu_val : u.1 = v := rfl
  set a := (s.min' hne).1
  set b := (s.max' hne).1
  obtain ⟨⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, ⟨hb_eq, hno_mid⟩, hper⟩ := hs_core
  have humin_v : min (v - 1) m = m := by omega
  have hnot_ma : ¬ (m < a) := by omega
  split_ifs with hu_in
  · have ha_er : s.min' hne ∈ s.erase u := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; omega, Finset.min'_mem s hne⟩
    have hne' : (s.erase u).Nonempty := ⟨s.min' hne, ha_er⟩
    have hmin' : ((s.erase u).min' hne').1 = a := min'_erase_eq_of_ne hne hne' (by omega)
    have hmax' : ((s.erase u).max' hne').1 = b := max'_erase_eq_of_ne hne hne' (by omega)
    have hp_er : (⟨p, by omega⟩ : Fin n) ∈ s.erase u := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [u] at this; omega, hp_in⟩
    have her_iff : InUnmatched n m v hn (s.erase u) ↔ ∃ x ∈ s, v < x.1 ∧ x.1 < p + m + 1 := by
      constructor
      · rintro (heq | ⟨hne'', _, _, hjump', _, _⟩)
        · exact absurd (Finset.mem_of_mem_erase (heq ▸ Finset.mem_singleton_self _)) h0s
        · obtain ⟨y, hyer, hpy, hyle⟩ := hjump' ⟨p, by omega⟩ hp_er
            (by dsimp only; rw [hmax']; omega)
          dsimp only at hpy hyle
          have hys := Finset.mem_of_mem_erase hyer
          have hyne : y.1 ≠ v := fun h ↦ Finset.ne_of_mem_erase hyer (Fin.ext h)
          have hvy : v < y.1 := by
            by_contra hle
            exact hp_gap y hys ⟨hpy, lt_of_le_of_ne (Nat.le_of_not_lt hle) hyne⟩
          exact ⟨y, hys, hvy, by omega⟩
      · rintro ⟨y₀, hy₀s, hvy₀, hy₀lt⟩; right
        have hy₀er : y₀ ∈ s.erase u := Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; omega, hy₀s⟩
        refine ⟨hne', fun h ↦ h0s (Finset.mem_of_mem_erase h), ?_, ?_, ?_, ?_⟩
        · rw [hmin', hmax']; exact ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩
        · rw [hmax']; intro x hxer hxb
          have hxs := Finset.mem_of_mem_erase hxer
          rcases lt_trichotomy x.1 p with hxp | hxp | hpx
          · obtain ⟨y, hys, hxy, hyle⟩ := hjump x hxs hxb
            by_cases hyv : y.1 = v
            · exact ⟨⟨p, by omega⟩, hp_er, by dsimp only; omega, by dsimp only; omega⟩
            · exact ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ hyv (congrArg Fin.val h), hys⟩, hxy, hyle⟩
          · exact ⟨y₀, hy₀er, by omega, by omega⟩
          · have hxv : v < x.1 := by
              have hxne : x.1 ≠ v := fun h ↦ Finset.ne_of_mem_erase hxer (Fin.ext h)
              by_contra hle
              exact hp_gap x hxs ⟨hpx, lt_of_le_of_ne (Nat.le_of_not_lt hle) hxne⟩
            obtain ⟨y, hys, hxy, hyle⟩ := hjump x hxs hxb
            exact ⟨y, Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; omega, hys⟩,
              hxy, hyle⟩
        · rw [hmin', hmax', humin_v]; simp only [hnot_ma, ↓reduceIte]
          exact ⟨hb_eq, fun x hx ↦ hno_mid x (Finset.mem_of_mem_erase hx)⟩
        · rw [hmin', hmax']; intro w hwd hwv hwb
          obtain ⟨h0w, haw⟩ := hper w hwd hwv hwb
          have hne_u : ∀ hw : w < n, (⟨w, hw⟩ : Fin n) ≠ u := fun _ h ↦ by
            have := congrArg Fin.val h; dsimp only [u] at this; omega
          exact ⟨fun hm0 ↦ let ⟨hw, hwin, hf⟩ := h0w hm0
              ⟨hw, Finset.mem_erase.mpr ⟨hne_u hw, hwin⟩,
                fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)⟩,
            fun hma ↦ let ⟨hw, hwin, hf⟩ := haw hma
              ⟨hw, Finset.mem_erase.mpr ⟨hne_u hw, hwin⟩,
                fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)⟩⟩
    rw [her_iff]
    exact ⟨fun hnot ↦ by push Not at hnot; exact ⟨hu_in, fun x hx ⟨h1, h2, _⟩ ↦
        Nat.not_lt.mpr (hnot x hx h1) h2⟩,
      fun ⟨_, hforb⟩ ⟨x, hxs, h1, h2⟩ ↦ hforb x hxs ⟨h1, h2, Finset.le_max' s x hxs⟩⟩
  · have hins_in : InUnmatched n m v hn (insert u s) := by
      right
      have hne' : (insert u s).Nonempty := Finset.insert_nonempty u s
      have hmin' : ((insert u s).min' hne').1 = a := min'_insert_eq_of_le hne (by omega)
      have hmax' : ((insert u s).max' hne').1 = b := max'_insert_eq_of_le hne (le_of_lt hv_lt_b)
      refine ⟨hne', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [u] at this; omega, h0s⟩
      · rw [hmin', hmax']; exact ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩
      · rw [hmax']; intro x hx hxb
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · obtain ⟨y, hys, hpy, hyle⟩ := hjump ⟨p, by omega⟩ hp_in (by dsimp only; omega)
          dsimp only at hpy hyle
          have hyne : y.1 ≠ v := fun h ↦ hu_in ((Fin.ext h : y = u) ▸ hys)
          have hvy : v < y.1 := by
            by_contra hle
            exact hp_gap y hys ⟨hpy, lt_of_le_of_ne (Nat.le_of_not_lt hle) hyne⟩
          exact ⟨y, Finset.mem_insert_of_mem hys, hvy, by omega⟩
        · obtain ⟨y, hys, hxy, hyle⟩ := hjump x hxs hxb
          exact ⟨y, Finset.mem_insert_of_mem hys, hxy, hyle⟩
      · rw [hmin', hmax', humin_v]; simp only [hnot_ma, ↓reduceIte]
        exact ⟨hb_eq, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by rw [h]; omega)
          (hno_mid x)⟩
      · rw [hmin', hmax']; intro w hwd hwv hwb
        obtain ⟨h0w, haw⟩ := hper w hwd hwv hwb
        obtain ⟨hn0, hna⟩ := hno_forb w hwd hwv hwb
        refine ⟨fun hm0 ↦ ?_, fun hma ↦ ?_⟩
        · obtain ⟨hw, hwin, hf⟩ := h0w hm0
          exact ⟨hw, Finset.mem_insert_of_mem hwin, fun x hx ↦
            (Finset.mem_insert.mp hx).elim
              (fun h ↦ by subst h; exact fun ⟨h1, h2, _⟩ ↦ hn0 hm0 ⟨h1, h2⟩) (hf x)⟩
        · obtain ⟨hw, hwin, hf⟩ := haw hma
          exact ⟨hw, Finset.mem_insert_of_mem hwin, fun x hx ↦
            (Finset.mem_insert.mp hx).elim
              (fun h ↦ by subst h; exact fun ⟨h1, h2, _⟩ ↦ hna hma ⟨h1, h2⟩) (hf x)⟩
    exact ⟨fun h ↦ absurd hins_in h, fun ⟨h, _⟩ ↦ absurd h hu_in⟩

private theorem inUnmatched_step_periodic {n m v : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m)
    (hvd : m + 1 ≤ v) (hvn : v < n) {s : Finset (Fin n)} (hs : InUnmatched n m v hn s) :
    (if (⟨v, hvn⟩ : Fin n) ∈ s then ¬ InUnmatched n m v hn (s.erase ⟨v, hvn⟩)
     else ¬ InUnmatched n m v hn (insert ⟨v, hvn⟩ s)) ↔
      InUnmatched n m (v + 1) hn s := by
  set u : Fin n := ⟨v, hvn⟩
  have hu_val : u.1 = v := rfl
  set d := m + 1
  rcases hs with rfl | ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, hhead, hper⟩
  · have hu_not : u ∉ ({⟨0, by omega⟩} : Finset (Fin n)) := by
      simp only [Finset.mem_singleton]
      intro h; have := congrArg Fin.val h; dsimp only [u] at this; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
    refine ⟨fun _ ↦ Or.inl rfl, fun _ h ↦ ?_⟩
    rcases h with heq | ⟨_, h0not, _⟩
    · exact hu_not (heq ▸ Finset.mem_insert_self u _)
    · exact h0not (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · set a := (s.min' hne).1
    set b := (s.max' hne).1
    have humin_v : min (v - 1) m = m := by omega
    have humin_s : min v m = m := by omega
    have hnot_ma : ¬ (m < a) := by omega
    simp only [humin_v, hnot_ma, ↓reduceIte] at hhead
    obtain ⟨hb_eq, hno_mid⟩ := hhead
    have hne_zero : s ≠ {⟨0, by omega⟩} := fun h ↦ h0s (h ▸ Finset.mem_singleton_self _)
    have hins_ne_zero : insert u s ≠ {⟨0, by omega⟩} := fun heq ↦ by
      have hmem : s.min' hne ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.min'_mem s hne)
      have := congrArg Fin.val (Finset.mem_singleton.mp hmem); dsimp only at this; omega
    have her_not_max : v = b → ¬ InUnmatched n m v hn (s.erase u) := by
      intro hveqb
      rintro (heq | ⟨hne', _, _, _, hhead', _⟩)
      · exact absurd (Finset.mem_of_mem_erase (heq ▸ Finset.mem_singleton_self _)) h0s
      · have hmin' : ((s.erase u).min' hne').1 = a := min'_erase_eq_of_ne hne hne' (by omega)
        have hmax_lt : ((s.erase u).max' hne').1 < b := hveqb ▸ max'_erase_lt_of_eq hne hne' hveqb
        rw [hmin', humin_v] at hhead'; simp only [hnot_ma, ↓reduceIte] at hhead'; omega
    have hs_core := And.intro
      (And.intro ha_pos (And.intro ha_le (And.intro hb_ge (And.intro hb_le hba))))
      (And.intro hjump (And.intro (And.intro hb_eq hno_mid) hper))
    have hno_forb_of_mod : (v % d = 0 ∨ v % d = a) →
        ∀ w, d ≤ w → w < v → w ≤ b →
          (w % d = 0 → ¬ (w < v ∧ v < w + a)) ∧
          (w % d = a → ¬ (w < v ∧ v < (w / d + 1) * d)) := by
      intro hvmod w _ hwv _
      have hv_div : (v / d) * d + v % d = v := by rw [mul_comm]; exact Nat.div_add_mod v d
      have hw_div : (w / d) * d + w % d = w := by rw [mul_comm]; exact Nat.div_add_mod w d
      have hstep : (w / d + 1) * d = (w / d) * d + d := by ring
      refine ⟨fun hm0 ⟨_, h2⟩ ↦ ?_, fun hma ⟨_, h2⟩ ↦ ?_⟩
      · rcases hvmod with hv0 | hva
        · have hlt : w / d < v / d := by
            by_contra hge; have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge); omega
          have : (w / d + 1) * d ≤ (v / d) * d := Nat.mul_le_mul_right d hlt; omega
        · have := Nat.mul_le_mul_right d (Nat.div_le_div_right (c := d) (le_of_lt hwv)); omega
      · have hlt : w / d < v / d := by
          by_contra hge; have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge)
          rcases hvmod with hv0 | hva <;> omega
        have : (w / d + 1) * d ≤ (v / d) * d := Nat.mul_le_mul_right d hlt; omega
    have hnew_iff : InUnmatched n m (v + 1) hn s ↔
        (v ≤ b →
          (v % d = 0 → u ∈ s ∧ ∀ x ∈ s, ¬ (v < x.1 ∧ x.1 < v + a ∧ x.1 ≤ b)) ∧
          (v % d = a → u ∈ s ∧ ∀ x ∈ s, ¬ (v < x.1 ∧ x.1 < (v / d + 1) * d ∧ x.1 ≤ b))) := by
      constructor
      · rintro (heq | ⟨hne', _, _, _, _, hper'⟩)
        · exact absurd heq hne_zero
        · intro hvb
          obtain ⟨h0p, hap⟩ := hper' v hvd (Nat.lt_succ_self v) hvb
          exact ⟨fun hm ↦ ⟨(h0p hm).2.1, (h0p hm).2.2⟩, fun hm ↦ ⟨(hap hm).2.1, (hap hm).2.2⟩⟩
      · intro hnew; right
        refine ⟨hne, h0s, ⟨ha_pos, ha_le, hb_ge, hb_le, hba⟩, hjump, ?_, ?_⟩
        · dsimp only; rw [Nat.add_sub_cancel, humin_s, ite_eq_right_iff.mpr (by omega)]
          exact ⟨hb_eq, hno_mid⟩
        · intro w hwd hwv hwb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hwv with hlt | rfl
          · exact hper w hwd hlt hwb
          · obtain ⟨h0p, hap⟩ := hnew hwb
            exact ⟨fun hm ↦ ⟨hvn, (h0p hm).1, (h0p hm).2⟩,
                   fun hm ↦ ⟨hvn, (hap hm).1, (hap hm).2⟩⟩
    rw [hnew_iff]
    by_cases hvb : b < v
    · have hu_not : u ∉ s := fun h ↦ by have := Finset.le_max' s u h; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
      have hins_not : ¬ InUnmatched n m v hn (insert u s) := by
        rintro (heq | ⟨hne', _, ⟨_, _, _, _, hba'⟩, _, _, _⟩)
        · exact hins_ne_zero heq
        · have hmin' : ((insert u s).min' hne').1 = a := min'_insert_eq_of_le hne (by omega)
          have hmax' : ((insert u s).max' hne').1 = v := max'_insert_eq_of_gt hne hvb
          rw [hmin', hmax'] at hba'; omega
      exact ⟨fun _ hle ↦ by omega, fun _ ↦ hins_not⟩
    · have hv_le_b : v ≤ b := Nat.le_of_not_lt hvb
      by_cases hmod0 : v % d = 0
      · by_cases hveqb : v = b
        · have hu_in : u ∈ s := (Fin.ext hveqb : u = s.max' hne) ▸ Finset.max'_mem s hne
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_in h]
          exact ⟨fun _ _ ↦ ⟨fun _ ↦ ⟨hu_in, fun x _ ⟨h1, _, h3⟩ ↦ by omega⟩, fun h ↦ by omega⟩,
            fun _ ↦ her_not_max hveqb⟩
        · have hv_lt_b : v < b := lt_of_le_of_ne hv_le_b hveqb
          set j := v / d
          have hj1 : 1 ≤ j := Nat.div_pos hvd (by omega)
          have hv_eq : v = j * d := by
            have := Nat.div_add_mod v d; rw [hmod0, add_zero, mul_comm] at this; exact this.symm
          have hjd : j * d = (j - 1) * d + d := by
            calc j * d = (j - 1 + 1) * d := by rw [Nat.sub_add_cancel hj1]
              _ = (j - 1) * d + d := by ring
          set p := (j - 1) * d + a
          have hp_lt_v : p < v := by omega
          have hp_in : (⟨p, by omega⟩ : Fin n) ∈ s := by
            by_cases hj_eq : j = 1
            · exact (Fin.ext (by simp [p, hj_eq]; rfl) : (⟨p, by omega⟩ : Fin n) = s.min' hne) ▸
                Finset.min'_mem s hne
            · have hpd : d ≤ p := by
                have := Nat.le_mul_of_pos_left d (by omega : 0 < j - 1); omega
              have hpmod : p % d = a := by
                rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt (by omega : a < d)]
              exact ((hper p hpd hp_lt_v (by omega)).2 hpmod).2.1
          have hp_gap : ∀ x ∈ s, ¬ (p < x.1 ∧ x.1 < v) := by
            intro x hxs ⟨h1, h2⟩
            by_cases hj_eq : j = 1
            · exact hno_mid x hxs ⟨by simp [p, hj_eq] at h1; omega,
                by rw [hv_eq, hj_eq, one_mul] at h2; omega⟩
            · have hpd : d ≤ p := by
                have := Nat.le_mul_of_pos_left d (by omega : 0 < j - 1); omega
              have hpmod : p % d = a := by
                rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt (by omega : a < d)]
              have hpdiv : p / d = j - 1 := by
                rw [show p = a + d * (j - 1) by ring, Nat.add_mul_div_left _ _ (by omega),
                  Nat.div_eq_of_lt (by omega : a < d), zero_add]
              have hbound : (p / d + 1) * d = v := by rw [hpdiv, Nat.sub_add_cancel hj1, hv_eq]
              exact ((hper p hpd hp_lt_v (by omega)).2 hpmod).2.2 x hxs
                ⟨h1, hbound ▸ h2, Finset.le_max' s x hxs⟩
          have hact := inUnmatched_step_periodic_active hn hvd hvn hne h0s hs_core
            hv_lt_b hp_lt_v hp_in hp_gap (hno_forb_of_mod (Or.inl hmod0))
          rw [hact, show p + m + 1 = v + a by omega]
          exact ⟨fun h _ ↦ ⟨fun _ ↦ h, fun hne ↦ by omega⟩, fun h ↦ (h hv_le_b).1 hmod0⟩
      · by_cases hmoda : v % d = a
        · by_cases hveqb : v = b
          · have hu_in : u ∈ s := (Fin.ext hveqb : u = s.max' hne) ▸ Finset.max'_mem s hne
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_in h]
            exact ⟨fun _ _ ↦ ⟨fun h ↦ absurd h hmod0,
              fun _ ↦ ⟨hu_in, fun x _ ⟨h1, _, h3⟩ ↦ by omega⟩⟩, fun _ ↦ her_not_max hveqb⟩
          · have hv_lt_b : v < b := lt_of_le_of_ne hv_le_b hveqb
            set j := v / d
            have hj1 : 1 ≤ j := Nat.div_pos hvd (by omega)
            have hv_eq : v = j * d + a := by
              have := Nat.div_add_mod v d; rw [hmoda, mul_comm] at this; exact this.symm
            set p := j * d
            have hpd : d ≤ p := Nat.le_mul_of_pos_left d hj1
            have hp_lt_v : p < v := by omega
            have hpmod : p % d = 0 := Nat.mul_mod_left j d
            have hp_in : (⟨p, by omega⟩ : Fin n) ∈ s :=
              ((hper p hpd hp_lt_v (by omega)).1 hpmod).2.1
            have hp_gap : ∀ x ∈ s, ¬ (p < x.1 ∧ x.1 < v) := fun x hxs ⟨h1, h2⟩ ↦
              ((hper p hpd hp_lt_v (by omega)).1 hpmod).2.2 x hxs
                ⟨h1, by omega, Finset.le_max' s x hxs⟩
            have hact := inUnmatched_step_periodic_active hn hvd hvn hne h0s hs_core
              hv_lt_b hp_lt_v hp_in hp_gap (hno_forb_of_mod (Or.inr hmoda))
            have hpm : p + m + 1 = (j + 1) * d := by
              have : (j + 1) * d = j * d + d := by ring
              omega
            rw [hact, hpm]
            exact ⟨fun h _ ↦ ⟨fun hm0 ↦ absurd hm0 hmod0, fun _ ↦ h⟩, fun h ↦ (h hv_le_b).2 hmoda⟩
        · set j := v / d
          set c := v % d
          have hj1 : 1 ≤ j := Nat.div_pos hvd (by omega)
          have hv_eq : v = j * d + c := by
            have := Nat.div_add_mod v d; rw [mul_comm] at this; exact this.symm
          have hc_lt : c < d := Nat.mod_lt v (by omega)
          have hforb_u : ∀ (t : Finset (Fin n)) (hnet : t.Nonempty),
              (t.min' hnet).1 = a → (t.max' hnet).1 = b →
              (∀ w, d ≤ w → w < v → w ≤ b →
                (w % d = 0 → ∃ hw : w < n, ⟨w, hw⟩ ∈ t ∧
                  ∀ x ∈ t, ¬ (w < x.1 ∧ x.1 < w + a ∧ x.1 ≤ b)) ∧
                (w % d = a → ∃ hw : w < n, ⟨w, hw⟩ ∈ t ∧
                  ∀ x ∈ t, ¬ (w < x.1 ∧ x.1 < (w / d + 1) * d ∧ x.1 ≤ b))) →
              u ∉ t := by
            intro t _ _ _ hpert hut
            rcases lt_or_gt_of_ne hmoda with hca | hac
            · set w₀ := j * d
              have hw₀d : d ≤ w₀ := Nat.le_mul_of_pos_left d hj1
              exact ((hpert w₀ hw₀d (by omega) (by omega)).1 (Nat.mul_mod_left j d)).2.2 u hut
                ⟨by omega, by omega, hv_le_b⟩
            · set w₀ := j * d + a
              have hw₀d : d ≤ w₀ := by have := Nat.le_mul_of_pos_left d hj1; omega
              have hw₀mod : w₀ % d = a := by
                rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt (by omega : a < d)]
              have hw₀div : w₀ / d = j := by
                rw [show w₀ = a + d * j by ring, Nat.add_mul_div_left _ _ (by omega),
                  Nat.div_eq_of_lt (by omega : a < d), zero_add]
              have hbound : (w₀ / d + 1) * d = j * d + d := by rw [hw₀div]; ring
              exact ((hpert w₀ hw₀d (by omega) (by omega)).2 hw₀mod).2.2 u hut
                ⟨by omega, by omega, hv_le_b⟩
          have hu_not : u ∉ s := hforb_u s hne rfl rfl hper
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_not]
          have hins_not : ¬ InUnmatched n m v hn (insert u s) := by
            rintro (heq | ⟨hne', _, _, _, _, hper'⟩)
            · exact hins_ne_zero heq
            · have hmin' : ((insert u s).min' hne').1 = a := min'_insert_eq_of_le hne (by omega)
              have hmax' : ((insert u s).max' hne').1 = b := max'_insert_eq_of_le hne hv_le_b
              rw [hmin', hmax'] at hper'
              exact hforb_u (insert u s) hne' hmin' hmax' hper' (Finset.mem_insert_self u s)
          exact ⟨fun _ _ ↦ ⟨fun h ↦ absurd h hmod0, fun h ↦ absurd h hmoda⟩, fun _ ↦ hins_not⟩

private theorem mem_lexUnmatched_iff_inUnmatched {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n) :
    ∀ v : ℕ, 1 ≤ v → v ≤ n → ∀ s : Finset (Fin n),
      s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve n k) v ↔
        InUnmatched n (n - 1 - k) v hn s := by
  intro v
  induction v with
  | zero => intro h; omega
  | succ v ih =>
    intro _ hvn s
    by_cases hv0 : v = 0
    · subst hv0; exact mem_lexUnmatched_one_iff hn hk
    · have hv1 : 1 ≤ v := by omega
      have hv_lt : v < n := by omega
      rw [DiscreteVectorField.mem_lexUnmatched_succ (circularArcNerve n k) hv_lt]
      simp only [ih hv1 (le_of_lt hv_lt)]
      constructor
      · rintro ⟨hs, hcond⟩
        by_cases hvm : v ≤ n - 1 - k
        · exact (inUnmatched_step_head hn (by omega) hv1 hvm hs).mp hcond
        · exact (inUnmatched_step_periodic hn (by omega) (by omega) hv_lt hs).mp hcond
      · intro hs'
        have hs : InUnmatched n (n - 1 - k) v hn s := by
          rcases hs' with rfl | ⟨hne, h0s, h1, h2, hhead', hper'⟩
          · exact Or.inl rfl
          · right
            refine ⟨hne, h0s, h1, h2, ?_, fun w hwd hwv hwb ↦
              hper' w hwd (Nat.lt_succ_of_lt hwv) hwb⟩
            set a := (s.min' hne).1
            set m := n - 1 - k
            simp only [Nat.add_sub_cancel] at hhead'
            by_cases hprev : min (v - 1) m < a
            · simp only [hprev, ↓reduceIte]
              by_cases hcurr : min v m < a <;> (simp only [hcurr, ↓reduceIte] at hhead'; omega)
            · have hcurr : ¬ (min v m < a) := by omega
              simp only [hprev, ↓reduceIte]
              simp only [hcurr, ↓reduceIte] at hhead'; exact hhead'
        refine ⟨hs, ?_⟩
        by_cases hvm : v ≤ n - 1 - k
        · exact (inUnmatched_step_head hn (by omega) hv1 hvm hs).mpr hs'
        · exact (inUnmatched_step_periodic hn (by omega) (by omega) hv_lt hs).mpr hs'

end LexicographicInvariant

/-! ### 3. Critical simplices at stage `n` and Theorem 3.5 -/

section MainTheorems

private def critSet (n d a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x.1 ∧ x.1 ≤ b ∧ (x.1 % d = 0 ∨ x.1 % d = a)

private theorem mem_critSet_iff {n d a b : ℕ} {x : Fin n} :
    x ∈ critSet n d a b ↔ a ≤ x.1 ∧ x.1 ≤ b ∧ (x.1 % d = 0 ∨ x.1 % d = a) := by
  simp [critSet]

private theorem critSet_inUnmatched {n m a b : ℕ} (hn : 2 ≤ n) (hmn : m < n)
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb_eq : b = n - (m + 1) + a)
    (hb_mod : b % (m + 1) = 0 ∨ b % (m + 1) = a) :
    InUnmatched n m n hn (critSet n (m + 1) a b) := by
  set d := m + 1
  have hab : a ≤ b := by omega
  have hb_lt : b < n := by omega
  have ha_lt : a < n := by omega
  have ha_mem : (⟨a, ha_lt⟩ : Fin n) ∈ critSet n d a b :=
    mem_critSet_iff.mpr ⟨by dsimp only; exact le_rfl, by dsimp only; exact hab,
      Or.inr (by dsimp only; exact Nat.mod_eq_of_lt (by omega))⟩
  have hb_mem : (⟨b, hb_lt⟩ : Fin n) ∈ critSet n d a b :=
    mem_critSet_iff.mpr ⟨by dsimp only; exact hab, by dsimp only; exact le_rfl, hb_mod⟩
  have hne : (critSet n d a b).Nonempty := ⟨⟨a, ha_lt⟩, ha_mem⟩
  have hmin : ((critSet n d a b).min' hne).1 = a :=
    le_antisymm (Finset.min'_le (critSet n d a b) ⟨a, ha_lt⟩ ha_mem)
      (Finset.le_min' (critSet n d a b) hne ⟨a, ha_lt⟩ fun x hx ↦ (mem_critSet_iff.mp hx).1)
  have hmax : ((critSet n d a b).max' hne).1 = b :=
    le_antisymm (Finset.max'_le (critSet n d a b) hne ⟨b, hb_lt⟩ fun x hx ↦
        (mem_critSet_iff.mp hx).2.1)
      (Finset.le_max' (critSet n d a b) ⟨b, hb_lt⟩ hb_mem)
  have hb_div_mod : (b / d) * d + b % d = b := by rw [mul_comm]; exact Nat.div_add_mod b d
  right
  refine ⟨hne, fun h0 ↦ by have := (mem_critSet_iff.mp h0).1; dsimp only at this; omega,
    by rw [hmin, hmax]; omega, ?_, ?_, ?_⟩
  · rw [hmax]; intro x hx hxb
    have hx_div_mod : (x.1 / d) * d + x.1 % d = x.1 := by rw [mul_comm]; exact Nat.div_add_mod x.1 d
    obtain ⟨_, _, hx0 | hxa⟩ := mem_critSet_iff.mp hx
    · have hxa_le : x.1 + a ≤ b := by
        rcases hb_mod with hb0 | hba
        · have hdiv_lt : x.1 / d < b / d := by
            by_contra hge; have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge); omega
          have h1 : (x.1 / d + 1) * d ≤ (b / d) * d := Nat.mul_le_mul_right d hdiv_lt
          have h2 : (x.1 / d + 1) * d = (x.1 / d) * d + d := by ring
          omega
        · have := Nat.mul_le_mul_right d (Nat.div_le_div_right (c := d) (le_of_lt hxb)); omega
      refine ⟨⟨x.1 + a, by omega⟩, mem_critSet_iff.mpr ⟨by dsimp only; omega, hxa_le, Or.inr ?_⟩,
        by dsimp only; omega, by dsimp only; omega⟩
      dsimp only
      rw [Nat.add_mod, hx0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : a < d)]
    · set y := (x.1 / d + 1) * d
      have hy_eq : y = x.1 + (d - a) := by
        have : (x.1 / d + 1) * d = (x.1 / d) * d + d := by ring
        omega
      have hy_le : y ≤ b := by
        have hdiv_lt : x.1 / d < b / d := by
          by_contra hge; have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge)
          rcases hb_mod with hb0 | hba <;> omega
        have : y ≤ (b / d) * d := Nat.mul_le_mul_right d hdiv_lt
        omega
      refine ⟨⟨y, by omega⟩, mem_critSet_iff.mpr ⟨by dsimp only; omega, hy_le,
          Or.inl (Nat.mul_mod_left _ d)⟩,
        by dsimp only; omega, by dsimp only; omega⟩
  · rw [hmin, hmax]
    simp only [show min (n - 1) m = m by omega, show ¬ (m < a) by omega, ↓reduceIte]
    refine ⟨hb_eq, fun x hx ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨_, _, hx0 | hxa⟩ := mem_critSet_iff.mp hx
    · rw [Nat.mod_eq_of_lt (by omega : x.1 < d)] at hx0; omega
    · rw [Nat.mod_eq_of_lt (by omega : x.1 < d)] at hxa; omega
  · rw [hmin, hmax]; intro w hwd hwn hwb
    refine ⟨fun hm0 ↦ ⟨hwn, mem_critSet_iff.mpr ⟨by dsimp only; omega, hwb, Or.inl hm0⟩,
        fun x hx ⟨h1, h2, _⟩ ↦ ?_⟩,
      fun hma ↦ ⟨hwn, mem_critSet_iff.mpr ⟨by dsimp only; omega, hwb, Or.inr hma⟩,
        fun x hx ⟨h1, h2, _⟩ ↦ ?_⟩⟩
    · have hw_eq : w = (w / d) * d := by
        have := Nat.div_add_mod w d; rw [hm0, add_zero, mul_comm] at this; exact this.symm
      have hxmod : x.1 % d = x.1 - w := by
        have h1' : x.1 = (x.1 - w) + d * (w / d) := by
          have : (w / d) * d = d * (w / d) := mul_comm _ _; omega
        conv_lhs => rw [h1']
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨_, _, hx0 | hxa⟩ := mem_critSet_iff.mp hx <;> omega
    · have hw_eq : w = (w / d) * d + a := by
        have := Nat.div_add_mod w d; rw [hma, mul_comm] at this; exact this.symm
      have h2' : x.1 < (w / d + 1) * d := h2
      have hxmod : x.1 % d = x.1 - (w / d) * d := by
        have : (w / d + 1) * d = (w / d) * d + d := by ring
        have h1' : x.1 = (x.1 - (w / d) * d) + d * (w / d) := by
          have : (w / d) * d = d * (w / d) := mul_comm _ _; omega
        conv_lhs => rw [h1']
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨_, _, hx0 | hxa⟩ := mem_critSet_iff.mp hx <;> omega

private theorem eq_critSet_of_inUnmatched_n {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m < n)
    {s : Finset (Fin n)} (hs : InUnmatched n m n hn s) (hne0 : s ≠ {⟨0, by omega⟩}) :
    ∃ (a : ℕ), 1 ≤ a ∧ a ≤ m ∧
      ((n - (m + 1) + a) % (m + 1) = 0 ∨ (n - (m + 1) + a) % (m + 1) = a) ∧
      s = critSet n (m + 1) a (n - (m + 1) + a) := by
  set d := m + 1
  rcases hs with rfl | ⟨hne, _, ⟨ha1, ham, _, _, _⟩, _, hhead, hper⟩
  · exact absurd rfl hne0
  · set a := (s.min' hne).1
    set b := (s.max' hne).1
    simp only [show min (n - 1) m = m by omega, show ¬ (m < a) by omega, ↓reduceIte] at hhead
    obtain ⟨hb_eq, hno_mid⟩ := hhead
    have hmem_iff : ∀ x : Fin n, x ∈ s ↔ a ≤ x.1 ∧ x.1 ≤ b ∧ (x.1 % d = 0 ∨ x.1 % d = a) := by
      intro x
      constructor
      · intro hxs
        have hax : a ≤ x.1 := Finset.min'_le s x hxs
        have hxb : x.1 ≤ b := Finset.le_max' s x hxs
        refine ⟨hax, hxb, ?_⟩
        by_contra hneither; push Not at hneither
        obtain ⟨hx0, hxa⟩ := hneither
        set j := x.1 / d
        set c := x.1 % d
        have hx_eq : x.1 = j * d + c := by
          have := Nat.div_add_mod x.1 d; rw [mul_comm] at this; exact this.symm
        have hc_lt : c < d := Nat.mod_lt x.1 (by omega)
        by_cases hj0 : j = 0
        · have hx_c : x.1 = c := by rw [hx_eq, hj0, zero_mul, zero_add]
          exact hno_mid x hxs ⟨by omega, by omega⟩
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          rcases lt_or_gt_of_ne hxa with hca | hac
          · set w := j * d
            have hwd : d ≤ w := Nat.le_mul_of_pos_left d hj1
            exact ((hper w hwd (by have := x.2; omega) (by omega)).1
              (Nat.mul_mod_left j d)).2.2 x hxs ⟨by omega, by omega, hxb⟩
          · set w := j * d + a
            have hwd : d ≤ w := by have := Nat.le_mul_of_pos_left d hj1; omega
            have hwmod : w % d = a := by
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt (by omega : a < d)]
            have hwdiv : w / d = j := by
              rw [show w = a + d * j by ring, Nat.add_mul_div_left _ _ (by omega),
                Nat.div_eq_of_lt (by omega : a < d), zero_add]
            have hbound : (w / (m + 1) + 1) * (m + 1) = j * d + d := by
              change (w / d + 1) * d = j * d + d; rw [hwdiv]; ring
            exact ((hper w hwd (by have := x.2; omega) (by omega)).2 hwmod).2.2 x hxs
              ⟨by omega, by omega, hxb⟩
      · rintro ⟨hax, hxb, hx0 | hxa⟩
        · by_cases hxd : d ≤ x.1
          · exact ((hper x.1 hxd x.2 hxb).1 hx0).2.1
          · rw [Nat.mod_eq_of_lt (by omega : x.1 < d)] at hx0; omega
        · by_cases hxd : d ≤ x.1
          · exact ((hper x.1 hxd x.2 hxb).2 hxa).2.1
          · rw [Nat.mod_eq_of_lt (by omega : x.1 < d)] at hxa
            exact (Fin.ext hxa.symm : s.min' hne = x) ▸ Finset.min'_mem s hne
    have hb_mod : b % d = 0 ∨ b % d = a := ((hmem_iff (s.max' hne)).mp (Finset.max'_mem s hne)).2.2
    refine ⟨a, ha1, ham, hb_eq ▸ hb_mod, ?_⟩
    ext x; rw [hmem_iff x, mem_critSet_iff, hb_eq]

/-- Unified cardinality formula for `critSet n d a b` when `b % d = 0 ∨ b % d = a`. -/
private theorem card_critSet {n d a b : ℕ} (ha1 : 1 ≤ a) (had : a < d)
    (hbn : b < n) (hb_mod : b % d = 0 ∨ b % d = a) :
    (critSet n d a b).card = (if b % d = a then b / d + 1 else b / d) + b / d := by
  set q := b / d
  set qA := if b % d = a then q + 1 else q
  have hb_div_mod : q * d + b % d = b := by rw [mul_comm]; exact Nat.div_add_mod b d
  have h1_le_b : ∀ j < qA, j * d + a ≤ b := by
    intro j hj_lt
    rcases hb_mod with hb0 | hba
    · have hne : b % d ≠ a := by omega
      simp only [qA, hne, ↓reduceIte] at hj_lt
      have h1 : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d hj_lt
      have h2 : (j + 1) * d = j * d + d := by ring
      omega
    · simp only [qA, hba, ↓reduceIte] at hj_lt
      have := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hj_lt); omega
  have h1_lt : ∀ j ∈ Finset.range qA, j * d + a < n := fun j hj ↦
    lt_of_le_of_lt (h1_le_b j (Finset.mem_range.mp hj)) hbn
  have h2_lt : ∀ j ∈ Finset.Icc 1 q, j * d < n := fun j hj ↦ by
    have := Nat.mul_le_mul_right d (Finset.mem_Icc.mp hj).2; omega
  let A : Finset (Fin n) := (Finset.range qA).attach.image fun j ↦ ⟨j.1 * d + a, h1_lt j.1 j.2⟩
  let B : Finset (Fin n) := (Finset.Icc 1 q).attach.image fun j ↦ ⟨j.1 * d, h2_lt j.1 j.2⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hxB
    have hmod := congrArg (· % d) (congrArg Fin.val hEq); dsimp only at hmod
    rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt had] at hmod; omega
  have hcardA : A.card = qA := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy
      have hval := congrArg Fin.val hxy; dsimp only at hval
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega))
  have hcardB : B.card = q := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Icc]; exact Nat.add_sub_cancel q 1
    · intro x y hxy
      have hval := congrArg Fin.val hxy; dsimp only at hval
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hval)
  have hunion : critSet n d a b = A ∪ B := by
    ext x; rw [mem_critSet_iff, Finset.mem_union]
    constructor
    · rintro ⟨hax, hxb, hx0 | hxa⟩
      · right
        have hj_pos : 1 ≤ x.1 / d := Nat.div_pos (by
          by_contra hlt; rw [Nat.mod_eq_of_lt (by omega : x.1 < d)] at hx0; omega) (by omega)
        have hj_le : x.1 / d ≤ q := Nat.div_le_div_right hxb
        rw [Finset.mem_image]
        refine ⟨⟨x.1 / d, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩⟩, Finset.mem_attach _ _, ?_⟩
        apply Fin.ext; dsimp only
        have := Nat.div_add_mod x.1 d; rw [hx0, add_zero, mul_comm] at this; exact this
      · left
        have hj_lt : x.1 / d < qA := by
          rcases hb_mod with hb0 | hba
          · have hne : b % d ≠ a := by omega
            simp only [qA, hne, ↓reduceIte]
            by_contra hge
            have := Nat.mul_le_mul_right d (Nat.le_of_not_lt hge)
            have hx_eq := Nat.div_add_mod x.1 d; rw [hxa, mul_comm] at hx_eq; omega
          · simp only [qA, hba, ↓reduceIte]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hxb)
        rw [Finset.mem_image]
        refine ⟨⟨x.1 / d, Finset.mem_range.mpr hj_lt⟩, Finset.mem_attach _ _, ?_⟩
        apply Fin.ext; dsimp only
        have := Nat.div_add_mod x.1 d; rw [hxa, mul_comm] at this; exact this
    · rintro (hxA | hxB)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
        refine ⟨by dsimp only; omega, by dsimp only; exact h1_le_b j.1 (Finset.mem_range.mp j.2),
          Or.inr ?_⟩
        dsimp only
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt had]
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
        obtain ⟨hj1, hjle⟩ := Finset.mem_Icc.mp j.2
        have h1 : d ≤ j.1 * d := Nat.le_mul_of_pos_left d hj1
        have h2 : j.1 * d ≤ q * d := Nat.mul_le_mul_right d hjle
        exact ⟨by dsimp only; omega, by dsimp only; omega, Or.inl (Nat.mul_mod_left j.1 d)⟩
  rw [hunion, Finset.card_union_of_disjoint hAB_disj, hcardA, hcardB]

/-- **Theorem 3.5 (even-dimensional sphere-bouquet case)** of Adamaszek, Adams, Frick, Peterson,
and Previte-Johnson (2016): if `2 ≤ n`, `k + 1 < n`, and `k * (ℓ + 1) = n * ℓ`, then the
geometric realization of `circularArcNerve n k` is homotopy equivalent to the bouquet of
`n - k - 1` spheres of dimension `2 * ℓ`. -/
theorem circularArcNerve_homotopyEquiv_sphereBouquet {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    (heq : k * (ℓ + 1) = n * ℓ) :
    Nonempty ((circularArcNerve n k).Realization ≃ₕ TopCat.sphereBouquet (n - k - 1) (2 * ℓ)) := by
  classical
  set m := n - 1 - k
  set d := m + 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hn_eq : n = (ℓ + 1) * d := by
    have hk_eq : k + d = n := by omega
    have hmul : (k + d) * (ℓ + 1) = k * (ℓ + 1) + d * (ℓ + 1) := by ring
    have hmul2 : n * (ℓ + 1) = n * ℓ + n := by ring
    rw [hk_eq, hmul2, heq] at hmul; nlinarith
  have hm_eq : n - k - 1 = m := by omega
  rw [hm_eq]
  refine DiscreteVectorField.exists_homotopyEquiv_sphereBouquet (Set.toFinite _)
    (DiscreteVectorField.lexMatching_isGradient (circularArcNerve n k)) m (2 * ℓ) ?_
  have hcrit_iff : ∀ σ : Finset (Fin n),
      (DiscreteVectorField.lexMatching (circularArcNerve n k)).IsCritical σ ↔
        σ = {⟨0, by omega⟩} ∨ ∃ a ∈ Finset.Icc 1 m, σ = critSet n d a (ℓ * d + a) := by
    intro σ
    rw [DiscreteVectorField.lexMatching_isCritical_iff,
      mem_lexUnmatched_iff_inUnmatched hn hk n (by omega) le_rfl]
    constructor
    · intro hs
      by_cases h0 : σ = {⟨0, by omega⟩}
      · exact Or.inl h0
      · obtain ⟨a, ha1, ham, _, rfl⟩ := eq_critSet_of_inUnmatched_n hn hm1 hmn hs h0
        have hb : n - d + a = ℓ * d + a := by
          have : (ℓ + 1) * d = ℓ * d + d := by ring
          omega
        exact Or.inr ⟨a, Finset.mem_Icc.mpr ⟨ha1, ham⟩, by rw [hb]⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha
        have hb : ℓ * d + a = n - d + a := by
          have : (ℓ + 1) * d = ℓ * d + d := by ring
          omega
        have hbmod : (ℓ * d + a) % d = a := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega : a < d)]
        exact critSet_inUnmatched hn hmn ha1 ham hb (Or.inr hbmod)
  have hcard_a : ∀ a ∈ Finset.Icc 1 m, (critSet n d a (ℓ * d + a)).card = 2 * ℓ + 1 := by
    intro a ha
    obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha
    have hstep : (ℓ + 1) * d = ℓ * d + d := by ring
    have hbmod : (ℓ * d + a) % d = a := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : a < d)]
    have hbdiv : (ℓ * d + a) / d = ℓ := by
      rw [show ℓ * d + a = a + d * ℓ by ring, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega : a < d), zero_add]
    rw [card_critSet ha1 (by omega) (by omega) (Or.inr hbmod), hbmod, hbdiv]
    simp only [↓reduceIte]; omega
  let S : Finset (Finset (Fin n)) := (Finset.Icc 1 m).image fun a ↦ critSet n d a (ℓ * d + a)
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · intro a₁ ha₁ a₂ ha₂ hEq
      obtain ⟨ha₁1, ha₁m⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ha₁)
      obtain ⟨ha₂1, ha₂m⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ha₂)
      have h1 : (⟨a₁, by omega⟩ : Fin n) ∈ critSet n d a₁ (ℓ * d + a₁) :=
        mem_critSet_iff.mpr ⟨by dsimp only; exact le_rfl, by dsimp only; omega,
          Or.inr (by dsimp only; exact Nat.mod_eq_of_lt (by omega))⟩
      have h2 : (⟨a₂, by omega⟩ : Fin n) ∈ critSet n d a₂ (ℓ * d + a₂) :=
        mem_critSet_iff.mpr ⟨by dsimp only; exact le_rfl, by dsimp only; omega,
          Or.inr (by dsimp only; exact Nat.mod_eq_of_lt (by omega))⟩
      dsimp only at hEq
      rw [hEq] at h1; rw [← hEq] at h2
      have hle1 := (mem_critSet_iff.mp h1).1; have hle2 := (mem_critSet_iff.mp h2).1
      dsimp only at hle1 hle2; omega
  have h0_not_S : ({⟨0, by omega⟩} : Finset (Fin n)) ∉ S := by
    intro h; obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp h
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    have := (mem_critSet_iff.mp (hEq ▸ Finset.mem_singleton_self _)).1
    dsimp only at this; omega
  intro p
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun σ : Finset (Fin n) ↦
      (DiscreteVectorField.lexMatching (circularArcNerve n k)).IsCritical σ ∧ σ.card = p + 1) =
      (if p = 0 then {{⟨0, by omega⟩}} else ∅) ∪ (if p = 2 * ℓ then S else ∅) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcrit_iff, Finset.mem_union]
    constructor
    · rintro ⟨rfl | ⟨a, ha, rfl⟩, hcard⟩
      · have hp0 : p = 0 := by simp at hcard; omega
        left; simp [hp0]
      · have hc := hcard_a a ha
        have hp2l : p = 2 * ℓ := by omega
        right; simp only [hp2l, ↓reduceIte, S, Finset.mem_image]; exact ⟨a, ha, rfl⟩
    · rintro (hL | hR)
      · by_cases hp0 : p = 0
        · subst hp0; simp only [↓reduceIte, Finset.mem_singleton] at hL; subst hL
          exact ⟨Or.inl rfl, Finset.card_singleton _⟩
        · simp [hp0] at hL
      · by_cases hp2l : p = 2 * ℓ
        · subst hp2l; simp only [↓reduceIte, S, Finset.mem_image] at hR
          obtain ⟨a, ha, rfl⟩ := hR
          exact ⟨Or.inr ⟨a, ha, rfl⟩, hcard_a a ha⟩
        · simp [hp2l] at hR
  rw [hfilt]
  have hdisj : Disjoint (if p = 0 then ({{⟨0, by omega⟩}} : Finset (Finset (Fin n))) else ∅)
      (if p = 2 * ℓ then S else ∅) := by
    split_ifs
    · exact Finset.disjoint_singleton_left.mpr h0_not_S
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  rw [Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp [hS_card]

private lemma lexUnmatched_odd_critSet {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    (hlo : n * ℓ < k * (ℓ + 1)) (hhi : k * (ℓ + 2) < n * (ℓ + 1)) :
    ∃ σ₀ : Finset (Fin n), σ₀.card = 2 * ℓ + 2 ∧
      ∀ s : Finset (Fin n),
        s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve n k) n ↔
          s = {⟨0, by omega⟩} ∨ s = σ₀ := by
  classical
  set m := n - 1 - k; set d := m + 1
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hk_eq : k + d = n := by omega
  have hlow_d : (ℓ + 1) * d < n := by nlinarith
  have hhi_d : n < (ℓ + 2) * d := by nlinarith
  set r := n - (ℓ + 1) * d
  have hr1 : 1 ≤ r := by omega
  have hrd : r < d := by have : (ℓ + 2) * d = (ℓ + 1) * d + d := (by ring); omega
  set a₀ := d - r
  have ha₀1 : 1 ≤ a₀ := by omega
  have ha₀m : a₀ ≤ m := by omega
  have hb₀_eq : (ℓ + 1) * d = n - d + a₀ := by omega
  refine ⟨critSet n d a₀ ((ℓ + 1) * d), ?_, fun s ↦ ?_⟩
  · have hbmod : ((ℓ + 1) * d) % d = 0 := Nat.mul_mod_left (ℓ + 1) d
    have hbdiv : ((ℓ + 1) * d) / d = ℓ + 1 := Nat.mul_div_cancel (ℓ + 1) (by omega)
    rw [card_critSet ha₀1 (by omega) hlow_d (Or.inl hbmod), hbmod, hbdiv]
    simp only [show ¬ (0 = a₀) by omega, ↓reduceIte]; omega
  · rw [mem_lexUnmatched_iff_inUnmatched hn hk n (by omega) le_rfl]
    constructor
    · intro hs; by_cases h0 : s = {⟨0, by omega⟩}; · exact Or.inl h0
      obtain ⟨a, ha1, ham, hbmod, rfl⟩ := eq_critSet_of_inUnmatched_n hn hm1 hmn hs h0
      have hb_val : n - d + a = ℓ * d + (r + a) := by
        have : (ℓ + 1) * d = ℓ * d + d := by ring
        omega
      have hbmod' : (r + a) % d = 0 ∨ (r + a) % d = a := by
        rw [hb_val, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod] at hbmod; exact hbmod
      have ha_eq : a = a₀ := by
        rcases hbmod' with h0m | ham' <;> by_cases hlt : r + a < d
        · rw [Nat.mod_eq_of_lt hlt] at h0m; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0m; omega
        · rw [Nat.mod_eq_of_lt hlt] at ham'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ham'; omega
      subst ha_eq; exact Or.inr (by rw [← hb₀_eq])
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact critSet_inUnmatched hn hmn ha₀1 ha₀m hb₀_eq (Or.inl (Nat.mul_mod_left _ d))

/-- **Theorem 3.5 (odd-dimensional sphere-bouquet form)** of Adamaszek, Adams, Frick, Peterson,
and Previte-Johnson (2016): if `2 ≤ n`, `k + 1 < n`, `n * ℓ < k * (ℓ + 1)`, and
`k * (ℓ + 2) < n * (ℓ + 1)`, then `(circularArcNerve n k).Realization` is homotopy equivalent to
`TopCat.sphereBouquet 1 (2 * ℓ + 1)`. -/
theorem circularArcNerve_homotopyEquiv_sphereBouquet_odd {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    (hlo : n * ℓ < k * (ℓ + 1)) (hhi : k * (ℓ + 2) < n * (ℓ + 1)) :
    Nonempty ((circularArcNerve n k).Realization ≃ₕ TopCat.sphereBouquet 1 (2 * ℓ + 1)) := by
  classical
  obtain ⟨σ₀, hcard_odd, hcrit_unmatched⟩ := lexUnmatched_odd_critSet hn hk hlo hhi
  refine DiscreteVectorField.exists_homotopyEquiv_sphereBouquet (Set.toFinite _)
    (DiscreteVectorField.lexMatching_isGradient (circularArcNerve n k)) 1 (2 * ℓ + 1) ?_
  intro p; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun σ : Finset (Fin n) ↦
      (DiscreteVectorField.lexMatching (circularArcNerve n k)).IsCritical σ ∧ σ.card = p + 1) =
      if p = 0 then {{⟨0, by omega⟩}} else if p = 2 * ℓ + 1 then {σ₀} else ∅ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      DiscreteVectorField.lexMatching_isCritical_iff, hcrit_unmatched]
    by_cases hp0 : p = 0
    · subst hp0; simp only [zero_add, ↓reduceIte, Finset.mem_singleton]
      exact ⟨fun ⟨h, hc⟩ ↦ h.elim id (fun he ↦ by rw [he, hcard_odd] at hc; omega),
        fun h ↦ ⟨Or.inl h, h ▸ Finset.card_singleton _⟩⟩
    · by_cases hp1 : p = 2 * ℓ + 1
      · subst hp1; simp only [hp0, ↓reduceIte, Finset.mem_singleton]
        exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun he ↦ by rw [he, Finset.card_singleton] at hc; omega) id,
          fun h ↦ ⟨Or.inr h, h ▸ hcard_odd⟩⟩
      · simp only [hp0, hp1, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> [simp [hp0]; omega]
  rw [hfilt]; by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hp1 : p = 2 * ℓ + 1
    · subst hp1; simp
    · simp [hp0, hp1]

/-- **Theorem 3.5 (odd-dimensional sphere case)** of Adamaszek, Adams, Frick, Peterson, and
Previte-Johnson (2016): if `2 ≤ n`, `k + 1 < n`, `n * ℓ < k * (ℓ + 1)`, and
`k * (ℓ + 2) < n * (ℓ + 1)`, then `(circularArcNerve n k).Realization` is homotopy equivalent to
the `(2 * ℓ + 1)`-sphere `TopCat.sphere.{u} (2 * ℓ + 1)`. -/
theorem circularArcNerve_homotopyEquiv_sphere {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    (hlo : n * ℓ < k * (ℓ + 1)) (hhi : k * (ℓ + 2) < n * (ℓ + 1)) :
    Nonempty ((circularArcNerve n k).Realization ≃ₕ TopCat.sphere.{u} (2 * ℓ + 1)) := by
  obtain ⟨e₁⟩ := circularArcNerve_homotopyEquiv_sphereBouquet_odd hn hk hlo hhi
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_sphere_of_sphereBouquet_one.{u} (2 * ℓ + 1)
  exact ⟨e₁.trans e₂⟩

end MainTheorems

/-! ### 4. The `k = 0` discrete case -/

section ZeroCase

private theorem circularArcNerve_zero_eq_bot (n : ℕ) :
    circularArcNerve n 0 =
      (⊥ : AbstractSimplicialComplex (Fin n)).toPreAbstractSimplicialComplex := by
  ext σ
  change σ ∈ circularArcNerve n 0 ↔ σ ∈ (⊥ : AbstractSimplicialComplex (Fin n))
  rw [mem_circularArcNerve_iff, TauCeti.AbstractSimplicialComplex.mem_bot]
  have hmod0 : ∀ {x i : Fin n}, (x.1 + n - i.1) % n ≤ 0 → x = i := by
    intro x i hle
    have h0 : (x.1 + n - i.1) % n = 0 := Nat.eq_zero_of_le_zero hle
    have hxlt : x.1 < n := x.2; have hilt : i.1 < n := i.2
    apply Fin.ext
    by_cases hix : i.1 ≤ x.1
    · rw [show x.1 + n - i.1 = (x.1 - i.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : x.1 - i.1 < n)] at h0; omega
    · rw [Nat.mod_eq_of_lt (by omega : x.1 + n - i.1 < n)] at h0; omega
  constructor
  · rintro ⟨⟨y, hy⟩, i, hi⟩
    refine ⟨i, ?_⟩; ext x; rw [Finset.mem_singleton]
    exact ⟨fun hx ↦ hmod0 (hi x hx), fun h ↦ h ▸ (hmod0 (hi y hy)) ▸ hy⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Finset.singleton_nonempty i, i, fun x hx ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx, show i.1 + n - i.1 = n by omega, Nat.mod_self]

/-- For every `n : ℕ`, the geometric realization of `circularArcNerve n 0` is homeomorphic to the
discrete finite space `Fin n`. -/
noncomputable def circularArcNerveZeroHomeomorphFin (n : ℕ) :
    (circularArcNerve n 0).Realization ≃ₜ Fin n :=
  let e₀ : (circularArcNerve n 0).Realization ≃ₜ
      (⊥ : AbstractSimplicialComplex (Fin n)).toPreAbstractSimplicialComplex.Realization :=
    Homeomorph.setCongr (congrArg (fun P : PreAbstractSimplicialComplex (Fin n) ↦
      { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin n)) |
        x.1.support ∈ P }) (circularArcNerve_zero_eq_bot n))
  (e₀.trans (Realization.homeomorphAbstract (⊥ : AbstractSimplicialComplex (Fin n)))).trans
    AbstractSimplicialComplex.realizationBotHomeomorph

/-- For every `n : ℕ`, `(circularArcNerve n 0).Realization` is homotopy equivalent to `Fin n`. -/
theorem circularArcNerve_zero_homotopyEquiv_fin (n : ℕ) :
    Nonempty ((circularArcNerve n 0).Realization ≃ₕ Fin n) :=
  ⟨(circularArcNerveZeroHomeomorphFin n).toHomotopyEquiv⟩

/-- For `2 ≤ n`, `(circularArcNerve n 0).Realization` is homotopy equivalent to
`TopCat.sphereBouquet (n - 1) 0`. -/
theorem circularArcNerve_zero_homotopyEquiv_sphereBouquet {n : ℕ} (hn : 2 ≤ n) :
    Nonempty ((circularArcNerve n 0).Realization ≃ₕ TopCat.sphereBouquet (n - 1) 0) := by
  have h := circularArcNerve_homotopyEquiv_sphereBouquet (n := n) (k := 0) (ℓ := 0) hn
    (by omega) (by simp)
  rwa [Nat.sub_zero, Nat.mul_zero] at h

end ZeroCase

/-! ### 5. Concrete non-degenerate witnesses -/

section Witnesses

/-- Concrete witness: `𝒩(6, 3)` is homotopy equivalent to the wedge of two `2`-spheres
`TopCat.sphereBouquet 2 2`. -/
theorem circularArcNerve_six_three_homotopyEquiv_sphereBouquet :
    Nonempty ((circularArcNerve 6 3).Realization ≃ₕ TopCat.sphereBouquet 2 2) :=
  circularArcNerve_homotopyEquiv_sphereBouquet (ℓ := 1) (by omega) (by omega) (by norm_num)

/-- Concrete witness: `𝒩(5, 2)` is homotopy equivalent to the circle `TopCat.sphere 1`. -/
theorem circularArcNerve_five_two_homotopyEquiv_sphere :
    Nonempty ((circularArcNerve 5 2).Realization ≃ₕ TopCat.sphere.{0} 1) :=
  circularArcNerve_homotopyEquiv_sphere (ℓ := 0) (by omega) (by omega) (by omega) (by omega)

/-- Concrete witness: `𝒩(7, 4)` is homotopy equivalent to the `3`-sphere `TopCat.sphere 3`. -/
theorem circularArcNerve_seven_four_homotopyEquiv_sphere :
    Nonempty ((circularArcNerve 7 4).Realization ≃ₕ TopCat.sphere.{0} 3) :=
  circularArcNerve_homotopyEquiv_sphere (ℓ := 1) (by omega) (by omega) (by omega) (by omega)

end Witnesses

end PreAbstractSimplicialComplex

namespace PaperLib.CircularArcNerve

open PreAbstractSimplicialComplex

/-- Stage-by-stage characterization of `lexUnmatched (circularArcNerve n k) v` for
`1 ≤ v ≤ n`. -/
theorem mem_lexUnmatched_circularArcNerve_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    {v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (s : Finset (Fin n)) :
    s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve n k) v ↔
      s = {⟨0, by omega⟩} ∨
        ∃ hne : s.Nonempty, (⟨0, by omega⟩ : Fin n) ∉ s ∧
          let a := (s.min' hne).val
          let b := (s.max' hne).val
          let m := n - 1 - k
          let d := m + 1
          (1 ≤ a ∧ a ≤ m ∧ n - m ≤ b ∧ b ≤ n - 1 ∧ b - a ≤ n - d) ∧
          (∀ x ∈ s, x.val < b → ∃ y ∈ s, x.val < y.val ∧ y.val ≤ x.val + m) ∧
          (let u := min (v - 1) m
           if u < a then n - d + u + 1 ≤ b
           else b = n - d + a ∧ ∀ x ∈ s, ¬ (a < x.val ∧ x.val ≤ m)) ∧
          (∀ w, d ≤ w → w < v → w ≤ b →
            (w % d = 0 → ∃ hw : w < n, ⟨w, hw⟩ ∈ s ∧
              ∀ x ∈ s, ¬ (w < x.val ∧ x.val < w + a ∧ x.val ≤ b)) ∧
            (w % d = a → ∃ hw : w < n, ⟨w, hw⟩ ∈ s ∧
              ∀ x ∈ s, ¬ (w < x.val ∧ x.val < (w / d + 1) * d ∧ x.val ≤ b))) :=
  mem_lexUnmatched_iff_inUnmatched hn hk v hv1 hvn s

/-- In the odd-sphere regime `n * ℓ < k * (ℓ + 1)` and `k * (ℓ + 2) < n * (ℓ + 1)`, the terminal
unmatched simplices of `circularArcNerve n k` are `{0}` and one `(2 * ℓ + 1)`-simplex. -/
theorem exists_crit_lexUnmatched_circularArcNerve_odd {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : k + 1 < n)
    (hlo : n * ℓ < k * (ℓ + 1)) (hhi : k * (ℓ + 2) < n * (ℓ + 1)) :
    ∃ σ₀ : Finset (Fin n), σ₀.card = 2 * ℓ + 2 ∧
      ∀ s : Finset (Fin n),
        s ∈ DiscreteVectorField.lexUnmatched (circularArcNerve n k) n ↔
          s = {⟨0, by omega⟩} ∨ s = σ₀ :=
  lexUnmatched_odd_critSet hn hk hlo hhi

end PaperLib.CircularArcNerve
