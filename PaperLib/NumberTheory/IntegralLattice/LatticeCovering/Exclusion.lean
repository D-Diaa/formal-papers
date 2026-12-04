/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IntegralLattice.LatticeCovering.Minimal

import Mathlib.Tactic.IntervalCases
import PaperLib.NumberTheory.IntegralLattice.LatticeCovering.LengthFour

/-!
# Structural Exclusion Criteria for Lattice Coverings of Length at Most Four

This module derives index distribution laws and modular exclusion criteria for finite coverings of
$\mathbb{Z}^2$ by at most $4$ proper sublattices from the classification of minimal coverings in
`PaperLib.NumberTheory.IntegralLattice.LatticeCovering.LengthFour`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `NumberTheory.LatticeCovering.minimalLatticeCovering_index_cases`: index distribution of any
  minimal covering `(L i)_{i ∈ Fin k}` for $1 \le k \le 4$.
* `NumberTheory.LatticeCovering.not_covering_of_two_proper_sublattices`: a finite covering cannot
  be contained in the union of two proper finite-index sublattices.
* `NumberTheory.LatticeCovering.not_covering_of_three_proper_sublattices_of_index_ne_two`: a
  finite covering cannot be contained in the union of three proper finite-index sublattices unless
  all three have index $2$.
* `NumberTheory.LatticeCovering.exists_index_eq_two_of_covering_four`: if four proper sublattices
  cover $\mathbb{Z}^2$ and none has index $3$, at least one of the last three has index $2$.
* `NumberTheory.LatticeCovering.not_covering_of_two_eight_dvd`: four proper sublattices covering
  $\mathbb{Z}^2$ cannot include two whose indices are divisible by $8$.
* `NumberTheory.LatticeCovering.not_covering_of_two_odd_prime_dvd`: four proper sublattices
  covering $\mathbb{Z}^2$ cannot include two whose indices are divisible by an odd prime $p$ not
  dividing the index of the first.
* `NumberTheory.LatticeCovering.pairwise_ne_and_index_three_of_covering_four`: if four proper
  sublattices cover $\mathbb{Z}^2$, the first has index $3$, and another has index divisible by
  $3$, then all four are pairwise distinct of index $3$.

## References

* B. H. Neumann, *Groups covered by permutable subsets*, J. London Math. Soc. **s1-29** (1954),
  236–248, `doi:10.1112/jlms/s1-29.2.236`.
* M. J. Tomkinson, *Groups covered by finitely many cosets or subgroups*, Comm. Algebra **15**
  (1987), 845–859, `doi:10.1080/00927878708823438`.
* R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A
  **22** (1977), 253–266, `doi:10.1016/0097-3165(77)90001-2`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Grundlehren
  math. Wiss. **290**, Springer, New York, 1999, `doi:10.1007/978-1-4757-6568-7`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, New York, 1976,
  `doi:10.1007/978-3-662-28579-4`.

## Tags

integral lattice, lattice covering, minimal covering, subgroup index, exclusion criteria
-/

public section

namespace NumberTheory.LatticeCovering

private lemma index_ne_one_of_le_proper {L' L : AddSubgroup (Fin 2 → ℤ)}
    (hle : L' ≤ L) (hproper : L ≠ ⊤) : L'.index ≠ 1 :=
  fun h1 ↦ hproper (eq_top_iff.mpr ((AddSubgroup.index_eq_one.mp h1) ▸ hle))

private lemma index_eq_of_le_prime {L' L : AddSubgroup (Fin 2 → ℤ)}
    (hle : L' ≤ L) (hproper : L ≠ ⊤) {p : ℕ} (hp : Nat.Prime p) (hidx : L'.index = p) :
    L.index = p :=
  ((Nat.dvd_prime hp).mp (hidx ▸ AddSubgroup.index_dvd_of_le hle)).resolve_left
    (mt AddSubgroup.index_eq_one.mp hproper)

private lemma exists_apply_eq_or_of_three_le {k' : ℕ} (hk' : 3 ≤ k') {φ : Fin k' → Fin 4}
    (hinj : Function.Injective φ) {i₁ i₂ : Fin 4} (hi12 : i₁ ≠ i₂) :
    (∃ r, φ r = i₁) ∨ (∃ r, φ r = i₂) := by
  by_contra hneither
  push Not at hneither
  have hcard_le : k' ≤ ((Finset.univ.erase i₁).erase i₂ : Finset (Fin 4)).card := by
    calc k' = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      _ ≤ ((Finset.univ.erase i₁).erase i₂ : Finset (Fin 4)).card :=
          Finset.card_le_card fun x hx ↦ by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            simp [hneither.1 r, hneither.2 r]
  have hcard_er : ((Finset.univ.erase i₁).erase i₂ : Finset (Fin 4)).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₁)]
    decide
  omega

private lemma index_two_or_four_of_equiv {L C : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (σ : Fin 4 ≃ Fin 4) (hσ : ∀ i, L (σ i) = C i)
    (hmem : ∀ r, (C r).index = 2 ∨ (C r).index = 4)
    {r₀ r₁ : Fin 4} (hr : r₀ ≠ r₁) (h0 : (C r₀).index = 2) (h1 : (C r₁).index = 2) :
    (∀ i, (L i).index = 2 ∨ (L i).index = 4) ∧
      (∃ i j : Fin 4, i ≠ j ∧ (L i).index = 2 ∧ (L j).index = 2) :=
  ⟨fun i ↦ by rw [← σ.apply_symm_apply i, hσ (σ.symm i)]; exact hmem (σ.symm i),
    ⟨σ r₀, σ r₁, σ.injective.ne hr, by rw [hσ]; exact h0, by rw [hσ]; exact h1⟩⟩

/-- Every minimal lattice covering `(L i)_{i ∈ Fin k}` with `1 ≤ k ≤ 4` has `k ∈ {1, 3, 4}`,
every component index lies in `{1, 2, 3, 4}`, and if `k ≥ 3` every component index lies in
`{2, 3, 4}` (with all indices equal to `2` when `k = 3`, and either two `2`s and two `4`s or
four `3`s when `k = 4`). -/
theorem minimalLatticeCovering_index_cases {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {L : Fin k → AddSubgroup (Fin 2 → ℤ)} (h : IsMinimalLatticeCovering Finset.univ L) :
    (k = 1 ∧ ∀ i, (L i).index = 1) ∨
    (k = 3 ∧ ∀ i, (L i).index = 2) ∨
    (k = 4 ∧ ((∀ i, (L i).index = 2 ∨ (L i).index = 4) ∧
      (∃ i j : Fin k, i ≠ j ∧ (L i).index = 2 ∧ (L j).index = 2)) ∨
      (k = 4 ∧ Function.Injective L ∧ ∀ i, (L i).index = 3)) := by
  interval_cases k
  · refine Or.inl ⟨rfl, fun i ↦ ?_⟩
    fin_cases i
    have htop : L 0 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨j, _, hj⟩ := h.1.exists_mem x
      rwa [Fin.eq_zero j] at hj
    simp [htop]
  · exact absurd h not_isMinimalLatticeCovering_two
  · obtain ⟨σ, hσ⟩ := eq_coveringThree_of_isMinimalLatticeCovering h
    refine Or.inr (Or.inl ⟨rfl, fun i ↦ ?_⟩)
    rw [← σ.apply_symm_apply i, hσ (σ.symm i), index_coveringThree]
  · obtain ⟨σ, hσ⟩ := eq_coveringFour_of_isMinimalLatticeCovering h
    rcases hσ with hA | hB | hC | hD
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, index_two_or_four_of_equiv σ hA (fun r ↦ by
          fin_cases r <;> simp [index_coveringFourA])
        (by decide : (0 : Fin 4) ≠ 2) index_coveringFourA.1 index_coveringFourA.2.2.1⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, index_two_or_four_of_equiv σ hB (fun r ↦ by
          fin_cases r <;> simp [index_coveringFourB])
        (by decide : (1 : Fin 4) ≠ 2) index_coveringFourB.2.1 index_coveringFourB.2.2.1⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, index_two_or_four_of_equiv σ hC (fun r ↦ by
          fin_cases r <;> simp [index_coveringFourC])
        (by decide : (0 : Fin 4) ≠ 1) index_coveringFourC.1 index_coveringFourC.2.1⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, fun i j hij ↦ ?_, fun i ↦ ?_⟩))
      · rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j, hD, hD] at hij
        exact σ.symm.injective (coveringFourD_injective hij)
      · rw [← σ.apply_symm_apply i, hD, index_coveringFourD]

/-- A finite family of subgroups of $\mathbb{Z}^2$ whose union is contained in the union of two
proper finite-index sublattices cannot cover $\mathbb{Z}^2$. -/
theorem not_covering_of_two_proper_sublattices {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} {K₀ K₁ : AddSubgroup (Fin 2 → ℤ)}
    [hfin0 : K₀.FiniteIndex] [hfin1 : K₁.FiniteIndex] (hK₀ : K₀ ≠ ⊤) (hK₁ : K₁ ≠ ⊤)
    (hsub : ∀ i ∈ s, L i ≤ K₀ ∨ L i ≤ K₁) :
    ¬ IsLatticeCovering s L := by
  intro hcov
  let K : Fin 2 → AddSubgroup (Fin 2 → ℤ) := ![K₀, K₁]
  have hKcov : IsLatticeCovering Finset.univ K := by
    refine ⟨fun j _ ↦ by fin_cases j <;> assumption, fun x ↦ ?_⟩
    obtain ⟨i, hi, hx⟩ := hcov.exists_mem x
    rcases hsub i hi with h0 | h1
    · exact ⟨0, Finset.mem_univ 0, h0 hx⟩
    · exact ⟨1, Finset.mem_univ 1, h1 hx⟩
  obtain ⟨k', φ, L', hk1, hk2, _, _, hmin, hle⟩ := exists_minimalLatticeCovering hKcov
  have hk2' : k' ≤ 2 := by simpa using hk2
  rcases minimalLatticeCovering_index_cases hk1 (by omega) hmin with
    ⟨rfl, hidx⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have hKproper : K (φ 0) ≠ ⊤ := by
      generalize φ 0 = j
      fin_cases j <;> simpa [K]
    exact index_ne_one_of_le_proper (hle 0) hKproper (hidx 0)
  · omega
  · omega
  · omega

/-- A finite family of subgroups of $\mathbb{Z}^2$ whose union is contained in the union of three
proper finite-index sublattices, at least one of which has index different from $2$, cannot cover
$\mathbb{Z}^2$. -/
theorem not_covering_of_three_proper_sublattices_of_index_ne_two {ι : Type*} {s : Finset ι}
    {L : ι → AddSubgroup (Fin 2 → ℤ)} (K : Fin 3 → AddSubgroup (Fin 2 → ℤ))
    [hfin : ∀ j, (K j).FiniteIndex] (hproper : ∀ j, K j ≠ ⊤)
    (hne2 : ∃ j : Fin 3, (K j).index ≠ 2)
    (hsub : ∀ i ∈ s, ∃ j : Fin 3, L i ≤ K j) :
    ¬ IsLatticeCovering s L := by
  intro hcov
  have hKcov : IsLatticeCovering Finset.univ K := by
    refine ⟨fun j _ ↦ hfin j, fun x ↦ ?_⟩
    obtain ⟨i, hi, hx⟩ := hcov.exists_mem x
    obtain ⟨j, hij⟩ := hsub i hi
    exact ⟨j, Finset.mem_univ j, hij hx⟩
  obtain ⟨k', φ, L', hk1, hk3, hinj, _, hmin, hle⟩ := exists_minimalLatticeCovering hKcov
  have hk3' : k' ≤ 3 := by simpa using hk3
  rcases minimalLatticeCovering_index_cases hk1 (by omega) hmin with
    ⟨rfl, hidx⟩ | ⟨rfl, hidx⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact index_ne_one_of_le_proper (hle 0) (hproper (φ 0)) (hidx 0)
  · have hsurj : Function.Surjective φ := Finite.injective_iff_bijective.mp hinj |>.2
    obtain ⟨j, hjne⟩ := hne2
    obtain ⟨r, rfl⟩ := hsurj j
    exact hjne (index_eq_of_le_prime (hle r) (hproper (φ r)) Nat.prime_two (hidx r))
  · omega
  · omega

/-- If four proper sublattices cover $\mathbb{Z}^2$ and none has index $3$, then at least one of the
last three sublattices has index $2$. -/
theorem exists_index_eq_two_of_covering_four {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hcov : IsLatticeCovering Finset.univ L) (hproper : ∀ i, L i ≠ ⊤)
    (hne3 : ∀ i, (L i).index ≠ 3) :
    ∃ i : Fin 4, i ≠ 0 ∧ (L i).index = 2 := by
  obtain ⟨k', φ, L', hk1, hk4, hinj, _, hmin, hle⟩ := exists_minimalLatticeCovering hcov
  have hk4' : k' ≤ 4 := by simpa using hk4
  rcases minimalLatticeCovering_index_cases hk1 hk4' hmin with
    ⟨rfl, hidx⟩ | ⟨rfl, hidx⟩ | ⟨rfl, _, ⟨r₁, r₂, hr12, hr₁, hr₂⟩⟩ | ⟨rfl, _, hidx⟩
  · exact absurd (hidx 0) (index_ne_one_of_le_proper (hle 0) (hproper (φ 0)))
  · have h2 : ∀ r, (L (φ r)).index = 2 := fun r ↦
      index_eq_of_le_prime (hle r) (hproper (φ r)) Nat.prime_two (hidx r)
    by_cases h0 : φ 0 = 0
    · exact ⟨φ 1, fun h1 ↦ absurd (hinj (h1.trans h0.symm)) (by decide), h2 1⟩
    · exact ⟨φ 0, h0, h2 0⟩
  · by_cases h0 : φ r₁ = 0
    · exact ⟨φ r₂, fun h1 ↦ hr12 (hinj (h0.trans h1.symm)),
        index_eq_of_le_prime (hle r₂) (hproper (φ r₂)) Nat.prime_two hr₂⟩
    · exact ⟨φ r₁, h0, index_eq_of_le_prime (hle r₁) (hproper (φ r₁)) Nat.prime_two hr₁⟩
  · exact absurd (index_eq_of_le_prime (hle 0) (hproper (φ 0)) Nat.prime_three (hidx 0))
      (hne3 (φ 0))

/-- Four proper sublattices of $\mathbb{Z}^2$ cannot cover $\mathbb{Z}^2$ if at least two of them
have index divisible by $8$. -/
theorem not_covering_of_two_eight_dvd {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hcov : IsLatticeCovering Finset.univ L) (hproper : ∀ i, L i ≠ ⊤)
    {i₁ i₂ : Fin 4} (hi12 : i₁ ≠ i₂) (h8_1 : 8 ∣ (L i₁).index) (h8_2 : 8 ∣ (L i₂).index) :
    False := by
  obtain ⟨k', φ, L', hk1, hk4, hinj, _, hmin, hle⟩ := exists_minimalLatticeCovering hcov
  have hk4' : k' ≤ 4 := by simpa using hk4
  have hk_ge_and_not8 : 3 ≤ k' ∧ ∀ r, ¬ (8 ∣ (L' r).index) := by
    rcases minimalLatticeCovering_index_cases hk1 hk4' hmin with
      ⟨rfl, hidx⟩ | ⟨rfl, hidx⟩ | ⟨rfl, hidx, _⟩ | ⟨rfl, _, hidx⟩
    · exact absurd (hidx 0) (index_ne_one_of_le_proper (hle 0) (hproper (φ 0)))
    · exact ⟨le_rfl, fun r ↦ by rw [hidx r]; decide⟩
    · exact ⟨by decide, fun r ↦ by rcases hidx r with h2 | h4 <;> omega⟩
    · exact ⟨by decide, fun r ↦ by rw [hidx r]; decide⟩
  rcases exists_apply_eq_or_of_three_le hk_ge_and_not8.1 hinj hi12 with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact hk_ge_and_not8.2 r (h8_1.trans (AddSubgroup.index_dvd_of_le (hle r)))
  · exact hk_ge_and_not8.2 r (h8_2.trans (AddSubgroup.index_dvd_of_le (hle r)))

/-- Four proper sublattices of $\mathbb{Z}^2$ cannot cover $\mathbb{Z}^2$ if an odd prime $p$
does not divide the index of `L 0` while $p$ divides the indices of two distinct sublattices
`L i₁` and `L i₂`. -/
theorem not_covering_of_two_odd_prime_dvd {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hcov : IsLatticeCovering Finset.univ L) (hproper : ∀ i, L i ≠ ⊤)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp0 : ¬ (p ∣ (L 0).index))
    {i₁ i₂ : Fin 4} (hi12 : i₁ ≠ i₂) (hp1 : p ∣ (L i₁).index) (hp2' : p ∣ (L i₂).index) :
    False := by
  obtain ⟨k', φ, L', hk1, hk4, hinj, _, hmin, hle⟩ := exists_minimalLatticeCovering hcov
  have hk4' : k' ≤ 4 := by simpa using hk4
  rcases minimalLatticeCovering_index_cases hk1 hk4' hmin with
    ⟨rfl, hidx⟩ | ⟨rfl, hidx⟩ | ⟨rfl, hidx, _⟩ | ⟨rfl, _, hidx⟩
  · exact absurd (hidx 0) (index_ne_one_of_le_proper (hle 0) (hproper (φ 0)))
  · rcases exists_apply_eq_or_of_three_le le_rfl hinj hi12 with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hdvd : p ∣ 2 := (hidx r) ▸ hp1.trans (AddSubgroup.index_dvd_of_le (hle r))
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    · have hdvd : p ∣ 2 := (hidx r) ▸ hp2'.trans (AddSubgroup.index_dvd_of_le (hle r))
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  · have hsurj : Function.Surjective φ := Finite.injective_iff_bijective.mp hinj |>.2
    obtain ⟨r, rfl⟩ := hsurj i₁
    have hdvd : p ∣ (L' r).index := hp1.trans (AddSubgroup.index_dvd_of_le (hle r))
    rcases hidx r with h2 | h4
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (h2 ▸ hdvd) |>.resolve_left hp.ne_one)
    · have h4eq : (4 : ℕ) = 2 ^ 2 := rfl
      have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (h4eq ▸ h4 ▸ hdvd)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)
  · have hsurj : Function.Surjective φ := Finite.injective_iff_bijective.mp hinj |>.2
    obtain ⟨r₁, rfl⟩ := hsurj i₁
    obtain ⟨r₀, hr₀⟩ := hsurj 0
    have hdvd1 : p ∣ 3 := (hidx r₁) ▸ hp1.trans (AddSubgroup.index_dvd_of_le (hle r₁))
    have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp hdvd1 |>.resolve_left hp.ne_one
    have hL0 : (L 0).index = 3 :=
      index_eq_of_le_prime (hr₀ ▸ hle r₀) (hr₀ ▸ hproper (φ r₀)) Nat.prime_three (hidx r₀)
    exact hp0 (by simp [hp3, hL0])

/-- If four proper sublattices of $\mathbb{Z}^2$ cover $\mathbb{Z}^2$, `(L 0).index = 3`, and at
least one of `L 1, L 2, L 3` has index divisible by $3$, then all four sublattices are pairwise
distinct and have index $3$. -/
theorem pairwise_ne_and_index_three_of_covering_four {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hcov : IsLatticeCovering Finset.univ L) (hproper : ∀ i, L i ≠ ⊤)
    (h0_idx : (L 0).index = 3) {i₁ : Fin 4} (hi10 : i₁ ≠ 0) (h3_1 : 3 ∣ (L i₁).index) :
    Function.Injective L ∧ ∀ i, (L i).index = 3 := by
  obtain ⟨k', φ, L', hk1, hk4, hinj, _, hmin, hle⟩ := exists_minimalLatticeCovering hcov
  have hk4' : k' ≤ 4 := by simpa using hk4
  rcases minimalLatticeCovering_index_cases hk1 hk4' hmin with
    ⟨rfl, hidx⟩ | ⟨rfl, hidx⟩ | ⟨rfl, hidx, _⟩ | ⟨rfl, hinjL', hidx⟩
  · exact absurd (hidx 0) (index_ne_one_of_le_proper (hle 0) (hproper (φ 0)))
  · rcases exists_apply_eq_or_of_three_le le_rfl hinj hi10.symm with ⟨r, hr⟩ | ⟨r, rfl⟩
    · have hdvd : 3 ∣ 2 :=
        (hidx r) ▸ (h0_idx ▸ hr ▸ AddSubgroup.index_dvd_of_le (hle r))
      omega
    · have hdvd : 3 ∣ 2 := (hidx r) ▸ h3_1.trans (AddSubgroup.index_dvd_of_le (hle r))
      omega
  · have hsurj : Function.Surjective φ := Finite.injective_iff_bijective.mp hinj |>.2
    obtain ⟨r, hr⟩ := hsurj 0
    have hdvd : 3 ∣ (L' r).index := h0_idx ▸ hr ▸ AddSubgroup.index_dvd_of_le (hle r)
    rcases hidx r with h2 | h4 <;> omega
  · have hsurj : Function.Surjective φ := Finite.injective_iff_bijective.mp hinj |>.2
    have hL'_eq : ∀ r, L' r = L (φ r) := fun r ↦
      eq_of_le_of_prime_index (hle r) (hidx r ▸ Nat.prime_three) (hproper (φ r))
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨ri, rfl⟩ := hsurj i
      obtain ⟨rj, rfl⟩ := hsurj j
      rw [← hL'_eq ri, ← hL'_eq rj] at hij
      exact congrArg φ (hinjL' hij)
    · obtain ⟨r, rfl⟩ := hsurj i
      rw [← hL'_eq r, hidx r]

end NumberTheory.LatticeCovering
