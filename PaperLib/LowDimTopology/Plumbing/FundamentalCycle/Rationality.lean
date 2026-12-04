module

public import PaperLib.LowDimTopology.Plumbing.FundamentalCycle.Basic
public import TauCeti.LowDimTopology.Plumbing.Weight.Basic

import TauCeti.LowDimTopology.Plumbing.Weight.Polarization

/-!
# Laufer's Computation Sequence, Lattice Submodularity, and Rational Plumbings

This module develops Laufer's computation sequence, Artin's arithmetic genus, lattice submodularity
of characteristic weights, and the four-way Artin–Laufer rationality theorem on finite plumbing
lattices `TauCeti.PlumbingGraph`:

1. **Laufer's computation sequence and Artin's arithmetic genus**: single-coordinate **Laufer
   steps** `P.IsLauferStep z z'` preserve upper bounds by antinef cycles, monotonically increase
   Artin's **arithmetic genus** `P.arithmeticGenus z = 1 - χ_{K_P}(z)`, and strongly normalize from
   `1` (and from `Pi.single v₀ 1` on preconnected graphs) to `P.fundamentalCycle hP`, yielding
   `0 ≤ P.arithmeticGenus (P.fundamentalCycle hP)`.
2. **Lattice submodularity and Artin–Laufer rationality**: supermodularity of `P.intersectionForm`
   makes `P.characteristicWeight k` submodular and `P.arithmeticGenus` supermodular on `V → ℤ`. On
   any nonempty preconnected negative-definite plumbing, this yields the four-way **Artin–Laufer
   rationality theorem**: `P.IsRationalPlumbing ↔ p_a(Z_P) ≤ 0 ↔ p_a(Z_P) = 0 ↔` every Laufer step
   from `Pi.single v₀ 1` has pairing `1`.

## Main declarations

- `TauCeti.PlumbingGraph.IsLauferStep`, `TauCeti.PlumbingGraph.arithmeticGenus`,
  `TauCeti.PlumbingGraph.IsLauferStep.arithmeticGenus_le`,
  `TauCeti.PlumbingGraph.lauferSeq_length_le_sub_card`,
  `TauCeti.PlumbingGraph.exists_lauferSeq_fundamentalCycle_of_one_le`,
  `TauCeti.PlumbingGraph.exists_lauferSeq_fundamentalCycle_of_ones`,
  `TauCeti.PlumbingGraph.exists_lauferSeq_fundamentalCycle_of_single`,
  `TauCeti.PlumbingGraph.arithmeticGenus_fundamentalCycle_nonneg`:
  Laufer computation steps, arithmetic genus, strong normalization, and genus nonnegativity.
- `TauCeti.PlumbingGraph.characteristicWeight_inf_add_sup_le`,
  `TauCeti.PlumbingGraph.IsRationalPlumbing`,
  `TauCeti.PlumbingGraph.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_nonpos`,
  `TauCeti.PlumbingGraph.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero`,
  `TauCeti.PlumbingGraph.isRationalPlumbing_iff_lauferSeq_intersectionForm_eq_one`:
  lattice submodularity of `χ_k` and the Artin–Laufer rationality theorem.
-/

public section

namespace TauCeti

namespace PlumbingGraph

/-! ### Part 3: Laufer's Computation Sequence and Artin's Arithmetic Genus -/

section LauferAndGenus

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A lattice vector `z'` is obtained from `z` by a **Laufer step** (`IsLauferStep`) if
`z' = z + Pi.single v 1` at a vertex `v` satisfying `0 < P.intersectionForm z (Pi.single v 1)`. -/
def IsLauferStep (P : PlumbingGraph V) (z z' : V → ℤ) : Prop :=
  ∃ v : V, 0 < P.intersectionForm z (Pi.single v 1) ∧ z' = z + Pi.single v 1

/-- Defining characterization of `IsLauferStep`: adding a basis sphere `Pi.single v 1` at a
vertex `v` with strictly positive pairing against `z`. -/
@[simp, grind =]
theorem isLauferStep_iff (P : PlumbingGraph V) (z z' : V → ℤ) :
    P.IsLauferStep z z' ↔
      ∃ v : V, 0 < P.intersectionForm z (Pi.single v 1) ∧ z' = z + Pi.single v 1 := Iff.rfl

/-- **Normal-form characterization of `IsAntinef`**: `z` is antinef if and only if no Laufer step
starts at `z`. -/
theorem isAntinef_iff_forall_not_isLauferStep (P : PlumbingGraph V) (z : V → ℤ) :
    P.IsAntinef z ↔ ∀ z' : V → ℤ, ¬ P.IsLauferStep z z' := by
  rw [isAntinef_iff]
  exact ⟨fun hz _ ⟨v, hv, _⟩ ↦ not_lt_of_ge (hz v) hv, fun h v ↦ by
    by_contra hv; exact h (z + Pi.single v 1) ⟨v, lt_of_not_ge hv, rfl⟩⟩

/-- Every Laufer step is componentwise nondecreasing (`z ≤ z'`). -/
theorem IsLauferStep.le {P : PlumbingGraph V} {z z' : V → ℤ} (h : P.IsLauferStep z z') :
    z ≤ z' := by
  obtain ⟨v, -, rfl⟩ := h; intro u; rw [Pi.add_apply]; by_cases huv : u = v <;> simp [huv]

/-- Every Laufer step increases `∑ u, z u` by `1`. -/
theorem IsLauferStep.sum_eq {P : PlumbingGraph V} {z z' : V → ℤ} (h : P.IsLauferStep z z') :
    ∑ u : V, z' u = (∑ u : V, z u) + 1 := by
  obtain ⟨v, -, rfl⟩ := h; simp [Pi.add_apply, Finset.sum_add_distrib]

/-- **Key Z-matrix dominance step of Laufer's algorithm**: if `w` is antinef, `z ≤ w`, and
`0 < P.intersectionForm z (Pi.single v 1)`, then `z + Pi.single v 1 ≤ w`. -/
theorem IsAntinef.add_single_le {P : PlumbingGraph V} {w z : V → ℤ} (hw : P.IsAntinef w)
    (hzw : z ≤ w) {v : V} (hv : 0 < P.intersectionForm z (Pi.single v 1)) :
    z + Pi.single v (1 : ℤ) ≤ w := fun u ↦ by
  rw [Pi.add_apply]
  by_cases huv : u = v
  · subst huv; rw [Pi.single_eq_same]
    have hne : z u ≠ w u := fun heq ↦
      not_le_of_gt hv ((P.intersectionForm_single_right_mono_of_eq hzw heq).trans
        ((P.isAntinef_iff w).mp hw u))
    exact Int.add_one_le_iff.mpr (lt_of_le_of_ne (hzw u) hne)
  · rw [Pi.single_eq_of_ne huv, add_zero]; exact hzw u

/-- Every Laufer step preserves componentwise upper bounds by antinef vectors. -/
theorem IsLauferStep.le_of_isAntinef {P : PlumbingGraph V} {z z' w : V → ℤ}
    (h : P.IsLauferStep z z') (hw : P.IsAntinef w) (hzw : z ≤ w) : z' ≤ w := by
  obtain ⟨v, hv, rfl⟩ := h; exact hw.add_single_le hzw hv

/-- **Artin's arithmetic genus** `P.arithmeticGenus z` of a cycle `z : V → ℤ`, defined as
`1 - χ_{K_P}(z) = 1 + (z · z + K_P · z) / 2`. -/
noncomputable def arithmeticGenus (P : PlumbingGraph V) (z : V → ℤ) : ℤ :=
  1 - P.characteristicWeight
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ z

/-- Unfolded definition of `P.arithmeticGenus z` in terms of the canonical characteristic weight. -/
theorem arithmeticGenus_def (P : PlumbingGraph V) (z : V → ℤ) :
    P.arithmeticGenus z =
      1 - P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ z := by rfl

/-- Division-free adjunction equation for `P.arithmeticGenus z`:
`2 * P.arithmeticGenus z = 2 + P.intersectionForm z z + ∑ v, P.canonicalCharacteristic v * z v`. -/
theorem two_mul_arithmeticGenus (P : PlumbingGraph V) (z : V → ℤ) :
    2 * P.arithmeticGenus z =
      2 + P.intersectionForm z z + ∑ v : V, P.canonicalCharacteristic v * z v := by
  have h2 := P.two_mul_characteristicWeight
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ z
  rw [P.characteristicWeightNumerator_def] at h2; rw [P.arithmeticGenus_def]; linarith

/-- The arithmetic genus of the zero cycle is `1`. -/
@[simp]
theorem arithmeticGenus_zero (P : PlumbingGraph V) : P.arithmeticGenus 0 = 1 := by
  rw [P.arithmeticGenus_def, P.characteristicWeight_zero, sub_zero]

/-- Every basis sphere `Pi.single v 1` has arithmetic genus `0`. -/
@[simp]
theorem arithmeticGenus_single (P : PlumbingGraph V) (v : V) :
    P.arithmeticGenus (Pi.single v 1) = 0 := by
  rw [P.arithmeticGenus_def, P.characteristicWeight_canonical_single, sub_self]

/-- **Polarization of Artin's arithmetic genus**:
`p_a(x + y) = p_a(x) + p_a(y) + Q_P(x, y) - 1`. -/
theorem arithmeticGenus_add (P : PlumbingGraph V) (x y : V → ℤ) :
    P.arithmeticGenus (x + y) =
      P.arithmeticGenus x + P.arithmeticGenus y + P.intersectionForm x y - 1 := by
  rw [P.arithmeticGenus_def, P.arithmeticGenus_def, P.arithmeticGenus_def,
    P.characteristicWeight_add]; ring

/-- First-difference identity for `χ_{K_P}` along a basis sphere:
`χ_{K_P}(z + e_v) = χ_{K_P}(z) + 1 - Q_P(z, e_v)`. -/
theorem characteristicWeight_canonical_add_single (P : PlumbingGraph V) (z : V → ℤ) (v : V) :
    P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩
        (z + Pi.single v 1) =
      P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ z +
        1 - P.intersectionForm z (Pi.single v 1) := by
  rw [P.characteristicWeight_add, P.characteristicWeight_canonical_single]

/-- First-difference identity for `P.arithmeticGenus` along a basis sphere:
`p_a(z + e_v) = p_a(z) + Q_P(z, e_v) - 1`. -/
theorem arithmeticGenus_add_single (P : PlumbingGraph V) (z : V → ℤ) (v : V) :
    P.arithmeticGenus (z + Pi.single v 1) =
      P.arithmeticGenus z + P.intersectionForm z (Pi.single v 1) - 1 := by
  rw [P.arithmeticGenus_add, P.arithmeticGenus_single, add_zero]

/-- Adding a basis sphere preserves the arithmetic genus if and only if `Q_P(z, e_v) = 1`. -/
theorem arithmeticGenus_add_single_eq_iff (P : PlumbingGraph V) (z : V → ℤ) (v : V) :
    P.arithmeticGenus (z + Pi.single v 1) = P.arithmeticGenus z ↔
      P.intersectionForm z (Pi.single v 1) = 1 := by
  rw [P.arithmeticGenus_add_single]; omega

/-- Every Laufer step decreases or preserves the canonical characteristic weight `χ_{K_P}`. -/
theorem IsLauferStep.characteristicWeight_canonical_le {P : PlumbingGraph V} {z z' : V → ℤ}
    (h : P.IsLauferStep z z') :
    P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ z' ≤
      P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ z := by
  obtain ⟨v, hv, rfl⟩ := h; rw [P.characteristicWeight_canonical_add_single]; omega

/-- **Monotonicity of Artin's arithmetic genus along Laufer steps**: every Laufer step satisfies
`P.arithmeticGenus z ≤ P.arithmeticGenus z'`. -/
theorem IsLauferStep.arithmeticGenus_le {P : PlumbingGraph V} {z z' : V → ℤ}
    (h : P.IsLauferStep z z') : P.arithmeticGenus z ≤ P.arithmeticGenus z' := by
  obtain ⟨v, hv, rfl⟩ := h; rw [P.arithmeticGenus_add_single]; omega

private lemma lauferSeq_mono (P : PlumbingGraph V) {m : ℕ} {seq : Fin (m + 1) → V → ℤ}
    (hstep : ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ)) :
    ∀ k : Fin (m + 1), seq 0 ≤ seq k := by
  intro k; induction k using Fin.induction with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (hstep k).le

/-- Along any finite chain of Laufer steps with `seq 0 ≤ w` for an antinef `w`, `seq k ≤ w`. -/
theorem lauferSeq_le_of_isAntinef (P : PlumbingGraph V) {m : ℕ} {seq : Fin (m + 1) → V → ℤ}
    (hstep : ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ)) {w : V → ℤ}
    (hw : P.IsAntinef w) (h0 : seq 0 ≤ w) : ∀ k : Fin (m + 1), seq k ≤ w := by
  intro k; induction k using Fin.induction with
  | zero => exact h0
  | succ k ih => exact (hstep k).le_of_isAntinef hw ih

/-- Along any `m`-step Laufer chain, the coordinate sum increases by `m`. -/
theorem lauferSeq_sum_eq (P : PlumbingGraph V) :
    ∀ {m : ℕ} {seq : Fin (m + 1) → V → ℤ},
      (∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ)) →
        ∑ u : V, seq (Fin.last m) u = (∑ u : V, seq 0 u) + (m : ℤ)
  | 0, _, _ => by simp
  | m + 1, seq, hstep => by
    have ih := P.lauferSeq_sum_eq (m := m) (seq := fun k ↦ seq k.castSucc)
      (fun k ↦ hstep k.castSucc)
    rw [Fin.castSucc_zero] at ih
    have hlast := (hstep (Fin.last m)).sum_eq
    change ∑ u : V, seq (Fin.last (m + 1)) u = _ at hlast
    rw [hlast, ih]; push_cast; ring

/-- **Step bound for Laufer's computation sequence**: any `m`-step Laufer sequence starting at
`seq 0 ≤ Z_P` satisfies `(m : ℤ) ≤ ∑ u, P.fundamentalCycle hP u - ∑ u, seq 0 u`. -/
theorem lauferSeq_length_le_fundamentalCycle (P : PlumbingGraph V) (hP : P.IsNegativeDefinite)
    {m : ℕ} {seq : Fin (m + 1) → V → ℤ}
    (hstep : ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ))
    (h0 : seq 0 ≤ P.fundamentalCycle hP) :
    (m : ℤ) ≤ (∑ u : V, P.fundamentalCycle hP u) - ∑ u : V, seq 0 u := by
  have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
    P.lauferSeq_le_of_isAntinef hstep (P.fundamentalCycle_isAntinef hP) h0 (Fin.last m) u
  linarith [P.lauferSeq_sum_eq hstep]

/-- Any `m`-step Laufer sequence starting at `fun _ ↦ 1` has length at most
`(∑ u, P.fundamentalCycle hP u) - Fintype.card V`. -/
theorem lauferSeq_length_le_sub_card (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) {m : ℕ}
    {seq : Fin (m + 1) → V → ℤ}
    (hstep : ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ))
    (h0 : seq 0 = fun _ ↦ 1) :
    (m : ℤ) ≤ (∑ u : V, P.fundamentalCycle hP u) - (Fintype.card V : ℤ) := by
  have hlen := P.lauferSeq_length_le_fundamentalCycle hP hstep
    (h0 ▸ fun u ↦ P.one_le_fundamentalCycle hP u)
  rw [h0] at hlen; simpa using hlen

/-- **Confluence from `1 ≤ z₀ ≤ Z_P`**: every terminating Laufer sequence from `seq 0` with
`∀ u, 1 ≤ seq 0 u` and `seq 0 ≤ P.fundamentalCycle hP` ends at `P.fundamentalCycle hP` in
`(∑ u, P.fundamentalCycle hP u) - ∑ u, seq 0 u` steps. -/
theorem lauferSeq_last_eq_fundamentalCycle_of_one_le (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) {m : ℕ} {seq : Fin (m + 1) → V → ℤ}
    (hstep : ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ))
    (h1 : ∀ u, 1 ≤ seq 0 u) (h0 : seq 0 ≤ P.fundamentalCycle hP)
    (hterm : P.IsAntinef (seq (Fin.last m))) :
    seq (Fin.last m) = P.fundamentalCycle hP ∧
      (m : ℤ) = (∑ u : V, P.fundamentalCycle hP u) - ∑ u : V, seq 0 u := by
  have hmono := P.lauferSeq_mono hstep (Fin.last m)
  have heq : seq (Fin.last m) = P.fundamentalCycle hP := le_antisymm
    (P.lauferSeq_le_of_isAntinef hstep (P.fundamentalCycle_isAntinef hP) h0 (Fin.last m))
    (P.fundamentalCycle_le hP (fun u ↦ (h1 u).trans (hmono u)) hterm)
  have hsum := P.lauferSeq_sum_eq hstep; rw [heq] at hsum; exact ⟨heq, by linarith⟩

/-- **Confluence on preconnected plumbings from `0 < z₀ ≤ Z_P`**: every terminating Laufer sequence
from `0 < seq 0 ≤ P.fundamentalCycle hP` ends at `P.fundamentalCycle hP` in
`(∑ u, P.fundamentalCycle hP u) - ∑ u, seq 0 u` steps. -/
theorem lauferSeq_last_eq_fundamentalCycle_of_pos (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) {m : ℕ}
    {seq : Fin (m + 1) → V → ℤ}
    (hstep : ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ))
    (hpos : 0 < seq 0) (h0 : seq 0 ≤ P.fundamentalCycle hP)
    (hterm : P.IsAntinef (seq (Fin.last m))) :
    seq (Fin.last m) = P.fundamentalCycle hP ∧
      (m : ℤ) = (∑ u : V, P.fundamentalCycle hP u) - ∑ u : V, seq 0 u := by
  have hlast_pos : 0 < seq (Fin.last m) := lt_of_lt_of_le hpos (P.lauferSeq_mono hstep (Fin.last m))
  have heq : seq (Fin.last m) = P.fundamentalCycle hP := le_antisymm
    (P.lauferSeq_le_of_isAntinef hstep (P.fundamentalCycle_isAntinef hP) h0 (Fin.last m))
    (P.fundamentalCycle_le_of_pos_of_isAntinef hP hconn hlast_pos hterm)
  have hsum := P.lauferSeq_sum_eq hstep; rw [heq] at hsum; exact ⟨heq, by linarith⟩

private lemma exists_lauferSeq_aux (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) :
    ∀ (d : ℕ) (z₀ : V → ℤ),
      z₀ ≤ P.fundamentalCycle hP →
      (∀ {y : V → ℤ}, z₀ ≤ y → P.IsAntinef y → P.fundamentalCycle hP ≤ y) →
      (∑ u : V, (P.fundamentalCycle hP u - z₀ u).toNat) = d →
      ∃ (m : ℕ) (seq : Fin (m + 1) → V → ℤ),
        seq 0 = z₀ ∧ seq (Fin.last m) = P.fundamentalCycle hP ∧
          ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ) := by
  classical
  intro d; induction d with
  | zero =>
    intro z₀ hz₀ _ hd
    refine ⟨0, fun _ ↦ z₀, rfl, ?_, fun k ↦ Fin.elim0 k⟩
    change z₀ = P.fundamentalCycle hP
    exact le_antisymm hz₀ fun u ↦ sub_nonpos.mp
      (Int.toNat_eq_zero.mp (Finset.sum_eq_zero_iff.mp hd u (Finset.mem_univ u)))
  | succ d ih =>
    intro z₀ hz₀ hdom hd
    by_cases hant : P.IsAntinef z₀
    · exact ⟨0, fun _ ↦ z₀, rfl, le_antisymm hz₀ (hdom le_rfl hant), fun k ↦ Fin.elim0 k⟩
    · rw [P.isAntinef_iff_forall_not_isLauferStep] at hant; push Not at hant
      obtain ⟨z₁, hz₀₁⟩ := hant
      have hz₁_le : z₁ ≤ P.fundamentalCycle hP :=
        hz₀₁.le_of_isAntinef (P.fundamentalCycle_isAntinef hP) hz₀
      have hnat_sum : ∀ y : V → ℤ, y ≤ P.fundamentalCycle hP →
          ((∑ u : V, (P.fundamentalCycle hP u - y u).toNat : ℕ) : ℤ) =
            (∑ u : V, P.fundamentalCycle hP u) - ∑ u : V, y u := fun y hy ↦ by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (hy u))
      have hd₁ : (∑ u : V, (P.fundamentalCycle hP u - z₁ u).toNat) = d := by
        have hc₀ := hnat_sum z₀ hz₀; have hc₁ := hnat_sum z₁ hz₁_le
        have hsum₁ := hz₀₁.sum_eq; rw [hd] at hc₀; omega
      obtain ⟨m, seq, hseq0, hseqlast, hseqstep⟩ :=
        ih z₁ hz₁_le (fun hy hant_y ↦ hdom (hz₀₁.le.trans hy) hant_y) hd₁
      refine ⟨m + 1, Fin.cons z₀ seq, by simp, by simpa [Fin.cons_succ] using hseqlast, fun k ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simpa [Fin.cons_zero, Fin.cons_succ, hseq0] using hz₀₁
      · simpa [Fin.cons_succ] using hseqstep j

/-- **Termination of Laufer's sequence from `1 ≤ z₀ ≤ Z_P`**: from every `z₀` satisfying
`∀ u, 1 ≤ z₀ u` and `z₀ ≤ P.fundamentalCycle hP`, there exists a finite Laufer sequence ending at
`P.fundamentalCycle hP`. -/
theorem exists_lauferSeq_fundamentalCycle_of_one_le (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) {z₀ : V → ℤ} (h1 : ∀ u, 1 ≤ z₀ u)
    (hz₀ : z₀ ≤ P.fundamentalCycle hP) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → V → ℤ),
      seq 0 = z₀ ∧ seq (Fin.last m) = P.fundamentalCycle hP ∧
        ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ) :=
  P.exists_lauferSeq_aux hP _ z₀ hz₀
    (fun hy hant ↦ P.fundamentalCycle_le hP (fun u ↦ (h1 u).trans (hy u)) hant) rfl

/-- **Termination of Laufer's computation sequence from `fun _ ↦ 1`**: on any negative-definite
plumbing `P`, there exists a finite Laufer sequence from `fun _ ↦ 1` to `P.fundamentalCycle hP`. -/
theorem exists_lauferSeq_fundamentalCycle_of_ones (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → V → ℤ),
      seq 0 = (fun _ ↦ 1) ∧ seq (Fin.last m) = P.fundamentalCycle hP ∧
        ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ) :=
  P.exists_lauferSeq_fundamentalCycle_of_one_le hP (fun _ ↦ le_rfl)
    (fun u ↦ P.one_le_fundamentalCycle hP u)

/-- **Termination of Laufer's sequence on preconnected plumbings**: from every `0 < z₀ ≤ Z_P`,
there exists a finite Laufer sequence ending at `P.fundamentalCycle hP`. -/
theorem exists_lauferSeq_fundamentalCycle_of_pos (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) {z₀ : V → ℤ}
    (hpos : 0 < z₀) (hz₀ : z₀ ≤ P.fundamentalCycle hP) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → V → ℤ),
      seq 0 = z₀ ∧ seq (Fin.last m) = P.fundamentalCycle hP ∧
        ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ) :=
  P.exists_lauferSeq_aux hP _ z₀ hz₀
    (fun hy hant ↦ P.fundamentalCycle_le_of_pos_of_isAntinef hP hconn (lt_of_lt_of_le hpos hy)
      hant) rfl

/-- From any basis sphere `Pi.single v₀ 1` on a preconnected negative-definite plumbing, there
exists a finite Laufer computation sequence ending at `P.fundamentalCycle hP`. -/
theorem exists_lauferSeq_fundamentalCycle_of_single (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) (v₀ : V) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → V → ℤ),
      seq 0 = Pi.single v₀ 1 ∧ seq (Fin.last m) = P.fundamentalCycle hP ∧
        ∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ) :=
  P.exists_lauferSeq_fundamentalCycle_of_pos hP hconn
    ((Pi.single_pos (i := v₀)).mpr zero_lt_one) fun u ↦ by
    by_cases huv : u = v₀
    · subst huv; simpa using P.one_le_fundamentalCycle hP u
    · rw [Pi.single_eq_of_ne huv]; exact P.fundamentalCycle_nonneg hP u

/-- Along any finite chain of Laufer steps,
`P.arithmeticGenus (seq 0) ≤ P.arithmeticGenus (seq (Fin.last m))`. -/
theorem lauferSeq_arithmeticGenus_le (P : PlumbingGraph V) :
    ∀ {m : ℕ} {seq : Fin (m + 1) → V → ℤ},
      (∀ k : Fin m, P.IsLauferStep (seq k.castSucc) (seq k.succ)) →
        P.arithmeticGenus (seq 0) ≤ P.arithmeticGenus (seq (Fin.last m))
  | 0, _, _ => le_rfl
  | m + 1, seq, hstep =>
    (P.lauferSeq_arithmeticGenus_le (m := m) (seq := fun k ↦ seq k.castSucc)
      (fun k ↦ hstep k.castSucc)).trans (hstep (Fin.last m)).arithmeticGenus_le

/-- **Fundamental-cycle genus dominance on `[0, Z_P]`**: on a preconnected negative-definite
plumbing `P`, every `0 < z₀ ≤ P.fundamentalCycle hP` satisfies
`P.arithmeticGenus z₀ ≤ P.arithmeticGenus (P.fundamentalCycle hP)`. -/
theorem arithmeticGenus_le_fundamentalCycle_of_pos (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) {z₀ : V → ℤ}
    (hpos : 0 < z₀) (hz₀ : z₀ ≤ P.fundamentalCycle hP) :
    P.arithmeticGenus z₀ ≤ P.arithmeticGenus (P.fundamentalCycle hP) := by
  obtain ⟨m, seq, h0, hlast, hstep⟩ := P.exists_lauferSeq_fundamentalCycle_of_pos hP hconn hpos hz₀
  have hle := P.lauferSeq_arithmeticGenus_le hstep; rwa [h0, hlast] at hle

/-- **Nonnegativity of `p_a(Z_P)`**: on any nonempty preconnected negative-definite plumbing `P`,
`0 ≤ P.arithmeticGenus (P.fundamentalCycle hP)`. -/
theorem arithmeticGenus_fundamentalCycle_nonneg [Nonempty V] (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) :
    0 ≤ P.arithmeticGenus (P.fundamentalCycle hP) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨m, seq, h0, hlast, hstep⟩ := P.exists_lauferSeq_fundamentalCycle_of_single hP hconn v₀
  have hle := P.lauferSeq_arithmeticGenus_le hstep
  rwa [h0, hlast, P.arithmeticGenus_single] at hle

end LauferAndGenus

/-! ### Part 4: Lattice Submodularity and the Artin–Laufer Rationality Theorem -/

section SubmodularityAndRationality

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Lattice supermodularity of the plumbing intersection form**:
`Q_P(x, x) + Q_P(y, y) ≤ Q_P(x ⊓ y, x ⊓ y) + Q_P(x ⊔ y, x ⊔ y)`. -/
theorem intersectionForm_self_add_le_inf_add_sup (P : PlumbingGraph V) (x y : V → ℤ) :
    P.intersectionForm x x + P.intersectionForm y y ≤
      P.intersectionForm (x ⊓ y) (x ⊓ y) + P.intersectionForm (x ⊔ y) (x ⊔ y) := by
  simp only [P.intersectionForm_self]
  have hdiag : (∑ i : V, P.weight i * x i ^ 2) + ∑ i : V, P.weight i * y i ^ 2 =
      (∑ i : V, P.weight i * (x ⊓ y) i ^ 2) + ∑ i : V, P.weight i * (x ⊔ y) i ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (x i) (y i) with hle | hle
    · rw [inf_of_le_left hle, sup_of_le_right hle]
    · rw [inf_of_le_right hle, sup_of_le_left hle]; ring
  have hadj : (∑ i : V, ∑ j : V, if P.toSimpleGraph.Adj i j then x i * x j else 0) +
        (∑ i : V, ∑ j : V, if P.toSimpleGraph.Adj i j then y i * y j else 0) ≤
      (∑ i : V, ∑ j : V, if P.toSimpleGraph.Adj i j then (x ⊓ y) i * (x ⊓ y) j else 0) +
        (∑ i : V, ∑ j : V, if P.toSimpleGraph.Adj i j then (x ⊔ y) i * (x ⊔ y) j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · simp only [Pi.inf_apply, Pi.sup_apply]
      rcases le_total (x i) (y i) with hi | hi <;> rcases le_total (x j) (y j) with hj | hj
      · rw [inf_of_le_left hi, sup_of_le_right hi, inf_of_le_left hj, sup_of_le_right hj]
      · rw [inf_of_le_left hi, sup_of_le_right hi, inf_of_le_right hj, sup_of_le_left hj]; nlinarith
      · rw [inf_of_le_right hi, sup_of_le_left hi, inf_of_le_left hj, sup_of_le_right hj]; nlinarith
      · rw [inf_of_le_right hi, sup_of_le_left hi, inf_of_le_right hj, sup_of_le_left hj]; linarith
    · exact le_rfl
  linarith

/-- **Lattice submodularity of Némethi's characteristic weight**: for every characteristic
covector `k` and all `x, y : V → ℤ`, `χ_k(x ⊓ y) + χ_k(x ⊔ y) ≤ χ_k(x) + χ_k(y)`. -/
theorem characteristicWeight_inf_add_sup_le (P : PlumbingGraph V) (k : P.characteristicVectors)
    (x y : V → ℤ) :
    P.characteristicWeight k (x ⊓ y) + P.characteristicWeight k (x ⊔ y) ≤
      P.characteristicWeight k x + P.characteristicWeight k y := by
  have hlin : (∑ v : V, k.val v * (x ⊓ y) v) + ∑ v : V, k.val v * (x ⊔ y) v =
      (∑ v : V, k.val v * x v) + ∑ v : V, k.val v * y v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; simp only [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (x v) (y v) with hle | hle
    · rw [inf_of_le_left hle, sup_of_le_right hle]
    · rw [inf_of_le_right hle, sup_of_le_left hle]; ring
  have hquad := P.intersectionForm_self_add_le_inf_add_sup x y
  have h2x := P.two_mul_characteristicWeight k x
  have h2y := P.two_mul_characteristicWeight k y
  have h2inf := P.two_mul_characteristicWeight k (x ⊓ y)
  have h2sup := P.two_mul_characteristicWeight k (x ⊔ y)
  simp only [P.characteristicWeightNumerator_def] at h2x h2y h2inf h2sup; omega

/-- **Lattice supermodularity of Artin's arithmetic genus**:
`p_a(x) + p_a(y) ≤ p_a(x ⊓ y) + p_a(x ⊔ y)`. -/
theorem arithmeticGenus_add_le_inf_add_sup (P : PlumbingGraph V) (x y : V → ℤ) :
    P.arithmeticGenus x + P.arithmeticGenus y ≤
      P.arithmeticGenus (x ⊓ y) + P.arithmeticGenus (x ⊔ y) := by
  have hsub := P.characteristicWeight_inf_add_sup_le
    ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩ x y
  simp only [P.arithmeticGenus_def]; omega

/-- A plumbing graph `P` is a **rational plumbing** (`IsRationalPlumbing`) if `P` is negative
definite and `P.arithmeticGenus z ≤ 0` for every positive effective cycle `0 < z`. -/
def IsRationalPlumbing (P : PlumbingGraph V) : Prop :=
  P.IsNegativeDefinite ∧ ∀ z : V → ℤ, 0 < z → P.arithmeticGenus z ≤ 0

/-- Defining characterization of `IsRationalPlumbing`: negative-definiteness together with
nonpositive arithmetic genus on all positive cycles. -/
@[simp, grind =]
theorem isRationalPlumbing_iff (P : PlumbingGraph V) :
    P.IsRationalPlumbing ↔ P.IsNegativeDefinite ∧ ∀ z : V → ℤ, 0 < z → P.arithmeticGenus z ≤ 0 :=
  Iff.rfl

private lemma arithmeticGenus_nonpos_of_pos_of_fundamentalCycle (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected)
    (hZ : P.arithmeticGenus (P.fundamentalCycle hP) ≤ 0) :
    ∀ (n : ℕ) (z : V → ℤ), 0 < z → (∑ v : V, (z v).toNat) = n → P.arithmeticGenus z ≤ 0 := by
  set Z : V → ℤ := P.fundamentalCycle hP
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz_pos hn
    by_cases hzZ : z ≤ Z
    · exact (P.arithmeticGenus_le_fundamentalCycle_of_pos hP hconn hz_pos hzZ).trans hZ
    · have hex : ∃ u : V, Z u < z u := by by_contra hall; push Not at hall; exact hzZ hall
      obtain ⟨u, hu⟩ := hex
      set a : V → ℤ := z ⊓ Z
      set r : V → ℤ := (z - Z) ⊔ 0
      have hZu : 1 ≤ Z u := P.one_le_fundamentalCycle hP u
      have ha_nn : ∀ v, 0 ≤ a v := fun v ↦ by
        have hzv : 0 ≤ z v := by simpa using hz_pos.le v
        have hZv : 0 ≤ Z v := by simpa using P.fundamentalCycle_nonneg hP v
        simp only [a, Pi.inf_apply]; omega
      have hr_nn : ∀ v, 0 ≤ r v := fun v ↦ by
        simp only [r, Pi.sup_apply, Pi.zero_apply]; exact le_max_right _ _
      have ha_pos : 0 < a := lt_of_le_of_ne (fun v ↦ by simpa using ha_nn v) fun ha0 ↦ by
        have hau : a u = 0 := congrFun ha0.symm u; simp only [a, Pi.inf_apply] at hau; omega
      have hr_pos : 0 < r := lt_of_le_of_ne (fun v ↦ by simpa using hr_nn v) fun hr0 ↦ by
        have hru : r u = 0 := congrFun hr0.symm u
        simp only [r, Pi.sup_apply, Pi.sub_apply, Pi.zero_apply] at hru; omega
      have har_eq : ∀ v : V, a v + r v = z v := fun v ↦ by
        simp only [a, r, Pi.inf_apply, Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]; omega
      have hZr_eq : z ⊔ Z = Z + r := funext fun v ↦ by
        simp only [r, Pi.add_apply, Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]; omega
      have hr_lt : (∑ v : V, (r v).toNat) < n := by
        rw [← hn]
        have hsplit : ∀ v : V, (z v).toNat = (a v).toNat + (r v).toNat := fun v ↦ Int.ofNat_inj.mp
          (by rw [Nat.cast_add, Int.toNat_of_nonneg (by linarith [ha_nn v, hr_nn v, har_eq v]),
            Int.toNat_of_nonneg (ha_nn v), Int.toNat_of_nonneg (hr_nn v), har_eq v])
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hau_pos : 0 < (a u).toNat := by
          have : 1 ≤ ((a u).toNat : ℤ) := by
            rw [Int.toNat_of_nonneg (ha_nn u)]; simp only [a, Pi.inf_apply]; omega
          omega
        have hsum_pos := lt_of_lt_of_le hau_pos
          (Finset.single_le_sum (f := fun v : V ↦ (a v).toNat)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
        omega
      have hpa_r : P.arithmeticGenus r ≤ 0 := ih _ hr_lt r hr_pos rfl
      have hpa_a : P.arithmeticGenus a ≤ P.arithmeticGenus Z :=
        P.arithmeticGenus_le_fundamentalCycle_of_pos hP hconn ha_pos inf_le_right
      have hsuper := P.arithmeticGenus_add_le_inf_add_sup z Z
      change P.arithmeticGenus z + P.arithmeticGenus Z ≤
        P.arithmeticGenus a + P.arithmeticGenus (z ⊔ Z) at hsuper
      have hpol := P.arithmeticGenus_add Z r
      have hpair : P.intersectionForm Z r ≤ 0 := by
        rw [P.intersectionForm_isSymm.eq]
        exact (P.fundamentalCycle_isAntinef hP).intersectionForm_nonpos_of_nonneg
          (fun v ↦ by simpa using hr_nn v)
      rw [hZr_eq, hpol] at hsuper; omega

/-- **Artin–Laufer rationality theorem (inequality form)**: on a nonempty preconnected
negative-definite plumbing `P`,
`P.IsRationalPlumbing ↔ P.arithmeticGenus (P.fundamentalCycle hP) ≤ 0`. -/
theorem isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_nonpos [Nonempty V]
    (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) :
    P.IsRationalPlumbing ↔ P.arithmeticGenus (P.fundamentalCycle hP) ≤ 0 :=
  ⟨fun hrat ↦ hrat.2 _ (P.fundamentalCycle_pos hP),
    fun hle ↦ ⟨hP, fun z hz ↦
      P.arithmeticGenus_nonpos_of_pos_of_fundamentalCycle hP hconn hle _ z hz rfl⟩⟩

/-- **Artin–Laufer rationality theorem (vanishing form)**: on a nonempty preconnected
negative-definite plumbing `P`,
`P.IsRationalPlumbing ↔ P.arithmeticGenus (P.fundamentalCycle hP) = 0`. -/
theorem isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero [Nonempty V]
    (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) :
    P.IsRationalPlumbing ↔ P.arithmeticGenus (P.fundamentalCycle hP) = 0 := by
  rw [P.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_nonpos hP hconn]
  have := P.arithmeticGenus_fundamentalCycle_nonneg hP hconn; omega

/-- Equivalently, on a nonempty preconnected negative-definite plumbing `P`,
`P.IsRationalPlumbing ↔ χ_{K_P}(P.fundamentalCycle hP) = 1`. -/
theorem isRationalPlumbing_iff_characteristicWeight_fundamentalCycle_eq_one [Nonempty V]
    (P : PlumbingGraph V) (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) :
    P.IsRationalPlumbing ↔
      P.characteristicWeight
        ⟨P.canonicalCharacteristic, P.isCharacteristicVector_canonicalCharacteristic⟩
        (P.fundamentalCycle hP) = 1 := by
  rw [P.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero hP hconn,
    P.arithmeticGenus_def]; omega

/-- Telescoping genus formula along `seq k.succ = seq k.castSucc + Pi.single (step k) 1`. -/
theorem arithmeticGenus_seq_sub (P : PlumbingGraph V) :
    ∀ {m : ℕ} (seq : Fin (m + 1) → V → ℤ) (step : Fin m → V),
      (∀ k : Fin m, seq k.succ = seq k.castSucc + Pi.single (step k) 1) →
        P.arithmeticGenus (seq (Fin.last m)) - P.arithmeticGenus (seq 0) =
          ∑ k : Fin m, (P.intersectionForm (seq k.castSucc) (Pi.single (step k) 1) - 1)
  | 0, _, _, _ => by simp
  | m + 1, seq, step, hrec => by
    have ih := P.arithmeticGenus_seq_sub (m := m) (fun k ↦ seq k.castSucc)
      (fun k ↦ step k.castSucc) (fun k ↦ hrec k.castSucc)
    rw [Fin.castSucc_zero] at ih
    have hlast : seq (Fin.last (m + 1)) =
        seq (Fin.last m).castSucc + Pi.single (step (Fin.last m)) 1 := hrec (Fin.last m)
    rw [Fin.sum_univ_castSucc, ← ih, hlast, P.arithmeticGenus_add_single]; ring

/-- **Laufer's stepwise rationality criterion**: along any Laufer sequence from `Pi.single v₀ 1` to
`P.fundamentalCycle hP` on a preconnected negative-definite plumbing `P`, `P.IsRationalPlumbing`
holds if and only if every step has intersection pairing `1`. -/
theorem isRationalPlumbing_iff_lauferSeq_intersectionForm_eq_one (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (hconn : P.toSimpleGraph.Preconnected) (v₀ : V) {m : ℕ}
    {seq : Fin (m + 1) → V → ℤ} {step : Fin m → V} (h0 : seq 0 = Pi.single v₀ 1)
    (hlast : seq (Fin.last m) = P.fundamentalCycle hP)
    (hrec : ∀ k : Fin m, seq k.succ = seq k.castSucc + Pi.single (step k) 1)
    (hpos : ∀ k : Fin m, 0 < P.intersectionForm (seq k.castSucc) (Pi.single (step k) 1)) :
    P.IsRationalPlumbing ↔
      ∀ k : Fin m, P.intersectionForm (seq k.castSucc) (Pi.single (step k) 1) = 1 := by
  let _ : Nonempty V := ⟨v₀⟩
  rw [P.isRationalPlumbing_iff_arithmeticGenus_fundamentalCycle_eq_zero hP hconn]
  have htel := P.arithmeticGenus_seq_sub seq step hrec
  rw [h0, hlast, P.arithmeticGenus_single, sub_zero] at htel; rw [htel]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ P.intersectionForm (seq k.castSucc) (Pi.single (step k) 1) - 1 :=
    fun k _ ↦ by have := hpos k; omega
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h k ↦ by have := h k (Finset.mem_univ k); omega, fun h k _ ↦ by rw [h k, sub_self]⟩

end SubmodularityAndRationality

end PlumbingGraph

end TauCeti
