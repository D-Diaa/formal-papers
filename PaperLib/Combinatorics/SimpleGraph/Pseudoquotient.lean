/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $Q$-Sequences, Leonard Recurrences, and Lewis Pseudoquotients

This module develops dual eigenvalues ($Q$-sequences), the Leonard recurrence for $Q$-polynomial
distance-regular graphs, symmetric sequence extensions, and Lewis's notion of a pseudoquotient on
top of `PaperLib.Combinatorics.SimpleGraph.DistanceRegular`.

## Main declarations

- `PaperLib.SimpleGraph.IsQSequence`, `PaperLib.SimpleGraph.isQSequence_def`,
  `PaperLib.SimpleGraph.IsQSequence.connected`, `PaperLib.SimpleGraph.IsQSequence.diam_eq`,
  `PaperLib.SimpleGraph.IsQSequence.eq_one_of_diam_zero`,
  `PaperLib.SimpleGraph.IsQSequence.isQPolynomial`,
  `PaperLib.SimpleGraph.isQPolynomial_iff_exists_isQSequence`,
  `PaperLib.SimpleGraph.eq_div_card_of_distMatrix`,
  `PaperLib.SimpleGraph.Iso.isQSequence_iff`, `PaperLib.SimpleGraph.Iso.isQPolynomial_iff`
- `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence`,
  `PaperLib.SimpleGraph.satisfiesLeonardRecurrence_def`,
  `PaperLib.SimpleGraph.satisfiesLeonardRecurrence_iff`,
  `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence.ne_zero`,
  `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence.smul`,
  `PaperLib.SimpleGraph.satisfiesLeonardRecurrence_smul_iff`,
  `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence.add_const`,
  `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence.unique_param`
- `PaperLib.SimpleGraph.extendQSequence`, `PaperLib.SimpleGraph.extendQSequence_def`,
  `PaperLib.SimpleGraph.extendQSequence_of_le`, `PaperLib.SimpleGraph.extendQSequence_of_gt`,
  `PaperLib.SimpleGraph.extendQSequence_symm`, `PaperLib.SimpleGraph.extendQSequence_smul`
- `PaperLib.SimpleGraph.IsPseudoquotientWith`, `PaperLib.SimpleGraph.isPseudoquotientWith_def`,
  `PaperLib.SimpleGraph.IsPseudoquotient`, `PaperLib.SimpleGraph.isPseudoquotient_def`,
  `PaperLib.SimpleGraph.isPseudoquotient_iff`,
  `PaperLib.SimpleGraph.Iso.isPseudoquotientWith_iff`,
  `PaperLib.SimpleGraph.Iso.isPseudoquotient_iff`

## References

- D. A. Leonard, *Orthogonal polynomials, duality and association schemes*, *SIAM Journal on
  Mathematical Analysis* **13**(4) (1982), 656–663, doi:10.1137/0513044.
- A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer (1989),
  doi:10.1007/978-3-642-74341-2.
- P. Terwilliger, *The subconstituent algebra of an association scheme, (Part I)*,
  *Journal of Algebraic Combinatorics* **1**(4) (1992), 363–388, doi:10.1023/a:1022494701663.
- H. A. Lewis, *Homotopy in $Q$-polynomial distance-regular graphs*, *Discrete Mathematics*
  **223**(1–3) (2000), 189–206, doi:10.1016/s0012-365x(00)00045-5.

## Tags

simple graph, distance-regular graph, Q-polynomial, Q-sequence, Leonard recurrence,
Lewis pseudoquotient
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. $Q$-Sequences (Dual Eigenvalues of $Q$-Idempotents) -/

section QSequence

variable {V W : Type*}

/-- A sequence `θ : Fin (d + 1) → ℝ` is a **$Q$-sequence** (dual eigenvalues) for a finite simple
graph `G` of diameter `d` if `G` is connected of diameter `d` and admits a $Q$-polynomial ordering
`QPolynomialOrdering G d E Q` of Bose–Mesner idempotents `E` with second eigenmatrix `Q` such that
`E (min 1 d) = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val` (so `E 1` when `0 < d`, and `E 0` when
`d = 0`, forcing `θ 0 = 1`). -/
@[expose] def IsQSequence [Fintype V] (G : SimpleGraph V) (d : ℕ) (θ : Fin (d + 1) → ℝ) : Prop :=
  G.Connected ∧ G.diam = d ∧
    ∃ (E : Fin (d + 1) → Matrix V V ℝ) (Q : Fin (d + 1) → Fin (d + 1) → ℝ),
      QPolynomialOrdering G d E Q ∧
      E ⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ =
        ∑ i : Fin (d + 1), θ i • G.distMatrix i.val

/-- Definitional expansion of `PaperLib.SimpleGraph.IsQSequence`. -/
theorem isQSequence_def [Fintype V] (G : SimpleGraph V) (d : ℕ) (θ : Fin (d + 1) → ℝ) :
    IsQSequence G d θ ↔
      G.Connected ∧ G.diam = d ∧
        ∃ (E : Fin (d + 1) → Matrix V V ℝ) (Q : Fin (d + 1) → Fin (d + 1) → ℝ),
          QPolynomialOrdering G d E Q ∧
          E ⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ =
            ∑ i : Fin (d + 1), θ i • G.distMatrix i.val := Iff.rfl

/-- A graph admitting a $Q$-sequence is connected. -/
theorem IsQSequence.connected [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ : Fin (d + 1) → ℝ}
    (h : IsQSequence G d θ) : G.Connected := h.1

/-- A graph admitting a $Q$-sequence of index `d` has diameter `d`. -/
theorem IsQSequence.diam_eq [Fintype V] {G : SimpleGraph V} {d : ℕ} {θ : Fin (d + 1) → ℝ}
    (h : IsQSequence G d θ) : G.diam = d := h.2.1

/-- If `E = ∑ i, θ i • A_i` and `|V| • E = ∑ i, q i • A_i` in a finite connected graph `G` of
diameter `d`, then `θ i = q i / |V|` for every `i : Fin (d + 1)`. -/
theorem eq_div_card_of_distMatrix [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hconn : G.Connected) (hdiam : G.diam = d)
    {θ : Fin (d + 1) → ℝ} {E : Matrix V V ℝ} {q : Fin (d + 1) → ℝ}
    (hE : E = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val)
    (hq : (Fintype.card V : ℝ) • E = ∑ i : Fin (d + 1), q i • G.distMatrix i.val)
    (i : Fin (d + 1)) :
    θ i = q i / (Fintype.card V : ℝ) := by
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hlin : ∑ j : Fin (d + 1), ((Fintype.card V : ℝ) * θ j - q j) • G.distMatrix j.val = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum, ← hE, hq, sub_self]
  have hmul : (Fintype.card V : ℝ) * θ i = q i :=
    sub_eq_zero.mp ((hconn.distMatrix_linear_eq_zero_iff hdiam _).mp hlin i)
  rw [← hmul, mul_div_cancel_left₀ _ hcard_ne]

/-- At diameter `d = 0`, any $Q$-sequence satisfies `θ 0 = 1`. -/
theorem IsQSequence.eq_one_of_diam_zero [Fintype V] {G : SimpleGraph V} {θ : Fin 1 → ℝ}
    (h : IsQSequence G 0 θ) : θ 0 = 1 := by
  rcases h with ⟨hconn, hdiam, E, Q, ⟨_, _, _, _, hE0, _, _⟩, hE1⟩
  have _ : Nonempty V := hconn.nonempty
  have hediam : G.ediam = 0 := by
    have hcoe := natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn)
    rw [hdiam, Nat.cast_zero] at hcoe; exact hcoe.symm
  have hsub : Subsingleton V := ⟨fun u v ↦ by
    have hle : G.edist u v ≤ 0 := hediam ▸ edist_le_ediam
    exact edist_eq_zero_iff.mp (le_antisymm hle bot_le)⟩
  have hcard1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary V,
    fun x ↦ Subsingleton.elim x _⟩
  have hJ : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) = G.distMatrix 0 := by
    ext u v; rw [Subsingleton.elim u v, Matrix.of_apply, distMatrix_apply_of_edist_eq (by simp)]
  have h0 : E 0 = (1 : ℝ) • G.distMatrix 0 := by
    simpa [hcard1, hJ] using hE0
  have h1 : E 0 = θ 0 • G.distMatrix 0 := by simpa using hE1
  have hlin : ∑ i : Fin 1, (θ i - (1 : ℝ)) • G.distMatrix i.val = 0 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      sub_smul, Fin.val_zero, ← h1, ← h0, sub_self]
  exact sub_eq_zero.mp ((hconn.distMatrix_linear_eq_zero_iff hdiam _).mp hlin 0)

/-- Every graph admitting a $Q$-sequence is $Q$-polynomial. -/
theorem IsQSequence.isQPolynomial [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {θ : Fin (d + 1) → ℝ} (h : IsQSequence G d θ) : G.IsQPolynomial d := by
  rcases h with ⟨hconn, hdiam, E, Q, hord, _⟩
  exact ⟨hconn, hdiam, E, Q, hord⟩

/-- A finite simple graph `G` is $Q$-polynomial of diameter `d` if and only if it admits a
$Q$-sequence `θ : Fin (d + 1) → ℝ`. -/
theorem isQPolynomial_iff_exists_isQSequence [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    G.IsQPolynomial d ↔ ∃ θ : Fin (d + 1) → ℝ, IsQSequence G d θ := by
  refine ⟨fun hQ ↦ ?_, fun ⟨_, h⟩ ↦ h.isQPolynomial⟩
  rcases hQ with ⟨hconn, hdiam, E, Q, hord⟩
  have hExp := hord.2.2.2.2.2.1
  let j₀ : Fin (d + 1) := ⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩
  refine ⟨fun i ↦ Q i j₀ / (Fintype.card V : ℝ), hconn, hdiam, E, Q, hord, ?_⟩
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h1 := congrArg ((Fintype.card V : ℝ)⁻¹ • ·) (hExp j₀)
  rw [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul, Finset.smul_sum] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; rw [smul_smul, div_eq_inv_mul]

private lemma matrix_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Matrix V V ℝ) (u v : V) :
    (∑ i ∈ s, f i) u v = ∑ i ∈ s, f i u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma submatrix_mul_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (M N : Matrix V V ℝ) :
    M.submatrix φ.symm φ.symm * N.submatrix φ.symm φ.symm = (M * N).submatrix φ.symm φ.symm := by
  ext u v; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp φ.symm.toEquiv fun x ↦ M (φ.symm u) x * N x (φ.symm v)

private lemma submatrix_sum_fin {d : ℕ} (f : W → V) (M : Fin (d + 1) → Matrix V V ℝ) :
    (∑ i : Fin (d + 1), M i).submatrix f f = ∑ i : Fin (d + 1), (M i).submatrix f f := by
  ext u v; simp only [Matrix.submatrix_apply, matrix_sum_apply]

private lemma submatrix_distMatrix_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (i : ℕ) : (G.distMatrix i).submatrix φ.symm φ.symm = H.distMatrix i := by
  ext u v; simp only [Matrix.submatrix_apply, distMatrix_apply, φ.symm.edist_eq]

private lemma isQSequence_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {d : ℕ} {θ : Fin (d + 1) → ℝ} (hG : IsQSequence G d θ) :
    IsQSequence H d θ := by
  rcases hG with ⟨hconn, hdiam, E, Q, ⟨hne, htr, horth, hsum, hE0, hExp, hpoly⟩, hE1⟩
  let E' : Fin (d + 1) → Matrix W W ℝ := fun j ↦ (E j).submatrix φ.symm φ.symm
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.symm.toEquiv
  refine ⟨φ.connected_iff.mp hconn, by rw [← φ.diam_eq, hdiam], E', Q,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, hpoly⟩, ?_⟩
  · intro j h0; apply hne j; ext u v
    simpa [E', Matrix.submatrix_apply] using congrFun (congrFun h0 (φ u)) (φ v)
  · intro j; ext u v
    simpa [E', Matrix.transpose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun (htr j) (φ.symm u)) (φ.symm v)
  · intro j k; dsimp only [E']; rw [submatrix_mul_iso φ, horth j k]; split_ifs <;> rfl
  · calc ∑ j, E' j = (∑ j, E j).submatrix φ.symm φ.symm := (submatrix_sum_fin _ _).symm
      _ = (G.distMatrix 0).submatrix φ.symm φ.symm := by rw [hsum]
      _ = H.distMatrix 0 := submatrix_distMatrix_iso φ 0
  · dsimp only [E']; rw [hE0, hcard]; ext u v; simp [Matrix.submatrix_apply]
  · intro j; dsimp only [E']; rw [hcard]
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M.submatrix φ.symm φ.symm) (hExp j)
    rw [submatrix_sum_fin] at h1
    calc (Fintype.card V : ℝ) • (E j).submatrix φ.symm φ.symm
        = ((Fintype.card V : ℝ) • E j).submatrix φ.symm φ.symm := by ext u v; rfl
      _ = ∑ i : Fin (d + 1), (Q i j • G.distMatrix i.val).submatrix φ.symm φ.symm := h1
      _ = ∑ i : Fin (d + 1), Q i j • H.distMatrix i.val := Finset.sum_congr rfl fun i _ ↦ by
          rw [← submatrix_distMatrix_iso φ i.val]; ext u v; rfl
  · dsimp only [E']
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M.submatrix φ.symm φ.symm) hE1
    rw [submatrix_sum_fin] at h1; rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← submatrix_distMatrix_iso φ i.val]; ext u v; rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsQSequence`. -/
theorem Iso.isQSequence_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (d : ℕ) (θ : Fin (d + 1) → ℝ) :
    IsQSequence G d θ ↔ IsQSequence H d θ :=
  ⟨isQSequence_of_iso φ, isQSequence_of_iso φ.symm⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsQPolynomial`. -/
theorem Iso.isQPolynomial_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (d : ℕ) : G.IsQPolynomial d ↔ H.IsQPolynomial d := by
  simp only [isQPolynomial_iff_exists_isQSequence, Iso.isQSequence_iff φ]

end QSequence

/-! ### 2. Leonard Recurrence and Symmetric Sequence Extensions -/

section LeonardRecurrence

/-- A sequence `θ : Fin (D + 1) → ℝ` satisfies the **Leonard recurrence** with parameter `lam` if
`lam ≠ 0` and `θ (i - 2) - θ (i - 1) = lam * (θ (i - 3) - θ i)` for every `3 ≤ i ≤ D`. -/
@[expose] def SatisfiesLeonardRecurrence (D : ℕ) (θ : Fin (D + 1) → ℝ) (lam : ℝ) : Prop :=
  lam ≠ 0 ∧ ∀ (i : ℕ) (h3 : 3 ≤ i) (hi : i ≤ D),
    θ ⟨i - 2, by omega⟩ - θ ⟨i - 1, by omega⟩ =
      lam * (θ ⟨i - 3, by omega⟩ - θ ⟨i, by omega⟩)

/-- Definitional expansion of `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence`. -/
theorem satisfiesLeonardRecurrence_def (D : ℕ) (θ : Fin (D + 1) → ℝ) (lam : ℝ) :
    SatisfiesLeonardRecurrence D θ lam ↔
      lam ≠ 0 ∧ ∀ (i : ℕ) (h3 : 3 ≤ i) (hi : i ≤ D),
        θ ⟨i - 2, by omega⟩ - θ ⟨i - 1, by omega⟩ =
          lam * (θ ⟨i - 3, by omega⟩ - θ ⟨i, by omega⟩) := Iff.rfl

/-- Subtraction-free index characterization of `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence`. -/
theorem satisfiesLeonardRecurrence_iff (D : ℕ) (θ : Fin (D + 1) → ℝ) (lam : ℝ) :
    SatisfiesLeonardRecurrence D θ lam ↔
      lam ≠ 0 ∧ ∀ (k : ℕ) (hk : k + 3 ≤ D),
        θ ⟨k + 1, by omega⟩ - θ ⟨k + 2, by omega⟩ =
          lam * (θ ⟨k, by omega⟩ - θ ⟨k + 3, by omega⟩) := by
  rw [satisfiesLeonardRecurrence_def]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h i h3 hi ↦ ?_⟩
  · have := h (k + 3) (by omega) hk
    simpa [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
      show k + 3 - 3 = k by omega] using this
  · have := h (i - 3) (by omega)
    simpa [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega,
      show i - 3 + 3 = i by omega] using this

/-- The Leonard recurrence parameter `lam` is nonzero. -/
theorem SatisfiesLeonardRecurrence.ne_zero {D : ℕ} {θ : Fin (D + 1) → ℝ} {lam : ℝ}
    (h : SatisfiesLeonardRecurrence D θ lam) : lam ≠ 0 := h.1

/-- Scaling invariance of the Leonard recurrence under scalar multiplication `c • θ`. -/
theorem SatisfiesLeonardRecurrence.smul {D : ℕ} {θ : Fin (D + 1) → ℝ} {lam : ℝ}
    (h : SatisfiesLeonardRecurrence D θ lam) (c : ℝ) :
    SatisfiesLeonardRecurrence D (c • θ) lam :=
  ⟨h.1, fun i h3 hi ↦ by
    have hrec := h.2 i h3 hi
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c * θ ⟨i - 2, by omega⟩ - c * θ ⟨i - 1, by omega⟩
        = c * (θ ⟨i - 2, by omega⟩ - θ ⟨i - 1, by omega⟩) := by ring
      _ = c * (lam * (θ ⟨i - 3, by omega⟩ - θ ⟨i, by omega⟩)) := by rw [hrec]
      _ = lam * (c * θ ⟨i - 3, by omega⟩ - c * θ ⟨i, by omega⟩) := by ring⟩

/-- For `c ≠ 0`, scalar multiplication `c • θ` preserves and reflects the Leonard recurrence. -/
theorem satisfiesLeonardRecurrence_smul_iff {D : ℕ} {θ : Fin (D + 1) → ℝ} {lam c : ℝ}
    (hc : c ≠ 0) :
    SatisfiesLeonardRecurrence D (c • θ) lam ↔ SatisfiesLeonardRecurrence D θ lam :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Shift invariance of the Leonard recurrence under adding a constant `a`. -/
theorem SatisfiesLeonardRecurrence.add_const {D : ℕ} {θ : Fin (D + 1) → ℝ} {lam : ℝ}
    (h : SatisfiesLeonardRecurrence D θ lam) (a : ℝ) :
    SatisfiesLeonardRecurrence D (fun i ↦ θ i + a) lam :=
  ⟨h.1, fun i h3 hi ↦ by have hrec := h.2 i h3 hi; dsimp only; linarith⟩

/-- Uniqueness of the Leonard recurrence parameter `lam` whenever `3 ≤ D` and `θ 0 ≠ θ 3`. -/
theorem SatisfiesLeonardRecurrence.unique_param {D : ℕ} (hD : 3 ≤ D) {θ : Fin (D + 1) → ℝ}
    {lam₁ lam₂ : ℝ} (h₁ : SatisfiesLeonardRecurrence D θ lam₁)
    (h₂ : SatisfiesLeonardRecurrence D θ lam₂)
    (hne : θ ⟨0, by omega⟩ ≠ θ ⟨3, by omega⟩) : lam₁ = lam₂ :=
  mul_right_cancel₀ (sub_ne_zero.mpr hne) ((h₁.2 3 le_rfl hD).symm.trans (h₂.2 3 le_rfl hD))

/-- Symmetric (palindromic) extension of `θ : Fin (d + 1) → ℝ` to length `D + 1` where
`D ∈ {2 * d, 2 * d + 1}`: `θ̃ i = θ i` for `i ≤ d` and `θ̃ i = θ (D - i)` for `d < i ≤ D`. -/
@[expose] def extendQSequence (d D : ℕ) (hD : D = 2 * d ∨ D = 2 * d + 1) (θ : Fin (d + 1) → ℝ) :
    Fin (D + 1) → ℝ :=
  fun i ↦ if h : i.val ≤ d then θ ⟨i.val, by omega⟩ else θ ⟨D - i.val, by omega⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.extendQSequence`. -/
theorem extendQSequence_def (d D : ℕ) (hD : D = 2 * d ∨ D = 2 * d + 1) (θ : Fin (d + 1) → ℝ)
    (i : Fin (D + 1)) :
    extendQSequence d D hD θ i =
      if h : i.val ≤ d then θ ⟨i.val, by omega⟩ else θ ⟨D - i.val, by omega⟩ := rfl

/-- Evaluation of `extendQSequence` on the lower half `i ≤ d`. -/
@[simp] theorem extendQSequence_of_le (d D : ℕ) (hD : D = 2 * d ∨ D = 2 * d + 1)
    (θ : Fin (d + 1) → ℝ) (i : Fin (D + 1)) (hi : i.val ≤ d) :
    extendQSequence d D hD θ i = θ ⟨i.val, by omega⟩ := by
  simp [extendQSequence_def, hi]

/-- Evaluation of `extendQSequence` on the upper half `d < i`. -/
@[simp] theorem extendQSequence_of_gt (d D : ℕ) (hD : D = 2 * d ∨ D = 2 * d + 1)
    (θ : Fin (d + 1) → ℝ) (i : Fin (D + 1)) (hi : d < i.val) :
    extendQSequence d D hD θ i = θ ⟨D - i.val, by omega⟩ := by
  have hnot : ¬ i.val ≤ d := Nat.not_le.mpr hi; simp [extendQSequence_def, hnot]

/-- Palindromic symmetry of `extendQSequence`: `θ̃ (D - i) = θ̃ i` for every `i : Fin (D + 1)`. -/
theorem extendQSequence_symm (d D : ℕ) (hD : D = 2 * d ∨ D = 2 * d + 1)
    (θ : Fin (d + 1) → ℝ) (i : Fin (D + 1)) :
    extendQSequence d D hD θ ⟨D - i.val, by omega⟩ = extendQSequence d D hD θ i := by
  by_cases hi : i.val ≤ d
  · by_cases hmir : D - i.val ≤ d
    · rw [extendQSequence_of_le _ _ _ _ _ hmir, extendQSequence_of_le _ _ _ _ _ hi]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
    · rw [extendQSequence_of_gt _ _ _ _ _ (Nat.lt_of_not_ge hmir),
        extendQSequence_of_le _ _ _ _ _ hi]
      exact congrArg θ (Fin.ext (by dsimp only; omega))
  · have hmir : (⟨D - i.val, by omega⟩ : Fin (D + 1)).val ≤ d := by dsimp only; omega
    rw [extendQSequence_of_le _ _ _ _ _ hmir,
      extendQSequence_of_gt _ _ _ _ _ (Nat.lt_of_not_ge hi)]

/-- `extendQSequence` commutes with scalar multiplication. -/
@[simp] theorem extendQSequence_smul (d D : ℕ) (hD : D = 2 * d ∨ D = 2 * d + 1) (c : ℝ)
    (θ : Fin (d + 1) → ℝ) :
    extendQSequence d D hD (c • θ) = c • extendQSequence d D hD θ := by
  ext i; by_cases hi : i.val ≤ d
  · simp [extendQSequence_of_le, hi]
  · simp [extendQSequence_of_gt, Nat.lt_of_not_ge hi]

end LeonardRecurrence

/-! ### 3. Lewis Pseudoquotients -/

section Pseudoquotient

variable {V W : Type*}

/-- A finite simple graph `G` is a **Lewis pseudoquotient** of diameter `d` with extended diameter
`D` if `3 ≤ d`, `D ∈ {2 * d, 2 * d + 1}`, `G` is a $Q$-polynomial distance-regular graph of
diameter `d`, and every $Q$-sequence `θ` of `G` satisfying the Leonard recurrence with parameter
`lam` extends symmetrically via `extendQSequence d D hD θ` while preserving the recurrence. -/
@[expose] def IsPseudoquotientWith [Fintype V] (G : SimpleGraph V) (d D : ℕ) : Prop :=
  3 ≤ d ∧ (D = 2 * d ∨ D = 2 * d + 1) ∧
    G.IsQPolynomial d ∧
    (∃ (k : ℕ) (arr : IntersectionArray d), G.IsDistanceRegular k d arr) ∧
    ∀ (hD : D = 2 * d ∨ D = 2 * d + 1) (θ : Fin (d + 1) → ℝ) (lam : ℝ),
      IsQSequence G d θ →
      SatisfiesLeonardRecurrence d θ lam →
      SatisfiesLeonardRecurrence D (extendQSequence d D hD θ) lam

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPseudoquotientWith`. -/
theorem isPseudoquotientWith_def [Fintype V] (G : SimpleGraph V) (d D : ℕ) :
    IsPseudoquotientWith G d D ↔
      3 ≤ d ∧ (D = 2 * d ∨ D = 2 * d + 1) ∧
        G.IsQPolynomial d ∧
        (∃ (k : ℕ) (arr : IntersectionArray d), G.IsDistanceRegular k d arr) ∧
        ∀ (hD : D = 2 * d ∨ D = 2 * d + 1) (θ : Fin (d + 1) → ℝ) (lam : ℝ),
          IsQSequence G d θ →
          SatisfiesLeonardRecurrence d θ lam →
          SatisfiesLeonardRecurrence D (extendQSequence d D hD θ) lam := Iff.rfl

/-- A finite simple graph `G` is a **Lewis pseudoquotient** of diameter `d` if it satisfies
`IsPseudoquotientWith G d D` for some `D ∈ {2 * d, 2 * d + 1}`. -/
@[expose] def IsPseudoquotient [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ D, IsPseudoquotientWith G d D

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPseudoquotient`. -/
theorem isPseudoquotient_def [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    IsPseudoquotient G d ↔ ∃ D, IsPseudoquotientWith G d D := Iff.rfl

/-- Diameter lower bound `3 ≤ d` for `IsPseudoquotientWith`. -/
theorem IsPseudoquotientWith.three_le [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) : 3 ≤ d := h.1

/-- Extended diameter dichotomy `D = 2 * d ∨ D = 2 * d + 1` for `IsPseudoquotientWith`. -/
theorem IsPseudoquotientWith.target_diam_eq [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) : D = 2 * d ∨ D = 2 * d + 1 := h.2.1

/-- A pseudoquotient with extended diameter `D` is $Q$-polynomial of diameter `d`. -/
theorem IsPseudoquotientWith.isQPolynomial [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) : G.IsQPolynomial d := h.2.2.1

/-- A pseudoquotient with extended diameter `D` is distance-regular of diameter `d`. -/
theorem IsPseudoquotientWith.exists_isDistanceRegular [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) :
    ∃ (k : ℕ) (arr : IntersectionArray d), G.IsDistanceRegular k d arr := h.2.2.2.1

/-- A pseudoquotient with extended diameter `D` is connected. -/
theorem IsPseudoquotientWith.connected [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) : G.Connected := h.isQPolynomial.1

/-- A pseudoquotient with extended diameter `D` has diameter `d`. -/
theorem IsPseudoquotientWith.diam_eq [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) : G.diam = d := h.isQPolynomial.2.1

/-- Extension of the Leonard recurrence for any $Q$-sequence of a pseudoquotient. -/
theorem IsPseudoquotientWith.extend_leonard [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hθ : IsQSequence G d θ) (hrec : SatisfiesLeonardRecurrence d θ lam) :
    SatisfiesLeonardRecurrence D (extendQSequence d D h.target_diam_eq θ) lam :=
  h.2.2.2.2 h.target_diam_eq θ lam hθ hrec

/-- Every graph satisfying `IsPseudoquotientWith G d D` satisfies `IsPseudoquotient G d`. -/
theorem IsPseudoquotientWith.isPseudoquotient [Fintype V] {G : SimpleGraph V} {d D : ℕ}
    (h : IsPseudoquotientWith G d D) : IsPseudoquotient G d := ⟨D, h⟩

/-- Characterization of `IsPseudoquotient` by the two possible extended diameters `2 * d` and
`2 * d + 1`. -/
theorem isPseudoquotient_iff [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    IsPseudoquotient G d ↔
      IsPseudoquotientWith G d (2 * d) ∨ IsPseudoquotientWith G d (2 * d + 1) := by
  refine ⟨fun ⟨D, h⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨_, h0⟩) (fun h1 ↦ ⟨_, h1⟩)⟩
  rcases h.target_diam_eq with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsPseudoquotientWith`. -/
theorem Iso.isPseudoquotientWith_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (d D : ℕ) :
    IsPseudoquotientWith G d D ↔ IsPseudoquotientWith H d D := by
  simp only [isPseudoquotientWith_def, Iso.isQPolynomial_iff φ, φ.isDistanceRegular_iff,
    Iso.isQSequence_iff φ]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsPseudoquotient`. -/
theorem Iso.isPseudoquotient_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (d : ℕ) : IsPseudoquotient G d ↔ IsPseudoquotient H d := by
  simp only [isPseudoquotient_def, Iso.isPseudoquotientWith_iff φ]

end Pseudoquotient

end PaperLib.SimpleGraph

end
