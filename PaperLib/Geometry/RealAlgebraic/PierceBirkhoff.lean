module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Sign.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import PaperLib.Geometry.RealAlgebraic.MilnorThom
import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.Geometry.RealAlgebraic.SignPatterns
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import TauCeti.Topology.ConnectedComponents

/-!
# Semialgebraic Partitions, Max-Definable Functions, and the Pierce–Birkhoff Conjecture

This module develops foundational real-algebraic infrastructure for ternary sign partitions,
full-dimensional chambers, chamber-count bounds, semialgebraic splines, max-definable functions,
and the canonical formulation of the Pierce–Birkhoff conjecture on $\mathbb{R}^n$ (`Fin n → ℝ`),
proved under standard Lean axioms (`0` `sorry`, `0` megatheorems):

1. **Ternary sign assignments, chambers, and chamber-closure covers**:
   For a finite polynomial family `P : Fin b → MvPolynomial (Fin n) ℝ`, the ternary sign piece
   `RealAlgebraic.signPiece P θ` cuts out `{x | ∀ i, SignType.sign (eval x (P i)) = θ i}`. Each
   sign piece is semialgebraic (`RealAlgebraic.isSemialgebraic_signPiece`), distinct assignments
   give disjoint pieces (`RealAlgebraic.pairwiseDisjoint_signPiece`), and their union covers `ℝⁿ`.
   Full-dimensional pieces `RealAlgebraic.IsChamberPiece P θ` (with
   `semialgebraicDim (signPiece P θ) = n`) coincide with pieces having nonempty interior
   (`RealAlgebraic.isChamberPiece_iff_interior_nonempty`), are open with nowhere-vanishing signs
   when every `P i ≠ 0` (`RealAlgebraic.IsChamberPiece.ne_zero_apply`,
   `RealAlgebraic.IsChamberPiece.isOpen_signPiece`), and their closures cover `ℝⁿ`
   (`RealAlgebraic.biUnion_closure_chamber_eq_univ`), generalizing a chamber-closure theorem for
   arbitrary finite semialgebraic covers (`RealAlgebraic.biUnion_closure_semialgebraicDim_eq_univ`).
2. **Chamber-count bounds**:
   When `∀ i, P i ≠ 0` and `∀ i, (P i).totalDegree ≤ D`, passing to the product `∏ i, P i` and
   applying Milnor–Thom yields the sharp degree-`D ^ n` bound
   `card ≤ 2 * (b * D + 2) ^ n` (`RealAlgebraic.card_chamberPiece_le_two_mul_add_two_pow`) and
   hence `card ≤ 2 * 3 ^ n * b ^ n * D ^ n` (`RealAlgebraic.card_chamberPiece_le_three_pow`) for
   `1 ≤ b, D`, alongside Warren's binomial-sum chamber bound
   (`RealAlgebraic.card_chamberPiece_le_sum_choose`).
3. **Semialgebraic splines, max-definable functions, and the Henriksen–Isbell equivalence**:
   Defines continuous piecewise-polynomial splines `RealAlgebraic.IsSemialgebraicSpline` and the
   degree-tracked variant `RealAlgebraic.IsSemialgebraicSplineOfDeg`, the inductive max-definable
   ring closure `RealAlgebraic.IsMaxDefinable`, and finite max-of-min polynomial representations
   `RealAlgebraic.HasMaxMinPolyRep`. Proves the Henriksen–Isbell lattice representation theorem
   `RealAlgebraic.isMaxDefinable_iff_exists_hasMaxMinPolyRep` via the multiplicative-lattice
   identity `RealAlgebraic.mul_max_zero_eq` and polynomial absolute-value domination on lattice
   expressions, alongside `RealAlgebraic.IsMaxDefinable.isSemialgebraicSpline`.
4. **Canonical Pierce–Birkhoff conjecture (`RealAlgebraic.PierceBirkhoffConjecture`)**:
   Defines `RealAlgebraic.PierceBirkhoffConjectureAt n` and
   `RealAlgebraic.PierceBirkhoffConjecture`, proves the unconditional base case
   `RealAlgebraic.pierceBirkhoffConjectureAt_zero` in dimension `0`, and exhibits concrete
   positive and negative witnesses in dimension `1`.

## Main declarations

- `RealAlgebraic.signPiece`, `RealAlgebraic.signPiece_def`, `RealAlgebraic.mem_signPiece_iff`,
  `RealAlgebraic.isSemialgebraic_signPiece`, `RealAlgebraic.pairwiseDisjoint_signPiece`,
  `RealAlgebraic.iUnion_signPiece_eq_univ`
- `RealAlgebraic.IsChamberPiece`, `RealAlgebraic.isChamberPiece_def`,
  `RealAlgebraic.isChamberPiece_iff`, `RealAlgebraic.isChamberPiece_iff_interior_nonempty`,
  `RealAlgebraic.IsChamberPiece.ne_zero_apply`,
  `RealAlgebraic.isOpen_signPiece_of_forall_ne_zero`,
  `RealAlgebraic.IsChamberPiece.isOpen_signPiece`,
  `RealAlgebraic.biUnion_closure_semialgebraicDim_eq_univ`,
  `RealAlgebraic.biUnion_closure_chamber_eq_univ`
- `RealAlgebraic.card_chamberPiece_le_two_mul_add_two_pow`,
  `RealAlgebraic.card_chamberPiece_le_three_pow`, `RealAlgebraic.card_chamberPiece_le_sum_choose`
- `RealAlgebraic.IsSemialgebraicSpline`, `RealAlgebraic.isSemialgebraicSpline_def`,
  `RealAlgebraic.IsSemialgebraicSplineOfDeg`, `RealAlgebraic.isSemialgebraicSplineOfDeg_def`,
  `RealAlgebraic.IsSemialgebraicSplineOfDeg.isSemialgebraicSpline`,
  `RealAlgebraic.isSemialgebraicSplineOfDeg_eval`
- `RealAlgebraic.IsMaxDefinable`, `RealAlgebraic.HasMaxMinPolyRep`,
  `RealAlgebraic.hasMaxMinPolyRep_def`, `RealAlgebraic.mul_max_zero_eq`,
  `RealAlgebraic.isMaxDefinable_iff_exists_hasMaxMinPolyRep`,
  `RealAlgebraic.HasMaxMinPolyRep.isSemialgebraicSpline`,
  `RealAlgebraic.IsMaxDefinable.isSemialgebraicSpline`
- `RealAlgebraic.PierceBirkhoffConjectureAt`, `RealAlgebraic.pierceBirkhoffConjectureAt_def`,
  `RealAlgebraic.pierceBirkhoffConjectureAt_iff`,
  `RealAlgebraic.pierceBirkhoffConjectureAt_iff_isMaxDefinable`,
  `RealAlgebraic.PierceBirkhoffConjecture`, `RealAlgebraic.pierceBirkhoffConjecture_def`,
  `RealAlgebraic.pierceBirkhoffConjecture_iff`, `RealAlgebraic.pierceBirkhoffConjectureAt_zero`
-/

@[expose] public section

open MvPolynomial Set Topology Filter
open TauCeti (IsSemialgebraic semialgebraicDim isSemialgebraic_setOf_sign_eval)

namespace RealAlgebraic

/-! ### 1. Ternary Sign Assignments, Chambers, and Chamber-Closure Covers -/

section SignChambers

/-- The ternary sign piece of a polynomial family `P : Fin b → MvPolynomial (Fin n) ℝ` determined
by a sign vector `θ : Fin b → SignType`: the set of points `x : Fin n → ℝ` where
`SignType.sign (eval x (P i)) = θ i` for all `i`. -/
def signPiece {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) (θ : Fin b → SignType) :
    Set (Fin n → ℝ) :=
  {x | ∀ i, SignType.sign (eval x (P i)) = θ i}

theorem signPiece_def {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) (θ : Fin b → SignType) :
    signPiece P θ = {x | ∀ i, SignType.sign (eval x (P i)) = θ i} :=
  rfl

@[simp, grind =]
theorem mem_signPiece_iff {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) (θ : Fin b → SignType)
    (x : Fin n → ℝ) :
    x ∈ signPiece P θ ↔ ∀ i, SignType.sign (eval x (P i)) = θ i :=
  Iff.rfl

/-- Every ternary sign piece of a finite polynomial family is semialgebraic. -/
theorem isSemialgebraic_signPiece {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ)
    (θ : Fin b → SignType) : IsSemialgebraic (signPiece P θ) := by
  simpa [signPiece, funext_iff] using isSemialgebraic_setOf_sign_eval P (fun s ↦ s = θ)

/-- Distinct ternary sign assignments yield disjoint sign pieces. -/
theorem disjoint_signPiece_of_ne {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ)
    {θ₁ θ₂ : Fin b → SignType} (hne : θ₁ ≠ θ₂) :
    Disjoint (signPiece P θ₁) (signPiece P θ₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (funext fun i ↦ (hx₁ i).symm.trans (hx₂ i))

/-- The ternary sign pieces of `P` are pairwise disjoint. -/
theorem pairwiseDisjoint_signPiece {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) :
    (Set.univ : Set (Fin b → SignType)).PairwiseDisjoint (signPiece P) :=
  fun _ _ _ _ hne ↦ disjoint_signPiece_of_ne P hne

/-- The ternary sign pieces of `P` cover `Fin n → ℝ`. -/
theorem iUnion_signPiece_eq_univ {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) :
    (⋃ θ : Fin b → SignType, signPiece P θ) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_signPiece_iff, mem_univ, iff_true]
  exact ⟨fun i ↦ SignType.sign (eval x (P i)), fun _ ↦ rfl⟩

/-- A ternary sign assignment `θ` is a full-dimensional *chamber* of `P` if `signPiece P θ` has
top semialgebraic dimension `n`. -/
def IsChamberPiece {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) (θ : Fin b → SignType) : Prop :=
  semialgebraicDim (signPiece P θ) = (n : WithBot ℕ∞)

theorem isChamberPiece_def {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) (θ : Fin b → SignType) :
    IsChamberPiece P θ ↔ semialgebraicDim (signPiece P θ) = (n : WithBot ℕ∞) :=
  Iff.rfl

@[simp, grind =]
theorem isChamberPiece_iff {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) (θ : Fin b → SignType) :
    IsChamberPiece P θ ↔ semialgebraicDim (signPiece P θ) = (n : WithBot ℕ∞) :=
  Iff.rfl

/-- A ternary sign piece is a chamber if and only if its topological interior is nonempty. -/
theorem isChamberPiece_iff_interior_nonempty {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ)
    (θ : Fin b → SignType) :
    IsChamberPiece P θ ↔ (_root_.interior (signPiece P θ)).Nonempty :=
  (isSemialgebraic_signPiece P θ).semialgebraicDim_eq_natCast_iff_interior_nonempty

/-- A real multivariate polynomial vanishing on a nonempty open subset of `Fin n → ℝ` is zero. -/
theorem mvPolynomial_eq_zero_of_eval_eqOn_open :
    ∀ {n : ℕ} {U : Set (Fin n → ℝ)} (_ : IsOpen U) (_ : U.Nonempty)
      {p : MvPolynomial (Fin n) ℝ}, (∀ x ∈ U, eval x p = 0) → p = 0
  | 0, _, _, ⟨x₀, hx₀⟩, p, hp => by
    have hp0 : eval x₀ p = 0 := hp x₀ hx₀
    have hcoeff : p.coeff 0 = 0 := by
      have h0 : p = C (p.coeff 0) :=
        ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply p).symm
      rw [h0, eval_C] at hp0
      exact hp0
    have he : MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0) p = 0 := by
      rw [MvPolynomial.isEmptyAlgEquiv_apply]
      exact hcoeff
    exact (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective (he.trans (map_zero _).symm)
  | n + 1, U, hU, ⟨x₀, hx₀⟩, p, hp => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p
    have hcoeff : ∀ k : ℕ, q.coeff k = 0 := fun k ↦ by
      refine mvPolynomial_eq_zero_of_eval_eqOn_open Metric.isOpen_ball
        ⟨Fin.tail x₀, Metric.mem_ball_self hr⟩ fun y hy ↦ ?_
      let qy : Polynomial ℝ := q.map (eval y)
      have hroots : ∀ t ∈ Set.Ioo (x₀ 0 - r) (x₀ 0 + r), qy.IsRoot t := fun t ht ↦ by
        have hmem : Fin.cons t y ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball, dist_pi_lt_iff hr]
          intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa [Real.dist_eq, abs_lt] using ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · exact (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy) j
        have hev := hp (Fin.cons t y) (hball hmem)
        simpa [Polynomial.IsRoot, qy, q, MvPolynomial.eval_eq_eval_mv_eval'] using hev
      have hinf : (Set.Ioo (x₀ 0 - r) (x₀ 0 + r)).Infinite := Set.Ioo_infinite (by linarith)
      have hqy0 : qy = 0 := Polynomial.eq_zero_of_infinite_isRoot qy
        (hinf.mono fun t ht ↦ hroots t ht)
      have hck := congrArg (fun f : Polynomial ℝ ↦ f.coeff k) hqy0
      simpa [qy, Polynomial.coeff_map] using hck
    have hq0 : q = 0 := by ext k; simp [hcoeff k]
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (hq0.trans (map_zero _).symm)

/-- The zero locus of a nonzero polynomial in `Fin n → ℝ` has empty interior. -/
theorem interior_eval_eq_zero_eq_empty {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    _root_.interior {x : Fin n → ℝ | eval x p = 0} = ∅ := by
  by_contra hne
  exact hp (mvPolynomial_eq_zero_of_eval_eqOn_open isOpen_interior
    (Set.nonempty_iff_ne_empty.2 hne) fun x hx ↦ interior_subset hx)

/-- If every `P i` is nonzero, every chamber assignment `θ` takes only nonzero signs `±1`. -/
theorem IsChamberPiece.ne_zero_apply {b n : ℕ} {P : Fin b → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, P i ≠ 0) {θ : Fin b → SignType} (hθ : IsChamberPiece P θ) (i : Fin b) :
    θ i ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := (isChamberPiece_iff_interior_nonempty P θ).1 hθ
  have hsub : _root_.interior (signPiece P θ) ⊆ {y : Fin n → ℝ | eval y (P i) = 0} := fun y hy ↦ by
    have hyi : SignType.sign (eval y (P i)) = 0 := (interior_subset hy i).trans h0
    exact sign_eq_zero_iff.1 hyi
  have hx0 : x ∈ _root_.interior {y : Fin n → ℝ | eval y (P i) = 0} :=
    interior_maximal hsub isOpen_interior hx
  rw [interior_eval_eq_zero_eq_empty (hP i)] at hx0
  exact hx0

/-- A sign piece whose sign assignment `θ` is everywhere nonzero is open in `Fin n → ℝ`. -/
theorem isOpen_signPiece_of_forall_ne_zero {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ)
    {θ : Fin b → SignType} (hθ : ∀ i, θ i ≠ 0) : IsOpen (signPiece P θ) := by
  have heq : signPiece P θ = ⋂ i : Fin b, {x : Fin n → ℝ | SignType.sign (eval x (P i)) = θ i} := by
    ext x; simp [signPiece]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases h : θ i with
  | zero => exact (hθ i h).elim
  | neg =>
    simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using
      isOpen_lt (continuous_eval (P i)) continuous_const
  | pos =>
    simpa only [SignType.pos_eq_one, sign_eq_one_iff] using
      isOpen_lt continuous_const (continuous_eval (P i))

/-- Every chamber of a family of nonzero polynomials is open. -/
theorem IsChamberPiece.isOpen_signPiece {b n : ℕ} {P : Fin b → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, P i ≠ 0) {θ : Fin b → SignType} (hθ : IsChamberPiece P θ) :
    IsOpen (signPiece P θ) :=
  isOpen_signPiece_of_forall_ne_zero P (hθ.ne_zero_apply hP)

/-- **Chamber-closure cover for arbitrary finite semialgebraic partitions**: for any finite family
of semialgebraic sets covering `Fin n → ℝ`, the closures of the full-dimensional pieces (those
with `semialgebraicDim (S i) = n`) already cover `Fin n → ℝ`. -/
theorem biUnion_closure_semialgebraicDim_eq_univ {n : ℕ} {ι : Type*} [Finite ι]
    {S : ι → Set (Fin n → ℝ)} (hsemi : ∀ i, IsSemialgebraic (S i))
    (hcover : (⋃ i, S i) = Set.univ) :
    (⋃ i ∈ {i : ι | semialgebraicDim (S i) = (n : WithBot ℕ∞)}, _root_.closure (S i)) =
      Set.univ := by
  let B : Set ι := {i | semialgebraicDim (S i) ≠ (n : WithBot ℕ∞)}
  let C : Set ι := {i | semialgebraicDim (S i) = (n : WithBot ℕ∞)}
  let K : Set (Fin n → ℝ) := ⋃ i ∈ B, _root_.closure (S i)
  let U : Set (Fin n → ℝ) := ⋃ i ∈ C, _root_.closure (S i)
  have hBfin : B.Finite := Set.toFinite B
  have hCfin : C.Finite := Set.toFinite C
  have hnd : ∀ i ∈ B, IsNowhereDense (S i) := fun i hi ↦ by
    refine (hsemi i).isNowhereDense_iff.2 ?_
    by_contra hne
    exact hi ((hsemi i).semialgebraicDim_eq_natCast_iff_interior_nonempty.2
      (Set.nonempty_iff_ne_empty.2 hne))
  have hKnd : IsNowhereDense (⋃ i ∈ B, S i) := by
    have := hBfin.to_subtype
    rw [Set.biUnion_eq_iUnion]
    exact IsNowhereDense.iUnion fun i ↦ hnd i.1 i.2
  have hKcl : _root_.closure (⋃ i ∈ B, S i) = K := hBfin.closure_biUnion S
  have hKint : _root_.interior K = ∅ := by
    rw [← hKcl]
    exact hKnd
  have hKcompl_dense : Dense Kᶜ := interior_eq_empty_iff_dense_compl.1 hKint
  have hsub : Kᶜ ⊆ U := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
    by_cases hiB : i ∈ B
    · exact (hx (Set.mem_iUnion₂.2 ⟨i, hiB, subset_closure hi⟩)).elim
    · have hiC : i ∈ C := by simpa [B, C] using hiB
      exact Set.mem_iUnion₂.2 ⟨i, hiC, subset_closure hi⟩
  have hUclosed : IsClosed U := hCfin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  refine Set.eq_univ_of_forall fun x ↦ ?_
  change x ∈ U
  rw [← hUclosed.closure_eq]
  exact closure_mono hsub (hKcompl_dense x)

/-- **Chamber-closure cover for ternary sign partitions**: for any polynomial family
`P : Fin b → MvPolynomial (Fin n) ℝ`, the closures of its chambers cover `Fin n → ℝ`. -/
theorem biUnion_closure_chamber_eq_univ {b n : ℕ} (P : Fin b → MvPolynomial (Fin n) ℝ) :
    (⋃ θ ∈ {θ : Fin b → SignType | IsChamberPiece P θ}, _root_.closure (signPiece P θ)) =
      Set.univ :=
  biUnion_closure_semialgebraicDim_eq_univ (isSemialgebraic_signPiece P)
    (iUnion_signPiece_eq_univ P)

end SignChambers

/-! ### 2. Chamber-Count Bounds via Milnor–Thom and Warren -/

section ChamberCounts

private lemma sign_eval_eq_of_mem_connectedComponentIn {n : ℕ} {U : Set (Fin n → ℝ)}
    {p : MvPolynomial (Fin n) ℝ} (hU : ∀ x ∈ U, eval x p ≠ 0) {x y : Fin n → ℝ}
    (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x) :
    SignType.sign (eval y p) = SignType.sign (eval x p) := by
  have hpre : IsPreconnected (connectedComponentIn U x) := isPreconnected_connectedComponentIn
  have hx_cc : x ∈ connectedComponentIn U x := mem_connectedComponentIn hx
  have hcont : ContinuousOn (fun z : Fin n → ℝ ↦ eval z p) (connectedComponentIn U x) :=
    (continuous_eval p).continuousOn
  have hne : ∀ z ∈ connectedComponentIn U x, eval z p ≠ 0 := fun z hz ↦
    hU z (connectedComponentIn_subset U x hz)
  rcases lt_or_gt_of_ne (hU x hx) with hxneg | hxpos
  · have hyneg : eval y p < 0 := by
      by_contra hnot
      have hypos : 0 < eval y p :=
        lt_of_le_of_ne (not_lt.1 hnot) (hne y hy).symm
      obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hx_cc hy hcont ⟨hxneg.le, hypos.le⟩
      exact hne z hz hz0
    simp [sign_neg hxneg, sign_neg hyneg]
  · have hypos : 0 < eval y p := by
      by_contra hnot
      have hyneg : eval y p < 0 :=
        lt_of_le_of_ne (not_lt.1 hnot) (hne y hy)
      obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hy hx_cc hcont ⟨hyneg.le, hxpos.le⟩
      exact hne z hz hz0
    simp [sign_pos hxpos, sign_pos hypos]

/-- **Sharp Milnor–Thom chamber-count bound**: for any nonzero polynomials
`P : Fin b → MvPolynomial (Fin n) ℝ` of total degree at most `D`, the number of full-dimensional
chambers is at most `2 * (b * D + 2) ^ n`. -/
theorem card_chamberPiece_le_two_mul_add_two_pow {b n D : ℕ}
    (P : Fin b → MvPolynomial (Fin n) ℝ) (hP : ∀ i, P i ≠ 0)
    (hdeg : ∀ i, (P i).totalDegree ≤ D) :
    (@Finset.filter (Fin b → SignType) (IsChamberPiece P) (Classical.decPred _)
      Finset.univ).card ≤ 2 * (b * D + 2) ^ n := by
  classical
  let Q : MvPolynomial (Fin n) ℝ := ∏ i : Fin b, P i
  have hQ_deg : Q.totalDegree ≤ b * D := by
    calc Q.totalDegree
        ≤ ∑ i : Fin b, (P i).totalDegree := MvPolynomial.totalDegree_finsetProd Finset.univ P
      _ ≤ ∑ _i : Fin b, D := Finset.sum_le_sum fun i _ ↦ hdeg i
      _ = b * D := by simp
  let U : Set (Fin n → ℝ) := {x | eval x Q ≠ 0}
  have hU_eq : ∀ x, x ∈ U ↔ ∀ i, eval x (P i) ≠ 0 := fun x ↦ by
    simp [U, Q, map_prod, Finset.prod_ne_zero_iff]
  let chambers := @Finset.filter (Fin b → SignType) (IsChamberPiece P) (Classical.decPred _)
    Finset.univ
  have hne_ch : ∀ θ : chambers, ∃ x : Fin n → ℝ, x ∈ signPiece P θ.1 := fun θ ↦ by
    obtain ⟨x, hx⟩ := (isChamberPiece_iff_interior_nonempty P θ.1).1
      (Finset.mem_filter.mp θ.2).2
    exact ⟨x, interior_subset hx⟩
  choose w hw using hne_ch
  have hwU : ∀ θ : chambers, w θ ∈ U := fun θ ↦ (hU_eq (w θ)).2 fun i ↦ by
    have hθ_ne : θ.1 i ≠ 0 := ((Finset.mem_filter.mp θ.2).2).ne_zero_apply hP i
    intro h0
    have hs := hw θ i
    rw [h0, sign_zero] at hs
    exact hθ_ne hs.symm
  let φ : chambers → ConnectedComponents U := fun θ ↦
    ConnectedComponents.mk ⟨w θ, hwU θ⟩
  have hφ_inj : Function.Injective φ := fun θ₁ θ₂ hEq ↦ by
    have hcc : connectedComponentIn U (w θ₁) = connectedComponentIn U (w θ₂) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hwU θ₁) (hwU θ₂)).mp hEq
    apply Subtype.ext
    funext i
    have hmem : w θ₂ ∈ connectedComponentIn U (w θ₁) := hcc ▸ mem_connectedComponentIn (hwU θ₂)
    have hs := sign_eval_eq_of_mem_connectedComponentIn (fun x hx ↦ (hU_eq x).1 hx i)
      (hwU θ₁) hmem
    exact (hw θ₁ i).symm.trans (hs.symm.trans (hw θ₂ i))
  have _ : Finite (ConnectedComponents U) :=
    (PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le Q hQ_deg).1
  have hcard : chambers.card ≤ Nat.card (ConnectedComponents U) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_le_card_of_injective φ hφ_inj
  exact hcard.trans (PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le Q hQ_deg).2

/-- **Polynomial `O((b · D)^n)` chamber-count bound**: for `1 ≤ b`, `1 ≤ D`, and nonzero
polynomials `P : Fin b → MvPolynomial (Fin n) ℝ` of total degree at most `D`, the number of
chambers is at most `2 * 3 ^ n * b ^ n * D ^ n`. -/
theorem card_chamberPiece_le_three_pow {b n D : ℕ} (hb : 1 ≤ b) (hD : 1 ≤ D)
    (P : Fin b → MvPolynomial (Fin n) ℝ) (hP : ∀ i, P i ≠ 0)
    (hdeg : ∀ i, (P i).totalDegree ≤ D) :
    (@Finset.filter (Fin b → SignType) (IsChamberPiece P) (Classical.decPred _)
      Finset.univ).card ≤ 2 * 3 ^ n * b ^ n * D ^ n := by
  classical
  have h1 : b * D + 2 ≤ 3 * b * D := by nlinarith
  calc (@Finset.filter (Fin b → SignType) (IsChamberPiece P) (Classical.decPred _)
          Finset.univ).card
      ≤ 2 * (b * D + 2) ^ n := card_chamberPiece_le_two_mul_add_two_pow P hP hdeg
    _ ≤ 2 * (3 * b * D) ^ n := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 n)
    _ = 2 * 3 ^ n * b ^ n * D ^ n := by simp only [mul_pow]; ring

/-- **Warren binomial-sum chamber-count bound**: for `1 ≤ D` and nonzero polynomials
`P : Fin b → MvPolynomial (Fin n) ℝ` of total degree at most `D`, the number of chambers is at
most `∑ j ∈ Finset.range (n + 1), b.choose j * D ^ (n + j)`. -/
theorem card_chamberPiece_le_sum_choose {b n D : ℕ} (hD : 1 ≤ D)
    (P : Fin b → MvPolynomial (Fin n) ℝ) (hP : ∀ i, P i ≠ 0)
    (hdeg : ∀ i, (P i).totalDegree ≤ D) :
    (@Finset.filter (Fin b → SignType) (IsChamberPiece P) (Classical.decPred _)
      Finset.univ).card ≤ ∑ j ∈ Finset.range (n + 1), b.choose j * D ^ (n + j) := by
  classical
  let chambers := @Finset.filter (Fin b → SignType) (IsChamberPiece P) (Classical.decPred _)
    Finset.univ
  have hne_ch : ∀ θ : chambers, ∃ x : Fin n → ℝ, x ∈ signPiece P θ.1 := fun θ ↦ by
    obtain ⟨x, hx⟩ := (isChamberPiece_iff_interior_nonempty P θ.1).1
      (Finset.mem_filter.mp θ.2).2
    exact ⟨x, interior_subset hx⟩
  choose w hw using hne_ch
  have hw_ne : ∀ (θ : chambers) (i : Fin b), eval (w θ) (P i) ≠ 0 := fun θ i h0 ↦ by
    have hθ_ne : θ.1 i ≠ 0 := ((Finset.mem_filter.mp θ.2).2).ne_zero_apply hP i
    have hs := hw θ i
    rw [h0, sign_zero] at hs
    exact hθ_ne hs.symm
  let φ : chambers → PaperLib.MvPolynomial.strictSignPatterns P := fun θ ↦
    ⟨PaperLib.MvPolynomial.strictSignVector P (w θ), ⟨w θ, hw_ne θ, rfl⟩⟩
  have hφ_inj : Function.Injective φ := fun θ₁ θ₂ hEq ↦ by
    have hvec : PaperLib.MvPolynomial.strictSignVector P (w θ₁) =
        PaperLib.MvPolynomial.strictSignVector P (w θ₂) :=
      congrArg Subtype.val hEq
    apply Subtype.ext
    funext i
    have hi := congrFun hvec i
    simp only [PaperLib.MvPolynomial.strictSignVector_apply] at hi
    rcases lt_or_gt_of_ne (hw_ne θ₁ i) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hw_ne θ₂ i) with h2 | h2
    · rw [← hw θ₁ i, ← hw θ₂ i, sign_neg h1, sign_neg h2]
    · simp [not_lt.mpr h1.le, h2] at hi
    · simp [h1, not_lt.mpr h2.le] at hi
    · rw [← hw θ₁ i, ← hw θ₂ i, sign_pos h1, sign_pos h2]
  have _ : Finite (PaperLib.MvPolynomial.strictSignPatterns P) :=
    (PaperLib.MvPolynomial.strictSignPatterns_finite P).to_subtype
  have hcard : chambers.card ≤ Nat.card (PaperLib.MvPolynomial.strictSignPatterns P) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_le_card_of_injective φ hφ_inj
  exact hcard.trans (PaperLib.MvPolynomial.card_strictSignPatterns_le_sum_choose hD P hdeg)

end ChamberCounts

/-! ### 3. Semialgebraic Splines, Max-Definable Functions, and Henriksen–Isbell Equivalence -/

section SplinesAndMaxDefinable

/-- A function `f : (Fin n → ℝ) → ℝ` is a *semialgebraic spline* (piecewise polynomial function)
if it is continuous and there exist finitely many nonconstant polynomials
`P : Fin b → MvPolynomial (Fin n) ℝ` and polynomial pieces `g : (Fin b → SignType) → MvPolynomial
(Fin n) ℝ` such that `f` agrees with `eval · (g θ)` on each ternary sign piece `signPiece P θ`. -/
def IsSemialgebraicSpline {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (b : ℕ) (P : Fin b → MvPolynomial (Fin n) ℝ)
    (g : (Fin b → SignType) → MvPolynomial (Fin n) ℝ),
      (∀ i, 1 ≤ (P i).totalDegree) ∧ ∀ θ, ∀ x ∈ signPiece P θ, f x = eval x (g θ)

theorem isSemialgebraicSpline_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsSemialgebraicSpline f ↔
      Continuous f ∧ ∃ (b : ℕ) (P : Fin b → MvPolynomial (Fin n) ℝ)
        (g : (Fin b → SignType) → MvPolynomial (Fin n) ℝ),
          (∀ i, 1 ≤ (P i).totalDegree) ∧ ∀ θ, ∀ x ∈ signPiece P θ, f x = eval x (g θ) :=
  Iff.rfl

/-- Degree-tracked semialgebraic splines: partitioning polynomials have degree in `[1, d']` (so
`d' = 1` captures hyperplane splines) and nonempty sign pieces have polynomial pieces of degree
at most `d`. -/
def IsSemialgebraicSplineOfDeg {n : ℕ} (d' d : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (b : ℕ) (P : Fin b → MvPolynomial (Fin n) ℝ)
    (g : (Fin b → SignType) → MvPolynomial (Fin n) ℝ),
      (∀ i, 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d') ∧
      (∀ θ, (signPiece P θ).Nonempty → (g θ).totalDegree ≤ d) ∧
      ∀ θ, ∀ x ∈ signPiece P θ, f x = eval x (g θ)

theorem isSemialgebraicSplineOfDeg_def {n : ℕ} (d' d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    IsSemialgebraicSplineOfDeg d' d f ↔
      Continuous f ∧ ∃ (b : ℕ) (P : Fin b → MvPolynomial (Fin n) ℝ)
        (g : (Fin b → SignType) → MvPolynomial (Fin n) ℝ),
          (∀ i, 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d') ∧
          (∀ θ, (signPiece P θ).Nonempty → (g θ).totalDegree ≤ d) ∧
          ∀ θ, ∀ x ∈ signPiece P θ, f x = eval x (g θ) :=
  Iff.rfl

/-- Every degree-tracked semialgebraic spline is a semialgebraic spline. -/
theorem IsSemialgebraicSplineOfDeg.isSemialgebraicSpline {n d' d : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsSemialgebraicSplineOfDeg d' d f) :
    IsSemialgebraicSpline f :=
  let ⟨hc, b, P, g, hP, _, hfg⟩ := hf
  ⟨hc, b, P, g, fun i ↦ (hP i).1, hfg⟩

/-- Every multivariate polynomial evaluation is a degree-tracked hyperplane spline (`d' = 1`). -/
theorem isSemialgebraicSplineOfDeg_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicSplineOfDeg 1 p.totalDegree (fun x ↦ eval x p) :=
  ⟨continuous_eval p, 0, Fin.elim0, fun _ ↦ p, fun i ↦ i.elim0, fun _ _ ↦ le_rfl,
    fun _ _ _ ↦ rfl⟩

/-- Every multivariate polynomial evaluation is a semialgebraic spline. -/
theorem isSemialgebraicSpline_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicSpline (fun x ↦ eval x p) :=
  (isSemialgebraicSplineOfDeg_eval p).isSemialgebraicSpline

/-- Discontinuous functions are not semialgebraic splines. -/
theorem not_isSemialgebraicSpline_of_not_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ¬ Continuous f) : ¬ IsSemialgebraicSpline f :=
  fun h ↦ hf h.1

/-- Inductive class of *max-definable* functions `(Fin n → ℝ) → ℝ`, generated from coordinates and
constants under pointwise addition, multiplication, scalar multiplication, and binary `max`. -/
inductive IsMaxDefinable {n : ℕ} : ((Fin n → ℝ) → ℝ) → Prop where
  | coord (i : Fin n) : IsMaxDefinable (fun x ↦ x i)
  | const (c : ℝ) : IsMaxDefinable (fun _ ↦ c)
  | add {f g} : IsMaxDefinable f → IsMaxDefinable g → IsMaxDefinable (f + g)
  | mul {f g} : IsMaxDefinable f → IsMaxDefinable g → IsMaxDefinable (f * g)
  | smul (c : ℝ) {f} : IsMaxDefinable f → IsMaxDefinable (c • f)
  | max {f g} : IsMaxDefinable f → IsMaxDefinable g → IsMaxDefinable (fun x ↦ max (f x) (g x))

/-- Max-definable functions are closed under pointwise negation. -/
theorem IsMaxDefinable.neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsMaxDefinable f) :
    IsMaxDefinable (-f) := by
  simpa [neg_one_smul] using IsMaxDefinable.smul (-1 : ℝ) hf

/-- Max-definable functions are closed under pointwise subtraction. -/
theorem IsMaxDefinable.sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsMaxDefinable f)
    (hg : IsMaxDefinable g) : IsMaxDefinable (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Max-definable functions are closed under pointwise binary `min`. -/
theorem IsMaxDefinable.min {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsMaxDefinable f)
    (hg : IsMaxDefinable g) : IsMaxDefinable (fun x ↦ Min.min (f x) (g x)) := by
  have hmin : (fun x ↦ Min.min (f x) (g x)) = -fun x ↦ Max.max ((-f) x) ((-g) x) := by
    ext x
    change Min.min (f x) (g x) = -Max.max (-f x) (-g x)
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [hmin]
  exact (hf.neg.max hg.neg).neg

/-- Every multivariate polynomial evaluation function is max-definable. -/
theorem IsMaxDefinable.eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsMaxDefinable (fun x ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using IsMaxDefinable.const a
  | add p q hp hq =>
    have hadd : (fun x ↦ MvPolynomial.eval x (p + q)) =
        (fun x ↦ MvPolynomial.eval x p) + fun x ↦ MvPolynomial.eval x q := by
      ext x; simp [map_add]
    rw [hadd]
    exact hp.add hq
  | mul_X p i hp =>
    have hmul : (fun x ↦ MvPolynomial.eval x (p * X i)) =
        (fun x ↦ MvPolynomial.eval x p) * fun x ↦ x i := by
      ext x; simp [map_mul, eval_X]
    rw [hmul]
    exact hp.mul (IsMaxDefinable.coord i)

/-- Every max-definable function `(Fin n → ℝ) → ℝ` is continuous. -/
theorem IsMaxDefinable.continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsMaxDefinable f) :
    Continuous f := by
  induction hf with
  | coord i => exact continuous_apply i
  | const c => exact continuous_const
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | smul c _ ih => exact continuous_const.smul ih
  | max _ _ ih₁ ih₂ => exact ih₁.max ih₂

/-- A function `f : (Fin n → ℝ) → ℝ` has a `(p, p')`-max-min polynomial representation if
`1 ≤ p`, `1 ≤ p'`, and `f(x) = max_{i : Fin p} min_{j : Fin p'} eval x (F i j)` for a matrix of
polynomials `F : Fin p → Fin p' → MvPolynomial (Fin n) ℝ`. -/
def HasMaxMinPolyRep {n : ℕ} (p p' : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (hp : 1 ≤ p) (hp' : 1 ≤ p') (F : Fin p → Fin p' → MvPolynomial (Fin n) ℝ),
    ∀ x : Fin n → ℝ,
      f x = Finset.univ.sup' (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp)
        (fun i ↦ Finset.univ.inf'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp')
          (fun j ↦ eval x (F i j)))

theorem hasMaxMinPolyRep_def {n : ℕ} (p p' : ℕ) (f : (Fin n → ℝ) → ℝ) :
    HasMaxMinPolyRep p p' f ↔
      ∃ (hp : 1 ≤ p) (hp' : 1 ≤ p') (F : Fin p → Fin p' → MvPolynomial (Fin n) ℝ),
        ∀ x : Fin n → ℝ,
          f x = Finset.univ.sup'
            (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp)
            (fun i ↦ Finset.univ.inf'
              (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp')
              (fun j ↦ eval x (F i j))) :=
  Iff.rfl

/-- Elementary real algebraic-lattice identity pushing multiplication past `max(·, 0)`:
`x * max y 0 = max (min (x * y) (x ^ 2 * y + y)) (min 0 (-x ^ 2 * y - y))`. -/
theorem mul_max_zero_eq (x y : ℝ) :
    x * max y 0 = max (min (x * y) (x ^ 2 * y + y)) (min 0 (-x ^ 2 * y - y)) := by
  have hx1 : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
  have hx2 : -(x ^ 2 + 1) ≤ x := by nlinarith [sq_nonneg (x + 1)]
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ x ^ 2 * y + y := by nlinarith
    have h2 : -x ^ 2 * y - y ≤ 0 := by nlinarith [sq_nonneg x]
    have h3 : -x ^ 2 * y - y ≤ x * y := by nlinarith
    rw [max_eq_left hy, min_eq_left h1, min_eq_right h2, max_eq_left h3]
  · have h1 : x ^ 2 * y + y ≤ x * y := by nlinarith
    have h2 : 0 ≤ -x ^ 2 * y - y := by nlinarith [sq_nonneg x]
    have h3 : x ^ 2 * y + y ≤ 0 := by nlinarith [sq_nonneg x]
    rw [max_eq_right hy, mul_zero, min_eq_right h1, min_eq_left h2, max_eq_right h3]

private lemma mul_max_zero_eq_of_abs_le {x y M : ℝ} (hM : |x| ≤ M) :
    x * max y 0 = max (min (x * y) (M * y)) (min 0 (-M * y)) := by
  have ⟨hx1, hx2⟩ := abs_le.1 hM
  have hM0 : 0 ≤ M := (abs_nonneg x).trans hM
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ M * y := mul_le_mul_of_nonneg_right hx2 hy
    have h2 : -M * y ≤ 0 := by nlinarith
    have h3 : -M * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rw [max_eq_left hy, min_eq_left h1, min_eq_right h2, max_eq_left h3]
  · have h1 : M * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    have h2 : 0 ≤ -M * y := by nlinarith
    have h3 : M * y ≤ 0 := by nlinarith
    rw [max_eq_right hy, mul_zero, min_eq_right h1, min_eq_left h2, max_eq_right h3]

/-- Lattice-polynomial expressions built from `MvPolynomial (Fin n) ℝ` using only `+`, `-`, and
`max` (no multiplication). -/
private inductive LatticeExpr (n : ℕ) where
  | poly (p : MvPolynomial (Fin n) ℝ)
  | add (e₁ e₂ : LatticeExpr n)
  | neg (e : LatticeExpr n)
  | max (e₁ e₂ : LatticeExpr n)

private def LatticeExpr.eval {n : ℕ} : LatticeExpr n → (Fin n → ℝ) → ℝ
  | .poly p => fun x ↦ MvPolynomial.eval x p
  | .add e₁ e₂ => fun x ↦ e₁.eval x + e₂.eval x
  | .neg e => fun x ↦ -e.eval x
  | .max e₁ e₂ => fun x ↦ Max.max (e₁.eval x) (e₂.eval x)

private def LatticeExpr.maxCount {n : ℕ} : LatticeExpr n → ℕ
  | .poly _ => 0
  | .add e₁ e₂ => e₁.maxCount + e₂.maxCount
  | .neg e => e.maxCount
  | .max e₁ e₂ => e₁.maxCount + e₂.maxCount + 1

private def LatticeExpr.min {n : ℕ} (e₁ e₂ : LatticeExpr n) : LatticeExpr n :=
  .neg (.max (.neg e₁) (.neg e₂))

private lemma LatticeExpr.eval_min {n : ℕ} (e₁ e₂ : LatticeExpr n) (x : Fin n → ℝ) :
    (e₁.min e₂).eval x = Min.min (e₁.eval x) (e₂.eval x) := by
  simp only [LatticeExpr.min, LatticeExpr.eval]
  rcases le_total (e₁.eval x) (e₂.eval x) with h | h
  · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
  · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]

private lemma LatticeExpr.exists_poly_abs_le {n : ℕ} (e : LatticeExpr n) :
    ∃ M : MvPolynomial (Fin n) ℝ, ∀ x, |e.eval x| ≤ MvPolynomial.eval x M := by
  induction e with
  | poly p =>
    refine ⟨p ^ 2 + 1, fun x ↦ ?_⟩
    simp only [LatticeExpr.eval, map_add, map_pow, map_one]
    have h1 : MvPolynomial.eval x p ≤ MvPolynomial.eval x p ^ 2 + 1 := by
      nlinarith [sq_nonneg (MvPolynomial.eval x p - 1)]
    have h2 : -(MvPolynomial.eval x p ^ 2 + 1) ≤ MvPolynomial.eval x p := by
      nlinarith [sq_nonneg (MvPolynomial.eval x p + 1)]
    exact abs_le.2 ⟨h2, h1⟩
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁
    obtain ⟨M₂, hM₂⟩ := ih₂
    exact ⟨M₁ + M₂, fun x ↦ by
      simpa [LatticeExpr.eval, map_add] using (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  | neg e ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨M, fun x ↦ by simpa [LatticeExpr.eval, abs_neg] using hM x⟩
  | max e₁ e₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁
    obtain ⟨M₂, hM₂⟩ := ih₂
    refine ⟨M₁ + M₂, fun x ↦ ?_⟩
    simp only [LatticeExpr.eval, map_add]
    have hnn₁ : 0 ≤ MvPolynomial.eval x M₁ := (abs_nonneg _).trans (hM₁ x)
    have hnn₂ : 0 ≤ MvPolynomial.eval x M₂ := (abs_nonneg _).trans (hM₂ x)
    rcases le_total (e₁.eval x) (e₂.eval x) with h | h
    · rw [max_eq_right h]; linarith [hM₂ x]
    · rw [max_eq_left h]; linarith [hM₁ x]

private lemma LatticeExpr.exists_poly_mul {n : ℕ} :
    ∀ (k : ℕ) (q : MvPolynomial (Fin n) ℝ) (e : LatticeExpr n),
      e.maxCount ≤ k → ∃ e' : LatticeExpr n, ∀ x, MvPolynomial.eval x q * e.eval x = e'.eval x := by
  intro k
  induction k with
  | zero =>
    intro q e he
    induction e with
    | poly p => exact ⟨.poly (q * p), fun x ↦ by simp [LatticeExpr.eval, map_mul]⟩
    | add e₁ e₂ ih₁ ih₂ =>
      simp only [LatticeExpr.maxCount, Nat.le_zero, Nat.add_eq_zero_iff] at he
      obtain ⟨e₁', h₁⟩ := ih₁ (by simp [he.1])
      obtain ⟨e₂', h₂⟩ := ih₂ (by simp [he.2])
      exact ⟨.add e₁' e₂', fun x ↦ by simp [LatticeExpr.eval, mul_add, h₁ x, h₂ x]⟩
    | neg e ih =>
      obtain ⟨e', h⟩ := ih he
      exact ⟨.neg e', fun x ↦ by simp [LatticeExpr.eval, mul_neg, h x]⟩
    | max e₁ e₂ _ _ =>
      simp [LatticeExpr.maxCount] at he
  | succ m ihk =>
    intro q e he
    induction e with
    | poly p => exact ⟨.poly (q * p), fun x ↦ by simp [LatticeExpr.eval, map_mul]⟩
    | add e₁ e₂ ih₁ ih₂ =>
      simp only [LatticeExpr.maxCount] at he
      obtain ⟨e₁', h₁⟩ := ih₁ (by omega)
      obtain ⟨e₂', h₂⟩ := ih₂ (by omega)
      exact ⟨.add e₁' e₂', fun x ↦ by simp [LatticeExpr.eval, mul_add, h₁ x, h₂ x]⟩
    | neg e ih =>
      obtain ⟨e', h⟩ := ih he
      exact ⟨.neg e', fun x ↦ by simp [LatticeExpr.eval, mul_neg, h x]⟩
    | max e₁ e₂ _ _ =>
      simp only [LatticeExpr.maxCount] at he
      have hm₂ : e₂.maxCount ≤ m := by omega
      have hmd : (LatticeExpr.add e₁ (.neg e₂)).maxCount ≤ m := by
        simp [LatticeExpr.maxCount]; omega
      obtain ⟨eb, heb⟩ := ihk q e₂ hm₂
      obtain ⟨ed, hed⟩ := ihk q (.add e₁ (.neg e₂)) hmd
      obtain ⟨ep, hep⟩ := ihk (q ^ 2 + 1) (.add e₁ (.neg e₂)) hmd
      obtain ⟨en, hen⟩ := ihk (-(q ^ 2 + 1)) (.add e₁ (.neg e₂)) hmd
      refine ⟨.add eb (.max (.min ed ep) (.min (.poly 0) en)), fun x ↦ ?_⟩
      have hmax : Max.max (e₁.eval x) (e₂.eval x) =
          e₂.eval x + Max.max (e₁.eval x - e₂.eval x) 0 := by
        rcases le_total (e₁.eval x) (e₂.eval x) with h | h
        · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
        · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
      have hsub : (LatticeExpr.add e₁ (.neg e₂)).eval x = e₁.eval x - e₂.eval x := by
        simp [LatticeExpr.eval, sub_eq_add_neg]
      change MvPolynomial.eval x q * Max.max (e₁.eval x) (e₂.eval x) =
        eb.eval x + Max.max ((ed.min ep).eval x) (((LatticeExpr.poly 0).min en).eval x)
      rw [LatticeExpr.eval_min, LatticeExpr.eval_min, ← heb x, ← hed x, ← hep x, ← hen x, hsub]
      change MvPolynomial.eval x q * Max.max (e₁.eval x) (e₂.eval x) =
        MvPolynomial.eval x q * e₂.eval x + Max.max
          (Min.min (MvPolynomial.eval x q * (e₁.eval x - e₂.eval x))
            (MvPolynomial.eval x (q ^ 2 + 1) * (e₁.eval x - e₂.eval x)))
          (Min.min (MvPolynomial.eval x (0 : MvPolynomial (Fin n) ℝ))
            (MvPolynomial.eval x (-(q ^ 2 + 1)) * (e₁.eval x - e₂.eval x)))
      rw [hmax, mul_add, mul_max_zero_eq]
      simp only [map_zero, map_neg, map_add, map_pow, map_one]
      ring_nf

private lemma LatticeExpr.exists_mul {n : ℕ} :
    ∀ (k : ℕ) (e₁ e₂ : LatticeExpr n),
      e₂.maxCount ≤ k → ∃ e' : LatticeExpr n, ∀ x, e₁.eval x * e₂.eval x = e'.eval x := by
  intro k
  induction k with
  | zero =>
    intro e₁ e₂ he₂
    induction e₂ with
    | poly p =>
      obtain ⟨e', he'⟩ := LatticeExpr.exists_poly_mul e₁.maxCount p e₁ le_rfl
      exact ⟨e', fun x ↦ by rw [mul_comm, ← he' x]; rfl⟩
    | add a b iha ihb =>
      simp only [LatticeExpr.maxCount, Nat.le_zero, Nat.add_eq_zero_iff] at he₂
      obtain ⟨a', ha⟩ := iha (by simp [he₂.1])
      obtain ⟨b', hb⟩ := ihb (by simp [he₂.2])
      exact ⟨.add a' b', fun x ↦ by simp [LatticeExpr.eval, mul_add, ha x, hb x]⟩
    | neg a ih =>
      obtain ⟨a', ha⟩ := ih he₂
      exact ⟨.neg a', fun x ↦ by simp [LatticeExpr.eval, mul_neg, ha x]⟩
    | max a b _ _ =>
      simp [LatticeExpr.maxCount] at he₂
  | succ m ihk =>
    intro e₁ e₂ he₂
    induction e₂ with
    | poly p =>
      obtain ⟨e', he'⟩ := LatticeExpr.exists_poly_mul e₁.maxCount p e₁ le_rfl
      exact ⟨e', fun x ↦ by rw [mul_comm, ← he' x]; rfl⟩
    | add a b iha ihb =>
      simp only [LatticeExpr.maxCount] at he₂
      obtain ⟨a', ha⟩ := iha (by omega)
      obtain ⟨b', hb⟩ := ihb (by omega)
      exact ⟨.add a' b', fun x ↦ by simp [LatticeExpr.eval, mul_add, ha x, hb x]⟩
    | neg a ih =>
      obtain ⟨a', ha⟩ := ih he₂
      exact ⟨.neg a', fun x ↦ by simp [LatticeExpr.eval, mul_neg, ha x]⟩
    | max a b _ _ =>
      simp only [LatticeExpr.maxCount] at he₂
      have hmb : b.maxCount ≤ m := by omega
      have hmd : (LatticeExpr.add a (.neg b)).maxCount ≤ m := by
        simp [LatticeExpr.maxCount]; omega
      obtain ⟨M, hM⟩ := e₁.exists_poly_abs_le
      obtain ⟨eb, heb⟩ := ihk e₁ b hmb
      obtain ⟨ed, hed⟩ := ihk e₁ (.add a (.neg b)) hmd
      obtain ⟨ep, hep⟩ := LatticeExpr.exists_poly_mul m M (.add a (.neg b)) hmd
      obtain ⟨en, hen⟩ := LatticeExpr.exists_poly_mul m (-M) (.add a (.neg b)) hmd
      refine ⟨.add eb (.max (.min ed ep) (.min (.poly 0) en)), fun x ↦ ?_⟩
      have hmax : Max.max (a.eval x) (b.eval x) =
          b.eval x + Max.max (a.eval x - b.eval x) 0 := by
        rcases le_total (a.eval x) (b.eval x) with h | h
        · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
        · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
      have hsub : (LatticeExpr.add a (.neg b)).eval x = a.eval x - b.eval x := by
        simp [LatticeExpr.eval, sub_eq_add_neg]
      change e₁.eval x * Max.max (a.eval x) (b.eval x) =
        eb.eval x + Max.max ((ed.min ep).eval x) (((LatticeExpr.poly 0).min en).eval x)
      rw [LatticeExpr.eval_min, LatticeExpr.eval_min, ← heb x, ← hed x, ← hep x, ← hen x, hsub]
      change e₁.eval x * Max.max (a.eval x) (b.eval x) =
        e₁.eval x * b.eval x + Max.max
          (Min.min (e₁.eval x * (a.eval x - b.eval x))
            (MvPolynomial.eval x M * (a.eval x - b.eval x)))
          (Min.min (MvPolynomial.eval x (0 : MvPolynomial (Fin n) ℝ))
            (MvPolynomial.eval x (-M) * (a.eval x - b.eval x)))
      rw [hmax, mul_add, mul_max_zero_eq_of_abs_le (hM x)]
      simp only [map_zero, map_neg]

private lemma inf'_sup'_eq_sup'_inf'_pi {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (b : Fin p → Fin p' → ℝ) :
    Finset.univ.inf' (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp)
      (fun i ↦ Finset.univ.sup'
        (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp')
        (fun j ↦ b i j)) =
      Finset.univ.sup'
        (by
          rw [Finset.univ_nonempty_iff]
          have := Fin.pos_iff_nonempty.mp hp'
          exact inferInstance)
        (fun σ : Fin p → Fin p' ↦ Finset.univ.inf'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp)
          (fun i ↦ b i (σ i))) := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have : Nonempty (Fin p') := Fin.pos_iff_nonempty.mp hp'
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun σ _ ↦ Finset.le_inf' _ _ fun i _ ↦ ?_)
  · have hpick : ∀ i : Fin p, ∃ j : Fin p',
        Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ b i j') = b i j := fun i ↦ by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin p')))
        Finset.univ_nonempty (fun j' ↦ b i j')
      exact ⟨j, hj⟩
    choose σ₀ hσ₀ using hpick
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ σ₀))
    exact Finset.le_inf' _ _ fun i _ ↦ (hσ₀ i).symm ▸ Finset.inf'_le _ (Finset.mem_univ i)
  · exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.le_sup' _ (Finset.mem_univ (σ i)))

private lemma add_sup'_eq_sup'_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℝ)
    (g : ι → ℝ) : c + s.sup' hs g = s.sup' hs (fun i ↦ c + g i) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i hi ↦ add_le_add_right (Finset.le_sup' g hi) c)
  obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_sup' hs g
  rw [hgi]
  exact Finset.le_sup' (fun j ↦ c + g j) hi

private lemma add_inf'_eq_inf'_add {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℝ)
    (g : ι → ℝ) : c + s.inf' hs g = s.inf' hs (fun i ↦ c + g i) := by
  refine le_antisymm (Finset.le_inf' _ _ fun i hi ↦ add_le_add_right (Finset.inf'_le g hi) c) ?_
  obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_inf' hs g
  rw [hgi]
  exact Finset.inf'_le (fun j ↦ c + g j) hi

private lemma hasMaxMinPolyRep_add {n p₁ p₁' p₂ p₂' : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (h₁ : HasMaxMinPolyRep p₁ p₁' f₁) (h₂ : HasMaxMinPolyRep p₂ p₂' f₂) :
    HasMaxMinPolyRep (p₁ * p₂) (p₁' * p₂') (f₁ + f₂) := by
  obtain ⟨hp₁, hp₁', F₁, hF₁⟩ := h₁
  obtain ⟨hp₂, hp₂', F₂, hF₂⟩ := h₂
  have hp12 : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁ hp₂
  have hp12' : 1 ≤ p₁' * p₂' := Nat.mul_pos hp₁' hp₂'
  let e : Fin (p₁ * p₂) ≃ Fin p₁ × Fin p₂ := finProdFinEquiv.symm
  let e' : Fin (p₁' * p₂') ≃ Fin p₁' × Fin p₂' := finProdFinEquiv.symm
  refine ⟨hp12, hp12', fun i j ↦ F₁ (e i).1 (e' j).1 + F₂ (e i).2 (e' j).2, fun x ↦ ?_⟩
  have : Nonempty (Fin p₁) := Fin.pos_iff_nonempty.mp hp₁
  have : Nonempty (Fin p₂) := Fin.pos_iff_nonempty.mp hp₂
  have : Nonempty (Fin p₁') := Fin.pos_iff_nonempty.mp hp₁'
  have : Nonempty (Fin p₂') := Fin.pos_iff_nonempty.mp hp₂'
  have : Nonempty (Fin (p₁ * p₂)) := Fin.pos_iff_nonempty.mp hp12
  have : Nonempty (Fin (p₁' * p₂')) := Fin.pos_iff_nonempty.mp hp12'
  have hsup_prod :
      (Finset.univ.sup' Finset.univ_nonempty fun i₁ : Fin p₁ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i₂ : Fin p₂ ↦
          (Finset.univ.inf' Finset.univ_nonempty fun j₁ : Fin p₁' ↦ eval x (F₁ i₁ j₁)) +
            Finset.univ.inf' Finset.univ_nonempty fun j₂ : Fin p₂' ↦ eval x (F₂ i₂ j₂)) =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (p₁ * p₂) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p₁' * p₂') ↦
          eval x (F₁ (e i).1 (e' j).1 + F₂ (e i).2 (e' j).2) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i₁ _ ↦ Finset.sup'_le _ _ fun i₂ _ ↦ ?_
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (e.symm (i₁, i₂))))
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      simp only [Equiv.apply_symm_apply, map_add]
      exact add_le_add (Finset.inf'_le _ (Finset.mem_univ (e' j).1))
        (Finset.inf'_le _ (Finset.mem_univ (e' j).2))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (e i).1))
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (e i).2))
      obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin p₁')))
        Finset.univ_nonempty (fun j ↦ eval x (F₁ (e i).1 j))
      obtain ⟨j₂, _, hj₂⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin p₂')))
        Finset.univ_nonempty (fun j ↦ eval x (F₂ (e i).2 j))
      rw [hj₁, hj₂]
      exact Finset.inf'_le (fun j : Fin (p₁' * p₂') ↦
        eval x (F₁ (e i).1 (e' j).1 + F₂ (e i).2 (e' j).2))
        (Finset.mem_univ (e'.symm (j₁, j₂))) |>.trans_eq (by simp)
  rw [Pi.add_apply, hF₁ x, hF₂ x, ← hsup_prod]
  have h1 : ∀ i₁ : Fin p₁,
      Finset.univ.inf' Finset.univ_nonempty (fun j₁ : Fin p₁' ↦ eval x (F₁ i₁ j₁)) +
        Finset.univ.sup' Finset.univ_nonempty (fun i₂ : Fin p₂ ↦
          Finset.univ.inf' Finset.univ_nonempty fun j₂ : Fin p₂' ↦ eval x (F₂ i₂ j₂)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i₂ : Fin p₂ ↦
        Finset.univ.inf' Finset.univ_nonempty (fun j₁ : Fin p₁' ↦ eval x (F₁ i₁ j₁)) +
          Finset.univ.inf' Finset.univ_nonempty fun j₂ : Fin p₂' ↦ eval x (F₂ i₂ j₂)) :=
    fun i₁ ↦ add_sup'_eq_sup'_add Finset.univ Finset.univ_nonempty _ _
  have h2 :
      (Finset.univ.sup' Finset.univ_nonempty fun i₁ : Fin p₁ ↦
        Finset.univ.inf' Finset.univ_nonempty fun j₁ : Fin p₁' ↦ eval x (F₁ i₁ j₁)) +
      (Finset.univ.sup' Finset.univ_nonempty fun i₂ : Fin p₂ ↦
        Finset.univ.inf' Finset.univ_nonempty fun j₂ : Fin p₂' ↦ eval x (F₂ i₂ j₂)) =
      Finset.univ.sup' Finset.univ_nonempty fun i₁ : Fin p₁ ↦
        (Finset.univ.inf' Finset.univ_nonempty fun j₁ : Fin p₁' ↦ eval x (F₁ i₁ j₁)) +
          Finset.univ.sup' Finset.univ_nonempty fun i₂ : Fin p₂ ↦
            Finset.univ.inf' Finset.univ_nonempty fun j₂ : Fin p₂' ↦ eval x (F₂ i₂ j₂) := by
    rw [add_comm, add_sup'_eq_sup'_add Finset.univ Finset.univ_nonempty]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun i₁ _ ↦ add_comm _ _
  rw [h2]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i₁ _ ↦ h1 i₁

private lemma hasMaxMinPolyRep_neg {n p p' : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : HasMaxMinPolyRep p p' f) :
    HasMaxMinPolyRep (p' ^ p) p (-f) := by
  obtain ⟨hp, hp', F, hF⟩ := hf
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have : Nonempty (Fin p') := Fin.pos_iff_nonempty.mp hp'
  have hpow : 1 ≤ p' ^ p := Nat.one_le_pow p p' hp'
  let e : Fin (p' ^ p) ≃ (Fin p → Fin p') := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨hpow, hp, fun k i ↦ -F i (e k i), fun x ↦ ?_⟩
  rw [Pi.neg_apply, hF x]
  have hneg_sup :
      -(Finset.univ.sup' Finset.univ_nonempty fun i : Fin p ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin p' ↦ eval x (F i j)) =
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin p ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin p' ↦ -eval x (F i j) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin p')))
        Finset.univ_nonempty (fun j ↦ eval x (F i j))
      rw [neg_le]
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
      rw [hj, ← neg_le_neg_iff]
      have hsup : -eval x (F i j) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j' ↦ -eval x (F i j')) :=
        Finset.le_sup' (fun j' ↦ -eval x (F i j')) (Finset.mem_univ j)
      linarith
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin p)))
        Finset.univ_nonempty (fun i ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ eval x (F i j))
      rw [hi]
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ i)) ?_
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact neg_le_neg (Finset.inf'_le _ (Finset.mem_univ j))
  rw [hneg_sup, inf'_sup'_eq_sup'_inf'_pi hp hp']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (e.symm σ)))
    simp only [Equiv.apply_symm_apply, map_neg, le_refl]
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (e k)))
    simp only [map_neg, le_refl]

private lemma fin_sup'_inf'_eq {p p' : ℕ}
    (H₁ H₂ : (Finset.univ : Finset (Fin p)).Nonempty)
    (K₁ K₂ : (Finset.univ : Finset (Fin p')).Nonempty)
    (G : Fin p → Fin p' → ℝ) :
    Finset.univ.sup' H₁ (fun i ↦ Finset.univ.inf' K₁ (fun j ↦ G i j)) =
      Finset.univ.sup' H₂ (fun i ↦ Finset.univ.inf' K₂ (fun j ↦ G i j)) := by
  have hH : H₁ = H₂ := Subsingleton.elim _ _
  have hK : K₁ = K₂ := Subsingleton.elim _ _
  subst hH hK
  rfl

private lemma fin_le_sup'_univ {p : ℕ} [Nonempty (Fin p)] (f : Fin p → ℝ) (i : Fin p) :
    f i ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  have h := Finset.le_sup' f (Finset.mem_univ i)
  have hproof : (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin p)).Nonempty) =
      Finset.univ_nonempty := Subsingleton.elim _ _
  rwa [hproof] at h

private lemma hasMaxMinPolyRep_max {n p₁ p₁' p₂ p₂' : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (h₁ : HasMaxMinPolyRep p₁ p₁' f₁) (h₂ : HasMaxMinPolyRep p₂ p₂' f₂) :
    HasMaxMinPolyRep (p₁ + p₂) (Max.max p₁' p₂') (fun x ↦ Max.max (f₁ x) (f₂ x)) := by
  obtain ⟨hp₁, hp₁', F₁, hF₁⟩ := h₁
  obtain ⟨hp₂, hp₂', F₂, hF₂⟩ := h₂
  have hp12 : 1 ≤ p₁ + p₂ := by omega
  have hp12' : 1 ≤ Max.max p₁' p₂' := le_sup_of_le_left hp₁'
  let clamp₁ : Fin (Max.max p₁' p₂') → Fin p₁' := fun j ↦
    if hj : j.1 < p₁' then ⟨j.1, hj⟩ else ⟨0, hp₁'⟩
  let clamp₂ : Fin (Max.max p₁' p₂') → Fin p₂' := fun j ↦
    if hj : j.1 < p₂' then ⟨j.1, hj⟩ else ⟨0, hp₂'⟩
  let F : Fin (p₁ + p₂) → Fin (Max.max p₁' p₂') → MvPolynomial (Fin n) ℝ := fun i j ↦
    if hi : i.1 < p₁ then F₁ ⟨i.1, hi⟩ (clamp₁ j) else F₂ ⟨i.1 - p₁, by omega⟩ (clamp₂ j)
  refine ⟨hp12, hp12', F, fun x ↦ ?_⟩
  have : Nonempty (Fin p₁) := Fin.pos_iff_nonempty.mp hp₁
  have : Nonempty (Fin p₂) := Fin.pos_iff_nonempty.mp hp₂
  have : Nonempty (Fin p₁') := Fin.pos_iff_nonempty.mp hp₁'
  have : Nonempty (Fin p₂') := Fin.pos_iff_nonempty.mp hp₂'
  have : Nonempty (Fin (Max.max p₁' p₂')) := Fin.pos_iff_nonempty.mp hp12'
  have : Nonempty (Fin (p₁ + p₂)) := Fin.pos_iff_nonempty.mp hp12
  have hclamp₁ : ∀ i₁ : Fin p₁,
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (Max.max p₁' p₂') ↦ eval x (F₁ i₁ (clamp₁ j))) =
        Finset.univ.inf' Finset.univ_nonempty (fun j' : Fin p₁' ↦ eval x (F₁ i₁ j')) := fun i₁ ↦ by
    refine le_antisymm (Finset.le_inf' _ _ fun j' _ ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    · have hj' : (⟨j'.1, lt_of_lt_of_le j'.2 (le_max_left _ _)⟩ :
          Fin (Max.max p₁' p₂')).1 < p₁' := j'.2
      exact (Finset.inf'_le (fun j : Fin (Max.max p₁' p₂') ↦ eval x (F₁ i₁ (clamp₁ j)))
        (Finset.mem_univ ⟨j'.1, lt_of_lt_of_le j'.2 (le_max_left _ _)⟩)).trans_eq
        (by simp [clamp₁, hj'])
    · exact Finset.inf'_le (fun j' : Fin p₁' ↦ eval x (F₁ i₁ j')) (Finset.mem_univ (clamp₁ j))
  have hclamp₂ : ∀ i₂ : Fin p₂,
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (Max.max p₁' p₂') ↦ eval x (F₂ i₂ (clamp₂ j))) =
        Finset.univ.inf' Finset.univ_nonempty (fun j' : Fin p₂' ↦ eval x (F₂ i₂ j')) := fun i₂ ↦ by
    refine le_antisymm (Finset.le_inf' _ _ fun j' _ ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    · have hj' : (⟨j'.1, lt_of_lt_of_le j'.2 (le_max_right _ _)⟩ :
          Fin (Max.max p₁' p₂')).1 < p₂' := j'.2
      exact (Finset.inf'_le (fun j : Fin (Max.max p₁' p₂') ↦ eval x (F₂ i₂ (clamp₂ j)))
        (Finset.mem_univ ⟨j'.1, lt_of_lt_of_le j'.2 (le_max_right _ _)⟩)).trans_eq
        (by simp [clamp₂, hj'])
    · exact Finset.inf'_le (fun j' : Fin p₂' ↦ eval x (F₂ i₂ j')) (Finset.mem_univ (clamp₂ j))
  dsimp only
  rw [hF₁ x, hF₂ x]
  rw [fin_sup'_inf'_eq _ Finset.univ_nonempty _ Finset.univ_nonempty (fun i j ↦ eval x (F i j))]
  rw [fin_sup'_inf'_eq _ Finset.univ_nonempty _ Finset.univ_nonempty (fun i j ↦ eval x (F₁ i j))]
  rw [fin_sup'_inf'_eq _ Finset.univ_nonempty _ Finset.univ_nonempty (fun i j ↦ eval x (F₂ i j))]
  refine le_antisymm (max_le ?_ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · refine Finset.sup'_le _ _ fun i₁ _ ↦ ?_
    rw [← hclamp₁ i₁]
    have hi₁ : (⟨i₁.1, by omega⟩ : Fin (p₁ + p₂)).1 < p₁ := i₁.2
    have hcongr : Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ eval x (F₁ i₁ (clamp₁ j))) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ eval x (F ⟨i₁.1, by omega⟩ j)) :=
      Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ by simp [F, hi₁]
    rw [hcongr]
    exact fin_le_sup'_univ (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x (F i j)))
      ⟨i₁.1, by omega⟩
  · refine Finset.sup'_le _ _ fun i₂ _ ↦ ?_
    rw [← hclamp₂ i₂]
    have hi₂ : ¬ (⟨p₁ + i₂.1, by omega⟩ : Fin (p₁ + p₂)).1 < p₁ := by dsimp; omega
    have hcongr : Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ eval x (F₂ i₂ (clamp₂ j))) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ eval x (F ⟨p₁ + i₂.1, by omega⟩ j)) :=
      Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ by
        simp [F, hi₂]
    rw [hcongr]
    exact fin_le_sup'_univ (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x (F i j)))
      ⟨p₁ + i₂.1, by omega⟩
  · by_cases hi : i.1 < p₁
    · refine le_max_of_le_left ?_
      have hcongr : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x (F i j)) =
          Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ eval x (F₁ ⟨i.1, hi⟩ (clamp₁ j))) :=
        Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ by simp [F, hi]
      rw [hcongr, hclamp₁ ⟨i.1, hi⟩]
      exact fin_le_sup'_univ
        (fun i₁ : Fin p₁ ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x (F₁ i₁ j)))
        ⟨i.1, hi⟩
    · refine le_max_of_le_right ?_
      have hcongr : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x (F i j)) =
          Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ eval x (F₂ ⟨i.1 - p₁, by omega⟩ (clamp₂ j))) :=
        Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ by simp [F, hi]
      rw [hcongr, hclamp₂ ⟨i.1 - p₁, by omega⟩]
      exact fin_le_sup'_univ
        (fun i₂ : Fin p₂ ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x (F₂ i₂ j)))
        ⟨i.1 - p₁, by omega⟩

private lemma LatticeExpr.exists_hasMaxMinPolyRep {n : ℕ} (e : LatticeExpr n) :
    ∃ p p', HasMaxMinPolyRep p p' e.eval := by
  induction e with
  | poly q =>
    exact ⟨1, 1, le_rfl, le_rfl, fun _ _ ↦ q, fun x ↦ by simp [LatticeExpr.eval]⟩
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨p₁, p₁', h₁⟩ := ih₁
    obtain ⟨p₂, p₂', h₂⟩ := ih₂
    exact ⟨p₁ * p₂, p₁' * p₂', hasMaxMinPolyRep_add h₁ h₂⟩
  | neg e ih =>
    obtain ⟨p, p', h⟩ := ih
    exact ⟨p' ^ p, p, hasMaxMinPolyRep_neg h⟩
  | max e₁ e₂ ih₁ ih₂ =>
    obtain ⟨p₁, p₁', h₁⟩ := ih₁
    obtain ⟨p₂, p₂', h₂⟩ := ih₂
    exact ⟨p₁ + p₂, Max.max p₁' p₂', hasMaxMinPolyRep_max h₁ h₂⟩

private lemma isMaxDefinable_fin_inf' {n k : ℕ} (hk : 1 ≤ k) (g : Fin k → (Fin n → ℝ) → ℝ)
    (hg : ∀ j, IsMaxDefinable (g j)) :
    IsMaxDefinable (fun x ↦ Finset.univ.inf'
      (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hk) (fun j ↦ g j x)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [Finset.univ_unique] using hg 0
    · have him : IsMaxDefinable (fun x ↦ Finset.univ.inf'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
          (fun j : Fin m ↦ g j.succ x)) := ih hm (fun j ↦ g j.succ) (fun j ↦ hg j.succ)
      have heq : (fun x ↦ Finset.univ.inf'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hk)
          (fun j : Fin (m + 1) ↦ g j x)) =
          fun x ↦ Min.min (g 0 x) (Finset.univ.inf'
            (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
            (fun j : Fin m ↦ g j.succ x)) := by
        ext x
        have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        refine le_antisymm ?_ ?_
        · exact le_min (Finset.inf'_le (fun j ↦ g j x) (Finset.mem_univ 0))
            (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun j ↦ g j x) (Finset.mem_univ j.succ))
        · refine Finset.le_inf' _ _ fun j _ ↦ Fin.cases (min_le_left _ _) (fun j' ↦ ?_) j
          exact (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ g j.succ x) (Finset.mem_univ j'))
      rw [heq]
      exact IsMaxDefinable.min (hg 0) him

private lemma isMaxDefinable_fin_sup' {n k : ℕ} (hk : 1 ≤ k) (g : Fin k → (Fin n → ℝ) → ℝ)
    (hg : ∀ j, IsMaxDefinable (g j)) :
    IsMaxDefinable (fun x ↦ Finset.univ.sup'
      (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hk) (fun j ↦ g j x)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [Finset.univ_unique] using hg 0
    · have him : IsMaxDefinable (fun x ↦ Finset.univ.sup'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
          (fun j : Fin m ↦ g j.succ x)) := ih hm (fun j ↦ g j.succ) (fun j ↦ hg j.succ)
      have heq : (fun x ↦ Finset.univ.sup'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hk)
          (fun j : Fin (m + 1) ↦ g j x)) =
          fun x ↦ Max.max (g 0 x) (Finset.univ.sup'
            (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
            (fun j : Fin m ↦ g j.succ x)) := by
        ext x
        have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun j _ ↦ Fin.cases (le_max_left _ _) (fun j' ↦ ?_) j
          exact (Finset.le_sup' (fun j ↦ g j.succ x) (Finset.mem_univ j')).trans (le_max_right _ _)
        · exact max_le (Finset.le_sup' (fun j ↦ g j x) (Finset.mem_univ 0))
            (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun j ↦ g j x) (Finset.mem_univ j.succ))
      rw [heq]
      exact IsMaxDefinable.max (hg 0) him

/-- **Henriksen–Isbell lattice representation theorem**: a function `f : (Fin n → ℝ) → ℝ` is
max-definable if and only if it can be represented as a finite `max` of finite `min`s of
multivariate polynomials. -/
theorem isMaxDefinable_iff_exists_hasMaxMinPolyRep {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsMaxDefinable f ↔ ∃ p p', HasMaxMinPolyRep p p' f := by
  refine ⟨fun hf ↦ ?_, fun ⟨p, p', hp, hp', F, hF⟩ ↦ ?_⟩
  · have hex : ∃ e : LatticeExpr n, ∀ x, f x = e.eval x := by
      induction hf with
      | coord i => exact ⟨.poly (X i), fun x ↦ by simp [LatticeExpr.eval]⟩
      | const c => exact ⟨.poly (C c), fun x ↦ by simp [LatticeExpr.eval]⟩
      | add _ _ ih₁ ih₂ =>
        obtain ⟨e₁, h₁⟩ := ih₁
        obtain ⟨e₂, h₂⟩ := ih₂
        exact ⟨.add e₁ e₂, fun x ↦ by
          change _ + _ = e₁.eval x + e₂.eval x
          rw [h₁ x, h₂ x]⟩
      | mul _ _ ih₁ ih₂ =>
        obtain ⟨e₁, h₁⟩ := ih₁
        obtain ⟨e₂, h₂⟩ := ih₂
        obtain ⟨e', he'⟩ := LatticeExpr.exists_mul e₂.maxCount e₁ e₂ le_rfl
        exact ⟨e', fun x ↦ by
          change _ * _ = e'.eval x
          rw [h₁ x, h₂ x, he' x]⟩
      | smul c _ ih =>
        obtain ⟨e, he⟩ := ih
        obtain ⟨e', he'⟩ := LatticeExpr.exists_poly_mul e.maxCount (C c) e le_rfl
        exact ⟨e', fun x ↦ by
          change c * _ = e'.eval x
          rw [he x, ← he' x, eval_C]⟩
      | max _ _ ih₁ ih₂ =>
        obtain ⟨e₁, h₁⟩ := ih₁
        obtain ⟨e₂, h₂⟩ := ih₂
        exact ⟨.max e₁ e₂, fun x ↦ by
          change Max.max _ _ = Max.max (e₁.eval x) (e₂.eval x)
          rw [h₁ x, h₂ x]⟩
    obtain ⟨e, he⟩ := hex
    obtain ⟨p, p', hp, hp', F, hF⟩ := e.exists_hasMaxMinPolyRep
    exact ⟨p, p', hp, hp', F, fun x ↦ (he x).trans (hF x)⟩
  · have hfun : f = fun x ↦ Finset.univ.sup'
        (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp)
        (fun i ↦ Finset.univ.inf'
          (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hp')
          (fun j ↦ eval x (F i j))) := funext hF
    rw [hfun]
    exact isMaxDefinable_fin_sup' hp _ fun i ↦
      isMaxDefinable_fin_inf' hp' _ fun j ↦ IsMaxDefinable.eval (F i j)

/-- Every function with a finite max-min polynomial representation is a semialgebraic spline. -/
theorem HasMaxMinPolyRep.isSemialgebraicSpline {n p p' : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : HasMaxMinPolyRep p p' f) : IsSemialgebraicSpline f := by
  classical
  have hmax : IsMaxDefinable f :=
    (isMaxDefinable_iff_exists_hasMaxMinPolyRep f).2 ⟨p, p', hf⟩
  obtain ⟨hp, hp', F, hF⟩ := hf
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have : Nonempty (Fin p') := Fin.pos_iff_nonempty.mp hp'
  let pairs := (Finset.univ : Finset ((Fin p × Fin p') × (Fin p × Fin p'))).filter
    fun u ↦ 1 ≤ (F u.1.1 u.1.2 - F u.2.1 u.2.2).totalDegree
  let ePairs : Fin pairs.card ≃ pairs := (Fintype.equivFinOfCardEq (by simp)).symm
  let P : Fin pairs.card → MvPolynomial (Fin n) ℝ := fun k ↦
    let u := (ePairs k).1
    F u.1.1 u.1.2 - F u.2.1 u.2.2
  have hP_deg : ∀ k, 1 ≤ (P k).totalDegree := fun k ↦
    (Finset.mem_filter.mp (ePairs k).2).2
  have horder_const : ∀ (θ : Fin pairs.card → SignType) {x y : Fin n → ℝ},
      x ∈ signPiece P θ → y ∈ signPiece P θ →
      ∀ (a b : Fin p × Fin p'), eval x (F a.1 a.2) ≤ eval x (F b.1 b.2) ↔
        eval y (F a.1 a.2) ≤ eval y (F b.1 b.2) := by
    intro θ x y hx hy a b
    by_cases hdeg : 1 ≤ (F a.1 a.2 - F b.1 b.2).totalDegree
    · let k : Fin pairs.card :=
        ePairs.symm ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩⟩
      have hPk : P k = F a.1 a.2 - F b.1 b.2 := by simp [P, k]
      have hsign : SignType.sign (eval x (P k)) = SignType.sign (eval y (P k)) :=
        (hx k).trans (hy k).symm
      have hle_iff : ∀ z : Fin n → ℝ,
          eval z (F a.1 a.2) ≤ eval z (F b.1 b.2) ↔ SignType.sign (eval z (P k)) ≠ 1 := fun z ↦ by
        rw [hPk, map_sub, ← sub_nonpos, ne_eq, sign_eq_one_iff, not_lt]
      rw [hle_iff x, hle_iff y, hsign]
    · have h0 : (F a.1 a.2 - F b.1 b.2).totalDegree = 0 := by omega
      have hc : F a.1 a.2 - F b.1 b.2 = C ((F a.1 a.2 - F b.1 b.2).coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have heq : ∀ z : Fin n → ℝ,
          (eval z (F a.1 a.2) ≤ eval z (F b.1 b.2)) ↔
            (F a.1 a.2 - F b.1 b.2).coeff 0 ≤ 0 := fun z ↦ by
        rw [← sub_nonpos, ← map_sub]
        conv_lhs => rw [hc]
        rw [eval_C]
      rw [heq x, heq y]
  have hpiece_eq : ∀ θ : Fin pairs.card → SignType,
      ∃ q : MvPolynomial (Fin n) ℝ, ∀ x ∈ signPiece P θ, f x = eval x q := by
    intro θ
    by_cases hne : (signPiece P θ).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_eq : f x₀ = Finset.univ.sup' Finset.univ_nonempty fun i ↦
          Finset.univ.inf' Finset.univ_nonempty fun j ↦ eval x₀ (F i j) := hF x₀
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin p)))
        Finset.univ_nonempty fun i ↦
          Finset.univ.inf' Finset.univ_nonempty fun j ↦ eval x₀ (F i j)
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin p')))
        Finset.univ_nonempty fun j ↦ eval x₀ (F i₀ j)
      refine ⟨F i₀ j₀, fun x hx ↦ ?_⟩
      rw [hF x]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hle_x₀ : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ eval x₀ (F i j)) ≤
            eval x₀ (F i₀ j₀) := by
          rw [← hj₀, ← hi₀]
          exact Finset.le_sup' (fun i ↦ Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ eval x₀ (F i j))) (Finset.mem_univ i)
        obtain ⟨ji, _, hji⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin p')))
          Finset.univ_nonempty fun j ↦ eval x₀ (F i j)
        have hji_le : eval x₀ (F i ji) ≤ eval x₀ (F i₀ j₀) := hji.symm ▸ hle_x₀
        have hji_x : eval x (F i ji) ≤ eval x (F i₀ j₀) :=
          (horder_const θ hx₀ hx (i, ji) (i₀, j₀)).1 hji_le
        exact (Finset.inf'_le (fun j ↦ eval x (F i j)) (Finset.mem_univ ji)).trans hji_x
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i₀))
        refine Finset.le_inf' _ _ fun j _ ↦ ?_
        have hle_x₀ : eval x₀ (F i₀ j₀) ≤ eval x₀ (F i₀ j) :=
          hj₀ ▸ Finset.inf'_le (fun j ↦ eval x₀ (F i₀ j)) (Finset.mem_univ j)
        exact (horder_const θ hx₀ hx (i₀, j₀) (i₀, j)).1 hle_x₀
    · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  choose g hg using hpiece_eq
  exact ⟨hmax.continuous, pairs.card, P, g, hP_deg, hg⟩

/-- Every max-definable function is a semialgebraic spline. -/
theorem IsMaxDefinable.isSemialgebraicSpline {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMaxDefinable f) : IsSemialgebraicSpline f :=
  let ⟨_, _, hrep⟩ := (isMaxDefinable_iff_exists_hasMaxMinPolyRep f).1 hf
  hrep.isSemialgebraicSpline

end SplinesAndMaxDefinable

/-! ### 4. Canonical Pierce–Birkhoff Conjecture and Base-Case Witnesses -/

section PierceBirkhoffConjecture

/-- The **Pierce–Birkhoff conjecture in dimension `n`** (Birkhoff–Pierce 1956, Henriksen–Isbell
1962): every continuous piecewise-polynomial function (`IsSemialgebraicSpline`) on `Fin n → ℝ`
admits a finite max-of-min polynomial representation `HasMaxMinPolyRep p p' f`. -/
def PierceBirkhoffConjectureAt (n : ℕ) : Prop :=
  ∀ f : (Fin n → ℝ) → ℝ, IsSemialgebraicSpline f → ∃ p p', HasMaxMinPolyRep p p' f

theorem pierceBirkhoffConjectureAt_def (n : ℕ) :
    PierceBirkhoffConjectureAt n ↔
      ∀ f : (Fin n → ℝ) → ℝ, IsSemialgebraicSpline f → ∃ p p', HasMaxMinPolyRep p p' f :=
  Iff.rfl

@[simp, grind =]
theorem pierceBirkhoffConjectureAt_iff (n : ℕ) :
    PierceBirkhoffConjectureAt n ↔
      ∀ f : (Fin n → ℝ) → ℝ, IsSemialgebraicSpline f → ∃ p p', HasMaxMinPolyRep p p' f :=
  Iff.rfl

/-- Equivalent formulation of `PierceBirkhoffConjectureAt n` in terms of `IsMaxDefinable`. -/
theorem pierceBirkhoffConjectureAt_iff_isMaxDefinable (n : ℕ) :
    PierceBirkhoffConjectureAt n ↔
      ∀ f : (Fin n → ℝ) → ℝ, IsSemialgebraicSpline f → IsMaxDefinable f := by
  simp only [PierceBirkhoffConjectureAt, isMaxDefinable_iff_exists_hasMaxMinPolyRep]

/-- **The Pierce–Birkhoff conjecture** (Birkhoff–Pierce 1956, Henriksen–Isbell 1962; proved for
`n ≤ 2` by Mahé 1984 and studied via real spectra by Madden 1989; open for `n ≥ 3`): every
continuous piecewise-polynomial function on `ℝⁿ` is expressible as a finite `max` of finite `min`s
of polynomials. -/
def PierceBirkhoffConjecture : Prop :=
  ∀ n : ℕ, PierceBirkhoffConjectureAt n

theorem pierceBirkhoffConjecture_def :
    PierceBirkhoffConjecture ↔ ∀ n : ℕ, PierceBirkhoffConjectureAt n :=
  Iff.rfl

@[simp, grind =]
theorem pierceBirkhoffConjecture_iff :
    PierceBirkhoffConjecture ↔ ∀ n : ℕ, PierceBirkhoffConjectureAt n :=
  Iff.rfl

/-- Equivalent `IsMaxDefinable` formulation of the global Pierce–Birkhoff conjecture. -/
theorem pierceBirkhoffConjecture_iff_isMaxDefinable :
    PierceBirkhoffConjecture ↔
      ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), IsSemialgebraicSpline f → IsMaxDefinable f := by
  simp only [PierceBirkhoffConjecture, pierceBirkhoffConjectureAt_iff_isMaxDefinable]

/-- **Unconditional base case (`n = 0`)**: `PierceBirkhoffConjectureAt 0` holds under standard Lean
axioms because `Fin 0 → ℝ` is a singleton, making every function constant. -/
theorem pierceBirkhoffConjectureAt_zero : PierceBirkhoffConjectureAt 0 := by
  intro f _
  have hf_const : IsMaxDefinable f := by
    have heq : f = fun _ : Fin 0 → ℝ ↦ f default := funext fun x ↦ by
      rw [Subsingleton.elim x default]
    rw [heq]
    exact IsMaxDefinable.const (f default)
  exact (isMaxDefinable_iff_exists_hasMaxMinPolyRep f).1 hf_const

/-- Positive witness in `Fin 1 → ℝ`: `x ↦ |x 0|` is max-definable. -/
theorem isMaxDefinable_abs_coord_fin_one :
    IsMaxDefinable (fun x : Fin 1 → ℝ ↦ |x 0|) := by
  have heq : (fun x : Fin 1 → ℝ ↦ |x 0|) = fun x ↦ max (x 0) (-x 0) := by
    ext x; exact abs_eq_max_neg
  rw [heq]
  exact (IsMaxDefinable.coord 0).max (IsMaxDefinable.coord 0).neg

/-- Positive witness in `Fin 1 → ℝ`: `x ↦ |x 0|` admits a `(2, 1)`-max-min polynomial
representation. -/
theorem hasMaxMinPolyRep_abs_coord_fin_one :
    HasMaxMinPolyRep 2 1 (fun x : Fin 1 → ℝ ↦ |x 0|) := by
  refine ⟨by decide, le_rfl, ![fun _ ↦ X 0, fun _ ↦ -X 0], fun x ↦ ?_⟩
  have heq : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin 1 ↦
        eval x ((![fun _ ↦ X 0, fun _ ↦ -X 0] : Fin 2 → Fin 1 → MvPolynomial (Fin 1) ℝ) i j)) =
      max (x 0) (-x 0) := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans (by simp)
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans (by simp)
    · refine le_trans (le_of_eq (by simp)) (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    · refine le_trans (le_of_eq (by simp)) (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
  dsimp only
  rw [heq, abs_eq_max_neg]

/-- Positive witness in `Fin 1 → ℝ`: `x ↦ |x 0|` is a hyperplane semialgebraic spline. -/
theorem isSemialgebraicSpline_abs_coord_fin_one :
    IsSemialgebraicSpline (fun x : Fin 1 → ℝ ↦ |x 0|) :=
  isMaxDefinable_abs_coord_fin_one.isSemialgebraicSpline

/-- Negative witness in `Fin 1 → ℝ`: the Heaviside step function fails continuity and hence is
neither a semialgebraic spline nor max-definable. -/
theorem not_isSemialgebraicSpline_heaviside_fin_one :
    ¬ IsSemialgebraicSpline (fun x : Fin 1 → ℝ ↦ if 0 ≤ x 0 then (1 : ℝ) else 0) := by
  refine not_isSemialgebraicSpline_of_not_continuous fun hc ↦ ?_
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ -(1 : ℝ) / (k + 1 : ℝ)
  have hu_tend : Tendsto u atTop (𝓝 (0 : Fin 1 → ℝ)) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [u, neg_div] using hdiv.neg
  have hfu : ∀ k, (if 0 ≤ u k 0 then (1 : ℝ) else 0) = 0 := fun k ↦ by
    have hneg : u k 0 < 0 := by
      dsimp [u]
      have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      linarith [div_pos zero_lt_one hpos,
        show -(1 : ℝ) / (k + 1 : ℝ) = -(1 / (k + 1 : ℝ)) from by ring]
    simp [not_le.mpr hneg]
  have hlim := (hc.tendsto 0).comp hu_tend
  simp only [Function.comp_def, hfu, Pi.zero_apply, le_refl, ↓reduceIte] at hlim
  exact zero_ne_one (tendsto_const_nhds_iff.mp hlim)

/-- Negative witness in `Fin 1 → ℝ`: the Heaviside step function is not max-definable. -/
theorem not_isMaxDefinable_heaviside_fin_one :
    ¬ IsMaxDefinable (fun x : Fin 1 → ℝ ↦ if 0 ≤ x 0 then (1 : ℝ) else 0) :=
  fun h ↦ not_isSemialgebraicSpline_heaviside_fin_one h.isSemialgebraicSpline

/-- Concrete `Fin 1 → ℝ` chamber-count and chamber-closure witness for `P = ![X 0 - 1, X 0 + 1]`:
the chamber count is `3 ≤ 2 * (2 * 1 + 2) ^ 1 = 8`, and the closures of its chambers cover `ℝ¹`. -/
theorem chamberPiece_witness_fin_one :
    let P : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C 1, X 0 + C 1]
    (@Finset.filter (Fin 2 → SignType) (IsChamberPiece P) (Classical.decPred _)
      Finset.univ).card ≤ 8 ∧
      (⋃ θ ∈ {θ : Fin 2 → SignType | IsChamberPiece P θ}, _root_.closure (signPiece P θ)) =
        Set.univ := by
  classical
  intro P
  have hP : ∀ i, P i ≠ 0 := fun i ↦ by
    fin_cases i
    · intro h
      have := congrArg (eval (fun _ ↦ 0)) h
      norm_num [P] at this
    · intro h
      have := congrArg (eval (fun _ ↦ 0)) h
      norm_num [P] at this
  have hdeg : ∀ i, (P i).totalDegree ≤ 1 := fun i ↦ by
    fin_cases i
    · exact (totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X (0 : Fin 1)).le
        (by simp))
    · exact (totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X (0 : Fin 1)).le
        (by simp))
  refine ⟨?_, biUnion_closure_chamber_eq_univ P⟩
  simpa using card_chamberPiece_le_two_mul_add_two_pow P hP hdeg

end PierceBirkhoffConjecture

end RealAlgebraic
