module

public import PaperLib.Combinatorics.CentralSet.PartialSemigroup
public import PaperLib.Dynamics.Ergodic.UltrafilterWeakLimit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Order.Filter.Ultrafilter.Basic

import PaperLib.Dynamics.Ergodic.ProjectionMeasureVanishing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Polynomial WOT Ultrafilter Projections along Idempotents

This module develops bounded-degree multivariate integer polynomials with vanishing constant term,
their shift-difference degree reduction, ultrafilter iterated-limit transfer along idempotents in
adequate partial semigroups, and the inductive proof that weak-operator-topology (WOT) ultrafilter
limits of polynomial unitary actions along idempotent ultrafilters in
`Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ)` are orthogonal projections closed under
differences of fixed polynomials, proved under standard Lean axioms.

## Main definitions

- `PaperLib.MvPolynomial.zeroConstTotalDegLe`, `PaperLib.MvPolynomial.zeroConstTotalDegLeRank`,
  `PaperLib.MvPolynomial.zeroConstTotalDegLeEquiv`: the additive subgroup of
  `MvPolynomial (Fin d) ℤ` consisting of polynomials with vanishing constant term and total degree
  at most `D`, together with its finite-rank free abelian isomorphism.
- `PaperLib.MvPolynomial.shiftDiffPoly`: the shift-difference polynomial
  `Q(y + ·) - Q(y) - Q(·)`.
- `PaperLib.Dynamics.polyWotIPLim`: WOT ultrafilter limit of polynomial unitary operators along
  `q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)`.

## Main results

- `PaperLib.MvPolynomial.mem_zeroConstTotalDegLe`,
  `PaperLib.MvPolynomial.eval_shiftDiffPoly`,
  `PaperLib.MvPolynomial.eval_zero_shiftDiffPoly`,
  `PaperLib.MvPolynomial.shiftDiffPoly_totalDegree_le`: evaluation and degree-reduction lemmas.
- `PaperLib.Dynamics.tendsto_of_pmul_eq_some`,
  `PaperLib.Dynamics.wotIPLim_idem_of_tendsto_norm_comp_sub`: ultrafilter iterated-limit
  principle and WOT idempotence criterion along idempotent ultrafilters.
- `PaperLib.Dynamics.norm_polyWotIPLim_le`, `PaperLib.Dynamics.polyWotIPLim_commute`,
  `PaperLib.Dynamics.polyWotIPLim_sub_fix`,
  `PaperLib.Dynamics.polyWotIPLim_isStarProjection_and_sub`: inductive orthogonal projection
  theorem for polynomial WOT ultrafilter limits along idempotents.

## References

* V. Bergelson, H. Furstenberg, and R. McCutcheon, *IP-sets and polynomial recurrence*, Ergodic
  Theory Dynam. Systems **16** (1996), no. 5, 963–974, doi:10.1017/S0143385700010142.

## Tags

ergodic theory, polynomial recurrence, WOT limit, orthogonal projection, idempotent ultrafilter
-/

public section

namespace PaperLib.MvPolynomial

open scoped BigOperators
open _root_.MvPolynomial

section ZeroConstBoundedDegree

/-- The additive subgroup of `MvPolynomial (Fin d) ℤ` consisting of polynomials `Q` satisfying
`Q(0) = 0` and `Q.totalDegree ≤ D`. -/
@[expose] def zeroConstTotalDegLe (d D : ℕ) : AddSubgroup (MvPolynomial (Fin d) ℤ) where
  carrier := {Q : MvPolynomial (Fin d) ℤ | MvPolynomial.eval 0 Q = 0 ∧ Q.totalDegree ≤ D}
  zero_mem' := ⟨map_zero _, by simp⟩
  add_mem' {a b} ha hb :=
    ⟨by rw [map_add, ha.1, hb.1, add_zero],
      (MvPolynomial.totalDegree_add a b).trans (max_le ha.2 hb.2)⟩
  neg_mem' {a} ha :=
    ⟨by rw [map_neg, ha.1, neg_zero], by rw [MvPolynomial.totalDegree_neg]; exact ha.2⟩

/-- Definitional carrier formula for `PaperLib.MvPolynomial.zeroConstTotalDegLe`. -/
theorem zeroConstTotalDegLe_def (d D : ℕ) :
    (zeroConstTotalDegLe d D : Set (MvPolynomial (Fin d) ℤ)) =
      {Q : MvPolynomial (Fin d) ℤ | MvPolynomial.eval 0 Q = 0 ∧ Q.totalDegree ≤ D} := rfl

/-- Membership characterization for `PaperLib.MvPolynomial.zeroConstTotalDegLe`. -/
theorem mem_zeroConstTotalDegLe {d D : ℕ} {Q : MvPolynomial (Fin d) ℤ} :
    Q ∈ zeroConstTotalDegLe d D ↔ MvPolynomial.eval 0 Q = 0 ∧ Q.totalDegree ≤ D :=
  Iff.rfl

/-- Monotonicity of `PaperLib.MvPolynomial.zeroConstTotalDegLe` in the degree bound `D`. -/
@[gcongr]
theorem zeroConstTotalDegLe_mono {d D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    zeroConstTotalDegLe d D₁ ≤ zeroConstTotalDegLe d D₂ :=
  fun _ hQ ↦ ⟨hQ.1, hQ.2.trans h⟩

/-- Number of nonzero multi-indices in `Fin d → ℕ` of total degree at most `D`. -/
@[expose] def zeroConstTotalDegLeRank (d D : ℕ) : ℕ :=
  Fintype.card {f : Fin d → Fin (D + 1) // f ≠ 0 ∧ ∑ i : Fin d, (f i : ℕ) ≤ D}

/-- Definitional formula for `PaperLib.MvPolynomial.zeroConstTotalDegLeRank`. -/
theorem zeroConstTotalDegLeRank_def (d D : ℕ) :
    zeroConstTotalDegLeRank d D =
      Fintype.card {f : Fin d → Fin (D + 1) // f ≠ 0 ∧ ∑ i : Fin d, (f i : ℕ) ≤ D} := rfl

private abbrev ZeroConstIdx (d D : ℕ) : Type :=
  {f : Fin d → Fin (D + 1) // f ≠ 0 ∧ ∑ i : Fin d, (f i : ℕ) ≤ D}

private noncomputable def monomOfIdx {d D : ℕ} (α : ZeroConstIdx d D) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k ↦ (α.1 k : ℕ))

private lemma monomOfIdx_apply {d D : ℕ} (α : ZeroConstIdx d D) (k : Fin d) :
    monomOfIdx α k = (α.1 k : ℕ) :=
  rfl

private lemma monomOfIdx_injective {d D : ℕ} :
    Function.Injective (monomOfIdx (d := d) (D := D)) := by
  intro α β h
  ext k
  have hk := congrArg (fun m : Fin d →₀ ℕ ↦ m k) h
  simpa only [monomOfIdx_apply, Fin.val_eq_val] using hk

private lemma monomOfIdx_ne_zero {d D : ℕ} (α : ZeroConstIdx d D) : monomOfIdx α ≠ 0 := by
  intro h0
  apply α.2.1
  ext k
  have hk := congrArg (fun m : Fin d →₀ ℕ ↦ m k) h0
  simpa only [monomOfIdx_apply, Finsupp.coe_zero, Pi.zero_apply, Fin.val_zero] using hk

private lemma monomOfIdx_sum_le {d D : ℕ} (α : ZeroConstIdx d D) :
    (monomOfIdx α).sum (fun _ e ↦ e) ≤ D := by
  rw [Finsupp.sum_fintype (monomOfIdx α) _ (fun _ ↦ rfl)]
  simpa only [monomOfIdx_apply] using α.2.2

private lemma exists_idx_of_mem_support {d D : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hQ : Q ∈ zeroConstTotalDegLe d D) {m : Fin d →₀ ℕ} (hm : m ∈ Q.support) :
    ∃ α : ZeroConstIdx d D, monomOfIdx α = m := by
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    have hc : Q.coeff 0 = 0 := by
      simpa only [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hQ.1
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  have hsum : ∑ i : Fin d, m i ≤ D := by
    have hle := (MvPolynomial.le_totalDegree hm).trans hQ.2
    rwa [Finsupp.sum_fintype m _ (fun _ ↦ rfl)] at hle
  let f : Fin d → Fin (D + 1) := fun i ↦
    ⟨m i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j ↦ m j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum)⟩
  have hf0 : f ≠ 0 := by
    intro h0
    apply hm0
    ext i
    have hi := congrArg (fun g : Fin d → Fin (D + 1) ↦ (g i : ℕ)) h0
    simpa only [f, Pi.zero_apply, Fin.val_zero, Finsupp.coe_zero] using hi
  have hf_sum : ∑ i : Fin d, (f i : ℕ) ≤ D := hsum
  refine ⟨⟨f, hf0, hf_sum⟩, ?_⟩
  ext i
  rfl

private noncomputable def zeroConstTotalDegLeIdxEquiv (d D : ℕ) :
    zeroConstTotalDegLe d D ≃+ (ZeroConstIdx d D → ℤ) where
  toFun Q α := Q.1.coeff (monomOfIdx α)
  invFun v :=
    ⟨∑ α : ZeroConstIdx d D, MvPolynomial.monomial (monomOfIdx α) (v α), by
      refine ⟨?_, ?_⟩
      · rw [map_sum]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (monomOfIdx_ne_zero α)
      · refine MvPolynomial.totalDegree_finsetSum_le fun α _ ↦ ?_
        exact (MvPolynomial.totalDegree_monomial_le (monomOfIdx α) (v α)).trans
          (monomOfIdx_sum_le α)⟩
  left_inv Q := by
    apply Subtype.ext
    ext m
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ Q.1.support
    · obtain ⟨α₀, hα₀⟩ := exists_idx_of_mem_support Q.2 hm
      rw [Finset.sum_eq_single α₀]
      · simp [hα₀]
      · intro β _ hβα
        have hne : monomOfIdx β ≠ m := fun h ↦ hβα (monomOfIdx_injective (h.trans hα₀.symm))
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ α₀))
    · have hc0 : Q.1.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [hc0]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      split_ifs with h
      · rw [h, hc0]
      · rfl
  right_inv v := by
    ext α₀
    change (∑ α : ZeroConstIdx d D, MvPolynomial.monomial (monomOfIdx α) (v α)).coeff
      (monomOfIdx α₀) = v α₀
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α₀]
    · simp
    · intro β _ hβα
      have hne : monomOfIdx β ≠ monomOfIdx α₀ := fun h ↦ hβα (monomOfIdx_injective h)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α₀))
  map_add' Q₁ Q₂ := by
    ext α
    change (Q₁.1 + Q₂.1).coeff (monomOfIdx α) = _
    simp [AddMonoidAlgebra.coeff_add]

/-- Canonical group isomorphism between `PaperLib.MvPolynomial.zeroConstTotalDegLe d D` and
`Fin (PaperLib.MvPolynomial.zeroConstTotalDegLeRank d D) → ℤ`. -/
noncomputable def zeroConstTotalDegLeEquiv (d D : ℕ) :
    zeroConstTotalDegLe d D ≃+ (Fin (zeroConstTotalDegLeRank d D) → ℤ) :=
  let e : ZeroConstIdx d D ≃ Fin (zeroConstTotalDegLeRank d D) :=
    Fintype.equivFin (ZeroConstIdx d D)
  (zeroConstTotalDegLeIdxEquiv d D).trans
    { toFun := fun v i ↦ v (e.symm i)
      invFun := fun w α ↦ w (e α)
      left_inv := fun v ↦ by ext α; simp
      right_inv := fun w ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl }

end ZeroConstBoundedDegree

section ShiftDifference

/-- The shift-difference polynomial `Q(y + X) - Q(y) - Q(X)` in `MvPolynomial (Fin d) ℤ`. -/
@[expose] noncomputable def shiftDiffPoly {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (y : Fin d → ℤ) :
    MvPolynomial (Fin d) ℤ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (y i) + MvPolynomial.X i) Q -
    MvPolynomial.C (MvPolynomial.eval y Q) - Q

/-- Definitional expansion of `PaperLib.MvPolynomial.shiftDiffPoly`. -/
theorem shiftDiffPoly_def {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (y : Fin d → ℤ) :
    shiftDiffPoly Q y =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.C (y i) + MvPolynomial.X i) Q -
        MvPolynomial.C (MvPolynomial.eval y Q) - Q := rfl

/-- The shift difference of the zero polynomial vanishes identically. -/
@[simp]
theorem shiftDiffPoly_zero_left {d : ℕ} (y : Fin d → ℤ) :
    shiftDiffPoly (0 : MvPolynomial (Fin d) ℤ) y = 0 := by
  rw [shiftDiffPoly_def, map_zero, map_zero, MvPolynomial.C_0, sub_zero, sub_zero]

/-- The shift difference of any coordinate variable `MvPolynomial.X i` vanishes identically. -/
@[simp]
theorem shiftDiffPoly_X {d : ℕ} (i : Fin d) (y : Fin d → ℤ) :
    shiftDiffPoly (MvPolynomial.X i) y = 0 := by
  rw [shiftDiffPoly_def, MvPolynomial.aeval_X, MvPolynomial.eval_X]
  ring

/-- Evaluation of `PaperLib.MvPolynomial.shiftDiffPoly Q y` at `z` equals
`Q(y + z) - Q(y) - Q(z)`. -/
theorem eval_shiftDiffPoly {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (y z : Fin d → ℤ) :
    MvPolynomial.eval z (shiftDiffPoly Q y) =
      MvPolynomial.eval (y + z) Q - MvPolynomial.eval y Q - MvPolynomial.eval z Q := by
  let f : Fin d → MvPolynomial (Fin d) ℤ := fun i ↦ MvPolynomial.C (y i) + MvPolynomial.X i
  have haeval : MvPolynomial.eval z (MvPolynomial.aeval f Q) = MvPolynomial.eval (y + z) Q := by
    have hcomp :
        (MvPolynomial.aeval z).comp (MvPolynomial.aeval f) = MvPolynomial.aeval (y + z) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp [f]
    have hpt := AlgHom.congr_fun hcomp Q
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using hpt
  rw [shiftDiffPoly_def, map_sub, map_sub, haeval, MvPolynomial.eval_C]

/-- If `Q` has zero constant term (`Q(0) = 0`), then `PaperLib.MvPolynomial.shiftDiffPoly Q y`
also has zero constant term for every shift `y`. -/
theorem eval_zero_shiftDiffPoly {d : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hQ0 : MvPolynomial.eval 0 Q = 0) (y : Fin d → ℤ) :
    MvPolynomial.eval 0 (shiftDiffPoly Q y) = 0 := by
  rw [eval_shiftDiffPoly, add_zero, hQ0, sub_self, sub_zero]

private lemma shiftDiff_monomial_aux {d : ℕ} (y : Fin d → ℤ) :
    ∀ (k : ℕ) (m : Fin d →₀ ℕ), m.sum (fun _ e ↦ e) = k →
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (y i) + MvPolynomial.X i)
        (MvPolynomial.monomial m (1 : ℤ))).totalDegree ≤ k ∧
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (y i) + MvPolynomial.X i)
        (MvPolynomial.monomial m (1 : ℤ)) - MvPolynomial.monomial m (1 : ℤ)).totalDegree ≤
          k - 1 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      ext i
      have hsum : m.sum (fun _ e ↦ e) = ∑ j : Fin d, m j :=
        Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)
      have hi : m i ≤ ∑ j : Fin d, m j :=
        Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hm0
    simp
  | succ n ih =>
    intro m hm
    have hm_ne : m ≠ 0 := by
      intro h0
      subst h0
      simp at hm
    obtain ⟨i, hi_ne⟩ := Finsupp.ne_iff.mp hm_ne
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi_ne
    let m' : Fin d →₀ ℕ := m - Finsupp.single i 1
    have hm_eq : m = m' + Finsupp.single i 1 := by
      ext j
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have hm'_sum : m'.sum (fun _ e ↦ e) = n := by
      have hs : m.sum (fun _ e ↦ e) = m'.sum (fun _ e ↦ e) + 1 := by
        rw [hm_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      omega
    obtain ⟨ihA, ihB⟩ := ih m' hm'_sum
    have hmon : MvPolynomial.monomial m (1 : ℤ) =
        MvPolynomial.monomial m' (1 : ℤ) * MvPolynomial.X i := by
      conv_lhs => rw [hm_eq]
      simpa only [pow_one] using
        (MvPolynomial.monomial_add_single (s := m') (n := i) (e := 1) (a := (1 : ℤ)))
    let f : Fin d → MvPolynomial (Fin d) ℤ := fun j ↦ MvPolynomial.C (y j) + MvPolynomial.X j
    let A' := MvPolynomial.aeval f (MvPolynomial.monomial m' (1 : ℤ))
    let B' := MvPolynomial.monomial m' (1 : ℤ)
    have hCX : (MvPolynomial.C (y i) + MvPolynomial.X i : MvPolynomial (Fin d) ℤ).totalDegree ≤
        1 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one)
          (by rw [MvPolynomial.totalDegree_X]))
    have hC_deg : (MvPolynomial.C (y i) : MvPolynomial (Fin d) ℤ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hX_deg : (MvPolynomial.X i : MvPolynomial (Fin d) ℤ).totalDegree = 1 :=
      MvPolynomial.totalDegree_X _
    have hA : (MvPolynomial.aeval f (MvPolynomial.monomial m (1 : ℤ))).totalDegree ≤ n + 1 := by
      rw [hmon, map_mul, MvPolynomial.aeval_X]
      calc
        (A' * (MvPolynomial.C (y i) + MvPolynomial.X i)).totalDegree
            ≤ A'.totalDegree + (MvPolynomial.C (y i) + MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ n + 1 := Nat.add_le_add ihA hCX
    refine ⟨hA, ?_⟩
    have hdiff : MvPolynomial.aeval f (MvPolynomial.monomial m (1 : ℤ)) -
        MvPolynomial.monomial m (1 : ℤ) =
        MvPolynomial.X i * (A' - B') + MvPolynomial.C (y i) * A' := by
      rw [hmon, map_mul, MvPolynomial.aeval_X]
      change A' * (MvPolynomial.C (y i) + MvPolynomial.X i) - B' * MvPolynomial.X i = _
      ring
    rw [hdiff, Nat.add_sub_cancel]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · have hm'0 : m' = 0 := by
          ext j
          have hsum' : m'.sum (fun _ e ↦ e) = ∑ r : Fin d, m' r :=
            Finsupp.sum_fintype m' (fun _ e ↦ e) (fun _ ↦ rfl)
          have hj : m' j ≤ ∑ r : Fin d, m' r :=
            Finset.single_le_sum (f := fun r ↦ m' r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        have hAB0 : A' - B' = 0 := by
          simp [A', B', hm'0]
        simp [hAB0]
      · calc
          (MvPolynomial.X i * (A' - B')).totalDegree
              ≤ (MvPolynomial.X i : MvPolynomial (Fin d) ℤ).totalDegree + (A' - B').totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + (n - 1) := Nat.add_le_add hX_deg.le ihB
          _ = n := by omega
    · calc
        (MvPolynomial.C (y i) * A').totalDegree
            ≤ (MvPolynomial.C (y i) : MvPolynomial (Fin d) ℤ).totalDegree + A'.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + n := Nat.add_le_add hC_deg.le ihA
        _ = n := zero_add n

/-- If `Q.totalDegree ≤ D + 1`, then `(MvPolynomial.shiftDiffPoly Q y).totalDegree ≤ D` for every
shift `y`. -/
theorem shiftDiffPoly_totalDegree_le {d D : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hdeg : Q.totalDegree ≤ D + 1) (y : Fin d → ℤ) :
    (shiftDiffPoly Q y).totalDegree ≤ D := by
  let f : Fin d → MvPolynomial (Fin d) ℤ := fun i ↦ MvPolynomial.C (y i) + MvPolynomial.X i
  have hrew : shiftDiffPoly Q y =
      (MvPolynomial.aeval f Q - Q) - MvPolynomial.C (MvPolynomial.eval y Q) := by
    rw [shiftDiffPoly_def]
    ring
  rw [hrew]
  refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
  have hsum : MvPolynomial.aeval f Q - Q =
      ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
        (MvPolynomial.aeval f (MvPolynomial.monomial m (1 : ℤ)) -
          MvPolynomial.monomial m (1 : ℤ)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : MvPolynomial.monomial m (Q.coeff m) =
        MvPolynomial.C (Q.coeff m) * MvPolynomial.monomial m (1 : ℤ) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm1, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_sub]
  rw [hsum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  have hm_deg : m.sum (fun _ e ↦ e) ≤ D + 1 := (MvPolynomial.le_totalDegree hm).trans hdeg
  have haux := (shiftDiff_monomial_aux y (m.sum fun _ e ↦ e) m rfl).2
  calc
    (MvPolynomial.C (Q.coeff m) * (MvPolynomial.aeval f (MvPolynomial.monomial m (1 : ℤ)) -
        MvPolynomial.monomial m (1 : ℤ))).totalDegree
        ≤ (MvPolynomial.C (Q.coeff m) : MvPolynomial (Fin d) ℤ).totalDegree +
            (MvPolynomial.aeval f (MvPolynomial.monomial m (1 : ℤ)) -
              MvPolynomial.monomial m (1 : ℤ)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (m.sum (fun _ e ↦ e) - 1) := by
      rw [MvPolynomial.totalDegree_C]
      exact Nat.add_le_add_left haux 0
    _ ≤ D := by omega

end ShiftDifference

end PaperLib.MvPolynomial

namespace PaperLib.Dynamics

open Filter PaperLib Topology
open _root_.MvPolynomial (eval)
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open scoped Hindman.UltrafilterPartialSemigroup

section UltrafilterIteratedLimit

/-- Iterated limit principle along an idempotent ultrafilter `q` (`pmul q q = some q`): if
`f (δ · τ)` converges along `τ → q` to `L δ` for `δ ∈ S₀ ∈ q`, and `L δ → L₀` along `δ → q`,
then `f → L₀` along `q`. -/
theorem tendsto_of_pmul_eq_some {S : Type*} [PartialSemigroup S] {q : Ultrafilter S}
    (hq_idem : PartialSemigroup.pmul q q = some q) {f : S → ℂ} {S₀ : Set S} (hS₀ : S₀ ∈ q)
    {L : S → ℂ} {L₀ z₀ : ℂ}
    (hinner : ∀ δ ∈ S₀, Filter.Tendsto (fun τ ↦
      @dite _ (τ ∈ PartialSemigroup.phi δ) (Classical.propDecidable _)
        (fun h ↦ f (PartialSemigroup.pmulOfMemPhi h)) (fun _ ↦ z₀))
      q (𝓝 (L δ)))
    (houter : Filter.Tendsto L q (𝓝 L₀)) :
    Filter.Tendsto f q (𝓝 L₀) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  change {γ : S | dist (f γ) L₀ < ε} ∈ q
  rw [Hindman.UltrafilterPartialSemigroup.mem_of_pmul_eq_some hq_idem]
  have hphi_q : {δ : S | PartialSemigroup.phi δ ∈ q} ∈ q := by
    rw [← Hindman.UltrafilterPartialSemigroup.pmul_isSome_iff q q, hq_idem]
    rfl
  have hL_q : {δ : S | dist (L δ) L₀ < ε / 2} ∈ q :=
    (Metric.tendsto_nhds.mp houter) (ε / 2) (half_pos hε)
  refine Filter.mem_of_superset (Filter.inter_mem hS₀ (Filter.inter_mem hphi_q hL_q)) ?_
  rintro δ ⟨hδS₀, hδphi, hδL⟩
  have hτ_inner : {τ : S | dist (if h : τ ∈ PartialSemigroup.phi δ then
      f (PartialSemigroup.pmulOfMemPhi h) else z₀) (L δ) < ε / 2} ∈ q :=
    (Metric.tendsto_nhds.mp (hinner δ hδS₀)) (ε / 2) (half_pos hε)
  refine Filter.mem_of_superset (Filter.inter_mem hτ_inner hδphi) ?_
  rintro τ ⟨hτ1, hτphi⟩
  refine ⟨hτphi, ?_⟩
  have hτ1' : dist (f (PartialSemigroup.pmulOfMemPhi hτphi)) (L δ) < ε / 2 := by
    dsimp only [Set.mem_ofPred_eq] at hτ1
    split_ifs at hτ1
    exact hτ1
  exact ((dist_triangle _ (L δ) L₀).trans_lt (add_lt_add hτ1' hδL)).trans_eq (add_halves ε)

/-- WOT idempotence criterion along an idempotent ultrafilter `q`: if `V : S → (H →L[ℂ] H)` is a
family of contractions such that `‖V (δ · τ) h₀ - V δ (V τ h₀)‖ → 0` along `τ → q` for all `δ` in
some `S₀ ∈ q`, then `wotIPLim q V (wotIPLim q V h₀) = wotIPLim q V h₀`. -/
theorem wotIPLim_idem_of_tendsto_norm_comp_sub {S H : Type*} [PartialSemigroup S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {q : Ultrafilter S}
    (hq_idem : PartialSemigroup.pmul q q = some q) {V : S → (H →L[ℂ] H)}
    (hnorm : ∀ a, ‖V a‖ ≤ 1) (h₀ : H)
    (happrox : ∃ S₀ ∈ q, ∀ δ ∈ S₀, Filter.Tendsto (fun τ ↦
      @dite _ (τ ∈ PartialSemigroup.phi δ) (Classical.propDecidable _)
        (fun h ↦ ‖V (PartialSemigroup.pmulOfMemPhi h) h₀ - V δ (V τ h₀)‖) (fun _ ↦ (0 : ℝ)))
      q (𝓝 0)) :
    wotIPLim q V (wotIPLim q V h₀) = wotIPLim q V h₀ := by
  classical
  rcases happrox with ⟨S₀, hS₀, hS₀_tend⟩
  have hbdd : ∃ C : ℝ, ∀ a, ‖V a‖ ≤ C := ⟨1, hnorm⟩
  have hphi_q : {δ : S | PartialSemigroup.phi δ ∈ q} ∈ q := by
    rw [← Hindman.UltrafilterPartialSemigroup.pmul_isSome_iff q q, hq_idem]
    rfl
  refine ext_inner_right ℂ fun y ↦ ?_
  have h1 := tendsto_inner_wotIPLim q hbdd h₀ y
  have houter := tendsto_inner_wotIPLim q hbdd (wotIPLim q V h₀) y
  have hinner : ∀ δ ∈ S₀ ∩ {δ : S | PartialSemigroup.phi δ ∈ q}, Filter.Tendsto (fun τ ↦
      if h : τ ∈ PartialSemigroup.phi δ then
        ⟪V (PartialSemigroup.pmulOfMemPhi h) h₀, y⟫_ℂ else 0)
      q (𝓝 ⟪V δ (wotIPLim q V h₀), y⟫_ℂ) := by
    rintro δ ⟨hδS₀, hδphi⟩
    have hVδ : Filter.Tendsto (fun τ ↦ ⟪V δ (V τ h₀), y⟫_ℂ) q
        (𝓝 ⟪V δ (wotIPLim q V h₀), y⟫_ℂ) := by
      have ht := tendsto_inner_wotIPLim q hbdd h₀ ((ContinuousLinearMap.adjoint (V δ)) y)
      simpa only [ContinuousLinearMap.adjoint_inner_right] using ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    have η_pos : 0 < ε / (2 * (‖y‖ + 1)) := div_pos hε (by positivity)
    have hA : {τ : S | dist (if h : τ ∈ PartialSemigroup.phi δ then
        ‖V (PartialSemigroup.pmulOfMemPhi h) h₀ - V δ (V τ h₀)‖ else 0) 0 <
        ε / (2 * (‖y‖ + 1))} ∈ q :=
      (Metric.tendsto_nhds.mp (hS₀_tend δ hδS₀)) _ η_pos
    have hB : {τ : S | dist ⟪V δ (V τ h₀), y⟫_ℂ ⟪V δ (wotIPLim q V h₀), y⟫_ℂ < ε / 2} ∈ q :=
      (Metric.tendsto_nhds.mp hVδ) _ (half_pos hε)
    refine Filter.mem_of_superset (Filter.inter_mem hδphi (Filter.inter_mem hA hB)) ?_
    rintro τ ⟨hτphi, hτA, hτB⟩
    have hnorm_diff : ‖V (PartialSemigroup.pmulOfMemPhi hτphi) h₀ - V δ (V τ h₀)‖ <
        ε / (2 * (‖y‖ + 1)) := by
      dsimp only [Set.mem_ofPred_eq] at hτA
      split_ifs at hτA
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hτA
    have hinner_diff : ‖⟪V (PartialSemigroup.pmulOfMemPhi hτphi) h₀, y⟫_ℂ -
        ⟪V δ (V τ h₀), y⟫_ℂ‖ < ε / 2 := by
      rw [← inner_sub_left]
      calc
        ‖⟪V (PartialSemigroup.pmulOfMemPhi hτphi) h₀ - V δ (V τ h₀), y⟫_ℂ‖
            ≤ ‖V (PartialSemigroup.pmulOfMemPhi hτphi) h₀ - V δ (V τ h₀)‖ * ‖y‖ :=
          norm_inner_le_norm _ _
        _ ≤ (ε / (2 * (‖y‖ + 1))) * ‖y‖ := by gcongr
        _ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := by gcongr; linarith
        _ = ε / 2 := by
          have hpos : ‖y‖ + 1 ≠ 0 := by positivity
          field_simp [hpos]
    change dist (if h : τ ∈ PartialSemigroup.phi δ then
        ⟪V (PartialSemigroup.pmulOfMemPhi h) h₀, y⟫_ℂ else 0)
        ⟪V δ (wotIPLim q V h₀), y⟫_ℂ < ε
    split_ifs
    calc
      dist ⟪V (PartialSemigroup.pmulOfMemPhi hτphi) h₀, y⟫_ℂ ⟪V δ (wotIPLim q V h₀), y⟫_ℂ
          ≤ dist ⟪V (PartialSemigroup.pmulOfMemPhi hτphi) h₀, y⟫_ℂ ⟪V δ (V τ h₀), y⟫_ℂ +
              dist ⟪V δ (V τ h₀), y⟫_ℂ ⟪V δ (wotIPLim q V h₀), y⟫_ℂ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [Complex.dist_eq]
        exact add_lt_add hinner_diff hτB
      _ = ε := add_halves ε
  have h2 := tendsto_of_pmul_eq_some hq_idem (f := fun γ ↦ ⟪V γ h₀, y⟫_ℂ)
    (Filter.inter_mem hS₀ hphi_q) (z₀ := 0) hinner houter
  exact tendsto_nhds_unique h2 h1

end UltrafilterIteratedLimit

section PolynomialProjection

/-- The WOT ultrafilter limit `wotIPLim q (fun α ↦ U (-eval (n α) Q))` associated with a unitary
action `U : ℤ → (H →L[ℂ] H)`, an additive sequence `n : NonemptyFinset ℕ → (Fin d → ℤ)`, an
ultrafilter `q`, and a multivariate integer polynomial `Q`. -/
@[expose] noncomputable def polyWotIPLim {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : ℤ → (H →L[ℂ] H))
    (n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ))
    (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
    (Q : MvPolynomial (Fin d) ℤ) : H →L[ℂ] H :=
  wotIPLim q (fun α ↦ U (-MvPolynomial.eval (n α) Q))

/-- Definitional formula for `Dynamics.polyWotIPLim`. -/
theorem polyWotIPLim_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : ℤ → (H →L[ℂ] H))
    (n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ))
    (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
    (Q : MvPolynomial (Fin d) ℤ) :
    polyWotIPLim U n q Q = wotIPLim q (fun α ↦ U (-MvPolynomial.eval (n α) Q)) := rfl

private lemma opNorm_le_one_of_iso {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hiso : ∀ x : H, ‖T x‖ = ‖x‖) : ‖T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ by rw [hiso x, one_mul]

private def clmToLinearIsometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hiso : ∀ x : H, ‖T x‖ = ‖x‖) : H →ₗᵢ[ℂ] H where
  toLinearMap := T.toLinearMap
  norm_map' := hiso

private lemma inner_map_map_of_iso {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hiso : ∀ x : H, ‖T x‖ = ‖x‖) (x y : H) :
    ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  LinearIsometry.inner_map_map (clmToLinearIsometry T hiso) x y

/-- Contractive operator-norm bound `‖polyWotIPLim U n q Q‖ ≤ 1` when each `U m` is isometric. -/
theorem norm_polyWotIPLim_le {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : ℤ → (H →L[ℂ] H)} (hU_iso : ∀ m : ℤ, ∀ x : H, ‖U m x‖ = ‖x‖)
    (n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ))
    (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
    (Q : MvPolynomial (Fin d) ℤ) :
    ‖polyWotIPLim U n q Q‖ ≤ 1 := by
  rw [polyWotIPLim_def]
  exact norm_wotIPLim_le q (fun α ↦ opNorm_le_one_of_iso (hU_iso _)) zero_le_one

/-- Pairwise commutativity of `Dynamics.polyWotIPLim` operators when `U (a + b) = U a * U b`. -/
theorem polyWotIPLim_commute {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : ℤ → (H →L[ℂ] H)} (hU_add : ∀ a b : ℤ, U (a + b) = U a * U b)
    (n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ))
    (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
    (Q₁ Q₂ : MvPolynomial (Fin d) ℤ) :
    Commute (polyWotIPLim U n q Q₁) (polyWotIPLim U n q Q₂) := by
  rw [polyWotIPLim_def, polyWotIPLim_def]
  refine wotIPLim_commute q q fun α β ↦ ?_
  change U (-MvPolynomial.eval (n α) Q₁) * U (-MvPolynomial.eval (n β) Q₂) =
    U (-MvPolynomial.eval (n β) Q₂) * U (-MvPolynomial.eval (n α) Q₁)
  rw [← hU_add, ← hU_add, add_comm]

/-- Subgroup closure of fixed vectors for `Dynamics.polyWotIPLim`: if both `Q₁` and `Q₂` fix
`h`, then `Q₁ - Q₂` also fixes `h`. -/
theorem polyWotIPLim_sub_fix {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : ℤ → (H →L[ℂ] H)} (hU0 : U 0 = 1)
    (hU_add : ∀ a b : ℤ, U (a + b) = U a * U b)
    (hU_iso : ∀ m : ℤ, ∀ x : H, ‖U m x‖ = ‖x‖)
    (n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ))
    (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
    {Q₁ Q₂ : MvPolynomial (Fin d) ℤ} {h : H}
    (h₁ : polyWotIPLim U n q Q₁ h = h) (h₂ : polyWotIPLim U n q Q₂ h = h) :
    polyWotIPLim U n q (Q₁ - Q₂) h = h := by
  have hnorm : ∀ m : ℤ, ‖U m‖ ≤ 1 := fun m ↦ opNorm_le_one_of_iso (hU_iso m)
  have ht₁ := tendsto_norm_sub_self_of_wotIPLim_eq (fun α ↦ hnorm _)
    (polyWotIPLim_def U n q Q₁) h₁
  have ht₂ := tendsto_norm_sub_self_of_wotIPLim_eq (fun α ↦ hnorm _)
    (polyWotIPLim_def U n q Q₂) h₂
  have hbound : ∀ α,
      ‖U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h - h‖ ≤
        ‖U (-MvPolynomial.eval (n α) Q₁) h - h‖ +
          ‖U (-MvPolynomial.eval (n α) Q₂) h - h‖ := by
    intro α
    let a := MvPolynomial.eval (n α) Q₁
    let b := MvPolynomial.eval (n α) Q₂
    have heval : -MvPolynomial.eval (n α) (Q₁ - Q₂) = b + (-a) := by
      rw [map_sub]
      ring
    have hid : U (b + (-a)) h - h = U b (U (-a) h - h) + U b (h - U (-b) h) := by
      have h1 : U b (U (-a) h) = U (b + (-a)) h := by rw [hU_add]; rfl
      have h2 : U b (U (-b) h) = h := by
        calc
          U b (U (-b) h) = (U b * U (-b)) h := rfl
          _ = U (b + (-b)) h := by rw [hU_add]
          _ = U 0 h := by rw [add_neg_cancel]
          _ = h := by rw [hU0]; rfl
      rw [map_sub, map_sub, h1, h2]
      abel
    rw [heval, hid]
    calc
      ‖U b (U (-a) h - h) + U b (h - U (-b) h)‖
          ≤ ‖U b (U (-a) h - h)‖ + ‖U b (h - U (-b) h)‖ := norm_add_le _ _
      _ = ‖U (-a) h - h‖ + ‖h - U (-b) h‖ := by rw [hU_iso, hU_iso]
      _ = ‖U (-a) h - h‖ + ‖U (-b) h - h‖ := by rw [norm_sub_rev h (U (-b) h)]
  have ht_sub : Filter.Tendsto (fun α ↦ ‖U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h - h‖) q
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using ht₁.add ht₂) (fun _ ↦ norm_nonneg _) hbound
  refine ext_inner_right ℂ fun y ↦ ?_
  have hinner_sub : Filter.Tendsto
      (fun α ↦ ⟪U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h, y⟫_ℂ) q (𝓝 ⟪h, y⟫_ℂ) := by
    rw [Metric.tendsto_nhds] at ht_sub ⊢
    intro ε hε
    have η_pos : 0 < ε / (‖y‖ + 1) := div_pos hε (by positivity)
    refine Filter.mem_of_superset (ht_sub _ η_pos) fun α hα ↦ ?_
    have hα' : ‖U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h - h‖ < ε / (‖y‖ + 1) := by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hα
    change dist ⟪U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h, y⟫_ℂ ⟪h, y⟫_ℂ < ε
    rw [Complex.dist_eq, ← inner_sub_left]
    calc
      ‖⟪U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h - h, y⟫_ℂ‖
          ≤ ‖U (-MvPolynomial.eval (n α) (Q₁ - Q₂)) h - h‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ (ε / (‖y‖ + 1)) * ‖y‖ := by gcongr
      _ < (ε / (‖y‖ + 1)) * (‖y‖ + 1) := by gcongr; linarith
      _ = ε := by
        have hpos : ‖y‖ + 1 ≠ 0 := by positivity
        field_simp [hpos]
  rw [polyWotIPLim_def]
  have hinner_lim := tendsto_inner_wotIPLim q
    (V := fun α ↦ U (-MvPolynomial.eval (n α) (Q₁ - Q₂))) ⟨1, fun α ↦ hnorm _⟩ h y
  exact tendsto_nhds_unique hinner_lim hinner_sub

/-- **Inductive Polynomial WOT Projection Theorem**: for an isometric representation
`U : ℤ → (H →L[ℂ] H)`, an additive family `n : NonemptyFinset ℕ → (Fin d → ℤ)`, an idempotent
ultrafilter `q ∈ Hindman.deltaSet (NonemptyFinset ℕ)`, and every degree bound `D : ℕ`, every
`Q ∈ zeroConstTotalDegLe d D` yields a contractive star projection `polyWotIPLim U n q Q.1`, and
the fixed-vector condition is closed under subtraction. -/
theorem polyWotIPLim_isStarProjection_and_sub
    {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℤ → (H →L[ℂ] H)} (hU0 : U 0 = 1) (hU_add : ∀ a b : ℤ, U (a + b) = U a * U b)
    (hU_iso : ∀ m : ℤ, ∀ x : H, ‖U m x‖ = ‖x‖)
    {n : PartialSemigroup.NonemptyFinset ℕ → (Fin d → ℤ)}
    (hn_add : ∀ {δ τ : PartialSemigroup.NonemptyFinset ℕ}
      (h : τ ∈ PartialSemigroup.phi δ), n (PartialSemigroup.pmulOfMemPhi h) = n δ + n τ)
    {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    (hq_delta : q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ))
    (hq_idem : PartialSemigroup.pmul q q = some q) (D : ℕ) :
    (∀ Q : MvPolynomial.zeroConstTotalDegLe d D,
      IsStarProjection (polyWotIPLim U n q Q.1) ∧ ‖polyWotIPLim U n q Q.1‖ ≤ 1) ∧
    (∀ Q₁ Q₂ : MvPolynomial.zeroConstTotalDegLe d D, ∀ h : H,
      polyWotIPLim U n q Q₁.1 h = h → polyWotIPLim U n q Q₂.1 h = h →
      polyWotIPLim U n q (Q₁ - Q₂).1 h = h) := by
  have hsub_all : ∀ {E : ℕ} (Q₁ Q₂ : MvPolynomial.zeroConstTotalDegLe d E) (h : H),
      polyWotIPLim U n q Q₁.1 h = h → polyWotIPLim U n q Q₂.1 h = h →
      polyWotIPLim U n q (Q₁ - Q₂).1 h = h :=
    fun Q₁ Q₂ h h₁ h₂ ↦ polyWotIPLim_sub_fix hU0 hU_add hU_iso n q h₁ h₂
  suffices hproj : ∀ D' : ℕ, ∀ Q : MvPolynomial.zeroConstTotalDegLe d D',
      IsStarProjection (polyWotIPLim U n q Q.1) ∧ ‖polyWotIPLim U n q Q.1‖ ≤ 1 from
    ⟨hproj D, fun Q₁ Q₂ h h₁ h₂ ↦ hsub_all Q₁ Q₂ h h₁ h₂⟩
  intro D'
  induction D' with
  | zero =>
    intro Q
    have hQ0 : Q.1 = 0 := by
      have hdeg0 : Q.1.totalDegree = 0 :=
        Nat.eq_zero_of_le_zero (MvPolynomial.mem_zeroConstTotalDegLe.mp Q.2).2
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : Q.1.coeff 0 = 0 := by
        simpa only [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using
          (MvPolynomial.mem_zeroConstTotalDegLe.mp Q.2).1
      rw [hC, hc0, map_zero]
    have hP1 : polyWotIPLim U n q Q.1 = 1 := by
      rw [hQ0, polyWotIPLim_def]
      simp [hU0]
    rw [hP1]
    exact ⟨⟨mul_one 1, IsSelfAdjoint.one _⟩, ContinuousLinearMap.norm_id_le⟩
  | succ D ih =>
    intro Q
    let P_Q := polyWotIPLim U n q Q.1
    have hP_Q_norm : ‖P_Q‖ ≤ 1 := norm_polyWotIPLim_le hU_iso n q Q.1
    refine ⟨isStarProjection_of_mul_self_of_norm_le_one ?_ hP_Q_norm, hP_Q_norm⟩
    let P : MvPolynomial.zeroConstTotalDegLe d D → (H →L[ℂ] H) :=
      fun S ↦ polyWotIPLim U n q S.1
    have hP0 : P 0 = 1 := by
      change polyWotIPLim U n q (0 : MvPolynomial (Fin d) ℤ) = 1
      rw [polyWotIPLim_def]
      simp [hU0]
    have hP_comm : ∀ S₁ S₂, Commute (P S₁) (P S₂) :=
      fun S₁ S₂ ↦ polyWotIPLim_commute hU_add n q S₁.1 S₂.1
    have hP_idem : ∀ S, P S * P S = P S := fun S ↦ (ih S).1.isIdempotentElem.eq
    have hP_sa : ∀ S, IsSelfAdjoint (P S) := fun S ↦ (ih S).1.isSelfAdjoint
    have hP_sub : ∀ S₁ S₂ h, P S₁ h = h → P S₂ h = h → P (S₁ - S₂) h = h := hsub_all
    let R : PartialSemigroup.NonemptyFinset ℕ → MvPolynomial.zeroConstTotalDegLe d D :=
      fun δ ↦ ⟨MvPolynomial.shiftDiffPoly Q.1 (n δ),
        MvPolynomial.mem_zeroConstTotalDegLe.mpr
          ⟨MvPolynomial.eval_zero_shiftDiffPoly
              (MvPolynomial.mem_zeroConstTotalDegLe.mp Q.2).1 (n δ),
            MvPolynomial.shiftDiffPoly_totalDegree_le
              (MvPolynomial.mem_zeroConstTotalDegLe.mp Q.2).2 (n δ)⟩⟩
    let F_Q : Set H := {h : H | {δ : PartialSemigroup.NonemptyFinset ℕ | P (R δ) h = h} ∈ q}
    let V_Q : Submodule ℂ H := (Submodule.span ℂ F_Q).topologicalClosure
    have : CompleteSpace V_Q := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have : V_Q.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V_Q
    have hPQ_orth : ∀ g ∈ V_Qᗮ, P_Q g = 0 := by
      intro g hg
      have hvan := tendsto_proj_norm_zero_of_orthogonal_subgroupSpan
        (MvPolynomial.zeroConstTotalDegLeEquiv d D) P hP0 hP_comm hP_idem hP_sa hP_sub q R hg
      dsimp only [P_Q]
      rw [polyWotIPLim_def, wotIPLim_apply q ⟨1, fun α ↦ opNorm_le_one_of_iso (hU_iso _)⟩ g]
      refine weakIPLim_eq_zero_of_ipVanDerCorput hq_delta hq_idem (u := fun α ↦
        U (-MvPolynomial.eval (n α) Q.1) g) (C := ‖g‖) (fun α ↦ (hU_iso _ g).le) ?_
      intro ε hε
      have hvan_mul : Filter.Tendsto (fun δ ↦ ‖P (R δ) g‖ * ‖g‖) q (𝓝 0) := by
        simpa only [zero_mul] using hvan.mul_const ‖g‖
      have hδ_set : {δ : PartialSemigroup.NonemptyFinset ℕ |
          ‖P (R δ) g‖ * ‖g‖ < ε / 2} ∈ q := by
        have ht := (Metric.tendsto_nhds.mp hvan_mul) (ε / 2) (half_pos hε)
        refine Filter.mem_of_superset ht fun δ hδ ↦ ?_
        simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hδ
      refine Filter.mem_of_superset hδ_set fun δ hδ ↦ ?_
      let c := MvPolynomial.eval (n δ) Q.1
      have hinner_R : Filter.Tendsto
          (fun τ ↦ ⟪U (-MvPolynomial.eval (n τ) (R δ).1) g, U c g⟫_ℂ) q
          (𝓝 ⟪P (R δ) g, U c g⟫_ℂ) :=
        tendsto_inner_wotIPLim q ⟨1, fun τ ↦ opNorm_le_one_of_iso (hU_iso _)⟩ g (U c g)
      have hτ_near : {τ : PartialSemigroup.NonemptyFinset ℕ |
          dist ⟪U (-MvPolynomial.eval (n τ) (R δ).1) g, U c g⟫_ℂ ⟪P (R δ) g, U c g⟫_ℂ <
            ε / 2} ∈ q :=
        (Metric.tendsto_nhds.mp hinner_R) (ε / 2) (half_pos hε)
      have hphi_δ : PartialSemigroup.phi δ ∈ q := (Hindman.mem_deltaSet_iff _).mp hq_delta δ
      refine Filter.mem_of_superset (Filter.inter_mem hphi_δ hτ_near) ?_
      rintro τ ⟨hτphi, hτdist⟩
      refine ⟨hτphi, ?_⟩
      let a := MvPolynomial.eval (n (PartialSemigroup.pmulOfMemPhi hτphi)) Q.1
      let b := MvPolynomial.eval (n τ) Q.1
      have ha_eq : a = MvPolynomial.eval (n δ + n τ) Q.1 := by
        dsimp only [a]
        rw [hn_add hτphi]
      have hshift_eq : c + b + (-a) = -MvPolynomial.eval (n τ) (R δ).1 := by
        change c + b + (-a) = -MvPolynomial.eval (n τ) (MvPolynomial.shiftDiffPoly Q.1 (n δ))
        rw [MvPolynomial.eval_shiftDiffPoly, ← ha_eq]
        ring
      have hinner_eq : ⟪U (-a) g, U (-b) g⟫_ℂ =
          ⟪U (-MvPolynomial.eval (n τ) (R δ).1) g, U c g⟫_ℂ := by
        rw [← inner_map_map_of_iso (hU_iso (c + b))]
        have hl : U (c + b) (U (-a) g) = U (-MvPolynomial.eval (n τ) (R δ).1) g := by
          calc
            U (c + b) (U (-a) g) = (U (c + b) * U (-a)) g := rfl
            _ = U (c + b + (-a)) g := by rw [← hU_add]
            _ = U (-MvPolynomial.eval (n τ) (R δ).1) g := by rw [hshift_eq]
        have hr : U (c + b) (U (-b) g) = U c g := by
          calc
            U (c + b) (U (-b) g) = (U (c + b) * U (-b)) g := rfl
            _ = U (c + b + (-b)) g := by rw [← hU_add]
            _ = U c g := by rw [add_neg_cancel_right]
        rw [hl, hr]
      rw [hinner_eq]
      have hPR_bound : ‖⟪P (R δ) g, U c g⟫_ℂ‖ < ε / 2 := by
        calc
          ‖⟪P (R δ) g, U c g⟫_ℂ‖ ≤ ‖P (R δ) g‖ * ‖U c g‖ := norm_inner_le_norm _ _
          _ = ‖P (R δ) g‖ * ‖g‖ := by rw [hU_iso]
          _ < ε / 2 := hδ
      calc
        ‖⟪U (-MvPolynomial.eval (n τ) (R δ).1) g, U c g⟫_ℂ‖
            ≤ ‖⟪U (-MvPolynomial.eval (n τ) (R δ).1) g, U c g⟫_ℂ - ⟪P (R δ) g, U c g⟫_ℂ‖ +
                ‖⟪P (R δ) g, U c g⟫_ℂ‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (⟪U (-MvPolynomial.eval (n τ) (R δ).1) g, U c g⟫_ℂ - ⟪P (R δ) g, U c g⟫_ℂ)
            ⟪P (R δ) g, U c g⟫_ℂ
        _ < ε / 2 + ε / 2 := by
          rw [← Complex.dist_eq]
          exact add_lt_add hτdist hPR_bound
        _ = ε := add_halves ε
    have hPQ_gen : ∀ h₀ ∈ F_Q, P_Q (P_Q h₀) = P_Q h₀ := by
      classical
      intro h₀ hh₀
      dsimp only [P_Q]
      rw [polyWotIPLim_def]
      refine wotIPLim_idem_of_tendsto_norm_comp_sub hq_idem
        (fun α ↦ opNorm_le_one_of_iso (hU_iso _)) h₀ ?_
      refine ⟨{δ | P (R δ) h₀ = h₀}, hh₀, fun δ hδ ↦ ?_⟩
      have ht_R := tendsto_norm_sub_self_of_wotIPLim_eq (fun α ↦ opNorm_le_one_of_iso (hU_iso _))
        (rfl : P (R δ) = wotIPLim q (fun α ↦ U (-MvPolynomial.eval (n α) (R δ).1))) hδ
      rw [Metric.tendsto_nhds] at ht_R ⊢
      intro ε hε
      have hphi_δ : PartialSemigroup.phi δ ∈ q := (Hindman.mem_deltaSet_iff _).mp hq_delta δ
      refine Filter.mem_of_superset (Filter.inter_mem hphi_δ (ht_R ε hε)) ?_
      rintro τ ⟨hτphi, hτR⟩
      have heq_norm : ‖U (-MvPolynomial.eval (n (PartialSemigroup.pmulOfMemPhi hτphi)) Q.1) h₀ -
          U (-MvPolynomial.eval (n δ) Q.1) (U (-MvPolynomial.eval (n τ) Q.1) h₀)‖ =
          ‖U (-MvPolynomial.eval (n τ) (R δ).1) h₀ - h₀‖ := by
        let a := MvPolynomial.eval (n (PartialSemigroup.pmulOfMemPhi hτphi)) Q.1
        let b := MvPolynomial.eval (n τ) Q.1
        let c := MvPolynomial.eval (n δ) Q.1
        have ha_eq : a = MvPolynomial.eval (n δ + n τ) Q.1 := by
          dsimp only [a]; rw [hn_add hτphi]
        have hexp : -a = -c - b + (-MvPolynomial.eval (n τ) (R δ).1) := by
          change -a = -c - b + (-MvPolynomial.eval (n τ) (MvPolynomial.shiftDiffPoly Q.1 (n δ)))
          rw [MvPolynomial.eval_shiftDiffPoly, ← ha_eq]
          ring
        have hcomp : U (-c) (U (-b) h₀) = U (-c - b) h₀ := by
          change (U (-c) * U (-b)) h₀ = U (-c - b) h₀
          rw [← hU_add, sub_eq_add_neg]
        have hdiff_eq : U (-a) h₀ - U (-c) (U (-b) h₀) =
            U (-c - b) (U (-MvPolynomial.eval (n τ) (R δ).1) h₀ - h₀) := by
          rw [hcomp, map_sub]
          have hmul : U (-c - b) (U (-MvPolynomial.eval (n τ) (R δ).1) h₀) = U (-a) h₀ := by
            change (U (-c - b) * U (-MvPolynomial.eval (n τ) (R δ).1)) h₀ = U (-a) h₀
            rw [← hU_add, ← hexp]
          rw [hmul]
        change ‖U (-a) h₀ - U (-c) (U (-b) h₀)‖ = ‖U (-MvPolynomial.eval (n τ) (R δ).1) h₀ - h₀‖
        rw [hdiff_eq, hU_iso]
      change dist (if h : τ ∈ PartialSemigroup.phi δ then
          ‖U (-MvPolynomial.eval (n (PartialSemigroup.pmulOfMemPhi h)) Q.1) h₀ -
            U (-MvPolynomial.eval (n δ) Q.1) (U (-MvPolynomial.eval (n τ) Q.1) h₀)‖ else 0) 0 < ε
      split_ifs
      rw [heq_norm]
      exact hτR
    have hPQ_V : ∀ v ∈ V_Q, P_Q (P_Q v) = P_Q v := by
      let E : Submodule ℂ H := LinearMap.eqLocus (P_Q ∘L P_Q).toLinearMap P_Q.toLinearMap
      have hE_closed : IsClosed (E : Set H) :=
        isClosed_eq (P_Q ∘L P_Q).continuous P_Q.continuous
      have hF_E : F_Q ⊆ (E : Set H) := fun h₀ hh₀ ↦ hPQ_gen h₀ hh₀
      have hV_E : V_Q ≤ E :=
        Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hF_E) hE_closed
      intro v hv
      exact hV_E hv
    ext x
    change P_Q (P_Q x) = P_Q x
    have hx_split : V_Q.starProjection x + (x - V_Q.starProjection x) = x := by abel
    have hv_mem : V_Q.starProjection x ∈ V_Q := V_Q.starProjection_apply_mem x
    have hg_mem : x - V_Q.starProjection x ∈ V_Qᗮ := V_Q.sub_starProjection_mem_orthogonal x
    calc
      P_Q (P_Q x) = P_Q (P_Q (V_Q.starProjection x + (x - V_Q.starProjection x))) := by
        rw [hx_split]
      _ = P_Q (P_Q (V_Q.starProjection x) + P_Q (x - V_Q.starProjection x)) := by
        rw [map_add]
      _ = P_Q (P_Q (V_Q.starProjection x)) := by rw [hPQ_orth _ hg_mem, add_zero]
      _ = P_Q (V_Q.starProjection x) := hPQ_V _ hv_mem
      _ = P_Q (V_Q.starProjection x) + P_Q (x - V_Q.starProjection x) := by
        rw [hPQ_orth _ hg_mem, add_zero]
      _ = P_Q x := by rw [← map_add, hx_split]

end PolynomialProjection

section Witnesses

private def witnessSeq (α : PartialSemigroup.NonemptyFinset ℕ) (_ : Fin 1) : ℤ :=
  ∑ k ∈ α.finset, ((k : ℤ) + 1)

private lemma witnessSeq_add {δ τ : PartialSemigroup.NonemptyFinset ℕ}
    (h : τ ∈ PartialSemigroup.phi δ) :
    witnessSeq (PartialSemigroup.pmulOfMemPhi h) = witnessSeq δ + witnessSeq τ := by
  ext i
  rw [Pi.add_apply, witnessSeq, PartialSemigroup.NonemptyFinset.pmulOfMemPhi_finset h,
    Finset.sum_union (PartialSemigroup.NonemptyFinset.disjoint_of_mem_phi h)]
  rfl

private noncomputable def witnessPoly : MvPolynomial.zeroConstTotalDegLe 1 1 :=
  ⟨MvPolynomial.X 0, MvPolynomial.mem_zeroConstTotalDegLe.mpr
    ⟨by simp, by rw [MvPolynomial.totalDegree_X]⟩⟩

private lemma eval_witnessPoly (α : PartialSemigroup.NonemptyFinset ℕ) :
    MvPolynomial.eval (witnessSeq α) witnessPoly.1 = ∑ k ∈ α.finset, ((k : ℤ) + 1) := by
  simp [witnessPoly, witnessSeq]

private lemma witnessPoly_ne_zero : witnessPoly.1 ≠ 0 :=
  MvPolynomial.X_ne_zero 0

private lemma nat_lt_n_sum_mem {q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ)}
    (hq_delta : q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ)) (N : ℕ) :
    {α : PartialSemigroup.NonemptyFinset ℕ |
      (N : ℤ) < ∑ k ∈ α.finset, ((k : ℤ) + 1)} ∈ q := by
  let xN : PartialSemigroup.NonemptyFinset ℕ := ⟨{N}, Finset.singleton_nonempty N⟩
  refine Filter.mem_of_superset ((Hindman.mem_deltaSet_iff _).mp hq_delta xN) fun α hα ↦ ?_
  have hlt : N < α.min' := by
    simpa only [xN, PartialSemigroup.NonemptyFinset.min'_singleton,
      PartialSemigroup.NonemptyFinset.max'_singleton] using
      PartialSemigroup.NonemptyFinset.mem_phi_iff.mp hα
  have hmem : α.min' ∈ α.finset := Finset.min'_mem α.finset α.nonempty
  have hle : (α.min' : ℤ) + 1 ≤ ∑ k ∈ α.finset, ((k : ℤ) + 1) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℤ) + 1) (fun k _ ↦ by positivity) hmem
  have hN : (N : ℤ) < (α.min' : ℤ) + 1 := by omega
  exact lt_of_lt_of_le hN hle

/-- Nontrivial projection witness on `EuclideanSpace ℂ (Fin 2)` using a non-identity unitary
representation `U : ℤ → (H →L[ℂ] H)` (reflection on coordinate `1`) and an idempotent ultrafilter
`q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ)`: `P = polyWotIPLim U n q (X 0)`
satisfies `IsStarProjection P`, `‖P‖ ≤ 1`, `U 1 ≠ 1`, and `P ≠ 0`, jointly witnessing all
hypotheses of `polyWotIPLim_isStarProjection_and_sub`. -/
private theorem exists_nontrivial_polyWotIPLim_projection_witness :
    ∃ (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
      (U : ℤ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (n : PartialSemigroup.NonemptyFinset ℕ → (Fin 1 → ℤ))
      (Q : MvPolynomial.zeroConstTotalDegLe 1 1),
      q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ) ∧
      PartialSemigroup.pmul q q = some q ∧
      U 0 = 1 ∧
      (∀ a b : ℤ, U (a + b) = U a * U b) ∧
      (∀ m : ℤ, ∀ x : EuclideanSpace ℂ (Fin 2), ‖U m x‖ = ‖x‖) ∧
      (∀ {δ τ : PartialSemigroup.NonemptyFinset ℕ} (h : τ ∈ PartialSemigroup.phi δ),
        n (PartialSemigroup.pmulOfMemPhi h) = n δ + n τ) ∧
      Q.1 ≠ 0 ∧
      U 1 ≠ 1 ∧
      IsStarProjection (polyWotIPLim U n q Q.1) ∧
      ‖polyWotIPLim U n q Q.1‖ ≤ 1 ∧
      polyWotIPLim U n q Q.1 ≠ 0 := by
  obtain ⟨q, hq_delta, hq_idem⟩ :=
    Hindman.UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet
      (PartialSemigroup.NonemptyFinset ℕ)
  let U_li : ℤ → (EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) := fun m ↦
    { toLinearMap :=
        { toFun := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℂ)).symm
            (fun i ↦ if i = 0 then x 0 else (-1 : ℂ) ^ m * x 1)
          map_add' := fun x y ↦ by
            ext i
            by_cases hi : i = 0 <;> simp [hi, mul_add]
          map_smul' := fun c x ↦ by
            ext i
            by_cases hi : i = 0 <;> simp [hi]
            ring }
      norm_map' := fun x ↦ by
        change ‖(WithLp.equiv 2 (Fin 2 → ℂ)).symm
            (fun i : Fin 2 ↦ if i = 0 then x 0 else (-1 : ℂ) ^ m * x 1)‖ = ‖x‖
        have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℂ)).symm
            (fun i : Fin 2 ↦ if i = 0 then x 0 else (-1 : ℂ) ^ m * x 1)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          simp [Fin.sum_univ_two, norm_zpow]
        have hnonneg1 : 0 ≤ ‖(WithLp.equiv 2 (Fin 2 → ℂ)).symm
            (fun i : Fin 2 ↦ if i = 0 then x 0 else (-1 : ℂ) ^ m * x 1)‖ := norm_nonneg _
        have hnonneg2 : 0 ≤ ‖x‖ := norm_nonneg _
        nlinarith }
  let U : ℤ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun m ↦ (U_li m).toContinuousLinearMap
  have hU0 : U 0 = 1 := by
    ext x i
    fin_cases i <;> simp [U, U_li]
  have hU_add : ∀ a b : ℤ, U (a + b) = U a * U b := by
    intro a b
    ext x i
    fin_cases i
    · simp [U, U_li]
    · simp only [U, U_li]
      change (-1 : ℂ) ^ (a + b) * x 1 = (-1 : ℂ) ^ a * ((-1 : ℂ) ^ b * x 1)
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_assoc]
  have hU_iso : ∀ m : ℤ, ∀ x : EuclideanSpace ℂ (Fin 2), ‖U m x‖ = ‖x‖ :=
    fun m x ↦ (U_li m).norm_map x
  obtain ⟨hstar, hnorm⟩ := (polyWotIPLim_isStarProjection_and_sub hU0 hU_add hU_iso witnessSeq_add
    hq_delta hq_idem 1).1 witnessPoly
  have hU1_ne : U 1 ≠ 1 := by
    intro h1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have he := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e₁) 1) h1
    simp [U, U_li, e₁] at he
    norm_num at he
  have hP_ne0 : polyWotIPLim U witnessSeq q witnessPoly.1 ≠ 0 := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    have hfix : ∀ m : ℤ, U m e₀ = e₀ := by
      intro m
      ext i
      fin_cases i <;> simp [U, U_li, e₀]
    have hPe₀ : polyWotIPLim U witnessSeq q witnessPoly.1 e₀ = e₀ := by
      rw [polyWotIPLim_def, wotIPLim_apply q ⟨1, fun α ↦ opNorm_le_one_of_iso (hU_iso _)⟩ e₀]
      simp_rw [hfix]
      exact weakIPLim_const q e₀
    intro h0
    have he := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ‖T e₀‖) h0
    rw [hPe₀, zero_apply, norm_zero] at he
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).norm_eq_one 0
    linarith
  exact ⟨q, U, witnessSeq, witnessPoly, hq_delta, hq_idem, hU0, hU_add, hU_iso,
    fun h ↦ witnessSeq_add h, witnessPoly_ne_zero, hU1_ne, hstar, hnorm, hP_ne0⟩

private lemma lp_single_smul {ι : Type*} [DecidableEq ι] (i : ι) (c : ℂ) :
    lp.single (E := fun _ : ι ↦ ℂ) 2 i c = c • lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [lp.single_apply, hj]

private noncomputable def lpPermCLM (σ : ℤ ≃ ℤ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ σ).toLinearIsometry.toContinuousLinearMap

private lemma lpPermCLM_refl : lpPermCLM (Equiv.refl ℤ) = 1 := by
  ext1 x
  ext j
  change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (Equiv.refl ℤ) x) j = x j
  rw [LinearIsometryEquiv.lpCongrLeft_refl]
  rfl

private lemma lpPermCLM_trans (σ₁ σ₂ : ℤ ≃ ℤ) :
    lpPermCLM (σ₁.trans σ₂) = lpPermCLM σ₂ * lpPermCLM σ₁ := by
  ext1 x
  ext j
  change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (σ₁.trans σ₂) x) j =
    (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ σ₂
      (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ σ₁ x)) j
  rw [LinearIsometryEquiv.lpCongrLeft_trans_apply]

private lemma lpPermCLM_norm (σ : ℤ ≃ ℤ) (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖lpPermCLM σ x‖ = ‖x‖ :=
  (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ σ).norm_map x

private lemma lpPermCLM_single (σ : ℤ ≃ ℤ) (i : ℤ) :
    lpPermCLM σ (lp.single 2 i (1 : ℂ)) = lp.single 2 (σ i) (1 : ℂ) := by
  change LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ σ (lp.single 2 i (1 : ℂ)) = _
  rw [LinearIsometryEquiv.lpCongrLeft_single]

private lemma lp_inner_eq_zero_of_basis_zero
    {v : lp (fun _ : ℤ ↦ ℂ) 2} (hv : ∀ b : ℤ, ⟪v, lp.single 2 b (1 : ℂ)⟫_ℂ = 0) :
    v = 0 := by
  refine ext_inner_right ℂ fun y ↦ ?_
  have hsum_y : HasSum (fun b : ℤ ↦ lp.single 2 b (y b)) y :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y
  have hsum_inner : HasSum (fun b : ℤ ↦ ⟪v, lp.single 2 b (y b)⟫_ℂ) ⟪v, y⟫_ℂ :=
    hsum_y.map (innerSL ℂ v).toLinearMap (innerSL ℂ v).continuous
  have hsum_zero : HasSum (fun b : ℤ ↦ ⟪v, lp.single 2 b (y b)⟫_ℂ) 0 := by
    have hterm : ∀ b : ℤ, ⟪v, lp.single 2 b (y b)⟫_ℂ = 0 := fun b ↦ by
      rw [lp_single_smul, inner_smul_right, hv b, mul_zero]
    simp_rw [hterm]
    exact hasSum_zero
  rw [inner_zero_left]
  exact hsum_inner.unique hsum_zero

/-- Nontrivial vanishing shift witness on `lp (fun _ : ℤ ↦ ℂ) 2`: for the unitary shift
`U m` by `m` on `ℤ`, `n α _ = ∑ k ∈ α.finset, ((k : ℤ) + 1)`, and `Q = X 0`, the projection
`P = polyWotIPLim U n q Q.1` satisfies `IsStarProjection P`, `‖P‖ ≤ 1`, `P = 0`, and `P ≠ 1`,
jointly witnessing all hypotheses of `polyWotIPLim_isStarProjection_and_sub`. -/
private theorem exists_polyWotIPLim_vanishing_shift_witness :
    ∃ (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
      (U : ℤ → (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
      (n : PartialSemigroup.NonemptyFinset ℕ → (Fin 1 → ℤ))
      (Q : MvPolynomial.zeroConstTotalDegLe 1 1),
      q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ) ∧
      PartialSemigroup.pmul q q = some q ∧
      U 0 = 1 ∧
      (∀ a b : ℤ, U (a + b) = U a * U b) ∧
      (∀ m : ℤ, ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖U m x‖ = ‖x‖) ∧
      (∀ {δ τ : PartialSemigroup.NonemptyFinset ℕ} (h : τ ∈ PartialSemigroup.phi δ),
        n (PartialSemigroup.pmulOfMemPhi h) = n δ + n τ) ∧
      Q.1 ≠ 0 ∧
      IsStarProjection (polyWotIPLim U n q Q.1) ∧
      ‖polyWotIPLim U n q Q.1‖ ≤ 1 ∧
      polyWotIPLim U n q Q.1 = 0 ∧
      polyWotIPLim U n q Q.1 ≠ 1 := by
  obtain ⟨q, hq_delta, hq_idem⟩ :=
    Hindman.UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet
      (PartialSemigroup.NonemptyFinset ℕ)
  let U : ℤ → (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    fun m ↦ lpPermCLM (Equiv.addRight m)
  have hU0 : U 0 = 1 := by
    have he0 : Equiv.addRight (0 : ℤ) = Equiv.refl ℤ := by ext k; simp
    dsimp only [U]
    rw [he0, lpPermCLM_refl]
  have hU_add : ∀ a b : ℤ, U (a + b) = U a * U b := by
    intro a b
    have he_eq : (Equiv.addRight b).trans (Equiv.addRight a) = Equiv.addRight (a + b) := by
      ext k; change (k + b) + a = k + (a + b); omega
    dsimp only [U]
    rw [← he_eq, lpPermCLM_trans]
  have hU_iso : ∀ m : ℤ, ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖U m x‖ = ‖x‖ :=
    fun m x ↦ lpPermCLM_norm (Equiv.addRight m) x
  obtain ⟨hstar, hnorm⟩ := (polyWotIPLim_isStarProjection_and_sub hU0 hU_add hU_iso witnessSeq_add
    hq_delta hq_idem 1).1 witnessPoly
  let P := polyWotIPLim U witnessSeq q witnessPoly.1
  have hP_basis : ∀ a b : ℤ, ⟪P (lp.single 2 a (1 : ℂ)), lp.single 2 b (1 : ℂ)⟫_ℂ = 0 := by
    intro a b
    have hinner := tendsto_inner_wotIPLim q
      (V := fun α ↦ U (-MvPolynomial.eval (witnessSeq α) witnessPoly.1))
      ⟨1, fun α ↦ opNorm_le_one_of_iso (hU_iso _)⟩
      (lp.single 2 a (1 : ℂ)) (lp.single 2 b (1 : ℂ))
    have hN := nat_lt_n_sum_mem hq_delta (Int.natAbs (a - b) + 1)
    have hzero : Filter.Tendsto (fun α ↦ ⟪U (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)
        (lp.single 2 a (1 : ℂ)), lp.single 2 b (1 : ℂ)⟫_ℂ) q (𝓝 0) := by
      refine tendsto_const_nhds.congr' (Filter.mem_of_superset hN fun α hα ↦ ?_)
      have hne : a + (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) ≠ b := by
        rw [eval_witnessPoly]
        have h1 : a - b ≤ |a - b| := le_abs_self (a - b)
        dsimp only [Set.mem_ofPred_eq] at hα
        push_cast at hα
        exact ne_of_lt (by linarith)
      have hsingle : U (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) (lp.single 2 a (1 : ℂ)) =
          lp.single 2 (a + (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)) (1 : ℂ) :=
        lpPermCLM_single (Equiv.addRight (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)) a
      change (0 : ℂ) = ⟪U (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)
        (lp.single 2 a (1 : ℂ)), lp.single 2 b (1 : ℂ)⟫_ℂ
      rw [hsingle, lp.inner_single_left, lp.single_apply_ne _ _ _ hne, inner_zero_right]
    exact tendsto_nhds_unique hinner hzero
  have hP_single : ∀ a : ℤ, P (lp.single 2 a (1 : ℂ)) = 0 :=
    fun a ↦ lp_inner_eq_zero_of_basis_zero (hP_basis a)
  have hP0 : P = 0 := by
    ext1 x
    have hsum_x : HasSum (fun a : ℤ ↦ lp.single 2 a (x a)) x :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
    have hsum_P : HasSum (fun a : ℤ ↦ P (lp.single 2 a (x a))) (P x) :=
      hsum_x.map P.toLinearMap P.continuous
    have hsum_zero : HasSum (fun a : ℤ ↦ P (lp.single 2 a (x a))) 0 := by
      have hterm : ∀ a : ℤ, P (lp.single 2 a (x a)) = 0 := fun a ↦ by
        rw [lp_single_smul, map_smul, hP_single a, smul_zero]
      simp_rw [hterm]
      exact hasSum_zero
    exact hsum_P.unique hsum_zero
  have hP_ne1 : P ≠ 1 := by
    intro h1
    have h01 : (0 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (lp.single 2 0 (1 : ℂ)) =
        (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (lp.single 2 0 (1 : ℂ)) :=
      congrArg (fun T ↦ T (lp.single 2 0 (1 : ℂ))) (hP0.symm.trans h1)
    have hsingle : (0 : lp (fun _ : ℤ ↦ ℂ) 2) = lp.single 2 0 (1 : ℂ) := h01
    have he := congrArg norm hsingle
    have hpos : (0 : ℝ≥0∞) < 2 := by norm_num
    rw [norm_zero, lp.norm_single hpos, norm_one] at he
    norm_num at he
  exact ⟨q, U, witnessSeq, witnessPoly, hq_delta, hq_idem, hU0, hU_add, hU_iso,
    fun h ↦ witnessSeq_add h, witnessPoly_ne_zero, hstar, hnorm, hP0, hP_ne1⟩

private def zOptionEquiv : ℤ ≃ Option ℤ where
  toFun k := if k = 0 then none else if 0 < k then some (k - 1) else some k
  invFun
    | none => 0
    | some k => if 0 ≤ k then k + 1 else k
  left_inv k := by
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hpos : 0 < k
      · simp only [h0, ↓reduceIte, hpos]
        split_ifs <;> omega
      · simp only [h0, ↓reduceIte, hpos]
        split_ifs <;> omega
  right_inv o := by
    rcases o with _ | k
    · simp
    · by_cases hk : 0 ≤ k
      · have hne : k + 1 ≠ 0 := by omega
        have hpos : 0 < k + 1 := by omega
        simp [hk, hne, hpos]
      · have hne : k ≠ 0 := by omega
        have hpos : ¬ (0 < k) := by omega
        simp [hk, hne, hpos]

private def shiftFixZeroPerm (m : ℤ) : ℤ ≃ ℤ :=
  zOptionEquiv.trans ((Equiv.optionCongr (Equiv.addRight m)).trans zOptionEquiv.symm)

private lemma zOptionEquiv_symm_none : zOptionEquiv.symm none = 0 := rfl

private lemma zOptionEquiv_symm_some (k : ℤ) :
    zOptionEquiv.symm (some k) = if 0 ≤ k then k + 1 else k := rfl

private lemma shiftFixZeroPerm_zero : shiftFixZeroPerm 0 = Equiv.refl ℤ := by
  ext k
  have h0 : Equiv.addRight (0 : ℤ) = Equiv.refl ℤ := by ext j; simp
  simp [shiftFixZeroPerm, h0]

private lemma shiftFixZeroPerm_add (a b : ℤ) :
    (shiftFixZeroPerm b).trans (shiftFixZeroPerm a) = shiftFixZeroPerm (a + b) := by
  ext k
  simp only [shiftFixZeroPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  rcases zOptionEquiv k with _ | j
  · rfl
  · simp only [Equiv.optionCongr_apply, Option.map_some]
    change zOptionEquiv.symm (some ((j + b) + a)) = zOptionEquiv.symm (some (j + (a + b)))
    congr 2
    omega

private lemma shiftFixZeroPerm_apply_zero (m : ℤ) : shiftFixZeroPerm m 0 = 0 := by
  have hz : zOptionEquiv 0 = none := by simp [zOptionEquiv]
  simp [shiftFixZeroPerm, hz, zOptionEquiv_symm_none]

private lemma shiftFixZeroPerm_apply_one (m : ℤ) :
    shiftFixZeroPerm m 1 = if 0 ≤ m then m + 1 else m := by
  have h1 : zOptionEquiv 1 = some 0 := by simp [zOptionEquiv]
  simp [shiftFixZeroPerm, h1, zOptionEquiv_symm_some]

private noncomputable def lpShearNilp (e₁ e₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (innerSL ℂ e₀).smulRight e₁

private lemma lpShearNilp_apply (e₁ e₀ x : lp (fun _ : ℤ ↦ ℂ) 2) :
    lpShearNilp e₁ e₀ x = ⟪e₀, x⟫_ℂ • e₁ := by
  simp [lpShearNilp, ContinuousLinearMap.smulRight_apply]

/-- Sharpness witness for `PaperLib.Dynamics.polyWotIPLim_isStarProjection_and_sub` when the
isometry hypothesis `hU_iso` is omitted: conjugating a unitary `ℤ`-action on `lp (fun _ : ℤ ↦ ℂ) 2`
by a non-unitary invertible shear `S = 1 + (innerSL ℂ e₀).smulRight e₁` preserves `U 0 = 1`,
`U (a + b) = U a * U b`, and all ultrafilter/polynomial hypotheses, yet `polyWotIPLim U n q (X 0)`
is an oblique (non-self-adjoint) idempotent (`¬ IsStarProjection`). -/
private theorem exists_polyWotIPLim_nonIso_sharpness_witness :
    ∃ (q : Ultrafilter (PartialSemigroup.NonemptyFinset ℕ))
      (U : ℤ → (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
      (n : PartialSemigroup.NonemptyFinset ℕ → (Fin 1 → ℤ))
      (Q : MvPolynomial.zeroConstTotalDegLe 1 1),
      q ∈ Hindman.deltaSet (PartialSemigroup.NonemptyFinset ℕ) ∧
      PartialSemigroup.pmul q q = some q ∧
      U 0 = 1 ∧
      (∀ a b : ℤ, U (a + b) = U a * U b) ∧
      (∀ {δ τ : PartialSemigroup.NonemptyFinset ℕ} (h : τ ∈ PartialSemigroup.phi δ),
        n (PartialSemigroup.pmulOfMemPhi h) = n δ + n τ) ∧
      ¬ (∀ m : ℤ, ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖U m x‖ = ‖x‖) ∧
      ¬ IsStarProjection (polyWotIPLim U n q Q.1) := by
  obtain ⟨q, hq_delta, hq_idem⟩ :=
    Hindman.UltrafilterPartialSemigroup.exists_isIdempotentElem_deltaSet
      (PartialSemigroup.NonemptyFinset ℕ)
  let V : ℤ → (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    fun m ↦ lpPermCLM (shiftFixZeroPerm m)
  have hV0 : V 0 = 1 := by
    dsimp only [V]
    rw [shiftFixZeroPerm_zero, lpPermCLM_refl]
  have hV_add : ∀ a b : ℤ, V (a + b) = V a * V b := by
    intro a b
    dsimp only [V]
    rw [← shiftFixZeroPerm_add a b, lpPermCLM_trans]
  have hV_iso : ∀ m : ℤ, ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖V m x‖ = ‖x‖ :=
    fun m x ↦ lpPermCLM_norm (shiftFixZeroPerm m) x
  let e₀ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  let e₂ : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 2 (1 : ℂ)
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by decide : (0 : ℤ) ≠ 1), inner_zero_right]
  have he₀₂ : ⟪e₀, e₂⟫_ℂ = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by decide : (0 : ℤ) ≠ 2), inner_zero_right]
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by decide : (1 : ℤ) ≠ 2), inner_zero_right]
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [lp.inner_single_left, lp.single_apply_self]; simp
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [lp.inner_single_left, lp.single_apply_self]; simp
  let N := lpShearNilp e₁ e₀
  have hNN : N * N = 0 := by
    ext1 x
    change N (N x) = 0
    simp only [N, lpShearNilp_apply, inner_smul_right, he₀₁, mul_zero, zero_smul]
  let S : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := 1 + N
  let Sinv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := 1 - N
  have hSSinv : S * Sinv = 1 := by
    dsimp only [S, Sinv]
    simp only [add_mul, mul_sub, one_mul, mul_one, hNN]
    abel
  have hSinvS : Sinv * S = 1 := by
    dsimp only [S, Sinv]
    simp only [sub_mul, mul_add, one_mul, mul_one, hNN]
    abel
  let U : ℤ → (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := fun m ↦ S * V m * Sinv
  have hU0 : U 0 = 1 := by
    dsimp only [U]
    rw [hV0, mul_one, hSSinv]
  have hU_add : ∀ a b : ℤ, U (a + b) = U a * U b := by
    intro a b
    dsimp only [U]
    rw [hV_add]
    calc
      S * (V a * V b) * Sinv = S * (V a * ((Sinv * S) * (V b * Sinv))) := by
        rw [hSinvS, one_mul]
        simp only [mul_assoc]
      _ = (S * V a * Sinv) * (S * V b * Sinv) := by
        simp only [mul_assoc]
  have hVe₀ : ∀ m : ℤ, V m e₀ = e₀ := fun m ↦ by
    dsimp only [V, e₀]
    rw [lpPermCLM_single, shiftFixZeroPerm_apply_zero]
  have hSinv_e₀ : Sinv e₀ = e₀ - e₁ := by
    change e₀ - N e₀ = e₀ - e₁
    rw [lpShearNilp_apply, he₀₀, one_smul]
  have hSinv_e₁ : Sinv e₁ = e₁ := by
    change e₁ - N e₁ = e₁
    rw [lpShearNilp_apply, he₀₁, zero_smul, sub_zero]
  have hSe₀ : S e₀ = e₀ + e₁ := by
    change e₀ + N e₀ = e₀ + e₁
    rw [lpShearNilp_apply, he₀₀, one_smul]
  have hnot_iso : ¬ (∀ m : ℤ, ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, ‖U m x‖ = ‖x‖) := by
    intro hiso
    have hV1e₁ : V 1 e₁ = e₂ := by
      dsimp only [V, e₁]
      rw [lpPermCLM_single, shiftFixZeroPerm_apply_one]
      norm_num [e₂]
    have hSe₂ : S e₂ = e₂ := by
      change e₂ + N e₂ = e₂
      rw [lpShearNilp_apply, he₀₂, zero_smul, add_zero]
    have hU1e₀ : U 1 e₀ = (e₀ + e₁) - e₂ := by
      change S (V 1 (Sinv e₀)) = (e₀ + e₁) - e₂
      rw [hSinv_e₀, map_sub, hVe₀ 1, hV1e₁, map_sub, hSe₀, hSe₂]
    have h1 := congrArg (fun r : ℝ ↦ r ^ 2) (hiso 1 e₀)
    rw [hU1e₀] at h1
    have hpos : (0 : ℝ≥0∞) < 2 := by norm_num
    have he₀_n : ‖e₀‖ = 1 := by rw [lp.norm_single hpos, norm_one]
    have he₁_n : ‖e₁‖ = 1 := by rw [lp.norm_single hpos, norm_one]
    have he₂_n : ‖e₂‖ = 1 := by rw [lp.norm_single hpos, norm_one]
    have horth12 : ⟪e₀ + e₁, -e₂⟫_ℂ = 0 := by
      rw [inner_neg_right, inner_add_left, he₀₂, he₁₂, add_zero, neg_zero]
    have hsq01 : ‖e₀ + e₁‖ ^ 2 = 2 := by
      have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ he₀₁
      rw [he₀_n, he₁_n] at hs
      nlinarith
    have hsq3 : ‖(e₀ + e₁) - e₂‖ ^ 2 = 3 := by
      have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e₀ + e₁) (-e₂) horth12
      rw [← sub_eq_add_neg, norm_neg, he₂_n] at hs
      nlinarith
    rw [hsq3, he₀_n] at h1
    norm_num at h1
  let P_V := polyWotIPLim V witnessSeq q witnessPoly.1
  have hPV_e₀ : P_V e₀ = e₀ := by
    dsimp only [P_V]
    rw [polyWotIPLim_def, wotIPLim_apply q ⟨1, fun α ↦ opNorm_le_one_of_iso (hV_iso _)⟩ e₀]
    simp_rw [hVe₀]
    exact weakIPLim_const q e₀
  have hPV_e₁ : P_V e₁ = 0 := by
    refine lp_inner_eq_zero_of_basis_zero fun b ↦ ?_
    have hinner := tendsto_inner_wotIPLim q
      (V := fun α ↦ V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1))
      ⟨1, fun α ↦ opNorm_le_one_of_iso (hV_iso _)⟩
      e₁ (lp.single 2 b (1 : ℂ))
    have hN := nat_lt_n_sum_mem hq_delta (Int.natAbs b + 2)
    have hzero : Filter.Tendsto (fun α ↦ ⟪V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) e₁,
        lp.single 2 b (1 : ℂ)⟫_ℂ) q (𝓝 0) := by
      refine tendsto_const_nhds.congr' (Filter.mem_of_superset hN fun α hα ↦ ?_)
      dsimp only [Set.mem_ofPred_eq] at hα
      push_cast at hα
      have hb0 : (0 : ℤ) ≤ |b| := abs_nonneg b
      have hneg : -MvPolynomial.eval (witnessSeq α) witnessPoly.1 < 0 := by
        rw [eval_witnessPoly]
        linarith
      have hperm_eq : shiftFixZeroPerm (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) 1 =
          -MvPolynomial.eval (witnessSeq α) witnessPoly.1 := by
        rw [shiftFixZeroPerm_apply_one, ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      have hne : shiftFixZeroPerm (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) 1 ≠ b := by
        rw [hperm_eq, eval_witnessPoly]
        have h1 : -b ≤ |b| := neg_le_abs b
        exact ne_of_lt (by linarith)
      have hsingle : V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) e₁ =
          lp.single 2 (shiftFixZeroPerm (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) 1)
            (1 : ℂ) :=
        lpPermCLM_single (shiftFixZeroPerm (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)) 1
      change (0 : ℂ) = ⟪V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) e₁,
        lp.single 2 b (1 : ℂ)⟫_ℂ
      rw [hsingle, lp.inner_single_left, lp.single_apply_ne _ _ _ hne, inner_zero_right]
    exact tendsto_nhds_unique hinner hzero
  let P := polyWotIPLim U witnessSeq q witnessPoly.1
  have hU_bdd : ∃ C : ℝ, ∀ α, ‖U (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖ ≤ C := by
    refine ⟨‖S‖ * ‖Sinv‖, fun α ↦ ?_⟩
    have hV1 : ‖V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖ ≤ 1 :=
      opNorm_le_one_of_iso (hV_iso _)
    have hSV : ‖S * V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖ ≤ ‖S‖ := by
      calc
        ‖S * V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖
            ≤ ‖S‖ * ‖V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left hV1 (norm_nonneg S)
        _ = ‖S‖ := mul_one _
    calc
      ‖U (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖
          ≤ ‖S * V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1)‖ * ‖Sinv‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖S‖ * ‖Sinv‖ := mul_le_mul_of_nonneg_right hSV (norm_nonneg Sinv)
  have hP_conj : ∀ x : lp (fun _ : ℤ ↦ ℂ) 2, P x = S (P_V (Sinv x)) := by
    intro x
    dsimp only [P, P_V]
    rw [polyWotIPLim_def, polyWotIPLim_def, wotIPLim_apply q hU_bdd x,
      wotIPLim_apply q ⟨1, fun α ↦ opNorm_le_one_of_iso (hV_iso _)⟩ (Sinv x)]
    have hV_bdd : ∃ C : ℝ,
        ∀ α, ‖V (-MvPolynomial.eval (witnessSeq α) witnessPoly.1) (Sinv x)‖ ≤ C :=
      ⟨‖Sinv x‖, fun α ↦ (hV_iso _ _).le⟩
    rw [← weakIPLim_continuousLinearMap q hV_bdd S]
    rfl
  have hPe₀ : P e₀ = e₀ + e₁ := by
    rw [hP_conj e₀, hSinv_e₀, map_sub, hPV_e₀, hPV_e₁, sub_zero, hSe₀]
  have hPe₁ : P e₁ = 0 := by
    rw [hP_conj e₁, hSinv_e₁, hPV_e₁, map_zero]
  have hnot_star : ¬ IsStarProjection P := by
    intro hstar
    have hsymm : ⟪P e₀, e₁⟫_ℂ = ⟪e₀, P e₁⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right P e₀ e₁, hstar.isSelfAdjoint.adjoint_eq]
    rw [hPe₀, hPe₁, inner_add_left, he₀₁, he₁₁, zero_add, inner_zero_right] at hsymm
    norm_num at hsymm
  exact ⟨q, U, witnessSeq, witnessPoly, hq_delta, hq_idem, hU0, hU_add, witnessSeq_add,
    hnot_iso, hnot_star⟩

end Witnesses

end PaperLib.Dynamics
