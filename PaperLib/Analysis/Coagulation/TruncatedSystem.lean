module

public import PaperLib.Analysis.Coagulation.TruncatedODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment Estimates and Full System Properties for the Truncated Smoluchowski ODE

This module proves the higher-moment differential inequalities and Gr\"onwall bounds for the
finite-mass-cutoff truncated Smoluchowski system constructed in
`PaperLib.Analysis.Coagulation.TruncatedODE`: the Riccati second-moment barrier
$M_2^{(N)}(t) \le M_2(0) / (1 - B M_2(0) t)$, local second-moment control $m_2^{(N)}(x, t)$, and
global third- and fourth-moment Gr\"onwall bounds $M_3^{(N)}(t)$ and $M_4^{(N)}(t)$.

## Main declarations

* `Coagulation.truncSol_m2_barrier`: Riccati upper bound on $M_2^{(N)}(t)$ prior to blow-up.
* `Coagulation.truncSol_props`: complete statement of `prop:coag-truncated-system` (i)--(iii).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section TruncatedSystem

private local instance instFactOneLeOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

variable {S : Type*}

private lemma truncLocalMomentCLM_two_truncField_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) (x : S) :
    truncLocalMomentCLM S N 2 x (truncField hG N w) ≤
      B * truncLocalMomentCLM S N 2 x w * truncGlobalMomentCLM S N 2 w := by
  rw [truncLocalMomentCLM_pow_truncField hG N 2 (by omega) w x]
  have hle_sub :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (2 - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x) -
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (2 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x ≤
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        (((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) -
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ)) *
          truncGainTerm G p.1 p.2 w w x := by
    have hsub_part := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin N × Fin N ↦
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (2 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) * truncGainTerm G p.1 p.2 w w x)
      (Finset.filter_subset (fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)) Finset.univ)
      fun p _ _ ↦
        mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (truncGainTerm_nonneg hG p.1 p.2 hw x)
    have hd := Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)))
      (fun p ↦ ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
        ((p.2.1 + 1 : ℕ) : ℝ) * truncGainTerm G p.1 p.2 w w x)
      (fun p ↦ ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) *
        truncGainTerm G p.1 p.2 w w x)
    calc (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (2 - 1) *
              ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
              truncGainTerm G p.1 p.2 w w x) -
          ∑ p : Fin N × Fin N,
            ((p.1.1 + 1 : ℕ) : ℝ) ^ (2 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
              truncGainTerm G p.1 p.2 w w x
        ≤ (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
              ((p.2.1 + 1 : ℕ) : ℝ) * truncGainTerm G p.1 p.2 w w x) -
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) *
              truncGainTerm G p.1 p.2 w w x := by
          simp only [Nat.reduceSub, Nat.reduceAdd, pow_one] at hsub_part ⊢
          exact sub_le_sub_left hsub_part _
      _ = _ := by
          rw [← hd]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hterm (p : Fin N × Fin N) :
      (((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) -
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ)) *
          truncGainTerm G p.1 p.2 w w x =
        ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 *
          truncGainTerm G p.1 p.2 w w x := by
    push_cast; ring
  have hle_all :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 *
          truncGainTerm G p.1 p.2 w w x) ≤
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 *
          truncGainTerm G p.1 p.2 w w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
      mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (truncGainTerm_nonneg hG p.1 p.2 hw x)
  have hbound :
      (∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 *
          truncGainTerm G p.1 p.2 w w x) ≤
      B * truncLocalMomentCLM S N 2 x w * truncGlobalMomentCLM S N 2 w := by
    rw [Fintype.sum_prod_type]
    have hpt (j l : Fin N) :
        ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 * truncGainTerm G j l w w x ≤
          B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x)) *
            (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) := by
      have hG_le : ∑' y : S, G x y * w (l, y) ≤ B * ∑' y : S, w (l, y) := by
        have hw_s := truncSpace_summable_site w l
        calc ∑' y : S, G x y * w (l, y)
            ≤ ∑' y : S, B * w (l, y) :=
              (summable_truncKernel_mul hG w l x).tsum_le_tsum
                (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (hw (l, y))) (hw_s.mul_left B)
          _ = B * ∑' y : S, w (l, y) := hw_s.tsum_mul_left B
      calc ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 *
            (w (j, x) * ∑' y : S, G x y * w (l, y))
          ≤ ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 *
              (w (j, x) * (B * ∑' y : S, w (l, y))) := by
            gcongr; exact hw (j, x)
        _ = B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x)) *
              (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) := by ring
    calc ∑ j : Fin N, ∑ l : Fin N,
          ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 * truncGainTerm G j l w w x
        ≤ ∑ j : Fin N, ∑ l : Fin N,
            B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x)) *
              (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hpt j l
      _ = B * truncLocalMomentCLM S N 2 x w * truncGlobalMomentCLM S N 2 w := by
          rw [truncLocalMomentCLM_apply, truncGlobalMomentCLM_apply]
          calc ∑ j : Fin N, ∑ l : Fin N,
                B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x)) *
                  (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y))
              = ∑ j : Fin N, (B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x))) *
                  ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) :=
                Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
            _ = (∑ j : Fin N, B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x))) *
                  ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) :=
                (Finset.sum_mul _ _ _).symm
            _ = B * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 2 * w (j, x)) *
                  ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) := by
                rw [← Finset.mul_sum]
  calc _ ≤ _ := hle_sub
    _ = ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 *
            truncGainTerm G p.1 p.2 w w x := Finset.sum_congr rfl fun p _ ↦ hterm p
    _ ≤ _ := hle_all.trans hbound

private lemma truncGlobalMomentCLM_two_truncField_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) :
    truncGlobalMomentCLM S N 2 (truncField hG N w) ≤
      B * (truncGlobalMomentCLM S N 2 w) ^ 2 := by
  have hsum_loc : Summable fun x : S ↦ truncLocalMomentCLM S N 2 x (truncField hG N w) := by
    simp_rw [truncLocalMomentCLM_apply]
    exact summable_sum fun j _ ↦
      (truncSpace_summable_site (truncField hG N w) j).mul_left _
  have hswap : truncGlobalMomentCLM S N 2 (truncField hG N w) =
      ∑' x : S, truncLocalMomentCLM S N 2 x (truncField hG N w) := by
    simp_rw [truncGlobalMomentCLM_apply, truncLocalMomentCLM_apply]
    rw [Summable.tsum_finsetSum fun j _ ↦
      (truncSpace_summable_site (truncField hG N w) j).mul_left _]
    exact Finset.sum_congr rfl fun j _ ↦
      ((truncSpace_summable_site (truncField hG N w) j).tsum_mul_left _).symm
  have hsum_m2 : Summable fun x : S ↦ truncLocalMomentCLM S N 2 x w := by
    simp_rw [truncLocalMomentCLM_apply]
    exact summable_sum fun j _ ↦ (truncSpace_summable_site w j).mul_left _
  have hm2_eq : (∑' x : S, truncLocalMomentCLM S N 2 x w) = truncGlobalMomentCLM S N 2 w := by
    simp_rw [truncLocalMomentCLM_apply, truncGlobalMomentCLM_apply]
    rw [Summable.tsum_finsetSum fun j _ ↦ (truncSpace_summable_site w j).mul_left _]
    exact Finset.sum_congr rfl fun j _ ↦ (truncSpace_summable_site w j).tsum_mul_left _
  rw [hswap]
  calc ∑' x : S, truncLocalMomentCLM S N 2 x (truncField hG N w)
      ≤ ∑' x : S, (B * truncGlobalMomentCLM S N 2 w) * truncLocalMomentCLM S N 2 x w :=
        hsum_loc.tsum_le_tsum (fun x ↦ (truncLocalMomentCLM_two_truncField_le hG N hw x).trans_eq
          (by ring)) (hsum_m2.mul_left _)
    _ = B * truncGlobalMomentCLM S N 2 w * ∑' x : S, truncLocalMomentCLM S N 2 x w :=
        hsum_m2.tsum_mul_left _
    _ = B * (truncGlobalMomentCLM S N 2 w) ^ 2 := by rw [hm2_eq, sq]; ring

private lemma truncGlobalMomentCLM_three_truncField_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) :
    truncGlobalMomentCLM S N 3 (truncField hG N w) ≤
      3 * B * truncGlobalMomentCLM S N 2 w * truncGlobalMomentCLM S N 3 w := by
  rw [truncGlobalMomentCLM_pow_truncField hG N 3 (by omega) w]
  have hsub_le :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (3 - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (3 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x ≤
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        (((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
            ((p.2.1 + 1 : ℕ) : ℝ) -
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ)) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin N × Fin N ↦
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (3 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x)
      (Finset.filter_subset (fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)) Finset.univ)
      fun p _ _ ↦
        mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (tsum_nonneg fun x ↦ truncGainTerm_nonneg hG p.1 p.2 hw x)
    have hd := Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)))
      (fun p ↦ ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
        ((p.2.1 + 1 : ℕ) : ℝ) * ∑' x : S, truncGainTerm G p.1 p.2 w w x)
      (fun p ↦ ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ) *
        ∑' x : S, truncGainTerm G p.1 p.2 w w x)
    calc (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (3 - 1) *
              ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
              ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
          ∑ p : Fin N × Fin N,
            ((p.1.1 + 1 : ℕ) : ℝ) ^ (3 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
              ∑' x : S, truncGainTerm G p.1 p.2 w w x
        ≤ (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
              ((p.2.1 + 1 : ℕ) : ℝ) * ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ) *
              ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
          simp only [Nat.reduceSub, Nat.reduceAdd] at hs ⊢
          exact sub_le_sub_left hs _
      _ = _ := by
          rw [← hd]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hterm (p : Fin N × Fin N) :
      (((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
          ((p.2.1 + 1 : ℕ) : ℝ) -
        ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ)) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x =
        (2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
    push_cast; ring
  have hle_all :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        (2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) ≤
      ∑ p : Fin N × Fin N,
        (2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
      mul_nonneg (by positivity) (tsum_nonneg fun x ↦ truncGainTerm_nonneg hG p.1 p.2 hw x)
  have hbound :
      (∑ p : Fin N × Fin N,
        (2 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) ≤
      3 * B * truncGlobalMomentCLM S N 2 w * truncGlobalMomentCLM S N 3 w := by
    rw [Fintype.sum_prod_type]
    have hpt (j l : Fin N) :
        (2 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 3) *
            ∑' x : S, truncGainTerm G j l w w x ≤
          2 * B * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x)) *
            (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) +
          B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
            (((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y)) := by
      have htg := tsum_truncGainTerm_le hG j l hw
      have h1 : (2 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 3) *
            ∑' x : S, truncGainTerm G j l w w x ≤
          (2 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
            ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 3) *
            (B * (∑' x : S, w (j, x)) * ∑' y : S, w (l, y)) :=
        mul_le_mul_of_nonneg_left htg (by positivity)
      exact h1.trans_eq (by ring)
    calc ∑ j : Fin N, ∑ l : Fin N,
          (2 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
            ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 3) *
            ∑' x : S, truncGainTerm G j l w w x
        ≤ ∑ j : Fin N, ∑ l : Fin N,
            (2 * B * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x)) *
              (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) +
            B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
              (((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y))) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hpt j l
      _ = 3 * B * truncGlobalMomentCLM S N 2 w * truncGlobalMomentCLM S N 3 w := by
          simp_rw [Finset.sum_add_distrib]
          rw [truncGlobalMomentCLM_apply, truncGlobalMomentCLM_apply]
          have hs1 : (∑ j : Fin N, ∑ l : Fin N,
              2 * B * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x)) *
                (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y))) =
              2 * B * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x)) *
                (∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) := by
            calc ∑ j : Fin N, ∑ l : Fin N,
                  2 * B * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x)) *
                    (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y))
                = ∑ j : Fin N, (2 * B * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) :=
                  Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
              _ = (∑ j : Fin N, 2 * B * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) :=
                  (Finset.sum_mul _ _ _).symm
              _ = _ := by rw [← Finset.mul_sum]
          have hs2 : (∑ j : Fin N, ∑ l : Fin N,
              B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
                (((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y))) =
              B * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
                (∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y)) := by
            calc ∑ j : Fin N, ∑ l : Fin N,
                  B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
                    (((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y))
                = ∑ j : Fin N, (B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y) :=
                  Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
              _ = (∑ j : Fin N, B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 3 * ∑' y : S, w (l, y) :=
                  (Finset.sum_mul _ _ _).symm
              _ = _ := by rw [← Finset.mul_sum]
          rw [hs1, hs2]; ring
  calc _ ≤ _ := hsub_le
    _ = _ := Finset.sum_congr rfl fun p _ ↦ hterm p
    _ ≤ _ := hle_all.trans hbound

private lemma truncGlobalMomentCLM_four_truncField_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) :
    truncGlobalMomentCLM S N 4 (truncField hG N w) ≤
      7 * B * truncGlobalMomentCLM S N 2 w * truncGlobalMomentCLM S N 4 w := by
  rw [truncGlobalMomentCLM_pow_truncField hG N 4 (by omega) w]
  have hsub_le :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (4 - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (4 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x ≤
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        (((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
            ((p.2.1 + 1 : ℕ) : ℝ) -
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 5 * ((p.2.1 + 1 : ℕ) : ℝ)) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin N × Fin N ↦
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (4 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x)
      (Finset.filter_subset (fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)) Finset.univ)
      fun p _ _ ↦
        mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (tsum_nonneg fun x ↦ truncGainTerm_nonneg hG p.1 p.2 hw x)
    have hd := Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)))
      (fun p ↦ ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
        ((p.2.1 + 1 : ℕ) : ℝ) * ∑' x : S, truncGainTerm G p.1 p.2 w w x)
      (fun p ↦ ((p.1.1 + 1 : ℕ) : ℝ) ^ 5 * ((p.2.1 + 1 : ℕ) : ℝ) *
        ∑' x : S, truncGainTerm G p.1 p.2 w w x)
    calc (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (4 - 1) *
              ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
              ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
          ∑ p : Fin N × Fin N,
            ((p.1.1 + 1 : ℕ) : ℝ) ^ (4 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
              ∑' x : S, truncGainTerm G p.1 p.2 w w x
        ≤ (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
              ((p.2.1 + 1 : ℕ) : ℝ) * ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
              (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
            ((p.1.1 + 1 : ℕ) : ℝ) ^ 5 * ((p.2.1 + 1 : ℕ) : ℝ) *
              ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
          simp only [Nat.reduceSub, Nat.reduceAdd] at hs ⊢
          exact sub_le_sub_left hs _
      _ = _ := by
          rw [← hd]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hterm (p : Fin N × Fin N) :
      (((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ 3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 *
          ((p.2.1 + 1 : ℕ) : ℝ) -
        ((p.1.1 + 1 : ℕ) : ℝ) ^ 5 * ((p.2.1 + 1 : ℕ) : ℝ)) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x =
        (3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 4) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
    push_cast; ring
  have hle_all :
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        (3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 4) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) ≤
      ∑ p : Fin N × Fin N,
        (3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 4) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
      mul_nonneg (by positivity) (tsum_nonneg fun x ↦ truncGainTerm_nonneg hG p.1 p.2 hw x)
  have hbound :
      (∑ p : Fin N × Fin N,
        (3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 4 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 2 +
          3 * ((p.1.1 + 1 : ℕ) : ℝ) ^ 3 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 3 +
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) ^ 4) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) ≤
      7 * B * truncGlobalMomentCLM S N 2 w * truncGlobalMomentCLM S N 4 w := by
    rw [Fintype.sum_prod_type]
    have hpt (j l : Fin N) :
        (3 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
          3 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 3 +
          ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4) *
            ∑' x : S, truncGainTerm G j l w w x ≤
          (9 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x)) *
            (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) +
          (5 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
            (((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y)) := by
      have htg := tsum_truncGainTerm_le hG j l hw
      have hsq : 2 * (((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 3) ≤
          ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
          ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4 := by
        nlinarith [sq_nonneg (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) -
          ((j.1 + 1 : ℕ) : ℝ) * ((l.1 + 1 : ℕ) : ℝ) ^ 2)]
      have hpoly : 3 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
          3 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 3 +
          ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4 ≤
          (9 / 2 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
          (5 / 2 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4 := by linarith
      have hB_nn : 0 ≤ B * (∑' x : S, w (j, x)) * ∑' y : S, w (l, y) :=
        mul_nonneg (mul_nonneg hG.nonneg_bound (tsum_nonneg fun x ↦ hw (j, x)))
          (tsum_nonneg fun y ↦ hw (l, y))
      calc (3 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
            3 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 3 +
            ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4) *
              ∑' x : S, truncGainTerm G j l w w x
          ≤ (3 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
              3 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 3 +
              ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4) *
              (B * (∑' x : S, w (j, x)) * ∑' y : S, w (l, y)) :=
            mul_le_mul_of_nonneg_left htg (by positivity)
        _ ≤ ((9 / 2 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
              (5 / 2 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4) *
              (B * (∑' x : S, w (j, x)) * ∑' y : S, w (l, y)) :=
            mul_le_mul_of_nonneg_right hpoly hB_nn
        _ = _ := by ring
    calc ∑ j : Fin N, ∑ l : Fin N,
          (3 * ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ((l.1 + 1 : ℕ) : ℝ) ^ 2 +
            3 * ((j.1 + 1 : ℕ) : ℝ) ^ 3 * ((l.1 + 1 : ℕ) : ℝ) ^ 3 +
            ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ((l.1 + 1 : ℕ) : ℝ) ^ 4) *
            ∑' x : S, truncGainTerm G j l w w x
        ≤ ∑ j : Fin N, ∑ l : Fin N,
            ((9 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x)) *
              (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) +
            (5 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
              (((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y))) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hpt j l
      _ = 7 * B * truncGlobalMomentCLM S N 2 w * truncGlobalMomentCLM S N 4 w := by
          simp_rw [Finset.sum_add_distrib]
          rw [truncGlobalMomentCLM_apply, truncGlobalMomentCLM_apply]
          have hs1 : (∑ j : Fin N, ∑ l : Fin N,
              (9 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x)) *
                (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y))) =
              (9 / 2 : ℝ) * B * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x)) *
                (∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y)) := by
            calc ∑ j : Fin N, ∑ l : Fin N,
                  (9 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x)) *
                    (((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y))
                = ∑ j : Fin N, ((9 / 2 : ℝ) * B *
                    (((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) :=
                  Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
              _ = (∑ j : Fin N, (9 / 2 : ℝ) * B *
                    (((j.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' y : S, w (l, y) :=
                  (Finset.sum_mul _ _ _).symm
              _ = _ := by rw [← Finset.mul_sum]
          have hs2 : (∑ j : Fin N, ∑ l : Fin N,
              (5 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
                (((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y))) =
              (5 / 2 : ℝ) * B * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
                (∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y)) := by
            calc ∑ j : Fin N, ∑ l : Fin N,
                  (5 / 2 : ℝ) * B * (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x)) *
                    (((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y))
                = ∑ j : Fin N, ((5 / 2 : ℝ) * B *
                    (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y) :=
                  Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
              _ = (∑ j : Fin N, (5 / 2 : ℝ) * B *
                    (((j.1 + 1 : ℕ) : ℝ) ^ 2 * ∑' x : S, w (j, x))) *
                    ∑ l : Fin N, ((l.1 + 1 : ℕ) : ℝ) ^ 4 * ∑' y : S, w (l, y) :=
                  (Finset.sum_mul _ _ _).symm
              _ = _ := by rw [← Finset.mul_sum]
          rw [hs1, hs2]; ring
  calc _ ≤ _ := hsub_le
    _ = _ := Finset.sum_congr rfl fun p _ ↦ hterm p
    _ ≤ _ := hle_all.trans hbound

private lemma exp_gronwall_bound {f M f' : ℝ → ℝ} {c B : ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_der : ∀ s ≥ 0, HasDerivAt f (f' s) s)
    (hf_ineq : ∀ s ≥ 0, f' s ≤ c * B * M s * f s)
    (hM_cont : Continuous M) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (c * B * ∫ s in (0 : ℝ)..t, M s) := by
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, M s
  have hI_der (r : ℝ) : HasDerivAt I (M r) r :=
    intervalIntegral.integral_hasDerivAt_right (hM_cont.intervalIntegrable _ _)
      hM_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hM_cont.continuousAt
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-(c * B * I r)) * f r
  have hI_cont : ContinuousOn I (Icc 0 t) :=
    uIcc_of_le ht ▸ intervalIntegral.continuousOn_primitive_interval'
      (hM_cont.intervalIntegrable 0 t) left_mem_uIcc
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont).neg).mul
      (hf_cont.mono Icc_subset_Ici_self)
  have hψ_der (r : ℝ) (hr : r ∈ interior (Icc 0 t)) :
      HasDerivAt ψ (Real.exp (-(c * B * I r)) * (f' r - c * B * M r * f r)) r := by
    rw [interior_Icc] at hr
    have h1 : HasDerivAt (fun s ↦ Real.exp (-(c * B * I s)))
        (Real.exp (-(c * B * I r)) * -(c * B * M r)) r :=
      ((hI_der r).const_mul (c * B)).neg.exp
    exact (h1.mul (hf_der r hr.1.le)).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ_cont
      (fun r hr ↦ (hψ_der r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    rw [(hψ_der r hr).deriv]
    rw [interior_Icc] at hr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (hf_ineq r hr.1.le))
  have hle := hψ_anti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hψ0 : ψ 0 = f 0 := by simp [ψ, hI0]
  rw [hψ0] at hle
  calc f t = Real.exp (c * B * I t) * ψ t := by
        dsimp [ψ]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * B * I t) * f 0 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = f 0 * Real.exp (c * B * ∫ s in (0 : ℝ)..t, M s) := by ring

private lemma truncLocalMoment_zero_le_init {N : ℕ+} {lam0 : ℕ+ → S → ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) {m : ℕ}
    (hm_loc : ∀ x, localMomentENN (fun _ ↦ lam0) m x 0 < ⊤) (x : S) :
    truncLocalMomentCLM S N m x (truncInit N h0 hM2_loc hM2_glob) ≤
      localMoment (fun _ ↦ lam0) m x 0 := by
  have hsum_m : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * lam0 k x :=
    (localMomentENN_lt_top_iff (fun k ↦ h0 k x)).1 (hm_loc x)
  rw [truncLocalMomentCLM_apply, localMoment_def]
  have heq : (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ m * truncInit N h0 hM2_loc hM2_glob (j, x)) =
      ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ m * lam0 i x :=
    Finset.sum_nbij' truncSize
      (fun i ↦ if h : (i : ℕ) ≤ N then ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ else ⟨0, N.pos⟩)
      (fun j _ ↦ Finset.mem_Icc.2 ⟨(truncSize j).pos, truncSize_le j⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by
        have hle : ((truncSize j : ℕ+) : ℕ) ≤ N := truncSize_le j
        simp only [hle, ↓reduceDIte]
        exact Fin.ext (by simp [truncSize_coe]))
      (fun i hi ↦ by
        have hle : (i : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
        simp only [hle, ↓reduceDIte]
        exact PNat.coe_inj.1 (by have := i.pos; simp [truncSize_coe]; omega))
      fun j _ ↦ rfl
  rw [heq]
  exact hsum_m.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun k _ ↦
    mul_nonneg (by positivity) (h0 k x)

private lemma truncGlobalMoment_zero_le_init {N : ℕ+} {lam0 : ℕ+ → S → ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) {m : ℕ}
    (hm_glob : globalMomentENN (fun _ ↦ lam0) m 0 < ⊤) :
    truncGlobalMomentCLM S N m (truncInit N h0 hM2_loc hM2_glob) ≤
      globalMoment (fun _ ↦ lam0) m 0 := by
  have hloc_fin : ∀ x, localMomentENN (fun _ ↦ lam0) m x 0 < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top hm_glob.ne x
  have hsum_glob : Summable fun x : S ↦ localMoment (fun _ ↦ lam0) m x 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hm_glob).2
  have hsum_loc : Summable fun x : S ↦
      truncLocalMomentCLM S N m x (truncInit N h0 hM2_loc hM2_glob) := by
    simp_rw [truncLocalMomentCLM_apply]
    exact summable_sum fun j _ ↦
      (truncSpace_summable_site (truncInit N h0 hM2_loc hM2_glob) j).mul_left _
  have hswap : truncGlobalMomentCLM S N m (truncInit N h0 hM2_loc hM2_glob) =
      ∑' x : S, truncLocalMomentCLM S N m x (truncInit N h0 hM2_loc hM2_glob) := by
    simp_rw [truncGlobalMomentCLM_apply, truncLocalMomentCLM_apply]
    rw [Summable.tsum_finsetSum fun j _ ↦
      (truncSpace_summable_site (truncInit N h0 hM2_loc hM2_glob) j).mul_left _]
    exact Finset.sum_congr rfl fun j _ ↦
      ((truncSpace_summable_site (truncInit N h0 hM2_loc hM2_glob) j).tsum_mul_left _).symm
  rw [hswap, globalMoment_def]
  exact hsum_loc.tsum_le_tsum
    (fun x ↦ truncLocalMoment_zero_le_init h0 hM2_loc hM2_glob hloc_fin x) hsum_glob

/-- Riccati upper barrier for the truncated second moment:
$M_2^{(N)}(t) \le M_2(0) / (1 - B M_2(0) t)$ for $t \ge 0$ with $B M_2(0) t < 1$
(`prop:coag-truncated-system` (iii)). -/
theorem truncSol_m2_barrier [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    {t : ℝ} (ht : 0 ≤ t) (ht_bar : B = 0 ∨ B * globalMoment (fun _ ↦ lam0) 2 0 * t < 1) :
    globalMoment (truncSolSeq N hG h0 hM2_loc hM2_glob) 2 t ≤
      globalMoment (fun _ ↦ lam0) 2 0 / (1 - B * globalMoment (fun _ ↦ lam0) 2 0 * t) := by
  let u := truncSol N hG h0 hM2_loc hM2_glob
  let M₂ : ℝ → ℝ := fun s ↦ truncGlobalMomentCLM S N 2 (u s)
  let M20 := globalMoment (fun _ ↦ lam0) 2 0
  have hM₂_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ M₂ s := by
    dsimp [M₂]
    rw [truncGlobalMomentCLM_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
      (tsum_nonneg fun x ↦ truncSol_nonneg (N := N) hG h0 hM2_loc hM2_glob hs (j, x))
  have hM₂_cont : ContinuousOn M₂ (Ici 0) :=
    (truncGlobalMomentCLM S N 2).continuous.continuousOn.comp
      (Continuous.continuousOn (by
        change Continuous (truncSol N hG h0 hM2_loc hM2_glob)
        exact ODE.continuous_globalSolution_apply _ _ _))
      (fun _ _ ↦ Set.mem_univ _)
  have hu_der := (truncSol_m1_and_clamp (N := N) hG h0 hM2_loc hM2_glob).2.2.2
  have hM₂_der (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt M₂ (truncGlobalMomentCLM S N 2 (truncField hG N (u s))) s :=
    (truncGlobalMomentCLM S N 2).hasFDerivAt.comp_hasDerivAt s (hu_der s hs)
  have hM₂_ineq (s : ℝ) (hs : 0 ≤ s) :
      truncGlobalMomentCLM S N 2 (truncField hG N (u s)) ≤ B * (M₂ s) ^ 2 :=
    truncGlobalMomentCLM_two_truncField_le hG N (truncSol_nonneg hG h0 hM2_loc hM2_glob hs)
  have hM₂_0_le : M₂ 0 ≤ M20 := by
    have hu0 : u 0 = truncInit N h0 hM2_loc hM2_glob := ODE.globalSolution_zero _ _ _
    change truncGlobalMomentCLM S N 2 (u 0) ≤ M20
    rw [hu0]
    exact truncGlobalMoment_zero_le_init h0 hM2_loc hM2_glob hM2_glob
  rw [globalMoment_truncSolSeq]
  change M₂ t ≤ M20 / (1 - B * M20 * t)
  rcases hG.nonneg_bound.eq_or_lt with hB0 | hBpos
  · rw [← hB0]
    have hanti : AntitoneOn M₂ (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) hM₂_cont
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hM₂_der s hs.le).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hM₂_der s hs.le).deriv]
          calc truncGlobalMomentCLM S N 2 (truncField hG N (u s))
              ≤ B * (M₂ s) ^ 2 := hM₂_ineq s hs.le
            _ = 0 := by rw [← hB0, zero_mul])
    simpa using (hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht).trans hM₂_0_le
  · have hbar : B * M20 * t < 1 := by
      rcases ht_bar with rfl | h
      · linarith
      · exact h
    have hden_pos : 0 < 1 - B * M20 * t := sub_pos.2 hbar
    have heps_ineq (ε : ℝ) (hε : 0 < ε) :
        (M₂ t + ε) * (1 - B * (M20 + ε) * t) ≤ M20 + ε := by
      let φ : ℝ → ℝ := fun s ↦ (M₂ s + ε)⁻¹ + B * s
      have hφ_pos (s : ℝ) (hs : s ∈ Icc 0 t) : M₂ s + ε ≠ 0 := by
        linarith [hM₂_nn s hs.1]
      have hφ_cont : ContinuousOn φ (Icc 0 t) :=
        ((hM₂_cont.mono Icc_subset_Ici_self).add continuousOn_const).inv₀ hφ_pos |>.add
          (continuousOn_const.mul continuousOn_id)
      have hφ_der (s : ℝ) (hs : s ∈ interior (Icc 0 t)) :
          HasDerivAt φ
            (-(truncGlobalMomentCLM S N 2 (truncField hG N (u s))) / (M₂ s + ε) ^ 2 + B) s := by
        rw [interior_Icc] at hs
        have hinv := ((hM₂_der s hs.1.le).add_const ε).inv (hφ_pos s ⟨hs.1.le, hs.2.le⟩)
        exact (hinv.add ((hasDerivAt_id s).const_mul B)).congr_deriv (by ring)
      have hφ_mono : MonotoneOn φ (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hφ_cont
          (fun s hs ↦ (hφ_der s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
        have hs' := hs; rw [interior_Icc] at hs'
        rw [(hφ_der s hs).deriv]
        have hpos_den : 0 < (M₂ s + ε) ^ 2 := sq_pos_of_pos (by linarith [hM₂_nn s hs'.1.le])
        have hnum : 0 ≤ B * (M₂ s + ε) ^ 2 -
            truncGlobalMomentCLM S N 2 (truncField hG N (u s)) := by
          have h1 : (M₂ s) ^ 2 ≤ (M₂ s + ε) ^ 2 := by nlinarith [hM₂_nn s hs'.1.le]
          have h2 : B * (M₂ s) ^ 2 ≤ B * (M₂ s + ε) ^ 2 := mul_le_mul_of_nonneg_left h1 hBpos.le
          linarith [hM₂_ineq s hs'.1.le]
        calc 0 ≤ (B * (M₂ s + ε) ^ 2 -
              truncGlobalMomentCLM S N 2 (truncField hG N (u s))) / (M₂ s + ε) ^ 2 :=
              div_nonneg hnum hpos_den.le
          _ = -(truncGlobalMomentCLM S N 2 (truncField hG N (u s))) / (M₂ s + ε) ^ 2 + B := by
              rw [sub_div, mul_div_cancel_right₀ _ hpos_den.ne']; ring
      have hle := hφ_mono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      dsimp [φ] at hle
      simp only [mul_zero, add_zero] at hle
      have h0_pos : 0 < M₂ 0 + ε := by linarith [hM₂_nn 0 le_rfl]
      have hM20_pos : 0 < M20 + ε := by linarith [hM₂_nn 0 le_rfl, hM₂_0_le]
      have ht_pos : 0 < M₂ t + ε := by linarith [hM₂_nn t ht]
      have hinv_le : (M20 + ε)⁻¹ ≤ (M₂ 0 + ε)⁻¹ := inv_anti₀ h0_pos (by linarith [hM₂_0_le])
      have hstep : (M20 + ε)⁻¹ - B * t ≤ (M₂ t + ε)⁻¹ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hstep (mul_pos ht_pos hM20_pos).le
      calc (M₂ t + ε) * (1 - B * (M20 + ε) * t)
          = ((M20 + ε)⁻¹ - B * t) * ((M₂ t + ε) * (M20 + ε)) := by field_simp
        _ ≤ (M₂ t + ε)⁻¹ * ((M₂ t + ε) * (M20 + ε)) := hmul
        _ = M20 + ε := by field_simp
    have hlim_l : Tendsto (fun ε : ℝ ↦ (M₂ t + ε) * (1 - B * (M20 + ε) * t)) (𝓝[>] 0)
        (𝓝 (M₂ t * (1 - B * M20 * t))) := by
      have hcont : Continuous fun ε : ℝ ↦ (M₂ t + ε) * (1 - B * (M20 + ε) * t) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_r : Tendsto (fun ε : ℝ ↦ M20 + ε) (𝓝[>] 0) (𝓝 M20) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ M20 + ε).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hprod_le : M₂ t * (1 - B * M20 * t) ≤ M20 := by
      refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
      exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ heps_ineq ε hε)
    exact (le_div_iff₀ hden_pos).2 hprod_le

/-- **Complete properties of the finite-mass-cutoff truncated system
(`prop:coag-truncated-system`).**
Given a bounded nonnegative kernel $0 \le G \le B$ and nonnegative initial data
$\lambda_0$ with finite initial local and global second moments, `truncSol` and `truncSolSeq`
satisfy:
1. Global $C^1$ solution of the truncated ODE on $[0, \infty)$, nonnegativity, and uniqueness among
   nonnegative $C^1$ solutions on $[0, \infty)$;
2. Monotonicity of truncated local and global first moments:
   $m_1^{(N)}(x, t) \le m_1^{(N)}(x, 0) \le m_1(x, 0)$ and $M_1^{(N)}(t) \le M_1(0)$;
3. Riccati second-moment barrier $M_2^{(N)}(t) \le M_2(0) / (1 - B M_2(0) t)$ for
   $0 \le t < (B M_2(0))^{-1}$ (or $t \ge 0$ if $B = 0$), and Gr\"onwall bounds for
   $m_2^{(N)}(x, t)$, $M_3^{(N)}(t)$, and $M_4^{(N)}(t)$. -/
theorem truncSol_props [Nonempty S] (N : ℕ+) {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    let u := truncSol N hG h0 hM2_loc hM2_glob
    let lamN := truncSolSeq N hG h0 hM2_loc hM2_glob
    let M20 := globalMoment (fun _ ↦ lam0) 2 0
    (u 0 = truncInit N h0 hM2_loc hM2_glob ∧
      (∀ t ≥ 0, HasDerivAt u (truncField hG N (u t)) t) ∧
      (∀ t ≥ 0, ∀ p : Fin N × S, 0 ≤ u t p) ∧
      (∀ t ≥ 0, ∀ k : ℕ+, ∀ x : S,
        0 ≤ lamN t k x ∧ ((k : ℕ) > N → lamN t k x = 0)) ∧
      (∀ j : Fin N, ∀ x : S, lamN 0 (truncSize j) x = lam0 (truncSize j) x) ∧
      (∀ t ≥ 0, ∀ j : Fin N, ∀ x : S,
        HasDerivAt (fun s ↦ lamN s (truncSize j) x)
          ((∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
            (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
              (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
              G x y * lamN t i x * lamN t (truncSize j - i) y) -
            ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
              ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N,
                ((i : ℕ) : ℝ) * G x y * lamN t i y) t) ∧
      (∀ v : ℝ → TruncSpace S N,
        ContinuousOn v (Ici 0) →
        v 0 = truncInit N h0 hM2_loc hM2_glob →
        (∀ t ≥ 0, ∀ p, 0 ≤ v t p) →
        (∀ t ≥ 0, HasDerivWithinAt v (truncField hG N (v t)) (Ici 0) t) →
        ∀ t ≥ 0, v t = u t)) ∧
    (∀ t ≥ 0, ∀ x : S,
      localMoment lamN 1 x t ≤ localMoment lamN 1 x 0 ∧
      localMoment lamN 1 x 0 ≤ localMoment (fun _ ↦ lam0) 1 x 0 ∧
      globalMoment lamN 1 t ≤ globalMoment (fun _ ↦ lam0) 1 0) ∧
    ((∀ t ≥ 0, B = 0 ∨ B * M20 * t < 1 →
        globalMoment lamN 2 t ≤ M20 / (1 - B * M20 * t)) ∧
      (∀ t ≥ 0, ∀ x : S,
        localMoment lamN 2 x t ≤
          localMoment (fun _ ↦ lam0) 2 x 0 *
            Real.exp (B * ∫ s in (0 : ℝ)..t, globalMoment lamN 2 s)) ∧
      (globalMomentENN (fun _ ↦ lam0) 3 0 < ⊤ → ∀ t ≥ 0,
        globalMoment lamN 3 t ≤
          globalMoment (fun _ ↦ lam0) 3 0 *
            Real.exp (3 * B * ∫ s in (0 : ℝ)..t, globalMoment lamN 2 s)) ∧
      (globalMomentENN (fun _ ↦ lam0) 4 0 < ⊤ → ∀ t ≥ 0,
        globalMoment lamN 4 t ≤
          globalMoment (fun _ ↦ lam0) 4 0 *
            Real.exp (7 * B * ∫ s in (0 : ℝ)..t, globalMoment lamN 2 s))) := by
  intro u lamN M20
  have hm1_pkg := truncSol_m1_and_clamp (N := N) hG h0 hM2_loc hM2_glob
  have hu0 : truncSol N hG h0 hM2_loc hM2_glob 0 = truncInit N h0 hM2_loc hM2_glob :=
    ODE.globalSolution_zero _ _ _
  have hu0' : u 0 = truncInit N h0 hM2_loc hM2_glob := hu0
  have hu_cont : Continuous u := ODE.continuous_globalSolution_apply _ _ _
  have hu_der := hm1_pkg.2.2.2
  have hu_nn : ∀ t ≥ 0, ∀ p : Fin N × S, 0 ≤ u t p := fun t ht p ↦
    truncSol_nonneg hG h0 hM2_loc hM2_glob ht p
  have hlam_props : ∀ t ≥ 0, ∀ k : ℕ+, ∀ x : S,
      0 ≤ lamN t k x ∧ ((k : ℕ) > N → lamN t k x = 0) := by
    intro t ht k x
    refine ⟨?_, fun hk ↦ ?_⟩
    · dsimp only [lamN]; rw [truncSolSeq_def]
      split_ifs
      · exact hu_nn t ht _
      · exact le_rfl
    · have hnot : ¬ (k : ℕ) ≤ N := by omega
      dsimp only [lamN]; rw [truncSolSeq_def]
      simp [hnot]
  have hlam0_eq (j : Fin N) (x : S) : lamN 0 (truncSize j) x = lam0 (truncSize j) x := by
    dsimp only [lamN]; rw [truncSolSeq_eq_truncSol, hu0, truncInit_apply]
  have hint_eq (t : ℝ) :
      (∫ s in (0 : ℝ)..t, globalMoment lamN 2 s) =
        ∫ s in (0 : ℝ)..t, truncGlobalMomentCLM S N 2 (u s) :=
    intervalIntegral.integral_congr fun s _ ↦
      globalMoment_truncSolSeq hG h0 hM2_loc hM2_glob 2 s
  have hM2_cont_all : Continuous (fun s ↦ truncGlobalMomentCLM S N 2 (u s)) :=
    (truncGlobalMomentCLM S N 2).continuous.comp hu_cont
  refine ⟨⟨hu0, hu_der, hu_nn, hlam_props, hlam0_eq,
      fun t ht j x ↦ truncSol_ode_coord hG h0 hM2_loc hM2_glob ht j x,
      fun v hv_cont hv0 hv_nn hv_der t ht ↦
        truncSol_unique hG h0 hM2_loc hM2_glob hv_cont hv0 hv_nn hv_der ht⟩, ?_, ?_⟩
  · intro t ht x
    have hloc1 : localMoment lamN 1 x t ≤ localMoment lamN 1 x 0 := by
      rw [localMoment_truncSolSeq, localMoment_truncSolSeq]
      exact hm1_pkg.1 x le_rfl ht ht
    have hloc0 : localMoment lamN 1 x 0 ≤ localMoment (fun _ ↦ lam0) 1 x 0 := by
      rw [localMoment_truncSolSeq, hu0]
      exact truncLocalMoment_zero_le_init h0 hM2_loc hM2_glob
        (fun z ↦ (localMomentENN_mono_degree (by norm_num : 1 ≤ 2) (fun i ↦ h0 i z)).trans_lt
          (hM2_loc z)) x
    have hglob1 : globalMoment lamN 1 t ≤ globalMoment (fun _ ↦ lam0) 1 0 := by
      rw [globalMoment_truncSolSeq, truncGlobalMomentCLM_apply]
      have hm1_sum_t : Summable fun y : S ↦ truncLocalMomentCLM S N 1 y (u t) := by
        simp_rw [truncLocalMomentCLM_apply]
        exact summable_sum fun j _ ↦ (truncSpace_summable_site (u t) j).mul_left _
      have hm1_swap : (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 1 * ∑' y : S, u t (j, y)) =
          ∑' y : S, truncLocalMomentCLM S N 1 y (u t) := by
        simp_rw [truncLocalMomentCLM_apply]
        rw [Summable.tsum_finsetSum fun j _ ↦ (truncSpace_summable_site (u t) j).mul_left _]
        exact Finset.sum_congr rfl fun j _ ↦
          ((truncSpace_summable_site (u t) j).tsum_mul_left _).symm
      rw [hm1_swap, globalMoment_def]
      refine hm1_sum_t.tsum_le_tsum (fun y ↦ ?_)
        ((globalMomentENN_lt_top_iff h0).1 (truncSol_clamp_radius h0 hM2_glob)).2
      exact (hm1_pkg.1 y le_rfl ht ht).trans (by
        change truncLocalMomentCLM S N 1 y (truncSol N hG h0 hM2_loc hM2_glob 0) ≤ _
        rw [hu0]
        exact truncLocalMoment_zero_le_init h0 hM2_loc hM2_glob
          (fun z ↦ (localMomentENN_mono_degree (by norm_num : 1 ≤ 2) (fun i ↦ h0 i z)).trans_lt
            (hM2_loc z)) y)
    exact ⟨hloc1, hloc0, hglob1⟩
  · refine ⟨fun t ht hbar ↦ truncSol_m2_barrier hG h0 hM2_loc hM2_glob ht hbar,
      fun t ht x ↦ ?_, fun hM3 t ht ↦ ?_, fun hM4 t ht ↦ ?_⟩
    · rw [localMoment_truncSolSeq, hint_eq]
      have hf_cont : ContinuousOn (fun s ↦ truncLocalMomentCLM S N 2 x (u s)) (Ici 0) :=
        (truncLocalMomentCLM S N 2 x).continuous.continuousOn.comp hu_cont.continuousOn
          fun _ _ ↦ Set.mem_univ _
      have hgb := exp_gronwall_bound (c := 1) (B := B)
        (f := fun s ↦ truncLocalMomentCLM S N 2 x (u s))
        (M := fun s ↦ truncGlobalMomentCLM S N 2 (u s))
        (f' := fun s ↦ truncLocalMomentCLM S N 2 x (truncField hG N (u s)))
        hf_cont
        (fun s hs ↦ (truncLocalMomentCLM S N 2 x).hasFDerivAt.comp_hasDerivAt s (hu_der s hs))
        (fun s hs ↦ (truncLocalMomentCLM_two_truncField_le hG N (hu_nn s hs) x).trans_eq (by ring))
        hM2_cont_all ht
      rw [one_mul] at hgb
      refine hgb.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [hu0']
      exact truncLocalMoment_zero_le_init h0 hM2_loc hM2_glob hM2_loc x
    · rw [globalMoment_truncSolSeq, hint_eq]
      have hf_cont : ContinuousOn (fun s ↦ truncGlobalMomentCLM S N 3 (u s)) (Ici 0) :=
        (truncGlobalMomentCLM S N 3).continuous.continuousOn.comp hu_cont.continuousOn
          fun _ _ ↦ Set.mem_univ _
      have hgb := exp_gronwall_bound (c := 3) (B := B)
        (f := fun s ↦ truncGlobalMomentCLM S N 3 (u s))
        (M := fun s ↦ truncGlobalMomentCLM S N 2 (u s))
        (f' := fun s ↦ truncGlobalMomentCLM S N 3 (truncField hG N (u s)))
        hf_cont
        (fun s hs ↦ (truncGlobalMomentCLM S N 3).hasFDerivAt.comp_hasDerivAt s (hu_der s hs))
        (fun s hs ↦ truncGlobalMomentCLM_three_truncField_le hG N (hu_nn s hs))
        hM2_cont_all ht
      refine hgb.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [hu0']
      exact truncGlobalMoment_zero_le_init h0 hM2_loc hM2_glob hM3
    · rw [globalMoment_truncSolSeq, hint_eq]
      have hf_cont : ContinuousOn (fun s ↦ truncGlobalMomentCLM S N 4 (u s)) (Ici 0) :=
        (truncGlobalMomentCLM S N 4).continuous.continuousOn.comp hu_cont.continuousOn
          fun _ _ ↦ Set.mem_univ _
      have hgb := exp_gronwall_bound (c := 7) (B := B)
        (f := fun s ↦ truncGlobalMomentCLM S N 4 (u s))
        (M := fun s ↦ truncGlobalMomentCLM S N 2 (u s))
        (f' := fun s ↦ truncGlobalMomentCLM S N 4 (truncField hG N (u s)))
        hf_cont
        (fun s hs ↦ (truncGlobalMomentCLM S N 4).hasFDerivAt.comp_hasDerivAt s (hu_der s hs))
        (fun s hs ↦ truncGlobalMomentCLM_four_truncField_le hG N (hu_nn s hs))
        hM2_cont_all ht
      refine hgb.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [hu0']
      exact truncGlobalMoment_zero_le_init h0 hM2_loc hM2_glob hM4

end TruncatedSystem

end Coagulation
