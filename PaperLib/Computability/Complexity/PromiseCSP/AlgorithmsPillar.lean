module

public import PaperLib.Computability.Complexity.PromiseCSP.Algorithms
import PaperLib.Computability.Complexity.PromiseCSP.IntegerLinear
import PaperLib.Computability.Complexity.PromiseCSP.LinearProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Solvability of the `AIP` and `BLP + AIP` Relaxations

This module proves under standard Lean axioms that the Basic Affine Integer Programming relaxation
(`AIP`) and the combined Basic Linear Programming and Affine Integer Programming relaxation
(`BLP + AIP`) run in deterministic polynomial time for every finite relational template over a
finite vocabulary (`PaperLib.Computability.PCSP.aip_mem_promiseP` and `blpAip_mem_promiseP`),
together with elementary base-case tractability and $3$-coloring sharpness counterexamples.

Given a fixed finite relational template $\mathbf{A}$ over a finite vocabulary `v` and an encoded
input structure $\mathbf{X}$, we compile the variable and active-tuple weight equations of
$\mathbf{X}$ into an explicit integer linear equation system in polynomial time:
1. For `AIP`, we invoke the polynomial-time modular-Hermite integer linear solver `decideIntLinear`
   (Kannan–Bachem 1979; Domich–Kannan–Trotter 1987).
2. For `BLP + AIP` (Brakensiek–Guruswami–Wrochna–Živný 2020, Theorem 4), we test nonnegative
   rational feasibility via Khachiyan's polynomial-time linear-programming solver `decideLP`,
   identify every coordinate forced to zero across all `BLP` solutions via Charnes–Cooper
   homogenized linear programs (recording a maximum-support convex combination), and invoke
   `decideIntLinear` on the support-restricted affine system.

## Main results

- `PaperLib.Computability.PCSP.aip_mem_promiseP`: if `AIP` solves
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$, then
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B}) \in \mathrm{PromiseP}$.
- `PaperLib.Computability.PCSP.blpAip_mem_promiseP`: if `BLP + AIP` solves
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$, then
  $\mathrm{PCSP}(\mathbf{A}, \mathbf{B}) \in \mathrm{PromiseP}$.
- `PaperLib.Computability.PCSP.pcspProblem_mem_promiseP_of_all_relations_empty` and
  `pcspProblem_mem_promiseP_of_exists_loop`: elementary empty-relation and reflexive-loop
  tractability cases in `PromiseP`.
- `PaperLib.Computability.PCSP.not_blpAipSolves_completeGraph_three` and
  `not_aipSolves_completeGraph_three`: neither `BLP + AIP` nor `AIP` solves $3$-coloring (`K₃`).

## References

- R. Kannan and A. Bachem, *Polynomial algorithms for computing the Smith and Hermite normal
  forms of an integer matrix*, SIAM J. Comput. 8(4), 499–507, 1979, doi:10.1137/0208040.
- L. G. Khachiyan, *A polynomial algorithm in linear programming*, Dokl. Akad. Nauk SSSR 244(5),
  1093–1096, 1979.
- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Brakensiek, V. Guruswami, M. Wrochna, and S. Živný, *The power of the combined basic LP and
  affine relaxation for promise CSPs*, SIAM J. Comput. 49(6), 1232–1248, 2020,
  doi:10.1137/20M1312745.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Cslib.Logic Cslib.Complexity Cslib.LinearAlgebra
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Support-refined rational LP + integer linear equation solver -/

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp

private def EqSatisfied {R : Type*} [CommRing R] (nCols : ℕ)
    (eqs : List (List ℤ × ℤ)) (v : Fin nCols → R) : Prop :=
  ∀ e ∈ eqs, ∑ j : Fin nCols, (e.1.getD j.val 0 : R) * v j = (e.2 : R)

private def zeroColEq (nCols j₀ : ℕ) : List ℤ × ℤ :=
  ((List.range nCols).map fun j => if j = j₀ then 1 else 0, 0)

private theorem eval_zeroColEq {R : Type*} [CommRing R] {nCols : ℕ}
    (j₀ : Fin nCols) (v : Fin nCols → R) :
    (∑ j : Fin nCols, ((zeroColEq nCols j₀.val).1.getD j.val 0 : R) * v j) = v j₀ := by
  rw [Fintype.sum_eq_single j₀ fun j hj => by
    have hne : j.val ≠ j₀.val := fun h => hj (Fin.ext h)
    rw [zeroColEq, getD_map_range _ 0 j.isLt]; simp [hne] ]
  rw [zeroColEq, getD_map_range _ 0 j₀.isLt]; simp

private def eqRowsToSys (nCols : ℕ) (eqs : List (List ℤ × ℤ)) : IntLinearEq :=
  { matrix := ⟨eqs.length, nCols, eqs.map fun e => (List.range nCols).map fun j => e.1.getD j 0⟩
    rhs := eqs.map Prod.snd }

private theorem decideIntLinear_eqRowsToSys_iff (nCols : ℕ) (eqs : List (List ℤ × ℤ)) :
    decideIntLinear (eqRowsToSys nCols eqs) = true ↔
      ∃ w : Fin nCols → ℤ, EqSatisfied nCols eqs w := by
  rw [decideIntLinear_eq_true_iff]
  change (∃ w : Fin nCols → ℤ, _) ↔ _
  refine exists_congr fun w => ?_
  have hrow : ∀ (idx : ℕ) (hi : idx < eqs.length),
      ((eqRowsToSys nCols eqs).matrix.toMatrix.mulVec w) ⟨idx, hi⟩ =
        ∑ j : Fin nCols, (eqs.getD idx ([], 0)).1.getD j.val 0 * w j := fun idx hi => by
    simp only [Matrix.mulVec, dotProduct, Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry,
      eqRowsToSys]
    refine Finset.sum_congr rfl fun j _ => ?_
    have him : idx < (eqs.map fun e : List ℤ × ℤ =>
        (List.range nCols).map fun k => e.1.getD k 0).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ him, List.getD_eq_getElem _ _ hi, List.getElem_map,
      getD_map_range _ 0 j.isLt]
  have hrhs : ∀ (idx : ℕ) (hi : idx < eqs.length),
      (eqRowsToSys nCols eqs).rhs.getD idx 0 = (eqs.getD idx ([], 0)).2 := fun idx hi => by
    simp only [eqRowsToSys]
    have him : idx < (eqs.map Prod.snd).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ him, List.getD_eq_getElem _ _ hi, List.getElem_map]
  constructor
  · intro hw e he
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    have h := congrFun hw ⟨idx, hidx⟩
    dsimp only at h
    rw [hrow idx hidx, hrhs idx hidx, List.getD_eq_getElem _ _ hidx] at h
    simpa using h
  · intro hw; ext ⟨idx, hi⟩; dsimp only
    have h := hw (eqs.getD idx ([], 0)) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    rw [hrow idx hi, hrhs idx hi]; simpa using h

private def decideBLPAIPEqs (nCols : ℕ) (eqs : List (List ℤ × ℤ)) : Bool :=
  if decideNonnegEqLP nCols eqs then
    let forced := (List.range nCols).filter fun j => !decideCoordPosLP nCols eqs j
    decideIntLinear (eqRowsToSys nCols (eqs ++ forced.map (zeroColEq nCols)))
  else false

private theorem decideBLPAIPEqs_eq_true_iff (nCols : ℕ) (eqs : List (List ℤ × ℤ))
    (hub : ∀ r : Fin nCols → ℚ, (∀ j, 0 ≤ r j) → EqSatisfied nCols eqs r → ∀ j, r j ≤ 1) :
    decideBLPAIPEqs nCols eqs = true ↔
      ∃ (r : Fin nCols → ℚ) (w : Fin nCols → ℤ),
        (∀ j, 0 ≤ r j) ∧ EqSatisfied nCols eqs r ∧ EqSatisfied nCols eqs w ∧
          (∀ j, r j = 0 → w j = 0) := by
  unfold decideBLPAIPEqs
  constructor
  · intro hdec
    by_cases hlp : decideNonnegEqLP nCols eqs = true
    · simp only [hlp, ↓reduceIte] at hdec
      obtain ⟨r₀, hr₀_nn, hr₀_eq⟩ := (decideNonnegEqLP_eq_true_iff nCols eqs).mp hlp
      obtain ⟨w, hw_all⟩ := (decideIntLinear_eqRowsToSys_iff nCols _).mp hdec
      have hw_eq : EqSatisfied nCols eqs w := fun e he => hw_all e (List.mem_append_left _ he)
      have hw_zero : ∀ j : Fin nCols, decideCoordPosLP nCols eqs j.val = false → w j = 0 :=
        fun j hjf => by
          have hmem : j.val ∈ (List.range nCols).filter
              (fun k => !decideCoordPosLP nCols eqs k) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, by simp [hjf]⟩
          have he := hw_all (zeroColEq nCols j.val)
            (List.mem_append_right _ (List.mem_map.mpr ⟨j.val, hmem, rfl⟩))
          rw [eval_zeroColEq j w] at he; simpa [zeroColEq] using he
      let S : Finset (Fin nCols) :=
        Finset.univ.filter fun k => decideCoordPosLP nCols eqs k.val = true
      have hS_ex : ∀ k ∈ S,
          ∃ rk : Fin nCols → ℚ, (∀ j, 0 ≤ rk j) ∧ EqSatisfied nCols eqs rk ∧ 0 < rk k :=
        fun k hk => (decideCoordPosLP_eq_true_iff eqs k (fun r h1 h2 => hub r h1 h2 k)).mp
          (Finset.mem_filter.mp hk).2
      by_cases hSne : S.Nonempty
      · let rk : Fin nCols → Fin nCols → ℚ := fun k =>
          if hk : k ∈ S then Classical.choose (hS_ex k hk) else r₀
        have hrk_nn : ∀ k ∈ S, ∀ j, 0 ≤ rk k j := fun k hk => by
          simpa [rk, hk] using (Classical.choose_spec (hS_ex k hk)).1
        have hrk_eq : ∀ k ∈ S, EqSatisfied nCols eqs (rk k) := fun k hk => by
          simpa [rk, hk] using (Classical.choose_spec (hS_ex k hk)).2.1
        have hrk_pos : ∀ k ∈ S, 0 < rk k k := fun k hk => by
          simpa [rk, hk] using (Classical.choose_spec (hS_ex k hk)).2.2
        have hcard_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hSne.card_pos
        refine ⟨fun j => (∑ k ∈ S, rk k j) / (S.card : ℚ), w,
          fun j => div_nonneg (Finset.sum_nonneg fun k hk => hrk_nn k hk j) hcard_pos.le,
          fun e he => ?_, hw_eq, fun j hrj => ?_⟩
        · calc ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * ((∑ k ∈ S, rk k j) / (S.card : ℚ))
              = (∑ j : Fin nCols, ∑ k ∈ S, (e.1.getD j.val 0 : ℚ) * rk k j) / (S.card : ℚ) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← mul_div_assoc, Finset.mul_sum]
            _ = (∑ k ∈ S, ∑ j : Fin nCols, (e.1.getD j.val 0 : ℚ) * rk k j) / (S.card : ℚ) := by
                rw [Finset.sum_comm]
            _ = (∑ _k ∈ S, (e.2 : ℚ)) / (S.card : ℚ) := by
                congr 1; exact Finset.sum_congr rfl fun k hk => hrk_eq k hk e he
            _ = (e.2 : ℚ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
        · by_cases hjS : j ∈ S
          · exact absurd hrj (div_pos
              (Finset.sum_pos' (fun k hk => hrk_nn k hk j) ⟨j, hjS, hrk_pos j hjS⟩) hcard_pos).ne'
          · refine hw_zero j ?_
            cases h : decideCoordPosLP nCols eqs j.val
            · rfl
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hjS
      · refine ⟨r₀, w, hr₀_nn, hr₀_eq, hw_eq, fun j _ => hw_zero j ?_⟩
        cases h : decideCoordPosLP nCols eqs j.val
        · rfl
        · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩ hSne
    · simp [hlp] at hdec
  · rintro ⟨r, w, hr_nn, hr_eq, hw_eq, href⟩
    have hlp : decideNonnegEqLP nCols eqs = true :=
      (decideNonnegEqLP_eq_true_iff nCols eqs).mpr ⟨r, hr_nn, hr_eq⟩
    simp only [hlp, ↓reduceIte]
    refine (decideIntLinear_eqRowsToSys_iff nCols _).mpr ⟨w, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      Bool.not_eq_true'] at he
    rcases he with he | ⟨k, ⟨hk, hkf⟩, rfl⟩
    · exact hw_eq e he
    · let j : Fin nCols := ⟨k, hk⟩
      have hnot : ¬ (0 < r j) := fun hpos => by
        have ht := (decideCoordPosLP_eq_true_iff eqs j (fun r' h1 h2 => hub r' h1 h2 j)).mpr
          ⟨r, hr_nn, hr_eq, hpos⟩
        rw [hkf] at ht; cases ht
      have hrj : r j = 0 := le_antisymm (le_of_not_gt hnot) (hr_nn j)
      rw [eval_zeroColEq j w]; simpa [zeroColEq] using href j hrj

/-! ### Encoding the `AIP` and `BLP + AIP` relaxation equations of a relational structure -/

private def relOffset {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) : ℕ → ℕ
  | 0 => a.1 * d
  | idx + 1 =>
    relOffset v d a idx +
      if h : idx < v.count then (a.2.getD idx []).length * d ^ v.arity ⟨idx, h⟩ else 0

private theorem relOffset_mono {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) {i j : ℕ} (hij : i ≤ j) :
    relOffset v d a i ≤ relOffset v d a j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private theorem relOffset_succ_lt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) (i : Fin v.count) :
    relOffset v d a (i.val + 1) =
      relOffset v d a i.val + (a.2.getD i.val []).length * d ^ v.arity i := by
  simp [relOffset, i.isLt]

private def relaxCols {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) : ℕ :=
  relOffset v d a v.count

private theorem varCol_lt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) {d : ℕ}
    (a : EncodedStructure) {x c : ℕ} (hx : x < a.1) (hc : c < d) :
    x * d + c < relaxCols v d a := by
  have h1 : x * d + c < a.1 * d :=
    calc x * d + c < x * d + d := by omega
      _ = (x + 1) * d := by ring
      _ ≤ a.1 * d := Nat.mul_le_mul_right d hx
  exact lt_of_lt_of_le h1 (relOffset_mono v d a (Nat.zero_le v.count))

private theorem relCol_lt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) {d : ℕ}
    (a : EncodedStructure) (i : Fin v.count) {m t : ℕ}
    (hm : m < (a.2.getD i.val []).length) (ht : t < d ^ v.arity i) :
    relOffset v d a i.val + m * d ^ v.arity i + t < relaxCols v d a := by
  have h1 : m * d ^ v.arity i + t < (a.2.getD i.val []).length * d ^ v.arity i :=
    calc m * d ^ v.arity i + t < m * d ^ v.arity i + d ^ v.arity i := by omega
      _ = (m + 1) * d ^ v.arity i := by ring
      _ ≤ (a.2.getD i.val []).length * d ^ v.arity i := Nat.mul_le_mul_right _ hm
  have h2 : relOffset v d a i.val + m * d ^ v.arity i + t < relOffset v d a (i.val + 1) := by
    rw [relOffset_succ_lt]; omega
  exact lt_of_lt_of_le h2 (relOffset_mono v d a i.isLt)

private theorem find_rel_block {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) :
    ∀ (idx : ℕ), idx ≤ v.count → ∀ {j : ℕ}, a.1 * d ≤ j → j < relOffset v d a idx →
      ∃ i : Fin v.count, i.val < idx ∧
        relOffset v d a i.val ≤ j ∧ j < relOffset v d a (i.val + 1)
  | 0, _, _, hlo, hhi => absurd hhi (not_lt_of_ge hlo)
  | idx + 1, hidx, j, hlo, hhi => by
    by_cases hlt : j < relOffset v d a idx
    · obtain ⟨i, hi, h1, h2⟩ := find_rel_block v d a idx (by omega) hlo hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨⟨idx, hidx⟩, Nat.lt_succ_self idx, le_of_not_gt hlt, hhi⟩

private def blockSumEq (nCols base len : ℕ) : List ℤ × ℤ :=
  ((List.range nCols).map fun j => if base ≤ j ∧ j < base + len then 1 else 0, 1)

private theorem block_end_var {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) {x : ℕ} (hx : x < a.1) : x * d + d ≤ relaxCols v d a :=
  ((show x * d + d = (x + 1) * d by ring) ▸ Nat.mul_le_mul_right d hx).trans
    (relOffset_mono v d a (Nat.zero_le _))

private theorem block_end_rel {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ)
    (a : EncodedStructure) (i : Fin v.count) {m : ℕ} (hm : m < (a.2.getD i.val []).length) :
    relOffset v d a i.val + m * d ^ v.arity i + d ^ v.arity i ≤ relaxCols v d a := by
  have h1 : m * d ^ v.arity i + d ^ v.arity i ≤ (a.2.getD i.val []).length * d ^ v.arity i :=
    (show m * d ^ v.arity i + d ^ v.arity i = (m + 1) * d ^ v.arity i by ring) ▸
      Nat.mul_le_mul_right _ hm
  have h2 : relOffset v d a i.val + m * d ^ v.arity i + d ^ v.arity i ≤
      relOffset v d a (i.val + 1) := by rw [relOffset_succ_lt]; omega
  exact h2.trans (relOffset_mono v d a i.isLt)

private theorem sum_filter_block {R : Type*} [AddCommMonoid R] {nCols base len : ℕ}
    (hend : base + len ≤ nCols) (g : Fin nCols → R) :
    (∑ j : Fin nCols, if base ≤ j.val ∧ j.val < base + len then g j else 0) =
      ∑ t : Fin len, g ⟨base + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt base) hend⟩ := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_nbij
    (fun t : Fin len => ⟨base + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt base) hend⟩)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
      Nat.add_lt_add_left t.isLt base⟩)
    (fun t₁ _ t₂ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun j hj => by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j.val - base, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ => rfl)

private theorem eval_blockSumEq {R : Type*} [CommRing R] {nCols base len : ℕ}
    (hend : base + len ≤ nCols) (val : Fin nCols → R) :
    (∑ j : Fin nCols, ((blockSumEq nCols base len).1.getD j.val 0 : R) * val j) =
      ∑ t : Fin len, val ⟨base + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt base) hend⟩ := by
  rw [← sum_filter_block hend val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockSumEq, getD_map_range _ 0 j.isLt]; split_ifs <;> simp

private def margEqRow (nCols base len vc : ℕ) (mask : List ℤ) : List ℤ × ℤ :=
  ((List.range nCols).map fun j =>
    (if base ≤ j ∧ j < base + len then mask.getD (j - base) 0 else 0) -
      (if j = vc then 1 else 0), 0)

private theorem eval_margEqRow {R : Type*} [CommRing R] {nCols base len vc : ℕ}
    (hend : base + len ≤ nCols) (hvc : vc < nCols) (mask : List ℤ) (val : Fin nCols → R) :
    (∑ j : Fin nCols, ((margEqRow nCols base len vc mask).1.getD j.val 0 : R) * val j) =
      (∑ t : Fin len, (mask.getD t.val 0 : R) *
        val ⟨base + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt base) hend⟩) -
        val ⟨vc, hvc⟩ := by
  have hsplit : (∑ j : Fin nCols,
      ((margEqRow nCols base len vc mask).1.getD j.val 0 : R) * val j) =
      (∑ j : Fin nCols,
        if base ≤ j.val ∧ j.val < base + len then (mask.getD (j.val - base) 0 : R) * val j
        else 0) -
      (∑ j : Fin nCols, if j.val = vc then val j else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [margEqRow, getD_map_range _ 0 j.isLt, Int.cast_sub, sub_mul]
    congr 1 <;> (split_ifs <;> simp)
  rw [hsplit, sum_filter_block hend]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by simp
  · rw [Fintype.sum_eq_single ⟨vc, hvc⟩ fun j hj => by
      have hne : j.val ≠ vc := fun h => hj (Fin.ext h); simp [hne] ]
    simp

private noncomputable def tplEquiv (A : Type) [Fintype A] : Fin (Fintype.card A) ≃ A :=
  (Fintype.equivFin A).symm

private noncomputable def tplTupEquiv (A : Type) [Fintype A] (k : ℕ) :
    Fin (Fintype.card A ^ k) ≃ (Fin k → A) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => tplEquiv A)

private noncomputable def tplInvalidList {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (i : Fin v.count) : List ℕ :=
  ((List.finRange (Fintype.card A ^ v.arity i)).filter fun t =>
    !@decide (RelMap (v.symbol i).2 (tplTupEquiv A (v.arity i) t))
      (Classical.propDecidable _)).map Fin.val

private noncomputable def tplMargMask {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] (i : Fin v.count) (pos : Fin (v.arity i))
    (c : Fin (Fintype.card A)) : List ℤ :=
  (List.finRange (Fintype.card A ^ v.arity i)).map fun t =>
    if @decide (tplTupEquiv A (v.arity i) t pos = tplEquiv A c) (Classical.propDecidable _) then 1
    else 0

private noncomputable def tupleEqs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (i : Fin v.count)
    (a : EncodedStructure) (m : ℕ) : List (List ℤ × ℤ) :=
  let d := Fintype.card A
  let D := d ^ v.arity i
  let nC := relaxCols v d a
  let base := relOffset v d a i.val + m * D
  if (a.2.getD i.val []).getD m false then
    [blockSumEq nC base D] ++
    ((tplInvalidList v A i).map fun t => zeroColEq nC (base + t)) ++
    ((List.finRange (v.arity i)).flatMap fun pos =>
      let xp := (m / a.1 ^ pos.val) % a.1
      (List.finRange d).map fun c =>
        margEqRow nC base D (xp * d + c.val) (tplMargMask v A i pos c))
  else
    (List.range D).map fun t => zeroColEq nC (base + t)

private noncomputable def relaxEqs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (a : EncodedStructure) : List (List ℤ × ℤ) :=
  let d := Fintype.card A
  let nC := relaxCols v d a
  ((List.range a.1).map fun x => blockSumEq nC (x * d) d) ++
  ((List.finRange v.count).flatMap fun i =>
    (List.range (a.2.getD i.val []).length).flatMap fun m => tupleEqs v A i a m)

private theorem relaxEqs_le_one {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (a : EncodedStructure)
    (r : Fin (relaxCols v (Fintype.card A) a) → ℚ) (hr_nn : ∀ j, 0 ≤ r j)
    (hr_eq : EqSatisfied (relaxCols v (Fintype.card A) a) (relaxEqs v A a) r)
    (j : Fin (relaxCols v (Fintype.card A) a)) : r j ≤ 1 := by
  let d := Fintype.card A
  let nC := relaxCols v d a
  by_cases hjv : j.val < a.1 * d
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => by simp [d, h] at hjv
    let x := j.val / d
    let c : Fin d := ⟨j.val % d, Nat.mod_lt _ hd_pos⟩
    have hx : x < a.1 := (Nat.div_lt_iff_lt_mul hd_pos).mpr hjv
    have hend := block_end_var v d a hx
    have hj_eq : j = ⟨x * d + c.val, varCol_lt v a hx c.isLt⟩ :=
      Fin.ext (by dsimp only [x, c]; have := Nat.div_add_mod j.val d; rw [mul_comm]; omega)
    have hmem : blockSumEq nC (x * d) d ∈ relaxEqs v A a :=
      List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)
    have hsum := hr_eq _ hmem
    rw [eval_blockSumEq hend r] at hsum; simp only [blockSumEq, Int.cast_one] at hsum
    rw [hj_eq, ← hsum]
    exact Finset.single_le_sum (f := fun c' : Fin d => r ⟨x * d + c'.val, _⟩)
      (fun _ _ => hr_nn _) (Finset.mem_univ c)
  · obtain ⟨i, _, hlo, hhi⟩ := find_rel_block v d a v.count le_rfl (le_of_not_gt hjv) j.isLt
    have hhi' : j.val < relOffset v d a i.val + (a.2.getD i.val []).length * d ^ v.arity i := by
      rwa [relOffset_succ_lt] at hhi
    let D := d ^ v.arity i
    have hlt_prod : j.val - relOffset v d a i.val < (a.2.getD i.val []).length * D :=
      Nat.sub_lt_left_of_lt_add hlo hhi'
    have hD_pos : 0 < D := Nat.pos_of_ne_zero fun h => by simp [D, h] at hlt_prod
    let m := (j.val - relOffset v d a i.val) / D
    let t : Fin D := ⟨(j.val - relOffset v d a i.val) % D, Nat.mod_lt _ hD_pos⟩
    have hm : m < (a.2.getD i.val []).length := (Nat.div_lt_iff_lt_mul hD_pos).mpr hlt_prod
    have hend := block_end_rel v d a i hm
    have hdm : m * D + t.val = j.val - relOffset v d a i.val := by
      dsimp only [m, t]; rw [mul_comm]; exact Nat.div_add_mod _ _
    have hje : j = ⟨relOffset v d a i.val + m * D + t.val, relCol_lt v a i hm t.isLt⟩ := by
      apply Fin.ext; change j.val = relOffset v d a i.val + m * D + t.val
      rw [Nat.add_assoc, hdm, Nat.add_sub_of_le hlo]
    have hsub : ∀ e ∈ tupleEqs v A i a m, e ∈ relaxEqs v A a := fun e he =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, he⟩⟩)
    by_cases hact : (a.2.getD i.val []).getD m false = true
    · have he : blockSumEq nC (relOffset v d a i.val + m * D) D ∈ tupleEqs v A i a m := by
        unfold tupleEqs; simp only [hact, ite_true]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
      have hsum := hr_eq _ (hsub _ he)
      rw [eval_blockSumEq hend r] at hsum; simp only [blockSumEq, Int.cast_one] at hsum
      rw [hje, ← hsum]
      exact Finset.single_le_sum (f := fun t' : Fin D => r ⟨_ + t'.val, _⟩)
        (fun _ _ => hr_nn _) (Finset.mem_univ t)
    · have hactf : (a.2.getD i.val []).getD m false = false := Bool.eq_false_iff.mpr hact
      have he : zeroColEq nC (relOffset v d a i.val + m * D + t.val) ∈ tupleEqs v A i a m := by
        unfold tupleEqs; simp only [hactf, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩
      have hz := hr_eq _ (hsub _ he)
      rw [eval_zeroColEq ⟨relOffset v d a i.val + m * D + t.val, relCol_lt v a i hm t.isLt⟩ r] at hz
      simp only [zeroColEq, Int.cast_zero] at hz
      rw [hje, hz]; norm_num

/-! ### Soundness and completeness of the relaxation equation encoding -/

private theorem decode_rel_iff {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} {a : EncodedStructure} (ha : v.WellFormed a)
    (i : Fin v.count) (x : Fin (v.arity i) → Fin a.1) :
    (v.decode a).RelMap (v.symbol i).2 x ↔
      (a.2.getD i.val []).getD (tupleIndex x) false = true := by
  have hidx : v.index (v.symbol i) = i.val := by simp [Vocabulary.index]
  change (v.table a (v.symbol i)).getD (tupleIndex x) false = true ↔ _
  have _ := ha; rw [Vocabulary.table, hidx]

private theorem getD_tplMargMask {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] (i : Fin v.count) (pos : Fin (v.arity i))
    (c : Fin (Fintype.card A)) (t : Fin (Fintype.card A ^ v.arity i)) :
    (tplMargMask v A i pos c).getD t.val 0 =
      if @decide (tplTupEquiv A (v.arity i) t pos = tplEquiv A c) (Classical.propDecidable _)
      then 1 else 0 := by
  unfold tplMargMask
  rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_map, List.getElem_finRange]
  simp

private noncomputable def packWeights {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} (A : Type) [Fintype A] {a : EncodedStructure} (ha : v.WellFormed a)
    {R : Type*} [Zero R] (fVar : Fin a.1 → A → R)
    (fRel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → Fin a.1),
      (v.decode a).RelMap r x → (Fin k → A) → R)
    (j : Fin (relaxCols v (Fintype.card A) a)) : R :=
  if hjv : j.val < a.1 * Fintype.card A then
    have hd : 0 < Fintype.card A := Nat.pos_of_ne_zero fun h => by simp [h] at hjv
    fVar ⟨j.val / Fintype.card A, (Nat.div_lt_iff_lt_mul hd).mpr hjv⟩
      (tplEquiv A ⟨j.val % Fintype.card A, Nat.mod_lt _ hd⟩)
  else
    let hblk := find_rel_block v (Fintype.card A) a v.count le_rfl (le_of_not_gt hjv) j.isLt
    let i : Fin v.count := Classical.choose hblk
    have hi := Classical.choose_spec hblk
    let D := Fintype.card A ^ v.arity i
    have hlt : j.val - relOffset v (Fintype.card A) a i.val < (a.2.getD i.val []).length * D :=
      Nat.sub_lt_left_of_lt_add hi.2.1 ((relOffset_succ_lt v (Fintype.card A) a i) ▸ hi.2.2)
    have hD : 0 < D := Nat.pos_of_ne_zero fun h => by simp [D, h] at hlt
    let m := (j.val - relOffset v (Fintype.card A) a i.val) / D
    have hm : m < (a.2.getD i.val []).length := (Nat.div_lt_iff_lt_mul hD).mpr hlt
    let t : Fin D := ⟨(j.val - relOffset v (Fintype.card A) a i.val) % D, Nat.mod_lt _ hD⟩
    if hact : (a.2.getD i.val []).getD m false = true then
      let x : Fin (v.arity i) → Fin a.1 := finFunctionFinEquiv.symm ⟨m, ha.2 i ▸ hm⟩
      fRel (v.symbol i).2 x
        ((decode_rel_iff ha i x).mpr (by rw [tupleIndex_symm]; exact hact))
        (tplTupEquiv A (v.arity i) t)
    else 0

private theorem eqSatisfied_packWeights {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} (A : Type) [Fintype A] [L.Structure A]
    {a : EncodedStructure} (ha : v.WellFormed a) {R : Type*} [CommRing R]
    (fVar : Fin a.1 → A → R)
    (fRel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → Fin a.1),
      (v.decode a).RelMap r x → (Fin k → A) → R)
    (hsumV : ∀ x, ∑ c : A, fVar x c = 1)
    (hsumR : ∀ {k} (r : L.Relations k) (x : Fin k → Fin a.1) (hx : (v.decode a).RelMap r x),
      ∑ t : Fin k → A, fRel r x hx t = 1)
    (hsuppR : ∀ {k} (r : L.Relations k) (x : Fin k → Fin a.1) (hx : (v.decode a).RelMap r x)
      (t : Fin k → A), ¬ RelMap r t → fRel r x hx t = 0)
    (hmargR : ∀ {k} (r : L.Relations k) (x : Fin k → Fin a.1) (hx : (v.decode a).RelMap r x)
      (pos : Fin k) (c : A),
      ∑ t ∈ @Finset.filter (Fin k → A) (fun t => t pos = c)
        (fun t => Classical.propDecidable (t pos = c)) Finset.univ, fRel r x hx t =
        fVar (x pos) c) :
    EqSatisfied (relaxCols v (Fintype.card A) a) (relaxEqs v A a) (packWeights A ha fVar fRel) := by
  let d := Fintype.card A
  let nC := relaxCols v d a
  let val := packWeights A ha fVar fRel
  have hval_var : ∀ (x : Fin a.1) (c : Fin d),
      val ⟨x.val * d + c.val, varCol_lt v a x.isLt c.isLt⟩ = fVar x (tplEquiv A c) := fun x c => by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ c)
    have hlt : x.val * d + c.val < a.1 * d :=
      lt_of_lt_of_le (Nat.add_lt_add_left c.isLt _)
        ((show x.val * d + d = (x.val + 1) * d by ring) ▸ Nat.mul_le_mul_right d x.isLt)
    have hdiv : (x.val * d + c.val) / d = x.val := by
      rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : (x.val * d + c.val) % d = c.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    change packWeights A ha fVar fRel _ = _; unfold packWeights
    have hlt' : (⟨x.val * d + c.val, varCol_lt v a x.isLt c.isLt⟩ :
        Fin (relaxCols v (Fintype.card A) a)).val < a.1 * Fintype.card A := hlt
    rw [dite_eq_left_of_eq_true (eq_true hlt')]; dsimp only
    have hfx : (⟨(x.val * Fintype.card A + c.val) / Fintype.card A,
        (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt'⟩ : Fin a.1) = x := Fin.ext hdiv
    have hfc : (⟨(x.val * Fintype.card A + c.val) % Fintype.card A,
        Nat.mod_lt _ hd_pos⟩ : Fin (Fintype.card A)) = c := Fin.ext hmod
    rw [hfx, hfc]
  have hmkRel : ∀ (i : Fin v.count) {m : ℕ} (hm : m < (a.2.getD i.val []).length),
      (a.2.getD i.val []).getD m false = true →
        (v.decode a).RelMap (v.symbol i).2 (finFunctionFinEquiv.symm ⟨m, ha.2 i ▸ hm⟩) :=
    fun i {m} hm hact => (decode_rel_iff ha i _).mpr (by
      have ht : tupleIndex (finFunctionFinEquiv.symm ⟨m, ha.2 i ▸ hm⟩) = m :=
        tupleIndex_symm ⟨m, ha.2 i ▸ hm⟩
      exact ht.symm ▸ hact)
  have hval_rel : ∀ (i : Fin v.count) (m : ℕ) (hm : m < (a.2.getD i.val []).length)
      (t : Fin (d ^ v.arity i)),
      val ⟨relOffset v d a i.val + m * d ^ v.arity i + t.val, relCol_lt v a i hm t.isLt⟩ =
        if hact : (a.2.getD i.val []).getD m false = true then
          fRel (v.symbol i).2 (finFunctionFinEquiv.symm ⟨m, ha.2 i ▸ hm⟩)
            (hmkRel i hm hact) (tplTupEquiv A (v.arity i) t)
        else 0 := fun i m hm t => by
    have hD_pos : 0 < d ^ v.arity i := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ t)
    have hge0 : a.1 * d ≤ relOffset v d a i.val := relOffset_mono v d a (Nat.zero_le i.val)
    have hle_k : relOffset v d a i.val ≤ relOffset v d a i.val + m * d ^ v.arity i + t.val := by
      rw [Nat.add_assoc]; exact Nat.le_add_right _ _
    have hnot : ¬ (relOffset v d a i.val + m * d ^ v.arity i + t.val < a.1 * Fintype.card A) :=
      not_lt_of_ge (hge0.trans hle_k)
    have hnot' : ¬ ((⟨relOffset v d a i.val + m * d ^ v.arity i + t.val,
        relCol_lt v a i hm t.isLt⟩ : Fin (relaxCols v (Fintype.card A) a)).val <
        a.1 * Fintype.card A) := hnot
    change packWeights A ha fVar fRel _ = _; unfold packWeights
    rw [dite_eq_right_of_eq_false (eq_false hnot')]; dsimp only
    set k := relOffset v d a i.val + m * d ^ v.arity i + t.val with hk_def
    set hblk := find_rel_block v (Fintype.card A) a v.count le_rfl (le_of_not_gt hnot)
      (relCol_lt v a i hm t.isLt)
    have hk_hi : k < relOffset v d a (i.val + 1) := by
      rw [hk_def, relOffset_succ_lt, Nat.add_assoc]
      exact Nat.add_lt_add_left (lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _)
        ((show m * d ^ v.arity i + d ^ v.arity i = (m + 1) * d ^ v.arity i by ring) ▸
          Nat.mul_le_mul_right _ hm)) _
    have hii' : Classical.choose hblk = i := by
      have hi' := Classical.choose_spec hblk
      apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_le_of_gt hi'.2.2 ((relOffset_mono v d a hlt).trans hle_k)
      · exact not_le_of_gt hk_hi ((relOffset_mono v d a hgt).trans hi'.2.1)
    have hgen : ∀ (i' : Fin v.count)
        (hi1 : relOffset v (Fintype.card A) a i'.val ≤ k)
        (hi2 : k < relOffset v (Fintype.card A) a (i'.val + 1)), i' = i →
        (let D' := Fintype.card A ^ v.arity i'
         have hlt : k - relOffset v (Fintype.card A) a i'.val <
           (a.2.getD i'.val []).length * D' :=
           Nat.sub_lt_left_of_lt_add hi1 ((relOffset_succ_lt v (Fintype.card A) a i') ▸ hi2)
         have hD : 0 < D' := Nat.pos_of_ne_zero fun h => by simp [D', h] at hlt
         let m' := (k - relOffset v (Fintype.card A) a i'.val) / D'
         have hm' : m' < (a.2.getD i'.val []).length := (Nat.div_lt_iff_lt_mul hD).mpr hlt
         let t' : Fin D' := ⟨(k - relOffset v (Fintype.card A) a i'.val) % D', Nat.mod_lt _ hD⟩
         if hact : (a.2.getD i'.val []).getD m' false = true then
           fRel (v.symbol i').2 (finFunctionFinEquiv.symm ⟨m', ha.2 i' ▸ hm'⟩)
             (hmkRel i' hm' hact) (tplTupEquiv A (v.arity i') t')
         else 0) =
        if hact : (a.2.getD i.val []).getD m false = true then
          fRel (v.symbol i).2 (finFunctionFinEquiv.symm ⟨m, ha.2 i ▸ hm⟩)
            (hmkRel i hm hact) (tplTupEquiv A (v.arity i) t)
        else 0 := by
      intro i' hi1 hi2 heq; cases heq; dsimp only
      have hsub : k - relOffset v (Fintype.card A) a i.val = m * d ^ v.arity i + t.val := by
        rw [hk_def, Nat.add_assoc]; exact Nat.add_sub_cancel_left _ _
      have hdiv : (k - relOffset v (Fintype.card A) a i.val) / (Fintype.card A ^ v.arity i) = m :=
        by rw [hsub, mul_comm, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt t.isLt, add_zero]
      have hmod : (k - relOffset v (Fintype.card A) a i.val) % (Fintype.card A ^ v.arity i) =
          t.val := by rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      by_cases hact : (a.2.getD i.val []).getD m false = true
      · have hact' : (a.2.getD i.val []).getD
            ((k - relOffset v (Fintype.card A) a i.val) / Fintype.card A ^ v.arity i) false =
            true := hdiv ▸ hact
        rw [dite_eq_left_of_eq_true (eq_true hact'), dite_eq_left_of_eq_true (eq_true hact)]
        congr 1
        · exact congrArg finFunctionFinEquiv.symm (Fin.ext hdiv)
        · exact congrArg (tplTupEquiv A (v.arity i)) (Fin.ext hmod)
      · have hact' : ¬ ((a.2.getD i.val []).getD
            ((k - relOffset v (Fintype.card A) a i.val) / Fintype.card A ^ v.arity i) false =
            true) := hdiv ▸ hact
        rw [dite_eq_right_of_eq_false (eq_false hact'), dite_eq_right_of_eq_false (eq_false hact)]
    exact hgen (Classical.choose hblk) (Classical.choose_spec hblk).2.1
      (Classical.choose_spec hblk).2.2 hii'
  intro e he
  simp only [relaxEqs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at he
  rcases he with ⟨x, hx, rfl⟩ | ⟨i, _, m, hm, he⟩
  · rw [eval_blockSumEq (block_end_var v d a hx) val]; simp only [blockSumEq, Int.cast_one]
    refine (Fintype.sum_equiv (tplEquiv A) _ (fVar ⟨x, hx⟩) fun c => ?_).trans (hsumV ⟨x, hx⟩)
    exact hval_var ⟨x, hx⟩ c
  · have hend := block_end_rel v d a i hm
    unfold tupleEqs at he
    by_cases hact : (a.2.getD i.val []).getD m false = true
    · simp only [hact, ite_true, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_flatMap] at he
      let x : Fin (v.arity i) → Fin a.1 := finFunctionFinEquiv.symm ⟨m, ha.2 i ▸ hm⟩
      have hx : (v.decode a).RelMap (v.symbol i).2 x := hmkRel i hm hact
      rcases he with (rfl | ⟨tval, htinv, rfl⟩) | ⟨pos, _, c, _, rfl⟩
      · rw [eval_blockSumEq hend val]; simp only [blockSumEq, Int.cast_one]
        refine (Fintype.sum_equiv (tplTupEquiv A (v.arity i)) _ (fRel (v.symbol i).2 x hx)
          fun t => ?_).trans (hsumR (v.symbol i).2 x hx)
        rw [hval_rel i m hm t, dite_eq_left_of_eq_true (eq_true hact)]; rfl
      · simp only [tplInvalidList, List.mem_map, List.mem_filter, Bool.not_eq_true',
          @decide_eq_false_iff_not _ (Classical.propDecidable _)] at htinv
        obtain ⟨t, ⟨_, hnt⟩, rfl⟩ := htinv
        rw [eval_zeroColEq ⟨_, relCol_lt v a i hm t.isLt⟩ val, hval_rel i m hm t,
          dite_eq_left_of_eq_true (eq_true hact)]
        simpa [zeroColEq] using hsuppR _ _ _ _ hnt
      · have hm_lt : m < a.1 ^ v.arity i := ha.2 i ▸ hm
        have hn_pos : 0 < a.1 := Nat.pos_of_ne_zero fun h => by
          simp [h, zero_pow (fun h0 => Fin.elim0 (h0 ▸ pos))] at hm_lt
        let xp := (m / a.1 ^ pos.val) % a.1
        have hxp_lt : xp < a.1 := Nat.mod_lt _ hn_pos
        have hxp_eq : (⟨xp, hxp_lt⟩ : Fin a.1) = x pos :=
          Fin.ext (finFunctionFinEquiv_symm_apply_val ⟨m, hm_lt⟩ pos).symm
        rw [eval_margEqRow hend (varCol_lt v a hxp_lt c.isLt) _ val]
        simp only [margEqRow, Int.cast_zero, sub_eq_zero]
        rw [hval_var ⟨xp, hxp_lt⟩ c, hxp_eq,
          ← hmargR (v.symbol i).2 x hx pos (tplEquiv A c), Finset.sum_filter]
        refine Fintype.sum_equiv (tplTupEquiv A (v.arity i)) _ _ fun t => ?_
        rw [getD_tplMargMask, hval_rel i m hm t, dite_eq_left_of_eq_true (eq_true hact)]
        by_cases h : tplTupEquiv A (v.arity i) t pos = tplEquiv A c
        · simp only [h, decide_true, ite_true, Int.cast_one, one_mul]; rfl
        · simp only [h, decide_false, Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul]
    · have hactf : (a.2.getD i.val []).getD m false = false := Bool.eq_false_iff.mpr hact
      simp only [hactf, Bool.false_eq_true, ite_false, List.mem_map, List.mem_range] at he
      obtain ⟨t, ht, rfl⟩ := he
      rw [eval_zeroColEq ⟨_, relCol_lt v a i hm ht⟩ val, hval_rel i m hm ⟨t, ht⟩,
        dite_eq_right_of_eq_false (eq_false hact)]
      simp [zeroColEq]

private noncomputable def varWeightOf {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] {a : EncodedStructure} {R : Type*}
    (val : Fin (relaxCols v (Fintype.card A) a) → R) (x : Fin a.1) (c : A) : R :=
  val ⟨x.val * Fintype.card A + ((tplEquiv A).symm c).val,
    varCol_lt v a x.isLt ((tplEquiv A).symm c).isLt⟩

private noncomputable def relWeightOf {L : FirstOrder.Language.{0, 0}}
    {v : Vocabulary L} (A : Type) [Fintype A] {a : EncodedStructure} (ha : v.WellFormed a)
    {R : Type*} (val : Fin (relaxCols v (Fintype.card A) a) → R)
    {k : ℕ} (r : L.Relations k) (x : Fin k → Fin a.1) (tup : Fin k → A) : R :=
  let i : Fin v.count := v.symbol.symm ⟨k, r⟩
  have har : v.arity i = k := congrArg Sigma.fst (v.symbol.apply_symm_apply ⟨k, r⟩)
  let m := tupleIndex (x ∘ Fin.cast har)
  have hm : m < (a.2.getD i.val []).length := ha.2 i ▸ tupleIndex_lt (x ∘ Fin.cast har)
  let t := (tplTupEquiv A (v.arity i)).symm (tup ∘ Fin.cast har)
  val ⟨relOffset v (Fintype.card A) a i.val + m * Fintype.card A ^ v.arity i + t.val,
    relCol_lt v a i hm t.isLt⟩

private theorem relWeightOf_symbol {L : FirstOrder.Language.{0, 0}}
    {v : Vocabulary L} (A : Type) [Fintype A] {a : EncodedStructure} (ha : v.WellFormed a)
    {R : Type*} (val : Fin (relaxCols v (Fintype.card A) a) → R)
    (i : Fin v.count) (x : Fin (v.arity i) → Fin a.1) (t : Fin (Fintype.card A ^ v.arity i)) :
    relWeightOf A ha val (v.symbol i).2 x (tplTupEquiv A (v.arity i) t) =
      val ⟨relOffset v (Fintype.card A) a i.val +
          tupleIndex x * Fintype.card A ^ v.arity i + t.val,
        relCol_lt v a i (ha.2 i ▸ tupleIndex_lt x) t.isLt⟩ := by
  unfold relWeightOf
  set i' : Fin v.count := v.symbol.symm ⟨v.arity i, (v.symbol i).2⟩
  have hi : i' = i := v.symbol.symm_apply_apply i
  have hgen : ∀ (j : Fin v.count) (har : v.arity j = v.arity i), j = i →
      val ⟨relOffset v (Fintype.card A) a j.val +
          tupleIndex (x ∘ Fin.cast har) * Fintype.card A ^ v.arity j +
          ((tplTupEquiv A (v.arity j)).symm (tplTupEquiv A (v.arity i) t ∘ Fin.cast har)).val,
        relCol_lt v a j (ha.2 j ▸ tupleIndex_lt (x ∘ Fin.cast har))
          ((tplTupEquiv A (v.arity j)).symm (tplTupEquiv A (v.arity i) t ∘ Fin.cast har)).isLt⟩ =
      val ⟨relOffset v (Fintype.card A) a i.val +
          tupleIndex x * Fintype.card A ^ v.arity i + t.val,
        relCol_lt v a i (ha.2 i ▸ tupleIndex_lt x) t.isLt⟩ := by
    rintro _ har rfl; cases (Subsingleton.elim har rfl); simp
  exact hgen i' (congrArg Sigma.fst (v.symbol.apply_symm_apply ⟨v.arity i, (v.symbol i).2⟩)) hi

private theorem weights_spec_of_eqSatisfied {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {v : Vocabulary L} (A : Type) [Fintype A] [L.Structure A]
    {a : EncodedStructure} (ha : v.WellFormed a) {R : Type*} [CommRing R]
    (val : Fin (relaxCols v (Fintype.card A) a) → R)
    (hval : EqSatisfied (relaxCols v (Fintype.card A) a) (relaxEqs v A a) val) :
    (∀ x : Fin a.1, ∑ c : A, varWeightOf v A val x c = 1) ∧
    (∀ {k : ℕ} (r : L.Relations k) (x : Fin k → Fin a.1), (v.decode a).RelMap r x →
      (∑ tup : Fin k → A, relWeightOf A ha val r x tup = 1) ∧
      (∀ tup : Fin k → A, ¬ RelMap r tup → relWeightOf A ha val r x tup = 0) ∧
      (∀ (pos : Fin k) (c : A),
        ∑ tup ∈ @Finset.filter (Fin k → A) (fun tup => tup pos = c)
          (fun tup => Classical.propDecidable (tup pos = c)) Finset.univ,
          relWeightOf A ha val r x tup = varWeightOf v A val (x pos) c)) := by
  let d := Fintype.card A
  let nC := relaxCols v d a
  refine ⟨fun x => ?_, ?_⟩
  · have hmem : blockSumEq nC (x.val * d) d ∈ relaxEqs v A a :=
      List.mem_append_left _ (List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, rfl⟩)
    have hs := hval _ hmem
    rw [eval_blockSumEq (block_end_var v d a x.isLt) val] at hs
    rw [← Equiv.sum_comp (tplEquiv A)]
    simpa [varWeightOf, blockSumEq] using hs
  · intro k r x hx
    let i : Fin v.count := v.symbol.symm ⟨k, r⟩
    have hgen : ∀ (s : Σ k, L.Relations k), v.symbol i = s →
        ∀ (x : Fin s.1 → Fin a.1), (v.decode a).RelMap s.2 x →
          (∑ tup : Fin s.1 → A, relWeightOf A ha val s.2 x tup = 1) ∧
          (∀ tup : Fin s.1 → A, ¬ RelMap s.2 tup → relWeightOf A ha val s.2 x tup = 0) ∧
          (∀ (pos : Fin s.1) (c : A),
            ∑ tup ∈ @Finset.filter (Fin s.1 → A) (fun tup => tup pos = c)
              (fun tup => Classical.propDecidable (tup pos = c)) Finset.univ,
              relWeightOf A ha val s.2 x tup = varWeightOf v A val (x pos) c) := by
      rintro _ rfl x hx
      let m := tupleIndex x
      have hm_pow : m < a.1 ^ v.arity i := tupleIndex_lt x
      have hm : m < (a.2.getD i.val []).length := ha.2 i ▸ hm_pow
      have hact : (a.2.getD i.val []).getD m false = true := (decode_rel_iff ha i x).mp hx
      have hend := block_end_rel v d a i hm
      have hsub : ∀ e ∈ tupleEqs v A i a m, e ∈ relaxEqs v A a := fun e he =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, he⟩⟩)
      refine ⟨?_, ?_, ?_⟩
      · have he : blockSumEq nC (relOffset v d a i.val + m * d ^ v.arity i) (d ^ v.arity i) ∈
            tupleEqs v A i a m := by
          unfold tupleEqs; simp only [hact, ite_true]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
        have hs := hval _ (hsub _ he)
        rw [eval_blockSumEq hend val] at hs; simp only [blockSumEq, Int.cast_one] at hs
        have hsum : (∑ tup : Fin (v.arity i) → A, relWeightOf A ha val (v.symbol i).2 x tup) =
            ∑ t : Fin (d ^ v.arity i),
              val ⟨relOffset v d a i.val + m * d ^ v.arity i + t.val,
                relCol_lt v a i hm t.isLt⟩ :=
          (Fintype.sum_equiv (tplTupEquiv A (v.arity i)) _
            (relWeightOf A ha val (v.symbol i).2 x)
            fun t => (relWeightOf_symbol A ha val i x t).symm).symm
        exact hsum.trans hs
      · intro tup hnt
        let t := (tplTupEquiv A (v.arity i)).symm tup
        have htup : tup = tplTupEquiv A (v.arity i) t := (Equiv.apply_symm_apply _ tup).symm
        rw [htup, relWeightOf_symbol A ha val i x t]
        have htmem : t.val ∈ tplInvalidList v A i :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨List.mem_finRange t, by
            rw [Bool.not_eq_true', @decide_eq_false_iff_not _ (Classical.propDecidable _),
              ← htup]; exact hnt⟩, rfl⟩
        have he : zeroColEq nC (relOffset v d a i.val + m * d ^ v.arity i + t.val) ∈
            tupleEqs v A i a m := by
          unfold tupleEqs; simp only [hact, ite_true]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨t.val, htmem, rfl⟩))
        have hz := hval _ (hsub _ he)
        rw [eval_zeroColEq ⟨_, relCol_lt v a i hm t.isLt⟩ val] at hz
        simp only [zeroColEq, Int.cast_zero] at hz; exact hz
      · intro (pos : Fin (v.arity i)) c
        let cf := (tplEquiv A).symm c
        have hcf : c = tplEquiv A cf := (Equiv.apply_symm_apply _ c).symm
        have hxp : (m / a.1 ^ pos.val) % a.1 = (x pos).val := by
          have h1 := finFunctionFinEquiv_symm_apply_val ⟨m, hm_pow⟩ pos
          rw [show finFunctionFinEquiv.symm ⟨m, hm_pow⟩ = x from
            finFunctionFinEquiv.symm_apply_apply x] at h1
          exact h1.symm
        have he : margEqRow nC (relOffset v d a i.val + m * d ^ v.arity i) (d ^ v.arity i)
            ((x pos).val * d + cf.val) (tplMargMask v A i pos cf) ∈ tupleEqs v A i a m := by
          unfold tupleEqs; simp only [hact, ite_true]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨pos, List.mem_finRange pos,
            List.mem_map.mpr ⟨cf, List.mem_finRange cf, ?_⟩⟩)
          simp only [hxp]; rfl
        have hrow := hval _ (hsub _ he)
        rw [eval_margEqRow hend (varCol_lt v a (x pos).isLt cf.isLt) _ val] at hrow
        simp only [margEqRow, Int.cast_zero, sub_eq_zero] at hrow
        rw [Finset.sum_filter]
        have hsum : (∑ tup : Fin (v.arity i) → A,
            @ite _ (tup pos = c) (Classical.propDecidable _)
              (relWeightOf A ha val (v.symbol i).2 x tup) 0) =
            ∑ t : Fin (d ^ v.arity i), ((tplMargMask v A i pos cf).getD t.val 0 : R) *
              val ⟨relOffset v d a i.val + m * d ^ v.arity i + t.val,
                relCol_lt v a i hm t.isLt⟩ := by
          refine (Fintype.sum_equiv (tplTupEquiv A (v.arity i)) _ _ fun t => ?_).symm
          rw [relWeightOf_symbol A ha val i x t, getD_tplMargMask, hcf]
          by_cases h : tplTupEquiv A (v.arity i) t pos = tplEquiv A cf
          · simp only [h, decide_true, ite_true, Int.cast_one, one_mul]; rfl
          · simp only [h, decide_false, Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul]
        exact hsum.trans hrow
    exact hgen ⟨k, r⟩ (v.symbol.apply_symm_apply ⟨k, r⟩) x hx

private noncomputable def decideAIP {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (a : EncodedStructure) : Bool :=
  decideIntLinear (eqRowsToSys (relaxCols v (Fintype.card A) a) (relaxEqs v A a))

private noncomputable def decideBLPAIP {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] (a : EncodedStructure) : Bool :=
  decideBLPAIPEqs (relaxCols v (Fintype.card A) a) (relaxEqs v A a)

private theorem decideAIP_eq_true_iff {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A : Type) [Fintype A] [L.Structure A]
    {a : EncodedStructure} (ha : v.WellFormed a) :
    let := v.decode a
    decideAIP v A a = true ↔ AIPAccepts L (Fin a.1) A := by
  let := v.decode a
  unfold decideAIP; rw [decideIntLinear_eqRowsToSys_iff]
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨sol⟩ => ⟨_, eqSatisfied_packWeights A ha sol.wVar sol.wRel
    sol.sum_var sol.sum_rel sol.support_rel sol.marginal⟩⟩
  obtain ⟨hsv, hrel⟩ := weights_spec_of_eqSatisfied A ha w hw
  exact ⟨⟨varWeightOf v A w, fun r x _ tup => relWeightOf A ha w r x tup, hsv,
    fun r x hx => (hrel r x hx).1, fun r x hx => (hrel r x hx).2.1,
    fun r x hx => (hrel r x hx).2.2⟩⟩

private theorem decideBLPAIP_eq_true_iff {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) (A : Type) [Fintype A] [L.Structure A]
    {a : EncodedStructure} (ha : v.WellFormed a) :
    let := v.decode a
    decideBLPAIP v A a = true ↔ BLPAIPAccepts L (Fin a.1) A := by
  let := v.decode a
  unfold decideBLPAIP; rw [decideBLPAIPEqs_eq_true_iff _ _ (relaxEqs_le_one v A a)]
  constructor
  · rintro ⟨r, w, hr_nn, hr_eq, hw_eq, href⟩
    obtain ⟨hrsv, hrrel⟩ := weights_spec_of_eqSatisfied A ha r hr_eq
    obtain ⟨hwsv, hwrel⟩ := weights_spec_of_eqSatisfied A ha w hw_eq
    exact ⟨⟨⟨varWeightOf v A r, fun rel x _ tup => relWeightOf A ha r rel x tup,
        fun _ _ => hr_nn _, fun _ _ _ _ => hr_nn _, hrsv,
        fun rel x hx => (hrrel rel x hx).1, fun rel x hx => (hrrel rel x hx).2.1,
        fun rel x hx => (hrrel rel x hx).2.2⟩,
      ⟨varWeightOf v A w, fun rel x _ tup => relWeightOf A ha w rel x tup, hwsv,
        fun rel x hx => (hwrel rel x hx).1, fun rel x hx => (hwrel rel x hx).2.1,
        fun rel x hx => (hwrel rel x hx).2.2⟩,
      fun _ _ h => href _ h, fun _ _ _ _ h => href _ h⟩⟩
  · rintro ⟨sol⟩
    refine ⟨packWeights A ha sol.blp.rVar sol.blp.rRel,
      packWeights A ha sol.aip.wVar sol.aip.wRel, fun j => ?_,
      eqSatisfied_packWeights A ha sol.blp.rVar sol.blp.rRel sol.blp.sum_var sol.blp.sum_rel
        sol.blp.support_rel sol.blp.marginal,
      eqSatisfied_packWeights A ha sol.aip.wVar sol.aip.wRel sol.aip.sum_var sol.aip.sum_rel
        sol.aip.support_rel sol.aip.marginal, fun j hj => ?_⟩
    · unfold packWeights
      by_cases h1 : j.val < a.1 * Fintype.card A
      · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact sol.blp.nonneg_var _ _
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        let hblk := find_rel_block v (Fintype.card A) a v.count le_rfl (le_of_not_gt h1) j.isLt
        let i := Classical.choose hblk
        let m := (j.val - relOffset v (Fintype.card A) a i.val) / (Fintype.card A ^ v.arity i)
        by_cases h2 : (a.2.getD i.val []).getD m false = true
        · rw [dite_eq_left_of_eq_true (eq_true h2)]; exact sol.blp.nonneg_rel _ _ _ _
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
    · unfold packWeights at hj ⊢
      by_cases h1 : j.val < a.1 * Fintype.card A
      · rw [dite_eq_left_of_eq_true (eq_true h1)] at hj ⊢; exact sol.refine_var _ _ hj
      · rw [dite_eq_right_of_eq_false (eq_false h1)] at hj ⊢
        let hblk := find_rel_block v (Fintype.card A) a v.count le_rfl (le_of_not_gt h1) j.isLt
        let i := Classical.choose hblk
        let m := (j.val - relOffset v (Fintype.card A) a i.val) / (Fintype.card A ^ v.arity i)
        by_cases h2 : (a.2.getD i.val []).getD m false = true
        · rw [dite_eq_left_of_eq_true (eq_true h2)] at hj ⊢; exact sol.refine_rel _ _ _ _ hj
        · rw [dite_eq_right_of_eq_false (eq_false h2)]

/-! ### Polynomial-time computability of `decideAIP` and `decideBLPAIP` -/

private theorem intTableMk_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℤ) => Cslib.RowTable.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encIntBin))) IntTable.enc := by
  open scoped IntTable in fun_prop

private theorem intLinearEqMk_poly :
    ComputableInPolyTime (fun p : IntTable × List ℤ => IntLinearEq.mk p.1 p.2)
      (encPair IntTable.enc (encList encIntBin)) encIntLinearEq :=
  (id' (encIn := encPair IntTable.enc (encList encIntBin))).of_enc_eq fun _ => rfl

section PolyTime

attribute [local irreducible] encIntBin encBool encUnary encList encPair

private abbrev encEqRow : (List ℤ × ℤ) ↪ List Bool :=
  encPair (encList encIntBin) encIntBin

private theorem listCons' {α β : Type} {E : α ↪ List Bool} {EB : β ↪ List Bool}
    {h : α → β} {tl : α → List β} (hh : ComputableInPolyTime h E EB)
    (htl : ComputableInPolyTime tl E (encList EB)) :
    ComputableInPolyTime (fun x => h x :: tl x) E (encList EB) :=
  (cons EB).comp (hh.prod htl)

private theorem unary_eq_poly {α : Type} {E : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f E encUnary) (hg : ComputableInPolyTime g E encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) E encBool := by
  have h := bool_and.comp ((unary_le' hf hg).prod (unary_le' hg hf))
  convert h using 1; funext x; dsimp only [Function.comp_apply]
  by_cases hfg : f x = g x
  · simp [hfg]
  · rw [decide_eq_false hfg, eq_comm, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_false_iff_not]; omega

private theorem inBlock_poly {α : Type} {E : α ↪ List Bool} {base len j : α → ℕ}
    (hb : ComputableInPolyTime base E encUnary) (hl : ComputableInPolyTime len E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => decide (base x ≤ j x ∧ j x < base x + len x)) E encBool :=
  (bool_and.comp ((unary_le' hb hj).prod (unary_lt' hj (unary_add' hb hl)))).of_enc_eq
    fun x => congrArg encBool (by simp [Bool.decide_and])

private theorem unary_pow_const {α : Type} {E : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f E encUnary) :
    ∀ k : ℕ, ComputableInPolyTime (fun x => f x ^ k) E encUnary
  | 0 => const 1
  | k + 1 => (unary_mul' (unary_pow_const hf k) hf).of_enc_eq fun x =>
      congrArg encUnary (pow_succ (f x) k).symm

private theorem flatMapConst_poly {α β ι : Type} {E : α ↪ List Bool} {EB : β ↪ List Bool}
    (f : ι → α → List β) :
    ∀ (l : List ι), (∀ x ∈ l, ComputableInPolyTime (f x) E (encList EB)) →
      ComputableInPolyTime (fun a => l.flatMap fun x => f x a) E (encList EB)
  | [], _ => const (encOut := encList EB) []
  | x :: xs, hf =>
    listAppend' (hf x List.mem_cons_self)
      (flatMapConst_poly f xs fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem mapConst_poly {α β ι : Type} {E : α ↪ List Bool} {EB : β ↪ List Bool}
    (f : ι → α → β) :
    ∀ (l : List ι), (∀ x ∈ l, ComputableInPolyTime (f x) E EB) →
      ComputableInPolyTime (fun a => l.map fun x => f x a) E (encList EB)
  | [], _ => const (encOut := encList EB) []
  | x :: xs, hf =>
    listCons' (hf x List.mem_cons_self)
      (mapConst_poly f xs fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem zeroColEq_poly {α : Type} {E : α ↪ List Bool} {nC j₀ : α → ℕ}
    (hnC : ComputableInPolyTime nC E encUnary) (hj₀ : ComputableInPolyTime j₀ E encUnary) :
    ComputableInPolyTime (fun x => zeroColEq (nC x) (j₀ x)) E encEqRow := by
  let fn (x : α) (j : ℕ) : ℤ := if j = j₀ x then 1 else 0
  have hfn : ComputableInPolyTime (fun p : α × ℕ => fn p.1 p.2) (encPair E encUnary) encIntBin :=
    (ComputableInPolyTime.ite' (unary_eq_poly (snd E encUnary) (hj₀.comp (fst E encUnary)))
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun _ => congrArg encIntBin (by simp [fn])
  exact (mapWithInput (f := fn) (unary_range' hnC) hfn).prod (const (encOut := encIntBin) (0 : ℤ))

private theorem blockSumEq_poly {α : Type} {E : α ↪ List Bool} {nC base len : α → ℕ}
    (hnC : ComputableInPolyTime nC E encUnary) (hb : ComputableInPolyTime base E encUnary)
    (hl : ComputableInPolyTime len E encUnary) :
    ComputableInPolyTime (fun x => blockSumEq (nC x) (base x) (len x)) E encEqRow := by
  let fn (x : α) (j : ℕ) : ℤ := if base x ≤ j ∧ j < base x + len x then 1 else 0
  have hfn : ComputableInPolyTime (fun p : α × ℕ => fn p.1 p.2) (encPair E encUnary) encIntBin :=
    (ComputableInPolyTime.ite'
      (inBlock_poly (hb.comp (fst E encUnary)) (hl.comp (fst E encUnary)) (snd E encUnary))
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))).of_enc_eq
      fun _ => congrArg encIntBin (by simp [fn])
  exact (mapWithInput (f := fn) (unary_range' hnC) hfn).prod (const (encOut := encIntBin) (1 : ℤ))

private theorem margEqRow_poly {α : Type} {E : α ↪ List Bool} {nC base len vc : α → ℕ}
    (mask : List ℤ) (hnC : ComputableInPolyTime nC E encUnary)
    (hb : ComputableInPolyTime base E encUnary) (hl : ComputableInPolyTime len E encUnary)
    (hvc : ComputableInPolyTime vc E encUnary) :
    ComputableInPolyTime (fun x => margEqRow (nC x) (base x) (len x) (vc x) mask) E encEqRow := by
  let fn (x : α) (j : ℕ) : ℤ :=
    (if base x ≤ j ∧ j < base x + len x then mask.getD (j - base x) 0 else 0) -
      (if j = vc x then 1 else 0)
  have hx := fst E encUnary
  have hj := snd E encUnary
  have ht1 := ComputableInPolyTime.ite' (inBlock_poly (hb.comp hx) (hl.comp hx) hj)
    (listGetDWithInput (const (encOut := encList encIntBin) mask) (unary_sub' hj (hb.comp hx)) 0)
    (const (encOut := encIntBin) (0 : ℤ))
  have ht2 := ComputableInPolyTime.ite' (unary_eq_poly hj (hvc.comp hx))
    (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))
  have hfn : ComputableInPolyTime (fun p : α × ℕ => fn p.1 p.2) (encPair E encUnary) encIntBin :=
    (intBin_sub' ht1 ht2).of_enc_eq fun _ => congrArg encIntBin (by simp [fn])
  exact (mapWithInput (f := fn) (unary_range' hnC) hfn).prod (const (encOut := encIntBin) (0 : ℤ))

private theorem eqRowsToSys_poly {α : Type} {E : α ↪ List Bool}
    {nC : α → ℕ} {eqs : α → List (List ℤ × ℤ)}
    (hnC : ComputableInPolyTime nC E encUnary)
    (heqs : ComputableInPolyTime eqs E (encList encEqRow)) :
    ComputableInPolyTime (fun x => eqRowsToSys (nC x) (eqs x)) E encIntLinearEq := by
  let rowElem (p : α × (List ℤ × ℤ)) (j : ℕ) : ℤ := p.2.1.getD j 0
  have hrowElem : ComputableInPolyTime (fun q => rowElem q.1 q.2)
      (encPair (encPair E encEqRow) encUnary) encIntBin :=
    listGetDWithInput
      ((fst (encList encIntBin) encIntBin).comp
        ((snd E encEqRow).comp (fst (encPair E encEqRow) encUnary)))
      (snd (encPair E encEqRow) encUnary) 0
  have hrows := mapWithInput (f := fun x e => (List.range (nC x)).map (rowElem (x, e))) heqs
    (mapWithInput (f := rowElem) (unary_range' (hnC.comp (fst E encEqRow))) hrowElem)
  have htab := intTableMk_poly.comp ((((length_list encEqRow).comp heqs).prod hnC).prod hrows)
  have hrhs := mapWithInput (f := fun (_ : α) (e : List ℤ × ℤ) => e.2) heqs
    ((snd (encList encIntBin) encIntBin).comp (snd E encEqRow))
  exact intLinearEqMk_poly.comp (htab.prod hrhs)

private theorem decideBLPAIPEqs_poly {α : Type} {E : α ↪ List Bool}
    {nC : α → ℕ} {eqs : α → List (List ℤ × ℤ)}
    (hnC : ComputableInPolyTime nC E encUnary)
    (heqs : ComputableInPolyTime eqs E (encList encEqRow)) :
    ComputableInPolyTime (fun x => decideBLPAIPEqs (nC x) (eqs x)) E encBool := by
  have hcond := computableInPolyTime_decideNonnegEqLP.comp (hnC.prod heqs)
  have hforced := filterWithInput
    (test := fun x j => !decideCoordPosLP (nC x) (eqs x) j) (unary_range' hnC)
    (bool_not.comp (computableInPolyTime_decideCoordPosLP.comp
      (((hnC.comp (fst E encUnary)).prod (heqs.comp (fst E encUnary))).prod (snd E encUnary))))
  have hfEqs := mapWithInput (f := fun x j => zeroColEq (nC x) j) hforced
    (zeroColEq_poly (hnC.comp (fst E encUnary)) (snd E encUnary))
  have hbr1 := computableInPolyTime_decideIntLinear.comp
    (eqRowsToSys_poly hnC (listAppend' heqs hfEqs))
  exact ComputableInPolyTime.ite' hcond hbr1 (const (encOut := encBool) false)

private theorem relOffset_poly {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (d : ℕ) :
    ∀ idx : ℕ, ComputableInPolyTime (fun a => relOffset v d a idx) encStructure encUnary
  | 0 => unary_mul' (fst encUnary (encList encBits)) (const d)
  | idx + 1 => by
    have hprev := relOffset_poly v d idx
    by_cases h : idx < v.count
    · have htab : ComputableInPolyTime (fun a : EncodedStructure => a.2.getD idx [])
          encStructure encBits :=
        listGetDWithInput (snd encUnary (encList encBits)) (const idx) []
      exact (unary_add' hprev (unary_mul' (length_bits_comp htab)
        (const (d ^ v.arity ⟨idx, h⟩)))).of_enc_eq fun a =>
        congrArg encUnary (by simp [relOffset, h])
    · exact hprev.of_enc_eq fun a => congrArg encUnary (by simp [relOffset, h])

private theorem relaxEqs_poly {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] :
    ComputableInPolyTime (relaxEqs v A) encStructure (encList encEqRow) := by
  let d := Fintype.card A
  have hn : ComputableInPolyTime Prod.fst encStructure encUnary := fst encUnary (encList encBits)
  have hnC : ComputableInPolyTime (relaxCols v d) encStructure encUnary :=
    relOffset_poly v d v.count
  have hvar := mapWithInput (f := fun a x => blockSumEq (relaxCols v d a) (x * d) d)
    (unary_range' hn)
    (blockSumEq_poly (hnC.comp (fst encStructure encUnary))
      (unary_mul' (snd encStructure encUnary) (const d)) (const d))
  have hrel := flatMapConst_poly
    (fun i (a : EncodedStructure) =>
      (List.range (a.2.getD i.val []).length).flatMap fun m => tupleEqs v A i a m)
    (List.finRange v.count) fun i _ => by
      let D := d ^ v.arity i
      have htab : ComputableInPolyTime (fun a : EncodedStructure => a.2.getD i.val [])
          encStructure encBits :=
        listGetDWithInput (snd encUnary (encList encBits)) (const i.val) []
      have hlen := length_bits_comp htab
      let EP := encPair encStructure encUnary
      have ha := fst encStructure encUnary
      have hm := snd encStructure encUnary
      have hnCP := hnC.comp ha
      have hbase := unary_add' ((relOffset_poly v d i.val).comp ha) (unary_mul' hm (const D))
      have hact : ComputableInPolyTime
          (fun p : EncodedStructure × ℕ => (p.1.2.getD i.val []).getD p.2 false) EP encBool :=
        bitsGetDWithInput (htab.comp ha) hm false
      have hsum := listCons' (blockSumEq_poly hnCP hbase (const D))
        (const (encOut := encList encEqRow) [])
      have hsupp := mapConst_poly
        (fun t (p : EncodedStructure × ℕ) =>
          zeroColEq (relaxCols v d p.1) (relOffset v d p.1 i.val + p.2 * D + t))
        (tplInvalidList v A i) fun t _ =>
          zeroColEq_poly hnCP (unary_add' hbase (const t))
      have hmarg := flatMapConst_poly
        (fun (pos : Fin (v.arity i)) (p : EncodedStructure × ℕ) =>
          let xp := (p.2 / p.1.1 ^ pos.val) % p.1.1
          (List.finRange d).map fun c =>
            margEqRow (relaxCols v d p.1) (relOffset v d p.1 i.val + p.2 * D) D
              (xp * d + c.val) (tplMargMask v A i pos c))
        (List.finRange (v.arity i)) fun pos _ => by
          have hxp := unary_mod'
            (unary_div' hm (unary_pow_const (hn.comp ha) pos.val)) (hn.comp ha)
          exact mapConst_poly
            (fun (c : Fin d) (p : EncodedStructure × ℕ) =>
              margEqRow (relaxCols v d p.1) (relOffset v d p.1 i.val + p.2 * D) D
                (((p.2 / p.1.1 ^ pos.val) % p.1.1) * d + c.val) (tplMargMask v A i pos c))
            (List.finRange d) fun c _ =>
              margEqRow_poly (tplMargMask v A i pos c) hnCP hbase (const D)
                (unary_add' (unary_mul' hxp (const d)) (const c.val))
      have hinact := mapWithInput
        (f := fun (p : EncodedStructure × ℕ) t =>
          zeroColEq (relaxCols v d p.1) (relOffset v d p.1 i.val + p.2 * D + t))
        (unary_range' (const D))
        (zeroColEq_poly (hnCP.comp (fst EP encUnary))
          (unary_add' (hbase.comp (fst EP encUnary)) (snd EP encUnary)))
      have htup : ComputableInPolyTime (fun p : EncodedStructure × ℕ => tupleEqs v A i p.1 p.2)
          EP (encList encEqRow) :=
        ComputableInPolyTime.ite' hact (listAppend' (listAppend' hsum hsupp) hmarg) hinact
      exact (flatten encEqRow).comp
        (mapWithInput (f := tupleEqs v A i) (unary_range' hlen) htup)
  exact listAppend' hvar hrel

private theorem decideAIP_poly {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] :
    ComputableInPolyTime (decideAIP v A) encStructure encBool :=
  computableInPolyTime_decideIntLinear.comp
    (eqRowsToSys_poly (relOffset_poly v (Fintype.card A) v.count) (relaxEqs_poly v A))

private theorem decideBLPAIP_poly {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (A : Type) [Fintype A] [L.Structure A] :
    ComputableInPolyTime (decideBLPAIP v A) encStructure encBool :=
  decideBLPAIPEqs_poly (relOffset_poly v (Fintype.card A) v.count) (relaxEqs_poly v A)

end PolyTime

/-! ### Main polynomial-time solvability theorems -/

/-- **Polynomial-time solvability of the Basic Affine Integer Programming relaxation (`AIP`)**
(R. Kannan and A. Bachem, *SIAM J. Comput.* 8(4), 1979, doi:10.1137/0208040; L. Barto, J. Bulín,
A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint satisfaction*, *J. ACM*
68(4), Article 28, 2021, §7.2, doi:10.1145/3457606): if `AIP` solves
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ for a finite relational template
$(\mathbf{A}, \mathbf{B})$ over a finite vocabulary `v`, then
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B}) \in \mathrm{PromiseP}$. -/
theorem aip_mem_promiseP
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [Fintype A] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) (h : AIPSolves v A B) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rw [mem_PromiseP_iff]
  refine ⟨decideAIP v A, decideAIP_poly v A, fun a ha => ?_, fun a ha => ?_⟩
  · rw [mem_yes_pcspProblem] at ha
    let := v.decode a
    rcases ha.2 with ⟨f⟩
    exact (decideAIP_eq_true_iff v A ha.1).mpr ⟨AIPSolution.ofHom f⟩
  · rw [mem_no_pcspProblem] at ha
    let := v.decode a
    rw [Bool.eq_false_iff]; intro htrue
    obtain ⟨g⟩ := h.hom_of_accepts ((decideAIP_eq_true_iff v A ha.1).mp htrue)
    exact ha.2.false g

/-- **Polynomial-time solvability of the combined Basic LP and Affine Integer Programming
relaxation (`BLP + AIP`)** (L. G. Khachiyan, *Dokl. Akad. Nauk SSSR* 244(5), 1979; R. Kannan
and A. Bachem, *SIAM J. Comput.* 8(4), 1979, doi:10.1137/0208040; J. Brakensiek, V. Guruswami,
M. Wrochna, and S. Živný, *The power of the combined basic LP and affine relaxation for promise
CSPs*, *SIAM J. Comput.* 49(6), 1232–1248, 2020, Theorem 4, doi:10.1137/20M1312745): if
`BLP + AIP` solves $\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ for a finite relational template
$(\mathbf{A}, \mathbf{B})$ over a finite vocabulary `v`, then
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B}) \in \mathrm{PromiseP}$. -/
theorem blpAip_mem_promiseP
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [Fintype A] [L.Structure A] [L.Structure B]
    (hAB : Nonempty (A →[L] B)) (h : BLPAIPSolves v A B) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rw [mem_PromiseP_iff]
  refine ⟨decideBLPAIP v A, decideBLPAIP_poly v A, fun a ha => ?_, fun a ha => ?_⟩
  · rw [mem_yes_pcspProblem] at ha
    let := v.decode a
    rcases ha.2 with ⟨f⟩
    exact (decideBLPAIP_eq_true_iff v A ha.1).mpr ⟨BLPAIPSolution.ofHom f⟩
  · rw [mem_no_pcspProblem] at ha
    let := v.decode a
    rw [Bool.eq_false_iff]; intro htrue
    obtain ⟨g⟩ := h.hom_of_accepts ((decideBLPAIP_eq_true_iff v A ha.1).mp htrue)
    exact ha.2.false g

/-! ### Elementary base cases and $3$-coloring sharpness counterexamples -/

/-- If `A` is nonempty and every relation of `L` is empty in `B`, then
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B}) \in \mathrm{PromiseP}$. -/
theorem pcspProblem_mem_promiseP_of_all_relations_empty
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    (hA : Nonempty A) (hB : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → B), ¬ RelMap r x) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  let dec : EncodedStructure → Bool := fun a =>
    (List.finRange v.count).all fun i => (a.2.getD i.val []).all fun b => !b
  rw [mem_PromiseP_iff]
  refine ⟨dec, ?_, ?_, ?_⟩
  · dsimp [dec]
    refine ComputableInPolyTime.allConst _ fun i _ => ?_
    have htab : ComputableInPolyTime (fun a : EncodedStructure => a.2.getD i.val [])
        encStructure encBits :=
      ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd encUnary (encList encBits))
        (ComputableInPolyTime.const i.val) []
    have hnot : ComputableInPolyTime (fun p : EncodedStructure × Bool => !p.2)
        (encPair encStructure encBool) encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encStructure encBool)
    exact ComputableInPolyTime.allWithEncoding (encA := encBool) (encL := encBits)
      hnot ComputableInPolyTime.id' htab
  · intro a ha
    rw [mem_yes_pcspProblem] at ha
    let := v.decode a
    rcases ha.2 with ⟨f⟩
    dsimp [dec]
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨j, hj, hbj⟩
    have hlen : (a.2.getD i.val []).length = a.1 ^ v.arity i := ha.1.2 i
    have hj_lt : j < a.1 ^ v.arity i := by omega
    by_cases hbt : b = true
    · subst hbt
      let x : Fin (v.arity i) → Fin a.1 := finFunctionFinEquiv.symm ⟨j, hj_lt⟩
      have hrel : (v.decode a).RelMap (v.symbol i).2 x := by
        change (v.table a (v.symbol i)).getD (tupleIndex x) false = true
        have hidx : v.index (v.symbol i) = i.val := by simp [Vocabulary.index]
        have htidx : tupleIndex x = j := by
          dsimp [x]
          simpa using tupleIndex_symm ⟨j, hj_lt⟩
        rw [Vocabulary.table, hidx, htidx, List.getD_eq_getElem _ _ hj, hbj]
      rcases hAB with ⟨g⟩
      exact False.elim (hB (v.symbol i).2 (fun t => g (f (x t))) ((g.comp f).map_rel _ x hrel))
    · cases b <;> simp at hbt ⊢
  · intro a ha
    rw [mem_no_pcspProblem] at ha
    let := v.decode a
    rw [Bool.eq_false_iff]
    intro htrue
    dsimp [dec] at htrue
    rw [List.all_eq_true] at htrue
    rcases hA with ⟨a₀⟩
    let f : Fin a.1 →[L] A :=
      { toFun := fun _ => a₀
        map_fun' := fun g => isEmptyElim g
        map_rel' := fun {k} r x hx => by
          let i : Fin v.count := v.symbol.symm ⟨k, r⟩
          have hsym : v.symbol i = ⟨k, r⟩ := Equiv.apply_symm_apply _ _
          have hall := htrue i (List.mem_finRange i)
          rw [List.all_eq_true] at hall
          have hidx : v.index ⟨k, r⟩ = i.val := rfl
          have hget : (a.2.getD i.val []).getD (tupleIndex x) false = true := hx
          have hlen : (a.2.getD i.val []).length = a.1 ^ v.arity i := ha.1.2 i
          have hlt : tupleIndex x < (a.2.getD i.val []).length := by
            rw [hlen]
            have har : v.arity i = k := congrArg Sigma.fst hsym
            rw [har]
            exact tupleIndex_lt x
          have hmem : true ∈ a.2.getD i.val [] := by
            rw [← hget, List.getD_eq_getElem _ _ hlt]
            exact List.getElem_mem hlt
          have := hall true hmem
          simp at this }
    rcases hAB with ⟨g⟩
    exact ha.2.false (g.comp f)

/-- If `B` contains a universal reflexive element `b₀` satisfying every relation on constant tuples,
then $\mathrm{PCSP}(\mathbf{A}, \mathbf{B}) \in \mathrm{PromiseP}$. -/
theorem pcspProblem_mem_promiseP_of_exists_loop
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (A B : Type) [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    (b₀ : B) (hb₀ : ∀ {k : ℕ} (r : L.Relations k), RelMap r (fun _ => b₀)) :
    pcspProblem v A B hAB ∈ PromiseP encStructure := by
  rw [mem_PromiseP_iff]
  refine ⟨fun _ => true, ComputableInPolyTime.const true, fun _ _ => rfl, fun a ha => ?_⟩
  rw [mem_no_pcspProblem] at ha
  let := v.decode a
  exact False.elim (ha.2.false
    { toFun := fun _ => b₀
      map_fun' := fun g => isEmptyElim g
      map_rel' := fun r _ _ => hb₀ r })

/-- Sharpness counterexample: for any relational language with a binary relation interpreted as
inequality on `Fin 3`, `BLP + AIP` does not solve `CSP(K₃)`, witnessed by the $4$-clique `K₄`. -/
theorem not_blpAipSolves_completeGraph_three
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (r₀ : L.Relations 2)
    [L.Structure (Fin 3)]
    (hrel₀ : ∀ x : Fin 2 → Fin 3, RelMap r₀ x ↔ x 0 ≠ x 1) :
    ¬ BLPAIPSolves v (Fin 3) (Fin 3) := by
  classical
  intro hsol
  let instK4 : L.Structure (Fin 4) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {k} r x =>
        if h : k = 2 then
          if h ▸ r = r₀ then x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ else False
        else False }
  let := instK4
  have hacc : BLPAIPAccepts L (Fin 4) (Fin 3) := by
    let rVar : Fin 4 → Fin 3 → ℚ := fun _ _ => 1 / 3
    let rRel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → Fin 4),
        instK4.RelMap r x → (Fin k → Fin 3) → ℚ := fun {k} r _ _ t =>
      if h : k = 2 then
        if h ▸ r = r₀ then
          if t ⟨0, by omega⟩ ≠ t ⟨1, by omega⟩ then 1 / 6 else 0
        else 0
      else 0
    let wVar : Fin 4 → Fin 3 → ℤ := fun _ c => if c = 0 then 1 else 0
    let wRel : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → Fin 4),
        instK4.RelMap r x → (Fin k → Fin 3) → ℤ := fun {k} r _ _ t =>
      if h : k = 2 then
        if h ▸ r = r₀ then
          if t ⟨0, by omega⟩ = 0 ∧ t ⟨1, by omega⟩ = 1 then 1
          else if t ⟨0, by omega⟩ = 2 ∧ t ⟨1, by omega⟩ = 1 then -1
          else if t ⟨0, by omega⟩ = 2 ∧ t ⟨1, by omega⟩ = 0 then 1
          else 0
        else 0
      else 0
    have hfin2 : ∀ {α : Type} [AddCommMonoid α] (f : (Fin 2 → Fin 3) → α),
        ∑ t : Fin 2 → Fin 3, f t =
          f ![0, 0] + f ![0, 1] + f ![0, 2] +
          f ![1, 0] + f ![1, 1] + f ![1, 2] +
          f ![2, 0] + f ![2, 1] + f ![2, 2] := by
      intro α _ f
      have h : ∑ t : Fin 2 → Fin 3, f t = ∑ p : Fin 3 × Fin 3, f ![p.1, p.2] :=
        Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun t => by
          congr 1; funext i; fin_cases i <;> rfl
      rw [h, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, add_assoc]
    have hcase : ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → Fin 4),
        instK4.RelMap r x → ∃ hk : k = 2, hk ▸ r = r₀ := by
      intro k r x hx
      change (if h : k = 2 then
          if h ▸ r = r₀ then x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ else False
        else False) at hx
      by_cases hk : k = 2
      · simp only [hk, dite_true] at hx
        by_cases hr : hk ▸ r = r₀
        · exact ⟨hk, hr⟩
        · simp only [hr, ite_false] at hx
      · simp only [hk, dite_false] at hx
    refine ⟨{
      blp :=
        { rVar := rVar
          rRel := rRel
          nonneg_var := fun _ _ => by dsimp [rVar]; norm_num
          nonneg_rel := fun {k} r x hx t => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            dsimp [rRel]
            split_ifs <;> norm_num
          sum_var := fun x => by simp [rVar]
          sum_rel := fun {k} r x hx => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            rw [hfin2]
            simp [rRel]
            norm_num
          support_rel := fun {k} r x hx t hnt => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            have hEq : t 0 = t 1 := Classical.not_not.mp (mt (hrel₀ t).mpr hnt)
            simp [rRel, hEq]
          marginal := fun {k} r x hx i c => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            rw [Finset.sum_filter, hfin2]
            fin_cases i <;> fin_cases c <;> simp [rRel, rVar] <;> norm_num }
      aip :=
        { wVar := wVar
          wRel := wRel
          sum_var := fun x => by simp [wVar]
          sum_rel := fun {k} r x hx => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            rw [hfin2]
            simp [wRel]
          support_rel := fun {k} r x hx t hnt => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            have hEq : t 0 = t 1 := Classical.not_not.mp (mt (hrel₀ t).mpr hnt)
            dsimp [wRel]
            split_ifs <;> simp_all
          marginal := fun {k} r x hx i c => by
            rcases hcase r x hx with ⟨rfl, rfl⟩
            rw [Finset.sum_filter, hfin2]
            fin_cases i <;> fin_cases c <;> simp [wRel, wVar] }
      refine_var := fun _ _ h => by dsimp [rVar] at h; norm_num at h
      refine_rel := fun {k} r x hx t h => by
        rcases hcase r x hx with ⟨rfl, rfl⟩
        dsimp [rRel] at h
        have hEq : t 0 = t 1 := by
          by_contra hne
          simp [hne] at h
        dsimp [wRel]
        split_ifs <;> simp_all
    }⟩
  rcases hsol.hom_of_accepts hacc with ⟨f⟩
  have hinj : Function.Injective f := fun u v huv => by
    by_contra hne
    have hrel4 : instK4.RelMap r₀ ![u, v] := by
      change if h : 2 = 2 then
          if h ▸ r₀ = r₀ then ![u, v] ⟨0, by omega⟩ ≠ ![u, v] ⟨1, by omega⟩ else False
        else False
      simpa using hne
    have hrel3 := f.map_rel r₀ ![u, v] hrel4
    have := (hrel₀ (fun i => f (![u, v] i))).mp hrel3
    exact this (by simpa using huv)
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

/-- Sharpness counterexample: `AIP` does not solve $3$-coloring (`K₃`). -/
theorem not_aipSolves_completeGraph_three
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    (r₀ : L.Relations 2)
    [L.Structure (Fin 3)]
    (hrel₀ : ∀ x : Fin 2 → Fin 3, RelMap r₀ x ↔ x 0 ≠ x 1) :
    ¬ AIPSolves v (Fin 3) (Fin 3) :=
  fun h => not_blpAipSolves_completeGraph_three v r₀ hrel₀ (aipSolves_imp_blpAipSolves h)

end PCSP

end Computability

end PaperLib
