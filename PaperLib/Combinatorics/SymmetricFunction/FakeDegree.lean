module

public import PaperLib.Combinatorics.DualEquivalence.Quasisymmetric
public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import Mathlib.RingTheory.PowerSeries.Inverse

import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Major Index, Bivariate Fake Degrees, and Principal Specialization Series

For a Young diagram $\mu$ of size $n = |\mu|$, packaging the principal specializations
$s_\mu(1, q, \dots, q^m)$ across all alphabet lengths $m + 1 \ge 1$ into `PowerSeries R` yields a
rational generating function with denominator $(t; q)_{n+1}$ and numerator the bivariate fake
degree polynomial
$f^\mu(q, t) = \sum_{T \in \mathrm{SYT}(\mu)} q^{\mathrm{maj}(T)} t^{\mathrm{des}(T)}$:

1. **Descent-set major index**: `DualEquivalence.setMajorIndex` defines $\mathrm{maj}(D) =
   \sum_{j \in D} (j + 1)$ and proves complement duality $\mathrm{maj}(\overline{D}) +
   \mathrm{maj}(D) = \binom{n}{2}$.
2. **Tableau statistics**: `TauCeti.StandardYoungTableau.descentCount` and
   `TauCeti.StandardYoungTableau.majorIndex` prove boundary values on $\bot$, row-count and
   single-row vanishing on `rowSuperstandard`, and transpose dualities.
3. **Fake degree polynomials**: `YoungDiagram.bivariateFakeDegree`, `YoungDiagram.fakeDegreeEval`,
   `Nat.Partition.bivariateFakeDegree`, and `Nat.Partition.fakeDegreeEval`, with specializations at
   $t = 1$ and $q = 1$, functoriality, and evaluation $(q^2 + q) t$ on the hook shape $(2, 1)$.
4. **Reversed quasisymmetric series & Stanley's theorem**: Gessel's reversed specialization series
   $(t; q)_{n+1} \sum_{m \ge 0} t^m Q_{D, n}(q^m, \dots, 1) = q^{\mathrm{maj}(D)} t^{|D|}$ and
   Stanley's principal specialization theorem (Stanley 1971, Prop. 8.3 / *EC2* Prop. 7.19.11).

## Main declarations

- **Descent-set major index**: `DualEquivalence.setMajorIndex`, `DualEquivalence.setMajorIndex_def`,
  `DualEquivalence.setMajorIndex_empty`, `DualEquivalence.setMajorIndex_eq_zero_iff`,
  `DualEquivalence.setMajorIndex_univ`, `DualEquivalence.setMajorIndex_compl_add`.
- **Tableau statistics**: `TauCeti.StandardYoungTableau.descentCount`,
  `TauCeti.StandardYoungTableau.majorIndex`, `TauCeti.StandardYoungTableau.descentCount_bot`,
  `TauCeti.StandardYoungTableau.majorIndex_bot`,
  `TauCeti.StandardYoungTableau.descentCount_rowSuperstandard`,
  `TauCeti.StandardYoungTableau.descentCount_rowSuperstandard_of_colLen_le_one`,
  `TauCeti.StandardYoungTableau.majorIndex_rowSuperstandard_of_colLen_le_one`,
  `TauCeti.StandardYoungTableau.descentCount_transpose_add`,
  `TauCeti.StandardYoungTableau.majorIndex_transpose_add`.
- **Fake degrees**: `YoungDiagram.bivariateFakeDegree`, `YoungDiagram.fakeDegreeEval`,
  `Nat.Partition.bivariateFakeDegree`, `Nat.Partition.fakeDegreeEval`,
  `YoungDiagram.eval_one_bivariateFakeDegree`, `YoungDiagram.fakeDegreeEval_one`,
  `YoungDiagram.eval_one_bivariateFakeDegree_one`, `YoungDiagram.bivariateFakeDegree_bot`,
  `YoungDiagram.map_bivariateFakeDegree`,
  `YoungDiagram.bivariateFakeDegree_singletonSecondRow_one`.
- **Principal specialization series**: `DualEquivalence.qPochhammer_mul_revFundamentalQSymSeries`,
  `DualEquivalence.revFundamentalQSymSeries_eq_mul_invOfUnit_qPochhammer`,
  `YoungDiagram.eval_pow_diagramSchurPoly_eq_eval_revPow`,
  `YoungDiagram.qPochhammer_mul_principalSchurSeries_eq_bivariateFakeDegree`,
  `YoungDiagram.bivariateFakeDegree_mul_invOfUnit_qPochhammer`,
  `Nat.Partition.qPochhammer_mul_principalSchurSeries_eq_bivariateFakeDegree`,
  `Nat.Partition.bivariateFakeDegree_mul_invOfUnit_qPochhammer`.
-/

public section

namespace DualEquivalence

open Finset MvPolynomial

/-- The **major index** $\mathrm{maj}(D) = \sum_{j \in D} (j + 1)$ of `D : Finset (Fin (n - 1))`. -/
def setMajorIndex {n : ℕ} (D : Finset (Fin (n - 1))) : ℕ :=
  ∑ j ∈ D, (j.1 + 1)

/-- Explicit sum formula for `DualEquivalence.setMajorIndex`. -/
theorem setMajorIndex_def {n : ℕ} (D : Finset (Fin (n - 1))) :
    setMajorIndex D = ∑ j ∈ D, (j.1 + 1) := by rfl

@[simp, grind =]
theorem setMajorIndex_empty {n : ℕ} : setMajorIndex (∅ : Finset (Fin (n - 1))) = 0 := by
  rw [setMajorIndex_def, sum_empty]

@[simp, grind =]
theorem setMajorIndex_singleton {n : ℕ} (j : Fin (n - 1)) : setMajorIndex {j} = j.1 + 1 := by
  rw [setMajorIndex_def, sum_singleton]

theorem setMajorIndex_insert {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin (n - 1))} (hj : j ∉ D) :
    setMajorIndex (insert j D) = j.1 + 1 + setMajorIndex D := by
  rw [setMajorIndex_def, sum_insert hj, ← setMajorIndex_def]

/-- `setMajorIndex D` vanishes if and only if `D` is empty. -/
@[simp, grind =]
theorem setMajorIndex_eq_zero_iff {n : ℕ} {D : Finset (Fin (n - 1))} :
    setMajorIndex D = 0 ↔ D = ∅ := by
  rw [setMajorIndex_def, sum_eq_zero_iff]
  exact ⟨fun h ↦ eq_empty_of_forall_notMem fun j hj ↦ Nat.succ_ne_zero j.1 (h j hj),
    fun h ↦ h ▸ fun _ hj ↦ absurd hj (notMem_empty _)⟩

/-- Casting a descent set along `finCongr` preserves `setMajorIndex`. -/
theorem setMajorIndex_map_finCongr {m n : ℕ} (h : m - 1 = n - 1) (D : Finset (Fin (m - 1))) :
    setMajorIndex (n := n) (D.map (finCongr h).toEmbedding) = setMajorIndex D := by
  rw [setMajorIndex_def, setMajorIndex_def, sum_map]; rfl

/-- The major index of the full descent set `Finset.univ : Finset (Fin (n - 1))` is `n.choose 2`. -/
@[simp, grind =]
theorem setMajorIndex_univ (n : ℕ) :
    setMajorIndex (Finset.univ : Finset (Fin (n - 1))) = n.choose 2 := by
  rw [setMajorIndex_def]
  rcases n with _ | k
  · simp
  · change ∑ j : Fin k, (j.1 + 1) = (k + 1).choose 2
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) k]
    have hsum := Finset.sum_range_succ' (fun i ↦ i) k
    rw [Nat.add_zero, Finset.sum_range_id, ← Nat.choose_two_right] at hsum
    exact hsum.symm

/-- **Complement duality for `setMajorIndex`**: for every `D : Finset (Fin (n - 1))`,
`setMajorIndex (Finset.univ \ D) + setMajorIndex D = n.choose 2`. -/
theorem setMajorIndex_compl_add {n : ℕ} (D : Finset (Fin (n - 1))) :
    setMajorIndex (Finset.univ \ D) + setMajorIndex D = n.choose 2 := by
  rw [setMajorIndex_def, setMajorIndex_def, ← sum_union disjoint_sdiff_self_left,
    sdiff_union_of_subset (subset_univ D), ← setMajorIndex_def, setMajorIndex_univ]

/-- Sharp upper bound `setMajorIndex D ≤ n.choose 2` for `D : Finset (Fin (n - 1))`. -/
theorem setMajorIndex_le_choose_two {n : ℕ} (D : Finset (Fin (n - 1))) :
    setMajorIndex D ≤ n.choose 2 := by have := setMajorIndex_compl_add D; omega

section ReversedFundamentalSeries

private def desStep {k : ℕ} (D : Finset (Fin k)) (j : Fin k) : ℕ := if j ∈ D then 1 else 0

private theorem sum_desStep {k : ℕ} (D : Finset (Fin k)) :
    ∑ j : Fin k, desStep D j = D.card := by simp [desStep]

private theorem sum_mul_desStep {k : ℕ} (D : Finset (Fin k)) :
    ∑ j : Fin k, (j.1 + 1) * desStep D j = setMajorIndex (n := k + 1) D := by
  rw [setMajorIndex_def]; simp [desStep]

private theorem mem_descentCompatibleSeqs_succ_iff {m k : ℕ} {D : Finset (Fin k)}
    {f : Fin (k + 1) → Fin (m + 1)} :
    f ∈ descentCompatibleSeqs (m + 1) (k + 1) D ↔
      ∀ j : Fin k, (f j.castSucc).1 + desStep D j ≤ (f j.succ).1 := by
  rw [mem_descentCompatibleSeqs_iff]
  refine ⟨fun ⟨hmono, hdes⟩ j ↦ ?_, fun h ↦ ⟨Fin.monotone_iff_le_succ.mpr fun j ↦ ?_, ?_⟩⟩
  · by_cases hj : j ∈ D
    · simp only [desStep, ite_eq_left hj]; exact Nat.succ_le_of_lt (hdes j hj)
    · simp only [desStep, ite_eq_right hj, Nat.add_zero]; exact hmono j.castSucc_le_succ
  · exact Fin.le_def.mpr ((Nat.le_add_right _ _).trans (h j))
  · intro j hj; have hle := h j; simp only [desStep, ite_eq_left hj] at hle
    exact Fin.lt_def.mpr hle

private def seqToTuple (m : ℕ) {k : ℕ} (D : Finset (Fin k)) (f : Fin (k + 1) → Fin (m + 1)) :
    Fin (k + 2) → ℕ :=
  Fin.cases (f 0).1 <| Fin.lastCases (m - (f (Fin.last k)).1) fun j ↦
    (f j.succ).1 - ((f j.castSucc).1 + desStep D j)

private theorem telescope_monotone_fin : ∀ {k : ℕ} (g : Fin (k + 1) → ℕ),
    (∀ j : Fin k, g j.castSucc ≤ g j.succ) →
      g 0 + ∑ j : Fin k, (g j.succ - g j.castSucc) = g (Fin.last k)
  | 0, g, _ => by simp
  | k + 1, g, hg => by
      rw [Fin.sum_univ_castSucc, ← Nat.add_assoc]
      have ih := telescope_monotone_fin (fun i : Fin (k + 1) ↦ g i.castSucc) fun j ↦ hg j.castSucc
      have hlast : g (Fin.last k).castSucc ≤ g (Fin.last (k + 1)) := by
        simpa [Fin.succ_last] using hg (Fin.last k)
      change (fun i : Fin (k + 1) ↦ g i.castSucc) 0 +
          ∑ j : Fin k, (g j.succ.castSucc - g j.castSucc.castSucc) +
          (g (Fin.last k).succ - g (Fin.last k).castSucc) = g (Fin.last (k + 1))
      rw [ih, Fin.succ_last]; exact Nat.add_sub_of_le hlast

private theorem sum_by_parts_antitone_fin : ∀ {k : ℕ} (g : Fin (k + 1) → ℕ),
    (∀ j : Fin k, g j.succ ≤ g j.castSucc) →
      (∑ j : Fin k, (j.1 + 1) * (g j.castSucc - g j.succ)) + (k + 1) * g (Fin.last k) =
        ∑ i : Fin (k + 1), g i
  | 0, g, _ => by simp
  | k + 1, g, hg => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := k + 1)]
      have ih := sum_by_parts_antitone_fin (fun i : Fin (k + 1) ↦ g i.castSucc)
        fun j ↦ hg j.castSucc
      have hlast : g (Fin.last (k + 1)) ≤ g (Fin.last k).castSucc := by
        simpa [Fin.succ_last] using hg (Fin.last k)
      have hcomb : ((Fin.last k).1 + 1) * (g (Fin.last k).castSucc - g (Fin.last k).succ) +
          (k + 1 + 1) * g (Fin.last (k + 1)) =
          (k + 1) * g (Fin.last k).castSucc + g (Fin.last (k + 1)) := by
        rw [Fin.val_last, Fin.succ_last, Nat.succ_mul (k + 1), ← Nat.add_assoc, ← Nat.mul_add,
          Nat.sub_add_cancel hlast]
      simp only [Fin.val_castSucc, Fin.succ_castSucc]
      rw [Nat.add_assoc, hcomb, ← Nat.add_assoc, ih]

private theorem card_add_sum_seqToTuple {m k : ℕ} {D : Finset (Fin k)}
    {f : Fin (k + 1) → Fin (m + 1)} (hf : f ∈ descentCompatibleSeqs (m + 1) (k + 1) D) :
    D.card + ∑ r : Fin (k + 2), seqToTuple m D f r = m := by
  have hstep := mem_descentCompatibleSeqs_succ_iff.mp hf
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← sum_desStep D]
  simp only [seqToTuple, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last]
  have hmid : (∑ j : Fin k, desStep D j) +
      ∑ j : Fin k, ((f j.succ).1 - ((f j.castSucc).1 + desStep D j)) =
      ∑ j : Fin k, ((f j.succ).1 - (f j.castSucc).1) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by have := hstep j; omega
  have htel := telescope_monotone_fin (fun i ↦ (f i).1)
    fun j ↦ (Nat.le_add_right _ _).trans (hstep j)
  have hlt : (f (Fin.last k)).1 ≤ m := Nat.le_of_lt_succ (f (Fin.last k)).2
  omega

private theorem sum_sub_eq_setMajorIndex_add {m k : ℕ} {D : Finset (Fin k)}
    {f : Fin (k + 1) → Fin (m + 1)} (hf : f ∈ descentCompatibleSeqs (m + 1) (k + 1) D) :
    ∑ i : Fin (k + 1), (m - (f i).1) =
      setMajorIndex (n := k + 1) D + ∑ r : Fin (k + 2), r.1 * seqToTuple m D f r := by
  have hstep := mem_descentCompatibleSeqs_succ_iff.mp hf
  conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← sum_mul_desStep D]
  simp only [seqToTuple, Fin.val_zero, zero_mul, zero_add, Fin.cases_succ, Fin.lastCases_castSucc,
    Fin.lastCases_last, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  have hcomb : (∑ j : Fin k, (j.1 + 1) * desStep D j) +
      ∑ i : Fin k, (i.1 + 1) * ((f i.succ).1 - ((f i.castSucc).1 + desStep D i)) =
      ∑ j : Fin k, (j.1 + 1) * ((m - (f j.castSucc).1) - (m - (f j.succ).1)) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    have := hstep j; have := Nat.le_of_lt_succ (f j.succ).2
    rw [← Nat.mul_add]; exact congrArg ((j.1 + 1) * ·) (by omega)
  rw [← Nat.add_assoc, hcomb]
  exact (sum_by_parts_antitone_fin (fun i ↦ m - (f i).1) fun j ↦ by have := hstep j; omega).symm

private def tuplePrefixVal {k : ℕ} (D : Finset (Fin k)) (e : Fin (k + 2) → ℕ)
    (i : Fin (k + 1)) : ℕ :=
  e 0 + ∑ j ∈ univ.filter (fun j : Fin k ↦ j.1 < i.1), (e j.castSucc.succ + desStep D j)

private theorem tuplePrefixVal_succ {k : ℕ} (D : Finset (Fin k)) (e : Fin (k + 2) → ℕ) (j : Fin k) :
    tuplePrefixVal D e j.succ =
      tuplePrefixVal D e j.castSucc + (e j.castSucc.succ + desStep D j) := by
  have hfilt : univ.filter (fun u : Fin k ↦ u.1 < j.succ.1) =
      insert j (univ.filter fun u : Fin k ↦ u.1 < j.castSucc.1) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc]
    exact ⟨fun h ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inr (Or.inl ∘ Fin.ext),
      fun h ↦ h.elim (fun he ↦ by subst he; omega) fun hl ↦ by omega⟩
  rw [tuplePrefixVal, tuplePrefixVal, hfilt, sum_insert (by simp [Fin.val_castSucc])]; omega

private theorem tuplePrefixVal_last_add {k : ℕ} (D : Finset (Fin k)) (e : Fin (k + 2) → ℕ) :
    tuplePrefixVal D e (Fin.last k) + e (Fin.last k).succ =
      D.card + ∑ r : Fin (k + 2), e r := by
  have hfilt : univ.filter (fun j : Fin k ↦ j.1 < (Fin.last k).1) = univ := by
    ext j; simp [Fin.val_last]
  rw [tuplePrefixVal, hfilt, sum_add_distrib, sum_desStep, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc]; omega

private def tupleToSeq (m : ℕ) {k : ℕ} (D : Finset (Fin k)) (e : Fin (k + 2) → ℕ)
    (he : D.card + ∑ r : Fin (k + 2), e r = m) : Fin (k + 1) → Fin (m + 1) :=
  fun i ↦ ⟨tuplePrefixVal D e i, by
    have hmono : Monotone (tuplePrefixVal D e) := Fin.monotone_iff_le_succ.mpr fun j ↦ by
      rw [tuplePrefixVal_succ]; exact Nat.le_add_right _ _
    have := hmono (Fin.le_last i); have := tuplePrefixVal_last_add D e; omega⟩

private theorem tupleToSeq_mem {m k : ℕ} (D : Finset (Fin k)) (e : Fin (k + 2) → ℕ)
    (he : D.card + ∑ r : Fin (k + 2), e r = m) :
    tupleToSeq m D e he ∈ descentCompatibleSeqs (m + 1) (k + 1) D := by
  rw [mem_descentCompatibleSeqs_succ_iff]; intro j
  change tuplePrefixVal D e j.castSucc + desStep D j ≤ tuplePrefixVal D e j.succ
  rw [tuplePrefixVal_succ]; omega

private theorem seqToTuple_tupleToSeq {m k : ℕ} (D : Finset (Fin k)) (e : Fin (k + 2) → ℕ)
    (he : D.card + ∑ r : Fin (k + 2), e r = m) :
    seqToTuple m D (tupleToSeq m D e he) = e := by
  funext r; refine Fin.cases ?_ (fun s ↦ Fin.lastCases ?_ (fun j ↦ ?_) s) r
  · simp [seqToTuple, tupleToSeq, tuplePrefixVal]
  · simp only [seqToTuple, Fin.cases_succ, Fin.lastCases_last, tupleToSeq]
    have := tuplePrefixVal_last_add D e; omega
  · simp only [seqToTuple, Fin.cases_succ, Fin.lastCases_castSucc, tupleToSeq]
    rw [tuplePrefixVal_succ]; omega

private theorem tupleToSeq_seqToTuple {m k : ℕ} (D : Finset (Fin k))
    {f : Fin (k + 1) → Fin (m + 1)} (hf : f ∈ descentCompatibleSeqs (m + 1) (k + 1) D) :
    tupleToSeq m D (seqToTuple m D f) (card_add_sum_seqToTuple hf) = f := by
  have hstep := mem_descentCompatibleSeqs_succ_iff.mp hf
  funext i; apply Fin.ext; change tuplePrefixVal D (seqToTuple m D f) i = (f i).1
  refine Fin.induction (by simp [tuplePrefixVal, seqToTuple]) (fun j ih ↦ ?_) i
  rw [tuplePrefixVal_succ, ih]; simp only [seqToTuple, Fin.cases_succ, Fin.lastCases_castSucc]
  have := hstep j; omega

section PowerSeriesGeom

variable {R : Type*} [CommRing R]

private noncomputable def geomSeries (a : R) : PowerSeries R := PowerSeries.mk fun d ↦ a ^ d

private theorem one_sub_X_mul_C_mul_geomSeries (a : R) :
    (1 - PowerSeries.X * PowerSeries.C a) * geomSeries a = 1 := by
  ext m; rw [sub_mul, one_mul, mul_comm PowerSeries.X (PowerSeries.C a), mul_assoc, map_sub,
    PowerSeries.coeff_C_mul]
  rcases m with _ | d
  · simp [geomSeries]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero d)]
    simp [geomSeries, pow_succ']

private theorem qPochhammer_mul_prod_geomSeries (q : R) (N : ℕ) :
    QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) N *
      ∏ r ∈ Finset.range N, geomSeries (q ^ r) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [QAnalogue.qPochhammer_succ_right, Finset.prod_range_succ, ← map_pow]
      have hmul : QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) N *
          (1 - PowerSeries.X * PowerSeries.C (q ^ N)) *
          ((∏ r ∈ Finset.range N, geomSeries (q ^ r)) * geomSeries (q ^ N)) =
          (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) N *
            ∏ r ∈ Finset.range N, geomSeries (q ^ r)) *
            ((1 - PowerSeries.X * PowerSeries.C (q ^ N)) * geomSeries (q ^ N)) := by ring
      rw [hmul, ih, one_sub_X_mul_C_mul_geomSeries, mul_one]

private theorem card_add_sum_antidiag {m k : ℕ} {D : Finset (Fin k)} (hDm : D.card ≤ m)
    {l : Fin (k + 2) →₀ ℕ} (hl : l ∈ Finset.finsuppAntidiag univ (m - D.card)) :
    D.card + ∑ r : Fin (k + 2), l r = m := by
  have hsum : ∑ r : Fin (k + 2), l r = m - D.card := (Finset.mem_finsuppAntidiag.mp hl).1
  omega

private theorem eval_revPow_fundamentalQSym_succ_eq_coeff (q : R) (k : ℕ) (D : Finset (Fin k))
    (m : ℕ) :
    MvPolynomial.eval (fun a : Fin (m + 1) ↦ q ^ (m - (a : ℕ)))
        (fundamentalQSym R (m + 1) (k + 1) D) =
      PowerSeries.coeff m (PowerSeries.C (q ^ setMajorIndex (n := k + 1) D) *
        PowerSeries.X ^ D.card * ∏ r ∈ Finset.range (k + 2), geomSeries (q ^ r)) := by
  classical
  rw [fundamentalQSym_def, map_sum]
  have heval : ∀ f : Fin (k + 1) → Fin (m + 1),
      (MvPolynomial.eval fun a : Fin (m + 1) ↦ q ^ (m - (a : ℕ))) (∏ i : Fin (k + 1), X (f i)) =
        q ^ ∑ i : Fin (k + 1), (m - (f i).1) := fun f ↦ by
    rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.eval_X _
  simp_rw [heval]
  rw [← Fin.prod_univ_eq_prod_range (fun r ↦ geomSeries (q ^ r)) (k + 2),
    mul_comm (PowerSeries.C (q ^ setMajorIndex (n := k + 1) D)) (PowerSeries.X ^ D.card),
    mul_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with hDm
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_prod, Finset.mul_sum]
    refine sum_bij'
      (fun f _ ↦ Finsupp.equivFunOnFinite.symm (seqToTuple m D f))
      (fun l hl ↦ tupleToSeq m D l (card_add_sum_antidiag hDm hl))
      (fun f hf ↦ Finset.mem_finsuppAntidiag.mpr ⟨by
        have := card_add_sum_seqToTuple hf
        change ∑ r : Fin (k + 2), seqToTuple m D f r = m - D.card; omega, subset_univ _⟩)
      (fun l hl ↦ tupleToSeq_mem D l (card_add_sum_antidiag hDm hl))
      (fun f hf ↦ tupleToSeq_seqToTuple D hf)
      (fun l hl ↦ Finsupp.ext fun r ↦
        congrFun (seqToTuple_tupleToSeq D l (card_add_sum_antidiag hDm hl)) r)
      fun f hf ↦ ?_
    rw [sum_sub_eq_setMajorIndex_add hf, pow_add]; congr 1
    rw [← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    change q ^ (r.1 * seqToTuple m D f r) =
      PowerSeries.coeff (seqToTuple m D f r) (geomSeries (q ^ r.1))
    rw [geomSeries, PowerSeries.coeff_mk, pow_mul]
  · refine Finset.sum_eq_zero fun f hf ↦ absurd ?_ hDm
    have := card_add_sum_seqToTuple hf; omega

/-- **Reversed principal specialization series of Gessel's fundamental quasisymmetric polynomials.**
For any commutative ring `R`, `q : R`, `n : ℕ`, and `D : Finset (Fin (n - 1))`, multiplying the
formal power series of $Q_{D, n}(q^m, \dots, 1)$ by $(t; q)_{n+1}$ yields
$q^{\mathrm{maj}(D)} t^{|D|}$. -/
theorem qPochhammer_mul_revFundamentalQSymSeries (q : R) (n : ℕ) (D : Finset (Fin (n - 1))) :
    QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (n + 1) *
        PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)))
          (fundamentalQSym R (m + 1) n D)) =
      PowerSeries.C (q ^ setMajorIndex D) * PowerSeries.X ^ D.card := by
  rcases n with _ | k
  · have hD : D = ∅ := eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
    subst hD
    simp only [fundamentalQSym_zero, map_one, setMajorIndex_empty, pow_zero, card_empty, mul_one]
    rw [QAnalogue.qPochhammer_one]
    simpa [geomSeries] using one_sub_X_mul_C_mul_geomSeries (1 : R)
  · have hser : PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)))
          (fundamentalQSym R (m + 1) (k + 1) D)) =
        PowerSeries.C (q ^ setMajorIndex D) * PowerSeries.X ^ D.card *
          ∏ r ∈ Finset.range (k + 2), geomSeries (q ^ r) := by
      ext m; rw [PowerSeries.coeff_mk, eval_revPow_fundamentalQSym_succ_eq_coeff]
    rw [hser]
    have hmul : QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (k + 2) *
        (PowerSeries.C (q ^ setMajorIndex D) * PowerSeries.X ^ D.card *
          ∏ r ∈ Finset.range (k + 2), geomSeries (q ^ r)) =
        (PowerSeries.C (q ^ setMajorIndex D) * PowerSeries.X ^ D.card) *
          (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (k + 2) *
            ∏ r ∈ Finset.range (k + 2), geomSeries (q ^ r)) := by ring
    rw [hmul, qPochhammer_mul_prod_geomSeries, mul_one]

/-- The finite $q$-Pochhammer symbol `(X; C q)_N` in `PowerSeries R` has constant term `1`. -/
@[simp, grind =]
theorem constantCoeff_qPochhammer_X (q : R) (N : ℕ) :
    PowerSeries.constantCoeff (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) N) = 1 := by
  rw [QAnalogue.map_qPochhammer, PowerSeries.constantCoeff_X, QAnalogue.qPochhammer_def]; simp

/-- **Unit-inverse form of Gessel's reversed specialization series.** In `PowerSeries R`,
$(q^{\mathrm{maj}(D)} t^{|D|}) (t; q)_{n+1}^{-1} = \sum_{m \ge 0} t^m Q_{D, n}(q^m, \dots, 1)$. -/
theorem revFundamentalQSymSeries_eq_mul_invOfUnit_qPochhammer (q : R) (n : ℕ)
    (D : Finset (Fin (n - 1))) :
    (PowerSeries.C (q ^ setMajorIndex D) * PowerSeries.X ^ D.card) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (n + 1)) 1 =
      PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)))
        (fundamentalQSym R (m + 1) n D)) := by
  rw [← qPochhammer_mul_revFundamentalQSymSeries q n D]
  set P := QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (n + 1)
  set S := PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)))
    (fundamentalQSym R (m + 1) n D))
  have hunit : P * PowerSeries.invOfUnit P 1 = 1 :=
    PowerSeries.mul_invOfUnit P 1 (constantCoeff_qPochhammer_X q (n + 1))
  calc P * S * PowerSeries.invOfUnit P 1 = S * (P * PowerSeries.invOfUnit P 1) := by ring
    _ = S := by rw [hunit, mul_one]

end PowerSeriesGeom

end ReversedFundamentalSeries

end DualEquivalence

namespace TauCeti.StandardYoungTableau

/-- The **descent count** $\mathrm{des}(T) = |\mathrm{Des}(T)|$ of a standard Young tableau `T`. -/
def descentCount {μ : YoungDiagram} (T : StandardYoungTableau μ) : ℕ :=
  (DualEquivalence.sytDescentSet T).card

/-- Explicit cardinality formula for `TauCeti.StandardYoungTableau.descentCount`. -/
theorem descentCount_def {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.descentCount = (DualEquivalence.sytDescentSet T).card := by rfl

/-- The **major index** $\mathrm{maj}(T) = \sum_{j \in \mathrm{Des}(T)} (j + 1)$ of `T`. -/
def majorIndex {μ : YoungDiagram} (T : StandardYoungTableau μ) : ℕ :=
  DualEquivalence.setMajorIndex (DualEquivalence.sytDescentSet T)

/-- Explicit unfolding of `TauCeti.StandardYoungTableau.majorIndex` via `setMajorIndex`. -/
theorem majorIndex_def {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.majorIndex = DualEquivalence.setMajorIndex (DualEquivalence.sytDescentSet T) := by rfl

@[simp, grind =]
theorem descentCount_eq_zero_iff {μ : YoungDiagram} {T : StandardYoungTableau μ} :
    T.descentCount = 0 ↔ DualEquivalence.sytDescentSet T = ∅ := by
  rw [descentCount_def, Finset.card_eq_zero]

@[simp, grind =]
theorem majorIndex_eq_zero_iff {μ : YoungDiagram} {T : StandardYoungTableau μ} :
    T.majorIndex = 0 ↔ DualEquivalence.sytDescentSet T = ∅ := by
  rw [majorIndex_def, DualEquivalence.setMajorIndex_eq_zero_iff]

/-- Every standard Young tableau of shape `μ` has at most `μ.card - 1` descents. -/
theorem descentCount_le_card_sub_one {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.descentCount ≤ μ.card - 1 := by
  rw [descentCount_def]; simpa using Finset.card_le_univ (DualEquivalence.sytDescentSet T)

/-- Every standard Young tableau of shape `μ` has major index at most `μ.card.choose 2`. -/
theorem majorIndex_le_choose_two {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.majorIndex ≤ μ.card.choose 2 :=
  DualEquivalence.setMajorIndex_le_choose_two (DualEquivalence.sytDescentSet T)

private theorem compWeight_le_take_iff (L : List ℕ+) (k : ℕ) :
    NSym.compWeight L ≤ NSym.compWeight (L.take k) ↔ L.length ≤ k := by
  induction L generalizing k with
  | nil => simp
  | cons a t ih =>
      rcases k with _ | k
      · simp only [List.take_zero, NSym.compWeight_nil, NSym.compWeight_cons, List.length_cons]
        have := a.pos; omega
      · simp only [List.take_succ_cons, NSym.compWeight_cons, List.length_cons,
          Nat.add_le_add_iff_left, Nat.succ_le_succ_iff, ih k]

private theorem card_eq_length_descentSetToComp_sub_one (n : ℕ) (D : Finset (Fin (n - 1))) :
    D.card = (DualEquivalence.descentSetToComp n D).length - 1 := by
  rcases n with _ | m
  · have hD : D = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 j
    subst hD; simp
  · set L := DualEquivalence.descentSetToComp (m + 1) D
    have hL : NSym.compWeight L = m + 1 := DualEquivalence.compWeight_descentSetToComp (m + 1) D
    have hfilt : (D.filter fun j : Fin (m + 1 - 1) ↦ j.1 + 1 < m + 1) = D :=
      Finset.filter_eq_self.mpr fun j _ ↦ Nat.succ_lt_succ j.2
    have hiff : ∀ k, L.length ≤ k ↔ D.card < k := fun k ↦ by
      rw [← compWeight_le_take_iff, hL,
        DualEquivalence.le_compWeight_take_descentSetToComp_iff D k (m + 1) le_rfl, hfilt]; simp
    have := (hiff L.length).mp le_rfl
    have := (hiff (D.card + 1)).mpr (Nat.lt_succ_self D.card); omega

/-- The **row-superstandard tableau** of shape `μ` has `μ.colLen 0 - 1` descents. -/
@[simp, grind =]
theorem descentCount_rowSuperstandard (μ : YoungDiagram) :
    (rowSuperstandard μ).descentCount = μ.colLen 0 - 1 := by
  rw [descentCount_def, card_eq_length_descentSetToComp_sub_one μ.card,
    DualEquivalence.descentSetToComp_rowSuperstandard, DualEquivalence.length_rowLengthsComp]

/-- When `μ` has at most one row (`μ.colLen 0 ≤ 1`), `rowSuperstandard μ` has `0` descents. -/
theorem descentCount_rowSuperstandard_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    (rowSuperstandard μ).descentCount = 0 := by rw [descentCount_rowSuperstandard]; omega

/-- When `μ` has at most one row (`μ.colLen 0 ≤ 1`), `rowSuperstandard μ` has `majorIndex = 0`. -/
theorem majorIndex_rowSuperstandard_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    (rowSuperstandard μ).majorIndex = 0 := by
  rw [majorIndex_eq_zero_iff, ← descentCount_eq_zero_iff]
  exact descentCount_rowSuperstandard_of_colLen_le_one h

/-- When `μ` has at most one row (`μ.colLen 0 ≤ 1`), every `T : StandardYoungTableau μ` has
`descentCount = 0`. -/
theorem descentCount_eq_zero_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1)
    (T : StandardYoungTableau μ) : T.descentCount = 0 := by
  rw [eq_rowSuperstandard_of_colLen_le_one h T]
  exact descentCount_rowSuperstandard_of_colLen_le_one h

/-- When `μ` has at most one row (`μ.colLen 0 ≤ 1`), every `T : StandardYoungTableau μ` has
`majorIndex = 0`. -/
theorem majorIndex_eq_zero_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1)
    (T : StandardYoungTableau μ) : T.majorIndex = 0 := by
  rw [eq_rowSuperstandard_of_colLen_le_one h T]
  exact majorIndex_rowSuperstandard_of_colLen_le_one h

/-- On the empty diagram `⊥`, every standard Young tableau has `descentCount = 0`. -/
@[simp, grind =]
theorem descentCount_bot (T : StandardYoungTableau ⊥) : T.descentCount = 0 :=
  descentCount_eq_zero_of_colLen_le_one (by simp) T

/-- On the empty diagram `⊥`, every standard Young tableau has `majorIndex = 0`. -/
@[simp, grind =]
theorem majorIndex_bot (T : StandardYoungTableau ⊥) : T.majorIndex = 0 :=
  majorIndex_eq_zero_of_colLen_le_one (by simp) T

/-- **Transpose duality for `descentCount`**:
`T.transpose.descentCount + T.descentCount = μ.card - 1`. -/
theorem descentCount_transpose_add {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.descentCount + T.descentCount = μ.card - 1 := by
  have hc := congrArg Finset.card (DualEquivalence.sytDescentSet_transpose T)
  rw [Finset.card_map] at hc
  rw [descentCount_def, descentCount_def, hc,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Transpose duality for `majorIndex`**:
`T.transpose.majorIndex + T.majorIndex = μ.card.choose 2`. -/
theorem majorIndex_transpose_add {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.transpose.majorIndex + T.majorIndex = μ.card.choose 2 := by
  have hm := congrArg DualEquivalence.setMajorIndex (DualEquivalence.sytDescentSet_transpose T)
  rw [DualEquivalence.setMajorIndex_map_finCongr] at hm
  rw [majorIndex_def, majorIndex_def, hm]
  exact DualEquivalence.setMajorIndex_compl_add (DualEquivalence.sytDescentSet T)

end TauCeti.StandardYoungTableau

namespace YoungDiagram

open TauCeti

section FakeDegreeSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The **bivariate fake degree polynomial**
$f^\mu(q, t) = \sum_{T \in \mathrm{SYT}(\mu)} q^{\mathrm{maj}(T)} t^{\mathrm{des}(T)} \in R[t]$. -/
noncomputable def bivariateFakeDegree (q : R) (μ : YoungDiagram) : Polynomial R :=
  ∑ T : StandardYoungTableau μ, Polynomial.C (q ^ T.majorIndex) * Polynomial.X ^ T.descentCount

/-- Explicit sum formula for `YoungDiagram.bivariateFakeDegree`. -/
theorem bivariateFakeDegree_def (q : R) (μ : YoungDiagram) :
    bivariateFakeDegree q μ =
      ∑ T : StandardYoungTableau μ,
        Polynomial.C (q ^ T.majorIndex) * Polynomial.X ^ T.descentCount := by rfl

/-- The **univariate fake degree** $f^\mu(q) = \sum_{T \in \mathrm{SYT}(\mu)} q^{\mathrm{maj}(T)}$.
-/
noncomputable def fakeDegreeEval (q : R) (μ : YoungDiagram) : R :=
  ∑ T : StandardYoungTableau μ, q ^ T.majorIndex

/-- Explicit sum formula for `YoungDiagram.fakeDegreeEval`. -/
theorem fakeDegreeEval_def (q : R) (μ : YoungDiagram) :
    fakeDegreeEval q μ = ∑ T : StandardYoungTableau μ, q ^ T.majorIndex := by rfl

/-- The degree-`d` coefficient of `bivariateFakeDegree q μ` sums `q ^ T.majorIndex` over standard
Young tableaux `T` of shape `μ` with `T.descentCount = d`. -/
theorem coeff_bivariateFakeDegree (q : R) (μ : YoungDiagram) (d : ℕ) :
    (bivariateFakeDegree q μ).coeff d =
      ∑ T ∈ Finset.univ.filter (fun T : StandardYoungTableau μ ↦ T.descentCount = d),
        q ^ T.majorIndex := by
  rw [bivariateFakeDegree_def, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  exact ite_congr (propext (eq_comm (a := d) (b := T.descentCount))) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Evaluating `bivariateFakeDegree q μ` at `X = 1` recovers `fakeDegreeEval q μ`. -/
@[simp, grind =]
theorem eval_one_bivariateFakeDegree (q : R) (μ : YoungDiagram) :
    (bivariateFakeDegree q μ).eval 1 = fakeDegreeEval q μ := by
  rw [bivariateFakeDegree_def, fakeDegreeEval_def, Polynomial.eval_finsetSum]; simp

/-- Evaluating `fakeDegreeEval` at `q = 1` counts standard Young tableaux of shape `μ`. -/
@[simp, grind =]
theorem fakeDegreeEval_one (μ : YoungDiagram) :
    fakeDegreeEval (1 : R) μ = (standardCount μ : R) := by
  rw [fakeDegreeEval_def, standardCount_def]; simp

/-- Specializing `bivariateFakeDegree` at `q = 1` and `X = 1` recovers `standardCount μ`. -/
theorem eval_one_bivariateFakeDegree_one (μ : YoungDiagram) :
    (bivariateFakeDegree (1 : R) μ).eval 1 = (standardCount μ : R) := by
  rw [eval_one_bivariateFakeDegree, fakeDegreeEval_one]

/-- When `μ` has at most one row (`μ.colLen 0 ≤ 1`), `bivariateFakeDegree q μ = 1`. -/
theorem bivariateFakeDegree_of_colLen_le_one (q : R) {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    bivariateFakeDegree q μ = 1 := by
  have huniv : (Finset.univ : Finset (StandardYoungTableau μ)) =
      {StandardYoungTableau.rowSuperstandard μ} := by
    ext T; simp [StandardYoungTableau.eq_rowSuperstandard_of_colLen_le_one h T]
  rw [bivariateFakeDegree_def, huniv, Finset.sum_singleton,
    StandardYoungTableau.descentCount_rowSuperstandard_of_colLen_le_one h,
    StandardYoungTableau.majorIndex_rowSuperstandard_of_colLen_le_one h]; simp

/-- When `μ` has at most one row (`μ.colLen 0 ≤ 1`), `fakeDegreeEval q μ = 1`. -/
theorem fakeDegreeEval_of_colLen_le_one (q : R) {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    fakeDegreeEval q μ = 1 := by
  rw [← eval_one_bivariateFakeDegree, bivariateFakeDegree_of_colLen_le_one q h, Polynomial.eval_one]

/-- On the empty Young diagram `⊥`, `bivariateFakeDegree q ⊥ = 1`. -/
@[simp, grind =]
theorem bivariateFakeDegree_bot (q : R) : bivariateFakeDegree q ⊥ = 1 :=
  bivariateFakeDegree_of_colLen_le_one q (by simp)

/-- On the empty Young diagram `⊥`, `fakeDegreeEval q ⊥ = 1`. -/
@[simp, grind =]
theorem fakeDegreeEval_bot (q : R) : fakeDegreeEval q ⊥ = 1 :=
  fakeDegreeEval_of_colLen_le_one q (by simp)

/-- Ring homomorphisms commute with `bivariateFakeDegree`. -/
@[simp, grind =]
theorem map_bivariateFakeDegree (f : R →+* S) (q : R) (μ : YoungDiagram) :
    Polynomial.map f (bivariateFakeDegree q μ) = bivariateFakeDegree (f q) μ := by
  rw [bivariateFakeDegree_def, bivariateFakeDegree_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by simp

/-- Ring homomorphisms commute with `fakeDegreeEval`. -/
theorem map_fakeDegreeEval (f : R →+* S) (q : R) (μ : YoungDiagram) :
    f (fakeDegreeEval q μ) = fakeDegreeEval (f q) μ := by
  rw [fakeDegreeEval_def, fakeDegreeEval_def, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ map_pow f q T.majorIndex

/-- The degree in `t` of `bivariateFakeDegree q μ` is at most `μ.card - 1`. -/
theorem natDegree_bivariateFakeDegree_le (q : R) (μ : YoungDiagram) :
    (bivariateFakeDegree q μ).natDegree ≤ μ.card - 1 := by
  rw [bivariateFakeDegree_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le (q ^ T.majorIndex) T.descentCount).trans
    T.descentCount_le_card_sub_one

/-- **Order-reversal symmetry of principal specialization**: evaluating `diagramSchurPoly (m + 1)`
at `i ↦ q ^ i` agrees with evaluating it at `i ↦ q ^ (m - i)` over every commutative semiring. -/
theorem eval_pow_diagramSchurPoly_eq_eval_revPow (m : ℕ) (q : R) (μ : YoungDiagram) :
    MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ)) (diagramSchurPoly (m + 1) R μ) =
      MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)))
        (diagramSchurPoly (m + 1) R μ) := by
  conv_lhs =>
    rw [← isSymmetric_diagramSchurPoly (m + 1) R μ Fin.revPerm, MvPolynomial.eval_rename]
  have hfun : ((fun i : Fin (m + 1) ↦ q ^ (i : ℕ)) ∘ ⇑Fin.revPerm) =
      fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)) := funext fun i ↦ by
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    exact congrArg (q ^ ·) (by omega)
  rw [hfun]

end FakeDegreeSemiring

section StanleyPrincipalSeries

variable {R : Type*} [CommRing R]

private theorem coe_bivariateFakeDegree (q : R) (μ : YoungDiagram) :
    ((bivariateFakeDegree q μ : Polynomial R) : PowerSeries R) =
      ∑ T : StandardYoungTableau μ,
        PowerSeries.C (q ^ T.majorIndex) * PowerSeries.X ^ T.descentCount := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, bivariateFakeDegree_def, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X]

/-- **Stanley's Principal Specialization Theorem (denominator-cleared form)** (Stanley 1971,
Prop. 8.3; *Enumerative Combinatorics*, Vol. 2, Prop. 7.19.11): for any commutative ring `R`,
`q : R`, and Young diagram `μ`, in `PowerSeries R` one has
$(t; q)_{|\mu|+1} \sum_{m \ge 0} t^m s_\mu(1, q, \dots, q^m) = f^\mu(q, t)$. -/
theorem qPochhammer_mul_principalSchurSeries_eq_bivariateFakeDegree (q : R) (μ : YoungDiagram) :
    QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (μ.card + 1) *
        PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ))
          (diagramSchurPoly (m + 1) R μ)) =
      ((bivariateFakeDegree q μ : Polynomial R) : PowerSeries R) := by
  have hser : PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ))
        (diagramSchurPoly (m + 1) R μ)) =
      ∑ T : StandardYoungTableau μ,
        PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (m - (i : ℕ)))
          (DualEquivalence.fundamentalQSym R (m + 1) μ.card
            (DualEquivalence.sytDescentSet T))) := by
    ext m
    rw [PowerSeries.coeff_mk, eval_pow_diagramSchurPoly_eq_eval_revPow,
      DualEquivalence.diagramSchurPoly_eq_sum_fundamentalQSym, map_sum, map_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [PowerSeries.coeff_mk]
  rw [hser, Finset.mul_sum, coe_bivariateFakeDegree]
  exact Finset.sum_congr rfl fun T _ ↦
    DualEquivalence.qPochhammer_mul_revFundamentalQSymSeries q μ.card
      (DualEquivalence.sytDescentSet T)

/-- **Stanley's Principal Specialization Theorem (unit-inverse form)**: for any commutative ring
`R`, `q : R`, and Young diagram `μ`, in `PowerSeries R` one has
$f^\mu(q, t) \cdot (t; q)_{|\mu|+1}^{-1} = \sum_{m \ge 0} t^m s_\mu(1, q, \dots, q^m)$. -/
theorem bivariateFakeDegree_mul_invOfUnit_qPochhammer (q : R) (μ : YoungDiagram) :
    ((bivariateFakeDegree q μ : Polynomial R) : PowerSeries R) *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (μ.card + 1)) 1 =
      PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ))
        (diagramSchurPoly (m + 1) R μ)) := by
  rw [← qPochhammer_mul_principalSchurSeries_eq_bivariateFakeDegree q μ]
  set P := QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (μ.card + 1)
  set S := PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ))
    (diagramSchurPoly (m + 1) R μ))
  have hunit : P * PowerSeries.invOfUnit P 1 = 1 :=
    PowerSeries.mul_invOfUnit P 1 (DualEquivalence.constantCoeff_qPochhammer_X q (μ.card + 1))
  calc P * S * PowerSeries.invOfUnit P 1 = S * (P * PowerSeries.invOfUnit P 1) := by ring
    _ = S := by rw [hunit, mul_one]

end StanleyPrincipalSeries

section HookTwoOne

private theorem colLen_zero_twoOne :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).colLen 0 = 2 := by
  rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp

private theorem rowLen_zero_twoOne :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen 0 = 2 := by
  rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl

private theorem cells_singletonSecondRow_one :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells =
      {(0, 0), (0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases i with _ | _ | i
  · rw [rowLen_zero_twoOne]; omega
  · rw [rowLen_ofPartition_singletonSecondRow_one 1]; omega
  · rw [rowLen_eq_zero_of_colLen_le (by rw [colLen_zero_twoOne]; omega)]; omega

private theorem transpose_singletonSecondRow_one :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).transpose =
      ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) := by
  apply YoungDiagram.ext; ext ⟨i, j⟩
  rw [mem_cells, mem_transpose, Prod.swap_prod_mk, ← mem_cells, cells_singletonSecondRow_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega

private theorem standardCount_singletonSecondRow_one :
    standardCount (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  set μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  have hcol0 : μ.colLen 0 = 2 := colLen_zero_twoOne
  have hcol1 : μ.colLen 1 = 1 := by
    rw [colLen_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; decide
  have hrow0 : μ.rowLen 0 = 2 := rowLen_zero_twoOne
  have hrow1 : μ.rowLen 1 = 1 := rowLen_ofPartition_singletonSecondRow_one 1
  have hmul := standardCount_mul_prod_hookLength μ
  rw [card_ofPartition, cells_singletonSecondRow_one,
    Finset.prod_insert (by decide : ((0, 0) : ℕ × ℕ) ∉ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ))),
    Finset.prod_insert (by decide : ((0, 1) : ℕ × ℕ) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
    Finset.prod_singleton] at hmul
  simp only [hookLength_def, armLength_def, legLength_def,
    hcol0, hcol1, hrow0, hrow1, Nat.factorial] at hmul
  omega

private theorem majorIndex_rowSuperstandard_singletonSecondRow_one :
    (StandardYoungTableau.rowSuperstandard
      (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))).majorIndex = 2 := by
  set μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  set T := StandardYoungTableau.rowSuperstandard μ
  have hcard : μ.card = 3 := card_ofPartition _
  have hm00 : (0, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by rw [rowLen_zero_twoOne]; omega)
  have hm01 : (0, 1) ∈ μ := mem_iff_lt_rowLen.mpr (by rw [rowLen_zero_twoOne]; omega)
  have hr0 : T.toTableau.rowIndex ⟨0, by omega⟩ = 0 := by
    have hv : T ⟨(0, 0), hm00⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [T])
    rw [← hv, ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply]
  have hr1 : T.toTableau.rowIndex ⟨1, by omega⟩ = 0 := by
    have hv : T ⟨(0, 1), hm01⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [T])
    rw [← hv, ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply]
  have hnot0 : (⟨0, by omega⟩ : Fin (μ.card - 1)) ∉ DualEquivalence.sytDescentSet T := by
    rw [DualEquivalence.mem_sytDescentSet_iff]; dsimp only; rw [hr0, hr1]; exact Nat.lt_irrefl 0
  have hdes : T.descentCount = 1 := by
    rw [StandardYoungTableau.descentCount_rowSuperstandard, colLen_zero_twoOne]
  have hsub : DualEquivalence.sytDescentSet T ⊆ {⟨1, by omega⟩} := fun ⟨v, hv⟩ hj ↦ by
    rw [Finset.mem_singleton]
    rcases v with _ | v
    · exact absurd hj hnot0
    · exact Fin.ext (by dsimp; omega)
  have hD : DualEquivalence.sytDescentSet T = {⟨1, by omega⟩} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton, ← T.descentCount_def, hdes])
  rw [StandardYoungTableau.majorIndex_def, hD, DualEquivalence.setMajorIndex_singleton]

private theorem stats_colSuperstandard_singletonSecondRow_one :
    (StandardYoungTableau.colSuperstandard
        (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))).descentCount = 1 ∧
      (StandardYoungTableau.colSuperstandard
        (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))).majorIndex = 1 := by
  set μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  have hcard : μ.card = 3 := card_ofPartition _
  have hd := (StandardYoungTableau.colSuperstandard μ).descentCount_transpose_add
  have hm := (StandardYoungTableau.colSuperstandard μ).majorIndex_transpose_add
  rw [StandardYoungTableau.transpose_colSuperstandard] at hd hm
  have htd : (StandardYoungTableau.rowSuperstandard μ.transpose).descentCount = 1 := by
    rw [StandardYoungTableau.descentCount_rowSuperstandard, transpose_singletonSecondRow_one,
      colLen_zero_twoOne]
  have htm : (StandardYoungTableau.rowSuperstandard μ.transpose).majorIndex = 2 := by
    rw [transpose_singletonSecondRow_one]; exact majorIndex_rowSuperstandard_singletonSecondRow_one
  rw [htd, hcard] at hd; rw [htm, hcard, show Nat.choose 3 2 = 3 by decide] at hm
  exact ⟨by omega, by omega⟩

/-- **Concrete evaluation on the hook shape $(2, 1)$**: over any commutative semiring `R` and for
every `q : R`, `bivariateFakeDegree q (ofPartition (singletonSecondRow 1)) = C (q ^ 2 + q) * X`. -/
@[simp, grind =]
theorem bivariateFakeDegree_singletonSecondRow_one {R : Type*} [CommSemiring R] (q : R) :
    bivariateFakeDegree q (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) =
      Polynomial.C (q ^ 2 + q) * Polynomial.X := by
  set μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  have hne : StandardYoungTableau.rowSuperstandard μ ≠ StandardYoungTableau.colSuperstandard μ :=
    StandardYoungTableau.rowSuperstandard_ne_colSuperstandard
      (by rw [rowLen_zero_twoOne]; omega) (by rw [colLen_zero_twoOne]; omega)
  have huniv : (Finset.univ : Finset (StandardYoungTableau μ)) =
      {StandardYoungTableau.rowSuperstandard μ, StandardYoungTableau.colSuperstandard μ} := by
    symm; refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, ← standardCount_def, standardCount_singletonSecondRow_one,
      Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  obtain ⟨hcd, hcm⟩ := stats_colSuperstandard_singletonSecondRow_one
  have hrd : (StandardYoungTableau.rowSuperstandard μ).descentCount = 1 := by
    rw [StandardYoungTableau.descentCount_rowSuperstandard, colLen_zero_twoOne]
  rw [bivariateFakeDegree_def, huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
    majorIndex_rowSuperstandard_singletonSecondRow_one, hrd, hcm, hcd, pow_one, pow_one,
    ← add_mul, ← map_add]

/-- **Univariate fake degree on the hook shape $(2, 1)$**: `fakeDegreeEval q μ = q ^ 2 + q` over
every commutative semiring `R`. -/
@[simp, grind =]
theorem fakeDegreeEval_singletonSecondRow_one {R : Type*} [CommSemiring R] (q : R) :
    fakeDegreeEval q (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) =
      q ^ 2 + q := by
  rw [← eval_one_bivariateFakeDegree, bivariateFakeDegree_singletonSecondRow_one]; simp

end HookTwoOne

end YoungDiagram

namespace Nat.Partition

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The **bivariate fake degree polynomial** $f^\lambda(q, t) \in R[t]$ of `lam : n.Partition`. -/
noncomputable def bivariateFakeDegree (q : R) {n : ℕ} (lam : n.Partition) : Polynomial R :=
  YoungDiagram.bivariateFakeDegree q (YoungDiagram.ofPartition lam)

/-- Explicit unfolding of `Nat.Partition.bivariateFakeDegree`. -/
theorem bivariateFakeDegree_def (q : R) {n : ℕ} (lam : n.Partition) :
    bivariateFakeDegree q lam =
      YoungDiagram.bivariateFakeDegree q (YoungDiagram.ofPartition lam) := by rfl

/-- The **univariate fake degree** $f^\lambda(q) \in R$ of `lam : n.Partition`. -/
noncomputable def fakeDegreeEval (q : R) {n : ℕ} (lam : n.Partition) : R :=
  YoungDiagram.fakeDegreeEval q (YoungDiagram.ofPartition lam)

/-- Explicit unfolding of `Nat.Partition.fakeDegreeEval`. -/
theorem fakeDegreeEval_def (q : R) {n : ℕ} (lam : n.Partition) :
    fakeDegreeEval q lam = YoungDiagram.fakeDegreeEval q (YoungDiagram.ofPartition lam) := by rfl

@[simp, grind =]
theorem eval_one_bivariateFakeDegree (q : R) {n : ℕ} (lam : n.Partition) :
    (bivariateFakeDegree q lam).eval 1 = fakeDegreeEval q lam := by
  rw [bivariateFakeDegree_def, fakeDegreeEval_def, YoungDiagram.eval_one_bivariateFakeDegree]

@[simp, grind =]
theorem fakeDegreeEval_one {n : ℕ} (lam : n.Partition) :
    fakeDegreeEval (1 : R) lam = (TauCeti.standardCount (YoungDiagram.ofPartition lam) : R) := by
  rw [fakeDegreeEval_def, YoungDiagram.fakeDegreeEval_one]

/-- Evaluating `Nat.Partition.bivariateFakeDegree` at `q = 1` and `X = 1` counts standard Young
tableaux of shape `lam`. -/
theorem eval_one_bivariateFakeDegree_one {n : ℕ} (lam : n.Partition) :
    (bivariateFakeDegree (1 : R) lam).eval 1 =
      (TauCeti.standardCount (YoungDiagram.ofPartition lam) : R) := by
  rw [eval_one_bivariateFakeDegree, fakeDegreeEval_one]

@[simp, grind =]
theorem map_bivariateFakeDegree (f : R →+* S) (q : R) {n : ℕ} (lam : n.Partition) :
    Polynomial.map f (bivariateFakeDegree q lam) = bivariateFakeDegree (f q) lam := by
  rw [bivariateFakeDegree_def, bivariateFakeDegree_def, YoungDiagram.map_bivariateFakeDegree]

theorem map_fakeDegreeEval (f : R →+* S) (q : R) {n : ℕ} (lam : n.Partition) :
    f (fakeDegreeEval q lam) = fakeDegreeEval (f q) lam := by
  rw [fakeDegreeEval_def, fakeDegreeEval_def, YoungDiagram.map_fakeDegreeEval]

@[simp, grind =]
theorem bivariateFakeDegree_indiscrete (q : R) (n : ℕ) :
    bivariateFakeDegree q (Nat.Partition.indiscrete n) = 1 :=
  YoungDiagram.bivariateFakeDegree_of_colLen_le_one q
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)

@[simp, grind =]
theorem fakeDegreeEval_indiscrete (q : R) (n : ℕ) :
    fakeDegreeEval q (Nat.Partition.indiscrete n) = 1 :=
  YoungDiagram.fakeDegreeEval_of_colLen_le_one q
    (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **Stanley's Principal Specialization Theorem for partitions (denominator-cleared form)**: for
any commutative ring `R`, `q : R`, and `lam : n.Partition`,
$(t; q)_{n+1} \sum_{m \ge 0} t^m s_\lambda(1, q, \dots, q^m) = f^\lambda(q, t)$ in `PowerSeries R`.
-/
theorem qPochhammer_mul_principalSchurSeries_eq_bivariateFakeDegree (q : R) {n : ℕ}
    (lam : n.Partition) :
    QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (n + 1) *
        PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ))
          (TauCeti.schurPoly (Fin (m + 1)) R lam)) =
      ((bivariateFakeDegree q lam : Polynomial R) : PowerSeries R) := by
  have h := YoungDiagram.qPochhammer_mul_principalSchurSeries_eq_bivariateFakeDegree (R := R) q
    (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition lam] at h
  simpa only [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    bivariateFakeDegree_def] using h

/-- **Stanley's Principal Specialization Theorem for partitions (unit-inverse form)**: for any
commutative ring `R`, `q : R`, and `lam : n.Partition`,
$f^\lambda(q, t) \cdot (t; q)_{n+1}^{-1} = \sum_{m \ge 0} t^m s_\lambda(1, q, \dots, q^m)$ in
`PowerSeries R`. -/
theorem bivariateFakeDegree_mul_invOfUnit_qPochhammer (q : R) {n : ℕ} (lam : n.Partition) :
    ((bivariateFakeDegree q lam : Polynomial R) : PowerSeries R) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.C q) (n + 1)) 1 =
      PowerSeries.mk (fun m ↦ MvPolynomial.eval (fun i : Fin (m + 1) ↦ q ^ (i : ℕ))
        (TauCeti.schurPoly (Fin (m + 1)) R lam)) := by
  have h := YoungDiagram.bivariateFakeDegree_mul_invOfUnit_qPochhammer (R := R) q
    (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition lam] at h
  simpa only [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    bivariateFakeDegree_def] using h

end CommRing

end Nat.Partition
