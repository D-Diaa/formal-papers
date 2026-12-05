module

public import PaperLib.NumericalAnalysis.NeuralNetwork.RationalActivation

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Univariate Polynomial Representation and Degree Bounds for Rational Networks

Common-denominator polynomial representations, exponential sparse and dense degree bounds, and
separating depth and pole-locus witnesses for `NeuralNetwork.RationalANNChain` and
`NeuralNetwork.RationalANN` under standard Lean axioms:

1. **Degree bounds**: `RationalANNChain.degreeBound` and `RationalANN.degreeBound`, bounded
   exponentially in activation, sparse nonzero, affine, and total dense parameter counts
   (`degreeBound_le_two_mul_pow_actParamCount`, `degreeBound_le_two_mul_pow_nonzeroParamCount`,
   `degreeBound_le_two_mul_pow_affineParamCount`, `degreeBound_le_two_mul_pow_paramCount`).
2. **Common-denominator polynomial representation**: `homogPoly`, `polyRepLayer`, `polyRepChain`,
   `numPoly1D`, `denPoly1D`, exact scalar quotient representation `realizeScalar_eq_div`,
   denominator non-vanishing `denPoly1D_ne_zero_of_wellDefinedOn`, and sharp degree bounds
   `natDegree_numPoly1D_le` and `natDegree_denPoly1D_le`.
3. **Separating witnesses**: `witnessRationalANN`,
   `exists_nontrivial_rationalANN_wellDefinedOn_univ`,
   `not_exists_hiddenLength_zero_eq_recipSq_Icc`, `exists_hiddenLength_one_eq_recipSq`, and
   `exists_not_realizeScalar_eq_div_at_pole`.
-/

public section

open scoped BigOperators

namespace NeuralNetwork

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma eval_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

/-! ### Univariate Polynomial Representation and Degree Bounds -/
section UnivariatePolynomialRepresentation

namespace RationalANNChain

/-- Degree bound `1` if `c.hiddenLength = 0`, and
`∏ l ∈ Finset.Ico 1 c.length, (max 1 c.maxActDeg * c.dimAt l)` otherwise. -/
def degreeBound {m n : ℕ} (c : RationalANNChain m n) : ℕ :=
  if c.hiddenLength = 0 then 1 else ∏ l ∈ Finset.Ico 1 c.length, (max 1 c.maxActDeg * c.dimAt l)

lemma degreeBound_eq_prod {m n : ℕ} (c : RationalANNChain m n) :
    c.degreeBound = ∏ l ∈ Finset.Ico 1 c.length, (max 1 c.maxActDeg * c.dimAt l) := by
  rw [degreeBound]; split_ifs with hh
  · have : c.length = 1 := by have := c.one_le_length; rw [hiddenLength_def] at hh; omega
    simp [this]
  · rfl

@[simp, grind =] lemma degreeBound_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).degreeBound = 1 := by simp [degreeBound]

/-- Homogenization `∑_{l=0}^d c_l A^l D^{d - l}` of a polynomial `P` of degree `≤ d` with
respect to `(A, D)`. -/
noncomputable def homogPoly (P : Polynomial ℝ) (d : ℕ) (A D : Polynomial ℝ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (d + 1), Polynomial.C (P.coeff l) * A ^ l * D ^ (d - l)

@[simp] lemma homogPoly_zero (d : ℕ) (A D : Polynomial ℝ) : homogPoly 0 d A D = 0 := by
  simp [homogPoly]

private lemma eval_homogPoly {P : Polynomial ℝ} {d : ℕ} (hd : P.natDegree ≤ d)
    (A D : Polynomial ℝ) {t : ℝ} (hD : D.eval t ≠ 0) :
    (homogPoly P d A D).eval t = (D.eval t) ^ d * P.eval (A.eval t / D.eval t) := by
  rw [homogPoly, eval_finset_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  have hpow : (D.eval t) ^ d = (D.eval t) ^ l * (D.eval t) ^ (d - l) := by
    rw [← pow_add, Nat.add_sub_of_le hld]
  have hcancel : (D.eval t) ^ l * ((A.eval t) ^ l / (D.eval t) ^ l) = (A.eval t) ^ l :=
    mul_div_cancel₀ _ (pow_ne_zero l hD)
  rw [hpow]
  calc P.coeff l * (A.eval t) ^ l * (D.eval t) ^ (d - l)
      = P.coeff l * ((D.eval t) ^ l * ((A.eval t) ^ l / (D.eval t) ^ l)) *
          (D.eval t) ^ (d - l) := by rw [hcancel]
    _ = (D.eval t) ^ l * (D.eval t) ^ (d - l) *
          (P.coeff l * ((A.eval t) ^ l / (D.eval t) ^ l)) := by ring

private lemma natDegree_homogPoly_le (P : Polynomial ℝ) (d : ℕ) (A D : Polynomial ℝ)
    {M : ℕ} (hA : A.natDegree ≤ M) (hD : D.natDegree ≤ M) :
    (homogPoly P d A D).natDegree ≤ d * M := by
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (d + 1)) _ fun l hl ↦ ?_
  have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff l) * A ^ l)
    (q := D ^ (d - l))
  have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff l)) (q := A ^ l)
  have h3 := Polynomial.natDegree_pow_le (p := A) (n := l)
  have h4 := Polynomial.natDegree_pow_le (p := D) (n := d - l)
  rw [Polynomial.natDegree_C, zero_add] at h2
  calc (Polynomial.C (P.coeff l) * A ^ l * D ^ (d - l)).natDegree
      ≤ l * M + (d - l) * M := by
        have := Nat.add_le_add (Nat.mul_le_mul_left l hA) (Nat.mul_le_mul_left (d - l) hD); omega
    _ = d * M := by rw [← Nat.add_mul, Nat.add_sub_of_le hld]

private lemma natDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (N : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ N) : (∏ i ∈ s, f i).natDegree ≤ ∑ _i ∈ s, N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Single-layer common-denominator polynomial update for a `RationalLayer`. -/
noncomputable def polyRepLayer (d : ℕ) {m k : ℕ} (head : RationalLayer m k)
    (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ) : (Fin k → Polynomial ℝ) × Polynomial ℝ :=
  let preNum : Fin k → Polynomial ℝ := fun i ↦
    (∑ j : Fin m, Polynomial.C (head.affine.weight i j) * N j) +
      Polynomial.C (head.affine.bias i) * D
  let actNum : Fin k → Polynomial ℝ := fun i ↦ homogPoly (head.act i).numPoly d (preNum i) D
  let actDen : Fin k → Polynomial ℝ := fun i ↦ homogPoly (head.act i).denPoly d (preNum i) D
  (fun i ↦ actNum i * ∏ j ∈ Finset.univ.erase i, actDen j, ∏ i : Fin k, actDen i)

private lemma natDegree_sum_C_mul_add_le {m : ℕ} (w : Fin m → ℝ) (b : ℝ)
    (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ) {M : ℕ}
    (hN : ∀ j, (N j).natDegree ≤ M) (hD : D.natDegree ≤ M) :
    ((∑ j : Fin m, Polynomial.C (w j) * N j) + Polynomial.C b * D).natDegree ≤ M := by
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · refine Polynomial.natDegree_sum_le_of_forall_le
      (Finset.univ : Finset (Fin m)) (fun j : Fin m ↦ Polynomial.C (w j) * N j) fun j _ ↦ ?_
    have hm := Polynomial.natDegree_mul_le (p := Polynomial.C (w j)) (q := N j)
    rw [Polynomial.natDegree_C, zero_add] at hm; exact le_trans hm (hN j)
  · have hm := Polynomial.natDegree_mul_le (p := Polynomial.C b) (q := D)
    rw [Polynomial.natDegree_C, zero_add] at hm; exact le_trans hm hD

private lemma polyRepLayer_deg_le {d m k : ℕ} (head : RationalLayer m k)
    (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ) {M : ℕ}
    (hN : ∀ j, (N j).natDegree ≤ M) (hD : D.natDegree ≤ M) :
    (∀ i, ((polyRepLayer d head N D).1 i).natDegree ≤ d * k * M) ∧
      (polyRepLayer d head N D).2.natDegree ≤ d * k * M := by
  dsimp only [polyRepLayer]
  set preNum : Fin k → Polynomial ℝ := fun i ↦
    (∑ j : Fin m, Polynomial.C (head.affine.weight i j) * N j) +
      Polynomial.C (head.affine.bias i) * D
  have hpre : ∀ i : Fin k, (preNum i).natDegree ≤ M :=
    fun i ↦ natDegree_sum_C_mul_add_le (head.affine.weight i) (head.affine.bias i) N D hN hD
  have hnum : ∀ i : Fin k, (homogPoly (head.act i).numPoly d (preNum i) D).natDegree ≤ d * M :=
    fun i ↦ natDegree_homogPoly_le _ d _ D (hpre i) hD
  have hden : ∀ i : Fin k, (homogPoly (head.act i).denPoly d (preNum i) D).natDegree ≤ d * M :=
    fun i ↦ natDegree_homogPoly_le _ d _ D (hpre i) hD
  have htot : ∑ _j : Fin k, d * M = d * k * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  constructor
  · intro i
    have hmul := Polynomial.natDegree_mul_le
      (p := homogPoly (head.act i).numPoly d (preNum i) D)
      (q := ∏ j ∈ Finset.univ.erase i, homogPoly (head.act j).denPoly d (preNum j) D)
    have hprod := natDegree_prod_le (Finset.univ.erase i)
      (fun j ↦ homogPoly (head.act j).denPoly d (preNum j) D) (d * M) fun j _ ↦ hden j
    have hsum := (Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun _ ↦ d * M)
      (Finset.mem_univ i)).trans htot
    exact le_trans hmul (le_trans (Nat.add_le_add (hnum i) hprod) hsum.le)
  · have hprod := natDegree_prod_le (Finset.univ : Finset (Fin k))
      (fun i ↦ homogPoly (head.act i).denPoly d (preNum i) D) (d * M) fun i _ ↦ hden i
    rwa [htot] at hprod

private lemma polyRepLayer_eval {d m k : ℕ} (head : RationalLayer m k)
    (hd : head.maxActDeg ≤ d) (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ)
    {t : ℝ} (hD : D.eval t ≠ 0) {x : Fin m → ℝ}
    (hx : ∀ j, x j = (N j).eval t / D.eval t) (hhead : head.WellDefinedAt x) :
    (polyRepLayer d head N D).2.eval t ≠ 0 ∧
      ∀ i, head.eval x i = ((polyRepLayer d head N D).1 i).eval t /
        (polyRepLayer d head N D).2.eval t := by
  dsimp only [polyRepLayer]
  set preNum : Fin k → Polynomial ℝ := fun i ↦
    (∑ j : Fin m, Polynomial.C (head.affine.weight i j) * N j) +
      Polynomial.C (head.affine.bias i) * D
  have hpre_eval : ∀ i : Fin k, (preNum i).eval t / D.eval t = head.affine.eval x i := by
    intro i; simp only [preNum, Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin m, head.affine.weight i j * (N j).eval t =
        (∑ j : Fin m, head.affine.weight i j * x j) * D.eval t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]; field_simp [hD]
    rw [hsum]; field_simp [hD]
  have hactNum_eval : ∀ i : Fin k, (homogPoly (head.act i).numPoly d (preNum i) D).eval t =
      (D.eval t) ^ d * (head.act i).numPoly.eval (head.affine.eval x i) := fun i ↦ by
    rw [eval_homogPoly (le_trans (head.act i).natDegree_numPoly_le_degreeBound
      (le_trans (head.degreeBound_act_le_maxActDeg i) hd)) _ D hD, hpre_eval i]
  have hactDen_eval : ∀ i : Fin k, (homogPoly (head.act i).denPoly d (preNum i) D).eval t =
      (D.eval t) ^ d * (head.act i).denPoly.eval (head.affine.eval x i) := fun i ↦ by
    rw [eval_homogPoly (le_trans (head.act i).natDegree_denPoly_le_degreeBound
      (le_trans (head.degreeBound_act_le_maxActDeg i) hd)) _ D hD, hpre_eval i]
  have hactDen_ne : ∀ i : Fin k,
      (homogPoly (head.act i).denPoly d (preNum i) D).eval t ≠ 0 := fun i ↦ by
    rw [hactDen_eval i]
    exact mul_ne_zero (pow_ne_zero d hD) ((head.wellDefinedAt_def x).mp hhead i)
  refine ⟨by rw [eval_finset_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hactDen_ne i,
    fun i ↦ ?_⟩
  change head.eval x i = (homogPoly (head.act i).numPoly d (preNum i) D *
      ∏ j ∈ Finset.univ.erase i, homogPoly (head.act j).denPoly d (preNum j) D).eval t /
      (∏ j : Fin k, homogPoly (head.act j).denPoly d (preNum j) D).eval t
  rw [Polynomial.eval_mul, eval_finset_prod, eval_finset_prod,
    ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ (homogPoly (head.act j).denPoly d (preNum j) D).eval t) (Finset.mem_univ i),
    hactNum_eval i, hactDen_eval i, RationalLayer.eval_def, RationalActivation.eval_def]
  have hpow_ne : (D.eval t) ^ d ≠ 0 := pow_ne_zero d hD
  have hrem_ne : (∏ j ∈ Finset.univ.erase i,
      (homogPoly (head.act j).denPoly d (preNum j) D).eval t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hactDen_ne j
  have hi_ne : (head.act i).denPoly.eval (head.affine.eval x i) ≠ 0 :=
    (head.wellDefinedAt_def x).mp hhead i
  field_simp [hpow_ne, hrem_ne, hi_ne]

/-- Recursive common-denominator polynomial representation along a `RationalANNChain`. -/
noncomputable def polyRepChain (d : ℕ) :
    {m n : ℕ} → RationalANNChain m n → (Fin m → Polynomial ℝ) → Polynomial ℝ →
      (Fin n → Polynomial ℝ) × Polynomial ℝ
  | _, n, single L, N, D =>
    (fun i : Fin n ↦ (∑ j, Polynomial.C (L.weight i j) * N j) + Polynomial.C (L.bias i) * D, D)
  | _, _, cons head tail, N, D =>
    let step := polyRepLayer d head N D; polyRepChain d tail step.1 step.2

@[simp] lemma polyRepChain_single {m n : ℕ} (d : ℕ) (L : AffineLayer m n)
    (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ) :
    polyRepChain d (single L) N D =
      (fun i : Fin n ↦ (∑ j, Polynomial.C (L.weight i j) * N j) + Polynomial.C (L.bias i) * D, D) :=
  by rfl

@[simp] lemma polyRepChain_cons {m k n : ℕ} (d : ℕ) (head : RationalLayer m k)
    (tail : RationalANNChain k n) (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ) :
    polyRepChain d (cons head tail) N D =
      let step := polyRepLayer d head N D; polyRepChain d tail step.1 step.2 := by rfl

private lemma prod_Ico_cons {m k n : ℕ} (head : RationalLayer m k)
    (tail : RationalANNChain k n) (D : ℕ) :
    (∏ l ∈ Finset.Ico 1 (cons head tail).length, (D * (cons head tail).dimAt l)) =
      (D * k) * ∏ l ∈ Finset.Ico 1 tail.length, (D * tail.dimAt l) := by
  have := tail.one_le_length
  rw [length_cons, Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < tail.length + 1),
    dimAt_cons_succ, dimAt_zero]; congr 1
  change (∏ l ∈ Finset.Ico (1 + 1) (tail.length + 1), D * (cons head tail).dimAt l) = _
  rw [← Finset.prod_Ico_add' (fun l ↦ D * (cons head tail).dimAt l) 1 tail.length 1]; simp

private lemma polyRepChain_deg_le (d : ℕ) :
    ∀ {m n : ℕ} (c : RationalANNChain m n) (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ)
      {M : ℕ}, (∀ j, (N j).natDegree ≤ M) → D.natDegree ≤ M →
      (∀ i, ((polyRepChain d c N D).1 i).natDegree ≤
          M * ∏ l ∈ Finset.Ico 1 c.length, (d * c.dimAt l)) ∧
        (polyRepChain d c N D).2.natDegree ≤ M * ∏ l ∈ Finset.Ico 1 c.length, (d * c.dimAt l)
  | _, _, single L, N, D, _, hN, hD => by
    simp only [polyRepChain, length_single, Finset.Ico_self, Finset.prod_empty, mul_one]
    exact ⟨fun i ↦ natDegree_sum_C_mul_add_le (L.weight i) (L.bias i) N D hN hD, hD⟩
  | _, _, cons (k := k) head tail, N, D, M, hN, hD => by
    obtain ⟨h1, h2⟩ := polyRepLayer_deg_le (d := d) head N D hN hD
    obtain ⟨ih1, ih2⟩ := polyRepChain_deg_le d tail _ _ h1 h2
    simp only [polyRepChain]; rw [prod_Ico_cons head tail d, ← mul_assoc, mul_comm M (d * k)]
    exact ⟨ih1, ih2⟩

private lemma polyRepChain_eval (d : ℕ) :
    ∀ {m n : ℕ} (c : RationalANNChain m n), c.maxActDeg ≤ d →
      ∀ (N : Fin m → Polynomial ℝ) (D : Polynomial ℝ) {t : ℝ}, D.eval t ≠ 0 →
        ∀ {x : Fin m → ℝ}, (∀ j, x j = (N j).eval t / D.eval t) → c.WellDefinedAt x →
        (polyRepChain d c N D).2.eval t ≠ 0 ∧
          ∀ i, c.realize x i = ((polyRepChain d c N D).1 i).eval t /
            (polyRepChain d c N D).2.eval t
  | _, _, single L, _, N, D, t, hD, x, hx, _ => by
    simp only [polyRepChain, realize_single]; refine ⟨hD, fun i ↦ ?_⟩
    rw [Polynomial.eval_add, eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct]
    have hsum : ∑ j, L.weight i j * (N j).eval t = (∑ j, L.weight i j * x j) * D.eval t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]; field_simp [hD]
    rw [hsum]; field_simp [hD]
  | _, _, cons head tail, hc, N, D, t, hD, x, hx, hwell => by
    rw [maxActDeg_cons] at hc; rw [wellDefinedAt_cons] at hwell
    obtain ⟨hD', hh⟩ := polyRepLayer_eval head (le_trans (le_max_left _ _) hc) N D hD hx hwell.1
    simp only [polyRepChain, realize_cons]
    exact polyRepChain_eval d tail (le_trans (le_max_right _ _) hc) _ _ hD' hh hwell.2

/-- Numerator polynomial `numPoly1D c : ℝ[X]` of a univariate chain `c : RationalANNChain 1 1`. -/
noncomputable def numPoly1D (c : RationalANNChain 1 1) : Polynomial ℝ :=
  (polyRepChain (max 1 c.maxActDeg) c (fun _ ↦ Polynomial.X) 1).1 0

/-- Denominator polynomial `denPoly1D c : ℝ[X]` of a univariate chain
`c : RationalANNChain 1 1`. -/
noncomputable def denPoly1D (c : RationalANNChain 1 1) : Polynomial ℝ :=
  (polyRepChain (max 1 c.maxActDeg) c (fun _ ↦ Polynomial.X) 1).2

/-- At any input `x : ℝ` where `c.WellDefinedAt (fun _ ↦ x)`, `c.realize (fun _ ↦ x) 0` equals
`(numPoly1D c).eval x / (denPoly1D c).eval x`. -/
theorem realizeScalar_eq_div (c : RationalANNChain 1 1) {x : ℝ}
    (hx : c.WellDefinedAt (fun _ ↦ x)) :
    c.realize (fun _ ↦ x) 0 = (numPoly1D c).eval x / (denPoly1D c).eval x :=
  (polyRepChain_eval (max 1 c.maxActDeg) c (le_max_right _ _)
    (fun _ ↦ Polynomial.X) 1 (by simp) (x := fun _ ↦ x) (fun _ ↦ by simp) hx).2 0

/-- If `c` is well-defined on a nonempty set `s ⊆ ℝ`, then `(denPoly1D c).eval t ≠ 0` for all
`t ∈ s`, and in particular `denPoly1D c ≠ 0`. -/
theorem denPoly1D_ne_zero_of_wellDefinedOn (c : RationalANNChain 1 1) {s : Set ℝ}
    (hs : s.Nonempty) (hw : c.WellDefinedOn {x : Fin 1 → ℝ | x 0 ∈ s}) :
    (∀ t ∈ s, (denPoly1D c).eval t ≠ 0) ∧ denPoly1D c ≠ 0 := by
  have hpt : ∀ t ∈ s, (denPoly1D c).eval t ≠ 0 := fun t ht ↦
    (polyRepChain_eval (max 1 c.maxActDeg) c (le_max_right _ _) (fun _ ↦ Polynomial.X) 1
      (by simp) (x := fun _ ↦ t) (fun _ ↦ by simp) ((c.wellDefinedOn_def _).mp hw _ ht)).1
  refine ⟨hpt, fun hz ↦ ?_⟩; obtain ⟨t, ht⟩ := hs; have := hpt t ht; simp [hz] at this

/-- The degree of `numPoly1D c` is at most `c.degreeBound`. -/
theorem natDegree_numPoly1D_le (c : RationalANNChain 1 1) :
    (numPoly1D c).natDegree ≤ c.degreeBound := by
  have h := (polyRepChain_deg_le (max 1 c.maxActDeg) c (fun _ ↦ Polynomial.X) 1
    (M := 1) (fun _ ↦ by simp) (by simp)).1 0
  rwa [one_mul, ← degreeBound_eq_prod] at h

/-- The degree of `denPoly1D c` is at most `c.degreeBound`. -/
theorem natDegree_denPoly1D_le (c : RationalANNChain 1 1) :
    (denPoly1D c).natDegree ≤ c.degreeBound := by
  have h := (polyRepChain_deg_le (max 1 c.maxActDeg) c (fun _ ↦ Polynomial.X) 1
    (M := 1) (fun _ ↦ by simp) (by simp)).2
  rwa [one_mul, ← degreeBound_eq_prod] at h

private lemma mul_le_two_mul_pow {d w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) :
    d * w ≤ (2 * d) ^ w := by
  have hdw : d ≤ d ^ w := le_trans (by simp) (Nat.pow_le_pow_right hd hw)
  calc d * w ≤ d ^ w * 2 ^ w := Nat.mul_le_mul hdw (Nat.lt_pow_self (by decide : 1 < 2)).le
    _ = (2 * d) ^ w := by rw [← mul_pow, mul_comm]

private lemma sum_dimAt_Ico_le_affineParamCount :
    ∀ {m n : ℕ} (c : RationalANNChain m n),
      ∑ l ∈ Finset.Ico 1 c.length, c.dimAt l ≤ c.affineParamCount
  | _, _, single _ => by simp
  | m, _, cons (k := k) head tail => by
    have ih := sum_dimAt_Ico_le_affineParamCount tail; have := tail.one_le_length
    rw [length_cons, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < tail.length + 1),
      dimAt_cons_succ, dimAt_zero, affineParamCount_cons, RationalLayer.affineParamCount_eq]
    have hshift : ∑ l ∈ Finset.Ico 2 (tail.length + 1), (cons head tail).dimAt l =
        ∑ l ∈ Finset.Ico 1 tail.length, tail.dimAt l := by
      change (∑ l ∈ Finset.Ico (1 + 1) (tail.length + 1), (cons head tail).dimAt l) = _
      rw [← Finset.sum_Ico_add' (fun l ↦ (cons head tail).dimAt l) 1 tail.length 1]; simp
    have hk : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
    rw [hshift]; omega

private lemma sum_dimAt_Ico_le_actParamCount :
    ∀ {m n : ℕ} (c : RationalANNChain m n),
      ∑ l ∈ Finset.Ico 1 c.length, c.dimAt l ≤ c.actParamCount
  | _, _, single _ => by simp
  | _, _, cons (k := k) head tail => by
    have ih := sum_dimAt_Ico_le_actParamCount tail; have := tail.one_le_length
    rw [length_cons, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < tail.length + 1),
      dimAt_cons_succ, dimAt_zero, actParamCount_cons]
    have hshift : ∑ l ∈ Finset.Ico 2 (tail.length + 1), (cons head tail).dimAt l =
        ∑ l ∈ Finset.Ico 1 tail.length, tail.dimAt l := by
      change (∑ l ∈ Finset.Ico (1 + 1) (tail.length + 1), (cons head tail).dimAt l) = _
      rw [← Finset.sum_Ico_add' (fun l ↦ (cons head tail).dimAt l) 1 tail.length 1]; simp
    have h2 : 2 * k ≤ head.actParamCount := head.two_mul_le_actParamCount
    rw [hshift]; omega

/-- Unconditional sparse degree bound `c.degreeBound ≤ (2 * max 1 c.maxActDeg) ^ c.actParamCount`.
-/
theorem degreeBound_le_two_mul_pow_actParamCount {m n : ℕ} (c : RationalANNChain m n) :
    c.degreeBound ≤ (2 * max 1 c.maxActDeg) ^ c.actParamCount := by
  set d := max 1 c.maxActDeg; have hd : 1 ≤ d := le_max_left 1 c.maxActDeg
  have hpos : 0 < 2 * d := by omega
  rw [degreeBound]; split_ifs with hh
  · exact Nat.one_le_pow _ _ hpos
  · by_cases hzero : ∃ l ∈ Finset.Ico 1 c.length, c.dimAt l = 0
    · obtain ⟨l, hl, hdl⟩ := hzero; rw [Finset.prod_eq_zero hl (by simp [hdl])]; exact Nat.zero_le _
    · push Not at hzero
      have hprod : ∏ l ∈ Finset.Ico 1 c.length, d * c.dimAt l ≤
          ∏ l ∈ Finset.Ico 1 c.length, (2 * d) ^ c.dimAt l :=
        Finset.prod_le_prod fun l hl ↦
          mul_le_two_mul_pow hd (Nat.pos_of_ne_zero (hzero l hl))
      rw [Finset.prod_pow_eq_pow_sum] at hprod
      exact le_trans hprod (Nat.pow_le_pow_right hpos (sum_dimAt_Ico_le_actParamCount c))

/-- Sparse nonzero-parameter exponential bound on `c.degreeBound`. -/
theorem degreeBound_le_two_mul_pow_nonzeroParamCount {m n : ℕ} (c : RationalANNChain m n) :
    c.degreeBound ≤ (2 * max 1 c.maxActDeg) ^ c.nonzeroParamCount :=
  le_trans c.degreeBound_le_two_mul_pow_actParamCount
    (Nat.pow_le_pow_right (by omega) (by rw [nonzeroParamCount_def]; omega))

/-- Affine-parameter exponential bound on `c.degreeBound` for `c.HasPosDims` and
`1 ≤ c.hiddenLength`. -/
theorem degreeBound_le_two_mul_pow_paramCount {m n : ℕ} {c : RationalANNChain m n}
    (hc : c.HasPosDims) (hh : 1 ≤ c.hiddenLength) :
    c.degreeBound ≤ (2 * max 1 c.maxActDeg) ^ c.affineParamCount ∧
      (2 * max 1 c.maxActDeg) ^ c.affineParamCount ≤ (2 * max 1 c.maxActDeg) ^ c.paramCount := by
  rw [degreeBound]; split_ifs with h0
  · omega
  · set d := max 1 c.maxActDeg; have hd : 1 ≤ d := le_max_left 1 c.maxActDeg
    have hprod : ∏ l ∈ Finset.Ico 1 c.length, d * c.dimAt l ≤
        ∏ l ∈ Finset.Ico 1 c.length, (2 * d) ^ c.dimAt l :=
      Finset.prod_le_prod fun l hl ↦
        mul_le_two_mul_pow hd ((c.hasPosDims_iff.mp hc) l (Finset.mem_Ico.mp hl).2.le)
    rw [Finset.prod_pow_eq_pow_sum] at hprod
    have hpos : 0 < 2 * d := by omega
    exact ⟨le_trans hprod (Nat.pow_le_pow_right hpos (sum_dimAt_Ico_le_affineParamCount c)),
      Nat.pow_le_pow_right hpos (by simp [paramCount_def])⟩

end RationalANNChain

namespace RationalANN

/-- Degree bound of a bundled `RationalANN`. -/
def degreeBound (Φ : RationalANN) : ℕ := Φ.chain.degreeBound

lemma degreeBound_def (Φ : RationalANN) : Φ.degreeBound = Φ.chain.degreeBound := by rfl

@[simp, grind =] lemma degreeBound_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).degreeBound = c.degreeBound := by rfl

@[simp, grind =] lemma degreeBound_single {m n : ℕ} (L : AffineLayer m n) :
    (RationalANN.single L).degreeBound = 1 := by
  unfold degreeBound; exact RationalANNChain.degreeBound_single L

/-- Numerator polynomial `numPoly1D Φ hin hout : ℝ[X]` of a `1D → 1D` `RationalANN`. -/
noncomputable def numPoly1D (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    Polynomial ℝ := (Φ.chain.cast hin hout).numPoly1D

/-- Denominator polynomial `denPoly1D Φ hin hout : ℝ[X]` of a `1D → 1D` `RationalANN`. -/
noncomputable def denPoly1D (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    Polynomial ℝ := (Φ.chain.cast hin hout).denPoly1D

/-- At any input `x : ℝ` where `Φ.WellDefinedAt (castVec hin (fun _ ↦ x))`,
`Φ.realizeScalar hin hout x` equals
`(Φ.numPoly1D hin hout).eval x / (Φ.denPoly1D hin hout).eval x`. -/
theorem realizeScalar_eq_div (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    {x : ℝ} (hx : Φ.WellDefinedAt (castVec hin (fun _ ↦ x))) :
    Φ.realizeScalar hin hout x =
      (Φ.numPoly1D hin hout).eval x / (Φ.denPoly1D hin hout).eval x := by
  rw [realizeScalar_def, realizeAt_def, realize_def, numPoly1D, denPoly1D]
  have hcast : Φ.realize (castVec hin fun _ ↦ x) =
      castVec hout ((Φ.chain.cast hin hout).realize (fun _ ↦ x)) := by
    rw [RationalANNChain.realize_cast, castVec_castVec, castVec_rfl, realize_def]
  rw [← realize_def, hcast, castVec_castVec, castVec_rfl]
  exact RationalANNChain.realizeScalar_eq_div (Φ.chain.cast hin hout)
    (by rw [RationalANNChain.wellDefinedAt_cast]; simpa [wellDefinedAt_def] using hx)

/-- If `Φ` is well-defined on a nonempty set `s ⊆ ℝ`, then `(Φ.denPoly1D hin hout).eval t ≠ 0`
for all `t ∈ s`, and in particular `Φ.denPoly1D hin hout ≠ 0`. -/
theorem denPoly1D_ne_zero_of_wellDefinedOn (Φ : RationalANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) {s : Set ℝ} (hs : s.Nonempty)
    (hw : Φ.WellDefinedOn {x : Fin Φ.inDim → ℝ | x (Fin.cast hin.symm 0) ∈ s}) :
    (∀ t ∈ s, (Φ.denPoly1D hin hout).eval t ≠ 0) ∧ Φ.denPoly1D hin hout ≠ 0 := by
  refine RationalANNChain.denPoly1D_ne_zero_of_wellDefinedOn (Φ.chain.cast hin hout) hs ?_
  rw [RationalANNChain.wellDefinedOn_def]; intro y hy
  rw [RationalANNChain.wellDefinedAt_cast, ← wellDefinedAt_def]
  exact (Φ.wellDefinedOn_def _).mp hw _ (by simpa [castVec_apply] using hy)

/-- The degree of `Φ.numPoly1D hin hout` is at most `Φ.degreeBound`. -/
theorem natDegree_numPoly1D_le (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    (Φ.numPoly1D hin hout).natDegree ≤ Φ.degreeBound := by
  have h := RationalANNChain.natDegree_numPoly1D_le (Φ.chain.cast hin hout)
  rwa [RationalANNChain.degreeBound, RationalANNChain.hiddenLength_cast,
    RationalANNChain.length_cast, RationalANNChain.maxActDeg_cast,
    Finset.prod_congr rfl (fun l _ ↦ by rw [RationalANNChain.dimAt_cast]),
    ← RationalANNChain.degreeBound, ← degreeBound_def] at h

/-- The degree of `Φ.denPoly1D hin hout` is at most `Φ.degreeBound`. -/
theorem natDegree_denPoly1D_le (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    (Φ.denPoly1D hin hout).natDegree ≤ Φ.degreeBound := by
  have h := RationalANNChain.natDegree_denPoly1D_le (Φ.chain.cast hin hout)
  rwa [RationalANNChain.degreeBound, RationalANNChain.hiddenLength_cast,
    RationalANNChain.length_cast, RationalANNChain.maxActDeg_cast,
    Finset.prod_congr rfl (fun l _ ↦ by rw [RationalANNChain.dimAt_cast]),
    ← RationalANNChain.degreeBound, ← degreeBound_def] at h

/-- Unconditional activation-parameter exponential bound on `Φ.degreeBound`. -/
theorem degreeBound_le_two_mul_pow_actParamCount (Φ : RationalANN) :
    Φ.degreeBound ≤ (2 * max 1 Φ.maxActDeg) ^ Φ.actParamCount := by
  simpa [degreeBound_def, maxActDeg_def, actParamCount_def] using
    Φ.chain.degreeBound_le_two_mul_pow_actParamCount

/-- Unconditional sparse parameter exponential bound on `Φ.degreeBound`. -/
theorem degreeBound_le_two_mul_pow_nonzeroParamCount (Φ : RationalANN) :
    Φ.degreeBound ≤ (2 * max 1 Φ.maxActDeg) ^ Φ.nonzeroParamCount := by
  rw [degreeBound_def, maxActDeg_def, nonzeroParamCount_def, nonzeroAffineParamCount_def,
    actParamCount_def, ← Φ.chain.nonzeroParamCount_def]
  exact Φ.chain.degreeBound_le_two_mul_pow_nonzeroParamCount

/-- Dense affine-parameter exponential bound on `Φ.degreeBound` when `Φ.HasPosDims` and
`1 ≤ Φ.hiddenLength`. -/
theorem degreeBound_le_two_mul_pow_affineParamCount {Φ : RationalANN}
    (hΦ : Φ.HasPosDims) (hh : 1 ≤ Φ.hiddenLength) :
    Φ.degreeBound ≤ (2 * max 1 Φ.maxActDeg) ^ Φ.affineParamCount := by
  rw [degreeBound_def, maxActDeg_def, affineParamCount_def]
  rw [hasPosDims_def] at hΦ; rw [hiddenLength_def, length_def, ← Φ.chain.hiddenLength_def] at hh
  exact (RationalANNChain.degreeBound_le_two_mul_pow_paramCount hΦ hh).1

/-- Parameter-exponent degree bound for a bundled `RationalANN` with `Φ.HasPosDims` and
`1 ≤ Φ.hiddenLength`. -/
theorem degreeBound_le_two_mul_pow_paramCount {Φ : RationalANN}
    (hΦ : Φ.HasPosDims) (hh : 1 ≤ Φ.hiddenLength) :
    Φ.degreeBound ≤ (2 * max 1 Φ.maxActDeg) ^ Φ.affineParamCount ∧
      (2 * max 1 Φ.maxActDeg) ^ Φ.affineParamCount ≤ (2 * max 1 Φ.maxActDeg) ^ Φ.paramCount := by
  rw [degreeBound_def, maxActDeg_def, affineParamCount_def, paramCount_def,
    affineParamCount_def, actParamCount_def, ← Φ.chain.paramCount_def]
  rw [hasPosDims_def] at hΦ; rw [hiddenLength_def, length_def, ← Φ.chain.hiddenLength_def] at hh
  exact RationalANNChain.degreeBound_le_two_mul_pow_paramCount hΦ hh

end RationalANN

end UnivariatePolynomialRepresentation

/-! ### Nontrivial Positive and Negative Witnesses -/
section Witnesses

namespace RationalANN

private noncomputable def witnessChain : RationalANNChain 2 1 :=
  RationalANNChain.cons
    ⟨⟨Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 0, ![0, 1]⟩,
      fun i ↦ if i = (0 : Fin 2) then RationalActivation.recipSq 1
        else RationalActivation.doubleAngle⟩
    (RationalANNChain.cons
      (RationalLayer.shared ⟨Matrix.of fun _ _ ↦ (1 : ℝ), ![0, 0]⟩
        (RationalActivation.recipSq 1))
      (RationalANNChain.single ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩))

/-- Nontrivial depth-3 (`hiddenLength = 2`) rational neural network mapping `ℝ² → ℝ¹` with
dimensions `[2, 2, 2, 1]` and mixed pole-free activations `recipSq 1` and `doubleAngle`. -/
@[expose] noncomputable def witnessRationalANN : RationalANN :=
  ⟨2, 1, RationalANNChain.cons
    ⟨⟨Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 0, ![0, 1]⟩,
      fun i ↦ if i = (0 : Fin 2) then RationalActivation.recipSq 1
        else RationalActivation.doubleAngle⟩
    (RationalANNChain.cons
      (RationalLayer.shared ⟨Matrix.of fun _ _ ↦ (1 : ℝ), ![0, 0]⟩
        (RationalActivation.recipSq 1))
      (RationalANNChain.single ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩))⟩

private lemma witnessRationalANN_eq_mk : witnessRationalANN = ⟨2, 1, witnessChain⟩ := rfl

/-- Positive witness: `witnessRationalANN` has `inDim = 2`, `outDim = 1`, `hiddenLength = 2`,
strictly positive dimensions, is well-defined on all of `ℝ²`, and is non-constant. -/
theorem exists_nontrivial_rationalANN_wellDefinedOn_univ :
    ∃ Φ : RationalANN,
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.hiddenLength = 2 ∧ Φ.HasPosDims ∧
        Φ.WellDefinedOn Set.univ ∧
        ∀ (hin : Φ.inDim = 2),
          Φ.realize (castVec hin fun _ ↦ (0 : ℝ)) ≠
            Φ.realize (castVec hin fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
  have hlen : witnessRationalANN.hiddenLength = 2 := by
    rw [witnessRationalANN_eq_mk, hiddenLength_mk]; simp [witnessChain]
  have hpos : witnessRationalANN.HasPosDims := by
    rw [witnessRationalANN_eq_mk, hasPosDims_mk]; simp [witnessChain]
  have hwd : witnessRationalANN.WellDefinedOn Set.univ := by
    rw [witnessRationalANN_eq_mk, wellDefinedOn_mk, RationalANNChain.wellDefinedOn_def]
    intro x _
    simp only [witnessChain, RationalANNChain.wellDefinedAt_cons,
      RationalANNChain.wellDefinedAt_single, RationalLayer.wellDefinedAt_def,
      RationalLayer.act_shared, RationalLayer.affine_shared]
    refine ⟨fun i ↦ ?_, fun j ↦ (RationalActivation.poleFreeOn_def _ _).mp
        RationalActivation.poleFreeOn_recipSq_one_univ _ (Set.mem_univ _), trivial⟩
    fin_cases i
    · exact (RationalActivation.poleFreeOn_def _ _).mp
        RationalActivation.poleFreeOn_recipSq_one_univ _ (Set.mem_univ _)
    · exact (RationalActivation.poleFreeOn_def _ _).mp
        (RationalActivation.poleFreeOn_doubleAngle Set.univ) _ (Set.mem_univ _)
  refine ⟨witnessRationalANN, rfl, rfl, hlen, hpos, hwd, fun hin' h ↦ ?_⟩
  have h0 : witnessChain.realize (fun _ ↦ (0 : ℝ)) 0 =
      witnessChain.realize (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 0 := by
    have hout : witnessRationalANN.outDim = 1 := rfl
    simpa [realize_def, witnessRationalANN, witnessChain] using
      congrFun h (Fin.cast hout.symm 0)
  simp only [witnessChain, RationalANNChain.realize_cons, RationalANNChain.realize_single,
    RationalLayer.eval_def, RationalLayer.act_shared, RationalLayer.affine_shared,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h0
  norm_num at h0

/-- Negative witness: no depth-1 affine network (`hiddenLength = 0`) can agree with
`x ↦ 1 / (x^2 + 1)` on `Set.Icc (-1) 1`. -/
theorem not_exists_hiddenLength_zero_eq_recipSq_Icc :
    ¬ ∃ (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.hiddenLength = 0 ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, Φ.realizeScalar hin hout x = 1 / (x ^ 2 + 1) := by
  rintro ⟨⟨m, n, c⟩, hin, hout, hh, hEq⟩; cases hin; cases hout
  cases c with
  | cons _ tail =>
    have := tail.one_le_length
    simp only [hiddenLength_mk, RationalANNChain.hiddenLength_def,
      RationalANNChain.length_cons] at hh; omega
  | single L =>
    have hlin : ∀ x : ℝ, (RationalANN.mk 1 1 (.single L)).realizeScalar rfl rfl x =
        L.weight 0 0 * x + L.bias 0 := fun x ↦ by
      simp [realizeScalar_def, realize_def, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hm1 := hEq (-1) (by norm_num)
    have h0 := hEq 0 (by norm_num)
    have hp1 := hEq 1 (by norm_num)
    rw [hlin] at hm1 h0 hp1; norm_num at hm1 h0 hp1; linarith

/-- Sharp depth-separation contrast: a single-hidden-layer (`hiddenLength = 1`) rational network
of hidden width `1` with activation `RationalActivation.recipSq 1` realizes `x ↦ 1 / (x^2 + 1)`
identically on all of `ℝ`. -/
theorem exists_hiddenLength_one_eq_recipSq :
    ∃ (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.hiddenLength = 1 ∧ Φ.WellDefinedOn Set.univ ∧
        ∀ x : ℝ, Φ.realizeScalar hin hout x = 1 / (x ^ 2 + 1) := by
  let L₁ : RationalLayer 1 1 := RationalLayer.shared ⟨1, 0⟩ (RationalActivation.recipSq 1)
  let L₂ : AffineLayer 1 1 := ⟨1, 0⟩
  let Φ : RationalANN := ⟨1, 1, RationalANNChain.cons L₁ (RationalANNChain.single L₂)⟩
  have hlen : Φ.hiddenLength = 1 := by
    rw [hiddenLength_def, length_mk, RationalANNChain.length_cons, RationalANNChain.length_single]
  refine ⟨Φ, rfl, rfl, hlen, ?_, fun x ↦ ?_⟩
  · rw [wellDefinedOn_def]; intro x _
    rw [wellDefinedAt_mk, RationalANNChain.wellDefinedAt_cons,
      RationalANNChain.wellDefinedAt_single, RationalLayer.wellDefinedAt_shared]
    exact ⟨fun _ ↦ (RationalActivation.poleFreeOn_def _ _).mp
      RationalActivation.poleFreeOn_recipSq_one_univ _ (Set.mem_univ _), trivial⟩
  · rw [realizeScalar_def, realizeAt_def, castVec_rfl, castVec_rfl]
    simp [Φ, L₁, L₂, AffineLayer.eval_def]

/-- Pole-locus discrepancy witness: at a pole `x` where `¬ c.WellDefinedAt (fun _ ↦ x)`, totalized
real division in `c.realize (fun _ ↦ x) 0` need not agree with
`(numPoly1D c).eval x / (denPoly1D c).eval x`. -/
theorem exists_not_realizeScalar_eq_div_at_pole :
    ∃ c : RationalANNChain 1 1,
      c.realize (fun _ ↦ 0) 0 ≠ (c.numPoly1D).eval 0 / (c.denPoly1D).eval 0 := by
  let L₁ : RationalLayer 1 1 := RationalLayer.shared ⟨1, 0⟩ (RationalActivation.recipSq 0)
  let L₂ : AffineLayer 1 1 := ⟨1, fun _ ↦ 5⟩
  let c : RationalANNChain 1 1 := RationalANNChain.cons L₁ (RationalANNChain.single L₂)
  refine ⟨c, ?_⟩
  have h1 : c.realize (fun _ ↦ 0) 0 = 5 := by simp [c, L₁, L₂, AffineLayer.eval_def]
  have h2 : (c.denPoly1D).eval 0 = 0 := by
    have hdeg : max 1 c.maxActDeg = 2 := by
      have hL1 : L₁.maxActDeg = 2 := by
        apply le_antisymm
        · rw [L₁.maxActDeg_def, Finset.sup_le_iff]; intro _ _
          simp [L₁, RationalActivation.degreeBound_eq]
        · simpa [L₁, RationalActivation.degreeBound_eq] using L₁.degreeBound_act_le_maxActDeg 0
      simp [c, hL1]
    rw [RationalANNChain.denPoly1D, hdeg]
    dsimp only [c, RationalANNChain.polyRepChain, RationalANNChain.polyRepLayer]
    rw [eval_finset_prod, Finset.univ_unique, Finset.prod_singleton]
    have hdeg_den : ((L₁.act default).denPoly).natDegree ≤ 2 :=
      le_trans (L₁.act default).natDegree_denPoly_le (by simp [L₁])
    rw [RationalANNChain.eval_homogPoly hdeg_den _ 1 (by simp)]
    dsimp only [L₁]
    simp only [RationalLayer.act_shared, Polynomial.eval_one, one_pow, one_mul,
      RationalActivation.eval_denPoly_recipSq]
    norm_num
  rw [h1, h2, div_zero]; norm_num

end RationalANN

end Witnesses

end NeuralNetwork
