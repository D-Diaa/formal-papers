module

public import PaperLib.Computability.Complexity.RatPoly.Encoding
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Fin

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bounded-Degree Dense Rational Multivariate Polynomials and Euclidean Evaluation

This module defines the canonical duplicate-free enumeration `Computability.monomialsOfDegreeLE`
of multi-indices of total degree at most `d`, variable-dimension rational multivariate polynomials
`Computability.RatPolyOfDegreeLE`, their dense binary encoding `Computability.encodeRatPoly`,
polynomial-time construction combinators (`Computability.computableInPolyTime_encodeRatPoly`), and
real Euclidean evaluation (`Computability.evalRatPolyEuclid`).

## Main declarations

- `Computability.monomialsOfDegreeLE`, `Computability.nodup_monomialsOfDegreeLE`,
  `Computability.mem_monomialsOfDegreeLE_iff`, `Computability.length_monomialsOfDegreeLE`.
- `Computability.RatPolyOfDegreeLE`, `Computability.encodeRatPoly`,
  `Computability.encodeRatPoly_injective`, `Computability.computableInPolyTime_dim_ratPoly`.
- `Computability.monomialVarList`, `Computability.varListToMonomial`,
  `Computability.encodeUnaryPow2List`,
  `Computability.computableInPolyTime_encodeRatPoly_of_varList`,
  `Computability.computableInPolyTime_encodeRatPoly`.
- `Computability.evalRatPolyEuclid`, `Computability.evalRatPolyEuclid_injective`.
-/

@[expose] public section

namespace Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-! ### Section 1: Bounded-Degree Dense Rational Multivariate Polynomials (`RatPolyOfDegreeLE`) -/

/-- Canonical duplicate-free enumeration of all multi-indices `s : Fin n →₀ ℕ` of total degree
at most `d`. -/
noncomputable def monomialsOfDegreeLE : (n : ℕ) → ℕ → List (Fin n →₀ ℕ)
  | 0, _ => [0]
  | n + 1, d =>
    (List.range (d + 1)).flatMap fun e₀ ↦
      (monomialsOfDegreeLE n (d - e₀)).map (Finsupp.cons e₀)

/-- Definitional equality for `monomialsOfDegreeLE`. -/
lemma monomialsOfDegreeLE_def (n d : ℕ) : monomialsOfDegreeLE n d =
    match n with
    | 0 => [0]
    | m + 1 =>
      (List.range (d + 1)).flatMap fun e₀ ↦
        (monomialsOfDegreeLE m (d - e₀)).map (Finsupp.cons e₀) := by
  cases n <;> rfl

@[simp, grind =] lemma monomialsOfDegreeLE_zero (d : ℕ) : monomialsOfDegreeLE 0 d = [0] := rfl

/-- Recursive step for `monomialsOfDegreeLE (n + 1) d`. -/
lemma monomialsOfDegreeLE_succ (n d : ℕ) : monomialsOfDegreeLE (n + 1) d =
    (List.range (d + 1)).flatMap fun e₀ ↦
      (monomialsOfDegreeLE n (d - e₀)).map (Finsupp.cons e₀) := rfl

@[simp, grind =] lemma monomialsOfDegreeLE_degree_zero (n : ℕ) : monomialsOfDegreeLE n 0 = [0] := by
  induction n with | zero => rfl | succ _ ih => simp [monomialsOfDegreeLE_succ, ih]

private lemma finsupp_sum_eq_univ_sum {n : ℕ} (s : Fin n →₀ ℕ) :
    (s.sum fun _ e ↦ e) = ∑ i : Fin n, s i :=
  Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)

private lemma finsupp_sum_cons {n : ℕ} (e₀ : ℕ) (t : Fin n →₀ ℕ) :
    ((Finsupp.cons e₀ t).sum fun _ e ↦ e) = e₀ + (t.sum fun _ e ↦ e) := by
  rw [finsupp_sum_eq_univ_sum, finsupp_sum_eq_univ_sum, Fin.sum_univ_succ]; rfl

/-- `monomialsOfDegreeLE n d` contains no duplicate multi-indices. -/
theorem nodup_monomialsOfDegreeLE (n d : ℕ) : (monomialsOfDegreeLE n d).Nodup := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [monomialsOfDegreeLE_succ, List.nodup_flatMap]
    refine ⟨fun e₀ _ ↦ (ih (d - e₀)).map (Finsupp.cons_right_injective e₀),
      List.nodup_range.imp fun {e₁ e₂} hne ↦ List.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_⟩
    rcases List.mem_map.mp hs₁ with ⟨t₁, _, rfl⟩; rcases List.mem_map.mp hs₂ with ⟨t₂, _, heq⟩
    exact hne (by simpa using congrArg (fun u : Fin (n + 1) →₀ ℕ ↦ u 0) heq.symm)

/-- Exact membership characterization of `monomialsOfDegreeLE n d`. -/
@[simp, grind =] theorem mem_monomialsOfDegreeLE_iff {n d : ℕ} (s : Fin n →₀ ℕ) :
    s ∈ monomialsOfDegreeLE n d ↔ (s.sum fun _ e ↦ e) ≤ d := by
  induction n generalizing d with
  | zero => have hs : s = 0 := Subsingleton.elim s 0; subst hs; simp
  | succ n ih =>
    rw [monomialsOfDegreeLE_succ, List.mem_flatMap]; constructor
    · rintro ⟨e₀, he₀, hs⟩; rw [List.mem_range] at he₀
      rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
      have ht_le := (ih t).mp ht; rw [finsupp_sum_cons]; omega
    · intro hs
      have hdecomp : s = Finsupp.cons (s 0) (Finsupp.tail s) := (Finsupp.cons_tail s).symm
      have hsum : s 0 + ((Finsupp.tail s).sum fun _ e ↦ e) ≤ d := by
        rw [← finsupp_sum_cons, ← hdecomp]; exact hs
      exact ⟨s 0, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨Finsupp.tail s, (ih _).mpr (by omega), hdecomp.symm⟩⟩

/-- Every monomial in the support of `p` with `p.totalDegree ≤ d` appears in
`monomialsOfDegreeLE n d`. -/
theorem mem_monomialsOfDegreeLE_of_mem_support {n d : ℕ} {p : MvPolynomial (Fin n) ℚ}
    (hp : p.totalDegree ≤ d) {s : Fin n →₀ ℕ} (hs : s ∈ p.support) : s ∈ monomialsOfDegreeLE n d :=
  (mem_monomialsOfDegreeLE_iff s).mpr ((MvPolynomial.le_totalDegree hs).trans hp)

private lemma length_monomialsOfDegreeLE_succ_succ (n d : ℕ) :
    (monomialsOfDegreeLE (n + 1) (d + 1)).length =
      (monomialsOfDegreeLE n (d + 1)).length + (monomialsOfDegreeLE (n + 1) d).length := by
  rw [monomialsOfDegreeLE_succ, List.range_succ_eq_map, List.flatMap_cons, List.length_append,
    List.length_map, Nat.sub_zero, monomialsOfDegreeLE_succ, List.flatMap_map, List.length_flatMap,
    List.length_flatMap]
  congr 2; refine List.map_congr_left fun r _ ↦ ?_; simp [show d + 1 - (r + 1) = d - r by omega]

/-- Exact cardinality `(monomialsOfDegreeLE n d).length = (n + d).choose d`. -/
theorem length_monomialsOfDegreeLE (n d : ℕ) :
    (monomialsOfDegreeLE n d).length = (n + d).choose d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [length_monomialsOfDegreeLE_succ_succ, ih (d + 1), ihd,
        show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega, Nat.choose_succ_succ (n + 1 + d) d,
        show n + (d + 1) = n + 1 + d by omega]; exact Nat.add_comm _ _

/-- Polynomial upper bound `(monomialsOfDegreeLE n d).length ≤ (n + 1) ^ d`. -/
theorem length_monomialsOfDegreeLE_le (n d : ℕ) :
    (monomialsOfDegreeLE n d).length ≤ (n + 1) ^ d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [length_monomialsOfDegreeLE_succ_succ]; have h1 := ih (d + 1)
      have hpow : (n + 1) ^ (d + 1) ≤ (n + 1) * (n + 1 + 1) ^ d := by
        rw [pow_succ']; exact Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (by omega) d)
      have hsplit : (n + 1) * (n + 1 + 1) ^ d + (n + 1 + 1) ^ d = (n + 1 + 1) ^ (d + 1) := by ring
      omega

/-- For `1 ≤ d`, `n + 1 ≤ (monomialsOfDegreeLE n d).length`. -/
theorem le_length_monomialsOfDegreeLE {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n + 1 ≤ (monomialsOfDegreeLE n d).length := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩; clear hd
  induction k generalizing n with
  | zero => rw [length_monomialsOfDegreeLE]; simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [length_monomialsOfDegreeLE_succ_succ]
      have hm : 1 ≤ (monomialsOfDegreeLE m (k + 2)).length := by
        rw [length_monomialsOfDegreeLE]; exact Nat.choose_pos (by omega)
      have hi := ih (m + 1); omega

/-- Variable-dimension rational multivariate polynomial of total degree at most `d`. -/
abbrev RatPolyOfDegreeLE (d : ℕ) : Type :=
  Σ n : ℕ, {p : MvPolynomial (Fin n) ℚ // p.totalDegree ≤ d}

/-- Canonical dense binary encoding of `P : RatPolyOfDegreeLE d`, storing `P.1`, `d`, and the
`ratTriple`s of all coefficients along `monomialsOfDegreeLE P.1 d`. -/
noncomputable def encodeRatPoly (d : ℕ) (P : RatPolyOfDegreeLE d) : List Bool :=
  encodeBinaryNatList
    (P.1 :: d :: ((monomialsOfDegreeLE P.1 d).map fun s ↦ P.2.1.coeff s).flatMap ratTriple)

/-- Definitional equality for `encodeRatPoly`. -/
lemma encodeRatPoly_def (d : ℕ) (P : RatPolyOfDegreeLE d) : encodeRatPoly d P =
    encodeBinaryNatList
      (P.1 :: d :: ((monomialsOfDegreeLE P.1 d).map fun s ↦ P.2.1.coeff s).flatMap ratTriple) := rfl

/-- Header-body decomposition of `encodeRatPoly d P`. -/
lemma encodeRatPoly_eq_append (d : ℕ) (P : RatPolyOfDegreeLE d) :
    encodeRatPoly d P = encodeBinaryNatList [P.1] ++ encodeBinaryNatList [d] ++
      encodeBinaryRatList ((monomialsOfDegreeLE P.1 d).map fun s ↦ P.2.1.coeff s) := by
  simp [encodeRatPoly_def, encodeBinaryRatList_def, List.append_assoc]

/-- `encodeRatPoly d` is injective for every degree bound `d : ℕ`. -/
theorem encodeRatPoly_injective (d : ℕ) : Function.Injective (encodeRatPoly d) := by
  rintro ⟨n, p, hp⟩ ⟨m, q, hq⟩ h
  have hlist := encodeBinaryNatList_injective h; simp only [List.cons.injEq, true_and] at hlist
  obtain ⟨rfl, hflat⟩ := hlist; have hmap := flatMap_ratTriple_injective hflat
  congr 1; apply Subtype.ext; apply MvPolynomial.ext; intro s
  by_cases hs : (s.sum fun _ e ↦ e) ≤ d
  · have hmem : s ∈ monomialsOfDegreeLE n d := (mem_monomialsOfDegreeLE_iff s).mpr hs
    generalize monomialsOfDegreeLE n d = l at hmap hmem
    induction l with
    | nil => simp at hmem
    | cons a l ih =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases List.mem_cons.mp hmem with rfl | hxl <;> [exact hmap.1; exact ih hmap.2 hxl]
  · have hsp : s ∉ p.support := fun hsp ↦ hs ((MvPolynomial.le_totalDegree hsp).trans hp)
    have hsq : s ∉ q.support := fun hsq ↦ hs ((MvPolynomial.le_totalDegree hsq).trans hq)
    rw [MvPolynomial.notMem_support_iff.mp hsp, MvPolynomial.notMem_support_iff.mp hsq]

/-- The number of monomials `(monomialsOfDegreeLE P.1 d).length` is bounded by the bit-length
`(encodeRatPoly d P).length`. -/
theorem length_monomialsOfDegreeLE_le_length_encodeRatPoly (d : ℕ) (P : RatPolyOfDegreeLE d) :
    (monomialsOfDegreeLE P.1 d).length ≤ (encodeRatPoly d P).length := by
  have hlen := length_le_length_encodeBinaryNatList
    (P.1 :: d :: ((monomialsOfDegreeLE P.1 d).map fun s ↦ P.2.1.coeff s).flatMap ratTriple)
  have hfl : (((monomialsOfDegreeLE P.1 d).map fun s ↦ P.2.1.coeff s).flatMap ratTriple).length =
      (monomialsOfDegreeLE P.1 d).length * 3 := by
    rw [List.length_flatMap, List.map_map]; simp [Function.comp_def, List.map_const']
  rw [← encodeRatPoly_def, List.length_cons, List.length_cons, hfl] at hlen; omega

/-- For `1 ≤ d`, the variable count `P.1` is bounded by `(encodeRatPoly d P).length`. -/
theorem le_length_encodeRatPoly {d : ℕ} (hd : 1 ≤ d) (P : RatPolyOfDegreeLE d) :
    P.1 ≤ (encodeRatPoly d P).length := by
  have := le_length_monomialsOfDegreeLE hd P.1
  have := length_monomialsOfDegreeLE_le_length_encodeRatPoly d P; omega

private lemma computableInPolyTime_list_beq :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p : List Bool × List Bool ↦ decide (p.1 = p.2)) := by
  let enc0 := (id : List Bool → List Bool); let enc := encodeProdList enc0 enc0
  let enc2 := encodeProdList enc unaryUnit
  have hlen1 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length enc0)
  have hlen2 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length enc0)
  have hb1 : ComputableInPolyTime enc2 encodeBool (fun q ↦ q.1.1.getD q.2 false) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_list_getD
  have hb2 : ComputableInPolyTime enc2 encodeBool (fun q ↦ q.1.2.getD q.2 false) :=
    ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_list_getD
  refine (((hlen1.prodMk hlen2).comp computableInPolyTime_eq_unary).and
    (hlen1.forall_lt (hb1.beq_bool hb2))).of_eq fun ⟨L₁, L₂⟩ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  by_cases hlen : L₁.length = L₂.length
  · simp only [hlen, decide_true, Bool.true_and]
    by_cases heq : L₁ = L₂
    · subst heq; simp
    · simp only [decide_eq_false heq, List.all_eq_false, List.mem_range]
      by_contra hall_true; push Not at hall_true
      exact heq <| List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂] using hall_true i (hlen ▸ hi₁)
  · simp [hlen, show L₁ ≠ L₂ from fun h ↦ hlen (congrArg List.length h)]

private lemma count_lt_of_le (B k : ℕ) (hk : k ≤ B) :
    ((List.range B).filter (fun i ↦ decide (i < k))).length = k := by
  induction B with
  | zero => simp [show k = 0 by omega]
  | succ B ih =>
    by_cases h : k ≤ B
    · rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (B < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = B + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by rw [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- For `1 ≤ d`, extracting the variable dimension `P.1` from `encodeRatPoly d P` in unary is
computable in polynomial time. -/
theorem computableInPolyTime_dim_ratPoly {d : ℕ} (hd : 1 ≤ d) :
    ComputableInPolyTime (encodeRatPoly d) unaryUnit (fun P ↦ P.1) := by
  let enc0 := (id : List Bool → List Bool); let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have htok0 := ((computableInPolyTime_id enc0).prodMk (pconst (ea := enc0) 0)).comp
    computableInPolyTime_extractNatEntryBits
  have hcand : ComputableInPolyTime enc2 enc0
      (fun q : (List Bool × ℕ) × ℕ ↦ wrapBinaryNatBits (encodeBinaryNat q.2)) :=
    (psnd.comp computableInPolyTime_encodeBinaryNat).comp computableInPolyTime_wrapBinaryNatBits
  have hmatch :=
    ((hcand.prodMk ((pfst.comp pfst).comp htok0)).comp computableInPolyTime_list_beq).not
  have hcount := (computableInPolyTime_length enc0).count_lt
    ((psnd.comp computableInPolyTime_succ_unary).forall_lt hmatch)
  refine ((computableInPolyTime_id enc0).reencode (ea := encodeRatPoly d) (eb := enc0)
    (f := encodeRatPoly d) (fun _ ↦ rfl) |>.comp hcount).of_eq fun P ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  have htok : extractNatEntryBits (encodeRatPoly d P) 0 = encodeBinaryNatList [P.1] := by
    rw [encodeRatPoly_def, extractNatEntryBits_encodeBinaryNatList _ 0 (by simp)]; rfl
  have hpred : (fun i ↦ (List.range (i + 1)).all fun j ↦
      !(decide (wrapBinaryNatBits (encodeBinaryNat j) =
        extractNatEntryBits (encodeRatPoly d P) 0))) =
      (fun i ↦ decide (i < P.1)) := by
    funext i; rw [htok]
    have hiff : ∀ j, wrapBinaryNatBits (encodeBinaryNat j) = encodeBinaryNatList [P.1] ↔
        j = P.1 := fun j ↦ by
      rw [wrapBinaryNatBits_encodeBinaryNat]
      exact ⟨fun h ↦ by simpa using encodeBinaryNatList_injective h, fun h ↦ h ▸ rfl⟩
    by_cases hi : i < P.1
    · rw [decide_eq_true hi, List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
      rw [Bool.not_eq_true', decide_eq_false_iff_not, hiff j]; omega
    · rw [decide_eq_false hi, List.all_eq_false]
      exact ⟨P.1, List.mem_range.mpr (by omega), by rw [decide_eq_true (hiff P.1 |>.mpr rfl)]; simp⟩
  rw [hpred]; exact count_lt_of_le (encodeRatPoly d P).length P.1 (le_length_encodeRatPoly hd P)

/-! ### Section 2: Sorted Monomial Variable Lists and Polynomial-Time `encodeRatPoly` Builders -/

/-- Sorted list of variable indices (with multiplicity) of a multi-index `s : Fin n →₀ ℕ`. -/
noncomputable def monomialVarList {n : ℕ} (s : Fin n →₀ ℕ) : List ℕ :=
  (List.finRange n).flatMap fun i ↦ List.replicate (s i) i.1

/-- Definitional equality for `monomialVarList`. -/
lemma monomialVarList_def {n : ℕ} (s : Fin n →₀ ℕ) :
    monomialVarList s = (List.finRange n).flatMap fun i ↦ List.replicate (s i) i.1 := rfl

@[simp, grind =] lemma monomialVarList_zero (n : ℕ) : monomialVarList (0 : Fin n →₀ ℕ) = [] := by
  simp [monomialVarList_def]

@[simp, grind =] lemma length_monomialVarList {n : ℕ} (s : Fin n →₀ ℕ) :
    (monomialVarList s).length = s.sum fun _ e ↦ e := by
  rw [monomialVarList_def, finsupp_sum_eq_univ_sum, List.length_flatMap, Fin.sum_univ_def]; simp

/-- Every variable index in `monomialVarList s` is strictly below `n`. -/
lemma lt_of_mem_monomialVarList {n : ℕ} {s : Fin n →₀ ℕ} {v : ℕ} (hv : v ∈ monomialVarList s) :
    v < n := by
  rw [monomialVarList_def, List.mem_flatMap] at hv
  rcases hv with ⟨i, _, hrep⟩; exact (List.mem_replicate.mp hrep).2 ▸ i.2

/-- Multi-index on `Fin n` counting occurrences of each variable index `i.1` in `vs : List ℕ`. -/
noncomputable def varListToMonomial (n : ℕ) (vs : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ vs.count i.1

/-- Definitional equality for `varListToMonomial`. -/
lemma varListToMonomial_def (n : ℕ) (vs : List ℕ) :
    varListToMonomial n vs = Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ vs.count i.1 := rfl

@[simp, grind =] lemma varListToMonomial_apply (n : ℕ) (vs : List ℕ) (i : Fin n) :
    varListToMonomial n vs i = vs.count i.1 := rfl

@[simp, grind =] lemma varListToMonomial_nil (n : ℕ) : varListToMonomial n [] = 0 := by ext i; simp

@[simp, grind =] lemma varListToMonomial_append (n : ℕ) (vs₁ vs₂ : List ℕ) :
    varListToMonomial n (vs₁ ++ vs₂) = varListToMonomial n vs₁ + varListToMonomial n vs₂ := by
  ext i; simp [List.count_append]

/-- `varListToMonomial n` is a left inverse to `monomialVarList`. -/
@[simp, grind =] theorem varListToMonomial_monomialVarList {n : ℕ} (s : Fin n →₀ ℕ) :
    varListToMonomial n (monomialVarList s) = s := by
  ext i; rw [varListToMonomial_apply, monomialVarList_def]
  have haux : ∀ (l : List (Fin n)) (hl : l.Nodup),
      (l.flatMap fun j ↦ List.replicate (s j) j.1).count i.1 = if i ∈ l then s i else 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
      by_cases hai : a = i
      · subst hai; simp [hl.1]
      · simp [show a.1 ≠ i.1 from fun h ↦ hai (Fin.ext h), Ne.symm hai]
  simpa [List.mem_finRange] using haux (List.finRange n) (List.nodup_finRange n)

/-- Prefix-free unary-length encoding of `List ℕ` via `encodeBinaryNatList (vs.map (2 ^ ·))`. -/
def encodeUnaryPow2List (vs : List ℕ) : List Bool := encodeBinaryNatList (vs.map (2 ^ ·))

/-- Definitional equality for `encodeUnaryPow2List`. -/
lemma encodeUnaryPow2List_def (vs : List ℕ) :
    encodeUnaryPow2List vs = encodeBinaryNatList (vs.map (2 ^ ·)) := rfl

@[simp, grind =] lemma encodeUnaryPow2List_nil : encodeUnaryPow2List [] = [] := by
  simp [encodeUnaryPow2List_def]

@[simp, grind =] lemma encodeUnaryPow2List_cons (v : ℕ) (vs : List ℕ) :
    encodeUnaryPow2List (v :: vs) = encodeBinaryNatList [2 ^ v] ++ encodeUnaryPow2List vs := by
  simp [encodeUnaryPow2List_def]

@[simp, grind =] lemma encodeUnaryPow2List_append (vs₁ vs₂ : List ℕ) :
    encodeUnaryPow2List (vs₁ ++ vs₂) = encodeUnaryPow2List vs₁ ++ encodeUnaryPow2List vs₂ := by
  simp [encodeUnaryPow2List_def]

/-- `encodeUnaryPow2List` is injective. -/
theorem encodeUnaryPow2List_injective : Function.Injective encodeUnaryPow2List := fun _ _ h ↦
  List.map_injective_iff.mpr (Nat.pow_right_injective (by decide)) (encodeBinaryNatList_injective h)

/-- Computing `vs.length` in unary from `encodeUnaryPow2List vs` is polynomial-time computable. -/
theorem computableInPolyTime_unaryPow2List_length :
    ComputableInPolyTime encodeUnaryPow2List unaryUnit List.length := by
  refine ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
    (ea := encodeUnaryPow2List) (eb := id) (f := encodeUnaryPow2List) (fun _ ↦ rfl) |>.comp
    computableInPolyTime_natListLenBits).of_eq fun vs ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeUnaryPow2List_def, natListLenBits_encodeBinaryNatList, List.length_map]

/-- Indexed read `(vs, k) ↦ vs.getD k 0` in unary from `(encodeUnaryPow2List, unaryUnit)` is
computable in polynomial time. -/
theorem computableInPolyTime_unaryPow2List_getD :
    ComputableInPolyTime (encodeProdList encodeUnaryPow2List unaryUnit) unaryUnit
      (fun p : List ℕ × ℕ ↦ p.1.getD p.2 0) := by
  let enc0 := (id : List Bool → List Bool); let enc := encodeProdList encodeUnaryPow2List unaryUnit
  have hin := (psnd.prodMk (pfst.comp computableInPolyTime_unaryPow2List_length)).comp
    computableInPolyTime_lt_unary
  have hL : ComputableInPolyTime enc enc0 (fun p : List ℕ × ℕ ↦ encodeUnaryPow2List p.1) :=
    pfst.comp ((computableInPolyTime_id enc0).reencode
      (ea := encodeUnaryPow2List) (eb := enc0) (f := encodeUnaryPow2List) fun _ ↦ rfl)
  have htok := ((hL.prodMk psnd).comp computableInPolyTime_extractNatEntryBits).comp
    (computableInPolyTime_length enc0)
  have hval := (((htok.prodMk (pconst 4)).comp computableInPolyTime_sub_unary).prodMk
    (pconst 2)).comp computableInPolyTime_div_unary
  refine (ComputableInPolyTime.ite hin hval (pconst 0)).of_eq fun ⟨vs, k⟩ ↦ ?_
  by_cases hk : k < vs.length
  · simp only [hk, decide_true, ↓reduceIte, Function.comp_apply, enc0, id_eq]
    rw [encodeUnaryPow2List_def,
      extractNatEntryBits_encodeBinaryNatList (vs.map (2 ^ ·)) k (by simp [hk]),
      List.getElem_map, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil]
    have hpow : encodeBinaryNat (2 ^ vs[k]) = List.replicate vs[k] false ++ [true] := by
      simpa [encodeBinaryNat_def, Nat.one_bits] using encodeBinaryNat_pow_two_mul vs[k] 1
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
      fun bs ↦ by induction bs with | nil => rfl | cons _ _ ih => simp; omega
    rw [List.length_append, hfm, hpow, List.length_append, List.length_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simp; omega
  · simp [hk, List.getD_eq_getElem?_getD]

private def enumMonomialVarLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, d =>
    (List.range (d + 1)).flatMap fun e₀ ↦
      (enumMonomialVarLists n (d - e₀)).map fun vs ↦ List.replicate e₀ 0 ++ vs.map (· + 1)

private lemma map_monomialVarList_monomialsOfDegreeLE (n d : ℕ) :
    (monomialsOfDegreeLE n d).map monomialVarList = enumMonomialVarLists n d := by
  induction n generalizing d with
  | zero => simp [enumMonomialVarLists]
  | succ n ih =>
    rw [monomialsOfDegreeLE_succ, enumMonomialVarLists, List.map_flatMap]
    refine List.flatMap_congr fun e₀ _ ↦ ?_
    rw [← ih (d - e₀), List.map_map, List.map_map]; refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, monomialVarList_def, List.finRange_succ, List.flatMap_cons,
      Finsupp.cons_zero, Fin.val_zero, List.flatMap_map]
    congr 1; clear ih
    have hstep : ∀ l : List (Fin n), (l.flatMap fun i ↦ List.replicate (t i) (i.1 + 1)) =
        (l.flatMap fun i ↦ List.replicate (t i) i.1).map (· + 1) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons _ _ ihl => simp [List.map_append, List.map_replicate, ihl]
    exact hstep (List.finRange n)

private def shiftedEnumVarLists (d m off : ℕ) (pref : List ℕ) : List (List ℕ) :=
  (enumMonomialVarLists m d).map fun vs ↦ pref ++ vs.map (off + ·)

private lemma shiftedEnumVarLists_zero_deg (m off : ℕ) (pref : List ℕ) :
    shiftedEnumVarLists 0 m off pref = [pref] := by
  have hm0 : enumMonomialVarLists m 0 = [[]] := by
    induction m with | zero => rfl | succ _ ih => simp [enumMonomialVarLists, ih]
  simp [shiftedEnumVarLists, hm0]

private lemma shiftedEnumVarLists_succ_deg (d m off : ℕ) (pref : List ℕ) :
    shiftedEnumVarLists (d + 1) m off pref =
      [pref] ++ (List.range m).flatMap fun j ↦
        let idx := m - 1 - j
        (List.range (d + 1)).flatMap fun r ↦
          shiftedEnumVarLists (d - r) j (off + idx + 1)
            (pref ++ List.replicate (r + 1) (off + idx)) := by
  induction m generalizing off with
  | zero => simp [shiftedEnumVarLists, enumMonomialVarLists]
  | succ k ih =>
    simp only [shiftedEnumVarLists, enumMonomialVarLists]
    rw [List.range_succ_eq_map, List.flatMap_cons, List.map_append]
    have he0 : ((enumMonomialVarLists k (d + 1 - 0)).map
          (fun vs ↦ List.replicate 0 0 ++ vs.map (· + 1))).map (fun vs ↦ pref ++ vs.map (off + ·)) =
        shiftedEnumVarLists (d + 1) k (off + 1) pref := by
      simp only [shiftedEnumVarLists, Nat.sub_zero, List.replicate_zero, List.nil_append,
        List.map_map]
      refine List.map_congr_left fun vs _ ↦ ?_
      simp only [Function.comp_apply, List.map_map]; congr 1
      exact List.map_congr_left fun _ _ ↦ by simp only [Function.comp_apply]; omega
    have herest : (((List.range (d + 1)).map (· + 1)).flatMap fun e₀ ↦
          (enumMonomialVarLists k (d + 1 - e₀)).map fun vs ↦
            List.replicate e₀ 0 ++ vs.map (· + 1)).map (fun vs ↦ pref ++ vs.map (off + ·)) =
        (List.range (d + 1)).flatMap fun r ↦
          shiftedEnumVarLists (d - r) k (off + 1) (pref ++ List.replicate (r + 1) off) := by
      rw [List.flatMap_map, List.map_flatMap]; refine List.flatMap_congr fun r _ ↦ ?_
      simp only [shiftedEnumVarLists, show d + 1 - (r + 1) = d - r by omega, List.map_map]
      refine List.map_congr_left fun vs _ ↦ ?_
      simp only [Function.comp_apply, List.map_append, List.map_replicate, Nat.add_zero,
        List.append_assoc, List.map_map]
      congr 2; exact List.map_congr_left fun _ _ ↦ by simp only [Function.comp_apply]; omega
    rw [he0, herest, ih (off + 1), List.range_succ (n := k), List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
    congr 1; rw [show k + 1 - 1 - k = 0 by omega, Nat.add_zero]; congr 1
    refine List.flatMap_congr fun j hj ↦ ?_; rw [List.mem_range] at hj
    have hidx : off + ((k + 1) - 1 - j) = (off + 1) + (k - 1 - j) := by omega
    dsimp only; rw [hidx]; rfl

private lemma computableInPolyTime_encodeUnaryPow2List_replicate (r : ℕ) :
    ComputableInPolyTime unaryUnit encodeUnaryPow2List (fun v : ℕ ↦ List.replicate r v) := by
  induction r with
  | zero => exact pconst []
  | succ r ih =>
    have hv := (((computableInPolyTime_id unaryUnit).prodMk (pconst (ea := unaryUnit) 1)).comp
      computableInPolyTime_encodeBinaryPowTwoMul).comp computableInPolyTime_wrapBinaryNatBits
    have htail := ih.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
      (ea := encodeUnaryPow2List) (eb := id) (f := encodeUnaryPow2List) fun _ ↦ rfl)
    refine ((hv.prodMk htail).comp computableInPolyTime_list_append).of_encode_eq fun v ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [List.replicate_succ, encodeUnaryPow2List_cons, Nat.mul_one,
      wrapBinaryNatBits_encodeBinaryNat]

private lemma list_flatMap_assoc {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap fun x ↦ (f x).flatMap g := by
  induction l with | nil => rfl | cons _ _ ih => simp [List.flatMap_append, ih]

/-- Polynomial-time builder for `encodeRatPoly d`: if `a ↦ (f a).1` is computable in unary and a
coefficient function `coeffFn : α × List ℕ → ℚ` (computed in polynomial time under
`(encodeProdList ea encodeUnaryPow2List, encodeBinaryRat)`) agrees with `(f a).2.1.coeff s` on
`monomialVarList s` for every `s ∈ monomialsOfDegreeLE (f a).1 d`, then `f` is computable in
polynomial time into `encodeRatPoly d`. -/
theorem computableInPolyTime_encodeRatPoly_of_varList {α αΓ : Type} {ea : α → List αΓ}
    (d : ℕ) (f : α → RatPolyOfDegreeLE d)
    (hdim : ComputableInPolyTime ea unaryUnit (fun a ↦ (f a).1))
    (coeffFn : α × List ℕ → ℚ)
    (hcoeff : ComputableInPolyTime (encodeProdList ea encodeUnaryPow2List) encodeBinaryRat coeffFn)
    (hspec : ∀ a, ∀ s ∈ monomialsOfDegreeLE (f a).1 d,
      coeffFn (a, monomialVarList s) = (f a).2.1.coeff s) :
    ComputableInPolyTime ea (encodeRatPoly d) f := by
  rcases computableInPolyTime_iff.mp hdim with ⟨Md⟩
  let _ := Md.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Md.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  let stateEnc := encodeProdList (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
    encodeUnaryPow2List
  have hcoeff_bits : ComputableInPolyTime (encodeProdList ea encodeUnaryPow2List) enc0
      (fun p ↦ encodeBinaryRat (coeffFn p)) :=
    hcoeff.comp ((computableInPolyTime_id enc0).reencode fun _ ↦ rfl)
  have hemit : ∀ deg : ℕ, ComputableInPolyTime stateEnc enc0
      (fun u : (α × (ℕ × ℕ)) × List ℕ ↦
        (shiftedEnumVarLists deg u.1.2.1 u.1.2.2 u.2).flatMap
          fun vs ↦ encodeBinaryRat (coeffFn (u.1.1, vs))) := by
    intro deg; induction deg using Nat.strong_induction_on with
    | ind deg ih =>
      rcases deg with _ | deg
      · have hst_a : ComputableInPolyTime stateEnc ea (fun u ↦ u.1.1) := pfst.comp pfst
        refine ((hst_a.prodMk psnd).comp hcoeff_bits).of_eq fun ⟨⟨_, _, _⟩, _⟩ ↦ ?_
        simp [shiftedEnumVarLists_zero_deg]
      · have hst_a : ComputableInPolyTime stateEnc ea (fun u ↦ u.1.1) := pfst.comp pfst
        have hhead := (hst_a.prodMk psnd).comp hcoeff_bits
        let loopEnc := encodeProdList stateEnc unaryUnit
        have ha : ComputableInPolyTime loopEnc ea
            (fun q : ((α × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.1.1.1) :=
          (pfst.comp pfst).comp pfst
        have hm : ComputableInPolyTime loopEnc unaryUnit
            (fun q : ((α × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.1.1.2.1) :=
          ((pfst.comp pfst).comp psnd).comp pfst
        have hoff : ComputableInPolyTime loopEnc unaryUnit
            (fun q : ((α × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.1.1.2.2) :=
          ((pfst.comp pfst).comp psnd).comp psnd
        have hpref : ComputableInPolyTime loopEnc encodeUnaryPow2List
            (fun q : ((α × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
        have hidx := (((hm.prodMk (pconst (ea := loopEnc) 1)).comp
          computableInPolyTime_sub_unary).prodMk psnd).comp computableInPolyTime_sub_unary
        have hoff_idx := (hoff.prodMk hidx).comp computableInPolyTime_add_unary
        have hoff_next := hoff_idx.comp computableInPolyTime_succ_unary
        have hinner : ∀ L ≤ deg + 1, ComputableInPolyTime loopEnc enc0
            (fun q : ((α × (ℕ × ℕ)) × List ℕ) × ℕ ↦
              (List.range L).flatMap fun r ↦
                (shiftedEnumVarLists (deg - r) q.2 (q.1.1.2.2 + (q.1.1.2.1 - 1 - q.2) + 1)
                  (q.1.2 ++ List.replicate (r + 1) (q.1.1.2.2 + (q.1.1.2.1 - 1 - q.2)))).flatMap
                  fun vs ↦ encodeBinaryRat (coeffFn (q.1.1.1, vs))) := by
          intro L hL; induction L with
          | zero => exact pconst []
          | succ L ihL =>
            have hp1 := hpref.comp ((computableInPolyTime_id enc0).reencode
              (ea := encodeUnaryPow2List) (eb := enc0) (f := encodeUnaryPow2List) fun _ ↦ rfl)
            have hp2 :=
              (hoff_idx.comp (computableInPolyTime_encodeUnaryPow2List_replicate (L + 1))).comp
                ((computableInPolyTime_id enc0).reencode
                  (ea := encodeUnaryPow2List) (eb := enc0) (f := encodeUnaryPow2List) fun _ ↦ rfl)
            have hrep : ComputableInPolyTime loopEnc encodeUnaryPow2List
                (fun q : ((α × (ℕ × ℕ)) × List ℕ) × ℕ ↦
                  q.1.2 ++ List.replicate (L + 1) (q.1.1.2.2 + (q.1.1.2.1 - 1 - q.2))) :=
              ((hp1.prodMk hp2).comp computableInPolyTime_list_append).of_encode_eq fun _ ↦ by simp
            have hstep := ((ha.prodMk (psnd.prodMk hoff_next)).prodMk hrep).comp
              (ih (deg - L) (by omega))
            exact (((ihL (by omega)).prodMk hstep).comp computableInPolyTime_list_append).of_eq
              fun _ ↦ by simp [List.range_succ]
        have hm_state : ComputableInPolyTime stateEnc unaryUnit
            (fun u : (α × (ℕ × ℕ)) × List ℕ ↦ u.1.2.1) := (pfst.comp psnd).comp pfst
        refine ((hhead.prodMk (hm_state.build_flatMap_bool (hinner (deg + 1) le_rfl))).comp
          computableInPolyTime_list_append).of_eq fun ⟨⟨a, m, off⟩, pref⟩ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [shiftedEnumVarLists_succ_deg, List.flatMap_append, List.flatMap_singleton,
          list_flatMap_assoc]
        congr 1; exact List.flatMap_congr fun j _ ↦ (list_flatMap_assoc _ _ _).symm
  have hinit : ComputableInPolyTime ea stateEnc (fun a ↦ ((a, ((f a).1, 0)), ([] : List ℕ))) :=
    ((computableInPolyTime_id ea).prodMk (hdim.prodMk (pconst 0))).prodMk (pconst [])
  have hhdr_n := (hdim.comp computableInPolyTime_encodeBinaryNat).comp
    computableInPolyTime_wrapBinaryNatBits
  have hhdr_d : ComputableInPolyTime ea enc0 (fun _ ↦ encodeBinaryNatList [d]) :=
    pconst (encodeBinaryNatList [d])
  refine ((((hhdr_n.prodMk hhdr_d).comp computableInPolyTime_list_append).prodMk
    (hinit.comp (hemit d))).comp computableInPolyTime_list_append).of_encode_eq fun a ↦ ?_
  rw [encodeRatPoly_eq_append]; dsimp only [Function.comp_apply]
  rw [wrapBinaryNatBits_encodeBinaryNat]; congr 1
  have hsh0 : shiftedEnumVarLists d (f a).1 0 [] =
      (monomialsOfDegreeLE (f a).1 d).map monomialVarList := by
    rw [map_monomialVarList_monomialsOfDegreeLE]; simp [shiftedEnumVarLists]
  have hfl_rat : ∀ l : List ℚ, encodeBinaryRatList l = l.flatMap encodeBinaryRat := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [encodeBinaryRatList_cons, List.flatMap_cons, ih]
  rw [hsh0, List.flatMap_map, hfl_rat, List.flatMap_map]
  exact List.flatMap_congr fun s hs ↦ by rw [hspec a s hs]

/-- Polynomial-time builder for `encodeRatPoly d` from `a ↦ (f a).1` in unary and
`(a, vs) ↦ (f a).2.1.coeff (varListToMonomial (f a).1 vs)` in `encodeBinaryRat`. -/
theorem computableInPolyTime_encodeRatPoly {α αΓ : Type} {ea : α → List αΓ}
    (d : ℕ) (f : α → RatPolyOfDegreeLE d)
    (hdim : ComputableInPolyTime ea unaryUnit (fun a ↦ (f a).1))
    (hcoeff : ComputableInPolyTime (encodeProdList ea encodeUnaryPow2List) encodeBinaryRat
      (fun p : α × List ℕ ↦ (f p.1).2.1.coeff (varListToMonomial (f p.1).1 p.2))) :
    ComputableInPolyTime ea (encodeRatPoly d) f :=
  computableInPolyTime_encodeRatPoly_of_varList d f hdim _ hcoeff fun _ _ _ ↦ by
    simp [varListToMonomial_monomialVarList]

/-! ### Section 3: Euclidean Evaluation of Rational Multivariate Polynomials -/

/-- Evaluation of `p : MvPolynomial (Fin n) ℚ` at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalRatPolyEuclid {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.aeval (fun i : Fin n ↦ x i) p

/-- Definitional equality for `evalRatPolyEuclid`. -/
lemma evalRatPolyEuclid_def {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid p x = MvPolynomial.aeval (fun i : Fin n ↦ x i) p := rfl

@[simp, grind =] lemma evalRatPolyEuclid_C {n : ℕ} (q : ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (MvPolynomial.C q) x = (q : ℝ) := by simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_X {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (MvPolynomial.X i) x = x i := by simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid 0 x = 0 := by simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid 1 x = 1 := by simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_add {n : ℕ} (p q : MvPolynomial (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (p + q) x = evalRatPolyEuclid p x + evalRatPolyEuclid q x := by
  simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (p - q) x = evalRatPolyEuclid p x - evalRatPolyEuclid q x := by
  simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_neg {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (-p) x = -evalRatPolyEuclid p x := by simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (p * q) x = evalRatPolyEuclid p x * evalRatPolyEuclid q x := by
  simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_pow {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (p ^ k) x = evalRatPolyEuclid p x ^ k := by simp [evalRatPolyEuclid_def]

@[simp, grind =] lemma evalRatPolyEuclid_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    evalRatPolyEuclid (∑ a ∈ s, g a) x = ∑ a ∈ s, evalRatPolyEuclid (g a) x := by
  simp [evalRatPolyEuclid_def]

/-- Evaluating `evalRatPolyEuclid p` on `ratVecToEuclid y` casts `MvPolynomial.eval y p` to `ℝ`. -/
lemma evalRatPolyEuclid_ratVecToEuclid {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (y : Fin n → ℚ) :
    evalRatPolyEuclid p (ratVecToEuclid y) = (MvPolynomial.eval y p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ihp ihq => simp [ihp, ihq]
  | mul_X _ _ ih => simp [ih]

/-- Two rational multivariate polynomials with the same real Euclidean evaluation function are
identical. -/
theorem evalRatPolyEuclid_injective {n : ℕ} : Function.Injective (evalRatPolyEuclid (n := n)) := by
  intro p q h
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply MvPolynomial.funext; intro y
  have hx := congrFun h (WithLp.toLp 2 y)
  rw [evalRatPolyEuclid_def, evalRatPolyEuclid_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval₂_eq_eval_map] at hx
  exact hx

end Computability
