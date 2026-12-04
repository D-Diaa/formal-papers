module

public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import PaperLib.LinearAlgebra.TensorAlgebra.TuckerCongruence

/-!
# Word Evaluation and Ree's Shuffle-Relation Group

This module connects fixed-level coordinate tensors (`LevelTensor`) and the $k$-truncated coordinate
tensor algebra (`TruncatedTensor R ι k`) to the word-functional algebra on `List ι` (`List.shufSum`,
`List.wordConv`, `List.rightAntipodeSum`, `Matrix.mapWordFun`), isolates Ree's shuffle-relation
locus `TruncatedTensor.HasShuffleRelations`, proves multiplicative and Tucker-congruence closure,
and proves Ree's antipode-invertibility theorem cutting out the step-$k$ shuffle-relation unit
subgroup `TruncatedTensor.shuffleUnitsSubgroup`:

1. **Fixed-level and truncated word evaluation (`LevelTensor.evalWord`,
   `TruncatedTensor.evalWord`)**: evaluation of coordinate tensors on finite words `w : List ι`,
   inverse tuple-word bridges with `List.ofFn`, scalar augmentation at `[]`, functorial ring
   pushforward naturality, deconcatenation convolution compatibility `(S * T).evalWord w =
   List.wordConv S.evalWord T.evalWord w` (`w.length ≤ k`), signed word-reversal antipode
   compatibility `S.antipode.evalWord w = (-1) ^ w.length * S.evalWord w.reverse` (`w.length ≤ k`),
   and multi-mode Tucker congruence intertwining `(tuckerCongr A S).evalWord w =
   A.mapWordFun S.evalWord w`.
2. **Ree's shuffle-relation locus and explicit non-abelian integer witness
   (`TruncatedTensor.HasShuffleRelations`, `TruncatedTensor.reeWitness`)**: shuffle-relation
   characterization on `Fin`-tuples and on `List ι`, membership of `1`, exclusion of `0` over
   nontrivial semirings, and an explicit non-identity element in `TruncatedTensor ℤ (Fin 2) 2` with
   non-vanishing antisymmetric Lévy area `2`.
3. **Functorial pushforward, Tucker invariance, and multiplicative submonoid
   (`TruncatedTensor.shuffleSubmonoid`)**: pushforward along `R →+* R'`, binary and
   iterated-product closure over commutative semirings via `List.shufSum_wordConv_eq`, multi-mode
   Tucker congruence invariance via `Matrix.shufSum_mapWordFun`, and the bundled multiplicative
   submonoid.
4. **Antipode closure, Ree's theorem, and unit subgroup (`TruncatedTensor.shuffleUnitsSubgroup`)**:
   closure under `TruncatedTensor.antipode`, Ree's theorem
   `HasShuffleRelations.isAntipodeInvertible` (`S * S.antipode = 1` and `S.antipode * S = 1`) via
   `List.rightAntipodeSum_append_singleton`, and the bundled unit subgroup with explicit antipode
   inverse law.

## Main declarations

- `LevelTensor.evalWord`, `LevelTensor.evalWord_tuckerCongr`: fixed-level word evaluation
  `List ι → R` of a coordinate `j`-tensor and its intertwining with `LevelTensor.tuckerCongr`.
- `TruncatedTensor.evalWord`, `TruncatedTensor.evalWord_tuckerCongr`: truncated word evaluation
  `List ι → R` of `TruncatedTensor R ι k` and its intertwining with `TruncatedTensor.tuckerCongr`.
- `TruncatedTensor.HasShuffleRelations`, `TruncatedTensor.hasShuffleRelations_iff_evalWord`:
  Ree's shuffle-relation predicate and word-evaluation criterion.
- `TruncatedTensor.reeWitness`, `TruncatedTensor.hasShuffleRelations_reeWitness`,
  `TruncatedTensor.reeWitness_levyArea_eq_two`: explicit non-abelian integer witness in step `2`.
- `TruncatedTensor.HasShuffleRelations.mapRingHom`, `TruncatedTensor.HasShuffleRelations.mul`,
  `TruncatedTensor.hasShuffleRelations_iteratedMul`,
  `TruncatedTensor.HasShuffleRelations.tuckerCongr`, `TruncatedTensor.shuffleSubmonoid`:
  functorial pushforward, Tucker invariance, and multiplicative submonoid structure.
- `TruncatedTensor.HasShuffleRelations.antipode`,
  `TruncatedTensor.HasShuffleRelations.isAntipodeInvertible`,
  `TruncatedTensor.shuffleUnitsSubgroup`, `TruncatedTensor.HasShuffleRelations.toShuffleUnits`:
  Ree's antipode-invertibility theorem and unit subgroup structure.
-/

@[expose] public section

/-! ### 1. Fixed-level word evaluation -/

namespace LevelTensor

section Zero

variable {R ι : Type*} [Zero R]

/-- Fixed-level word evaluation $\mathrm{ev}^{(j)}_C : \iota^* \to R$ of a coordinate `j`-tensor
`C : LevelTensor R ι j`, equal to `C (fun r ↦ w[r.val])` when `w.length = j` and `0` otherwise. -/
def evalWord (j : ℕ) (C : LevelTensor R ι j) (w : List ι) : R :=
  if h : w.length = j then C (fun r : Fin j ↦ w[r.val]'(by omega)) else 0

/-- Definitional unfolding of `LevelTensor.evalWord j C w`. -/
lemma evalWord_def (j : ℕ) (C : LevelTensor R ι j) (w : List ι) :
    evalWord j C w =
      if h : w.length = j then C (fun r : Fin j ↦ w[r.val]'(by omega)) else 0 := rfl

/-- When `w.length = j`, `LevelTensor.evalWord j C w` evaluates `C` at the tuple
`fun r : Fin j ↦ w[r.val]`. -/
lemma evalWord_of_length_eq {j : ℕ} (C : LevelTensor R ι j) {w : List ι} (hw : w.length = j) :
    evalWord j C w = C (fun r : Fin j ↦ w[r.val]'(by omega)) :=
  dite_eq_left hw

/-- When `w.length ≠ j`, `LevelTensor.evalWord j C w` vanishes. -/
@[simp]
lemma evalWord_of_length_ne {j : ℕ} (C : LevelTensor R ι j) {w : List ι} (hw : w.length ≠ j) :
    evalWord j C w = 0 :=
  dite_eq_right hw

/-- Evaluating `LevelTensor.evalWord j C` on `List.ofFn u` recovers `C u`. -/
@[simp, grind =]
lemma evalWord_ofFn {j : ℕ} (C : LevelTensor R ι j) (u : Fin j → ι) :
    evalWord j C (List.ofFn u) = C u := by
  rw [evalWord_of_length_eq C (List.length_ofFn (f := u))]
  exact congrArg C (funext fun r ↦ by simp)

/-- Word evaluation of the zero level-`j` tensor vanishes on every word `w`. -/
@[simp, grind =]
lemma evalWord_zero (j : ℕ) (w : List ι) :
    evalWord j (0 : LevelTensor R ι j) w = 0 := by
  by_cases hw : w.length = j
  · rw [evalWord_of_length_eq _ hw]
    rfl
  · exact evalWord_of_length_ne _ hw

end Zero

section AddZero

/-- `LevelTensor.evalWord j` is additive in the coordinate tensor argument. -/
lemma evalWord_add {R ι : Type*} [AddZeroClass R] (j : ℕ) (C₁ C₂ : LevelTensor R ι j)
    (w : List ι) :
    evalWord j (C₁ + C₂) w = evalWord j C₁ w + evalWord j C₂ w := by
  by_cases hw : w.length = j
  · simp [evalWord_of_length_eq _ hw]
  · simp [hw]

/-- `LevelTensor.evalWord j` commutes with zero-preserving scalar multiplication. -/
lemma evalWord_smul {M R ι : Type*} [Zero R] [SMulZeroClass M R] (j : ℕ) (m : M)
    (C : LevelTensor R ι j) (w : List ι) :
    evalWord j (m • C) w = m • evalWord j C w := by
  by_cases hw : w.length = j
  · simp [evalWord_of_length_eq _ hw]
  · simp [hw]

end AddZero

section TuckerCongr

private lemma tuckerCongr_getElem_eq_mapWordFun {R ι κ : Type*} [CommSemiring R] [Fintype κ]
    (A : Matrix ι κ R) (w : List ι) (C : LevelTensor R κ w.length) :
    tuckerCongr A C (fun r : Fin w.length ↦ w[r.val]) =
      A.mapWordFun (evalWord w.length C) w := by
  induction w with
  | nil =>
    dsimp only [List.length_nil] at C ⊢
    rw [tuckerCongr_elim0, Matrix.mapWordFun_nil, evalWord_of_length_eq C rfl]
    exact congrArg C (Subsingleton.elim _ _)
  | cons i w ih =>
    dsimp only [List.length_cons] at C ⊢
    rw [Matrix.mapWordFun_cons]
    have hstep : ∀ m : κ,
        A.mapWordFun (fun α ↦ evalWord (w.length + 1) C (m :: α)) w =
          tuckerCongr A (fun α' : Fin w.length → κ ↦ C (Fin.cons m α'))
            (fun r : Fin w.length ↦ w[r.val]) := by
      intro m
      rw [ih (fun α' ↦ C (Fin.cons m α'))]
      refine Matrix.mapWordFun_congr_length A w fun α hα ↦ ?_
      have hmα : (m :: α).length = w.length + 1 := by
        simp only [List.length_cons, hα]
      rw [evalWord_of_length_eq C hmα, evalWord_of_length_eq _ hα]
      refine congrArg C (funext fun r ↦ ?_)
      refine Fin.cases ?_ (fun u ↦ ?_) r
      · rfl
      · simp only [Fin.val_succ, List.getElem_cons_succ, Fin.cons_succ]
    simp_rw [hstep, tuckerCongr_apply, Finset.mul_sum]
    let e : κ × (Fin w.length → κ) ≃ (Fin (w.length + 1) → κ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun α ↦ (α 0, Fin.tail α)
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun α ↦ Fin.cons_self_tail α }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk]
    have hprod := Fin.prod_univ_succ (fun x : Fin (w.length + 1) ↦
      A ((i :: w)[x.val]) ((Fin.cons m α' : Fin (w.length + 1) → κ) x))
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Fin.cons_succ] at hprod
    exact (congrArg (· * C (Fin.cons m α')) hprod).trans (mul_assoc _ _ _)

/-- Fixed-level word evaluation intertwines multi-mode Tucker congruence `LevelTensor.tuckerCongr A`
with the multi-letter matrix action `A.mapWordFun` over a commutative semiring `R`. -/
@[simp, grind =]
theorem evalWord_tuckerCongr {R ι κ : Type*} [CommSemiring R] [Fintype κ] (j : ℕ)
    (A : Matrix ι κ R) (C : LevelTensor R κ j) (w : List ι) :
    evalWord j (tuckerCongr A C) w = A.mapWordFun (evalWord j C) w := by
  by_cases hw : w.length = j
  · subst hw
    rw [evalWord_of_length_eq _ rfl]
    exact tuckerCongr_getElem_eq_mapWordFun A w C
  · rw [evalWord_of_length_ne _ hw]
    symm
    exact (Matrix.mapWordFun_congr_length A w (g₂ := fun _ ↦ 0) fun α hα ↦
      evalWord_of_length_ne C (by omega)).trans (Matrix.mapWordFun_zero A w)

end TuckerCongr

end LevelTensor

/-! ### 2. Truncated word evaluation and word-functional bridges -/

namespace TruncatedTensor

section EvalWordZero

variable {R ι : Type*} [Zero R] {k : ℕ}

/-- Truncated word evaluation $\mathrm{ev}_S : \iota^* \to R$ of `S : TruncatedTensor R ι k`, equal
to `S.coeff ⟨w.length, _⟩ (fun r ↦ w[r.val])` when `w.length ≤ k` and `0` when `k < w.length`. -/
def evalWord (S : TruncatedTensor R ι k) (w : List ι) : R :=
  if hw : w.length ≤ k then S.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩ (fun r ↦ w[r.val]) else 0

/-- Definitional unfolding of `TruncatedTensor.evalWord S w`. -/
lemma evalWord_def (S : TruncatedTensor R ι k) (w : List ι) :
    S.evalWord w =
      if hw : w.length ≤ k then S.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩ (fun r ↦ w[r.val])
      else 0 := rfl

/-- When `w.length ≤ k`, `S.evalWord w` extracts `S.coeff ⟨w.length, _⟩ (fun r ↦ w[r.val])`. -/
lemma evalWord_of_length_le (S : TruncatedTensor R ι k) {w : List ι} (hw : w.length ≤ k) :
    S.evalWord w = S.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩ (fun r ↦ w[r.val]) :=
  dite_eq_left hw

/-- When `k < w.length`, `S.evalWord w` vanishes. -/
@[simp]
lemma evalWord_of_lt_length (S : TruncatedTensor R ι k) {w : List ι} (hw : k < w.length) :
    S.evalWord w = 0 :=
  dite_eq_right (Nat.not_le_of_gt hw)

/-- Evaluating `S.evalWord` on the empty word `[]` yields `S.levelZero`. -/
@[simp, grind =]
lemma evalWord_nil (S : TruncatedTensor R ι k) : S.evalWord [] = S.levelZero := by
  rw [evalWord_of_length_le S (w := []) (Nat.zero_le k), levelZero_def]
  exact congrArg (S.coeff ⟨0, Nat.zero_lt_succ k⟩) (Subsingleton.elim _ _)

/-- For `j ≤ k` and a length-`j` tuple `u`, `S.evalWord (List.ofFn u)` recovers
`S.coeff ⟨j, _⟩ u`. -/
lemma evalWord_ofFn_of_le (S : TruncatedTensor R ι k) {j : ℕ} (hj : j ≤ k) (u : Fin j → ι) :
    S.evalWord (List.ofFn u) = S.coeff ⟨j, Nat.lt_succ_of_le hj⟩ u := by
  have hlen : (List.ofFn u).length ≤ k := by simpa using hj
  rw [evalWord_of_length_le S hlen]
  exact S.coeff_congr (List.length_ofFn (f := u)) fun i _ _ ↦ by simp

/-- On words of length at most `k`, `TruncatedTensor.evalWord` agrees with `LevelTensor.evalWord`
at level `w.length`. -/
lemma evalWord_eq_levelTensor_evalWord (S : TruncatedTensor R ι k) {w : List ι}
    (hw : w.length ≤ k) :
    S.evalWord w = LevelTensor.evalWord w.length (S.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩) w := by
  rw [evalWord_of_length_le S hw, LevelTensor.evalWord_of_length_eq _ rfl]

/-- Word evaluation of `0 : TruncatedTensor R ι k` vanishes on every word `w`. -/
@[simp, grind =]
lemma evalWord_zero (w : List ι) : (0 : TruncatedTensor R ι k).evalWord w = 0 := by
  by_cases hw : w.length ≤ k
  · simp [evalWord_of_length_le _ hw]
  · exact evalWord_of_lt_length _ (Nat.lt_of_not_ge hw)

end EvalWordZero

section EvalWordAddAndOne

variable {R ι : Type*} {k : ℕ}

/-- `TruncatedTensor.evalWord` is additive in the truncated tensor argument. -/
lemma evalWord_add [AddZeroClass R] (S T : TruncatedTensor R ι k) (w : List ι) :
    (S + T).evalWord w = S.evalWord w + T.evalWord w := by
  by_cases hw : w.length ≤ k
  · simp [evalWord_of_length_le _ hw]
  · simp [Nat.lt_of_not_ge hw]

/-- `TruncatedTensor.evalWord` commutes with zero-preserving scalar multiplication. -/
lemma evalWord_smul {M : Type*} [Zero R] [SMulZeroClass M R] (m : M) (S : TruncatedTensor R ι k)
    (w : List ι) :
    (m • S).evalWord w = m • S.evalWord w := by
  by_cases hw : w.length ≤ k
  · simp [evalWord_of_length_le _ hw]
  · simp [Nat.lt_of_not_ge hw]

/-- Word evaluation of `1 : TruncatedTensor R ι k` equals `1` on the empty word and `0` on all
nonempty words. -/
theorem evalWord_one [Zero R] [One R] (w : List ι) :
    (1 : TruncatedTensor R ι k).evalWord w = if w.length = 0 then 1 else 0 := by
  by_cases hw : w.length ≤ k
  · rw [evalWord_of_length_le _ hw, coeff_one]
  · have hlt : k < w.length := Nat.lt_of_not_ge hw
    have hne : w.length ≠ 0 := by omega
    simp [hlt, hne]

/-- Word evaluation of `1 : TruncatedTensor R ι k` vanishes on every nonempty word `w`. -/
lemma evalWord_one_of_ne_nil [Zero R] [One R] {w : List ι} (hw : w ≠ []) :
    (1 : TruncatedTensor R ι k).evalWord w = 0 := by
  rw [evalWord_one, ite_eq_right (List.length_pos_of_ne_nil hw).ne']

end EvalWordAddAndOne

section EvalWordBridges

/-- `TruncatedTensor.evalWord` commutes with `TruncatedTensor.mapRingHom` along any semiring
homomorphism `φ : R →+* R'`. -/
@[simp, grind =]
theorem evalWord_mapRingHom {R R' ι : Type*} [Semiring R] [Semiring R'] {k : ℕ}
    (φ : R →+* R') (S : TruncatedTensor R ι k) (w : List ι) :
    (mapRingHom φ S).evalWord w = φ (S.evalWord w) := by
  by_cases hw : w.length ≤ k
  · simp [evalWord_of_length_le _ hw]
  · simp [Nat.lt_of_not_ge hw]

/-- On words `w` of length at most `k`, word evaluation of a truncated product `S * T` coincides
with the deconcatenation convolution `List.wordConv S.evalWord T.evalWord w`. -/
theorem evalWord_mul_of_length_le {R ι : Type*} [Semiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) {w : List ι} (hw : w.length ≤ k) :
    (S * T).evalWord w = List.wordConv S.evalWord T.evalWord w := by
  rw [evalWord_of_length_le _ hw, coeff_mul, List.wordConv_def, List.sum_map_wordSplits]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha_le : a.val ≤ w.length := Nat.le_of_lt_succ a.isLt
  have htake_len : (w.take a.val).length = a.val := List.length_take_of_le ha_le
  have hdrop_len : (w.drop a.val).length = w.length - a.val := List.length_drop
  have htake_le : (w.take a.val).length ≤ k := by omega
  have hdrop_le : (w.drop a.val).length ≤ k := by omega
  rw [evalWord_of_length_le S htake_le, evalWord_of_length_le T hdrop_le]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact S.coeff_congr htake_len.symm fun i _ _ ↦ (List.getElem_take).symm
  · exact T.coeff_congr hdrop_len.symm fun i _ _ ↦ by
      simp only [Fin.subword_apply, List.getElem_drop]

/-- On words `w` of length at most `k`, word evaluation of `S.antipode` equals
`(-1) ^ w.length * S.evalWord w.reverse`. -/
theorem evalWord_antipode_of_length_le {R ι : Type*} [Ring R] {k : ℕ}
    (S : TruncatedTensor R ι k) {w : List ι} (hw : w.length ≤ k) :
    S.antipode.evalWord w = (-1 : R) ^ w.length * S.evalWord w.reverse := by
  have hrev : w.reverse.length ≤ k := by simpa using hw
  rw [evalWord_of_length_le _ hw, coeff_antipode, evalWord_of_length_le _ hrev]
  congr 1
  refine S.coeff_congr (by simp) fun i h₁ h₂ ↦ ?_
  simp only [Function.comp_apply, Fin.rev, List.getElem_reverse]
  suffices ∀ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a = b → w[a]'ha = w[b]'hb from
    this _ _ _ _ (by omega)
  rintro a _ _ _ rfl
  rfl

/-- Truncated word evaluation intertwines levelwise Tucker congruence
`TruncatedTensor.tuckerCongr A` with the multi-letter matrix action `A.mapWordFun` over a
commutative semiring `R`. -/
@[simp, grind =]
theorem evalWord_tuckerCongr {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) (S : TruncatedTensor R κ k) (w : List ι) :
    (tuckerCongr A S).evalWord w = A.mapWordFun S.evalWord w := by
  by_cases hw : w.length ≤ k
  · rw [evalWord_eq_levelTensor_evalWord _ hw, coeff_tuckerCongr, LevelTensor.evalWord_tuckerCongr]
    refine Matrix.mapWordFun_congr_length A w fun α hα ↦ ?_
    have hα_le : α.length ≤ k := by omega
    rw [LevelTensor.evalWord_of_length_eq _ hα, evalWord_of_length_le S hα_le]
    exact S.coeff_congr hα.symm fun _ _ _ ↦ rfl
  · have hlt : k < w.length := Nat.lt_of_not_ge hw
    rw [evalWord_of_lt_length _ hlt]
    symm
    exact (Matrix.mapWordFun_congr_length A w (g₂ := fun _ ↦ 0) fun α hα ↦
      evalWord_of_lt_length S (by omega)).trans (Matrix.mapWordFun_zero A w)

end EvalWordBridges

/-! ### 3. Ree's shuffle-relation locus and explicit Lévy-area witness -/

section ShuffleLocus

/-- Ree's shuffle-relation predicate on `TruncatedTensor R ι k`: `S.levelZero = 1` and, for all
`p + q ≤ k` and tuples `u : Fin p → ι`, `v : Fin q → ι`, the coordinate product
`S.coeff p u * S.coeff q v` equals `List.shufSum S.evalWord (List.ofFn u) (List.ofFn v)`. -/
def HasShuffleRelations {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) : Prop :=
  S.levelZero = 1 ∧
    ∀ (p q : ℕ) (hpq : p + q ≤ k) (u : Fin p → ι) (v : Fin q → ι),
      S.coeff ⟨p, by omega⟩ u * S.coeff ⟨q, by omega⟩ v =
        List.shufSum S.evalWord (List.ofFn u) (List.ofFn v)

/-- Definitional unfolding of `TruncatedTensor.HasShuffleRelations S`. -/
lemma hasShuffleRelations_def {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    S.HasShuffleRelations =
      (S.levelZero = 1 ∧
        ∀ (p q : ℕ) (hpq : p + q ≤ k) (u : Fin p → ι) (v : Fin q → ι),
          S.coeff ⟨p, by omega⟩ u * S.coeff ⟨q, by omega⟩ v =
            List.shufSum S.evalWord (List.ofFn u) (List.ofFn v)) := rfl

/-- Definitional characterization of `TruncatedTensor.HasShuffleRelations S`. -/
@[simp, grind =]
lemma hasShuffleRelations_iff {R ι : Type*} [Semiring R] {k : ℕ} {S : TruncatedTensor R ι k} :
    S.HasShuffleRelations ↔
      S.levelZero = 1 ∧
        ∀ (p q : ℕ) (hpq : p + q ≤ k) (u : Fin p → ι) (v : Fin q → ι),
          S.coeff ⟨p, by omega⟩ u * S.coeff ⟨q, by omega⟩ v =
            List.shufSum S.evalWord (List.ofFn u) (List.ofFn v) := Iff.rfl

/-- Word-evaluation characterization of `TruncatedTensor.HasShuffleRelations`: `S` satisfies Ree's
shuffle relations if and only if `S.evalWord [] = 1` and `S.evalWord u * S.evalWord v =
List.shufSum S.evalWord u v` whenever `u.length + v.length ≤ k`. -/
theorem hasShuffleRelations_iff_evalWord {R ι : Type*} [Semiring R] {k : ℕ}
    {S : TruncatedTensor R ι k} :
    S.HasShuffleRelations ↔
      S.evalWord [] = 1 ∧
        ∀ u v : List ι, u.length + v.length ≤ k →
          S.evalWord u * S.evalWord v = List.shufSum S.evalWord u v := by
  rw [hasShuffleRelations_iff, evalWord_nil]
  refine and_congr_right fun _ ↦ ⟨fun h u v huv ↦ ?_, fun h p q hpq u v ↦ ?_⟩
  · have hu : u.length ≤ k := by omega
    have hv : v.length ≤ k := by omega
    rw [evalWord_of_length_le S hu, evalWord_of_length_le S hv]
    have hrel := h u.length v.length huv (fun r ↦ u[r.val]) (fun r ↦ v[r.val])
    simpa [List.ofFn_getElem] using hrel
  · have hu : p ≤ k := by omega
    have hv : q ≤ k := by omega
    have hrel := h (List.ofFn u) (List.ofFn v) (by simpa using hpq)
    rwa [evalWord_ofFn_of_le S hu u, evalWord_ofFn_of_le S hv v] at hrel

private lemma shufSum_congr_mem {α R : Type*} [AddCommMonoid R] {f g : List α → R} {u v : List α}
    (h : ∀ z ∈ List.shuffleWords u v, f z = g z) :
    List.shufSum f u v = List.shufSum g u v := by
  rw [List.shufSum_def, List.shufSum_def]
  exact congrArg List.sum (List.map_congr_left h)

/-- The multiplicative identity `1 : TruncatedTensor R ι k` satisfies Ree's shuffle relations over
any semiring `R`. -/
theorem hasShuffleRelations_one {R ι : Type*} [Semiring R] {k : ℕ} :
    (1 : TruncatedTensor R ι k).HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord]
  refine ⟨by simp, fun u v _ ↦ ?_⟩
  rcases u with _ | ⟨a, u⟩
  · simp
  · rcases v with _ | ⟨b, v⟩
    · simp
    · rw [evalWord_one_of_ne_nil (List.cons_ne_nil a u), zero_mul]
      symm
      refine (shufSum_congr_mem (g := fun _ ↦ (0 : R)) fun z hz ↦ ?_).trans
        (List.shufSum_zero (a :: u) (b :: v))
      have hlen := List.length_mem_shuffleWords hz
      simp only [List.length_cons] at hlen
      exact evalWord_one_of_ne_nil (List.ne_nil_of_length_pos (by omega))

/-- Over any nontrivial semiring `R`, `0 : TruncatedTensor R ι k` does not satisfy Ree's shuffle
relations. -/
theorem not_hasShuffleRelations_zero {R ι : Type*} [Semiring R] [Nontrivial R] {k : ℕ} :
    ¬ (0 : TruncatedTensor R ι k).HasShuffleRelations := by
  intro ⟨h0, _⟩
  exact zero_ne_one h0

/-- Explicit non-abelian integer truncated tensor in `TruncatedTensor ℤ (Fin 2) 2` with level-`0`
scalar `1`, level-`1` vector `(2, 2)`, and level-`2` matrix `[[2, 3], [1, 2]]`. -/
def reeWitness : TruncatedTensor ℤ (Fin 2) 2 where
  coeff
    | ⟨0, _⟩, _ => 1
    | ⟨1, _⟩, _ => 2
    | ⟨2, _⟩, w =>
        if w 0 = 0 then (if w 1 = 0 then 2 else 3)
        else (if w 1 = 0 then 1 else 2)

/-- Level-`0` coordinate of `TruncatedTensor.reeWitness` equals `1`. -/
@[simp, grind =]
lemma coeff_reeWitness_zero (w : Fin 0 → Fin 2) :
    reeWitness.coeff 0 w = 1 := rfl

/-- Level-`1` coordinate of `TruncatedTensor.reeWitness` equals `2`. -/
@[simp, grind =]
lemma coeff_reeWitness_one (w : Fin 1 → Fin 2) :
    reeWitness.coeff 1 w = 2 := rfl

/-- Level-`2` coordinate of `TruncatedTensor.reeWitness` equals the matrix `[[2, 3], [1, 2]]`. -/
@[simp, grind =]
lemma coeff_reeWitness_two (w : Fin 2 → Fin 2) :
    reeWitness.coeff 2 w =
      if w 0 = 0 then (if w 1 = 0 then 2 else 3)
      else (if w 1 = 0 then 1 else 2) := rfl

/-- The level-`0` scalar augmentation of `TruncatedTensor.reeWitness` equals `1`. -/
@[simp, grind =]
lemma levelZero_reeWitness : reeWitness.levelZero = 1 := rfl

/-- `TruncatedTensor.reeWitness` is distinct from the multiplicative identity `1`. -/
theorem reeWitness_ne_one : reeWitness ≠ 1 := by
  intro h
  have h1 := congrArg (fun C ↦ C.coeff 1 (fun _ ↦ 0)) h
  simp at h1

/-- Antisymmetric level-`2` Lévy-area entry of `TruncatedTensor.reeWitness`:
`reeWitness.coeff 2 ![0, 1] - reeWitness.coeff 2 ![1, 0] = 2`. -/
theorem reeWitness_levyArea_eq_two :
    reeWitness.coeff 2 ![0, 1] - reeWitness.coeff 2 ![1, 0] = 2 := by
  decide

/-- The antisymmetric level-`2` Lévy-area entry of `TruncatedTensor.reeWitness` is nonzero. -/
theorem reeWitness_levyArea_ne_zero :
    reeWitness.coeff 2 ![0, 1] - reeWitness.coeff 2 ![1, 0] ≠ 0 := by
  rw [reeWitness_levyArea_eq_two]
  decide

/-- `TruncatedTensor.reeWitness` lies in Ree's shuffle-relation locus `HasShuffleRelations`. -/
theorem hasShuffleRelations_reeWitness : reeWitness.HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord]
  refine ⟨rfl, fun u v huv ↦ ?_⟩
  rcases u with _ | ⟨a, u⟩
  · rw [evalWord_nil, levelZero_reeWitness, one_mul, List.shufSum_nil_left]
  · rcases v with _ | ⟨b, v⟩
    · rw [evalWord_nil, levelZero_reeWitness, mul_one, List.shufSum_nil_right]
    · rcases u with _ | ⟨_, u⟩
      · rcases v with _ | ⟨_, v⟩
        · fin_cases a <;> fin_cases b <;> simp [List.shufSum_def, evalWord_def]
        · simp only [List.length_cons] at huv; omega
      · simp only [List.length_cons] at huv; omega

end ShuffleLocus

/-! ### 4. Functorial pushforward, Tucker invariance, and multiplicative submonoid closure -/

section SubmonoidClosure

/-- Ree's shuffle relations are preserved by `TruncatedTensor.mapRingHom` along any semiring
homomorphism `φ : R →+* R'`. -/
theorem HasShuffleRelations.mapRingHom {R R' ι : Type*} [Semiring R] [Semiring R'] {k : ℕ}
    (φ : R →+* R') {S : TruncatedTensor R ι k} (hS : S.HasShuffleRelations) :
    (TruncatedTensor.mapRingHom φ S).HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord] at hS ⊢
  refine ⟨by rw [evalWord_mapRingHom, hS.1, map_one], fun u v huv ↦ ?_⟩
  rw [evalWord_mapRingHom, evalWord_mapRingHom, ← map_mul, hS.2 u v huv, List.map_shufSum]
  exact shufSum_congr_mem fun z _ ↦ (evalWord_mapRingHom φ S z).symm

private lemma list_sum_mul_sum {α β R : Type*} [Semiring R] (l₁ : List α) (l₂ : List β)
    (f : α → R) (g : β → R) :
    (l₁.map f).sum * (l₂.map g).sum =
      (l₁.map fun a ↦ (l₂.map fun b ↦ f a * g b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    rw [List.map_cons, List.sum_cons, add_mul, ih, List.map_cons, List.sum_cons]
    congr 1
    clear ih
    induction l₂ with
    | nil => simp
    | cons b l₂ ih₂ =>
      rw [List.map_cons, List.sum_cons, mul_add, ih₂, List.map_cons, List.sum_cons]

/-- Over a commutative semiring `R`, Ree's shuffle-relation locus is closed under truncated tensor
multiplication `S * T`. -/
theorem HasShuffleRelations.mul {R ι : Type*} [CommSemiring R] {k : ℕ}
    {S T : TruncatedTensor R ι k} (hS : S.HasShuffleRelations) (hT : T.HasShuffleRelations) :
    (S * T).HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord] at hS hT ⊢
  refine ⟨by rw [evalWord_nil, levelZero_mul, ← evalWord_nil, ← evalWord_nil, hS.1, hT.1, mul_one],
    fun u v huv ↦ ?_⟩
  have hu : u.length ≤ k := by omega
  have hv : v.length ≤ k := by omega
  have hshuf_conv :
      List.shufSum (S * T).evalWord u v =
        List.shufSum (List.wordConv S.evalWord T.evalWord) u v :=
    shufSum_congr_mem fun z hz ↦
      evalWord_mul_of_length_le S T ((List.length_mem_shuffleWords hz).trans_le huv)
  rw [hshuf_conv, List.shufSum_wordConv_eq, List.shufConvDoubleSum_def]
  have hdouble :
      (((List.wordSplits u).map fun pu ↦
          ((List.wordSplits v).map fun pv ↦
            List.shufSum S.evalWord pu.1 pv.1 * List.shufSum T.evalWord pu.2 pv.2).sum).sum) =
        List.wordConv S.evalWord T.evalWord u * List.wordConv S.evalWord T.evalWord v := by
    rw [List.wordConv_def, List.wordConv_def, list_sum_mul_sum]
    refine congrArg List.sum (List.map_congr_left fun pu hpu ↦ ?_)
    have hpu_len : pu.1.length + pu.2.length = u.length := by
      simpa using congrArg List.length (List.append_eq_of_mem_wordSplits hpu)
    refine congrArg List.sum (List.map_congr_left fun pv hpv ↦ ?_)
    have hpv_len : pv.1.length + pv.2.length = v.length := by
      simpa using congrArg List.length (List.append_eq_of_mem_wordSplits hpv)
    rw [← hS.2 pu.1 pv.1 (by omega), ← hT.2 pu.2 pv.2 (by omega)]
    ring
  rw [hdouble, ← evalWord_mul_of_length_le S T hu, ← evalWord_mul_of_length_le S T hv]

/-- Over a commutative semiring `R`, any `n`-fold product `TruncatedTensor.iteratedMul n S` of
elements satisfying Ree's shuffle relations satisfies Ree's shuffle relations. -/
theorem hasShuffleRelations_iteratedMul {R ι : Type*} [CommSemiring R] {k : ℕ} (n : ℕ)
    {S : Fin n → TruncatedTensor R ι k} (hS : ∀ i : Fin n, (S i).HasShuffleRelations) :
    (iteratedMul n S).HasShuffleRelations := by
  match n with
  | 0 => exact hasShuffleRelations_one
  | 1 => exact hS 0
  | n + 2 =>
    exact (hasShuffleRelations_iteratedMul (n + 1) (fun i ↦ hS i.castSucc)).mul
      (hS (Fin.last (n + 1)))

/-- Over a commutative semiring `R` and finite column alphabet `κ`, Ree's shuffle-relation locus
is preserved under multi-mode Tucker congruence `TruncatedTensor.tuckerCongr A`. -/
theorem HasShuffleRelations.tuckerCongr {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) {S : TruncatedTensor R κ k} (hS : S.HasShuffleRelations) :
    (TruncatedTensor.tuckerCongr A S).HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord] at hS ⊢
  refine ⟨by rw [evalWord_tuckerCongr, Matrix.mapWordFun_nil, hS.1], fun u v huv ↦ ?_⟩
  have hev : (TruncatedTensor.tuckerCongr A S).evalWord = A.mapWordFun S.evalWord :=
    funext (evalWord_tuckerCongr A S)
  rw [hev, Matrix.shufSum_mapWordFun]
  symm
  calc
    A.mapWordFun (fun α ↦ A.mapWordFun (fun β ↦ List.shufSum S.evalWord α β) v) u
      = A.mapWordFun (fun α ↦ A.mapWordFun S.evalWord v * S.evalWord α) u := by
        refine Matrix.mapWordFun_congr_length A u fun α hα ↦ ?_
        have hinner :
            A.mapWordFun (fun β ↦ List.shufSum S.evalWord α β) v =
              A.mapWordFun (fun β ↦ S.evalWord α * S.evalWord β) v :=
          Matrix.mapWordFun_congr_length A v fun β hβ ↦ (hS.2 α β (by omega)).symm
        rw [hinner, Matrix.mapWordFun_const_mul, mul_comm]
    _ = A.mapWordFun S.evalWord v * A.mapWordFun S.evalWord u :=
        Matrix.mapWordFun_const_mul A (A.mapWordFun S.evalWord v) S.evalWord u
    _ = A.mapWordFun S.evalWord u * A.mapWordFun S.evalWord v :=
        mul_comm _ _

/-- Multiplicative submonoid $\mathcal{G}^{\le k}(R^\iota)$ of `TruncatedTensor R ι k` cut out by
Ree's shuffle relations over a commutative semiring `R`. -/
def shuffleSubmonoid (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    Submonoid (TruncatedTensor R ι k) where
  carrier := {S | S.HasShuffleRelations}
  one_mem' := hasShuffleRelations_one
  mul_mem' hS hT := hS.mul hT

/-- Definitional unfolding of `TruncatedTensor.shuffleSubmonoid R ι k`. -/
lemma shuffleSubmonoid_def (R : Type*) [CommSemiring R] (ι : Type*) (k : ℕ) :
    shuffleSubmonoid R ι k =
      { carrier := {S | S.HasShuffleRelations}
        one_mem' := hasShuffleRelations_one
        mul_mem' := fun hS hT ↦ hS.mul hT } := rfl

/-- Membership in `TruncatedTensor.shuffleSubmonoid R ι k` is equivalent to
`TruncatedTensor.HasShuffleRelations`. -/
@[simp, grind =]
lemma mem_shuffleSubmonoid_iff {R : Type*} [CommSemiring R] {ι : Type*} {k : ℕ}
    {S : TruncatedTensor R ι k} :
    S ∈ shuffleSubmonoid R ι k ↔ S.HasShuffleRelations := Iff.rfl

end SubmonoidClosure

/-! ### 5. Antipode closure, Ree's theorem, and unit subgroup -/

section ReeGroup

variable {R ι : Type*} [CommRing R] {k : ℕ}

/-- Over a commutative ring `R`, Ree's shuffle-relation locus is closed under the signed
word-reversal antipode `TruncatedTensor.antipode`. -/
theorem HasShuffleRelations.antipode {S : TruncatedTensor R ι k} (hS : S.HasShuffleRelations) :
    S.antipode.HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord] at hS ⊢
  refine ⟨by rw [evalWord_nil, levelZero_antipode, ← evalWord_nil, hS.1], fun u v huv ↦ ?_⟩
  have hu : u.length ≤ k := by omega
  have hv : v.length ≤ k := by omega
  have hshuf :
      List.shufSum S.antipode.evalWord u v =
        List.shufSum (fun z ↦ (-1 : R) ^ (u.length + v.length) * S.evalWord z.reverse) u v :=
    shufSum_congr_mem fun z hz ↦ by
      have hz_len := List.length_mem_shuffleWords hz
      rw [evalWord_antipode_of_length_le S (hz_len.trans_le huv), hz_len]
  rw [hshuf, List.shufSum_const_mul, List.shufSum_reverse,
    ← hS.2 u.reverse v.reverse (by simpa using huv),
    evalWord_antipode_of_length_le S hu, evalWord_antipode_of_length_le S hv, pow_add]
  ring

/-- Right antipode cancellation for elements satisfying Ree's shuffle relations:
`S * S.antipode = 1`. -/
theorem HasShuffleRelations.mul_antipode_eq_one {S : TruncatedTensor R ι k}
    (hS : S.HasShuffleRelations) :
    S * S.antipode = 1 := by
  have hS_ev := hasShuffleRelations_iff_evalWord.mp hS
  ext j u
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
    subst hj0
    have hu0 : u = Fin.elim0 := Subsingleton.elim _ _
    subst hu0
    rw [← levelZero_def, levelZero_mul, levelZero_antipode, hS.1, mul_one, coeff_one]
    simp
  · have hj_le : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    have hev : (S * S.antipode).evalWord (List.ofFn u) = (S * S.antipode).coeff j u :=
      evalWord_ofFn_of_le (S * S.antipode) hj_le u
    rw [coeff_one, ite_eq_right hj, ← hev]
    rcases hw : List.ofFn u with _ | ⟨a, w'⟩
    · have hlen := congrArg List.length hw
      simp [hj] at hlen
    · have hlen_le : (a :: w').length ≤ k := by
        have hlen := congrArg List.length hw
        simp only [List.length_ofFn, List.length_cons] at hlen ⊢
        omega
      rw [evalWord_mul_of_length_le S S.antipode hlen_le, List.wordConv_def]
      have hconv_eq :
          ((List.wordSplits (a :: w')).map fun p ↦ S.evalWord p.1 * S.antipode.evalWord p.2).sum =
            List.rightAntipodeSum S.evalWord [] (a :: w') := by
        rw [List.rightAntipodeSum_def]
        refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
        have hp_eq := List.append_eq_of_mem_wordSplits hp
        have hp_len : p.1.length + p.2.length = (a :: w').length := by
          simpa using congrArg List.length hp_eq
        rw [evalWord_antipode_of_length_le S (by omega), List.nil_append,
          ← hS_ev.2 p.1 p.2.reverse (by simpa using hp_len.trans_le hlen_le)]
        ring
      rw [hconv_eq, List.rightAntipodeSum_cons, List.nil_append,
        ← List.nil_append [a], List.rightAntipodeSum_append_singleton S.evalWord [] a w',
        List.shufSum_nil_left, List.shufSum_nil_left]
      simp only [List.length_cons, List.nil_append]
      ring

/-- Left antipode cancellation for elements satisfying Ree's shuffle relations:
`S.antipode * S = 1`. -/
theorem HasShuffleRelations.antipode_mul_eq_one {S : TruncatedTensor R ι k}
    (hS : S.HasShuffleRelations) :
    S.antipode * S = 1 := by
  have h := hS.antipode.mul_antipode_eq_one
  rwa [antipode_antipode] at h

/-- **Ree's theorem**: over a commutative ring `R`, every truncated tensor `S` satisfying Ree's
shuffle relations is antipode-invertible (`S.levelZero = 1`, `S * S.antipode = 1`, and
`S.antipode * S = 1`). -/
theorem HasShuffleRelations.isAntipodeInvertible {S : TruncatedTensor R ι k}
    (hS : S.HasShuffleRelations) :
    S.IsAntipodeInvertible :=
  ⟨hS.1, hS.mul_antipode_eq_one, hS.antipode_mul_eq_one⟩

end ReeGroup

section ShuffleUnits

/-- Step-`k` shuffle-relation unit subgroup
$\mathcal{G}^{\le k}_\times(R^\iota) \le (\mathrm{TruncatedTensor}\ R\ \iota\ k)^\times$ over a
commutative ring `R`, consisting of all units whose underlying truncated tensor satisfies Ree's
shuffle relations. -/
def shuffleUnitsSubgroup (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    Subgroup (TruncatedTensor R ι k)ˣ where
  carrier := {u | (u : TruncatedTensor R ι k).HasShuffleRelations}
  one_mem' := hasShuffleRelations_one
  mul_mem' hu hv := hu.mul hv
  inv_mem' {u} hu := by
    have hu_eq : u = hu.isAntipodeInvertible.toUnits := Units.ext rfl
    change ((u⁻¹ : (TruncatedTensor R ι k)ˣ) : TruncatedTensor R ι k).HasShuffleRelations
    rw [hu_eq, IsAntipodeInvertible.val_inv_toUnits]
    exact hu.antipode

/-- Definitional unfolding of `TruncatedTensor.shuffleUnitsSubgroup R ι k`. -/
lemma shuffleUnitsSubgroup_def (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    shuffleUnitsSubgroup R ι k =
      { carrier := {u | (u : TruncatedTensor R ι k).HasShuffleRelations}
        one_mem' := hasShuffleRelations_one
        mul_mem' := fun hu hv ↦ hu.mul hv
        inv_mem' := (shuffleUnitsSubgroup R ι k).inv_mem' } := rfl

variable {R ι : Type*} [CommRing R] {k : ℕ}

/-- Membership of a unit `u` in `TruncatedTensor.shuffleUnitsSubgroup R ι k` is equivalent to
`(u : TruncatedTensor R ι k).HasShuffleRelations`. -/
@[simp, grind =]
lemma mem_shuffleUnitsSubgroup_iff {u : (TruncatedTensor R ι k)ˣ} :
    u ∈ shuffleUnitsSubgroup R ι k ↔ (u : TruncatedTensor R ι k).HasShuffleRelations := Iff.rfl

/-- Canonical constructor packaging `S : TruncatedTensor R ι k` satisfying Ree's shuffle relations
as an element of the group `shuffleUnitsSubgroup R ι k`. -/
def HasShuffleRelations.toShuffleUnits {S : TruncatedTensor R ι k}
    (hS : S.HasShuffleRelations) :
    shuffleUnitsSubgroup R ι k :=
  ⟨hS.isAntipodeInvertible.toUnits, hS⟩

/-- Definitional unfolding of `TruncatedTensor.HasShuffleRelations.toShuffleUnits hS`. -/
lemma HasShuffleRelations.toShuffleUnits_def {S : TruncatedTensor R ι k}
    (hS : S.HasShuffleRelations) :
    hS.toShuffleUnits = ⟨hS.isAntipodeInvertible.toUnits, hS⟩ := rfl

/-- The underlying truncated tensor of `hS.toShuffleUnits` is `S`. -/
@[simp, grind =]
lemma HasShuffleRelations.coe_val_toShuffleUnits {S : TruncatedTensor R ι k}
    (hS : S.HasShuffleRelations) :
    ((hS.toShuffleUnits : (TruncatedTensor R ι k)ˣ) : TruncatedTensor R ι k) = S := rfl

/-- In `shuffleUnitsSubgroup R ι k`, the multiplicative inverse `u⁻¹` of any member `u` has
underlying truncated tensor equal to `(u : TruncatedTensor R ι k).antipode`. -/
theorem val_inv_mem_shuffleUnitsSubgroup {u : (TruncatedTensor R ι k)ˣ}
    (hu : u ∈ shuffleUnitsSubgroup R ι k) :
    ((u⁻¹ : (TruncatedTensor R ι k)ˣ) : TruncatedTensor R ι k) =
      (u : TruncatedTensor R ι k).antipode := by
  have hu_eq : u = hu.isAntipodeInvertible.toUnits := Units.ext rfl
  rw [hu_eq, IsAntipodeInvertible.val_inv_toUnits]
  rfl

end ShuffleUnits

end TruncatedTensor
