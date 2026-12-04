module

public import PaperLib.LinearAlgebra.TensorAlgebra.PrimitiveElements

/-!
# Dynkin Projection, Friedrichs' Theorem, and Ree's Lie–Group Bijection

This module completes the finite-alphabet Lie–group correspondence on `TruncatedTensor R ι k`:

1. **Dynkin bracketing projection and shuffle–unshuffle duality**: constructs the iterated
   left-to-right Lie bracketing of the level-`1` coordinate basis and proves via word
   unshuffle–shuffle duality that the Dynkin operator acts as multiplication by `m` on level-`m`
   primitive tensors.
2. **Friedrichs' theorem for finite alphabets (`mem_freeNilpotentLie_of_isPrimitive`,
   `freeNilpotentLie_eq_primitiveLieSubalgebra`)**: over any commutative `ℚ`-algebra `R` and
   finite alphabet `ι`, `freeNilpotentLie R ι k = primitiveLieSubalgebra R ι k`.
3. **Ree's exponential–logarithm Lie–group bijection (`freeNilpotentLieExpEquiv`,
   `freeNilpotentLieExpSubmonoidEquiv`)**: establishes the canonical bijections
   `freeNilpotentLie R ι k ≃ shuffleUnitsSubgroup R ι k` and
   `freeNilpotentLie R ι k ≃ shuffleSubmonoid R ι k`, together with identity, inversion, BCH
   multiplication, and Tucker equivariance.
4. **Concrete rational witnesses on `Fin 2`**: proves
   `IsNilpotent.log reeWitnessRat ∈ freeNilpotentLie ℚ (Fin 2) 2`, strict containment beyond
   level `1`, non-abelianness `⁅inclLinearMap e₀, inclLinearMap e₁⁆ ≠ 0`, and nontrivial BCH
   deviation from addition.

## Main declarations

- `TruncatedTensor.mem_freeNilpotentLie_of_isPrimitive`,
  `TruncatedTensor.mem_freeNilpotentLie_iff_isPrimitive`,
  `TruncatedTensor.freeNilpotentLie_eq_primitiveLieSubalgebra`,
  `TruncatedTensor.hasShuffleRelations_exp_iff_mem_freeNilpotentLie`,
  `TruncatedTensor.log_mem_freeNilpotentLie_iff_hasShuffleRelations`,
  `TruncatedTensor.log_mem_freeNilpotentLie_of_mem_shuffleUnitsSubgroup`.
- `TruncatedTensor.freeNilpotentLieExpEquiv`, `TruncatedTensor.freeNilpotentLieExpEquiv_def`,
  `TruncatedTensor.freeNilpotentLieExpEquiv_apply_coe`,
  `TruncatedTensor.freeNilpotentLieExpEquiv_symm_apply_coe`,
  `TruncatedTensor.freeNilpotentLieExpEquiv_zero`,
  `TruncatedTensor.freeNilpotentLieExpEquiv_neg`,
  `TruncatedTensor.freeNilpotentLieExpEquiv_symm_mul`,
  `TruncatedTensor.tuckerCongr_freeNilpotentLieExpEquiv`.
- `TruncatedTensor.freeNilpotentLieExpSubmonoidEquiv`,
  `TruncatedTensor.freeNilpotentLieExpSubmonoidEquiv_def`,
  `TruncatedTensor.freeNilpotentLieExpSubmonoidEquiv_apply_coe`,
  `TruncatedTensor.freeNilpotentLieExpSubmonoidEquiv_symm_apply_coe`.
- `TruncatedTensor.log_reeWitnessRat_mem_freeNilpotentLie`,
  `TruncatedTensor.log_reeWitnessRat_not_mem_range_inclLinearMap`,
  `TruncatedTensor.commutator_inclLinearMap_ne_zero`,
  `TruncatedTensor.bch_witness_mem_freeNilpotentLie_and_ne_add`.
-/

@[expose] public section

namespace TruncatedTensor

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Dynkin bracketing projection and Friedrichs' theorem -/

section DynkinFriedrichs

private noncomputable abbrev ratAlg' (R ι : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    Algebra ℚ (TruncatedTensor R ι k) :=
  Algebra.ofModule
    (fun q X Y ↦ by ext j w; simp [coeff_mul, Finset.smul_sum, smul_mul_assoc])
    (fun q X Y ↦ by ext j w; simp [coeff_mul, Finset.smul_sum, Algebra.mul_smul_comm])

private noncomputable def basisVec (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]
    (k : ℕ) (i : ι) : TruncatedTensor R ι k :=
  inclLinearMap R ι k (Pi.single i (1 : R))

private noncomputable def basisWord (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]
    (k : ℕ) (w : List ι) : TruncatedTensor R ι k :=
  (w.map (basisVec R ι k)).prod

private noncomputable def dynkinAux {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    (X : TruncatedTensor R ι k) : List ι → TruncatedTensor R ι k
  | [] => X
  | b :: w => dynkinAux (X * basisVec R ι k b - basisVec R ι k b * X) w

private noncomputable def dynkinBracket (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]
    (k : ℕ) : List ι → TruncatedTensor R ι k
  | [] => 0
  | a :: w => dynkinAux (basisVec R ι k a) w

private def listUnshuffles {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | b :: w =>
      (listUnshuffles w).map (fun p ↦ (b :: p.1, p.2)) ++
        (listUnshuffles w).map (fun p ↦ (p.1, b :: p.2))

private lemma length_mem_listUnshuffles {α : Type*} :
    ∀ (L : List α) (q : List α × List α),
      q ∈ listUnshuffles L → q.1.length + q.2.length = L.length
  | [], q, hq => by simp [listUnshuffles] at hq; simp [hq]
  | b :: L, q, hq => by
    rw [listUnshuffles, List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩ <;>
      have := length_mem_listUnshuffles L q' hq' <;> simp <;> omega

private lemma basisVec_mem_freeNilpotentLie {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    (i : ι) : basisVec R ι k i ∈ freeNilpotentLie R ι k :=
  inclLinearMap_mem_freeNilpotentLie _

private lemma dynkinAux_mem_freeNilpotentLie {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ freeNilpotentLie R ι k) (w : List ι) :
    dynkinAux X w ∈ freeNilpotentLie R ι k := by
  induction w generalizing X with
  | nil => exact hX
  | cons b w ih =>
    rw [dynkinAux, ← LieRing.of_associative_ring_bracket]
    exact ih ((freeNilpotentLie R ι k).lie_mem hX (basisVec_mem_freeNilpotentLie b))

private lemma dynkinBracket_mem_freeNilpotentLie {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    (w : List ι) : dynkinBracket R ι k w ∈ freeNilpotentLie R ι k := by
  cases w with
  | nil => exact (freeNilpotentLie R ι k).zero_mem
  | cons a w => exact dynkinAux_mem_freeNilpotentLie (basisVec_mem_freeNilpotentLie a) w

private lemma basisWord_evalWord {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    {w z : List ι} (hw : w.length ≤ k) :
    (basisWord R ι k w).evalWord z = if z = w then 1 else 0 := by
  by_cases hzk : z.length ≤ k
  · have hof : basisWord R ι k w =
        ofTensorAlgebra R ι k
          (List.ofFn fun u : Fin w.length ↦
            TensorAlgebra.ι R (Pi.single w[u.val] (1 : R))).prod := by
      rw [basisWord]
      have hmap : w.map (basisVec R ι k) =
          (List.ofFn fun u : Fin w.length ↦
            TensorAlgebra.ι R (Pi.single w[u.val] (1 : R))).map
              (ofTensorAlgebra R ι k) := by
        rw [List.map_ofFn]
        refine List.ext_get (by simp) fun i hi1 hi2 ↦ ?_
        simp [basisVec, ofTensorAlgebra_ι]
      rw [hmap, ← map_list_prod]
    rw [hof, evalWord_of_length_le _ hzk, coeff_ofTensorAlgebra_ofFn_ι_prod]
    by_cases hlen : z.length = w.length
    · simp only [hlen, ↓reduceDIte]
      by_cases hzw : z = w
      · subst hzw
        simp only [↓reduceIte]
        exact Finset.prod_eq_one fun u _ ↦ by simp
      · simp only [hzw, ↓reduceIte]
        have hex : ∃ u : Fin w.length, z[u.val] ≠ w[u.val] := by
          by_contra hall
          push Not at hall
          apply hzw
          exact List.ext_get hlen fun i hi1 hi2 ↦ hall ⟨i, hi2⟩
        rcases hex with ⟨u, hu⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.cast hlen.symm u)) ?_
        simp [hu]
    · have hne : z ≠ w := fun h ↦ hlen (congrArg List.length h)
      simp [hlen, hne]
  · have hne : z ≠ w := fun h ↦ hzk (h ▸ hw)
    rw [evalWord_of_lt_length _ (Nat.lt_of_not_ge hzk)]
    split_ifs with h
    · exact absurd h hne
    · rfl

private lemma dynkinAux_sub {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    (X Y : TruncatedTensor R ι k) (w : List ι) :
    dynkinAux (X - Y) w = dynkinAux X w - dynkinAux Y w := by
  induction w generalizing X Y with
  | nil => rfl
  | cons b w ih =>
    rw [dynkinAux, dynkinAux, dynkinAux, sub_mul, mul_sub]
    have h : (X * basisVec R ι k b - Y * basisVec R ι k b) -
        (basisVec R ι k b * X - basisVec R ι k b * Y) =
        (X * basisVec R ι k b - basisVec R ι k b * X) -
        (Y * basisVec R ι k b - basisVec R ι k b * Y) := by abel
    rw [h, ih]

private lemma neg_list_sum_map {α M : Type*} [AddCommGroup M] (L : List α) (f : α → M) :
    -(L.map f).sum = (L.map fun x ↦ -f x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, add_comm]

private lemma dynkinAux_basisWord {R ι : Type*} [CommRing R] [DecidableEq ι] {k : ℕ}
    (u w : List ι) :
    dynkinAux (basisWord R ι k u) w =
      ((listUnshuffles w).map fun p ↦
        (-1 : R) ^ p.1.length • basisWord R ι k (p.1.reverse ++ u ++ p.2)).sum := by
  induction w generalizing u with
  | nil => simp [dynkinAux, listUnshuffles]
  | cons b w ih =>
    have hm1 : basisWord R ι k u * basisVec R ι k b = basisWord R ι k (u ++ [b]) := by
      simp [basisWord]
    have hm2 : basisVec R ι k b * basisWord R ι k u = basisWord R ι k (b :: u) := by
      simp [basisWord]
    rw [dynkinAux, hm1, hm2, dynkinAux_sub, ih (u ++ [b]), ih (b :: u), listUnshuffles,
      List.map_append, List.sum_append, List.map_map, List.map_map, sub_eq_add_neg, add_comm]
    congr 1
    · rw [neg_list_sum_map]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp [pow_succ, neg_smul]
    · refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp [List.append_assoc]

private def finConsEquiv {ι : Type*} (n : ℕ) : (ι × (Fin n → ι)) ≃ (Fin (n + 1) → ι) where
  toFun p := Fin.cases p.1 p.2
  invFun w := (w 0, fun i ↦ w i.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun i ↦ by cases i using Fin.cases <;> rfl

private lemma list_ofFn_finConsEquiv {ι : Type*} {n : ℕ} (b : ι) (w' : Fin n → ι) :
    List.ofFn (finConsEquiv n (b, w')) = b :: List.ofFn w' := by
  simp [finConsEquiv, List.ofFn_succ]

private lemma sum_listUnshuffles_eq_shufSum {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] :
    ∀ (n : ℕ) (f : List ι → R) (I J : List ι),
      (∑ w' : Fin n → ι,
        ((listUnshuffles (List.ofFn w')).map
          (fun p ↦ if p = (I, J) then f (List.ofFn w') else 0)).sum) =
        if I.length + J.length = n then List.shufSum f I J else 0
  | 0, f, I, J => by
    have h0 : ∀ w' : Fin 0 → ι, w' = Fin.elim0 := fun w' ↦ Subsingleton.elim w' Fin.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun w' hw ↦ absurd (h0 w') hw)]
    simp only [List.ofFn_zero, listUnshuffles, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rcases I with _ | ⟨a, I'⟩ <;> rcases J with _ | ⟨b, J'⟩ <;> simp
  | n + 1, f, I, J => by
    rw [← (finConsEquiv n).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (b : ι) (w' : Fin n → ι),
        ((listUnshuffles (List.ofFn (finConsEquiv n (b, w')))).map
          (fun p ↦ if p = (I, J) then f (List.ofFn (finConsEquiv n (b, w'))) else 0)).sum =
        ((listUnshuffles (List.ofFn w')).map
          (fun p ↦ if (b :: p.1, p.2) = (I, J) then f (b :: List.ofFn w') else 0)).sum +
        ((listUnshuffles (List.ofFn w')).map
          (fun p ↦ if (p.1, b :: p.2) = (I, J) then f (b :: List.ofFn w') else 0)).sum := by
      intro b w'
      rw [list_ofFn_finConsEquiv, listUnshuffles, List.map_append, List.sum_append,
        List.map_map, List.map_map]
      rfl
    simp_rw [hstep, Finset.sum_add_distrib]
    have ihA : (∑ b : ι, ∑ w' : Fin n → ι,
        ((listUnshuffles (List.ofFn w')).map
          (fun p ↦ if (b :: p.1, p.2) = (I, J) then f (b :: List.ofFn w') else 0)).sum) =
        match I with
        | [] => 0
        | a :: I' =>
          if I'.length + J.length = n then List.shufSum (fun u ↦ f (a :: u)) I' J else 0 := by
      cases I with
      | nil =>
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun w' _ ↦ ?_
        exact List.sum_eq_zero fun x hx ↦ by
          rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩; simp
      | cons a I' =>
        dsimp only
        rw [Finset.sum_eq_single a]
        · rw [← sum_listUnshuffles_eq_shufSum n (fun u ↦ f (a :: u)) I' J]
          refine Finset.sum_congr rfl fun w' _ ↦ congrArg List.sum ?_
          refine List.map_congr_left fun p _ ↦ ?_
          simp [Prod.ext_iff]
        · intro b _ hb
          refine Finset.sum_eq_zero fun w' _ ↦ List.sum_eq_zero fun x hx ↦ ?_
          rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩
          simp [Prod.ext_iff, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    have ihB : (∑ b : ι, ∑ w' : Fin n → ι,
        ((listUnshuffles (List.ofFn w')).map
          (fun p ↦ if (p.1, b :: p.2) = (I, J) then f (b :: List.ofFn w') else 0)).sum) =
        match J with
        | [] => 0
        | c :: J' =>
          if I.length + J'.length = n then List.shufSum (fun u ↦ f (c :: u)) I J' else 0 := by
      cases J with
      | nil =>
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun w' _ ↦ ?_
        exact List.sum_eq_zero fun x hx ↦ by
          rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩; simp
      | cons c J' =>
        dsimp only
        rw [Finset.sum_eq_single c]
        · rw [← sum_listUnshuffles_eq_shufSum n (fun u ↦ f (c :: u)) I J']
          refine Finset.sum_congr rfl fun w' _ ↦ congrArg List.sum ?_
          refine List.map_congr_left fun p _ ↦ ?_
          simp [Prod.ext_iff]
        · intro b _ hb
          refine Finset.sum_eq_zero fun w' _ ↦ List.sum_eq_zero fun x hx ↦ ?_
          rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩
          simp [Prod.ext_iff, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [ihA, ihB]
    rcases I with _ | ⟨a, I'⟩ <;> rcases J with _ | ⟨c, J'⟩
    · simp
    · simp only [List.length_nil, Nat.zero_add, List.length_cons, Nat.add_right_cancel_iff]
      split_ifs <;> simp [List.shufSum_nil_left]
    · simp only [List.length_cons, List.length_nil, add_zero, Nat.add_right_cancel_iff]
      split_ifs <;> simp [List.shufSum_nil_right]
    · simp only [List.length_cons]
      have hiff1 : I'.length + (J'.length + 1) = n ↔
          (I'.length + 1) + (J'.length + 1) = n + 1 := by omega
      have hiff2 : (I'.length + 1) + J'.length = n ↔
          (I'.length + 1) + (J'.length + 1) = n + 1 := by omega
      by_cases hlen : (I'.length + 1) + (J'.length + 1) = n + 1
      · simp [hiff1.mpr hlen, hiff2.mpr hlen, hlen, List.shufSum_cons_cons]
      · split_ifs <;>
          first
          | exact absurd (hiff1.mp ‹_›) hlen
          | exact absurd (hiff2.mp ‹_›) hlen
          | simp

private lemma sum_shufSum_dynkin_eq_nsmul {R ι : Type*} [CommRing R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) (z : List ι) (hzm : 1 ≤ z.length)
    (hzk : z.length ≤ k) :
    ∑ r : Fin z.length, (-1 : R) ^ r.val *
        List.shufSum (fun u ↦ X.evalWord (z[r.val] :: u))
          (z.take r.val).reverse (z.drop (r.val + 1)) =
      (z.length : R) * X.evalWord z := by
  let D : ℕ → R := fun r ↦ if hr : r < z.length then
    (-1 : R) ^ r * List.shufSum (fun u ↦ X.evalWord (z[r] :: u))
      (z.take r).reverse (z.drop (r + 1)) else 0
  have hD_eq : ∀ r : ℕ, r + 1 < z.length → D r = D (r + 1) := by
    intro r hr
    have hr_lt : r < z.length := by omega
    have htake : (z.take (r + 1)).reverse = z[r] :: (z.take r).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hdrop : z.drop (r + 1) = z[r + 1] :: z.drop (r + 2) :=
      (List.cons_getElem_drop_succ (h := hr)).symm
    have hvan : List.shufSum X.evalWord (z.take (r + 1)).reverse (z.drop (r + 1)) = 0 := by
      have hne1 : (z.take (r + 1)).reverse ≠ [] := by rw [htake]; simp
      have hne2 : z.drop (r + 1) ≠ [] := by rw [hdrop]; exact List.cons_ne_nil _ _
      refine hX.2 _ _ hne1 hne2 ?_
      simp only [List.length_reverse, List.length_take, List.length_drop]; omega
    rw [htake, hdrop, List.shufSum_cons_cons] at hvan
    have hDr : D r = (-1 : R) ^ r *
        List.shufSum (fun u ↦ X.evalWord (z[r] :: u))
          (z.take r).reverse (z[r + 1] :: z.drop (r + 2)) := by
      simp only [D, hr_lt, ↓reduceDIte, hdrop]
    have hDr1 : D (r + 1) = (-1 : R) ^ (r + 1) *
        List.shufSum (fun u ↦ X.evalWord (z[r + 1] :: u))
          (z[r] :: (z.take r).reverse) (z.drop (r + 2)) := by
      simp only [D, hr, ↓reduceDIte, htake]
    rw [hDr, hDr1, pow_succ]
    have hadd := congrArg ((-1 : R) ^ r * ·) hvan
    rw [mul_add, mul_zero] at hadd
    calc
      (-1 : R) ^ r * List.shufSum (fun u ↦ X.evalWord (z[r] :: u))
          (z.take r).reverse (z[r + 1] :: z.drop (r + 2))
        = -((-1 : R) ^ r * List.shufSum (fun u ↦ X.evalWord (z[r + 1] :: u))
            (z[r] :: (z.take r).reverse) (z.drop (r + 2))) := eq_neg_of_add_eq_zero_left hadd
      _ = (-1 : R) ^ r * (-1 : R) * List.shufSum (fun u ↦ X.evalWord (z[r + 1] :: u))
            (z[r] :: (z.take r).reverse) (z.drop (r + 2)) := by ring
  have hD0 : D 0 = X.evalWord z := by
    simp only [D, show (0 : ℕ) < z.length by omega, ↓reduceDIte, pow_zero, one_mul,
      List.take_zero, List.reverse_nil, zero_add, List.shufSum_nil_left,
      List.cons_getElem_drop_succ, List.drop_zero]
  have hD_const : ∀ r : ℕ, r < z.length → D r = X.evalWord z := by
    intro r
    induction r with
    | zero => intro _; exact hD0
    | succ r ih => intro hr; rw [← hD_eq r hr]; exact ih (by omega)
  have hterm : ∀ r : Fin z.length,
      (-1 : R) ^ r.val * List.shufSum (fun u ↦ X.evalWord (z[r.val] :: u))
        (z.take r.val).reverse (z.drop (r.val + 1)) = X.evalWord z := by
    intro r
    have hDr : D r.val = (-1 : R) ^ r.val *
        List.shufSum (fun u ↦ X.evalWord (z[r.val] :: u))
          (z.take r.val).reverse (z.drop (r.val + 1)) := by
      simp only [D, r.isLt, ↓reduceDIte]
    rw [← hDr, hD_const r.val r.isLt]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma list_sum_map_fin_sum {α M : Type*} [AddCommMonoid M] (n : ℕ)
    (L : List α) (f : α → Fin n → M) :
    (L.map fun x ↦ ∑ r : Fin n, f x r).sum = ∑ r : Fin n, (L.map fun x ↦ f x r).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, Finset.sum_add_distrib]

private lemma mul_list_sum_map {α R : Type*} [NonUnitalNonAssocSemiring R] (c : R)
    (L : List α) (f : α → R) :
    c * (L.map f).sum = (L.map fun x ↦ c * f x).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma list_split_eq_ofFn_iff {ι : Type*} {m : ℕ} (z : Fin m → ι)
    {p : List ι × List ι} (hp : p.1.length + p.2.length = m - 1) (a : ι) :
    p.1.reverse ++ [a] ++ p.2 = List.ofFn z ↔
      ∃ r : Fin m,
        p = (((List.ofFn z).take r.val).reverse, (List.ofFn z).drop (r.val + 1)) ∧
          a = (List.ofFn z)[r.val]'(by simp [r.isLt]) := by
  constructor
  · intro heq
    have hm : 0 < m := by
      have := congrArg List.length heq
      simp at this
      omega
    have hr0 : p.1.length < m := by omega
    let r0 : Fin m := ⟨p.1.length, hr0⟩
    refine ⟨r0, Prod.ext ?_ ?_, ?_⟩
    · have htake := congrArg (List.take p.1.length) heq
      rw [List.append_assoc, List.take_left' (by simp)] at htake
      rw [← List.reverse_reverse p.1, htake]
    · have hdrop := congrArg (List.drop (p.1.length + 1)) heq
      have hlen1 : (p.1.reverse ++ [a]).length = p.1.length + 1 := by simp
      rw [List.drop_left' hlen1] at hdrop
      exact hdrop
    · have hget := congrArg (fun l : List ι ↦ l[p.1.length]?) heq
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_reverse,
        Nat.sub_self, List.singleton_append, List.getElem?_cons_zero,
        List.getElem?_eq_getElem (by simp; omega)] at hget
      exact Option.some.inj hget
  · rintro ⟨r, hp_eq, ha⟩
    rw [hp_eq, ha]
    simp only [List.reverse_reverse]
    have hlen_r : r.val < (List.ofFn z).length := by simp [r.isLt]
    have h1 : (List.ofFn z).take r.val ++
        (List.ofFn z)[r.val]'hlen_r :: (List.ofFn z).drop (r.val + 1) =
        List.ofFn z := by
      rw [List.cons_getElem_drop_succ (h := hlen_r), List.take_append_drop]
    simpa [List.append_assoc] using h1

/-- **Friedrichs' theorem for finite alphabets**: over a commutative `ℚ`-algebra `R` and a finite
alphabet `ι`, every primitive tensor belongs to `TruncatedTensor.freeNilpotentLie R ι k`. -/
theorem mem_freeNilpotentLie_of_isPrimitive {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    X ∈ freeNilpotentLie R ι k := by
  classical
  let _ := Fintype.ofFinite ι
  let levelPart : ℕ → TruncatedTensor R ι k := fun m ↦
    ⟨fun j w ↦ if j.val = m then X.coeff j w else 0⟩
  have hdecomp : X = ∑ m ∈ Finset.Ico 1 (k + 1), levelPart m := by
    ext j w
    rw [coeff_sum]
    by_cases hj0 : j.val = 0
    · have hj0' : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj0
      subst hj0'
      have hw0 : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
      subst hw0
      rw [← levelZero_def, hX.1]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      change (if (0 : ℕ) = m then _ else 0) = 0
      simp [show 0 ≠ m by omega]
    · have hj_mem : j.val ∈ Finset.Ico 1 (k + 1) := Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
      symm
      rw [Finset.sum_eq_single j.val]
      · simp [levelPart]
      · intro m _ hm
        change (if j.val = m then _ else 0) = 0
        simp [Ne.symm hm]
      · intro h; exact absurd hj_mem h
  rw [hdecomp]
  refine (freeNilpotentLie R ι k).sum_mem fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
  let θ : TruncatedTensor R ι k :=
    ∑ w : Fin m → ι, X.coeff ⟨m, Nat.lt_succ_of_le hmk⟩ w • dynkinBracket R ι k (List.ofFn w)
  have hθ_mem : θ ∈ freeNilpotentLie R ι k :=
    (freeNilpotentLie R ι k).sum_mem fun w _ ↦
      (freeNilpotentLie R ι k).smul_mem _ (dynkinBracket_mem_freeNilpotentLie _)
  let eW : (ι × (Fin (m - 1) → ι)) ≃ (Fin m → ι) :=
    { toFun := fun p i ↦ Fin.cases p.1 p.2 ⟨i.val, by omega⟩
      invFun := fun w ↦ (w ⟨0, by omega⟩, fun i ↦ w ⟨i.val + 1, by omega⟩)
      left_inv := fun ⟨a, w'⟩ ↦ Prod.ext rfl (funext fun i ↦ rfl)
      right_inv := fun w ↦ funext fun ⟨i, hi⟩ ↦ by
        cases i with
        | zero => rfl
        | succ i => rfl }
  have heW_list : ∀ a (w' : Fin (m - 1) → ι), List.ofFn (eW (a, w')) = a :: List.ofFn w' := by
    intro a w'
    refine List.ext_get (by simp; omega) fun i hi1 hi2 ↦ ?_
    cases i with
    | zero => simp [eW]
    | succ i => simp [eW]
  have hcoeff_list_sum : ∀ (L : List (TruncatedTensor R ι k)) (j' : Fin (k + 1))
      (z' : Fin j'.val → ι), L.sum.coeff j' z' = (L.map fun T ↦ T.coeff j' z').sum := by
    intro L j' z'
    induction L with
    | nil => simp
    | cons T Ts ih => simp [ih]
  have hθ_eq : θ = (m : ℚ) • levelPart m := by
    let _ := ratAlg' R ι k
    ext j z
    rcases j with ⟨jv, hjv⟩
    by_cases hjm : jv = m
    · subst hjm
      have hj_le : jv ≤ k := hmk
      rw [coeff_smul, ← evalWord_ofFn_of_le θ hj_le z,
        ← evalWord_ofFn_of_le (levelPart jv) hj_le z]
      have hθ_eval : θ.evalWord (List.ofFn z) =
          ∑ w : Fin jv → ι, X.coeff ⟨jv, hjv⟩ w *
            (dynkinBracket R ι k (List.ofFn w)).evalWord (List.ofFn z) := by
        rw [evalWord_ofFn_of_le θ hj_le z]
        simp only [θ, coeff_sum, coeff_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← evalWord_ofFn_of_le (dynkinBracket R ι k (List.ofFn w)) hj_le z]
      have hbr_eval : ∀ (a : ι) (w' : Fin (jv - 1) → ι),
          (dynkinBracket R ι k (List.ofFn (eW (a, w')))).evalWord (List.ofFn z) =
            ((listUnshuffles (List.ofFn w')).map fun p ↦
              if p.1.reverse ++ [a] ++ p.2 = List.ofFn z
                then (-1 : R) ^ p.1.length else 0).sum := by
        intro a w'
        rw [heW_list, dynkinBracket,
          ← show basisWord R ι k [a] = basisVec R ι k a by simp [basisWord],
          dynkinAux_basisWord, evalWord_ofFn_of_le _ hj_le z, hcoeff_list_sum]
        simp only [List.map_map, Function.comp_def, coeff_smul, smul_eq_mul]
        refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
        have hlen_p : (p.1.reverse ++ [a] ++ p.2).length = jv := by
          have := length_mem_listUnshuffles (List.ofFn w') p hp
          simp only [List.length_append, List.length_reverse, List.length_singleton,
            List.length_ofFn] at this ⊢
          omega
        rw [← evalWord_ofFn_of_le _ hj_le z, basisWord_evalWord (by omega)]
        by_cases heq : p.1.reverse ++ [a] ++ p.2 = List.ofFn z
        · simp [heq, mul_one]
        · split_ifs with h1
          · exact absurd h1.symm heq
          · simp
      have hsplit_term : ∀ (a : ι) (w' : Fin (jv - 1) → ι),
          X.coeff ⟨jv, hjv⟩ (eW (a, w')) *
              (dynkinBracket R ι k (List.ofFn (eW (a, w')))).evalWord (List.ofFn z) =
            ∑ r : Fin jv,
              ((listUnshuffles (List.ofFn w')).map fun p ↦
                if a = (List.ofFn z)[r.val]'(by simp [r.isLt]) ∧
                    p = (((List.ofFn z).take r.val).reverse, (List.ofFn z).drop (r.val + 1)) then
                  (-1 : R) ^ r.val * X.evalWord (a :: List.ofFn w')
                else 0).sum := by
        intro a w'
        rw [hbr_eval a w', ← evalWord_ofFn_of_le X hj_le (eW (a, w')), heW_list,
          mul_list_sum_map, ← list_sum_map_fin_sum]
        refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
        have hplen : p.1.length + p.2.length = jv - 1 := by
          simpa using length_mem_listUnshuffles (List.ofFn w') p hp
        have hiff := list_split_eq_ofFn_iff z hplen a
        by_cases heq : p.1.reverse ++ [a] ++ p.2 = List.ofFn z
        · simp only [heq, ↓reduceIte]
          rcases hiff.mp heq with ⟨r0, hp_eq, ha⟩
          symm
          rw [Finset.sum_eq_single r0]
          · simp [ha, hp_eq, mul_comm]
          · intro r _ hrr0
            have hne : ¬(a = (List.ofFn z)[r.val]'(by simp [r.isLt]) ∧
                p = (((List.ofFn z).take r.val).reverse, (List.ofFn z).drop (r.val + 1))) := by
              rintro ⟨_, h⟩
              have := congrArg (fun q : List ι × List ι ↦ q.1.length) h
              simp only [List.length_reverse, List.length_take, List.length_ofFn] at this
              have hlen_p1 : p.1.length = r0.val := by
                have := congrArg (fun q : List ι × List ι ↦ q.1.length) hp_eq
                simpa [List.length_take, Nat.le_of_lt r0.isLt] using this
              exact hrr0 (Fin.ext (by omega))
            split_ifs with h
            · exact absurd h hne
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [heq, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : ¬(a = (List.ofFn z)[r.val]'(by simp [r.isLt]) ∧
              p = (((List.ofFn z).take r.val).reverse, (List.ofFn z).drop (r.val + 1))) :=
            fun hcond ↦ heq (hiff.mpr ⟨r, hcond.2, hcond.1⟩)
          split_ifs with h
          · exact absurd h hne
          · rfl
      rw [hθ_eval, ← eW.sum_comp, Fintype.sum_prod_type]
      simp_rw [hsplit_term]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      have hcoll : ∀ r : Fin jv,
          (∑ a : ι, ∑ w' : Fin (jv - 1) → ι,
            ((listUnshuffles (List.ofFn w')).map fun p ↦
              if a = (List.ofFn z)[r.val]'(by simp [r.isLt]) ∧
                  p = (((List.ofFn z).take r.val).reverse, (List.ofFn z).drop (r.val + 1)) then
                (-1 : R) ^ r.val * X.evalWord (a :: List.ofFn w')
              else 0).sum) =
          (-1 : R) ^ r.val *
            List.shufSum (fun u ↦ X.evalWord ((List.ofFn z)[r.val]'(by simp [r.isLt]) :: u))
              ((List.ofFn z).take r.val).reverse ((List.ofFn z).drop (r.val + 1)) := by
        intro r
        rw [Finset.sum_eq_single ((List.ofFn z)[r.val]'(by simp [r.isLt]))]
        · have hlen_sum : ((List.ofFn z).take r.val).reverse.length +
              ((List.ofFn z).drop (r.val + 1)).length = jv - 1 := by
            simp only [List.length_reverse, List.length_take, List.length_drop, List.length_ofFn]
            omega
          have hshuf := sum_listUnshuffles_eq_shufSum (jv - 1)
            (fun u ↦ (-1 : R) ^ r.val * X.evalWord ((List.ofFn z)[r.val]'(by simp [r.isLt]) :: u))
            ((List.ofFn z).take r.val).reverse ((List.ofFn z).drop (r.val + 1))
          simp only [hlen_sum, ↓reduceIte] at hshuf
          simp_rw [← smul_eq_mul] at hshuf ⊢
          rw [List.shufSum_smul] at hshuf
          rw [← hshuf]
          refine Finset.sum_congr rfl fun w' _ ↦
            congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
          simp only [true_and]
        · intro a _ ha
          refine Finset.sum_eq_zero fun w' _ ↦ List.sum_eq_zero fun x hx ↦ ?_
          rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩
          split_ifs with h
          · exact absurd h.1 ha
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun r _ ↦ hcoll r]
      have hfin_eq :
          ∑ r : Fin jv, (-1 : R) ^ r.val *
            List.shufSum (fun u ↦ X.evalWord ((List.ofFn z)[r.val]'(by simp [r.isLt]) :: u))
              ((List.ofFn z).take r.val).reverse ((List.ofFn z).drop (r.val + 1)) =
          ∑ r : Fin (List.ofFn z).length, (-1 : R) ^ r.val *
            List.shufSum (fun u ↦ X.evalWord ((List.ofFn z)[r.val] :: u))
              ((List.ofFn z).take r.val).reverse ((List.ofFn z).drop (r.val + 1)) := by
        let eFin : Fin jv ≃ Fin (List.ofFn z).length := finCongr List.length_ofFn.symm
        rw [← eFin.sum_comp]
        rfl
      rw [hfin_eq, sum_shufSum_dynkin_eq_nsmul hX (List.ofFn z) (by simp; omega) (by simp [hmk]),
        List.length_ofFn, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
        evalWord_ofFn_of_le X hj_le z, evalWord_ofFn_of_le (levelPart jv) hj_le z]
      simp [levelPart]
    · have hzero : θ.coeff ⟨jv, hjv⟩ z = 0 := by
        simp only [θ, coeff_sum, coeff_smul, smul_eq_mul]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rcases eW.surjective w with ⟨⟨a, w'⟩, rfl⟩
        have hbr0 : (dynkinBracket R ι k (List.ofFn (eW (a, w')))).coeff ⟨jv, hjv⟩ z = 0 := by
          rw [heW_list, dynkinBracket,
            ← show basisWord R ι k [a] = basisVec R ι k a by simp [basisWord],
            dynkinAux_basisWord, hcoeff_list_sum, List.map_map]
          refine List.sum_eq_zero fun x hx ↦ ?_
          rw [List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩
          rw [Function.comp_apply, coeff_smul, smul_eq_mul]
          have hlen_p : (p.1.reverse ++ [a] ++ p.2).length = m := by
            have := length_mem_listUnshuffles (List.ofFn w') p hp
            simp only [List.length_append, List.length_reverse, List.length_singleton,
              List.length_ofFn] at this ⊢
            omega
          have hj_le : jv ≤ k := Nat.le_of_lt_succ hjv
          have hne_pw : List.ofFn z ≠ p.1.reverse ++ [a] ++ p.2 := fun h ↦ by
            have hl := congrArg List.length h
            simp only [List.length_ofFn] at hl
            exact hjm (hl.trans hlen_p)
          rw [← evalWord_ofFn_of_le _ hj_le z, basisWord_evalWord (by omega)]
          split_ifs with h
          · exact absurd h hne_pw
          · simp
        rw [hbr0, mul_zero]
      rw [hzero, coeff_smul]
      change _ = (m : ℚ) • (if jv = m then _ else 0)
      simp [hjm]
  have hpart_mem : levelPart m ∈ freeNilpotentLie R ι k := by
    let _ := ratAlg' R ι k
    have hsmul : ((m : ℚ)⁻¹) • θ = levelPart m := by
      rw [hθ_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [← hsmul]
    exact ((freeNilpotentLie R ι k).toSubmodule.restrictScalars ℚ).smul_mem _ hθ_mem
  exact hpart_mem

/-- Over a commutative `ℚ`-algebra `R` and a finite alphabet `ι`, a truncated tensor belongs to
`freeNilpotentLie R ι k` if and only if it is primitive. -/
theorem mem_freeNilpotentLie_iff_isPrimitive {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} {X : TruncatedTensor R ι k} :
    X ∈ freeNilpotentLie R ι k ↔ X.IsPrimitive :=
  ⟨isPrimitive_of_mem_freeNilpotentLie, mem_freeNilpotentLie_of_isPrimitive⟩

/-- **Friedrichs' theorem**: over a commutative `ℚ`-algebra `R` and a finite alphabet `ι`,
`freeNilpotentLie R ι k` coincides with `primitiveLieSubalgebra R ι k`. -/
theorem freeNilpotentLie_eq_primitiveLieSubalgebra (R : Type*) [CommRing R] [Algebra ℚ R]
    (ι : Type*) [Finite ι] (k : ℕ) :
    freeNilpotentLie R ι k = primitiveLieSubalgebra R ι k := by
  ext X
  exact mem_freeNilpotentLie_iff_isPrimitive

end DynkinFriedrichs

/-! ### 2. Ree's exponential–logarithm bijection -/

section ReeBijection

/-- Over a commutative `ℚ`-algebra `R` and a finite alphabet `ι`, an element
`X ∈ augIdeal R ι k` exponentiates into Ree's shuffle locus iff `X ∈ freeNilpotentLie R ι k`. -/
theorem hasShuffleRelations_exp_iff_mem_freeNilpotentLie {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Finite ι] {k : ℕ} {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    (IsNilpotent.exp X).HasShuffleRelations ↔ X ∈ freeNilpotentLie R ι k := by
  rw [hasShuffleRelations_exp_iff_isPrimitive hX, mem_freeNilpotentLie_iff_isPrimitive]

/-- Over a commutative `ℚ`-algebra `R` and a finite alphabet `ι`, a tensor `S` with
`S.levelZero = 1` satisfies Ree's shuffle relations iff
`IsNilpotent.log S ∈ freeNilpotentLie R ι k`. -/
theorem log_mem_freeNilpotentLie_iff_hasShuffleRelations {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Finite ι] {k : ℕ} {S : TruncatedTensor R ι k} (hS : S.levelZero = 1) :
    IsNilpotent.log S ∈ freeNilpotentLie R ι k ↔ S.HasShuffleRelations := by
  rw [mem_freeNilpotentLie_iff_isPrimitive]
  refine ⟨fun hlog ↦ ?_, isPrimitive_log_of_hasShuffleRelations⟩
  rw [hasShuffleRelations_iff_isPrimitive_log]
  exact ⟨hS, hlog⟩

/-- Every element of `TruncatedTensor.shuffleUnitsSubgroup R ι k` has its finite logarithm in
`freeNilpotentLie R ι k` when `ι` is finite. -/
theorem log_mem_freeNilpotentLie_of_mem_shuffleUnitsSubgroup {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Finite ι] {k : ℕ} {u : (TruncatedTensor R ι k)ˣ}
    (hu : u ∈ shuffleUnitsSubgroup R ι k) :
    IsNilpotent.log (u : TruncatedTensor R ι k) ∈ freeNilpotentLie R ι k :=
  (log_mem_freeNilpotentLie_iff_hasShuffleRelations hu.1).mpr hu

/-- **Lie–group exponential/logarithm bijection**: over a commutative `ℚ`-algebra `R` and a finite
alphabet `ι`, `IsNilpotent.exp` and `IsNilpotent.log` give a canonical equivalence between
`freeNilpotentLie R ι k` and `shuffleUnitsSubgroup R ι k`. -/
noncomputable def freeNilpotentLieExpEquiv (R : Type*) [CommRing R] [Algebra ℚ R]
    (ι : Type*) [Finite ι] (k : ℕ) :
    freeNilpotentLie R ι k ≃ shuffleUnitsSubgroup R ι k where
  toFun X := (hasShuffleRelations_exp_of_mem_freeNilpotentLie X.2).toShuffleUnits
  invFun u :=
    ⟨IsNilpotent.log (u.1 : TruncatedTensor R ι k),
      log_mem_freeNilpotentLie_of_mem_shuffleUnitsSubgroup u.2⟩
  left_inv X := Subtype.ext (log_exp_of_mem_augIdeal (mem_augIdeal_of_mem_freeNilpotentLie X.2))
  right_inv u := Subtype.ext (Units.ext (exp_log_of_levelZero_eq_one u.2.1))

/-- Definitional unfolding of `TruncatedTensor.freeNilpotentLieExpEquiv R ι k`. -/
lemma freeNilpotentLieExpEquiv_def (R : Type*) [CommRing R] [Algebra ℚ R]
    (ι : Type*) [Finite ι] (k : ℕ) :
    freeNilpotentLieExpEquiv R ι k =
      { toFun := fun X ↦ (hasShuffleRelations_exp_of_mem_freeNilpotentLie X.2).toShuffleUnits
        invFun := fun u ↦
          ⟨IsNilpotent.log (u.1 : TruncatedTensor R ι k),
            log_mem_freeNilpotentLie_of_mem_shuffleUnitsSubgroup u.2⟩
        left_inv := fun X ↦
          Subtype.ext (log_exp_of_mem_augIdeal (mem_augIdeal_of_mem_freeNilpotentLie X.2))
        right_inv := fun u ↦ Subtype.ext (Units.ext (exp_log_of_levelZero_eq_one u.2.1)) } :=
  rfl

/-- The underlying truncated tensor of `freeNilpotentLieExpEquiv R ι k X` is
`IsNilpotent.exp (X : TruncatedTensor R ι k)`. -/
@[simp, grind =]
lemma freeNilpotentLieExpEquiv_apply_coe {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} (X : freeNilpotentLie R ι k) :
    ((freeNilpotentLieExpEquiv R ι k X : (TruncatedTensor R ι k)ˣ) : TruncatedTensor R ι k) =
      IsNilpotent.exp (X : TruncatedTensor R ι k) :=
  rfl

/-- The underlying truncated tensor of `(freeNilpotentLieExpEquiv R ι k).symm u` is
`IsNilpotent.log (u : TruncatedTensor R ι k)`. -/
@[simp, grind =]
lemma freeNilpotentLieExpEquiv_symm_apply_coe {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} (u : shuffleUnitsSubgroup R ι k) :
    (((freeNilpotentLieExpEquiv R ι k).symm u : freeNilpotentLie R ι k) : TruncatedTensor R ι k) =
      IsNilpotent.log (u.1 : TruncatedTensor R ι k) :=
  rfl

/-- `TruncatedTensor.freeNilpotentLieExpEquiv` sends `0` to `1`. -/
@[simp]
theorem freeNilpotentLieExpEquiv_zero {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} :
    freeNilpotentLieExpEquiv R ι k 0 = 1 :=
  Subtype.ext (Units.ext (by simp))

/-- `TruncatedTensor.freeNilpotentLieExpEquiv` maps `-X` to
`(freeNilpotentLieExpEquiv R ι k X)⁻¹`. -/
@[simp]
theorem freeNilpotentLieExpEquiv_neg {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} (X : freeNilpotentLie R ι k) :
    freeNilpotentLieExpEquiv R ι k (-X) = (freeNilpotentLieExpEquiv R ι k X)⁻¹ := by
  refine Subtype.ext (Units.ext ?_)
  change IsNilpotent.exp (-(X : TruncatedTensor R ι k)) =
    (((freeNilpotentLieExpEquiv R ι k X).1⁻¹ : (TruncatedTensor R ι k)ˣ) : TruncatedTensor R ι k)
  rw [val_inv_mem_shuffleUnitsSubgroup (freeNilpotentLieExpEquiv R ι k X).2,
    freeNilpotentLieExpEquiv_apply_coe, ← antipode_coe_freeNilpotentLie X,
    exp_antipode (mem_augIdeal_of_mem_freeNilpotentLie X.2)]

/-- Under `(freeNilpotentLieExpEquiv R ι k).symm`, group multiplication in
`shuffleUnitsSubgroup R ι k` corresponds to the BCH product on `freeNilpotentLie R ι k`. -/
theorem freeNilpotentLieExpEquiv_symm_mul {R ι : Type*} [CommRing R] [Algebra ℚ R] [Finite ι]
    {k : ℕ} (u v : shuffleUnitsSubgroup R ι k) :
    (((freeNilpotentLieExpEquiv R ι k).symm (u * v) : freeNilpotentLie R ι k) :
        TruncatedTensor R ι k) =
      IsNilpotent.log
        (IsNilpotent.exp (((freeNilpotentLieExpEquiv R ι k).symm u : freeNilpotentLie R ι k) :
            TruncatedTensor R ι k) *
          IsNilpotent.exp (((freeNilpotentLieExpEquiv R ι k).symm v : freeNilpotentLie R ι k) :
            TruncatedTensor R ι k)) := by
  simp [exp_log_of_levelZero_eq_one u.2.1, exp_log_of_levelZero_eq_one v.2.1]

/-- Tucker equivariance of `freeNilpotentLieExpEquiv`. -/
theorem tuckerCongr_freeNilpotentLieExpEquiv {R ι κ : Type*} [CommRing R] [Algebra ℚ R]
    [Finite ι] [Fintype κ] {k : ℕ} (A : Matrix ι κ R) (X : freeNilpotentLie R κ k) :
    tuckerCongr A ((freeNilpotentLieExpEquiv R κ k X : (TruncatedTensor R κ k)ˣ) :
        TruncatedTensor R κ k) =
      ((freeNilpotentLieExpEquiv R ι k (tuckerCongrLieHom A k X) : (TruncatedTensor R ι k)ˣ) :
        TruncatedTensor R ι k) := by
  simp [tuckerCongr_exp A (mem_augIdeal_of_mem_freeNilpotentLie X.2)]

/-- Submonoid version of the exponential/logarithm equivalence identifying `freeNilpotentLie R ι k`
and `shuffleSubmonoid R ι k` over a commutative `ℚ`-algebra `R` and finite alphabet `ι`. -/
noncomputable def freeNilpotentLieExpSubmonoidEquiv (R : Type*) [CommRing R] [Algebra ℚ R]
    (ι : Type*) [Finite ι] (k : ℕ) :
    freeNilpotentLie R ι k ≃ shuffleSubmonoid R ι k where
  toFun X := ⟨IsNilpotent.exp (X : TruncatedTensor R ι k),
    exp_mem_shuffleSubmonoid_of_mem_freeNilpotentLie X.2⟩
  invFun S := ⟨IsNilpotent.log (S : TruncatedTensor R ι k),
    (log_mem_freeNilpotentLie_iff_hasShuffleRelations S.2.1).mpr S.2⟩
  left_inv X := Subtype.ext (log_exp_of_mem_augIdeal (mem_augIdeal_of_mem_freeNilpotentLie X.2))
  right_inv S := Subtype.ext (exp_log_of_levelZero_eq_one S.2.1)

/-- Definitional unfolding of `TruncatedTensor.freeNilpotentLieExpSubmonoidEquiv R ι k`. -/
lemma freeNilpotentLieExpSubmonoidEquiv_def (R : Type*) [CommRing R] [Algebra ℚ R]
    (ι : Type*) [Finite ι] (k : ℕ) :
    freeNilpotentLieExpSubmonoidEquiv R ι k =
      { toFun := fun X ↦ ⟨IsNilpotent.exp (X : TruncatedTensor R ι k),
          exp_mem_shuffleSubmonoid_of_mem_freeNilpotentLie X.2⟩
        invFun := fun S ↦ ⟨IsNilpotent.log (S : TruncatedTensor R ι k),
          (log_mem_freeNilpotentLie_iff_hasShuffleRelations S.2.1).mpr S.2⟩
        left_inv := fun X ↦
          Subtype.ext (log_exp_of_mem_augIdeal (mem_augIdeal_of_mem_freeNilpotentLie X.2))
        right_inv := fun S ↦ Subtype.ext (exp_log_of_levelZero_eq_one S.2.1) } :=
  rfl

/-- Evaluating `freeNilpotentLieExpSubmonoidEquiv` recovers `IsNilpotent.exp`. -/
@[simp, grind =]
lemma freeNilpotentLieExpSubmonoidEquiv_apply_coe {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Finite ι] {k : ℕ} (X : freeNilpotentLie R ι k) :
    (freeNilpotentLieExpSubmonoidEquiv R ι k X : TruncatedTensor R ι k) =
      IsNilpotent.exp (X : TruncatedTensor R ι k) :=
  rfl

/-- Evaluating `(freeNilpotentLieExpSubmonoidEquiv).symm` recovers `IsNilpotent.log`. -/
@[simp, grind =]
lemma freeNilpotentLieExpSubmonoidEquiv_symm_apply_coe {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Finite ι] {k : ℕ} (S : shuffleSubmonoid R ι k) :
    ((freeNilpotentLieExpSubmonoidEquiv R ι k).symm S : TruncatedTensor R ι k) =
      IsNilpotent.log (S : TruncatedTensor R ι k) :=
  rfl

end ReeBijection

/-! ### 3. Concrete rational witnesses in `TruncatedTensor ℚ (Fin 2) 2` -/

section Witnesses

/-- `IsNilpotent.log reeWitnessRat` belongs to `freeNilpotentLie ℚ (Fin 2) 2`. -/
theorem log_reeWitnessRat_mem_freeNilpotentLie :
    IsNilpotent.log reeWitnessRat ∈ freeNilpotentLie ℚ (Fin 2) 2 :=
  (log_mem_freeNilpotentLie_iff_hasShuffleRelations levelZero_reeWitnessRat).mpr
    hasShuffleRelations_reeWitnessRat

/-- `IsNilpotent.log reeWitnessRat` is not a level-`1` vector in
`Set.range (inclLinearMap ℚ (Fin 2) 2)`. -/
theorem log_reeWitnessRat_not_mem_range_inclLinearMap :
    IsNilpotent.log reeWitnessRat ∉ Set.range (inclLinearMap ℚ (Fin 2) 2) := by
  rintro ⟨v, hv⟩
  have h0 : (IsNilpotent.log reeWitnessRat).coeff 2 ![0, 1] -
      (IsNilpotent.log reeWitnessRat).coeff 2 ![1, 0] = 0 := by
    rw [← hv, coeff_inclLinearMap, coeff_inclLinearMap]
    simp
  exact log_reeWitnessRat_levyArea_ne_zero h0

/-- `freeNilpotentLie ℚ (Fin 2) 2` is non-abelian: the commutator of the two standard level-`1`
coordinate generators is nonzero. -/
theorem commutator_inclLinearMap_ne_zero :
    ⁅inclLinearMap ℚ (Fin 2) 2 ![1, 0], inclLinearMap ℚ (Fin 2) 2 ![0, 1]⁆ ≠ 0 := by
  intro h
  have h01 : (inclLinearMap ℚ (Fin 2) 2 ![1, 0] * inclLinearMap ℚ (Fin 2) 2 ![0, 1] -
      inclLinearMap ℚ (Fin 2) 2 ![0, 1] *
        inclLinearMap ℚ (Fin 2) 2 ![1, 0]).evalWord [0, 1] = 0 := by
    have h0 := congrArg (fun T : TruncatedTensor ℚ (Fin 2) 2 ↦ T.evalWord [0, 1]) h
    rw [LieRing.of_associative_ring_bracket] at h0
    simpa using h0
  rw [evalWord_of_length_le _ (by decide : ([0, 1] : List (Fin 2)).length ≤ 2),
    coeff_sub] at h01
  have hmul1 : (inclLinearMap ℚ (Fin 2) 2 ![1, 0] *
      inclLinearMap ℚ (Fin 2) 2 ![0, 1]).evalWord [0, 1] = 1 := by
    rw [evalWord_mul_of_length_le _ _ (by decide), List.wordConv_def, List.sum_map_wordSplits,
      List.length_cons, List.length_cons, List.length_nil, Fin.sum_univ_three]
    simp [evalWord_of_length_le, coeff_inclLinearMap]
  have hmul2 : (inclLinearMap ℚ (Fin 2) 2 ![0, 1] *
      inclLinearMap ℚ (Fin 2) 2 ![1, 0]).evalWord [0, 1] = 0 := by
    rw [evalWord_mul_of_length_le _ _ (by decide), List.wordConv_def, List.sum_map_wordSplits,
      List.length_cons, List.length_cons, List.length_nil, Fin.sum_univ_three]
    simp [evalWord_of_length_le, coeff_inclLinearMap]
  rw [← evalWord_of_length_le _ (by decide : ([0, 1] : List (Fin 2)).length ≤ 2),
    ← evalWord_of_length_le _ (by decide : ([0, 1] : List (Fin 2)).length ≤ 2),
    hmul1, hmul2] at h01
  norm_num at h01

/-- Concrete BCH witness in `TruncatedTensor ℚ (Fin 2) 2`: the BCH product of the two generators
lies in `freeNilpotentLie ℚ (Fin 2) 2` and differs from their sum. -/
theorem bch_witness_mem_freeNilpotentLie_and_ne_add :
    let e₀ := inclLinearMap ℚ (Fin 2) 2 ![1, 0]
    let e₁ := inclLinearMap ℚ (Fin 2) 2 ![0, 1]
    IsNilpotent.log (IsNilpotent.exp e₀ * IsNilpotent.exp e₁) ∈ freeNilpotentLie ℚ (Fin 2) 2 ∧
      IsNilpotent.log (IsNilpotent.exp e₀ * IsNilpotent.exp e₁) ≠ e₀ + e₁ := by
  intro e₀ e₁
  refine ⟨log_exp_mul_exp_mem_freeNilpotentLie
    (inclLinearMap_mem_freeNilpotentLie _) (inclLinearMap_mem_freeNilpotentLie _), ?_⟩
  intro h
  have hexp := congrArg IsNilpotent.exp h
  rw [exp_log_exp_mul_exp (inclLinearMap_mem_augIdeal _) (inclLinearMap_mem_augIdeal _)] at hexp
  have hev := congrArg (fun T : TruncatedTensor ℚ (Fin 2) 2 ↦ T.evalWord [0, 1]) hexp
  have hL : (IsNilpotent.exp e₀ * IsNilpotent.exp e₁).evalWord [0, 1] = 1 := by
    rw [evalWord_mul_of_length_le _ _ (by decide), List.wordConv_def, List.sum_map_wordSplits,
      List.length_cons, List.length_cons, List.length_nil, Fin.sum_univ_three]
    simp [e₀, e₁, evalWord_exp_inclLinearMap_of_length_le]
  have hesum : e₀ + e₁ = inclLinearMap ℚ (Fin 2) 2 ![1, 1] := by
    rw [← map_add]; congr 1; ext i; fin_cases i <;> simp
  have hR : (IsNilpotent.exp (e₀ + e₁)).evalWord [0, 1] = (2⁻¹ : ℚ) := by
    rw [hesum, evalWord_exp_inclLinearMap_of_length_le _ (by decide)]
    norm_num
  rw [hL, hR] at hev
  norm_num at hev

end Witnesses

end TruncatedTensor
