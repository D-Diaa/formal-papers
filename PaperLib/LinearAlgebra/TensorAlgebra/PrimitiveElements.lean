module

public import PaperLib.LinearAlgebra.TensorAlgebra.FreeNilpotentLie

/-!
# Primitive Word Functionals, Friedrichs' Lie Subalgebra, and Shuffle Correspondence

This module develops Friedrichs' shuffle-annihilation characterization of primitive elements in
`TruncatedTensor R ι k` and proves the exponential–logarithm shuffle correspondence over an
arbitrary alphabet `ι`:

1. **Primitive tensors and Friedrichs' Lie subalgebra (`TruncatedTensor.IsPrimitive`,
   `TruncatedTensor.primitiveLieSubalgebra`)**: elements of `augIdeal R ι k` satisfying
   `List.shufSum X.evalWord u v = 0` for all non-empty words `u, v : List ι` with
   `u.length + v.length ≤ k`, closed under Lie brackets, containing `freeNilpotentLie R ι k`,
   antisymmetric under `TruncatedTensor.antipode` (`X.antipode = -X`), and stable under
   `mapRingHom` and `tuckerCongr`.
2. **Exponential–logarithm shuffle correspondence for arbitrary alphabets**: over any commutative
   `ℚ`-algebra `R` and arbitrary `ι`, `IsNilpotent.exp X` satisfies Ree's shuffle relations if
   and only if `X` is primitive (`hasShuffleRelations_exp_iff_isPrimitive`); consequently,
   `IsNilpotent.log S` is primitive whenever `S.HasShuffleRelations`, and every element of
   `freeNilpotentLie R ι k` exponentiates into `shuffleUnitsSubgroup R ι k`.

## Main declarations

- `TruncatedTensor.IsPrimitive`, `TruncatedTensor.isPrimitive_def`,
  `TruncatedTensor.IsPrimitive.mem_augIdeal`, `TruncatedTensor.isPrimitive_zero`,
  `TruncatedTensor.IsPrimitive.add`, `TruncatedTensor.IsPrimitive.smul`,
  `TruncatedTensor.IsPrimitive.neg`, `TruncatedTensor.IsPrimitive.sub`,
  `TruncatedTensor.isPrimitive_inclLinearMap`, `TruncatedTensor.IsPrimitive.lie`.
- `TruncatedTensor.primitiveLieSubalgebra`, `TruncatedTensor.primitiveLieSubalgebra_def`,
  `TruncatedTensor.mem_primitiveLieSubalgebra_iff`,
  `TruncatedTensor.freeNilpotentLie_le_primitiveLieSubalgebra`,
  `TruncatedTensor.isPrimitive_of_mem_freeNilpotentLie`.
- `TruncatedTensor.IsPrimitive.antipode_eq_neg`, `TruncatedTensor.IsPrimitive.mapRingHom`,
  `TruncatedTensor.IsPrimitive.tuckerCongr`.
- `TruncatedTensor.hasShuffleRelations_exp_of_isPrimitive`,
  `TruncatedTensor.isPrimitive_of_hasShuffleRelations_exp`,
  `TruncatedTensor.hasShuffleRelations_exp_iff_isPrimitive`,
  `TruncatedTensor.isPrimitive_log_of_hasShuffleRelations`,
  `TruncatedTensor.hasShuffleRelations_iff_isPrimitive_log`,
  `TruncatedTensor.hasShuffleRelations_exp_of_mem_freeNilpotentLie`,
  `TruncatedTensor.exp_mem_shuffleSubmonoid_of_mem_freeNilpotentLie`,
  `TruncatedTensor.exp_mem_shuffleUnitsSubgroup_of_mem_freeNilpotentLie`.
-/

@[expose] public section

namespace TruncatedTensor

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Primitive word functionals and Friedrichs' Lie subalgebra -/

section Primitive

/-- A truncated tensor `X : TruncatedTensor R ι k` is **primitive** (satisfies Friedrichs'
shuffle-annihilation criterion) if `X.levelZero = 0` and `List.shufSum X.evalWord u v = 0` for
every pair of non-empty words `u, v : List ι` with `u.length + v.length ≤ k`. -/
def IsPrimitive {R ι : Type*} [Semiring R] {k : ℕ} (X : TruncatedTensor R ι k) : Prop :=
  X.levelZero = 0 ∧
    ∀ u v : List ι, u ≠ [] → v ≠ [] → u.length + v.length ≤ k → List.shufSum X.evalWord u v = 0

/-- Definitional unfolding of `TruncatedTensor.IsPrimitive`. -/
lemma isPrimitive_def {R ι : Type*} [Semiring R] {k : ℕ} (X : TruncatedTensor R ι k) :
    X.IsPrimitive ↔
      X.levelZero = 0 ∧
        ∀ u v : List ι, u ≠ [] → v ≠ [] → u.length + v.length ≤ k →
          List.shufSum X.evalWord u v = 0 :=
  Iff.rfl

private lemma shufSum_congr_eval {α M : Type*} [AddCommMonoid M] {f g : List α → M}
    {u v : List α} (h : ∀ z ∈ List.shuffleWords u v, f z = g z) :
    List.shufSum f u v = List.shufSum g u v := by
  rw [List.shufSum_def, List.shufSum_def]
  exact congrArg List.sum (List.map_congr_left h)

private lemma evalWord_neg {R ι : Type*} [Ring R] {k : ℕ}
    (X : TruncatedTensor R ι k) (w : List ι) :
    (-X).evalWord w = -X.evalWord w := by
  by_cases hw : w.length ≤ k
  · simp [evalWord_of_length_le _ hw]
  · simp [evalWord_of_lt_length _ (Nat.lt_of_not_ge hw)]

private lemma evalWord_sub {R ι : Type*} [Ring R] {k : ℕ}
    (X Y : TruncatedTensor R ι k) (w : List ι) :
    (X - Y).evalWord w = X.evalWord w - Y.evalWord w := by
  rw [sub_eq_add_neg, evalWord_add, evalWord_neg, sub_eq_add_neg]

private lemma shufSum_neg {R α : Type*} [Ring R] (f : List α → R) (u v : List α) :
    List.shufSum (fun w ↦ -f w) u v = -List.shufSum f u v := by
  rw [List.shufSum_def, List.shufSum_def]
  induction List.shuffleWords u v with
  | nil => simp
  | cons w ws ih => simp [ih, add_comm]

/-- Every primitive tensor `X : TruncatedTensor R ι k` belongs to `augIdeal R ι k`. -/
theorem IsPrimitive.mem_augIdeal {R ι : Type*} [Semiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    X ∈ augIdeal R ι k :=
  mem_augIdeal_iff.mpr hX.1

/-- For any primitive tensor `X`, `List.shufSum X.evalWord u v` collapses to
`if v = [] then X.evalWord u else if u = [] then X.evalWord v else 0` when
`u.length + v.length ≤ k`. -/
lemma IsPrimitive.shufSum_eq {R ι : Type*} [Semiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) {u v : List ι}
    (huv : u.length + v.length ≤ k) :
    List.shufSum X.evalWord u v =
      (if v = [] then X.evalWord u else 0) + (if u = [] then X.evalWord v else 0) := by
  rcases eq_or_ne u [] with rfl | hu
  · rcases eq_or_ne v [] with rfl | hv
    · simp [evalWord_nil, hX.1]
    · simp [hv]
  · rcases eq_or_ne v [] with rfl | hv
    · simp [hu]
    · simp [hu, hv, hX.2 u v hu hv huv]

/-- The zero tensor is primitive. -/
theorem isPrimitive_zero {R ι : Type*} [Semiring R] {k : ℕ} :
    (0 : TruncatedTensor R ι k).IsPrimitive :=
  ⟨levelZero_zero, fun u v _ _ _ ↦ by
    have h : List.shufSum (0 : TruncatedTensor R ι k).evalWord u v =
        List.shufSum (fun _ ↦ (0 : R)) u v :=
      shufSum_congr_eval fun _ _ ↦ by simp
    rw [h, List.shufSum_zero]⟩

/-- Sums of primitive tensors are primitive. -/
theorem IsPrimitive.add {R ι : Type*} [Semiring R] {k : ℕ}
    {X Y : TruncatedTensor R ι k} (hX : X.IsPrimitive) (hY : Y.IsPrimitive) :
    (X + Y).IsPrimitive := by
  refine ⟨by rw [levelZero_add, hX.1, hY.1, add_zero], fun u v hu hv huv ↦ ?_⟩
  have h : List.shufSum (X + Y).evalWord u v =
      List.shufSum (fun w ↦ X.evalWord w + Y.evalWord w) u v :=
    shufSum_congr_eval fun z _ ↦ evalWord_add X Y z
  rw [h, List.shufSum_add, hX.2 u v hu hv huv, hY.2 u v hu hv huv, add_zero]

/-- Scalar multiples of primitive tensors are primitive over a commutative semiring. -/
theorem IsPrimitive.smul {R ι : Type*} [CommSemiring R] {k : ℕ} (r : R)
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    (r • X).IsPrimitive := by
  refine ⟨by rw [levelZero_smul, hX.1, smul_zero], fun u v hu hv huv ↦ ?_⟩
  have h : List.shufSum (r • X).evalWord u v =
      List.shufSum (fun w ↦ r • X.evalWord w) u v :=
    shufSum_congr_eval fun z _ ↦ evalWord_smul r X z
  rw [h, List.shufSum_smul, hX.2 u v hu hv huv, smul_zero]

/-- Negatives of primitive tensors are primitive over a ring. -/
theorem IsPrimitive.neg {R ι : Type*} [Ring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    (-X).IsPrimitive := by
  refine ⟨by rw [levelZero_neg, hX.1, neg_zero], fun u v hu hv huv ↦ ?_⟩
  have h : List.shufSum (-X).evalWord u v =
      List.shufSum (fun w ↦ -X.evalWord w) u v :=
    shufSum_congr_eval fun z _ ↦ evalWord_neg X z
  rw [h, shufSum_neg, hX.2 u v hu hv huv, neg_zero]

/-- Differences of primitive tensors are primitive over a ring. -/
theorem IsPrimitive.sub {R ι : Type*} [Ring R] {k : ℕ}
    {X Y : TruncatedTensor R ι k} (hX : X.IsPrimitive) (hY : Y.IsPrimitive) :
    (X - Y).IsPrimitive := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

/-- Every level-`1` coordinate inclusion `inclLinearMap R ι k v` is primitive. -/
theorem isPrimitive_inclLinearMap {R ι : Type*} [CommSemiring R] {k : ℕ} (v : ι → R) :
    (inclLinearMap R ι k v).IsPrimitive := by
  refine ⟨levelZero_inclLinearMap v, fun u₁ u₂ hu₁ hu₂ _ ↦ ?_⟩
  have h : List.shufSum (inclLinearMap R ι k v).evalWord u₁ u₂ =
      List.shufSum (fun _ ↦ (0 : R)) u₁ u₂ := by
    refine shufSum_congr_eval fun z hz ↦ ?_
    have hzlen := List.length_mem_shuffleWords hz
    have hgt : 1 < z.length := by
      have := List.length_pos_of_ne_nil hu₁
      have := List.length_pos_of_ne_nil hu₂
      omega
    by_cases hzk : z.length ≤ k
    · rw [evalWord_of_length_le _ hzk, coeff_inclLinearMap]
      simp [show z.length ≠ 1 by omega]
    · exact evalWord_of_lt_length _ (Nat.lt_of_not_ge hzk)
  rw [h, List.shufSum_zero]

private lemma shufSum_mul_of_isPrimitive {R ι : Type*} [CommSemiring R] {k : ℕ}
    {X Y : TruncatedTensor R ι k} (hX : X.IsPrimitive) (hY : Y.IsPrimitive)
    {u v : List ι} (hu : u ≠ []) (hv : v ≠ []) (huv : u.length + v.length ≤ k) :
    List.shufSum (X * Y).evalWord u v =
      X.evalWord u * Y.evalWord v + X.evalWord v * Y.evalWord u := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
  have hconv : List.shufSum (X * Y).evalWord u v =
      List.shufSum (List.wordConv X.evalWord Y.evalWord) u v :=
    shufSum_congr_eval fun z hz ↦
      evalWord_mul_of_length_le X Y ((List.length_mem_shuffleWords hz).trans_le huv)
  rw [hconv, List.shufSum_wordConv_eq, List.shufConvDoubleSum_def, List.sum_map_wordSplits]
  have hcell : ∀ (i : Fin (u.length + 1)) (j : Fin (v.length + 1)),
      List.shufSum X.evalWord (u.take i.val) (v.take j.val) *
          List.shufSum Y.evalWord (u.drop i.val) (v.drop j.val) =
        if (i.val = 0 ∧ j.val = v.length) then X.evalWord v * Y.evalWord u
        else if (i.val = u.length ∧ j.val = 0) then X.evalWord u * Y.evalWord v else 0 := by
    intro i j
    have hi_le : i.val ≤ u.length := Nat.le_of_lt_succ i.isLt
    have hj_le : j.val ≤ v.length := Nat.le_of_lt_succ j.isLt
    have hlen1 : (u.take i.val).length + (v.take j.val).length ≤ k := by simp; omega
    have hlen2 : (u.drop i.val).length + (v.drop j.val).length ≤ k := by simp; omega
    have hut_ne : 0 < i.val → u.take i.val ≠ [] := fun h heq ↦ by
      rw [List.take_eq_nil_iff] at heq
      rcases heq with h0 | hnil
      · omega
      · exact hu hnil
    have hvt_ne : 0 < j.val → v.take j.val ≠ [] := fun h heq ↦ by
      rw [List.take_eq_nil_iff] at heq
      rcases heq with h0 | hnil
      · omega
      · exact hv hnil
    have hud_ne : i.val < u.length → u.drop i.val ≠ [] := fun h heq ↦ by
      rw [List.drop_eq_nil_iff] at heq
      omega
    have hvd_ne : j.val < v.length → v.drop j.val ≠ [] := fun h heq ↦ by
      rw [List.drop_eq_nil_iff] at heq
      omega
    by_cases hi0 : i.val = 0
    · by_cases hjv : j.val = v.length
      · simp only [hi0, hjv, and_self, ↓reduceIte, List.take_zero, List.take_length,
          List.drop_zero, List.drop_length, List.shufSum_nil_left, List.shufSum_nil_right]
      · have hj_lt : j.val < v.length := by omega
        have hnot1 : ¬(i.val = 0 ∧ j.val = v.length) := fun h ↦ hjv h.2
        have hnot2 : ¬(i.val = u.length ∧ j.val = 0) := fun h ↦ hu_pos.ne' (h.1 ▸ hi0)
        simp only [hnot1, hnot2, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · rw [hi0, hj0]
          simp [evalWord_nil, hX.1]
        · have h0 : List.shufSum Y.evalWord (u.drop i.val) (v.drop j.val) = 0 :=
            hY.2 _ _ (hud_ne (by omega)) (hvd_ne hj_lt) hlen2
          rw [h0, mul_zero]
    · by_cases hiu : i.val = u.length
      · by_cases hj0 : j.val = 0
        · simp only [hiu, hj0, and_self, ↓reduceIte, List.take_length, List.take_zero,
            List.drop_length, List.drop_zero, List.shufSum_nil_left, List.shufSum_nil_right,
            hu_pos.ne', false_and]
        · have hnot1 : ¬(i.val = 0 ∧ j.val = v.length) := fun h ↦ hi0 h.1
          have hnot2 : ¬(i.val = u.length ∧ j.val = 0) := fun h ↦ hj0 h.2
          simp only [hnot1, hnot2, ↓reduceIte]
          by_cases hjv : j.val = v.length
          · rw [hiu, hjv]
            simp [evalWord_nil, hY.1]
          · have h0 : List.shufSum X.evalWord (u.take i.val) (v.take j.val) = 0 :=
              hX.2 _ _ (hut_ne (by omega)) (hvt_ne (by omega)) hlen1
            rw [h0, zero_mul]
      · have hi_lt : i.val < u.length := by omega
        have hnot1 : ¬(i.val = 0 ∧ j.val = v.length) := fun h ↦ hi0 h.1
        have hnot2 : ¬(i.val = u.length ∧ j.val = 0) := fun h ↦ hiu h.1
        simp only [hnot1, hnot2, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have h0 : List.shufSum Y.evalWord (u.drop i.val) (v.drop j.val) = 0 :=
            hY.2 _ _ (hud_ne hi_lt) (hvd_ne (by omega)) hlen2
          rw [h0, mul_zero]
        · have h0 : List.shufSum X.evalWord (u.take i.val) (v.take j.val) = 0 :=
            hX.2 _ _ (hut_ne (by omega)) (hvt_ne (by omega)) hlen1
          rw [h0, zero_mul]
  have hrow : ∀ i : Fin (u.length + 1),
      ((List.wordSplits v).map (fun pv ↦
        List.shufSum X.evalWord (u.take i.val) pv.1 *
          List.shufSum Y.evalWord (u.drop i.val) pv.2)).sum =
      if i.val = 0 then X.evalWord v * Y.evalWord u
      else if i.val = u.length then X.evalWord u * Y.evalWord v else 0 := by
    intro i
    rw [List.sum_map_wordSplits, Finset.sum_congr rfl fun j _ ↦ hcell i j]
    by_cases hi0 : i.val = 0
    · rw [Finset.sum_eq_single (Fin.last v.length)]
      · simp [hi0]
      · intro j _ hj
        have hjn : j.val ≠ v.length := fun h ↦ hj (Fin.ext h)
        simp [hi0, hjn, hu_pos.ne'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hiu : i.val = u.length
      · rw [Finset.sum_eq_single 0]
        · simp [hiu, hu_pos.ne']
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hiu, hj0, hu_pos.ne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi0, false_and, hiu, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
  have hne : (0 : Fin (u.length + 1)) ≠ Fin.last u.length := by
    simp [Fin.ext_iff]; omega
  rw [Finset.sum_eq_add (0 : Fin (u.length + 1)) (Fin.last u.length) hne]
  · simp [hu_pos.ne', add_comm]
  · intro i _ hi
    rcases hi with ⟨hi0, hilast⟩
    have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hil' : i.val ≠ u.length := fun h ↦ hilast (Fin.ext h)
    simp [hi0', hil']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Over a commutative ring `R`, the commutator `⁅X, Y⁆` of two primitive tensors is primitive. -/
theorem IsPrimitive.lie {R ι : Type*} [CommRing R] {k : ℕ}
    {X Y : TruncatedTensor R ι k} (hX : X.IsPrimitive) (hY : Y.IsPrimitive) :
    ⁅X, Y⁆.IsPrimitive := by
  rw [Ring.lie_def]
  refine ⟨by simp [hX.1, hY.1], fun u v hu hv huv ↦ ?_⟩
  have hsub : List.shufSum (X * Y - Y * X).evalWord u v =
      List.shufSum (X * Y).evalWord u v - List.shufSum (Y * X).evalWord u v := by
    have h : List.shufSum (X * Y - Y * X).evalWord u v =
        List.shufSum (fun w ↦ (X * Y).evalWord w + -(Y * X).evalWord w) u v :=
      shufSum_congr_eval fun z _ ↦ by rw [evalWord_sub, sub_eq_add_neg]
    rw [h, List.shufSum_add, shufSum_neg, sub_eq_add_neg]
  rw [hsub, shufSum_mul_of_isPrimitive hX hY hu hv huv, shufSum_mul_of_isPrimitive hY hX hu hv huv]
  ring

/-- The Lie subalgebra of `TruncatedTensor R ι k` consisting of all primitive tensors. -/
def primitiveLieSubalgebra (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    LieSubalgebra R (TruncatedTensor R ι k) where
  carrier := {X | X.IsPrimitive}
  zero_mem' := isPrimitive_zero
  add_mem' hX hY := hX.add hY
  smul_mem' r _ hX := hX.smul r
  lie_mem' hX hY := hX.lie hY

/-- Definitional unfolding of `TruncatedTensor.primitiveLieSubalgebra R ι k`. -/
lemma primitiveLieSubalgebra_def (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    primitiveLieSubalgebra R ι k =
      { carrier := {X | X.IsPrimitive}
        zero_mem' := isPrimitive_zero
        add_mem' := fun hX hY ↦ hX.add hY
        smul_mem' := fun r _ hX ↦ hX.smul r
        lie_mem' := fun hX hY ↦ hX.lie hY } :=
  rfl

/-- Membership in `primitiveLieSubalgebra R ι k` is equivalent to `IsPrimitive`. -/
@[simp, grind =]
lemma mem_primitiveLieSubalgebra_iff {R ι : Type*} [CommRing R] {k : ℕ}
    {X : TruncatedTensor R ι k} :
    X ∈ primitiveLieSubalgebra R ι k ↔ X.IsPrimitive :=
  Iff.rfl

/-- For any alphabet `ι` and commutative ring `R`, `freeNilpotentLie R ι k` is contained in
`primitiveLieSubalgebra R ι k`. -/
theorem freeNilpotentLie_le_primitiveLieSubalgebra (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    freeNilpotentLie R ι k ≤ primitiveLieSubalgebra R ι k :=
  freeNilpotentLie_le.mpr isPrimitive_inclLinearMap

/-- Every element of `TruncatedTensor.freeNilpotentLie R ι k` is primitive. -/
theorem isPrimitive_of_mem_freeNilpotentLie {R ι : Type*} [CommRing R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ freeNilpotentLie R ι k) :
    X.IsPrimitive :=
  freeNilpotentLie_le_primitiveLieSubalgebra R ι k hX

/-- Over any ring `R`, every primitive tensor `X : TruncatedTensor R ι k` is antisymmetric under
`TruncatedTensor.antipode`: `X.antipode = -X`. -/
theorem IsPrimitive.antipode_eq_neg {R ι : Type*} [Ring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    X.antipode = -X := by
  ext j w
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
    subst hj0
    have hw0 : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
    subst hw0
    change X.antipode.levelZero = -X.levelZero
    rw [levelZero_antipode, hX.1, neg_zero]
  · have hj_le : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    rw [coeff_neg, ← evalWord_ofFn_of_le X hj_le w, ← evalWord_ofFn_of_le X.antipode hj_le w,
      evalWord_antipode_of_length_le X (by simp [hj_le])]
    rcases hw : List.ofFn w with _ | ⟨a, w'⟩
    · have hlen := congrArg List.length hw
      simp [hj] at hlen
    · have hlen_le : (a :: w').length ≤ k := by
        have hlen := congrArg List.length hw
        simp only [List.length_ofFn, List.length_cons] at hlen ⊢
        omega
      have htele := List.rightAntipodeSum_append_singleton X.evalWord [] a w'
      rw [List.nil_append, List.shufSum_nil_left] at htele
      have hsum : List.rightAntipodeSum X.evalWord [a] w' = X.evalWord (a :: w') := by
        rw [List.rightAntipodeSum_def, List.sum_map_wordSplits]
        rw [Finset.sum_eq_single (Fin.last w'.length)]
        · simp
        · intro i _ hi
          have hi_lt : i.val < w'.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
            (fun h ↦ hi (Fin.ext h))
          have hne : (w'.drop i.val).reverse ≠ [] := by
            intro h
            have := congrArg List.length h
            simp at this
            omega
          have hshuf :
              List.shufSum X.evalWord ([a] ++ w'.take i.val) (w'.drop i.val).reverse = 0 := by
            refine hX.2 ([a] ++ w'.take i.val) (w'.drop i.val).reverse (by simp) hne ?_
            simp only [List.length_append, List.length_singleton, List.length_take,
              List.length_reverse, List.length_drop]
            have hmin : min i.val w'.length = i.val := min_eq_left (Nat.le_of_lt hi_lt)
            rw [hmin]
            simp only [List.length_cons] at hlen_le
            omega
          rw [hshuf, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at htele
      have hrev : (a :: w').reverse = w'.reverse ++ [a] := by simp
      have hpow : (-1 : R) ^ (a :: w').length = -((-1 : R) ^ w'.length) := by
        simp [pow_succ]
      rw [hrev, hpow, neg_mul, ← htele]

/-- Coefficient pushforward preserves `TruncatedTensor.IsPrimitive`. -/
theorem IsPrimitive.mapRingHom {R R' ι : Type*} [Semiring R] [Semiring R'] {k : ℕ}
    (φ : R →+* R') {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    (TruncatedTensor.mapRingHom φ X).IsPrimitive := by
  refine ⟨by rw [levelZero_mapRingHom, hX.1, map_zero], fun u v hu hv huv ↦ ?_⟩
  have h1 : List.shufSum (TruncatedTensor.mapRingHom φ X).evalWord u v =
      List.shufSum (fun w ↦ φ (X.evalWord w)) u v :=
    shufSum_congr_eval fun z _ ↦ evalWord_mapRingHom φ X z
  rw [h1, ← List.map_shufSum φ, hX.2 u v hu hv huv, map_zero]

/-- Multi-mode Tucker congruence preserves `TruncatedTensor.IsPrimitive`. -/
theorem IsPrimitive.tuckerCongr {R ι κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (A : Matrix ι κ R) {X : TruncatedTensor R κ k} (hX : X.IsPrimitive) :
    (TruncatedTensor.tuckerCongr A X).IsPrimitive := by
  refine ⟨by rw [levelZero_tuckerCongr, hX.1], fun u v hu hv huv ↦ ?_⟩
  have hev : (TruncatedTensor.tuckerCongr A X).evalWord = A.mapWordFun X.evalWord :=
    funext (evalWord_tuckerCongr A X)
  rw [hev, Matrix.shufSum_mapWordFun]
  have hinner : ∀ α : List κ, α.length = u.length →
      A.mapWordFun (fun β ↦ List.shufSum X.evalWord α β) v = 0 := by
    intro α hα
    have hαne : α ≠ [] := by
      intro h; subst h; exact hu (List.eq_nil_of_length_eq_zero (by simpa using hα.symm))
    have h0 : A.mapWordFun (fun β ↦ List.shufSum X.evalWord α β) v =
        A.mapWordFun (fun _ ↦ (0 : R)) v := by
      refine Matrix.mapWordFun_congr_length A v fun β hβ ↦ ?_
      have hβne : β ≠ [] := by
        intro h; subst h; exact hv (List.eq_nil_of_length_eq_zero (by simpa using hβ.symm))
      exact hX.2 α β hαne hβne (by omega)
    rw [h0, Matrix.mapWordFun_zero]
  rw [Matrix.mapWordFun_congr_length A u hinner, Matrix.mapWordFun_zero]

end Primitive

/-! ### 2. Ree's shuffle correspondence for arbitrary alphabets -/

section ArbitraryAlphabetRee

private noncomputable abbrev ratAlg (R ι : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    Algebra ℚ (TruncatedTensor R ι k) :=
  Algebra.ofModule
    (fun q X Y ↦ by ext j w; simp [coeff_mul, Finset.smul_sum, smul_mul_assoc])
    (fun q X Y ↦ by ext j w; simp [coeff_mul, Finset.smul_sum, Algebra.mul_smul_comm])

private def wordConvPow {R ι : Type*} [Semiring R] (f : List ι → R) : ℕ → List ι → R
  | 0, w => if w = [] then 1 else 0
  | m + 1, w => List.wordConv (wordConvPow f m) f w

private lemma wordConvPow_zero {R ι : Type*} [Semiring R] (f : List ι → R) :
    wordConvPow f 0 = fun w ↦ if w = [] then 1 else 0 := rfl

private lemma wordConvPow_succ {R ι : Type*} [Semiring R] (f : List ι → R) (m : ℕ) :
    wordConvPow f (m + 1) = List.wordConv (wordConvPow f m) f := rfl

private lemma evalWord_pow_eq_wordConvPow {R ι : Type*} [Semiring R] {k : ℕ}
    (X : TruncatedTensor R ι k) :
    ∀ m (w : List ι), w.length ≤ k → (X ^ m).evalWord w = wordConvPow X.evalWord m w
  | 0, w, hw => by
    rw [pow_zero, wordConvPow_zero, evalWord_one]
    simp [List.length_eq_zero_iff]
  | m + 1, w, hw => by
    rw [pow_succ, evalWord_mul_of_length_le _ _ hw, wordConvPow_succ, List.wordConv_def,
      List.wordConv_def]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hlen : p.1.length + p.2.length = w.length := by
      simpa using congrArg List.length (List.append_eq_of_mem_wordSplits hp)
    rw [evalWord_pow_eq_wordConvPow X m p.1 (by omega)]

private lemma shufSum_wordConvPow {R ι : Type*} [CommSemiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    ∀ m (u v : List ι), u.length + v.length ≤ k →
      List.shufSum (wordConvPow X.evalWord m) u v =
        ∑ a ∈ Finset.range (m + 1),
          (m.choose a : ℕ) •
            (wordConvPow X.evalWord a u * wordConvPow X.evalWord (m - a) v)
  | 0, u, v, _ => by
    rw [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_self, one_smul]
    by_cases hu : u = []
    · subst hu
      by_cases hv : v = []
      · subst hv; simp [wordConvPow_zero]
      · simp [wordConvPow_zero, hv]
    · simp only [wordConvPow_zero, hu, ↓reduceIte, zero_mul]
      have h0 : List.shufSum (fun w : List ι ↦ if w = [] then (1 : R) else 0) u v =
          List.shufSum (fun _ ↦ (0 : R)) u v := by
        refine shufSum_congr_eval fun z hz ↦ ?_
        have hzlen := List.length_mem_shuffleWords hz
        have hzpos : 0 < z.length := by
          have := List.length_pos_of_ne_nil hu
          omega
        simp [List.ne_nil_of_length_pos hzpos]
      rw [h0, List.shufSum_zero]
  | m + 1, u, v, huv => by
    have ih := shufSum_wordConvPow hX m
    rw [wordConvPow_succ, List.shufSum_wordConv_eq, List.shufConvDoubleSum_def,
      List.sum_map_wordSplits]
    have hterm : ∀ i : Fin (u.length + 1),
        ((List.wordSplits v).map (fun pv ↦
          List.shufSum (wordConvPow X.evalWord m) (u.take i.val) pv.1 *
            List.shufSum X.evalWord (u.drop i.val) pv.2)).sum =
        ∑ a ∈ Finset.range (m + 1), (m.choose a : ℕ) •
          ((wordConvPow X.evalWord a (u.take i.val) * X.evalWord (u.drop i.val)) *
              wordConvPow X.evalWord (m - a) v +
            wordConvPow X.evalWord a (u.take i.val) *
              ∑ j : Fin (v.length + 1),
                (if v.drop j.val = [] then 0 else
                  if u.drop i.val = [] then
                    wordConvPow X.evalWord (m - a) (v.take j.val) * X.evalWord (v.drop j.val)
                  else 0)) := by
      intro i
      rw [List.sum_map_wordSplits]
      have hsplit_j : ∀ j : Fin (v.length + 1),
          List.shufSum (wordConvPow X.evalWord m) (u.take i.val) (v.take j.val) *
              List.shufSum X.evalWord (u.drop i.val) (v.drop j.val) =
            ∑ a ∈ Finset.range (m + 1), (m.choose a : ℕ) •
              ((if v.drop j.val = [] then
                  (wordConvPow X.evalWord a (u.take i.val) * X.evalWord (u.drop i.val)) *
                    wordConvPow X.evalWord (m - a) (v.take j.val)
                else 0) +
                (if u.drop i.val = [] then
                  wordConvPow X.evalWord a (u.take i.val) *
                    (wordConvPow X.evalWord (m - a) (v.take j.val) * X.evalWord (v.drop j.val))
                else 0)) := by
        intro j
        have hlen1 : (u.take i.val).length + (v.take j.val).length ≤ k := by simp; omega
        have hlen2 : (u.drop i.val).length + (v.drop j.val).length ≤ k := by simp; omega
        rw [ih (u.take i.val) (v.take j.val) hlen1, hX.shufSum_eq hlen2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_mul_assoc]
        congr 1
        by_cases hvd : v.drop j.val = [] <;> by_cases hud : u.drop i.val = []
        · simp [hvd, hud, evalWord_nil, hX.1]
        · simp only [hvd, ↓reduceIte, hud, add_zero]
          ring
        · simp [hvd, hud, mul_assoc]
        · simp [hvd, hud]
      rw [Finset.sum_congr rfl (fun j _ ↦ hsplit_j j), Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.smul_sum]
      congr 1
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (Fin.last v.length)]
        · simp
        · intro j _ hj
          have hj_le : j.val ≤ v.length := Nat.le_of_lt_succ j.isLt
          have hjne : v.drop j.val ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [List.length_drop, List.length_nil] at this
            exact hj (Fin.ext (by simp only [Fin.val_last]; omega))
          simp [hjne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hvd : v.drop j.val = []
        · simp [hvd, hX.1]
        · by_cases hud : u.drop i.val = [] <;> simp [hvd, hud]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_comm]
    have hsplit_a : ∀ a ∈ Finset.range (m + 1),
        ∑ i : Fin (u.length + 1), (m.choose a : ℕ) •
            ((wordConvPow X.evalWord a (u.take i.val) * X.evalWord (u.drop i.val)) *
                wordConvPow X.evalWord (m - a) v +
              wordConvPow X.evalWord a (u.take i.val) *
                ∑ j : Fin (v.length + 1),
                  (if v.drop j.val = [] then 0 else
                    if u.drop i.val = [] then
                      wordConvPow X.evalWord (m - a) (v.take j.val) * X.evalWord (v.drop j.val)
                    else 0)) =
          (m.choose a : ℕ) •
            (wordConvPow X.evalWord (a + 1) u * wordConvPow X.evalWord (m - a) v +
              wordConvPow X.evalWord a u * wordConvPow X.evalWord (m - a + 1) v) := by
      intro a _
      rw [← Finset.smul_sum]
      congr 1
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul, wordConvPow_succ, List.wordConv_def, List.sum_map_wordSplits]
      · rw [Finset.sum_eq_single (Fin.last u.length)]
        · simp only [Fin.val_last, List.take_length, List.drop_length, ↓reduceIte]
          congr 1
          rw [wordConvPow_succ, List.wordConv_def, List.sum_map_wordSplits]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hvd : v.drop j.val = []
          · simp [hvd, evalWord_nil, hX.1]
          · simp [hvd]
        · intro i _ hi
          have hi_le : i.val ≤ u.length := Nat.le_of_lt_succ i.isLt
          have hudrop : u.drop i.val ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [List.length_drop, List.length_nil] at this
            exact hi (Fin.ext (by simp only [Fin.val_last]; omega))
          simp [hudrop]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hsplit_a]
    have hsum1 :
        ∑ a ∈ Finset.range (m + 1), (m.choose a : ℕ) •
          (wordConvPow X.evalWord (a + 1) u * wordConvPow X.evalWord (m - a) v +
            wordConvPow X.evalWord a u * wordConvPow X.evalWord (m - a + 1) v) =
        (∑ a ∈ Finset.range (m + 1), (m.choose a : ℕ) •
          (wordConvPow X.evalWord (a + 1) u * wordConvPow X.evalWord (m - a) v)) +
        (∑ a ∈ Finset.range (m + 1), (m.choose a : ℕ) •
          (wordConvPow X.evalWord a u * wordConvPow X.evalWord (m - a + 1) v)) := by
      simp only [smul_add, Finset.sum_add_distrib]
    rw [hsum1]
    conv_rhs => rw [Finset.sum_range_succ' _ (m + 1)]
    conv_rhs => rw [Finset.sum_range_succ _ m]
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_smul, Nat.choose_self, Nat.sub_self]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ]
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.sub_self, one_smul, Nat.choose_zero_right, Nat.sub_zero]
    have hmid :
        ∑ i ∈ Finset.range m, ((m + 1).choose (i + 1) : ℕ) •
          (wordConvPow X.evalWord (i + 1) u * wordConvPow X.evalWord (m + 1 - (i + 1)) v) =
        (∑ i ∈ Finset.range m, (m.choose i : ℕ) •
          (wordConvPow X.evalWord (i + 1) u * wordConvPow X.evalWord (m - i) v)) +
        (∑ i ∈ Finset.range m, (m.choose (i + 1) : ℕ) •
          (wordConvPow X.evalWord (i + 1) u * wordConvPow X.evalWord (m - i) v)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, add_nsmul, Nat.add_sub_add_right]
    have hshift :
        ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℕ) •
          (wordConvPow X.evalWord (i + 1) u * wordConvPow X.evalWord (m - (i + 1) + 1) v) =
        ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℕ) •
          (wordConvPow X.evalWord (i + 1) u * wordConvPow X.evalWord (m - i) v) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hsub : m - (i + 1) + 1 = m - i := by omega
      rw [hsub]
    rw [hmid, hshift]
    abel

private lemma sum_range_triangle {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → ℕ → R) :
    ∑ m ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (m + 1), f a (m - a) =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a), f a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun a ↦ ∑ b ∈ Finset.range (k + 2 - a), f a b)]
    have hlast : ∑ b ∈ Finset.range (k + 2 - (k + 1)), f (k + 1) b = f (k + 1) 0 := by
      have : k + 2 - (k + 1) = 1 := by omega
      rw [this, Finset.sum_range_one]
    rw [hlast]
    have hsplit : ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 2 - a), f a b =
        ∑ a ∈ Finset.range (k + 1),
          (∑ b ∈ Finset.range (k + 1 - a), f a b + f a (k + 1 - a)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : k + 2 - a = (k + 1 - a) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_range_succ (fun a ↦ f a (k + 1 - a))]
    simp only [Nat.sub_self, add_assoc]

private lemma pow_evalWord_eq_zero_of_lt {R ι : Type*} [Semiring R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) {m : ℕ} {w : List ι}
    (hm : w.length < m) :
    (X ^ m).evalWord w = 0 := by
  by_cases hwk : w.length ≤ k
  · rw [evalWord_of_length_le _ hwk]
    exact coeff_eq_zero_of_mem_truncTailIdeal (pow_mem_truncTailIdeal_of_mem_augIdeal hX m) hm _
  · exact evalWord_of_lt_length _ (Nat.lt_of_not_ge hwk)

/-- Over any commutative `ℚ`-algebra `R` and arbitrary alphabet `ι`, exponentiating a primitive
tensor `X` produces an element satisfying Ree's shuffle relations. -/
theorem hasShuffleRelations_exp_of_isPrimitive {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X.IsPrimitive) :
    (IsNilpotent.exp X).HasShuffleRelations := by
  let _ := ratAlg R ι k
  rw [hasShuffleRelations_iff_evalWord]
  refine ⟨by rw [evalWord_nil, levelZero_exp hX.mem_augIdeal], fun u v huv ↦ ?_⟩
  have hu : u.length ≤ k := by omega
  have hv : v.length ≤ k := by omega
  have hev_exp : ∀ w : List ι, w.length ≤ k →
      (IsNilpotent.exp X).evalWord w =
        ∑ m ∈ Finset.range (k + 1), (m.factorial : ℚ)⁻¹ • (X ^ m).evalWord w := by
    intro w hw
    rw [exp_eq_sum_range hX.mem_augIdeal, evalWord_of_length_le _ hw, coeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_smul, evalWord_of_length_le _ hw]
  rw [hev_exp u hu, hev_exp v hv]
  have hshuf_exp : List.shufSum (IsNilpotent.exp X).evalWord u v =
      ∑ m ∈ Finset.range (k + 1), (m.factorial : ℚ)⁻¹ • List.shufSum (X ^ m).evalWord u v := by
    have h0 : List.shufSum (IsNilpotent.exp X).evalWord u v =
        List.shufSum (fun z ↦ ∑ m ∈ Finset.range (k + 1),
          (m.factorial : ℚ)⁻¹ • (X ^ m).evalWord z) u v :=
      shufSum_congr_eval fun z hz ↦
        hev_exp z ((List.length_mem_shuffleWords hz).trans_le huv)
    rw [h0, List.shufSum_finset_sum]
    refine Finset.sum_congr rfl fun m _ ↦ List.shufSum_smul _ _ _ _
  rw [hshuf_exp]
  have hshuf_pow : ∀ m ∈ Finset.range (k + 1),
      (m.factorial : ℚ)⁻¹ • List.shufSum (X ^ m).evalWord u v =
        ∑ a ∈ Finset.range (m + 1),
          ((a.factorial : ℚ)⁻¹ • (X ^ a).evalWord u) *
            (((m - a).factorial : ℚ)⁻¹ • (X ^ (m - a)).evalWord v) := by
    intro m _
    have hc : List.shufSum (X ^ m).evalWord u v = List.shufSum (wordConvPow X.evalWord m) u v :=
      shufSum_congr_eval fun z hz ↦
        evalWord_pow_eq_wordConvPow X m z ((List.length_mem_shuffleWords hz).trans_le huv)
    rw [hc, shufSum_wordConvPow hX m u v huv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← evalWord_pow_eq_wordConvPow X a u hu, ← evalWord_pow_eq_wordConvPow X (m - a) v hv]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]
    congr 1
    have hfac := Nat.choose_mul_factorial_mul_factorial ham
    have hfacQ : (m.choose a : ℚ) * (a.factorial : ℚ) * ((m - a).factorial : ℚ) =
        (m.factorial : ℚ) := by exact_mod_cast hfac
    have hm_ne : (m.factorial : ℚ) ≠ 0 := by positivity
    have ha_ne : (a.factorial : ℚ) ≠ 0 := by positivity
    have hma_ne : ((m - a).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    linarith [hfacQ]
  rw [Finset.sum_congr rfl hshuf_pow]
  symm
  rw [sum_range_triangle k fun a b ↦
    ((a.factorial : ℚ)⁻¹ • (X ^ a).evalWord u) * ((b.factorial : ℚ)⁻¹ • (X ^ b).evalWord v),
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hsplit : Finset.range (k + 1) =
      Finset.range (k + 1 - a) ∪ Finset.Ico (k + 1 - a) (k + 1) := by
    ext b; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k + 1 - a)) (Finset.Ico (k + 1 - a) (k + 1)) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have := Finset.mem_range.mp hb1
    have := (Finset.mem_Ico.mp hb2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ b ∈ Finset.Ico (k + 1 - a) (k + 1),
      ((a.factorial : ℚ)⁻¹ • (X ^ a).evalWord u) *
        ((b.factorial : ℚ)⁻¹ • (X ^ b).evalWord v) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hba : k < a + b := by have := (Finset.mem_Ico.mp hb).1; omega
    by_cases hau : u.length < a
    · rw [pow_evalWord_eq_zero_of_lt hX.mem_augIdeal hau, smul_zero, zero_mul]
    · have hbv : v.length < b := by omega
      rw [pow_evalWord_eq_zero_of_lt hX.mem_augIdeal hbv, smul_zero, mul_zero]
  rw [hzero, add_zero]

private lemma pow_sub_pow_mem_truncTailIdeal_succ {R ι : Type*} [Ring R] {k n : ℕ}
    (hn : 1 ≤ n) {X X₀ : TruncatedTensor R ι k}
    (hX₀ : X₀ ∈ augIdeal R ι k) (hdiff : X - X₀ ∈ truncTailIdeal R ι k n) :
    ∀ r : ℕ, 2 ≤ r → X ^ r - X₀ ^ r ∈ truncTailIdeal R ι k (n + 1)
  | 0, hr => absurd hr (by omega)
  | 1, hr => absurd hr (by omega)
  | 2, _ => by
    have hX : X ∈ augIdeal R ι k := by
      rw [show X = X₀ + (X - X₀) by abel]
      exact (augIdeal R ι k).add_mem hX₀ (truncTailIdeal_mono hn hdiff)
    have hdecomp : X ^ 2 - X₀ ^ 2 = (X - X₀) * X + X₀ * (X - X₀) := by
      simp only [sq, sub_mul, mul_sub]; abel
    rw [hdecomp]
    exact (truncTailIdeal R ι k (n + 1)).add_mem
      (truncTailIdeal_mono (by omega : n + 1 ≤ n + 1) (mul_mem_truncTailIdeal hdiff hX))
      (truncTailIdeal_mono (by omega : n + 1 ≤ 1 + n) (mul_mem_truncTailIdeal hX₀ hdiff))
  | r + 3, _ => by
    have hprev := pow_sub_pow_mem_truncTailIdeal_succ hn hX₀ hdiff (r + 2) (by omega)
    have hX : X ∈ augIdeal R ι k := by
      rw [show X = X₀ + (X - X₀) by abel]
      exact (augIdeal R ι k).add_mem hX₀ (truncTailIdeal_mono hn hdiff)
    have hdecomp : X ^ (r + 3) - X₀ ^ (r + 3) =
        (X ^ (r + 2) - X₀ ^ (r + 2)) * X + X₀ ^ (r + 2) * (X - X₀) := by
      simp only [pow_succ, sub_mul, mul_sub]; abel
    have hX₀_pow : X₀ ^ (r + 2) ∈ augIdeal R ι k :=
      truncTailIdeal_mono (by omega : 1 ≤ r + 2)
        (pow_mem_truncTailIdeal_of_mem_augIdeal hX₀ (r + 2))
    rw [hdecomp]
    exact (truncTailIdeal R ι k (n + 1)).add_mem
      (Ideal.mul_mem_right X _ hprev)
      (truncTailIdeal_mono (by omega : n + 1 ≤ 1 + n) (mul_mem_truncTailIdeal hX₀_pow hdiff))

/-- Over any commutative `ℚ`-algebra `R` and arbitrary alphabet `ι`, if `X ∈ augIdeal R ι k`
and `IsNilpotent.exp X` satisfies Ree's shuffle relations, then `X` is primitive. -/
theorem isPrimitive_of_hasShuffleRelations_exp {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k)
    (hexp : (IsNilpotent.exp X).HasShuffleRelations) :
    X.IsPrimitive := by
  let _ := ratAlg R ι k
  refine ⟨mem_augIdeal_iff.mp hX, ?_⟩
  have hmain : ∀ n : ℕ, n ≤ k → ∀ u v : List ι,
      u ≠ [] → v ≠ [] → u.length + v.length = n → List.shufSum X.evalWord u v = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnk u v hu hv huv
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
      have hn2 : 2 ≤ n := by omega
      let X₀ : TruncatedTensor R ι k :=
        ⟨fun j w ↦ if j.val < n then X.coeff j w else 0⟩
      have hX₀_aug : X₀ ∈ augIdeal R ι k := by
        rw [mem_augIdeal_iff]
        change (if (0 : ℕ) < n then X.levelZero else 0) = 0
        simp [show 0 < n by omega, mem_augIdeal_iff.mp hX]
      have hX₀_prim : X₀.IsPrimitive := by
        refine ⟨mem_augIdeal_iff.mp hX₀_aug, fun p q hp hq hpq ↦ ?_⟩
        by_cases hlt : p.length + q.length < n
        · have heq : List.shufSum X₀.evalWord p q = List.shufSum X.evalWord p q := by
            refine shufSum_congr_eval fun z hz ↦ ?_
            have hzlen := List.length_mem_shuffleWords hz
            have hzk : z.length ≤ k := by omega
            rw [evalWord_of_length_le _ hzk, evalWord_of_length_le _ hzk]
            change (if z.length < n then X.coeff ⟨z.length, _⟩ _ else 0) = _
            simp [show z.length < n by omega]
          rw [heq]
          exact ih (p.length + q.length) hlt (by omega) p q hp hq rfl
        · have hzero : List.shufSum X₀.evalWord p q = List.shufSum (fun _ ↦ (0 : R)) p q := by
            refine shufSum_congr_eval fun z hz ↦ ?_
            have hzlen := List.length_mem_shuffleWords hz
            by_cases hzk : z.length ≤ k
            · rw [evalWord_of_length_le _ hzk]
              change (if z.length < n then X.coeff ⟨z.length, _⟩ _ else 0) = 0
              simp [show ¬ z.length < n by omega]
            · exact evalWord_of_lt_length _ (Nat.lt_of_not_ge hzk)
          rw [hzero, List.shufSum_zero]
      have hX₀_exp := hasShuffleRelations_exp_of_isPrimitive hX₀_prim
      have hdiff : X - X₀ ∈ truncTailIdeal R ι k n := fun j hj ↦ by
        ext w
        rw [coeff_sub, Pi.zero_apply]
        change X.coeff j w - (if j.val < n then X.coeff j w else 0) = 0
        simp [hj]
      have hexp_diff : IsNilpotent.exp X - IsNilpotent.exp X₀ - (X - X₀) ∈
          truncTailIdeal R ι k (n + 1) := by
        cases k with
        | zero => omega
        | succ k' =>
          rw [exp_eq_sum_range hX, exp_eq_sum_range hX₀_aug, ← Finset.sum_sub_distrib]
          have hterm : ∀ r ∈ Finset.range (k' + 2),
              ((r.factorial : ℚ)⁻¹ • X ^ r - (r.factorial : ℚ)⁻¹ • X₀ ^ r) =
                (r.factorial : ℚ)⁻¹ • (X ^ r - X₀ ^ r) := fun r _ ↦ (smul_sub _ _ _).symm
          rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_self, smul_zero,
            add_zero, zero_add, Nat.factorial_one, pow_one, one_smul, add_sub_cancel_right]
          refine (truncTailIdeal R ι (k' + 1) (n + 1)).sum_mem fun r _ ↦ ?_
          exact smul_mem_truncTailIdeal _
            (pow_sub_pow_mem_truncTailIdeal_succ (by omega : 1 ≤ n)
              hX₀_aug hdiff (r + 2) (by omega))
      have hev_lt : ∀ w : List ι, w.length < n →
          (IsNilpotent.exp X).evalWord w = (IsNilpotent.exp X₀).evalWord w := by
        intro w hw
        have h1 : IsNilpotent.exp X - IsNilpotent.exp X₀ ∈ truncTailIdeal R ι k n := by
          have := (truncTailIdeal R ι k n).add_mem
            (truncTailIdeal_mono (by omega : n ≤ n + 1) hexp_diff) hdiff
          simpa using this
        have hwle : w.length ≤ k := by omega
        have hc := coeff_eq_zero_of_mem_truncTailIdeal h1 (j := ⟨w.length, Nat.lt_succ_of_le hwle⟩)
          hw (fun i ↦ w[i.val])
        rw [coeff_sub, sub_eq_zero] at hc
        rwa [evalWord_of_length_le _ hwle, evalWord_of_length_le _ hwle]
      have hev_eq : ∀ z : List ι, z.length = n →
          (IsNilpotent.exp X).evalWord z = (IsNilpotent.exp X₀).evalWord z + X.evalWord z := by
        intro z hz
        have hzk : z.length ≤ k := by omega
        have hc := coeff_eq_zero_of_mem_truncTailIdeal hexp_diff
          (j := ⟨z.length, Nat.lt_succ_of_le hzk⟩) (by omega : z.length < n + 1)
          (fun i ↦ z[i.val])
        have hX₀_z : (X₀.coeff ⟨z.length, Nat.lt_succ_of_le hzk⟩ fun i ↦ z[i.val]) = 0 := by
          change (if z.length < n then X.coeff ⟨z.length, _⟩ _ else 0) = 0
          simp [hz]
        rw [coeff_sub, coeff_sub, sub_eq_zero, sub_eq_iff_eq_add] at hc
        rw [evalWord_of_length_le _ hzk, evalWord_of_length_le _ hzk,
          evalWord_of_length_le _ hzk, hc, coeff_sub, hX₀_z, sub_zero]
        ring
      have hshuf_eq : List.shufSum (IsNilpotent.exp X).evalWord u v =
          List.shufSum (IsNilpotent.exp X₀).evalWord u v + List.shufSum X.evalWord u v := by
        have h0 : List.shufSum (IsNilpotent.exp X).evalWord u v =
            List.shufSum (fun z ↦ (IsNilpotent.exp X₀).evalWord z + X.evalWord z) u v :=
          shufSum_congr_eval fun z hz ↦
            hev_eq z ((List.length_mem_shuffleWords hz).trans huv)
        rw [h0, List.shufSum_add]
      have hexp_shuf := (hasShuffleRelations_iff_evalWord.mp hexp).2 u v (by omega)
      have hexp0_shuf := (hasShuffleRelations_iff_evalWord.mp hX₀_exp).2 u v (by omega)
      rw [← hev_lt u (by omega), ← hev_lt v (by omega)] at hexp0_shuf
      rw [← hexp_shuf, ← hexp0_shuf] at hshuf_eq
      have hadd : List.shufSum (IsNilpotent.exp X₀).evalWord u v + List.shufSum X.evalWord u v =
          List.shufSum (IsNilpotent.exp X₀).evalWord u v + 0 := by
        simpa using hshuf_eq.symm
      exact add_left_cancel hadd
  exact fun u v hu hv huv ↦ hmain (u.length + v.length) huv u v hu hv rfl

/-- Over any commutative `ℚ`-algebra `R` and arbitrary alphabet `ι`, an element
`X ∈ augIdeal R ι k` has `IsNilpotent.exp X` in `shuffleSubmonoid` iff `X` is primitive. -/
theorem hasShuffleRelations_exp_iff_isPrimitive {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {X : TruncatedTensor R ι k} (hX : X ∈ augIdeal R ι k) :
    (IsNilpotent.exp X).HasShuffleRelations ↔ X.IsPrimitive :=
  ⟨isPrimitive_of_hasShuffleRelations_exp hX, hasShuffleRelations_exp_of_isPrimitive⟩

/-- Over any commutative `ℚ`-algebra `R` and arbitrary alphabet `ι`, the finite logarithm
`IsNilpotent.log S` of any tensor `S` satisfying Ree's shuffle relations is primitive. -/
theorem isPrimitive_log_of_hasShuffleRelations {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.HasShuffleRelations) :
    (IsNilpotent.log S).IsPrimitive := by
  refine isPrimitive_of_hasShuffleRelations_exp (log_mem_augIdeal hS.1) ?_
  rwa [exp_log_of_levelZero_eq_one hS.1]

/-- Over any commutative `ℚ`-algebra `R` and arbitrary alphabet `ι`, `S.HasShuffleRelations` holds
iff `S.levelZero = 1` and `IsNilpotent.log S` is primitive. -/
theorem hasShuffleRelations_iff_isPrimitive_log {R ι : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {S : TruncatedTensor R ι k} :
    S.HasShuffleRelations ↔ S.levelZero = 1 ∧ (IsNilpotent.log S).IsPrimitive := by
  refine ⟨fun hS ↦ ⟨hS.1, isPrimitive_log_of_hasShuffleRelations hS⟩, ?_⟩
  rintro ⟨hS0, hlog⟩
  have h := hasShuffleRelations_exp_of_isPrimitive hlog
  rwa [exp_log_of_levelZero_eq_one hS0] at h

/-- Every element of `TruncatedTensor.freeNilpotentLie R ι k` exponentiates into Ree's shuffle
locus `HasShuffleRelations`. -/
theorem hasShuffleRelations_exp_of_mem_freeNilpotentLie {R ι : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} {X : TruncatedTensor R ι k} (hX : X ∈ freeNilpotentLie R ι k) :
    (IsNilpotent.exp X).HasShuffleRelations :=
  hasShuffleRelations_exp_of_isPrimitive (isPrimitive_of_mem_freeNilpotentLie hX)

/-- Every element of `TruncatedTensor.freeNilpotentLie R ι k` exponentiates into
`shuffleSubmonoid R ι k`. -/
theorem exp_mem_shuffleSubmonoid_of_mem_freeNilpotentLie {R ι : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} {X : TruncatedTensor R ι k} (hX : X ∈ freeNilpotentLie R ι k) :
    IsNilpotent.exp X ∈ shuffleSubmonoid R ι k :=
  hasShuffleRelations_exp_of_mem_freeNilpotentLie hX

/-- Every element of `TruncatedTensor.freeNilpotentLie R ι k` exponentiates to a unit in
`shuffleUnitsSubgroup R ι k`. -/
theorem exp_mem_shuffleUnitsSubgroup_of_mem_freeNilpotentLie {R ι : Type*} [CommRing R]
    [Algebra ℚ R] {k : ℕ} {X : TruncatedTensor R ι k} (hX : X ∈ freeNilpotentLie R ι k) :
    (hasShuffleRelations_exp_of_mem_freeNilpotentLie hX).isAntipodeInvertible.toUnits ∈
      shuffleUnitsSubgroup R ι k :=
  hasShuffleRelations_exp_of_mem_freeNilpotentLie hX

end ArbitraryAlphabetRee

end TruncatedTensor
