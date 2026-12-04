module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.ZMod.Basic

/-!
# Circular Words, Factor Avoidance, Cyclic-Shift Divisibility, and Transfer-Matrix Traces

This module develops the general combinatorial theory of circular words of length `n` over an
alphabet `α` represented as functions `w : ZMod n → α`:

1. **Cyclic rotations, contiguous circular slices, and circular factor avoidance**:
   cyclic rotation `CircularWord.rotate`, length-`m` circular window extraction
   `CircularWord.slice`, single-factor and factor-set avoidance (`CircularWord.AvoidsFactor`,
   `CircularWord.AvoidsFactorSet`), and the finite set `CircularWord.avoidingFinset` of avoiding
   circular words over a finite alphabet.
2. **Cyclic-shift prime divisibility (Golomb–Vatter–Edlin–Zeilberger principle)**:
   for any prime `p` and any rotation-invariant family `S : Finset (ZMod p → α)`,
   `S.card` is congruent modulo `p` to the number of constant circular words in `S`
   (`CircularWord.card_modEq_card_const_of_rotate_mem`). Immediate corollaries include prime
   divisibility when no constant words belong to `S`
   (`CircularWord.prime_dvd_card_of_rotate_mem_of_const_notMem`), Golomb's combinatorial proof of
   Fermat's Little Theorem (`CircularWord.card_pow_prime_modEq`), and prime congruences and
   divisibility for circular factor avoidance (`CircularWord.card_avoidingFinset_prime_modEq`,
   `CircularWord.prime_dvd_card_avoidingFinset`, `CircularWord.prime_dvd_ncard_avoidsFactorSet`).
3. **Transfer-matrix closed-walk counting identity**:
   for any finite state space `Q` with decidable adjacency relation `adj : Q → Q → Prop`, the
   number of length-`n` closed directed walks `γ : ZMod n → Q` equals the trace of the `n`-th
   power of the adjacency matrix (`CircularWord.card_closedWalks_eq_trace_pow`), together with its
   integer-valued transfer-matrix corollary (`CircularWord.card_closedWalks_int_eq_trace_pow`).
4. **Concrete positive and negative sharpness witnesses**:
   binary circular words avoiding `{[0, 0, 0], [1, 1]}` have cardinality `3` at prime length `3`
   (`3 ∣ 3`) and cardinality `2` at composite length `4` (`¬ 4 ∣ 2`).

## Main declarations

- `CircularWord.rotate`, `CircularWord.slice`, `CircularWord.AvoidsFactor`,
  `CircularWord.AvoidsFactorSet`, `CircularWord.avoidingFinset`:
  cyclic shifts, contiguous circular windows, circular factor avoidance, and the finite set of
  avoiding circular words.
- `CircularWord.card_modEq_card_const_of_rotate_mem`,
  `CircularWord.prime_dvd_card_of_rotate_mem_of_const_notMem`,
  `CircularWord.card_pow_prime_modEq`, `CircularWord.prime_dvd_card_pow_sub`,
  `CircularWord.card_avoidingFinset_prime_modEq`,
  `CircularWord.prime_dvd_card_avoidingFinset`,
  `CircularWord.prime_dvd_ncard_avoidsFactorSet`:
  cyclic-shift prime congruence, Golomb's combinatorial Fermat's Little Theorem, and prime
  divisibility for circular factor-avoiding words.
- `CircularWord.adjMatrix`, `CircularWord.closedWalks`,
  `CircularWord.card_closedWalks_eq_trace_pow`,
  `CircularWord.card_closedWalks_int_eq_trace_pow`:
  transfer-matrix adjacency matrix, closed directed walks indexed by `ZMod n`, and the exact
  trace-power counting identity over `ℕ` and `ℤ`.
- `CircularWord.card_avoidingFinset_binary_len_three`,
  `CircularWord.card_avoidingFinset_binary_len_four`,
  `CircularWord.not_four_dvd_card_avoidingFinset_binary_len_four`:
  concrete prime-length divisibility and composite-length sharpness witnesses.
-/

@[expose] public section

namespace CircularWord

section CircularWords

variable {α : Type*} {n : ℕ}

/-- Cyclic rotation of a circular word `w : ZMod n → α` by shift `k : ZMod n`, defined pointwise
by `(rotate k w) i = w (i + k)`. -/
def rotate (k : ZMod n) (w : ZMod n → α) : ZMod n → α :=
  fun i ↦ w (i + k)

lemma rotate_def (k : ZMod n) (w : ZMod n → α) :
    rotate k w = fun i ↦ w (i + k) :=
  rfl

@[simp, grind =]
lemma rotate_apply (k : ZMod n) (w : ZMod n → α) (i : ZMod n) :
    rotate k w i = w (i + k) :=
  rfl

@[simp, grind =]
lemma rotate_zero (w : ZMod n → α) : rotate 0 w = w := by
  ext i
  simp only [rotate_apply, add_zero]

@[simp, grind =]
lemma rotate_add (j k : ZMod n) (w : ZMod n → α) :
    rotate j (rotate k w) = rotate (j + k) w := by
  ext i
  simp only [rotate_apply, add_assoc]

/-- The contiguous circular slice of length `m` extracted from `w : ZMod n → α` starting at
index `i : ZMod n`. -/
def slice (w : ZMod n → α) (i : ZMod n) (m : ℕ) : List α :=
  List.ofFn fun j : Fin m ↦ w (i + j)

lemma slice_def (w : ZMod n → α) (i : ZMod n) (m : ℕ) :
    slice w i m = List.ofFn fun j : Fin m ↦ w (i + j) :=
  rfl

@[simp, grind =]
lemma length_slice (w : ZMod n → α) (i : ZMod n) (m : ℕ) :
    (slice w i m).length = m := by
  simp only [slice, List.length_ofFn]

@[simp, grind =]
lemma slice_zero (w : ZMod n → α) (i : ZMod n) :
    slice w i 0 = [] := by
  simp only [slice, List.ofFn_zero]

@[simp, grind =]
lemma slice_succ (w : ZMod n → α) (i : ZMod n) (m : ℕ) :
    slice w i (m + 1) = w i :: slice w (i + 1) m := by
  simp only [slice, List.ofFn_succ, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  congr 1
  refine congrArg List.ofFn (funext fun j ↦ ?_)
  congr 1
  rw [add_comm ((j : ℕ) : ZMod n) 1, add_assoc]

@[simp, grind =]
lemma slice_rotate (k : ZMod n) (w : ZMod n → α) (i : ZMod n) (m : ℕ) :
    slice (rotate k w) i m = slice w (i + k) m := by
  simp only [slice, rotate_apply]
  refine congrArg List.ofFn (funext fun j ↦ ?_)
  congr 1
  exact add_right_comm i ((j : ℕ) : ZMod n) k

@[simp]
lemma slice_const (c : α) (i : ZMod n) (m : ℕ) :
    slice (fun _ : ZMod n ↦ c) i m = List.replicate m c := by
  induction m generalizing i with
  | zero => simp only [slice_zero, List.replicate_zero]
  | succ m ih => simp only [slice_succ, ih, List.replicate_succ]

/-- A circular word `w : ZMod n → α` avoids a finite word `u : List α` as a contiguous circular
factor if no cyclic slice of `w` of length `u.length` equals `u`. -/
def AvoidsFactor (u : List α) (w : ZMod n → α) : Prop :=
  ∀ i : ZMod n, slice w i u.length ≠ u

/-- Definitional characterization of `AvoidsFactor u w`. -/
@[grind =]
lemma avoidsFactor_iff {u : List α} {w : ZMod n → α} :
    AvoidsFactor u w ↔ ∀ i : ZMod n, slice w i u.length ≠ u :=
  Iff.rfl

/-- Circular factor avoidance is preserved under cyclic rotation. -/
lemma AvoidsFactor.rotate {u : List α} {w : ZMod n → α} (hw : AvoidsFactor u w) (k : ZMod n) :
    AvoidsFactor u (rotate k w) := by
  intro i
  rw [slice_rotate]
  exact hw (i + k)

@[simp, grind =]
lemma avoidsFactor_rotate_iff {u : List α} {w : ZMod n → α} (k : ZMod n) :
    AvoidsFactor u (rotate k w) ↔ AvoidsFactor u w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rotate k⟩
  simpa only [rotate_add, neg_add_cancel, rotate_zero] using h.rotate (-k)

/-- A constant circular word over `ZMod n` never avoids any monochromatic word
`List.replicate m c` of the same letter `c`. -/
lemma not_avoidsFactor_const_replicate (m : ℕ) (c : α) :
    ¬ AvoidsFactor (List.replicate m c) (fun _ : ZMod n ↦ c) := by
  intro h
  have h0 := h 0
  simp only [List.length_replicate, slice_const, ne_eq, not_true_eq_false] at h0

/-- A circular word `w : ZMod n → α` avoids a set of forbidden factors `F : Set (List α)` if it
avoids every word `u ∈ F`. -/
def AvoidsFactorSet (F : Set (List α)) (w : ZMod n → α) : Prop :=
  ∀ u ∈ F, AvoidsFactor u w

/-- Definitional characterization of `AvoidsFactorSet F w`. -/
@[grind =]
lemma avoidsFactorSet_iff {F : Set (List α)} {w : ZMod n → α} :
    AvoidsFactorSet F w ↔ ∀ u ∈ F, AvoidsFactor u w :=
  Iff.rfl

/-- Avoidance of a factor set is preserved under cyclic rotation. -/
lemma AvoidsFactorSet.rotate {F : Set (List α)} {w : ZMod n → α}
    (hw : AvoidsFactorSet F w) (k : ZMod n) :
    AvoidsFactorSet F (rotate k w) :=
  fun u hu ↦ (hw u hu).rotate k

@[simp, grind =]
lemma avoidsFactorSet_rotate_iff {F : Set (List α)} {w : ZMod n → α} (k : ZMod n) :
    AvoidsFactorSet F (rotate k w) ↔ AvoidsFactorSet F w :=
  ⟨fun h u hu ↦ (avoidsFactor_rotate_iff k).mp (h u hu), fun h ↦ h.rotate k⟩

/-- Antitonicity of `AvoidsFactorSet`: if `F ⊆ G` and `w` avoids `G`, then `w` avoids `F`. -/
lemma AvoidsFactorSet.anti {F G : Set (List α)} (hFG : F ⊆ G) {w : ZMod n → α}
    (hw : AvoidsFactorSet G w) : AvoidsFactorSet F w :=
  fun u hu ↦ hw u (hFG hu)

/-- The finite set of circular words `w : ZMod n → α` avoiding every forbidden factor in `F`. -/
noncomputable def avoidingFinset (α : Type*) [Fintype α] (n : ℕ) [NeZero n]
    (F : Set (List α)) : Finset (ZMod n → α) :=
  @Finset.filter (ZMod n → α) (AvoidsFactorSet F) (Classical.decPred _) Finset.univ

@[simp, grind =]
lemma mem_avoidingFinset [Fintype α] [NeZero n] {F : Set (List α)} {w : ZMod n → α} :
    w ∈ avoidingFinset α n F ↔ AvoidsFactorSet F w := by
  classical
  simp only [avoidingFinset, Finset.mem_filter, Finset.mem_univ, true_and]

end CircularWords

section CyclicShiftDivisibility

variable {α : Type*}

private lemma eq_const_of_rotate_eq_of_prime {p : ℕ} (hp : p.Prime)
    {w : ZMod p → α} {k : ZMod p} (hk : k ≠ 0) (hrot : rotate k w = w) :
    ∃ c : α, w = fun _ ↦ c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : k.val.Coprime p := by
    apply Nat.Coprime.symm
    rwa [hp.coprime_iff_not_dvd, ← CharP.cast_eq_zero_iff (ZMod p), ZMod.natCast_zmod_val]
  have hunit : IsUnit k := by
    rw [← ZMod.natCast_zmod_val k]
    exact (ZMod.isUnit_iff_coprime k.val p).mpr hcop
  obtain ⟨u, rfl⟩ := hunit
  refine ⟨w 0, funext fun i ↦ ?_⟩
  have hstep : ∀ m : ℕ, w ((m : ZMod p) * (u : ZMod p)) = w 0 := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, zero_mul]
    | succ m ih =>
      have h1 : ((m + 1 : ℕ) : ZMod p) * (u : ZMod p) =
          (m : ZMod p) * (u : ZMod p) + (u : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [h1]
      have hrot_at := congrFun hrot ((m : ZMod p) * (u : ZMod p))
      simpa only [rotate_apply] using hrot_at.trans ih
  have hi : i = (((i * (u⁻¹ : (ZMod p)ˣ)).val : ℕ) : ZMod p) * (u : ZMod p) := by
    rw [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one]
  rw [hi, hstep]

private lemma rotate_injective_of_nonconst {p : ℕ} (hp : p.Prime)
    {w : ZMod p → α} (hnc : ∀ c : α, w ≠ fun _ ↦ c) :
    Function.Injective (fun k : ZMod p ↦ rotate k w) := by
  intro j k hjk
  by_contra hne
  have hdiff : j - k ≠ 0 := sub_ne_zero.mpr hne
  have hfix : rotate (j - k) w = w := by
    have h1 := congrArg (rotate (-k)) hjk
    rw [rotate_add, rotate_add, neg_add_cancel, rotate_zero, add_comm (-k) j,
      ← sub_eq_add_neg] at h1
    exact h1
  obtain ⟨c, hc⟩ := eq_const_of_rotate_eq_of_prime hp hdiff hfix
  exact hnc c hc

private lemma prime_dvd_card_of_rotate_mem_of_nonconst {p : ℕ} [NeZero p]
    (hp : p.Prime) {T : Finset (ZMod p → α)}
    (hrot : ∀ w ∈ T, ∀ k : ZMod p, rotate k w ∈ T)
    (hnc : ∀ w ∈ T, ∀ c : α, w ≠ fun _ ↦ c) :
    p ∣ T.card := by
  classical
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · subst hcard
      simp only [Finset.card_empty, dvd_zero]
    · let orb : Finset (ZMod p → α) := Finset.univ.image (fun k : ZMod p ↦ rotate k w)
      have horb_sub : orb ⊆ T := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
        exact hrot w hw k
      have horb_card : orb.card = p := by
        rw [Finset.card_image_of_injective _ (rotate_injective_of_nonconst hp (hnc w hw)),
          Finset.card_univ, ZMod.card]
      let T' : Finset (ZMod p → α) := T \ orb
      have hrot' : ∀ v ∈ T', ∀ k : ZMod p, rotate k v ∈ T' := by
        intro v hv k
        obtain ⟨hvT, hv_not⟩ := Finset.mem_sdiff.mp hv
        refine Finset.mem_sdiff.mpr ⟨hrot v hvT k, fun hmem ↦ hv_not ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        refine Finset.mem_image.mpr ⟨j - k, Finset.mem_univ _, ?_⟩
        have h1 := congrArg (rotate (-k)) hj
        rw [rotate_add, rotate_add, neg_add_cancel, rotate_zero, add_comm (-k) j,
          ← sub_eq_add_neg] at h1
        exact h1
      have hnc' : ∀ v ∈ T', ∀ c : α, v ≠ fun _ ↦ c :=
        fun v hv ↦ hnc v (Finset.mem_sdiff.mp hv).1
      have hsplit : T.card = T'.card + orb.card := by
        have hdisj : Disjoint T' orb := Finset.sdiff_disjoint
        have hunion : T' ∪ orb = T := Finset.sdiff_union_of_subset horb_sub
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hlt : T'.card < m := by
        have hp_pos : 0 < p := hp.pos
        omega
      have hdvd' : p ∣ T'.card := ih T'.card hlt hrot' hnc' rfl
      rw [← hcard, hsplit, horb_card]
      exact dvd_add hdvd' (dvd_refl p)

/-- Cyclic-shift prime congruence (Golomb–Vatter–Edlin–Zeilberger principle): for any finite
alphabet `α`, prime `p`, and rotation-invariant family `S : Finset (ZMod p → α)`, the cardinality
of `S` is congruent modulo `p` to the number of constant circular words belonging to `S`. -/
theorem card_modEq_card_const_of_rotate_mem [Fintype α] {p : ℕ} [NeZero p] (hp : p.Prime)
    {S : Finset (ZMod p → α)}
    (hrot : ∀ w ∈ S, ∀ k : ZMod p, rotate k w ∈ S) :
    S.card ≡
      (@Finset.filter α (fun c : α ↦ (fun _ : ZMod p ↦ c) ∈ S) (Classical.decPred _)
        Finset.univ).card [MOD p] := by
  classical
  let isConst : (ZMod p → α) → Prop := fun w ↦ ∃ c : α, w = fun _ ↦ c
  let Sconst := S.filter isConst
  let Snonconst := S.filter (fun w ↦ ¬ isConst w)
  have hpart : S.card = Sconst.card + Snonconst.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      by_cases hw : isConst w
      · simp only [Sconst, Snonconst, Finset.mem_union, Finset.mem_filter, hw, and_true,
          not_true_eq_false, and_false, or_false]
      · simp only [Sconst, Snonconst, Finset.mem_union, Finset.mem_filter, hw, and_false,
          not_false_eq_true, and_true, false_or]
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hrot_nc : ∀ w ∈ Snonconst, ∀ k : ZMod p, rotate k w ∈ Snonconst := by
    intro w hw k
    obtain ⟨hwS, hwnc⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hrot w hwS k, fun ⟨c, hc⟩ ↦ hwnc ⟨c, ?_⟩⟩
    have h1 := congrArg (rotate (-k)) hc
    rw [rotate_add, neg_add_cancel, rotate_zero] at h1
    exact h1
  have hnc_nc : ∀ w ∈ Snonconst, ∀ c : α, w ≠ fun _ ↦ c := by
    intro w hw c hc
    exact (Finset.mem_filter.mp hw).2 ⟨c, hc⟩
  have hdvd_nc : p ∣ Snonconst.card :=
    prime_dvd_card_of_rotate_mem_of_nonconst hp hrot_nc hnc_nc
  let constChars : Finset α :=
    @Finset.filter α (fun c : α ↦ (fun _ : ZMod p ↦ c) ∈ S) (Classical.decPred _) Finset.univ
  have hconst_card : Sconst.card = constChars.card := by
    refine (Finset.card_bij (fun c _ ↦ (fun _ : ZMod p ↦ c)) ?_ ?_ ?_).symm
    · intro c hc
      simp only [constChars, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact Finset.mem_filter.mpr ⟨hc, c, rfl⟩
    · intro c₁ _ c₂ _ heq
      exact congrFun heq 0
    · intro w hw
      obtain ⟨hwS, c, rfl⟩ := Finset.mem_filter.mp hw
      refine ⟨c, ?_, rfl⟩
      simp only [constChars, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hwS
  rw [hpart, hconst_card]
  obtain ⟨q, hq⟩ := hdvd_nc
  rw [hq]
  exact Nat.ModEq.symm (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)|>.mpr ⟨q, by omega⟩)

/-- If a rotation-invariant family `S : Finset (ZMod p → α)` of prime-length circular words
contains no constant circular word, then `p ∣ S.card`. -/
theorem prime_dvd_card_of_rotate_mem_of_const_notMem {p : ℕ} [NeZero p]
    (hp : p.Prime) {S : Finset (ZMod p → α)}
    (hrot : ∀ w ∈ S, ∀ k : ZMod p, rotate k w ∈ S)
    (hconst : ∀ c : α, (fun _ : ZMod p ↦ c) ∉ S) :
    p ∣ S.card := by
  refine prime_dvd_card_of_rotate_mem_of_nonconst hp hrot ?_
  intro w hw c hwc
  rw [hwc] at hw
  exact hconst c hw

/-- Golomb's combinatorial proof of Fermat's Little Theorem: for any finite alphabet `α` and prime
`p`, `Fintype.card α ^ p ≡ Fintype.card α [MOD p]`. -/
theorem card_pow_prime_modEq (α : Type*) [Fintype α] {p : ℕ} (hp : p.Prime) :
    Fintype.card α ^ p ≡ Fintype.card α [MOD p] := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmod := card_modEq_card_const_of_rotate_mem (α := α) (p := p) hp
    (S := Finset.univ) (fun _ _ _ ↦ Finset.mem_univ _)
  have huniv_card : (Finset.univ : Finset (ZMod p → α)).card = Fintype.card α ^ p := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
  have hconst_univ :
      (@Finset.filter α (fun c : α ↦ (fun _ : ZMod p ↦ c) ∈ (Finset.univ : Finset (ZMod p → α)))
        (Classical.decPred _) Finset.univ).card = Fintype.card α := by
    have heq :
        (@Finset.filter α
          (fun c : α ↦ (fun _ : ZMod p ↦ c) ∈ (Finset.univ : Finset (ZMod p → α)))
          (Classical.decPred _) Finset.univ) = Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, and_self]
    rw [heq, Finset.card_univ]
  rwa [huniv_card, hconst_univ] at hmod

/-- Divisibility form of Golomb's combinatorial Fermat's Little Theorem: for any finite alphabet
`α` and prime `p`, `p ∣ Fintype.card α ^ p - Fintype.card α`. -/
theorem prime_dvd_card_pow_sub (α : Type*) [Fintype α] {p : ℕ} (hp : p.Prime) :
    p ∣ Fintype.card α ^ p - Fintype.card α := by
  have hle : Fintype.card α ≤ Fintype.card α ^ p :=
    Nat.le_self_pow hp.ne_zero (Fintype.card α)
  exact (Nat.modEq_iff_dvd' hle).mp (card_pow_prime_modEq α hp).symm

/-- Prime-length congruence for circular factor avoidance: for any finite alphabet `α`, prime `p`,
and forbidden factor set `F`, the number of length-`p` circular words avoiding `F` is congruent
modulo `p` to the number of letters `c : α` whose constant circular word avoids `F`. -/
theorem card_avoidingFinset_prime_modEq (α : Type*) [Fintype α] {p : ℕ} [NeZero p]
    (hp : p.Prime) (F : Set (List α)) :
    (avoidingFinset α p F).card ≡
      (@Finset.filter α (fun c : α ↦ AvoidsFactorSet F (fun _ : ZMod p ↦ c))
        (Classical.decPred _) Finset.univ).card [MOD p] := by
  have hrot : ∀ w ∈ avoidingFinset α p F, ∀ k : ZMod p, rotate k w ∈ avoidingFinset α p F := by
    intro w hw k
    exact mem_avoidingFinset.mpr ((mem_avoidingFinset.mp hw).rotate k)
  have hmod := card_modEq_card_const_of_rotate_mem hp hrot
  have heq :
      (@Finset.filter α (fun c : α ↦ (fun _ : ZMod p ↦ c) ∈ avoidingFinset α p F)
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter α (fun c : α ↦ AvoidsFactorSet F (fun _ : ZMod p ↦ c))
        (Classical.decPred _) Finset.univ) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_avoidingFinset]
  rwa [heq] at hmod

/-- Prime divisibility for circular factor avoidance: if every letter `c : α` has some
monochromatic forbidden power `List.replicate k c ∈ F`, then for every prime `p`,
`p ∣ (avoidingFinset α p F).card`. -/
theorem prime_dvd_card_avoidingFinset (α : Type*) [Fintype α] {p : ℕ} [NeZero p]
    (hp : p.Prime) {F : Set (List α)}
    (hmono : ∀ c : α, ∃ k : ℕ, List.replicate k c ∈ F) :
    p ∣ (avoidingFinset α p F).card := by
  refine prime_dvd_card_of_rotate_mem_of_const_notMem hp
    (fun w hw k ↦ mem_avoidingFinset.mpr ((mem_avoidingFinset.mp hw).rotate k)) ?_
  intro c hc
  obtain ⟨k, hk⟩ := hmono c
  exact not_avoidsFactor_const_replicate k c (mem_avoidingFinset.mp hc _ hk)

/-- `Set.ncard` formulation of prime divisibility for circular factor avoidance over a finite
alphabet `α`, requiring no `[NeZero p]` typeclass argument: if every letter `c : α` has some
monochromatic forbidden power `List.replicate k c ∈ F`, then for every prime `p`,
`p ∣ {w : ZMod p → α | AvoidsFactorSet F w}.ncard`. -/
theorem prime_dvd_ncard_avoidsFactorSet (α : Type*) [Finite α] {p : ℕ} (hp : p.Prime)
    {F : Set (List α)} (hmono : ∀ c : α, ∃ k : ℕ, List.replicate k c ∈ F) :
    p ∣ {w : ZMod p → α | AvoidsFactorSet F w}.ncard := by
  cases nonempty_fintype α
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcoe : ((avoidingFinset α p F : Finset (ZMod p → α)) : Set (ZMod p → α)) =
      {w : ZMod p → α | AvoidsFactorSet F w} := by
    ext w
    simp only [Finset.mem_coe, mem_avoidingFinset, Set.mem_ofPred_eq]
  rw [← hcoe, Set.ncard_coe_finset]
  exact prime_dvd_card_avoidingFinset α hp hmono

end CyclicShiftDivisibility

section TransferMatrix

variable {Q : Type*}

/-- The `{0, 1}`-valued transfer (adjacency) matrix of a decidable directed adjacency relation
`adj : Q → Q → Prop`. -/
def adjMatrix (adj : Q → Q → Prop) [DecidableRel adj] : Matrix Q Q ℕ :=
  Matrix.of fun u v ↦ if adj u v then 1 else 0

lemma adjMatrix_def (adj : Q → Q → Prop) [DecidableRel adj] :
    adjMatrix adj = Matrix.of fun u v ↦ if adj u v then 1 else 0 :=
  rfl

@[simp, grind =]
lemma adjMatrix_apply (adj : Q → Q → Prop) [DecidableRel adj] (u v : Q) :
    adjMatrix adj u v = if adj u v then 1 else 0 :=
  rfl

/-- The finite set of closed directed walks of length `n` on `Q` with respect to `adj`,
represented as cyclic vertex sequences `γ : ZMod n → Q` with `adj (γ i) (γ (i + 1))` for all
`i : ZMod n`. -/
def closedWalks [Fintype Q] (adj : Q → Q → Prop) [DecidableRel adj] (n : ℕ) [NeZero n] :
    Finset (ZMod n → Q) :=
  Finset.univ.filter fun γ ↦ ∀ i : ZMod n, adj (γ i) (γ (i + 1))

@[simp, grind =]
lemma mem_closedWalks [Fintype Q] {adj : Q → Q → Prop} [DecidableRel adj] {n : ℕ} [NeZero n]
    {γ : ZMod n → Q} :
    γ ∈ closedWalks adj n ↔ ∀ i : ZMod n, adj (γ i) (γ (i + 1)) := by
  simp only [closedWalks, Finset.mem_filter, Finset.mem_univ, true_and]

private def openWalks [Fintype Q] [DecidableEq Q] (adj : Q → Q → Prop) [DecidableRel adj]
    (u v : Q) (k : ℕ) : Finset (Fin (k + 1) → Q) :=
  Finset.univ.filter fun γ ↦
    γ 0 = u ∧ γ (Fin.last k) = v ∧ ∀ i : Fin k, adj (γ i.castSucc) (γ i.succ)

private lemma adjMatrix_pow_apply [Fintype Q] [DecidableEq Q]
    (adj : Q → Q → Prop) [DecidableRel adj] :
    ∀ (k : ℕ) (u v : Q),
      ((adjMatrix adj) ^ k) u v = (openWalks adj u v k).card
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hcard : (openWalks adj u u 0).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ ↦ u, ?_⟩
        ext γ
        simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _, _⟩
          ext i
          have hi : i = 0 := Fin.eq_zero i
          rw [hi, h0]
        · rintro rfl
          exact ⟨rfl, rfl, fun i ↦ Fin.elim0 i⟩
      exact hcard.symm
    · simp only [huv, ↓reduceIte]
      have hempty : openWalks adj u v 0 = ∅ := by
        ext γ
        simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨h0, hlast, _⟩
        exact huv (h0.symm.trans hlast)
      rw [hempty, Finset.card_empty]
  | k + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    have hstep :
        ∑ w : Q, ((adjMatrix adj) ^ k) u w * adjMatrix adj w v =
          ∑ w ∈ Finset.univ.filter (fun w : Q ↦ adj w v), (openWalks adj u w k).card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [adjMatrix_pow_apply adj k u w, adjMatrix_apply]
      split_ifs <;> simp only [mul_one, mul_zero]
    rw [hstep, ← Finset.card_biUnion]
    · symm
      refine Finset.card_bij
        (fun γ _ ↦ (fun i : Fin (k + 1) ↦ γ i.castSucc)) ?_ ?_ ?_
      · intro γ hγ
        simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        obtain ⟨h0, hlast, hadj⟩ := hγ
        refine Finset.mem_biUnion.mpr ⟨γ (Fin.last k).castSucc, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hlast_step := hadj (Fin.last k)
          have hsucc_last : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rwa [hsucc_last, hlast] at hlast_step
        · simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simpa only [Fin.castSucc_zero] using h0, fun i ↦ ?_⟩
          have hi := hadj i.castSucc
          simpa only [Fin.castSucc_succ] using hi
      · intro γ₁ hγ₁ γ₂ hγ₂ heq
        simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hγ₁ hγ₂
        ext i
        refine Fin.lastCases ?_ (fun j ↦ congrFun heq j) i
        rw [hγ₁.2.1, hγ₂.2.1]
      · intro δ hδ
        rcases Finset.mem_biUnion.mp hδ with ⟨w, hw, hδw⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hδw
        let γ : Fin (k + 2) → Q := Fin.snoc δ v
        refine ⟨γ, ?_, ?_⟩
        · simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · simpa only [γ, ← Fin.castSucc_zero, Fin.snoc_castSucc] using hδw.1
          · simp only [γ, Fin.snoc_last]
          · intro i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [γ, Fin.snoc_castSucc, show (Fin.last k).succ = Fin.last (k + 1) from rfl,
                Fin.snoc_last, hδw.2.1]
              exact hw
            · simp only [γ, Fin.snoc_castSucc, ← Fin.castSucc_succ]
              exact hδw.2.2 j
        · ext j
          simp only [γ, Fin.snoc_castSucc]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro δ h₁ h₂
      simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.2.1.symm.trans h₂.2.1)

/-- Transfer-matrix closed-walk counting identity: for any finite state space `Q` with decidable
adjacency relation `adj : Q → Q → Prop` and any nonzero length `n`, the number of closed directed
walks of length `n` equals the trace of `(adjMatrix adj) ^ n`. -/
theorem card_closedWalks_eq_trace_pow [Fintype Q] [DecidableEq Q]
    (adj : Q → Q → Prop) [DecidableRel adj] (n : ℕ) [NeZero n] :
    (closedWalks adj n).card = ((adjMatrix adj) ^ n).trace := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, adjMatrix_pow_apply]
  rw [← Finset.card_biUnion]
  · refine Finset.card_bij
      (fun γ _ ↦ (fun i : Fin (n + 1) ↦ γ (i.1 : ZMod n))) ?_ ?_ ?_
    · intro γ hγ
      rw [mem_closedWalks] at hγ
      refine Finset.mem_biUnion.mpr ⟨γ 0, Finset.mem_univ _, ?_⟩
      simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp only [Fin.val_zero, Nat.cast_zero],
        by simp only [Fin.val_last, ZMod.natCast_self], fun i ↦ ?_⟩
      simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
        hγ (i.1 : ZMod n)
    · intro γ₁ _ γ₂ _ heq
      ext i
      have hlt : i.val < n + 1 := Nat.lt_succ_of_lt i.val_lt
      have hfun := congrFun heq ⟨i.val, hlt⟩
      simpa only [ZMod.natCast_zmod_val] using hfun
    · intro δ hδ
      rcases Finset.mem_biUnion.mp hδ with ⟨u, _, hδu⟩
      simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hδu
      let γ : ZMod n → Q := fun i ↦ δ ⟨i.val, Nat.lt_succ_of_lt i.val_lt⟩
      refine ⟨γ, ?_, ?_⟩
      · rw [mem_closedWalks]
        intro i
        have hi_lt : i.val < n := i.val_lt
        let idx : Fin n := ⟨i.val, hi_lt⟩
        have hstep := hδu.2.2 idx
        have h1 : γ i = δ idx.castSucc := rfl
        have h2 : γ (i + 1) = δ idx.succ := by
          by_cases hlast : i.val + 1 = n
          · have hi1_zero : i + 1 = 0 := by
              rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hlast,
                ZMod.natCast_self]
            have hidx_last : idx.succ = Fin.last n := Fin.ext hlast
            rw [hi1_zero, hidx_last]
            simp only [γ, ZMod.val_zero]
            exact hδu.1.trans hδu.2.1.symm
          · have hi1_lt : i.val + 1 < n := by omega
            have hi1_val : (i + 1).val = i.val + 1 :=
              calc (i + 1).val
                _ = ((i.val + 1 : ℕ) : ZMod n).val := by
                  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
                _ = i.val + 1 := ZMod.val_natCast_of_lt hi1_lt
            simp only [γ]
            congr 1
            exact Fin.ext hi1_val
        rw [h1, h2]
        exact hstep
      · ext j
        by_cases hj : j.1 = n
        · have hj_last : j = Fin.last n := Fin.ext hj
          rw [hj_last]
          simp only [γ, Fin.val_last, ZMod.natCast_self, ZMod.val_zero]
          exact hδu.1.trans hδu.2.1.symm
        · have hj_lt : j.1 < n := by omega
          simp only [γ]
          congr 1
          exact Fin.ext (ZMod.val_natCast_of_lt hj_lt)
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro δ h₁ h₂
    simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)

/-- Integer-cast transfer-matrix closed-walk identity: casting the closed-walk count to `ℤ` equals
the trace of the `n`-th power of the integer-valued adjacency matrix. -/
theorem card_closedWalks_int_eq_trace_pow [Fintype Q] [DecidableEq Q]
    (adj : Q → Q → Prop) [DecidableRel adj] (n : ℕ) [NeZero n] :
    ((closedWalks adj n).card : ℤ) =
      (((adjMatrix adj).map (Nat.cast : ℕ → ℤ)) ^ n).trace := by
  rw [card_closedWalks_eq_trace_pow adj n]
  have hcast :
      (Nat.castRingHom ℤ) ((adjMatrix adj ^ n).trace) =
        (((adjMatrix adj).map (Nat.castRingHom ℤ)) ^ n).trace := by
    simpa only [RingHom.coe_coe, Matrix.map_pow] using
      AddMonoidHom.map_trace (Nat.castRingHom ℤ) ((adjMatrix adj) ^ n)
  simpa only [Nat.coe_castRingHom] using hcast

end TransferMatrix

section Witnesses

/-- Positive prime-length witness: over `Fin 2`, there are exactly `3` circular words of prime
length `3` avoiding `{[0, 0, 0], [1, 1]}` (namely the three cyclic shifts of `001`), confirming
`3 ∣ 3`. -/
theorem card_avoidingFinset_binary_len_three :
    (avoidingFinset (Fin 2) 3 ({[0, 0, 0], [1, 1]} : Set (List (Fin 2)))).card = 3 := by
  have heq :
      avoidingFinset (Fin 2) 3 ({[0, 0, 0], [1, 1]} : Set (List (Fin 2))) =
        Finset.univ.filter fun w : ZMod 3 → Fin 2 ↦
          (∀ i : ZMod 3, slice w i 3 ≠ [0, 0, 0]) ∧
          (∀ i : ZMod 3, slice w i 2 ≠ [1, 1]) := by
    ext w
    simp only [mem_avoidingFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      avoidsFactorSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      avoidsFactor_iff, List.length_cons, List.length_nil]
  rw [heq]
  decide

/-- Concrete composite-length witness: over `Fin 2`, there are exactly `2` circular words of
length `4` avoiding `{[0, 0, 0], [1, 1]}` (namely `0101` and `1010`). -/
theorem card_avoidingFinset_binary_len_four :
    (avoidingFinset (Fin 2) 4 ({[0, 0, 0], [1, 1]} : Set (List (Fin 2)))).card = 2 := by
  have heq :
      avoidingFinset (Fin 2) 4 ({[0, 0, 0], [1, 1]} : Set (List (Fin 2))) =
        Finset.univ.filter fun w : ZMod 4 → Fin 2 ↦
          (∀ i : ZMod 4, slice w i 3 ≠ [0, 0, 0]) ∧
          (∀ i : ZMod 4, slice w i 2 ≠ [1, 1]) := by
    ext w
    simp only [mem_avoidingFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      avoidsFactorSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      avoidsFactor_iff, List.length_cons, List.length_nil]
  rw [heq]
  decide

/-- Negative sharpness witness: the primality hypothesis in `prime_dvd_card_avoidingFinset` cannot
be dropped, as for composite length `4` the binary circular words avoiding `{[0, 0, 0], [1, 1]}`
satisfy `¬ 4 ∣ (avoidingFinset (Fin 2) 4 {[0, 0, 0], [1, 1]}).card`. -/
theorem not_four_dvd_card_avoidingFinset_binary_len_four :
    ¬ 4 ∣ (avoidingFinset (Fin 2) 4 ({[0, 0, 0], [1, 1]} : Set (List (Fin 2)))).card := by
  rw [card_avoidingFinset_binary_len_four]
  decide

end Witnesses

end CircularWord
