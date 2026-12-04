module

public import PaperLib.Dynamics.SymbolicDynamics.FreeMonoidMorphism
public import PaperLib.GroupTheory.FreeGroup.CentralTree
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.GroupTheory.FreeGroup.Nielsen

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Cooper's Bounded Cancellation Lemma and Word-Length Quasi-Isometry in Free Groups

Formalizes Cooper's bounded cancellation lemma and the bilateral word-metric quasi-isometry
bounds for homomorphisms and isomorphisms of finitely generated free groups:

- Maximum generator image norm `FreeGroup.morphMaxNorm` for `φ : FreeGroup A →* FreeGroup B` and
  upper Lipschitz bound `FreeGroup.norm_map_le_mul : norm (φ x) ≤ morphMaxNorm φ * norm x`,
  together with `FreeGroup.one_le_morphMaxNorm_of_injective`.
- Two-sided quasi-isometry lower bound `FreeGroup.norm_le_mul_norm_map` for free-group
  isomorphisms `φ : FreeGroup A ≃* FreeGroup B`.
- Cooper's bounded cancellation constant
  `FreeGroup.cooperBound φ = 2 * morphMaxNorm φ ^ 2 * morphMaxNorm φ.symm`, the disjoint-pair
  cancellation bound `FreeGroup.lcp_inv_map_le_cooperBound`, and the common-prefix preservation
  inequality `FreeGroup.norm_map_prefix_sub_cooperBound_le_lcp`.
- Bilateral word-chopping preservation `FreeGroup.chop_toWord_infix_toWord_map_chop` and
  `FreeGroup.length_toWord_map_chop_le`, linked to `SymbolicDynamics.FullShift.chop`.
- Explicit non-vacuity witness `FreeGroup.nielsenFinTwoEquiv` on `FreeGroup (Fin 2)` with exact
  evaluations `morphMaxNorm = 2` and `cooperBound = 16`.

## Main declarations

- `FreeGroup.morphMaxNorm`, `FreeGroup.morphMaxNorm_def`,
  `FreeGroup.norm_map_of_le_morphMaxNorm`, `FreeGroup.norm_map_mk_singleton_le`,
  `FreeGroup.norm_map_mk_le_mul`, `FreeGroup.norm_map_le_mul`,
  `FreeGroup.one_le_morphMaxNorm_of_injective`.
- `FreeGroup.norm_le_mul_norm_map`, `FreeGroup.cooperBound`, `FreeGroup.cooperBound_def`,
  `FreeGroup.lcp_inv_map_le_cooperBound`, `FreeGroup.norm_map_prefix_sub_cooperBound_le_lcp`.
- `FreeGroup.chop_toWord_infix_toWord_map_chop`, `FreeGroup.length_toWord_map_chop_le`.
- `FreeGroup.nielsenFinTwoEquiv`, `FreeGroup.morphMaxNorm_nielsenFinTwoEquiv`,
  `FreeGroup.morphMaxNorm_nielsenFinTwoEquiv_symm`, `FreeGroup.cooperBound_nielsenFinTwoEquiv`,
  `FreeGroup.exists_lcp_inv_map_pos_and_le_cooperBound`.
-/

@[expose] public section

namespace FreeGroup

section MorphMaxNorm

variable {A B : Type*} [Fintype A] [Nonempty A] [DecidableEq B]

/-- Maximum reduced word norm of generator images `φ (of a)` for
`φ : FreeGroup A →* FreeGroup B`. -/
def morphMaxNorm (φ : FreeGroup A →* FreeGroup B) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ norm (φ (of a))

/-- Definitional unfolding of `FreeGroup.morphMaxNorm`. -/
@[simp] lemma morphMaxNorm_def (φ : FreeGroup A →* FreeGroup B) :
    morphMaxNorm φ = Finset.univ.sup' Finset.univ_nonempty fun a ↦ norm (φ (of a)) := rfl

/-- Each generator image `φ (of a)` has reduced word norm at most `morphMaxNorm φ`. -/
theorem norm_map_of_le_morphMaxNorm (φ : FreeGroup A →* FreeGroup B) (a : A) :
    norm (φ (of a)) ≤ morphMaxNorm φ :=
  Finset.le_sup' (fun x ↦ norm (φ (of x))) (Finset.mem_univ a)

/-- Each signed generator image `φ (mk [p])` has reduced word norm at most `morphMaxNorm φ`. -/
theorem norm_map_mk_singleton_le (φ : FreeGroup A →* FreeGroup B) (p : A × Bool) :
    norm (φ (mk [p])) ≤ morphMaxNorm φ := by
  rcases p with ⟨a, _ | _⟩
  · have hinv : mk [(a, false)] = (of a)⁻¹ := by simp [of, inv_mk, invRev]
    rw [hinv, MonoidHom.map_inv, norm_inv_eq]
    exact norm_map_of_le_morphMaxNorm φ a
  · exact norm_map_of_le_morphMaxNorm φ a

/-- Word-length Lipschitz bound on raw signed letter lists `w : List (A × Bool)`. -/
theorem norm_map_mk_le_mul (φ : FreeGroup A →* FreeGroup B) (w : List (A × Bool)) :
    norm (φ (mk w)) ≤ morphMaxNorm φ * w.length := by
  induction w with
  | nil => simp [← one_eq_mk]
  | cons p w ih =>
    have hcons : mk (p :: w) = mk [p] * mk w := by rw [mul_mk, List.singleton_append]
    rw [hcons, φ.map_mul, List.length_cons, Nat.mul_succ, add_comm (morphMaxNorm φ * w.length)]
    exact (norm_mul_le _ _).trans (Nat.add_le_add (norm_map_mk_singleton_le φ p) ih)

/-- Upper Lipschitz bound `norm (φ x) ≤ morphMaxNorm φ * norm x` on `FreeGroup A`. -/
theorem norm_map_le_mul [DecidableEq A] (φ : FreeGroup A →* FreeGroup B) (x : FreeGroup A) :
    norm (φ x) ≤ morphMaxNorm φ * norm x := by
  simpa [mk_toWord, norm] using norm_map_mk_le_mul φ x.toWord

/-- Any injective homomorphism out of a nontrivial finitely generated free group has
`1 ≤ morphMaxNorm φ`. -/
theorem one_le_morphMaxNorm_of_injective (φ : FreeGroup A →* FreeGroup B)
    (hφ : Function.Injective φ) : 1 ≤ morphMaxNorm φ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hne : φ (of a) ≠ 1 := fun h ↦ of_ne_one a (hφ (h.trans φ.map_one.symm))
  exact (Nat.pos_of_ne_zero (mt norm_eq_zero.mp hne)).trans_le (norm_map_of_le_morphMaxNorm φ a)

end MorphMaxNorm

section CooperHelpers

private lemma lcp_eq_of_prefix_of_not_prefix {B : Type*} [DecidableEq B] {a b y : FreeGroup B}
    (hyb : y.toWord <+: b.toWord) (hya : ¬ y.toWord <+: a.toWord) :
    lcp a b < y.toWord.length ∧ lcp a y = lcp a b := by
  have htake : b.toWord.take y.toWord.length = y.toWord := by
    obtain ⟨t, ht⟩ := hyb
    rw [← ht]
    exact List.take_left
  have hlt : lcp a b < y.toWord.length := by
    by_contra hle
    push Not at hle
    apply hya
    have heq : a.toWord.take y.toWord.length = b.toWord.take y.toWord.length := by
      have hl := congrArg (List.take y.toWord.length) (take_lcp_eq a b)
      rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at hl
    rw [← htake, ← heq]
    exact List.take_prefix _ _
  have hlcp_by : lcp b y = y.toWord.length :=
    le_antisymm (lcp_le_length_right b y)
      (le_lcp_iff.mpr ⟨hyb.length_le, le_rfl, htake.trans List.take_length.symm⟩)
  have hle₁ : lcp a b ≤ lcp a y := by
    have hm := min_lcp_le a b y
    rw [hlcp_by] at hm
    rwa [Nat.min_eq_left hlt.le] at hm
  have hle₂ : lcp a y ≤ lcp a b := by
    have hm := min_lcp_le a y b
    rw [lcp_comm y b, hlcp_by] at hm
    rcases le_or_gt y.toWord.length (lcp a y) with h | h
    · rw [Nat.min_eq_right h] at hm; omega
    · rwa [Nat.min_eq_left h.le] at hm
  exact ⟨hlt, le_antisymm hle₂ hle₁⟩

private lemma exists_prefix_step_near {B : Type*} [DecidableEq B] {f : ℕ → FreeGroup B} {N M : ℕ}
    (hstep : ∀ k < N, norm ((f k)⁻¹ * f (k + 1)) ≤ M) {y : FreeGroup B}
    (hy0 : ¬ y.toWord <+: (f 0).toWord) (hyN : y.toWord <+: (f N).toWord) :
    ∃ k < N, ¬ y.toWord <+: (f k).toWord ∧ norm (y⁻¹ * f k) ≤ M ∧ norm (y⁻¹ * f (k + 1)) ≤ M := by
  classical
  have hex : ∃ k : ℕ, y.toWord <+: (f k).toWord := ⟨N, hyN⟩
  set k₁ := Nat.find hex
  have hk₁_le : k₁ ≤ N := Nat.find_min' hex hyN
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ hy0 (by
    have hs : y.toWord <+: (f k₁).toWord := Nat.find_spec hex
    rwa [h0] at hs)
  have hk_lt : k₁ - 1 < N := by omega
  have hnot : ¬ y.toWord <+: (f (k₁ - 1)).toWord := Nat.find_min hex (by omega)
  have hpref : y.toWord <+: (f ((k₁ - 1) + 1)).toWord := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex
  obtain ⟨_, hlcp⟩ := lcp_eq_of_prefix_of_not_prefix hpref hnot
  have h1 := norm_inv_mul_add_two_mul_lcp y (f (k₁ - 1))
  have h2 := norm_inv_mul_add_two_mul_lcp (f (k₁ - 1)) (f ((k₁ - 1) + 1))
  have h3 := norm_inv_mul_add_two_mul_lcp y (f ((k₁ - 1) + 1))
  have hy_le : norm y ≤ norm (f ((k₁ - 1) + 1)) := hpref.length_le
  have hlcp_a : lcp (f (k₁ - 1)) (f ((k₁ - 1) + 1)) ≤ norm (f (k₁ - 1)) := lcp_le_length_left _ _
  have hlcp_y : lcp y (f (k₁ - 1)) = lcp (f (k₁ - 1)) (f ((k₁ - 1) + 1)) := by
    rw [lcp_comm, hlcp]
  have hlcp_yb : lcp y (f ((k₁ - 1) + 1)) = norm y := by
    refine le_antisymm (lcp_le_length_left _ _) (le_lcp_iff.mpr ⟨le_rfl, hy_le, ?_⟩)
    obtain ⟨t, ht⟩ := hpref
    change y.toWord.take y.toWord.length = (f ((k₁ - 1) + 1)).toWord.take y.toWord.length
    rw [← ht, List.take_left, List.take_length]
  rw [hlcp_y] at h1
  rw [hlcp_yb] at h3
  have hs := hstep _ hk_lt
  exact ⟨k₁ - 1, hk_lt, hnot, by omega, by omega⟩

private lemma norm_inv_prefix_mul_prefix_of_lcp_zero {A : Type*} [DecidableEq A] {u v : FreeGroup A}
    (huv : lcp u⁻¹ v = 0) {i j : ℕ} (_hi : i ≤ norm u) (hj : j ≤ norm v) :
    norm ((mk (u.toWord.take i))⁻¹ * (u * mk (v.toWord.take j))) = (norm u - i) + j := by
  have hu_split : mk (u.toWord.take i) * mk (u.toWord.drop i) = u := by
    rw [mul_mk, List.take_append_drop, mk_toWord]
  have hmul_eq : (mk (u.toWord.take i))⁻¹ * (u * mk (v.toWord.take j)) =
      mk (u.toWord.drop i ++ v.toWord.take j) := by
    calc (mk (u.toWord.take i))⁻¹ * (u * mk (v.toWord.take j))
        = (mk (u.toWord.take i))⁻¹ * (mk (u.toWord.take i) * mk (u.toWord.drop i) *
            mk (v.toWord.take j)) := by rw [hu_split]
      _ = mk (u.toWord.drop i ++ v.toWord.take j) := by
          rw [← mul_assoc (mk (u.toWord.take i))⁻¹, ← mul_assoc _ (mk (u.toWord.take i)),
            inv_mul_cancel, one_mul, mul_mk]
  have huv_word : (u * v).toWord = u.toWord ++ v.toWord := by
    simpa [huv] using toWord_mul_eq_take_append_drop u v
  have huv_red : IsReduced (u.toWord ++ v.toWord) := huv_word ▸ isReduced_toWord (x := u * v)
  have hsub_red : IsReduced (u.toWord.drop i ++ v.toWord.take j) := by
    refine List.isChain_append.mpr
      ⟨isReduced_toWord.infix (List.drop_suffix i u.toWord).isInfix,
        isReduced_toWord.infix (List.take_prefix j v.toWord).isInfix, fun a ha b hb ↦ ?_⟩
    have ha' : a ∈ u.toWord.getLast? := by
      rw [List.getLast?_drop] at ha
      split_ifs at ha
      · simp at ha
      · exact ha
    have hb' : b ∈ v.toWord.head? := by
      rw [List.head?_take] at hb
      split_ifs at hb
      · simp at hb
      · exact hb
    exact (List.isChain_append.mp huv_red).2.2 a ha' b hb'
  change _ = u.toWord.length - i + j
  have hj' : j ≤ v.toWord.length := hj
  rw [hmul_eq, norm, toWord_mk, hsub_red.reduce_eq, List.length_append, List.length_drop,
    List.length_take, Nat.min_eq_left hj']

end CooperHelpers

section CooperLemma

/-- Lower quasi-isometry bound `norm x ≤ morphMaxNorm φ.symm * norm (φ x)` for a free-group
isomorphism `φ : FreeGroup A ≃* FreeGroup B`. -/
theorem norm_le_mul_norm_map {A B : Type*} [DecidableEq A] [Fintype B] [Nonempty B] [DecidableEq B]
    (φ : FreeGroup A ≃* FreeGroup B) (x : FreeGroup A) :
    norm x ≤ morphMaxNorm φ.symm.toMonoidHom * norm (φ x) := by
  simpa using norm_map_le_mul φ.symm.toMonoidHom (φ x)

variable {A B : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype B] [Nonempty B] [DecidableEq B]

/-- Cooper's bounded cancellation constant `2 * (morphMaxNorm φ) ^ 2 * morphMaxNorm φ.symm`. -/
def cooperBound (φ : FreeGroup A ≃* FreeGroup B) : ℕ :=
  2 * morphMaxNorm φ.toMonoidHom ^ 2 * morphMaxNorm φ.symm.toMonoidHom

/-- Definitional unfolding of `FreeGroup.cooperBound`. -/
@[simp] lemma cooperBound_def (φ : FreeGroup A ≃* FreeGroup B) :
    cooperBound φ = 2 * morphMaxNorm φ.toMonoidHom ^ 2 * morphMaxNorm φ.symm.toMonoidHom := rfl

/-- **Cooper's Bounded Cancellation Lemma**: if `u, v ∈ FreeGroup A` share no initial cancellation
in `u * v` (`lcp u⁻¹ v = 0`), then `lcp (φ u)⁻¹ (φ v) ≤ cooperBound φ`. -/
theorem lcp_inv_map_le_cooperBound (φ : FreeGroup A ≃* FreeGroup B) {u v : FreeGroup A}
    (huv : lcp u⁻¹ v = 0) : lcp (φ u)⁻¹ (φ v) ≤ cooperBound φ := by
  set M := morphMaxNorm φ.toMonoidHom
  set M' := morphMaxNorm φ.symm.toMonoidHom
  set d := lcp (φ u)⁻¹ (φ v)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  let w₀ := (φ v).toWord.take d
  let z := mk w₀
  have hd_le_v : d ≤ norm (φ v) := lcp_le_length_right (φ u)⁻¹ (φ v)
  have hz_word : z.toWord = w₀ := by
    rw [toWord_mk, (isReduced_toWord.infix (List.take_prefix d _).isInfix).reduce_eq]
  have hz_len : z.toWord.length = d := by rw [hz_word, List.length_take_of_le hd_le_v]
  have hz_pref_v : z.toWord <+: (φ v).toWord := by rw [hz_word]; exact List.take_prefix d _
  set y := (φ u) * z
  have hy_word : y.toWord = (φ u).toWord.take (norm (φ u) - d) := by
    have htake : (φ u)⁻¹.toWord.take d = (φ v).toWord.take d := take_lcp_eq (φ u)⁻¹ (φ v)
    have hinv_z : invRev ((φ u).toWord.drop (norm (φ u) - d)) = w₀ := by
      have hinv_take : invRev ((φ u).toWord.drop (norm (φ u) - d)) =
          (invRev (φ u).toWord).take d := by
        simp only [invRev, List.take_reverse, List.map_drop, List.length_map, norm]
      rw [hinv_take, ← toWord_inv, htake]
    have hy_eq : y = mk ((φ u).toWord.take (norm (φ u) - d)) := by
      calc y = mk ((φ u).toWord.take (norm (φ u) - d)) *
              (mk ((φ u).toWord.drop (norm (φ u) - d)) * z) := by
            rw [← mul_assoc, mul_mk, List.take_append_drop, mk_toWord]
        _ = mk ((φ u).toWord.take (norm (φ u) - d)) := by
            dsimp only [z]
            rw [← hinv_z, ← inv_mk, mul_inv_cancel, mul_one]
    rw [hy_eq, toWord_mk, (isReduced_toWord.infix (List.take_prefix _ _).isInfix).reduce_eq]
  have hy_pref_u : y.toWord <+: (φ u).toWord := by rw [hy_word]; exact List.take_prefix _ _
  have hy_norm : norm y = norm (φ u) - d := by
    simp only [norm, hy_word, List.length_take]
    exact Nat.min_eq_left (Nat.sub_le _ _)
  let pv : ℕ → FreeGroup B := fun j ↦ φ (mk (v.toWord.take j))
  let pu : ℕ → FreeGroup B := fun i ↦ φ (mk (u.toWord.take i))
  have step_le : ∀ (z : FreeGroup A) k, k < norm z →
      norm ((φ (mk (z.toWord.take k)))⁻¹ * φ (mk (z.toWord.take (k + 1)))) ≤ M := fun z k hk ↦ by
    have hsplit : z.toWord.take (k + 1) = z.toWord.take k ++ [z.toWord[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      rfl
    have hdiff : (φ (mk (z.toWord.take k)))⁻¹ * φ (mk (z.toWord.take (k + 1))) =
        φ (mk [z.toWord[k]]) := by
      simp only [hsplit, ← mul_mk, φ.map_mul, inv_mul_cancel_left]
    rw [hdiff]
    exact norm_map_mk_singleton_le φ.toMonoidHom _
  have hz0 : ¬ z.toWord <+: (pv 0).toWord := fun h ↦ by
    have hpv0 : (pv 0).toWord = [] := by simp [pv, ← one_eq_mk]
    rw [hpv0, List.prefix_nil] at h
    have := congrArg List.length h
    simp only [hz_len, List.length_nil] at this
    omega
  obtain ⟨j', hj'_lt, _, _, hj'_near⟩ := exists_prefix_step_near (step_le v) hz0
    (by simpa [pv, norm, mk_toWord] using hz_pref_v)
  set j := j' + 1
  have hj_le : j ≤ norm v := Nat.succ_le_of_lt hj'_lt
  have hyq_near : norm (y⁻¹ * (φ u * pv j)) ≤ M := by
    rwa [show y⁻¹ * (φ u * pv j) = z⁻¹ * pv j by
      simp only [y, mul_inv_rev, mul_assoc, inv_mul_cancel_left]]
  have hex_i : ∃ i' ≤ norm u, norm (y⁻¹ * pu i') ≤ M ∧ d ≤ norm ((pu i')⁻¹ * φ u) := by
    by_cases hy1 : y = 1
    · have hpu0 : pu 0 = 1 := by simp [pu, ← one_eq_mk]
      have hd_le_u : d ≤ norm (φ u) := by
        simpa [norm, toWord_inv, invRev_length] using lcp_le_length_left (φ u)⁻¹ (φ v)
      have hn : norm y = 0 := by simp [hy1]
      exact ⟨0, Nat.zero_le _, by simp [hy1, hpu0], by rw [hpu0, inv_one, one_mul]; omega⟩
    · have hy0 : ¬ y.toWord <+: (pu 0).toWord := fun h ↦ by
        have hpu0 : (pu 0).toWord = [] := by simp [pu, ← one_eq_mk]
        rw [hpu0, List.prefix_nil, toWord_eq_nil_iff] at h
        exact hy1 h
      obtain ⟨i', hi'_lt, hi'_not, hi'_near, _⟩ := exists_prefix_step_near (step_le u) hy0
        (by simpa [pu, norm, mk_toWord] using hy_pref_u)
      have hlcp_lt : lcp (pu i') (φ u) < norm y :=
        (lcp_eq_of_prefix_of_not_prefix hy_pref_u hi'_not).1
      have hnorm_id := norm_inv_mul_add_two_mul_lcp (pu i') (φ u)
      have hlcp_le_pu : lcp (pu i') (φ u) ≤ norm (pu i') := lcp_le_length_left _ _
      rw [hy_norm] at hlcp_lt
      exact ⟨i', hi'_lt.le, hi'_near, by omega⟩
  obtain ⟨i', hi'_le, hi'_near, hd_le_diff⟩ := hex_i
  have hpair : norm ((pu i')⁻¹ * (φ u * pv j)) ≤ 2 * M := by
    have hinv : norm ((pu i')⁻¹ * y) = norm (y⁻¹ * pu i') := by
      rw [← norm_inv_eq (x := (pu i')⁻¹ * y), mul_inv_rev, inv_inv]
    calc norm ((pu i')⁻¹ * (φ u * pv j))
        = norm (((pu i')⁻¹ * y) * (y⁻¹ * (φ u * pv j))) := by group
      _ ≤ norm ((pu i')⁻¹ * y) + norm (y⁻¹ * (φ u * pv j)) := norm_mul_le _ _
      _ = norm (y⁻¹ * pu i') + norm (y⁻¹ * (φ u * pv j)) := by rw [hinv]
      _ ≤ M + M := Nat.add_le_add hi'_near hyq_near
      _ = 2 * M := (two_mul M).symm
  have hmapi : φ.symm ((pu i')⁻¹ * (φ u * pv j)) =
      (mk (u.toWord.take i'))⁻¹ * (u * mk (v.toWord.take j)) := by simp [pu, pv]
  have hpull : norm ((mk (u.toWord.take i'))⁻¹ * (u * mk (v.toWord.take j))) ≤ M' * (2 * M) := by
    rw [← hmapi]
    exact (norm_map_le_mul φ.symm.toMonoidHom _).trans (Nat.mul_le_mul_left M' hpair)
  rw [norm_inv_prefix_mul_prefix_of_lcp_zero huv hi'_le hj_le] at hpull
  have hrem_u : norm u - i' ≤ 2 * M * M' := by
    calc norm u - i' ≤ (norm u - i') + j := Nat.le_add_right _ _
      _ ≤ M' * (2 * M) := hpull
      _ = 2 * M * M' := by ring
  have hnorm_sub : norm ((mk (u.toWord.take i'))⁻¹ * u) = norm u - i' := by
    have h := norm_inv_prefix_mul_prefix_of_lcp_zero (u := u) (v := 1) (by simp)
      hi'_le (Nat.zero_le _)
    rwa [List.take_zero, ← one_eq_mk, mul_one, Nat.add_zero] at h
  have hdiff_eq : (pu i')⁻¹ * φ u = φ ((mk (u.toWord.take i'))⁻¹ * u) := by
    rw [φ.map_mul, φ.map_inv]
  calc d ≤ norm ((pu i')⁻¹ * φ u) := hd_le_diff
    _ = norm (φ ((mk (u.toWord.take i'))⁻¹ * u)) := by rw [hdiff_eq]
    _ ≤ M * norm ((mk (u.toWord.take i'))⁻¹ * u) := norm_map_le_mul φ.toMonoidHom _
    _ = M * (norm u - i') := by rw [hnorm_sub]
    _ ≤ M * (2 * M * M') := Nat.mul_le_mul_left M hrem_u
    _ = cooperBound φ := by rw [cooperBound_def]; ring

/-- Common-prefix preservation under a free-group isomorphism: if `d ≤ lcp x y`, then
`norm (φ (mk (x.toWord.take d))) - cooperBound φ ≤ lcp (φ x) (φ y)`. -/
theorem norm_map_prefix_sub_cooperBound_le_lcp (φ : FreeGroup A ≃* FreeGroup B)
    {x y : FreeGroup A} {d : ℕ} (hd : d ≤ lcp x y) :
    norm (φ (mk (x.toWord.take d))) - cooperBound φ ≤ lcp (φ x) (φ y) := by
  let p := mk (x.toWord.take d)
  have hp_word : p.toWord = x.toWord.take d := by
    rw [toWord_mk, (isReduced_toWord.infix (List.take_prefix d _).isInfix).reduce_eq]
  have hside : ∀ z : FreeGroup A, d ≤ norm z → x.toWord.take d = z.toWord.take d →
      (φ p).toWord.take ((φ p).toWord.length - cooperBound φ) <+: (φ z).toWord := fun z hdz htz ↦ by
    let z' := mk (z.toWord.drop d)
    have hz_eq : p * z' = z := by
      dsimp only [p, z']
      rw [htz, mul_mk, List.take_append_drop, mk_toWord]
    have hz'_word : z'.toWord = z.toWord.drop d := by
      rw [toWord_mk, (isReduced_toWord.infix (List.drop_suffix d _).isInfix).reduce_eq]
    have hlcp : lcp p⁻¹ z' = 0 := by
      have h1 := norm_inv_mul_add_two_mul_lcp p⁻¹ z'
      rw [inv_inv, hz_eq, norm_inv_eq] at h1
      have hlen : norm p + norm z' = norm z := by
        simp only [norm, hp_word, hz'_word, htz, List.length_take, List.length_drop]
        omega
      omega
    have hcz : lcp (φ p)⁻¹ (φ z') ≤ cooperBound φ := lcp_inv_map_le_cooperBound φ hlcp
    have h1 : ((φ p).toWord.take ((φ p).toWord.length - lcp (φ p)⁻¹ (φ z'))).take
        ((φ p).toWord.length - cooperBound φ) =
        (φ p).toWord.take ((φ p).toWord.length - cooperBound φ) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← hz_eq, φ.map_mul, ← h1]
    exact (List.take_prefix _ _).trans (take_sub_lcp_prefix_toWord_mul (φ p) (φ z'))
  have htake_xy : x.toWord.take d = y.toWord.take d := by
    have h := congrArg (List.take d) (take_lcp_eq x y)
    rwa [List.take_take, List.take_take, Nat.min_eq_left hd] at h
  have hpx := hside x (hd.trans (lcp_le_length_left x y)) rfl
  have hpy := hside y (hd.trans (lcp_le_length_right x y)) htake_xy
  have hpx_len := List.IsPrefix.length_le hpx
  have hpy_len := List.IsPrefix.length_le hpy
  rw [le_lcp_iff]
  obtain ⟨_, htx⟩ := hpx
  obtain ⟨_, hty⟩ := hpy
  have hlen_take : ((φ p).toWord.take ((φ p).toWord.length - cooperBound φ)).length =
      (φ p).toWord.length - cooperBound φ := List.length_take_of_le (Nat.sub_le _ _)
  have hpx' : norm (φ p) - cooperBound φ ≤ (φ x).toWord.length := by
    calc norm (φ p) - cooperBound φ
        = ((φ p).toWord.take ((φ p).toWord.length - cooperBound φ)).length := hlen_take.symm
      _ ≤ (φ x).toWord.length := hpx_len
  have hpy' : norm (φ p) - cooperBound φ ≤ (φ y).toWord.length := by
    calc norm (φ p) - cooperBound φ
        = ((φ p).toWord.take ((φ p).toWord.length - cooperBound φ)).length := hlen_take.symm
      _ ≤ (φ y).toWord.length := hpy_len
  refine ⟨hpx', hpy', ?_⟩
  change (φ x).toWord.take ((φ p).toWord.length - cooperBound φ) =
    (φ y).toWord.take ((φ p).toWord.length - cooperBound φ)
  rw [← htx, List.take_append_of_le_length hlen_take.ge, List.take_take, min_self,
    ← hty, List.take_append_of_le_length hlen_take.ge, List.take_take, min_self]

end CooperLemma

section ChopFactor

variable {A B : Type*} [Fintype A] [Nonempty A] [DecidableEq B]

private lemma chop_split_data (φ : FreeGroup A →* FreeGroup B) {w : List (A × Bool)} {K : ℕ}
    (hw : 2 * K ≤ w.length) :
    w.take K ++ (w.drop K).take (w.length - 2 * K) ++ w.drop (w.length - K) = w ∧
      norm (φ (mk (w.take K))) ≤ K * morphMaxNorm φ ∧
      norm (φ (mk (w.drop (w.length - K)))) ≤ K * morphMaxNorm φ := by
  have h23 : (w.drop K).take (w.length - 2 * K) ++ w.drop (w.length - K) = w.drop K := by
    have hdrop : w.drop (w.length - K) = (w.drop K).drop (w.length - 2 * K) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop]
    exact List.take_append_drop _ _
  refine ⟨by rw [List.append_assoc, h23]; exact List.take_append_drop K w, ?_, ?_⟩
  · exact (norm_map_mk_le_mul φ _).trans
      ((Nat.mul_le_mul_left _ (by rw [List.length_take]; exact Nat.min_le_left _ _)).trans_eq
        (mul_comm _ _))
  · exact (norm_map_mk_le_mul φ _).trans
      (by rw [List.length_drop, show w.length - (w.length - K) = K by omega, mul_comm])

/-- Bilateral chopping invariance under free-group homomorphisms: chopping `K * morphMaxNorm φ`
letters from both ends of `(φ (mk w)).toWord` produces a contiguous factor of
`(φ (mk (chop w K))).toWord`. -/
theorem chop_toWord_infix_toWord_map_chop (φ : FreeGroup A →* FreeGroup B)
    (w : List (A × Bool)) (K : ℕ) :
    SymbolicDynamics.FullShift.chop (φ (mk w)).toWord (K * morphMaxNorm φ) <:+:
      (φ (mk (SymbolicDynamics.FullShift.chop w K))).toWord := by
  rw [SymbolicDynamics.FullShift.chop_def]
  set D := K * morphMaxNorm φ
  set u := (φ (mk w)).toWord
  by_cases hu : u.length ≤ 2 * D
  · rw [Nat.sub_eq_zero_of_le hu, List.take_zero]
    exact List.nil_infix
  · have hw_len : 2 * K ≤ w.length := by
      by_contra hw_lt
      have hu_le : u.length ≤ morphMaxNorm φ * w.length := norm_map_mk_le_mul φ w
      have : morphMaxNorm φ * w.length ≤ 2 * D :=
        (Nat.mul_le_mul_left _ (by omega : w.length ≤ 2 * K)).trans_eq (by simp [D]; ring)
      omega
    obtain ⟨hw_split, ha_le, hc_le⟩ := chop_split_data φ hw_len
    let a := φ (mk (w.take K))
    let b := φ (mk ((w.drop K).take (w.length - 2 * K)))
    let c := φ (mk (w.drop (w.length - K)))
    have hu_eq : u = (a * b * c).toWord := by
      change (φ (mk w)).toWord = _
      conv_lhs => rw [← hw_split, ← mul_mk, ← mul_mk]
      rw [φ.map_mul, φ.map_mul]
    have hpref_ab : u.take (u.length - D) <+: (a * b).toWord := by
      let d₂ := lcp (a * b)⁻¹ c
      have hmul_c : u = (a * b).toWord.take ((a * b).toWord.length - d₂) ++ c.toWord.drop d₂ := by
        rw [hu_eq]
        exact toWord_mul_eq_take_append_drop (a * b) c
      have hc_rem : (c.toWord.drop d₂).length ≤ D :=
        (List.length_drop ▸ Nat.sub_le _ _).trans hc_le
      have htake_le : u.length - D ≤ ((a * b).toWord.take ((a * b).toWord.length - d₂)).length := by
        have hlen := congrArg List.length hmul_c
        rw [List.length_append] at hlen
        omega
      rw [(congrArg (List.take (u.length - D)) hmul_c).trans
        (List.take_append_of_le_length htake_le)]
      exact (List.take_prefix _ _).trans (List.take_prefix _ _)
    have hinfix_drop : (u.take (u.length - D)).drop D <:+: (a * b).toWord.drop D := by
      obtain ⟨t, ht⟩ := hpref_ab
      have hd_le : D ≤ (u.take (u.length - D)).length := by rw [List.length_take]; omega
      exact ⟨[], t, by simpa using (by rw [← ht, List.drop_append_of_le_length hd_le] :
        (a * b).toWord.drop D = (u.take (u.length - D)).drop D ++ t).symm⟩
    have hsuf_b : (a * b).toWord.drop D <:+ b.toWord := by
      let d₁ := lcp a⁻¹ b
      have ha_rem : (a.toWord.take (a.toWord.length - d₁)).length ≤ D :=
        (List.length_take_le' _ _).trans ha_le
      rw [toWord_mul_eq_take_append_drop a b, List.drop_append, List.drop_eq_nil_of_le ha_rem,
        List.nil_append, List.drop_drop]
      exact List.drop_suffix _ _
    have hdt : (u.drop D).take (u.length - 2 * D) = (u.take (u.length - D)).drop D := by
      refine List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega) ?_
      intro i _ _
      simp only [List.getElem_take, List.getElem_drop]
    rw [hdt]
    exact hinfix_drop.trans hsuf_b.isInfix

/-- Upper bound on the reduced image length of a bilaterally `K`-chopped word. -/
theorem length_toWord_map_chop_le (φ : FreeGroup A →* FreeGroup B)
    (w : List (A × Bool)) (K : ℕ) :
    (φ (mk (SymbolicDynamics.FullShift.chop w K))).toWord.length ≤
      (φ (mk w)).toWord.length + 2 * K * morphMaxNorm φ := by
  rw [SymbolicDynamics.FullShift.chop_def]
  by_cases hw : 2 * K ≤ w.length
  · obtain ⟨hw_split, ha_le, hc_le⟩ := chop_split_data φ hw
    have hphi_eq : φ (mk ((w.drop K).take (w.length - 2 * K))) =
        (φ (mk (w.take K)))⁻¹ * φ (mk w) * (φ (mk (w.drop (w.length - K))))⁻¹ := by
      have h1 : φ (mk w) =
          φ (mk (w.take K)) * φ (mk ((w.drop K).take (w.length - 2 * K))) *
            φ (mk (w.drop (w.length - K))) := by
        conv_lhs => rw [← hw_split, ← mul_mk, ← mul_mk]
        rw [φ.map_mul, φ.map_mul]
      rw [h1]
      group
    change norm (φ (mk ((w.drop K).take (w.length - 2 * K)))) ≤
      norm (φ (mk w)) + 2 * K * morphMaxNorm φ
    rw [hphi_eq]
    have h2K : 2 * K * morphMaxNorm φ = K * morphMaxNorm φ + K * morphMaxNorm φ := by ring
    calc norm ((φ (mk (w.take K)))⁻¹ * φ (mk w) * (φ (mk (w.drop (w.length - K))))⁻¹)
        ≤ norm ((φ (mk (w.take K)))⁻¹ * φ (mk w)) +
            norm (φ (mk (w.drop (w.length - K))))⁻¹ := norm_mul_le _ _
      _ ≤ norm (φ (mk (w.take K)))⁻¹ + norm (φ (mk w)) +
            norm (φ (mk (w.drop (w.length - K))))⁻¹ := Nat.add_le_add_right (norm_mul_le _ _) _
      _ = norm (φ (mk (w.take K))) + norm (φ (mk w)) +
            norm (φ (mk (w.drop (w.length - K)))) := by simp
      _ ≤ norm (φ (mk w)) + 2 * K * morphMaxNorm φ := by omega
  · rw [show w.length - 2 * K = 0 by omega, List.take_zero, ← one_eq_mk, φ.map_one, toWord_one,
      List.length_nil]
    exact Nat.zero_le _

end ChopFactor

section Witness

/-- Witness of a nontrivial Nielsen basis-change automorphism
`φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)` sending `e₀ ↦ e₀ * e₁` and `e₁ ↦ e₁`. -/
noncomputable def nielsenFinTwoEquiv : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
  (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then of 0 * of 1 else of 1).toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then of 0 * (of 1)⁻¹ else of 1)
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

/-- Evaluation `morphMaxNorm nielsenFinTwoEquiv.toMonoidHom = 2`. -/
theorem morphMaxNorm_nielsenFinTwoEquiv :
    morphMaxNorm nielsenFinTwoEquiv.toMonoidHom = 2 := by
  have h0 : norm (nielsenFinTwoEquiv (of 0)) = 2 := by
    have hmk : nielsenFinTwoEquiv (of 0) = mk [(0, true), (1, true)] := by
      simp [nielsenFinTwoEquiv, of, mul_mk]
    rw [hmk]
    decide
  have h1 : norm (nielsenFinTwoEquiv (of 1)) = 1 := by simp [nielsenFinTwoEquiv, of, norm]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> dsimp
    · exact h0.le
    · exact h1.le.trans (by decide)
  · exact le_trans (le_of_eq h0.symm)
      (norm_map_of_le_morphMaxNorm nielsenFinTwoEquiv.toMonoidHom 0)

/-- Evaluation `morphMaxNorm nielsenFinTwoEquiv.symm.toMonoidHom = 2`. -/
theorem morphMaxNorm_nielsenFinTwoEquiv_symm :
    morphMaxNorm nielsenFinTwoEquiv.symm.toMonoidHom = 2 := by
  have h0 : norm (nielsenFinTwoEquiv.symm (of 0)) = 2 := by
    have hmk : nielsenFinTwoEquiv.symm (of 0) = mk [(0, true), (1, false)] := by
      simp [nielsenFinTwoEquiv, of, inv_mk, invRev, mul_mk]
    rw [hmk]
    decide
  have h1 : norm (nielsenFinTwoEquiv.symm (of 1)) = 1 := by simp [nielsenFinTwoEquiv, of, norm]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> dsimp
    · exact h0.le
    · exact h1.le.trans (by decide)
  · exact le_trans (le_of_eq h0.symm)
      (norm_map_of_le_morphMaxNorm nielsenFinTwoEquiv.symm.toMonoidHom 0)

/-- Evaluation `cooperBound nielsenFinTwoEquiv = 16`. -/
theorem cooperBound_nielsenFinTwoEquiv : cooperBound nielsenFinTwoEquiv = 16 := by
  rw [cooperBound_def, morphMaxNorm_nielsenFinTwoEquiv, morphMaxNorm_nielsenFinTwoEquiv_symm]
  decide

/-- Non-vacuity witness on `FreeGroup (Fin 2)` showing that `nielsenFinTwoEquiv` exhibits
strictly positive bounded cancellation `0 < lcp (φ u)⁻¹ (φ v) ≤ cooperBound φ` for uncancelled
elements `u = of 0`, `v = (of 1)⁻¹`. -/
theorem exists_lcp_inv_map_pos_and_le_cooperBound :
    ∃ u v : FreeGroup (Fin 2),
      lcp u⁻¹ v = 0 ∧
        0 < lcp (nielsenFinTwoEquiv u)⁻¹ (nielsenFinTwoEquiv v) ∧
        lcp (nielsenFinTwoEquiv u)⁻¹ (nielsenFinTwoEquiv v) ≤ cooperBound nielsenFinTwoEquiv := by
  refine ⟨of 0, (of 1)⁻¹, ?_, ?_, ?_⟩
  · have hu : (of (0 : Fin 2))⁻¹ = mk [(0, false)] := by simp [of, inv_mk, invRev]
    have hv : (of (1 : Fin 2))⁻¹ = mk [(1, false)] := by simp [of, inv_mk, invRev]
    simp [lcp_def, hu, hv, toWord_mk, reduce.cons, reduce_nil, List.commonPrefixLength_cons_cons]
  · have hu : (nielsenFinTwoEquiv (of 0))⁻¹ = mk [(1, false), (0, false)] := by
      simp [nielsenFinTwoEquiv, of, inv_mk, invRev, mul_mk]
    have hv : nielsenFinTwoEquiv (of 1)⁻¹ = mk [(1, false)] := by
      simp [nielsenFinTwoEquiv, of, inv_mk, invRev]
    simp [lcp_def, hu, hv, toWord_mk, reduce.cons, reduce_nil, List.commonPrefixLength_cons_cons,
      List.commonPrefixLength_nil_right]
  · exact lcp_inv_map_le_cooperBound nielsenFinTwoEquiv (by
      have hu : (of (0 : Fin 2))⁻¹ = mk [(0, false)] := by simp [of, inv_mk, invRev]
      have hv : (of (1 : Fin 2))⁻¹ = mk [(1, false)] := by simp [of, inv_mk, invRev]
      simp [lcp_def, hu, hv, toWord_mk, reduce.cons, reduce_nil, List.commonPrefixLength_cons_cons])

end Witness

end FreeGroup
