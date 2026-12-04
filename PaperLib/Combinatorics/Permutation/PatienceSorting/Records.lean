module

public import PaperLib.Combinatorics.Permutation.PatienceSorting.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Left-to-Right Permutation Records, Knuth's Harmonic Expectation, and Patience Sorting

This module develops left-to-right minima and left-to-right maxima of permutations in
`Equiv.Perm (Fin n)`, reversal duality under `Fin.revPerm`, the explicit last-entry
decomposition `PaperLib.Equiv.Perm.permDecomposeLast`, Knuth's harmonic expectation identities
over `ℚ` and `ℝ`, the patience-sorting lower bound via `PaperLib.List.shuffledUpSequences`, and
concrete separating witnesses on `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`.

## Main definitions

- `PaperLib.Equiv.Perm.leftToRightMinima`: left-to-right minimum indices of
  `π : Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.leftToRightMaxima`: left-to-right maximum indices of
  `π : Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.permDecomposeLast`: explicit last-entry decomposition of
  `Equiv.Perm (Fin (n + 1))`.

## Main results

- `PaperLib.Equiv.Perm.leftToRightMinima_def`, `PaperLib.Equiv.Perm.mem_leftToRightMinima`,
  `PaperLib.Equiv.Perm.leftToRightMaxima_def`, `PaperLib.Equiv.Perm.mem_leftToRightMaxima`,
  `PaperLib.Equiv.Perm.zero_mem_leftToRightMinima`,
  `PaperLib.Equiv.Perm.zero_mem_leftToRightMaxima`: basic characterizations of left-to-right
  records.
- `PaperLib.Equiv.Perm.leftToRightMinima_revPerm_mul`,
  `PaperLib.Equiv.Perm.leftToRightMaxima_revPerm_mul`,
  `PaperLib.Equiv.Perm.sum_card_leftToRightMinima_eq_sum_card_leftToRightMaxima`: reversal
  duality under left multiplication by `Fin.revPerm`.
- `PaperLib.Equiv.Perm.permDecomposeLast_apply_last`,
  `PaperLib.Equiv.Perm.permDecomposeLast_apply_castSucc`,
  `PaperLib.Equiv.Perm.permDecomposeLast_symm_fst`,
  `PaperLib.Equiv.Perm.leftToRightMinima_permDecomposeLast`,
  `PaperLib.Equiv.Perm.card_leftToRightMinima_permDecomposeLast`,
  `PaperLib.Equiv.Perm.sum_card_leftToRightMinima_succ`: last-entry decomposition laws and the
  total-minima recurrence.
- `PaperLib.Equiv.Perm.sum_card_leftToRightMinima_eq_factorial_mul_harmonic`,
  `PaperLib.Equiv.Perm.sum_card_leftToRightMaxima_eq_factorial_mul_harmonic`,
  `PaperLib.Equiv.Perm.expect_card_leftToRightMinima_eq_harmonic`,
  `PaperLib.Equiv.Perm.expect_card_leftToRightMaxima_eq_harmonic`,
  `PaperLib.Equiv.Perm.expect_card_leftToRightMinima_real_eq_harmonic`,
  `PaperLib.Equiv.Perm.expect_card_leftToRightMaxima_real_eq_harmonic`: Knuth's harmonic total
  and expectation identities for all `n : ℕ`.
- `PaperLib.Equiv.Perm.card_leftToRightMinima_le_shuffledUpSequences_ofFn`,
  `PaperLib.Equiv.Perm.harmonic_le_expect_shuffledUpSequences_ofFn`: patience-sorting pile lower
  bound and its harmonic expectation consequence.
- `PaperLib.Equiv.Perm.exists_mem_leftToRightMinima`,
  `PaperLib.Equiv.Perm.exists_not_mem_leftToRightMinima`,
  `PaperLib.Equiv.Perm.exists_mem_leftToRightMaxima`,
  `PaperLib.Equiv.Perm.exists_not_mem_leftToRightMaxima`,
  `PaperLib.Equiv.Perm.exists_card_leftToRightMinima_lt_shuffledUpSequences_ofFn`: concrete
  witnesses on `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`.

## References

- David Aldous and Persi Diaconis, *Longest increasing subsequences: from patience sorting to the
  Baik-Deift-Johansson theorem*, Bulletin of the American Mathematical Society (1999),
  DOI `10.1090/s0273-0979-99-00796-x`.
- Craige Schensted, *Longest Increasing and Decreasing Subsequences*, Canadian Journal of
  Mathematics (1961), DOI `10.4153/cjm-1961-015-3`.
- Rodica Simion and Frank W. Schmidt, *Restricted Permutations*, European Journal of Combinatorics
  (1985), DOI `10.1016/s0195-6698(85)80052-4`.
- Miklós Bóna, *Combinatorics of Permutations*, CRC Press (2022),
  DOI `10.1201/9780429274107`.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press
  (2009), DOI `10.1017/cbo9780511801655`.
-/

public section

namespace PaperLib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

section RecordsAndDuality

/-- The finset of left-to-right minimum positions of `π : Equiv.Perm (Fin n)`: indices `j` such
that `π j < π i` for all `i < j`. -/
@[expose]
def leftToRightMinima {n : ℕ} (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ i < j, π j < π i

/-- Definitional equation for `PaperLib.Equiv.Perm.leftToRightMinima`. -/
theorem leftToRightMinima_def {n : ℕ} (π : Perm (Fin n)) :
    leftToRightMinima π = Finset.univ.filter fun j ↦ ∀ i < j, π j < π i :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.leftToRightMinima`. -/
@[simp, grind =]
theorem mem_leftToRightMinima {n : ℕ} {π : Perm (Fin n)} {j : Fin n} :
    j ∈ leftToRightMinima π ↔ ∀ i < j, π j < π i := by
  simp [leftToRightMinima_def]

/-- The finset of left-to-right maximum positions of `π : Equiv.Perm (Fin n)`: indices `j` such
that `π i < π j` for all `i < j`. -/
@[expose]
def leftToRightMaxima {n : ℕ} (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ i < j, π i < π j

/-- Definitional equation for `PaperLib.Equiv.Perm.leftToRightMaxima`. -/
theorem leftToRightMaxima_def {n : ℕ} (π : Perm (Fin n)) :
    leftToRightMaxima π = Finset.univ.filter fun j ↦ ∀ i < j, π i < π j :=
  rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.leftToRightMaxima`. -/
@[simp, grind =]
theorem mem_leftToRightMaxima {n : ℕ} {π : Perm (Fin n)} {j : Fin n} :
    j ∈ leftToRightMaxima π ↔ ∀ i < j, π i < π j := by
  simp [leftToRightMaxima_def]

/-- For `NeZero n`, `0` is always a left-to-right minimum of `π : Equiv.Perm (Fin n)`. -/
theorem zero_mem_leftToRightMinima {n : ℕ} [NeZero n] (π : Perm (Fin n)) :
    0 ∈ leftToRightMinima π := by
  simp

/-- For `NeZero n`, `0` is always a left-to-right maximum of `π : Equiv.Perm (Fin n)`. -/
theorem zero_mem_leftToRightMaxima {n : ℕ} [NeZero n] (π : Perm (Fin n)) :
    0 ∈ leftToRightMaxima π := by
  simp

/-- Reversal duality: left multiplication by `Fin.revPerm` exchanges left-to-right maxima for
left-to-right minima. -/
@[simp]
theorem leftToRightMinima_revPerm_mul {n : ℕ} (π : Perm (Fin n)) :
    leftToRightMinima (Fin.revPerm * π) = leftToRightMaxima π := by
  ext j
  simp [mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Reversal duality: left multiplication by `Fin.revPerm` exchanges left-to-right minima for
left-to-right maxima. -/
@[simp]
theorem leftToRightMaxima_revPerm_mul {n : ℕ} (π : Perm (Fin n)) :
    leftToRightMaxima (Fin.revPerm * π) = leftToRightMinima π := by
  ext j
  simp [mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- The total number of left-to-right minima over `Equiv.Perm (Fin n)` equals the total number
of left-to-right maxima. -/
theorem sum_card_leftToRightMinima_eq_sum_card_leftToRightMaxima (n : ℕ) :
    ∑ π : Perm (Fin n), (leftToRightMinima π).card =
      ∑ π : Perm (Fin n), (leftToRightMaxima π).card := by
  refine Fintype.sum_equiv (_root_.Equiv.mulLeft (Fin.revPerm : Perm (Fin n))) _ _ fun π ↦ ?_
  simp

end RecordsAndDuality

section LastEntryDecomposition

/-- Explicit bijection decomposing `π : Equiv.Perm (Fin (n + 1))` into its last value
`p = π (Fin.last n)` and the relative permutation `e : Equiv.Perm (Fin n)` of the first `n`
entries via the order-preserving gap insertion `p.succAbove`. -/
@[expose]
def permDecomposeLast (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) where
  toFun x :=
    { toFun := Fin.snoc (α := fun _ ↦ Fin (n + 1)) (x.1.succAbove ∘ x.2) x.1
      invFun := x.1.insertNth (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (Fin.castSucc ∘ x.2.symm)
      left_inv i := by cases i using Fin.lastCases <;> simp
      right_inv j := by induction j using x.1.succAboveCases <;> simp }
  invFun π :=
    (π (Fin.last n),
      { toFun x :=
          if hlt : π x.castSucc < π (Fin.last n) then
            (π x.castSucc).castPred (Fin.ne_last_of_lt hlt)
          else
            (π x.castSucc).pred
              (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _)
                ((Fin.lt_or_lt_of_ne (π.injective.ne x.castSucc_ne_last)).resolve_left hlt)))
        invFun y :=
          (π.symm ((π (Fin.last n)).succAbove y)).castPred fun h ↦
            Fin.succAbove_ne (π (Fin.last n)) y (π.symm_apply_eq.mp h)
        left_inv x := by
          have h : (π (Fin.last n)).succAbove
              (if hlt : π x.castSucc < π (Fin.last n) then
                (π x.castSucc).castPred (Fin.ne_last_of_lt hlt)
              else
                (π x.castSucc).pred
                  (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _)
                    ((Fin.lt_or_lt_of_ne (π.injective.ne x.castSucc_ne_last)).resolve_left hlt)))) =
              π x.castSucc := by
            split_ifs with hlt
            · exact Fin.succAbove_castPred_of_lt _ _ hlt
            · exact Fin.succAbove_pred_of_lt _ _
                ((Fin.lt_or_lt_of_ne (π.injective.ne x.castSucc_ne_last)).resolve_left hlt)
          simp [h]
        right_inv y := by
          apply Fin.succAbove_right_injective (p := π (Fin.last n))
          dsimp only
          have hne : (π (Fin.last n)).succAbove y ≠ π (Fin.last n) := Fin.succAbove_ne _ _
          split_ifs with hlt
          · simp only [Fin.castSucc_castPred, apply_symm_apply] at hlt ⊢
            exact Fin.succAbove_castPred_of_lt _ _ hlt
          · simp only [Fin.castSucc_castPred, apply_symm_apply] at hlt ⊢
            exact Fin.succAbove_pred_of_lt _ _ ((Fin.lt_or_lt_of_ne hne).resolve_left hlt) })
  left_inv := by
    rintro ⟨p, e⟩
    refine Prod.ext (by simp) (_root_.Equiv.ext fun i ↦ ?_)
    apply Fin.succAbove_right_injective (p := p)
    have hlast : Fin.snoc (α := fun _ ↦ Fin (n + 1)) (p.succAbove ∘ e) p (Fin.last n) = p :=
      Fin.snoc_last _ _
    have hcast : Fin.snoc (α := fun _ ↦ Fin (n + 1)) (p.succAbove ∘ e) p i.castSucc =
        p.succAbove (e i) :=
      Fin.snoc_castSucc _ _ _
    dsimp only [coe_fn_mk]
    split_ifs with hlt
    · simp only [hlast, hcast] at hlt ⊢
      exact Fin.succAbove_castPred_of_lt _ _ hlt
    · simp only [hlast, hcast] at hlt ⊢
      exact Fin.succAbove_pred_of_lt _ _
        ((Fin.lt_or_lt_of_ne (Fin.succAbove_ne p (e i))).resolve_left hlt)
  right_inv π := by
    refine _root_.Equiv.ext fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => simp
    | cast x =>
      simp only [coe_fn_mk, Fin.snoc_castSucc, Function.comp_apply]
      split_ifs with hlt
      · exact Fin.succAbove_castPred_of_lt _ _ hlt
      · exact Fin.succAbove_pred_of_lt _ _
          ((Fin.lt_or_lt_of_ne (π.injective.ne x.castSucc_ne_last)).resolve_left hlt)

/-- Applying `permDecomposeLast n (p, e)` to `Fin.last n` yields `p`. -/
@[simp]
theorem permDecomposeLast_apply_last (n : ℕ) (p : Fin (n + 1)) (e : Perm (Fin n)) :
    permDecomposeLast n (p, e) (Fin.last n) = p :=
  Fin.snoc_last (α := fun _ ↦ Fin (n + 1)) p (p.succAbove ∘ e)

/-- Applying `permDecomposeLast n (p, e)` to `i.castSucc` yields `p.succAbove (e i)`. -/
@[simp]
theorem permDecomposeLast_apply_castSucc (n : ℕ) (p : Fin (n + 1)) (e : Perm (Fin n))
    (i : Fin n) :
    permDecomposeLast n (p, e) i.castSucc = p.succAbove (e i) :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin (n + 1)) p (p.succAbove ∘ e) i

/-- The first component of `(permDecomposeLast n).symm π` is `π (Fin.last n)`. -/
@[simp]
theorem permDecomposeLast_symm_fst (n : ℕ) (π : Perm (Fin (n + 1))) :
    ((permDecomposeLast n).symm π).1 = π (Fin.last n) :=
  rfl

/-- Left-to-right minima under `permDecomposeLast`: the initial `n` positions match
`leftToRightMinima e` via `Fin.castSuccEmb`, and `Fin.last n` is a new minimum iff `p = 0`. -/
theorem leftToRightMinima_permDecomposeLast {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    leftToRightMinima (permDecomposeLast n (p, e)) =
      if p = 0 then insert (Fin.last n) ((leftToRightMinima e).map Fin.castSuccEmb)
      else (leftToRightMinima e).map Fin.castSuccEmb := by
  have hlast : Fin.last n ∈ leftToRightMinima (permDecomposeLast n (p, e)) ↔ p = 0 := by
    rw [mem_leftToRightMinima, permDecomposeLast_apply_last]
    constructor
    · intro h
      by_contra hp0
      cases n with
      | zero => exact hp0 (Fin.eq_zero p)
      | succ m =>
        have hlt := h (e.symm 0).castSucc (Fin.castSucc_lt_last _)
        rw [permDecomposeLast_apply_castSucc, apply_symm_apply,
          Fin.succAbove_ne_zero_zero hp0] at hlt
        exact Fin.not_lt_zero p hlt
    · rintro rfl i hi
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
      rw [permDecomposeLast_apply_castSucc, Fin.zero_succAbove]
      exact Fin.succ_pos _
  ext j
  cases j using Fin.lastCases with
  | last =>
    split_ifs with hp0
    · rw [Finset.mem_insert]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hlast.mpr hp0⟩
    · rw [Finset.mem_map]
      exact ⟨fun h ↦ absurd (hlast.mp h) hp0, fun ⟨k, _, hk⟩ ↦ absurd hk k.castSucc_ne_last⟩
  | cast k =>
    have hmem : k.castSucc ∈ leftToRightMinima (permDecomposeLast n (p, e)) ↔
        k ∈ leftToRightMinima e := by
      simp only [mem_leftToRightMinima, permDecomposeLast_apply_castSucc]
      constructor
      · intro hk i hik
        have hlt := hk i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hik)
        rw [permDecomposeLast_apply_castSucc] at hlt
        exact (Fin.strictMono_succAbove p).lt_iff_lt.mp hlt
      · intro hk i hi
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hi.trans k.castSucc_lt_last).ne
        rw [permDecomposeLast_apply_castSucc]
        exact (Fin.strictMono_succAbove p).lt_iff_lt.mpr
          (hk i' (Fin.castSucc_lt_castSucc_iff.mp hi))
    split_ifs <;> simp [hmem, Fin.castSucc_ne_last]

/-- Cardinality of left-to-right minima under `permDecomposeLast`. -/
@[simp]
theorem card_leftToRightMinima_permDecomposeLast {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    (leftToRightMinima (permDecomposeLast n (p, e))).card =
      (leftToRightMinima e).card + if p = 0 then 1 else 0 := by
  rw [leftToRightMinima_permDecomposeLast]
  split_ifs with hp0
  · rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  · rw [Finset.card_map, add_zero]

/-- Recurrence for the total number of left-to-right minima across `Equiv.Perm (Fin (n + 1))`. -/
theorem sum_card_leftToRightMinima_succ (n : ℕ) :
    ∑ π : Perm (Fin (n + 1)), (leftToRightMinima π).card =
      (n + 1) * (∑ π : Perm (Fin n), (leftToRightMinima π).card) + n.factorial := by
  rw [Fintype.sum_equiv (permDecomposeLast n).symm _
    (fun x : Fin (n + 1) × Perm (Fin n) ↦ (leftToRightMinima (permDecomposeLast n x)).card)
    (fun π ↦ by simp)]
  rw [Fintype.sum_prod_type_right]
  simp_rw [card_leftToRightMinima_permDecomposeLast, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.mul_sum, Fintype.card_perm, Fintype.card_fin, mul_one]

end LastEntryDecomposition

section KnuthHarmonicExpectation

/-- Total number of left-to-right minima over `Equiv.Perm (Fin n)` equals `n! * harmonic n` in
`ℚ`. -/
theorem sum_card_leftToRightMinima_eq_factorial_mul_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((leftToRightMinima π).card : ℚ)) = (n.factorial : ℚ) * harmonic n := by
  induction n with
  | zero =>
    have h0 : ∀ π : Perm (Fin 0), leftToRightMinima π = ∅ := fun π ↦ by
      ext i; exact i.elim0
    simp [h0]
  | succ n ih =>
    have hnat := congrArg ((↑) : ℕ → ℚ) (sum_card_leftToRightMinima_succ n)
    push_cast at hnat
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [hnat, ih, Nat.factorial_succ, Nat.cast_mul, harmonic_succ, mul_add, mul_assoc,
      mul_right_comm ((n + 1 : ℕ) : ℚ), mul_inv_cancel₀ hne, one_mul]
    simp [Nat.cast_add, Nat.cast_one]

/-- Total number of left-to-right maxima over `Equiv.Perm (Fin n)` equals `n! * harmonic n` in
`ℚ`. -/
theorem sum_card_leftToRightMaxima_eq_factorial_mul_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((leftToRightMaxima π).card : ℚ)) = (n.factorial : ℚ) * harmonic n := by
  have h := congrArg ((↑) : ℕ → ℚ) (sum_card_leftToRightMinima_eq_sum_card_leftToRightMaxima n).symm
  push_cast at h
  exact h.trans (sum_card_leftToRightMinima_eq_factorial_mul_harmonic n)

/-- **Knuth's harmonic expectation theorem (left-to-right minima, rational)**: the average number of
left-to-right minima of a uniformly random permutation in `Equiv.Perm (Fin n)` equals `harmonic n`
for every `n : ℕ` (`0 < n.factorial`). -/
theorem expect_card_leftToRightMinima_eq_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((leftToRightMinima π).card : ℚ)) / (n.factorial : ℚ) = harmonic n := by
  rw [sum_card_leftToRightMinima_eq_factorial_mul_harmonic, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- **Knuth's harmonic expectation theorem (left-to-right maxima, rational)**: the average number of
left-to-right maxima of a uniformly random permutation in `Equiv.Perm (Fin n)` equals `harmonic n`
for every `n : ℕ` (`0 < n.factorial`). -/
theorem expect_card_leftToRightMaxima_eq_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((leftToRightMaxima π).card : ℚ)) / (n.factorial : ℚ) = harmonic n := by
  rw [sum_card_leftToRightMaxima_eq_factorial_mul_harmonic, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- **Knuth's harmonic expectation theorem (left-to-right minima, real)**: the average number of
left-to-right minima of a uniformly random permutation in `Equiv.Perm (Fin n)` equals
`(harmonic n : ℝ)`. -/
theorem expect_card_leftToRightMinima_real_eq_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((leftToRightMinima π).card : ℝ)) / (n.factorial : ℝ) =
      (harmonic n : ℝ) := by
  have h := congrArg (Rat.castHom ℝ) (expect_card_leftToRightMinima_eq_harmonic n)
  simpa only [map_div₀, map_sum, map_natCast, Rat.coe_castHom] using h

/-- **Knuth's harmonic expectation theorem (left-to-right maxima, real)**: the average number of
left-to-right maxima of a uniformly random permutation in `Equiv.Perm (Fin n)` equals
`(harmonic n : ℝ)`. -/
theorem expect_card_leftToRightMaxima_real_eq_harmonic (n : ℕ) :
    (∑ π : Perm (Fin n), ((leftToRightMaxima π).card : ℝ)) / (n.factorial : ℝ) =
      (harmonic n : ℝ) := by
  have h := congrArg (Rat.castHom ℝ) (expect_card_leftToRightMaxima_eq_harmonic n)
  simpa only [map_div₀, map_sum, map_natCast, Rat.coe_castHom] using h

end KnuthHarmonicExpectation

section PatienceSortingBridge

private theorem mem_of_mem_foldl_patienceStep {α : Type*} [LinearOrder α] {x : α} :
    ∀ {X A : List α}, x ∈ X.foldl PaperLib.List.patienceStep A → x ∈ X ∨ x ∈ A
  | [], _, hx => Or.inr hx
  | y :: ys, A, hx => by
    rw [List.foldl_cons] at hx
    rcases mem_of_mem_foldl_patienceStep hx with hy | hA
    · exact Or.inl (List.mem_cons_of_mem y hy)
    · rcases PaperLib.List.mem_patienceStep hA with rfl | hA'
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hA'

private theorem mem_of_mem_patiencePiles {α : Type*} [LinearOrder α] {x : α} {X : List α}
    (hx : x ∈ PaperLib.List.patiencePiles X) : x ∈ X := by
  rw [PaperLib.List.patiencePiles_def] at hx
  exact (mem_of_mem_foldl_patienceStep hx).resolve_right (by simp)

private theorem card_records_le_shuffledUpSequences_ofFn {α : Type*} [LinearOrder α] :
    ∀ {m : ℕ} (f : Fin m → α),
      (Finset.univ.filter fun j ↦ ∀ i < j, f j < f i).card ≤
        PaperLib.List.shuffledUpSequences (List.ofFn f)
  | 0, _ => by simp
  | m + 1, f => by
    let f' : Fin m → α := fun i ↦ f i.castSucc
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ ∀ i < j, f j < f i
    let S' : Finset (Fin m) := Finset.univ.filter fun j ↦ ∀ i < j, f' j < f' i
    have ih := card_records_le_shuffledUpSequences_ofFn f'
    have hofFn : List.ofFn f = List.ofFn f' ++ [f (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    have hsub : S.filter (· ≠ Fin.last m) = S'.map Fin.castSuccEmb := by
      ext j
      cases j using Fin.lastCases with
      | last => simp
      | cast k =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.castSucc_ne_last,
          not_false_eq_true, and_true, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj,
          exists_eq_right, S, S', f']
        constructor
        · intro hk i hik
          exact hk i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hik)
        · intro hk i hi
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hi.trans k.castSucc_lt_last).ne
          exact hk i' (Fin.castSucc_lt_castSucc_iff.mp hi)
    by_cases hlast : Fin.last m ∈ S
    · have hS_eq : S = insert (Fin.last m) (S'.map Fin.castSuccEmb) := by
        rw [← hsub]
        ext j
        by_cases hj : j = Fin.last m <;> simp [hj, hlast]
      have hgt : ∀ a ∈ PaperLib.List.patiencePiles (List.ofFn f'), f (Fin.last m) < a := by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (mem_of_mem_patiencePiles ha)
        exact (Finset.mem_filter.mp hlast).2 i.castSucc (Fin.castSucc_lt_last i)
      have hcard : S.card = S'.card + 1 := by
        rw [hS_eq, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
      rw [hcard, hofFn, PaperLib.List.shuffledUpSequences_def,
        PaperLib.List.patiencePiles_append_singleton,
        PaperLib.List.patienceStep_eq_cons_of_forall_gt _ _ hgt, List.length_cons,
        ← PaperLib.List.shuffledUpSequences_def]
      exact Nat.succ_le_succ ih
    · have hS_eq : S = S'.map Fin.castSuccEmb := by
        rw [← hsub]
        ext j
        by_cases hj : j = Fin.last m <;> simp [hj, hlast]
      have hcard : S.card = S'.card := by rw [hS_eq, Finset.card_map]
      rw [hcard, hofFn, PaperLib.List.shuffledUpSequences_def,
        PaperLib.List.patiencePiles_append_singleton]
      exact ih.trans (PaperLib.List.length_le_length_patienceStep _ _)

/-- **Patience sorting lower bound**: the number of left-to-right minima of `π : Equiv.Perm (Fin n)`
never exceeds the shuffled up-sequences invariant
`PaperLib.List.shuffledUpSequences (List.ofFn π)`. -/
theorem card_leftToRightMinima_le_shuffledUpSequences_ofFn {n : ℕ} (π : Perm (Fin n)) :
    (leftToRightMinima π).card ≤ PaperLib.List.shuffledUpSequences (List.ofFn π) := by
  rw [leftToRightMinima_def]
  exact card_records_le_shuffledUpSequences_ofFn π

/-- Consequently, the expected value of `PaperLib.List.shuffledUpSequences (List.ofFn π)` over
uniform permutations in `Equiv.Perm (Fin n)` is bounded below by `harmonic n`. -/
theorem harmonic_le_expect_shuffledUpSequences_ofFn (n : ℕ) :
    harmonic n ≤
      (∑ π : Perm (Fin n),
        (PaperLib.List.shuffledUpSequences (List.ofFn π) : ℚ)) / (n.factorial : ℚ) := by
  rw [← expect_card_leftToRightMinima_eq_harmonic n]
  gcongr with π _
  exact card_leftToRightMinima_le_shuffledUpSequences_ofFn π

end PatienceSortingBridge

section Witnesses

/-- Concrete positive witness on `Equiv.Perm (Fin 3)` for `leftToRightMinima`:
`0, 2 ∈ leftToRightMinima (finRotate 3)`. -/
theorem exists_mem_leftToRightMinima :
    ∃ (π : Perm (Fin 3)) (j : Fin 3), j ∈ leftToRightMinima π :=
  ⟨finRotate 3, 2, by decide⟩

/-- Concrete negative witness on `Equiv.Perm (Fin 3)` for `leftToRightMinima`:
`1 ∉ leftToRightMinima (finRotate 3)` (since `(finRotate 3) 0 = 1 < 2 = (finRotate 3) 1`). -/
theorem exists_not_mem_leftToRightMinima :
    ∃ (π : Perm (Fin 3)) (j : Fin 3), j ∉ leftToRightMinima π :=
  ⟨finRotate 3, 1, by decide⟩

/-- Concrete positive witness on `Equiv.Perm (Fin 3)` for `leftToRightMaxima`:
`1 ∈ leftToRightMaxima (finRotate 3)`. -/
theorem exists_mem_leftToRightMaxima :
    ∃ (π : Perm (Fin 3)) (j : Fin 3), j ∈ leftToRightMaxima π :=
  ⟨finRotate 3, 1, by decide⟩

/-- Concrete negative witness on `Equiv.Perm (Fin 3)` for `leftToRightMaxima`:
`2 ∉ leftToRightMaxima (finRotate 3)` (since `(finRotate 3) 2 = 0 < 1 = (finRotate 3) 0`). -/
theorem exists_not_mem_leftToRightMaxima :
    ∃ (π : Perm (Fin 3)) (j : Fin 3), j ∉ leftToRightMaxima π :=
  ⟨finRotate 3, 2, by decide⟩

/-- Strict-separation witness for `card_leftToRightMinima_le_shuffledUpSequences_ofFn`: on `Fin 4`,
`Equiv.swap (1 : Fin 4) 3` (word `[0, 3, 2, 1]`) has `1` left-to-right minimum and
`shuffledUpSequences` equal to `3`. -/
theorem exists_card_leftToRightMinima_lt_shuffledUpSequences_ofFn :
    ∃ π : Perm (Fin 4),
      (leftToRightMinima π).card < PaperLib.List.shuffledUpSequences (List.ofFn π) :=
  ⟨_root_.Equiv.swap (1 : Fin 4) 3, by decide⟩

end Witnesses

end PaperLib.Equiv.Perm
