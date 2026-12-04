module

public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Catalan Enumeration of Length-3 Pattern-Avoiding Permutations

Establishes the classical Knuth–Simion–Schmidt Catalan enumeration for all six length-3
pattern-avoiding permutation classes on `Equiv.Perm (Fin n)` across every `n : ℕ`:

1. **Recursive Catalan decomposition for `132`-avoiding permutations**: splitting a `132`-avoiding
   permutation `ω : Equiv.Perm (Fin (n + 1))` at the unique position `k = ω.symm (Fin.last n)` of
   its maximum value yields an explicit bijection `Equiv.Perm.avoids132SuccEquiv n` between
   `132`-avoiding permutations of `Fin (n + 1)` and triples `(k, u, v)` where `k : Fin (n + 1)`
   and `u`, `v` are `132`-avoiding permutations of `Fin k.1` and `Fin (n - k.1)`. Induction via
   `catalan_zero` and `catalan_succ` yields `Equiv.Perm.card_avoidsPattern_perm132_eq`.
2. **Dihedral cardinality transport**: general equivalences on pattern-avoiding subtypes under
   reversal, complement, reverse-complement, and inversion equate avoidance counts across dihedral
   orbits, immediately giving `card_avoidsPattern_perm231`, `card_avoidsPattern_perm312`, and
   `card_avoidsPattern_perm213`.
3. **Bridge to `123`- and `321`-avoiding permutations**: identifying `Equiv.Perm.AvoidsPattern`
   for `perm123` with `Equiv.Perm.Avoids123` from
   `PaperLib.Combinatorics.Enumerative.Krattenthaler` yields `card_avoidsPattern_perm123` and
   (by reversal) `card_avoidsPattern_perm321`.
4. **Unified length-3 theorem and Wilf-equivalence**: `PatternPerm.eq_of_size_eq_three` combines
   all six classes into `Equiv.Perm.card_avoidsPattern_of_size_eq_three` and
   `PatternPerm.isWilfEquivalent_of_size_eq_three`.

## Main declarations

- **Dihedral avoidance equivalences**: `Equiv.Perm.avoidsPatternReverseEquiv`,
  `Equiv.Perm.avoidsPatternComplementEquiv`, `Equiv.Perm.avoidsPatternRevComplementEquiv`,
  `Equiv.Perm.avoidsPatternInvEquiv`, and the corresponding cardinality identities
  `Equiv.Perm.card_avoidsPattern_reverse`, `Equiv.Perm.card_avoidsPattern_complement`,
  `Equiv.Perm.card_avoidsPattern_revComplement`, `Equiv.Perm.card_avoidsPattern_inv`.
- **Catalan decomposition for `132`-avoiding permutations**: `Equiv.Perm.avoids132Left`,
  `Equiv.Perm.avoids132Right`, `Equiv.Perm.avoids132Join`, `Equiv.Perm.avoids132SuccEquiv`, and
  `Equiv.Perm.card_avoidsPattern_perm132_eq`.
- **Length-3 pattern counts & `Avoids123` bridge**:
  `Equiv.Perm.avoidsPattern_perm123_iff_avoids123`, `Equiv.Perm.card_avoidsPattern_perm231`,
  `Equiv.Perm.card_avoidsPattern_perm312`, `Equiv.Perm.card_avoidsPattern_perm213`,
  `Equiv.Perm.card_avoidsPattern_perm123`, `Equiv.Perm.card_avoidsPattern_perm321`.
- **Unified length-3 Catalan enumeration & Wilf-equivalence**:
  `Equiv.Perm.card_avoidsPattern_of_size_eq_three`, `PatternPerm.isWilfEquivalent_of_size_eq_three`,
  and concrete `n = 3, 4` witnesses.
-/

public section

namespace Equiv.Perm

/-! ### Dihedral equivalences and cardinality transport for pattern avoidance -/

section DihedralCardinality

/-- Reversing positions gives an explicit bijection between `π`-avoiding and `π.reverse`-avoiding
permutations of `Fin n`. -/
def avoidsPatternReverseEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern π.reverse} where
  toFun x := ⟨x.1 * Fin.revPerm, by
    simpa only [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_reverse] using x.2⟩
  invFun y := ⟨y.1 * Fin.revPerm, (avoidsPattern_mul_revPerm_iff y.1 π).mpr y.2⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

@[simp, grind =] theorem avoidsPatternReverseEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsPatternReverseEquiv n π x).1 = x.1 * Fin.revPerm := (rfl)

@[simp, grind =] theorem avoidsPatternReverseEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.reverse}) :
    ((avoidsPatternReverseEquiv n π).symm y).1 = y.1 * Fin.revPerm := (rfl)

/-- Complementing values gives an explicit bijection between `π`-avoiding and
`π.complement`-avoiding permutations of `Fin n`. -/
def avoidsPatternComplementEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern π.complement} where
  toFun x := ⟨Fin.revPerm * x.1, by
    simpa only [avoidsPattern_revPerm_mul_iff, PatternPerm.complement_complement] using x.2⟩
  invFun y := ⟨Fin.revPerm * y.1, (avoidsPattern_revPerm_mul_iff y.1 π).mpr y.2⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

@[simp, grind =] theorem avoidsPatternComplementEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsPatternComplementEquiv n π x).1 = Fin.revPerm * x.1 := (rfl)

@[simp, grind =] theorem avoidsPatternComplementEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.complement}) :
    ((avoidsPatternComplementEquiv n π).symm y).1 = Fin.revPerm * y.1 := (rfl)

/-- Reverse-complement gives an explicit bijection between `π`-avoiding and
`π.revComplement`-avoiding permutations of `Fin n`. -/
def avoidsPatternRevComplementEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern π.revComplement} where
  toFun x := ⟨Fin.revPerm * x.1 * Fin.revPerm, by
    simpa only [avoidsPattern_revComplement_iff, PatternPerm.revComplement_revComplement] using x.2⟩
  invFun y := ⟨Fin.revPerm * y.1 * Fin.revPerm, (avoidsPattern_revComplement_iff y.1 π).mpr y.2⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

@[simp, grind =] theorem avoidsPatternRevComplementEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsPatternRevComplementEquiv n π x).1 = Fin.revPerm * x.1 * Fin.revPerm := (rfl)

@[simp, grind =] theorem avoidsPatternRevComplementEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.revComplement}) :
    ((avoidsPatternRevComplementEquiv n π).symm y).1 = Fin.revPerm * y.1 * Fin.revPerm := (rfl)

/-- Inversion gives an explicit bijection between `π`-avoiding and `π.inv`-avoiding permutations of
`Fin n`. -/
def avoidsPatternInvEquiv (n : ℕ) (π : PatternPerm) :
    {ω : Perm (Fin n) // ω.AvoidsPattern π} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern π.inv} where
  toFun x := ⟨x.1⁻¹, by simpa only [avoidsPattern_inv_iff, PatternPerm.inv_inv] using x.2⟩
  invFun y := ⟨y.1⁻¹, (avoidsPattern_inv_iff y.1 π).mpr y.2⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv y := Subtype.ext (inv_inv y.1)

@[simp, grind =] theorem avoidsPatternInvEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern π}) :
    (avoidsPatternInvEquiv n π x).1 = x.1⁻¹ := (rfl)

@[simp, grind =] theorem avoidsPatternInvEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern π.inv}) :
    ((avoidsPatternInvEquiv n π).symm y).1 = y.1⁻¹ := (rfl)

/-- The number of `π.reverse`-avoiding permutations of `Fin n` equals the number of `π`-avoiding
permutations of `Fin n`. -/
theorem card_avoidsPattern_reverse (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.reverse).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (avoidsPatternReverseEquiv n π).symm

/-- The number of `π.complement`-avoiding permutations of `Fin n` equals the number of `π`-avoiding
permutations of `Fin n`. -/
theorem card_avoidsPattern_complement (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.complement).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (avoidsPatternComplementEquiv n π).symm

/-- The number of `π.revComplement`-avoiding permutations of `Fin n` equals the number of
`π`-avoiding permutations of `Fin n`. -/
theorem card_avoidsPattern_revComplement (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.revComplement).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (avoidsPatternRevComplementEquiv n π).symm

/-- The number of `π.inv`-avoiding permutations of `Fin n` equals the number of `π`-avoiding
permutations of `Fin n`. -/
theorem card_avoidsPattern_inv (n : ℕ) (π : PatternPerm) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π.inv).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (avoidsPatternInvEquiv n π).symm

end DihedralCardinality

/-! ### Recursive Catalan decomposition of `132`-avoiding permutations -/

section Avoids132Decomposition

private lemma avoids132_lt_of_lt_max_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) {i j : Fin (n + 1)}
    (hi : i < ω.symm (Fin.last n)) (hj : ω.symm (Fin.last n) < j) :
    ω j < ω i := by
  have hne : ω i ≠ ω j := fun h ↦ (hi.trans hj).ne (ω.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exfalso
    have hmax : ω (ω.symm (Fin.last n)) = Fin.last n := ω.apply_symm_apply _
    have hjl : ω j < ω (ω.symm (Fin.last n)) := by
      rw [hmax]
      exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦
        hj.ne' (ω.injective (heq.trans hmax.symm))
    exact (avoidsPattern_perm132_iff ω).mp hω i (ω.symm (Fin.last n)) j hi hj ⟨hlt, hjl⟩
  · exact hgt

private lemma avoids132_val_ge_of_lt_max {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) {i : Fin (n + 1)}
    (hi : i < ω.symm (Fin.last n)) :
    n - (ω.symm (Fin.last n)).val ≤ (ω i).val := by
  let k := ω.symm (Fin.last n)
  have hsub : (Finset.Ioi k).image ω ⊆ Finset.Iio (ω i) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact Finset.mem_Iio.mpr (avoids132_lt_of_lt_max_lt hω hi (Finset.mem_Ioi.mp hj))
  have hcard :=
    (Finset.card_image_of_injective (Finset.Ioi k) ω.injective).symm.trans_le
      (Finset.card_le_card hsub)
  rw [Fin.card_Ioi, Fin.card_Iio] at hcard
  omega

private lemma avoids132_val_lt_of_max_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) {j : Fin (n + 1)}
    (hj : ω.symm (Fin.last n) < j) :
    (ω j).val < n - (ω.symm (Fin.last n)).val := by
  let k := ω.symm (Fin.last n)
  have hsub : (Finset.Iio k).image ω ⊆ (Finset.Ioi (ω j)).erase (Fin.last n) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hik : i < k := Finset.mem_Iio.mp hi
    refine Finset.mem_erase.mpr
      ⟨fun heq ↦ hik.ne (ω.injective (heq.trans (ω.apply_symm_apply _).symm)),
       Finset.mem_Ioi.mpr (avoids132_lt_of_lt_max_lt hω hik hj)⟩
  have hcard :=
    (Finset.card_image_of_injective (Finset.Iio k) ω.injective).symm.trans_le
      (Finset.card_le_card hsub)
  have hlast_mem : Fin.last n ∈ Finset.Ioi (ω j) := Finset.mem_Ioi.mpr <|
    lt_of_le_of_ne (Fin.le_last _) fun heq ↦
      hj.ne' (ω.injective (heq.trans (ω.apply_symm_apply _).symm))
  have herase : ((Finset.Ioi (ω j)).erase (Fin.last n)).card + 1 = (Finset.Ioi (ω j)).card :=
    Finset.card_erase_add_one hlast_mem
  rw [Fin.card_Iio] at hcard
  rw [Fin.card_Ioi] at herase
  omega

private lemma avoids132_val_lt_n_of_ne_max {n : ℕ} (ω : Perm (Fin (n + 1))) {i : Fin (n + 1)}
    (hi : i ≠ ω.symm (Fin.last n)) :
    (ω i).val < n := by
  have hne : ω i ≠ Fin.last n := fun h ↦ hi (ω.injective (h.trans (ω.apply_symm_apply _).symm))
  exact Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last _) hne)

private lemma avoids132_symm_lt_max_of_ge {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) {y : Fin (n + 1)}
    (hge : n - (ω.symm (Fin.last n)).val ≤ y.val) (hlt : y.val < n) :
    (ω.symm y).val < (ω.symm (Fin.last n)).val := by
  by_contra hnot
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with heq | hgt
  · have hEq : ω.symm y = ω.symm (Fin.last n) := Fin.ext heq.symm
    have hy : y = Fin.last n := ω.symm.injective hEq
    exact Nat.ne_of_lt hlt (congrArg Fin.val hy)
  · have hval := avoids132_val_lt_of_max_lt hω (Fin.lt_def.mpr hgt)
    rw [ω.apply_symm_apply] at hval
    omega

private lemma avoids132_symm_gt_max_of_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) {y : Fin (n + 1)}
    (hlt : y.val < n - (ω.symm (Fin.last n)).val) :
    (ω.symm (Fin.last n)).val < (ω.symm y).val := by
  by_contra hnot
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with heq | hlt'
  · have hEq : ω.symm y = ω.symm (Fin.last n) := Fin.ext heq
    have hy : y = Fin.last n := ω.symm.injective hEq
    have := congrArg Fin.val hy
    dsimp [Fin.last] at this
    omega
  · have hval := avoids132_val_ge_of_lt_max hω (Fin.lt_def.mpr hlt')
    rw [ω.apply_symm_apply] at hval
    omega

/-- Left factor of a `132`-avoiding permutation `ω : Perm (Fin (n + 1))` obtained by restricting
`ω` to indices strictly left of `k = ω.symm (Fin.last n)` and shifting values down by `n - k`. -/
def avoids132Left {n : ℕ} (ω : Perm (Fin (n + 1))) (hω : ω.AvoidsPattern PatternPerm.perm132) :
    Perm (Fin (ω.symm (Fin.last n)).val) where
  toFun r :=
    ⟨(ω ⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩).val -
        (n - (ω.symm (Fin.last n)).val), by
      have hlt := avoids132_val_lt_n_of_ne_max ω
        (i := ⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩)
        (fun h ↦ Nat.ne_of_lt r.isLt (congrArg Fin.val h))
      have hk := (ω.symm (Fin.last n)).isLt
      have hr : 0 < (ω.symm (Fin.last n)).val := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      omega⟩
  invFun y :=
    ⟨(ω.symm ⟨n - (ω.symm (Fin.last n)).val + y.val, by
        have hk := (ω.symm (Fin.last n)).isLt; omega⟩).val,
      avoids132_symm_lt_max_of_ge hω (Nat.le_add_right _ _) (by
        have hk := (ω.symm (Fin.last n)).isLt; dsimp; omega)⟩
  left_inv r := by
    apply Fin.ext
    have hr : (⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩ : Fin (n + 1)) <
        ω.symm (Fin.last n) := Fin.lt_def.mpr r.isLt
    have hge := avoids132_val_ge_of_lt_max hω hr
    have hEq : (⟨n - (ω.symm (Fin.last n)).val +
        ((ω ⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩).val -
          (n - (ω.symm (Fin.last n)).val)), by
        have hlt := avoids132_val_lt_n_of_ne_max ω
          (i := ⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩)
          (fun h ↦ Nat.ne_of_lt r.isLt (congrArg Fin.val h))
        omega⟩ : Fin (n + 1)) =
        ω ⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩ := by
      apply Fin.ext; dsimp; omega
    have hsymm := congrArg (fun x ↦ (ω.symm x).val) hEq
    simpa only [Equiv.symm_apply_apply] using hsymm
  right_inv y := by
    apply Fin.ext
    have hk := (ω.symm (Fin.last n)).isLt
    let z : Fin (n + 1) := ⟨n - (ω.symm (Fin.last n)).val + y.val, by omega⟩
    have hz : z.val < n := by dsimp [z]; omega
    have hEq : ω ⟨(ω.symm z).val,
        Nat.lt_trans (avoids132_symm_lt_max_of_ge hω (Nat.le_add_right _ _) hz) hk⟩ = z := by
      simpa only [Fin.eta] using ω.apply_symm_apply z
    have hval := congrArg Fin.val hEq
    dsimp [z] at hval ⊢
    omega

/-- Right factor of a `132`-avoiding permutation `ω : Perm (Fin (n + 1))` obtained by restricting
`ω` to indices strictly right of `k = ω.symm (Fin.last n)`. -/
def avoids132Right {n : ℕ} (ω : Perm (Fin (n + 1))) (hω : ω.AvoidsPattern PatternPerm.perm132) :
    Perm (Fin (n - (ω.symm (Fin.last n)).val)) where
  toFun s :=
    ⟨(ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, by omega⟩).val,
      avoids132_val_lt_of_max_lt hω (Fin.lt_def.mpr (by dsimp; omega))⟩
  invFun y :=
    ⟨(ω.symm ⟨y.val, by omega⟩).val - ((ω.symm (Fin.last n)).val + 1), by
      have hgt := avoids132_symm_gt_max_of_lt hω (y := ⟨y.val, by omega⟩) y.isLt
      have hlt := (ω.symm ⟨y.val, by omega⟩).isLt
      omega⟩
  left_inv s := by
    apply Fin.ext
    have hlt_s : (ω.symm (Fin.last n)).val + 1 + s.val < n + 1 := by omega
    have hval_lt : (ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, hlt_s⟩).val < n + 1 :=
      (ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, hlt_s⟩).isLt
    have hEq : (⟨(ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, hlt_s⟩).val, hval_lt⟩ : Fin (n + 1)) =
        ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, hlt_s⟩ := Fin.ext rfl
    change (ω.symm ⟨(ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, hlt_s⟩).val, hval_lt⟩).val -
        ((ω.symm (Fin.last n)).val + 1) = s.val
    rw [hEq, Equiv.symm_apply_apply]
    dsimp; omega
  right_inv y := by
    apply Fin.ext
    have hgt := avoids132_symm_gt_max_of_lt hω (y := ⟨y.val, by omega⟩) y.isLt
    have hEq : (⟨(ω.symm (Fin.last n)).val + 1 +
        ((ω.symm ⟨y.val, by omega⟩).val - ((ω.symm (Fin.last n)).val + 1)), by
        have := (ω.symm ⟨y.val, by omega⟩).isLt; omega⟩ : Fin (n + 1)) =
        ω.symm ⟨y.val, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have happ := congrArg (fun x ↦ (ω x).val) hEq
    simpa only [Equiv.apply_symm_apply] using happ

/-- Value evaluation of `avoids132Left ω hω`. -/
theorem avoids132Left_val {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm132) (r : Fin (ω.symm (Fin.last n)).val) :
    (avoids132Left ω hω r).val =
      (ω ⟨r.val, Nat.lt_trans r.isLt (ω.symm (Fin.last n)).isLt⟩).val -
        (n - (ω.symm (Fin.last n)).val) := (rfl)

/-- Value evaluation of `avoids132Right ω hω`. -/
theorem avoids132Right_val {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm132) (s : Fin (n - (ω.symm (Fin.last n)).val)) :
    (avoids132Right ω hω s).val =
      (ω ⟨(ω.symm (Fin.last n)).val + 1 + s.val, by omega⟩).val := (rfl)

/-- The left factor `avoids132Left ω hω` of a `132`-avoiding permutation avoids `132`. -/
theorem avoidsPattern_avoids132Left {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (avoids132Left ω hω).AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff]
  intro a b c hab hbc ⟨hac, hcb⟩
  have hk := (ω.symm (Fin.last n)).isLt
  have hgea := avoids132_val_ge_of_lt_max hω
    (i := ⟨a.val, Nat.lt_trans a.isLt hk⟩) (Fin.lt_def.mpr a.isLt)
  have hgeb := avoids132_val_ge_of_lt_max hω
    (i := ⟨b.val, Nat.lt_trans b.isLt hk⟩) (Fin.lt_def.mpr b.isLt)
  have hgec := avoids132_val_ge_of_lt_max hω
    (i := ⟨c.val, Nat.lt_trans c.isLt hk⟩) (Fin.lt_def.mpr c.isLt)
  rw [Fin.lt_def, avoids132Left_val, avoids132Left_val] at hac hcb
  exact (avoidsPattern_perm132_iff ω).mp hω
    ⟨a.val, Nat.lt_trans a.isLt hk⟩ ⟨b.val, Nat.lt_trans b.isLt hk⟩
    ⟨c.val, Nat.lt_trans c.isLt hk⟩ hab hbc
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- The right factor `avoids132Right ω hω` of a `132`-avoiding permutation avoids `132`. -/
theorem avoidsPattern_avoids132Right {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (avoids132Right ω hω).AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff]
  intro a b c hab hbc ⟨hac, hcb⟩
  rw [Fin.lt_def, avoids132Right_val, avoids132Right_val] at hac hcb
  exact (avoidsPattern_perm132_iff ω).mp hω
    ⟨(ω.symm (Fin.last n)).val + 1 + a.val, by omega⟩
    ⟨(ω.symm (Fin.last n)).val + 1 + b.val, by omega⟩
    ⟨(ω.symm (Fin.last n)).val + 1 + c.val, by omega⟩
    (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _))
    (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hbc _))
    ⟨Fin.lt_def.mpr hac, Fin.lt_def.mpr hcb⟩

/-- Recombine a peak position `k : Fin (n + 1)` with permutations `u : Perm (Fin k.1)` and
`v : Perm (Fin (n - k.1))` into a permutation of `Fin (n + 1)` sending `i < k ↦ (n - k) + u i`,
`k ↦ n`, and `k + 1 + s ↦ v s`. -/
def avoids132Join {n : ℕ} (k : Fin (n + 1)) (u : Perm (Fin k.val))
    (v : Perm (Fin (n - k.val))) : Perm (Fin (n + 1)) where
  toFun i :=
    if hlt : i.val < k.val then
      ⟨n - k.val + (u ⟨i.val, hlt⟩).val, by omega⟩
    else if heq : i.val = k.val then
      Fin.last n
    else
      ⟨(v ⟨i.val - (k.val + 1), by omega⟩).val, by omega⟩
  invFun y :=
    if hlt : y.val < n - k.val then
      ⟨k.val + 1 + (v.symm ⟨y.val, hlt⟩).val, by omega⟩
    else if heq : y.val = n then
      k
    else
      ⟨(u.symm ⟨y.val - (n - k.val), by omega⟩).val, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases hlt : i.val < k.val
    · simp only [hlt, ↓reduceDIte]
      have h1 : ¬ n - k.val + (u ⟨i.val, hlt⟩).val < n - k.val := by omega
      have h2 : n - k.val + (u ⟨i.val, hlt⟩).val ≠ n := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hsub : (⟨n - k.val + (u ⟨i.val, hlt⟩).val - (n - k.val), by omega⟩ : Fin k.val) =
          u ⟨i.val, hlt⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, Equiv.symm_apply_apply]
    · by_cases heq : i.val = k.val
      · have h0 : ¬ n < n - k.val := by omega
        simp only [heq, lt_irrefl, Fin.val_last, h0, ↓reduceDIte]
      · simp only [hlt, heq, ↓reduceDIte]
        have hv : (v ⟨i.val - (k.val + 1), by omega⟩).val < n - k.val :=
          (v ⟨i.val - (k.val + 1), by omega⟩).isLt
        simp only [hv, ↓reduceDIte]
        have hsub : (⟨(v ⟨i.val - (k.val + 1), by omega⟩).val, hv⟩ : Fin (n - k.val)) =
            v ⟨i.val - (k.val + 1), by omega⟩ := Fin.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
        dsimp; omega
  right_inv y := by
    apply Fin.ext
    by_cases hlt : y.val < n - k.val
    · simp only [hlt, ↓reduceDIte]
      have h1 : ¬ k.val + 1 + (v.symm ⟨y.val, hlt⟩).val < k.val := by omega
      have h2 : k.val + 1 + (v.symm ⟨y.val, hlt⟩).val ≠ k.val := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hsub : (⟨k.val + 1 + (v.symm ⟨y.val, hlt⟩).val - (k.val + 1), by omega⟩ :
          Fin (n - k.val)) = v.symm ⟨y.val, hlt⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, Equiv.apply_symm_apply]
    · by_cases heq : y.val = n
      · have h0 : ¬ n < n - k.val := by omega
        simp only [heq, h0, lt_irrefl, Fin.val_last, ↓reduceDIte]
      · simp only [hlt, heq, ↓reduceDIte]
        have hu : (u.symm ⟨y.val - (n - k.val), by omega⟩).val < k.val :=
          (u.symm ⟨y.val - (n - k.val), by omega⟩).isLt
        simp only [hu, ↓reduceDIte]
        have hsub : (⟨(u.symm ⟨y.val - (n - k.val), by omega⟩).val, hu⟩ : Fin k.val) =
            u.symm ⟨y.val - (n - k.val), by omega⟩ := Fin.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
        dsimp; omega

theorem avoids132Join_apply_lt {n : ℕ} (k : Fin (n + 1)) (u : Perm (Fin k.val))
    (v : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : i.val < k.val) :
    (avoids132Join k u v i).val = n - k.val + (u ⟨i.val, hi⟩).val := by
  dsimp [avoids132Join]
  simp only [hi, ↓reduceDIte]

@[simp, grind =] theorem avoids132Join_apply_self {n : ℕ} (k : Fin (n + 1)) (u : Perm (Fin k.val))
    (v : Perm (Fin (n - k.val))) :
    avoids132Join k u v k = Fin.last n := by
  dsimp [avoids132Join]
  simp only [lt_irrefl, ↓reduceDIte]

@[simp, grind =] theorem avoids132Join_symm_last {n : ℕ} (k : Fin (n + 1)) (u : Perm (Fin k.val))
    (v : Perm (Fin (n - k.val))) :
    (avoids132Join k u v).symm (Fin.last n) = k :=
  (Equiv.symm_apply_eq (avoids132Join k u v)).mpr (avoids132Join_apply_self k u v).symm

theorem avoids132Join_apply_gt {n : ℕ} (k : Fin (n + 1)) (u : Perm (Fin k.val))
    (v : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : k.val < i.val) :
    (avoids132Join k u v i).val = (v ⟨i.val - (k.val + 1), by omega⟩).val := by
  have h1 : ¬ i.val < k.val := by omega
  have h2 : i.val ≠ k.val := by omega
  dsimp [avoids132Join]
  simp only [h1, h2, ↓reduceDIte]

/-- If `u` and `v` both avoid `132`, then `avoids132Join k u v` avoids `132`. -/
theorem avoidsPattern_avoids132Join {n : ℕ} (k : Fin (n + 1))
    {u : Perm (Fin k.val)} {v : Perm (Fin (n - k.val))}
    (hu : u.AvoidsPattern PatternPerm.perm132)
    (hv : v.AvoidsPattern PatternPerm.perm132) :
    (avoids132Join k u v).AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff]
  intro i j m hij hjm ⟨him, hmj⟩
  rw [Fin.lt_def] at hij hjm him hmj
  by_cases hm_lt : m.val < k.val
  · have hi_lt : i.val < k.val := by omega
    have hj_lt : j.val < k.val := by omega
    rw [avoids132Join_apply_lt k u v hi_lt, avoids132Join_apply_lt k u v hm_lt] at him
    rw [avoids132Join_apply_lt k u v hm_lt, avoids132Join_apply_lt k u v hj_lt] at hmj
    exact (avoidsPattern_perm132_iff u).mp hu ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ ⟨m.val, hm_lt⟩
      hij hjm ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · by_cases hm_eq : m.val = k.val
    · have hm' : m = k := Fin.ext hm_eq
      rw [hm', avoids132Join_apply_self] at hmj
      have := (avoids132Join k u v j).isLt
      simp [Fin.last] at hmj; omega
    · have hm_gt : k.val < m.val := by omega
      rw [avoids132Join_apply_gt k u v hm_gt] at him hmj
      by_cases hi_lt : i.val < k.val
      · rw [avoids132Join_apply_lt k u v hi_lt] at him
        have := (v ⟨m.val - (k.val + 1), by omega⟩).isLt
        omega
      · by_cases hi_eq : i.val = k.val
        · have hi' : i = k := Fin.ext hi_eq
          rw [hi', avoids132Join_apply_self] at him
          have := (v ⟨m.val - (k.val + 1), by omega⟩).isLt
          simp [Fin.last] at him; omega
        · have hi_gt : k.val < i.val := by omega
          have hj_gt : k.val < j.val := by omega
          rw [avoids132Join_apply_gt k u v hi_gt] at him
          rw [avoids132Join_apply_gt k u v hj_gt] at hmj
          exact (avoidsPattern_perm132_iff v).mp hv
            ⟨i.val - (k.val + 1), by omega⟩ ⟨j.val - (k.val + 1), by omega⟩
            ⟨m.val - (k.val + 1), by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
            ⟨Fin.lt_def.mpr him, Fin.lt_def.mpr hmj⟩

private lemma avoids132_sigma_eq {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
    {u₁ : {u : Perm (Fin k₁.1) // u.AvoidsPattern PatternPerm.perm132}}
    {v₁ : {v : Perm (Fin (n - k₁.1)) // v.AvoidsPattern PatternPerm.perm132}}
    {u₂ : {u : Perm (Fin k₂.1) // u.AvoidsPattern PatternPerm.perm132}}
    {v₂ : {v : Perm (Fin (n - k₂.1)) // v.AvoidsPattern PatternPerm.perm132}}
    (hu : ∀ r : Fin k₂.1, (u₁.1 (r.cast (congrArg Fin.val hk.symm))).val = (u₂.1 r).val)
    (hv : ∀ s : Fin (n - k₂.1),
      (v₁.1 (s.cast (congrArg (fun j : Fin (n + 1) ↦ n - j.1) hk.symm))).val = (v₂.1 s).val) :
    (⟨k₁, u₁, v₁⟩ : Σ k : Fin (n + 1),
      {u : Perm (Fin k.1) // u.AvoidsPattern PatternPerm.perm132} ×
        {v : Perm (Fin (n - k.1)) // v.AvoidsPattern PatternPerm.perm132}) =
    ⟨k₂, u₂, v₂⟩ := by
  subst hk
  congr 1
  exact Prod.ext (Subtype.ext (Equiv.ext fun r ↦ Fin.ext (hu r)))
    (Subtype.ext (Equiv.ext fun s ↦ Fin.ext (hv s)))

/-- **Catalan decomposition of `132`-avoiding permutations**: splitting a `132`-avoiding
permutation of `Fin (n + 1)` at the unique position `k = ω.symm (Fin.last n)` of its maximum
value gives an explicit bijection with triples `(k, u, v)` of `132`-avoiding permutations of
`Fin k.1` and `Fin (n - k.1)`. -/
def avoids132SuccEquiv (n : ℕ) :
    {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm132} ≃
      Σ k : Fin (n + 1),
        {u : Perm (Fin k.1) // u.AvoidsPattern PatternPerm.perm132} ×
          {v : Perm (Fin (n - k.1)) // v.AvoidsPattern PatternPerm.perm132} where
  toFun x :=
    ⟨x.1.symm (Fin.last n),
      ⟨avoids132Left x.1 x.2, avoidsPattern_avoids132Left x.1 x.2⟩,
      ⟨avoids132Right x.1 x.2, avoidsPattern_avoids132Right x.1 x.2⟩⟩
  invFun p :=
    ⟨avoids132Join p.1 p.2.1.1 p.2.2.1, avoidsPattern_avoids132Join p.1 p.2.1.2 p.2.2.2⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    let k := x.1.symm (Fin.last n)
    by_cases hlt : i.val < k.val
    · rw [avoids132Join_apply_lt k _ _ hlt, avoids132Left_val]
      have hge := avoids132_val_ge_of_lt_max x.2 (i := i) (Fin.lt_def.mpr hlt)
      dsimp; omega
    · by_cases heq : i.val = k.val
      · have hi : i = k := Fin.ext heq
        rw [hi, avoids132Join_apply_self, x.1.apply_symm_apply]
      · have hgt : k.val < i.val := by omega
        rw [avoids132Join_apply_gt k _ _ hgt, avoids132Right_val]
        congr 2; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨k, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have hk_eq : (avoids132Join k u v).symm (Fin.last n) = k := avoids132Join_symm_last k u v
    have hk_val : ((avoids132Join k u v).symm (Fin.last n)).val = k.val := congrArg Fin.val hk_eq
    refine avoids132_sigma_eq hk_eq (fun r ↦ ?_) (fun s ↦ ?_)
    · rw [avoids132Left_val, avoids132Join_apply_lt k u v r.isLt]
      have hsub : n - ((avoids132Join k u v).symm (Fin.last n)).val = n - k.val := by
        rw [hk_val]
      rw [hsub]
      dsimp; omega
    · rw [avoids132Right_val]
      have hgt : k.val < ((avoids132Join k u v).symm (Fin.last n)).val + 1 + s.val := by omega
      rw [avoids132Join_apply_gt k u v hgt]
      congr 2; apply Fin.ext; dsimp; omega

/-- Forward evaluation of `avoids132SuccEquiv`. -/
theorem avoids132SuccEquiv_apply (n : ℕ)
    (x : {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm132}) :
    avoids132SuccEquiv n x =
      ⟨x.1.symm (Fin.last n),
        ⟨avoids132Left x.1 x.2, avoidsPattern_avoids132Left x.1 x.2⟩,
        ⟨avoids132Right x.1 x.2, avoidsPattern_avoids132Right x.1 x.2⟩⟩ := (rfl)

@[simp, grind =] theorem avoids132SuccEquiv_apply_fst (n : ℕ)
    (x : {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm132}) :
    (avoids132SuccEquiv n x).1 = x.1.symm (Fin.last n) := (rfl)

@[simp, grind =] theorem avoids132SuccEquiv_symm_apply (n : ℕ)
    (p : Σ k : Fin (n + 1),
      {u : Perm (Fin k.1) // u.AvoidsPattern PatternPerm.perm132} ×
        {v : Perm (Fin (n - k.1)) // v.AvoidsPattern PatternPerm.perm132}) :
    ((avoids132SuccEquiv n).symm p).1 = avoids132Join p.1 p.2.1.1 p.2.2.1 := (rfl)

/-- **Catalan enumeration of `132`-avoiding permutations**: for every `n : ℕ`, the number of
`132`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm132_eq (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132).card =
      catalan n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [catalan_zero, ← Fintype.card_subtype]
      let _ : Unique {ω : Perm (Fin 0) // ω.AvoidsPattern PatternPerm.perm132} :=
        { default := ⟨1, avoidsPattern_zero 1 PatternPerm.perm132⟩
          uniq := fun ⟨ω, _⟩ ↦ Subtype.ext (Subsingleton.elim ω 1) }
      exact Fintype.card_unique
    | succ n =>
      rw [catalan_succ, ← Fintype.card_subtype, Fintype.card_congr (avoids132SuccEquiv n),
        Fintype.card_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype,
        ih k.val k.isLt, ih (n - k.val) (Nat.lt_succ_of_le (Nat.sub_le n k.val))]

end Avoids132Decomposition

/-! ### Catalan enumeration of all six length-3 pattern-avoiding classes -/

section LengthThreeCatalan

/-- Equivalence between `Equiv.Perm.AvoidsPattern PatternPerm.perm123` and `Equiv.Perm.Avoids123`.
-/
private theorem avoidsPattern_perm123_iff_avoids123 {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm123 ↔ ω.Avoids123 := by
  rw [avoidsPattern_iff, containsPattern_perm123_iff, avoids123_def]

/-- **Catalan enumeration of `231`-avoiding permutations**: for every `n : ℕ`, the number of
`231`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm231 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm231).card =
      catalan n := by
  rw [← PatternPerm.reverse_perm132, card_avoidsPattern_reverse, card_avoidsPattern_perm132_eq]

/-- **Catalan enumeration of `312`-avoiding permutations**: for every `n : ℕ`, the number of
`312`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm312 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm312).card =
      catalan n := by
  rw [← PatternPerm.complement_perm132, card_avoidsPattern_complement,
    card_avoidsPattern_perm132_eq]

/-- **Catalan enumeration of `213`-avoiding permutations**: for every `n : ℕ`, the number of
`213`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm213 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm213).card =
      catalan n := by
  rw [← PatternPerm.revComplement_perm132, card_avoidsPattern_revComplement,
    card_avoidsPattern_perm132_eq]

/-- **Catalan enumeration of `123`-avoiding permutations**: for every `n : ℕ`, the number of
`123`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm123 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123).card =
      catalan n := by
  have hfilter :
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm123) =
        (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.Avoids123) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsPattern_perm123_iff_avoids123]
  rw [hfilter]
  exact card_avoids123_eq_catalan n

/-- **Catalan enumeration of `321`-avoiding permutations**: for every `n : ℕ`, the number of
`321`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsPattern_perm321 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm321).card =
      catalan n := by
  rw [← PatternPerm.reverse_perm123, card_avoidsPattern_reverse, card_avoidsPattern_perm123]

/-- **Knuth–Simion–Schmidt Catalan enumeration for length-3 patterns**: for every length-3 pattern
`π` (`π.size = 3`) and every `n : ℕ`, the number of `π`-avoiding permutations of `Fin n` equals
`catalan n`. -/
theorem card_avoidsPattern_of_size_eq_three {π : PatternPerm} (hπ : π.size = 3) (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern π).card = catalan n := by
  rcases PatternPerm.eq_of_size_eq_three hπ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_avoidsPattern_perm123 n
  · exact card_avoidsPattern_perm132_eq n
  · exact card_avoidsPattern_perm213 n
  · exact card_avoidsPattern_perm231 n
  · exact card_avoidsPattern_perm312 n
  · exact card_avoidsPattern_perm321 n

end LengthThreeCatalan

end Equiv.Perm

namespace PatternPerm

/-- **Universal length-3 Wilf-equivalence**: any two length-3 patterns are Wilf-equivalent. -/
theorem isWilfEquivalent_of_size_eq_three {σ τ : PatternPerm}
    (hσ : σ.size = 3) (hτ : τ.size = 3) : IsWilfEquivalent σ τ := fun n ↦ by
  rw [Equiv.Perm.card_avoidsPattern_of_size_eq_three hσ n,
    Equiv.Perm.card_avoidsPattern_of_size_eq_three hτ n]

end PatternPerm

/-! ### Concrete small-`n` witnesses -/

section CatalanPatternWitnesses

/-- Concrete `n = 3` and `n = 4` counts of `132`- and `123`-avoiding permutations matching
`catalan 3 = 5` and `catalan 4 = 14`. -/
theorem Equiv.Perm.catalan_pattern_counts_three_four :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin 3) ↦ ω.AvoidsPattern PatternPerm.perm132).card = 5 ∧
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 4) ↦ ω.AvoidsPattern PatternPerm.perm132).card =
        14 ∧
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 3) ↦ ω.AvoidsPattern PatternPerm.perm123).card =
        5 ∧
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 4) ↦ ω.AvoidsPattern PatternPerm.perm123).card =
        14 := by
  have hc4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.card_avoidsPattern_perm132_eq, catalan_three]
  · rw [Equiv.Perm.card_avoidsPattern_perm132_eq, hc4]
  · rw [Equiv.Perm.card_avoidsPattern_perm123, catalan_three]
  · rw [Equiv.Perm.card_avoidsPattern_perm123, hc4]

/-- Concrete decomposition witness: for `231` (`PatternPerm.perm231.perm : Perm (Fin 3)`), which
avoids `132`, the maximum value `2` lies at position `1`, yielding `avoids132SuccEquiv 2` first
component `1 : Fin 3`. -/
theorem Equiv.Perm.avoids132SuccEquiv_witness_fin3 :
    ∃ h : (PatternPerm.perm231.perm : Equiv.Perm (Fin 3)).AvoidsPattern PatternPerm.perm132,
      (Equiv.Perm.avoids132SuccEquiv 2 ⟨PatternPerm.perm231.perm, h⟩).1 = 1 :=
  ⟨by decide, by rw [Equiv.Perm.avoids132SuccEquiv_apply_fst]; decide⟩

end CatalanPatternWitnesses
