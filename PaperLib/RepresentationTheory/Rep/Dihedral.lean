module

public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.RepresentationTheory.Continuous.CharacterFaithfulness
public import Mathlib.GroupTheory.Abelianization.Finite
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import PaperLib.GroupTheory.PGroup.MaximalClass

/-!
# Even Dihedral Groups: Conjugacy Classification and One-Dimensional Representations

This module develops the conjugacy classification and one-dimensional complex unitary representation
theory of even-degree dihedral groups `DihedralGroup (2 * m)` (`0 < m`), building on the parity
homomorphism, derived subgroup, and Klein-four abelianization from
`PaperLib.GroupTheory.SpecificGroups.Dihedral`:

1. **Abelianization cardinality and explicit conjugacy classification**:
   `DihedralGroup.card_abelianization_even` (`|D_{2m}^{ab}| = 4`), explicit conjugacy
   characterizations `DihedralGroup.isConj_r_iff` and `DihedralGroup.isConj_sr_iff_even`, exact
   class carriers (`1`, `r m`, `r i`, `sr 0`, `sr 1`), the explicit classification equivalence
   `DihedralGroup.conjClassesEvenEquiv : ConjClasses (DihedralGroup (2 * m)) ≃ Fin (m + 1) ⊕ Fin 2`,
   and the class count formula `card_conjClasses_even_eq_div`.
2. **The four one-dimensional unitary representations and exhaustion**:
   the four `Circle`-valued characters `DihedralGroup.oneDimTrivHom`,
   `DihedralGroup.oneDimRotHom`, `DihedralGroup.oneDimEven₀Hom`, and
   `DihedralGroup.oneDimEven₁Hom` with exact kernels, their continuous unitary realizations
   `oneDimTriv`, `oneDimRot`, `oneDimEven₀`, `oneDimEven₁` on `EuclideanSpace ℂ (Fin 1)` (via
   `oneDimRepOfCircle` and `oneDimFamily`), pairwise inequivalence, and exhaustion of all
   one-dimensional complex representations (`existsUnique_nonempty_equiv_oneDimFamily`).

## Main declarations

* `DihedralGroup.card_abelianization_even`, `DihedralGroup.isConj_r_iff`,
  `DihedralGroup.carrier_conjClasses_mk_r`, `DihedralGroup.carrier_conjClasses_mk_one`,
  `DihedralGroup.carrier_conjClasses_mk_r_half`, `DihedralGroup.isConj_sr_iff_even`,
  `DihedralGroup.carrier_conjClasses_mk_sr_zero`,
  `DihedralGroup.carrier_conjClasses_mk_sr_one`, `DihedralGroup.conjClassesEvenEquiv`,
  `DihedralGroup.card_conjClasses_even_eq_div`:
  abelianization cardinality and explicit conjugacy classification of `DihedralGroup (2 * m)`.
* `DihedralGroup.oneDimTrivHom`, `DihedralGroup.oneDimRotHom`, `DihedralGroup.oneDimEven₀Hom`,
  `DihedralGroup.oneDimEven₁Hom`, `DihedralGroup.oneDimRepOfCircle`, `DihedralGroup.oneDimTriv`,
  `DihedralGroup.oneDimRot`, `DihedralGroup.oneDimEven₀`, `DihedralGroup.oneDimEven₁`,
  `DihedralGroup.oneDimFamily`, `DihedralGroup.pairwise_isEmpty_equiv_oneDimFamily`,
  `DihedralGroup.existsUnique_nonempty_equiv_oneDimFamily`:
  the four 1D unitary irreps of `DihedralGroup (2 * m)`, pairwise inequivalence, and exhaustion.
-/

@[expose] public section

open scoped Matrix

namespace DihedralGroup

/-! ### 1. Abelianization Cardinality and Conjugacy Classification -/

section ConjugacyClasses

private lemma zmod_two_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_cast_two_sub {m : ℕ} (i j : ZMod (2 * m)) :
    (ZMod.cast (j - i) : ZMod 2) = (ZMod.cast i : ZMod 2) + (ZMod.cast j : ZMod 2) := by
  rw [ZMod.cast_sub (dvd_mul_right 2 m), sub_eq_add_neg,
    (by decide : ∀ x : ZMod 2, -x = x), add_comm]

private lemma cast_zmod_two_eq_zero_iff_even {m : ℕ} (i : ZMod (2 * m)) :
    (ZMod.cast i : ZMod 2) = 0 ↔ ∃ k : ℤ, i = (2 * k : ZMod (2 * m)) := by
  have hcast : (ZMod.cast i : ZMod 2) = ((ZMod.cast i : ℤ) : ZMod 2) :=
    (congrFun (ZMod.intCast_comp_cast (ZMod 2)) i).symm
  constructor
  · intro hi
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [← ZMod.intCast_zmod_cast i, hk]; push_cast; rfl⟩
  · rintro ⟨k, rfl⟩
    have h2k : ((2 * k : ℤ) : ZMod (2 * m)) = 2 * (k : ZMod (2 * m)) := by push_cast; rfl
    rw [← h2k, ZMod.cast_intCast (dvd_mul_right 2 m), Int.cast_mul,
      show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

private lemma exists_two_mul_iff_cast_two_eq_zero {m : ℕ} (i : ZMod (2 * m)) :
    (∃ k : ZMod (2 * m), i = 2 * k) ↔ (ZMod.cast i : ZMod 2) = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [ZMod.cast_mul (dvd_mul_right 2 m), show (ZMod.cast (2 : ZMod (2 * m)) : ZMod 2) = 0 by
      rw [show (2 : ZMod (2 * m)) = ((2 : ℕ) : ZMod (2 * m)) from rfl,
        ZMod.cast_natCast (dvd_mul_right 2 m)]
      decide, zero_mul]
  · intro hi
    obtain ⟨k, hk⟩ := (cast_zmod_two_eq_zero_iff_even i).mp hi
    exact ⟨k, hk⟩

/-- The abelianization of `DihedralGroup (2 * m)` has cardinality `4`. -/
theorem card_abelianization_even (m : ℕ) :
    Nat.card (Group.Abelianization (DihedralGroup (2 * m))) = 4 := by
  rw [Nat.card_congr (abelianizationEvenMulEquiv (even_two_mul m)).toEquiv, Nat.card_prod]
  simp

/-- In `DihedralGroup n`, `g` is conjugate to `r i` iff `g = r i ∨ g = r (-i)`. -/
theorem isConj_r_iff {n : ℕ} (i : ZMod n) (g : DihedralGroup n) :
    IsConj (r i) g ↔ g = r i ∨ g = r (-i) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c | c, rfl⟩
    · exact Or.inl (by rw [r_mul_r, inv_r, r_mul_r]; exact congrArg r (by ring))
    · exact Or.inr (by rw [sr_mul_r, inv_sr, sr_mul_sr]; exact congrArg r (by ring))
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, by rw [sr_mul_r, zero_add, inv_sr, sr_mul_sr, zero_sub]⟩

/-- The conjugacy class of `r i` has carrier `{r i, r (-i)}`. -/
theorem carrier_conjClasses_mk_r {n : ℕ} (i : ZMod n) :
    (ConjClasses.mk (r i)).carrier = {r i, r (-i)} := by
  ext g
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
    isConj_r_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The conjugacy class of `1` has carrier `{1}`. -/
theorem carrier_conjClasses_mk_one (n : ℕ) :
    (ConjClasses.mk (1 : DihedralGroup n)).carrier = {1} := by
  rw [one_def, carrier_conjClasses_mk_r, neg_zero, Set.pair_eq_singleton]

/-- `r m` in `DihedralGroup (2 * m)` forms a singleton conjugacy class `{r m}`. -/
theorem carrier_conjClasses_mk_r_half (m : ℕ) :
    (ConjClasses.mk (r (m : ZMod (2 * m)))).carrier = {r (m : ZMod (2 * m))} := by
  have hneg : -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  rw [carrier_conjClasses_mk_r, hneg, Set.pair_eq_singleton]

/-- For `0 < m`, `g` is conjugate to `sr i` iff `g = sr k` with `k ≡ i [MOD 2]`. -/
theorem isConj_sr_iff_even {m : ℕ} (hm : 0 < m) (i : ZMod (2 * m)) (g : DihedralGroup (2 * m)) :
    IsConj (sr i) g ↔
      ∃ k : ZMod (2 * m), g = sr k ∧ (ZMod.cast k : ZMod 2) = ZMod.cast i := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [isConj_iff]
  have hdouble (c : ZMod (2 * m)) : (ZMod.cast c : ZMod 2) + ZMod.cast c = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  constructor
  · rintro ⟨c | c, rfl⟩
    · exact ⟨i - (c + c), by rw [r_mul_sr, inv_r, sr_mul_r]; exact congrArg sr (by ring),
        by rw [zmod_cast_two_sub, ZMod.cast_add (dvd_mul_right 2 m), hdouble, zero_add]⟩
    · exact ⟨c + c - i, by rw [sr_mul_sr, inv_sr, r_mul_sr]; exact congrArg sr (by ring),
        by rw [zmod_cast_two_sub, ZMod.cast_add (dvd_mul_right 2 m), hdouble, add_zero]⟩
  · rintro ⟨k, rfl, hk⟩
    have hdiff : (ZMod.cast (i - k) : ZMod 2) = 0 := by
      rw [ZMod.cast_sub (dvd_mul_right 2 m), hk, sub_self]
    obtain ⟨j, hj⟩ := (cast_zmod_two_eq_zero_iff_even (i - k)).mp hdiff
    exact ⟨r (j : ZMod (2 * m)), by rw [r_mul_sr, inv_r, sr_mul_r]; congr 1; linear_combination hj⟩

/-- For `0 < m`, the conjugacy class of `sr 0` consists of all `sr (2 * k)`. -/
theorem carrier_conjClasses_mk_sr_zero {m : ℕ} (hm : 0 < m) :
    (ConjClasses.mk (sr (0 : ZMod (2 * m)))).carrier =
      {g : DihedralGroup (2 * m) | ∃ k : ZMod (2 * m), g = sr (2 * k)} := by
  ext g
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
    isConj_sr_iff_even hm, ZMod.cast_zero, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, h, hi⟩ ↦ let ⟨k, hk⟩ := (exists_two_mul_iff_cast_two_eq_zero i).mpr hi
      ⟨k, h.trans (congrArg sr hk)⟩,
    fun ⟨k, h⟩ ↦ ⟨2 * k, h, (exists_two_mul_iff_cast_two_eq_zero _).mp ⟨k, rfl⟩⟩⟩

/-- For `0 < m`, the conjugacy class of `sr 1` consists of all `sr (2 * k + 1)`. -/
theorem carrier_conjClasses_mk_sr_one {m : ℕ} (hm : 0 < m) :
    (ConjClasses.mk (sr (1 : ZMod (2 * m)))).carrier =
      {g : DihedralGroup (2 * m) | ∃ k : ZMod (2 * m), g = sr (2 * k + 1)} := by
  ext g
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
    isConj_sr_iff_even hm, ZMod.cast_one (dvd_mul_right 2 m), Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl, hi⟩
    have hdiff : (ZMod.cast (i - 1) : ZMod 2) = 0 := by
      rw [ZMod.cast_sub (dvd_mul_right 2 m), hi, ZMod.cast_one (dvd_mul_right 2 m), sub_self]
    obtain ⟨k, hk⟩ := (exists_two_mul_iff_cast_two_eq_zero (i - 1)).mpr hdiff
    exact ⟨k, congrArg sr (by linear_combination hk)⟩
  · rintro ⟨k, rfl⟩
    refine ⟨2 * k + 1, rfl, ?_⟩
    rw [ZMod.cast_add (dvd_mul_right 2 m),
      (exists_two_mul_iff_cast_two_eq_zero (2 * k)).mp ⟨k, rfl⟩, zero_add,
      ZMod.cast_one (dvd_mul_right 2 m)]

private lemma neg_val_even {m : ℕ} (hm : 0 < m) {i : ZMod (2 * m)} (hi : i ≠ 0) :
    (-i).val = 2 * m - i.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hlt := ZMod.val_lt i
  have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi ((ZMod.val_eq_zero i).mp h)
  rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]

private lemma min_neg_val_even {m : ℕ} (hm : 0 < m) (i : ZMod (2 * m)) :
    min (-i).val (2 * m - (-i).val) = min i.val (2 * m - i.val) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  by_cases hi : i = 0
  · subst hi
    simp
  · rw [neg_val_even hm hi, Nat.sub_sub_self (ZMod.val_lt i).le, min_comm]

/-- Explicit classification equivalence between `ConjClasses (DihedralGroup (2 * m))` (`0 < m`)
and `Fin (m + 1) ⊕ Fin 2`. -/
def conjClassesEvenEquiv {m : ℕ} (hm : 0 < m) :
    ConjClasses (DihedralGroup (2 * m)) ≃ Fin (m + 1) ⊕ Fin 2 where
  toFun := Quotient.lift
    (fun
      | .r i => Sum.inl ⟨min i.val (2 * m - i.val), by
          have : NeZero (2 * m) := ⟨by omega⟩
          have := ZMod.val_lt i
          omega⟩
      | .sr i => Sum.inr ⟨(ZMod.cast i : ZMod 2).val, ZMod.val_lt _⟩)
    (fun a b hab ↦ by
      rcases a with i | i <;> rcases b with j | j
      · rcases (isConj_r_iff i (r j)).mp hab with h | h
        · rw [r.inj h]
        · rw [r.inj h]
          exact congrArg Sum.inl (Fin.ext (min_neg_val_even hm i).symm)
      · have h := (isConj_r_iff i (sr j)).mp hab
        simp at h
      · obtain ⟨_, hk, _⟩ := (isConj_sr_iff_even hm i (r j)).mp hab
        simp at hk
      · obtain ⟨_, hk, hkj⟩ := (isConj_sr_iff_even hm i (sr j)).mp hab
        rw [sr.inj hk.symm] at hkj
        exact congrArg Sum.inr (Fin.ext (by simp [hkj])))
  invFun
    | .inl k => ConjClasses.mk (r (k.val : ZMod (2 * m)))
    | .inr j => ConjClasses.mk (sr (j.val : ZMod (2 * m)))
  left_inv x := by
    have : NeZero (2 * m) := ⟨by omega⟩
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    rcases g with i | i
    · change ConjClasses.mk (r ((min i.val (2 * m - i.val) : ℕ) : ZMod (2 * m))) =
        ConjClasses.mk (r i)
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_r_iff]
      by_cases hle : i.val ≤ 2 * m - i.val
      · exact Or.inl (congrArg r (by rw [min_eq_left hle, ZMod.natCast_zmod_val]))
      · have hi0 : i ≠ 0 := by rintro rfl; simp at hle
        exact Or.inr (congrArg r (by
          rw [min_eq_right (le_of_not_ge hle), ← neg_val_even hm hi0,
            ZMod.natCast_zmod_val, neg_neg]))
    · change ConjClasses.mk (sr ((ZMod.cast i : ZMod 2).val : ZMod (2 * m))) = ConjClasses.mk (sr i)
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_sr_iff_even hm]
      exact ⟨i, rfl, by rw [ZMod.cast_natCast (dvd_mul_right 2 m), ZMod.natCast_zmod_val]⟩
  right_inv := by
    have : NeZero (2 * m) := ⟨by omega⟩
    rintro (k | j)
    · change Sum.inl ⟨min (k.val : ZMod (2 * m)).val
        (2 * m - (k.val : ZMod (2 * m)).val), _⟩ = Sum.inl k
      have hk : (k.val : ZMod (2 * m)).val = k.val := ZMod.val_natCast_of_lt (by omega)
      refine congrArg Sum.inl (Fin.ext ?_)
      dsimp only
      rw [hk]
      exact min_eq_left (by omega)
    · change Sum.inr ⟨(ZMod.cast (j.val : ZMod (2 * m)) : ZMod 2).val, _⟩ = Sum.inr j
      refine congrArg Sum.inr (Fin.ext ?_)
      dsimp only
      rw [ZMod.cast_natCast (dvd_mul_right 2 m), ZMod.val_natCast_of_lt j.isLt]

/-- Inverse evaluation of `conjClassesEvenEquiv` on rotation classes. -/
@[simp, grind =] theorem conjClassesEvenEquiv_symm_inl {m : ℕ} (hm : 0 < m) (k : Fin (m + 1)) :
    (conjClassesEvenEquiv hm).symm (Sum.inl k) = ConjClasses.mk (r (k.val : ZMod (2 * m))) := rfl

/-- Inverse evaluation of `conjClassesEvenEquiv` on reflection classes. -/
@[simp, grind =] theorem conjClassesEvenEquiv_symm_inr {m : ℕ} (hm : 0 < m) (j : Fin 2) :
    (conjClassesEvenEquiv hm).symm (Sum.inr j) = ConjClasses.mk (sr (j.val : ZMod (2 * m))) := rfl

/-- For `0 < m`, `Nat.card (ConjClasses (DihedralGroup (2 * m))) = (2 * m + 6) / 2`. -/
theorem card_conjClasses_even_eq_div {m : ℕ} (hm : 0 < m) :
    Nat.card (ConjClasses (DihedralGroup (2 * m))) = (2 * m + 6) / 2 := by
  rw [card_conjClasses_even hm.ne']
  omega

end ConjugacyClasses

/-! ### 2. The Four One-Dimensional Unitary Representations -/

section OneDimensional


/-- Trivial `Circle`-valued character `1` on `DihedralGroup (2 * m)`. -/
noncomputable def oneDimTrivHom (m : ℕ) : DihedralGroup (2 * m) →* Circle := 1

/-- Reflection-parity `Circle`-valued character on `DihedralGroup (2 * m)`. -/
noncomputable def oneDimRotHom (m : ℕ) : DihedralGroup (2 * m) →* Circle :=
  (TauCeti.cyclicTwoSign Circle).comp (TauCeti.dihedralReflectionParity (2 * m))

/-- First mixed-parity `Circle`-valued character (`1` on `r (2k), sr (2k)`). -/
noncomputable def oneDimEven₀Hom (m : ℕ) : DihedralGroup (2 * m) →* Circle :=
  (TauCeti.cyclicTwoSign Circle).comp
    ((MonoidHom.fst _ _).comp (evenParityHom (even_two_mul m)))

/-- Second mixed-parity `Circle`-valued character (`1` on `r (2k), sr (2k+1)`). -/
noncomputable def oneDimEven₁Hom (m : ℕ) : DihedralGroup (2 * m) →* Circle :=
  oneDimRotHom m * oneDimEven₀Hom m

/-- Evaluation of `oneDimTrivHom` at any group element is `1`. -/
@[simp, grind =] theorem oneDimTrivHom_apply (m : ℕ) (g : DihedralGroup (2 * m)) :
    oneDimTrivHom m g = 1 := rfl

/-- Evaluation of `oneDimRotHom` on rotations is `1`. -/
@[simp, grind =] theorem oneDimRotHom_r (m : ℕ) (i : ZMod (2 * m)) :
    oneDimRotHom m (r i) = 1 := by simp [oneDimRotHom]

/-- Evaluation of `oneDimRotHom` on reflections is `-1`. -/
@[simp, grind =] theorem oneDimRotHom_sr (m : ℕ) (i : ZMod (2 * m)) :
    oneDimRotHom m (sr i) = -1 := by simp [oneDimRotHom]

/-- Evaluation of `oneDimEven₀Hom` on rotations depends on the mod-2 parity of `i`. -/
@[simp, grind =] theorem oneDimEven₀Hom_r (m : ℕ) (i : ZMod (2 * m)) :
    oneDimEven₀Hom m (r i) = (-1 : Circle) ^ (ZMod.cast i : ZMod 2).val := by
  simp [oneDimEven₀Hom, TauCeti.cyclicTwoSign_apply]

/-- Evaluation of `oneDimEven₀Hom` on reflections depends on the mod-2 parity of `i`. -/
@[simp, grind =] theorem oneDimEven₀Hom_sr (m : ℕ) (i : ZMod (2 * m)) :
    oneDimEven₀Hom m (sr i) = (-1 : Circle) ^ (ZMod.cast i : ZMod 2).val := by
  simp [oneDimEven₀Hom, TauCeti.cyclicTwoSign_apply]

/-- Evaluation of `oneDimEven₁Hom` on rotations depends on the mod-2 parity of `i`. -/
@[simp, grind =] theorem oneDimEven₁Hom_r (m : ℕ) (i : ZMod (2 * m)) :
    oneDimEven₁Hom m (r i) = (-1 : Circle) ^ (ZMod.cast i : ZMod 2).val := by
  simp [oneDimEven₁Hom]

/-- Evaluation of `oneDimEven₁Hom` on reflections is minus the mod-2 parity character. -/
@[simp, grind =] theorem oneDimEven₁Hom_sr (m : ℕ) (i : ZMod (2 * m)) :
    oneDimEven₁Hom m (sr i) = -((-1 : Circle) ^ (ZMod.cast i : ZMod 2).val) := by
  simp [oneDimEven₁Hom]

private lemma cast_two_two_mul (m : ℕ) (k : ZMod (2 * m)) : (ZMod.cast (2 * k) : ZMod 2) = 0 :=
  (exists_two_mul_iff_cast_two_eq_zero (2 * k)).mp ⟨k, rfl⟩

private lemma cast_two_two_mul_add_one (m : ℕ) (k : ZMod (2 * m)) :
    (ZMod.cast (2 * k + 1) : ZMod 2) = 1 := by
  rw [ZMod.cast_add (dvd_mul_right 2 m), cast_two_two_mul, zero_add,
    ZMod.cast_one (dvd_mul_right 2 m)]

/-- Explicit values of `oneDimEven₀Hom` on even and odd rotations and reflections. -/
theorem oneDimEven₀Hom_even_odd (m : ℕ) (k : ZMod (2 * m)) :
    oneDimEven₀Hom m (r (2 * k)) = 1 ∧ oneDimEven₀Hom m (r (2 * k + 1)) = -1 ∧
      oneDimEven₀Hom m (sr (2 * k)) = 1 ∧ oneDimEven₀Hom m (sr (2 * k + 1)) = -1 := by
  rw [oneDimEven₀Hom_r, oneDimEven₀Hom_r, oneDimEven₀Hom_sr, oneDimEven₀Hom_sr,
    cast_two_two_mul, cast_two_two_mul_add_one]
  simp [show (1 : ZMod 2).val = 1 from rfl]

/-- Explicit values of `oneDimEven₁Hom` on even and odd rotations and reflections. -/
theorem oneDimEven₁Hom_even_odd (m : ℕ) (k : ZMod (2 * m)) :
    oneDimEven₁Hom m (r (2 * k)) = 1 ∧ oneDimEven₁Hom m (r (2 * k + 1)) = -1 ∧
      oneDimEven₁Hom m (sr (2 * k)) = -1 ∧ oneDimEven₁Hom m (sr (2 * k + 1)) = 1 := by
  rw [oneDimEven₁Hom_r, oneDimEven₁Hom_r, oneDimEven₁Hom_sr, oneDimEven₁Hom_sr,
    cast_two_two_mul, cast_two_two_mul_add_one]
  simp [show (1 : ZMod 2).val = 1 from rfl]

/-- Kernel of `oneDimTrivHom` is `⊤`. -/
@[simp] theorem ker_oneDimTrivHom (m : ℕ) : (oneDimTrivHom m).ker = ⊤ := by
  ext g
  simp [MonoidHom.mem_ker]

/-- Kernel of `oneDimRotHom` is `TauCeti.dihedralRotations (2 * m)`. -/
@[simp] theorem ker_oneDimRotHom (m : ℕ) :
    (oneDimRotHom m).ker = TauCeti.dihedralRotations (2 * m) := by
  ext g
  rw [MonoidHom.mem_ker, TauCeti.mem_dihedralRotations_iff]
  rcases g with i | i
  · simp [oneDimRotHom_r]
  · refine iff_of_false (by rw [oneDimRotHom_sr]; exact Circle.neg_ne_self 1) ?_
    rintro ⟨j, hj⟩
    simp at hj

private lemma neg_one_pow_zmod_two_eq_one_iff (z : ZMod 2) : (-1 : Circle) ^ z.val = 1 ↔ z = 0 := by
  rcases zmod_two_eq z with rfl | rfl
  · simp
  · exact iff_of_false
      (by rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]; exact Circle.neg_ne_self 1)
      (by decide)

private lemma neg_one_pow_zmod_two_eq_neg_one_iff (z : ZMod 2) :
    -((-1 : Circle) ^ z.val) = 1 ↔ z = 1 := by
  rcases zmod_two_eq z with rfl | rfl
  · exact iff_of_false (by rw [ZMod.val_zero, pow_zero]; exact Circle.neg_ne_self 1) (by decide)
  · simp [show (1 : ZMod 2).val = 1 from rfl]

private lemma ker_oneDimEven_aux {m : ℕ} (a : ZMod (2 * m)) (φ : DihedralGroup (2 * m) →* Circle)
    (hr : ∀ i, φ (r i) = (-1 : Circle) ^ (ZMod.cast i : ZMod 2).val)
    (hsr : ∀ i, (φ (sr i) = 1 ↔ (ZMod.cast i : ZMod 2) = ZMod.cast a)) :
    φ.ker = Subgroup.closure {r 2, sr a} := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hr2 : r 2 ∈ Subgroup.closure ({r 2, sr a} : Set (DihedralGroup (2 * m))) :=
      Subgroup.subset_closure (by simp)
    have hsra : sr a ∈ Subgroup.closure ({r 2, sr a} : Set (DihedralGroup (2 * m))) :=
      Subgroup.subset_closure (by simp)
    rcases g with i | i
    · rw [hr, neg_one_pow_zmod_two_eq_one_iff] at hg
      obtain ⟨k, hk⟩ := (cast_zmod_two_eq_zero_iff_even i).mp hg
      rw [hk, show r (2 * (k : ZMod (2 * m))) = (r 2 : DihedralGroup (2 * m)) ^ k by
        rw [r_zpow, mul_comm]]
      exact zpow_mem hr2 k
    · have hdiff : (ZMod.cast (i - a) : ZMod 2) = 0 := by
        rw [ZMod.cast_sub (dvd_mul_right 2 m), (hsr i).mp hg, sub_self]
      obtain ⟨k, hk⟩ := (cast_zmod_two_eq_zero_iff_even (i - a)).mp hdiff
      rw [show sr i = (sr a : DihedralGroup (2 * m)) * (r 2) ^ k by
        rw [r_zpow, sr_mul_r]; congr 1; linear_combination hk]
      exact mul_mem hsra (zpow_mem hr2 k)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · change φ (r 2) = 1
      rw [hr, ← mul_one (2 : ZMod (2 * m)), cast_two_two_mul]
      simp
    · exact MonoidHom.mem_ker.mpr ((hsr a).mpr rfl)

/-- Kernel of `oneDimEven₀Hom` is `Subgroup.closure {r 2, sr 0}`. -/
theorem ker_oneDimEven₀Hom (m : ℕ) : (oneDimEven₀Hom m).ker = Subgroup.closure {r 2, sr 0} :=
  ker_oneDimEven_aux 0 (oneDimEven₀Hom m) (oneDimEven₀Hom_r m) fun i ↦ by
    rw [oneDimEven₀Hom_sr, neg_one_pow_zmod_two_eq_one_iff, ZMod.cast_zero]

/-- Kernel of `oneDimEven₁Hom` is `Subgroup.closure {r 2, sr 1}`. -/
theorem ker_oneDimEven₁Hom (m : ℕ) : (oneDimEven₁Hom m).ker = Subgroup.closure {r 2, sr 1} :=
  ker_oneDimEven_aux 1 (oneDimEven₁Hom m) (oneDimEven₁Hom_r m) fun i ↦ by
    rw [oneDimEven₁Hom_sr, neg_one_pow_zmod_two_eq_neg_one_iff, ZMod.cast_one (dvd_mul_right 2 m)]

/-- Unitary `1`-dimensional continuous representation on `EuclideanSpace ℂ (Fin 1)` attached to
`χ : DihedralGroup n →* Circle`. -/
noncomputable def oneDimRepOfCircle {n : ℕ} (χ : DihedralGroup n →* Circle) :
    ContRepresentation ℂ (DihedralGroup n) (EuclideanSpace ℂ (Fin 1)) :=
  let _ : TopologicalSpace (DihedralGroup n) := ⊥
  let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
  let circleToUnitary : Circle →* Matrix.unitaryGroup (Fin 1) ℂ :=
    { toFun := fun z ↦ ⟨Matrix.diagonal (fun _ ↦ (z : ℂ)), by
        rw [Matrix.mem_unitaryGroup_iff]
        ext a b
        fin_cases a
        fin_cases b
        simp [Matrix.mul_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj]⟩
      map_one' := Subtype.ext (by ext a b; simp)
      map_mul' := fun z w ↦ Subtype.ext (by ext a b; simp) }
  ContRepresentation.ofUnitaryMatrixHom
    ⟨circleToUnitary.comp χ, continuous_of_discreteTopology⟩

/-- Action of `oneDimRepOfCircle χ g` on `v` is scalar multiplication by `χ g`. -/
@[simp, grind =]
theorem oneDimRepOfCircle_apply {n : ℕ} (χ : DihedralGroup n →* Circle) (g : DihedralGroup n)
    (v : EuclideanSpace ℂ (Fin 1)) : oneDimRepOfCircle χ g v = (χ g : ℂ) • v := by
  let _ : TopologicalSpace (DihedralGroup n) := ⊥
  let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
  ext i
  dsimp only [oneDimRepOfCircle]
  rw [ContRepresentation.ofLp_ofUnitaryMatrixHom_apply]
  change (Matrix.diagonal (fun _ ↦ (χ g : ℂ)) *ᵥ WithLp.ofLp v) i = _
  simp [Matrix.mulVec_diagonal]

/-- Every representation `oneDimRepOfCircle χ` is unitary. -/
theorem isUnitary_oneDimRepOfCircle {n : ℕ} (χ : DihedralGroup n →* Circle) :
    (oneDimRepOfCircle χ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    rw [oneDimRepOfCircle_apply, norm_smul, Circle.norm_coe, one_mul]

/-- Every representation `oneDimRepOfCircle χ` is continuous for discrete `DihedralGroup n`. -/
theorem continuous_oneDimRepOfCircle {n : ℕ} (χ : DihedralGroup n →* Circle)
    [TopologicalSpace (DihedralGroup n)] [DiscreteTopology (DihedralGroup n)] :
    Continuous (oneDimRepOfCircle χ) := continuous_of_discreteTopology

/-- Every representation `oneDimRepOfCircle χ` is irreducible. -/
theorem isIrreducible_oneDimRepOfCircle {n : ℕ} (χ : DihedralGroup n →* Circle) :
    (oneDimRepOfCircle χ).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin

/-- Equivalence between `(oneDimRepOfCircle χ).toRepresentation` and `ofLinearCharacter`. -/
noncomputable def equivOfLinearCharacterOneDimRepOfCircle {n : ℕ} (χ : DihedralGroup n →* Circle) :
    (oneDimRepOfCircle χ).toRepresentation.Equiv
      (Representation.ofLinearCharacter (Circle.toUnits.comp χ)) :=
  Representation.Equiv.mk
    { toFun := fun v ↦ v 0
      invFun := fun c ↦ WithLp.toLp 2 (fun _ ↦ c)
      left_inv := fun v ↦ by ext i; rw [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun g ↦ LinearMap.ext fun v ↦ by
      change (oneDimRepOfCircle χ g v) 0 =
        Representation.ofLinearCharacter (Circle.toUnits.comp χ) g (v 0)
      rw [oneDimRepOfCircle_apply, PiLp.smul_apply, smul_eq_mul,
        Representation.ofLinearCharacter_apply]
      rfl

/-- Character of `oneDimRepOfCircle χ` equals `(χ g : ℂ)`. -/
@[simp, grind =] theorem character_oneDimRepOfCircle {n : ℕ} (χ : DihedralGroup n →* Circle)
    (g : DihedralGroup n) : (oneDimRepOfCircle χ).toRepresentation.character g = (χ g : ℂ) := by
  rw [congrFun (Representation.char_iso (equivOfLinearCharacterOneDimRepOfCircle χ)) g,
    Representation.char_ofLinearCharacter]
  rfl

/-- Trivial 1D unitary representation of `DihedralGroup (2 * m)`. -/
noncomputable def oneDimTriv (m : ℕ) :
    ContRepresentation ℂ (DihedralGroup (2 * m)) (EuclideanSpace ℂ (Fin 1)) :=
  oneDimRepOfCircle (oneDimTrivHom m)

/-- Reflection-parity 1D unitary representation of `DihedralGroup (2 * m)`. -/
noncomputable def oneDimRot (m : ℕ) :
    ContRepresentation ℂ (DihedralGroup (2 * m)) (EuclideanSpace ℂ (Fin 1)) :=
  oneDimRepOfCircle (oneDimRotHom m)

/-- First mixed-parity 1D unitary representation of `DihedralGroup (2 * m)`. -/
noncomputable def oneDimEven₀ (m : ℕ) :
    ContRepresentation ℂ (DihedralGroup (2 * m)) (EuclideanSpace ℂ (Fin 1)) :=
  oneDimRepOfCircle (oneDimEven₀Hom m)

/-- Second mixed-parity 1D unitary representation of `DihedralGroup (2 * m)`. -/
noncomputable def oneDimEven₁ (m : ℕ) :
    ContRepresentation ℂ (DihedralGroup (2 * m)) (EuclideanSpace ℂ (Fin 1)) :=
  oneDimRepOfCircle (oneDimEven₁Hom m)

/-- Definitional unfolding of `oneDimTriv`. -/
theorem oneDimTriv_def (m : ℕ) : oneDimTriv m = oneDimRepOfCircle (oneDimTrivHom m) := rfl

/-- Definitional unfolding of `oneDimRot`. -/
theorem oneDimRot_def (m : ℕ) : oneDimRot m = oneDimRepOfCircle (oneDimRotHom m) := rfl

/-- Definitional unfolding of `oneDimEven₀`. -/
theorem oneDimEven₀_def (m : ℕ) : oneDimEven₀ m = oneDimRepOfCircle (oneDimEven₀Hom m) := rfl

/-- Definitional unfolding of `oneDimEven₁`. -/
theorem oneDimEven₁_def (m : ℕ) : oneDimEven₁ m = oneDimRepOfCircle (oneDimEven₁Hom m) := rfl

/-- Trivial 1D unitary representation acts as the identity. -/
@[simp, grind =] theorem oneDimTriv_apply (m : ℕ) (g : DihedralGroup (2 * m))
    (v : EuclideanSpace ℂ (Fin 1)) : oneDimTriv m g v = v := by simp [oneDimTriv_def]

/-- Reflection-parity 1D representation scales by `oneDimRotHom m g`. -/
@[simp, grind =] theorem oneDimRot_apply (m : ℕ) (g : DihedralGroup (2 * m))
    (v : EuclideanSpace ℂ (Fin 1)) :
    oneDimRot m g v = (oneDimRotHom m g : ℂ) • v := oneDimRepOfCircle_apply _ g v

/-- First mixed-parity 1D representation scales by `oneDimEven₀Hom m g`. -/
@[simp, grind =] theorem oneDimEven₀_apply (m : ℕ) (g : DihedralGroup (2 * m))
    (v : EuclideanSpace ℂ (Fin 1)) :
    oneDimEven₀ m g v = (oneDimEven₀Hom m g : ℂ) • v := oneDimRepOfCircle_apply _ g v

/-- Second mixed-parity 1D representation scales by `oneDimEven₁Hom m g`. -/
@[simp, grind =] theorem oneDimEven₁_apply (m : ℕ) (g : DihedralGroup (2 * m))
    (v : EuclideanSpace ℂ (Fin 1)) :
    oneDimEven₁ m g v = (oneDimEven₁Hom m g : ℂ) • v := oneDimRepOfCircle_apply _ g v

/-- The indexed family of the four one-dimensional unitary representations of
`DihedralGroup (2 * m)`. -/
noncomputable def oneDimFamily (m : ℕ) :
    Fin 4 → ContRepresentation ℂ (DihedralGroup (2 * m)) (EuclideanSpace ℂ (Fin 1))
  | 0 => oneDimTriv m
  | 1 => oneDimRot m
  | 2 => oneDimEven₀ m
  | 3 => oneDimEven₁ m

private lemma oneDimFamily_hom_eq (m : ℕ) (i : Fin 4) :
    ∃ χ : DihedralGroup (2 * m) →* Circle, oneDimFamily m i = oneDimRepOfCircle χ := by
  fin_cases i
  exacts [⟨oneDimTrivHom m, rfl⟩, ⟨oneDimRotHom m, rfl⟩,
    ⟨oneDimEven₀Hom m, rfl⟩, ⟨oneDimEven₁Hom m, rfl⟩]

/-- Every member of `oneDimFamily m` is unitary. -/
theorem isUnitary_oneDimFamily (m : ℕ) (i : Fin 4) : (oneDimFamily m i).IsUnitary :=
  let ⟨χ, hχ⟩ := oneDimFamily_hom_eq m i
  hχ ▸ isUnitary_oneDimRepOfCircle χ

/-- Every member of `oneDimFamily m` is irreducible. -/
theorem isIrreducible_oneDimFamily (m : ℕ) (i : Fin 4) :
    (oneDimFamily m i).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin

private lemma char_pair_oneDimFamily (m : ℕ) (i : Fin 4) :
    ((oneDimFamily m i).toRepresentation.character (r 1),
      (oneDimFamily m i).toRepresentation.character (sr 0)) =
      match i with | 0 => (1, 1) | 1 => (1, -1) | 2 => (-1, 1) | 3 => (-1, -1) := by
  have hc1 : (ZMod.cast (1 : ZMod (2 * m)) : ZMod 2) = 1 := ZMod.cast_one (dvd_mul_right 2 m)
  have hc0 : (ZMod.cast (0 : ZMod (2 * m)) : ZMod 2) = 0 := ZMod.cast_zero
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  fin_cases i <;> simp [oneDimFamily, oneDimTriv_def, oneDimRot_def, oneDimEven₀_def,
    oneDimEven₁_def, hc1, hc0, hv1, hv0]

/-- The four one-dimensional representations of `DihedralGroup (2 * m)` are pairwise
inequivalent. -/
theorem pairwise_isEmpty_equiv_oneDimFamily (m : ℕ) :
    Pairwise fun i j : Fin 4 ↦
      IsEmpty ((oneDimFamily m i).toRepresentation.Equiv (oneDimFamily m j).toRepresentation) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  have hch := Representation.char_iso e
  have hpair :
      ((oneDimFamily m i).toRepresentation.character (r 1),
        (oneDimFamily m i).toRepresentation.character (sr 0)) =
      ((oneDimFamily m j).toRepresentation.character (r 1),
        (oneDimFamily m j).toRepresentation.character (sr 0)) := by
    rw [congrFun hch (r 1), congrFun hch (sr 0)]
  rw [char_pair_oneDimFamily, char_pair_oneDimFamily] at hpair
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (simp at hpair; norm_num at hpair)

private lemma exists_equiv_ofLinearCharacter_of_finrank_eq_one {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hdim : Module.finrank ℂ V = 1) :
    ∃ χ : G →* ℂˣ, Nonempty (ρ.Equiv (Representation.ofLinearCharacter χ)) := by
  have hirr : ρ.IsIrreducible := Representation.isIrreducible_of_finrank_eq_one ρ hdim
  have hnt : Nontrivial V := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspan : ℂ ∙ v = ⊤ := (finrank_eq_one_iff_of_ne_zero v hv).mp hdim
  have hcoeff : ∀ g : G, ∃ c : ℂ, ρ g v = c • v := fun g ↦
    let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)
    ⟨c, hc.symm⟩
  choose c hc using hcoeff
  have hmul (g h : G) : c (g * h) = c g * c h := smul_left_injective ℂ hv (by
    dsimp only
    rw [← hc, map_mul, mul_apply_eq_comp, hc h, map_smul, hc g, smul_smul, mul_comm])
  let χ : G →* ℂˣ := MonoidHom.toHomUnits
    { toFun := c, map_one' := smul_left_injective ℂ hv (by simp [← hc]), map_mul' := hmul }
  refine ⟨χ, (hirr.nonempty_equiv_ofLinearCharacter_iff χ).mpr fun g ↦ LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : w ∈ ℂ ∙ v)
  change ρ g (a • v) = (c g • (1 : Module.End ℂ V)) (a • v)
  simp only [map_smul, hc g, LinearMap.smul_apply, one_apply_eq_self, smul_smul]

private lemma linearChar_eq_oneDimHom {m : ℕ} (χ : DihedralGroup (2 * m) →* ℂˣ) :
    ∃ i : Fin 4, ∀ g : DihedralGroup (2 * m),
      (χ g : ℂ) = (oneDimFamily m i).toRepresentation.character g := by
  have hr2 : χ (r 2) = 1 := MonoidHom.mem_ker.mp
    ((commutator_eq_zpowers_r_two (2 * m) ▸ Group.Abelianization.commutator_le_ker χ)
      (Subgroup.mem_zpowers _))
  have hr1sq : (χ (r 1) : ℂ) * (χ (r 1) : ℂ) = 1 := by
    simpa [← Units.val_mul, ← map_mul, r_mul_r, one_add_one_eq_two] using congrArg Units.val hr2
  have hsr0sq : (χ (sr 0) : ℂ) * (χ (sr 0) : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, sr_mul_self, map_one, Units.val_one]
  have hgen (j : Fin 4) (hr1 : (χ (r 1) : ℂ) = (oneDimFamily m j).toRepresentation.character (r 1))
      (hsr0 : (χ (sr 0) : ℂ) = (oneDimFamily m j).toRepresentation.character (sr 0)) :
      ∀ g, (χ g : ℂ) = (oneDimFamily m j).toRepresentation.character g := by
    obtain ⟨ψ, hψ⟩ := oneDimFamily_hom_eq m j
    rw [hψ] at hr1 hsr0 ⊢
    rw [character_oneDimRepOfCircle] at hr1 hsr0
    intro g
    rw [character_oneDimRepOfCircle]
    rcases g with i | i
    · rw [show r i = (r 1 : DihedralGroup (2 * m)) ^ (ZMod.cast i : ℤ) by
        rw [r_one_zpow, ZMod.intCast_zmod_cast], map_zpow, map_zpow,
        Units.val_zpow_eq_zpow_val, Circle.coe_zpow, hr1]
    · rw [show sr i = (sr 0 : DihedralGroup (2 * m)) * (r 1) ^ (ZMod.cast i : ℤ) by
        rw [r_one_zpow, ZMod.intCast_zmod_cast, sr_mul_r, zero_add], map_mul, map_mul,
        Units.val_mul, Circle.coe_mul, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val,
        Circle.coe_zpow, hr1, hsr0]
  have hc1 : (ZMod.cast (1 : ZMod (2 * m)) : ZMod 2) = 1 := ZMod.cast_one (dvd_mul_right 2 m)
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases mul_self_eq_one_iff.mp hr1sq with hr1 | hr1 <;>
    rcases mul_self_eq_one_iff.mp hsr0sq with hsr0 | hsr0 <;>
    [exact ⟨0, hgen 0 (by simp [oneDimFamily, oneDimTriv_def, hr1])
      (by simp [oneDimFamily, oneDimTriv_def, hsr0])⟩;
     exact ⟨1, hgen 1 (by simp [oneDimFamily, oneDimRot_def, hr1])
      (by simp [oneDimFamily, oneDimRot_def, hsr0])⟩;
     exact ⟨2, hgen 2 (by simp [oneDimFamily, oneDimEven₀_def, hc1, hv1, hr1])
      (by simp [oneDimFamily, oneDimEven₀_def, hsr0])⟩;
     exact ⟨3, hgen 3 (by simp [oneDimFamily, oneDimEven₁_def, hc1, hv1, hr1])
      (by simp [oneDimFamily, oneDimEven₁_def, hsr0])⟩]

/-- Every one-dimensional complex representation of `DihedralGroup (2 * m)` is equivalent to a
unique member of `oneDimFamily m`. -/
theorem existsUnique_nonempty_equiv_oneDimFamily {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (DihedralGroup (2 * m)) V) (hdim : Module.finrank ℂ V = 1) :
    ∃! i : Fin 4, Nonempty (ρ.Equiv (oneDimFamily m i).toRepresentation) := by
  obtain ⟨χ, ⟨e⟩⟩ := exists_equiv_ofLinearCharacter_of_finrank_eq_one ρ hdim
  obtain ⟨i, hi⟩ := linearChar_eq_oneDimHom χ
  obtain ⟨ψ, hψ⟩ := oneDimFamily_hom_eq m i
  have hχψ : χ = Circle.toUnits.comp ψ := by
    ext g
    have hg := hi g
    rw [hψ, character_oneDimRepOfCircle] at hg
    exact hg
  have heq : Nonempty (ρ.Equiv (oneDimFamily m i).toRepresentation) := by
    rw [hψ]
    exact ⟨e.trans ((hχψ ▸ equivOfLinearCharacterOneDimRepOfCircle ψ).symm)⟩
  refine ⟨i, heq, fun j hj ↦ ?_⟩
  by_contra hji
  exact (pairwise_isEmpty_equiv_oneDimFamily m hji).elim' (hj.some.symm.trans heq.some)

end OneDimensional

end DihedralGroup
