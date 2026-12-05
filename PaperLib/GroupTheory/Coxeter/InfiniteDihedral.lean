module

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import PaperLib.GroupTheory.Coxeter.DihedralBruhat
public import PaperLib.GroupTheory.Coxeter.TitsCone

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Infinite Dihedral Coxeter Systems, Kazhdan--Lusztig Polynomials, and Alcove Reflections

Theory of `cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W` (type `I₂(∞) = Ã₁`): signed-length
bijection `cs.signedLengthEquiv : W ≃ ℤ`, opposite involution `cs.infiniteDihedralOpposite`, Bruhat
order and finite Bruhat intervals, Kazhdan--Lusztig polynomials and the inversion identity in
`ℤ[T;T⁻¹]`, and the affine alcove reflection action on `ℤ`.

## Main declarations

* `CoxeterSystem.infiniteDihedralWord`, `CoxeterSystem.ofSignedLength`,
  `CoxeterSystem.signedLength`, `CoxeterSystem.signedLengthEquiv`, `CoxeterSystem.signedLength_mul`,
  `CoxeterSystem.signedLength_inv`, `CoxeterSystem.infiniteDihedralOpposite`,
  `CoxeterSystem.length_infiniteDihedralOpposite_mul_inv`,
  `CoxeterSystem.existsUnique_ne_and_length_eq_infiniteDihedral`.
* `CoxeterSystem.infiniteDihedral_bruhatLE_iff`, `CoxeterSystem.infiniteDihedral_bruhatLT_iff`,
  `CoxeterSystem.infiniteDihedralBruhatInterval`,
  `CoxeterSystem.card_infiniteDihedralBruhatInterval_length`.
* `CoxeterSystem.infiniteDihedralKL`, `CoxeterSystem.infiniteDihedralInvKL`,
  `CoxeterSystem.sum_infiniteDihedralKL_mul_infiniteDihedralInvKL`,
  `CoxeterSystem.evalOne_infiniteDihedralKL`, `CoxeterSystem.evalOne_infiniteDihedralInvKL`,
  `CoxeterSystem.invert_infiniteDihedralInvKL`.
* `CoxeterSystem.alcoveWall`, `CoxeterSystem.reflectAlcoveWall`, `CoxeterSystem.alcovePermHom`,
  `CoxeterSystem.alcoveAct`, `CoxeterSystem.alcoveAct_eq`, `CoxeterSystem.exists_alcoveAct_eq_iff`,
  `CoxeterSystem.InFundamentalAlcove`, `CoxeterSystem.IsSingularAlcoveInt`,
  `CoxeterSystem.IsRegularAlcoveInt`, `CoxeterSystem.alcoveElement`,
  `CoxeterSystem.fundamentalAlcoveRep`,
  `CoxeterSystem.existsUnique_inFundamentalAlcove_alcoveAct_eq`.
* `CoxeterSystem.infiniteDihedral_witness`, `CoxeterSystem.alcoveInt_witness`.
-/

@[expose] public section

namespace CoxeterSystem

/-- Alternating word in `Fin 2` of length `|m|` starting with `0` for `m > 0` and `1` for `m < 0`.
-/
def infiniteDihedralWord (m : ℤ) : List (Fin 2) :=
  dihedralAltWord (if (0 ≤ m ↔ Even m.natAbs) then 1 else 0) m.natAbs

/-- Unfolding identity for `CoxeterSystem.infiniteDihedralWord`. -/
theorem infiniteDihedralWord_def (m : ℤ) :
    infiniteDihedralWord m =
      dihedralAltWord (if (0 ≤ m ↔ Even m.natAbs) then 1 else 0) m.natAbs := rfl

@[simp, grind =] theorem infiniteDihedralWord_zero : infiniteDihedralWord 0 = [] := by
  simp [infiniteDihedralWord]

@[simp, grind =] theorem infiniteDihedralWord_one : infiniteDihedralWord 1 = [0] := by
  simp [infiniteDihedralWord, alternatingWord]

@[simp, grind =] theorem infiniteDihedralWord_neg_one : infiniteDihedralWord (-1) = [1] := by
  simp [infiniteDihedralWord, alternatingWord]

@[simp, grind =] theorem length_infiniteDihedralWord (m : ℤ) :
    (infiniteDihedralWord m).length = m.natAbs := by simp [infiniteDihedralWord]

private lemma infiniteDihedralWord_succ_nat (n : ℕ) :
    infiniteDihedralWord ((n : ℤ) + 1) = (0 : Fin 2) :: infiniteDihedralWord (-(n : ℤ)) := by
  rcases n with _ | n
  · simp [infiniteDihedralWord, alternatingWord]
  · simp only [infiniteDihedralWord, show (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) + 1 by omega,
      show ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) by omega,
      show (((n + 1 : ℕ) : ℤ) + 1).natAbs = n + 2 by omega,
      show (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega, true_iff, false_iff]
    by_cases hn : Even (n + 1) <;> simp [hn, Nat.even_add_one, alternatingWord_succ']

private lemma infiniteDihedralWord_neg_succ_nat (n : ℕ) :
    infiniteDihedralWord (-((n : ℤ) + 1)) = (1 : Fin 2) :: infiniteDihedralWord (n : ℤ) := by
  simp only [infiniteDihedralWord, show ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) by omega,
    show (0 : ℤ) ≤ (n : ℤ) by omega, show (-((n : ℤ) + 1)).natAbs = n + 1 by omega,
    Int.natAbs_natCast, true_iff, false_iff]
  by_cases hn : Even n <;> simp [hn, Nat.even_add_one, alternatingWord_succ']

private lemma reverse_infiniteDihedralWord (m : ℤ) :
    (infiniteDihedralWord m).reverse = infiniteDihedralWord (if m % 2 = 0 then -m else m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hpar : Even m.natAbs ↔ m % 2 = 0 := by rw [Nat.even_iff]; omega
    by_cases hm : m % 2 = 0
    · have he : Even m.natAbs := hpar.mpr hm
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · simp [infiniteDihedralWord, hm, he, Int.natAbs_neg, show ¬(0 : ℤ) ≤ m by omega,
          show m ≤ 0 by omega, TauCeti.reverse_alternatingWord]
      · simp [infiniteDihedralWord, hm, he, Int.natAbs_neg, show (0 : ℤ) ≤ m by omega,
          show ¬m ≤ 0 by omega, TauCeti.reverse_alternatingWord]
    · have ho : ¬ Even m.natAbs := fun h ↦ hm (hpar.mp h)
      by_cases h0 : 0 ≤ m <;>
        simp [infiniteDihedralWord, hm, ho, h0, TauCeti.reverse_alternatingWord]

private lemma sublist_dihedralAltWord_of_lt :
    ∀ {s r : ℕ} (a b : Fin 2), r < s → (dihedralAltWord a r).Sublist (dihedralAltWord b s) := by
  intro s; induction s with
  | zero => intro r _ _ h; exact absurd h (Nat.not_lt_zero r)
  | succ s ih =>
    intro r a b h; rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · let b' : Fin 2 := if b = 0 then 1 else 0
      have hb : dihedralAltWord b (s + 1) = dihedralAltWord b' s ++ [b] := by
        fin_cases b <;> simp [b', alternatingWord_succ, List.concat_eq_append]
      rw [hb]; by_cases hab : a = b
      · subst hab; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        have ha : dihedralAltWord a (r' + 1) = dihedralAltWord b' r' ++ [a] := by
          fin_cases a <;> simp [b', alternatingWord_succ, List.concat_eq_append]
        rw [ha]; exact (ih b' b' (Nat.lt_of_succ_lt_succ h)).append (List.Sublist.refl [a])
      · have hab' : a = b' := by fin_cases a <;> fin_cases b <;> simp_all [b']
        subst hab'; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | rfl
        · exact (ih b' b' hlt).trans (List.sublist_append_left _ _)
        · exact List.sublist_append_left _ _

section InfiniteDihedral

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W)

/-- In an infinite dihedral Coxeter system, `orderOf (cs.simple 0 * cs.simple 1) = 0`. -/
theorem orderOf_infiniteDihedral_simple_zero_mul_simple_one :
    orderOf (cs.simple 0 * cs.simple 1) = 0 := by
  rw [cs.orderOf_simple_mul_simple 0 1, CoxeterMatrix.infiniteDihedral_zero_one]

/-- Every alternating word `dihedralAltWord b r` is reduced in an infinite dihedral system. -/
theorem isReduced_infiniteDihedral_dihedralAltWord (b : Fin 2) (r : ℕ) :
    cs.IsReduced (dihedralAltWord b r) := by
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl <;> [rw [dihedralAltWord_zero]; rw [dihedralAltWord_one]] <;>
    exact cs.isReduced_alternatingWord (.inr (by simp [CoxeterMatrix.infiniteDihedral_apply]))

/-- The Coxeter length of `cs.wordProd (dihedralAltWord b r)` is `r`. -/
@[simp, grind =] theorem length_wordProd_infiniteDihedral_dihedralAltWord (b : Fin 2) (r : ℕ) :
    cs.length (cs.wordProd (dihedralAltWord b r)) = r := by
  rw [(cs.isReduced_infiniteDihedral_dihedralAltWord b r).eq, length_dihedralAltWord]

/-- The two alternating words of length `r` spell the same element iff `r = 0`. -/
theorem wordProd_infiniteDihedral_dihedralAltWord_eq_iff (r : ℕ) :
    cs.wordProd (dihedralAltWord 0 r) = cs.wordProd (dihedralAltWord 1 r) ↔ r = 0 := by
  simp only [dihedralAltWord_zero, dihedralAltWord_one]
  rw [cs.wordProd_alternatingWord_eq_comm_iff (1 : Fin 2) 0 r, ← orderOf_dvd_iff_pow_eq_one,
    cs.orderOf_simple_mul_simple (1 : Fin 2) 0]
  have hM : CoxeterMatrix.infiniteDihedral 1 0 = 0 := by simp [CoxeterMatrix.infiniteDihedral_apply]
  change CoxeterMatrix.infiniteDihedral 1 0 ∣ r ↔ r = 0; rw [hM, zero_dvd_iff]

/-- Every `infiniteDihedralWord m` is reduced in an infinite dihedral Coxeter system. -/
theorem isReduced_infiniteDihedralWord (m : ℤ) : cs.IsReduced (infiniteDihedralWord m) :=
  cs.isReduced_infiniteDihedral_dihedralAltWord _ _

/-- The element of `W` spelled by `infiniteDihedralWord m` (signed length `m : ℤ`). -/
def ofSignedLength (m : ℤ) : W := cs.wordProd (infiniteDihedralWord m)

/-- Unfolding identity for `CoxeterSystem.ofSignedLength`. -/
theorem ofSignedLength_def (m : ℤ) :
    cs.ofSignedLength m = cs.wordProd (infiniteDihedralWord m) := rfl

@[simp, grind =] theorem ofSignedLength_zero : cs.ofSignedLength 0 = 1 := by simp [ofSignedLength]

@[simp, grind =] theorem ofSignedLength_one : cs.ofSignedLength 1 = cs.simple 0 := by
  simp [ofSignedLength]

@[simp, grind =] theorem ofSignedLength_neg_one : cs.ofSignedLength (-1) = cs.simple 1 := by
  simp [ofSignedLength]

@[simp, grind =] theorem length_ofSignedLength (m : ℤ) :
    cs.length (cs.ofSignedLength m) = m.natAbs := by
  rw [ofSignedLength, (cs.isReduced_infiniteDihedralWord m).eq, length_infiniteDihedralWord]

@[simp, grind =] theorem simple_zero_mul_ofSignedLength (m : ℤ) :
    cs.simple 0 * cs.ofSignedLength m = cs.ofSignedLength (1 - m) := by
  rcases le_or_gt m 0 with hm | hm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    obtain rfl : m = -(n : ℤ) := by omega
    rw [show (1 : ℤ) - -(n : ℤ) = (n : ℤ) + 1 by omega, ofSignedLength, ofSignedLength,
      infiniteDihedralWord_succ_nat, cs.wordProd_cons]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 1 by omega)
    obtain rfl : m = (n : ℤ) + 1 := by omega
    rw [show (1 : ℤ) - ((n : ℤ) + 1) = -(n : ℤ) by omega, ofSignedLength, ofSignedLength,
      infiniteDihedralWord_succ_nat, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]

@[simp, grind =] theorem simple_one_mul_ofSignedLength (m : ℤ) :
    cs.simple 1 * cs.ofSignedLength m = cs.ofSignedLength (-1 - m) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (-1 : ℤ) - (n : ℤ) = -((n : ℤ) + 1) by omega, ofSignedLength, ofSignedLength,
      infiniteDihedralWord_neg_succ_nat, cs.wordProd_cons]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
    obtain rfl : m = -((n : ℤ) + 1) := by omega
    rw [show (-1 : ℤ) - -((n : ℤ) + 1) = (n : ℤ) by omega, ofSignedLength, ofSignedLength,
      infiniteDihedralWord_neg_succ_nat, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]

/-- Multiplication formula for `cs.ofSignedLength`. -/
theorem ofSignedLength_mul (m₁ m₂ : ℤ) :
    cs.ofSignedLength m₁ * cs.ofSignedLength m₂ =
      cs.ofSignedLength (if m₁ % 2 = 0 then m₁ + m₂ else m₁ - m₂) := by
  suffices H : ∀ n : ℕ, ∀ m₁ : ℤ, m₁.natAbs = n →
      cs.ofSignedLength m₁ * cs.ofSignedLength m₂ =
        cs.ofSignedLength (if m₁ % 2 = 0 then m₁ + m₂ else m₁ - m₂) from H m₁.natAbs m₁ rfl
  intro n; induction n with
  | zero => intro m₁ h0; obtain rfl : m₁ = 0 := Int.natAbs_eq_zero.mp h0; simp
  | succ n ih =>
    intro m₁ hn; rcases lt_or_gt_of_ne (show m₁ ≠ 0 by omega) with hlt | hgt
    · obtain rfl : m₁ = -((n : ℤ) + 1) := by omega
      rw [ofSignedLength, infiniteDihedralWord_neg_succ_nat, cs.wordProd_cons, mul_assoc,
        ← ofSignedLength_def, ih (n : ℤ) (Int.natAbs_natCast n), cs.simple_one_mul_ofSignedLength]
      congr 1; split_ifs <;> omega
    · obtain rfl : m₁ = (n : ℤ) + 1 := by omega
      rw [ofSignedLength, infiniteDihedralWord_succ_nat, cs.wordProd_cons, mul_assoc,
        ← ofSignedLength_def, ih (-(n : ℤ)) (by omega), cs.simple_zero_mul_ofSignedLength]
      congr 1; split_ifs <;> omega

/-- Inversion formula for `cs.ofSignedLength`. -/
theorem ofSignedLength_inv (m : ℤ) :
    (cs.ofSignedLength m)⁻¹ = cs.ofSignedLength (if m % 2 = 0 then -m else m) := by
  rw [ofSignedLength, ofSignedLength, ← cs.wordProd_reverse, reverse_infiniteDihedralWord]

/-- `cs.ofSignedLength : ℤ → W` is bijective. -/
theorem ofSignedLength_bijective : Function.Bijective cs.ofSignedLength := by
  refine ⟨fun m₁ m₂ h ↦ ?_, fun w ↦ cs.simple_induction_left
    (p := fun u ↦ ∃ m : ℤ, cs.ofSignedLength m = u) w ⟨0, cs.ofSignedLength_zero⟩
    fun _ i ⟨m, hm⟩ ↦ ?_⟩
  · have hlen : m₁.natAbs = m₂.natAbs := by
      simpa [cs.length_ofSignedLength] using congrArg cs.length h
    rcases eq_or_ne m₁.natAbs 0 with h0 | hne0
    · omega
    · by_cases hs : (0 ≤ m₁ ↔ 0 ≤ m₂)
      · omega
      · exfalso
        have hne : cs.wordProd (dihedralAltWord 0 m₁.natAbs) ≠
            cs.wordProd (dihedralAltWord 1 m₁.natAbs) := by
          rw [ne_eq, cs.wordProd_infiniteDihedral_dihedralAltWord_eq_iff]; exact hne0
        rw [ofSignedLength, ofSignedLength] at h; simp only [infiniteDihedralWord, ← hlen] at h
        by_cases hp : (0 ≤ m₁ ↔ Even m₁.natAbs)
        · have hq : ¬ (0 ≤ m₂ ↔ Even m₁.natAbs) := by tauto
          simp only [hp, hq, ↓reduceIte] at h; exact hne h.symm
        · have hq : (0 ≤ m₂ ↔ Even m₁.natAbs) := by tauto
          simp only [hp, hq, ↓reduceIte] at h; exact hne h
  · subst hm; fin_cases i
    · exact ⟨1 - m, (cs.simple_zero_mul_ofSignedLength m).symm⟩
    · exact ⟨-1 - m, (cs.simple_one_mul_ofSignedLength m).symm⟩

/-- Every element is spelled by one of the two alternating words of its Coxeter length. -/
theorem eq_wordProd_infiniteDihedral_dihedralAltWord (w : W) :
    w = cs.wordProd (dihedralAltWord 0 (cs.length w)) ∨
      w = cs.wordProd (dihedralAltWord 1 (cs.length w)) := by
  obtain ⟨m, rfl⟩ := cs.ofSignedLength_bijective.2 w
  rw [cs.length_ofSignedLength, ofSignedLength, infiniteDihedralWord]
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The canonical bijection `W ≃ ℤ` assigning signed length. -/
noncomputable def signedLengthEquiv : W ≃ ℤ :=
  (Equiv.ofBijective cs.ofSignedLength cs.ofSignedLength_bijective).symm

/-- The signed length `cs.signedLength w : ℤ` of `w : W`. -/
noncomputable def signedLength (w : W) : ℤ := cs.signedLengthEquiv w

/-- Unfolding identity for `CoxeterSystem.signedLength`. -/
theorem signedLength_def (w : W) : cs.signedLength w = cs.signedLengthEquiv w := rfl

@[simp, grind =] theorem signedLengthEquiv_apply (w : W) :
    cs.signedLengthEquiv w = cs.signedLength w := rfl

@[simp, grind =] theorem signedLengthEquiv_symm_apply (m : ℤ) :
    cs.signedLengthEquiv.symm m = cs.ofSignedLength m := rfl

@[simp, grind =] theorem ofSignedLength_signedLength (w : W) :
    cs.ofSignedLength (cs.signedLength w) = w := cs.signedLengthEquiv.symm_apply_apply w

@[simp, grind =] theorem signedLength_ofSignedLength (m : ℤ) :
    cs.signedLength (cs.ofSignedLength m) = m := cs.signedLengthEquiv.apply_symm_apply m

@[simp, grind =] theorem signedLength_eq_iff {u v : W} :
    cs.signedLength u = cs.signedLength v ↔ u = v := cs.signedLengthEquiv.injective.eq_iff

@[simp, grind =] theorem signedLength_one : cs.signedLength 1 = 0 := by
  rw [← cs.ofSignedLength_zero, cs.signedLength_ofSignedLength]

@[simp, grind =] theorem signedLength_eq_zero_iff {w : W} : cs.signedLength w = 0 ↔ w = 1 := by
  rw [← cs.signedLength_one, cs.signedLength_eq_iff]

@[simp, grind =] theorem signedLength_simple_zero : cs.signedLength (cs.simple 0) = 1 := by
  rw [← cs.ofSignedLength_one, cs.signedLength_ofSignedLength]

@[simp, grind =] theorem signedLength_simple_one : cs.signedLength (cs.simple 1) = -1 := by
  rw [← cs.ofSignedLength_neg_one, cs.signedLength_ofSignedLength]

@[simp, grind =] theorem natAbs_signedLength (w : W) :
    (cs.signedLength w).natAbs = cs.length w := by
  conv_rhs => rw [← cs.ofSignedLength_signedLength w]; exact cs.length_ofSignedLength _

/-- Signed length of a product in an infinite dihedral Coxeter group. -/
theorem signedLength_mul (w₁ w₂ : W) :
    cs.signedLength (w₁ * w₂) =
      if cs.signedLength w₁ % 2 = 0 then cs.signedLength w₁ + cs.signedLength w₂
      else cs.signedLength w₁ - cs.signedLength w₂ := by
  conv_lhs => rw [← cs.ofSignedLength_signedLength w₁, ← cs.ofSignedLength_signedLength w₂]
  rw [cs.ofSignedLength_mul, cs.signedLength_ofSignedLength]

/-- Signed length of an inverse in an infinite dihedral Coxeter group. -/
theorem signedLength_inv (w : W) :
    cs.signedLength w⁻¹ =
      if cs.signedLength w % 2 = 0 then -cs.signedLength w else cs.signedLength w := by
  conv_lhs => rw [← cs.ofSignedLength_signedLength w]
  rw [cs.ofSignedLength_inv, cs.signedLength_ofSignedLength]

@[simp, grind =] theorem signedLength_simple_zero_mul (w : W) :
    cs.signedLength (cs.simple 0 * w) = 1 - cs.signedLength w := by
  rw [cs.signedLength_mul, cs.signedLength_simple_zero]; simp

@[simp, grind =] theorem signedLength_simple_one_mul (w : W) :
    cs.signedLength (cs.simple 1 * w) = -1 - cs.signedLength w := by
  rw [cs.signedLength_mul, cs.signedLength_simple_one]; simp

/-- Every element of Coxeter length `r` is `cs.ofSignedLength r` or `cs.ofSignedLength (-r)`. -/
theorem eq_ofSignedLength_of_length_eq {w : W} {r : ℕ} (hr : cs.length w = r) :
    w = cs.ofSignedLength (r : ℤ) ∨ w = cs.ofSignedLength (-(r : ℤ)) := by
  have hnat : (cs.signedLength w).natAbs = r := by rw [cs.natAbs_signedLength, hr]
  rcases Int.natAbs_eq (cs.signedLength w) with h | h <;>
    [left; right] <;> rw [← cs.signedLength_eq_iff, cs.signedLength_ofSignedLength, h, hnat]

/-- The canonical opposite-element involution `W ≃ W` negating signed length (`s₀ ↔ s₁`). -/
noncomputable def infiniteDihedralOpposite : W ≃ W :=
  cs.signedLengthEquiv.trans ((Equiv.neg ℤ).trans cs.signedLengthEquiv.symm)

/-- Unfolding identity for `CoxeterSystem.infiniteDihedralOpposite`. -/
theorem infiniteDihedralOpposite_def (w : W) :
    cs.infiniteDihedralOpposite w = cs.ofSignedLength (-cs.signedLength w) := rfl

@[simp, grind =] theorem signedLength_infiniteDihedralOpposite (w : W) :
    cs.signedLength (cs.infiniteDihedralOpposite w) = -cs.signedLength w := by
  rw [infiniteDihedralOpposite_def, cs.signedLength_ofSignedLength]

@[simp, grind =] theorem infiniteDihedralOpposite_symm :
    cs.infiniteDihedralOpposite.symm = cs.infiniteDihedralOpposite := by
  ext w; rw [← cs.signedLength_eq_iff]; simp [infiniteDihedralOpposite]

@[simp, grind =] theorem infiniteDihedralOpposite_involutive (w : W) :
    cs.infiniteDihedralOpposite (cs.infiniteDihedralOpposite w) = w := by
  rw [← cs.signedLength_eq_iff]; simp

@[simp, grind =] theorem infiniteDihedralOpposite_one : cs.infiniteDihedralOpposite 1 = 1 := by
  rw [← cs.signedLength_eq_iff]; simp

@[simp, grind =] theorem infiniteDihedralOpposite_simple_zero :
    cs.infiniteDihedralOpposite (cs.simple 0) = cs.simple 1 := by
  rw [← cs.signedLength_eq_iff]; simp

@[simp, grind =] theorem infiniteDihedralOpposite_simple_one :
    cs.infiniteDihedralOpposite (cs.simple 1) = cs.simple 0 := by
  rw [← cs.signedLength_eq_iff]; simp

@[simp, grind =] theorem length_infiniteDihedralOpposite (w : W) :
    cs.length (cs.infiniteDihedralOpposite w) = cs.length w := by
  rw [← cs.natAbs_signedLength, cs.signedLength_infiniteDihedralOpposite, Int.natAbs_neg,
    cs.natAbs_signedLength]

@[simp, grind =] theorem signedLength_infiniteDihedralOpposite_mul_inv (w : W) :
    cs.signedLength (cs.infiniteDihedralOpposite w * w⁻¹) = -2 * cs.signedLength w := by
  rw [cs.signedLength_mul, cs.signedLength_infiniteDihedralOpposite, cs.signedLength_inv]
  split_ifs <;> omega

@[simp, grind =] theorem length_infiniteDihedralOpposite_mul_inv (w : W) :
    cs.length (cs.infiniteDihedralOpposite w * w⁻¹) = 2 * cs.length w := by
  rw [← cs.natAbs_signedLength, cs.signedLength_infiniteDihedralOpposite_mul_inv,
    ← cs.natAbs_signedLength]; omega

/-- For `w ≠ 1`, `cs.infiniteDihedralOpposite w` is the unique `w' ≠ w` of the same Coxeter
length, and satisfies `cs.length (w' * w⁻¹) = 2 * cs.length w`. -/
theorem existsUnique_ne_and_length_eq_infiniteDihedral {w : W} (hw : w ≠ 1) :
    ∃! w' : W, w' ≠ w ∧ cs.length w' = cs.length w ∧ cs.length (w' * w⁻¹) = 2 * cs.length w := by
  refine ⟨cs.infiniteDihedralOpposite w, ⟨fun h ↦ ?_, cs.length_infiniteDihedralOpposite w,
    cs.length_infiniteDihedralOpposite_mul_inv w⟩, fun w' ⟨hne, hlen, _⟩ ↦ ?_⟩
  · have h1 := congrArg cs.signedLength h; rw [cs.signedLength_infiniteDihedralOpposite] at h1
    exact hw (cs.signedLength_eq_zero_iff.mp (by omega))
  · rw [← cs.signedLength_eq_iff, cs.signedLength_infiniteDihedralOpposite]
    have hnat : (cs.signedLength w').natAbs = (cs.signedLength w).natAbs := by
      rw [cs.natAbs_signedLength, cs.natAbs_signedLength, hlen]
    have hne' : cs.signedLength w' ≠ cs.signedLength w := by rwa [ne_eq, cs.signedLength_eq_iff]
    omega

/-- Any strictly shorter element lies below any strictly longer element in Bruhat order. -/
theorem infiniteDihedral_bruhatLE_of_length_lt {u v : W} (h : cs.length u < cs.length v) :
    cs.BruhatLE u v := by
  rcases cs.eq_wordProd_infiniteDihedral_dihedralAltWord u with hu | hu <;>
    rcases cs.eq_wordProd_infiniteDihedral_dihedralAltWord v with hv | hv <;> rw [hu, hv] <;>
    exact cs.bruhatLE_wordProd_of_sublist (cs.isReduced_infiniteDihedral_dihedralAltWord _ _)
      (sublist_dihedralAltWord_of_lt _ _ h)

/-- **Bruhat order characterization**: `cs.BruhatLE u v ↔ u = v ∨ cs.length u < cs.length v`. -/
theorem infiniteDihedral_bruhatLE_iff (u v : W) :
    cs.BruhatLE u v ↔ u = v ∨ cs.length u < cs.length v := by
  classical
  exact ⟨fun h ↦ if huv : u = v then Or.inl huv else Or.inr (h.length_lt_of_ne huv),
    fun h ↦ h.elim (fun heq ↦ heq ▸ cs.bruhatLE_refl _) cs.infiniteDihedral_bruhatLE_of_length_lt⟩

/-- **Strict Bruhat order characterization**: `cs.BruhatLT u v ↔ cs.length u < cs.length v`. -/
theorem infiniteDihedral_bruhatLT_iff (u v : W) :
    cs.BruhatLT u v ↔ cs.length u < cs.length v := by
  rw [cs.bruhatLT_iff, cs.infiniteDihedral_bruhatLE_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
    fun hlt ↦ ⟨Or.inr hlt, fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt⟩⟩

/-- `s₀` and `s₁` are Bruhat-incomparable: `¬ cs.BruhatLE s₀ s₁`. -/
theorem not_bruhatLE_infiniteDihedral_simple_zero_simple_one :
    ¬ cs.BruhatLE (cs.simple 0) (cs.simple 1) := by
  rw [cs.infiniteDihedral_bruhatLE_iff, cs.length_simple, cs.length_simple]; push Not
  exact ⟨cs.simple_injective.ne (by decide), le_rfl⟩

/-- `s₀` and `s₁` are Bruhat-incomparable: `¬ cs.BruhatLE s₁ s₀`. -/
theorem not_bruhatLE_infiniteDihedral_simple_one_simple_zero :
    ¬ cs.BruhatLE (cs.simple 1) (cs.simple 0) := by
  rw [cs.infiniteDihedral_bruhatLE_iff, cs.length_simple, cs.length_simple]; push Not
  exact ⟨cs.simple_injective.ne (by decide), le_rfl⟩

/-- The finite Bruhat interval `[y, x]` as an explicit `Finset W`. -/
noncomputable def infiniteDihedralBruhatInterval (y x : W) : Finset W := by
  classical
  exact ((Finset.Icc (-(cs.length x : ℤ)) (cs.length x : ℤ)).image cs.ofSignedLength).filter
    (fun w ↦ cs.BruhatLE y w ∧ cs.BruhatLE w x)

@[simp, grind =] theorem mem_infiniteDihedralBruhatInterval {y x w : W} :
    w ∈ cs.infiniteDihedralBruhatInterval y x ↔ cs.BruhatLE y w ∧ cs.BruhatLE w x := by
  classical unfold infiniteDihedralBruhatInterval
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨_, hwx⟩; refine ⟨cs.signedLength w, ?_, cs.ofSignedLength_signedLength w⟩
  have hle : (cs.signedLength w).natAbs ≤ cs.length x := by
    rw [cs.natAbs_signedLength]; exact hwx.length_le
  omega

/-- Coercion of `cs.infiniteDihedralBruhatInterval y x` to `Set W` equals `cs.bruhatInterval y x`.
-/
theorem coe_infiniteDihedralBruhatInterval (y x : W) :
    (cs.infiniteDihedralBruhatInterval y x : Set W) = cs.bruhatInterval y x := by
  ext w; simp [cs.mem_infiniteDihedralBruhatInterval]

/-- The Bruhat interval `[y, x]` is empty when `¬ cs.BruhatLE y x`. -/
theorem infiniteDihedralBruhatInterval_eq_empty_of_not_bruhatLE {y x : W}
    (h : ¬ cs.BruhatLE y x) : cs.infiniteDihedralBruhatInterval y x = ∅ := by
  ext w; simp only [cs.mem_infiniteDihedralBruhatInterval, Finset.notMem_empty, iff_false]
  exact fun ⟨hyw, hwx⟩ ↦ h (hyw.trans hwx)

@[simp, grind =] theorem infiniteDihedralBruhatInterval_self (x : W) :
    cs.infiniteDihedralBruhatInterval x x = {x} := by
  ext w; simp only [cs.mem_infiniteDihedralBruhatInterval, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ h2.antisymm h1,
    by rintro rfl; exact ⟨cs.bruhatLE_refl _, cs.bruhatLE_refl _⟩⟩

/-- Exact length-level cardinality of `cs.infiniteDihedralBruhatInterval y x`: `1` at `d = ℓ(y)`
or `d = ℓ(x)`, `2` strictly between, and `0` otherwise. -/
theorem card_infiniteDihedralBruhatInterval_length (y x : W) (d : ℕ)
    [Decidable (cs.BruhatLE y x ∧ cs.length y ≤ d ∧ d ≤ cs.length x)] :
    ((cs.infiniteDihedralBruhatInterval y x).filter fun z : W ↦ cs.length z = d).card =
      if cs.BruhatLE y x ∧ cs.length y ≤ d ∧ d ≤ cs.length x then
        (if d = cs.length y ∨ d = cs.length x then 1 else 2)
      else 0 := by
  classical
  split_ifs with hcond hbd
  · rcases hcond with ⟨hyx, hyd, hdx⟩; rcases hbd with hdy | hdx_eq
    · suffices ((cs.infiniteDihedralBruhatInterval y x).filter fun z ↦ cs.length z = d) = {y} by
        rw [this, Finset.card_singleton]
      ext z; simp only [Finset.mem_filter, cs.mem_infiniteDihedralBruhatInterval,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨hyz, _⟩, hzd⟩ ↦ ((cs.infiniteDihedral_bruhatLE_iff y z).mp hyz).resolve_right
        (by omega) |>.symm, by rintro rfl; exact ⟨⟨cs.bruhatLE_refl _, hyx⟩, hdy.symm⟩⟩
    · suffices ((cs.infiniteDihedralBruhatInterval y x).filter fun z ↦ cs.length z = d) = {x} by
        rw [this, Finset.card_singleton]
      ext z; simp only [Finset.mem_filter, cs.mem_infiniteDihedralBruhatInterval,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hzx⟩, hzd⟩ ↦ ((cs.infiniteDihedral_bruhatLE_iff z x).mp hzx).resolve_right
        (by omega), by rintro rfl; exact ⟨⟨hyx, cs.bruhatLE_refl _⟩, hdx_eq.symm⟩⟩
  · rcases hcond with ⟨_, hyd, hdx⟩
    have hne : cs.ofSignedLength (d : ℤ) ≠ cs.ofSignedLength (-(d : ℤ)) :=
      cs.ofSignedLength_bijective.1.ne (by omega)
    suffices ((cs.infiniteDihedralBruhatInterval y x).filter fun z ↦ cs.length z = d) =
        {cs.ofSignedLength (d : ℤ), cs.ofSignedLength (-(d : ℤ))} by
      rw [this, Finset.card_pair hne]
    ext z; simp only [Finset.mem_filter, cs.mem_infiniteDihedralBruhatInterval, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, hzd⟩ ↦ cs.eq_ofSignedLength_of_length_eq hzd, ?_⟩
    rintro (rfl | rfl) <;> exact ⟨⟨cs.infiniteDihedral_bruhatLE_of_length_lt (by simp; omega),
      cs.infiniteDihedral_bruhatLE_of_length_lt (by simp; omega)⟩, by simp⟩
  · suffices ((cs.infiniteDihedralBruhatInterval y x).filter fun z ↦ cs.length z = d) = ∅ by
      rw [this, Finset.card_empty]
    ext z; simp only [Finset.mem_filter, cs.mem_infiniteDihedralBruhatInterval,
      Finset.notMem_empty, iff_false]
    exact fun ⟨⟨hyz, hzx⟩, hzd⟩ ↦ hcond ⟨hyz.trans hzx, hzd ▸ hyz.length_le, hzd ▸ hzx.length_le⟩

/-- Soergel-normalized Kazhdan--Lusztig polynomial `h_{y,x}(T) ∈ ℤ[T;T⁻¹]`. -/
noncomputable def infiniteDihedralKL (y x : W) : LaurentPolynomial ℤ := by
  classical
  exact if cs.BruhatLE y x then LaurentPolynomial.T ((cs.length x : ℤ) - (cs.length y : ℤ)) else 0

/-- Unfolding identity for `CoxeterSystem.infiniteDihedralKL`. -/
theorem infiniteDihedralKL_def (y x : W) [Decidable (cs.BruhatLE y x)] :
    cs.infiniteDihedralKL y x =
      if cs.BruhatLE y x then LaurentPolynomial.T ((cs.length x : ℤ) - (cs.length y : ℤ))
      else 0 := by unfold infiniteDihedralKL; split_ifs <;> rfl

/-- Soergel-normalized inverse Kazhdan--Lusztig polynomial `h^{x,y}(T) ∈ ℤ[T;T⁻¹]`. -/
noncomputable def infiniteDihedralInvKL (x y : W) : LaurentPolynomial ℤ := by
  classical
  exact if cs.BruhatLE y x then LaurentPolynomial.T ((cs.length x : ℤ) - (cs.length y : ℤ)) else 0

/-- Unfolding identity for `CoxeterSystem.infiniteDihedralInvKL`. -/
theorem infiniteDihedralInvKL_def (x y : W) [Decidable (cs.BruhatLE y x)] :
    cs.infiniteDihedralInvKL x y =
      if cs.BruhatLE y x then LaurentPolynomial.T ((cs.length x : ℤ) - (cs.length y : ℤ))
      else 0 := by unfold infiniteDihedralInvKL; split_ifs <;> rfl

@[simp, grind =] theorem infiniteDihedralInvKL_eq_infiniteDihedralKL (x y : W) :
    cs.infiniteDihedralInvKL x y = cs.infiniteDihedralKL y x := rfl

/-- Evaluation of `cs.infiniteDihedralKL y x` when `cs.BruhatLE y x`. -/
theorem infiniteDihedralKL_of_bruhatLE {y x : W} (h : cs.BruhatLE y x) :
    cs.infiniteDihedralKL y x = LaurentPolynomial.T ((cs.length x : ℤ) - (cs.length y : ℤ)) := by
  classical rw [cs.infiniteDihedralKL_def]; simp [h]

/-- Vanishing of `cs.infiniteDihedralKL y x` when `¬ cs.BruhatLE y x`. -/
theorem infiniteDihedralKL_of_not_bruhatLE {y x : W} (h : ¬ cs.BruhatLE y x) :
    cs.infiniteDihedralKL y x = 0 := by classical rw [cs.infiniteDihedralKL_def]; simp [h]

@[simp, grind =] theorem infiniteDihedralKL_self (x : W) : cs.infiniteDihedralKL x x = 1 := by
  rw [cs.infiniteDihedralKL_of_bruhatLE (cs.bruhatLE_refl x), sub_self, LaurentPolynomial.T_zero]

@[simp, grind =] theorem evalOne_infiniteDihedralKL (y x : W) [Decidable (cs.BruhatLE y x)] :
    (cs.infiniteDihedralKL y x).evalOne = if cs.BruhatLE y x then 1 else 0 := by
  rw [cs.infiniteDihedralKL_def]; split_ifs <;> simp

/-- Evaluation at `T = 1` of `cs.infiniteDihedralInvKL x y`. -/
theorem evalOne_infiniteDihedralInvKL (x y : W) [Decidable (cs.BruhatLE y x)] :
    (cs.infiniteDihedralInvKL x y).evalOne = if cs.BruhatLE y x then 1 else 0 :=
  cs.evalOne_infiniteDihedralKL y x

/-- Applying `LaurentPolynomial.invert` (`T ↦ T⁻¹`) to `cs.infiniteDihedralInvKL x y`. -/
theorem invert_infiniteDihedralInvKL (x y : W) [Decidable (cs.BruhatLE y x)] :
    LaurentPolynomial.invert (cs.infiniteDihedralInvKL x y) =
      if cs.BruhatLE y x then LaurentPolynomial.T ((cs.length y : ℤ) - (cs.length x : ℤ))
      else 0 := by
  rw [cs.infiniteDihedralInvKL_def]; split_ifs with h
  · rw [LaurentPolynomial.invert_T]; congr 1; omega
  · exact map_zero _

private lemma alternating_range_sum (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k = 1 - (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- **Kazhdan--Lusztig inversion identity**: summing over `[y, x]`, the alternating convolution of
`h_{y,z}` and `h^{x,z}` equals `δ_{y,x}`. -/
theorem sum_infiniteDihedralKL_mul_infiniteDihedralInvKL (y x : W) [Decidable (y = x)] :
    ∑ z ∈ cs.infiniteDihedralBruhatInterval y x,
        (-1 : ℤ) ^ (cs.length z - cs.length y) •
          (cs.infiniteDihedralKL y z * cs.infiniteDihedralInvKL x z) =
      if y = x then 1 else 0 := by
  classical
  by_cases hyx_eq : y = x
  · subst hyx_eq; simp
  · simp only [hyx_eq, ↓reduceIte]; by_cases hyx : cs.BruhatLE y x
    · have hlt : cs.length y < cs.length x := hyx.length_lt_of_ne hyx_eq
      set d : ℕ := cs.length x - cs.length y
      have hterm : ∀ z ∈ cs.infiniteDihedralBruhatInterval y x,
          (-1 : ℤ) ^ (cs.length z - cs.length y) •
            (cs.infiniteDihedralKL y z * cs.infiniteDihedralInvKL x z) =
          ((-1 : ℤ) ^ (cs.length z - cs.length y)) •
            LaurentPolynomial.T ((cs.length x : ℤ) - (cs.length y : ℤ)) := fun z hz ↦ by
        rw [cs.mem_infiniteDihedralBruhatInterval] at hz
        rw [cs.infiniteDihedralKL_of_bruhatLE hz.1, cs.infiniteDihedralInvKL_eq_infiniteDihedralKL,
          cs.infiniteDihedralKL_of_bruhatLE hz.2, ← LaurentPolynomial.T_add]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
      suffices hcoeff : ∑ z ∈ cs.infiniteDihedralBruhatInterval y x,
          (-1 : ℤ) ^ (cs.length z - cs.length y) = 0 by rw [hcoeff, zero_smul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := cs.infiniteDihedralBruhatInterval y x)
        (t := Finset.range (d + 1)) (g := fun z ↦ cs.length z - cs.length y) fun z hz ↦ by
          have := (cs.mem_infiniteDihedralBruhatInterval.mp hz).2.length_le
          exact Finset.mem_range.mpr (by omega)]
      have hlevel : ∀ k ∈ Finset.range (d + 1),
          ∑ z ∈ (cs.infiniteDihedralBruhatInterval y x).filter
              (fun z ↦ cs.length z - cs.length y = k), (-1 : ℤ) ^ (cs.length z - cs.length y) =
          2 * (-1 : ℤ) ^ k - (if k = 0 ∨ k = d then (-1 : ℤ) ^ k else 0) := fun k hk ↦ by
        have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.sum_congr rfl (fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]),
          Finset.sum_const, nsmul_eq_mul, show (cs.infiniteDihedralBruhatInterval y x).filter
              (fun z ↦ cs.length z - cs.length y = k) =
            (cs.infiniteDihedralBruhatInterval y x).filter
              (fun z ↦ cs.length z = cs.length y + k) from by
          ext z; simp only [Finset.mem_filter, cs.mem_infiniteDihedralBruhatInterval]
          exact ⟨fun ⟨⟨hyz, hzx⟩, h⟩ ↦ ⟨⟨hyz, hzx⟩, by have := hyz.length_le; omega⟩,
            fun ⟨⟨hyz, hzx⟩, h⟩ ↦ ⟨⟨hyz, hzx⟩, by omega⟩⟩,
          cs.card_infiniteDihedralBruhatInterval_length y x (cs.length y + k)]
        have hcond : cs.BruhatLE y x ∧ cs.length y ≤ cs.length y + k ∧
            cs.length y + k ≤ cs.length x := ⟨hyx, by omega, by omega⟩
        by_cases hk0 : k = 0 ∨ k = d <;> simp [hcond, hk0] <;> omega
      rw [Finset.sum_congr rfl hlevel, Finset.sum_sub_distrib, ← Finset.mul_sum,
        alternating_range_sum (d + 1), Finset.sum_range_succ]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      have hinner : ∑ k ∈ Finset.range d, (if k = 0 ∨ k = d then (-1 : ℤ) ^ k else 0) = 1 := by
        rw [hm, Finset.sum_range_succ', Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk; simp [show k ≠ m by omega]]; simp
      simp only [or_true, ↓reduceIte, hinner, pow_succ]; ring
    · rw [cs.infiniteDihedralBruhatInterval_eq_empty_of_not_bruhatLE hyx, Finset.sum_empty]

/-- The `k`-th alcove wall `c + k * e`. -/
def alcoveWall (c : ℤ) (e : ℕ) (k : ℤ) : ℤ := c + k * (e : ℤ)

/-- Unfolding identity for `CoxeterSystem.alcoveWall`. -/
theorem alcoveWall_def (c : ℤ) (e : ℕ) (k : ℤ) : alcoveWall c e k = c + k * (e : ℤ) := rfl

@[simp, grind =] theorem alcoveWall_zero (c : ℤ) (e : ℕ) : alcoveWall c e 0 = c := by
  simp [alcoveWall]

@[simp, grind =] theorem alcoveWall_neg_one (c : ℤ) (e : ℕ) :
    alcoveWall c e (-1) = c - (e : ℤ) := by simp [alcoveWall, sub_eq_add_neg]

/-- Reflection `z ↦ 2 * (c + k * e) - z` across `alcoveWall c e k`. -/
def reflectAlcoveWall (c : ℤ) (e : ℕ) (k : ℤ) : Equiv.Perm ℤ :=
  ⟨fun z ↦ 2 * alcoveWall c e k - z, fun z ↦ 2 * alcoveWall c e k - z,
    fun z ↦ by dsimp; omega, fun z ↦ by dsimp; omega⟩

@[simp, grind =] theorem reflectAlcoveWall_apply (c : ℤ) (e : ℕ) (k z : ℤ) :
    reflectAlcoveWall c e k z = 2 * alcoveWall c e k - z := rfl

@[simp, grind =] theorem reflectAlcoveWall_symm (c : ℤ) (e : ℕ) (k : ℤ) :
    (reflectAlcoveWall c e k).symm = reflectAlcoveWall c e k := rfl

@[simp, grind =] theorem reflectAlcoveWall_mul_self (c : ℤ) (e : ℕ) (k : ℤ) :
    reflectAlcoveWall c e k * reflectAlcoveWall c e k = 1 := by ext z; simp

@[grind =] theorem reflectAlcoveWall_wall (c : ℤ) (e : ℕ) (k : ℤ) :
    reflectAlcoveWall c e k (alcoveWall c e k) = alcoveWall c e k := by simp; omega

/-- Homomorphism `W →* Equiv.Perm ℤ` via `cs.lift`, sending `s₀, s₁` to wall reflections `0, -1`. -/
def alcovePermHom (c : ℤ) (e : ℕ) : W →* Equiv.Perm ℤ :=
  cs.lift ⟨fun i ↦ if i = 0 then reflectAlcoveWall c e 0 else reflectAlcoveWall c e (-1), by
    intro i j; fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.infiniteDihedral_apply]⟩

@[simp, grind =] theorem alcovePermHom_simple_zero (c : ℤ) (e : ℕ) :
    cs.alcovePermHom c e (cs.simple 0) = reflectAlcoveWall c e 0 := by
  rw [alcovePermHom, cs.lift_apply_simple]; rfl

@[simp, grind =] theorem alcovePermHom_simple_one (c : ℤ) (e : ℕ) :
    cs.alcovePermHom c e (cs.simple 1) = reflectAlcoveWall c e (-1) := by
  rw [alcovePermHom, cs.lift_apply_simple]; rfl

/-- Affine alcove reflection action `W × ℤ → ℤ` for wall offset `c : ℤ` and period `e : ℕ`. -/
def alcoveAct (c : ℤ) (e : ℕ) (w : W) (z : ℤ) : ℤ := cs.alcovePermHom c e w z

/-- Unfolding identity for `CoxeterSystem.alcoveAct`. -/
theorem alcoveAct_def (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    cs.alcoveAct c e w z = cs.alcovePermHom c e w z := rfl

@[simp, grind =] theorem alcoveAct_one (c : ℤ) (e : ℕ) (z : ℤ) : cs.alcoveAct c e 1 z = z := by
  simp [alcoveAct]

@[simp, grind =] theorem alcoveAct_mul (c : ℤ) (e : ℕ) (w₁ w₂ : W) (z : ℤ) :
    cs.alcoveAct c e (w₁ * w₂) z = cs.alcoveAct c e w₁ (cs.alcoveAct c e w₂ z) := by
  simp [alcoveAct]

@[simp, grind =] theorem alcoveAct_inv_self (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    cs.alcoveAct c e w⁻¹ (cs.alcoveAct c e w z) = z := by
  rw [← cs.alcoveAct_mul, inv_mul_cancel, cs.alcoveAct_one]

@[simp, grind =] theorem alcoveAct_self_inv (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    cs.alcoveAct c e w (cs.alcoveAct c e w⁻¹ z) = z := by
  rw [← cs.alcoveAct_mul, mul_inv_cancel, cs.alcoveAct_one]

@[simp, grind =] theorem alcoveAct_simple_zero (c : ℤ) (e : ℕ) (z : ℤ) :
    cs.alcoveAct c e (cs.simple 0) z = reflectAlcoveWall c e 0 z := by simp [alcoveAct]

@[simp, grind =] theorem alcoveAct_simple_one (c : ℤ) (e : ℕ) (z : ℤ) :
    cs.alcoveAct c e (cs.simple 1) z = reflectAlcoveWall c e (-1) z := by simp [alcoveAct]

/-- Closed-form formula for `cs.alcoveAct c e w z` in terms of `cs.signedLength w`. -/
theorem alcoveAct_eq (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    cs.alcoveAct c e w z =
      if cs.signedLength w % 2 = 0 then z + cs.signedLength w * (e : ℤ)
      else 2 * c + (cs.signedLength w - 1) * (e : ℤ) - z := by
  refine cs.simple_induction_left (p := fun u ↦ cs.alcoveAct c e u z =
    if cs.signedLength u % 2 = 0 then z + cs.signedLength u * (e : ℤ)
    else 2 * c + (cs.signedLength u - 1) * (e : ℤ) - z) w (by simp) fun u i ih ↦ ?_
  rw [cs.alcoveAct_mul, ih]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;>
    [rw [cs.alcoveAct_simple_zero, cs.signedLength_simple_zero_mul, reflectAlcoveWall_apply,
      alcoveWall_zero];
     rw [cs.alcoveAct_simple_one, cs.signedLength_simple_one_mul, reflectAlcoveWall_apply,
      alcoveWall_neg_one]] <;> (split_ifs <;> first | omega | ring)

@[simp, grind =] theorem alcoveAct_wallReflection (c : ℤ) (e : ℕ) (k z : ℤ) :
    cs.alcoveAct c e (cs.ofSignedLength (2 * k + 1)) z = reflectAlcoveWall c e k z := by
  rw [cs.alcoveAct_eq, cs.signedLength_ofSignedLength]
  simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte, reflectAlcoveWall_apply,
    alcoveWall_def]; ring

/-- `(cs.infiniteDihedralOpposite w) * w⁻¹` translates `z` by `-2 * cs.signedLength w * e`. -/
theorem alcoveAct_infiniteDihedralOpposite_mul_inv (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    cs.alcoveAct c e (cs.infiniteDihedralOpposite w * w⁻¹) z =
      z - 2 * cs.signedLength w * (e : ℤ) := by
  rw [cs.alcoveAct_eq, cs.signedLength_infiniteDihedralOpposite_mul_inv]
  simp only [show (-2 * cs.signedLength w) % 2 = 0 by omega, ↓reduceIte]; ring

/-- **Orbit characterization**: `(∃ w, w · z₁ = z₂) ↔ 2 * e ∣ z₁ - z₂ ∨ 2 * e ∣ z₁ + z₂ - 2 * c`. -/
theorem exists_alcoveAct_eq_iff (c : ℤ) (e : ℕ) (z₁ z₂ : ℤ) :
    (∃ w : W, cs.alcoveAct c e w z₁ = z₂) ↔
      (2 * (e : ℤ) ∣ z₁ - z₂) ∨ (2 * (e : ℤ) ∣ z₁ + z₂ - 2 * c) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [cs.alcoveAct_eq] at hw; split_ifs at hw with hev
    · exact .inl ⟨-(cs.signedLength w / 2),
        by have : 2 * (cs.signedLength w / 2) = cs.signedLength w := by { omega }; nlinarith⟩
    · exact .inr ⟨(cs.signedLength w - 1) / 2, by
        have : 2 * ((cs.signedLength w - 1) / 2) = cs.signedLength w - 1 := by omega
        nlinarith⟩
  · rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨cs.ofSignedLength (-2 * k), ?_⟩; rw [cs.alcoveAct_eq, cs.signedLength_ofSignedLength]
      simp only [show (-2 * k) % 2 = 0 by omega, ↓reduceIte]; linarith
    · refine ⟨cs.ofSignedLength (2 * k + 1), ?_⟩
      rw [cs.alcoveAct_wallReflection, reflectAlcoveWall_apply, alcoveWall_def]; linarith

/-- An integer `z : ℤ` lies in the fundamental alcove `(c - e, c)` when `c - e < z ∧ z < c`. -/
def InFundamentalAlcove (c : ℤ) (e : ℕ) (z : ℤ) : Prop := c - (e : ℤ) < z ∧ z < c

@[simp, grind =] theorem inFundamentalAlcove_iff {c : ℤ} {e : ℕ} {z : ℤ} :
    InFundamentalAlcove c e z ↔ c - (e : ℤ) < z ∧ z < c := Iff.rfl

/-- An integer `z : ℤ` is singular for `(c, e)` if it lies on some wall `c + k * e`. -/
def IsSingularAlcoveInt (c : ℤ) (e : ℕ) (z : ℤ) : Prop := ∃ k : ℤ, z = alcoveWall c e k

@[simp, grind =] theorem isSingularAlcoveInt_iff {c : ℤ} {e : ℕ} {z : ℤ} :
    IsSingularAlcoveInt c e z ↔ ∃ k : ℤ, z = alcoveWall c e k := Iff.rfl

/-- An integer `z : ℤ` is regular for `(c, e)` if it lies on no wall `c + k * e`. -/
def IsRegularAlcoveInt (c : ℤ) (e : ℕ) (z : ℤ) : Prop := ¬ IsSingularAlcoveInt c e z

@[simp, grind =] theorem isRegularAlcoveInt_iff {c : ℤ} {e : ℕ} {z : ℤ} :
    IsRegularAlcoveInt c e z ↔ ¬ IsSingularAlcoveInt c e z := Iff.rfl

/-- An integer `z` is singular for `(c, e)` iff `(e : ℤ) ∣ z - c`. -/
theorem isSingularAlcoveInt_iff_dvd {c : ℤ} {e : ℕ} {z : ℤ} :
    IsSingularAlcoveInt c e z ↔ (e : ℤ) ∣ z - c :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, alcoveWall_def]; ring⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [alcoveWall_def]; linarith⟩⟩

/-- Every integer in the fundamental alcove `(c - e, c)` is regular. -/
theorem isRegularAlcoveInt_of_inFundamentalAlcove {c : ℤ} {e : ℕ} {z : ℤ}
    (hz : InFundamentalAlcove c e z) : IsRegularAlcoveInt c e z := by
  rw [inFundamentalAlcove_iff] at hz; rintro ⟨k, rfl⟩; rw [alcoveWall_def] at hz
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show (0 : ℤ) ≤ e by omega); omega
  · omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show (0 : ℤ) ≤ e by omega); omega

@[grind =] theorem isSingularAlcoveInt_alcoveAct_iff (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    IsSingularAlcoveInt c e (cs.alcoveAct c e w z) ↔ IsSingularAlcoveInt c e z := by
  have hdir : ∀ u : W, ∀ x : ℤ,
      IsSingularAlcoveInt c e x → IsSingularAlcoveInt c e (cs.alcoveAct c e u x) := by
    intro u x ⟨k, hx⟩; rw [cs.alcoveAct_eq, hx, alcoveWall_def]; split_ifs
    · exact ⟨k + cs.signedLength u, by rw [alcoveWall_def]; ring⟩
    · exact ⟨cs.signedLength u - 1 - k, by rw [alcoveWall_def]; ring⟩
  exact ⟨fun h ↦ by simpa [cs.alcoveAct_inv_self] using hdir w⁻¹ _ h, hdir w z⟩

@[grind =] theorem isRegularAlcoveInt_alcoveAct_iff (c : ℤ) (e : ℕ) (w : W) (z : ℤ) :
    IsRegularAlcoveInt c e (cs.alcoveAct c e w z) ↔ IsRegularAlcoveInt c e z :=
  (cs.isSingularAlcoveInt_alcoveAct_iff c e w z).not

/-- For `z₀ ∈ (c - e, c)`, `w · z₀` lies strictly between walls `signedLength w - 1` and
`signedLength w`. -/
theorem alcoveAct_mem_alcove_bounds {c : ℤ} {e : ℕ} {z₀ : ℤ}
    (hz₀ : InFundamentalAlcove c e z₀) (w : W) :
    alcoveWall c e (cs.signedLength w - 1) < cs.alcoveAct c e w z₀ ∧
      cs.alcoveAct c e w z₀ < alcoveWall c e (cs.signedLength w) := by
  rw [inFundamentalAlcove_iff] at hz₀
  rw [cs.alcoveAct_eq, alcoveWall_def, alcoveWall_def]; split_ifs <;> constructor <;> linarith

/-- Element `w_z ∈ W` sending `(c - e, c)` to the alcove of `z`. -/
def alcoveElement (c : ℤ) (e : ℕ) (z : ℤ) : W := cs.ofSignedLength ((z - c) / (e : ℤ) + 1)

/-- Unfolding identity for `CoxeterSystem.alcoveElement`. -/
theorem alcoveElement_def (c : ℤ) (e : ℕ) (z : ℤ) :
    cs.alcoveElement c e z = cs.ofSignedLength ((z - c) / (e : ℤ) + 1) := rfl

@[simp, grind =] theorem signedLength_alcoveElement (c : ℤ) (e : ℕ) (z : ℤ) :
    cs.signedLength (cs.alcoveElement c e z) = (z - c) / (e : ℤ) + 1 :=
  cs.signedLength_ofSignedLength _

/-- Fundamental-alcove representative `(alcoveElement c e z)⁻¹ · z` of `z : ℤ`. -/
def fundamentalAlcoveRep (c : ℤ) (e : ℕ) (z : ℤ) : ℤ :=
  cs.alcoveAct c e (cs.alcoveElement c e z)⁻¹ z

/-- Unfolding identity for `CoxeterSystem.fundamentalAlcoveRep`. -/
theorem fundamentalAlcoveRep_def (c : ℤ) (e : ℕ) (z : ℤ) :
    cs.fundamentalAlcoveRep c e z = cs.alcoveAct c e (cs.alcoveElement c e z)⁻¹ z := rfl

@[simp, grind =] theorem alcoveAct_alcoveElement_fundamentalAlcoveRep (c : ℤ) (e : ℕ) (z : ℤ) :
    cs.alcoveAct c e (cs.alcoveElement c e z) (cs.fundamentalAlcoveRep c e z) = z :=
  cs.alcoveAct_self_inv c e (cs.alcoveElement c e z) z

/-- For `0 < e` and regular `z`, `cs.fundamentalAlcoveRep c e z` lies in `(c - e, c)`. -/
theorem fundamentalAlcoveRep_inFundamentalAlcove {c : ℤ} {e : ℕ} (he : 0 < e) {z : ℤ}
    (hz : IsRegularAlcoveInt c e z) :
    InFundamentalAlcove c e (cs.fundamentalAlcoveRep c e z) := by
  have hmod_ne : (z - c) % (e : ℤ) ≠ 0 :=
    fun h ↦ hz (isSingularAlcoveInt_iff_dvd.mpr (Int.dvd_iff_emod_eq_zero.mpr h))
  have hmod_pos := lt_of_le_of_ne (Int.emod_nonneg (z - c) (by omega)) hmod_ne.symm
  have hmod_lt := Int.emod_lt_of_pos (z - c) (show (0 : ℤ) < e by omega)
  have hdiv := Int.mul_ediv_add_emod (z - c) (e : ℤ)
  rw [inFundamentalAlcove_iff, fundamentalAlcoveRep_def, cs.alcoveAct_eq, cs.signedLength_inv,
    cs.signedLength_alcoveElement]
  split_ifs <;> first | omega | (constructor <;> linarith)

/-- **Unique fundamental-alcove factorization**: for `0 < e` and regular `z : ℤ`, there is a unique
`(w, z₀) : W × ℤ` with `InFundamentalAlcove c e z₀` and `cs.alcoveAct c e w z₀ = z`. -/
theorem existsUnique_inFundamentalAlcove_alcoveAct_eq {c : ℤ} {e : ℕ} (he : 0 < e) {z : ℤ}
    (hz : IsRegularAlcoveInt c e z) :
    ∃! p : W × ℤ, InFundamentalAlcove c e p.2 ∧ cs.alcoveAct c e p.1 p.2 = z := by
  refine ⟨(cs.alcoveElement c e z, cs.fundamentalAlcoveRep c e z),
    ⟨cs.fundamentalAlcoveRep_inFundamentalAlcove he hz,
      cs.alcoveAct_alcoveElement_fundamentalAlcoveRep c e z⟩, fun ⟨w, z₀⟩ ⟨hz₀, hw⟩ ↦ ?_⟩
  obtain ⟨hb₁l, hb₁u⟩ := cs.alcoveAct_mem_alcove_bounds hz₀ w
  obtain ⟨hb₂l, hb₂u⟩ := cs.alcoveAct_mem_alcove_bounds
    (cs.fundamentalAlcoveRep_inFundamentalAlcove he hz) (cs.alcoveElement c e z)
  rw [hw] at hb₁l hb₁u; rw [cs.alcoveAct_alcoveElement_fundamentalAlcoveRep] at hb₂l hb₂u
  rw [alcoveWall_def] at hb₁l hb₁u hb₂l hb₂u
  have hw_eq : w = cs.alcoveElement c e z := by
    rw [← cs.signedLength_eq_iff]; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Int.mul_le_mul_of_nonneg_right
        (show cs.signedLength w ≤ cs.signedLength (cs.alcoveElement c e z) - 1 by omega)
        (show (0 : ℤ) ≤ e by omega); omega
    · have := Int.mul_le_mul_of_nonneg_right
        (show cs.signedLength (cs.alcoveElement c e z) ≤ cs.signedLength w - 1 by omega)
        (show (0 : ℤ) ≤ e by omega); omega
  exact Prod.ext hw_eq (by rw [fundamentalAlcoveRep_def, ← hw_eq, ← hw, cs.alcoveAct_inv_self])

end InfiniteDihedral

/-- Non-vacuity and sharpness witness on `CoxeterMatrix.infiniteDihedral.toCoxeterSystem`. -/
theorem infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      orderOf (cs.simple 0 * cs.simple 1) = 0 ∧
      cs.BruhatLT 1 (cs.simple 0 * cs.simple 1) ∧
      ¬ cs.BruhatLE (cs.simple 0) (cs.simple 1) ∧
      cs.infiniteDihedralKL 1 (cs.simple 0 * cs.simple 1) = LaurentPolynomial.T 2 ∧
      ∑ z ∈ cs.infiniteDihedralBruhatInterval 1 (cs.simple 0 * cs.simple 1),
          (-1 : ℤ) ^ (cs.length z - cs.length 1) • (cs.infiniteDihedralKL 1 z *
            cs.infiniteDihedralInvKL (cs.simple 0 * cs.simple 1) z) = 0 := by
  classical
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hs01 : cs.simple 0 * cs.simple 1 = cs.ofSignedLength 2 := by
    rw [← cs.ofSignedLength_neg_one, cs.simple_zero_mul_ofSignedLength]; norm_num
  have hlen : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    rw [hs01, cs.length_ofSignedLength]; rfl
  have hlt : cs.BruhatLT 1 (cs.simple 0 * cs.simple 1) := by
    rw [cs.infiniteDihedral_bruhatLT_iff, cs.length_one, hlen]; omega
  refine ⟨inferInstance, cs.orderOf_infiniteDihedral_simple_zero_mul_simple_one, hlt,
    cs.not_bruhatLE_infiniteDihedral_simple_zero_simple_one, ?_, ?_⟩
  · rw [cs.infiniteDihedralKL_of_bruhatLE hlt.bruhatLE, cs.length_one, hlen]; norm_num
  · rw [cs.sum_infiniteDihedralKL_mul_infiniteDihedralInvKL]; split_ifs with h
    · exact absurd h hlt.ne
    · rfl

/-- Positive and negative non-vacuity witnesses for alcove predicates and factorization at
`(c, e) = (2, 4)` on `CoxeterMatrix.infiniteDihedral.toCoxeterSystem`. -/
theorem alcoveInt_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    InFundamentalAlcove 2 4 0 ∧ ¬ InFundamentalAlcove 2 4 2 ∧
      IsRegularAlcoveInt 2 4 0 ∧ ¬ IsRegularAlcoveInt 2 4 2 ∧
      IsSingularAlcoveInt 2 4 2 ∧ ¬ IsSingularAlcoveInt 2 4 0 ∧
      cs.signedLength (cs.alcoveElement 2 4 5) = 1 ∧ cs.fundamentalAlcoveRep 2 4 5 = -1 ∧
      cs.alcoveAct 2 4 (cs.alcoveElement 2 4 5) (-1) = 5 := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hfund0 : InFundamentalAlcove 2 4 0 := by rw [inFundamentalAlcove_iff]; omega
  have hreg0 : IsRegularAlcoveInt 2 4 0 := isRegularAlcoveInt_of_inFundamentalAlcove hfund0
  have hsing2 : IsSingularAlcoveInt 2 4 2 := ⟨0, by simp⟩
  have hsl : cs.signedLength (cs.alcoveElement 2 4 5) = 1 := by
    rw [cs.signedLength_alcoveElement]; norm_num
  have hrep : cs.fundamentalAlcoveRep 2 4 5 = -1 := by
    rw [cs.fundamentalAlcoveRep_def, cs.alcoveAct_eq, cs.signedLength_inv, hsl]; norm_num
  exact ⟨hfund0, by rw [inFundamentalAlcove_iff]; omega, hreg0, fun h ↦ h hsing2, hsing2, hreg0,
    hsl, hrep, by rw [← hrep]; exact cs.alcoveAct_alcoveElement_fundamentalAlcoveRep 2 4 5⟩

end CoxeterSystem
