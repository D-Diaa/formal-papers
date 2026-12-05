module

public import PaperLib.GroupTheory.BoundedCohomology.RolliFreeProduct
public import PaperLib.NumberTheory.Modular.FreeProduct

/-!
# The Rademacher Quasimorphism on the Modular Group `PSL(2, ℤ)`

This module constructs the classical Rademacher pre-quasimorphism and homogeneous Rademacher
quasimorphism on the projective modular group `PSL(2, ℤ)` via Rolli's free product construction on
`(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)`, establishes exact evaluation formulas on positive words in the
parabolic generators `L = [T]` and `R = [S T⁻¹ S]`, proves the cyclically reduced conjugacy
classification for infinite-order elements of `PSL(2, ℤ)`, and verifies nontriviality and
non-additivity.

## Main declarations

- `ModularGroup.psl2zCoprodEquivSU`, `ModularGroup.psl2zCoprodEquivSU_def`,
  `ModularGroup.psl2zCoprodEquivSU_inl`, `ModularGroup.psl2zCoprodEquivSU_inr`,
  `ModularGroup.psl2zCoprodEquivSU_symm_coe_S`,
  `ModularGroup.psl2zCoprodEquivSU_symm_coe_S_mul_coe_T`.
- `ModularGroup.rademacherL`, `ModularGroup.rademacherR`,
  `ModularGroup.rademacherL_eq_coe_S_mul_coe_S_mul_coe_T`,
  `ModularGroup.rademacherR_eq_coe_S_mul_coe_S_mul_coe_T_inv`,
  `ModularGroup.rademacherR_eq_coe_tPrime`.
- `ModularGroup.rademacherPre`, `ModularGroup.rademacherPre_def`,
  `ModularGroup.isQuasimorphismWith_rademacherPre`, `ModularGroup.isQuasimorphism_rademacherPre`,
  `ModularGroup.rademacherPre_one`, `ModularGroup.rademacherPre_inv`,
  `ModularGroup.rademacherPre_coe_S`, `ModularGroup.rademacherPre_rademacherL`,
  `ModularGroup.rademacherPre_rademacherR`.
- `ModularGroup.rademacher`, `ModularGroup.rademacher_def`,
  `ModularGroup.isHomogeneousQuasimorphism_rademacher`, `ModularGroup.rademacher_conj`,
  `ModularGroup.rademacher_pow`, `ModularGroup.rademacher_zpow`,
  `ModularGroup.rademacher_eq_zero_of_isOfFinOrder`.
- `ModularGroup.lrWord`, `ModularGroup.lrExponentDiff`, `ModularGroup.lrPairWord`,
  `ModularGroup.lrPairExponentDiff`, `ModularGroup.rademacherPre_lrWord`,
  `ModularGroup.rademacherPre_lrWord_pow`, `ModularGroup.rademacher_lrWord`,
  `ModularGroup.rademacher_lrPairWord`.
- `ModularGroup.exists_isConj_lrWord_of_not_isOfFinOrder`,
  `ModularGroup.exists_isConj_lrPairWord_of_not_isOfFinOrder`,
  `ModularGroup.rademacher_dichotomy`, `ModularGroup.rademacher_rademacherL`,
  `ModularGroup.rademacher_rademacherR`, `ModularGroup.rademacher_coe_S`,
  `ModularGroup.rademacher_coe_S_mul_rademacherL`, `ModularGroup.not_forall_rademacher_mul`.
-/

@[expose] public section

open Filter TauCeti.ModularGroup
open scoped MatrixGroups Topology

namespace ModularGroup

section FreeProductSU

private lemma coe_S_mul_coe_T_mul_coe_S_mul_coe_S :
    (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) * S) * (S : PSL(2, ℤ))⁻¹ = (S : PSL(2, ℤ)) * T := by
  rw [coe_S_inv, mul_assoc (S : PSL(2, ℤ)), Matrix.ProjectiveSpecialLinearGroup.mul_coe_S_mul_coe_S]

/-- Group isomorphism `(ℤ/2ℤ) * (ℤ/3ℤ) ≃* PSL(2, ℤ)` sending the order-two generator to
`(S : PSL(2, ℤ))` and the order-three generator to `(S : PSL(2, ℤ)) * (T : PSL(2, ℤ))`, obtained by
conjugating `ModularGroup.psl2zCoprodEquiv` by `(S : PSL(2, ℤ))`. -/
noncomputable def psl2zCoprodEquivSU :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃* PSL(2, ℤ) :=
  psl2zCoprodEquiv.trans (MulAut.conj (S : PSL(2, ℤ)))

/-- Definitional unfolding of `ModularGroup.psl2zCoprodEquivSU`. -/
theorem psl2zCoprodEquivSU_def :
    psl2zCoprodEquivSU = psl2zCoprodEquiv.trans (MulAut.conj (S : PSL(2, ℤ))) := rfl

private lemma zmod2_val_one_su : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod3_val_one_su : ZMod.val (1 : ZMod 3) = 1 := rfl

private lemma zmod3_val_two_su : ZMod.val (2 : ZMod 3) = 2 := rfl

/-- Evaluation of `ModularGroup.psl2zCoprodEquivSU` on `Monoid.Coprod.inl`. -/
@[simp, grind =] theorem psl2zCoprodEquivSU_inl (k : Multiplicative (ZMod 2)) :
    psl2zCoprodEquivSU (Monoid.Coprod.inl k) =
      (S : PSL(2, ℤ)) ^ (Multiplicative.toAdd k).val := by
  rw [psl2zCoprodEquivSU_def, MulEquiv.trans_apply, psl2zCoprodEquiv_inl, MulAut.conj_apply]
  have hcomm : Commute (S : PSL(2, ℤ)) ((S : PSL(2, ℤ)) ^ (Multiplicative.toAdd k).val) :=
    Commute.pow_right rfl _
  rw [hcomm.eq, mul_inv_cancel_right]

/-- Evaluation of `ModularGroup.psl2zCoprodEquivSU` on `Monoid.Coprod.inr`. -/
@[simp, grind =] theorem psl2zCoprodEquivSU_inr (k : Multiplicative (ZMod 3)) :
    psl2zCoprodEquivSU (Monoid.Coprod.inr k) =
      ((S : PSL(2, ℤ)) * T) ^ (Multiplicative.toAdd k).val := by
  rw [psl2zCoprodEquivSU_def, MulEquiv.trans_apply, psl2zCoprodEquiv_inr, MulAut.conj_apply,
    ← conj_pow, coe_S_mul_coe_T_mul_coe_S_mul_coe_S]

/-- `psl2zCoprodEquivSU.symm` sends `(S : PSL(2, ℤ))` to the order-two factor generator. -/
@[simp, grind =] theorem psl2zCoprodEquivSU_symm_coe_S :
    psl2zCoprodEquivSU.symm (S : PSL(2, ℤ)) = Monoid.Coprod.inl (Multiplicative.ofAdd 1) := by
  apply psl2zCoprodEquivSU.injective
  rw [MulEquiv.apply_symm_apply, psl2zCoprodEquivSU_inl]; simp [zmod2_val_one_su]

/-- `psl2zCoprodEquivSU.symm` sends `(S : PSL(2, ℤ)) * T` to the order-three factor generator. -/
@[simp, grind =] theorem psl2zCoprodEquivSU_symm_coe_S_mul_coe_T :
    psl2zCoprodEquivSU.symm ((S : PSL(2, ℤ)) * T) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  apply psl2zCoprodEquivSU.injective
  rw [MulEquiv.apply_symm_apply, psl2zCoprodEquivSU_inr]; simp [zmod3_val_one_su]

/-- `((S : PSL(2, ℤ)) * T) ^ 3 = 1` in `PSL(2, ℤ)`. -/
theorem coe_S_mul_coe_T_pow_three : ((S : PSL(2, ℤ)) * T) ^ 3 = 1 := by
  have h := congrArg (MulAut.conj (S : PSL(2, ℤ))) coe_T_mul_coe_S_pow_three
  rw [map_one, MulAut.conj_apply, ← conj_pow, coe_S_mul_coe_T_mul_coe_S_mul_coe_S] at h
  exact h

/-- `((S : PSL(2, ℤ)) * T)⁻¹ = ((S : PSL(2, ℤ)) * T) ^ 2` in `PSL(2, ℤ)`. -/
theorem coe_S_mul_coe_T_inv : ((S : PSL(2, ℤ)) * T)⁻¹ = ((S : PSL(2, ℤ)) * T) ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', coe_S_mul_coe_T_pow_three])

/-- `psl2zCoprodEquivSU.symm` sends `((S : PSL(2, ℤ)) * T)⁻¹` to the square of the order-three
generator. -/
theorem psl2zCoprodEquivSU_symm_coe_S_mul_coe_T_inv :
    psl2zCoprodEquivSU.symm ((S : PSL(2, ℤ)) * T)⁻¹ =
      Monoid.Coprod.inr (Multiplicative.ofAdd 2) := by
  apply psl2zCoprodEquivSU.injective
  rw [MulEquiv.apply_symm_apply, psl2zCoprodEquivSU_inr, coe_S_mul_coe_T_inv]
  simp [zmod3_val_two_su]

/-- The upper-triangular parabolic Rademacher generator `L = (T : PSL(2, ℤ)) = [S] * ([S] * [T])`.
-/
def rademacherL : PSL(2, ℤ) := (T : PSL(2, ℤ))

/-- Definitional unfolding of `ModularGroup.rademacherL`. -/
theorem rademacherL_def : rademacherL = (T : PSL(2, ℤ)) := rfl

/-- The lower-triangular parabolic Rademacher generator
`R = [S] * [T]⁻¹ * [S] = [S] * ([S] * [T])⁻¹`. -/
def rademacherR : PSL(2, ℤ) := (S : PSL(2, ℤ)) * (T : PSL(2, ℤ))⁻¹ * (S : PSL(2, ℤ))

/-- Definitional unfolding of `ModularGroup.rademacherR`. -/
theorem rademacherR_def :
    rademacherR = (S : PSL(2, ℤ)) * (T : PSL(2, ℤ))⁻¹ * (S : PSL(2, ℤ)) := rfl

/-- Factorization `L = [S] * ([S] * [T])` in `PSL(2, ℤ)`. -/
theorem rademacherL_eq_coe_S_mul_coe_S_mul_coe_T :
    rademacherL = (S : PSL(2, ℤ)) * ((S : PSL(2, ℤ)) * T) := by
  rw [rademacherL_def, ← mul_assoc, ← sq, coe_S_sq, one_mul]

/-- Factorization `R = [S] * ([S] * [T])⁻¹` in `PSL(2, ℤ)`. -/
theorem rademacherR_eq_coe_S_mul_coe_S_mul_coe_T_inv :
    rademacherR = (S : PSL(2, ℤ)) * ((S : PSL(2, ℤ)) * T)⁻¹ := by
  rw [rademacherR_def, mul_inv_rev, coe_S_inv, mul_assoc]

/-- Identification `R = (tPrime : PSL(2, ℤ))`, corresponding to `[[1, 0], [1, 1]]`. -/
theorem rademacherR_eq_coe_tPrime : rademacherR = (tPrime : PSL(2, ℤ)) := by
  rw [← coe_T_mul_coe_S_sq_mul_coe_S, ← coe_T_mul_coe_S_inv, mul_inv_rev, coe_S_inv,
    rademacherR_def, mul_assoc]

/-- Image of `rademacherL` under `psl2zCoprodEquivSU.symm`. -/
@[simp, grind =] theorem psl2zCoprodEquivSU_symm_rademacherL :
    psl2zCoprodEquivSU.symm rademacherL =
      Monoid.Coprod.inl (Multiplicative.ofAdd 1) * Monoid.Coprod.inr (Multiplicative.ofAdd 1) := by
  rw [rademacherL_eq_coe_S_mul_coe_S_mul_coe_T, map_mul, psl2zCoprodEquivSU_symm_coe_S,
    psl2zCoprodEquivSU_symm_coe_S_mul_coe_T]

/-- Image of `rademacherR` under `psl2zCoprodEquivSU.symm`. -/
@[simp, grind =] theorem psl2zCoprodEquivSU_symm_rademacherR :
    psl2zCoprodEquivSU.symm rademacherR =
      Monoid.Coprod.inl (Multiplicative.ofAdd 1) * Monoid.Coprod.inr (Multiplicative.ofAdd 2) := by
  rw [rademacherR_eq_coe_S_mul_coe_S_mul_coe_T_inv, map_mul, psl2zCoprodEquivSU_symm_coe_S,
    psl2zCoprodEquivSU_symm_coe_S_mul_coe_T_inv]

end FreeProductSU

section RademacherQuasimorphism

/-- The pre-homogenized Rademacher quasimorphism `φ₀ : PSL(2, ℤ) → ℝ`, summing the signed
exponents `±1` of `[S][T]` in the unique alternating reduced word in `[S]` and `[S][T]`. -/
noncomputable def rademacherPre (γ : PSL(2, ℤ)) : ℝ :=
  Monoid.Coprod.rolliQuasimorphism (fun _ : Multiplicative (ZMod 2) ↦ (0 : ℝ)) Group.zmod3Sign
    (psl2zCoprodEquivSU.symm γ)

/-- Definitional unfolding of `ModularGroup.rademacherPre`. -/
theorem rademacherPre_def (γ : PSL(2, ℤ)) :
    rademacherPre γ =
      Monoid.Coprod.rolliQuasimorphism (fun _ : Multiplicative (ZMod 2) ↦ (0 : ℝ)) Group.zmod3Sign
        (psl2zCoprodEquivSU.symm γ) := rfl

/-- `rademacherPre` is a `3`-quasimorphism on `PSL(2, ℤ)`. -/
theorem isQuasimorphismWith_rademacherPre : Group.IsQuasimorphismWith 3 rademacherPre := by
  have h0 : Group.IsOddBounded 1 (fun _ : Multiplicative (ZMod 2) ↦ (0 : ℝ)) :=
    Group.isOddBounded_zero.mono zero_le_one
  have hrolli :=
    Monoid.Coprod.isQuasimorphismWith_rolliQuasimorphism h0 Group.isOddBounded_zmod3Sign
  rw [mul_one] at hrolli
  exact hrolli.comp_monoidHom psl2zCoprodEquivSU.symm.toMonoidHom

/-- `rademacherPre` is a quasimorphism on `PSL(2, ℤ)`. -/
theorem isQuasimorphism_rademacherPre : Group.IsQuasimorphism rademacherPre :=
  isQuasimorphismWith_rademacherPre.isQuasimorphism

/-- `rademacherPre 1 = 0`. -/
@[simp, grind =] theorem rademacherPre_one : rademacherPre 1 = 0 := by
  simp [rademacherPre]

/-- `rademacherPre` is odd: `rademacherPre γ⁻¹ = -rademacherPre γ`. -/
@[simp, grind =] theorem rademacherPre_inv (γ : PSL(2, ℤ)) :
    rademacherPre γ⁻¹ = -rademacherPre γ := by
  rw [rademacherPre_def, map_inv, rademacherPre_def]
  exact Monoid.Coprod.rolliQuasimorphism_inv
    (fun _ ↦ by simp) Group.isOddBounded_zmod3Sign.map_inv _

/-- `rademacherPre (S : PSL(2, ℤ)) = 0`. -/
@[simp, grind =] theorem rademacherPre_coe_S : rademacherPre (S : PSL(2, ℤ)) = 0 := by
  rw [rademacherPre_def, psl2zCoprodEquivSU_symm_coe_S,
    Monoid.Coprod.rolliQuasimorphism_inl _ _ rfl]

/-- `rademacherPre ((S : PSL(2, ℤ)) * T) = 1`. -/
@[simp, grind =] theorem rademacherPre_coe_S_mul_coe_T :
    rademacherPre ((S : PSL(2, ℤ)) * T) = 1 := by
  rw [rademacherPre_def, psl2zCoprodEquivSU_symm_coe_S_mul_coe_T,
    Monoid.Coprod.rolliQuasimorphism_inr _ _ Group.zmod3Sign_one, Group.zmod3Sign_ofAdd_one]

private lemma ofAdd_one_zmod2_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := fun h ↦ by
  have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  cases h0

private lemma ofAdd_one_zmod3_ne_one : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := fun h ↦ by
  have h0 : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd h
  cases h0

private lemma ofAdd_two_zmod3_ne_one : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 := fun h ↦ by
  have h0 : (2 : ZMod 3) = 0 := congrArg Multiplicative.toAdd h
  cases h0

/-- `rademacherPre rademacherL = 1`. -/
@[simp, grind =] theorem rademacherPre_rademacherL : rademacherPre rademacherL = 1 := by
  rw [rademacherPre_def, psl2zCoprodEquivSU_symm_rademacherL]
  have hne : ∀ p ∈ [(Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 3))],
      p.1 ≠ 1 ∧ p.2 ≠ 1 := by
    rintro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨ofAdd_one_zmod2_ne_one, ofAdd_one_zmod3_ne_one⟩
  have h := Monoid.Coprod.rolliQuasimorphism_alternating_prod
    (fun _ : Multiplicative (ZMod 2) ↦ (0 : ℝ)) Group.zmod3Sign
    [(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)] hne
  simpa using h

/-- `rademacherPre rademacherR = -1`. -/
@[simp, grind =] theorem rademacherPre_rademacherR : rademacherPre rademacherR = -1 := by
  rw [rademacherPre_def, psl2zCoprodEquivSU_symm_rademacherR]
  have hne : ∀ p ∈ [(Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (2 : ZMod 3))],
      p.1 ≠ 1 ∧ p.2 ≠ 1 := by
    rintro p hp; rw [List.mem_singleton] at hp; subst hp
    exact ⟨ofAdd_one_zmod2_ne_one, ofAdd_two_zmod3_ne_one⟩
  have h := Monoid.Coprod.rolliQuasimorphism_alternating_prod
    (fun _ : Multiplicative (ZMod 2) ↦ (0 : ℝ)) Group.zmod3Sign
    [(Multiplicative.ofAdd 1, Multiplicative.ofAdd 2)] hne
  simpa using h

/-- The homogeneous Rademacher quasimorphism `φ : PSL(2, ℤ) → ℝ`, defined as the homogenization
of `ModularGroup.rademacherPre`. -/
noncomputable def rademacher (γ : PSL(2, ℤ)) : ℝ :=
  Group.homogenizeQuasimorphism rademacherPre γ

/-- Definitional unfolding of `ModularGroup.rademacher`. -/
theorem rademacher_def (γ : PSL(2, ℤ)) :
    rademacher γ = Group.homogenizeQuasimorphism rademacherPre γ := rfl

/-- `ModularGroup.rademacher` is a homogeneous quasimorphism on `PSL(2, ℤ)`. -/
theorem isHomogeneousQuasimorphism_rademacher : Group.IsHomogeneousQuasimorphism rademacher :=
  isQuasimorphism_rademacherPre.isHomogeneousQuasimorphism_homogenizeQuasimorphism

/-- `ModularGroup.rademacher` is invariant under conjugation in `PSL(2, ℤ)`. -/
@[simp, grind =] theorem rademacher_conj (x γ : PSL(2, ℤ)) :
    rademacher (x * γ * x⁻¹) = rademacher γ :=
  isHomogeneousQuasimorphism_rademacher.map_conj x γ

/-- Conjugation invariance of `rademacher` expressed via `IsConj`. -/
theorem rademacher_eq_of_isConj {γ₁ γ₂ : PSL(2, ℤ)} (h : IsConj γ₁ γ₂) :
    rademacher γ₁ = rademacher γ₂ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc, rademacher_conj]

/-- Natural-power homogeneity `rademacher (γ ^ n) = n * rademacher γ`. -/
@[simp, grind =] theorem rademacher_pow (γ : PSL(2, ℤ)) (n : ℕ) :
    rademacher (γ ^ n) = (n : ℝ) * rademacher γ :=
  isHomogeneousQuasimorphism_rademacher.2.map_pow γ n

/-- Integer-power homogeneity `rademacher (γ ^ k) = k * rademacher γ`. -/
@[simp, grind =] theorem rademacher_zpow (γ : PSL(2, ℤ)) (k : ℤ) :
    rademacher (γ ^ k) = (k : ℝ) * rademacher γ :=
  isHomogeneousQuasimorphism_rademacher.2 γ k

/-- `rademacher 1 = 0`. -/
@[simp, grind =] theorem rademacher_one : rademacher 1 = 0 :=
  isHomogeneousQuasimorphism_rademacher.2.map_one

/-- `rademacher γ⁻¹ = -rademacher γ`. -/
@[simp, grind =] theorem rademacher_inv (γ : PSL(2, ℤ)) : rademacher γ⁻¹ = -rademacher γ :=
  isHomogeneousQuasimorphism_rademacher.2.map_inv γ

/-- `ModularGroup.rademacher` vanishes on every finite-order element of `PSL(2, ℤ)`. -/
theorem rademacher_eq_zero_of_isOfFinOrder {γ : PSL(2, ℤ)} (hγ : IsOfFinOrder γ) :
    rademacher γ = 0 :=
  isHomogeneousQuasimorphism_rademacher.map_eq_zero_of_isOfFinOrder hγ

end RademacherQuasimorphism

section PositiveLRWords

/-- Product in `PSL(2, ℤ)` of a positive word in `rademacherL` (`true`) and `rademacherR`
(`false`). -/
def lrWord (w : List Bool) : PSL(2, ℤ) :=
  (w.map fun b ↦ if b then rademacherL else rademacherR).prod

/-- Definitional unfolding of `ModularGroup.lrWord`. -/
theorem lrWord_def (w : List Bool) :
    lrWord w = (w.map fun b ↦ if b then rademacherL else rademacherR).prod := rfl

/-- `lrWord [] = 1`. -/
@[simp, grind =] theorem lrWord_nil : lrWord [] = 1 := rfl

/-- `lrWord (b :: w) = (if b then rademacherL else rademacherR) * lrWord w`. -/
@[simp, grind =] theorem lrWord_cons (b : Bool) (w : List Bool) :
    lrWord (b :: w) = (if b then rademacherL else rademacherR) * lrWord w := rfl

/-- `lrWord (w₁ ++ w₂) = lrWord w₁ * lrWord w₂`. -/
@[simp, grind =] theorem lrWord_append (w₁ w₂ : List Bool) :
    lrWord (w₁ ++ w₂) = lrWord w₁ * lrWord w₂ := by
  simp [lrWord, List.map_append, List.prod_append]

/-- `lrWord (List.replicate n b) = (if b then rademacherL else rademacherR) ^ n`. -/
@[simp, grind =] theorem lrWord_replicate (n : ℕ) (b : Bool) :
    lrWord (List.replicate n b) = (if b then rademacherL else rademacherR) ^ n := by
  simp [lrWord, List.map_replicate, List.prod_replicate]

/-- Net exponent difference `#(true) - #(false)` of a positive `L`/`R` word `w : List Bool`. -/
def lrExponentDiff (w : List Bool) : ℤ :=
  (w.map fun b : Bool ↦ if b then (1 : ℤ) else -1).sum

/-- Definitional unfolding of `ModularGroup.lrExponentDiff`. -/
theorem lrExponentDiff_def (w : List Bool) :
    lrExponentDiff w = (w.map fun b : Bool ↦ if b then (1 : ℤ) else -1).sum := rfl

/-- `lrExponentDiff [] = 0`. -/
@[simp, grind =] theorem lrExponentDiff_nil : lrExponentDiff [] = 0 := rfl

/-- `lrExponentDiff (b :: w) = (if b then 1 else -1) + lrExponentDiff w`. -/
@[simp, grind =] theorem lrExponentDiff_cons (b : Bool) (w : List Bool) :
    lrExponentDiff (b :: w) = (if b then 1 else -1) + lrExponentDiff w := rfl

/-- `lrExponentDiff (w₁ ++ w₂) = lrExponentDiff w₁ + lrExponentDiff w₂`. -/
@[simp, grind =] theorem lrExponentDiff_append (w₁ w₂ : List Bool) :
    lrExponentDiff (w₁ ++ w₂) = lrExponentDiff w₁ + lrExponentDiff w₂ := by
  simp [lrExponentDiff, List.map_append, List.sum_append]

/-- `lrExponentDiff` equals the signed difference of counts `w.count true - w.count false`. -/
theorem lrExponentDiff_eq_count_sub (w : List Bool) :
    lrExponentDiff w = (w.count true : ℤ) - (w.count false : ℤ) := by
  induction w with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih] <;> omega

private def boolToCoprodPair (b : Bool) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
  (Multiplicative.ofAdd 1, if b then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 2)

private lemma boolToCoprodPair_ne_one (b : Bool) :
    (boolToCoprodPair b).1 ≠ 1 ∧ (boolToCoprodPair b).2 ≠ 1 := by
  cases b
  · exact ⟨ofAdd_one_zmod2_ne_one, ofAdd_two_zmod3_ne_one⟩
  · exact ⟨ofAdd_one_zmod2_ne_one, ofAdd_one_zmod3_ne_one⟩

private lemma psl2zCoprodEquivSU_symm_lrWord (w : List Bool) :
    psl2zCoprodEquivSU.symm (lrWord w) =
      ((w.map boolToCoprodPair).map
        fun p ↦ Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2).prod := by
  induction w with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp [boolToCoprodPair, ih]

/-- Exact evaluation of `rademacherPre` on any positive `L`/`R` word `w : List Bool`. -/
theorem rademacherPre_lrWord (w : List Bool) :
    rademacherPre (lrWord w) = (lrExponentDiff w : ℝ) := by
  rw [rademacherPre_def, psl2zCoprodEquivSU_symm_lrWord,
    Monoid.Coprod.rolliQuasimorphism_alternating_prod _ _ (w.map boolToCoprodPair) (by
      rintro p hp; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp; exact boolToCoprodPair_ne_one b)]
  induction w with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, zero_add, lrExponentDiff_cons, Int.cast_add] at ih ⊢
    rw [ih]
    cases b <;> simp [boolToCoprodPair]

private def listRepeat {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | n + 1 => listRepeat w n ++ w

private lemma lrWord_listRepeat (w : List Bool) (n : ℕ) :
    lrWord (listRepeat w n) = (lrWord w) ^ n := by
  induction n with
  | zero => simp [listRepeat]
  | succ n ih => rw [listRepeat, lrWord_append, ih, pow_succ]

private lemma lrExponentDiff_listRepeat (w : List Bool) (n : ℕ) :
    lrExponentDiff (listRepeat w n) = (n : ℤ) * lrExponentDiff w := by
  induction n with
  | zero => simp [listRepeat]
  | succ n ih => rw [listRepeat, lrExponentDiff_append, ih]; push_cast; ring

/-- Exact power formula `rademacherPre ((lrWord w) ^ n) = n * lrExponentDiff w`. -/
theorem rademacherPre_lrWord_pow (w : List Bool) (n : ℕ) :
    rademacherPre ((lrWord w) ^ n) = (n : ℝ) * (lrExponentDiff w : ℝ) := by
  rw [← lrWord_listRepeat, rademacherPre_lrWord, lrExponentDiff_listRepeat, Int.cast_mul,
    Int.cast_natCast]

/-- Exact evaluation of the homogeneous Rademacher quasimorphism on any positive `L`/`R` word. -/
theorem rademacher_lrWord (w : List Bool) :
    rademacher (lrWord w) = (lrExponentDiff w : ℝ) := by
  refine tendsto_nhds_unique
    (isQuasimorphism_rademacherPre.tendsto_homogenizeQuasimorphism (lrWord w)) ?_
  refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  dsimp only
  rw [rademacherPre_lrWord_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Product `L^{a₁} R^{b₁} ⋯ L^{aₖ} R^{bₖ}` in `PSL(2, ℤ)` attached to a list of exponent pairs
`(aᵢ, bᵢ) : ℕ × ℕ`. -/
def lrPairWord (l : List (ℕ × ℕ)) : PSL(2, ℤ) :=
  (l.map fun p ↦ rademacherL ^ p.1 * rademacherR ^ p.2).prod

/-- Definitional unfolding of `ModularGroup.lrPairWord`. -/
theorem lrPairWord_def (l : List (ℕ × ℕ)) :
    lrPairWord l = (l.map fun p ↦ rademacherL ^ p.1 * rademacherR ^ p.2).prod := rfl

/-- `lrPairWord [] = 1`. -/
@[simp, grind =] theorem lrPairWord_nil : lrPairWord [] = 1 := rfl

/-- `lrPairWord ((a, b) :: l) = rademacherL ^ a * rademacherR ^ b * lrPairWord l`. -/
@[simp, grind =] theorem lrPairWord_cons (a b : ℕ) (l : List (ℕ × ℕ)) :
    lrPairWord ((a, b) :: l) = rademacherL ^ a * rademacherR ^ b * lrPairWord l := rfl

/-- Net exponent difference `∑ᵢ (aᵢ - bᵢ)` of a paired exponent list `l : List (ℕ × ℕ)`. -/
def lrPairExponentDiff (l : List (ℕ × ℕ)) : ℤ :=
  (l.map fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)).sum

/-- Definitional unfolding of `ModularGroup.lrPairExponentDiff`. -/
theorem lrPairExponentDiff_def (l : List (ℕ × ℕ)) :
    lrPairExponentDiff l = (l.map fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)).sum := rfl

/-- `lrPairExponentDiff [] = 0`. -/
@[simp, grind =] theorem lrPairExponentDiff_nil : lrPairExponentDiff [] = 0 := rfl

/-- `lrPairExponentDiff ((a, b) :: l) = (a - b) + lrPairExponentDiff l`. -/
@[simp, grind =] theorem lrPairExponentDiff_cons (a b : ℕ) (l : List (ℕ × ℕ)) :
    lrPairExponentDiff ((a, b) :: l) = ((a : ℤ) - (b : ℤ)) + lrPairExponentDiff l := rfl

private def expandPairList (l : List (ℕ × ℕ)) : List Bool :=
  l.flatMap fun p ↦ List.replicate p.1 true ++ List.replicate p.2 false

private lemma lrWord_expandPairList (l : List (ℕ × ℕ)) :
    lrWord (expandPairList l) = lrPairWord l := by
  induction l with
  | nil => simp [expandPairList]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    change lrWord ((List.replicate a true ++ List.replicate b false) ++ expandPairList rest) =
      rademacherL ^ a * rademacherR ^ b * lrPairWord rest
    rw [lrWord_append, lrWord_append, lrWord_replicate, lrWord_replicate, ih]
    simp

private lemma lrExponentDiff_expandPairList (l : List (ℕ × ℕ)) :
    lrExponentDiff (expandPairList l) = lrPairExponentDiff l := by
  induction l with
  | nil => simp [expandPairList]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    change lrExponentDiff
        ((List.replicate a true ++ List.replicate b false) ++ expandPairList rest) =
      ((a : ℤ) - (b : ℤ)) + lrPairExponentDiff rest
    rw [lrExponentDiff_append, lrExponentDiff_append, ih]
    have ht : lrExponentDiff (List.replicate a true) = (a : ℤ) := by
      simp [lrExponentDiff, List.map_replicate, List.sum_replicate]
    have hf : lrExponentDiff (List.replicate b false) = -(b : ℤ) := by
      simp [lrExponentDiff, List.map_replicate, List.sum_replicate]
    rw [ht, hf]; ring

/-- Exact evaluation of `ModularGroup.rademacher` on `lrPairWord l`. -/
theorem rademacher_lrPairWord (l : List (ℕ × ℕ)) :
    rademacher (lrPairWord l) = (lrPairExponentDiff l : ℝ) := by
  rw [← lrWord_expandPairList, rademacher_lrWord, lrExponentDiff_expandPairList]

end PositiveLRWords

section CyclicallyReducedConjugacy

private lemma zmod2_eq_ofAdd_one_of_ne_one {x : Multiplicative (ZMod 2)} (hx : x ≠ 1) :
    x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx0 : Multiplicative.toAdd x ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective h)
  have hlt : (Multiplicative.toAdd x).val < 2 := ZMod.val_lt _
  have hne0 : (Multiplicative.toAdd x).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hv : (Multiplicative.toAdd x).val = 1 := by omega
  exact Multiplicative.toAdd.injective
    (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 2) hv)

private lemma zmod3_eq_one_or_two_of_ne_one {x : Multiplicative (ZMod 3)} (hx : x ≠ 1) :
    x = Multiplicative.ofAdd (1 : ZMod 3) ∨ x = Multiplicative.ofAdd (2 : ZMod 3) := by
  have hx0 : Multiplicative.toAdd x ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective h)
  have hlt : (Multiplicative.toAdd x).val < 3 := ZMod.val_lt _
  have hne0 : (Multiplicative.toAdd x).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hv : (Multiplicative.toAdd x).val = 1 ∨ (Multiplicative.toAdd x).val = 2 := by omega
  rcases hv with h1 | h2
  · left
    exact Multiplicative.toAdd.injective
      (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 3) h1)
  · right
    exact Multiplicative.toAdd.injective
      (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 3) h2)

private lemma psl2zCoprodEquivSU_alternating_eq_lrWord
    (l : List (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)))
    (hl : ∀ p ∈ l, p.1 ≠ 1 ∧ p.2 ≠ 1) :
    psl2zCoprodEquivSU
        ((l.map fun p ↦ Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2).prod) =
      lrWord (l.map fun p ↦ decide (p.2 = Multiplicative.ofAdd (1 : ZMod 3))) := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    have hp := hl p List.mem_cons_self
    have hrest := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, List.prod_cons, map_mul, hrest, lrWord_cons]
    congr 1
    have hp1 : p.1 = Multiplicative.ofAdd (1 : ZMod 2) := zmod2_eq_ofAdd_one_of_ne_one hp.1
    rcases zmod3_eq_one_or_two_of_ne_one hp.2 with hp2 | hp2
    · rw [hp1, hp2]
      simp [rademacherL_eq_coe_S_mul_coe_S_mul_coe_T, zmod2_val_one_su, zmod3_val_one_su]
    · rw [hp1, hp2]
      have hne : (Multiplicative.ofAdd (2 : ZMod 3)) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
        intro h; cases congrArg Multiplicative.toAdd h
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, psl2zCoprodEquivSU_inl,
        psl2zCoprodEquivSU_inr, toAdd_ofAdd, zmod2_val_one_su, zmod3_val_two_su, pow_one]
      rw [← coe_S_mul_coe_T_inv, rademacherR_eq_coe_S_mul_coe_S_mul_coe_T_inv]

/-- **Cyclically Reduced Conjugacy Theorem for `PSL(2, ℤ)`**: every infinite-order element
`γ : PSL(2, ℤ)` is conjugate to a nonempty positive word `lrWord w` in `L = rademacherL` and
`R = rademacherR`, and its Rademacher value is the integer exponent difference
`lrExponentDiff w`. -/
theorem exists_isConj_lrWord_of_not_isOfFinOrder {γ : PSL(2, ℤ)} (hγ : ¬IsOfFinOrder γ) :
    ∃ w : List Bool, w ≠ [] ∧ IsConj γ (lrWord w) ∧ rademacher γ = (lrExponentDiff w : ℝ) := by
  rcases Monoid.Coprod.exists_isConj_inl_or_inr_or_alternating_prod
      (psl2zCoprodEquivSU.symm γ) with ⟨g₀, hc⟩ | ⟨g₁, hc⟩ | ⟨pairs, hp_ne, hp_cond, hc⟩
  · exfalso
    have hcg : IsConj γ (psl2zCoprodEquivSU (Monoid.Coprod.inl g₀)) := by
      simpa [MulEquiv.apply_symm_apply] using psl2zCoprodEquivSU.toMonoidHom.map_isConj hc
    have hfin : IsOfFinOrder (psl2zCoprodEquivSU (Monoid.Coprod.inl g₀)) := by
      rw [psl2zCoprodEquivSU_inl]
      exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, coe_S_sq⟩).pow
    exact hγ (hcg.symm.isOfFinOrder hfin)
  · exfalso
    have hcg : IsConj γ (psl2zCoprodEquivSU (Monoid.Coprod.inr g₁)) := by
      simpa [MulEquiv.apply_symm_apply] using psl2zCoprodEquivSU.toMonoidHom.map_isConj hc
    have hfin : IsOfFinOrder (psl2zCoprodEquivSU (Monoid.Coprod.inr g₁)) := by
      rw [psl2zCoprodEquivSU_inr]
      exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, coe_S_mul_coe_T_pow_three⟩).pow
    exact hγ (hcg.symm.isOfFinOrder hfin)
  · let w : List Bool := pairs.map fun p ↦ decide (p.2 = Multiplicative.ofAdd (1 : ZMod 3))
    have hcg : IsConj γ (lrWord w) := by
      have hmap := psl2zCoprodEquivSU.toMonoidHom.map_isConj hc
      simpa [MulEquiv.apply_symm_apply, psl2zCoprodEquivSU_alternating_eq_lrWord pairs hp_cond, w]
        using hmap
    exact ⟨w, by simp [w, hp_ne], hcg, (rademacher_eq_of_isConj hcg).trans (rademacher_lrWord w)⟩

private lemma lrPairWord_of_boolList (w : List Bool) :
    lrPairWord (w.map fun b ↦ if b then (1, 0) else (0, 1)) = lrWord w := by
  induction w with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih]

private lemma lrPairExponentDiff_of_boolList (w : List Bool) :
    lrPairExponentDiff (w.map fun b ↦ if b then (1, 0) else (0, 1)) = lrExponentDiff w := by
  induction w with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih]

/-- Paired-exponent form of the Cyclically Reduced Conjugacy Theorem: every infinite-order element
`γ : PSL(2, ℤ)` is conjugate to `L^{a₁} R^{b₁} ⋯ L^{aₖ} R^{bₖ}` with not all `aᵢ, bᵢ` zero, and
`rademacher γ = ∑ᵢ (aᵢ - bᵢ)`. -/
theorem exists_isConj_lrPairWord_of_not_isOfFinOrder {γ : PSL(2, ℤ)} (hγ : ¬IsOfFinOrder γ) :
    ∃ l : List (ℕ × ℕ), (∃ p ∈ l, p.1 ≠ 0 ∨ p.2 ≠ 0) ∧
      IsConj γ (lrPairWord l) ∧ rademacher γ = (lrPairExponentDiff l : ℝ) := by
  obtain ⟨w, hw_ne, hconj, hrad⟩ := exists_isConj_lrWord_of_not_isOfFinOrder hγ
  let l : List (ℕ × ℕ) := w.map fun b ↦ if b then (1, 0) else (0, 1)
  have hnonzero : ∃ p ∈ l, p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    rcases w with _ | ⟨b, t⟩
    · exact (hw_ne rfl).elim
    · refine ⟨if b then (1, 0) else (0, 1), List.mem_map_of_mem List.mem_cons_self, ?_⟩
      cases b <;> simp
  exact ⟨l, hnonzero, (lrPairWord_of_boolList w).symm ▸ hconj,
    (lrPairExponentDiff_of_boolList w).symm ▸ hrad⟩

/-- Complete dichotomy for `ModularGroup.rademacher` on `PSL(2, ℤ)`: finite-order elements map to
`0`, while infinite-order elements are conjugate to a nonempty positive `L`/`R` word with value
equal to the net exponent difference. -/
theorem rademacher_dichotomy (γ : PSL(2, ℤ)) :
    (IsOfFinOrder γ ∧ rademacher γ = 0) ∨
      (¬IsOfFinOrder γ ∧ ∃ w : List Bool, w ≠ [] ∧
        IsConj γ (lrWord w) ∧ rademacher γ = (lrExponentDiff w : ℝ)) := by
  by_cases hγ : IsOfFinOrder γ
  · exact Or.inl ⟨hγ, rademacher_eq_zero_of_isOfFinOrder hγ⟩
  · exact Or.inr ⟨hγ, exists_isConj_lrWord_of_not_isOfFinOrder hγ⟩

end CyclicallyReducedConjugacy

section NontrivialityWitnesses

/-- `rademacher rademacherL = 1`. -/
@[simp, grind =] theorem rademacher_rademacherL : rademacher rademacherL = 1 := by
  simpa using rademacher_lrWord [true]

/-- `rademacher rademacherR = -1`. -/
@[simp, grind =] theorem rademacher_rademacherR : rademacher rademacherR = -1 := by
  simpa using rademacher_lrWord [false]

/-- `rademacher (S : PSL(2, ℤ)) = 0`. -/
@[simp, grind =] theorem rademacher_coe_S : rademacher (S : PSL(2, ℤ)) = 0 :=
  rademacher_eq_zero_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, coe_S_sq⟩)

/-- `rademacher ((S : PSL(2, ℤ)) * rademacherL) = 0`, because `[S] * L = [S] * [T]` has order `3`.
-/
@[simp, grind =] theorem rademacher_coe_S_mul_rademacherL :
    rademacher ((S : PSL(2, ℤ)) * rademacherL) = 0 :=
  rademacher_eq_zero_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, coe_S_mul_coe_T_pow_three⟩)

/-- The homogeneous Rademacher quasimorphism on `PSL(2, ℤ)` is not a group homomorphism. -/
theorem not_forall_rademacher_mul :
    ¬∀ a b : PSL(2, ℤ), rademacher (a * b) = rademacher a + rademacher b := by
  intro h
  have h1 := h (S : PSL(2, ℤ)) rademacherL
  rw [rademacher_coe_S_mul_rademacherL, rademacher_coe_S, rademacher_rademacherL] at h1
  norm_num at h1

/-- Nontriviality witness: `PSL(2, ℤ)` admits a nontrivial homogeneous quasimorphism that is not a
homomorphism. -/
theorem exists_nontrivial_rademacher_witness :
    Nontrivial PSL(2, ℤ) ∧ Group.IsHomogeneousQuasimorphism rademacher ∧
      rademacher ≠ 0 ∧ ¬∀ a b : PSL(2, ℤ), rademacher (a * b) = rademacher a + rademacher b :=
  ⟨⟨(S : PSL(2, ℤ)), 1, fun h ↦ by
      have ho := orderOf_coe_S; rw [h, orderOf_one] at ho; omega⟩,
    isHomogeneousQuasimorphism_rademacher,
    fun h0 ↦ by have h1 := congrFun h0 rademacherL; simp at h1,
    not_forall_rademacher_mul⟩

end NontrivialityWitnesses

end ModularGroup
