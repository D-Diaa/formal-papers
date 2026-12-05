module

public import PaperLib.GroupTheory.BoundedCohomology.Rademacher
public import PaperLib.GroupTheory.Braid.BraidCenter

import Mathlib.Tactic.Group

/-!
# The Modular Quotient of `BraidGroup 3`, Twisted Central Extensions, and Rademacher Quasimorphisms

This module develops the central extension `1 → ℤ → BraidGroup 3 → PSL(2, ℤ) → 1`, the amalgamated
central `ℤ`-extensions `TwistedBraid3 m` of `PSL(2, ℤ)`, and the uniqueness characterization of
Rademacher-type homogeneous quasimorphisms on `TwistedBraid3 m` and `BraidGroup 3`:

1. **Modular quotient of `BraidGroup 3`**: `toPSL2Z : BraidGroup 3 →* PSL(2, ℤ)` sends
   `sigma 0 ↦ rademacherL` and `sigma 1 ↦ rademacherR⁻¹`, maps `halfTwist 3 ↦ (S : PSL(2, ℤ))` and
   `fullTwist 3 ↦ 1`, is surjective, and has kernel `Subgroup.zpowers (fullTwist 3) =
   Subgroup.center (BraidGroup 3)`, inducing `quotientFullTwistEquivPSL2Z` and
   `quotientCenterEquivPSL2Z`. Positive words `posBraid3Word w` lift `ModularGroup.lrWord w` with
   Artin exponent sum `ModularGroup.lrExponentDiff w`.
2. **Amalgamated central `ℤ`-extensions `TwistedBraid3 m`**: quotienting
   `BraidGroup 3 × Multiplicative ℤ` by `twistedRelSubgroup m = zpowers (fullTwist 3, ofAdd (-m))`
   yields `TwistedBraid3 m`, presented by `gen₁ m`, `gen₂ m`, and central `shiftGen m` subject to
   the braid relation and `(gen₁ m * gen₂ m) ^ 3 = shiftGen m ^ m`, fitting into
   `1 → ℤ → TwistedBraid3 m → PSL(2, ℤ) → 1`, with `twistedBraid3OneEquiv : TwistedBraid3 1 ≃*
   BraidGroup 3`.
3. **Rademacher quasimorphism characterization**: via `TwistedBraid3.weight m` and
   `ModularGroup.rademacher_dichotomy`, any shift-equivariant, conjugacy-invariant,
   power-homogeneous `τ : TwistedBraid3 m → ℝ` matching `((m - 1) / 6) * lrExponentDiff w` on
   nonempty `posWord m w` equals `weight m g - (1 / 6) * rademacher (modProj m g)`, which is a
   non-additive homogeneous quasimorphism. At `m = 1` this specializes to `braid3Rademacher`.

## Main declarations

- `TauCeti.BraidGroup.liftBraid3`, `TauCeti.BraidGroup.toPSL2Z`,
  `TauCeti.BraidGroup.toPSL2Z_halfTwist`, `TauCeti.BraidGroup.toPSL2Z_fullTwist`,
  `TauCeti.BraidGroup.toPSL2Z_surjective`, `TauCeti.BraidGroup.ker_toPSL2Z_eq_zpowers_fullTwist`,
  `TauCeti.BraidGroup.ker_toPSL2Z_eq_center`, `TauCeti.BraidGroup.quotientFullTwistEquivPSL2Z`,
  `TauCeti.BraidGroup.quotientCenterEquivPSL2Z`, `TauCeti.BraidGroup.posBraid3Word`,
  `TauCeti.BraidGroup.toPSL2Z_posBraid3Word`, `TauCeti.BraidGroup.exponentSum_posBraid3Word`.
- `TauCeti.BraidGroup.twistedRelSubgroup`, `TauCeti.BraidGroup.TwistedBraid3`,
  `TauCeti.BraidGroup.TwistedBraid3.braidHom`, `TauCeti.BraidGroup.TwistedBraid3.gen₁`,
  `TauCeti.BraidGroup.TwistedBraid3.gen₂`, `TauCeti.BraidGroup.TwistedBraid3.shiftHom`,
  `TauCeti.BraidGroup.TwistedBraid3.shiftGen`, `TauCeti.BraidGroup.TwistedBraid3.modProj`,
  `TauCeti.BraidGroup.TwistedBraid3.lift`, `TauCeti.BraidGroup.TwistedBraid3.hom_ext`,
  `TauCeti.BraidGroup.TwistedBraid3.existsUnique_hom`, `TauCeti.BraidGroup.twistedBraid3OneEquiv`.
- `TauCeti.BraidGroup.TwistedBraid3.weight`, `TauCeti.BraidGroup.TwistedBraid3.posWord`,
  `TauCeti.BraidGroup.TwistedBraid3.eq_weight_sub_sixth_rademacher`,
  `TauCeti.BraidGroup.TwistedBraid3.isHomogeneousQuasimorphism_of_eq_weight_sub_sixth_rademacher`,
  `TauCeti.BraidGroup.TwistedBraid3.not_forall_mul_of_eq_weight_sub_sixth_rademacher`,
  `TauCeti.BraidGroup.braid3Rademacher`, `TauCeti.BraidGroup.eq_braid3Rademacher`.
-/

@[expose] public section

open ModularGroup TauCeti.ModularGroup
open scoped MatrixGroups

namespace TauCeti.BraidGroup

/-! ### 1. The Modular Quotient of `BraidGroup 3` -/

section ModularQuotientBraid3

/-- `Subgroup.zpowers (fullTwist n)` is normal in `BraidGroup n` since `fullTwist n` is central. -/
instance instNormalZpowersFullTwist (n : ℕ) : (Subgroup.zpowers (fullTwist n)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (fullTwist_mem_center n))

/-- Explicit generator factorization `halfTwist 3 = sigma 0 * sigma 1 * sigma 0`. -/
theorem halfTwist_three :
    halfTwist 3 = sigma (0 : Fin (3 - 1)) * sigma (1 : Fin (3 - 1)) * sigma (0 : Fin (3 - 1)) := by
  rw [halfTwist_def, partialHalfTwist_succ, partialHalfTwist_two, descSweep_succ, descSweep_one,
    zero_add, sigmaNat_eq_sigma (by decide), sigmaNat_eq_sigma (by decide), mul_assoc]; rfl

/-- Explicit generator factorization `torusBraid 3 = sigma 0 * sigma 1`. -/
theorem torusBraid_three :
    torusBraid 3 = sigma (0 : Fin (3 - 1)) * sigma (1 : Fin (3 - 1)) := by
  have h : ascSweep 3 0 (3 - 1) = ascSweep 3 0 2 := rfl
  rw [torusBraid_def, h, ascSweep_succ, ascSweep_one, zero_add,
    sigmaNat_eq_sigma (by decide), sigmaNat_eq_sigma (by decide)]; rfl

/-- Universal lift out of `BraidGroup 3` determined by `a, b : G` with `a * b * a = b * a * b`. -/
def liftBraid3 {G : Type*} [Group G] (a b : G) (hab : a * b * a = b * a * b) :
    BraidGroup 3 →* G :=
  lift (fun i : Fin (3 - 1) ↦ if i = 0 then a else b)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · exact hab
      · exact hab.symm
      · simp at h)

@[simp, grind =] theorem liftBraid3_sigma_zero {G : Type*} [Group G] (a b : G)
    (hab : a * b * a = b * a * b) : liftBraid3 a b hab (sigma (0 : Fin (3 - 1))) = a := by
  simp [liftBraid3]

@[simp, grind =] theorem liftBraid3_sigma_one {G : Type*} [Group G] (a b : G)
    (hab : a * b * a = b * a * b) : liftBraid3 a b hab (sigma (1 : Fin (3 - 1))) = b := by
  simp [liftBraid3]

private lemma liftBraid3_fullTwist {G : Type*} [Group G] (a b : G) (hab : a * b * a = b * a * b) :
    liftBraid3 a b hab (fullTwist 3) = (a * b) ^ 3 := by
  rw [← torusBraid_pow_eq_fullTwist 3, map_pow, torusBraid_three, map_mul, liftBraid3_sigma_zero,
    liftBraid3_sigma_one]

private lemma rademacherL_rademacherR_inv_braid :
    rademacherL * rademacherR⁻¹ * rademacherL = (S : PSL(2, ℤ)) ∧
      rademacherR⁻¹ * rademacherL * rademacherR⁻¹ = (S : PSL(2, ℤ)) := by
  set s : PSL(2, ℤ) := (S : PSL(2, ℤ))
  set u : PSL(2, ℤ) := (S : PSL(2, ℤ)) * T
  have hs2 : s * s = 1 := by rw [← sq]; exact coe_S_sq
  have hu3 : u * u * u = 1 := by rw [mul_assoc, ← pow_three]; exact coe_S_mul_coe_T_pow_three
  have hRinv : rademacherR⁻¹ = u * s := by
    rw [rademacherR_eq_coe_S_mul_coe_S_mul_coe_T_inv, mul_inv_rev, inv_inv, coe_S_inv]
  rw [rademacherL_eq_coe_S_mul_coe_S_mul_coe_T, hRinv]
  constructor
  · calc s * u * (u * s) * (s * u) = s * (u * u) * (s * s) * u := by group
      _ = s * (u * u * u) := by rw [hs2, mul_one]; group
      _ = s := by rw [hu3, mul_one]
  · calc u * s * (s * u) * (u * s) = u * (s * s) * (u * u) * s := by group
      _ = (u * u * u) * s := by rw [hs2, mul_one]; group
      _ = s := by rw [hu3, one_mul]

/-- The canonical modular projection `BraidGroup 3 →* PSL(2, ℤ)` sending `sigma 0 ↦ rademacherL`
and `sigma 1 ↦ rademacherR⁻¹`. -/
def toPSL2Z : BraidGroup 3 →* PSL(2, ℤ) :=
  liftBraid3 rademacherL rademacherR⁻¹
    (by exact rademacherL_rademacherR_inv_braid.1.trans rademacherL_rademacherR_inv_braid.2.symm)

/-- Definitional unfolding of `TauCeti.BraidGroup.toPSL2Z`. -/
theorem toPSL2Z_def :
    toPSL2Z = liftBraid3 rademacherL rademacherR⁻¹
      (by
        exact rademacherL_rademacherR_inv_braid.1.trans
          rademacherL_rademacherR_inv_braid.2.symm) := rfl

@[simp, grind =] theorem toPSL2Z_sigma_zero : toPSL2Z (sigma (0 : Fin (3 - 1))) = rademacherL :=
  liftBraid3_sigma_zero ..

@[simp, grind =] theorem toPSL2Z_sigma_one : toPSL2Z (sigma (1 : Fin (3 - 1))) = rademacherR⁻¹ :=
  liftBraid3_sigma_one ..

/-- `toPSL2Z` sends `halfTwist 3` to `(S : PSL(2, ℤ))`. -/
@[simp, grind =] theorem toPSL2Z_halfTwist : toPSL2Z (halfTwist 3) = (S : PSL(2, ℤ)) := by
  rw [halfTwist_three, map_mul, map_mul, toPSL2Z_sigma_zero, toPSL2Z_sigma_one,
    rademacherL_rademacherR_inv_braid.1]

/-- `toPSL2Z` kills the Garside full twist `fullTwist 3`. -/
@[simp, grind =] theorem toPSL2Z_fullTwist : toPSL2Z (fullTwist 3) = 1 := by
  rw [fullTwist_def, map_pow, toPSL2Z_halfTwist, coe_S_sq]

/-- `toPSL2Z` sends `torusBraid 3` to `((T : PSL(2, ℤ)) * S) ^ 2`. -/
@[simp, grind =] theorem toPSL2Z_torusBraid :
    toPSL2Z (torusBraid 3) = ((T : PSL(2, ℤ)) * S) ^ 2 := by
  rw [torusBraid_three, map_mul, toPSL2Z_sigma_zero, toPSL2Z_sigma_one, rademacherL_def,
    rademacherR_def, mul_inv_rev, mul_inv_rev, inv_inv, coe_S_inv, sq]; group

/-- `toPSL2Z` sends `(torusBraid 3)⁻¹` to `(T : PSL(2, ℤ)) * S`. -/
theorem toPSL2Z_torusBraid_inv :
    toPSL2Z (torusBraid 3)⁻¹ = (T : PSL(2, ℤ)) * S := by
  rw [map_inv, toPSL2Z_torusBraid, ← coe_T_mul_coe_S_inv, inv_inv]

/-- Canonical group isomorphism `BraidGroup 3 ⧸ Subgroup.zpowers (fullTwist 3) ≃* PSL(2, ℤ)`. -/
noncomputable def quotientFullTwistEquivPSL2Z :
    BraidGroup 3 ⧸ Subgroup.zpowers (fullTwist 3) ≃* PSL(2, ℤ) :=
  MonoidHom.toMulEquiv
    (QuotientGroup.lift (Subgroup.zpowers (fullTwist 3)) toPSL2Z
      (Subgroup.zpowers_le.mpr toPSL2Z_fullTwist))
    (psl2zLift (QuotientGroup.mk (halfTwist 3)) (QuotientGroup.mk (torusBraid 3)⁻¹)
      (by rw [← QuotientGroup.mk_pow, ← fullTwist_def, QuotientGroup.eq_one_iff]
          exact Subgroup.mem_zpowers _)
      (by rw [← QuotientGroup.mk_pow, inv_pow, torusBraid_pow_eq_fullTwist,
            QuotientGroup.eq_one_iff]
          exact inv_mem (Subgroup.mem_zpowers _)))
    (QuotientGroup.monoidHom_ext _ <| hom_ext fun i ↦ by
      fin_cases i
      · have hL : rademacherL = ((T : PSL(2, ℤ)) * S) * (S : PSL(2, ℤ)) := by
          rw [rademacherL_def, mul_assoc, ← sq, coe_S_sq, mul_one]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply,
          QuotientGroup.lift_mk]
        rw [show (⟨0, by decide⟩ : Fin (3 - 1)) = 0 from rfl, toPSL2Z_sigma_zero, hL, map_mul,
          psl2zLift_coe_T_mul_coe_S, psl2zLift_coe_S, ← QuotientGroup.mk_mul]
        congr 1; rw [torusBraid_three, halfTwist_three]; group
      · have hR : rademacherR⁻¹ = (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) * S) := by
          rw [rademacherR_def, mul_inv_rev, mul_inv_rev, inv_inv, coe_S_inv]
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply,
          QuotientGroup.lift_mk]
        rw [show (⟨1, by decide⟩ : Fin (3 - 1)) = 1 from rfl, toPSL2Z_sigma_one, hR, map_mul,
          psl2zLift_coe_S, psl2zLift_coe_T_mul_coe_S, ← QuotientGroup.mk_mul]
        congr 1
        have hbraid : sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
          sigma_braid (Or.inl rfl)
        rw [halfTwist_three, hbraid, torusBraid_three]; group)
    (MonoidHom.eq_of_eqOn_dense closure_coe_S_coe_T_mul_coe_S <| by
      rintro _ (rfl | rfl) <;> simp)

/-- Definitional unfolding of `quotientFullTwistEquivPSL2Z.toMonoidHom`. -/
theorem quotientFullTwistEquivPSL2Z_def :
    quotientFullTwistEquivPSL2Z.toMonoidHom =
      QuotientGroup.lift (Subgroup.zpowers (fullTwist 3)) toPSL2Z
        (Subgroup.zpowers_le.mpr toPSL2Z_fullTwist) := rfl

@[simp, grind =] theorem quotientFullTwistEquivPSL2Z_mk (b : BraidGroup 3) :
    quotientFullTwistEquivPSL2Z (QuotientGroup.mk b) = toPSL2Z b := rfl

@[simp, grind =] theorem quotientFullTwistEquivPSL2Z_symm_coe_S :
    quotientFullTwistEquivPSL2Z.symm (S : PSL(2, ℤ)) = QuotientGroup.mk (halfTwist 3) := by
  simp [quotientFullTwistEquivPSL2Z]

@[simp, grind =] theorem quotientFullTwistEquivPSL2Z_symm_coe_T_mul_coe_S :
    quotientFullTwistEquivPSL2Z.symm ((T : PSL(2, ℤ)) * S) =
      QuotientGroup.mk (torusBraid 3)⁻¹ := by simp [quotientFullTwistEquivPSL2Z]

@[simp, grind =] theorem quotientFullTwistEquivPSL2Z_symm_rademacherL :
    quotientFullTwistEquivPSL2Z.symm rademacherL = QuotientGroup.mk (sigma (0 : Fin (3 - 1))) :=
  quotientFullTwistEquivPSL2Z.injective (by simp)

@[simp, grind =] theorem quotientFullTwistEquivPSL2Z_symm_rademacherR :
    quotientFullTwistEquivPSL2Z.symm rademacherR =
      QuotientGroup.mk (sigma (1 : Fin (3 - 1)))⁻¹ :=
  quotientFullTwistEquivPSL2Z.injective (by simp)

/-- `toPSL2Z : BraidGroup 3 →* PSL(2, ℤ)` is surjective. -/
theorem toPSL2Z_surjective : Function.Surjective toPSL2Z := fun γ ↦ by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (quotientFullTwistEquivPSL2Z.symm γ)
  exact ⟨b, by rw [← quotientFullTwistEquivPSL2Z_mk, hb, MulEquiv.apply_symm_apply]⟩

/-- The kernel of `toPSL2Z` is `Subgroup.zpowers (fullTwist 3)`. -/
theorem ker_toPSL2Z_eq_zpowers_fullTwist : toPSL2Z.ker = Subgroup.zpowers (fullTwist 3) := by
  ext b
  rw [MonoidHom.mem_ker, ← quotientFullTwistEquivPSL2Z_mk,
    quotientFullTwistEquivPSL2Z.map_eq_one_iff, QuotientGroup.eq_one_iff]

/-- The kernel of `toPSL2Z` equals `Subgroup.center (BraidGroup 3)`. -/
theorem ker_toPSL2Z_eq_center : toPSL2Z.ker = Subgroup.center (BraidGroup 3) :=
  ker_toPSL2Z_eq_zpowers_fullTwist.trans (center_eq_zpowers_fullTwist le_rfl).symm

/-- Canonical central-quotient isomorphism
`BraidGroup 3 ⧸ Subgroup.center (BraidGroup 3) ≃* PSL(2, ℤ)`. -/
noncomputable def quotientCenterEquivPSL2Z :
    BraidGroup 3 ⧸ Subgroup.center (BraidGroup 3) ≃* PSL(2, ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (center_eq_zpowers_fullTwist le_rfl)).trans
    quotientFullTwistEquivPSL2Z

/-- Definitional unfolding of `quotientCenterEquivPSL2Z`. -/
theorem quotientCenterEquivPSL2Z_def :
    quotientCenterEquivPSL2Z =
      (QuotientGroup.quotientMulEquivOfEq (center_eq_zpowers_fullTwist le_rfl)).trans
        quotientFullTwistEquivPSL2Z := rfl

@[simp, grind =] theorem quotientCenterEquivPSL2Z_mk (b : BraidGroup 3) :
    quotientCenterEquivPSL2Z (QuotientGroup.mk b) = toPSL2Z b := rfl

/-- Product in `BraidGroup 3` of a word in `sigma 0` (`true`) and `(sigma 1)⁻¹` (`false`), lifting
positive `L`/`R` words in `PSL(2, ℤ)`. -/
def posBraid3Word (w : List Bool) : BraidGroup 3 :=
  (w.map fun b ↦ if b then sigma (0 : Fin (3 - 1)) else (sigma (1 : Fin (3 - 1)))⁻¹).prod

/-- Definitional unfolding of `posBraid3Word`. -/
theorem posBraid3Word_def (w : List Bool) :
    posBraid3Word w =
      (w.map fun b ↦ if b then sigma (0 : Fin (3 - 1)) else (sigma (1 : Fin (3 - 1)))⁻¹).prod := rfl

@[simp, grind =] theorem posBraid3Word_nil : posBraid3Word [] = 1 := rfl

@[simp, grind =] theorem posBraid3Word_cons (b : Bool) (w : List Bool) :
    posBraid3Word (b :: w) =
      (if b then sigma (0 : Fin (3 - 1)) else (sigma (1 : Fin (3 - 1)))⁻¹) * posBraid3Word w := rfl

@[simp, grind =] theorem posBraid3Word_append (w₁ w₂ : List Bool) :
    posBraid3Word (w₁ ++ w₂) = posBraid3Word w₁ * posBraid3Word w₂ := by
  simp [posBraid3Word, List.map_append, List.prod_append]

/-- `toPSL2Z` maps `posBraid3Word w` to `ModularGroup.lrWord w`. -/
@[simp, grind =] theorem toPSL2Z_posBraid3Word (w : List Bool) :
    toPSL2Z (posBraid3Word w) = lrWord w := by
  induction w with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih]

/-- The Artin exponent sum of `posBraid3Word w` equals `ofAdd (lrExponentDiff w)`. -/
@[simp, grind =] theorem exponentSum_posBraid3Word (w : List Bool) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (posBraid3Word w) =
      Multiplicative.ofAdd (lrExponentDiff w) := by
  induction w with
  | nil => simp [lrExponentDiff_nil]
  | cons b t ih =>
    rw [posBraid3Word_cons, lrExponentDiff_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [map_mul, map_inv, exponentSum_sigma, ih, ← ofAdd_neg, ← ofAdd_add]
    · simp only [↓reduceIte]
      rw [map_mul, exponentSum_sigma, ih, ← ofAdd_add]

end ModularQuotientBraid3

/-! ### 2. Amalgamated Central `ℤ`-Extensions `TwistedBraid3 m` -/

section TwistedBraid3Def

/-- The central amalgamating subgroup `⟨(fullTwist 3, ofAdd (-m))⟩` in
`BraidGroup 3 × Multiplicative ℤ`. -/
def twistedRelSubgroup (m : ℤ) : Subgroup (BraidGroup 3 × Multiplicative ℤ) :=
  Subgroup.zpowers (fullTwist 3, Multiplicative.ofAdd (-m))

/-- Definitional unfolding of `twistedRelSubgroup`. -/
theorem twistedRelSubgroup_def (m : ℤ) :
    twistedRelSubgroup m = Subgroup.zpowers (fullTwist 3, Multiplicative.ofAdd (-m)) := rfl

/-- `twistedRelSubgroup m` is normal in `BraidGroup 3 × Multiplicative ℤ`. -/
instance instNormalTwistedRelSubgroup (m : ℤ) : (twistedRelSubgroup m).Normal :=
  Subgroup.normal_of_le_center <| Subgroup.zpowers_le.mpr <|
    Subgroup.mem_center_iff.mpr fun ⟨b, _⟩ ↦
      Prod.ext (commute_fullTwist 3 b).symm.eq (mul_comm _ _)

/-- The amalgamated central `ℤ`-extension
`(BraidGroup 3 × Multiplicative ℤ) ⧸ Subgroup.zpowers (fullTwist 3, ofAdd (-m))` of `PSL(2, ℤ)`. -/
abbrev TwistedBraid3 (m : ℤ) : Type :=
  (BraidGroup 3 × Multiplicative ℤ) ⧸ twistedRelSubgroup m

namespace TwistedBraid3

/-- Canonical homomorphism `BraidGroup 3 →* TwistedBraid3 m` sending `b` to `[(b, 1)]`. -/
def braidHom (m : ℤ) : BraidGroup 3 →* TwistedBraid3 m :=
  (QuotientGroup.mk' (twistedRelSubgroup m)).comp (MonoidHom.inl (BraidGroup 3) (Multiplicative ℤ))

/-- Definitional unfolding of `TwistedBraid3.braidHom`. -/
theorem braidHom_def (m : ℤ) (b : BraidGroup 3) :
    braidHom m b = QuotientGroup.mk (b, (1 : Multiplicative ℤ)) := rfl

/-- First braid generator `gen₁ m = [(sigma 0, 1)]` of `TwistedBraid3 m`. -/
def gen₁ (m : ℤ) : TwistedBraid3 m := braidHom m (sigma (0 : Fin (3 - 1)))

/-- Definitional unfolding of `TwistedBraid3.gen₁`. -/
theorem gen₁_def (m : ℤ) : gen₁ m = braidHom m (sigma (0 : Fin (3 - 1))) := rfl

/-- Second braid generator `gen₂ m = [(sigma 1, 1)]` of `TwistedBraid3 m`. -/
def gen₂ (m : ℤ) : TwistedBraid3 m := braidHom m (sigma (1 : Fin (3 - 1)))

/-- Definitional unfolding of `TwistedBraid3.gen₂`. -/
theorem gen₂_def (m : ℤ) : gen₂ m = braidHom m (sigma (1 : Fin (3 - 1))) := rfl

/-- Canonical central inclusion `Multiplicative ℤ →* TwistedBraid3 m` sending `k` to `[(1, k)]`. -/
def shiftHom (m : ℤ) : Multiplicative ℤ →* TwistedBraid3 m :=
  (QuotientGroup.mk' (twistedRelSubgroup m)).comp (MonoidHom.inr (BraidGroup 3) (Multiplicative ℤ))

/-- Definitional unfolding of `TwistedBraid3.shiftHom`. -/
theorem shiftHom_def (m : ℤ) (k : Multiplicative ℤ) :
    shiftHom m k = QuotientGroup.mk ((1 : BraidGroup 3), k) := rfl

/-- Central shift generator `shiftGen m = [(1, ofAdd 1)]` of `TwistedBraid3 m`. -/
def shiftGen (m : ℤ) : TwistedBraid3 m := shiftHom m (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `TwistedBraid3.shiftGen`. -/
theorem shiftGen_def (m : ℤ) : shiftGen m = shiftHom m (Multiplicative.ofAdd 1) := rfl

@[simp, grind =] theorem shiftHom_ofAdd (m k : ℤ) :
    shiftHom m (Multiplicative.ofAdd k) = shiftGen m ^ k := by
  rw [shiftGen_def, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The braid relation `gen₁ m * gen₂ m * gen₁ m = gen₂ m * gen₁ m * gen₂ m` in `TwistedBraid3 m`.
-/
theorem gen₁_mul_gen₂_mul_gen₁ (m : ℤ) :
    gen₁ m * gen₂ m * gen₁ m = gen₂ m * gen₁ m * gen₂ m := by
  rw [gen₁_def, gen₂_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg (braidHom m) (sigma_braid (Or.inl rfl))

/-- Inside `TwistedBraid3 m`, `braidHom m (fullTwist 3) = shiftGen m ^ m`. -/
theorem braidHom_fullTwist (m : ℤ) : braidHom m (fullTwist 3) = shiftGen m ^ m := by
  rw [← shiftHom_ofAdd, braidHom_def, shiftHom_def, QuotientGroup.eq]
  exact Subgroup.mem_zpowers_iff.mpr ⟨-1, Prod.ext (by simp) (by simp [← ofAdd_neg])⟩

/-- The amalgamating power relation `(gen₁ m * gen₂ m) ^ 3 = shiftGen m ^ m`. -/
theorem gen₁_mul_gen₂_pow_three (m : ℤ) : (gen₁ m * gen₂ m) ^ 3 = shiftGen m ^ m := by
  rw [gen₁_def, gen₂_def, ← map_mul, ← torusBraid_three, ← map_pow, torusBraid_pow_eq_fullTwist,
    braidHom_fullTwist]

/-- `shiftGen m` lies in the center of `TwistedBraid3 m`. -/
theorem shiftGen_mem_center (m : ℤ) : shiftGen m ∈ Subgroup.center (TwistedBraid3 m) := by
  rw [Subgroup.mem_center_iff]
  intro g
  induction g using QuotientGroup.induction_on with
  | H p =>
    rcases p with ⟨b, k⟩
    rw [shiftGen_def, shiftHom_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg QuotientGroup.mk (Prod.ext (by simp) (mul_comm _ _))

/-- `shiftHom m : Multiplicative ℤ →* TwistedBraid3 m` is injective for every `m : ℤ`. -/
theorem shiftHom_injective (m : ℤ) : Function.Injective (shiftHom m) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  rw [shiftHom_def, QuotientGroup.eq_one_iff, twistedRelSubgroup_def, Subgroup.mem_zpowers_iff]
    at hk
  obtain ⟨r, hr⟩ := hk
  have hr0 : r = 0 := by
    by_contra hne; exact fullTwist_zpow_ne_one (by decide : 2 ≤ 3) hne (congrArg Prod.fst hr)
  subst hr0
  simpa using (congrArg Prod.snd hr).symm

/-- Nonzero integer powers of `shiftGen m` are nontrivial in `TwistedBraid3 m`. -/
theorem shiftGen_zpow_ne_one (m : ℤ) {k : ℤ} (hk : k ≠ 0) : shiftGen m ^ k ≠ 1 := fun h ↦ by
  rw [← shiftHom_ofAdd] at h
  exact hk (congrArg Multiplicative.toAdd (shiftHom_injective m (h.trans (map_one _).symm)))

/-- `TwistedBraid3 m` is nontrivial for every `m : ℤ`. -/
instance instNontrivial (m : ℤ) : Nontrivial (TwistedBraid3 m) :=
  ⟨⟨shiftGen m, 1, by simpa using shiftGen_zpow_ne_one m (one_ne_zero : (1 : ℤ) ≠ 0)⟩⟩

/-- Canonical modular projection `TwistedBraid3 m →* PSL(2, ℤ)` induced by `(b, k) ↦ toPSL2Z b`. -/
def modProj (m : ℤ) : TwistedBraid3 m →* PSL(2, ℤ) :=
  QuotientGroup.lift (twistedRelSubgroup m)
    (toPSL2Z.comp (MonoidHom.fst (BraidGroup 3) (Multiplicative ℤ)))
    (Subgroup.zpowers_le.mpr (by simp))

/-- Definitional unfolding of `TwistedBraid3.modProj`. -/
theorem modProj_def (m : ℤ) :
    modProj m = QuotientGroup.lift (twistedRelSubgroup m)
      (toPSL2Z.comp (MonoidHom.fst (BraidGroup 3) (Multiplicative ℤ)))
      (Subgroup.zpowers_le.mpr (by simp)) := rfl

@[simp, grind =] theorem modProj_mk (m : ℤ) (b : BraidGroup 3) (k : Multiplicative ℤ) :
    modProj m (QuotientGroup.mk (b, k)) = toPSL2Z b := rfl

@[simp, grind =] theorem modProj_braidHom (m : ℤ) (b : BraidGroup 3) :
    modProj m (braidHom m b) = toPSL2Z b := rfl

@[simp, grind =] theorem modProj_gen₁ (m : ℤ) : modProj m (gen₁ m) = rademacherL :=
  toPSL2Z_sigma_zero

@[simp, grind =] theorem modProj_gen₂ (m : ℤ) : modProj m (gen₂ m) = rademacherR⁻¹ :=
  toPSL2Z_sigma_one

@[simp, grind =] theorem modProj_shiftHom (m : ℤ) (k : Multiplicative ℤ) :
    modProj m (shiftHom m k) = 1 := map_one toPSL2Z

@[simp, grind =] theorem modProj_shiftGen (m : ℤ) : modProj m (shiftGen m) = 1 := map_one toPSL2Z

/-- `modProj m : TwistedBraid3 m →* PSL(2, ℤ)` is surjective for every `m : ℤ`. -/
theorem modProj_surjective (m : ℤ) : Function.Surjective (modProj m) := fun γ ↦
  let ⟨b, hb⟩ := toPSL2Z_surjective γ; ⟨braidHom m b, hb⟩

/-- Exactness of `1 → ℤ → TwistedBraid3 m → PSL(2, ℤ) → 1`: `(modProj m).ker = (shiftHom m).range`.
-/
theorem ker_modProj_eq_range_shiftHom (m : ℤ) : (modProj m).ker = (shiftHom m).range := by
  ext g
  induction g using QuotientGroup.induction_on with
  | H p =>
    rcases p with ⟨b, k⟩
    constructor
    · intro hg
      rw [MonoidHom.mem_ker, modProj_mk, ← MonoidHom.mem_ker, ker_toPSL2Z_eq_zpowers_fullTwist,
        Subgroup.mem_zpowers_iff] at hg
      obtain ⟨r, rfl⟩ := hg
      refine ⟨k * Multiplicative.ofAdd (r * m), ?_⟩
      rw [shiftHom_def, QuotientGroup.eq]
      refine Subgroup.mem_zpowers_iff.mpr ⟨r, Prod.ext ?_ ?_⟩
      · exact ((MonoidHom.fst (BraidGroup 3) (Multiplicative ℤ)).map_zpow _ r).trans (by simp)
      · refine ((MonoidHom.snd (BraidGroup 3) (Multiplicative ℤ)).map_zpow _ r).trans ?_
        apply Multiplicative.toAdd.injective
        simp only [MonoidHom.coe_snd, Prod.snd_mul, Prod.snd_inv, toAdd_zpow, toAdd_mul, toAdd_inv,
          toAdd_ofAdd, smul_eq_mul]
        change r * -m = -(Multiplicative.toAdd k + r * m) + Multiplicative.toAdd k
        ring
    · rintro ⟨l, hl⟩; rw [MonoidHom.mem_ker, ← hl, modProj_shiftHom]

private lemma liftBraid3_commute_zpow {G : Type*} [Group G] {a b z : G}
    (hab : a * b * a = b * a * b) (hza : z * a = a * z) (hzb : z * b = b * z)
    (x : BraidGroup 3) (k : ℤ) : Commute (liftBraid3 a b hab x) (z ^ k) := by
  have hcomm_z : Commute (liftBraid3 a b hab x) z := by
    induction x using sigma_induction_on with
    | sigma i =>
      fin_cases i
      · change Commute (liftBraid3 a b hab (sigma (0 : Fin (3 - 1)))) z
        rw [liftBraid3_sigma_zero]; exact hza.symm
      · change Commute (liftBraid3 a b hab (sigma (1 : Fin (3 - 1)))) z
        rw [liftBraid3_sigma_one]; exact hzb.symm
    | one => simp
    | mul _ _ hu hv => rw [map_mul]; exact hu.mul_left hv
    | inv _ hu => rw [map_inv]; exact hu.inv_left
  exact hcomm_z.zpow_right k

/-- Universal lifting property of `TwistedBraid3 m`: any triple `(a, b, z)` in `G` satisfying
`a * b * a = b * a * b`, `z * a = a * z`, `z * b = b * z`, and `(a * b) ^ 3 = z ^ m` induces a
homomorphism `TwistedBraid3 m →* G` sending `gen₁ m ↦ a`, `gen₂ m ↦ b`, and `shiftGen m ↦ z`. -/
def lift {G : Type*} [Group G] (m : ℤ) (a b z : G) (hab : a * b * a = b * a * b)
    (hza : z * a = a * z) (hzb : z * b = b * z) (hpow : (a * b) ^ 3 = z ^ m) :
    TwistedBraid3 m →* G :=
  QuotientGroup.lift (twistedRelSubgroup m)
    { toFun := fun p ↦ liftBraid3 a b hab p.1 * z ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, zpow_add, mul_assoc]
        congr 1
        rw [← mul_assoc (z ^ Multiplicative.toAdd p.2),
          ← (liftBraid3_commute_zpow hab hza hzb q.1 (Multiplicative.toAdd p.2)).eq, mul_assoc] }
    (by
      rw [twistedRelSubgroup_def]; refine Subgroup.zpowers_le.mpr ?_
      change liftBraid3 a b hab (fullTwist 3) *
        z ^ Multiplicative.toAdd (Multiplicative.ofAdd (-m)) = 1
      rw [liftBraid3_fullTwist, hpow, toAdd_ofAdd, zpow_neg, mul_inv_cancel])

@[simp, grind =] theorem lift_gen₁ {G : Type*} [Group G] (m : ℤ) (a b z : G)
    (hab : a * b * a = b * a * b) (hza : z * a = a * z) (hzb : z * b = b * z)
    (hpow : (a * b) ^ 3 = z ^ m) : lift m a b z hab hza hzb hpow (gen₁ m) = a := by
  rw [lift, gen₁_def, braidHom_def, QuotientGroup.lift_mk]; simp

@[simp, grind =] theorem lift_gen₂ {G : Type*} [Group G] (m : ℤ) (a b z : G)
    (hab : a * b * a = b * a * b) (hza : z * a = a * z) (hzb : z * b = b * z)
    (hpow : (a * b) ^ 3 = z ^ m) : lift m a b z hab hza hzb hpow (gen₂ m) = b := by
  rw [lift, gen₂_def, braidHom_def, QuotientGroup.lift_mk]; simp

@[simp, grind =] theorem lift_shiftGen {G : Type*} [Group G] (m : ℤ) (a b z : G)
    (hab : a * b * a = b * a * b) (hza : z * a = a * z) (hzb : z * b = b * z)
    (hpow : (a * b) ^ 3 = z ^ m) : lift m a b z hab hza hzb hpow (shiftGen m) = z := by
  rw [lift, shiftGen_def, shiftHom_def, QuotientGroup.lift_mk]; simp

/-- Homomorphism extensionality on `TwistedBraid3 m` on `gen₁ m`, `gen₂ m`, and `shiftGen m`. -/
theorem hom_ext {G : Type*} [Group G] {m : ℤ} {f g : TwistedBraid3 m →* G}
    (h₁ : f (gen₁ m) = g (gen₁ m)) (h₂ : f (gen₂ m) = g (gen₂ m))
    (hz : f (shiftGen m) = g (shiftGen m)) : f = g := by
  have hB : f.comp (braidHom m) = g.comp (braidHom m) :=
    BraidGroup.hom_ext fun i ↦ by fin_cases i <;> assumption
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun ⟨b, k⟩ ↦ ?_)
  have hmk : QuotientGroup.mk (s := twistedRelSubgroup m) (b, k) =
      braidHom m b * shiftGen m ^ Multiplicative.toAdd k := by
    rw [← shiftHom_ofAdd, ofAdd_toAdd, braidHom_def, shiftHom_def, ← QuotientGroup.mk_mul]
    exact congrArg QuotientGroup.mk (Prod.ext (mul_one b).symm (one_mul k).symm)
  change f (QuotientGroup.mk (b, k)) = g (QuotientGroup.mk (b, k))
  rw [hmk, map_mul, map_mul, map_zpow, map_zpow, hz]
  exact congrArg (· * g (shiftGen m) ^ Multiplicative.toAdd k) (DFunLike.congr_fun hB b)

/-- Existence and uniqueness of a homomorphism `TwistedBraid3 m →* G` on the three generators. -/
theorem existsUnique_hom {G : Type*} [Group G] (m : ℤ) (a b z : G) (hab : a * b * a = b * a * b)
    (hza : z * a = a * z) (hzb : z * b = b * z) (hpow : (a * b) ^ 3 = z ^ m) :
    ∃! φ : TwistedBraid3 m →* G, φ (gen₁ m) = a ∧ φ (gen₂ m) = b ∧ φ (shiftGen m) = z :=
  ⟨lift m a b z hab hza hzb hpow, ⟨lift_gen₁ .., lift_gen₂ .., lift_shiftGen ..⟩,
    fun _ ⟨h₁, h₂, hz⟩ ↦ hom_ext (h₁.trans (lift_gen₁ ..).symm) (h₂.trans (lift_gen₂ ..).symm)
      (hz.trans (lift_shiftGen ..).symm)⟩

end TwistedBraid3

/-- Canonical group isomorphism `TwistedBraid3 1 ≃* BraidGroup 3` identifying `gen₁ 1 ↦ sigma 0`,
`gen₂ 1 ↦ sigma 1`, and `shiftGen 1 ↦ fullTwist 3`. -/
def twistedBraid3OneEquiv : TwistedBraid3 1 ≃* BraidGroup 3 :=
  MonoidHom.toMulEquiv
    (TwistedBraid3.lift 1 (sigma (0 : Fin (3 - 1))) (sigma (1 : Fin (3 - 1))) (fullTwist 3)
      (sigma_braid (Or.inl rfl)) (commute_fullTwist 3 _).eq (commute_fullTwist 3 _).eq
      (by rw [← torusBraid_three, torusBraid_pow_eq_fullTwist, zpow_one]))
    (TwistedBraid3.braidHom 1)
    (TwistedBraid3.hom_ext (by simp [← TwistedBraid3.gen₁_def])
      (by simp [← TwistedBraid3.gen₂_def]) (by simp [TwistedBraid3.braidHom_fullTwist]))
    (BraidGroup.hom_ext fun i ↦ by
      fin_cases i
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [show (⟨0, by decide⟩ : Fin (3 - 1)) = 0 from rfl, ← TwistedBraid3.gen₁_def,
          TwistedBraid3.lift_gen₁]
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [show (⟨1, by decide⟩ : Fin (3 - 1)) = 1 from rfl, ← TwistedBraid3.gen₂_def,
          TwistedBraid3.lift_gen₂])

/-- Definitional unfolding of `twistedBraid3OneEquiv.toMonoidHom`. -/
theorem twistedBraid3OneEquiv_def :
    twistedBraid3OneEquiv.toMonoidHom =
      TwistedBraid3.lift 1 (sigma (0 : Fin (3 - 1))) (sigma (1 : Fin (3 - 1))) (fullTwist 3)
        (sigma_braid (Or.inl rfl)) (commute_fullTwist 3 _).eq (commute_fullTwist 3 _).eq
        (by rw [← torusBraid_three, torusBraid_pow_eq_fullTwist, zpow_one]) := rfl

@[simp, grind =] theorem twistedBraid3OneEquiv_gen₁ :
    twistedBraid3OneEquiv (TwistedBraid3.gen₁ 1) = sigma (0 : Fin (3 - 1)) := by
  simp [twistedBraid3OneEquiv]

@[simp, grind =] theorem twistedBraid3OneEquiv_gen₂ :
    twistedBraid3OneEquiv (TwistedBraid3.gen₂ 1) = sigma (1 : Fin (3 - 1)) := by
  simp [twistedBraid3OneEquiv]

@[simp, grind =] theorem twistedBraid3OneEquiv_shiftGen :
    twistedBraid3OneEquiv (TwistedBraid3.shiftGen 1) = fullTwist 3 := by
  simp [twistedBraid3OneEquiv]

@[simp, grind =] theorem twistedBraid3OneEquiv_symm_apply (b : BraidGroup 3) :
    twistedBraid3OneEquiv.symm b = TwistedBraid3.braidHom 1 b := rfl

/-- `twistedBraid3OneEquiv` intertwines `TwistedBraid3.modProj 1` with `toPSL2Z`. -/
theorem toPSL2Z_twistedBraid3OneEquiv (g : TwistedBraid3 1) :
    toPSL2Z (twistedBraid3OneEquiv g) = TwistedBraid3.modProj 1 g :=
  DFunLike.congr_fun
    (TwistedBraid3.hom_ext (by simp) (by simp) (by simp) :
      toPSL2Z.comp twistedBraid3OneEquiv.toMonoidHom = TwistedBraid3.modProj 1) g

end TwistedBraid3Def

/-! ### 3. Weight Homomorphism, Positive Words, and Rademacher Characterization -/

namespace TwistedBraid3

section WeightAndRademacher

/-- Multiplicative real-valued weight homomorphism `TwistedBraid3 m →* Multiplicative ℝ` sending
`gen₁ m, gen₂ m ↦ ofAdd (m / 6)` and `shiftGen m ↦ ofAdd 1`. -/
noncomputable def weightHom (m : ℤ) : TwistedBraid3 m →* Multiplicative ℝ :=
  lift m (Multiplicative.ofAdd ((m : ℝ) / 6)) (Multiplicative.ofAdd ((m : ℝ) / 6))
    (Multiplicative.ofAdd (1 : ℝ)) rfl (mul_comm _ _) (mul_comm _ _)
    (Multiplicative.toAdd.injective <| by
      simp only [toAdd_pow, toAdd_mul, toAdd_ofAdd, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul, mul_one]
      ring)

/-- The additive weight homomorphism `weight m : TwistedBraid3 m → ℝ` sending
`gen₁ m, gen₂ m ↦ m / 6` and `shiftGen m ↦ 1`. -/
noncomputable def weight (m : ℤ) (g : TwistedBraid3 m) : ℝ := Multiplicative.toAdd (weightHom m g)

/-- Definitional unfolding of `TwistedBraid3.weight`. -/
theorem weight_def (m : ℤ) (g : TwistedBraid3 m) :
    weight m g = Multiplicative.toAdd (weightHom m g) := rfl

@[simp, grind =] theorem weight_mul (m : ℤ) (x y : TwistedBraid3 m) :
    weight m (x * y) = weight m x + weight m y := by rw [weight_def, map_mul, toAdd_mul]; rfl

@[simp, grind =] theorem weight_one (m : ℤ) : weight m 1 = 0 := by
  rw [weight_def, map_one, toAdd_one]

@[simp, grind =] theorem weight_inv (m : ℤ) (x : TwistedBraid3 m) : weight m x⁻¹ = -weight m x := by
  rw [weight_def, map_inv, toAdd_inv]; rfl

@[simp, grind =] theorem weight_pow (m : ℤ) (x : TwistedBraid3 m) (n : ℕ) :
    weight m (x ^ n) = (n : ℝ) * weight m x := by
  rw [weight_def, map_pow, toAdd_pow, nsmul_eq_mul]; rfl

@[simp, grind =] theorem weight_zpow (m : ℤ) (x : TwistedBraid3 m) (k : ℤ) :
    weight m (x ^ k) = (k : ℝ) * weight m x := by
  rw [weight_def, map_zpow, toAdd_zpow, zsmul_eq_mul]; rfl

/-- `TwistedBraid3.weight m` is invariant under conjugation. -/
theorem weight_conj (m : ℤ) (x g : TwistedBraid3 m) : weight m (x * g * x⁻¹) = weight m g := by simp

@[simp, grind =] theorem weight_gen₁ (m : ℤ) : weight m (gen₁ m) = (m : ℝ) / 6 := by
  rw [weight_def, weightHom, lift_gen₁, toAdd_ofAdd]

@[simp, grind =] theorem weight_gen₂ (m : ℤ) : weight m (gen₂ m) = (m : ℝ) / 6 := by
  rw [weight_def, weightHom, lift_gen₂, toAdd_ofAdd]

@[simp, grind =] theorem weight_shiftGen (m : ℤ) : weight m (shiftGen m) = 1 := by
  rw [weight_def, weightHom, lift_shiftGen, toAdd_ofAdd]

/-- On `braidHom m b`, `weight m` equals `(m / 6)` times the Artin exponent sum of `b`. -/
theorem weight_braidHom (m : ℤ) (b : BraidGroup 3) :
    weight m (braidHom m b) =
      ((m : ℝ) / 6) *
        ((Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : ℤ) : ℝ) := by
  induction b using sigma_induction_on with
  | sigma i =>
    fin_cases i
    · change weight m (gen₁ m) =
        ((m : ℝ) / 6) * ((Multiplicative.toAdd (ArtinGroup.exponentSum _ (sigma 0)) : ℤ) : ℝ)
      rw [weight_gen₁, exponentSum_sigma, toAdd_ofAdd, Int.cast_one, mul_one]
    · change weight m (gen₂ m) =
        ((m : ℝ) / 6) * ((Multiplicative.toAdd (ArtinGroup.exponentSum _ (sigma 1)) : ℤ) : ℝ)
      rw [weight_gen₂, exponentSum_sigma, toAdd_ofAdd, Int.cast_one, mul_one]
  | one => simp
  | mul _ _ hu hv => rw [map_mul, weight_mul, hu, hv, map_mul, toAdd_mul, Int.cast_add, mul_add]
  | inv _ hu => rw [map_inv, weight_inv, hu, map_inv, toAdd_inv, Int.cast_neg, mul_neg]

/-- Product in `TwistedBraid3 m` of a positive `L`/`R` lift word (`true ↦ gen₁ m`,
`false ↦ (gen₂ m)⁻¹`). -/
def posWord (m : ℤ) (w : List Bool) : TwistedBraid3 m :=
  (w.map fun b ↦ if b then gen₁ m else (gen₂ m)⁻¹).prod

/-- Definitional unfolding of `TwistedBraid3.posWord`. -/
theorem posWord_def (m : ℤ) (w : List Bool) :
    posWord m w = (w.map fun b ↦ if b then gen₁ m else (gen₂ m)⁻¹).prod := rfl

@[simp, grind =] theorem posWord_nil (m : ℤ) : posWord m [] = 1 := rfl

@[simp, grind =] theorem posWord_cons (m : ℤ) (b : Bool) (w : List Bool) :
    posWord m (b :: w) = (if b then gen₁ m else (gen₂ m)⁻¹) * posWord m w := rfl

@[simp, grind =] theorem posWord_append (m : ℤ) (w₁ w₂ : List Bool) :
    posWord m (w₁ ++ w₂) = posWord m w₁ * posWord m w₂ := by
  simp [posWord, List.map_append, List.prod_append]

/-- `posWord m w` equals `braidHom m (posBraid3Word w)`. -/
theorem posWord_eq_braidHom_posBraid3Word (m : ℤ) (w : List Bool) :
    posWord m w = braidHom m (posBraid3Word w) := by
  induction w with
  | nil => simp
  | cons b _ ih => cases b <;> simp [ih, gen₁_def, gen₂_def]

@[simp, grind =] theorem modProj_posWord (m : ℤ) (w : List Bool) :
    modProj m (posWord m w) = lrWord w := by
  rw [posWord_eq_braidHom_posBraid3Word, modProj_braidHom, toPSL2Z_posBraid3Word]

@[simp, grind =] theorem weight_posWord (m : ℤ) (w : List Bool) :
    weight m (posWord m w) = ((m : ℝ) / 6) * (lrExponentDiff w : ℝ) := by
  rw [posWord_eq_braidHom_posBraid3Word, weight_braidHom, exponentSum_posBraid3Word, toAdd_ofAdd]

private lemma map_mul_shiftGen_zpow {m : ℤ} {τ : TwistedBraid3 m → ℝ}
    (hshift : ∀ g : TwistedBraid3 m, τ (g * shiftGen m) = τ g + 1)
    (g : TwistedBraid3 m) (k : ℤ) : τ (g * shiftGen m ^ k) = τ g + (k : ℝ) := by
  have hnat : ∀ (x : TwistedBraid3 m) (n : ℕ), τ (x * shiftGen m ^ n) = τ x + (n : ℝ) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, hshift, ih, Nat.cast_succ]; ring
  cases k with
  | ofNat n => simpa using hnat g n
  | negSucc n =>
    have h := hnat (g * (shiftGen m ^ (n + 1))⁻¹) (n + 1)
    rw [mul_assoc, inv_mul_cancel, mul_one] at h
    rw [zpow_negSucc, Int.cast_negSucc]; push_cast at h ⊢; linarith

/-- **Rademacher Quasimorphism Characterization on `TwistedBraid3 m`**: any shift-equivariant,
conjugacy-invariant, natural-power homogeneous `τ : TwistedBraid3 m → ℝ` matching
`((m - 1) / 6) * lrExponentDiff w` on every nonempty `posWord m w` equals
`weight m g - (1 / 6) * rademacher (modProj m g)`. -/
theorem eq_weight_sub_sixth_rademacher {m : ℤ} {τ : TwistedBraid3 m → ℝ}
    (hshift : ∀ g : TwistedBraid3 m, τ (g * shiftGen m) = τ g + 1)
    (hconj : ∀ x g : TwistedBraid3 m, τ (x * g * x⁻¹) = τ g)
    (hpow : ∀ (g : TwistedBraid3 m) (n : ℕ), τ (g ^ n) = (n : ℝ) * τ g)
    (hpos : ∀ w : List Bool, w ≠ [] →
      τ (posWord m w) = (((m : ℝ) - 1) / 6) * (lrExponentDiff w : ℝ)) :
    ∀ g : TwistedBraid3 m, τ g = weight m g - (1 / 6 : ℝ) * rademacher (modProj m g) := by
  intro g
  have h1 : τ 1 = 0 := by simpa using hpow 1 0
  rcases rademacher_dichotomy (modProj m g) with ⟨hfin, hrad0⟩ | ⟨_, w, hw_ne, hc, hradw⟩
  · obtain ⟨d, hd_pos, hd⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hker : g ^ d ∈ (modProj m).ker := by rw [MonoidHom.mem_ker, map_pow, hd]
    rw [ker_modProj_eq_range_shiftHom] at hker
    obtain ⟨k, hk⟩ := hker
    have hgd : g ^ d = shiftGen m ^ Multiplicative.toAdd k := by
      rw [← hk, ← shiftHom_ofAdd, ofAdd_toAdd]
    have hτd : (d : ℝ) * τ g = ((Multiplicative.toAdd k : ℤ) : ℝ) := by
      rw [← hpow g d, hgd, ← one_mul (shiftGen m ^ _), map_mul_shiftGen_zpow hshift, h1, zero_add]
    have hwd : (d : ℝ) * weight m g = ((Multiplicative.toAdd k : ℤ) : ℝ) := by
      rw [← weight_pow m g d, hgd, weight_zpow, weight_shiftGen, mul_one]
    rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') (hτd.trans hwd.symm), hrad0, mul_zero,
      sub_zero]
  · obtain ⟨c, hc⟩ := isConj_iff.mp hc
    obtain ⟨x, hx⟩ := modProj_surjective m c
    have hker : (posWord m w)⁻¹ * (x * g * x⁻¹) ∈ (modProj m).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, modProj_posWord, hx, hc,
        inv_mul_cancel]
    rw [ker_modProj_eq_range_shiftHom] at hker
    obtain ⟨k, hk⟩ := hker
    have hconj_eq : x * g * x⁻¹ = posWord m w * shiftGen m ^ Multiplicative.toAdd k := by
      simpa only [mul_inv_cancel_left, ← shiftHom_ofAdd, ofAdd_toAdd] using
        congrArg (posWord m w * ·) hk.symm
    have hτg : τ g = (((m : ℝ) - 1) / 6) * (lrExponentDiff w : ℝ) +
        ((Multiplicative.toAdd k : ℤ) : ℝ) := by
      rw [← hconj x g, hconj_eq, map_mul_shiftGen_zpow hshift, hpos w hw_ne]
    have hwg : weight m g = ((m : ℝ) / 6) * (lrExponentDiff w : ℝ) +
        ((Multiplicative.toAdd k : ℤ) : ℝ) := by
      rw [← weight_conj m x g, hconj_eq, weight_mul, weight_posWord, weight_zpow, weight_shiftGen,
        mul_one]
    rw [hτg, hwg, hradw]; ring

/-- Any function on `TwistedBraid3 m` equal to `weight m g - (1 / 6) * rademacher (modProj m g)` is
a homogeneous quasimorphism. -/
theorem isHomogeneousQuasimorphism_of_eq_weight_sub_sixth_rademacher {m : ℤ}
    {τ : TwistedBraid3 m → ℝ}
    (hτ : ∀ g : TwistedBraid3 m, τ g = weight m g - (1 / 6 : ℝ) * rademacher (modProj m g)) :
    Group.IsHomogeneousQuasimorphism τ := by
  obtain ⟨D, hD⟩ := (isHomogeneousQuasimorphism_rademacher.comp_monoidHom (modProj m)).1
  have hqm := (Group.isQuasimorphismWith_zero_iff.mpr (weight_mul m)).add (hD.smul (-(1 / 6 : ℝ)))
  rw [show τ = weight m + (-(1 / 6 : ℝ)) • fun g : TwistedBraid3 m ↦ rademacher (modProj m g) from
    funext fun g ↦ by simp only [hτ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
  refine ⟨hqm.isQuasimorphism, fun g k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weight_zpow, map_zpow, rademacher_zpow]; ring

/-- No function on `TwistedBraid3 m` equal to `weight m g - (1 / 6) * rademacher (modProj m g)` is
an additive homomorphism. -/
theorem not_forall_mul_of_eq_weight_sub_sixth_rademacher {m : ℤ} {τ : TwistedBraid3 m → ℝ}
    (hτ : ∀ g : TwistedBraid3 m, τ g = weight m g - (1 / 6 : ℝ) * rademacher (modProj m g)) :
    ¬∀ a b : TwistedBraid3 m, τ (a * b) = τ a + τ b := fun hadd ↦
  not_forall_rademacher_mul fun γ₁ γ₂ ↦ by
    obtain ⟨a, ha⟩ := modProj_surjective m γ₁
    obtain ⟨b, hb⟩ := modProj_surjective m γ₂
    have hab := hadd a b
    rw [hτ, hτ, hτ, weight_mul, map_mul, ha, hb] at hab; linarith

end WeightAndRademacher

end TwistedBraid3

/-! ### 4. The Rademacher Quasimorphism on `BraidGroup 3` -/

section Braid3Rademacher

/-- The canonical homogeneous Rademacher quasimorphism on `BraidGroup 3`, defined by
`b ↦ (writhe(b) - rademacher(toPSL2Z b)) / 6`. -/
noncomputable def braid3Rademacher (b : BraidGroup 3) : ℝ :=
  (((Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : ℤ) : ℝ) -
      rademacher (toPSL2Z b)) / 6

/-- Definitional unfolding of `braid3Rademacher`. -/
theorem braid3Rademacher_def (b : BraidGroup 3) :
    braid3Rademacher b =
      (((Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : ℤ) : ℝ) -
          rademacher (toPSL2Z b)) / 6 := rfl

/-- `braid3Rademacher` coincides with the `m = 1` specialization across `twistedBraid3OneEquiv`. -/
theorem braid3Rademacher_eq_weight_sub_sixth_rademacher (b : BraidGroup 3) :
    braid3Rademacher b =
      TwistedBraid3.weight 1 (twistedBraid3OneEquiv.symm b) -
        (1 / 6 : ℝ) * rademacher (TwistedBraid3.modProj 1 (twistedBraid3OneEquiv.symm b)) := by
  rw [braid3Rademacher_def, twistedBraid3OneEquiv_symm_apply, TwistedBraid3.weight_braidHom,
    TwistedBraid3.modProj_braidHom]; push_cast; ring

/-- `braid3Rademacher` is a homogeneous quasimorphism on `BraidGroup 3`. -/
theorem isHomogeneousQuasimorphism_braid3Rademacher :
    Group.IsHomogeneousQuasimorphism braid3Rademacher := by
  have h1 := TwistedBraid3.isHomogeneousQuasimorphism_of_eq_weight_sub_sixth_rademacher (m := 1)
    (τ := fun g ↦ TwistedBraid3.weight 1 g - (1 / 6 : ℝ) * rademacher (TwistedBraid3.modProj 1 g))
    (fun _ ↦ rfl)
  rw [show braid3Rademacher =
      (fun g : TwistedBraid3 1 ↦
        TwistedBraid3.weight 1 g - (1 / 6 : ℝ) * rademacher (TwistedBraid3.modProj 1 g)) ∘
        twistedBraid3OneEquiv.symm.toMonoidHom from
      funext braid3Rademacher_eq_weight_sub_sixth_rademacher]
  exact h1.comp_monoidHom twistedBraid3OneEquiv.symm.toMonoidHom

/-- `braid3Rademacher` is not an additive homomorphism on `BraidGroup 3`. -/
theorem not_forall_braid3Rademacher_mul :
    ¬∀ a b : BraidGroup 3, braid3Rademacher (a * b) = braid3Rademacher a + braid3Rademacher b :=
  fun hadd ↦ TwistedBraid3.not_forall_mul_of_eq_weight_sub_sixth_rademacher (m := 1)
    (τ := fun g ↦ braid3Rademacher (twistedBraid3OneEquiv g))
    (fun g ↦ by rw [braid3Rademacher_eq_weight_sub_sixth_rademacher, MulEquiv.symm_apply_apply])
    (fun a b ↦ by rw [map_mul, hadd])

@[simp, grind =] theorem braid3Rademacher_mul_fullTwist (b : BraidGroup 3) :
    braid3Rademacher (b * fullTwist 3) = braid3Rademacher b + 1 := by
  rw [braid3Rademacher_def, braid3Rademacher_def, map_mul, toAdd_mul, exponentSum_fullTwist,
    toAdd_ofAdd, map_mul, toPSL2Z_fullTwist, mul_one]; norm_num; ring

@[simp, grind =] theorem braid3Rademacher_posBraid3Word (w : List Bool) :
    braid3Rademacher (posBraid3Word w) = 0 := by
  rw [braid3Rademacher_def, exponentSum_posBraid3Word, toAdd_ofAdd, toPSL2Z_posBraid3Word,
    rademacher_lrWord, sub_self, zero_div]

@[simp, grind =] theorem braid3Rademacher_sigma_zero :
    braid3Rademacher (sigma (0 : Fin (3 - 1))) = 0 := by
  simpa using braid3Rademacher_posBraid3Word [true]

@[simp, grind =] theorem braid3Rademacher_sigma_one :
    braid3Rademacher (sigma (1 : Fin (3 - 1))) = 0 := by
  have h := braid3Rademacher_posBraid3Word [false]
  simp only [posBraid3Word_cons, Bool.false_eq_true, ↓reduceIte, posBraid3Word_nil, mul_one] at h
  linarith [isHomogeneousQuasimorphism_braid3Rademacher.2.map_inv (sigma (1 : Fin (3 - 1)))]

@[simp, grind =] theorem braid3Rademacher_halfTwist : braid3Rademacher (halfTwist 3) = 1 / 2 := by
  rw [braid3Rademacher_def, exponentSum_halfTwist, toAdd_ofAdd, toPSL2Z_halfTwist,
    rademacher_coe_S]; norm_num

@[simp, grind =] theorem braid3Rademacher_fullTwist : braid3Rademacher (fullTwist 3) = 1 := by
  rw [braid3Rademacher_def, exponentSum_fullTwist, toAdd_ofAdd, toPSL2Z_fullTwist, rademacher_one]
  norm_num

@[simp, grind =] theorem braid3Rademacher_torusBraid : braid3Rademacher (torusBraid 3) = 1 / 3 := by
  have hfin : IsOfFinOrder (((T : PSL(2, ℤ)) * S) ^ 2) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, coe_T_mul_coe_S_pow_three⟩).pow
  rw [braid3Rademacher_def, exponentSum_torusBraid, toAdd_ofAdd, toPSL2Z_torusBraid,
    rademacher_eq_zero_of_isOfFinOrder hfin]; norm_num

/-- **Uniqueness Characterization of `braid3Rademacher`**: any function `τ : BraidGroup 3 → ℝ`
shifting by `+1` under `fullTwist 3`, invariant under conjugation, natural-power homogeneous, and
vanishing on every nonempty `posBraid3Word w` equals `braid3Rademacher`. -/
theorem eq_braid3Rademacher {τ : BraidGroup 3 → ℝ}
    (hshift : ∀ b : BraidGroup 3, τ (b * fullTwist 3) = τ b + 1)
    (hconj : ∀ x b : BraidGroup 3, τ (x * b * x⁻¹) = τ b)
    (hpow : ∀ (b : BraidGroup 3) (n : ℕ), τ (b ^ n) = (n : ℝ) * τ b)
    (hpos : ∀ w : List Bool, w ≠ [] → τ (posBraid3Word w) = 0) :
    ∀ b : BraidGroup 3, τ b = braid3Rademacher b := by
  have htw := TwistedBraid3.eq_weight_sub_sixth_rademacher (m := 1)
    (τ := fun g ↦ τ (twistedBraid3OneEquiv g))
    (fun g ↦ by rw [map_mul, twistedBraid3OneEquiv_shiftGen, hshift])
    (fun x g ↦ by rw [map_mul, map_mul, map_inv, hconj])
    (fun g n ↦ by rw [map_pow, hpow])
    (fun w hw ↦ by
      rw [TwistedBraid3.posWord_eq_braidHom_posBraid3Word, ← twistedBraid3OneEquiv_symm_apply,
        MulEquiv.apply_symm_apply, hpos w hw]; norm_num)
  intro b
  rw [braid3Rademacher_eq_weight_sub_sixth_rademacher]
  simpa only [MulEquiv.apply_symm_apply] using htw (twistedBraid3OneEquiv.symm b)

/-- Nontriviality witness: `BraidGroup 3` is nontrivial and `braid3Rademacher` is a nonzero,
non-additive homogeneous quasimorphism. -/
theorem exists_nontrivial_braid3Rademacher_witness :
    Nontrivial (BraidGroup 3) ∧ Group.IsHomogeneousQuasimorphism braid3Rademacher ∧
      braid3Rademacher ≠ 0 ∧
      ¬∀ a b : BraidGroup 3, braid3Rademacher (a * b) = braid3Rademacher a + braid3Rademacher b :=
  ⟨⟨sigma (0 : Fin (3 - 1)), 1, sigma_ne_one _⟩,
    isHomogeneousQuasimorphism_braid3Rademacher,
    fun h0 ↦ by have h1 := congrFun h0 (fullTwist 3); simp at h1,
    not_forall_braid3Rademacher_mul⟩

end Braid3Rademacher

end TauCeti.BraidGroup
