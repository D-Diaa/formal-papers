module

public import PaperLib.Algebra.AffineMonoid.GoodSemigroup.Basic
public import PaperLib.Algebra.AffineMonoid.GoodSemigroup.Delgado
public import PaperLib.Algebra.AffineMonoid.GoodSemigroup.Maximal
public import PaperLib.RingTheory.LocalRing.AdmissibleRing

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Value Sets, Valuation Filtrations, and Step-Length Formulas in Admissible Local Rings

For an admissible one-dimensional local ring `R` (`IsLocalRing.IsAdmissibleRing`), this module
develops the value set `valueSet R I ⊆ BranchIndex R → ℤ` of a fractional ideal `I`, proves that
`valueSet R I` is a good semigroup ideal over the good semigroup `valueSet R 1`, defines the
minimum element, conductor, and Frobenius vector (`minValue`, `conductor`, `frobenius`), constructs
the valuation filtration submodules `valFiltration R I α`, proves D'Anna's step-length formula
`length_valFiltration_quotient`, and identifies `(I :_Q R̃)` with the conductor multiple of the
normalization.

## Main declarations

- `IsLocalRing.IsAdmissibleRing.instFiniteBranchIndex`,
  `IsLocalRing.IsAdmissibleRing.instNonemptyBranchIndex`: finiteness and nonemptiness instances.
- `valueSet`, `valueSet_def`, `mem_valueSet_iff`, `valueSet_mono`, `zero_mem_valueSet_one`,
  `add_mem_valueSet_mul`, `add_mem_valueSet_one`, `add_mem_valueSet_of_mem_one`,
  `add_mem_valueSet_of_colon`, `valueSet_spanSingleton_mul`, `valueSet_integralClosure`,
  `mem_spanSingleton_mul_integralClosure_iff`: value sets and algebraic rules.
- `isGoodValueSet_valueSet`, `isGoodSemigroup_valueSet_one`, `isGoodSemigroupIdeal_valueSet`,
  `minValue`, `conductor`, `frobenius`: good-semigroup structure and invariants.
- `valFiltration`, `valFiltration_eq_self_of_le_minValue`, `length_valFiltration_quotient`,
  `length_valFiltration_quotient_le_of_valueSet_subset`,
  `length_valFiltration_quotient_eq_of_valueSet_eq`,
  `valFiltration_spanSingleton_mul_integralClosure`,
  `valFiltration_integralClosure_eq_spanSingleton`,
  `valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le`,
  `valFiltration_eq_valFiltration_integralClosure_of_conductor_le`,
  `colon_integralClosure_eq`: valuation filtrations, step-length formula, and conductor.
-/

public section

open scoped nonZeroDivisors

namespace IsLocalRing.IsAdmissibleRing

/-- Every admissible local ring has finitely many branches. -/
instance instFiniteBranchIndex (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R] :
    Finite (BranchIndex R) := finite_branchIndex R

/-- Every local ring has at least one branch. -/
instance instNonemptyBranchIndex (R : Type*) [CommRing R] [IsLocalRing R] :
    Nonempty (BranchIndex R) := nonempty_branchIndex R

/-! ### 1. Value sets of fractional ideals -/

section ValueSet

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

omit [IsLocalRing R] [IsAdmissibleRing R] in
private lemma mem_spanSingleton_unit_mul_iff {I : FractionalIdeal R⁰ (FractionRing R)}
    (u : (FractionRing R)ˣ) {x : FractionRing R} :
    x ∈ FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * I ↔
      (↑u⁻¹ : FractionRing R) * x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by
    simpa [← mul_assoc] using FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self R⁰ (u : FractionRing R)) hx⟩
  have hx' : x ∈ (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) :
      Submodule R (FractionRing R)) * (I : Submodule R (FractionRing R)) := by
    rwa [← FractionalIdeal.coeToSubmodule_mul]
  rw [FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
    Submodule.mem_smul_pointwise_iff_exists] at hx'
  obtain ⟨y, hyI, rfl⟩ := hx'; simpa [smul_eq_mul, ← mul_assoc] using hyI

private lemma extendedVal_algebraMap_of_isUnit {r : R} (hr : IsUnit r) (i : BranchIndex R) :
    extendedVal R (algebraMap R (FractionRing R) r) i = 0 := by
  let ur : (FractionRing R)ˣ := (hr.map (algebraMap R (FractionRing R))).unit
  obtain ⟨u, rfl⟩ := hr
  have hinv : (↑ur⁻¹ : FractionRing R) = algebraMap R (FractionRing R) (↑u⁻¹ : R) :=
    ur.isUnit.mul_left_cancel (by
      rw [Units.mul_inv]
      change (1 : FractionRing R) =
        algebraMap R (FractionRing R) (u : R) * algebraMap R (FractionRing R) (↑u⁻¹ : R)
      rw [← map_mul, Units.mul_inv, map_one])
  have hv0 : valOfUnit R ur = 0 := (isUnit_integralClosure_iff_valOfUnit_eq_zero R ur).mp
    ⟨(integralClosure R (FractionRing R)).algebraMap_mem (u : R),
      hinv ▸ (integralClosure R (FractionRing R)).algebraMap_mem (↑u⁻¹ : R)⟩
  change extendedVal R (ur : FractionRing R) i = 0; rw [extendedVal_unit, hv0]; rfl

/-- The value set `v(I) = {val R x | x ∈ I ∩ (FractionRing R)⁰}` of a fractional ideal `I` of an
admissible one-dimensional local ring `R`. -/
@[expose] noncomputable def valueSet (I : FractionalIdeal R⁰ (FractionRing R)) :
    Set (BranchIndex R → ℤ) :=
  val R '' {x : (FractionRing R)⁰ | (x : FractionRing R) ∈ (I : Submodule R (FractionRing R))}

/-- Definitional unfolding of `IsLocalRing.IsAdmissibleRing.valueSet`. -/
theorem valueSet_def (I : FractionalIdeal R⁰ (FractionRing R)) :
    valueSet R I = val R '' {x : (FractionRing R)⁰ |
      (x : FractionRing R) ∈ (I : Submodule R (FractionRing R))} := rfl

@[simp, grind =]
theorem mem_valueSet_iff {I : FractionalIdeal R⁰ (FractionRing R)} {α : BranchIndex R → ℤ} :
    α ∈ valueSet R I ↔ ∃ x : (FractionRing R)⁰, (x : FractionRing R) ∈ I ∧ val R x = α := Iff.rfl

/-- Monotonicity of `valueSet` with respect to inclusion of fractional ideals. -/
theorem valueSet_mono {I J : FractionalIdeal R⁰ (FractionRing R)} (h : I ≤ J) :
    valueSet R I ⊆ valueSet R J := fun _ ⟨x, hxI, hval⟩ ↦ ⟨x, h hxI, hval⟩

/-- `0` belongs to `valueSet R 1`. -/
theorem zero_mem_valueSet_one : (0 : BranchIndex R → ℤ) ∈ valueSet R 1 :=
  ⟨1, FractionalIdeal.one_mem_one R⁰, funext fun i ↦ val_one R i⟩

/-- Addition of values reflects multiplication of fractional ideals. -/
theorem add_mem_valueSet_mul {I J : FractionalIdeal R⁰ (FractionRing R)}
    {α β : BranchIndex R → ℤ} (hα : α ∈ valueSet R I) (hβ : β ∈ valueSet R J) :
    α + β ∈ valueSet R (I * J) := by
  obtain ⟨x, hxI, rfl⟩ := hα; obtain ⟨y, hyJ, rfl⟩ := hβ
  exact ⟨x * y, FractionalIdeal.mul_mem_mul hxI hyJ, funext fun i ↦ val_mul R x y i⟩

/-- The value set `valueSet R 1` is closed under addition. -/
theorem add_mem_valueSet_one {α β : BranchIndex R → ℤ}
    (hα : α ∈ valueSet R 1) (hβ : β ∈ valueSet R 1) : α + β ∈ valueSet R 1 := by
  simpa only [mul_one] using add_mem_valueSet_mul R hα hβ

/-- Every fractional-ideal value set is closed under addition by `valueSet R 1`. -/
theorem add_mem_valueSet_of_mem_one {I : FractionalIdeal R⁰ (FractionRing R)}
    {α β : BranchIndex R → ℤ} (hα : α ∈ valueSet R 1) (hβ : β ∈ valueSet R I) :
    α + β ∈ valueSet R I := by
  simpa only [one_mul] using add_mem_valueSet_mul R hα hβ

/-- Value-set addition for colon fractional ideals:
`valueSet R I + valueSet R (J : I) ⊆ valueSet R J`. -/
theorem add_mem_valueSet_of_colon {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I)
    {α β : BranchIndex R → ℤ} (hα : α ∈ valueSet R I)
    (hβ : β ∈ valueSet R (PaperLib.FractionalIdeal.colon J I hI)) :
    α + β ∈ valueSet R J := by
  have hmem := add_mem_valueSet_mul R hα hβ; rw [mul_comm] at hmem
  exact valueSet_mono R (PaperLib.FractionalIdeal.mul_colon_le J I hI) hmem

/-- Scaling a fractional ideal by a unit `u : (FractionRing R)ˣ` translates its value set by
`valOfUnit R u`. -/
theorem valueSet_spanSingleton_mul (I : FractionalIdeal R⁰ (FractionRing R))
    (u : (FractionRing R)ˣ) :
    valueSet R (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * I) =
      GoodSemigroup.translate (valOfUnit R u) (valueSet R I) := by
  ext α
  rw [mem_valueSet_iff, GoodSemigroup.mem_translate_iff, mem_valueSet_iff]
  let ur : (FractionRing R)⁰ := ⟨u.1, unit_mem_nonZeroDivisors u⟩
  let uir : (FractionRing R)⁰ := ⟨↑u⁻¹, unit_mem_nonZeroDivisors u⁻¹⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨uir * x, (mem_spanSingleton_unit_mul_iff R u).mp hx, funext fun i ↦ ?_⟩
    rw [val_mul, Pi.sub_apply, show val R uir i = -valOfUnit R u i from valOfUnit_inv R u i]
    omega
  · rintro ⟨y, hy, hyval⟩
    refine ⟨ur * y, (mem_spanSingleton_unit_mul_iff R u).mpr (by
      simpa [ur, ← mul_assoc] using hy), funext fun i ↦ ?_⟩
    have hyi := congrFun hyval i; simp only [Pi.sub_apply] at hyi
    rw [val_mul, show val R ur i = valOfUnit R u i from rfl, hyi]; omega

/-- The value set of the normalization fractional ideal is the nonnegative orthant
`{α | ∀ i, 0 ≤ α i}`. -/
theorem valueSet_integralClosure :
    valueSet R (integralClosureFractionalIdeal R) = {α | ∀ i, 0 ≤ α i} := by
  ext α
  rw [mem_valueSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have h0 := (mem_integralClosure_iff_nonneg_extendedVal R).mp hx i
    rw [extendedVal_eq_coe_val] at h0; exact WithTop.coe_le_coe.mp h0
  · intro hα
    obtain ⟨u, hu⟩ := exists_unit_with_val R α
    refine ⟨⟨u.1, unit_mem_nonZeroDivisors u⟩, ?_, hu⟩
    rw [mem_integralClosureFractionalIdeal_iff, mem_integralClosure_iff_nonneg_extendedVal]
    intro i; rw [extendedVal_unit, hu]; exact WithTop.coe_le_coe.mpr (hα i)

/-- Membership in a unit multiple of the normalization fractional ideal is governed by
coordinatewise lower bounds on `extendedVal`. -/
theorem mem_spanSingleton_mul_integralClosure_iff (u : (FractionRing R)ˣ) {x : FractionRing R} :
    x ∈ FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R ↔
      ∀ i : BranchIndex R, (valOfUnit R u i : WithTop ℤ) ≤ extendedVal R x i := by
  rw [mem_spanSingleton_unit_mul_iff R u, mem_integralClosureFractionalIdeal_iff,
    mem_integralClosure_iff_nonneg_extendedVal]
  refine forall_congr' fun i ↦ ?_
  rw [extendedVal_mul, extendedVal_unit, valOfUnit_inv]
  cases extendedVal R x i with
  | top => simp
  | coe k =>
    change ((0 : ℤ) : WithTop ℤ) ≤ ((-valOfUnit R u i : ℤ) : WithTop ℤ) + ((k : ℤ) : WithTop ℤ) ↔
      ((valOfUnit R u i : ℤ) : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

end ValueSet

/-! ### 2. Good semigroup and good semigroup ideal properties -/

section GoodValueSet

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

private lemma exists_unit_mul_integralClosure_le {I : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    ∃ u : (FractionRing R)ˣ,
      FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R ≤
        I := by
  obtain ⟨a, ha0, haI⟩ :=
    PaperLib.FractionalIdeal.isRegular_iff_exists_mem_nonZeroDivisors_base.mp hI
  obtain ⟨c, hc0, hcC⟩ :=
    PaperLib.FractionalIdeal.isRegular_iff_exists_mem_nonZeroDivisors_base.mp
      (isRegular_conductorFractionalIdeal R)
  let uac : (FractionRing R)ˣ :=
    (IsLocalization.map_units (FractionRing R) ⟨a * c, mul_mem ha0 hc0⟩).unit
  refine ⟨uac, fun x hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff R⁰).mp <|
    (PaperLib.FractionalIdeal.mem_colon_iff.mp hcC) _
      ((mem_spanSingleton_unit_mul_iff R uac).mp hx)
  have hxeq : x = r • algebraMap R (FractionRing R) a := by
    rw [Algebra.smul_def, hr]
    have huac : (uac : FractionRing R) = algebraMap R (FractionRing R) (a * c) := rfl
    calc x = ((uac : FractionRing R) * (↑uac⁻¹ : FractionRing R)) * x := by simp
      _ = (algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) c) *
            ((↑uac⁻¹ : FractionRing R) * x) := by rw [huac, map_mul, mul_assoc]
      _ = algebraMap R (FractionRing R) c * ((↑uac⁻¹ : FractionRing R) * x) *
            algebraMap R (FractionRing R) a := by ring
  exact hxeq ▸ (I : Submodule R (FractionRing R)).smul_mem r haI

private lemma exists_regular_perturb {I : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I)
    (x : FractionRing R) (M : BranchIndex R → ℤ) :
    ∃ w : (FractionRing R)ˣ, (w : FractionRing R) ∈ I ∧ (∀ i, M i ≤ valOfUnit R w i) ∧
      x + (w : FractionRing R) ∈ (FractionRing R)⁰ ∧
      ∀ i, extendedVal R (x + (w : FractionRing R)) i =
        min (extendedVal R x i) (valOfUnit R w i : WithTop ℤ) := by
  obtain ⟨u₀, hu₀I⟩ := exists_unit_mul_integralClosure_le R hI
  let γ : BranchIndex R → ℤ := fun i ↦
    max (max (valOfUnit R u₀ i) (M i))
      (match extendedVal R x i with | ⊤ => 0 | (k : ℤ) => k + 1)
  obtain ⟨w, hw⟩ := exists_unit_with_val R γ
  have hwI : (w : FractionRing R) ∈ I :=
    hu₀I <| (mem_spanSingleton_mul_integralClosure_iff R u₀).mpr fun i ↦ by
      rw [extendedVal_unit, hw]
      exact WithTop.coe_le_coe.mpr (le_trans (le_max_left _ _) (le_max_left _ _))
  have hwM : ∀ i, M i ≤ valOfUnit R w i := fun i ↦ by
    rw [hw]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hne : ∀ i, extendedVal R x i ≠ extendedVal R (w : FractionRing R) i := fun i ↦ by
    rw [extendedVal_unit, hw]
    cases hx : extendedVal R x i with
    | top => exact WithTop.top_ne_coe
    | coe k =>
      intro heq; have hk := WithTop.coe_injective heq
      have hge : k + 1 ≤ γ i := by dsimp [γ]; rw [hx]; exact le_max_right _ _
      omega
  have hval : ∀ i, extendedVal R (x + (w : FractionRing R)) i =
      min (extendedVal R x i) (valOfUnit R w i : WithTop ℤ) := fun i ↦ by
    rw [extendedVal_add_eq_min_of_ne R (hne i), extendedVal_unit]
  refine ⟨w, hwI, hwM, (mem_nonZeroDivisors_iff_forall_extendedVal_ne_top R).mpr fun i ↦ ?_, hval⟩
  rw [hval i]
  cases extendedVal R x i with
  | top => simp
  | coe k => rw [← WithTop.coe_min]; exact WithTop.coe_ne_top

private lemma inf_mem_valueSet {I : FractionalIdeal R⁰ (FractionRing R)}
    {a b : BranchIndex R → ℤ} (ha : a ∈ valueSet R I) (hb : b ∈ valueSet R I) :
    a ⊓ b ∈ valueSet R I := by
  classical
  let _ : Fintype (BranchIndex R) := Fintype.ofFinite (BranchIndex R)
  by_cases hab : a ≤ b; · rwa [inf_eq_left.mpr hab]
  by_cases hba : b ≤ a; · rwa [inf_eq_right.mpr hba]
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : BranchIndex R, b i₁ < a i₁ := by
    by_contra h; push Not at h; exact hab h
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : BranchIndex R, a i₂ < b i₂ := by
    by_contra h; push Not at h; exact hba h
  have hi12 : i₁ ≠ i₂ := fun h ↦ by subst h; omega
  obtain ⟨x, hxI, rfl⟩ := ha; obtain ⟨y, hyI, rfl⟩ := hb
  let eqSet : Finset (BranchIndex R) := Finset.univ.filter fun i ↦ val R x i = val R y i
  have hi₁_not : i₁ ∉ eqSet := by
    simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hi₂_not : i₂ ∉ eqSet := by
    simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcard_lt : eqSet.card + 1 < Fintype.card (BranchIndex R) := by
    have hle := Finset.card_le_card (Finset.subset_univ (insert i₁ (insert i₂ eqSet)))
    rw [Finset.card_insert_of_notMem (by simp [hi12, hi₁_not]),
      Finset.card_insert_of_notMem hi₂_not, Finset.card_univ] at hle; omega
  have hcancel : ∀ p : {i : BranchIndex R // i ∈ eqSet},
      ∃ r : R, (val R x p.1 : WithTop ℤ) <
        extendedVal R (x.1 + algebraMap R (FractionRing R) r * y.1) p.1 := fun p ↦ by
    obtain ⟨r, _, hr⟩ := exists_residue_eq_of_extendedVal_eq R (Finset.mem_filter.mp p.2).2
    exact ⟨r, hr⟩
  choose rf hrf using hcancel
  let S_bad : Finset (ResidueField R) :=
    insert 0 (eqSet.attach.image fun p ↦ residue R (rf p))
  have hS_bad_card : S_bad.card < Fintype.card (BranchIndex R) := by
    have h1 : S_bad.card ≤ (eqSet.attach.image fun p ↦ residue R (rf p)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (eqSet.attach.image fun p ↦ residue R (rf p)).card ≤ eqSet.attach.card :=
      Finset.card_image_le
    rw [Finset.card_attach] at h2; omega
  have hex_good : ∃ c : ResidueField R, c ∉ S_bad := by
    by_contra hall; push Not at hall
    have hle1 : ENat.card (ResidueField R) ≤ ENat.card ↥S_bad :=
      ENat.card_le_card_of_injective (f := fun c : ResidueField R ↦ (⟨c, hall c⟩ : ↥S_bad))
        fun _ _ h ↦ congrArg Subtype.val h
    have hcardS : ENat.card ↥S_bad = S_bad.card := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
    have hle3 : (Fintype.card (BranchIndex R) : ℕ∞) ≤ (S_bad.card : ℕ∞) := by
      rw [← ENat.card_eq_coe_fintype_card, ← hcardS]
      exact IsAdmissibleRing.branch_card_le_residueField_card.trans hle1
    have := Nat.cast_le.mp hle3; omega
  obtain ⟨c, hc_not⟩ := hex_good; obtain ⟨r, hr⟩ := residue_surjective c
  have hr_unit : IsUnit r := by
    by_contra hnu
    exact hc_not (hr ▸ ((residue_eq_zero_iff r).mpr ((mem_maximalIdeal r).mpr hnu)) ▸
      Finset.mem_insert_self 0 _)
  let z : FractionRing R := x.1 + algebraMap R (FractionRing R) r * y.1
  have hzI : z ∈ I := (I : Submodule R (FractionRing R)).add_mem hxI <| by
    rw [← Algebra.smul_def]; exact (I : Submodule R (FractionRing R)).smul_mem r hyI
  have hz_val : ∀ i : BranchIndex R,
      extendedVal R z i = (min (val R x i) (val R y i) : WithTop ℤ) := fun i ↦ by
    by_cases hi : val R x i = val R y i
    · let p : {j : BranchIndex R // j ∈ eqSet} :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hdiff_ne : residue R (r - rf p) ≠ 0 := by
        rw [map_sub, sub_ne_zero, hr]
        exact fun hEq ↦ hc_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨p, Finset.mem_attach _ p, hEq.symm⟩))
      have hdiff_unit : IsUnit (r - rf p) := by
        by_contra hnu
        exact hdiff_ne ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu))
      have hsplit : z = (x.1 + algebraMap R (FractionRing R) (rf p) * y.1) +
          algebraMap R (FractionRing R) (r - rf p) * y.1 := by dsimp [z]; rw [map_sub]; ring
      have hterm2 : extendedVal R (algebraMap R (FractionRing R) (r - rf p) * y.1) i =
          (val R x i : WithTop ℤ) := by
        rw [extendedVal_mul, extendedVal_algebraMap_of_isUnit R hdiff_unit i, zero_add,
          extendedVal_eq_coe_val, hi]
      have hlt : extendedVal R (algebraMap R (FractionRing R) (r - rf p) * y.1) i <
          extendedVal R (x.1 + algebraMap R (FractionRing R) (rf p) * y.1) i :=
        hterm2 ▸ hrf p
      rw [hsplit, extendedVal_add_eq_min_of_ne R hlt.ne', min_eq_right hlt.le, hterm2, hi,
        min_self]
    · have hterm2 : extendedVal R (algebraMap R (FractionRing R) r * y.1) i =
          (val R y i : WithTop ℤ) := by
        rw [extendedVal_mul, extendedVal_algebraMap_of_isUnit R hr_unit i, zero_add,
          extendedVal_eq_coe_val]
      have hne : extendedVal R x.1 i ≠
          extendedVal R (algebraMap R (FractionRing R) r * y.1) i := by
        rw [extendedVal_eq_coe_val, hterm2]; exact fun h ↦ hi (WithTop.coe_injective h)
      rw [extendedVal_add_eq_min_of_ne R hne, extendedVal_eq_coe_val, hterm2, ← WithTop.coe_min]
  have hz_reg : z ∈ (FractionRing R)⁰ :=
    (mem_nonZeroDivisors_iff_forall_extendedVal_ne_top R).mpr fun i ↦ by
      rw [hz_val i]; exact WithTop.coe_ne_top
  refine ⟨⟨z, hz_reg⟩, hzI, funext fun i ↦ WithTop.coe_injective ?_⟩
  rw [← extendedVal_eq_coe_val, hz_val i]; rfl

/-- **Good value set theorem**: the value set of every regular fractional ideal `I` of an
admissible one-dimensional local ring `R` is a good value set in `BranchIndex R → ℤ`. -/
theorem isGoodValueSet_valueSet (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    GoodSemigroup.IsGoodValueSet (valueSet R I) := by
  classical
  rw [GoodSemigroup.isGoodValueSet_iff_exists_lower_upper]
  refine ⟨?_, fun _ ha _ hb ↦ inf_mem_valueSet R ha hb, ?_⟩
  · -- (E_0): lower and upper orthant bounds
    obtain ⟨u₀, hu₀I⟩ := exists_unit_mul_integralClosure_le R hI
    obtain ⟨d, hd0, hIfrac⟩ := I.isFractional
    let ud : (FractionRing R)ˣ := (IsLocalization.map_units (FractionRing R) ⟨d, hd0⟩).unit
    refine ⟨-valOfUnit R ud, valOfUnit R u₀, ?_, ?_⟩
    · intro γ hγ
      refine valueSet_mono R hu₀I ?_
      rw [valueSet_spanSingleton_mul, valueSet_integralClosure, GoodSemigroup.mem_translate_iff,
        Set.mem_ofPred_eq]
      intro i; have hγi : valOfUnit R u₀ i ≤ γ i := hγ i; simp only [Pi.sub_apply]; omega
    · rintro α ⟨x, hxI, rfl⟩ i
      obtain ⟨a, ha⟩ := hIfrac x.1 hxI
      have hmem : (ud : FractionRing R) * x.1 ∈ integralClosure R (FractionRing R) := by
        have hmul : (ud : FractionRing R) * x.1 = algebraMap R (FractionRing R) a := by
          change algebraMap R (FractionRing R) d * x.1 = algebraMap R (FractionRing R) a
          rw [← Algebra.smul_def, ha]
        exact hmul ▸ (integralClosure R (FractionRing R)).algebraMap_mem a
      have h0 := (mem_integralClosure_iff_nonneg_extendedVal R).mp hmem i
      rw [extendedVal_mul, extendedVal_unit, extendedVal_eq_coe_val, ← WithTop.coe_add] at h0
      have h0' : (0 : ℤ) ≤ valOfUnit R ud i + val R x i := WithTop.coe_le_coe.mp h0
      simp only [Pi.neg_apply]; omega
  · -- (E_3): strict coordinate increase on agreement
    rintro a ha b hb _ i hi
    obtain ⟨x, hxI, rfl⟩ := ha; obtain ⟨y, hyI, rfl⟩ := hb
    obtain ⟨r, hr_unit, hr_lt⟩ := exists_residue_eq_of_extendedVal_eq R hi
    let z₀ : FractionRing R := x.1 + algebraMap R (FractionRing R) r * y.1
    have hz₀I : z₀ ∈ I := (I : Submodule R (FractionRing R)).add_mem hxI <| by
      rw [← Algebra.smul_def]; exact (I : Submodule R (FractionRing R)).smul_mem r hyI
    have hry_val (j : BranchIndex R) :
        extendedVal R (algebraMap R (FractionRing R) r * y.1) j = (val R y j : WithTop ℤ) := by
      rw [extendedVal_mul, extendedVal_algebraMap_of_isUnit R hr_unit j, zero_add,
        extendedVal_eq_coe_val]
    obtain ⟨w, hwI, hwM, hz_reg, hz_val⟩ :=
      exists_regular_perturb R hI z₀ (fun k ↦ max (val R x k) (val R y k) + 1)
    let z : (FractionRing R)⁰ := ⟨z₀ + (w : FractionRing R), hz_reg⟩
    refine ⟨val R z, ⟨z, (I : Submodule R (FractionRing R)).add_mem hz₀I hwI, rfl⟩,
      ?_, fun j _ ↦ ?_, fun j _ hne ↦ ?_⟩
    · apply WithTop.coe_lt_coe.mp
      rw [← extendedVal_eq_coe_val R z i, hz_val i]
      refine lt_min hr_lt (WithTop.coe_lt_coe.mpr ?_)
      have := hwM i; have := le_max_left (val R x i) (val R y i); omega
    · apply WithTop.coe_le_coe.mp
      rw [← extendedVal_eq_coe_val R z j, hz_val j, WithTop.coe_min]
      refine le_min ?_ (WithTop.coe_le_coe.mpr ?_)
      · simpa only [extendedVal_eq_coe_val, hry_val j] using
          min_le_extendedVal_add R x.1 (algebraMap R (FractionRing R) r * y.1) j
      · have := hwM j; have := min_le_left (val R x j) (val R y j)
        have := le_max_left (val R x j) (val R y j); omega
    · apply WithTop.coe_injective
      rw [← extendedVal_eq_coe_val R z j, hz_val j]
      have hne' : extendedVal R x.1 j ≠
          extendedVal R (algebraMap R (FractionRing R) r * y.1) j := by
        rw [extendedVal_eq_coe_val, hry_val j]; exact fun h ↦ hne (WithTop.coe_injective h)
      have hz₀j : extendedVal R z₀ j = (min (val R x j) (val R y j) : WithTop ℤ) := by
        rw [extendedVal_add_eq_min_of_ne R hne', extendedVal_eq_coe_val, hry_val j,
          ← WithTop.coe_min]
      rw [hz₀j, min_eq_left (WithTop.coe_le_coe.mpr (by
        have := hwM j; have := min_le_left (val R x j) (val R y j)
        have := le_max_left (val R x j) (val R y j); omega))]
      exact (WithTop.coe_min _ _).symm

/-- The value set `valueSet R 1` of an admissible one-dimensional local ring is a good semigroup. -/
theorem isGoodSemigroup_valueSet_one : GoodSemigroup.IsGoodSemigroup (valueSet R 1) :=
  ⟨isGoodValueSet_valueSet R 1 PaperLib.FractionalIdeal.isRegular_one, zero_mem_valueSet_one R,
    fun _ ha _ hb ↦ add_mem_valueSet_one R ha hb⟩

/-- The value set of every regular fractional ideal is a good semigroup ideal over `valueSet R 1`.
-/
theorem isGoodSemigroupIdeal_valueSet (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    GoodSemigroup.IsGoodSemigroupIdeal (valueSet R 1) (valueSet R I) :=
  ⟨isGoodSemigroup_valueSet_one R, isGoodValueSet_valueSet R I hI,
    fun _ ha _ hb ↦ add_mem_valueSet_of_mem_one R ha hb⟩

/-- The componentwise minimum value `minValue R I hI` of a regular fractional ideal `I`. -/
@[expose] noncomputable def minValue (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) : BranchIndex R → ℤ :=
  (isGoodValueSet_valueSet R I hI).minElem

/-- The conductor vector `conductor R I hI` of `valueSet R I` for a regular fractional ideal `I`. -/
@[expose] noncomputable def conductor (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) : BranchIndex R → ℤ :=
  (isGoodValueSet_valueSet R I hI).conductor

/-- The Frobenius vector `frobenius R I hI = conductor R I hI - 1` of `valueSet R I`. -/
@[expose] noncomputable def frobenius (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) : BranchIndex R → ℤ :=
  (isGoodValueSet_valueSet R I hI).frobenius

theorem minValue_def (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    minValue R I hI = (isGoodValueSet_valueSet R I hI).minElem := rfl

theorem conductor_def (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    conductor R I hI = (isGoodValueSet_valueSet R I hI).conductor := rfl

theorem frobenius_def (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    frobenius R I hI = (isGoodValueSet_valueSet R I hI).frobenius := rfl

@[simp, grind =]
theorem frobenius_add_one (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    frobenius R I hI + 1 = conductor R I hI :=
  (isGoodValueSet_valueSet R I hI).frobenius_add_one

theorem minValue_mem_valueSet (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    minValue R I hI ∈ valueSet R I := (isGoodValueSet_valueSet R I hI).minElem_mem

theorem minValue_le_of_mem_valueSet {I : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I)
    {α : BranchIndex R → ℤ} (hα : α ∈ valueSet R I) : minValue R I hI ≤ α :=
  (isGoodValueSet_valueSet R I hI).minElem_le hα

theorem conductor_mem_valueSet (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    conductor R I hI ∈ valueSet R I := (isGoodValueSet_valueSet R I hI).conductor_mem

theorem mem_valueSet_of_conductor_le {I : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I)
    {α : BranchIndex R → ℤ} (hα : conductor R I hI ≤ α) : α ∈ valueSet R I :=
  (isGoodValueSet_valueSet R I hI).mem_of_conductor_le hα

theorem conductor_le_of_forall_mem_valueSet {I : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) {c' : BranchIndex R → ℤ}
    (hc' : {α | c' ≤ α} ⊆ valueSet R I) :
    conductor R I hI ≤ c' := (isGoodValueSet_valueSet R I hI).conductor_le_of_forall_mem hc'

/-- The total fiber of `frobenius R I hI` in `valueSet R I` is empty. -/
theorem fiber_frobenius_eq_empty (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) :
    GoodSemigroup.fiber (valueSet R I) (frobenius R I hI) = ∅ :=
  (isGoodValueSet_valueSet R I hI).fiber_frobenius_eq_empty

omit [IsLocalRing R] [IsAdmissibleRing R] in
private lemma goodVal_congr {f : ∀ {E : Set (BranchIndex R → ℤ)},
      GoodSemigroup.IsGoodValueSet E → BranchIndex R → ℤ}
    {E₁ E₂ : Set (BranchIndex R → ℤ)}
    (h₁ : GoodSemigroup.IsGoodValueSet E₁) (h₂ : GoodSemigroup.IsGoodValueSet E₂)
    (h : E₁ = E₂) : f h₁ = f h₂ := by subst h; rfl

@[simp, grind =]
theorem minValue_spanSingleton_mul (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) (u : (FractionRing R)ˣ) :
    minValue R (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * I)
        (hI.spanSingleton_mul u) = valOfUnit R u + minValue R I hI :=
  (goodVal_congr R (f := fun h ↦ h.minElem)
    (isGoodValueSet_valueSet R _ (hI.spanSingleton_mul u))
    ((isGoodValueSet_valueSet R I hI).translate (valOfUnit R u))
    (valueSet_spanSingleton_mul R I u)).trans
    ((isGoodValueSet_valueSet R I hI).minElem_translate (valOfUnit R u))

@[simp, grind =]
theorem conductor_spanSingleton_mul (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) (u : (FractionRing R)ˣ) :
    conductor R (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * I)
        (hI.spanSingleton_mul u) = valOfUnit R u + conductor R I hI :=
  (goodVal_congr R (f := fun h ↦ h.conductor)
    (isGoodValueSet_valueSet R _ (hI.spanSingleton_mul u))
    ((isGoodValueSet_valueSet R I hI).translate (valOfUnit R u))
    (valueSet_spanSingleton_mul R I u)).trans
    ((isGoodValueSet_valueSet R I hI).conductor_translate (valOfUnit R u))

@[simp, grind =]
theorem frobenius_spanSingleton_mul (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) (u : (FractionRing R)ˣ) :
    frobenius R (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * I)
        (hI.spanSingleton_mul u) = valOfUnit R u + frobenius R I hI :=
  (goodVal_congr R (f := fun h ↦ h.frobenius)
    (isGoodValueSet_valueSet R _ (hI.spanSingleton_mul u))
    ((isGoodValueSet_valueSet R I hI).translate (valOfUnit R u))
    (valueSet_spanSingleton_mul R I u)).trans
    ((isGoodValueSet_valueSet R I hI).frobenius_translate (valOfUnit R u))

theorem conductor_eq_of_valueSet_eq {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    (h : valueSet R I = valueSet R J) :
    conductor R I hI = conductor R J hJ :=
  goodVal_congr R (f := fun h ↦ h.conductor)
    (isGoodValueSet_valueSet R I hI) (isGoodValueSet_valueSet R J hJ) h

theorem frobenius_eq_of_valueSet_eq {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    (h : valueSet R I = valueSet R J) :
    frobenius R I hI = frobenius R J hJ :=
  goodVal_congr R (f := fun h ↦ h.frobenius)
    (isGoodValueSet_valueSet R I hI) (isGoodValueSet_valueSet R J hJ) h

end GoodValueSet

/-! ### 3. Valuation filtration submodules, step-length formula, and conductor -/

section ValFiltration

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsAdmissibleRing R]

/-- The valuation filtration `R`-submodule
`valFiltration R I α = {x ∈ I | ∀ i, α i ≤ extendedVal R x i}`. -/
@[expose] noncomputable def valFiltration (I : FractionalIdeal R⁰ (FractionRing R))
    (α : BranchIndex R → ℤ) : Submodule R (FractionRing R) :=
  (I : Submodule R (FractionRing R)) ⊓ ⨅ i : BranchIndex R, branchFiltrationSubmodule R i (α i)

theorem valFiltration_def (I : FractionalIdeal R⁰ (FractionRing R)) (α : BranchIndex R → ℤ) :
    valFiltration R I α =
      (I : Submodule R (FractionRing R)) ⊓
        ⨅ i : BranchIndex R, branchFiltrationSubmodule R i (α i) := rfl

@[simp, grind =]
theorem mem_valFiltration_iff {I : FractionalIdeal R⁰ (FractionRing R)}
    {α : BranchIndex R → ℤ} {x : FractionRing R} :
    x ∈ valFiltration R I α ↔
      x ∈ (I : Submodule R (FractionRing R)) ∧
        ∀ i : BranchIndex R, (α i : WithTop ℤ) ≤ extendedVal R x i := by
  simp only [valFiltration, Submodule.mem_inf, Submodule.mem_iInf,
    mem_branchFiltrationSubmodule_iff]

theorem valFiltration_le (I : FractionalIdeal R⁰ (FractionRing R)) (α : BranchIndex R → ℤ) :
    valFiltration R I α ≤ (I : Submodule R (FractionRing R)) := inf_le_left

theorem valFiltration_antitone (I : FractionalIdeal R⁰ (FractionRing R)) {α β : BranchIndex R → ℤ}
    (h : α ≤ β) : valFiltration R I β ≤ valFiltration R I α := fun _ hx ↦ by
  obtain ⟨hxI, hxβ⟩ := (mem_valFiltration_iff R).mp hx
  exact (mem_valFiltration_iff R).mpr ⟨hxI, fun i ↦ le_trans (WithTop.coe_le_coe.mpr (h i)) (hxβ i)⟩

@[grind =]
theorem mem_valFiltration_coe_iff {I : FractionalIdeal R⁰ (FractionRing R)}
    {α : BranchIndex R → ℤ} {x : (FractionRing R)⁰} :
    (x : FractionRing R) ∈ valFiltration R I α ↔
      (x : FractionRing R) ∈ (I : Submodule R (FractionRing R)) ∧ α ≤ val R x := by
  rw [mem_valFiltration_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    rw [extendedVal_eq_coe_val, WithTop.coe_le_coe]

/-- Whenever `α ≤ minValue R I hI`, the valuation filtration `valFiltration R I α` equals `I`. -/
theorem valFiltration_eq_self_of_le_minValue (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) {α : BranchIndex R → ℤ}
    (hα : α ≤ minValue R I hI) :
    valFiltration R I α = (I : Submodule R (FractionRing R)) := by
  refine le_antisymm (valFiltration_le R I α) fun h hh ↦
    (mem_valFiltration_iff R).mpr ⟨hh, fun i ↦ ?_⟩
  cases hx : extendedVal R h i with
  | top => exact le_top
  | coe k =>
    obtain ⟨w, hwI, hwM, hreg, hval⟩ := exists_regular_perturb R hI h (fun _ ↦ k + 1)
    let z : (FractionRing R)⁰ := ⟨h + (w : FractionRing R), hreg⟩
    have hmem : val R z ∈ valueSet R I :=
      ⟨z, (I : Submodule R (FractionRing R)).add_mem hh hwI, rfl⟩
    have hle : α i ≤ val R z i := le_trans (hα i) (minValue_le_of_mem_valueSet R hI hmem i)
    have hmin : (val R z i : WithTop ℤ) = (k : WithTop ℤ) := by
      have hzcoe : (z : FractionRing R) = h + (w : FractionRing R) := rfl
      rw [← extendedVal_eq_coe_val R z i, hzcoe, hval i, hx]
      exact min_eq_left (WithTop.coe_le_coe.mpr (by have := hwM i; omega))
    exact WithTop.coe_le_coe.mpr ((WithTop.coe_injective hmin) ▸ hle)

/-- **Step-length formula**: for any regular fractional ideal `I`, threshold `α`, and branch `i`,
the length of `I(α) / I(α + e_i)` is `1` if `coordClosedFiber i (valueSet R I) α` is nonempty and
`0` otherwise. -/
theorem length_valFiltration_quotient (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I) (α : BranchIndex R → ℤ) (i : BranchIndex R) :
    Module.length R
        (↥(valFiltration R I α) ⧸
          (valFiltration R I (α + GoodSemigroup.basisVec i)).comap
            (valFiltration R I α).subtype) =
      (by classical exact
        if (GoodSemigroup.coordClosedFiber i (valueSet R I) α).Nonempty then 1 else 0) := by
  classical
  let incl : ↥(valFiltration R I α) →ₗ[R] ↥(branchFiltrationSubmodule R i (α i)) :=
    { toFun := fun x ↦ ⟨x.1, (mem_branchFiltrationSubmodule_iff R i (α i)).mpr
        (((mem_valFiltration_iff R).mp x.2).2 i)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let φ : ↥(valFiltration R I α) →ₗ[R] ResidueField R := (branchGradedResidue R i (α i)).comp incl
  have hker : LinearMap.ker φ =
      (valFiltration R I (α + GoodSemigroup.basisVec i)).comap (valFiltration R I α).subtype := by
    ext ⟨x, hx⟩
    have hx' := (mem_valFiltration_iff R).mp hx
    simp only [LinearMap.mem_ker, φ, incl, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      branchGradedResidue_eq_zero_iff, Submodule.mem_comap, Submodule.coe_subtype,
      mem_valFiltration_iff, hx'.1, true_and]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hji : j = i
    · subst hji; simpa using h
    · simpa [GoodSemigroup.basisVec_apply_of_ne hji] using hx'.2 j
  have hlen_eq : Module.length R
      (↥(valFiltration R I α) ⧸
        (valFiltration R I (α + GoodSemigroup.basisVec i)).comap (valFiltration R I α).subtype) =
      Module.length R ↥(LinearMap.range φ) :=
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans φ.quotKerEquivRange).length_eq
  have hne_iff : LinearMap.range φ ≠ ⊥ ↔
      (GoodSemigroup.coordClosedFiber i (valueSet R I) α).Nonempty := by
    constructor
    · intro hne
      have hex : ∃ x : ↥(valFiltration R I α), φ x ≠ 0 := by
        by_contra h0; push Not at h0
        apply hne; rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; exact (Submodule.mem_bot R).mpr (h0 x)
      obtain ⟨⟨x, hx⟩, hφx⟩ := hex
      obtain ⟨hxI, hxα⟩ := (mem_valFiltration_iff R).mp hx
      have hnot_ge : ¬ ((α i + 1 : ℤ) : WithTop ℤ) ≤ extendedVal R x i := fun hge ↦
        hφx ((branchGradedResidue_eq_zero_iff R i (α i) (incl ⟨x, hx⟩)).mpr hge)
      have hxi : extendedVal R x i = (α i : WithTop ℤ) := by
        cases h : extendedVal R x i with
        | top => exact absurd le_top (h ▸ hnot_ge)
        | coe k =>
          have h1 : α i ≤ k := WithTop.coe_le_coe.mp (h ▸ hxα i)
          have h2 : ¬ (α i + 1 ≤ k) := fun hk ↦ hnot_ge (h ▸ WithTop.coe_le_coe.mpr hk)
          exact congrArg WithTop.some (by omega)
      obtain ⟨w, hwI, hwM, hreg, hval⟩ := exists_regular_perturb R hI x (α + 1)
      let z : (FractionRing R)⁰ := ⟨x + (w : FractionRing R), hreg⟩
      refine ⟨val R z, GoodSemigroup.mem_coordClosedFiber_iff.mpr
        ⟨⟨z, (I : Submodule R (FractionRing R)).add_mem hxI hwI, rfl⟩, ?_, fun j _ ↦ ?_⟩⟩
      · apply WithTop.coe_injective
        rw [← extendedVal_eq_coe_val R z i, hval i, hxi]
        exact min_eq_left (WithTop.coe_le_coe.mpr (by
          have := hwM i; simp only [Pi.add_apply, Pi.one_apply] at this; omega))
      · apply WithTop.coe_le_coe.mp
        rw [← extendedVal_eq_coe_val R z j, hval j]
        exact le_min (hxα j) (WithTop.coe_le_coe.mpr (by
          have := hwM j; simp only [Pi.add_apply, Pi.one_apply] at this; omega))
    · rintro ⟨γ, hγ⟩
      obtain ⟨⟨x, hxI, rfl⟩, hxi, hxge⟩ := GoodSemigroup.mem_coordClosedFiber_iff.mp hγ
      have hx_mem : x.1 ∈ valFiltration R I α := (mem_valFiltration_iff R).mpr ⟨hxI, fun j ↦ by
        rw [extendedVal_eq_coe_val]
        by_cases hji : j = i
        · subst hji; rw [hxi]
        · exact WithTop.coe_le_coe.mpr (hxge j hji)⟩
      intro hbot
      have h0 : φ ⟨x.1, hx_mem⟩ = 0 := (Submodule.mem_bot R).mp (hbot ▸ ⟨⟨x.1, hx_mem⟩, rfl⟩)
      have hge := (branchGradedResidue_eq_zero_iff R i (α i) (incl ⟨x.1, hx_mem⟩)).mp h0
      change ((α i + 1 : ℤ) : WithTop ℤ) ≤ extendedVal R x.1 i at hge
      rw [extendedVal_eq_coe_val, hxi, WithTop.coe_le_coe] at hge; omega
  have hsimple : IsSimpleModule R (ResidueField R) :=
    Module.length_eq_one_iff.mp TauCeti.length_residueField_eq_one
  rw [hlen_eq]
  by_cases hne : (GoodSemigroup.coordClosedFiber i (valueSet R I) α).Nonempty
  · simp only [hne, ↓reduceIte]
    have htop : LinearMap.range φ = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left (hne_iff.mpr hne)
    rw [((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).length_eq,
      TauCeti.length_residueField_eq_one]
  · simp only [hne, ↓reduceIte]
    have hbot : LinearMap.range φ = ⊥ := not_ne_iff.mp (mt hne_iff.mp hne)
    exact Module.length_eq_zero_iff.mpr (by rw [hbot]; infer_instance)

omit [IsLocalRing R] [IsAdmissibleRing R] in
private lemma length_quotient_chain {A B C : Submodule R (FractionRing R)}
    (hAB : A ≤ B) (hBC : B ≤ C) :
    Module.length R (↥C ⧸ A.comap C.subtype) =
      Module.length R (↥B ⧸ A.comap B.subtype) + Module.length R (↥C ⧸ B.comap C.subtype) := by
  have hfil := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (M := ↥C) (P := A.comap C.subtype) (N := B.comap C.subtype) (Submodule.comap_mono hAB)
  let eB : ↥(B.comap C.subtype) ≃ₗ[R] ↥B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hBC x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have eQ := Submodule.Quotient.equiv ((A.comap C.subtype).comap (B.comap C.subtype).subtype)
    (A.comap B.subtype) eB <| by
      ext ⟨x, hx⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eB,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by have hv : a.1.1 = x := congrArg Subtype.val hax; rwa [← hv],
        fun hxA ↦ ⟨⟨⟨x, hBC hx⟩, hx⟩, hxA, rfl⟩⟩
  rwa [eQ.length_eq] at hfil

/-- Monotonicity of valuation-filtration quotient lengths with respect to value-set inclusion. -/
theorem length_valFiltration_quotient_le_of_valueSet_subset
    {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    (hsub : valueSet R I ⊆ valueSet R J) {a b : BranchIndex R → ℤ} (hab : a ≤ b) :
    Module.length R
        (↥(valFiltration R I a) ⧸ (valFiltration R I b).comap (valFiltration R I a).subtype) ≤
      Module.length R
        (↥(valFiltration R J a) ⧸ (valFiltration R J b).comap (valFiltration R J a).subtype) := by
  classical
  let _ : Fintype (BranchIndex R) := Fintype.ofFinite (BranchIndex R)
  suffices ∀ n : ℕ, ∀ a b : BranchIndex R → ℤ, a ≤ b →
      (∑ i : BranchIndex R, (b i - a i).toNat) = n →
      Module.length R
          (↥(valFiltration R I a) ⧸ (valFiltration R I b).comap (valFiltration R I a).subtype) ≤
        Module.length R
          (↥(valFiltration R J a) ⧸ (valFiltration R J b).comap (valFiltration R J a).subtype) from
    this _ a b hab rfl
  intro n; induction n with
  | zero =>
    intro a b hab hn
    have hEq : a = b := funext fun i ↦ by
      have hle : b i - a i ≤ 0 :=
        Int.toNat_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i))
      have hba : a i ≤ b i := hab i; omega
    subst hEq
    have hzero : Module.length R
        (↥(valFiltration R I a) ⧸ (valFiltration R I a).comap (valFiltration R I a).subtype) = 0 :=
      Module.length_eq_zero_iff.mpr
        (Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ x.2))
    rw [hzero]; exact bot_le
  | succ k ih =>
    intro a b hab hn
    obtain ⟨i, hi⟩ : ∃ i : BranchIndex R, a i < b i := by
      by_contra hall; push Not at hall
      have : (∑ i : BranchIndex R, (b i - a i).toNat) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    let a' : BranchIndex R → ℤ := a + GoodSemigroup.basisVec i
    have ha_a' : a ≤ a' := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
      · simp [a', GoodSemigroup.basisVec_apply_of_ne hji]
    have ha'_b : a' ≤ b := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
      · simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_of_ne hji, add_zero]; exact hab j
    have hdist : (∑ j : BranchIndex R, (b j - a' j).toNat) = k := by
      have herase : ∑ j ∈ Finset.univ.erase i, (b j - a j).toNat =
          ∑ j ∈ Finset.univ.erase i, (b j - a' j).toNat :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [a', GoodSemigroup.basisVec_apply_of_ne (Finset.mem_erase.mp hj).1]
      have hi_eq : (b i - a i).toNat = (b i - a' i).toNat + 1 := by
        simp only [a', Pi.add_apply, GoodSemigroup.basisVec_apply_self]; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), herase, hi_eq] at hn
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; omega
    rw [length_quotient_chain R (valFiltration_antitone R I ha'_b)
        (valFiltration_antitone R I ha_a'),
      length_quotient_chain R (valFiltration_antitone R J ha'_b)
        (valFiltration_antitone R J ha_a')]
    refine add_le_add (ih a' b ha'_b hdist) ?_
    rw [length_valFiltration_quotient R I hI a i, length_valFiltration_quotient R J hJ a i]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.mono (GoodSemigroup.closedFiber_mono hsub a)) h2
    · exact bot_le
    · exact le_rfl

/-- Equality of valuation-filtration quotient lengths when two regular fractional ideals share the
same value set. -/
theorem length_valFiltration_quotient_eq_of_valueSet_eq
    {I J : FractionalIdeal R⁰ (FractionRing R)}
    (hI : PaperLib.FractionalIdeal.IsRegular I) (hJ : PaperLib.FractionalIdeal.IsRegular J)
    (heq : valueSet R I = valueSet R J) {a b : BranchIndex R → ℤ} (hab : a ≤ b) :
    Module.length R
        (↥(valFiltration R I a) ⧸ (valFiltration R I b).comap (valFiltration R I a).subtype) =
      Module.length R
        (↥(valFiltration R J a) ⧸ (valFiltration R J b).comap (valFiltration R J a).subtype) :=
  le_antisymm
    (length_valFiltration_quotient_le_of_valueSet_subset R hI hJ heq.le hab)
    (length_valFiltration_quotient_le_of_valueSet_subset R hJ hI heq.symm.le hab)

/-- Valuation filtration of a unit multiple of the normalization at a larger threshold. -/
theorem valFiltration_spanSingleton_mul_integralClosure (u v : (FractionRing R)ˣ)
    (huv : valOfUnit R u ≤ valOfUnit R v) :
    valFiltration R
        (FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R)
        (valOfUnit R v) =
      ((FractionalIdeal.spanSingleton R⁰ (v : FractionRing R) * integralClosureFractionalIdeal R :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) := by
  ext x
  rw [mem_valFiltration_iff, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeToSubmodule,
    mem_spanSingleton_mul_integralClosure_iff R u, mem_spanSingleton_mul_integralClosure_iff R v]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨fun i ↦ le_trans (WithTop.coe_le_coe.mpr (huv i)) (hv i), hv⟩⟩

/-- For any unit `u` with nonnegative branch valuations,
`valFiltration R (integralClosureFractionalIdeal R) (valOfUnit R u)` equals
`u · integralClosureFractionalIdeal R`. -/
theorem valFiltration_integralClosure_eq_spanSingleton (u : (FractionRing R)ˣ)
    (hu : 0 ≤ valOfUnit R u) :
    valFiltration R (integralClosureFractionalIdeal R) (valOfUnit R u) =
      ((FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) := by
  have h1 := valFiltration_spanSingleton_mul_integralClosure R 1 u (fun i ↦ by
    rw [valOfUnit_one]; exact hu i)
  simpa only [Units.val_one, map_one, one_mul] using h1

private lemma spanSingleton_mul_integralClosure_le_of_conductor_le
    (I : FractionalIdeal R⁰ (FractionRing R)) (hI : PaperLib.FractionalIdeal.IsRegular I)
    (u : (FractionRing R)ˣ) (hcu : conductor R I hI ≤ valOfUnit R u) :
    FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R ≤
      I := by
  have : Ring.KrullDimLE 1 R := krullDimLE_one R
  let S := FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R
  have hS_reg : PaperLib.FractionalIdeal.IsRegular S :=
    (isRegular_integralClosureFractionalIdeal R).spanSingleton_mul u
  let K : FractionalIdeal R⁰ (FractionRing R) :=
    ⟨(I : Submodule R (FractionRing R)) ⊓ (S : Submodule R (FractionRing R)),
      FractionalIdeal.isFractional_of_le inf_le_right⟩
  have hKS : K ≤ S := inf_le_right; have hKI : K ≤ I := inf_le_left
  obtain ⟨u₀, hu₀I⟩ := exists_unit_mul_integralClosure_le R hI
  obtain ⟨w, hw⟩ := exists_unit_with_val R (valOfUnit R u₀ ⊔ valOfUnit R u)
  let T := FractionalIdeal.spanSingleton R⁰ (w : FractionRing R) * integralClosureFractionalIdeal R
  have hT_reg : PaperLib.FractionalIdeal.IsRegular T :=
    (isRegular_integralClosureFractionalIdeal R).spanSingleton_mul w
  have hT_le_I : T ≤ I := fun x hx ↦ hu₀I <| (mem_spanSingleton_mul_integralClosure_iff R u₀).mpr
    fun i ↦ le_trans (WithTop.coe_le_coe.mpr (hw.symm ▸ le_sup_left (a := valOfUnit R u₀) i))
      ((mem_spanSingleton_mul_integralClosure_iff R w).mp hx i)
  have hT_le_S : T ≤ S := fun x hx ↦ (mem_spanSingleton_mul_integralClosure_iff R u).mpr
    fun i ↦ le_trans (WithTop.coe_le_coe.mpr (hw.symm ▸ le_sup_right (b := valOfUnit R u) i))
      ((mem_spanSingleton_mul_integralClosure_iff R w).mp hx i)
  have hT_le_K : T ≤ K := fun x hx ↦ ⟨hT_le_I hx, hT_le_S hx⟩
  have hK_reg : PaperLib.FractionalIdeal.IsRegular K := hT_reg.mono hT_le_K
  have hvKS : valueSet R K = valueSet R S := by
    refine Set.Subset.antisymm (valueSet_mono R hKS) fun α hα ↦ ?_
    have hαu : valOfUnit R u ≤ α := fun i ↦ by
      rw [valueSet_spanSingleton_mul, valueSet_integralClosure, GoodSemigroup.mem_translate_iff,
        Set.mem_ofPred_eq] at hα
      exact sub_nonneg.mp (hα i)
    obtain ⟨x, hxI, rfl⟩ := mem_valueSet_of_conductor_le R hI (hcu.trans hαu)
    refine ⟨x, ⟨hxI, (mem_spanSingleton_mul_integralClosure_iff R u).mpr fun i ↦ ?_⟩, rfl⟩
    rw [extendedVal_eq_coe_val]; exact WithTop.coe_le_coe.mpr (hαu i)
  have huw : valOfUnit R u ≤ valOfUnit R w := by rw [hw]; exact le_sup_right
  have hKa : valFiltration R K (valOfUnit R u) = (K : Submodule R (FractionRing R)) :=
    le_antisymm (valFiltration_le R K _) fun x hx ↦ (mem_valFiltration_iff R).mpr
      ⟨hx, (mem_spanSingleton_mul_integralClosure_iff R u).mp (hKS hx)⟩
  have hSa : valFiltration R S (valOfUnit R u) = (S : Submodule R (FractionRing R)) :=
    le_antisymm (valFiltration_le R S _) fun x hx ↦ (mem_valFiltration_iff R).mpr
      ⟨hx, (mem_spanSingleton_mul_integralClosure_iff R u).mp hx⟩
  have hKb : valFiltration R K (valOfUnit R w) = (T : Submodule R (FractionRing R)) := by
    ext x; rw [mem_valFiltration_iff, FractionalIdeal.mem_coeToSubmodule]
    change (x ∈ (K : Submodule R (FractionRing R)) ∧
        ∀ i, (valOfUnit R w i : WithTop ℤ) ≤ extendedVal R x i) ↔ x ∈ T
    rw [mem_spanSingleton_mul_integralClosure_iff R w]
    exact ⟨fun ⟨_, h⟩ ↦ h,
      fun h ↦ ⟨hT_le_K ((mem_spanSingleton_mul_integralClosure_iff R w).mpr h), h⟩⟩
  have hlen_eq := length_valFiltration_quotient_eq_of_valueSet_eq R hK_reg hS_reg hvKS huw
  rw [hKa, hSa, hKb, valFiltration_spanSingleton_mul_integralClosure R u w huw] at hlen_eq
  have hfin : Module.length R (↥(S : Submodule R (FractionRing R)) ⧸
      (T : Submodule R (FractionRing R)).comap (S : Submodule R (FractionRing R)).subtype) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (hT_reg.isFiniteLength_quotient_of_le hT_le_S)
  have hchain := length_quotient_chain R (A := (T : Submodule R (FractionRing R)))
    (B := (K : Submodule R (FractionRing R))) (C := (S : Submodule R (FractionRing R))) hT_le_K hKS
  rw [hlen_eq] at hchain
  let pK := (K : Submodule R (FractionRing R)).comap (S : Submodule R (FractionRing R)).subtype
  have hsub : Subsingleton (↥(S : Submodule R (FractionRing R)) ⧸ pK) :=
    Module.length_eq_zero_iff.mp
      (WithTop.add_left_cancel hfin (hchain.symm.trans (add_zero _).symm))
  intro x hxS
  exact hKI ((Submodule.Quotient.mk_eq_zero pK).mp
    (Subsingleton.elim (Submodule.Quotient.mk (⟨x, hxS⟩ : ↥(S : Submodule R (FractionRing R)))) 0))

/-- For any threshold `valOfUnit R u ≥ conductor R I hI`, the valuation filtration of `I` equals
`u · integralClosureFractionalIdeal R`. -/
theorem valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le
    (I : FractionalIdeal R⁰ (FractionRing R)) (hI : PaperLib.FractionalIdeal.IsRegular I)
    (u : (FractionRing R)ˣ) (hcu : conductor R I hI ≤ valOfUnit R u) :
    valFiltration R I (valOfUnit R u) =
      ((FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) := by
  have hle := spanSingleton_mul_integralClosure_le_of_conductor_le R I hI u hcu
  ext x
  rw [mem_valFiltration_iff, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeToSubmodule,
    mem_spanSingleton_mul_integralClosure_iff R u]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun h ↦ ⟨hle ((mem_spanSingleton_mul_integralClosure_iff R u).mpr h), h⟩⟩

/-- For any nonnegative threshold `γ ≥ conductor R I hI`, `valFiltration R I γ` agrees with
`valFiltration R (integralClosureFractionalIdeal R) γ`. -/
theorem valFiltration_eq_valFiltration_integralClosure_of_conductor_le
    (I : FractionalIdeal R⁰ (FractionRing R)) (hI : PaperLib.FractionalIdeal.IsRegular I)
    {γ : BranchIndex R → ℤ} (hγ0 : 0 ≤ γ) (hcγ : conductor R I hI ≤ γ) :
    valFiltration R I γ = valFiltration R (integralClosureFractionalIdeal R) γ := by
  obtain ⟨u, rfl⟩ := exists_unit_with_val R γ
  rw [valFiltration_eq_spanSingleton_mul_integralClosure_of_conductor_le R I hI u hcγ,
    valFiltration_integralClosure_eq_spanSingleton R u hγ0]

/-- **Conductor identification**: for every regular fractional ideal `I` and any unit `u` realizing
`valOfUnit R u = conductor R I hI`, the colon `(I :_Q R̃)` equals
`u · integralClosureFractionalIdeal R`. -/
theorem colon_integralClosure_eq (I : FractionalIdeal R⁰ (FractionRing R))
    (hI : PaperLib.FractionalIdeal.IsRegular I)
    (u : (FractionRing R)ˣ) (hu : valOfUnit R u = conductor R I hI) :
    PaperLib.FractionalIdeal.colon I (integralClosureFractionalIdeal R)
        (isRegular_integralClosureFractionalIdeal R) =
      FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) * integralClosureFractionalIdeal R := by
  refine le_antisymm ?_ ?_
  · let K := PaperLib.FractionalIdeal.colon I (integralClosureFractionalIdeal R)
      (isRegular_integralClosureFractionalIdeal R)
    have hK_reg : PaperLib.FractionalIdeal.IsRegular K :=
      hI.colon (isRegular_integralClosureFractionalIdeal R)
    have hsub : {γ | minValue R K hK_reg ≤ γ} ⊆ valueSet R I := fun γ hγ ↦ by
      have hdiff : γ - minValue R K hK_reg ∈ valueSet R (integralClosureFractionalIdeal R) := by
        rw [valueSet_integralClosure, Set.mem_ofPred_eq]
        intro i; have hγi : minValue R K hK_reg i ≤ γ i := hγ i; simp only [Pi.sub_apply]; omega
      have hadd := add_mem_valueSet_of_colon R (isRegular_integralClosureFractionalIdeal R)
        hdiff (minValue_mem_valueSet R K hK_reg)
      rwa [sub_add_cancel] at hadd
    have hc_le : conductor R I hI ≤ minValue R K hK_reg :=
      conductor_le_of_forall_mem_valueSet R hI hsub
    intro x hx
    have hxf : x ∈ valFiltration R K (conductor R I hI) := by
      rwa [valFiltration_eq_self_of_le_minValue R K hK_reg hc_le]
    exact (mem_spanSingleton_mul_integralClosure_iff R u).mpr
      (hu ▸ ((mem_valFiltration_iff R).mp hxf).2)
  · rw [PaperLib.FractionalIdeal.le_colon_iff (isRegular_integralClosureFractionalIdeal R),
      mul_assoc]
    have hmul : integralClosureFractionalIdeal R * integralClosureFractionalIdeal R ≤
        integralClosureFractionalIdeal R := by
      rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
        Submodule.mul_le]
      intro a ha b hb
      exact (integralClosure R (FractionRing R)).mul_mem ha hb
    exact (mul_le_mul_of_nonneg_left hmul bot_le).trans
      (spanSingleton_mul_integralClosure_le_of_conductor_le R I hI u hu.ge)

end ValFiltration

end IsLocalRing.IsAdmissibleRing
