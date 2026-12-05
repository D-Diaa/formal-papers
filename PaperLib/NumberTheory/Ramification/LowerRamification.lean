module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Invariant.Galois
public import TauCeti.RingTheory.LocalRing.RamificationGroup

import TauCeti.RingTheory.DedekindDomain.Different.Monogenic
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Lower Ramification Filtration, Weak Ramification, and Hilbert's Formula

Serre's lower ramification filtration `G_i(L/K)` at a local integral closure `B` of `A` in `L`,
wild (`G_1 ≠ ⊥`) and weak (`G_2 = ⊥`) ramification, Hilbert's monogenic different formulas, and
dyadic DVR witnesses in `ℤ[i]_{(1 + i)}` and `ℤ[√2]_{(√2)}` over `ℤ_{(2)}`.

## Main declarations
- `Algebra.lowerRamificationGroup`, `Algebra.IsWildlyRamified`, `Algebra.IsWeaklyRamified`
- `Algebra.differentIdeal_eq_prod_span_sub_of_adjoin_eq_top`,
  `Algebra.differentIdeal_eq_maximalIdeal_pow_of_isWeaklyRamified`
- `GaussianInt.IntLocTwo`, `GaussianInt.LocOneAddI`,
  `GaussianInt.quotientMaximalIdealIntLocTwoEquivZModTwo`,
  `Zsqrtd.IntLocTwoSqrtTwo`, `Zsqrtd.LocSqrtTwo`

## Source correspondence
- Section (`\label{sec:lower_ramification_and_hilbert}`): module overview
- Definition (`\label{def:lower_ramification_groups}`): `Algebra.lowerRamificationGroup`,
  `Algebra.lowerRamificationGroup_def`, `Algebra.mem_lowerRamificationGroup_iff`,
  `Algebra.IsWildlyRamified`, `Algebra.isWildlyRamified_def`, `Algebra.isWildlyRamified_iff`,
  `Algebra.IsWeaklyRamified`, `Algebra.isWeaklyRamified_def`, `Algebra.isWeaklyRamified_iff`
- Lemma (`\label{lem:lower_ramification_properties}`):
  `IsLocalRing.ringEquiv_mem_maximalIdeal_pow`, `IsLocalRing.ringEquiv_mem_maximalIdeal_pow_iff`,
  `Algebra.lowerRamificationGroup_eq_idealRamificationGroup`,
  `Algebra.lowerRamificationGroup_eq_ramificationGroup`, `Algebra.instNormalLowerRamificationGroup`,
  `Algebra.lowerRamificationGroup_antitone`,
  `Algebra.mem_lowerRamificationGroup_iff_of_adjoin_eq_top`,
  `Algebra.lowerRamificationGroup_zero_eq_top_of_mem_maximalIdeal`,
  `Algebra.isWildlyRamified_of_lowerRamificationGroup_one_eq_top`,
  `Algebra.not_isWeaklyRamified_of_ne_one`, `Algebra.lowerRamificationGroup_self_eq_bot`,
  `Algebra.not_isWildlyRamified_self`, `Algebra.isWeaklyRamified_self`
- Theorem (`\label{thm:hilbert_formula_weak_ramification}`):
  `Algebra.map_minpoly_eq_prod_galRestrict`,
  `Algebra.differentIdeal_eq_prod_span_sub_of_adjoin_eq_top`,
  `Algebra.differentIdeal_eq_maximalIdeal_pow_of_isWeaklyRamified`
- Proposition (`\label{prop:dyadic_ramification_examples}`): `GaussianInt.idealOneAddI`,
  `GaussianInt.idealOneAddI_def`, `GaussianInt.idealOneAddI_comap_star`,
  `GaussianInt.comap_idealOneAddI_eq_span_two`, `GaussianInt.IntLocTwo`, `GaussianInt.LocOneAddI`,
  `GaussianInt.nontrivial_gal_locOneAddI`, `GaussianInt.card_gal_locOneAddI`,
  `GaussianInt.isPGroup_gal_locOneAddI`, `GaussianInt.quotientMaximalIdealIntLocTwoEquivZModTwo`,
  `GaussianInt.quotientMaximalIdealIntLocTwoEquivZModTwo_symm_apply`,
  `GaussianInt.quotientMaximalIdealIntLocTwoEquivZModTwo_apply_mk_mk'`,
  `GaussianInt.charP_quotient_maximalIdeal_intLocTwo`,
  `GaussianInt.adjoin_locOneAddI_oneAddI_eq_top`, `GaussianInt.oneAddI_mem_maximalIdeal_locOneAddI`,
  `GaussianInt.oneAddI_notMem_maximalIdeal_sq_locOneAddI`, `GaussianInt.map_maximalIdeal_intLocTwo`,
  `GaussianInt.lowerRamificationGroup_locOneAddI_zero`,
  `GaussianInt.lowerRamificationGroup_locOneAddI_one`, `GaussianInt.isWildlyRamified_locOneAddI`,
  `GaussianInt.isWeaklyRamified_locOneAddI`,
  `GaussianInt.not_isWildlyRamified_fractionRing_locOneAddI`, `Zsqrtd.ZsqrtdTwo`,
  `Zsqrtd.idealSqrtTwo`, `Zsqrtd.idealSqrtTwo_def`, `Zsqrtd.idealSqrtTwo_comap_star`,
  `Zsqrtd.comap_idealSqrtTwo_eq_span_two`, `Zsqrtd.IntLocTwoSqrtTwo`, `Zsqrtd.LocSqrtTwo`,
  `Zsqrtd.nontrivial_gal_locSqrtTwo`, `Zsqrtd.card_gal_locSqrtTwo`,
  `Zsqrtd.isPGroup_gal_locSqrtTwo`, `Zsqrtd.charP_quotient_maximalIdeal_intLocTwoSqrtTwo`,
  `Zsqrtd.adjoin_locSqrtTwo_sqrtTwo_eq_top`, `Zsqrtd.map_maximalIdeal_intLocTwoSqrtTwo`,
  `Zsqrtd.exists_mem_lowerRamificationGroup_two_ne_one_locSqrtTwo`,
  `Zsqrtd.not_isWeaklyRamified_locSqrtTwo`, `Algebra.exists_isWildlyRamified`,
  `Algebra.exists_not_isWildlyRamified`, `Algebra.exists_isWeaklyRamified`,
  `Algebra.exists_not_isWeaklyRamified`
-/

public section

namespace IsLocalRing
/-- Every ring automorphism of a local ring `B` maps each power of `𝔪_B` into itself. -/
theorem ringEquiv_mem_maximalIdeal_pow {B : Type*} [CommRing B] [IsLocalRing B]
    (e : B ≃+* B) {n : ℕ} {x : B} (hx : x ∈ maximalIdeal B ^ n) : e x ∈ maximalIdeal B ^ n := by
  have hle : (maximalIdeal B).map (e : B →+* B) ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]; intro z hz
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ mem_nonunits_iff.mp ((mem_maximalIdeal z).mp hz)
      (by simpa using hu.map (e.symm : B →+* B))
  exact (Ideal.map_pow (e : B →+* B) (maximalIdeal B) n ▸ Ideal.pow_right_mono hle n)
    (Ideal.mem_map_of_mem (e : B →+* B) hx)

/-- A ring automorphism of a local ring `B` preserves membership in each power of `𝔪_B`. -/
@[simp] theorem ringEquiv_mem_maximalIdeal_pow_iff {B : Type*} [CommRing B] [IsLocalRing B]
    (e : B ≃+* B) {n : ℕ} {x : B} : e x ∈ maximalIdeal B ^ n ↔ x ∈ maximalIdeal B ^ n :=
  ⟨fun h ↦ by simpa using ringEquiv_mem_maximalIdeal_pow e.symm h,
    ringEquiv_mem_maximalIdeal_pow e⟩
end IsLocalRing
namespace Algebra
section Filtration
variable (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B] [Algebra A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [Algebra B L] [Algebra A B] [IsScalarTower A B L]
  [IsFractionRing A K] [IsIntegralClosure B A L] [Algebra.IsAlgebraic K L] [IsLocalRing B]
/-- The `i`-th lower ramification group `G_i(L/K)` of `L/K` at a local integral closure `B`. -/
def lowerRamificationGroup (i : ℕ) : Subgroup Gal(L/K) where
  carrier :=
    {g : Gal(L/K) | ∀ x : B, galRestrict A K L B g x - x ∈ IsLocalRing.maximalIdeal B ^ (i + 1)}
  one_mem' _ := by simp
  mul_mem' {g h} hg hh x := by
    have hsplit : galRestrict A K L B (g * h) x - x =
        (galRestrict A K L B g (galRestrict A K L B h x) - galRestrict A K L B h x) +
          (galRestrict A K L B h x - x) := by rw [map_mul, AlgEquiv.mul_apply]; ring
    exact hsplit ▸ Ideal.add_mem _ (hg _) (hh x)
  inv_mem' {g} hg x := by
    have h1 := IsLocalRing.ringEquiv_mem_maximalIdeal_pow
      (galRestrict A K L B g⁻¹).toRingEquiv (hg x)
    have h2 : (galRestrict A K L B g⁻¹).toRingEquiv (galRestrict A K L B g x - x) =
        -(galRestrict A K L B g⁻¹ x - x) := by
      rw [AlgEquiv.coe_toRingEquiv, map_sub, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, AlgEquiv.one_apply, neg_sub]
    rwa [h2, Ideal.neg_mem_iff] at h1

/-- Carrier unfolding of `lowerRamificationGroup`. -/
theorem lowerRamificationGroup_def (i : ℕ) : (lowerRamificationGroup A K L B i : Set Gal(L/K)) =
      {g : Gal(L/K) |
        ∀ x : B, galRestrict A K L B g x - x ∈ IsLocalRing.maximalIdeal B ^ (i + 1)} := (rfl)

variable {A K L B} in
/-- Membership in `G_i(L/K)`: `g ∈ G_i(L/K)` iff `g(x) - x ∈ 𝔪_B ^ (i + 1)` for all `x ∈ B`. -/
@[simp, grind =] theorem mem_lowerRamificationGroup_iff {i : ℕ} {g : Gal(L/K)} :
    g ∈ lowerRamificationGroup A K L B i ↔
      ∀ x : B, galRestrict A K L B g x - x ∈ IsLocalRing.maximalIdeal B ^ (i + 1) := (Iff.rfl)

/-- `lowerRamificationGroup` agrees with `Ideal.ramificationGroup` of `𝔪_B`. -/
theorem lowerRamificationGroup_eq_idealRamificationGroup (i : ℕ) :
    let _ := IsIntegralClosure.MulSemiringAction A K L B
    lowerRamificationGroup A K L B i =
      (IsLocalRing.maximalIdeal B).ramificationGroup Gal(L/K) i := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  change lowerRamificationGroup A K L B i =
    (IsLocalRing.maximalIdeal B).ramificationGroup Gal(L/K) i
  ext g; rw [mem_lowerRamificationGroup_iff, Ideal.mem_ramificationGroup_iff]; rfl

/-- `lowerRamificationGroup` agrees with `TauCeti.IsLocalRing.ramificationGroup` at `(i : ℤ)`. -/
theorem lowerRamificationGroup_eq_ramificationGroup (i : ℕ) :
    let _ := IsIntegralClosure.MulSemiringAction A K L B
    lowerRamificationGroup A K L B i =
      TauCeti.IsLocalRing.ramificationGroup Gal(L/K) B (i : ℤ) := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  change lowerRamificationGroup A K L B i =
    TauCeti.IsLocalRing.ramificationGroup Gal(L/K) B (i : ℤ)
  rw [TauCeti.IsLocalRing.ramificationGroup_natCast,
    lowerRamificationGroup_eq_idealRamificationGroup]

/-- Every lower ramification group `G_i(L/K)` is normal in `Gal(L/K)`. -/
instance instNormalLowerRamificationGroup (i : ℕ) : (lowerRamificationGroup A K L B i).Normal := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  rw [lowerRamificationGroup_eq_ramificationGroup]; infer_instance

/-- The lower ramification filtration `i ↦ G_i(L/K)` is antitone. -/
theorem lowerRamificationGroup_antitone : Antitone (lowerRamificationGroup A K L B) := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  exact fun _ _ hij ↦ by
    simpa only [lowerRamificationGroup_eq_ramificationGroup] using
      TauCeti.IsLocalRing.ramificationGroup_antitone Gal(L/K) B (Nat.cast_le.mpr hij)

/-- An extension is wildly ramified at `B` if `G_1(L/K) ≠ ⊥`. -/
def IsWildlyRamified : Prop := lowerRamificationGroup A K L B 1 ≠ ⊥

/-- Definitional unfolding of `IsWildlyRamified`. -/
theorem isWildlyRamified_def :
    IsWildlyRamified A K L B = (lowerRamificationGroup A K L B 1 ≠ ⊥) := (rfl)

variable {A K L B} in
/-- `L/K` is wildly ramified at `B` iff `G_1(L/K) ≠ ⊥`. -/
@[simp, grind =] theorem isWildlyRamified_iff :
    IsWildlyRamified A K L B ↔ lowerRamificationGroup A K L B 1 ≠ ⊥ := (Iff.rfl)

/-- An extension is weakly ramified at `B` if `G_2(L/K) = ⊥`. -/
def IsWeaklyRamified : Prop := lowerRamificationGroup A K L B 2 = ⊥

/-- Definitional unfolding of `IsWeaklyRamified`. -/
theorem isWeaklyRamified_def :
    IsWeaklyRamified A K L B = (lowerRamificationGroup A K L B 2 = ⊥) := (rfl)

variable {A K L B} in
/-- `L/K` is weakly ramified at `B` iff `G_2(L/K) = ⊥`. -/
@[simp, grind =] theorem isWeaklyRamified_iff :
    IsWeaklyRamified A K L B ↔ lowerRamificationGroup A K L B 2 = ⊥ := (Iff.rfl)
variable {A K L B}
/-- When `B = A[t]` is monogenic over `A`, membership in `G_i(L/K)` is decided at `t`. -/
theorem mem_lowerRamificationGroup_iff_of_adjoin_eq_top {i : ℕ} {t : B}
    (ht : Algebra.adjoin A ({t} : Set B) = ⊤) (g : Gal(L/K)) :
    g ∈ lowerRamificationGroup A K L B i ↔
      galRestrict A K L B g t - t ∈ IsLocalRing.maximalIdeal B ^ (i + 1) := by
  let _ := IsIntegralClosure.MulSemiringAction A K L B
  let _ := IsIntegralClosure.smulCommClass A K L B
  have hcast : ((i : ℤ) + 1).toNat = i + 1 := by omega
  rw [lowerRamificationGroup_eq_ramificationGroup,
    TauCeti.IsLocalRing.mem_ramificationGroup_iff_of_adjoin_singleton_eq_top ht, hcast]; rfl

/-- If `B = A[t]` with `t ∈ 𝔪_B`, then the inertia group `G_0(L/K)` equals `⊤`. -/
theorem lowerRamificationGroup_zero_eq_top_of_mem_maximalIdeal {t : B}
    (ht : Algebra.adjoin A ({t} : Set B) = ⊤) (htMem : t ∈ IsLocalRing.maximalIdeal B) :
    lowerRamificationGroup A K L B 0 = ⊤ := by
  ext g; simp only [Subgroup.mem_top, iff_true, mem_lowerRamificationGroup_iff_of_adjoin_eq_top ht,
    zero_add, pow_one]
  have hg := IsLocalRing.ringEquiv_mem_maximalIdeal_pow
    (galRestrict A K L B g).toRingEquiv (pow_one (IsLocalRing.maximalIdeal B) ▸ htMem)
  exact (IsLocalRing.maximalIdeal B).sub_mem (pow_one (IsLocalRing.maximalIdeal B) ▸ hg) htMem

/-- In an extension with nontrivial `Gal(L/K)`, `G_1(L/K) = ⊤` implies wild ramification. -/
theorem isWildlyRamified_of_lowerRamificationGroup_one_eq_top [Nontrivial Gal(L/K)]
    (hG₁ : lowerRamificationGroup A K L B 1 = ⊤) : IsWildlyRamified A K L B := by
  rw [isWildlyRamified_iff, hG₁]; exact top_ne_bot

/-- Any extension possessing `1 ≠ g ∈ G_2(L/K)` is not weakly ramified. -/
theorem not_isWeaklyRamified_of_ne_one {g : Gal(L/K)}
    (hg : g ∈ lowerRamificationGroup A K L B 2) (hne : g ≠ 1) : ¬ IsWeaklyRamified A K L B :=
  fun hG₂ ↦ hne (Subgroup.mem_bot.mp (isWeaklyRamified_iff.mp hG₂ ▸ hg))
end Filtration
section Self
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
/-- For any algebraic field extension `L/K` viewed with `A = K` and `B = L`, `G_i(L/K) = ⊥`. -/
@[simp] theorem lowerRamificationGroup_self_eq_bot (i : ℕ) :
    lowerRamificationGroup K K L L i = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; ext x
  have hx := mem_lowerRamificationGroup_iff.mp hg x
  rw [IsLocalRing.maximalIdeal_eq_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero i),
    Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at hx
  have hx' := congrArg (algebraMap L L) hx
  rw [algebraMap_galRestrict_apply, Algebra.algebraMap_self, RingHom.id_apply] at hx'
  exact hx'.trans (AlgEquiv.one_apply x).symm

/-- An algebraic field extension viewed with `A = K` and `B = L` is never wildly ramified. -/
theorem not_isWildlyRamified_self : ¬ IsWildlyRamified K K L L := by simp

/-- An algebraic field extension viewed with `A = K` and `B = L` is always weakly ramified. -/
theorem isWeaklyRamified_self : IsWeaklyRamified K K L L := by simp
end Self
section HilbertFormula
open Polynomial IsDiscreteValuationRing IsLocalRing
variable (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B] [Algebra A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [Algebra B L] [Algebra A B] [IsScalarTower A B L] [IsDomain A]
  [IsFractionRing A K] [IsIntegrallyClosed A] [IsDomain B] [IsIntegralClosure B A L]
  [FiniteDimensional K L] [IsGalois K L]
/-- Monogenic minimal polynomial factorization over `Gal(L/K)` in `B[X]`. -/
theorem map_minpoly_eq_prod_galRestrict {x : B} (hx : Algebra.adjoin A ({x} : Set B) = ⊤) :
    (minpoly A x).map (algebraMap A B) =
      ∏ g : Gal(L/K), (Polynomial.X - Polynomial.C (galRestrict A K L B g x)) := by
  classical
  have hxA : IsIntegral A x := IsIntegralClosure.isIntegral A L x
  let P : B[X] := (minpoly A x).map (algebraMap A B)
  let r : Gal(L/K) → B := fun g ↦ galRestrict A K L B g x
  have hP : P.Monic := (minpoly.monic hxA).map _
  have hdeg : P.natDegree ≤ Fintype.card Gal(L/K) := by
    have h1 : P.natDegree ≤ (minpoly A x).natDegree := natDegree_map_le
    have h2 : (minpoly A x).natDegree = (minpoly K (algebraMap B L x)).natDegree := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hxA, (minpoly.monic hxA).natDegree_map]
    have h3 : (minpoly K (algebraMap B L x)).natDegree ≤ Module.finrank K L :=
      minpoly.natDegree_le (algebraMap B L x)
    have h4 : Fintype.card Gal(L/K) = Module.finrank K L :=
      Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)
    omega
  have hr_inj : Function.Injective r := fun g₁ g₂ hg ↦ (galRestrict A K L B).injective
    (AlgEquiv.ext fun b ↦ by
      have hb : b ∈ Algebra.adjoin A ({x} : Set B) := hx.symm ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem z hz => exact (Set.mem_singleton_iff.mp hz) ▸ hg
      | algebraMap _ => simp
      | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
      | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2])
  have hle : Finset.univ.val.map r ≤ P.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hr_inj)]
    rintro a ha; obtain ⟨g, -, rfl⟩ := Multiset.mem_map.mp ha
    refine (mem_roots hP.ne_zero).mpr ?_; dsimp only [P, r]
    rw [IsRoot.def, eval_map, ← aeval_def, ← AlgEquiv.coe_toAlgHom,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdvd : (∏ g : Gal(L/K), (X - C (r g))) ∣ P := by
    have hprod_eq : ((Finset.univ.val.map r).map fun a ↦ X - C a).prod =
        ∏ g : Gal(L/K), (X - C (r g)) := by
      rw [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
    exact hprod_eq ▸ (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans
      (prod_multiset_X_sub_C_dvd P)
  obtain ⟨Q, hQ⟩ := hdvd
  have hprod_monic : (∏ g : Gal(L/K), (X - C (r g))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_monic : Q.Monic := hprod_monic.of_mul_monic_left (hQ ▸ hP)
  have hQ_deg : Q.natDegree = 0 := by
    have h2 := congrArg natDegree hQ
    rw [hprod_monic.natDegree_mul hQ_monic,
      natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _] at h2
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h2
    omega
  rwa [eq_C_of_natDegree_eq_zero hQ_deg, ← hQ_deg, hQ_monic.coeff_natDegree, map_one, mul_one]
    at hQ

/-- Hilbert's product formula for `differentIdeal A B` in a monogenic Galois extension. -/
theorem differentIdeal_eq_prod_span_sub_of_adjoin_eq_top [IsDiscreteValuationRing B]
    [Module.IsTorsionFree A B] [DecidableEq Gal(L/K)] {x : B}
    (hx : Algebra.adjoin A ({x} : Set B) = ⊤) :
    differentIdeal A B =
      ∏ g ∈ Finset.univ.erase (1 : Gal(L/K)), Ideal.span {x - galRestrict A K L B g x} := by
  have hdiff := TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly A K L B x hx
  have haeval : aeval x (derivative (minpoly A x)) =
      ∏ g ∈ Finset.univ.erase (1 : Gal(L/K)), (x - galRestrict A K L B g x) := by
    have h1 : aeval x (derivative (minpoly A x)) =
        eval (galRestrict A K L B 1 x) (derivative ((minpoly A x).map (algebraMap A B))) := by
      rw [map_one, AlgEquiv.one_apply, derivative_map, eval_map, aeval_def]
    rw [h1, map_minpoly_eq_prod_galRestrict A K L B hx, derivative_prod_finset, eval_finsetSum,
      Finset.sum_eq_single (1 : Gal(L/K))]
    · simp [eval_prod]
    · intro g _ hg; rw [eval_mul, eval_prod]; convert zero_mul _
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hg.symm, Finset.mem_univ _⟩) (by simp)
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hdiff, haeval]
  induction Finset.univ.erase (1 : Gal(L/K)) using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Ideal.span_singleton_mul_span_singleton]

/-- Hilbert's different exponent formula `𝔪_B ^ (2 * (#Gal(L/K) - 1))` under weak ramification. -/
theorem differentIdeal_eq_maximalIdeal_pow_of_isWeaklyRamified [IsDiscreteValuationRing B]
    [Module.IsTorsionFree A B] {t : B} (ht : Algebra.adjoin A ({t} : Set B) = ⊤)
    (hG₁ : lowerRamificationGroup A K L B 1 = ⊤) (hG₂ : IsWeaklyRamified A K L B) :
    differentIdeal A B = maximalIdeal B ^ (2 * (Fintype.card Gal(L/K) - 1)) := by
  classical
  rw [differentIdeal_eq_prod_span_sub_of_adjoin_eq_top A K L B ht]
  have hle_iff (m n : ℕ) : maximalIdeal B ^ m ≤ maximalIdeal B ^ n ↔ n ≤ m := by
    rw [← idealOrderIsoENat_symm_apply_coe B m, ← idealOrderIsoENat_symm_apply_coe B n,
      (idealOrderIsoENat B).symm.le_iff_le]
    exact ENat.natCast_le_natCast
  have hfactor : ∀ g ∈ Finset.univ.erase (1 : Gal(L/K)),
      Ideal.span {t - galRestrict A K L B g t} = maximalIdeal B ^ 2 := fun g hg ↦ by
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
    have hmem : t - galRestrict A K L B g t ∈ maximalIdeal B ^ 2 := by
      rw [← neg_sub]; exact Submodule.neg_mem _
        ((mem_lowerRamificationGroup_iff_of_adjoin_eq_top ht g).mp (hG₁ ▸ Subgroup.mem_top g))
    have hnotMem : t - galRestrict A K L B g t ∉ maximalIdeal B ^ 3 := fun hmem3 ↦ hg1 <| by
      rw [← Subgroup.mem_bot, ← isWeaklyRamified_iff.mp hG₂,
        mem_lowerRamificationGroup_iff_of_adjoin_eq_top ht, ← neg_sub]
      exact Submodule.neg_mem _ hmem3
    have hx0 : t - galRestrict A K L B g t ≠ 0 := fun h0 ↦ hnotMem (h0 ▸ Ideal.zero_mem _)
    obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_eq_of_principal B inferInstance
      (Ideal.span {t - galRestrict A K L B g t}) (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
    have h2k : 2 ≤ k := by rwa [← hle_iff, ← hk, Ideal.span_le, Set.singleton_subset_iff]
    have hk3 : ¬ 3 ≤ k := fun hle ↦
      hnotMem (Ideal.pow_le_pow_right hle (hk ▸ Ideal.subset_span (Set.mem_singleton _)))
    rw [hk, show k = 2 by omega]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← pow_mul, mul_comm]
end HilbertFormula
end Algebra

section ZsqrtdLocalizationHelpers
open Polynomial IsLocalRing
private lemma zsqrtd_intLoc_isDVR {d : ℤ} (P : Ideal (Zsqrtd d)) [P.IsPrime]
    (h2 : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P)) := by
  refine IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (P := Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) (fun hbot ↦ ?_) _
  rw [hbot, Ideal.mem_bot] at h2; omega

private lemma zsqrtd_loc_isDVR {d : ℤ} [IsDomain (Zsqrtd d)] {π : Zsqrtd d} (hπ : π ≠ 0)
    (P : Ideal (Zsqrtd d)) [P.IsMaximal] (hP : P = Ideal.span {π}) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  have hft : Algebra.FiniteType ℤ (Zsqrtd d) := ⟨{(⟨0, 1⟩ : Zsqrtd d)}, by
    rw [eq_top_iff]; intro z _
    have hz : z = algebraMap ℤ (Zsqrtd d) z.re + algebraMap ℤ (Zsqrtd d) z.im * ⟨0, 1⟩ := by
      ext <;> simp
    rw [hz]; exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (by simp)))⟩
  have hnoeth : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ (Algebra.FiniteType.isNoetherianRing ℤ _)
  have hmax : maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap (Zsqrtd d) (Localization.AtPrime P) π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P),
      congrArg (Ideal.map (algebraMap (Zsqrtd d) (Localization.AtPrime P))) hP,
      Ideal.map_span, Set.image_singleton]
  have hnf : ¬ IsField (Localization.AtPrime P) := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]; intro h0
    exact hπ (FaithfulSMul.algebraMap_injective (Zsqrtd d) (Localization.AtPrime P)
      (h0.trans (map_zero _).symm))
  exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) hnf).out 1 5).mpr
    (by rw [hmax]; infer_instance)

private lemma isTorsionFree_of_faithfulSMul (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] : Module.IsTorsionFree A B := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r m hrm ↦ ?_
  rw [Algebra.smul_def, mul_eq_zero] at hrm
  exact hrm.imp_left (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mp
section WithAlgebra
variable {d : ℤ} (P : Ideal (Zsqrtd d)) [P.IsMaximal] {A : Type*} [CommRing A] [Algebra ℤ A]
  [IsLocalization.AtPrime A (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P)]
  [Algebra A (Localization.AtPrime P)]
  (halg : ∀ n : ℤ, algebraMap A (Localization.AtPrime P) (algebraMap ℤ A n) =
    algebraMap (Zsqrtd d) (Localization.AtPrime P) (algebraMap ℤ (Zsqrtd d) n))
include halg
private lemma zsqrtdLoc_faithfulSMul [IsDomain A] [IsDomain (Zsqrtd d)] :
    FaithfulSMul A (Localization.AtPrime P) := by
  rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨⟨n, s⟩, hns⟩ :=
    IsLocalization.surj (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P).primeCompl x
  have h0 : algebraMap A (Localization.AtPrime P) (x * algebraMap ℤ A s.1) = 0 := by
    rw [map_mul, RingHom.mem_ker.mp hx, zero_mul]
  rw [hns, halg] at h0
  have hn0 := FaithfulSMul.algebraMap_injective (Zsqrtd d) (Localization.AtPrime P)
    (h0.trans (map_zero _).symm)
  have hx0 : x * algebraMap ℤ A s.1 = 0 := by
    rw [hns, show n = 0 by simpa using congrArg Zsqrtd.re hn0, map_zero]
  exact mul_right_cancel₀ (IsLocalization.map_units A s).ne_zero (hx0.trans (zero_mul _).symm)
variable (hstar : P = Ideal.comap (starRingAut : Zsqrtd d ≃+* Zsqrtd d).toRingHom P)
include hstar
private noncomputable def zsqrtdLocStarAlgEquiv : Localization.AtPrime P ≃ₐ[A]
    Localization.AtPrime P :=
  let τf := Localization.localRingHom P P (starRingAut : Zsqrtd d ≃+* Zsqrtd d).toRingHom hstar
  have hcomp : τf.comp τf = RingHom.id (Localization.AtPrime P) :=
    IsLocalization.ringHom_ext P.primeCompl <| RingHom.ext fun z ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      dsimp only [τf]; rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
      exact congrArg _ (star_star z)
  have hhomA : τf.comp (algebraMap A (Localization.AtPrime P)) =
      algebraMap A (Localization.AtPrime P) :=
    IsLocalization.ringHom_ext (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P).primeCompl <|
      RingHom.ext fun n ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, halg]; dsimp only [τf]
        rw [Localization.localRingHom_to_map]; exact congrArg _ (by simp)
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom τf τf hcomp hcomp) (RingHom.congr_fun hhomA)

private lemma zsqrtdLocStarAlgEquiv_apply (z : Zsqrtd d) :
    zsqrtdLocStarAlgEquiv P halg hstar (algebraMap (Zsqrtd d) (Localization.AtPrime P) z) =
      algebraMap (Zsqrtd d) (Localization.AtPrime P) (star z) :=
  Localization.localRingHom_to_map P P (starRingAut : Zsqrtd d ≃+* Zsqrtd d).toRingHom hstar z
variable [IsDomain (Zsqrtd d)]
private lemma zsqrtdLoc_adjoin_eq_top (a : ℤ) :
    Algebra.adjoin A ({algebraMap (Zsqrtd d) (Localization.AtPrime P) ⟨a, 1⟩} :
      Set (Localization.AtPrime P)) = ⊤ := by
  set B := Localization.AtPrime P; rw [eq_top_iff]; intro y _
  obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl y
  have hsn : s.1.norm ∈ (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P).primeCompl := fun hmem ↦ by
    have hmul : s.1 * star s.1 ∈ P := (Zsqrtd.norm_eq_mul_conj s.1).symm ▸ hmem
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmul with h1 | h2
    · exact s.2 h1
    · have h2' : star s.1 ∈ Ideal.comap (starRingAut : Zsqrtd d ≃+* Zsqrtd d).toRingHom P :=
        hstar ▸ h2
      exact s.2 (by simpa [Ideal.mem_comap] using h2')
  set w := z * star s.1; have hsP : algebraMap ℤ (Zsqrtd d) s.1.norm ∈ P.primeCompl := hsn
  have hy : y = algebraMap A B (IsLocalization.mk' A 1 ⟨s.1.norm, hsn⟩) *
      algebraMap (Zsqrtd d) B w := by
    apply mul_right_cancel₀ (IsLocalization.map_units B ⟨_, hsP⟩).ne_zero
    have hnorm : algebraMap (Zsqrtd d) B (algebraMap ℤ _ s.1.norm) =
        algebraMap (Zsqrtd d) B s.1 * algebraMap (Zsqrtd d) B (star s.1) := by
      rw [← map_mul]; exact congrArg _ (Zsqrtd.norm_eq_mul_conj s.1)
    calc y * algebraMap (Zsqrtd d) B (algebraMap ℤ _ s.1.norm)
      _ = (y * algebraMap (Zsqrtd d) B s.1) * algebraMap (Zsqrtd d) B (star s.1) := by
          rw [mul_assoc, ← hnorm]
      _ = algebraMap (Zsqrtd d) B w := by rw [hzs, ← map_mul]
      _ = (algebraMap A B (IsLocalization.mk' A 1 ⟨s.1.norm, hsn⟩) * algebraMap (Zsqrtd d) B w) *
            algebraMap (Zsqrtd d) B (algebraMap ℤ _ s.1.norm) := by
          rw [mul_right_comm, ← halg s.1.norm, ← map_mul, IsLocalization.mk'_spec, map_one,
            map_one, one_mul]
  have hw_eq : w = algebraMap ℤ (Zsqrtd d) (w.re - a * w.im) +
      algebraMap ℤ (Zsqrtd d) w.im * ⟨a, 1⟩ := by ext <;> simp; ring
  rw [hy, hw_eq, map_add, map_mul, ← halg, ← halg]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.add_mem _
    (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.self_mem_adjoin_singleton _ _)))

private lemma zsqrtdLoc_isIntegral : Algebra.IsIntegral A (Localization.AtPrime P) := by
  refine ⟨fun x ↦ ?_⟩
  have ht : IsIntegral A (algebraMap (Zsqrtd d) (Localization.AtPrime P) ⟨0, 1⟩) :=
    ⟨X ^ 2 - C (algebraMap ℤ A d), by monicity!, by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, halg]; rw [← map_pow, ← map_sub]
      convert map_zero (algebraMap (Zsqrtd d) (Localization.AtPrime P)); ext <;> simp [sq]⟩
  have hx : x ∈ Algebra.adjoin A ({algebraMap (Zsqrtd d) (Localization.AtPrime P) ⟨0, 1⟩} :
      Set (Localization.AtPrime P)) :=
    (zsqrtdLoc_adjoin_eq_top P halg hstar 0).symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact (Set.mem_singleton_iff.mp hz) ▸ ht
  | algebraMap _ => exact isIntegral_algebraMap
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2
section WithFractionRing
variable [IsDomain A] [Algebra (FractionRing A) (FractionRing (Localization.AtPrime P))]
  [IsScalarTower A (FractionRing A) (FractionRing (Localization.AtPrime P))]
private lemma zsqrtdLocFrac_finiteDimensional [Algebra.IsIntegral A (Localization.AtPrime P)] :
    FiniteDimensional (FractionRing A) (FractionRing (Localization.AtPrime P)) := by
  let α : FractionRing (Localization.AtPrime P) :=
    algebraMap (Localization.AtPrime P) _ (algebraMap (Zsqrtd d) (Localization.AtPrime P) ⟨0, 1⟩)
  have htop : IntermediateField.adjoin (FractionRing A) {α} = ⊤ :=
    TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top
      (zsqrtdLoc_adjoin_eq_top P halg hstar 0)
  have hint : IsIntegral (FractionRing A) α :=
    ((Algebra.IsIntegral.isIntegral (R := A)
      (algebraMap (Zsqrtd d) (Localization.AtPrime P) ⟨0, 1⟩)).map
      (IsScalarTower.toAlgHom A (Localization.AtPrime P)
        (FractionRing (Localization.AtPrime P)))).tower_top
  have hfd := IntermediateField.adjoin.finiteDimensional hint; rw [htop] at hfd
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
variable [FiniteDimensional (FractionRing A) (FractionRing (Localization.AtPrime P))]
private lemma zsqrtdLocFrac_isGalois :
    IsGalois (FractionRing A) (FractionRing (Localization.AtPrime P)) := by
  set K := FractionRing A; set L := FractionRing (Localization.AtPrime P)
  have := IsLocalization.AtPrime.faithfulSMul (S := A) ℤ (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P)
  have hcz : CharZero K := ⟨fun m n h ↦ Nat.cast_injective (FaithfulSMul.algebraMap_injective ℤ A
    (by simpa using FaithfulSMul.algebraMap_injective A K (by simpa using h)))⟩
  let α : L := algebraMap (Localization.AtPrime P) L (algebraMap (Zsqrtd d) _ ⟨0, 1⟩)
  have hα : α ^ 2 = algebraMap K L (algebraMap ℤ K d) := by
    dsimp only [α]; rw [IsScalarTower.algebraMap_apply ℤ A K d,
      ← IsScalarTower.algebraMap_apply A K L,
      IsScalarTower.algebraMap_apply A (Localization.AtPrime P) L, halg d, ← map_pow, ← map_pow]
    congr 2; ext <;> simp [sq]
  let p : K[X] := X ^ 2 - C (algebraMap ℤ K d)
  have hp_ne : p ≠ 0 := (monic_X_pow_sub_C (algebraMap ℤ K d) (by decide : 2 ≠ 0)).ne_zero
  have hmap : p.map (algebraMap K L) = (X - C α) * (X - C (-α)) := by
    simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_neg]
    ring_nf; rw [← C_pow, hα]
  have hsp : (p.map (algebraMap K L)).Splits := hmap ▸ (Splits.X_sub_C α).mul (Splits.X_sub_C (-α))
  have hroot : α ∈ p.rootSet L := by rw [mem_rootSet_of_ne hp_ne, aeval_def, ← eval_map, hmap]; simp
  have htop_if : IntermediateField.adjoin K {α} = ⊤ :=
    TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top
      (zsqrtdLoc_adjoin_eq_top P halg hstar 0)
  have hadj : Algebra.adjoin K ({α} : Set L) = ⊤ := by
    have hsub := congrArg IntermediateField.toSubalgebra htop_if
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x, IntermediateField.top_toSubalgebra] at hsub
  have hsf : Polynomial.IsSplittingField K L p :=
    ⟨hsp, eq_top_iff.mpr (hadj ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot))⟩
  have hsep := Algebra.IsSeparable.of_integral K L
  have hnorm : Normal K L := Normal.of_isSplittingField p
  exact IsGalois.mk
variable [Algebra.IsIntegral A (Localization.AtPrime P)]
  [IsDiscreteValuationRing (Localization.AtPrime P)]
private noncomputable def zsqrtdLocConj :
    Gal(FractionRing (Localization.AtPrime P) / FractionRing A) :=
  (galRestrict A (FractionRing A) (FractionRing (Localization.AtPrime P))
    (Localization.AtPrime P)).symm (zsqrtdLocStarAlgEquiv P halg hstar)

private lemma galRestrict_zsqrtdLocConj_apply (z : Zsqrtd d) :
    galRestrict A (FractionRing A) (FractionRing (Localization.AtPrime P)) (Localization.AtPrime P)
      (zsqrtdLocConj P halg hstar) (algebraMap (Zsqrtd d) (Localization.AtPrime P) z) =
      algebraMap (Zsqrtd d) (Localization.AtPrime P) (star z) := by
  dsimp only [zsqrtdLocConj]; rw [MulEquiv.apply_symm_apply, zsqrtdLocStarAlgEquiv_apply]

private lemma zsqrtdLocConj_ne_one : zsqrtdLocConj P halg hstar ≠ 1 := fun h1 ↦ by
  have heq : algebraMap (Zsqrtd d) (Localization.AtPrime P) (star ⟨0, 1⟩) =
      algebraMap (Zsqrtd d) (Localization.AtPrime P) ⟨0, 1⟩ := by
    rw [← galRestrict_zsqrtdLocConj_apply P halg hstar, h1, map_one, AlgEquiv.one_apply]
  have him := congrArg Zsqrtd.im
    (FaithfulSMul.algebraMap_injective (Zsqrtd d) (Localization.AtPrime P) heq)
  dsimp at him; omega

private lemma zsqrtdLoc_gal_eq_one_or_conj
    (g : Gal(FractionRing (Localization.AtPrime P)/FractionRing A)) :
    g = 1 ∨ g = zsqrtdLocConj P halg hstar := by
  set B := Localization.AtPrime P; set σ := galRestrict A (FractionRing A) (FractionRing B) B g
  set iB : B := algebraMap (Zsqrtd d) B ⟨0, 1⟩
  have hadj := zsqrtdLoc_adjoin_eq_top P halg hstar 0
  have hext (τ₁ τ₂ : B ≃ₐ[A] B) (hτ : τ₁ iB = τ₂ iB) : τ₁ = τ₂ := AlgEquiv.ext fun b ↦ by
    have hb : b ∈ Algebra.adjoin A ({iB} : Set B) := hadj.symm ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem z hz => exact (Set.mem_singleton_iff.mp hz) ▸ hτ
    | algebraMap _ => simp
    | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
    | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]
  have hi2 : iB ^ 2 = algebraMap A B (algebraMap ℤ A d) := by
    rw [halg d, ← map_pow]; congr 1; ext <;> simp [sq]
  have hσi : (σ iB - iB) * (σ iB + iB) = 0 := by
    have hsq : (σ iB) ^ 2 = algebraMap A B (algebraMap ℤ A d) := by
      rw [← map_pow, hi2, AlgEquiv.commutes]
    linear_combination hsq - hi2
  rcases mul_eq_zero.mp hσi with hsub | hadd
  · refine Or.inl ((galRestrict A _ _ B).injective ?_)
    rw [map_one]; exact hext σ 1 (sub_eq_zero.mp hsub)
  · refine Or.inr ((galRestrict A _ _ B).injective ?_)
    have hconj : galRestrict A _ _ B (zsqrtdLocConj P halg hstar) iB = -iB := by
      rw [galRestrict_zsqrtdLocConj_apply P halg hstar, ← map_neg]; rfl
    exact hext σ _ ((eq_neg_of_add_eq_zero_left hadd).trans hconj.symm)

private lemma zsqrtdLoc_card_gal :
    Fintype.card Gal(FractionRing (Localization.AtPrime P) / FractionRing A) = 2 := by
  classical
  have huniv : (Finset.univ : Finset Gal(FractionRing (Localization.AtPrime P) / FractionRing A)) =
      {1, zsqrtdLocConj P halg hstar} := by
    ext g; simp [zsqrtdLoc_gal_eq_one_or_conj P halg hstar g]
  rw [← Finset.card_univ, huniv, Finset.card_pair (zsqrtdLocConj_ne_one P halg hstar).symm]

private lemma zsqrtdLoc_isPGroup_gal :
    IsPGroup 2 Gal(FractionRing (Localization.AtPrime P) / FractionRing A) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card, zsqrtdLoc_card_gal P halg hstar]; rfl)
end WithFractionRing
end WithAlgebra
private lemma zsqrtd_comap_eq_span_two {d : ℤ} (P : Ideal (Zsqrtd d)) [P.IsPrime]
    (h2 : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) :
    Ideal.comap (algebraMap ℤ (Zsqrtd d)) P = Ideal.span {(2 : ℤ)} :=
  ((PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2))).symm

private noncomputable def zsqrtdIntLocQuotEquivZModTwo {d : ℤ} (P : Ideal (Zsqrtd d)) [P.IsPrime]
    (h2 : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) :
    (Localization.AtPrime (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) ⧸
      maximalIdeal (Localization.AtPrime (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P))) ≃+* ZMod 2 :=
  have hP₀ := zsqrtd_comap_eq_span_two P h2
  have : (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P).IsMaximal :=
    hP₀ ▸ PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  (IsLocalization.AtPrime.equivQuotMaximalIdeal _ _).symm.toRingEquiv.trans
    ((Ideal.quotEquivOfEq hP₀).trans (Int.quotientSpanNatEquivZMod 2))

private lemma zsqrtd_intLoc_charP {d : ℤ} (P : Ideal (Zsqrtd d)) [P.IsPrime]
    (h2 : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) :
    CharP (Localization.AtPrime (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) ⧸
      maximalIdeal (Localization.AtPrime (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P))) 2 :=
  let e := zsqrtdIntLocQuotEquivZModTwo P h2
  ⟨fun k ↦ by rw [← e.injective.eq_iff, map_natCast, map_zero, ZMod.natCast_eq_zero_iff]⟩

private lemma zsqrtdLoc_map_maximalIdeal_eq_sq {d : ℤ} [IsDomain (Zsqrtd d)]
    (P : Ideal (Zsqrtd d)) [P.IsMaximal] {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℤ A]
    [IsLocalization.AtPrime A (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P)]
    [Algebra A (Localization.AtPrime P)]
    (halg : ∀ n : ℤ, algebraMap A (Localization.AtPrime P) (algebraMap ℤ A n) =
      algebraMap (Zsqrtd d) (Localization.AtPrime P) (algebraMap ℤ (Zsqrtd d) n))
    (h2 : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ (Zsqrtd d)) P)
    {π : Zsqrtd d} (hP : P = Ideal.span {π}) (u : (Zsqrtd d)ˣ)
    (hu : π ^ 2 * (u : Zsqrtd d) = algebraMap ℤ (Zsqrtd d) 2) :
    (maximalIdeal A).map (algebraMap A (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) ^ 2 := by
  have hmaxA : maximalIdeal A = Ideal.span {algebraMap ℤ A 2} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.comap (algebraMap ℤ (Zsqrtd d)) P) A,
      congrArg (Ideal.map _) (zsqrtd_comap_eq_span_two P h2), Ideal.map_span, Set.image_singleton]
  have hmaxB : maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap (Zsqrtd d) (Localization.AtPrime P) π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P _, congrArg (Ideal.map _) hP, Ideal.map_span,
      Set.image_singleton]
  rw [hmaxA, Ideal.map_span, Set.image_singleton, halg 2, hmaxB, Ideal.span_singleton_pow,
    ← map_pow, eq_comm]
  refine Ideal.span_singleton_eq_span_singleton.mpr
    ⟨Units.map (algebraMap (Zsqrtd d) (Localization.AtPrime P)).toMonoidHom u, ?_⟩
  change _ * algebraMap (Zsqrtd d) _ u = _; rw [← map_mul, hu]
end ZsqrtdLocalizationHelpers

namespace GaussianInt
/-- The prime ideal `(1 + i)` of `ℤ[i]`. -/
def idealOneAddI : Ideal GaussianInt := Ideal.span {(⟨1, 1⟩ : GaussianInt)}

/-- Definitional unfolding of `idealOneAddI`. -/
theorem idealOneAddI_def : idealOneAddI = Ideal.span {(⟨1, 1⟩ : GaussianInt)} := (rfl)

/-- The ideal `(1 + i)` of `ℤ[i]` is maximal because `N(1 + i) = 2` is prime. -/
scoped instance instIsMaximalIdealOneAddI : idealOneAddI.IsMaximal := by
  refine PrincipalIdealRing.isMaximal_of_irreducible
    ⟨fun h ↦ by have := Zsqrtd.norm_eq_one_iff.mpr h; revert this; decide, fun a b hab ↦ ?_⟩
  have hn : a.norm.natAbs * b.norm.natAbs = 2 := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]; decide
  have h1 : a.norm.natAbs = 1 ∨ b.norm.natAbs = 1 := by
    by_contra! h
    have ha : a.norm.natAbs ≠ 0 := fun h0 ↦ absurd (by rwa [h0, zero_mul] at hn) (by decide)
    have hb : b.norm.natAbs ≠ 0 := fun h0 ↦ absurd (by rwa [h0, mul_zero] at hn) (by decide)
    nlinarith [show 2 ≤ a.norm.natAbs by omega, show 2 ≤ b.norm.natAbs by omega]
  exact h1.imp Zsqrtd.norm_eq_one_iff.mp Zsqrtd.norm_eq_one_iff.mp

/-- The prime ideal `(1 + i)` of `ℤ[i]` is stable under complex conjugation. -/
theorem idealOneAddI_comap_star : idealOneAddI =
    Ideal.comap (starRingAut : GaussianInt ≃+* GaussianInt) idealOneAddI := by
  refine instIsMaximalIdealOneAddI.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) ?_
  rw [idealOneAddI_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    Ideal.mem_comap, Ideal.mem_span_singleton]
  exact ⟨⟨0, -1⟩, by ext <;> decide⟩

private lemma hstarOneAddI : idealOneAddI =
    Ideal.comap (starRingAut : GaussianInt ≃+* GaussianInt).toRingHom idealOneAddI :=
  idealOneAddI_comap_star

private lemma two_mem_comap_idealOneAddI :
    (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ GaussianInt) idealOneAddI :=
  Ideal.mem_span_singleton.mpr ⟨⟨1, -1⟩, by ext <;> decide⟩

/-- The prime ideal `(1 + i)` of `ℤ[i]` contracts to `(2)` in `ℤ`. -/
theorem comap_idealOneAddI_eq_span_two : Ideal.comap (algebraMap ℤ GaussianInt) idealOneAddI =
    Ideal.span {(2 : ℤ)} := zsqrtd_comap_eq_span_two _ two_mem_comap_idealOneAddI

/-- The `2`-adic localization `ℤ_{(2)}`, realized at `(1 + i)ℤ[i] ∩ ℤ`. -/
abbrev IntLocTwo : Type :=
  Localization.AtPrime (Ideal.comap (algebraMap ℤ GaussianInt) idealOneAddI)

/-- The `(1 + i)`-adic localization `ℤ[i]_{(1 + i)}`. -/
abbrev LocOneAddI : Type := Localization.AtPrime idealOneAddI

/-- `IntLocTwo` is a discrete valuation ring. -/
scoped instance instIsDiscreteValuationRingIntLocTwo : IsDiscreteValuationRing IntLocTwo :=
  zsqrtd_intLoc_isDVR idealOneAddI two_mem_comap_idealOneAddI

/-- `LocOneAddI` is a discrete valuation ring. -/
scoped instance instIsDiscreteValuationRingLocOneAddI : IsDiscreteValuationRing LocOneAddI :=
  zsqrtd_loc_isDVR (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0) idealOneAddI idealOneAddI_def

/-- Canonical `IntLocTwo`-algebra structure on `LocOneAddI`. -/
noncomputable scoped instance instAlgebraIntLocTwoLocOneAddI : Algebra IntLocTwo LocOneAddI :=
  (Localization.localRingHom _ idealOneAddI (algebraMap ℤ GaussianInt) rfl).toAlgebra

private lemma algebraMap_intLocTwo_locOneAddI (n : ℤ) :
    algebraMap IntLocTwo LocOneAddI (algebraMap ℤ IntLocTwo n) =
      algebraMap GaussianInt LocOneAddI (algebraMap ℤ GaussianInt n) :=
  Localization.localRingHom_to_map _ idealOneAddI _ rfl n

/-- `FaithfulSMul` instance for `IntLocTwo →+* LocOneAddI`. -/
scoped instance instFaithfulSMulIntLocTwoLocOneAddI : FaithfulSMul IntLocTwo LocOneAddI :=
  zsqrtdLoc_faithfulSMul idealOneAddI algebraMap_intLocTwo_locOneAddI

/-- `LocOneAddI` is torsion-free over `IntLocTwo`. -/
scoped instance instIsTorsionFreeIntLocTwoLocOneAddI :
    Module.IsTorsionFree IntLocTwo LocOneAddI :=
  isTorsionFree_of_faithfulSMul _ _

/-- Induced `FractionRing IntLocTwo`-algebra structure on `FractionRing LocOneAddI`. -/
noncomputable scoped instance instAlgebraFractionRingLocOneAddI :
    Algebra (FractionRing IntLocTwo) (FractionRing LocOneAddI) :=
  FractionRing.liftAlgebra IntLocTwo (FractionRing LocOneAddI)

/-- Scalar tower compatibility for `IntLocTwo` and its fraction-ring extension. -/
scoped instance instIsScalarTowerIntLocTwoFractionRing :
    IsScalarTower IntLocTwo (FractionRing IntLocTwo) (FractionRing LocOneAddI) :=
  FractionRing.isScalarTower_liftAlgebra IntLocTwo (FractionRing LocOneAddI)

/-- `LocOneAddI` is integral over `IntLocTwo`. -/
scoped instance instIsIntegralIntLocTwoLocOneAddI : Algebra.IsIntegral IntLocTwo LocOneAddI :=
  zsqrtdLoc_isIntegral _ algebraMap_intLocTwo_locOneAddI hstarOneAddI

/-- `FractionRing LocOneAddI` is finite-dimensional over `FractionRing IntLocTwo`. -/
scoped instance instFiniteDimensionalFractionRingLocOneAddI :
    FiniteDimensional (FractionRing IntLocTwo) (FractionRing LocOneAddI) :=
  zsqrtdLocFrac_finiteDimensional _ algebraMap_intLocTwo_locOneAddI hstarOneAddI

/-- `FractionRing LocOneAddI` is Galois over `FractionRing IntLocTwo`. -/
scoped instance instIsGaloisFractionRingLocOneAddI :
    IsGalois (FractionRing IntLocTwo) (FractionRing LocOneAddI) :=
  zsqrtdLocFrac_isGalois _ algebraMap_intLocTwo_locOneAddI hstarOneAddI

/-- The Galois group `Gal(Frac(ℤ[i]_{(1 + i)}) / Frac(ℤ_{(2)}))` is nontrivial. -/
theorem nontrivial_gal_locOneAddI :
    Nontrivial Gal(FractionRing LocOneAddI/FractionRing IntLocTwo) :=
  ⟨⟨zsqrtdLocConj _ algebraMap_intLocTwo_locOneAddI hstarOneAddI, 1,
    zsqrtdLocConj_ne_one _ algebraMap_intLocTwo_locOneAddI hstarOneAddI⟩⟩
attribute [scoped instance] nontrivial_gal_locOneAddI
/-- The Galois group `Gal(Frac(ℤ[i]_{(1 + i)}) / Frac(ℤ_{(2)}))` has order `2`. -/
theorem card_gal_locOneAddI :
    Fintype.card Gal(FractionRing LocOneAddI/FractionRing IntLocTwo) = 2 :=
  zsqrtdLoc_card_gal _ algebraMap_intLocTwo_locOneAddI hstarOneAddI

/-- `Gal(Frac(ℤ[i]_{(1 + i)}) / Frac(ℤ_{(2)}))` is a `2`-group. -/
theorem isPGroup_gal_locOneAddI : IsPGroup 2 Gal(FractionRing LocOneAddI/FractionRing IntLocTwo) :=
  zsqrtdLoc_isPGroup_gal _ algebraMap_intLocTwo_locOneAddI hstarOneAddI

/-- Canonical ring isomorphism `(IntLocTwo ⧸ 𝔪) ≃+* ZMod 2` on the residue field of `ℤ_{(2)}`. -/
noncomputable def quotientMaximalIdealIntLocTwoEquivZModTwo :
    (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo) ≃+* ZMod 2 :=
  zsqrtdIntLocQuotEquivZModTwo idealOneAddI two_mem_comap_idealOneAddI

/-- Inverse of `quotientMaximalIdealIntLocTwoEquivZModTwo` is the canonical `ZMod 2` cast. -/
@[simp, grind =] theorem quotientMaximalIdealIntLocTwoEquivZModTwo_symm_apply (x : ZMod 2) :
    quotientMaximalIdealIntLocTwoEquivZModTwo.symm x = ZMod.cast x := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
  exacts [(map_zero _).trans Nat.cast_zero.symm, (map_one _).trans Nat.cast_one.symm]

/-- `quotientMaximalIdealIntLocTwoEquivZModTwo` reduces `mk' n s` (`2 ∤ s`) to `(n : ZMod 2)`. -/
@[simp, grind =] theorem quotientMaximalIdealIntLocTwoEquivZModTwo_apply_mk_mk' (n : ℤ)
    (s : (Ideal.comap (algebraMap ℤ GaussianInt) idealOneAddI).primeCompl) :
    quotientMaximalIdealIntLocTwoEquivZModTwo
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal IntLocTwo)
        (IsLocalization.mk' IntLocTwo n s)) = n := by
  have hs_not : ¬ (2 : ℤ) ∣ s.1 := fun hdvd ↦
    s.2 ((SetLike.ext_iff.mp comap_idealOneAddI_eq_span_two s.1).mpr
      (Ideal.mem_span_singleton.mpr hdvd))
  have hs1 : (s.1 : ZMod 2) = 1 :=
    (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ fun h0 ↦
      hs_not ((ZMod.intCast_zmod_eq_zero_iff_dvd s.1 2).mp h0)
  have hq := congrArg (fun y ↦ quotientMaximalIdealIntLocTwoEquivZModTwo (Ideal.Quotient.mk _ y))
    (IsLocalization.mk'_spec' IntLocTwo n s)
  simpa only [map_mul, eq_intCast, map_intCast, hs1, one_mul] using hq

/-- The residue field of `IntLocTwo` has characteristic `2`. -/
theorem charP_quotient_maximalIdeal_intLocTwo :
    CharP (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo) 2 :=
  zsqrtd_intLoc_charP _ two_mem_comap_idealOneAddI
attribute [scoped instance] charP_quotient_maximalIdeal_intLocTwo
/-- `LocOneAddI` is monogenic over `IntLocTwo`, generated by the image of `1 + i`. -/
theorem adjoin_locOneAddI_oneAddI_eq_top :
    Algebra.adjoin IntLocTwo ({algebraMap GaussianInt LocOneAddI ⟨1, 1⟩} : Set LocOneAddI) = ⊤ :=
  zsqrtdLoc_adjoin_eq_top _ algebraMap_intLocTwo_locOneAddI hstarOneAddI 1

/-- The image of `1 + i` lies in the maximal ideal of `LocOneAddI`. -/
theorem oneAddI_mem_maximalIdeal_locOneAddI :
    algebraMap GaussianInt LocOneAddI ⟨1, 1⟩ ∈ IsLocalRing.maximalIdeal LocOneAddI := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal idealOneAddI LocOneAddI]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

private lemma notMem_maximalIdeal_pow_locOneAddI {z : GaussianInt} {n : ℕ}
    (hndvd : ¬ (2 : ℤ) ^ n ∣ z.norm) :
    algebraMap GaussianInt LocOneAddI z ∉ IsLocalRing.maximalIdeal LocOneAddI ^ n := fun hmem ↦ by
  have hu : z ∈ (IsLocalRing.maximalIdeal LocOneAddI ^ n).under GaussianInt :=
    Ideal.mem_comap.mpr hmem
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow idealOneAddI LocOneAddI n,
    idealOneAddI_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
  obtain ⟨c, hc⟩ := hu; have hn := congrArg (Zsqrtd.normMonoidHom (d := -1)) hc
  rw [map_mul, map_pow] at hn
  exact hndvd ⟨c.norm, by simpa [Zsqrtd.normMonoidHom, Zsqrtd.norm] using hn⟩

/-- The image of `1 + i` is a uniformizer of `LocOneAddI`, hence does not lie in `𝔪^2`. -/
theorem oneAddI_notMem_maximalIdeal_sq_locOneAddI :
    algebraMap GaussianInt LocOneAddI ⟨1, 1⟩ ∉ IsLocalRing.maximalIdeal LocOneAddI ^ 2 :=
  notMem_maximalIdeal_pow_locOneAddI (by decide)

/-- Total ramification of `(2)` in `ℤ[i]_{(1 + i)}`: the extended maximal ideal is `𝔪^2`. -/
theorem map_maximalIdeal_intLocTwo :
    (IsLocalRing.maximalIdeal IntLocTwo).map (algebraMap IntLocTwo LocOneAddI) =
      IsLocalRing.maximalIdeal LocOneAddI ^ 2 :=
  zsqrtdLoc_map_maximalIdeal_eq_sq idealOneAddI algebraMap_intLocTwo_locOneAddI
    two_mem_comap_idealOneAddI idealOneAddI_def ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩ (by decide)

/-- The inertia group `G_0` of `ℤ[i]_{(1 + i)} / ℤ_{(2)}` equals `⊤`. -/
theorem lowerRamificationGroup_locOneAddI_zero : Algebra.lowerRamificationGroup IntLocTwo
      (FractionRing IntLocTwo) (FractionRing LocOneAddI) LocOneAddI 0 = ⊤ :=
  Algebra.lowerRamificationGroup_zero_eq_top_of_mem_maximalIdeal adjoin_locOneAddI_oneAddI_eq_top
    oneAddI_mem_maximalIdeal_locOneAddI

/-- The first lower ramification group `G_1` of `ℤ[i]_{(1 + i)} / ℤ_{(2)}` equals `⊤`. -/
theorem lowerRamificationGroup_locOneAddI_one :
    Algebra.lowerRamificationGroup IntLocTwo (FractionRing IntLocTwo)
      (FractionRing LocOneAddI) LocOneAddI 1 = ⊤ := by
  ext g; simp only [Subgroup.mem_top, iff_true]
  rcases zsqrtdLoc_gal_eq_one_or_conj idealOneAddI algebraMap_intLocTwo_locOneAddI
      hstarOneAddI g with rfl | rfl
  · exact Subgroup.one_mem _
  · rw [Algebra.mem_lowerRamificationGroup_iff_of_adjoin_eq_top adjoin_locOneAddI_oneAddI_eq_top]
    set τ := zsqrtdLocConj _ algebraMap_intLocTwo_locOneAddI hstarOneAddI
    have hsub : galRestrict IntLocTwo (FractionRing IntLocTwo) (FractionRing LocOneAddI) LocOneAddI
        τ (algebraMap GaussianInt LocOneAddI ⟨1, 1⟩) - algebraMap GaussianInt LocOneAddI ⟨1, 1⟩ =
        algebraMap GaussianInt LocOneAddI ⟨-1, 0⟩ *
          (algebraMap GaussianInt LocOneAddI ⟨1, 1⟩) ^ 2 := by
      dsimp only [τ]; rw [galRestrict_zsqrtdLocConj_apply, ← map_sub, ← map_pow, ← map_mul]
      exact congrArg _ (by decide)
    exact hsub ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow oneAddI_mem_maximalIdeal_locOneAddI 2)

/-- The dyadic Gaussian localization `ℤ[i]_{(1 + i)} / ℤ_{(2)}` is wildly ramified (`G_1 ≠ ⊥`). -/
theorem isWildlyRamified_locOneAddI : Algebra.IsWildlyRamified IntLocTwo (FractionRing IntLocTwo)
      (FractionRing LocOneAddI) LocOneAddI :=
  Algebra.isWildlyRamified_of_lowerRamificationGroup_one_eq_top
    lowerRamificationGroup_locOneAddI_one

/-- The dyadic Gaussian localization `ℤ[i]_{(1 + i)} / ℤ_{(2)}` is weakly ramified (`G_2 = ⊥`). -/
theorem isWeaklyRamified_locOneAddI : Algebra.IsWeaklyRamified IntLocTwo (FractionRing IntLocTwo)
      (FractionRing LocOneAddI) LocOneAddI := by
  rw [Algebra.isWeaklyRamified_iff, eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  rcases zsqrtdLoc_gal_eq_one_or_conj idealOneAddI algebraMap_intLocTwo_locOneAddI
      hstarOneAddI g with rfl | rfl
  · rfl
  · exfalso
    have hmem := (Algebra.mem_lowerRamificationGroup_iff_of_adjoin_eq_top
      adjoin_locOneAddI_oneAddI_eq_top _).mp hg
    set τ := zsqrtdLocConj _ algebraMap_intLocTwo_locOneAddI hstarOneAddI
    have hsub : galRestrict IntLocTwo (FractionRing IntLocTwo) (FractionRing LocOneAddI) LocOneAddI
        τ (algebraMap GaussianInt LocOneAddI ⟨1, 1⟩) - algebraMap GaussianInt LocOneAddI ⟨1, 1⟩ =
        algebraMap GaussianInt LocOneAddI ⟨0, -2⟩ := by
      dsimp only [τ]; rw [galRestrict_zsqrtdLocConj_apply, ← map_sub]; exact congrArg _ (by decide)
    exact notMem_maximalIdeal_pow_locOneAddI (n := 3) (by decide) (hsub ▸ hmem)

/-- Viewed over its field base `Frac(ℤ_{(2)})`, `Frac(ℤ[i]_{(1 + i)})` is not wildly ramified. -/
theorem not_isWildlyRamified_fractionRing_locOneAddI : ¬ Algebra.IsWildlyRamified
      (FractionRing IntLocTwo) (FractionRing IntLocTwo) (FractionRing LocOneAddI)
      (FractionRing LocOneAddI) := Algebra.not_isWildlyRamified_self _ _
end GaussianInt

namespace Zsqrtd
/-- The quadratic integer ring `ℤ[√2]`. -/
abbrev ZsqrtdTwo : Type := Zsqrtd (2 : ℕ)

/-- `2` is not a square in `ℕ`. -/
scoped instance instNonsquareTwo : Nonsquare 2 := ⟨fun n h ↦ by
  rcases lt_trichotomy n 1 with hn | rfl | hn
  · interval_cases n; omega
  · omega
  · nlinarith⟩

/-- The prime ideal `(√2)` of `ℤ[√2]`. -/
def idealSqrtTwo : Ideal ZsqrtdTwo := Ideal.span {(⟨0, 1⟩ : ZsqrtdTwo)}

/-- Definitional unfolding of `idealSqrtTwo`. -/
theorem idealSqrtTwo_def : idealSqrtTwo = Ideal.span {(⟨0, 1⟩ : ZsqrtdTwo)} := (rfl)

/-- Maximality of `(√2)` in `ℤ[√2]`. -/
scoped instance instIsMaximalIdealSqrtTwo : idealSqrtTwo.IsMaximal := by
  rw [Ideal.isMaximal_iff]; refine ⟨fun h ↦ ?_, fun J x hIJ hx hxJ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
    have hre := congrArg Zsqrtd.re hc; dsimp at hre; omega
  · have hodd : x.re % 2 = 1 := by
      by_contra h2; apply hx; refine Ideal.mem_span_singleton.mpr ⟨⟨x.im, x.re / 2⟩, ?_⟩
      ext <;> dsimp <;> omega
    have h1 : (1 : ZsqrtdTwo) = x - ⟨0, 1⟩ * ⟨x.im, x.re / 2⟩ := by ext <;> dsimp <;> omega
    exact h1 ▸ J.sub_mem hxJ (hIJ (Ideal.mem_span_singleton.mpr ⟨⟨x.im, x.re / 2⟩, rfl⟩))

/-- The prime ideal `(√2)` of `ℤ[√2]` is stable under conjugation `a + b√2 ↦ a - b√2`. -/
theorem idealSqrtTwo_comap_star :
    idealSqrtTwo = Ideal.comap (starRingAut : ZsqrtdTwo ≃+* ZsqrtdTwo) idealSqrtTwo := by
  refine instIsMaximalIdealSqrtTwo.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) ?_
  rw [idealSqrtTwo_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    Ideal.mem_comap, Ideal.mem_span_singleton]
  exact ⟨⟨-1, 0⟩, by ext <;> decide⟩

private lemma hstarSqrtTwo : idealSqrtTwo =
    Ideal.comap (starRingAut : ZsqrtdTwo ≃+* ZsqrtdTwo).toRingHom idealSqrtTwo :=
  idealSqrtTwo_comap_star

private lemma two_mem_comap_idealSqrtTwo :
    (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ ZsqrtdTwo) idealSqrtTwo :=
  Ideal.mem_span_singleton.mpr ⟨⟨0, 1⟩, by ext <;> decide⟩

/-- The prime ideal `(√2)` of `ℤ[√2]` contracts to `(2)` in `ℤ`. -/
theorem comap_idealSqrtTwo_eq_span_two : Ideal.comap (algebraMap ℤ ZsqrtdTwo) idealSqrtTwo =
    Ideal.span {(2 : ℤ)} := zsqrtd_comap_eq_span_two _ two_mem_comap_idealSqrtTwo

/-- The `2`-adic localization `ℤ_{((√2) ∩ ℤ)} = ℤ_{(2)}`. -/
abbrev IntLocTwoSqrtTwo : Type :=
  Localization.AtPrime (Ideal.comap (algebraMap ℤ ZsqrtdTwo) idealSqrtTwo)

/-- The `(√2)`-adic localization `ℤ[√2]_{(√2)}`. -/
abbrev LocSqrtTwo : Type := Localization.AtPrime idealSqrtTwo

/-- `IntLocTwoSqrtTwo` is a discrete valuation ring. -/
scoped instance instIsDiscreteValuationRingIntLocTwoSqrtTwo :
    IsDiscreteValuationRing IntLocTwoSqrtTwo :=
  zsqrtd_intLoc_isDVR idealSqrtTwo two_mem_comap_idealSqrtTwo

/-- `LocSqrtTwo` is a discrete valuation ring. -/
scoped instance instIsDiscreteValuationRingLocSqrtTwo : IsDiscreteValuationRing LocSqrtTwo :=
  zsqrtd_loc_isDVR (by decide : (⟨0, 1⟩ : ZsqrtdTwo) ≠ 0) idealSqrtTwo idealSqrtTwo_def

/-- Canonical `IntLocTwoSqrtTwo`-algebra structure on `LocSqrtTwo`. -/
noncomputable scoped instance instAlgebraIntLocTwoSqrtTwoLocSqrtTwo :
    Algebra IntLocTwoSqrtTwo LocSqrtTwo :=
  (Localization.localRingHom _ idealSqrtTwo (algebraMap ℤ ZsqrtdTwo) rfl).toAlgebra

private lemma algebraMap_intLocTwoSqrtTwo_locSqrtTwo (n : ℤ) :
    algebraMap IntLocTwoSqrtTwo LocSqrtTwo (algebraMap ℤ IntLocTwoSqrtTwo n) =
      algebraMap ZsqrtdTwo LocSqrtTwo (algebraMap ℤ ZsqrtdTwo n) :=
  Localization.localRingHom_to_map _ idealSqrtTwo _ rfl n

/-- `FaithfulSMul` instance for `IntLocTwoSqrtTwo →+* LocSqrtTwo`. -/
scoped instance instFaithfulSMulIntLocTwoSqrtTwoLocSqrtTwo :
    FaithfulSMul IntLocTwoSqrtTwo LocSqrtTwo :=
  zsqrtdLoc_faithfulSMul idealSqrtTwo algebraMap_intLocTwoSqrtTwo_locSqrtTwo

/-- `LocSqrtTwo` is torsion-free over `IntLocTwoSqrtTwo`. -/
scoped instance instIsTorsionFreeIntLocTwoSqrtTwoLocSqrtTwo :
    Module.IsTorsionFree IntLocTwoSqrtTwo LocSqrtTwo := isTorsionFree_of_faithfulSMul _ _

/-- Induced `FractionRing IntLocTwoSqrtTwo`-algebra structure on `FractionRing LocSqrtTwo`. -/
noncomputable scoped instance instAlgebraFractionRingLocSqrtTwo :
    Algebra (FractionRing IntLocTwoSqrtTwo) (FractionRing LocSqrtTwo) :=
  FractionRing.liftAlgebra IntLocTwoSqrtTwo (FractionRing LocSqrtTwo)

/-- Scalar tower compatibility for `IntLocTwoSqrtTwo` and its fraction-ring extension. -/
scoped instance instIsScalarTowerIntLocTwoSqrtTwoFractionRing :
    IsScalarTower IntLocTwoSqrtTwo (FractionRing IntLocTwoSqrtTwo) (FractionRing LocSqrtTwo) :=
  FractionRing.isScalarTower_liftAlgebra IntLocTwoSqrtTwo (FractionRing LocSqrtTwo)

/-- `LocSqrtTwo` is integral over `IntLocTwoSqrtTwo`. -/
scoped instance instIsIntegralIntLocTwoSqrtTwoLocSqrtTwo :
    Algebra.IsIntegral IntLocTwoSqrtTwo LocSqrtTwo :=
  zsqrtdLoc_isIntegral _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo

/-- `FractionRing LocSqrtTwo` is finite-dimensional over `FractionRing IntLocTwoSqrtTwo`. -/
scoped instance instFiniteDimensionalFractionRingLocSqrtTwo :
    FiniteDimensional (FractionRing IntLocTwoSqrtTwo) (FractionRing LocSqrtTwo) :=
  zsqrtdLocFrac_finiteDimensional _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo

/-- `FractionRing LocSqrtTwo` is Galois over `FractionRing IntLocTwoSqrtTwo`. -/
scoped instance instIsGaloisFractionRingLocSqrtTwo :
    IsGalois (FractionRing IntLocTwoSqrtTwo) (FractionRing LocSqrtTwo) :=
  zsqrtdLocFrac_isGalois _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo

/-- The Galois group `Gal(Frac(ℤ[√2]_{(√2)}) / Frac(ℤ_{(2)}))` is nontrivial. -/
theorem nontrivial_gal_locSqrtTwo :
    Nontrivial Gal(FractionRing LocSqrtTwo/FractionRing IntLocTwoSqrtTwo) :=
  ⟨⟨zsqrtdLocConj _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo, 1,
    zsqrtdLocConj_ne_one _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo⟩⟩
attribute [scoped instance] nontrivial_gal_locSqrtTwo
/-- The Galois group `Gal(Frac(ℤ[√2]_{(√2)}) / Frac(ℤ_{(2)}))` has order `2`. -/
theorem card_gal_locSqrtTwo :
    Fintype.card Gal(FractionRing LocSqrtTwo/FractionRing IntLocTwoSqrtTwo) = 2 :=
  zsqrtdLoc_card_gal _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo

/-- `Gal(Frac(ℤ[√2]_{(√2)}) / Frac(ℤ_{(2)}))` is a `2`-group. -/
theorem isPGroup_gal_locSqrtTwo :
    IsPGroup 2 Gal(FractionRing LocSqrtTwo/FractionRing IntLocTwoSqrtTwo) :=
  zsqrtdLoc_isPGroup_gal _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo

/-- The residue field of `IntLocTwoSqrtTwo` has characteristic `2`. -/
theorem charP_quotient_maximalIdeal_intLocTwoSqrtTwo :
    CharP (IntLocTwoSqrtTwo ⧸ IsLocalRing.maximalIdeal IntLocTwoSqrtTwo) 2 :=
  zsqrtd_intLoc_charP idealSqrtTwo two_mem_comap_idealSqrtTwo
attribute [scoped instance] charP_quotient_maximalIdeal_intLocTwoSqrtTwo
/-- `LocSqrtTwo` is monogenic over `IntLocTwoSqrtTwo`, generated by the image of `√2`. -/
theorem adjoin_locSqrtTwo_sqrtTwo_eq_top :
    Algebra.adjoin IntLocTwoSqrtTwo
      ({algebraMap ZsqrtdTwo LocSqrtTwo ⟨0, 1⟩} : Set LocSqrtTwo) = ⊤ :=
  zsqrtdLoc_adjoin_eq_top _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo 0

/-- Total ramification of `(2)` in `ℤ[√2]_{(√2)}`: the extended maximal ideal is `𝔪^2`. -/
theorem map_maximalIdeal_intLocTwoSqrtTwo :
    (IsLocalRing.maximalIdeal IntLocTwoSqrtTwo).map (algebraMap IntLocTwoSqrtTwo LocSqrtTwo) =
      IsLocalRing.maximalIdeal LocSqrtTwo ^ 2 :=
  zsqrtdLoc_map_maximalIdeal_eq_sq idealSqrtTwo algebraMap_intLocTwoSqrtTwo_locSqrtTwo
    two_mem_comap_idealSqrtTwo idealSqrtTwo_def 1 (by decide)

/-- There exists `1 ≠ σ ∈ G_2` in the ramification filtration of `ℤ[√2]_{(√2)} / ℤ_{(2)}`. -/
theorem exists_mem_lowerRamificationGroup_two_ne_one_locSqrtTwo :
    ∃ σ ∈ Algebra.lowerRamificationGroup IntLocTwoSqrtTwo (FractionRing IntLocTwoSqrtTwo)
      (FractionRing LocSqrtTwo) LocSqrtTwo 2, σ ≠ 1 := by
  refine ⟨zsqrtdLocConj _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo, ?_,
    zsqrtdLocConj_ne_one _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo⟩
  rw [Algebra.mem_lowerRamificationGroup_iff_of_adjoin_eq_top adjoin_locSqrtTwo_sqrtTwo_eq_top]
  set σ := zsqrtdLocConj _ algebraMap_intLocTwoSqrtTwo_locSqrtTwo hstarSqrtTwo
  have hsub : galRestrict IntLocTwoSqrtTwo (FractionRing IntLocTwoSqrtTwo)
      (FractionRing LocSqrtTwo) LocSqrtTwo σ (algebraMap ZsqrtdTwo LocSqrtTwo ⟨0, 1⟩) -
      algebraMap ZsqrtdTwo LocSqrtTwo ⟨0, 1⟩ = -(algebraMap ZsqrtdTwo LocSqrtTwo ⟨0, 1⟩) ^ 3 := by
    dsimp only [σ]; rw [galRestrict_zsqrtdLocConj_apply, ← map_sub, ← map_pow, ← map_neg]
    exact congrArg _ (by decide)
  have htMem : algebraMap ZsqrtdTwo LocSqrtTwo ⟨0, 1⟩ ∈ IsLocalRing.maximalIdeal LocSqrtTwo := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal idealSqrtTwo LocSqrtTwo]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  exact hsub ▸ Submodule.neg_mem _ (Ideal.pow_mem_pow htMem 3)

/-- The dyadic extension `ℤ[√2]_{(√2)} / ℤ_{(2)}` is not weakly ramified (`G_2 ≠ ⊥`). -/
theorem not_isWeaklyRamified_locSqrtTwo : ¬ Algebra.IsWeaklyRamified IntLocTwoSqrtTwo
      (FractionRing IntLocTwoSqrtTwo) (FractionRing LocSqrtTwo) LocSqrtTwo :=
  let ⟨_, hσ, hne⟩ := exists_mem_lowerRamificationGroup_two_ne_one_locSqrtTwo
  Algebra.not_isWeaklyRamified_of_ne_one hσ hne
end Zsqrtd

namespace Algebra
section
open scoped GaussianInt Zsqrtd
/-- Concrete positive witness for `IsWildlyRamified` on `ℤ[i]_{(1 + i)} / ℤ_{(2)}`. -/
theorem exists_isWildlyRamified :
    ∃ (A K L B : Type) (cA : CommRing A) (fK : Field K) (fL : Field L) (cB : CommRing B) (aAK :
      Algebra A K) (aKL : Algebra K L) (aAL : Algebra A L) (s1 : IsScalarTower A K L) (aBL : Algebra
      B L) (aAB : Algebra A B) (s2 : IsScalarTower A B L) (fr : IsFractionRing A K) (ic :
      IsIntegralClosure B A L) (alg : Algebra.IsAlgebraic K L) (loc : IsLocalRing B),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        @IsWildlyRamified A K L B cA fK fL cB aAK aKL aAL s1 aBL aAB s2 fr ic alg loc :=
  ⟨GaussianInt.IntLocTwo, FractionRing GaussianInt.IntLocTwo, FractionRing GaussianInt.LocOneAddI,
    GaussianInt.LocOneAddI, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    GaussianInt.nontrivial_gal_locOneAddI, GaussianInt.isWildlyRamified_locOneAddI⟩

/-- Concrete non-tautology witness (`¬ IsWildlyRamified`) on a nontrivial Galois extension. -/
theorem exists_not_isWildlyRamified :
    ∃ (A K L B : Type) (cA : CommRing A) (fK : Field K) (fL : Field L) (cB : CommRing B) (aAK :
      Algebra A K) (aKL : Algebra K L) (aAL : Algebra A L) (s1 : IsScalarTower A K L) (aBL : Algebra
      B L) (aAB : Algebra A B) (s2 : IsScalarTower A B L) (fr : IsFractionRing A K) (ic :
      IsIntegralClosure B A L) (alg : Algebra.IsAlgebraic K L) (loc : IsLocalRing B),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        ¬ @IsWildlyRamified A K L B cA fK fL cB aAK aKL aAL s1 aBL aAB s2 fr ic alg loc :=
  ⟨FractionRing GaussianInt.IntLocTwo, FractionRing GaussianInt.IntLocTwo, FractionRing
    GaussianInt.LocOneAddI, FractionRing GaussianInt.LocOneAddI, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, GaussianInt.nontrivial_gal_locOneAddI,
    GaussianInt.not_isWildlyRamified_fractionRing_locOneAddI⟩

/-- Concrete positive witness for `IsWeaklyRamified` on `ℤ[i]_{(1 + i)} / ℤ_{(2)}`. -/
theorem exists_isWeaklyRamified :
    ∃ (A K L B : Type) (cA : CommRing A) (fK : Field K) (fL : Field L) (cB : CommRing B) (aAK :
      Algebra A K) (aKL : Algebra K L) (aAL : Algebra A L) (s1 : IsScalarTower A K L) (aBL : Algebra
      B L) (aAB : Algebra A B) (s2 : IsScalarTower A B L) (fr : IsFractionRing A K) (ic :
      IsIntegralClosure B A L) (alg : Algebra.IsAlgebraic K L) (loc : IsLocalRing B),
      Nontrivial A ∧ Nontrivial Gal(L/K) ∧
        @IsWeaklyRamified A K L B cA fK fL cB aAK aKL aAL s1 aBL aAB s2 fr ic alg loc :=
  ⟨GaussianInt.IntLocTwo, FractionRing GaussianInt.IntLocTwo, FractionRing GaussianInt.LocOneAddI,
    GaussianInt.LocOneAddI, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    GaussianInt.nontrivial_gal_locOneAddI, GaussianInt.isWeaklyRamified_locOneAddI⟩

/-- Concrete non-tautology witness (`¬ IsWeaklyRamified`) on `ℤ[√2]_{(√2)} / ℤ_{(2)}`. -/
theorem exists_not_isWeaklyRamified :
    ∃ (A K L B : Type) (cA : CommRing A) (fK : Field K) (fL : Field L) (cB : CommRing B) (aAK :
      Algebra A K) (aKL : Algebra K L) (aAL : Algebra A L) (s1 : IsScalarTower A K L) (aBL : Algebra
      B L) (aAB : Algebra A B) (s2 : IsScalarTower A B L) (fr : IsFractionRing A K) (ic :
      IsIntegralClosure B A L) (alg : Algebra.IsAlgebraic K L) (loc : IsLocalRing B) (dA : IsDomain
      A) (dB : IsDomain B),
      @IsDiscreteValuationRing A cA dA ∧ @IsDiscreteValuationRing B cB dB ∧
        IsFractionRing B L ∧ FiniteDimensional K L ∧ IsGalois K L ∧ Nontrivial Gal(L/K) ∧
        ¬ @IsWeaklyRamified A K L B cA fK fL cB aAK aKL aAL s1 aBL aAB s2 fr ic alg loc :=
  ⟨Zsqrtd.IntLocTwoSqrtTwo, FractionRing Zsqrtd.IntLocTwoSqrtTwo, FractionRing Zsqrtd.LocSqrtTwo,
    Zsqrtd.LocSqrtTwo, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Zsqrtd.nontrivial_gal_locSqrtTwo, Zsqrtd.not_isWeaklyRamified_locSqrtTwo⟩
end
end Algebra
end
