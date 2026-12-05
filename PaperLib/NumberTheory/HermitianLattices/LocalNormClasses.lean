module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Henselian

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Local Unit Norm Subgroups, Residue Surjectivity, and Binary Norm Representation

Local unit norm-class and binary norm-representation foundations for classifying unimodular and
modular Hermitian lattices (R. Jacobowitz 1962, *Amer. J. Math.* 84, 441--465, §§3, 5--7;
G. Shimura 2010, *Arithmetic of Quadratic Forms*, §10).

## Main declarations

* `selfAdjointUnits`, `unitStarNormHom`, `unitStarNormSubgroup`: self-adjoint units and norm cosets.
* `frobenius_apply_of_ne_one`, `exists_add_conj_eq_algebraMap`,
  `exists_unit_mul_conj_eq_algebraMap`: finite-field quadratic trace and norm surjectivity.
* `exists_add_eq_of_card_lt_add_card`, `exists_henselian_unit_mul_sq_add_sq_eq`,
  `exists_henselian_unramified_quadratic_norm_eq`: sumsets and Henselian local lifting.
* `IsSurjectiveUnitStarNorm`, `HasBinaryUnitNormRep`, `congruent_diagonal_iff_prod_quotient_eq`:
  binary norm representation and `GLₙ(R)` diagonal Hermitian classification.
* `SplitStarRing`, `complexSelfAdjointUnitsEquiv`, `complexNormQuotientEquiv`,
  `not_hasBinaryUnitNormRep_complex`: split, finite, ramified, and archimedean witnesses.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace HermitianLattices.LocalNormClasses

/-! ### 1. Self-Adjoint Unit Subgroup and Unit Norm Quotient -/

section UnitNormSubgroup

variable (R : Type*) [CommRing R] [StarRing R]

/-- Subgroup `R₊ˣ = {u : Rˣ | IsSelfAdjoint (u : R)}` (`\label{def:local-norm-unit-subgroup}`). -/
def selfAdjointUnits : Subgroup Rˣ where
  carrier := {u : Rˣ | IsSelfAdjoint (u : R)}
  one_mem' := IsSelfAdjoint.one R
  mul_mem' {u v} hu hv := by
    change IsSelfAdjoint (((u * v : Rˣ) : R))
    rw [Units.val_mul]
    exact hu.mul hv
  inv_mem' {u} hu := by
    change IsSelfAdjoint ((↑u⁻¹ : R))
    rw [isSelfAdjoint_iff]
    calc
      star (↑u⁻¹ : R) = star (↑u⁻¹ : R) * (u : R) * ↑u⁻¹ := by rw [mul_assoc, u.mul_inv, mul_one]
      _ = star (↑u⁻¹ : R) * star (u : R) * ↑u⁻¹ := by rw [hu.star_eq]
      _ = star ((u : R) * ↑u⁻¹) * ↑u⁻¹ := by rw [← star_mul]
      _ = ↑u⁻¹ := by rw [u.mul_inv, star_one, one_mul]

variable {R}

/-- Membership in `selfAdjointUnits R` (`\label{def:local-norm-unit-subgroup}`). -/
@[scoped simp] theorem mem_selfAdjointUnits_iff {u : Rˣ} :
    u ∈ selfAdjointUnits R ↔ IsSelfAdjoint (u : R) := Iff.rfl

/-- `-1` belongs to `selfAdjointUnits R`. -/
theorem neg_one_mem_selfAdjointUnits : (-1 : Rˣ) ∈ selfAdjointUnits R := by
  rw [mem_selfAdjointUnits_iff, Units.val_neg, Units.val_one]
  exact (IsSelfAdjoint.one R).neg

/-- Star-norm map `Rˣ →* selfAdjointUnits R` (`\label{def:local-norm-unit-subgroup}`). -/
def unitStarNormHom : Rˣ →* selfAdjointUnits R where
  toFun u :=
    ⟨Units.map (StarAlgebra.starNorm (E := R)) u, StarAlgebra.isSelfAdjoint_starNorm (u : R)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- Ring evaluation of `unitStarNormHom` (`\label{def:local-norm-unit-subgroup}`). -/
@[scoped simp] theorem coe_unitStarNormHom_apply (u : Rˣ) :
    ((unitStarNormHom u : Rˣ) : R) = StarAlgebra.starNorm (u : R) := rfl

variable (R)

/-- Subgroup `N(Rˣ) ≤ R₊ˣ` of unit star norms (`\label{def:local-norm-unit-subgroup}`). -/
def unitStarNormSubgroup : Subgroup (selfAdjointUnits R) := (unitStarNormHom (R := R)).range

variable {R}

/-- Membership in `unitStarNormSubgroup R` (`\label{def:local-norm-unit-subgroup}`). -/
@[scoped simp] theorem mem_unitStarNormSubgroup_iff {v : selfAdjointUnits R} :
    v ∈ unitStarNormSubgroup R ↔ ∃ u : Rˣ, unitStarNormHom u = v := Iff.rfl

/-- `u ^ 2 = unitStarNormHom (u : Rˣ)` (`\label{prop:local-norm-elementary-two-quotient}`). -/
theorem sq_eq_unitStarNormHom (u : selfAdjointUnits R) : u ^ 2 = unitStarNormHom (u : Rˣ) := by
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, sq, coe_unitStarNormHom_apply,
    StarAlgebra.starNorm_apply, u.2.star_eq]

/-- Squares lie in `unitStarNormSubgroup R` (`\label{prop:local-norm-elementary-two-quotient}`). -/
theorem sq_mem_unitStarNormSubgroup (u : selfAdjointUnits R) : u ^ 2 ∈ unitStarNormSubgroup R :=
  ⟨(u : Rˣ), (sq_eq_unitStarNormHom u).symm⟩

/-- Every norm coset squares to `1` (`\label{prop:local-norm-elementary-two-quotient}`). -/
@[scoped simp] theorem quotient_unitStarNormSubgroup_sq_eq_one
    (q : selfAdjointUnits R ⧸ unitStarNormSubgroup R) : q ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk (u ^ 2) = 1
  exact (QuotientGroup.eq_one_iff (u ^ 2)).mpr (sq_mem_unitStarNormSubgroup u)

/-- Non-norm product closure under index `≤ 2`
(`\label{prop:local-norm-elementary-two-quotient}`). -/
theorem mul_mem_unitStarNormSubgroup_of_index_le_two
    [Finite (selfAdjointUnits R ⧸ unitStarNormSubgroup R)]
    (hidx : (unitStarNormSubgroup R).index ≤ 2) {u₁ u₂ : selfAdjointUnits R}
    (hu₁ : u₁ ∉ unitStarNormSubgroup R) (hu₂ : u₂ ∉ unitStarNormSubgroup R) :
    u₁ * u₂ ∈ unitStarNormSubgroup R := by
  let Q := selfAdjointUnits R ⧸ unitStarNormSubgroup R
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfc : Fintype.card Q ≤ 2 := Nat.card_eq_fintype_card (α := Q) ▸ hidx
  let q₁ : Q := QuotientGroup.mk u₁
  let q₂ : Q := QuotientGroup.mk u₂
  have hq₁ : q₁ ≠ 1 := fun h ↦ hu₁ ((QuotientGroup.eq_one_iff u₁).mp h)
  have hq₂ : q₂ ≠ 1 := fun h ↦ hu₂ ((QuotientGroup.eq_one_iff u₂).mp h)
  have hqeq : q₁ = q₂ := by
    by_contra hne
    classical
    have hc3 : ({1, q₁, q₂} : Finset Q).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hq₁.symm, hq₂.symm]
    have hle := Finset.card_le_univ ({1, q₁, q₂} : Finset Q)
    omega
  rw [← QuotientGroup.eq_one_iff (u₁ * u₂), QuotientGroup.mk_mul]
  change q₁ * q₂ = 1
  rw [← hqeq, ← sq]
  exact quotient_unitStarNormSubgroup_sq_eq_one q₁

end UnitNormSubgroup

/-! ### 2. Finite-Field Quadratic Involution Trace and Norm Surjectivity -/

/-- Nontrivial `F`-automorphism equals `x ↦ x ^ |F|`
(`\label{thm:local-norm-finite-field-surjectivity}`). -/
theorem frobenius_apply_of_ne_one {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {σ : K ≃ₐ[F] K} (hσ : σ ≠ 1) (x : K) :
    σ x = x ^ Fintype.card F := by
  have hfin : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have _ : Finite K := Module.finite_of_finite F
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).2 σ
  dsimp only at hi
  have hilt : i.1 < 2 := by simpa [hfin] using i.2
  have hi1 : i.1 = 1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
    · exact absurd (by rw [← hi, Nat.lt_one_iff.mp hlt, pow_zero]) hσ
    · exact heq
  have happ := AlgEquiv.congr_fun hi.symm x
  rw [hi1, pow_one] at happ
  exact happ.trans (FiniteField.frobeniusAlgEquivOfAlgebraic_apply F K x)

section FiniteFieldQuadratic

variable {F K : Type*} [Field F] [Finite F] [Field K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]

/-- Fixed-locus `σ x = x ↔ x ∈ range (algebraMap F K)`
(`\label{thm:local-norm-finite-field-surjectivity}`). -/
theorem fixed_iff_mem_range_algebraMap {σ : K ≃ₐ[F] K} (hσ : σ ≠ 1) (x : K) :
    σ x = x ↔ x ∈ Set.range (algebraMap F K) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [frobenius_apply_of_ne_one hσ]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · let q := Fintype.card F
    let Xk : Polynomial K := Polynomial.X
    let P : Polynomial K := Xk ^ q - Xk
    have hlt : Xk.degree < (Xk ^ q).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card
    have hdegP : P.degree = (q : WithBot ℕ) := by
      dsimp only [P]
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdegP
    let img : Finset K := Finset.univ.image (algebraMap F K)
    have himg_card : img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
    have himg_sub : img ⊆ P.roots.toFinset := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Xk, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, FiniteField.pow_card, sub_self]
    have hroots_le : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans (Polynomial.natDegree_eq_of_degree_eq_some hdegP).le)
    have heq : img = P.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hxmem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Xk, q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx,
        sub_self]
    rcases Finset.mem_image.mp (heq ▸ hxmem) with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  · rw [← hc, ← map_pow, FiniteField.pow_card]

/-- Surjectivity of `x ↦ x + σ x` onto `F` (`\label{thm:local-norm-finite-field-surjectivity}`). -/
theorem exists_add_conj_eq_algebraMap {σ : K ≃ₐ[F] K} (hσ : σ ≠ 1) (a : F) :
    ∃ x : K, x + σ x = algebraMap F K a := by
  let _ : Fintype F := Fintype.ofFinite F
  have hfin : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have _ : Finite K := Module.finite_of_finite F
  obtain ⟨x, hx⟩ := Algebra.trace_surjective F K a
  have htr := FiniteField.algebraMap_trace_eq_sum_pow F K x
  rw [hx, hfin, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one,
    Nat.card_eq_fintype_card, ← frobenius_apply_of_ne_one hσ] at htr
  exact ⟨x, htr.symm⟩

/-- Surjectivity of `u ↦ u * σ u` on units (`\label{thm:local-norm-finite-field-surjectivity}`). -/
theorem exists_unit_mul_conj_eq_algebraMap {σ : K ≃ₐ[F] K} (hσ : σ ≠ 1) (c : Fˣ) :
    ∃ u : Kˣ, ((u : K) * σ (u : K)) = algebraMap F K (c : F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hfin : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have _ : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  let q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := K), hfin,
      Nat.card_eq_fintype_card]
  have hcardKu : Fintype.card Kˣ = (q - 1) * (q + 1) := by
    rw [Fintype.card_units, hcardK]
    zify [hq1.le, hq2]
    ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hordg : orderOf g = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardKu]
  let ν : Kˣ →* Kˣ := powMonoidHom (q + 1)
  let ι : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have hrange_le : ν.range ≤ ι.range := by
    rintro w ⟨u, rfl⟩
    have hfix : σ ((ν u : Kˣ) : K) = ((ν u : Kˣ) : K) := by
      have hexp : q * (q + 1) = (q - 1) * (q + 1) + (q + 1) := by
        zify [hq1.le]
        ring
      simp only [ν, powMonoidHom_apply, Units.val_pow_eq_pow_val, frobenius_apply_of_ne_one hσ]
      rw [← pow_mul, mul_comm, hexp, pow_add, ← Units.val_pow_eq_pow_val, ← hcardKu,
        pow_card_eq_one, Units.val_one, one_mul]
    obtain ⟨a, ha⟩ := (fixed_iff_mem_range_algebraMap hσ ((ν u : Kˣ) : K)).mp hfix
    have ha0 : a ≠ 0 := fun h0 ↦ Units.ne_zero (ν u) (by rw [← ha, h0, map_zero])
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩
  have hdvd : q + 1 ∣ orderOf g := hordg ▸ dvd_mul_left (q + 1) (q - 1)
  have hcard_zp : Nat.card (Subgroup.zpowers (ν g)) = q - 1 := by
    rw [Nat.card_zpowers]
    change orderOf (g ^ (q + 1)) = q - 1
    rw [orderOf_pow_of_dvd (by omega) hdvd, hordg, Nat.mul_div_cancel _ (by omega)]
  have hcard_ι : Nat.card ι.range = q - 1 := by
    rw [MonoidHom.range_eq_map,
      Subgroup.card_map_of_injective (Units.map_injective (algebraMap F K).injective),
      Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units]
  have hcard_ge : Nat.card ι.range ≤ Nat.card ν.range := by
    rw [hcard_ι, ← hcard_zp]
    exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr ⟨g, rfl⟩)
  have hmem : ι c ∈ ν.range := (Subgroup.eq_of_le_of_card_ge hrange_le hcard_ge) ▸ ⟨c, rfl⟩
  rcases hmem with ⟨u, hu⟩
  have hval : (u : K) ^ (q + 1) = algebraMap F K (c : F) := congrArg Units.val hu
  exact ⟨u, by rw [frobenius_apply_of_ne_one hσ, ← pow_succ', hval]⟩

/-- Surjectivity of `x ↦ x * σ x` onto `F` (`\label{thm:local-norm-finite-field-surjectivity}`). -/
theorem exists_mul_conj_eq_algebraMap {σ : K ≃ₐ[F] K} (hσ : σ ≠ 1) (a : F) :
    ∃ x : K, x * σ x = algebraMap F K a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  · obtain ⟨u, hu⟩ := exists_unit_mul_conj_eq_algebraMap hσ (Units.mk0 a ha)
    exact ⟨(u : K), hu⟩

/-- Surjectivity of `Algebra.norm F` (`\label{thm:local-norm-finite-field-surjectivity}`). -/
theorem algebraNorm_surjective_of_isQuadraticExtension :
    Function.Surjective (Algebra.norm F : K →* F) := by
  intro a
  let _ : Fintype F := Fintype.ofFinite F
  have hfin : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have _ : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have _ : Finite K := Module.finite_of_finite F
  let σ : K ≃ₐ[F] K := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hσ : σ ≠ 1 := fun h1 ↦ by
    let i0 : Fin (Module.finrank F K) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank F K) := ⟨1, by omega⟩
    have heq : FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ i1.1 =
        FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ i0.1 := by simpa [i0, i1, σ] using h1
    have h10 : (1 : ℕ) = 0 :=
      congrArg Fin.val ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).1 heq)
    omega
  obtain ⟨x, hx⟩ := exists_mul_conj_eq_algebraMap hσ a
  refine ⟨x, (algebraMap F K).injective ?_⟩
  have hnorm := FiniteField.algebraMap_norm_eq_prod_pow F K x
  rw [hfin, Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, pow_one,
    Nat.card_eq_fintype_card, ← frobenius_apply_of_ne_one hσ] at hnorm
  exact hnorm.trans hx

end FiniteFieldQuadratic

/-! ### 3. Cauchy--Davenport Sumset Lemma, Square Counts, and Henselian Lifting -/

/-- Pigeonhole sumset surjectivity lemma (`\label{lem:local-norm-cauchy-davenport-squares}`). -/
theorem exists_add_eq_of_card_lt_add_card {G : Type*} [AddGroup G] [Fintype G]
    {A B : Finset G} (hcard : Fintype.card G < A.card + B.card) (t : G) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = t := by
  classical
  let B' : Finset G := B.image (fun b ↦ t - b)
  have hB'_card : B'.card = B.card :=
    Finset.card_image_of_injective B fun _ _ h ↦ by
      simpa [sub_eq_add_neg, add_assoc] using congrArg (fun z ↦ -z + t) h
  have hnot_disj : ¬ Disjoint A B' := fun hdisj ↦ by
    have hunion_le : (A ∪ B').card ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hB'_card] at hunion_le
    omega
  obtain ⟨a, haA, haB'⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp haB'
  exact ⟨a, haA, b, hbB, by rw [← hba, sub_add_cancel]⟩

private lemma two_mul_card_image_sq_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    2 * (Finset.univ.image (fun a : F ↦ a ^ 2)).card = Fintype.card F + 1 := by
  let sqHom : Fˣ →* Fˣ := powMonoidHom 2
  have hker : sqHom.ker = Subgroup.closure {(-1 : Fˣ)} := by
    ext u
    simp only [MonoidHom.mem_ker, sqHom, powMonoidHom_apply]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rcases sq_eq_one_iff.mp (by simpa using congrArg Units.val hu : (u : F) ^ 2 = 1) with
          h1 | hm1
      · rw [(Units.ext h1 : u = 1)]
        exact Subgroup.one_mem _
      · rw [(Units.ext hm1 : u = -1)]
        exact Subgroup.subset_closure (Set.mem_singleton (-1 : Fˣ))
    · refine Subgroup.closure_induction
        (fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]
          exact Units.ext (by simp))
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_pow, hx, hy, one_mul])
        (fun _ _ hx ↦ by rw [inv_pow, hx, inv_one]) hu
  have hne : (-1 : Fˣ) ≠ 1 := fun h ↦
    h2 (by
      have hv : (-1 : F) = 1 := congrArg Units.val h
      linear_combination -hv)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord2 : orderOf (-1 : Fˣ) = 2 := orderOf_eq_prime (p := 2) (Units.ext (by simp)) hne
  have hkercard : Nat.card sqHom.ker = 2 := by
    rw [hker, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hord2]
  have hidx := Subgroup.card_mul_index sqHom.ker
  have hrangecard_mul : 2 * Nat.card sqHom.range = Fintype.card F - 1 := by
    have heq : sqHom.ker.index = Nat.card sqHom.range := by
      simpa [Subgroup.index] using
        Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    have hnu : Nat.card Fˣ = Fintype.card F - 1 :=
      (Nat.card_eq_fintype_card (α := Fˣ)).trans (Fintype.card_units (α := F))
    rw [hkercard, heq, hnu] at hidx
    exact hidx
  let Uimg : Finset F := Finset.univ.image (fun u : Fˣ ↦ (u : F) ^ 2)
  have hUcard : Uimg.card = Nat.card sqHom.range := by
    have hbij : Uimg = (Finset.univ : Finset sqHom.range).image (fun w ↦ ((w.1 : Fˣ) : F)) := by
      ext z
      simp only [Uimg, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists,
        MonoidHom.mem_range, sqHom, powMonoidHom_apply]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u ^ 2, ⟨u, rfl⟩, by simpa using hu⟩,
        fun ⟨_, ⟨u, rfl⟩, hv⟩ ↦ ⟨u, by simpa using hv⟩⟩
    rw [hbij, Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
    exact fun _ _ hw ↦ Subtype.ext (Units.ext hw)
  have h0not : (0 : F) ∉ Uimg := by
    simp only [Uimg, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun u ↦ pow_ne_zero 2 (Units.ne_zero u)
  have hsplit : Finset.univ.image (fun a : F ↦ a ^ 2) = insert 0 Uimg := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Uimg]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hz ↦ ?_⟩
    · by_cases ha0 : a = 0
      · exact Or.inl (by rw [← ha, ha0, zero_pow two_ne_zero])
      · exact Or.inr ⟨Units.mk0 a ha0, ha⟩
    · rcases hz with rfl | ⟨u, rfl⟩
      · exact ⟨0, zero_pow two_ne_zero⟩
      · exact ⟨(u : F), rfl⟩
  rw [hsplit, Finset.card_insert_of_notMem h0not, hUcard]
  have hcard_pos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- Square count `(Fintype.card F + 1) / 2` (`\label{lem:local-norm-cauchy-davenport-squares}`). -/
theorem card_image_sq_odd_finiteField {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    (Finset.univ.image (fun a : F ↦ a ^ 2)).card = (Fintype.card F + 1) / 2 := by
  have h := two_mul_card_image_sq_odd h2
  omega

/-- Square count `(p + 1) / 2` in `ZMod p` (`\label{lem:local-norm-cauchy-davenport-squares}`). -/
theorem card_image_sq_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (Finset.univ.image (fun a : ZMod p ↦ a ^ 2)).card = (p + 1) / 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)) with hp1 | hp2
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hp hp2
  simpa [ZMod.card p] using card_image_sq_odd_finiteField (F := ZMod p) h2

private lemma ringChar_eq_two_of_two_eq_zero {F : Type*} [Field F] [Finite F] (h2 : (2 : F) = 0) :
    ringChar F = 2 := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  rcases (Nat.dvd_prime Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa using h2)) with h1 | heq
  · exact absurd h1 hp.ne_one
  · exact heq

/-- Solvability of `c₁ * x ^ 2 + c₂ * y ^ 2 = t` over finite `F`
(`\label{lem:local-norm-cauchy-davenport-squares}`). -/
theorem exists_unit_mul_sq_add_unit_mul_sq_eq {F : Type*} [Field F] [Finite F]
    (c₁ c₂ : Fˣ) (t : F) :
    ∃ x y : F, (c₁ : F) * x ^ 2 + (c₂ : F) * y ^ 2 = t := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  by_cases h2 : (2 : F) = 0
  · obtain ⟨x, hx⟩ :=
      FiniteField.isSquare_of_char_two (ringChar_eq_two_of_two_eq_zero h2) ((↑c₁⁻¹ : F) * t)
    refine ⟨x, 0, ?_⟩
    rw [sq, ← hx, zero_pow two_ne_zero, mul_zero, add_zero, ← mul_assoc, c₁.mul_inv, one_mul]
  · let S : Finset F := Finset.univ.image (fun a : F ↦ a ^ 2)
    have h2S : 2 * S.card = Fintype.card F + 1 := two_mul_card_image_sq_odd h2
    let A : Finset F := S.image (fun s ↦ (c₁ : F) * s)
    let B : Finset F := S.image (fun s ↦ (c₂ : F) * s)
    have hAcard : A.card = S.card :=
      Finset.card_image_of_injective S (mul_right_injective₀ (Units.ne_zero c₁))
    have hBcard : B.card = S.card :=
      Finset.card_image_of_injective S (mul_right_injective₀ (Units.ne_zero c₂))
    obtain ⟨a, haA, b, hbB, hab⟩ := exists_add_eq_of_card_lt_add_card (A := A) (B := B) (by omega) t
    simp only [A, B, S, Finset.mem_image, Finset.mem_univ, true_and] at haA hbB
    rcases haA with ⟨_, ⟨x, rfl⟩, rfl⟩
    rcases hbB with ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨x, y, hab⟩

/-- Solvability in `ZMod p` (`p ≠ 2`) (`\label{lem:local-norm-cauchy-davenport-squares}`). -/
theorem exists_zmod_unit_mul_sq_add_sq_eq (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2)
    (c₁ c₂ : (ZMod p)ˣ) (t : ZMod p) :
    ∃ x y : ZMod p, (c₁ : ZMod p) * x ^ 2 + (c₂ : ZMod p) * y ^ 2 = t :=
  exists_unit_mul_sq_add_unit_mul_sq_eq c₁ c₂ t

private lemma lift_monic_quad_root {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] (p₁ p₀ x₀ : R)
    (heval : x₀ ^ 2 + p₁ * x₀ + p₀ ∈ IsLocalRing.maximalIdeal R)
    (hderiv : IsLocalRing.residue R (2 * x₀ + p₁) ≠ 0) :
    ∃ x : R, x ^ 2 + p₁ * x + p₀ = 0 ∧ x - x₀ ∈ IsLocalRing.maximalIdeal R := by
  let f : Polynomial R := Polynomial.X ^ 2 + Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀
  have hdeg1 : (Polynomial.C p₁ * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial R).degree :=
    lt_of_le_of_lt (Polynomial.degree_C_mul_X_le p₁) (by
      rw [Polynomial.degree_X_pow]
      decide)
  have hf_monic : f.Monic := by
    refine Polynomial.Monic.add_of_left
      (Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) hdeg1) ?_
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
    decide
  have hf_eval : f.eval x₀ ∈ IsLocalRing.maximalIdeal R := by simpa [f] using heval
  have hf_deriv_eq : f.derivative.eval x₀ = 2 * x₀ + p₁ := by simp [f, Polynomial.derivative_pow]
  obtain ⟨x, hxroot, hxmod⟩ :=
    HenselianRing.is_henselian f hf_monic x₀ hf_eval (hf_deriv_eq ▸ IsUnit.mk0 _ hderiv)
  exact ⟨x, by simpa [f, Polynomial.IsRoot.def] using hxroot, hxmod⟩

private lemma exists_henselian_left_sq_lift {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] (h2 : IsUnit (2 : R)) (c₁ c₂ t : Rˣ)
    (x₀ y₀ : R) (hx₀ : IsLocalRing.residue R x₀ ≠ 0)
    (hmod : (c₁ : R) * x₀ ^ 2 + (c₂ : R) * y₀ ^ 2 - (t : R) ∈ IsLocalRing.maximalIdeal R) :
    ∃ x : R, IsUnit x ∧ (c₁ : R) * x ^ 2 + (c₂ : R) * y₀ ^ 2 = (t : R) := by
  let p₀ : R := (↑c₁⁻¹ : R) * ((c₂ : R) * y₀ ^ 2 - (t : R))
  have heval : x₀ ^ 2 + 0 * x₀ + p₀ ∈ IsLocalRing.maximalIdeal R := by
    convert (IsLocalRing.maximalIdeal R).mul_mem_left (↑c₁⁻¹ : R) hmod using 1
    dsimp only [p₀]
    linear_combination -x₀ ^ 2 * c₁.inv_mul
  have hderiv : IsLocalRing.residue R (2 * x₀ + 0) ≠ 0 := by
    rw [add_zero, map_mul]
    exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit (2 : R)).mpr h2) hx₀
  obtain ⟨x, hxroot, hxmod⟩ := lift_monic_quad_root 0 p₀ x₀ heval hderiv
  have hsub : IsLocalRing.residue R (x - x₀) = 0 :=
    (IsLocalRing.residue_eq_zero_iff (x - x₀)).mpr hxmod
  rw [map_sub] at hsub
  have hxu : IsUnit x :=
    (IsLocalRing.residue_ne_zero_iff_isUnit x).mp ((sub_eq_zero.mp hsub) ▸ hx₀)
  refine ⟨x, hxu, ?_⟩
  have hm := congrArg (fun z ↦ (c₁ : R) * z) hxroot
  simp only [p₀, zero_mul, add_zero, mul_zero] at hm
  linear_combination hm - ((c₂ : R) * y₀ ^ 2 - (t : R)) * c₁.mul_inv

/-- Henselian lifting of `c₁ * x ^ 2 + c₂ * y ^ 2 = t`
(`\label{prop:local-norm-henselian-lifting}`). -/
theorem exists_henselian_unit_mul_sq_add_sq_eq {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Finite (IsLocalRing.ResidueField R)]
    (h2 : IsUnit (2 : R)) (c₁ c₂ t : Rˣ) :
    ∃ x y : R, (IsUnit x ∨ IsUnit y) ∧ (c₁ : R) * x ^ 2 + (c₂ : R) * y ^ 2 = (t : R) := by
  let φ := (IsLocalRing.residue R).toMonoidHom
  obtain ⟨xbar, ybar, hbar⟩ :=
    exists_unit_mul_sq_add_unit_mul_sq_eq (Units.map φ c₁) (Units.map φ c₂) ((Units.map φ t) : _)
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective xbar
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective ybar
  have hnonzero : xbar ≠ 0 ∨ ybar ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero] at hbar
    exact Units.ne_zero (Units.map φ t) hbar.symm
  have hmod : (c₁ : R) * x₀ ^ 2 + (c₂ : R) * y₀ ^ 2 - (t : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_add, map_mul, map_mul, map_pow, map_pow,
      hx₀, hy₀]
    exact sub_eq_zero.mpr hbar
  rcases hnonzero with hxbar0 | hybar0
  · obtain ⟨x, hxu, hx⟩ := exists_henselian_left_sq_lift h2 c₁ c₂ t x₀ y₀ (hx₀.symm ▸ hxbar0) hmod
    exact ⟨x, y₀, Or.inl hxu, hx⟩
  · have hmod' : (c₂ : R) * y₀ ^ 2 + (c₁ : R) * x₀ ^ 2 - (t : R) ∈ IsLocalRing.maximalIdeal R := by
      rwa [add_comm ((c₂ : R) * y₀ ^ 2) ((c₁ : R) * x₀ ^ 2)]
    obtain ⟨y, hyu, hy⟩ := exists_henselian_left_sq_lift h2 c₂ c₁ t y₀ x₀ (hy₀.symm ▸ hybar0) hmod'
    exact ⟨x₀, y, Or.inr hyu, add_comm ((c₁ : R) * x₀ ^ 2) ((c₂ : R) * y ^ 2) ▸ hy⟩

/-- Adic-complete lifting of `c₁ * x ^ 2 + c₂ * y ^ 2 = t`
(`\label{prop:local-norm-henselian-lifting}`). -/
theorem exists_adicComplete_unit_mul_sq_add_sq_eq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Finite (IsLocalRing.ResidueField R)]
    (h2 : IsUnit (2 : R)) (c₁ c₂ t : Rˣ) :
    ∃ x y : R, (IsUnit x ∨ IsUnit y) ∧ (c₁ : R) * x ^ 2 + (c₂ : R) * y ^ 2 = (t : R) :=
  exists_henselian_unit_mul_sq_add_sq_eq h2 c₁ c₂ t

private lemma residue_two_ne_zero_or_b_ne_zero {F : Type*} [Field F] [Finite F] {a b : F}
    (hirr : ∀ r : F, r ^ 2 ≠ a + b * r) : (2 : F) ≠ 0 ∨ b ≠ 0 := by
  by_cases h2 : (2 : F) = 0
  · right
    intro hb0
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar_eq_two_of_two_eq_zero h2) a
    exact hirr r (by rw [sq, ← hr, hb0, zero_mul, add_zero])
  · exact Or.inl h2

/-- Henselian lifting of unramified quadratic unit norms
(`\label{prop:local-norm-henselian-lifting}`). -/
theorem exists_henselian_unramified_quadratic_norm_eq {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Finite (IsLocalRing.ResidueField R)] {a b : R}
    (hirr : ∀ r : IsLocalRing.ResidueField R,
      r ^ 2 ≠ IsLocalRing.residue R a + IsLocalRing.residue R b * r) (u : Rˣ) :
    ∃ z : (QuadraticAlgebra R a b)ˣ, QuadraticAlgebra.norm (z : QuadraticAlgebra R a b) = u := by
  let k := IsLocalRing.ResidueField R
  let φ : R →+* k := IsLocalRing.residue R
  let abar : k := φ a
  let bbar : k := φ b
  have habar0 : IsLocalRing.residue R a ≠ 0 := fun ha0 ↦
    hirr 0 (by rw [zero_pow two_ne_zero, mul_zero, add_zero, ha0])
  have ha_unit : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp habar0
  let au : Rˣ := ha_unit.unit
  let _ : Fact (∀ r : k, r ^ 2 ≠ abar + bbar * r) := ⟨hirr⟩
  let _ : Algebra.IsQuadraticExtension k (QuadraticAlgebra k abar bbar) :=
    { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two abar bbar }
  have h2b : (2 : k) ≠ 0 ∨ bbar ≠ 0 := residue_two_ne_zero_or_b_ne_zero hirr
  let σ : QuadraticAlgebra k abar bbar ≃ₐ[k] QuadraticAlgebra k abar bbar :=
    QuadraticAlgebra.starAlgEquiv
  have hσ : σ ≠ 1 := fun h1 ↦ by
    have hω := AlgEquiv.congr_fun h1 (QuadraticAlgebra.omega : QuadraticAlgebra k abar bbar)
    dsimp only [σ] at hω
    rw [QuadraticAlgebra.starAlgEquiv_apply] at hω
    have hre : bbar = 0 := by simpa using congrArg QuadraticAlgebra.re hω
    have him : (-1 : k) = 1 := by simpa using congrArg QuadraticAlgebra.im hω
    have h20 : (2 : k) = 0 := by linear_combination -him
    exact h2b.elim (fun h2ne ↦ h2ne h20) (fun hbne ↦ hbne hre)
  let ubar : kˣ := Units.map φ.toMonoidHom u
  obtain ⟨zbar, hzbar⟩ := exists_unit_mul_conj_eq_algebraMap hσ ubar
  have hnorm_zbar : QuadraticAlgebra.norm (zbar : QuadraticAlgebra k abar bbar) = (ubar : k) :=
    (algebraMap k _).injective ((QuadraticAlgebra.algebraMap_norm_eq_mul_star _).trans hzbar)
  let xbar : k := (zbar : QuadraticAlgebra k abar bbar).re
  let ybar : k := (zbar : QuadraticAlgebra k abar bbar).im
  have hxy0 : xbar ≠ 0 ∨ ybar ≠ 0 := by
    by_contra h0
    push Not at h0
    exact Units.ne_zero zbar (QuadraticAlgebra.ext h0.1 h0.2)
  have hpartials : 2 * xbar + bbar * ybar ≠ 0 ∨ bbar * xbar - 2 * abar * ybar ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hd1, hd2⟩
    by_cases h2 : (2 : k) = 0
    · have hbne : bbar ≠ 0 := h2b.resolve_left (not_not.mpr h2)
      rw [h2, zero_mul, zero_add] at hd1
      rw [h2, zero_mul, zero_mul, sub_zero] at hd2
      exact hxy0.elim
        (fun hx0 ↦ hx0 ((mul_eq_zero.mp hd2).resolve_left hbne))
        (fun hy0 ↦ hy0 ((mul_eq_zero.mp hd1).resolve_left hbne))
    · by_cases hy0 : ybar = 0
      · rw [hy0, mul_zero, add_zero] at hd1
        exact hxy0.elim (fun hx0 ↦ hx0 ((mul_eq_zero.mp hd1).resolve_left h2)) (fun h ↦ h hy0)
      · have hx_eq : xbar = -(bbar * ybar) / 2 := by
          field_simp [h2]
          linear_combination hd1
        rw [hx_eq] at hd2
        have hm : -(ybar / 2) * (bbar ^ 2 + 4 * abar) = 0 := by
          field_simp [h2] at hd2 ⊢
          linear_combination hd2
        have hdisc : bbar ^ 2 + 4 * abar = 0 :=
          (mul_eq_zero.mp hm).resolve_left (neg_ne_zero.mpr (div_ne_zero hy0 h2))
        apply hirr (bbar / 2)
        field_simp [h2]
        linear_combination -hdisc
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective xbar
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective ybar
  have hmod : x₀ ^ 2 + b * x₀ * y₀ - a * y₀ ^ 2 - (u : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hnb : xbar ^ 2 + bbar * xbar * ybar - abar * ybar ^ 2 = (ubar : k) := by
      rw [← hnorm_zbar, QuadraticAlgebra.norm_def]
      dsimp only [xbar, ybar]
      ring
    simp only [map_sub, map_add, map_mul, map_pow, hx₀, hy₀]
    exact sub_eq_zero.mpr hnb
  have hsol : ∃ x y : R, (⟨x, y⟩ : QuadraticAlgebra R a b).norm = (u : R) := by
    rcases hpartials with hd1 | hd2
    · have heval : x₀ ^ 2 + (b * y₀) * x₀ + (-a * y₀ ^ 2 - (u : R)) ∈
          IsLocalRing.maximalIdeal R := by
        convert hmod using 1
        ring
      have hderiv : IsLocalRing.residue R (2 * x₀ + b * y₀) ≠ 0 := by
        rw [map_add, map_mul, map_mul, map_ofNat, hx₀, hy₀]
        exact hd1
      obtain ⟨x, hxroot, _⟩ := lift_monic_quad_root (b * y₀) (-a * y₀ ^ 2 - (u : R)) x₀ heval hderiv
      refine ⟨x, y₀, ?_⟩
      rw [QuadraticAlgebra.norm_def]
      linear_combination hxroot
    · let p₁ : R := -(↑au⁻¹ : R) * b * x₀
      let p₀ : R := (↑au⁻¹ : R) * ((u : R) - x₀ ^ 2)
      have hau : (au : R) = a := IsUnit.unit_spec ha_unit
      have heval : y₀ ^ 2 + p₁ * y₀ + p₀ ∈ IsLocalRing.maximalIdeal R := by
        convert (IsLocalRing.maximalIdeal R).mul_mem_left (-(↑au⁻¹ : R)) hmod using 1
        dsimp only [p₁, p₀]
        rw [← hau]
        linear_combination -y₀ ^ 2 * au.inv_mul
      have hderiv : IsLocalRing.residue R (2 * y₀ + p₁) ≠ 0 := fun h0 ↦ by
        have hrew : (au : R) * (2 * y₀ + p₁) = -(b * x₀ - 2 * a * y₀) := by
          dsimp only [p₁]
          rw [← hau]
          linear_combination -(b * x₀) * au.mul_inv
        have hm := congrArg (IsLocalRing.residue R) hrew
        rw [map_mul, h0, mul_zero] at hm
        have hm0 : IsLocalRing.residue R (b * x₀ - 2 * a * y₀) = 0 := neg_eq_zero.mp hm.symm
        rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, hx₀, hy₀] at hm0
        exact hd2 hm0
      obtain ⟨y, hyroot, _⟩ := lift_monic_quad_root p₁ p₀ y₀ heval hderiv
      refine ⟨x₀, y, ?_⟩
      have hm := congrArg (fun w ↦ (au : R) * w) hyroot
      simp only [p₁, p₀, mul_zero] at hm
      change x₀ * x₀ + b * x₀ * y - a * y * y = (u : R)
      rw [← hau]
      linear_combination -hm + (-b * x₀ * y + (u : R) - x₀ ^ 2) * au.mul_inv
  obtain ⟨x, y, hnz⟩ := hsol
  have hzu : IsUnit (⟨x, y⟩ : QuadraticAlgebra R a b) :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hnz ▸ u.isUnit)
  exact ⟨hzu.unit, by simpa using hnz⟩

/-! ### 4. Surjective Unit Norm and Binary Unit Norm Representation -/

section BinaryUnitNormRep

variable (R : Type*) [CommRing R] [StarRing R]

/-- Surjectivity of `unitStarNormHom` (`\label{def:local-norm-binary-rep}`). -/
def IsSurjectiveUnitStarNorm : Prop := Function.Surjective (unitStarNormHom (R := R))

/-- Binary unit norm representation (`\label{def:local-norm-binary-rep}`). -/
def HasBinaryUnitNormRep : Prop :=
  ∀ u₁ u₂ : selfAdjointUnits R,
    ∃ x y : R,
      StarAlgebra.starNorm x + (u₁.1 : R) * (u₂.1 : R) * StarAlgebra.starNorm y = (u₁.1 : R)

variable {R}

/-- `IsSurjectiveUnitStarNorm` implies `HasBinaryUnitNormRep`
(`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem IsSurjectiveUnitStarNorm.hasBinaryUnitNormRep (h : IsSurjectiveUnitStarNorm R) :
    HasBinaryUnitNormRep R := fun u₁ _ ↦ by
  obtain ⟨w, hw⟩ := h u₁
  have hwval : StarAlgebra.starNorm (w : R) = (u₁.1 : R) := by
    simpa using congrArg (fun z : selfAdjointUnits R ↦ ((z : Rˣ) : R)) hw
  refine ⟨(w : R), 0, ?_⟩
  rw [StarAlgebra.starNorm_apply 0, zero_mul, mul_zero, add_zero, hwval]

/-- Product coset equality under `IsSurjectiveUnitStarNorm`
(`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem IsSurjectiveUnitStarNorm.prod_quotient_eq {ι : Type*} (h : IsSurjectiveUnitStarNorm R)
    (s : Finset ι) (u v : ι → selfAdjointUnits R) :
    (QuotientGroup.mk (∏ i ∈ s, u i) : selfAdjointUnits R ⧸ unitStarNormSubgroup R) =
      QuotientGroup.mk (∏ i ∈ s, v i) :=
  QuotientGroup.eq.mpr (h _)

/-- Sum-of-two-norms consequence of `HasBinaryUnitNormRep`
(`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem HasBinaryUnitNormRep.exists_sum_two_norms (h : HasBinaryUnitNormRep R)
    (u : selfAdjointUnits R) :
    ∃ x z : R, StarAlgebra.starNorm x + StarAlgebra.starNorm z = (u.1 : R) := by
  obtain ⟨x, y, hxy⟩ := h u u
  refine ⟨x, (u.1 : R) * y, ?_⟩
  rw [map_mul, StarAlgebra.starNorm_apply (u.1 : R), u.2.star_eq]
  exact hxy

/-- Index-`≤ 2` sum-of-two-norms criterion (`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem hasBinaryUnitNormRep_of_index_le_two_of_sum_two_norms
    [Finite (selfAdjointUnits R ⧸ unitStarNormSubgroup R)]
    (hidx : (unitStarNormSubgroup R).index ≤ 2)
    (hsum : ∀ u : selfAdjointUnits R,
      ∃ x z : R, StarAlgebra.starNorm x + StarAlgebra.starNorm z = (u.1 : R)) :
    HasBinaryUnitNormRep R := fun u₁ u₂ ↦ by
  by_cases hu₁ : u₁ ∈ unitStarNormSubgroup R
  · rcases hu₁ with ⟨w, hw⟩
    have hwval : StarAlgebra.starNorm (w : R) = (u₁.1 : R) := by
      simpa using congrArg (fun z : selfAdjointUnits R ↦ ((z : Rˣ) : R)) hw
    refine ⟨(w : R), 0, ?_⟩
    rw [StarAlgebra.starNorm_apply 0, zero_mul, mul_zero, add_zero, hwval]
  · by_cases hu₂ : u₂ ∈ unitStarNormSubgroup R
    · rcases hu₂ with ⟨w, hw⟩
      have hwval : StarAlgebra.starNorm (w : R) = (u₂.1 : R) := by
        simpa using congrArg (fun z : selfAdjointUnits R ↦ ((z : Rˣ) : R)) hw
      refine ⟨0, (↑w⁻¹ : R), ?_⟩
      rw [StarAlgebra.starNorm_apply 0, zero_mul, zero_add, ← hwval, mul_assoc, ← map_mul,
        w.mul_inv, map_one, mul_one]
    · obtain ⟨w, hw⟩ := mul_mem_unitStarNormSubgroup_of_index_le_two hidx hu₁ hu₂
      have hwval : StarAlgebra.starNorm (w : R) = (u₁.1 : R) * (u₂.1 : R) := by
        simpa using congrArg (fun z : selfAdjointUnits R ↦ ((z : Rˣ) : R)) hw
      obtain ⟨x, z, hxz⟩ := hsum u₁
      refine ⟨x, z * (↑w⁻¹ : R), ?_⟩
      rw [← hwval, ← map_mul, mul_left_comm (w : R) z (↑w⁻¹ : R), w.mul_inv, mul_one, hxz]

/-- Equivalence under finite index `≤ 2` (`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem hasBinaryUnitNormRep_iff_forall_sum_two_norms_of_index_le_two
    [Finite (selfAdjointUnits R ⧸ unitStarNormSubgroup R)]
    (hidx : (unitStarNormSubgroup R).index ≤ 2) :
    HasBinaryUnitNormRep R ↔
      ∀ u : selfAdjointUnits R,
        ∃ x z : R, StarAlgebra.starNorm x + StarAlgebra.starNorm z = (u.1 : R) :=
  ⟨HasBinaryUnitNormRep.exists_sum_two_norms,
    hasBinaryUnitNormRep_of_index_le_two_of_sum_two_norms hidx⟩

end BinaryUnitNormRep

private lemma unit_of_im_zero_quadraticAlgebra {R : Type*} [CommRing R] {a b : R}
    (him_zero : ∀ z : QuadraticAlgebra R a b, IsSelfAdjoint z → z.im = 0)
    (v : selfAdjointUnits (QuadraticAlgebra R a b)) :
    ∃ u₀ : Rˣ,
      (v.1 : QuadraticAlgebra R a b) = algebraMap R (QuadraticAlgebra R a b) (u₀ : R) := by
  have hv_im : (v.1 : QuadraticAlgebra R a b).im = 0 := him_zero _ v.2
  have hvinv_im : (↑v.1⁻¹ : QuadraticAlgebra R a b).im = 0 := him_zero _ (inv_mem v.2)
  have hm := congrArg QuadraticAlgebra.re v.1.mul_inv
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, hv_im, hvinv_im, mul_zero, add_zero] at hm
  exact ⟨Units.mkOfMulEqOne _ _ hm, QuadraticAlgebra.ext rfl (by simpa using hv_im)⟩

/-- Unramified Henselian `QuadraticAlgebra` (`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem isSurjectiveUnitStarNorm_quadraticAlgebra_henselian {R : Type*} [CommRing R]
    [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [Finite (IsLocalRing.ResidueField R)] {a b : R}
    (hirr : ∀ r : IsLocalRing.ResidueField R,
      r ^ 2 ≠ IsLocalRing.residue R a + IsLocalRing.residue R b * r) :
    IsSurjectiveUnitStarNorm (QuadraticAlgebra R a b) := by
  have h2b := residue_two_ne_zero_or_b_ne_zero hirr
  have him_zero : ∀ z : QuadraticAlgebra R a b, IsSelfAdjoint z → z.im = 0 := fun z hz ↦ by
    have hre : z.re + b * z.im = z.re := congrArg QuadraticAlgebra.re hz.star_eq
    have him : -z.im = z.im := congrArg QuadraticAlgebra.im hz.star_eq
    have hby : b * z.im = 0 := by linear_combination hre
    have h2y : (2 : R) * z.im = 0 := by linear_combination -him
    rcases h2b with h2ne | hbne
    · have h2r : IsLocalRing.residue R 2 ≠ 0 := by rwa [map_ofNat]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit (2 : R)).mp h2r).mul_left_cancel
        (by rw [h2y, mul_zero])
    · exact ((IsLocalRing.residue_ne_zero_iff_isUnit b).mp hbne).mul_left_cancel
        (by rw [hby, mul_zero])
  intro v
  obtain ⟨u₀, hu₀⟩ := unit_of_im_zero_quadraticAlgebra him_zero v
  obtain ⟨z, hz⟩ := exists_henselian_unramified_quadratic_norm_eq hirr u₀
  refine ⟨z, Subtype.ext (Units.ext ?_)⟩
  rw [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, hu₀]

/-- Finite-field `QuadraticAlgebra` (`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem isSurjectiveUnitStarNorm_quadraticAlgebra_finiteField {F : Type*} [Field F] [Finite F]
    {a b : F} [Fact (∀ r : F, r ^ 2 ≠ a + b * r)] :
    IsSurjectiveUnitStarNorm (QuadraticAlgebra F a b) := by
  have _ : Finite (IsLocalRing.ResidueField F) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  refine isSurjectiveUnitStarNorm_quadraticAlgebra_henselian fun rbar ↦ ?_
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective rbar
  rw [← map_pow, ← map_mul, ← map_add]
  exact fun heq ↦
    Fact.out (p := ∀ r : F, r ^ 2 ≠ a + b * r) r ((IsLocalRing.residue F).injective heq)

/-- Trivial-star Henselian `HasBinaryUnitNormRep` (`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem hasBinaryUnitNormRep_of_trivialStar_henselian {R : Type*} [CommRing R] [StarRing R]
    [TrivialStar R] [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [Finite (IsLocalRing.ResidueField R)] (h2 : IsUnit (2 : R)) :
    HasBinaryUnitNormRep R := fun u₁ u₂ ↦ by
  obtain ⟨x, y, _, hxy⟩ := exists_henselian_unit_mul_sq_add_sq_eq h2 1 (u₁.1 * u₂.1) u₁.1
  refine ⟨x, y, ?_⟩
  simp only [StarAlgebra.starNorm_apply, star_trivial, ← sq]
  simpa using hxy

/-- Henselian `QuadraticAlgebra R a 0` (`\label{thm:local-norm-binary-rep-criteria}`). -/
theorem hasBinaryUnitNormRep_quadraticAlgebra_of_henselian {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Finite (IsLocalRing.ResidueField R)]
    (h2 : IsUnit (2 : R)) (a : R) :
    HasBinaryUnitNormRep (QuadraticAlgebra R a 0) := by
  have him_zero : ∀ z : QuadraticAlgebra R a 0, IsSelfAdjoint z → z.im = 0 := fun z hz ↦ by
    have him : -z.im = z.im := congrArg QuadraticAlgebra.im hz.star_eq
    have h2y : (2 : R) * z.im = 0 := by linear_combination -him
    exact h2.mul_left_cancel (by rw [h2y, mul_zero])
  intro u₁ u₂
  obtain ⟨v₁, hv₁⟩ := unit_of_im_zero_quadraticAlgebra him_zero u₁
  obtain ⟨v₂, hv₂⟩ := unit_of_im_zero_quadraticAlgebra him_zero u₂
  obtain ⟨x, y, _, hxy⟩ := exists_henselian_unit_mul_sq_add_sq_eq h2 1 (v₁ * v₂) v₁
  refine ⟨algebraMap R (QuadraticAlgebra R a 0) x, algebraMap R (QuadraticAlgebra R a 0) y, ?_⟩
  have hnorm_alg : ∀ r : R,
      StarAlgebra.starNorm (algebraMap R (QuadraticAlgebra R a 0) r) =
        algebraMap R (QuadraticAlgebra R a 0) (r ^ 2) := fun r ↦ by
    rw [StarAlgebra.starNorm_apply, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      QuadraticAlgebra.norm_algebraMap]
  rw [hnorm_alg x, hnorm_alg y, hv₁, hv₂, ← map_mul, ← map_mul, ← map_add]
  exact congrArg (algebraMap R (QuadraticAlgebra R a 0)) (by simpa using hxy)

/-! ### 5. Determinant Norm-Class Classification of Diagonal Unimodular Hermitian Matrices -/

private lemma reindex_fromBlocks_diagonal {R₀ α β γ : Type*} [Zero R₀] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (e : (α ⊕ β) ≃ γ) (d₁ : α → R₀) (d₂ : β → R₀) :
    Matrix.reindex e e (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)) =
      Matrix.diagonal (Sum.elim d₁ d₂ ∘ e.symm) := by
  rw [Matrix.fromBlocks_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma reindex_fromBlocks_congr_diag {R₀ α β γ : Type*} [CommRing R₀] [StarRing R₀]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : (α ⊕ β) ≃ γ) (A : Matrix α α R₀) (B : Matrix β β R₀)
    (d₁ d₁' : α → R₀) (d₂ d₂' : β → R₀) (d d' : γ → R₀)
    (hd : ∀ x, d (e x) = Sum.elim d₁ d₂ x) (hd' : ∀ x, d' (e x) = Sum.elim d₁' d₂' x)
    (hA : A * Matrix.diagonal d₁ * Aᴴ = Matrix.diagonal d₁')
    (hB : B * Matrix.diagonal d₂ * Bᴴ = Matrix.diagonal d₂') :
    Matrix.reindex e e (Matrix.fromBlocks A 0 0 B) * Matrix.diagonal d *
        (Matrix.reindex e e (Matrix.fromBlocks A 0 0 B))ᴴ = Matrix.diagonal d' := by
  have hdiag : ∀ (f : γ → R₀) (g₁ : α → R₀) (g₂ : β → R₀),
      (∀ x, f (e x) = Sum.elim g₁ g₂ x) → Matrix.diagonal f =
        Matrix.reindex e e (Matrix.fromBlocks (Matrix.diagonal g₁) 0 0 (Matrix.diagonal g₂)) := by
    intro f g₁ g₂ hf
    rw [reindex_fromBlocks_diagonal]
    congr 1
    ext i
    obtain ⟨x, rfl⟩ := e.surjective i
    simp [hf x]
  rw [hdiag d d₁ d₂ hd, hdiag d' d₁' d₂' hd', Matrix.conjTranspose_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hA, hB]

section DiagonalClassification

variable {R : Type*} [CommRing R] [StarRing R]

/-- Rank-`2` `SL₂(R)` normalization (`\label{thm:local-norm-diagonal-classification}`). -/
theorem exists_sl2_congruence_diagonal_pair (u₁ u₂ : selfAdjointUnits R) {x y : R}
    (hxy :
      StarAlgebra.starNorm x + (u₁.1 : R) * (u₂.1 : R) * StarAlgebra.starNorm y = (u₁.1 : R)) :
    ∃ P : Matrix (Fin 2) (Fin 2) R,
      P.det = 1 ∧
        P * Matrix.diagonal ![(u₁.1 : R), (u₂.1 : R)] * Pᴴ =
          Matrix.diagonal ![1, (u₁.1 : R) * (u₂.1 : R)] := by
  let P : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of ![![(↑u₁.1⁻¹ : R) * x, y], ![-(u₂.1 : R) * star y, star x]]
  have hu₁inv_star : star (↑u₁.1⁻¹ : R) = (↑u₁.1⁻¹ : R) := (inv_mem u₁.2).star_eq
  have hu₂_star : star (u₂.1 : R) = (u₂.1 : R) := u₂.2.star_eq
  have hinv : (↑u₁.1⁻¹ : R) * (u₁.1 : R) = 1 := u₁.1.inv_mul
  rw [StarAlgebra.starNorm_apply, StarAlgebra.starNorm_apply] at hxy
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination (↑u₁.1⁻¹ : R) * hxy + (1 - (u₂.1 : R) * y * star y) * hinv
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    fin_cases i
    · fin_cases j
      · dsimp [P, Matrix.diagonal]
        simp only [star_mul, hu₁inv_star]
        linear_combination
          (↑u₁.1⁻¹ : R) * hxy + (1 + (↑u₁.1⁻¹ : R) * x * star x - (u₂.1 : R) * y * star y) * hinv
      · dsimp [P, Matrix.diagonal]
        simp only [star_mul, star_neg, star_star, hu₂_star]
        linear_combination -x * y * (u₂.1 : R) * hinv
    · fin_cases j
      · dsimp [P, Matrix.diagonal]
        simp only [star_mul, hu₁inv_star]
        linear_combination -(u₂.1 : R) * star x * star y * hinv
      · dsimp [P, Matrix.diagonal]
        simp only [star_mul, star_neg, star_star, hu₂_star]
        linear_combination (u₂.1 : R) * hxy

/-- `SL_{m+1}(R)` normal form (`\label{thm:local-norm-diagonal-classification}`). -/
theorem exists_det_one_congruence_diagonal_normalForm (hrep : HasBinaryUnitNormRep R) :
    ∀ (m : ℕ) (u : Fin (m + 1) → selfAdjointUnits R),
      ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) R, P.det = 1 ∧
        P * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * Pᴴ =
          Matrix.diagonal (Function.update (fun _ ↦ (1 : R)) (Fin.last m) (((∏ i, u i).1 : R)))
  | 0, _ => by
    refine ⟨1, Matrix.det_one, ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simp
  | m + 1, u => by
    let uInit : Fin (m + 1) → selfAdjointUnits R := fun i ↦ u i.castSucc
    obtain ⟨P₁, hP₁det, hP₁⟩ := exists_det_one_congruence_diagonal_normalForm hrep m uInit
    let U : selfAdjointUnits R := ∏ i : Fin (m + 1), uInit i
    let uLast : selfAdjointUnits R := u (Fin.last (m + 1))
    obtain ⟨x, y, hxy⟩ := hrep U uLast
    obtain ⟨P₂, hP₂det, hP₂⟩ := exists_sl2_congruence_diagonal_pair U uLast hxy
    let B₁ := Matrix.reindex (@finSumFinEquiv (m + 1) 1) (@finSumFinEquiv (m + 1) 1)
      (Matrix.fromBlocks P₁ 0 0 (1 : Matrix (Fin 1) (Fin 1) R))
    let B₂ := Matrix.reindex (@finSumFinEquiv m 2) (@finSumFinEquiv m 2)
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 P₂)
    let dMid : Fin (m + 2) → R := fun j ↦
      if j.1 = m then (U.1 : R) else if j.1 = m + 1 then (uLast.1 : R) else 1
    have hB₁det : B₁.det = 1 := by
      change (Matrix.reindex _ _ _).det = 1
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hP₁det, Matrix.det_one, mul_one]
    have hB₂det : B₂.det = 1 := by
      change (Matrix.reindex _ _ _).det = 1
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, hP₂det, one_mul]
    have hstep₁ : B₁ * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * B₁ᴴ = Matrix.diagonal dMid := by
      refine reindex_fromBlocks_congr_diag (@finSumFinEquiv (m + 1) 1) P₁ 1
        (fun i ↦ ((uInit i).1 : R))
        (Function.update (fun _ : Fin (m + 1) ↦ (1 : R)) (Fin.last m) (U.1 : R))
        (fun _ ↦ (uLast.1 : R)) (fun _ ↦ (uLast.1 : R)) _ dMid ?_ ?_ hP₁ ?_
      · rintro (i₁ | i₂)
        · have hc : (@finSumFinEquiv (m + 1) 1) (Sum.inl i₁) = i₁.castSucc :=
            Fin.ext (by simp [finSumFinEquiv_apply_left])
          rw [hc, Sum.elim_inl]
        · rw [Subsingleton.elim i₂ 0]
          have hc : (@finSumFinEquiv (m + 1) 1) (Sum.inr 0) = Fin.last (m + 1) :=
            Fin.ext (by simp [finSumFinEquiv_apply_right])
          rw [hc, Sum.elim_inr]
      · rintro (i₁ | i₂)
        · by_cases hi₁ : i₁ = Fin.last m
          · subst hi₁
            simp [dMid, finSumFinEquiv_apply_left]
          · have hval_ne : i₁.1 ≠ m := fun h ↦ hi₁ (Fin.ext h)
            have hlt := i₁.2
            simp [dMid, finSumFinEquiv_apply_left, hi₁, hval_ne, show i₁.1 ≠ m + 1 by omega]
        · rw [Subsingleton.elim i₂ 0]
          simp [dMid, finSumFinEquiv_apply_right]
      · rw [Matrix.conjTranspose_one, one_mul, mul_one]
    have hprod : (U.1 : R) * (uLast.1 : R) = ((∏ i : Fin (m + 2), u i).1 : R) :=
      congrArg (fun z : selfAdjointUnits R ↦ ((z : Rˣ) : R)) (Fin.prod_univ_castSucc u).symm
    refine ⟨B₂ * B₁, by rw [Matrix.det_mul, hB₂det, hB₁det, mul_one], ?_⟩
    have hassoc : B₂ * B₁ * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * (B₂ * B₁)ᴴ =
        B₂ * (B₁ * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * B₁ᴴ) * B₂ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hstep₁]
    refine reindex_fromBlocks_congr_diag (@finSumFinEquiv m 2) 1 P₂
      (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R)) ![(U.1 : R), (uLast.1 : R)]
      ![1, ((∏ i : Fin (m + 2), u i).1 : R)] dMid _ ?_ ?_ ?_ (hprod ▸ hP₂)
    · rintro (i₁ | i₂)
      · have hlt := i₁.2
        simp [dMid, finSumFinEquiv_apply_left, show i₁.1 ≠ m by omega, show i₁.1 ≠ m + 1 by omega]
      · fin_cases i₂
        · simp [dMid, finSumFinEquiv_apply_right]
        · simp [dMid, finSumFinEquiv_apply_right]
    · rintro (i₁ | i₂)
      · have hne : (@finSumFinEquiv m 2) (Sum.inl i₁) ≠ Fin.last (m + 1) := fun heq ↦ by
          have hv : i₁.1 = m + 1 := by
            simpa [finSumFinEquiv_apply_left] using congrArg Fin.val heq
          omega
        rw [Sum.elim_inl, Function.update_of_ne hne]
      · fin_cases i₂
        · simp only [Fin.zero_eta, Sum.elim_inr, Matrix.cons_val_zero]
          have hne : (@finSumFinEquiv m 2) (Sum.inr 0) ≠ Fin.last (m + 1) := fun heq ↦ by
            have hv : m = m + 1 := by
              simpa [finSumFinEquiv_apply_right] using congrArg Fin.val heq
            omega
          rw [Function.update_of_ne hne]
        · simp only [Fin.mk_one]
          have heq : (@finSumFinEquiv m 2) (Sum.inr 1) = Fin.last (m + 1) :=
            Fin.ext (by simp [finSumFinEquiv_apply_right])
          simp [heq]
    · rw [Matrix.conjTranspose_one, one_mul, mul_one]

/-- `GLₙ(R)` determinant norm-class classification
(`\label{thm:local-norm-diagonal-classification}`). -/
theorem congruent_diagonal_iff_prod_quotient_eq (hrep : HasBinaryUnitNormRep R) {n : ℕ}
    (u v : Fin n → selfAdjointUnits R) :
    (∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q.det ∧
        Q * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * Qᴴ =
          Matrix.diagonal (fun i ↦ ((v i).1 : R))) ↔
      (QuotientGroup.mk (∏ i, u i) : selfAdjointUnits R ⧸ unitStarNormSubgroup R) =
        QuotientGroup.mk (∏ i, v i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQdet, hQ⟩
    let w : Rˣ := hQdet.unit
    have hw : (w : R) = Q.det := IsUnit.unit_spec hQdet
    have hdet := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal,
      Matrix.det_diagonal, ← hw] at hdet
    rw [QuotientGroup.eq]
    refine ⟨w, Subtype.ext (Units.ext ?_)⟩
    rw [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply, Subgroup.coe_mul, Units.val_mul,
      Subgroup.coe_inv]
    have hprod_u : (((∏ i, u i : selfAdjointUnits R) : Rˣ) : R) = ∏ i, ((u i).1 : R) := by simp
    have hprod_v : (((∏ i, v i : selfAdjointUnits R) : Rˣ) : R) = ∏ i, ((v i).1 : R) := by simp
    rw [← hprod_u, ← hprod_v] at hdet
    linear_combination (↑(∏ i, u i).1⁻¹ : R) * hdet - (w : R) * star (w : R) * (∏ i, u i).1.inv_mul
  · intro hquot
    cases n with
    | zero => exact ⟨1, by simp, Matrix.ext fun i ↦ Fin.elim0 i⟩
    | succ m =>
      obtain ⟨P₁, hP₁det, hP₁⟩ := exists_det_one_congruence_diagonal_normalForm hrep m u
      obtain ⟨P₂, hP₂det, hP₂⟩ := exists_det_one_congruence_diagonal_normalForm hrep m v
      rcases QuotientGroup.eq.mp hquot with ⟨w, hw⟩
      have hwval : (w : R) * star (w : R) * ((∏ i, u i).1 : R) = ((∏ i, v i).1 : R) := by
        have h1 := congrArg (fun z : selfAdjointUnits R ↦ ((z : Rˣ) : R)) hw
        simp only [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply, Subgroup.coe_mul,
          Units.val_mul, Subgroup.coe_inv] at h1
        linear_combination ((∏ i, u i).1 : R) * h1 + ((∏ i, v i).1 : R) * (∏ i, u i).1.mul_inv
      let dW : Fin (m + 1) → R := Function.update (fun _ ↦ (1 : R)) (Fin.last m) (w : R)
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.diagonal dW
      have hDdet : IsUnit D.det := by
        rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
        have hinit : ∏ i : Fin m, dW i.castSucc = 1 :=
          Finset.prod_eq_one fun i _ ↦ Function.update_of_ne (Fin.castSucc_ne_last i) _ _
        rw [hinit, one_mul]
        simp [dW]
      have hDnorm : D * Matrix.diagonal (Function.update (fun _ ↦ (1 : R)) (Fin.last m)
            (((∏ i, u i).1 : R))) * Dᴴ =
          Matrix.diagonal (Function.update (fun _ ↦ (1 : R)) (Fin.last m)
            (((∏ i, v i).1 : R))) := by
        dsimp only [D]
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        by_cases hi : i = Fin.last m
        · subst hi
          simp only [dW, Pi.star_apply, Function.update_self]
          exact (mul_right_comm (w : R) ((∏ i, u i).1 : R) (star (w : R))).trans hwval
        · simp [dW, hi]
      have hP₂u : IsUnit P₂.det := hP₂det ▸ isUnit_one
      have hP₂Hu : IsUnit P₂ᴴ.det := by
        rw [Matrix.det_conjTranspose, hP₂det, star_one]
        exact isUnit_one
      refine ⟨P₂⁻¹ * D * P₁, ?_, ?_⟩
      · simp only [Matrix.det_mul, Matrix.det_nonsing_inv, hP₂det, Ring.inverse_one, one_mul,
          hP₁det, mul_one]
        exact hDdet
      · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
        calc
          P₂⁻¹ * D * P₁ * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * (P₁ᴴ * (Dᴴ * P₂ᴴ⁻¹)) =
              P₂⁻¹ * (D * (P₁ * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * P₁ᴴ) * Dᴴ) * P₂ᴴ⁻¹ := by
            simp only [Matrix.mul_assoc]
          _ = (P₂⁻¹ * P₂) * Matrix.diagonal (fun i ↦ ((v i).1 : R)) * (P₂ᴴ * P₂ᴴ⁻¹) := by
            rw [hP₁, hDnorm, ← hP₂]
            simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i ↦ ((v i).1 : R)) := by
            rw [Matrix.nonsing_inv_mul _ hP₂u, Matrix.mul_nonsing_inv _ hP₂Hu, one_mul, mul_one]

/-- Unconditional congruence under `IsSurjectiveUnitStarNorm`
(`\label{thm:local-norm-diagonal-classification}`). -/
theorem IsSurjectiveUnitStarNorm.exists_congruence_diagonal (h : IsSurjectiveUnitStarNorm R)
    {n : ℕ} (u v : Fin n → selfAdjointUnits R) :
    ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q.det ∧
      Q * Matrix.diagonal (fun i ↦ ((u i).1 : R)) * Qᴴ =
        Matrix.diagonal (fun i ↦ ((v i).1 : R)) :=
  (congruent_diagonal_iff_prod_quotient_eq h.hasBinaryUnitNormRep u v).mpr
    (h.prod_quotient_eq Finset.univ u v)

end DiagonalClassification

/-! ### 6. Concrete Split, Finite, Ramified, and Archimedean Sharpness Witnesses -/

/-- Split star ring `R × R` (`\label{def:local-norm-split-and-complex}`). -/
@[ext] structure SplitStarRing (R : Type*) where
  /-- First coordinate. -/
  fst : R
  /-- Second coordinate. -/
  snd : R

namespace SplitStarRing

section Instances

variable {R : Type*} [CommRing R]

instance instZero : Zero (SplitStarRing R) := ⟨⟨0, 0⟩⟩

instance instOne : One (SplitStarRing R) := ⟨⟨1, 1⟩⟩

instance instAdd : Add (SplitStarRing R) := ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩

instance instNeg : Neg (SplitStarRing R) := ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩

instance instSub : Sub (SplitStarRing R) := ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩

instance instMul : Mul (SplitStarRing R) := ⟨fun x y ↦ ⟨x.1 * y.1, x.2 * y.2⟩⟩

instance instNatCast : NatCast (SplitStarRing R) := ⟨fun n ↦ ⟨n, n⟩⟩

instance instIntCast : IntCast (SplitStarRing R) := ⟨fun n ↦ ⟨n, n⟩⟩

instance instPowNat : Pow (SplitStarRing R) ℕ := ⟨fun x n ↦ ⟨x.1 ^ n, x.2 ^ n⟩⟩

instance instSMulNat : SMul ℕ (SplitStarRing R) := ⟨fun n x ↦ ⟨n • x.1, n • x.2⟩⟩

instance instSMulInt : SMul ℤ (SplitStarRing R) := ⟨fun n x ↦ ⟨n • x.1, n • x.2⟩⟩

/-- Coordinatewise `CommRing` (`\label{def:local-norm-split-and-complex}`). -/
instance instCommRing : CommRing (SplitStarRing R) :=
  Function.Injective.commRing (fun x : SplitStarRing R ↦ (x.fst, x.snd))
    (fun _ _ h ↦ SplitStarRing.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Coordinate-swap `StarRing` (`\label{def:local-norm-split-and-complex}`). -/
instance instStarRing : StarRing (SplitStarRing R) where
  star x := ⟨x.2, x.1⟩
  star_involutive _ := SplitStarRing.ext rfl rfl
  star_mul x y := SplitStarRing.ext (mul_comm x.2 y.2) (mul_comm x.1 y.1)
  star_add _ _ := SplitStarRing.ext rfl rfl

variable (R)

/-- Canonical `SplitStarRing R ≃+* R × R` (`\label{def:local-norm-split-and-complex}`). -/
def ringEquivProd : SplitStarRing R ≃+* R × R where
  toFun x := (x.1, x.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := SplitStarRing.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Diagonal `Rˣ ≃* selfAdjointUnits (SplitStarRing R)`
(`\label{def:local-norm-split-and-complex}`). -/
def diagUnitEquiv : Rˣ ≃* selfAdjointUnits (SplitStarRing R) where
  toFun u :=
    ⟨⟨⟨(u : R), (u : R)⟩, ⟨(↑u⁻¹ : R), (↑u⁻¹ : R)⟩,
      SplitStarRing.ext u.mul_inv u.mul_inv, SplitStarRing.ext u.inv_mul u.inv_mul⟩,
      isSelfAdjoint_iff.mpr rfl⟩
  invFun w :=
    ⟨(w.1 : SplitStarRing R).fst, (↑w.1⁻¹ : SplitStarRing R).fst,
      congrArg SplitStarRing.fst w.1.mul_inv, congrArg SplitStarRing.fst w.1.inv_mul⟩
  left_inv _ := Units.ext rfl
  right_inv w :=
    Subtype.ext (Units.ext (SplitStarRing.ext rfl (congrArg SplitStarRing.fst w.2.star_eq).symm))
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

variable {R}

/-- Evaluation of `ringEquivProd` (`\label{def:local-norm-split-and-complex}`). -/
@[simp] theorem ringEquivProd_apply (x : SplitStarRing R) : ringEquivProd R x = (x.fst, x.snd) :=
  rfl

/-- Inverse evaluation of `ringEquivProd` (`\label{def:local-norm-split-and-complex}`). -/
@[scoped simp] theorem ringEquivProd_symm_apply (p : R × R) :
    (ringEquivProd R).symm p = ⟨p.1, p.2⟩ := rfl

/-- Forward evaluation of `diagUnitEquiv` (`\label{def:local-norm-split-and-complex}`). -/
theorem coe_diagUnitEquiv_apply (u : Rˣ) :
    (((diagUnitEquiv R u : selfAdjointUnits (SplitStarRing R)) : (SplitStarRing R)ˣ) :
      SplitStarRing R) = ⟨(u : R), (u : R)⟩ := rfl

/-- Inverse evaluation of `diagUnitEquiv` (`\label{def:local-norm-split-and-complex}`). -/
theorem coe_diagUnitEquiv_symm_apply (w : selfAdjointUnits (SplitStarRing R)) :
    ((diagUnitEquiv R).symm w : R) = ((w : (SplitStarRing R)ˣ) : SplitStarRing R).fst := rfl

end Instances

end SplitStarRing

/-- `SplitStarRing R` norm surjectivity (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem isSurjectiveUnitStarNorm_splitStarRing (R : Type*) [CommRing R] :
    IsSurjectiveUnitStarNorm (SplitStarRing R) := fun w ↦ by
  let u : Rˣ := (SplitStarRing.diagUnitEquiv R).symm w
  let z : (SplitStarRing R)ˣ :=
    ⟨⟨(u : R), 1⟩, ⟨(↑u⁻¹ : R), 1⟩,
      SplitStarRing.ext u.mul_inv (mul_one 1), SplitStarRing.ext u.inv_mul (mul_one 1)⟩
  refine ⟨z, Subtype.ext (Units.ext ?_)⟩
  have hval := congrArg (fun t : selfAdjointUnits (SplitStarRing R) ↦
    ((t : (SplitStarRing R)ˣ) : SplitStarRing R))
    ((SplitStarRing.diagUnitEquiv R).apply_symm_apply w)
  rw [← hval, SplitStarRing.coe_diagUnitEquiv_apply, coe_unitStarNormHom_apply,
    StarAlgebra.starNorm_apply]
  exact SplitStarRing.ext (mul_one (u : R)) (one_mul (u : R))

/-- `SplitStarRing R` binary norm representation (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem hasBinaryUnitNormRep_splitStarRing (R : Type*) [CommRing R] :
    HasBinaryUnitNormRep (SplitStarRing R) :=
  (isSurjectiveUnitStarNorm_splitStarRing R).hasBinaryUnitNormRep

/-- `QuadraticAlgebra R 0 1` norm surjectivity (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem isSurjectiveUnitStarNorm_quadraticAlgebra_zero_one (R : Type*) [CommRing R] :
    IsSurjectiveUnitStarNorm (QuadraticAlgebra R 0 1) := by
  have him0 : ∀ z : QuadraticAlgebra R 0 1, IsSelfAdjoint z → z.im = 0 := fun z hz ↦ by
    have hre : z.re + 1 * z.im = z.re := congrArg QuadraticAlgebra.re hz.star_eq
    linear_combination hre
  intro v
  obtain ⟨u, hu⟩ := unit_of_im_zero_quadraticAlgebra him0 v
  let z0 : QuadraticAlgebra R 0 1 := ⟨1, (u : R) - 1⟩
  have hnz : z0.norm = (u : R) := by simp [z0, QuadraticAlgebra.norm_def]
  have hzu : IsUnit z0 := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hnz ▸ u.isUnit)
  refine ⟨hzu.unit, Subtype.ext (Units.ext ?_)⟩
  rw [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, IsUnit.unit_spec hzu, hnz, hu]

/-- Finite witness `𝔽₉` norm surjectivity (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem isSurjectiveUnitStarNorm_gaussianZModThree :
    IsSurjectiveUnitStarNorm (QuadraticAlgebra (ZMod 3) (-1) 0) := by
  let _ : Fact (∀ r : ZMod 3, r ^ 2 ≠ (-1 : ZMod 3) + 0 * r) := ⟨by decide⟩
  exact isSurjectiveUnitStarNorm_quadraticAlgebra_finiteField

/-- Ramified negative witness `QuadraticAlgebra (ZMod 3) 0 0`
(`\label{prop:local-norm-concrete-witnesses}`). -/
theorem not_isSurjectiveUnitStarNorm_dualZModThree :
    ¬ IsSurjectiveUnitStarNorm (QuadraticAlgebra (ZMod 3) 0 0) := fun hsurj ↦ by
  obtain ⟨u, hu⟩ :=
    hsurj (⟨(-1 : (QuadraticAlgebra (ZMod 3) 0 0)ˣ), neg_one_mem_selfAdjointUnits⟩)
  have hval := congrArg (fun z : selfAdjointUnits (QuadraticAlgebra (ZMod 3) 0 0) ↦
    ((z : (QuadraticAlgebra (ZMod 3) 0 0)ˣ) : QuadraticAlgebra (ZMod 3) 0 0).re) hu
  rw [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hval
  have hre : (u : QuadraticAlgebra (ZMod 3) 0 0).re ^ 2 = (-1 : ZMod 3) := by
    simpa [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_one, sq] using hval
  revert hre
  generalize (u : QuadraticAlgebra (ZMod 3) 0 0).re = r
  revert r
  decide

/-- Ramified positive witness (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem hasBinaryUnitNormRep_dualZModThree :
    HasBinaryUnitNormRep (QuadraticAlgebra (ZMod 3) 0 0) := by
  let E := QuadraticAlgebra (ZMod 3) 0 0
  have h2u : IsUnit (2 : ZMod 3) := by decide
  have him0 : ∀ z : E, IsSelfAdjoint z → z.im = 0 := fun z hz ↦ by
    have him : -z.im = z.im := congrArg QuadraticAlgebra.im hz.star_eq
    have h2 : (2 : ZMod 3) * z.im = 0 := by linear_combination -him
    exact h2u.mul_left_cancel (by rw [h2, mul_zero])
  intro u₁ u₂
  obtain ⟨v₁, hv₁⟩ := unit_of_im_zero_quadraticAlgebra him0 u₁
  obtain ⟨v₂, hv₂⟩ := unit_of_im_zero_quadraticAlgebra him0 u₂
  obtain ⟨x, y, hxy⟩ := exists_zmod_unit_mul_sq_add_sq_eq 3 (by decide) 1 (v₁ * v₂) (v₁ : ZMod 3)
  refine ⟨algebraMap (ZMod 3) E x, algebraMap (ZMod 3) E y, ?_⟩
  rw [StarAlgebra.starNorm_apply, StarAlgebra.starNorm_apply,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    QuadraticAlgebra.norm_algebraMap, QuadraticAlgebra.norm_algebraMap, hv₁, hv₂,
    ← map_mul, ← map_mul, ← map_add]
  exact congrArg (algebraMap (ZMod 3) E) (by simpa using hxy)

/-- Archimedean `selfAdjointUnits ℂ ≃* ℝˣ` (`\label{def:local-norm-split-and-complex}`). -/
noncomputable def complexSelfAdjointUnitsEquiv : selfAdjointUnits ℂ ≃* ℝˣ where
  toFun u :=
    have him : (u.1 : ℂ).im = 0 := Complex.conj_eq_iff_im.mp u.2.star_eq
    have him_inv : (↑u.1⁻¹ : ℂ).im = 0 := Complex.conj_eq_iff_im.mp (inv_mem u.2).star_eq
    have hmul : (u.1 : ℂ).re * (↑u.1⁻¹ : ℂ).re = 1 := by
      have h1 := congrArg Complex.re u.1.mul_inv
      rw [Complex.mul_re, Complex.one_re, him, him_inv, mul_zero, sub_zero] at h1
      exact h1
    Units.mkOfMulEqOne (u.1 : ℂ).re (↑u.1⁻¹ : ℂ).re hmul
  invFun r :=
    ⟨Units.map Complex.ofRealHom.toMonoidHom r,
      isSelfAdjoint_iff.mpr (Complex.conj_ofReal (r : ℝ))⟩
  left_inv u :=
    Subtype.ext (Units.ext (Complex.ext rfl (Complex.conj_eq_iff_im.mp u.2.star_eq).symm))
  right_inv _ := Units.ext rfl
  map_mul' u v := by
    apply Units.ext
    have him_u : (u.1 : ℂ).im = 0 := Complex.conj_eq_iff_im.mp u.2.star_eq
    have him_v : (v.1 : ℂ).im = 0 := Complex.conj_eq_iff_im.mp v.2.star_eq
    change ((u.1 : ℂ) * (v.1 : ℂ)).re = (u.1 : ℂ).re * (v.1 : ℂ).re
    simp [Complex.mul_re, him_u, him_v]

/-- Evaluation of `complexSelfAdjointUnitsEquiv` (`\label{def:local-norm-split-and-complex}`). -/
theorem coe_complexSelfAdjointUnitsEquiv_apply (u : selfAdjointUnits ℂ) :
    (complexSelfAdjointUnitsEquiv u : ℝ) = ((u : ℂˣ) : ℂ).re := rfl

/-- Inverse of `complexSelfAdjointUnitsEquiv` (`\label{def:local-norm-split-and-complex}`). -/
theorem coe_complexSelfAdjointUnitsEquiv_symm_apply (r : ℝˣ) :
    (((MulEquiv.symm complexSelfAdjointUnitsEquiv r : selfAdjointUnits ℂ) : ℂˣ) : ℂ) = (r : ℝ) :=
  rfl

/-- `complexSelfAdjointUnitsEquiv` on `-1` (`\label{def:local-norm-split-and-complex}`). -/
@[simp] theorem complexSelfAdjointUnitsEquiv_negOne :
    complexSelfAdjointUnitsEquiv ⟨-1, neg_one_mem_selfAdjointUnits⟩ = -1 :=
  Units.ext (by norm_num [coe_complexSelfAdjointUnitsEquiv_apply])

/-- `u ∈ unitStarNormSubgroup ℂ ↔ 0 < Re(u)` (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem mem_unitStarNormSubgroup_complex_iff {u : selfAdjointUnits ℂ} :
    u ∈ unitStarNormSubgroup ℂ ↔ 0 < ((u : ℂˣ) : ℂ).re := by
  refine ⟨?_, fun hpos ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    rw [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply]
    change 0 < ((z : ℂ) * (starRingEnd ℂ) (z : ℂ)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr (Units.ne_zero z)
  · let s : ℝ := Real.sqrt ((u : ℂˣ) : ℂ).re
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
    refine ⟨Units.mk0 (s : ℂ) hs0, Subtype.ext (Units.ext ?_)⟩
    rw [coe_unitStarNormHom_apply, StarAlgebra.starNorm_apply]
    change (s : ℂ) * (starRingEnd ℂ) (s : ℂ) = ((u : ℂˣ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hpos.le]
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp u.2.star_eq).symm

/-- `¬ IsSurjectiveUnitStarNorm ℂ` (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem not_isSurjectiveUnitStarNorm_complex : ¬ IsSurjectiveUnitStarNorm ℂ := fun hsurj ↦ by
  have hmem : (⟨-1, neg_one_mem_selfAdjointUnits⟩ : selfAdjointUnits ℂ) ∈
      unitStarNormSubgroup ℂ := hsurj _
  rw [mem_unitStarNormSubgroup_complex_iff] at hmem
  norm_num at hmem

/-- `(unitStarNormSubgroup ℂ).index = 2` (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem index_unitStarNormSubgroup_complex : (unitStarNormSubgroup ℂ).index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨⟨-1, neg_one_mem_selfAdjointUnits⟩, ?_, fun b ↦ ?_⟩
  · rw [mem_unitStarNormSubgroup_complex_iff]
    norm_num
  · have hre_ne : ((b : ℂˣ) : ℂ).re ≠ 0 :=
      coe_complexSelfAdjointUnitsEquiv_apply b ▸ (complexSelfAdjointUnitsEquiv b).ne_zero
    rcases lt_or_gt_of_ne hre_ne with hneg | hpos
    · left
      rw [mem_unitStarNormSubgroup_complex_iff]
      change 0 < (((b : ℂˣ) : ℂ) * (-1 : ℂ)).re
      simp only [mul_neg, mul_one, Complex.neg_re, Left.neg_pos_iff]
      exact hneg
    · exact Or.inr (mem_unitStarNormSubgroup_complex_iff.mpr hpos)

/-- Archimedean `(selfAdjointUnits ℂ ⧸ unitStarNormSubgroup ℂ) ≃* Multiplicative (ZMod 2)`
(`\label{def:local-norm-split-and-complex}`). -/
noncomputable def complexNormQuotientEquiv :
    (selfAdjointUnits ℂ ⧸ unitStarNormSubgroup ℂ) ≃* Multiplicative (ZMod 2) :=
  let signHom : selfAdjointUnits ℂ →* Multiplicative (ZMod 2) :=
    { toFun := fun u ↦ if 0 < ((u : ℂˣ) : ℂ).re then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have him_u : ((u : ℂˣ) : ℂ).im = 0 := Complex.conj_eq_iff_im.mp u.2.star_eq
        have him_v : ((v : ℂˣ) : ℂ).im = 0 := Complex.conj_eq_iff_im.mp v.2.star_eq
        have hre_u : ((u : ℂˣ) : ℂ).re ≠ 0 :=
          coe_complexSelfAdjointUnitsEquiv_apply u ▸ (complexSelfAdjointUnitsEquiv u).ne_zero
        have hre_v : ((v : ℂˣ) : ℂ).re ≠ 0 :=
          coe_complexSelfAdjointUnitsEquiv_apply v ▸ (complexSelfAdjointUnitsEquiv v).ne_zero
        have hmul_re : (((u * v : selfAdjointUnits ℂ) : ℂˣ) : ℂ).re =
            ((u : ℂˣ) : ℂ).re * ((v : ℂˣ) : ℂ).re := by
          change (((u : ℂˣ) : ℂ) * ((v : ℂˣ) : ℂ)).re = _
          simp [Complex.mul_re, him_u, him_v]
        rw [hmul_re]
        by_cases hu : 0 < ((u : ℂˣ) : ℂ).re
        · by_cases hv : 0 < ((v : ℂˣ) : ℂ).re
          · simp [hu, hv, mul_pos hu hv]
          · simp [hu, hv, not_lt_of_gt (mul_neg_of_pos_of_neg hu
              (lt_of_le_of_ne (le_of_not_gt hv) hre_v))]
        · have hu_neg : ((u : ℂˣ) : ℂ).re < 0 := lt_of_le_of_ne (le_of_not_gt hu) hre_u
          by_cases hv : 0 < ((v : ℂˣ) : ℂ).re
          · simp [hu, hv, not_lt_of_gt (mul_neg_of_neg_of_pos hu_neg hv)]
          · have hv_neg : ((v : ℂˣ) : ℂ).re < 0 := lt_of_le_of_ne (le_of_not_gt hv) hre_v
            simp only [hu, hv, mul_pos_of_neg_of_neg hu_neg hv_neg, ↓reduceIte, ← ofAdd_add]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h11, ofAdd_zero] }
  have hker : unitStarNormSubgroup ℂ = signHom.ker := by
    ext u
    rw [mem_unitStarNormSubgroup_complex_iff, MonoidHom.mem_ker]
    dsimp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hpos : 0 < ((u : ℂˣ) : ℂ).re
    · simp [hpos]
    · simp only [hpos, ↓reduceIte, false_iff]
      intro h0
      have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg Multiplicative.toAdd h0
      revert h10
      decide
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfRightInverse signHom
      (fun z ↦ if z = 1 then 1 else ⟨-1, neg_one_mem_selfAdjointUnits⟩) fun z ↦ by
        rcases eq_or_ne z 1 with rfl | hne
        · simp
        · simp only [hne, ↓reduceIte]
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (Multiplicative.toAdd z) with ha | ha
          · exact absurd (by rw [← ofAdd_toAdd z, ha, ofAdd_zero]) hne
          · have hz : z = Multiplicative.ofAdd (1 : ZMod 2) := by rw [← ofAdd_toAdd z, ha]
            rw [hz]
            dsimp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk]
            norm_num)

/-- `complexNormQuotientEquiv 1 = 1` (`\label{def:local-norm-split-and-complex}`). -/
@[simp] theorem complexNormQuotientEquiv_one : complexNormQuotientEquiv 1 = 1 :=
  map_one complexNormQuotientEquiv

/-- `complexNormQuotientEquiv` on `-1` (`\label{def:local-norm-split-and-complex}`). -/
theorem complexNormQuotientEquiv_negOne :
    complexNormQuotientEquiv (QuotientGroup.mk ⟨-1, neg_one_mem_selfAdjointUnits⟩) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
  simp only [complexNormQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  norm_num

/-- Sharpness witness `¬ HasBinaryUnitNormRep ℂ` (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem not_hasBinaryUnitNormRep_complex : ¬ HasBinaryUnitNormRep ℂ := fun hrep ↦ by
  let m1 : selfAdjointUnits ℂ := ⟨-1, neg_one_mem_selfAdjointUnits⟩
  obtain ⟨x, y, hxy⟩ := hrep m1 m1
  have hre := congrArg Complex.re hxy
  simp only [m1, Units.val_neg, Units.val_one, neg_mul, one_mul, neg_neg,
    StarAlgebra.starNorm_apply] at hre
  change ((x * (starRingEnd ℂ) x) + (y * (starRingEnd ℂ) y)).re = (-1 : ℂ).re at hre
  rw [Complex.mul_conj, Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.neg_re, Complex.one_re] at hre
  linarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y]

/-- Matrix sharpness `diag(-1, -1) ≄ diag(1, 1)` (`\label{prop:local-norm-concrete-witnesses}`). -/
theorem not_exists_congruence_neg_one_pair_complex :
    ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Q * Matrix.diagonal ![-1, -1] * Qᴴ = Matrix.diagonal ![1, 1] := by
  rintro ⟨Q, hQ⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hQ
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, mul_zero, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.conjTranspose_apply,
    mul_neg, mul_one, neg_mul] at h00
  change (-(Q 0 0 * (starRingEnd ℂ) (Q 0 0)) + -(Q 0 1 * (starRingEnd ℂ) (Q 0 1))).re = 1 at h00
  rw [Complex.mul_conj, Complex.mul_conj, Complex.add_re, Complex.neg_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_re] at h00
  linarith [Complex.normSq_nonneg (Q 0 0), Complex.normSq_nonneg (Q 0 1)]

end HermitianLattices.LocalNormClasses
