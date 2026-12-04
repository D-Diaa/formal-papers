module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.Consequences.Clifford
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Consequences.PointSeparation
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.SectionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Basepoint-Free Linear Systems and Holomorphy Conductors on Complex Function Fields

Foundations for Max Noether's theorem on an algebraic function field `F / ℂ`:
* Evaluation `placeEval` at places of degree `1` over `ℂ`.
* Strong approximation and conductor existence for birational affine coordinate rings.
* Basepoint-freeness (`IsDivisorBPF`), system fields (`systemField`), and cofinite
  basepoint-freeness of `D - P` (`cofinite_isDivisorBPF_sub_ofPoint`).
-/

public section

open scoped IntermediateField
open TauCeti AlgebraicGeometry

namespace AlgebraicGeometry.K3Projective

noncomputable section

section PlaceEval

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- Every place of an algebraic function field over `ℂ` has degree `1`. -/
private lemma place_degree_eq_one (hF : IsFunctionField ℂ F) (P : Place ℂ F) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF

/-- `ℂ` is integrally closed in any algebraic function field `F / ℂ`. -/
lemma complex_isIntegrallyClosedIn : IsIntegrallyClosedIn ℂ F :=
  isIntegrallyClosedIn_of_isAlgClosed

/-- Evaluation `P.integers →ₐ[ℂ] ℂ` at a place `P` of `F / ℂ`. -/
@[expose] def placeEval (hF : IsFunctionField ℂ F) (P : Place ℂ F) : P.integers →ₐ[ℂ] ℂ :=
  (P.residueFieldEquivOfDegreeEqOne
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom ℂ P.integers P.ResidueField)

lemma placeEval_apply (hF : IsFunctionField ℂ F) (P : Place ℂ F) (z : P.integers) :
    placeEval hF P z =
      (P.residueFieldEquivOfDegreeEqOne
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm
        (IsLocalRing.residue P.integers z) := rfl

lemma placeEval_algebraMap (hF : IsFunctionField ℂ F) (P : Place ℂ F) (c : ℂ) :
    placeEval hF P (algebraMap ℂ P.integers c) = c :=
  AlgHom.commutes (placeEval hF P) c

lemma placeEval_eq_zero_iff_valuation_lt_one (hF : IsFunctionField ℂ F) (P : Place ℂ F)
    (z : P.integers) :
    placeEval hF P z = 0 ↔ P.valuation (z : F) < 1 := by
  rw [placeEval_apply, map_eq_zero_iff _ (AlgEquiv.injective _),
    P.residue_eq_zero_iff_valuation_lt_one]

lemma placeEval_eq_zero_iff_ord_pos (hF : IsFunctionField ℂ F) (P : Place ℂ F)
    {z : P.integers} (hz : (z : F) ≠ 0) :
    placeEval hF P z = 0 ↔ 0 < P.ord (z : F) := by
  rw [placeEval_apply, map_eq_zero_iff _ (AlgEquiv.injective _),
    P.residue_eq_zero_iff_ord_pos hz]

lemma sub_placeEval_mem_filtration_one (hF : IsFunctionField ℂ F) (P : Place ℂ F)
    (z : P.integers) :
    (z : F) - algebraMap ℂ F (placeEval hF P z) ∈ P.filtration 1 := by
  have hz : (z : F) - algebraMap ℂ F (placeEval hF P z) ∈ P.integers :=
    sub_mem z.2 (P.algebraMap_mem_integers _)
  have hev : placeEval hF P ⟨(z : F) - algebraMap ℂ F (placeEval hF P z), hz⟩ = 0 := by
    have hmk : (⟨(z : F) - algebraMap ℂ F (placeEval hF P z), hz⟩ : P.integers) =
        z - algebraMap ℂ P.integers (placeEval hF P z) := Subtype.ext rfl
    rw [hmk, map_sub, placeEval_algebraMap, sub_self]
  rcases eq_or_ne ((z : F) - algebraMap ℂ F (placeEval hF P z)) 0 with h0 | h0
  · rw [h0]; exact zero_mem _
  · rw [P.mem_filtration_iff_le_ord h0]
    have hpos : 0 < P.ord ((z : F) - algebraMap ℂ F (placeEval hF P z)) :=
      (placeEval_eq_zero_iff_ord_pos hF P h0).mp hev
    omega

lemma placeEval_eq_of_sub_mem_filtration_one (hF : IsFunctionField ℂ F) (P : Place ℂ F)
    (z : P.integers) (c : ℂ) (h : (z : F) - algebraMap ℂ F c ∈ P.filtration 1) :
    placeEval hF P z = c := by
  have hsub : (z : F) - algebraMap ℂ F c ∈ P.integers :=
    P.mem_filtration_zero_iff.mp (P.filtration_antitone (by omega) h)
  have hmk : (⟨(z : F) - algebraMap ℂ F c, hsub⟩ : P.integers) =
      z - algebraMap ℂ P.integers c := Subtype.ext rfl
  rcases eq_or_ne ((z : F) - algebraMap ℂ F c) 0 with h0 | h0
  · have hzeq : z = algebraMap ℂ P.integers c := Subtype.ext (sub_eq_zero.mp h0)
    rw [hzeq, placeEval_algebraMap]
  · have hpos : 0 < P.ord ((z : F) - algebraMap ℂ F c) := by
      have := (P.mem_filtration_iff_le_ord h0).mp h
      omega
    have hev0 : placeEval hF P ⟨(z : F) - algebraMap ℂ F c, hsub⟩ = 0 :=
      (placeEval_eq_zero_iff_ord_pos hF P h0).mpr hpos
    rw [hmk, map_sub, placeEval_algebraMap, sub_eq_zero] at hev0
    exact hev0

lemma placeEval_eq_of_restrict_eq (hF : IsFunctionField ℂ F)
    {K : IntermediateField ℂ F} [FiniteDimensional K F]
    {P Q : Place ℂ F} (hPQ : P.restrict ℂ K = Q.restrict ℂ K)
    {z : K} (hzP : (z : F) ∈ P.integers) :
    (z : F) ∈ Q.integers ∧
      placeEval hF P ⟨(z : F), hzP⟩ = placeEval hF Q ⟨(z : F), by
        have h1 : z ∈ (P.restrict ℂ K).integers :=
          (Place.mem_integers_restrict_iff ℂ K P z).mpr hzP
        rw [hPQ] at h1
        exact (Place.mem_integers_restrict_iff ℂ K Q z).mp h1⟩ := by
  have hzQ : (z : F) ∈ Q.integers := by
    have h1 : z ∈ (P.restrict ℂ K).integers :=
      (Place.mem_integers_restrict_iff ℂ K P z).mpr hzP
    rw [hPQ] at h1
    exact (Place.mem_integers_restrict_iff ℂ K Q z).mp h1
  refine ⟨hzQ, ?_⟩
  set c := placeEval hF P ⟨(z : F), hzP⟩
  have hsubP : P.valuation ((z : F) - algebraMap ℂ F c) < 1 := by
    have hmem : (z : F) - algebraMap ℂ F c ∈ P.integers :=
      sub_mem hzP (P.algebraMap_mem_integers c)
    refine (placeEval_eq_zero_iff_valuation_lt_one hF P ⟨_, hmem⟩).mp ?_
    have hmk : (⟨(z : F) - algebraMap ℂ F c, hmem⟩ : P.integers) =
        ⟨(z : F), hzP⟩ - algebraMap ℂ P.integers c := Subtype.ext rfl
    rw [hmk, map_sub, placeEval_algebraMap, sub_self]
  have hsubK : (P.restrict ℂ K).valuation (z - algebraMap ℂ K c) < 1 := by
    rwa [← Valuation.HasExtension.val_map_lt_one_iff (vR := (P.restrict ℂ K).valuation)
      (vA := P.valuation), map_sub]
  rw [hPQ] at hsubK
  have hsubQ : Q.valuation ((z : F) - algebraMap ℂ F c) < 1 := by
    have := (Valuation.HasExtension.val_map_lt_one_iff (vR := (Q.restrict ℂ K).valuation)
      (vA := Q.valuation) (x := z - algebraMap ℂ K c)).mpr hsubK
    simpa [map_sub] using this
  have hmemQ : (z : F) - algebraMap ℂ F c ∈ Q.integers :=
    sub_mem hzQ (Q.algebraMap_mem_integers c)
  have hevQ : placeEval hF Q ⟨(z : F) - algebraMap ℂ F c, hmemQ⟩ = 0 :=
    (placeEval_eq_zero_iff_valuation_lt_one hF Q ⟨_, hmemQ⟩).mpr hsubQ
  have hmkQ : (⟨(z : F) - algebraMap ℂ F c, hmemQ⟩ : Q.integers) =
      ⟨(z : F), hzQ⟩ - algebraMap ℂ Q.integers c := Subtype.ext rfl
  rw [hmkQ, map_sub, placeEval_algebraMap, sub_eq_zero] at hevQ
  exact hevQ.symm

/-- Every complex algebraic function field has infinitely many places. -/
lemma infinite_place (hF : IsFunctionField ℂ F) : (Set.univ : Set (Place ℂ F)).Infinite :=
  (Place.infinite_setOf_degree_eq_one hF).mono (Set.subset_univ _)

end PlaceEval

section HolomorphySeparation

variable {F : Type*} [Field F] [Algebra ℂ F]

lemma adjoin_subset_integers {S : Set F} {P : Place ℂ F} (hS : ∀ s ∈ S, s ∈ P.integers)
    {a : F} (ha : a ∈ Algebra.adjoin ℂ S) : a ∈ P.integers := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy => exact hS y hy
  | algebraMap c => exact P.algebraMap_mem_integers c
  | add _ _ _ _ ihu ihv => exact add_mem ihu ihv
  | mul _ _ _ _ ihu ihv => exact mul_mem ihu ihv

/-- Given a finite nonempty set `T` of places and two distinct places `P ≠ Q` outside `T`,
there is a function in `holomorphyRing Tᶜ` with `P.ord z = 0` and `1 ≤ Q.ord z`. -/
lemma exists_mem_holomorphyRing_ord_eq_zero_and_pos (hF : IsFunctionField ℂ F)
    {T : Set (Place ℂ F)} (hne : T.Nonempty) {P Q : Place ℂ F}
    (hP : P ∈ Tᶜ) (hQ : Q ∈ Tᶜ) (hPQ : P ≠ Q) :
    ∃ z ∈ holomorphyRing Tᶜ, P.ord z = 0 ∧ 1 ≤ Q.ord z := by
  obtain ⟨P₀, hP₀⟩ := hne
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  let m : ℕ := 2 * genus ℂ F + 2
  let D : Divisor ℂ F := m • WeilDivisor.ofPoint P₀ - WeilDivisor.ofPoint Q
  have hP₀deg : P₀.degree = 1 := place_degree_eq_one hF P₀
  have hQdeg : Q.degree = 1 := place_degree_eq_one hF Q
  have hPdeg : P.degree = 1 := place_degree_eq_one hF P
  have hdegD : Divisor.degree D = (m : ℤ) - 1 := by
    simp [D, Divisor.degree_sub, map_nsmul, Divisor.degree_ofPoint, hP₀deg, hQdeg]
  have hdegDP : Divisor.degree (D - WeilDivisor.ofPoint P) = (m : ℤ) - 2 := by
    simp [Divisor.degree_sub, hdegD, Divisor.degree_ofPoint, hPdeg]; omega
  have hdimD := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D) (by rw [hdegD]; omega)
  have hdimDP := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D - WeilDivisor.ofPoint P) (by rw [hdegDP]; omega)
  have hlt : riemannRochSpace (D - WeilDivisor.ofPoint P) < riemannRochSpace D := by
    have _ := finiteDimensional_riemannRochSpace hF D
    refine Submodule.lt_of_le_of_finrank_lt_finrank
      (riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P))) ?_
    rw [← Divisor.dim_def, ← Divisor.dim_def]
    omega
  obtain ⟨z, hzD, hznot⟩ := IsConcreteLE.exists_of_lt hlt
  have hz0 : z ≠ 0 := fun h0 ↦ hznot (h0 ▸ zero_mem _)
  have hPP₀ : P ≠ P₀ := fun h ↦ hP (h ▸ hP₀)
  have hQP₀ : Q ≠ P₀ := fun h ↦ hQ (h ▸ hP₀)
  have hPord : P.ord z = 0 := by
    have h := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hzD hznot
    have hDP : D.coeff P = 0 := by
      simp [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hPP₀,
        WeilDivisor.coeff_ofPoint_of_ne hPQ]
    omega
  have hQord : 1 ≤ Q.ord z := by
    have h := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hzD Q
    have hDQ : D.coeff Q = -1 := by
      simp [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP₀,
        WeilDivisor.coeff_ofPoint_self]
    omega
  refine ⟨z, mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun R hR ↦ ?_, hPord, hQord⟩
  have hRP₀ : R ≠ P₀ := fun h ↦ hR (h ▸ hP₀)
  have h := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hzD R
  have hDR : D.coeff R ≤ 0 := by
    have h1 : (m • WeilDivisor.ofPoint P₀ : Divisor ℂ F).coeff R = 0 := by
      simp [WeilDivisor.coeff_ofPoint_of_ne hRP₀]
    rw [show D.coeff R = (m • WeilDivisor.ofPoint P₀ : Divisor ℂ F).coeff R -
      (WeilDivisor.ofPoint Q : Divisor ℂ F).coeff R from WeilDivisor.coeff_sub _ _ R, h1]
    have hnn : 0 ≤ (WeilDivisor.ofPoint Q : Divisor ℂ F).coeff R :=
      WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg Q) R
    omega
  omega

/-- Given a finite nonempty set `T` of places and `P ∈ Tᶜ`, there is a function in
`holomorphyRing Tᶜ` with `P.ord z = 1`. -/
lemma exists_mem_holomorphyRing_ord_eq_one (hF : IsFunctionField ℂ F)
    {T : Set (Place ℂ F)} (hne : T.Nonempty) {P : Place ℂ F} (hP : P ∈ Tᶜ) :
    ∃ z ∈ holomorphyRing Tᶜ, P.ord z = 1 := by
  obtain ⟨P₀, hP₀⟩ := hne
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  let m : ℕ := 2 * genus ℂ F + 2
  let D : Divisor ℂ F := m • WeilDivisor.ofPoint P₀ - WeilDivisor.ofPoint P
  have hP₀deg : P₀.degree = 1 := place_degree_eq_one hF P₀
  have hPdeg : P.degree = 1 := place_degree_eq_one hF P
  have hdegD : Divisor.degree D = (m : ℤ) - 1 := by
    simp [D, Divisor.degree_sub, map_nsmul, Divisor.degree_ofPoint, hP₀deg, hPdeg]
  have hdegDP : Divisor.degree (D - WeilDivisor.ofPoint P) = (m : ℤ) - 2 := by
    simp [Divisor.degree_sub, hdegD, Divisor.degree_ofPoint, hPdeg]; omega
  have hdimD := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D) (by rw [hdegD]; omega)
  have hdimDP := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := D - WeilDivisor.ofPoint P) (by rw [hdegDP]; omega)
  have hlt : riemannRochSpace (D - WeilDivisor.ofPoint P) < riemannRochSpace D := by
    have _ := finiteDimensional_riemannRochSpace hF D
    refine Submodule.lt_of_le_of_finrank_lt_finrank
      (riemannRochSpace_mono (sub_le_self D (WeilDivisor.ofPoint_nonneg P))) ?_
    rw [← Divisor.dim_def, ← Divisor.dim_def]
    omega
  obtain ⟨z, hzD, hznot⟩ := IsConcreteLE.exists_of_lt hlt
  have hz0 : z ≠ 0 := fun h0 ↦ hznot (h0 ▸ zero_mem _)
  have hPP₀ : P ≠ P₀ := fun h ↦ hP (h ▸ hP₀)
  have hPord : P.ord z = 1 := by
    have h := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hzD hznot
    have hDP : D.coeff P = -1 := by
      simp [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hPP₀,
        WeilDivisor.coeff_ofPoint_self]
    omega
  refine ⟨z, mem_holomorphyRing_iff_forall_ord_nonneg.mpr fun R hR ↦ ?_, hPord⟩
  have hRP₀ : R ≠ P₀ := fun h ↦ hR (h ▸ hP₀)
  have h := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hzD R
  have hDR : D.coeff R ≤ 0 := by
    have h1 : (m • WeilDivisor.ofPoint P₀ : Divisor ℂ F).coeff R = 0 := by
      simp [WeilDivisor.coeff_ofPoint_of_ne hRP₀]
    rw [show D.coeff R = (m • WeilDivisor.ofPoint P₀ : Divisor ℂ F).coeff R -
      (WeilDivisor.ofPoint P : Divisor ℂ F).coeff R from WeilDivisor.coeff_sub _ _ R, h1]
    have hnn : 0 ≤ (WeilDivisor.ofPoint P : Divisor ℂ F).coeff R :=
      WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg P) R
    omega
  omega

/-- Every element of the subfield `ℂ(S)` is a quotient of two elements of `ℂ[S]`. -/
lemma exists_div_mem_adjoin_of_mem_intermediateField_adjoin {S : Set F} {z : F}
    (hz : z ∈ IntermediateField.adjoin ℂ S) :
    ∃ p ∈ Algebra.adjoin ℂ S, ∃ q ∈ Algebra.adjoin ℂ S, q ≠ 0 ∧ z = p / q := by
  let A := Algebra.adjoin ℂ S
  let K : IntermediateField ℂ F :=
    { carrier := {w : F | ∃ p ∈ A, ∃ q ∈ A, q ≠ 0 ∧ w = p / q}
      mul_mem' := by
        rintro _ _ ⟨p₁, hp₁, q₁, hq₁, hq₁0, rfl⟩
          ⟨p₂, hp₂, q₂, hq₂, hq₂0, rfl⟩
        exact ⟨p₁ * p₂, mul_mem hp₁ hp₂, q₁ * q₂, mul_mem hq₁ hq₂,
          mul_ne_zero hq₁0 hq₂0, by ring⟩
      one_mem' := ⟨1, one_mem A, 1, one_mem A, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, q₁, hq₁, hq₁0, rfl⟩
          ⟨p₂, hp₂, q₂, hq₂, hq₂0, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, add_mem (mul_mem hp₁ hq₂) (mul_mem hp₂ hq₁),
          q₁ * q₂, mul_mem hq₁ hq₂, mul_ne_zero hq₁0 hq₂0, ?_⟩
        field_simp
      zero_mem' := ⟨0, zero_mem A, 1, one_mem A, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, hp, q, hq, hq0, rfl⟩
        rcases eq_or_ne p 0 with rfl | hp0
        · exact ⟨0, zero_mem A, 1, one_mem A, one_ne_zero, by simp⟩
        · exact ⟨q, hq, p, hp, hp0, by field_simp⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ F c, A.algebraMap_mem c, 1, one_mem A,
        one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin ℂ S ≤ K :=
    IntermediateField.adjoin_le_iff.mpr fun s hs ↦
      ⟨s, Algebra.subset_adjoin hs, 1, one_mem A, one_ne_zero, by simp⟩
  exact hle hz

/-- **Conductor existence**: if `x : Fin n → F` (`n ≥ 1`, `x 0` transcendental) generates
`F / ℂ` as a field, then the affine coordinate ring `A = ℂ[x_0, ..., x_{n-1}]` has a nonzero
conductor element `c ∈ A` multiplying the integral closure
`holomorphyRing {P | ∀ i, x i ∈ P.integers}` into `A`. -/
lemma exists_conductor_of_adjoin_eq_top (hF : IsFunctionField ℂ F)
    {n : ℕ} (hn : 0 < n) (x : Fin n → F) (hx0 : Transcendental ℂ (x ⟨0, hn⟩))
    (hgen : IntermediateField.adjoin ℂ (Set.range x) = ⊤) :
    ∃ c ∈ Algebra.adjoin ℂ (Set.range x), c ≠ 0 ∧
      ∀ z ∈ holomorphyRing {P : Place ℂ F | ∀ i, x i ∈ P.integers},
        c * z ∈ Algebra.adjoin ℂ (Set.range x) := by
  classical
  let A : Subalgebra ℂ F := Algebra.adjoin ℂ (Set.range x)
  let S₀ : Set (Place ℂ F) := {P : Place ℂ F | ∀ i, x i ∈ P.integers}
  let T : Set (Place ℂ F) := S₀ᶜ
  have hT_eq : T = ⋃ i : Fin n, {P : Place ℂ F | x i ∉ P.integers} := by
    ext P; simp [T, S₀]
  have hT_fin : T.Finite := by
    rw [hT_eq]
    refine Set.finite_iUnion fun i ↦ (Place.finite_setOf_ord_ne_zero hF (x i)).subset ?_
    intro P hP h0
    exact hP (P.mem_integers_iff_ord_nonneg.mpr h0.ge)
  have _ : T.Nonempty := by
    obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hx0
    refine ⟨P, fun hmem ↦ ?_⟩
    have := P.mem_integers_iff_ord_nonneg.mp (hmem ⟨0, hn⟩)
    omega
  have hS₀_compl : S₀ = Tᶜ := (compl_compl S₀).symm
  let B : Subalgebra ℂ F := holomorphyRing S₀
  have hB_ft : Algebra.FiniteType ℂ B := by
    change Algebra.FiniteType ℂ (holomorphyRing S₀)
    rw [hS₀_compl]
    exact finiteType_holomorphyRing_compl hF hT_fin
  have hAB : A ≤ B := Algebra.adjoin_le fun _ ⟨i, hi⟩ ↦
    hi ▸ mem_holomorphyRing_iff.mpr fun _ hP ↦ hP i
  have hS₀_A : {P : Place ℂ F | (A : Set F) ⊆ P.integers} = S₀ := by
    ext P
    constructor
    · intro h i
      exact h (Algebra.subset_adjoin ⟨i, rfl⟩)
    · intro h a ha
      exact adjoin_subset_integers (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have hB_ic : (integralClosure A F).restrictScalars ℂ = B := by
    rw [restrictScalars_integralClosure_eq_holomorphyRing hF A, hS₀_A]
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  have _ : Algebra.IsIntegral A B := by
    refine ⟨fun b ↦ ?_⟩
    have hbF : IsIntegral A (b : F) := by
      have : (b : F) ∈ (integralClosure A F).restrictScalars ℂ := by rw [hB_ic]; exact b.2
      exact this
    let val : B →ₐ[A] F := { B.val.toRingHom with commutes' := fun _ ↦ rfl }
    exact (isIntegral_algHom_iff val Subtype.val_injective).mp hbF
  have hfin : Module.Finite A B :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  have hfrac : ∀ b : B, ∃ p ∈ A, ∃ q ∈ A, q ≠ 0 ∧ (b : F) = p / q := fun b ↦
    exists_div_mem_adjoin_of_mem_intermediateField_adjoin (hgen ▸ IntermediateField.mem_top)
  choose p hp q hq hq0 hdiv using hfrac
  let c : F := ∏ b ∈ s, q b
  have hcA : c ∈ A := prod_mem fun b _ ↦ hq b
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hq0 b
  refine ⟨c, hcA, hc0, fun z hz ↦ ?_⟩
  have hmem : (⟨z, hz⟩ : B) ∈ Submodule.span A (s : Set B) := by
    rw [hs]; exact Submodule.mem_top
  have hmul_span : ∀ b ∈ Submodule.span A (s : Set B), c * (b : F) ∈ A := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      have hfac : c * (b : F) = (∏ b' ∈ s.erase b, q b') * p b := by
        rw [hdiv b]
        have hprod : c = q b * ∏ b' ∈ s.erase b, q b' := (Finset.mul_prod_erase s q hb).symm
        rw [hprod]
        field_simp [hq0 b]
      rw [hfac]
      exact mul_mem (prod_mem fun b' _ ↦ hq b') (hp b)
    | zero => simp [zero_mem]
    | add u v _ _ hu hv =>
      change c * ((u : F) + (v : F)) ∈ A
      rw [mul_add]
      exact add_mem hu hv
    | smul a u _ hu =>
      change c * ((a : F) * (u : F)) ∈ A
      rw [mul_left_comm]
      exact mul_mem a.2 hu
  exact hmul_span ⟨z, hz⟩ hmem

end HolomorphySeparation

section LinearSystemBPF

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- A divisor `D` is base-point-free if subtracting any place strictly lowers its Riemann–Roch
space. -/
@[expose] def IsDivisorBPF (D : Divisor ℂ F) : Prop :=
  ∀ P : Place ℂ F, riemannRochSpace (D - WeilDivisor.ofPoint P) < riemannRochSpace D

/-- The subfield of `F / ℂ` generated by all ratios `f / g` of sections of `L(D)` (`g ≠ 0`). -/
@[expose] def systemField (D : Divisor ℂ F) : IntermediateField ℂ F :=
  IntermediateField.adjoin ℂ
    {w : F | ∃ f ∈ riemannRochSpace D, ∃ g ∈ riemannRochSpace D, g ≠ 0 ∧ w = f / g}

@[simp] lemma systemField_add_principal (hF : IsFunctionField ℂ F) (D : Divisor ℂ F) (u : Fˣ) :
    systemField (D + Divisor.principal hF u) = systemField D := by
  have hset :
      {w : F | ∃ f ∈ riemannRochSpace (D + Divisor.principal hF u),
        ∃ g ∈ riemannRochSpace (D + Divisor.principal hF u), g ≠ 0 ∧ w = f / g} =
      {w : F | ∃ f ∈ riemannRochSpace D,
        ∃ g ∈ riemannRochSpace D, g ≠ 0 ∧ w = f / g} := by
    ext w
    constructor
    · rintro ⟨f, hf, g, hg, hg0, rfl⟩
      have hfu : (u : F) * f ∈ riemannRochSpace D := by
        have h := mul_mem_riemannRochSpace_sub_principal hF u hf
        rwa [add_sub_cancel_right] at h
      have hgu : (u : F) * g ∈ riemannRochSpace D := by
        have h := mul_mem_riemannRochSpace_sub_principal hF u hg
        rwa [add_sub_cancel_right] at h
      refine ⟨(u : F) * f, hfu, (u : F) * g, hgu, mul_ne_zero u.ne_zero hg0, ?_⟩
      field_simp [u.ne_zero]
    · rintro ⟨f, hf, g, hg, hg0, rfl⟩
      have hfu : (u⁻¹ : Fˣ) * f ∈ riemannRochSpace (D + Divisor.principal hF u) := by
        have h := mul_mem_riemannRochSpace_sub_principal hF u⁻¹ hf
        rwa [Divisor.principal_inv, sub_neg_eq_add] at h
      have hgu : (u⁻¹ : Fˣ) * g ∈ riemannRochSpace (D + Divisor.principal hF u) := by
        have h := mul_mem_riemannRochSpace_sub_principal hF u⁻¹ hg
        rwa [Divisor.principal_inv, sub_neg_eq_add] at h
      refine ⟨(u⁻¹ : Fˣ) * f, hfu, (u⁻¹ : Fˣ) * g, hgu,
        mul_ne_zero u⁻¹.ne_zero hg0, ?_⟩
      field_simp [u⁻¹.ne_zero]
  simp only [systemField, hset]

@[simp] lemma isDivisorBPF_add_principal (hF : IsFunctionField ℂ F) (D : Divisor ℂ F) (u : Fˣ) :
    IsDivisorBPF (D + Divisor.principal hF u) ↔ IsDivisorBPF D := by
  have heq : ∀ E : Divisor ℂ F,
      Divisor.dim (E + Divisor.principal hF u) = Divisor.dim E := fun E ↦ by
    have h := Divisor.dim_sub_principal hF u⁻¹ E
    rwa [Divisor.principal_inv, sub_neg_eq_add] at h
  have hiff : ∀ E : Divisor ℂ F, ∀ P : Place ℂ F,
      riemannRochSpace (E - WeilDivisor.ofPoint P) < riemannRochSpace E ↔
        Divisor.dim (E - WeilDivisor.ofPoint P) < Divisor.dim E := fun E P ↦ by
    have _ := finiteDimensional_riemannRochSpace hF E
    have hle := riemannRochSpace_mono (sub_le_self E (WeilDivisor.ofPoint_nonneg P))
    constructor
    · intro hlt
      rw [Divisor.dim_def, Divisor.dim_def]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    · intro hlt
      rw [Divisor.dim_def, Divisor.dim_def] at hlt
      exact Submodule.lt_of_le_of_finrank_lt_finrank hle hlt
  constructor <;> intro h P
  · rw [hiff]
    have h1 := (hiff _ P).mp (h P)
    rwa [show D + Divisor.principal hF u - WeilDivisor.ofPoint P =
      (D - WeilDivisor.ofPoint P) + Divisor.principal hF u by abel, heq, heq] at h1
  · rw [hiff, show D + Divisor.principal hF u - WeilDivisor.ofPoint P =
      (D - WeilDivisor.ofPoint P) + Divisor.principal hF u by abel, heq, heq]
    exact (hiff D P).mp (h P)

lemma dim_sub_ofPoint_eq_of_isDivisorBPF (hF : IsFunctionField ℂ F) {D : Divisor ℂ F}
    (hbpf : IsDivisorBPF D) (P : Place ℂ F) :
    Divisor.dim (D - WeilDivisor.ofPoint P) + 1 = Divisor.dim D := by
  have _ := finiteDimensional_riemannRochSpace hF D
  have hlt : Divisor.dim (D - WeilDivisor.ofPoint P) < Divisor.dim D := by
    rw [Divisor.dim_def, Divisor.dim_def]
    exact Submodule.finrank_lt_finrank_of_lt (hbpf P)
  have hle := Divisor.dim_le_dim_add_degree_sub hF (sub_le_self D (WeilDivisor.ofPoint_nonneg P))
  rw [Divisor.degree_sub, Divisor.degree_ofPoint, place_degree_eq_one hF P] at hle
  omega

lemma systemField_eq_adjoin_of_span {D : Divisor ℂ F} {ι : Type*} {b : ι → F}
    (hb : ∀ i, b i ∈ riemannRochSpace D)
    (hspan : Submodule.span ℂ (Set.range b) = riemannRochSpace D)
    {s₀ : F} (hs₀ : s₀ ∈ riemannRochSpace D) (hs₀0 : s₀ ≠ 0) :
    systemField D = IntermediateField.adjoin ℂ (Set.range fun i ↦ b i / s₀) := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨f, hf, g, hg, hg0, rfl⟩
    have hmem : ∀ u ∈ riemannRochSpace D,
        u / s₀ ∈ IntermediateField.adjoin ℂ (Set.range fun i ↦ b i / s₀) := by
      intro u hu
      rw [← hspan] at hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩
      | zero => rw [zero_div]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_div]; exact add_mem hy hz
      | smul c y _ hy =>
        rw [Algebra.smul_def, mul_div_assoc]
        exact mul_mem (IntermediateField.algebraMap_mem _ c) hy
    have heq : f / g = (f / s₀) / (g / s₀) := by field_simp [hs₀0, hg0]
    rw [heq]
    exact div_mem (hmem f hf) (hmem g hg)
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℂ _ ⟨b i, hb i, s₀, hs₀, hs₀0, rfl⟩

/-- If `D` has `IsDivisorBPF D`, `dim D ≥ 3`, and `systemField D = ⊤`, then at all but finitely
many places `P`, `D - P` is still base-point-free. -/
lemma cofinite_isDivisorBPF_sub_ofPoint (hF : IsFunctionField ℂ F) {D : Divisor ℂ F}
    (hbpf : IsDivisorBPF D) (hdim : 3 ≤ Divisor.dim D) (hbir : systemField D = ⊤) :
    {P : Place ℂ F | ¬ IsDivisorBPF (D - WeilDivisor.ofPoint P)}.Finite := by
  classical
  have _ := finiteDimensional_riemannRochSpace hF D
  -- Translate `D` to an effective divisor `D'` with `1 ∈ L(D')`.
  obtain ⟨s₀, hs₀, hs₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  let u₀ : Fˣ := Units.mk0 s₀ hs₀0
  let D' : Divisor ℂ F := D + Divisor.principal hF u₀
  have hD'_eff : 0 ≤ D' := by
    have := (mem_riemannRochSpace_units_iff hF (z := u₀)).mp hs₀
    simpa [D', add_comm] using this
  have hD'_bpf : IsDivisorBPF D' := (isDivisorBPF_add_principal hF D u₀).mpr hbpf
  have hD'_bir : systemField D' = ⊤ := by rwa [systemField_add_principal]
  have hD'_dim : Divisor.dim D' = Divisor.dim D := by
    have h := Divisor.dim_sub_principal hF u₀⁻¹ D
    rwa [Divisor.principal_inv, sub_neg_eq_add] at h
  have h1_mem : (1 : F) ∈ riemannRochSpace D' := one_mem_riemannRochSpace_iff.mpr hD'_eff
  have _ := finiteDimensional_riemannRochSpace hF D'
  let r := Divisor.dim D'
  let b : Module.Basis (Fin r) ℂ (riemannRochSpace D') :=
    Module.finBasisOfFinrankEq ℂ _ (Divisor.dim_def (D := D')).symm
  let x : Fin r → F := fun i ↦ (b i : F)
  have hr_pos : 0 < r := by omega
  have hspan_x : Submodule.span ℂ (Set.range x) = riemannRochSpace D' := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2)
    · intro f hf
      have h := b.sum_repr ⟨f, hf⟩
      have hval : f = ∑ i, b.repr ⟨f, hf⟩ i • x i :=
        calc f = (⟨f, hf⟩ : riemannRochSpace D').1 := rfl
          _ = (∑ i, b.repr ⟨f, hf⟩ i • b i : riemannRochSpace D').1 := congrArg Subtype.val h.symm
          _ = ∑ i, b.repr ⟨f, hf⟩ i • x i := by
            simp only [Submodule.coe_sum, SetLike.val_smul, x]
      rw [hval]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hgen_x : IntermediateField.adjoin ℂ (Set.range x) = ⊤ := by
    have h1 := systemField_eq_adjoin_of_span (D := D') (b := x) (fun i ↦ (b i).2) hspan_x
      h1_mem one_ne_zero
    simpa [div_one, hD'_bir] using h1.symm
  -- Find an index `i₀` with `x i₀` transcendental (exists since `ℂ(range x) = ⊤`).
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, Transcendental ℂ (x i₀) := by
    by_contra hall
    push Not at hall
    have halg : Algebra.IsAlgebraic ℂ (IntermediateField.adjoin ℂ (Set.range x)) :=
      IntermediateField.isAlgebraic_adjoin (by
        rintro _ ⟨i, rfl⟩
        exact (not_not.mp (hall i)).isIntegral)
    obtain ⟨t, ht⟩ := hF.exists_transcendental
    have hmem : t ∈ IntermediateField.adjoin ℂ (Set.range x) :=
      hgen_x ▸ IntermediateField.mem_top
    exact ht (IntermediateField.isAlgebraic_iff.mp (halg.isAlgebraic ⟨t, hmem⟩))
  -- Swap `0` and `i₀` so `x' 0` is transcendental.
  let e : Equiv.Perm (Fin r) := Equiv.swap ⟨0, hr_pos⟩ i₀
  let x' : Fin r → F := fun i ↦ x (e i)
  have hrange_x' : Set.range x' = Set.range x := e.surjective.range_comp x
  have hx'0 : Transcendental ℂ (x' ⟨0, hr_pos⟩) := by simpa [x', e] using hi₀
  obtain ⟨c, hcA, hc0, hcond⟩ := exists_conductor_of_adjoin_eq_top hF hr_pos x' hx'0
    (by rwa [hrange_x'])
  let A : Subalgebra ℂ F := Algebra.adjoin ℂ (Set.range x')
  let S₀ : Set (Place ℂ F) := {P : Place ℂ F | ∀ i, x' i ∈ P.integers}
  have hT_ne : S₀ᶜ.Nonempty := by
    obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hx'0
    refine ⟨P, fun hmem ↦ ?_⟩
    have := P.mem_integers_iff_ord_nonneg.mp (hmem ⟨0, hr_pos⟩)
    omega
  -- Bad set: `supp(D') ∪ {P | P.ord c ≠ 0}`.
  let Bad : Set (Place ℂ F) :=
    (D'.support : Set (Place ℂ F)) ∪ {P : Place ℂ F | P.ord c ≠ 0}
  have hBad_fin : Bad.Finite :=
    D'.support.finite_toSet.union (Place.finite_setOf_ord_ne_zero hF c)
  refine hBad_fin.subset fun P hnotBPF ↦ ?_
  by_contra hPnotBad
  have hP_supp : P ∉ D'.support := fun h ↦ hPnotBad (Or.inl h)
  have hDP0 : D'.coeff P = 0 := by
    by_contra h; exact hP_supp (WeilDivisor.mem_support_iff.mpr h)
  have hPc0 : P.ord c = 0 := by
    by_contra h; exact hPnotBad (Or.inr h)
  have hP_S₀ : P ∈ S₀ := fun i ↦ by
    rcases eq_or_ne (x' i) 0 with h0 | h0
    · rw [h0]; exact zero_mem _
    · have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (b (e i)).2 P
      rw [hDP0, neg_zero] at h
      exact P.mem_integers_iff_ord_nonneg.mpr h
  -- Rewrite `hnotBPF` using `D'` instead of `D`.
  have hnotBPF' : ¬ IsDivisorBPF (D' - WeilDivisor.ofPoint P) := by
    intro h
    apply hnotBPF
    have : D' - WeilDivisor.ofPoint P =
        (D - WeilDivisor.ofPoint P) + Divisor.principal hF u₀ := by
      dsimp only [D']; abel
    rw [this, isDivisorBPF_add_principal] at h
    exact h
  unfold IsDivisorBPF at hnotBPF'
  push Not at hnotBPF'
  obtain ⟨Q, hQ⟩ := hnotBPF'
  have hle_Q : riemannRochSpace (D' - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) ≤
      riemannRochSpace (D' - WeilDivisor.ofPoint P) :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg Q))
  have heq_Q : riemannRochSpace (D' - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) =
      riemannRochSpace (D' - WeilDivisor.ofPoint P) :=
    (lt_or_eq_of_le hle_Q).resolve_left hQ
  -- For every `i`, `x' i - x' i (P) ∈ L(D' - P) = L(D' - P - Q)`.
  have hxi_mem : ∀ i : Fin r,
      x' i - algebraMap ℂ F (placeEval hF P ⟨x' i, hP_S₀ i⟩) ∈
        riemannRochSpace (D' - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) := by
    intro i
    rw [heq_Q]
    set a := placeEval hF P ⟨x' i, hP_S₀ i⟩
    have hf_mem : x' i - algebraMap ℂ F a ∈ riemannRochSpace D' :=
      sub_mem (b (e i)).2 (by
        have := Submodule.smul_mem (riemannRochSpace D') a h1_mem
        simpa [Algebra.smul_def] using this)
    rcases eq_or_ne (x' i - algebraMap ℂ F a) 0 with h0 | h0
    · rw [h0]; exact zero_mem _
    · rw [mem_riemannRochSpace_iff_neg_le_ord h0]
      intro R
      by_cases hRP : R = P
      · subst R
        rw [WeilDivisor.coeff_sub, hDP0, WeilDivisor.coeff_ofPoint_self]
        have h1 := (P.mem_filtration_iff_le_ord h0).mp
          (sub_placeEval_mem_filtration_one hF P ⟨x' i, hP_S₀ i⟩)
        omega
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hRP, sub_zero]
        exact (mem_riemannRochSpace_iff_neg_le_ord h0).mp hf_mem R
  -- Split on `Q = P` vs `Q ≠ P`.
  by_cases hQP : Q = P
  · subst Q
    -- Every `x' i - a_i` vanishes to order `≥ 2` at `P`, hence every `a - a(P)` (`a ∈ A`) does.
    have hxi_ord2 : ∀ i : Fin r,
        x' i - algebraMap ℂ F (placeEval hF P ⟨x' i, hP_S₀ i⟩) ∈ P.filtration 2 := by
      intro i
      rcases eq_or_ne (x' i - algebraMap ℂ F (placeEval hF P ⟨x' i, hP_S₀ i⟩)) 0
        with h0 | h0
      · rw [h0]; exact zero_mem _
      · rw [P.mem_filtration_iff_le_ord h0]
        have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (hxi_mem i) P
        simp only [WeilDivisor.coeff_sub, hDP0, WeilDivisor.coeff_ofPoint_self] at h
        omega
    have hA_int : ∀ y ∈ A, y ∈ P.integers := fun y hy ↦
      adjoin_subset_integers (by rintro _ ⟨i, rfl⟩; exact hP_S₀ i) hy
    have hA_ord2 : ∀ a : F, (ha : a ∈ A) →
        a - algebraMap ℂ F (placeEval hF P ⟨a, hA_int a ha⟩) ∈ P.filtration 2 := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hxi_ord2 i
      | algebraMap α =>
        have : placeEval hF P ⟨algebraMap ℂ F α, hA_int _ (A.algebraMap_mem α)⟩ = α :=
          placeEval_algebraMap hF P α
        rw [this, sub_self]; exact zero_mem _
      | add u v hu hv ihu ihv =>
        set α := placeEval hF P ⟨u, hA_int u hu⟩
        set β := placeEval hF P ⟨v, hA_int v hv⟩
        have hev : placeEval hF P ⟨u + v, hA_int _ (add_mem hu hv)⟩ = α + β :=
          map_add (placeEval hF P) ⟨u, hA_int u hu⟩ ⟨v, hA_int v hv⟩
        rw [hev, map_add, show u + v - (algebraMap ℂ F α + algebraMap ℂ F β) =
          (u - algebraMap ℂ F α) + (v - algebraMap ℂ F β) by ring]
        exact add_mem ihu ihv
      | mul u v hu hv ihu ihv =>
        set α := placeEval hF P ⟨u, hA_int u hu⟩
        set β := placeEval hF P ⟨v, hA_int v hv⟩
        have hev : placeEval hF P ⟨u * v, hA_int _ (mul_mem hu hv)⟩ = α * β :=
          map_mul (placeEval hF P) ⟨u, hA_int u hu⟩ ⟨v, hA_int v hv⟩
        rw [hev, map_mul, show u * v - algebraMap ℂ F α * algebraMap ℂ F β =
          (u - algebraMap ℂ F α) * v + algebraMap ℂ F α * (v - algebraMap ℂ F β) by ring]
        refine add_mem ?_ ?_
        · have hv0 : v ∈ P.filtration 0 := P.mem_filtration_zero_iff.mpr (hA_int v hv)
          simpa using P.mul_mem_filtration ihu hv0
        · have hα0 : algebraMap ℂ F α ∈ P.filtration 0 :=
            P.mem_filtration_zero_iff.mpr (P.algebraMap_mem_integers α)
          simpa using P.mul_mem_filtration hα0 ihv
    -- Pick `z ∈ holomorphyRing S₀` with `P.ord z = 1`; then `P.ord (c * z) = 1`.
    obtain ⟨z, hzB, hPz⟩ :=
      exists_mem_holomorphyRing_ord_eq_one hF hT_ne (by simpa using hP_S₀)
    have hzB' : z ∈ holomorphyRing S₀ := by simpa only [compl_compl] using hzB
    have hczA : c * z ∈ A := hcond z hzB'
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hPz; omega
    have hcz_ord : P.ord (c * z) = 1 := by rw [P.ord_mul hc0 hz0, hPc0, hPz, zero_add]
    have hcz_int : c * z ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hcz_ev : placeEval hF P ⟨c * z, hcz_int⟩ = 0 :=
      (placeEval_eq_zero_iff_ord_pos hF P (z := ⟨c * z, hcz_int⟩) (mul_ne_zero hc0 hz0)).mpr
        (by dsimp only; omega)
    have h2 := hA_ord2 (c * z) hczA
    rw [hcz_ev, map_zero, sub_zero, P.mem_filtration_iff_le_ord (mul_ne_zero hc0 hz0)] at h2
    omega
  · -- Case `Q ≠ P`: first show `D'.coeff Q = 0` (else `Q` would be a base point of `D'`).
    have hDQ0 : D'.coeff Q = 0 := by
      have hnn : 0 ≤ D'.coeff Q := WeilDivisor.coeff_le_coeff hD'_eff Q
      by_contra hne0
      have hpos : 0 < D'.coeff Q := lt_of_le_of_ne hnn (Ne.symm hne0)
      have hsub_le : riemannRochSpace D' ≤ riemannRochSpace (D' - WeilDivisor.ofPoint Q) := by
        rw [← hspan_x, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hi_eq : x i = x' (e.symm i) := by simp [x']
        rw [hi_eq]
        set j := e.symm i
        set a := placeEval hF P ⟨x' j, hP_S₀ j⟩
        have h1_in : algebraMap ℂ F a ∈ riemannRochSpace (D' - WeilDivisor.ofPoint Q) := by
          rcases eq_or_ne (algebraMap ℂ F a) 0 with h0 | h0
          · rw [h0]; exact zero_mem _
          · rw [mem_riemannRochSpace_iff_neg_le_ord h0]
            intro R
            rw [R.ord_algebraMap a]
            by_cases hRQ : R = Q
            · rcases hRQ with rfl
              rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]; omega
            · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hRQ, sub_zero]
              have hRnn := WeilDivisor.coeff_le_coeff hD'_eff R
              rw [WeilDivisor.coeff_zero] at hRnn
              omega
        have hdiff_in : x' j - algebraMap ℂ F a ∈
            riemannRochSpace (D' - WeilDivisor.ofPoint Q) :=
          riemannRochSpace_mono (by
            rw [sub_right_comm]
            exact sub_le_self _ (WeilDivisor.ofPoint_nonneg P)) (hxi_mem j)
        have hadd := add_mem hdiff_in h1_in
        simpa using hadd
      exact (hD'_bpf Q).not_ge hsub_le
    -- Since `D'.coeff Q = 0`, `x' i ∈ Q.integers` and `eval_Q (x' i) = eval_P (x' i)`.
    have hQ_S₀ : Q ∈ S₀ := fun i ↦ by
      rcases eq_or_ne (x' i) 0 with h0 | h0
      · rw [h0]; exact zero_mem _
      · have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (b (e i)).2 Q
        rw [hDQ0, neg_zero] at h
        exact Q.mem_integers_iff_ord_nonneg.mpr h
    have hev_xi : ∀ i : Fin r,
        placeEval hF Q ⟨x' i, hQ_S₀ i⟩ = placeEval hF P ⟨x' i, hP_S₀ i⟩ := fun i ↦ by
      set a := placeEval hF P ⟨x' i, hP_S₀ i⟩
      refine placeEval_eq_of_sub_mem_filtration_one hF Q ⟨x' i, hQ_S₀ i⟩ a ?_
      rcases eq_or_ne (x' i - algebraMap ℂ F a) 0 with h0 | h0
      · rw [h0]; exact zero_mem _
      · rw [Q.mem_filtration_iff_le_ord h0]
        have h := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (hxi_mem i) Q
        simp only [WeilDivisor.coeff_sub, hDQ0, WeilDivisor.coeff_ofPoint_of_ne hQP,
          WeilDivisor.coeff_ofPoint_self] at h
        omega
    have hA_intP : ∀ a ∈ A, a ∈ P.integers := fun a ha ↦
      adjoin_subset_integers (by rintro _ ⟨i, rfl⟩; exact hP_S₀ i) ha
    have hA_intQ : ∀ a ∈ A, a ∈ Q.integers := fun a ha ↦
      adjoin_subset_integers (by rintro _ ⟨i, rfl⟩; exact hQ_S₀ i) ha
    have hev_A : ∀ a (ha : a ∈ A),
        placeEval hF Q ⟨a, hA_intQ a ha⟩ = placeEval hF P ⟨a, hA_intP a ha⟩ := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy; exact hev_xi i
      | algebraMap α =>
        exact (placeEval_algebraMap hF Q α).trans (placeEval_algebraMap hF P α).symm
      | add u v hu hv ihu ihv =>
        have hQadd := map_add (placeEval hF Q) ⟨u, hA_intQ u hu⟩ ⟨v, hA_intQ v hv⟩
        have hPadd := map_add (placeEval hF P) ⟨u, hA_intP u hu⟩ ⟨v, hA_intP v hv⟩
        exact hQadd.trans (by rw [ihu, ihv]; exact hPadd.symm)
      | mul u v hu hv ihu ihv =>
        have hQmul := map_mul (placeEval hF Q) ⟨u, hA_intQ u hu⟩ ⟨v, hA_intQ v hv⟩
        have hPmul := map_mul (placeEval hF P) ⟨u, hA_intP u hu⟩ ⟨v, hA_intP v hv⟩
        exact hQmul.trans (by rw [ihu, ihv]; exact hPmul.symm)
    -- Separate `P` and `Q` by `z ∈ holomorphyRing S₀` with `P.ord z = 0` and `1 ≤ Q.ord z`.
    obtain ⟨z, hzB, hPz0, hQz1⟩ := exists_mem_holomorphyRing_ord_eq_zero_and_pos hF hT_ne
      (by simpa using hP_S₀) (by simpa using hQ_S₀) (Ne.symm hQP)
    have hzB' : z ∈ holomorphyRing S₀ := by simpa only [compl_compl] using hzB
    have hczA : c * z ∈ A := hcond z hzB'
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hQz1; omega
    have hcz_P0 : P.ord (c * z) = 0 := by rw [P.ord_mul hc0 hz0, hPc0, hPz0, zero_add]
    have hcz_Qpos : 0 < Q.ord (c * z) := by
      have hQc_nn : 0 ≤ Q.ord c := Q.mem_integers_iff_ord_nonneg.mp (hA_intQ c hcA)
      rw [Q.ord_mul hc0 hz0]; omega
    have hev_eq := hev_A (c * z) hczA
    have hQ0 : placeEval hF Q ⟨c * z, hA_intQ _ hczA⟩ = 0 :=
      (placeEval_eq_zero_iff_ord_pos hF Q (z := ⟨c * z, hA_intQ _ hczA⟩)
        (mul_ne_zero hc0 hz0)).mpr hcz_Qpos
    have hPne0 : placeEval hF P ⟨c * z, hA_intP _ hczA⟩ ≠ 0 := by
      intro h0
      have hpos := (placeEval_eq_zero_iff_ord_pos hF P (z := ⟨c * z, hA_intP _ hczA⟩)
        (mul_ne_zero hc0 hz0)).mp h0
      dsimp only at hpos
      omega
    exact hPne0 (hev_eq.symm.trans hQ0)

end LinearSystemBPF

end

end AlgebraicGeometry.K3Projective
