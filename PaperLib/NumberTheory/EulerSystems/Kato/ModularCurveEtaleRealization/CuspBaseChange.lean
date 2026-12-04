module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspFormalAlgebra
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.JLineEtaleness

import Mathlib.RingTheory.Trace.Basic

/-!
# Cyclotomic Base Change of the Function Field and Ring at Infinity of `Y₁(L)`

For every integer level `L ≥ 4`, this module establishes the cyclotomic base-change isomorphisms
connecting `R := Localization.Away (L : ℤ)` and `D := CycloBase L` (fraction field
`K₀ := CycloField L`):

* `y1FunctionFieldCycloMap : Y1FunctionField ℚ L →+* Y1FunctionField (CycloField L) L`,
* `y1FunctionFieldBaseChangeEquiv`:
  `CycloField L ⊗[ℚ] Y1FunctionField ℚ L ≃ₐ[CycloField L] Y1FunctionField (CycloField L) L`,
* `y1InfRingBaseChangeCycloEquiv`:
  `CycloBase L ⊗[R] Y1InfRing L h4 ≃ₐ[CycloBase L] Y1InfRingCyclo L h4` via the trace-dual basis
  `exists_traceDual_basis_cycloBase` and integrality of traces, deducing finiteness
  (`moduleFinite_y1InfRingCyclo`) and flatness (`moduleFlat_y1InfRingCyclo`).

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open Polynomial PowerSeries TensorProduct TauCeti
open scoped LaurentSeries

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. Algebraic Helpers for Polynomial Extensions and Integral Denominators -/

section Helpers

private theorem moduleFinite_polynomial_of_finite {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] :
    let _ : Algebra A[X] B[X] := Polynomial.algebra A B
    Module.Finite A[X] B[X] := by
  classical
  let _ : Algebra A[X] B[X] := Polynomial.algebra A B
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  refine Module.finite_def.mpr ⟨s.image Polynomial.C, ?_⟩
  rw [eq_top_iff]
  rintro p -
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | monomial n b =>
    have hb : b ∈ Submodule.span A (s : Set B) := hs.symm ▸ Submodule.mem_top
    have hC : Polynomial.C b ∈ Submodule.span A[X] (↑(s.image Polynomial.C) : Set B[X]) := by
      refine Submodule.span_induction
        (fun x hx ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
        (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun a x _ hx ↦ ?_) hb
      have hsm : Polynomial.C (a • x) = (Polynomial.C a : A[X]) • Polynomial.C x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        change Polynomial.C (algebraMap A B a) * Polynomial.C x =
          Polynomial.map (algebraMap A B) (Polynomial.C a) * Polynomial.C x
        rw [Polynomial.map_C]
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    have hsm : Polynomial.X ^ n * Polynomial.C b = (Polynomial.X ^ n : A[X]) • Polynomial.C b := by
      rw [Algebra.smul_def]
      change _ = Polynomial.map (algebraMap A B) (Polynomial.X ^ n) * Polynomial.C b
      simp
    rw [hsm]
    exact Submodule.smul_mem _ _ hC

/-- Every nonzero element `y` of an integral domain `B` integral over `A` has a nonzero multiple
lying in the image of `A`. -/
private theorem exists_mul_eq_algebraMap_of_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] {y : B} (hy : y ≠ 0) :
    ∃ (a : A) (q : B), a ≠ 0 ∧ y * q = algebraMap A B a := by
  classical
  have _ : Nontrivial A := (algebraMap A B).domain_nontrivial
  have hex : ∃ n : ℕ, ∃ P : A[X], P ≠ 0 ∧ P.natDegree = n ∧
      Polynomial.eval₂ (algebraMap A B) y P = 0 := by
    obtain ⟨P, hPm, hPe⟩ := Algebra.IsIntegral.isIntegral (R := A) y
    exact ⟨P.natDegree, P, hPm.ne_zero, rfl, hPe⟩
  let n₀ := Nat.find hex
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hex
  have hP0_ne : P.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
    have hQ_ne : Q ≠ 0 := fun h ↦ hP_ne (by rw [hQ, h, mul_zero])
    have hQ_deg : Q.natDegree < n₀ := by
      dsimp only [n₀]; rw [← hP_deg, hQ, Polynomial.natDegree_X_mul hQ_ne]; omega
    have hQ_eval : Polynomial.eval₂ (algebraMap A B) y Q = 0 := by
      have hmul : y * Polynomial.eval₂ (algebraMap A B) y Q = 0 := by
        simpa [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X] using hP_eval
      exact (mul_eq_zero.mp hmul).resolve_left hy
    exact Nat.find_min hex hQ_deg ⟨Q, hQ_ne, rfl, hQ_eval⟩
  refine ⟨P.coeff 0, Polynomial.eval₂ (algebraMap A B) y (-P.divX), hP0_ne, ?_⟩
  have hsplit : Polynomial.C (P.coeff 0) + Polynomial.X * P.divX = P := by
    rw [add_comm]
    exact Polynomial.X_mul_divX_add P
  have h0 := hP_eval
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_X] at h0
  rw [Polynomial.eval₂_neg]
  linear_combination -h0

private noncomputable def y1JRatFuncRingHom {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    RatFunc K →+* Y1FunctionField K L :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  (y1JRatFuncHom φℂ L h4).toRingHom

private theorem y1JRatFuncRingHom_algebraMap {K : Type} [Field K] (φℂ : K →+* ℂ)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (p : K[X]) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    y1JRatFuncRingHom φℂ L h4 (algebraMap K[X] (RatFunc K) p) =
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JAlgHom K L p) :=
  y1JRatFuncHom_algebraMap φℂ L h4 p

private theorem finrank_y1FunctionField_eq_sum_cuspWidth_aux {K : Type} [Field K]
    (L : ℕ) [NeZero L] (φ : K →+* CycloField L) (h4 : 4 ≤ L) :
    let φℂ : K →+* ℂ := (cycloFieldToComplex L).comp φ
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
    let _ : Algebra (RatFunc K) (Y1FunctionField K L) := (y1JRatFuncRingHom φℂ L h4).toAlgebra
    FiniteDimensional (RatFunc K) (Y1FunctionField K L) ∧
      Module.finrank (RatFunc K) (Y1FunctionField K L) =
        ∑ c : CuspIndex L, (cuspWidth c : ℕ) := by
  let φℂ : K →+* ℂ := (cycloFieldToComplex L).comp φ
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φℂ L h4
  let _ : Algebra (RatFunc K) (Y1FunctionField K L) := (y1JRatFuncRingHom φℂ L h4).toAlgebra
  exact ⟨finiteDimensional_y1FunctionField_ratFunc φℂ L h4,
    finrank_y1FunctionField_eq_sum_cuspWidth L φ h4⟩

end Helpers

/-! ### 2. Cyclotomic Base Change of `Y1FunctionField` and `Y1InfRing` -/

section CycloBaseChange

/-- Canonical ring embedding `Y1FunctionField ℚ L →+* Y1FunctionField (CycloField L) L`. -/
noncomputable def y1FunctionFieldCycloMap (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    Y1FunctionField ℚ L →+* Y1FunctionField (CycloField L) L :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  have hLℚ : IsUnit (L : ℚ) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  have hinj_coord : Function.Injective (y1CoordRingMap (algebraMap ℚ (CycloField L)) L h4) :=
    injective_y1CoordRingMap_of_flat_injective (algebraMap ℚ (CycloField L))
      (algebraMap ℚ (CycloField L)).injective L h4 hLℚ
  IsFractionRing.lift (g := (algebraMap (Y1CoordRing (CycloField L) L)
      (Y1FunctionField (CycloField L) L)).comp (y1CoordRingMap (algebraMap ℚ (CycloField L)) L h4))
    ((IsFractionRing.injective (Y1CoordRing (CycloField L) L)
      (Y1FunctionField (CycloField L) L)).comp hinj_coord)

theorem y1FunctionFieldCycloMap_algebraMap (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (y : Y1CoordRing ℚ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    y1FunctionFieldCycloMap L h4 (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) y) =
      algebraMap (Y1CoordRing (CycloField L) L) (Y1FunctionField (CycloField L) L)
        (y1CoordRingMap (algebraMap ℚ (CycloField L)) L h4 y) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  dsimp only [y1FunctionFieldCycloMap]
  exact IsFractionRing.lift_algebraMap _ y

theorem y1FunctionFieldCycloMap_algebraMap_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (q : ℚ) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    y1FunctionFieldCycloMap L h4 (algebraMap ℚ (Y1FunctionField ℚ L) q) =
      algebraMap (CycloField L) (Y1FunctionField (CycloField L) L)
        (algebraMap ℚ (CycloField L) q) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  rw [IsScalarTower.algebraMap_apply ℚ (Y1CoordRing ℚ L) (Y1FunctionField ℚ L),
    y1FunctionFieldCycloMap_algebraMap, y1CoordRingMap_algebraMap,
    ← IsScalarTower.algebraMap_apply (CycloField L) (Y1CoordRing (CycloField L) L)]

theorem y1FunctionFieldCycloMap_comp_y1InvJPolyHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (p : (Localization.Away (L : ℤ))[X]) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    y1FunctionFieldCycloMap L h4 (y1InvJPolyHom L h4 p) =
      y1InvJPolyHomCyclo L h4 (p.map (awayIntToCycloBase L)) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let K₀ := CycloField L
  have hcomp : (y1FunctionFieldCycloMap L h4).comp (y1InvJPolyHom L h4) =
      (y1InvJPolyHomCyclo L h4).comp (Polynomial.mapRingHom (awayIntToCycloBase L)) := by
    apply Polynomial.ringHom_ext
    · intro r
      have hr : (algebraMap D K₀) (awayIntToCycloBase L r) =
          algebraMap ℚ K₀ (localizationAwayIntToRat L r) := by
        have h : (algebraMap D K₀).comp (awayIntToCycloBase L) =
            (algebraMap ℚ K₀).comp (localizationAwayIntToRat L) :=
          IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ))
            (RingHom.ext fun n ↦ by simp only [eq_intCast])
        exact congrArg (fun g : R →+* K₀ ↦ g r) h
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        y1InvJPolyHom_C, y1InvJPolyHomCyclo_C, y1FunctionFieldCycloMap_algebraMap_rat]
      exact congrArg (algebraMap K₀ (Y1FunctionField K₀ L)) hr.symm
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        y1InvJPolyHom_X, y1InvJPolyHomCyclo_X, map_inv₀, y1FunctionFieldCycloMap_algebraMap,
        y1CoordRingMap_y1JInvariant]
  exact congrArg (fun g : R[X] →+* Y1FunctionField K₀ L ↦ g p) hcomp

/-- `Module.finrank (RatFunc ℚ) (RatFunc (CycloField L)) = Module.finrank ℚ (CycloField L)`. -/
private theorem finrank_ratFunc_cycloField (L : ℕ) [NeZero L] :
    let K₀ := CycloField L
    have hRat_inj : Function.Injective ((algebraMap K₀[X] (RatFunc K₀)).comp
        (Polynomial.mapRingHom (algebraMap ℚ K₀))) :=
      (IsFractionRing.injective K₀[X] (RatFunc K₀)).comp
        (Polynomial.map_injective _ (algebraMap ℚ K₀).injective)
    let _ : Algebra (RatFunc ℚ) (RatFunc K₀) := (IsFractionRing.lift hRat_inj).toAlgebra
    FiniteDimensional (RatFunc ℚ) (RatFunc K₀) ∧
      Module.finrank (RatFunc ℚ) (RatFunc K₀) = Module.finrank ℚ K₀ := by
  let K₀ := CycloField L
  have hRat_inj : Function.Injective ((algebraMap K₀[X] (RatFunc K₀)).comp
      (Polynomial.mapRingHom (algebraMap ℚ K₀))) :=
    (IsFractionRing.injective K₀[X] (RatFunc K₀)).comp
      (Polynomial.map_injective _ (algebraMap ℚ K₀).injective)
  let _ : Algebra (RatFunc ℚ) (RatFunc K₀) := (IsFractionRing.lift hRat_inj).toAlgebra
  have _ : Module.Finite ℚ K₀ := IsCyclotomicExtension.finiteDimensional {L} ℚ K₀
  have hq_smul (q : ℚ) (x : K₀) : q • x = algebraMap ℚ K₀ q * x := Algebra.smul_def q x
  let b := Module.finBasis ℚ K₀
  let emb : K₀ →+* RatFunc K₀ := algebraMap K₀ (RatFunc K₀)
  have hli : LinearIndependent (RatFunc ℚ) (fun i ↦ emb (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hclear : ∀ i, ∃ (num den : ℚ[X]), den ≠ 0 ∧
        g i * algebraMap ℚ[X] (RatFunc ℚ) den = algebraMap ℚ[X] (RatFunc ℚ) num := fun i ↦ by
      obtain ⟨num, den, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors ℚ[X]) (g i)
      refine ⟨num, den.1, nonZeroDivisors.ne_zero den.2, ?_⟩
      rw [← hnd, mul_comm, IsLocalization.mk'_spec']
    choose num den hden hclear_eq using hclear
    let Dprod : ℚ[X] := ∏ i, den i
    have hD_ne : Dprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i
    let qpoly (i : Fin (Module.finrank ℚ K₀)) : ℚ[X] :=
      num i * ∏ j ∈ Finset.univ.erase i, den j
    have hq_eq (i : Fin (Module.finrank ℚ K₀)) :
        g i * algebraMap ℚ[X] (RatFunc ℚ) Dprod = algebraMap ℚ[X] (RatFunc ℚ) (qpoly i) := by
      have hD : Dprod = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      rw [hD, map_mul, ← mul_assoc, hclear_eq i, ← map_mul]
    have hsum0 : ∑ i, (qpoly i).map (algebraMap ℚ K₀) * Polynomial.C (b i) = 0 := by
      apply IsFractionRing.injective K₀[X] (RatFunc K₀)
      rw [map_zero, map_sum]
      have hmul := congrArg (algebraMap (RatFunc ℚ) (RatFunc K₀)
        (algebraMap ℚ[X] (RatFunc ℚ) Dprod) * ·) hg
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm (algebraMap ℚ[X] (RatFunc ℚ) Dprod),
        hq_eq i, map_mul]
      congr 1
      change _ = IsFractionRing.lift hRat_inj (algebraMap ℚ[X] (RatFunc ℚ) (qpoly i))
      rw [IsFractionRing.lift_algebraMap]; rfl
    have hq0 : ∀ i, qpoly i = 0 := fun i ↦ by
      ext k
      have hk := congrArg (fun p : K₀[X] ↦ p.coeff k) hsum0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hk
      have hterm : ∀ j, ((qpoly j).map (algebraMap ℚ K₀) * Polynomial.C (b j)).coeff k =
          (qpoly j).coeff k • b j := fun j ↦ by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, hq_smul]
      simp_rw [hterm] at hk
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j ↦ (qpoly j).coeff k) hk i
    intro i
    have hD_rat : algebraMap ℚ[X] (RatFunc ℚ) Dprod ≠ 0 := fun h0 ↦
      hD_ne (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hD_rat
    rw [hq_eq i, hq0 i, map_zero, zero_mul]
  have hsp : ⊤ ≤ Submodule.span (RatFunc ℚ) (Set.range fun i ↦ emb (b i)) := by
    intro z _
    have hpoly_mem : ∀ p : K₀[X], algebraMap K₀[X] (RatFunc K₀) p ∈
        Submodule.span (RatFunc ℚ) (Set.range fun i ↦ emb (b i)) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | monomial n c =>
        have hdecomp : c = ∑ i, b.repr c i • b i := (b.sum_repr c).symm
        rw [← Polynomial.C_mul_X_pow_eq_monomial, hdecomp, map_sum, Finset.sum_mul, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have h1 : algebraMap K₀[X] (RatFunc K₀)
            (Polynomial.C (b.repr c i • b i) * Polynomial.X ^ n) =
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (b.repr c i) * Polynomial.X ^ n) •
              emb (b i) := by
          rw [Algebra.smul_def]
          change _ = IsFractionRing.lift hRat_inj
              (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (b.repr c i) * Polynomial.X ^ n)) *
            algebraMap K₀[X] (RatFunc K₀) (Polynomial.C (b i))
          rw [IsFractionRing.lift_algebraMap]
          change _ = algebraMap K₀[X] (RatFunc K₀)
              ((Polynomial.C (b.repr c i) * Polynomial.X ^ n).map (algebraMap ℚ K₀)) *
            algebraMap K₀[X] (RatFunc K₀) (Polynomial.C (b i))
          rw [← map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
          congr 1
          rw [hq_smul, map_mul]; ring
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors K₀[X]) z
    have hq0 : (q : K₀[X]) ≠ 0 := nonZeroDivisors.ne_zero q.2
    let _ : Algebra ℚ[X] K₀[X] := Polynomial.algebra ℚ K₀
    have _ : Module.Finite ℚ[X] K₀[X] := moduleFinite_polynomial_of_finite
    have _ : Algebra.IsIntegral ℚ[X] K₀[X] := Algebra.IsIntegral.of_finite _ _
    obtain ⟨a, q', ha0, hqq'⟩ := exists_mul_eq_algebraMap_of_isIntegral (A := ℚ[X]) hq0
    have hmk : IsLocalization.mk' (RatFunc K₀) p q =
        (algebraMap ℚ[X] (RatFunc ℚ) a)⁻¹ • algebraMap K₀[X] (RatFunc K₀) (p * q') := by
      have hqK_ne : algebraMap K₀[X] (RatFunc K₀) q ≠ 0 := fun h0 ↦
        hq0 (IsFractionRing.injective K₀[X] (RatFunc K₀) (h0.trans (map_zero _).symm))
      have ha_ne : algebraMap ℚ[X] (RatFunc ℚ) a ≠ 0 := fun h0 ↦
        ha0 (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm))
      have haK_ne : algebraMap (RatFunc ℚ) (RatFunc K₀) (algebraMap ℚ[X] (RatFunc ℚ) a) ≠ 0 :=
        fun h0 ↦ ha_ne ((algebraMap (RatFunc ℚ) (RatFunc K₀)).injective
          (h0.trans (map_zero _).symm))
      apply mul_right_cancel₀ hqK_ne
      have hmul_eq : p * q' * (q : K₀[X]) = algebraMap ℚ[X] K₀[X] a * p := by
        rw [mul_assoc, mul_comm q', hqq', mul_comm]
      rw [mul_comm (IsLocalization.mk' _ p q), IsLocalization.mk'_spec', Algebra.smul_def,
        map_inv₀, mul_assoc, ← map_mul, hmul_eq, map_mul]
      have hmap_a : algebraMap (RatFunc ℚ) (RatFunc K₀) (algebraMap ℚ[X] (RatFunc ℚ) a) =
          algebraMap K₀[X] (RatFunc K₀) (algebraMap ℚ[X] K₀[X] a) := by
        change IsFractionRing.lift hRat_inj (algebraMap ℚ[X] (RatFunc ℚ) a) = _
        rw [IsFractionRing.lift_algebraMap]; rfl
      rw [← hmap_a, ← mul_assoc, inv_mul_cancel₀ haK_ne, one_mul]
    rw [hmk]
    exact Submodule.smul_mem _ _ (hpoly_mem (p * q'))
  let bRat : Module.Basis (Fin (Module.finrank ℚ K₀)) (RatFunc ℚ) (RatFunc K₀) :=
    Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis bRat,
    (Module.finrank_eq_card_basis bRat).trans (Fintype.card_fin _)⟩

/-- Underlying `CycloField L`-algebra homomorphism for `y1FunctionFieldBaseChangeEquiv`. -/
private noncomputable def y1FunctionFieldBaseChangeHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    CycloField L ⊗[ℚ] Y1FunctionField ℚ L →ₐ[CycloField L] Y1FunctionField (CycloField L) L :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra ℚ FK := ((algebraMap K₀ FK).comp (algebraMap ℚ K₀)).toAlgebra
  have _ : IsScalarTower ℚ K₀ FK := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : Fℚ →ₐ[ℚ] FK :=
    { toRingHom := y1FunctionFieldCycloMap L h4
      commutes' := fun q ↦ y1FunctionFieldCycloMap_algebraMap_rat L h4 q }
  Algebra.TensorProduct.lift (Algebra.ofId K₀ FK) ψ (fun _ _ ↦ Commute.all _ _)

private theorem y1FunctionFieldBaseChangeHom_surjective (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    Function.Surjective (y1FunctionFieldBaseChangeHom L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra ℚ FK := ((algebraMap K₀ FK).comp (algebraMap ℚ K₀)).toAlgebra
  have _ : IsScalarTower ℚ K₀ FK := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : Fℚ →ₐ[ℚ] FK :=
    { toRingHom := y1FunctionFieldCycloMap L h4
      commutes' := fun q ↦ y1FunctionFieldCycloMap_algebraMap_rat L h4 q }
  let fwd : K₀ ⊗[ℚ] Fℚ →ₐ[K₀] FK := y1FunctionFieldBaseChangeHom L h4
  have hfwd_tmul (c : K₀) (x : Fℚ) : fwd (c ⊗ₜ[ℚ] x) = algebraMap K₀ FK c * ψ x := by
    dsimp only [fwd, y1FunctionFieldBaseChangeHom]
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hLℚ : IsUnit (L : ℚ) := (Nat.cast_ne_zero.mpr (NeZero.ne L)).isUnit
  have _ : Module.Finite ℚ K₀ := IsCyclotomicExtension.finiteDimensional {L} ℚ K₀
  let eCoord := y1CoordRingBaseChangeEquiv ℚ K₀ L h4 hLℚ
  have hcoord_mem : ∀ y : Y1CoordRing K₀ L,
      algebraMap (Y1CoordRing K₀ L) FK y ∈ Set.range fwd := fun y ↦ by
    obtain ⟨t, rfl⟩ := eCoord.surjective y
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁
      obtain ⟨u₂, hu₂⟩ := h₂
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, map_add, map_add, hu₁, hu₂]
    | tmul c x =>
      refine ⟨c ⊗ₜ[ℚ] algebraMap (Y1CoordRing ℚ L) Fℚ x, ?_⟩
      rw [hfwd_tmul, y1CoordRingBaseChangeEquiv_tmul, map_mul,
        ← IsScalarTower.algebraMap_apply K₀ (Y1CoordRing K₀ L) FK]
      congr 1
      exact y1FunctionFieldCycloMap_algebraMap L h4 x
  have hinv_mem : ∀ y : Y1CoordRing K₀ L, y ≠ 0 →
      (algebraMap (Y1CoordRing K₀ L) FK y)⁻¹ ∈ Set.range fwd := by
    intro y hy0
    let _ : Algebra ℚ[X] K₀[X] := Polynomial.algebra ℚ K₀
    let _ : Algebra K₀[X] (Y1CoordRing K₀ L) := (y1JAlgHom K₀ L).toRingHom.toAlgebra
    let _ : Algebra ℚ[X] (Y1CoordRing K₀ L) :=
      ((y1JAlgHom K₀ L).toRingHom.comp (Polynomial.mapRingHom (algebraMap ℚ K₀))).toAlgebra
    have _ : IsScalarTower ℚ[X] K₀[X] (Y1CoordRing K₀ L) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : Module.Finite ℚ[X] K₀[X] := moduleFinite_polynomial_of_finite
    have _ : Module.Finite K₀[X] (Y1CoordRing K₀ L) :=
      RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_of_ringHom_complex
        (cycloFieldToComplex L) L h4)
    have _ : Module.Finite ℚ[X] (Y1CoordRing K₀ L) :=
      Module.Finite.trans K₀[X] (Y1CoordRing K₀ L)
    have _ : Algebra.IsIntegral ℚ[X] (Y1CoordRing K₀ L) := Algebra.IsIntegral.of_finite _ _
    obtain ⟨p₀, q_el, hp₀_ne_poly, hrel⟩ :=
      exists_mul_eq_algebraMap_of_isIntegral (A := ℚ[X]) hy0
    let p₀_ℚ : Y1CoordRing ℚ L := y1JAlgHom ℚ L p₀
    have hp₀_ne : p₀_ℚ ≠ 0 := by
      intro h0
      have htr := transcendental_y1JInvariant_rat L h4
      have h1 : Polynomial.aeval (y1JInvariant ℚ L) p₀ = 0 := by
        have heq : y1JAlgHom ℚ L = Polynomial.aeval (y1JInvariant ℚ L) :=
          Polynomial.algHom_ext (by simp [y1JAlgHom_X])
        rwa [← heq]
      exact hp₀_ne_poly ((transcendental_iff.mp htr) p₀ h1)
    have hp₀_map : y1CoordRingMap (algebraMap ℚ K₀) L h4 p₀_ℚ =
        algebraMap ℚ[X] (Y1CoordRing K₀ L) p₀ :=
      congrArg (fun g : ℚ[X] →+* Y1CoordRing K₀ L ↦ g p₀)
        (y1CoordRingMap_comp_y1JAlgHom (algebraMap ℚ K₀) L h4)
    obtain ⟨uq, huq⟩ := hcoord_mem q_el
    refine ⟨uq * ((1 : K₀) ⊗ₜ[ℚ] (algebraMap (Y1CoordRing ℚ L) Fℚ p₀_ℚ)⁻¹), ?_⟩
    rw [map_mul, huq, hfwd_tmul, map_one, one_mul, map_inv₀]
    change algebraMap (Y1CoordRing K₀ L) FK q_el *
      (y1FunctionFieldCycloMap L h4 (algebraMap (Y1CoordRing ℚ L) Fℚ p₀_ℚ))⁻¹ = _
    rw [y1FunctionFieldCycloMap_algebraMap, hp₀_map]
    have hp₀F_ne : algebraMap (Y1CoordRing K₀ L) FK
        (algebraMap ℚ[X] (Y1CoordRing K₀ L) p₀) ≠ 0 := by
      rw [← hp₀_map]
      intro h0
      have h1 := IsFractionRing.injective (Y1CoordRing K₀ L) FK (h0.trans (map_zero _).symm)
      exact hp₀_ne (injective_y1CoordRingMap_of_flat_injective (algebraMap ℚ K₀)
        (algebraMap ℚ K₀).injective L h4 hLℚ (h1.trans (map_zero _).symm))
    have hyF_ne : algebraMap (Y1CoordRing K₀ L) FK y ≠ 0 := fun h0 ↦
      hy0 (IsFractionRing.injective (Y1CoordRing K₀ L) FK (h0.trans (map_zero _).symm))
    apply mul_left_cancel₀ hyF_ne
    rw [mul_inv_cancel₀ hyF_ne, ← mul_assoc, ← map_mul, hrel, mul_inv_cancel₀ hp₀F_ne]
  change Function.Surjective fwd
  intro z
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Y1CoordRing K₀ L)) z
  have hb0 : (b : Y1CoordRing K₀ L) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨ua, hua⟩ := hcoord_mem a
  obtain ⟨ub, hub⟩ := hinv_mem b hb0
  refine ⟨ua * ub, ?_⟩
  rw [map_mul, hua, hub]
  have hbF_ne : algebraMap (Y1CoordRing K₀ L) FK b ≠ 0 := fun h0 ↦
    hb0 (IsFractionRing.injective (Y1CoordRing K₀ L) FK (h0.trans (map_zero _).symm))
  apply mul_right_cancel₀ hbF_ne
  rw [mul_assoc, inv_mul_cancel₀ hbF_ne, mul_one, mul_comm, IsLocalization.mk'_spec']

private theorem finrank_y1FunctionField_cyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let _ : Algebra (Y1FunctionField ℚ L) (Y1FunctionField (CycloField L) L) :=
      (y1FunctionFieldCycloMap L h4).toAlgebra
    FiniteDimensional (Y1FunctionField ℚ L) (Y1FunctionField (CycloField L) L) ∧
      Module.finrank (Y1FunctionField ℚ L) (Y1FunctionField (CycloField L) L) =
        Module.finrank ℚ (CycloField L) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra Fℚ FK := (y1FunctionFieldCycloMap L h4).toAlgebra
  let φℚℂ : ℚ →+* ℂ := (cycloFieldToComplex L).comp (algebraMap ℚ K₀)
  let _ : Algebra (RatFunc ℚ) Fℚ := (y1JRatFuncRingHom φℚℂ L h4).toAlgebra
  let _ : Algebra (RatFunc K₀) FK :=
    (y1JRatFuncRingHom ((cycloFieldToComplex L).comp (RingHom.id K₀)) L h4).toAlgebra
  have hRat_inj : Function.Injective ((algebraMap K₀[X] (RatFunc K₀)).comp
      (Polynomial.mapRingHom (algebraMap ℚ K₀))) :=
    (IsFractionRing.injective K₀[X] (RatFunc K₀)).comp
      (Polynomial.map_injective _ (algebraMap ℚ K₀).injective)
  let _ : Algebra (RatFunc ℚ) (RatFunc K₀) := (IsFractionRing.lift hRat_inj).toAlgebra
  let _ : Algebra (RatFunc ℚ) FK :=
    ((algebraMap (RatFunc K₀) FK).comp (algebraMap (RatFunc ℚ) (RatFunc K₀))).toAlgebra
  have _ : IsScalarTower (RatFunc ℚ) (RatFunc K₀) FK := IsScalarTower.of_algebraMap_eq' rfl
  have hcomm_rat : (algebraMap Fℚ FK).comp (algebraMap (RatFunc ℚ) Fℚ) =
      algebraMap (RatFunc ℚ) FK := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p ↦ ?_)
    change y1FunctionFieldCycloMap L h4
        (y1JRatFuncRingHom φℚℂ L h4 (algebraMap ℚ[X] (RatFunc ℚ) p)) =
      y1JRatFuncRingHom ((cycloFieldToComplex L).comp (RingHom.id K₀)) L h4
        (IsFractionRing.lift hRat_inj (algebraMap ℚ[X] (RatFunc ℚ) p))
    rw [y1JRatFuncRingHom_algebraMap, y1FunctionFieldCycloMap_algebraMap,
      IsFractionRing.lift_algebraMap]
    change algebraMap (Y1CoordRing K₀ L) FK
        (y1CoordRingMap (algebraMap ℚ K₀) L h4 (y1JAlgHom ℚ L p)) =
      y1JRatFuncRingHom ((cycloFieldToComplex L).comp (RingHom.id K₀)) L h4
        (algebraMap K₀[X] (RatFunc K₀) (p.map (algebraMap ℚ K₀)))
    rw [y1JRatFuncRingHom_algebraMap]
    congr 1
    exact congrArg (fun g : ℚ[X] →+* Y1CoordRing K₀ L ↦ g p)
      (y1CoordRingMap_comp_y1JAlgHom (algebraMap ℚ K₀) L h4)
  have _ : IsScalarTower (RatFunc ℚ) Fℚ FK := IsScalarTower.of_algebraMap_eq' hcomm_rat.symm
  have hFℚ := finrank_y1FunctionField_eq_sum_cuspWidth_aux L (algebraMap ℚ K₀) h4
  have hFK := finrank_y1FunctionField_eq_sum_cuspWidth_aux L (RingHom.id K₀) h4
  have _ : FiniteDimensional (RatFunc ℚ) Fℚ := hFℚ.1
  have _ : FiniteDimensional (RatFunc K₀) FK := hFK.1
  have hfin_rat := finrank_ratFunc_cycloField L
  have _ : FiniteDimensional (RatFunc ℚ) (RatFunc K₀) := hfin_rat.1
  have _ : FiniteDimensional (RatFunc ℚ) FK := Module.Finite.trans (RatFunc K₀) FK
  have hfin_Fℚ_FK : FiniteDimensional Fℚ FK :=
    Module.Finite.of_restrictScalars_finite (RatFunc ℚ) Fℚ FK
  have hdim_Fℚ : Module.finrank (RatFunc ℚ) Fℚ = ∑ c : CuspIndex L, (cuspWidth c : ℕ) := hFℚ.2
  have hdim_FK : Module.finrank (RatFunc K₀) FK = ∑ c : CuspIndex L, (cuspWidth c : ℕ) := hFK.2
  have hpos_sum : 0 < ∑ c : CuspIndex L, (cuspWidth c : ℕ) := by
    rw [sum_cuspWidth]
    have h10 : addOrderOf ((1, 0) : ZMod L × ZMod L) = L := by
      rw [Prod.addOrderOf]; simp [ZMod.addOrderOf_one]
    exact Fintype.card_pos_iff.mpr ⟨⟦⟨(1, 0), h10⟩⟧⟩
  have hfinrank_eq : Module.finrank Fℚ FK = Module.finrank ℚ K₀ := by
    have h1 := Module.finrank_mul_finrank (RatFunc ℚ) Fℚ FK
    have h2 := Module.finrank_mul_finrank (RatFunc ℚ) (RatFunc K₀) FK
    rw [hdim_Fℚ] at h1
    rw [hfin_rat.2, hdim_FK] at h2
    exact Nat.eq_of_mul_eq_mul_left hpos_sum (h1.trans (h2.symm.trans (mul_comm _ _)))
  exact ⟨hfin_Fℚ_FK, hfinrank_eq⟩

private theorem y1FunctionFieldBaseChangeHom_bijective (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    Function.Bijective (y1FunctionFieldBaseChangeHom L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra ℚ FK := ((algebraMap K₀ FK).comp (algebraMap ℚ K₀)).toAlgebra
  have _ : IsScalarTower ℚ K₀ FK := IsScalarTower.of_algebraMap_eq' rfl
  let ψ : Fℚ →ₐ[ℚ] FK :=
    { toRingHom := y1FunctionFieldCycloMap L h4
      commutes' := fun q ↦ y1FunctionFieldCycloMap_algebraMap_rat L h4 q }
  let fwd : K₀ ⊗[ℚ] Fℚ →ₐ[K₀] FK := y1FunctionFieldBaseChangeHom L h4
  have hfwd_tmul (c : K₀) (x : Fℚ) : fwd (c ⊗ₜ[ℚ] x) = algebraMap K₀ FK c * ψ x := by
    dsimp only [fwd, y1FunctionFieldBaseChangeHom]
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have _ : Module.Finite ℚ K₀ := IsCyclotomicExtension.finiteDimensional {L} ℚ K₀
  have hsurj : Function.Surjective fwd := y1FunctionFieldBaseChangeHom_surjective L h4
  let _ : Algebra Fℚ FK := (y1FunctionFieldCycloMap L h4).toAlgebra
  have ⟨hfin_Fℚ_FK, hfinrank_eq⟩ := finrank_y1FunctionField_cyclo L h4
  let eComm : (K₀ ⊗[ℚ] Fℚ) ≃ₗ[ℚ] (Fℚ ⊗[ℚ] K₀) := TensorProduct.comm ℚ K₀ Fℚ
  let fwdLin : (Fℚ ⊗[ℚ] K₀) →ₗ[Fℚ] FK :=
    { toFun := fun z ↦ fwd (eComm.symm z)
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]
      map_smul' := fun a z ↦ by
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ =>
          rw [smul_add, map_add, map_add, h₁, h₂, map_add, map_add, smul_add]
        | tmul x c =>
          change fwd (c ⊗ₜ[ℚ] (a * x)) = ψ a * fwd (c ⊗ₜ[ℚ] x)
          rw [hfwd_tmul, hfwd_tmul, map_mul]
          ring }
  have hfwdLin_surj : Function.Surjective fwdLin := hsurj.comp eComm.symm.surjective
  have _ : FiniteDimensional Fℚ (Fℚ ⊗[ℚ] K₀) := inferInstance
  have hdim_ten : Module.finrank Fℚ (Fℚ ⊗[ℚ] K₀) = Module.finrank ℚ K₀ :=
    (Module.finrank_eq_card_basis ((Module.finBasis ℚ K₀).baseChange Fℚ)).trans (Fintype.card_fin _)
  have hfwdLin_inj : Function.Injective fwdLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim_ten.trans hfinrank_eq.symm)).mpr hfwdLin_surj
  have hfwd_inj : Function.Injective fwd := fun z₁ z₂ h ↦
    eComm.injective (hfwdLin_inj (by
      change fwd (eComm.symm (eComm z₁)) = fwd (eComm.symm (eComm z₂))
      rw [eComm.symm_apply_apply, eComm.symm_apply_apply]
      exact h))
  exact ⟨hfwd_inj, hsurj⟩

/-- Base-change isomorphism of function fields:
`CycloField L ⊗[ℚ] Y1FunctionField ℚ L ≃ₐ[CycloField L] Y1FunctionField (CycloField L) L`. -/
noncomputable def y1FunctionFieldBaseChangeEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    CycloField L ⊗[ℚ] Y1FunctionField ℚ L ≃ₐ[CycloField L] Y1FunctionField (CycloField L) L :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  AlgEquiv.ofBijective (y1FunctionFieldBaseChangeHom L h4)
    (y1FunctionFieldBaseChangeHom_bijective L h4)

theorem y1FunctionFieldBaseChangeEquiv_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (c : CycloField L) (x : Y1FunctionField ℚ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    y1FunctionFieldBaseChangeEquiv L h4 (c ⊗ₜ[ℚ] x) =
      algebraMap (CycloField L) (Y1FunctionField (CycloField L) L) c *
        y1FunctionFieldCycloMap L h4 x := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let _ : Algebra ℚ (Y1FunctionField (CycloField L) L) :=
    ((algebraMap (CycloField L) (Y1FunctionField (CycloField L) L)).comp
      (algebraMap ℚ (CycloField L))).toAlgebra
  have _ : IsScalarTower ℚ (CycloField L) (Y1FunctionField (CycloField L) L) :=
    IsScalarTower.of_algebraMap_eq' rfl
  dsimp only [y1FunctionFieldBaseChangeEquiv]
  rw [AlgEquiv.ofBijective_apply]
  dsimp only [y1FunctionFieldBaseChangeHom]
  rw [Algebra.TensorProduct.lift_tmul]; rfl

/-- Underlying `CycloBase L`-algebra homomorphism for `y1InfRingBaseChangeCycloEquiv`. -/
private noncomputable def y1InfRingBaseChangeCycloHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let R := Localization.Away (L : ℤ)
    let D := CycloBase L
    let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    D ⊗[R] Y1InfRing L h4 →ₐ[D] Y1InfRingCyclo L h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] Fℚ := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] FK := (y1InvJPolyHomCyclo L h4).toAlgebra
  let Bℚ := Y1InfRing L h4
  let BD := Y1InfRingCyclo L h4
  let _ : Algebra R Bℚ := ((algebraMap R[X] Bℚ).comp Polynomial.C).toAlgebra
  let _ : Algebra D BD := ((algebraMap D[X] BD).comp Polynomial.C).toAlgebra
  let _ : Algebra R BD := ((algebraMap D BD).comp (algebraMap R D)).toAlgebra
  have _ : IsScalarTower R D BD := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψ : Fℚ →+* FK := y1FunctionFieldCycloMap L h4
  have hψ_mem : ∀ x : Bℚ, ψ x.1 ∈ BD := fun x ↦ by
    obtain ⟨P, hPm, hPe⟩ := x.2
    refine ⟨P.map (Polynomial.mapRingHom (awayIntToCycloBase L)), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap D[X] FK).comp (Polynomial.mapRingHom (awayIntToCycloBase L)) =
        ψ.comp (algebraMap R[X] Fℚ) :=
      RingHom.ext fun p ↦ (y1FunctionFieldCycloMap_comp_y1InvJPolyHom L h4 p).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hPe, map_zero]
  let ψB : Bℚ →ₐ[R] BD :=
    { toFun := fun x ↦ ⟨ψ x.1, hψ_mem x⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y ↦ Subtype.ext (map_add ψ x.1 y.1)
      commutes' := fun r ↦ Subtype.ext <| by
        change ψ (y1InvJPolyHom L h4 (Polynomial.C r)) =
          y1InvJPolyHomCyclo L h4 (Polynomial.C (awayIntToCycloBase L r))
        rw [y1FunctionFieldCycloMap_comp_y1InvJPolyHom L h4 (Polynomial.C r), Polynomial.map_C] }
  Algebra.TensorProduct.lift (Algebra.ofId D BD) ψB (fun _ _ ↦ Commute.all _ _)

private theorem y1InfRingBaseChangeCycloHom_injective (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let R := Localization.Away (L : ℤ)
    let D := CycloBase L
    let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    Function.Injective (y1InfRingBaseChangeCycloHom L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] Fℚ := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] FK := (y1InvJPolyHomCyclo L h4).toAlgebra
  let Bℚ := Y1InfRing L h4
  let BD := Y1InfRingCyclo L h4
  let _ : Algebra R Bℚ := ((algebraMap R[X] Bℚ).comp Polynomial.C).toAlgebra
  let _ : Algebra D BD := ((algebraMap D[X] BD).comp Polynomial.C).toAlgebra
  let _ : Algebra R BD := ((algebraMap D BD).comp (algebraMap R D)).toAlgebra
  have _ : IsScalarTower R D BD := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψ : Fℚ →+* FK := y1FunctionFieldCycloMap L h4
  let fwd : D ⊗[R] Bℚ →ₐ[D] BD := y1InfRingBaseChangeCycloHom L h4
  obtain ⟨_, _, hspan_D⟩ := exists_traceDual_basis_cycloBase L
  let d := L.totient
  let ζ := cycloZeta L
  let ζK : K₀ := algebraMap D K₀ ζ
  let hζ_spec := IsCyclotomicExtension.zeta_spec L ℚ K₀
  have hirr : Irreducible (Polynomial.cyclotomic L ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
  let pb := hζ_spec.powerBasis ℚ
  have hdim : pb.dim = d := by
    rw [← PowerBasis.finrank pb, IsCyclotomicExtension.finrank K₀ hirr]
  let bK : Module.Basis (Fin d) ℚ K₀ := pb.basis.reindex (finCongr hdim.symm).symm
  have hbK_apply (i : Fin d) : bK i = ζK ^ (i : ℕ) := by
    have hζ_eq : algebraMap D K₀ ζ = IsCyclotomicExtension.zeta L ℚ K₀ := by
      simpa [ζ] using algebraMap_cycloZeta L
    simp [bK, pb, ζK, hζ_eq]
  let eF : K₀ ⊗[ℚ] Fℚ ≃ₐ[K₀] FK := y1FunctionFieldBaseChangeEquiv L h4
  have heF_tmul (c : K₀) (x : Fℚ) : eF (c ⊗ₜ[ℚ] x) = algebraMap K₀ FK c * ψ x :=
    y1FunctionFieldBaseChangeEquiv_tmul L h4 c x
  have hfwd_tmul (u : D) (x : Bℚ) :
      (fwd (u ⊗ₜ[R] x) : FK) = algebraMap K₀ FK (algebraMap D K₀ u) * ψ x.1 := by
    dsimp only [fwd, y1InfRingBaseChangeCycloHom]
    rw [Algebra.TensorProduct.lift_tmul]
    change y1InvJPolyHomCyclo L h4 (Polynomial.C u) * ψ x.1 = _
    rw [y1InvJPolyHomCyclo_C]
  rw [injective_iff_map_eq_zero]
  have hdecomp : ∀ z : D ⊗[R] Bℚ, ∃ f : Fin d → Bℚ, z = ∑ i : Fin d, (ζ ^ (i : ℕ)) ⊗ₜ[R] f i := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨f₁, rfl⟩ := h₁
      obtain ⟨f₂, rfl⟩ := h₂
      refine ⟨f₁ + f₂, ?_⟩
      simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
    | tmul u x =>
      obtain ⟨c, rfl⟩ := hspan_D u
      refine ⟨fun i ↦ c i • x, ?_⟩
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]; rfl
  intro z hz
  obtain ⟨f, rfl⟩ := hdecomp z
  have hsumFK : ∑ i : Fin d, eF (bK i ⊗ₜ[ℚ] (f i).1) = 0 := by
    have h0 : (fwd (∑ i : Fin d, (ζ ^ (i : ℕ)) ⊗ₜ[R] f i) : FK) = 0 := by rw [hz]; rfl
    rw [map_sum] at h0
    change BD.val (∑ i : Fin d, fwd ((ζ ^ (i : ℕ)) ⊗ₜ[R] f i)) = 0 at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = (fwd ((ζ ^ (i : ℕ)) ⊗ₜ[R] f i) : FK)
    rw [heF_tmul, hbK_apply, hfwd_tmul, map_pow (algebraMap D K₀)]
  rw [← map_sum] at hsumFK
  have hsum0 : ∑ i : Fin d, bK i ⊗ₜ[ℚ] (f i).1 = 0 :=
    eF.injective (hsumFK.trans (map_zero eF).symm)
  let eB : K₀ ⊗[ℚ] Fℚ ≃ₗ[ℚ] (Fin d → Fℚ) :=
    ((TensorProduct.congr bK.equivFun (LinearEquiv.refl ℚ Fℚ)).trans
      (TensorProduct.comm ℚ (Fin d → ℚ) Fℚ)).trans
      (TensorProduct.piScalarRight ℚ ℚ Fℚ (Fin d))
  have hf0 : ∀ i : Fin d, f i = 0 := fun i ↦ by
    have h2 := congrFun (congrArg eB hsum0) i
    rw [map_zero, map_sum, Finset.sum_apply] at h2
    have hterm : ∀ j : Fin d,
        eB (bK j ⊗ₜ[ℚ] (f j).1) i = if j = i then (f i).1 else 0 := fun j ↦ by
      change (bK.equivFun (bK j) i) • (f j).1 = _
      rw [Module.Basis.equivFun_self]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
    exact Subtype.ext h2
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hf0 i, TensorProduct.tmul_zero]

private theorem y1FunctionFieldBaseChangeEquiv_trace_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let _ : Algebra (Y1FunctionField ℚ L) (Y1FunctionField (CycloField L) L) :=
      (y1FunctionFieldCycloMap L h4).toAlgebra
    Module.Finite (Y1FunctionField ℚ L) (Y1FunctionField (CycloField L) L) ∧
      ∀ (c : CycloField L) (x : Y1FunctionField ℚ L),
        Algebra.trace (Y1FunctionField ℚ L) (Y1FunctionField (CycloField L) L)
            (y1FunctionFieldBaseChangeEquiv L h4 (c ⊗ₜ[ℚ] x)) =
          algebraMap ℚ (Y1FunctionField ℚ L) (Algebra.trace ℚ (CycloField L) c) * x := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let ψ : Fℚ →+* FK := y1FunctionFieldCycloMap L h4
  let _ : Algebra Fℚ FK := ψ.toAlgebra
  have hψ_alg (a : Fℚ) : algebraMap Fℚ FK a = ψ a := rfl
  let d := L.totient
  let hζ_spec := IsCyclotomicExtension.zeta_spec L ℚ K₀
  have hirr : Irreducible (Polynomial.cyclotomic L ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
  let pb := hζ_spec.powerBasis ℚ
  have hdim : pb.dim = d := by
    rw [← PowerBasis.finrank pb, IsCyclotomicExtension.finrank K₀ hirr]
  let bK : Module.Basis (Fin d) ℚ K₀ := pb.basis.reindex (finCongr hdim.symm).symm
  let eF : K₀ ⊗[ℚ] Fℚ ≃ₐ[K₀] FK := y1FunctionFieldBaseChangeEquiv L h4
  have heF_tmul (c : K₀) (x : Fℚ) : eF (c ⊗ₜ[ℚ] x) = algebraMap K₀ FK c * ψ x :=
    y1FunctionFieldBaseChangeEquiv_tmul L h4 c x
  have heF_add (a b : K₀ ⊗[ℚ] Fℚ) : eF (a + b) = eF a + eF b := eF.map_add' a b
  have heF_symm_add (a b : FK) : eF.symm (a + b) = eF.symm a + eF.symm b := eF.symm.map_add' a b
  have heF_mul (a b : K₀ ⊗[ℚ] Fℚ) : eF (a * b) = eF a * eF b := eF.map_mul' a b
  let ePi : K₀ ⊗[ℚ] Fℚ ≃ₗ[ℚ] (Fin d → Fℚ) :=
    ((TensorProduct.congr bK.equivFun (LinearEquiv.refl ℚ Fℚ)).trans
      (TensorProduct.comm ℚ (Fin d → ℚ) Fℚ)).trans
      (TensorProduct.piScalarRight ℚ ℚ Fℚ (Fin d))
  let toFunLin : FK →ₗ[Fℚ] (Fin d → Fℚ) :=
    { toFun := fun z ↦ ePi (eF.symm z)
      map_add' := fun z₁ z₂ ↦ by rw [heF_symm_add, ePi.map_add]
      map_smul' := fun a z ↦ by
        obtain ⟨t, rfl⟩ := eF.surjective z
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ =>
          rw [heF_add, smul_add, heF_symm_add, ePi.map_add, h₁, h₂,
            heF_symm_add, ePi.map_add, smul_add]
        | tmul c x =>
          have hsm : a • eF (c ⊗ₜ[ℚ] x) = eF (c ⊗ₜ[ℚ] (a * x)) := by
            rw [Algebra.smul_def, hψ_alg, heF_tmul, heF_tmul, map_mul]; ring
          rw [hsm, eF.symm_apply_apply, eF.symm_apply_apply]
          ext i
          change (bK.equivFun c i) • (a * x) = a * ((bK.equivFun c i) • x)
          rw [Algebra.smul_def, Algebra.smul_def]; ring }
  let eFun : FK ≃ₗ[Fℚ] (Fin d → Fℚ) :=
    LinearEquiv.ofBijective toFunLin (ePi.bijective.comp eF.symm.bijective)
  let bF : Module.Basis (Fin d) Fℚ FK := Module.Basis.ofEquivFun eFun
  have hbF_apply (i : Fin d) : bF i = eF (bK i ⊗ₜ[ℚ] (1 : Fℚ)) := by
    apply bF.repr.injective
    ext j
    rw [Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.ofEquivFun_repr_apply]
    change (if i = j then (1 : Fℚ) else 0) = ePi (eF.symm (eF (bK i ⊗ₜ[ℚ] 1))) j
    rw [eF.symm_apply_apply]
    change _ = (bK.equivFun (bK i) j) • (1 : Fℚ)
    rw [Module.Basis.equivFun_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  refine ⟨Module.Finite.of_basis bF, fun c x ↦ ?_⟩
  have hsm : eF (c ⊗ₜ[ℚ] x) = x • eF (c ⊗ₜ[ℚ] 1) := by
    rw [Algebra.smul_def, hψ_alg, heF_tmul, heF_tmul, map_one, mul_one, mul_comm]
  rw [hsm, map_smul, smul_eq_mul, mul_comm]
  congr 1
  rw [Algebra.trace_eq_matrix_trace bF, Algebra.trace_eq_matrix_trace bK, Matrix.trace,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [hbF_apply i, ← heF_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    Module.Basis.ofEquivFun_repr_apply]
  change ePi (eF.symm (eF ((c * bK i) ⊗ₜ[ℚ] 1))) i = _
  rw [eF.symm_apply_apply]
  change (bK.equivFun (c * bK i) i) • (1 : Fℚ) = _
  rw [Algebra.smul_def, mul_one]; rfl

private theorem y1InfRingBaseChangeCycloHom_bijective (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let R := Localization.Away (L : ℤ)
    let D := CycloBase L
    let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    Function.Bijective (y1InfRingBaseChangeCycloHom L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let K₀ := CycloField L
  let Fℚ := Y1FunctionField ℚ L
  let FK := Y1FunctionField K₀ L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] Fℚ := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] FK := (y1InvJPolyHomCyclo L h4).toAlgebra
  let Bℚ := Y1InfRing L h4
  let BD := Y1InfRingCyclo L h4
  let _ : Algebra R Bℚ := ((algebraMap R[X] Bℚ).comp Polynomial.C).toAlgebra
  let _ : Algebra D BD := ((algebraMap D[X] BD).comp Polynomial.C).toAlgebra
  let _ : Algebra R BD := ((algebraMap D BD).comp (algebraMap R D)).toAlgebra
  have _ : IsScalarTower R D BD := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψ : Fℚ →+* FK := y1FunctionFieldCycloMap L h4
  let fwd : D ⊗[R] Bℚ →ₐ[D] BD := y1InfRingBaseChangeCycloHom L h4
  obtain ⟨dual, hdual_tr, hspan_D⟩ := exists_traceDual_basis_cycloBase L
  let d := L.totient
  let ζ := cycloZeta L
  let ζK : K₀ := algebraMap D K₀ ζ
  let hζ_spec := IsCyclotomicExtension.zeta_spec L ℚ K₀
  have hirr : Irreducible (Polynomial.cyclotomic L ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
  let pb := hζ_spec.powerBasis ℚ
  have hdim : pb.dim = d := by
    rw [← PowerBasis.finrank pb, IsCyclotomicExtension.finrank K₀ hirr]
  let bK : Module.Basis (Fin d) ℚ K₀ := pb.basis.reindex (finCongr hdim.symm).symm
  have hbK_apply (i : Fin d) : bK i = ζK ^ (i : ℕ) := by
    have hζ_eq : algebraMap D K₀ ζ = IsCyclotomicExtension.zeta L ℚ K₀ := by
      simpa [ζ] using algebraMap_cycloZeta L
    simp [bK, pb, ζK, hζ_eq]
  let eF : K₀ ⊗[ℚ] Fℚ ≃ₐ[K₀] FK := y1FunctionFieldBaseChangeEquiv L h4
  have heF_tmul (c : K₀) (x : Fℚ) : eF (c ⊗ₜ[ℚ] x) = algebraMap K₀ FK c * ψ x :=
    y1FunctionFieldBaseChangeEquiv_tmul L h4 c x
  have hfwd_tmul (u : D) (x : Bℚ) :
      (fwd (u ⊗ₜ[R] x) : FK) = algebraMap K₀ FK (algebraMap D K₀ u) * ψ x.1 := by
    dsimp only [fwd, y1InfRingBaseChangeCycloHom]
    rw [Algebra.TensorProduct.lift_tmul]
    change y1InvJPolyHomCyclo L h4 (Polynomial.C u) * ψ x.1 = _
    rw [y1InvJPolyHomCyclo_C]
  refine ⟨y1InfRingBaseChangeCycloHom_injective L h4, ?_⟩
  let _ : Algebra Fℚ FK := ψ.toAlgebra
  obtain ⟨hfin_FK, htr_tmul⟩ := y1FunctionFieldBaseChangeEquiv_trace_tmul L h4
  have _ : Module.Finite Fℚ FK := hfin_FK
  let ePi : K₀ ⊗[ℚ] Fℚ ≃ₗ[ℚ] (Fin d → Fℚ) :=
    ((TensorProduct.congr bK.equivFun (LinearEquiv.refl ℚ Fℚ)).trans
      (TensorProduct.comm ℚ (Fin d → ℚ) Fℚ)).trans
      (TensorProduct.piScalarRight ℚ ℚ Fℚ (Fin d))
  intro y
  obtain ⟨t, ht⟩ := eF.surjective y.1
  let x : Fin d → Fℚ := ePi t
  have ht_eq : t = ∑ i : Fin d, bK i ⊗ₜ[ℚ] x i := by
    apply ePi.injective
    ext j
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin d, ePi (bK i ⊗ₜ[ℚ] x i) j = if i = j then x j else 0 := fun i ↦ by
      change (bK.equivFun (bK i) j) • x i = _
      rw [Module.Basis.equivFun_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hy_eq : y.1 = ∑ i : Fin d, eF (bK i ⊗ₜ[ℚ] x i) := by rw [← ht, ht_eq, map_sum]
  have hfin_RD : Module.Finite R D := by
    classical
    refine Module.finite_def.mpr ⟨Finset.univ.image (fun i : Fin d ↦ ζ ^ (i : ℕ)), ?_⟩
    rw [eq_top_iff]; intro u _
    obtain ⟨c, rfl⟩ := hspan_D u
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm : awayIntToCycloBase L (c i) * ζ ^ (i : ℕ) = c i • ζ ^ (i : ℕ) := rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let _ : Algebra R[X] D[X] := Polynomial.algebra R D
  have _ : Module.Finite R[X] D[X] := moduleFinite_polynomial_of_finite
  have _ : Algebra.IsIntegral R[X] D[X] := Algebra.IsIntegral.of_finite _ _
  let _ : Algebra R[X] FK := ((algebraMap D[X] FK).comp (algebraMap R[X] D[X])).toAlgebra
  have _ : IsScalarTower R[X] D[X] FK := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R[X] Fℚ FK :=
    IsScalarTower.of_algebraMap_eq fun p ↦
      (y1FunctionFieldCycloMap_comp_y1InvJPolyHom L h4 p).symm
  have hx_mem : ∀ j : Fin d, x j ∈ Bℚ := fun j ↦ by
    have htr_eq :
        Algebra.trace Fℚ FK (algebraMap K₀ FK (algebraMap D K₀ (dual j)) * y.1) = x j := by
      have hmul : algebraMap K₀ FK (algebraMap D K₀ (dual j)) * y.1 =
          ∑ i : Fin d, eF ((bK i * algebraMap D K₀ (dual j)) ⊗ₜ[ℚ] x i) := by
        rw [hy_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [heF_tmul, heF_tmul, map_mul]
        ring
      rw [hmul, map_sum]
      have hterm : ∀ i : Fin d,
          Algebra.trace Fℚ FK (eF ((bK i * algebraMap D K₀ (dual j)) ⊗ₜ[ℚ] x i)) =
            if i = j then x j else 0 := fun i ↦ by
        rw [htr_tmul, hbK_apply i, ← map_pow, ← map_mul, hdual_tr i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdy_int_D : IsIntegral D[X] (algebraMap K₀ FK (algebraMap D K₀ (dual j)) * y.1) := by
      have h1 : algebraMap K₀ FK (algebraMap D K₀ (dual j)) * y.1 =
          algebraMap D[X] FK (Polynomial.C (dual j)) * y.1 := by
        change _ = y1InvJPolyHomCyclo L h4 (Polynomial.C (dual j)) * y.1
        rw [y1InvJPolyHomCyclo_C]
      rw [h1]
      exact isIntegral_algebraMap.mul y.2
    have hdy_int_R : IsIntegral R[X] (algebraMap K₀ FK (algebraMap D K₀ (dual j)) * y.1) :=
      isIntegral_trans (R := R[X]) (A := D[X]) _ hdy_int_D
    rw [← htr_eq]
    exact Algebra.isIntegral_trace (R := R[X]) (L := Fℚ) (F := FK) hdy_int_R
  refine ⟨∑ i : Fin d, (ζ ^ (i : ℕ)) ⊗ₜ[R] ⟨x i, hx_mem i⟩, Subtype.ext ?_⟩
  rw [map_sum, hy_eq]
  change BD.val (∑ i : Fin d, fwd ((ζ ^ (i : ℕ)) ⊗ₜ[R] ⟨x i, hx_mem i⟩)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (fwd ((ζ ^ (i : ℕ)) ⊗ₜ[R] ⟨x i, hx_mem i⟩) : FK) = _
  rw [hfwd_tmul, heF_tmul, hbK_apply, map_pow (algebraMap D K₀)]

/-- Cyclotomic base-change isomorphism for the coordinate ring at infinity:
`CycloBase L ⊗[R] Y1InfRing L h4 ≃ₐ[CycloBase L] Y1InfRingCyclo L h4`. -/
noncomputable def y1InfRingBaseChangeCycloEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let R := Localization.Away (L : ℤ)
    let D := CycloBase L
    let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    D ⊗[R] Y1InfRing L h4 ≃ₐ[D] Y1InfRingCyclo L h4 :=
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  AlgEquiv.ofBijective (y1InfRingBaseChangeCycloHom L h4)
    (y1InfRingBaseChangeCycloHom_bijective L h4)

theorem y1InfRingBaseChangeCycloEquiv_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : CycloBase L) (x : Y1InfRing L h4) :
    let _ : IsDomain (Y1CoordRing ℚ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let R := Localization.Away (L : ℤ)
    let D := CycloBase L
    let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
    let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra R (Y1InfRing L h4) :=
      ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    (y1InfRingBaseChangeCycloEquiv L h4 (u ⊗ₜ[R] x) : Y1FunctionField (CycloField L) L) =
      algebraMap (CycloField L) (Y1FunctionField (CycloField L) L)
        (algebraMap D (CycloField L) u) * y1FunctionFieldCycloMap L h4 x.1 := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  let _ : Algebra R (Y1InfRingCyclo L h4) :=
    ((algebraMap D (Y1InfRingCyclo L h4)).comp (algebraMap R D)).toAlgebra
  have _ : IsScalarTower R D (Y1InfRingCyclo L h4) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  dsimp only [y1InfRingBaseChangeCycloEquiv]
  rw [AlgEquiv.ofBijective_apply]
  dsimp only [y1InfRingBaseChangeCycloHom]
  rw [Algebra.TensorProduct.lift_tmul]
  change y1InvJPolyHomCyclo L h4 (Polynomial.C u) * y1FunctionFieldCycloMap L h4 x.1 = _
  rw [y1InvJPolyHomCyclo_C]

/-- `Y1InfRingCyclo L h4` is finite over `(CycloBase L)[X]`. -/
theorem moduleFinite_y1InfRingCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let _ : Algebra (CycloBase L)[X] (Y1FunctionField (CycloField L) L) :=
      (y1InvJPolyHomCyclo L h4).toAlgebra
    Module.Finite (CycloBase L)[X] (Y1InfRingCyclo L h4) := by
  classical
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  have hfin_R : Module.Finite R[X] (Y1InfRing L h4) := moduleFinite_y1InfRing L h4
  let eBC := y1InfRingBaseChangeCycloEquiv L h4
  have heBC_one (x : Y1InfRing L h4) :
      (eBC (1 ⊗ₜ[R] x) : Y1FunctionField (CycloField L) L) = y1FunctionFieldCycloMap L h4 x.1 := by
    have h := y1InfRingBaseChangeCycloEquiv_tmul L h4 1 x
    dsimp only at h
    rw [map_one, map_one, one_mul] at h
    exact h
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R[X]) (M := Y1InfRing L h4)
  refine Module.finite_def.mpr ⟨s.image (fun x ↦ eBC (1 ⊗ₜ[R] x)), ?_⟩
  rw [eq_top_iff]; rintro y -
  obtain ⟨z, rfl⟩ := eBC.surjective y
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul u x =>
    have hx : x ∈ Submodule.span R[X] (s : Set (Y1InfRing L h4)) := hs.symm ▸ Submodule.mem_top
    have h1 : eBC (u ⊗ₜ[R] x) = Polynomial.C u • eBC (1 ⊗ₜ[R] x) := by
      apply Subtype.ext
      have ht := y1InfRingBaseChangeCycloEquiv_tmul L h4 u x
      change (eBC (u ⊗ₜ[R] x) : Y1FunctionField (CycloField L) L) =
        y1InvJPolyHomCyclo L h4 (Polynomial.C u) * (eBC (1 ⊗ₜ[R] x) : _)
      rw [ht, heBC_one, y1InvJPolyHomCyclo_C]
    rw [h1]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (fun a ha ↦ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
      (by simp) (fun a b _ _ ha hb ↦ by
        rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ ha hb)
      (fun p a _ ha ↦ ?_) hx
    have hsm : eBC (1 ⊗ₜ[R] (p • a)) = p.map (awayIntToCycloBase L) • eBC (1 ⊗ₜ[R] a) := by
      apply Subtype.ext
      change (eBC (1 ⊗ₜ[R] (p • a)) : Y1FunctionField (CycloField L) L) =
        y1InvJPolyHomCyclo L h4 (p.map (awayIntToCycloBase L)) * (eBC (1 ⊗ₜ[R] a) : _)
      rw [heBC_one, heBC_one]
      change y1FunctionFieldCycloMap L h4 (y1InvJPolyHom L h4 p * a.1) = _
      rw [map_mul, y1FunctionFieldCycloMap_comp_y1InvJPolyHom]
    exact (congrArg (· ∈ Submodule.span D[X] (↑(s.image (fun x ↦ eBC (1 ⊗ₜ[R] x))) :
      Set (Y1InfRingCyclo L h4))) hsm).mpr (Submodule.smul_mem _ _ ha)

/-- `Y1InfRingCyclo L h4` is flat and finitely presented over `CycloBase L`. -/
theorem moduleFlat_y1InfRingCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    Module.Flat D (Y1InfRingCyclo L h4) ∧ Algebra.FinitePresentation D (Y1InfRingCyclo L h4) := by
  let _ : IsDomain (Y1CoordRing ℚ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (algebraMap ℚ ℂ) L h4
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  let _ : Algebra R[X] (Y1FunctionField ℚ L) := (y1InvJPolyHom L h4).toAlgebra
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra R (Y1InfRing L h4) :=
    ((algebraMap R[X] (Y1InfRing L h4)).comp Polynomial.C).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  have hfl_fp := moduleFlat_y1InfRing L h4
  have _ : Module.Flat R (Y1InfRing L h4) := hfl_fp.1
  have _ : Algebra.FinitePresentation R (Y1InfRing L h4) := hfl_fp.2
  have _ : Module.Flat D (D ⊗[R] Y1InfRing L h4) := inferInstance
  have _ : Algebra.FinitePresentation D (D ⊗[R] Y1InfRing L h4) := inferInstance
  let eBC := y1InfRingBaseChangeCycloEquiv L h4
  exact ⟨Module.Flat.of_linearEquiv eBC.symm.toLinearEquiv,
    Algebra.FinitePresentation.equiv eBC⟩

end CycloBaseChange

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
