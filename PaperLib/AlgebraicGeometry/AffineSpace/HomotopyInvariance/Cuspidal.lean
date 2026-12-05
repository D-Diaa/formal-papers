module

public import PaperLib.AlgebraicGeometry.AffineSpace.Basic
public import PaperLib.AlgebraicGeometry.Morphisms.SpreadingOut
public import PaperLib.RingTheory.DedekindDomain.ClassGroup.Picard
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import PaperLib.AlgebraicGeometry.Picard.Affine

/-!
# Cuspidal Failure of $\mathbb{A}^1$-Homotopy Invariance over $\mathbb{Q}[t^2, t^3]$

We construct a non-principal invertible fractional ideal
`Polynomial.cuspidalPlusIdeal` ($J_+ = A[X] \cdot (1 + X t) + A[X] \cdot t^2$) on
$A[X] = \mathbb{Q}[t^2, t^3][X]$ trivialized along $X \mapsto 0$
(`Polynomial.mapRingHom_evalRingHom_zero_cuspidalPicClass`), proving failure of
$\mathbb{A}^I$-homotopy invariance of both ring and scheme Picard groups over the non-normal
Noetherian integral cuspidal cubic curve $\mathrm{Spec}\,\mathbb{Q}[t^2, t^3]$.

## Main declarations

* `Polynomial.cuspidalPolyToFrac`, `Polynomial.injective_cuspidalPolyToFrac`
* `Polynomial.cuspidalPlusIdeal`, `Polynomial.cuspidalMinusIdeal`,
  `Polynomial.cuspidalPlusIdeal_mul_cuspidalMinusIdeal`, `Polynomial.cuspidalIdealUnit`,
  `Polynomial.cuspidalPicClass`, `Polynomial.ne_spanSingleton_cuspidalPlusIdeal`,
  `Polynomial.cuspidalPicClass_ne_one`, `Polynomial.mapRingHom_evalRingHom_zero_cuspidalPicClass`
* `CommRing.Pic.not_surjective_mapAlgebra_polynomial_cuspidalSubalgebra`,
  `CommRing.Pic.not_surjective_mapAlgebra_mvPolynomial_cuspidalSubalgebra`,
  `CommRing.Pic.not_surjective_mapAlgebra_mvPolynomial_pUnit_cuspidalSubalgebra`
* `AlgebraicGeometry.AffineSpace.not_surjective_pullbackHom_over_Spec_cuspidalSubalgebra`,
  `AlgebraicGeometry.AffineSpace.not_surjective_pullbackHom_over_pUnit_Spec_cuspidalSubalgebra`
-/

public section

open scoped Polynomial nonZeroDivisors TensorProduct
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.Morphisms
  (cuspidalSqGen cuspidalSqGen_ne_zero cuspidalCubeGen coe_cuspidalSqGen coe_cuspidalCubeGen
    cuspidalAwayAlgHom cuspidalAwayAlgHom_X)

namespace Polynomial
noncomputable section CuspidalPicard

private abbrev Cusp := Polynomial.cuspidalSubalgebra

private abbrev CuspFrac := FractionRing (Polynomial Cusp)

private def cuspRatToFrac : ℚ[X] →+* CuspFrac :=
  let _ : Algebra Cusp CuspFrac :=
    ((algebraMap (Polynomial Cusp) CuspFrac).comp Polynomial.C).toAlgebra
  have hsq : IsUnit (algebraMap Cusp CuspFrac cuspidalSqGen) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Cusp) CuspFrac)).mpr
      (Polynomial.C_ne_zero.mpr cuspidalSqGen_ne_zero)).isUnit
  (IsLocalization.Away.lift cuspidalSqGen hsq).comp cuspidalAwayAlgHom.toRingHom

private lemma cuspRatToFrac_coe (a : Cusp) :
    cuspRatToFrac (a : ℚ[X]) = algebraMap (Polynomial Cusp) CuspFrac (Polynomial.C a) := by
  let _ : Algebra Cusp CuspFrac :=
    ((algebraMap (Polynomial Cusp) CuspFrac).comp Polynomial.C).toAlgebra
  dsimp [cuspRatToFrac]
  have hc : cuspidalAwayAlgHom (a : ℚ[X]) =
      algebraMap Cusp (Localization.Away cuspidalSqGen) a :=
    cuspidalAwayAlgHom.commutes a
  rw [hc, IsLocalization.Away.lift_eq]; rfl

/-- Canonical embedding `ℚ[t][X] →+* FractionRing (cuspidalSubalgebra[X])` sending `t ↦ C(t³)/C(t²)`
and the outer indeterminate `X` to `X`. -/
def cuspidalPolyToFrac : ℚ[X][X] →+* FractionRing (Polynomial Polynomial.cuspidalSubalgebra) :=
  Polynomial.eval₂RingHom cuspRatToFrac (algebraMap (Polynomial Cusp) CuspFrac Polynomial.X)

@[simp, grind =] theorem cuspidalPolyToFrac_X : cuspidalPolyToFrac Polynomial.X =
    algebraMap (Polynomial Polynomial.cuspidalSubalgebra)
      (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) Polynomial.X :=
  Polynomial.eval₂_X _ _

/-- `cuspidalPolyToFrac` sends the inner cuspidal parameter `C X` (`t ∈ ℚ[t] ⊆ ℚ[t][X]`) to
`C(t³) * C(t²)⁻¹` in `FractionRing (cuspidalSubalgebra[X])`. -/
@[simp, grind =] theorem cuspidalPolyToFrac_C_X :
    cuspidalPolyToFrac (Polynomial.C Polynomial.X) =
      algebraMap (Polynomial Polynomial.cuspidalSubalgebra)
          (FractionRing (Polynomial Polynomial.cuspidalSubalgebra))
          (Polynomial.C cuspidalCubeGen) *
        (algebraMap (Polynomial Polynomial.cuspidalSubalgebra)
          (FractionRing (Polynomial Polynomial.cuspidalSubalgebra))
          (Polynomial.C cuspidalSqGen))⁻¹ := by
  let _ : Algebra Cusp CuspFrac :=
    ((algebraMap (Polynomial Cusp) CuspFrac).comp Polynomial.C).toAlgebra
  have hsq : IsUnit (algebraMap Cusp CuspFrac cuspidalSqGen) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Cusp) CuspFrac)).mpr
      (Polynomial.C_ne_zero.mpr cuspidalSqGen_ne_zero)).isUnit
  rw [cuspidalPolyToFrac, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  dsimp [cuspRatToFrac]
  rw [cuspidalAwayAlgHom_X, map_mul, IsLocalization.Away.lift_eq]
  congr 1
  refine mul_left_cancel₀ hsq.ne_zero ?_
  have hinv := congrArg (IsLocalization.Away.lift cuspidalSqGen hsq)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away cuspidalSqGen) cuspidalSqGen)
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at hinv
  exact hinv.trans (mul_inv_cancel₀ hsq.ne_zero).symm

@[simp, grind =] theorem cuspidalPolyToFrac_map_subalgebra
    (p : Polynomial Polynomial.cuspidalSubalgebra) :
    cuspidalPolyToFrac (p.map (↑Polynomial.cuspidalSubalgebra.val)) =
      algebraMap (Polynomial Polynomial.cuspidalSubalgebra)
        (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, cuspidalPolyToFrac, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_monomial]
    change cuspRatToFrac (a : ℚ[X]) * _ = _
    rw [cuspRatToFrac_coe, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma finset_sum_coeff_apply {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ih]

private lemma lift_cuspidal_poly {Q : ℚ[X][X]} (hQ : ∀ k, Q.coeff k ∈ Cusp) :
    ∃ p : Polynomial Cusp, p.map (↑Cusp.val) = Q ∧ (∀ k, (p.coeff k : ℚ[X]) = Q.coeff k) ∧
      algebraMap (Polynomial Cusp) CuspFrac p = cuspidalPolyToFrac Q := by
  let p : Polynomial Cusp := ∑ k ∈ Q.support, Polynomial.monomial k ⟨Q.coeff k, hQ k⟩
  have hcoeff (k : ℕ) : (p.coeff k : ℚ[X]) = Q.coeff k := by
    dsimp only [p]; rw [finset_sum_coeff_apply]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
    by_cases hk : k ∈ Q.support
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte, ZeroMemClass.coe_zero, Polynomial.notMem_support_iff.mp hk]
  have hmap : p.map (↑Cusp.val) = Q :=
    AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ (Polynomial.coeff_map _ _).trans (hcoeff k)
  exact ⟨p, hmap, hcoeff,
    (cuspidalPolyToFrac_map_subalgebra p).symm.trans (congrArg cuspidalPolyToFrac hmap)⟩

private lemma mul_X_sq_mem_cusp (f : ℚ[X]) : f * Polynomial.X ^ 2 ∈ Cusp := by
  rw [f.as_sum_support_C_mul_X_pow, Finset.sum_mul]; refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [show Polynomial.C (f.coeff i) * Polynomial.X ^ i * Polynomial.X ^ 2 =
    Polynomial.C (f.coeff i) * Polynomial.X ^ (i + 2) by ring]
  exact Cusp.mul_mem (Cusp.algebraMap_mem _) (Polynomial.X_pow_mem_cuspidalSubalgebra (by omega))

/-- `cuspidalPolyToFrac : ℚ[t][X] →+* FractionRing (cuspidalSubalgebra[X])` is injective. -/
theorem injective_cuspidalPolyToFrac : Function.Injective cuspidalPolyToFrac := by
  rw [injective_iff_map_eq_zero]; intro P hP
  obtain ⟨q, hq_map, hq_coeff, -⟩ := lift_cuspidal_poly (Q := P * Polynomial.C (Polynomial.X ^ 2))
    fun k ↦ by rw [Polynomial.coeff_mul_C]; exact mul_X_sq_mem_cusp (P.coeff k)
  have hq0 : q = 0 := IsFractionRing.injective (Polynomial Cusp) CuspFrac <| by
    rw [← cuspidalPolyToFrac_map_subalgebra, hq_map, map_mul, hP, zero_mul, map_zero]
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
  rw [Polynomial.coeff_zero]; have hcn := hq_coeff n
  rw [hq0, Polynomial.coeff_zero, ZeroMemClass.coe_zero, Polynomial.coeff_mul_C] at hcn
  exact (mul_eq_zero.mp hcn.symm).resolve_right (pow_ne_zero 2 Polynomial.X_ne_zero)

private abbrev u₁_poly : ℚ[X][X] := 1 + Polynomial.C Polynomial.X * Polynomial.X

private abbrev u₂_poly : ℚ[X][X] := Polynomial.C (Polynomial.X ^ 2)

private abbrev w₁_poly : ℚ[X][X] := 1 - Polynomial.C Polynomial.X * Polynomial.X

private def v₁_poly : ℚ[X][X] :=
  w₁_poly + Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.X ^ 2 * u₂_poly

private def v₂_poly : ℚ[X][X] :=
  Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.X ^ 2 * w₁_poly

/-- The fractional ideal $J_+ = A[X] \cdot (1 + X t) + A[X] \cdot t^2$ of $A[X]$ in
$\mathrm{Frac}(A[X])$, where $A = \mathbb{Q}[t^2, t^3]$. -/
def cuspidalPlusIdeal : FractionalIdeal (R := Polynomial Polynomial.cuspidalSubalgebra)
    Polynomial.cuspidalSubalgebra[X]⁰ (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) :=
  FractionalIdeal.spanFinset (Polynomial Cusp) {true, false} fun b ↦
    if b then cuspidalPolyToFrac (1 + Polynomial.C Polynomial.X * Polynomial.X)
    else cuspidalPolyToFrac (Polynomial.C (Polynomial.X ^ 2))

/-- Explicit definition of `Polynomial.cuspidalPlusIdeal`. -/
theorem cuspidalPlusIdeal_def : cuspidalPlusIdeal =
    FractionalIdeal.spanFinset (Polynomial Polynomial.cuspidalSubalgebra) {true, false} fun b ↦
      if b then cuspidalPolyToFrac (1 + Polynomial.C Polynomial.X * Polynomial.X)
      else cuspidalPolyToFrac (Polynomial.C (Polynomial.X ^ 2)) := by rfl

/-- The inverse fractional ideal $J_- = A[X] \cdot (1 - X t) + A[X] \cdot t^2$ of $A[X]$. -/
def cuspidalMinusIdeal : FractionalIdeal (R := Polynomial Polynomial.cuspidalSubalgebra)
    Polynomial.cuspidalSubalgebra[X]⁰ (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) :=
  FractionalIdeal.spanFinset (Polynomial Cusp) {true, false} fun b ↦
    if b then cuspidalPolyToFrac (1 - Polynomial.C Polynomial.X * Polynomial.X)
    else cuspidalPolyToFrac (Polynomial.C (Polynomial.X ^ 2))

/-- Explicit definition of `Polynomial.cuspidalMinusIdeal`. -/
theorem cuspidalMinusIdeal_def : cuspidalMinusIdeal =
    FractionalIdeal.spanFinset (Polynomial Polynomial.cuspidalSubalgebra) {true, false} fun b ↦
      if b then cuspidalPolyToFrac (1 - Polynomial.C Polynomial.X * Polynomial.X)
      else cuspidalPolyToFrac (Polynomial.C (Polynomial.X ^ 2)) := by rfl

@[simp, grind =] theorem coe_cuspidalPlusIdeal :
    (cuspidalPlusIdeal : Submodule (Polynomial Polynomial.cuspidalSubalgebra)
      (FractionRing (Polynomial Polynomial.cuspidalSubalgebra))) =
      Submodule.span (Polynomial Polynomial.cuspidalSubalgebra)
        {cuspidalPolyToFrac (1 + Polynomial.C Polynomial.X * Polynomial.X),
          cuspidalPolyToFrac (Polynomial.C (Polynomial.X ^ 2))} := by
  rw [cuspidalPlusIdeal_def, FractionalIdeal.coeToSubmodule_spanFinset]; congr 1; ext x; simp

@[simp, grind =] theorem coe_cuspidalMinusIdeal :
    (cuspidalMinusIdeal : Submodule (Polynomial Polynomial.cuspidalSubalgebra)
      (FractionRing (Polynomial Polynomial.cuspidalSubalgebra))) =
      Submodule.span (Polynomial Polynomial.cuspidalSubalgebra)
        {cuspidalPolyToFrac (1 - Polynomial.C Polynomial.X * Polynomial.X),
          cuspidalPolyToFrac (Polynomial.C (Polynomial.X ^ 2))} := by
  rw [cuspidalMinusIdeal_def, FractionalIdeal.coeToSubmodule_spanFinset]; congr 1; ext x; simp

private lemma coe_cuspidalPlusIdeal' : (cuspidalPlusIdeal : Submodule (Polynomial Cusp) CuspFrac) =
    Submodule.span (Polynomial Cusp) {cuspidalPolyToFrac u₁_poly, cuspidalPolyToFrac u₂_poly} :=
  coe_cuspidalPlusIdeal

private lemma coe_cuspidalMinusIdeal' :
    (cuspidalMinusIdeal : Submodule (Polynomial Cusp) CuspFrac) =
      Submodule.span (Polynomial Cusp) {cuspidalPolyToFrac w₁_poly, cuspidalPolyToFrac u₂_poly} :=
  coe_cuspidalMinusIdeal

private lemma mem_cusp_C {f : ℚ[X]} (hf : f ∈ Cusp) (k : ℕ) :
    (Polynomial.C f : ℚ[X][X]).coeff k ∈ Cusp := by rw [Polynomial.coeff_C]; split_ifs <;> simp [hf]

private lemma mem_cusp_C_mul_X_pow {f : ℚ[X]} (hf : f ∈ Cusp) (m k : ℕ) :
    (Polynomial.C f * Polynomial.X ^ m : ℚ[X][X]).coeff k ∈ Cusp := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> simp [hf]

private lemma mem_range_algebraMap_cuspFrac {Q : ℚ[X][X]} (hQ : ∀ k, Q.coeff k ∈ Cusp) :
    cuspidalPolyToFrac Q ∈ Set.range (algebraMap (Polynomial Cusp) CuspFrac) := by
  obtain ⟨p, -, -, hp⟩ := lift_cuspidal_poly hQ; exact ⟨p, hp⟩

/-- Exact invertibility identity $J_+ \cdot J_- = A[X]$ for `cuspidalPlusIdeal` and
`cuspidalMinusIdeal`. -/
theorem cuspidalPlusIdeal_mul_cuspidalMinusIdeal : cuspidalPlusIdeal * cuspidalMinusIdeal = 1 := by
  apply FractionalIdeal.coeToSubmodule_injective
  change ((cuspidalPlusIdeal * cuspidalMinusIdeal :
    FractionalIdeal (R := Polynomial Cusp) Cusp[X]⁰ CuspFrac) :
      Submodule (Polynomial Cusp) CuspFrac) =
    ((1 : FractionalIdeal (R := Polynomial Cusp) Cusp[X]⁰ CuspFrac) :
      Submodule (Polynomial Cusp) CuspFrac)
  rw [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_one,
    coe_cuspidalPlusIdeal',
    coe_cuspidalMinusIdeal']
  apply le_antisymm
  · rw [Submodule.span_mul_span, Submodule.span_le, Submodule.one_eq_range]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x * y ∈ Set.range (algebraMap (Polynomial Cusp) CuspFrac)
    have hX (m : ℕ) (hm : m ≠ 1) : (Polynomial.X ^ m : ℚ[X]) ∈ Cusp :=
      Polynomial.X_pow_mem_cuspidalSubalgebra hm
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · rw [← map_mul]; refine mem_range_algebraMap_cuspFrac fun k ↦ ?_
        rw [show u₁_poly * w₁_poly =
          Polynomial.C 1 - Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 by
            dsimp [u₁_poly, w₁_poly]; simp only [map_one, map_pow]; ring, Polynomial.coeff_sub]
        exact Cusp.sub_mem (mem_cusp_C Cusp.one_mem k) (mem_cusp_C_mul_X_pow (hX 2 (by decide)) 2 k)
      · rw [Set.mem_singleton_iff.mp hy', ← map_mul]
        refine mem_range_algebraMap_cuspFrac fun k ↦ ?_
        rw [show u₁_poly * u₂_poly =
          Polynomial.C (Polynomial.X ^ 2) + Polynomial.C (Polynomial.X ^ 3) * Polynomial.X ^ 1 by
            dsimp [u₁_poly, u₂_poly]; simp only [map_pow, pow_one]; ring, Polynomial.coeff_add]
        exact Cusp.add_mem (mem_cusp_C (hX 2 (by decide)) k)
          (mem_cusp_C_mul_X_pow (hX 3 (by decide)) 1 k)
    · rw [Set.mem_singleton_iff.mp hx']
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · rw [← map_mul]; refine mem_range_algebraMap_cuspFrac fun k ↦ ?_
        rw [show u₂_poly * w₁_poly =
          Polynomial.C (Polynomial.X ^ 2) - Polynomial.C (Polynomial.X ^ 3) * Polynomial.X ^ 1 by
            dsimp [w₁_poly, u₂_poly]; simp only [map_pow, pow_one]; ring, Polynomial.coeff_sub]
        exact Cusp.sub_mem (mem_cusp_C (hX 2 (by decide)) k)
          (mem_cusp_C_mul_X_pow (hX 3 (by decide)) 1 k)
      · rw [Set.mem_singleton_iff.mp hy', ← map_mul]
        refine mem_range_algebraMap_cuspFrac fun k ↦ ?_
        rw [show u₂_poly * u₂_poly = Polynomial.C (Polynomial.X ^ 4) by
          dsimp [u₂_poly]; simp only [map_pow]; ring]
        exact mem_cusp_C (hX 4 (by decide)) k
  · rw [Submodule.one_le]
    obtain ⟨cHalf, -, -, hcHalf_alg⟩ := lift_cuspidal_poly
      (Q := Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.X ^ 2)
      (mem_cusp_C_mul_X_pow (by simp) 2)
    have hv₁_mem : cuspidalPolyToFrac v₁_poly ∈ Submodule.span (Polynomial Cusp)
        {cuspidalPolyToFrac w₁_poly, cuspidalPolyToFrac u₂_poly} := by
      dsimp [v₁_poly]; rw [map_add, map_mul, ← hcHalf_alg, ← Algebra.smul_def]
      exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.smul_mem _ cHalf (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hv₂_mem : cuspidalPolyToFrac v₂_poly ∈ Submodule.span (Polynomial Cusp)
        {cuspidalPolyToFrac w₁_poly, cuspidalPolyToFrac u₂_poly} := by
      dsimp [v₂_poly]; rw [map_mul, ← hcHalf_alg, ← Algebra.smul_def]
      exact Submodule.smul_mem _ cHalf (Submodule.subset_span (Set.mem_insert _ _))
    have hid : u₁_poly * v₁_poly + u₂_poly * v₂_poly = 1 := by
      dsimp [u₁_poly, u₂_poly, w₁_poly, v₁_poly, v₂_poly]
      have hhalf : Polynomial.C (Polynomial.C (1 / 2 : ℚ)) +
          Polynomial.C (Polynomial.C (1 / 2 : ℚ)) = (1 : ℚ[X][X]) := by
        rw [← map_add, ← map_add]; norm_num
      simp only [map_pow]
      linear_combination Polynomial.C Polynomial.X ^ 2 * Polynomial.X ^ 2 * hhalf
    rw [show (1 : CuspFrac) = cuspidalPolyToFrac u₁_poly * cuspidalPolyToFrac v₁_poly +
      cuspidalPolyToFrac u₂_poly * cuspidalPolyToFrac v₂_poly by
        rw [← map_mul, ← map_mul, ← map_add, hid, map_one]]
    exact add_mem (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert _ _)) hv₁_mem)
      (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) hv₂_mem)

/-- `cuspidalPlusIdeal` bundled as an invertible fractional ideal of `cuspidalSubalgebra[X]`. -/
def cuspidalIdealUnit : (FractionalIdeal (R := Polynomial Polynomial.cuspidalSubalgebra)
    Polynomial.cuspidalSubalgebra[X]⁰
    (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)))ˣ :=
  Units.mkOfMulEqOne cuspidalPlusIdeal cuspidalMinusIdeal cuspidalPlusIdeal_mul_cuspidalMinusIdeal

/-- Explicit definition of `Polynomial.cuspidalIdealUnit`. -/
theorem cuspidalIdealUnit_def : cuspidalIdealUnit = Units.mkOfMulEqOne cuspidalPlusIdeal
    cuspidalMinusIdeal cuspidalPlusIdeal_mul_cuspidalMinusIdeal := by rfl

@[simp, grind =] theorem val_cuspidalIdealUnit :
    (cuspidalIdealUnit : FractionalIdeal (R := Polynomial Polynomial.cuspidalSubalgebra)
      Polynomial.cuspidalSubalgebra[X]⁰
      (FractionRing (Polynomial Polynomial.cuspidalSubalgebra))) = cuspidalPlusIdeal := by rfl

/-- The Picard class $[J_+] \in \mathrm{Pic}(\mathbb{Q}[t^2, t^3][X])$ of `cuspidalPlusIdeal`. -/
def cuspidalPicClass : CommRing.Pic (Polynomial Polynomial.cuspidalSubalgebra) :=
  ClassGroup.equivPic (Polynomial Polynomial.cuspidalSubalgebra)
    (ClassGroup.mk (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) cuspidalIdealUnit)

/-- Explicit definition of `Polynomial.cuspidalPicClass`. -/
theorem cuspidalPicClass_def : cuspidalPicClass =
    ClassGroup.equivPic (Polynomial Polynomial.cuspidalSubalgebra)
      (ClassGroup.mk (FractionRing (Polynomial Polynomial.cuspidalSubalgebra))
        cuspidalIdealUnit) := by rfl

/-- Preimage of `cuspidalPicClass` under `ClassGroup.equivPic`. -/
theorem equivPic_symm_cuspidalPicClass :
    (ClassGroup.equivPic (Polynomial Polynomial.cuspidalSubalgebra)).symm cuspidalPicClass =
      ClassGroup.mk (FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) cuspidalIdealUnit :=
  (ClassGroup.equivPic (Polynomial Polynomial.cuspidalSubalgebra)).symm_apply_apply _

private lemma coe_principal_cusp (u : CuspFracˣ) :
    (toPrincipalIdeal (Polynomial Cusp) CuspFrac u :
      FractionalIdeal (R := Polynomial Cusp) Cusp[X]⁰ CuspFrac) =
      FractionalIdeal.spanSingleton (R := Polynomial Cusp) Cusp[X]⁰ (u : CuspFrac) :=
  coe_toPrincipalIdeal u

/-- The fractional ideal `cuspidalPlusIdeal` ($J_+ = A[X](1 + X t) + A[X] t^2$) is not principal
over $A[X] = \mathbb{Q}[t^2, t^3][X]$. -/
theorem ne_spanSingleton_cuspidalPlusIdeal
    (h : FractionRing (Polynomial Polynomial.cuspidalSubalgebra)) :
    FractionalIdeal.spanSingleton (R := Polynomial Polynomial.cuspidalSubalgebra)
      Polynomial.cuspidalSubalgebra[X]⁰ h ≠ cuspidalPlusIdeal := by
  intro hspan
  have hh0 : h ≠ 0 := fun h0 ↦ by
    have h01 := cuspidalPlusIdeal_mul_cuspidalMinusIdeal
    have hsp0 : FractionalIdeal.spanSingleton (R := Polynomial Cusp) Cusp[X]⁰ (0 : CuspFrac) = 0 :=
      FractionalIdeal.coeToSubmodule_injective (by simp)
    rw [← hspan, h0, hsp0, zero_mul] at h01; exact zero_ne_one h01
  let u : CuspFracˣ := Units.mk0 h hh0
  have hu_span := (coe_principal_cusp u).trans hspan
  have hu_unit : toPrincipalIdeal (Polynomial Cusp) CuspFrac u = cuspidalIdealUnit :=
    Units.ext hu_span
  have hspan_inv : (toPrincipalIdeal (Polynomial Cusp) CuspFrac u⁻¹ :
      FractionalIdeal (R := Polynomial Cusp) Cusp[X]⁰ CuspFrac) = cuspidalMinusIdeal :=
    congrArg Units.val (show toPrincipalIdeal (Polynomial Cusp) CuspFrac u⁻¹ =
      cuspidalIdealUnit⁻¹ by rw [map_inv, hu_unit])
  have hh_mem : (u : CuspFrac) ∈ Submodule.span (Polynomial Cusp)
      {cuspidalPolyToFrac u₁_poly, cuspidalPolyToFrac u₂_poly} := by
    rw [← coe_cuspidalPlusIdeal', ← hspan, FractionalIdeal.coeToSubmodule_spanSingleton]
    exact Submodule.subset_span rfl
  have hinv_mem : ((u⁻¹ : CuspFracˣ) : CuspFrac) ∈ Submodule.span (Polynomial Cusp)
      {cuspidalPolyToFrac w₁_poly, cuspidalPolyToFrac u₂_poly} := by
    rw [← coe_cuspidalMinusIdeal', ← hspan_inv, coe_principal_cusp u⁻¹,
      FractionalIdeal.coeToSubmodule_spanSingleton]; exact Submodule.subset_span rfl
  obtain ⟨r₁, r₂, hr_plus⟩ := Submodule.mem_span_pair.mp hh_mem
  obtain ⟨s₁, s₂, hs_minus⟩ := Submodule.mem_span_pair.mp hinv_mem
  let P : ℚ[X][X] := r₁.map (↑Cusp.val) * u₁_poly + r₂.map (↑Cusp.val) * u₂_poly
  let Q : ℚ[X][X] := s₁.map (↑Cusp.val) * w₁_poly + s₂.map (↑Cusp.val) * u₂_poly
  have hP : cuspidalPolyToFrac P = u := by
    change cuspidalPolyToFrac (r₁.map (↑Polynomial.cuspidalSubalgebra.val) * u₁_poly +
      r₂.map (↑Polynomial.cuspidalSubalgebra.val) * u₂_poly) = u
    rw [map_add, map_mul, map_mul, cuspidalPolyToFrac_map_subalgebra,
      cuspidalPolyToFrac_map_subalgebra, ← Algebra.smul_def, ← Algebra.smul_def, hr_plus]
  have hQ : cuspidalPolyToFrac Q = ↑u⁻¹ := by
    change cuspidalPolyToFrac (s₁.map (↑Polynomial.cuspidalSubalgebra.val) * w₁_poly +
      s₂.map (↑Polynomial.cuspidalSubalgebra.val) * u₂_poly) = ↑u⁻¹
    rw [map_add, map_mul, map_mul, cuspidalPolyToFrac_map_subalgebra,
      cuspidalPolyToFrac_map_subalgebra, ← Algebra.smul_def, ← Algebra.smul_def, hs_minus]
  have hPQ : P * Q = 1 :=
    injective_cuspidalPolyToFrac (by rw [map_mul, hP, hQ, Units.mul_inv, map_one])
  obtain ⟨p₀, hp₀_unit, hp₀_eq⟩ := Polynomial.isUnit_iff.mp (.of_mul_eq_one Q hPQ)
  obtain ⟨q₀, -, hq₀_eq⟩ := Polynomial.isUnit_iff.mp hp₀_unit
  have h_alg : (u : CuspFrac) = algebraMap (Polynomial Cusp) CuspFrac
      (Polynomial.C (algebraMap ℚ Cusp q₀)) := by
    rw [← hP, ← hp₀_eq, ← hq₀_eq]
    have hmap_C : (Polynomial.C (algebraMap ℚ Cusp q₀)).map
        (↑Polynomial.cuspidalSubalgebra.val) = Polynomial.C (Polynomial.C q₀) := by
      rw [Polynomial.map_C]; rfl
    rw [← hmap_C]; exact cuspidalPolyToFrac_map_subalgebra (Polynomial.C (algebraMap ℚ Cusp q₀))
  have hu₁_span : cuspidalPolyToFrac u₁_poly ∈
      ((toPrincipalIdeal (Polynomial Cusp) CuspFrac u :
        FractionalIdeal (R := Polynomial Cusp) Cusp[X]⁰ CuspFrac) :
        Submodule (Polynomial Cusp) CuspFrac) := by
    rw [hu_span, coe_cuspidalPlusIdeal']; exact Submodule.subset_span (Set.mem_insert _ _)
  rw [coe_principal_cusp u, FractionalIdeal.coeToSubmodule_spanSingleton] at hu₁_span
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu₁_span
  have hcoeff1 := congrArg (fun F : ℚ[X][X] ↦ F.coeff 1) <| injective_cuspidalPolyToFrac
    (a₁ := ((r * Polynomial.C (algebraMap ℚ Cusp q₀)).map
      (↑Polynomial.cuspidalSubalgebra.val))) (a₂ := u₁_poly) <| by
      rw [cuspidalPolyToFrac_map_subalgebra, map_mul, ← h_alg, ← Algebra.smul_def, hr]
  have hu₁_c1 : u₁_poly.coeff 1 = Polynomial.X := by
    dsimp only [u₁_poly]; rw [Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, zero_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one]
  rw [Polynomial.coeff_map, hu₁_c1] at hcoeff1
  exact Polynomial.X_notMem_cuspidalSubalgebra (hcoeff1 ▸ ((r * _).coeff 1).2)

/-- `cuspidalPicClass ≠ 1` in `CommRing.Pic (Polynomial cuspidalSubalgebra)`. -/
theorem cuspidalPicClass_ne_one : cuspidalPicClass ≠ 1 := by
  intro h1
  have hmem_ker : cuspidalIdealUnit ∈ (ClassGroup.mk (R := Polynomial Cusp) CuspFrac).ker :=
    MonoidHom.mem_ker.mpr
      ((ClassGroup.equivPic (Polynomial Cusp)).injective (h1.trans (map_one _).symm))
  rw [PaperLib.ClassGroup.ker_mk] at hmem_ker; obtain ⟨u, hu⟩ := hmem_ker
  exact ne_spanSingleton_cuspidalPlusIdeal (u : CuspFrac)
    ((coe_principal_cusp u).symm.trans (congrArg Units.val hu))

private lemma exists_u1_v1_lift : ∃ q₁ : Polynomial Cusp, q₁.eval 0 = 1 ∧
    algebraMap (Polynomial Cusp) CuspFrac q₁ =
      cuspidalPolyToFrac u₁_poly * cuspidalPolyToFrac v₁_poly := by
  have hX (m : ℕ) (hm : m ≠ 1) : (Polynomial.X ^ m : ℚ[X]) ∈ Cusp :=
    Polynomial.X_pow_mem_cuspidalSubalgebra hm
  obtain ⟨q₁, -, hq₁_coeff, hq₁_alg⟩ := lift_cuspidal_poly (Q := u₁_poly * v₁_poly) fun k ↦ by
    have hhalf : (1 : ℚ[X][X]) - Polynomial.C (Polynomial.C (1 / 2 : ℚ)) =
        Polynomial.C (Polynomial.C (1 / 2 : ℚ)) := by
      rw [← map_one Polynomial.C, ← map_one Polynomial.C, ← map_sub, ← map_sub]; norm_num
    rw [show u₁_poly * v₁_poly = Polynomial.C 1 -
        Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3) * Polynomial.X ^ 3 by
      dsimp [u₁_poly, v₁_poly, w₁_poly, u₂_poly]; simp only [map_one, map_mul, map_pow]
      linear_combination -Polynomial.C Polynomial.X ^ 2 * Polynomial.X ^ 2 * hhalf,
      Polynomial.coeff_add, Polynomial.coeff_sub]
    exact Cusp.add_mem (Cusp.sub_mem (mem_cusp_C Cusp.one_mem k)
        (mem_cusp_C_mul_X_pow (Cusp.mul_mem (by simp) (hX 2 (by decide))) 2 k))
      (mem_cusp_C_mul_X_pow (Cusp.mul_mem (by simp) (hX 3 (by decide))) 3 k)
  refine ⟨q₁, ?_, hq₁_alg.trans (map_mul _ _ _)⟩
  rw [← Polynomial.coeff_zero_eq_eval_zero]; apply Subtype.ext; rw [hq₁_coeff 0]
  dsimp [u₁_poly, v₁_poly, w₁_poly, u₂_poly]; rw [Polynomial.mul_coeff_zero]; simp

private lemma exists_u2_v1_lift : ∃ q₂ : Polynomial Cusp, q₂.eval 0 = cuspidalSqGen ∧
    algebraMap (Polynomial Cusp) CuspFrac q₂ =
      cuspidalPolyToFrac u₂_poly * cuspidalPolyToFrac v₁_poly := by
  have hX (m : ℕ) (hm : m ≠ 1) : (Polynomial.X ^ m : ℚ[X]) ∈ Cusp :=
    Polynomial.X_pow_mem_cuspidalSubalgebra hm
  obtain ⟨q₂, -, hq₂_coeff, hq₂_alg⟩ := lift_cuspidal_poly (Q := u₂_poly * v₁_poly) fun k ↦ by
    rw [show u₂_poly * v₁_poly = Polynomial.C (Polynomial.X ^ 2) -
        Polynomial.C (Polynomial.X ^ 3) * Polynomial.X ^ 1 +
        Polynomial.C (Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 4) * Polynomial.X ^ 2 by
      dsimp [u₂_poly, v₁_poly, w₁_poly]; simp only [map_mul, map_pow, pow_one]; ring,
      Polynomial.coeff_add, Polynomial.coeff_sub]
    exact Cusp.add_mem (Cusp.sub_mem (mem_cusp_C (hX 2 (by decide)) k)
        (mem_cusp_C_mul_X_pow (hX 3 (by decide)) 1 k))
      (mem_cusp_C_mul_X_pow (Cusp.mul_mem (by simp) (hX 4 (by decide))) 2 k)
  refine ⟨q₂, ?_, hq₂_alg.trans (map_mul _ _ _)⟩
  rw [← Polynomial.coeff_zero_eq_eval_zero]; apply Subtype.ext; rw [hq₂_coeff 0]
  dsimp [u₂_poly, v₁_poly, w₁_poly]; rw [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]; simp

private lemma cuspidalPlus_gen_relation :
    cuspidalPolyToFrac u₂_poly + algebraMap (Polynomial Cusp) CuspFrac Polynomial.X *
        (algebraMap (Polynomial Cusp) CuspFrac (Polynomial.C cuspidalCubeGen) *
          cuspidalPolyToFrac u₁_poly) =
      algebraMap (Polynomial Cusp) CuspFrac (Polynomial.C cuspidalSqGen) *
        cuspidalPolyToFrac u₁_poly +
        algebraMap (Polynomial Cusp) CuspFrac Polynomial.X *
          (algebraMap (Polynomial Cusp) CuspFrac
            (Polynomial.C cuspidalSqGen * Polynomial.X) *
            cuspidalPolyToFrac u₂_poly) := by
  simp only [← cuspidalPolyToFrac_map_subalgebra, ← map_mul, ← map_add]; congr 1
  have hC2 : (Polynomial.C cuspidalSqGen).map
      (↑Polynomial.cuspidalSubalgebra.val : ↥Polynomial.cuspidalSubalgebra →+* ℚ[X]) =
      Polynomial.C (Polynomial.X ^ 2) := by
    rw [Polynomial.map_C]; exact congrArg Polynomial.C coe_cuspidalSqGen
  have hC3 : (Polynomial.C cuspidalCubeGen).map
      (↑Polynomial.cuspidalSubalgebra.val : ↥Polynomial.cuspidalSubalgebra →+* ℚ[X]) =
      Polynomial.C (Polynomial.X ^ 3) := by
    rw [Polynomial.map_C]; exact congrArg Polynomial.C coe_cuspidalCubeGen
  rw [Polynomial.map_X, Polynomial.map_mul, hC2, hC3, Polynomial.map_X]; simp only [map_pow]; ring

private lemma linearEquiv_tensorProduct_of_pair {R A K : Type*} [CommRing R] [CommRing A]
    [CommRing K] [Algebra R A] [Algebra R K] (f : R →+* A) (hf : f = algebraMap R A)
    (N : Submodule R K) (pMap : N →ₗ[R] R) (u₁ u₂ z₁ z₂ : N) (r₀ c₂ : R) (a₂ : A)
    (hr₀ : f r₀ = 0) (hc₂ : f c₂ = a₂)
    (hspan : ∀ y : N, ∃ r₁ r₂ : R, y = r₁ • u₁ + r₂ • u₂)
    (hp₁ : f (pMap u₁) = 1) (hp₂ : f (pMap u₂) = a₂)
    (hadd : u₂ + r₀ • z₁ = c₂ • u₁ + r₀ • z₂) : Nonempty (TensorProduct R A N ≃ₗ[A] A) := by
  have htmul_smul (r : R) (z : N) : (1 : A) ⊗ₜ[R] (r • z) = f r ⊗ₜ[R] z := by
    rw [← TensorProduct.smul_tmul, hf, Algebra.smul_def, mul_one]
  have hrel : (1 : A) ⊗ₜ[R] u₂ = a₂ ⊗ₜ[R] u₁ := by
    have h := congrArg ((1 : A) ⊗ₜ[R] ·) hadd
    rwa [TensorProduct.tmul_add, TensorProduct.tmul_add, htmul_smul, htmul_smul, htmul_smul,
      hr₀, hc₂, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero, add_zero] at h
  let evp : N →ₗ[R] A :=
    { toFun := fun y ↦ f (pMap y), map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r y ↦ by
        rw [RingHom.id_apply, map_smul, smul_eq_mul, map_mul, hf, Algebra.smul_def] }
  let Φ : TensorProduct R A N →ₗ[A] A := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦ a • evp, map_add' := fun a b ↦ add_smul a b evp
      map_smul' := fun a b ↦ by rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
  let Ψ : A →ₗ[A] TensorProduct R A N :=
    { toFun := fun a ↦ a ⊗ₜ[R] u₁, map_add' := fun a b ↦ TensorProduct.add_tmul a b u₁
      map_smul' := fun a b ↦ by
        rw [RingHom.id_apply, smul_eq_mul]; exact TensorProduct.smul_tmul' a b u₁ }
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ
    (LinearMap.ext fun a ↦ by change a * f (pMap u₁) = a; rw [hp₁, mul_one])
    (LinearMap.ext fun t ↦ TensorProduct.inductionOn t (fun a y ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_))⟩
  · have h1 : a ⊗ₜ[R] y = a • ((1 : A) ⊗ₜ[R] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1, map_smul, map_smul]; congr 1
    obtain ⟨r₁, r₂, rfl⟩ := hspan y
    rw [TensorProduct.tmul_add, map_add, map_add, htmul_smul, htmul_smul]
    change (f r₁ * f (pMap u₁)) ⊗ₜ[R] u₁ + (f r₂ * f (pMap u₂)) ⊗ₜ[R] u₁ = _
    rw [hp₁, hp₂, mul_one]; congr 1
    calc (f r₂ * a₂) ⊗ₜ[R] u₁
        = f r₂ • (a₂ ⊗ₜ[R] u₁) := by rw [TensorProduct.smul_tmul', smul_eq_mul]
      _ = f r₂ • ((1 : A) ⊗ₜ[R] u₂) := by rw [hrel]
      _ = f r₂ ⊗ₜ[R] u₂ := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [LinearMap.comp_apply, map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂

/-- Specializing `cuspidalPicClass` along evaluation at `X = 0` yields the trivial Picard class in
`CommRing.Pic cuspidalSubalgebra`. -/
@[simp, grind =] theorem mapRingHom_evalRingHom_zero_cuspidalPicClass :
    CommRing.Pic.mapRingHom (Polynomial.evalRingHom (0 : Polynomial.cuspidalSubalgebra))
      cuspidalPicClass = 1 := by
  rw [cuspidalPicClass_def, PaperLib.ClassGroup.equivPic_mk]
  let M := (cuspidalIdealUnit : FractionalIdeal (R := Polynomial Cusp) Cusp[X]⁰ CuspFrac)
  let N := (cuspidalPlusIdeal : Submodule (Polynomial Cusp) CuspFrac)
  obtain ⟨cHalf, -, -, hcHalf_alg⟩ := lift_cuspidal_poly
    (Q := Polynomial.C (Polynomial.C (1 / 2 : ℚ)) * Polynomial.X ^ 2)
    (mem_cusp_C_mul_X_pow (by simp) 2)
  have hv₁_mem : cuspidalPolyToFrac v₁_poly ∈
      (cuspidalMinusIdeal : Submodule (Polynomial Cusp) CuspFrac) := by
    rw [coe_cuspidalMinusIdeal']; dsimp [v₁_poly]
    rw [map_add, map_mul, ← hcHalf_alg, ← Algebra.smul_def]
    exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.smul_mem _ cHalf (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hmul_one : N * (cuspidalMinusIdeal : Submodule (Polynomial Cusp) CuspFrac) = 1 := by
    rw [← FractionalIdeal.coeToSubmodule_mul, cuspidalPlusIdeal_mul_cuspidalMinusIdeal,
      FractionalIdeal.coeToSubmodule_one]
  choose p hp using fun y : N ↦ Submodule.mem_one.mp (hmul_one ▸ Submodule.mul_mem_mul y.2 hv₁_mem)
  have hp_inj := IsFractionRing.injective (Polynomial Cusp) CuspFrac
  let pMap : N →ₗ[Polynomial Cusp] Polynomial Cusp :=
    { toFun := p
      map_add' := fun x y ↦ hp_inj <| by rw [map_add, hp (x + y), hp x, hp y]; exact add_mul _ _ _
      map_smul' := fun r x ↦ hp_inj <| by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hp (r • x), hp x]
        exact (congrArg (· * _) (Algebra.smul_def r x.1)).trans (mul_assoc _ _ _) }
  let u₁_el : N := ⟨cuspidalPolyToFrac u₁_poly, by
    change _ ∈ (cuspidalPlusIdeal : Submodule (Polynomial Cusp) CuspFrac)
    rw [coe_cuspidalPlusIdeal']; exact Submodule.subset_span (Set.mem_insert _ _)⟩
  let u₂_el : N := ⟨cuspidalPolyToFrac u₂_poly, by
    change _ ∈ (cuspidalPlusIdeal : Submodule (Polynomial Cusp) CuspFrac)
    rw [coe_cuspidalPlusIdeal']; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  obtain ⟨q₁, hq₁_ev, hq₁_alg⟩ := exists_u1_v1_lift
  obtain ⟨q₂, hq₂_ev, hq₂_alg⟩ := exists_u2_v1_lift
  have hp_u₁ : (pMap u₁_el).eval 0 = 1 :=
    (congrArg (Polynomial.eval 0) (hp_inj ((hp u₁_el).trans hq₁_alg.symm))).trans hq₁_ev
  have hp_u₂ : (pMap u₂_el).eval 0 = cuspidalSqGen :=
    (congrArg (Polynomial.eval 0) (hp_inj ((hp u₂_el).trans hq₂_alg.symm))).trans hq₂_ev
  have hu₂_add_rel : u₂_el + Polynomial.X • (Polynomial.C cuspidalCubeGen • u₁_el) =
      Polynomial.C cuspidalSqGen • u₁_el +
        Polynomial.X • ((Polynomial.C cuspidalSqGen * Polynomial.X) • u₂_el) :=
    Subtype.ext <| by
      have hsmul (r : Polynomial Cusp) (z : N) :
          ((r • z : N) : CuspFrac) = algebraMap (Polynomial Cusp) CuspFrac r * z.1 :=
        Algebra.smul_def r z.1
      rw [AddMemClass.coe_add, AddMemClass.coe_add, hsmul, hsmul, hsmul, hsmul, hsmul]
      exact cuspidalPlus_gen_relation
  have hspan_N (y : N) : ∃ r₁ r₂ : Polynomial Cusp, y = r₁ • u₁_el + r₂ • u₂_el := by
    have hy : y.1 ∈ Submodule.span (Polynomial Cusp)
        {cuspidalPolyToFrac u₁_poly, cuspidalPolyToFrac u₂_poly} := by
      simpa only [← coe_cuspidalPlusIdeal'] using y.2
    obtain ⟨r₁, r₂, hry⟩ := Submodule.mem_span_pair.mp hy; exact ⟨r₁, r₂, Subtype.ext hry.symm⟩
  have hev_X : Polynomial.evalRingHom (0 : Cusp) Polynomial.X = 0 := Polynomial.eval_X
  have hev_C : Polynomial.evalRingHom (0 : Cusp) (Polynomial.C cuspidalSqGen) =
      cuspidalSqGen := Polynomial.eval_C
  let _ : Algebra (Polynomial Cusp) Cusp := (Polynomial.evalRingHom (0 : Cusp)).toAlgebra
  obtain ⟨e_lin⟩ := linearEquiv_tensorProduct_of_pair (Polynomial.evalRingHom (0 : Cusp)) rfl N
    pMap u₁_el u₂_el (Polynomial.C cuspidalCubeGen • u₁_el)
    ((Polynomial.C cuspidalSqGen * Polynomial.X) • u₂_el) Polynomial.X
    (Polynomial.C cuspidalSqGen) cuspidalSqGen hev_X hev_C hspan_N
    hp_u₁ hp_u₂ hu₂_add_rel
  rw [show Polynomial.evalRingHom (0 : Cusp) = algebraMap (Polynomial Cusp) Cusp from rfl,
    CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapAlgebra_apply, ← CommRing.Pic.mk_self,
    CommRing.Pic.mk_eq_mk_iff]
  exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Cusp Cusp)
    ((CommRing.Pic.mk.linearEquiv (Polynomial Cusp) M).trans
      (LinearEquiv.refl (Polynomial Cusp) N))).trans e_lin⟩

end CuspidalPicard
end Polynomial

namespace CommRing.Pic

/-- Over the non-integrally-closed cuspidal coordinate ring `A = Polynomial.cuspidalSubalgebra`
($\mathbb{Q}[t^2, t^3]$), scalar extension `CommRing.Pic A →* CommRing.Pic A[X]` is not
surjective. -/
theorem not_surjective_mapAlgebra_polynomial_cuspidalSubalgebra :
    ¬ Function.Surjective
      (CommRing.Pic.mapAlgebra Polynomial.cuspidalSubalgebra Polynomial.cuspidalSubalgebra[X]) := by
  rintro hsurj; obtain ⟨m, hm⟩ := hsurj Polynomial.cuspidalPicClass
  have hc_ev := Polynomial.mapRingHom_evalRingHom_zero_cuspidalPicClass
  rw [← hm, ← CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom,
    show (Polynomial.evalRingHom (0 : Polynomial.cuspidalSubalgebra)).comp
      (algebraMap Polynomial.cuspidalSubalgebra Polynomial.cuspidalSubalgebra[X]) =
      RingHom.id Polynomial.cuspidalSubalgebra from RingHom.ext fun r ↦ by simp,
    CommRing.Pic.mapRingHom_id_apply] at hc_ev
  rw [hc_ev, map_one] at hm; exact Polynomial.cuspidalPicClass_ne_one hm.symm

/-- Over `A = Polynomial.cuspidalSubalgebra` and any nonempty variable index type `σ`, scalar
extension `CommRing.Pic A →* CommRing.Pic (MvPolynomial σ A)` is not surjective. -/
theorem not_surjective_mapAlgebra_mvPolynomial_cuspidalSubalgebra (σ : Type*) [Nonempty σ] :
    ¬ Function.Surjective (CommRing.Pic.mapAlgebra Polynomial.cuspidalSubalgebra
      (MvPolynomial σ Polynomial.cuspidalSubalgebra)) := by
  rintro hsurj; obtain ⟨i₀⟩ := ‹Nonempty σ›
  apply not_surjective_mapAlgebra_polynomial_cuspidalSubalgebra; intro x
  let A := Polynomial.cuspidalSubalgebra
  let ι : A[X] →+* MvPolynomial σ A := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀)
  let π : MvPolynomial σ A →+* A[X] := MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  have hπι : π.comp ι = RingHom.id A[X] :=
    Polynomial.ringHom_ext (fun r ↦ by simp [ι, π]) (by simp [ι, π])
  obtain ⟨m, hm⟩ := hsurj (CommRing.Pic.mapRingHom ι x); refine ⟨m, ?_⟩
  have hcomp : π.comp (algebraMap A (MvPolynomial σ A)) = algebraMap A A[X] :=
    RingHom.ext fun r ↦ by simp [π]
  have hm' := congrArg (CommRing.Pic.mapRingHom π) hm
  rwa [← CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom, hcomp,
    CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom, hπι,
    CommRing.Pic.mapRingHom_id_apply] at hm'

/-- Over `A = Polynomial.cuspidalSubalgebra`, scalar extension
`CommRing.Pic A →* CommRing.Pic (MvPolynomial PUnit A)` in one variable is not surjective. -/
theorem not_surjective_mapAlgebra_mvPolynomial_pUnit_cuspidalSubalgebra :
    ¬ Function.Surjective (CommRing.Pic.mapAlgebra Polynomial.cuspidalSubalgebra
      (MvPolynomial PUnit Polynomial.cuspidalSubalgebra)) :=
  not_surjective_mapAlgebra_mvPolynomial_cuspidalSubalgebra PUnit

end CommRing.Pic

namespace AlgebraicGeometry.AffineSpace

/-- Sharpness of normality for Picard homotopy invariance: over the non-normal Noetherian integral
cuspidal curve `Spec (.of Polynomial.cuspidalSubalgebra)` and any nonempty index type `n : Type`,
line-bundle pullback along `𝔸(n; Spec A) ↘ Spec A` is not surjective. -/
theorem not_surjective_pullbackHom_over_Spec_cuspidalSubalgebra (n : Type) [Nonempty n] :
    ¬ Function.Surjective (LineBundleClass.pullbackHom
      (𝔸(n; Spec (.of Polynomial.cuspidalSubalgebra)) ↘
        Spec (.of Polynomial.cuspidalSubalgebra))) := by
  rintro hsurj; let A := Polynomial.cuspidalSubalgebra
  apply CommRing.Pic.not_surjective_mapAlgebra_mvPolynomial_cuspidalSubalgebra n; intro x
  let b := LineBundleClass.pullback (SpecIso n (.of A)).hom
    (specPicMulEquiv (.of (MvPolynomial n A)) x)
  obtain ⟨a, ha⟩ := hsurj b; refine ⟨(specPicMulEquiv (.of A)).symm a, ?_⟩
  apply (specPicMulEquiv (.of (MvPolynomial n A))).injective
  have ha' := congrArg (LineBundleClass.pullback (SpecIso n (.of A)).inv) ha
  dsimp only [b] at ha'
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, SpecIso_inv_over,
    LineBundleClass.pullback_comp, Iso.inv_hom_id, LineBundleClass.pullback_id] at ha'
  conv_lhs at ha' => rw [← (specPicMulEquiv (.of A)).apply_symm_apply a]
  rwa [pullback_specPicMulEquiv, CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq,
    CommRing.Pic.mapRingHom_algebraMap] at ha'

/-- Over `Spec (.of Polynomial.cuspidalSubalgebra)`, line-bundle pullback along
`𝔸(PUnit; Spec A) ↘ Spec A` is not surjective. -/
theorem not_surjective_pullbackHom_over_pUnit_Spec_cuspidalSubalgebra :
    ¬ Function.Surjective (LineBundleClass.pullbackHom
      (𝔸(PUnit; Spec (.of Polynomial.cuspidalSubalgebra)) ↘
        Spec (.of Polynomial.cuspidalSubalgebra))) :=
  not_surjective_pullbackHom_over_Spec_cuspidalSubalgebra PUnit

end AlgebraicGeometry.AffineSpace

end
