module

public import PaperLib.RingTheory.Filtration.NormalTangentCone
public import PaperLib.RingTheory.ReesAlgebra.Deformation

import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Extended Rees Algebras of Multiplicative Filtrations, Fiber Deformations, and the Zoom Action

For a decreasing multiplicative ideal filtration `F : ℕ → Ideal R` (`[Ideal.IsMulFiltration F]`),
extending `F` by `⊤` in negative degrees produces a `ℤ`-graded multiplicative ideal family
`Ideal.IsMulFiltration.extendedPiece F` whose Laurent subalgebra
`Ideal.IsMulFiltration.extendedRees F ⊆ R[T;T⁻¹]` (with inverse deformation parameter
`u := invParam F = T⁻¹`) organizes the degeneration of `R` to
`Ideal.IsMulFiltration.AssociatedGraded F` into an `Rˣ`-equivariant algebraic family:

1. **Extended pieces and `ℤ`-graded extended Rees subalgebra**: `extendedPiece F`, `extendedRees F`,
   homogeneous monomials `single ha`, regular inverse parameter `invParam F`, internal `ℤ`-grading
   `grade F` (`GradedAlgebra (grade F)`), `(invParam F)^k`-contraction, localization away from
   `invParam F`, and the adic bridge `extendedReesPowAlgEquiv`.
2. **Special fiber at `u = 0` and generic fibers at `u = c` (`c : Rˣ`)**: surjective `R`-algebra
   projection `toAssociatedGraded F` with kernel `(invParam F)` inducing
   `quotientInvParamEquivAssociatedGraded F`, and unit specializations `evalInvParam F c` /
   `evalParam F t` with kernel `(invParam F - c)` inducing `quotientInvParamSubEquiv F c`.
3. **Zoom action and filtered functoriality**: the `Rˣ`-action `zoomAut F` on `extendedRees F` and
   `gradedZoomAut F` on `AssociatedGraded F` intertwining generic and special fibers, together with
   covariant functoriality `mapExtendedRees` and `mapAssociatedGradedAlgHom` along filtered
   `S`-algebra homomorphisms and non-adic witnesses on `Ideal.shiftedTwoMulFiltration` over `ℤ`.

## Main declarations

* `Ideal.IsMulFiltration.extendedPiece`, `Ideal.IsMulFiltration.extendedPiece_antitone`,
  `Ideal.IsMulFiltration.extendedPiece_mul_le`,
  `Ideal.IsMulFiltration.instGradedMonoidExtendedPiece`.
* `Ideal.IsMulFiltration.extendedRees`, `Ideal.IsMulFiltration.mem_extendedRees_iff`,
  `Ideal.IsMulFiltration.mem_extendedRees_iff_nat`, `Ideal.IsMulFiltration.single`,
  `Ideal.IsMulFiltration.invParam`, `Ideal.IsMulFiltration.isRegular_invParam`,
  `Ideal.IsMulFiltration.grade`, `Ideal.IsMulFiltration.instGradedAlgebraGrade`,
  `Ideal.IsMulFiltration.extendedReesPowAlgEquiv`.
* `Ideal.IsMulFiltration.toAssociatedGraded`,
  `Ideal.IsMulFiltration.toAssociatedGraded_surjective`,
  `Ideal.IsMulFiltration.ker_toAssociatedGraded`,
  `Ideal.IsMulFiltration.quotientInvParamEquivAssociatedGraded`,
  `Ideal.IsMulFiltration.evalInvParam`, `Ideal.IsMulFiltration.evalParam`,
  `Ideal.IsMulFiltration.evalInvParam_surjective`, `Ideal.IsMulFiltration.ker_evalInvParam`,
  `Ideal.IsMulFiltration.quotientInvParamSubEquiv`.
* `Ideal.IsMulFiltration.zoomAut`, `Ideal.IsMulFiltration.zoomAut_one`,
  `Ideal.IsMulFiltration.zoomAut_mul`, `Ideal.IsMulFiltration.evalInvParam_zoomAut`,
  `Ideal.IsMulFiltration.gradedZoomAut`, `Ideal.IsMulFiltration.toAssociatedGraded_zoomAut`.
* `Ideal.IsMulFiltration.mapExtendedRees`, `Ideal.IsMulFiltration.mapAssociatedGradedAlgHom`,
  `Ideal.IsMulFiltration.toAssociatedGraded_mapExtendedRees`,
  `Ideal.IsMulFiltration.evalInvParam_mapExtendedRees`,
  `Ideal.IsMulFiltration.mapExtendedRees_zoomAut`,
  `Ideal.IsMulFiltration.shiftedTwoMulFiltration_ne_pow_and_specialFiber_nontrivial`,
  `Ideal.IsMulFiltration.shiftedTwoMulFiltration_genericFibers_and_zoom`.
-/

public section

open Polynomial DirectSum
open scoped DirectSum LaurentPolynomial

namespace Ideal.IsMulFiltration

/-! ### Base-scalar `S`-algebra structure on `AssociatedGraded F` -/

section ScalarAlgebra

variable {S R : Type*} [CommSemiring S] [CommRing R] [Algebra S R]

/-- Canonical `S`-algebra structure on `AssociatedGraded F` for an `S`-algebra `R`. -/
noncomputable scoped instance (priority := low) instAlgebraScalarAssociatedGraded
    (F : ℕ → Ideal R) [IsMulFiltration F] : Algebra S (AssociatedGraded F) where
  smul s x := algebraMap S R s • x
  algebraMap := (algebraMap R (AssociatedGraded F)).comp (algebraMap S R)
  commutes' _ _ := mul_comm _ _
  smul_def' s x := Algebra.smul_def (algebraMap S R s) x

/-- Scalar-tower compatibility `IsScalarTower S R (AssociatedGraded F)`. -/
scoped instance (priority := low) instIsScalarTowerAssociatedGraded
    (F : ℕ → Ideal R) [IsMulFiltration F] : IsScalarTower S R (AssociatedGraded F) where
  smul_assoc s r x := by
    change (s • r) • x = algebraMap S R s • (r • x)
    rw [Algebra.smul_def s r, mul_smul]

end ScalarAlgebra

/-! ### Extended filtration pieces `extendedPiece F` -/

section ExtendedPiece

variable {R : Type*} [CommSemiring R]

/-- For `F : ℕ → Ideal R` and `n : ℤ`, `extendedPiece F n` is `F n.toNat` for `0 ≤ n` and `⊤` for
`n < 0`. -/
def extendedPiece (F : ℕ → Ideal R) (n : ℤ) : Ideal R :=
  if 0 ≤ n then F n.toNat else ⊤

lemma extendedPiece_def (F : ℕ → Ideal R) (n : ℤ) :
    extendedPiece F n = if 0 ≤ n then F n.toNat else ⊤ := (rfl)

@[simp, grind =] theorem extendedPiece_natCast (F : ℕ → Ideal R) (n : ℕ) :
    extendedPiece F n = F n := by simp [extendedPiece]

/-- For `0 ≤ n`, `extendedPiece F n` equals `F n.toNat`. -/
theorem extendedPiece_of_nonneg (F : ℕ → Ideal R) {n : ℤ} (hn : 0 ≤ n) :
    extendedPiece F n = F n.toNat := by
  rw [extendedPiece_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

@[simp, grind =] theorem extendedPiece_of_neg {F : ℕ → Ideal R} {n : ℤ} (hn : n < 0) :
    extendedPiece F n = ⊤ := by
  rw [extendedPiece_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hn)]

@[simp] theorem extendedPiece_zero (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    extendedPiece F 0 = ⊤ := by
  rw [extendedPiece_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Int.toNat_zero,
    hF.zero_eq_top]

/-- For `n ≤ 0` and `[IsMulFiltration F]`, `extendedPiece F n = ⊤`. -/
theorem extendedPiece_of_nonpos {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} (hn : n ≤ 0) :
    extendedPiece F n = ⊤ := by
  rcases hn.lt_or_eq with hlt | rfl
  · exact extendedPiece_of_neg hlt
  · exact extendedPiece_zero F

@[simp] theorem extendedPiece_one (F : ℕ → Ideal R) : extendedPiece F 1 = F 1 := by
  rw [← Nat.cast_one, extendedPiece_natCast]

/-- Membership in `F n` yields membership in `extendedPiece F (n : ℤ)`. -/
theorem mem_extendedPiece_natCast {F : ℕ → Ideal R} {n : ℕ} {a : R} (ha : a ∈ F n) :
    a ∈ extendedPiece F n := (extendedPiece_natCast F n).symm ▸ ha

/-- Membership in `extendedPiece F (n : ℤ)` yields membership in `F n`. -/
theorem mem_of_mem_extendedPiece_natCast {F : ℕ → Ideal R} {n : ℕ} {a : R}
    (ha : a ∈ extendedPiece F n) : a ∈ F n := extendedPiece_natCast F n ▸ ha

/-- The unit `1 : R` belongs to `extendedPiece F 0` for any multiplicative filtration `F`. -/
theorem one_mem_extendedPiece_zero (F : ℕ → Ideal R) [IsMulFiltration F] :
    (1 : R) ∈ extendedPiece F 0 := by rw [extendedPiece_zero]; exact Submodule.mem_top

/-- For `[IsMulFiltration F]`, `extendedPiece F` is antitone on `ℤ`. -/
theorem extendedPiece_antitone (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    Antitone (extendedPiece F) := fun m n hmn ↦ by
  by_cases hm : 0 ≤ m
  · rw [extendedPiece_of_nonneg F hm, extendedPiece_of_nonneg F (hm.trans hmn)]
    exact hF.antitone (Int.toNat_le_toNat hmn)
  · rw [extendedPiece_of_neg (lt_of_not_ge hm)]; exact le_top

/-- Submultiplicativity `extendedPiece F m * extendedPiece F n ≤ extendedPiece F (m + n)`. -/
theorem extendedPiece_mul_le (F : ℕ → Ideal R) [hF : IsMulFiltration F] (m n : ℤ) :
    extendedPiece F m * extendedPiece F n ≤ extendedPiece F (m + n) := by
  by_cases hmn : 0 ≤ m + n
  · rw [extendedPiece_of_nonneg F hmn]
    by_cases hm : 0 ≤ m
    · by_cases hn : 0 ≤ n
      · rw [extendedPiece_of_nonneg F hm, extendedPiece_of_nonneg F hn, Int.toNat_add hm hn]
        exact hF.mul_le m.toNat n.toNat
      · rw [extendedPiece_of_nonneg F hm, extendedPiece_of_neg (lt_of_not_ge hn)]
        exact Ideal.mul_le_left.trans (hF.antitone (Int.toNat_le_toNat (by omega)))
    · have hn : 0 ≤ n := by omega
      rw [extendedPiece_of_neg (lt_of_not_ge hm), extendedPiece_of_nonneg F hn]
      exact Ideal.mul_le_right.trans (hF.antitone (Int.toNat_le_toNat (by omega)))
  · rw [extendedPiece_of_neg (lt_of_not_ge hmn)]; exact le_top

/-- For `[IsMulFiltration F]`, `extendedPiece F` forms a `ℤ`-indexed `SetLike.GradedMonoid`. -/
instance instGradedMonoidExtendedPiece (F : ℕ → Ideal R) [IsMulFiltration F] :
    SetLike.GradedMonoid (extendedPiece F) where
  one_mem := one_mem_extendedPiece_zero F
  mul_mem m n _ _ hx hy := extendedPiece_mul_le F m n (Ideal.mul_mem_mul hx hy)

@[simp] theorem extendedPiece_pow (I : Ideal R) (n : ℤ) :
    extendedPiece (fun k ↦ I ^ k) n = I.extendedReesPiece n := by
  by_cases hn : 0 ≤ n
  · rw [extendedPiece_of_nonneg _ hn, I.extendedReesPiece_of_nonneg hn]
  · rw [extendedPiece_of_neg (lt_of_not_ge hn), Ideal.extendedReesPiece_of_neg (lt_of_not_ge hn)]

end ExtendedPiece

/-! ### Filtered extended Rees subalgebra `extendedRees F` and internal `ℤ`-grading -/

section ExtendedRees

variable {R : Type*} [CommSemiring R]

/-- The extended Rees algebra `∑_{n ∈ ℤ} (extendedPiece F n) T^n` of a multiplicative ideal
filtration `F : ℕ → Ideal R`, realized as an `R`-subalgebra of `R[T;T⁻¹]`. -/
noncomputable def extendedRees (F : ℕ → Ideal R) [IsMulFiltration F] :
    Subalgebra R R[T;T⁻¹] where
  carrier := {p | ∀ n : ℤ, p.coeff n ∈ extendedPiece F n}
  mul_mem' {p q} hp hq n := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hmul := SetLike.mul_mem_graded (hp i) (hq (-i + n))
    rwa [add_neg_cancel_left] at hmul
  one_mem' n := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    split_ifs with h
    · exact h ▸ one_mem_extendedPiece_zero F
    · exact zero_mem _
  add_mem' {p q} hp hq n := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hp n) (hq n)
  zero_mem' _ := zero_mem _
  algebraMap_mem' r n := by
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with h
    · subst h; rw [extendedPiece_zero]; exact Submodule.mem_top
    · exact zero_mem _

lemma extendedRees_def (F : ℕ → Ideal R) [IsMulFiltration F] :
    (extendedRees F : Set R[T;T⁻¹]) = {p | ∀ n : ℤ, p.coeff n ∈ extendedPiece F n} := (rfl)

/-- `p ∈ extendedRees F` holds iff `p.coeff n ∈ extendedPiece F n` for all `n : ℤ`. -/
theorem mem_extendedRees_iff {F : ℕ → Ideal R} [IsMulFiltration F]
    {p : R[T;T⁻¹]} : p ∈ extendedRees F ↔ ∀ n : ℤ, p.coeff n ∈ extendedPiece F n := Iff.rfl

/-- `p ∈ extendedRees F` holds iff `p.coeff (n : ℤ) ∈ F n` for all `n : ℕ`. -/
theorem mem_extendedRees_iff_nat {F : ℕ → Ideal R} [IsMulFiltration F] {p : R[T;T⁻¹]} :
    p ∈ extendedRees F ↔ ∀ n : ℕ, p.coeff (n : ℤ) ∈ F n := by
  rw [mem_extendedRees_iff]
  refine ⟨fun h n ↦ by simpa using h n, fun h n ↦ ?_⟩
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn; simpa using h n
  · rw [extendedPiece_of_neg (lt_of_not_ge hn)]; exact Submodule.mem_top

/-- Every Laurent coefficient `(p : R[T;T⁻¹]).coeff n` of `p : extendedRees F` belongs to
`extendedPiece F n`. -/
theorem coeff_mem_extendedPiece {F : ℕ → Ideal R} [IsMulFiltration F] (p : extendedRees F)
    (n : ℤ) : (p : R[T;T⁻¹]).coeff n ∈ extendedPiece F n := mem_extendedRees_iff.mp p.2 n

/-- A Laurent monomial `C a * T n` lies in `extendedRees F` iff `a ∈ extendedPiece F n`. -/
@[grind =] theorem C_mul_T_mem_extendedRees_iff {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ}
    {a : R} : LaurentPolynomial.C a * LaurentPolynomial.T n ∈ extendedRees F ↔
      a ∈ extendedPiece F n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, mem_extendedRees_iff]
  refine ⟨fun h ↦ ?_, fun ha m ↦ ?_⟩
  · have hn := h n; rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hn
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ ha
    · exact zero_mem _

/-- Every nonpositive power `T n` (`n ≤ 0`) belongs to `extendedRees F`. -/
theorem T_mem_extendedRees_of_nonpos (F : ℕ → Ideal R) [IsMulFiltration F] {n : ℤ} (hn : n ≤ 0) :
    LaurentPolynomial.T n ∈ extendedRees F := by
  rw [← one_mul (LaurentPolynomial.T n), ← map_one LaurentPolynomial.C,
    C_mul_T_mem_extendedRees_iff, extendedPiece_of_nonpos hn]
  exact Submodule.mem_top

/-- Homogeneous degree-`n` Laurent monomial `a T^n` in `extendedRees F` for
`a ∈ extendedPiece F n`. -/
noncomputable def single {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} {a : R}
    (ha : a ∈ extendedPiece F n) : extendedRees F :=
  ⟨LaurentPolynomial.C a * LaurentPolynomial.T n, C_mul_T_mem_extendedRees_iff.mpr ha⟩

lemma single_def {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} {a : R}
    (ha : a ∈ extendedPiece F n) : single ha =
      ⟨LaurentPolynomial.C a * LaurentPolynomial.T n, C_mul_T_mem_extendedRees_iff.mpr ha⟩ := (rfl)

@[simp, grind =] theorem coe_single {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} {a : R}
    (ha : a ∈ extendedPiece F n) :
    (single ha : R[T;T⁻¹]) = LaurentPolynomial.C a * LaurentPolynomial.T n := (rfl)

/-- Laurent coefficients of `single ha` in `extendedRees F`. -/
theorem coeff_single {F : ℕ → Ideal R} [IsMulFiltration F] {m n : ℤ} {a : R}
    (ha : a ∈ extendedPiece F n) :
    (single ha : R[T;T⁻¹]).coeff m = if n = m then a else 0 := by
  rw [coe_single, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

@[simp] theorem single_zero_eq_algebraMap {F : ℕ → Ideal R} [IsMulFiltration F] {a : R}
    (ha : a ∈ extendedPiece F 0) : single ha = algebraMap R (extendedRees F) a := by
  apply Subtype.ext
  rw [coe_single, LaurentPolynomial.T_zero, mul_one, LaurentPolynomial.C_eq_algebraMap,
    Subalgebra.coe_algebraMap]

/-- Addition of homogeneous monomials of the same degree in `extendedRees F`. -/
theorem single_add {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} {a b : R}
    (ha : a ∈ extendedPiece F n) (hb : b ∈ extendedPiece F n) :
    single ha + single hb = single (add_mem ha hb) :=
  Subtype.ext (by rw [Subalgebra.coe_add, coe_single, coe_single, coe_single, map_add, add_mul])

/-- Scalar multiplication on a homogeneous monomial `single ha` in `extendedRees F`. -/
theorem smul_single {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} (r : R) {a : R}
    (ha : a ∈ extendedPiece F n) :
    r • single ha = single ((extendedPiece F n).mul_mem_left r ha) := by
  apply Subtype.ext
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, coe_single, coe_single,
    ← LaurentPolynomial.C_eq_algebraMap, map_mul, mul_assoc]

/-- Product rule for homogeneous monomials in `extendedRees F`. -/
theorem single_mul_single {F : ℕ → Ideal R} [IsMulFiltration F] {m n : ℤ} {a b : R}
    (ha : a ∈ extendedPiece F m) (hb : b ∈ extendedPiece F n) :
    single ha * single hb = single (SetLike.mul_mem_graded ha hb) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_single, coe_single, coe_single,
    ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single]

/-- Degree congruence for `Ideal.IsMulFiltration.single`. -/
theorem single_congr {F : ℕ → Ideal R} [IsMulFiltration F] {m n : ℤ} (hmn : m = n) {a : R}
    (hm : a ∈ extendedPiece F m) (hn : a ∈ extendedPiece F n) : single hm = single hn := by
  subst hmn; rfl

/-- Decomposition of any `p : extendedRees F` over its finite Laurent support. -/
theorem as_sum_support {F : ℕ → Ideal R} [IsMulFiltration F] (p : extendedRees F) :
    p = ∑ n ∈ (p : R[T;T⁻¹]).coeff.support, single (coeff_mem_extendedPiece p n) := by
  apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
  simp_rw [coe_single, ← LaurentPolynomial.single_eq_C_mul_T]
  exact (AddMonoidAlgebra.sum_coeff_single (p : R[T;T⁻¹])).symm

/-- The inverse deformation parameter `u := T⁻¹` inside `extendedRees F`. -/
noncomputable def invParam (F : ℕ → Ideal R) [IsMulFiltration F] : extendedRees F :=
  ⟨LaurentPolynomial.T (-1), T_mem_extendedRees_of_nonpos F (by omega)⟩

lemma invParam_def (F : ℕ → Ideal R) [IsMulFiltration F] :
    invParam F = ⟨LaurentPolynomial.T (-1), T_mem_extendedRees_of_nonpos F (by omega)⟩ := (rfl)

@[simp, grind =] theorem coe_invParam (F : ℕ → Ideal R) [IsMulFiltration F] :
    (invParam F : R[T;T⁻¹]) = LaurentPolynomial.T (-1) := (rfl)

/-- Coercion of `invParam F ^ k` (`k : ℕ`) to `R[T;T⁻¹]` equals `T (-k)`. -/
@[grind =] theorem coe_invParam_pow (F : ℕ → Ideal R) [IsMulFiltration F] (k : ℕ) :
    ((invParam F ^ k : extendedRees F) : R[T;T⁻¹]) = LaurentPolynomial.T (-(k : ℤ)) := by
  rw [SubmonoidClass.coe_pow, coe_invParam, LaurentPolynomial.T_pow, mul_neg_one]

/-- Representation of `invParam F` as the degree-`(-1)` homogeneous monomial `single` of `1`. -/
theorem invParam_eq_single (F : ℕ → Ideal R) [IsMulFiltration F]
    (h1 : (1 : R) ∈ extendedPiece F (-1) := by simp) : invParam F = single h1 :=
  Subtype.ext (by simp)

/-- Multiplication by `invParam F = T⁻¹` is regular on `extendedRees F`. -/
theorem isRegular_invParam (F : ℕ → Ideal R) [IsMulFiltration F] : IsRegular (invParam F) := by
  refine ⟨fun f g h ↦ Subtype.ext ?_, fun f g h ↦ Subtype.ext ?_⟩
  · have hcoe := congrArg Subtype.val h
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_invParam] at hcoe
    exact (LaurentPolynomial.isUnit_T (-1)).mul_right_inj.mp hcoe
  · have hcoe := congrArg Subtype.val h
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_invParam] at hcoe
    exact (LaurentPolynomial.isUnit_T (-1)).mul_left_inj.mp hcoe

/-- Scalar multiplication by `invParam F = T⁻¹` on `extendedRees F` is injective. -/
theorem isSMulRegular_invParam (F : ℕ → Ideal R) [IsMulFiltration F] :
    IsSMulRegular (extendedRees F) (invParam F) := (isRegular_invParam F).left

/-- Coefficient characterization of `Ideal.span {invParam F} ^ k` in `extendedRees F`. -/
theorem mem_span_invParam_pow_iff {F : ℕ → Ideal R} [IsMulFiltration F] (k : ℕ)
    (p : extendedRees F) :
    p ∈ Ideal.span {invParam F} ^ k ↔ ∀ m : ℕ, (p : R[T;T⁻¹]).coeff ((m : ℤ) - k) ∈ F m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, rfl⟩ m
    have hcoeff : ((invParam F ^ k * q : extendedRees F) : R[T;T⁻¹]).coeff ((m : ℤ) - k) =
        (q : R[T;T⁻¹]).coeff (m : ℤ) := by
      rw [Subalgebra.coe_mul, coe_invParam_pow, LaurentPolynomial.T_mul, LaurentPolynomial.T,
        AddMonoidAlgebra.coeff_mul_single_apply, mul_one]; congr 1; omega
    exact hcoeff ▸ mem_extendedRees_iff_nat.mp q.2 m
  · have hq : (p : R[T;T⁻¹]) * LaurentPolynomial.T (k : ℤ) ∈ extendedRees F :=
      mem_extendedRees_iff_nat.mpr fun m ↦ by
        rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]; exact hp m
    refine ⟨⟨(p : R[T;T⁻¹]) * LaurentPolynomial.T (k : ℤ), hq⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, coe_invParam_pow, LaurentPolynomial.T_mul,
      LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

/-- Membership in `Ideal.span {invParam F}` holds iff `coeff (n : ℤ) ∈ F (n + 1)` (`∀ n : ℕ`). -/
theorem mem_span_invParam_iff {F : ℕ → Ideal R} [hF : IsMulFiltration F] (p : extendedRees F) :
    p ∈ Ideal.span {invParam F} ↔ ∀ n : ℕ, (p : R[T;T⁻¹]).coeff (n : ℤ) ∈ F (n + 1) := by
  rw [← pow_one (Ideal.span {invParam F}), mem_span_invParam_pow_iff]
  refine ⟨fun h n ↦ by simpa using h (n + 1), fun h m ↦ ?_⟩
  cases m with
  | zero => rw [hF.zero_eq_top]; exact Submodule.mem_top
  | succ n => simpa using h n

/-- Contracting `Ideal.span {invParam F} ^ k` along `algebraMap R (extendedRees F)` yields `F k`. -/
@[simp] theorem comap_algebraMap_span_invParam_pow (F : ℕ → Ideal R) [IsMulFiltration F] (k : ℕ) :
    (Ideal.span {invParam F} ^ k).comap (algebraMap R (extendedRees F)) = F k := by
  ext r; rw [Ideal.mem_comap, mem_span_invParam_pow_iff]
  refine ⟨fun h ↦ ?_, fun hr m ↦ ?_⟩
  · have hk := h k
    rwa [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply,
      sub_self, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0] at hk
  · rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with hmk
    · exact (show m = k by omega) ▸ hr
    · exact zero_mem _

/-- Inverting `invParam F = T⁻¹` exhibits `R[T;T⁻¹]` as `IsLocalization.Away (invParam F)`. -/
theorem isLocalization_away_invParam (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    IsLocalization.Away (invParam F) R[T;T⁻¹] := by
  have hu : IsUnit (algebraMap (extendedRees F) R[T;T⁻¹] (invParam F)) :=
    LaurentPolynomial.isUnit_T (-1)
  refine IsLocalization.Away.mk (invParam F) hu (fun s ↦ ?_)
    (fun a b hab ↦ ⟨0, by rw [Subtype.ext hab]⟩)
  obtain ⟨n, p, hp⟩ := (LaurentPolynomial.invert s).exists_T_pow
  have hmem : LaurentPolynomial.invert (Polynomial.toLaurent p) ∈ extendedRees F :=
    mem_extendedRees_iff_nat.mpr fun m ↦ by
      cases m with
      | zero => rw [hF.zero_eq_top]; exact Submodule.mem_top
      | succ k =>
        rw [LaurentPolynomial.invert_apply,
          TauCeti.exists_toLaurent_eq_iff.mp ⟨p, rfl⟩ _ (by omega)]
        exact zero_mem _
  refine ⟨n, ⟨LaurentPolynomial.invert (Polynomial.toLaurent p), hmem⟩, ?_⟩
  have hinv := congrArg (LaurentPolynomial.invert (R := R)) hp
  rw [map_mul, LaurentPolynomial.involutive_invert s, LaurentPolynomial.invert_T] at hinv
  rw [Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply, coe_invParam,
    LaurentPolynomial.T_pow, mul_neg_one]
  exact hinv.symm

/-- Homogeneous degree-`n` `R`-submodule `{a T^n | a ∈ extendedPiece F n}` of `extendedRees F`. -/
noncomputable def grade (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℤ) :
    Submodule R (extendedRees F) :=
  Submodule.comap (extendedRees F).val.toLinearMap
    (Submodule.map (AddMonoidAlgebra.lsingle (R := R) n) (extendedPiece F n))

lemma grade_def (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℤ) :
    grade F n = Submodule.comap (extendedRees F).val.toLinearMap
      (Submodule.map (AddMonoidAlgebra.lsingle (R := R) n) (extendedPiece F n)) := (rfl)

/-- Membership in `grade F n` holds iff `p` is `C a * T n` for some `a ∈ extendedPiece F n`. -/
theorem mem_grade_iff {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} {p : extendedRees F} :
    p ∈ grade F n ↔
      ∃ a ∈ extendedPiece F n, LaurentPolynomial.C a * LaurentPolynomial.T n = (p : R[T;T⁻¹]) := by
  simp [grade]

/-- Membership in `grade F n` holds iff `single (coeff_mem_extendedPiece p n) = p`. -/
theorem mem_grade_iff_single_coeff {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ}
    {p : extendedRees F} : p ∈ grade F n ↔ single (coeff_mem_extendedPiece p n) = p := by
  rw [mem_grade_iff]
  refine ⟨?_, fun h ↦
    ⟨(p : R[T;T⁻¹]).coeff n, coeff_mem_extendedPiece p n, congrArg Subtype.val h⟩⟩
  rintro ⟨a, _, hpa⟩
  have hcoeff : (p : R[T;T⁻¹]).coeff n = a := by
    rw [← hpa, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  exact Subtype.ext (by rw [coe_single, hcoeff, hpa])

@[simp] theorem single_mem_grade {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ} {a : R}
    (ha : a ∈ extendedPiece F n) : single ha ∈ grade F n := mem_grade_iff.mpr ⟨a, ha, rfl⟩

@[simp] theorem invParam_mem_grade (F : ℕ → Ideal R) [IsMulFiltration F] :
    invParam F ∈ grade F (-1) := mem_grade_iff.mpr ⟨1, by simp, by simp⟩

private lemma coeff_eq_zero_of_mem_grade {F : ℕ → Ideal R} [IsMulFiltration F] {m n : ℤ}
    {p : extendedRees F} (hp : p ∈ grade F n) (hmn : m ≠ n) : (p : R[T;T⁻¹]).coeff m = 0 := by
  have heq := congrArg (fun g : extendedRees F ↦ (g : R[T;T⁻¹]).coeff m)
    (mem_grade_iff_single_coeff.mp hp)
  rw [← heq, coeff_single, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmn]

/-- Homogeneous submodules `grade F` form a `ℤ`-graded multiplicative family. -/
instance instGradedMonoidGrade (F : ℕ → Ideal R) [IsMulFiltration F] :
    SetLike.GradedMonoid (grade F) where
  one_mem := mem_grade_iff.mpr ⟨1, one_mem_extendedPiece_zero F, by simp⟩
  mul_mem m n f g hf hg := by
    obtain ⟨a, ha, hfa⟩ := mem_grade_iff.mp hf; obtain ⟨b, hb, hgb⟩ := mem_grade_iff.mp hg
    refine mem_grade_iff.mpr ⟨a * b, SetLike.mul_mem_graded ha hb, ?_⟩
    rw [Subalgebra.coe_mul, ← hfa, ← hgb, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.single_mul_single]

private noncomputable def gradeComponent (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℤ)
    (p : extendedRees F) : grade F n :=
  ⟨single (coeff_mem_extendedPiece p n), single_mem_grade (coeff_mem_extendedPiece p n)⟩

@[simp] private lemma coe_coe_gradeComponent (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℤ)
    (p : extendedRees F) : ((gradeComponent F n p : extendedRees F) : R[T;T⁻¹]) =
      LaurentPolynomial.C ((p : R[T;T⁻¹]).coeff n) * LaurentPolynomial.T n := rfl

private lemma gradeComponent_add (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℤ)
    (p q : extendedRees F) :
    gradeComponent F n (p + q) = gradeComponent F n p + gradeComponent F n q := by
  apply Subtype.ext; apply Subtype.ext
  rw [Submodule.coe_add, Subalgebra.coe_add, coe_coe_gradeComponent, coe_coe_gradeComponent,
    coe_coe_gradeComponent, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    map_add, add_mul]

private lemma gradeComponent_of_mem {F : ℕ → Ideal R} [IsMulFiltration F] {m n : ℤ}
    {p : extendedRees F} (hp : p ∈ grade F m) :
    gradeComponent F n p = if h : m = n then h ▸ ⟨p, hp⟩ else 0 := by
  split_ifs with h
  · subst h; exact Subtype.ext (mem_grade_iff_single_coeff.mp hp)
  · apply Subtype.ext; apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, coe_coe_gradeComponent,
      coeff_eq_zero_of_mem_grade hp (Ne.symm h), map_zero, zero_mul]

private noncomputable def decomposeAux (F : ℕ → Ideal R) [IsMulFiltration F]
    (p : extendedRees F) : ⨁ n : ℤ, grade F n :=
  ∑ n ∈ (p : R[T;T⁻¹]).coeff.support, DirectSum.of (fun n ↦ grade F n) n (gradeComponent F n p)

private lemma decomposeAux_apply (F : ℕ → Ideal R) [IsMulFiltration F] (p : extendedRees F)
    (n : ℤ) : decomposeAux F p n = gradeComponent F n p := by
  classical
  rw [decomposeAux, DFinsupp.finsetSum_apply]
  simp_rw [DirectSum.of_apply]; rw [Finset.sum_dite_eq']
  split_ifs with h
  · rfl
  · apply Subtype.ext; apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, coe_coe_gradeComponent,
      Finsupp.notMem_support_iff.mp h, map_zero, zero_mul]

private lemma coe_decomposeAux (F : ℕ → Ideal R) [IsMulFiltration F] (p : extendedRees F) :
    DirectSum.coeAddMonoidHom (grade F) (decomposeAux F p) = p := by
  rw [decomposeAux, map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]; exact (as_sum_support p).symm

private lemma decomposeAux_coe (F : ℕ → Ideal R) [IsMulFiltration F] (x : ⨁ n : ℤ, grade F n) :
    decomposeAux F (DirectSum.coeAddMonoidHom (grade F) x) = x := by
  ext n : 1; rw [decomposeAux_apply]
  induction x using DirectSum.induction_on with
  | zero => apply Subtype.ext; apply Subtype.ext; simp [coe_coe_gradeComponent]
  | of m y => rw [DirectSum.coeAddMonoidHom_of, gradeComponent_of_mem y.2, DirectSum.of_apply]
  | add x y hx hy => rw [map_add, gradeComponent_add, hx, hy, DFinsupp.add_apply]

/-- `extendedRees F` decomposes as the internal `ℤ`-graded direct sum of `grade F n`. -/
theorem isInternal_grade (F : ℕ → Ideal R) [IsMulFiltration F] : DirectSum.IsInternal (grade F) :=
  Function.bijective_iff_has_inverse.mpr ⟨decomposeAux F, decomposeAux_coe F, coe_decomposeAux F⟩

/-- Internal `ℤ`-graded `R`-algebra structure on `extendedRees F`. -/
noncomputable instance instGradedAlgebraGrade (F : ℕ → Ideal R) [IsMulFiltration F] :
    GradedAlgebra (grade F) := (isInternal_grade F).gradedAlgebra

@[simp] theorem coe_decompose_apply (F : ℕ → Ideal R) [IsMulFiltration F] (p : extendedRees F)
    (n : ℤ) : ((DirectSum.decompose (grade F) p n : extendedRees F) : R[T;T⁻¹]) =
      LaurentPolynomial.C ((p : R[T;T⁻¹]).coeff n) * LaurentPolynomial.T n := by
  have hdec : DirectSum.decompose (grade F) p = decomposeAux F p :=
    (isInternal_grade F).1 ((coe_decomposeAux F p).trans
      ((DirectSum.decompose (grade F)).symm_apply_apply p).symm).symm
  rw [hdec, decomposeAux_apply, coe_coe_gradeComponent]

/-- On `fun n ↦ I ^ n`, `extendedRees` coincides with `extendedReesAlgebra I`. -/
theorem extendedRees_pow_eq (I : Ideal R) : extendedRees (fun n ↦ I ^ n) = extendedReesAlgebra I :=
  by ext p; simp only [mem_extendedRees_iff, mem_extendedReesAlgebra_iff, extendedPiece_pow]

/-- Canonical `R`-algebra isomorphism `extendedRees (fun n ↦ I ^ n) ≃ₐ[R] extendedReesAlgebra I`. -/
noncomputable def extendedReesPowAlgEquiv (I : Ideal R) :
    extendedRees (fun n ↦ I ^ n) ≃ₐ[R] extendedReesAlgebra I :=
  Subalgebra.equivOfEq _ _ (extendedRees_pow_eq I)

@[simp] theorem coe_extendedReesPowAlgEquiv_apply (I : Ideal R)
    (p : extendedRees (fun n ↦ I ^ n)) :
    (extendedReesPowAlgEquiv I p : R[T;T⁻¹]) = (p : R[T;T⁻¹]) := (rfl)

@[simp] theorem coe_extendedReesPowAlgEquiv_symm_apply (I : Ideal R) (p : extendedReesAlgebra I) :
    ((extendedReesPowAlgEquiv I).symm p : R[T;T⁻¹]) = (p : R[T;T⁻¹]) := (rfl)

@[simp] theorem extendedReesPowAlgEquiv_invParam (I : Ideal R) :
    extendedReesPowAlgEquiv I (invParam (fun n ↦ I ^ n)) = extendedReesAlgebra.invParam I := by
  apply Subtype.ext
  rw [coe_extendedReesPowAlgEquiv_apply, coe_invParam, extendedReesAlgebra.coe_invParam]

@[simp] theorem extendedReesPowAlgEquiv_single (I : Ideal R) {n : ℤ} {a : R}
    (ha : a ∈ extendedPiece (fun k ↦ I ^ k) n) :
    extendedReesPowAlgEquiv I (single ha) =
      extendedReesAlgebra.single (extendedPiece_pow I n ▸ ha) := by
  apply Subtype.ext
  rw [coe_extendedReesPowAlgEquiv_apply, coe_single, extendedReesAlgebra.coe_single]

end ExtendedRees

/-! ### Special fiber at `u = 0`, generic fibers at `u = c`, and the algebraic `Rˣ`-zoom action -/

section FibersAndZoom

variable {R : Type*} [CommRing R]

private noncomputable def toAssociatedGradedFun (F : ℕ → Ideal R) [IsMulFiltration F]
    (p : extendedRees F) : AssociatedGraded F :=
  ∑ n ∈ (LaurentPolynomial.trunc (p : R[T;T⁻¹])).support,
    AssociatedGraded.mk F n ((p : R[T;T⁻¹]).coeff (n : ℤ)) (mem_extendedRees_iff_nat.mp p.2 n)

private lemma toAssociatedGradedFun_eq_sum_of_subset {F : ℕ → Ideal R} [IsMulFiltration F]
    (p : extendedRees F) {s : Finset ℕ}
    (hs : (LaurentPolynomial.trunc (p : R[T;T⁻¹])).support ⊆ s) :
    toAssociatedGradedFun F p = ∑ n ∈ s, AssociatedGraded.mk F n ((p : R[T;T⁻¹]).coeff (n : ℤ))
      (mem_extendedRees_iff_nat.mp p.2 n) := by
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  have h0 : (p : R[T;T⁻¹]).coeff (n : ℤ) = 0 := by
    rw [← LaurentPolynomial.coeff_trunc]; exact Polynomial.notMem_support_iff.mp hn
  rw [AssociatedGraded.mk_eq_zero_iff, h0]; exact zero_mem _

private lemma toAssociatedGradedFun_add (F : ℕ → Ideal R) [IsMulFiltration F]
    (p q : extendedRees F) :
    toAssociatedGradedFun F (p + q) = toAssociatedGradedFun F p + toAssociatedGradedFun F q := by
  classical
  let s := (LaurentPolynomial.trunc (p : R[T;T⁻¹])).support ∪
    (LaurentPolynomial.trunc (q : R[T;T⁻¹])).support
  have hpq : (LaurentPolynomial.trunc ((p + q : extendedRees F) : R[T;T⁻¹])).support ⊆ s := by
    rw [Subalgebra.coe_add, map_add]; exact Polynomial.support_add
  rw [toAssociatedGradedFun_eq_sum_of_subset (p + q) hpq,
    toAssociatedGradedFun_eq_sum_of_subset p Finset.subset_union_left,
    toAssociatedGradedFun_eq_sum_of_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [AssociatedGraded.mk_add]; congr 1

private lemma toAssociatedGradedFun_single_natCast (F : ℕ → Ideal R) [IsMulFiltration F] (n : ℕ)
    {a : R} (ha : a ∈ extendedPiece F n) :
    toAssociatedGradedFun F (single ha) =
      AssociatedGraded.mk F n a (mem_of_mem_extendedPiece_natCast ha) := by
  rw [toAssociatedGradedFun_eq_sum_of_subset (single ha) (s := {n})]
  · rw [Finset.sum_singleton]
    have hc : (single ha : R[T;T⁻¹]).coeff (n : ℤ) = a := by
      rw [coeff_single, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (AssociatedGraded.mk_eq_mk_iff F n _ _).mpr (by rw [hc, sub_self]; exact zero_mem _)
  · intro m hm
    rw [Polynomial.mem_support_iff, LaurentPolynomial.coeff_trunc, coeff_single] at hm
    split_ifs at hm with hnm
    · exact Finset.mem_singleton.mpr (Nat.cast_injective hnm.symm)
    · exact False.elim (hm rfl)

private lemma toAssociatedGradedFun_single_of_neg (F : ℕ → Ideal R) [IsMulFiltration F] {n : ℤ}
    (hn : n < 0) {a : R} (ha : a ∈ extendedPiece F n) :
    toAssociatedGradedFun F (single ha) = 0 := by
  rw [toAssociatedGradedFun_eq_sum_of_subset (single ha) (s := ∅)]
  · simp
  · intro m hm
    rw [Polynomial.mem_support_iff, LaurentPolynomial.coeff_trunc, coeff_single,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hm
    exact False.elim (hm rfl)

private lemma toAssociatedGradedFun_single_of_neg_mul (F : ℕ → Ideal R) [hF : IsMulFiltration F]
    {i j : ℤ} (hi : i < 0) {a b : R} (ha : a ∈ extendedPiece F i) (hb : b ∈ extendedPiece F j) :
    toAssociatedGradedFun F (single ha * single hb) = 0 := by
  rw [single_mul_single]
  by_cases hij : 0 ≤ i + j
  · have hj : 0 ≤ j := by omega
    lift j to ℕ using hj; obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hij
    have hk_mem : a * b ∈ extendedPiece F (k : ℤ) := hk ▸ SetLike.mul_mem_graded ha hb
    rw [single_congr hk (SetLike.mul_mem_graded ha hb) hk_mem,
      toAssociatedGradedFun_single_natCast, AssociatedGraded.mk_eq_zero_iff]
    exact hF.antitone (by omega : k + 1 ≤ j)
      ((F j).mul_mem_left a (mem_of_mem_extendedPiece_natCast hb))
  · exact toAssociatedGradedFun_single_of_neg F (lt_of_not_ge hij) _

private lemma toAssociatedGradedFun_single_mul_single (F : ℕ → Ideal R) [IsMulFiltration F]
    {i j : ℤ} {a b : R} (ha : a ∈ extendedPiece F i) (hb : b ∈ extendedPiece F j) :
    toAssociatedGradedFun F (single ha * single hb) =
      toAssociatedGradedFun F (single ha) * toAssociatedGradedFun F (single hb) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · lift i to ℕ using hi; lift j to ℕ using hj
      have hab : a * b ∈ extendedPiece F ((i + j : ℕ) : ℤ) := SetLike.mul_mem_graded ha hb
      rw [single_mul_single ha hb, toAssociatedGradedFun_single_natCast,
        toAssociatedGradedFun_single_natCast, toAssociatedGradedFun_single_natCast,
        AssociatedGraded.mk_mul_mk]
    · rw [mul_comm (single ha) (single hb),
        toAssociatedGradedFun_single_of_neg_mul F (lt_of_not_ge hj) hb ha,
        toAssociatedGradedFun_single_of_neg F (lt_of_not_ge hj), mul_zero]
  · rw [toAssociatedGradedFun_single_of_neg_mul F (lt_of_not_ge hi) ha hb,
      toAssociatedGradedFun_single_of_neg F (lt_of_not_ge hi), zero_mul]

/-- The special-fiber `R`-algebra homomorphism `extendedRees F →ₐ[R] AssociatedGraded F` sending
`invParam F ↦ 0` and `single (n := (i : ℤ)) ha ↦ AssociatedGraded.mk F i a _`. -/
noncomputable def toAssociatedGraded (F : ℕ → Ideal R) [IsMulFiltration F] :
    extendedRees F →ₐ[R] AssociatedGraded F :=
  let φ : extendedRees F →+ AssociatedGraded F :=
    { toFun := toAssociatedGradedFun F
      map_zero' := by simp [toAssociatedGradedFun]
      map_add' := toAssociatedGradedFun_add F }
  { toFun := φ
    map_one' := by
      have h1 : (1 : extendedRees F) =
          single (n := (0 : ℕ)) (by simp : (1 : R) ∈ extendedPiece F (0 : ℕ)) := by
        apply Subtype.ext
        rw [OneMemClass.coe_one, coe_single, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one,
          map_one]
      exact (congrArg (toAssociatedGradedFun F) h1).trans
        ((toAssociatedGradedFun_single_natCast F 0 _).trans (AssociatedGraded.mk_zero_one F))
    map_mul' p q := by
      change φ (p * q) = φ p * φ q
      rw [as_sum_support p, as_sum_support q, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        toAssociatedGradedFun_single_mul_single F
          (coeff_mem_extendedPiece p i) (coeff_mem_extendedPiece q j)
    map_zero' := φ.map_zero
    map_add' := φ.map_add
    commutes' r := by
      have hr : algebraMap R (extendedRees F) r =
          single (n := (0 : ℕ)) (by simp : r ∈ extendedPiece F (0 : ℕ)) := by
        apply Subtype.ext
        rw [Subalgebra.coe_algebraMap, coe_single, Nat.cast_zero, LaurentPolynomial.T_zero,
          mul_one, LaurentPolynomial.C_eq_algebraMap]
      exact (congrArg (toAssociatedGradedFun F) hr).trans
        ((toAssociatedGradedFun_single_natCast F 0 _).trans
          (AssociatedGraded.mk_zero_eq_algebraMap F r)) }

lemma toAssociatedGraded_def (F : ℕ → Ideal R) [IsMulFiltration F] (p : extendedRees F) :
    toAssociatedGraded F p = ∑ n ∈ (LaurentPolynomial.trunc (p : R[T;T⁻¹])).support,
      AssociatedGraded.mk F n ((p : R[T;T⁻¹]).coeff (n : ℤ))
        (mem_extendedRees_iff_nat.mp p.2 n) := (rfl)

@[simp] theorem toAssociatedGraded_single_natCast {F : ℕ → Ideal R} [IsMulFiltration F] {i : ℕ}
    {a : R} (ha : a ∈ extendedPiece F i) :
    toAssociatedGraded F (single ha) =
      AssociatedGraded.mk F i a (mem_of_mem_extendedPiece_natCast ha) :=
  toAssociatedGradedFun_single_natCast F i ha

/-- Evaluation of `toAssociatedGraded F` on `single (n := (i : ℤ))` via `DirectSum.of` and
`gradedMk`. -/
theorem toAssociatedGraded_single_natCast_eq_of {F : ℕ → Ideal R} [IsMulFiltration F] {i : ℕ}
    {a : R} (ha : a ∈ extendedPiece F i) :
    toAssociatedGraded F (single ha) =
      DirectSum.of (GradedPiece F) i (gradedMk F i ⟨a, mem_of_mem_extendedPiece_natCast ha⟩) :=
  toAssociatedGraded_single_natCast ha

@[simp] theorem toAssociatedGraded_single_of_neg {F : ℕ → Ideal R} [IsMulFiltration F] {n : ℤ}
    {a : R} (hn : n < 0) (ha : a ∈ extendedPiece F n) : toAssociatedGraded F (single ha) = 0 :=
  toAssociatedGradedFun_single_of_neg F hn ha

@[simp] theorem toAssociatedGraded_invParam (F : ℕ → Ideal R) [IsMulFiltration F] :
    toAssociatedGraded F (invParam F) = 0 := by
  rw [invParam_eq_single F]; exact toAssociatedGraded_single_of_neg (by omega) _

/-- The special-fiber projection `toAssociatedGraded F` onto `AssociatedGraded F` is surjective. -/
theorem toAssociatedGraded_surjective (F : ℕ → Ideal R) [IsMulFiltration F] :
    Function.Surjective (toAssociatedGraded F) := fun z ↦ by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i x =>
    obtain ⟨⟨a, ha⟩, rfl⟩ := gradedMk_surjective F i x
    exact ⟨single (mem_extendedPiece_natCast ha), toAssociatedGraded_single_natCast _⟩
  | add x y hx hy => obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ p q⟩

/-- The kernel of `toAssociatedGraded F` is `Ideal.span {invParam F}`. -/
theorem ker_toAssociatedGraded (F : ℕ → Ideal R) [IsMulFiltration F] :
    RingHom.ker (toAssociatedGraded F) = Ideal.span {invParam F} := by
  ext p; rw [RingHom.mem_ker, mem_span_invParam_iff]
  refine ⟨fun hp n ↦ ?_, fun hp ↦ ?_⟩
  · have hn := congrArg (fun x : AssociatedGraded F ↦ x n) hp
    rw [toAssociatedGraded_def, DFinsupp.finsetSum_apply, DFinsupp.zero_apply] at hn
    simp_rw [AssociatedGraded.mk_def, DirectSum.of_apply] at hn; rw [Finset.sum_dite_eq'] at hn
    split_ifs at hn with hmem
    · exact (gradedMk_eq_zero_iff F n _).mp hn
    · have h0 : (p : R[T;T⁻¹]).coeff (n : ℤ) = 0 := by
        rw [← LaurentPolynomial.coeff_trunc]; exact Polynomial.notMem_support_iff.mp hmem
      rw [h0]; exact zero_mem _
  · rw [toAssociatedGraded_def]
    exact Finset.sum_eq_zero fun n _ ↦ (AssociatedGraded.mk_eq_zero_iff F n _ _).mpr (hp n)

/-- Canonical `R`-algebra isomorphism
`(extendedRees F ⧸ Ideal.span {invParam F}) ≃ₐ[R] AssociatedGraded F`. -/
noncomputable def quotientInvParamEquivAssociatedGraded (F : ℕ → Ideal R) [IsMulFiltration F] :
    (extendedRees F ⧸ Ideal.span {invParam F}) ≃ₐ[R] AssociatedGraded F :=
  (Ideal.quotientEquivAlgOfEq R (ker_toAssociatedGraded F).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toAssociatedGraded_surjective F))

@[simp] theorem quotientInvParamEquivAssociatedGraded_mk (F : ℕ → Ideal R) [IsMulFiltration F]
    (p : extendedRees F) :
    quotientInvParamEquivAssociatedGraded F (Ideal.Quotient.mk _ p) = toAssociatedGraded F p :=
  (rfl)

@[simp] theorem quotientInvParamEquivAssociatedGraded_symm_mk (F : ℕ → Ideal R) [IsMulFiltration F]
    {i : ℕ} {a : R} (ha : a ∈ F i) :
    (quotientInvParamEquivAssociatedGraded F).symm (AssociatedGraded.mk F i a ha) =
      Ideal.Quotient.mk _ (single (mem_extendedPiece_natCast ha)) := by
  rw [AlgEquiv.symm_apply_eq, quotientInvParamEquivAssociatedGraded_mk,
    toAssociatedGraded_single_natCast]

@[simp] theorem associatedGradedPowAlgEquiv_toAssociatedGraded (I : Ideal R)
    (p : extendedRees (fun n ↦ I ^ n)) :
    associatedGradedPowAlgEquiv I (toAssociatedGraded (fun n ↦ I ^ n) p) =
      extendedReesAlgebra.toAssociatedGraded I (extendedReesPowAlgEquiv I p) := by
  rw [toAssociatedGraded_def, extendedReesAlgebra.toAssociatedGraded_def, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [associatedGradedPowAlgEquiv_mk]; rfl

/-- Generic-fiber evaluation `R`-algebra homomorphism `extendedRees F →ₐ[R] R` at a unit `c : Rˣ`,
evaluating `invParam F = T⁻¹` at `c` (`T ↦ c⁻¹`). -/
noncomputable def evalInvParam (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) :
    extendedRees F →ₐ[R] R :=
  (TauCeti.laurentEval (R := R) c⁻¹).comp (extendedRees F).val

@[simp] theorem evalInvParam_invParam (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) :
    evalInvParam F c (invParam F) = (c : R) := by
  change TauCeti.laurentEval (R := R) c⁻¹ (LaurentPolynomial.T (-1)) = (c : R)
  rw [TauCeti.laurentEval_T, zpow_neg_one, inv_inv]

@[simp] theorem evalInvParam_single {F : ℕ → Ideal R} [IsMulFiltration F] (c : Rˣ) {i : ℤ} {a : R}
    (ha : a ∈ extendedPiece F i) : evalInvParam F c (single ha) = ((c⁻¹ ^ i : Rˣ) : R) * a := by
  change TauCeti.laurentEval (R := R) c⁻¹ (LaurentPolynomial.C a * LaurentPolynomial.T i) = _
  rw [map_mul, AlgHom.apply_laurentPolynomial_C_self, TauCeti.laurentEval_T, mul_comm]

/-- Nonnegative-degree specialization of `evalInvParam_single`. -/
theorem evalInvParam_single_natCast {F : ℕ → Ideal R} [IsMulFiltration F] (c : Rˣ) {i : ℕ} {a : R}
    (ha : a ∈ extendedPiece F i) : evalInvParam F c (single ha) = ((c⁻¹ : Rˣ) : R) ^ i * a := by
  rw [evalInvParam_single, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Support-sum formula for `evalInvParam F c`. -/
theorem evalInvParam_eq_sum (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) (p : extendedRees F) :
    evalInvParam F c p =
      ∑ i ∈ (p : R[T;T⁻¹]).coeff.support, ((c⁻¹ ^ i : Rˣ) : R) * (p : R[T;T⁻¹]).coeff i := by
  conv_lhs => rw [as_sum_support p, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ evalInvParam_single c _

/-- Evaluation `evalInvParam F c` fixes scalars from `R`. -/
@[grind =] theorem evalInvParam_algebraMap (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) (r : R) :
    evalInvParam F c (algebraMap R (extendedRees F) r) = r := (evalInvParam F c).commutes r

/-- Every generic-fiber evaluation `evalInvParam F c` (`c : Rˣ`) is surjective onto `R`. -/
theorem evalInvParam_surjective (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) :
    Function.Surjective (evalInvParam F c) :=
  fun r ↦ ⟨algebraMap R (extendedRees F) r, evalInvParam_algebraMap F c r⟩

/-- Direct Laurent-parameter evaluation `evalParam F t := evalInvParam F t⁻¹` sending `T ↦ t`
(`invParam F ↦ t⁻¹`). -/
noncomputable def evalParam (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    extendedRees F →ₐ[R] R := evalInvParam F t⁻¹

lemma evalParam_def (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    evalParam F t = evalInvParam F t⁻¹ := (rfl)

@[simp] theorem evalParam_invParam (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    evalParam F t (invParam F) = ((t⁻¹ : Rˣ) : R) := evalInvParam_invParam F t⁻¹

@[simp] theorem evalParam_single {F : ℕ → Ideal R} [IsMulFiltration F] (t : Rˣ) {i : ℤ} {a : R}
    (ha : a ∈ extendedPiece F i) : evalParam F t (single ha) = ((t ^ i : Rˣ) : R) * a := by
  rw [evalParam_def, evalInvParam_single, inv_inv]

/-- Support-sum formula `∑ i, t^i * coeff i` for `evalParam F t`. -/
theorem evalParam_eq_sum (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) (p : extendedRees F) :
    evalParam F t p =
      ∑ i ∈ (p : R[T;T⁻¹]).coeff.support, ((t ^ i : Rˣ) : R) * (p : R[T;T⁻¹]).coeff i := by
  simpa only [evalParam_def, inv_inv] using evalInvParam_eq_sum F t⁻¹ p

/-- Surjectivity of `evalParam F t` onto `R`. -/
theorem evalParam_surjective (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    Function.Surjective (evalParam F t) := evalInvParam_surjective F t⁻¹

private lemma coeff_rescale (t : Rˣ) (p : R[T;T⁻¹]) (n : ℤ) :
    (LaurentPolynomial.rescale R t p).coeff n = ((t ^ n : Rˣ) : R) * p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T m a =>
    rw [map_mul, LaurentPolynomial.rescale_C, LaurentPolynomial.rescale_T, ← mul_assoc,
      ← map_mul, mul_comm a, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [mul_zero]

private lemma rescale_mem_extendedRees {F : ℕ → Ideal R} [IsMulFiltration F] (t : Rˣ)
    (p : extendedRees F) : LaurentPolynomial.rescale R t (p : R[T;T⁻¹]) ∈ extendedRees F :=
  mem_extendedRees_iff.mpr fun n ↦ coeff_rescale t (p : R[T;T⁻¹]) n ▸
    (extendedPiece F n).mul_mem_left _ (coeff_mem_extendedPiece p n)

private noncomputable def zoomAlgHom (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    extendedRees F →ₐ[R] extendedRees F :=
  ((LaurentPolynomial.rescale R t).comp (extendedRees F).val).codRestrict (extendedRees F)
    (rescale_mem_extendedRees t)

private lemma zoomAlgHom_comp (F : ℕ → Ideal R) [IsMulFiltration F] (s t : Rˣ) :
    (zoomAlgHom F s).comp (zoomAlgHom F t) = zoomAlgHom F (s * t) :=
  AlgHom.ext fun p ↦ Subtype.ext (LaurentPolynomial.rescale_rescale s t (p : R[T;T⁻¹]))

private lemma zoomAlgHom_one (F : ℕ → Ideal R) [IsMulFiltration F] :
    zoomAlgHom F 1 = AlgHom.id R (extendedRees F) :=
  AlgHom.ext fun p ↦ Subtype.ext (DFunLike.congr_fun LaurentPolynomial.rescale_one (p : R[T;T⁻¹]))

/-- Algebraic `Rˣ`-zoom automorphism `zoomAut F t : extendedRees F ≃ₐ[R] extendedRees F` scaling
degree-`i` elements by `t ^ i` (`invParam F ↦ t⁻¹ • invParam F`). -/
noncomputable def zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    extendedRees F ≃ₐ[R] extendedRees F :=
  AlgEquiv.ofAlgHom (zoomAlgHom F t) (zoomAlgHom F t⁻¹)
    (by rw [zoomAlgHom_comp, mul_inv_cancel, zoomAlgHom_one])
    (by rw [zoomAlgHom_comp, inv_mul_cancel, zoomAlgHom_one])

@[simp] theorem coeff_zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) (p : extendedRees F)
    (n : ℤ) : (zoomAut F t p : R[T;T⁻¹]).coeff n = ((t ^ n : Rˣ) : R) * (p : R[T;T⁻¹]).coeff n :=
  coeff_rescale t (p : R[T;T⁻¹]) n

@[simp] theorem zoomAut_single {F : ℕ → Ideal R} [IsMulFiltration F] (t : Rˣ) {i : ℤ} {a : R}
    (ha : a ∈ extendedPiece F i) : zoomAut F t (single ha) = ((t ^ i : Rˣ) : R) • single ha := by
  apply Subtype.ext
  change LaurentPolynomial.rescale R t (LaurentPolynomial.C a * LaurentPolynomial.T i) = _
  rw [map_mul, LaurentPolynomial.rescale_C, LaurentPolynomial.rescale_T, ← mul_assoc, ← map_mul,
    mul_comm a, smul_single, coe_single]

/-- Monomial-form action of `zoomAut F t` on `single ha`. -/
theorem zoomAut_single_eq_single {F : ℕ → Ideal R} [IsMulFiltration F] (t : Rˣ) {i : ℤ} {a : R}
    (ha : a ∈ extendedPiece F i) :
    zoomAut F t (single ha) = single ((extendedPiece F i).mul_mem_left ((t ^ i : Rˣ) : R) ha) := by
  rw [zoomAut_single, smul_single]

/-- Nonnegative-degree specialization of `zoomAut_single`. -/
theorem zoomAut_single_natCast {F : ℕ → Ideal R} [IsMulFiltration F] (t : Rˣ) {i : ℕ} {a : R}
    (ha : a ∈ extendedPiece F i) : zoomAut F t (single ha) = ((t : R) ^ i) • single ha := by
  rw [zoomAut_single, zpow_natCast, Units.val_pow_eq_pow_val]

@[simp] theorem zoomAut_invParam (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    zoomAut F t (invParam F) = ((t⁻¹ : Rˣ) : R) • invParam F := by
  rw [invParam_eq_single F, zoomAut_single, zpow_neg_one]

/-- Identity law `zoomAut F 1 = AlgEquiv.refl`. -/
@[simp] theorem zoomAut_one (F : ℕ → Ideal R) [IsMulFiltration F] : zoomAut F 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun p ↦ DFunLike.congr_fun (zoomAlgHom_one F) p

/-- Multiplicativity `zoomAut F (s * t) = zoomAut F s * zoomAut F t`. -/
theorem zoomAut_mul (F : ℕ → Ideal R) [IsMulFiltration F] (s t : Rˣ) :
    zoomAut F (s * t) = zoomAut F s * zoomAut F t :=
  AlgEquiv.ext fun p ↦ DFunLike.congr_fun (zoomAlgHom_comp F s t).symm p

@[simp] theorem zoomAut_zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (s t : Rˣ)
    (p : extendedRees F) : zoomAut F s (zoomAut F t p) = zoomAut F (s * t) p :=
  DFunLike.congr_fun (zoomAlgHom_comp F s t) p

@[simp] theorem zoomAut_symm (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    (zoomAut F t).symm = zoomAut F t⁻¹ :=
  AlgEquiv.ext fun p ↦ (AlgEquiv.symm_apply_eq _).mpr
    (by rw [zoomAut_zoomAut, mul_inv_cancel, zoomAut_one]; rfl)

/-- Generic-fiber equivariance `evalInvParam F c (zoomAut F t p) = evalInvParam F (t⁻¹ * c) p`. -/
@[simp] theorem evalInvParam_zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (c t : Rˣ)
    (p : extendedRees F) : evalInvParam F c (zoomAut F t p) = evalInvParam F (t⁻¹ * c) p := by
  conv_lhs => rw [as_sum_support p]
  conv_rhs => rw [as_sum_support p]
  simp only [map_sum, zoomAut_single_eq_single, evalInvParam_single, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hunit : (t⁻¹ * c)⁻¹ = c⁻¹ * t := by rw [mul_inv_rev, inv_inv]
  rw [hunit, mul_zpow, Units.val_mul]

@[simp] theorem evalParam_zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (s t : Rˣ)
    (p : extendedRees F) : evalParam F s (zoomAut F t p) = evalParam F (t * s) p := by
  rw [evalParam_def, evalParam_def, evalInvParam_zoomAut, mul_inv_rev, mul_comm s⁻¹ t⁻¹]

private lemma single_natCast_sub_algebraMap_mem_span_invParam_sub_one
    {F : ℕ → Ideal R} [hF : IsMulFiltration F] (n : ℕ) {a : R} (ha : a ∈ F n) :
    single (mem_extendedPiece_natCast ha) -
        algebraMap R (extendedRees F) a ∈ Ideal.span {invParam F - 1} := by
  induction n generalizing a with
  | zero =>
    have h0 : single (mem_extendedPiece_natCast ha) = algebraMap R (extendedRees F) a := by
      apply Subtype.ext
      rw [coe_single, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one,
        LaurentPolynomial.C_eq_algebraMap, Subalgebra.coe_algebraMap]
    rw [h0, sub_self]; exact zero_mem _
  | succ k ih =>
    have hak : a ∈ F k := hF.antitone (Nat.le_succ k) ha
    let sk : extendedRees F := single (mem_extendedPiece_natCast hak)
    let sk1 : extendedRees F := single (mem_extendedPiece_natCast ha)
    have hstep : sk - sk1 = (invParam F - 1) * sk1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_sub, coe_single (F := F),
        coe_single (F := F), coe_invParam, OneMemClass.coe_one, sub_mul, one_mul,
        LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc]
      rw [show ((k + 1 : ℕ) : ℤ) + -1 = (k : ℤ) by omega]
    have hmem : sk1 - sk ∈ Ideal.span {invParam F - 1} := by
      rw [← neg_sub sk sk1, hstep]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hsum := add_mem hmem (ih hak)
    rwa [sub_add_sub_cancel] at hsum

private lemma single_sub_algebraMap_mem_span_invParam_sub_one {F : ℕ → Ideal R}
    [IsMulFiltration F] {n : ℤ} {a : R} (ha : a ∈ extendedPiece F n) :
    single ha - algebraMap R (extendedRees F) a ∈ Ideal.span {invParam F - 1} := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [single_congr rfl ha (mem_extendedPiece_natCast (mem_of_mem_extendedPiece_natCast ha))]
    exact single_natCast_sub_algebraMap_mem_span_invParam_sub_one n
      (mem_of_mem_extendedPiece_natCast ha)
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
    have hrewrite : single ha - algebraMap R (extendedRees F) a =
        algebraMap R (extendedRees F) a * (invParam F ^ m - 1) := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_sub, coe_single,
        Subalgebra.coe_algebraMap, coe_invParam_pow, OneMemClass.coe_one, mul_sub, mul_one,
        LaurentPolynomial.C_eq_algebraMap]
    rw [hrewrite, ← geom_sum_mul (invParam F) m]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

private lemma ker_evalInvParam_one (F : ℕ → Ideal R) [IsMulFiltration F] :
    RingHom.ker (evalInvParam F 1) = Ideal.span {invParam F - 1} := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hp
    have hdecomp : p - algebraMap R (extendedRees F) (evalInvParam F 1 p) =
        ∑ n ∈ (p : R[T;T⁻¹]).coeff.support,
          (single (coeff_mem_extendedPiece p n) -
            algebraMap R (extendedRees F) ((p : R[T;T⁻¹]).coeff n)) := by
      conv_lhs => rw [as_sum_support p]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by simp
    have hmem : p - algebraMap R (extendedRees F) (evalInvParam F 1 p) ∈
        Ideal.span {invParam F - 1} := hdecomp ▸ Ideal.sum_mem _ fun n _ ↦
      single_sub_algebraMap_mem_span_invParam_sub_one (coeff_mem_extendedPiece p n)
    simpa [hp] using hmem
  · rintro g (rfl : g = invParam F - 1)
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, evalInvParam_invParam, Units.val_one, map_one,
      sub_self]

/-- For every unit `c : Rˣ`, the kernel of `evalInvParam F c` is
`Ideal.span {invParam F - algebraMap R (extendedRees F) (c : R)}`. -/
theorem ker_evalInvParam (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) :
    RingHom.ker (evalInvParam F c) =
      Ideal.span {invParam F - algebraMap R (extendedRees F) (c : R)} := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hp
    have hp1 : zoomAut F c⁻¹ p ∈ RingHom.ker (evalInvParam F 1) := by
      rw [RingHom.mem_ker, evalInvParam_zoomAut, inv_inv, mul_one, hp]
    rw [ker_evalInvParam_one, Ideal.mem_span_singleton] at hp1
    obtain ⟨q, hq⟩ := hp1
    have hp_eq : p = zoomAut F c (invParam F - 1) * zoomAut F c q := by
      have happ := congrArg (zoomAut F c) hq
      rw [zoomAut_zoomAut, mul_inv_cancel, zoomAut_one, map_mul] at happ
      exact happ
    have hgen : zoomAut F c (invParam F - 1) =
        algebraMap R (extendedRees F) ((c⁻¹ : Rˣ) : R) *
          (invParam F - algebraMap R (extendedRees F) (c : R)) := by
      rw [map_sub, map_one, zoomAut_invParam, Algebra.smul_def, mul_sub, ← map_mul,
        Units.inv_mul, map_one]
    rw [Ideal.mem_span_singleton, hp_eq, hgen, mul_assoc]
    exact ⟨algebraMap R (extendedRees F) ((c⁻¹ : Rˣ) : R) * zoomAut F c q, by ring⟩
  · rintro g (rfl : g = invParam F - algebraMap R (extendedRees F) (c : R))
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, evalInvParam_invParam,
      evalInvParam_algebraMap, sub_self]

/-- Canonical `R`-algebra isomorphism
`(extendedRees F ⧸ Ideal.span {invParam F - algebraMap R _ (c : R)}) ≃ₐ[R] R` identifying the
generic fiber at `u = c` (`c : Rˣ`) with `R`. -/
noncomputable def quotientInvParamSubEquiv (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ) :
    (extendedRees F ⧸ Ideal.span {invParam F - algebraMap R (extendedRees F) (c : R)}) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (ker_evalInvParam F c).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (evalInvParam_algebraMap F c))

@[simp] theorem quotientInvParamSubEquiv_mk (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ)
    (p : extendedRees F) :
    quotientInvParamSubEquiv F c (Ideal.Quotient.mk _ p) = evalInvParam F c p := (rfl)

@[simp] theorem quotientInvParamSubEquiv_symm_apply (F : ℕ → Ideal R) [IsMulFiltration F] (c : Rˣ)
    (r : R) : (quotientInvParamSubEquiv F c).symm r =
      Ideal.Quotient.mk _ (algebraMap R (extendedRees F) r) := (rfl)

private noncomputable def gradedZoomAlgHom (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    AssociatedGraded F →ₐ[R] AssociatedGraded F :=
  DirectSum.toAlgebra R (GradedPiece F) (B := AssociatedGraded F)
    (fun i ↦ ((t : R) ^ i) • DirectSum.lof R ℕ (GradedPiece F) i)
    (by rw [LinearMap.smul_apply, pow_zero, one_smul, DirectSum.lof_eq_of, DirectSum.one_def])
    (fun {i j} x y ↦ by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, DirectSum.lof_eq_of,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, ← DirectSum.of_mul_of, pow_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_smul])

private lemma gradedZoomAlgHom_of (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) (i : ℕ)
    (z : GradedPiece F i) : gradedZoomAlgHom F t (DirectSum.of (GradedPiece F) i z) =
      ((t : R) ^ i) • DirectSum.of (GradedPiece F) i z :=
  DirectSum.toAddMonoid_of
    (fun k ↦ (((t : R) ^ k) • DirectSum.lof R ℕ (GradedPiece F) k).toAddMonoidHom) i z

private lemma gradedZoomAlgHom_comp (F : ℕ → Ideal R) [IsMulFiltration F] (s t : Rˣ) :
    (gradedZoomAlgHom F s).comp (gradedZoomAlgHom F t) = gradedZoomAlgHom F (s * t) :=
  DirectSum.algHom_ext R (GradedPiece F) fun i z ↦ by
    simp only [AlgHom.comp_apply, gradedZoomAlgHom_of, map_smul, smul_smul, Units.val_mul,
      mul_pow]
    rw [mul_comm ((t : R) ^ i)]

private lemma gradedZoomAlgHom_one (F : ℕ → Ideal R) [IsMulFiltration F] :
    gradedZoomAlgHom F 1 = AlgHom.id R (AssociatedGraded F) :=
  DirectSum.algHom_ext R (GradedPiece F) fun i z ↦ by
    simp only [gradedZoomAlgHom_of, Units.val_one, one_pow, one_smul, AlgHom.id_apply]

/-- Induced `Rˣ`-zoom `R`-algebra automorphism on `AssociatedGraded F`, scaling degree `i` by
`(t : R) ^ i`. -/
noncomputable def gradedZoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    AssociatedGraded F ≃ₐ[R] AssociatedGraded F :=
  AlgEquiv.ofAlgHom (gradedZoomAlgHom F t) (gradedZoomAlgHom F t⁻¹)
    (by rw [gradedZoomAlgHom_comp, mul_inv_cancel, gradedZoomAlgHom_one])
    (by rw [gradedZoomAlgHom_comp, inv_mul_cancel, gradedZoomAlgHom_one])

@[simp] theorem gradedZoomAut_of (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) (i : ℕ)
    (z : GradedPiece F i) : gradedZoomAut F t (DirectSum.of (GradedPiece F) i z) =
      ((t : R) ^ i) • DirectSum.of (GradedPiece F) i z :=
  gradedZoomAlgHom_of F t i z

@[simp] theorem gradedZoomAut_mk (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) (i : ℕ) (a : R)
    (ha : a ∈ F i) : gradedZoomAut F t (AssociatedGraded.mk F i a ha) =
      AssociatedGraded.mk F i ((t : R) ^ i * a) ((F i).mul_mem_left _ ha) := by
  rw [AssociatedGraded.mk_def, gradedZoomAut_of, ← AssociatedGraded.mk_def,
    AssociatedGraded.mk_smul]

@[simp] theorem gradedZoomAut_one (F : ℕ → Ideal R) [IsMulFiltration F] :
    gradedZoomAut F 1 = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (gradedZoomAlgHom_one F) x

/-- Multiplicativity `gradedZoomAut F (s * t) = gradedZoomAut F s * gradedZoomAut F t`. -/
theorem gradedZoomAut_mul (F : ℕ → Ideal R) [IsMulFiltration F] (s t : Rˣ) :
    gradedZoomAut F (s * t) = gradedZoomAut F s * gradedZoomAut F t :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (gradedZoomAlgHom_comp F s t).symm x

@[simp] theorem gradedZoomAut_symm (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    (gradedZoomAut F t).symm = gradedZoomAut F t⁻¹ :=
  AlgEquiv.ext fun x ↦ (AlgEquiv.symm_apply_eq _).mpr <| by
    change x = (gradedZoomAut F t * gradedZoomAut F t⁻¹) x
    rw [← gradedZoomAut_mul, mul_inv_cancel, gradedZoomAut_one]; rfl

/-- Special-fiber equivariance: `toAssociatedGraded F` intertwines `zoomAut F t` with
`gradedZoomAut F t`. -/
@[simp] theorem toAssociatedGraded_zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ)
    (p : extendedRees F) :
    toAssociatedGraded F (zoomAut F t p) = gradedZoomAut F t (toAssociatedGraded F p) := by
  conv_lhs => rw [as_sum_support p]
  conv_rhs => rw [as_sum_support p]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [zoomAut_single_natCast, map_smul, toAssociatedGraded_single_natCast,
      AssociatedGraded.mk_smul, gradedZoomAut_mk]
  · rw [zoomAut_single_eq_single, toAssociatedGraded_single_of_neg (lt_of_not_ge hn),
      toAssociatedGraded_single_of_neg (lt_of_not_ge hn), map_zero]

/-- Algebra-homomorphism form of special-fiber zoom equivariance. -/
theorem toAssociatedGraded_comp_zoomAut (F : ℕ → Ideal R) [IsMulFiltration F] (t : Rˣ) :
    (toAssociatedGraded F).comp (zoomAut F t).toAlgHom =
      (gradedZoomAut F t).toAlgHom.comp (toAssociatedGraded F) :=
  AlgHom.ext (toAssociatedGraded_zoomAut F t)

end FibersAndZoom

/-! ### Functoriality along filtered `S`-algebra homomorphisms -/

section Functoriality

variable {S R R' R'' : Type*} [CommSemiring S] [CommRing R] [CommRing R'] [CommRing R'']
  [Algebra S R] [Algebra S R'] [Algebra S R'']

/-- A filtered homomorphism `φ` (`∀ n, (F n).map φ ≤ F' n`) maps `extendedPiece F n` into
`extendedPiece F' n` for every `n : ℤ`. -/
theorem map_mem_extendedPiece {F : ℕ → Ideal R} {F' : ℕ → Ideal R'} {φ : R →ₐ[S] R'}
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) {n : ℤ} {a : R} (ha : a ∈ extendedPiece F n) :
    φ a ∈ extendedPiece F' n := by
  by_cases hn : 0 ≤ n
  · rw [extendedPiece_of_nonneg F hn] at ha; rw [extendedPiece_of_nonneg F' hn]
    exact hφ n.toNat (Ideal.mem_map_of_mem φ ha)
  · rw [extendedPiece_of_neg (lt_of_not_ge hn)]; exact Submodule.mem_top

private lemma mapAlgHom_mem_extendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (p : extendedRees F) :
    AddMonoidAlgebra.mapAlgHom ℤ φ (p : R[T;T⁻¹]) ∈ extendedRees F' :=
  mem_extendedRees_iff.mpr fun n ↦ map_mem_extendedPiece hφ (coeff_mem_extendedPiece p n)

/-- Induced `S`-algebra homomorphism `extendedRees F →ₐ[S] extendedRees F'` along a filtered
`S`-algebra homomorphism `φ : R →ₐ[S] R'` satisfying `∀ n, (F n).map φ ≤ F' n`. -/
noncomputable def mapExtendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) : extendedRees F →ₐ[S] extendedRees F' :=
  ((AddMonoidAlgebra.mapAlgHom ℤ φ).comp ((extendedRees F).val.restrictScalars S)).codRestrict
    ((extendedRees F').restrictScalars S) (mapAlgHom_mem_extendedRees φ hφ)

@[simp] theorem coe_mapExtendedRees_apply {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (p : extendedRees F) :
    (mapExtendedRees φ hφ p : R'[T;T⁻¹]) = AddMonoidAlgebra.mapAlgHom ℤ φ (p : R[T;T⁻¹]) := (rfl)

/-- The `n`-th Laurent coefficient of `mapExtendedRees φ hφ p` is `φ (p.coeff n)`. -/
theorem coeff_mapExtendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (p : extendedRees F) (n : ℤ) :
    (mapExtendedRees φ hφ p : R'[T;T⁻¹]).coeff n = φ ((p : R[T;T⁻¹]).coeff n) := (rfl)

@[simp] theorem mapExtendedRees_single {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) {n : ℤ} {a : R} (ha : a ∈ extendedPiece F n) :
    mapExtendedRees φ hφ (single ha) = single (map_mem_extendedPiece hφ ha) := by
  apply Subtype.ext
  rw [coe_mapExtendedRees_apply, coe_single, coe_single, map_mul, LaurentPolynomial.mapAlgHom_C,
    LaurentPolynomial.mapAlgHom_T]

@[simp] theorem mapExtendedRees_invParam {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) : mapExtendedRees φ hφ (invParam F) = invParam F' := by
  apply Subtype.ext
  rw [coe_mapExtendedRees_apply, coe_invParam, coe_invParam, LaurentPolynomial.mapAlgHom_T]

@[simp] theorem mapExtendedRees_algebraMap {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (r : R) :
    mapExtendedRees φ hφ (algebraMap R (extendedRees F) r) =
      algebraMap R' (extendedRees F') (φ r) := by
  apply Subtype.ext
  rw [coe_mapExtendedRees_apply, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    ← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.C_eq_algebraMap,
    LaurentPolynomial.mapAlgHom_C]

@[simp] theorem mapExtendedRees_id {F : ℕ → Ideal R} [IsMulFiltration F]
    (h : ∀ n : ℕ, (F n).map (AlgHom.id S R) ≤ F n := fun n ↦ (Ideal.map_id (F n)).le) :
    mapExtendedRees (AlgHom.id S R) h = AlgHom.id S (extendedRees F) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun _ ↦ rfl

/-- Composition law for `mapExtendedRees` along filtered `S`-algebra homomorphisms. -/
theorem mapExtendedRees_comp {F : ℕ → Ideal R} {F' : ℕ → Ideal R'} {F'' : ℕ → Ideal R''}
    [IsMulFiltration F] [IsMulFiltration F'] [IsMulFiltration F'']
    (ψ : R' →ₐ[S] R'') (hψ : ∀ n : ℕ, (F' n).map ψ ≤ F'' n)
    (φ : R →ₐ[S] R') (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n)
    (hψφ : ∀ n : ℕ, (F n).map (ψ.comp φ) ≤ F'' n := fun n ↦ by
      change (F n).map (ψ.toRingHom.comp φ.toRingHom) ≤ F'' n
      rw [← Ideal.map_map]; exact (Ideal.map_mono (hφ n)).trans (hψ n)) :
    (mapExtendedRees ψ hψ).comp (mapExtendedRees φ hφ) = mapExtendedRees (ψ.comp φ) hψφ :=
  AlgHom.ext fun _ ↦ Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun _ ↦ rfl

private noncomputable def mapGradedPieceSemilinear {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    (φ : R →ₐ[S] R') (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (n : ℕ) :
    GradedPiece F n →ₛₗ[φ.toRingHom] GradedPiece F' n :=
  Submodule.mapQ _ _
    ((φ.toRingHom.toSemilinearMap.domRestrict (F n)).codRestrict (F' n) fun x ↦
      hφ n (Ideal.mem_map_of_mem φ x.2))
    fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
      exact hφ (n + 1) (Ideal.mem_map_of_mem φ hx)

private lemma mapGradedPieceSemilinear_mk {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    (φ : R →ₐ[S] R') (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (n : ℕ) (x : ↥(F n)) :
    mapGradedPieceSemilinear φ hφ n (gradedMk F n x) =
      gradedMk F' n ⟨φ x.1, hφ n (Ideal.mem_map_of_mem φ x.2)⟩ := (rfl)

private noncomputable def mapAssociatedGradedRingHom {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [hF : IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) : AssociatedGraded F →+* AssociatedGraded F' :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (GradedPiece F') n).comp
      (mapGradedPieceSemilinear φ hφ n).toAddMonoidHom)
    (by
      have h0 : DirectSum.of (GradedPiece F) 0 GradedMonoid.GOne.one =
          DirectSum.of (GradedPiece F) 0
            (gradedMk F 0 ⟨1, hF.zero_eq_top ▸ Submodule.mem_top⟩) := by
        rw [← DirectSum.one_def, ← AssociatedGraded.mk_def, AssociatedGraded.mk_zero_one F]
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, DirectSum.of_injective 0 h0,
        mapGradedPieceSemilinear_mk, ← AssociatedGraded.mk_def, ← AssociatedGraded.mk_zero_one F']
      exact (AssociatedGraded.mk_eq_mk_iff F' 0 _ _).mpr
        (by rw [map_one, sub_self]; exact zero_mem _))
    (fun {i j} x y ↦ by
      obtain ⟨x, rfl⟩ := gradedMk_surjective F i x; obtain ⟨y, rfl⟩ := gradedMk_surjective F j y
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, gradedGMul_mul,
        gradedMul_mk, mapGradedPieceSemilinear_mk, ← AssociatedGraded.mk_def,
        AssociatedGraded.mk_mul_mk, map_mul])

private lemma mapAssociatedGradedRingHom_mk {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (n : ℕ) (a : R) (ha : a ∈ F n) :
    mapAssociatedGradedRingHom φ hφ (AssociatedGraded.mk F n a ha) =
      AssociatedGraded.mk F' n (φ a) (hφ n (Ideal.mem_map_of_mem φ ha)) := by
  rw [mapAssociatedGradedRingHom, AssociatedGraded.mk_def, DirectSum.toSemiring_of]
  rfl

/-- Induced `S`-algebra homomorphism `AssociatedGraded F →ₐ[S] AssociatedGraded F'` along a
filtered `S`-algebra homomorphism `φ : R →ₐ[S] R'` satisfying `∀ n, (F n).map φ ≤ F' n`. -/
noncomputable def mapAssociatedGradedAlgHom {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) : AssociatedGraded F →ₐ[S] AssociatedGraded F' :=
  { mapAssociatedGradedRingHom φ hφ with
    commutes' s := by
      rw [IsScalarTower.algebraMap_apply S R (AssociatedGraded F) s,
        IsScalarTower.algebraMap_apply S R' (AssociatedGraded F') s,
        ← AssociatedGraded.mk_zero_eq_algebraMap F, ← AssociatedGraded.mk_zero_eq_algebraMap F']
      change mapAssociatedGradedRingHom φ hφ _ = _
      rw [mapAssociatedGradedRingHom_mk]
      exact (AssociatedGraded.mk_eq_mk_iff F' 0 _ _).mpr
        (by rw [AlgHom.commutes, sub_self]; exact zero_mem _) }

@[simp] theorem mapAssociatedGradedAlgHom_mk {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (n : ℕ) (a : R) (ha : a ∈ F n) :
    mapAssociatedGradedAlgHom φ hφ (AssociatedGraded.mk F n a ha) =
      AssociatedGraded.mk F' n (φ a) (hφ n (Ideal.mem_map_of_mem φ ha)) :=
  mapAssociatedGradedRingHom_mk φ hφ n a ha

@[simp] theorem mapAssociatedGradedAlgHom_algebraMap {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (r : R) :
    mapAssociatedGradedAlgHom φ hφ (algebraMap R (AssociatedGraded F) r) =
      algebraMap R' (AssociatedGraded F') (φ r) := by
  rw [← AssociatedGraded.mk_zero_eq_algebraMap F, mapAssociatedGradedAlgHom_mk,
    AssociatedGraded.mk_zero_eq_algebraMap F']

@[simp] theorem mapAssociatedGradedAlgHom_id {F : ℕ → Ideal R} [IsMulFiltration F]
    (h : ∀ n : ℕ, (F n).map (AlgHom.id S R) ≤ F n := fun n ↦ (Ideal.map_id (F n)).le) :
    mapAssociatedGradedAlgHom (AlgHom.id S R) h = AlgHom.id S (AssociatedGraded F) :=
  AlgHom.toRingHom_injective <| AssociatedGraded.ringHom_ext fun _ _ _ ↦ by simp

/-- Composition law for `mapAssociatedGradedAlgHom` along filtered `S`-algebra homomorphisms. -/
theorem mapAssociatedGradedAlgHom_comp {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    {F'' : ℕ → Ideal R''} [IsMulFiltration F] [IsMulFiltration F'] [IsMulFiltration F'']
    (ψ : R' →ₐ[S] R'') (hψ : ∀ n : ℕ, (F' n).map ψ ≤ F'' n)
    (φ : R →ₐ[S] R') (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n)
    (hψφ : ∀ n : ℕ, (F n).map (ψ.comp φ) ≤ F'' n := fun n ↦ by
      change (F n).map (ψ.toRingHom.comp φ.toRingHom) ≤ F'' n
      rw [← Ideal.map_map]; exact (Ideal.map_mono (hφ n)).trans (hψ n)) :
    (mapAssociatedGradedAlgHom ψ hψ).comp (mapAssociatedGradedAlgHom φ hφ) =
      mapAssociatedGradedAlgHom (ψ.comp φ) hψφ :=
  AlgHom.toRingHom_injective <| AssociatedGraded.ringHom_ext fun _ _ _ ↦ by simp

/-- `mapExtendedRees` and `mapAssociatedGradedAlgHom` intertwine `toAssociatedGraded`. -/
@[simp] theorem toAssociatedGraded_mapExtendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (p : extendedRees F) :
    toAssociatedGraded F' (mapExtendedRees φ hφ p) =
      mapAssociatedGradedAlgHom φ hφ (toAssociatedGraded F p) := by
  conv_lhs => rw [as_sum_support p]
  conv_rhs => rw [as_sum_support p]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [mapExtendedRees_single, toAssociatedGraded_single_natCast,
      toAssociatedGraded_single_natCast, mapAssociatedGradedAlgHom_mk]
  · rw [mapExtendedRees_single, toAssociatedGraded_single_of_neg (lt_of_not_ge hn),
      toAssociatedGraded_single_of_neg (lt_of_not_ge hn), map_zero]

/-- Bundled `S`-algebra homomorphism form of `toAssociatedGraded_mapExtendedRees`. -/
theorem toAssociatedGraded_comp_mapExtendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) :
    ((toAssociatedGraded F').restrictScalars S).comp (mapExtendedRees φ hφ) =
      (mapAssociatedGradedAlgHom φ hφ).comp ((toAssociatedGraded F).restrictScalars S) :=
  AlgHom.ext (toAssociatedGraded_mapExtendedRees φ hφ)

/-- `mapExtendedRees` intertwines `evalInvParam` at any unit `c : Rˣ` mapped via `φ`. -/
@[simp] theorem evalInvParam_mapExtendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (c : Rˣ) (p : extendedRees F) :
    evalInvParam F' (Units.map (φ : R →* R') c) (mapExtendedRees φ hφ p) =
      φ (evalInvParam F c p) := by
  conv_lhs => rw [as_sum_support p]
  conv_rhs => rw [as_sum_support p]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mapExtendedRees_single, evalInvParam_single, evalInvParam_single, map_mul, ← map_inv,
    ← map_zpow, Units.coe_map]
  rfl

/-- Base-scalar unit specialization of `evalInvParam_mapExtendedRees` for `c : Sˣ`. -/
theorem evalInvParam_algebraMap_mapExtendedRees {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (c : Sˣ) (p : extendedRees F) :
    evalInvParam F' (Units.map (algebraMap S R').toMonoidHom c) (mapExtendedRees φ hφ p) =
      φ (evalInvParam F (Units.map (algebraMap S R).toMonoidHom c) p) := by
  have hunit : Units.map (algebraMap S R').toMonoidHom c =
      Units.map (φ : R →* R') (Units.map (algebraMap S R).toMonoidHom c) := by
    ext; exact (φ.commutes (c : S)).symm
  rw [hunit, evalInvParam_mapExtendedRees]

/-- `mapExtendedRees` intertwines `zoomAut` for any unit `t : Rˣ` mapped via `φ`. -/
@[simp] theorem mapExtendedRees_zoomAut {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (t : Rˣ) (p : extendedRees F) :
    mapExtendedRees φ hφ (zoomAut F t p) =
      zoomAut F' (Units.map (φ : R →* R') t) (mapExtendedRees φ hφ p) := by
  ext n : 2
  rw [coeff_mapExtendedRees, coeff_zoomAut, coeff_zoomAut, coeff_mapExtendedRees, map_mul,
    ← map_zpow, Units.coe_map]
  rfl

/-- Base-scalar unit specialization of `mapExtendedRees_zoomAut` for `t : Sˣ`. -/
theorem mapExtendedRees_zoomAut_algebraMap {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F'] (φ : R →ₐ[S] R')
    (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (t : Sˣ) (p : extendedRees F) :
    mapExtendedRees φ hφ (zoomAut F (Units.map (algebraMap S R).toMonoidHom t) p) =
      zoomAut F' (Units.map (algebraMap S R').toMonoidHom t) (mapExtendedRees φ hφ p) := by
  have hunit : Units.map (algebraMap S R').toMonoidHom t =
      Units.map (φ : R →* R') (Units.map (algebraMap S R).toMonoidHom t) := by
    ext; exact (φ.commutes (t : S)).symm
  rw [hunit, mapExtendedRees_zoomAut]

/-- `mapAssociatedGradedAlgHom` intertwines `gradedZoomAut` for any unit `t : Rˣ`. -/
@[simp] theorem mapAssociatedGradedAlgHom_gradedZoomAut {F : ℕ → Ideal R} {F' : ℕ → Ideal R'}
    [IsMulFiltration F] [IsMulFiltration F']
    (φ : R →ₐ[S] R') (hφ : ∀ n : ℕ, (F n).map φ ≤ F' n) (t : Rˣ) (x : AssociatedGraded F) :
    mapAssociatedGradedAlgHom φ hφ (gradedZoomAut F t x) =
      gradedZoomAut F' (Units.map (φ : R →* R') t) (mapAssociatedGradedAlgHom φ hφ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i z =>
    obtain ⟨⟨a, ha⟩, rfl⟩ := gradedMk_surjective F i z
    rw [← AssociatedGraded.mk_def, gradedZoomAut_mk, mapAssociatedGradedAlgHom_mk,
      mapAssociatedGradedAlgHom_mk, gradedZoomAut_mk]
    congr 1; rw [map_mul, map_pow, Units.coe_map]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Functoriality

/-! ### Non-adic `[Nontrivial]` witnesses on `Ideal.shiftedTwoMulFiltration` over `ℤ` -/

section NonAdicWitnesses

/-- Any multiplicative ideal filtration `F` not Veronese-adic at `1` is proper (`F 1 ≠ ⊤`). -/
theorem isProperFiltration_of_not_isVeroneseAdic_one {R : Type*} [CommSemiring R]
    {F : ℕ → Ideal R} [IsMulFiltration F] (h : ¬ Ideal.IsVeroneseAdic F 1) :
    Ideal.IsProperFiltration F := by
  rw [Ideal.isProperFiltration_iff]; intro htop
  refine h ((Ideal.isVeroneseAdic_iff F 1).mpr fun n ↦ ?_)
  have hle : (F 1) ^ n ≤ F (n * 1) := by rw [mul_one]; exact IsMulFiltration.pow_le le_rfl n
  rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top] at hle ⊢
  exact top_unique hle

/-- Non-adic special-fiber witness over `ℤ`: `Ideal.shiftedTwoMulFiltration` is not equal to any
adic filtration `fun n ↦ I ^ n`, `(T 1 : ℤ[T;T⁻¹]) ∉ extendedRees Ideal.shiftedTwoMulFiltration`,
and both sides of `quotientInvParamEquivAssociatedGraded Ideal.shiftedTwoMulFiltration` are
nontrivial rings. -/
theorem shiftedTwoMulFiltration_ne_pow_and_specialFiber_nontrivial :
    (∀ I : Ideal ℤ, Ideal.shiftedTwoMulFiltration ≠ fun n ↦ I ^ n) ∧
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ∉ extendedRees Ideal.shiftedTwoMulFiltration ∧
      Nontrivial (AssociatedGraded Ideal.shiftedTwoMulFiltration) ∧
      Nontrivial
        (extendedRees Ideal.shiftedTwoMulFiltration ⧸
          Ideal.span {invParam Ideal.shiftedTwoMulFiltration}) := by
  have hprop : Ideal.shiftedTwoMulFiltration 1 ≠ ⊤ :=
    (Ideal.isProperFiltration_iff _).mp
      (isProperFiltration_of_not_isVeroneseAdic_one
        Ideal.not_isVeroneseAdic_shiftedTwoMulFiltration)
  have h1not : (1 : ℤ) ∉ Ideal.shiftedTwoMulFiltration 1 :=
    fun h1 ↦ hprop (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hNontrivGr : Nontrivial (AssociatedGraded Ideal.shiftedTwoMulFiltration) :=
    ⟨1, 0, fun h10 ↦ h1not <| by
      rw [← AssociatedGraded.mk_zero_one Ideal.shiftedTwoMulFiltration,
        AssociatedGraded.mk_eq_zero_iff] at h10
      exact h10⟩
  refine ⟨fun I hI ↦ Ideal.not_isVeroneseAdic_shiftedTwoMulFiltration
    (hI ▸ Ideal.isVeroneseAdic_pow I 1), fun hT ↦ h1not ?_, hNontrivGr,
    (quotientInvParamEquivAssociatedGraded Ideal.shiftedTwoMulFiltration).toEquiv.nontrivial⟩
  have hcoeff := mem_extendedRees_iff_nat.mp hT 1
  rwa [Nat.cast_one, LaurentPolynomial.T_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    at hcoeff

/-- Non-adic generic-fiber and zoom witness over `ℤ` on `Ideal.shiftedTwoMulFiltration`: every
unit fiber `extendedRees F ⧸ (invParam F - c)` (`c : ℤˣ`) is nontrivial and isomorphic to `ℤ` via
`quotientInvParamSubEquiv`, the ideals `(u)`, `(u - 1)`, and `(u + 1)` are pairwise distinct, and
`zoomAut` at `-1 : ℤˣ` exchanges the `u = 1` and `u = -1` evaluations. -/
theorem shiftedTwoMulFiltration_genericFibers_and_zoom :
    let F := Ideal.shiftedTwoMulFiltration
    (∀ c : ℤˣ,
      Nontrivial (extendedRees F ⧸ Ideal.span {invParam F - algebraMap ℤ (extendedRees F) c})) ∧
      Ideal.span {invParam F} ≠ Ideal.span {invParam F - 1} ∧
      Ideal.span {invParam F - 1} ≠
        Ideal.span {invParam F - algebraMap ℤ (extendedRees F) (-1 : ℤ)} ∧
      evalInvParam F 1 (zoomAut F (-1 : ℤˣ) (invParam F)) = -1 := by
  intro F
  refine ⟨fun c ↦ (quotientInvParamSubEquiv F c).toEquiv.nontrivial, ?_, ?_, ?_⟩
  · intro heq
    have hmem : invParam F ∈ RingHom.ker (evalInvParam F 1) := by
      rw [ker_evalInvParam F 1, Units.val_one, map_one, ← heq]
      exact Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker, evalInvParam_invParam, Units.val_one] at hmem
    exact one_ne_zero hmem
  · intro heq
    have hmem : invParam F - 1 ∈ RingHom.ker (evalInvParam F (-1 : ℤˣ)) := by
      rw [ker_evalInvParam F (-1 : ℤˣ), Units.val_neg, Units.val_one, ← heq]
      exact Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker, map_sub, map_one, evalInvParam_invParam, Units.val_neg,
      Units.val_one] at hmem
    omega
  · rw [evalInvParam_zoomAut, inv_neg, inv_one, neg_one_mul, evalInvParam_invParam,
      Units.val_neg, Units.val_one]

end NonAdicWitnesses

end Ideal.IsMulFiltration
