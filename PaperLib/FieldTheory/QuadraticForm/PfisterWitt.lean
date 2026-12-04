module

public import PaperLib.FieldTheory.QuadraticForm.WittPrime.Harrison
public import PaperLib.LinearAlgebra.QuadraticForm.Round
public import Mathlib.Basic.Real.Basic

import TauCeti.Algebra.Quaternion.AlgEquiv

/-!
# Pfister Arithmetic, Quaternion Norm Forms, Higher Powers `I³(K)/I⁴(K)`, and Albert Forms

Over a field $K$ with $\mathrm{char}(K) \neq 2$ (`[Invertible (2 : K)]`), this module develops the
elementary and higher-power Pfister arithmetic in the Witt ring `TauCeti.WittRing K`, links
two-fold Pfister classes directly to quaternion symbols in `TauCeti.BrauerGroup K`, constructs the
graded quotient `I(K)³ / I(K)⁴` (`TauCeti.FundamentalIdealCubeQuot K`) and six-dimensional Albert
forms (`TauCeti.albertForm`), and provides nontrivial real and algebraically closed witnesses.

## Main declarations

* `TauCeti.RegularFormClass.mkRankOne`: canonical rank-one regular-form class $\langle a \rangle$
  with definitional and multiplicative API.
* `TauCeti.pfisterClass_two_eq_mul`, `TauCeti.pfisterClass_three_eq_mul`,
  `TauCeti.pfisterClass_four_eq_mul`, `TauCeti.pfisterClass_two_comm`,
  `TauCeti.pfisterClass_three_comm_left`, `TauCeti.pfisterClass_three_comm_right`,
  `TauCeti.pfisterClass_two_add_left`, `TauCeti.pfisterClass_two_add_right`,
  `TauCeti.two_nsmul_oneFoldPfisterClass`, `TauCeti.two_nsmul_pfisterClass_two`,
  `TauCeti.two_nsmul_pfisterClass_three`, `TauCeti.pfisterClass_two_self`,
  `TauCeti.pfisterClass_two_neg_self`, `TauCeti.pfisterClass_two_mul_left_self`,
  `TauCeti.pfisterClass_three_mul_second`, `TauCeti.pfisterClass_two_neg_add_neg_one`,
  `TauCeti.pfisterClass_two_mul_sq_right`, `TauCeti.pfisterClass_two_mul_sq_left`,
  `TauCeti.pfisterClass_three_add_two_neg_one`: Pfister arithmetic identities in `WittRing K`.
* `TauCeti.pfisterClass_two_eq_zero_iff_quaternionClass_eq_one`,
  `TauCeti.pfisterClass_two_eq_of_quaternionClass_eq`,
  `TauCeti.pfisterClass_two_eq_iff_quaternionClass_eq`, `TauCeti.pfisterClass_three_term_linked`,
  `TauCeti.pfisterClass_three_term_linked_sub_mem_fundamentalIdeal_pow_four`,
  `TauCeti.pfisterClass_four_term_chain_identity`,
  `TauCeti.pfisterClass_four_term_chain_eq_of_quaternionClass_eq_one`,
  `TauCeti.pfisterClass_three_sub_neg_one_mem_fundamentalIdeal_pow_four_of_quaternionClass_eq_one`:
  quaternion norm-form splitting, isomorphism invariance, and three- and four-term chain identities.
* `TauCeti.fundamentalI4InI3`, `TauCeti.FundamentalIdealCubeQuot`,
  `TauCeti.pfisterClassThreeModI4`, `TauCeti.two_nsmul_fundamentalIdealCubeQuot_eq_zero`,
  `TauCeti.pfisterClassThreeModI4_mul_third`, `TauCeti.pfisterClassThreeModI4_mul_second`,
  `TauCeti.pfisterClassThreeModI4_mul_first`, `TauCeti.pfisterClassThreeModI4_comm_left`,
  `TauCeti.pfisterClassThreeModI4_comm_right`,
  `TauCeti.pfisterClassThreeModI4_eq_zero_of_quaternionClass_eq_one`,
  `TauCeti.pfisterClassThreeModI4_eq_of_quaternionClass_eq`,
  `TauCeti.pfisterClassThreeModI4_eq_zero_of_isSquare_third`: the quotient $I^3(K) / I^4(K)$ and
  multilinearity/symbol invariance of three-fold Pfister classes modulo $I^4(K)$.
* `TauCeti.albertForm`, `TauCeti.wittClass_albertForm_eq_sub`,
  `TauCeti.albertForm_smul_wittClass_sub_eq`,
  `TauCeti.mem_similarityFactorGroup_albertForm_iff_pfisterClass_three_sub_eq_zero`,
  `TauCeti.pfisterClassThreeModI4_eq_of_mem_similarityFactorGroup_albertForm`: six-dimensional
  Albert forms and their similarity factors.
* `TauCeti.two_pow_dvd_orderingSignature_of_mem_fundamentalIdeal_pow`,
  `TauCeti.pfisterClass_three_neg_one_real_notMem_fundamentalIdeal_pow_four`,
  `TauCeti.pfisterClassThreeModI4_neg_one_real_ne_zero`,
  `TauCeti.nontrivial_fundamentalIdealCubeQuot_real`,
  `TauCeti.pfisterClass_two_eq_zero_of_isAlgClosed`,
  `TauCeti.subsingleton_fundamentalIdealCubeQuot_of_isAlgClosed`: real non-vanishing and
  algebraically closed vanishing witnesses.
-/

@[expose] public section

open QuadraticMap QuadraticForm PaperLib

namespace TauCeti

universe u

/-! ### 0. Rank-one regular-form classes -/

section MkRankOne

variable {K : Type u} [Field K]

/-- The rank-one regular-form class $\langle a \rangle$ attached to a unit $a \in K^\times$. -/
def RegularFormClass.mkRankOne (a : Kˣ) : RegularFormClass K :=
  Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩

/-- Definitional expansion of `TauCeti.RegularFormClass.mkRankOne`. -/
theorem RegularFormClass.mkRankOne_def (a : Kˣ) :
    RegularFormClass.mkRankOne a = Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ := rfl

/-- The rank-one class $\langle 1 \rangle$ is the multiplicative identity of `RegularFormClass K`.
-/
@[simp, grind =]
theorem RegularFormClass.mkRankOne_one :
    RegularFormClass.mkRankOne (1 : Kˣ) = (1 : RegularFormClass K) :=
  RegularFormClass.mk_rankOne_one

/-- Every rank-one class has rank `1`. -/
@[simp, grind =]
theorem RegularFormClass.rank_mkRankOne (a : Kˣ) :
    RegularFormClass.rank (RegularFormClass.mkRankOne a) = 1 :=
  RegularFormClass.rank_mk ⟨1, fun _ ↦ a⟩

section InvertibleTwo

variable [Invertible (2 : K)]

/-- Tensor product of rank-one classes: $\langle a \rangle \otimes \langle b \rangle =
\langle a b \rangle$. -/
theorem RegularFormClass.mkRankOne_mul (a b : Kˣ) :
    RegularFormClass.mkRankOne a * RegularFormClass.mkRankOne b =
      RegularFormClass.mkRankOne (a * b) :=
  RegularFormClass.mk_rankOne_mul_mk_rankOne a b

/-- Every rank-one class squares to $1$: $\langle a \rangle \otimes \langle a \rangle = 1$. -/
@[simp, grind =]
theorem RegularFormClass.mkRankOne_mul_self (a : Kˣ) :
    RegularFormClass.mkRankOne a * RegularFormClass.mkRankOne a = 1 :=
  RegularFormClass.mk_rankOne_mul_self a

/-- In `WittRing K`, the rank-one class $\langle -a \rangle$ equals $-\langle a \rangle$. -/
@[simp, grind =]
theorem wittClass_mkRankOne_neg (a : Kˣ) :
    wittClass (RegularFormClass.mkRankOne (-a)) = -wittClass (RegularFormClass.mkRankOne a) :=
  wittClass_rankOne_neg a

/-- In `WittRing K`, $\langle a \rangle \cdot \langle b \rangle = \langle a b \rangle$. -/
theorem wittClass_mkRankOne_mul (a b : Kˣ) :
    wittClass (RegularFormClass.mkRankOne a) * wittClass (RegularFormClass.mkRankOne b) =
      wittClass (RegularFormClass.mkRankOne (a * b)) := by
  rw [← map_mul, RegularFormClass.mkRankOne_mul]

/-- In `WittRing K`, $\langle a \rangle^2 = 1$. -/
@[simp, grind =]
theorem wittClass_mkRankOne_mul_self (a : Kˣ) :
    wittClass (RegularFormClass.mkRankOne a) * wittClass (RegularFormClass.mkRankOne a) = 1 := by
  rw [← map_mul, RegularFormClass.mkRankOne_mul_self, map_one]

/-- Expressing a one-fold Pfister class via `RegularFormClass.mkRankOne`:
$\langle\langle a \rangle\rangle = 1 - \langle a \rangle$. -/
theorem oneFoldPfisterClass_eq_one_sub_mkRankOne (a : Kˣ) :
    oneFoldPfisterClass a = 1 - wittClass (RegularFormClass.mkRankOne a) := by
  rw [oneFoldPfisterClass_eq, ← RegularFormClass.mkRankOne_def, wittClass_mkRankOne_neg,
    sub_eq_add_neg]

end InvertibleTwo

end MkRankOne

/-! ### 1. Pfister arithmetic in `WittRing K` -/

section PfisterArithmetic

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- Expansion of a two-fold Pfister class as a product of one-fold Pfister classes. -/
theorem pfisterClass_two_eq_mul (a b : Kˣ) :
    pfisterClass ![a, b] = oneFoldPfisterClass a * oneFoldPfisterClass b :=
  pfisterClass_two a b

/-- Expansion of a three-fold Pfister class as a product of one-fold Pfister classes. -/
theorem pfisterClass_three_eq_mul (a b c : Kˣ) :
    pfisterClass ![a, b, c] =
      oneFoldPfisterClass a * oneFoldPfisterClass b * oneFoldPfisterClass c := by
  rw [pfisterClass_eq_prod, Fin.prod_univ_three]
  rfl

/-- Expansion of a four-fold Pfister class as a product of one-fold Pfister classes. -/
theorem pfisterClass_four_eq_mul (a b c d : Kˣ) :
    pfisterClass ![a, b, c, d] =
      oneFoldPfisterClass a * oneFoldPfisterClass b *
        oneFoldPfisterClass c * oneFoldPfisterClass d := by
  rw [pfisterClass_eq_prod, Fin.prod_univ_four]
  rfl

/-- Commutativity of the two slots of a two-fold Pfister class:
$\langle\langle a, b \rangle\rangle = \langle\langle b, a \rangle\rangle$. -/
theorem pfisterClass_two_comm (a b : Kˣ) :
    pfisterClass ![a, b] = pfisterClass ![b, a] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, mul_comm]

/-- Swapping the first two slots of a three-fold Pfister class:
$\langle\langle a, b, c \rangle\rangle = \langle\langle b, a, c \rangle\rangle$. -/
theorem pfisterClass_three_comm_left (a b c : Kˣ) :
    pfisterClass ![a, b, c] = pfisterClass ![b, a, c] := by
  rw [pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, mul_comm (oneFoldPfisterClass a)]

/-- Swapping the last two slots of a three-fold Pfister class:
$\langle\langle a, b, c \rangle\rangle = \langle\langle a, c, b \rangle\rangle$. -/
theorem pfisterClass_three_comm_right (a b c : Kˣ) :
    pfisterClass ![a, b, c] = pfisterClass ![a, c, b] := by
  rw [pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, mul_right_comm]

/-- Sum of two two-fold Pfister classes sharing the first slot:
$\langle\langle x, y \rangle\rangle + \langle\langle x, z \rangle\rangle =
\langle\langle x, y, z \rangle\rangle + \langle\langle x, y z \rangle\rangle$. -/
theorem pfisterClass_two_add_left (x y z : Kˣ) :
    pfisterClass ![x, y] + pfisterClass ![x, z] =
      pfisterClass ![x, y, z] + pfisterClass ![x, y * z] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, pfisterClass_three_eq_mul,
    pfisterClass_two_eq_mul, oneFoldPfisterClass_mul]
  ring

/-- Sum of two two-fold Pfister classes sharing the second slot:
$\langle\langle x, z \rangle\rangle + \langle\langle y, z \rangle\rangle =
\langle\langle x, y, z \rangle\rangle + \langle\langle x y, z \rangle\rangle$. -/
theorem pfisterClass_two_add_right (x y z : Kˣ) :
    pfisterClass ![x, z] + pfisterClass ![y, z] =
      pfisterClass ![x, y, z] + pfisterClass ![x * y, z] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, pfisterClass_three_eq_mul,
    pfisterClass_two_eq_mul, oneFoldPfisterClass_mul]
  ring

/-- Doubling a one-fold Pfister class appends a $-1$ slot:
$2 \cdot \langle\langle a \rangle\rangle = \langle\langle a, -1 \rangle\rangle$. -/
theorem two_nsmul_oneFoldPfisterClass (a : Kˣ) :
    2 • oneFoldPfisterClass a = pfisterClass ![a, -1] := by
  rw [pfisterClass_two_eq_mul, oneFoldPfisterClass_neg_one, mul_smul_comm, mul_one]

/-- Doubling a two-fold Pfister class appends a $-1$ slot:
$2 \cdot \langle\langle a, b \rangle\rangle = \langle\langle a, b, -1 \rangle\rangle$. -/
theorem two_nsmul_pfisterClass_two (a b : Kˣ) :
    2 • pfisterClass ![a, b] = pfisterClass ![a, b, -1] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_three_eq_mul, oneFoldPfisterClass_neg_one,
    mul_smul_comm, mul_one]

/-- Doubling a three-fold Pfister class appends a $-1$ slot:
$2 \cdot \langle\langle a, b, c \rangle\rangle = \langle\langle a, b, c, -1 \rangle\rangle$. -/
theorem two_nsmul_pfisterClass_three (a b c : Kˣ) :
    2 • pfisterClass ![a, b, c] = pfisterClass ![a, b, c, -1] := by
  rw [pfisterClass_three_eq_mul, pfisterClass_four_eq_mul, oneFoldPfisterClass_neg_one,
    mul_smul_comm, mul_one]

/-- Repeated slot identity:
$\langle\langle a, a \rangle\rangle = \langle\langle a, -1 \rangle\rangle$. -/
theorem pfisterClass_two_self (a : Kˣ) :
    pfisterClass ![a, a] = pfisterClass ![a, -1] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, oneFoldPfisterClass_eq_one_sub_mkRankOne,
    oneFoldPfisterClass_neg_one, two_nsmul]
  have hsq : wittClass (RegularFormClass.mkRankOne a) *
      wittClass (RegularFormClass.mkRankOne a) = 1 := wittClass_mkRankOne_mul_self a
  linear_combination hsq

/-- Negated-slot vanishing: $\langle\langle a, -a \rangle\rangle = 0$ in `WittRing K`. -/
@[grind =]
theorem pfisterClass_two_neg_self (a : Kˣ) :
    pfisterClass ![a, -a] = 0 := by
  rw [pfisterClass_two_eq_mul, oneFoldPfisterClass_eq_one_sub_mkRankOne,
    oneFoldPfisterClass_eq_one_sub_mkRankOne, wittClass_mkRankOne_neg]
  have hsq : wittClass (RegularFormClass.mkRankOne a) *
      wittClass (RegularFormClass.mkRankOne a) = 1 := wittClass_mkRankOne_mul_self a
  linear_combination -hsq

/-- Complementary one-fold Pfister sum:
$\langle\langle a \rangle\rangle + \langle\langle -a \rangle\rangle =
\langle\langle -1 \rangle\rangle$. -/
theorem oneFoldPfisterClass_add_neg (a : Kˣ) :
    oneFoldPfisterClass a + oneFoldPfisterClass (-a) = oneFoldPfisterClass (-1) := by
  rw [oneFoldPfisterClass_eq_one_sub_mkRankOne, oneFoldPfisterClass_eq_one_sub_mkRankOne,
    wittClass_mkRankOne_neg, oneFoldPfisterClass_neg_one, two_nsmul]
  ring

/-- Absorbing a repeated factor into a second slot with sign flip:
$\langle\langle d, d x \rangle\rangle = \langle\langle d, -x \rangle\rangle$. -/
theorem pfisterClass_two_mul_left_self (d x : Kˣ) :
    pfisterClass ![d, d * x] = pfisterClass ![d, -x] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul,
    oneFoldPfisterClass_eq_one_sub_mkRankOne d, oneFoldPfisterClass_eq_one_sub_mkRankOne (d * x),
    oneFoldPfisterClass_eq_one_sub_mkRankOne (-x), wittClass_mkRankOne_neg,
    ← wittClass_mkRankOne_mul d x]
  have hsq : wittClass (RegularFormClass.mkRankOne d) *
      wittClass (RegularFormClass.mkRankOne d) = 1 := wittClass_mkRankOne_mul_self d
  linear_combination wittClass (RegularFormClass.mkRankOne x) * hsq

/-- Three-fold slot absorption:
$\langle\langle c, d, d x \rangle\rangle = \langle\langle c, d, -x \rangle\rangle$. -/
theorem pfisterClass_three_mul_second (c d x : Kˣ) :
    pfisterClass ![c, d, d * x] = pfisterClass ![c, d, -x] := by
  rw [pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, mul_assoc, mul_assoc,
    ← pfisterClass_two_eq_mul, ← pfisterClass_two_eq_mul, pfisterClass_two_mul_left_self]

/-- Sign-flipping transfer identity:
$\langle\langle b, -x \rangle\rangle + \langle\langle x, -1 \rangle\rangle =
\langle\langle b, x \rangle\rangle + \langle\langle b x, -1 \rangle\rangle$. -/
theorem pfisterClass_two_neg_add_neg_one (b x : Kˣ) :
    pfisterClass ![b, -x] + pfisterClass ![x, -1] =
      pfisterClass ![b, x] + pfisterClass ![b * x, -1] := by
  have h1 : oneFoldPfisterClass (-x) =
      oneFoldPfisterClass (-1) - oneFoldPfisterClass x := by
    rw [← oneFoldPfisterClass_add_neg x]; abel
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, pfisterClass_two_eq_mul,
    pfisterClass_two_eq_mul, h1, oneFoldPfisterClass_mul, oneFoldPfisterClass_neg_one, two_nsmul]
  ring

/-- One-fold Pfister classes are invariant under multiplying by a unit square:
$\langle\langle a u^2 \rangle\rangle = \langle\langle a \rangle\rangle$. -/
@[simp, grind =]
theorem oneFoldPfisterClass_mul_sq (a u : Kˣ) :
    oneFoldPfisterClass (a * u ^ 2) = oneFoldPfisterClass a := by
  rw [oneFoldPfisterClass_mul, oneFoldPfisterClass_eq_zero_iff.mpr (IsSquare.sq u),
    add_zero, mul_zero, sub_zero]

/-- Two-fold Pfister classes are invariant under multiplying the right slot by a unit square. -/
@[grind =]
theorem pfisterClass_two_mul_sq_right (a b u : Kˣ) :
    pfisterClass ![a, b * u ^ 2] = pfisterClass ![a, b] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, oneFoldPfisterClass_mul_sq]

/-- Two-fold Pfister classes are invariant under multiplying the left slot by a unit square. -/
@[grind =]
theorem pfisterClass_two_mul_sq_left (a b u : Kˣ) :
    pfisterClass ![a * u ^ 2, b] = pfisterClass ![a, b] := by
  rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, oneFoldPfisterClass_mul_sq]

/-- Exact three-fold/four-fold shift identity:
$\langle\langle a, b, x \rangle\rangle + \langle\langle a, b, -1 \rangle\rangle =
\langle\langle a, b, b x \rangle\rangle + \langle\langle a, b, x, -1 \rangle\rangle$. -/
theorem pfisterClass_three_add_two_neg_one (a b x : Kˣ) :
    pfisterClass ![a, b, x] + pfisterClass ![a, b, -1] =
      pfisterClass ![a, b, b * x] + pfisterClass ![a, b, x, -1] := by
  have h1 : pfisterClass ![a, b, b * x] = pfisterClass ![a, b, -x] :=
    pfisterClass_three_mul_second a b x
  have h2 : oneFoldPfisterClass (-x) =
      oneFoldPfisterClass (-1) - oneFoldPfisterClass x := by
    rw [← oneFoldPfisterClass_add_neg x]; abel
  rw [h1, pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, pfisterClass_three_eq_mul,
    pfisterClass_four_eq_mul, h2, oneFoldPfisterClass_neg_one, two_nsmul]
  ring

end PfisterArithmetic

/-! ### 2. Quaternion norm forms, splitting, and linked chain identities -/

section QuaternionNormAndChains

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- **Quaternion norm-form splitting criterion**: the two-fold Pfister class
$\langle\langle a, b \rangle\rangle$ vanishes in `WittRing K` if and only if the quaternion symbol
$[(a, b)]$ is trivial in `BrauerGroup K`. -/
theorem pfisterClass_two_eq_zero_iff_quaternionClass_eq_one (a b : Kˣ) :
    pfisterClass ![a, b] = 0 ↔ BrauerGroup.quaternionClass a b = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← WittRing.cliffordInvariant_pfisterClass_two, h, WittRing.cliffordInvariant_zero]
  · rw [BrauerGroup.quaternionClass_eq_one_iff_not_anisotropic_weightedSumSquares] at h
    rw [QuadraticForm.pfisterClass_eq_zero_iff_not_anisotropic, pfisterFormClass_two,
      RegularFormClass.anisotropic_mk]
    intro hani
    apply h
    intro v hv
    have hv4 : presentedForm ⟨4, ![1, -a, -b, a * b]⟩ ![v 0, v 1, v 2, 0] = 0 := by
      rw [presentedForm_apply, Fin.sum_univ_four]
      rw [weightedSumSquares_apply, Fin.sum_univ_three] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_one,
        Units.val_neg, smul_eq_mul, mul_zero, add_zero] at hv ⊢
      exact hv
    have hzero : (![v 0, v 1, v 2, 0] : Fin 4 → K) = 0 := hani _ hv4
    ext i
    fin_cases i
    · exact congrFun hzero 0
    · exact congrFun hzero 1
    · exact congrFun hzero 2

/-- **Quaternion isomorphism implies Pfister-class equality**: equal quaternion symbols in
`BrauerGroup K` have equal two-fold Pfister classes in `WittRing K`. -/
theorem pfisterClass_two_eq_of_quaternionClass_eq {a b c d : Kˣ}
    (h : BrauerGroup.quaternionClass a b = BrauerGroup.quaternionClass c d) :
    pfisterClass ![a, b] = pfisterClass ![c, d] := by
  obtain ⟨f⟩ := (BrauerGroup.quaternionClass_eq_iff a b c d).mp h
  have hnorm : (QuaternionAlgebra.normForm (a : K) 0 (b : K)).Equivalent
      (QuaternionAlgebra.normForm (c : K) 0 (d : K)) :=
    ⟨QuaternionAlgebra.normFormIsometryEquivOfAlgEquiv (isUnit_of_invertible (2 : K)).isRegular f⟩
  have hdiag : (weightedSumSquares K ![(1 : K), -(a : K), -(b : K), (a : K) * b]).Equivalent
      (weightedSumSquares K ![(1 : K), -(c : K), -(d : K), (c : K) * d]) :=
    ((QuaternionAlgebra.equivalent_normForm_weightedSumSquares (a : K) (b : K)).symm.trans
      hnorm).trans (QuaternionAlgebra.equivalent_normForm_weightedSumSquares (c : K) (d : K))
  have hcoe (x y : Kˣ) :
      presentedForm ⟨4, ![1, -x, -y, x * y]⟩ =
        weightedSumSquares K ![(1 : K), -(x : K), -(y : K), (x : K) * y] := by
    rw [presentedForm_eq_weightedSumSquares_coe]
    congr 1
    funext i
    fin_cases i <;> simp
  have hclass : pfisterFormClass ![a, b] = pfisterFormClass ![c, d] := by
    rw [pfisterFormClass_two, pfisterFormClass_two, RegularFormClass.mk_eq_mk_iff, hcoe, hcoe]
    exact hdiag
  rw [← wittClass_pfisterFormClass, ← wittClass_pfisterFormClass, hclass]

/-- Two-fold Pfister classes coincide in `WittRing K` if and only if the corresponding quaternion
symbols coincide in `BrauerGroup K`. -/
theorem pfisterClass_two_eq_iff_quaternionClass_eq (a b c d : Kˣ) :
    pfisterClass ![a, b] = pfisterClass ![c, d] ↔
      BrauerGroup.quaternionClass a b = BrauerGroup.quaternionClass c d :=
  ⟨fun h ↦ by
      rw [← WittRing.cliffordInvariant_pfisterClass_two,
        ← WittRing.cliffordInvariant_pfisterClass_two, h],
    pfisterClass_two_eq_of_quaternionClass_eq⟩

/-- **Three-term linked Pfister identity**:
$\langle\langle a, b \rangle\rangle + \langle\langle a, c \rangle\rangle +
\langle\langle a, b c \rangle\rangle =
\langle\langle a, b, c \rangle\rangle + \langle\langle a, b c, -1 \rangle\rangle$. -/
theorem pfisterClass_three_term_linked (a b c : Kˣ) :
    pfisterClass ![a, b] + pfisterClass ![a, c] + pfisterClass ![a, b * c] =
      pfisterClass ![a, b, c] + pfisterClass ![a, b * c, -1] := by
  rw [pfisterClass_two_add_left a b c, add_assoc, ← two_nsmul, two_nsmul_pfisterClass_two]

/-- Alternate three-term linked Pfister identity (sign-flipped third slot):
$\langle\langle a, b \rangle\rangle + \langle\langle a, c \rangle\rangle +
\langle\langle a, b c \rangle\rangle =
\langle\langle a, b, -c \rangle\rangle + \langle\langle a, c, -1 \rangle\rangle$. -/
theorem pfisterClass_three_term_linked_neg (a b c : Kˣ) :
    pfisterClass ![a, b] + pfisterClass ![a, c] + pfisterClass ![a, b * c] =
      pfisterClass ![a, b, -c] + pfisterClass ![a, c, -1] := by
  have h := congrArg (oneFoldPfisterClass a * ·) (pfisterClass_two_neg_add_neg_one b c)
  rw [pfisterClass_three_term_linked, pfisterClass_three_eq_mul, pfisterClass_three_eq_mul,
    pfisterClass_three_eq_mul, pfisterClass_three_eq_mul]
  simp only [pfisterClass_two_eq_mul] at h
  linear_combination -h

/-- The three-term linked Pfister difference vanishes and in particular belongs to $I(K)^4$. -/
theorem pfisterClass_three_term_linked_sub_mem_fundamentalIdeal_pow_four (a b c : Kˣ) :
    (pfisterClass ![a, b] + pfisterClass ![a, c] + pfisterClass ![a, b * c]) -
      (pfisterClass ![a, b, -c] + pfisterClass ![a, c, -1]) ∈ fundamentalIdeal K ^ 4 := by
  rw [pfisterClass_three_term_linked_neg, sub_self]
  exact zero_mem _

/-- **Four-term chain identity in `WittRing K`**:
$\langle\langle a, b \rangle\rangle + \langle\langle c, d \rangle\rangle +
\langle\langle a, b x \rangle\rangle + \langle\langle c, d x \rangle\rangle =
\langle\langle a, b, x \rangle\rangle + \langle\langle c, d, -x \rangle\rangle +
\langle\langle a, b x, -1 \rangle\rangle +
\langle a \rangle \cdot \langle\langle a c, x \rangle\rangle$. -/
theorem pfisterClass_four_term_chain_identity (a b c d x : Kˣ) :
    pfisterClass ![a, b] + pfisterClass ![c, d] +
        pfisterClass ![a, b * x] + pfisterClass ![c, d * x] =
      pfisterClass ![a, b, x] + pfisterClass ![c, d, -x] + pfisterClass ![a, b * x, -1] +
        wittClass (RegularFormClass.mkRankOne a) * pfisterClass ![a * c, x] := by
  have ha : pfisterClass ![a, b] + pfisterClass ![a, x] + pfisterClass ![a, b * x] =
      pfisterClass ![a, b, x] + pfisterClass ![a, b * x, -1] :=
    pfisterClass_three_term_linked a b x
  have hc : pfisterClass ![c, d, -x] =
      pfisterClass ![c, d] + pfisterClass ![c, d * x] - pfisterClass ![c, x] := by
    have hneg : oneFoldPfisterClass (-x) =
        oneFoldPfisterClass (-1) - oneFoldPfisterClass x := by
      rw [← oneFoldPfisterClass_add_neg x]; abel
    have hcd := pfisterClass_two_add_left c d x
    rw [pfisterClass_three_eq_mul, hneg, pfisterClass_two_eq_mul, pfisterClass_two_eq_mul,
      pfisterClass_two_eq_mul, oneFoldPfisterClass_neg_one, two_nsmul]
    rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, pfisterClass_three_eq_mul,
      pfisterClass_two_eq_mul] at hcd
    linear_combination hcd
  have hac : wittClass (RegularFormClass.mkRankOne a) * pfisterClass ![a * c, x] =
      pfisterClass ![c, x] - pfisterClass ![a, x] := by
    rw [pfisterClass_two_eq_mul, pfisterClass_two_eq_mul, pfisterClass_two_eq_mul,
      oneFoldPfisterClass_eq_one_sub_mkRankOne (a * c),
      oneFoldPfisterClass_eq_one_sub_mkRankOne c,
      oneFoldPfisterClass_eq_one_sub_mkRankOne a, ← wittClass_mkRankOne_mul a c]
    have hsq : wittClass (RegularFormClass.mkRankOne a) *
        wittClass (RegularFormClass.mkRankOne a) = 1 := wittClass_mkRankOne_mul_self a
    linear_combination -wittClass (RegularFormClass.mkRankOne c) * oneFoldPfisterClass x * hsq
  linear_combination ha - hc - hac

/-- Corollary of the four-term chain identity when $[(a c, x)] = 1 \in \mathrm{Br}(K)$: the
rank-one correction term vanishes. -/
theorem pfisterClass_four_term_chain_eq_of_quaternionClass_eq_one {a b c d x : Kˣ}
    (h : BrauerGroup.quaternionClass (a * c) x = 1) :
    pfisterClass ![a, b] + pfisterClass ![c, d] +
        pfisterClass ![a, b * x] + pfisterClass ![c, d * x] =
      pfisterClass ![a, b, x] + pfisterClass ![c, d, -x] + pfisterClass ![a, b * x, -1] := by
  rw [pfisterClass_four_term_chain_identity,
    (pfisterClass_two_eq_zero_iff_quaternionClass_eq_one (a * c) x).mpr h, mul_zero, add_zero]

/-- Exact link between $\langle\langle a, c, x \rangle\rangle -
\langle\langle a, x, -1 \rangle\rangle$ and $\langle\langle a, a c, x \rangle\rangle$. -/
theorem pfisterClass_three_sub_neg_one_eq_neg_mul (a c x : Kˣ) :
    pfisterClass ![a, c, x] - pfisterClass ![a, x, -1] =
      -(oneFoldPfisterClass a * pfisterClass ![a * c, x]) := by
  have habsorb : pfisterClass ![a, a * c, x] = pfisterClass ![a, -c, x] := by
    rw [pfisterClass_three_comm_right, pfisterClass_three_comm_left,
      pfisterClass_three_mul_second, pfisterClass_three_comm_left,
      pfisterClass_three_comm_right]
  have hsum : pfisterClass ![a, c, x] + pfisterClass ![a, -c, x] = pfisterClass ![a, x, -1] := by
    rw [pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, pfisterClass_three_eq_mul]
    have h := oneFoldPfisterClass_add_neg c
    linear_combination oneFoldPfisterClass a * oneFoldPfisterClass x * h
  have hprod : oneFoldPfisterClass a * pfisterClass ![a * c, x] = pfisterClass ![a, a * c, x] := by
    rw [pfisterClass_two_eq_mul, pfisterClass_three_eq_mul, mul_assoc]
  rw [hprod, habsorb]
  linear_combination hsum

/-- If $[(a c, x)] = 1 \in \mathrm{Br}(K)$, then
$\langle\langle a, c, x \rangle\rangle - \langle\langle a, x, -1 \rangle\rangle \in I(K)^4$
(in fact it vanishes identically in `WittRing K`). -/
theorem pfisterClass_three_sub_neg_one_mem_fundamentalIdeal_pow_four_of_quaternionClass_eq_one
    {a c x : Kˣ} (h : BrauerGroup.quaternionClass (a * c) x = 1) :
    pfisterClass ![a, c, x] - pfisterClass ![a, x, -1] ∈ fundamentalIdeal K ^ 4 := by
  rw [pfisterClass_three_sub_neg_one_eq_neg_mul,
    (pfisterClass_two_eq_zero_iff_quaternionClass_eq_one (a * c) x).mpr h, mul_zero, neg_zero]
  exact zero_mem _

end QuaternionNormAndChains

/-! ### 3. The graded quotient `I³(K) / I⁴(K)` and Albert forms -/

section FundamentalIdealCubeQuot

variable {K : Type u} [Field K] [Invertible (2 : K)]

variable (K) in
/-- $I(K)^4$, viewed as an additive subgroup of $I(K)^3$. -/
noncomputable def fundamentalI4InI3 : AddSubgroup ↥(fundamentalIdeal K ^ 3) :=
  (fundamentalIdeal K ^ 4).toAddSubgroup.comap (fundamentalIdeal K ^ 3).subtype.toAddMonoidHom

variable (K) in
/-- Definitional expansion of `TauCeti.fundamentalI4InI3`. -/
theorem fundamentalI4InI3_def :
    fundamentalI4InI3 K =
      (fundamentalIdeal K ^ 4).toAddSubgroup.comap
        (fundamentalIdeal K ^ 3).subtype.toAddMonoidHom :=
  rfl

/-- An element of $I(K)^3$ lies in `fundamentalI4InI3 K` if and only if its value in `WittRing K`
lies in $I(K)^4$. -/
@[simp, grind =]
theorem mem_fundamentalI4InI3 {x : ↥(fundamentalIdeal K ^ 3)} :
    x ∈ fundamentalI4InI3 K ↔ (x : WittRing K) ∈ fundamentalIdeal K ^ 4 :=
  Iff.rfl

variable (K) in
/-- The graded quotient $I(K)^3 / I(K)^4$ of the fundamental filtration of `WittRing K`. -/
abbrev FundamentalIdealCubeQuot : Type u :=
  ↥(fundamentalIdeal K ^ 3) ⧸ fundamentalI4InI3 K

/-- The image of a three-fold Pfister class $\langle\langle a, b, c \rangle\rangle \in I(K)^3$ in
the graded quotient $I(K)^3 / I(K)^4$. -/
noncomputable def pfisterClassThreeModI4 (a b c : Kˣ) : FundamentalIdealCubeQuot K :=
  QuotientAddGroup.mk ⟨pfisterClass ![a, b, c], pfisterClass_mem_fundamentalIdeal_pow _⟩

/-- Definitional expansion of `TauCeti.pfisterClassThreeModI4`. -/
theorem pfisterClassThreeModI4_def (a b c : Kˣ) :
    pfisterClassThreeModI4 a b c =
      QuotientAddGroup.mk ⟨pfisterClass ![a, b, c], pfisterClass_mem_fundamentalIdeal_pow _⟩ :=
  rfl

/-- Every element of $I(K)^3 / I(K)^4$ is $2$-torsion. -/
@[simp, grind =]
theorem two_nsmul_fundamentalIdealCubeQuot_eq_zero (x : FundamentalIdealCubeQuot K) :
    2 • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem_fundamentalI4InI3]
    have h2y : ((2 • y : ↥(fundamentalIdeal K ^ 3)) : WittRing K) =
        oneFoldPfisterClass (-1 : Kˣ) * (y : WittRing K) := by
      rw [AddSubmonoidClass.coe_nsmul, oneFoldPfisterClass_neg_one, smul_mul_assoc, one_mul]
    rw [h2y, show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one]
    exact Ideal.mul_mem_mul (oneFoldPfisterClass_mem_fundamentalIdeal (-1)) y.2

/-- Equality criterion in `FundamentalIdealCubeQuot K` via membership of the difference in $I(K)^4$.
-/
theorem pfisterClassThreeModI4_eq_iff {a b c d e f : Kˣ} :
    pfisterClassThreeModI4 a b c = pfisterClassThreeModI4 d e f ↔
      pfisterClass ![a, b, c] - pfisterClass ![d, e, f] ∈ fundamentalIdeal K ^ 4 := by
  rw [pfisterClassThreeModI4_def, pfisterClassThreeModI4_def, QuotientAddGroup.eq,
    mem_fundamentalI4InI3]
  have hcoe : ((-⟨pfisterClass ![a, b, c], pfisterClass_mem_fundamentalIdeal_pow _⟩ +
      ⟨pfisterClass ![d, e, f], pfisterClass_mem_fundamentalIdeal_pow _⟩ :
        ↥(fundamentalIdeal K ^ 3)) : WittRing K) =
      -(pfisterClass ![a, b, c] - pfisterClass ![d, e, f]) := by
    rw [AddMemClass.coe_add, NegMemClass.coe_neg]
    ring
  rw [hcoe, Ideal.neg_mem_iff]

/-- Swapping the first two slots leaves `pfisterClassThreeModI4` unchanged. -/
theorem pfisterClassThreeModI4_comm_left (a b c : Kˣ) :
    pfisterClassThreeModI4 a b c = pfisterClassThreeModI4 b a c := by
  rw [pfisterClassThreeModI4_def, pfisterClassThreeModI4_def]
  exact congrArg QuotientAddGroup.mk (Subtype.ext (pfisterClass_three_comm_left a b c))

/-- Swapping the last two slots leaves `pfisterClassThreeModI4` unchanged. -/
theorem pfisterClassThreeModI4_comm_right (a b c : Kˣ) :
    pfisterClassThreeModI4 a b c = pfisterClassThreeModI4 a c b := by
  rw [pfisterClassThreeModI4_def, pfisterClassThreeModI4_def]
  exact congrArg QuotientAddGroup.mk (Subtype.ext (pfisterClass_three_comm_right a b c))

/-- Additivity of `pfisterClassThreeModI4` in the third slot:
$\overline{\langle\langle a, b, c d \rangle\rangle} =
\overline{\langle\langle a, b, c \rangle\rangle} +
\overline{\langle\langle a, b, d \rangle\rangle}$ in $I(K)^3 / I(K)^4$. -/
@[simp, grind =]
theorem pfisterClassThreeModI4_mul_third (a b c d : Kˣ) :
    pfisterClassThreeModI4 a b (c * d) =
      pfisterClassThreeModI4 a b c + pfisterClassThreeModI4 a b d := by
  rw [pfisterClassThreeModI4_def, pfisterClassThreeModI4_def, pfisterClassThreeModI4_def,
    ← QuotientAddGroup.mk_add, QuotientAddGroup.eq, mem_fundamentalI4InI3]
  have hcoe : ((-⟨pfisterClass ![a, b, c * d], pfisterClass_mem_fundamentalIdeal_pow _⟩ +
      (⟨pfisterClass ![a, b, c], pfisterClass_mem_fundamentalIdeal_pow _⟩ +
        ⟨pfisterClass ![a, b, d], pfisterClass_mem_fundamentalIdeal_pow _⟩) :
        ↥(fundamentalIdeal K ^ 3)) : WittRing K) = pfisterClass ![a, b, c, d] := by
    rw [AddMemClass.coe_add, NegMemClass.coe_neg, AddMemClass.coe_add]
    change -pfisterClass ![a, b, c * d] + (pfisterClass ![a, b, c] + pfisterClass ![a, b, d]) =
      pfisterClass ![a, b, c, d]
    rw [pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, pfisterClass_three_eq_mul,
      pfisterClass_four_eq_mul, oneFoldPfisterClass_mul]
    ring
  rw [hcoe]
  exact pfisterClass_mem_fundamentalIdeal_pow ![a, b, c, d]

/-- Additivity of `pfisterClassThreeModI4` in the second slot. -/
@[simp, grind =]
theorem pfisterClassThreeModI4_mul_second (a b c d : Kˣ) :
    pfisterClassThreeModI4 a (b * c) d =
      pfisterClassThreeModI4 a b d + pfisterClassThreeModI4 a c d := by
  rw [pfisterClassThreeModI4_comm_right a (b * c) d, pfisterClassThreeModI4_mul_third,
    pfisterClassThreeModI4_comm_right a d b, pfisterClassThreeModI4_comm_right a d c]

/-- Additivity of `pfisterClassThreeModI4` in the first slot. -/
@[simp, grind =]
theorem pfisterClassThreeModI4_mul_first (a b c d : Kˣ) :
    pfisterClassThreeModI4 (a * b) c d =
      pfisterClassThreeModI4 a c d + pfisterClassThreeModI4 b c d := by
  rw [pfisterClassThreeModI4_comm_left (a * b) c d, pfisterClassThreeModI4_mul_second,
    pfisterClassThreeModI4_comm_left c a d, pfisterClassThreeModI4_comm_left c b d]

/-- If the quaternion symbol $[(a, b)]$ splits, then
$\overline{\langle\langle a, b, c \rangle\rangle} = 0$ in $I(K)^3 / I(K)^4$. -/
theorem pfisterClassThreeModI4_eq_zero_of_quaternionClass_eq_one {a b : Kˣ} (c : Kˣ)
    (h : BrauerGroup.quaternionClass a b = 1) :
    pfisterClassThreeModI4 a b c = 0 := by
  rw [pfisterClassThreeModI4_def, QuotientAddGroup.eq_zero_iff, mem_fundamentalI4InI3]
  have hz : pfisterClass ![a, b, c] = 0 := by
    rw [pfisterClass_three_eq_mul, ← pfisterClass_two_eq_mul,
      (pfisterClass_two_eq_zero_iff_quaternionClass_eq_one a b).mpr h, zero_mul]
  change pfisterClass ![a, b, c] ∈ fundamentalIdeal K ^ 4
  rw [hz]
  exact zero_mem _

/-- Equal quaternion symbols $[(a, b)] = [(c, d)]$ yield equal classes
$\overline{\langle\langle a, b, e \rangle\rangle} =
\overline{\langle\langle c, d, e \rangle\rangle}$ in $I(K)^3 / I(K)^4$. -/
theorem pfisterClassThreeModI4_eq_of_quaternionClass_eq {a b c d : Kˣ} (e : Kˣ)
    (h : BrauerGroup.quaternionClass a b = BrauerGroup.quaternionClass c d) :
    pfisterClassThreeModI4 a b e = pfisterClassThreeModI4 c d e := by
  rw [pfisterClassThreeModI4_def, pfisterClassThreeModI4_def]
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  change pfisterClass ![a, b, e] = pfisterClass ![c, d, e]
  rw [pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, ← pfisterClass_two_eq_mul,
    ← pfisterClass_two_eq_mul, pfisterClass_two_eq_of_quaternionClass_eq h]

/-- If the third slot is a square in $K^\times$, then
$\overline{\langle\langle a, b, c \rangle\rangle} = 0$ in $I(K)^3 / I(K)^4$. -/
theorem pfisterClassThreeModI4_eq_zero_of_isSquare_third (a b : Kˣ) {c : Kˣ} (hc : IsSquare c) :
    pfisterClassThreeModI4 a b c = 0 := by
  rw [pfisterClassThreeModI4_def, QuotientAddGroup.eq_zero_iff, mem_fundamentalI4InI3]
  change pfisterClass ![a, b, c] ∈ fundamentalIdeal K ^ 4
  rw [pfisterClass_three_eq_mul, oneFoldPfisterClass_eq_zero_iff.mpr hc, mul_zero]
  exact zero_mem _

end FundamentalIdealCubeQuot

/-! ### 4. Six-dimensional Albert forms and similarity factors -/

section AlbertForms

variable {K : Type u} [Field K]

/-- The six-dimensional **Albert form** attached to two pairs of units $(a, b)$ and $(c, d)$:
$\langle a, b, -a b, -c, -d, c d \rangle$, whose Witt class equals
$\langle\langle c, d \rangle\rangle - \langle\langle a, b \rangle\rangle$. -/
def albertForm (a b c d : Kˣ) : QuadraticForm K (Fin 6 → K) :=
  weightedSumSquares K
    ![(a : K), (b : K), -(a * b : K), -(c : K), -(d : K), (c * d : K)]

/-- Definitional expansion of `TauCeti.albertForm`. -/
theorem albertForm_def (a b c d : Kˣ) :
    albertForm a b c d =
      weightedSumSquares K
        ![(a : K), (b : K), -(a * b : K), -(c : K), -(d : K), (c * d : K)] := rfl

/-- The diagonal presentation of the six-dimensional Albert form `albertForm a b c d`. -/
def albertPresentation (a b c d : Kˣ) : RegularFormPresentation K :=
  ⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩

/-- Definitional expansion of `TauCeti.albertPresentation`. -/
theorem albertPresentation_def (a b c d : Kˣ) :
    albertPresentation a b c d = ⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩ := rfl

/-- `albertForm a b c d` is the form presented by `albertPresentation a b c d`. -/
theorem albertForm_eq_presentedForm (a b c d : Kˣ) :
    albertForm a b c d = presentedForm (⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩ :
      RegularFormPresentation K) := by
  rw [albertForm_def, presentedForm_eq_weightedSumSquares_coe]
  congr 1
  funext i
  fin_cases i <;> simp

section InvertibleTwo

variable [Invertible (2 : K)]

/-- Every six-dimensional Albert form over a field of characteristic $\neq 2$ is nondegenerate. -/
theorem nondegenerate_albertForm (a b c d : Kˣ) : (albertForm a b c d).Nondegenerate := by
  rw [albertForm_eq_presentedForm]
  exact nondegenerate_presentedForm ⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩

/-- Equal-rank regular-form classes with the same Witt class are equal (by Witt cancellation). -/
private theorem eq_of_rank_eq_of_wittClass_eq {x y : RegularFormClass K}
    (hr : x.rank = y.rank) (hw : wittClass x = wittClass y) : x = y := by
  obtain ⟨m, n, hmn⟩ := wittClass_eq_iff_exists_nsmul.mp hw
  have hrank := congrArg RegularFormClass.rank hmn
  simp only [RegularFormClass.rank_add, RegularFormClass.rank_nsmul,
    rank_hyperbolicClass, hr] at hrank
  have hmn_eq : m = n := by omega
  subst hmn_eq
  exact add_left_cancel hmn

/-- The Witt class of `albertForm a b c d` equals
$\langle\langle c, d \rangle\rangle - \langle\langle a, b \rangle\rangle$ in `WittRing K`. -/
theorem wittClass_albertForm_eq_sub (a b c d : Kˣ) :
    wittClass (formClass (albertForm a b c d) (nondegenerate_albertForm a b c d)) =
      pfisterClass ![c, d] - pfisterClass ![a, b] := by
  have hclass : formClass (albertForm a b c d) (nondegenerate_albertForm a b c d) =
      Quotient.mk (regularFormSetoid K) ⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩ :=
    formClass_mk _ _ _ (albertForm_eq_presentedForm a b c d ▸ QuadraticMap.Equivalent.refl _)
  rw [hclass]
  have htail : ∀ (n : ℕ) (w : Fin (n + 1) → Kˣ),
      Quotient.mk (regularFormSetoid K) ⟨n + 1, w⟩ =
        RegularFormClass.mkRankOne (w 0) +
          Quotient.mk (regularFormSetoid K) ⟨n, fun i ↦ w i.succ⟩ := fun n w ↦
    RegularFormClass.mk_succ_eq_mk_rankOne_add w
  have hsplit :
      Quotient.mk (regularFormSetoid K) ⟨6, ![a, b, -(a * b), -c, -d, c * d]⟩ =
        RegularFormClass.mkRankOne a + RegularFormClass.mkRankOne b +
          RegularFormClass.mkRankOne (-(a * b)) + RegularFormClass.mkRankOne (-c) +
          RegularFormClass.mkRankOne (-d) + RegularFormClass.mkRankOne (c * d) := by
    rw [htail 5 _, htail 4 _, htail 3 _, htail 2 _, htail 1 _, htail 0 _]
    have h0 : Quotient.mk (regularFormSetoid K)
        (⟨0, fun i : Fin 0 ↦ ![a, b, -(a * b), -c, -d, c * d]
          i.succ.succ.succ.succ.succ.succ⟩ : RegularFormPresentation K) = 0 :=
      RegularFormClass.rank_eq_zero_iff.mp (RegularFormClass.rank_mk _)
    rw [h0, add_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    abel
  rw [hsplit]
  simp only [map_add, wittClass_mkRankOne_neg, pfisterClass_two_eq_mul,
    oneFoldPfisterClass_eq_one_sub_mkRankOne, ← wittClass_mkRankOne_mul]
  ring

/-- Difference of Witt classes between a scaled Albert form $q \cdot \mathrm{Albert}(a, b, c, d)$
and $\mathrm{Albert}(a, b, c, d)$ equals
$\langle\langle a, b, q \rangle\rangle - \langle\langle c, d, q \rangle\rangle$. -/
theorem albertForm_smul_wittClass_sub_eq (a b c d q : Kˣ) :
    wittClass (formClass ((q : K) • albertForm a b c d)
        ((QuadraticMap.nondegenerate_smul_iff q.isUnit _).mpr
          (nondegenerate_albertForm a b c d))) -
      wittClass (formClass (albertForm a b c d) (nondegenerate_albertForm a b c d)) =
      pfisterClass ![a, b, q] - pfisterClass ![c, d, q] := by
  rw [formClass_smul q (albertForm a b c d) (nondegenerate_albertForm a b c d), map_mul,
    ← RegularFormClass.mkRankOne_def, wittClass_albertForm_eq_sub,
    pfisterClass_three_eq_mul, pfisterClass_three_eq_mul, ← pfisterClass_two_eq_mul,
    ← pfisterClass_two_eq_mul, oneFoldPfisterClass_eq_one_sub_mkRankOne]
  ring

/-- **Similarity factor criterion for Albert forms**: a unit $q \in K^\times$ is a similarity factor
of the Albert form $\langle a, b, -a b, -c, -d, c d \rangle$ if and only if
$\langle\langle a, b, q \rangle\rangle - \langle\langle c, d, q \rangle\rangle = 0$ in `WittRing K`.
-/
theorem mem_similarityFactorGroup_albertForm_iff_pfisterClass_three_sub_eq_zero
    (a b c d q : Kˣ) :
    q ∈ (albertForm a b c d).similarityFactorGroup ↔
      pfisterClass ![a, b, q] - pfisterClass ![c, d, q] = 0 := by
  rw [QuadraticMap.mem_similarityFactorGroup_iff,
    ← formClass_eq_iff ((q : K) • albertForm a b c d)
      ((QuadraticMap.nondegenerate_smul_iff q.isUnit _).mpr (nondegenerate_albertForm a b c d))
      (albertForm a b c d) (nondegenerate_albertForm a b c d)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← albertForm_smul_wittClass_sub_eq, h, sub_self]
  · refine eq_of_rank_eq_of_wittClass_eq ?_ (sub_eq_zero.mp ?_)
    · rw [rank_formClass, rank_formClass]
    · rwa [albertForm_smul_wittClass_sub_eq]

/-- Every similarity factor $q$ of the Albert form `albertForm a b c d` equates the three-fold
Pfister classes $\overline{\langle\langle a, b, q \rangle\rangle} =
\overline{\langle\langle c, d, q \rangle\rangle}$ in $I(K)^3 / I(K)^4$. -/
theorem pfisterClassThreeModI4_eq_of_mem_similarityFactorGroup_albertForm
    {a b c d q : Kˣ} (hq : q ∈ (albertForm a b c d).similarityFactorGroup) :
    pfisterClassThreeModI4 a b q = pfisterClassThreeModI4 c d q := by
  rw [pfisterClassThreeModI4_eq_iff,
    (mem_similarityFactorGroup_albertForm_iff_pfisterClass_three_sub_eq_zero a b c d q).mp hq]
  exact zero_mem _

end InvertibleTwo

end AlbertForms

/-! ### 5. Real and algebraically closed witnesses -/

section Witnesses

/-- For every ordering $\alpha \in \mathrm{Sper}(K)$ and every $n \in \mathbb{N}$, the ordering
signature of any element of $I(K)^n$ is divisible by $2^n$. -/
theorem two_pow_dvd_orderingSignature_of_mem_fundamentalIdeal_pow
    {K : Type u} [Field K] [Invertible (2 : K)] (α : RealSpectrum K) :
    ∀ {n : ℕ} {x : WittRing K}, x ∈ fundamentalIdeal K ^ n →
      ((2 : ℤ) ^ n) ∣ WittRing.orderingSignature α x
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    classical
    have hx' : x ∈ AddSubgroup.closure (Set.range (pfisterClass (K := K) (n := n + 1))) := by
      rw [← fundamentalIdeal_pow_eq_addClosure (Nat.succ_pos n), Submodule.mem_toAddSubgroup]
      exact hx
    clear hx
    induction hx' using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      rw [pfisterClass_eq_prod, map_prod]
      have hfac : ∀ i : Fin (n + 1),
          (2 : ℤ) ∣ WittRing.orderingSignature α (oneFoldPfisterClass (a i)) := fun i ↦ by
        rw [WittRing.orderingSignature_oneFoldPfisterClass]
        split_ifs
        · exact dvd_zero 2
        · exact dvd_refl 2
      have hprod : (∏ _i : Fin (n + 1), (2 : ℤ)) ∣
          ∏ i : Fin (n + 1), WittRing.orderingSignature α (oneFoldPfisterClass (a i)) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hfac i
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
    | zero =>
      rw [map_zero]
      exact dvd_zero _
    | add y z _ _ ihy ihz =>
      rw [map_add]
      exact dvd_add ihy ihz
    | neg y _ ihy =>
      rw [map_neg]
      exact dvd_neg.mpr ihy

/-- Over $\mathbb{R}$, the three-fold Pfister class $\langle\langle -1, -1, -1 \rangle\rangle$
does not lie in $I(\mathbb{R})^4$ (its real signature is $8$, which is not divisible by $16$). -/
theorem pfisterClass_three_neg_one_real_notMem_fundamentalIdeal_pow_four :
    pfisterClass ![(-1 : ℝˣ), -1, -1] ∉ fundamentalIdeal ℝ ^ 4 := by
  intro hmem
  let α : RealSpectrum ℝ := RealSpectrum.ofLinearOrder ℝ
  have hdvd :
      ((2 : ℤ) ^ 4) ∣ WittRing.orderingSignature α (pfisterClass ![(-1 : ℝˣ), -1, -1]) :=
    two_pow_dvd_orderingSignature_of_mem_fundamentalIdeal_pow α hmem
  have hval : WittRing.orderingSignature α (pfisterClass ![(-1 : ℝˣ), -1, -1]) = 8 := by
    rw [pfisterClass_three_eq_mul, map_mul, map_mul, oneFoldPfisterClass_neg_one, two_nsmul,
      map_add, map_one]
    norm_num
  rw [hval] at hdvd
  norm_num at hdvd

/-- Over $\mathbb{R}$, $\overline{\langle\langle -1, -1, -1 \rangle\rangle} \neq 0$ in
$I(\mathbb{R})^3 / I(\mathbb{R})^4$. -/
theorem pfisterClassThreeModI4_neg_one_real_ne_zero :
    pfisterClassThreeModI4 (-1 : ℝˣ) (-1) (-1) ≠ 0 := by
  rw [pfisterClassThreeModI4_def, ne_eq, QuotientAddGroup.eq_zero_iff, mem_fundamentalI4InI3]
  exact pfisterClass_three_neg_one_real_notMem_fundamentalIdeal_pow_four

/-- Non-vacuity witness: the graded quotient $I(\mathbb{R})^3 / I(\mathbb{R})^4$ is nontrivial. -/
instance nontrivial_fundamentalIdealCubeQuot_real :
    Nontrivial (FundamentalIdealCubeQuot ℝ) :=
  ⟨⟨pfisterClassThreeModI4 (-1 : ℝˣ) (-1) (-1), 0, pfisterClassThreeModI4_neg_one_real_ne_zero⟩⟩

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \neq 2$, every unit is a square
and every one-fold Pfister class vanishes in `WittRing K`. -/
@[simp]
theorem oneFoldPfisterClass_eq_zero_of_isAlgClosed {K : Type u} [Field K] [Invertible (2 : K)]
    [IsAlgClosed K] (a : Kˣ) : oneFoldPfisterClass a = 0 := by
  rw [oneFoldPfisterClass_eq_zero_iff]
  obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (a : K)
  have hr0 : r ≠ 0 := fun h0 ↦ a.ne_zero (by rw [hr, h0, mul_zero])
  exact ⟨Units.mk0 r hr0, Units.ext hr⟩

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \neq 2$, every two-fold Pfister
class vanishes in `WittRing K`. -/
@[grind =]
theorem pfisterClass_two_eq_zero_of_isAlgClosed {K : Type u} [Field K] [Invertible (2 : K)]
    [IsAlgClosed K] (a b : Kˣ) : pfisterClass ![a, b] = 0 := by
  rw [pfisterClass_two_eq_mul, oneFoldPfisterClass_eq_zero_of_isAlgClosed, zero_mul]

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \neq 2$, the fundamental ideal
$I(K)$ vanishes. -/
theorem fundamentalIdeal_eq_bot_of_isAlgClosed {K : Type u} [Field K] [Invertible (2 : K)]
    [IsAlgClosed K] : fundamentalIdeal K = ⊥ := by
  rw [fundamentalIdeal_eq_span_oneFoldPfisterClass, Ideal.span_eq_bot]
  rintro _ ⟨a, rfl⟩
  exact oneFoldPfisterClass_eq_zero_of_isAlgClosed a

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \neq 2$, the graded quotient
$I(K)^3 / I(K)^4$ is a subsingleton. -/
instance subsingleton_fundamentalIdealCubeQuot_of_isAlgClosed {K : Type u} [Field K]
    [Invertible (2 : K)] [IsAlgClosed K] : Subsingleton (FundamentalIdealCubeQuot K) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
      have hzero : ∀ z : ↥(fundamentalIdeal K ^ 3), (z : WittRing K) = 0 := fun z ↦ by
        have hbot : ∀ w : WittRing K, w ∈ fundamentalIdeal K → w = 0 := fun w hw ↦ by
          rw [fundamentalIdeal_eq_bot_of_isAlgClosed] at hw
          exact Ideal.mem_bot.mp hw
        exact hbot (z : WittRing K) (Ideal.pow_le_self (by decide : 3 ≠ 0) z.2)
      rw [hzero x, hzero y]

end Witnesses

end TauCeti
