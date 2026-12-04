module

public import PaperLib.Algebra.Group.ToddDenominator
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Graded Rational Chow Structures and Universal Todd Polynomials

This module develops graded rational Chow structures over commutative `ℚ`-algebras, universal Todd
polynomials through codimension `4`, unipotent invertibility of truncated Todd classes in bounded
codimension, the truncated exponential line-bundle Chern character, splitting-principle and
universal Todd denominator-clearing identities, low-dimensional degree expansions in dimensions
`d = 1, 2, 3`, and the hyperplane polynomial Chow model `ℚ[X]` with explicit threefold integral and
non-tautology witnesses.

## Main declarations

- `Nat.toddDenominator_four`, `AlgebraicGeometry.IsGradedRatChow`,
  `AlgebraicGeometry.IsGradedRatChow.toddTrunc3_sub_one_pow_succ_eq_zero_of_gt_eq_bot`,
  `AlgebraicGeometry.IsGradedRatChow.isUnit_toddTrunc3_of_gt_eq_bot`.
- `AlgebraicGeometry.toddPoly0`, `AlgebraicGeometry.toddPoly1`, `AlgebraicGeometry.toddPoly2`,
  `AlgebraicGeometry.toddPoly3`, `AlgebraicGeometry.toddPoly4`, `AlgebraicGeometry.toddTrunc3`,
  `AlgebraicGeometry.truncChernChar`, `AlgebraicGeometry.toddSplitFactor2`,
  `AlgebraicGeometry.toddSplitFactor4`.
- `AlgebraicGeometry.coeff_one_toddSplitFactor2_mul_three`,
  `AlgebraicGeometry.coeff_two_toddSplitFactor2_mul_three`,
  `AlgebraicGeometry.coeff_three_toddSplitFactor2_mul_three`,
  `AlgebraicGeometry.coeff_four_toddSplitFactor4_mul_four`,
  `AlgebraicGeometry.IsGradedRatChow.truncChernChar_add_sub_mul_mem_iSup_gt`,
  `AlgebraicGeometry.IsGradedRatChow.deg_truncChernChar_add_mul_eq`,
  `AlgebraicGeometry.IsGradedRatChow.deg_truncChernChar_one_mul_toddTrunc3`,
  `AlgebraicGeometry.IsGradedRatChow.deg_truncChernChar_two_mul_toddTrunc3`,
  `AlgebraicGeometry.IsGradedRatChow.deg_truncChernChar_three_mul_toddTrunc3`.
- `AlgebraicGeometry.polyHyperplaneCodim`, `AlgebraicGeometry.polyHyperplaneIntegral`,
  `AlgebraicGeometry.isGradedRatChow_polyHyperplane`,
  `AlgebraicGeometry.not_isGradedRatChow_polyHyperplane_of_ne`,
  `AlgebraicGeometry.polyHyperplaneIntegral_three_truncChernChar_toddTrunc3`.
-/

@[expose] public section

namespace Nat

/-- The $4$-th universal Todd denominator is $T_4 = 720$. -/
@[simp, grind =] theorem toddDenominator_four : toddDenominator 4 = 720 := by decide

end Nat

namespace AlgebraicGeometry

section GradedChowAndToddDefs

/-- The $0$-th universal Todd polynomial $\mathrm{td}_0 = 1$. -/
def toddPoly0 (A : Type*) [One A] : A := 1

/-- Simplification of the $0$-th universal Todd polynomial `toddPoly0 A` to `1`. -/
@[simp, grind =] theorem toddPoly0_eq_one {A : Type*} [One A] : toddPoly0 A = 1 := rfl

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- A pair `(C, deg)` of `ℚ`-submodules `C : ℕ → Submodule ℚ A` and a `ℚ`-linear functional
`deg : A →ₗ[ℚ] ℚ` is a $d$-dimensional graded rational Chow structure on `A` if `1 ∈ C 0`, `C` is
multiplicatively graded, and `deg` vanishes on `C k` for every `k ≠ d`. -/
def IsGradedRatChow (d : ℕ) (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) : Prop :=
  (1 : A) ∈ C 0 ∧ (∀ ⦃p q : ℕ⦄ ⦃x y : A⦄, x ∈ C p → y ∈ C q → x * y ∈ C (p + q)) ∧
    ∀ ⦃k : ℕ⦄ ⦃x : A⦄, k ≠ d → x ∈ C k → deg x = 0

/-- Definitional unfolding of `IsGradedRatChow`. -/
theorem isGradedRatChow_def (d : ℕ) (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) :
    IsGradedRatChow d C deg =
      ((1 : A) ∈ C 0 ∧ (∀ ⦃p q : ℕ⦄ ⦃x y : A⦄, x ∈ C p → y ∈ C q → x * y ∈ C (p + q)) ∧
        ∀ ⦃k : ℕ⦄ ⦃x : A⦄, k ≠ d → x ∈ C k → deg x = 0) := rfl

/-- Characterization of `IsGradedRatChow` by unit membership, multiplicative grading, and
off-top-codimension degree vanishing. -/
@[grind =] theorem isGradedRatChow_iff (d : ℕ) (C : ℕ → Submodule ℚ A) (deg : A →ₗ[ℚ] ℚ) :
    IsGradedRatChow d C deg ↔
      (1 : A) ∈ C 0 ∧ (∀ ⦃p q : ℕ⦄ ⦃x y : A⦄, x ∈ C p → y ∈ C q → x * y ∈ C (p + q)) ∧
        ∀ ⦃k : ℕ⦄ ⦃x : A⦄, k ≠ d → x ∈ C k → deg x = 0 := Iff.rfl

/-- In a graded rational Chow structure, the multiplicative unit `1` lies in codimension `0`. -/
theorem IsGradedRatChow.one_mem {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) : (1 : A) ∈ C 0 := h.1

/-- In a graded rational Chow structure, the product of classes in `C p` and `C q` lies in
`C (p + q)`. -/
theorem IsGradedRatChow.mul_mem {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {p q : ℕ} {x y : A} (hx : x ∈ C p) (hy : y ∈ C q) :
    x * y ∈ C (p + q) := h.2.1 hx hy

/-- In a graded rational Chow structure, the `n`-th power of a class in `C p` lies in `C (n * p)`.
-/
theorem IsGradedRatChow.pow_mem {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {p : ℕ} {x : A} (hx : x ∈ C p) :
    ∀ n : ℕ, x ^ n ∈ C (n * p)
  | 0 => by simpa using h.one_mem
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact h.mul_mem (h.pow_mem hx n) hx

/-- In a graded rational Chow structure, the `n`-th power of a codimension-`1` class lies in
`C n`. -/
theorem IsGradedRatChow.pow_mem_of_mem_one {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {x : A} (hx : x ∈ C 1) (n : ℕ) : x ^ n ∈ C n := by
  simpa using h.pow_mem hx n

/-- In a $d$-dimensional graded rational Chow structure, `deg` vanishes on `C k` whenever
`k ≠ d`. -/
theorem IsGradedRatChow.deg_eq_zero_of_ne {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {k : ℕ} (hk : k ≠ d) {x : A} (hx : x ∈ C k) :
    deg x = 0 := h.2.2 hk hx

private lemma span_iUnion_gt_eq_iSup (C : ℕ → Submodule ℚ A) (d : ℕ) :
    Submodule.span ℚ (⋃ k > d, (C k : Set A)) = ⨆ k > d, C k := by
  simp_rw [Submodule.span_iUnion, Submodule.span_coe_eq_restrictScalars,
    Submodule.restrictScalars_self]

private lemma mem_iSup_gt_of_gt {C : ℕ → Submodule ℚ A} {d k : ℕ} (hk : k > d) {x : A}
    (hx : x ∈ C k) : x ∈ ⨆ m > d, C m := by
  rw [← span_iUnion_gt_eq_iSup]; exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)

/-- In a $d$-dimensional graded rational Chow structure, `deg` vanishes on the tail submodule
`⨆ k > d, C k`. -/
theorem IsGradedRatChow.deg_eq_zero_of_mem_iSup_gt {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) {x : A} (hx : x ∈ ⨆ k > d, C k) :
    deg x = 0 := by
  rw [← span_iUnion_gt_eq_iSup] at hx
  refine Submodule.span_induction ?_ (map_zero deg)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
  rintro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨k, hk, hyk⟩
  exact h.deg_eq_zero_of_ne (by omega) hyk

/-- The $1$-st universal Todd polynomial $\mathrm{td}_1(c_1) = \frac{1}{2} c_1$. -/
def toddPoly1 (c1 : A) : A := (1 / 2 : ℚ) • c1

/-- The $2$-nd universal Todd polynomial $\mathrm{td}_2(c_1, c_2) = \frac{1}{12}(c_1^2 + c_2)$. -/
def toddPoly2 (c1 c2 : A) : A := (1 / 12 : ℚ) • (c1 ^ 2 + c2)

/-- The $3$-rd universal Todd polynomial $\mathrm{td}_3(c_1, c_2) = \frac{1}{24} c_1 c_2$. -/
def toddPoly3 (c1 c2 : A) : A := (1 / 24 : ℚ) • (c1 * c2)

/-- The $4$-th universal Todd polynomial
$\mathrm{td}_4(c_1, c_2, c_3, c_4) = \frac{1}{720}(-c_1^4 + 4 c_1^2 c_2 + 3 c_2^2 + c_1 c_3 - c_4)$.
-/
def toddPoly4 (c1 c2 c3 c4 : A) : A :=
  (1 / 720 : ℚ) • (-c1 ^ 4 + 4 • (c1 ^ 2 * c2) + 3 • c2 ^ 2 + c1 * c3 - c4)

/-- The inhomogeneous Todd class `1 + toddPoly1 c1 + toddPoly2 c1 c2 + toddPoly3 c1 c2`. -/
def toddTrunc3 (c1 c2 : A) : A := 1 + toddPoly1 c1 + toddPoly2 c1 c2 + toddPoly3 c1 c2

/-- Definitional unfolding of `toddPoly1`. -/
theorem toddPoly1_def (c1 : A) : toddPoly1 c1 = (1 / 2 : ℚ) • c1 := rfl

/-- Definitional unfolding of `toddPoly2`. -/
theorem toddPoly2_def (c1 c2 : A) : toddPoly2 c1 c2 = (1 / 12 : ℚ) • (c1 ^ 2 + c2) := rfl

/-- Definitional unfolding of `toddPoly3`. -/
theorem toddPoly3_def (c1 c2 : A) : toddPoly3 c1 c2 = (1 / 24 : ℚ) • (c1 * c2) := rfl

/-- Definitional unfolding of `toddPoly4`. -/
theorem toddPoly4_def (c1 c2 c3 c4 : A) :
    toddPoly4 c1 c2 c3 c4 =
      (1 / 720 : ℚ) • (-c1 ^ 4 + 4 • (c1 ^ 2 * c2) + 3 • c2 ^ 2 + c1 * c3 - c4) := rfl

/-- Definitional unfolding of `toddTrunc3`. -/
theorem toddTrunc3_def (c1 c2 : A) :
    toddTrunc3 c1 c2 = 1 + toddPoly1 c1 + toddPoly2 c1 c2 + toddPoly3 c1 c2 := rfl

/-- Vanishing of `toddPoly1` at `0`. -/
@[simp, grind =] theorem toddPoly1_zero : toddPoly1 (0 : A) = 0 := smul_zero _

/-- Vanishing of `toddPoly2` at `(0, 0)`. -/
@[simp, grind =] theorem toddPoly2_zero : toddPoly2 (0 : A) 0 = 0 := by simp [toddPoly2]

/-- Vanishing of `toddPoly3` when the first Chern class is `0`. -/
@[simp, grind =] theorem toddPoly3_zero_left (c2 : A) : toddPoly3 (0 : A) c2 = 0 := by
  simp [toddPoly3]

/-- Vanishing of `toddPoly3` when the second Chern class is `0`. -/
@[simp, grind =] theorem toddPoly3_zero_right (c1 : A) : toddPoly3 c1 (0 : A) = 0 := by
  simp [toddPoly3]

/-- Vanishing of `toddPoly4` at `(0, 0, 0, 0)`. -/
@[simp, grind =] theorem toddPoly4_zero : toddPoly4 (0 : A) 0 0 0 = 0 := by simp [toddPoly4]

/-- Evaluation of `toddTrunc3` at `(0, 0)` equals `1`. -/
@[simp, grind =] theorem toddTrunc3_zero : toddTrunc3 (0 : A) 0 = 1 := by simp [toddTrunc3]

/-- Functoriality of `toddPoly1` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddPoly1 (φ : A →ₐ[ℚ] B) (c1 : A) :
    φ (toddPoly1 c1) = toddPoly1 (φ c1) := map_smul φ _ _

/-- Functoriality of `toddPoly2` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddPoly2 (φ : A →ₐ[ℚ] B) (c1 c2 : A) :
    φ (toddPoly2 c1 c2) = toddPoly2 (φ c1) (φ c2) := by simp [toddPoly2]

/-- Functoriality of `toddPoly3` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddPoly3 (φ : A →ₐ[ℚ] B) (c1 c2 : A) :
    φ (toddPoly3 c1 c2) = toddPoly3 (φ c1) (φ c2) := by simp [toddPoly3]

/-- Functoriality of `toddPoly4` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddPoly4 (φ : A →ₐ[ℚ] B) (c1 c2 c3 c4 : A) :
    φ (toddPoly4 c1 c2 c3 c4) = toddPoly4 (φ c1) (φ c2) (φ c3) (φ c4) := by
  simp [toddPoly4, map_ofNat]

/-- Functoriality of `toddTrunc3` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddTrunc3 (φ : A →ₐ[ℚ] B) (c1 c2 : A) :
    φ (toddTrunc3 c1 c2) = toddTrunc3 (φ c1) (φ c2) := by simp [toddTrunc3]

/-- Codimension-`1` membership of `toddPoly1 c1` when `c1 ∈ C 1`. -/
theorem toddPoly1_mem {C : ℕ → Submodule ℚ A} {c1 : A} (hc1 : c1 ∈ C 1) :
    toddPoly1 c1 ∈ C 1 := Submodule.smul_mem (C 1) _ hc1

/-- Codimension-`2` membership of `toddPoly2 c1 c2` when `c1 ∈ C 1` and `c2 ∈ C 2`. -/
theorem IsGradedRatChow.toddPoly2_mem {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {c1 c2 : A} (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    toddPoly2 c1 c2 ∈ C 2 :=
  Submodule.smul_mem (C 2) _ (add_mem (by simpa [sq] using h.mul_mem hc1 hc1) hc2)

/-- Codimension-`3` membership of `toddPoly3 c1 c2` when `c1 ∈ C 1` and `c2 ∈ C 2`. -/
theorem IsGradedRatChow.toddPoly3_mem {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {c1 c2 : A} (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    toddPoly3 c1 c2 ∈ C 3 := Submodule.smul_mem (C 3) _ (h.mul_mem hc1 hc2)

/-- Codimension-`4` membership of `toddPoly4 c1 c2 c3 c4` when `c_k ∈ C k` for `1 ≤ k ≤ 4`. -/
theorem IsGradedRatChow.toddPoly4_mem {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {c1 c2 c3 c4 : A}
    (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) (hc3 : c3 ∈ C 3) (hc4 : c4 ∈ C 4) :
    toddPoly4 c1 c2 c3 c4 ∈ C 4 :=
  Submodule.smul_mem (C 4) _ <| sub_mem
    (add_mem (add_mem (add_mem (neg_mem (h.pow_mem_of_mem_one hc1 4))
      (nsmul_mem (h.mul_mem (h.pow_mem_of_mem_one hc1 2) hc2) 4))
      (nsmul_mem (by simpa [sq] using h.mul_mem hc2 hc2) 3)) (h.mul_mem hc1 hc3)) hc4

private def tailSubmodule (C : ℕ → Submodule ℚ A) (m : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ (⋃ k ≥ m, (C k : Set A))

private lemma mul_mem_tailSubmodule {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {m n : ℕ} {x y : A}
    (hx : x ∈ tailSubmodule C m) (hy : y ∈ tailSubmodule C n) :
    x * y ∈ tailSubmodule C (m + n) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
  rintro a ha; rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun b₁ b₂ _ _ hb₁ hb₂ ↦ by rw [mul_add]; exact add_mem hb₁ hb₂)
    (fun r b _ hb ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb) hy
  rintro b hb; rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
  exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨p + q, Nat.add_le_add hp hq, h.mul_mem hap hbq⟩)

private lemma pow_succ_mem_tailSubmodule {d : ℕ} {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ}
    (h : IsGradedRatChow d C deg) {u : A} (hu : u ∈ tailSubmodule C 1) :
    ∀ r : ℕ, u ^ (r + 1) ∈ tailSubmodule C (r + 1)
  | 0 => by simpa using hu
  | r + 1 => by rw [pow_succ]; exact mul_mem_tailSubmodule h (pow_succ_mem_tailSubmodule h hu r) hu

/-- In a $d$-dimensional graded rational Chow structure with `∀ k > d, C k = ⊥`, the augmentation
part `toddTrunc3 c1 c2 - 1` for `c1 ∈ C 1`, `c2 ∈ C 2` satisfies
`(toddTrunc3 c1 c2 - 1) ^ (d + 1) = 0`. -/
theorem IsGradedRatChow.toddTrunc3_sub_one_pow_succ_eq_zero_of_gt_eq_bot {d : ℕ}
    {C : ℕ → Submodule ℚ A} {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg)
    (hbdd : ∀ k > d, C k = ⊥) {c1 c2 : A} (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    (toddTrunc3 c1 c2 - 1) ^ (d + 1) = 0 := by
  have hu : toddTrunc3 c1 c2 - 1 ∈ tailSubmodule C 1 := by
    rw [show toddTrunc3 c1 c2 - 1 = toddPoly1 c1 + toddPoly2 c1 c2 + toddPoly3 c1 c2 by
      rw [toddTrunc3_def]; ring]
    exact add_mem (add_mem
      (Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨1, le_rfl, toddPoly1_mem hc1⟩))
      (Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨2, by decide, h.toddPoly2_mem hc1 hc2⟩)))
      (Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨3, by decide, h.toddPoly3_mem hc1 hc2⟩))
  have hpow := pow_succ_mem_tailSubmodule h hu d
  have hbot : tailSubmodule C (d + 1) = ⊥ := by
    rw [tailSubmodule, Submodule.span_eq_bot]
    rintro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
    have hCk : C k = ⊥ := hbdd k (by omega)
    change x ∈ C k at hxk; rwa [hCk, Submodule.mem_bot] at hxk
  rwa [hbot, Submodule.mem_bot] at hpow

/-- In a $d$-dimensional graded rational Chow structure with `∀ k > d, C k = ⊥`, `toddTrunc3 c1 c2`
is automatically a unit in `A` for any `c1 ∈ C 1` and `c2 ∈ C 2`. -/
theorem IsGradedRatChow.isUnit_toddTrunc3_of_gt_eq_bot {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) (hbdd : ∀ k > d, C k = ⊥)
    {c1 c2 : A} (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    IsUnit (toddTrunc3 c1 c2) := by
  have hnil : IsNilpotent (toddTrunc3 c1 c2 - 1) :=
    ⟨d + 1, h.toddTrunc3_sub_one_pow_succ_eq_zero_of_gt_eq_bot hbdd hc1 hc2⟩
  rw [← add_sub_cancel (1 : A) (toddTrunc3 c1 c2)]
  exact hnil.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)

/-- The truncated line-bundle Chern character
$\mathrm{ch}_{\le d}(\ell) = \sum_{k=0}^d \frac{1}{k!} \ell^k$ in a commutative `ℚ`-algebra `A`. -/
def truncChernChar (d : ℕ) (ℓ : A) : A :=
  ∑ k ∈ Finset.range (d + 1), (1 / (k.factorial : ℚ)) • ℓ ^ k

/-- Definitional unfolding of `truncChernChar`. -/
theorem truncChernChar_def (d : ℕ) (ℓ : A) :
    truncChernChar d ℓ = ∑ k ∈ Finset.range (d + 1), (1 / (k.factorial : ℚ)) • ℓ ^ k := rfl

/-- Evaluation of the degree-`0` truncated Chern character at `ℓ` equals `1`. -/
@[simp, grind =] theorem truncChernChar_zero (ℓ : A) : truncChernChar 0 ℓ = 1 := by
  simp [truncChernChar]

/-- Evaluation of `truncChernChar d` at `0` equals `1`. -/
@[simp, grind =] theorem truncChernChar_at_zero (d : ℕ) : truncChernChar d (0 : A) = 1 := by
  rw [truncChernChar, Finset.sum_range_succ']; simp

/-- Explicit expansion of `truncChernChar 1 ℓ` as `1 + ℓ`. -/
@[simp, grind =] theorem truncChernChar_one (ℓ : A) : truncChernChar 1 ℓ = 1 + ℓ := by
  simp [truncChernChar, Finset.sum_range_succ]

/-- Explicit expansion of `truncChernChar 2 ℓ`. -/
@[simp, grind =] theorem truncChernChar_two (ℓ : A) :
    truncChernChar 2 ℓ = 1 + ℓ + (2⁻¹ : ℚ) • ℓ ^ 2 := by
  simp [truncChernChar, Finset.sum_range_succ]

/-- Explicit expansion of `truncChernChar 3 ℓ`. -/
@[simp, grind =] theorem truncChernChar_three (ℓ : A) :
    truncChernChar 3 ℓ = 1 + ℓ + (2⁻¹ : ℚ) • ℓ ^ 2 + (6⁻¹ : ℚ) • ℓ ^ 3 := by
  simp only [truncChernChar, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial, Nat.mul_one, pow_zero, pow_one, Nat.cast_one, one_div]; norm_num

/-- Functoriality of `truncChernChar` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_truncChernChar (φ : A →ₐ[ℚ] B) (d : ℕ) (ℓ : A) :
    φ (truncChernChar d ℓ) = truncChernChar d (φ ℓ) := by simp [truncChernChar]

end GradedChowAndToddDefs

section SplittingAndExp

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Single-root formal Todd factor $1 + \frac{1}{2} x T + \frac{1}{12} x^2 T^2 \in A[T]$. -/
noncomputable def toddSplitFactor2 (x : A) : Polynomial A :=
  1 + Polynomial.C ((1 / 2 : ℚ) • x) * Polynomial.X +
    Polynomial.C ((1 / 12 : ℚ) • x ^ 2) * Polynomial.X ^ 2

/-- Definitional unfolding of `toddSplitFactor2`. -/
theorem toddSplitFactor2_def (x : A) :
    toddSplitFactor2 x = 1 + Polynomial.C ((1 / 2 : ℚ) • x) * Polynomial.X +
      Polynomial.C ((1 / 12 : ℚ) • x ^ 2) * Polynomial.X ^ 2 := rfl

/-- Single-root formal Todd factor
$1 + \frac{1}{2} x T + \frac{1}{12} x^2 T^2 - \frac{1}{720} x^4 T^4 \in A[T]$. -/
noncomputable def toddSplitFactor4 (x : A) : Polynomial A :=
  1 + Polynomial.C ((1 / 2 : ℚ) • x) * Polynomial.X +
    Polynomial.C ((1 / 12 : ℚ) • x ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C ((1 / 720 : ℚ) • x ^ 4) * Polynomial.X ^ 4

/-- Definitional unfolding of `toddSplitFactor4`. -/
theorem toddSplitFactor4_def (x : A) :
    toddSplitFactor4 x = 1 + Polynomial.C ((1 / 2 : ℚ) • x) * Polynomial.X +
      Polynomial.C ((1 / 12 : ℚ) • x ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C ((1 / 720 : ℚ) • x ^ 4) * Polynomial.X ^ 4 := rfl

private lemma poly_coeff_two_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; dsimp only; rw [← add_assoc]

private lemma poly_coeff_three_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only; rw [← add_assoc, ← add_assoc]

private lemma poly_coeff_four_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 4 = p.coeff 0 * q.coeff 4 + p.coeff 1 * q.coeff 3 +
      p.coeff 2 * q.coeff 2 + p.coeff 3 * q.coeff 1 + p.coeff 4 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; dsimp only
  rw [← add_assoc, ← add_assoc, ← add_assoc]

private lemma eq_of_rat_smul_eq (q : ℚ) (hq : q ≠ 0) {x y : A} (h : q • x = q • y) : x = y := by
  rw [← inv_smul_smul₀ hq x, ← inv_smul_smul₀ hq y, h]

private lemma coeff_toddSplitFactor2 (x : A) :
    (toddSplitFactor2 x).coeff 0 = 1 ∧ (toddSplitFactor2 x).coeff 1 = (1 / 2 : ℚ) • x ∧
      (toddSplitFactor2 x).coeff 2 = (1 / 12 : ℚ) • x ^ 2 ∧ (toddSplitFactor2 x).coeff 3 = 0 := by
  simp [toddSplitFactor2, Polynomial.coeff_one]

/-- **Three-root splitting identity in degree $1$** recovering $\mathrm{td}_1(e_1)$. -/
theorem coeff_one_toddSplitFactor2_mul_three (x₁ x₂ x₃ : A) :
    (toddSplitFactor2 x₁ * toddSplitFactor2 x₂ * toddSplitFactor2 x₃).coeff 1 =
      toddPoly1 (x₁ + x₂ + x₃) := by
  rw [Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one]
  simp only [(coeff_toddSplitFactor2 _).1, (coeff_toddSplitFactor2 _).2.1, toddPoly1_def,
    one_mul, mul_one]
  refine eq_of_rat_smul_eq 2 (by norm_num) ?_
  simp only [smul_add, smul_smul]; norm_num; ring

/-- **Three-root splitting identity in degree $2$** recovering $\mathrm{td}_2(e_1, e_2)$. -/
theorem coeff_two_toddSplitFactor2_mul_three (x₁ x₂ x₃ : A) :
    (toddSplitFactor2 x₁ * toddSplitFactor2 x₂ * toddSplitFactor2 x₃).coeff 2 =
      toddPoly2 (x₁ + x₂ + x₃) (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
  rw [poly_coeff_two_mul]
  simp only [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, poly_coeff_two_mul,
    (coeff_toddSplitFactor2 _).1, (coeff_toddSplitFactor2 _).2.1, (coeff_toddSplitFactor2 _).2.2.1,
    toddPoly2_def, one_mul, mul_one]
  refine eq_of_rat_smul_eq 12 (by norm_num) ?_
  simp only [add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- **Three-root splitting identity in degree $3$** recovering $\mathrm{td}_3(e_1, e_2)$ (with
$e_3 = x_1 x_2 x_3$ cancelling identically). -/
theorem coeff_three_toddSplitFactor2_mul_three (x₁ x₂ x₃ : A) :
    (toddSplitFactor2 x₁ * toddSplitFactor2 x₂ * toddSplitFactor2 x₃).coeff 3 =
      toddPoly3 (x₁ + x₂ + x₃) (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
  rw [poly_coeff_three_mul]
  simp only [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, poly_coeff_two_mul,
    poly_coeff_three_mul, (coeff_toddSplitFactor2 _).1, (coeff_toddSplitFactor2 _).2.1,
    (coeff_toddSplitFactor2 _).2.2.1, (coeff_toddSplitFactor2 _).2.2.2, toddPoly3_def, one_mul,
    mul_one, mul_zero, add_zero]
  refine eq_of_rat_smul_eq 24 (by norm_num) ?_
  simp only [add_mul, mul_add, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- **Four-root splitting identity in degree $4$** recovering $\mathrm{td}_4(e_1, e_2, e_3, e_4)$.
-/
theorem coeff_four_toddSplitFactor4_mul_four (x₁ x₂ x₃ x₄ : A) :
    ((toddSplitFactor4 x₁ * toddSplitFactor4 x₂) *
      (toddSplitFactor4 x₃ * toddSplitFactor4 x₄)).coeff 4 =
      toddPoly4 (x₁ + x₂ + x₃ + x₄)
        (x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄)
        (x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄)
        (x₁ * x₂ * x₃ * x₄) := by
  have hc (y : A) : (toddSplitFactor4 y).coeff 0 = 1 ∧
      (toddSplitFactor4 y).coeff 1 = (1 / 2 : ℚ) • y ∧
      (toddSplitFactor4 y).coeff 2 = (1 / 12 : ℚ) • y ^ 2 ∧
      (toddSplitFactor4 y).coeff 3 = 0 ∧
      (toddSplitFactor4 y).coeff 4 = (-1 / 720 : ℚ) • y ^ 4 := by
    simp [toddSplitFactor4, Polynomial.coeff_one, neg_div, neg_smul]
  rw [poly_coeff_four_mul]
  simp only [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, poly_coeff_two_mul,
    poly_coeff_three_mul, poly_coeff_four_mul, (hc _).1, (hc _).2.1, (hc _).2.2.1, (hc _).2.2.2.1,
    (hc _).2.2.2.2, toddPoly4_def, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  refine eq_of_rat_smul_eq 720 (by norm_num) ?_
  simp only [add_mul, mul_add, smul_add, smul_sub, smul_neg, mul_smul_comm, smul_mul_assoc,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- Scaling `toddPoly1 c1` by $T_1 = 2$ clears its denominator to `c1`. -/
theorem toddDenominator_one_smul_toddPoly1 (c1 : A) :
    Nat.toddDenominator 1 • toddPoly1 c1 = c1 := by
  rw [Nat.toddDenominator_one, toddPoly1_def, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num

/-- Explicit clearing of the denominator $2$ on `toddPoly1 c1`. -/
@[simp, grind =] theorem two_mul_toddPoly1 (c1 : A) : 2 * toddPoly1 c1 = c1 := by
  simpa using toddDenominator_one_smul_toddPoly1 c1

/-- Scaling `toddPoly2 c1 c2` by $T_2 = 12$ clears its denominator to `c1 ^ 2 + c2`. -/
theorem toddDenominator_two_smul_toddPoly2 (c1 c2 : A) :
    Nat.toddDenominator 2 • toddPoly2 c1 c2 = c1 ^ 2 + c2 := by
  rw [Nat.toddDenominator_two, toddPoly2_def, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num

/-- Explicit clearing of the denominator $12$ on `toddPoly2 c1 c2`. -/
@[simp, grind =] theorem twelve_mul_toddPoly2 (c1 c2 : A) : 12 * toddPoly2 c1 c2 = c1 ^ 2 + c2 := by
  simpa using toddDenominator_two_smul_toddPoly2 c1 c2

/-- Scaling `toddPoly3 c1 c2` by $T_3 = 24$ clears its denominator to `c1 * c2`. -/
theorem toddDenominator_three_smul_toddPoly3 (c1 c2 : A) :
    Nat.toddDenominator 3 • toddPoly3 c1 c2 = c1 * c2 := by
  rw [Nat.toddDenominator_three, toddPoly3_def, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num

/-- Explicit clearing of the denominator $24$ on `toddPoly3 c1 c2`. -/
@[simp, grind =] theorem twenty_four_mul_toddPoly3 (c1 c2 : A) :
    24 * toddPoly3 c1 c2 = c1 * c2 := by
  simpa using toddDenominator_three_smul_toddPoly3 c1 c2

/-- Scaling `toddPoly4 c1 c2 c3 c4` by $T_4 = 720$ clears its denominator. -/
theorem toddDenominator_four_smul_toddPoly4 (c1 c2 c3 c4 : A) :
    Nat.toddDenominator 4 • toddPoly4 c1 c2 c3 c4 =
      -c1 ^ 4 + 4 • (c1 ^ 2 * c2) + 3 • c2 ^ 2 + c1 * c3 - c4 := by
  rw [Nat.toddDenominator_four, toddPoly4_def, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num

/-- Explicit clearing of the denominator $720$ on `toddPoly4 c1 c2 c3 c4`. -/
@[simp, grind =] theorem seven_hundred_twenty_mul_toddPoly4 (c1 c2 c3 c4 : A) :
    720 * toddPoly4 c1 c2 c3 c4 = -c1 ^ 4 + 4 • (c1 ^ 2 * c2) + 3 • c2 ^ 2 + c1 * c3 - c4 := by
  simpa using toddDenominator_four_smul_toddPoly4 c1 c2 c3 c4

private lemma inv_factorial_mul_choose_eq (i j : ℕ) :
    (1 / ((i + j).factorial : ℚ)) * ((i + j).choose i : ℚ) =
      (1 / (i.factorial : ℚ)) * (1 / (j.factorial : ℚ)) := by
  have hnat : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  have hfac : ((i + j).choose i : ℚ) * ((i.factorial : ℚ) * (j.factorial : ℚ)) =
      ((i + j).factorial : ℚ) := by
    have hq := congrArg (Nat.cast (R := ℚ)) hnat; push_cast at hq; linarith
  have hi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hij : ((i + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (i + j).factorial_ne_zero
  field_simp [hi, hj, hij]; linarith

/-- **Truncated Chern-character multiplicativity modulo $C^{> d}$**: if `ℓ₁, ℓ₂ ∈ C 1`, then
`truncChernChar d (ℓ₁ + ℓ₂) - truncChernChar d ℓ₁ * truncChernChar d ℓ₂ ∈ ⨆ k > d, C k`. -/
theorem IsGradedRatChow.truncChernChar_add_sub_mul_mem_iSup_gt {d : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) {ℓ₁ ℓ₂ : A} (h₁ : ℓ₁ ∈ C 1)
    (h₂ : ℓ₂ ∈ C 1) :
    truncChernChar d (ℓ₁ + ℓ₂) - truncChernChar d ℓ₁ * truncChernChar d ℓ₂ ∈ ⨆ k > d, C k := by
  let S : Finset (ℕ × ℕ) := Finset.range (d + 1) ×ˢ Finset.range (d + 1)
  let term (ij : ℕ × ℕ) : A :=
    ((1 / (ij.1.factorial : ℚ)) • ℓ₁ ^ ij.1) * ((1 / (ij.2.factorial : ℚ)) • ℓ₂ ^ ij.2)
  have hprod : truncChernChar d ℓ₁ * truncChernChar d ℓ₂ = ∑ ij ∈ S, term ij := by
    rw [truncChernChar_def, truncChernChar_def, Finset.sum_mul_sum, ← Finset.sum_product']
  have hadd : truncChernChar d (ℓ₁ + ℓ₂) = ∑ ij ∈ S.filter (fun ij ↦ ij.1 + ij.2 ≤ d), term ij := by
    rw [truncChernChar_def]
    calc
      ∑ k ∈ Finset.range (d + 1), (1 / (k.factorial : ℚ)) • (ℓ₁ + ℓ₂) ^ k
        = ∑ k ∈ Finset.range (d + 1), ∑ ij ∈ Finset.antidiagonal k, term ij := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Commute.add_pow' (Commute.all ℓ₁ ℓ₂), Finset.smul_sum]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hk : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
          subst hk; dsimp only [term]
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_factorial_mul_choose_eq,
            smul_mul_smul_comm]
      _ = ∑ ij ∈ (Finset.range (d + 1)).biUnion Finset.antidiagonal, term ij := by
          rw [Finset.sum_biUnion]; intro a _ b _ hab
          exact Finset.disjoint_left.mpr fun x hxa hxb ↦
            hab ((Finset.mem_antidiagonal.mp hxa).symm.trans (Finset.mem_antidiagonal.mp hxb))
      _ = ∑ ij ∈ S.filter (fun ij ↦ ij.1 + ij.2 ≤ d), term ij := by
          congr 1; ext ⟨i, j⟩
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
            Finset.mem_filter, S, Finset.mem_product]
          exact ⟨fun ⟨a, ha, hij⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩,
            fun ⟨_, hij⟩ ↦ ⟨i + j, by omega, rfl⟩⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ d)
    term).symm
  rw [show truncChernChar d (ℓ₁ + ℓ₂) - truncChernChar d ℓ₁ * truncChernChar d ℓ₂ =
    -∑ ij ∈ S.filter (fun ij ↦ ¬ij.1 + ij.2 ≤ d), term ij by rw [hadd, hprod, hsplit]; ring]
  refine neg_mem (Submodule.sum_mem _ fun ij hij ↦ ?_)
  have hgt : ij.1 + ij.2 > d := by have := (Finset.mem_filter.mp hij).2; omega
  dsimp only [term]; rw [smul_mul_smul_comm]
  exact mem_iSup_gt_of_gt hgt (Submodule.smul_mem _ _
    (h.mul_mem (h.pow_mem_of_mem_one h₁ ij.1) (h.pow_mem_of_mem_one h₂ ij.2)))

/-- **Integral multiplicativity of the truncated Chern character**: if `ℓ₁, ℓ₂ ∈ C 1` and
`z ∈ C p`, then
`deg (truncChernChar d (ℓ₁ + ℓ₂) * z) = deg (truncChernChar d ℓ₁ * truncChernChar d ℓ₂ * z)`. -/
theorem IsGradedRatChow.deg_truncChernChar_add_mul_eq {d p : ℕ} {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow d C deg) {ℓ₁ ℓ₂ z : A} (h₁ : ℓ₁ ∈ C 1)
    (h₂ : ℓ₂ ∈ C 1) (hz : z ∈ C p) :
    deg (truncChernChar d (ℓ₁ + ℓ₂) * z) =
      deg (truncChernChar d ℓ₁ * truncChernChar d ℓ₂ * z) := by
  have hw := h.truncChernChar_add_sub_mul_mem_iSup_gt h₁ h₂
  rw [← span_iUnion_gt_eq_iSup] at hw
  have hmul : (truncChernChar d (ℓ₁ + ℓ₂) - truncChernChar d ℓ₁ * truncChernChar d ℓ₂) * z ∈
      ⨆ m > d, C m := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hw
    rintro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨k, hk, hyk⟩
    exact mem_iSup_gt_of_gt (by omega : k + p > d) (h.mul_mem hyk hz)
  have hzero := h.deg_eq_zero_of_mem_iSup_gt hmul
  rw [sub_mul, map_sub] at hzero; exact sub_eq_zero.mp hzero

/-- **Degree expansion in dimension $d = 1$** for `deg (truncChernChar 1 ℓ * toddTrunc3 c1 c2)`. -/
theorem IsGradedRatChow.deg_truncChernChar_one_mul_toddTrunc3 {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow 1 C deg) {ℓ c1 c2 : A}
    (hℓ : ℓ ∈ C 1) (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    deg (truncChernChar 1 ℓ * toddTrunc3 c1 c2) = deg ℓ + (1 / 2 : ℚ) * deg c1 := by
  have hexp : truncChernChar 1 ℓ * toddTrunc3 c1 c2 =
      1 + (ℓ + toddPoly1 c1) + (toddPoly2 c1 c2 + ℓ * toddPoly1 c1) +
        (toddPoly3 c1 c2 + ℓ * toddPoly2 c1 c2) + ℓ * toddPoly3 c1 c2 := by
    rw [truncChernChar_one, toddTrunc3_def]; ring
  rw [hexp, map_add, map_add, map_add, map_add,
    h.deg_eq_zero_of_ne (by decide : 0 ≠ 1) h.one_mem,
    h.deg_eq_zero_of_ne (by decide : 2 ≠ 1)
      (add_mem (h.toddPoly2_mem hc1 hc2) (h.mul_mem hℓ (toddPoly1_mem hc1))),
    h.deg_eq_zero_of_ne (by decide : 3 ≠ 1)
      (add_mem (h.toddPoly3_mem hc1 hc2) (h.mul_mem hℓ (h.toddPoly2_mem hc1 hc2))),
    h.deg_eq_zero_of_ne (by decide : 4 ≠ 1) (h.mul_mem hℓ (h.toddPoly3_mem hc1 hc2)),
    toddPoly1_def, map_add, map_smul, smul_eq_mul]; ring

/-- **Degree expansion in dimension $d = 2$** for `deg (truncChernChar 2 ℓ * toddTrunc3 c1 c2)`. -/
theorem IsGradedRatChow.deg_truncChernChar_two_mul_toddTrunc3 {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow 2 C deg) {ℓ c1 c2 : A}
    (hℓ : ℓ ∈ C 1) (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    deg (truncChernChar 2 ℓ * toddTrunc3 c1 c2) =
      (1 / 12 : ℚ) * deg (c1 ^ 2 + c2) + (1 / 2 : ℚ) * deg (ℓ ^ 2 + ℓ * c1) := by
  have hch2 : (2⁻¹ : ℚ) • ℓ ^ 2 ∈ C 2 := Submodule.smul_mem _ _ (h.pow_mem_of_mem_one hℓ 2)
  have htd1 := toddPoly1_mem hc1; have htd2 := h.toddPoly2_mem hc1 hc2
  have htd3 := h.toddPoly3_mem hc1 hc2
  have hexp : truncChernChar 2 ℓ * toddTrunc3 c1 c2 =
      1 + (ℓ + toddPoly1 c1) + (toddPoly2 c1 c2 + ((2⁻¹ : ℚ) • ℓ ^ 2 + ℓ * toddPoly1 c1)) +
        (toddPoly3 c1 c2 + ℓ * toddPoly2 c1 c2 + ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly1 c1) +
        (ℓ * toddPoly3 c1 c2 + ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly2 c1 c2) +
        ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly3 c1 c2 := by rw [truncChernChar_two, toddTrunc3_def]; ring
  rw [hexp, map_add, map_add, map_add, map_add, map_add,
    h.deg_eq_zero_of_ne (by decide : 0 ≠ 2) h.one_mem,
    h.deg_eq_zero_of_ne (by decide : 1 ≠ 2) (add_mem hℓ htd1),
    h.deg_eq_zero_of_ne (by decide : 3 ≠ 2)
      (add_mem (add_mem htd3 (h.mul_mem hℓ htd2)) (h.mul_mem hch2 htd1)),
    h.deg_eq_zero_of_ne (by decide : 4 ≠ 2) (add_mem (h.mul_mem hℓ htd3) (h.mul_mem hch2 htd2)),
    h.deg_eq_zero_of_ne (by decide : 5 ≠ 2) (h.mul_mem hch2 htd3),
    show (2⁻¹ : ℚ) • ℓ ^ 2 + ℓ * toddPoly1 c1 = (1 / 2 : ℚ) • (ℓ ^ 2 + ℓ * c1) by
      rw [toddPoly1_def, mul_smul_comm, one_div, smul_add],
    toddPoly2_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **Degree expansion in dimension $d = 3$** for `deg (truncChernChar 3 ℓ * toddTrunc3 c1 c2)`. -/
theorem IsGradedRatChow.deg_truncChernChar_three_mul_toddTrunc3 {C : ℕ → Submodule ℚ A}
    {deg : A →ₗ[ℚ] ℚ} (h : IsGradedRatChow 3 C deg) {ℓ c1 c2 : A}
    (hℓ : ℓ ∈ C 1) (hc1 : c1 ∈ C 1) (hc2 : c2 ∈ C 2) :
    deg (truncChernChar 3 ℓ * toddTrunc3 c1 c2) =
      (1 / 6 : ℚ) * deg (ℓ ^ 3) + (1 / 4 : ℚ) * deg (ℓ ^ 2 * c1) +
        (1 / 12 : ℚ) * deg (ℓ * (c1 ^ 2 + c2)) + (1 / 24 : ℚ) * deg (c1 * c2) := by
  have hch2 : (2⁻¹ : ℚ) • ℓ ^ 2 ∈ C 2 := Submodule.smul_mem _ _ (h.pow_mem_of_mem_one hℓ 2)
  have hch3 : (6⁻¹ : ℚ) • ℓ ^ 3 ∈ C 3 := Submodule.smul_mem _ _ (h.pow_mem_of_mem_one hℓ 3)
  have htd1 := toddPoly1_mem hc1; have htd2 := h.toddPoly2_mem hc1 hc2
  have htd3 := h.toddPoly3_mem hc1 hc2
  have hexp : truncChernChar 3 ℓ * toddTrunc3 c1 c2 =
      1 + (ℓ + toddPoly1 c1) + (toddPoly2 c1 c2 + (2⁻¹ : ℚ) • ℓ ^ 2 + ℓ * toddPoly1 c1) +
        ((6⁻¹ : ℚ) • ℓ ^ 3 + ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly1 c1 +
          ℓ * toddPoly2 c1 c2 + toddPoly3 c1 c2) +
        (((6⁻¹ : ℚ) • ℓ ^ 3) * toddPoly1 c1 + ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly2 c1 c2 +
          ℓ * toddPoly3 c1 c2) +
        (((6⁻¹ : ℚ) • ℓ ^ 3) * toddPoly2 c1 c2 + ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly3 c1 c2) +
        ((6⁻¹ : ℚ) • ℓ ^ 3) * toddPoly3 c1 c2 := by rw [truncChernChar_three, toddTrunc3_def]; ring
  rw [hexp, map_add, map_add, map_add, map_add, map_add, map_add,
    h.deg_eq_zero_of_ne (by decide : 0 ≠ 3) h.one_mem,
    h.deg_eq_zero_of_ne (by decide : 1 ≠ 3) (add_mem hℓ htd1),
    h.deg_eq_zero_of_ne (by decide : 2 ≠ 3)
      (add_mem (add_mem htd2 hch2) (h.mul_mem hℓ htd1)),
    h.deg_eq_zero_of_ne (by decide : 4 ≠ 3)
      (add_mem (add_mem (h.mul_mem hch3 htd1) (h.mul_mem hch2 htd2)) (h.mul_mem hℓ htd3)),
    h.deg_eq_zero_of_ne (by decide : 5 ≠ 3)
      (add_mem (h.mul_mem hch3 htd2) (h.mul_mem hch2 htd3)),
    h.deg_eq_zero_of_ne (by decide : 6 ≠ 3) (h.mul_mem hch3 htd3),
    show ((2⁻¹ : ℚ) • ℓ ^ 2) * toddPoly1 c1 = (1 / 4 : ℚ) • (ℓ ^ 2 * c1) by
      rw [toddPoly1_def, smul_mul_smul_comm]; norm_num,
    show ℓ * toddPoly2 c1 c2 = (1 / 12 : ℚ) • (ℓ * (c1 ^ 2 + c2)) by
      rw [toddPoly2_def, mul_smul_comm],
    toddPoly3_def, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; norm_num

end SplittingAndExp

section PolyHyperplaneModel
/-- Monomial codimension submodule $C^p = \mathbb{Q} \cdot X^p \subseteq \mathbb{Q}[X]$. -/
noncomputable def polyHyperplaneCodim (p : ℕ) : Submodule ℚ (Polynomial ℚ) :=
  Submodule.span ℚ {(Polynomial.X : Polynomial ℚ) ^ p}

/-- Definitional unfolding of `polyHyperplaneCodim`. -/
theorem polyHyperplaneCodim_def (p : ℕ) :
    polyHyperplaneCodim p = Submodule.span ℚ {(Polynomial.X : Polynomial ℚ) ^ p} := rfl

/-- Characterization of membership in `polyHyperplaneCodim p` as rational multiples of $X^p$. -/
@[grind =] theorem mem_polyHyperplaneCodim_iff {p : ℕ} {f : Polynomial ℚ} :
    f ∈ polyHyperplaneCodim p ↔ ∃ q : ℚ, q • (Polynomial.X : Polynomial ℚ) ^ p = f :=
  Submodule.mem_span_singleton

/-- The monomial $X^p$ belongs to `polyHyperplaneCodim p`. -/
theorem X_pow_mem_polyHyperplaneCodim (p : ℕ) :
    (Polynomial.X : Polynomial ℚ) ^ p ∈ polyHyperplaneCodim p := Submodule.mem_span_singleton_self _

/-- Every rational multiple $q \cdot X$ belongs to `polyHyperplaneCodim 1`. -/
theorem smul_X_mem_polyHyperplaneCodim_one (q : ℚ) :
    q • (Polynomial.X : Polynomial ℚ) ∈ polyHyperplaneCodim 1 :=
  mem_polyHyperplaneCodim_iff.mpr ⟨q, by rw [pow_one]⟩

/-- Top-codimension integral $\int_{\mathbb{P}^d} \sum a_k X^k = a_d$ on `Polynomial ℚ`. -/
noncomputable def polyHyperplaneIntegral (d : ℕ) : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ d

/-- Definitional unfolding of `polyHyperplaneIntegral`. -/
theorem polyHyperplaneIntegral_def (d : ℕ) : polyHyperplaneIntegral d = Polynomial.lcoeff ℚ d := rfl

/-- Evaluation of `polyHyperplaneIntegral d` on a polynomial $f \in \mathbb{Q}[X]$ as its
degree-$d$ coefficient. -/
@[simp, grind =] theorem polyHyperplaneIntegral_apply (d : ℕ) (f : Polynomial ℚ) :
    polyHyperplaneIntegral d f = f.coeff d := rfl

/-- `(polyHyperplaneCodim, polyHyperplaneIntegral d)` is a $d$-dimensional graded rational Chow
structure on `Polynomial ℚ` for every `d : ℕ`. -/
theorem isGradedRatChow_polyHyperplane (d : ℕ) :
    IsGradedRatChow d polyHyperplaneCodim (polyHyperplaneIntegral d) := by
  refine ⟨mem_polyHyperplaneCodim_iff.mpr ⟨1, by simp⟩, fun {p q x y} hx hy ↦ ?_,
    fun {k x} hk hx ↦ ?_⟩
  · rcases mem_polyHyperplaneCodim_iff.mp hx with ⟨a, rfl⟩
    rcases mem_polyHyperplaneCodim_iff.mp hy with ⟨b, rfl⟩
    exact mem_polyHyperplaneCodim_iff.mpr ⟨a * b, by rw [smul_mul_smul_comm, ← pow_add]⟩
  · rcases mem_polyHyperplaneCodim_iff.mp hx with ⟨a, rfl⟩
    rw [polyHyperplaneIntegral_apply, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, smul_zero]

/-- **Negative witness for `IsGradedRatChow`**: when `d₁ ≠ d₂`, `polyHyperplaneIntegral d₂` fails
off-top-codimension vanishing for dimension `d₁`. -/
theorem not_isGradedRatChow_polyHyperplane_of_ne {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    ¬ IsGradedRatChow d₁ polyHyperplaneCodim (polyHyperplaneIntegral d₂) := by
  intro h; have hz := h.deg_eq_zero_of_ne hne.symm (X_pow_mem_polyHyperplaneCodim d₂)
  rw [polyHyperplaneIntegral_apply, Polynomial.coeff_X_pow_self] at hz; exact one_ne_zero hz

/-- Product of any three consecutive integers `(n + 1)(n + 2)(n + 3)` is divisible by `6`. -/
theorem six_dvd_prod_three_int (n : ℤ) : (6 : ℤ) ∣ (n + 1) * (n + 2) * (n + 3) := by
  have hmod : 0 ≤ n % 6 ∧ n % 6 < 6 :=
    ⟨Int.emod_nonneg n (by decide), Int.emod_lt_of_pos n (by decide)⟩
  set q := n / 6; set r := n % 6
  have hn : n = 6 * q + r := (Int.mul_ediv_add_emod n 6).symm
  rw [hn]; rcases hmod with ⟨_, _⟩; interval_cases r
  · exact ⟨(6 * q + 1) * (3 * q + 1) * (2 * q + 1), by ring⟩
  · exact ⟨(3 * q + 1) * (2 * q + 1) * (6 * q + 4), by ring⟩
  · exact ⟨(2 * q + 1) * (3 * q + 2) * (6 * q + 5), by ring⟩
  · exact ⟨(6 * q + 4) * (6 * q + 5) * (q + 1), by ring⟩
  · exact ⟨(6 * q + 5) * (q + 1) * (6 * q + 7), by ring⟩
  · exact ⟨(q + 1) * (6 * q + 7) * (6 * q + 8), by ring⟩

/-- Exact polynomial Hirzebruch–Riemann–Roch integral on `ℙ³` evaluating
`polyHyperplaneIntegral 3 (truncChernChar 3 (n • X) * toddTrunc3 (4 • X) (6 • X ^ 2))` to
`((n + 1) * (n + 2) * (n + 3) / 6 : ℤ)`. -/
theorem polyHyperplaneIntegral_three_truncChernChar_toddTrunc3 (n : ℤ) :
    polyHyperplaneIntegral 3
        (truncChernChar 3 ((n : ℚ) • Polynomial.X) *
          toddTrunc3 ((4 : ℚ) • Polynomial.X) ((6 : ℚ) • Polynomial.X ^ 2)) =
      (((n + 1) * (n + 2) * (n + 3) / 6 : ℤ) : ℚ) := by
  rw [(isGradedRatChow_polyHyperplane 3).deg_truncChernChar_three_mul_toddTrunc3
      (smul_X_mem_polyHyperplaneCodim_one (n : ℚ)) (smul_X_mem_polyHyperplaneCodim_one 4)
      (mem_polyHyperplaneCodim_iff.mpr ⟨6, rfl⟩),
    Int.cast_div (six_dvd_prod_three_int n) (by norm_num : ((6 : ℤ) : ℚ) ≠ 0)]
  push_cast
  have hq (q : ℚ) : (q • (Polynomial.X : Polynomial ℚ) ^ 3).coeff 3 = q := by
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
  have e1 : ((n : ℚ) • (Polynomial.X : Polynomial ℚ)) ^ 3 = (n : ℚ) ^ 3 • Polynomial.X ^ 3 :=
    smul_pow _ _ 3
  have e2 : (((n : ℚ) • (Polynomial.X : Polynomial ℚ)) ^ 2) * ((4 : ℚ) • Polynomial.X) =
      (4 * (n : ℚ) ^ 2) • Polynomial.X ^ 3 := by rw [smul_pow, smul_mul_smul_comm]; ring_nf
  have e3 : ((n : ℚ) • (Polynomial.X : Polynomial ℚ)) *
      (((4 : ℚ) • Polynomial.X) ^ 2 + (6 : ℚ) • Polynomial.X ^ 2) =
      (22 * (n : ℚ)) • Polynomial.X ^ 3 := by
    rw [smul_pow, ← add_smul, smul_mul_smul_comm]; norm_num; ring_nf
  have e4 : ((4 : ℚ) • (Polynomial.X : Polynomial ℚ)) * ((6 : ℚ) • Polynomial.X ^ 2) =
      (24 : ℚ) • Polynomial.X ^ 3 := by rw [smul_mul_smul_comm]; norm_num; ring_nf
  simp only [polyHyperplaneIntegral_apply, e1, e2, e3, e4, hq]; ring

end PolyHyperplaneModel

end AlgebraicGeometry
