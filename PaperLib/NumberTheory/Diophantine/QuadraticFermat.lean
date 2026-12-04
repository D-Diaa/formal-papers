module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

import PaperLib.NumberTheory.Diophantine.CubicDescent
import PaperLib.NumberTheory.Diophantine.QuarticDescentExt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Fermat's Last Theorem for Exponents $6$ and $9$ over Quadratic Fields

Formalization under standard Lean axioms of Aigner's theorem (1957) that Fermat's Last Theorem
holds for exponents $6$ and $9$ over every field extension $K / \mathbb{Q}$ of degree at most $2$,
together with specializations to quadratic subfields $\mathbb{Q}(\theta)$, quadratic subrings
$\mathbb{Z}[\theta]$, abstract quadratic field algebras $\mathbb{Q}[X]/(X^2 - d)$, and non-square
quadratic integer rings $\mathbb{Z}[\sqrt{d}]$.

## Main declarations

- `WeierstrassCurve.fermatCubicCurve`, `WeierstrassCurve.fermatCubicCurve_def`,
  `WeierstrassCurve.fermatCubicCurve_nonsingular`, `WeierstrassCurve.fermatCubicCurve_point_rat`
- `FermatLastTheoremWith.of_isQuadraticExtension_six`,
  `FermatLastTheoremWith.of_isQuadraticExtension_nine`,
  `FermatLastTheoremWith.quadratic_six`, `FermatLastTheoremWith.quadratic_nine`
- `FermatLastTheoremWith.quadraticField_six`, `FermatLastTheoremWith.quadraticField_nine`,
  `FermatLastTheoremWith.quadratic_subring_six`, `FermatLastTheoremWith.quadratic_subring_nine`,
  `FermatLastTheoremWith.quadraticAlgebra_six`, `FermatLastTheoremWith.quadraticAlgebra_nine`
- `Zsqrtd.fermatLastTheoremWith_six`, `Zsqrtd.fermatLastTheoremWith_nine`
-/

public section

/-! ### 1. Fermat's Last Theorem for exponent 3 over `ℚ` -/

section RatCubicAux

private lemma clear_den_rat (q : ℚ) (m : ℕ) :
    ((q.num * (m : ℤ) : ℤ) : ℚ) = ((q.den * m : ℕ) : ℚ) * q := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  calc
    ((q.num * (m : ℤ) : ℤ) : ℚ) = (q.num : ℚ) * (m : ℚ) := by push_cast; rfl
    _ = ((q.den : ℚ) * (m : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by field_simp
    _ = ((q.den * m : ℕ) : ℚ) * q := by rw [q.num_div_den]; push_cast; rfl

private lemma fermatLastTheoremWith_rat_three : FermatLastTheoremWith ℚ 3 := by
  intro a b c ha hb hc habc
  have hfltZ : FermatLastTheoremWith ℤ 3 := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
  let D : ℕ := a.den * b.den * c.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let A : ℤ := a.num * ((b.den * c.den : ℕ) : ℤ)
  let B : ℤ := b.num * ((a.den * c.den : ℕ) : ℤ)
  let C : ℤ := c.num * ((a.den * b.den : ℕ) : ℤ)
  have hA_eq : (A : ℚ) = (D : ℚ) * a := by
    rw [clear_den_rat a (b.den * c.den)]
    have : a.den * (b.den * c.den) = D := by dsimp [D]; ring
    rw [this]
  have hB_eq : (B : ℚ) = (D : ℚ) * b := by
    rw [clear_den_rat b (a.den * c.den)]
    have : b.den * (a.den * c.den) = D := by dsimp [D]; ring
    rw [this]
  have hC_eq : (C : ℚ) = (D : ℚ) * c := by
    rw [clear_den_rat c (a.den * b.den)]
    have : c.den * (a.den * b.den) = D := by dsimp [D]; ring
    rw [this]
  have hA_ne : A ≠ 0 := fun h0 ↦ mul_ne_zero hDq ha (by rw [← hA_eq, h0, Int.cast_zero])
  have hB_ne : B ≠ 0 := fun h0 ↦ mul_ne_zero hDq hb (by rw [← hB_eq, h0, Int.cast_zero])
  have hC_ne : C ≠ 0 := fun h0 ↦ mul_ne_zero hDq hc (by rw [← hC_eq, h0, Int.cast_zero])
  refine hfltZ A B C hA_ne hB_ne hC_ne ?_
  exact_mod_cast (by
    calc
      (A : ℚ) ^ 3 + (B : ℚ) ^ 3 = ((D : ℚ) * a) ^ 3 + ((D : ℚ) * b) ^ 3 := by rw [hA_eq, hB_eq]
      _ = (D : ℚ) ^ 3 * (a ^ 3 + b ^ 3) := by ring
      _ = (D : ℚ) ^ 3 * c ^ 3 := by rw [habc]
      _ = ((D : ℚ) * c) ^ 3 := by ring
      _ = (C : ℚ) ^ 3 := by rw [hC_eq] : (A : ℚ) ^ 3 + (B : ℚ) ^ 3 = (C : ℚ) ^ 3)

private lemma rat_cube_add_cube_eq_three_mul_cube_imp {a b c : ℚ} (h : a ^ 3 + b ^ 3 = 3 * c ^ 3) :
    c = 0 := by
  by_contra hc
  let D : ℕ := a.den * b.den * c.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let A : ℤ := a.num * ((b.den * c.den : ℕ) : ℤ)
  let B : ℤ := b.num * ((a.den * c.den : ℕ) : ℤ)
  let C : ℤ := c.num * ((a.den * b.den : ℕ) : ℤ)
  have hA_eq : (A : ℚ) = (D : ℚ) * a := by
    rw [clear_den_rat a (b.den * c.den)]
    have : a.den * (b.den * c.den) = D := by dsimp [D]; ring
    rw [this]
  have hB_eq : (B : ℚ) = (D : ℚ) * b := by
    rw [clear_den_rat b (a.den * c.den)]
    have : b.den * (a.den * c.den) = D := by dsimp [D]; ring
    rw [this]
  have hC_eq : (C : ℚ) = (D : ℚ) * c := by
    rw [clear_den_rat c (a.den * b.den)]
    have : c.den * (a.den * b.den) = D := by dsimp [D]; ring
    rw [this]
  have hC_ne : C ≠ 0 := fun h0 ↦ mul_ne_zero hDq hc (by rw [← hC_eq, h0, Int.cast_zero])
  have heqZ : A ^ 3 + B ^ 3 = 3 * C ^ 3 := by
    exact_mod_cast (by
      calc
        (A : ℚ) ^ 3 + (B : ℚ) ^ 3 = (D : ℚ) ^ 3 * (a ^ 3 + b ^ 3) := by rw [hA_eq, hB_eq]; ring
        _ = (D : ℚ) ^ 3 * (3 * c ^ 3) := by rw [h]
        _ = 3 * (C : ℚ) ^ 3 := by rw [hC_eq]; ring :
      (A : ℚ) ^ 3 + (B : ℚ) ^ 3 = 3 * (C : ℚ) ^ 3)
  exact hC_ne (Int.cube_add_cube_eq_three_mul_cube_imp heqZ).1

end RatCubicAux

/-! ### 2. The Fermat cubic Weierstrass curve $Y^2 = X^3 - 432$ -/

namespace WeierstrassCurve

/-- The short Weierstrass curve $Y^2 = X^3 - 432$ birationally equivalent to the Fermat cubic
$u^3 + v^3 = 1$. -/
@[expose] def fermatCubicCurve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, 0, -432⟩

/-- Definitional unfolding of `WeierstrassCurve.fermatCubicCurve`. -/
theorem fermatCubicCurve_def (R : Type*) [CommRing R] :
    fermatCubicCurve R = ⟨0, 0, 0, 0, -432⟩ :=
  rfl

/-- Over any field of characteristic zero, an affine point $(x, y)$ on `fermatCubicCurve K` is
nonsingular if and only if $y^2 = x^3 - 432$. -/
@[simp]
theorem fermatCubicCurve_nonsingular {K : Type*} [Field K] [CharZero K] {x y : K} :
    (fermatCubicCurve K).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 432 := by
  have hΔ : (fermatCubicCurve K).toAffine.Δ ≠ 0 := by
    have hval : (fermatCubicCurve K).toAffine.Δ = (-80621568 : K) := by
      simp [fermatCubicCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hval]
    norm_num
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
    WeierstrassCurve.Affine.equation_iff]
  simp [fermatCubicCurve, sub_eq_add_neg]

/-- The rational points of $Y^2 = X^3 - 432$ are precisely $0$, $(12, 36)$, and $(12, -36)$. -/
theorem fermatCubicCurve_point_rat (P : (fermatCubicCurve ℚ).toAffine.Point) :
    P = 0 ∨
      P = WeierstrassCurve.Affine.Point.some 12 36
        ((fermatCubicCurve_nonsingular (K := ℚ)).mpr (by norm_num)) ∨
      P = WeierstrassCurve.Affine.Point.some 12 (-36)
        ((fermatCubicCurve_nonsingular (K := ℚ)).mpr (by norm_num)) := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y hns =>
    have heq : y ^ 2 = x ^ 3 - 432 := (fermatCubicCurve_nonsingular (K := ℚ)).mp hns
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : 0 ≤ y ^ 2 := sq_nonneg y
      linarith
    let u : ℚ := (36 + y) / (6 * x)
    let v : ℚ := (36 - y) / (6 * x)
    have huv : u ^ 3 + v ^ 3 = 1 := by
      dsimp [u, v]
      field_simp
      linear_combination 216 * heq
    have huv_zero : u = 0 ∨ v = 0 := by
      by_contra h
      push Not at h
      exact fermatLastTheoremWith_rat_three u v 1 h.1 h.2 one_ne_zero (by simpa using huv)
    rcases huv_zero with hu0 | hv0
    · right; right
      have hy : y = -36 := by
        dsimp [u] at hu0
        have hnum : 36 + y = 0 :=
          (div_eq_zero_iff.mp hu0).resolve_right (mul_ne_zero (by norm_num) hx0)
        linarith
      have hx : x = 12 := by
        have hfac : (x - 12) * ((x + 6) ^ 2 + 108) = 0 := by
          linear_combination -(heq) + (by rw [hy]; ring : y ^ 2 - 1296 = 0)
        have hpos : 0 < (x + 6) ^ 2 + 108 := by nlinarith [sq_nonneg (x + 6)]
        have : x - 12 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
        linarith
      subst hx hy
      rfl
    · right; left
      have hy : y = 36 := by
        dsimp [v] at hv0
        have hnum : 36 - y = 0 :=
          (div_eq_zero_iff.mp hv0).resolve_right (mul_ne_zero (by norm_num) hx0)
        linarith
      have hx : x = 12 := by
        have hfac : (x - 12) * ((x + 6) ^ 2 + 108) = 0 := by
          linear_combination -(heq) + (by rw [hy]; ring : y ^ 2 - 1296 = 0)
        have hpos : 0 < (x + 6) ^ 2 + 108 := by nlinarith [sq_nonneg (x + 6)]
        have : x - 12 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
        linarith
      subst hx hy
      rfl

end WeierstrassCurve

/-! ### 3. Reduction of quadratic solutions to $s^3 - 3 N^k s = 1$ over $\mathbb{Q}$ -/

section AignerReduction

private lemma fermatCubic_baseChange_nonsingular {K : Type*} [Field K] [Algebra ℚ K] {x y : K} :
    ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Nonsingular x y ↔
      y ^ 2 = x ^ 3 - 432 := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hΔ : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Δ ≠ 0 := by
    have hval :
        ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Δ = (-80621568 : K) := by
      simp [WeierstrassCurve.fermatCubicCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hval]
    norm_num
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
    WeierstrassCurve.Affine.equation_iff]
  simp [WeierstrassCurve.fermatCubicCurve, sub_eq_add_neg]

private lemma fermatCubic_baseChange_negY {K : Type*} [Field K] [Algebra ℚ K] (x y : K) :
    ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.fermatCubicCurve]

private lemma fixed_point_on_fermatCubic {K : Type*} [Field K] [Algebra ℚ K] [DecidableEq K]
    [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    {Q : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Point}
    (hfix : WeierstrassCurve.Affine.Point.map σ.toAlgHom Q = Q) :
    Q = 0 ∨
      Q = WeierstrassCurve.Affine.Point.some 12 36
        (fermatCubic_baseChange_nonsingular.mpr (by norm_num)) ∨
      Q = WeierstrassCurve.Affine.Point.some 12 (-36)
        (fermatCubic_baseChange_nonsingular.mpr (by norm_num)) := by
  cases Q with
  | zero => exact Or.inl rfl
  | some x y hns =>
    rw [WeierstrassCurve.Affine.Point.map_some] at hfix
    have hxy_fix := WeierstrassCurve.Affine.Point.some.inj hfix
    have hx_fix : σ x = x := hxy_fix.1
    have hy_fix : σ y = y := hxy_fix.2
    obtain ⟨x₀, hx₀⟩ :=
      (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self ℚ K hσ).mpr hx_fix
    obtain ⟨y₀, hy₀⟩ :=
      (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self ℚ K hσ).mpr hy_fix
    have heqK : y ^ 2 = x ^ 3 - 432 := fermatCubic_baseChange_nonsingular.mp hns
    have heqQ : y₀ ^ 2 = x₀ ^ 3 - 432 := by
      apply (algebraMap ℚ K).injective
      simpa [hx₀, hy₀, map_pow, map_sub, map_ofNat] using heqK
    let P₀ : (WeierstrassCurve.fermatCubicCurve ℚ).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some x₀ y₀
        ((WeierstrassCurve.fermatCubicCurve_nonsingular (K := ℚ)).mpr heqQ)
    rcases WeierstrassCurve.fermatCubicCurve_point_rat P₀ with h0 | hpos | hneg
    · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · right; left
      have hxy := WeierstrassCurve.Affine.Point.some.inj hpos
      have hx : x = 12 := by rw [← hx₀, hxy.1, map_ofNat]
      have hy : y = 36 := by rw [← hy₀, hxy.2, map_ofNat]
      subst hx hy
      rfl
    · right; right
      have hxy := WeierstrassCurve.Affine.Point.some.inj hneg
      have hx : x = 12 := by rw [← hx₀, hxy.1, map_ofNat]
      have hy : y = -36 := by rw [← hy₀, hxy.2, map_neg, map_ofNat]
      subst hx hy
      rfl

private lemma exists_conjugate_fermat_cubic_of_pos_torsion {K : Type*} [Field K] [Algebra ℚ K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ^ 3 + v ^ 3 = 1)
    {hns : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Nonsingular
      (12 / (u + v)) (36 * (u - v) / (u + v))}
    (hadd :
      WeierstrassCurve.Affine.Point.some (12 / (u + v)) (36 * (u - v) / (u + v)) hns +
        WeierstrassCurve.Affine.Point.map σ.toAlgHom
          (WeierstrassCurve.Affine.Point.some (12 / (u + v)) (36 * (u - v) / (u + v)) hns) =
        WeierstrassCurve.Affine.Point.some 12 36
          (fermatCubic_baseChange_nonsingular.mpr (by norm_num))) :
    σ (-v / u) = 1 / u := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have huv0 : u + v ≠ 0 := fun h0 ↦ by
    have : v = -u := eq_neg_of_add_eq_zero_right h0
    rw [this] at huv; ring_nf at huv; norm_num at huv
  let X : K := 12 / (u + v)
  let Y : K := 36 * (u - v) / (u + v)
  have hXY : Y ^ 2 = X ^ 3 - 432 := fermatCubic_baseChange_nonsingular.mp hns
  let P : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Point :=
    WeierstrassCurve.Affine.Point.some X Y hns
  have hP_add : P + WeierstrassCurve.Affine.Point.map σ.toAlgHom P =
      WeierstrassCurve.Affine.Point.some 12 36
        (fermatCubic_baseChange_nonsingular.mpr (by norm_num)) := hadd
  have hX0 : X ≠ 0 := div_ne_zero (by norm_num) huv0
  have hσX0 : σ X ≠ 0 := by simpa using (map_ne_zero_iff σ σ.injective).mpr hX0
  have hu_eq : u = (36 + Y) / (6 * X) := by dsimp [X, Y]; field_simp; ring
  have hv_eq : v = (36 - Y) / (6 * X) := by dsimp [X, Y]; field_simp; ring
  have hX_ne_12 : X ≠ 12 := by
    intro h12
    have hYsq : Y ^ 2 = 36 ^ 2 := by rw [hXY, h12]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with h36 | hm36
    · exact hv (by rw [hv_eq, h36]; ring)
    · exact hu (by rw [hu_eq, hm36]; ring)
  have hX_ne_σX : X ≠ σ X := by
    intro hXeq
    have hσXY : (σ Y) ^ 2 = (σ X) ^ 3 - 432 := by
      have := congrArg σ hXY
      simpa [map_ofNat] using this
    have hYsq : (σ Y) ^ 2 = Y ^ 2 := by rw [hσXY, ← hXeq, hXY]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYsq with hYeq | hYneg
    · have hfixP : WeierstrassCurve.Affine.Point.map σ.toAlgHom P = P := by
        dsimp [P]
        rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hXeq.symm, hYeq⟩
      rcases fixed_point_on_fermatCubic hσ hfixP with h0 | hpos | hneg
      · exact WeierstrassCurve.Affine.Point.some_ne_zero _ h0
      · exact hX_ne_12 (WeierstrassCurve.Affine.Point.some.inj hpos).1
      · exact hX_ne_12 (WeierstrassCurve.Affine.Point.some.inj hneg).1
    · have h0 : P + WeierstrassCurve.Affine.Point.map σ.toAlgHom P = 0 := by
        dsimp [P]
        rw [WeierstrassCurve.Affine.Point.map_some]
        refine WeierstrassCurve.Affine.Point.add_of_Y_eq hXeq ?_
        rw [fermatCubic_baseChange_negY]
        change Y = -(σ Y)
        rw [hYneg, neg_neg]
      rw [h0] at hP_add
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP_add.symm
  rw [show P = WeierstrassCurve.Affine.Point.some X Y hns from rfl,
    WeierstrassCurve.Affine.Point.map_some] at hP_add
  have hsum := WeierstrassCurve.Affine.Point.add_of_X_ne hX_ne_σX
    (h₁ := hns)
    (h₂ := ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange_nonsingular
      σ.toAlgHom.injective X Y).mpr hns)
  rw [hsum] at hP_add
  have hcoords := WeierstrassCurve.Affine.Point.some.inj hP_add
  let ℓ : K := (Y - σ Y) / (X - σ X)
  have hslope : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).slope
      X (σ X) Y (σ Y) = ℓ :=
    WeierstrassCurve.Affine.slope_of_X_ne hX_ne_σX
  have hXsum : X + σ X = ℓ ^ 2 - 12 := by
    have hx := hcoords.1
    change ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).addX X (σ X)
      (((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).slope X (σ X) Y (σ Y)) =
      12 at hx
    rw [hslope] at hx
    simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.fermatCubicCurve] at hx
    linear_combination -hx
  have hYlin : Y = ℓ * (X - 12) - 36 := by
    have hy := hcoords.2
    change ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).addY X (σ X) Y
      (((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).slope X (σ X) Y (σ Y)) =
      36 at hy
    rw [hslope] at hy
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.fermatCubicCurve] at hy
    linear_combination -hy + ℓ * hXsum
  have hσ_invol : ∀ t : K, σ (σ t) = t := fun t ↦
    AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ) t
  have hσℓ : σ ℓ = ℓ := by
    dsimp [ℓ]
    rw [map_div₀, map_sub, map_sub, hσ_invol Y, hσ_invol X]
    have hne : X - σ X ≠ 0 := sub_ne_zero.mpr hX_ne_σX
    have hne' : σ X - X ≠ 0 := sub_ne_zero.mpr hX_ne_σX.symm
    field_simp
    ring
  have hσYlin : σ Y = ℓ * (σ X - 12) - 36 := by
    have := congrArg σ hYlin
    simpa [hσℓ, map_ofNat] using this
  have hXprod : X * σ X = 12 * (ℓ ^ 2 + 6 * ℓ + 12) := by
    have hpoly : (X - 12) * (X ^ 2 - (ℓ ^ 2 - 12) * X + 12 * (ℓ ^ 2 + 6 * ℓ + 12)) = 0 := by
      have hsub : X ^ 3 - 432 - (ℓ * (X - 12) - 36) ^ 2 = 0 := by
        rw [← hYlin, hXY]; ring
      linear_combination hsub
    have hquad : X ^ 2 - (ℓ ^ 2 - 12) * X + 12 * (ℓ ^ 2 + 6 * ℓ + 12) = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hX_ne_12)
    linear_combination -hquad + X * hXsum
  have hσu_ne : σ u ≠ 0 := by simpa using (map_ne_zero_iff σ σ.injective).mpr hu
  have hrel : u * σ v + σ u = 0 := by
    have hu' : u = ℓ * (X - 12) / (6 * X) := by
      rw [hu_eq, hYlin]; field_simp; ring
    have hσu' : σ u = ℓ * (σ X - 12) / (6 * σ X) := by
      have := congrArg σ hu'; simpa [hσℓ, map_ofNat] using this
    have hv' : v = (72 - ℓ * (X - 12)) / (6 * X) := by
      rw [hv_eq, hYlin]; field_simp; ring
    have hσv' : σ v = (72 - ℓ * (σ X - 12)) / (6 * σ X) := by
      have := congrArg σ hv'; simpa [hσℓ, map_ofNat] using this
    rw [hσu', hσv', hu']
    field_simp
    linear_combination ℓ * (6 - ℓ) * hXprod + 12 * ℓ ^ 2 * hXsum
  rw [map_div₀, map_neg]
  field_simp
  linear_combination -hrel

private lemma exists_conjugate_triple_of_flt_mul_three {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) {k : ℕ}
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (heq : a ^ (3 * k) + b ^ (3 * k) = c ^ (3 * k)) :
    ∃ (u v w : K), u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u ^ 3 + v ^ 3 = 1 ∧ σ u = v ∧ v = w ^ k := by
  classical
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let u : K := (a / c) ^ k
  let v : K := (b / c) ^ k
  have hu : u ≠ 0 := pow_ne_zero k (div_ne_zero ha hc)
  have hv : v ≠ 0 := pow_ne_zero k (div_ne_zero hb hc)
  have huv : u ^ 3 + v ^ 3 = 1 := by
    dsimp [u, v]
    rw [← pow_mul, ← pow_mul, mul_comm k 3, div_pow, div_pow, ← add_div, heq,
      div_self (pow_ne_zero _ hc)]
  have huv0 : u + v ≠ 0 := fun h0 ↦ by
    have : v = -u := eq_neg_of_add_eq_zero_right h0
    rw [this] at huv; ring_nf at huv; norm_num at huv
  let X : K := 12 / (u + v)
  let Y : K := 36 * (u - v) / (u + v)
  have hXY : Y ^ 2 = X ^ 3 - 432 := by
    dsimp [X, Y]; field_simp; linear_combination 1728 * huv
  have hns : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Nonsingular X Y :=
    fermatCubic_baseChange_nonsingular.mpr hXY
  let P : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Point :=
    WeierstrassCurve.Affine.Point.some X Y hns
  have hmap_invol : WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) = P := by
    dsimp [P]
    rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hσ_invol : ∀ t : K, σ (σ t) = t := fun t ↦
      AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ) t
    exact ⟨hσ_invol X, hσ_invol Y⟩
  have hfix : WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (P + WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
      P + WeierstrassCurve.Affine.Point.map σ.toAlgHom P := by
    rw [map_add, hmap_invol, add_comm]
  rcases fixed_point_on_fermatCubic hσ hfix with h0 | hpos | hneg
  · have hmap_neg : WeierstrassCurve.Affine.Point.map σ.toAlgHom P = -P :=
      eq_neg_of_add_eq_zero_right h0
    dsimp [P] at hmap_neg
    rw [WeierstrassCurve.Affine.Point.map_some] at hmap_neg
    have hcoords := WeierstrassCurve.Affine.Point.some.inj hmap_neg
    have hσX : σ X = X := hcoords.1
    have hσY : σ Y = -Y := by
      have hy := hcoords.2
      simpa [WeierstrassCurve.fermatCubicCurve] using hy
    have hX0 : X ≠ 0 := div_ne_zero (by norm_num) huv0
    have hσu : σ u = v := by
      have hu_eq : u = (36 + Y) / (6 * X) := by dsimp [X, Y]; field_simp; ring
      have hv_eq : v = (36 - Y) / (6 * X) := by dsimp [X, Y]; field_simp; ring
      rw [hu_eq, hv_eq, map_div₀, map_add, map_mul, map_ofNat, map_ofNat, hσX, hσY]
      ring
    exact ⟨u, v, b / c, hu, hv, div_ne_zero hb hc, huv, hσu, rfl⟩
  · have hσeq : σ (-v / u) = 1 / u :=
      exists_conjugate_fermat_cubic_of_pos_torsion hσ hu hv huv hpos
    refine ⟨-v / u, 1 / u, c / a, div_ne_zero (neg_ne_zero.mpr hv) hu, div_ne_zero one_ne_zero hu,
      div_ne_zero hc ha, ?_, hσeq, ?_⟩
    · field_simp; linear_combination -huv
    · dsimp [u]; rw [one_div, ← inv_pow, inv_div]
  · have hns' : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Nonsingular
        (12 / (v + u)) (36 * (v - u) / (v + u)) :=
      fermatCubic_baseChange_nonsingular.mpr (by
        have hvu0 : v + u ≠ 0 := by rw [add_comm]; exact huv0
        field_simp; linear_combination 1728 * huv)
    let P' : ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).Point :=
      WeierstrassCurve.Affine.Point.some (12 / (v + u)) (36 * (v - u) / (v + u)) hns'
    have hP'eq : P' = -P := by
      dsimp [P', P]
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨by dsimp [X]; rw [add_comm], ?_⟩
      have hvu0 : v + u ≠ 0 := by rw [add_comm]; exact huv0
      have hnegY : -Y - ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).a₁ * X -
          ((WeierstrassCurve.fermatCubicCurve ℚ).toAffine.baseChange K).a₃ = -Y := by
        simp [WeierstrassCurve.fermatCubicCurve]
      rw [hnegY]
      dsimp [Y]
      field_simp
      ring
    have hswap_pos : P' + WeierstrassCurve.Affine.Point.map σ.toAlgHom P' =
        WeierstrassCurve.Affine.Point.some 12 36
          (fermatCubic_baseChange_nonsingular.mpr (by norm_num)) := by
      rw [hP'eq, map_neg, ← neg_add, hneg, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [fermatCubic_baseChange_negY, neg_neg]
      exact ⟨rfl, rfl⟩
    have hσeq : σ (-u / v) = 1 / v :=
      exists_conjugate_fermat_cubic_of_pos_torsion hσ hv hu (by rw [add_comm]; exact huv) hswap_pos
    refine ⟨-u / v, 1 / v, c / b, div_ne_zero (neg_ne_zero.mpr hu) hv, div_ne_zero one_ne_zero hv,
      div_ne_zero hc hb, ?_, hσeq, ?_⟩
    · field_simp; linear_combination -huv
    · dsimp [v]; rw [one_div, ← inv_pow, inv_div]

private lemma exists_rat_trace_norm_eq {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] {k : ℕ} {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (heq : a ^ (3 * k) + b ^ (3 * k) = c ^ (3 * k)) :
    ∃ s N : ℚ, s ≠ 0 ∧ N ≠ 0 ∧ s ^ 3 - 3 * N ^ k * s = 1 := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
  obtain ⟨u, v, w, hu, hv, hw, huv, hσu, hv_pow⟩ :=
    exists_conjugate_triple_of_flt_mul_three hσ ha hb hc heq
  have hσv : σ v = u := by
    rw [← hσu]
    exact AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ) u
  have hsum_fix : σ (u + v) = u + v := by rw [map_add, hσu, hσv, add_comm]
  obtain ⟨s, hs⟩ :=
    (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self ℚ K hσ).mpr hsum_fix
  let N : ℚ := Algebra.norm ℚ w
  have hN_eq : algebraMap ℚ K N = w * σ w :=
    Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ w
  have hN0 : N ≠ 0 := by
    intro h0
    have hmul0 : w * σ w = 0 := by rw [← hN_eq, h0, map_zero]
    rcases mul_eq_zero.mp hmul0 with hw0 | hσw0
    · exact hw hw0
    · exact hw (σ.injective (by simpa using hσw0))
  have huv_prod : u * v = algebraMap ℚ K (N ^ k) := by
    rw [map_pow, hN_eq, mul_pow, ← hv_pow, ← map_pow, ← hv_pow, hσv, mul_comm]
  have hs_eq : s ^ 3 - 3 * N ^ k * s = 1 := by
    apply (algebraMap ℚ K).injective
    calc
      algebraMap ℚ K (s ^ 3 - 3 * N ^ k * s) =
          (u + v) ^ 3 - 3 * (u * v) * (u + v) := by
        rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, hs, ← huv_prod]
      _ = u ^ 3 + v ^ 3 := by ring
      _ = 1 := huv
      _ = algebraMap ℚ K 1 := (map_one _).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs_eq
  exact ⟨s, N, hs0, hN0, hs_eq⟩

private lemma not_rat_cube_sub_three_cube_mul {s N : ℚ} (hs : s ≠ 0) (hN : N ≠ 0) :
    s ^ 3 - 3 * N ^ 3 * s ≠ 1 := by
  intro heq
  let a : ℤ := s.num
  let b : ℕ := s.den
  let c : ℤ := N.num
  let d : ℕ := N.den
  have hb_pos : 0 < b := s.den_pos
  have hd_pos : 0 < d := N.den_pos
  have ha0 : a ≠ 0 := Rat.num_ne_zero.mpr hs
  have hc0 : c ≠ 0 := Rat.num_ne_zero.mpr hN
  have hsb : (a : ℚ) / (b : ℚ) = s := s.num_div_den
  have hNd : (c : ℚ) / (d : ℚ) = N := N.num_div_den
  have heqZ : (a ^ 3 - (b : ℤ) ^ 3) * (d : ℤ) ^ 3 = 3 * c ^ 3 * (a * (b : ℤ) ^ 2) := by
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    exact_mod_cast (by
      have h1 : ((a : ℚ) / b) ^ 3 - 3 * ((c : ℚ) / d) ^ 3 * ((a : ℚ) / b) = 1 := by
        rwa [hsb, hNd]
      field_simp at h1
      linear_combination h1 :
      ((a : ℚ) ^ 3 - (b : ℚ) ^ 3) * (d : ℚ) ^ 3 = 3 * (c : ℚ) ^ 3 * ((a : ℚ) * (b : ℚ) ^ 2))
  have hab_cop : IsCoprime a (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr s.reduced
  have hcd_cop : IsCoprime c (d : ℤ) := Int.isCoprime_iff_nat_coprime.mpr N.reduced
  have hcop_a : IsCoprime a (a ^ 3 - (b : ℤ) ^ 3) := by
    obtain ⟨u, v, huv⟩ := hab_cop.pow_right (n := 3)
    exact ⟨u + v * a ^ 2, -v, by linear_combination huv⟩
  have hcop_b2 : IsCoprime ((b : ℤ) ^ 2) (a ^ 3 - (b : ℤ) ^ 3) := by
    obtain ⟨u, v, huv⟩ := (hab_cop.symm.pow_left (m := 2)).pow_right (n := 3)
    exact ⟨u + v * b, v, by linear_combination huv⟩
  have hcop_ab2 : IsCoprime (a * (b : ℤ) ^ 2) (a ^ 3 - (b : ℤ) ^ 3) := hcop_a.mul_left hcop_b2
  have hdvd1_Z : a * (b : ℤ) ^ 2 ∣ (d : ℤ) ^ 3 :=
    hcop_ab2.dvd_of_dvd_mul_left ⟨3 * c ^ 3, by linear_combination heqZ⟩
  have hdvd2_Z : (d : ℤ) ^ 3 ∣ 3 * (a * (b : ℤ) ^ 2) :=
    ((hcd_cop.symm.pow_left (m := 3)).pow_right (n := 3)).dvd_of_dvd_mul_left
      ⟨a ^ 3 - (b : ℤ) ^ 3, by linear_combination -heqZ⟩
  let M : ℕ := a.natAbs * b ^ 2
  have hM_pos : 0 < M := Nat.mul_pos (Int.natAbs_pos.mpr ha0) (pow_pos hb_pos 2)
  have hdvd1 : M ∣ d ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd1_Z
    simpa [M, Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd2 : d ^ 3 ∣ 3 * M := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd2_Z
    simpa [M, Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨q, hq⟩ := hdvd1
  have hq_dvd3 : q ∣ 3 := by
    rw [hq, mul_comm 3 M] at hdvd2
    exact (Nat.mul_dvd_mul_iff_left hM_pos).mp hdvd2
  have hq_cases : q = 1 ∨ q = 3 := by
    rcases eq_or_ne q 1 with rfl | hq1
    · exact Or.inl rfl
    · exact Or.inr ((Nat.Prime.dvd_iff_eq (by decide) hq1).mp hq_dvd3).symm
  let ε : ℚ := if 0 ≤ a then 1 else -1
  have hε3 : ε ^ 3 = ε := by dsimp [ε]; split_ifs <;> norm_num
  have hε0 : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  have ha_abs : (a : ℚ) = ε * (a.natAbs : ℚ) := by
    dsimp [ε]
    split_ifs with hge
    · have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hge
      have h2 : (a.natAbs : ℚ) = (a : ℚ) := by rw [← Int.cast_natCast, h1]
      linarith
    · have h1 : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hge)
      have h2 : (a.natAbs : ℚ) = -(a : ℚ) := by rw [← Int.cast_natCast, h1, Int.cast_neg]
      linarith
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rcases hq_cases with rfl | rfl
  · rw [mul_one] at hq
    let r : ℚ := ε * (d : ℚ) / (b : ℚ)
    have hr0 : r ≠ 0 := div_ne_zero (mul_ne_zero hε0 hdQ) hbQ
    have hs_r3 : s = r ^ 3 := by
      have hd3Q : (d : ℚ) ^ 3 = (a.natAbs : ℚ) * (b : ℚ) ^ 2 := by exact_mod_cast hq
      rw [← hsb, ha_abs]
      dsimp [r]
      rw [div_pow, mul_pow, hε3, hd3Q]
      field_simp
    have hcube3 : (r ^ 3) ^ 3 + (-1 : ℚ) ^ 3 = 3 * (N * r) ^ 3 := by
      calc
        (r ^ 3) ^ 3 + (-1 : ℚ) ^ 3 = s ^ 3 - 1 := by rw [← hs_r3]; ring
        _ = 3 * N ^ 3 * s := by linear_combination heq
        _ = 3 * (N * r) ^ 3 := by rw [hs_r3]; ring
    exact mul_ne_zero hN hr0 (rat_cube_add_cube_eq_three_mul_cube_imp hcube3)
  · let r : ℚ := ε * (d : ℚ) / (3 * (b : ℚ))
    have hr0 : r ≠ 0 := div_ne_zero (mul_ne_zero hε0 hdQ) (mul_ne_zero (by norm_num) hbQ)
    have hs_9r3 : s = 9 * r ^ 3 := by
      have hd3Q : (d : ℚ) ^ 3 = (a.natAbs : ℚ) * (b : ℚ) ^ 2 * 3 := by exact_mod_cast hq
      rw [← hsb, ha_abs]
      dsimp [r]
      rw [div_pow, mul_pow, hε3, hd3Q]
      field_simp
      ring
    have hflt3 : (3 * N * r) ^ 3 + (1 : ℚ) ^ 3 = (9 * r ^ 3) ^ 3 := by
      calc
        (3 * N * r) ^ 3 + (1 : ℚ) ^ 3 = 3 * N ^ 3 * (9 * r ^ 3) + 1 := by ring
        _ = 3 * N ^ 3 * s + 1 := by rw [← hs_9r3]
        _ = s ^ 3 := by linear_combination -heq
        _ = (9 * r ^ 3) ^ 3 := by rw [hs_9r3]
    exact fermatLastTheoremWith_rat_three (3 * N * r) 1 (9 * r ^ 3)
      (mul_ne_zero (mul_ne_zero (by norm_num) hN) hr0) one_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr0)) hflt3

end AignerReduction

/-! ### 4. Aigner's theorem for exponents $6$ and $9$ over quadratic fields and rings -/

namespace FermatLastTheoremWith

/-- **Aigner's theorem (exponent $6$)**: Fermat's Last Theorem for exponent $6$ holds over every
quadratic field extension $K / \mathbb{Q}$. -/
theorem of_isQuadraticExtension_six (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] : FermatLastTheoremWith K 6 := by
  intro a b c ha hb hc habc
  obtain ⟨s, N, hs0, hN0, hrel⟩ := exists_rat_trace_norm_eq (k := 2) ha hb hc habc
  have hweier : (9 * N / s) ^ 2 = (-3 / s) ^ 3 + 27 := by
    field_simp
    linear_combination -27 * hrel
  have hy0 : 9 * N / s = 0 := (Rat.weierstrass_add_twentySeven_y_eq_zero hweier).1
  exact div_ne_zero (mul_ne_zero (by norm_num) hN0) hs0 hy0

/-- **Aigner's theorem (exponent $9$)**: Fermat's Last Theorem for exponent $9$ holds over every
quadratic field extension $K / \mathbb{Q}$. -/
theorem of_isQuadraticExtension_nine (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] : FermatLastTheoremWith K 9 := by
  intro a b c ha hb hc habc
  obtain ⟨s, N, hs0, hN0, hrel⟩ := exists_rat_trace_norm_eq (k := 3) ha hb hc habc
  exact not_rat_cube_sub_three_cube_mul hs0 hN0 hrel

private lemma of_finrank_eq_one_three {K : Type*} [Field K] [Algebra ℚ K]
    (h1 : Module.finrank ℚ K = 1) : FermatLastTheoremWith K 3 := by
  have hfin : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have hbij : Function.Bijective (Algebra.linearMap ℚ K) := by
    refine ⟨(algebraMap ℚ K).injective, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, h1])).mp (algebraMap ℚ K).injective
  let e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) hbij
  intro a b c ha hb hc habc
  refine fermatLastTheoremWith_rat_three (e.symm a) (e.symm b) (e.symm c)
    (by simpa using ha) (by simpa using hb) (by simpa using hc) ?_
  calc
    e.symm a ^ 3 + e.symm b ^ 3 = e.symm (a ^ 3 + b ^ 3) := by simp
    _ = e.symm (c ^ 3) := congrArg e.symm habc
    _ = e.symm c ^ 3 := map_pow e.symm c 3

/-- Fermat's Last Theorem for exponent $6$ holds over every finite field extension $K / \mathbb{Q}$
of degree at most $2$. -/
theorem quadratic_six (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K ≤ 2) : FermatLastTheoremWith K 6 := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hcases : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 := by omega
  rcases hcases with h1 | h2
  · exact (of_finrank_eq_one_three h1).mono (by decide : 3 ∣ 6)
  · have : Algebra.IsQuadraticExtension ℚ K := ⟨h2⟩
    exact of_isQuadraticExtension_six K

/-- Fermat's Last Theorem for exponent $9$ holds over every finite field extension $K / \mathbb{Q}$
of degree at most $2$. -/
theorem quadratic_nine (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hK : Module.finrank ℚ K ≤ 2) : FermatLastTheoremWith K 9 := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hcases : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 := by omega
  rcases hcases with h1 | h2
  · exact (of_finrank_eq_one_three h1).mono (by decide : 3 ∣ 9)
  · have : Algebra.IsQuadraticExtension ℚ K := ⟨h2⟩
    exact of_isQuadraticExtension_nine K

private lemma isIntegral_of_sq_eq_rat {K : Type*} [Field K] [Algebra ℚ K] {d : ℚ} {θ : K}
    (hθ : θ ^ 2 = algebraMap ℚ K d) : IsIntegral ℚ θ := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C d, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C d (by decide : 2 ≠ 0)
  · simp [hθ]

private lemma minpoly_natDegree_le_two_of_sq_eq_rat {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℚ} {θ : K} (hθ : θ ^ 2 = algebraMap ℚ K d) :
    (minpoly ℚ θ).natDegree ≤ 2 := by
  have hdvd : minpoly ℚ θ ∣ Polynomial.X ^ 2 - Polynomial.C d :=
    minpoly.dvd ℚ θ (by simp [hθ])
  have hne : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C d (by decide : 2 ≠ 0)).ne_zero
  calc
    (minpoly ℚ θ).natDegree ≤ (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℚ).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    _ = 2 := by simp

/-- Fermat's Last Theorem for exponent $6$ holds in $\mathbb{Q}(\theta)$ for any $\theta$ in a
$\mathbb{Q}$-algebra field satisfying $\theta^2 = d \in \mathbb{Q}$. -/
theorem quadraticField_six {K : Type*} [Field K] [Algebra ℚ K] {d : ℚ} {θ : K}
    (hθ : θ ^ 2 = algebraMap ℚ K d) :
    FermatLastTheoremWith (IntermediateField.adjoin ℚ ({θ} : Set K)) 6 := by
  let F := IntermediateField.adjoin ℚ ({θ} : Set K)
  have hint : IsIntegral ℚ θ := isIntegral_of_sq_eq_rat hθ
  have hfin : @FiniteDimensional ℚ F _ _ (IntermediateField.algebra' F).toModule :=
    IntermediateField.adjoin.finiteDimensional hint
  have hdim : @Module.finrank ℚ F _ _ (IntermediateField.algebra' F).toModule ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact minpoly_natDegree_le_two_of_sq_eq_rat hθ
  exact @quadratic_six F _ (IntermediateField.algebra' F) hfin hdim

/-- Fermat's Last Theorem for exponent $9$ holds in $\mathbb{Q}(\theta)$ for any $\theta$ in a
$\mathbb{Q}$-algebra field satisfying $\theta^2 = d \in \mathbb{Q}$. -/
theorem quadraticField_nine {K : Type*} [Field K] [Algebra ℚ K] {d : ℚ} {θ : K}
    (hθ : θ ^ 2 = algebraMap ℚ K d) :
    FermatLastTheoremWith (IntermediateField.adjoin ℚ ({θ} : Set K)) 9 := by
  let F := IntermediateField.adjoin ℚ ({θ} : Set K)
  have hint : IsIntegral ℚ θ := isIntegral_of_sq_eq_rat hθ
  have hfin : @FiniteDimensional ℚ F _ _ (IntermediateField.algebra' F).toModule :=
    IntermediateField.adjoin.finiteDimensional hint
  have hdim : @Module.finrank ℚ F _ _ (IntermediateField.algebra' F).toModule ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact minpoly_natDegree_le_two_of_sq_eq_rat hθ
  exact @quadratic_nine F _ (IntermediateField.algebra' F) hfin hdim

private lemma of_subring_le {K : Type*} [Ring K] {S T : Subring K} (hST : S ≤ T) {n : ℕ}
    (hT : FermatLastTheoremWith T n) : FermatLastTheoremWith S n := by
  intro a b c ha hb hc habc
  let ι : S →+* T := Subring.inclusion hST
  have hinj : Function.Injective ι := Subring.inclusion_injective hST
  refine hT (ι a) (ι b) (ι c) ((map_ne_zero_iff ι hinj).mpr ha)
    ((map_ne_zero_iff ι hinj).mpr hb) ((map_ne_zero_iff ι hinj).mpr hc) ?_
  calc
    ι a ^ n + ι b ^ n = ι (a ^ n + b ^ n) := by simp
    _ = ι (c ^ n) := congrArg ι habc
    _ = ι c ^ n := map_pow ι c n

/-- Fermat's Last Theorem for exponent $6$ holds in the subring $\mathbb{Z}[\theta] \subseteq K$
for any $\theta$ in a $\mathbb{Q}$-algebra field satisfying $\theta^2 = d \in \mathbb{Q}$. -/
theorem quadratic_subring_six {K : Type*} [Field K] [Algebra ℚ K] {d : ℚ} {θ : K}
    (hθ : θ ^ 2 = algebraMap ℚ K d) :
    FermatLastTheoremWith (Subring.closure ({θ} : Set K)) 6 := by
  have hle : Subring.closure ({θ} : Set K) ≤
      (IntermediateField.adjoin ℚ ({θ} : Set K)).toSubring :=
    Subring.closure_le.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ θ))
  exact of_subring_le hle (quadraticField_six hθ)

/-- Fermat's Last Theorem for exponent $9$ holds in the subring $\mathbb{Z}[\theta] \subseteq K$
for any $\theta$ in a $\mathbb{Q}$-algebra field satisfying $\theta^2 = d \in \mathbb{Q}$. -/
theorem quadratic_subring_nine {K : Type*} [Field K] [Algebra ℚ K] {d : ℚ} {θ : K}
    (hθ : θ ^ 2 = algebraMap ℚ K d) :
    FermatLastTheoremWith (Subring.closure ({θ} : Set K)) 9 := by
  have hle : Subring.closure ({θ} : Set K) ≤
      (IntermediateField.adjoin ℚ ({θ} : Set K)).toSubring :=
    Subring.closure_le.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ θ))
  exact of_subring_le hle (quadraticField_nine hθ)

private lemma quadraticAlgebra_isDomain_of_not_isSquare {d : ℚ} (hd : ¬ IsSquare d) :
    IsDomain (QuadraticAlgebra ℚ d 0) := by
  have hnorm_ne : ∀ z : QuadraticAlgebra ℚ d 0, z ≠ 0 → z.norm ≠ 0 := by
    intro z hz h0
    rw [QuadraticAlgebra.norm_def] at h0
    simp only [zero_mul, add_zero] at h0
    by_cases him : z.im = 0
    · rw [him, mul_zero, sub_zero] at h0
      have hre : z.re = 0 := mul_self_eq_zero.mp h0
      exact hz (QuadraticAlgebra.ext hre him)
    · apply hd
      refine ⟨z.re / z.im, ?_⟩
      field_simp
      linarith
  have hmul : ∀ x y : QuadraticAlgebra ℚ d 0, x * y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    by_contra h
    push Not at h
    have hnx : x.norm ≠ 0 := hnorm_ne x h.1
    have hny : y.norm ≠ 0 := hnorm_ne y h.2
    have h0 : (x * y).norm = 0 := by rw [hxy]; simp
    rw [map_mul] at h0
    exact mul_ne_zero hnx hny h0
  have : NoZeroDivisors (QuadraticAlgebra ℚ d 0) := ⟨fun {x y} hxy ↦ hmul x y hxy⟩
  exact NoZeroDivisors.to_isDomain _

private lemma quadraticAlgebra_flt_of_adjoin {d : ℚ} (hd : ¬ IsSquare d) {n : ℕ}
    (hn : ∀ {K : Type} [Field K] [Algebra ℚ K] {θ : K},
      θ ^ 2 = algebraMap ℚ K d →
        FermatLastTheoremWith (IntermediateField.adjoin ℚ ({θ} : Set K)) n) :
    FermatLastTheoremWith (QuadraticAlgebra ℚ d 0) n := by
  have : IsDomain (QuadraticAlgebra ℚ d 0) := quadraticAlgebra_isDomain_of_not_isSquare hd
  let L := FractionRing (QuadraticAlgebra ℚ d 0)
  let ι : QuadraticAlgebra ℚ d 0 →+* L := algebraMap (QuadraticAlgebra ℚ d 0) L
  have hι : Function.Injective ι := IsFractionRing.injective (QuadraticAlgebra ℚ d 0) L
  have hιq : ∀ q : ℚ, ι (algebraMap ℚ (QuadraticAlgebra ℚ d 0) q) = algebraMap ℚ L q := by
    intro q
    have h1 : (ι.comp (algebraMap ℚ (QuadraticAlgebra ℚ d 0))) (q : ℚ) = (q : L) :=
      map_ratCast (ι.comp (algebraMap ℚ (QuadraticAlgebra ℚ d 0))) q
    have h2 : (algebraMap ℚ L) (q : ℚ) = (q : L) := map_ratCast (algebraMap ℚ L) q
    exact h1.trans h2.symm
  let θ : L := ι QuadraticAlgebra.omega
  have hθ : θ ^ 2 = algebraMap ℚ L d := by
    have hω2 : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ d 0) ^ 2 =
        algebraMap ℚ (QuadraticAlgebra ℚ d 0) d := by
      ext <;> simp [sq]
    calc
      θ ^ 2 = ι (QuadraticAlgebra.omega ^ 2) := (map_pow ι _ 2).symm
      _ = ι (algebraMap ℚ (QuadraticAlgebra ℚ d 0) d) := congrArg ι hω2
      _ = algebraMap ℚ L d := hιq d
  have hmem : ∀ z : QuadraticAlgebra ℚ d 0, ι z ∈ IntermediateField.adjoin ℚ ({θ} : Set L) := by
    intro z
    have hz : z = algebraMap ℚ (QuadraticAlgebra ℚ d 0) z.re +
        algebraMap ℚ (QuadraticAlgebra ℚ d 0) z.im * QuadraticAlgebra.omega := by
      ext <;> simp
    have hιz : ι z = algebraMap ℚ L z.re + algebraMap ℚ L z.im * θ := by
      conv_lhs => rw [hz]
      rw [map_add, map_mul, hιq, hιq]
    rw [hιz]
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self ℚ θ))
  let f : QuadraticAlgebra ℚ d 0 →+* IntermediateField.adjoin ℚ ({θ} : Set L) :=
    ι.codRestrict (IntermediateField.adjoin ℚ ({θ} : Set L)).toSubring hmem
  have hf : Function.Injective f := fun x y h ↦ hι (congrArg Subtype.val h)
  have hflt := hn hθ
  intro a b c ha hb hc habc
  refine hflt (f a) (f b) (f c) ((map_ne_zero_iff f hf).mpr ha)
    ((map_ne_zero_iff f hf).mpr hb) ((map_ne_zero_iff f hf).mpr hc) ?_
  calc
    f a ^ n + f b ^ n = f (a ^ n + b ^ n) := by simp
    _ = f (c ^ n) := congrArg f habc
    _ = f c ^ n := map_pow f c n

/-- Fermat's Last Theorem for exponent $6$ holds in the quadratic field algebra
`QuadraticAlgebra ℚ d 0` whenever $d \in \mathbb{Q}$ is not a square. -/
theorem quadraticAlgebra_six {d : ℚ} (hd : ¬ IsSquare d) :
    FermatLastTheoremWith (QuadraticAlgebra ℚ d 0) 6 :=
  quadraticAlgebra_flt_of_adjoin hd fun hθ ↦ quadraticField_six hθ

/-- Fermat's Last Theorem for exponent $9$ holds in the quadratic field algebra
`QuadraticAlgebra ℚ d 0` whenever $d \in \mathbb{Q}$ is not a square. -/
theorem quadraticAlgebra_nine {d : ℚ} (hd : ¬ IsSquare d) :
    FermatLastTheoremWith (QuadraticAlgebra ℚ d 0) 9 :=
  quadraticAlgebra_flt_of_adjoin hd fun hθ ↦ quadraticField_nine hθ

end FermatLastTheoremWith

namespace Zsqrtd

private lemma not_isSquare_rat_of_not_isSquare_int {d : ℤ} (hd : ¬ IsSquare d) :
    ¬ IsSquare (d : ℚ) := by
  rintro ⟨r, hr⟩
  have hsq : (r.num : ℤ) ^ 2 = d * (r.den : ℤ) ^ 2 := by
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have hq : ((r.num : ℚ) / r.den) ^ 2 = (d : ℚ) := by rw [r.num_div_den, sq]; exact hr.symm
    exact_mod_cast (by field_simp at hq; linarith : (r.num : ℚ) ^ 2 = (d : ℚ) * (r.den : ℚ) ^ 2)
  have hden_dvd : (r.den : ℤ) ^ 2 ∣ (r.num : ℤ) ^ 2 := ⟨d, by linarith⟩
  have hcop : IsCoprime ((r.den : ℤ) ^ 2) ((r.num : ℤ) ^ 2) :=
    ((Int.isCoprime_iff_nat_coprime.mpr r.reduced).symm.pow_left).pow_right
  have hden1 : r.den = 1 := by
    have h1 : (r.den : ℤ) ^ 2 ∣ 1 :=
      hcop.dvd_of_dvd_mul_left (show (r.den : ℤ) ^ 2 ∣ (r.num : ℤ) ^ 2 * 1 by simpa using hden_dvd)
    have hnat : r.den ^ 2 ∣ 1 := by exact_mod_cast h1
    have hsq1 : r.den ^ 2 = 1 := Nat.dvd_one.mp hnat
    nlinarith [r.den_pos]
  apply hd
  refine ⟨r.num, ?_⟩
  rw [hden1] at hsq
  simpa [sq] using hsq.symm

private def toQuadraticAlgebraRat (d : ℤ) : ℤ√d →+* QuadraticAlgebra ℚ (d : ℚ) 0 where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> rfl
  map_mul' x y := by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma toQuadraticAlgebraRat_injective (d : ℤ) :
    Function.Injective (toQuadraticAlgebraRat d) := by
  intro x y h
  have hre : (x.re : ℚ) = (y.re : ℚ) := congrArg QuadraticAlgebra.re h
  have him : (x.im : ℚ) = (y.im : ℚ) := congrArg QuadraticAlgebra.im h
  exact Zsqrtd.ext (Int.cast_injective hre) (Int.cast_injective him)

/-- Fermat's Last Theorem for exponent $6$ holds in `ℤ√d` for every non-square integer `d`. -/
theorem fermatLastTheoremWith_six {d : ℤ} (hd : ¬ IsSquare d) :
    FermatLastTheoremWith (ℤ√d) 6 := by
  have hQ := FermatLastTheoremWith.quadraticAlgebra_six (not_isSquare_rat_of_not_isSquare_int hd)
  intro a b c ha hb hc habc
  let f := toQuadraticAlgebraRat d
  have hf := toQuadraticAlgebraRat_injective d
  refine hQ (f a) (f b) (f c) ((map_ne_zero_iff f hf).mpr ha)
    ((map_ne_zero_iff f hf).mpr hb) ((map_ne_zero_iff f hf).mpr hc) ?_
  calc
    f a ^ 6 + f b ^ 6 = f (a ^ 6 + b ^ 6) := by simp
    _ = f (c ^ 6) := congrArg f habc
    _ = f c ^ 6 := map_pow f c 6

/-- Fermat's Last Theorem for exponent $9$ holds in `ℤ√d` for every non-square integer `d`. -/
theorem fermatLastTheoremWith_nine {d : ℤ} (hd : ¬ IsSquare d) :
    FermatLastTheoremWith (ℤ√d) 9 := by
  have hQ := FermatLastTheoremWith.quadraticAlgebra_nine (not_isSquare_rat_of_not_isSquare_int hd)
  intro a b c ha hb hc habc
  let f := toQuadraticAlgebraRat d
  have hf := toQuadraticAlgebraRat_injective d
  refine hQ (f a) (f b) (f c) ((map_ne_zero_iff f hf).mpr ha)
    ((map_ne_zero_iff f hf).mpr hb) ((map_ne_zero_iff f hf).mpr hc) ?_
  calc
    f a ^ 9 + f b ^ 9 = f (a ^ 9 + b ^ 9) := by simp
    _ = f (c ^ 9) := congrArg f habc
    _ = f c ^ 9 := map_pow f c 9

end Zsqrtd
