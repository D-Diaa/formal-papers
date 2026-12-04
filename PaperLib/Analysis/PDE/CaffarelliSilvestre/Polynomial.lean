module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Growth
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Polynomial.Basic

/-!
# Algebraic $L_a$-Harmonic Extensions and Quadratic Convexity

Coordinate partial differentiation of `evalEuclidean`, vertical reflection and horizontal
restriction on `MvPolynomial (Fin (N + 1)) ℝ`, the algebraic Caffarelli–Silvestre operator $L_a$,
its canonical Cauchy–Kovalevskaya $L_a$-harmonic extension, and convexity/concavity theorems for
quadratic polynomials.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.reflectPoly`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.IsVerticallyEvenPoly`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.restrictHorizontalPoly`: vertical reflection and
  horizontal hyperplane restriction on `MvPolynomial (Fin (N + 1)) ℝ`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.polyLaplacian`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.polyHorizontalLaplacian`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.laPolyOp`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.laHarmonicExt`: algebraic Laplacians, the
  Caffarelli–Silvestre operator $L_a$, and the canonical Cauchy–Kovalevskaya $L_a$-harmonic
  polynomial extension.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.quadSecondDirDeriv`: second directional derivative of
  a quadratic polynomial.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.partialDeriv_evalEuclidean`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isVerticallyEvenPoly_iff_even_last`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.isVerticallyEvenPoly_iff_eval`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.evalEuclidean_laPolyOp`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.isVerticallyEvenPoly_laHarmonicExt`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.restrictHorizontalPoly_laHarmonicExt`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.laPolyOp_laHarmonicExt`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.eq_laHarmonicExt_of_laPolyOp_eq_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.totalDegree_laHarmonicExt`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.laHarmonicExt_one`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.laHarmonicExt_sum_X_sq_sub_one`.
- Quadratic convexity and coercivity (in `PaperLib.Analysis.PDE.CaffarelliSilvestre`):
  `evalEuclidean_add_smul_of_totalDegree_le_two`,
  `evalEuclidean_second_diff_of_totalDegree_le_two`,
  `quadSecondDirDeriv_nonneg_of_eventually_nonneg`,
  `convexOn_evalEuclidean_of_eventually_nonneg`,
  `quadSecondDirDeriv_pos_of_eventually_nonneg_of_exists_neg`,
  `exists_pos_le_quadSecondDirDeriv_on_sphere`,
  `tendsto_evalEuclidean_atTop_of_eventually_nonneg_of_exists_neg`,
  `concaveOn_vertical_of_laPolyOp_eq_zero`.

## References

- I. Athanasopoulos, L. A. Caffarelli, and S. Salsa, *The Structure of the Free Boundary for Lower
  Dimensional Obstacle Problems*, Amer. J. Math. **130** (2008), 485–498,
  DOI `10.1353/ajm.2008.0016`.
- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations **32** (2007), 1245–1260,
  DOI `10.1080/03605300600987306`.
- L. Caffarelli and S. Salsa, *A Geometric Approach to Free Boundary Problems*, Graduate Studies in
  Mathematics **68**, Amer. Math. Soc., 2005, DOI `10.1090/gsm/068`.
- A. Petrosyan, H. Shahgholian, and N. Uraltseva, *Regularity of Free Boundaries in Obstacle-Type
  Problems*, Graduate Studies in Mathematics **136**, Amer. Math. Soc., 2012,
  DOI `10.1090/gsm/136`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter Metric Set
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_apply partialDeriv_const partialDeriv_add
  partialDeriv_fun_mul partialDeriv_clm)
open scoped Topology

section AlgebraicOperators
variable {d N : ℕ}

/-- Coordinate partial differentiation of `evalEuclidean p` equals evaluating
`MvPolynomial.pderiv i p`. -/
theorem partialDeriv_evalEuclidean (i : Fin d) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (evalEuclidean p) x = evalEuclidean (MvPolynomial.pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show evalEuclidean (MvPolynomial.C a : MvPolynomial (Fin d) ℝ) = fun _ ↦ a by ext; simp,
      partialDeriv_const, MvPolynomial.pderiv_C, evalEuclidean_zero]
  | add p q hp hq =>
    rw [show evalEuclidean (p + q) = fun y ↦ evalEuclidean p y + evalEuclidean q y by ext; simp,
      partialDeriv_add i (differentiable_evalEuclidean p x) (differentiable_evalEuclidean q x),
      hp, hq, map_add, evalEuclidean_add]
  | mul_X p j hp =>
    rw [show evalEuclidean (p * MvPolynomial.X j) =
        fun y ↦ evalEuclidean p y * (EuclideanSpace.proj (𝕜 := ℝ) j) y by ext; simp,
      partialDeriv_fun_mul i (differentiable_evalEuclidean p x)
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt,
      hp, partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) i x, MvPolynomial.pderiv_mul,
      evalEuclidean_add, evalEuclidean_mul, evalEuclidean_mul, evalEuclidean_X,
      MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji]

/-- Vertical reflection `AlgHom` fixing `X i.castSucc` and negating `X (Fin.last N)`. -/
@[expose] def reflectPoly :
    MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (N + 1)) ℝ :=
  MvPolynomial.aeval (Fin.lastCases (-MvPolynomial.X (Fin.last N)) fun i ↦
    MvPolynomial.X i.castSucc)

theorem reflectPoly_def : (reflectPoly (N := N)) =
    MvPolynomial.aeval (Fin.lastCases (-MvPolynomial.X (Fin.last N)) fun i ↦
      MvPolynomial.X i.castSucc) := rfl

@[simp, grind =] theorem reflectPoly_X_castSucc (i : Fin N) :
    reflectPoly (MvPolynomial.X i.castSucc : MvPolynomial (Fin (N + 1)) ℝ) =
      MvPolynomial.X i.castSucc := by simp [reflectPoly_def]

@[simp, grind =] theorem reflectPoly_X_last :
    reflectPoly (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) =
      -MvPolynomial.X (Fin.last N) := by simp [reflectPoly_def]

@[simp, grind =]
theorem reflectPoly_monomial (s : Fin (N + 1) →₀ ℕ) (c : ℝ) :
    reflectPoly (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s ((-1 : ℝ) ^ (s (Fin.last N)) * c) := by
  induction s using Finsupp.induction generalizing c with
  | zero => simp [MvPolynomial.monomial_zero']
  | single_add j n t _hjt _hn iht =>
    rw [← mul_one c, ← MvPolynomial.monomial_mul_monomial, map_mul, iht 1, mul_one,
      show MvPolynomial.monomial (Finsupp.single j n) c =
        MvPolynomial.C c * MvPolynomial.X j ^ n by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one],
      map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_pow]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [reflectPoly_X_last, neg_eq_neg_one_mul, mul_pow,
        show (-1 : MvPolynomial (Fin (N + 1)) ℝ) ^ n = MvPolynomial.C ((-1 : ℝ) ^ n) by simp,
        MvPolynomial.X_pow_eq_monomial, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, Finsupp.add_apply, Finsupp.single_eq_same,
        pow_add]
      ring_nf
    · rw [reflectPoly_X_castSucc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_add, mul_comm c]

@[simp, grind =]
theorem coeff_reflectPoly (p : MvPolynomial (Fin (N + 1)) ℝ) (s : Fin (N + 1) →₀ ℕ) :
    (reflectPoly p).coeff s = (-1 : ℝ) ^ (s (Fin.last N)) * p.coeff s := by
  induction p using MvPolynomial.induction_on' with
  | monomial t c =>
    classical
    rw [reflectPoly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · ring
  | add p q hp hq => simp [map_add, hp, hq, mul_add]

@[simp, grind =]
theorem reflectPoly_reflectPoly (p : MvPolynomial (Fin (N + 1)) ℝ) :
    reflectPoly (reflectPoly p) = p := by
  ext s
  rw [coeff_reflectPoly, coeff_reflectPoly, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Evaluating `reflectPoly p` at `x` equals evaluating `p` at `(x', -x_N)`. -/
theorem evalEuclidean_reflectPoly (p : MvPolynomial (Fin (N + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    evalEuclidean (reflectPoly p) x =
      evalEuclidean p ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm
        (Fin.lastCases (-x (Fin.last N)) fun i ↦ x i.castSucc)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [reflectPoly_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, evalEuclidean_mul, evalEuclidean_mul, hp]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- A polynomial in `Fin (N + 1)` variables is vertically even if `reflectPoly p = p`. -/
@[expose] def IsVerticallyEvenPoly (p : MvPolynomial (Fin (N + 1)) ℝ) : Prop := reflectPoly p = p

theorem isVerticallyEvenPoly_def (p : MvPolynomial (Fin (N + 1)) ℝ) :
    IsVerticallyEvenPoly p ↔ reflectPoly p = p := Iff.rfl

/-- A polynomial is vertically even iff every monomial in its support has even last exponent. -/
theorem isVerticallyEvenPoly_iff_even_last (p : MvPolynomial (Fin (N + 1)) ℝ) :
    IsVerticallyEvenPoly p ↔ ∀ s ∈ p.support, Even (s (Fin.last N)) := by
  rw [isVerticallyEvenPoly_def, MvPolynomial.ext_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s ↦ ?_⟩
  · have hcoeff := h s; rw [coeff_reflectPoly] at hcoeff
    have hpow : (-1 : ℝ) ^ (s (Fin.last N)) = 1 :=
      mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hs) (by simpa using hcoeff)
    rcases Nat.even_or_odd (s (Fin.last N)) with heven | hodd
    · exact heven
    · rw [Odd.neg_one_pow hodd] at hpow; norm_num at hpow
  · rw [coeff_reflectPoly]
    by_cases hs : s ∈ p.support
    · rw [(h s hs).neg_one_pow, one_mul]
    · rw [MvPolynomial.notMem_support_iff.mp hs, mul_zero]

/-- A polynomial is vertically even iff its Euclidean evaluation is even in the vertical
coordinate. -/
theorem isVerticallyEvenPoly_iff_eval (p : MvPolynomial (Fin (N + 1)) ℝ) :
    IsVerticallyEvenPoly p ↔
      ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
        evalEuclidean p ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm
          (Fin.lastCases (-x (Fin.last N)) fun i ↦ x i.castSucc)) = evalEuclidean p x := by
  rw [isVerticallyEvenPoly_def]
  exact ⟨fun h x ↦ by rw [← evalEuclidean_reflectPoly, h],
    fun h ↦ evalEuclidean_injective (funext fun x ↦ by rw [evalEuclidean_reflectPoly, h x])⟩

@[simp] theorem isVerticallyEvenPoly_zero :
    IsVerticallyEvenPoly (0 : MvPolynomial (Fin (N + 1)) ℝ) := by simp [isVerticallyEvenPoly_def]

@[simp] theorem isVerticallyEvenPoly_one :
    IsVerticallyEvenPoly (1 : MvPolynomial (Fin (N + 1)) ℝ) := by simp [isVerticallyEvenPoly_def]

/-- Closure of `IsVerticallyEvenPoly` under addition. -/
theorem IsVerticallyEvenPoly.add {p q : MvPolynomial (Fin (N + 1)) ℝ}
    (hp : IsVerticallyEvenPoly p) (hq : IsVerticallyEvenPoly q) :
    IsVerticallyEvenPoly (p + q) := by rw [isVerticallyEvenPoly_def, map_add, hp, hq]

/-- Closure of `IsVerticallyEvenPoly` under subtraction. -/
theorem IsVerticallyEvenPoly.sub {p q : MvPolynomial (Fin (N + 1)) ℝ}
    (hp : IsVerticallyEvenPoly p) (hq : IsVerticallyEvenPoly q) :
    IsVerticallyEvenPoly (p - q) := by rw [isVerticallyEvenPoly_def, map_sub, hp, hq]

/-- Closure of `IsVerticallyEvenPoly` under multiplication. -/
theorem IsVerticallyEvenPoly.mul {p q : MvPolynomial (Fin (N + 1)) ℝ}
    (hp : IsVerticallyEvenPoly p) (hq : IsVerticallyEvenPoly q) :
    IsVerticallyEvenPoly (p * q) := by rw [isVerticallyEvenPoly_def, map_mul, hp, hq]

/-- Closure of `IsVerticallyEvenPoly` under scalar multiplication. -/
theorem IsVerticallyEvenPoly.smul {p : MvPolynomial (Fin (N + 1)) ℝ} (c : ℝ)
    (hp : IsVerticallyEvenPoly p) : IsVerticallyEvenPoly (c • p) := by
  rw [isVerticallyEvenPoly_def, map_smul, hp]

private lemma isVerticallyEvenPoly_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (N + 1)) ℝ) (hf : ∀ i ∈ s, IsVerticallyEvenPoly (f i)) :
    IsVerticallyEvenPoly (∑ i ∈ s, f i) := by
  rw [isVerticallyEvenPoly_def, map_sum]; exact Finset.sum_congr rfl hf

private lemma isVerticallyEvenPoly_rename_castSucc (q : MvPolynomial (Fin N) ℝ) :
    IsVerticallyEvenPoly (MvPolynomial.rename Fin.castSucc q) := by
  rw [isVerticallyEvenPoly_def]
  induction q using MvPolynomial.induction_on with
  | C a => simp [reflectPoly_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma isVerticallyEvenPoly_X_last_pow_two_mul (k : ℕ) :
    IsVerticallyEvenPoly ((MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) ^ (2 * k)) :=
  by rw [isVerticallyEvenPoly_def, map_pow, reflectPoly_X_last, pow_mul, neg_sq, ← pow_mul]

/-- Restriction `AlgHom` sending `X i.castSucc ↦ X i` and `X (Fin.last N) ↦ 0`. -/
@[expose] def restrictHorizontalPoly :
    MvPolynomial (Fin (N + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
  MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin N) ℝ) fun i ↦ MvPolynomial.X i)

theorem restrictHorizontalPoly_def : (restrictHorizontalPoly (N := N)) =
    MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin N) ℝ) fun i ↦ MvPolynomial.X i) := rfl

@[simp, grind =] theorem restrictHorizontalPoly_X_castSucc (i : Fin N) :
    restrictHorizontalPoly (MvPolynomial.X i.castSucc : MvPolynomial (Fin (N + 1)) ℝ) =
      MvPolynomial.X i := by simp [restrictHorizontalPoly_def]

@[simp, grind =] theorem restrictHorizontalPoly_X_last :
    restrictHorizontalPoly (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) = 0 := by
  simp [restrictHorizontalPoly_def]

@[simp, grind =] theorem restrictHorizontalPoly_rename_castSucc (q : MvPolynomial (Fin N) ℝ) :
    restrictHorizontalPoly (MvPolynomial.rename Fin.castSucc q) = q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [restrictHorizontalPoly_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Evaluating `restrictHorizontalPoly p` at `x'` equals evaluating `p` at `(x', 0)`. -/
theorem evalEuclidean_restrictHorizontalPoly (p : MvPolynomial (Fin (N + 1)) ℝ)
    (x' : EuclideanSpace ℝ (Fin N)) :
    evalEuclidean (restrictHorizontalPoly p) x' =
      evalEuclidean p ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm
        (Fin.lastCases 0 fun i ↦ x' i)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restrictHorizontalPoly_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, evalEuclidean_mul, evalEuclidean_mul, hp]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private lemma notMem_range_castSucc_last :
    Fin.last N ∉ Set.range (Fin.castSucc : Fin N → Fin (N + 1)) := by
  rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi

@[simp, grind =]
theorem coeff_restrictHorizontalPoly (p : MvPolynomial (Fin (N + 1)) ℝ) (s' : Fin N →₀ ℕ) :
    (restrictHorizontalPoly p).coeff s' = p.coeff (s'.mapDomain Fin.castSucc) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    classical
    have hmon : restrictHorizontalPoly (MvPolynomial.monomial s c) =
        if s (Fin.last N) = 0 then
          MvPolynomial.monomial (s.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn) c
        else 0 := by
      induction s using Finsupp.induction generalizing c with
      | zero => simp [MvPolynomial.monomial_zero']
      | single_add j n t _hjt hn iht =>
        rw [← mul_one c, ← MvPolynomial.monomial_mul_monomial, map_mul, iht 1,
          show MvPolynomial.monomial (Finsupp.single j n) c =
            MvPolynomial.C c * MvPolynomial.X j ^ n by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one],
          map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
          map_pow]
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [zero_pow hn, hn]
        · rw [restrictHorizontalPoly_X_castSucc, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_add]
          split_ifs with ht0
          · rw [MvPolynomial.monomial_mul_monomial, mul_one, show Finsupp.single i n +
              t.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn =
              (Finsupp.single i.castSucc n + t).comapDomain Fin.castSucc
                (Fin.castSucc_injective N).injOn by
                ext k; simp [Finsupp.comapDomain_apply, Finsupp.single_apply,
                  (Fin.castSucc_injective N).eq_iff]]
          · simp
    rw [hmon]
    split_ifs with hlast
    · set t := s.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn
      have hdom : s = t.mapDomain Fin.castSucc := by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [hlast, Finsupp.mapDomain_of_notMem_range t (Fin.last N) notMem_range_castSucc_last]
        · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective N) t i,
            Finsupp.comapDomain_apply]
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, hdom]
      simp [(Finsupp.mapDomain_injective (Fin.castSucc_injective N)).eq_iff]
    · have hne : s ≠ s'.mapDomain Fin.castSucc := fun heq ↦ hlast <| by
        rw [heq, Finsupp.mapDomain_of_notMem_range s' (Fin.last N) notMem_range_castSucc_last]
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
        ite_eq_right hne]
  | add p q hp hq => simp [map_add, hp, hq]

/-- Restricting a polynomial to the horizontal hyperplane does not increase its `totalDegree`. -/
theorem totalDegree_restrictHorizontalPoly_le (p : MvPolynomial (Fin (N + 1)) ℝ) :
    (restrictHorizontalPoly p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun s' hs' ↦ ?_
  have hmem : s'.mapDomain Fin.castSucc ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hs' ⊢; rwa [← coeff_restrictHorizontalPoly]
  have hsum : (s'.sum fun _ e ↦ e) = (s'.mapDomain Fin.castSucc).sum fun _ e ↦ e := by
    simpa [Finsupp.degree_apply, Finsupp.sum] using (Finsupp.degree_mapDomain Fin.castSucc s').symm
  rw [hsum]; exact MvPolynomial.le_totalDegree hmem

/-- Algebraic Laplacian on `MvPolynomial (Fin N) ℝ`, defined as `∑ i, ∂²/∂X_i²`. -/
@[expose] def polyLaplacian : MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ :=
  ∑ i : Fin N, (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

theorem polyLaplacian_apply (q : MvPolynomial (Fin N) ℝ) :
    polyLaplacian q = ∑ i : Fin N, MvPolynomial.pderiv i (MvPolynomial.pderiv i q) := by
  simp [polyLaplacian]

@[simp, grind =] theorem polyLaplacian_C (c : ℝ) :
    polyLaplacian (MvPolynomial.C c : MvPolynomial (Fin N) ℝ) = 0 := by simp [polyLaplacian_apply]

/-- Algebraic horizontal Laplacian on `MvPolynomial (Fin (N + 1)) ℝ`. -/
@[expose] def polyHorizontalLaplacian :
    MvPolynomial (Fin (N + 1)) ℝ →ₗ[ℝ] MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ i : Fin N, (MvPolynomial.pderiv i.castSucc).toLinearMap.comp
    (MvPolynomial.pderiv i.castSucc).toLinearMap

theorem polyHorizontalLaplacian_apply (p : MvPolynomial (Fin (N + 1)) ℝ) :
    polyHorizontalLaplacian p =
      ∑ i : Fin N, MvPolynomial.pderiv i.castSucc (MvPolynomial.pderiv i.castSucc p) := by
  simp [polyHorizontalLaplacian]

@[simp, grind =] theorem polyHorizontalLaplacian_C (c : ℝ) :
    polyHorizontalLaplacian (MvPolynomial.C c : MvPolynomial (Fin (N + 1)) ℝ) = 0 := by
  simp [polyHorizontalLaplacian_apply]

@[simp, grind =] theorem polyHorizontalLaplacian_rename_castSucc (q : MvPolynomial (Fin N) ℝ) :
    polyHorizontalLaplacian (MvPolynomial.rename Fin.castSucc q) =
      MvPolynomial.rename Fin.castSucc (polyLaplacian q) := by
  simp only [polyHorizontalLaplacian_apply, polyLaplacian_apply, map_sum,
    MvPolynomial.pderiv_rename (Fin.castSucc_injective N)]

private lemma polyHorizontalLaplacian_mul_X_last_pow (p : MvPolynomial (Fin (N + 1)) ℝ) (n : ℕ) :
    polyHorizontalLaplacian (p * MvPolynomial.X (Fin.last N) ^ n) =
      polyHorizontalLaplacian p * MvPolynomial.X (Fin.last N) ^ n := by
  rw [polyHorizontalLaplacian_apply, polyHorizontalLaplacian_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : MvPolynomial.pderiv i.castSucc
      ((MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) ℝ) ^ n) = 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i).symm,
      mul_zero]
  simp [hzero, mul_comm]

private lemma evalEuclidean_polyHorizontalLaplacian (p : MvPolynomial (Fin (N + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    evalEuclidean (polyHorizontalLaplacian p) x =
      ∑ i : Fin N, partialDeriv i.castSucc (partialDeriv i.castSucc (evalEuclidean p)) x := by
  rw [polyHorizontalLaplacian_apply, evalEuclidean_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show partialDeriv i.castSucc (evalEuclidean p) =
      evalEuclidean (MvPolynomial.pderiv i.castSucc p) from
    funext fun y ↦ partialDeriv_evalEuclidean i.castSucc p y, partialDeriv_evalEuclidean]

private lemma totalDegree_pderiv_le (i : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hle := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hs))
  have hsum : (s + Finsupp.single i 1).degree = s.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  simp only [Finsupp.degree_apply] at hsum
  change (s.sum fun _ e ↦ e) ≤ p.totalDegree - 1
  simp only [Finsupp.sum] at hle ⊢; omega

/-- Applying `polyLaplacian` decreases `totalDegree` by at least `2`. -/
theorem totalDegree_polyLaplacian_le (q : MvPolynomial (Fin N) ℝ) :
    (polyLaplacian q).totalDegree ≤ q.totalDegree - 2 := by
  rw [polyLaplacian_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  have := totalDegree_pderiv_le i (MvPolynomial.pderiv i q); have := totalDegree_pderiv_le i q
  omega

private lemma totalDegree_polyLaplacian_iterate_le (q : MvPolynomial (Fin N) ℝ) (k : ℕ) :
    ((polyLaplacian^[k]) q).totalDegree ≤ q.totalDegree - 2 * k := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have := ih (polyLaplacian q); have := totalDegree_polyLaplacian_le q; omega

/-- The polynomial Laplacian vanishes on any polynomial of total degree `< 2`. -/
theorem polyLaplacian_eq_zero_of_totalDegree_lt_two {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree < 2) : polyLaplacian q = 0 := by
  rw [polyLaplacian_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  ext s
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  let u : Fin N →₀ ℕ := s + Finsupp.single i 1 + Finsupp.single i 1
  have hdeg : q.totalDegree < ∑ j ∈ u.support, u j := by
    have hu : u.degree = s.degree + 2 := by simp [u, map_add, add_assoc]
    rw [Finsupp.degree_apply] at hu; omega
  change q.coeff u * _ * _ = 0
  rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hdeg]; ring

private lemma polyLaplacian_iterate_eq_zero_of_lt {q : MvPolynomial (Fin N) ℝ} {k : ℕ}
    (hk : q.totalDegree < 2 * k) : (polyLaplacian^[k]) q = 0 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h2 : q.totalDegree < 2
    · rw [polyLaplacian_eq_zero_of_totalDegree_lt_two h2]; clear ih h2 hk
      induction k with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply, map_zero, ihk]
    · have := totalDegree_polyLaplacian_le q; exact ih (by omega)

/-- The algebraic Caffarelli–Silvestre operator $L_a$ on `MvPolynomial (Fin (N + 1)) ℝ`. -/
@[expose] def laPolyOp (a : ℝ) :
    MvPolynomial (Fin (N + 1)) ℝ →ₗ[ℝ] MvPolynomial (Fin (N + 1)) ℝ :=
  polyHorizontalLaplacian +
    (Finsupp.lsum ℝ fun s : Fin (N + 1) →₀ ℕ ↦
      LinearMap.toSpanSingleton ℝ (MvPolynomial (Fin (N + 1)) ℝ)
        (if 2 ≤ s (Fin.last N) then
          MvPolynomial.monomial (s - 2 • Finsupp.single (Fin.last N) 1)
            ((s (Fin.last N) : ℝ) * ((s (Fin.last N) : ℝ) - 1 + a))
        else 0)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private def laVerticalPolyOp (a : ℝ) :
    MvPolynomial (Fin (N + 1)) ℝ →ₗ[ℝ] MvPolynomial (Fin (N + 1)) ℝ :=
  laPolyOp a - polyHorizontalLaplacian

private lemma laPolyOp_eq_add_vertical (a : ℝ) :
    (laPolyOp a : MvPolynomial (Fin (N + 1)) ℝ →ₗ[ℝ] _) =
      polyHorizontalLaplacian + laVerticalPolyOp a := by
  simp [laVerticalPolyOp]

private lemma laVerticalPolyOp_monomial (a : ℝ) (s : Fin (N + 1) →₀ ℕ) (c : ℝ) :
    laVerticalPolyOp a (MvPolynomial.monomial s c) =
      if 2 ≤ s (Fin.last N) then
        MvPolynomial.monomial (s - 2 • Finsupp.single (Fin.last N) 1)
          ((s (Fin.last N) : ℝ) * ((s (Fin.last N) : ℝ) - 1 + a) * c)
      else 0 := by
  have heq : laVerticalPolyOp a = (Finsupp.lsum ℝ fun s : Fin (N + 1) →₀ ℕ ↦
      LinearMap.toSpanSingleton ℝ (MvPolynomial (Fin (N + 1)) ℝ)
        (if 2 ≤ s (Fin.last N) then
          MvPolynomial.monomial (s - 2 • Finsupp.single (Fin.last N) 1)
            ((s (Fin.last N) : ℝ) * ((s (Fin.last N) : ℝ) - 1 + a))
        else 0)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap := by
    simp [laVerticalPolyOp, laPolyOp]
  have h : laVerticalPolyOp a (MvPolynomial.monomial s c) =
      c • (if 2 ≤ s (Fin.last N) then
        MvPolynomial.monomial (s - 2 • Finsupp.single (Fin.last N) 1)
          ((s (Fin.last N) : ℝ) * ((s (Fin.last N) : ℝ) - 1 + a))
      else 0) := by
    rw [heq]; exact MvPolynomial.sum_monomial_eq (map_zero _)
  rw [h]; split_ifs
  · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_comm c]
  · exact smul_zero c

@[simp, grind =]
theorem laPolyOp_monomial (a : ℝ) (s : Fin (N + 1) →₀ ℕ) (c : ℝ) :
    laPolyOp a (MvPolynomial.monomial s c) =
      polyHorizontalLaplacian (MvPolynomial.monomial s c) +
        if 2 ≤ s (Fin.last N) then
          MvPolynomial.monomial (s - 2 • Finsupp.single (Fin.last N) 1)
            ((s (Fin.last N) : ℝ) * ((s (Fin.last N) : ℝ) - 1 + a) * c)
        else 0 := by
  rw [laPolyOp_eq_add_vertical, LinearMap.add_apply, laVerticalPolyOp_monomial]

private lemma coeff_laPolyOp (a : ℝ) (p : MvPolynomial (Fin (N + 1)) ℝ) (t : Fin (N + 1) →₀ ℕ) :
    (laPolyOp a p).coeff t =
      (polyHorizontalLaplacian p).coeff t +
        ((t (Fin.last N) + 2 : ℝ) * ((t (Fin.last N) + 1 : ℝ) + a)) *
          p.coeff (t + 2 • Finsupp.single (Fin.last N) 1) := by
  rw [laPolyOp_eq_add_vertical, LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  congr 1
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    classical
    rw [laVerticalPolyOp_monomial]
    split_ifs with h2
    · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have heq : s - 2 • Finsupp.single (Fin.last N) 1 = t ↔
          s = t + 2 • Finsupp.single (Fin.last N) 1 := by
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_tsub_cancel_right]⟩
        ext j; have hj := DFunLike.congr_fun h j
        simp only [Finsupp.tsub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          Finsupp.add_apply] at hj ⊢
        by_cases hjl : Fin.last N = j
        · subst hjl; simp only [↓reduceIte, mul_one] at hj ⊢; omega
        · simp only [ite_eq_right hjl, mul_zero, tsub_zero, add_zero] at hj ⊢; exact hj
      by_cases hst : s = t + 2 • Finsupp.single (Fin.last N) 1
      · rw [ite_eq_left (heq.mpr hst), ite_eq_left hst, hst]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, Nat.cast_add, Nat.cast_ofNat]; ring
      · rw [ite_eq_right (mt heq.mp hst), ite_eq_right hst, mul_zero]
    · have hne : s ≠ t + 2 • Finsupp.single (Fin.last N) 1 := fun heq ↦ h2 (by rw [heq]; simp)
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
        ite_eq_right hne, mul_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]; ring

private lemma laVerticalPolyOp_rename_mul_X_last_pow (a : ℝ) (q : MvPolynomial (Fin N) ℝ)
    (m : ℕ) :
    laVerticalPolyOp a (MvPolynomial.rename Fin.castSucc q * MvPolynomial.X (Fin.last N) ^ m) =
      if 2 ≤ m then
        ((m : ℝ) * ((m : ℝ) - 1 + a)) •
          (MvPolynomial.rename Fin.castSucc q * MvPolynomial.X (Fin.last N) ^ (m - 2))
      else 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, laVerticalPolyOp_monomial]
    have h0 : (s.mapDomain Fin.castSucc) (Fin.last N) = 0 :=
      Finsupp.mapDomain_of_notMem_range s (Fin.last N) notMem_range_castSucc_last
    rw [show (s.mapDomain Fin.castSucc + Finsupp.single (Fin.last N) m) (Fin.last N) = m by
      rw [Finsupp.add_apply, h0, Finsupp.single_eq_same, zero_add]]
    split_ifs with h2
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.smul_monomial, smul_eq_mul]
      have hexp : s.mapDomain Fin.castSucc + Finsupp.single (Fin.last N) m -
          2 • Finsupp.single (Fin.last N) 1 =
          s.mapDomain Fin.castSucc + Finsupp.single (Fin.last N) (m - 2) := by
        ext j; refine Fin.lastCases (by simp [h0]) (fun _ ↦ by simp) j
      rw [hexp]
    · rfl
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, add_mul, map_add, h₁, h₂]; split_ifs <;> simp [add_mul, smul_add]

/-- On vertically even polynomials, evaluating `laPolyOp a p` off `x_N = 0` coincides with
`Δ_{x'} p + ∂_{x_N}² p + (a / x_N) ∂_{x_N} p`. -/
theorem evalEuclidean_laPolyOp (a : ℝ) {p : MvPolynomial (Fin (N + 1)) ℝ}
    (hp : IsVerticallyEvenPoly p) {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hx : x (Fin.last N) ≠ 0) :
    evalEuclidean (laPolyOp a p) x =
      (∑ i : Fin N, partialDeriv i.castSucc (partialDeriv i.castSucc (evalEuclidean p)) x) +
        partialDeriv (Fin.last N) (partialDeriv (Fin.last N) (evalEuclidean p)) x +
        (a / x (Fin.last N)) * partialDeriv (Fin.last N) (evalEuclidean p) x := by
  rw [laPolyOp_eq_add_vertical, LinearMap.add_apply, evalEuclidean_add,
    evalEuclidean_polyHorizontalLaplacian,
    show partialDeriv (Fin.last N) (evalEuclidean p) =
      evalEuclidean (MvPolynomial.pderiv (Fin.last N) p) from
      funext fun y ↦ partialDeriv_evalEuclidean (Fin.last N) p y,
    partialDeriv_evalEuclidean, add_assoc]
  congr 1
  have heven := (isVerticallyEvenPoly_iff_even_last p).mp hp
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  simp only [map_sum, evalEuclidean_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  set m := s (Fin.last N)
  rw [laVerticalPolyOp_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  by_cases hm0 : m = 0
  · simp [m, hm0]
  · have hm2 : 2 ≤ m := by rcases heven s hs with ⟨k, hk⟩; omega
    rw [ite_eq_left hm2]
    set s₁ : Fin (N + 1) →₀ ℕ := s - Finsupp.single (Fin.last N) 1
    set s₂ : Fin (N + 1) →₀ ℕ := s - 2 • Finsupp.single (Fin.last N) 1
    have hs1 : s₁ = s₂ + Finsupp.single (Fin.last N) 1 := by
      ext j; refine Fin.lastCases (by simp [s₁, s₂]; omega) (fun _ ↦ by simp [s₁, s₂]) j
    have hs2 : s₁ - Finsupp.single (Fin.last N) 1 = s₂ := by rw [hs1, add_tsub_cancel_right]
    have hs1_last : s₁ (Fin.last N) = m - 1 := by simp [s₁, m]
    have heval1 : evalEuclidean (MvPolynomial.monomial s₁ 1) x =
        x (Fin.last N) * evalEuclidean (MvPolynomial.monomial s₂ 1) x := by
      have hmul : MvPolynomial.monomial s₂ (1 : ℝ) *
          MvPolynomial.monomial (Finsupp.single (Fin.last N) 1) 1 =
          MvPolynomial.monomial s₁ 1 := by rw [hs1, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [← hmul, evalEuclidean_mul, ← MvPolynomial.X_pow_eq_monomial, pow_one, evalEuclidean_X,
        mul_comm]
    have hscale : ∀ (u : Fin (N + 1) →₀ ℕ) (r : ℝ), evalEuclidean (MvPolynomial.monomial u r) x =
        r * evalEuclidean (MvPolynomial.monomial u 1) x := fun u r ↦ by
      rw [← show r • MvPolynomial.monomial u (1 : ℝ) = MvPolynomial.monomial u r by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], evalEuclidean_smul]
    change evalEuclidean (MvPolynomial.monomial s₂ ((m : ℝ) * ((m : ℝ) - 1 + a) * p.coeff s)) x =
      evalEuclidean (MvPolynomial.monomial (s₁ - Finsupp.single (Fin.last N) 1)
        (p.coeff s * (m : ℝ) * (s₁ (Fin.last N) : ℝ))) x +
      a / x (Fin.last N) * evalEuclidean (MvPolynomial.monomial s₁ (p.coeff s * (m : ℝ))) x
    rw [hs2, hs1_last, hscale s₂ ((m : ℝ) * ((m : ℝ) - 1 + a) * p.coeff s),
      hscale s₂ (p.coeff s * (m : ℝ) * ((m - 1 : ℕ) : ℝ)), hscale s₁, heval1,
      Nat.cast_sub (by omega : 1 ≤ m)]
    field_simp [hx]; ring

private def ckCoeff (a : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ∏ j ∈ Finset.range k, ((2 * (j + 1) : ℝ) * ((2 * (j + 1) : ℝ) - 1 + a))

private lemma ckCoeff_succ_mul {a : ℝ} (ha : -1 < a) (k : ℕ) :
    ckCoeff a (k + 1) * ((2 * (k + 1) : ℝ) * ((2 * (k + 1) : ℝ) - 1 + a)) = -ckCoeff a k := by
  have hfac : (2 * (k + 1) : ℝ) * ((2 * (k + 1) : ℝ) - 1 + a) ≠ 0 :=
    (mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  simp only [ckCoeff, Finset.prod_range_succ, pow_succ]
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hfac, mul_neg_one, neg_div]

/-- Canonical Cauchy–Kovalevskaya $L_a$-harmonic polynomial extension of
`q : MvPolynomial (Fin N) ℝ` to `MvPolynomial (Fin (N + 1)) ℝ`. -/
@[expose] def laHarmonicExt (a : ℝ) (q : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ k ∈ Finset.range (q.totalDegree / 2 + 1),
    ((-1 : ℝ) ^ k /
      (∏ j ∈ Finset.range k, ((2 * (j + 1) : ℝ) * ((2 * (j + 1) : ℝ) - 1 + a)))) •
    (MvPolynomial.rename Fin.castSucc ((polyLaplacian^[k]) q) *
      (MvPolynomial.X (Fin.last N)) ^ (2 * k))

theorem laHarmonicExt_def (a : ℝ) (q : MvPolynomial (Fin N) ℝ) :
    laHarmonicExt a q =
      ∑ k ∈ Finset.range (q.totalDegree / 2 + 1),
        ((-1 : ℝ) ^ k /
          (∏ j ∈ Finset.range k, ((2 * (j + 1) : ℝ) * ((2 * (j + 1) : ℝ) - 1 + a)))) •
        (MvPolynomial.rename Fin.castSucc ((polyLaplacian^[k]) q) *
          (MvPolynomial.X (Fin.last N)) ^ (2 * k)) := rfl

/-- The Cauchy–Kovalevskaya extension `laHarmonicExt a q` is vertically even. -/
theorem isVerticallyEvenPoly_laHarmonicExt (a : ℝ) (q : MvPolynomial (Fin N) ℝ) :
    IsVerticallyEvenPoly (laHarmonicExt a q) := by
  rw [laHarmonicExt_def]
  exact isVerticallyEvenPoly_sum _ _ fun k _ ↦
    ((isVerticallyEvenPoly_rename_castSucc _).mul
      (isVerticallyEvenPoly_X_last_pow_two_mul k)).smul _

/-- Restricting `laHarmonicExt a q` to `X (Fin.last N) = 0` recovers `q`. -/
@[simp, grind =]
theorem restrictHorizontalPoly_laHarmonicExt (a : ℝ) (q : MvPolynomial (Fin N) ℝ) :
    restrictHorizontalPoly (laHarmonicExt a q) = q := by
  rw [laHarmonicExt_def, map_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (q.totalDegree / 2),
      restrictHorizontalPoly
        (((-1 : ℝ) ^ (k + 1) /
          (∏ j ∈ Finset.range (k + 1), ((2 * (j + 1) : ℝ) * ((2 * (j + 1) : ℝ) - 1 + a)))) •
          (MvPolynomial.rename Fin.castSucc ((polyLaplacian^[k + 1]) q) *
            MvPolynomial.X (Fin.last N) ^ (2 * (k + 1)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [map_smul, map_mul, map_pow, zero_pow (by omega : 2 * (k + 1) ≠ 0)]
  rw [hrest, zero_add]; simp

/-- For `-1 < a`, `laHarmonicExt a q` is annihilated by `laPolyOp a`. -/
@[simp]
theorem laPolyOp_laHarmonicExt {a : ℝ} (ha : -1 < a) (q : MvPolynomial (Fin N) ℝ) :
    laPolyOp a (laHarmonicExt a q) = 0 := by
  set M := q.totalDegree / 2
  let T : ℕ → MvPolynomial (Fin (N + 1)) ℝ := fun k ↦
    ckCoeff a k • (MvPolynomial.rename Fin.castSucc ((polyLaplacian^[k]) q) *
      MvPolynomial.X (Fin.last N) ^ (2 * k))
  change laPolyOp a (∑ k ∈ Finset.range (M + 1), T k) = 0
  rw [laPolyOp_eq_add_vertical, LinearMap.add_apply, map_sum, map_sum,
    Finset.sum_range_succ, Finset.sum_range_succ']
  have hT0 : laVerticalPolyOp a (T 0) = 0 := by
    have h0 := laVerticalPolyOp_rename_mul_X_last_pow a q 0
    simp only [pow_zero, mul_one, show ¬(2 ≤ 0) by omega, ↓reduceIte] at h0; simp [T, h0]
  have htop : polyHorizontalLaplacian (T M) = 0 := by
    simp only [T, map_smul, polyHorizontalLaplacian_mul_X_last_pow,
      polyHorizontalLaplacian_rename_castSucc]
    rw [← Function.iterate_succ_apply' polyLaplacian M q,
      polyLaplacian_iterate_eq_zero_of_lt (by omega : q.totalDegree < 2 * (M + 1)),
      map_zero, zero_mul, smul_zero]
  have hcancel : ∀ k ∈ Finset.range M,
      laVerticalPolyOp a (T (k + 1)) = -polyHorizontalLaplacian (T k) := fun k _ ↦ by
    simp only [T, map_smul, laVerticalPolyOp_rename_mul_X_last_pow,
      polyHorizontalLaplacian_mul_X_last_pow, polyHorizontalLaplacian_rename_castSucc]
    rw [ite_eq_left (by omega : 2 ≤ 2 * (k + 1)), smul_smul,
      show ((2 * (k + 1) : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) by push_cast; ring,
      show 2 * (k + 1) - 2 = 2 * k by omega, ckCoeff_succ_mul ha k, neg_smul,
      ← Function.iterate_succ_apply' polyLaplacian k q]
  rw [hT0, add_zero, htop, add_zero, Finset.sum_congr rfl hcancel, Finset.sum_neg_distrib,
    add_neg_cancel]

/-- **Uniqueness of the Cauchy–Kovalevskaya $L_a$-harmonic extension**: for `-1 < a`, any
vertically even polynomial annihilated by `laPolyOp a` equals `laHarmonicExt a` of its horizontal
restriction. -/
theorem eq_laHarmonicExt_of_laPolyOp_eq_zero {a : ℝ} (ha : -1 < a)
    {p : MvPolynomial (Fin (N + 1)) ℝ}
    (hp_even : IsVerticallyEvenPoly p) (hp_la : laPolyOp a p = 0) :
    p = laHarmonicExt a (restrictHorizontalPoly p) := by
  set q := restrictHorizontalPoly p
  set r := p - laHarmonicExt a q
  suffices hr : r = 0 from sub_eq_zero.mp hr
  have hr_even : IsVerticallyEvenPoly r := hp_even.sub (isVerticallyEvenPoly_laHarmonicExt a q)
  have hr_la : laPolyOp a r = 0 := by rw [map_sub, hp_la, laPolyOp_laHarmonicExt ha q, sub_self]
  have hr_rest : restrictHorizontalPoly r = 0 := by
    rw [map_sub, restrictHorizontalPoly_laHarmonicExt, sub_self]
  have hcoeff : ∀ m : ℕ, ∀ s : Fin (N + 1) →₀ ℕ, s (Fin.last N) = m → r.coeff s = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s hs
      by_cases hm0 : m = 0
      · let s' : Fin N →₀ ℕ := s.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn
        have hmap : s'.mapDomain Fin.castSucc = s := by
          ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [hs.trans hm0, Finsupp.mapDomain_of_notMem_range s' (Fin.last N)
              notMem_range_castSucc_last]
          · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective N) s' i,
              Finsupp.comapDomain_apply]
        rw [← hmap, ← coeff_restrictHorizontalPoly, hr_rest, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
      · rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
        · set t : Fin (N + 1) →₀ ℕ := s - 2 • Finsupp.single (Fin.last N) 1
          have hts : t + 2 • Finsupp.single (Fin.last N) 1 = s := by
            ext j; refine Fin.lastCases (by simp [t]; omega) (fun _ ↦ by simp [t]) j
          have ht_last : t (Fin.last N) = m - 2 := by simp [t, hs]
          have hEq := congrArg (fun f : MvPolynomial (Fin (N + 1)) ℝ ↦ f.coeff t) hr_la
          rw [coeff_laPolyOp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hts] at hEq
          have hhoriz : (polyHorizontalLaplacian r).coeff t = 0 := by
            rw [polyHorizontalLaplacian_apply, MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
            let u := t + Finsupp.single i.castSucc 1 + Finsupp.single i.castSucc 1
            have hls : u (Fin.last N) = m - 2 := by simp [u, ht_last, (Fin.castSucc_ne_last i).symm]
            change r.coeff u * _ * _ = 0
            rw [ih (m - 2) (by omega) u hls]; ring
          rw [hhoriz, zero_add] at hEq
          have hfac : ((t (Fin.last N) + 2 : ℝ) * ((t (Fin.last N) + 1 : ℝ) + a)) ≠ 0 :=
            (mul_pos (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) (t (Fin.last N))])).ne'
          exact (mul_eq_zero.mp hEq).resolve_left hfac
        · by_contra hne
          have heven := (isVerticallyEvenPoly_iff_even_last r).mp hr_even s
            (MvPolynomial.mem_support_iff.mpr hne)
          rw [hs] at heven; exact (Nat.not_even_iff_odd.mpr hodd) heven
  ext s; exact hcoeff (s (Fin.last N)) s rfl

/-- The Cauchy–Kovalevskaya extension `laHarmonicExt a q` has the same `totalDegree` as `q`. -/
@[simp, grind =]
theorem totalDegree_laHarmonicExt (a : ℝ) (q : MvPolynomial (Fin N) ℝ) :
    (laHarmonicExt a q).totalDegree = q.totalDegree := by
  apply le_antisymm
  · rw [laHarmonicExt_def]
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    by_cases hlt : q.totalDegree < 2 * k
    · rw [polyLaplacian_iterate_eq_zero_of_lt hlt, map_zero, zero_mul,
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.rename Fin.castSucc ((polyLaplacian^[k]) q)).totalDegree ≤
          q.totalDegree - 2 * k :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_polyLaplacian_iterate_le q k)
      have h2 := MvPolynomial.totalDegree_X_pow (R := ℝ) (Fin.last N) (2 * k)
      omega
  · simpa only [restrictHorizontalPoly_laHarmonicExt] using
      totalDegree_restrictHorizontalPoly_le (laHarmonicExt a q)

/-- Explicit formula for the Cauchy–Kovalevskaya `L_a`-harmonic extension of a quadratic
polynomial (`q.totalDegree ≤ 2`). -/
theorem laHarmonicExt_of_totalDegree_le_two (a : ℝ) {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2) :
    laHarmonicExt a q =
      MvPolynomial.rename Fin.castSucc q -
        (1 / (2 * (1 + a))) •
          (MvPolynomial.rename Fin.castSucc (polyLaplacian q) *
            MvPolynomial.X (Fin.last N) ^ 2) := by
  rw [laHarmonicExt_def]
  rcases Nat.lt_or_eq_of_le (show q.totalDegree / 2 ≤ 1 by omega) with h0 | h1
  · have hdiv0 : q.totalDegree / 2 = 0 := by omega
    have hlap0 : polyLaplacian q = 0 := polyLaplacian_eq_zero_of_totalDegree_lt_two (by omega)
    rw [hdiv0, Finset.sum_range_one]; simp [hlap0]
  · rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, div_one, one_smul,
      Function.iterate_zero, id_eq, mul_zero, mul_one, pow_one, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, zero_add, Function.iterate_one]
    rw [show (-1 : ℝ) / (2 * (2 - 1 + a)) = -(1 / (2 * (1 + a))) by ring, neg_smul,
      ← sub_eq_add_neg]

end AlgebraicOperators

section QuadraticConvexity
variable {N : ℕ}

/-- Second directional derivative of a quadratic polynomial `q` along `e'`, equal to
`2 * evalEuclidean (q.homogeneousComponent 2) e'`. -/
@[expose] def quadSecondDirDeriv (q : MvPolynomial (Fin N) ℝ)
    (e' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  2 * evalEuclidean (q.homogeneousComponent 2) e'

theorem quadSecondDirDeriv_def (q : MvPolynomial (Fin N) ℝ) (e' : EuclideanSpace ℝ (Fin N)) :
    quadSecondDirDeriv q e' = 2 * evalEuclidean (q.homogeneousComponent 2) e' := rfl

@[simp, grind =] theorem quadSecondDirDeriv_zero_right (q : MvPolynomial (Fin N) ℝ) :
    quadSecondDirDeriv q 0 = 0 := by
  have h := evalEuclidean_smul_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 q) 0 0
  rw [zero_smul, zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h
  rw [quadSecondDirDeriv_def, h, mul_zero]

@[simp, grind =] theorem quadSecondDirDeriv_smul_right (q : MvPolynomial (Fin N) ℝ) (t : ℝ)
    (e' : EuclideanSpace ℝ (Fin N)) :
    quadSecondDirDeriv q (t • e') = t ^ 2 * quadSecondDirDeriv q e' := by
  rw [quadSecondDirDeriv_def, evalEuclidean_smul_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 q), quadSecondDirDeriv_def]; ring

@[simp, grind =] theorem quadSecondDirDeriv_neg_right (q : MvPolynomial (Fin N) ℝ)
    (e' : EuclideanSpace ℝ (Fin N)) :
    quadSecondDirDeriv q (-e') = quadSecondDirDeriv q e' := by
  simpa using quadSecondDirDeriv_smul_right q (-1) e'

private lemma continuous_quadSecondDirDeriv (q : MvPolynomial (Fin N) ℝ) :
    Continuous (quadSecondDirDeriv q) :=
  continuous_const.mul (continuous_evalEuclidean (q.homogeneousComponent 2))

private lemma eq_sum_homogeneousComponent_two {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2) :
    q = q.homogeneousComponent 0 + q.homogeneousComponent 1 + q.homogeneousComponent 2 := by
  have hsub : Finset.range (q.totalDegree + 1) ⊆ Finset.range 3 := Finset.range_mono (by omega)
  have hsum : ∑ k ∈ Finset.range 3, q.homogeneousComponent k = q := by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    exact (Finset.sum_subset hsub fun k _ hk ↦
      MvPolynomial.homogeneousComponent_eq_zero k q (by simp at hk; omega)).symm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  exact hsum.symm

/-- Exact quadratic Taylor expansion of a polynomial of `totalDegree ≤ 2` along
`t ↦ x' + t • e'`. -/
theorem evalEuclidean_add_smul_of_totalDegree_le_two {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2) (x' e' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    evalEuclidean q (x' + t • e') =
      evalEuclidean q x' +
        t * ((evalEuclidean q (x' + e') - evalEuclidean q (x' - e')) / 2) +
        t ^ 2 * evalEuclidean (q.homogeneousComponent 2) e' := by
  let P := polyAlongLine x' e' q
  have hPdeg : P.natDegree < 3 := Nat.lt_succ_of_le ((natDegree_polyAlongLine_le x' e' q).trans hq)
  have hPpoly : ∀ τ : ℝ, evalEuclidean q (x' + τ • e') =
      P.coeff 0 + τ * P.coeff 1 + τ ^ 2 * P.coeff 2 := fun τ ↦ by
    rw [← eval_polyAlongLine, Polynomial.eval_eq_sum_range' hPdeg,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have h0 : P.coeff 0 = evalEuclidean q x' := by simpa using (hPpoly 0).symm
  have h1 : P.coeff 1 = (evalEuclidean q (x' + e') - evalEuclidean q (x' - e')) / 2 := by
    have hp1 := hPpoly 1; have hm1 := hPpoly (-1)
    rw [one_smul] at hp1; rw [neg_one_smul, ← sub_eq_add_neg] at hm1; linarith
  have h2 : P.coeff 2 = evalEuclidean (q.homogeneousComponent 2) e' := by
    let P₂ := polyAlongLine x' e' (q.homogeneousComponent 2)
    have hP₂_deg : P₂.natDegree < 3 := Nat.lt_succ_of_le <|
      (natDegree_polyAlongLine_le x' e' _).trans
        (MvPolynomial.homogeneousComponent_isHomogeneous 2 q).totalDegree_le
    have hP_eq : P.coeff 2 = P₂.coeff 2 := by
      have hdecomp : P = polyAlongLine x' e' (q.homogeneousComponent 0) +
          polyAlongLine x' e' (q.homogeneousComponent 1) + P₂ := by
        dsimp only [P, P₂]; conv_lhs => rw [eq_sum_homogeneousComponent_two hq]
        rw [map_add, map_add]
      have hd0 : (polyAlongLine x' e' (q.homogeneousComponent 0)).natDegree < 2 :=
        lt_of_le_of_lt ((natDegree_polyAlongLine_le x' e' _).trans
          (MvPolynomial.homogeneousComponent_isHomogeneous 0 q).totalDegree_le) (by norm_num)
      have hd1 : (polyAlongLine x' e' (q.homogeneousComponent 1)).natDegree < 2 :=
        lt_of_le_of_lt ((natDegree_polyAlongLine_le x' e' _).trans
          (MvPolynomial.homogeneousComponent_isHomogeneous 1 q).totalDegree_le) (by norm_num)
      rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt hd0,
        Polynomial.coeff_eq_zero_of_natDegree_lt hd1, zero_add, zero_add]
    have hlim1 : Tendsto (fun τ : ℝ ↦ evalEuclidean (q.homogeneousComponent 2) (x' + τ • e') /
        τ ^ 2) atTop (𝓝 (P₂.coeff 2)) := by
      let R : Polynomial ℝ := P₂ - Polynomial.C (P₂.coeff 2) * Polynomial.X ^ 2
      have hRdeg : R.degree < (Polynomial.X ^ 2 : Polynomial ℝ).degree := by
        rw [Polynomial.degree_X_pow]
        by_cases hR0 : R = 0
        · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 2
        · refine lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
          have hRle : R.natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (Nat.le_of_lt_succ hP₂_deg)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          exact hRle.lt_of_ne fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hR0
            (by rw [Polynomial.leadingCoeff, heq]; simp [R])
      have hadd := (Polynomial.div_tendsto_atTop_zero_of_degree_lt hRdeg).add
        (tendsto_const_nhds (x := P₂.coeff 2))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with τ hτ
      have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, P₂, eval_polyAlongLine]
      field_simp [hτ2]; ring
    have hlim2 : Tendsto (fun τ : ℝ ↦ evalEuclidean (q.homogeneousComponent 2) (x' + τ • e') /
        τ ^ 2) atTop (𝓝 (evalEuclidean (q.homogeneousComponent 2) e')) := by
      have hinv : Tendsto (fun τ : ℝ ↦ τ⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
      have h0x : Tendsto (fun τ : ℝ ↦ τ⁻¹ • x') atTop (𝓝 0) := by
        simpa only [zero_smul] using hinv.smul_const x'
      have harg : Tendsto (fun τ : ℝ ↦ τ⁻¹ • x' + e') atTop (𝓝 e') := by
        simpa only [zero_add] using h0x.add (tendsto_const_nhds (x := e'))
      refine (((continuous_evalEuclidean (q.homogeneousComponent 2)).tendsto e').comp harg).congr'
        ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
      dsimp only [Function.comp_def]
      rw [show x' + τ • e' = τ • (τ⁻¹ • x' + e') by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul],
        evalEuclidean_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous 2 q),
        mul_div_cancel_left₀ _ hτ2]
    rw [hP_eq, tendsto_nhds_unique hlim1 hlim2]
  rw [hPpoly t, h0, h1, h2]

/-- Exact second-difference identity for polynomials of `totalDegree ≤ 2`. -/
theorem evalEuclidean_second_diff_of_totalDegree_le_two {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2) (x' e' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    evalEuclidean q (x' + t • e') + evalEuclidean q (x' - t • e') - 2 * evalEuclidean q x' =
      t ^ 2 * quadSecondDirDeriv q e' := by
  have hp := evalEuclidean_add_smul_of_totalDegree_le_two hq x' e' t
  have hm := evalEuclidean_add_smul_of_totalDegree_le_two hq x' e' (-t)
  rw [neg_smul, ← sub_eq_add_neg] at hm; rw [hp, hm, quadSecondDirDeriv_def]; ring

/-- **Weak convexity**: a quadratic polynomial eventually nonnegative at infinity has nonnegative
second directional derivative in every direction. -/
theorem quadSecondDirDeriv_nonneg_of_eventually_nonneg {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2)
    (hnonneg : ∀ᶠ x' in Filter.comap norm atTop, 0 ≤ evalEuclidean q x')
    (e' : EuclideanSpace ℝ (Fin N)) : 0 ≤ quadSecondDirDeriv q e' := by
  by_cases he' : e' = 0
  · subst he'; simp
  · by_contra hneg; push Not at hneg
    have hp := (tendsto_add_smul_comap_norm_atTop 0 he').eventually hnonneg
    have hm := (tendsto_add_smul_comap_norm_atTop 0 (neg_ne_zero.mpr he')).eventually hnonneg
    have hbig : ∀ᶠ t : ℝ in atTop,
        2 * |evalEuclidean q 0| < t ^ 2 * (-quadSecondDirDeriv q e') :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const
        (neg_pos.mpr hneg)).eventually_gt_atTop _
    obtain ⟨t, htp, htm, htbig⟩ := (hp.and (hm.and hbig)).exists
    have hdiff := evalEuclidean_second_diff_of_totalDegree_le_two hq 0 e' t
    rw [smul_neg, ← sub_eq_add_neg] at htm
    linarith [le_abs_self (evalEuclidean q 0)]

/-- **Weak convexity**: a quadratic polynomial eventually nonnegative at infinity is convex on
`EuclideanSpace ℝ (Fin N)`. -/
theorem convexOn_evalEuclidean_of_eventually_nonneg {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2)
    (hnonneg : ∀ᶠ x' in Filter.comap norm atTop, 0 ≤ evalEuclidean q x') :
    ConvexOn ℝ Set.univ (evalEuclidean q) := by
  refine ⟨convex_univ, fun x' _ y' _ a b ha hb hab ↦ ?_⟩
  rw [show a • x' + b • y' = x' + b • (y' - x') by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel]
  have h0 := evalEuclidean_add_smul_of_totalDegree_le_two hq x' (y' - x') b
  have h1 := evalEuclidean_add_smul_of_totalDegree_le_two hq x' (y' - x') 1
  simp only [one_smul, add_sub_cancel, one_mul, one_pow] at h1
  rw [add_sub_cancel] at h0
  have hlin : (evalEuclidean q y' - evalEuclidean q (x' - (y' - x'))) / 2 =
      evalEuclidean q y' - evalEuclidean q x' -
        evalEuclidean (q.homogeneousComponent 2) (y' - x') := by linarith
  rw [hlin] at h0
  have hsec := quadSecondDirDeriv_nonneg_of_eventually_nonneg hq hnonneg (y' - x')
  rw [quadSecondDirDeriv_def] at hsec
  have hcomb : a * evalEuclidean q x' + b * evalEuclidean q y' -
      evalEuclidean q (x' + b • (y' - x')) =
      a * b * evalEuclidean (q.homogeneousComponent 2) (y' - x') := by
    rw [h0, show a = 1 - b by linarith]; ring
  simp only [smul_eq_mul]
  linarith [mul_nonneg (mul_nonneg ha hb) (by linarith :
    0 ≤ evalEuclidean (q.homogeneousComponent 2) (y' - x'))]

/-- **Strict convexity**: a quadratic polynomial eventually nonnegative at infinity that attains a
negative value has strictly positive second directional derivative in every nonzero direction. -/
theorem quadSecondDirDeriv_pos_of_eventually_nonneg_of_exists_neg {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2)
    (hnonneg : ∀ᶠ x' in Filter.comap norm atTop, 0 ≤ evalEuclidean q x')
    (hneg_pt : ∃ x₀', evalEuclidean q x₀' < 0)
    {e' : EuclideanSpace ℝ (Fin N)} (he' : e' ≠ 0) : 0 < quadSecondDirDeriv q e' := by
  rcases (quadSecondDirDeriv_nonneg_of_eventually_nonneg hq hnonneg e').lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    obtain ⟨x₀', hx₀⟩ := hneg_pt
    have hp := (tendsto_add_smul_comap_norm_atTop x₀' he').eventually hnonneg
    have hm := (tendsto_add_smul_comap_norm_atTop x₀' (neg_ne_zero.mpr he')).eventually hnonneg
    obtain ⟨t, htp, htm⟩ := (hp.and hm).exists
    rw [smul_neg, ← sub_eq_add_neg] at htm
    have hdiff := evalEuclidean_second_diff_of_totalDegree_le_two hq x₀' e' t
    rw [← hzero, mul_zero] at hdiff; linarith

/-- Uniform positive lower bound on `quadSecondDirDeriv q` over the unit sphere. -/
theorem exists_pos_le_quadSecondDirDeriv_on_sphere {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2)
    (hnonneg : ∀ᶠ x' in Filter.comap norm atTop, 0 ≤ evalEuclidean q x')
    (hneg_pt : ∃ x₀', evalEuclidean q x₀' < 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ e' : EuclideanSpace ℝ (Fin N), ‖e'‖ = 1 → c₀ ≤ quadSecondDirDeriv q e' := by
  by_cases hS : (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1).Nonempty
  · obtain ⟨e₀, he₀_mem, he₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).exists_isMinOn hS
        (continuous_quadSecondDirDeriv q).continuousOn
    have he₀_norm : ‖e₀‖ = 1 := by simpa [Metric.mem_sphere] using he₀_mem
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
    exact ⟨quadSecondDirDeriv q e₀,
      quadSecondDirDeriv_pos_of_eventually_nonneg_of_exists_neg hq hnonneg hneg_pt he₀_ne,
      fun e' he' ↦ he₀_min (by simpa [Metric.mem_sphere] using he')⟩
  · exact ⟨1, zero_lt_one, fun e' he' ↦
      False.elim (hS ⟨e', by simpa [Metric.mem_sphere] using he'⟩)⟩

/-- **Coercivity**: a quadratic polynomial eventually nonnegative at infinity that attains a
negative value diverges to `+∞` as `‖x'‖ → ∞`. -/
theorem tendsto_evalEuclidean_atTop_of_eventually_nonneg_of_exists_neg {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2)
    (hnonneg : ∀ᶠ x' in Filter.comap norm atTop, 0 ≤ evalEuclidean q x')
    (hneg_pt : ∃ x₀', evalEuclidean q x₀' < 0) :
    Tendsto (evalEuclidean q) (Filter.comap norm atTop) atTop := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_pos_le_quadSecondDirDeriv_on_sphere hq hnonneg hneg_pt
  set r := q.homogeneousComponent 0 + q.homogeneousComponent 1
  have hr_deg : r.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      (((MvPolynomial.homogeneousComponent_isHomogeneous 0 q).totalDegree_le).trans (Nat.zero_le 1))
      (MvPolynomial.homogeneousComponent_isHomogeneous 1 q).totalDegree_le)
  obtain ⟨C, hC, hr_bound⟩ := (hasGrowthOfOrder_evalEuclidean r).mono hr_deg
  have hlower : ∀ x' : EuclideanSpace ℝ (Fin N),
      (c₀ / 2) * ‖x'‖ ^ 2 - (C + 1) * (1 + ‖x'‖) ≤ evalEuclidean q x' := fun x' ↦ by
    have hq_split : evalEuclidean q x' =
        evalEuclidean r x' + evalEuclidean (q.homogeneousComponent 2) x' := by
      conv_lhs => rw [eq_sum_homogeneousComponent_two hq]
      rw [evalEuclidean_add]
    have hquad_ge : (c₀ / 2) * ‖x'‖ ^ 2 ≤ evalEuclidean (q.homogeneousComponent 2) x' := by
      by_cases hx' : x' = 0
      · subst hx'
        have h0 := quadSecondDirDeriv_zero_right q
        rw [quadSecondDirDeriv_def] at h0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]; linarith
      · have hn : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
        have hu : ‖‖x'‖⁻¹ • x'‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
        have hsec : c₀ * ‖x'‖ ^ 2 ≤ quadSecondDirDeriv q x' := by
          conv_rhs => rw [show x' = ‖x'‖ • (‖x'‖⁻¹ • x') by
            simp [smul_smul, mul_inv_cancel₀ hn.ne']]
          rw [quadSecondDirDeriv_smul_right, mul_comm]
          exact mul_le_mul_of_nonneg_left (hbound _ hu) (sq_nonneg _)
        rw [quadSecondDirDeriv_def] at hsec; linarith
    have hr_abs := hr_bound x'; rw [pow_one] at hr_abs
    have hC1 : C * (1 + ‖x'‖) ≤ (C + 1) * (1 + ‖x'‖) :=
      mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    linarith [(abs_le.mp hr_abs).1]
  have hscalar : Tendsto (fun t : ℝ ↦ (c₀ / 2) * t ^ 2 - (C + 1) * (1 + t)) atTop atTop := by
    rw [show (fun t : ℝ ↦ (c₀ / 2) * t ^ 2 - (C + 1) * (1 + t)) =
        fun t : ℝ ↦ t * ((c₀ / 2) * t - (C + 1)) - (C + 1) by ext t; ring]
    have hlin : Tendsto (fun t : ℝ ↦ (c₀ / 2) * t - (C + 1)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity : 0 < c₀ / 2)).atTop_add tendsto_const_nhds
    exact (tendsto_id.atTop_mul_atTop₀ hlin).atTop_add tendsto_const_nhds
  exact Filter.tendsto_atTop_mono hlower (hscalar.comp tendsto_comap)

private lemma hasDerivAt_evalEuclidean_line (r : MvPolynomial (Fin N) ℝ)
    (x' : EuclideanSpace ℝ (Fin N)) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ evalEuclidean r (x' + τ • EuclideanSpace.single i 1))
      (evalEuclidean (MvPolynomial.pderiv i r) (x' + t • EuclideanSpace.single i 1)) t := by
  have hg : HasDerivAt (fun τ : ℝ ↦ x' + τ • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x'
  have hc := ((differentiable_evalEuclidean r
    (x' + t • EuclideanSpace.single i 1)).hasFDerivAt).comp_hasDerivAt t hg
  rwa [← partialDeriv_apply, partialDeriv_evalEuclidean] at hc

private lemma evalEuclidean_polyLaplacian_of_totalDegree_le_two {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ 2) (x' : EuclideanSpace ℝ (Fin N)) :
    evalEuclidean (polyLaplacian q) x' =
      ∑ i : Fin N, quadSecondDirDeriv q (EuclideanSpace.single i 1) := by
  rw [polyLaplacian_apply, evalEuclidean_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e_i : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  have h2 : deriv (deriv (fun τ : ℝ ↦ evalEuclidean q (x' + τ • e_i))) 0 =
      evalEuclidean (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) x' := by
    rw [show deriv (fun τ : ℝ ↦ evalEuclidean q (x' + τ • e_i)) =
        fun t : ℝ ↦ evalEuclidean (MvPolynomial.pderiv i q) (x' + t • e_i) from
          funext fun t ↦ (hasDerivAt_evalEuclidean_line q x' i t).deriv]
    simpa using (hasDerivAt_evalEuclidean_line (MvPolynomial.pderiv i q) x' i 0).deriv
  set L := (evalEuclidean q (x' + e_i) - evalEuclidean q (x' - e_i)) / 2
  set Q := evalEuclidean (q.homogeneousComponent 2) e_i
  have hd1 : deriv (fun τ : ℝ ↦ evalEuclidean q (x' + τ • e_i)) =
      fun t : ℝ ↦ L + 2 * t * Q := funext fun t ↦ by
    rw [show (fun τ : ℝ ↦ evalEuclidean q (x' + τ • e_i)) =
        fun τ : ℝ ↦ evalEuclidean q x' + τ * L + (τ * τ) * Q from
          funext fun τ ↦ by
            simpa only [sq] using evalEuclidean_add_smul_of_totalDegree_le_two hq x' e_i τ]
    have hda : HasDerivAt (fun τ : ℝ ↦ evalEuclidean q x' + τ * L + (τ * τ) * Q)
        (0 + 1 * L + (1 * t + t * 1) * Q) t :=
      ((hasDerivAt_const t (evalEuclidean q x')).add ((hasDerivAt_id t).mul_const L)).add
        (((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const Q)
    rw [hda.deriv]; ring
  have hd2 : deriv (deriv (fun τ : ℝ ↦ evalEuclidean q (x' + τ • e_i))) 0 =
      quadSecondDirDeriv q e_i := by
    rw [hd1, quadSecondDirDeriv_def]
    have hda : HasDerivAt (fun t : ℝ ↦ L + 2 * t * Q) (0 + 2 * 1 * Q) 0 :=
      (hasDerivAt_const 0 L).add (((hasDerivAt_id 0).const_mul 2).mul_const Q)
    rw [hda.deriv]; ring
  rw [← h2, hd2]

/-- **Vertical concavity of quadratic $L_a$-harmonic polynomials**: for `-1 < a`, if a vertically
even polynomial `p` of `totalDegree ≤ 2` satisfies `laPolyOp a p = 0` and its horizontal
restriction is eventually nonnegative at infinity, then `t ↦ evalEuclidean p (x', t)` is concave
on `ℝ` for every `x'`. -/
theorem concaveOn_vertical_of_laPolyOp_eq_zero {a : ℝ} (ha : -1 < a)
    {p : MvPolynomial (Fin (N + 1)) ℝ}
    (hp_deg : p.totalDegree ≤ 2) (hp_even : IsVerticallyEvenPoly p)
    (hp_la : laPolyOp a p = 0)
    (hnonneg : ∀ᶠ x' in Filter.comap norm atTop,
      0 ≤ evalEuclidean (restrictHorizontalPoly p) x')
    (x' : EuclideanSpace ℝ (Fin N)) :
    ConcaveOn ℝ Set.univ
      (fun t : ℝ ↦ evalEuclidean p ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm
        (Fin.lastCases t fun i ↦ x' i))) := by
  set q := restrictHorizontalPoly p
  have hq_deg : q.totalDegree ≤ 2 := (totalDegree_restrictHorizontalPoly_le p).trans hp_deg
  have hL_nonneg : 0 ≤ evalEuclidean (polyLaplacian q) x' := by
    rw [evalEuclidean_polyLaplacian_of_totalDegree_le_two hq_deg x']
    exact Finset.sum_nonneg fun i _ ↦
      quadSecondDirDeriv_nonneg_of_eventually_nonneg hq_deg hnonneg (EuclideanSpace.single i 1)
  have hα_nonneg : 0 ≤ evalEuclidean (polyLaplacian q) x' / (2 * (1 + a)) :=
    div_nonneg hL_nonneg (by linarith)
  have hformula : ∀ t : ℝ,
      evalEuclidean p ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases t fun i ↦ x' i)) =
        evalEuclidean q x' - (evalEuclidean (polyLaplacian q) x' / (2 * (1 + a))) * t ^ 2 := by
    intro t
    set pt : EuclideanSpace ℝ (Fin (N + 1)) :=
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases t fun i ↦ x' i)
    have hrename : ∀ r : MvPolynomial (Fin N) ℝ,
        evalEuclidean (MvPolynomial.rename Fin.castSucc r) pt = evalEuclidean r x' := fun r ↦ by
      simp [pt, evalEuclidean_def, MvPolynomial.eval_rename, Function.comp_def]
    rw [eq_laHarmonicExt_of_laPolyOp_eq_zero ha hp_even hp_la,
      laHarmonicExt_of_totalDegree_le_two a hq_deg, evalEuclidean_sub, evalEuclidean_smul,
      evalEuclidean_mul, evalEuclidean_pow, evalEuclidean_X, hrename, hrename,
      show pt (Fin.last N) = t by simp [pt]]
    ring
  refine ⟨convex_univ, fun t₁ _ t₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simp only [hformula, smul_eq_mul]
  set α := evalEuclidean (polyLaplacian q) x' / (2 * (1 + a))
  have hdiff : (evalEuclidean q x' - α * (c₁ * t₁ + c₂ * t₂) ^ 2) -
      (c₁ * (evalEuclidean q x' - α * t₁ ^ 2) + c₂ * (evalEuclidean q x' - α * t₂ ^ 2)) =
      α * c₁ * c₂ * (t₁ - t₂) ^ 2 := by rw [show c₁ = 1 - c₂ by linarith]; ring
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hα_nonneg hc₁) hc₂) (sq_nonneg (t₁ - t₂))]

end QuadraticConvexity

section PolynomialWitnesses
variable {N : ℕ}

/-- The Cauchy–Kovalevskaya $L_a$-harmonic extension of `1` is `1`. -/
@[simp]
theorem laHarmonicExt_one (a : ℝ) : laHarmonicExt a (1 : MvPolynomial (Fin N) ℝ) = 1 := by
  rw [laHarmonicExt_def, MvPolynomial.totalDegree_one]; simp

/-- The Cauchy–Kovalevskaya $L_a$-harmonic extension of `∑ i, X_i² - 1` for `-1 < a`. -/
theorem laHarmonicExt_sum_X_sq_sub_one {a : ℝ} (ha : -1 < a) :
    laHarmonicExt a ((∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) ^ 2) - 1) =
      (∑ i : Fin N, (MvPolynomial.X i.castSucc : MvPolynomial (Fin (N + 1)) ℝ) ^ 2) - 1 -
        ((N : ℝ) / (1 + a)) • (MvPolynomial.X (Fin.last N)) ^ 2 := by
  set q : MvPolynomial (Fin N) ℝ :=
    (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ) ^ 2) - 1
  have hq_deg : q.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ by simp) (by simp))
  have hlap : polyLaplacian q = MvPolynomial.C (2 * (N : ℝ)) := by
    have hsq : ∀ i : Fin N, polyLaplacian ((MvPolynomial.X i : MvPolynomial (Fin N) ℝ) ^ 2) =
        MvPolynomial.C 2 := fun i ↦ by
      rw [polyLaplacian_apply, Finset.sum_eq_single i]
      · rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one, ← two_mul,
          show (2 : MvPolynomial (Fin N) ℝ) = MvPolynomial.C 2 from
            (map_ofNat MvPolynomial.C 2).symm,
          MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
      · intro j _ hji
        rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm hji), zero_mul,
          mul_zero, add_zero, map_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [map_sub, map_sum, show polyLaplacian (1 : MvPolynomial (Fin N) ℝ) = 0 from
      polyLaplacian_C 1, sub_zero]
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← map_natCast MvPolynomial.C, ← map_mul, mul_comm (N : ℝ) 2]
  rw [laHarmonicExt_of_totalDegree_le_two a hq_deg, hlap]
  simp only [q, map_sub, map_sum, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.rename_C,
    MvPolynomial.C_mul', smul_smul]
  congr 1; congr 1
  have h1a : 1 + a ≠ 0 := by linarith
  field_simp [h1a]

/-- Positive witness: `X (Fin.last 1) ^ 2` in `MvPolynomial (Fin 2) ℝ` is vertically even. -/
private theorem isVerticallyEvenPoly_X_last_sq_witness :
    IsVerticallyEvenPoly ((MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℝ) ^ 2) :=
  isVerticallyEvenPoly_X_last_pow_two_mul 1

/-- Negative witness: `X (Fin.last 1)` in `MvPolynomial (Fin 2) ℝ` is not vertically even. -/
private theorem not_isVerticallyEvenPoly_X_last_witness :
    ¬ IsVerticallyEvenPoly (MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℝ) := by
  rw [isVerticallyEvenPoly_iff_even_last]; push Not
  exact ⟨Finsupp.single (Fin.last 1) 1, by simp [MvPolynomial.mem_support_iff, MvPolynomial.X],
    by simp⟩

end PolynomialWitnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
