module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import PaperLib.NumberTheory.LegendreSymbol.Stepanov
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Hyperplane-Fiber Propagation and Stepanov–Lang–Weil Double-Cover Bounds

This module formalizes the inductive slicing and Stepanov character-sum pillars of the Lang–Weil
hypersurface theory over finite fields:
1. **Coordinate-hyperplane and parallel-line propagation**: for an irreducible polynomial
   `f ∈ L[X_0, …, X_n]` of total degree `d ≥ 2`, every specialization `evalFirstCoord c f`
   (`X_0 ↦ c`) is nonzero of total degree `≤ d`, and slicing `L^(n+1)` across `X_0 = c` propagates
   lower-dimensional Lang–Weil bounds while preserving the leading `(d - 1)(d - 2)` constant. Dual
   slicing of `L^n` along parallel affine lines in direction `v ≠ 0` (`parallelLineEquiv`)
   propagates `1`-dimensional fiber-sum bounds with factor `q^(n - 1)`.
2. **Unconditional two-sided Stepanov–Lang–Weil bounds for double covers**: over finite fields `L`
   of odd characteristic (`ringChar L ≠ 2`), combining Stepanov's quadratic-character multiplicity
   bound with root/square-nonresidue decompositions yields `|(card C_f - q)| ≤ 4(d + 1)^(3/2)√q`
   for plane curves `y^2 = f(x)` (`C f.leadingCoeff⁻¹ * f` non-square), and slicing along a generic
   parallel-line direction where the top homogeneous form is nonvanishing yields
   `|(card V(X_0^2 - F) - q^n)| ≤ 4(d + 1)^(3/2) q^(n - 1/2)` for odd-degree double-cover
   hypersurfaces in every dimension `n ≥ 1`.

## Main declarations

- `MvPolynomial.evalFirstCoord`, `MvPolynomial.eval_C_finSuccEquiv`,
  `MvPolynomial.totalDegree_evalFirstCoord_le`,
  `MvPolynomial.evalFirstCoord_ne_zero_of_irreducible`,
  `MvPolynomial.abs_card_affineZero_sub_pow_le_of_evalFirstCoord`,
  `MvPolynomial.abs_card_affineZero_sub_pow_le_card_mul_of_evalFirstCoord`,
  `MvPolynomial.abs_card_affineZero_sub_pow_le_langWeil_step`,
  `MvPolynomial.abs_card_affineZero_sub_pow_le_langWeil_step_natPow`.
- `MvPolynomial.parallelLineEquiv`, `MvPolynomial.card_coordZeroHyperplane`,
  `MvPolynomial.abs_sum_sub_pow_le_of_parallelLine`.
- `Polynomial.abs_natCard_doubleCoverCurve_sub_card_le`,
  `Polynomial.abs_card_doubleCoverCurve_sub_card_le`,
  `MvPolynomial.doubleCoverHypersurface`,
  `MvPolynomial.isAbsolutelyIrreducible_doubleCoverHypersurface`,
  `MvPolynomial.natDegree_pos_and_not_isSquare_of_isAbsolutelyIrreducible_doubleCover`,
  `MvPolynomial.abs_natCard_doubleCoverCurve_sub_card_le_of_isAbsolutelyIrreducible`,
  `MvPolynomial.abs_natCard_doubleCoverHypersurface_sub_pow_le`,
  `MvPolynomial.abs_card_doubleCoverHypersurface_sub_pow_le`.
-/

public section

open MvPolynomial

/-! ### 1. Lang–Weil coordinate-hyperplane and parallel-line propagation -/

namespace MvPolynomial

section HyperplaneFiberPropagation

/-- Coordinate-hyperplane specialization `R[X_0, …, X_n] →ₐ[R] R[Y_0, …, Y_{n-1}]` evaluating the
first coordinate `X_0` at `c : R` and sending `X_{j+1} ↦ Y_j`. -/
@[expose] noncomputable def evalFirstCoord {R : Type*} [CommSemiring R] {n : ℕ} (c : R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Fin.cons (C c) X)

/-- Unfolding formula for `MvPolynomial.evalFirstCoord`. -/
theorem evalFirstCoord_def {R : Type*} [CommSemiring R] {n : ℕ} (c : R) :
    evalFirstCoord (n := n) c = aeval (Fin.cons (C c) X) := rfl

/-- `evalFirstCoord c` sends the first indeterminate `X 0` to the constant polynomial `C c`. -/
@[simp, grind =]
theorem evalFirstCoord_X_zero {R : Type*} [CommSemiring R] {n : ℕ} (c : R) :
    evalFirstCoord (n := n) c (X 0) = C c := by
  simp [evalFirstCoord_def]

/-- `evalFirstCoord c` shifts every subsequent indeterminate `X j.succ` to `X j`. -/
@[simp, grind =]
theorem evalFirstCoord_X_succ {R : Type*} [CommSemiring R] {n : ℕ} (c : R) (j : Fin n) :
    evalFirstCoord c (X j.succ) = X j := by
  simp [evalFirstCoord_def]

/-- Pointwise evaluation of `evalFirstCoord c f` at `y` equals evaluating `f` at `Fin.cons c y`. -/
@[simp, grind =]
theorem eval_evalFirstCoord {R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    (f : MvPolynomial (Fin (n + 1)) R) (y : Fin n → R) :
    eval y (evalFirstCoord c f) = eval (Fin.cons c y) f := by
  have hcomp : (eval y).comp (evalFirstCoord (n := n) c).toRingHom = eval (Fin.cons c y) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ ?_)
    refine Fin.cases ?_ ?_ i <;> simp
  exact DFunLike.congr_fun hcomp f

/-- Algebra evaluation of `evalFirstCoord c f` at `y` equals evaluating `f` at
`Fin.cons (algebraMap R S c) y`. -/
@[simp, grind =]
theorem aeval_evalFirstCoord {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {n : ℕ}
    (c : R) (f : MvPolynomial (Fin (n + 1)) R) (y : Fin n → S) :
    aeval y (evalFirstCoord c f) = aeval (Fin.cons (algebraMap R S c) y) f := by
  have hcomp : (aeval y).comp (evalFirstCoord (n := n) c) =
      aeval (Fin.cons (algebraMap R S c) y) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  exact DFunLike.congr_fun hcomp f

/-- `evalFirstCoord c f` agrees with evaluating `finSuccEquiv R n f` at `C c` in
`(R[Y_0, …])[T]`. -/
theorem eval_C_finSuccEquiv {R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    (finSuccEquiv R n f).eval (C c) = evalFirstCoord c f := by
  have hcomp : (Polynomial.evalRingHom (C c : MvPolynomial (Fin n) R)).comp
      (finSuccEquiv R n).toRingHom = (evalFirstCoord (n := n) c).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · change ((finSuccEquiv R n) (C r)).eval (C c) = evalFirstCoord c (C r)
      rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval_C,
        evalFirstCoord_def, aeval_C, algebraMap_eq]
    · refine Fin.cases ?_ ?_ i
      · change ((finSuccEquiv R n) (X 0)).eval (C c) = evalFirstCoord c (X 0)
        rw [finSuccEquiv_X_zero, Polynomial.eval_X, evalFirstCoord_X_zero]
      · intro j
        change ((finSuccEquiv R n) (X j.succ)).eval (C c) = evalFirstCoord c (X j.succ)
        rw [finSuccEquiv_X_succ, Polynomial.eval_C, evalFirstCoord_X_succ]
  exact DFunLike.congr_fun hcomp f

/-- Specializing the first coordinate at `c` does not increase `totalDegree`. -/
theorem totalDegree_evalFirstCoord_le {R : Type*} [CommSemiring R] {n : ℕ} (c : R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    (evalFirstCoord c f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [evalFirstCoord_def, aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ((by rw [totalDegree_C, zero_add] : _ ≤ _).trans ?_)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (g := fun i ↦ s i) fun i _ ↦ ?_
    ).trans ?_)
  · refine (totalDegree_pow _ _).trans ?_
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      rw [Fin.cons_succ]
      rcases subsingleton_or_nontrivial R with _ | _
      · rw [Subsingleton.elim (X j : MvPolynomial (Fin n) R) 0, totalDegree_zero, mul_zero]
        exact Nat.zero_le _
      · simp [totalDegree_X]
  · simpa [Finsupp.sum] using le_totalDegree hs

/-- Over a field `L`, if `f ∈ L[X_0, …, X_n]` is irreducible with `2 ≤ f.totalDegree`, then every
coordinate-hyperplane specialization `evalFirstCoord c f` (`c : L`) is nonzero. -/
theorem evalFirstCoord_ne_zero_of_irreducible {L : Type*} [Field L] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) L} (hf : Irreducible f) (hdeg : 2 ≤ f.totalDegree) (c : L) :
    evalFirstCoord c f ≠ 0 := by
  intro h0
  rw [← eval_C_finSuccEquiv] at h0
  have hdvd_poly : Polynomial.X - Polynomial.C (C c) ∣ finSuccEquiv L n f :=
    Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨Q, hQ⟩ := hdvd_poly
  have hsymm_lin : (finSuccEquiv L n).symm (Polynomial.X - Polynomial.C (C c)) = X 0 - C c := by
    apply (finSuccEquiv L n).injective
    rw [AlgEquiv.apply_symm_apply, map_sub, finSuccEquiv_X_zero]
    have hC : finSuccEquiv L n (C c) = Polynomial.C (C c) :=
      (finSuccEquiv L n).commutes c
    rw [hC]
  have hf_eq : f = (X 0 - C c) * (finSuccEquiv L n).symm Q := by
    conv_lhs => rw [← (finSuccEquiv L n).symm_apply_apply f, hQ, map_mul, hsymm_lin]
  have hlin_ne : (X 0 - C c : MvPolynomial (Fin (n + 1)) L) ≠ 0 := by
    intro hlin0
    have hev1 := congrArg (eval (fun _ ↦ c + 1)) hlin0
    simp at hev1
  have hlin_deg : (X 0 - C c : MvPolynomial (Fin (n + 1)) L).totalDegree = 1 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_X]
      · rw [totalDegree_C]; omega
    · by_contra! hlt
      have hunit := (isUnit_iff_totalDegree_eq_zero hlin_ne).mpr (by omega)
      have hevc : eval (fun _ ↦ c) (X 0 - C c : MvPolynomial (Fin (n + 1)) L) = 0 := by simp
      exact (hunit.map (eval fun _ ↦ c)).ne_zero hevc
  have hlin_nu : ¬ IsUnit (X 0 - C c : MvPolynomial (Fin (n + 1)) L) := by
    rw [isUnit_iff_totalDegree_eq_zero hlin_ne, hlin_deg]; omega
  rcases hf.isUnit_or_isUnit hf_eq with hu | hQu
  · exact hlin_nu hu
  · have hQ_ne : (finSuccEquiv L n).symm Q ≠ 0 := right_ne_zero_of_mul (hf_eq ▸ hf.ne_zero)
    have hQ_deg := (isUnit_iff_totalDegree_eq_zero hQ_ne).mp hQu
    have htot : f.totalDegree = 1 := by
      rw [hf_eq, totalDegree_mul_of_isDomain hlin_ne hQ_ne, hlin_deg, hQ_deg]
    omega

/-- **Lang–Weil coordinate-hyperplane fiber propagation.** Over a finite field `L` of cardinality
`q`, if `f ∈ L[X_0, …, X_n]` (`1 ≤ n`) is irreducible with `2 ≤ f.totalDegree` and
`f.totalDegree ≤ d`, and `|(card V(f_c) - q^(n-1))| ≤ E` for all `c ∉ B`, then
`|(card V(f) - q^n)| ≤ (q - |B|) E + |B| (d - 1) q^(n - 1)`. -/
theorem abs_card_affineZero_sub_pow_le_of_evalFirstCoord {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] {n d : ℕ} (hn : 1 ≤ n) {f : MvPolynomial (Fin (n + 1)) L} (hf : Irreducible f)
    (hf2 : 2 ≤ f.totalDegree) (hfd : f.totalDegree ≤ d) (B : Finset L) {E : ℝ}
    (hgood : ∀ c ∉ B, |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
        (Fintype.card L : ℝ) ^ (n - 1)| ≤ E) :
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - (Fintype.card L : ℝ) ^ n| ≤
      ((Fintype.card L : ℝ) - B.card) * E +
        B.card * ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := by
  have hd2 : 2 ≤ d := hf2.trans hfd
  have hfib_sum : Fintype.card {x : Fin (n + 1) → L // eval x f = 0} =
      ∑ c : L, Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨x 0, ⟨Fin.tail x, by rw [eval_evalFirstCoord, Fin.cons_self_tail, hx]⟩⟩
        invFun := fun ⟨c, ⟨y, hy⟩⟩ ↦ ⟨Fin.cons c y, by rwa [← eval_evalFirstCoord]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.cons_self_tail x)
        right_inv := fun ⟨c, ⟨y, _⟩⟩ ↦ by ext <;> simp }
  have hpow_sum : (Fintype.card L : ℝ) ^ n = ∑ _c : L, (Fintype.card L : ℝ) ^ (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_succ', Nat.sub_add_cancel hn]
  have hbad (c : L) :
      |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
          (Fintype.card L : ℝ) ^ (n - 1)| ≤
        ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := by
    have hfc_ne : evalFirstCoord c f ≠ 0 := evalFirstCoord_ne_zero_of_irreducible hf hf2 c
    have hsz : Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} ≤
        d * Fintype.card L ^ (n - 1) := by
      have h1 := card_affineZero_le_totalDegree_mul_pow hfc_ne
      rw [Fintype.card_fin] at h1
      exact h1.trans (Nat.mul_le_mul_right _ ((totalDegree_evalFirstCoord_le c f).trans hfd))
    have hsz_real : (Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) ≤
        (d : ℝ) * (Fintype.card L : ℝ) ^ (n - 1) := by exact_mod_cast hsz
    have hnonneg : (0 : ℝ) ≤ Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} :=
      Nat.cast_nonneg _
    have hqn_nonneg : (0 : ℝ) ≤ (Fintype.card L : ℝ) ^ (n - 1) := pow_nonneg (Nat.cast_nonneg _) _
    have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    nlinarith
  have hB_sub : B ⊆ Finset.univ := Finset.subset_univ B
  have hcard_sdiff : ((Finset.univ \ B).card : ℝ) = (Fintype.card L : ℝ) - B.card := by
    rw [Finset.card_sdiff_of_subset hB_sub, Finset.card_univ, Nat.cast_sub (Finset.card_le_univ B)]
  calc
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - (Fintype.card L : ℝ) ^ n|
        = |∑ c : L, ((Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
            (Fintype.card L : ℝ) ^ (n - 1))| := by
          rw [hfib_sum, Nat.cast_sum, hpow_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ c : L, |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
            (Fintype.card L : ℝ) ^ (n - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ c ∈ Finset.univ \ B,
            |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
              (Fintype.card L : ℝ) ^ (n - 1)|) +
          ∑ c ∈ B,
            |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
              (Fintype.card L : ℝ) ^ (n - 1)| :=
          (Finset.sum_sdiff hB_sub).symm
    _ ≤ (∑ _c ∈ Finset.univ \ B, E) +
          ∑ _c ∈ B, ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := by
          gcongr with c hc
          · exact hgood c (Finset.mem_sdiff.mp hc).2
          · exact hbad c
    _ = ((Fintype.card L : ℝ) - B.card) * E +
          B.card * ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_sdiff,
            mul_assoc]

/-- Weakened `q * E` form of Lang–Weil coordinate-hyperplane fiber propagation (`0 ≤ E`). -/
theorem abs_card_affineZero_sub_pow_le_card_mul_of_evalFirstCoord {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] {n d : ℕ} (hn : 1 ≤ n) {f : MvPolynomial (Fin (n + 1)) L} (hf : Irreducible f)
    (hf2 : 2 ≤ f.totalDegree) (hfd : f.totalDegree ≤ d) (B : Finset L) {E : ℝ} (hE : 0 ≤ E)
    (hgood : ∀ c ∉ B, |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
        (Fintype.card L : ℝ) ^ (n - 1)| ≤ E) :
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - (Fintype.card L : ℝ) ^ n| ≤
      (Fintype.card L : ℝ) * E +
        B.card * ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := by
  refine (abs_card_affineZero_sub_pow_le_of_evalFirstCoord hn hf hf2 hfd B hgood).trans ?_
  have hsub : (Fintype.card L : ℝ) - B.card ≤ Fintype.card L :=
    sub_le_self _ (Nat.cast_nonneg _)
  gcongr

/-- Inductive `(d - 1)(d - 2)` main-error propagation step across coordinate hyperplanes for all
`1 ≤ n` and `0 ≤ E = (d - 1)(d - 2) q^(n - 3/2) + C_err q^(n - 2)`. -/
theorem abs_card_affineZero_sub_pow_le_langWeil_step {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] {n d : ℕ} (hn : 1 ≤ n) {f : MvPolynomial (Fin (n + 1)) L} (hf : Irreducible f)
    (hf2 : 2 ≤ f.totalDegree) (hfd : f.totalDegree ≤ d) (B : Finset L) {C_err : ℝ}
    (hE : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        (Fintype.card L : ℝ) ^ ((n : ℝ) - 3 / 2) +
      C_err * (Fintype.card L : ℝ) ^ ((n : ℤ) - 2))
    (hgood : ∀ c ∉ B, |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
        (Fintype.card L : ℝ) ^ (n - 1)| ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (Fintype.card L : ℝ) ^ ((n : ℝ) - 3 / 2) +
        C_err * (Fintype.card L : ℝ) ^ ((n : ℤ) - 2)) :
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - (Fintype.card L : ℝ) ^ n| ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (Fintype.card L : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 3 / 2) +
        (C_err + B.card * ((d : ℝ) - 1)) * (Fintype.card L : ℝ) ^ (n - 1) := by
  set q : ℝ := (Fintype.card L : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hstep := abs_card_affineZero_sub_pow_le_card_mul_of_evalFirstCoord hn hf hf2 hfd B hE hgood
  have hrpow : q * q ^ ((n : ℝ) - 3 / 2) = q ^ (((n + 1 : ℕ) : ℝ) - 3 / 2) := by
    calc q * q ^ ((n : ℝ) - 3 / 2) = q ^ (1 : ℝ) * q ^ ((n : ℝ) - 3 / 2) := by rw [Real.rpow_one]
      _ = q ^ ((1 : ℝ) + ((n : ℝ) - 3 / 2)) := (Real.rpow_add hq_pos _ _).symm
      _ = q ^ (((n + 1 : ℕ) : ℝ) - 3 / 2) := by congr 1; push_cast; ring
  have hzpow : q * q ^ ((n : ℤ) - 2) = q ^ (n - 1) := by
    have hz1 : q * q ^ ((n : ℤ) - 2) = q ^ ((n : ℤ) - 1) := by
      calc q * q ^ ((n : ℤ) - 2) = q ^ (1 : ℤ) * q ^ ((n : ℤ) - 2) := by rw [zpow_one]
        _ = q ^ ((1 : ℤ) + ((n : ℤ) - 2)) := (zpow_add₀ hq_pos.ne' _ _).symm
        _ = q ^ ((n : ℤ) - 1) := by congr 1; ring
    have hz2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hz1, ← hz2, zpow_natCast]
  calc
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - q ^ n|
        ≤ q * (((d : ℝ) - 1) * ((d : ℝ) - 2) * q ^ ((n : ℝ) - 3 / 2) +
            C_err * q ^ ((n : ℤ) - 2)) +
          B.card * ((d : ℝ) - 1) * q ^ (n - 1) := hstep
    _ = ((d : ℝ) - 1) * ((d : ℝ) - 2) * (q * q ^ ((n : ℝ) - 3 / 2)) +
        C_err * (q * q ^ ((n : ℤ) - 2)) +
        B.card * ((d : ℝ) - 1) * q ^ (n - 1) := by ring
    _ = ((d : ℝ) - 1) * ((d : ℝ) - 2) * q ^ (((n + 1 : ℕ) : ℝ) - 3 / 2) +
        (C_err + B.card * ((d : ℝ) - 1)) * q ^ (n - 1) := by
        rw [hrpow, hzpow]; ring

/-- Natural-power specialization of `abs_card_affineZero_sub_pow_le_langWeil_step` for `2 ≤ n` and
`0 ≤ C_err`. -/
theorem abs_card_affineZero_sub_pow_le_langWeil_step_natPow {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] {n d : ℕ} (hn : 2 ≤ n) {f : MvPolynomial (Fin (n + 1)) L} (hf : Irreducible f)
    (hf2 : 2 ≤ f.totalDegree) (hfd : f.totalDegree ≤ d) (B : Finset L) {C_err : ℝ} (hC : 0 ≤ C_err)
    (hgood : ∀ c ∉ B, |(Fintype.card {y : Fin n → L // eval y (evalFirstCoord c f) = 0} : ℝ) -
        (Fintype.card L : ℝ) ^ (n - 1)| ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (Fintype.card L : ℝ) ^ (n - 2) * Real.sqrt (Fintype.card L) +
        C_err * (Fintype.card L : ℝ) ^ (n - 2)) :
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - (Fintype.card L : ℝ) ^ n| ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (Fintype.card L : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card L) +
        (C_err + B.card * ((d : ℝ) - 1)) * (Fintype.card L : ℝ) ^ (n - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hf2.trans hfd
  have hq_nonneg : (0 : ℝ) ≤ Fintype.card L := Nat.cast_nonneg _
  have hE : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        (Fintype.card L : ℝ) ^ (n - 2) * Real.sqrt (Fintype.card L) +
      C_err * (Fintype.card L : ℝ) ^ (n - 2) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (pow_nonneg hq_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg hC (pow_nonneg hq_nonneg _))
  have hstep := abs_card_affineZero_sub_pow_le_card_mul_of_evalFirstCoord
    (by omega : 1 ≤ n) hf hf2 hfd B hE hgood
  have hpow : (Fintype.card L : ℝ) * (Fintype.card L : ℝ) ^ (n - 2) =
      (Fintype.card L : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  calc
    |(Fintype.card {x : Fin (n + 1) → L // eval x f = 0} : ℝ) - (Fintype.card L : ℝ) ^ n|
        ≤ (Fintype.card L : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 2) *
            (Fintype.card L : ℝ) ^ (n - 2) * Real.sqrt (Fintype.card L) +
            C_err * (Fintype.card L : ℝ) ^ (n - 2)) +
          B.card * ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := hstep
    _ = ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          ((Fintype.card L : ℝ) * (Fintype.card L : ℝ) ^ (n - 2)) * Real.sqrt (Fintype.card L) +
        C_err * ((Fintype.card L : ℝ) * (Fintype.card L : ℝ) ^ (n - 2)) +
        B.card * ((d : ℝ) - 1) * (Fintype.card L : ℝ) ^ (n - 1) := by ring
    _ = ((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (Fintype.card L : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card L) +
        (C_err + B.card * ((d : ℝ) - 1)) * (Fintype.card L : ℝ) ^ (n - 1) := by
        rw [hpow]; ring

end HyperplaneFiberPropagation

section ParallelLineFibration

/-- Parallel affine-line fibration equivalence `{a : Fin n → L // a i = 0} × L ≃ (Fin n → L)`
associated to a direction `v : Fin n → L` with `v i ≠ 0`, sending `(a, t) ↦ a.1 + t • v`. -/
@[expose] def parallelLineEquiv {L : Type*} [Field L] {n : ℕ} {i : Fin n} {v : Fin n → L}
    (hv : v i ≠ 0) : {a : Fin n → L // a i = 0} × L ≃ (Fin n → L) where
  toFun p := p.1.1 + p.2 • v
  invFun x := (⟨x - (x i / v i) • v, by simp [div_mul_cancel₀ _ hv]⟩, x i / v i)
  left_inv := fun ⟨⟨a, ha⟩, t⟩ ↦ by
    have ht : (a + t • v) i / v i = t := by
      simp [ha, mul_div_cancel_right₀ _ hv]
    ext j
    · dsimp only
      rw [ht, add_sub_cancel_right]
    · exact ht
  right_inv x := by
    dsimp only
    exact sub_add_cancel x ((x i / v i) • v)

/-- Forward evaluation formula `parallelLineEquiv hv (a, t) = a + t • v`. -/
@[simp, grind =]
theorem parallelLineEquiv_apply {L : Type*} [Field L] {n : ℕ} {i : Fin n} {v : Fin n → L}
    (hv : v i ≠ 0) (p : {a : Fin n → L // a i = 0} × L) :
    parallelLineEquiv hv p = p.1.1 + p.2 • v := rfl

/-- First coordinate of `(parallelLineEquiv hv).symm x`, projecting `x` onto the `a i = 0`
hyperplane along `v`. -/
@[simp, grind =]
theorem parallelLineEquiv_symm_fst_coe {L : Type*} [Field L] {n : ℕ} {i : Fin n} {v : Fin n → L}
    (hv : v i ≠ 0) (x : Fin n → L) :
    ((parallelLineEquiv hv).symm x).1.1 = x - (x i / v i) • v := rfl

/-- Second coordinate of `(parallelLineEquiv hv).symm x`, giving the line parameter `x i / v i`. -/
@[simp, grind =]
theorem parallelLineEquiv_symm_snd {L : Type*} [Field L] {n : ℕ} {i : Fin n} {v : Fin n → L}
    (hv : v i ≠ 0) (x : Fin n → L) :
    ((parallelLineEquiv hv).symm x).2 = x i / v i := rfl

/-- Over a finite field `L` of cardinality `q`, the coordinate hyperplane
`{a : Fin n → L // a i = 0}` has cardinality `q ^ (n - 1)`. -/
theorem card_coordZeroHyperplane {L : Type*} [Field L] [Fintype L] {n : ℕ}
    (i : Fin n) [Fintype {a : Fin n → L // a i = 0}] :
    Fintype.card {a : Fin n → L // a i = 0} = Fintype.card L ^ (n - 1) := by
  classical
  have hn : 1 ≤ n := Nat.one_le_of_lt i.isLt
  have hmul : Fintype.card {a : Fin n → L // a i = 0} * Fintype.card L = Fintype.card L ^ n := by
    rw [← Fintype.card_prod,
      Fintype.card_congr (parallelLineEquiv (v := Pi.single i (1 : L)) (by simp)),
      Fintype.card_fun, Fintype.card_fin]
  have hpow : Fintype.card L ^ n = Fintype.card L ^ (n - 1) * Fintype.card L := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hmul.trans hpow)

/-- **Parallel-line error summation.** Over a finite field `L`, if `v i ≠ 0` and
`|(∑ t, ν (a + t • v)) - q| ≤ E₁` along every parallel line in direction `v` indexed by `a i = 0`,
then `|(∑ x, ν x) - q ^ n| ≤ q ^ (n - 1) * E₁`. -/
theorem abs_sum_sub_pow_le_of_parallelLine {L : Type*} [Field L] [Fintype L] {n : ℕ}
    {i : Fin n} {v : Fin n → L} (hv : v i ≠ 0) (ν : (Fin n → L) → ℝ) {E₁ : ℝ}
    (hline : ∀ a : {a : Fin n → L // a i = 0},
      |(∑ t : L, ν (a.1 + t • v)) - (Fintype.card L : ℝ)| ≤ E₁) :
    |(∑ x : Fin n → L, ν x) - (Fintype.card L : ℝ) ^ n| ≤
      (Fintype.card L : ℝ) ^ (n - 1) * E₁ := by
  classical
  have hn : 1 ≤ n := Nat.one_le_of_lt i.isLt
  have hreidx : ∑ x : Fin n → L, ν x =
      ∑ a : {a : Fin n → L // a i = 0}, ∑ t : L, ν (a.1 + t • v) := by
    rw [← (parallelLineEquiv hv).sum_comp, Fintype.sum_prod_type]
    rfl
  have hpow : (Fintype.card L : ℝ) ^ n =
      ∑ _a : {a : Fin n → L // a i = 0}, (Fintype.card L : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, card_coordZeroHyperplane i, nsmul_eq_mul,
      Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
  calc
    |(∑ x : Fin n → L, ν x) - (Fintype.card L : ℝ) ^ n|
        = |∑ a : {a : Fin n → L // a i = 0},
            ((∑ t : L, ν (a.1 + t • v)) - (Fintype.card L : ℝ))| := by
          rw [hreidx, hpow, ← Finset.sum_sub_distrib]
    _ ≤ ∑ a : {a : Fin n → L // a i = 0},
            |(∑ t : L, ν (a.1 + t • v)) - (Fintype.card L : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : {a : Fin n → L // a i = 0}, E₁ :=
          Finset.sum_le_sum fun a _ ↦ hline a
    _ = (Fintype.card L : ℝ) ^ (n - 1) * E₁ := by
          rw [Finset.sum_const, Finset.card_univ, card_coordZeroHyperplane i, nsmul_eq_mul,
            Nat.cast_pow]

end ParallelLineFibration

end MvPolynomial

/-! ### 2. Two-sided Stepanov–Lang–Weil bounds for double covers -/

namespace Polynomial

section PlaneDoubleCover

private lemma irreducible_X_sq_sub_C_of_not_isSquare {R : Type*} [CommRing R] [IsDomain R]
    {a : R} (ha : ¬ IsSquare a) :
    Irreducible (X ^ 2 - C a : R[X]) := by
  have hmon : (X ^ 2 - C a : R[X]).Monic := monic_X_pow_sub_C a (by decide)
  have hdeg : (X ^ 2 - C a : R[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := a)
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  by_contra! hpq_nu
  obtain ⟨hpu, hqu⟩ := hpq_nu
  have hpq0 : p * q ≠ 0 := hpq ▸ hmon.ne_zero
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq0
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq0
  have hlead : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
  have hp_unit_lc : IsUnit p.leadingCoeff := .of_mul_eq_one q.leadingCoeff hlead
  have hdeg_sum : p.natDegree + q.natDegree = 2 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hp_deg_ne0 : p.natDegree ≠ 0 := fun h0 ↦
    hpu ((eq_C_of_natDegree_eq_zero h0) ▸ (leadingCoeff_C (p.coeff 0) ▸
      ((eq_C_of_natDegree_eq_zero h0) ▸ hp_unit_lc)).map C)
  have hq_deg_ne0 : q.natDegree ≠ 0 := fun h0 ↦
    hqu ((eq_C_of_natDegree_eq_zero h0) ▸ (leadingCoeff_C (q.coeff 0) ▸
      ((eq_C_of_natDegree_eq_zero h0) ▸ (IsUnit.of_mul_eq_one_right p.leadingCoeff hlead))).map C)
  have hp_deg1 : p.natDegree = 1 := by omega
  obtain ⟨u, hu⟩ := hp_unit_lc
  let r : R := -(↑u⁻¹ * p.coeff 0)
  have hp_eq : p = C (u : R) * (X - C r) := by
    ext (_ | _ | k)
    · simp [r, ← mul_assoc]
    · simp [show p.coeff 1 = (u : R) by rw [hu, leadingCoeff, hp_deg1]]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]; simp [coeff_X]
  have hroot : (X ^ 2 - C a : R[X]).eval r = 0 := by rw [hpq, hp_eq]; simp
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
  exact ha ⟨r, by rw [← hroot, sq]⟩

private lemma stepanov_param_bounds {d l q : ℕ} (hd : 1 ≤ d) (hl : 2 ≤ l)
    (hodd : Odd q) (h8 : 8 * (d + 1) * l ^ 2 ≤ q) :
    let M := 2 * l - 1
    let K := M * (M * d + l) + 1
    1 ≤ l ∧ 1 ≤ K ∧ M ≤ (q - 1) / 2 ∧ M * (M * d + K + l) < 2 * l * K ∧
      2 * (K - 1) + d < q ∧ 2 * K + (M - 1) * d ≤ 2 * q := by
  dsimp only
  set M := 2 * l - 1
  set K := M * (M * d + l) + 1
  have h2M : M + 1 = 2 * l := by omega
  have hM2 : M ^ 2 + 2 * M + 1 = 4 * l ^ 2 := by
    calc M ^ 2 + 2 * M + 1 = (M + 1) ^ 2 := by ring
      _ = 4 * l ^ 2 := by rw [h2M]; ring
  have hMl : M * l + l = 2 * l ^ 2 := by
    calc M * l + l = (M + 1) * l := by ring
      _ = 2 * l ^ 2 := by rw [h2M]; ring
  have hl2 : 2 * l ≤ l ^ 2 := by nlinarith
  have hl2_ge4 : 4 ≤ l ^ 2 := by nlinarith
  have hM2d : 2 * (M ^ 2 * d) + (2 * M) * d < 8 * (d * l ^ 2) := by
    have hmul := congrArg (· * d) hM2
    have hmul' : M ^ 2 * d + 2 * M * d + d = 4 * (d * l ^ 2) := by linear_combination hmul
    have hdl_pos : 4 ≤ d * l ^ 2 := by nlinarith
    omega
  have h8_expand : 8 * (d * l ^ 2) + 8 * l ^ 2 = 8 * (d + 1) * l ^ 2 := by ring
  have hME : M ≤ (q - 1) / 2 := by
    obtain ⟨r, hr⟩ := hodd
    have hdiv : (q - 1) / 2 = r := by omega
    have h16 : 16 * l ^ 2 ≤ 8 * (d + 1) * l ^ 2 := Nat.mul_le_mul_right (l ^ 2) (by omega)
    omega
  have hdim : M * (M * d + K + l) < 2 * l * K := by
    have hid : 2 * l * K = M * (M * d + K + l) + 1 := by
      rw [← h2M]
      calc (M + 1) * K = M * K + (M * (M * d + l) + 1) := by ring
        _ = M * (M * d + K + l) + 1 := by ring
    omega
  have hKdeg : 2 * (K - 1) + d < q := by
    have hK1 : 2 * (K - 1) + d = 2 * (M ^ 2 * d) + 2 * (M * l) + d := by
      have hk : K - 1 = M * (M * d + l) := by omega
      rw [hk]; ring
    have hd_le : d ≤ (2 * M) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  have hrem : 2 * K + (M - 1) * d ≤ 2 * q := by
    have hK2 : 2 * K + (M - 1) * d = 2 * (M ^ 2 * d) + (M - 1) * d + 2 * (M * l) + 2 := by
      dsimp [K]; ring
    have hm1_le : (M - 1) * d ≤ (2 * M) * d := Nat.mul_le_mul_right d (by omega)
    omega
  exact ⟨by omega, by omega, hME, hdim, hKdeg, hrem⟩

private lemma stepanov_diff_mul_le {d l q a b z : ℕ} (hl : 2 ≤ l) (hodd : Odd q)
    (hpart : a + b + z = q) (hz : z ≤ d)
    (hrem : 2 * ((2 * l - 1) * ((2 * l - 1) * d + l) + 1) + (2 * l - 1 - 1) * d ≤ 2 * q)
    (hstep : (2 * l - 1) * a ≤
      (l - 1) * q + ((q - 1) / 2) * d + ((2 * l - 1) * ((2 * l - 1) * d + l) + 1)) :
    ((2 * l - 1 : ℕ) : ℤ) * ((a : ℤ) - b) ≤ (d + 1 : ℤ) * q := by
  set M := 2 * l - 1
  set K := M * (M * d + l) + 1
  have h2E : 2 * ((q - 1) / 2) = q - 1 := by obtain ⟨r, hr⟩ := hodd; omega
  have hMa : 2 * (M * a) ≤ 2 * ((l - 1) * q) + (q - 1) * d + 2 * K := by
    have hmul2 := Nat.mul_le_mul_left 2 hstep
    have hqd : 2 * (((q - 1) / 2) * d) = (q - 1) * d := by rw [← mul_assoc, h2E]
    omega
  have hsum_ab : M * a + M * b + M * z = M * q := by
    calc M * a + M * b + M * z = M * (a + b + z) := by ring
      _ = M * q := by rw [hpart]
  have hMz : M * z ≤ M * d := Nat.mul_le_mul_left M hz
  have h2l_q : 2 * ((l - 1) * q) + q = M * q := by
    have hMl1 : 2 * (l - 1) + 1 = M := by omega
    calc 2 * ((l - 1) * q) + q = (2 * (l - 1) + 1) * q := by ring
      _ = M * q := by rw [hMl1]
  have hqd2 : (q - 1) * d + M * d = q * d + (M - 1) * d := by
    have hq1 : 1 ≤ q := by obtain ⟨r, hr⟩ := hodd; omega
    have hM1 : 1 ≤ M := by omega
    zify [hq1, hM1]; ring
  have hdq : q * d + 2 * q = (d + 1) * q + q := by ring
  have hlhs : M * a + M * q ≤ M * b + M * q + (d + 1) * q := by
    have h1 := Nat.add_le_add (Nat.add_le_add_right hMa (M * b + q)) hMz
    -- LHS of h1 is 2*(M*a) + (M*b + q) + M*z = M*a + (M*a + M*b + M*z) + q = M*a + M*q + q
    have hl1 : 2 * (M * a) + (M * b + q) + M * z = M * a + M * q + q := by
      calc 2 * (M * a) + (M * b + q) + M * z = M * a + (M * a + M * b + M * z) + q := by ring
        _ = M * a + M * q + q := by rw [hsum_ab]
    have hr1 : 2 * ((l - 1) * q) + (q - 1) * d + 2 * K + (M * b + q) + M * d =
        M * b + M * q + (q * d + (M - 1) * d + 2 * K) := by
      calc 2 * ((l - 1) * q) + (q - 1) * d + 2 * K + (M * b + q) + M * d
          = M * b + (2 * ((l - 1) * q) + q) + ((q - 1) * d + M * d + 2 * K) := by ring
        _ = M * b + M * q + (q * d + (M - 1) * d + 2 * K) := by rw [h2l_q, hqd2]
    rw [hl1, hr1] at h1
    omega
  zify at hlhs
  linarith

private lemma fintypeCard_sqrts_eq {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (hchar : ringChar L ≠ 2) (u : L) :
    (Fintype.card {y : L // y ^ 2 = u} : ℤ) = quadraticChar L u + 1 := by
  have hsq := quadraticChar_card_sqrts hchar u
  have hcard : ({x : L | x ^ 2 = u}.toFinset).card = Fintype.card {y : L // y ^ 2 = u} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset)
  rwa [hcard] at hsq

private lemma doubleCoverCurve_quadraticChar_partition {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] (hchar : ringChar L ≠ 2) {f : L[X]} (hf0 : f ≠ 0) (f₀ : L[X])
    (hf₀_eq : f₀ = C f.leadingCoeff⁻¹ * f) (S_pos S_neg S_zero : Finset L)
    (hSp : S_pos = Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = 1))
    (hSn : S_neg = Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = -1))
    (hSz : S_zero = Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = 0)) :
    f₀.Monic ∧ f₀.natDegree = f.natDegree ∧
      S_pos.card + S_neg.card + S_zero.card = Fintype.card L ∧
      S_zero.card ≤ f.natDegree ∧
      |(Fintype.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℝ) - Fintype.card L| =
        |(S_pos.card : ℝ) - S_neg.card| := by
  subst hf₀_eq hSp hSn hSz
  let f₀ : L[X] := C f.leadingCoeff⁻¹ * f
  let S_pos := Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = 1)
  let S_neg := Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = -1)
  let S_zero := Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = 0)
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hf₀_monic : f₀.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hlc), coeff_C_mul]
    exact inv_mul_cancel₀ hlc
  have hf₀_deg : f₀.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  have hcard_curve : (Fintype.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℤ) - Fintype.card L =
      quadraticChar L f.leadingCoeff * ∑ x : L, quadraticChar L (f₀.eval x) := by
    have hsigma : Fintype.card {p : L × L // p.2 ^ 2 = f.eval p.1} =
        ∑ x : L, Fintype.card {y : L // y ^ 2 = f.eval x} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, h⟩⟩
          invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨(x, y), h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hfib (x : L) : (Fintype.card {y : L // y ^ 2 = f.eval x} : ℤ) =
        1 + quadraticChar L f.leadingCoeff * quadraticChar L (f₀.eval x) := by
      rw [fintypeCard_sqrts_eq hchar, show f.eval x = f.leadingCoeff * f₀.eval x by
        simp [f₀, mul_inv_cancel_left₀ hlc], map_mul, add_comm]
    rw [hsigma, Nat.cast_sum]
    simp_rw [hfib]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum]
    simp
  have hunion1 : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion2 : Disjoint (S_pos ∪ S_neg) S_zero := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
  have hall : S_pos ∪ S_neg ∪ S_zero = Finset.univ := by
    ext x; simp only [S_pos, S_neg, S_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases quadraticChar_isQuadratic L (f₀.eval x) with h | h | h <;> simp [h]
  have hpart : S_pos.card + S_neg.card + S_zero.card = Fintype.card L := by
    rw [← Finset.card_union_of_disjoint hunion1, ← Finset.card_union_of_disjoint hunion2,
      hall, Finset.card_univ]
  have hsum_char : ∑ x : L, quadraticChar L (f₀.eval x) = (S_pos.card : ℤ) - S_neg.card := by
    rw [← hall, Finset.sum_union hunion2, Finset.sum_union hunion1,
      Finset.sum_congr (s₁ := S_pos) rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_congr (s₁ := S_neg) rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_congr (s₁ := S_zero) rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hS0_le : S_zero.card ≤ f.natDegree := by
    have hsub : S_zero ⊆ f₀.roots.toFinset := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hf₀_monic.ne_zero, IsRoot.def]
      exact quadraticChar_eq_zero_iff.mp hx.2
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' f₀).trans hf₀_deg.le))
  have hlc_abs : |quadraticChar L f.leadingCoeff| = 1 := by
    rcases quadraticChar_isQuadratic L f.leadingCoeff with h0 | h1 | hm1
    · exact False.elim (hlc (quadraticChar_eq_zero_iff.mp h0))
    · rw [h1]; rfl
    · rw [hm1]; rfl
  have habs_int : |(Fintype.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℤ) - Fintype.card L| =
      |(S_pos.card : ℤ) - S_neg.card| := by
    rw [hcard_curve, abs_mul, hlc_abs, one_mul, hsum_char]
  exact ⟨hf₀_monic, hf₀_deg, hpart, hS0_le, by
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast (R := ℝ)) habs_int⟩

/-- **Unconditional two-sided Stepanov–Lang–Weil bound for plane double-cover curves `y^2 = f(x)`.**
Over a finite field `L` of odd characteristic (`ringChar L ≠ 2`), for any polynomial `f ∈ L[X]` with
`1 ≤ f.natDegree` such that `C f.leadingCoeff⁻¹ * f` is not a square in `L[X]`, the affine plane
curve `{(x, y) ∈ L × L | y^2 = f(x)}` satisfies
`|(Nat.card - |L|)| ≤ 4 * (f.natDegree + 1) * √(f.natDegree + 1) * √|L|`. -/
theorem abs_natCard_doubleCoverCurve_sub_card_le {L : Type*} [Field L] [Finite L]
    (hchar : ringChar L ≠ 2) {f : L[X]} (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f)) :
    |(Nat.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℝ) - Nat.card L| ≤
      4 * (f.natDegree + 1 : ℝ) * Real.sqrt (f.natDegree + 1) * Real.sqrt (Nat.card L) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hcardL : Nat.card L = Fintype.card L := (Fintype.card_eq_nat_card (α := L)).symm
  have hcardC : Nat.card {p : L × L // p.2 ^ 2 = f.eval p.1} =
      Fintype.card {p : L × L // p.2 ^ 2 = f.eval p.1} := Fintype.card_eq_nat_card.symm
  rw [hcardL, hcardC]
  set q := Fintype.card L
  set d := f.natDegree
  have hf0 : f ≠ 0 := by rintro rfl; simp [d] at hd
  let f₀ : L[X] := C f.leadingCoeff⁻¹ * f
  set S_pos := Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = 1)
  set S_neg := Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = -1)
  set S_zero := Finset.univ.filter (fun x : L ↦ quadraticChar L (f₀.eval x) = 0)
  obtain ⟨hf₀_monic, hf₀_deg, hpart, hS0_le, habs_real⟩ :=
    doubleCoverCurve_quadraticChar_partition hchar hf0 f₀ rfl S_pos S_neg S_zero rfl rfl rfl
  by_cases hsmall : q < 32 * (d + 1)
  · have htriv : |(S_pos.card : ℝ) - S_neg.card| ≤ q := by
      rw [abs_le]
      have hp_le : (S_pos.card : ℝ) ≤ q := by exact_mod_cast (by omega : S_pos.card ≤ q)
      have hn_le : (S_neg.card : ℝ) ≤ q := by exact_mod_cast (by omega : S_neg.card ≤ q)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) S_pos.card,
        Nat.cast_nonneg (α := ℝ) S_neg.card]
    have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hd1_nonneg : (0 : ℝ) ≤ d + 1 := by positivity
    have hsq : (q : ℝ) ^ 2 ≤
        (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) ^ 2 := by
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hq_le : (q : ℝ) ≤ 32 * (d + 1 : ℝ) := by exact_mod_cast hsmall.le
      have h32_le : 32 * (d + 1 : ℝ) ≤ 16 * (d + 1 : ℝ) ^ 3 := by
        have hsq_ge : (4 : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc
        (q : ℝ) ^ 2 = (q : ℝ) * q := sq _
        _ ≤ (32 * (d + 1 : ℝ)) * q := mul_le_mul_of_nonneg_right hq_le hq_nonneg
        _ ≤ (16 * (d + 1 : ℝ) ^ 3) * q := mul_le_mul_of_nonneg_right h32_le hq_nonneg
        _ = (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd1_nonneg, Real.sq_sqrt hq_nonneg]; ring
    have hrhs_nonneg : 0 ≤ 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q := by positivity
    rw [habs_real]
    nlinarith [abs_nonneg ((S_pos.card : ℝ) - S_neg.card)]
  · push Not at hsmall
    have hodd_q : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
    have h8d_pos : (0 : ℝ) < 8 * (d + 1 : ℝ) := by positivity
    set t : ℝ := Real.sqrt ((q : ℝ) / (8 * (d + 1 : ℝ)))
    have ht_sq : t ^ 2 = (q : ℝ) / (8 * (d + 1 : ℝ)) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) h8d_pos.le)
    have ht_ge_two : 2 ≤ t := by
      rw [Real.le_sqrt (by positivity) (div_nonneg (Nat.cast_nonneg _) h8d_pos.le),
        le_div_iff₀ h8d_pos]
      have hq32 : 32 * (d + 1 : ℝ) ≤ q := by exact_mod_cast hsmall
      linarith
    set l : ℕ := ⌊t⌋₊
    have hl_le_t : (l : ℝ) ≤ t := Nat.floor_le (by positivity)
    have ht_lt_l1 : t < (l : ℝ) + 1 := Nat.lt_floor_add_one t
    have hl_ge_two : 2 ≤ l := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast ht_ge_two)
    set M : ℕ := 2 * l - 1
    set K : ℕ := M * (M * d + l) + 1
    have hM_gt_t : t < (M : ℝ) := by
      have hMl_real : (l : ℝ) + 1 ≤ M := by exact_mod_cast (show l + 1 ≤ M by omega)
      linarith
    have h8dl_le_q : 8 * (d + 1) * l ^ 2 ≤ q := by
      have hreal : 8 * (d + 1 : ℝ) * (l : ℝ) ^ 2 ≤ q := by
        calc 8 * (d + 1 : ℝ) * (l : ℝ) ^ 2 ≤ 8 * (d + 1 : ℝ) * t ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le_t 2) h8d_pos.le
          _ = q := by rw [ht_sq, mul_div_cancel₀ _ h8d_pos.ne']
      exact_mod_cast hreal
    obtain ⟨hl1, hK1, hME, hdim, hKdeg, hrem⟩ :=
      stepanov_param_bounds hd hl_ge_two hodd_q h8dl_le_q
    have hstep_pos : M * S_pos.card ≤ (l - 1) * q + ((q - 1) / 2) * d + K := by
      simpa only [hf₀_deg] using stepanov_card_mul_le_of_forall_quadraticChar_eq hchar hf₀_monic
        hnsq hl1 hK1 hME (hf₀_deg ▸ hdim) (hf₀_deg ▸ hKdeg) (ε := 1) (by decide)
    have hstep_neg : M * S_neg.card ≤ (l - 1) * q + ((q - 1) / 2) * d + K := by
      simpa only [hf₀_deg] using stepanov_card_mul_le_of_forall_quadraticChar_eq hchar hf₀_monic
        hnsq hl1 hK1 hME (hf₀_deg ▸ hdim) (hf₀_deg ▸ hKdeg) (ε := -1) (by decide)
    have hbound_int : (M : ℤ) * |(S_pos.card : ℤ) - S_neg.card| ≤ (d + 1 : ℤ) * q := by
      rcases le_total (S_pos.card : ℤ) S_neg.card with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact stepanov_diff_mul_le hl_ge_two hodd_q (by omega) hS0_le hrem hstep_neg
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact stepanov_diff_mul_le hl_ge_two hodd_q hpart hS0_le hrem hstep_pos
    have hbound_real : (M : ℝ) * |(S_pos.card : ℝ) - S_neg.card| ≤ (d + 1 : ℝ) * q := by
      simpa only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
        Int.cast_add, Int.cast_one] using Int.cast_mono (R := ℝ) hbound_int
    have ht_pos : 0 < t := by linarith
    have ht_mul : t * |(S_pos.card : ℝ) - S_neg.card| ≤ (d + 1 : ℝ) * q :=
      (mul_le_mul_of_nonneg_right hM_gt_t.le (abs_nonneg _)).trans hbound_real
    rw [habs_real]
    have hsq_lhs : (t * |(S_pos.card : ℝ) - S_neg.card|) ^ 2 ≤ ((d + 1 : ℝ) * q) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ht_pos.le (abs_nonneg _)) ht_mul 2
    rw [mul_pow, ht_sq] at hsq_lhs
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have habs_sq : |(S_pos.card : ℝ) - S_neg.card| ^ 2 ≤ 8 * (d + 1 : ℝ) ^ 3 * q := by
      have hmul8 := mul_le_mul_of_nonneg_left hsq_lhs h8d_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ h8d_pos.ne'] at hmul8
      exact le_of_mul_le_mul_left (by linarith) hq_pos
    have h16_sq : 8 * (d + 1 : ℝ) ^ 3 * q ≤
        (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) ^ 2 := by
      have hd1_nonneg : (0 : ℝ) ≤ d + 1 := by positivity
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd1_nonneg, Real.sq_sqrt hq_pos.le]
      have hp3 : 0 ≤ (d + 1 : ℝ) ^ 3 * q := mul_nonneg (pow_nonneg hd1_nonneg 3) hq_pos.le
      linarith
    have htot_sq := habs_sq.trans h16_sq
    have hrhs_nonneg : 0 ≤ 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q := by positivity
    nlinarith [abs_nonneg ((S_pos.card : ℝ) - S_neg.card)]

/-- `Fintype.card` form of `abs_natCard_doubleCoverCurve_sub_card_le`. -/
theorem abs_card_doubleCoverCurve_sub_card_le {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (hchar : ringChar L ≠ 2) {f : L[X]} (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f)) :
    |(Fintype.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℝ) - Fintype.card L| ≤
      4 * (f.natDegree + 1 : ℝ) * Real.sqrt (f.natDegree + 1) * Real.sqrt (Fintype.card L) := by
  simpa only [Fintype.card_eq_nat_card] using abs_natCard_doubleCoverCurve_sub_card_le hchar hd hnsq

end PlaneDoubleCover

end Polynomial

namespace MvPolynomial

section DoubleCoverHypersurface

/-- The affine double-cover hypersurface polynomial `X 0 ^ 2 - rename Fin.succ F` in
`R[X_0, …, X_n]` associated to `F ∈ R[Y_0, …, Y_{n-1}]`. -/
@[expose] noncomputable def doubleCoverHypersurface {R : Type*} [CommRing R] {n : ℕ}
    (F : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  X 0 ^ 2 - rename Fin.succ F

/-- Unfolding formula for `MvPolynomial.doubleCoverHypersurface`. -/
theorem doubleCoverHypersurface_def {R : Type*} [CommRing R] {n : ℕ}
    (F : MvPolynomial (Fin n) R) :
    doubleCoverHypersurface F = X 0 ^ 2 - rename Fin.succ F := rfl

/-- Pointwise evaluation of `MvPolynomial.doubleCoverHypersurface`. -/
@[simp, grind =]
theorem eval_doubleCoverHypersurface {R : Type*} [CommRing R] {n : ℕ}
    (F : MvPolynomial (Fin n) R) (x : Fin (n + 1) → R) :
    eval x (doubleCoverHypersurface F) = x 0 ^ 2 - eval (Fin.tail x) F := by
  rw [doubleCoverHypersurface_def, map_sub, map_pow, eval_X, eval_rename]; rfl

/-- Algebra evaluation of `MvPolynomial.doubleCoverHypersurface`. -/
@[simp, grind =]
theorem aeval_doubleCoverHypersurface {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (F : MvPolynomial (Fin n) R) (x : Fin (n + 1) → S) :
    aeval x (doubleCoverHypersurface F) = x 0 ^ 2 - aeval (Fin.tail x) F := by
  rw [doubleCoverHypersurface_def, map_sub, map_pow, aeval_X, aeval_rename]; rfl

/-- Coefficient ring homomorphism action on `MvPolynomial.doubleCoverHypersurface`. -/
@[simp, grind =]
theorem map_doubleCoverHypersurface {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (F : MvPolynomial (Fin n) R) :
    (doubleCoverHypersurface F).map φ = doubleCoverHypersurface (F.map φ) := by
  rw [doubleCoverHypersurface_def, doubleCoverHypersurface_def, map_sub, map_pow, map_X,
    map_rename]

private lemma totalDegree_map_field {k L σ : Type*} [Field k] [Field L] (φ : k →+* L)
    (F : MvPolynomial σ k) : (F.map φ).totalDegree = F.totalDegree := by
  classical
  have hsupp : (F.map φ).support = F.support := by
    ext s; rw [mem_support_iff, mem_support_iff, coeff_map, map_ne_zero_iff φ φ.injective]
  simp only [totalDegree, hsupp]

/-- Over any field `k`, for any `F ∈ k[X_1, …, X_n]` of odd total degree, the double-cover
hypersurface `doubleCoverHypersurface F = X 0 ^ 2 - F(X_1, …, X_n)` is absolutely irreducible over
`k`. -/
theorem isAbsolutelyIrreducible_doubleCoverHypersurface {k : Type*} [Field k] {n : ℕ}
    {F : MvPolynomial (Fin n) k} (hodd : Odd F.totalDegree) :
    (doubleCoverHypersurface F).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff, map_doubleCoverHypersurface]
  set Fbar := F.map (algebraMap k (AlgebraicClosure k))
  have hdeg_bar : Fbar.totalDegree = F.totalDegree :=
    totalDegree_map_field (algebraMap k (AlgebraicClosure k)) F
  have hodd_bar : Odd Fbar.totalDegree := hdeg_bar ▸ hodd
  have hnsq : ¬ IsSquare Fbar := by
    rintro ⟨G, hG⟩
    have hG0 : G ≠ 0 := by
      rintro rfl; rw [mul_zero] at hG; rw [hG, totalDegree_zero] at hodd_bar; simp at hodd_bar
    rw [hG, totalDegree_mul_of_isDomain hG0 hG0] at hodd_bar
    obtain ⟨m, hm⟩ := hodd_bar; omega
  have hfs : finSuccEquiv (AlgebraicClosure k) n (doubleCoverHypersurface Fbar) =
      Polynomial.X ^ 2 - Polynomial.C Fbar := by
    rw [doubleCoverHypersurface_def, map_sub, map_pow, finSuccEquiv_X_zero]
    congr 1
    have hcomp : ((finSuccEquiv (AlgebraicClosure k) n).toRingHom).comp
        (rename Fin.succ).toRingHom = Polynomial.C := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
      · change finSuccEquiv (AlgebraicClosure k) n (rename Fin.succ (C r)) = Polynomial.C (C r)
        rw [rename_C, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
      · change finSuccEquiv (AlgebraicClosure k) n (rename Fin.succ (X j)) = Polynomial.C (X j)
        rw [rename_X, finSuccEquiv_X_succ]
    exact DFunLike.congr_fun hcomp Fbar
  have hirr_poly : Irreducible
      (finSuccEquiv (AlgebraicClosure k) n (doubleCoverHypersurface Fbar)) := by
    rw [hfs]
    exact Polynomial.irreducible_X_sq_sub_C_of_not_isSquare hnsq
  exact (MulEquiv.irreducible_iff (finSuccEquiv (AlgebraicClosure k) n).toMulEquiv).mp hirr_poly

/-- Over any field `k`, if the plane double-cover polynomial
`doubleCoverHypersurface ((uniqueAlgEquiv k (Fin 1)).symm f)` (`X_0^2 - f(X_1)`) is absolutely
irreducible over `k`, then `1 ≤ f.natDegree` and `C f.leadingCoeff⁻¹ * f` is not a square in
`k[X]`. -/
theorem natDegree_pos_and_not_isSquare_of_isAbsolutelyIrreducible_doubleCover {k : Type*} [Field k]
    {f : Polynomial k}
    (habs : (doubleCoverHypersurface ((uniqueAlgEquiv k (Fin 1)).symm f)).IsAbsolutelyIrreducible) :
    1 ≤ f.natDegree ∧ ¬ IsSquare (Polynomial.C f.leadingCoeff⁻¹ * f) := by
  let F₁ : MvPolynomial (Fin 1) k := (uniqueAlgEquiv k (Fin 1)).symm f
  let K := AlgebraicClosure k
  have hirr : Irreducible ((doubleCoverHypersurface F₁).map (algebraMap k K)) :=
    isAbsolutelyIrreducible_iff.mp habs
  rw [map_doubleCoverHypersurface] at hirr
  have hfs_eq : finSuccEquiv K 1 (doubleCoverHypersurface (F₁.map (algebraMap k K))) =
      Polynomial.X ^ 2 - Polynomial.C (F₁.map (algebraMap k K)) := by
    rw [doubleCoverHypersurface_def, map_sub, map_pow, finSuccEquiv_X_zero]
    congr 1
    have hcomp : ((finSuccEquiv K 1).toRingHom).comp (rename Fin.succ).toRingHom = Polynomial.C :=
      MvPolynomial.ringHom_ext
        (fun r ↦ by
          change finSuccEquiv K 1 (rename Fin.succ (C r)) = Polynomial.C (C r)
          rw [rename_C, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply])
        (fun j ↦ by
          change finSuccEquiv K 1 (rename Fin.succ (X j)) = Polynomial.C (X j)
          rw [rename_X, finSuccEquiv_X_succ])
    exact DFunLike.congr_fun hcomp (F₁.map (algebraMap k K))
  have hirr_poly : Irreducible (Polynomial.X ^ 2 - Polynomial.C (F₁.map (algebraMap k K))) := by
    rw [← hfs_eq]
    exact (MulEquiv.irreducible_iff (finSuccEquiv K 1).toMulEquiv).mpr hirr
  have hnot_sq_K : ¬ IsSquare (F₁.map (algebraMap k K)) := by
    rintro ⟨g, hg⟩
    have hfac : (Polynomial.X ^ 2 - Polynomial.C (F₁.map (algebraMap k K))) =
        (Polynomial.X - Polynomial.C g) * (Polynomial.X + Polynomial.C g) := by
      rw [hg, Polynomial.C_mul]; ring
    have hnu_sub : ¬ IsUnit (Polynomial.X - Polynomial.C g) := fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg; omega
    have hnu_add : ¬ IsUnit (Polynomial.X + Polynomial.C g) := fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_add_C] at hdeg; omega
    rcases hirr_poly.isUnit_or_isUnit hfac with h | h
    · exact hnu_sub h
    · exact hnu_add h
  have hmap_u : uniqueAlgEquiv K (Fin 1) (F₁.map (algebraMap k K)) =
      f.map (algebraMap k K) := by
    have hcomm : (uniqueAlgEquiv K (Fin 1)).toRingHom.comp (MvPolynomial.map (algebraMap k K)) =
        (Polynomial.mapRingHom (algebraMap k K)).comp (uniqueAlgEquiv k (Fin 1)).toRingHom :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by rw [Subsingleton.elim i 0]; simp)
    have happ : uniqueAlgEquiv K (Fin 1) (F₁.map (algebraMap k K)) =
        (uniqueAlgEquiv k (Fin 1) F₁).map (algebraMap k K) := DFunLike.congr_fun hcomm F₁
    rwa [show uniqueAlgEquiv k (Fin 1) F₁ = f from AlgEquiv.apply_symm_apply _ f] at happ
  have hnot_sq_fK : ¬ IsSquare (f.map (algebraMap k K)) := fun hsq ↦
    hnot_sq_K (by
      rw [← (uniqueAlgEquiv K (Fin 1)).symm_apply_apply (F₁.map (algebraMap k K)), hmap_u]
      exact hsq.map (uniqueAlgEquiv K (Fin 1)).symm.toMonoidHom)
  have hf_deg : 1 ≤ f.natDegree := by
    by_contra! hlt
    have h0 : f.natDegree = 0 := Nat.lt_one_iff.mp hlt
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.map_C] at hnot_sq_fK
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (algebraMap k K (f.coeff 0))
    exact hnot_sq_fK ⟨Polynomial.C r, by rw [← Polynomial.C_mul, ← hr]⟩
  refine ⟨hf_deg, ?_⟩
  rintro ⟨h, hh⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (algebraMap k K f.leadingCoeff)
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    rintro rfl; simp at hf_deg)
  have hf_eq : f = Polynomial.C f.leadingCoeff * (h * h) := by
    rw [← hh, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne, Polynomial.C_1, one_mul]
  refine hnot_sq_fK ⟨Polynomial.C s * h.map (algebraMap k K), ?_⟩
  rw [hf_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hs, Polynomial.C_mul]
  ring

/-- **Stepanov–Lang–Weil bound for absolutely irreducible plane double-cover curves.** Over a finite
field `L` of odd characteristic (`ringChar L ≠ 2`), if `X_0^2 - f(X_1)` is absolutely irreducible
over `L`, then `1 ≤ f.natDegree` and
`|(Nat.card {(x, y) ∈ L × L | y^2 = f(x)} - |L|)| ≤ 4 * (d + 1)^(3/2) * √|L|`. -/
theorem abs_natCard_doubleCoverCurve_sub_card_le_of_isAbsolutelyIrreducible {L : Type*} [Field L]
    [Finite L] (hchar : ringChar L ≠ 2) {f : Polynomial L}
    (habs : (doubleCoverHypersurface ((uniqueAlgEquiv L (Fin 1)).symm f)).IsAbsolutelyIrreducible) :
    |(Nat.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℝ) - Nat.card L| ≤
      4 * (f.natDegree + 1 : ℝ) * Real.sqrt (f.natDegree + 1) * Real.sqrt (Nat.card L) := by
  obtain ⟨hd, hnsq⟩ := natDegree_pos_and_not_isSquare_of_isAbsolutelyIrreducible_doubleCover habs
  exact Polynomial.abs_natCard_doubleCoverCurve_sub_card_le hchar hd hnsq

/-- **Unconditional two-sided Stepanov–Lang–Weil bound for arbitrary-dimension odd-degree
double-cover hypersurfaces (`Nat.card` form).** Over a finite field `L` of odd characteristic
(`ringChar L ≠ 2`), for `1 ≤ n` and `F ∈ L[X_1, …, X_n]` of odd total degree `d = F.totalDegree`,
`|(Nat.card V(X_0^2 - F) - |L|^n)| ≤ 4 * (d + 1) * √(d + 1) * |L|^(n - 1) * √|L|`. -/
theorem abs_natCard_doubleCoverHypersurface_sub_pow_le {L : Type*} [Field L] [Finite L]
    (hchar : ringChar L ≠ 2) {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) L}
    (hodd : Odd F.totalDegree) :
    |(Nat.card {x : Fin (n + 1) → L // eval x (doubleCoverHypersurface F) = 0} : ℝ) -
        (Nat.card L : ℝ) ^ n| ≤
      4 * (F.totalDegree + 1 : ℝ) * Real.sqrt (F.totalDegree + 1) *
        (Nat.card L : ℝ) ^ (n - 1) * Real.sqrt (Nat.card L) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hcardL : Nat.card L = Fintype.card L := (Fintype.card_eq_nat_card (α := L)).symm
  have hcardH : Nat.card {x : Fin (n + 1) → L // eval x (doubleCoverHypersurface F) = 0} =
      Fintype.card {x : Fin (n + 1) → L // eval x (doubleCoverHypersurface F) = 0} :=
    Fintype.card_eq_nat_card.symm
  rw [hcardL, hcardH]
  set q := Fintype.card L
  set d := F.totalDegree
  have hd_pos : 0 < d := by obtain ⟨k, hk⟩ := hodd; omega
  let ν : (Fin n → L) → ℝ := fun z ↦ (Fintype.card {x₀ : L // x₀ ^ 2 = eval z F} : ℝ)
  have hcard_sum : (Fintype.card {x : Fin (n + 1) → L //
      eval x (doubleCoverHypersurface F) = 0} : ℝ) = ∑ z : Fin n → L, ν z := by
    rw [← Nat.cast_sum]; congr 1; rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨Fin.tail x, ⟨x 0, sub_eq_zero.mp (by rwa [eval_doubleCoverHypersurface] at hx)⟩⟩
        invFun := fun ⟨z, ⟨x₀, hx₀⟩⟩ ↦ ⟨Fin.cons x₀ z, by
          rw [eval_doubleCoverHypersurface, Fin.cons_zero, Fin.tail_cons, sub_eq_zero, hx₀]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.cons_self_tail x)
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by ext <;> simp }
  by_cases hsmall : q < d
  · have hν_le (z : Fin n → L) : ν z ≤ 2 := by
      have hsq := Polynomial.fintypeCard_sqrts_eq hchar (eval z F)
      have hle_int : (Fintype.card {x₀ : L // x₀ ^ 2 = eval z F} : ℤ) ≤ 2 := by
        rw [hsq]
        rcases quadraticChar_isQuadratic L (eval z F) with h | h | h <;> omega
      have hle_nat : Fintype.card {x₀ : L // x₀ ^ 2 = eval z F} ≤ 2 := by exact_mod_cast hle_int
      exact Nat.cast_le.mpr hle_nat
    have htot_le : ∑ z : Fin n → L, ν z ≤ 2 * (q : ℝ) ^ n := by
      calc ∑ z : Fin n → L, ν z ≤ ∑ _z : Fin n → L, (2 : ℝ) :=
            Finset.sum_le_sum fun z _ ↦ hν_le z
        _ = 2 * (q : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, mul_comm, Nat.cast_pow]
    have htot_nonneg : 0 ≤ ∑ z : Fin n → L, ν z :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have habs_le : |(∑ z : Fin n → L, ν z) - (q : ℝ) ^ n| ≤ (q : ℝ) ^ n := by
      rw [abs_le]; constructor <;> linarith
    have hpow_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * Real.sqrt q * Real.sqrt q := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), ← pow_succ, Nat.sub_add_cancel hn]
    have hsqrt_le : Real.sqrt q ≤ 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) := by
      have h1 : Real.sqrt q ≤ Real.sqrt (d + 1 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : q ≤ d + 1))
      have hd1 : (1 : ℝ) ≤ 4 * (d + 1 : ℝ) := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
      calc Real.sqrt q ≤ 1 * Real.sqrt (d + 1 : ℝ) := by linarith
        _ ≤ (4 * (d + 1 : ℝ)) * Real.sqrt (d + 1 : ℝ) :=
          mul_le_mul_of_nonneg_right hd1 (Real.sqrt_nonneg _)
    rw [hcard_sum]
    refine habs_le.trans ?_
    rw [hpow_split]
    calc (q : ℝ) ^ (n - 1) * Real.sqrt q * Real.sqrt q
        ≤ (q : ℝ) ^ (n - 1) * Real.sqrt q * (4 * (d + 1 : ℝ) * Real.sqrt (d + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * (q : ℝ) ^ (n - 1) * Real.sqrt q := by ring
  · push Not at hsmall
    have hF0 : F ≠ 0 := by rintro rfl; simp [d] at hd_pos
    have htop_ne : homogeneousComponent d F ≠ 0 :=
      homogeneousComponent_totalDegree_ne_zero F hF0
    have htop_hom : (homogeneousComponent d F).IsHomogeneous d :=
      homogeneousComponent_isHomogeneous d F
    obtain ⟨v, hv_eval⟩ : ∃ v : Fin n → L, eval v (homogeneousComponent d F) ≠ 0 := by
      by_contra! hall0
      refine htop_ne (htop_hom.eq_zero_of_forall_eval_eq_zero_of_le_card hall0 ?_)
      rw [Cardinal.mk_fintype]; exact_mod_cast hsmall
    have hv_ne : v ≠ 0 := by
      rintro rfl
      have h0 := htop_hom.eval_smul (0 : L) (0 : Fin n → L)
      rw [zero_smul, zero_pow hd_pos.ne', zero_mul] at h0
      exact hv_eval h0
    obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv_ne
    have hline_bound (a : {a : Fin n → L // a i = 0}) :
        |(∑ t : L, ν (a.1 + t • v)) - (q : ℝ)| ≤
          4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q := by
      let g : Polynomial L :=
        aeval (fun j ↦ Polynomial.C (a.1 j) + Polynomial.C (v j) * Polynomial.X) F
      have hg_coeff : g.coeff d = eval v (homogeneousComponent d F) := by
        simpa only [g, aeval_def, Polynomial.algebraMap_eq, RingHom.comp_id, eval₂_id,
          coe_eval₂Hom] using
          coeff_eval₂_C_add_C_mul_X_of_totalDegree_le F (RingHom.id L) a.1 v le_rfl
      have hg_deg_le : g.natDegree ≤ d := by
        simpa only [g, aeval_def, Polynomial.algebraMap_eq, RingHom.comp_id, coe_eval₂Hom] using
          natDegree_eval₂_C_add_C_mul_X_le F (RingHom.id L) a.1 v
      have hg_deg : g.natDegree = d :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hg_deg_le (hg_coeff ▸ hv_eval)
      have hg_odd : Odd (Polynomial.C g.leadingCoeff⁻¹ * g).natDegree := by
        have hlc_ne : g.leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; simp [h0] at hg_deg; omega)
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hg_deg]; exact hodd
      have hg_nsq : ¬ IsSquare (Polynomial.C g.leadingCoeff⁻¹ * g) :=
        Polynomial.not_isSquare_of_odd_natDegree hg_odd
      have hsum_eq : ∑ t : L, ν (a.1 + t • v) =
          (Fintype.card {p : L × L // p.2 ^ 2 = g.eval p.1} : ℝ) := by
        rw [← Nat.cast_sum]; congr 1; rw [← Fintype.card_sigma]
        refine (Fintype.card_congr
          { toFun := fun ⟨⟨t, y⟩, h⟩ ↦ ⟨t, ⟨y, by rwa [eval_aeval_C_add_C_mul_X] at h⟩⟩
            invFun := fun ⟨t, ⟨y, h⟩⟩ ↦ ⟨(t, y), by rwa [eval_aeval_C_add_C_mul_X]⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }).symm
      rw [hsum_eq, ← hg_deg]
      exact Polynomial.abs_card_doubleCoverCurve_sub_card_le hchar (hg_deg ▸ hd_pos) hg_nsq
    rw [hcard_sum]
    calc |(∑ z : Fin n → L, ν z) - (q : ℝ) ^ n|
        ≤ (q : ℝ) ^ (n - 1) * (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) :=
          abs_sum_sub_pow_le_of_parallelLine hvi ν hline_bound
      _ = 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * (q : ℝ) ^ (n - 1) * Real.sqrt q := by ring

/-- `Fintype.card` form of `abs_natCard_doubleCoverHypersurface_sub_pow_le`. -/
theorem abs_card_doubleCoverHypersurface_sub_pow_le {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] (hchar : ringChar L ≠ 2) {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) L}
    (hodd : Odd F.totalDegree) :
    |(Fintype.card {x : Fin (n + 1) → L // eval x (doubleCoverHypersurface F) = 0} : ℝ) -
        (Fintype.card L : ℝ) ^ n| ≤
      4 * (F.totalDegree + 1 : ℝ) * Real.sqrt (F.totalDegree + 1) *
        (Fintype.card L : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card L) := by
  simpa only [Fintype.card_eq_nat_card] using
    abs_natCard_doubleCoverHypersurface_sub_pow_le hchar hn hodd

end DoubleCoverHypersurface

end MvPolynomial

end
