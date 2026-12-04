module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Gårding Hyperbolic Polynomials and Real-Rooted Line Restrictions

Univariate affine line restrictions `P_{x, e}(t) = P(x + t e)` of real multivariate polynomials at
arbitrary variable index type `σ`, homogeneous top-degree coefficient formulas, Gårding
hyperbolicity of degree `m` in direction `e`, the equivalence between complex-root reality and
splitting into real linear factors of exact degree `m` with `P(e) ≠ 0`, multiplicative and
linear-form closure laws, directional derivations and Nuij's first-order hyperbolicity-preserving
operators `P + s ℓ · ∂_e P`, and canonical Lorentzian and elliptic quadratic witnesses, proved
under standard Lean axioms.

## Main declarations

- `PaperLib.MvPolynomial.affineLinePoly`: univariate affine line polynomial
  `P_{x, e}(t) = P(x + t e) ∈ ℝ[X]` with real and complex evaluation formulas
  (`eval_affineLinePoly`, `aeval_complex_affineLinePoly`) and line-parameter shift composition
  (`affineLinePoly_add_smul_left`).
- `PaperLib.MvPolynomial.IsHomogeneous.natDegree_affineLinePoly_le`,
  `PaperLib.MvPolynomial.IsHomogeneous.degree_affineLinePoly_le`,
  `PaperLib.MvPolynomial.IsHomogeneous.coeff_affineLinePoly_self`,
  `PaperLib.MvPolynomial.IsHomogeneous.affineLinePoly_zero_left`: degree bound `≤ m`,
  `x`-independent `t^m`-coefficient `P(e)`, and origin formula `P_{0, e}(t) = P(e) t^m` for
  degree-`m` homogeneous polynomials.
- `PaperLib.MvPolynomial.IsGardingHyperbolic`: Gårding hyperbolicity of homogeneous degree `m`
  in direction `e : σ → ℝ`, together with nonvanishing in direction `e`
  (`IsGardingHyperbolic.eval_dir_ne_zero`), exact line degree `m`
  (`IsGardingHyperbolic.natDegree_affineLinePoly`), and real-splitting characterization
  (`isGardingHyperbolic_iff_eval_ne_zero_and_splits`).
- `PaperLib.MvPolynomial.isGardingHyperbolic_C`, `PaperLib.MvPolynomial.IsGardingHyperbolic.smul`,
  `PaperLib.MvPolynomial.IsGardingHyperbolic.C_mul`,
  `PaperLib.MvPolynomial.IsGardingHyperbolic.neg`, `PaperLib.MvPolynomial.IsGardingHyperbolic.mul`,
  `PaperLib.MvPolynomial.IsGardingHyperbolic.pow`,
  `PaperLib.MvPolynomial.isGardingHyperbolic_of_isHomogeneous_one`,
  `PaperLib.MvPolynomial.isGardingHyperbolic_X`, `PaperLib.MvPolynomial.isGardingHyperbolic_X_pow`:
  algebraic closure and linear-form / pure-power hyperbolicity constructors.
- `PaperLib.MvPolynomial.dirDerivation`, `PaperLib.MvPolynomial.affineLinePoly_dirDerivation`,
  `PaperLib.MvPolynomial.IsHomogeneous.dirDerivation`,
  `PaperLib.MvPolynomial.IsHomogeneous.dirDerivation_eq_zero`,
  `PaperLib.MvPolynomial.dirDerivation_single`,
  `PaperLib.MvPolynomial.IsGardingHyperbolic.add_mul_dirDerivation`: directional derivation `∂_e`
  on `MvPolynomial σ ℝ` and Nuij's first-order hyperbolicity preservation theorem.
- `PaperLib.MvPolynomial.isGardingHyperbolic_lorentz_fin_three`,
  `PaperLib.MvPolynomial.not_isGardingHyperbolic_elliptic_fin_two`: Lorentzian
  `X_0^2 - X_1^2 - X_2^2` hyperbolicity witness versus elliptic `X_0^2 + X_1^2` non-hyperbolicity
  witness.

## References

- L. Gårding, *An inequality for hyperbolic polynomials*, J. Math. Mech. **8** (1959), 957–965,
  `doi:10.1512/iumj.1959.8.58061`.
- W. Nuij, *A note on hyperbolic polynomials*, Math. Scand. **23** (1968), 69–72,
  `doi:10.7146/math.scand.a-10898`.
- D. G. Wagner, *Multivariate stable polynomials: theory and applications*, Bull. Amer. Math. Soc.
  (N.S.) **48** (2011), no. 1, 53–84, `doi:10.1090/s0273-0979-2010-01321-5`.
-/

public section

open scoped Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Affine line polynomials -/

section AffineLinePoly

variable {σ : Type*}

/-- The univariate affine line restriction `P_{x, e}(t) = P(x + t e) ∈ ℝ[X]` of a real
multivariate polynomial `P` through `x : σ → ℝ` in direction `e : σ → ℝ`, obtained by substituting
`X_i ↦ x_i + e_i X` for each `i : σ`. -/
noncomputable def affineLinePoly (P : MvPolynomial σ ℝ) (x e : σ → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) P

/-- Definitional unfolding of `PaperLib.MvPolynomial.affineLinePoly`. -/
lemma affineLinePoly_def (P : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly P x e =
      MvPolynomial.aeval
        (fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) P := by
  rfl

/-- The affine line restriction of `0` is `0`. -/
@[simp, grind =]
lemma affineLinePoly_zero (x e : σ → ℝ) :
    affineLinePoly (0 : MvPolynomial σ ℝ) x e = 0 := by
  simp [affineLinePoly_def]

/-- The affine line restriction of `1` is `1`. -/
@[simp, grind =]
lemma affineLinePoly_one (x e : σ → ℝ) :
    affineLinePoly (1 : MvPolynomial σ ℝ) x e = 1 := by
  simp [affineLinePoly_def]

/-- The affine line restriction of a constant `C c` is `Polynomial.C c`. -/
@[simp, grind =]
lemma affineLinePoly_C (c : ℝ) (x e : σ → ℝ) :
    affineLinePoly (C c : MvPolynomial σ ℝ) x e = Polynomial.C c := by
  simp [affineLinePoly_def]

/-- The affine line restriction of `X i` is `x_i + e_i X`. -/
@[simp, grind =]
lemma affineLinePoly_X (i : σ) (x e : σ → ℝ) :
    affineLinePoly (X i : MvPolynomial σ ℝ) x e =
      Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X := by
  simp [affineLinePoly_def]

/-- `PaperLib.MvPolynomial.affineLinePoly` preserves addition. -/
lemma affineLinePoly_add (P Q : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly (P + Q) x e = affineLinePoly P x e + affineLinePoly Q x e :=
  map_add _ P Q

/-- `PaperLib.MvPolynomial.affineLinePoly` preserves subtraction. -/
lemma affineLinePoly_sub (P Q : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly (P - Q) x e = affineLinePoly P x e - affineLinePoly Q x e :=
  map_sub _ P Q

/-- `PaperLib.MvPolynomial.affineLinePoly` preserves negation. -/
lemma affineLinePoly_neg (P : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly (-P) x e = -affineLinePoly P x e :=
  map_neg _ P

/-- `PaperLib.MvPolynomial.affineLinePoly` preserves multiplication. -/
lemma affineLinePoly_mul (P Q : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly (P * Q) x e = affineLinePoly P x e * affineLinePoly Q x e :=
  map_mul _ P Q

/-- `PaperLib.MvPolynomial.affineLinePoly` preserves natural-number powers. -/
lemma affineLinePoly_pow (P : MvPolynomial σ ℝ) (n : ℕ) (x e : σ → ℝ) :
    affineLinePoly (P ^ n) x e = affineLinePoly P x e ^ n :=
  map_pow _ P n

/-- `PaperLib.MvPolynomial.affineLinePoly` commutes with real scalar multiplication. -/
lemma affineLinePoly_smul (c : ℝ) (P : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly (c • P) x e = c • affineLinePoly P x e :=
  map_smul _ c P

/-- Real evaluation of `affineLinePoly P x e` at `t : ℝ` equals `P(x + t • e)`. -/
@[simp, grind =]
theorem eval_affineLinePoly (P : MvPolynomial σ ℝ) (x e : σ → ℝ) (t : ℝ) :
    (affineLinePoly P x e).eval t = MvPolynomial.eval (x + t • e) P :=
  eval_aeval_C_add_C_mul_X P x e t

/-- Complex evaluation of `affineLinePoly P x e` at `z : ℂ` evaluates `P` at
`i ↦ x_i + e_i z`. -/
@[simp, grind =]
theorem aeval_complex_affineLinePoly (P : MvPolynomial σ ℝ) (x e : σ → ℝ) (z : ℂ) :
    (affineLinePoly P x e).aeval z =
      MvPolynomial.aeval (fun i ↦ (x i : ℂ) + (e i : ℂ) * z) P := by
  have h := comp_aeval_apply
    (f := fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X)
    (Polynomial.aeval z : ℝ[X] →ₐ[ℝ] ℂ) P
  simpa only [affineLinePoly_def, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap] using h

/-- Shifting the base point along `e` by `s • e` composes `affineLinePoly P x e` with
`X + C s`. -/
theorem affineLinePoly_add_smul_left (P : MvPolynomial σ ℝ) (x e : σ → ℝ) (s : ℝ) :
    affineLinePoly P (x + s • e) e =
      (affineLinePoly P x e).comp (Polynomial.X + Polynomial.C s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [affineLinePoly_add, Polynomial.add_comp, hP, hQ]
  | mul_X P i hP =>
    simp only [affineLinePoly_mul, affineLinePoly_X, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.C_comp, Polynomial.X_comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP]
    congr 1
    rw [map_add, map_mul]
    ring

end AffineLinePoly

/-! ### Homogeneous line-polynomial degree and top coefficient -/

section HomogeneousLine

variable {σ : Type*} {P : MvPolynomial σ ℝ} {m : ℕ}

/-- If `P` is homogeneous of degree `m`, then `(affineLinePoly P x e).natDegree ≤ m`. -/
theorem IsHomogeneous.natDegree_affineLinePoly_le (hP : P.IsHomogeneous m) (x e : σ → ℝ) :
    (affineLinePoly P x e).natDegree ≤ m := by
  have hle := natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id ℝ) x e
  rw [RingHom.comp_id] at hle
  rw [affineLinePoly_def, aeval_def, Polynomial.algebraMap_eq, ← coe_eval₂Hom]
  exact hle.trans hP.totalDegree_le

/-- If `P` is homogeneous of degree `m`, then `(affineLinePoly P x e).degree ≤ m`. -/
theorem IsHomogeneous.degree_affineLinePoly_le (hP : P.IsHomogeneous m) (x e : σ → ℝ) :
    (affineLinePoly P x e).degree ≤ m :=
  Polynomial.degree_le_of_natDegree_le (IsHomogeneous.natDegree_affineLinePoly_le hP x e)

/-- For `P` homogeneous of degree `m`, the `t^m`-coefficient of `affineLinePoly P x e` equals
`P(e)` independently of `x`. -/
theorem IsHomogeneous.coeff_affineLinePoly_self (hP : P.IsHomogeneous m) (x e : σ → ℝ) :
    (affineLinePoly P x e).coeff m = MvPolynomial.eval e P := by
  have hcoeff := coeff_eval₂_C_add_C_mul_X_of_totalDegree_le P (RingHom.id ℝ) x e hP.totalDegree_le
  simpa only [affineLinePoly_def, aeval_def, Polynomial.algebraMap_eq, RingHom.comp_id,
    coe_eval₂Hom, homogeneousComponent_eq_self hP, eval₂_id] using hcoeff

/-- At the origin `x = 0`, the line polynomial of a degree-`m` homogeneous polynomial `P` is the
monomial `P(e) X^m`. -/
theorem IsHomogeneous.affineLinePoly_zero_left (hP : P.IsHomogeneous m) (e : σ → ℝ) :
    affineLinePoly P 0 e = Polynomial.C (MvPolynomial.eval e P) * Polynomial.X ^ m := by
  ext n
  have h0 : affineLinePoly P 0 e =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (e i) * Polynomial.X) P := by
    simp [affineLinePoly_def]
  rw [h0, coeff_aeval_C_mul_X, homogeneousComponent_of_mem hP, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  split_ifs with hnm <;> simp

end HomogeneousLine

/-! ### Gårding hyperbolicity and real-splitting equivalence -/

section GardingHyperbolic

variable {σ : Type*}

private lemma splits_iff_forall_aeval_im_eq_zero {f : ℝ[X]} (hf : f ≠ 0) :
    f.Splits ↔ ∀ z : ℂ, f.aeval z = 0 → z.im = 0 := by
  refine ⟨fun hs z hz ↦ ?_, fun him ↦ ?_⟩
  · have hroot : (f.map (algebraMap ℝ ℂ)).IsRoot z := by
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    obtain ⟨r, rfl⟩ := hs.mem_range_of_isRoot hf hroot
    exact Complex.ofReal_im r
  · refine Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
    have haeval : f.aeval z = 0 := by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using
        Polynomial.isRoot_of_mem_roots hz
    exact ⟨z.re, Complex.ext rfl (him z haeval).symm⟩

/-- A multivariate real polynomial `P : MvPolynomial σ ℝ` is *Gårding hyperbolic* of degree `m`
with respect to direction `e : σ → ℝ` if `P` is homogeneous of total degree `m` and every complex
root of every affine line restriction `affineLinePoly P x e` is real. -/
def IsGardingHyperbolic (m : ℕ) (e : σ → ℝ) (P : MvPolynomial σ ℝ) : Prop :=
  P.IsHomogeneous m ∧
    ∀ (x : σ → ℝ) (z : ℂ), (affineLinePoly P x e).aeval z = 0 → z.im = 0

/-- Definitional unfolding of `PaperLib.MvPolynomial.IsGardingHyperbolic`. -/
lemma isGardingHyperbolic_def (m : ℕ) (e : σ → ℝ) (P : MvPolynomial σ ℝ) :
    IsGardingHyperbolic m e P ↔
      P.IsHomogeneous m ∧
        ∀ (x : σ → ℝ) (z : ℂ), (affineLinePoly P x e).aeval z = 0 → z.im = 0 := by
  rfl

/-- Characterization of `PaperLib.MvPolynomial.IsGardingHyperbolic` by homogeneity and reality of
complex line roots. -/
@[grind =]
theorem isGardingHyperbolic_iff {m : ℕ} {e : σ → ℝ} {P : MvPolynomial σ ℝ} :
    IsGardingHyperbolic m e P ↔
      P.IsHomogeneous m ∧
        ∀ (x : σ → ℝ) (z : ℂ), (affineLinePoly P x e).aeval z = 0 → z.im = 0 := by
  rfl

namespace IsGardingHyperbolic

variable {P Q : MvPolynomial σ ℝ} {m m' : ℕ} {e : σ → ℝ}

/-- A Gårding hyperbolic polynomial of degree `m` is homogeneous of degree `m`. -/
theorem isHomogeneous (hP : IsGardingHyperbolic m e P) : P.IsHomogeneous m :=
  hP.1

/-- Every complex zero `z` of `affineLinePoly P x e` has vanishing imaginary part. -/
theorem im_eq_zero_of_aeval_affineLinePoly_eq_zero (hP : IsGardingHyperbolic m e P)
    {x : σ → ℝ} {z : ℂ} (hz : (affineLinePoly P x e).aeval z = 0) : z.im = 0 :=
  hP.2 x z hz

/-- Every Gårding hyperbolic polynomial in direction `e` satisfies `P(e) ≠ 0` (for all `m : ℕ`,
including `m = 0`), witnessed by evaluating `P_{0, e}(z) = P(e) z^m` at `z = i`. -/
theorem eval_dir_ne_zero (hP : IsGardingHyperbolic m e P) : MvPolynomial.eval e P ≠ 0 := by
  intro he
  have hzero : (affineLinePoly P 0 e).aeval Complex.I = 0 := by
    rw [IsHomogeneous.affineLinePoly_zero_left hP.isHomogeneous, he, map_zero, zero_mul, map_zero]
  have him := hP.im_eq_zero_of_aeval_affineLinePoly_eq_zero hzero
  exact one_ne_zero (Complex.I_im.symm.trans him)

/-- Every Gårding hyperbolic polynomial is nonzero. -/
theorem ne_zero (hP : IsGardingHyperbolic m e P) : P ≠ 0 := by
  rintro rfl
  exact hP.eval_dir_ne_zero (map_zero _)

/-- Every affine line restriction `affineLinePoly P x e` of a Gårding hyperbolic polynomial is
nonzero. -/
theorem affineLinePoly_ne_zero (hP : IsGardingHyperbolic m e P) (x : σ → ℝ) :
    affineLinePoly P x e ≠ 0 := by
  intro hx
  apply hP.eval_dir_ne_zero
  rw [← IsHomogeneous.coeff_affineLinePoly_self hP.isHomogeneous x e, hx, Polynomial.coeff_zero]

/-- Every affine line restriction `affineLinePoly P x e` of a degree-`m` Gårding hyperbolic
polynomial has exact degree `m`. -/
theorem natDegree_affineLinePoly (hP : IsGardingHyperbolic m e P) (x : σ → ℝ) :
    (affineLinePoly P x e).natDegree = m :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (IsHomogeneous.natDegree_affineLinePoly_le hP.isHomogeneous x e)
    (IsHomogeneous.coeff_affineLinePoly_self hP.isHomogeneous x e ▸ hP.eval_dir_ne_zero)

/-- Every affine line restriction `affineLinePoly P x e` of a Gårding hyperbolic polynomial has
leading coefficient `P(e)`. -/
theorem leadingCoeff_affineLinePoly (hP : IsGardingHyperbolic m e P) (x : σ → ℝ) :
    (affineLinePoly P x e).leadingCoeff = MvPolynomial.eval e P := by
  rw [Polynomial.leadingCoeff, hP.natDegree_affineLinePoly,
    IsHomogeneous.coeff_affineLinePoly_self hP.isHomogeneous]

/-- Every affine line restriction `affineLinePoly P x e` of a Gårding hyperbolic polynomial splits
into linear factors over `ℝ`. -/
theorem splits_affineLinePoly (hP : IsGardingHyperbolic m e P) (x : σ → ℝ) :
    (affineLinePoly P x e).Splits :=
  (splits_iff_forall_aeval_im_eq_zero (hP.affineLinePoly_ne_zero x)).mpr (hP.2 x)

end IsGardingHyperbolic

/-- Splitting characterization of Gårding hyperbolicity: `P` is Gårding hyperbolic of degree `m` in
direction `e` if and only if `P` is homogeneous of degree `m`, `P(e) ≠ 0`, and every real line
restriction `affineLinePoly P x e` splits over `ℝ`. -/
theorem isGardingHyperbolic_iff_eval_ne_zero_and_splits {P : MvPolynomial σ ℝ} {m : ℕ}
    {e : σ → ℝ} :
    IsGardingHyperbolic m e P ↔
      P.IsHomogeneous m ∧ MvPolynomial.eval e P ≠ 0 ∧
        ∀ x : σ → ℝ, (affineLinePoly P x e).Splits := by
  refine ⟨fun hP ↦ ⟨hP.isHomogeneous, hP.eval_dir_ne_zero, hP.splits_affineLinePoly⟩, ?_⟩
  rintro ⟨hP, he, hsp⟩
  refine ⟨hP, fun x z hz ↦ ?_⟩
  have hne : affineLinePoly P x e ≠ 0 := by
    intro hx
    apply he
    rw [← IsHomogeneous.coeff_affineLinePoly_self hP x e, hx, Polynomial.coeff_zero]
  exact (splits_iff_forall_aeval_im_eq_zero hne).mp (hsp x) z hz

/-- Every nonzero real constant `C c` is Gårding hyperbolic of degree `0` in any direction `e`. -/
theorem isGardingHyperbolic_C {c : ℝ} (hc : c ≠ 0) (e : σ → ℝ) :
    IsGardingHyperbolic 0 e (C c : MvPolynomial σ ℝ) := by
  refine ⟨isHomogeneous_C σ c, fun x z hz ↦ ?_⟩
  rw [affineLinePoly_C, Polynomial.aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_eq_zero] at hz
  exact absurd hz hc

/-- Scaling a Gårding hyperbolic polynomial by a nonzero real scalar `c` preserves Gårding
hyperbolicity. -/
theorem IsGardingHyperbolic.smul {P : MvPolynomial σ ℝ} {m : ℕ} {e : σ → ℝ}
    (hP : IsGardingHyperbolic m e P) {c : ℝ} (hc : c ≠ 0) :
    IsGardingHyperbolic m e (c • P) := by
  refine ⟨(homogeneousSubmodule σ ℝ m).smul_mem c hP.isHomogeneous, fun x z hz ↦ ?_⟩
  rw [affineLinePoly_smul, map_smul, Algebra.smul_def, Complex.coe_algebraMap,
    mul_eq_zero] at hz
  exact hP.im_eq_zero_of_aeval_affineLinePoly_eq_zero
    (hz.resolve_left (Complex.ofReal_ne_zero.mpr hc))

/-- Left multiplication by a nonzero constant polynomial `C c` preserves Gårding hyperbolicity. -/
theorem IsGardingHyperbolic.C_mul {P : MvPolynomial σ ℝ} {m : ℕ} {e : σ → ℝ}
    (hP : IsGardingHyperbolic m e P) {c : ℝ} (hc : c ≠ 0) :
    IsGardingHyperbolic m e (C c * P) := by
  simpa only [C_mul'] using hP.smul hc

/-- Negating a Gårding hyperbolic polynomial preserves Gårding hyperbolicity. -/
theorem IsGardingHyperbolic.neg {P : MvPolynomial σ ℝ} {m : ℕ} {e : σ → ℝ}
    (hP : IsGardingHyperbolic m e P) :
    IsGardingHyperbolic m e (-P) := by
  simpa only [neg_one_smul] using hP.smul (neg_ne_zero.mpr one_ne_zero)

/-- The product of two polynomials Gårding hyperbolic of degrees `m` and `m'` in the same direction
`e` is Gårding hyperbolic of degree `m + m'` in direction `e`. -/
theorem IsGardingHyperbolic.mul {P Q : MvPolynomial σ ℝ} {m m' : ℕ} {e : σ → ℝ}
    (hP : IsGardingHyperbolic m e P) (hQ : IsGardingHyperbolic m' e Q) :
    IsGardingHyperbolic (m + m') e (P * Q) := by
  refine ⟨hP.isHomogeneous.mul hQ.isHomogeneous, fun x z hz ↦ ?_⟩
  rw [affineLinePoly_mul, map_mul, mul_eq_zero] at hz
  exact hz.elim hP.im_eq_zero_of_aeval_affineLinePoly_eq_zero
    hQ.im_eq_zero_of_aeval_affineLinePoly_eq_zero

/-- Raising a degree-`m` Gårding hyperbolic polynomial to the `k`-th power yields a Gårding
hyperbolic polynomial of degree `m * k`. -/
theorem IsGardingHyperbolic.pow {P : MvPolynomial σ ℝ} {m : ℕ} {e : σ → ℝ}
    (hP : IsGardingHyperbolic m e P) (k : ℕ) :
    IsGardingHyperbolic (m * k) e (P ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, mul_zero, map_one] using isGardingHyperbolic_C one_ne_zero e
  | succ k ih =>
    simpa only [pow_succ, mul_add, mul_one] using ih.mul hP

/-- Any homogeneous linear form `ℓ` of degree `1` satisfying `ℓ(e) ≠ 0` is Gårding hyperbolic of
degree `1` with respect to `e`. -/
theorem isGardingHyperbolic_of_isHomogeneous_one {ℓ : MvPolynomial σ ℝ} {e : σ → ℝ}
    (hℓ : ℓ.IsHomogeneous 1) (he : MvPolynomial.eval e ℓ ≠ 0) :
    IsGardingHyperbolic 1 e ℓ :=
  isGardingHyperbolic_iff_eval_ne_zero_and_splits.mpr
    ⟨hℓ, he, fun x ↦
      Polynomial.Splits.of_natDegree_le_one (IsHomogeneous.natDegree_affineLinePoly_le hℓ x e)⟩

/-- A coordinate variable `X i` is Gårding hyperbolic of degree `1` in direction `e` whenever
`e i ≠ 0`. -/
theorem isGardingHyperbolic_X {i : σ} {e : σ → ℝ} (hi : e i ≠ 0) :
    IsGardingHyperbolic 1 e (X i : MvPolynomial σ ℝ) :=
  isGardingHyperbolic_of_isHomogeneous_one (isHomogeneous_X ℝ i) (by simpa only [eval_X] using hi)

/-- A pure coordinate power `X i ^ m` is Gårding hyperbolic of degree `m` in direction `e` whenever
`e i ≠ 0`. -/
theorem isGardingHyperbolic_X_pow {i : σ} {e : σ → ℝ} (hi : e i ≠ 0) (m : ℕ) :
    IsGardingHyperbolic m e (X i ^ m : MvPolynomial σ ℝ) := by
  simpa only [one_mul] using (isGardingHyperbolic_X hi).pow m

end GardingHyperbolic

/-! ### Directional derivation and Nuij's first-order operators -/

section DirDerivation

variable {σ : Type*}

/-- The directional derivation `∂_e = ∑_i e_i ∂ / ∂X_i` on `MvPolynomial σ ℝ` sending each
generator `X i` to `C (e i)`. -/
noncomputable def dirDerivation (e : σ → ℝ) :
    Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ) :=
  MvPolynomial.mkDerivation ℝ (fun i ↦ MvPolynomial.C (e i))

/-- Definitional unfolding of `PaperLib.MvPolynomial.dirDerivation`. -/
lemma dirDerivation_def (e : σ → ℝ) :
    dirDerivation e = MvPolynomial.mkDerivation ℝ (fun i ↦ MvPolynomial.C (e i)) := by
  rfl

/-- `dirDerivation e` sends the coordinate variable `X i` to `C (e i)`. -/
@[simp, grind =]
lemma dirDerivation_X (e : σ → ℝ) (i : σ) :
    dirDerivation e (X i) = C (e i) := by
  simp [dirDerivation_def]

/-- `dirDerivation e` annihilates constant polynomials `C c`. -/
@[grind =]
lemma dirDerivation_C (e : σ → ℝ) (c : ℝ) :
    dirDerivation e (C c) = 0 :=
  derivation_C (dirDerivation e) c

/-- Restricting the directional derivative `dirDerivation e P` to the affine line `x + t e` yields
the formal univariate derivative of `affineLinePoly P x e`. -/
theorem affineLinePoly_dirDerivation (P : MvPolynomial σ ℝ) (x e : σ → ℝ) :
    affineLinePoly (dirDerivation e P) x e = (affineLinePoly P x e).derivative := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [map_add, affineLinePoly_add, hP, hQ]
  | mul_X P i hP =>
    simp only [(dirDerivation e).leibniz, smul_eq_mul, dirDerivation_X, affineLinePoly_add,
      affineLinePoly_mul, affineLinePoly_C, affineLinePoly_X, hP, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X]
    ring

/-- The directional derivation `dirDerivation e` lowers homogeneous degree from `m + 1` to `m`. -/
theorem IsHomogeneous.dirDerivation {P : MvPolynomial σ ℝ} {m : ℕ}
    (hP : P.IsHomogeneous (m + 1)) (e : σ → ℝ) :
    (PaperLib.MvPolynomial.dirDerivation e P).IsHomogeneous m := by
  classical
  rw [P.as_sum, map_sum]
  refine _root_.MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hd_deg : d.degree = m + 1 :=
    not_ne_iff.mp fun hne ↦ mem_support_iff.mp hd (hP.coeff_eq_zero hne)
  rw [dirDerivation_def, mkDerivation_monomial, Finsupp.smul_sum, Finsupp.sum]
  refine _root_.MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have hle : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hsub_deg : (d - Finsupp.single i 1).degree = m := by
    have hadd : (d - Finsupp.single i 1).degree + (Finsupp.single i 1).degree = d.degree := by
      rw [← map_add, tsub_add_cancel_of_le hle]
    rw [Finsupp.degree_single, hd_deg] at hadd
    omega
  change (P.coeff d • (monomial (d - Finsupp.single i 1) (d i : ℝ) * C (e i))).IsHomogeneous m
  rw [mul_comm _ (C (e i))]
  exact (homogeneousSubmodule σ ℝ m).smul_mem (P.coeff d)
    ((isHomogeneous_monomial (d i : ℝ) hsub_deg).C_mul (e i))

/-- On homogeneous polynomials of degree `0`, `dirDerivation e` vanishes identically. -/
theorem IsHomogeneous.dirDerivation_eq_zero {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous 0) (e : σ → ℝ) :
    PaperLib.MvPolynomial.dirDerivation e P = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hP)]
  exact dirDerivation_C e (P.coeff 0)

/-- Along the `i`-th coordinate basis vector `Pi.single i 1`, `dirDerivation` coincides with the
formal partial derivative `pderiv i`. -/
theorem dirDerivation_single [DecidableEq σ] (i : σ) :
    dirDerivation (Pi.single i (1 : ℝ)) = pderiv i := by
  ext j
  obtain rfl | hne := eq_or_ne j i
  · simp
  · simp [hne]

private lemma affineLinePoly_eq_C_of_isHomogeneous_one_of_eval_eq_zero
    {ℓ : MvPolynomial σ ℝ} {e : σ → ℝ} (hℓ : ℓ.IsHomogeneous 1)
    (hℓe : MvPolynomial.eval e ℓ = 0) (x : σ → ℝ) :
    affineLinePoly ℓ x e = Polynomial.C (MvPolynomial.eval x ℓ) := by
  have hdeg : (affineLinePoly ℓ x e).natDegree ≤ 1 :=
    IsHomogeneous.natDegree_affineLinePoly_le hℓ x e
  have hc1 : (affineLinePoly ℓ x e).coeff 1 = 0 :=
    (IsHomogeneous.coeff_affineLinePoly_self hℓ x e).trans hℓe
  have hc0 : (affineLinePoly ℓ x e).coeff 0 = MvPolynomial.eval x ℓ := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_affineLinePoly, zero_smul, add_zero]
  ext n
  rcases n with _ | _ | n
  · simp [hc0]
  · simp [hc1]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_C_of_ne_zero (by omega)]

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma im_eq_zero_of_splits_of_aeval_add_mul_derivative_eq_zero {q : ℝ[X]}
    (hq0 : q ≠ 0) (hq : q.Splits) (c : ℝ) {z : ℂ}
    (hz : (q + Polynomial.C c * q.derivative).aeval z = 0) : z.im = 0 := by
  by_contra hz_im
  have hqz : q.aeval z ≠ 0 := fun h0 ↦
    hz_im ((splits_iff_forall_aeval_im_eq_zero hq0).mp hq z h0)
  have hlin : q.aeval z + (c : ℂ) * q.derivative.aeval z = 0 := by
    simpa only [map_add, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap] using hz
  have hc : c ≠ 0 := by
    rintro rfl
    simp [hqz] at hlin
  have hdeg : q.natDegree ≠ 0 := fun hd0 ↦ by
    rw [Polynomial.derivative_of_natDegree_zero hd0, map_zero, mul_zero, add_zero] at hlin
    exact hqz hlin
  let qℂ : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hqℂ_eval : qℂ.eval z = q.aeval z := Polynomial.eval_map_algebraMap q z
  have hqℂ_deriv : qℂ.derivative.eval z = q.derivative.aeval z := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
  have hqℂ_ne : qℂ.eval z ≠ 0 := hqℂ_eval ▸ hqz
  have hlog : qℂ.derivative.eval z / qℂ.eval z =
      (q.roots.map fun r : ℝ ↦ (1 : ℂ) / (z - (r : ℂ))).sum := by
    rw [(hq.map (algebraMap ℝ ℂ)).eval_derivative_div_eval_of_ne_zero hqℂ_ne,
      hq.roots_map (algebraMap ℝ ℂ), Multiset.map_map]
    rfl
  have hmul_eq : (c : ℂ) * (qℂ.derivative.eval z / qℂ.eval z) = -1 := by
    rw [mul_div_assoc', hqℂ_deriv, hqℂ_eval, eq_neg_of_add_eq_zero_right hlin,
      neg_div, div_self hqz]
  have him_zero : (qℂ.derivative.eval z / qℂ.eval z).im = 0 := by
    have h1 := congr_arg Complex.im hmul_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.neg_im, Complex.one_im, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  have him_sum : ((q.roots.map fun r : ℝ ↦ (1 : ℂ) / (z - (r : ℂ))).sum).im =
      -z.im * (q.roots.map fun r : ℝ ↦ (Complex.normSq (z - (r : ℂ)))⁻¹).sum := by
    rw [im_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp [Complex.inv_im, div_eq_mul_inv]
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero (hq.roots_ne_zero hdeg)
  have hpos_term : ∀ r : ℝ, 0 < (Complex.normSq (z - (r : ℂ)))⁻¹ := fun r ↦ by
    refine inv_pos.mpr (Complex.normSq_pos.mpr fun hsub ↦ hz_im ?_)
    have him_sub := congr_arg Complex.im hsub
    simpa using him_sub
  have hsum_pos : 0 < (q.roots.map fun r : ℝ ↦ (Complex.normSq (z - (r : ℂ)))⁻¹).sum :=
    lt_of_lt_of_le (hpos_term r₀)
      (Multiset.single_le_sum (fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
        exact (hpos_term r).le) _ (Multiset.mem_map_of_mem _ hr₀))
  have him_ne : ((q.roots.map fun r : ℝ ↦ (1 : ℂ) / (z - (r : ℂ))).sum).im ≠ 0 := by
    rw [him_sum]
    exact mul_ne_zero (neg_ne_zero.mpr hz_im) hsum_pos.ne'
  exact him_ne (hlog ▸ him_zero)

/-- Nuij's first-order hyperbolicity-preserving operator: if `P` is Gårding hyperbolic of degree
`m` in direction `e` and `ℓ` is a homogeneous linear form of degree `1` satisfying `ℓ(e) = 0`, then
`P + C s * ℓ * dirDerivation e P` is Gårding hyperbolic of degree `m` in direction `e` for every
`s : ℝ`. -/
theorem IsGardingHyperbolic.add_mul_dirDerivation {P ℓ : MvPolynomial σ ℝ} {m : ℕ} {e : σ → ℝ}
    (hP : IsGardingHyperbolic m e P) (hℓ : ℓ.IsHomogeneous 1)
    (hℓe : MvPolynomial.eval e ℓ = 0) (s : ℝ) :
    IsGardingHyperbolic m e (P + MvPolynomial.C s * ℓ * dirDerivation e P) := by
  have hhom : (P + MvPolynomial.C s * ℓ * dirDerivation e P).IsHomogeneous m := by
    rcases m with _ | k
    · rw [IsHomogeneous.dirDerivation_eq_zero hP.isHomogeneous e, mul_zero, add_zero]
      exact hP.isHomogeneous
    · have hterm : (MvPolynomial.C s * ℓ * dirDerivation e P).IsHomogeneous (k + 1) := by
        simpa only [Nat.add_comm 1 k] using
          (hℓ.C_mul s).mul (IsHomogeneous.dirDerivation hP.isHomogeneous e)
      exact hP.isHomogeneous.add hterm
  refine ⟨hhom, fun x z hz ↦ ?_⟩
  have hline : affineLinePoly (P + MvPolynomial.C s * ℓ * dirDerivation e P) x e =
      affineLinePoly P x e +
        Polynomial.C (s * MvPolynomial.eval x ℓ) * (affineLinePoly P x e).derivative := by
    rw [affineLinePoly_add, affineLinePoly_mul, affineLinePoly_mul, affineLinePoly_C,
      affineLinePoly_eq_C_of_isHomogeneous_one_of_eval_eq_zero hℓ hℓe x,
      affineLinePoly_dirDerivation, ← Polynomial.C_mul]
  rw [hline] at hz
  exact im_eq_zero_of_splits_of_aeval_add_mul_derivative_eq_zero
    (hP.affineLinePoly_ne_zero x) (hP.splits_affineLinePoly x) (s * MvPolynomial.eval x ℓ) hz

end DirDerivation

/-! ### Canonical Lorentzian and elliptic witnesses -/

section Witnesses

/-- On `ℝ³`, the Lorentzian quadratic form `X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2` is Gårding hyperbolic of
degree `2` in direction `e_0 = (1, 0, 0)`. -/
theorem isGardingHyperbolic_lorentz_fin_three :
    IsGardingHyperbolic 2 (Pi.single 0 1)
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 :
        MvPolynomial (Fin 3) ℝ) := by
  refine ⟨((isHomogeneous_X_pow (0 : Fin 3) 2).sub (isHomogeneous_X_pow 1 2)).sub
    (isHomogeneous_X_pow 2 2), fun x z hz ↦ ?_⟩
  have heval : ((x 0 : ℂ) + z) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 = 0 := by
    simpa [aeval_complex_affineLinePoly, Pi.single_apply] using hz
  set w : ℂ := (x 0 : ℂ) + z
  have hre : w.re * w.re - w.im * w.im - x 1 * x 1 - x 2 * x 2 = 0 := by
    simpa [sq, Complex.sub_re, Complex.mul_re] using congr_arg Complex.re heval
  have him : w.re * w.im + w.im * w.re = 0 := by
    simpa [sq, Complex.sub_im, Complex.mul_im] using congr_arg Complex.im heval
  have hwim : w.im = z.im := by simp [w]
  have hmul : w.re = 0 ∨ w.im = 0 := by
    have h2 : 2 * (w.re * w.im) = 0 := by linarith
    exact mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  rcases hmul with hwre | hw0
  · rw [hwre] at hre
    nlinarith [hwim]
  · exact hwim ▸ hw0

/-- On `ℝ²`, the elliptic quadratic form `X 0 ^ 2 + X 1 ^ 2` is not Gårding hyperbolic of degree
`2` in direction `e_0 = (1, 0)`, since at `x = (0, 1)` its line polynomial `t^2 + 1` vanishes at
`i`. -/
theorem not_isGardingHyperbolic_elliptic_fin_two :
    ¬ IsGardingHyperbolic 2 (Pi.single 0 1)
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
  intro h
  have hz : (affineLinePoly
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
      (Pi.single 1 1) (Pi.single 0 1)).aeval Complex.I = 0 := by
    simp [aeval_complex_affineLinePoly, Pi.single_apply]
  have him := h.im_eq_zero_of_aeval_affineLinePoly_eq_zero hz
  exact one_ne_zero (Complex.I_im.symm.trans him)

end Witnesses

end PaperLib.MvPolynomial
