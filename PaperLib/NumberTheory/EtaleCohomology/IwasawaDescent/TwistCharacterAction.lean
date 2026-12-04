module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.Topology.Algebra.LinearTopology
public import TauCeti.NumberTheory.Padics.PrincipalUnits

/-!
# Character-Twist Actions on Polynomials and Formal Power Series

In the Iwasawa theory of $\mathbb{Z}_p$-extensions and étale cohomology over cyclotomic towers
(Soulé 1999, §1.2–1.3, Neukirch–Schmidt–Wingberg 2008, §5.3, §10.3, Washington 1997, §7.1, §13.2),
identifying the canonical topological generator $\gamma_0$ of $\Gamma \simeq \mathbb{Z}_p$ with the
formal group-like element $1 + X$ translates the $i$-th character twist ($i \in \mathbb{Z}$) by a
unit $u = \kappa(\gamma_0)$ into the coordinate substitution $1 + X \mapsto u^i (1 + X)$, or
equivalently $X \mapsto u^i (1 + X) - 1$.

This module constructs the foundational polynomial and formal power-series character-twist
automorphisms, proves their group-action, root-shifting, monic-normalization, quotient, and
cyclotomic norm laws, and exhibits concrete realizations and central-twist sharpness:

1. **Polynomial character-twist automorphisms and monic normalization**: over any commutative ring
   `R` and unit `u : Rˣ`, `twistPolyAlgEquiv u i : R[X] ≃ₐ[R] R[X]` and `twistPolyEquiv u i`
   satisfy the additive group action laws (`twistPoly_zero`, `twistPoly_add`,
   `twistPoly_neg_cancel`), commute with ring homomorphisms (`map_twistPoly`), shift roots via
   `isRoot_twistPoly_iff`, preserve exact `natDegree` and `degree`, normalize monic polynomials via
   `monicTwistPoly`, and induce shifted principal-ideal quotient isomorphisms
   `quotientSpanTwistPolyEquiv`.
2. **Action on shifted cyclotomic and relative norm polynomials**: `twistPoly u i` sends
   `Iwasawa.omegaPoly p R n` to `C ((u ^ i) ^ p ^ n) * (1 + X) ^ p ^ n - 1` with constant term
   `(u ^ i) ^ p ^ n - 1`, preserves the multiplicative cocycle and cyclotomic factorizations of
   `Iwasawa.nuPoly`, and satisfies the telescoping evaluation law `eval_zero_twistPoly_nuPoly_mul`.
3. **Formal power-series character-twist automorphisms**: over any $I$-adically complete
   commutative ring `O` with `(u : O) - 1 ∈ I` (and over `ℤ_[p]` for
   `u ∈ TauCeti.unitsPrincipal p 1`), `twistSeriesAlgEquiv hu i : O⟦X⟧ ≃ₐ[O] O⟦X⟧` and
   `twistSeriesEquiv hu i : O⟦X⟧ ≃+* O⟦X⟧` extend `twistPoly`, satisfy the additive group action
   laws, act compatibly on `Iwasawa.omegaSeries` and `Iwasawa.nuSeries`, and induce shifted
   quotient isomorphisms `quotientSpanTwistSeriesEquiv`.
4. **Explicit realizations and central-twist vanishing**: concrete $p$-adic principal units
   `unitFourPadicThree` ($4 \in \mathbb{Z}_3^\times$) and `unitFivePadicTwo`
   ($5 \in \mathbb{Z}_2^\times$), explicit polynomial/power-series twist evaluations, and central
   twist $i = 0$ constant-term vanishing (`counterexample_central_twist_zero`).

## Main declarations

* `EtaleCohomology.TowerDescent.twistPolyParam`, `EtaleCohomology.TowerDescent.twistPoly`,
  `EtaleCohomology.TowerDescent.twistPolyAlgEquiv`, `EtaleCohomology.TowerDescent.twistPolyEquiv`,
  `EtaleCohomology.TowerDescent.monicTwistPoly`,
  `EtaleCohomology.TowerDescent.quotientSpanTwistPolyEquiv`: polynomial character-twist parameters,
  automorphisms, monic normalizations, and shifted quotient ring equivalences.
* `EtaleCohomology.TowerDescent.twistPoly_omegaPoly`,
  `EtaleCohomology.TowerDescent.eval_zero_twistPoly_omegaPoly`,
  `EtaleCohomology.TowerDescent.twistPoly_nuPoly_mul_twistPoly_omegaPoly`,
  `EtaleCohomology.TowerDescent.eval_zero_twistPoly_nuPoly_mul`: action on shifted cyclotomic and
  relative norm polynomials.
* `EtaleCohomology.TowerDescent.zpow_sub_one_mem_of_sub_one_mem`,
  `EtaleCohomology.TowerDescent.twistSeriesParam`,
  `EtaleCohomology.TowerDescent.twistSeriesAlgHom`,
  `EtaleCohomology.TowerDescent.twistSeriesAlgEquiv`,
  `EtaleCohomology.TowerDescent.twistSeriesEquiv`,
  `EtaleCohomology.TowerDescent.quotientSpanTwistSeriesEquiv`,
  `EtaleCohomology.TowerDescent.padicTwistSeriesAlgEquiv`,
  `EtaleCohomology.TowerDescent.padicTwistSeriesEquiv`: formal power-series character-twist
  automorphisms over $I$-adically complete rings and `ℤ_[p]`.
* `EtaleCohomology.TowerDescent.unitFourPadicThree`,
  `EtaleCohomology.TowerDescent.unitFivePadicTwo`,
  `EtaleCohomology.TowerDescent.witness_padicThree_quadratic_twist_action`,
  `EtaleCohomology.TowerDescent.witness_padicTwo_five_omegaPoly_twist`,
  `EtaleCohomology.TowerDescent.counterexample_central_twist_zero`,
  `EtaleCohomology.TowerDescent.counterexample_central_twist_zero_series`: concrete realizations
  and central-twist vanishing.
-/

@[expose] public section

open IsLocalRing
open scoped Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

/-! ### 1. Polynomial Character-Twist Parameters, Automorphisms, and Root Shifting -/

section PolynomialTwist

variable {R : Type*} [CommRing R]

/-- The polynomial Tate-twist parameter $\theta_{u, i}(X) = u^i (1 + X) - 1 \in R[X]$ attached to a
unit `u : Rˣ` and an integer twist `i : ℤ`. -/
noncomputable def twistPolyParam (u : Rˣ) (i : ℤ) : R[X] :=
  Polynomial.C ((u ^ i : Rˣ) : R) * (1 + Polynomial.X) - 1

/-- Definitional expansion of `twistPolyParam`. -/
theorem twistPolyParam_def (u : Rˣ) (i : ℤ) :
    twistPolyParam u i = Polynomial.C ((u ^ i : Rˣ) : R) * (1 + Polynomial.X) - 1 :=
  rfl

/-- Adding `1` to `twistPolyParam u i` recovers `C (u ^ i) * (1 + X)`. -/
@[scoped simp]
theorem one_add_twistPolyParam (u : Rˣ) (i : ℤ) :
    1 + twistPolyParam u i = Polynomial.C ((u ^ i : Rˣ) : R) * (1 + Polynomial.X) :=
  add_sub_cancel 1 _

/-- Expanded linear form `twistPolyParam u i = C ((u ^ i : Rˣ) - 1) + C (u ^ i) * X`. -/
theorem twistPolyParam_eq_C_add_C_mul_X (u : Rˣ) (i : ℤ) :
    twistPolyParam u i =
      Polynomial.C (((u ^ i : Rˣ) : R) - 1) +
        Polynomial.C ((u ^ i : Rˣ) : R) * Polynomial.X := by
  rw [twistPolyParam_def, Polynomial.C_sub, Polynomial.C_1]
  ring

/-- At twist `i = 0`, `twistPolyParam u 0` is `X`. -/
@[scoped simp]
theorem twistPolyParam_zero (u : Rˣ) : twistPolyParam u 0 = Polynomial.X := by
  rw [twistPolyParam_def, zpow_zero, Units.val_one, Polynomial.C_1, one_mul, add_sub_cancel_left]

/-- Composing `twistPolyParam u j` with `twistPolyParam u i` yields `twistPolyParam u (i + j)`. -/
theorem twistPolyParam_comp (u : Rˣ) (i j : ℤ) :
    (twistPolyParam u j).comp (twistPolyParam u i) = twistPolyParam u (i + j) := by
  nth_rw 1 [twistPolyParam_def]
  rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.X_comp, one_add_twistPolyParam, ← mul_assoc,
    ← Polynomial.C_mul, ← Units.val_mul, ← zpow_add, add_comm j i, twistPolyParam_def]

/-- Evaluating `twistPolyParam u i` in an `R`-algebra `S` at `x : S` yields
`algebraMap R S (u ^ i) * (1 + x) - 1`. -/
@[scoped simp]
theorem aeval_twistPolyParam {S : Type*} [CommRing S] [Algebra R S] (u : Rˣ) (i : ℤ) (x : S) :
    Polynomial.aeval x (twistPolyParam u i) =
      algebraMap R S ((u ^ i : Rˣ) : R) * (1 + x) - 1 := by
  rw [twistPolyParam_def]
  simp

/-- Evaluating `twistPolyParam u i` at `x : R` yields `(u ^ i) * (1 + x) - 1`. -/
@[scoped simp]
theorem eval_twistPolyParam (u : Rˣ) (i : ℤ) (x : R) :
    (twistPolyParam u i).eval x = ((u ^ i : Rˣ) : R) * (1 + x) - 1 := by
  rw [twistPolyParam_def]
  simp

/-- The polynomial Tate-twist operator $\tau_{u, i}(P)(X) = P(u^i (1 + X) - 1)$ on `R[X]`. -/
noncomputable def twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) : R[X] :=
  P.comp (twistPolyParam u i)

/-- Definitional expansion of `twistPoly`. -/
theorem twistPoly_def (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPoly u i P = P.comp (twistPolyParam u i) :=
  rfl

/-- `twistPoly u i` agrees with `Polynomial.aeval (twistPolyParam u i)` on `R[X]`. -/
theorem twistPoly_eq_aeval (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPoly u i P = Polynomial.aeval (twistPolyParam u i) P := by
  rw [twistPoly_def, Polynomial.comp_eq_aeval]

/-- At twist `i = 0`, `twistPoly u 0` is the identity on `R[X]`. -/
@[scoped simp]
theorem twistPoly_zero (u : Rˣ) (P : R[X]) : twistPoly u 0 P = P := by
  rw [twistPoly_def, twistPolyParam_zero, Polynomial.comp_X]

/-- Group action composition law `twistPoly u (i + j) P = twistPoly u i (twistPoly u j P)`. -/
theorem twistPoly_add (u : Rˣ) (i j : ℤ) (P : R[X]) :
    twistPoly u (i + j) P = twistPoly u i (twistPoly u j P) := by
  rw [twistPoly_def, twistPoly_def, twistPoly_def, Polynomial.comp_assoc, twistPolyParam_comp]

/-- Sequential composition of `twistPoly u i` and `twistPoly u j` adds the twist exponents. -/
@[scoped simp]
theorem twistPoly_twistPoly (u : Rˣ) (i j : ℤ) (P : R[X]) :
    twistPoly u i (twistPoly u j P) = twistPoly u (i + j) P :=
  (twistPoly_add u i j P).symm

/-- Twisting by `-i` after `i` is the identity on `R[X]`. -/
@[scoped simp]
theorem twistPoly_neg_cancel_left (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPoly u (-i) (twistPoly u i P) = P := by
  rw [twistPoly_twistPoly, neg_add_cancel, twistPoly_zero]

/-- Twisting by `i` after `-i` is the identity on `R[X]`. -/
@[scoped simp]
theorem twistPoly_neg_cancel (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPoly u i (twistPoly u (-i) P) = P := by
  rw [twistPoly_twistPoly, add_neg_cancel, twistPoly_zero]

/-- The `R`-algebra automorphism of `R[X]` sending `P(X)` to `P(u ^ i * (1 + X) - 1)`, with inverse
given by twist `-i`. -/
noncomputable def twistPolyAlgEquiv (u : Rˣ) (i : ℤ) : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (twistPolyParam u i))
    (Polynomial.aeval (twistPolyParam u (-i)))
    (AlgHom.ext fun P ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← twistPoly_eq_aeval, ← twistPoly_eq_aeval,
        twistPoly_neg_cancel])
    (AlgHom.ext fun P ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← twistPoly_eq_aeval, ← twistPoly_eq_aeval,
        twistPoly_neg_cancel_left])

/-- The ring automorphism of `R[X]` sending `P(X)` to `P(u ^ i * (1 + X) - 1)`. -/
noncomputable def twistPolyEquiv (u : Rˣ) (i : ℤ) : R[X] ≃+* R[X] :=
  (twistPolyAlgEquiv u i).toRingEquiv

/-- Evaluation of `twistPolyAlgEquiv u i` at `P` equals `twistPoly u i P`. -/
@[scoped simp]
theorem twistPolyAlgEquiv_apply (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPolyAlgEquiv u i P = twistPoly u i P :=
  (twistPoly_eq_aeval u i P).symm

/-- Evaluation of `twistPolyEquiv u i` at `P` equals `twistPoly u i P`. -/
@[scoped simp]
theorem twistPolyEquiv_apply (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPolyEquiv u i P = twistPoly u i P :=
  (twistPoly_eq_aeval u i P).symm

/-- The inverse of `twistPolyAlgEquiv u i` is `twistPolyAlgEquiv u (-i)`. -/
@[scoped simp]
theorem twistPolyAlgEquiv_symm (u : Rˣ) (i : ℤ) :
    (twistPolyAlgEquiv u i).symm = twistPolyAlgEquiv u (-i) := by
  refine AlgEquiv.ext fun P ↦ (AlgEquiv.symm_apply_eq _).mpr ?_
  rw [twistPolyAlgEquiv_apply, twistPolyAlgEquiv_apply, twistPoly_neg_cancel]

/-- The inverse of `twistPolyEquiv u i` is `twistPolyEquiv u (-i)`. -/
@[scoped simp]
theorem twistPolyEquiv_symm (u : Rˣ) (i : ℤ) :
    (twistPolyEquiv u i).symm = twistPolyEquiv u (-i) := by
  refine RingEquiv.ext fun P ↦ (RingEquiv.symm_apply_eq _).mpr ?_
  rw [twistPolyEquiv_apply, twistPolyEquiv_apply, twistPoly_neg_cancel]

/-- At `i = 0`, `twistPolyAlgEquiv u 0` is `AlgEquiv.refl`. -/
@[scoped simp]
theorem twistPolyAlgEquiv_zero (u : Rˣ) :
    twistPolyAlgEquiv u 0 = AlgEquiv.refl := by
  refine AlgEquiv.ext fun P ↦ ?_
  rw [twistPolyAlgEquiv_apply, twistPoly_zero]
  rfl

/-- At `i = 0`, `twistPolyEquiv u 0` is `RingEquiv.refl`. -/
@[scoped simp]
theorem twistPolyEquiv_zero (u : Rˣ) :
    twistPolyEquiv u 0 = RingEquiv.refl R[X] := by
  refine RingEquiv.ext fun P ↦ ?_
  rw [twistPolyEquiv_apply, twistPoly_zero, RingEquiv.refl_apply]

/-- Composing `twistPolyAlgEquiv u j` followed by `twistPolyAlgEquiv u i` yields
`twistPolyAlgEquiv u (i + j)`. -/
theorem twistPolyAlgEquiv_trans (u : Rˣ) (i j : ℤ) :
    (twistPolyAlgEquiv u j).trans (twistPolyAlgEquiv u i) = twistPolyAlgEquiv u (i + j) := by
  refine AlgEquiv.ext fun P ↦ ?_
  rw [AlgEquiv.trans_apply, twistPolyAlgEquiv_apply, twistPolyAlgEquiv_apply,
    twistPolyAlgEquiv_apply, twistPoly_twistPoly]

/-- Composing `twistPolyEquiv u j` followed by `twistPolyEquiv u i` yields
`twistPolyEquiv u (i + j)`. -/
theorem twistPolyEquiv_trans (u : Rˣ) (i j : ℤ) :
    (twistPolyEquiv u j).trans (twistPolyEquiv u i) = twistPolyEquiv u (i + j) := by
  refine RingEquiv.ext fun P ↦ ?_
  rw [RingEquiv.trans_apply, twistPolyEquiv_apply, twistPolyEquiv_apply, twistPolyEquiv_apply,
    twistPoly_twistPoly]

/-- For every `u : Rˣ` and `i : ℤ`, `twistPoly u i` is bijective on `R[X]`. -/
theorem bijective_twistPoly (u : Rˣ) (i : ℤ) : Function.Bijective (twistPoly u i) := by
  have h : twistPoly u i = ⇑(twistPolyEquiv u i) := funext fun P ↦ (twistPolyEquiv_apply u i P).symm
  rw [h]
  exact (twistPolyEquiv u i).bijective

/-- `twistPoly u i` preserves addition. -/
theorem twistPoly_add_poly (u : Rˣ) (i : ℤ) (P Q : R[X]) :
    twistPoly u i (P + Q) = twistPoly u i P + twistPoly u i Q := by
  rw [← twistPolyEquiv_apply, map_add, twistPolyEquiv_apply, twistPolyEquiv_apply]

/-- `twistPoly u i` preserves subtraction. -/
theorem twistPoly_sub_poly (u : Rˣ) (i : ℤ) (P Q : R[X]) :
    twistPoly u i (P - Q) = twistPoly u i P - twistPoly u i Q := by
  rw [← twistPolyEquiv_apply, map_sub, twistPolyEquiv_apply, twistPolyEquiv_apply]

/-- `twistPoly u i` preserves multiplication. -/
theorem twistPoly_mul_poly (u : Rˣ) (i : ℤ) (P Q : R[X]) :
    twistPoly u i (P * Q) = twistPoly u i P * twistPoly u i Q := by
  rw [← twistPolyEquiv_apply, map_mul, twistPolyEquiv_apply, twistPolyEquiv_apply]

/-- `twistPoly u i` maps `0` to `0`. -/
@[scoped simp]
theorem twistPoly_zero_poly (u : Rˣ) (i : ℤ) : twistPoly u i 0 = 0 := by
  rw [← twistPolyEquiv_apply, map_zero]

/-- `twistPoly u i` maps `1` to `1`. -/
@[scoped simp]
theorem twistPoly_one_poly (u : Rˣ) (i : ℤ) : twistPoly u i 1 = 1 := by
  rw [← twistPolyEquiv_apply, map_one]

/-- `twistPoly u i` fixes constant polynomials `C r`. -/
@[scoped simp]
theorem twistPoly_C (u : Rˣ) (i : ℤ) (r : R) :
    twistPoly u i (Polynomial.C r) = Polynomial.C r := by
  rw [twistPoly_def, Polynomial.C_comp]

/-- `twistPoly u i` sends `X` to `twistPolyParam u i`. -/
@[scoped simp]
theorem twistPoly_X (u : Rˣ) (i : ℤ) :
    twistPoly u i Polynomial.X = twistPolyParam u i := by
  rw [twistPoly_def, Polynomial.X_comp]

/-- `twistPoly u i` sends `1 + X` to `C (u ^ i) * (1 + X)`. -/
theorem twistPoly_one_add_X (u : Rˣ) (i : ℤ) :
    twistPoly u i (1 + Polynomial.X) = Polynomial.C ((u ^ i : Rˣ) : R) * (1 + Polynomial.X) := by
  rw [twistPoly_add_poly, twistPoly_one_poly, twistPoly_X, one_add_twistPolyParam]

/-- `twistPoly u i` sends `(1 + X) ^ k` to `C ((u ^ i) ^ k) * (1 + X) ^ k` for every `k : ℕ`. -/
theorem twistPoly_one_add_X_pow (u : Rˣ) (i : ℤ) (k : ℕ) :
    twistPoly u i ((1 + Polynomial.X) ^ k) =
      Polynomial.C (((u ^ i) ^ k : Rˣ) : R) * (1 + Polynomial.X) ^ k := by
  rw [← twistPolyEquiv_apply, map_pow, twistPolyEquiv_apply, twistPoly_one_add_X, mul_pow,
    ← Polynomial.C_pow, Units.val_pow_eq_pow_val]

/-- Naturality of `twistPolyParam` along any ring homomorphism `f : R →+* S`. -/
theorem map_twistPolyParam {S : Type*} [CommRing S] (f : R →+* S) (u : Rˣ) (i : ℤ) :
    (twistPolyParam u i).map f = twistPolyParam (Units.map f.toMonoidHom u) i := by
  have hfu : f ((u ^ i : Rˣ) : R) = (((Units.map f.toMonoidHom u) ^ i : Sˣ) : S) := by
    rw [← map_zpow (Units.map f.toMonoidHom) u i]
    rfl
  rw [twistPolyParam_def, twistPolyParam_def, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, hfu, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]

/-- Naturality of `twistPoly` along any ring homomorphism `f : R →+* S`. -/
theorem map_twistPoly {S : Type*} [CommRing S] (f : R →+* S) (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).map f = twistPoly (Units.map f.toMonoidHom u) i (P.map f) := by
  rw [twistPoly_def, twistPoly_def, Polynomial.map_comp, map_twistPolyParam]

/-- Algebra evaluation of `twistPoly u i P` at `x : S` shifts the evaluation point to
`algebraMap R S (u ^ i) * (1 + x) - 1`. -/
theorem aeval_twistPoly {S : Type*} [CommRing S] [Algebra R S] (u : Rˣ) (i : ℤ) (P : R[X])
    (x : S) :
    Polynomial.aeval x (twistPoly u i P) =
      Polynomial.aeval (algebraMap R S ((u ^ i : Rˣ) : R) * (1 + x) - 1) P := by
  rw [twistPoly_def, Polynomial.aeval_comp, aeval_twistPolyParam]

/-- Ring evaluation of `twistPoly u i P` at `x : R` equals `P.eval ((u ^ i) * (1 + x) - 1)`. -/
theorem eval_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) (x : R) :
    (twistPoly u i P).eval x = P.eval (((u ^ i : Rˣ) : R) * (1 + x) - 1) := by
  rw [twistPoly_def, Polynomial.eval_comp, eval_twistPolyParam]

/-- Evaluating `twistPoly u i P` at `X = 0` yields `P.eval ((u ^ i : Rˣ) - 1)`. -/
@[scoped simp]
theorem eval_zero_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).eval 0 = P.eval (((u ^ i : Rˣ) : R) - 1) := by
  rw [eval_twistPoly, add_zero, mul_one]

/-- The constant coefficient of `twistPoly u i P` equals `P.eval ((u ^ i : Rˣ) - 1)`. -/
theorem coeff_zero_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).coeff 0 = P.eval (((u ^ i : Rˣ) : R) - 1) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_twistPoly]

/-- Root-shifting equivalence: `x : R` is a root of `twistPoly u i P` iff
`(u ^ i) * (1 + x) - 1` is a root of `P`. -/
theorem isRoot_twistPoly_iff (u : Rˣ) (i : ℤ) (P : R[X]) (x : R) :
    (twistPoly u i P).IsRoot x ↔ P.IsRoot (((u ^ i : Rˣ) : R) * (1 + x) - 1) := by
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, eval_twistPoly]

/-- Inverse root-shifting equivalence: `y : R` is a root of `P` iff
`(u ^ (-i)) * (1 + y) - 1` is a root of `twistPoly u i P`. -/
theorem isRoot_iff_isRoot_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) (y : R) :
    P.IsRoot y ↔ (twistPoly u i P).IsRoot (((u ^ (-i) : Rˣ) : R) * (1 + y) - 1) := by
  rw [isRoot_twistPoly_iff]
  have hcancel :
      ((u ^ i : Rˣ) : R) * (1 + (((u ^ (-i) : Rˣ) : R) * (1 + y) - 1)) - 1 = y := by
    rw [add_sub_cancel, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul, add_sub_cancel_left]
  rw [hcancel]

private lemma natDegree_twistPolyParam_le (u : Rˣ) (i : ℤ) :
    (twistPolyParam u i).natDegree ≤ 1 := by
  rw [twistPolyParam_eq_C_add_C_mul_X]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_C (((u ^ i : Rˣ) : R) - 1) ▸ Nat.zero_le 1
  · exact (Polynomial.natDegree_C_mul_le (R := R) _ _).trans Polynomial.natDegree_X_le

private lemma natDegree_twistPoly_le (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).natDegree ≤ P.natDegree := by
  rw [twistPoly_def]
  calc (P.comp (twistPolyParam u i)).natDegree
      ≤ P.natDegree * (twistPolyParam u i).natDegree := Polynomial.natDegree_comp_le
    _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left P.natDegree (natDegree_twistPolyParam_le u i)
    _ = P.natDegree := Nat.mul_one P.natDegree

/-- `twistPoly u i` preserves `natDegree` unconditionally for every polynomial `P : R[X]`. -/
@[scoped simp]
theorem natDegree_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).natDegree = P.natDegree := by
  refine le_antisymm (natDegree_twistPoly_le u i P) ?_
  calc P.natDegree = (twistPoly u (-i) (twistPoly u i P)).natDegree := by
        rw [twistPoly_neg_cancel_left]
    _ ≤ (twistPoly u i P).natDegree := natDegree_twistPoly_le u (-i) (twistPoly u i P)

/-- `twistPoly u i P = 0` if and only if `P = 0`. -/
@[scoped simp]
theorem twistPoly_eq_zero_iff (u : Rˣ) (i : ℤ) (P : R[X]) :
    twistPoly u i P = 0 ↔ P = 0 := by
  rw [← twistPolyEquiv_apply]
  exact map_eq_zero_iff (twistPolyEquiv u i) (twistPolyEquiv u i).injective

/-- `twistPoly u i` preserves exact `Polynomial.degree` in `WithBot ℕ` for every `P : R[X]`. -/
@[scoped simp]
theorem degree_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).degree = P.degree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp [twistPoly_zero_poly]
  · have hP' : twistPoly u i P ≠ 0 := (twistPoly_eq_zero_iff u i P).not.mpr hP
    rw [Polynomial.degree_eq_natDegree hP', Polynomial.degree_eq_natDegree hP, natDegree_twistPoly]

private lemma coeff_natDegree_twistPolyParam_pow (u : Rˣ) (i : ℤ) (d : ℕ) :
    ((twistPolyParam u i) ^ d).coeff d = (((u ^ i) ^ d : Rˣ) : R) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    nth_rw 2 [twistPolyParam_eq_C_add_C_mul_X]
    rw [mul_add, Polynomial.coeff_add]
    have hlow : ((twistPolyParam u i ^ d) * Polynomial.C (((u ^ i : Rˣ) : R) - 1)).coeff (d + 1) =
        0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc ((twistPolyParam u i ^ d) * Polynomial.C (((u ^ i : Rˣ) : R) - 1)).natDegree
          ≤ (twistPolyParam u i ^ d).natDegree +
              (Polynomial.C (((u ^ i : Rˣ) : R) - 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d * (twistPolyParam u i).natDegree + 0 :=
            Nat.add_le_add Polynomial.natDegree_pow_le (le_of_eq (Polynomial.natDegree_C _))
        _ ≤ d * 1 := by
            have hd := Nat.mul_le_mul_left d (natDegree_twistPolyParam_le u i)
            omega
        _ < d + 1 := by omega
    have hhigh :
        ((twistPolyParam u i ^ d) *
          (Polynomial.C ((u ^ i : Rˣ) : R) * Polynomial.X)).coeff (d + 1) =
          (((u ^ i) ^ (d + 1) : Rˣ) : R) := by
      have hcomm :
          (twistPolyParam u i ^ d) * (Polynomial.C ((u ^ i : Rˣ) : R) * Polynomial.X) =
            Polynomial.C ((u ^ i : Rˣ) : R) * ((twistPolyParam u i ^ d) * Polynomial.X) := by
        ring
      rw [hcomm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih, pow_succ', Units.val_mul]
    rw [hlow, zero_add, hhigh]

/-- The coefficient of `twistPoly u i P` in degree `P.natDegree` equals
`((u ^ i) ^ P.natDegree) * P.leadingCoeff`. -/
theorem coeff_natDegree_twistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (twistPoly u i P).coeff P.natDegree =
      (((u ^ i) ^ P.natDegree : Rˣ) : R) * P.leadingCoeff := by
  rw [twistPoly_def, Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      k ≠ P.natDegree →
        (Polynomial.C (P.coeff k) * (twistPolyParam u i) ^ k).coeff P.natDegree = 0 := by
    intro k hk hne
    have hlt : k < P.natDegree := by
      rw [Finset.mem_range] at hk
      omega
    rw [Polynomial.coeff_C_mul]
    have hzero : ((twistPolyParam u i) ^ k).coeff P.natDegree = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc ((twistPolyParam u i) ^ k).natDegree
          ≤ k * (twistPolyParam u i).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left k (natDegree_twistPolyParam_le u i)
        _ < P.natDegree := by omega
    rw [hzero, mul_zero]
  rw [Finset.sum_eq_single P.natDegree (fun k hk hne ↦ hterm k hk hne)
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree)) hnot)]
  rw [Polynomial.coeff_C_mul, coeff_natDegree_twistPolyParam_pow, Polynomial.leadingCoeff,
    mul_comm]

/-- The monic-normalized Tate-twist polynomial
$\widetilde{\tau}_{u, i}(P) = u^{- i \cdot \mathrm{natDegree}(P)} \tau_{u, i}(P) \in R[X]$. -/
noncomputable def monicTwistPoly (u : Rˣ) (i : ℤ) (P : R[X]) : R[X] :=
  ((u ^ (-(i * (P.natDegree : ℤ))) : Rˣ) : R) • twistPoly u i P

/-- Definitional expansion of `monicTwistPoly`. -/
theorem monicTwistPoly_def (u : Rˣ) (i : ℤ) (P : R[X]) :
    monicTwistPoly u i P = ((u ^ (-(i * (P.natDegree : ℤ))) : Rˣ) : R) • twistPoly u i P :=
  rfl

/-- Unscaling `monicTwistPoly u i P` by `u ^ (i * P.natDegree)` recovers `twistPoly u i P`. -/
theorem smul_monicTwistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    ((u ^ (i * (P.natDegree : ℤ)) : Rˣ) : R) • monicTwistPoly u i P = twistPoly u i P := by
  rw [monicTwistPoly_def, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- `monicTwistPoly u i P` is `C`-multiplied `twistPoly u i P`. -/
theorem monicTwistPoly_eq_C_mul (u : Rˣ) (i : ℤ) (P : R[X]) :
    monicTwistPoly u i P =
      Polynomial.C ((u ^ (-(i * (P.natDegree : ℤ))) : Rˣ) : R) * twistPoly u i P := by
  rw [monicTwistPoly_def, Polynomial.smul_eq_C_mul]

/-- At twist `i = 0`, `monicTwistPoly u 0 P = P`. -/
@[scoped simp]
theorem monicTwistPoly_zero (u : Rˣ) (P : R[X]) : monicTwistPoly u 0 P = P := by
  rw [monicTwistPoly_def, zero_mul, neg_zero, zpow_zero, Units.val_one, one_smul, twistPoly_zero]

/-- `monicTwistPoly u i` preserves `natDegree` unconditionally. -/
@[scoped simp]
theorem natDegree_monicTwistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (monicTwistPoly u i P).natDegree = P.natDegree := by
  rw [monicTwistPoly_def,
    Polynomial.natDegree_smul_of_smul_regular _
      ((u ^ (-(i * (P.natDegree : ℤ))) : Rˣ).isUnit.isSMulRegular R),
    natDegree_twistPoly]

/-- `monicTwistPoly u i` preserves `Polynomial.degree` unconditionally. -/
@[scoped simp]
theorem degree_monicTwistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    (monicTwistPoly u i P).degree = P.degree := by
  rw [monicTwistPoly_def,
    Polynomial.degree_smul_of_smul_regular _
      ((u ^ (-(i * (P.natDegree : ℤ))) : Rˣ).isUnit.isSMulRegular R),
    degree_twistPoly]

/-- If `P : R[X]` is monic, then `monicTwistPoly u i P` is monic of the same `natDegree`. -/
theorem monic_monicTwistPoly (u : Rˣ) (i : ℤ) {P : R[X]} (hP : P.Monic) :
    (monicTwistPoly u i P).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_monicTwistPoly, monicTwistPoly_def,
    AddMonoidAlgebra.coeff_smul_apply, coeff_natDegree_twistPoly, hP.leadingCoeff, mul_one,
      smul_eq_mul,
    ← zpow_natCast (u ^ i) P.natDegree, ← zpow_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one]

/-- `monicTwistPoly u i P` and `twistPoly u i P` are associated in `R[X]`. -/
theorem associated_monicTwistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    Associated (monicTwistPoly u i P) (twistPoly u i P) := by
  refine ⟨Units.map Polynomial.C.toMonoidHom (u ^ (i * (P.natDegree : ℤ))), ?_⟩
  change monicTwistPoly u i P * Polynomial.C ((u ^ (i * (P.natDegree : ℤ)) : Rˣ) : R) =
    twistPoly u i P
  rw [mul_comm, ← Polynomial.smul_eq_C_mul, smul_monicTwistPoly]

/-- `monicTwistPoly u i P` and `twistPoly u i P` generate the same principal ideal in `R[X]`. -/
theorem span_monicTwistPoly (u : Rˣ) (i : ℤ) (P : R[X]) :
    Ideal.span {monicTwistPoly u i P} = Ideal.span {twistPoly u i P} := by
  have hassoc := associated_monicTwistPoly u i P
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr hassoc.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd)

/-- Mapping `Ideal.span {P}` under `twistPolyEquiv u i` yields `Ideal.span {monicTwistPoly u i P}`.
-/
theorem map_span_twistPolyEquiv (u : Rˣ) (i : ℤ) (P : R[X]) :
    (Ideal.span {P}).map (twistPolyEquiv u i : R[X] →+* R[X]) =
      Ideal.span {monicTwistPoly u i P} := by
  rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, twistPolyEquiv_apply,
    span_monicTwistPoly]

/-- Shifted polynomial quotient ring isomorphism
`(R[X] ⧸ Ideal.span {P}) ≃+* (R[X] ⧸ Ideal.span {monicTwistPoly u i P})`. -/
noncomputable def quotientSpanTwistPolyEquiv (u : Rˣ) (i : ℤ) (P : R[X]) :
    (R[X] ⧸ Ideal.span {P}) ≃+* (R[X] ⧸ Ideal.span {monicTwistPoly u i P}) :=
  Ideal.quotientEquiv (Ideal.span {P}) (Ideal.span {monicTwistPoly u i P})
    (twistPolyEquiv u i) (map_span_twistPolyEquiv u i P).symm

/-- Action of `quotientSpanTwistPolyEquiv` on residue classes. -/
@[scoped simp]
theorem quotientSpanTwistPolyEquiv_mk (u : Rˣ) (i : ℤ) (P Q : R[X]) :
    quotientSpanTwistPolyEquiv u i P (Ideal.Quotient.mk (Ideal.span {P}) Q) =
      Ideal.Quotient.mk (Ideal.span {monicTwistPoly u i P}) (twistPoly u i Q) := by
  change Ideal.Quotient.mk _ (twistPolyEquiv u i Q) = _
  rw [twistPolyEquiv_apply]

/-- Root-shifting equivalence for `monicTwistPoly`: `x : R` is a root of `monicTwistPoly u i P`
iff `(u ^ i) * (1 + x) - 1` is a root of `P`. -/
theorem isRoot_monicTwistPoly_iff (u : Rˣ) (i : ℤ) (P : R[X]) (x : R) :
    (monicTwistPoly u i P).IsRoot x ↔ P.IsRoot (((u ^ i : Rˣ) : R) * (1 + x) - 1) := by
  rw [Polynomial.IsRoot.def, monicTwistPoly_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    (u ^ (-(i * (P.natDegree : ℤ))) : Rˣ).isUnit.mul_right_eq_zero, ← Polynomial.IsRoot.def,
    isRoot_twistPoly_iff]

end PolynomialTwist

/-! ### 2. Action on Shifted Cyclotomic and Relative Norm Polynomials -/

section OmegaAndNuPoly

variable {R : Type*} [CommRing R]

/-- Action of `twistPoly u i` on `Iwasawa.omegaPoly`:
`twistPoly u i (ω_{p, n}) = C ((u ^ i) ^ p ^ n) * (1 + X) ^ p ^ n - 1`. -/
theorem twistPoly_omegaPoly (p : ℕ) (u : Rˣ) (i : ℤ) (n : ℕ) :
    twistPoly u i (Iwasawa.omegaPoly p R n) =
      Polynomial.C (((u ^ i) ^ p ^ n : Rˣ) : R) * (1 + Polynomial.X) ^ p ^ n - 1 := by
  rw [Iwasawa.omegaPoly_def, twistPoly_sub_poly, twistPoly_one_poly, twistPoly_one_add_X_pow]

/-- Exact constant-term evaluation `(twistPoly u i (omegaPoly p R n)).eval 0 = (u ^ i) ^ p ^ n - 1`.
-/
@[scoped simp]
theorem eval_zero_twistPoly_omegaPoly (p : ℕ) (u : Rˣ) (i : ℤ) (n : ℕ) :
    (twistPoly u i (Iwasawa.omegaPoly p R n)).eval 0 =
      (((u ^ i) ^ p ^ n : Rˣ) : R) - 1 := by
  rw [twistPoly_omegaPoly]
  simp

/-- Integer-exponent form `(twistPoly u i (omegaPoly p R n)).eval 0 = u ^ (i * p ^ n) - 1`. -/
theorem eval_zero_twistPoly_omegaPoly_eq_zpow (p : ℕ) (u : Rˣ) (i : ℤ) (n : ℕ) :
    (twistPoly u i (Iwasawa.omegaPoly p R n)).eval 0 =
      ((u ^ (i * (p ^ n : ℤ)) : Rˣ) : R) - 1 := by
  rw [eval_zero_twistPoly_omegaPoly, ← zpow_natCast (u ^ i) (p ^ n), ← zpow_mul, Nat.cast_pow]

/-- Exact constant coefficient of `twistPoly u i (omegaPoly p R n)`. -/
theorem coeff_zero_twistPoly_omegaPoly (p : ℕ) (u : Rˣ) (i : ℤ) (n : ℕ) :
    (twistPoly u i (Iwasawa.omegaPoly p R n)).coeff 0 =
      (((u ^ i) ^ p ^ n : Rˣ) : R) - 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_twistPoly_omegaPoly]

/-- Explicit expansion of `monicTwistPoly u i (omegaPoly p R 0)`: since `ω_{p, 0} = X`, its
monic twist is `X + C (1 - u ^ (-i))`. -/
theorem monicTwistPoly_omegaPoly_zero (p : ℕ) (u : Rˣ) (i : ℤ) :
    monicTwistPoly u i (Iwasawa.omegaPoly p R 0) =
      Polynomial.X + Polynomial.C (1 - ((u ^ (-i) : Rˣ) : R)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [Iwasawa.omegaPoly_zero, monicTwistPoly_eq_C_mul, Polynomial.natDegree_X, Int.ofNat_one,
      mul_one, twistPoly_X, twistPolyParam_def]
    have hmul : ((u ^ (-i) : Rˣ) : R) * ((u ^ i : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    calc Polynomial.C ((u ^ (-i) : Rˣ) : R) *
          (Polynomial.C ((u ^ i : Rˣ) : R) * (1 + Polynomial.X) - 1)
        = Polynomial.C (((u ^ (-i) : Rˣ) : R) * ((u ^ i : Rˣ) : R)) * (1 + Polynomial.X) -
            Polynomial.C ((u ^ (-i) : Rˣ) : R) := by
          rw [Polynomial.C_mul]
          ring
      _ = Polynomial.X + Polynomial.C (1 - ((u ^ (-i) : Rˣ) : R)) := by
          rw [hmul, Polynomial.C_1, Polynomial.C_sub, Polynomial.C_1]
          ring

/-- Multiplicative cocycle compatibility of `twistPoly u i` with `Iwasawa.nuPoly` for `k ≤ m ≤ n`.
-/
theorem twistPoly_nuPoly_mul_twistPoly_nuPoly (p : ℕ) (u : Rˣ) (i : ℤ) {k m n : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    twistPoly u i (Iwasawa.nuPoly p R k m) * twistPoly u i (Iwasawa.nuPoly p R m n) =
      twistPoly u i (Iwasawa.nuPoly p R k n) := by
  rw [← twistPoly_mul_poly, Iwasawa.nuPoly_mul_nuPoly p R hkm hmn]

section PrimeOmegaNu

variable (p : ℕ) [Fact p.Prime]

/-- Fundamental factorization of twisted cyclotomic polynomials:
`twistPoly u i (nuPoly p R m n) * twistPoly u i (omegaPoly p R m) = twistPoly u i (omegaPoly p R n)`
for `m ≤ n`. -/
theorem twistPoly_nuPoly_mul_twistPoly_omegaPoly (u : Rˣ) (i : ℤ) {m n : ℕ} (h : m ≤ n) :
    twistPoly u i (Iwasawa.nuPoly p R m n) * twistPoly u i (Iwasawa.omegaPoly p R m) =
      twistPoly u i (Iwasawa.omegaPoly p R n) := by
  rw [← twistPoly_mul_poly, Iwasawa.nuPoly_mul_omegaPoly p R h]

/-- Monic-normalized factorization `monicTwistPoly u i (nuPoly) * monicTwistPoly u i (omegaPoly)`
equals `monicTwistPoly u i (omegaPoly)` for `m ≤ n`. -/
theorem monicTwistPoly_nuPoly_mul_monicTwistPoly_omegaPoly (u : Rˣ) (i : ℤ) {m n : ℕ}
    (h : m ≤ n) :
    monicTwistPoly u i (Iwasawa.nuPoly p R m n) * monicTwistPoly u i (Iwasawa.omegaPoly p R m) =
      monicTwistPoly u i (Iwasawa.omegaPoly p R n) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have hdeg : (Iwasawa.nuPoly p R m n).natDegree + (Iwasawa.omegaPoly p R m).natDegree =
        (Iwasawa.omegaPoly p R n).natDegree := by
      rw [Iwasawa.natDegree_nuPoly p R h, Iwasawa.natDegree_omegaPoly,
        Iwasawa.natDegree_omegaPoly,
        Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)]
    rw [monicTwistPoly_eq_C_mul, monicTwistPoly_eq_C_mul, monicTwistPoly_eq_C_mul,
      mul_mul_mul_comm, ← Polynomial.C_mul, ← Units.val_mul, ← zpow_add,
      twistPoly_nuPoly_mul_twistPoly_omegaPoly p u i h]
    have hexp :
        -(i * ((Iwasawa.nuPoly p R m n).natDegree : ℤ)) +
          -(i * ((Iwasawa.omegaPoly p R m).natDegree : ℤ)) =
          -(i * ((Iwasawa.omegaPoly p R n).natDegree : ℤ)) := by
      rw [← hdeg, Nat.cast_add]
      ring
    rw [hexp]

/-- Geometric-sum expansion of `twistPoly u i (nuPoly p R m n)` for `m ≤ n`. -/
theorem twistPoly_nuPoly_eq_sum (u : Rˣ) (i : ℤ) {m n : ℕ} (h : m ≤ n) :
    twistPoly u i (Iwasawa.nuPoly p R m n) =
      ∑ r ∈ Finset.range (p ^ (n - m)),
        Polynomial.C (((u ^ i) ^ (r * p ^ m) : Rˣ) : R) * (1 + Polynomial.X) ^ (r * p ^ m) := by
  rw [Iwasawa.nuPoly_eq_sum_one_add_X_pow p R h, ← twistPolyEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [twistPolyEquiv_apply, twistPoly_one_add_X_pow]

/-- Telescoping relation for the constant term of `twistPoly u i (nuPoly p R m n)` at `X = 0` when
`m ≤ n`. -/
theorem eval_zero_twistPoly_nuPoly_mul (u : Rˣ) (i : ℤ) {m n : ℕ} (h : m ≤ n) :
    (twistPoly u i (Iwasawa.nuPoly p R m n)).eval 0 * ((((u ^ i) ^ p ^ m : Rˣ) : R) - 1) =
      (((u ^ i) ^ p ^ n : Rˣ) : R) - 1 := by
  have heval := congrArg (Polynomial.eval 0)
    (twistPoly_nuPoly_mul_twistPoly_omegaPoly p u i h)
  rwa [Polynomial.eval_mul, eval_zero_twistPoly_omegaPoly, eval_zero_twistPoly_omegaPoly] at heval

end PrimeOmegaNu

end OmegaAndNuPoly

/-! ### 3. Formal Power-Series Character-Twist Automorphisms over Adically Complete Rings -/

section PowerSeriesTwist

/-- If `(u : R) - 1 ∈ I` for an ideal `I` of a commutative ring `R`, then `((u ^ i : Rˣ) : R) - 1`
lies in `I` for every integer `i : ℤ`. -/
theorem zpow_sub_one_mem_of_sub_one_mem {R : Type*} [CommRing R] {I : Ideal R} {u : Rˣ}
    (hu : (u : R) - 1 ∈ I) (i : ℤ) : ((u ^ i : Rˣ) : R) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at hu ⊢
  have hu_unit : Units.map (Ideal.Quotient.mk I).toMonoidHom u = 1 := Units.ext hu
  have hpow : Units.map (Ideal.Quotient.mk I).toMonoidHom (u ^ i) = 1 := by
    rw [map_zpow, hu_unit, one_zpow]
  exact congrArg Units.val hpow

/-- The formal power-series Tate-twist parameter
$\Theta_{u, i}(X) = u^i (1 + X) - 1 \in R⟦X⟧$. -/
noncomputable def twistSeriesParam {R : Type*} [CommRing R] (u : Rˣ) (i : ℤ) : R⟦X⟧ :=
  PowerSeries.C ((u ^ i : Rˣ) : R) * (1 + PowerSeries.X) - 1

/-- Definitional expansion of `twistSeriesParam`. -/
theorem twistSeriesParam_def {R : Type*} [CommRing R] (u : Rˣ) (i : ℤ) :
    twistSeriesParam u i = PowerSeries.C ((u ^ i : Rˣ) : R) * (1 + PowerSeries.X) - 1 :=
  rfl

/-- `twistSeriesParam u i` is the formal power-series coercion of `twistPolyParam u i`. -/
@[scoped simp]
theorem coe_twistPolyParam {R : Type*} [CommRing R] (u : Rˣ) (i : ℤ) :
    ((twistPolyParam u i : R[X]) : R⟦X⟧) = twistSeriesParam u i := by
  rw [twistPolyParam_def, twistSeriesParam_def]
  simp

/-- The constant coefficient of `twistSeriesParam u i` is `(u ^ i : Rˣ) - 1`. -/
@[scoped simp]
theorem constantCoeff_twistSeriesParam {R : Type*} [CommRing R] (u : Rˣ) (i : ℤ) :
    PowerSeries.constantCoeff (twistSeriesParam u i) = ((u ^ i : Rˣ) : R) - 1 := by
  rw [twistSeriesParam_def]
  simp

/-- Adding `1` to `twistSeriesParam u i` recovers `C (u ^ i) * (1 + X)` in `R⟦X⟧`. -/
@[scoped simp]
theorem one_add_twistSeriesParam {R : Type*} [CommRing R] (u : Rˣ) (i : ℤ) :
    1 + twistSeriesParam u i = PowerSeries.C ((u ^ i : Rˣ) : R) * (1 + PowerSeries.X) :=
  add_sub_cancel 1 _

/-- At `i = 0`, `twistSeriesParam u 0 = X` in `R⟦X⟧`. -/
@[scoped simp]
theorem twistSeriesParam_zero {R : Type*} [CommRing R] (u : Rˣ) :
    twistSeriesParam u 0 = PowerSeries.X := by
  rw [← coe_twistPolyParam, twistPolyParam_zero, Polynomial.coe_X]

section AdicComplete

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-- Topological nilpotence (`PowerSeries.HasEval`) of `twistSeriesParam u i` over an $I$-adically
complete ring `O` when `(u : O) - 1 ∈ I`. -/
theorem hasEval_twistSeriesParam {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) :
    let : WithIdeal O := ⟨I⟩
    PowerSeries.HasEval (twistSeriesParam u i) := by
  let : WithIdeal O := ⟨I⟩
  have hCS : CompleteSpace O ∧ T2Space O :=
    (IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance
  have : CompleteSpace O := hCS.1
  have : T2Space O := hCS.2
  refine MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff ?_
  change IsTopologicallyNilpotent (PowerSeries.constantCoeff (twistSeriesParam u i))
  rw [constantCoeff_twistSeriesParam]
  exact WithIdeal.isTopologicallyNilpotent_of_mem (zpow_sub_one_mem_of_sub_one_mem hu i)

/-- The `O`-algebra endomorphism of `O⟦X⟧` given by formal evaluation at `twistSeriesParam u i`
over an $I$-adically complete ring `O` with `(u : O) - 1 ∈ I`. -/
noncomputable def twistSeriesAlgHom {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) : O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  let : WithIdeal O := ⟨I⟩
  have : CompleteSpace O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).1
  have : T2Space O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).2
  PowerSeries.aeval (hasEval_twistSeriesParam hu i)

/-- `twistSeriesAlgHom hu i` extends `twistPoly u i` along coercion `O[X] → O⟦X⟧`. -/
theorem twistSeriesAlgHom_coe_poly {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) (P : O[X]) :
    twistSeriesAlgHom hu i (P : O⟦X⟧) = ((twistPoly u i P : O[X]) : O⟦X⟧) := by
  let : WithIdeal O := ⟨I⟩
  have : CompleteSpace O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).1
  have : T2Space O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).2
  change PowerSeries.aeval (hasEval_twistSeriesParam hu i) (P : O⟦X⟧) = _
  rw [PowerSeries.aeval_coe, twistPoly_eq_aeval, ← coe_twistPolyParam]
  simpa [PowerSeries.map_id] using
    Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom O)
      (twistPolyParam u i) P

/-- Continuity of `twistSeriesAlgHom hu i` with respect to the product of $I$-adic topologies on
`O⟦X⟧`. -/
theorem continuous_twistSeriesAlgHom {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) :
    let : WithIdeal O := ⟨I⟩
    Continuous (twistSeriesAlgHom hu i) := by
  let : WithIdeal O := ⟨I⟩
  have : CompleteSpace O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).1
  have : T2Space O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).2
  exact PowerSeries.continuous_aeval (R := O) (hasEval_twistSeriesParam hu i)

private lemma eq_of_agree_on_poly {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {φ ψ : O⟦X⟧ →ₐ[O] O⟦X⟧}
    (hφ : let : WithIdeal O := ⟨I⟩
      Continuous φ)
    (hψ : let : WithIdeal O := ⟨I⟩
      Continuous ψ)
    (hpoly : ∀ P : O[X], φ (P : O⟦X⟧) = ψ (P : O⟦X⟧)) : φ = ψ := by
  let : WithIdeal O := ⟨I⟩
  have : T2Space O := ((IsAdic.isAdicComplete_iff (I := I) rfl).mp inferInstance).2
  exact AlgHom.coe_fn_injective
    ((PowerSeries.WithPiTopology.denseRange_toPowerSeries O).equalizer hφ hψ (funext hpoly))

private lemma twistSeriesAlgHom_zero {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) :
    twistSeriesAlgHom hu 0 = AlgHom.id O O⟦X⟧ := by
  refine eq_of_agree_on_poly (I := I) (continuous_twistSeriesAlgHom hu 0) (by
    let : WithIdeal O := ⟨I⟩
    exact continuous_id) fun P ↦ ?_
  rw [twistSeriesAlgHom_coe_poly, twistPoly_zero, AlgHom.id_apply]

private lemma twistSeriesAlgHom_comp {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O]
    {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i j : ℤ) :
    (twistSeriesAlgHom hu i).comp (twistSeriesAlgHom hu j) =
      twistSeriesAlgHom hu (i + j) := by
  refine eq_of_agree_on_poly (I := I) (by
    let : WithIdeal O := ⟨I⟩
    exact (continuous_twistSeriesAlgHom hu i).comp (continuous_twistSeriesAlgHom hu j))
    (continuous_twistSeriesAlgHom hu (i + j)) fun P ↦ ?_
  rw [AlgHom.comp_apply, twistSeriesAlgHom_coe_poly, twistSeriesAlgHom_coe_poly,
    twistSeriesAlgHom_coe_poly, twistPoly_twistPoly]

/-- Over an $I$-adically complete commutative ring `O`, any unit `u : Oˣ` with `(u : O) - 1 ∈ I`
and integer `i : ℤ` induce the `O`-algebra automorphism `twistSeriesAlgEquiv hu i : O⟦X⟧ ≃ₐ[O] O⟦X⟧`
sending `1 + X` to `C (u ^ i) * (1 + X)`. -/
noncomputable def twistSeriesAlgEquiv {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) : O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  AlgEquiv.ofAlgHom (twistSeriesAlgHom hu i) (twistSeriesAlgHom hu (-i))
    (by rw [twistSeriesAlgHom_comp, add_neg_cancel, twistSeriesAlgHom_zero])
    (by rw [twistSeriesAlgHom_comp, neg_add_cancel, twistSeriesAlgHom_zero])

/-- Over an $I$-adically complete commutative ring `O`, any unit `u : Oˣ` with `(u : O) - 1 ∈ I`
and integer `i : ℤ` induce the ring automorphism `twistSeriesEquiv hu i : O⟦X⟧ ≃+* O⟦X⟧` sending
`1 + X` to `C (u ^ i) * (1 + X)`. -/
noncomputable def twistSeriesEquiv {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) : O⟦X⟧ ≃+* O⟦X⟧ :=
  (twistSeriesAlgEquiv hu i).toRingEquiv

end AdicComplete

section PowerSeriesLaws

variable {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O] {u : Oˣ}

/-- `twistSeriesAlgEquiv hu i` agrees pointwise with `twistSeriesAlgHom hu i`. -/
theorem twistSeriesAlgEquiv_apply (hu : (u : O) - 1 ∈ I) (i : ℤ) (F : O⟦X⟧) :
    twistSeriesAlgEquiv hu i F = twistSeriesAlgHom hu i F :=
  rfl

/-- `twistSeriesEquiv hu i` agrees pointwise with `twistSeriesAlgHom hu i`. -/
theorem twistSeriesEquiv_apply (hu : (u : O) - 1 ∈ I) (i : ℤ) (F : O⟦X⟧) :
    twistSeriesEquiv hu i F = twistSeriesAlgHom hu i F :=
  rfl

/-- `twistSeriesAlgEquiv hu i` extends `twistPoly u i` along coercion `O[X] → O⟦X⟧`. -/
@[scoped simp]
theorem twistSeriesAlgEquiv_coe_poly (hu : (u : O) - 1 ∈ I) (i : ℤ) (P : O[X]) :
    twistSeriesAlgEquiv hu i (P : O⟦X⟧) = ((twistPoly u i P : O[X]) : O⟦X⟧) :=
  twistSeriesAlgHom_coe_poly hu i P

/-- `twistSeriesEquiv hu i` extends `twistPoly u i` along coercion `O[X] → O⟦X⟧`. -/
@[scoped simp]
theorem twistSeriesEquiv_coe_poly (hu : (u : O) - 1 ∈ I) (i : ℤ) (P : O[X]) :
    twistSeriesEquiv hu i (P : O⟦X⟧) = ((twistPoly u i P : O[X]) : O⟦X⟧) :=
  twistSeriesAlgHom_coe_poly hu i P

/-- `twistSeriesEquiv hu i` sends `X` to `twistSeriesParam u i`. -/
@[scoped simp]
theorem twistSeriesEquiv_X (hu : (u : O) - 1 ∈ I) (i : ℤ) :
    twistSeriesEquiv hu i PowerSeries.X = twistSeriesParam u i := by
  rw [← Polynomial.coe_X, twistSeriesEquiv_coe_poly, twistPoly_X, coe_twistPolyParam]

/-- `twistSeriesEquiv hu i` fixes constant power series `PowerSeries.C r`. -/
@[scoped simp]
theorem twistSeriesEquiv_C (hu : (u : O) - 1 ∈ I) (i : ℤ) (r : O) :
    twistSeriesEquiv hu i (PowerSeries.C r) = PowerSeries.C r := by
  rw [← Polynomial.coe_C, twistSeriesEquiv_coe_poly, twistPoly_C, Polynomial.coe_C]

/-- `twistSeriesEquiv hu i` sends `1 + X` to `C (u ^ i) * (1 + X)` in `O⟦X⟧`. -/
theorem twistSeriesEquiv_one_add_X (hu : (u : O) - 1 ∈ I) (i : ℤ) :
    twistSeriesEquiv hu i (1 + PowerSeries.X) =
      PowerSeries.C ((u ^ i : Oˣ) : O) * (1 + PowerSeries.X) := by
  rw [map_add, map_one, twistSeriesEquiv_X, one_add_twistSeriesParam]

/-- `twistSeriesEquiv hu i` sends `(1 + X) ^ k` to `C ((u ^ i) ^ k) * (1 + X) ^ k` in `O⟦X⟧`. -/
theorem twistSeriesEquiv_one_add_X_pow (hu : (u : O) - 1 ∈ I) (i : ℤ) (k : ℕ) :
    twistSeriesEquiv hu i ((1 + PowerSeries.X) ^ k) =
      PowerSeries.C (((u ^ i) ^ k : Oˣ) : O) * (1 + PowerSeries.X) ^ k := by
  rw [map_pow, twistSeriesEquiv_one_add_X, mul_pow, ← map_pow, Units.val_pow_eq_pow_val]

/-- At `i = 0`, `twistSeriesAlgEquiv hu 0` is `AlgEquiv.refl`. -/
@[scoped simp]
theorem twistSeriesAlgEquiv_zero (hu : (u : O) - 1 ∈ I) :
    twistSeriesAlgEquiv hu 0 = AlgEquiv.refl := by
  refine AlgEquiv.ext fun F ↦ ?_
  rw [twistSeriesAlgEquiv_apply, twistSeriesAlgHom_zero]
  rfl

/-- At `i = 0`, `twistSeriesEquiv hu 0` is `RingEquiv.refl`. -/
@[scoped simp]
theorem twistSeriesEquiv_zero (hu : (u : O) - 1 ∈ I) :
    twistSeriesEquiv hu 0 = RingEquiv.refl O⟦X⟧ := by
  refine RingEquiv.ext fun F ↦ ?_
  rw [twistSeriesEquiv_apply, twistSeriesAlgHom_zero, AlgHom.id_apply, RingEquiv.refl_apply]

/-- Group action law
`twistSeriesEquiv hu (i + j) F = twistSeriesEquiv hu i (twistSeriesEquiv hu j F)`. -/
theorem twistSeriesEquiv_add (hu : (u : O) - 1 ∈ I) (i j : ℤ) (F : O⟦X⟧) :
    twistSeriesEquiv hu (i + j) F = twistSeriesEquiv hu i (twistSeriesEquiv hu j F) := by
  rw [twistSeriesEquiv_apply, twistSeriesEquiv_apply, twistSeriesEquiv_apply,
    ← twistSeriesAlgHom_comp, AlgHom.comp_apply]

/-- Sequential application of `twistSeriesEquiv` adds the integer twist exponents. -/
@[scoped simp]
theorem twistSeriesEquiv_twistSeriesEquiv (hu : (u : O) - 1 ∈ I) (i j : ℤ) (F : O⟦X⟧) :
    twistSeriesEquiv hu i (twistSeriesEquiv hu j F) = twistSeriesEquiv hu (i + j) F :=
  (twistSeriesEquiv_add hu i j F).symm

/-- Transitivity of `twistSeriesAlgEquiv` under `AlgEquiv.trans`. -/
theorem twistSeriesAlgEquiv_trans (hu : (u : O) - 1 ∈ I) (i j : ℤ) :
    (twistSeriesAlgEquiv hu j).trans (twistSeriesAlgEquiv hu i) =
      twistSeriesAlgEquiv hu (i + j) := by
  refine AlgEquiv.ext fun F ↦ ?_
  exact twistSeriesEquiv_twistSeriesEquiv hu i j F

/-- Transitivity of `twistSeriesEquiv` under `RingEquiv.trans`. -/
theorem twistSeriesEquiv_trans (hu : (u : O) - 1 ∈ I) (i j : ℤ) :
    (twistSeriesEquiv hu j).trans (twistSeriesEquiv hu i) = twistSeriesEquiv hu (i + j) :=
  RingEquiv.ext (twistSeriesEquiv_twistSeriesEquiv hu i j)

/-- Inverse cancellation `twistSeriesEquiv hu (-i) (twistSeriesEquiv hu i F) = F`. -/
@[scoped simp]
theorem twistSeriesEquiv_neg_cancel_left (hu : (u : O) - 1 ∈ I) (i : ℤ) (F : O⟦X⟧) :
    twistSeriesEquiv hu (-i) (twistSeriesEquiv hu i F) = F := by
  rw [twistSeriesEquiv_twistSeriesEquiv, neg_add_cancel, twistSeriesEquiv_zero,
    RingEquiv.refl_apply]

/-- Inverse cancellation `twistSeriesEquiv hu i (twistSeriesEquiv hu (-i) F) = F`. -/
@[scoped simp]
theorem twistSeriesEquiv_neg_cancel (hu : (u : O) - 1 ∈ I) (i : ℤ) (F : O⟦X⟧) :
    twistSeriesEquiv hu i (twistSeriesEquiv hu (-i) F) = F := by
  rw [twistSeriesEquiv_twistSeriesEquiv, add_neg_cancel, twistSeriesEquiv_zero,
    RingEquiv.refl_apply]

/-- Symmetry of `twistSeriesAlgEquiv`:
`(twistSeriesAlgEquiv hu i).symm = twistSeriesAlgEquiv hu (-i)`. -/
@[scoped simp]
theorem twistSeriesAlgEquiv_symm (hu : (u : O) - 1 ∈ I) (i : ℤ) :
    (twistSeriesAlgEquiv hu i).symm = twistSeriesAlgEquiv hu (-i) := by
  refine AlgEquiv.ext fun F ↦ (AlgEquiv.symm_apply_eq _).mpr ?_
  exact (twistSeriesEquiv_neg_cancel hu i F).symm

/-- Symmetry of `twistSeriesEquiv`: `(twistSeriesEquiv hu i).symm = twistSeriesEquiv hu (-i)`. -/
@[scoped simp]
theorem twistSeriesEquiv_symm (hu : (u : O) - 1 ∈ I) (i : ℤ) :
    (twistSeriesEquiv hu i).symm = twistSeriesEquiv hu (-i) := by
  refine RingEquiv.ext fun F ↦ (RingEquiv.symm_apply_eq _).mpr ?_
  exact (twistSeriesEquiv_neg_cancel hu i F).symm

/-- Shifted formal power-series principal-ideal quotient ring isomorphism
`(O⟦X⟧ ⧸ Ideal.span {F}) ≃+* (O⟦X⟧ ⧸ Ideal.span {twistSeriesEquiv hu i F})`. -/
noncomputable def quotientSpanTwistSeriesEquiv (hu : (u : O) - 1 ∈ I) (i : ℤ) (F : O⟦X⟧) :
    (O⟦X⟧ ⧸ Ideal.span {F}) ≃+* (O⟦X⟧ ⧸ Ideal.span {twistSeriesEquiv hu i F}) :=
  Ideal.quotientEquiv (Ideal.span {F}) (Ideal.span {twistSeriesEquiv hu i F})
    (twistSeriesEquiv hu i)
    (by rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom])

/-- Action of `quotientSpanTwistSeriesEquiv` on residue classes. -/
@[scoped simp]
theorem quotientSpanTwistSeriesEquiv_mk (hu : (u : O) - 1 ∈ I) (i : ℤ) (F G : O⟦X⟧) :
    quotientSpanTwistSeriesEquiv hu i F (Ideal.Quotient.mk (Ideal.span {F}) G) =
      Ideal.Quotient.mk (Ideal.span {twistSeriesEquiv hu i F}) (twistSeriesEquiv hu i G) :=
  rfl

/-- Action of `twistSeriesEquiv hu i` on `Iwasawa.omegaSeries`:
`twistSeriesEquiv hu i (omegaSeries p O n) = C ((u ^ i) ^ p ^ n) * (1 + X) ^ p ^ n - 1`. -/
theorem twistSeriesEquiv_omegaSeries (p : ℕ) (hu : (u : O) - 1 ∈ I) (i : ℤ) (n : ℕ) :
    twistSeriesEquiv hu i (Iwasawa.omegaSeries p O n) =
      PowerSeries.C (((u ^ i) ^ p ^ n : Oˣ) : O) * (1 + PowerSeries.X) ^ p ^ n - 1 := by
  rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_one,
    twistSeriesEquiv_one_add_X_pow]

/-- Exact constant coefficient of `twistSeriesEquiv hu i (omegaSeries p O n)`. -/
@[scoped simp]
theorem constantCoeff_twistSeriesEquiv_omegaSeries (p : ℕ) (hu : (u : O) - 1 ∈ I) (i : ℤ)
    (n : ℕ) :
    PowerSeries.constantCoeff (twistSeriesEquiv hu i (Iwasawa.omegaSeries p O n)) =
      (((u ^ i) ^ p ^ n : Oˣ) : O) - 1 := by
  rw [twistSeriesEquiv_omegaSeries]
  simp

/-- Multiplicative cocycle compatibility of `twistSeriesEquiv` with `Iwasawa.nuSeries` for
`k ≤ m ≤ n`. -/
theorem twistSeriesEquiv_nuSeries_mul_nuSeries (p : ℕ) (hu : (u : O) - 1 ∈ I) (i : ℤ)
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    twistSeriesEquiv hu i (Iwasawa.nuSeries p O k m) *
        twistSeriesEquiv hu i (Iwasawa.nuSeries p O m n) =
      twistSeriesEquiv hu i (Iwasawa.nuSeries p O k n) := by
  rw [← map_mul, Iwasawa.nuSeries_mul_nuSeries p O hkm hmn]

/-- Factorization compatibility of `twistSeriesEquiv` with `Iwasawa.nuSeries` and
`Iwasawa.omegaSeries` for prime `p` and `m ≤ n`. -/
theorem twistSeriesEquiv_nuSeries_mul_omegaSeries (p : ℕ) [Fact p.Prime] (hu : (u : O) - 1 ∈ I)
    (i : ℤ) {m n : ℕ} (h : m ≤ n) :
    twistSeriesEquiv hu i (Iwasawa.nuSeries p O m n) *
        twistSeriesEquiv hu i (Iwasawa.omegaSeries p O m) =
      twistSeriesEquiv hu i (Iwasawa.omegaSeries p O n) := by
  rw [← map_mul, Iwasawa.nuSeries_mul_omegaSeries p O h]

end PowerSeriesLaws

section PadicPowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- A principal unit `u ∈ TauCeti.unitsPrincipal p 1` satisfies
`(u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]`. -/
theorem sub_one_mem_maximalIdeal_of_mem_unitsPrincipal {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  simpa only [pow_one] using TauCeti.mem_unitsPrincipal_iff.mp hu

/-- Specialization of `twistSeriesAlgEquiv` to `ℤ_[p]⟦X⟧` for any principal unit
`u ∈ TauCeti.unitsPrincipal p 1`. -/
noncomputable def padicTwistSeriesAlgEquiv {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1)
    (i : ℤ) : ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  twistSeriesAlgEquiv (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu) i

/-- Specialization of `twistSeriesEquiv` to `ℤ_[p]⟦X⟧` for any principal unit
`u ∈ TauCeti.unitsPrincipal p 1`. -/
noncomputable def padicTwistSeriesEquiv {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1)
    (i : ℤ) : ℤ_[p]⟦X⟧ ≃+* ℤ_[p]⟦X⟧ :=
  (padicTwistSeriesAlgEquiv hu i).toRingEquiv

/-- `padicTwistSeriesEquiv` agrees with `twistSeriesEquiv` at `maximalIdeal ℤ_[p]`. -/
theorem padicTwistSeriesEquiv_def {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (i : ℤ) :
    padicTwistSeriesEquiv hu i =
      twistSeriesEquiv (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu) i :=
  rfl

/-- `padicTwistSeriesEquiv hu i` extends `twistPoly u i` along coercion `ℤ_[p][X] → ℤ_[p]⟦X⟧`. -/
@[scoped simp]
theorem padicTwistSeriesEquiv_coe_poly {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1)
    (i : ℤ) (P : ℤ_[p][X]) :
    padicTwistSeriesEquiv hu i (P : ℤ_[p]⟦X⟧) = ((twistPoly u i P : ℤ_[p][X]) : ℤ_[p]⟦X⟧) :=
  twistSeriesEquiv_coe_poly (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu) i P

/-- At `i = 0`, `padicTwistSeriesEquiv hu 0` is the identity ring equivalence on `ℤ_[p]⟦X⟧`. -/
@[scoped simp]
theorem padicTwistSeriesEquiv_zero {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    padicTwistSeriesEquiv hu 0 = RingEquiv.refl ℤ_[p]⟦X⟧ :=
  twistSeriesEquiv_zero (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu)

/-- Additive group law for `padicTwistSeriesEquiv`. -/
theorem padicTwistSeriesEquiv_add {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1)
    (i j : ℤ) (F : ℤ_[p]⟦X⟧) :
    padicTwistSeriesEquiv hu (i + j) F =
      padicTwistSeriesEquiv hu i (padicTwistSeriesEquiv hu j F) :=
  twistSeriesEquiv_add (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu) i j F

/-- Constant coefficient of `padicTwistSeriesEquiv hu i (omegaSeries p ℤ_[p] n)`. -/
@[scoped simp]
theorem constantCoeff_padicTwistSeriesEquiv_omegaSeries {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (i : ℤ) (n : ℕ) :
    PowerSeries.constantCoeff (padicTwistSeriesEquiv hu i (Iwasawa.omegaSeries p ℤ_[p] n)) =
      (((u ^ i) ^ p ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 :=
  constantCoeff_twistSeriesEquiv_omegaSeries p
    (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu) i n

end PadicPowerSeries

end PowerSeriesTwist

/-! ### 4. Concrete Character-Twist Realizations and Central-Twist Vanishing -/

section ConcreteRealizations

/-- Concrete principal unit `u = 4 ∈ ℤ_[3]ˣ` (`4 = 1 + 3`, exact level `s = 1`). -/
noncomputable def unitFourPadicThree : ℤ_[3]ˣ :=
  (TauCeti.unitsPrincipalMk (p := 3) (f := 1) one_ne_zero (v := 4) ⟨1, by norm_num⟩).1

/-- Membership of `unitFourPadicThree` in `TauCeti.unitsPrincipal 3 1`. -/
theorem unitFourPadicThree_mem_unitsPrincipal :
    unitFourPadicThree ∈ TauCeti.unitsPrincipal 3 1 :=
  (TauCeti.unitsPrincipalMk (p := 3) (f := 1) one_ne_zero (v := 4) ⟨1, by norm_num⟩).2

/-- The underlying `3`-adic integer of `unitFourPadicThree` is `4`. -/
@[scoped simp]
theorem coe_unitFourPadicThree : (unitFourPadicThree : ℤ_[3]) = 4 :=
  TauCeti.coe_unitsPrincipalMk (p := 3) (f := 1) one_ne_zero (v := 4) ⟨1, by norm_num⟩

/-- Unit-factorization `(unitFourPadicThree : ℤ_[3]) - 1 = 3 ^ 1 * 1` (`s = 1`, `w = 1`). -/
theorem unitFourPadicThree_sub_one :
    (unitFourPadicThree : ℤ_[3]) - 1 = (3 : ℤ_[3]) ^ 1 * ((1 : ℤ_[3]ˣ) : ℤ_[3]) := by
  rw [coe_unitFourPadicThree, Units.val_one]
  norm_num

/-- Concrete dyadic principal unit `u = 5 ∈ ℤ_[2]ˣ` (`5 = 1 + 4`, exact level `s = 2`). -/
noncomputable def unitFivePadicTwo : ℤ_[2]ˣ :=
  (TauCeti.unitsPrincipalMk (p := 2) (f := 2) two_ne_zero (v := 5) ⟨1, by norm_num⟩).1

/-- The underlying `2`-adic integer of `unitFivePadicTwo` is `5`. -/
@[scoped simp]
theorem coe_unitFivePadicTwo : (unitFivePadicTwo : ℤ_[2]) = 5 :=
  TauCeti.coe_unitsPrincipalMk (p := 2) (f := 2) two_ne_zero (v := 5) ⟨1, by norm_num⟩

/-- Unit-factorization `(unitFivePadicTwo : ℤ_[2]) - 1 = 2 ^ 2 * 1` (`s = 2`, `w = 1`). -/
theorem unitFivePadicTwo_sub_one :
    (unitFivePadicTwo : ℤ_[2]) - 1 = (2 : ℤ_[2]) ^ 2 * ((1 : ℤ_[2]ˣ) : ℤ_[2]) := by
  rw [coe_unitFivePadicTwo, Units.val_one]
  norm_num

/-- **Concrete Realization 1 (`p = 3`, `u = 4`, quadratic Eisenstein polynomial and power series).**
Explicitly computes `twistPoly unitFourPadicThree 1 (X ^ 2 + 3 * X + 3) = 16 * X ^ 2 + 36 * X + 21`,
its power-series image under `padicTwistSeriesEquiv`, and inverse twist cancellation in `ℤ_[3]⟦X⟧`.
-/
theorem witness_padicThree_quadratic_twist_action :
    twistPoly unitFourPadicThree 1 (Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) =
        16 * Polynomial.X ^ 2 + 36 * Polynomial.X + 21 ∧
      padicTwistSeriesEquiv unitFourPadicThree_mem_unitsPrincipal (-1)
          (padicTwistSeriesEquiv unitFourPadicThree_mem_unitsPrincipal 1
            ((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) : ℤ_[3]⟦X⟧)) =
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) : ℤ_[3]⟦X⟧) ∧
      quotientSpanTwistPolyEquiv unitFourPadicThree 1
          (Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X])
          (Ideal.Quotient.mk _ Polynomial.X) =
        Ideal.Quotient.mk _ (4 * (1 + Polynomial.X) - 1) ∧
      quotientSpanTwistSeriesEquiv
          (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal unitFourPadicThree_mem_unitsPrincipal) 1
          (PowerSeries.X : ℤ_[3]⟦X⟧) (Ideal.Quotient.mk _ 1) =
        Ideal.Quotient.mk _ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twistPoly_def, twistPolyParam_def, zpow_one, coe_unitFourPadicThree]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.ofNat_comp, Polynomial.C_ofNat]
    ring
  · rw [padicTwistSeriesEquiv_def, padicTwistSeriesEquiv_def, twistSeriesEquiv_neg_cancel_left]
  · rw [quotientSpanTwistPolyEquiv_mk, twistPoly_X, twistPolyParam_def, zpow_one,
      coe_unitFourPadicThree, Polynomial.C_ofNat]
  · rw [quotientSpanTwistSeriesEquiv_mk, map_one]

/-- **Concrete Realization 2 (`p = 2`, `u = 5`, level-`1` cyclotomic polynomial).** Computes
`twistPoly unitFivePadicTwo 1 (omegaPoly 2 ℤ_[2] 1) = 25 * (1 + X) ^ 2 - 1` and its constant term
`24`. -/
theorem witness_padicTwo_five_omegaPoly_twist :
    twistPoly unitFivePadicTwo 1 (Iwasawa.omegaPoly 2 ℤ_[2] 1) =
        25 * (1 + Polynomial.X) ^ 2 - 1 ∧
      (twistPoly unitFivePadicTwo 1 (Iwasawa.omegaPoly 2 ℤ_[2] 1)).eval 0 = 24 := by
  refine ⟨?_, ?_⟩
  · rw [twistPoly_omegaPoly, zpow_one, pow_one, Units.val_pow_eq_pow_val, coe_unitFivePadicTwo]
    norm_num
    rw [Polynomial.C_ofNat]
    exact Or.inl rfl
  · rw [eval_zero_twistPoly_omegaPoly, zpow_one, pow_one, Units.val_pow_eq_pow_val,
      coe_unitFivePadicTwo]
    norm_num

/-- **Sharpness Counterexample: Central twist `i = 0`.** At `i = 0`, the constant term of
`twistPoly u 0 (omegaPoly p R n)` vanishes identically for every level `n : ℕ`. -/
theorem counterexample_central_twist_zero {R : Type*} [CommRing R] (p : ℕ) (u : Rˣ) (n : ℕ) :
    (twistPoly u 0 (Iwasawa.omegaPoly p R n)).eval 0 = 0 := by
  rw [twistPoly_zero, Iwasawa.eval_zero_omegaPoly]

/-- Formal power-series version of the central-twist vanishing counterexample over `ℤ_[p]`. -/
theorem counterexample_central_twist_zero_series (p : ℕ) [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (n : ℕ) :
    PowerSeries.constantCoeff (padicTwistSeriesEquiv hu 0 (Iwasawa.omegaSeries p ℤ_[p] n)) = 0 := by
  rw [padicTwistSeriesEquiv_zero, RingEquiv.refl_apply, Iwasawa.constantCoeff_omegaSeries]

end ConcreteRealizations

end EtaleCohomology.TowerDescent

end
