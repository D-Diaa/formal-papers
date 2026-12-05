module

public import PaperLib.Optimization.Control.RationalTransferMatrix.Proper
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Complex and Infinite-Frequency Evaluation of Proper Transfer Matrices

Complex frequency evaluation `evalComplex` and infinite-frequency feedthrough evaluation
`evalInfty` for real rational functions (`RatFunc ℝ`) and rational transfer matrices
(`Matrix m p (RatFunc ℝ)`), building on
`PaperLib.Optimization.Control.RationalTransferMatrix.Proper`:

1. **Scalar complex evaluation (`RatFunc.evalComplex`)**:
   Evaluation at `s : ℂ` via reduced numerator and denominator, arithmetic laws, bundled
   subalgebra/subring `RatFunc.evalComplexSubalgebra` and `RatFunc.evalComplexSubring`, bundled
   homomorphisms `RatFunc.evalComplexAlgHom` and `RatFunc.evalComplexRingHom`, and conjugate
   symmetry `RatFunc.evalComplex_star`.
2. **Scalar infinite-frequency evaluation and asymptotics (`RatFunc.evalInfty`)**:
   Feedthrough limit `r(∞)` on proper rational functions (`RatFunc.IsProper`), homomorphism laws
   under `+`, `-`, `*`, scalar multiplication, finite sums and products, high-frequency limits
   along `Filter.cocompact ℂ` and `Bornology.cobounded ℂ`, and frequency-domain unit/inversion
   criteria for `RatFunc.IsProperRHInfty`.
3. **Matrix evaluation (`Matrix.evalComplex`, `Matrix.evalInfty`)**:
   Entrywise complex and infinite-frequency matrix evaluation, ring and block-matrix homomorphism
   laws on `Matrix.IsRHInfty` and `Matrix.IsProperRatFunc`, determinant preservation, conjugate
   symmetry along the imaginary axis, and high-frequency matrix convergence.
4. **Non-vacuity witnesses**:
   Explicit scalar and `2 × 2` transfer-matrix evaluation witnesses.

## Main declarations

* `RatFunc.evalComplex`, `RatFunc.evalComplexSubalgebra`, `RatFunc.evalComplexSubring`,
  `RatFunc.evalComplexAlgHom`, `RatFunc.evalComplexRingHom`, `RatFunc.evalComplex_star`.
* `RatFunc.evalInfty`, `RatFunc.evalInfty_div_of_natDegree_le`,
  `RatFunc.IsProper.evalInfty_add`, `RatFunc.IsProper.evalInfty_mul`,
  `RatFunc.IsProper.evalInfty_sum`, `RatFunc.IsProper.evalInfty_prod`,
  `RatFunc.IsProper.tendsto_evalComplex_cocompact`,
  `RatFunc.IsProper.tendsto_evalComplex_cobounded`.
* `RatFunc.IsProperRHInfty.evalDenom_ne_zero`,
  `RatFunc.IsProperRHInfty.exists_mul_eq_one_iff_eval`,
  `RatFunc.IsProperRHInfty.inv_of_eval_ne_zero`.
* `Matrix.evalComplex`, `Matrix.evalInfty`, `Matrix.IsRHInfty.evalComplex_add`,
  `Matrix.IsRHInfty.evalComplex_mul`, `Matrix.IsRHInfty.evalComplex_det`,
  `Matrix.evalComplex_neg_I_mul`, `Matrix.IsProperRatFunc.evalInfty_add`,
  `Matrix.IsProperRatFunc.evalInfty_mul`, `Matrix.IsProperRatFunc.evalInfty_det`,
  `Matrix.IsProperRatFunc.tendsto_evalComplex_cocompact`.
* `RatFunc.exists_evalComplex_evalInfty_witnesses`,
  `Matrix.exists_evalComplex_evalInfty_fin_two_witness`.
-/

public section

open Filter Polynomial Topology

/-! ### 1. Scalar Complex Evaluation and Infinite-Frequency Feedthrough -/

namespace RatFunc

section ComplexEvaluation

/-- Evaluation of a real rational function `r : RatFunc ℝ` at a complex frequency `s : ℂ` via
its reduced numerator and denominator polynomials. -/
noncomputable def evalComplex (r : RatFunc ℝ) (s : ℂ) : ℂ :=
  (r.num.map (algebraMap ℝ ℂ)).eval s / (r.denom.map (algebraMap ℝ ℂ)).eval s

/-- Definitional unfolding of `RatFunc.evalComplex`. -/
theorem evalComplex_def (r : RatFunc ℝ) (s : ℂ) :
    r.evalComplex s =
      (r.num.map (algebraMap ℝ ℂ)).eval s / (r.denom.map (algebraMap ℝ ℂ)).eval s := by
  rfl

private theorem evalComplex_eq_eval (r : RatFunc ℝ) (s : ℂ) :
    r.evalComplex s = RatFunc.eval (algebraMap ℝ ℂ) s r := by
  simp [evalComplex, RatFunc.eval, Polynomial.eval_map]

@[simp, grind =] lemma evalComplex_zero (s : ℂ) : (0 : RatFunc ℝ).evalComplex s = 0 := by
  simp [evalComplex]

@[simp, grind =] lemma evalComplex_one (s : ℂ) : (1 : RatFunc ℝ).evalComplex s = 1 := by
  simp [evalComplex]

@[simp, grind =] lemma evalComplex_C (c : ℝ) (s : ℂ) :
    (RatFunc.C c).evalComplex s = (c : ℂ) := by
  simp [evalComplex]

@[simp, grind =] lemma evalComplex_X (s : ℂ) : (RatFunc.X : RatFunc ℝ).evalComplex s = s := by
  simp [evalComplex]

@[simp, grind =] lemma evalComplex_neg (r : RatFunc ℝ) (s : ℂ) :
    (-r).evalComplex s = -(r.evalComplex s) := by
  rw [evalComplex, RatFunc.num_neg_eq, RatFunc.denom_neg_eq, Polynomial.map_neg,
    Polynomial.eval_neg, neg_div, ← evalComplex]

@[simp] theorem evalComplex_algebraMap (p : ℝ[X]) (s : ℂ) :
    (algebraMap ℝ[X] (RatFunc ℝ) p).evalComplex s = (p.map (algebraMap ℝ ℂ)).eval s := by
  simp [evalComplex]

/-- Complex evaluation commutes with real scalar multiplication. -/
theorem evalComplex_smul (c : ℝ) (r : RatFunc ℝ) (s : ℂ) :
    (c • r).evalComplex s = (c : ℂ) * r.evalComplex s := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [evalComplex, RatFunc.num_smul c r, RatFunc.denom_smul hc r, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc, ← evalComplex]
    rfl

/-- Complex evaluation preserves sums whenever both denominators are nonzero at `s`. -/
theorem evalComplex_add {x y : RatFunc ℝ} {s : ℂ}
    (hx : (x.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0)
    (hy : (y.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (x + y).evalComplex s = x.evalComplex s + y.evalComplex s := by
  simp_rw [evalComplex_eq_eval]
  exact RatFunc.eval_add (algebraMap ℝ ℂ) s (by rwa [← Polynomial.eval_map])
    (by rwa [← Polynomial.eval_map])

/-- Complex evaluation preserves differences whenever both denominators are nonzero at `s`. -/
theorem evalComplex_sub {x y : RatFunc ℝ} {s : ℂ}
    (hx : (x.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0)
    (hy : (y.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (x - y).evalComplex s = x.evalComplex s - y.evalComplex s := by
  rw [sub_eq_add_neg, evalComplex_add hx (by simpa [RatFunc.denom_neg_eq y] using hy),
    evalComplex_neg, sub_eq_add_neg]

/-- Complex evaluation preserves products whenever both denominators are nonzero at `s`. -/
theorem evalComplex_mul {x y : RatFunc ℝ} {s : ℂ}
    (hx : (x.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0)
    (hy : (y.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (x * y).evalComplex s = x.evalComplex s * y.evalComplex s := by
  simp_rw [evalComplex_eq_eval]
  exact RatFunc.eval_mul (algebraMap ℝ ℂ) s (by rwa [← Polynomial.eval_map])
    (by rwa [← Polynomial.eval_map])

/-- Complex evaluation of a fraction `p / q` whenever `q(s) ≠ 0`. -/
theorem evalComplex_div_of_eval_ne_zero (p : ℝ[X]) {q : ℝ[X]} {s : ℂ}
    (hq : (q.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q).evalComplex s =
      (p.map (algebraMap ℝ ℂ)).eval s / (q.map (algebraMap ℝ ℂ)).eval s := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  set r : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
  have hmul : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  obtain ⟨k, hk⟩ := RatFunc.denom_div_dvd p q
  have hrden : (r.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0 := fun h0 ↦ hq (by
    have hev := congrArg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval s) hk
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at hev
    rw [hev, h0, zero_mul])
  rw [evalComplex, div_eq_div_iff hrden hq]
  simpa only [Polynomial.map_mul, Polynomial.eval_mul] using
    congrArg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval s) hmul

/-- Complex evaluation of `r⁻¹` whenever the numerator of `r` does not vanish at `s`. -/
theorem evalComplex_inv {r : RatFunc ℝ} {s : ℂ}
    (hnum : (r.num.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    r⁻¹.evalComplex s = (r.evalComplex s)⁻¹ := by
  have hinv_eq :
      r⁻¹ = algebraMap ℝ[X] (RatFunc ℝ) r.denom / algebraMap ℝ[X] (RatFunc ℝ) r.num := by
    conv_lhs => rw [← r.num_div_denom, inv_div]
  rw [hinv_eq, evalComplex_div_of_eval_ne_zero r.denom hnum, evalComplex, inv_div]

/-- The `ℝ`-subalgebra of rational functions whose denominator does not vanish at `s : ℂ`. -/
noncomputable def evalComplexSubalgebra (s : ℂ) : Subalgebra ℝ (RatFunc ℝ) where
  carrier := {r : RatFunc ℝ | (r.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy hd := by
    obtain ⟨k, hk⟩ := RatFunc.denom_mul_dvd x y
    have hev := congrArg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval s) hk
    simp only [Polynomial.map_mul, Polynomial.eval_mul, hd, zero_mul, mul_eq_zero] at hev
    exact hev.elim hx hy
  zero_mem' := by simp
  add_mem' {x y} hx hy hd := by
    obtain ⟨k, hk⟩ := RatFunc.denom_add_dvd x y
    have hev := congrArg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval s) hk
    simp only [Polynomial.map_mul, Polynomial.eval_mul, hd, zero_mul, mul_eq_zero] at hev
    exact hev.elim hx hy
  algebraMap_mem' c := by simp

/-- The subring `{r : RatFunc ℝ | (r.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0}` on which
complex evaluation at `s` is a ring homomorphism. -/
noncomputable def evalComplexSubring (s : ℂ) : Subring (RatFunc ℝ) :=
  (evalComplexSubalgebra s).toSubring

@[simp]
theorem mem_evalComplexSubring_iff (s : ℂ) (r : RatFunc ℝ) :
    r ∈ evalComplexSubring s ↔ (r.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0 := by
  rfl

/-- Complex evaluation at `s : ℂ` as a bundled `ℝ`-algebra homomorphism on
`RatFunc.evalComplexSubalgebra s`. -/
noncomputable def evalComplexAlgHom (s : ℂ) : evalComplexSubalgebra s →ₐ[ℝ] ℂ where
  toFun r := r.1.evalComplex s
  map_one' := evalComplex_one s
  map_mul' x y := evalComplex_mul x.2 y.2
  map_zero' := evalComplex_zero s
  map_add' x y := evalComplex_add x.2 y.2
  commutes' c := evalComplex_C c s

/-- Complex evaluation at `s : ℂ` as a bundled ring homomorphism on
`{r : RatFunc ℝ | (r.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0}`. -/
noncomputable def evalComplexRingHom (s : ℂ) : evalComplexSubring s →+* ℂ :=
  (evalComplexAlgHom s).toRingHom

@[simp]
theorem evalComplexRingHom_apply (s : ℂ) (r : evalComplexSubring s) :
    evalComplexRingHom s r = (r : RatFunc ℝ).evalComplex s := by
  rfl

private theorem eval_map_ofReal_star (p : ℝ[X]) (s : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (star s) = star ((p.map (algebraMap ℝ ℂ)).eval s) := by
  have hmap : (p.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = p.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hev := (Polynomial.hom_eval₂ (p.map (algebraMap ℝ ℂ)) (RingHom.id ℂ)
    (starRingEnd ℂ) s).symm
  simp only [RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_id, hmap] at hev
  exact hev

/-- Conjugate symmetry of complex evaluation for real rational functions:
`r.evalComplex (star s) = star (r.evalComplex s)`. -/
theorem evalComplex_star (r : RatFunc ℝ) (s : ℂ) :
    r.evalComplex (star s) = star (r.evalComplex s) := by
  simp only [evalComplex, eval_map_ofReal_star]
  exact (map_div₀ (starRingEnd ℂ) _ _).symm

end ComplexEvaluation

section InftyEvaluation

/-- Infinite-frequency evaluation `r(∞)` of a real rational function `r : RatFunc ℝ`:
the ratio of leading coefficients when numerator and denominator have equal natural degree,
and `0` otherwise. -/
noncomputable def evalInfty (r : RatFunc ℝ) : ℝ :=
  if r.num.natDegree = r.denom.natDegree then r.num.leadingCoeff / r.denom.leadingCoeff else 0

/-- Definitional unfolding of `RatFunc.evalInfty`. -/
theorem evalInfty_def (r : RatFunc ℝ) :
    r.evalInfty =
      if r.num.natDegree = r.denom.natDegree then r.num.leadingCoeff / r.denom.leadingCoeff
      else 0 := by
  rfl

@[simp, grind =] lemma evalInfty_zero : (0 : RatFunc ℝ).evalInfty = 0 := by simp [evalInfty]

@[simp, grind =] lemma evalInfty_one : (1 : RatFunc ℝ).evalInfty = 1 := by simp [evalInfty]

@[simp, grind =] lemma evalInfty_C (c : ℝ) : (RatFunc.C c).evalInfty = c := by simp [evalInfty]

@[simp, grind =] lemma evalInfty_neg (r : RatFunc ℝ) : (-r).evalInfty = -r.evalInfty := by
  rw [evalInfty, RatFunc.num_neg_eq, RatFunc.denom_neg_eq, Polynomial.natDegree_neg,
    Polynomial.leadingCoeff_neg, neg_div, evalInfty]
  split_ifs <;> simp

/-- Formula for `evalInfty (p / q)` whenever `q ≠ 0` and `p.natDegree ≤ q.natDegree`. -/
theorem evalInfty_div_of_natDegree_le {p q : ℝ[X]} (hq : q ≠ 0)
    (hdeg : p.natDegree ≤ q.natDegree) :
    (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q).evalInfty =
      p.coeff q.natDegree / q.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  set r : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
  have hr : r ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
  have hmul : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hdeg_eq : r.num.natDegree + q.natDegree = p.natDegree + r.denom.natDegree := by
    rw [← Polynomial.natDegree_mul (RatFunc.num_ne_zero hr) hq,
      ← Polynomial.natDegree_mul hp (RatFunc.denom_ne_zero r), hmul]
  have hlead_div :
      r.num.leadingCoeff / r.denom.leadingCoeff = p.leadingCoeff / q.leadingCoeff :=
    (div_eq_div_iff (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero r))
      (Polynomial.leadingCoeff_ne_zero.mpr hq)).mpr (by
        rw [← Polynomial.leadingCoeff_mul, ← Polynomial.leadingCoeff_mul, hmul])
  rw [evalInfty]
  by_cases hdeq : p.natDegree = q.natDegree
  · have hrdeq : r.num.natDegree = r.denom.natDegree := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hrdeq).elim, hlead_div, ← hdeq,
      Polynomial.coeff_natDegree]
  · have hrdeq : r.num.natDegree ≠ r.denom.natDegree := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hrdeq h).elim,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hdeg hdeq), zero_div]

/-- Coefficient-ratio formula for `evalInfty` on a proper rational function. -/
theorem IsProper.evalInfty_eq_coeff_div {r : RatFunc ℝ} (hr : PaperLib.RatFunc.IsProper r) :
    r.evalInfty = r.num.coeff r.denom.natDegree / r.denom.leadingCoeff := by
  conv_lhs => rw [← r.num_div_denom]
  exact evalInfty_div_of_natDegree_le (RatFunc.denom_ne_zero r)
    ((PaperLib.RatFunc.isProper_iff_natDegree_le r).mp hr)

/-- `evalInfty` is additive on proper rational functions. -/
theorem IsProper.evalInfty_add {r₁ r₂ : RatFunc ℝ} (h₁ : PaperLib.RatFunc.IsProper r₁)
    (h₂ : PaperLib.RatFunc.IsProper r₂) :
    (r₁ + r₂).evalInfty = r₁.evalInfty + r₂.evalInfty := by
  have h₁' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₁).mp h₁
  have h₂' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₂).mp h₂
  rw [RatFunc.add_eq_div, evalInfty_div_of_natDegree_le
      (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂))
      (RatFunc.natDegree_add_cross_le h₁ h₂),
    Polynomial.natDegree_mul (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂),
    Polynomial.leadingCoeff_mul, Polynomial.coeff_add,
    Polynomial.coeff_mul_add_eq_of_natDegree_le h₁' le_rfl,
    Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl h₂', Polynomial.coeff_natDegree,
    Polynomial.coeff_natDegree, IsProper.evalInfty_eq_coeff_div h₁,
    IsProper.evalInfty_eq_coeff_div h₂]
  have hd₁ := Polynomial.leadingCoeff_ne_zero.mpr r₁.denom_ne_zero
  have hd₂ := Polynomial.leadingCoeff_ne_zero.mpr r₂.denom_ne_zero
  field_simp

/-- `evalInfty` preserves differences of proper rational functions. -/
theorem IsProper.evalInfty_sub {r₁ r₂ : RatFunc ℝ} (h₁ : PaperLib.RatFunc.IsProper r₁)
    (h₂ : PaperLib.RatFunc.IsProper r₂) :
    (r₁ - r₂).evalInfty = r₁.evalInfty - r₂.evalInfty := by
  rw [sub_eq_add_neg, IsProper.evalInfty_add h₁ h₂.neg, evalInfty_neg, sub_eq_add_neg]

/-- `evalInfty` is multiplicative on proper rational functions. -/
theorem IsProper.evalInfty_mul {r₁ r₂ : RatFunc ℝ} (h₁ : PaperLib.RatFunc.IsProper r₁)
    (h₂ : PaperLib.RatFunc.IsProper r₂) :
    (r₁ * r₂).evalInfty = r₁.evalInfty * r₂.evalInfty := by
  have h₁' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₁).mp h₁
  have h₂' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₂).mp h₂
  rw [RatFunc.mul_eq_div, evalInfty_div_of_natDegree_le
      (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂))
      (RatFunc.natDegree_mul_num_le h₁ h₂),
    Polynomial.natDegree_mul (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂),
    Polynomial.leadingCoeff_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le h₁' h₂',
    IsProper.evalInfty_eq_coeff_div h₁, IsProper.evalInfty_eq_coeff_div h₂, div_mul_div_comm]

/-- `evalInfty` commutes with real scalar multiplication on proper rational functions. -/
theorem IsProper.evalInfty_smul (c : ℝ) {r : RatFunc ℝ} (hr : PaperLib.RatFunc.IsProper r) :
    (c • r).evalInfty = c * r.evalInfty := by
  rw [RatFunc.smul_eq_C_mul, IsProper.evalInfty_mul (PaperLib.RatFunc.isProper_C c) hr,
    evalInfty_C]

/-- `evalInfty` commutes with finite sums of proper rational functions. -/
theorem IsProper.evalInfty_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℝ)
    (hf : ∀ i ∈ s, PaperLib.RatFunc.IsProper (f i)) :
    (∑ i ∈ s, f i).evalInfty = ∑ i ∈ s, (f i).evalInfty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      IsProper.evalInfty_add (hf a (Finset.mem_insert_self a t))
        (PaperLib.RatFunc.IsProper.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `evalInfty` commutes with finite products of proper rational functions. -/
theorem IsProper.evalInfty_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℝ)
    (hf : ∀ i ∈ s, PaperLib.RatFunc.IsProper (f i)) :
    (∏ i ∈ s, f i).evalInfty = ∏ i ∈ s, (f i).evalInfty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      IsProper.evalInfty_mul (hf a (Finset.mem_insert_self a t))
        (RatFunc.isProper_prod t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- High-frequency algebraic factorization for proper rational functions at `s ≠ 0`. -/
theorem IsProper.evalComplex_eq_of_ne_zero {r : RatFunc ℝ} (hr : PaperLib.RatFunc.IsProper r)
    {s : ℂ} (hs : s ≠ 0) :
    r.evalComplex s = s⁻¹ ^ (r.denom.natDegree - r.num.natDegree) *
      ((r.num.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹) /
        (r.denom.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹)) := by
  have hr' := (PaperLib.RatFunc.isProper_iff_natDegree_le r).mp hr
  let _ : Invertible s := invertibleOfNonzero hs
  rw [evalComplex, Polynomial.eval_map, Polynomial.eval_map,
    ← Polynomial.eval₂_reverse_mul_pow (algebraMap ℝ ℂ) s r.num,
    ← Polynomial.eval₂_reverse_mul_pow (algebraMap ℝ ℂ) s r.denom,
    show s ^ r.denom.natDegree =
      s ^ r.num.natDegree * s ^ (r.denom.natDegree - r.num.natDegree)
      from by rw [← pow_add, Nat.add_sub_of_le hr'],
    invOf_eq_inv, inv_pow]
  have h1 := pow_ne_zero r.num.natDegree hs
  have h2 := pow_ne_zero (r.denom.natDegree - r.num.natDegree) hs
  field_simp

private theorem tendsto_reverse_eval_cocompact (p : ℝ[X]) :
    Tendsto (fun s : ℂ ↦ p.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹)
      (cocompact ℂ) (nhds (p.leadingCoeff : ℂ)) := by
  have hinv : Tendsto (fun s : ℂ ↦ s⁻¹) (cocompact ℂ) (nhds 0) := by
    simpa [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  rw [show (p.leadingCoeff : ℂ) = (p.reverse.map (algebraMap ℝ ℂ)).eval 0 from by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse]; rfl]
  simp_rw [← Polynomial.eval_map]
  exact (p.reverse.map (algebraMap ℝ ℂ)).continuous.continuousAt.tendsto.comp hinv

/-- High-frequency convergence: for any proper real rational function `r`, `r.evalComplex s`
converges to `(r.evalInfty : ℂ)` along `Filter.cocompact ℂ`. -/
theorem IsProper.tendsto_evalComplex_cocompact {r : RatFunc ℝ}
    (hr : PaperLib.RatFunc.IsProper r) :
    Tendsto (fun s : ℂ ↦ r.evalComplex s) (cocompact ℂ) (nhds (r.evalInfty : ℂ)) := by
  have hr' := (PaperLib.RatFunc.isProper_iff_natDegree_le r).mp hr
  have hinv : Tendsto (fun s : ℂ ↦ s⁻¹) (cocompact ℂ) (nhds 0) := by
    simpa [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded (α := ℂ))
  have hratio : Tendsto (fun s : ℂ ↦ (r.num.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹) /
      (r.denom.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹)) (cocompact ℂ)
      (nhds ((r.num.leadingCoeff : ℂ) / (r.denom.leadingCoeff : ℂ))) :=
    (tendsto_reverse_eval_cocompact r.num).div (tendsto_reverse_eval_cocompact r.denom)
      (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr r.denom_ne_zero))
  have hpow : Tendsto (fun s : ℂ ↦ s⁻¹ ^ (r.denom.natDegree - r.num.natDegree))
      (cocompact ℂ) (nhds (if r.num.natDegree = r.denom.natDegree then (1 : ℂ) else 0)) := by
    by_cases hdeq : r.num.natDegree = r.denom.natDegree
    · simp [hdeq]
    · have hpos : 0 < r.denom.natDegree - r.num.natDegree := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hdeq h).elim), ← zero_pow hpos.ne']
      exact hinv.pow _
  have hprod : Tendsto (fun s : ℂ ↦ s⁻¹ ^ (r.denom.natDegree - r.num.natDegree) *
      ((r.num.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹) /
        (r.denom.reverse.eval₂ (algebraMap ℝ ℂ) s⁻¹))) (cocompact ℂ)
      (nhds (r.evalInfty : ℂ)) := by
    rw [show (r.evalInfty : ℂ) =
      (if r.num.natDegree = r.denom.natDegree then (1 : ℂ) else 0) *
        ((r.num.leadingCoeff : ℂ) / (r.denom.leadingCoeff : ℂ)) from by
          rw [evalInfty]; split_ifs <;> simp]
    exact hpow.mul hratio
  refine hprod.congr' ?_
  filter_upwards [isCompact_singleton.compl_mem_cocompact] with s (hs : s ≠ 0)
  exact (IsProper.evalComplex_eq_of_ne_zero hr hs).symm

/-- High-frequency convergence along `Bornology.cobounded ℂ` (`‖s‖ → ∞`). -/
theorem IsProper.tendsto_evalComplex_cobounded {r : RatFunc ℝ}
    (hr : PaperLib.RatFunc.IsProper r) :
    Tendsto (fun s : ℂ ↦ r.evalComplex s) (Bornology.cobounded ℂ) (nhds (r.evalInfty : ℂ)) := by
  simpa [Metric.cobounded_eq_cocompact] using IsProper.tendsto_evalComplex_cocompact hr

end InftyEvaluation

section RHInftyEvaluationBridge

/-- For `r ∈ RatFunc.IsProperRHInfty`, its reduced denominator never vanishes on
`{s : ℂ | 0 ≤ s.re}`. -/
theorem IsProperRHInfty.evalDenom_ne_zero {r : RatFunc ℝ} (hr : r.IsProperRHInfty) {s : ℂ}
    (hs : 0 ≤ s.re) : (r.denom.map (algebraMap ℝ ℂ)).eval s ≠ 0 :=
  (Polynomial.isComplexHurwitzStable_iff_forall.mp hr.isComplexHurwitzStable_denom) s hs

/-- Every `r ∈ RatFunc.IsProperRHInfty` lies in `RatFunc.evalComplexSubring s` for `0 ≤ s.re`. -/
theorem IsProperRHInfty.mem_evalComplexSubring {r : RatFunc ℝ} (hr : r.IsProperRHInfty) {s : ℂ}
    (hs : 0 ≤ s.re) : r ∈ evalComplexSubring s :=
  hr.evalDenom_ne_zero hs

/-- Unit criterion in `IsProperRHInfty` expressed in terms of complex evaluation on the closed
right half-plane `{s : ℂ | 0 ≤ s.re}` and infinite-frequency feedthrough `r.evalInfty`. -/
theorem IsProperRHInfty.exists_mul_eq_one_iff_eval {r : RatFunc ℝ} (hr : r.IsProperRHInfty) :
    (∃ s : RatFunc ℝ, s.IsProperRHInfty ∧ r * s = 1) ↔
      (∀ s : ℂ, 0 ≤ s.re → r.evalComplex s ≠ 0) ∧ r.evalInfty ≠ 0 := by
  rw [hr.exists_mul_eq_one_iff]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hC_iff : (r.num.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ↔
        ∀ s : ℂ, 0 ≤ s.re → r.evalComplex s ≠ 0 := by
      rw [Polynomial.isComplexHurwitzStable_iff_forall]
      refine forall₂_congr fun s hs ↦ ?_
      rw [evalComplex, div_ne_zero_iff]
      exact (and_iff_left (hr.evalDenom_ne_zero hs)).symm
    have hInf_iff : r.num.natDegree = r.denom.natDegree ↔ r.evalInfty ≠ 0 := by
      rw [evalInfty]
      have hdiv0 : r.num.leadingCoeff / r.denom.leadingCoeff ≠ 0 := div_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hr0))
        (Polynomial.leadingCoeff_ne_zero.mpr r.denom_ne_zero)
      split_ifs with hdeq
      · exact ⟨fun _ ↦ hdiv0, fun _ ↦ hdeq⟩
      · exact ⟨fun h ↦ (hdeq h).elim, fun h ↦ (h rfl).elim⟩
    exact and_congr hC_iff hInf_iff

/-- If `r.IsProperRHInfty`, `r.evalComplex s ≠ 0` for all `0 ≤ s.re`, and `r.evalInfty ≠ 0`, then
`r ≠ 0` and `r⁻¹.IsProperRHInfty`. -/
theorem IsProperRHInfty.inv_of_eval_ne_zero {r : RatFunc ℝ} (hr : r.IsProperRHInfty)
    (hC : ∀ s : ℂ, 0 ≤ s.re → r.evalComplex s ≠ 0) (hInf : r.evalInfty ≠ 0) :
    r ≠ 0 ∧ r⁻¹.IsProperRHInfty := by
  obtain ⟨s, hs, hrs⟩ := hr.exists_mul_eq_one_iff_eval.mpr ⟨hC, hInf⟩
  exact ⟨left_ne_zero_of_mul_eq_one hrs, (eq_inv_of_mul_eq_one_right hrs) ▸ hs⟩

end RHInftyEvaluationBridge

end RatFunc

/-! ### 2. Complex and Infinite-Frequency Evaluation for Transfer Matrices -/

namespace Matrix

section MatrixEvaluation

variable {m n p : Type*}

/-- Complex frequency evaluation `G(s) : Matrix m p ℂ` of a real rational transfer matrix
`G : Matrix m p (RatFunc ℝ)`. -/
noncomputable def evalComplex (G : Matrix m p (RatFunc ℝ)) (s : ℂ) : Matrix m p ℂ :=
  G.map (fun r ↦ r.evalComplex s)

/-- Definitional unfolding of `Matrix.evalComplex`. -/
theorem evalComplex_def (G : Matrix m p (RatFunc ℝ)) (s : ℂ) :
    G.evalComplex s = G.map (fun r ↦ r.evalComplex s) := by
  rfl

@[simp, grind =] lemma evalComplex_apply (G : Matrix m p (RatFunc ℝ)) (s : ℂ) (i : m) (j : p) :
    G.evalComplex s i j = (G i j).evalComplex s := by
  rfl

/-- Infinite-frequency feedthrough evaluation `G(∞) : Matrix m p ℝ` of a real rational transfer
matrix `G : Matrix m p (RatFunc ℝ)`. -/
noncomputable def evalInfty (G : Matrix m p (RatFunc ℝ)) : Matrix m p ℝ :=
  G.map RatFunc.evalInfty

/-- Definitional unfolding of `Matrix.evalInfty`. -/
theorem evalInfty_def (G : Matrix m p (RatFunc ℝ)) :
    G.evalInfty = G.map RatFunc.evalInfty := by
  rfl

@[simp, grind =] lemma evalInfty_apply (G : Matrix m p (RatFunc ℝ)) (i : m) (j : p) :
    G.evalInfty i j = (G i j).evalInfty := by
  rfl

@[simp] theorem evalComplex_zero (s : ℂ) : (0 : Matrix m p (RatFunc ℝ)).evalComplex s = 0 := by
  ext i j; simp

@[simp] theorem evalComplex_one [DecidableEq n] (s : ℂ) :
    (1 : Matrix n n (RatFunc ℝ)).evalComplex s = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp] theorem evalComplex_neg (G : Matrix m p (RatFunc ℝ)) (s : ℂ) :
    (-G).evalComplex s = -(G.evalComplex s) := by
  ext i j; simp

/-- Complex matrix evaluation commutes with real scalar multiplication. -/
theorem evalComplex_smul (c : ℝ) (G : Matrix m p (RatFunc ℝ)) (s : ℂ) :
    (c • G).evalComplex s = (c : ℂ) • G.evalComplex s := by
  ext i j; simp [RatFunc.evalComplex_smul]

/-- Complex matrix evaluation commutes with block matrix formation. -/
theorem evalComplex_fromBlocks {m₁ m₂ p₁ p₂ : Type*}
    (A : Matrix m₁ p₁ (RatFunc ℝ)) (B : Matrix m₁ p₂ (RatFunc ℝ))
    (C : Matrix m₂ p₁ (RatFunc ℝ)) (D : Matrix m₂ p₂ (RatFunc ℝ)) (s : ℂ) :
    (Matrix.fromBlocks A B C D).evalComplex s =
      Matrix.fromBlocks (A.evalComplex s) (B.evalComplex s)
        (C.evalComplex s) (D.evalComplex s) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Complex matrix evaluation is additive when all entry denominators are nonzero at `s`. -/
theorem evalComplex_add_of_eval_ne_zero {G H : Matrix m p (RatFunc ℝ)} {s : ℂ}
    (hG : ∀ i j, ((G i j).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0)
    (hH : ∀ i j, ((H i j).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (G + H).evalComplex s = G.evalComplex s + H.evalComplex s := by
  ext i j; simp [RatFunc.evalComplex_add (hG i j) (hH i j)]

/-- Complex matrix evaluation preserves differences when all entry denominators are nonzero at
`s`. -/
theorem evalComplex_sub_of_eval_ne_zero {G H : Matrix m p (RatFunc ℝ)} {s : ℂ}
    (hG : ∀ i j, ((G i j).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0)
    (hH : ∀ i j, ((H i j).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (G - H).evalComplex s = G.evalComplex s - H.evalComplex s := by
  ext i j; simp [RatFunc.evalComplex_sub (hG i j) (hH i j)]

/-- Complex matrix evaluation preserves matrix multiplication when all entry denominators are
nonzero at `s`. -/
theorem evalComplex_mul_of_eval_ne_zero [Fintype n]
    {G : Matrix m n (RatFunc ℝ)} {H : Matrix n p (RatFunc ℝ)} {s : ℂ}
    (hG : ∀ i k, ((G i k).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0)
    (hH : ∀ k j, ((H k j).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (G * H).evalComplex s = G.evalComplex s * H.evalComplex s := by
  ext i j; simp only [evalComplex_apply, Matrix.mul_apply]
  have hmem : ∀ k : n, G i k * H k j ∈ RatFunc.evalComplexSubring s := fun k ↦
    (RatFunc.evalComplexSubring s).mul_mem (hG i k) (hH k j)
  have hsum : (∑ k : n, G i k * H k j).evalComplex s =
      (RatFunc.evalComplexRingHom s) (∑ k : n, ⟨G i k * H k j, hmem k⟩) := by
    rw [RatFunc.evalComplexRingHom_apply]; push_cast; rfl
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ RatFunc.evalComplex_mul (hG i k) (hH k j)

/-- Complex matrix evaluation commutes with determinants when all entry denominators are nonzero
at `s`. -/
theorem evalComplex_det_of_eval_ne_zero [Fintype n] [DecidableEq n]
    {G : Matrix n n (RatFunc ℝ)} {s : ℂ}
    (hG : ∀ i j, ((G i j).denom.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    (G.det).evalComplex s = (G.evalComplex s).det := by
  set A : Matrix n n (RatFunc.evalComplexSubring s) := Matrix.of fun i j ↦ ⟨G i j, hG i j⟩
  have hsub : G.det = (RatFunc.evalComplexSubring s).subtype A.det := by
    rw [RingHom.map_det]; congr 1
  rw [hsub]
  change (RatFunc.evalComplexRingHom s) A.det = (G.evalComplex s).det
  rw [RingHom.map_det]; congr 1

/-- Additivity of `Matrix.evalComplex` on `Matrix.IsRHInfty` for `0 ≤ s.re`. -/
theorem IsRHInfty.evalComplex_add {G H : Matrix m p (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) {s : ℂ} (hs : 0 ≤ s.re) :
    (G + H).evalComplex s = G.evalComplex s + H.evalComplex s :=
  evalComplex_add_of_eval_ne_zero (fun i j ↦ (hG.apply i j).evalDenom_ne_zero hs)
    (fun i j ↦ (hH.apply i j).evalDenom_ne_zero hs)

/-- Subtractivity of `Matrix.evalComplex` on `Matrix.IsRHInfty` for `0 ≤ s.re`. -/
theorem IsRHInfty.evalComplex_sub {G H : Matrix m p (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) {s : ℂ} (hs : 0 ≤ s.re) :
    (G - H).evalComplex s = G.evalComplex s - H.evalComplex s :=
  evalComplex_sub_of_eval_ne_zero (fun i j ↦ (hG.apply i j).evalDenom_ne_zero hs)
    (fun i j ↦ (hH.apply i j).evalDenom_ne_zero hs)

/-- Multiplicativity of `Matrix.evalComplex` on `Matrix.IsRHInfty` for `0 ≤ s.re`. -/
theorem IsRHInfty.evalComplex_mul [Fintype n]
    {G : Matrix m n (RatFunc ℝ)} {H : Matrix n p (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) {s : ℂ} (hs : 0 ≤ s.re) :
    (G * H).evalComplex s = G.evalComplex s * H.evalComplex s :=
  evalComplex_mul_of_eval_ne_zero (fun i k ↦ (hG.apply i k).evalDenom_ne_zero hs)
    (fun k j ↦ (hH.apply k j).evalDenom_ne_zero hs)

/-- Determinant preservation of `Matrix.evalComplex` on `Matrix.IsRHInfty` for `0 ≤ s.re`. -/
theorem IsRHInfty.evalComplex_det [Fintype n] [DecidableEq n]
    {G : Matrix n n (RatFunc ℝ)} (hG : G.IsRHInfty) {s : ℂ} (hs : 0 ≤ s.re) :
    (G.det).evalComplex s = (G.evalComplex s).det :=
  evalComplex_det_of_eval_ne_zero fun i j ↦ (hG.apply i j).evalDenom_ne_zero hs

/-- Conjugate symmetry of `Matrix.evalComplex` under complex conjugation. -/
theorem evalComplex_star (G : Matrix m p (RatFunc ℝ)) (s : ℂ) :
    G.evalComplex (star s) = (G.evalComplex s).map star := by
  ext i j; exact RatFunc.evalComplex_star (G i j) s

/-- Conjugate symmetry of `Matrix.evalComplex` along the imaginary axis:
`G.evalComplex (-i ω) = star (G.evalComplex (i ω))` entrywise. -/
theorem evalComplex_neg_I_mul (G : Matrix m p (RatFunc ℝ)) (ω : ℝ) :
    G.evalComplex (-Complex.I * (ω : ℂ)) = (G.evalComplex (Complex.I * (ω : ℂ))).map star := by
  have hstar : star (Complex.I * (ω : ℂ)) = -Complex.I * (ω : ℂ) := by simp [mul_comm]
  rw [← hstar, evalComplex_star]

@[simp] theorem evalInfty_zero : (0 : Matrix m p (RatFunc ℝ)).evalInfty = 0 := by ext i j; simp

@[simp] theorem evalInfty_one [DecidableEq n] :
    (1 : Matrix n n (RatFunc ℝ)).evalInfty = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp] theorem evalInfty_neg (G : Matrix m p (RatFunc ℝ)) :
    (-G).evalInfty = -(G.evalInfty) := by
  ext i j; simp

/-- Infinite-frequency evaluation commutes with block matrix formation. -/
theorem evalInfty_fromBlocks {m₁ m₂ p₁ p₂ : Type*}
    (A : Matrix m₁ p₁ (RatFunc ℝ)) (B : Matrix m₁ p₂ (RatFunc ℝ))
    (C : Matrix m₂ p₁ (RatFunc ℝ)) (D : Matrix m₂ p₂ (RatFunc ℝ)) :
    (Matrix.fromBlocks A B C D).evalInfty =
      Matrix.fromBlocks A.evalInfty B.evalInfty C.evalInfty D.evalInfty := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Additivity of `Matrix.evalInfty` on proper transfer matrices. -/
theorem IsProperRatFunc.evalInfty_add {G H : Matrix m p (RatFunc ℝ)}
    (hG : PaperLib.Matrix.IsProperRatFunc G) (hH : PaperLib.Matrix.IsProperRatFunc H) :
    (G + H).evalInfty = G.evalInfty + H.evalInfty := by
  ext i j
  simp [RatFunc.IsProper.evalInfty_add ((PaperLib.Matrix.isProperRatFunc_iff _).mp hG i j)
    ((PaperLib.Matrix.isProperRatFunc_iff _).mp hH i j)]

/-- Subtractivity of `Matrix.evalInfty` on proper transfer matrices. -/
theorem IsProperRatFunc.evalInfty_sub {G H : Matrix m p (RatFunc ℝ)}
    (hG : PaperLib.Matrix.IsProperRatFunc G) (hH : PaperLib.Matrix.IsProperRatFunc H) :
    (G - H).evalInfty = G.evalInfty - H.evalInfty := by
  ext i j
  simp [RatFunc.IsProper.evalInfty_sub ((PaperLib.Matrix.isProperRatFunc_iff _).mp hG i j)
    ((PaperLib.Matrix.isProperRatFunc_iff _).mp hH i j)]

/-- Real scalar homogeneity of `Matrix.evalInfty` on proper transfer matrices. -/
theorem IsProperRatFunc.evalInfty_smul (c : ℝ) {G : Matrix m p (RatFunc ℝ)}
    (hG : PaperLib.Matrix.IsProperRatFunc G) :
    (c • G).evalInfty = c • G.evalInfty := by
  ext i j
  simp [RatFunc.IsProper.evalInfty_smul c ((PaperLib.Matrix.isProperRatFunc_iff _).mp hG i j)]

/-- Multiplicativity of `Matrix.evalInfty` on conformable proper transfer matrices. -/
theorem IsProperRatFunc.evalInfty_mul [Fintype n]
    {G : Matrix m n (RatFunc ℝ)} {H : Matrix n p (RatFunc ℝ)}
    (hG : PaperLib.Matrix.IsProperRatFunc G) (hH : PaperLib.Matrix.IsProperRatFunc H) :
    (G * H).evalInfty = G.evalInfty * H.evalInfty := by
  ext i j
  simp only [evalInfty_apply, Matrix.mul_apply]
  rw [RatFunc.IsProper.evalInfty_sum Finset.univ _ fun k _ ↦
    ((PaperLib.Matrix.isProperRatFunc_iff _).mp hG i k).mul
      ((PaperLib.Matrix.isProperRatFunc_iff _).mp hH k j)]
  exact Finset.sum_congr rfl fun k _ ↦
    RatFunc.IsProper.evalInfty_mul ((PaperLib.Matrix.isProperRatFunc_iff _).mp hG i k)
      ((PaperLib.Matrix.isProperRatFunc_iff _).mp hH k j)

/-- Determinant preservation of `Matrix.evalInfty` on square proper transfer matrices. -/
theorem IsProperRatFunc.evalInfty_det [Fintype n] [DecidableEq n]
    {G : Matrix n n (RatFunc ℝ)} (hG : PaperLib.Matrix.IsProperRatFunc G) :
    (G.det).evalInfty = (G.evalInfty).det := by
  have hterm : ∀ σ : Equiv.Perm n,
      PaperLib.RatFunc.IsProper (Equiv.Perm.sign σ • ∏ i : n, G (σ i) i) := fun σ ↦ by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
    exact RatFunc.isProper_smul _ (RatFunc.isProper_prod Finset.univ _ fun i _ ↦
      (PaperLib.Matrix.isProperRatFunc_iff _).mp hG (σ i) i)
  rw [Matrix.det_apply, Matrix.det_apply,
    RatFunc.IsProper.evalInfty_sum Finset.univ _ fun σ _ ↦ hterm σ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : PaperLib.RatFunc.IsProper (∏ i : n, G (σ i) i) :=
    RatFunc.isProper_prod Finset.univ _ fun i _ ↦
      (PaperLib.Matrix.isProperRatFunc_iff _).mp hG (σ i) i
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
    RatFunc.IsProper.evalInfty_smul _ hprod,
    RatFunc.IsProper.evalInfty_prod Finset.univ _ fun i _ ↦
      (PaperLib.Matrix.isProperRatFunc_iff _).mp hG (σ i) i]
  rfl

/-- Entrywise high-frequency convergence of `Matrix.evalComplex` for a proper transfer matrix. -/
theorem IsProperRatFunc.tendsto_evalComplex_apply_cocompact
    {G : Matrix m p (RatFunc ℝ)} (hG : PaperLib.Matrix.IsProperRatFunc G) (i : m) (j : p) :
    Tendsto (fun s : ℂ ↦ G.evalComplex s i j) (cocompact ℂ)
      (nhds ((G.evalInfty.map (algebraMap ℝ ℂ)) i j)) := by
  simpa [evalComplex_apply, Matrix.map_apply, evalInfty_apply] using
    RatFunc.IsProper.tendsto_evalComplex_cocompact
      ((PaperLib.Matrix.isProperRatFunc_iff _).mp hG i j)

/-- High-frequency matrix convergence: for a proper rational transfer matrix `G`,
`G.evalComplex s` converges entrywise along `Filter.cocompact ℂ` to `G.evalInfty` embedded
in `Matrix m p ℂ`. -/
theorem IsProperRatFunc.tendsto_evalComplex_cocompact
    {G : Matrix m p (RatFunc ℝ)} (hG : PaperLib.Matrix.IsProperRatFunc G) :
    Tendsto (fun s : ℂ ↦ G.evalComplex s) (cocompact ℂ)
      (nhds (G.evalInfty.map (algebraMap ℝ ℂ))) :=
  (tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)).mpr
    fun i j ↦ IsProperRatFunc.tendsto_evalComplex_apply_cocompact hG i j

/-- High-frequency matrix convergence along `Bornology.cobounded ℂ`. -/
theorem IsProperRatFunc.tendsto_evalComplex_cobounded
    {G : Matrix m p (RatFunc ℝ)} (hG : PaperLib.Matrix.IsProperRatFunc G) :
    Tendsto (fun s : ℂ ↦ G.evalComplex s) (Bornology.cobounded ℂ)
      (nhds (G.evalInfty.map (algebraMap ℝ ℂ))) := by
  simpa [Metric.cobounded_eq_cocompact] using IsProperRatFunc.tendsto_evalComplex_cocompact hG

end MatrixEvaluation

end Matrix

/-! ### 3. Non-Vacuity Evaluation Witnesses -/

namespace RatFunc

/-- Concrete scalar evaluation witnesses comparing the biproper unit `(X + 2) / (X + 1)` and
the strictly proper transfer function `1 / (X + 1)` at `s = 0`, `s = i`, and `s = ∞`. -/
theorem exists_evalComplex_evalInfty_witnesses :
    (let u : RatFunc ℝ := (RatFunc.X + RatFunc.C 2) / (RatFunc.X + RatFunc.C 1)
     u.evalComplex 0 = 2 ∧
     u.evalComplex Complex.I = (Complex.I + 2) / (Complex.I + 1) ∧
     u.evalInfty = 1) ∧
    (let s : RatFunc ℝ := 1 / (RatFunc.X + RatFunc.C 1)
     s.evalComplex 0 = 1 ∧
     s.evalComplex Complex.I = (Complex.I + 1)⁻¹ ∧
     s.evalInfty = 0) := by
  have h1_0 : ((Polynomial.X + Polynomial.C (1 : ℝ)).map (algebraMap ℝ ℂ)).eval 0 ≠ 0 := by
    simp
  have h1_I :
      ((Polynomial.X + Polynomial.C (1 : ℝ)).map (algebraMap ℝ ℂ)).eval Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hu_eq : (RatFunc.X + RatFunc.C 2) / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ) =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 2) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) := by
    simp
  have hs_eq : (1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C 1) =
      algebraMap ℝ[X] (RatFunc ℝ) 1 /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) := by
    simp
  have hlead1 : (Polynomial.X + (1 : ℝ[X])).leadingCoeff = 1 := by
    simpa using (Polynomial.monic_X_add_C (1 : ℝ)).leadingCoeff
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hu_eq, evalComplex_div_of_eval_ne_zero _ h1_0]
    simp
  · rw [hu_eq, evalComplex_div_of_eval_ne_zero _ h1_I]
    simp
  · rw [hu_eq, evalInfty_div_of_natDegree_le (Polynomial.X_add_C_ne_zero 1)
      (by rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]),
      Polynomial.natDegree_X_add_C]
    simp [hlead1]
  · rw [hs_eq, evalComplex_div_of_eval_ne_zero _ h1_0]
    simp
  · rw [hs_eq, evalComplex_div_of_eval_ne_zero _ h1_I]
    simp
  · rw [hs_eq, evalInfty_div_of_natDegree_le (Polynomial.X_add_C_ne_zero 1) (by simp),
      Polynomial.natDegree_X_add_C]
    simp [Polynomial.coeff_one]

end RatFunc

namespace Matrix

/-- Concrete `2 × 2` coupled transfer-matrix witness verifying complex evaluation, imaginary-axis
conjugate symmetry, infinite-frequency feedthrough evaluation, and cocompact convergence. -/
theorem exists_evalComplex_evalInfty_fin_two_witness :
    let u : RatFunc ℝ := (RatFunc.X + RatFunc.C 2) / (RatFunc.X + RatFunc.C 1)
    let s : RatFunc ℝ := 1 / (RatFunc.X + RatFunc.C 1)
    let G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) := Matrix.of ![![u, s], ![0, s]]
    G.IsRHInfty ∧
    G.evalComplex 0 = Matrix.of ![![(2 : ℂ), 1], ![0, 1]] ∧
    G.evalInfty = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] ∧
    G.evalComplex (-Complex.I) = (G.evalComplex Complex.I).map star ∧
    Tendsto (fun z : ℂ ↦ G.evalComplex z) (cocompact ℂ)
      (nhds (G.evalInfty.map (algebraMap ℝ ℂ))) := by
  intro u s G
  have h1_stab : ((Polynomial.X + Polynomial.C (1 : ℝ)).map
      (algebraMap ℝ ℂ)).IsComplexHurwitzStable := by
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap,
      Polynomial.isComplexHurwitzStable_X_add_C_iff]
    norm_num
  have hu_eq : u = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 2) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) := by
    simp [u]
  have hs_eq : s = algebraMap ℝ[X] (RatFunc ℝ) 1 /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) := by
    simp [s]
  have hu_rh : u.IsProperRHInfty := by
    rw [hu_eq]
    exact RatFunc.isProperRHInfty_div
      (by rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]) h1_stab
  have hs_rh : s.IsProperRHInfty := by
    rw [hs_eq]
    exact RatFunc.isProperRHInfty_div (by simp) h1_stab
  have hG_rh : G.IsRHInfty := (isRHInfty_iff G).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact hu_rh
    · exact hs_rh
    · exact RatFunc.isProperRHInfty_zero
    · exact hs_rh
  have hu0 : u.evalComplex 0 = 2 := RatFunc.exists_evalComplex_evalInfty_witnesses.1.1
  have hs0 : s.evalComplex 0 = 1 := RatFunc.exists_evalComplex_evalInfty_witnesses.2.1
  have hu_inf : u.evalInfty = 1 := RatFunc.exists_evalComplex_evalInfty_witnesses.1.2.2
  have hs_inf : s.evalInfty = 0 := RatFunc.exists_evalComplex_evalInfty_witnesses.2.2.2
  refine ⟨hG_rh, ?_, ?_, ?_,
    IsProperRatFunc.tendsto_evalComplex_cocompact hG_rh.isProperRatFunc⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G, hu0, hs0]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G, hu_inf, hs_inf]
  · simpa using evalComplex_neg_I_mul G 1

end Matrix
