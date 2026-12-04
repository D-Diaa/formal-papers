module

public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Normalized-to-One Analytic Functions, Taylor Partial Sums, and Stability

Foundational definitions and analytic tools for partial-sum stability on the open unit disc
`Metric.ball (0 : ℂ) 1`: the normalized-to-one analytic class $\mathcal{A}_1$
(`PaperLib.Complex.IsNormalizedOneAnalytic`), Taylor partial sums $s_n(f, z)$
(`PaperLib.Complex.partialTaylorSum`) with their differential shift identities, the stability
predicates `PaperLib.Complex.IsNStableWith`, `PaperLib.Complex.IsStableWith`, and
`PaperLib.Complex.IsStable`, and convexity, univalence, and power-product subordination for
$\log(1 + B z)$ and $(1 + B z)^c$.

## Main definitions

- `PaperLib.Complex.IsNormalizedOneAnalytic`: normalized-to-one holomorphic functions on
  `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Complex.partialTaylorSum`: $n$-th Taylor partial sum of a function at `0`.
- `PaperLib.Complex.IsNStableWith`, `PaperLib.Complex.IsStableWith`, `PaperLib.Complex.IsStable`:
  $n$-stability, relative stability, and self-stability in $\mathcal{A}_1$.

## Main results

- `PaperLib.Complex.deriv_partialTaylorSum_succ`, `PaperLib.Complex.mul_deriv_partialTaylorSum`,
  `PaperLib.Complex.sq_mul_deriv_partialTaylorSum`: differential shift formulas for Taylor partial
  sums.
- `PaperLib.Complex.one_add_mul_re_pos`, `PaperLib.Complex.convex_image_ball_log_one_add_mul`,
  `PaperLib.Complex.differentiableOn_one_add_mul_cpow`,
  `PaperLib.Complex.injOn_one_add_mul_cpow`,
  `PaperLib.Complex.convex_image_ball_one_add_mul_cpow`,
  `PaperLib.Complex.isSubordinate_one_add_mul_cpow_mul`,
  `PaperLib.Complex.isSubordinate_one_sub_cpow_of_le`: half-plane positivity, convexity and
  univalence of $\log(1 + B z)$ and $(1 + B z)^c$, and power-product subordination.

## References

- Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992.
  DOI: 10.1007/978-3-662-02770-7.
- G. Schober, *Univalent Functions — Selected Topics*, Lecture Notes in Mathematics 478,
  Springer, 1975. DOI: 10.1007/bfb0077279.
- St. Ruscheweyh and T. Sheil-Small, *Hadamard products of Schlicht functions and the
  Pólya–Schoenberg conjecture*, Comment. Math. Helv. 48 (1973), 119–135.
  DOI: 10.1007/bf02566116.
- S. S. Miller and P. T. Mocanu, *Differential subordinations and univalent functions*,
  Michigan Math. J. 28 (1981), 157–172. DOI: 10.1307/mmj/1029002507.
- S. S. Miller and P. T. Mocanu, *Differential subordinations and inequalities in the complex
  plane*, J. Differential Equations 67 (1987), 199–211. DOI: 10.1016/0022-0396(87)90146-x.
- H. Silverman, *Partial sums of starlike and convex functions*, J. Math. Anal. Appl. 209 (1997),
  221–227. DOI: 10.1006/jmaa.1997.5361.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Normalized-to-one analytic class $\mathcal{A}_1$ -/

section NormalizedOneAnalytic

/-- The normalized-to-one analytic class $\mathcal{A}_1$ on `Metric.ball (0 : ℂ) 1`: functions
complex differentiable on $B(0, 1)$ with $f(0) = 1$. -/
def IsNormalizedOneAnalytic (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 1

/-- Definitional formula for `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem isNormalizedOneAnalytic_def {f : ℂ → ℂ} :
    IsNormalizedOneAnalytic f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 1 :=
  Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem isNormalizedOneAnalytic_iff {f : ℂ → ℂ} :
    IsNormalizedOneAnalytic f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 1 :=
  Iff.rfl

/-- Every function in `PaperLib.Complex.IsNormalizedOneAnalytic` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedOneAnalytic.differentiableOn {f : ℂ → ℂ} (hf : IsNormalizedOneAnalytic f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.1

/-- Every function in `PaperLib.Complex.IsNormalizedOneAnalytic` takes the value `1` at `0`. -/
theorem IsNormalizedOneAnalytic.map_zero {f : ℂ → ℂ} (hf : IsNormalizedOneAnalytic f) :
    f 0 = 1 :=
  hf.2

/-- Membership in `PaperLib.Complex.IsNormalizedOneAnalytic` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedOneAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsNormalizedOneAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsNormalizedOneAnalytic f₂ :=
  ⟨hf.differentiableOn.congr heq.symm,
    (heq (mem_ball_self one_pos)).symm.trans hf.map_zero⟩

/-- The constant map `z ↦ 1` belongs to `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
@[simp]
theorem isNormalizedOneAnalytic_const_one : IsNormalizedOneAnalytic (fun _ ↦ 1) :=
  ⟨differentiableOn_const 1, rfl⟩

/-- Negative witness: the identity map does not belong to
`PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem not_isNormalizedOneAnalytic_id : ¬ IsNormalizedOneAnalytic id := fun hf ↦
  zero_ne_one hf.map_zero

/-- Positive non-vacuity witness for `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem exists_isNormalizedOneAnalytic : ∃ f : ℂ → ℂ, IsNormalizedOneAnalytic f :=
  ⟨fun _ ↦ 1, isNormalizedOneAnalytic_const_one⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem exists_not_isNormalizedOneAnalytic : ∃ f : ℂ → ℂ, ¬ IsNormalizedOneAnalytic f :=
  ⟨id, not_isNormalizedOneAnalytic_id⟩

/-- The class `PaperLib.Complex.IsNormalizedOneAnalytic` is closed under pointwise
multiplication. -/
theorem IsNormalizedOneAnalytic.mul {f g : ℂ → ℂ} (hf : IsNormalizedOneAnalytic f)
    (hg : IsNormalizedOneAnalytic g) : IsNormalizedOneAnalytic (fun z ↦ f z * g z) :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, by simp [hf.map_zero, hg.map_zero]⟩

end NormalizedOneAnalytic

/-! ### Taylor partial sums and differential shift identities -/

section PartialTaylorSum

/-- The `n`-th Taylor partial sum $s_n(f, z) = \sum_{k=0}^n \frac{f^{(k)}(0)}{k!} z^k$ of
`f : ℂ → ℂ` at the origin. -/
def partialTaylorSum (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k * z ^ k

/-- Definitional formula for `PaperLib.Complex.partialTaylorSum` as a function `ℂ → ℂ`. -/
theorem partialTaylorSum_def (f : ℂ → ℂ) (n : ℕ) :
    partialTaylorSum f n = fun z ↦ ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k * z ^ k := by
  unfold partialTaylorSum
  rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.partialTaylorSum`. -/
theorem partialTaylorSum_apply (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    partialTaylorSum f n z = ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k * z ^ k := by
  unfold partialTaylorSum
  rfl

/-- The zeroth Taylor partial sum of `f` is identically `f 0`. -/
@[simp]
theorem partialTaylorSum_zero (f : ℂ → ℂ) (z : ℂ) : partialTaylorSum f 0 z = f 0 := by
  rw [partialTaylorSum_apply, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    taylorCoeffZero_zero]

/-- Evaluating any Taylor partial sum at `0` recovers `f 0`. -/
@[simp]
theorem partialTaylorSum_apply_zero (f : ℂ → ℂ) (n : ℕ) : partialTaylorSum f n 0 = f 0 := by
  rw [partialTaylorSum_apply, Finset.sum_eq_single 0]
  · simp [taylorCoeffZero_zero]
  · intro k _ hk
    simp [zero_pow hk]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

/-- Recurrence relating `partialTaylorSum f (n + 1) z` and `partialTaylorSum f n z`. -/
theorem partialTaylorSum_succ (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    partialTaylorSum f (n + 1) z =
      partialTaylorSum f n z + taylorCoeffZero f (n + 1) * z ^ (n + 1) := by
  rw [partialTaylorSum_apply, Finset.sum_range_succ, ← partialTaylorSum_apply]

/-- Every Taylor partial sum `partialTaylorSum f n` is entire. -/
theorem differentiable_partialTaylorSum (f : ℂ → ℂ) (n : ℕ) :
    Differentiable ℂ (partialTaylorSum f n) := by
  rw [partialTaylorSum_def]
  exact Differentiable.fun_sum fun k _ ↦
    (differentiable_const _).mul (differentiable_pow k)

/-- Every Taylor partial sum `partialTaylorSum f n` is complex differentiable on any `s : Set ℂ`. -/
theorem differentiableOn_partialTaylorSum (f : ℂ → ℂ) (n : ℕ) (s : Set ℂ) :
    DifferentiableOn ℂ (partialTaylorSum f n) s :=
  (differentiable_partialTaylorSum f n).differentiableOn

/-- Explicit derivative of `partialTaylorSum f n` at any point `z : ℂ`. -/
theorem hasDerivAt_partialTaylorSum (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (partialTaylorSum f n)
      (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) * z ^ k) z := by
  induction n with
  | zero =>
    have hfun : partialTaylorSum f 0 = fun _ ↦ f 0 := funext (partialTaylorSum_zero f)
    rw [hfun, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const z (f 0)
  | succ n ih =>
    have hfun : partialTaylorSum f (n + 1) =
        fun w ↦ partialTaylorSum f n w + taylorCoeffZero f (n + 1) * w ^ (n + 1) :=
      funext (partialTaylorSum_succ f n)
    rw [hfun, Finset.sum_range_succ]
    refine ih.fun_add ((((hasDerivAt_pow (n + 1) z).const_mul
      (taylorCoeffZero f (n + 1)))).congr_deriv ?_)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring

/-- Congruence of `PaperLib.Complex.partialTaylorSum` under equality near `0`. -/
theorem partialTaylorSum_congr {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    partialTaylorSum f₁ n = partialTaylorSum f₂ n := by
  ext z
  simp only [partialTaylorSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq]

/-- Congruence of `PaperLib.Complex.partialTaylorSum` under agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem partialTaylorSum_congr_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (n : ℕ) :
    partialTaylorSum f₁ n = partialTaylorSum f₂ n :=
  partialTaylorSum_congr (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))) n

/-- Formula for `partialTaylorSum f n z` when `f` has a power-series expansion on
`Metric.ball (0 : ℂ) 1`. -/
theorem partialTaylorSum_eq_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z))
    (n : ℕ) (z : ℂ) :
    partialTaylorSum f n z = ∑ k ∈ Finset.range (n + 1), a k * z ^ k := by
  rw [partialTaylorSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum k]

private lemma taylorCoeffZero_deriv_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (deriv f) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)
  have hp : HasFPowerSeriesOnBall f p 0 1 := hasFPowerSeriesOnBall_taylorCoeffZero hf
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : ℂ) * taylorCoeffZero f (l + 1) * w ^ l)
        (deriv f w) := fun w hw ↦ by
    have hw_eb : w ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      exact hw
    have hw_en : ‖w‖ₑ < 1 := mem_eball_zero_iff.mp hw_eb
    have hderiv_val : deriv f w = (p.changeOrigin w 1) (fun _ ↦ 1) := by
      have hd := (hp.hasFDerivAt hw_en).hasDerivAt
      rw [zero_add] at hd
      rw [hd.deriv]
      rfl
    have hser := (p.hasFPowerSeriesOnBall_changeOrigin 1 (hp.r_pos.trans_le hp.r_le)).hasSum
      (mem_eball_zero_iff.mpr (hw_en.trans_le hp.r_le))
    have hser_eval := ContinuousMultilinearMap.hasSum_eval hser (fun _ ↦ (1 : ℂ))
    rw [zero_add, ← hderiv_val] at hser_eval
    exact hser_eval.congr_fun fun l ↦ by
      simp only [p, FormalMultilinearSeries.changeOriginSeries_ofScalars_apply, one_pow, mul_one,
        nsmul_eq_mul, smul_eq_mul]
      rw [add_comm 1 l, Nat.choose_succ_self_right]
      push_cast
      ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

/-- Derivative identity `deriv (partialTaylorSum f (n + 1)) z = partialTaylorSum (deriv f) n z`
for `f` holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_partialTaylorSum_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) (z : ℂ) :
    deriv (partialTaylorSum f (n + 1)) z = partialTaylorSum (deriv f) n z := by
  rw [(hasDerivAt_partialTaylorSum f (n + 1) z).deriv, partialTaylorSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [taylorCoeffZero_deriv_of_differentiableOn hf k]

private lemma taylorCoeffZero_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (fun w ↦ w * deriv f w) k =
      match k with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) := by
  let a : ℕ → ℂ := fun j ↦ match j with | 0 => 0 | m + 1 => taylorCoeffZero (deriv f) m
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ a j * w ^ j) (w * deriv f w) := fun w hw ↦ by
    have hd := (hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hw).mul_left w
    rw [← hasSum_nat_add_iff' 1]
    simpa [a, Finset.sum_range_one] using hd.congr_fun fun m ↦ by rw [pow_succ]; ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum k]
  cases k with
  | zero => rfl
  | succ m => exact taylorCoeffZero_deriv_of_differentiableOn hf m

/-- First differential shift identity:
`z * deriv (partialTaylorSum f n) z = partialTaylorSum (fun w ↦ w * deriv f w) n z`. -/
theorem mul_deriv_partialTaylorSum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) (z : ℂ) :
    z * deriv (partialTaylorSum f n) z =
      partialTaylorSum (fun w ↦ w * deriv f w) n z := by
  rw [(hasDerivAt_partialTaylorSum f n z).deriv, Finset.mul_sum, partialTaylorSum_apply,
    Finset.sum_range_succ']
  simp only [taylorCoeffZero_mul_deriv hf, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ]; ring

private lemma taylorCoeffZero_sq_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (fun w ↦ w ^ 2 * deriv f w) k =
      match k with
      | 0 => 0
      | 1 => 0
      | m + 2 => ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) := by
  let a : ℕ → ℂ := fun j ↦
    match j with
    | 0 => 0
    | 1 => 0
    | m + 2 => taylorCoeffZero (deriv f) m
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ a j * w ^ j) (w ^ 2 * deriv f w) := fun w hw ↦ by
    have hd := (hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hw).mul_left (w ^ 2)
    rw [← hasSum_nat_add_iff' 2]
    simpa [a, Finset.sum_range_succ, Finset.sum_range_zero] using hd.congr_fun fun m ↦ by
      rw [show m + 2 = 2 + m by omega, pow_add]; ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum k]
  rcases k with _ | _ | m
  · rfl
  · rfl
  · exact taylorCoeffZero_deriv_of_differentiableOn hf m

/-- Second differential shift identity with boundary remainder term:
`z ^ 2 * deriv (partialTaylorSum f n) z = partialTaylorSum (fun w ↦ w ^ 2 * deriv f w) n z +`
`(n : ℂ) * taylorCoeffZero f n * z ^ (n + 1)`. -/
theorem sq_mul_deriv_partialTaylorSum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv (partialTaylorSum f n) z =
      partialTaylorSum (fun w ↦ w ^ 2 * deriv f w) n z +
        (n : ℂ) * taylorCoeffZero f n * z ^ (n + 1) := by
  rw [(hasDerivAt_partialTaylorSum f n z).deriv, partialTaylorSum_apply]
  cases n with
  | zero =>
    simp [Finset.range_one, taylorCoeffZero_sq_mul_deriv hf]
  | succ m =>
    rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [taylorCoeffZero_sq_mul_deriv hf, zero_mul, add_zero]
    rw [add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k + 2 = 2 + k by omega, pow_add]; ring
    · push_cast; rw [show m + 1 + 1 = 2 + m by omega, pow_add]; ring

end PartialTaylorSum

/-! ### Stability predicates in $\mathcal{A}_1$ -/

section Stability

/-- A function `f` is `n`-stable with respect to `g` if `f, g ∈ IsNormalizedOneAnalytic`, both
`f` and `g` are nonvanishing on `Metric.ball (0 : ℂ) 1`, and `partialTaylorSum f n z / f z` is
subordinate to `(g z)⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
def IsNStableWith (f g : ℂ → ℂ) (n : ℕ) : Prop :=
  IsNormalizedOneAnalytic f ∧ IsNormalizedOneAnalytic g ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
    IsSubordinate (fun z ↦ partialTaylorSum f n z / f z) (fun z ↦ (g z)⁻¹)

/-- Definitional formula for `PaperLib.Complex.IsNStableWith`. -/
theorem isNStableWith_def {f g : ℂ → ℂ} {n : ℕ} :
    IsNStableWith f g n ↔ IsNormalizedOneAnalytic f ∧ IsNormalizedOneAnalytic g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
      IsSubordinate (fun z ↦ partialTaylorSum f n z / f z) (fun z ↦ (g z)⁻¹) :=
  Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsNStableWith`. -/
theorem isNStableWith_iff {f g : ℂ → ℂ} {n : ℕ} :
    IsNStableWith f g n ↔ IsNormalizedOneAnalytic f ∧ IsNormalizedOneAnalytic g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
      IsSubordinate (fun z ↦ partialTaylorSum f n z / f z) (fun z ↦ (g z)⁻¹) :=
  Iff.rfl

/-- If `IsNStableWith f g n`, then `f` belongs to `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem IsNStableWith.isNormalizedOneAnalytic_left {f g : ℂ → ℂ} {n : ℕ}
    (h : IsNStableWith f g n) : IsNormalizedOneAnalytic f :=
  h.1

/-- If `IsNStableWith f g n`, then `g` belongs to `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem IsNStableWith.isNormalizedOneAnalytic_right {f g : ℂ → ℂ} {n : ℕ}
    (h : IsNStableWith f g n) : IsNormalizedOneAnalytic g :=
  h.2.1

/-- If `IsNStableWith f g n`, then `f` is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNStableWith.ne_zero_left {f g : ℂ → ℂ} {n : ℕ} (h : IsNStableWith f g n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 :=
  h.2.2.1 z hz

/-- If `IsNStableWith f g n`, then `g` is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNStableWith.ne_zero_right {f g : ℂ → ℂ} {n : ℕ} (h : IsNStableWith f g n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : g z ≠ 0 :=
  h.2.2.2.1 z hz

/-- If `IsNStableWith f g n`, then `partialTaylorSum f n z / f z` is subordinate to `(g z)⁻¹`. -/
theorem IsNStableWith.isSubordinate {f g : ℂ → ℂ} {n : ℕ} (h : IsNStableWith f g n) :
    IsSubordinate (fun z ↦ partialTaylorSum f n z / f z) (fun z ↦ (g z)⁻¹) :=
  h.2.2.2.2

/-- If `IsNStableWith f g n`, then `partialTaylorSum f n` is nonvanishing on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNStableWith.partialTaylorSum_ne_zero {f g : ℂ → ℂ} {n : ℕ} (h : IsNStableWith f g n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : partialTaylorSum f n z ≠ 0 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp h.isSubordinate
  have hz_eq := heq hz
  dsimp only [Function.comp_apply] at hz_eq
  intro h0
  rw [h0, zero_div] at hz_eq
  exact inv_ne_zero (h.ne_zero_right (hω.mapsTo hz)) hz_eq.symm

/-- Congruence of `PaperLib.Complex.IsNStableWith` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNStableWith.congr {f₁ f₂ g₁ g₂ : ℂ → ℂ} {n : ℕ} (h : IsNStableWith f₁ g₁ n)
    (hf : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (hg : Set.EqOn g₁ g₂ (Metric.ball 0 1)) :
    IsNStableWith f₂ g₂ n := by
  have hsum := partialTaylorSum_congr_ball hf n
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun z hz ↦ (hf hz) ▸ h.2.2.1 z hz,
    fun z hz ↦ (hg hz) ▸ h.2.2.2.1 z hz, (h.2.2.2.2.congr_left fun z hz ↦ ?_).congr_right
    fun z hz ↦ ?_⟩
  · rw [hsum, hf hz]
  · dsimp only
    rw [hg hz]

/-- Characterization of `0`-stability: `IsNStableWith f g 0` holds iff
`f, g ∈ IsNormalizedOneAnalytic`, both `f` and `g` are nonvanishing on `Metric.ball (0 : ℂ) 1`, and
`IsSubordinate f g`. -/
theorem isNStableWith_zero_iff {f g : ℂ → ℂ} :
    IsNStableWith f g 0 ↔ IsNormalizedOneAnalytic f ∧ IsNormalizedOneAnalytic g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) ∧
      IsSubordinate f g := by
  rw [isNStableWith_iff]
  refine ⟨fun ⟨hf, hg, hf0, hg0, hsub⟩ ↦ ⟨hf, hg, hf0, hg0, ?_⟩,
    fun ⟨hf, hg, hf0, hg0, hsub⟩ ↦ ⟨hf, hg, hf0, hg0, ?_⟩⟩
  · obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
    refine isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩
    have hz_eq := heq hz
    dsimp only [Function.comp_apply] at hz_eq ⊢
    rw [partialTaylorSum_zero, hf.map_zero, one_div] at hz_eq
    exact inv_inj.mp hz_eq
  · obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
    refine isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩
    have hz_eq := heq hz
    dsimp only [Function.comp_apply] at hz_eq ⊢
    rw [partialTaylorSum_zero, hf.map_zero, one_div, hz_eq]

/-- Every nonvanishing `f ∈ PaperLib.Complex.IsNormalizedOneAnalytic` is `0`-stable with respect to
itself. -/
theorem isNStableWith_self_zero {f : ℂ → ℂ} (hf : IsNormalizedOneAnalytic f)
    (hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) : IsNStableWith f f 0 :=
  isNStableWith_zero_iff.mpr ⟨hf, hf, hf0, hf0, IsSubordinate.refl f⟩

/-- A function `f` is stable with respect to `g` if `IsNStableWith f g n` for every `n : ℕ`. -/
def IsStableWith (f g : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, IsNStableWith f g n

/-- Definitional formula for `PaperLib.Complex.IsStableWith`. -/
theorem isStableWith_def {f g : ℂ → ℂ} :
    IsStableWith f g ↔ ∀ n : ℕ, IsNStableWith f g n :=
  Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsStableWith`. -/
theorem isStableWith_iff {f g : ℂ → ℂ} :
    IsStableWith f g ↔ ∀ n : ℕ, IsNStableWith f g n :=
  Iff.rfl

/-- Unfolding `PaperLib.Complex.IsStableWith` at any `n : ℕ`. -/
theorem IsStableWith.isNStableWith {f g : ℂ → ℂ} (h : IsStableWith f g) (n : ℕ) :
    IsNStableWith f g n :=
  h n

/-- If `IsStableWith f g`, then `f` belongs to `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem IsStableWith.isNormalizedOneAnalytic_left {f g : ℂ → ℂ} (h : IsStableWith f g) :
    IsNormalizedOneAnalytic f :=
  (h 0).isNormalizedOneAnalytic_left

/-- If `IsStableWith f g`, then `g` belongs to `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem IsStableWith.isNormalizedOneAnalytic_right {f g : ℂ → ℂ} (h : IsStableWith f g) :
    IsNormalizedOneAnalytic g :=
  (h 0).isNormalizedOneAnalytic_right

/-- If `IsStableWith f g`, then `f` is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableWith.ne_zero_left {f g : ℂ → ℂ} (h : IsStableWith f g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 :=
  (h 0).ne_zero_left hz

/-- If `IsStableWith f g`, then `g` is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableWith.ne_zero_right {f g : ℂ → ℂ} (h : IsStableWith f g) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : g z ≠ 0 :=
  (h 0).ne_zero_right hz

/-- Congruence of `PaperLib.Complex.IsStableWith` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableWith.congr {f₁ f₂ g₁ g₂ : ℂ → ℂ} (h : IsStableWith f₁ g₁)
    (hf : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (hg : Set.EqOn g₁ g₂ (Metric.ball 0 1)) :
    IsStableWith f₂ g₂ := fun n ↦
  (h n).congr hf hg

/-- A function `f : ℂ → ℂ` is stable if it is stable with respect to itself. -/
def IsStable (f : ℂ → ℂ) : Prop :=
  IsStableWith f f

/-- Definitional formula for `PaperLib.Complex.IsStable`. -/
theorem isStable_def {f : ℂ → ℂ} : IsStable f ↔ IsStableWith f f :=
  Iff.rfl

/-- Definitional characterization of `PaperLib.Complex.IsStable`. -/
theorem isStable_iff {f : ℂ → ℂ} : IsStable f ↔ IsStableWith f f :=
  Iff.rfl

/-- Every stable function is stable with respect to itself. -/
theorem IsStable.isStableWith {f : ℂ → ℂ} (h : IsStable f) : IsStableWith f f :=
  h

/-- Every stable function is `n`-stable with respect to itself for all `n : ℕ`. -/
theorem IsStable.isNStableWith {f : ℂ → ℂ} (h : IsStable f) (n : ℕ) :
    IsNStableWith f f n :=
  h n

/-- Every stable function belongs to `PaperLib.Complex.IsNormalizedOneAnalytic`. -/
theorem IsStable.isNormalizedOneAnalytic {f : ℂ → ℂ} (h : IsStable f) :
    IsNormalizedOneAnalytic f :=
  h.isStableWith.isNormalizedOneAnalytic_left

/-- Every stable function is nonvanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStable.ne_zero {f : ℂ → ℂ} (h : IsStable f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z ≠ 0 :=
  h.isStableWith.ne_zero_left hz

/-- Congruence of `PaperLib.Complex.IsStable` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStable.congr {f₁ f₂ : ℂ → ℂ} (h : IsStable f₁)
    (hf : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsStable f₂ :=
  IsStableWith.congr h hf hf

/-- Positive witness: the constant function `1` is `n`-stable with respect to `1` for all `n`. -/
@[simp]
theorem isNStableWith_const_one (n : ℕ) :
    IsNStableWith (fun _ ↦ 1) (fun _ ↦ 1) n := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (1 : ℂ) :=
    fun z _ ↦ (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k ↦ by
      by_cases hk : k = 0 <;> simp [a, hk]
  have hpt : ∀ z : ℂ, partialTaylorSum (fun _ ↦ 1) n z = 1 := fun z ↦ by
    rw [partialTaylorSum_eq_of_hasSum hsum n z, Finset.sum_range_succ']
    simp [a]
  refine ⟨isNormalizedOneAnalytic_const_one, isNormalizedOneAnalytic_const_one,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero, ?_⟩
  refine (IsSubordinate.refl (fun _ ↦ (1 : ℂ)⁻¹)).congr_left fun z _ ↦ ?_
  rw [hpt z, div_one, inv_one]

/-- Positive witness: the constant function `1` is stable. -/
@[simp]
theorem isStable_const_one : IsStable (fun _ ↦ 1) := fun n ↦
  isNStableWith_const_one n

/-- Negative witness: `z ↦ 1 + 2 * z` is not stable on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isStable_one_add_two_mul : ¬ IsStable (fun z : ℂ ↦ 1 + 2 * z) := by
  intro hst
  have hhalf : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_one, norm_ofNat]
    norm_num
  exact hst.ne_zero hhalf (by norm_num)

/-- Positive non-vacuity witness for `PaperLib.Complex.IsStable`. -/
theorem exists_isStable : ∃ f : ℂ → ℂ, IsStable f :=
  ⟨fun _ ↦ 1, isStable_const_one⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsStable`. -/
theorem exists_not_isStable : ∃ f : ℂ → ℂ, ¬ IsStable f :=
  ⟨fun z ↦ 1 + 2 * z, not_isStable_one_add_two_mul⟩

end Stability

/-! ### Convexity, univalence, and power-product subordination -/

section PowerProductSubordination

/-- For `‖B‖ ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`, `1 + B * z` lies in the open right
half-plane `0 < (1 + B * z).re`. -/
theorem one_add_mul_re_pos {B z : ℂ} (hB : ‖B‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + B * z).re := by
  have hBz : ‖B * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hB).trans_lt (mem_ball_zero_iff.mp hz)
  exact TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa using hBz)

/-- For `‖B‖ ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`, `1 + B * z` belongs to `Complex.slitPlane`. -/
theorem one_add_mul_mem_slitPlane {B z : ℂ} (hB : ‖B‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + B * z ∈ slitPlane :=
  Or.inl (one_add_mul_re_pos hB hz)

/-- For `‖B‖ ≤ 1` and `z ∈ Metric.ball (0 : ℂ) 1`, `1 + B * z` is nonzero. -/
theorem one_add_mul_ne_zero {B z : ℂ} (hB : ‖B‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + B * z ≠ 0 :=
  slitPlane_ne_zero (one_add_mul_mem_slitPlane hB hz)

/-- For `‖B‖ ≤ 1`, `z ↦ Complex.log (1 + B * z)` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_log_one_add_mul {B : ℂ} (hB : ‖B‖ ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ Complex.log (1 + B * z)) (Metric.ball 0 1) := by
  intro z hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 + B * w) B z := by
    simpa using ((hasDerivAt_id' z).const_mul B).const_add (1 : ℂ)
  exact (hlin.clog (one_add_mul_mem_slitPlane hB hz)).differentiableAt.differentiableWithinAt

/-- For `B ≠ 0` and `‖B‖ ≤ 1`, `z ↦ Complex.log (1 + B * z)` is injective on
`Metric.ball (0 : ℂ) 1`. -/
theorem injOn_log_one_add_mul {B : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ ≤ 1) :
    Set.InjOn (fun z ↦ Complex.log (1 + B * z)) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 := congrArg Complex.exp heq
  rw [Complex.exp_log (one_add_mul_ne_zero hB hz₁),
    Complex.exp_log (one_add_mul_ne_zero hB hz₂)] at h1
  exact mul_left_cancel₀ hB0 (add_left_cancel h1)

/-- For `B ≠ 0` and `‖B‖ ≤ 1`, the image of `Metric.ball (0 : ℂ) 1` under
`z ↦ Complex.log (1 + B * z)` is convex over `ℝ`. -/
theorem convex_image_ball_log_one_add_mul {B : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ ≤ 1) :
    Convex ℝ ((fun z ↦ Complex.log (1 + B * z)) '' Metric.ball 0 1) := by
  let L : ℂ → ℂ := fun z ↦ Complex.log (1 + B * z)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) := differentiableOn_log_one_add_mul hB
  have hL_inj : Set.InjOn L (Metric.ball 0 1) := injOn_log_one_add_mul hB0 hB
  refine convex_image_ball_of_re_one_add_mul_deriv_div_pos hL_diff hL_inj fun z hz ↦ ?_
  have h1Bz : 1 + B * z ∈ slitPlane := one_add_mul_mem_slitPlane hB hz
  have h1Bz_ne : 1 + B * z ≠ 0 := slitPlane_ne_zero h1Bz
  have hderiv_eq : Set.EqOn (deriv L) (fun w ↦ B / (1 + B * w)) (Metric.ball 0 1) := fun w hw ↦ by
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 + B * u) B w := by
      simpa using ((hasDerivAt_id' w).const_mul B).const_add (1 : ℂ)
    exact (hlin.clog (one_add_mul_mem_slitPlane hB hw)).deriv
  have hL' : deriv L z = B / (1 + B * z) := hderiv_eq hz
  have hL'' : deriv (deriv L) z = -B ^ 2 / (1 + B * z) ^ 2 := by
    rw [(hderiv_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 + B * u) B z := by
      simpa using ((hasDerivAt_id' z).const_mul B).const_add (1 : ℂ)
    exact ((hasDerivAt_const z B).div hlin h1Bz_ne).deriv.trans (by ring)
  have hid : 1 + z * deriv (deriv L) z / deriv L z = (1 + B * z)⁻¹ := by
    rw [hL', hL'']
    have hne_sq : (1 + B * z) ^ 2 ≠ 0 := pow_ne_zero 2 h1Bz_ne
    have hstep : z * (-B ^ 2 / (1 + B * z) ^ 2) / (B / (1 + B * z)) = -(B * z) / (1 + B * z) := by
      field_simp [hB0, h1Bz_ne, hne_sq]
    rw [hstep, one_add_div h1Bz_ne]
    ring
  rw [hid, inv_re]
  exact div_pos (one_add_mul_re_pos hB hz) (normSq_pos.mpr h1Bz_ne)

/-- For `‖B‖ ≤ 1` and any `c : ℂ`, `z ↦ (1 + B * z) ^ c` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_one_add_mul_cpow {B : ℂ} (hB : ‖B‖ ≤ 1) (c : ℂ) :
    DifferentiableOn ℂ (fun z ↦ (1 + B * z) ^ c) (Metric.ball 0 1) := by
  intro z hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 + B * w) B z := by
    simpa using ((hasDerivAt_id' z).const_mul B).const_add (1 : ℂ)
  exact (hlin.cpow_const (one_add_mul_mem_slitPlane hB hz)).differentiableAt.differentiableWithinAt

/-- For `B ≠ 0`, `‖B‖ ≤ 1`, and `c ∈ Set.Ioc (0 : ℝ) 1`, `z ↦ (1 + B * z) ^ (c : ℂ)` is
injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_one_add_mul_cpow {B : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ ≤ 1)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    Set.InjOn (fun z ↦ (1 + B * z) ^ (c : ℂ)) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hne₁ : 1 + B * z₁ ≠ 0 := one_add_mul_ne_zero hB hz₁
  have hne₂ : 1 + B * z₂ ≠ 0 := one_add_mul_ne_zero hB hz₂
  dsimp only at heq
  rw [cpow_def_of_ne_zero hne₁, cpow_def_of_ne_zero hne₂] at heq
  have him_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |(Complex.log (1 + B * z) * (c : ℂ)).im| < π := fun z hz ↦ by
    have hre : 0 < (1 + B * z).re := one_add_mul_re_pos hB hz
    have harg : |(1 + B * z).arg| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    rw [im_mul_ofReal, log_im, abs_mul, abs_of_pos hc.1]
    nlinarith [hc.2, Real.pi_pos, abs_nonneg (1 + B * z).arg]
  have hmul_eq : Complex.log (1 + B * z₁) * (c : ℂ) = Complex.log (1 + B * z₂) * (c : ℂ) :=
    exp_inj_of_neg_pi_lt_of_le_pi
      (neg_lt_of_abs_lt (him_lt z₁ hz₁)) (le_of_abs_le (him_lt z₁ hz₁).le)
      (neg_lt_of_abs_lt (him_lt z₂ hz₂)) (le_of_abs_le (him_lt z₂ hz₂).le) heq
  have hlog_eq := mul_right_cancel₀ (ofReal_ne_zero.mpr hc.1.ne') hmul_eq
  exact injOn_log_one_add_mul hB0 hB hz₁ hz₂ hlog_eq

/-- For `B ≠ 0`, `‖B‖ ≤ 1`, and `c ∈ Set.Ioc (0 : ℝ) 1`, the image of `Metric.ball (0 : ℂ) 1`
under `z ↦ (1 + B * z) ^ (c : ℂ)` is convex over `ℝ`. -/
theorem convex_image_ball_one_add_mul_cpow {B : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ ≤ 1)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    Convex ℝ ((fun z ↦ (1 + B * z) ^ (c : ℂ)) '' Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ (1 + B * z) ^ (c : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_one_add_mul_cpow hB (c : ℂ)
  have hf_inj : Set.InjOn f (Metric.ball 0 1) := injOn_one_add_mul_cpow hB0 hB hc
  refine convex_image_ball_of_re_one_add_mul_deriv_div_pos hf_diff hf_inj fun z hz ↦ ?_
  have h1Bz : 1 + B * z ∈ slitPlane := one_add_mul_mem_slitPlane hB hz
  have h1Bz_ne : 1 + B * z ≠ 0 := slitPlane_ne_zero h1Bz
  have hderiv_eq : Set.EqOn (deriv f)
      (fun w ↦ (c : ℂ) * B * (1 + B * w) ^ ((c : ℂ) - 1)) (Metric.ball 0 1) := fun w hw ↦ by
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 + B * u) B w := by
      simpa using ((hasDerivAt_id' w).const_mul B).const_add (1 : ℂ)
    exact ((hlin.cpow_const (one_add_mul_mem_slitPlane hB hw)).deriv).trans (by ring)
  have hf' : deriv f z = (c : ℂ) * B * (1 + B * z) ^ ((c : ℂ) - 1) := hderiv_eq hz
  have hf'' : deriv (deriv f) z =
      (c : ℂ) * ((c : ℂ) - 1) * B ^ 2 * (1 + B * z) ^ ((c : ℂ) - 2) := by
    rw [(hderiv_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 + B * u) B z := by
      simpa using ((hasDerivAt_id' z).const_mul B).const_add (1 : ℂ)
    exact (((hlin.cpow_const (c := (c : ℂ) - 1) h1Bz).const_mul
      ((c : ℂ) * B)).deriv).trans (by ring_nf)
  have hpow_ne : (1 + B * z) ^ ((c : ℂ) - 1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl h1Bz_ne)
  have hpow_ratio : (1 + B * z) ^ ((c : ℂ) - 2) / (1 + B * z) ^ ((c : ℂ) - 1) =
      (1 + B * z)⁻¹ := by
    rw [← cpow_sub _ _ h1Bz_ne]
    ring_nf
    exact cpow_neg_one (1 + B * z)
  have hid : 1 + z * deriv (deriv f) z / deriv f z =
      ((1 - c : ℝ) : ℂ) * (1 + B * z)⁻¹ + (c : ℂ) := by
    rw [hf', hf'']
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.1.ne'
    have hstep : z * ((c : ℂ) * ((c : ℂ) - 1) * B ^ 2 * (1 + B * z) ^ ((c : ℂ) - 2)) /
        ((c : ℂ) * B * (1 + B * z) ^ ((c : ℂ) - 1)) =
        ((c : ℂ) - 1) * B * z *
          ((1 + B * z) ^ ((c : ℂ) - 2) / (1 + B * z) ^ ((c : ℂ) - 1)) := by
      field_simp [hc0, hB0, hpow_ne]
    rw [hstep, hpow_ratio]
    push_cast
    linear_combination ((c : ℂ) - 1) * mul_inv_cancel₀ h1Bz_ne
  rw [hid, add_re, re_ofReal_mul, ofReal_re, inv_re]
  have hinv_pos : 0 < (1 + B * z).re / normSq (1 + B * z) :=
    div_pos (one_add_mul_re_pos hB hz) (normSq_pos.mpr h1Bz_ne)
  nlinarith [sub_nonneg.mpr hc.2, hc.1]

/-- **Koumandos–Ruscheweyh power-product subordination proposition**: for `0 < α`, `0 < β`,
`B ≠ 0`, `‖B‖ ≤ 1`, if `F ≺ (1 + B * ·) ^ α` and `G ≺ (1 + B * ·) ^ β`, then
`F * G ≺ (1 + B * ·) ^ (α + β)`. -/
theorem isSubordinate_one_add_mul_cpow_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {B : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ ≤ 1) {F G : ℂ → ℂ}
    (hF : IsSubordinate F (fun z ↦ (1 + B * z) ^ (α : ℂ)))
    (hG : IsSubordinate G (fun z ↦ (1 + B * z) ^ (β : ℂ))) :
    IsSubordinate (fun z ↦ F z * G z) (fun z ↦ (1 + B * z) ^ ((α + β : ℝ) : ℂ)) := by
  obtain ⟨ω₁, hω₁, hF_eq⟩ := isSubordinate_iff.mp hF
  obtain ⟨ω₂, hω₂, hG_eq⟩ := isSubordinate_iff.mp hG
  let L : ℂ → ℂ := fun z ↦ Complex.log (1 + B * z)
  let t₁ : ℝ := α / (α + β)
  let t₂ : ℝ := β / (α + β)
  have hαβ : 0 < α + β := add_pos hα hβ
  have ht₁ : 0 ≤ t₁ := div_nonneg hα.le hαβ.le
  have ht₂ : 0 ≤ t₂ := div_nonneg hβ.le hαβ.le
  have ht12 : t₁ + t₂ = 1 := by
    dsimp [t₁, t₂]
    field_simp [hαβ.ne']
  let H : ℂ → ℂ := fun z ↦ t₁ • L (ω₁ z) + t₂ • L (ω₂ z)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) := differentiableOn_log_one_add_mul hB
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    ((hL_diff.comp hω₁.differentiableOn hω₁.mapsTo).const_smul t₁).add
      ((hL_diff.comp hω₂.differentiableOn hω₂.mapsTo).const_smul t₂)
  have hH0 : H 0 = L 0 := by
    simp [H, L, hω₁.map_zero, hω₂.map_zero]
  have hH_sub : H '' Metric.ball 0 1 ⊆ L '' Metric.ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (convex_image_ball_log_one_add_mul hB0 hB)
      (mem_image_of_mem L (hω₁.mapsTo hz)) (mem_image_of_mem L (hω₂.mapsTo hz)) ht₁ ht₂ ht12
  obtain ⟨ω, hω, hHL⟩ := isSubordinate_iff.mp
    (isSubordinate_of_injOn hH_diff hL_diff (injOn_log_one_add_mul hB0 hB) hH0 hH_sub)
  refine isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩
  have hne₁ : 1 + B * ω₁ z ≠ 0 := one_add_mul_ne_zero hB (hω₁.mapsTo hz)
  have hne₂ : 1 + B * ω₂ z ≠ 0 := one_add_mul_ne_zero hB (hω₂.mapsTo hz)
  have hne : 1 + B * ω z ≠ 0 := one_add_mul_ne_zero hB (hω.mapsTo hz)
  have hFz : F z = Complex.exp (L (ω₁ z) * (α : ℂ)) := by
    rw [hF_eq hz, Function.comp_apply, cpow_def_of_ne_zero hne₁]
  have hGz : G z = Complex.exp (L (ω₂ z) * (β : ℂ)) := by
    rw [hG_eq hz, Function.comp_apply, cpow_def_of_ne_zero hne₂]
  have hexp_eq : L (ω₁ z) * (α : ℂ) + L (ω₂ z) * (β : ℂ) =
      L (ω z) * ((α + β : ℝ) : ℂ) := by
    have hHz := (hHL hz).symm
    dsimp only [Function.comp_apply, H] at hHz
    rw [Complex.real_smul, Complex.real_smul] at hHz
    have hαβC : (α : ℂ) + (β : ℂ) ≠ 0 := by exact_mod_cast hαβ.ne'
    calc L (ω₁ z) * (α : ℂ) + L (ω₂ z) * (β : ℂ)
        = ((α + β : ℝ) : ℂ) * ((t₁ : ℂ) * L (ω₁ z) + (t₂ : ℂ) * L (ω₂ z)) := by
          dsimp only [t₁, t₂]
          push_cast
          field_simp [hαβC]
      _ = ((α + β : ℝ) : ℂ) * L (ω z) := by rw [← hHz]
      _ = L (ω z) * ((α + β : ℝ) : ℂ) := mul_comm _ _
  dsimp only
  rw [hFz, hGz, ← Complex.exp_add, hexp_eq, Function.comp_apply, cpow_def_of_ne_zero hne]

private lemma rpow_cos_le_cos_mul {φ c : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2))
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    Real.cos φ ^ c ≤ Real.cos (c * φ) := by
  let D : Set ℝ := Ioo (-(π / 2)) (π / 2)
  have hD_conv : Convex ℝ D := convex_Ioo _ _
  let f : ℝ → ℝ := fun x ↦ Real.log (Real.cos x)
  let f' : ℝ → ℝ := fun x ↦ -Real.sin x / Real.cos x
  let f'' : ℝ → ℝ := fun x ↦ -(Real.cos x ^ 2)⁻¹
  have hcos_pos : ∀ x ∈ D, 0 < Real.cos x := fun x hx ↦ Real.cos_pos_of_mem_Ioo hx
  have hf_cont : ContinuousOn f D := fun x hx ↦
    (Real.continuous_cos.continuousAt.log (hcos_pos x hx).ne').continuousWithinAt
  have hf'_deriv : ∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x := fun x hx ↦ by
    rw [interior_Ioo] at hx
    exact ((Real.hasDerivAt_cos x).log (hcos_pos x hx).ne').hasDerivWithinAt
  have hf''_deriv : ∀ x ∈ interior D, HasDerivWithinAt f' (f'' x) (interior D) x := fun x hx ↦ by
    rw [interior_Ioo] at hx
    have hcos_ne := (hcos_pos x hx).ne'
    have hd := ((Real.hasDerivAt_sin x).neg).div (Real.hasDerivAt_cos x) hcos_ne
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp [f'']
    have htrig : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
    field_simp [hcos_ne]
    linear_combination -htrig
  have hconc : ConcaveOn ℝ D f :=
    concaveOn_of_hasDerivWithinAt2_nonpos hD_conv hf_cont hf'_deriv hf''_deriv fun x _ ↦ by
      dsimp [f'']
      exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))
  have h0_mem : (0 : ℝ) ∈ D := ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩
  have hcomb := hconc.2 h0_mem hφ (sub_nonneg.mpr hc.2) hc.1.le (by ring)
  simp only [f, smul_eq_mul, mul_zero, zero_add, Real.cos_zero, Real.log_one] at hcomb
  have hcφ_mem : c * φ ∈ D := by
    rcases le_or_gt 0 φ with h0 | h0
    · constructor <;> nlinarith [hc.1, hc.2, hφ.1, hφ.2, Real.pi_div_two_pos]
    · constructor <;> nlinarith [hc.1, hc.2, hφ.1, hφ.2, Real.pi_div_two_pos]
  rw [← Real.exp_log (hcos_pos (c * φ) hcφ_mem), Real.rpow_def_of_pos (hcos_pos φ hφ),
    mul_comm (Real.log (Real.cos φ)) c]
  exact Real.exp_le_exp.mpr hcomb

private lemma norm_one_sub_one_sub_cpow_lt_one {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖1 - (1 - z) ^ (c : ℂ)‖ < 1 := by
  let w : ℂ := 1 - z
  have hw_re : 0 < w.re := by simpa [w] using one_add_mul_re_pos (B := -1) (by norm_num) hz
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_sq_lt : ‖w‖ ^ 2 < 2 * w.re := by
    have hz_sq : normSq (w - 1) < 1 := by
      have : w - 1 = -z := by simp [w]
      rw [this, normSq_neg, normSq_eq_norm_sq]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hexp : normSq (w - 1) = ‖w‖ ^ 2 - 2 * w.re + 1 := by
      rw [← normSq_eq_norm_sq]
      simp [normSq_apply]
      ring
    linarith
  have hw_arg : w.arg ∈ Ioo (-(π / 2)) (π / 2) :=
    abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
  have hw_cos : ‖w‖ < 2 * Real.cos w.arg := by
    have hre : w.re = ‖w‖ * Real.cos w.arg := (norm_mul_cos_arg w).symm
    rw [hre] at hw_sq_lt
    nlinarith
  have hcos_lt : ‖w‖ ^ c < 2 * Real.cos (c * w.arg) := by
    have hcos_pos : 0 < Real.cos w.arg := Real.cos_pos_of_mem_Ioo hw_arg
    have h1 : ‖w‖ ^ c < (2 * Real.cos w.arg) ^ c :=
      Real.rpow_lt_rpow hw_norm_pos.le hw_cos hc.1
    have h2 : (2 : ℝ) ^ c ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc.2
    have h3 : Real.cos w.arg ^ c ≤ Real.cos (c * w.arg) := rpow_cos_le_cos_mul hw_arg hc
    rw [Real.mul_rpow (by norm_num) hcos_pos.le] at h1
    nlinarith [Real.rpow_nonneg hcos_pos.le c, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) c]
  have hwc_re : (w ^ (c : ℂ)).re = ‖w‖ ^ c * Real.cos (c * w.arg) := by
    rw [cpow_ofReal_re, mul_comm w.arg c]
  have hwc_norm : ‖w ^ (c : ℂ)‖ = ‖w‖ ^ c := norm_cpow_real w c
  have hwc_pos : 0 < ‖w‖ ^ c := Real.rpow_pos_of_pos hw_norm_pos c
  have hsq : normSq (1 - w ^ (c : ℂ)) < 1 := by
    have hexp : normSq (1 - w ^ (c : ℂ)) = 1 - 2 * (w ^ (c : ℂ)).re + ‖w ^ (c : ℂ)‖ ^ 2 := by
      rw [← normSq_eq_norm_sq]
      simp [normSq_apply]
      ring
    rw [hexp, hwc_re, hwc_norm]
    nlinarith
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← normSq_eq_norm_sq]
  simpa [w] using hsq

/-- **Power-exponent subordination on `(1 - z) ^ ·`**: for `0 < a` and `a ≤ b`,
`(1 - z) ^ a ≺ (1 - z) ^ b` on `Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_one_sub_cpow_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsSubordinate (fun z ↦ (1 - z) ^ (a : ℂ)) (fun z ↦ (1 - z) ^ (b : ℂ)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let c : ℝ := a / b
  have hc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos ha hb, (div_le_one hb).mpr hab⟩
  let ω : ℂ → ℂ := fun z ↦ 1 - (1 - z) ^ (c : ℂ)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := by
    have hd := differentiableOn_one_add_mul_cpow (B := -1) (by norm_num) (c : ℂ)
    refine (differentiableOn_const (1 : ℂ)).sub (hd.congr fun z _ ↦ ?_)
    ring_nf
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
    mem_ball_zero_iff.mpr (norm_one_sub_one_sub_cpow_lt_one hc hz)
  have hω0 : ω 0 = 0 := by simp [ω]
  refine isSubordinate_iff.mpr ⟨ω, isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩, fun z hz ↦ ?_⟩
  have hre : 0 < (1 - z).re := by simpa using one_add_mul_re_pos (B := -1) (by norm_num) hz
  have harg : |(1 - z).arg| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have him_lt : |(Complex.log (1 - z) * (c : ℂ)).im| < π := by
    rw [im_mul_ofReal, log_im, abs_mul, abs_of_pos hc.1]
    nlinarith [hc.2, Real.pi_pos, abs_nonneg (1 - z).arg]
  dsimp only [Function.comp_apply, ω]
  rw [sub_sub_cancel, ← cpow_mul (b : ℂ)
    (neg_lt_of_abs_lt him_lt) (le_of_abs_le him_lt.le)]
  congr 1
  dsimp [c]
  push_cast
  field_simp [ofReal_ne_zero.mpr hb.ne']

end PowerProductSubordination

end PaperLib.Complex
