module

public import PaperLib.Optimization.GeometricProgramming.SoftMaxAffine

/-!
# Geometric Programming, Signomials, and Monomial Condensation on the Positive Orthant

This module develops reusable geometric and signomial programming infrastructure on coordinate
spaces `ι → ℝ` (`[Fintype ι]`):

1. **Strictly positive orthant and coordinatewise log--exp bijection**: `Optimization.IsPosOrthant`,
   positivity of coordinatewise `Real.exp`, mutual inversion of coordinatewise `Real.exp` and
   `Real.log`, and conversion of coordinatewise multiplication into vector addition.
2. **Monomials and posynomials**: `Optimization.gpMonomial` and `Optimization.posynomial` on
   `ι → ℝ`, positivity on `IsPosOrthant`, multiplicative/quotient/power identities for monomials,
   and exact log-space reduction of posynomials to `Optimization.smaEnvelope`, yielding global
   convexity and $C^\infty$ smoothness of $y \mapsto \log p(e^y)$.
3. **Standard-form Geometric Programs**: `Optimization.gpFeasibleSet` and
   `Optimization.gpLogFeasibleSet`, convexity and closedness of the log-feasible set, and global
   optimality equivalence (`Optimization.gp_isMinOn_iff_log`).
4. **Signomials, Signomial Programs, and monomial condensation**: `Optimization.signomial`,
   difference-form vs. posynomial-ratio equivalence
   (`Optimization.spDiffFeasibleSet_eq_spRatioFeasibleSet`),
   global smooth DC structure of $\log(p(e^y)/n(e^y))$, geometric monomial condensation
   `Optimization.condensedMonomial` with tangency and the weighted AM--GM lower bound
   `Optimization.condensedMonomial_le_posynomial`, and inverse log--log realization of
   `Optimization.sdmaEnvelope` as a fractional posynomial ratio.

## Main declarations

- `Optimization.IsPosOrthant`, `Optimization.isPosOrthant_def`, `Optimization.isPosOrthant_iff`,
  `Optimization.isPosOrthant_exp`, `Optimization.exp_log_eq_of_isPosOrthant`,
  `Optimization.log_exp_eq`, `Optimization.isPosOrthant_mul`,
  `Optimization.log_mul_of_isPosOrthant`.
- `Optimization.gpMonomial`, `Optimization.gpMonomial_def`, `Optimization.gpMonomial_pos`,
  `Optimization.gpMonomial_mul`, `Optimization.gpMonomial_div`, `Optimization.gpMonomial_rpow`,
  `Optimization.gpMonomial_exp`, `Optimization.log_gpMonomial_exp`.
- `Optimization.posynomial`, `Optimization.posynomial_def`, `Optimization.posynomial_singleton`,
  `Optimization.posynomial_pos`, `Optimization.posynomial_exp_eq_exp_smaEnvelope`,
  `Optimization.log_posynomial_exp_eq_smaEnvelope`, `Optimization.convexOn_univ_log_posynomial_exp`,
  `Optimization.contDiff_log_posynomial_exp`.
- `Optimization.signomial`, `Optimization.signomial_def`,
  `Optimization.signomial_eq_zero_iff_div_eq_one`, `Optimization.signomial_le_zero_iff_div_le_one`,
  `Optimization.log_posynomial_div_exp_eq_sdmaEnvelope`, `Optimization.isDC_log_posynomial_div_exp`,
  `Optimization.contDiff_log_posynomial_div_exp`.
- `Optimization.gpFeasibleSet`, `Optimization.gpLogFeasibleSet`,
  `Optimization.mem_gpLogFeasibleSet_iff_exp_mem_gpFeasibleSet`,
  `Optimization.mem_gpFeasibleSet_iff_log_mem_gpLogFeasibleSet`,
  `Optimization.convex_gpLogFeasibleSet`, `Optimization.isClosed_gpLogFeasibleSet`,
  `Optimization.gp_isMinOn_iff_log`.
- `Optimization.spDiffFeasibleSet`, `Optimization.spRatioFeasibleSet`,
  `Optimization.spDiffFeasibleSet_eq_spRatioFeasibleSet`.
- `Optimization.condenseWeight`, `Optimization.condensedMonomial`,
  `Optimization.condenseWeight_pos`, `Optimization.sum_condenseWeight_eq_one`,
  `Optimization.condensedMonomial_eq_gpMonomial`, `Optimization.condensedMonomial_self`,
  `Optimization.condensedMonomial_le_posynomial`,
  `Optimization.posynomial_div_condensedMonomial_le_one_imp`,
  `Optimization.exp_sdmaEnvelope_log_eq_div_rpow`,
  `Optimization.sdmaEnvelope_log_eq_log_div_rpow`.
-/

@[expose] public section

namespace Optimization

/-! ### Strictly positive orthant and coordinatewise log--exp bijection -/

section PositiveOrthant

variable {ι : Type*}

/-- Strictly positive orthant `{x : ι → ℝ | ∀ i, 0 < x i}` on a coordinate space `ι → ℝ`. -/
def IsPosOrthant (x : ι → ℝ) : Prop :=
  ∀ i : ι, 0 < x i

/-- Definitional unfolding lemma for `IsPosOrthant`. -/
lemma isPosOrthant_def (x : ι → ℝ) : IsPosOrthant x = (∀ i : ι, 0 < x i) :=
  rfl

/-- Logical characterization of `IsPosOrthant`. -/
@[simp, grind =]
lemma isPosOrthant_iff {x : ι → ℝ} : IsPosOrthant x ↔ ∀ i : ι, 0 < x i :=
  Iff.rfl

/-- The coordinatewise exponential maps every vector `y : ι → ℝ` into the strictly positive
orthant. -/
theorem isPosOrthant_exp (y : ι → ℝ) : IsPosOrthant (fun i ↦ Real.exp (y i)) :=
  fun i ↦ Real.exp_pos (y i)

/-- Coordinatewise `Real.exp` and `Real.log` invert one another on `IsPosOrthant`. -/
theorem exp_log_eq_of_isPosOrthant {x : ι → ℝ} (hx : IsPosOrthant x) :
    (fun i ↦ Real.exp (Real.log (x i))) = x :=
  funext fun i ↦ Real.exp_log (hx i)

/-- Coordinatewise `Real.log` and `Real.exp` invert one another on `ι → ℝ`. -/
theorem log_exp_eq (y : ι → ℝ) : (fun i ↦ Real.log (Real.exp (y i))) = y :=
  funext fun i ↦ Real.log_exp (y i)

/-- Coordinatewise multiplication preserves the strictly positive orthant. -/
theorem isPosOrthant_mul {x z : ι → ℝ} (hx : IsPosOrthant x) (hz : IsPosOrthant z) :
    IsPosOrthant (fun i ↦ x i * z i) :=
  fun i ↦ mul_pos (hx i) (hz i)

/-- Coordinatewise logarithm converts coordinatewise multiplication on `IsPosOrthant` into vector
addition. -/
theorem log_mul_of_isPosOrthant {x z : ι → ℝ} (hx : IsPosOrthant x) (hz : IsPosOrthant z) :
    (fun i ↦ Real.log (x i * z i)) = (fun i ↦ Real.log (x i)) + (fun i ↦ Real.log (z i)) :=
  funext fun i ↦ Real.log_mul (hx i).ne' (hz i).ne'

end PositiveOrthant

/-! ### Monomials and posynomials -/

section MonomialAndPosynomial

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι]

/-- Geometric programming monomial $x \mapsto c \prod_{i \in \iota} x_i^{a_i}$ on `ι → ℝ`. -/
noncomputable def gpMonomial (c : ℝ) (a : ι → ℝ) (x : ι → ℝ) : ℝ :=
  c * ∏ i : ι, (x i) ^ (a i)

/-- Definitional unfolding lemma for `gpMonomial`. -/
lemma gpMonomial_def (c : ℝ) (a : ι → ℝ) (x : ι → ℝ) :
    gpMonomial c a x = c * ∏ i : ι, (x i) ^ (a i) :=
  rfl

/-- Every monomial with positive leading coefficient `0 < c` is strictly positive on
`IsPosOrthant`. -/
theorem gpMonomial_pos {c : ℝ} (hc : 0 < c) (a : ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x) :
    0 < gpMonomial c a x :=
  mul_pos hc (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (a i))

/-- Product of two monomials on `IsPosOrthant`. -/
theorem gpMonomial_mul (c₁ c₂ : ℝ) (a₁ a₂ : ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x) :
    gpMonomial c₁ a₁ x * gpMonomial c₂ a₂ x = gpMonomial (c₁ * c₂) (a₁ + a₂) x := by
  simp only [gpMonomial_def, Pi.add_apply]
  have hprod :
      (∏ i : ι, (x i) ^ (a₁ i)) * (∏ i : ι, (x i) ^ (a₂ i)) =
        ∏ i : ι, (x i) ^ (a₁ i + a₂ i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_add (hx i)]
  calc
    (c₁ * ∏ i : ι, (x i) ^ (a₁ i)) * (c₂ * ∏ i : ι, (x i) ^ (a₂ i))
      = (c₁ * c₂) * ((∏ i : ι, (x i) ^ (a₁ i)) * (∏ i : ι, (x i) ^ (a₂ i))) := by ring
    _ = (c₁ * c₂) * ∏ i : ι, (x i) ^ (a₁ i + a₂ i) := by rw [hprod]

/-- Quotient of two monomials on `IsPosOrthant`. -/
theorem gpMonomial_div (c₁ c₂ : ℝ) (a₁ a₂ : ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x) :
    gpMonomial c₁ a₁ x / gpMonomial c₂ a₂ x = gpMonomial (c₁ / c₂) (a₁ - a₂) x := by
  simp only [gpMonomial_def, Pi.sub_apply]
  have hprod :
      (∏ i : ι, (x i) ^ (a₁ i)) / (∏ i : ι, (x i) ^ (a₂ i)) =
        ∏ i : ι, (x i) ^ (a₁ i - a₂ i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_sub (hx i)]
  calc
    (c₁ * ∏ i : ι, (x i) ^ (a₁ i)) / (c₂ * ∏ i : ι, (x i) ^ (a₂ i))
      = (c₁ / c₂) * ((∏ i : ι, (x i) ^ (a₁ i)) / (∏ i : ι, (x i) ^ (a₂ i))) := by ring
    _ = (c₁ / c₂) * ∏ i : ι, (x i) ^ (a₁ i - a₂ i) := by rw [hprod]

/-- Real power of a monomial with nonnegative coefficient `0 ≤ c` on `IsPosOrthant`. -/
theorem gpMonomial_rpow {c : ℝ} (hc : 0 ≤ c) (a : ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x)
    (γ : ℝ) :
    (gpMonomial c a x) ^ γ = gpMonomial (c ^ γ) (γ • a) x := by
  simp only [gpMonomial_def, Pi.smul_apply, smul_eq_mul]
  have hprodNonneg : 0 ≤ ∏ i : ι, (x i) ^ (a i) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le _
  rw [Real.mul_rpow hc hprodNonneg,
    ← Real.finsetProd_rpow Finset.univ (fun i ↦ (x i) ^ (a i))
      (fun i _ ↦ Real.rpow_nonneg (hx i).le _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_mul (hx i).le, mul_comm (a i) γ]

/-- Exponential coordinate representation of `gpMonomial` for `0 < c`. -/
theorem gpMonomial_exp {c : ℝ} (hc : 0 < c) (a : ι → ℝ) (y : ι → ℝ) :
    gpMonomial c a (fun i ↦ Real.exp (y i)) = Real.exp (Real.log c + a ⬝ᵥ y) := by
  simp only [gpMonomial_def, dotProduct]
  have hprod : ∏ i : ι, (Real.exp (y i)) ^ (a i) = Real.exp (∑ i : ι, a i * y i) := by
    have hterm : ∀ i : ι, (Real.exp (y i)) ^ (a i) = Real.exp (a i * y i) := fun i ↦ by
      rw [← Real.exp_mul, mul_comm (y i) (a i)]
    simp_rw [hterm, ← Real.exp_sum]
  rw [hprod, ← Real.exp_log hc, ← Real.exp_add, Real.exp_log hc]

/-- Log-coordinate affine representation of `gpMonomial` for `0 < c`. -/
theorem log_gpMonomial_exp {c : ℝ} (hc : 0 < c) (a : ι → ℝ) (y : ι → ℝ) :
    Real.log (gpMonomial c a (fun i ↦ Real.exp (y i))) = Real.log c + a ⬝ᵥ y := by
  rw [gpMonomial_exp hc a y, Real.log_exp]

/-- Posynomial $x \mapsto \sum_{k \in s} c_k \prod_{i \in \iota} x_i^{a_{k,i}}$ on `ι → ℝ`. -/
noncomputable def posynomial (s : Finset κ) (c : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ k ∈ s, gpMonomial (c k) (a k) x

/-- Definitional unfolding lemma for `posynomial`. -/
lemma posynomial_def (s : Finset κ) (c : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    posynomial s c a x = ∑ k ∈ s, gpMonomial (c k) (a k) x :=
  rfl

/-- A singleton posynomial reduces to a single monomial. -/
@[simp, grind =]
lemma posynomial_singleton (k : κ) (c : κ → ℝ) (a : κ → ι → ℝ) (x : ι → ℝ) :
    posynomial {k} c a x = gpMonomial (c k) (a k) x :=
  Finset.sum_singleton _ _

/-- Every posynomial over a nonempty index set `s` with positive coefficients is strictly positive
on `IsPosOrthant`. -/
theorem posynomial_pos {s : Finset κ} (hs : s.Nonempty) {c : κ → ℝ} (hc : ∀ k ∈ s, 0 < c k)
    (a : κ → ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x) :
    0 < posynomial s c a x :=
  Finset.sum_pos (fun k hk ↦ gpMonomial_pos (hc k hk) (a k) hx) hs

/-- Exponential coordinate representation of a posynomial via `smaEnvelope` at temperature `1`. -/
theorem posynomial_exp_eq_exp_smaEnvelope {s : Finset κ} (hs : s.Nonempty) {c : κ → ℝ}
    (hc : ∀ k ∈ s, 0 < c k) (a : κ → ι → ℝ) (y : ι → ℝ) :
    posynomial s c a (fun i ↦ Real.exp (y i)) =
      Real.exp (smaEnvelope 1 s (fun k ↦ Real.log (c k)) a y) := by
  have hexp := exp_mul_smaEnvelope hs one_ne_zero (fun k ↦ Real.log (c k)) a y
  simp only [one_mul] at hexp
  rw [posynomial_def, hexp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [gpMonomial_exp (hc k hk) (a k) y]

/-- Log-coordinate representation of a posynomial as `smaEnvelope` at temperature `1`. -/
theorem log_posynomial_exp_eq_smaEnvelope {s : Finset κ} (hs : s.Nonempty) {c : κ → ℝ}
    (hc : ∀ k ∈ s, 0 < c k) (a : κ → ι → ℝ) (y : ι → ℝ) :
    Real.log (posynomial s c a (fun i ↦ Real.exp (y i))) =
      smaEnvelope 1 s (fun k ↦ Real.log (c k)) a y := by
  rw [posynomial_exp_eq_exp_smaEnvelope hs hc a y, Real.log_exp]

/-- Global convexity of $y \mapsto \log p(e^y)$ on `ι → ℝ` for every posynomial `p`. -/
theorem convexOn_univ_log_posynomial_exp {s : Finset κ} (hs : s.Nonempty) {c : κ → ℝ}
    (hc : ∀ k ∈ s, 0 < c k) (a : κ → ι → ℝ) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ Real.log (posynomial s c a (fun i ↦ Real.exp (y i)))) := by
  have hfun :
      (fun y : ι → ℝ ↦ Real.log (posynomial s c a (fun i ↦ Real.exp (y i)))) =
        smaEnvelope 1 s (fun k ↦ Real.log (c k)) a :=
    funext fun y ↦ log_posynomial_exp_eq_smaEnvelope hs hc a y
  rw [hfun]
  exact convexOn_univ_smaEnvelope zero_lt_one hs (fun k ↦ Real.log (c k)) a

/-- $C^\infty$ smoothness of $y \mapsto \log p(e^y)$ on `ι → ℝ` for every posynomial `p`. -/
theorem contDiff_log_posynomial_exp {s : Finset κ} (hs : s.Nonempty) {c : κ → ℝ}
    (hc : ∀ k ∈ s, 0 < c k) (a : κ → ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun y : ι → ℝ ↦ Real.log (posynomial s c a (fun i ↦ Real.exp (y i)))) := by
  have hfun :
      (fun y : ι → ℝ ↦ Real.log (posynomial s c a (fun i ↦ Real.exp (y i)))) =
        smaEnvelope 1 s (fun k ↦ Real.log (c k)) a :=
    funext fun y ↦ log_posynomial_exp_eq_smaEnvelope hs hc a y
  rw [hfun]
  exact contDiff_smaEnvelope hs (fun k ↦ Real.log (c k)) a

/-! ### Signomials and log-space DC structure -/

/-- Signomial $x \mapsto p(x) - n(x)$ as the difference of two posynomials on `ι → ℝ`. -/
noncomputable def signomial (s₁ : Finset κ₁) (c : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (s₂ : Finset κ₂) (d : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  posynomial s₁ c a x - posynomial s₂ d g x

/-- Definitional unfolding lemma for `signomial`. -/
lemma signomial_def (s₁ : Finset κ₁) (c : κ₁ → ℝ) (a : κ₁ → ι → ℝ)
    (s₂ : Finset κ₂) (d : κ₂ → ℝ) (g : κ₂ → ι → ℝ) (x : ι → ℝ) :
    signomial s₁ c a s₂ d g x = posynomial s₁ c a x - posynomial s₂ d g x :=
  rfl

/-- On `IsPosOrthant`, a signomial vanishes if and only if its posynomial ratio equals `1`. -/
theorem signomial_eq_zero_iff_div_eq_one {s₂ : Finset κ₂} (hs₂ : s₂.Nonempty)
    {d : κ₂ → ℝ} (hd : ∀ m ∈ s₂, 0 < d m) (g : κ₂ → ι → ℝ)
    (s₁ : Finset κ₁) (c : κ₁ → ℝ) (a : κ₁ → ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x) :
    signomial s₁ c a s₂ d g x = 0 ↔ posynomial s₁ c a x / posynomial s₂ d g x = 1 := by
  have hpos : 0 < posynomial s₂ d g x := posynomial_pos hs₂ hd g hx
  rw [signomial_def, sub_eq_zero, div_eq_one_iff_eq hpos.ne']

/-- On `IsPosOrthant`, a signomial is `≤ 0` if and only if its posynomial ratio is `≤ 1`. -/
theorem signomial_le_zero_iff_div_le_one {s₂ : Finset κ₂} (hs₂ : s₂.Nonempty)
    {d : κ₂ → ℝ} (hd : ∀ m ∈ s₂, 0 < d m) (g : κ₂ → ι → ℝ)
    (s₁ : Finset κ₁) (c : κ₁ → ℝ) (a : κ₁ → ι → ℝ) {x : ι → ℝ} (hx : IsPosOrthant x) :
    signomial s₁ c a s₂ d g x ≤ 0 ↔ posynomial s₁ c a x / posynomial s₂ d g x ≤ 1 := by
  have hpos : 0 < posynomial s₂ d g x := posynomial_pos hs₂ hd g hx
  rw [signomial_def, sub_nonpos, div_le_one hpos]

/-- Log-coordinate representation of a posynomial ratio as `sdmaEnvelope` with temperatures
`1, 1`. -/
theorem log_posynomial_div_exp_eq_sdmaEnvelope {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    {c : κ₁ → ℝ} (hc : ∀ k ∈ s₁, 0 < c k) (a : κ₁ → ι → ℝ)
    {d : κ₂ → ℝ} (hd : ∀ m ∈ s₂, 0 < d m) (g : κ₂ → ι → ℝ) (y : ι → ℝ) :
    Real.log (posynomial s₁ c a (fun i ↦ Real.exp (y i)) /
        posynomial s₂ d g (fun i ↦ Real.exp (y i))) =
      sdmaEnvelope 1 s₁ (fun k ↦ Real.log (c k)) a 1 s₂ (fun m ↦ Real.log (d m)) g y := by
  have hp : 0 < posynomial s₁ c a (fun i ↦ Real.exp (y i)) :=
    posynomial_pos hs₁ hc a (isPosOrthant_exp y)
  have hn : 0 < posynomial s₂ d g (fun i ↦ Real.exp (y i)) :=
    posynomial_pos hs₂ hd g (isPosOrthant_exp y)
  rw [Real.log_div hp.ne' hn.ne', log_posynomial_exp_eq_smaEnvelope hs₁ hc a y,
    log_posynomial_exp_eq_smaEnvelope hs₂ hd g y, sdmaEnvelope_def]

/-- Global DC regularity of $y \mapsto \log(p(e^y)/n(e^y))$ on `ι → ℝ`. -/
theorem isDC_log_posynomial_div_exp {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    {c : κ₁ → ℝ} (hc : ∀ k ∈ s₁, 0 < c k) (a : κ₁ → ι → ℝ)
    {d : κ₂ → ℝ} (hd : ∀ m ∈ s₂, 0 < d m) (g : κ₂ → ι → ℝ) :
    IsDC (fun y : ι → ℝ ↦
      Real.log (posynomial s₁ c a (fun i ↦ Real.exp (y i)) /
        posynomial s₂ d g (fun i ↦ Real.exp (y i)))) := by
  have hfun :
      (fun y : ι → ℝ ↦
        Real.log (posynomial s₁ c a (fun i ↦ Real.exp (y i)) /
          posynomial s₂ d g (fun i ↦ Real.exp (y i)))) =
        sdmaEnvelope 1 s₁ (fun k ↦ Real.log (c k)) a 1 s₂ (fun m ↦ Real.log (d m)) g :=
    funext fun y ↦ log_posynomial_div_exp_eq_sdmaEnvelope hs₁ hs₂ hc a hd g y
  rw [hfun]
  exact isDC_sdmaEnvelope zero_lt_one zero_lt_one hs₁ hs₂
    (fun k ↦ Real.log (c k)) a (fun m ↦ Real.log (d m)) g

/-- $C^\infty$ smoothness of $y \mapsto \log(p(e^y)/n(e^y))$ on `ι → ℝ`. -/
theorem contDiff_log_posynomial_div_exp {s₁ : Finset κ₁} {s₂ : Finset κ₂}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    {c : κ₁ → ℝ} (hc : ∀ k ∈ s₁, 0 < c k) (a : κ₁ → ι → ℝ)
    {d : κ₂ → ℝ} (hd : ∀ m ∈ s₂, 0 < d m) (g : κ₂ → ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ι → ℝ ↦
      Real.log (posynomial s₁ c a (fun i ↦ Real.exp (y i)) /
        posynomial s₂ d g (fun i ↦ Real.exp (y i)))) := by
  have hfun :
      (fun y : ι → ℝ ↦
        Real.log (posynomial s₁ c a (fun i ↦ Real.exp (y i)) /
          posynomial s₂ d g (fun i ↦ Real.exp (y i)))) =
        sdmaEnvelope 1 s₁ (fun k ↦ Real.log (c k)) a 1 s₂ (fun m ↦ Real.log (d m)) g :=
    funext fun y ↦ log_posynomial_div_exp_eq_sdmaEnvelope hs₁ hs₂ hc a hd g y
  rw [hfun]
  exact contDiff_sdmaEnvelope hs₁ hs₂ (fun k ↦ Real.log (c k)) a (fun m ↦ Real.log (d m)) g

end MonomialAndPosynomial

/-! ### Standard-form Geometric Programs and Signomial Programs -/

section Programs

variable {ι κ₀ κ_ineq : Type*} [Fintype ι]

/-- Primal feasible set of a standard-form Geometric Program on `IsPosOrthant`. -/
def gpFeasibleSet (I_eq : Set (ℝ × (ι → ℝ)))
    (I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))) : Set (ι → ℝ) :=
  {x | IsPosOrthant x ∧
    (∀ eq ∈ I_eq, gpMonomial eq.1 eq.2 x = 1) ∧
    (∀ ineq ∈ I_ineq, posynomial ineq.1 ineq.2.1 ineq.2.2 x ≤ 1)}

/-- Log-transformed feasible set of a standard-form Geometric Program on `ι → ℝ`. -/
def gpLogFeasibleSet (I_eq : Set (ℝ × (ι → ℝ)))
    (I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))) : Set (ι → ℝ) :=
  {y | (∀ eq ∈ I_eq, Real.log eq.1 + eq.2 ⬝ᵥ y = 0) ∧
    (∀ ineq ∈ I_ineq,
      Real.log (posynomial ineq.1 ineq.2.1 ineq.2.2 (fun i ↦ Real.exp (y i))) ≤ 0)}

/-- A vector `y` lies in `gpLogFeasibleSet` if and only if `fun i ↦ Real.exp (y i)` lies in
`gpFeasibleSet`, under positivity of monomial and posynomial coefficients. -/
theorem mem_gpLogFeasibleSet_iff_exp_mem_gpFeasibleSet
    {I_eq : Set (ℝ × (ι → ℝ))} (heq : ∀ eq ∈ I_eq, 0 < eq.1)
    {I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))}
    (hineqS : ∀ ineq ∈ I_ineq, ineq.1.Nonempty)
    (hineqC : ∀ ineq ∈ I_ineq, ∀ k ∈ ineq.1, 0 < ineq.2.1 k)
    (y : ι → ℝ) :
    y ∈ gpLogFeasibleSet I_eq I_ineq ↔
      (fun i ↦ Real.exp (y i)) ∈ gpFeasibleSet I_eq I_ineq := by
  simp only [gpLogFeasibleSet, gpFeasibleSet, Set.mem_ofPred_eq, isPosOrthant_exp, true_and]
  refine and_congr (forall₂_congr fun eq heqMem ↦ ?_) (forall₂_congr fun ineq hineqMem ↦ ?_)
  · have hpos : 0 < gpMonomial eq.1 eq.2 (fun i ↦ Real.exp (y i)) :=
      gpMonomial_pos (heq eq heqMem) eq.2 (isPosOrthant_exp y)
    rw [← log_gpMonomial_exp (heq eq heqMem) eq.2 y, Real.log_eq_zero]
    exact ⟨fun h ↦ (h.resolve_left hpos.ne').resolve_right (by linarith),
      fun h ↦ Or.inr (Or.inl h)⟩
  · have hpos : 0 < posynomial ineq.1 ineq.2.1 ineq.2.2 (fun i ↦ Real.exp (y i)) :=
      posynomial_pos (hineqS ineq hineqMem) (hineqC ineq hineqMem) ineq.2.2 (isPosOrthant_exp y)
    exact Real.log_nonpos_iff hpos.le

/-- A vector `x` lies in `gpFeasibleSet` if and only if `IsPosOrthant x` and
`(fun i ↦ Real.log (x i)) ∈ gpLogFeasibleSet`. -/
theorem mem_gpFeasibleSet_iff_log_mem_gpLogFeasibleSet
    {I_eq : Set (ℝ × (ι → ℝ))} (heq : ∀ eq ∈ I_eq, 0 < eq.1)
    {I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))}
    (hineqS : ∀ ineq ∈ I_ineq, ineq.1.Nonempty)
    (hineqC : ∀ ineq ∈ I_ineq, ∀ k ∈ ineq.1, 0 < ineq.2.1 k)
    (x : ι → ℝ) :
    x ∈ gpFeasibleSet I_eq I_ineq ↔
      IsPosOrthant x ∧ (fun i ↦ Real.log (x i)) ∈ gpLogFeasibleSet I_eq I_ineq := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    rw [mem_gpLogFeasibleSet_iff_exp_mem_gpFeasibleSet heq hineqS hineqC,
      exp_log_eq_of_isPosOrthant hx.1]
    exact hx
  · rintro ⟨hxPos, hxLog⟩
    rw [mem_gpLogFeasibleSet_iff_exp_mem_gpFeasibleSet heq hineqS hineqC,
      exp_log_eq_of_isPosOrthant hxPos] at hxLog
    exact hxLog

/-- The log-transformed GP feasible set `gpLogFeasibleSet` is convex in `ι → ℝ`. -/
theorem convex_gpLogFeasibleSet
    (I_eq : Set (ℝ × (ι → ℝ)))
    {I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))}
    (hineqS : ∀ ineq ∈ I_ineq, ineq.1.Nonempty)
    (hineqC : ∀ ineq ∈ I_ineq, ∀ k ∈ ineq.1, 0 < ineq.2.1 k) :
    Convex ℝ (gpLogFeasibleSet I_eq I_ineq) := by
  intro y₁ hy₁ y₂ hy₂ u v hu hv huv
  refine ⟨fun eq heqMem ↦ ?_, fun ineq hineqMem ↦ ?_⟩
  · have h1 := hy₁.1 eq heqMem
    have h2 := hy₂.1 eq heqMem
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct] at h1 h2 ⊢
    have hlin : ∑ i : ι, eq.2 i * (u * y₁ i + v * y₂ i) =
        u * (∑ i : ι, eq.2 i * y₁ i) + v * (∑ i : ι, eq.2 i * y₂ i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    calc
      Real.log eq.1 + (u * ∑ i : ι, eq.2 i * y₁ i + v * ∑ i : ι, eq.2 i * y₂ i)
        = u * (Real.log eq.1 + ∑ i : ι, eq.2 i * y₁ i) +
            v * (Real.log eq.1 + ∑ i : ι, eq.2 i * y₂ i) + (1 - (u + v)) * Real.log eq.1 := by
          ring
      _ = 0 := by rw [h1, h2, huv]; ring
  · have hconv := convexOn_univ_log_posynomial_exp
      (hineqS ineq hineqMem) (hineqC ineq hineqMem) ineq.2.2
    have hstep := hconv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) hu hv huv
    have h1 := hy₁.2 ineq hineqMem
    have h2 := hy₂.2 ineq hineqMem
    simp only [smul_eq_mul] at hstep
    exact hstep.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu h1)
      (mul_nonpos_of_nonneg_of_nonpos hv h2))

/-- The log-transformed GP feasible set `gpLogFeasibleSet` is closed in `ι → ℝ`. -/
theorem isClosed_gpLogFeasibleSet
    (I_eq : Set (ℝ × (ι → ℝ)))
    {I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))}
    (hineqS : ∀ ineq ∈ I_ineq, ineq.1.Nonempty)
    (hineqC : ∀ ineq ∈ I_ineq, ∀ k ∈ ineq.1, 0 < ineq.2.1 k) :
    IsClosed (gpLogFeasibleSet I_eq I_ineq) := by
  have heqSet :
      gpLogFeasibleSet I_eq I_ineq =
        (⋂ eq ∈ I_eq, {y : ι → ℝ | Real.log eq.1 + eq.2 ⬝ᵥ y = 0}) ∩
          (⋂ ineq ∈ I_ineq,
            {y : ι → ℝ |
              Real.log (posynomial ineq.1 ineq.2.1 ineq.2.2 (fun i ↦ Real.exp (y i))) ≤ 0}) := by
    ext y
    simp only [gpLogFeasibleSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [heqSet]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_biInter fun eq _ ↦ ?_
    have hcont : Continuous (fun y : ι → ℝ ↦ Real.log eq.1 + eq.2 ⬝ᵥ y) := by
      unfold dotProduct
      fun_prop
    exact isClosed_eq hcont continuous_const
  · refine isClosed_biInter fun ineq hineqMem ↦ ?_
    have hcont : Continuous
        (fun y : ι → ℝ ↦
          Real.log (posynomial ineq.1 ineq.2.1 ineq.2.2 (fun i ↦ Real.exp (y i)))) :=
      (contDiff_log_posynomial_exp (hineqS ineq hineqMem) (hineqC ineq hineqMem)
        ineq.2.2).continuous
    exact isClosed_le hcont continuous_const

/-- Global optimality equivalence between a standard-form Geometric Program and its
log-transformed convex program. -/
theorem gp_isMinOn_iff_log
    {s₀ : Finset κ₀} (hs₀ : s₀.Nonempty) {c₀ : κ₀ → ℝ} (hc₀ : ∀ k ∈ s₀, 0 < c₀ k)
    (a₀ : κ₀ → ι → ℝ)
    {I_eq : Set (ℝ × (ι → ℝ))} (heq : ∀ eq ∈ I_eq, 0 < eq.1)
    {I_ineq : Set (Finset κ_ineq × (κ_ineq → ℝ) × (κ_ineq → ι → ℝ))}
    (hineqS : ∀ ineq ∈ I_ineq, ineq.1.Nonempty)
    (hineqC : ∀ ineq ∈ I_ineq, ∀ k ∈ ineq.1, 0 < ineq.2.1 k)
    (yOpt : ι → ℝ) :
    IsMinOn (fun y ↦ Real.log (posynomial s₀ c₀ a₀ (fun i ↦ Real.exp (y i))))
        (gpLogFeasibleSet I_eq I_ineq) yOpt ↔
      IsMinOn (posynomial s₀ c₀ a₀) (gpFeasibleSet I_eq I_ineq) (fun i ↦ Real.exp (yOpt i)) := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor
  · intro hmin x hx
    rw [mem_gpFeasibleSet_iff_log_mem_gpLogFeasibleSet heq hineqS hineqC] at hx
    have hle := hmin (fun i ↦ Real.log (x i)) hx.2
    rw [exp_log_eq_of_isPosOrthant hx.1] at hle
    have hp1 : 0 < posynomial s₀ c₀ a₀ (fun i ↦ Real.exp (yOpt i)) :=
      posynomial_pos hs₀ hc₀ a₀ (isPosOrthant_exp yOpt)
    have hp2 : 0 < posynomial s₀ c₀ a₀ x := posynomial_pos hs₀ hc₀ a₀ hx.1
    exact (Real.log_le_log_iff hp1 hp2).mp hle
  · intro hmin y hy
    rw [mem_gpLogFeasibleSet_iff_exp_mem_gpFeasibleSet heq hineqS hineqC] at hy
    have hle := hmin (fun i ↦ Real.exp (y i)) hy
    have hp1 : 0 < posynomial s₀ c₀ a₀ (fun i ↦ Real.exp (yOpt i)) :=
      posynomial_pos hs₀ hc₀ a₀ (isPosOrthant_exp yOpt)
    have hp2 : 0 < posynomial s₀ c₀ a₀ (fun i ↦ Real.exp (y i)) :=
      posynomial_pos hs₀ hc₀ a₀ (isPosOrthant_exp y)
    exact (Real.log_le_log_iff hp1 hp2).mpr hle

/-- Difference-form Signomial Program feasible set on `IsPosOrthant`. -/
def spDiffFeasibleSet {κ₁ κ₂ : Type*}
    (I_eq : Set ((Finset κ₁ × (κ₁ → ℝ) × (κ₁ → ι → ℝ)) ×
      (Finset κ₂ × (κ₂ → ℝ) × (κ₂ → ι → ℝ))))
    (I_ineq : Set ((Finset κ₁ × (κ₁ → ℝ) × (κ₁ → ι → ℝ)) ×
      (Finset κ₂ × (κ₂ → ℝ) × (κ₂ → ι → ℝ)))) : Set (ι → ℝ) :=
  {x | IsPosOrthant x ∧
    (∀ eq ∈ I_eq, signomial eq.1.1 eq.1.2.1 eq.1.2.2 eq.2.1 eq.2.2.1 eq.2.2.2 x = 0) ∧
    (∀ ineq ∈ I_ineq,
      signomial ineq.1.1 ineq.1.2.1 ineq.1.2.2 ineq.2.1 ineq.2.2.1 ineq.2.2.2 x ≤ 0)}

/-- Posynomial-ratio Signomial Program feasible set on `IsPosOrthant`. -/
def spRatioFeasibleSet {κ₁ κ₂ : Type*}
    (I_eq : Set ((Finset κ₁ × (κ₁ → ℝ) × (κ₁ → ι → ℝ)) ×
      (Finset κ₂ × (κ₂ → ℝ) × (κ₂ → ι → ℝ))))
    (I_ineq : Set ((Finset κ₁ × (κ₁ → ℝ) × (κ₁ → ι → ℝ)) ×
      (Finset κ₂ × (κ₂ → ℝ) × (κ₂ → ι → ℝ)))) : Set (ι → ℝ) :=
  {x | IsPosOrthant x ∧
    (∀ eq ∈ I_eq,
      posynomial eq.1.1 eq.1.2.1 eq.1.2.2 x / posynomial eq.2.1 eq.2.2.1 eq.2.2.2 x = 1) ∧
    (∀ ineq ∈ I_ineq,
      posynomial ineq.1.1 ineq.1.2.1 ineq.1.2.2 x /
        posynomial ineq.2.1 ineq.2.2.1 ineq.2.2.2 x ≤ 1)}

/-- Exact feasible-set equivalence between difference-form and posynomial-ratio Signomial
Programs. -/
theorem spDiffFeasibleSet_eq_spRatioFeasibleSet {κ₁ κ₂ : Type*}
    {I_eq : Set ((Finset κ₁ × (κ₁ → ℝ) × (κ₁ → ι → ℝ)) ×
      (Finset κ₂ × (κ₂ → ℝ) × (κ₂ → ι → ℝ)))}
    (heqS : ∀ eq ∈ I_eq, eq.2.1.Nonempty)
    (heqD : ∀ eq ∈ I_eq, ∀ m ∈ eq.2.1, 0 < eq.2.2.1 m)
    {I_ineq : Set ((Finset κ₁ × (κ₁ → ℝ) × (κ₁ → ι → ℝ)) ×
      (Finset κ₂ × (κ₂ → ℝ) × (κ₂ → ι → ℝ)))}
    (hineqS : ∀ ineq ∈ I_ineq, ineq.2.1.Nonempty)
    (hineqD : ∀ ineq ∈ I_ineq, ∀ m ∈ ineq.2.1, 0 < ineq.2.2.1 m) :
    spDiffFeasibleSet I_eq I_ineq = spRatioFeasibleSet I_eq I_ineq := by
  ext x
  simp only [spDiffFeasibleSet, spRatioFeasibleSet, Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ and_congr ?_ ?_
  · exact forall₂_congr fun eq heqMem ↦
      signomial_eq_zero_iff_div_eq_one (heqS eq heqMem) (heqD eq heqMem) _ _ _ _ hx
  · exact forall₂_congr fun ineq hineqMem ↦
      signomial_le_zero_iff_div_le_one (hineqS ineq hineqMem) (hineqD ineq hineqMem) _ _ _ _ hx

end Programs

/-! ### Geometric monomial condensation and SDMA posynomial-ratio realization -/

section CondensationAndSDMA

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι]

/-- Softmax condensation weight $\theta_p = m_p(x^{(0)}) / n(x^{(0)})$ for monomial condensation
of a posynomial around $x^{(0)}$. -/
noncomputable def condenseWeight (s : Finset κ) (d : κ → ℝ) (g : κ → ι → ℝ)
    (x₀ : ι → ℝ) (p : κ) : ℝ :=
  gpMonomial (d p) (g p) x₀ / posynomial s d g x₀

/-- Condensed monomial approximation $\hat{n}(x; x^{(0)}) = \prod_{p \in s}
(m_p(x) / \theta_p)^{\theta_p}$ of a posynomial around $x^{(0)}$. -/
noncomputable def condensedMonomial (s : Finset κ) (d : κ → ℝ) (g : κ → ι → ℝ)
    (x₀ x : ι → ℝ) : ℝ :=
  ∏ p ∈ s, (gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) ^ (condenseWeight s d g x₀ p)

/-- Every condensation weight $\theta_p$ is strictly positive on `IsPosOrthant`. -/
theorem condenseWeight_pos {s : Finset κ} (hs : s.Nonempty) {d : κ → ℝ} (hd : ∀ p ∈ s, 0 < d p)
    (g : κ → ι → ℝ) {x₀ : ι → ℝ} (hx₀ : IsPosOrthant x₀) {p : κ} (hp : p ∈ s) :
    0 < condenseWeight s d g x₀ p :=
  div_pos (gpMonomial_pos (hd p hp) (g p) hx₀) (posynomial_pos hs hd g hx₀)

/-- Condensation weights sum to `1` over `s`. -/
theorem sum_condenseWeight_eq_one {s : Finset κ} (hs : s.Nonempty) {d : κ → ℝ}
    (hd : ∀ p ∈ s, 0 < d p) (g : κ → ι → ℝ) {x₀ : ι → ℝ} (hx₀ : IsPosOrthant x₀) :
    ∑ p ∈ s, condenseWeight s d g x₀ p = 1 := by
  simp only [condenseWeight, ← Finset.sum_div, ← posynomial_def]
  exact div_self (posynomial_pos hs hd g hx₀).ne'

/-- Explicit monomial formula for `condensedMonomial` on `IsPosOrthant`. -/
theorem condensedMonomial_eq_gpMonomial {s : Finset κ} (hs : s.Nonempty) {d : κ → ℝ}
    (hd : ∀ p ∈ s, 0 < d p) (g : κ → ι → ℝ) {x₀ x : ι → ℝ}
    (hx₀ : IsPosOrthant x₀) (hx : IsPosOrthant x) :
    condensedMonomial s d g x₀ x =
      gpMonomial
        (∏ p ∈ s, (d p / condenseWeight s d g x₀ p) ^ (condenseWeight s d g x₀ p))
        (fun i ↦ ∑ p ∈ s, condenseWeight s d g x₀ p * g p i) x := by
  simp only [condensedMonomial, gpMonomial_def]
  have hterm :
      ∀ p ∈ s,
        ((d p * ∏ i : ι, (x i) ^ (g p i)) / condenseWeight s d g x₀ p) ^
            (condenseWeight s d g x₀ p) =
          (d p / condenseWeight s d g x₀ p) ^ (condenseWeight s d g x₀ p) *
            ∏ i : ι, (x i) ^ (condenseWeight s d g x₀ p * g p i) := by
    intro p hp
    have hθ : 0 < condenseWeight s d g x₀ p := condenseWeight_pos hs hd g hx₀ hp
    have hdiv :
        (d p * ∏ i : ι, (x i) ^ (g p i)) / condenseWeight s d g x₀ p =
          (d p / condenseWeight s d g x₀ p) * ∏ i : ι, (x i) ^ (g p i) := by ring
    rw [hdiv, Real.mul_rpow (div_pos (hd p hp) hθ).le
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i).le _),
      ← Real.finsetProd_rpow Finset.univ (fun i ↦ (x i) ^ (g p i))
        (fun i _ ↦ Real.rpow_nonneg (hx i).le _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hx i).le, mul_comm (g p i) (condenseWeight s d g x₀ p)]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_sum_of_pos (hx i)]

/-- Exact tangency of the condensed monomial at the expansion point $x^{(0)}$. -/
theorem condensedMonomial_self {s : Finset κ} (hs : s.Nonempty) {d : κ → ℝ}
    (hd : ∀ p ∈ s, 0 < d p) (g : κ → ι → ℝ) {x₀ : ι → ℝ} (hx₀ : IsPosOrthant x₀) :
    condensedMonomial s d g x₀ x₀ = posynomial s d g x₀ := by
  have hn₀ : 0 < posynomial s d g x₀ := posynomial_pos hs hd g hx₀
  have hterm :
      ∀ p ∈ s,
        (gpMonomial (d p) (g p) x₀ / condenseWeight s d g x₀ p) ^ (condenseWeight s d g x₀ p) =
          (posynomial s d g x₀) ^ (condenseWeight s d g x₀ p) := by
    intro p hp
    have hm : 0 < gpMonomial (d p) (g p) x₀ := gpMonomial_pos (hd p hp) (g p) hx₀
    simp only [condenseWeight, div_div_eq_mul_div, mul_div_cancel_left₀ _ hm.ne']
  rw [condensedMonomial, Finset.prod_congr rfl hterm, ← Real.rpow_sum_of_pos hn₀,
    sum_condenseWeight_eq_one hs hd g hx₀, Real.rpow_one]

/-- Global lower bound $\hat{n}(x; x^{(0)}) \le n(x)$ on `IsPosOrthant` (weighted AM--GM /
Jensen inequality). -/
theorem condensedMonomial_le_posynomial {s : Finset κ} (hs : s.Nonempty) {d : κ → ℝ}
    (hd : ∀ p ∈ s, 0 < d p) (g : κ → ι → ℝ) {x₀ x : ι → ℝ}
    (hx₀ : IsPosOrthant x₀) (hx : IsPosOrthant x) :
    condensedMonomial s d g x₀ x ≤ posynomial s d g x := by
  have hnx : 0 < posynomial s d g x := posynomial_pos hs hd g hx
  have huPos : ∀ p ∈ s, 0 < gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p :=
    fun p hp ↦ div_pos (gpMonomial_pos (hd p hp) (g p) hx) (condenseWeight_pos hs hd g hx₀ hp)
  have hlogSum :
      ∑ p ∈ s, condenseWeight s d g x₀ p *
          Real.log (gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) ≤
        Real.log (posynomial s d g x) := by
    have hstep :
        ∑ p ∈ s, condenseWeight s d g x₀ p *
            Real.log ((gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) /
              posynomial s d g x) ≤
          ∑ p ∈ s, condenseWeight s d g x₀ p *
            ((gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) /
              posynomial s d g x - 1) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hθ := condenseWeight_pos hs hd g hx₀ hp
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (huPos p hp) hnx)) hθ.le
    have hrhs :
        (∑ p ∈ s, condenseWeight s d g x₀ p *
            ((gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) /
              posynomial s d g x - 1)) = 0 := by
      have htermRhs :
          ∀ p ∈ s,
            condenseWeight s d g x₀ p *
                ((gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) /
                  posynomial s d g x - 1) =
              gpMonomial (d p) (g p) x / posynomial s d g x - condenseWeight s d g x₀ p := by
        intro p hp
        have hθ := condenseWeight_pos hs hd g hx₀ hp
        field_simp [hθ.ne', hnx.ne']
      rw [Finset.sum_congr rfl htermRhs, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← posynomial_def, div_self hnx.ne', sum_condenseWeight_eq_one hs hd g hx₀, sub_self]
    have hlhs :
        (∑ p ∈ s, condenseWeight s d g x₀ p *
            Real.log ((gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) /
              posynomial s d g x)) =
          (∑ p ∈ s, condenseWeight s d g x₀ p *
              Real.log (gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p)) -
            Real.log (posynomial s d g x) := by
      have htermLhs :
          ∀ p ∈ s,
            condenseWeight s d g x₀ p *
                Real.log ((gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) /
                  posynomial s d g x) =
              condenseWeight s d g x₀ p *
                  Real.log (gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p) -
                condenseWeight s d g x₀ p * Real.log (posynomial s d g x) := by
        intro p hp
        rw [Real.log_div (huPos p hp).ne' hnx.ne', mul_sub]
      rw [Finset.sum_congr rfl htermLhs, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_condenseWeight_eq_one hs hd g hx₀, one_mul]
    linarith
  have hexp := Real.exp_le_exp.mpr hlogSum
  rw [Real.exp_log hnx, Real.exp_sum] at hexp
  have hprodEq :
      (∏ p ∈ s, Real.exp (condenseWeight s d g x₀ p *
          Real.log (gpMonomial (d p) (g p) x / condenseWeight s d g x₀ p))) =
        condensedMonomial s d g x₀ x := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (huPos p hp)]
  rwa [hprodEq] at hexp

/-- Conservative GP feasibility under monomial condensation: $q(x)/\hat{n}(x; x^{(0)}) \le 1$
implies $q(x)/n(x) \le 1$ on `IsPosOrthant`. -/
theorem posynomial_div_condensedMonomial_le_one_imp
    {s₁ : Finset κ₁} (hs₁ : s₁.Nonempty) {c : κ₁ → ℝ} (hc : ∀ k ∈ s₁, 0 < c k) (a : κ₁ → ι → ℝ)
    {s₂ : Finset κ₂} (hs₂ : s₂.Nonempty) {d : κ₂ → ℝ} (hd : ∀ p ∈ s₂, 0 < d p) (g : κ₂ → ι → ℝ)
    {x₀ x : ι → ℝ} (hx₀ : IsPosOrthant x₀) (hx : IsPosOrthant x)
    (hgp : posynomial s₁ c a x / condensedMonomial s₂ d g x₀ x ≤ 1) :
    posynomial s₁ c a x / posynomial s₂ d g x ≤ 1 := by
  have hq : 0 ≤ posynomial s₁ c a x := (posynomial_pos hs₁ hc a hx).le
  have hcondPos : 0 < condensedMonomial s₂ d g x₀ x := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact Real.rpow_pos_of_pos
      (div_pos (gpMonomial_pos (hd p hp) (g p) hx) (condenseWeight_pos hs₂ hd g hx₀ hp)) _
  exact (div_le_div_of_nonneg_left hq hcondPos
    (condensedMonomial_le_posynomial hs₂ hd g hx₀ hx)).trans hgp

/-- Inverse log--log transformation of `sdmaEnvelope` as a fractional ratio of posynomial
powers on `IsPosOrthant`. -/
theorem exp_sdmaEnvelope_log_eq_div_rpow
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {s₁ : Finset κ₁} {s₂ : Finset κ₂} (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ)
    {u : ι → ℝ} (hu : IsPosOrthant u) :
    Real.exp (sdmaEnvelope α s₁ b a β s₂ h g (fun i ↦ Real.log (u i))) =
      (posynomial s₁ (fun k ↦ Real.exp (α * b k)) (fun k i ↦ α * a k i) u) ^ (1 / α) /
        (posynomial s₂ (fun m ↦ Real.exp (β * h m)) (fun m i ↦ β * g m i) u) ^ (1 / β) := by
  have hpos1 : 0 < posynomial s₁ (fun k ↦ Real.exp (α * b k)) (fun k i ↦ α * a k i) u :=
    posynomial_pos hs₁ (fun k _ ↦ Real.exp_pos _) _ hu
  have hpos2 : 0 < posynomial s₂ (fun m ↦ Real.exp (β * h m)) (fun m i ↦ β * g m i) u :=
    posynomial_pos hs₂ (fun m _ ↦ Real.exp_pos _) _ hu
  have hp1 :
      posynomial s₁ (fun k ↦ Real.exp (α * b k)) (fun k i ↦ α * a k i) u =
        Real.exp (α * smaEnvelope α s₁ b a (fun i ↦ Real.log (u i))) := by
    rw [exp_mul_smaEnvelope hs₁ hα b a (fun i ↦ Real.log (u i)), posynomial_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmon := gpMonomial_exp (Real.exp_pos (α * b k)) (fun i ↦ α * a k i)
      (fun i ↦ Real.log (u i))
    rw [exp_log_eq_of_isPosOrthant hu, Real.log_exp] at hmon
    rw [hmon]
    congr 1
    simp only [dotProduct, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hp2 :
      posynomial s₂ (fun m ↦ Real.exp (β * h m)) (fun m i ↦ β * g m i) u =
        Real.exp (β * smaEnvelope β s₂ h g (fun i ↦ Real.log (u i))) := by
    rw [exp_mul_smaEnvelope hs₂ hβ h g (fun i ↦ Real.log (u i)), posynomial_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmon := gpMonomial_exp (Real.exp_pos (β * h m)) (fun i ↦ β * g m i)
      (fun i ↦ Real.log (u i))
    rw [exp_log_eq_of_isPosOrthant hu, Real.log_exp] at hmon
    rw [hmon]
    congr 1
    simp only [dotProduct, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hp1, hp2, ← Real.exp_mul, ← Real.exp_mul, mul_one_div, mul_div_cancel_left₀ _ hα,
    mul_one_div, mul_div_cancel_left₀ _ hβ, ← Real.exp_sub, sdmaEnvelope_def]

/-- Logarithmic form of `exp_sdmaEnvelope_log_eq_div_rpow` on `IsPosOrthant`. -/
theorem sdmaEnvelope_log_eq_log_div_rpow
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {s₁ : Finset κ₁} {s₂ : Finset κ₂} (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (b : κ₁ → ℝ) (a : κ₁ → ι → ℝ) (h : κ₂ → ℝ) (g : κ₂ → ι → ℝ)
    {u : ι → ℝ} (hu : IsPosOrthant u) :
    sdmaEnvelope α s₁ b a β s₂ h g (fun i ↦ Real.log (u i)) =
      Real.log
        ((posynomial s₁ (fun k ↦ Real.exp (α * b k)) (fun k i ↦ α * a k i) u) ^ (1 / α) /
          (posynomial s₂ (fun m ↦ Real.exp (β * h m)) (fun m i ↦ β * g m i) u) ^ (1 / β)) := by
  rw [← exp_sdmaEnvelope_log_eq_div_rpow hα hβ hs₁ hs₂ b a h g hu, Real.log_exp]

end CondensationAndSDMA

end Optimization
