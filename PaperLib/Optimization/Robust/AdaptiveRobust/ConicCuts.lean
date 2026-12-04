module

public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Second-Order Cone Tangential Linear Cuts and Cosine Parallel Filtering

This module develops tangential linear outer-approximation cuts for Lorentz second-order cones and
Jabr rotated second-order cones over arbitrary real inner product spaces, together with
normal-vector cosine $\varepsilon$-non-parallel cut filtering and its finite spherical packing bound
in finite-dimensional Hilbert spaces:

1. **Lorentz SOC and Jabr rotated-SOC tangential linear cuts**:
   `PaperLib.Optimization.SatisfiesSocLinearCut` over any real inner product space `E`, alongside
   the Jabr rotated-SOC Euclidean norm `PaperLib.Optimization.jabrRotatedNorm`, rotated feasibility
   predicate `PaperLib.Optimization.IsJabrRotatedFeasible`, and tangential cut predicate
   `PaperLib.Optimization.SatisfiesRotatedSocLinearCut` on `ℝ⁴`.
2. **Outer validity, polyhedral intersection exactness, and strict self-separation**:
   universal Cauchy–Schwarz validity over `ProperCone.secondOrderCone E`, exact intersection over
   all nonzero cut generators (with automatic nonnegativity `0 ≤ t` when `[Nontrivial E]`), strict
   self-separation of infeasible points, equivalence between the hyperbolic inequality
   `u ^ 2 + v ^ 2 ≤ c₁ * c₂` and `PaperLib.Optimization.IsJabrRotatedFeasible`, and rotated-SOC
   validity and strict self-separation via Euclidean embedding into `EuclideanSpace ℝ (Fin 3)`.
3. **Cosine $\varepsilon$-non-parallel normal filtering and finite cut-pool packing**:
   `PaperLib.Optimization.IsEpsNonParallel` and `PaperLib.Optimization.IsPairwiseEpsNonParallel`,
   symmetry and positive ray scaling invariance, the unit-sphere chordal lower bound
   `2 * ε ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2`, and finiteness of every pairwise
   $\varepsilon$-non-parallel subset of `H \ {0}` in a finite-dimensional real inner product space
   `H` (`PaperLib.Optimization.finite_of_isPairwiseEpsNonParallel`).
4. **Non-vacuity and sharpness benchmarks**:
   pairwise `1`-non-parallelism of the standard orthonormal basis in `EuclideanSpace ℝ (Fin d)`,
   parameter-regime sharpness at `ε = 0` and `2 < ε`, and concrete Jabr rotated-SOC feasibility,
   separation, and `0 ≤ c₁ + c₂` boundary witnesses.

## Main declarations

- `PaperLib.Optimization.SatisfiesSocLinearCut`, `PaperLib.Optimization.jabrRotatedNorm`,
  `PaperLib.Optimization.IsJabrRotatedFeasible`,
  `PaperLib.Optimization.SatisfiesRotatedSocLinearCut`,
  `PaperLib.Optimization.satisfiesRotatedSocLinearCut_iff_sub_nonpos`.
- `PaperLib.Optimization.satisfiesSocLinearCut_of_norm_le`,
  `PaperLib.Optimization.satisfiesSocLinearCut_of_mem_secondOrderCone`,
  `PaperLib.Optimization.norm_le_iff_forall_ne_zero_satisfiesSocLinearCut`,
  `PaperLib.Optimization.nonneg_and_norm_le_of_forall_ne_zero_satisfiesSocLinearCut`,
  `PaperLib.Optimization.ne_zero_and_not_satisfiesSocLinearCut_self`.
- `PaperLib.Optimization.sq_add_sq_le_mul_iff_two_sq`,
  `PaperLib.Optimization.sq_add_sq_le_mul_iff_isJabrRotatedFeasible`,
  `PaperLib.Optimization.sq_add_sq_le_mul_iff_isJabrRotatedFeasible_of_nonneg`,
  `PaperLib.Optimization.IsJabrRotatedFeasible.satisfiesRotatedSocLinearCut`,
  `PaperLib.Optimization.pos_and_not_satisfiesRotatedSocLinearCut_self`.
- `PaperLib.Optimization.IsEpsNonParallel`, `PaperLib.Optimization.IsPairwiseEpsNonParallel`,
  `PaperLib.Optimization.IsEpsNonParallel.symm`, `PaperLib.Optimization.isEpsNonParallel_comm`,
  `PaperLib.Optimization.isEpsNonParallel_smul_iff`,
  `PaperLib.Optimization.two_mul_le_norm_unit_sub_sq_of_isEpsNonParallel`,
  `PaperLib.Optimization.sqrt_two_mul_le_norm_unit_sub_of_isEpsNonParallel`,
  `PaperLib.Optimization.unit_ne_of_isEpsNonParallel`,
  `PaperLib.Optimization.finite_of_isPairwiseEpsNonParallel`.
- `PaperLib.Optimization.single_one_ne_zero`, `PaperLib.Optimization.isEpsNonParallel_one_single`,
  `PaperLib.Optimization.isPairwiseEpsNonParallel_one_range_single`,
  `PaperLib.Optimization.isEpsNonParallel_zero`,
  `PaperLib.Optimization.isPairwiseEpsNonParallel_zero`,
  `PaperLib.Optimization.not_isEpsNonParallel_of_two_lt`,
  `PaperLib.Optimization.isJabrRotatedFeasible_three_four_five`,
  `PaperLib.Optimization.not_satisfiesRotatedSocLinearCut_three_four_two`,
  `PaperLib.Optimization.exists_sq_add_sq_le_mul_and_not_isJabrRotatedFeasible`.
-/

public section

namespace PaperLib.Optimization

/-! ### Lorentz SOC tangential linear cuts -/

section SocLinearCuts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(t, x) ∈ ℝ × E` satisfies the *Lorentz SOC tangential linear cut* generated at
`x₀ : E` if `inner ℝ x₀ x ≤ ‖x₀‖ * t`. -/
def SatisfiesSocLinearCut (x₀ : E) (t : ℝ) (x : E) : Prop :=
  inner ℝ x₀ x ≤ ‖x₀‖ * t

/-- Definitional proposition equality for `PaperLib.Optimization.SatisfiesSocLinearCut`. -/
lemma satisfiesSocLinearCut_def (x₀ : E) (t : ℝ) (x : E) :
    SatisfiesSocLinearCut x₀ t x = (inner ℝ x₀ x ≤ ‖x₀‖ * t) := by
  unfold SatisfiesSocLinearCut; rfl

/-- Characterization of `PaperLib.Optimization.SatisfiesSocLinearCut`:
`inner ℝ x₀ x ≤ ‖x₀‖ * t`. -/
@[simp, grind =] lemma satisfiesSocLinearCut_iff {x₀ : E} {t : ℝ} {x : E} :
    SatisfiesSocLinearCut x₀ t x ↔ inner ℝ x₀ x ≤ ‖x₀‖ * t := .rfl

/-- **Universal Lorentz outer validity**: if `‖x‖ ≤ t`, then `(t, x)` satisfies the Lorentz SOC
tangential linear cut at every reference vector `x₀ : E`. -/
theorem satisfiesSocLinearCut_of_norm_le {x₀ : E} {t : ℝ} {x : E} (hx : ‖x‖ ≤ t) :
    SatisfiesSocLinearCut x₀ t x := by
  rw [satisfiesSocLinearCut_iff]
  exact (real_inner_le_norm x₀ x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg x₀))

/-- Every element `z` of `ProperCone.secondOrderCone E` satisfies the Lorentz SOC tangential linear
cut `(z.fst, z.snd)` at every reference vector `x₀ : E`. -/
theorem satisfiesSocLinearCut_of_mem_secondOrderCone {x₀ : E} {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ ProperCone.secondOrderCone E) :
    SatisfiesSocLinearCut x₀ z.fst z.snd :=
  satisfiesSocLinearCut_of_norm_le (ProperCone.mem_secondOrderCone_iff.mp hz)

/-- **Exact polyhedral intersection of Lorentz SOC linear cuts**: for `0 ≤ t` and any `x : E`,
`‖x‖ ≤ t` holds if and only if `(t, x)` satisfies the tangential linear cut at every nonzero
`x₀ : E`. -/
theorem norm_le_iff_forall_ne_zero_satisfiesSocLinearCut {t : ℝ} {x : E} (ht : 0 ≤ t) :
    ‖x‖ ≤ t ↔ ∀ x₀ : E, x₀ ≠ 0 → SatisfiesSocLinearCut x₀ t x := by
  refine ⟨fun hx _ _ ↦ satisfiesSocLinearCut_of_norm_le hx, fun h ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa only [norm_zero] using ht
  · have hcut := satisfiesSocLinearCut_iff.mp (h x hx0)
    rw [real_inner_self_eq_norm_sq, sq] at hcut
    exact le_of_mul_le_mul_left hcut (norm_pos_iff.mpr hx0)

/-- Over any nontrivial real inner product space `E`, satisfying the Lorentz SOC tangential linear
cut at every nonzero `x₀ : E` automatically forces `0 ≤ t` as well as `‖x‖ ≤ t`. -/
theorem nonneg_and_norm_le_of_forall_ne_zero_satisfiesSocLinearCut [Nontrivial E] {t : ℝ} {x : E}
    (h : ∀ x₀ : E, x₀ ≠ 0 → SatisfiesSocLinearCut x₀ t x) :
    0 ≤ t ∧ ‖x‖ ≤ t := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have h₁ : inner ℝ e x ≤ ‖e‖ * t := satisfiesSocLinearCut_iff.mp (h e he)
  have h₂ : inner ℝ (-e) x ≤ ‖-e‖ * t := satisfiesSocLinearCut_iff.mp (h (-e) (neg_ne_zero.mpr he))
  rw [inner_neg_left, norm_neg] at h₂
  have ht : 0 ≤ t := by nlinarith
  exact ⟨ht, (norm_le_iff_forall_ne_zero_satisfiesSocLinearCut ht).mpr h⟩

/-- **Strict Lorentz self-separation**: if `0 ≤ t₀` and `t₀ < ‖x₀‖`, then `x₀ ≠ 0` and `(t₀, x₀)`
strictly violates its own tangential linear cut (`‖x₀‖ * t₀ < inner ℝ x₀ x₀`). -/
theorem ne_zero_and_not_satisfiesSocLinearCut_self {t₀ : ℝ} {x₀ : E}
    (ht₀ : 0 ≤ t₀) (hviol : t₀ < ‖x₀‖) :
    x₀ ≠ 0 ∧ ‖x₀‖ * t₀ < inner ℝ x₀ x₀ ∧ ¬ SatisfiesSocLinearCut x₀ t₀ x₀ := by
  have hpos : 0 < ‖x₀‖ := ht₀.trans_lt hviol
  have hlt : ‖x₀‖ * t₀ < inner ℝ x₀ x₀ := by
    rw [real_inner_self_eq_norm_sq, sq]
    exact mul_lt_mul_of_pos_left hviol hpos
  exact ⟨norm_pos_iff.mp hpos, hlt, by rw [satisfiesSocLinearCut_iff]; exact not_le_of_gt hlt⟩

end SocLinearCuts

/-! ### Jabr rotated-SOC norm, hyperbolic–conic equivalence, and tangential linear cuts -/

section JabrRotatedSocCuts

/-- The *Jabr rotated-SOC Euclidean norm* `√((2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2)` of
`(u, v, c₁, c₂) ∈ ℝ⁴`. -/
noncomputable def jabrRotatedNorm (u v c₁ c₂ : ℝ) : ℝ :=
  Real.sqrt ((2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2)

/-- Definitional function equality for `PaperLib.Optimization.jabrRotatedNorm`. -/
lemma jabrRotatedNorm_def :
    jabrRotatedNorm = fun u v c₁ c₂ ↦ Real.sqrt ((2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2) := by
  funext u v c₁ c₂; unfold jabrRotatedNorm; rfl

/-- Evaluation formula for `PaperLib.Optimization.jabrRotatedNorm`. -/
@[simp, grind =] lemma jabrRotatedNorm_apply (u v c₁ c₂ : ℝ) :
    jabrRotatedNorm u v c₁ c₂ = Real.sqrt ((2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2) := by
  unfold jabrRotatedNorm; rfl

/-- `PaperLib.Optimization.jabrRotatedNorm` is nonnegative everywhere on `ℝ⁴`. -/
theorem jabrRotatedNorm_nonneg (u v c₁ c₂ : ℝ) : 0 ≤ jabrRotatedNorm u v c₁ c₂ :=
  Real.sqrt_nonneg _

/-- Squared value of `PaperLib.Optimization.jabrRotatedNorm`. -/
theorem jabrRotatedNorm_sq (u v c₁ c₂ : ℝ) :
    jabrRotatedNorm u v c₁ c₂ ^ 2 = (2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- A quadruple `(u, v, c₁, c₂) ∈ ℝ⁴` is *Jabr rotated-SOC feasible* if
`jabrRotatedNorm u v c₁ c₂ ≤ c₁ + c₂`. -/
def IsJabrRotatedFeasible (u v c₁ c₂ : ℝ) : Prop :=
  jabrRotatedNorm u v c₁ c₂ ≤ c₁ + c₂

/-- Definitional proposition equality for `PaperLib.Optimization.IsJabrRotatedFeasible`. -/
lemma isJabrRotatedFeasible_def (u v c₁ c₂ : ℝ) :
    IsJabrRotatedFeasible u v c₁ c₂ = (jabrRotatedNorm u v c₁ c₂ ≤ c₁ + c₂) := by
  unfold IsJabrRotatedFeasible; rfl

/-- Characterization of `PaperLib.Optimization.IsJabrRotatedFeasible`. -/
@[simp, grind =] lemma isJabrRotatedFeasible_iff {u v c₁ c₂ : ℝ} :
    IsJabrRotatedFeasible u v c₁ c₂ ↔ jabrRotatedNorm u v c₁ c₂ ≤ c₁ + c₂ := .rfl

/-- A point `(u, v, c₁, c₂) ∈ ℝ⁴` satisfies the *rotated-SOC tangential linear cut* at reference
point `(ubar, vbar, c₁bar, c₂bar) ∈ ℝ⁴` if
`4 * ubar * u + 4 * vbar * v + (c₁bar - c₂bar) * (c₁ - c₂) ≤
  jabrRotatedNorm ubar vbar c₁bar c₂bar * (c₁ + c₂)`. -/
def SatisfiesRotatedSocLinearCut (ubar vbar c₁bar c₂bar u v c₁ c₂ : ℝ) : Prop :=
  4 * ubar * u + 4 * vbar * v + (c₁bar - c₂bar) * (c₁ - c₂) ≤
    jabrRotatedNorm ubar vbar c₁bar c₂bar * (c₁ + c₂)

/-- Definitional proposition equality for `PaperLib.Optimization.SatisfiesRotatedSocLinearCut`. -/
lemma satisfiesRotatedSocLinearCut_def (ubar vbar c₁bar c₂bar u v c₁ c₂ : ℝ) :
    SatisfiesRotatedSocLinearCut ubar vbar c₁bar c₂bar u v c₁ c₂ =
      (4 * ubar * u + 4 * vbar * v + (c₁bar - c₂bar) * (c₁ - c₂) ≤
        jabrRotatedNorm ubar vbar c₁bar c₂bar * (c₁ + c₂)) := by
  unfold SatisfiesRotatedSocLinearCut; rfl

/-- Characterization of `PaperLib.Optimization.SatisfiesRotatedSocLinearCut`. -/
@[simp, grind =] lemma satisfiesRotatedSocLinearCut_iff
    {ubar vbar c₁bar c₂bar u v c₁ c₂ : ℝ} :
    SatisfiesRotatedSocLinearCut ubar vbar c₁bar c₂bar u v c₁ c₂ ↔
      4 * ubar * u + 4 * vbar * v + (c₁bar - c₂bar) * (c₁ - c₂) ≤
        jabrRotatedNorm ubar vbar c₁bar c₂bar * (c₁ + c₂) := .rfl

/-- Homogeneous linear-form rearrangement of `PaperLib.Optimization.SatisfiesRotatedSocLinearCut`
collecting the coefficients of `u`, `v`, `c₁`, and `c₂`. -/
theorem satisfiesRotatedSocLinearCut_iff_sub_nonpos
    {ubar vbar c₁bar c₂bar u v c₁ c₂ : ℝ} :
    SatisfiesRotatedSocLinearCut ubar vbar c₁bar c₂bar u v c₁ c₂ ↔
      4 * ubar * u + 4 * vbar * v +
        (c₁bar - c₂bar - jabrRotatedNorm ubar vbar c₁bar c₂bar) * c₁ -
        (c₁bar - c₂bar + jabrRotatedNorm ubar vbar c₁bar c₂bar) * c₂ ≤ 0 := by
  rw [satisfiesRotatedSocLinearCut_iff]
  constructor <;> intro h <;> linarith

/-- Unconditional polynomial equivalence between the hyperbolic inequality `u ^ 2 + v ^ 2 ≤ c₁ * c₂`
and the squared rotated-SOC inequality
`(2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2 ≤ (c₁ + c₂) ^ 2`. -/
theorem sq_add_sq_le_mul_iff_two_sq {u v c₁ c₂ : ℝ} :
    u ^ 2 + v ^ 2 ≤ c₁ * c₂ ↔
      (2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2 ≤ (c₁ + c₂) ^ 2 := by
  have hid :
      (c₁ + c₂) ^ 2 - ((2 * u) ^ 2 + (2 * v) ^ 2 + (c₁ - c₂) ^ 2) =
        4 * (c₁ * c₂ - u ^ 2 - v ^ 2) := by ring
  constructor <;> intro h <;> linarith [hid]

/-- **Jabr hyperbolic–conic equivalence**: when `0 ≤ c₁ + c₂`, the quadratic constraint
`u ^ 2 + v ^ 2 ≤ c₁ * c₂` holds if and only if `(u, v, c₁, c₂)` is Jabr rotated-SOC feasible. -/
theorem sq_add_sq_le_mul_iff_isJabrRotatedFeasible {u v c₁ c₂ : ℝ} (hc : 0 ≤ c₁ + c₂) :
    u ^ 2 + v ^ 2 ≤ c₁ * c₂ ↔ IsJabrRotatedFeasible u v c₁ c₂ := by
  rw [sq_add_sq_le_mul_iff_two_sq, isJabrRotatedFeasible_iff, ← jabrRotatedNorm_sq,
    sq_le_sq₀ (jabrRotatedNorm_nonneg u v c₁ c₂) hc]

/-- Specialization of `PaperLib.Optimization.sq_add_sq_le_mul_iff_isJabrRotatedFeasible` when
`0 ≤ c₁` and `0 ≤ c₂`. -/
theorem sq_add_sq_le_mul_iff_isJabrRotatedFeasible_of_nonneg {u v c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    u ^ 2 + v ^ 2 ≤ c₁ * c₂ ↔ IsJabrRotatedFeasible u v c₁ c₂ :=
  sq_add_sq_le_mul_iff_isJabrRotatedFeasible (add_nonneg hc₁ hc₂)

private noncomputable def jabrEmbed (u v c₁ c₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * u, 2 * v, c₁ - c₂]

private lemma norm_jabrEmbed (u v c₁ c₂ : ℝ) :
    ‖jabrEmbed u v c₁ c₂‖ = jabrRotatedNorm u v c₁ c₂ := by
  rw [jabrEmbed, PiLp.norm_eq_of_L2, jabrRotatedNorm_apply]
  congr 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.norm_eq_abs,
    sq_abs]

private lemma inner_jabrEmbed (ubar vbar c₁bar c₂bar u v c₁ c₂ : ℝ) :
    inner ℝ (jabrEmbed ubar vbar c₁bar c₂bar) (jabrEmbed u v c₁ c₂) =
      4 * ubar * u + 4 * vbar * v + (c₁bar - c₂bar) * (c₁ - c₂) := by
  rw [jabrEmbed, jabrEmbed, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, RCLike.inner_apply,
    RCLike.conj_to_real]
  ring

/-- **Rotated-SOC outer validity**: every Jabr rotated-SOC feasible point `(u, v, c₁, c₂)`
satisfies the rotated-SOC tangential linear cut at every reference point
`(ubar, vbar, c₁bar, c₂bar) ∈ ℝ⁴`. -/
theorem IsJabrRotatedFeasible.satisfiesRotatedSocLinearCut
    {ubar vbar c₁bar c₂bar u v c₁ c₂ : ℝ} (h : IsJabrRotatedFeasible u v c₁ c₂) :
    SatisfiesRotatedSocLinearCut ubar vbar c₁bar c₂bar u v c₁ c₂ := by
  have hx : ‖jabrEmbed u v c₁ c₂‖ ≤ c₁ + c₂ := by
    rw [norm_jabrEmbed]
    exact isJabrRotatedFeasible_iff.mp h
  have hcut : SatisfiesSocLinearCut (jabrEmbed ubar vbar c₁bar c₂bar) (c₁ + c₂)
      (jabrEmbed u v c₁ c₂) :=
    satisfiesSocLinearCut_of_norm_le hx
  rw [satisfiesSocLinearCut_iff, inner_jabrEmbed, norm_jabrEmbed] at hcut
  exact satisfiesRotatedSocLinearCut_iff.mpr hcut

/-- **Rotated-SOC strict self-separation**: if `0 ≤ c₁bar + c₂bar` and
`c₁bar + c₂bar < jabrRotatedNorm ubar vbar c₁bar c₂bar`, then
`0 < jabrRotatedNorm ubar vbar c₁bar c₂bar` and `(ubar, vbar, c₁bar, c₂bar)` strictly violates its
own rotated-SOC tangential linear cut. -/
theorem pos_and_not_satisfiesRotatedSocLinearCut_self {ubar vbar c₁bar c₂bar : ℝ}
    (hc : 0 ≤ c₁bar + c₂bar)
    (hviol : c₁bar + c₂bar < jabrRotatedNorm ubar vbar c₁bar c₂bar) :
    0 < jabrRotatedNorm ubar vbar c₁bar c₂bar ∧
      jabrRotatedNorm ubar vbar c₁bar c₂bar * (c₁bar + c₂bar) <
        4 * ubar ^ 2 + 4 * vbar ^ 2 + (c₁bar - c₂bar) ^ 2 ∧
      ¬ SatisfiesRotatedSocLinearCut ubar vbar c₁bar c₂bar ubar vbar c₁bar c₂bar := by
  have hnorm_viol : c₁bar + c₂bar < ‖jabrEmbed ubar vbar c₁bar c₂bar‖ := by
    rwa [norm_jabrEmbed]
  obtain ⟨_, hlt, hnot⟩ := ne_zero_and_not_satisfiesSocLinearCut_self hc hnorm_viol
  rw [norm_jabrEmbed, inner_jabrEmbed] at hlt
  have hquad :
      4 * ubar * ubar + 4 * vbar * vbar + (c₁bar - c₂bar) * (c₁bar - c₂bar) =
        4 * ubar ^ 2 + 4 * vbar ^ 2 + (c₁bar - c₂bar) ^ 2 := by ring
  refine ⟨hc.trans_lt hviol, hlt.trans_eq hquad, ?_⟩
  rw [satisfiesRotatedSocLinearCut_iff]
  exact fun hle ↦ hnot (by rwa [satisfiesSocLinearCut_iff, inner_jabrEmbed, norm_jabrEmbed])

end JabrRotatedSocCuts

/-! ### Cosine $\varepsilon$-non-parallel normal filtering and finite cut-pool packing -/

section CosineParallelFilter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two vectors `a, b : H` in a real inner product space are *`ε`-non-parallel* if
`inner ℝ a b ≤ (1 - ε) * (‖a‖ * ‖b‖)`. -/
def IsEpsNonParallel (ε : ℝ) (a b : H) : Prop :=
  inner ℝ a b ≤ (1 - ε) * (‖a‖ * ‖b‖)

/-- Definitional proposition equality for `PaperLib.Optimization.IsEpsNonParallel`. -/
lemma isEpsNonParallel_def (ε : ℝ) (a b : H) :
    IsEpsNonParallel ε a b = (inner ℝ a b ≤ (1 - ε) * (‖a‖ * ‖b‖)) := by
  unfold IsEpsNonParallel; rfl

/-- Characterization of `PaperLib.Optimization.IsEpsNonParallel`. -/
@[simp, grind =] lemma isEpsNonParallel_iff {ε : ℝ} {a b : H} :
    IsEpsNonParallel ε a b ↔ inner ℝ a b ≤ (1 - ε) * (‖a‖ * ‖b‖) := .rfl

/-- A subset `S : Set H` is *pairwise `ε`-non-parallel* if every pair of distinct vectors in `S`
is `ε`-non-parallel. -/
def IsPairwiseEpsNonParallel (ε : ℝ) (S : Set H) : Prop :=
  S.Pairwise (IsEpsNonParallel ε)

/-- Definitional proposition equality for `PaperLib.Optimization.IsPairwiseEpsNonParallel`. -/
lemma isPairwiseEpsNonParallel_def (ε : ℝ) (S : Set H) :
    IsPairwiseEpsNonParallel ε S = S.Pairwise (IsEpsNonParallel ε) := by
  unfold IsPairwiseEpsNonParallel; rfl

/-- Characterization of `PaperLib.Optimization.IsPairwiseEpsNonParallel`. -/
@[simp, grind =] lemma isPairwiseEpsNonParallel_iff {ε : ℝ} {S : Set H} :
    IsPairwiseEpsNonParallel ε S ↔ S.Pairwise (IsEpsNonParallel ε) := .rfl

/-- `PaperLib.Optimization.IsEpsNonParallel` is antitone in the tolerance parameter `ε`. -/
theorem IsEpsNonParallel.mono_eps {ε₁ ε₂ : ℝ} {a b : H} (hε : ε₁ ≤ ε₂)
    (h : IsEpsNonParallel ε₂ a b) : IsEpsNonParallel ε₁ a b := by
  rw [isEpsNonParallel_iff] at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
  exact mul_nonneg (norm_nonneg a) (norm_nonneg b)

/-- `PaperLib.Optimization.IsPairwiseEpsNonParallel` is hereditary under subset inclusion. -/
theorem IsPairwiseEpsNonParallel.mono {ε : ℝ} {S₁ S₂ : Set H} (hsub : S₁ ⊆ S₂)
    (h : IsPairwiseEpsNonParallel ε S₂) : IsPairwiseEpsNonParallel ε S₁ :=
  Set.Pairwise.mono hsub h

/-- `PaperLib.Optimization.IsPairwiseEpsNonParallel` is antitone in the tolerance parameter `ε`. -/
theorem IsPairwiseEpsNonParallel.mono_eps {ε₁ ε₂ : ℝ} {S : Set H} (hε : ε₁ ≤ ε₂)
    (h : IsPairwiseEpsNonParallel ε₂ S) : IsPairwiseEpsNonParallel ε₁ S :=
  fun _ ha _ hb hab ↦ (h ha hb hab).mono_eps hε

/-- Symmetry of `PaperLib.Optimization.IsEpsNonParallel`. -/
@[symm] theorem IsEpsNonParallel.symm {ε : ℝ} {a b : H} (h : IsEpsNonParallel ε a b) :
    IsEpsNonParallel ε b a := by
  rw [isEpsNonParallel_iff] at h ⊢
  rwa [real_inner_comm, mul_comm ‖b‖ ‖a‖]

/-- Commutativity equivalence for `PaperLib.Optimization.IsEpsNonParallel`. -/
theorem isEpsNonParallel_comm {ε : ℝ} {a b : H} :
    IsEpsNonParallel ε a b ↔ IsEpsNonParallel ε b a :=
  ⟨IsEpsNonParallel.symm, IsEpsNonParallel.symm⟩

/-- Positive ray scaling invariance of `PaperLib.Optimization.IsEpsNonParallel`: for `0 < α` and
`0 < β`, `α • a` and `β • b` are `ε`-non-parallel if and only if `a` and `b` are
`ε`-non-parallel. -/
theorem isEpsNonParallel_smul_iff {ε α β : ℝ} {a b : H} (hα : 0 < α) (hβ : 0 < β) :
    IsEpsNonParallel ε (α • a) (β • b) ↔ IsEpsNonParallel ε a b := by
  simp only [isEpsNonParallel_iff, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le]
  have hαβ : 0 < α * β := mul_pos hα hβ
  rw [show β * (α * inner ℝ a b) = (α * β) * inner ℝ a b by ring,
    show (1 - ε) * (α * ‖a‖ * (β * ‖b‖)) = (α * β) * ((1 - ε) * (‖a‖ * ‖b‖)) by ring]
  exact mul_le_mul_iff_of_pos_left hαβ

/-- **Unit-sphere squared chordal lower bound**: for nonzero `a, b : H`, if `IsEpsNonParallel ε a b`
holds, then their unit normalizations satisfy `2 * ε ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2`. -/
theorem two_mul_le_norm_unit_sub_sq_of_isEpsNonParallel {ε : ℝ} {a b : H}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsEpsNonParallel ε a b) :
    2 * ε ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2 := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have ha_unit : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
  have hb_unit : ‖‖b‖⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
  have hunit_eps : IsEpsNonParallel ε (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) :=
    (isEpsNonParallel_smul_iff (inv_pos.mpr ha_pos) (inv_pos.mpr hb_pos)).mpr hab
  rw [isEpsNonParallel_iff, ha_unit, hb_unit, mul_one, mul_one] at hunit_eps
  rw [norm_sub_sq_real, ha_unit, hb_unit]
  linarith

/-- **Unit-sphere chordal distance lower bound**: for `0 ≤ ε` and nonzero `a, b : H` satisfying
`IsEpsNonParallel ε a b`, the unit normalizations satisfy
`Real.sqrt (2 * ε) ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖`. -/
theorem sqrt_two_mul_le_norm_unit_sub_of_isEpsNonParallel {ε : ℝ} {a b : H}
    (hε : 0 ≤ ε) (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsEpsNonParallel ε a b) :
    Real.sqrt (2 * ε) ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ := by
  have hsq : Real.sqrt (2 * ε) ^ 2 ≤ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hε)]
    exact two_mul_le_norm_unit_sub_sq_of_isEpsNonParallel ha hb hab
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp hsq

/-- **Positive ray exclusion**: if `0 < ε` and nonzero vectors `a, b : H` satisfy
`IsEpsNonParallel ε a b`, then their unit normalizations are distinct (`‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b`). -/
theorem unit_ne_of_isEpsNonParallel {ε : ℝ} {a b : H}
    (hε : 0 < ε) (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsEpsNonParallel ε a b) :
    ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b := by
  have hpos : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (mul_pos zero_lt_two hε)
  have hle := sqrt_two_mul_le_norm_unit_sub_of_isEpsNonParallel hε.le ha hb hab
  exact sub_ne_zero.mp (norm_pos_iff.mp (hpos.trans_le hle))

/-- **Finite cut-pool packing theorem**: in a finite-dimensional real inner product space `H`, for
every `0 < ε`, every pairwise `ε`-non-parallel subset `S ⊆ H \ {0}` is finite. -/
theorem finite_of_isPairwiseEpsNonParallel [FiniteDimensional ℝ H] {ε : ℝ} {S : Set H}
    (hε : 0 < ε) (hS0 : ∀ a ∈ S, a ≠ 0) (hS : IsPairwiseEpsNonParallel ε S) :
    S.Finite := by
  let π : H → H := fun a ↦ ‖a‖⁻¹ • a
  have hπ_sphere : π '' S ⊆ Metric.sphere (0 : H) 1 := by
    rintro _ ⟨a, ha, rfl⟩
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (hS0 a ha)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      inv_mul_cancel₀ ha_pos.ne']
  have hπ_inj : Set.InjOn π S := by
    intro a ha b hb hπeq
    by_contra hab_ne
    exact unit_ne_of_isEpsNonParallel hε (hS0 a ha) (hS0 b hb) (hS ha hb hab_ne) hπeq
  have hπ_sep : (π '' S).Pairwise fun x y ↦ Real.sqrt (2 * ε) ≤ dist x y := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hxy
    have hab_ne : a ≠ b := fun h_eq ↦ hxy (congrArg π h_eq)
    rw [dist_eq_norm]
    exact sqrt_two_mul_le_norm_unit_sub_of_isEpsNonParallel hε.le (hS0 a ha) (hS0 b hb)
      (hS ha hb hab_ne)
  let δ : ℝ := Real.sqrt (2 * ε) / 2
  have hδ : 0 < δ := half_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two hε))
  have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere (0 : H) 1
  obtain ⟨T, -, hT_fin, hcover⟩ := hcomp.elim_finite_subcover_image
    (fun u _ ↦ Metric.isOpen_ball (x := u) (ε := δ))
    (fun u hu ↦ Set.mem_biUnion hu (Metric.mem_ball_self hδ))
  have hball_sub : ∀ u ∈ T, (π '' S ∩ Metric.ball u δ).Subsingleton := by
    intro u _ x hx y hy
    by_contra hxy
    have hge : Real.sqrt (2 * ε) ≤ dist x y := hπ_sep hx.1 hy.1 hxy
    have hlt : dist x y < Real.sqrt (2 * ε) := by
      have htri : dist x y ≤ dist x u + dist y u := dist_triangle_right x y u
      have hxu : dist x u < δ := Metric.mem_ball.mp hx.2
      have hyu : dist y u < δ := Metric.mem_ball.mp hy.2
      have h2δ : δ + δ = Real.sqrt (2 * ε) := add_halves (Real.sqrt (2 * ε))
      linarith
    exact not_lt_of_ge hge hlt
  have hπ_fin : (π '' S).Finite := by
    refine (hT_fin.biUnion fun u hu ↦ (hball_sub u hu).finite).subset ?_
    intro x hx
    obtain ⟨u, huT, hxu⟩ := Set.mem_iUnion₂.mp (hcover (hπ_sphere hx))
    exact Set.mem_biUnion huT ⟨hx, hxu⟩
  exact hπ_fin.of_finite_image hπ_inj

/-- At `ε = 0`, every pair of vectors in `H` satisfies `IsEpsNonParallel 0 a b` by
Cauchy–Schwarz. -/
theorem isEpsNonParallel_zero (a b : H) : IsEpsNonParallel 0 a b := by
  rw [isEpsNonParallel_iff, sub_zero, one_mul]
  exact real_inner_le_norm a b

/-- At `ε = 0`, every subset `S : Set H` is pairwise `0`-non-parallel (demonstrating that `0 < ε`
cannot be relaxed to `0 ≤ ε` in
`PaperLib.Optimization.finite_of_isPairwiseEpsNonParallel`). -/
theorem isPairwiseEpsNonParallel_zero (S : Set H) : IsPairwiseEpsNonParallel 0 S :=
  fun a _ b _ _ ↦ isEpsNonParallel_zero a b

/-- For `2 < ε`, no pair of nonzero vectors in `H` can be `ε`-non-parallel. -/
theorem not_isEpsNonParallel_of_two_lt {ε : ℝ} {a b : H}
    (hε : 2 < ε) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsEpsNonParallel ε a b := by
  rw [isEpsNonParallel_iff]
  have hprod : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hlo : -(‖a‖ * ‖b‖) ≤ inner ℝ a b := (abs_le.mp (abs_real_inner_le_norm a b)).1
  have hlt : (1 - ε) * (‖a‖ * ‖b‖) < -(‖a‖ * ‖b‖) := by nlinarith
  exact not_le_of_gt (hlt.trans_le hlo)

end CosineParallelFilter

/-! ### Concrete Euclidean basis and Jabr rotated-SOC non-vacuity benchmarks -/

section ConcreteWitnesses

/-- Every standard basis vector `EuclideanSpace.single i 1` in `EuclideanSpace ℝ (Fin d)` is
nonzero. -/
theorem single_one_ne_zero {d : ℕ} (i : Fin d) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
  have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
  exact norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero)

/-- Distinct standard basis vectors `EuclideanSpace.single i 1` and `EuclideanSpace.single j 1` in
`EuclideanSpace ℝ (Fin d)` are `1`-non-parallel (orthogonal). -/
theorem isEpsNonParallel_one_single {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    IsEpsNonParallel 1
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  rw [isEpsNonParallel_iff, sub_self, zero_mul]
  have horth :
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).2 hij
  exact horth.le

/-- The standard orthonormal basis `{EuclideanSpace.single i 1 | i : Fin d}` in
`EuclideanSpace ℝ (Fin d)` is pairwise `1`-non-parallel, providing a concrete `d`-element family of
nonzero vectors satisfying the hypotheses of
`PaperLib.Optimization.finite_of_isPairwiseEpsNonParallel`. -/
theorem isPairwiseEpsNonParallel_one_range_single (d : ℕ) :
    IsPairwiseEpsNonParallel 1
      (Set.range fun i : Fin d ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij_vec
  exact isEpsNonParallel_one_single (by rintro rfl; exact hij_vec rfl)

/-- Concrete boundary-feasible Jabr rotated-SOC witness `(3, 4, 5, 5)` satisfying
`jabrRotatedNorm 3 4 5 5 = 10 = 5 + 5`. -/
theorem isJabrRotatedFeasible_three_four_five : IsJabrRotatedFeasible 3 4 5 5 := by
  rw [← sq_add_sq_le_mul_iff_isJabrRotatedFeasible (by norm_num)]
  norm_num

/-- Concrete infeasible Jabr point `(3, 4, 2, 2)` strictly separated by its own rotated-SOC
tangential linear cut. -/
theorem not_satisfiesRotatedSocLinearCut_three_four_two :
    ¬ SatisfiesRotatedSocLinearCut 3 4 2 2 3 4 2 2 := by
  refine (pos_and_not_satisfiesRotatedSocLinearCut_self (by norm_num) ?_).2.2
  rw [jabrRotatedNorm_apply]
  have h100 : (2 * (3 : ℝ)) ^ 2 + (2 * 4) ^ 2 + (2 - 2) ^ 2 = 10 ^ 2 := by norm_num
  rw [h100, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Sharpness of the nonnegativity hypothesis `0 ≤ c₁ + c₂` in
`PaperLib.Optimization.sq_add_sq_le_mul_iff_isJabrRotatedFeasible`: at `(0, 0, -1, -1)`,
`u ^ 2 + v ^ 2 ≤ c₁ * c₂` holds whereas `IsJabrRotatedFeasible u v c₁ c₂` fails. -/
theorem exists_sq_add_sq_le_mul_and_not_isJabrRotatedFeasible :
    ∃ u v c₁ c₂ : ℝ, u ^ 2 + v ^ 2 ≤ c₁ * c₂ ∧ ¬ IsJabrRotatedFeasible u v c₁ c₂ := by
  refine ⟨0, 0, -1, -1, by norm_num, ?_⟩
  rw [isJabrRotatedFeasible_iff, jabrRotatedNorm_apply]
  norm_num

end ConcreteWitnesses

end PaperLib.Optimization
