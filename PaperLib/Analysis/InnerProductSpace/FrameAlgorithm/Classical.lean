module

public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Classical Frame Algorithm and Operator Richardson Iteration

Operator-theoretic Richardson iteration, Neumann partial sums, Rayleigh operator-norm contraction
bounds, and the classical Duffin--Schaeffer / Gröchenig frame reconstruction algorithm over `𝕜`
(`[RCLike 𝕜]`, covering `ℝ` and `ℂ` simultaneously without finite-dimensionality or separability
restrictions).

Given a bounded operator `S : H →L[𝕜] H` and a scalar step size `α`, the operator Richardson
iteration `PaperLib.ContinuousLinearMap.richardsonIter S α x : ℕ → H` satisfies `y_0 = 0` and
`y_{n+1} = y_n + α • S (x - y_n)`, with exact Neumann partial-sum representation
`y_n = (PaperLib.ContinuousLinearMap.neumannPartialSum S α n) (S x)` and exact residual power law
`x - y_n = ((1 - α • S) ^ n) x`. When `S` is symmetric with quadratic form bounds
`A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2` and `α : ℝ`, the Rayleigh quotient supremum
formula yields `‖1 - (α : 𝕜) • S‖ ≤ PaperLib.InnerProductSpace.frameRelaxationFactor A B α`
without requiring completeness or continuous functional calculus. Specializing to the frame
operator `S_v` of an `(A, B)`-Hilbert frame `v : ι → H` in a complete space `H` yields geometric
convergence of the frame algorithm in both the ambient norm and the `S_v`-deformed seminorm
whenever `0 < α < 2 / B`, with optimal rate `(B - A) / (B + A)` attained uniquely at
`α = 2 / (A + B)`.

## Main definitions

- `PaperLib.InnerProductSpace.frameRelaxationFactor`: the scalar relaxation contraction factor
  `max |1 - α * A| |1 - α * B|` bounding `‖1 - α • S‖` for a symmetric operator with form bounds
  `[A, B]`.
- `PaperLib.ContinuousLinearMap.neumannPartialSum`: the truncated Neumann partial-sum operator
  `α • ∑ k ∈ Finset.range n, (1 - α • S) ^ k`.
- `PaperLib.ContinuousLinearMap.richardsonIter`: operator Richardson iterates `y_0 = 0`,
  `y_{n+1} = y_n + α • S (x - y_n)`.
- `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter`: classical frame algorithm
  iterates associated with a Bessel family `v`.
- `PaperLib.InnerProductSpace.anisotropicDiagTwoFrame`: the anisotropic `(1, 4)`-Hilbert frame
  `(e₀, 2 e₁)` on `EuclideanSpace ℂ (Fin 2)` witnessing non-vacuity and sharpness at `α = 2 / B`.

## Main results

- Relaxation contraction factor & scalar optimization:
  `PaperLib.InnerProductSpace.frameRelaxationFactor_def`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_zero`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_nonneg`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_comm`,
  `PaperLib.InnerProductSpace.abs_one_sub_mul_le_frameRelaxationFactor`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_of_mul_le_two`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_of_le_opt`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_of_two_le_mul`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_of_opt_le`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_lt_one_iff`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_opt`,
  `PaperLib.InnerProductSpace.le_frameRelaxationFactor`,
  `PaperLib.InnerProductSpace.frameRelaxationFactor_eq_opt_iff`,
  `PaperLib.InnerProductSpace.frameRelaxationOptRate_nonneg`,
  `PaperLib.InnerProductSpace.frameRelaxationOptRate_lt_one`,
  `PaperLib.InnerProductSpace.exists_neg_lower_frameRelaxationFactor_lt_optRate`.
- Rayleigh operator-norm & deformed-seminorm bounds:
  `PaperLib.ContinuousLinearMap.opNorm_one_sub_smul_le_of_formBounds`,
  `PaperLib.ContinuousLinearMap.opNorm_one_sub_opt_smul_le_of_formBounds`,
  `PaperLib.ContinuousLinearMap.isDeformedAdjoint_one_sub_smul`,
  `PaperLib.ContinuousLinearMap.deformedNorm_one_sub_smul_le`,
  `PaperLib.ContinuousLinearMap.deformedNorm_one_sub_smul_le_of_formBounds`.
- Operator Richardson iteration & Neumann series:
  `PaperLib.ContinuousLinearMap.neumannPartialSum_def`,
  `PaperLib.ContinuousLinearMap.neumannPartialSum_zero`,
  `PaperLib.ContinuousLinearMap.neumannPartialSum_one`,
  `PaperLib.ContinuousLinearMap.neumannPartialSum_succ`,
  `PaperLib.ContinuousLinearMap.neumannPartialSum_succ_left`,
  `PaperLib.ContinuousLinearMap.one_sub_smul_pow_add_neumannPartialSum_mul`,
  `PaperLib.ContinuousLinearMap.one_sub_smul_pow_add_mul_neumannPartialSum`,
  `PaperLib.ContinuousLinearMap.richardsonIter_zero`,
  `PaperLib.ContinuousLinearMap.richardsonIter_succ`,
  `PaperLib.ContinuousLinearMap.richardsonIter_one`,
  `PaperLib.ContinuousLinearMap.sub_richardsonIter_eq_pow`,
  `PaperLib.ContinuousLinearMap.richardsonIter_eq_neumannPartialSum_apply`,
  `PaperLib.ContinuousLinearMap.isUnit_smul_of_opNorm_one_sub_smul_lt_one`,
  `PaperLib.ContinuousLinearMap.isUnit_of_opNorm_one_sub_smul_lt_one`,
  `PaperLib.ContinuousLinearMap.hasSum_smul_one_sub_smul_pow`.
- Classical frame algorithm:
  `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter_def`,
  `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter_zero`,
  `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter_succ`,
  `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter_one`,
  `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter_eq_neumannPartialSum_apply`,
  `PaperLib.InnerProductSpace.IsBesselFamily.sub_frameAlgorithmIter_eq_pow`,
  `PaperLib.InnerProductSpace.IsBesselFamily.hasSum_frameAlgorithmIter_step`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.opNorm_one_sub_opt_smul_frameCLM_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.norm_sub_frameAlgorithmIter_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.deformedNorm_sub_frameAlgorithmIter_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.tendsto_frameAlgorithmIter`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.norm_sub_frameAlgorithmIter_opt_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.deformedNorm_sub_frameAlgorithmIter_opt_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.tendsto_frameAlgorithmIter_opt`.
- Non-vacuity & sharpness witnesses:
  `PaperLib.InnerProductSpace.isHilbertFrame_anisotropicDiagTwoFrame`,
  `PaperLib.InnerProductSpace.tendsto_frameAlgorithmIter_anisotropicDiagTwoFrame`,
  `PaperLib.InnerProductSpace.norm_sub_frameAlgorithmIter_anisotropicDiagTwoFrame_opt_le`,
  `PaperLib.InnerProductSpace.norm_sub_frameAlgorithmIter_anisotropicDiagTwoFrame_boundary`,
  `PaperLib.InnerProductSpace.not_tendsto_frameAlgorithmIter_anisotropicDiagTwoFrame_boundary`.

## References

- R. J. Duffin and A. C. Schaeffer, *A Class of Nonharmonic Fourier Series*,
  Trans. Amer. Math. Soc. 72 (1952), 341--366.
  DOI: `10.1090/s0002-9947-1952-0047179-6`.
- K. Gröchenig, *Acceleration of the frame algorithm*,
  IEEE Trans. Signal Process. 41 (1993), 3331--3340.
  DOI: `10.1109/78.258077`.
- K. Gröchenig, *Foundations of Time-Frequency Analysis*,
  Birkhäuser, 2001.
  DOI: `10.1007/978-1-4612-0003-1`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*,
  Birkhäuser, 2003.
  DOI: `10.1007/978-0-8176-8224-8`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed.,
  Birkhäuser, 2016.
  DOI: `10.1007/978-3-319-25613-9`.
- C. Heil, *A Basis Theory Primer*,
  Birkhäuser, 2011.
  DOI: `10.1007/978-0-8176-4687-5`.
- S. F. D. Waldron, *An Introduction to Finite Tight Frames*,
  Birkhäuser, 2018.
  DOI: `10.1007/978-0-8176-4815-2`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate Ring

namespace PaperLib.InnerProductSpace

/-! ### Relaxation contraction factor and scalar optimization -/

section RelaxationFactor

/-- Relaxation contraction factor `max |1 - α * A| |1 - α * B|` bounding `‖1 - α • S‖` when the
quadratic form of a symmetric operator `S` lies in `[A, B]`. -/
def frameRelaxationFactor (A B α : ℝ) : ℝ := max |1 - α * A| |1 - α * B|

/-- Definitional equation for `PaperLib.InnerProductSpace.frameRelaxationFactor`. -/
theorem frameRelaxationFactor_def (A B α : ℝ) :
    frameRelaxationFactor A B α = max |1 - α * A| |1 - α * B| := by rfl

@[simp, grind =]
theorem frameRelaxationFactor_zero (A B : ℝ) : frameRelaxationFactor A B 0 = 1 := by
  simp [frameRelaxationFactor_def]

/-- Nonnegativity of `frameRelaxationFactor A B α`. -/
theorem frameRelaxationFactor_nonneg (A B α : ℝ) : 0 ≤ frameRelaxationFactor A B α :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Symmetry of `frameRelaxationFactor` in the endpoints `A` and `B`. -/
theorem frameRelaxationFactor_comm (A B α : ℝ) :
    frameRelaxationFactor A B α = frameRelaxationFactor B A α :=
  max_comm _ _

/-- Every real number `t ∈ [A, B]` satisfies `|1 - α * t| ≤ frameRelaxationFactor A B α`. -/
theorem abs_one_sub_mul_le_frameRelaxationFactor {A B t : ℝ} (hAt : A ≤ t) (htB : t ≤ B) (α : ℝ) :
    |1 - α * t| ≤ frameRelaxationFactor A B α := by
  rw [frameRelaxationFactor_def, le_max_iff]
  rcases le_total 0 α with hα | hα
  · have h1 : 1 - α * B ≤ 1 - α * t := by nlinarith
    have h2 : 1 - α * t ≤ 1 - α * A := by nlinarith
    rcases le_total 0 (1 - α * t) with ht | ht
    · left; rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]; exact h2
    · right; rw [abs_of_nonpos ht, abs_of_nonpos (by linarith)]; linarith
  · have h1 : 1 - α * A ≤ 1 - α * t := by nlinarith
    have h2 : 1 - α * t ≤ 1 - α * B := by nlinarith
    rcases le_total 0 (1 - α * t) with ht | ht
    · right; rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]; exact h2
    · left; rw [abs_of_nonpos ht, abs_of_nonpos (by linarith)]; linarith

/-- Under-relaxed regime `0 ≤ α` and `α * (A + B) ≤ 2` with `A ≤ B`:
`frameRelaxationFactor A B α = 1 - α * A`. -/
theorem frameRelaxationFactor_of_mul_le_two {A B α : ℝ} (hAB : A ≤ B) (hα : 0 ≤ α)
    (hle : α * (A + B) ≤ 2) : frameRelaxationFactor A B α = 1 - α * A := by
  have h1A : 0 ≤ 1 - α * A := by nlinarith
  have h1B : |1 - α * B| ≤ 1 - α * A := abs_le.mpr ⟨by linarith, by nlinarith⟩
  rw [frameRelaxationFactor_def, abs_of_nonneg h1A, max_eq_left h1B]

/-- Under-relaxed regime `0 ≤ α ≤ 2 / (A + B)` when `0 < A + B` and `A ≤ B`:
`frameRelaxationFactor A B α = 1 - α * A`. -/
theorem frameRelaxationFactor_of_le_opt {A B α : ℝ} (hsum : 0 < A + B) (hAB : A ≤ B) (hα : 0 ≤ α)
    (hle : α ≤ 2 / (A + B)) : frameRelaxationFactor A B α = 1 - α * A :=
  frameRelaxationFactor_of_mul_le_two hAB hα ((le_div_iff₀ hsum).mp hle)

/-- Over-relaxed regime `0 ≤ α` and `2 ≤ α * (A + B)` with `A ≤ B`:
`frameRelaxationFactor A B α = α * B - 1`. -/
theorem frameRelaxationFactor_of_two_le_mul {A B α : ℝ} (hAB : A ≤ B) (hα : 0 ≤ α)
    (hge : 2 ≤ α * (A + B)) : frameRelaxationFactor A B α = α * B - 1 := by
  have h1B : 1 - α * B ≤ 0 := by nlinarith
  have h1A : |1 - α * A| ≤ α * B - 1 := abs_le.mpr ⟨by nlinarith, by linarith⟩
  rw [frameRelaxationFactor_def, abs_of_nonpos h1B, neg_sub, max_eq_right h1A]

/-- Over-relaxed regime `2 / (A + B) ≤ α` when `0 < A + B` and `A ≤ B`:
`frameRelaxationFactor A B α = α * B - 1`. -/
theorem frameRelaxationFactor_of_opt_le {A B α : ℝ} (hsum : 0 < A + B) (hAB : A ≤ B)
    (hge : 2 / (A + B) ≤ α) : frameRelaxationFactor A B α = α * B - 1 := by
  have hα : 0 ≤ α := le_trans (div_nonneg zero_le_two hsum.le) hge
  exact frameRelaxationFactor_of_two_le_mul hAB hα ((div_le_iff₀ hsum).mp hge)

/-- Strict contraction characterization: for `0 < A` and `A ≤ B`,
`frameRelaxationFactor A B α < 1 ↔ 0 < α ∧ α < 2 / B`. -/
theorem frameRelaxationFactor_lt_one_iff {A B α : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameRelaxationFactor A B α < 1 ↔ 0 < α ∧ α < 2 / B := by
  have hB : 0 < B := hA.trans_le hAB
  rw [frameRelaxationFactor_def, max_lt_iff, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨_, hA2⟩, ⟨hB1, _⟩⟩
    have hα0 : 0 < α := by
      by_contra hle; push Not at hle
      nlinarith
    exact ⟨hα0, (lt_div_iff₀ hB).mpr (by linarith)⟩
  · rintro ⟨hα0, hαB⟩
    have hmulB : α * B < 2 := (lt_div_iff₀ hB).mp hαB
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩

/-- Value of `frameRelaxationFactor` at the optimal step size `α = 2 / (A + B)` when `0 < A + B`
and `A ≤ B`. -/
theorem frameRelaxationFactor_opt {A B : ℝ} (hsum : 0 < A + B) (hAB : A ≤ B) :
    frameRelaxationFactor A B (2 / (A + B)) = (B - A) / (B + A) := by
  rw [frameRelaxationFactor_of_le_opt hsum hAB (div_nonneg zero_le_two hsum.le) le_rfl]
  have hBA : B + A ≠ 0 := by linarith
  field_simp [hsum.ne', hBA]
  ring

/-- Global optimality of `α = 2 / (A + B)`: for `0 < A`, `A ≤ B`, and every `α : ℝ`,
`(B - A) / (B + A) ≤ frameRelaxationFactor A B α`. -/
theorem le_frameRelaxationFactor {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (α : ℝ) :
    (B - A) / (B + A) ≤ frameRelaxationFactor A B α := by
  have hBA : 0 < B + A := by linarith
  rw [div_le_iff₀ hBA]
  have hmaxA : 1 - α * A ≤ frameRelaxationFactor A B α :=
    (le_abs_self _).trans (le_max_left _ _)
  have hmaxB : α * B - 1 ≤ frameRelaxationFactor A B α := by
    have hneg : α * B - 1 ≤ |1 - α * B| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    exact hneg.trans (le_max_right _ _)
  nlinarith

/-- Uniqueness of the optimal step size: for `0 < A` and `A ≤ B`,
`frameRelaxationFactor A B α = (B - A) / (B + A) ↔ α = 2 / (A + B)`. -/
theorem frameRelaxationFactor_eq_opt_iff {A B α : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    frameRelaxationFactor A B α = (B - A) / (B + A) ↔ α = 2 / (A + B) := by
  have hB : 0 < B := hA.trans_le hAB
  have hsum : 0 < A + B := by linarith
  have hBA : 0 < B + A := by linarith
  refine ⟨fun heq ↦ ?_, fun hα ↦ hα ▸ frameRelaxationFactor_opt hsum hAB⟩
  have hmaxA : 1 - α * A ≤ (B - A) / (B + A) :=
    heq ▸ (le_abs_self _).trans (le_max_left _ _)
  have hmaxB : α * B - 1 ≤ (B - A) / (B + A) := by
    have hneg : α * B - 1 ≤ |1 - α * B| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
    exact heq ▸ hneg.trans (le_max_right _ _)
  rw [le_div_iff₀ hBA] at hmaxA hmaxB
  have hmulA : 2 * A ≤ α * (A + B) * A := by linarith
  have hmulB : α * (A + B) * B ≤ 2 * B := by linarith
  have hge : 2 ≤ α * (A + B) := le_of_mul_le_mul_right hmulA hA
  have hle : α * (A + B) ≤ 2 := le_of_mul_le_mul_right hmulB hB
  exact eq_div_of_mul_eq hsum.ne' (le_antisymm hle hge)

/-- Nonnegativity of the optimal contraction rate `(B - A) / (B + A)` when `0 < A` and `A ≤ B`. -/
theorem frameRelaxationOptRate_nonneg {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    0 ≤ (B - A) / (B + A) :=
  div_nonneg (sub_nonneg.mpr hAB) (by linarith)

/-- Strict contraction `(B - A) / (B + A) < 1` of the optimal rate when `0 < A` and `A ≤ B`. -/
theorem frameRelaxationOptRate_lt_one {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (B - A) / (B + A) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Sharpness of `0 < A` in `le_frameRelaxationFactor`: for `A = -1` and `B = 2` (`0 < A + B` and
`A ≤ B`), `frameRelaxationFactor (-1) 2 0 = 1 < 3 = (B - A) / (B + A)`. -/
theorem exists_neg_lower_frameRelaxationFactor_lt_optRate :
    ∃ A B α : ℝ, 0 < A + B ∧ A ≤ B ∧ A < 0 ∧
      frameRelaxationFactor A B α < (B - A) / (B + A) :=
  ⟨-1, 2, 0, by norm_num, by norm_num, by norm_num, by rw [frameRelaxationFactor_zero]; norm_num⟩

end RelaxationFactor

end PaperLib.InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Rayleigh operator-norm and deformed-seminorm contraction bounds -/

section RayleighContraction

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Rayleigh operator-norm bound for `1 - (α : 𝕜) • S`**: if `S : H →L[𝕜] H` is symmetric and
satisfies `A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2` for all `x : H`, then for every
`α : ℝ`, `‖(1 : H →L[𝕜] H) - (α : 𝕜) • S‖ ≤ PaperLib.InnerProductSpace.frameRelaxationFactor A B α`.
Neither `A ≤ B`, completeness of `H`, nor continuous functional calculus is required. -/
theorem opNorm_one_sub_smul_le_of_formBounds {S : H →L[𝕜] H} (hS : S.IsSymmetric) {A B : ℝ}
    (hlow : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hupp : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) (α : ℝ) :
    ‖(1 : H →L[𝕜] H) - (α : 𝕜) • S‖ ≤
      PaperLib.InnerProductSpace.frameRelaxationFactor A B α := by
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - (α : 𝕜) • S
  have hTsym : T.IsSymmetric :=
    LinearMap.IsSymmetric.one.sub (hS.smul (RCLike.conj_ofReal α))
  rw [T.norm_eq_iSup_rayleighQuotient hTsym]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx, PaperLib.InnerProductSpace.frameRelaxationFactor_nonneg]
  · have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    set t : ℝ := RCLike.re ⟪S x, x⟫_𝕜 / ‖x‖ ^ 2
    have hAt : A ≤ t := (le_div_iff₀ hx_pos).mpr (hlow x)
    have htB : t ≤ B := (div_le_iff₀ hx_pos).mpr (hupp x)
    have hray : T.rayleighQuotient x = 1 - α * t := by
      rw [rayleighQuotient, reApplyInnerSelf_apply]
      have hTx : T x = x - (α : 𝕜) • S x := rfl
      rw [hTx, inner_sub_left, inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
        inner_self_eq_norm_sq, sub_div, div_self hx_pos.ne', mul_div_assoc]
    rw [hray]
    exact PaperLib.InnerProductSpace.abs_one_sub_mul_le_frameRelaxationFactor hAt htB α

/-- Optimal-parameter Rayleigh operator-norm bound: when `0 < A`, `A ≤ B`, and `S` is symmetric with
quadratic form in `[A, B]`, `‖1 - ((2 / (A + B) : ℝ) : 𝕜) • S‖ ≤ (B - A) / (B + A)`. -/
theorem opNorm_one_sub_opt_smul_le_of_formBounds {S : H →L[𝕜] H} (hS : S.IsSymmetric) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hlow : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hupp : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) :
    ‖(1 : H →L[𝕜] H) - ((2 / (A + B) : ℝ) : 𝕜) • S‖ ≤ (B - A) / (B + A) :=
  (opNorm_one_sub_smul_le_of_formBounds hS hlow hupp (2 / (A + B))).trans_eq
    (PaperLib.InnerProductSpace.frameRelaxationFactor_opt (by linarith) hAB)

/-- For any symmetric operator `S : H →L[𝕜] H` and `α : ℝ`, `(1 : H →L[𝕜] H) - (α : 𝕜) • S` is
`S`-self-adjoint (`S.IsDeformedAdjoint _ _`). -/
theorem isDeformedAdjoint_one_sub_smul {S : H →L[𝕜] H} (hS : S.IsSymmetric) (α : ℝ) :
    S.IsDeformedAdjoint ((1 : H →L[𝕜] H) - (α : 𝕜) • S) ((1 : H →L[𝕜] H) - (α : 𝕜) • S) := by
  rw [isDeformedAdjoint_def]
  intro ξ η
  change ⟪ξ - (α : 𝕜) • S ξ, S η⟫_𝕜 = ⟪ξ, S (η - (α : 𝕜) • S η)⟫_𝕜
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, hS.apply_clm ξ (S η)]

/-- Deformed-seminorm contraction bound via Krein's inequality: for `0 ≤ S` and `α : ℝ`,
`S.deformedNorm (((1 : H →L[𝕜] H) - (α : 𝕜) • S) x) ≤ ‖1 - (α : 𝕜) • S‖ * S.deformedNorm x`. -/
theorem deformedNorm_one_sub_smul_le {S : H →L[𝕜] H} (hS : 0 ≤ S) (α : ℝ) (x : H) :
    S.deformedNorm (((1 : H →L[𝕜] H) - (α : 𝕜) • S) x) ≤
      ‖(1 : H →L[𝕜] H) - (α : 𝕜) • S‖ * S.deformedNorm x :=
  deformedNorm_map_le_of_self hS
    (isDeformedAdjoint_one_sub_smul (nonneg_iff_isPositive.mp hS).isSymmetric α) x

/-- Combined Rayleigh and Krein deformed-seminorm bound for `0 ≤ S` with form bounds in `[A, B]`. -/
theorem deformedNorm_one_sub_smul_le_of_formBounds {S : H →L[𝕜] H} (hS : 0 ≤ S) {A B : ℝ}
    (hlow : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hupp : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2) (α : ℝ) (x : H) :
    S.deformedNorm (((1 : H →L[𝕜] H) - (α : 𝕜) • S) x) ≤
      PaperLib.InnerProductSpace.frameRelaxationFactor A B α * S.deformedNorm x :=
  (deformedNorm_one_sub_smul_le hS α x).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_one_sub_smul_le_of_formBounds (nonneg_iff_isPositive.mp hS).isSymmetric hlow hupp α)
      (S.deformedNorm_nonneg x))

end RayleighContraction

/-! ### Operator Richardson iteration and Neumann partial sums -/

section RichardsonNeumann

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Truncated Neumann partial-sum operator `α • ∑ k ∈ Finset.range n, (1 - α • S) ^ k` approximating
`S⁻¹` for `S : H →L[𝕜] H` and `α : 𝕜`. -/
def neumannPartialSum (S : H →L[𝕜] H) (α : 𝕜) (n : ℕ) : H →L[𝕜] H :=
  α • ∑ k ∈ Finset.range n, ((1 : H →L[𝕜] H) - α • S) ^ k

/-- Definitional equation for `PaperLib.ContinuousLinearMap.neumannPartialSum`. -/
theorem neumannPartialSum_def (S : H →L[𝕜] H) (α : 𝕜) (n : ℕ) :
    neumannPartialSum S α n = α • ∑ k ∈ Finset.range n, ((1 : H →L[𝕜] H) - α • S) ^ k := by rfl

@[simp, grind =]
theorem neumannPartialSum_zero (S : H →L[𝕜] H) (α : 𝕜) : neumannPartialSum S α 0 = 0 := by
  simp [neumannPartialSum_def]

@[simp, grind =]
theorem neumannPartialSum_one (S : H →L[𝕜] H) (α : 𝕜) :
    neumannPartialSum S α 1 = α • (1 : H →L[𝕜] H) := by
  simp [neumannPartialSum_def]

/-- Right-step recurrence `F_{n+1} = F_n + α • (1 - α • S) ^ n`. -/
theorem neumannPartialSum_succ (S : H →L[𝕜] H) (α : 𝕜) (n : ℕ) :
    neumannPartialSum S α (n + 1) =
      neumannPartialSum S α n + α • ((1 : H →L[𝕜] H) - α • S) ^ n := by
  rw [neumannPartialSum_def, Finset.sum_range_succ, smul_add, ← neumannPartialSum_def]

/-- Horner / left-step recurrence `F_{n+1} = α • 1 + (1 - α • S) * F_n`. -/
theorem neumannPartialSum_succ_left (S : H →L[𝕜] H) (α : 𝕜) (n : ℕ) :
    neumannPartialSum S α (n + 1) =
      α • (1 : H →L[𝕜] H) + ((1 : H →L[𝕜] H) - α • S) * neumannPartialSum S α n := by
  rw [neumannPartialSum_def, Finset.sum_range_succ', pow_zero, smul_add, add_comm,
    neumannPartialSum_def, mul_smul_comm, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ pow_succ' _ k

/-- Telescoping operator identity `(1 - α • S) ^ n + (neumannPartialSum S α n) * S = 1`. -/
theorem one_sub_smul_pow_add_neumannPartialSum_mul (S : H →L[𝕜] H) (α : 𝕜) (n : ℕ) :
    ((1 : H →L[𝕜] H) - α • S) ^ n + neumannPartialSum S α n * S = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [neumannPartialSum_succ, add_mul, pow_succ, smul_mul_assoc]
    calc ((1 : H →L[𝕜] H) - α • S) ^ n * (1 - α • S) +
          (neumannPartialSum S α n * S + α • (((1 : H →L[𝕜] H) - α • S) ^ n * S))
        = ((1 : H →L[𝕜] H) - α • S) ^ n + neumannPartialSum S α n * S := by
          rw [mul_sub, mul_one, mul_smul_comm]
          abel
      _ = 1 := ih

/-- Telescoping operator identity `(1 - α • S) ^ n + S * (neumannPartialSum S α n) = 1`. -/
theorem one_sub_smul_pow_add_mul_neumannPartialSum (S : H →L[𝕜] H) (α : 𝕜) (n : ℕ) :
    ((1 : H →L[𝕜] H) - α • S) ^ n + S * neumannPartialSum S α n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [neumannPartialSum_succ, mul_add, pow_succ', mul_smul_comm]
    calc (1 - α • S) * ((1 : H →L[𝕜] H) - α • S) ^ n +
          (S * neumannPartialSum S α n + α • (S * ((1 : H →L[𝕜] H) - α • S) ^ n))
        = ((1 : H →L[𝕜] H) - α • S) ^ n + S * neumannPartialSum S α n := by
          rw [sub_mul, one_mul, smul_mul_assoc]
          abel
      _ = 1 := ih

/-- Operator Richardson iteration `y_0 = 0`, `y_{n+1} = y_n + α • S (x - y_n)` reconstructing `x`
from `S x` via step size `α : 𝕜`. -/
def richardsonIter (S : H →L[𝕜] H) (α : 𝕜) (x : H) : ℕ → H
  | 0 => 0
  | n + 1 => richardsonIter S α x n + α • S (x - richardsonIter S α x n)

@[simp, grind =]
theorem richardsonIter_zero (S : H →L[𝕜] H) (α : 𝕜) (x : H) :
    richardsonIter S α x 0 = 0 := by rfl

@[simp, grind =]
theorem richardsonIter_succ (S : H →L[𝕜] H) (α : 𝕜) (x : H) (n : ℕ) :
    richardsonIter S α x (n + 1) =
      richardsonIter S α x n + α • S (x - richardsonIter S α x n) := by rfl

/-- First Richardson iterate `richardsonIter S α x 1 = α • S x`. -/
theorem richardsonIter_one (S : H →L[𝕜] H) (α : 𝕜) (x : H) :
    richardsonIter S α x 1 = α • S x := by
  simp

/-- **Exact error power identity**: for every `n : ℕ`,
`x - richardsonIter S α x n = (((1 : H →L[𝕜] H) - α • S) ^ n) x`. -/
theorem sub_richardsonIter_eq_pow (S : H →L[𝕜] H) (α : 𝕜) (x : H) (n : ℕ) :
    x - richardsonIter S α x n = (((1 : H →L[𝕜] H) - α • S) ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [richardsonIter_succ, sub_add_eq_sub_sub, ih, pow_succ', mul_apply_eq_comp]
    rfl

/-- **Neumann partial-sum identity**: for every `n : ℕ`,
`richardsonIter S α x n = (neumannPartialSum S α n) (S x)`. -/
theorem richardsonIter_eq_neumannPartialSum_apply (S : H →L[𝕜] H) (α : 𝕜) (x : H) (n : ℕ) :
    richardsonIter S α x n = (neumannPartialSum S α n) (S x) := by
  have htel := DFunLike.congr_fun (one_sub_smul_pow_add_neumannPartialSum_mul S α n) x
  rw [add_apply, mul_apply_eq_comp, one_apply_eq_self, ← sub_richardsonIter_eq_pow S α x n] at htel
  calc richardsonIter S α x n
      = x - (x - richardsonIter S α x n) := (sub_sub_cancel x _).symm
    _ = ((x - richardsonIter S α x n) + (neumannPartialSum S α n) (S x)) -
          (x - richardsonIter S α x n) := by rw [htel]
    _ = (neumannPartialSum S α n) (S x) := add_sub_cancel_left _ _

section Complete

variable [CompleteSpace H]

/-- When `‖1 - α • S‖ < 1`, the scaled operator `α • S` is invertible in `H →L[𝕜] H`. -/
theorem isUnit_smul_of_opNorm_one_sub_smul_lt_one {S : H →L[𝕜] H} {α : 𝕜}
    (h : ‖(1 : H →L[𝕜] H) - α • S‖ < 1) : IsUnit (α • S) := by
  have heq : α • S = (1 : H →L[𝕜] H) - ((1 : H →L[𝕜] H) - α • S) := (sub_sub_self _ _).symm
  rw [heq]
  exact isUnit_one_sub_of_norm_lt_one h

/-- When `‖1 - α • S‖ < 1`, the operator `S` is invertible in `H →L[𝕜] H`. -/
theorem isUnit_of_opNorm_one_sub_smul_lt_one {S : H →L[𝕜] H} {α : 𝕜}
    (h : ‖(1 : H →L[𝕜] H) - α • S‖ < 1) : IsUnit S := by
  obtain ⟨u, hu⟩ := isUnit_smul_of_opNorm_one_sub_smul_lt_one h
  refine isUnit_iff_exists.mpr ⟨α • ↑u⁻¹, ?_, ?_⟩
  · calc S * (α • (↑u⁻¹ : H →L[𝕜] H)) = (α • S) * ↑u⁻¹ := by rw [mul_smul_comm, smul_mul_assoc]
      _ = (u : H →L[𝕜] H) * ↑u⁻¹ := by rw [hu]
      _ = 1 := u.mul_inv
  · calc (α • (↑u⁻¹ : H →L[𝕜] H)) * S = ↑u⁻¹ * (α • S) := by rw [smul_mul_assoc, mul_smul_comm]
      _ = ↑u⁻¹ * (u : H →L[𝕜] H) := by rw [hu]
      _ = 1 := u.inv_mul

/-- **Neumann series convergence**: when `‖1 - α • S‖ < 1` on a complete space `H`,
`∑' n : ℕ, α • (1 - α • S) ^ n` converges unconditionally in operator norm to `Ring.inverse S`. -/
theorem hasSum_smul_one_sub_smul_pow {S : H →L[𝕜] H} {α : 𝕜}
    (h : ‖(1 : H →L[𝕜] H) - α • S‖ < 1) :
    HasSum (fun n : ℕ ↦ α • ((1 : H →L[𝕜] H) - α • S) ^ n) (Ring.inverse S) := by
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - α • S
  have hgeom : HasSum (fun n : ℕ ↦ T ^ n) (Ring.inverse ((1 : H →L[𝕜] H) - T)) :=
    hasSum_geom_series_inverse T h
  have hsmul : HasSum (fun n : ℕ ↦ α • T ^ n) (α • Ring.inverse (α • S)) := by
    have hs := hgeom.const_smul α
    rwa [sub_sub_self] at hs
  suffices hinv : α • Ring.inverse (α • S) = Ring.inverse S by rwa [hinv] at hsmul
  have hu : IsUnit S := isUnit_of_opNorm_one_sub_smul_lt_one h
  have huα : IsUnit (α • S) := isUnit_smul_of_opNorm_one_sub_smul_lt_one h
  have hmul : (α • Ring.inverse (α • S)) * S = 1 := by
    rw [smul_mul_assoc, ← mul_smul_comm]
    exact Ring.inverse_mul_cancel (α • S) huα
  calc α • Ring.inverse (α • S)
      = ((α • Ring.inverse (α • S)) * S) * Ring.inverse S := by
          rw [mul_assoc, Ring.mul_inverse_cancel S hu, mul_one]
    _ = Ring.inverse S := by rw [hmul, one_mul]

end Complete

end RichardsonNeumann

end PaperLib.ContinuousLinearMap

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace _root_.ContinuousLinearMap

/-! ### Classical Duffin--Schaeffer / Gröchenig frame algorithm -/

section FrameAlgorithm

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

section Bessel

variable {v : ι → H} {B : ℝ}

/-- Classical frame algorithm iterates
`y_n = PaperLib.ContinuousLinearMap.richardsonIter hv.frameCLM (α : 𝕜) x n` associated with a
`B`-Bessel family `v : ι → H`, step size `α : ℝ`, and target vector `x : H`. -/
def IsBesselFamily.frameAlgorithmIter (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) (n : ℕ) : H :=
  PaperLib.ContinuousLinearMap.richardsonIter hv.frameCLM (α : 𝕜) x n

/-- Definitional equation for `PaperLib.InnerProductSpace.IsBesselFamily.frameAlgorithmIter`. -/
theorem IsBesselFamily.frameAlgorithmIter_def (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) (n : ℕ) :
    IsBesselFamily.frameAlgorithmIter hv α x n =
      PaperLib.ContinuousLinearMap.richardsonIter hv.frameCLM (α : 𝕜) x n := by rfl

@[simp, grind =]
theorem IsBesselFamily.frameAlgorithmIter_zero (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) :
    IsBesselFamily.frameAlgorithmIter hv α x 0 = 0 := by rfl

/-- Step recurrence `y_{n+1} = y_n + (α : 𝕜) • S_v (x - y_n)` of the frame algorithm. -/
theorem IsBesselFamily.frameAlgorithmIter_succ (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H)
    (n : ℕ) :
    IsBesselFamily.frameAlgorithmIter hv α x (n + 1) =
      IsBesselFamily.frameAlgorithmIter hv α x n +
        (α : 𝕜) • hv.frameCLM (x - IsBesselFamily.frameAlgorithmIter hv α x n) := by rfl

/-- First iterate `y_1 = (α : 𝕜) • S_v x` of the frame algorithm. -/
theorem IsBesselFamily.frameAlgorithmIter_one (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H) :
    IsBesselFamily.frameAlgorithmIter hv α x 1 = (α : 𝕜) • hv.frameCLM x :=
  PaperLib.ContinuousLinearMap.richardsonIter_one hv.frameCLM (α : 𝕜) x

/-- Neumann partial-sum representation
`y_n = (PaperLib.ContinuousLinearMap.neumannPartialSum S_v (α : 𝕜) n) (S_v x)` of the frame
algorithm iterates from frame-operator data `S_v x`. -/
theorem IsBesselFamily.frameAlgorithmIter_eq_neumannPartialSum_apply (hv : IsBesselFamily 𝕜 v B)
    (α : ℝ) (x : H) (n : ℕ) :
    IsBesselFamily.frameAlgorithmIter hv α x n =
      (PaperLib.ContinuousLinearMap.neumannPartialSum hv.frameCLM (α : 𝕜) n) (hv.frameCLM x) :=
  PaperLib.ContinuousLinearMap.richardsonIter_eq_neumannPartialSum_apply hv.frameCLM (α : 𝕜) x n

/-- Residual power identity `x - y_n = (((1 : H →L[𝕜] H) - (α : 𝕜) • S_v) ^ n) x`. -/
theorem IsBesselFamily.sub_frameAlgorithmIter_eq_pow (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H)
    (n : ℕ) :
    x - IsBesselFamily.frameAlgorithmIter hv α x n =
      (((1 : H →L[𝕜] H) - (α : 𝕜) • hv.frameCLM) ^ n) x :=
  PaperLib.ContinuousLinearMap.sub_richardsonIter_eq_pow hv.frameCLM (α : 𝕜) x n

/-- Unconditional series expansion of the `(n + 1)`-th frame algorithm increment:
`∑' j, ((α : 𝕜) * ⟪v j, x - y_n⟫_𝕜) • v j = y_{n+1} - y_n`. -/
theorem IsBesselFamily.hasSum_frameAlgorithmIter_step (hv : IsBesselFamily 𝕜 v B) (α : ℝ) (x : H)
    (n : ℕ) :
    HasSum (fun j ↦ ((α : 𝕜) * ⟪v j, x - IsBesselFamily.frameAlgorithmIter hv α x n⟫_𝕜) • v j)
      (IsBesselFamily.frameAlgorithmIter hv α x (n + 1) -
        IsBesselFamily.frameAlgorithmIter hv α x n) := by
  set r : H := x - IsBesselFamily.frameAlgorithmIter hv α x n
  have hsyn := hv.hasSum_synthesisCLM (hv.analysisCLM r)
  rw [← hv.frameCLM_apply] at hsyn
  have hsmul := hsyn.const_smul (α : 𝕜)
  rw [IsBesselFamily.frameAlgorithmIter_succ hv, add_sub_cancel_left]
  refine hsmul.congr_fun fun j ↦ ?_
  rw [hv.analysisCLM_apply, smul_smul]

end Bessel

section HilbertFrame

variable {v : ι → H} {A B : ℝ}

/-- Operator-norm bound `‖1 - (α : 𝕜) • S_v‖ ≤ frameRelaxationFactor A B α` for the frame operator
of an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le (hf : IsHilbertFrame 𝕜 v A B) (α : ℝ) :
    ‖(1 : H →L[𝕜] H) - (α : 𝕜) • hf.isBesselFamily.frameCLM‖ ≤
      frameRelaxationFactor A B α := by
  obtain ⟨_, _, hbounds⟩ := isHilbertFrame_iff.mp hf
  exact PaperLib.ContinuousLinearMap.opNorm_one_sub_smul_le_of_formBounds
    hf.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric
    (fun x ↦ by rw [hf.isBesselFamily.re_inner_frameCLM_self]; exact (hbounds x).2.1)
    (fun x ↦ by rw [hf.isBesselFamily.re_inner_frameCLM_self]; exact (hbounds x).2.2) α

/-- Optimal-parameter operator-norm bound
`‖1 - ((2 / (A + B) : ℝ) : 𝕜) • S_v‖ ≤ (B - A) / (B + A)` for an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.opNorm_one_sub_opt_smul_frameCLM_le (hf : IsHilbertFrame 𝕜 v A B) :
    ‖(1 : H →L[𝕜] H) - ((2 / (A + B) : ℝ) : 𝕜) • hf.isBesselFamily.frameCLM‖ ≤
      (B - A) / (B + A) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  exact (IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le hf (2 / (A + B))).trans_eq
    (frameRelaxationFactor_opt (by linarith) hAB)

/-- Ambient-norm error bound `‖x - y_n‖ ≤ frameRelaxationFactor A B α ^ n * ‖x‖` for the frame
algorithm of an `(A, B)`-Hilbert frame. -/
theorem IsHilbertFrame.norm_sub_frameAlgorithmIter_le (hf : IsHilbertFrame 𝕜 v A B) (α : ℝ)
    (x : H) (n : ℕ) :
    ‖x - IsBesselFamily.frameAlgorithmIter hf.isBesselFamily α x n‖ ≤
      frameRelaxationFactor A B α ^ n * ‖x‖ := by
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - (α : 𝕜) • hf.isBesselFamily.frameCLM
  rw [IsBesselFamily.sub_frameAlgorithmIter_eq_pow hf.isBesselFamily]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖T ((T ^ n) x)‖ ≤ ‖T‖ * ‖(T ^ n) x‖ := T.le_opNorm _
      _ ≤ frameRelaxationFactor A B α * ‖(T ^ n) x‖ :=
        mul_le_mul_of_nonneg_right
          (IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le hf α) (norm_nonneg _)
      _ ≤ frameRelaxationFactor A B α * (frameRelaxationFactor A B α ^ n * ‖x‖) :=
        mul_le_mul_of_nonneg_left ih (frameRelaxationFactor_nonneg A B α)
      _ = (frameRelaxationFactor A B α * frameRelaxationFactor A B α ^ n) * ‖x‖ := by ring

/-- Frame-seminorm (`S_v.deformedNorm`) error bound for the frame algorithm of an `(A, B)`-Hilbert
frame: `S_v.deformedNorm (x - y_n) ≤ frameRelaxationFactor A B α ^ n * S_v.deformedNorm x`. -/
theorem IsHilbertFrame.deformedNorm_sub_frameAlgorithmIter_le (hf : IsHilbertFrame 𝕜 v A B)
    (α : ℝ) (x : H) (n : ℕ) :
    hf.isBesselFamily.frameCLM.deformedNorm
        (x - IsBesselFamily.frameAlgorithmIter hf.isBesselFamily α x n) ≤
      frameRelaxationFactor A B α ^ n * hf.isBesselFamily.frameCLM.deformedNorm x := by
  set S := hf.isBesselFamily.frameCLM
  set T : H →L[𝕜] H := (1 : H →L[𝕜] H) - (α : 𝕜) • S
  have hS0 : 0 ≤ S :=
    _root_.ContinuousLinearMap.nonneg_iff_isPositive.mpr hf.isBesselFamily.isPositive_frameCLM
  rw [IsBesselFamily.sub_frameAlgorithmIter_eq_pow hf.isBesselFamily]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc S.deformedNorm (T ((T ^ n) x))
        ≤ frameRelaxationFactor A B α * S.deformedNorm ((T ^ n) x) :=
          (PaperLib.ContinuousLinearMap.deformedNorm_one_sub_smul_le hS0 α ((T ^ n) x)).trans
            (mul_le_mul_of_nonneg_right
              (IsHilbertFrame.opNorm_one_sub_smul_frameCLM_le hf α) (S.deformedNorm_nonneg _))
      _ ≤ frameRelaxationFactor A B α *
            (frameRelaxationFactor A B α ^ n * S.deformedNorm x) :=
          mul_le_mul_of_nonneg_left ih (frameRelaxationFactor_nonneg A B α)
      _ = (frameRelaxationFactor A B α * frameRelaxationFactor A B α ^ n) *
            S.deformedNorm x := by ring

/-- **Classical frame algorithm convergence (Duffin--Schaeffer / Gröchenig)**: for any
`(A, B)`-Hilbert frame `v` in a complete space `H` and any relaxation parameter `0 < α < 2 / B`,
`IsBesselFamily.frameAlgorithmIter hv α x n` converges in norm to `x` as `n → ∞`. -/
theorem IsHilbertFrame.tendsto_frameAlgorithmIter (hf : IsHilbertFrame 𝕜 v A B) {α : ℝ}
    (hα₀ : 0 < α) (hαB : α < 2 / B) (x : H) :
    Tendsto (IsBesselFamily.frameAlgorithmIter hf.isBesselFamily α x) atTop (𝓝 x) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hlt : frameRelaxationFactor A B α < 1 :=
    (frameRelaxationFactor_lt_one_iff hA hAB).mpr ⟨hα₀, hαB⟩
  have hnorm_zero :
      Tendsto (fun n ↦ ‖x - IsBesselFamily.frameAlgorithmIter hf.isBesselFamily α x n‖)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (IsHilbertFrame.norm_sub_frameAlgorithmIter_le hf α x) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (frameRelaxationFactor_nonneg A B α) hlt).mul_const ‖x‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev] using hnorm_zero

/-- Optimal-parameter ambient-norm error bound at `α = 2 / (A + B)`:
`‖x - y_n‖ ≤ ((B - A) / (B + A)) ^ n * ‖x‖`. -/
theorem IsHilbertFrame.norm_sub_frameAlgorithmIter_opt_le (hf : IsHilbertFrame 𝕜 v A B) (x : H)
    (n : ℕ) :
    ‖x - IsBesselFamily.frameAlgorithmIter hf.isBesselFamily (2 / (A + B)) x n‖ ≤
      ((B - A) / (B + A)) ^ n * ‖x‖ := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have h := IsHilbertFrame.norm_sub_frameAlgorithmIter_le hf (2 / (A + B)) x n
  rwa [frameRelaxationFactor_opt (by linarith) hAB] at h

/-- Optimal-parameter `S_v`-deformed seminorm error bound at `α = 2 / (A + B)`:
`S_v.deformedNorm (x - y_n) ≤ ((B - A) / (B + A)) ^ n * S_v.deformedNorm x`. -/
theorem IsHilbertFrame.deformedNorm_sub_frameAlgorithmIter_opt_le (hf : IsHilbertFrame 𝕜 v A B)
    (x : H) (n : ℕ) :
    hf.isBesselFamily.frameCLM.deformedNorm
        (x - IsBesselFamily.frameAlgorithmIter hf.isBesselFamily (2 / (A + B)) x n) ≤
      ((B - A) / (B + A)) ^ n * hf.isBesselFamily.frameCLM.deformedNorm x := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have h := IsHilbertFrame.deformedNorm_sub_frameAlgorithmIter_le hf (2 / (A + B)) x n
  rwa [frameRelaxationFactor_opt (by linarith) hAB] at h

/-- Convergence of the optimal-parameter frame algorithm `α = 2 / (A + B)` to `x`. -/
theorem IsHilbertFrame.tendsto_frameAlgorithmIter_opt (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    Tendsto (IsBesselFamily.frameAlgorithmIter hf.isBesselFamily (2 / (A + B)) x) atTop (𝓝 x) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB : 0 < B := hA.trans_le hAB
  have hsum : 0 < A + B := by linarith
  refine IsHilbertFrame.tendsto_frameAlgorithmIter hf (div_pos zero_lt_two hsum) ?_ x
  exact div_lt_div_of_pos_left zero_lt_two hB (by linarith)

end HilbertFrame

end FrameAlgorithm

/-! ### Non-vacuity and boundary-sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Concrete anisotropic orthogonal frame `(e₀, 2 e₁)` on `EuclideanSpace ℂ (Fin 2)` with exact
frame bounds `A = 1` and `B = 4` (optimal step size `α = 2 / 5` and contraction rate `3 / 5`). -/
def anisotropicDiagTwoFrame : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 2

private lemma inner_anisotropicDiagTwoFrame_zero (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪anisotropicDiagTwoFrame 0, x⟫_ℂ = x 0 := by
  simp [anisotropicDiagTwoFrame, PiLp.inner_apply]

private lemma inner_anisotropicDiagTwoFrame_one (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪anisotropicDiagTwoFrame 1, x⟫_ℂ = 2 * x 1 := by
  simp [anisotropicDiagTwoFrame, PiLp.inner_apply, map_ofNat, mul_comm]

/-- The family `anisotropicDiagTwoFrame` is a `(1, 4)`-Hilbert frame on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isHilbertFrame_anisotropicDiagTwoFrame :
    IsHilbertFrame ℂ anisotropicDiagTwoFrame 1 4 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Fin.sum_univ_two, inner_anisotropicDiagTwoFrame_zero,
    inner_anisotropicDiagTwoFrame_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h2 : ‖(2 : ℂ) * x 1‖ ^ 2 = 4 * ‖x 1‖ ^ 2 := by
    rw [norm_mul, RCLike.norm_ofNat, mul_pow]; norm_num
  rw [h2]
  exact ⟨by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖],
    by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩

private lemma frameCLM_anisotropicDiagTwoFrame_apply (x : EuclideanSpace ℂ (Fin 2)) :
    isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily.frameCLM x =
      x 0 • EuclideanSpace.single 0 (1 : ℂ) + (4 * x 1) • EuclideanSpace.single 1 (1 : ℂ) := by
  rw [isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily.frameCLM_apply_eq_tauCeti_frameOperator,
    TauCeti.frameOperator_apply, Fin.sum_univ_two, inner_anisotropicDiagTwoFrame_zero,
    inner_anisotropicDiagTwoFrame_one]
  ext i
  fin_cases i
  · simp [anisotropicDiagTwoFrame]
  · simp [anisotropicDiagTwoFrame]; ring

/-- Strict convergence of the frame algorithm on `anisotropicDiagTwoFrame` for every step size
`0 < α < 1 / 2`. -/
theorem tendsto_frameAlgorithmIter_anisotropicDiagTwoFrame {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1 / 2) (x : EuclideanSpace ℂ (Fin 2)) :
    Tendsto
      (IsBesselFamily.frameAlgorithmIter isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily α x)
      atTop (𝓝 x) :=
  IsHilbertFrame.tendsto_frameAlgorithmIter
    isHilbertFrame_anisotropicDiagTwoFrame hα₀ (by linarith) x

/-- Optimal-parameter geometric convergence bound `(3 / 5) ^ n * ‖x‖` at `α = 2 / 5` on
`anisotropicDiagTwoFrame`. -/
theorem norm_sub_frameAlgorithmIter_anisotropicDiagTwoFrame_opt_le
    (x : EuclideanSpace ℂ (Fin 2)) (n : ℕ) :
    ‖x - IsBesselFamily.frameAlgorithmIter
        isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily (2 / 5) x n‖ ≤
      (3 / 5 : ℝ) ^ n * ‖x‖ := by
  have h := IsHilbertFrame.norm_sub_frameAlgorithmIter_opt_le
    isHilbertFrame_anisotropicDiagTwoFrame x n
  rwa [show (2 / (1 + 4) : ℝ) = 2 / 5 by norm_num,
    show ((4 - 1) / (4 + 1) : ℝ) = 3 / 5 by norm_num] at h

/-- **Sharpness at the upper step-size threshold `α = 2 / B = 1 / 2`**: on
`anisotropicDiagTwoFrame` (`A = 1`, `B = 4`), the residual of `e₁` at `α = 1 / 2` has constant
unit norm `‖e₁ - y_n‖ = 1` for every `n : ℕ` (`e₁ - y_n = (-1) ^ n • e₁`). -/
theorem norm_sub_frameAlgorithmIter_anisotropicDiagTwoFrame_boundary (n : ℕ) :
    ‖(EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) -
      IsBesselFamily.frameAlgorithmIter isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily
        (1 / 2) (EuclideanSpace.single 1 1) n‖ = 1 := by
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hFe₁ : isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily.frameCLM e₁ =
      (4 : ℂ) • e₁ := by
    rw [frameCLM_anisotropicDiagTwoFrame_apply]
    ext i; fin_cases i <;> simp [e₁]
  have hres : ∀ k : ℕ, e₁ -
      IsBesselFamily.frameAlgorithmIter isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily
        (1 / 2) e₁ k = ((-1 : ℂ) ^ k) • e₁ := by
    intro k
    induction k with
    | zero => simp [e₁]
    | succ k ih =>
      rw [IsBesselFamily.frameAlgorithmIter_succ, sub_add_eq_sub_sub, ih, map_smul, hFe₁,
        smul_smul, smul_smul, ← sub_smul]
      congr 1
      push_cast
      rw [pow_succ]
      ring
  change ‖e₁ - IsBesselFamily.frameAlgorithmIter
    isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily (1 / 2) e₁ n‖ = 1
  rw [hres n, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  simp [e₁]

/-- **Failure of convergence at the upper boundary `α = 2 / B = 1 / 2`**: the frame algorithm
iterates of `e₁` on `anisotropicDiagTwoFrame` at `α = 1 / 2` do not converge to `e₁`. -/
theorem not_tendsto_frameAlgorithmIter_anisotropicDiagTwoFrame_boundary :
    ¬ Tendsto (IsBesselFamily.frameAlgorithmIter
        isHilbertFrame_anisotropicDiagTwoFrame.isBesselFamily (1 / 2)
        (EuclideanSpace.single 1 1)) atTop (𝓝 (EuclideanSpace.single 1 1)) := by
  intro htend
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend
  have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    refine htend.congr fun n ↦ ?_
    rw [norm_sub_rev]
    exact norm_sub_frameAlgorithmIter_anisotropicDiagTwoFrame_boundary n
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)

end Witnesses

end PaperLib.InnerProductSpace
