module

public import PaperLib.Probability.VariationalSPDE.GalerkinBasis

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Regularized Mollified and Radially Cut-Off Galerkin Coefficients

Forcing-truncated, product-tent-mollified, and radially cut-off finite-dimensional Galerkin
coefficients `(b̂_m, σ̂_m)` and `(b^{(m, M)}, σ^{(m, M)})` on `galerkinHilbert ι d n`, proving
exact monotonicity with identical shift `K`, uniform-in-`m` coercivity and `L^q`/`L^2` growth,
uniform-in-`M` coercivity, global Lipschitz and uniform boundedness of the cut-off coefficients,
and pointwise convergence `(b̂_m, σ̂_m) → (b_n, σ_n)` as `m → ∞`.

## Main declarations

* `powerDissip`, `regRawDrift`, `regRawCol`, `regMollDrift`, `regMollCol`, `regMollDiff`,
  `regCutDrift`, `regCutDiff`, `hsToColumns_regMollDiff`
* `regMoll_monotone`, `regMoll_and_regCut_estimates`, `regCut_lipschitz_bounded_progressive`,
  `regMoll_tendsto_pointwise`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology lp

namespace ProbabilityTheory

/-! ### Regularized finite-dimensional Galerkin coefficients `(b̂_m, σ̂_m)` and cutoffs -/

section RegularizedGalerkin

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary `p`-monotone dissipative vector `Ψ_p(x) = ‖x‖^{p - 2} • x` on `H_n` (used when
`2 < p` on the forcing-exceedance set `{f > m + 1}` to maintain uniform `p`-coercivity). -/
noncomputable def powerDissip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (x : E) : E :=
  (‖x‖ ^ (p - 2)) • x

theorem continuous_powerDissip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) : Continuous (powerDissip (E := E) p) := by
  unfold powerDissip
  exact (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).smul continuous_id

theorem inner_powerDissip_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) (x : E) : ⟪powerDissip p x, x⟫_ℝ = ‖x‖ ^ p := by
  unfold powerDissip
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · rw [← hx0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_two, ← Real.rpow_add hxpos, sub_add_cancel]

theorem norm_powerDissip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) (x : E) : ‖powerDissip p x‖ = ‖x‖ ^ (p - 1) := by
  unfold powerDissip
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · rw [← hx0, Real.zero_rpow (by linarith), mul_zero, Real.zero_rpow (by linarith)]
  · conv_lhs => rhs; rw [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hxpos]
    congr 1; ring

theorem inner_powerDissip_sub_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 < p) (x y : E) : 0 ≤ ⟪powerDissip p x - powerDissip p y, x - y⟫_ℝ := by
  have hexp : ⟪powerDissip p x - powerDissip p y, x - y⟫_ℝ =
      ‖x‖ ^ p + ‖y‖ ^ p - (‖x‖ ^ (p - 2) + ‖y‖ ^ (p - 2)) * ⟪x, y⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_powerDissip_self hp x,
      inner_powerDissip_self hp y]
    unfold powerDissip
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm y x]
    ring
  rw [hexp]
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hnn : 0 ≤ ‖x‖ ^ (p - 2) + ‖y‖ ^ (p - 2) :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hmul : (‖x‖ ^ (p - 2) + ‖y‖ ^ (p - 2)) * ⟪x, y⟫_ℝ ≤
      (‖x‖ ^ (p - 2) + ‖y‖ ^ (p - 2)) * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs hnn
  have hfact : ‖x‖ ^ p + ‖y‖ ^ p - (‖x‖ ^ (p - 2) + ‖y‖ ^ (p - 2)) * (‖x‖ * ‖y‖) =
      (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) * (‖x‖ - ‖y‖) := by
    have hxp : ‖x‖ ^ p = ‖x‖ ^ (p - 1) * ‖x‖ := by
      rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · conv_rhs => rhs; rw [← Real.rpow_one ‖x‖]
        rw [← Real.rpow_add hpos, sub_add_cancel]
    have hyp : ‖y‖ ^ p = ‖y‖ ^ (p - 1) * ‖y‖ := by
      rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · conv_rhs => rhs; rw [← Real.rpow_one ‖y‖]
        rw [← Real.rpow_add hpos, sub_add_cancel]
    have hx2 : ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 1) := by
      rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
      · conv_lhs => rhs; rw [← Real.rpow_one ‖x‖]
        rw [← Real.rpow_add hpos]; congr 1; ring
    have hy2 : ‖y‖ ^ (p - 2) * ‖y‖ = ‖y‖ ^ (p - 1) := by
      rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
      · conv_lhs => rhs; rw [← Real.rpow_one ‖y‖]
        rw [← Real.rpow_add hpos]; congr 1; ring
    have hcalc : (‖x‖ ^ (p - 2) + ‖y‖ ^ (p - 2)) * (‖x‖ * ‖y‖) =
        (‖x‖ ^ (p - 2) * ‖x‖) * ‖y‖ + (‖y‖ ^ (p - 2) * ‖y‖) * ‖x‖ := by ring
    rw [hcalc, hx2, hy2, hxp, hyp]; ring
  have hmon : 0 ≤ (‖x‖ ^ (p - 1) - ‖y‖ ^ (p - 1)) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖y‖ ‖x‖ with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)))
        (sub_nonneg.mpr hle)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) hle (by linarith))) (sub_nonpos.mpr hle)
  linarith

/-- Forcing-truncated Galerkin drift on `H_n` (with dissipative completion on `{f > m + 1}`
when `2 < p`). -/
noncomputable def regRawDrift (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (p θ : ℝ) (f : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : galerkinHilbert ι d n :=
  if f t ω ≤ (m + 1 : ℝ) then galerkinDriftVec ι hι_inj d n (A t ω) x
  else if 2 < p then -((θ * ‖galerkinLift ι hι_inj d n‖ ^ p) • powerDissip p x)
  else 0

/-- Forcing-truncated Galerkin diffusion column map `H_n → ℓ²(κ, H_n)`. -/
noncomputable def regRawCol (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H)
    (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (f : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : ℓ²(κ, galerkinHilbert ι d n) :=
  if f t ω ≤ (m + 1 : ℝ) then hsToColumns e (galerkinDiffOp ι hι_inj d n (B t ω) x) else 0

/-- Mollified Galerkin drift `b̂_m` on `H_n` with radius `ε_m = (m + 1)⁻¹`. -/
noncomputable def regMollDrift (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (p θ : ℝ) (f : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : galerkinHilbert ι d n :=
  mollifyH (1 / (m + 1 : ℝ)) (regRawDrift ι hι_inj d n A p θ f m t ω) x

/-- Mollified Galerkin diffusion column map `ĝ_m : H_n → ℓ²(κ, H_n)`. -/
noncomputable def regMollCol (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H)
    (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (f : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : ℓ²(κ, galerkinHilbert ι d n) :=
  mollifyH (1 / (m + 1 : ℝ)) (regRawCol e ι hι_inj d n B f m t ω) x

/-- Mollified Galerkin diffusion operator `σ̂_m = columnOperator e ∘ ĝ_m : U →L[ℝ] H_n`. -/
noncomputable def regMollDiff (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H)
    (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (f : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : U →L[ℝ] galerkinHilbert ι d n :=
  e.columnOperator (regMollCol e ι hι_inj d n B f m t ω x)

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
@[simp]
theorem hsToColumns_regMollDiff (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H)
    (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (f : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) :
    hsToColumns e (regMollDiff e ι hι_inj d n B f m t ω x) =
      regMollCol e ι hι_inj d n B f m t ω x :=
  hsToColumns_columnOperator e _

/-- Radially cut-off mollified Galerkin drift `b^{(m, M)}(x) = η_M(‖x‖) • b̂_m(x)`. -/
noncomputable def regCutDrift (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (p θ : ℝ) (f : ℝ≥0 → Ω → ℝ) (m : ℕ) (M : ℝ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : galerkinHilbert ι d n :=
  radialCutoff M ‖x‖ • regMollDrift ι hι_inj d n A p θ f m t ω x

/-- Radially cut-off mollified Galerkin diffusion `σ^{(m, M)}(x) = η_M(‖x‖) • σ̂_m(x)`. -/
noncomputable def regCutDiff (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H)
    (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (B : ℝ≥0 → Ω → V → (U →L[ℝ] H)) (f : ℝ≥0 → Ω → ℝ) (m : ℕ) (M : ℝ)
    (t : ℝ≥0) (ω : Ω) (x : galerkinHilbert ι d n) : U →L[ℝ] galerkinHilbert ι d n :=
  radialCutoff M ‖x‖ • regMollDiff e ι hι_inj d n B f m t ω x

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
theorem regCut_eq_regMoll_of_norm_le (e : HilbertBasis κ ℝ U) (ι : V →L[ℝ] H)
    (hι_inj : Function.Injective ι) (d : ℕ → V) (n : ℕ)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H))
    (p θ : ℝ) (f : ℝ≥0 → Ω → ℝ) (m : ℕ) {M : ℝ} (t : ℝ≥0) (ω : Ω)
    {x : galerkinHilbert ι d n} (hx : ‖x‖ ≤ M) :
    regCutDrift ι hι_inj d n A p θ f m M t ω x = regMollDrift ι hι_inj d n A p θ f m t ω x ∧
      regCutDiff e ι hι_inj d n B f m M t ω x = regMollDiff e ι hι_inj d n B f m t ω x := by
  rw [regCutDrift, regCutDiff, radialCutoff_eq_one_of_le hx, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

omit [TopologicalSpace.SeparableSpace U] in
theorem continuous_regRaw {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V}
    {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)} {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    Continuous (regRawDrift ι hadm.injective_embed d n A p θ f m t ω) ∧
      Continuous (regRawCol e ι hadm.injective_embed d n B f m t ω) := by
  constructor
  · unfold regRawDrift
    split_ifs with h1 h2
    · exact continuous_galerkinDriftVec ι hadm.injective_embed d n hadm.one_lt_exp
        (hadm.forcing_nonneg ht ω) hadm.growthConst_nonneg (hadm.isHemicontinuous ht ω)
        (hadm.isVariationalMonotone ht ω) (hadm.growth_bound ht ω)
    · exact ((continuous_powerDissip (E := galerkinHilbert ι d n) h2).const_smul
        (θ * ‖galerkinLift ι hadm.injective_embed d n‖ ^ p)).neg
    · exact continuous_const
  · unfold regRawCol
    split_ifs with h1
    · exact continuous_hsToColumns_galerkinDiffOp e ι hadm.injective_embed d n hadm.one_lt_exp
        (hadm.forcing_nonneg ht ω) hadm.growthConst_nonneg (hadm.isVariationalMonotone ht ω)
        (hadm.growth_bound ht ω)
    · exact continuous_const

omit [CompleteSpace H] in
theorem isStronglyProgressiveOn_regRaw {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) (x : galerkinHilbert ι d n) :
    IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ regRawDrift ι hadm.injective_embed d n A p θ f m t ω x) ∧
      IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ regRawCol e ι hadm.injective_embed d n B f m t ω x) := by
  have hS : ∀ t ≤ T, MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
      {q : Iic t × Ω | f q.1.1 q.2 ≤ (m + 1 : ℝ)} := fun t ht ↦
    (hadm.isStronglyProgressiveOn_forcing t ht).measurable measurableSet_Iic
  have hA_prog : ∀ u w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω u w) := fun u w ↦
    hadm.isStronglyProgressiveOn_drift_comp (isStronglyProgressiveOn_const ℱ T u) w
  have hB_prog : ∀ u : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω u) := fun u ↦
    hadm.isStronglyProgressiveOn_diffusion_comp (isStronglyProgressiveOn_const ℱ T u)
  constructor
  · intro t ht
    exact StronglyMeasurable.ite (hS t ht)
      (isStronglyProgressiveOn_galerkinDriftVec ι hadm.injective_embed d n hA_prog x t ht)
      stronglyMeasurable_const
  · intro t ht
    exact StronglyMeasurable.ite (hS t ht)
      (isStronglyProgressiveOn_hsToColumns_galerkinDiffOp e ι hadm.injective_embed d n hB_prog
        (fun s hs ω u ↦ (hadm.isVariationalMonotone hs ω).isHilbertSchmidt u) x t ht)
      stronglyMeasurable_const

private theorem integrable_tentProd_mul_of_continuous {k : ℕ} {ε : ℝ}
    {φ : (Fin k → ℝ) → ℝ} (hφ : Continuous φ) :
    Integrable (fun z : Fin k → ℝ ↦ tentProd ε z * φ z) :=
  (tentProd_continuous.mul hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K := Set.pi univ (fun _ ↦ Icc (-ε) ε))
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) fun z hz ↦ by
        by_contra hnot; exact hz (by simp [tentProd_eq_zero_of_not_mem hnot]))

private theorem norm_eucLift_le_sqrt_of_mem_box {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (hε1 : ε ≤ 1) {z : Fin (Module.finrank ℝ E) → ℝ}
    (hz : z ∈ Set.pi univ (fun _ ↦ Icc (-ε) ε)) :
    ‖eucLift (E := E) z‖ ≤ Real.sqrt (Module.finrank ℝ E) := by
  have hz1 : ‖z‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hi : z i ∈ Icc (-ε) ε := hz i (mem_univ i)
    simp only [mem_Icc] at hi
    constructor <;> linarith
  exact (norm_eucLift_le z).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hz1)

omit [TopologicalSpace.SeparableSpace U] in
/-- Exact monotonicity of the mollified Galerkin coefficients `(b̂_m, σ̂_m)` with the **identical**
shift constant `K`. -/
theorem regMoll_monotone {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V}
    {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)} {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω)
    (x y : galerkinHilbert ι d n) :
    2 * ⟪regMollDrift ι hadm.injective_embed d n A p θ f m t ω x -
          regMollDrift ι hadm.injective_embed d n A p θ f m t ω y, x - y⟫_ℝ +
        (regMollDiff e ι hadm.injective_embed d n B f m t ω x -
          regMollDiff e ι hadm.injective_embed d n B f m t ω y).hilbertSchmidtNorm ^ 2 ≤
      K * ‖x - y‖ ^ 2 := by
  let Hn := galerkinHilbert ι d n
  let ε : ℝ := 1 / (m + 1 : ℝ)
  have hε : 0 < ε := by positivity
  obtain ⟨hb_cont, hg_cont⟩ := continuous_regRaw hadm e d n m ht ω
  let b := regRawDrift ι hadm.injective_embed d n A p θ f m t ω
  let g := regRawCol e ι hadm.injective_embed d n B f m t ω
  have hraw_mon : ∀ u v : Hn,
      2 * ⟪b u - b v, u - v⟫_ℝ + ‖g u - g v‖ ^ 2 ≤ K * ‖u - v‖ ^ 2 := by
    intro u v
    dsimp only [b, g, regRawDrift, regRawCol]
    split_ifs with h1 h2
    · have hhs_u := isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n (B := B t ω) (x := u)
        ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
      have hhs_v := isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n (B := B t ω) (x := v)
        ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
      have hgnorm : ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) u) -
          hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) v)‖ ≤
          (B t ω (galerkinLift ι hadm.injective_embed d n u) -
            B t ω (galerkinLift ι hadm.injective_embed d n v)).hilbertSchmidtNorm := by
        rw [← e.hilbertSchmidtNorm_columnOperator, map_sub,
          columnOperator_hsToColumns e hhs_u, columnOperator_hsToColumns e hhs_v]
        exact hilbertSchmidtNorm_galerkinDiffOp_sub_le ι hadm.injective_embed d n
          ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
          ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt _)
      have hsq : ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) u) -
          hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) v)‖ ^ 2 ≤
          (B t ω (galerkinLift ι hadm.injective_embed d n u) -
            B t ω (galerkinLift ι hadm.injective_embed d n v)).hilbertSchmidtNorm ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgnorm 2
      have hinner : ⟪galerkinDriftVec ι hadm.injective_embed d n (A t ω) u -
          galerkinDriftVec ι hadm.injective_embed d n (A t ω) v, u - v⟫_ℝ =
          (A t ω (galerkinLift ι hadm.injective_embed d n u) -
            A t ω (galerkinLift ι hadm.injective_embed d n v))
            (galerkinLift ι hadm.injective_embed d n u -
              galerkinLift ι hadm.injective_embed d n v) := by
        rw [inner_sub_left, inner_galerkinDriftVec, inner_galerkinDriftVec, map_sub, sub_apply]
      have hι_eq : ‖ι (galerkinLift ι hadm.injective_embed d n u -
          galerkinLift ι hadm.injective_embed d n v)‖ = ‖u - v‖ := by
        rw [map_sub, embed_galerkinLift, embed_galerkinLift]; rfl
      have hm := (hadm.isVariationalMonotone ht ω).two_mul_sub_add_hilbertSchmidtNorm_sq_le
        (galerkinLift ι hadm.injective_embed d n u) (galerkinLift ι hadm.injective_embed d n v)
      rw [hι_eq] at hm
      linarith
    · rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, neg_sub_neg, ← smul_sub,
        real_inner_smul_left, ← neg_sub (powerDissip p u), inner_neg_left]
      have h1 := inner_powerDissip_sub_nonneg h2 u v
      have h2' : 0 ≤ θ * ‖galerkinLift ι hadm.injective_embed d n‖ ^ p :=
        mul_nonneg hadm.coercivityConst_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      have h3 : 0 ≤ K * ‖u - v‖ ^ 2 := mul_nonneg hadm.monotonicityConst_nonneg (sq_nonneg _)
      nlinarith
    · simp [mul_nonneg hadm.monotonicityConst_nonneg (sq_nonneg _)]
  have hdiff_hs : (regMollDiff e ι hadm.injective_embed d n B f m t ω x -
      regMollDiff e ι hadm.injective_embed d n B f m t ω y).hilbertSchmidtNorm ^ 2 =
      ‖mollifyH ε g x - mollifyH ε g y‖ ^ 2 := by
    unfold regMollDiff regMollCol
    rw [← map_sub, e.hilbertSchmidtNorm_columnOperator]
  rw [hdiff_hs]
  have hsub_b : mollifyH ε b x - mollifyH ε b y =
      ∫ z : Fin (Module.finrank ℝ Hn) → ℝ,
        tentProd ε z • (b (x - eucLift z) - b (y - eucLift z)) := by
    rw [mollifyH_def, mollifyH_def, ← integral_sub (integrable_tentProd_smul ε hb_cont x)
      (integrable_tentProd_smul ε hb_cont y)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  have hsub_g : mollifyH ε g x - mollifyH ε g y =
      ∫ z : Fin (Module.finrank ℝ Hn) → ℝ,
        tentProd ε z • (g (x - eucLift z) - g (y - eucLift z)) := by
    rw [mollifyH_def, mollifyH_def, ← integral_sub (integrable_tentProd_smul ε hg_cont x)
      (integrable_tentProd_smul ε hg_cont y)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  have hb_int : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
      tentProd ε z • (b (x - eucLift z) - b (y - eucLift z))) :=
    ((integrable_tentProd_smul ε hb_cont x).sub (integrable_tentProd_smul ε hb_cont y)).congr
      (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  have hinner_eq : 2 * ⟪mollifyH ε b x - mollifyH ε b y, x - y⟫_ℝ =
      ∫ z : Fin (Module.finrank ℝ Hn) → ℝ,
        tentProd ε z * (2 * ⟪b (x - eucLift z) - b (y - eucLift z), x - y⟫_ℝ) := by
    rw [hsub_b, real_inner_comm (x - y), ← integral_inner hb_int (x - y),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [real_inner_comm, real_inner_smul_left]; ring
  have hjensen : ‖mollifyH ε g x - mollifyH ε g y‖ ^ 2 ≤
      ∫ z : Fin (Module.finrank ℝ Hn) → ℝ,
        tentProd ε z * ‖g (x - eucLift z) - g (y - eucLift z)‖ ^ 2 := by
    rw [hsub_g]
    have hc : Continuous (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        g (x - eucLift z) - g (y - eucLift z)) :=
      (hg_cont.comp (continuous_const.sub continuous_eucLift)).sub
        (hg_cont.comp (continuous_const.sub continuous_eucLift))
    simpa only [Real.rpow_two] using
      norm_rpow_integral_tentProd_le (E := Hn) hε (r := 2) (by norm_num) hc
  have hint1 : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
      tentProd ε z * (2 * ⟪b (x - eucLift z) - b (y - eucLift z), x - y⟫_ℝ)) :=
    integrable_tentProd_mul_of_continuous (continuous_const.mul
      (((hb_cont.comp (continuous_const.sub continuous_eucLift)).sub
        (hb_cont.comp (continuous_const.sub continuous_eucLift))).inner continuous_const))
  have hint2 : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
      tentProd ε z * ‖g (x - eucLift z) - g (y - eucLift z)‖ ^ 2) :=
    integrable_tentProd_mul_of_continuous
      (((hg_cont.comp (continuous_const.sub continuous_eucLift)).sub
        (hg_cont.comp (continuous_const.sub continuous_eucLift))).norm.pow 2)
  have hint3 : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
      tentProd ε z * (K * ‖x - y‖ ^ 2)) :=
    integrable_tentProd_mul_of_continuous continuous_const
  change 2 * ⟪mollifyH ε b x - mollifyH ε b y, x - y⟫_ℝ +
      ‖mollifyH ε g x - mollifyH ε g y‖ ^ 2 ≤ K * ‖x - y‖ ^ 2
  rw [hinner_eq]
  calc (∫ z, tentProd ε z * (2 * ⟪b (x - eucLift z) - b (y - eucLift z), x - y⟫_ℝ)) +
        ‖mollifyH ε g x - mollifyH ε g y‖ ^ 2
      ≤ (∫ z, tentProd ε z * (2 * ⟪b (x - eucLift z) - b (y - eucLift z), x - y⟫_ℝ)) +
        (∫ z, tentProd ε z * ‖g (x - eucLift z) - g (y - eucLift z)‖ ^ 2) :=
        add_le_add le_rfl hjensen
    _ = ∫ z, tentProd ε z * (2 * ⟪b (x - eucLift z) - b (y - eucLift z), x - y⟫_ℝ +
          ‖g (x - eucLift z) - g (y - eucLift z)‖ ^ 2) := by
        rw [← integral_add hint1 hint2]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    _ ≤ ∫ z, tentProd ε z * (K * ‖x - y‖ ^ 2) := by
        refine integral_mono ((hint1.fun_add hint2).congr (Eventually.of_forall fun z ↦ by ring))
          hint3 fun z ↦ mul_le_mul_of_nonneg_left ?_ (tentProd_nonneg z)
        have hsub : (x - eucLift z) - (y - eucLift z) = x - y := by abel
        simpa only [hsub] using hraw_mon (x - eucLift z) (y - eucLift z)
    _ = K * ‖x - y‖ ^ 2 := by rw [integral_mul_const, integral_tentProd hε, one_mul]

private theorem powerDissip_young_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p cp R₀ : ℝ} (h2 : 2 < p) (hcp : 0 ≤ cp) (hR₀ : 0 ≤ R₀) {y zv : E} (hzv : ‖zv‖ ≤ R₀) :
    2 * ⟪-(cp • powerDissip p y), zv⟫_ℝ ≤
      (cp / 2) * ‖y‖ ^ p + (4 * cp ^ (1 / p) * R₀) ^ p := by
  have hp : 1 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have h0 : p ≠ 0 := by linarith
    have h1 : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp [h0, h1]; ring⟩
  have habs : 2 * ⟪-(cp • powerDissip p y), zv⟫_ℝ ≤ 2 * cp * ‖y‖ ^ (p - 1) * R₀ := by
    have hcs := real_inner_le_norm (-(cp • powerDissip p y)) zv
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hcp, norm_powerDissip h2 y] at hcs
    have hmul := mul_le_mul_of_nonneg_left hzv
      (mul_nonneg hcp (Real.rpow_nonneg (norm_nonneg y) (p - 1)))
    linarith
  rcases eq_or_lt_of_le hcp with hcp0 | hcp_pos
  · rw [← hcp0] at habs ⊢
    have hnn : 0 ≤ (4 * (0 : ℝ) ^ (1 / p) * R₀) ^ p :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)) hR₀) p
    linarith
  · have ha0 : 0 ≤ 4 * cp ^ (1 / p) * R₀ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hcp_pos.le _)) hR₀
    have hb0 : 0 ≤ (cp / 2) ^ (1 / q) * ‖y‖ ^ (p - 1) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hcp_pos.le zero_le_two) _)
        (Real.rpow_nonneg (norm_nonneg y) _)
    have hy := Real.young_inequality_of_nonneg ha0 hb0 hpq
    have hdiv_p : (4 * cp ^ (1 / p) * R₀) ^ p / p ≤ (4 * cp ^ (1 / p) * R₀) ^ p :=
      div_le_self (Real.rpow_nonneg ha0 p) hp.le
    have hq_pow : ((cp / 2) ^ (1 / q) * ‖y‖ ^ (p - 1)) ^ q = (cp / 2) * ‖y‖ ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hcp_pos.le zero_le_two) _)
          (Real.rpow_nonneg (norm_nonneg y) _),
        ← Real.rpow_mul (div_nonneg hcp_pos.le zero_le_two),
        one_div_mul_cancel (by linarith), Real.rpow_one,
        ← Real.rpow_mul (norm_nonneg y), show (p - 1) * q = p by
          dsimp only [q]; field_simp [(by linarith : p - 1 ≠ 0)]]
    have hdiv_q : (cp / 2) * ‖y‖ ^ p / q ≤ (cp / 2) * ‖y‖ ^ p :=
      div_le_self (mul_nonneg (div_nonneg hcp_pos.le zero_le_two)
        (Real.rpow_nonneg (norm_nonneg y) p)) hq_gt.le
    have hcp_comb : cp ^ (1 / p) * (cp / 2) ^ (1 / q) = cp * (1 / 2) ^ (1 / q) := by
      rw [show cp / 2 = cp * (1 / 2) by ring, Real.mul_rpow hcp_pos.le (by norm_num),
        ← mul_assoc, ← Real.rpow_add hcp_pos,
        show 1 / p + 1 / q = 1 by simpa only [one_div] using hpq.inv_add_inv_eq_one,
        Real.rpow_one]
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / q) :=
      Real.self_le_rpow_of_le_one (by norm_num) (by norm_num)
        ((div_le_one (by linarith)).mpr hq_gt.le)
    have hprod_ge : 2 * cp * ‖y‖ ^ (p - 1) * R₀ ≤
        (4 * cp ^ (1 / p) * R₀) * ((cp / 2) ^ (1 / q) * ‖y‖ ^ (p - 1)) := by
      have hrhs : (4 * cp ^ (1 / p) * R₀) * ((cp / 2) ^ (1 / q) * ‖y‖ ^ (p - 1)) =
          4 * (1 / 2 : ℝ) ^ (1 / q) * (cp * ‖y‖ ^ (p - 1) * R₀) := by
        calc (4 * cp ^ (1 / p) * R₀) * ((cp / 2) ^ (1 / q) * ‖y‖ ^ (p - 1))
            = 4 * (cp ^ (1 / p) * (cp / 2) ^ (1 / q)) * (‖y‖ ^ (p - 1) * R₀) := by ring
          _ = 4 * (1 / 2 : ℝ) ^ (1 / q) * (cp * ‖y‖ ^ (p - 1) * R₀) := by rw [hcp_comb]; ring
      rw [hrhs]
      have hnn : 0 ≤ cp * ‖y‖ ^ (p - 1) * R₀ :=
        mul_nonneg (mul_nonneg hcp_pos.le (Real.rpow_nonneg (norm_nonneg y) _)) hR₀
      calc 2 * cp * ‖y‖ ^ (p - 1) * R₀ = 2 * (cp * ‖y‖ ^ (p - 1) * R₀) := by ring
        _ ≤ 4 * (1 / 2 : ℝ) ^ (1 / q) * (cp * ‖y‖ ^ (p - 1) * R₀) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
    rw [hq_pow] at hy
    linarith

omit [TopologicalSpace.SeparableSpace U] in
private theorem regRaw_coercive_aux {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ) :
    ∃ Crem : ℝ, 0 ≤ Crem ∧
      ∀ m : ℕ, ∀ t ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
        ∀ z ∈ Set.pi univ (fun _ : Fin (Module.finrank ℝ (galerkinHilbert ι d n)) ↦
            Icc (-(1 / (m + 1 : ℝ))) (1 / (m + 1 : ℝ))),
          2 * ⟪regRawDrift ι hadm.injective_embed d n A p θ f m t ω (x - eucLift z), x⟫_ℝ +
            ‖regRawCol e ι hadm.injective_embed d n B f m t ω (x - eucLift z)‖ ^ 2 +
            (if 2 < p then (θ / (2 * 2 ^ p)) * ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p
              else 0) ≤
          2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem := by
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  have hp := hadm.one_lt_exp
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  have hCg := hadm.growthConst_nonneg
  let q : ℝ := p / (p - 1)
  have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have h0 : p ≠ 0 := by linarith
    have h1 : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp [h0, h1]; ring⟩
  let R₀ : ℝ := Real.sqrt (Module.finrank ℝ Hn)
  let δ : ℝ := θ / (2 * (Cgrow + 1))
  have hδ : 0 < δ := by positivity
  let C_y1 : ℝ := (2 * δ ^ (-(1 / q)) * (‖j‖ * R₀)) ^ p
  let C_y2 : ℝ := if h2 : 2 < p then (4 * (θ * ‖j‖ ^ p) ^ (1 / p) * R₀) ^ p else 0
  have hCy2_nn : 0 ≤ C_y2 := by dsimp only [C_y2]; split_ifs <;> positivity
  let Crem : ℝ := 2 * K * R₀ ^ 2 + C_y1 + C_y2 + (θ / 2) * (‖j‖ * R₀) ^ p
  have hCrem_nn : 0 ≤ Crem := by dsimp only [Crem]; positivity
  refine ⟨Crem, hCrem_nn, fun m t ht ω x z hz ↦ ?_⟩
  let ε : ℝ := 1 / (m + 1 : ℝ)
  have hε1 : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
  have hf_nn := hadm.forcing_nonneg ht ω
  let b := regRawDrift ι hadm.injective_embed d n A p θ f m t ω
  let g := regRawCol e ι hadm.injective_embed d n B f m t ω
  set zv : Hn := eucLift z
  set y : Hn := x - zv
  have hzv : ‖zv‖ ≤ R₀ := norm_eucLift_le_sqrt_of_mem_box hε1 hz
  have hnorm_y_sq : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R₀ ^ 2 := by
    have h1 : ‖y‖ ≤ ‖x‖ + ‖zv‖ := by simpa [y] using norm_sub_le x zv
    have h2 : (‖x‖ + ‖zv‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖zv‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖zv‖)]
    have h3 : ‖y‖ ^ 2 ≤ (‖x‖ + ‖zv‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : ‖zv‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzv 2
    nlinarith
  have hjp : ‖j x‖ ^ p ≤ 2 ^ p * (‖j y‖ ^ p + (‖j‖ * R₀) ^ p) := by
    have hx_eq : j x = j y + j zv := by simp [y]
    have h1 : ‖j x‖ ≤ ‖j y‖ + ‖j zv‖ := hx_eq ▸ norm_add_le _ _
    have h2 : ‖j zv‖ ≤ ‖j‖ * R₀ :=
      (j.le_opNorm zv).trans (mul_le_mul_of_nonneg_left hzv (norm_nonneg _))
    calc ‖j x‖ ^ p ≤ (‖j y‖ + ‖j‖ * R₀) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
      _ ≤ 2 ^ p * (‖j y‖ ^ p + (‖j‖ * R₀) ^ p) :=
          add_rpow_le_two_rpow_mul (norm_nonneg _) (by positivity) (by linarith)
  have hθ_low : (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p ≤
      (θ / 2) * ‖j y‖ ^ p + (θ / 2) * (‖j‖ * R₀) ^ p := by
    have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos zero_lt_two p
    have hmul := mul_le_mul_of_nonneg_left hjp (by positivity : 0 ≤ θ / (2 * 2 ^ p))
    have hcancel : θ / (2 * 2 ^ p) * (2 ^ p * (‖j y‖ ^ p + (‖j‖ * R₀) ^ p)) =
        (θ / 2) * ‖j y‖ ^ p + (θ / 2) * (‖j‖ * R₀) ^ p := by
      field_simp [h2p.ne']
    linarith
  have hsplit : ⟪b y, x⟫_ℝ = ⟪b y, y⟫_ℝ + ⟪b y, zv⟫_ℝ := by
    have hx : x = y + zv := by simp [y]
    conv_lhs => rw [hx, inner_add_right]
  change 2 * ⟪b y, x⟫_ℝ + ‖g y‖ ^ 2 +
      (if 2 < p then (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p else 0) ≤
    2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem
  rw [hsplit]
  dsimp only [b, g, regRawDrift, regRawCol]
  by_cases h1 : f t ω ≤ (m + 1 : ℝ)
  · simp only [h1, ↓reduceIte]
    have hco := (hadm.isVariationalCoercive ht ω).coercive_bound (j y)
    have hhs_y := isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n (B := B t ω) (x := y)
      ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt (j y))
    have hgnorm : ‖hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) y)‖ ^ 2 ≤
        (B t ω (j y)).hilbertSchmidtNorm ^ 2 := by
      rw [norm_hsToColumns e hhs_y]
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (hilbertSchmidtNorm_galerkinDiffOp_le ι hadm.injective_embed d n
          ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt (j y))) 2
    have hiy : ‖ι (j y)‖ = ‖y‖ := by rw [embed_galerkinLift]; rfl
    rw [hiy] at hco
    have hinner_yy : ⟪galerkinDriftVec ι hadm.injective_embed d n (A t ω) y, y⟫_ℝ =
        A t ω (j y) (j y) := inner_galerkinDriftVec ..
    have hinner_yz : 2 * ⟪galerkinDriftVec ι hadm.injective_embed d n (A t ω) y, zv⟫_ℝ ≤
        (θ / 2) * ‖j y‖ ^ p + (θ / 2) * f t ω + C_y1 := by
      rw [inner_galerkinDriftVec]
      have habs : 2 * A t ω (j y) (j zv) ≤ (δ ^ (1 / q) * ‖A t ω (j y)‖) *
          (2 * δ ^ (-(1 / q)) * (‖j‖ * R₀)) := by
        have h1' : A t ω (j y) (j zv) ≤ ‖A t ω (j y)‖ * (‖j‖ * R₀) :=
          ((le_abs_self _).trans ((A t ω (j y)).le_opNorm (j zv))).trans
            (mul_le_mul_of_nonneg_left ((j.le_opNorm zv).trans
              (mul_le_mul_of_nonneg_left hzv (norm_nonneg _))) (norm_nonneg _))
        have hinv : δ ^ (1 / q) * δ ^ (-(1 / q)) = 1 := by
          rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
        have heq : (δ ^ (1 / q) * ‖A t ω (j y)‖) * (2 * δ ^ (-(1 / q)) * (‖j‖ * R₀)) =
            2 * (‖A t ω (j y)‖ * (‖j‖ * R₀)) := by
          calc (δ ^ (1 / q) * ‖A t ω (j y)‖) * (2 * δ ^ (-(1 / q)) * (‖j‖ * R₀))
              = (δ ^ (1 / q) * δ ^ (-(1 / q))) * (2 * (‖A t ω (j y)‖ * (‖j‖ * R₀))) := by ring
            _ = 2 * (‖A t ω (j y)‖ * (‖j‖ * R₀)) := by rw [hinv, one_mul]
        linarith
      have hy := Real.young_inequality_of_nonneg (a := 2 * δ ^ (-(1 / q)) * (‖j‖ * R₀))
        (b := δ ^ (1 / q) * ‖A t ω (j y)‖) (by positivity) (by positivity) hpq
      have hq_pow : (δ ^ (1 / q) * ‖A t ω (j y)‖) ^ q = δ * ‖A t ω (j y)‖ ^ q := by
        rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) (norm_nonneg _),
          ← Real.rpow_mul hδ.le, one_div_mul_cancel (by linarith), Real.rpow_one]
      have hdiv_p : (2 * δ ^ (-(1 / q)) * (‖j‖ * R₀)) ^ p / p ≤ C_y1 :=
        div_le_self (Real.rpow_nonneg (by positivity) _) hp.le
      have hdiv_q : δ * ‖A t ω (j y)‖ ^ q / q ≤ δ * (f t ω + Cgrow * ‖j y‖ ^ p) :=
        (div_le_self (mul_nonneg hδ.le (Real.rpow_nonneg (norm_nonneg _) _)) hq_gt.le).trans
          (mul_le_mul_of_nonneg_left (hadm.growth_bound ht ω (j y)) hδ.le)
      have hδ_le : δ ≤ θ / 2 := by
        dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
      have hδC_le : δ * Cgrow ≤ θ / 2 := by
        dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith
      have hmul_f : δ * f t ω ≤ (θ / 2) * f t ω := mul_le_mul_of_nonneg_right hδ_le hf_nn
      have hmul_v : δ * (Cgrow * ‖j y‖ ^ p) ≤ (θ / 2) * ‖j y‖ ^ p := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hδC_le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [hq_pow] at hy
      linarith
    have hKmul : K * ‖y‖ ^ 2 ≤ 2 * K * ‖x‖ ^ 2 + 2 * K * R₀ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm_y_sq hK]
    have hrem_nn : 0 ≤ (θ / 2) * (‖j‖ * R₀) ^ p := by positivity
    by_cases h2p : 2 < p
    · simp only [h2p, ↓reduceIte]
      dsimp only [Crem]; linarith
    · simp only [h2p, ↓reduceIte]
      have hjp_nn : 0 ≤ (θ / 2) * ‖j y‖ ^ p := by positivity
      dsimp only [Crem]; linarith
  · simp only [h1, ↓reduceIte, norm_zero, zero_pow two_ne_zero, add_zero]
    by_cases h2 : 2 < p
    · simp only [h2, ↓reduceIte]
      set cp : ℝ := θ * ‖j‖ ^ p
      have hcp_nn : 0 ≤ cp := mul_nonneg hθ.le (Real.rpow_nonneg (norm_nonneg j) p)
      have h1' : ⟪-(cp • powerDissip p y), y⟫_ℝ = -(cp * ‖y‖ ^ p) := by
        rw [inner_neg_left, real_inner_smul_left, inner_powerDissip_self h2 y]
      have h2' : 2 * ⟪-(cp • powerDissip p y), zv⟫_ℝ ≤ (cp / 2) * ‖y‖ ^ p + C_y2 := by
        have hCy2_eq : C_y2 = (4 * cp ^ (1 / p) * R₀) ^ p := by
          dsimp only [C_y2, cp]; simp only [h2, ↓reduceDIte]
        rw [hCy2_eq]
        exact powerDissip_young_bound h2 hcp_nn (Real.sqrt_nonneg _) hzv
      have hjp_le : θ * ‖j y‖ ^ p ≤ cp * ‖y‖ ^ p := by
        dsimp only [cp]
        rw [mul_assoc, ← Real.mul_rpow (norm_nonneg j) (norm_nonneg y)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm y) (by linarith)) hθ.le
      have hCy1 : 0 ≤ C_y1 := Real.rpow_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hδ.le _))
          (mul_nonneg (norm_nonneg j) (Real.sqrt_nonneg _))) p
      have h2K : 0 ≤ 2 * K * ‖x‖ ^ 2 := mul_nonneg (mul_nonneg zero_le_two hK) (sq_nonneg _)
      have h2KR : 0 ≤ 2 * K * R₀ ^ 2 := mul_nonneg (mul_nonneg zero_le_two hK) (sq_nonneg _)
      have hf1 : 0 ≤ (1 + θ / 2) * f t ω := mul_nonneg (by linarith) hf_nn
      have hcp_y : 0 ≤ cp * ‖y‖ ^ p := mul_nonneg hcp_nn (Real.rpow_nonneg (norm_nonneg y) p)
      change 2 * (⟪-(cp • powerDissip p y), y⟫_ℝ + ⟪-(cp • powerDissip p y), zv⟫_ℝ) +
        (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p ≤
        2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω +
          (2 * K * R₀ ^ 2 + C_y1 + C_y2 + (θ / 2) * (‖j‖ * R₀) ^ p)
      rw [h1']
      linarith only [h2', hθ_low, hjp_le, hCy1, h2K, h2KR, hf1, hcp_y]
    · simp only [h2, ↓reduceIte, inner_zero_left, mul_zero, add_zero]
      have h2K : 0 ≤ 2 * K * ‖x‖ ^ 2 := mul_nonneg (mul_nonneg zero_le_two hK) (sq_nonneg _)
      have hf1 : 0 ≤ (1 + θ / 2) * f t ω := mul_nonneg (by linarith) hf_nn
      linarith only [h2K, hf1, hCrem_nn]

omit [TopologicalSpace.SeparableSpace U] in
private theorem regMoll_coercive_aux {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ) :
    ∃ Crem : ℝ, 0 ≤ Crem ∧
      ∀ m, ∀ t ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
        (2 * ⟪regMollDrift ι hadm.injective_embed d n A p θ f m t ω x, x⟫_ℝ +
          (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 +
          (if 2 < p then (θ / (2 * 2 ^ p)) * ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p
            else 0) ≤
          2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem) ∧
        (∀ M : ℝ,
          2 * ⟪regCutDrift ι hadm.injective_embed d n A p θ f m M t ω x, x⟫_ℝ +
            (regCutDiff e ι hadm.injective_embed d n B f m M t ω x).hilbertSchmidtNorm ^ 2 +
            radialCutoff M ‖x‖ *
              (if 2 < p then (θ / (2 * 2 ^ p)) * ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p
                else 0) ≤
            2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem) := by
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  obtain ⟨Crem, hCrem_nn, hraw_coer⟩ := regRaw_coercive_aux hadm e d n
  refine ⟨Crem, hCrem_nn, fun m t ht ω x ↦ ?_⟩
  let ε : ℝ := 1 / (m + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hf_nn := hadm.forcing_nonneg ht ω
  obtain ⟨hb_cont, hg_cont⟩ := continuous_regRaw hadm e d n m ht ω
  let b := regRawDrift ι hadm.injective_embed d n A p θ f m t ω
  let g := regRawCol e ι hadm.injective_embed d n B f m t ω
  let Kbox : Set (Fin (Module.finrank ℝ Hn) → ℝ) := Set.pi univ (fun _ ↦ Icc (-ε) ε)
  have hcoer_moll :
      2 * ⟪regMollDrift ι hadm.injective_embed d n A p θ f m t ω x, x⟫_ℝ +
        (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 +
        (if 2 < p then (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p else 0) ≤
      2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem := by
    have hhs_eq : (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 =
        ‖mollifyH ε g x‖ ^ 2 := by
      unfold regMollDiff regMollCol; rw [e.hilbertSchmidtNorm_columnOperator]
    rw [hhs_eq]
    have hinner_eq : 2 * ⟪mollifyH ε b x, x⟫_ℝ =
        ∫ z : Fin (Module.finrank ℝ Hn) → ℝ, tentProd ε z * (2 * ⟪b (x - eucLift z), x⟫_ℝ) := by
      rw [mollifyH_def, real_inner_comm x,
        ← integral_inner (integrable_tentProd_smul ε hb_cont x) x, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [real_inner_comm, real_inner_smul_left]; ring
    have hj2 := norm_sq_mollifyH_le hε hg_cont x
    set c_p : ℝ := if 2 < p then (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p else 0
    have hint1 : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * (2 * ⟪b (x - eucLift z), x⟫_ℝ)) :=
      integrable_tentProd_mul_of_continuous (continuous_const.mul
        ((hb_cont.comp (continuous_const.sub continuous_eucLift)).inner continuous_const))
    have hint2 : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * ‖g (x - eucLift z)‖ ^ 2) :=
      integrable_tentProd_mul_of_continuous
        ((hg_cont.comp (continuous_const.sub continuous_eucLift)).norm.pow 2)
    have hint_cp : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦ tentProd ε z * c_p) :=
      integrable_tentProd_mul_of_continuous continuous_const
    have hint_rhs : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * (2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem)) :=
      integrable_tentProd_mul_of_continuous continuous_const
    have hcp_int : c_p = ∫ z : Fin (Module.finrank ℝ Hn) → ℝ, tentProd ε z * c_p := by
      rw [integral_mul_const, integral_tentProd hε, one_mul]
    change 2 * ⟪mollifyH ε b x, x⟫_ℝ + ‖mollifyH ε g x‖ ^ 2 + c_p ≤ _
    rw [hinner_eq]
    calc (∫ z, tentProd ε z * (2 * ⟪b (x - eucLift z), x⟫_ℝ)) + ‖mollifyH ε g x‖ ^ 2 + c_p
        ≤ (∫ z, tentProd ε z * (2 * ⟪b (x - eucLift z), x⟫_ℝ)) +
            (∫ z, tentProd ε z * ‖g (x - eucLift z)‖ ^ 2) +
            (∫ z, tentProd ε z * c_p) := by rw [← hcp_int]; linarith
      _ = ∫ z, tentProd ε z * (2 * ⟪b (x - eucLift z), x⟫_ℝ +
            ‖g (x - eucLift z)‖ ^ 2 + c_p) := by
          rw [← integral_add hint1 hint2, ← integral_add (hint1.fun_add hint2) hint_cp]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
      _ ≤ ∫ z, tentProd ε z * (2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem) := by
          refine integral_mono
            (((hint1.fun_add hint2).fun_add hint_cp).congr (Eventually.of_forall fun z ↦ by ring))
            hint_rhs fun z ↦ ?_
          by_cases hz : z ∈ Kbox
          · exact mul_le_mul_of_nonneg_left (hraw_coer m t ht ω x z hz) (tentProd_nonneg z)
          · simp [tentProd_eq_zero_of_not_mem hz]
      _ = 2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem := by
          rw [integral_mul_const, integral_tentProd hε, one_mul]
  refine ⟨hcoer_moll, fun M ↦ ?_⟩
  unfold regCutDrift regCutDiff
  set η : ℝ := radialCutoff M ‖x‖
  have hη0 : 0 ≤ η := radialCutoff_nonneg M ‖x‖
  have hη1 : η ≤ 1 := radialCutoff_le_one M ‖x‖
  have hη2 : η ^ 2 ≤ η := radialCutoff_sq_le M ‖x‖
  rw [real_inner_smul_left, ContinuousLinearMap.hilbertSchmidtNorm_smul,
    Real.norm_of_nonneg hη0, mul_pow]
  have hrhs_nn : 0 ≤ 2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem := by positivity
  calc 2 * (η * ⟪regMollDrift ι hadm.injective_embed d n A p θ f m t ω x, x⟫_ℝ) +
        η ^ 2 * (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 +
        η * (if 2 < p then (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p else 0)
      ≤ η * (2 * ⟪regMollDrift ι hadm.injective_embed d n A p θ f m t ω x, x⟫_ℝ +
        (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 +
        (if 2 < p then (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p else 0)) := by
        nlinarith [sq_nonneg
          (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm]
    _ ≤ η * (2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem) :=
        mul_le_mul_of_nonneg_left hcoer_moll hη0
    _ ≤ 2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem :=
        mul_le_of_le_one_left hrhs_nn hη1

omit [TopologicalSpace.SeparableSpace U] in
private theorem regMoll_growth_aux {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ) :
    ∃ (Cq Cs : ℝ), 0 ≤ Cq ∧ 0 ≤ Cs ∧
      ∀ m, ∀ t ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
        ‖regMollDrift ι hadm.injective_embed d n A p θ f m t ω x‖ ^ (p / (p - 1)) ≤
          Cq * (f t ω + ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p + 1) ∧
        (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 ≤
          Cs * (f t ω + ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p + ‖x‖ ^ 2 + 1) := by
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  have hp := hadm.one_lt_exp
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  have hCg := hadm.growthConst_nonneg
  let q : ℝ := p / (p - 1)
  have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  let R₀ : ℝ := Real.sqrt (Module.finrank ℝ Hn)
  let Cq : ℝ := 2 ^ p * (max (‖j‖ ^ q * (1 + Cgrow))
    ((θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p) + 1) * (1 + (‖j‖ * R₀) ^ p)
  let Cs : ℝ := (2 * K + 3 + 2 ^ p * (2 * Cgrow + 2)) * (1 + R₀ ^ 2 + (‖j‖ * R₀) ^ p)
  refine ⟨Cq, Cs, by positivity, by positivity, fun m t ht ω x ↦ ?_⟩
  let ε : ℝ := 1 / (m + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
  have hf_nn := hadm.forcing_nonneg ht ω
  obtain ⟨hb_cont, hg_cont⟩ := continuous_regRaw hadm e d n m ht ω
  let b := regRawDrift ι hadm.injective_embed d n A p θ f m t ω
  let g := regRawCol e ι hadm.injective_embed d n B f m t ω
  let Kbox : Set (Fin (Module.finrank ℝ Hn) → ℝ) := Set.pi univ (fun _ ↦ Icc (-ε) ε)
  have hgrow_b : ‖regMollDrift ι hadm.injective_embed d n A p θ f m t ω x‖ ^ q ≤
      Cq * (f t ω + ‖j x‖ ^ p + 1) := by
    have hjq := norm_rpow_mollifyH_le hε hq_gt.le hb_cont x
    have hint_b : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * ‖b (x - eucLift z)‖ ^ q) :=
      integrable_tentProd_mul_of_continuous
        ((hb_cont.comp (continuous_const.sub continuous_eucLift)).norm.rpow_const
          fun _ ↦ Or.inr (by linarith))
    have hint_c : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * (Cq * (f t ω + ‖j x‖ ^ p + 1))) :=
      integrable_tentProd_mul_of_continuous continuous_const
    refine hjq.trans ((integral_mono hint_b hint_c fun z ↦ ?_).trans_eq
      (by rw [integral_mul_const, integral_tentProd hε, one_mul]))
    by_cases hz : z ∈ Kbox
    · refine mul_le_mul_of_nonneg_left ?_ (tentProd_nonneg z)
      set y : Hn := x - eucLift z
      have hzv : ‖eucLift (E := Hn) z‖ ≤ R₀ := norm_eucLift_le_sqrt_of_mem_box hε1 hz
      have hjyp : ‖j y‖ ^ p ≤ 2 ^ p * (‖j x‖ ^ p + (‖j‖ * R₀) ^ p) := by
        have h1 : ‖j y‖ ≤ ‖j x‖ + ‖j‖ * R₀ := by
          have : j y = j x - j (eucLift z) := by simp [y]
          rw [this]
          exact (norm_sub_le _ _).trans
            (add_le_add le_rfl ((j.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hzv (norm_nonneg _))))
        calc ‖j y‖ ^ p ≤ (‖j x‖ + ‖j‖ * R₀) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
          _ ≤ 2 ^ p * (‖j x‖ ^ p + (‖j‖ * R₀) ^ p) :=
              add_rpow_le_two_rpow_mul (norm_nonneg _) (by positivity) (by linarith)
      let M₀ : ℝ := max (‖j‖ ^ q * (1 + Cgrow)) ((θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p) + 1
      have hM0_nn : 0 ≤ M₀ := by positivity
      have hraw_q : ‖b y‖ ^ q ≤ M₀ * (f t ω + ‖j y‖ ^ p) := by
        dsimp only [b, regRawDrift]
        split_ifs with h1 h2
        · have h1' : ‖galerkinDriftVec ι hadm.injective_embed d n (A t ω) y‖ ^ q ≤
              ‖j‖ ^ q * (f t ω + Cgrow * ‖j y‖ ^ p) := by
            calc ‖galerkinDriftVec ι hadm.injective_embed d n (A t ω) y‖ ^ q
                ≤ (‖j‖ * ‖A t ω (j y)‖) ^ q :=
                  Real.rpow_le_rpow (norm_nonneg _) (norm_galerkinDriftVec_le ..) (by linarith)
              _ = ‖j‖ ^ q * ‖A t ω (j y)‖ ^ q :=
                  Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
              _ ≤ ‖j‖ ^ q * (f t ω + Cgrow * ‖j y‖ ^ p) :=
                  mul_le_mul_of_nonneg_left (hadm.growth_bound ht ω (j y))
                    (Real.rpow_nonneg (norm_nonneg _) _)
          have h2' : ‖j‖ ^ q * (f t ω + Cgrow * ‖j y‖ ^ p) ≤
              (‖j‖ ^ q * (1 + Cgrow)) * (f t ω + ‖j y‖ ^ p) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
            nlinarith [mul_nonneg hCg hf_nn, Real.rpow_nonneg (norm_nonneg (j y)) p]
          have hle_M0 : ‖j‖ ^ q * (1 + Cgrow) ≤ M₀ := by
            dsimp only [M₀]; linarith [le_max_left (‖j‖ ^ q * (1 + Cgrow))
              ((θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p)]
          exact h1'.trans (h2'.trans (mul_le_mul_of_nonneg_right hle_M0
            (add_nonneg hf_nn (Real.rpow_nonneg (norm_nonneg _) _))))
        · rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), norm_powerDissip h2 y,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _),
            show (p - 1) * q = p by dsimp only [q]; field_simp [(by linarith : p - 1 ≠ 0)]]
          have hy_le : ‖y‖ ^ p ≤ ‖ι‖ ^ p * ‖j y‖ ^ p := by
            rw [← Real.mul_rpow (norm_nonneg ι) (norm_nonneg (j y))]
            exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_mul_norm_galerkinLift ..) (by linarith)
          have hle_M0 : (θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p ≤ M₀ := by
            dsimp only [M₀]; linarith [le_max_right (‖j‖ ^ q * (1 + Cgrow))
              ((θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p)]
          have h1' : (θ * ‖j‖ ^ p) ^ q * ‖y‖ ^ p ≤ ((θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p) * ‖j y‖ ^ p := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hy_le (Real.rpow_nonneg (by positivity) _)
          have h2' : ((θ * ‖j‖ ^ p) ^ q * ‖ι‖ ^ p) * ‖j y‖ ^ p ≤ M₀ * (f t ω + ‖j y‖ ^ p) := by
            have hjp_nn : 0 ≤ ‖j y‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
            nlinarith
          exact h1'.trans h2'
        · rw [norm_zero, Real.zero_rpow (by linarith)]
          exact mul_nonneg hM0_nn (add_nonneg hf_nn (Real.rpow_nonneg (norm_nonneg _) _))
      have h2p_ge : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow one_le_two (by linarith)
      have hcomb : f t ω + ‖j y‖ ^ p ≤ 2 ^ p * (1 + (‖j‖ * R₀) ^ p) * (f t ω + ‖j x‖ ^ p + 1) := by
        have h1' : f t ω + ‖j y‖ ^ p ≤ 2 ^ p * (f t ω + ‖j x‖ ^ p + (‖j‖ * R₀) ^ p) := by
          have : f t ω ≤ 2 ^ p * f t ω := le_mul_of_one_le_left hf_nn h2p_ge
          linarith
        have h2' : f t ω + ‖j x‖ ^ p + (‖j‖ * R₀) ^ p ≤
            (1 + (‖j‖ * R₀) ^ p) * (f t ω + ‖j x‖ ^ p + 1) := by
          have hnn1 : 0 ≤ f t ω + ‖j x‖ ^ p := add_nonneg hf_nn (Real.rpow_nonneg (norm_nonneg _) _)
          have hnn2 : 0 ≤ (‖j‖ * R₀) ^ p := Real.rpow_nonneg (mul_nonneg (norm_nonneg _)
            (Real.sqrt_nonneg _)) p
          nlinarith [mul_nonneg hnn2 hnn1]
        exact h1'.trans ((mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg zero_le_two p)).trans_eq
          (by ring))
      calc ‖b y‖ ^ q ≤ M₀ * (f t ω + ‖j y‖ ^ p) := hraw_q
        _ ≤ M₀ * (2 ^ p * (1 + (‖j‖ * R₀) ^ p) * (f t ω + ‖j x‖ ^ p + 1)) :=
            mul_le_mul_of_nonneg_left hcomb hM0_nn
        _ = Cq * (f t ω + ‖j x‖ ^ p + 1) := by dsimp only [Cq, M₀]; ring
    · simp [tentProd_eq_zero_of_not_mem hz]
  have hgrow_s : (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 ≤
      Cs * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + 1) := by
    unfold regMollDiff regMollCol
    rw [e.hilbertSchmidtNorm_columnOperator]
    have hj2 := norm_sq_mollifyH_le hε hg_cont x
    have hint_g : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * ‖g (x - eucLift z)‖ ^ 2) :=
      integrable_tentProd_mul_of_continuous
        ((hg_cont.comp (continuous_const.sub continuous_eucLift)).norm.pow 2)
    have hint_c : Integrable (fun z : Fin (Module.finrank ℝ Hn) → ℝ ↦
        tentProd ε z * (Cs * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + 1))) :=
      integrable_tentProd_mul_of_continuous continuous_const
    refine hj2.trans ((integral_mono hint_g hint_c fun z ↦ ?_).trans_eq
      (by rw [integral_mul_const, integral_tentProd hε, one_mul]))
    by_cases hz : z ∈ Kbox
    · refine mul_le_mul_of_nonneg_left ?_ (tentProd_nonneg z)
      set y : Hn := x - eucLift z
      have hzv : ‖eucLift (E := Hn) z‖ ≤ R₀ := norm_eucLift_le_sqrt_of_mem_box hε1 hz
      have hy_sq : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R₀ ^ 2 := by
        have h1 : ‖y‖ ≤ ‖x‖ + R₀ :=
          (norm_sub_le x (eucLift z)).trans (add_le_add le_rfl hzv)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x‖ - R₀)]
      have hjyp : ‖j y‖ ^ p ≤ 2 ^ p * (‖j x‖ ^ p + (‖j‖ * R₀) ^ p) := by
        have h1 : ‖j y‖ ≤ ‖j x‖ + ‖j‖ * R₀ := by
          have : j y = j x - j (eucLift z) := by simp [y]
          rw [this]
          exact (norm_sub_le _ _).trans
            (add_le_add le_rfl ((j.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hzv (norm_nonneg _))))
        exact (Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (by linarith))
      dsimp only [g, regRawCol]
      split_ifs with h1
      · have hhs_y := isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n (B := B t ω)
          (x := y) ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt (j y))
        rw [norm_hsToColumns e hhs_y]
        have hle1 : (galerkinDiffOp ι hadm.injective_embed d n (B t ω) y).hilbertSchmidtNorm ^ 2 ≤
            (B t ω (j y)).hilbertSchmidtNorm ^ 2 :=
          pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
            (hilbertSchmidtNorm_galerkinDiffOp_le ι hadm.injective_embed d n
              ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt (j y))) 2
        have hle2 := hilbertSchmidtNorm_sq_le_of_coercive_growth hp hf_nn hCg
          (hadm.isVariationalCoercive ht ω) (hadm.growth_bound ht ω) (j y)
        have hiy : ‖ι (j y)‖ = ‖y‖ := by rw [embed_galerkinLift]; rfl
        rw [hiy] at hle2
        have hnn_all : 0 ≤ f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 :=
          add_nonneg (add_nonneg hf_nn (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
        set A1 : ℝ := 2 * K + 3 + 2 ^ p * (2 * Cgrow + 2)
        have hA1_nn : 0 ≤ A1 := add_nonneg (add_nonneg (mul_nonneg zero_le_two hK) (by norm_num))
          (mul_nonneg (Real.rpow_nonneg zero_le_two p) (by linarith))
        have hA : K * ‖y‖ ^ 2 + 3 * f t ω + (2 * Cgrow + 2) * ‖j y‖ ^ p ≤
            A1 * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) := by
          have h1' : K * ‖y‖ ^ 2 ≤ 2 * K * (‖x‖ ^ 2 + R₀ ^ 2) := by
            have := mul_le_mul_of_nonneg_left hy_sq hK; linarith
          have h2' : (2 * Cgrow + 2) * ‖j y‖ ^ p ≤
              (2 ^ p * (2 * Cgrow + 2)) * (‖j x‖ ^ p + (‖j‖ * R₀) ^ p) := by
            have := mul_le_mul_of_nonneg_left hjyp (by linarith : 0 ≤ 2 * Cgrow + 2); linarith
          have h3' : 3 * f t ω ≤ 3 * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) := by
            have : 0 ≤ ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p :=
              add_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (sq_nonneg _))
                (sq_nonneg _))
                (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) p)
            linarith
          have h4' : 2 * K * (‖x‖ ^ 2 + R₀ ^ 2) ≤
              2 * K * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) :=
            mul_le_mul_of_nonneg_left (by
              have : 0 ≤ f t ω + ‖j x‖ ^ p + (‖j‖ * R₀) ^ p :=
                add_nonneg (add_nonneg hf_nn (Real.rpow_nonneg (norm_nonneg _) p))
                  (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) p)
              linarith) (mul_nonneg zero_le_two hK)
          have h5' : (2 ^ p * (2 * Cgrow + 2)) * (‖j x‖ ^ p + (‖j‖ * R₀) ^ p) ≤
              (2 ^ p * (2 * Cgrow + 2)) * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) :=
            mul_le_mul_of_nonneg_left (by
              have : 0 ≤ f t ω + ‖x‖ ^ 2 + R₀ ^ 2 :=
                add_nonneg (add_nonneg hf_nn (sq_nonneg _)) (sq_nonneg _)
              linarith) (mul_nonneg (Real.rpow_nonneg zero_le_two p) (by linarith))
          have hsum : A1 * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) =
              2 * K * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) +
              3 * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) +
              (2 ^ p * (2 * Cgrow + 2)) *
                (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) := by
            dsimp only [A1]; ring
          linarith
        have hB : f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p ≤
            (1 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + 1) := by
          have hr_nn : 0 ≤ R₀ ^ 2 + (‖j‖ * R₀) ^ p :=
            add_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg (norm_nonneg _)
              (Real.sqrt_nonneg _)) p)
          nlinarith [mul_nonneg hr_nn hnn_all]
        calc (galerkinDiffOp ι hadm.injective_embed d n (B t ω) y).hilbertSchmidtNorm ^ 2
            ≤ (B t ω (j y)).hilbertSchmidtNorm ^ 2 := hle1
          _ ≤ K * ‖y‖ ^ 2 + 3 * f t ω + (2 * Cgrow + 2) * ‖j y‖ ^ p := hle2
          _ ≤ A1 * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) := hA
          _ ≤ A1 * ((1 + R₀ ^ 2 + (‖j‖ * R₀) ^ p) * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left hB hA1_nn
          _ = Cs * (f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + 1) := by dsimp only [Cs, A1]; ring
      · rw [norm_zero, zero_pow two_ne_zero]
        have hCs_nn : 0 ≤ Cs := by positivity
        have hfac : 0 ≤ f t ω + ‖j x‖ ^ p + ‖x‖ ^ 2 + 1 := by
          linarith [Real.rpow_nonneg (norm_nonneg (j x)) p, sq_nonneg ‖x‖]
        exact mul_nonneg hCs_nn hfac
    · simp [tentProd_eq_zero_of_not_mem hz]
  exact ⟨hgrow_b, hgrow_s⟩

omit [TopologicalSpace.SeparableSpace U] in
/-- Uniform-in-`m` coercivity, `L^q` drift growth, and `L^2` diffusion growth of the mollified
Galerkin coefficients `(b̂_m, σ̂_m)` on `H_n`, plus uniform-in-`M` coercivity of the radially
cut-off coefficients `(b^{(m, M)}, σ^{(m, M)})`. -/
theorem regMoll_and_regCut_estimates {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ) :
    ∃ (Crem Cq Cs : ℝ), 0 ≤ Crem ∧ 0 ≤ Cq ∧ 0 ≤ Cs ∧
      (∀ m, ∀ t ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
        (2 * ⟪regMollDrift ι hadm.injective_embed d n A p θ f m t ω x, x⟫_ℝ +
          (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 +
          (if 2 < p then (θ / (2 * 2 ^ p)) * ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p
            else 0) ≤
          2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem) ∧
        (∀ M : ℝ,
          2 * ⟪regCutDrift ι hadm.injective_embed d n A p θ f m M t ω x, x⟫_ℝ +
            (regCutDiff e ι hadm.injective_embed d n B f m M t ω x).hilbertSchmidtNorm ^ 2 +
            radialCutoff M ‖x‖ *
              (if 2 < p then (θ / (2 * 2 ^ p)) * ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p
                else 0) ≤
            2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f t ω + Crem) ∧
        ‖regMollDrift ι hadm.injective_embed d n A p θ f m t ω x‖ ^ (p / (p - 1)) ≤
          Cq * (f t ω + ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p + 1) ∧
        (regMollDiff e ι hadm.injective_embed d n B f m t ω x).hilbertSchmidtNorm ^ 2 ≤
          Cs * (f t ω + ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p + ‖x‖ ^ 2 + 1)) := by
  obtain ⟨Crem, hCrem, hcoer⟩ := regMoll_coercive_aux hadm e d n
  obtain ⟨Cq, Cs, hCq, hCs, hgrow⟩ := regMoll_growth_aux hadm e d n
  exact ⟨Crem, Cq, Cs, hCrem, hCq, hCs, fun m t ht ω x ↦
    ⟨(hcoer m t ht ω x).1, (hcoer m t ht ω x).2, (hgrow m t ht ω x).1, (hgrow m t ht ω x).2⟩⟩

private theorem radialCutoff_smul_lipschitz {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M C0 Lloc : ℝ} (hC0 : 0 ≤ C0) (hLloc : 0 ≤ Lloc) (F : E → G)
    (hFbd : ∀ x, ‖x‖ ≤ M + 1 → ‖F x‖ ≤ C0)
    (hFlip : ∀ x y, ‖x‖ ≤ M + 1 → ‖y‖ ≤ M + 1 → ‖F x - F y‖ ≤ Lloc * ‖x - y‖)
    (x y : E) :
    ‖radialCutoff M ‖x‖ • F x - radialCutoff M ‖y‖ • F y‖ ≤ (C0 + Lloc) * ‖x - y‖ := by
  have hlip_eta : |radialCutoff M ‖x‖ - radialCutoff M ‖y‖| ≤ ‖x - y‖ :=
    (radialCutoff_lipschitz M ‖x‖ ‖y‖).trans (abs_norm_sub_norm_le x y)
  by_cases hx : ‖x‖ ≤ M + 1 <;> by_cases hy : ‖y‖ ≤ M + 1
  · have hdecomp : radialCutoff M ‖x‖ • F x - radialCutoff M ‖y‖ • F y =
        (radialCutoff M ‖x‖ - radialCutoff M ‖y‖) • F x +
          radialCutoff M ‖y‖ • (F x - F y) := by rw [sub_smul, smul_sub]; abel
    rw [hdecomp]
    calc ‖(radialCutoff M ‖x‖ - radialCutoff M ‖y‖) • F x + radialCutoff M ‖y‖ • (F x - F y)‖
        ≤ ‖(radialCutoff M ‖x‖ - radialCutoff M ‖y‖) • F x‖ +
            ‖radialCutoff M ‖y‖ • (F x - F y)‖ := norm_add_le _ _
      _ = |radialCutoff M ‖x‖ - radialCutoff M ‖y‖| * ‖F x‖ +
            radialCutoff M ‖y‖ * ‖F x - F y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_of_nonneg (radialCutoff_nonneg M ‖y‖)]
      _ ≤ ‖x - y‖ * C0 + 1 * (Lloc * ‖x - y‖) :=
          add_le_add (mul_le_mul hlip_eta (hFbd x hx) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (radialCutoff_le_one M ‖y‖) (hFlip x y hx hy) (norm_nonneg _) zero_le_one)
      _ = (C0 + Lloc) * ‖x - y‖ := by ring
  · have hy0 : radialCutoff M ‖y‖ = 0 := radialCutoff_eq_zero_of_le (le_of_not_ge hy)
    rw [hy0, zero_smul, sub_zero, norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg M ‖x‖)]
    have h1 : radialCutoff M ‖x‖ ≤ ‖x - y‖ := by
      rw [hy0, sub_zero, abs_of_nonneg (radialCutoff_nonneg M ‖x‖)] at hlip_eta
      exact hlip_eta
    calc radialCutoff M ‖x‖ * ‖F x‖ ≤ ‖x - y‖ * C0 :=
          mul_le_mul h1 (hFbd x hx) (norm_nonneg _) (norm_nonneg _)
      _ ≤ (C0 + Lloc) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  · have hx0 : radialCutoff M ‖x‖ = 0 := radialCutoff_eq_zero_of_le (le_of_not_ge hx)
    rw [hx0, zero_smul, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (radialCutoff_nonneg M ‖y‖)]
    have h1 : radialCutoff M ‖y‖ ≤ ‖x - y‖ := by
      rw [hx0, zero_sub, abs_neg, abs_of_nonneg (radialCutoff_nonneg M ‖y‖)] at hlip_eta
      exact hlip_eta
    calc radialCutoff M ‖y‖ * ‖F y‖ ≤ ‖x - y‖ * C0 :=
          mul_le_mul h1 (hFbd y hy) (norm_nonneg _) (norm_nonneg _)
      _ ≤ (C0 + Lloc) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  · rw [radialCutoff_eq_zero_of_le (le_of_not_ge hx),
      radialCutoff_eq_zero_of_le (le_of_not_ge hy)]
    simp [mul_nonneg (add_nonneg hC0 hLloc) (norm_nonneg _)]

/-- Global bound, global Lipschitz constant, and strong progressivity of the radially cut-off
mollified Galerkin coefficients `(b^{(m, M)}, σ^{(m, M)})` on `H_n`. -/
theorem regCut_lipschitz_bounded_progressive {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (C0 L : ℝ), 0 ≤ C0 ∧ 0 ≤ L ∧
      (∀ x : galerkinHilbert ι d n,
        IsStronglyProgressiveOn ℱ T
          (fun t ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M t ω x) ∧
        IsStronglyProgressiveOn ℱ T
          (fun t ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M t ω x)) ∧
      (∀ t ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
        (regCutDiff e ι hadm.injective_embed d n B f m M t ω x).IsHilbertSchmidt ∧
        ‖regCutDrift ι hadm.injective_embed d n A p θ f m M t ω x‖ ≤ C0 ∧
        (regCutDiff e ι hadm.injective_embed d n B f m M t ω x).hilbertSchmidtNorm ≤ C0) ∧
      (∀ t ≤ T, ∀ ω, ∀ x y : galerkinHilbert ι d n,
        ‖regCutDrift ι hadm.injective_embed d n A p θ f m M t ω x -
          regCutDrift ι hadm.injective_embed d n A p θ f m M t ω y‖ ≤ L * ‖x - y‖ ∧
        (regCutDiff e ι hadm.injective_embed d n B f m M t ω x -
          regCutDiff e ι hadm.injective_embed d n B f m M t ω y).hilbertSchmidtNorm ≤
            L * ‖x - y‖) := by
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let k := Module.finrank ℝ Hn
  let ε : ℝ := 1 / (m + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hp := hadm.one_lt_exp
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  have hCg := hadm.growthConst_nonneg
  let R : ℝ := M + 1
  have hR : 0 ≤ R := by positivity
  let Rraw : ℝ := (Real.sqrt k + 1) * (R + ε)
  have hRraw : 0 ≤ Rraw := by positivity
  let Mb : ℝ := ‖j‖ * ((m + 1 : ℝ) ^ ((p - 1) / p) +
      Cgrow ^ ((p - 1) / p) * (‖j‖ * Rraw) ^ (p - 1)) +
    (θ * ‖j‖ ^ p) * Rraw ^ (p - 1)
  let Mg : ℝ := Real.sqrt (K * Rraw ^ 2 + 3 * (m + 1 : ℝ) +
    (2 * Cgrow + 2) * (‖j‖ * Rraw) ^ p)
  let C0 : ℝ := max Mb Mg
  let Lloc : ℝ := (2 * (R + ε)) ^ k * ((k : ℝ) * (1 / ε) ^ (k + 1) * C0)
  let L : ℝ := C0 + Lloc
  have hMb_nn : 0 ≤ Mb := by positivity
  have hMg_nn : 0 ≤ Mg := Real.sqrt_nonneg _
  have hC0_nn : 0 ≤ C0 := hMb_nn.trans (le_max_left _ _)
  have hLloc_nn : 0 ≤ Lloc := by positivity
  have hL_nn : 0 ≤ L := by positivity
  have hraw_bd : ∀ t ≤ T, ∀ ω, ∀ y : Hn, ‖y‖ ≤ Rraw →
      ‖regRawDrift ι hadm.injective_embed d n A p θ f m t ω y‖ ≤ C0 ∧
      ‖regRawCol e ι hadm.injective_embed d n B f m t ω y‖ ≤ C0 := by
    intro t ht ω y hy
    have hny_j : ‖j y‖ ≤ ‖j‖ * Rraw :=
      (j.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    constructor
    · refine le_trans ?_ (le_max_left Mb Mg)
      dsimp only [regRawDrift]
      split_ifs with h1 h2
      · have hgrow := norm_drift_le_of_growth hp (hadm.forcing_nonneg ht ω) hCg
          (hadm.growth_bound ht ω) (j y)
        have hf_rpow : f t ω ^ ((p - 1) / p) ≤ (m + 1 : ℝ) ^ ((p - 1) / p) :=
          Real.rpow_le_rpow (hadm.forcing_nonneg ht ω) h1 (by positivity)
        have hj_rpow : ‖j y‖ ^ (p - 1) ≤ (‖j‖ * Rraw) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) hny_j (by linarith)
        have hle := (norm_galerkinDriftVec_le ι hadm.injective_embed d n (A t ω) y).trans
          (mul_le_mul_of_nonneg_left (hgrow.trans (add_le_add hf_rpow
            (mul_le_mul_of_nonneg_left hj_rpow (Real.rpow_nonneg hCg _)))) (norm_nonneg _))
        have hrem : 0 ≤ (θ * ‖j‖ ^ p) * Rraw ^ (p - 1) := by positivity
        dsimp only [Mb]; linarith
      · rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), norm_powerDissip h2 y]
        have h1' : (θ * ‖j‖ ^ p) * ‖y‖ ^ (p - 1) ≤ (θ * ‖j‖ ^ p) * Rraw ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy (by linarith))
            (by positivity)
        have hrem : 0 ≤ ‖j‖ * ((m + 1 : ℝ) ^ ((p - 1) / p) +
            Cgrow ^ ((p - 1) / p) * (‖j‖ * Rraw) ^ (p - 1)) := by positivity
        dsimp only [Mb]; linarith
      · rw [norm_zero]; exact hMb_nn
    · refine le_trans ?_ (le_max_right Mb Mg)
      dsimp only [regRawCol]
      split_ifs with h1
      · have hhs_y := isHilbertSchmidt_galerkinDiffOp ι hadm.injective_embed d n
          ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt (j y))
        rw [norm_hsToColumns e hhs_y]
        have hle1 := hilbertSchmidtNorm_galerkinDiffOp_le ι hadm.injective_embed d n
          ((hadm.isVariationalMonotone ht ω).isHilbertSchmidt (j y))
        have hle2 := hilbertSchmidtNorm_sq_le_of_coercive_growth hp (hadm.forcing_nonneg ht ω) hCg
          (hadm.isVariationalCoercive ht ω) (hadm.growth_bound ht ω) (j y)
        have hiy : ‖ι (j y)‖ = ‖y‖ := by rw [embed_galerkinLift]; rfl
        rw [hiy] at hle2
        have hsq_le : (B t ω (j y)).hilbertSchmidtNorm ^ 2 ≤
            K * Rraw ^ 2 + 3 * (m + 1 : ℝ) + (2 * Cgrow + 2) * (‖j‖ * Rraw) ^ p := by
          have hy2 : ‖y‖ ^ 2 ≤ Rraw ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
          have hjyp : ‖j y‖ ^ p ≤ (‖j‖ * Rraw) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hny_j (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left hy2 hK,
            mul_le_mul_of_nonneg_left hjyp (by positivity : 0 ≤ 2 * Cgrow + 2)]
        refine hle1.trans ?_
        rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq_le
      · rw [norm_zero]; exact hMg_nn
  have hmoll_bd : ∀ t ≤ T, ∀ ω, ∀ x : Hn, ‖x‖ ≤ R →
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m t ω x‖ ≤ C0 ∧
      ‖regMollCol e ι hadm.injective_embed d n B f m t ω x‖ ≤ C0 := by
    intro t ht ω x hx
    obtain ⟨hb_cont, hg_cont⟩ := continuous_regRaw hadm e d n m ht ω
    have hz_in : ∀ z : Fin k → ℝ, z ∈ Set.pi univ (fun _ ↦ Icc (-ε) ε) →
        ‖x - eucLift (E := Hn) z‖ ≤ Rraw := fun z hz ↦ by
      have hz_norm : ‖z‖ ≤ ε := by
        rw [pi_norm_le_iff_of_nonneg hε.le]
        intro i; rw [Real.norm_eq_abs, abs_le]; exact hz i (mem_univ i)
      calc ‖x - eucLift (E := Hn) z‖ ≤ ‖x‖ + ‖eucLift (E := Hn) z‖ := norm_sub_le _ _
        _ ≤ R + Real.sqrt k * ε := add_le_add hx ((norm_eucLift_le z).trans
            (mul_le_mul_of_nonneg_left hz_norm (Real.sqrt_nonneg _)))
        _ ≤ Rraw := by
            dsimp only [Rraw]
            nlinarith [Real.sqrt_nonneg (k : ℝ)]
    exact ⟨norm_mollifyH_le hε hb_cont fun z hz ↦ (hraw_bd t ht ω _ (hz_in z hz)).1,
      norm_mollifyH_le hε hg_cont fun z hz ↦ (hraw_bd t ht ω _ (hz_in z hz)).2⟩
  have hmoll_lip : ∀ t ≤ T, ∀ ω, ∀ x y : Hn, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖regMollDrift ι hadm.injective_embed d n A p θ f m t ω x -
        regMollDrift ι hadm.injective_embed d n A p θ f m t ω y‖ ≤ Lloc * ‖x - y‖ ∧
      ‖regMollCol e ι hadm.injective_embed d n B f m t ω x -
        regMollCol e ι hadm.injective_embed d n B f m t ω y‖ ≤ Lloc * ‖x - y‖ := by
    intro t ht ω x y hx hy
    obtain ⟨hb_cont, hg_cont⟩ := continuous_regRaw hadm e d n m ht ω
    have hRle : Real.sqrt k * (R + ε) ≤ Rraw := by
      dsimp only [Rraw]; nlinarith [add_nonneg hR hε.le]
    exact ⟨norm_mollifyH_sub_le hε hR hb_cont
        (fun u hu ↦ (hraw_bd t ht ω u (hu.trans hRle)).1) hx hy,
      norm_mollifyH_sub_le hε hR hg_cont
        (fun u hu ↦ (hraw_bd t ht ω u (hu.trans hRle)).2) hx hy⟩
  refine ⟨C0, L, hC0_nn, hL_nn, fun x ↦ ?_, fun t ht ω x ↦ ?_, fun t ht ω x y ↦ ?_⟩
  · have hbp : IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m t ω x) :=
      isStronglyProgressiveOn_mollifyH hε
        (fun y ↦ (isStronglyProgressiveOn_regRaw hadm e d n m y).1)
        (fun t ht ω ↦ (continuous_regRaw hadm e d n m ht ω).1) x
    have hgp : IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ regMollCol e ι hadm.injective_embed d n B f m t ω x) :=
      isStronglyProgressiveOn_mollifyH hε
        (fun y ↦ (isStronglyProgressiveOn_regRaw hadm e d n m y).2)
        (fun t ht ω ↦ (continuous_regRaw hadm e d n m ht ω).2) x
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (stronglyMeasurable_const (b := radialCutoff M ‖x‖)).smul (hbp t ht)
    · exact (stronglyMeasurable_const (b := radialCutoff M ‖x‖)).smul
        (e.columnOperator.continuous.comp_stronglyMeasurable (hgp t ht))
  · have hhs : (regCutDiff e ι hadm.injective_embed d n B f m M t ω x).IsHilbertSchmidt := by
      unfold regCutDiff regMollDiff
      rw [← map_smul]
      exact isHilbertSchmidt_columnOperator e _
    refine ⟨hhs, ?_, ?_⟩
    · unfold regCutDrift
      by_cases hx : ‖x‖ ≤ R
      · rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg M ‖x‖)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one M ‖x‖)).trans
          (hmoll_bd t ht ω x hx).1
      · rw [radialCutoff_eq_zero_of_le (le_of_not_ge hx), zero_smul, norm_zero]; exact hC0_nn
    · unfold regCutDiff regMollDiff
      rw [← map_smul, e.hilbertSchmidtNorm_columnOperator]
      by_cases hx : ‖x‖ ≤ R
      · rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg M ‖x‖)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one M ‖x‖)).trans
          (hmoll_bd t ht ω x hx).2
      · rw [radialCutoff_eq_zero_of_le (le_of_not_ge hx), zero_smul, norm_zero]; exact hC0_nn
  · refine ⟨radialCutoff_smul_lipschitz hC0_nn hLloc_nn
        (regMollDrift ι hadm.injective_embed d n A p θ f m t ω)
        (fun u hu ↦ (hmoll_bd t ht ω u hu).1)
        (fun u v hu hv ↦ (hmoll_lip t ht ω u v hu hv).1) x y, ?_⟩
    have hrew : (regCutDiff e ι hadm.injective_embed d n B f m M t ω x -
        regCutDiff e ι hadm.injective_embed d n B f m M t ω y).hilbertSchmidtNorm =
        ‖radialCutoff M ‖x‖ • regMollCol e ι hadm.injective_embed d n B f m t ω x -
          radialCutoff M ‖y‖ • regMollCol e ι hadm.injective_embed d n B f m t ω y‖ := by
      unfold regCutDiff regMollDiff
      rw [← map_smul, ← map_smul, ← map_sub, e.hilbertSchmidtNorm_columnOperator]
    rw [hrew]
    exact radialCutoff_smul_lipschitz hC0_nn hLloc_nn
      (regMollCol e ι hadm.injective_embed d n B f m t ω)
      (fun u hu ↦ (hmoll_bd t ht ω u hu).2)
      (fun u v hu hv ↦ (hmoll_lip t ht ω u v hu hv).2) x y

omit [TopologicalSpace.SeparableSpace U] in
/-- Pointwise convergence as `m → ∞` of the mollified Galerkin drift and diffusion columns to the
exact Galerkin drift and diffusion columns at every fixed `(t, ω, x)`. -/
theorem regMoll_tendsto_pointwise {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω)
    (x : galerkinHilbert ι d n) :
    Tendsto (fun m ↦ regMollDrift ι hadm.injective_embed d n A p θ f m t ω x) atTop
      (𝓝 (galerkinDriftVec ι hadm.injective_embed d n (A t ω) x)) ∧
    Tendsto (fun m ↦ regMollCol e ι hadm.injective_embed d n B f m t ω x) atTop
      (𝓝 (hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) x))) := by
  have hε_pos : ∀ m : ℕ, 0 < (1 / (m + 1 : ℝ)) := fun _ ↦ by positivity
  have hε_lim : Tendsto (fun m : ℕ ↦ 1 / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := exists_nat_ge (f t ω)
  have hev_b : (fun m ↦ regMollDrift ι hadm.injective_embed d n A p θ f m t ω x) =ᶠ[atTop]
      fun m ↦ mollifyH (1 / (m + 1 : ℝ))
        (galerkinDriftVec ι hadm.injective_embed d n (A t ω)) x := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have hfm : f t ω ≤ (m + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.le_succ_of_le hm)
    unfold regMollDrift
    congr 1; ext y; simp [regRawDrift, hfm]
  have hev_g : (fun m ↦ regMollCol e ι hadm.injective_embed d n B f m t ω x) =ᶠ[atTop]
      fun m ↦ mollifyH (1 / (m + 1 : ℝ))
        (fun y ↦ hsToColumns e (galerkinDiffOp ι hadm.injective_embed d n (B t ω) y)) x := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have hfm : f t ω ≤ (m + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.le_succ_of_le hm)
    unfold regMollCol
    congr 1; ext y; simp [regRawCol, hfm]
  have hb_cont := continuous_galerkinDriftVec ι hadm.injective_embed d n hadm.one_lt_exp
    (hadm.forcing_nonneg ht ω) hadm.growthConst_nonneg (hadm.isHemicontinuous ht ω)
    (hadm.isVariationalMonotone ht ω) (hadm.growth_bound ht ω)
  have hg_cont := continuous_hsToColumns_galerkinDiffOp e ι hadm.injective_embed d n
    hadm.one_lt_exp (hadm.forcing_nonneg ht ω) hadm.growthConst_nonneg
    (hadm.isVariationalMonotone ht ω) (hadm.growth_bound ht ω)
  exact ⟨(tendsto_mollifyH_zero hb_cont x hε_pos hε_lim).congr' hev_b.symm,
    (tendsto_mollifyH_zero hg_cont x hε_pos hε_lim).congr' hev_g.symm⟩

end RegularizedGalerkin

end ProbabilityTheory

