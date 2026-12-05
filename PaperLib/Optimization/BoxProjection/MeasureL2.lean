module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Measure-Space $L^2$ Box-Simplex Projections and Water-Filling Duality

Hilbert-space projection onto box-constrained integral-budget sets in the real Lebesgue space
`Lp ℝ 2 μ` over a finite measure space `(α, μ)`:

1. **Feasible set and Hilbert geometry**: `BoxProjection.IsLpBoxSimplexFeasible`,
   `BoxProjection.lpBoxSimplexSet`, the guarded interpolation witness
   `BoxProjection.lpBoxSimplexWitness`, exact nonemptiness characterization
   `BoxProjection.exists_isLpBoxSimplexFeasible_iff`, continuity of integration on `Lp ℝ 2 μ`,
   convexity, closedness, completeness, affine permanence, and singleton characterizations at the
   boundary budgets `B = ∫ l` and `B = ∫ u`.
2. **Water-filling dual operator in `Lp ℝ 2 μ`**: pointwise water-filling
   `BoxProjection.waterFillFun`, lattice lift `BoxProjection.waterFillLp`, dual integral functional
   `BoxProjection.waterFillIntegral`, antitonicity, global Lipschitz continuity (`√(μ.real univ)` in
   `Lp` and `μ.real univ` for the integral), dominated-convergence limits at `+∞` and `-∞`, and
   unconditional Intermediate Value Theorem dual-root existence on the strict interior budget range
   `∫ l < B < ∫ u`.
3. **Hilbert projection, Stampacchia VI, KKT, and non-expansiveness**:
   `BoxProjection.lpBoxSimplexProj`, identification with `GameTheory.hilbertProjection` and
   `GameTheory.IsVariationalInequalitySol`, primal optimality and quadratic strong-convexity gap
   for `‖v - h‖ ^ 2`, explicit `Lp` KKT multipliers (`BoxProjection.IsLpBoxSimplexKKT`), boundary
   endpoint projections, firm non-expansiveness, and `1`-Lipschitz continuity.
4. **Nontrivial discrete and infinite-dimensional witnesses**: strictly nonzero `Fin 3`
   counting-measure witnesses separating feasibility, three-regime water-filling projection, and
   KKT stationarity, together with an infinite-dimensional $L^2(0, 1)$ sharpness witness showing
   that the boundary budget `B = ∫ l` admits no finite dual multiplier when `h` is unbounded.

## Main declarations

- `BoxProjection.IsLpBoxSimplexFeasible`, `BoxProjection.lpBoxSimplexSet`,
  `BoxProjection.lpBoxSimplexWitness`, `BoxProjection.exists_isLpBoxSimplexFeasible_iff`,
  `BoxProjection.convex_lpBoxSimplexSet`, `BoxProjection.isClosed_lpBoxSimplexSet`,
  `BoxProjection.isComplete_lpBoxSimplexSet`,
  `BoxProjection.lpBoxSimplexSet_eq_singleton_lower`,
  `BoxProjection.lpBoxSimplexSet_eq_singleton_upper`.
- `BoxProjection.waterFillFun`, `BoxProjection.memLp_waterFillFun`,
  `BoxProjection.waterFillLp`, `BoxProjection.waterFillLp_ae_eq`,
  `BoxProjection.waterFillIntegral`, `BoxProjection.antitone_waterFillIntegral`,
  `BoxProjection.lipschitzWith_waterFillIntegral`, `BoxProjection.continuous_waterFillIntegral`,
  `BoxProjection.tendsto_waterFillIntegral_atTop`, `BoxProjection.tendsto_waterFillIntegral_atBot`,
  `BoxProjection.exists_waterFillIntegral_eq`, `BoxProjection.waterFillDualRootLp`.
- `BoxProjection.lpBoxSimplexProj`, `BoxProjection.inner_waterFillLp_le_zero`,
  `BoxProjection.isVariationalInequalitySol_waterFillLp`,
  `BoxProjection.waterFillLp_eq_hilbertProjection`,
  `BoxProjection.lpBoxSimplexProj_eq_hilbertProjection`,
  `BoxProjection.lpBoxSimplexProj_eq_waterFillLp_dualRoot`,
  `BoxProjection.norm_lpBoxSimplexProj_sub_sq_add_le`,
  `BoxProjection.isMinOn_norm_sq_lpBoxSimplexProj`,
  `BoxProjection.eq_waterFillLp_of_norm_sub_sq_le`,
  `BoxProjection.IsLpBoxSimplexKKT`, `BoxProjection.isLpBoxSimplexKKT_waterFillLp`,
  `BoxProjection.lipschitzWith_one_lpBoxSimplexProj`.
- `BoxProjection.exists_isLpBoxSimplexFeasible_fin3_count`,
  `BoxProjection.exists_not_isLpBoxSimplexFeasible_fin3_count`,
  `BoxProjection.lpBoxSimplexProj_fin3_count_witness`,
  `BoxProjection.exists_boundary_no_finite_waterFillDualRoot_Ioo`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace BoxProjection

/-! ### Measure-Space $L^2$ Box-Simplex Feasible Sets and Geometry -/

section FeasibleSet

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Feasibility predicate on `Lp ℝ 2 μ` requiring `l x ≤ v x ≤ u x` almost everywhere and
`∫ x, v x ∂μ = B`. -/
def IsLpBoxSimplexFeasible (l u : Lp ℝ 2 μ) (B : ℝ) (v : Lp ℝ 2 μ) : Prop :=
  (∀ᵐ x ∂μ, l x ≤ v x ∧ v x ≤ u x) ∧ ∫ x, v x ∂μ = B

/-- Definitional unfolding of `IsLpBoxSimplexFeasible`. -/
theorem isLpBoxSimplexFeasible_def (l u : Lp ℝ 2 μ) (B : ℝ) (v : Lp ℝ 2 μ) :
    IsLpBoxSimplexFeasible l u B v =
      ((∀ᵐ x ∂μ, l x ≤ v x ∧ v x ≤ u x) ∧ ∫ x, v x ∂μ = B) := rfl

@[simp, grind =]
theorem isLpBoxSimplexFeasible_iff {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ} :
    IsLpBoxSimplexFeasible l u B v ↔
      (∀ᵐ x ∂μ, l x ≤ v x ∧ v x ≤ u x) ∧ ∫ x, v x ∂μ = B := Iff.rfl

/-- Equivalence between a.e. box-simplex feasibility and `Lp` lattice order bounds `l ≤ v ≤ u`
combined with the integral budget `∫ x, v x ∂μ = B`. -/
theorem isLpBoxSimplexFeasible_iff_le {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ} :
    IsLpBoxSimplexFeasible l u B v ↔ (l ≤ v ∧ v ≤ u) ∧ ∫ x, v x ∂μ = B := by
  simp only [isLpBoxSimplexFeasible_iff, eventually_and, ← Lp.coeFn_le]; rfl

/-- Any feasible $L^2$ box-simplex function witnesses the almost-everywhere bound `l ≤ᵐ[μ] u`. -/
theorem IsLpBoxSimplexFeasible.lower_ae_le_upper {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : IsLpBoxSimplexFeasible l u B v) : l ≤ᵐ[μ] u :=
  hv.1.mono fun _ h ↦ h.1.trans h.2

/-- The $L^2$ box-simplex feasible set `{v : Lp ℝ 2 μ | IsLpBoxSimplexFeasible l u B v}`. -/
def lpBoxSimplexSet (l u : Lp ℝ 2 μ) (B : ℝ) : Set (Lp ℝ 2 μ) :=
  {v | IsLpBoxSimplexFeasible l u B v}

/-- Definitional unfolding of `lpBoxSimplexSet`. -/
theorem lpBoxSimplexSet_def (l u : Lp ℝ 2 μ) (B : ℝ) :
    lpBoxSimplexSet l u B = {v | IsLpBoxSimplexFeasible l u B v} := rfl

@[simp, grind =]
theorem mem_lpBoxSimplexSet_iff {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ} :
    v ∈ lpBoxSimplexSet l u B ↔ IsLpBoxSimplexFeasible l u B v := Iff.rfl

/-- Guarded convex-combination feasibility witness in `Lp ℝ 2 μ`, returning `l` when
`∫ x, u x ∂μ = ∫ x, l x ∂μ` to avoid `0 / 0` and interpolating between `l` and `u` otherwise. -/
noncomputable def lpBoxSimplexWitness (l u : Lp ℝ 2 μ) (B : ℝ) : Lp ℝ 2 μ :=
  if ∫ x, u x ∂μ = ∫ x, l x ∂μ then l
  else l + (((B - ∫ x, l x ∂μ) / (∫ x, u x ∂μ - ∫ x, l x ∂μ)) : ℝ) • (u - l)

/-- Definitional unfolding of `lpBoxSimplexWitness`. -/
theorem lpBoxSimplexWitness_def (l u : Lp ℝ 2 μ) (B : ℝ) :
    lpBoxSimplexWitness l u B =
      if ∫ x, u x ∂μ = ∫ x, l x ∂μ then l
      else l + (((B - ∫ x, l x ∂μ) / (∫ x, u x ∂μ - ∫ x, l x ∂μ)) : ℝ) • (u - l) := rfl

/-- Pointwise a.e. formula for `lpBoxSimplexWitness l u B`. -/
theorem lpBoxSimplexWitness_ae_eq (l u : Lp ℝ 2 μ) (B : ℝ) :
    lpBoxSimplexWitness l u B =ᵐ[μ] fun x ↦
      if ∫ y, u y ∂μ = ∫ y, l y ∂μ then l x
      else l x + ((B - ∫ y, l y ∂μ) / (∫ y, u y ∂μ - ∫ y, l y ∂μ)) * (u x - l x) := by
  by_cases heq : ∫ y, u y ∂μ = ∫ y, l y ∂μ
  · simp [lpBoxSimplexWitness_def, heq]
  · set t : ℝ := (B - ∫ y, l y ∂μ) / (∫ y, u y ∂μ - ∫ y, l y ∂μ)
    filter_upwards [Lp.coeFn_add l (t • (u - l)), Lp.coeFn_smul t (u - l),
      Lp.coeFn_sub u l] with x hadd hsmul hsub
    simp only [lpBoxSimplexWitness_def, heq, ↓reduceIte]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hadd hsmul hsub
    rw [hadd, hsmul, hsub]

variable [IsFiniteMeasure μ]

private lemma integrable_of_lp (v : Lp ℝ 2 μ) : Integrable v μ :=
  (Lp.memLp v).integrable one_le_two

private lemma const_eq_smul_const_one (lam : ℝ) :
    Lp.const 2 μ lam = lam • Lp.const 2 μ (1 : ℝ) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_const 2 μ lam, Lp.coeFn_smul lam (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hsmul h1
  simp only [Pi.smul_apply, smul_eq_mul, Function.const_apply] at hx hsmul h1
  rw [hx, hsmul, h1, mul_one]

/-- On a finite measure space, the Bochner integral of `v : Lp ℝ 2 μ` coincides with the $L^2$
inner product against the constant function `1`. -/
theorem integral_lp_eq_inner_const_one (v : Lp ℝ 2 μ) :
    ∫ x, v x ∂μ = inner ℝ (Lp.const 2 μ (1 : ℝ)) v := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx, Function.const_apply, mul_one]

/-- Continuity of the Bochner integral functional `v ↦ ∫ x, v x ∂μ` on `Lp ℝ 2 μ` over a finite
measure space. -/
theorem continuous_integral_lp : Continuous (fun v : Lp ℝ 2 μ ↦ ∫ x, v x ∂μ) := by
  have heq : (fun v : Lp ℝ 2 μ ↦ ∫ x, v x ∂μ) = fun v ↦ inner ℝ (Lp.const 2 μ (1 : ℝ)) v :=
    funext integral_lp_eq_inner_const_one
  rw [heq]
  exact Continuous.inner continuous_const continuous_id

/-- On a finite measure space, feasibility implies the lower integral bound `∫ x, l x ∂μ ≤ B`. -/
theorem IsLpBoxSimplexFeasible.integral_lower_le {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : IsLpBoxSimplexFeasible l u B v) : ∫ x, l x ∂μ ≤ B :=
  hv.2 ▸ integral_mono_ae (integrable_of_lp l) (integrable_of_lp v) (hv.1.mono fun _ h ↦ h.1)

/-- On a finite measure space, feasibility implies the upper integral bound `B ≤ ∫ x, u x ∂μ`. -/
theorem IsLpBoxSimplexFeasible.le_integral_upper {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : IsLpBoxSimplexFeasible l u B v) : B ≤ ∫ x, u x ∂μ :=
  hv.2 ▸ integral_mono_ae (integrable_of_lp v) (integrable_of_lp u) (hv.1.mono fun _ h ↦ h.2)

/-- Feasibility of `lpBoxSimplexWitness l u B` under `l ≤ᵐ[μ] u` and `∫ l ≤ B ≤ ∫ u`. -/
theorem isLpBoxSimplexFeasible_lpBoxSimplexWitness {l u : Lp ℝ 2 μ} {B : ℝ}
    (hlu : l ≤ᵐ[μ] u) (hlB : ∫ x, l x ∂μ ≤ B) (hBu : B ≤ ∫ x, u x ∂μ) :
    IsLpBoxSimplexFeasible l u B (lpBoxSimplexWitness l u B) := by
  by_cases heq : ∫ x, u x ∂μ = ∫ x, l x ∂μ
  · simp only [lpBoxSimplexWitness_def, heq, ↓reduceIte]
    exact ⟨hlu.mono fun _ h ↦ ⟨le_rfl, h⟩, le_antisymm hlB (heq ▸ hBu)⟩
  · have hden : 0 < ∫ x, u x ∂μ - ∫ x, l x ∂μ :=
      lt_of_le_of_ne
        (sub_nonneg.mpr (integral_mono_ae (integrable_of_lp l) (integrable_of_lp u) hlu))
        (Ne.symm (sub_ne_zero.mpr heq))
    set t : ℝ := (B - ∫ x, l x ∂μ) / (∫ x, u x ∂μ - ∫ x, l x ∂μ)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlB) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hBu _)
    have hae := lpBoxSimplexWitness_ae_eq l u B
    refine ⟨?_, ?_⟩
    · filter_upwards [hae, hlu] with x hx hlux
      simp only [heq, ↓reduceIte] at hx
      rw [hx]
      have hd : 0 ≤ u x - l x := sub_nonneg.mpr hlux
      exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_right ht1 hd]⟩
    · rw [integral_congr_ae hae]
      simp only [heq, ↓reduceIte]
      have hint_sub : Integrable (fun x ↦ u x - l x) μ :=
        (integrable_of_lp u).sub (integrable_of_lp l)
      rw [integral_add (integrable_of_lp l) (hint_sub.const_mul t), integral_const_mul,
        integral_sub (integrable_of_lp u) (integrable_of_lp l)]
      linarith [div_mul_cancel₀ (B - ∫ x, l x ∂μ) hden.ne']

/-- Exact necessary and sufficient condition for existence of an $L^2$ box-simplex feasible
function on a finite measure space. -/
theorem exists_isLpBoxSimplexFeasible_iff {l u : Lp ℝ 2 μ} {B : ℝ} :
    (∃ v : Lp ℝ 2 μ, IsLpBoxSimplexFeasible l u B v) ↔
      l ≤ᵐ[μ] u ∧ ∫ x, l x ∂μ ≤ B ∧ B ≤ ∫ x, u x ∂μ :=
  ⟨fun ⟨_, hv⟩ ↦ ⟨hv.lower_ae_le_upper, hv.integral_lower_le, hv.le_integral_upper⟩,
    fun ⟨hlu, hlB, hBu⟩ ↦ ⟨lpBoxSimplexWitness l u B,
      isLpBoxSimplexFeasible_lpBoxSimplexWitness hlu hlB hBu⟩⟩

/-- Nonemptiness characterization of `lpBoxSimplexSet l u B`. -/
theorem lpBoxSimplexSet_nonempty_iff {l u : Lp ℝ 2 μ} {B : ℝ} :
    (lpBoxSimplexSet l u B).Nonempty ↔ l ≤ᵐ[μ] u ∧ ∫ x, l x ∂μ ≤ B ∧ B ≤ ∫ x, u x ∂μ :=
  exists_isLpBoxSimplexFeasible_iff

/-- Convexity of `lpBoxSimplexSet l u B` in `Lp ℝ 2 μ`. -/
theorem convex_lpBoxSimplexSet (l u : Lp ℝ 2 μ) (B : ℝ) : Convex ℝ (lpBoxSimplexSet l u B) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_lpBoxSimplexSet_iff, isLpBoxSimplexFeasible_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y,
      hx.1, hy.1] with t hadd hax hby hxt hyt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hax hby
    rw [hadd, hax, hby]
    have hl : a * l t + b * l t = l t := by rw [← add_mul, hab, one_mul]
    have hu : a * u t + b * u t = u t := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [hxt.1, hyt.1], by nlinarith [hxt.2, hyt.2]⟩
  · rw [integral_lp_eq_inner_const_one, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← integral_lp_eq_inner_const_one, ← integral_lp_eq_inner_const_one,
      hx.2, hy.2, ← add_mul, hab, one_mul]

/-- Closedness of `lpBoxSimplexSet l u B` in `Lp ℝ 2 μ`. -/
theorem isClosed_lpBoxSimplexSet (l u : Lp ℝ 2 μ) (B : ℝ) : IsClosed (lpBoxSimplexSet l u B) := by
  have heq : lpBoxSimplexSet l u B =
      ({v : Lp ℝ 2 μ | l ≤ v} ∩ {v : Lp ℝ 2 μ | v ≤ u}) ∩
        {v : Lp ℝ 2 μ | ∫ x, v x ∂μ = B} := by
    ext v
    simp only [mem_lpBoxSimplexSet_iff, isLpBoxSimplexFeasible_iff_le, mem_inter_iff,
      mem_ofPred_eq]
  rw [heq]
  exact ((isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_id continuous_const)).inter
    (isClosed_eq continuous_integral_lp continuous_const)

/-- Completeness of `lpBoxSimplexSet l u B` in `Lp ℝ 2 μ`. -/
theorem isComplete_lpBoxSimplexSet (l u : Lp ℝ 2 μ) (B : ℝ) :
    IsComplete (lpBoxSimplexSet l u B) :=
  (isClosed_lpBoxSimplexSet l u B).isComplete

/-- At the lower boundary budget `B = ∫ x, l x ∂μ`, every feasible `v ∈ lpBoxSimplexSet l u B`
equals `l`. -/
theorem eq_lower_of_isLpBoxSimplexFeasible_of_integral_eq {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : IsLpBoxSimplexFeasible l u B v) (hB : B = ∫ x, l x ∂μ) : v = l := by
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ v x - l x := hv.1.mono fun _ h ↦ sub_nonneg.mpr h.1
  have hint : Integrable (fun x ↦ v x - l x) μ := (integrable_of_lp v).sub (integrable_of_lp l)
  have hzero : ∫ x, (v x - l x) ∂μ = 0 := by
    rw [integral_sub (integrable_of_lp v) (integrable_of_lp l), hv.2, hB, sub_self]
  exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero).mono
    fun _ hx ↦ sub_eq_zero.mp hx)

/-- At the upper boundary budget `B = ∫ x, u x ∂μ`, every feasible `v ∈ lpBoxSimplexSet l u B`
equals `u`. -/
theorem eq_upper_of_isLpBoxSimplexFeasible_of_integral_eq {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : IsLpBoxSimplexFeasible l u B v) (hB : B = ∫ x, u x ∂μ) : v = u := by
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ u x - v x := hv.1.mono fun _ h ↦ sub_nonneg.mpr h.2
  have hint : Integrable (fun x ↦ u x - v x) μ := (integrable_of_lp u).sub (integrable_of_lp v)
  have hzero : ∫ x, (u x - v x) ∂μ = 0 := by
    rw [integral_sub (integrable_of_lp u) (integrable_of_lp v), hv.2, hB, sub_self]
  exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero).mono
    fun _ hx ↦ (sub_eq_zero.mp hx).symm)

/-- When `l ≤ᵐ[μ] u`, the lower-endpoint feasible set `lpBoxSimplexSet l u (∫ l)` is the
singleton `{l}`. -/
theorem lpBoxSimplexSet_eq_singleton_lower {l u : Lp ℝ 2 μ} (hlu : l ≤ᵐ[μ] u) :
    lpBoxSimplexSet l u (∫ x, l x ∂μ) = {l} := by
  ext v
  simp only [mem_lpBoxSimplexSet_iff, mem_singleton_iff]
  refine ⟨fun hv ↦ eq_lower_of_isLpBoxSimplexFeasible_of_integral_eq hv rfl, ?_⟩
  rintro rfl
  exact ⟨hlu.mono fun _ hx ↦ ⟨le_rfl, hx⟩, rfl⟩

/-- When `l ≤ᵐ[μ] u`, the upper-endpoint feasible set `lpBoxSimplexSet l u (∫ u)` is the
singleton `{u}`. -/
theorem lpBoxSimplexSet_eq_singleton_upper {l u : Lp ℝ 2 μ} (hlu : l ≤ᵐ[μ] u) :
    lpBoxSimplexSet l u (∫ x, u x ∂μ) = {u} := by
  ext v
  simp only [mem_lpBoxSimplexSet_iff, mem_singleton_iff]
  refine ⟨fun hv ↦ eq_upper_of_isLpBoxSimplexFeasible_of_integral_eq hv rfl, ?_⟩
  rintro rfl
  exact ⟨hlu.mono fun _ hx ↦ ⟨hx, le_rfl⟩, rfl⟩

/-- Translation invariance of $L^2$ box-simplex feasibility under shift by `w : Lp ℝ 2 μ`. -/
theorem isLpBoxSimplexFeasible_add_iff (l u : Lp ℝ 2 μ) (B : ℝ) (v w : Lp ℝ 2 μ) :
    IsLpBoxSimplexFeasible (l + w) (u + w) (B + ∫ x, w x ∂μ) (v + w) ↔
      IsLpBoxSimplexFeasible l u B v := by
  simp only [isLpBoxSimplexFeasible_iff_le, add_le_add_iff_right, integral_lp_eq_inner_const_one,
    inner_add_right]
  exact ⟨fun ⟨hord, hsum⟩ ↦ ⟨hord, by linarith⟩, fun ⟨hord, hsum⟩ ↦ ⟨hord, by linarith⟩⟩

/-- Nonnegative scaling permanence of $L^2$ box-simplex feasibility (`0 ≤ c`). -/
theorem IsLpBoxSimplexFeasible.smul {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : IsLpBoxSimplexFeasible l u B v) {c : ℝ} (hc : 0 ≤ c) :
    IsLpBoxSimplexFeasible (c • l) (c • u) (c * B) (c • v) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c l, Lp.coeFn_smul c u, Lp.coeFn_smul c v, hv.1]
      with x hl hu hvx hord
    simp only [Pi.smul_apply, smul_eq_mul] at hl hu hvx
    rw [hl, hu, hvx]
    exact ⟨mul_le_mul_of_nonneg_left hord.1 hc, mul_le_mul_of_nonneg_left hord.2 hc⟩
  · rw [integral_lp_eq_inner_const_one, real_inner_smul_right, ← integral_lp_eq_inner_const_one,
      hv.2]

/-- Positive scaling equivalence for $L^2$ box-simplex feasibility (`0 < c`). -/
theorem isLpBoxSimplexFeasible_smul_iff {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    {c : ℝ} (hc : 0 < c) :
    IsLpBoxSimplexFeasible (c • l) (c • u) (c * B) (c • v) ↔
      IsLpBoxSimplexFeasible l u B v :=
  ⟨fun h ↦ by
      simpa [← mul_assoc, inv_mul_cancel₀ hc.ne', inv_smul_smul₀ hc.ne'] using
        h.smul (inv_nonneg.mpr hc.le),
    fun h ↦ h.smul hc.le⟩

end FeasibleSet

/-! ### Measure-Space Water-Filling Operator, Limits, and IVT Dual Root -/

section WaterFilling

section Pointwise

variable {α : Type*}

/-- Pointwise water-filling clipping map `x ↦ max (l x) (min (u x) (h x - lam))`. -/
def waterFillFun (l u h : α → ℝ) (lam : ℝ) (x : α) : ℝ :=
  max (l x) (min (u x) (h x - lam))

/-- Definitional unfolding of `waterFillFun`. -/
theorem waterFillFun_def (l u h : α → ℝ) (lam : ℝ) (x : α) :
    waterFillFun l u h lam x = max (l x) (min (u x) (h x - lam)) := rfl

@[simp, grind =]
theorem waterFillFun_apply (l u h : α → ℝ) (lam : ℝ) (x : α) :
    waterFillFun l u h lam x = max (l x) (min (u x) (h x - lam)) := rfl

/-- Lower-clipping branch of `waterFillFun`. -/
theorem waterFillFun_of_le_left {l u h : α → ℝ} {lam : ℝ} {x : α} (hx : h x - lam ≤ l x) :
    waterFillFun l u h lam x = l x :=
  max_eq_left ((min_le_right (u x) (h x - lam)).trans hx)

/-- Interior branch of `waterFillFun`. -/
theorem waterFillFun_of_mem_Icc {l u h : α → ℝ} {lam : ℝ} {x : α}
    (hx : h x - lam ∈ Icc (l x) (u x)) : waterFillFun l u h lam x = h x - lam := by
  simp [waterFillFun_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Upper-clipping branch of `waterFillFun`. -/
theorem waterFillFun_of_ge_right {l u h : α → ℝ} {lam : ℝ} {x : α} (hlu : l x ≤ u x)
    (hx : u x ≤ h x - lam) : waterFillFun l u h lam x = u x := by
  simp [waterFillFun_apply, min_eq_left hx, max_eq_right hlu]

/-- Interval membership `waterFillFun l u h lam x ∈ [l x, u x]` whenever `l x ≤ u x`. -/
theorem waterFillFun_mem_Icc {l u h : α → ℝ} {lam : ℝ} {x : α} (hlu : l x ≤ u x) :
    waterFillFun l u h lam x ∈ Icc (l x) (u x) :=
  ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- Pointwise antitonicity of `lam ↦ waterFillFun l u h lam x`. -/
theorem waterFillFun_antitone (l u h : α → ℝ) (x : α) :
    Antitone (fun lam ↦ waterFillFun l u h lam x) :=
  fun _ _ hlam ↦ max_le_max_left (l x) (min_le_min_left (u x) (sub_le_sub_left hlam (h x)))

/-- Pointwise `1`-Lipschitz bound for `lam ↦ waterFillFun l u h lam x`. -/
theorem abs_waterFillFun_sub_le (l u h : α → ℝ) (lam₁ lam₂ : ℝ) (x : α) :
    |waterFillFun l u h lam₁ x - waterFillFun l u h lam₂ x| ≤ |lam₁ - lam₂| := by
  have h1 := (abs_max_sub_max_le_max (l x) (min (u x) (h x - lam₁)) (l x)
    (min (u x) (h x - lam₂))).trans_eq (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h2 := (abs_min_sub_min_le_max (u x) (h x - lam₁) (u x) (h x - lam₂)).trans_eq
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h3 : |(h x - lam₁) - (h x - lam₂)| = |lam₁ - lam₂| := by
    rw [show (h x - lam₁) - (h x - lam₂) = -(lam₁ - lam₂) by ring, abs_neg]
  exact h1.trans (h2.trans_eq h3)

/-- Unconditional pointwise domination `|waterFillFun l u h lam x| ≤ |l x| + |u x|` (valid even
without `l x ≤ u x`). -/
theorem abs_waterFillFun_le_add_abs (l u h : α → ℝ) (lam : ℝ) (x : α) :
    |waterFillFun l u h lam x| ≤ |l x| + |u x| := by
  rw [abs_le]
  have hlo : l x ≤ waterFillFun l u h lam x := le_max_left _ _
  have hhi : waterFillFun l u h lam x ≤ max (l x) (u x) :=
    max_le_max_left (l x) (min_le_left _ _)
  have hmax : max (l x) (u x) ≤ |l x| + |u x| :=
    max_le (by linarith [le_abs_self (l x), abs_nonneg (u x)])
      (by linarith [le_abs_self (u x), abs_nonneg (l x)])
  exact ⟨by linarith [neg_abs_le (l x), abs_nonneg (u x)], hhi.trans hmax⟩

end Pointwise

section MeasureWaterFill

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Square-integrability of `waterFillFun l u h lam` whenever `l, u, h ∈ L²(μ)` on a finite
measure space. -/
theorem memLp_waterFillFun {l u h : α → ℝ} (hl : MemLp l 2 μ) (hu : MemLp u 2 μ)
    (hh : MemLp h 2 μ) (lam : ℝ) : MemLp (waterFillFun l u h lam) 2 μ :=
  hl.sup (hu.inf (hh.sub (memLp_const lam)))

/-- Canonical lattice lift of the water-filling operator to `Lp ℝ 2 μ`:
`waterFillLp l u h lam = l ⊔ (u ⊓ (h - Lp.const 2 μ lam))`. -/
noncomputable def waterFillLp (l u h : Lp ℝ 2 μ) (lam : ℝ) : Lp ℝ 2 μ :=
  l ⊔ (u ⊓ (h - Lp.const 2 μ lam))

/-- Definitional unfolding of `waterFillLp`. -/
theorem waterFillLp_def (l u h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillLp l u h lam = l ⊔ (u ⊓ (h - Lp.const 2 μ lam)) := rfl

/-- Almost-everywhere identification of `waterFillLp l u h lam` with `waterFillFun l u h lam`. -/
theorem waterFillLp_ae_eq (l u h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillLp l u h lam =ᵐ[μ] waterFillFun l u h lam := by
  filter_upwards [Lp.coeFn_sup l (u ⊓ (h - Lp.const 2 μ lam)),
    Lp.coeFn_inf u (h - Lp.const 2 μ lam), Lp.coeFn_sub h (Lp.const 2 μ lam),
    Lp.coeFn_const 2 μ lam] with x hsup hinf hsub hconst
  simp only [Pi.sup_apply, Pi.inf_apply, Pi.sub_apply, Function.const_apply]
    at hsup hinf hsub hconst
  rw [waterFillLp_def, hsup, hinf, hsub, hconst, waterFillFun_apply]

/-- Almost-everywhere box bounds for `waterFillLp l u h lam` under `l ≤ᵐ[μ] u`. -/
theorem waterFillLp_ae_mem_Icc {l u : Lp ℝ 2 μ} (hlu : l ≤ᵐ[μ] u) (h : Lp ℝ 2 μ) (lam : ℝ) :
    ∀ᵐ x ∂μ, l x ≤ waterFillLp l u h lam x ∧ waterFillLp l u h lam x ≤ u x := by
  filter_upwards [waterFillLp_ae_eq l u h lam, hlu] with x hx hlux
  rw [hx]; exact waterFillFun_mem_Icc hlux

/-- Antitonicity of `lam ↦ waterFillLp l u h lam` in `Lp ℝ 2 μ`. -/
theorem antitone_waterFillLp (l u h : Lp ℝ 2 μ) : Antitone (waterFillLp l u h) := by
  intro lam₁ lam₂ hlam
  rw [← Lp.coeFn_le]
  filter_upwards [waterFillLp_ae_eq l u h lam₁, waterFillLp_ae_eq l u h lam₂] with x h₁ h₂
  rw [h₁, h₂]; exact waterFillFun_antitone l u h x hlam

/-- Global `√(μ.real Set.univ)`-Lipschitz continuity of `lam ↦ waterFillLp l u h lam` into
`Lp ℝ 2 μ`. -/
theorem lipschitzWith_waterFillLp (l u h : Lp ℝ 2 μ) :
    LipschitzWith (NNReal.mk √(μ.real Set.univ) (Real.sqrt_nonneg _)) (waterFillLp l u h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro lam₁ lam₂
  simp only [dist_eq_norm, NNReal.coe_mk, Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : ∀ᵐ x ∂μ,
      inner ℝ ((waterFillLp l u h lam₁ - waterFillLp l u h lam₂) x)
        ((waterFillLp l u h lam₁ - waterFillLp l u h lam₂) x) ≤ |lam₁ - lam₂| ^ 2 := by
    filter_upwards [Lp.coeFn_sub (waterFillLp l u h lam₁) (waterFillLp l u h lam₂),
      waterFillLp_ae_eq l u h lam₁, waterFillLp_ae_eq l u h lam₂] with x hsub h₁ h₂
    simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial] at hsub ⊢
    rw [hsub, h₁, h₂, ← sq]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_waterFillFun_sub_le l u h lam₁ lam₂ x) 2
  have hle := integral_mono_ae (L2.integrable_inner _ _) (integrable_const (|lam₁ - lam₂| ^ 2)) hae
  simpa [integral_const, smul_eq_mul] using hle

/-- Continuity of `lam ↦ waterFillLp l u h lam` into `Lp ℝ 2 μ`. -/
theorem continuous_waterFillLp (l u h : Lp ℝ 2 μ) : Continuous (waterFillLp l u h) :=
  (lipschitzWith_waterFillLp l u h).continuous

/-- Dual budget integral functional `lam ↦ ∫ x, waterFillLp l u h lam x ∂μ`. -/
noncomputable def waterFillIntegral (l u h : Lp ℝ 2 μ) (lam : ℝ) : ℝ :=
  ∫ x, waterFillLp l u h lam x ∂μ

/-- Definitional unfolding of `waterFillIntegral`. -/
theorem waterFillIntegral_def (l u h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillIntegral l u h lam = ∫ x, waterFillLp l u h lam x ∂μ := rfl

/-- Expression of `waterFillIntegral l u h lam` as the Bochner integral of `waterFillFun`. -/
theorem waterFillIntegral_eq_integral_waterFillFun (l u h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillIntegral l u h lam = ∫ x, waterFillFun l u h lam x ∂μ :=
  integral_congr_ae (waterFillLp_ae_eq l u h lam)

/-- Antitonicity of `lam ↦ waterFillIntegral l u h lam`. -/
theorem antitone_waterFillIntegral (l u h : Lp ℝ 2 μ) : Antitone (waterFillIntegral l u h) :=
  fun _ _ hlam ↦ integral_mono_ae (integrable_of_lp _) (integrable_of_lp _)
    ((Lp.coeFn_le _ _).mpr (antitone_waterFillLp l u h hlam))

/-- Global `μ.real Set.univ`-Lipschitz bound on `waterFillIntegral l u h`. -/
theorem abs_waterFillIntegral_sub_le (l u h : Lp ℝ 2 μ) (lam₁ lam₂ : ℝ) :
    |waterFillIntegral l u h lam₁ - waterFillIntegral l u h lam₂| ≤
      μ.real Set.univ * |lam₁ - lam₂| := by
  have hint₁ : Integrable (waterFillFun l u h lam₁) μ :=
    (memLp_waterFillFun (Lp.memLp l) (Lp.memLp u) (Lp.memLp h) lam₁).integrable one_le_two
  have hint₂ : Integrable (waterFillFun l u h lam₂) μ :=
    (memLp_waterFillFun (Lp.memLp l) (Lp.memLp u) (Lp.memLp h) lam₂).integrable one_le_two
  rw [waterFillIntegral_eq_integral_waterFillFun, waterFillIntegral_eq_integral_waterFillFun,
    ← integral_sub hint₁ hint₂]
  calc |∫ x, (waterFillFun l u h lam₁ x - waterFillFun l u h lam₂ x) ∂μ|
      ≤ ∫ x, |waterFillFun l u h lam₁ x - waterFillFun l u h lam₂ x| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x, |lam₁ - lam₂| ∂μ :=
        integral_mono (hint₁.sub hint₂).abs (integrable_const _)
          (abs_waterFillFun_sub_le l u h lam₁ lam₂)
    _ = μ.real Set.univ * |lam₁ - lam₂| := by simp [integral_const, smul_eq_mul]

/-- Global `μ.real Set.univ`-Lipschitz continuity of `waterFillIntegral l u h`. -/
theorem lipschitzWith_waterFillIntegral (l u h : Lp ℝ 2 μ) :
    LipschitzWith (NNReal.mk (μ.real Set.univ) measureReal_nonneg) (waterFillIntegral l u h) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro lam₁ lam₂
  simpa [Real.dist_eq] using abs_waterFillIntegral_sub_le l u h lam₁ lam₂

/-- Continuity of `lam ↦ waterFillIntegral l u h lam`. -/
theorem continuous_waterFillIntegral (l u h : Lp ℝ 2 μ) : Continuous (waterFillIntegral l u h) :=
  (lipschitzWith_waterFillIntegral l u h).continuous

/-- Dominated-convergence limit at `+∞`: `waterFillIntegral l u h lam → ∫ x, l x ∂μ`. -/
theorem tendsto_waterFillIntegral_atTop (l u h : Lp ℝ 2 μ) :
    Tendsto (waterFillIntegral l u h) atTop (𝓝 (∫ x, l x ∂μ)) := by
  have hfun : waterFillIntegral l u h = fun lam ↦ ∫ x, waterFillFun l u h lam x ∂μ :=
    funext (waterFillIntegral_eq_integral_waterFillFun l u h)
  rw [hfun]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |l x| + |u x|)
    (Eventually.of_forall fun lam ↦
      (memLp_waterFillFun (Lp.memLp l) (Lp.memLp u) (Lp.memLp h) lam).aestronglyMeasurable)
    (Eventually.of_forall fun lam ↦ Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_waterFillFun_le_add_abs l u h lam x)
    ((integrable_of_lp l).abs.add (integrable_of_lp u).abs)
    (Eventually.of_forall fun x ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (h x - l x)] with lam hlam
  exact (waterFillFun_of_le_left (by linarith [mem_Ici.mp hlam])).symm

/-- Dominated-convergence limit at `-∞`: `waterFillIntegral l u h lam → ∫ x, u x ∂μ` whenever
`l ≤ᵐ[μ] u`. -/
theorem tendsto_waterFillIntegral_atBot {l u : Lp ℝ 2 μ} (hlu : l ≤ᵐ[μ] u) (h : Lp ℝ 2 μ) :
    Tendsto (waterFillIntegral l u h) atBot (𝓝 (∫ x, u x ∂μ)) := by
  have hfun : waterFillIntegral l u h = fun lam ↦ ∫ x, waterFillFun l u h lam x ∂μ :=
    funext (waterFillIntegral_eq_integral_waterFillFun l u h)
  rw [hfun]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |l x| + |u x|)
    (Eventually.of_forall fun lam ↦
      (memLp_waterFillFun (Lp.memLp l) (Lp.memLp u) (Lp.memLp h) lam).aestronglyMeasurable)
    (Eventually.of_forall fun lam ↦ Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_waterFillFun_le_add_abs l u h lam x)
    ((integrable_of_lp l).abs.add (integrable_of_lp u).abs) ?_
  filter_upwards [hlu] with x hlux
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Iic_mem_atBot (h x - u x)] with lam hlam
  exact (waterFillFun_of_ge_right hlux (by linarith [mem_Iic.mp hlam])).symm

/-- Intermediate Value Theorem existence of a finite dual multiplier `lam : ℝ` solving
`waterFillIntegral l u h lam = B` unconditionally on the strict interior budget range
`∫ x, l x ∂μ < B < ∫ x, u x ∂μ`. -/
theorem exists_waterFillIntegral_eq {l u : Lp ℝ 2 μ} {B : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hlB : ∫ x, l x ∂μ < B) (hBu : B < ∫ x, u x ∂μ) (h : Lp ℝ 2 μ) :
    ∃ lam : ℝ, waterFillIntegral l u h lam = B := by
  obtain ⟨lamHi, hHi⟩ := ((tendsto_order.mp (tendsto_waterFillIntegral_atTop l u h)).2 B hlB).exists
  obtain ⟨lamLo, hLo⟩ :=
    ((tendsto_order.mp (tendsto_waterFillIntegral_atBot hlu h)).1 B hBu).exists
  have hle : lamLo ≤ lamHi := by
    by_contra hlt
    have hanti := antitone_waterFillIntegral l u h (not_le.mp hlt).le
    linarith
  obtain ⟨lam, -, hlam⟩ := intermediate_value_Icc' hle
    (continuous_waterFillIntegral l u h).continuousOn ⟨hHi.le, hLo.le⟩
  exact ⟨lam, hlam⟩

/-- Canonical choice of dual root solving `waterFillIntegral l u h lam = B` (`0` if none exists).
-/
noncomputable def waterFillDualRootLp (l u h : Lp ℝ 2 μ) (B : ℝ) : ℝ :=
  @dite ℝ (∃ lam : ℝ, waterFillIntegral l u h lam = B) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ 0)

/-- Definitional unfolding of `waterFillDualRootLp`. -/
theorem waterFillDualRootLp_def (l u h : Lp ℝ 2 μ) (B : ℝ) :
    waterFillDualRootLp l u h B =
      @dite ℝ (∃ lam : ℝ, waterFillIntegral l u h lam = B) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ 0) := rfl

/-- On the strict interior budget range `∫ l < B < ∫ u`, `waterFillDualRootLp l u h B` solves
`waterFillIntegral l u h lam = B`. -/
theorem waterFillIntegral_waterFillDualRootLp {l u : Lp ℝ 2 μ} {B : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hlB : ∫ x, l x ∂μ < B) (hBu : B < ∫ x, u x ∂μ) (h : Lp ℝ 2 μ) :
    waterFillIntegral l u h (waterFillDualRootLp l u h B) = B := by
  have hex := exists_waterFillIntegral_eq hlu hlB hBu h
  rw [waterFillDualRootLp_def, dite_eq_left hex]
  exact Classical.choose_spec hex

end MeasureWaterFill

end WaterFilling

/-! ### Hilbert Projection, Variational Inequality, KKT Optimality, and Non-Expansiveness -/

section HilbertProjectionAndOptimality

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Hilbert metric projection of `h : Lp ℝ 2 μ` onto `lpBoxSimplexSet l u B` (returning `0` when
the feasible set is empty). Covers both strict interior budgets and boundary endpoints `B = ∫ l`,
`B = ∫ u`. -/
noncomputable def lpBoxSimplexProj (l u : Lp ℝ 2 μ) (B : ℝ) (h : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  @dite (Lp ℝ 2 μ) (lpBoxSimplexSet l u B).Nonempty (Classical.propDecidable _)
    (fun hne ↦ GameTheory.hilbertProjection (lpBoxSimplexSet l u B) hne
      (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B) h)
    (fun _ ↦ 0)

/-- Definitional unfolding of `lpBoxSimplexProj`. -/
theorem lpBoxSimplexProj_def (l u : Lp ℝ 2 μ) (B : ℝ) (h : Lp ℝ 2 μ) :
    lpBoxSimplexProj l u B h =
      @dite (Lp ℝ 2 μ) (lpBoxSimplexSet l u B).Nonempty (Classical.propDecidable _)
        (fun hne ↦ GameTheory.hilbertProjection (lpBoxSimplexSet l u B) hne
          (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B) h)
        (fun _ ↦ 0) := rfl

/-- Identification of `lpBoxSimplexProj` with `GameTheory.hilbertProjection` whenever the feasible
set is nonempty. -/
theorem lpBoxSimplexProj_eq_hilbertProjection {l u : Lp ℝ 2 μ} {B : ℝ}
    (hne : (lpBoxSimplexSet l u B).Nonempty) (h : Lp ℝ 2 μ) :
    lpBoxSimplexProj l u B h =
      GameTheory.hilbertProjection (lpBoxSimplexSet l u B) hne
        (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B) h := by
  rw [lpBoxSimplexProj_def, dite_eq_left hne]

/-- Membership of `lpBoxSimplexProj l u B h` in `lpBoxSimplexSet l u B`. -/
theorem lpBoxSimplexProj_mem {l u : Lp ℝ 2 μ} {B : ℝ} (hne : (lpBoxSimplexSet l u B).Nonempty)
    (h : Lp ℝ 2 μ) : lpBoxSimplexProj l u B h ∈ lpBoxSimplexSet l u B := by
  rw [lpBoxSimplexProj_eq_hilbertProjection hne h]
  exact GameTheory.hilbertProjection_mem (lpBoxSimplexSet l u B) hne
    (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B) h

/-- Every feasible element of `lpBoxSimplexSet l u B` is fixed by `lpBoxSimplexProj l u B`. -/
@[simp]
theorem lpBoxSimplexProj_eq_self {l u : Lp ℝ 2 μ} {B : ℝ} {v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSimplexSet l u B) : lpBoxSimplexProj l u B v = v := by
  have hne : (lpBoxSimplexSet l u B).Nonempty := ⟨v, hv⟩
  rw [lpBoxSimplexProj_eq_hilbertProjection hne v]
  exact GameTheory.hilbertProjection_eq_self hne (isComplete_lpBoxSimplexSet l u B)
    (convex_lpBoxSimplexSet l u B) hv

/-- Idempotence of `lpBoxSimplexProj l u B` when `lpBoxSimplexSet l u B` is nonempty. -/
@[simp]
theorem lpBoxSimplexProj_idem {l u : Lp ℝ 2 μ} {B : ℝ} (hne : (lpBoxSimplexSet l u B).Nonempty)
    (h : Lp ℝ 2 μ) :
    lpBoxSimplexProj l u B (lpBoxSimplexProj l u B h) = lpBoxSimplexProj l u B h :=
  lpBoxSimplexProj_eq_self (lpBoxSimplexProj_mem hne h)

/-- At the lower boundary budget `B = ∫ x, l x ∂μ`, the projection equals `l`. -/
theorem lpBoxSimplexProj_eq_lower {l u : Lp ℝ 2 μ} {B : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hB : B = ∫ x, l x ∂μ) (h : Lp ℝ 2 μ) : lpBoxSimplexProj l u B h = l := by
  have hne : (lpBoxSimplexSet l u B).Nonempty :=
    ⟨l, ⟨hlu.mono fun _ hx ↦ ⟨le_rfl, hx⟩, hB.symm⟩⟩
  exact eq_lower_of_isLpBoxSimplexFeasible_of_integral_eq (lpBoxSimplexProj_mem hne h) hB

/-- At the upper boundary budget `B = ∫ x, u x ∂μ`, the projection equals `u`. -/
theorem lpBoxSimplexProj_eq_upper {l u : Lp ℝ 2 μ} {B : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hB : B = ∫ x, u x ∂μ) (h : Lp ℝ 2 μ) : lpBoxSimplexProj l u B h = u := by
  have hne : (lpBoxSimplexSet l u B).Nonempty :=
    ⟨u, ⟨hlu.mono fun _ hx ↦ ⟨hx, le_rfl⟩, hB.symm⟩⟩
  exact eq_upper_of_isLpBoxSimplexFeasible_of_integral_eq (lpBoxSimplexProj_mem hne h) hB

/-- Feasibility of `waterFillLp l u h lam` whenever `l ≤ᵐ[μ] u` and
`waterFillIntegral l u h lam = B`. -/
theorem isLpBoxSimplexFeasible_waterFillLp {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) :
    IsLpBoxSimplexFeasible l u B (waterFillLp l u h lam) :=
  ⟨waterFillLp_ae_mem_Icc hlu h lam, hint⟩

private lemma scalar_waterFill_vi {a b y x : ℝ} (hab : a ≤ b) (hay : a ≤ y) (hyb : y ≤ b) :
    (x - max a (min b x)) * (y - max a (min b x)) ≤ 0 := by
  rcases le_total x a with hxa | hxa
  · rw [max_eq_left ((min_le_right b x).trans hxa)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa) (sub_nonneg.mpr hay)
  · rcases le_total x b with hxb | hxb
    · rw [min_eq_right hxb, max_eq_right hxa, sub_self, zero_mul]
    · rw [min_eq_left hxb, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxb) (sub_nonpos.mpr hyb)

/-- Obtuse-angle variational inequality for any water-filling dual root in `Lp ℝ 2 μ`:
`inner ℝ (h - waterFillLp l u h lam) (v - waterFillLp l u h lam) ≤ 0` for every feasible `v`. -/
theorem inner_waterFillLp_le_zero {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) {v : Lp ℝ 2 μ} (hv : v ∈ lpBoxSimplexSet l u B) :
    inner ℝ (h - waterFillLp l u h lam) (v - waterFillLp l u h lam) ≤ 0 := by
  set z := waterFillLp l u h lam
  have hlam : inner ℝ (Lp.const 2 μ lam) (v - z) = 0 := by
    rw [const_eq_smul_const_one, real_inner_smul_left, inner_sub_right,
      ← integral_lp_eq_inner_const_one, ← integral_lp_eq_inner_const_one, hv.2,
      show ∫ x, z x ∂μ = B from hint, sub_self, mul_zero]
  have hshift : inner ℝ (h - z) (v - z) = inner ℝ ((h - Lp.const 2 μ lam) - z) (v - z) := by
    calc inner ℝ (h - z) (v - z)
        = inner ℝ (h - z) (v - z) - inner ℝ (Lp.const 2 μ lam) (v - z) := by rw [hlam, sub_zero]
      _ = inner ℝ ((h - z) - Lp.const 2 μ lam) (v - z) := (inner_sub_left _ _ _).symm
      _ = inner ℝ ((h - Lp.const 2 μ lam) - z) (v - z) := by congr 1; abel
  rw [hshift, L2.inner_def]
  refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub (h - Lp.const 2 μ lam) z, Lp.coeFn_sub h (Lp.const 2 μ lam),
    Lp.coeFn_const 2 μ lam, Lp.coeFn_sub v z, waterFillLp_ae_eq l u h lam, hlu, hv.1]
    with x h1 h2 h3 h4 hz hlux hvx
  simp only [Pi.sub_apply, Function.const_apply, RCLike.inner_apply, conj_trivial]
    at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, hz, mul_comm]
  exact scalar_waterFill_vi hlux hvx.1 hvx.2

/-- Every feasible water-filling dual root solves the Stampacchia variational inequality
`VI(lpBoxSimplexSet l u B, fun v ↦ v - h)`. -/
theorem isVariationalInequalitySol_waterFillLp {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) :
    GameTheory.IsVariationalInequalitySol (lpBoxSimplexSet l u B) (fun v ↦ v - h)
      (waterFillLp l u h lam) := by
  refine ⟨isLpBoxSimplexFeasible_waterFillLp hlu hint, fun v hv ↦ ?_⟩
  have hle := inner_waterFillLp_le_zero hlu hint hv
  dsimp only
  rwa [show waterFillLp l u h lam - h = -(h - waterFillLp l u h lam) by abel,
    inner_neg_left, neg_nonneg]

/-- `lpBoxSimplexProj l u B h` solves the Stampacchia variational inequality
`VI(lpBoxSimplexSet l u B, fun v ↦ v - h)` whenever the feasible set is nonempty. -/
theorem isVariationalInequalitySol_lpBoxSimplexProj {l u : Lp ℝ 2 μ} {B : ℝ}
    (hne : (lpBoxSimplexSet l u B).Nonempty) (h : Lp ℝ 2 μ) :
    GameTheory.IsVariationalInequalitySol (lpBoxSimplexSet l u B) (fun v ↦ v - h)
      (lpBoxSimplexProj l u B h) := by
  refine ⟨lpBoxSimplexProj_mem hne h, fun v hv ↦ ?_⟩
  have hle : inner ℝ (h - lpBoxSimplexProj l u B h) (v - lpBoxSimplexProj l u B h) ≤ 0 := by
    rw [lpBoxSimplexProj_eq_hilbertProjection hne h]
    exact GameTheory.inner_hilbertProjection_le_zero hne (isComplete_lpBoxSimplexSet l u B)
      (convex_lpBoxSimplexSet l u B) h hv
  dsimp only
  rwa [show lpBoxSimplexProj l u B h - h = -(h - lpBoxSimplexProj l u B h) by abel,
    inner_neg_left, neg_nonneg]

/-- Any dual root `lam` solving `waterFillIntegral l u h lam = B` produces the exact Hilbert
metric projection onto `lpBoxSimplexSet l u B`. -/
theorem waterFillLp_eq_hilbertProjection {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) (hne : (lpBoxSimplexSet l u B).Nonempty) :
    waterFillLp l u h lam =
      GameTheory.hilbertProjection (lpBoxSimplexSet l u B) hne
        (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B) h :=
  (GameTheory.eq_hilbertProjection_iff hne (isComplete_lpBoxSimplexSet l u B)
    (convex_lpBoxSimplexSet l u B)).mpr
    ⟨isLpBoxSimplexFeasible_waterFillLp hlu hint, fun _ hv ↦ inner_waterFillLp_le_zero hlu hint hv⟩

/-- Any dual root `lam` solving `waterFillIntegral l u h lam = B` yields
`waterFillLp l u h lam = lpBoxSimplexProj l u B h`. -/
theorem waterFillLp_eq_lpBoxSimplexProj {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) :
    waterFillLp l u h lam = lpBoxSimplexProj l u B h := by
  have hne : (lpBoxSimplexSet l u B).Nonempty :=
    ⟨waterFillLp l u h lam, isLpBoxSimplexFeasible_waterFillLp hlu hint⟩
  rw [lpBoxSimplexProj_eq_hilbertProjection hne h]
  exact waterFillLp_eq_hilbertProjection hlu hint hne

/-- On the strict interior budget range `∫ l < B < ∫ u`, `lpBoxSimplexProj l u B h` coincides with
the water-filling operator evaluated at `waterFillDualRootLp l u h B`. -/
theorem lpBoxSimplexProj_eq_waterFillLp_dualRoot {l u : Lp ℝ 2 μ} {B : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hlB : ∫ x, l x ∂μ < B) (hBu : B < ∫ x, u x ∂μ) (h : Lp ℝ 2 μ) :
    lpBoxSimplexProj l u B h = waterFillLp l u h (waterFillDualRootLp l u h B) :=
  (waterFillLp_eq_lpBoxSimplexProj hlu
    (waterFillIntegral_waterFillDualRootLp hlu hlB hBu h)).symm

/-- Existential water-filling representation of `lpBoxSimplexProj` on the strict interior budget
range `∫ l < B < ∫ u`. -/
theorem exists_waterFillLp_eq_lpBoxSimplexProj {l u : Lp ℝ 2 μ} {B : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hlB : ∫ x, l x ∂μ < B) (hBu : B < ∫ x, u x ∂μ) (h : Lp ℝ 2 μ) :
    ∃ lam : ℝ, waterFillIntegral l u h lam = B ∧ lpBoxSimplexProj l u B h = waterFillLp l u h lam :=
  ⟨waterFillDualRootLp l u h B, waterFillIntegral_waterFillDualRootLp hlu hlB hBu h,
    lpBoxSimplexProj_eq_waterFillLp_dualRoot hlu hlB hBu h⟩

/-- Primal invariance across arbitrary dual roots solving `waterFillIntegral l u h lam = B`. -/
theorem waterFillLp_eq_of_waterFillIntegral_eq {l u h : Lp ℝ 2 μ} {B lam₁ lam₂ : ℝ}
    (hlu : l ≤ᵐ[μ] u) (h₁ : waterFillIntegral l u h lam₁ = B)
    (h₂ : waterFillIntegral l u h lam₂ = B) :
    waterFillLp l u h lam₁ = waterFillLp l u h lam₂ :=
  (waterFillLp_eq_lpBoxSimplexProj hlu h₁).trans (waterFillLp_eq_lpBoxSimplexProj hlu h₂).symm

/-- Quadratic strong-convexity gap in `Lp ℝ 2 μ`:
`‖p - h‖ ^ 2 + ‖v - p‖ ^ 2 ≤ ‖v - h‖ ^ 2` for `p = lpBoxSimplexProj l u B h`. -/
theorem norm_lpBoxSimplexProj_sub_sq_add_le {l u : Lp ℝ 2 μ} {B : ℝ}
    (hne : (lpBoxSimplexSet l u B).Nonempty) (h : Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSimplexSet l u B) :
    ‖lpBoxSimplexProj l u B h - h‖ ^ 2 + ‖v - lpBoxSimplexProj l u B h‖ ^ 2 ≤ ‖v - h‖ ^ 2 := by
  have hvi : inner ℝ (h - lpBoxSimplexProj l u B h) (v - lpBoxSimplexProj l u B h) ≤ 0 := by
    rw [lpBoxSimplexProj_eq_hilbertProjection hne h]
    exact GameTheory.inner_hilbertProjection_le_zero hne (isComplete_lpBoxSimplexSet l u B)
      (convex_lpBoxSimplexSet l u B) h hv
  set p := lpBoxSimplexProj l u B h
  have hexp : ‖v - h‖ ^ 2 = ‖v - p‖ ^ 2 - 2 * inner ℝ (h - p) (v - p) + ‖h - p‖ ^ 2 := by
    rw [show v - h = (v - p) - (h - p) by abel, norm_sub_sq_real, real_inner_comm]
  rw [norm_sub_rev p h]; linarith

/-- Global squared-$L^2$ optimality of `lpBoxSimplexProj l u B h`. -/
theorem norm_lpBoxSimplexProj_sub_sq_le {l u : Lp ℝ 2 μ} {B : ℝ}
    (hne : (lpBoxSimplexSet l u B).Nonempty) (h : Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSimplexSet l u B) :
    ‖lpBoxSimplexProj l u B h - h‖ ^ 2 ≤ ‖v - h‖ ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (norm_lpBoxSimplexProj_sub_sq_add_le hne h hv)

/-- `IsMinOn` formulation of squared-$L^2$ optimality for `lpBoxSimplexProj`. -/
theorem isMinOn_norm_sq_lpBoxSimplexProj {l u : Lp ℝ 2 μ} {B : ℝ}
    (hne : (lpBoxSimplexSet l u B).Nonempty) (h : Lp ℝ 2 μ) :
    IsMinOn (fun v : Lp ℝ 2 μ ↦ ‖v - h‖ ^ 2) (lpBoxSimplexSet l u B) (lpBoxSimplexProj l u B h) :=
  isMinOn_iff.mpr fun _ hv ↦ norm_lpBoxSimplexProj_sub_sq_le hne h hv

/-- Strict uniqueness of the squared-$L^2$ minimizer on `lpBoxSimplexSet l u B`. -/
theorem eq_lpBoxSimplexProj_of_norm_sub_sq_le {l u : Lp ℝ 2 μ} {B : ℝ}
    (hne : (lpBoxSimplexSet l u B).Nonempty) {h v : Lp ℝ 2 μ} (hv : v ∈ lpBoxSimplexSet l u B)
    (hle : ‖v - h‖ ^ 2 ≤ ‖lpBoxSimplexProj l u B h - h‖ ^ 2) :
    v = lpBoxSimplexProj l u B h := by
  have hgap : ‖v - lpBoxSimplexProj l u B h‖ ^ 2 ≤ 0 := by
    linarith [norm_lpBoxSimplexProj_sub_sq_add_le hne h hv]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (v - lpBoxSimplexProj l u B h)]) (norm_nonneg _)))

/-- `IsMinOn` formulation of squared-$L^2$ optimality directly for any water-filling dual root. -/
theorem isMinOn_norm_sq_waterFillLp {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) :
    IsMinOn (fun v : Lp ℝ 2 μ ↦ ‖v - h‖ ^ 2) (lpBoxSimplexSet l u B) (waterFillLp l u h lam) := by
  have hne : (lpBoxSimplexSet l u B).Nonempty :=
    ⟨waterFillLp l u h lam, isLpBoxSimplexFeasible_waterFillLp hlu hint⟩
  rw [waterFillLp_eq_lpBoxSimplexProj hlu hint]
  exact isMinOn_norm_sq_lpBoxSimplexProj hne h

/-- Strict uniqueness of any water-filling dual root as minimizer of `v ↦ ‖v - h‖ ^ 2` on
`lpBoxSimplexSet l u B`. -/
theorem eq_waterFillLp_of_norm_sub_sq_le {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) {v : Lp ℝ 2 μ} (hv : v ∈ lpBoxSimplexSet l u B)
    (hle : ‖v - h‖ ^ 2 ≤ ‖waterFillLp l u h lam - h‖ ^ 2) :
    v = waterFillLp l u h lam := by
  have hne : (lpBoxSimplexSet l u B).Nonempty := ⟨v, hv⟩
  have hproj := waterFillLp_eq_lpBoxSimplexProj hlu hint
  rw [hproj] at hle ⊢
  exact eq_lpBoxSimplexProj_of_norm_sub_sq_le hne hv hle

/-- Lower-bound $L^2$ KKT multiplier `0 ⊔ (l - (h - Lp.const 2 μ lam))`. -/
noncomputable def waterFillLowerMultLp (l h : Lp ℝ 2 μ) (lam : ℝ) : Lp ℝ 2 μ :=
  0 ⊔ (l - (h - Lp.const 2 μ lam))

/-- Definitional unfolding of `waterFillLowerMultLp`. -/
theorem waterFillLowerMultLp_def (l h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillLowerMultLp l h lam = 0 ⊔ (l - (h - Lp.const 2 μ lam)) := rfl

/-- Upper-bound $L^2$ KKT multiplier `0 ⊔ ((h - Lp.const 2 μ lam) - u)`. -/
noncomputable def waterFillUpperMultLp (u h : Lp ℝ 2 μ) (lam : ℝ) : Lp ℝ 2 μ :=
  0 ⊔ ((h - Lp.const 2 μ lam) - u)

/-- Definitional unfolding of `waterFillUpperMultLp`. -/
theorem waterFillUpperMultLp_def (u h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillUpperMultLp u h lam = 0 ⊔ ((h - Lp.const 2 μ lam) - u) := rfl

/-- Karush–Kuhn–Tucker optimality system in `Lp ℝ 2 μ` for minimizing `‖v - h‖ ^ 2` over
`lpBoxSimplexSet l u B`. -/
def IsLpBoxSimplexKKT (l u : Lp ℝ 2 μ) (B : ℝ) (h z : Lp ℝ 2 μ) (lam : ℝ)
    (muLow muUpp : Lp ℝ 2 μ) : Prop :=
  IsLpBoxSimplexFeasible l u B z ∧
    z - h + Lp.const 2 μ lam - muLow + muUpp = 0 ∧
    0 ≤ muLow ∧ 0 ≤ muUpp ∧
    (∀ᵐ x ∂μ, muLow x * (l x - z x) = 0) ∧
    (∀ᵐ x ∂μ, muUpp x * (z x - u x) = 0)

/-- Definitional unfolding of `IsLpBoxSimplexKKT`. -/
theorem isLpBoxSimplexKKT_def (l u : Lp ℝ 2 μ) (B : ℝ) (h z : Lp ℝ 2 μ) (lam : ℝ)
    (muLow muUpp : Lp ℝ 2 μ) :
    IsLpBoxSimplexKKT l u B h z lam muLow muUpp =
      (IsLpBoxSimplexFeasible l u B z ∧
        z - h + Lp.const 2 μ lam - muLow + muUpp = 0 ∧
        0 ≤ muLow ∧ 0 ≤ muUpp ∧
        (∀ᵐ x ∂μ, muLow x * (l x - z x) = 0) ∧
        (∀ᵐ x ∂μ, muUpp x * (z x - u x) = 0)) := rfl

@[simp, grind =]
theorem isLpBoxSimplexKKT_iff {l u : Lp ℝ 2 μ} {B : ℝ} {h z : Lp ℝ 2 μ} {lam : ℝ}
    {muLow muUpp : Lp ℝ 2 μ} :
    IsLpBoxSimplexKKT l u B h z lam muLow muUpp ↔
      IsLpBoxSimplexFeasible l u B z ∧
        z - h + Lp.const 2 μ lam - muLow + muUpp = 0 ∧
        0 ≤ muLow ∧ 0 ≤ muUpp ∧
        (∀ᵐ x ∂μ, muLow x * (l x - z x) = 0) ∧
        (∀ᵐ x ∂μ, muUpp x * (z x - u x) = 0) := Iff.rfl

private lemma waterFillLowerMultLp_ae_eq (l h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillLowerMultLp l h lam =ᵐ[μ] fun x ↦ max 0 (l x - (h x - lam)) := by
  filter_upwards [Lp.coeFn_sup 0 (l - (h - Lp.const 2 μ lam)), Lp.coeFn_zero ℝ 2 μ,
    Lp.coeFn_sub l (h - Lp.const 2 μ lam), Lp.coeFn_sub h (Lp.const 2 μ lam),
    Lp.coeFn_const 2 μ lam] with x hsup h0 hsub1 hsub2 hc
  simp only [Pi.sup_apply, Pi.zero_apply, Pi.sub_apply, Function.const_apply]
    at hsup h0 hsub1 hsub2 hc
  rw [waterFillLowerMultLp_def, hsup, h0, hsub1, hsub2, hc]

private lemma waterFillUpperMultLp_ae_eq (u h : Lp ℝ 2 μ) (lam : ℝ) :
    waterFillUpperMultLp u h lam =ᵐ[μ] fun x ↦ max 0 ((h x - lam) - u x) := by
  filter_upwards [Lp.coeFn_sup 0 ((h - Lp.const 2 μ lam) - u), Lp.coeFn_zero ℝ 2 μ,
    Lp.coeFn_sub (h - Lp.const 2 μ lam) u, Lp.coeFn_sub h (Lp.const 2 μ lam),
    Lp.coeFn_const 2 μ lam] with x hsup h0 hsub1 hsub2 hc
  simp only [Pi.sup_apply, Pi.zero_apply, Pi.sub_apply, Function.const_apply]
    at hsup h0 hsub1 hsub2 hc
  rw [waterFillUpperMultLp_def, hsup, h0, hsub1, hsub2, hc]

/-- Any water-filling dual root satisfies `IsLpBoxSimplexKKT` with the explicit $L^2$ multipliers
`waterFillLowerMultLp` and `waterFillUpperMultLp`. -/
theorem isLpBoxSimplexKKT_waterFillLp {l u h : Lp ℝ 2 μ} {B lam : ℝ} (hlu : l ≤ᵐ[μ] u)
    (hint : waterFillIntegral l u h lam = B) :
    IsLpBoxSimplexKKT l u B h (waterFillLp l u h lam) lam
      (waterFillLowerMultLp l h lam) (waterFillUpperMultLp u h lam) := by
  set z := waterFillLp l u h lam
  set muLow := waterFillLowerMultLp l h lam
  set muUpp := waterFillUpperMultLp u h lam
  refine ⟨isLpBoxSimplexFeasible_waterFillLp hlu hint, ?_, le_sup_left, le_sup_left, ?_, ?_⟩
  · refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (z - h + Lp.const 2 μ lam - muLow) muUpp,
      Lp.coeFn_sub (z - h + Lp.const 2 μ lam) muLow,
      Lp.coeFn_add (z - h) (Lp.const 2 μ lam), Lp.coeFn_sub z h, Lp.coeFn_const 2 μ lam,
      Lp.coeFn_zero ℝ 2 μ, waterFillLp_ae_eq l u h lam, waterFillLowerMultLp_ae_eq l h lam,
      waterFillUpperMultLp_ae_eq u h lam, hlu]
      with x h1 h2 h3 h4 hc h0 hz hml hmu hlux
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Function.const_apply]
      at h1 h2 h3 h4 hc h0 ⊢
    rw [h1, h2, h3, h4, hc, h0, hz, hml, hmu, waterFillFun_apply]
    rcases le_total (h x - lam) (l x) with hlo | hlo
    · have hhi : h x - lam ≤ u x := hlo.trans hlux
      simp [min_eq_right hhi, max_eq_left hlo, sub_nonneg.mpr hlo, sub_nonpos.mpr hhi]; ring
    · rcases le_total (h x - lam) (u x) with hhi | hhi
      · simp [min_eq_right hhi, max_eq_right hlo, sub_nonpos.mpr hlo, sub_nonpos.mpr hhi]
      · simp [min_eq_left hhi, max_eq_right hlux, sub_nonpos.mpr hlo, sub_nonneg.mpr hhi]; ring
  · filter_upwards [waterFillLp_ae_eq l u h lam, waterFillLowerMultLp_ae_eq l h lam] with x hz hml
    rw [hz, hml]
    rcases le_total (h x - lam) (l x) with hlo | hlo
    · rw [waterFillFun_of_le_left hlo]; simp
    · simp [sub_nonpos.mpr hlo]
  · filter_upwards [waterFillLp_ae_eq l u h lam, waterFillUpperMultLp_ae_eq u h lam, hlu]
      with x hz hmu hlux
    rw [hz, hmu]
    rcases le_total (u x) (h x - lam) with hhi | hhi
    · rw [waterFillFun_of_ge_right hlux hhi]; simp
    · simp [sub_nonpos.mpr hhi]

/-- Variational inequality implied by any `IsLpBoxSimplexKKT` tuple in `Lp ℝ 2 μ`. -/
theorem IsLpBoxSimplexKKT.inner_sub_le_zero {l u h z muLow muUpp : Lp ℝ 2 μ} {B lam : ℝ}
    (hkkt : IsLpBoxSimplexKKT l u B h z lam muLow muUpp) {v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSimplexSet l u B) : inner ℝ (h - z) (v - z) ≤ 0 := by
  obtain ⟨hz, hstat, hlow_nn, hupp_nn, hlow_c, hupp_c⟩ := hkkt
  have hrew : h - z = Lp.const 2 μ lam - muLow + muUpp := by
    calc h - z
        = (h - z) + (z - h + Lp.const 2 μ lam - muLow + muUpp) := by rw [hstat, add_zero]
      _ = Lp.const 2 μ lam - muLow + muUpp := by abel
  have hlam : inner ℝ (Lp.const 2 μ lam) (v - z) = 0 := by
    rw [const_eq_smul_const_one, real_inner_smul_left, inner_sub_right,
      ← integral_lp_eq_inner_const_one, ← integral_lp_eq_inner_const_one, hv.2, hz.2, sub_self,
      mul_zero]
  have hlow : inner ℝ (-muLow) (v - z) ≤ 0 := by
    rw [L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [Lp.coeFn_neg muLow, Lp.coeFn_sub v z, (Lp.coeFn_nonneg muLow).mpr hlow_nn,
      hlow_c, hv.1] with x hneg hsub hnn hcomp hvx
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.zero_apply, RCLike.inner_apply, conj_trivial]
      at hneg hsub hnn ⊢
    rw [hneg, hsub]
    have h1 : (v x - z x) * -muLow x = -muLow x * (v x - l x) - muLow x * (l x - z x) := by ring
    rw [h1, hcomp, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnn) (sub_nonneg.mpr hvx.1)
  have hupp : inner ℝ muUpp (v - z) ≤ 0 := by
    rw [L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [Lp.coeFn_sub v z, (Lp.coeFn_nonneg muUpp).mpr hupp_nn, hupp_c, hv.1]
      with x hsub hnn hcomp hvx
    simp only [Pi.sub_apply, Pi.zero_apply, RCLike.inner_apply, conj_trivial] at hsub hnn ⊢
    rw [hsub]
    have h1 : (v x - z x) * muUpp x = muUpp x * (v x - u x) - muUpp x * (z x - u x) := by ring
    rw [h1, hcomp, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hnn (sub_nonpos.mpr hvx.2)
  rw [hrew, sub_eq_add_neg, inner_add_left, inner_add_left]; linarith

/-- Any `IsLpBoxSimplexKKT` primal point coincides with `lpBoxSimplexProj l u B h`. -/
theorem IsLpBoxSimplexKKT.eq_lpBoxSimplexProj {l u h z muLow muUpp : Lp ℝ 2 μ} {B lam : ℝ}
    (hkkt : IsLpBoxSimplexKKT l u B h z lam muLow muUpp) :
    z = lpBoxSimplexProj l u B h := by
  have hne : (lpBoxSimplexSet l u B).Nonempty := ⟨z, hkkt.1⟩
  rw [lpBoxSimplexProj_eq_hilbertProjection hne h]
  exact (GameTheory.eq_hilbertProjection_iff hne (isComplete_lpBoxSimplexSet l u B)
    (convex_lpBoxSimplexSet l u B)).mpr ⟨hkkt.1, fun _ hv ↦ hkkt.inner_sub_le_zero hv⟩

/-- Firm non-expansiveness of `lpBoxSimplexProj l u B` in `Lp ℝ 2 μ`. -/
theorem norm_lpBoxSimplexProj_sub_sq_le_inner (l u : Lp ℝ 2 μ) (B : ℝ) (h₁ h₂ : Lp ℝ 2 μ) :
    ‖lpBoxSimplexProj l u B h₁ - lpBoxSimplexProj l u B h₂‖ ^ 2 ≤
      inner ℝ (h₁ - h₂) (lpBoxSimplexProj l u B h₁ - lpBoxSimplexProj l u B h₂) := by
  by_cases hne : (lpBoxSimplexSet l u B).Nonempty
  · rw [lpBoxSimplexProj_eq_hilbertProjection hne h₁,
      lpBoxSimplexProj_eq_hilbertProjection hne h₂]
    exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hne (isComplete_lpBoxSimplexSet l u B)
      (convex_lpBoxSimplexSet l u B) h₁ h₂
  · rw [lpBoxSimplexProj_def, lpBoxSimplexProj_def, dite_eq_right hne, dite_eq_right hne]; simp

/-- Global `1`-Lipschitz non-expansiveness of `lpBoxSimplexProj l u B` in `Lp ℝ 2 μ`. -/
theorem lipschitzWith_one_lpBoxSimplexProj (l u : Lp ℝ 2 μ) (B : ℝ) :
    LipschitzWith 1 (lpBoxSimplexProj l u B) := by
  by_cases hne : (lpBoxSimplexSet l u B).Nonempty
  · have heq : lpBoxSimplexProj l u B =
        GameTheory.hilbertProjection (lpBoxSimplexSet l u B) hne
          (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B) :=
      funext (lpBoxSimplexProj_eq_hilbertProjection hne)
    rw [heq]
    exact GameTheory.lipschitzWith_one_hilbertProjection (lpBoxSimplexSet l u B) hne
      (isComplete_lpBoxSimplexSet l u B) (convex_lpBoxSimplexSet l u B)
  · have heq : lpBoxSimplexProj l u B = fun _ ↦ (0 : Lp ℝ 2 μ) :=
      funext fun _ ↦ by rw [lpBoxSimplexProj_def, dite_eq_right hne]
    rw [heq]
    exact (LipschitzWith.const (0 : Lp ℝ 2 μ)).weaken zero_le_one

/-- Norm non-expansiveness of `lpBoxSimplexProj l u B`. -/
theorem norm_lpBoxSimplexProj_sub_le (l u : Lp ℝ 2 μ) (B : ℝ) (h₁ h₂ : Lp ℝ 2 μ) :
    ‖lpBoxSimplexProj l u B h₁ - lpBoxSimplexProj l u B h₂‖ ≤ ‖h₁ - h₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_lpBoxSimplexProj l u B).dist_le_mul h₁ h₂

/-- Continuity of `lpBoxSimplexProj l u B` on `Lp ℝ 2 μ`. -/
theorem continuous_lpBoxSimplexProj (l u : Lp ℝ 2 μ) (B : ℝ) :
    Continuous (lpBoxSimplexProj l u B) :=
  (lipschitzWith_one_lpBoxSimplexProj l u B).continuous

end HilbertProjectionAndOptimality

/-! ### Nontrivial Discrete and Infinite-Dimensional Sharpness Witnesses -/

section Witnesses

private noncomputable def fin3CountLp (f : Fin 3 → ℝ) : Lp ℝ 2 (Measure.count : Measure (Fin 3)) :=
  (MemLp.of_discrete (f := f) (p := 2) (μ := Measure.count)).toLp f

private lemma fin3CountLp_coeFn (f : Fin 3 → ℝ) :
    ∀ i : Fin 3, fin3CountLp f i = f i := by
  have hae : ∀ᵐ i ∂(Measure.count : Measure (Fin 3)), fin3CountLp f i = f i := MemLp.coeFn_toLp _
  exact Measure.ae_count_iff.mp hae

private lemma integral_fin3CountLp (f : Fin 3 → ℝ) :
    ∫ i, fin3CountLp f i ∂(Measure.count : Measure (Fin 3)) = f 0 + f 1 + f 2 := by
  simp_rw [fin3CountLp_coeFn]
  rw [integral_count, Fin.sum_univ_three]

/-- Positive witness for `IsLpBoxSimplexFeasible` on `Fin 3` with counting measure:
`l = (1, 2, 3)`, `u = (5, 6, 7)`, `B = 12`, and strictly nonzero `v = (3, 4, 5)`. -/
theorem exists_isLpBoxSimplexFeasible_fin3_count :
    ∃ (l u v : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (B : ℝ),
      v ≠ 0 ∧ IsLpBoxSimplexFeasible l u B v := by
  refine ⟨fin3CountLp ![1, 2, 3], fin3CountLp ![5, 6, 7], fin3CountLp ![3, 4, 5], 12, ?_, ?_, ?_⟩
  · intro h0
    have hval : fin3CountLp ![3, 4, 5] (0 : Fin 3) = (0 : Lp ℝ 2 Measure.count) (0 : Fin 3) :=
      congrFun (congrArg (fun f : Lp ℝ 2 Measure.count ↦ ⇑f) h0) 0
    have hzero : ∀ᵐ i ∂(Measure.count : Measure (Fin 3)),
        (0 : Lp ℝ 2 (Measure.count : Measure (Fin 3))) i = 0 := Lp.coeFn_zero ℝ 2 Measure.count
    have h0' := hval.trans (Measure.ae_count_iff.mp hzero 0)
    simp [fin3CountLp_coeFn] at h0'
  · rw [Measure.ae_count_iff]; intro i; simp only [fin3CountLp_coeFn]; fin_cases i <;> norm_num
  · rw [integral_fin3CountLp]; norm_num

/-- Negative witness for `IsLpBoxSimplexFeasible` on `Fin 3` with counting measure:
`v = (3, 4, 6)` satisfies `l ≤ v ≤ u` yet violates the budget `B = 12`. -/
theorem exists_not_isLpBoxSimplexFeasible_fin3_count :
    ∃ (l u v : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (B : ℝ),
      (∀ᵐ i ∂Measure.count, l i ≤ v i ∧ v i ≤ u i) ∧ ¬ IsLpBoxSimplexFeasible l u B v := by
  refine ⟨fin3CountLp ![1, 2, 3], fin3CountLp ![5, 6, 7], fin3CountLp ![3, 4, 6], 12, ?_, ?_⟩
  · rw [Measure.ae_count_iff]; intro i; simp only [fin3CountLp_coeFn]; fin_cases i <;> norm_num
  · intro hv; have hsum := hv.2; rw [integral_fin3CountLp] at hsum; norm_num at hsum

/-- Budget infeasibility witness on `Fin 3` with counting measure: `l ≤ᵐ u` holds, yet `B = 20`
exceeds `∫ u = 18`. -/
theorem not_exists_isLpBoxSimplexFeasible_fin3_count_budget :
    ∃ (l u : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (B : ℝ),
      l ≤ᵐ[Measure.count] u ∧ ¬ ∃ v, IsLpBoxSimplexFeasible l u B v := by
  refine ⟨fin3CountLp ![1, 2, 3], fin3CountLp ![5, 6, 7], 20, ?_, ?_⟩
  · change ∀ᵐ i ∂Measure.count, fin3CountLp ![1, 2, 3] i ≤ fin3CountLp ![5, 6, 7] i
    rw [Measure.ae_count_iff]; intro i; simp only [fin3CountLp_coeFn]; fin_cases i <;> norm_num
  · rw [exists_isLpBoxSimplexFeasible_iff]
    rintro ⟨-, -, hBu⟩; rw [integral_fin3CountLp] at hBu; norm_num at hBu

/-- Concrete three-regime $L^2$ water-filling projection witness on `Fin 3` with counting measure:
for `l = (1, 2, 3)`, `u = (4, 6, 5)`, `h = (0, 5, 9)`, and `B = 10`, the dual root `lam = 1`
produces `lpBoxSimplexProj l u 10 h = (1, 4, 5)` (lower-clipped, interior, upper-clipped). -/
theorem lpBoxSimplexProj_fin3_count_witness :
    ∃ (l u h p : Lp ℝ 2 (Measure.count : Measure (Fin 3))),
      (∀ i, l i = (![1, 2, 3] : Fin 3 → ℝ) i) ∧
      (∀ i, u i = (![4, 6, 5] : Fin 3 → ℝ) i) ∧
      (∀ i, h i = (![0, 5, 9] : Fin 3 → ℝ) i) ∧
      (∀ i, p i = (![1, 4, 5] : Fin 3 → ℝ) i) ∧
      waterFillIntegral l u h 1 = 10 ∧
      lpBoxSimplexProj l u 10 h = p := by
  let l := fin3CountLp ![1, 2, 3]
  let u := fin3CountLp ![4, 6, 5]
  let h := fin3CountLp ![0, 5, 9]
  let p := fin3CountLp ![1, 4, 5]
  have hlu : l ≤ᵐ[Measure.count] u := by
    change ∀ᵐ i ∂Measure.count, l i ≤ u i
    rw [Measure.ae_count_iff]; intro i; simp only [l, u, fin3CountLp_coeFn]
    fin_cases i <;> norm_num
  have hwf : waterFillLp l u h 1 = p := by
    refine Lp.ext ?_
    filter_upwards [waterFillLp_ae_eq l u h 1] with i hi
    rw [hi, waterFillFun_apply]
    simp only [l, u, h, p, fin3CountLp_coeFn]; fin_cases i <;> norm_num
  have hint : waterFillIntegral l u h 1 = 10 := by
    rw [waterFillIntegral_def, hwf, integral_fin3CountLp]; norm_num
  exact ⟨l, u, h, p, fin3CountLp_coeFn _, fin3CountLp_coeFn _, fin3CountLp_coeFn _,
    fin3CountLp_coeFn _, hint, by rw [← waterFillLp_eq_lpBoxSimplexProj hlu hint, hwf]⟩

/-- Positive witness for `IsLpBoxSimplexKKT` on `Fin 3` with counting measure. -/
theorem exists_isLpBoxSimplexKKT_fin3_count :
    ∃ (l u h z muLow muUpp : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (B lam : ℝ),
      IsLpBoxSimplexKKT l u B h z lam muLow muUpp := by
  obtain ⟨l, u, h, _, hl, hu, _, _, hint, _⟩ := lpBoxSimplexProj_fin3_count_witness
  have hlu : l ≤ᵐ[Measure.count] u := by
    change ∀ᵐ i ∂Measure.count, l i ≤ u i
    rw [Measure.ae_count_iff]; intro i; rw [hl i, hu i]; fin_cases i <;> norm_num
  exact ⟨l, u, h, waterFillLp l u h 1, waterFillLowerMultLp l h 1, waterFillUpperMultLp u h 1,
    10, 1, isLpBoxSimplexKKT_waterFillLp hlu hint⟩

/-- Negative witness for `IsLpBoxSimplexKKT` on `Fin 3` with counting measure, breaking
stationarity while keeping primal feasibility and dual nonnegativity. -/
theorem exists_not_isLpBoxSimplexKKT_fin3_count :
    ∃ (l u h z muLow muUpp : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (B lam : ℝ),
      IsLpBoxSimplexFeasible l u B z ∧ 0 ≤ muLow ∧ 0 ≤ muUpp ∧
        ¬ IsLpBoxSimplexKKT l u B h z lam muLow muUpp := by
  let l := fin3CountLp ![1, 2, 3]
  let u := fin3CountLp ![4, 6, 5]
  let h := fin3CountLp ![0, 5, 9]
  let z := fin3CountLp ![1, 4, 5]
  let muLow := fin3CountLp ![1, 0, 0]
  let muUpp := fin3CountLp ![0, 0, 3]
  refine ⟨l, u, h, z, muLow, muUpp, 10, 1, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by rw [integral_fin3CountLp]; norm_num⟩
    rw [Measure.ae_count_iff]; intro i; simp only [l, u, z, fin3CountLp_coeFn]
    fin_cases i <;> norm_num
  · rw [← Lp.coeFn_nonneg]
    change ∀ᵐ i ∂Measure.count, (0 : ℝ) ≤ muLow i
    rw [Measure.ae_count_iff]; intro i; simp only [muLow, fin3CountLp_coeFn]
    fin_cases i <;> norm_num
  · rw [← Lp.coeFn_nonneg]
    change ∀ᵐ i ∂Measure.count, (0 : ℝ) ≤ muUpp i
    rw [Measure.ae_count_iff]; intro i; simp only [muUpp, fin3CountLp_coeFn]
    fin_cases i <;> norm_num
  · intro hkkt
    have hstat := hkkt.2.1
    let res : Lp ℝ 2 (Measure.count : Measure (Fin 3)) :=
      z - h + Lp.const 2 Measure.count (1 : ℝ) - muLow + muUpp
    have hae : ∀ᵐ i ∂(Measure.count : Measure (Fin 3)),
        res i = (0 : Lp ℝ 2 Measure.count) i :=
      Eventually.of_forall fun i ↦
        congrFun (congrArg (fun f : Lp ℝ 2 Measure.count ↦ ⇑f) hstat) i
    have hzero : ∀ᵐ i ∂(Measure.count : Measure (Fin 3)),
        z i - h i + 1 - muLow i + muUpp i = 0 := by
      filter_upwards [hae, Lp.coeFn_zero ℝ 2 Measure.count,
        Lp.coeFn_add (z - h + Lp.const 2 Measure.count (1 : ℝ) - muLow) muUpp,
        Lp.coeFn_sub (z - h + Lp.const 2 Measure.count (1 : ℝ)) muLow,
        Lp.coeFn_add (z - h) (Lp.const 2 Measure.count (1 : ℝ)),
        Lp.coeFn_sub z h, Lp.coeFn_const 2 Measure.count (1 : ℝ)]
        with i heq h0 h1 h2 h3 h4 hc
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Function.const_apply]
        at h0 h1 h2 h3 h4 hc
      dsimp only [res] at heq
      rw [h1, h2, h3, h4, hc, h0] at heq; exact heq
    have hAt0 := (Measure.ae_count_iff.mp hzero) (0 : Fin 3)
    simp only [z, h, muLow, muUpp, fin3CountLp_coeFn, Matrix.cons_val_zero] at hAt0
    norm_num at hAt0

/-- Infinite-dimensional sharpness witness on `L²((0, 1))` with restricted Lebesgue measure:
for `l = 0`, `u = 1`, `h(x) = x ^ (-1 / 4) ∈ L²((0, 1))`, and boundary budget `B = ∫ l = 0`, the
feasible set is nonempty and `lpBoxSimplexProj l u 0 h = l`, yet `waterFillIntegral l u h lam > 0`
for every finite `lam : ℝ`. Thus the strict interiority hypothesis `∫ l < B < ∫ u` in
`exists_waterFillIntegral_eq` is sharp in infinite-dimensional `Lp ℝ 2 μ`. -/
theorem exists_boundary_no_finite_waterFillDualRoot_Ioo :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
    ∃ (l u h : Lp ℝ 2 μ),
      l ≤ᵐ[μ] u ∧
      IsLpBoxSimplexFeasible l u (∫ x, l x ∂μ) l ∧
      lpBoxSimplexProj l u (∫ x, l x ∂μ) h = l ∧
      ∀ lam : ℝ, waterFillIntegral l u h lam ≠ ∫ x, l x ∂μ := by
  intro μ hfin
  let l : Lp ℝ 2 μ := 0
  let u : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) μ :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have hint_sq : Integrable (fun x : ℝ ↦ (x ^ (-(1 / 4 : ℝ))) ^ 2) μ := by
    have hbase : Integrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) μ :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    refine hbase.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
  have hmem : MemLp (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) 2 μ :=
    (memLp_two_iff_integrable_sq hmeas).mpr hint_sq
  let h : Lp ℝ 2 μ := hmem.toLp (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ)))
  have hlu : l ≤ᵐ[μ] u := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_const 2 μ (1 : ℝ)] with x h0 h1
    simp only [Pi.zero_apply, Function.const_apply] at h0 h1
    dsimp only [l, u]; rw [h0, h1]; exact zero_le_one
  have hint_l : ∫ x, l x ∂μ = 0 := by rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 μ)]; simp
  refine ⟨l, u, h, hlu, ⟨hlu.mono fun _ hx ↦ ⟨le_rfl, hx⟩, rfl⟩,
    lpBoxSimplexProj_eq_lower hlu rfl h, fun lam hEq ↦ ?_⟩
  rw [hint_l] at hEq
  let c : ℝ := max lam 0 + 1
  have hc_ge : 1 ≤ c := by linarith [le_max_right lam 0]
  have hc1_pos : 0 < c + 1 := by linarith
  let δ : ℝ := (c + 1)⁻¹ ^ 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)
  have hwf_ae : waterFillLp l u h lam =ᵐ[μ] fun x ↦ max 0 (min 1 (x ^ (-(1 / 4 : ℝ)) - lam)) := by
    filter_upwards [waterFillLp_ae_eq l u h lam, Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_const 2 μ (1 : ℝ),
      hmem.coeFn_toLp] with x hwf h0 h1 hh
    simp only [Pi.zero_apply, Function.const_apply] at h0 h1
    rw [hwf, waterFillFun_apply]; dsimp only [l, u, h]; rw [h0, h1, hh]
  have hint_wf : Integrable (fun x ↦ max 0 (min 1 (x ^ (-(1 / 4 : ℝ)) - lam))) μ :=
    (integrable_of_lp (waterFillLp l u h lam)).congr hwf_ae
  have hset_sub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hδ_lt.le
  have hge_ind : Set.indicator (Set.Ioo (0 : ℝ) δ) (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
      fun x ↦ max 0 (min 1 (x ^ (-(1 / 4 : ℝ)) - lam)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    by_cases hxδ : x ∈ Set.Ioo (0 : ℝ) δ
    · rw [Set.indicator_of_mem hxδ]
      have hxpow : x ^ (1 / 4 : ℝ) < (c + 1)⁻¹ := by
        have hlt : x ^ (1 / 4 : ℝ) < δ ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow hxδ.1.le hxδ.2 (by norm_num)
        have hδpow : δ ^ (1 / 4 : ℝ) = (c + 1)⁻¹ := by
          dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        exact hδpow ▸ hlt
      have hrec : c + 1 < x ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hxδ.1.le]
        exact (lt_inv_comm₀ hc1_pos (Real.rpow_pos_of_pos hxδ.1 _)).mpr hxpow
      have hge1 : 1 ≤ x ^ (-(1 / 4 : ℝ)) - lam := by
        have hclam : lam ≤ c := by linarith [le_max_left lam 0]
        linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem hxδ]; exact le_max_left _ _
  have hint_ind : Integrable (Set.indicator (Set.Ioo (0 : ℝ) δ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
  have hpos : 0 < waterFillIntegral l u h lam := by
    rw [waterFillIntegral_def, integral_congr_ae hwf_ae]
    have hle := integral_mono_ae hint_ind hint_wf hge_ind
    have hind_val : ∫ x, Set.indicator (Set.Ioo (0 : ℝ) δ) (fun _ ↦ (1 : ℝ)) x ∂μ = δ := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hset_sub,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hδ_pos.le]
    linarith
  linarith

end Witnesses

end BoxProjection
