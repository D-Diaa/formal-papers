module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Hardy–Sobolev Weights, $b$-Line Weighted $L^2$ Spaces, and Support Splittings

This module lays the measure-theoretic and Hilbert-space foundation for Hardy–Sobolev spaces on
$\mathbb{R}_{>0}$ and modulated locally compact abelian groups:

1. **Orthogonal indicator projections and support subspaces on `Lp ℂ 2 μ`**:
   For an arbitrary measure space `(α, μ)` and measurable set `E`, `indicatorCLM μ hE` is the
   self-adjoint orthogonal projection onto the closed subspace `supportSubmodule μ E` of classes
   vanishing `μ`-a.e. outside `E`. Any `μ`-a.e. disjoint measurable partition `E = A ∪ B` yields
   an orthogonally split short exact sequence of Hilbert spaces with closed-range isometric
   inclusion on the left and a continuous, surjective, open projection on the right.
2. **Canonical Hardy–Sobolev weights and $b$-line measures**:
   Defines the symmetric interval weight `intervalWeight α s t = max (t ^ (-2α)) (t ^ (2α)) *
   (1 + (log t) ^ 2) ^ (s / 2)`, its smooth equivalent `intervalSmoothWeight`, and the singleton
   $b$-line weight `bLineWeight b s t = t ^ (2b) * (1 + (log t) ^ 2) ^ (s / 2)` together with the
   `SigmaFinite` measure `bLineMeasure b s` and Hilbert space `BLineSpace b s = Lp ℂ 2
   (bLineMeasure b s)` ($W_b^{s,2}(\mathbb{R}_{>0})$).
3. **Binomial decomposition at even integer order $s = 2N$ and $\mathbb{R}_{>0}$ support exact
   sequence**:
   Proves that $u \in W_b^{2N,2}(\mathbb{R}_{>0})$ if and only if $(\log t)^k u \in
   L^2(\mathrm{mellinMeasure}\,b)$ for all $0 \le k \le N$, with exact binomial norm identity
   $\|u\|_{W_b^{2N,2}}^2 = \sum_{k=0}^N \binom{N}{k} \|(\log t)^k u\|_{L^2_b}^2$, and
   instantiates the short exact sequence
   $0 \to M_{[1/a,1]} W_b^{s,2}(\mathbb{R}_{>0}) \to M_{[1/a,\infty)} W_b^{s,2}(\mathbb{R}_{>0})
   \to M_{[1,\infty)} W_b^{s,2}(\mathbb{R}_{>0}) \to 0$ for $a > 1$.

## Main declarations

* `MeasureTheory.HardySobolev.indicatorCLM`, `MeasureTheory.HardySobolev.supportSubmodule`,
  `MeasureTheory.HardySobolev.supportInclₗᵢ`, `MeasureTheory.HardySobolev.supportProjCLM`,
  `MeasureTheory.HardySobolev.supportSplit_exact`,
  `MeasureTheory.HardySobolev.isOpenMap_supportProjCLM`.
* `MeasureTheory.HardySobolev.intervalWeight`, `MeasureTheory.HardySobolev.intervalSmoothWeight`,
  `MeasureTheory.HardySobolev.bLineWeight`, `MeasureTheory.HardySobolev.bLineMeasure`,
  `MeasureTheory.HardySobolev.BLineSpace`.
* `MeasureTheory.HardySobolev.memLp_bLineMeasure_two_mul_nat_iff`,
  `MeasureTheory.HardySobolev.norm_sq_bLineSpace_eq_sum`.
* `MeasureTheory.HardySobolev.compactSupportSubspace`,
  `MeasureTheory.HardySobolev.lowerBoundedSubspace`,
  `MeasureTheory.HardySobolev.geOneSubspace`, `MeasureTheory.HardySobolev.leOneSubspace`,
  `MeasureTheory.HardySobolev.compactToLowerBoundedₗᵢ`,
  `MeasureTheory.HardySobolev.lowerBoundedToGeOneL`.

## Source correspondence

Foundational weights, measures, and support-splitting operators for the $b$-line Hardy–Sobolev
spaces $W_b^{2N,2}(\mathbb{R}_{>0})$ and the top row of the Paley–Wiener short exact diagrams.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace BigOperators

namespace MeasureTheory.HardySobolev

/-! ### 1. Orthogonal indicator projections and support subspaces on `Lp ℂ 2 μ` -/

section IndicatorProjection

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Multiplication by the indicator function of a measurable set `E` as a bounded linear operator
on `Lp ℂ 2 μ`. -/
noncomputable def indicatorCLM {E : Set α} (hE : MeasurableSet E) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with x hx
        change E.indicator (f + g : Lp ℂ 2 μ) x = E.indicator f x + E.indicator g x
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, hx,
            Pi.add_apply]
        · simp [Set.indicator_of_notMem hxE]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with x hx
        change E.indicator (c • f : Lp ℂ 2 μ) x = c • E.indicator f x
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, hx, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hxE] }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (f : α → ℂ) hE.nullMeasurableSet))

/-- Definitional evaluation of `indicatorCLM` on an `Lp` element. -/
theorem indicatorCLM_apply {E : Set α} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    indicatorCLM μ hE f =
      ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f) := by rfl

/-- Almost-everywhere representative of `indicatorCLM μ hE f`. -/
theorem coeFn_indicatorCLM {E : Set α} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    (indicatorCLM μ hE f : α → ℂ) =ᵐ[μ] E.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hE.nullMeasurableSet)

/-- Action of `indicatorCLM μ hE` on `hf.toLp f`. -/
theorem indicatorCLM_toLp {E : Set α} (hE : MeasurableSet E) {f : α → ℂ} (hf : MemLp f 2 μ) :
    indicatorCLM μ hE (hf.toLp f) =
      (hf.indicator hE.nullMeasurableSet).toLp (E.indicator f) := by
  refine Lp.ext ((coeFn_indicatorCLM μ hE (hf.toLp f)).trans ?_)
  refine EventuallyEq.trans ?_ (MemLp.coeFn_toLp (hf.indicator hE.nullMeasurableSet)).symm
  filter_upwards [hf.coeFn_toLp] with x hx
  by_cases hxE : x ∈ E <;> simp [hxE, hx]

/-- `indicatorCLM μ hE` is a contraction. -/
theorem norm_indicatorCLM_le {E : Set α} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    ‖indicatorCLM μ hE f‖ ≤ ‖f‖ := by
  have hop : ‖indicatorCLM μ hE‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖indicatorCLM μ hE f‖
      ≤ ‖indicatorCLM μ hE‖ * ‖f‖ := (indicatorCLM μ hE).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Composition of two indicator projections is the indicator projection of the intersection. -/
@[simp]
theorem indicatorCLM_comp_indicatorCLM {E₁ E₂ : Set α}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
    indicatorCLM μ hE₁ ∘L indicatorCLM μ hE₂ = indicatorCLM μ (hE₁.inter hE₂) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorCLM μ hE₁ (indicatorCLM μ hE₂ f),
    coeFn_indicatorCLM μ hE₂ f, coeFn_indicatorCLM μ (hE₁.inter hE₂) f] with x h1 h2 h12
  change (indicatorCLM μ hE₁ (indicatorCLM μ hE₂ f) : α → ℂ) x =
    (indicatorCLM μ (hE₁.inter hE₂) f : α → ℂ) x
  rw [h1, h12]
  by_cases hx1 : x ∈ E₁ <;> by_cases hx2 : x ∈ E₂ <;> simp [hx1, hx2, h2]

/-- `indicatorCLM μ hE` is idempotent. -/
@[simp]
theorem indicatorCLM_indicatorCLM {E : Set α} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    indicatorCLM μ hE (indicatorCLM μ hE f) = indicatorCLM μ hE f := by
  have h := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T f)
    (indicatorCLM_comp_indicatorCLM μ hE hE)
  simpa only [ContinuousLinearMap.comp_apply, Set.inter_self] using h

/-- `indicatorCLM μ hE` is symmetric with respect to the `L²` inner product. -/
theorem inner_indicatorCLM_left {E : Set α} (hE : MeasurableSet E) (f g : Lp ℂ 2 μ) :
    ⟪indicatorCLM μ hE f, g⟫_ℂ = ⟪f, indicatorCLM μ hE g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorCLM μ hE f, coeFn_indicatorCLM μ hE g] with x hf hg
  rw [hf, hg]
  by_cases hxE : x ∈ E <;> simp [hxE]

/-- `indicatorCLM μ hE` is self-adjoint. -/
@[simp]
theorem adjoint_indicatorCLM {E : Set α} (hE : MeasurableSet E) :
    (indicatorCLM μ hE).adjoint = indicatorCLM μ hE := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_indicatorCLM_left]

/-- Congruence of `indicatorCLM` under `μ`-a.e. equality of measurable sets. -/
theorem indicatorCLM_congr_ae {E₁ E₂ : Set α}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (h : E₁ =ᵐ[μ] E₂) :
    indicatorCLM μ hE₁ = indicatorCLM μ hE₂ := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorCLM μ hE₁ f, coeFn_indicatorCLM μ hE₂ f, h] with x h1 h2 hx
  rw [h1, h2]
  have hiff : x ∈ E₁ ↔ x ∈ E₂ := by simpa using hx
  by_cases hx1 : x ∈ E₁
  · simp [hx1, hiff.mp hx1]
  · simp [hx1, mt hiff.mpr hx1]

/-- Indicator projection of a `μ`-null set vanishes. -/
theorem indicatorCLM_eq_zero_of_measure_zero {E : Set α} (hE : MeasurableSet E) (hμ : μ E = 0) :
    indicatorCLM μ hE = 0 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorCLM μ hE f, Lp.coeFn_zero ℂ 2 μ,
    ae_iff.mpr (by simpa using hμ : μ {x | ¬x ∉ E} = 0)] with x hf hz hx
  change (indicatorCLM μ hE f : α → ℂ) x = (0 : Lp ℂ 2 μ) x
  rw [hf, hz, Pi.zero_apply, Set.indicator_of_notMem hx]

/-- Additivity of `indicatorCLM` on `μ`-a.e. disjoint measurable sets. -/
theorem indicatorCLM_union_of_ae_disjoint {E₁ E₂ : Set α}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : μ (E₁ ∩ E₂) = 0) :
    indicatorCLM μ (hE₁.union hE₂) = indicatorCLM μ hE₁ + indicatorCLM μ hE₂ := by
  ext1 f
  refine Lp.ext ?_
  have hnot_inter : ∀ᵐ x ∂μ, x ∉ E₁ ∩ E₂ := by
    rw [ae_iff]; simpa using hdisj
  filter_upwards [coeFn_indicatorCLM μ (hE₁.union hE₂) f,
    Lp.coeFn_add (indicatorCLM μ hE₁ f) (indicatorCLM μ hE₂ f),
    coeFn_indicatorCLM μ hE₁ f, coeFn_indicatorCLM μ hE₂ f, hnot_inter]
    with x hu hadd h1 h2 hni
  change (indicatorCLM μ (hE₁.union hE₂) f : α → ℂ) x =
    (indicatorCLM μ hE₁ f + indicatorCLM μ hE₂ f : Lp ℂ 2 μ) x
  rw [hu, hadd, Pi.add_apply, h1, h2]
  by_cases hx1 : x ∈ E₁
  · have hx2 : x ∉ E₂ := fun hx2 ↦ hni ⟨hx1, hx2⟩
    simp [hx1, hx2]
  · by_cases hx2 : x ∈ E₂ <;> simp [hx1, hx2]

/-- Orthogonality of indicator projections onto `μ`-a.e. disjoint measurable sets. -/
theorem inner_indicatorCLM_eq_zero_of_ae_disjoint {E₁ E₂ : Set α}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : μ (E₁ ∩ E₂) = 0)
    (f g : Lp ℂ 2 μ) :
    ⟪indicatorCLM μ hE₁ f, indicatorCLM μ hE₂ g⟫_ℂ = 0 := by
  rw [inner_indicatorCLM_left]
  change ⟪f, (indicatorCLM μ hE₁ ∘L indicatorCLM μ hE₂) g⟫_ℂ = 0
  rw [indicatorCLM_comp_indicatorCLM,
    indicatorCLM_eq_zero_of_measure_zero μ (hE₁.inter hE₂) hdisj,
    zero_apply, inner_zero_right]

/-- The closed `ℂ`-subspace of `Lp ℂ 2 μ` consisting of classes vanishing `μ`-a.e. outside `E`. -/
def supportSubmodule (E : Set α) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := { f : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∉ E → f x = 0 }
  add_mem' := fun {f g} hf hg ↦ by
    change ∀ᵐ x ∂μ, x ∉ E → (f + g : Lp ℂ 2 μ) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx hx
    rw [hadd, Pi.add_apply, hfx hx, hgx hx, add_zero]
  zero_mem' := by
    change ∀ᵐ x ∂μ, x ∉ E → (0 : Lp ℂ 2 μ) x = 0
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx _
    exact hx
  smul_mem' := fun c {f} hf ↦ by
    change ∀ᵐ x ∂μ, x ∉ E → (c • f : Lp ℂ 2 μ) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hfx hx
    rw [hsmul, Pi.smul_apply, hfx hx, smul_zero]

/-- Membership characterization of `supportSubmodule`. -/
@[simp, grind =]
theorem mem_supportSubmodule_iff {E : Set α} {f : Lp ℂ 2 μ} :
    f ∈ supportSubmodule μ E ↔ ∀ᵐ x ∂μ, x ∉ E → f x = 0 := by rfl

/-- An `Lp` class lies in `supportSubmodule μ E` iff it is fixed by `indicatorCLM μ hE`. -/
theorem mem_supportSubmodule_iff_indicatorCLM_eq {E : Set α} (hE : MeasurableSet E)
    {f : Lp ℂ 2 μ} :
    f ∈ supportSubmodule μ E ↔ indicatorCLM μ hE f = f := by
  constructor
  · intro hf
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorCLM μ hE f, hf] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx, h2 hx]
  · intro hf
    rw [mem_supportSubmodule_iff]
    have hae : (indicatorCLM μ hE f : α → ℂ) =ᵐ[μ] f := by rw [hf]
    filter_upwards [coeFn_indicatorCLM μ hE f, hae] with x h1 h2 hx
    rw [← h2, h1, Set.indicator_of_notMem hx]

/-- Every `indicatorCLM μ hE f` lies in `supportSubmodule μ E`. -/
theorem indicatorCLM_mem_supportSubmodule {E : Set α} (hE : MeasurableSet E) (f : Lp ℂ 2 μ) :
    indicatorCLM μ hE f ∈ supportSubmodule μ E :=
  (mem_supportSubmodule_iff_indicatorCLM_eq μ hE).mpr (indicatorCLM_indicatorCLM μ hE f)

/-- The range of `indicatorCLM μ hE` equals `supportSubmodule μ E`. -/
theorem range_indicatorCLM {E : Set α} (hE : MeasurableSet E) :
    LinearMap.range (indicatorCLM μ hE).toLinearMap = supportSubmodule μ E := by
  ext f
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    mem_supportSubmodule_iff_indicatorCLM_eq μ hE]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ indicatorCLM_indicatorCLM μ hE g, fun hf ↦ ⟨f, hf⟩⟩

/-- `supportSubmodule μ E` is closed in `Lp ℂ 2 μ` for measurable `E`. -/
theorem isClosed_supportSubmodule {E : Set α} (hE : MeasurableSet E) :
    IsClosed (supportSubmodule μ E : Set (Lp ℂ 2 μ)) := by
  have heq : (supportSubmodule μ E : Set (Lp ℂ 2 μ)) =
      { f : Lp ℂ 2 μ | indicatorCLM μ hE f = f } := by
    ext f; exact mem_supportSubmodule_iff_indicatorCLM_eq μ hE
  rw [heq]
  exact isClosed_eq (indicatorCLM μ hE).continuous continuous_id

/-- `supportSubmodule μ E` is a complete Hilbert space for measurable `E`. -/
theorem completeSpace_supportSubmodule {E : Set α} (hE : MeasurableSet E) :
    CompleteSpace (supportSubmodule μ E) :=
  (isClosed_supportSubmodule μ hE).completeSpace_coe

/-- Congruence of `supportSubmodule` under `μ`-a.e. equality of sets. -/
theorem supportSubmodule_congr_ae {E₁ E₂ : Set α} (h : E₁ =ᵐ[μ] E₂) :
    supportSubmodule μ E₁ = supportSubmodule μ E₂ := by
  ext f
  simp only [mem_supportSubmodule_iff]
  constructor
  · intro hf
    filter_upwards [hf, h] with x hfx hx hnot2
    have hiff : x ∈ E₁ ↔ x ∈ E₂ := by simpa using hx
    exact hfx (mt hiff.mp hnot2)
  · intro hf
    filter_upwards [hf, h] with x hfx hx hnot1
    have hiff : x ∈ E₁ ↔ x ∈ E₂ := by simpa using hx
    exact hfx (mt hiff.mpr hnot1)

/-- Monotonicity of `supportSubmodule` with respect to set inclusion. -/
theorem supportSubmodule_mono {E₁ E₂ : Set α} (h : E₁ ⊆ E₂) :
    supportSubmodule μ E₁ ≤ supportSubmodule μ E₂ := by
  intro f hf
  rw [mem_supportSubmodule_iff] at hf ⊢
  exact hf.mono fun _ hfx hx ↦ hfx (fun hx1 ↦ hx (h hx1))

/-- Canonical isometric inclusion `supportSubmodule μ A →ₗᵢ[ℂ] supportSubmodule μ E` for `A ⊆ E`. -/
noncomputable def supportInclₗᵢ {A E : Set α} (hAE : A ⊆ E) :
    supportSubmodule μ A →ₗᵢ[ℂ] supportSubmodule μ E where
  toFun f := ⟨f.1, supportSubmodule_mono μ hAE f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem coe_supportInclₗᵢ {A E : Set α} (hAE : A ⊆ E) (f : supportSubmodule μ A) :
    ((supportInclₗᵢ μ hAE f : supportSubmodule μ E) : Lp ℂ 2 μ) = f.1 := by rfl

/-- Orthogonal projection `supportSubmodule μ E →L[ℂ] supportSubmodule μ B` induced by
`indicatorCLM μ hB`. -/
noncomputable def supportProjCLM {E B : Set α} (hB : MeasurableSet B) :
    supportSubmodule μ E →L[ℂ] supportSubmodule μ B :=
  ContinuousLinearMap.codRestrict
    ((indicatorCLM μ hB).comp (supportSubmodule μ E).subtypeL)
    (supportSubmodule μ B)
    (fun f ↦ indicatorCLM_mem_supportSubmodule μ hB f.1)

@[simp]
theorem coe_supportProjCLM {E B : Set α} (hB : MeasurableSet B) (f : supportSubmodule μ E) :
    ((supportProjCLM μ hB f : supportSubmodule μ B) : Lp ℂ 2 μ) = indicatorCLM μ hB f.1 := by rfl

/-- Orthogonal decomposition of `supportSubmodule μ E` for a `μ`-a.e. disjoint measurable
partition `E =ᵐ A ∪ B`. -/
theorem supportSplit_decomp {A B E : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAE : A ⊆ E) (hBE : B ⊆ E) (hdisj : μ (A ∩ B) = 0) (hunion : E =ᵐ[μ] A ∪ B)
    (f : supportSubmodule μ E) :
    f = supportInclₗᵢ μ hAE (supportProjCLM μ hA f) +
        supportInclₗᵢ μ hBE (supportProjCLM μ hB f) := by
  ext1
  change f.1 = indicatorCLM μ hA f.1 + indicatorCLM μ hB f.1
  have hsum : indicatorCLM μ (hA.union hB) f.1 =
      indicatorCLM μ hA f.1 + indicatorCLM μ hB f.1 := by
    rw [indicatorCLM_union_of_ae_disjoint μ hA hB hdisj, add_apply]
  rw [← hsum]
  have hfAB : f.1 ∈ supportSubmodule μ (A ∪ B) := by
    rw [← supportSubmodule_congr_ae μ hunion]; exact f.2
  exact ((mem_supportSubmodule_iff_indicatorCLM_eq μ (hA.union hB)).mp hfAB).symm

/-- Orthogonality of the two summands in a `μ`-a.e. disjoint measurable partition. -/
theorem supportSplit_inner_eq_zero {A B E : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAE : A ⊆ E) (hBE : B ⊆ E) (hdisj : μ (A ∩ B) = 0)
    (u : supportSubmodule μ A) (v : supportSubmodule μ B) :
    ⟪supportInclₗᵢ μ hAE u, supportInclₗᵢ μ hBE v⟫_ℂ = 0 := by
  change ⟪u.1, v.1⟫_ℂ = 0
  rw [← (mem_supportSubmodule_iff_indicatorCLM_eq μ hA).mp u.2,
    ← (mem_supportSubmodule_iff_indicatorCLM_eq μ hB).mp v.2]
  exact inner_indicatorCLM_eq_zero_of_ae_disjoint μ hA hB hdisj u.1 v.1

/-- `supportProjCLM μ hB` has `supportInclₗᵢ μ hBE` as a continuous right inverse when `B ⊆ E`. -/
theorem supportProjCLM_comp_supportInclₗᵢ_right {B E : Set α}
    (hB : MeasurableSet B) (hBE : B ⊆ E) :
    (supportProjCLM μ hB).comp (supportInclₗᵢ μ hBE).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (supportSubmodule μ B) := by
  ext1 v
  ext1
  change indicatorCLM μ hB v.1 = v.1
  exact (mem_supportSubmodule_iff_indicatorCLM_eq μ hB).mp v.2

/-- `supportProjCLM μ hB` annihilates `supportInclₗᵢ μ hAE` when `μ (A ∩ B) = 0`. -/
theorem supportProjCLM_comp_supportInclₗᵢ_left {A B E : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAE : A ⊆ E) (hdisj : μ (A ∩ B) = 0) :
    (supportProjCLM μ hB).comp (supportInclₗᵢ μ hAE).toContinuousLinearMap = 0 := by
  ext1 u
  ext1
  change indicatorCLM μ hB u.1 = 0
  rw [← (mem_supportSubmodule_iff_indicatorCLM_eq μ hA).mp u.2]
  change (indicatorCLM μ hB ∘L indicatorCLM μ hA) u.1 = 0
  rw [indicatorCLM_comp_indicatorCLM,
    indicatorCLM_eq_zero_of_measure_zero μ (hB.inter hA) (by rwa [Set.inter_comm]),
    zero_apply]

/-- Exactness of the support-splitting short exact sequence
`0 → supportSubmodule μ A → supportSubmodule μ E → supportSubmodule μ B → 0`. -/
theorem supportSplit_exact {A B E : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAE : A ⊆ E) (hBE : B ⊆ E) (hdisj : μ (A ∩ B) = 0) (hunion : E =ᵐ[μ] A ∪ B) :
    LinearMap.ker (supportProjCLM μ hB).toLinearMap =
      LinearMap.range (supportInclₗᵢ μ hAE).toLinearMap := by
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range,
    LinearIsometry.coe_toLinearMap]
  constructor
  · intro hf
    refine ⟨supportProjCLM μ hA f, ?_⟩
    have hd := supportSplit_decomp μ hA hB hAE hBE hdisj hunion f
    rw [hf, map_zero, add_zero] at hd
    exact hd.symm
  · rintro ⟨u, rfl⟩
    exact congrArg (fun T : supportSubmodule μ A →L[ℂ] supportSubmodule μ B ↦ T u)
      (supportProjCLM_comp_supportInclₗᵢ_left μ hA hB hAE hdisj)

/-- `supportProjCLM μ hB` is surjective whenever `B ⊆ E`. -/
theorem surjective_supportProjCLM {B E : Set α} (hB : MeasurableSet B) (hBE : B ⊆ E) :
    Function.Surjective (supportProjCLM μ hB (E := E)) := fun v ↦
  ⟨supportInclₗᵢ μ hBE v, congrArg (fun T : supportSubmodule μ B →L[ℂ] supportSubmodule μ B ↦ T v)
    (supportProjCLM_comp_supportInclₗᵢ_right μ hB hBE)⟩

/-- `supportProjCLM μ hB` is an open map for a `μ`-a.e. disjoint measurable partition
`E =ᵐ A ∪ B`. -/
theorem isOpenMap_supportProjCLM {A B E : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAE : A ⊆ E) (hBE : B ⊆ E) (hdisj : μ (A ∩ B) = 0) (hunion : E =ᵐ[μ] A ∪ B) :
    IsOpenMap (supportProjCLM μ hB (E := E)) := by
  intro U hU
  have heq : (supportProjCLM μ hB (E := E)) '' U =
      ⋃ u : supportSubmodule μ A,
        (fun v : supportSubmodule μ B ↦
          supportInclₗᵢ μ hAE u + supportInclₗᵢ μ hBE v) ⁻¹' U := by
    ext v
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨f, hfU, rfl⟩
      exact ⟨supportProjCLM μ hA f, by
        rwa [← supportSplit_decomp μ hA hB hAE hBE hdisj hunion f]⟩
    · rintro ⟨u, huU⟩
      refine ⟨supportInclₗᵢ μ hAE u + supportInclₗᵢ μ hBE v, huU, ?_⟩
      rw [map_add]
      have h1 := congrArg (fun T : supportSubmodule μ A →L[ℂ] supportSubmodule μ B ↦ T u)
        (supportProjCLM_comp_supportInclₗᵢ_left μ hA hB hAE hdisj)
      have h2 := congrArg (fun T : supportSubmodule μ B →L[ℂ] supportSubmodule μ B ↦ T v)
        (supportProjCLM_comp_supportInclₗᵢ_right μ hB hBE)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        zero_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, zero_add]
  rw [heq]
  exact isOpen_iUnion fun u ↦
    hU.preimage (continuous_const.add (supportInclₗᵢ μ hBE).continuous)

/-- The isometric inclusion `supportInclₗᵢ μ hAE` has closed range when `A` is measurable. -/
theorem isClosed_range_supportInclₗᵢ {A E : Set α} (hA : MeasurableSet A) (hAE : A ⊆ E) :
    IsClosed (Set.range (supportInclₗᵢ μ hAE)) := by
  have : CompleteSpace (supportSubmodule μ A) := completeSpace_supportSubmodule μ hA
  exact (supportInclₗᵢ μ hAE).isometry.isUniformInducing.isComplete_range.isClosed

end IndicatorProjection

/-! ### 2. Canonical Hardy–Sobolev weights and $b$-line measures on $\mathbb{R}_{>0}$ -/

section Weights

/-- Symmetric interval Hardy–Sobolev weight for $I = [-\alpha, \alpha]$ and Sobolev index $s$:
$w_{I,s}(t) = \max(t^{-2\alpha}, t^{2\alpha}) (1 + (\log t)^2)^{s/2}$. -/
noncomputable def intervalWeight (α s t : ℝ) : ℝ :=
  max (t ^ (-2 * α)) (t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- Equivalent smooth symmetric interval Hardy–Sobolev weight for $I = [-\alpha, \alpha]$ and
Sobolev index $s$: $(t^{-2\alpha} + t^{2\alpha})(1 + (\log t)^2)^{s/2}$. -/
noncomputable def intervalSmoothWeight (α s t : ℝ) : ℝ :=
  (t ^ (-2 * α) + t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `intervalWeight`. -/
theorem intervalWeight_def (α s t : ℝ) :
    intervalWeight α s t = max (t ^ (-2 * α)) (t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2) := by
  rfl

/-- Definitional unfolding of `intervalSmoothWeight`. -/
theorem intervalSmoothWeight_def (α s t : ℝ) :
    intervalSmoothWeight α s t = (t ^ (-2 * α) + t ^ (2 * α)) * (1 + (Real.log t) ^ 2) ^ (s / 2) :=
  by rfl

/-- Positivity of `intervalWeight` on `(0, ∞)`. -/
theorem intervalWeight_pos (α s : ℝ) {t : ℝ} (ht : 0 < t) : 0 < intervalWeight α s t :=
  mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) (le_max_left _ _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Positivity of `intervalSmoothWeight` on `(0, ∞)`. -/
theorem intervalSmoothWeight_pos (α s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < intervalSmoothWeight α s t :=
  mul_pos (add_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Lower equivalence bound: `intervalWeight ≤ intervalSmoothWeight` on `(0, ∞)`. -/
theorem intervalWeight_le_intervalSmoothWeight (α s : ℝ) {t : ℝ} (ht : 0 < t) :
    intervalWeight α s t ≤ intervalSmoothWeight α s t := by
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
    (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))

/-- Upper equivalence bound: `intervalSmoothWeight ≤ 2 * intervalWeight`. -/
theorem intervalSmoothWeight_le_two_mul_intervalWeight (α s t : ℝ) :
    intervalSmoothWeight α s t ≤ 2 * intervalWeight α s t := by
  rw [intervalSmoothWeight_def, intervalWeight_def, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  linarith [le_max_left (t ^ (-2 * α)) (t ^ (2 * α)), le_max_right (t ^ (-2 * α)) (t ^ (2 * α))]

/-- Singleton $b$-line Hardy–Sobolev weight $w_{b,s}(t) = t^{2b} (1 + (\log t)^2)^{s/2}$. -/
noncomputable def bLineWeight (b s t : ℝ) : ℝ :=
  t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- Definitional unfolding of `bLineWeight`. -/
theorem bLineWeight_def (b s t : ℝ) :
    bLineWeight b s t = t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ (s / 2) := by rfl

/-- Positivity of `bLineWeight` on `(0, ∞)`. -/
theorem bLineWeight_pos (b s : ℝ) {t : ℝ} (ht : 0 < t) : 0 < bLineWeight b s t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos (by positivity) _)

/-- At $s = 0$, `bLineWeight b 0 t` reduces to $t^{2b}$. -/
@[simp]
theorem bLineWeight_zero (b t : ℝ) : bLineWeight b 0 t = t ^ (2 * b) := by
  simp [bLineWeight_def]

/-- At $s = 2N$ ($N \in \mathbb{N}$), `bLineWeight b (2 * N) t` equals
`t ^ (2 * b) * (1 + (log t) ^ 2) ^ N`. -/
theorem bLineWeight_two_mul_nat (b : ℝ) (N : ℕ) (t : ℝ) :
    bLineWeight b (2 * (N : ℝ)) t = t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ N := by
  rw [bLineWeight_def, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]

/-- Binomial expansion of `bLineWeight b (2 * N) t`. -/
theorem bLineWeight_two_mul_nat_eq_sum (b : ℝ) (N : ℕ) (t : ℝ) :
    bLineWeight b (2 * (N : ℝ)) t =
      ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) * (t ^ (2 * b) * (Real.log t) ^ (2 * (k : ℕ))) := by
  rw [bLineWeight_two_mul_nat, add_comm, add_pow, Finset.mul_sum]
  symm
  rw [Fin.sum_univ_eq_sum_range
    (f := fun k : ℕ ↦ (Nat.choose N k : ℝ) * (t ^ (2 * b) * (Real.log t) ^ (2 * k)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm 2 k]
  ring

/-- Measurability of `bLineWeight b s`. -/
theorem measurable_bLineWeight (b s : ℝ) : Measurable (bLineWeight b s) :=
  (measurable_id.pow_const (2 * b)).mul
    ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const (s / 2))

/-- The $b$-line Hardy–Sobolev measure on `ℝ` supported on `(0, ∞)` with density
$t^{2b - 1} (1 + (\log t)^2)^{s/2}\,dt$. -/
noncomputable def bLineMeasure (b s : ℝ) : Measure ℝ :=
  (mellinMeasure 0).withDensity (fun t : ℝ ↦ ENNReal.ofReal (bLineWeight b s t))

/-- Definitional unfolding of `bLineMeasure`. -/
theorem bLineMeasure_def (b s : ℝ) :
    bLineMeasure b s =
      (mellinMeasure 0).withDensity (fun t : ℝ ↦ ENNReal.ofReal (bLineWeight b s t)) := by rfl

/-- `bLineMeasure b s` equals `mellinMeasure b` weighted by `(1 + (log t) ^ 2) ^ (s / 2)`. -/
theorem bLineMeasure_eq_withDensity_mellinMeasure (b s : ℝ) :
    bLineMeasure b s =
      (mellinMeasure b).withDensity
        (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ (s / 2))) := by
  have hm0 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hmb : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * b - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hmw : Measurable (fun t : ℝ ↦ ENNReal.ofReal (bLineWeight b s t)) :=
    (measurable_bLineWeight b s).ennreal_ofReal
  have hml : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ (s / 2))) :=
    ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const (s / 2)).ennreal_ofReal
  rw [bLineMeasure_def, mellinMeasure_def, mellinMeasure_def,
    ← withDensity_mul _ hm0 hmw, ← withDensity_mul _ hmb hml]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simp only [Pi.mul_apply, bLineWeight_def]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← mul_assoc,
    ← Real.rpow_add ht]
  congr 3; ring

/-- At $s = 0$, `bLineMeasure b 0` coincides with `mellinMeasure b`. -/
@[simp]
theorem bLineMeasure_zero (b : ℝ) : bLineMeasure b 0 = mellinMeasure b := by
  rw [bLineMeasure_eq_withDensity_mellinMeasure]
  simp

/-- `bLineMeasure b s` assigns zero measure to `(-∞, 0]`. -/
@[simp]
theorem bLineMeasure_Iic_zero (b s : ℝ) : bLineMeasure b s (Set.Iic 0) = 0 := by
  rw [bLineMeasure_eq_withDensity_mellinMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_eq_zero.mpr (mellinMeasure_Iic_zero b), lintegral_zero_measure]

/-- `bLineMeasure b s` is mutually absolutely continuous with `mellinMeasure b`. -/
theorem ae_bLineMeasure_iff_mellinMeasure (b s : ℝ) {p : ℝ → Prop} :
    (∀ᵐ t ∂bLineMeasure b s, p t) ↔ ∀ᵐ t ∂mellinMeasure b, p t := by
  rw [bLineMeasure_eq_withDensity_mellinMeasure]
  have h1 := (withDensity_absolutelyContinuous (mellinMeasure b)
    (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ (s / 2)))).ae_le
  have h2 := (MeasureTheory.absolutelyContinuous_withDensity_ofReal (μ := mellinMeasure b)
    (w := fun t : ℝ ↦ (1 + (Real.log t) ^ 2) ^ (s / 2))
    (by fun_prop)
    (ae_of_all _ fun t ↦ Real.rpow_pos_of_pos (by positivity) _)).ae_le
  exact ⟨fun hp ↦ h2 hp, fun hp ↦ h1 hp⟩

/-- `bLineMeasure b s`-a.e. properties coincide with `volume.restrict (Ioi 0)`-a.e. properties. -/
theorem ae_bLineMeasure_iff (b s : ℝ) {p : ℝ → Prop} :
    (∀ᵐ t ∂bLineMeasure b s, p t) ↔ ∀ᵐ t ∂volume.restrict (Set.Ioi 0), p t :=
  (ae_bLineMeasure_iff_mellinMeasure b s).trans ae_mellinMeasure_iff

/-- Every singleton has zero `bLineMeasure b s` measure. -/
@[simp]
theorem bLineMeasure_singleton (b s x : ℝ) : bLineMeasure b s {x} = 0 := by
  have h : (∀ᵐ t ∂bLineMeasure b s, t ∉ ({x} : Set ℝ)) := by
    rw [ae_bLineMeasure_iff, ae_iff]
    have hzero : (volume.restrict (Set.Ioi (0 : ℝ))) {x} = 0 :=
      le_antisymm ((Measure.restrict_apply_le (Set.Ioi 0) {x}).trans_eq (measure_singleton x))
        bot_le
    refine measure_mono_null (fun t ht ↦ ?_) hzero
    simpa using ht
  rwa [ae_iff, show {t : ℝ | ¬t ∉ ({x} : Set ℝ)} = {x} by ext; simp] at h

/-- `bLineMeasure b s` is `SigmaFinite`. -/
instance instSigmaFiniteBLineMeasure (b s : ℝ) : SigmaFinite (bLineMeasure b s) := by
  rw [bLineMeasure_eq_withDensity_mellinMeasure]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- The $b$-line Hardy–Sobolev Hilbert space $W_b^{s,2}(\mathbb{R}_{>0})$. -/
abbrev BLineSpace (b s : ℝ) : Type := Lp ℂ 2 (bLineMeasure b s)

end Weights

/-! ### 3. Binomial $L^2$ decomposition for `BLineSpace b (2 * N)` -/

section EvenOrder

private lemma lintegral_enorm_sq_bLineMeasure (b : ℝ) (N : ℕ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (mellinMeasure b)) :
    ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂(bLineMeasure b (2 * (N : ℝ))) =
      ∑ k : Fin (N + 1), ENNReal.ofReal (Nat.choose N k : ℝ) *
        ∫⁻ t, ‖((Real.log t) ^ (k : ℕ) : ℝ) • f t‖ₑ ^ (2 : ℝ) ∂(mellinMeasure b) := by
  have hw : ∀ t : ℝ, ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ ((2 * (N : ℝ)) / 2)) =
      ∑ k : Fin (N + 1), ENNReal.ofReal (Nat.choose N k : ℝ) *
        ENNReal.ofReal ((Real.log t) ^ (2 * (k : ℕ))) := fun t ↦ by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast, add_comm, add_pow,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
    symm
    rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦
      ENNReal.ofReal (Nat.choose N k : ℝ) * ENNReal.ofReal ((Real.log t) ^ (2 * k)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm 2 k, mul_comm ((Real.log t) ^ _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hmw : AEMeasurable
      (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ ((2 * (N : ℝ)) / 2)))
      (mellinMeasure b) := by fun_prop
  rw [bLineMeasure_eq_withDensity_mellinMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hmw (hf.eNorm.pow_const (2 : ℝ))]
  have hfn : (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ ((2 * (N : ℝ)) / 2)) *
        ‖f t‖ₑ ^ (2 : ℝ)) =
      fun t : ℝ ↦ ∑ k : Fin (N + 1), ENNReal.ofReal (Nat.choose N k : ℝ) *
        ‖((Real.log t) ^ (k : ℕ) : ℝ) • f t‖ₑ ^ (2 : ℝ) := by
    ext t
    rw [hw t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, ← pow_mul,
      mul_comm (k : ℕ) 2]
  simp only [Pi.mul_apply]
  rw [hfn, lintegral_finsetSum' _ fun k _ ↦ by
    refine AEMeasurable.const_mul ?_ _
    exact ((Real.measurable_log.pow_const (k : ℕ)).aestronglyMeasurable.smul hf).eNorm.pow_const _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Membership in `MemLp · 2 (bLineMeasure b (2 * N))` is equivalent to membership of all
logarithmic moments `(log t)^k • f t` ($0 \le k \le N$) in `MemLp · 2 (mellinMeasure b)`. -/
theorem memLp_bLineMeasure_two_mul_nat_iff {b : ℝ} {N : ℕ} {f : ℝ → ℂ} :
    MemLp f 2 (bLineMeasure b (2 * (N : ℝ))) ↔
      ∀ k : Fin (N + 1), MemLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t) 2
        (mellinMeasure b) := by
  have hm_iff : AEStronglyMeasurable f (bLineMeasure b (2 * (N : ℝ))) ↔
      AEStronglyMeasurable f (mellinMeasure b) := by
    rw [bLineMeasure_eq_withDensity_mellinMeasure]
    have h1 := withDensity_absolutelyContinuous (mellinMeasure b)
      (fun t : ℝ ↦ ENNReal.ofReal ((1 + (Real.log t) ^ 2) ^ ((2 * (N : ℝ)) / 2)))
    have h2 := MeasureTheory.absolutelyContinuous_withDensity_ofReal (μ := mellinMeasure b)
      (w := fun t : ℝ ↦ (1 + (Real.log t) ^ 2) ^ ((2 * (N : ℝ)) / 2))
      (by fun_prop)
      (ae_of_all _ fun t ↦ Real.rpow_pos_of_pos (by positivity) _)
    exact ⟨fun hf ↦ hf.mono_ac h2, fun hf ↦ hf.mono_ac h1⟩
  have hlt_iff : ∀ {μ : Measure ℝ} {g : ℝ → ℂ}, AEStronglyMeasurable g μ →
      (eLpNorm g 2 μ < ⊤ ↔ ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ < ⊤) := fun {μ g} hg ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ⟨fun h ↦ by
      have h2 := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) h.ne
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at h2,
      fun h ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne⟩
  constructor
  · intro hf k
    have hfm : AEStronglyMeasurable f (mellinMeasure b) := hm_iff.mp hf.aestronglyMeasurable
    have hkm : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • f t)
        (mellinMeasure b) := (Real.measurable_log.pow_const (k : ℕ)).aestronglyMeasurable.smul hfm
    have htot := (hlt_iff hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
    rw [lintegral_enorm_sq_bLineMeasure b N hfm] at htot
    have hk_le : ENNReal.ofReal (Nat.choose N k : ℝ) *
        ∫⁻ t, ‖((Real.log t) ^ (k : ℕ) : ℝ) • f t‖ₑ ^ (2 : ℝ) ∂(mellinMeasure b) < ⊤ :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦
        ENNReal.ofReal (Nat.choose N j : ℝ) *
          ∫⁻ t, ‖((Real.log t) ^ (j : ℕ) : ℝ) • f t‖ₑ ^ (2 : ℝ) ∂(mellinMeasure b))
        (fun _ _ ↦ bot_le) (Finset.mem_univ k)) htot
    have hcpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Nat.choose N k : ℝ) :=
      ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)))
    have hkl : ∫⁻ t, ‖((Real.log t) ^ (k : ℕ) : ℝ) • f t‖ₑ ^ (2 : ℝ) ∂(mellinMeasure b) < ⊤ :=
      (ENNReal.mul_lt_top_iff.mp hk_le).elim (fun h ↦ h.2)
        (fun h ↦ h.elim (fun h0 ↦ (hcpos.ne' h0).elim) (fun h0 ↦ h0.symm ▸ ENNReal.zero_lt_top))
    exact memLp_iff.mpr ((hlt_iff hkm).mpr hkl)
  · intro hk
    have h0 := hk ⟨0, Nat.zero_lt_succ N⟩
    have hfm : AEStronglyMeasurable f (mellinMeasure b) := by
      simpa using h0.aestronglyMeasurable
    have hfb : AEStronglyMeasurable f (bLineMeasure b (2 * (N : ℝ))) := hm_iff.mpr hfm
    have hsum : ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂(bLineMeasure b (2 * (N : ℝ))) < ⊤ := by
      rw [lintegral_enorm_sq_bLineMeasure b N hfm]
      exact ENNReal.sum_lt_top.mpr fun k _ ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hlt_iff (hk k).aestronglyMeasurable).mp (hk k).eLpNorm_lt_top)
    exact memLp_iff.mpr ((hlt_iff hfb).mpr hsum)

/-- Every `u : BLineSpace b (2 * N)` has `((log t)^k) • u t ∈ MemLp · 2 (mellinMeasure b)` for
all `0 ≤ k ≤ N`. -/
theorem memLp_log_pow_smul_mellinMeasure {b : ℝ} {N : ℕ} (u : BLineSpace b (2 * (N : ℝ)))
    (k : Fin (N + 1)) :
    MemLp (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) 2 (mellinMeasure b) :=
  (memLp_bLineMeasure_two_mul_nat_iff.mp (Lp.memLp u)) k

/-- Exact binomial norm-squared identity for `u : BLineSpace b (2 * N)`:
$\|u\|_{W_b^{2N,2}}^2 = \sum_{k=0}^N \binom{N}{k} \|(\log t)^k u\|_{L^2_b}^2$. -/
theorem norm_sq_bLineSpace_eq_sum {b : ℝ} {N : ℕ} (u : BLineSpace b (2 * (N : ℝ))) :
    ‖u‖ ^ 2 = ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) *
      ‖(memLp_log_pow_smul_mellinMeasure u k).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ ^ 2 := by
  have hnorm_sq : ∀ {μ : Measure ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 μ),
      ‖hg.toLp g‖ ^ 2 = (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ).toReal := fun {μ g} hg ↦ by
    rw [Lp.norm_toLp g hg,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hfm : AEStronglyMeasurable (u : ℝ → ℂ) (mellinMeasure b) := by
    simpa using (memLp_log_pow_smul_mellinMeasure u ⟨0, Nat.zero_lt_succ N⟩).aestronglyMeasurable
  have hu_norm : ‖u‖ ^ 2 =
      (∫⁻ t, ‖(u : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) ∂(bLineMeasure b (2 * (N : ℝ)))).toReal := by
    have h := hnorm_sq (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at h
  rw [hu_norm, lintegral_enorm_sq_bLineMeasure b N hfm,
    ENNReal.toReal_sum fun k _ ↦ by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      have hk := memLp_log_pow_smul_mellinMeasure u k
      have hlt := hk.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hk.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat, one_div] at hlt
      have h2 := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) hlt.ne
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at h2
      exact h2.ne]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
    hnorm_sq (memLp_log_pow_smul_mellinMeasure u k)]

end EvenOrder

/-! ### 4. Support subspaces and short exact sequence on $\mathbb{R}_{>0}$ -/

section RPosSupportSubspaces

/-- Compactly supported subspace $M_{[1/a, 1]} W_b^{s,2}(\mathbb{R}_{>0})$. -/
noncomputable def compactSupportSubspace (b s a : ℝ) : Submodule ℂ (BLineSpace b s) :=
  supportSubmodule (bLineMeasure b s) (Set.Icc a⁻¹ 1)

/-- Lower-bounded support subspace $M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0})$ (supported on
$[1/a, +\infty)$). -/
noncomputable def lowerBoundedSubspace (b s a : ℝ) : Submodule ℂ (BLineSpace b s) :=
  supportSubmodule (bLineMeasure b s) (Set.Ici a⁻¹)

/-- Half-line subspace $M_{\rho_1, +} W_b^{s,2}(\mathbb{R}_{>0})$ (supported on $[1, +\infty)$). -/
noncomputable def geOneSubspace (b s : ℝ) : Submodule ℂ (BLineSpace b s) :=
  supportSubmodule (bLineMeasure b s) (Set.Ici 1)

/-- Unit-interval subspace $M_{(0, 1]} W_b^{s,2}(\mathbb{R}_{>0})$ (supported on $(0, 1]$). -/
noncomputable def leOneSubspace (b s : ℝ) : Submodule ℂ (BLineSpace b s) :=
  supportSubmodule (bLineMeasure b s) (Set.Ioc 0 1)

instance instCompleteSpaceCompactSupportSubspace (b s a : ℝ) :
    CompleteSpace (compactSupportSubspace b s a) :=
  completeSpace_supportSubmodule (bLineMeasure b s) measurableSet_Icc

instance instCompleteSpaceLowerBoundedSubspace (b s a : ℝ) :
    CompleteSpace (lowerBoundedSubspace b s a) :=
  completeSpace_supportSubmodule (bLineMeasure b s) measurableSet_Ici

instance instCompleteSpaceGeOneSubspace (b s : ℝ) :
    CompleteSpace (geOneSubspace b s) :=
  completeSpace_supportSubmodule (bLineMeasure b s) measurableSet_Ici

instance instCompleteSpaceLeOneSubspace (b s : ℝ) :
    CompleteSpace (leOneSubspace b s) :=
  completeSpace_supportSubmodule (bLineMeasure b s) measurableSet_Ioc

/-- Isometric inclusion $M_{[1/a, 1]} W_b^{s,2}(\mathbb{R}_{>0}) \hookrightarrow
M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0})$. -/
noncomputable def compactToLowerBoundedₗᵢ (b s a : ℝ) :
    compactSupportSubspace b s a →ₗᵢ[ℂ] lowerBoundedSubspace b s a :=
  supportInclₗᵢ (bLineMeasure b s) Set.Icc_subset_Ici_self

/-- Isometric inclusion $M_{\rho_1, +} W_b^{s,2}(\mathbb{R}_{>0}) \hookrightarrow
M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0})$ for $a > 1$. -/
noncomputable def geOneToLowerBoundedₗᵢ (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    geOneSubspace b s →ₗᵢ[ℂ] lowerBoundedSubspace b s a :=
  supportInclₗᵢ (bLineMeasure b s) (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))

/-- Orthogonal projection $M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0}) \to
M_{\rho_1, +} W_b^{s,2}(\mathbb{R}_{>0})$. -/
noncomputable def lowerBoundedToGeOneL (b s a : ℝ) :
    lowerBoundedSubspace b s a →L[ℂ] geOneSubspace b s :=
  supportProjCLM (bLineMeasure b s) measurableSet_Ici

/-- Orthogonal projection $M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0}) \to
M_{[1/a, 1]} W_b^{s,2}(\mathbb{R}_{>0})$. -/
noncomputable def lowerBoundedToCompactL (b s a : ℝ) :
    lowerBoundedSubspace b s a →L[ℂ] compactSupportSubspace b s a :=
  supportProjCLM (bLineMeasure b s) measurableSet_Icc

/-- Definitional identity for `compactSupportSubspace`. -/
theorem compactSupportSubspace_def (b s a : ℝ) :
    compactSupportSubspace b s a = supportSubmodule (bLineMeasure b s) (Set.Icc a⁻¹ 1) := by rfl

/-- Definitional identity for `lowerBoundedSubspace`. -/
theorem lowerBoundedSubspace_def (b s a : ℝ) :
    lowerBoundedSubspace b s a = supportSubmodule (bLineMeasure b s) (Set.Ici a⁻¹) := by rfl

/-- Definitional identity for `geOneSubspace`. -/
theorem geOneSubspace_def (b s : ℝ) :
    geOneSubspace b s = supportSubmodule (bLineMeasure b s) (Set.Ici 1) := by rfl

/-- Definitional identity for `leOneSubspace`. -/
theorem leOneSubspace_def (b s : ℝ) :
    leOneSubspace b s = supportSubmodule (bLineMeasure b s) (Set.Ioc 0 1) := by rfl

/-- Membership characterization for `compactSupportSubspace`. -/
@[simp]
theorem mem_compactSupportSubspace_iff (b s a : ℝ) {f : BLineSpace b s} :
    f ∈ compactSupportSubspace b s a ↔
      ∀ᵐ t ∂bLineMeasure b s, t ∉ Set.Icc a⁻¹ 1 → (f : ℝ → ℂ) t = 0 :=
  mem_supportSubmodule_iff (bLineMeasure b s)

/-- Membership characterization for `lowerBoundedSubspace`. -/
@[simp]
theorem mem_lowerBoundedSubspace_iff (b s a : ℝ) {f : BLineSpace b s} :
    f ∈ lowerBoundedSubspace b s a ↔
      ∀ᵐ t ∂bLineMeasure b s, t ∉ Set.Ici a⁻¹ → (f : ℝ → ℂ) t = 0 :=
  mem_supportSubmodule_iff (bLineMeasure b s)

/-- Membership characterization for `geOneSubspace`. -/
@[simp]
theorem mem_geOneSubspace_iff (b s : ℝ) {f : BLineSpace b s} :
    f ∈ geOneSubspace b s ↔
      ∀ᵐ t ∂bLineMeasure b s, t ∉ Set.Ici (1 : ℝ) → (f : ℝ → ℂ) t = 0 :=
  mem_supportSubmodule_iff (bLineMeasure b s)

/-- Membership characterization for `leOneSubspace`. -/
@[simp]
theorem mem_leOneSubspace_iff (b s : ℝ) {f : BLineSpace b s} :
    f ∈ leOneSubspace b s ↔
      ∀ᵐ t ∂bLineMeasure b s, t ∉ Set.Ioc (0 : ℝ) 1 → (f : ℝ → ℂ) t = 0 :=
  mem_supportSubmodule_iff (bLineMeasure b s)

/-- For `0 < a`, `compactSupportSubspace b s a ≤ leOneSubspace b s`. -/
theorem compactSupportSubspace_le_leOneSubspace (b s : ℝ) {a : ℝ} (ha : 0 < a) :
    compactSupportSubspace b s a ≤ leOneSubspace b s :=
  supportSubmodule_mono (bLineMeasure b s) fun _ ht ↦ ⟨lt_of_lt_of_le (inv_pos.mpr ha) ht.1, ht.2⟩

/-- `compactSupportSubspace b s a ≤ lowerBoundedSubspace b s a`. -/
theorem compactSupportSubspace_le_lowerBoundedSubspace (b s a : ℝ) :
    compactSupportSubspace b s a ≤ lowerBoundedSubspace b s a :=
  supportSubmodule_mono (bLineMeasure b s) Set.Icc_subset_Ici_self

/-- For `1 < a`, `geOneSubspace b s ≤ lowerBoundedSubspace b s a`. -/
theorem geOneSubspace_le_lowerBoundedSubspace (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    geOneSubspace b s ≤ lowerBoundedSubspace b s a :=
  supportSubmodule_mono (bLineMeasure b s) (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))

/-- Canonical linear isometry equivalence identifying `compactSupportSubspace b s a` with
`supportSubmodule (bLineMeasure b s) (Set.Icc a⁻¹ 1)`. -/
noncomputable def compactSupportSubspaceEquiv (b s a : ℝ) :
    compactSupportSubspace b s a ≃ₗᵢ[ℂ] supportSubmodule (bLineMeasure b s) (Set.Icc a⁻¹ 1) :=
  LinearIsometryEquiv.refl ℂ _

/-- Canonical linear isometry equivalence identifying `lowerBoundedSubspace b s a` with
`supportSubmodule (bLineMeasure b s) (Set.Ici a⁻¹)`. -/
noncomputable def lowerBoundedSubspaceEquiv (b s a : ℝ) :
    lowerBoundedSubspace b s a ≃ₗᵢ[ℂ] supportSubmodule (bLineMeasure b s) (Set.Ici a⁻¹) :=
  LinearIsometryEquiv.refl ℂ _

/-- Canonical linear isometry equivalence identifying `geOneSubspace b s` with
`supportSubmodule (bLineMeasure b s) (Set.Ici 1)`. -/
noncomputable def geOneSubspaceEquiv (b s : ℝ) :
    geOneSubspace b s ≃ₗᵢ[ℂ] supportSubmodule (bLineMeasure b s) (Set.Ici 1) :=
  LinearIsometryEquiv.refl ℂ _

/-- Underlying element of `compactSupportSubspaceEquiv`. -/
@[simp]
theorem coe_compactSupportSubspaceEquiv (b s a : ℝ) (f : compactSupportSubspace b s a) :
    ((compactSupportSubspaceEquiv b s a f : supportSubmodule (bLineMeasure b s) (Set.Icc a⁻¹ 1)) :
      BLineSpace b s) = f.1 := by rfl

/-- Underlying element of `lowerBoundedSubspaceEquiv`. -/
@[simp]
theorem coe_lowerBoundedSubspaceEquiv (b s a : ℝ) (f : lowerBoundedSubspace b s a) :
    ((lowerBoundedSubspaceEquiv b s a f : supportSubmodule (bLineMeasure b s) (Set.Ici a⁻¹)) :
      BLineSpace b s) = f.1 := by rfl

/-- Underlying element of `geOneSubspaceEquiv`. -/
@[simp]
theorem coe_geOneSubspaceEquiv (b s : ℝ) (f : geOneSubspace b s) :
    ((geOneSubspaceEquiv b s f : supportSubmodule (bLineMeasure b s) (Set.Ici 1)) :
      BLineSpace b s) = f.1 := by rfl

/-- Underlying `BLineSpace` value of `compactToLowerBoundedₗᵢ`. -/
@[simp]
theorem coe_compactToLowerBoundedₗᵢ (b s a : ℝ) (f : compactSupportSubspace b s a) :
    ((compactToLowerBoundedₗᵢ b s a f : lowerBoundedSubspace b s a) : BLineSpace b s) = f.1 := by
  rfl

/-- Underlying `BLineSpace` value of `geOneToLowerBoundedₗᵢ`. -/
@[simp]
theorem coe_geOneToLowerBoundedₗᵢ (b s : ℝ) {a : ℝ} (ha : 1 < a) (f : geOneSubspace b s) :
    ((geOneToLowerBoundedₗᵢ b s ha f : lowerBoundedSubspace b s a) : BLineSpace b s) = f.1 := by
  rfl

/-- Underlying `BLineSpace` value of `lowerBoundedToGeOneL`. -/
@[simp]
theorem coe_lowerBoundedToGeOneL (b s a : ℝ) (f : lowerBoundedSubspace b s a) :
    ((lowerBoundedToGeOneL b s a f : geOneSubspace b s) : BLineSpace b s) =
      indicatorCLM (bLineMeasure b s) (E := Set.Ici (1 : ℝ)) measurableSet_Ici f.1 := by rfl

/-- Underlying `BLineSpace` value of `lowerBoundedToCompactL`. -/
@[simp]
theorem coe_lowerBoundedToCompactL (b s a : ℝ) (f : lowerBoundedSubspace b s a) :
    ((lowerBoundedToCompactL b s a f : compactSupportSubspace b s a) : BLineSpace b s) =
      indicatorCLM (bLineMeasure b s) (E := Set.Icc a⁻¹ 1) measurableSet_Icc f.1 := by rfl

private lemma icc_inter_ici_measure_zero (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    bLineMeasure b s (Set.Icc a⁻¹ 1 ∩ Set.Ici 1) = 0 := by
  have heq : Set.Icc a⁻¹ 1 ∩ Set.Ici (1 : ℝ) = {1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; linarith
    · rintro rfl; exact ⟨⟨inv_le_one_of_one_le₀ ha.le, le_rfl⟩, le_rfl⟩
  rw [heq, bLineMeasure_singleton]

private lemma ici_eq_icc_union_ici {a : ℝ} (ha : 1 < a) :
    Set.Ici a⁻¹ = Set.Icc a⁻¹ 1 ∪ Set.Ici (1 : ℝ) := by
  ext x
  simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
  constructor
  · intro hx
    rcases le_or_gt x 1 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h.le
  · rintro (⟨hx, _⟩ | hx)
    · exact hx
    · exact (inv_le_one_of_one_le₀ ha.le).trans hx

private lemma ici_ae_eq_icc_union_ici (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    Set.Ici a⁻¹ =ᵐ[bLineMeasure b s] Set.Icc a⁻¹ 1 ∪ Set.Ici (1 : ℝ) := by
  rw [ici_eq_icc_union_ici ha]

/-- Exactness of the top row $0 \to M_{[1/a, 1]} W_b^{s,2}(\mathbb{R}_{>0}) \to
M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0}) \to M_{\rho_1, +} W_b^{s,2}(\mathbb{R}_{>0}) \to 0$. -/
theorem rPos_shortExact (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    LinearMap.ker (lowerBoundedToGeOneL b s a).toLinearMap =
      LinearMap.range (compactToLowerBoundedₗᵢ b s a).toLinearMap :=
  supportSplit_exact (bLineMeasure b s) measurableSet_Icc measurableSet_Ici
    Set.Icc_subset_Ici_self (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))
    (icc_inter_ici_measure_zero b s ha) (ici_ae_eq_icc_union_ici b s ha)

/-- Closed range of `compactToLowerBoundedₗᵢ b s a`. -/
theorem isClosed_range_compactToLowerBoundedₗᵢ (b s a : ℝ) :
    IsClosed (Set.range (compactToLowerBoundedₗᵢ b s a)) :=
  isClosed_range_supportInclₗᵢ (bLineMeasure b s) measurableSet_Icc Set.Icc_subset_Ici_self

/-- Surjectivity of `lowerBoundedToGeOneL b s a` for $a > 1$. -/
theorem surjective_lowerBoundedToGeOneL (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    Function.Surjective (lowerBoundedToGeOneL b s a) :=
  surjective_supportProjCLM (bLineMeasure b s) measurableSet_Ici
    (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))

/-- Openness of `lowerBoundedToGeOneL b s a` for $a > 1$. -/
theorem isOpenMap_lowerBoundedToGeOneL (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    IsOpenMap (lowerBoundedToGeOneL b s a) :=
  isOpenMap_supportProjCLM (bLineMeasure b s) measurableSet_Icc measurableSet_Ici
    Set.Icc_subset_Ici_self (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))
    (icc_inter_ici_measure_zero b s ha) (ici_ae_eq_icc_union_ici b s ha)

/-- Orthogonal decomposition on $M_{\rho_a, +} W_b^{s,2}(\mathbb{R}_{>0})$ into
$M_{[1/a, 1]} \oplus^\perp M_{[1, \infty)}$. -/
theorem lowerBounded_decomp (b s : ℝ) {a : ℝ} (ha : 1 < a) (f : lowerBoundedSubspace b s a) :
    f = compactToLowerBoundedₗᵢ b s a (lowerBoundedToCompactL b s a f) +
        geOneToLowerBoundedₗᵢ b s ha (lowerBoundedToGeOneL b s a f) :=
  supportSplit_decomp (bLineMeasure b s) measurableSet_Icc measurableSet_Ici
    Set.Icc_subset_Ici_self (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))
    (icc_inter_ici_measure_zero b s ha) (ici_ae_eq_icc_union_ici b s ha) f

/-- Orthogonality of $M_{[1/a, 1]}$ and $M_{[1, \infty)}$ inside $M_{\rho_a, +}$. -/
theorem lowerBounded_inner_eq_zero (b s : ℝ) {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b s a) (v : geOneSubspace b s) :
    ⟪compactToLowerBoundedₗᵢ b s a u, geOneToLowerBoundedₗᵢ b s ha v⟫_ℂ = 0 :=
  supportSplit_inner_eq_zero (bLineMeasure b s) measurableSet_Icc measurableSet_Ici
    Set.Icc_subset_Ici_self (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))
    (icc_inter_ici_measure_zero b s ha) u v

/-- `lowerBoundedToGeOneL` composed with `geOneToLowerBoundedₗᵢ` is the identity. -/
theorem lowerBoundedToGeOneL_comp_geOneToLowerBoundedₗᵢ (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    (lowerBoundedToGeOneL b s a).comp (geOneToLowerBoundedₗᵢ b s ha).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (geOneSubspace b s) :=
  supportProjCLM_comp_supportInclₗᵢ_right (bLineMeasure b s) measurableSet_Ici
    (Set.Ici_subset_Ici.mpr (inv_le_one_of_one_le₀ ha.le))

/-- `lowerBoundedToGeOneL` annihilates `compactToLowerBoundedₗᵢ`. -/
theorem lowerBoundedToGeOneL_comp_compactToLowerBoundedₗᵢ (b s : ℝ) {a : ℝ} (ha : 1 < a) :
    (lowerBoundedToGeOneL b s a).comp (compactToLowerBoundedₗᵢ b s a).toContinuousLinearMap = 0 :=
  supportProjCLM_comp_supportInclₗᵢ_left (bLineMeasure b s) measurableSet_Icc measurableSet_Ici
    Set.Icc_subset_Ici_self (icc_inter_ici_measure_zero b s ha)

/-- `lowerBoundedToCompactL` composed with `compactToLowerBoundedₗᵢ` is the identity. -/
theorem lowerBoundedToCompactL_comp_compactToLowerBoundedₗᵢ (b s a : ℝ) :
    (lowerBoundedToCompactL b s a).comp (compactToLowerBoundedₗᵢ b s a).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (compactSupportSubspace b s a) :=
  supportProjCLM_comp_supportInclₗᵢ_right (bLineMeasure b s) measurableSet_Icc
    Set.Icc_subset_Ici_self

/-- `lowerBoundedToCompactL` is the Hilbert-space adjoint of `compactToLowerBoundedₗᵢ`. -/
theorem adjoint_compactToLowerBoundedₗᵢ (b s a : ℝ) :
    (compactToLowerBoundedₗᵢ b s a).toContinuousLinearMap.adjoint =
      lowerBoundedToCompactL b s a := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪u.1, f.1⟫_ℂ = ⟪u.1, indicatorCLM (bLineMeasure b s) measurableSet_Icc f.1⟫_ℂ
  rw [← inner_indicatorCLM_left,
    (mem_supportSubmodule_iff_indicatorCLM_eq (bLineMeasure b s) measurableSet_Icc).mp u.2]

end RPosSupportSubspaces

end MeasureTheory.HardySobolev
