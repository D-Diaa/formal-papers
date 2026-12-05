module

public import PaperLib.MeasureTheory.Function.DistributionalIso.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Orthogonally Complemented Subspaces, Three-Valued Norm Duality, and Orthogonal Factors

Develops `p`-`C`-bounded orthogonal projections on `L²(μ)`, `C`-orthogonally complemented subspaces
of `Lᵖ(μ)` (`1 ≤ p < ∞`), commuting projections and mean-zero hyperplanes, Rosenthal's norm duality
`‖f‖_p ‖f‖_q = ‖f‖_2²` for `{-1, 0, 1}`-valued functions, distributional invariance and duality of
orthogonally complemented subspaces, projection intertwining, and approximate orthogonal factors.

## Main declarations

* `MeasureTheory.IsOrthogProj`, `MeasureTheory.IsLpBoundedOrthogProj`,
  `MeasureTheory.IsLpBoundedOrthogProj.extendLp`,
  `MeasureTheory.IsLpBoundedOrthogProj.holderConjugate`,
  `MeasureTheory.IsLpBoundedOrthogProj.id_sub`, `MeasureTheory.IsLpBoundedOrthogProj.comp_of_comm`,
  `MeasureTheory.IsOrthogComplemented`, `MeasureTheory.isOrthogComplemented_iff_closure_range`,
  `MeasureTheory.IsOrthogComplemented.proj_unique`,
  `MeasureTheory.IsOrthogComplemented.orthogProjLp`,
  `MeasureTheory.IsOrthogComplemented.inf_of_comm`,
  `MeasureTheory.IsOrthogComplemented.of_distributionalIso`,
  `MeasureTheory.IsOrthogComplemented.dualEquiv`, `MeasureTheory.isOrthogComplemented_lpMeas`,
  `MeasureTheory.orthogProjLp_distributionalEmbedding_comp`.
* `MeasureTheory.lpMeanZero`, `MeasureTheory.meanZeroProjL2`,
  `MeasureTheory.IsLpBoundedOrthogProj.meanZeroProjL2_comp`,
  `MeasureTheory.isOrthogComplemented_lpMeanZero`,
  `MeasureTheory.IsOrthogComplemented.inf_lpMeanZero`,
  `MeasureTheory.IsOrthogComplemented.closure_span_of_insert_const`,
  `MeasureTheory.eLpNorm_eq_rpow_of_ae_mem_threeValued`,
  `MeasureTheory.eLpNorm_mul_holderConjugate_of_ae_mem_threeValued`,
  `MeasureTheory.norm_toLp_mul_holderConjugate_of_ae_mem_threeValued`,
  `MeasureTheory.norm_Lp_mul_holderConjugate_of_ae_mem_threeValued`,
  `MeasureTheory.ae_mem_threeValued_of_identDistrib`.
* `MeasureTheory.DistributionalEmbedding.orthogCompress`, `MeasureTheory.IsOrthogFactorWithError`,
  `MeasureTheory.IsOrthogFactor`, `MeasureTheory.IsOrthogFactorWithError.id_sub`,
  `MeasureTheory.IsOrthogFactorWithError.trans`,
  `MeasureTheory.exists_nontrivial_orthogComplemented_bool`.
-/

@[expose] public noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: `p`-`C`-Bounded Orthogonal Projections and Orthogonally Complemented Subspaces -/
section OrthogComplemented
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {p q : ℝ≥0∞}

/-- Operator `P : L²(μ) →L[ℝ] L²(μ)` is an *orthogonal projection* (`P² = P`, `P† = P`). -/
def IsOrthogProj (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop := P.comp P = P ∧ IsSelfAdjoint P

@[simp, grind =] theorem isOrthogProj_iff (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    IsOrthogProj P ↔ P.comp P = P ∧ IsSelfAdjoint P := Iff.rfl

/-- An `IsOrthogProj` operator is an `IsStarProjection`. -/
theorem IsOrthogProj.isStarProjection {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsOrthogProj P) :
    IsStarProjection P := ⟨hP.1, hP.2⟩

/-- Symmetry of an orthogonal projection with respect to the `L²` inner product. -/
theorem IsOrthogProj.inner_eq {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsOrthogProj P)
    (f g : Lp ℝ 2 μ) : ⟪P f, g⟫_ℝ = ⟪f, P g⟫_ℝ := hP.2.isSymmetric f g

/-- Every orthogonal projection on `L²(μ)` has operator norm at most `1`. -/
theorem IsOrthogProj.norm_le_one {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsOrthogProj P) : ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun f ↦ ?_
  rw [one_mul]
  have horth : ⟪P f, f - P f⟫_ℝ = 0 := by
    rw [inner_sub_right, hP.inner_eq f (P f), ← ContinuousLinearMap.comp_apply, hP.1,
      hP.inner_eq f f, sub_self]
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P f) (f - P f) horth
  have h3 : ‖f‖ ^ 2 = ‖P f‖ ^ 2 + ‖f - P f‖ ^ 2 := by simpa [add_sub_cancel, sq] using hadd
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖f - P f‖])

/-- If `P` is an orthogonal projection on `L²(μ)`, then `I - P` is also an orthogonal projection. -/
theorem IsOrthogProj.id_sub {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsOrthogProj P) :
    IsOrthogProj (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - P) :=
  ⟨by ext1 f; simp [DFunLike.congr_fun hP.1 f, sub_eq_add_neg, add_assoc],
   ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ by
    simp [inner_sub_left, inner_sub_right, hP.inner_eq f g]⟩

/-- Composition of two commuting orthogonal projections on `L²(μ)` is an orthogonal projection. -/
theorem IsOrthogProj.comp_of_comm {P Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsOrthogProj P) (hQ : IsOrthogProj Q) (hcomm : P.comp Q = Q.comp P) :
    IsOrthogProj (P.comp Q) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_⟩
  · calc (P.comp Q).comp (P.comp Q) = P.comp ((Q.comp P).comp Q) := rfl
      _ = (P.comp P).comp (Q.comp Q) := by rw [← hcomm]; rfl
      _ = P.comp Q := by rw [hP.1, hQ.1]
  · change ⟪P (Q f), g⟫_ℝ = ⟪f, P (Q g)⟫_ℝ
    rw [hP.inner_eq (Q f) g, hQ.inner_eq f (P g), ← ContinuousLinearMap.comp_apply Q P g, ← hcomm]
    rfl

/-- An orthogonal projection `P : L²(μ) →L[ℝ] L²(μ)` is *`p`-`C`-bounded* (`C > 0`, `L² ∩ Lᵖ`). -/
def IsLpBoundedOrthogProj (p : ℝ≥0∞) (C : ℝ) (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  IsOrthogProj P ∧ 0 < C ∧ ∀ f : Lp ℝ 2 μ, MemLp (f : Ω → ℝ) p μ →
    eLpNorm (P f : Ω → ℝ) p μ ≤ ENNReal.ofReal C * eLpNorm (f : Ω → ℝ) p μ

@[simp, grind =] theorem isLpBoundedOrthogProj_iff (p : ℝ≥0∞) (C : ℝ)
    (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : IsLpBoundedOrthogProj p C P ↔ IsOrthogProj P ∧ 0 < C ∧
      ∀ f : Lp ℝ 2 μ, MemLp (f : Ω → ℝ) p μ →
        eLpNorm (P f : Ω → ℝ) p μ ≤ ENNReal.ofReal C * eLpNorm (f : Ω → ℝ) p μ := Iff.rfl

/-- `ℝ≥0`-coerced strong-type `Lᵖ` bound extracted from `IsLpBoundedOrthogProj`. -/
theorem IsLpBoundedOrthogProj.strongTypeBound {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) : ∀ f : Lp ℝ 2 μ, MemLp (f : Ω → ℝ) p μ →
      eLpNorm (P f : Ω → ℝ) p μ ≤ ENNReal.ofNNReal ⟨C, hP.2.1.le⟩ * eLpNorm (f : Ω → ℝ) p μ :=
  fun f hf ↦ by have h := hP.2.2 f hf; rwa [ENNReal.ofReal_eq_coe_nnreal hP.2.1.le] at h

/-- Continuous linear extension of a `p`-`C`-bounded orthogonal projection `P` to `Lᵖ(μ)`. -/
def IsLpBoundedOrthogProj.extendLp [Fact (1 ≤ p)] {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) (hp : p ≠ ∞) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  ContinuousLinearMap.strongTypeExtension P ⟨C, hP.2.1.le⟩ hP.strongTypeBound hp

/-- Definitional unfolding of `IsLpBoundedOrthogProj.extendLp`. -/
theorem IsLpBoundedOrthogProj.extendLp_def [Fact (1 ≤ p)] {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) (hp : p ≠ ∞) : hP.extendLp hp =
      ContinuousLinearMap.strongTypeExtension P ⟨C, hP.2.1.le⟩ hP.strongTypeBound hp := rfl

/-- The `Lᵖ` extension of a `p`-`C`-bounded orthogonal projection has operator norm at most `C`. -/
theorem IsLpBoundedOrthogProj.norm_extendLp_le [Fact (1 ≤ p)] {C : ℝ}
    {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P) (hp : p ≠ ∞) :
    ‖hP.extendLp hp‖ ≤ C :=
  ContinuousLinearMap.norm_strongTypeExtension_le P ⟨C, hP.2.1.le⟩ hP.strongTypeBound hp

/-- On `L²(μ) ∩ Lᵖ(μ)`, `extendLp` agrees almost everywhere with `P`. -/
theorem IsLpBoundedOrthogProj.extendLp_apply_of_memLp [Fact (1 ≤ p)] {C : ℝ}
    {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P) (hp : p ≠ ∞)
    (f : Lp ℝ 2 μ) (hf : MemLp (f : Ω → ℝ) p μ) :
    (hP.extendLp hp (hf.toLp f) : Ω → ℝ) =ᵐ[μ] P f :=
  ContinuousLinearMap.strongTypeExtension_apply_of_memLp P ⟨C, hP.2.1.le⟩ hP.strongTypeBound hp f hf

/-- Idempotence of the `Lᵖ` extension `extendLp`. -/
theorem IsLpBoundedOrthogProj.extendLp_comp_self [Fact (1 ≤ p)] {C : ℝ}
    {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P) (hp : p ≠ ∞) :
    (hP.extendLp hp).comp (hP.extendLp hp) = hP.extendLp hp := by
  refine ContinuousLinearMap.strongTypeExtension_unique_of_ae P ⟨C, hP.2.1.le⟩ hP.strongTypeBound
    hp ((hP.extendLp hp).comp (hP.extendLp hp)) fun f hf ↦ ?_
  have hPf := ContinuousLinearMap.memLp_apply_of_eLpNorm_le P ⟨C, hP.2.1.le⟩ hP.strongTypeBound f hf
  rw [ContinuousLinearMap.comp_apply,
    Lp.ext ((hP.extendLp_apply_of_memLp hp f hf).trans hPf.coeFn_toLp.symm)]
  have h2 := hP.extendLp_apply_of_memLp hp (P f) hPf
  have hPP : P (P f) = P f := DFunLike.congr_fun hP.1.1 f; rwa [hPP] at h2

/-- Independence of `extendLp` from the chosen bound constant `C`. -/
theorem IsLpBoundedOrthogProj.extendLp_eq_of_eq [Fact (1 ≤ p)] {C₁ C₂ : ℝ}
    {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP₁ : IsLpBoundedOrthogProj p C₁ P)
    (hP₂ : IsLpBoundedOrthogProj p C₂ P) (hp : p ≠ ∞) : hP₁.extendLp hp = hP₂.extendLp hp :=
  ContinuousLinearMap.strongTypeExtension_unique_of_ae P ⟨C₂, hP₂.2.1.le⟩ hP₂.strongTypeBound hp
    (hP₁.extendLp hp) (fun f hf ↦ hP₁.extendLp_apply_of_memLp hp f hf)

/-- **Duality of `p`-`C`-bounded orthogonal projections**: on a `σ`-finite space, if `p, q` are
Hölder conjugate with `q < ∞`, every `p`-`C`-bounded orthogonal projection is `q`-`C`-bounded. -/
theorem IsLpBoundedOrthogProj.holderConjugate [SigmaFinite μ] [hpq : p.HolderConjugate q]
    (hq : q ≠ ∞) {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P) :
    IsLpBoundedOrthogProj q C P := by
  have : q.HolderConjugate p := hpq.symm
  refine ⟨hP.1, hP.2.1, fun f _ ↦ ?_⟩
  refine ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le (p := q) (p' := p) (q := q) (q' := p)
    P hq (fun g ↦ ?_) f
  rw [hP.1.2.adjoint_eq]
  by_cases hg : MemLp (g : Ω → ℝ) p μ
  · exact hP.2.2 g hg
  · rw [top_unique (not_lt.mp (mt memLp_iff.mpr hg)),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hP.2.1).ne']; exact le_top

/-- If `P` is `p`-`C`-bounded (`1 ≤ p`), then `I - P` is `p`-`(1 + C)`-bounded. -/
theorem IsLpBoundedOrthogProj.id_sub [Fact (1 ≤ p)] {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) :
    IsLpBoundedOrthogProj p (1 + C) (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - P) := by
  refine ⟨hP.1.id_sub, by linarith [hP.2.1], fun f hf ↦ ?_⟩
  rw [sub_apply, ContinuousLinearMap.id_apply, eLpNorm_congr_ae (Lp.coeFn_sub f (P f))]
  calc eLpNorm ((f : Ω → ℝ) - (P f : Ω → ℝ)) p μ
      ≤ eLpNorm (f : Ω → ℝ) p μ + eLpNorm (P f : Ω → ℝ) p μ := eLpNorm_sub_le Fact.out
    _ ≤ 1 * eLpNorm (f : Ω → ℝ) p μ + ENNReal.ofReal C * eLpNorm (f : Ω → ℝ) p μ := by
        rw [one_mul]; gcongr; exact hP.2.2 f hf
    _ = ENNReal.ofReal (1 + C) * eLpNorm (f : Ω → ℝ) p μ := by
        rw [← add_mul, ENNReal.ofReal_add zero_le_one hP.2.1.le, ENNReal.ofReal_one]

/-- The `Lᵖ` extension of `I - P` equals `I - extendLp P`. -/
theorem IsLpBoundedOrthogProj.extendLp_id_sub [Fact (1 ≤ p)] {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) (hp : p ≠ ∞) :
    hP.id_sub.extendLp hp = ContinuousLinearMap.id ℝ (Lp ℝ p μ) - hP.extendLp hp := by
  refine (ContinuousLinearMap.strongTypeExtension_unique_of_ae _ ⟨1 + C, hP.id_sub.2.1.le⟩
    hP.id_sub.strongTypeBound hp (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - hP.extendLp hp)
    fun f hf ↦ ?_).symm
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hP.extendLp hp (hf.toLp f)), hf.coeFn_toLp,
    hP.extendLp_apply_of_memLp hp f hf, Lp.coeFn_sub f (P f)] with ω h1 h2 h3 h4
  change (((hf.toLp f - hP.extendLp hp (hf.toLp f) : Lp ℝ p μ) : Ω → ℝ) ω) =
    (((f - P f : Lp ℝ 2 μ) : Ω → ℝ) ω)
  rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]

/-- If `P` is `p`-`C`-bounded, `Q` is `p`-`D`-bounded, and `P ∘ Q = Q ∘ P`, then `P ∘ Q` is
`p`-`(C * D)`-bounded. -/
theorem IsLpBoundedOrthogProj.comp_of_comm {C D : ℝ} {P Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) (hQ : IsLpBoundedOrthogProj p D Q)
    (hcomm : P.comp Q = Q.comp P) : IsLpBoundedOrthogProj p (C * D) (P.comp Q) := by
  refine ⟨hP.1.comp_of_comm hQ.1 hcomm, mul_pos hP.2.1 hQ.2.1, fun f hf ↦ ?_⟩
  have hQf := ContinuousLinearMap.memLp_apply_of_eLpNorm_le Q ⟨D, hQ.2.1.le⟩ hQ.strongTypeBound f hf
  calc eLpNorm ((P.comp Q) f : Ω → ℝ) p μ
      ≤ ENNReal.ofReal C * (ENNReal.ofReal D * eLpNorm (f : Ω → ℝ) p μ) :=
        (hP.2.2 (Q f) hQf).trans (by gcongr; exact hQ.2.2 f hf)
    _ = ENNReal.ofReal (C * D) * eLpNorm (f : Ω → ℝ) p μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hP.2.1.le]

/-- The `Lᵖ` extension of `P ∘ Q` for commuting `L²` projections equals
`extendLp P ∘ extendLp Q`. -/
theorem IsLpBoundedOrthogProj.extendLp_comp_of_comm [Fact (1 ≤ p)] {C D : ℝ}
    {P Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P)
    (hQ : IsLpBoundedOrthogProj p D Q) (hcomm : P.comp Q = Q.comp P) (hp : p ≠ ∞) :
    (hP.comp_of_comm hQ hcomm).extendLp hp = (hP.extendLp hp).comp (hQ.extendLp hp) := by
  let hPQ := hP.comp_of_comm hQ hcomm
  refine (ContinuousLinearMap.strongTypeExtension_unique_of_ae (P.comp Q) ⟨C * D, hPQ.2.1.le⟩
    hPQ.strongTypeBound hp ((hP.extendLp hp).comp (hQ.extendLp hp)) fun f hf ↦ ?_).symm
  have hQf := ContinuousLinearMap.memLp_apply_of_eLpNorm_le Q ⟨D, hQ.2.1.le⟩ hQ.strongTypeBound f hf
  rw [ContinuousLinearMap.comp_apply,
    Lp.ext ((hQ.extendLp_apply_of_memLp hp f hf).trans hQf.coeFn_toLp.symm)]
  exact hP.extendLp_apply_of_memLp hp (Q f) hQf

private lemma dense_memLp_in_L2 {α : Type*} [MeasurableSpace α] (ν : Measure α) (r : ℝ≥0∞) :
    Dense {g : Lp ℝ 2 ν | MemLp (g : α → ℝ) r ν} := by
  refine (Lp.simpleFunc.dense (E := ℝ) (p := 2) (μ := ν) ENNReal.ofNat_ne_top).mono fun g hg ↦ ?_
  refine Lp.simpleFunc.induction (by norm_num) ENNReal.ofNat_ne_top
    (P := fun s ↦ MemLp (s : α → ℝ) r ν)
    (fun c _ hA hνA ↦ (memLp_indicator_const r hA.nullMeasurableSet c (.inr hνA.ne)).ae_eq
      (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hνA.ne) (c := c)).symm)
    (fun s₁ s₂ hs₁ hs₂ _ h1 h2 ↦
      (h1.add h2).ae_eq (Lp.coeFn_add (s₁.toLp hs₁ : Lp ℝ 2 ν) (s₂.toLp hs₂)).symm) ⟨g, hg⟩

private lemma isClosed_range_of_idempotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : T.comp T = T) : IsClosed (LinearMap.range T.toLinearMap : Set E) := by
  have heq : (LinearMap.range T.toLinearMap : Set E) = {x | T x = x} := by
    ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hT y, fun hx ↦ ⟨x, hx⟩⟩
  rw [heq]; exact isClosed_eq T.continuous continuous_id

/-- A closed subspace `X ≤ Lp ℝ p μ` is *`C`-orthogonally complemented* (`1 ≤ p < ∞`) if it is
the range of the `Lᵖ` extension of a `p`-`C`-bounded orthogonal projection `P` on `L²(μ)`. -/
def IsOrthogComplemented (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (X : Submodule ℝ (Lp ℝ p μ)) : Prop :=
  IsClosed (X : Set (Lp ℝ p μ)) ∧
    ∃ (hp : p ≠ ∞) (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hP : IsLpBoundedOrthogProj p C P),
      X = LinearMap.range (hP.extendLp hp).toLinearMap

private lemma range_extendLp_eq_closure_onIntersection [Fact (1 ≤ p)] (hp : p ≠ ∞) {C : ℝ}
    {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P) :
    LinearMap.range (hP.extendLp hp).toLinearMap =
      (LinearMap.range (ContinuousLinearMap.strongTypeOnIntersection P ⟨C, hP.2.1.le⟩
        hP.strongTypeBound)).topologicalClosure := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ ?_
    (isClosed_range_of_idempotent _ (hP.extendLp_comp_self hp)))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (show x ∈ closure (lpTwoSubmodule (E := ℝ) (p := p) (μ := μ) : Set _) by
        rw [(dense_lpTwoSubmodule hp).closure_eq]; trivial)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ hP.extendLp hp (u n), fun n ↦ ⟨⟨u n, hu_mem n⟩,
      (ContinuousLinearMap.strongTypeExtension_apply P ⟨C, hP.2.1.le⟩ hP.strongTypeBound hp
        ⟨u n, hu_mem n⟩).symm⟩, ((hP.extendLp hp).continuous.tendsto x).comp hu_lim⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨f.1, ContinuousLinearMap.strongTypeExtension_apply P ⟨C, hP.2.1.le⟩
      hP.strongTypeBound hp f⟩

/-- Characterization of `C`-orthogonal complementation as the `Lᵖ`-closure of `P(L² ∩ Lᵖ)`. -/
theorem isOrthogComplemented_iff_closure_range [Fact (1 ≤ p)] (hp : p ≠ ∞) (C : ℝ)
    (X : Submodule ℝ (Lp ℝ p μ)) :
    IsOrthogComplemented p C X ↔
      ∃ (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hP : IsLpBoundedOrthogProj p C P),
        X = (LinearMap.range (ContinuousLinearMap.strongTypeOnIntersection P ⟨C, hP.2.1.le⟩
          hP.strongTypeBound)).topologicalClosure :=
  ⟨fun ⟨_, _, P, hP, hX⟩ ↦ ⟨P, hP, hX.trans (range_extendLp_eq_closure_onIntersection hp hP)⟩,
   fun ⟨P, hP, hX⟩ ↦ ⟨hX ▸ Submodule.isClosed_topologicalClosure _, hp, P, hP,
     hX.trans (range_extendLp_eq_closure_onIntersection hp hP).symm⟩⟩

private lemma range_L2_le_of_range_extendLp_le [Fact (1 ≤ p)] (hp : p ≠ ∞) {C₁ C₂ : ℝ}
    {P₁ P₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP₁ : IsLpBoundedOrthogProj p C₁ P₁) (hP₂ : IsLpBoundedOrthogProj p C₂ P₂)
    (hsub : LinearMap.range (hP₁.extendLp hp).toLinearMap ≤
      LinearMap.range (hP₂.extendLp hp).toLinearMap) : P₁.range ≤ P₂.range := by
  rintro _ ⟨f, rfl⟩
  have hcl : IsClosed (P₂.range : Set (Lp ℝ 2 μ)) := isClosed_range_of_idempotent P₂ hP₂.1.1
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    (show f ∈ closure {g : Lp ℝ 2 μ | MemLp (g : Ω → ℝ) p μ} by
      rw [(dense_memLp_in_L2 μ p).closure_eq]; trivial)
  refine hcl.mem_of_tendsto ((P₁.continuous.tendsto f).comp hu_lim)
    (Eventually.of_forall fun n ↦ ?_)
  have hP1u := ContinuousLinearMap.memLp_apply_of_eLpNorm_le P₁ ⟨C₁, hP₁.2.1.le⟩
    hP₁.strongTypeBound (u n) (hu_mem n)
  rcases hsub ⟨(hu_mem n).toLp (u n), Lp.ext
      ((hP₁.extendLp_apply_of_memLp hp (u n) (hu_mem n)).trans hP1u.coeFn_toLp.symm)⟩ with ⟨y, hy⟩
  have hy' : hP₂.extendLp hp y = hP1u.toLp (P₁ (u n)) := hy
  have hfix : hP₂.extendLp hp (hP1u.toLp (P₁ (u n))) = hP1u.toLp (P₁ (u n)) := by
    rw [← hy', ← ContinuousLinearMap.comp_apply, hP₂.extendLp_comp_self hp]
  exact ⟨P₁ (u n), Lp.ext ((hP₂.extendLp_apply_of_memLp hp _ hP1u).symm.trans
    (by rw [hfix]; exact hP1u.coeFn_toLp))⟩

/-- **Uniqueness of the orthogonal projection**: two `p`-bounded orthogonal projections on `L²(μ)`
(`1 ≤ p < ∞`) with the same `Lᵖ` range coincide on `L²(μ)`. -/
theorem IsOrthogComplemented.proj_unique [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {C₁ C₂ : ℝ} {P₁ P₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP₁ : IsLpBoundedOrthogProj p C₁ P₁) (hP₂ : IsLpBoundedOrthogProj p C₂ P₂)
    (hrange : LinearMap.range (hP₁.extendLp hp).toLinearMap =
      LinearMap.range (hP₂.extendLp hp).toLinearMap) : P₁ = P₂ :=
  ContinuousLinearMap.IsStarProjection.ext hP₁.1.isStarProjection hP₂.1.isStarProjection
    (le_antisymm (range_L2_le_of_range_extendLp_le hp hP₁ hP₂ hrange.le)
      (range_L2_le_of_range_extendLp_le hp hP₂ hP₁ hrange.symm.le))

/-- Canonical `L²` orthogonal projection associated with `hX : IsOrthogComplemented p C X`. -/
def IsOrthogComplemented.orthogProjL2 [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)}
    (hX : IsOrthogComplemented p C X) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hX.2.choose_spec.choose

/-- An orthogonally complemented subspace of `Lp ℝ p μ` satisfies `p ≠ ∞`. -/
theorem IsOrthogComplemented.ne_top [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)}
    (hX : IsOrthogComplemented p C X) : p ≠ ∞ := hX.2.choose

/-- `orthogProjL2` is a `p`-`C`-bounded orthogonal projection on `L²(μ)`. -/
theorem IsOrthogComplemented.isLpBoundedOrthogProj_orthogProjL2 [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) :
    IsLpBoundedOrthogProj p C hX.orthogProjL2 := hX.2.choose_spec.choose_spec.choose

/-- Canonical bounded orthogonal projection `P_X : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` onto `X`. -/
def IsOrthogComplemented.orthogProjLp [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)}
    (hX : IsOrthogComplemented p C X) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  hX.isLpBoundedOrthogProj_orthogProjL2.extendLp hX.ne_top

/-- Definitional unfolding of `IsOrthogComplemented.orthogProjLp`. -/
theorem IsOrthogComplemented.orthogProjLp_def [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) :
    hX.orthogProjLp = hX.isLpBoundedOrthogProj_orthogProjL2.extendLp hX.ne_top := rfl

/-- The range of `hX.orthogProjLp` equals `X`. -/
theorem IsOrthogComplemented.range_orthogProjLp [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) :
    LinearMap.range hX.orthogProjLp.toLinearMap = X := hX.2.choose_spec.choose_spec.choose_spec.symm

@[simp] theorem IsOrthogComplemented.orthogProjLp_comp_self [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) :
    hX.orthogProjLp.comp hX.orthogProjLp = hX.orthogProjLp :=
  hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_comp_self hX.ne_top

@[simp] theorem IsOrthogComplemented.orthogProjLp_mem [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) (f : Lp ℝ p μ) :
    hX.orthogProjLp f ∈ X := by
  have hmem : hX.orthogProjLp f ∈ LinearMap.range hX.orthogProjLp.toLinearMap := ⟨f, rfl⟩
  rwa [hX.range_orthogProjLp] at hmem

@[simp] theorem IsOrthogComplemented.orthogProjLp_apply_of_mem [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) {x : Lp ℝ p μ} (hx : x ∈ X) :
    hX.orthogProjLp x = x := by
  rw [← hX.range_orthogProjLp] at hx; rcases hx with ⟨y, rfl⟩
  exact DFunLike.congr_fun hX.orthogProjLp_comp_self y

/-- Operator norm bound `‖P_X‖ ≤ C` for `hX : IsOrthogComplemented p C X`. -/
theorem IsOrthogComplemented.norm_orthogProjLp_le [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) : ‖hX.orthogProjLp‖ ≤ C :=
  hX.isLpBoundedOrthogProj_orthogProjL2.norm_extendLp_le hX.ne_top

/-- Uniqueness of `orthogProjL2` across two `IsOrthogComplemented` witnesses for `X`. -/
theorem IsOrthogComplemented.orthogProjL2_eq_of_eq [Fact (1 ≤ p)]
    {C₁ C₂ : ℝ} {X : Submodule ℝ (Lp ℝ p μ)}
    (hX₁ : IsOrthogComplemented p C₁ X) (hX₂ : IsOrthogComplemented p C₂ X) :
    hX₁.orthogProjL2 = hX₂.orthogProjL2 :=
  IsOrthogComplemented.proj_unique hX₁.ne_top hX₁.isLpBoundedOrthogProj_orthogProjL2
    hX₂.isLpBoundedOrthogProj_orthogProjL2
    (hX₁.range_orthogProjLp.trans hX₂.range_orthogProjLp.symm)

/-- Uniqueness of `orthogProjLp` across two `IsOrthogComplemented` witnesses for `X`. -/
theorem IsOrthogComplemented.orthogProjLp_eq_of_eq [Fact (1 ≤ p)]
    {C₁ C₂ : ℝ} {X : Submodule ℝ (Lp ℝ p μ)}
    (hX₁ : IsOrthogComplemented p C₁ X) (hX₂ : IsOrthogComplemented p C₂ X) :
    hX₁.orthogProjLp = hX₂.orthogProjLp := by
  have hP := hX₁.orthogProjL2_eq_of_eq hX₂
  refine ContinuousLinearMap.strongTypeExtension_unique_of_ae hX₂.orthogProjL2
    ⟨C₂, hX₂.isLpBoundedOrthogProj_orthogProjL2.2.1.le⟩
    hX₂.isLpBoundedOrthogProj_orthogProjL2.strongTypeBound hX₂.ne_top hX₁.orthogProjLp fun f hf ↦ ?_
  rw [← hP]; exact hX₁.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hX₁.ne_top f hf

/-- Any `p`-`D`-bounded orthogonal projection with `Lᵖ` range `X` induces `hX.orthogProjLp`. -/
theorem IsOrthogComplemented.orthogProjLp_eq_extendLp [Fact (1 ≤ p)]
    {C D : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X)
    {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p D P)
    (hrange : LinearMap.range (hP.extendLp hX.ne_top).toLinearMap = X) :
    hX.orthogProjLp = hP.extendLp hX.ne_top := by
  have hPeq := IsOrthogComplemented.proj_unique hX.ne_top
    hX.isLpBoundedOrthogProj_orthogProjL2 hP (hX.range_orthogProjLp.trans hrange.symm)
  refine ContinuousLinearMap.strongTypeExtension_unique_of_ae P ⟨D, hP.2.1.le⟩ hP.strongTypeBound
    hX.ne_top hX.orthogProjLp fun f hf ↦ ?_
  rw [← hPeq]; exact hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hX.ne_top f hf

/-- If `Y ≤ X` are orthogonally complemented subspaces of `Lᵖ(μ)`, then `P_Y ∘ P_X = P_Y`. -/
theorem IsOrthogComplemented.orthogProjLp_comp_of_le [Fact (1 ≤ p)]
    {C D : ℝ} {X Y : Submodule ℝ (Lp ℝ p μ)}
    (hX : IsOrthogComplemented p C X) (hY : IsOrthogComplemented p D Y) (hle : Y ≤ X) :
    hY.orthogProjLp.comp hX.orthogProjLp = hY.orthogProjLp := by
  have hL2 : hY.orthogProjL2.comp hX.orthogProjL2 = hY.orthogProjL2 := by
    have hsub : hY.orthogProjL2.range ≤ hX.orthogProjL2.range :=
      range_L2_le_of_range_extendLp_le hY.ne_top hY.isLpBoundedOrthogProj_orthogProjL2
        hX.isLpBoundedOrthogProj_orthogProjL2
        (by rw [← hY.orthogProjLp_def, hY.range_orthogProjLp, ← hX.orthogProjLp_def,
          hX.range_orthogProjLp]; exact hle)
    obtain ⟨_, hXe⟩ := isStarProjection_iff_eq_starProjection_range.mp
      hX.isLpBoundedOrthogProj_orthogProjL2.1.isStarProjection
    obtain ⟨_, hYe⟩ := isStarProjection_iff_eq_starProjection_range.mp
      hY.isLpBoundedOrthogProj_orthogProjL2.1.isStarProjection
    rw [hXe, hYe]; exact Submodule.starProjection_comp_starProjection_of_le hsub
  refine ContinuousLinearMap.strongTypeExtension_unique_of_ae hY.orthogProjL2
    ⟨D, hY.isLpBoundedOrthogProj_orthogProjL2.2.1.le⟩
    hY.isLpBoundedOrthogProj_orthogProjL2.strongTypeBound hY.ne_top
    (hY.orthogProjLp.comp hX.orthogProjLp) fun f hf ↦ ?_
  have hXf := ContinuousLinearMap.memLp_apply_of_eLpNorm_le hX.orthogProjL2
    ⟨C, hX.isLpBoundedOrthogProj_orthogProjL2.2.1.le⟩
    hX.isLpBoundedOrthogProj_orthogProjL2.strongTypeBound f hf
  have h1 : hX.orthogProjLp (hf.toLp f) = hXf.toLp (hX.orthogProjL2 f) :=
    Lp.ext ((hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hX.ne_top f hf).trans
      hXf.coeFn_toLp.symm)
  rw [ContinuousLinearMap.comp_apply, h1]
  have h2 := hY.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hY.ne_top _ hXf
  have hL2f : hY.orthogProjL2 (hX.orthogProjL2 f) = hY.orthogProjL2 f := DFunLike.congr_fun hL2 f
  rwa [hL2f] at h2

/-- **Intersection under commuting `L²` orthogonal projections**: if `X` is `C`-orthogonally
complemented, `Y` is `D`-orthogonally complemented, and their `L²` orthogonal projections commute,
then `X ⊓ Y` is `(C * D)`-orthogonally complemented with `Lᵖ` projection `P_X ∘ P_Y`. -/
theorem IsOrthogComplemented.inf_of_comm [Fact (1 ≤ p)]
    {C D : ℝ} {X Y : Submodule ℝ (Lp ℝ p μ)}
    (hX : IsOrthogComplemented p C X) (hY : IsOrthogComplemented p D Y)
    (hcomm : hX.orthogProjL2.comp hY.orthogProjL2 = hY.orthogProjL2.comp hX.orthogProjL2) :
    ∃ hXY : IsOrthogComplemented p (C * D) (X ⊓ Y),
      hXY.orthogProjLp = hX.orthogProjLp.comp hY.orthogProjLp := by
  have hp : p ≠ ∞ := hX.ne_top
  let hPQ := hX.isLpBoundedOrthogProj_orthogProjL2.comp_of_comm
    hY.isLpBoundedOrthogProj_orthogProjL2 hcomm
  have hext₁ := hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_comp_of_comm
    hY.isLpBoundedOrthogProj_orthogProjL2 hcomm hp
  have hcomm_Lp : hX.orthogProjLp.comp hY.orthogProjLp = hY.orthogProjLp.comp hX.orthogProjLp := by
    let hQP := hY.isLpBoundedOrthogProj_orthogProjL2.comp_of_comm
      hX.isLpBoundedOrthogProj_orthogProjL2 hcomm.symm
    have hext₂ := hY.isLpBoundedOrthogProj_orthogProjL2.extendLp_comp_of_comm
      hX.isLpBoundedOrthogProj_orthogProjL2 hcomm.symm hp
    refine hext₁.symm.trans ((ContinuousLinearMap.strongTypeExtension_unique_of_ae _
      ⟨D * C, hQP.2.1.le⟩ hQP.strongTypeBound hp (hPQ.extendLp hp) fun f hf ↦ ?_).trans hext₂)
    simpa only [hcomm] using hPQ.extendLp_apply_of_memLp hp f hf
  have hrange : X ⊓ Y = LinearMap.range (hPQ.extendLp hp).toLinearMap := by
    rw [hext₁]; ext z; refine ⟨fun ⟨hzX, hzY⟩ ↦ ⟨z, ?_⟩, ?_⟩
    · change hX.orthogProjLp (hY.orthogProjLp z) = z
      rw [hY.orthogProjLp_apply_of_mem hzY, hX.orthogProjLp_apply_of_mem hzX]
    · rintro ⟨f, rfl⟩; refine ⟨hX.orthogProjLp_mem (hY.orthogProjLp f), ?_⟩
      change (hX.orthogProjLp.comp hY.orthogProjLp) f ∈ Y
      rw [hcomm_Lp]; exact hY.orthogProjLp_mem (hX.orthogProjLp f)
  have hXY : IsOrthogComplemented p (C * D) (X ⊓ Y) :=
    ⟨hrange ▸ isClosed_range_of_idempotent _ (hPQ.extendLp_comp_self hp),
      hp, hX.orthogProjL2.comp hY.orthogProjL2, hPQ, hrange⟩
  exact ⟨hXY, (hXY.orthogProjLp_eq_extendLp (P := hX.orthogProjL2.comp hY.orthogProjL2)
    hPQ hrange.symm).trans hext₁⟩

private lemma starProjection_lpMeas_ae_eq_condExp {α : Type*} [m0 : MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (B : {m : MeasurableSpace α // m ≤ m0}) (f : Lp ℝ 2 ν) :
    let _ : Fact (B.1 ≤ m0) := ⟨B.2⟩
    (((lpMeas ℝ ℝ B.1 2 ν).starProjection f : Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν] ν[f | B.1] := by
  intro _; rw [Submodule.starProjection_apply]
  have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) B.2
  rw [Lp.toLp_coeFn f (Lp.memLp f), condExpL2] at h; exact h

private lemma isLpBoundedOrthogProj_starProjection_lpMeas {α : Type*} [m0 : MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (B : {m : MeasurableSpace α // m ≤ m0})
    {r : ℝ≥0∞} [Fact (1 ≤ r)] :
    let _ : Fact (B.1 ≤ m0) := ⟨B.2⟩
    IsLpBoundedOrthogProj r 1 (lpMeas ℝ ℝ B.1 2 ν).starProjection := by
  intro _
  exact ⟨⟨(lpMeas ℝ ℝ B.1 2 ν).isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩,
    zero_lt_one, fun f _ ↦ by
      rw [ENNReal.ofReal_one, one_mul, eLpNorm_congr_ae (starProjection_lpMeas_ae_eq_condExp B f)]
      exact eLpNorm_condExp_le_eLpNorm (m := B.1) (f : α → ℝ) Fact.out⟩

private lemma conjugate_orthogProj_of_sigma_iso [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {B : {m : MeasurableSpace Ω // m ≤ mΩ}}
    {B' : {m : MeasurableSpace Ω' // m ≤ mΩ'}}
    (j : lpMeas ℝ ℝ B.1 p μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ B'.1 p μ')
    (j₂ : lpMeas ℝ ℝ B.1 2 μ ≃ₗᵢ[ℝ] lpMeas ℝ ℝ B'.1 2 μ')
    (hj₂_id : ∀ f : lpMeas ℝ ℝ B.1 2 μ,
      ProbabilityTheory.IdentDistrib (f.1 : Ω → ℝ) ((j₂ f).1 : Ω' → ℝ) μ μ')
    (hj_agree : ∀ (f : lpMeas ℝ ℝ B.1 p μ) (g : lpMeas ℝ ℝ B.1 2 μ),
      (f.1 : Ω → ℝ) =ᵐ[μ] (g.1 : Ω → ℝ) → ((j f).1 : Ω' → ℝ) =ᵐ[μ'] ((j₂ g).1 : Ω' → ℝ))
    {Z : Submodule ℝ (Lp ℝ p μ)} {Z' : Submodule ℝ (Lp ℝ p μ')}
    (hZ : IsOrthogComplemented p C Z) (hZle : Z ≤ lpMeas ℝ ℝ B.1 p μ)
    (hZ'_iff : ∀ y : Lp ℝ p μ', y ∈ Z' ↔ ∃ z : Z, (j ⟨z.1, hZle z.2⟩).1 = y) :
    ∃ hZ' : IsOrthogComplemented p C Z',
      ∀ f : lpMeas ℝ ℝ B.1 p μ,
        hZ'.orthogProjLp (j f).1 = (j ⟨hZ.orthogProjLp f.1, hZle (hZ.orthogProjLp_mem f.1)⟩).1 := by
  have hp : p ≠ ∞ := hZ.ne_top
  have : Fact (B.1 ≤ mΩ) := ⟨B.2⟩; have : Fact (B'.1 ≤ mΩ') := ⟨B'.2⟩
  let P := hZ.orthogProjL2; have hP := hZ.isLpBoundedOrthogProj_orthogProjL2
  have hP_le : P.range ≤ lpMeas ℝ ℝ B.1 2 μ := by
    have hcl : IsClosed (lpMeas ℝ ℝ B.1 2 μ : Set (Lp ℝ 2 μ)) :=
      (isComplete_aestronglyMeasurable B.2).isClosed
    rintro _ ⟨f, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (show f ∈ closure {g : Lp ℝ 2 μ | MemLp (g : Ω → ℝ) p μ} by
        rw [(dense_memLp_in_L2 μ p).closure_eq]; trivial)
    refine hcl.mem_of_tendsto ((P.continuous.tendsto f).comp hu_lim)
      (Eventually.of_forall fun n ↦ ?_)
    have hPu := ContinuousLinearMap.memLp_apply_of_eLpNorm_le P ⟨C, hP.2.1.le⟩ hP.strongTypeBound
      (u n) (hu_mem n)
    have hmemZ : hPu.toLp (P (u n)) ∈ Z := hZ.range_orthogProjLp ▸
      ⟨(hu_mem n).toLp (u n), Lp.ext
        ((hP.extendLp_apply_of_memLp hp (u n) (hu_mem n)).trans hPu.coeFn_toLp.symm)⟩
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp (hZle hmemZ)).congr hPu.coeFn_toLp)
  let EB := (lpMeas ℝ ℝ B.1 2 μ).orthogonalProjectionOnto
  let EB' := (lpMeas ℝ ℝ B'.1 2 μ').orthogonalProjectionOnto
  let Q : Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ' :=
    (lpMeas ℝ ℝ B'.1 2 μ').subtypeL.comp (j₂.toLinearIsometry.toContinuousLinearMap.comp (EB.comp
      (P.comp ((lpMeas ℝ ℝ B.1 2 μ).subtypeL.comp
        (j₂.symm.toLinearIsometry.toContinuousLinearMap.comp EB')))))
  have hEB_P : ∀ f : Lp ℝ 2 μ, (EB (P f) : Lp ℝ 2 μ) = P f := fun f ↦
    Submodule.starProjection_eq_self_iff.mpr (hP_le ⟨f, rfl⟩)
  have hQ_orth : IsOrthogProj Q := by
    refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_⟩
    · ext1 g
      change (j₂ (EB (P (j₂.symm (EB' (j₂ (EB (P (j₂.symm (EB' g))))))))) : Lp ℝ 2 μ') =
        (j₂ (EB (P (j₂.symm (EB' g)))) : Lp ℝ 2 μ')
      have h1 : EB' ((j₂ (EB (P (j₂.symm (EB' g)))) : lpMeas ℝ ℝ B'.1 2 μ') : Lp ℝ 2 μ') =
          j₂ (EB (P (j₂.symm (EB' g)))) :=
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (j₂ _).2)
      rw [h1, LinearIsometryEquiv.symm_apply_apply]
      have h2 := hEB_P (j₂.symm (EB' g))
      have h3 : P (P (j₂.symm (EB' g))) = P (j₂.symm (EB' g)) := DFunLike.congr_fun hP.1.1 _
      simp only [h2, h3]
    · change ⟪(j₂ (EB (P (j₂.symm (EB' f)))) : Lp ℝ 2 μ'), g⟫_ℝ =
        ⟪f, (j₂ (EB (P (j₂.symm (EB' g)))) : Lp ℝ 2 μ')⟫_ℝ
      rw [(Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ g).symm,
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ f).symm,
        ← j₂.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
        ← j₂.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
      change ⟪EB (P (j₂.symm (EB' f))), j₂.symm (EB' g)⟫_ℝ =
        ⟪j₂.symm (EB' f), EB (P (j₂.symm (EB' g)))⟫_ℝ
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := lpMeas ℝ ℝ B.1 2 μ),
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := lpMeas ℝ ℝ B.1 2 μ)]
      exact hP.1.inner_eq _ _
  have hQ_bdd : IsLpBoundedOrthogProj p C Q := by
    refine ⟨hQ_orth, hP.2.1, fun g hg ↦ ?_⟩
    have hEB'g_ae : ((EB' g : Lp ℝ 2 μ') : Ω' → ℝ) =ᵐ[μ'] μ'[g | B'.1] :=
      starProjection_lpMeas_ae_eq_condExp B' g
    have hEB'g_p : MemLp ((EB' g : Lp ℝ 2 μ') : Ω' → ℝ) p μ' :=
      (hg.condExp Fact.out).ae_eq hEB'g_ae.symm
    have hEB'g_norm : eLpNorm ((EB' g : Lp ℝ 2 μ') : Ω' → ℝ) p μ' ≤ eLpNorm (g : Ω' → ℝ) p μ' := by
      rw [eLpNorm_congr_ae hEB'g_ae]
      exact eLpNorm_condExp_le_eLpNorm (m := B'.1) (g : Ω' → ℝ) Fact.out
    let fB : lpMeas ℝ ℝ B.1 2 μ := j₂.symm (EB' g)
    have hfB_id : ProbabilityTheory.IdentDistrib (fB.1 : Ω → ℝ) ((EB' g).1 : Ω' → ℝ) μ μ' := by
      simpa [fB] using hj₂_id (j₂.symm (EB' g))
    calc eLpNorm (Q g : Ω' → ℝ) p μ'
        = eLpNorm (P fB.1 : Ω → ℝ) p μ := by
          rw [← hEB_P fB.1]; exact ((hj₂_id (EB (P fB.1))).eLpNorm_eq p).symm
      _ ≤ ENNReal.ofReal C * eLpNorm ((EB' g).1 : Ω' → ℝ) p μ' := by
          rw [← hfB_id.eLpNorm_eq p]; exact hP.2.2 fB.1 (hfB_id.symm.memLp_snd hEB'g_p)
      _ ≤ ENNReal.ofReal C * eLpNorm (g : Ω' → ℝ) p μ' := by gcongr
  let Ep' : Lp ℝ p μ' →L[ℝ] Lp ℝ p μ' := condExpLpCLM ℝ p B'.1 μ'
  let Ep'Onto : Lp ℝ p μ' →L[ℝ] lpMeas ℝ ℝ B'.1 p μ' := LinearMap.mkContinuous
    ({ toFun := fun g ↦ ⟨Ep' g, mem_lpMeas_iff_aestronglyMeasurable.mpr
        (aestronglyMeasurable_condExpLpCLM g)⟩
       map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add Ep' g₁ g₂)
       map_smul' := fun c g ↦ Subtype.ext (map_smul Ep' c g) } : Lp ℝ p μ' →ₗ[ℝ] _)
    1 (fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (Ep'.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) norm_condExpLpCLM_le))
  let PzB : lpMeas ℝ ℝ B.1 p μ →L[ℝ] lpMeas ℝ ℝ B.1 p μ := LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨hZ.orthogProjLp f.1, hZle (hZ.orthogProjLp_mem f.1)⟩
       map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add hZ.orthogProjLp f₁.1 f₂.1)
       map_smul' := fun c f ↦ Subtype.ext (map_smul hZ.orthogProjLp c f.1) } :
      lpMeas ℝ ℝ B.1 p μ →ₗ[ℝ] lpMeas ℝ ℝ B.1 p μ)
    C (fun f ↦ (hZ.orthogProjLp.le_opNorm f.1).trans
      (mul_le_mul_of_nonneg_right hZ.norm_orthogProjLp_le (norm_nonneg f.1)))
  let Qp : Lp ℝ p μ' →L[ℝ] Lp ℝ p μ' :=
    (lpMeas ℝ ℝ B'.1 p μ').subtypeL.comp (j.toLinearIsometry.toContinuousLinearMap.comp
      (PzB.comp (j.symm.toLinearIsometry.toContinuousLinearMap.comp Ep'Onto)))
  have hQp_eq : Qp = hQ_bdd.extendLp hp := by
    refine ContinuousLinearMap.strongTypeExtension_unique_of_ae Q ⟨C, hQ_bdd.2.1.le⟩
      hQ_bdd.strongTypeBound hp Qp fun g hg ↦ ?_
    have hEp'g : (Ep' (hg.toLp g) : Ω' → ℝ) =ᵐ[μ'] ((EB' g : Lp ℝ 2 μ') : Ω' → ℝ) :=
      ((coeFn_condExpLpCLM _).trans (condExp_congr_ae hg.coeFn_toLp)).trans
        (starProjection_lpMeas_ae_eq_condExp B' g).symm
    let u_p : lpMeas ℝ ℝ B.1 p μ := j.symm (Ep'Onto (hg.toLp g))
    let u_2 : lpMeas ℝ ℝ B.1 2 μ := j₂.symm (EB' g)
    have hu2_p : MemLp (u_2.1 : Ω → ℝ) p μ :=
      (show ProbabilityTheory.IdentDistrib (u_2.1 : Ω → ℝ) ((EB' g).1 : Ω' → ℝ) μ μ' by
        simpa [u_2] using hj₂_id u_2).symm.memLp_snd ((Lp.memLp (Ep' (hg.toLp g))).ae_eq hEp'g)
    let u_p' : lpMeas ℝ ℝ B.1 p μ :=
      ⟨hu2_p.toLp u_2.1, mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((lpMeas.aestronglyMeasurable u_2).congr hu2_p.coeFn_toLp.symm)⟩
    have hu_eq : u_p = u_p' := (j.injective (Subtype.ext (Lp.ext (by
      have h1 : ((j u_p').1 : Ω' → ℝ) =ᵐ[μ'] ((EB' g).1 : Ω' → ℝ) := by
        simpa [u_2] using hj_agree u_p' u_2 hu2_p.coeFn_toLp
      have h2 : ((j u_p).1 : Ω' → ℝ) = (Ep' (hg.toLp g) : Ω' → ℝ) := by simp [u_p, Ep'Onto]
      rw [h2]; exact h1.trans hEp'g.symm)))).symm
    have hP_ae : ((hZ.orthogProjLp u_p.1 : Lp ℝ p μ) : Ω → ℝ) =ᵐ[μ] ((EB (P u_2.1)).1 : Ω → ℝ) := by
      rw [hu_eq, hEB_P u_2.1]; exact hP.extendLp_apply_of_memLp hp u_2.1 hu2_p
    exact hj_agree ⟨hZ.orthogProjLp u_p.1, hZle (hZ.orthogProjLp_mem u_p.1)⟩ (EB (P u_2.1)) hP_ae
  have hrange : Z' = LinearMap.range (hQ_bdd.extendLp hp).toLinearMap := by
    rw [← hQp_eq]; ext y; rw [hZ'_iff]; refine ⟨?_, fun ⟨g, hg⟩ ↦
      hg ▸ ⟨⟨hZ.orthogProjLp (j.symm (Ep'Onto g)).1, hZ.orthogProjLp_mem _⟩, rfl⟩⟩
    rintro ⟨z, rfl⟩; refine ⟨(j ⟨z.1, hZle z.2⟩).1, ?_⟩
    have hEj : Ep'Onto (j ⟨z.1, hZle z.2⟩).1 = j ⟨z.1, hZle z.2⟩ := Subtype.ext
      (condExpLpCLM_of_aestronglyMeasurable' B'.2
        (mem_lpMeas_iff_aestronglyMeasurable.mp (j ⟨z.1, hZle z.2⟩).2))
    change (j (PzB (j.symm (Ep'Onto (j ⟨z.1, hZle z.2⟩).1)))).1 = _
    rw [hEj, LinearIsometryEquiv.symm_apply_apply]
    exact congrArg (fun u ↦ (j u).1) (Subtype.ext (hZ.orthogProjLp_apply_of_mem z.2))
  have hZ' : IsOrthogComplemented p C Z' :=
    ⟨hrange ▸ isClosed_range_of_idempotent _ (hQ_bdd.extendLp_comp_self hp), hp, Q, hQ_bdd, hrange⟩
  refine ⟨hZ', fun f ↦ ?_⟩
  rw [hZ'.orthogProjLp_eq_extendLp hQ_bdd hrange.symm, ← hQp_eq]
  have hEf : Ep'Onto (j f).1 = j f := Subtype.ext
    (condExpLpCLM_of_aestronglyMeasurable' B'.2 (mem_lpMeas_iff_aestronglyMeasurable.mp (j f).2))
  change (j (PzB (j.symm (Ep'Onto (j f).1)))).1 = _
  rw [hEf, LinearIsometryEquiv.symm_apply_apply]; rfl

/-- **Transfer of orthogonal complementation across distributional isomorphisms**: every
distributional copy `Y ≤ Lp ℝ p μ'` of a `C`-orthogonally complemented subspace `X ≤ Lp ℝ p μ`
is `C`-orthogonally complemented. -/
theorem IsOrthogComplemented.of_distributionalIso [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (hX : IsOrthogComplemented p C X) (e : DistributionalIso p X Y) :
    IsOrthogComplemented p C Y := by
  obtain ⟨B, B', hXle, _, j, j₂, _, hj₂_id, hj_ext, hj_agree⟩ :=
    exists_distributional_extension_sigma hX.ne_top e
  exact (conjugate_orthogProj_of_sigma_iso j j₂ hj₂_id hj_agree hX hXle (fun y ↦
    ⟨fun hy ↦ ⟨e.symm ⟨y, hy⟩,
        (hj_ext _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩,
     fun ⟨x, hx⟩ ↦ hx ▸ (hj_ext x ▸ (e x).2)⟩)).1

/-- **Dual representation of `C`-orthogonally complemented subspaces**: for conjugate exponents
`1 < p, q < ∞` on a finite measure space, if `X ≤ Lp ℝ p μ` is `C`-orthogonally complemented, then
`X_q := range(P_q) ≤ Lp ℝ q μ` is `C`-orthogonally complemented and `StrongDual ℝ X` is
`C`-isomorphic to `X_q` via the integral pairing. -/
theorem IsOrthogComplemented.dualEquiv [IsFiniteMeasure μ]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq : q ≠ ∞) {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)}
    (hX : IsOrthogComplemented p C X) :
    let hPq : IsLpBoundedOrthogProj q C hX.orthogProjL2 :=
      hX.isLpBoundedOrthogProj_orthogProjL2.holderConjugate hq
    let Xq : Submodule ℝ (Lp ℝ q μ) := LinearMap.range (hPq.extendLp hq).toLinearMap
    IsOrthogComplemented q C Xq ∧
      ∃ Φ : Xq ≃L[ℝ] StrongDual ℝ X,
        (∀ (g : Xq) (x : X), Φ g x = ∫ ω, (g.1 : Ω → ℝ) ω * (x.1 : Ω → ℝ) ω ∂μ) ∧
        ‖(Φ : Xq →L[ℝ] StrongDual ℝ X)‖ ≤ 1 ∧
        ‖(Φ.symm : StrongDual ℝ X →L[ℝ] Xq)‖ ≤ C := by
  intro hPq Xq
  have hXq_compl : IsOrthogComplemented q C Xq :=
    ⟨isClosed_range_of_idempotent _ (hPq.extendLp_comp_self hq), hq, hX.orthogProjL2, hPq, rfl⟩
  let D : Lp ℝ q μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ) := Lp.dualEquiv ℝ μ q p hp1 hp
  have hpair : ∀ (g : Lp ℝ q μ) (f : Lp ℝ p μ),
      D (hPq.extendLp hq g) f = D g (hX.orthogProjLp f) := by
    have hdense : ∀ (g : lpTwoSubmodule (E := ℝ) (p := q) (μ := μ))
        (f : lpTwoSubmodule (E := ℝ) (p := p) (μ := μ)),
        D (hPq.extendLp hq g.1) f.1 = D g.1 (hX.orthogProjLp f.1) := fun g f ↦ by
      change Lp.dualEquiv ℝ μ q p hp1 hp (hPq.extendLp hq g.1) f.1 =
        Lp.dualEquiv ℝ μ q p hp1 hp g.1 (hX.orthogProjLp f.1)
      rw [Lp.dualEquiv_apply, Lp.dualEquiv_apply]
      have hgp := (Lp.memLp g.1).ae_eq (lpTwoSubmodule.toL2_ae g).symm
      have hfp := (Lp.memLp f.1).ae_eq (lpTwoSubmodule.toL2_ae f).symm
      have hLg : (hPq.extendLp hq g.1 : Ω → ℝ) =ᵐ[μ] hX.orthogProjL2 (lpTwoSubmodule.toL2 g) :=
        (Lp.ext (hgp.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae g))) ▸
          hPq.extendLp_apply_of_memLp hq (lpTwoSubmodule.toL2 g) hgp
      have hRf : (hX.orthogProjLp f.1 : Ω → ℝ) =ᵐ[μ] hX.orthogProjL2 (lpTwoSubmodule.toL2 f) :=
        (Lp.ext (hfp.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae f))) ▸
          hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hX.ne_top
            (lpTwoSubmodule.toL2 f) hfp
      have hintL : ∫ ω, (hPq.extendLp hq g.1 : Ω → ℝ) ω * (f.1 : Ω → ℝ) ω ∂μ =
          ⟪hX.orthogProjL2 (lpTwoSubmodule.toL2 g), lpTwoSubmodule.toL2 f⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hLg, lpTwoSubmodule.toL2_ae f] with ω h1 h2; simp [h1, h2, mul_comm]
      have hintR : ∫ ω, (g.1 : Ω → ℝ) ω * (hX.orthogProjLp f.1 : Ω → ℝ) ω ∂μ =
          ⟪lpTwoSubmodule.toL2 g, hX.orthogProjL2 (lpTwoSubmodule.toL2 f)⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [lpTwoSubmodule.toL2_ae g, hRf] with ω h1 h2; simp [h1, h2, mul_comm]
      rw [hintL, hintR, hX.isLpBoundedOrthogProj_orthogProjL2.1.inner_eq]
    have hstep1 : ∀ (g : lpTwoSubmodule (E := ℝ) (p := q) (μ := μ)) (f : Lp ℝ p μ),
        D (hPq.extendLp hq g.1) f = D g.1 (hX.orthogProjLp f) := fun g f ↦ by
      have hf_cl : f ∈ closure (lpTwoSubmodule (E := ℝ) (p := p) (μ := μ) : Set _) := by
        rw [(dense_lpTwoSubmodule (E := ℝ) hp).closure_eq]; exact Set.mem_univ f
      exact (isClosed_eq (D (hPq.extendLp hq g.1)).continuous
        ((D g.1).continuous.comp hX.orthogProjLp.continuous)).closure_subset_iff.mpr
        (fun x hx ↦ hdense g ⟨x, hx⟩) hf_cl
    intro g f
    have hg_cl : g ∈ closure (lpTwoSubmodule (E := ℝ) (p := q) (μ := μ) : Set _) := by
      rw [(dense_lpTwoSubmodule (E := ℝ) hq).closure_eq]; exact Set.mem_univ g
    have hcl : IsClosed {v : Lp ℝ q μ | D (hPq.extendLp hq v) f = D v (hX.orthogProjLp f)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact hcl.closure_subset_iff.mpr (fun x hx ↦ hstep1 ⟨x, hx⟩ f) hg_cl
  let F : Xq →L[ℝ] StrongDual ℝ X :=
    ((ContinuousLinearMap.compL ℝ X (Lp ℝ p μ) ℝ).flip X.subtypeL).comp
      (D.toLinearIsometry.toContinuousLinearMap.comp Xq.subtypeL)
  let PxOnto : Lp ℝ p μ →L[ℝ] X := LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨hX.orthogProjLp f, hX.orthogProjLp_mem f⟩
       map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add hX.orthogProjLp f₁ f₂)
       map_smul' := fun c f ↦ Subtype.ext (map_smul hX.orthogProjLp c f) } : Lp ℝ p μ →ₗ[ℝ] X)
    C (fun f ↦ (hX.orthogProjLp.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hX.norm_orthogProjLp_le (norm_nonneg f)))
  let Glin : StrongDual ℝ X →ₗ[ℝ] Xq :=
    { toFun := fun φ ↦ ⟨hPq.extendLp hq (D.symm (φ.comp PxOnto)), ⟨_, rfl⟩⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (by simp [ContinuousLinearMap.add_comp, map_add])
      map_smul' := fun c φ ↦ Subtype.ext (by simp [ContinuousLinearMap.smul_comp, map_smul]) }
  have hGbdd : ∀ φ : StrongDual ℝ X, ‖Glin φ‖ ≤ C * ‖φ‖ := fun φ ↦ by
    change ‖hPq.extendLp hq (D.symm (φ.comp PxOnto))‖ ≤ C * ‖φ‖
    have hfix : hPq.extendLp hq (D.symm (φ.comp PxOnto)) = D.symm (φ.comp PxOnto) := by
      apply D.injective; ext1 f; rw [hpair, LinearIsometryEquiv.apply_symm_apply]
      exact congrArg φ (Subtype.ext (DFunLike.congr_fun hX.orthogProjLp_comp_self f))
    rw [hfix, D.symm.norm_map, mul_comm C]
    exact (ContinuousLinearMap.opNorm_comp_le φ PxOnto).trans (mul_le_mul_of_nonneg_left
      (LinearMap.mkContinuous_norm_le _ hX.isLpBoundedOrthogProj_orthogProjL2.2.1.le _)
      (norm_nonneg φ))
  let G : StrongDual ℝ X →L[ℝ] Xq := LinearMap.mkContinuous Glin C hGbdd
  have hGF : ∀ g : Xq, G (F g) = g := fun g ↦ by
    ext1; apply D.injective; ext1 f
    change D (hPq.extendLp hq (D.symm ((F g).comp PxOnto))) f = D g.1 f
    rw [hpair, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
    change D g.1 (hX.orthogProjLp (hX.orthogProjLp f)) = D g.1 f
    rw [← ContinuousLinearMap.comp_apply hX.orthogProjLp, hX.orthogProjLp_comp_self, ← hpair]
    rcases g.2 with ⟨z, hz⟩; have hz' : hPq.extendLp hq z = g.1 := hz
    rw [← hz', ← ContinuousLinearMap.comp_apply, hPq.extendLp_comp_self hq]
  have hFG : ∀ φ : StrongDual ℝ X, F (G φ) = φ := fun φ ↦ by
    ext1 x; change D (hPq.extendLp hq (D.symm (φ.comp PxOnto))) x.1 = φ x
    rw [hpair, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
    congr 1; apply Subtype.ext; change hX.orthogProjLp (hX.orthogProjLp x.1) = x.1
    rw [← ContinuousLinearMap.comp_apply, hX.orthogProjLp_comp_self,
      hX.orthogProjLp_apply_of_mem x.2]
  let Φ : Xq ≃L[ℝ] StrongDual ℝ X :=
    { toLinearMap := F.toLinearMap, invFun := G, left_inv := hGF, right_inv := hFG,
      continuous_toFun := F.continuous, continuous_invFun := G.continuous }
  refine ⟨hXq_compl, Φ, fun g x ↦ ?_, ?_, ?_⟩
  · change Lp.dualEquiv ℝ μ q p hp1 hp g.1 x.1 = _; exact Lp.dualEquiv_apply hp1 hp g.1 x.1
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ ?_
    change ‖D g.1 x.1‖ ≤ ‖g.1‖ * ‖x.1‖; simpa only [D.norm_map] using (D g.1).le_opNorm x.1
  · change ‖G‖ ≤ C
    exact LinearMap.mkContinuous_norm_le Glin hX.isLpBoundedOrthogProj_orthogProjL2.2.1.le hGbdd

/-- **Intertwining identity for composed distributional embeddings**: if `j₁ : Y → X` and
`j₂ : Z → Y` are distributional embeddings with `Y` and `Z` orthogonally complemented, then
`(j₁ ∘ j₂)⁻¹ ∘ P_{(j₁ ∘ j₂)(Z)}|_X = j₂⁻¹ ∘ P_{j₂(Z)}|_Y ∘ j₁⁻¹ ∘ P_{j₁(Y)}|_X`. -/
theorem orthogProjLp_distributionalEmbedding_comp {Ω'' : Type*} [MeasurableSpace Ω'']
    {μ'' : Measure Ω''} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure μ'']
    [Fact (1 ≤ p)] {C D : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')} {Z : Submodule ℝ (Lp ℝ p μ'')}
    (hY : IsOrthogComplemented p C Y) (hZ : IsOrthogComplemented p D Z)
    (j₁ : DistributionalEmbedding p Y X) (j₂ : DistributionalEmbedding p Z Y) (x : X) :
    let hY1 : IsOrthogComplemented p C j₁.range := hY.of_distributionalIso j₁.isoRange
    let hZ2 : IsOrthogComplemented p D j₂.range := hZ.of_distributionalIso j₂.isoRange
    let hZ12 : IsOrthogComplemented p D (j₁.comp j₂).range :=
      hZ.of_distributionalIso (j₁.comp j₂).isoRange
    (j₁.comp j₂).symmRange ⟨hZ12.orthogProjLp x.1, hZ12.orthogProjLp_mem x.1⟩ =
      j₂.symmRange ⟨hZ2.orthogProjLp
        (j₁.symmRange ⟨hY1.orthogProjLp x.1, hY1.orthogProjLp_mem x.1⟩).1,
        hZ2.orthogProjLp_mem _⟩ := by
  intro hY1 hZ2 hZ12
  have hinter : ∀ y : Y,
      (j₁ ⟨hZ2.orthogProjLp y.1, j₂.range_le (hZ2.orthogProjLp_mem y.1)⟩).1 =
        hZ12.orthogProjLp (j₁ y).1 := by
    obtain ⟨BY, BX, hYle, _, Jp, J2, _, hJ2_id, hJ_ext, hJ_agree⟩ :=
      exists_distributional_extension_sigma hY.ne_top j₁.isoRange
    obtain ⟨hZ12', hconj⟩ := conjugate_orthogProj_of_sigma_iso (Z' := (j₁.comp j₂).range) Jp J2
      hJ2_id hJ_agree hZ2 (j₂.range_le.trans hYle) (fun w ↦
        ⟨fun hw ↦ by
          rw [DistributionalEmbedding.mem_range] at hw; rcases hw with ⟨z, hz⟩
          exact ⟨⟨(j₂ z).1, j₂.mem_range.mpr ⟨z, rfl⟩⟩,
            by simpa only [DistributionalEmbedding.isoRange_apply] using (hJ_ext (j₂ z)).trans hz⟩,
         fun ⟨⟨_, hu⟩, hw⟩ ↦ by
          rw [DistributionalEmbedding.mem_range] at hu ⊢; rcases hu with ⟨z, rfl⟩
          exact ⟨z, by simpa only [DistributionalEmbedding.isoRange_apply,
            DistributionalEmbedding.comp_apply] using (hJ_ext (j₂ z)).symm.trans hw⟩⟩)
    intro y
    have h1 := hconj ⟨y.1, hYle y.2⟩
    rw [hZ12'.orthogProjLp_eq_of_eq hZ12, hJ_ext y] at h1
    exact (hJ_ext ⟨hZ2.orthogProjLp y.1, j₂.range_le (hZ2.orthogProjLp_mem y.1)⟩).symm.trans h1.symm
  have hcomp_proj : hZ12.orthogProjLp x.1 = hZ12.orthogProjLp (hY1.orthogProjLp x.1) :=
    (DFunLike.congr_fun (hY1.orthogProjLp_comp_of_le hZ12 (j₁.range_comp_le j₂)) x.1).symm
  let y : Y := j₁.symmRange ⟨hY1.orthogProjLp x.1, hY1.orthogProjLp_mem x.1⟩
  have hL : hZ12.orthogProjLp x.1 =
      (j₁ ⟨hZ2.orthogProjLp y.1, j₂.range_le (hZ2.orthogProjLp_mem y.1)⟩).1 := by
    have hj1y : (j₁ y).1 = hY1.orthogProjLp x.1 := j₁.apply_symmRange _
    rw [hcomp_proj, ← hj1y, hinter y]
  let z : Z := j₂.symmRange ⟨hZ2.orthogProjLp y.1, hZ2.orthogProjLp_mem y.1⟩
  have hL' : hZ12.orthogProjLp x.1 = ((j₁.comp j₂) z).1 := by
    rw [hL, DistributionalEmbedding.comp_apply]
    exact congrArg (fun u : Y ↦ (j₁ u).1) (Subtype.ext
      (j₂.apply_symmRange ⟨hZ2.orthogProjLp y.1, hZ2.orthogProjLp_mem y.1⟩).symm)
  have hsub : (⟨hZ12.orthogProjLp x.1, hZ12.orthogProjLp_mem x.1⟩ : (j₁.comp j₂).range) =
      ⟨((j₁.comp j₂) z).1, (j₁.comp j₂).mem_range.mpr ⟨z, rfl⟩⟩ := Subtype.ext hL'
  rw [hsub, (j₁.comp j₂).symmRange_apply_self z]
end OrthogComplemented
/-- Every conditional expectation subspace `lpMeas ℝ ℝ m p μ` (`m ≤ m0`, `μ` finite, `1 ≤ p < ∞`)
is `1`-orthogonally complemented, with `Lᵖ` orthogonal projection equal to `condExpLpCLM`. -/
theorem isOrthogComplemented_lpMeas {Ω : Type*} (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hm : m ≤ m0) :
    ∃ hM : IsOrthogComplemented p 1 (lpMeas ℝ ℝ m p μ),
      hM.orthogProjLp = condExpLpCLM ℝ p m μ := by
  let _ : Fact (m ≤ m0) := ⟨hm⟩
  let hP_bdd : IsLpBoundedOrthogProj p 1 (lpMeas ℝ ℝ m 2 μ).starProjection :=
    isLpBoundedOrthogProj_starProjection_lpMeas ⟨m, hm⟩
  have hExt : condExpLpCLM ℝ p m μ = hP_bdd.extendLp hp :=
    ContinuousLinearMap.strongTypeExtension_unique_of_ae _ ⟨1, zero_le_one⟩ hP_bdd.strongTypeBound
      hp (condExpLpCLM ℝ p m μ) fun f hf ↦ ((coeFn_condExpLpCLM _).trans
        (condExp_congr_ae hf.coeFn_toLp)).trans (starProjection_lpMeas_ae_eq_condExp ⟨m, hm⟩ f).symm
  have hrange : lpMeas ℝ ℝ m p μ = LinearMap.range (hP_bdd.extendLp hp).toLinearMap := by
    rw [← hExt]; ext f; exact ⟨fun hf ↦ ⟨f, condExpLpCLM_of_aestronglyMeasurable' hm
      (mem_lpMeas_iff_aestronglyMeasurable.mp hf)⟩, fun ⟨g, hg⟩ ↦
      hg ▸ mem_lpMeas_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_condExpLpCLM g)⟩
  have hM : IsOrthogComplemented p 1 (lpMeas ℝ ℝ m p μ) :=
    ⟨hrange ▸ isClosed_range_of_idempotent _ (hP_bdd.extendLp_comp_self hp), hp, _, hP_bdd, hrange⟩
  exact ⟨hM, (hM.orthogProjLp_eq_extendLp hP_bdd hrange.symm).trans hExt.symm⟩
/-! ### Section 2: Mean-Zero Subspaces and Three-Valued Norm Duality -/
section MeanZeroAndThreeValued
variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {p q : ℝ≥0∞}
/-- The closed submodule `Lᵖ_0(μ) ≤ Lp ℝ p μ` of mean-zero functions (`∫ f ∂μ = 0`) on a finite
measure space (`1 ≤ p ≤ ∞`). -/
def lpMeanZero (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure Ω) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ p μ) where
  carrier := {f : Lp ℝ p μ | ∫ ω, (f : Ω → ℝ) ω ∂μ = 0}
  zero_mem' := by
    change ∫ ω, ((0 : Lp ℝ p μ) : Ω → ℝ) ω ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_zero ℝ p μ)]; simp
  add_mem' {f g} hf hg := by
    change ∫ ω, ((f + g : Lp ℝ p μ) : Ω → ℝ) ω ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_add f g)]; simp only [Pi.add_apply]
    rw [integral_add ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out),
      hf, hg, add_zero]
  smul_mem' c {f} hf := by
    change ∫ ω, ((c • f : Lp ℝ p μ) : Ω → ℝ) ω ∂μ = 0
    rw [integral_congr_ae (Lp.coeFn_smul c f)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]; rw [hf, mul_zero]

@[simp, grind =] theorem mem_lpMeanZero [Fact (1 ≤ p)] [IsFiniteMeasure μ] {f : Lp ℝ p μ} :
    f ∈ lpMeanZero p μ ↔ ∫ ω, (f : Ω → ℝ) ω ∂μ = 0 := Iff.rfl

/-- `L²` orthogonal projection `I - 𝔼[· | ⊥]` onto the orthogonal complement of constants. -/
def meanZeroProjL2 (μ : Measure Ω) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let _ : Fact ((⊥ : MeasurableSpace Ω) ≤ mΩ) := ⟨bot_le⟩
  ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) - (lpMeas ℝ ℝ (⊥ : MeasurableSpace Ω) 2 μ).starProjection

/-- Definitional unfolding of `meanZeroProjL2`. -/
theorem meanZeroProjL2_def (μ : Measure Ω) :
    let _ : Fact ((⊥ : MeasurableSpace Ω) ≤ mΩ) := ⟨bot_le⟩
    meanZeroProjL2 μ = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) -
      (lpMeas ℝ ℝ (⊥ : MeasurableSpace Ω) 2 μ).starProjection := rfl

/-- `meanZeroProjL2 μ` is a `p`-`2`-bounded orthogonal projection (`1 ≤ p`) on any finite measure
space. -/
theorem isLpBoundedOrthogProj_meanZeroProjL2 [Fact (1 ≤ p)] [IsFiniteMeasure μ] :
    IsLpBoundedOrthogProj p 2 (meanZeroProjL2 μ) := by
  let _ : Fact ((⊥ : MeasurableSpace Ω) ≤ mΩ) := ⟨bot_le⟩
  simpa only [meanZeroProjL2_def, show (1 : ℝ) + 1 = 2 by norm_num] using
    (isLpBoundedOrthogProj_starProjection_lpMeas (ν := μ) ⟨⊥, bot_le⟩ (r := p)).id_sub

/-- On a probability space, if `P` is a `p`-`C`-bounded orthogonal projection (`1 ≤ p`) fixing `1`,
then `P` commutes with `meanZeroProjL2 μ` and `(meanZeroProjL2 μ) ∘ P` is `p`-`(2 * C)`-bounded. -/
theorem IsLpBoundedOrthogProj.meanZeroProjL2_comp [IsProbabilityMeasure μ] [Fact (1 ≤ p)]
    {C : ℝ} {P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsLpBoundedOrthogProj p C P)
    (hP1 : P ((memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))) :
    (meanZeroProjL2 μ).comp P = P.comp (meanZeroProjL2 μ) ∧
      IsLpBoundedOrthogProj p (2 * C) ((meanZeroProjL2 μ).comp P) := by
  let _ : Fact ((⊥ : MeasurableSpace Ω) ≤ mΩ) := ⟨bot_le⟩
  let oneL2 : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
  let E₀ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (lpMeas ℝ ℝ (⊥ : MeasurableSpace Ω) 2 μ).starProjection
  have hbot_smul : ∀ g : Lp ℝ 2 μ, E₀ g = (∫ ω, (g : Ω → ℝ) ω ∂μ) • oneL2 := fun g ↦ Lp.ext (by
    filter_upwards [starProjection_lpMeas_ae_eq_condExp ⟨⊥, bot_le⟩ g,
      Lp.coeFn_smul (∫ ω, (g : Ω → ℝ) ω ∂μ) oneL2,
      (memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp] with ω hω1 hω2 hω3
    change ((E₀ g : Lp ℝ 2 μ) : Ω → ℝ) ω = _
    rw [hω1, condExp_bot, hω2, Pi.smul_apply, hω3, smul_eq_mul, mul_one])
  have hinner_one : ∀ g : Lp ℝ 2 μ, ⟪g, oneL2⟫_ℝ = ∫ ω, (g : Ω → ℝ) ω ∂μ := fun g ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp] with ω hω
    change (oneL2 : Ω → ℝ) ω * (g : Ω → ℝ) ω = (g : Ω → ℝ) ω; rw [hω, one_mul]
  have hPE₀ : ∀ g : Lp ℝ 2 μ, E₀ (P g) = P (E₀ g) := fun g ↦ by
    have hint : ∫ ω, (P g : Ω → ℝ) ω ∂μ = ∫ ω, (g : Ω → ℝ) ω ∂μ := by
      rw [← hinner_one (P g), hP.1.inner_eq g oneL2, hP1, hinner_one g]
    rw [hbot_smul (P g), hbot_smul g, hint, map_smul, hP1]
  have hcomm : (meanZeroProjL2 μ).comp P = P.comp (meanZeroProjL2 μ) := by
    ext1 g; change meanZeroProjL2 μ (P g) = P (meanZeroProjL2 μ g)
    rw [meanZeroProjL2_def, sub_apply, sub_apply, map_sub, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, hPE₀ g]
  exact ⟨hcomm, (isLpBoundedOrthogProj_meanZeroProjL2 (p := p) (μ := μ)).comp_of_comm hP hcomm⟩

/-- On a probability space, `lpMeanZero p μ ≤ Lp ℝ p μ` (`1 ≤ p < ∞`) is `2`-orthogonally
complemented, with `Lᵖ` projection `I - condExpLpCLM ℝ p ⊥ μ`. -/
theorem isOrthogComplemented_lpMeanZero [IsProbabilityMeasure μ] [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ hM : IsOrthogComplemented p 2 (lpMeanZero p μ),
      hM.orthogProjLp = ContinuousLinearMap.id ℝ (Lp ℝ p μ) - condExpLpCLM ℝ p ⊥ μ ∧
      hM.orthogProjL2 = meanZeroProjL2 μ := by
  let _ : Fact ((⊥ : MeasurableSpace Ω) ≤ mΩ) := ⟨bot_le⟩
  let hE₀ : IsLpBoundedOrthogProj p 1 (lpMeas ℝ ℝ ⊥ 2 μ).starProjection :=
    isLpBoundedOrthogProj_starProjection_lpMeas ⟨⊥, bot_le⟩
  have hExtE : hE₀.extendLp hp = condExpLpCLM ℝ p ⊥ μ :=
    (ContinuousLinearMap.strongTypeExtension_unique_of_ae _ ⟨1, zero_le_one⟩ hE₀.strongTypeBound hp
      (condExpLpCLM ℝ p ⊥ μ) fun f hf ↦ ((coeFn_condExpLpCLM _).trans
        (condExp_congr_ae hf.coeFn_toLp)).trans
          (starProjection_lpMeas_ae_eq_condExp ⟨⊥, bot_le⟩ f).symm).symm
  let hQ : IsLpBoundedOrthogProj p 2 (meanZeroProjL2 μ) := isLpBoundedOrthogProj_meanZeroProjL2
  have hExtQ : hQ.extendLp hp = ContinuousLinearMap.id ℝ (Lp ℝ p μ) - condExpLpCLM ℝ p ⊥ μ :=
    (hQ.extendLp_eq_of_eq hE₀.id_sub hp).trans ((hE₀.extendLp_id_sub hp).trans (by rw [hExtE]))
  have hrange : lpMeanZero p μ = LinearMap.range (hQ.extendLp hp).toLinearMap := by
    rw [hExtQ]; ext f; rw [mem_lpMeanZero]; refine ⟨fun hf0 ↦ ⟨f, ?_⟩, ?_⟩
    · have hEf_ae : (condExpLpCLM ℝ p ⊥ μ f : Ω → ℝ) =ᵐ[μ] μ[f | ⊥] := coeFn_condExpLpCLM f
      have hEf0 : condExpLpCLM ℝ p ⊥ μ f = 0 := Lp.ext (by
        filter_upwards [hEf_ae, Lp.coeFn_zero ℝ p μ] with ω h1 h2
        rw [h1, condExp_bot, hf0, h2]; rfl)
      change f - condExpLpCLM ℝ p ⊥ μ f = f; rw [hEf0, sub_zero]
    · rintro ⟨g, rfl⟩
      change ∫ ω, ((g - condExpLpCLM ℝ p ⊥ μ g : Lp ℝ p μ) : Ω → ℝ) ω ∂μ = 0
      rw [integral_congr_ae (Lp.coeFn_sub g (condExpLpCLM ℝ p ⊥ μ g))]; simp only [Pi.sub_apply]
      rw [integral_sub ((Lp.memLp g).integrable Fact.out)
          ((Lp.memLp (condExpLpCLM ℝ p ⊥ μ g)).integrable Fact.out),
        integral_congr_ae (coeFn_condExpLpCLM g), integral_condExp bot_le, sub_self]
  have hM : IsOrthogComplemented p 2 (lpMeanZero p μ) :=
    ⟨hrange ▸ isClosed_range_of_idempotent _ (hQ.extendLp_comp_self hp), hp, _, hQ, hrange⟩
  exact ⟨hM, (hM.orthogProjLp_eq_extendLp hQ hrange.symm).trans hExtQ,
    IsOrthogComplemented.proj_unique hp hM.isLpBoundedOrthogProj_orthogProjL2 hQ
      (hM.range_orthogProjLp.trans hrange)⟩

/-- **Orthogonal complementation of the mean-zero hyperplane**: on a probability space, if
`X ≤ Lp ℝ p μ` is `C`-orthogonally complemented and contains `1`, then `X ⊓ lpMeanZero p μ` is
`(2 * C)`-orthogonally complemented. -/
theorem IsOrthogComplemented.inf_lpMeanZero [IsProbabilityMeasure μ] [Fact (1 ≤ p)]
    {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} (hX : IsOrthogComplemented p C X)
    (h1X : (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)) ∈ X) :
    ∃ hX0 : IsOrthogComplemented p (2 * C) (X ⊓ lpMeanZero p μ), hX0.orthogProjLp =
      (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - condExpLpCLM ℝ p ⊥ μ).comp hX.orthogProjLp := by
  obtain ⟨hM, hMp, hM_L2⟩ := isOrthogComplemented_lpMeanZero (μ := μ) (p := p) hX.ne_top
  let oneL2 : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
  have h1p : MemLp (oneL2 : Ω → ℝ) p μ :=
    (memLp_const (1 : ℝ)).ae_eq (memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp.symm
  have htoLp : h1p.toLp oneL2 = (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)) :=
    Lp.ext (h1p.coeFn_toLp.trans ((memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp.trans
      (memLp_const (1 : ℝ) (μ := μ) (p := p)).coeFn_toLp.symm))
  have hP1 : hX.orthogProjL2 oneL2 = oneL2 := Lp.ext (by
    have h1 := (hX.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hX.ne_top oneL2
      h1p).symm
    rw [← hX.orthogProjLp_def, htoLp, hX.orthogProjLp_apply_of_mem h1X] at h1
    exact h1.trans ((memLp_const (1 : ℝ) (μ := μ) (p := p)).coeFn_toLp.trans
      (memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp.symm))
  have hcomm : hM.orthogProjL2.comp hX.orthogProjL2 = hX.orthogProjL2.comp hM.orthogProjL2 := by
    rw [hM_L2]; exact (hX.isLpBoundedOrthogProj_orthogProjL2.meanZeroProjL2_comp hP1).1
  obtain ⟨hMX, hMX_eq⟩ := hM.inf_of_comm hX hcomm
  have hcl : IsClosed ((X ⊓ lpMeanZero p μ : Submodule ℝ (Lp ℝ p μ)) : Set (Lp ℝ p μ)) := by
    rw [inf_comm]; exact hMX.1
  have hrng : X ⊓ lpMeanZero p μ = LinearMap.range hMX.orthogProjLp.toLinearMap := by
    rw [inf_comm, hMX.range_orthogProjLp]
  let hX0 : IsOrthogComplemented p (2 * C) (X ⊓ lpMeanZero p μ) :=
    ⟨hcl, hMX.ne_top, hMX.orthogProjL2, hMX.isLpBoundedOrthogProj_orthogProjL2, hrng⟩
  exact ⟨hX0, by rw [hX0.orthogProjLp_eq_extendLp hMX.isLpBoundedOrthogProj_orthogProjL2 hrng.symm,
    ← hMX.orthogProjLp_def, hMX_eq, hMp]⟩

/-- If `S ⊆ lpMeanZero p μ` on a probability space and the closed span of `{1} ∪ S` is
`C`-orthogonally complemented, then the closed span of `S` is `(2 * C)`-orthogonally
complemented. -/
theorem IsOrthogComplemented.closure_span_of_insert_const [IsProbabilityMeasure μ] [Fact (1 ≤ p)]
    {C : ℝ} {S : Set (Lp ℝ p μ)} (hS : S ⊆ (lpMeanZero p μ : Set (Lp ℝ p μ)))
    (hX : IsOrthogComplemented p C (Submodule.span ℝ
      (insert ((memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))) S)).topologicalClosure) :
    IsOrthogComplemented p (2 * C) (Submodule.span ℝ S).topologicalClosure := by
  let oneLp : Lp ℝ p μ := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
  have h1X : oneLp ∈ (Submodule.span ℝ (insert oneLp S)).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert oneLp S))
  obtain ⟨hX0, _⟩ := hX.inf_lpMeanZero h1X
  suffices hEq : (Submodule.span ℝ (insert oneLp S)).topologicalClosure ⊓ lpMeanZero p μ =
      (Submodule.span ℝ S).topologicalClosure by rwa [hEq] at hX0
  obtain ⟨hM, hMp, _⟩ := isOrthogComplemented_lpMeanZero (μ := μ) (p := p) hX.ne_top
  refine le_antisymm ?_ (le_inf
    (Submodule.topologicalClosure_mono (Submodule.span_mono (Set.subset_insert oneLp S)))
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hS) hM.1))
  let Y := (Submodule.span ℝ S).topologicalClosure
  have hQ1 : hM.orthogProjLp oneLp = 0 := by
    rw [hMp, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact (condExpLpCLM_of_aestronglyMeasurable' bot_le
      ⟨fun _ ↦ 1, @stronglyMeasurable_const _ _ ⊥ _ _, (memLp_const (1 : ℝ)).coeFn_toLp⟩).symm
  have hQS : ∀ f ∈ insert oneLp S, hM.orthogProjLp f ∈ Y := by
    rintro f (rfl | hfS)
    · rw [hQ1]; exact Y.zero_mem
    · rw [hM.orthogProjLp_apply_of_mem (hS hfS)]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span hfS)
  have hQ_span : (Submodule.span ℝ (insert oneLp S) : Set (Lp ℝ p μ)) ⊆
      hM.orthogProjLp ⁻¹' (Y : Set _) := fun f hf ↦
    Submodule.span_induction hQS (by simp [map_zero, Y.zero_mem])
      (fun x y _ _ hx hy ↦ by
        simp only [Set.mem_preimage, SetLike.mem_coe, map_add]; exact Y.add_mem hx hy)
      (fun c x _ hx ↦ by
        simp only [Set.mem_preimage, SetLike.mem_coe, map_smul]; exact Y.smul_mem c hx) hf
  have hYcl : IsClosed (Y : Set (Lp ℝ p μ)) := Submodule.isClosed_topologicalClosure _
  have hQ_X : ((Submodule.span ℝ (insert oneLp S)).topologicalClosure : Set (Lp ℝ p μ)) ⊆
      hM.orthogProjLp ⁻¹' (Y : Set _) := by
    rw [Submodule.topologicalClosure_coe]
    exact (hYcl.preimage hM.orthogProjLp.continuous).closure_subset_iff.mpr hQ_span
  rintro f ⟨hfX, hf0⟩
  have hQf : hM.orthogProjLp f = f := hM.orthogProjLp_apply_of_mem hf0
  simpa only [Set.mem_preimage, SetLike.mem_coe, hQf] using hQ_X hfX

/-- For any `{-1, 0, 1}`-valued a.e. function `f : Ω → ℝ` and `0 < r < ∞`,
`eLpNorm f r μ = (eLpNorm f 1 μ) ^ (1 / r.toReal)`. -/
theorem eLpNorm_eq_rpow_of_ae_mem_threeValued {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞)
    {f : Ω → ℝ} (hval : ∀ᵐ ω ∂μ, f ω ∈ ({-1, 0, 1} : Set ℝ)) :
    eLpNorm f r μ = (eLpNorm f 1 μ) ^ (1 / r.toReal) := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr hf, eLpNorm_one_eq_lintegral_eNorm hf]
    congr 1; refine lintegral_congr_ae (hval.mono fun ω hω ↦ ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h | h | h <;> simp [h, ENNReal.zero_rpow_of_pos hr_pos]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.top_rpow_of_pos (div_pos one_pos hr_pos)]

/-- **Rosenthal's three-valued norm duality (`eLpNorm` version)**: for Hölder conjugate exponents
`1 < p < ∞` (`p⁻¹ + q⁻¹ = 1`) and any `f : Ω → ℝ` taking values in `{-1, 0, 1}` almost everywhere,
`eLpNorm f p μ * eLpNorm f q μ = eLpNorm f 2 μ ^ 2`. -/
theorem eLpNorm_mul_holderConjugate_of_ae_mem_threeValued [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) {f : Ω → ℝ} (hval : ∀ᵐ ω ∂μ, f ω ∈ ({-1, 0, 1} : Set ℝ)) :
    eLpNorm f p μ * eLpNorm f q μ = eLpNorm f 2 μ ^ 2 := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hp_pos : 0 < 1 / p.toReal := div_pos one_pos (ENNReal.toReal_pos hp0 hp)
  have hq_pos : 0 < 1 / q.toReal := div_pos one_pos (ENNReal.toReal_pos hq0 hq)
  have hsum : 1 / p.toReal + 1 / q.toReal = 1 := by
    have h := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one, ← one_div, ← one_div] at h
  let A : ℝ≥0∞ := eLpNorm f 1 μ
  have hL : eLpNorm f p μ * eLpNorm f q μ = A := by
    rw [eLpNorm_eq_rpow_of_ae_mem_threeValued hp0 hp hval,
      eLpNorm_eq_rpow_of_ae_mem_threeValued hq0 hq hval]
    change A ^ (1 / p.toReal) * A ^ (1 / q.toReal) = A
    rcases eq_or_ne A 0 with hA0 | hA0
    · rw [hA0, ENNReal.zero_rpow_of_pos hp_pos, zero_mul]
    · rcases eq_or_ne A ∞ with hAtop | hAtop
      · rw [hAtop, ENNReal.top_rpow_of_pos hp_pos, ENNReal.top_rpow_of_pos hq_pos,
          ENNReal.top_mul_top]
      · rw [← ENNReal.rpow_add _ _ hA0 hAtop, hsum, ENNReal.rpow_one]
  have hR : eLpNorm f 2 μ ^ 2 = A := by
    rw [eLpNorm_eq_rpow_of_ae_mem_threeValued (by norm_num) ENNReal.ofNat_ne_top hval]
    change (A ^ (1 / (2 : ℝ≥0∞).toReal)) ^ (2 : ℕ) = A
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  exact hL.trans hR.symm

/-- **Rosenthal's three-valued norm duality (`MemLp.toLp` norm version)**: for Hölder conjugate
exponents `1 < p < ∞` and `f` in `Lᵖ ∩ L^q ∩ L²` valued in `{-1, 0, 1}` a.e.,
`‖hfp.toLp f‖ * ‖hfq.toLp f‖ = ‖hf2.toLp f‖ ^ 2`. -/
theorem norm_toLp_mul_holderConjugate_of_ae_mem_threeValued [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) {f : Ω → ℝ}
    (hfp : MemLp f p μ) (hfq : MemLp f q μ) (hf2 : MemLp f 2 μ)
    (hval : ∀ᵐ ω ∂μ, f ω ∈ ({-1, 0, 1} : Set ℝ)) :
    ‖hfp.toLp f‖ * ‖hfq.toLp f‖ = ‖hf2.toLp f‖ ^ 2 := by
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_mul, ← ENNReal.toReal_pow,
    eLpNorm_mul_holderConjugate_of_ae_mem_threeValued hp1 hp hval]

/-- **Rosenthal's three-valued norm duality (`Lp` version)**: if `fp : Lp ℝ p μ`, `fq : Lp ℝ q μ`,
and `f2 : Lp ℝ 2 μ` agree a.e. and take values in `{-1, 0, 1}` a.e. (`1 < p < ∞`), then
`‖fp‖ * ‖fq‖ = ‖f2‖ ^ 2`. -/
theorem norm_Lp_mul_holderConjugate_of_ae_mem_threeValued [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (fp : Lp ℝ p μ) (fq : Lp ℝ q μ) (f2 : Lp ℝ 2 μ)
    (hfp2 : (fp : Ω → ℝ) =ᵐ[μ] (f2 : Ω → ℝ)) (hfq2 : (fq : Ω → ℝ) =ᵐ[μ] (f2 : Ω → ℝ))
    (hval : ∀ᵐ ω ∂μ, (f2 : Ω → ℝ) ω ∈ ({-1, 0, 1} : Set ℝ)) :
    ‖fp‖ * ‖fq‖ = ‖f2‖ ^ 2 := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfp2, eLpNorm_congr_ae hfq2,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_pow,
    eLpNorm_mul_holderConjugate_of_ae_mem_threeValued hp1 hp hval]

/-- Almost-everywhere `{-1, 0, 1}`-valuedness is preserved under `IdentDistrib`. -/
theorem ae_mem_threeValued_of_identDistrib {f : Ω → ℝ} {g : Ω' → ℝ}
    (hfg : ProbabilityTheory.IdentDistrib f g μ μ')
    (hf : ∀ᵐ ω ∂μ, f ω ∈ ({-1, 0, 1} : Set ℝ)) :
    ∀ᵐ ω' ∂μ', g ω' ∈ ({-1, 0, 1} : Set ℝ) :=
  hfg.ae_snd (by simp : MeasurableSet ({-1, 0, 1} : Set ℝ)) hf

end MeanZeroAndThreeValued

/-! ### Section 3: Approximate Orthogonal Factors, Transitivity, and Concrete Witness -/
section OrthogonalFactors
variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''} {p : ℝ≥0∞}
/-- The orthogonal compression `j⁻¹ ∘ P_{j(Y)} ∘ T ∘ j : Y →L[ℝ] Y` of an operator `T : X →L[ℝ] X`
along a distributional embedding `j : Y → X` of a `C`-orthogonally complemented subspace `Y`. -/
def DistributionalEmbedding.orthogCompress [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p Y X) (hY : IsOrthogComplemented p C Y)
    (T : X →L[ℝ] X) : Y →L[ℝ] Y :=
  let hYj := hY.of_distributionalIso j.isoRange
  let projOnto : Lp ℝ p μ →L[ℝ] j.range := LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨hYj.orthogProjLp f, hYj.orthogProjLp_mem f⟩
       map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add hYj.orthogProjLp f₁ f₂)
       map_smul' := fun c f ↦ Subtype.ext (map_smul hYj.orthogProjLp c f) } :
      Lp ℝ p μ →ₗ[ℝ] j.range)
    C (fun f ↦ (hYj.orthogProjLp.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hYj.norm_orthogProjLp_le (norm_nonneg f)))
  j.symmRange.comp (projOnto.comp (X.subtypeL.comp (T.comp j.toContinuousLinearMap)))

/-- Pointwise evaluation of `DistributionalEmbedding.orthogCompress`. -/
theorem DistributionalEmbedding.orthogCompress_apply [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p Y X) (hY : IsOrthogComplemented p C Y)
    (T : X →L[ℝ] X) (y : Y) :
    let hYj := hY.of_distributionalIso j.isoRange
    j.orthogCompress hY T y =
      j.symmRange ⟨hYj.orthogProjLp (T (j y)).1, hYj.orthogProjLp_mem (T (j y)).1⟩ := rfl

@[simp] theorem DistributionalEmbedding.orthogCompress_id [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p Y X) (hY : IsOrthogComplemented p C Y) :
    j.orthogCompress hY (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ Y := by
  ext1 y; rw [j.orthogCompress_apply]
  have hsub : (⟨(hY.of_distributionalIso j.isoRange).orthogProjLp (j y).1,
      (hY.of_distributionalIso j.isoRange).orthogProjLp_mem (j y).1⟩ : j.range) =
      ⟨(j y).1, j.mem_range.mpr ⟨y, rfl⟩⟩ :=
    Subtype.ext ((hY.of_distributionalIso j.isoRange).orthogProjLp_apply_of_mem
      (j.mem_range.mpr ⟨y, rfl⟩))
  rw [ContinuousLinearMap.id_apply]
  exact (congrArg j.symmRange hsub).trans (j.symmRange_apply_self y)

/-- `orthogCompress` commutes with subtraction of operators. -/
theorem DistributionalEmbedding.orthogCompress_sub [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p Y X) (hY : IsOrthogComplemented p C Y) (T₁ T₂ : X →L[ℝ] X) :
    j.orthogCompress hY (T₁ - T₂) = j.orthogCompress hY T₁ - j.orthogCompress hY T₂ := by
  ext1 y
  rw [sub_apply, j.orthogCompress_apply, j.orthogCompress_apply, j.orthogCompress_apply, ← map_sub]
  congr 1; apply Subtype.ext
  change (hY.of_distributionalIso j.isoRange).orthogProjLp ((T₁ (j y)).1 - (T₂ (j y)).1) =
    (hY.of_distributionalIso j.isoRange).orthogProjLp (T₁ (j y)).1 -
      (hY.of_distributionalIso j.isoRange).orthogProjLp (T₂ (j y)).1
  exact map_sub _ _ _

/-- Operator norm bound `‖orthogCompress j hY T‖ ≤ C * ‖T‖`. -/
theorem DistributionalEmbedding.norm_orthogCompress_le [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (j : DistributionalEmbedding p Y X) (hY : IsOrthogComplemented p C Y) (T : X →L[ℝ] X) :
    ‖j.orthogCompress hY T‖ ≤ C * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hY.isLpBoundedOrthogProj_orthogProjL2.2.1.le (norm_nonneg T)) fun y ↦ ?_
  rw [j.orthogCompress_apply]; let hYj := hY.of_distributionalIso j.isoRange
  calc ‖j.symmRange ⟨hYj.orthogProjLp (T (j y)).1, hYj.orthogProjLp_mem _⟩‖
      ≤ ‖j.symmRange‖ * ‖hYj.orthogProjLp (T (j y)).1‖ := j.symmRange.le_opNorm _
    _ ≤ 1 * (C * ‖(T (j y)).1‖) := by
        gcongr
        · exact j.norm_symmRange_le
        · exact (hYj.orthogProjLp.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hYj.norm_orthogProjLp_le (norm_nonneg _))
    _ = C * ‖T (j y)‖ := by rw [one_mul]; rfl
    _ ≤ C * (‖T‖ * ‖j y‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm (j y)) hY.isLpBoundedOrthogProj_orthogProjL2.2.1.le
    _ = C * ‖T‖ * ‖y‖ := by rw [j.norm_map, mul_assoc]

/-- Functoriality of orthogonal compression along composed distributional embeddings. -/
theorem DistributionalEmbedding.orthogCompress_comp [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [IsFiniteMeasure μ''] [Fact (1 ≤ p)] {C D : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')} {Z : Submodule ℝ (Lp ℝ p μ'')}
    (hY : IsOrthogComplemented p C Y) (hZ : IsOrthogComplemented p D Z)
    (j₁ : DistributionalEmbedding p Y X) (j₂ : DistributionalEmbedding p Z Y) (T : X →L[ℝ] X) :
    (j₁.comp j₂).orthogCompress hZ T = j₂.orthogCompress hZ (j₁.orthogCompress hY T) :=
  ContinuousLinearMap.ext fun z ↦
    orthogProjLp_distributionalEmbedding_comp hY hZ j₁ j₂ (T (j₁ (j₂ z)))

/-- An operator `T : X →L[ℝ] X` is an *orthogonal factor of `S : Y →L[ℝ] Y` with error `ε`* if
there exists `j : DistributionalEmbedding p Y X` such that `‖j⁻¹ P_{j(Y)} T j - S‖ < ε`. -/
def IsOrthogFactorWithError [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [Fact (1 ≤ p)]
    {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (hY : IsOrthogComplemented p C Y) (ε : ℝ) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y) : Prop :=
  ∃ j : DistributionalEmbedding p Y X, ‖j.orthogCompress hY T - S‖ < ε

@[simp, grind =] theorem isOrthogFactorWithError_iff [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [Fact (1 ≤ p)] {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (hY : IsOrthogComplemented p C Y) (ε : ℝ) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y) :
    IsOrthogFactorWithError hY ε T S ↔
      ∃ j : DistributionalEmbedding p Y X, ‖j.orthogCompress hY T - S‖ < ε := Iff.rfl

/-- `T : X →L[ℝ] X` is an *(exact) orthogonal factor of `S : Y →L[ℝ] Y`*. -/
def IsOrthogFactor [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [Fact (1 ≤ p)]
    {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (hY : IsOrthogComplemented p C Y) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y) : Prop :=
  ∃ j : DistributionalEmbedding p Y X, j.orthogCompress hY T = S

@[simp, grind =] theorem isOrthogFactor_iff [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [Fact (1 ≤ p)]
    {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    (hY : IsOrthogComplemented p C Y) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y) :
    IsOrthogFactor hY T S ↔
      ∃ j : DistributionalEmbedding p Y X, j.orthogCompress hY T = S := Iff.rfl

/-- Every exact orthogonal factor is an approximate orthogonal factor for every `ε > 0`. -/
theorem IsOrthogFactor.toWithError [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [Fact (1 ≤ p)]
    {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    {hY : IsOrthogComplemented p C Y} {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (h : IsOrthogFactor hY T S) {ε : ℝ} (hε : 0 < ε) : IsOrthogFactorWithError hY ε T S := by
  rcases h with ⟨j, hj⟩; exact ⟨j, by rw [hj, sub_self, norm_zero]; exact hε⟩

/-- If `T` is an orthogonal factor of `S` with error `ε`, then `I_X - T` is an orthogonal factor of
`I_Y - S` with error `ε`. -/
theorem IsOrthogFactorWithError.id_sub [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [Fact (1 ≤ p)]
    {C : ℝ} {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')}
    {hY : IsOrthogComplemented p C Y} {ε : ℝ} {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (h : IsOrthogFactorWithError hY ε T S) :
    IsOrthogFactorWithError hY ε (ContinuousLinearMap.id ℝ X - T)
      (ContinuousLinearMap.id ℝ Y - S) := by
  rcases h with ⟨j, hj⟩; refine ⟨j, ?_⟩
  rw [j.orthogCompress_sub, j.orthogCompress_id]
  have heq : (ContinuousLinearMap.id ℝ Y - j.orthogCompress hY T) -
      (ContinuousLinearMap.id ℝ Y - S) = -(j.orthogCompress hY T - S) := by abel
  rwa [heq, norm_neg]

/-- **Transitivity of approximate orthogonal factors**: if `Y` is `C`-orthogonally complemented,
`Z` is `D`-orthogonally complemented, `T` factors `S` with error `ε₁`, and `S` factors `R` with
error `ε₂`, then `T` factors `R` with error `D * ε₁ + ε₂`. -/
theorem IsOrthogFactorWithError.trans [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure μ'']
    [Fact (1 ≤ p)] {C D ε₁ ε₂ : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')} {Z : Submodule ℝ (Lp ℝ p μ'')}
    {hY : IsOrthogComplemented p C Y} {hZ : IsOrthogComplemented p D Z}
    {T : X →L[ℝ] X} {S : Y →L[ℝ] Y} {R : Z →L[ℝ] Z}
    (hTS : IsOrthogFactorWithError hY ε₁ T S) (hSR : IsOrthogFactorWithError hZ ε₂ S R) :
    IsOrthogFactorWithError hZ (D * ε₁ + ε₂) T R := by
  rcases hTS with ⟨j₁, hj₁⟩; rcases hSR with ⟨j₂, hj₂⟩; refine ⟨j₁.comp j₂, ?_⟩
  rw [DistributionalEmbedding.orthogCompress_comp hY hZ j₁ j₂ T]
  have hsplit : j₂.orthogCompress hZ (j₁.orthogCompress hY T) - R =
      j₂.orthogCompress hZ (j₁.orthogCompress hY T - S) + (j₂.orthogCompress hZ S - R) := by
    rw [j₂.orthogCompress_sub]; abel
  rw [hsplit]
  calc ‖j₂.orthogCompress hZ (j₁.orthogCompress hY T - S) + (j₂.orthogCompress hZ S - R)‖
      ≤ ‖j₂.orthogCompress hZ (j₁.orthogCompress hY T - S)‖ + ‖j₂.orthogCompress hZ S - R‖ :=
        norm_add_le _ _
    _ ≤ D * ‖j₁.orthogCompress hY T - S‖ + ‖j₂.orthogCompress hZ S - R‖ := by
        gcongr; exact j₂.norm_orthogCompress_le hZ _
    _ < D * ε₁ + ε₂ :=
        add_lt_add (mul_lt_mul_of_pos_left hj₁ hZ.isLpBoundedOrthogProj_orthogProjL2.2.1) hj₂

/-- **Transitivity of exact orthogonal factors**. -/
theorem IsOrthogFactor.trans [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure μ'']
    [Fact (1 ≤ p)] {C D : ℝ}
    {X : Submodule ℝ (Lp ℝ p μ)} {Y : Submodule ℝ (Lp ℝ p μ')} {Z : Submodule ℝ (Lp ℝ p μ'')}
    {hY : IsOrthogComplemented p C Y} {hZ : IsOrthogComplemented p D Z}
    {T : X →L[ℝ] X} {S : Y →L[ℝ] Y} {R : Z →L[ℝ] Z}
    (hTS : IsOrthogFactor hY T S) (hSR : IsOrthogFactor hZ S R) : IsOrthogFactor hZ T R := by
  rcases hTS with ⟨j₁, hj₁⟩; rcases hSR with ⟨j₂, hj₂⟩
  exact ⟨j₁.comp j₂, by rw [DistributionalEmbedding.orthogCompress_comp hY hZ j₁ j₂ T, hj₁, hj₂]⟩

/-- **Concrete non-vacuity witness**: on `Bool` equipped with the uniform probability measure, for
`1 ≤ p < ∞`, `lpMeas ℝ ℝ ⊥ p μ` is a nontrivial proper `1`-orthogonally complemented subspace of
`Lp ℝ p μ`, and `id` on `Lp ℝ p μ` admits `id` on `lpMeas ℝ ℝ ⊥ p μ` as an exact orthogonal
factor. -/
theorem exists_nontrivial_orthogComplemented_bool {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Submodule ℝ (Lp ℝ p μ))
      (hX : IsOrthogComplemented p 1 X), X ≠ ⊥ ∧ X ≠ ⊤ ∧
      IsOrthogFactor hX (ContinuousLinearMap.id ℝ (⊤ : Submodule ℝ (Lp ℝ p μ)))
        (ContinuousLinearMap.id ℝ X) := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.div_eq_inv_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  obtain ⟨hX, _⟩ := isOrthogComplemented_lpMeas (μ := μ) (p := p) ⊥ hp bot_le
  refine ⟨μ, hprob, lpMeas ℝ ℝ ⊥ p μ, hX, ?_, ?_, ?_⟩
  · intro hbot
    have h1 : MemLp (fun _ : Bool ↦ (1 : ℝ)) p μ := memLp_const (1 : ℝ)
    have h1_mem : h1.toLp (fun _ ↦ (1 : ℝ)) ∈ lpMeas ℝ ℝ ⊥ p μ :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ⟨fun _ ↦ (1 : ℝ), @stronglyMeasurable_const _ _ ⊥ _ _, h1.coeFn_toLp⟩
    rw [hbot, Submodule.mem_bot] at h1_mem
    have hae : (fun _ : Bool ↦ (1 : ℝ)) =ᵐ[μ] (0 : Bool → ℝ) :=
      h1.coeFn_toLp.symm.trans (by rw [h1_mem]; exact Lp.coeFn_zero ℝ p μ)
    exact (by simp [μ] : μ {true} ≠ 0) (measure_mono_null (fun _ _ ↦ one_ne_zero) hae)
  · intro htop
    let r : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hr : MemLp r p μ := MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (ae_of_all _ fun b ↦ by cases b <;> simp [r])
    have hr_mem : hr.toLp r ∈ lpMeas ℝ ℝ ⊥ p μ := by rw [htop]; trivial
    rcases mem_lpMeas_iff_aestronglyMeasurable.mp hr_mem with ⟨g, hg_sm, hrg⟩
    have hm := hg_sm.measurable (measurableSet_singleton (g false))
    have hconst : g true = g false := by
      rcases MeasurableSpace.measurableSet_bot_iff.mp hm with h | h
      · exfalso; have hf : false ∈ g ⁻¹' {g false} := Set.mem_singleton (g false)
        rw [h] at hf; exact Set.notMem_empty false hf
      · have ht : true ∈ g ⁻¹' {g false} := by rw [h]; exact Set.mem_univ true
        exact Set.mem_singleton_iff.mp ht
    have hae : r =ᵐ[μ] g := hr.coeFn_toLp.symm.trans hrg
    have hpt : ∀ b : Bool, r b = g b := fun b ↦ by
      by_contra hne; exact (by simp [μ] : μ {b} ≠ 0)
        (measure_mono_null (fun x hx ↦ by rwa [Set.mem_singleton_iff.mp hx]) hae)
    have h1 := hpt true; have h2 := hpt false
    simp only [r, ↓reduceIte, Bool.false_eq_true] at h1 h2; linarith
  · let f : lpMeas ℝ ℝ ⊥ p μ →ₗ[ℝ] (⊤ : Submodule ℝ (Lp ℝ p μ)) :=
      { toFun := fun x ↦ ⟨x.1, trivial⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let j : DistributionalEmbedding p (lpMeas ℝ ℝ ⊥ p μ) (⊤ : Submodule ℝ (Lp ℝ p μ)) :=
      ⟨f, fun x ↦ ProbabilityTheory.IdentDistrib.refl (Lp.aestronglyMeasurable x.1).aemeasurable⟩
    exact ⟨j, j.orthogCompress_id hX⟩
end OrthogonalFactors
end MeasureTheory
