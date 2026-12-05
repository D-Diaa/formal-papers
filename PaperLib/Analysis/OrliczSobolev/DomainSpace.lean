module

public import PaperLib.Analysis.OrliczSobolev.HomogeneousSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Domain Orlicz–Sobolev Spaces, Reflexivity, and the Orlicz–Poincaré Inequality

This file develops Orlicz–Riesz duality and reflexivity of Bochner–Orlicz spaces under bilateral
`Δ₂` conditions, reflexivity of homogeneous Orlicz–Sobolev spaces `D1Phi`, domain Orlicz–Sobolev
spaces `OrliczW1Phi` and `OrliczW1Phi0`, the unconditional Orlicz–Poincaré inequality on bounded
domains with the equivalent gradient-normed space `OrliczW1Phi0Grad`, and concrete non-vacuity
witnesses.

## Main declarations

* `MeasureTheory.OrliczSpace.orliczDualEquiv`,
  `MeasureTheory.OrliczSpace.surjective_inclusionInDoubleDual_of_satisfiesDelta2`,
  `MeasureTheory.D1Phi.surjective_inclusionInDoubleDual`: Orlicz–Riesz duality and reflexivity.
* `MeasureTheory.orliczW1PhiSubmodule`, `MeasureTheory.OrliczW1Phi`,
  `MeasureTheory.orliczW1Phi0Submodule`, `MeasureTheory.OrliczW1Phi0`: domain spaces `W^{1,Φ}(Ω)`
  and `W^{1,Φ}_0(Ω)` with completeness, separability, and reflexivity.
* `MeasureTheory.OrliczW1Phi0.norm_val_le_of_subset_ball`,
  `MeasureTheory.OrliczW1Phi0.exists_poincare_const`, `MeasureTheory.OrliczW1Phi0Grad`,
  `MeasureTheory.OrliczW1Phi0Grad.toOrliczW1Phi0CLE`: unconditional Orlicz–Poincaré inequality
  and gradient-normed space.
* `rpow_three_halves_orlicz_properties`, `exists_nontrivial_orliczW1Phi0_and_grad`,
  `const_one_mem_orliczW1Phi_notMem_orliczW1Phi0`: non-vacuity witnesses on `ℝ²`.
-/

public noncomputable section

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section ReflexivityHelpers

/-- Every closed linear subspace of a reflexive real seminormed space is reflexive. -/
theorem ClosedSubmodule.surjective_inclusionInDoubleDual {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (S : ClosedSubmodule ℝ X)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) :=
  S.toSubmodule.surjective_inclusionInDoubleDual S.isClosed hX

/-- The `L^1`-product `WithLp 1 (X × Y)` of two reflexive real seminormed spaces is reflexive. -/
theorem WithLp.prod_surjective_inclusionInDoubleDual {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WithLp 1 (X × Y))) := by
  refine (WithLp.prodContinuousLinearEquiv 1 ℝ X Y).surjective_inclusionInDoubleDual_iff.2 ?_
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ X Y)))
  obtain ⟨y, hy⟩ := hY (Φ.comp (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ X Y)))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y) +
      (f.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y) :=
    ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  conv_rhs => rw [hf]
  rw [map_add]
  have hx' := DFunLike.congr_fun hx (f.comp (ContinuousLinearMap.inl ℝ X Y))
  have hy' := DFunLike.congr_fun hy (f.comp (ContinuousLinearMap.inr ℝ X Y))
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply] at hx' hy' ⊢
  rw [← hx', ← hy', ← map_add]; simp

end ReflexivityHelpers

namespace MeasureTheory

section OrliczReflexivity

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α}

private def orliczSpaceCast {Ψ₁ Ψ₂ : ℝ → ℝ} [Fact (IsNFunction Ψ₁)] [Fact (IsNFunction Ψ₂)]
    (h : Ψ₁ = Ψ₂) : OrliczSpace E Ψ₁ μ ≃L[ℝ] OrliczSpace E Ψ₂ μ :=
  { toFun := fun u ↦ ⟨u.1, by subst h; exact u.2⟩, invFun := fun u ↦ ⟨u.1, by subst h; exact u.2⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    continuous_toFun := by subst h; exact continuous_id
    continuous_invFun := by subst h; exact continuous_id }

private def orliczClosureBiconjugateEquiv [SigmaFinite μ]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ)) :
    orliczClosure E (nComplement (nComplement Φ)) μ ≃L[ℝ] OrliczSpace E Φ μ :=
  let hΔ' : SatisfiesDelta2 (toYoungFunction (nComplement (nComplement Φ))) := by
    rw [hΦ.out.nComplement_nComplement]; exact hΔ
  let e := orliczSpaceCast (E := E) (μ := μ) hΦ.out.nComplement_nComplement
  { toFun := fun w ↦ e w.1
    invFun := fun u ↦
      ⟨e.symm u, (OrliczSpace.orliczClosure_eq_top (E := E) (μ := μ) hΔ') ▸ Submodule.mem_top⟩
    left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.left_inv w), right_inv := fun u ↦ e.right_inv u
    map_add' := fun w₁ w₂ ↦ e.map_add w₁.1 w₂.1, map_smul' := fun r w ↦ e.map_smul r w.1
    continuous_toFun := e.continuous.comp continuous_subtype_val
    continuous_invFun := e.symm.continuous.subtype_mk _ }

private lemma norm_orliczClosureBiconjugateEquiv_le [SigmaFinite μ]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (w : orliczClosure E (nComplement (nComplement Φ)) μ) :
    ‖orliczClosureBiconjugateEquiv hΔ w‖ ≤ ‖w‖ := by
  change ‖orliczSpaceCast hΦ.out.nComplement_nComplement w.1‖ ≤ ‖w.1‖
  rw [OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def]
  simp only [hΦ.out.nComplement_nComplement]; rfl

/-- **Orlicz–Riesz dual equivalence**: `(L^Φ)* ≃L[ℝ] L^{\tilde{Φ}}` under bilateral `Δ₂`. -/
def OrliczSpace.orliczDualEquiv [FiniteDimensional ℝ E] [SigmaFinite μ]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    OrliczSpace E (nComplement Φ) μ ≃L[ℝ] StrongDual ℝ (OrliczSpace E Φ μ) :=
  let _ : SatisfiesDelta2 (toYoungFunction (nComplement Φ)) := hΔ_conj
  let e_cl := orliczClosureBiconjugateEquiv (E := E) (Φ := Φ) (μ := μ) hΔ
  let T : OrliczSpace E (nComplement Φ) μ →L[ℝ] StrongDual ℝ (OrliczSpace E Φ μ) :=
    OrliczSpace.orliczPairing.flip
  let inv : StrongDual ℝ (OrliczSpace E Φ μ) → OrliczSpace E (nComplement Φ) μ := fun Λ ↦
    (OrliczSpace.exists_orliczClosurePairing_eq (Λ.comp e_cl.toContinuousLinearMap)).choose
  have hinv_spec : ∀ Λ : StrongDual ℝ (OrliczSpace E Φ μ),
      OrliczSpace.orliczClosurePairing (inv Λ) = Λ.comp e_cl.toContinuousLinearMap ∧
        ‖inv Λ‖ ≤ ‖Λ.comp e_cl.toContinuousLinearMap‖ := fun Λ ↦
    (OrliczSpace.exists_orliczClosurePairing_eq (Λ.comp e_cl.toContinuousLinearMap)).choose_spec
  have hcompat : ∀ (v : OrliczSpace E (nComplement Φ) μ)
      (w : orliczClosure E (nComplement (nComplement Φ)) μ),
      OrliczSpace.orliczClosurePairing v w = T v (e_cl w) := fun v w ↦ by
    rw [OrliczSpace.orliczClosurePairing_apply]
    change ∫ x, ⟪v x, w.1 x⟫_ℝ ∂μ = ∫ x, ⟪w.1 x, v x⟫_ℝ ∂μ
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  let e_lin : OrliczSpace E (nComplement Φ) μ ≃ₗ[ℝ] StrongDual ℝ (OrliczSpace E Φ μ) :=
    { toFun := T, invFun := inv
      left_inv := fun v ↦ OrliczSpace.orliczClosurePairing_injective (by
        ext w; rw [(hinv_spec (T v)).1, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, hcompat v w])
      right_inv := fun Λ ↦ by
        ext u; obtain ⟨w, rfl⟩ := e_cl.surjective u
        rw [← hcompat (inv Λ) w, (hinv_spec Λ).1, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
      map_add' := T.map_add, map_smul' := T.map_smul }
  { toLinearEquiv := e_lin, continuous_toFun := T.continuous
    continuous_invFun := AddMonoidHomClass.continuous_of_bound e_lin.symm.toAddMonoidHom 1
      fun Λ ↦ by
        rw [one_mul]
        refine (hinv_spec Λ).2.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ)
          fun w ↦ ?_)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        exact (Λ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_orliczClosureBiconjugateEquiv_le hΔ w) (norm_nonneg Λ)) }

@[simp]
theorem OrliczSpace.orliczDualEquiv_apply [FiniteDimensional ℝ E] [SigmaFinite μ]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ)))
    (v : OrliczSpace E (nComplement Φ) μ) (u : OrliczSpace E Φ μ) :
    OrliczSpace.orliczDualEquiv hΔ hΔ_conj v u = ∫ x, ⟪u x, v x⟫_ℝ ∂μ :=
  OrliczSpace.orliczPairing_apply u v

/-- The inverse of `OrliczSpace.orliczDualEquiv` is norm-nonexpansive (`‖e.symm Λ‖ ≤ ‖Λ‖`). -/
theorem OrliczSpace.norm_orliczDualEquiv_symm_le [FiniteDimensional ℝ E] [SigmaFinite μ]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ)))
    (Λ : StrongDual ℝ (OrliczSpace E Φ μ)) :
    ‖(OrliczSpace.orliczDualEquiv hΔ hΔ_conj).symm Λ‖ ≤ ‖Λ‖ := by
  let e_cl := orliczClosureBiconjugateEquiv (E := E) (Φ := Φ) (μ := μ) hΔ
  refine ((OrliczSpace.exists_orliczClosurePairing_eq
    (Λ.comp e_cl.toContinuousLinearMap)).choose_spec.2).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact (Λ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_orliczClosureBiconjugateEquiv_le hΔ w) (norm_nonneg Λ))

/-- **Reflexivity of Bochner–Orlicz spaces** under bilateral `Δ₂`. -/
theorem OrliczSpace.surjective_inclusionInDoubleDual_of_satisfiesDelta2
    [FiniteDimensional ℝ E] [SigmaFinite μ]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (OrliczSpace E Φ μ)) := by
  have hΔ'' : SatisfiesDelta2 (toYoungFunction (nComplement (nComplement Φ))) := by
    rw [hΦ.out.nComplement_nComplement]; exact hΔ
  let e₁ := OrliczSpace.orliczDualEquiv (E := E) (Φ := Φ) (μ := μ) hΔ hΔ_conj
  let e₂ := OrliczSpace.orliczDualEquiv (E := E) (Φ := nComplement Φ) (μ := μ) hΔ_conj hΔ''
  let e₀ := orliczSpaceCast (E := E) (μ := μ) hΦ.out.nComplement_nComplement.symm
  intro χ
  refine ⟨e₀.symm (e₂.symm (χ.comp e₁.toContinuousLinearMap)), ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨v, rfl⟩ := e₁.surjective f
  rw [NormedSpace.dual_def, OrliczSpace.orliczDualEquiv_apply]
  have hin : (∫ x, ⟪(e₀.symm (e₂.symm (χ.comp e₁.toContinuousLinearMap))) x, v x⟫_ℝ ∂μ) =
      ∫ x, ⟪v x, (e₂.symm (χ.comp e₁.toContinuousLinearMap)) x⟫_ℝ ∂μ := by
    change ∫ x, ⟪(e₂.symm (χ.comp e₁.toContinuousLinearMap)) x, v x⟫_ℝ ∂μ = _
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  rw [hin, ← OrliczSpace.orliczDualEquiv_apply hΔ_conj hΔ'' _ v, e₂.apply_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

end OrliczReflexivity

/-- **Reflexivity of homogeneous Orlicz–Sobolev spaces `D^{1,Φ}`** under bilateral `Δ₂`. -/
theorem D1Phi.surjective_inclusionInDoubleDual {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (D1Phi E Φ μ)) :=
  (d1PhiSubmodule E Φ μ).surjective_inclusionInDoubleDual
    (OrliczSpace.surjective_inclusionInDoubleDual_of_satisfiesDelta2 hΔ hΔ_conj)

section ToOrliczHelpers
variable {E : Type*} [MeasurableSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

private lemma toOrliczSpace_congr_add {G : Type*} [NormedAddCommGroup G] {ν : Measure E}
    {f g h : E → G} (hf : MemOrlicz (toYoungFunction Φ) f ν)
    (hg : MemOrlicz (toYoungFunction Φ) g ν)
    (hh : MemOrlicz (toYoungFunction Φ) h ν) (heq : ∀ x, h x = f x + g x) :
    hh.toOrliczSpace h = hf.toOrliczSpace f + hg.toOrliczSpace g :=
  OrliczSpace.ext (by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hh,
      OrliczSpace.coeFn_add (hf.toOrliczSpace f) (hg.toOrliczSpace g),
      OrliczSpace.coeFn_toOrliczSpace hf, OrliczSpace.coeFn_toOrliczSpace hg] with x h1 h2 h3 h4
    simp only [h1, h2, Pi.add_apply, h3, h4, heq x])

private lemma toOrliczSpace_congr_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure E} (r : ℝ) {f h : E → G} (hf : MemOrlicz (toYoungFunction Φ) f ν)
    (hh : MemOrlicz (toYoungFunction Φ) h ν) (heq : ∀ x, h x = r • f x) :
    hh.toOrliczSpace h = r • hf.toOrliczSpace f :=
  OrliczSpace.ext (by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hh,
      OrliczSpace.coeFn_smul r (hf.toOrliczSpace f),
      OrliczSpace.coeFn_toOrliczSpace hf] with x h1 h2 h3
    simp only [h1, h2, Pi.smul_apply, h3, heq x])

private lemma integrable_comp_norm_of_scaling {F : Type*} [NormedAddCommGroup F] {ν : Measure E}
    {ℓ m : ℝ} (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) (f : OrliczSpace F Φ ν) :
    Integrable (fun x ↦ Φ ‖f x‖) ν := by
  have hmod : orliczModular (toYoungFunction Φ) f ν < ∞ :=
    ((memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction
      (hsc.satisfiesDelta2 hΦ.out hℓm)).1 (OrliczSpace.memOrlicz f)).2
  rw [orliczModular_def] at hmod
  refine (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.out.continuous.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable f).norm)
    (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).1 ?_
  simpa only [toYoungFunction_apply, coe_nnNorm] using hmod.ne

private lemma memOrlicz_of_integrable_comp_norm {ν : Measure E}
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    {f : E → ℝ} (hf : AEStronglyMeasurable f ν) (hint : Integrable (fun x ↦ Φ ‖f x‖) ν) :
    MemOrlicz (toYoungFunction Φ) f ν := by
  refine (memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction hΔ).2 ⟨hf, ?_⟩
  rw [orliczModular_def]
  have h := (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.out.continuous.comp_aestronglyMeasurable hf.norm)
    (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).2 hint
  simpa only [toYoungFunction_apply, coe_nnNorm] using lt_top_iff_ne_top.2 h

end ToOrliczHelpers

section DomainOrliczSobolev

section CarrierHelpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

private lemma locallyIntegrableOn_orlicz_restrict {F : Type*} [NormedAddCommGroup F]
    {Ω : Opens E} (f : OrliczSpace F Φ (μ.restrict Ω)) :
    LocallyIntegrableOn (f : E → F) Ω μ := fun x hx ↦ by
  let U : Opens E := ⟨(Ω : Set E) ∩ Metric.ball x 1, Ω.isOpen.inter Metric.isOpen_ball⟩
  have hμU : (μ.restrict Ω) (U : Set E) ≠ ∞ := by
    rw [Measure.restrict_apply U.isOpen.measurableSet]
    exact ne_top_of_le_ne_top Metric.isBounded_ball.measure_lt_top.ne
      (measure_mono (Set.inter_subset_left.trans Set.inter_subset_right))
  have hon := OrliczSpace.integrableOn_of_measure_ne_top f U.isOpen.measurableSet hμU
  rw [IntegrableOn, Measure.restrict_restrict U.isOpen.measurableSet] at hon
  dsimp [U] at hon
  rw [Set.inter_eq_left.2 Set.inter_subset_left] at hon
  exact ⟨U, nhdsWithin_le_nhds (U.isOpen.mem_nhds ⟨hx, Metric.mem_ball_self zero_lt_one⟩), hon⟩

/-- Closedness in the `WithLp 1` product topology of the graph of the weak gradient on `Ω`. -/
lemma isClosed_orliczW1Phi_carrier (Ω : Opens E) :
    IsClosed {p : WithLp 1 (OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)) |
      TauCeti.HasWeakFDerivOn μ Ω p.fst (fun x ↦ innerSL ℝ (p.snd x))} := by
  have hcs : CompleteSpace ℝ := inferInstance
  have hiff : ∀ p : WithLp 1 (OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)),
      TauCeti.HasWeakFDerivOn μ Ω p.fst (fun x ↦ innerSL ℝ (p.snd x)) ↔
        ∀ (w : E) (φ : 𝓓(Ω, ℝ)),
          (∫ x, lineDeriv ℝ (φ : E → ℝ) x w • p.fst x ∂μ) +
            ∫ x, (φ : E → ℝ) x * ⟪p.snd x, w⟫_ℝ ∂μ = 0 := fun p ↦ by
    rw [TauCeti.hasWeakFDerivOn_iff]; refine forall_congr' fun w ↦ ?_
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hloc1 : LocallyIntegrableOn (p.fst : E → ℝ) Ω μ :=
      locallyIntegrableOn_orlicz_restrict p.fst
    have hloc2 : LocallyIntegrableOn (fun x ↦ ⟪p.snd x, w⟫_ℝ) Ω μ :=
      ((innerSL ℝ w).locallyIntegrableOn_comp (locallyIntegrableOn_orlicz_restrict p.snd)).congr
        (Eventually.of_forall fun x ↦ by simp only [Function.comp_apply, innerSL_apply_apply,
          real_inner_comm])
    simp only [hcs, hloc1, hloc2, true_and, smul_eq_mul, innerSL_apply_apply,
      eq_neg_iff_add_eq_zero]
  have hclosed_pair : ∀ (w : E) (φ : 𝓓(Ω, ℝ)),
      IsClosed {p : WithLp 1 (OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)) |
        (∫ x, lineDeriv ℝ (φ : E → ℝ) x w • p.fst x ∂μ) +
          ∫ x, (φ : E → ℝ) x * ⟪p.snd x, w⟫_ℝ ∂μ = 0} := fun w φ ↦ by
    obtain ⟨M, hM, hbd, hgradM⟩ :=
      (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
    have hK_meas : MeasurableSet (tsupport (φ : E → ℝ)) :=
      φ.hasCompactSupport.isCompact.measurableSet
    have hK_fin : (μ.restrict Ω) (tsupport (φ : E → ℝ)) ≠ ∞ :=
      ne_top_of_le_ne_top φ.hasCompactSupport.isCompact.measure_lt_top.ne
        (Measure.restrict_le_self _)
    have hmem₁ : MemOrlicz (toYoungFunction (nComplement Φ))
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w) (μ.restrict Ω) := by
      have hcont : Continuous fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w := by
        simpa only [((φ.contDiff.of_le (by simp)).differentiable one_ne_zero _).lineDeriv_eq_fderiv]
          using ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
            (continuous_const : Continuous fun _ : E ↦ w)
      refine memOrlicz_of_bdd_support (Φ := nComplement Φ) hcont.aestronglyMeasurable
        hK_meas hK_fin (mul_nonneg hM (norm_nonneg w)) (fun x ↦ ?_)
        (fun x hx ↦ TauCeti.lineDeriv_of_notMem_tsupport hx w)
      rw [Real.norm_eq_abs, ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero
        x).lineDeriv_eq_fderiv]
      exact ((fderiv ℝ (φ : E → ℝ) x).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (by simpa [_root_.gradient] using hgradM x) (norm_nonneg w))
    have hmem₂ : MemOrlicz (toYoungFunction (nComplement Φ))
        (fun x ↦ (φ : E → ℝ) x • w) (μ.restrict Ω) :=
      memOrlicz_of_bdd_support (Φ := nComplement Φ)
        (φ.continuous.smul continuous_const).aestronglyMeasurable hK_meas hK_fin
        (mul_nonneg hM (norm_nonneg w))
        (fun x ↦ by
          rw [norm_smul (φ x) w, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg w))
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    let L : WithLp 1 (OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)) →L[ℝ] ℝ :=
      (OrliczSpace.orliczPairing.flip (hmem₁.toOrliczSpace _)).comp (WithLp.fstL 1 ℝ _ _) +
        (OrliczSpace.orliczPairing.flip (hmem₂.toOrliczSpace _)).comp (WithLp.sndL 1 ℝ _ _)
    have hL_eq : ∀ p, L p = (∫ x, lineDeriv ℝ (φ : E → ℝ) x w • p.fst x ∂μ) +
        ∫ x, (φ : E → ℝ) x * ⟪p.snd x, w⟫_ℝ ∂μ := fun p ↦ by
      simp only [L, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, OrliczSpace.orliczPairing_apply, WithLp.fstL_apply,
        WithLp.sndL_apply]
      congr 1
      · have h1 : (∫ x, ⟪p.fst x, (hmem₁.toOrliczSpace _) x⟫_ℝ ∂(μ.restrict Ω)) =
            ∫ x in Ω, lineDeriv ℝ (φ : E → ℝ) x w • p.fst x ∂μ :=
          integral_congr_ae ((OrliczSpace.coeFn_toOrliczSpace hmem₁).mono fun x hx ↦ by
            simp only [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul, mul_comm])
        rw [h1, ← integral_indicator Ω.isOpen.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set E)
        · simp [hxΩ]
        · simp [hxΩ, TauCeti.lineDeriv_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h)]
      · have h2 : (∫ x, ⟪p.snd x, (hmem₂.toOrliczSpace _) x⟫_ℝ ∂(μ.restrict Ω)) =
            ∫ x in Ω, (φ : E → ℝ) x * ⟪p.snd x, w⟫_ℝ ∂μ :=
          integral_congr_ae ((OrliczSpace.coeFn_toOrliczSpace hmem₂).mono fun x hx ↦ by
            simp only [hx, real_inner_smul_right])
        rw [h2, ← integral_indicator Ω.isOpen.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set E)
        · simp [hxΩ]
        · simp [hxΩ, image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h)]
    convert (isClosed_singleton (x := (0 : ℝ))).preimage L.continuous using 1
    ext p; simp [hL_eq]
  have hset : {p : WithLp 1 (OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)) |
      TauCeti.HasWeakFDerivOn μ Ω p.fst (fun x ↦ innerSL ℝ (p.snd x))} =
      ⋂ (w : E) (φ : 𝓓(Ω, ℝ)),
        {p | (∫ x, lineDeriv ℝ (φ : E → ℝ) x w • p.fst x ∂μ) +
          ∫ x, (φ : E → ℝ) x * ⟪p.snd x, w⟫_ℝ ∂μ = 0} := by ext p; simp [hiff p]
  rw [hset]; exact isClosed_iInter fun w ↦ isClosed_iInter fun φ ↦ hclosed_pair w φ

end CarrierHelpers

/-- **The closed Orlicz–Sobolev subspace `W^{1,Φ}(Ω)`**. -/
@[expose] def orliczW1PhiSubmodule (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) :
    ClosedSubmodule ℝ (WithLp 1 (OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)))
    where
  carrier := {p | TauCeti.HasWeakFDerivOn μ Ω p.fst (fun x ↦ innerSL ℝ (p.snd x))}
  zero_mem' := ((TauCeti.hasWeakFDerivOn_zero (μ := μ) (Ω := Ω)).congr_ae
    OrliczSpace.coeFn_zero.symm).congr_ae_deriv
    ((OrliczSpace.coeFn_zero (E := E) (Φ := Φ) (μ := μ.restrict Ω)).mono fun x hx ↦ by
      ext y; change 0 = ⟪(0 : OrliczSpace E Φ (μ.restrict Ω)) x, y⟫_ℝ
      rw [hx, Pi.zero_apply, inner_zero_left])
  add_mem' {p q} hp hq := ((hp.add hq).congr_ae
    (OrliczSpace.coeFn_add p.fst q.fst).symm).congr_ae_deriv
    ((OrliczSpace.coeFn_add p.snd q.snd).mono fun x hx ↦ by
      ext y; change ⟪p.snd x, y⟫_ℝ + ⟪q.snd x, y⟫_ℝ = ⟪(p.snd + q.snd) x, y⟫_ℝ
      rw [hx, Pi.add_apply, inner_add_left])
  smul_mem' r {p} hp := ((hp.const_smul r).congr_ae
    (OrliczSpace.coeFn_smul r p.fst).symm).congr_ae_deriv
    ((OrliczSpace.coeFn_smul r p.snd).mono fun x hx ↦ by
      ext y; change r * ⟪p.snd x, y⟫_ℝ = ⟪(r • p.snd) x, y⟫_ℝ
      rw [hx, Pi.smul_apply, real_inner_smul_left])
  isClosed' := isClosed_orliczW1Phi_carrier Ω

/-- **The domain Orlicz–Sobolev space `W^{1,Φ}(Ω)`**, equipped with `‖u‖ = ‖u.val‖ + ‖u.grad‖`. -/
abbrev OrliczW1Phi (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) :=
  (orliczW1PhiSubmodule E Φ μ Ω).toSubmodule

namespace OrliczW1Phi

section Methods

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {Ω : Opens E}

/-- The value component `u ∈ L^Φ(Ω)` of a domain Orlicz–Sobolev function. -/
@[expose] def val (u : OrliczW1Phi E Φ μ Ω) : OrliczSpace ℝ Φ (μ.restrict Ω) := u.1.fst

/-- The weak-gradient component `∇u ∈ L^Φ(Ω; E)` of a domain Orlicz–Sobolev function. -/
@[expose] def grad (u : OrliczW1Phi E Φ μ Ω) : OrliczSpace E Φ (μ.restrict Ω) := u.1.snd

/-- Continuous linear projection extracting the value component on `OrliczW1Phi E Φ μ Ω`. -/
@[expose] def valL : OrliczW1Phi E Φ μ Ω →L[ℝ] OrliczSpace ℝ Φ (μ.restrict Ω) :=
  (WithLp.fstL 1 ℝ _ _).comp (orliczW1PhiSubmodule E Φ μ Ω).toSubmodule.subtypeL

/-- Continuous linear projection extracting the weak gradient on `OrliczW1Phi E Φ μ Ω`. -/
@[expose] def gradL : OrliczW1Phi E Φ μ Ω →L[ℝ] OrliczSpace E Φ (μ.restrict Ω) :=
  (WithLp.sndL 1 ℝ _ _).comp (orliczW1PhiSubmodule E Φ μ Ω).toSubmodule.subtypeL

@[simp] theorem valL_apply (u : OrliczW1Phi E Φ μ Ω) : valL u = OrliczW1Phi.val u := rfl

@[simp] theorem gradL_apply (u : OrliczW1Phi E Φ μ Ω) : gradL u = OrliczW1Phi.grad u := rfl

@[simp] theorem val_zero : OrliczW1Phi.val (0 : OrliczW1Phi E Φ μ Ω) = 0 := rfl

@[simp] theorem grad_zero : OrliczW1Phi.grad (0 : OrliczW1Phi E Φ μ Ω) = 0 := rfl

@[simp] theorem val_add (u v : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.val (u + v) = OrliczW1Phi.val u + OrliczW1Phi.val v := rfl

@[simp] theorem grad_add (u v : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.grad (u + v) = OrliczW1Phi.grad u + OrliczW1Phi.grad v := rfl

@[simp] theorem val_sub (u v : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.val (u - v) = OrliczW1Phi.val u - OrliczW1Phi.val v := rfl

@[simp] theorem grad_sub (u v : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.grad (u - v) = OrliczW1Phi.grad u - OrliczW1Phi.grad v := rfl

@[simp] theorem val_neg (u : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.val (-u) = -OrliczW1Phi.val u := rfl

@[simp] theorem grad_neg (u : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.grad (-u) = -OrliczW1Phi.grad u := rfl

@[simp] theorem val_smul (r : ℝ) (u : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.val (r • u) = r • OrliczW1Phi.val u := rfl

@[simp] theorem grad_smul (r : ℝ) (u : OrliczW1Phi E Φ μ Ω) :
    OrliczW1Phi.grad (r • u) = r • OrliczW1Phi.grad u := rfl

/-- Extensionality for `OrliczW1Phi` via value and weak-gradient equality in `OrliczSpace`. -/
@[ext]
theorem ext {u v : OrliczW1Phi E Φ μ Ω}
    (hval : OrliczW1Phi.val u = OrliczW1Phi.val v)
    (hgrad : OrliczW1Phi.grad u = OrliczW1Phi.grad v) :
    u = v := Subtype.ext (WithLp.ofLp_injective _ (Prod.ext hval hgrad))

/-- Construct an element of `OrliczW1Phi E Φ μ Ω` from a value–gradient pair with a weak
Fréchet derivative witness on `Ω`. -/
@[expose] def mk (u : OrliczSpace ℝ Φ (μ.restrict Ω)) (g : OrliczSpace E Φ (μ.restrict Ω))
    (h : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) : OrliczW1Phi E Φ μ Ω :=
  ⟨WithLp.toLp 1 (u, g), h⟩

@[simp] theorem val_mk (u : OrliczSpace ℝ Φ (μ.restrict Ω)) (g : OrliczSpace E Φ (μ.restrict Ω))
    (h : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    OrliczW1Phi.val (mk u g h) = u := rfl

@[simp] theorem grad_mk (u : OrliczSpace ℝ Φ (μ.restrict Ω)) (g : OrliczSpace E Φ (μ.restrict Ω))
    (h : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    OrliczW1Phi.grad (mk u g h) = g := rfl

/-- The `OrliczW1Phi` graph norm equals `‖val u‖ + ‖grad u‖`. -/
theorem norm_eq_add (u : OrliczW1Phi E Φ μ Ω) :
    ‖u‖ = ‖OrliczW1Phi.val u‖ + ‖OrliczW1Phi.grad u‖ := WithLp.prod_norm_eq_of_L1 u.1

/-- The `OrliczSpace` norm of `val u` is bounded by the `OrliczW1Phi` graph norm `‖u‖`. -/
theorem norm_val_le (u : OrliczW1Phi E Φ μ Ω) : ‖OrliczW1Phi.val u‖ ≤ ‖u‖ := by
  rw [norm_eq_add]; exact le_add_of_nonneg_right (norm_nonneg _)

/-- The `OrliczSpace` norm of `grad u` is bounded by the `OrliczW1Phi` graph norm `‖u‖`. -/
theorem norm_grad_le (u : OrliczW1Phi E Φ μ Ω) : ‖OrliczW1Phi.grad u‖ ≤ ‖u‖ := by
  rw [norm_eq_add]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- Every `u : OrliczW1Phi E Φ μ Ω` has weak Fréchet derivative `x ↦ innerSL ℝ (grad u x)`
on `Ω`. -/
theorem hasWeakFDerivOn (u : OrliczW1Phi E Φ μ Ω) :
    TauCeti.HasWeakFDerivOn μ Ω (OrliczW1Phi.val u) (fun x ↦ innerSL ℝ (OrliczW1Phi.grad u x)) :=
  u.2

/-- Completeness of `OrliczW1Phi E Φ μ Ω` without `Δ₂` assumptions. -/
instance instCompleteSpace : CompleteSpace (OrliczW1Phi E Φ μ Ω) :=
  (orliczW1PhiSubmodule E Φ μ Ω).isClosed.completeSpace_coe

/-- Separability of `OrliczW1Phi E Φ μ Ω` when `Φ` satisfies global `Δ₂`. -/
theorem separableSpace_of_satisfiesDelta2 (hΔ : SatisfiesDelta2 (toYoungFunction Φ)) :
    TopologicalSpace.SeparableSpace (OrliczW1Phi E Φ μ Ω) :=
  have _ := OrliczSpace.separableSpace_of_satisfiesDelta2 (E := ℝ) (Φ := Φ) (μ := μ.restrict Ω) hΔ
  have _ := OrliczSpace.separableSpace_of_satisfiesDelta2 (E := E) (Φ := Φ) (μ := μ.restrict Ω) hΔ
  have _ := (WithLp.prodContinuousLinearEquiv 1 ℝ (OrliczSpace ℝ Φ (μ.restrict Ω))
    (OrliczSpace E Φ (μ.restrict Ω))).symm.surjective.denseRange.separableSpace
  inferInstance

/-- Reflexivity of `OrliczW1Phi E Φ μ Ω` when both `Φ` and `nComplement Φ` satisfy `Δ₂`. -/
theorem surjective_inclusionInDoubleDual (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (OrliczW1Phi E Φ μ Ω)) :=
  (orliczW1PhiSubmodule E Φ μ Ω).surjective_inclusionInDoubleDual
    (WithLp.prod_surjective_inclusionInDoubleDual
      (OrliczSpace.surjective_inclusionInDoubleDual_of_satisfiesDelta2 hΔ hΔ_conj)
      (OrliczSpace.surjective_inclusionInDoubleDual_of_satisfiesDelta2 hΔ hΔ_conj))

private lemma ofTestFunction_hasWeakFDerivOn {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    TauCeti.HasWeakFDerivOn μ Ω
      ((memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ))
      (fun x ↦ innerSL ℝ
        (((memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace
          (fun y ↦ ∇ (φ : E → ℝ) y)) x)) :=
  ((TauCeti.hasWeakFDerivOn_testFunction (μ := μ) φ).congr_ae
    (OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction hΦ.out φ)).symm).congr_ae_deriv
    ((OrliczSpace.coeFn_toOrliczSpace (memOrlicz_gradient_testFunction hΦ.out φ)).mono
      fun x hx ↦ by simp only [hx])

private lemma ofTestFunction_val_add {Ω : Opens E} (φ ψ : 𝓓(Ω, ℝ)) :
    (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out (φ + ψ)).toOrliczSpace
        ((φ + ψ : 𝓓(Ω, ℝ)) : E → ℝ) =
      (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ) +
        (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out ψ).toOrliczSpace (ψ : E → ℝ) :=
  toOrliczSpace_congr_add (memOrlicz_testFunction hΦ.out φ)
    (memOrlicz_testFunction hΦ.out ψ) (memOrlicz_testFunction hΦ.out (φ + ψ)) (fun _ ↦ rfl)

private lemma ofTestFunction_grad_add {Ω : Opens E} (φ ψ : 𝓓(Ω, ℝ)) :
    (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out (φ + ψ)).toOrliczSpace
        (fun x ↦ ∇ ((φ + ψ : 𝓓(Ω, ℝ)) : E → ℝ) x) =
      (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace
          (fun x ↦ ∇ (φ : E → ℝ) x) +
        (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out ψ).toOrliczSpace
          (fun x ↦ ∇ (ψ : E → ℝ) x) :=
  toOrliczSpace_congr_add (memOrlicz_gradient_testFunction hΦ.out φ)
    (memOrlicz_gradient_testFunction hΦ.out ψ) (memOrlicz_gradient_testFunction hΦ.out (φ + ψ))
    fun x ↦ by
      have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
      have hψ1 : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
      simp_rw [_root_.gradient]
      rw [FunLike.coe_add,
        fderiv_add (hφ1.differentiable one_ne_zero x) (hψ1.differentiable one_ne_zero x),
        map_add]

private lemma ofTestFunction_val_smul {Ω : Opens E} (r : ℝ) (φ : 𝓓(Ω, ℝ)) :
    (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out (r • φ)).toOrliczSpace
        ((r • φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      r • (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ) :=
  toOrliczSpace_congr_smul r (memOrlicz_testFunction hΦ.out φ)
    (memOrlicz_testFunction hΦ.out (r • φ)) (fun _ ↦ rfl)

private lemma ofTestFunction_grad_smul {Ω : Opens E} (r : ℝ) (φ : 𝓓(Ω, ℝ)) :
    (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out (r • φ)).toOrliczSpace
        (fun x ↦ ∇ ((r • φ : 𝓓(Ω, ℝ)) : E → ℝ) x) =
      r • (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace
        (fun x ↦ ∇ (φ : E → ℝ) x) :=
  toOrliczSpace_congr_smul r (memOrlicz_gradient_testFunction hΦ.out φ)
    (memOrlicz_gradient_testFunction hΦ.out (r • φ)) fun x ↦ by
      have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
      rw [_root_.gradient, _root_.gradient, FunLike.coe_smul,
        fderiv_const_smul (hφ1.differentiable one_ne_zero x) r, map_smul]

end Methods

/-- Linear embedding of smooth compactly supported test functions `𝓓(Ω, ℝ)` into
`OrliczW1Phi E Φ μ Ω`. -/
def ofTestFunctionₗ (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] OrliczW1Phi E Φ μ Ω where
  toFun φ :=
    mk ((memOrlicz_testFunction hΦ.out φ).toOrliczSpace (φ : E → ℝ))
      ((memOrlicz_gradient_testFunction hΦ.out φ).toOrliczSpace (fun x ↦ ∇ (φ : E → ℝ) x))
      (ofTestFunction_hasWeakFDerivOn φ)
  map_add' φ ψ := ext (ofTestFunction_val_add φ ψ) (ofTestFunction_grad_add φ ψ)
  map_smul' r φ := ext (ofTestFunction_val_smul r φ) (ofTestFunction_grad_smul r φ)

@[simp] theorem val_ofTestFunctionₗ_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ⇑(OrliczW1Phi.val (ofTestFunctionₗ E Φ μ Ω φ)) =ᵐ[μ.restrict Ω] (φ : E → ℝ) :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction hΦ.out φ)

@[simp] theorem grad_ofTestFunctionₗ_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ⇑(OrliczW1Phi.grad (ofTestFunctionₗ E Φ μ Ω φ)) =ᵐ[μ.restrict Ω] fun x ↦ ∇ (φ : E → ℝ) x :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_gradient_testFunction hΦ.out φ)

end OrliczW1Phi

/-- **The zero-boundary Orlicz–Sobolev closed subspace `W^{1,Φ}_0(Ω)`**. -/
@[expose] def orliczW1Phi0Submodule (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) : ClosedSubmodule ℝ (OrliczW1Phi E Φ μ Ω) :=
  (LinearMap.range (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω)).closure

/-- **The zero-boundary Orlicz–Sobolev space `W^{1,Φ}_0(Ω)`**. -/
abbrev OrliczW1Phi0 (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) :=
  (orliczW1Phi0Submodule E Φ μ Ω).toSubmodule

/-- Closure induction principle for `orliczW1Phi0Submodule`: any closed subset of
`OrliczW1Phi E Φ μ Ω` containing the embedded test functions `𝓓(Ω, ℝ)` contains `W^{1,Φ}_0(Ω)`. -/
theorem orliczW1Phi0Submodule_subset_of_isClosed {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Ω : Opens E}
    {s : Set (OrliczW1Phi E Φ μ Ω)} (hs : IsClosed s)
    (h : ∀ φ : 𝓓(Ω, ℝ), OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ ∈ s) :
    (orliczW1Phi0Submodule E Φ μ Ω : Set (OrliczW1Phi E Φ μ Ω)) ⊆ s := by
  rw [orliczW1Phi0Submodule, Submodule.coe_closure, LinearMap.coe_range]
  exact closure_minimal (by rintro _ ⟨φ, rfl⟩; exact h φ) hs

namespace OrliczW1Phi0

section Methods

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Ω : Opens E}

/-- The value component `u ∈ L^Φ(Ω)` of a zero-boundary Orlicz–Sobolev function. -/
@[expose] def val (u : OrliczW1Phi0 E Φ μ Ω) : OrliczSpace ℝ Φ (μ.restrict Ω) :=
  OrliczW1Phi.val u.1

/-- The weak-gradient component `∇u ∈ L^Φ(Ω; E)` of a zero-boundary Orlicz–Sobolev function. -/
@[expose] def grad (u : OrliczW1Phi0 E Φ μ Ω) : OrliczSpace E Φ (μ.restrict Ω) :=
  OrliczW1Phi.grad u.1

/-- Continuous linear projection extracting the value component on `OrliczW1Phi0 E Φ μ Ω`. -/
@[expose] def valL : OrliczW1Phi0 E Φ μ Ω →L[ℝ] OrliczSpace ℝ Φ (μ.restrict Ω) :=
  OrliczW1Phi.valL.comp (orliczW1Phi0Submodule E Φ μ Ω).toSubmodule.subtypeL

/-- Continuous linear projection extracting the weak gradient on `OrliczW1Phi0 E Φ μ Ω`. -/
@[expose] def gradL : OrliczW1Phi0 E Φ μ Ω →L[ℝ] OrliczSpace E Φ (μ.restrict Ω) :=
  OrliczW1Phi.gradL.comp (orliczW1Phi0Submodule E Φ μ Ω).toSubmodule.subtypeL

@[simp] theorem valL_apply (u : OrliczW1Phi0 E Φ μ Ω) : valL u = OrliczW1Phi0.val u := rfl

@[simp] theorem gradL_apply (u : OrliczW1Phi0 E Φ μ Ω) : gradL u = OrliczW1Phi0.grad u := rfl

@[simp] theorem val_zero : OrliczW1Phi0.val (0 : OrliczW1Phi0 E Φ μ Ω) = 0 := rfl

@[simp] theorem grad_zero : OrliczW1Phi0.grad (0 : OrliczW1Phi0 E Φ μ Ω) = 0 := rfl

@[simp] theorem val_add (u v : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.val (u + v) = OrliczW1Phi0.val u + OrliczW1Phi0.val v := rfl

@[simp] theorem grad_add (u v : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.grad (u + v) = OrliczW1Phi0.grad u + OrliczW1Phi0.grad v := rfl

@[simp] theorem val_sub (u v : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.val (u - v) = OrliczW1Phi0.val u - OrliczW1Phi0.val v := rfl

@[simp] theorem grad_sub (u v : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.grad (u - v) = OrliczW1Phi0.grad u - OrliczW1Phi0.grad v := rfl

@[simp] theorem val_neg (u : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.val (-u) = -OrliczW1Phi0.val u := rfl

@[simp] theorem grad_neg (u : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.grad (-u) = -OrliczW1Phi0.grad u := rfl

@[simp] theorem val_smul (r : ℝ) (u : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.val (r • u) = r • OrliczW1Phi0.val u := rfl

@[simp] theorem grad_smul (r : ℝ) (u : OrliczW1Phi0 E Φ μ Ω) :
    OrliczW1Phi0.grad (r • u) = r • OrliczW1Phi0.grad u := rfl

/-- Extensionality for `OrliczW1Phi0` via value and weak-gradient equality in `OrliczSpace`. -/
@[ext]
theorem ext {u v : OrliczW1Phi0 E Φ μ Ω}
    (hval : OrliczW1Phi0.val u = OrliczW1Phi0.val v)
    (hgrad : OrliczW1Phi0.grad u = OrliczW1Phi0.grad v) :
    u = v := Subtype.ext (OrliczW1Phi.ext hval hgrad)

/-- The `OrliczW1Phi0` graph norm equals `‖val u‖ + ‖grad u‖`. -/
theorem norm_eq_add (u : OrliczW1Phi0 E Φ μ Ω) :
    ‖u‖ = ‖OrliczW1Phi0.val u‖ + ‖OrliczW1Phi0.grad u‖ := OrliczW1Phi.norm_eq_add u.1

/-- The `OrliczSpace` norm of `val u` is bounded by `‖u‖`. -/
theorem norm_val_le (u : OrliczW1Phi0 E Φ μ Ω) : ‖OrliczW1Phi0.val u‖ ≤ ‖u‖ :=
  OrliczW1Phi.norm_val_le u.1

/-- The `OrliczSpace` norm of `grad u` is bounded by `‖u‖`. -/
theorem norm_grad_le (u : OrliczW1Phi0 E Φ μ Ω) : ‖OrliczW1Phi0.grad u‖ ≤ ‖u‖ :=
  OrliczW1Phi.norm_grad_le u.1

/-- Every `u : OrliczW1Phi0 E Φ μ Ω` has weak Fréchet derivative `x ↦ innerSL ℝ (grad u x)`
on `Ω`. -/
theorem hasWeakFDerivOn (u : OrliczW1Phi0 E Φ μ Ω) :
    TauCeti.HasWeakFDerivOn μ Ω (OrliczW1Phi0.val u) (fun x ↦ innerSL ℝ (OrliczW1Phi0.grad u x)) :=
  OrliczW1Phi.hasWeakFDerivOn u.1

end Methods

/-- Linear embedding of smooth compactly supported test functions `𝓓(Ω, ℝ)` into
`OrliczW1Phi0 E Φ μ Ω`. -/
@[expose] def ofTestFunctionₗ (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] OrliczW1Phi0 E Φ μ Ω where
  toFun φ := ⟨OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ,
    Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨φ, rfl⟩)⟩
  map_add' φ ψ := Subtype.ext ((OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω).map_add φ ψ)
  map_smul' r φ := Subtype.ext ((OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω).map_smul r φ)

@[simp] theorem coe_ofTestFunctionₗ {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    (ofTestFunctionₗ E Φ μ Ω φ : OrliczW1Phi E Φ μ Ω) = OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ := rfl

section Tail

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Ω : Opens E}

/-- Smooth compactly supported test functions `𝓓(Ω, ℝ)` have dense range in
`OrliczW1Phi0 E Φ μ Ω`. -/
theorem denseRange_ofTestFunctionₗ : DenseRange (ofTestFunctionₗ E Φ μ Ω) := by
  intro u
  have hu : (u : OrliczW1Phi E Φ μ Ω) ∈
      closure (Set.range (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω)) := u.2
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
    ← Set.range_comp]
  exact hu

/-- Completeness of `OrliczW1Phi0 E Φ μ Ω` without `Δ₂` assumptions. -/
instance instCompleteSpace : CompleteSpace (OrliczW1Phi0 E Φ μ Ω) :=
  (orliczW1Phi0Submodule E Φ μ Ω).isClosed.completeSpace_coe

/-- Separability of `OrliczW1Phi0 E Φ μ Ω` when `Φ` satisfies global `Δ₂`. -/
theorem separableSpace_of_satisfiesDelta2 (hΔ : SatisfiesDelta2 (toYoungFunction Φ)) :
    TopologicalSpace.SeparableSpace (OrliczW1Phi0 E Φ μ Ω) :=
  have _ := OrliczW1Phi.separableSpace_of_satisfiesDelta2 (E := E) (Φ := Φ) (μ := μ) (Ω := Ω) hΔ
  inferInstance

/-- Reflexivity of `OrliczW1Phi0 E Φ μ Ω` when both `Φ` and `nComplement Φ` satisfy `Δ₂`. -/
theorem surjective_inclusionInDoubleDual (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (OrliczW1Phi0 E Φ μ Ω)) :=
  (orliczW1Phi0Submodule E Φ μ Ω).surjective_inclusionInDoubleDual
    (OrliczW1Phi.surjective_inclusionInDoubleDual hΔ hΔ_conj)

end Tail

end OrliczW1Phi0

end DomainOrliczSobolev

section OrliczPoincareAndGradSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

private lemma eq_zero_of_support_subset_Icc {g : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (hsupp : Function.support g ⊆ Icc a b) : g a = 0 := by
  refine tendsto_nhds_unique (f := g) (l := 𝓝[<] a) hg.continuousAt.continuousWithinAt.tendsto
    (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_contra h; exact absurd (hsupp (Function.mem_support.2 fun h' ↦ h h'.symm)).1 (not_le.2 ht)

private lemma lintegral_ofReal_comp_div_le_of_support_subset_Icc {g g' : ℝ → ℝ} {a b r : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hsupp : Function.support g ⊆ Icc a b) (hab : a < b) (hr : 0 < r) :
    ∫⁻ t, ENNReal.ofReal (Φ (|g t| / ((b - a) * r))) ≤
      ∫⁻ t, ENNReal.ofReal (Φ (|g' t| / r)) := by
  have hga : g a = 0 :=
    eq_zero_of_support_subset_Icc (continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt) hsupp
  have hba : 0 < b - a := sub_pos.2 hab
  have hsupp_ioc : Function.support (fun t ↦ ENNReal.ofReal (Φ (|g t| / ((b - a) * r)))) ⊆
      Ioc a b := fun t ht ↦ by
    have hgt : g t ≠ 0 := fun h ↦ ht (by simp [h, hΦ.out.map_zero])
    have hm := hsupp (Function.mem_support.2 hgt)
    exact ⟨hm.1.lt_of_ne fun h ↦ hgt (h ▸ hga), hm.2⟩
  have hpt : ∀ t ∈ Ioc a b,
      ENNReal.ofReal (Φ (|g t| / ((b - a) * r))) ≤
        ENNReal.ofReal ((b - a)⁻¹ * ∫ s in Ioc a b, Φ (|g' s| / r)) := fun t ht ↦ by
    have hint_val : ∫ s in a..t, g' s = g t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s)
        (hg'.intervalIntegrable a t), hga, sub_zero]
    have hnorm : |g t| ≤ ∫ s in a..t, |g' s| := by
      calc |g t| = ‖∫ s in a..t, g' s‖ := by rw [hint_val, Real.norm_eq_abs]
        _ ≤ ∫ s in a..t, ‖g' s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1.le
        _ = ∫ s in a..t, |g' s| := by simp [Real.norm_eq_abs]
    have hint_mono : ∫ s in a..t, |g' s| ≤ ∫ s in a..b, |g' s| :=
      intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hg'.abs.intervalIntegrable a b)
    have hdiv_le : |g t| / ((b - a) * r) ≤ ⨍ s in Ioc a b, (|g' s| / r) := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_div, smul_eq_mul,
        div_le_iff₀ (mul_pos hba hr)]
      have h1 : (∫ s in a..b, |g' s|) ≤ (b - a)⁻¹ * ((∫ s in a..b, |g' s|) / r) *
          ((b - a) * r) := by
        have : (b - a)⁻¹ * ((∫ s in a..b, |g' s|) / r) * ((b - a) * r) =
            ∫ s in a..b, |g' s| := by field_simp [hba.ne', hr.ne']
        linarith
      exact (hnorm.trans hint_mono).trans h1
    have hjensen : Φ (⨍ s in Ioc a b, (|g' s| / r)) ≤
        (b - a)⁻¹ * ∫ s in Ioc a b, Φ (|g' s| / r) := by
      have h := hΦ.out.convexOn.map_set_average_le hΦ.out.continuous.continuousOn isClosed_univ
        (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.2 hba).ne')
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (Eventually.of_forall fun _ ↦ mem_univ _)
        (hg'.abs.div_const r).integrableOn_Ioc
        (hΦ.out.continuous.comp (hg'.abs.div_const r)).integrableOn_Ioc
      rwa [setAverage_eq (f := fun s ↦ Φ (|g' s| / r)), Real.volume_real_Ioc_of_le hab.le,
        smul_eq_mul] at h
    refine ENNReal.ofReal_le_ofReal
      ((hΦ.out.strictMonoOn_Ici.monotoneOn (div_nonneg (abs_nonneg _) (mul_pos hba hr).le)
        ?_ hdiv_le).trans hjensen)
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) hr.le)
  calc ∫⁻ t, ENNReal.ofReal (Φ (|g t| / ((b - a) * r)))
      = ∫⁻ t in Ioc a b, ENNReal.ofReal (Φ (|g t| / ((b - a) * r))) :=
        (setLIntegral_eq_of_support_subset hsupp_ioc).symm
    _ ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal ((b - a)⁻¹ * ∫ s in Ioc a b, Φ (|g' s| / r)) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
    _ = ENNReal.ofReal (∫ s in Ioc a b, Φ (|g' s| / r)) := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul hba.le,
          ← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]
    _ = ∫⁻ s in Ioc a b, ENNReal.ofReal (Φ (|g' s| / r)) :=
        ofReal_integral_eq_lintegral_ofReal
          (hΦ.out.continuous.comp (hg'.abs.div_const r)).integrableOn_Ioc
          (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)
    _ ≤ ∫⁻ s, ENNReal.ofReal (Φ (|g' s| / r)) := setLIntegral_le_lintegral _ _

private def poincareChart {n : ℕ} (z : ℝ × (Fin n → ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm z)

private lemma poincareChart_eq_add_smul {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    poincareChart (t, y) =
      WithLp.toLp 2 ((0 : Fin (n + 1)).insertNth (0 : ℝ) y) +
        t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  have hpi : (0 : Fin (n + 1)).insertNth t y =
      (0 : Fin (n + 1)).insertNth (0 : ℝ) y + t • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
    funext j; refine Fin.succAboveCases 0 ?_ ?_ j <;> simp
  simpa [poincareChart, MeasurableEquiv.piFinSuccAbove_symm_apply] using
    congrArg (WithLp.toLp 2) hpi

private lemma measurePreserving_poincareChart {n : ℕ} :
    MeasurePreserving (poincareChart (n := n)) (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm

private lemma testFunction_norm_val_le_of_subset_ball [Nontrivial E]
    {Ω : Opens E} {c : E} {R : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.ball c R) (φ : 𝓓(Ω, ℝ)) :
    ‖(memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ)‖ ≤
      2 * R * ‖(memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace
        (fun x ↦ ∇ (φ : E → ℝ) x)‖ := by
  rcases le_or_gt R 0 with hR | hR
  · have hμ0 : μ.restrict (Ω : Set E) = 0 := by
      rw [subset_empty_iff.1 (hΩ.trans (Metric.ball_eq_empty.2 hR).subset), Measure.restrict_empty]
    simp [OrliczSpace.norm_def, luxemburgNorm_def, hμ0]
  set u_orlicz := (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ)
  set g_orlicz := (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace
    (fun x ↦ ∇ (φ : E → ℝ) x)
  let n : ℕ := Module.finrank ℝ E - 1
  have hn : Module.finrank ℝ E = n + 1 := (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hn)).repr
  let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ (φ : E → ℝ) (e.symm y)
  have hu_cd : ContDiff ℝ 1 u :=
    (φ.contDiff.of_le (by simp)).comp e.symm.toContinuousLinearEquiv.contDiff
  let a : ℝ := (e c) 0 - R; let b_end : ℝ := (e c) 0 + R
  have hab : a < b_end := by dsimp [a, b_end]; linarith
  have hba_eq : b_end - a = 2 * R := by dsimp [a, b_end]; ring
  have hsupp_u : ∀ y ∈ Function.support u, y 0 ∈ Icc a b_end := fun y hy ↦ by
    have hdist : dist y (e c) < R := by
      have hmem : e.symm y ∈ Metric.ball c R := hΩ (φ.tsupport_subset (subset_tsupport _ hy))
      rw [← e.symm.isometry.dist_eq y (e c), e.symm_apply_apply]
      exact Metric.mem_ball.1 hmem
    have h0 : |y 0 - (e c) 0| < R := by
      calc |y 0 - (e c) 0| = ‖(y - e c) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖y - e c‖ := PiLp.norm_apply_le _ 0
        _ < R := by simpa [dist_eq_norm] using hdist
    rw [abs_lt] at h0; exact ⟨by dsimp [a]; linarith, by dsimp [b_end]; linarith⟩
  have hmod_le : ∀ r : ℝ, 0 < r →
      ∫⁻ x, ENNReal.ofReal (Φ (|(φ : E → ℝ) x| / (2 * R * r))) ∂(μ.restrict Ω) ≤
        ∫⁻ x, ENNReal.ofReal (Φ (‖∇ (φ : E → ℝ) x‖ / r)) ∂(μ.restrict Ω) := fun r hr ↦ by
    have _ : Measure.IsAddHaarMeasure (μ.map e) :=
      e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
    let cHaar : ℝ≥0 := Measure.addHaarScalarFactor (μ.map e) volume
    have hmap : μ.map e = (cHaar : ℝ≥0∞) • volume := Measure.isAddLeftInvariant_eq_smul _ _
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    have hvol_le : ∫⁻ y, ENNReal.ofReal (Φ (|u y| / (2 * R * r))) ∂volume ≤
        ∫⁻ y, ENNReal.ofReal (Φ (‖fderiv ℝ u y‖ / r)) ∂volume := by
      have hm1 : Measurable fun y ↦ ENNReal.ofReal (Φ (|u y| / (2 * R * r))) :=
        (ENNReal.continuous_ofReal.comp (hΦ.out.continuous.comp
          (hu_cd.continuous.abs.div_const _))).measurable
      have hm2 : Measurable fun y ↦ ENNReal.ofReal (Φ (‖fderiv ℝ u y‖ / r)) :=
        (ENNReal.continuous_ofReal.comp (hΦ.out.continuous.comp
          ((hu_cd.continuous_fderiv one_ne_zero).norm.div_const _))).measurable
      rw [← MeasurePreserving.lintegral_comp (measurePreserving_poincareChart (n := n)) hm1,
        ← MeasurePreserving.lintegral_comp (measurePreserving_poincareChart (n := n)) hm2]
      have hm1' : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (Φ (|u (poincareChart z)| / (2 * R * r))))
          (volume.prod volume) := (hm1.comp measurePreserving_poincareChart.measurable).aemeasurable
      have hm2' : AEMeasurable
          (fun z : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (Φ (‖fderiv ℝ u (poincareChart z)‖ / r)))
          (volume.prod volume) := (hm2.comp measurePreserving_poincareChart.measurable).aemeasurable
      rw [lintegral_prod_symm _ hm1', lintegral_prod_symm _ hm2']
      refine lintegral_mono fun z ↦ ?_
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ u (poincareChart (s, z)))
          (fderiv ℝ u (poincareChart (t, z)) e₀) t := fun t ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ poincareChart (s, z)) e₀ t := by
          simp only [poincareChart_eq_add_smul]
          simpa [e₀] using ((hasDerivAt_id t).smul_const e₀).const_add
            (WithLp.toLp 2 ((0 : Fin (n + 1)).insertNth (0 : ℝ) z))
        exact ((hu_cd.differentiable one_ne_zero).differentiableAt).hasFDerivAt.comp_hasDerivAt
          t hd
      have hderiv_cont : Continuous fun t : ℝ ↦ fderiv ℝ u (poincareChart (t, z)) e₀ :=
        ((hu_cd.continuous_fderiv one_ne_zero).comp
          (by simp only [poincareChart_eq_add_smul]; fun_prop)).clm_apply continuous_const
      have h1d := lintegral_ofReal_comp_div_le_of_support_subset_Icc (Φ := Φ) hderiv hderiv_cont
        (fun t ht ↦ by simpa [poincareChart] using hsupp_u _ (Function.mem_support.2 ht)) hab hr
      rw [hba_eq] at h1d
      refine h1d.trans (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_)
      refine (@IsNFunction.strictMonoOn_Ici Φ hΦ.out).monotoneOn
        (div_nonneg (abs_nonneg _) hr.le) (div_nonneg (norm_nonneg _) hr.le)
        (div_le_div_of_nonneg_right ?_ hr.le)
      simpa [e₀] using (fderiv ℝ u (poincareChart (t, z))).le_opNorm e₀
    have hgrad_norm : ∀ x : E, ‖fderiv ℝ u (e x)‖ = ‖∇ (φ : E → ℝ) x‖ := fun x ↦ by
      have hcomp : u = (φ : E → ℝ) ∘ e.symm := rfl
      have hcd1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
      have hfe : fderiv ℝ (e.symm : EuclideanSpace ℝ (Fin (n + 1)) → E) (e x) =
          (e.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E) :=
        e.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
      rw [hcomp, fderiv_comp _ (hcd1.differentiable one_ne_zero (e.symm (e x)))
        e.symm.toContinuousLinearEquiv.differentiableAt, e.symm_apply_apply, hfe]
      simpa [_root_.gradient] using
        (fderiv ℝ (φ : E → ℝ) x).opNorm_comp_linearIsometryEquiv e.symm
    have hmap1 : ∫⁻ y, ENNReal.ofReal (Φ (|u y| / (2 * R * r))) ∂(μ.map e) =
        ∫⁻ x, ENNReal.ofReal (Φ (|(φ : E → ℝ) x| / (2 * R * r))) ∂μ := by
      change ∫⁻ y, (ENNReal.ofReal ∘ Φ ∘ fun y ↦ |u y| / (2 * R * r)) y ∂(μ.map e) = _
      rw [lintegral_map (ENNReal.continuous_ofReal.comp (hΦ.out.continuous.comp
        (hu_cd.continuous.abs.div_const _))).measurable e.continuous.measurable]
      exact lintegral_congr fun x ↦ by simp [u]
    have hmap2 : ∫⁻ y, ENNReal.ofReal (Φ (‖fderiv ℝ u y‖ / r)) ∂(μ.map e) =
        ∫⁻ x, ENNReal.ofReal (Φ (‖∇ (φ : E → ℝ) x‖ / r)) ∂μ := by
      change ∫⁻ y, (ENNReal.ofReal ∘ Φ ∘ fun y ↦ ‖fderiv ℝ u y‖ / r) y ∂(μ.map e) = _
      rw [lintegral_map (ENNReal.continuous_ofReal.comp (hΦ.out.continuous.comp
        ((hu_cd.continuous_fderiv one_ne_zero).norm.div_const r))).measurable
        e.continuous.measurable]
      exact lintegral_congr fun x ↦ by dsimp only [Function.comp_apply]; rw [hgrad_norm x]
    calc ∫⁻ x, ENNReal.ofReal (Φ (|(φ : E → ℝ) x| / (2 * R * r))) ∂(μ.restrict Ω)
        ≤ ∫⁻ x, ENNReal.ofReal (Φ (|(φ : E → ℝ) x| / (2 * R * r))) ∂μ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = (cHaar : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (Φ (|u y| / (2 * R * r))) ∂volume := by
          rw [← hmap1, hmap, lintegral_smul_measure]; rfl
      _ ≤ (cHaar : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal (Φ (‖fderiv ℝ u y‖ / r)) ∂volume :=
          mul_le_mul_of_nonneg_left hvol_le zero_le
      _ = ∫⁻ x, ENNReal.ofReal (Φ (‖∇ (φ : E → ℝ) x‖ / r)) ∂μ := by
          rw [← hmap2, hmap, lintegral_smul_measure]; rfl
      _ = ∫⁻ x in Ω, ENNReal.ofReal (Φ (‖∇ (φ : E → ℝ) x‖ / r)) ∂μ := by
          refine (setLIntegral_eq_of_support_subset fun x hx ↦ ?_).symm
          by_contra hxΩ
          have hfd : fderiv ℝ (φ : E → ℝ) x = 0 :=
            Function.notMem_support.1 fun h ↦ hxΩ (φ.tsupport_subset (support_fderiv_subset ℝ h))
          simp [_root_.gradient, hfd, hΦ.out.map_zero] at hx
  let R₂ : ℝ≥0 := ⟨2 * R, by positivity⟩
  have hR₂_pos : (0 : ℝ≥0) < R₂ := NNReal.coe_pos.1 (by change (0 : ℝ) < 2 * R; positivity)
  refine le_of_forall_pos_le_add fun (ε : ℝ) (hε : 0 < ε) ↦ ?_
  let εnn : ℝ≥0 := ⟨ε / (2 * R), div_nonneg hε.le (by positivity)⟩
  let r : ℝ≥0 := ‖g_orlicz‖₊ + εnn
  have hr_pos : (0 : ℝ≥0) < r := add_pos_of_nonneg_of_pos zero_le (div_pos hε (by positivity))
  have hg_int : ∫⁻ x, toYoungFunction Φ (‖g_orlicz x‖₊ / r) ∂(μ.restrict Ω) ≤ 1 := by
    refine (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
      (OrliczSpace.aestronglyMeasurable g_orlicz) hr_pos).1 ?_
    rw [← OrliczSpace.enorm_def g_orlicz, eNorm_eq_nnNorm, ENNReal.coe_le_coe]; exact le_self_add
  have hu_int : ∫⁻ x, toYoungFunction Φ (‖u_orlicz x‖₊ / (R₂ * r)) ∂(μ.restrict Ω) ≤ 1 := by
    have hcongr1 : (fun x ↦ toYoungFunction Φ (‖u_orlicz x‖₊ / (R₂ * r))) =ᵐ[μ.restrict Ω]
        fun x ↦ ENNReal.ofReal (Φ (|(φ : E → ℝ) x| / (2 * R * (r : ℝ)))) :=
      (OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ)).mono
        fun x hx ↦ by
          dsimp only; rw [toYoungFunction_apply, NNReal.coe_div, NNReal.coe_mul, coe_nnNorm, hx,
            Real.norm_eq_abs]; rfl
    have hcongr2 : (fun x ↦ ENNReal.ofReal (Φ (‖∇ (φ : E → ℝ) x‖ / (r : ℝ)))) =ᵐ[μ.restrict Ω]
        fun x ↦ toYoungFunction Φ (‖g_orlicz x‖₊ / r) :=
      (OrliczSpace.coeFn_toOrliczSpace
        (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ)).mono fun x hx ↦ by
          dsimp only; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, hx]
    rw [lintegral_congr_ae hcongr1]
    exact (hmod_le (r : ℝ) (NNReal.coe_pos.2 hr_pos)).trans
      ((lintegral_congr_ae hcongr2).trans_le hg_int)
  have hu_le := (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
    (OrliczSpace.aestronglyMeasurable u_orlicz) (mul_pos hR₂_pos hr_pos)).2 hu_int
  rw [← OrliczSpace.enorm_def u_orlicz, eNorm_eq_nnNorm, ENNReal.coe_le_coe] at hu_le
  have h1 : (‖u_orlicz‖ : ℝ) ≤ ((R₂ * r : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hu_le
  change (‖u_orlicz‖ : ℝ) ≤ (2 * R) * (‖g_orlicz‖ + ε / (2 * R)) at h1
  exact h1.trans_eq (by field_simp [hR.ne'])

/-- **Unconditional Orlicz–Poincaré inequality on balls**. -/
theorem OrliczW1Phi0.norm_val_le_of_subset_ball [Nontrivial E] {Ω : Opens E}
    {c : E} {R : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.ball c R) (u : OrliczW1Phi0 E Φ μ Ω) :
    ‖OrliczW1Phi0.val u‖ ≤ 2 * R * ‖OrliczW1Phi0.grad u‖ :=
  orliczW1Phi0Submodule_subset_of_isClosed
    (isClosed_le OrliczW1Phi.valL.continuous.norm
      (continuous_const.mul OrliczW1Phi.gradL.continuous.norm))
    (fun φ ↦ testFunction_norm_val_le_of_subset_ball hΩ φ)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)

/-- **Unconditional Orlicz–Poincaré inequality on bounded open sets**. -/
theorem OrliczW1Phi0.exists_poincare_const [Nontrivial E] {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C > 0, ∀ u : OrliczW1Phi0 E Φ μ Ω, ‖OrliczW1Phi0.val u‖ ≤ C * ‖OrliczW1Phi0.grad u‖ := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1 + 1
  have hball : (Ω : Set E) ⊆ Metric.ball (0 : E) R :=
    hR₀.trans (Metric.closedBall_subset_ball (lt_of_le_of_lt (le_max_left R₀ 1)
      (lt_add_of_pos_right _ zero_lt_one)))
  exact ⟨2 * R, by dsimp [R]; positivity, fun u ↦ OrliczW1Phi0.norm_val_le_of_subset_ball hball u⟩

end OrliczPoincareAndGradSpace

/-- **The gradient-normed zero-boundary Orlicz–Sobolev space `W^{1,Φ}_{0,∇}(Ω)`**. -/
structure OrliczW1Phi0Grad (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Opens E) where
  /-- Underlying element of `OrliczW1Phi0 E Φ μ Ω`. -/
  toOrliczW1Phi0 : OrliczW1Phi0 E Φ μ Ω

namespace OrliczW1Phi0Grad

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Ω : Opens E}

/-- Extensionality for `OrliczW1Phi0Grad` via equality of the underlying `OrliczW1Phi0` element. -/
@[ext]
theorem ext {u v : OrliczW1Phi0Grad E Φ μ Ω} (h : u.toOrliczW1Phi0 = v.toOrliczW1Phi0) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact h

/-- Seminormed additive group structure on `OrliczW1Phi0Grad E Φ μ Ω` with `‖u‖ = ‖grad u‖`. -/
instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (OrliczW1Phi0Grad E Φ μ Ω) where
  add u v := ⟨u.toOrliczW1Phi0 + v.toOrliczW1Phi0⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toOrliczW1Phi0⟩
  sub u v := ⟨u.toOrliczW1Phi0 - v.toOrliczW1Phi0⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  nsmul n a := ⟨n • a.toOrliczW1Phi0⟩
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.toOrliczW1Phi0⟩
  zsmul_zero' a := ext (SubNegMonoid.zsmul_zero' a.toOrliczW1Phi0)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toOrliczW1Phi0)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toOrliczW1Phi0)
  norm u := ‖OrliczW1Phi0.grad u.toOrliczW1Phi0‖
  dist u v := ‖OrliczW1Phi0.grad u.toOrliczW1Phi0 - OrliczW1Phi0.grad v.toOrliczW1Phi0‖
  dist_self u := by simp
  dist_comm u v := norm_sub_rev _ _
  dist_triangle u v w := norm_sub_le_norm_sub_add_norm_sub _ _ _
  dist_eq u v := by
    change ‖OrliczW1Phi0.grad u.toOrliczW1Phi0 - OrliczW1Phi0.grad v.toOrliczW1Phi0‖ =
      ‖OrliczW1Phi0.grad (-u.toOrliczW1Phi0 + v.toOrliczW1Phi0)‖
    rw [OrliczW1Phi0.grad_add, OrliczW1Phi0.grad_neg, ← sub_eq_neg_add]
    exact norm_sub_rev _ _
  edist_dist u v := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm

/-- Definitional formula `‖u‖ = ‖OrliczW1Phi0.grad u.toOrliczW1Phi0‖` on `OrliczW1Phi0Grad`. -/
theorem norm_def (u : OrliczW1Phi0Grad E Φ μ Ω) :
    ‖u‖ = ‖OrliczW1Phi0.grad u.toOrliczW1Phi0‖ := rfl

/-- Real scalar multiplication on `OrliczW1Phi0Grad E Φ μ Ω`. -/
instance instSMul : SMul ℝ (OrliczW1Phi0Grad E Φ μ Ω) where
  smul r u := ⟨r • u.toOrliczW1Phi0⟩

@[simp] theorem toOrliczW1Phi0_zero : (0 : OrliczW1Phi0Grad E Φ μ Ω).toOrliczW1Phi0 = 0 := rfl

@[simp] theorem toOrliczW1Phi0_add (u v : OrliczW1Phi0Grad E Φ μ Ω) :
    (u + v).toOrliczW1Phi0 = u.toOrliczW1Phi0 + v.toOrliczW1Phi0 := rfl

@[simp] theorem toOrliczW1Phi0_sub (u v : OrliczW1Phi0Grad E Φ μ Ω) :
    (u - v).toOrliczW1Phi0 = u.toOrliczW1Phi0 - v.toOrliczW1Phi0 := rfl

@[simp] theorem toOrliczW1Phi0_neg (u : OrliczW1Phi0Grad E Φ μ Ω) :
    (-u).toOrliczW1Phi0 = -u.toOrliczW1Phi0 := rfl

@[simp] theorem toOrliczW1Phi0_smul (r : ℝ) (u : OrliczW1Phi0Grad E Φ μ Ω) :
    (r • u).toOrliczW1Phi0 = r • u.toOrliczW1Phi0 := rfl

/-- Real normed vector space structure on `OrliczW1Phi0Grad E Φ μ Ω`. -/
instance instNormedSpace : NormedSpace ℝ (OrliczW1Phi0Grad E Φ μ Ω) where
  smul r u := ⟨r • u.toOrliczW1Phi0⟩
  one_smul a := ext (one_smul ℝ a.toOrliczW1Phi0)
  mul_smul r s a := ext (mul_smul r s a.toOrliczW1Phi0)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.toOrliczW1Phi0 b.toOrliczW1Phi0)
  add_smul r s a := ext (add_smul r s a.toOrliczW1Phi0)
  zero_smul a := ext (zero_smul ℝ a.toOrliczW1Phi0)
  norm_smul_le r u := norm_smul_le r (OrliczW1Phi0.grad u.toOrliczW1Phi0)

/-- The `NormedAddCommGroup` structure on `OrliczW1Phi0Grad E Φ μ Ω` for bounded `Ω` and
nontrivial `E`, induced via the unconditional Orlicz–Poincaré inequality. -/
@[instance_reducible]
def normedAddCommGroup [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E)) :
    NormedAddCommGroup (OrliczW1Phi0Grad E Φ μ Ω) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero := fun {u v} huv ↦ by
      have hdist : ‖u - v‖ = 0 := huv
      rw [norm_def, toOrliczW1Phi0_sub, OrliczW1Phi0.grad_sub] at hdist
      obtain ⟨C, _, hP⟩ := OrliczW1Phi0.exists_poincare_const (E := E) (Φ := Φ) (μ := μ) hΩ
      have hval : ‖OrliczW1Phi0.val (u - v).toOrliczW1Phi0‖ = 0 := by
        have h1 := hP (u - v).toOrliczW1Phi0
        rw [toOrliczW1Phi0_sub, OrliczW1Phi0.grad_sub, hdist, mul_zero] at h1
        exact le_antisymm h1 (norm_nonneg _)
      have hgrad : OrliczW1Phi0.grad (u - v).toOrliczW1Phi0 = 0 := by
        rw [toOrliczW1Phi0_sub, OrliczW1Phi0.grad_sub]
        exact sub_eq_zero.2 (eq_of_norm_sub_eq_zero hdist)
      exact sub_eq_zero.1 (ext (OrliczW1Phi0.ext (norm_eq_zero.1 hval) hgrad)) }

/-- Typeclass instance equipping `OrliczW1Phi0Grad E Φ μ Ω` with `NormedAddCommGroup` on bounded
`Ω`. -/
instance instNormedAddCommGroup [Nontrivial E] [hΩ : Fact (Bornology.IsBounded (Ω : Set E))] :
    NormedAddCommGroup (OrliczW1Phi0Grad E Φ μ Ω) := normedAddCommGroup hΩ.out

/-- The gradient norm on `OrliczW1Phi0Grad` is bounded above by the `OrliczW1Phi0` graph norm. -/
theorem norm_le_norm_toOrliczW1Phi0 (u : OrliczW1Phi0Grad E Φ μ Ω) :
    ‖u‖ ≤ ‖u.toOrliczW1Phi0‖ := OrliczW1Phi0.norm_grad_le u.toOrliczW1Phi0

/-- On bounded `Ω` in nontrivial `E`, the full `OrliczW1Phi0` graph norm is bounded by `C * ‖u‖`. -/
theorem norm_toOrliczW1Phi0_le [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C > 0, ∀ u : OrliczW1Phi0Grad E Φ μ Ω, ‖u.toOrliczW1Phi0‖ ≤ C * ‖u‖ := by
  obtain ⟨C₀, _, hP⟩ := OrliczW1Phi0.exists_poincare_const (E := E) (Φ := Φ) (μ := μ) hΩ
  refine ⟨C₀ + 1, by linarith, fun u ↦ ?_⟩
  rw [OrliczW1Phi0.norm_eq_add, norm_def]; linarith [hP u.toOrliczW1Phi0]

/-- Canonical continuous linear equivalence between `OrliczW1Phi0Grad E Φ μ Ω` and
`OrliczW1Phi0 E Φ μ Ω` on a bounded domain `Ω` in a nontrivial ambient space `E`. -/
@[expose] def toOrliczW1Phi0CLE [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E)) :
    OrliczW1Phi0Grad E Φ μ Ω ≃L[ℝ] OrliczW1Phi0 E Φ μ Ω :=
  let e_lin : OrliczW1Phi0Grad E Φ μ Ω ≃ₗ[ℝ] OrliczW1Phi0 E Φ μ Ω :=
    { toFun := toOrliczW1Phi0, invFun := mk, left_inv := fun ⟨_⟩ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLinearEquiv := e_lin
    continuous_toFun := by
      obtain ⟨C, _, hC⟩ := norm_toOrliczW1Phi0_le (E := E) (Φ := Φ) (μ := μ) hΩ
      exact AddMonoidHomClass.continuous_of_bound e_lin.toAddMonoidHom C hC
    continuous_invFun := AddMonoidHomClass.continuous_of_bound e_lin.symm.toAddMonoidHom 1
      fun u ↦ by rw [one_mul]; exact OrliczW1Phi0.norm_grad_le u }

@[simp] theorem toOrliczW1Phi0CLE_apply [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : OrliczW1Phi0Grad E Φ μ Ω) : toOrliczW1Phi0CLE hΩ u = u.toOrliczW1Phi0 := rfl

@[simp] theorem toOrliczW1Phi0CLE_symm_apply [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : OrliczW1Phi0 E Φ μ Ω) : (toOrliczW1Phi0CLE hΩ).symm u = ⟨u⟩ := rfl

/-- Completeness of `OrliczW1Phi0Grad E Φ μ Ω` on a bounded domain `Ω` in nontrivial `E`. -/
theorem completeSpace [Nontrivial E] (hΩ : Bornology.IsBounded (Ω : Set E)) :
    CompleteSpace (OrliczW1Phi0Grad E Φ μ Ω) := by
  let _ := normedAddCommGroup (E := E) (Φ := Φ) (μ := μ) hΩ
  let e := toOrliczW1Phi0CLE (E := E) (Φ := Φ) (μ := μ) hΩ
  exact ({ toEquiv := e.toEquiv
           uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
           uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous } :
    OrliczW1Phi0Grad E Φ μ Ω ≃ᵤ OrliczW1Phi0 E Φ μ Ω).completeSpace_iff.2 inferInstance

/-- Typeclass instance equipping `OrliczW1Phi0Grad E Φ μ Ω` with `CompleteSpace` on bounded `Ω`. -/
instance instCompleteSpace [Nontrivial E] [hΩ : Fact (Bornology.IsBounded (Ω : Set E))] :
    CompleteSpace (OrliczW1Phi0Grad E Φ μ Ω) := completeSpace hΩ.out

/-- Separability of `OrliczW1Phi0Grad E Φ μ Ω` on bounded `Ω` when `Φ` satisfies global `Δ₂`. -/
theorem separableSpace_of_satisfiesDelta2 [Nontrivial E]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hΔ : SatisfiesDelta2 (toYoungFunction Φ)) :
    TopologicalSpace.SeparableSpace (OrliczW1Phi0Grad E Φ μ Ω) := by
  let _ := OrliczW1Phi0.separableSpace_of_satisfiesDelta2 (E := E) (Φ := Φ) (μ := μ) (Ω := Ω) hΔ
  let e := toOrliczW1Phi0CLE (E := E) (Φ := Φ) (μ := μ) hΩ
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- Reflexivity of `OrliczW1Phi0Grad E Φ μ Ω` on bounded `Ω` under bilateral `Δ₂`. -/
theorem surjective_inclusionInDoubleDual [Nontrivial E]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ_conj : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (OrliczW1Phi0Grad E Φ μ Ω)) := by
  let _ := normedAddCommGroup (E := E) (Φ := Φ) (μ := μ) hΩ
  exact (toOrliczW1Phi0CLE (E := E) (Φ := Φ) (μ := μ) hΩ).surjective_inclusionInDoubleDual_iff.2
    (OrliczW1Phi0.surjective_inclusionInDoubleDual hΔ hΔ_conj)

end OrliczW1Phi0Grad

section NonVacuityWitnesses

/-- Concrete $N$-function `Φ(t) = |t| ^ (3 / 2 : ℝ) / (3 / 2 : ℝ)` on `ℝ`. -/
theorem rpow_three_halves_orlicz_properties :
    let Φ : ℝ → ℝ := fun t ↦ |t| ^ (3 / 2 : ℝ) / (3 / 2 : ℝ)
    IsNFunction Φ ∧ HasScalingBounds Φ (3 / 2) (3 / 2) ∧
      SatisfiesDelta2 (toYoungFunction Φ) ∧
      SatisfiesDelta2 (toYoungFunction (nComplement Φ)) ∧
      (∀ t : ℝ, (2 / 3 : ℝ) * |t| ^ (3 / 2 : ℝ) ≤ Φ t) := by
  intro Φ
  have hp : (1 : ℝ) < 3 / 2 := by norm_num
  have hΦ : IsNFunction Φ := isNFunction_rpow_div hp
  have hsc : HasScalingBounds Φ (3 / 2) (3 / 2) := by
    rw [show Φ = nFunctionOfDensity (fun s : ℝ ↦ s ^ ((3 / 2 : ℝ) - 2)) from
      funext fun t ↦ (nFunctionOfDensity_rpow_sub_two hp t).symm]
    exact (isNFunctionDensity_rpow_sub_two hp).hasScalingBounds (by norm_num) le_rfl
      (hasSimonenkoBounds_rpow_sub_two hp)
  refine ⟨hΦ, hsc, hsc.satisfiesDelta2 hΦ le_rfl,
    (hsc.hasScalingBounds_nComplement hΦ hp le_rfl).satisfiesDelta2 hΦ.nComplement le_rfl,
    fun t ↦ by dsimp [Φ]; linarith⟩

/-- Positive witness: nontriviality of `OrliczW1Phi0` and `OrliczW1Phi0Grad` on the unit ball. -/
theorem exists_nontrivial_orliczW1Phi0_and_grad
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    Nontrivial (OrliczW1Phi0 (EuclideanSpace ℝ (Fin 2)) Φ volume Ω) ∧
      Nontrivial (OrliczW1Phi0Grad (EuclideanSpace ℝ (Fin 2)) Φ volume Ω) := by
  intro Ω
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hts : tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [tsupport, b.support_eq]
    exact Subset.trans Metric.closure_ball_subset_closedBall
      (Metric.closedBall_subset_ball (by norm_num))
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hts⟩
  let u := OrliczW1Phi0.ofTestFunctionₗ (EuclideanSpace ℝ (Fin 2)) Φ volume Ω φ
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hval0 : OrliczW1Phi0.val u = 0 := by rw [hu0]; rfl
    have hae : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [OrliczW1Phi.val_ofTestFunctionₗ_ae (Φ := Φ) φ,
        OrliczSpace.coeFn_zero (E := ℝ) (Φ := Φ)
          (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2
      change (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0
      rw [← hx1, show OrliczW1Phi.val (OrliczW1Phi.ofTestFunctionₗ _ Φ volume Ω φ) =
        OrliczW1Phi0.val u from rfl, hval0, hx2, Pi.zero_apply]
    have hpos_open : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {x | (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 0}) :=
      Ω.isOpen.inter (φ.continuous.isOpen_support)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
          {x | (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 0} := by
      refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
      change b 0 ≠ 0
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
      exact one_ne_zero
    have hinter : ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {x | (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 0}) ∩
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
          {x | (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 0} := by
      ext x; simp only [mem_inter_iff]; tauto
    have hmeas_pos : 0 < (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
          {x | (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 0}) := by
      rw [Measure.restrict_apply hpos_open.measurableSet, hinter]
      exact hpos_open.measure_pos volume ⟨0, h0_mem⟩
    exact absurd (measure_mono_null inter_subset_right (ae_iff.1 hae)) hmeas_pos.ne'
  refine ⟨⟨⟨u, 0, hu_ne⟩⟩, ?_⟩
  exact ⟨⟨⟨u⟩, ⟨0⟩, fun h ↦ hu_ne (congrArg OrliczW1Phi0Grad.toOrliczW1Phi0 h)⟩⟩

/-- Negative witness: constant function `1` belongs to `OrliczW1Phi` on the unit ball of `ℝ²`
with zero weak gradient, yet does not belong to `orliczW1Phi0Submodule`. -/
theorem const_one_mem_orliczW1Phi_notMem_orliczW1Phi0
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ w : OrliczW1Phi (EuclideanSpace ℝ (Fin 2)) Φ volume Ω,
      OrliczW1Phi.val w ≠ 0 ∧ OrliczW1Phi.grad w = 0 ∧
        w ∉ (orliczW1Phi0Submodule (EuclideanSpace ℝ (Fin 2)) Φ volume Ω :
          Set (OrliczW1Phi (EuclideanSpace ℝ (Fin 2)) Φ volume Ω)) := by
  intro Ω
  have hμΩ : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ∞ := Metric.isBounded_ball.measure_lt_top.ne
  have hμΩ_res : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ∞ := by
    simpa [Measure.restrict_apply_univ] using hμΩ
  let u_val : OrliczSpace ℝ Φ (volume.restrict Ω) :=
    OrliczSpace.indicatorConst (Φ := Φ) Ω.isOpen.measurableSet hμΩ_res (1 : ℝ)
  have hu_ae :
      (u_val : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) := by
    filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := Φ)
        Ω.isOpen.measurableSet hμΩ_res (1 : ℝ),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, indicator_of_mem hxΩ]
  have hwk : TauCeti.HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω u_val
      (fun x ↦ innerSL ℝ
        ((0 : OrliczSpace (EuclideanSpace ℝ (Fin 2)) Φ (volume.restrict Ω)) x)) := by
    have hdiff : TauCeti.HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 0 := by
      have h1 := TauCeti.hasWeakFDerivOn_of_differentiableOn
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Ω := Ω)
        (u := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (by have : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = 0 := by ext x v; simp
            rw [this]; exact locallyIntegrableOn_zero)
        (fun x _ ↦ differentiableAt_const (1 : ℝ))
      simpa using h1
    refine (hdiff.congr_ae hu_ae.symm).congr_ae_deriv ?_
    filter_upwards [OrliczSpace.coeFn_zero (E := EuclideanSpace ℝ (Fin 2))
      (Φ := Φ) (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
    change (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      innerSL ℝ ((0 : OrliczSpace (EuclideanSpace ℝ (Fin 2)) Φ (volume.restrict Ω)) x)
    rw [hx, Pi.zero_apply, map_zero]
  let w : OrliczW1Phi (EuclideanSpace ℝ (Fin 2)) Φ volume Ω := OrliczW1Phi.mk u_val 0 hwk
  have hval_ne : OrliczW1Phi.val w ≠ 0 := by
    intro h0
    have hnorm : ‖u_val‖ = 0 := by change ‖OrliczW1Phi.val w‖ = 0; rw [h0, norm_zero]
    rw [OrliczSpace.norm_indicatorConst, norm_one,
      Measure.restrict_apply Ω.isOpen.measurableSet, inter_self] at hnorm
    have hμ_pos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal :=
      ENNReal.toReal_pos
        (Ω.isOpen.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne' hμΩ
    have hinv_pos : 0 < nFunctionInv Φ (((volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal)⁻¹ := by
      simpa [nFunctionInv_zero] using hΦ.out.strictMonoOn_nFunctionInv le_rfl
        (inv_nonneg.2 hμ_pos.le) (inv_pos.2 hμ_pos)
    exact absurd hnorm (div_pos zero_lt_one hinv_pos).ne'
  refine ⟨w, hval_ne, rfl, fun hw0 ↦ ?_⟩
  let u₀ : OrliczW1Phi0 (EuclideanSpace ℝ (Fin 2)) Φ volume Ω :=
    ⟨w, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw0⟩
  have hpoinc := OrliczW1Phi0.norm_val_le_of_subset_ball (c := (0 : EuclideanSpace ℝ (Fin 2)))
    (R := 1) le_rfl u₀
  have hgrad0 : OrliczW1Phi0.grad u₀ = 0 := rfl
  rw [hgrad0, norm_zero, mul_zero] at hpoinc
  exact hval_ne (norm_eq_zero.1 (le_antisymm hpoinc (norm_nonneg _)))

end NonVacuityWitnesses

end MeasureTheory
