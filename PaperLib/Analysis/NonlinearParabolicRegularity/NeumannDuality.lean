module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannEvolution

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Duality Infrastructure for Parabolic Neumann Maximal `L^p` Regularity

Provides exponent-lowering continuous linear maps, Hölder inner-product bilinear pairings,
strong-to-weak parabolic identity, `W^{1,p}` density pairings on smooth bounded domains,
and the shifted time-mollifier vanishing lemma (`ae_zero_of_shiftedMollifier_zero`) used in
`NeumannMaximalLp` to identify weak and strong parabolic Neumann solutions.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace PaperLib.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

section HolderAndExponent

/-- For `1 ≤ r ≤ s` in `ℝ≥0∞`, `1 / r.toReal - 1 / s.toReal` is nonnegative. -/
lemma sub_inv_toReal_nonneg {r s : ℝ≥0∞} [Fact (1 ≤ r)] (hrs : r ≤ s) :
    0 ≤ 1 / r.toReal - 1 / s.toReal := by
  by_cases hst : s = ⊤
  · subst hst; simp only [ENNReal.toReal_top, div_zero, sub_zero, one_div, inv_nonneg]
    exact ENNReal.toReal_nonneg
  · have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hrt : r ≠ ⊤ := (hrs.trans_lt (lt_top_iff_ne_top.2 hst)).ne
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
    have hle : r.toReal ≤ s.toReal := ENNReal.toReal_mono hst hrs
    exact sub_nonneg.2 (one_div_le_one_div_of_le hr_pos hle)

/-- Continuous exponent-lowering map `L^s(μ; X) →L L^r(μ; X)` for `1 ≤ r ≤ s` on a finite
measure space. -/
def lpOfExponentLEL {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hrs : r ≤ s) :
    Lp X s μ →L[ℝ] Lp X r μ :=
  let C : ℝ := ((μ Set.univ) ^ (1 / r.toReal - 1 / s.toReal)).toReal
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.1, Lp.antitone hrs u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    C fun u => by
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrs (Lp.aestronglyMeasurable u)
      have hne1 : eLpNorm (u : α → X) s μ ≠ ⊤ := (Lp.memLp u).eLpNorm_ne_top
      have hne2 : (μ Set.univ) ^ (1 / r.toReal - 1 / s.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (sub_inv_toReal_nonneg hrs) (measure_ne_top μ _)
      change (eLpNorm ((⟨u.1, Lp.antitone hrs u.2⟩ : Lp X r μ) : α → X) r μ).toReal ≤ C * ‖u‖
      rw [Lp.norm_def, mul_comm]
      have hcoe : ((⟨u.1, Lp.antitone hrs u.2⟩ : Lp X r μ) : α → X) = (u : α → X) := rfl
      rw [hcoe]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) h1).trans_eq ENNReal.toReal_mul

/-- `lpOfExponentLEL` preserves representatives a.e. -/
lemma coeFn_lpOfExponentLEL {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hrs : r ≤ s) (u : Lp X s μ) :
    (lpOfExponentLEL μ X hrs u : α → X) =ᵐ[μ] (u : α → X) :=
  .of_forall fun _ => by dsimp only [lpOfExponentLEL]; rfl

/-- Continuous exponent-lowering map `W^{1,s}(Ω) →L W^{1,r}(Ω)` for `1 ≤ r ≤ s` on a bounded
open set `Ω`. -/
def w1pOfExponentLEL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1)
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hrs : r ≤ s) :
    TauCeti.W1p volume Ω s →L[ℝ] TauCeti.W1p volume Ω r :=
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  let C : ℝ := ((volume.restrict Ω.1 Set.univ) ^ (1 / r.toReal - 1 / s.toReal)).toReal
  LinearMap.mkContinuous
    { toFun := TauCeti.W1p.ofExponentLE hrs
      map_add' := TauCeti.W1p.ofExponentLE_add hrs
      map_smul' := fun c u => by
        simpa only [RingHom.id_apply] using TauCeti.W1p.ofExponentLE_smul hrs c u }
    C fun u => by
      let J : TauCeti.Sobolev1JetLp volume Ω s := u
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrs (Lp.aestronglyMeasurable J)
      have hne1 : eLpNorm (J : Euc N → _) s (volume.restrict Ω.1) ≠ ⊤ :=
        (Lp.memLp J).eLpNorm_ne_top
      have hne2 : (volume.restrict Ω.1 Set.univ) ^ (1 / r.toReal - 1 / s.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (sub_inv_toReal_nonneg hrs) (measure_ne_top _ _)
      change ‖(TauCeti.W1p.ofExponentLE hrs u : TauCeti.Sobolev1JetLp volume Ω r)‖ ≤ C * ‖J‖
      rw [TauCeti.W1p.coe_ofExponentLE, Lp.norm_def, Lp.coeFn_ofExponentLEL, Lp.norm_def,
        mul_comm]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) h1).trans_eq ENNReal.toReal_mul

@[simp]
lemma w1pOfExponentLEL_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) [IsFiniteMeasure (volume.restrict Ω.1)]
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hrs : r ≤ s)
    (u : TauCeti.W1p volume Ω s) :
    w1pOfExponentLEL hΩ hrs u = TauCeti.W1p.ofExponentLE hrs u := by
  dsimp only [w1pOfExponentLEL]; rfl

/-- Pointwise inner product of `L^r` and `L^q` functions (Hölder conjugates) is integrable. -/
lemma integrable_inner_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r q : ℝ≥0∞} [ENNReal.HolderConjugate r q]
    (u : Lp E r μ) (v : Lp E q μ) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) μ := by
  have hmul : Integrable (fun x => ‖u x‖ * ‖v x‖) μ :=
    (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  exact hmul.mono' ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v))
    (.of_forall fun x => abs_real_inner_le_norm (u x) (v x))

/-- Hölder inequality for `∫ ‖f‖ * ‖g‖ ∂μ` in `ℝ`. -/
lemma integral_norm_mul_le_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E]
    {r q : ℝ≥0∞} [ENNReal.HolderConjugate r q]
    {f g : α → E} (hf : MemLp f r μ) (hg : MemLp g q μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f r μ).toReal * (eLpNorm g q μ).toReal := by
  have hnn : 0 ≤ᵐ[μ] fun x => ‖f x‖ * ‖g x‖ :=
    .of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hae : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖) μ :=
    hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm
  have hlint : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = (eLpNorm (fun x => ‖f x‖ * ‖g x‖) 1 μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hae, eLpNorm_one_eq_lintegral_eNorm hae]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hmul_le : eLpNorm (fun x => ‖f x‖ * ‖g x‖) 1 μ ≤ eLpNorm f r μ * eLpNorm g q μ := by
    have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := r) (q := q) (r := 1)
      (fun a b : ℝ => a * b) (1 : ℝ≥0) continuous_mul
      hf.aestronglyMeasurable.norm hg.aestronglyMeasurable.norm
      (.of_forall fun x => by
        simp only [NNReal.coe_one, one_mul, norm_mul, norm_norm]; exact le_rfl)
    rw [eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable] at h1
    simpa only [ENNReal.coe_one, one_mul] using h1
  rw [hlint]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    hmul_le).trans_eq ENNReal.toReal_mul

/-- Hölder bound for `‖∫ ⟪u x, v x⟫_ℝ ∂μ‖`. -/
lemma norm_integral_inner_lp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r q : ℝ≥0∞} [ENNReal.HolderConjugate r q]
    (u : Lp E r μ) (v : Lp E q μ) :
    ‖∫ x, ⟪u x, v x⟫_ℝ ∂μ‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : ‖∫ x, ⟪u x, v x⟫_ℝ ∂μ‖ ≤ ∫ x, ‖⟪u x, v x⟫_ℝ‖ ∂μ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖⟪u x, v x⟫_ℝ‖ ∂μ ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂μ :=
    integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm)
      (.of_forall fun x => abs_real_inner_le_norm (u x) (v x))
  have h3 := integral_norm_mul_le_lp (Lp.memLp u) (Lp.memLp v)
  rw [← Lp.norm_def, ← Lp.norm_def] at h3
  exact (h1.trans h2).trans h3

/-- Continuous bilinear Hölder inner-product pairing `L^r(μ; E) × L^q(μ; E) → ℝ`. -/
def holderInnerBL {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r q : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate r q] :
    Lp E r μ →L[ℝ] Lp E q μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => ∫ x, ⟪u x, v x⟫_ℝ ∂μ
          map_add' := fun v₁ v₂ => by
            rw [← integral_add (integrable_inner_lp u v₁) (integrable_inner_lp u v₂)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
            rw [hx, Pi.add_apply, inner_add_right]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c v] with x hx
            rw [hx, Pi.smul_apply, real_inner_smul_right] }
      map_add' := fun u₁ u₂ => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add (integrable_inner_lp u₁ v) (integrable_inner_lp u₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left]
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_left] }
    1 fun u v => by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using norm_integral_inner_lp_le u v

@[simp]
lemma holderInnerBL_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r q : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate r q]
    (u : Lp E r μ) (v : Lp E q μ) :
    holderInnerBL μ E r q u v = ∫ x, ⟪u x, v x⟫_ℝ ∂μ := by
  dsimp only [holderInnerBL]; rfl

lemma norm_holderInnerBL_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r q : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate r q]
    (u : Lp E r μ) (v : Lp E q μ) :
    ‖holderInnerBL μ E r q u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_integral_inner_lp_le u v

end HolderAndExponent

section StrongWeakAndDensity

private lemma ae_bound_continuous_on_bounded {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin N) → E} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict Ω, ‖g x‖ ≤ M := by
  obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, ae_mono (Measure.restrict_mono subset_closure le_rfl)
    ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      (hB x hx).trans (le_max_left _ _))⟩

/-- Pairing an `L^p(Ω)` function against a continuous spatial test function is a CLM. -/
lemma exists_lpPairingCLM {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : Continuous ψ) :
    ∃ L : Lp ℝ p (volume.restrict Ω) →L[ℝ] ℝ,
      ∀ u : Lp ℝ p (volume.restrict Ω), L u = ∫ x in Ω, (u : _ → ℝ) x * ψ x := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨M, hM0, hM⟩ := ae_bound_continuous_on_bounded hΩ hψ
  let C : ℝ := M * ((volume.restrict Ω Set.univ) ^ (1 - 1 / p.toReal)).toReal
  have hint : ∀ u : Lp ℝ p (volume.restrict Ω),
      Integrable (fun x => (u : _ → ℝ) x * ψ x) (volume.restrict Ω) := fun u =>
    (((Lp.memLp u).integrable Fact.out).bdd_mul hψ.aestronglyMeasurable hM).congr
      (.of_forall fun x => mul_comm _ _)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun u => ∫ x in Ω, (u : _ → ℝ) x * ψ x
      map_add' := fun u v => by
        rw [← integral_add (hint u) (hint v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    C fun u => ?_, fun _ => rfl⟩
  have h1 : ‖∫ x in Ω, (u : _ → ℝ) x * ψ x‖ ≤ ∫ x in Ω, M * ‖(u : _ → ℝ) x‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (hint u).norm (((Lp.memLp u).integrable Fact.out).norm.const_mul M) ?_
    filter_upwards [hM] with x hx
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h2 : ∫ x in Ω, M * ‖(u : _ → ℝ) x‖ =
      M * (eLpNorm (u : _ → ℝ) 1 (volume.restrict Ω)).toReal := by
    rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => norm_nonneg _)
      (Lp.aestronglyMeasurable u).norm, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    congr 2; refine lintegral_congr fun x => ofReal_norm ((u : _ → ℝ) x)
  have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : (1 : ℝ≥0∞) ≤ p)
    (Lp.aestronglyMeasurable u)
  simp only [ENNReal.toReal_one, div_one] at h3
  have hnn_exp : 0 ≤ 1 - 1 / p.toReal := by
    simpa only [ENNReal.toReal_one, div_one] using
      sub_inv_toReal_nonneg (r := 1) (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hne : (volume.restrict Ω Set.univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hnn_exp (measure_ne_top _ _)
  have h4 : (eLpNorm (u : _ → ℝ) 1 (volume.restrict Ω)).toReal ≤
      ‖u‖ * ((volume.restrict Ω Set.univ) ^ (1 - 1 / p.toReal)).toReal := by
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_ne_top hne) h3).trans_eq
      ENNReal.toReal_mul
  change ‖∫ x in Ω, (u : _ → ℝ) x * ψ x‖ ≤ C * ‖u‖
  calc ‖∫ x in Ω, (u : _ → ℝ) x * ψ x‖
      ≤ M * (eLpNorm (u : _ → ℝ) 1 (volume.restrict Ω)).toReal := h1.trans_eq h2
    _ ≤ M * (‖u‖ * ((volume.restrict Ω Set.univ) ^ (1 - 1 / p.toReal)).toReal) :=
        mul_le_mul_of_nonneg_left h4 hM0
    _ = C * ‖u‖ := by dsimp only [C]; ring

/-- Inner product of an `L^p(Ω; ℝ^N)` vector field against `∇ψ` for `ψ ∈ C¹` is integrable. -/
lemma integrable_grad_inner_lp {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (v : Lp (EuclideanSpace ℝ (Fin N)) p (volume.restrict Ω.1)) :
    Integrable (fun x => ⟪v x, gradient ψ x⟫_ℝ) (volume.restrict Ω.1) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hgψ : Continuous (gradient ψ) := by
    have heq : gradient ψ = fun x => (InnerProductSpace.toDual ℝ (Euc N)).symm (fderiv ℝ ψ x) :=
      funext fun x => rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  obtain ⟨M, _, hM⟩ := ae_bound_continuous_on_bounded hΩ hgψ
  exact (((Lp.memLp v).integrable Fact.out).norm.const_mul M).mono'
    ((Lp.aestronglyMeasurable v).inner hgψ.aestronglyMeasurable) (by
      filter_upwards [hM] with x hx
      exact (abs_real_inner_le_norm (v x) (gradient ψ x)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

/-- Pairing the gradient of `w ∈ W^{1,p}(Ω)` against `∇ψ` for `ψ ∈ C¹` is a CLM. -/
lemma lsu_exists_w1pGradPair₁ {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ G : TauCeti.W1p volume Ω p →L[ℝ] ℝ,
      ∀ w : TauCeti.W1p volume Ω p,
        G w = ∫ x in Ω.1, ⟪TauCeti.W1p.gradient w x, gradient ψ x⟫_ℝ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hgψ : Continuous (gradient ψ) := by
    have heq : gradient ψ = fun x => (InnerProductSpace.toDual ℝ (Euc N)).symm (fderiv ℝ ψ x) :=
      funext fun x => rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Euc N)).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  obtain ⟨M, hM0, hM⟩ := ae_bound_continuous_on_bounded hΩ hgψ
  let C : ℝ := M * ((volume.restrict Ω.1 Set.univ) ^ (1 - 1 / p.toReal)).toReal
  let L_vec : Lp (Euc N) p (volume.restrict Ω.1) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v => ∫ x in Ω.1, ⟪v x, gradient ψ x⟫_ℝ
        map_add' := fun v₁ v₂ => by
          rw [← integral_add (integrable_grad_inner_lp hΩ hψ v₁)
            (integrable_grad_inner_lp hΩ hψ v₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
          rw [hx, Pi.add_apply, inner_add_left]
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c v] with x hx
          rw [hx, Pi.smul_apply, real_inner_smul_left] }
      C fun v => by
        have h1 : ‖∫ x in Ω.1, ⟪v x, gradient ψ x⟫_ℝ‖ ≤ ∫ x in Ω.1, M * ‖v x‖ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_ae (integrable_grad_inner_lp hΩ hψ v).norm
            (((Lp.memLp v).integrable Fact.out).norm.const_mul M) ?_
          filter_upwards [hM] with x hx
          exact (abs_real_inner_le_norm (v x) (gradient ψ x)).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        have h2 : ∫ x in Ω.1, M * ‖v x‖ =
            M * (eLpNorm (v : Euc N → Euc N) 1 (volume.restrict Ω.1)).toReal := by
          rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae
            (.of_forall fun _ => norm_nonneg _) (Lp.aestronglyMeasurable v).norm,
            eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v)]
          congr 2
          refine lintegral_congr fun x => ofReal_norm (v x)
        have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : (1 : ℝ≥0∞) ≤ p)
          (Lp.aestronglyMeasurable v)
        simp only [ENNReal.toReal_one, div_one] at h3
        have hnn_exp : 0 ≤ 1 - 1 / p.toReal := by
          simpa only [ENNReal.toReal_one, div_one] using
            sub_inv_toReal_nonneg (r := 1) (Fact.out : (1 : ℝ≥0∞) ≤ p)
        have hne : (volume.restrict Ω.1 Set.univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hnn_exp (measure_ne_top _ _)
        have h4 : (eLpNorm (v : Euc N → Euc N) 1 (volume.restrict Ω.1)).toReal ≤
            ‖v‖ * ((volume.restrict Ω.1 Set.univ) ^ (1 - 1 / p.toReal)).toReal := by
          rw [Lp.norm_def]
          exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp v).eLpNorm_ne_top hne)
            h3).trans_eq ENNReal.toReal_mul
        change ‖∫ x in Ω.1, ⟪v x, gradient ψ x⟫_ℝ‖ ≤ C * ‖v‖
        calc ‖∫ x in Ω.1, ⟪v x, gradient ψ x⟫_ℝ‖
            ≤ M * (eLpNorm (v : Euc N → Euc N) 1 (volume.restrict Ω.1)).toReal := h1.trans_eq h2
          _ ≤ M * (‖v‖ * ((volume.restrict Ω.1 Set.univ) ^ (1 - 1 / p.toReal)).toReal) :=
              mul_le_mul_of_nonneg_left h4 hM0
          _ = C * ‖v‖ := by dsimp only [C]; ring
  exact ⟨L_vec.comp TauCeti.W1p.gradientL, fun w => by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply]
    rfl⟩

/-- Pairing the gradient of `w ∈ W^{2,p}(Ω)` against `∇ψ` for `ψ ∈ C¹` is a CLM. -/
lemma exists_wkp2GradPairingCLM {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ G : TauCeti.Wkp volume Ω p 2 →L[ℝ] ℝ,
      ∀ w : TauCeti.Wkp volume Ω p 2,
        G w = ∫ x in Ω.1,
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x, gradient ψ x⟫_ℝ := by
  obtain ⟨G₁, hG₁⟩ := lsu_exists_w1pGradPair₁ hΩ p hψ
  exact ⟨G₁.comp (TauCeti.Wkp.firstOrderL 1), fun w => by
    rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply]
    exact hG₁ (TauCeti.Wkp.firstOrder 1 w)⟩

/-- Product of an integrable cylinder function with continuous separated test factors is
integrable on `Ω × (0, T)`. -/
lemma lsu_int_parabCyl_test_mul₁ {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) {T : ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hf : Integrable f (parabolicCylinderMeasure Ω T))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : Continuous ψ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) × ℝ => f z * ψ z.1 * g z.2)
      (parabolicCylinderMeasure Ω T) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := ae_bound_continuous_on_bounded hΩ hψ
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hM₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖g t‖ ≤ max B 0 :=
    ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht =>
        (hB t ht).trans (le_max_left _ _))
  have hbd : ∀ᵐ z : Euc N × ℝ ∂parabolicCylinderMeasure Ω T, ‖ψ z.1 * g z.2‖ ≤ M₁ * max B 0 := by
    rw [parabolicCylinderMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM₁,
      Measure.quasiMeasurePreserving_snd.ae hM₂] with z hz₁ hz₂
    rw [norm_mul]; exact mul_le_mul hz₁ hz₂ (norm_nonneg _) hM₁0
  refine (hf.bdd_mul ((hψ.comp continuous_fst).mul (hg.comp continuous_snd)).aestronglyMeasurable
    hbd).congr (.of_forall fun z => by simp only [Pi.mul_apply, Function.comp_apply]; ring)

/-- Multiplying a Bochner `L^p(0, T; X)` trajectory composed with a CLM by a continuous scalar
function gives an integrable function on `(0, T)`. -/
lemma integrableOn_mul_cont_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : X →L[ℝ] ℝ)
    (U : Lp X p (volume.restrict (Ioo (0 : ℝ) T))) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t => g t * L (U t)) (Ioo 0 T) volume := by
  have := isFiniteMeasure_Ioo_zero T
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hbd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖g t‖ ≤ max B 0 :=
    ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht =>
        (hB t ht).trans (le_max_left _ _))
  exact (L.integrable_comp ((Lp.memLp U).integrable Fact.out)).bdd_mul
    hg.aestronglyMeasurable hbd

/-- Every strong `L^p` parabolic Neumann solution satisfies the weak parabolic identity against
all separated `C¹` test functions `φ(t) ψ(x)` with `φ(T) = 0`. -/
lemma strongNeumannLpSolution_weak_identity {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω.1) {T κ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u₀ : TauCeti.Wkp volume Ω p 2}
    {f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)}
    {U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))}
    {U_tm : BochnerW1p T p (Lp ℝ p (volume.restrict Ω.1))}
    {u_cyl v_dt : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)}
    (hstrong : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    -κ * (∫ z, (u_cyl : _ → ℝ) z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure Ω.1 T) -
      κ * φ 0 * (∫ x in Ω.1, (TauCeti.Wkp.value 2 u₀ : _ → ℝ) x * ψ x) +
      (∫ t in Ioo 0 T, φ t *
        ∫ x in Ω.1, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (U_sp t)) x,
          gradient ψ x⟫_ℝ) =
      ∫ z, (f : _ → ℝ) z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure Ω.1 T := by
  rcases hstrong with ⟨_, htm_cyl, _, htr0, hnc_ae, hpde_ae⟩
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ T
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨Lψ, hL⟩ := exists_lpPairingCLM hΩ p hψ.continuous
  obtain ⟨Gψ, hG⟩ := exists_wkp2GradPairingCLM hΩ p hψ
  have hu_cyl : ∫ z, (u_cyl : _ → ℝ) z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure Ω.1 T =
      ∫ t in Ioo 0 T, deriv φ t * Lψ (bochnerW1pValue U_tm t) := by
    rw [integral_parabolicCylinderMeasure_mul hΩ ((Lp.memLp u_cyl).integrable Fact.out)
      hψ.continuous (hφ.continuous_deriv le_rfl)]
    exact integral_congr_ae (htm_cyl.mono fun t ht => by
      dsimp only; rw [hL]
      exact congrArg (deriv φ t * ·)
        (integral_congr_ae (ht.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])))
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      κ * Lψ (bochnerW1pDeriv U_tm t) + Gψ (U_sp t) = ∫ x in Ω.1, (f : _ → ℝ) (x, t) * ψ x := by
    filter_upwards [hnc_ae, hpde_ae] with t hnc hpde
    have h1 : Gψ (U_sp t) = -Lψ (wkpWeakLaplacian (U_sp t)) := by
      rw [hG, hL]; exact isNeumannCompatibleW2p_pairing_of_isBounded hΩ hnc hψ
    have h2 : κ * Lψ (bochnerW1pDeriv U_tm t) + Gψ (U_sp t) =
        Lψ (κ • bochnerW1pDeriv U_tm t - wkpWeakLaplacian (U_sp t)) := by
      rw [h1, map_sub, map_smul, smul_eq_mul, sub_eq_add_neg]
    rw [h2, hL]
    exact integral_congr_ae (hpde.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  have hdt_int : IntegrableOn (fun t => φ t * (κ * Lψ (bochnerW1pDeriv U_tm t)))
      (Ioo 0 T) volume :=
    ((integrableOn_mul_cont_Ioo Lψ (bochnerW1pDeriv U_tm) hφ.continuous).const_mul κ).congr
      (.of_forall fun _ => by ring)
  have hsum : (∫ t in Ioo 0 T, φ t * (κ * Lψ (bochnerW1pDeriv U_tm t))) +
      (∫ t in Ioo 0 T, φ t * Gψ (U_sp t)) =
      ∫ t in Ioo 0 T, φ t * ∫ x in Ω.1, (f : _ → ℝ) (x, t) * ψ x := by
    rw [← integral_add hdt_int (integrableOn_mul_cont_Ioo Gψ U_sp hφ.continuous)]
    exact integral_congr_ae (hslice.mono fun t ht => by
      dsimp only at ht ⊢; rw [← mul_add]; exact congrArg (φ t * ·) ht)
  have hscale : ∫ t in Ioo 0 T, φ t * (κ * Lψ (bochnerW1pDeriv U_tm t)) =
      κ * ∫ t in Ioo 0 T, φ t * Lψ (bochnerW1pDeriv U_tm t) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => by dsimp only; ring)
  have hgrad_eq : (∫ t in Ioo 0 T, φ t *
      ∫ x in Ω.1, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (U_sp t)) x,
        gradient ψ x⟫_ℝ) =
      ∫ t in Ioo 0 T, φ t * Gψ (U_sp t) :=
    integral_congr_ae (.of_forall fun t => by dsimp only; rw [← hG])
  have hstep (uC uI u0I u0L gI gG fC fI d1 d2 : ℝ) (h1 : uC = uI) (h2 : uI = -φ 0 * u0L - d2)
      (h3 : u0L = u0I) (h4 : gI = gG) (h5 : fC = fI) (h6 : d1 = κ * d2) (h7 : d1 + gG = fI) :
      -κ * uC - κ * φ 0 * u0I + gI = fC := by subst h1 h2 h3 h4 h5 h6; linarith
  exact hstep _ _ _ _ _ _ _ _ _ _ hu_cyl (bochnerW1p_ibp_clm Lψ htr0 hφ hφT)
    (hL (TauCeti.Wkp.value 2 u₀)) hgrad_eq
    (integral_parabolicCylinderMeasure_mul hΩ ((Lp.memLp f).integrable Fact.out) hψ.continuous
      hφ.continuous) hscale hsum

/-- Homogeneous Neumann compatibility on a smooth bounded domain extends from smooth test
functions to arbitrary `v ∈ W^{1,r}(Ω)` by density. -/
lemma isNeumannCompatibleW2p_pair_w1r {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothBoundedDomain Ω.1)
    {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] (hrt : r < ⊤) [ENNReal.HolderConjugate r q]
    {W : TauCeti.Wkp volume Ω q 2} (hW : IsNeumannCompatibleW2p Ω q W)
    (v : TauCeti.W1p volume Ω r) :
    ∫ x in Ω.1, ⟪TauCeti.W1p.gradient v x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x⟫_ℝ =
      -∫ x in Ω.1, (TauCeti.W1p.value v : _ → ℝ) x * (wkpWeakLaplacian W : _ → ℝ) x := by
  let Bv := holderInnerBL (volume.restrict Ω.1) ℝ r q
  let Bg := holderInnerBL (volume.restrict Ω.1) (Euc N) r q
  let Φ₁ : TauCeti.W1p volume Ω r →L[ℝ] ℝ :=
    (Bg.flip (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W))).comp TauCeti.W1p.gradientL
  let Φ₂ : TauCeti.W1p volume Ω r →L[ℝ] ℝ :=
    -((Bv.flip (wkpWeakLaplacian W)).comp TauCeti.W1p.valueL)
  have hdense := denseRange_restrictL_ofTestFunctionₗ_top_of_isSmoothBoundedDomain hN hΩ hrt.ne
  have heq : (Φ₁ : TauCeti.W1p volume Ω r → ℝ) = Φ₂ :=
    hdense.equalizer Φ₁.continuous Φ₂.continuous (funext fun φ => by
      let vφ := TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (Euc N)) r φ)
      have hval_ae : (TauCeti.W1p.value vφ : Euc N → ℝ) =ᵐ[volume.restrict Ω.1]
          (φ : Euc N → ℝ) :=
        TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ
      have hgrad_ae : (TauCeti.W1p.gradient vφ : Euc N → Euc N) =ᵐ[volume.restrict Ω.1]
          gradient (φ : Euc N → ℝ) := by
        refine (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
        refine ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) ?_
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae r φ
      simp only [Function.comp_apply, Φ₁, Φ₂, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, Bg, Bv, holderInnerBL_apply]
      rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
      have hL : ∫ x in Ω.1, ⟪TauCeti.W1p.gradient vφ x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x⟫_ℝ =
          ∫ x in Ω.1, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x,
            gradient (φ : Euc N → ℝ) x⟫_ℝ :=
        integral_congr_ae (hgrad_ae.mono fun x hx => by
          dsimp only; rw [hx, real_inner_comm])
      have hR : ∫ x in Ω.1, ⟪(TauCeti.W1p.value vφ : _ → ℝ) x, (wkpWeakLaplacian W : _ → ℝ) x⟫_ℝ =
          ∫ x in Ω.1, (wkpWeakLaplacian W : _ → ℝ) x * (φ : Euc N → ℝ) x :=
        integral_congr_ae (hval_ae.mono fun x hx => by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial])
      change ∫ x in Ω.1, ⟪TauCeti.W1p.gradient vφ x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 W) x⟫_ℝ =
        -∫ x in Ω.1, ⟪(TauCeti.W1p.value vφ : _ → ℝ) x, (wkpWeakLaplacian W : _ → ℝ) x⟫_ℝ
      rw [hL, hR]
      exact hW φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport)
  have hv := congrFun heq v
  simp only [Φ₁, Φ₂, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Bg, Bv, holderInnerBL_apply] at hv
  rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply] at hv
  rw [hv]; congr 1
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private def weightedHolderPairingCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate r q]
    (u : Lp (Lp E r μ) r (volume.restrict (Ioo (0 : ℝ) T)))
    {g : ℝ → ℝ} (hg : Continuous g) :
    Lp E q μ →L[ℝ] ℝ :=
  have := isFiniteMeasure_Ioo_zero T
  let M : ℝ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn).choose
  let hM := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn).choose_spec
  let B : ℝ := max M 0
  let hint : ∀ w : Lp E q μ,
      IntegrableOn (fun t => g t * holderInnerBL μ E r q (u t) w) (Ioo 0 T) volume := fun w =>
    integrableOn_mul_cont_Ioo ((holderInnerBL μ E r q).flip w) u hg
  LinearMap.mkContinuous
    { toFun := fun w => ∫ t in Ioo 0 T, g t * holderInnerBL μ E r q (u t) w
      map_add' := fun w₁ w₂ => by
        rw [← integral_add (hint w₁) (hint w₂)]
        exact integral_congr_ae (.of_forall fun t => by simp only [map_add, mul_add])
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, smul_eq_mul, map_smul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t => by ring) }
    (B * ∫ t in Ioo 0 T, ‖u t‖) fun w => by
      have hB_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖g t‖ ≤ B :=
        ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht =>
            (hM t ht).trans (le_max_left _ _))
      have h1 : ‖∫ t in Ioo 0 T, g t * holderInnerBL μ E r q (u t) w‖ ≤
          ∫ t in Ioo 0 T, B * (‖u t‖ * ‖w‖) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_ae (hint w).norm
          ((((Lp.memLp u).integrable Fact.out).norm.mul_const ‖w‖).const_mul B) ?_
        filter_upwards [hB_ae] with t ht
        rw [norm_mul]
        exact mul_le_mul ht (norm_holderInnerBL_le _ _ _ _ (u t) w) (norm_nonneg _)
          (le_max_right _ _)
      have h2 : ∫ t in Ioo 0 T, B * (‖u t‖ * ‖w‖) = (B * ∫ t in Ioo 0 T, ‖u t‖) * ‖w‖ := by
        rw [integral_const_mul, integral_mul_const]; ring
      exact h1.trans_eq h2

private lemma weightedHolderPairingCLM_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate r q]
    (u : Lp (Lp E r μ) r (volume.restrict (Ioo (0 : ℝ) T)))
    {g : ℝ → ℝ} (hg : Continuous g) (w : Lp E q μ) :
    weightedHolderPairingCLM μ E u hg w =
      ∫ t in Ioo 0 T, g t * holderInnerBL μ E r q (u t) w := rfl

/-- A weak parabolic difference identity against smooth spatial test functions extends to all
`v ∈ W^{1,q}(Ω)` by density. -/
lemma weak_diff_pair_w1q {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothBoundedDomain Ω.1)
    {T κ : ℝ} {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)] (hqt : q < ⊤)
    [ENNReal.HolderConjugate r q]
    (d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (g_diff : Lp (Lp (EuclideanSpace ℝ (Fin N)) r (volume.restrict Ω.1)) r
      (volume.restrict (Ioo (0 : ℝ) T)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (htest : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      -κ * (∫ t in Ioo 0 T, deriv φ t * ∫ x in Ω.1, (d_cur t : _ → ℝ) x * ψ x) +
        (∫ t in Ioo 0 T, φ t * ∫ x in Ω.1,
          ⟪(g_diff t : _ → EuclideanSpace ℝ (Fin N)) x, gradient ψ x⟫_ℝ) = 0)
    (v : TauCeti.W1p volume Ω q) :
    -κ * (∫ t in Ioo 0 T, deriv φ t *
        holderInnerBL (volume.restrict Ω.1) ℝ r q (d_cur t) (TauCeti.W1p.value v)) +
      (∫ t in Ioo 0 T, φ t *
        holderInnerBL (volume.restrict Ω.1) (EuclideanSpace ℝ (Fin N)) r q
          (g_diff t) (TauCeti.W1p.gradient v)) = 0 := by
  let L₁ : Lp ℝ q (volume.restrict Ω.1) →L[ℝ] ℝ :=
    (-κ) • weightedHolderPairingCLM (volume.restrict Ω.1) ℝ d_cur (hφ.continuous_deriv le_rfl)
  let L₂ : Lp (EuclideanSpace ℝ (Fin N)) q (volume.restrict Ω.1) →L[ℝ] ℝ :=
    weightedHolderPairingCLM (volume.restrict Ω.1) (EuclideanSpace ℝ (Fin N)) g_diff hφ.continuous
  let Φ : TauCeti.W1p volume Ω q →L[ℝ] ℝ :=
    L₁.comp TauCeti.W1p.valueL + L₂.comp TauCeti.W1p.gradientL
  have hdense := denseRange_restrictL_ofTestFunctionₗ_top_of_isSmoothBoundedDomain hN hΩ hqt.ne
  have hzero : (Φ : TauCeti.W1p volume Ω q → ℝ) = fun _ => 0 :=
    hdense.equalizer Φ.continuous continuous_const (funext fun φ_sp => by
      let vφ := TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (Euc N)) q φ_sp)
      have hval_ae : (TauCeti.W1p.value vφ : Euc N → ℝ) =ᵐ[volume.restrict Ω.1]
          (φ_sp : Euc N → ℝ) :=
        TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ_sp
      have hgrad_ae : (TauCeti.W1p.gradient vφ : Euc N → Euc N) =ᵐ[volume.restrict Ω.1]
          gradient (φ_sp : Euc N → ℝ) := by
        refine (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
        refine ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) ?_
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae q φ_sp
      have hL1 : L₁ (TauCeti.W1p.value vφ) =
          -κ * ∫ t in Ioo 0 T, deriv φ t *
            ∫ x in Ω.1, (d_cur t : _ → ℝ) x * (φ_sp : _ → ℝ) x := by
        dsimp only [L₁]
        rw [smul_apply, smul_eq_mul, weightedHolderPairingCLM_apply]
        congr 1; refine integral_congr_ae (.of_forall fun t => congrArg (deriv φ t * ·) ?_)
        rw [holderInnerBL_apply]
        exact integral_congr_ae (hval_ae.mono fun x hx => by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
      have hL2 : L₂ (TauCeti.W1p.gradient vφ) =
          ∫ t in Ioo 0 T, φ t *
            ∫ x in Ω.1, ⟪(g_diff t : _ → Euc N) x, gradient (φ_sp : _ → ℝ) x⟫_ℝ := by
        dsimp only [L₂]
        rw [weightedHolderPairingCLM_apply]
        refine integral_congr_ae (.of_forall fun t => congrArg (φ t * ·) ?_)
        rw [holderInnerBL_apply]
        exact integral_congr_ae (hgrad_ae.mono fun x hx => by dsimp only; rw [hx])
      simp only [Function.comp_apply, Φ, add_apply, ContinuousLinearMap.comp_apply]
      rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply, hL1, hL2]
      exact htest φ_sp (φ_sp.contDiff.of_le (by simp)))
  have hv := congrFun hzero v
  simp only [Φ, add_apply, ContinuousLinearMap.comp_apply] at hv
  rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] at hv
  simpa only [L₁, L₂, smul_apply, smul_eq_mul, weightedHolderPairingCLM_apply] using hv

end StrongWeakAndDensity

section ShiftedMollifier

private def shiftedBump : ContDiffBump (2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma integral_shiftedBump_pos : 0 < ∫ v : ℝ, shiftedBump v := by
  have hint : Integrable (fun v : ℝ => shiftedBump v) volume :=
    shiftedBump.continuous.integrable_of_hasCompactSupport shiftedBump.hasCompactSupport
  refine (integral_pos_iff_support_of_nonneg shiftedBump.nonneg' hint).2 ?_
  rw [shiftedBump.support_eq]
  change 0 < volume (Metric.ball (2 : ℝ) (1 / 2))
  rw [Real.volume_ball]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- Normalized smooth nonnegative mollifier supported inside `(1, 3)`. -/
def shiftedMollifier (v : ℝ) : ℝ :=
  (∫ y : ℝ, shiftedBump y)⁻¹ * shiftedBump v

lemma contDiff_shiftedMollifier : ContDiff ℝ ∞ shiftedMollifier :=
  contDiff_const.mul shiftedBump.contDiff

lemma shiftedMollifier_nonneg (v : ℝ) : 0 ≤ shiftedMollifier v :=
  mul_nonneg (inv_nonneg.2 integral_shiftedBump_pos.le) shiftedBump.nonneg

lemma shiftedMollifier_eq_zero_of_notMem {v : ℝ} (hv : v ∉ Ioo (1 : ℝ) 3) :
    shiftedMollifier v = 0 := by
  have hb : shiftedBump v = 0 := by
    by_contra hne
    have hmem : v ∈ Function.support shiftedBump := hne
    rw [shiftedBump.support_eq, Real.ball_eq_Ioo] at hmem
    have hr : shiftedBump.rOut = 1 / 2 := rfl
    exact hv ⟨by linarith [hmem.1, hr], by linarith [hmem.2, hr]⟩
  simp only [shiftedMollifier, hb, mul_zero]

lemma integrable_shiftedMollifier : Integrable shiftedMollifier volume :=
  (shiftedBump.continuous.integrable_of_hasCompactSupport
    shiftedBump.hasCompactSupport).const_mul _

lemma integral_shiftedMollifier : ∫ v : ℝ, shiftedMollifier v = 1 := by
  simp only [shiftedMollifier, integral_const_mul,
    inv_mul_cancel₀ integral_shiftedBump_pos.ne']

lemma shiftedMollifier_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, ‖shiftedMollifier v‖ ≤ M := by
  have hc : HasCompactSupport shiftedMollifier := shiftedBump.hasCompactSupport.mul_left
  obtain ⟨M, hM⟩ := (contDiff_shiftedMollifier.continuous).bounded_above_of_compact_support hc
  exact ⟨max M 0, le_max_right _ _, fun v => (hM v).trans (le_max_left _ _)⟩

lemma deriv_shiftedMollifier_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, ‖deriv shiftedMollifier v‖ ≤ M := by
  have hc : HasCompactSupport (deriv shiftedMollifier) :=
    (shiftedBump.hasCompactSupport.mul_left).deriv
  have hcont : Continuous (deriv shiftedMollifier) :=
    (contDiff_shiftedMollifier.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hc
  exact ⟨max M 0, le_max_right _ _, fun v => (hM v).trans (le_max_left _ _)⟩

lemma deriv_kernel_t_eq_neg_s {ε : ℝ} (t s : ℝ) :
    deriv (fun τ => ε⁻¹ * shiftedMollifier ((s - τ) / ε)) t =
      -deriv (fun σ => ε⁻¹ * shiftedMollifier ((σ - t) / ε)) s := by
  have hdm := (contDiff_shiftedMollifier.differentiable (by simp) ((s - t) / ε)).hasDerivAt
  have hd_t : HasDerivAt (fun τ => ε⁻¹ * shiftedMollifier ((s - τ) / ε))
      (ε⁻¹ * (deriv shiftedMollifier ((s - t) / ε) * (-ε⁻¹))) t := by
    have h1 : HasDerivAt (fun τ => (s - τ) / ε) (-ε⁻¹) t := by
      have h0 : HasDerivAt (fun τ : ℝ => (s - τ) / ε) ((0 - 1) / ε) t :=
        ((hasDerivAt_const t s).sub (hasDerivAt_id t)).div_const ε
      simpa only [zero_sub, neg_div, one_div] using h0
    exact (hdm.comp t h1).const_mul ε⁻¹
  have hd_s : HasDerivAt (fun σ => ε⁻¹ * shiftedMollifier ((σ - t) / ε))
      (ε⁻¹ * (deriv shiftedMollifier ((s - t) / ε) * ε⁻¹)) s := by
    have h1 : HasDerivAt (fun σ => (σ - t) / ε) ε⁻¹ s := by
      have h0 : HasDerivAt (fun σ : ℝ => (σ - t) / ε) ((1 - 0) / ε) s :=
        ((hasDerivAt_id s).sub (hasDerivAt_const s t)).div_const ε
      simpa only [sub_zero, one_div] using h0
    exact (hdm.comp s h1).const_mul ε⁻¹
  rw [hd_t.deriv, hd_s.deriv]; ring

lemma parabolicCylinderMeasure_le_volume {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    parabolicCylinderMeasure Ω.1 T ≤ (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) := by
  rw [parabolicCylinderMeasure_def, Measure.prod_restrict]
  exact Measure.restrict_le_self

/-- If `d ∈ L^r(Q_T)` has zero shifted-mollifier pairing against its sign function `g_fun` for
every `ε > 0`, then `d = 0` a.e. on `Q_T`. -/
lemma ae_zero_of_shiftedMollifier_zero {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω.1) {T : ℝ}
    {r q : ℝ≥0∞} [Fact (1 ≤ r)] (hq1 : 1 < q) (hqt : q < ⊤)
    [ENNReal.HolderConjugate r q]
    {d : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hd_mem : MemLp d r (parabolicCylinderMeasure Ω.1 T))
    (d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (hd_cur_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (d_cur t : _ → ℝ) =ᵐ[volume.restrict Ω.1] fun x => d (x, t))
    (g_lp : Lp ℝ q (parabolicCylinderMeasure Ω.1 T))
    (hg_lp_ae : (g_lp : _ → ℝ) =ᵐ[parabolicCylinderMeasure Ω.1 T]
      fun z => if 0 ≤ d z then (1 : ℝ) else -1)
    (hzero_eps : ∀ ε : ℝ, 0 < ε →
      ∫ t in Ioo 0 T, ∫ s in Ioo 0 T,
        (ε⁻¹ * shiftedMollifier ((s - t) / ε)) *
          (∫ x in Ω.1, (d_cur t : _ → ℝ) x * (g_lp : _ → ℝ) (x, s)) = 0) :
    d =ᵐ[parabolicCylinderMeasure Ω.1 T] 0 := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ T
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_Ioo_zero T
  let μQ := parabolicCylinderMeasure Ω.1 T
  let νT := volume.restrict (Ioo (0 : ℝ) T)
  let μΩ := volume.restrict Ω.1
  let g_fun : Euc N × ℝ → ℝ := fun z => if 0 ≤ d z then (1 : ℝ) else -1
  let s_pos : Set (Euc N × ℝ) := hd_mem.aestronglyMeasurable.mk d ⁻¹' Set.Ici (0 : ℝ)
  have hs_pos : MeasurableSet s_pos :=
    measurableSet_Ici.preimage hd_mem.aestronglyMeasurable.measurable_mk
  have hg_meas : AEStronglyMeasurable g_fun μQ :=
    ((((measurable_const (a := (1 : ℝ))).indicator hs_pos).const_mul (2 : ℝ)).sub
      (measurable_const (a := (1 : ℝ)))).aestronglyMeasurable.congr
      (hd_mem.aestronglyMeasurable.ae_eq_mk.symm.mono fun z hz => by
        dsimp only [g_fun]
        change 2 * s_pos.indicator (fun _ => (1 : ℝ)) z - 1 = if 0 ≤ d z then 1 else -1
        by_cases h0 : 0 ≤ d z
        · have hmem : z ∈ s_pos := by simp only [s_pos, Set.mem_preimage, Set.mem_Ici, hz]; exact h0
          simp only [Set.indicator_of_mem hmem, h0, ↓reduceIte]; ring
        · have hmem : z ∉ s_pos := by simp only [s_pos, Set.mem_preimage, Set.mem_Ici, hz]; exact h0
          simp only [Set.indicator_of_notMem hmem, h0, ↓reduceIte]; ring)
  have hg_mem : MemLp g_fun q μQ := MemLp.of_bound hg_meas 1 (.of_forall fun z => by
    dsimp only [g_fun]; split_ifs <;> norm_num)
  let g_ext : Euc N × ℝ → ℝ := (Ω.1 ×ˢ Ioo (0 : ℝ) T).indicator g_fun
  have hg_ext_mem : MemLp g_ext q (volume : Measure (Euc N × ℝ)) := by
    have hmeas : MeasurableSet (Ω.1 ×ˢ Ioo (0 : ℝ) T) :=
      Ω.isOpen.measurableSet.prod measurableSet_Ioo
    have h1 : MemLp g_fun q ((volume : Measure (Euc N × ℝ)).restrict (Ω.1 ×ˢ Ioo (0 : ℝ) T)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← parabolicCylinderMeasure_def]
      exact hg_mem
    exact (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).2 h1
  have hg_ext_bd : ∀ z, ‖g_ext z‖ ≤ 1 := fun z => by
    dsimp only [g_ext]
    by_cases hz : z ∈ Ω.1 ×ˢ Ioo (0 : ℝ) T
    · rw [Set.indicator_of_mem hz]; dsimp only [g_fun]; split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem hz, norm_zero]; exact zero_le_one
  let H : ℝ → ℝ := fun δ => ∫ z, d z * g_ext (z + ((0 : Euc N), δ)) ∂μQ
  have hH_zero : ∀ ε : ℝ, 0 < ε → ∫ v : ℝ, shiftedMollifier v * H (ε * v) = 0 := by
    intro ε hε
    have hg_slice : ∀ᵐ s ∂νT, (fun x => (g_lp : _ → ℝ) (x, s)) =ᵐ[μΩ] fun x => g_fun (x, s) := by
      have hprod : (g_lp : _ → ℝ) =ᵐ[μΩ.prod νT] g_fun := by
        rwa [← parabolicCylinderMeasure_def]
      exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        hprod)
    have h1 : ∫ t in Ioo 0 T, ∫ s : ℝ,
        (ε⁻¹ * shiftedMollifier ((s - t) / ε)) *
          (∫ x in Ω.1, d (x, t) * g_ext (x, s)) = 0 := by
      refine (?_ : _ = _).trans (hzero_eps ε hε)
      refine integral_congr_ae (hd_cur_slice.mono fun t ht => ?_)
      dsimp only
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hae_s : ∀ᵐ s : ℝ ∂volume,
          s ∈ Ioo (0 : ℝ) T → (fun x => (g_lp : _ → ℝ) (x, s)) =ᵐ[μΩ] fun x => g_fun (x, s) :=
        (ae_restrict_iff' measurableSet_Ioo).1 hg_slice
      filter_upwards [hae_s] with s hs
      by_cases hsm : s ∈ Ioo (0 : ℝ) T
      · rw [Set.indicator_of_mem hsm]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [ht, hs hsm, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxΩ
        dsimp only [g_ext] at hx1 hx2 ⊢
        rw [hx1, hx2, Set.indicator_of_mem (Set.mk_mem_prod hxΩ hsm)]
      · rw [Set.indicator_of_notMem hsm]
        have h0 : ∫ x in Ω.1, d (x, t) * g_ext (x, s) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards with x
          dsimp only [g_ext]
          rw [Set.indicator_of_notMem (fun h : (x, s) ∈ Ω.1 ×ˢ Ioo (0 : ℝ) T => hsm h.2), mul_zero]
          rfl
        rw [h0, mul_zero]
    have h2 : ∫ t in Ioo 0 T, ∫ v : ℝ,
        shiftedMollifier v * (∫ x in Ω.1, d (x, t) * g_ext (x, t + ε * v)) = 0 := by
      refine (?_ : _ = _).trans h1
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      let F : ℝ → ℝ := fun s =>
        (ε⁻¹ * shiftedMollifier ((s - t) / ε)) * (∫ x in Ω.1, d (x, t) * g_ext (x, s))
      have hshift : ∫ s : ℝ, F s = ∫ y : ℝ, F (t + y) :=
        (integral_add_left_eq_self F t).symm
      have hscale : ∫ y : ℝ, F (t + y) = ∫ v : ℝ, ε * F (t + ε * v) := by
        have hm := Measure.integral_comp_mul_left (fun y => F (t + y)) ε
        rw [abs_of_pos (inv_pos.2 hε)] at hm
        have hsm : ε • (∫ v : ℝ, F (t + ε * v)) = ∫ y : ℝ, F (t + y) := by
          rw [hm, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
        rw [← hsm, smul_eq_mul, ← integral_const_mul]
      rw [hshift, hscale]
      refine integral_congr_ae (.of_forall fun v => ?_)
      dsimp only [F]
      have harg : (t + ε * v - t) / ε = v := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ v hε.ne']
      rw [harg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    have hprod_int : Integrable (fun p : (Euc N × ℝ) × ℝ =>
        shiftedMollifier p.2 * (d p.1 * g_ext (p.1 + ((0 : Euc N), ε * p.2))))
        (μQ.prod volume) := by
      have hdom : Integrable (fun p : (Euc N × ℝ) × ℝ => ‖d p.1‖ * shiftedMollifier p.2)
          (μQ.prod volume) :=
        (hd_mem.integrable Fact.out).norm.mul_prod integrable_shiftedMollifier
      have haesm : AEStronglyMeasurable (fun p : (Euc N × ℝ) × ℝ =>
          shiftedMollifier p.2 * (d p.1 * g_ext (p.1 + ((0 : Euc N), ε * p.2))))
          (μQ.prod volume) := by
        have hskew : MeasurePreserving
            (fun p : ℝ × (Euc N × ℝ) => (p.1, p.2 + ((0 : Euc N), ε * p.1)))
            (volume.prod volume) (volume.prod volume) :=
          MeasurePreserving.skew_product (MeasurePreserving.id volume)
            (measurable_snd.add (measurable_const.prodMk (measurable_const.mul measurable_fst)))
            (.of_forall fun v => map_add_right_eq_self volume ((0 : Euc N), ε * v))
        have hmap : MeasurePreserving
            (fun p : (Euc N × ℝ) × ℝ => (p.1 + ((0 : Euc N), ε * p.2), p.2))
            (volume.prod volume) (volume.prod volume) := by
          simpa only [Function.comp_def, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap] using
            (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap
        have hg_shift : AEStronglyMeasurable
            (fun p : (Euc N × ℝ) × ℝ => g_ext (p.1 + ((0 : Euc N), ε * p.2)))
            (μQ.prod volume) :=
          ((hg_ext_mem.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
            hmap.quasiMeasurePreserving).mono_measure
            (Measure.prod_mono (parabolicCylinderMeasure_le_volume Ω T) le_rfl))
        exact (contDiff_shiftedMollifier.continuous.aestronglyMeasurable.comp_snd).mul
          (hd_mem.aestronglyMeasurable.comp_fst.mul hg_shift)
      refine hdom.mono' haesm (.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (shiftedMollifier_nonneg p.2)]
      calc shiftedMollifier p.2 * (‖d p.1‖ * ‖g_ext (p.1 + ((0 : Euc N), ε * p.2))‖)
          ≤ shiftedMollifier p.2 * (‖d p.1‖ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_ext_bd _) (norm_nonneg _))
              (shiftedMollifier_nonneg p.2)
        _ = ‖d p.1‖ * shiftedMollifier p.2 := by ring
    have h3 : ∫ v : ℝ, shiftedMollifier v * H (ε * v) =
        ∫ z, (∫ v : ℝ, shiftedMollifier v * (d z * g_ext (z + ((0 : Euc N), ε * v)))) ∂μQ := by
      have hl : ∫ v : ℝ, shiftedMollifier v * H (ε * v) =
          ∫ v : ℝ, ∫ z, shiftedMollifier v * (d z * g_ext (z + ((0 : Euc N), ε * v))) ∂μQ :=
        integral_congr_ae (.of_forall fun v => by dsimp only [H]; rw [integral_const_mul])
      rw [hl, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    have h4 : ∫ z, (∫ v : ℝ, shiftedMollifier v * (d z * g_ext (z + ((0 : Euc N), ε * v)))) ∂μQ =
        ∫ t in Ioo 0 T, ∫ v : ℝ,
          shiftedMollifier v * (∫ x in Ω.1, d (x, t) * g_ext (x, t + ε * v)) := by
      have houter : ∫ z, (∫ v : ℝ, shiftedMollifier v *
            (d z * g_ext (z + ((0 : Euc N), ε * v)))) ∂μQ =
          ∫ t in Ioo 0 T, ∫ x in Ω.1, ∫ v : ℝ,
            shiftedMollifier v * (d (x, t) * g_ext (x, t + ε * v)) := by
        have hli := hprod_int.integral_prod_left
        rw [show μQ = μΩ.prod νT from parabolicCylinderMeasure_def Ω.1 T] at hli ⊢
        rw [integral_prod_symm _ hli]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ =>
          setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ =>
            integral_congr_ae (.of_forall fun v => by simp only [Prod.mk_add_mk, add_zero])
      rw [houter]
      have hslice_int : ∀ᵐ t ∂νT, Integrable (fun p : Euc N × ℝ =>
          shiftedMollifier p.2 * (d (p.1, t) * g_ext (p.1, t + ε * p.2))) (μΩ.prod volume) := by
        have hdom_t : ∀ᵐ t ∂νT, Integrable (fun x => d (x, t)) μΩ := by
          have hdi := hd_mem.integrable Fact.out
          rw [parabolicCylinderMeasure_def] at hdi
          exact hdi.prod_left_ae
        filter_upwards [hdom_t] with t hdt
        have hdom_p : Integrable (fun p : Euc N × ℝ => ‖d (p.1, t)‖ * shiftedMollifier p.2)
            (μΩ.prod volume) := hdt.norm.mul_prod integrable_shiftedMollifier
        have hmeas_g : AEStronglyMeasurable
            (fun p : Euc N × ℝ => g_ext (p.1, t + ε * p.2)) (μΩ.prod volume) := by
          have h1 : MeasurePreserving (fun p : Euc N × ℝ => (p.1, t + p.2))
              (volume.prod volume) (volume.prod volume) :=
            (MeasurePreserving.id volume).prod (measurePreserving_add_left volume t)
          have hmp2 : QuasiMeasurePreserving (fun p : Euc N × ℝ => (p.1, ε * p.2))
              (volume.prod volume) (volume.prod volume) := by
            refine ⟨(measurable_fst.prodMk
              (measurable_const.mul measurable_snd)).aemeasurable, ?_⟩
            have hfun : (fun p : Euc N × ℝ => (p.1, ε * p.2)) =
                Prod.map id (fun y : ℝ => ε * y) := rfl
            rw [hfun, ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul ε),
              Measure.map_id, Real.map_volume_mul_left hε.ne', Measure.prod_smul_right]
            exact Measure.AbsolutelyContinuous.rfl.smul_left _
          exact ((hg_ext_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            h1.quasiMeasurePreserving).comp_quasiMeasurePreserving hmp2).mono_measure
            (Measure.prod_mono Measure.restrict_le_self le_rfl)
        refine hdom_p.mono'
          ((contDiff_shiftedMollifier.continuous.aestronglyMeasurable.comp_snd).mul
            (hdt.aestronglyMeasurable.comp_fst.mul hmeas_g)) (.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (shiftedMollifier_nonneg p.2)]
        calc shiftedMollifier p.2 * (‖d (p.1, t)‖ * ‖g_ext (p.1, t + ε * p.2)‖)
            ≤ shiftedMollifier p.2 * (‖d (p.1, t)‖ * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_ext_bd _) (norm_nonneg _))
                (shiftedMollifier_nonneg p.2)
          _ = ‖d (p.1, t)‖ * shiftedMollifier p.2 := by ring
      refine integral_congr_ae (hslice_int.mono fun t ht => ?_)
      dsimp only
      rw [← integral_prod _ ht, integral_prod_symm _ ht]
      exact integral_congr_ae (.of_forall fun v => by dsimp only; rw [integral_const_mul])
    rw [h3, h4, h2]
  have htr_real : Tendsto (fun h : ℝ =>
      (eLpNorm (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), h)) - g_ext z) q
        (volume : Measure (Euc N × ℝ))).toReal) (𝓝 0) (𝓝 0) := by
    have htr' := (hg_ext_mem.tendsto_eLpNorm_comp_add_sub hq1.le hqt.ne).comp
      (by simpa only [id_eq, Prod.mk_zero_zero] using
        ((continuous_const (y := (0 : Euc N))).prodMk continuous_id).tendsto (0 : ℝ))
    simpa only [Function.comp_def, id_eq, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htr'
  have hH_dist : ∀ δ δ₀ : ℝ, ‖H δ - H δ₀‖ ≤ (eLpNorm d r μQ).toReal *
      (eLpNorm (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), δ - δ₀)) - g_ext z) q
        (volume : Measure (Euc N × ℝ))).toReal := fun δ δ₀ => by
    have hg1 : MemLp (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), δ))) q μQ :=
      (hg_ext_mem.comp_measurePreserving
        (measurePreserving_add_right volume ((0 : Euc N), δ))).mono_measure
          (parabolicCylinderMeasure_le_volume Ω T)
    have hg0 : MemLp (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), δ₀))) q μQ :=
      (hg_ext_mem.comp_measurePreserving
        (measurePreserving_add_right volume ((0 : Euc N), δ₀))).mono_measure
          (parabolicCylinderMeasure_le_volume Ω T)
    have hsub_eq : H δ - H δ₀ =
        ∫ z, d z * (g_ext (z + ((0 : Euc N), δ)) - g_ext (z + ((0 : Euc N), δ₀))) ∂μQ := by
      dsimp only [H]
      have hi1 : Integrable (fun z => d z * g_ext (z + ((0 : Euc N), δ))) μQ :=
        hd_mem.integrable_mul hg1
      have hi0 : Integrable (fun z => d z * g_ext (z + ((0 : Euc N), δ₀))) μQ :=
        hd_mem.integrable_mul hg0
      rw [← integral_sub hi1 hi0]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [hsub_eq]
    have h1 : ‖∫ z, d z * (g_ext (z + ((0 : Euc N), δ)) - g_ext (z + ((0 : Euc N), δ₀))) ∂μQ‖ ≤
        ∫ z, ‖d z‖ * ‖g_ext (z + ((0 : Euc N), δ)) - g_ext (z + ((0 : Euc N), δ₀))‖ ∂μQ :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (.of_forall fun z => norm_mul _ _))
    have h2 := integral_norm_mul_le_lp hd_mem (hg1.sub hg0)
    have hmp0 := measurePreserving_add_right (volume : Measure (Euc N × ℝ)) ((0 : Euc N), δ₀)
    have h3 : eLpNorm (fun z => g_ext (z + ((0 : Euc N), δ)) - g_ext (z + ((0 : Euc N), δ₀))) q μQ ≤
        eLpNorm (fun z => g_ext (z + ((0 : Euc N), δ - δ₀)) - g_ext z) q
          (volume : Measure (Euc N × ℝ)) := by
      refine (eLpNorm_mono_measure _ (parabolicCylinderMeasure_le_volume Ω T)).trans_eq ?_
      have hcomp_eq : (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), δ)) -
          g_ext (z + ((0 : Euc N), δ₀))) =
          (fun w : Euc N × ℝ => g_ext (w + ((0 : Euc N), δ - δ₀)) - g_ext w) ∘
            (fun z : Euc N × ℝ => z + ((0 : Euc N), δ₀)) := by
        ext ⟨x, t⟩
        simp only [Function.comp_apply, Prod.mk_add_mk, add_zero]
        rw [show t + δ₀ + (δ - δ₀) = t + δ by ring]
      rw [hcomp_eq]
      exact eLpNorm_comp_measurePreserving
        ((hg_ext_mem.comp_measurePreserving
          (measurePreserving_add_right volume ((0 : Euc N), δ - δ₀))).sub
            hg_ext_mem).aestronglyMeasurable hmp0
    have hne_top : eLpNorm (fun z : Euc N × ℝ =>
        g_ext (z + ((0 : Euc N), δ - δ₀)) - g_ext z) q (volume : Measure (Euc N × ℝ)) ≠ ⊤ :=
      ((hg_ext_mem.comp_measurePreserving
        (measurePreserving_add_right volume ((0 : Euc N), δ - δ₀))).sub hg_ext_mem).eLpNorm_ne_top
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hne_top h3) ENNReal.toReal_nonneg)
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro δ₀
    refine Metric.continuousAt_iff.2 fun η hη => ?_
    have hmul_tend : Tendsto (fun h : ℝ => (eLpNorm d r μQ).toReal *
        (eLpNorm (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), h)) - g_ext z) q
          (volume : Measure (Euc N × ℝ))).toReal) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using htr_real.const_mul (eLpNorm d r μQ).toReal
    obtain ⟨ρ, hρ, hρ_lt⟩ :=
      Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hmul_tend η hη)
    refine ⟨ρ, hρ, fun δ hδ => ?_⟩
    have hlt := hρ_lt (by simpa [Real.dist_eq] using hδ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)] at hlt
    rw [Real.dist_eq]
    exact (hH_dist δ δ₀).trans_lt hlt
  have hH0 : H 0 = 0 := by
    let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.2 (by positivity)
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hH_bd : ∀ δ, ‖H δ‖ ≤ ∫ z, ‖d z‖ ∂μQ := fun δ => by
      have hg_shift_mem : MemLp (fun z : Euc N × ℝ => g_ext (z + ((0 : Euc N), δ))) q μQ :=
        (hg_ext_mem.comp_measurePreserving
          (measurePreserving_add_right volume ((0 : Euc N), δ))).mono_measure
            (parabolicCylinderMeasure_le_volume Ω T)
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono (hd_mem.integrable_mul hg_shift_mem).norm
        (hd_mem.integrable Fact.out).norm fun z => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hg_ext_bd _) (norm_nonneg _)).trans_eq (mul_one _)
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun n v => shiftedMollifier v * H (ε n * v))
      (fun v : ℝ => shiftedMollifier v * ∫ z, ‖d z‖ ∂μQ)
      (fun n => (contDiff_shiftedMollifier.continuous.mul
        (hH_cont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (integrable_shiftedMollifier.mul_const _)
      (fun n => .of_forall fun v => by
        rw [norm_mul, Real.norm_of_nonneg (shiftedMollifier_nonneg v)]
        exact mul_le_mul_of_nonneg_left (hH_bd (ε n * v)) (shiftedMollifier_nonneg v))
      (.of_forall fun v => by
        have hmul : Tendsto (fun n => ε n * v) atTop (𝓝 0) := by
          simpa only [zero_mul] using hε_tend.mul_const v
        exact (hH_cont.continuousAt.tendsto.comp hmul).const_mul (shiftedMollifier v))
    have hconst0 : (fun n : ℕ => ∫ v : ℝ, shiftedMollifier v * H (ε n * v)) = fun _ => 0 :=
      funext fun n => hH_zero (ε n) (hε_pos n)
    rw [hconst0] at hlim
    have heq : (0 : ℝ) = ∫ v : ℝ, shiftedMollifier v * H 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    rw [integral_mul_const, integral_shiftedMollifier, one_mul] at heq
    exact heq.symm
  have habs_int : ∫ z, |d z| ∂μQ = 0 := by
    rw [← hH0]
    dsimp only [H]
    refine integral_congr_ae ?_
    have hmem_Q : ∀ᵐ z ∂μQ, z ∈ Ω.1 ×ˢ Ioo (0 : ℝ) T := by
      rw [show μQ = (volume : Measure (Euc N × ℝ)).restrict (Ω.1 ×ˢ Ioo (0 : ℝ) T) by
        dsimp only [μQ]
        rw [parabolicCylinderMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod]]
      exact ae_restrict_mem (Ω.isOpen.measurableSet.prod measurableSet_Ioo)
    filter_upwards [hmem_Q] with z hz
    simp only [Prod.mk_zero_zero, add_zero, g_ext, Set.indicator_of_mem hz, g_fun]
    split_ifs with hnn
    · rw [mul_one, abs_of_nonneg hnn]
    · rw [mul_neg_one, abs_of_neg (not_le.1 hnn)]
  have habs_zero : (fun z => |d z|) =ᵐ[μQ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z => abs_nonneg (d z))
      (hd_mem.integrable Fact.out).norm).1 habs_int
  exact habs_zero.mono fun z hz => abs_eq_zero.1 hz

end ShiftedMollifier

end TauCeti.PDE
end
end
