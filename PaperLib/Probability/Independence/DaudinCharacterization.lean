module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.Conditional

/-!
# Daudin's $L^2$ Orthogonality Characterization of Conditional Independence

This module develops $L^1$ conditional-expectation collapse, weak union for conditionally
independent families, Daudin's (1980) $L^2$ orthogonality characterization of conditional
independence (in both $\sigma$-algebra and random-variable form), and a nonnegative $L^1$
product-factorization lemma avoiding $L^2$ assumptions on the conditioning-side factor.

## Main declarations

- `ProbabilityTheory.CondIndep.sup_cond_left`, `ProbabilityTheory.CondIndep.sup_cond_right`:
  absorbing the conditioning $\sigma$-algebra into either side of `CondIndep`.
- `ProbabilityTheory.CondIndep.condExp_sup_left_eq`,
  `ProbabilityTheory.CondIndep.condExp_sup_right_eq`: $L^1$ conditional-expectation collapse
  `P[f | mY ⊔ mZ] =ᵐ[P] P[f | mZ]` for integrable `mX ⊔ mZ`-measurable `f`.
- `ProbabilityTheory.CondIndep.iCondIndep_sup_left`,
  `ProbabilityTheory.CondIndep.iCondIndepFun_sup_left`: weak union for families of
  $\sigma$-algebras and random variables.
- `ProbabilityTheory.CondIndep.integral_sub_condExp_mul_eq_zero`,
  `ProbabilityTheory.CondIndep.integral_mul_eq_integral_condExp_mul_of_nonneg`: Daudin $L^2$
  orthogonality and nonnegative $L^1$ conditional-expectation factorization.
- `ProbabilityTheory.condIndep_iff_forall_integral_sub_condExp_mul_eq_zero`: Daudin's (1980)
  $\sigma$-algebra characterization of `CondIndep`.
- `ProbabilityTheory.CondIndepFun.integral_sub_condExp_mul_eq_zero`,
  `ProbabilityTheory.CondIndepFun.integral_mul_eq_integral_condExp_mul_of_nonneg`,
  `ProbabilityTheory.condIndepFun_iff_forall_integral_sub_condExp_mul_eq_zero`: random-variable
  orthogonality, nonnegative $L^1$ factorization, and Daudin's (1980) characterization of
  `CondIndepFun`.
- `ProbabilityTheory.exists_nontrivial_condIndepFun_daudin`,
  `ProbabilityTheory.exists_nontrivial_not_condIndepFun_daudin`: nontrivial positive and negative
  separation witnesses on `Bool × Bool × Bool`.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter MeasurableSpace
open scoped ENNReal Topology MeasureTheory

section CollapseAndWeakUnion

/-- Every `m`-simple real function on a finite measure space with `m ≤ mΩ` is integrable. -/
private lemma simpleFunc_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (s : @SimpleFunc Ω m ℝ) :
    Integrable (s : Ω → ℝ) P := by
  obtain ⟨C, hC⟩ := s.exists_forall_norm_le
  exact (MemLp.of_bound (s.stronglyMeasurable.mono hm).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)).integrable one_le_two

/-- Absorbing the conditioning $\sigma$-algebra into the left argument of `CondIndep`. -/
theorem CondIndep.sup_cond_left {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω} (hmX : mX ≤ mΩ)
    (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P) :
    CondIndep mZ (mX ⊔ mZ) mY hmZ P := by
  classical
  let p1 : Set (Set Ω) :=
    {s | ∃ tX tZ, MeasurableSet[mX] tX ∧ MeasurableSet[mZ] tZ ∧ s = tX ∩ tZ}
  let p2 : Set (Set Ω) := {s | MeasurableSet[mY] s}
  refine CondIndepSets.condIndep (sup_le hmX hmZ) hmY
    (MeasurableSpace.isPiSystem_inter_measurableSet mX mZ)
    (@MeasurableSpace.isPiSystem_measurableSet Ω mY)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mX mZ)
    (@MeasurableSpace.generateFrom_measurableSet Ω mY).symm ?_
  rw [condIndepSets_iff]
  · rintro _ t2 ⟨tX, tZ, htX, htZ, rfl⟩ ht2
    have hCI_sets := (condIndep_iff mZ mX mY hmZ hmX hmY P).mp hCI tX t2 htX ht2
    have hmX_tX : MeasurableSet[mΩ] tX := hmX _ htX
    have hmY_t2 : MeasurableSet[mΩ] t2 := hmY _ ht2
    have h_inter1 : P⟦(tX ∩ tZ) ∩ t2 | mZ⟧ =ᵐ[P]
        tZ.indicator (P⟦tX ∩ t2 | mZ⟧) := by
      have h_ind : ((tX ∩ tZ) ∩ t2).indicator (fun _ ↦ (1 : ℝ)) =
          tZ.indicator ((tX ∩ t2).indicator (fun _ ↦ (1 : ℝ))) := by
        ext ω
        by_cases h1 : ω ∈ tX <;> by_cases h2 : ω ∈ tZ <;> by_cases h3 : ω ∈ t2 <;>
          simp [h1, h2, h3]
      have h_int : Integrable ((tX ∩ t2).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hmX_tX.inter hmY_t2)
      exact (condExp_congr_ae (Filter.EventuallyEq.of_eq h_ind)).trans
        (condExp_indicator h_int htZ)
    have h_inter2 : P⟦tX ∩ tZ | mZ⟧ =ᵐ[P] tZ.indicator (P⟦tX | mZ⟧) := by
      have h_ind : (tX ∩ tZ).indicator (fun _ ↦ (1 : ℝ)) =
          tZ.indicator (tX.indicator (fun _ ↦ (1 : ℝ))) := by
        ext ω
        by_cases h1 : ω ∈ tX <;> by_cases h2 : ω ∈ tZ <;> simp [h1, h2]
      have h_int : Integrable (tX.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hmX_tX
      exact (condExp_congr_ae (Filter.EventuallyEq.of_eq h_ind)).trans
        (condExp_indicator h_int htZ)
    filter_upwards [h_inter1, h_inter2, hCI_sets] with ω h1 h2 h3
    rw [h1, Pi.mul_apply, h2]
    by_cases hω : ω ∈ tZ
    · simp [hω, h3]
    · simp [hω]
  · rintro _ ⟨tX, tZ, htX, htZ, rfl⟩
    exact (hmX _ htX).inter (hmZ _ htZ)
  · intro s hs
    exact hmY _ hs

/-- Absorbing the conditioning $\sigma$-algebra into the right argument of `CondIndep`. -/
theorem CondIndep.sup_cond_right {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω} (hmX : mX ≤ mΩ)
    (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P) :
    CondIndep mZ mX (mY ⊔ mZ) hmZ P :=
  (hCI.symm.sup_cond_left hmY hmX).symm

/-- Conditional expectation collapse for `SimpleFunc`s measurable with respect to `mX ⊔ mZ`. -/
private lemma condExp_sup_left_eq_simpleFunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P)
    (s : @SimpleFunc Ω (mX ⊔ mZ) ℝ) :
    P[s | mY ⊔ mZ] =ᵐ[P] P[s | mZ] := by
  have hmXZ : mX ⊔ mZ ≤ mΩ := sup_le hmX hmZ
  have hCI' : CondIndep mZ (mX ⊔ mZ) mY hmZ P := hCI.sup_cond_left hmX hmY
  refine @SimpleFunc.induction Ω ℝ (mX ⊔ mZ) _ (fun g ↦ P[g | mY ⊔ mZ] =ᵐ[P] P[g | mZ])
    (fun c A hA ↦ ?_) (fun g₁ g₂ _ h1 h2 ↦ ?_) s
  · have h_piece : ⇑(@SimpleFunc.piecewise Ω ℝ (mX ⊔ mZ) A hA
        (@SimpleFunc.const Ω ℝ (mX ⊔ mZ) c) (@SimpleFunc.const Ω ℝ (mX ⊔ mZ) 0)) =
        c • A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    have h_ind := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmY hmZ hmXZ
      hCI'.symm hA
    calc P[⇑(@SimpleFunc.piecewise Ω ℝ (mX ⊔ mZ) A hA
            (@SimpleFunc.const Ω ℝ (mX ⊔ mZ) c) (@SimpleFunc.const Ω ℝ (mX ⊔ mZ) 0)) | mY ⊔ mZ]
        = P[c • A.indicator (fun _ ↦ (1 : ℝ)) | mY ⊔ mZ] := by rw [h_piece]
      _ =ᵐ[P] c • P[A.indicator (fun _ ↦ (1 : ℝ)) | mY ⊔ mZ] := condExp_smul c _ (mY ⊔ mZ)
      _ =ᵐ[P] c • P[A.indicator (fun _ ↦ (1 : ℝ)) | mZ] :=
          h_ind.mono fun ω hω ↦ by simp [hω]
      _ =ᵐ[P] P[c • A.indicator (fun _ ↦ (1 : ℝ)) | mZ] := (condExp_smul c _ mZ).symm
      _ = P[⇑(@SimpleFunc.piecewise Ω ℝ (mX ⊔ mZ) A hA
            (@SimpleFunc.const Ω ℝ (mX ⊔ mZ) c) (@SimpleFunc.const Ω ℝ (mX ⊔ mZ) 0)) | mZ] := by
          rw [h_piece]
  · have hg₁_int : Integrable (g₁ : Ω → ℝ) P := simpleFunc_integrable hmXZ g₁
    have hg₂_int : Integrable (g₂ : Ω → ℝ) P := simpleFunc_integrable hmXZ g₂
    have h_add_eq : ⇑(g₁ + g₂) = (g₁ : Ω → ℝ) + (g₂ : Ω → ℝ) := rfl
    rw [h_add_eq]
    exact (condExp_add hg₁_int hg₂_int (mY ⊔ mZ)).trans
      ((h1.add h2).trans (condExp_add hg₁_int hg₂_int mZ).symm)

/-- **$L^1$ conditional expectation collapse (left side).** If `mX` and `mY` are conditionally
independent given `mZ`, then for every integrable `mX ⊔ mZ`-measurable function `f`, conditioning
`f` on `mY ⊔ mZ` agrees `P`-almost everywhere with conditioning `f` on `mZ`. -/
theorem CondIndep.condExp_sup_left_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P)
    {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable[mX ⊔ mZ] f P) (hf_int : Integrable f P) :
    P[f | mY ⊔ mZ] =ᵐ[P] P[f | mZ] := by
  let g : Ω → ℝ := hf_meas.mk f
  have hg_sm : StronglyMeasurable[mX ⊔ mZ] g := hf_meas.stronglyMeasurable_mk
  have hfg : f =ᵐ[P] g := hf_meas.ae_eq_mk
  have hg_int : Integrable g P := hf_int.congr hfg
  let gs : ℕ → @SimpleFunc Ω (mX ⊔ mZ) ℝ :=
    @SimpleFunc.approxOn ℝ Ω _ _ _ (mX ⊔ mZ) g hg_sm.measurable Set.univ 0 (Set.mem_univ 0) _
  have hmXZ : mX ⊔ mZ ≤ mΩ := sup_le hmX hmZ
  have hmYZ : mY ⊔ mZ ≤ mΩ := sup_le hmY hmZ
  have hgs_tendsto : ∀ ω, Tendsto (fun n ↦ (gs n : Ω → ℝ) ω) atTop (𝓝 (g ω)) := fun ω ↦
    @SimpleFunc.tendsto_approxOn ℝ Ω _ _ _ (mX ⊔ mZ) g hg_sm.measurable Set.univ 0
      (Set.mem_univ 0) _ ω (by simp)
  have hgs_bound : ∀ n ω, ‖(gs n : Ω → ℝ) ω‖ ≤ 2 * ‖g ω‖ := fun n ω ↦ by
    have h_ed := @SimpleFunc.edist_approxOn_y0_le ℝ Ω _ _ _ (mX ⊔ mZ) g hg_sm.measurable
      Set.univ 0 (Set.mem_univ 0) _ ω n
    rw [edist_zero_left, edist_zero_left, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h_ed
    simpa only [NNReal.coe_add, coe_nnNorm, two_mul] using h_ed
  have h_bound_int : Integrable (fun ω ↦ 2 * ‖g ω‖) P := hg_int.norm.const_mul 2
  have hgs_int : ∀ n, Integrable (gs n : Ω → ℝ) P := fun n ↦ simpleFunc_integrable hmXZ (gs n)
  have hL1_YZ : Tendsto (fun n ↦ condExpL1 hmYZ P (gs n : Ω → ℝ))
      atTop (𝓝 (condExpL1 hmYZ P g)) :=
    tendsto_condExpL1_of_dominated_convergence hmYZ (fun ω ↦ 2 * ‖g ω‖)
      (fun n ↦ (hgs_int n).aestronglyMeasurable) h_bound_int
      (fun n ↦ Filter.Eventually.of_forall (hgs_bound n))
      (Filter.Eventually.of_forall hgs_tendsto)
  have hL1_Z : Tendsto (fun n ↦ condExpL1 hmZ P (gs n : Ω → ℝ)) atTop (𝓝 (condExpL1 hmZ P g)) :=
    tendsto_condExpL1_of_dominated_convergence hmZ (fun ω ↦ 2 * ‖g ω‖)
      (fun n ↦ (hgs_int n).aestronglyMeasurable) h_bound_int
      (fun n ↦ Filter.Eventually.of_forall (hgs_bound n))
      (Filter.Eventually.of_forall hgs_tendsto)
  have hL1_eq : ∀ n,
      condExpL1 hmYZ P (gs n : Ω → ℝ) = condExpL1 hmZ P (gs n : Ω → ℝ) := fun n ↦ by
    ext1
    exact (condExp_ae_eq_condExpL1 hmYZ _).symm.trans
      ((condExp_sup_left_eq_simpleFunc hmX hmY hCI (gs n)).trans (condExp_ae_eq_condExpL1 hmZ _))
  have hL1_lim_eq : condExpL1 hmYZ P g = condExpL1 hmZ P g :=
    tendsto_nhds_unique_of_eventuallyEq hL1_YZ hL1_Z (Filter.Eventually.of_forall hL1_eq)
  have hg_collapse : P[g | mY ⊔ mZ] =ᵐ[P] P[g | mZ] := by
    refine (condExp_ae_eq_condExpL1 hmYZ g).trans ?_
    rw [hL1_lim_eq]
    exact (condExp_ae_eq_condExpL1 hmZ g).symm
  exact (condExp_congr_ae hfg).trans (hg_collapse.trans (condExp_congr_ae hfg.symm))

/-- **$L^1$ conditional expectation collapse (right side).** Symmetric form of
`ProbabilityTheory.CondIndep.condExp_sup_left_eq`. -/
theorem CondIndep.condExp_sup_right_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P)
    {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable[mY ⊔ mZ] f P) (hf_int : Integrable f P) :
    P[f | mX ⊔ mZ] =ᵐ[P] P[f | mZ] :=
  hCI.symm.condExp_sup_left_eq hmY hmX hf_meas hf_int

/-- **Weak union for families of $\sigma$-algebras.** If `mX` and `mY` are conditionally
independent given `mZ`, and a family `m` is conditionally independent given `mZ` with
`m i ≤ mY ⊔ mZ` for all `i`, then `m` remains conditionally independent given `mX ⊔ mZ`. -/
theorem CondIndep.iCondIndep_sup_left {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P)
    {m : ι → MeasurableSpace Ω} (hm_ind : iCondIndep mZ hmZ m P)
    (hm_le : ∀ i, m i ≤ mY ⊔ mZ) :
    iCondIndep (mX ⊔ mZ) (sup_le hmX hmZ) m P := by
  have hmXZ : mX ⊔ mZ ≤ mΩ := sup_le hmX hmZ
  have hmYZ : mY ⊔ mZ ≤ mΩ := sup_le hmY hmZ
  have hCI' : CondIndep mZ (mX ⊔ mZ) (mY ⊔ mZ) hmZ P :=
    (hCI.sup_cond_left hmX hmY).sup_cond_right hmXZ hmY
  rw [iCondIndep_iff _ _ _ (fun i ↦ (hm_le i).trans hmYZ)] at hm_ind ⊢
  intro s f hf
  have h_inter_meas : MeasurableSet[mY ⊔ mZ] (⋂ i ∈ s, f i) :=
    Finset.measurableSet_biInter s fun i hi ↦ (hm_le i) _ (hf i hi)
  have h_inter_drop : P⟦⋂ i ∈ s, f i | mX ⊔ mZ⟧ =ᵐ[P] P⟦⋂ i ∈ s, f i | mZ⟧ := by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmXZ hmZ hmYZ hCI'
      h_inter_meas
    simpa only [sup_assoc, sup_idem] using h
  have h_each_drop : ∀ i ∈ s, P⟦f i | mX ⊔ mZ⟧ =ᵐ[P] P⟦f i | mZ⟧ := fun i hi ↦ by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmXZ hmZ hmYZ hCI'
      ((hm_le i) _ (hf i hi))
    simpa only [sup_assoc, sup_idem] using h
  have h_each_ae : ∀ᵐ ω ∂P, ∀ i ∈ (s : Set ι),
      (P⟦f i | mX ⊔ mZ⟧) ω = (P⟦f i | mZ⟧) ω :=
    (ae_ball_iff s.countable_toSet).mpr fun i hi ↦ h_each_drop i hi
  filter_upwards [h_inter_drop, hm_ind s hf, h_each_ae] with ω h1 h2 h3
  rw [h1, h2]
  simp only [Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi ↦ (h3 i hi).symm

/-- **Weak union for families of random variables.** If `mX` and `mY` are conditionally
independent given `mZ`, and `ε` is a `mZ`-conditionally independent family of `mY ⊔ mZ`-measurable
random variables, then `ε` is conditionally independent given `mX ⊔ mZ`. -/
theorem CondIndep.iCondIndepFun_sup_left {Ω ι δ : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace δ] {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {mX mY mZ : MeasurableSpace Ω} (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ}
    (hCI : CondIndep mZ mX mY hmZ P) {ε : ι → Ω → δ} (hε_ind : iCondIndepFun mZ hmZ ε P)
    (hε_meas : ∀ i, Measurable[mY ⊔ mZ] (ε i)) :
    iCondIndepFun (mX ⊔ mZ) (sup_le hmX hmZ) ε P := by
  rw [iCondIndepFun_iff_iCondIndep] at hε_ind ⊢
  exact hCI.iCondIndep_sup_left hmX hmY hε_ind fun i ↦ (hε_meas i).comap_le

end CollapseAndWeakUnion

section DaudinOrthogonalityAndFactorization

/-- Constant functions are strongly measurable with respect to any σ-algebra. -/
private lemma stronglyMeasurable_const_at {Ω : Type*} (m : MeasurableSpace Ω) (c : ℝ) :
    StronglyMeasurable[m] (fun _ : Ω ↦ c) :=
  ⟨fun _ ↦ @SimpleFunc.const Ω ℝ m c, fun _ ↦ tendsto_const_nhds⟩

/-- **Daudin's $L^2$ orthogonality (forward direction).** Under `CondIndep mZ mX mY hmZ P`, every
`L²` `mX ⊔ mZ`-measurable `f` satisfies `∫ (f - P[f | mZ]) * g ∂P = 0` against every `L²`
`mY ⊔ mZ`-measurable `g`. -/
theorem CondIndep.integral_sub_condExp_mul_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ} (hCI : CondIndep mZ mX mY hmZ P)
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable[mX ⊔ mZ] f P)
    (hg_meas : AEStronglyMeasurable[mY ⊔ mZ] g P) (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) :
    ∫ ω, (f ω - P[f | mZ] ω) * g ω ∂P = 0 := by
  have hmYZ : mY ⊔ mZ ≤ mΩ := sup_le hmY hmZ
  have hf_int : Integrable f P := hf2.integrable one_le_two
  have hce2 : MemLp (P[f | mZ]) 2 P := hf2.condExp one_le_two
  have hdiff2 : MemLp (fun ω ↦ f ω - P[f | mZ] ω) 2 P := hf2.sub hce2
  have hdiff_int : Integrable (fun ω ↦ f ω - P[f | mZ] ω) P := hf_int.sub integrable_condExp
  have hprod_int : Integrable (fun ω ↦ (f ω - P[f | mZ] ω) * g ω) P :=
    hdiff2.integrable_mul hg2
  have h_pull : P[(fun ω ↦ (f ω - P[f | mZ] ω) * g ω) | mY ⊔ mZ] =ᵐ[P]
      P[(fun ω ↦ f ω - P[f | mZ] ω) | mY ⊔ mZ] * g :=
    condExp_mul_of_aestronglyMeasurable_right hg_meas hprod_int hdiff_int
  have h_sub : P[(fun ω ↦ f ω - P[f | mZ] ω) | mY ⊔ mZ] =ᵐ[P]
      P[f | mY ⊔ mZ] - P[P[f | mZ] | mY ⊔ mZ] :=
    condExp_sub hf_int integrable_condExp (mY ⊔ mZ)
  have h_collapse : P[f | mY ⊔ mZ] =ᵐ[P] P[f | mZ] :=
    hCI.condExp_sup_left_eq hmX hmY hf_meas hf_int
  have h_idem : P[P[f | mZ] | mY ⊔ mZ] = P[f | mZ] :=
    condExp_of_stronglyMeasurable hmYZ (stronglyMeasurable_condExp.mono le_sup_right)
      integrable_condExp
  have h_ce_zero : P[(fun ω ↦ (f ω - P[f | mZ] ω) * g ω) | mY ⊔ mZ] =ᵐ[P] 0 := by
    filter_upwards [h_pull, h_sub, h_collapse] with ω hp hs hc
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at hp hs hc ⊢
    rw [hp, hs, hc, h_idem, sub_self, zero_mul]
  calc ∫ ω, (f ω - P[f | mZ] ω) * g ω ∂P
      = ∫ ω, P[(fun ω ↦ (f ω - P[f | mZ] ω) * g ω) | mY ⊔ mZ] ω ∂P :=
        (integral_condExp hmYZ).symm
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae h_ce_zero
    _ = 0 := integral_zero _ _

/-- **Nonnegative $L^1$ conditional-expectation factorization.** If `mX` and `mY` are
conditionally independent given `mZ`, `f ≥ 0` a.e. is integrable and `mX ⊔ mZ`-measurable, `g` is
`mY ⊔ mZ`-measurable, and both `f * g` and `P[f | mZ] * g` are integrable (with no $L^2$
assumption on `g`), then `∫ f * g ∂P = ∫ P[f | mZ] * g ∂P`. -/
theorem CondIndep.integral_mul_eq_integral_condExp_mul_of_nonneg {Ω : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {mX mY mZ : MeasurableSpace Ω} (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) {hmZ : mZ ≤ mΩ}
    (hCI : CondIndep mZ mX mY hmZ P) {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable[mX ⊔ mZ] f P)
    (hg_meas : AEStronglyMeasurable[mY ⊔ mZ] g P) (hf_nn : 0 ≤ᵐ[P] f) (hf_int : Integrable f P)
    (hfg_int : Integrable (fun ω ↦ f ω * g ω) P)
    (hce_int : Integrable (fun ω ↦ P[f | mZ] ω * g ω) P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, P[f | mZ] ω * g ω ∂P := by
  classical
  let f_k : ℕ → Ω → ℝ := fun k ω ↦ max 0 (min (f ω) (k : ℝ))
  let g_k : ℕ → Ω → ℝ := fun k ω ↦ if |g ω| ≤ (k : ℝ) then g ω else 0
  have hf_k_meas : ∀ k, AEStronglyMeasurable[mX ⊔ mZ] (f_k k) P := fun k ↦ by
    let f' : Ω → ℝ := hf_meas.mk f
    have h_ae : f_k k =ᵐ[P] fun ω ↦ max 0 (min (f' ω) (k : ℝ)) :=
      hf_meas.ae_eq_mk.mono fun ω hω ↦ by dsimp [f_k, f']; rw [hω]
    have h_sm : StronglyMeasurable[mX ⊔ mZ] (fun ω ↦ max 0 (min (f' ω) (k : ℝ))) :=
      continuous_max.comp_stronglyMeasurable
        ((stronglyMeasurable_const_at (mX ⊔ mZ) 0).prodMk
          (continuous_min.comp_stronglyMeasurable
            (hf_meas.stronglyMeasurable_mk.prodMk
              (stronglyMeasurable_const_at (mX ⊔ mZ) (k : ℝ)))))
    exact AEStronglyMeasurable.congr h_sm.aestronglyMeasurable h_ae.symm
  have hg_k_meas : ∀ k, AEStronglyMeasurable[mY ⊔ mZ] (g_k k) P := fun k ↦ by
    let g' : Ω → ℝ := hg_meas.mk g
    let s : Set Ω := {ω | |g' ω| ≤ (k : ℝ)}
    have hs : MeasurableSet[mY ⊔ mZ] s :=
      @measurableSet_le _ _ _ _ _ (mY ⊔ mZ) _ _ _ _ _
        (continuous_abs.measurable.comp hg_meas.stronglyMeasurable_mk.measurable)
        (@measurable_const _ _ _ (mY ⊔ mZ) _)
    have h_ae : g_k k =ᵐ[P] s.indicator g' := by
      filter_upwards [hg_meas.ae_eq_mk] with ω hω
      change (if |g ω| ≤ (k : ℝ) then g ω else 0) = s.indicator g' ω
      rw [show g ω = g' ω from hω, Set.indicator_apply]
      rfl
    exact AEStronglyMeasurable.congr
      ((hg_meas.stronglyMeasurable_mk.indicator hs).aestronglyMeasurable) h_ae.symm
  have hf_k_mem2 : ∀ k, MemLp (f_k k) 2 P := fun k ↦ by
    refine MemLp.of_bound ((hf_k_meas k).mono (sup_le hmX hmZ)) (k : ℝ) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (Nat.cast_nonneg k) (min_le_right _ _)
  have hg_k_mem2 : ∀ k, MemLp (g_k k) 2 P := fun k ↦ by
    refine MemLp.of_bound ((hg_k_meas k).mono (sup_le hmY hmZ)) (k : ℝ) ?_
    filter_upwards with ω
    dsimp [g_k]
    split_ifs with h
    · exact h
    · simp [Nat.cast_nonneg k]
  have h_eq_k : ∀ k, ∫ ω, f_k k ω * g_k k ω ∂P = ∫ ω, P[f_k k | mZ] ω * g_k k ω ∂P := fun k ↦ by
    have h0 := hCI.integral_sub_condExp_mul_eq_zero hmX hmY (hf_k_meas k) (hg_k_meas k)
      (hf_k_mem2 k) (hg_k_mem2 k)
    have h1 : Integrable (fun ω ↦ f_k k ω * g_k k ω) P :=
      (hf_k_mem2 k).integrable_mul (hg_k_mem2 k)
    have h2 : Integrable (fun ω ↦ P[f_k k | mZ] ω * g_k k ω) P :=
      ((hf_k_mem2 k).condExp one_le_two).integrable_mul (hg_k_mem2 k)
    have h_sub : (fun ω ↦ (f_k k ω - P[f_k k | mZ] ω) * g_k k ω) =
        fun ω ↦ f_k k ω * g_k k ω - P[f_k k | mZ] ω * g_k k ω := by
      ext ω; ring
    rw [h_sub, integral_sub h1 h2] at h0
    exact sub_eq_zero.mp h0
  have hf_k_int : ∀ k, Integrable (f_k k) P := fun k ↦ (hf_k_mem2 k).integrable one_le_two
  have hf_k_le_f : ∀ k, f_k k ≤ᵐ[P] f := fun k ↦
    hf_nn.mono fun ω hω ↦ max_le hω (min_le_left _ _)
  have hf_k_mono : ∀ k, f_k k ≤ f_k (k + 1) := fun k ω ↦
    max_le_max_left 0 (min_le_min_left (f ω) (Nat.cast_le.mpr (Nat.le_succ k)))
  have hce_nn : 0 ≤ᵐ[P] P[f | mZ] := condExp_nonneg hf_nn
  have hce_k_nn : ∀ k, 0 ≤ᵐ[P] P[f_k k | mZ] := fun k ↦
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ le_max_left 0 _)
  have hce_k_le : ∀ k, P[f_k k | mZ] ≤ᵐ[P] P[f | mZ] := fun k ↦
    condExp_mono (hf_k_int k) hf_int (hf_k_le_f k)
  have hce_k_mono : ∀ k, P[f_k k | mZ] ≤ᵐ[P] P[f_k (k + 1) | mZ] := fun k ↦
    condExp_mono (hf_k_int k) (hf_k_int (k + 1)) (Filter.Eventually.of_forall (hf_k_mono k))
  let L : Ω → ℝ := fun ω ↦ ⨆ k : ℕ, P[f_k k | mZ] ω
  have h_ae_all : ∀ᵐ ω ∂P, (∀ k, 0 ≤ P[f_k k | mZ] ω) ∧
      (∀ k, P[f_k k | mZ] ω ≤ P[f_k (k + 1) | mZ] ω) ∧
      (∀ k, P[f_k k | mZ] ω ≤ P[f | mZ] ω) := by
    filter_upwards [ae_all_iff.mpr hce_k_nn, ae_all_iff.mpr hce_k_mono,
      ae_all_iff.mpr hce_k_le] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hL_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[f_k k | mZ] ω) atTop (𝓝 (L ω)) := by
    filter_upwards [h_ae_all] with ω ⟨_, h_mono, h_le⟩
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ h_mono) ⟨P[f | mZ] ω,
      Set.forall_mem_range.mpr h_le⟩
  have hL_bdd : ∀ᵐ ω ∂P, 0 ≤ L ω ∧ L ω ≤ P[f | mZ] ω := by
    filter_upwards [h_ae_all] with ω ⟨h0, _, h_le⟩
    exact ⟨le_ciSup_of_le ⟨P[f | mZ] ω, Set.forall_mem_range.mpr h_le⟩ 0 (h0 0),
      ciSup_le h_le⟩
  have hce_k_meas : ∀ k, AEStronglyMeasurable[mΩ] (P[f_k k | mZ]) P := fun k ↦
    (stronglyMeasurable_condExp.mono hmZ).aestronglyMeasurable
  have hL_meas : AEStronglyMeasurable[mΩ] L P :=
    aestronglyMeasurable_of_tendsto_ae atTop hce_k_meas hL_tendsto
  have hL_int : Integrable L P := by
    refine (integrable_condExp (m := mZ) (μ := P) (f := f)).mono' hL_meas ?_
    filter_upwards [hL_bdd] with ω ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have h_f_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ f_k k ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hf_nn] with ω hω
    dsimp at hω
    obtain ⟨N, hN⟩ := exists_nat_ge (f ω)
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hk_le : f ω ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
    simp only [f_k, min_eq_left hk_le, max_eq_right hω]
  have h_L1_f : Tendsto (fun k ↦ ∫ ω, |f ω - f_k k ω| ∂P) atTop (𝓝 0) := by
    have h_res := tendsto_integral_of_dominated_convergence (F := fun k ω ↦ |f ω - f_k k ω|)
      (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ |f ω|)
      (fun k ↦ (hf_int.sub (hf_k_int k)).abs.aestronglyMeasurable) hf_int.norm
      (fun k ↦ by
        filter_upwards [hf_nn, hf_k_le_f k] with ω h0 hle
        dsimp at h0 hle
        have hk0 : 0 ≤ f_k k ω := le_max_left 0 _
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg h0]
        linarith)
      (by
        filter_upwards [h_f_tendsto] with ω hω
        simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := f ω)).sub hω).abs)
    simpa only [integral_zero] using h_res
  have h_L1_ce : Tendsto (fun k ↦ ∫ ω, |P[f | mZ] ω - P[f_k k | mZ] ω| ∂P) atTop (𝓝 0) := by
    have h_le : ∀ k, ∫ ω, |P[f | mZ] ω - P[f_k k | mZ] ω| ∂P ≤ ∫ ω, |f ω - f_k k ω| ∂P :=
      fun k ↦ by
        calc ∫ ω, |P[f | mZ] ω - P[f_k k | mZ] ω| ∂P
            = ∫ ω, |P[f - f_k k | mZ] ω| ∂P := by
              refine integral_congr_ae
                ((condExp_sub hf_int (hf_k_int k) mZ).symm.mono fun ω hω ↦ ?_)
              dsimp at hω ⊢
              rw [hω]
          _ ≤ ∫ ω, |f ω - f_k k ω| ∂P := integral_abs_condExp_le (f - f_k k)
    exact squeeze_zero (fun k ↦ integral_nonneg fun ω ↦ abs_nonneg _) h_le h_L1_f
  have h_L1_L : Tendsto (fun k ↦ ∫ ω, |L ω - P[f_k k | mZ] ω| ∂P) atTop (𝓝 0) := by
    have h_res := tendsto_integral_of_dominated_convergence
      (F := fun k ω ↦ |L ω - P[f_k k | mZ] ω|) (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ |P[f | mZ] ω|)
      (fun k ↦ (hL_int.sub integrable_condExp).abs.aestronglyMeasurable)
      (integrable_condExp (m := mZ) (μ := P) (f := f)).abs
      (fun k ↦ by
        filter_upwards [h_ae_all, hL_bdd] with ω ⟨h0, _, hle⟩ ⟨_, hLle⟩
        have h_diff_le : |L ω - P[f_k k | mZ] ω| ≤ P[f | mZ] ω := by
          rw [abs_le]
          constructor <;> linarith [h0 k, hle k, hLle]
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact h_diff_le.trans (le_abs_self _))
      (by
        filter_upwards [hL_tendsto] with ω hω
        simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := L ω)).sub hω).abs)
    simpa only [integral_zero] using h_res
  have h_int_L_eq_zero : ∫ ω, |P[f | mZ] ω - L ω| ∂P = 0 := by
    have h_tri : ∀ k, ∫ ω, |P[f | mZ] ω - L ω| ∂P ≤
        ∫ ω, |P[f | mZ] ω - P[f_k k | mZ] ω| ∂P + ∫ ω, |L ω - P[f_k k | mZ] ω| ∂P := fun k ↦ by
      have hi1 : Integrable (fun ω ↦ |P[f | mZ] ω - P[f_k k | mZ] ω|) P :=
        (integrable_condExp.sub integrable_condExp).abs
      have hi2 : Integrable (fun ω ↦ |L ω - P[f_k k | mZ] ω|) P :=
        (hL_int.sub integrable_condExp).abs
      rw [← integral_add hi1 hi2]
      refine integral_mono_ae (integrable_condExp.sub hL_int).abs (hi1.add hi2) ?_
      filter_upwards with ω
      calc |P[f | mZ] ω - L ω|
          ≤ |P[f | mZ] ω - P[f_k k | mZ] ω| + |P[f_k k | mZ] ω - L ω| :=
            abs_sub_le _ _ _
        _ = |P[f | mZ] ω - P[f_k k | mZ] ω| + |L ω - P[f_k k | mZ] ω| := by
            rw [abs_sub_comm (P[f_k k | mZ] ω) (L ω)]
    have h_le_zero : ∫ ω, |P[f | mZ] ω - L ω| ∂P ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa only [add_zero] using h_L1_ce.add h_L1_L) (Eventually.of_forall h_tri)
    exact le_antisymm h_le_zero (integral_nonneg fun ω ↦ abs_nonneg _)
  have h_ce_eq_L : P[f | mZ] =ᵐ[P] L := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_condExp.sub hL_int).abs).mp h_int_L_eq_zero
    filter_upwards [h0] with ω hω
    exact sub_eq_zero.mp (abs_eq_zero.mp hω)
  have h_ce_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[f_k k | mZ] ω) atTop (𝓝 (P[f | mZ] ω)) := by
    filter_upwards [hL_tendsto, h_ce_eq_L] with ω hω h_eq
    simpa only [h_eq] using hω
  have h_g_tendsto : ∀ ω, Tendsto (fun k ↦ g_k k ω) atTop (𝓝 (g ω)) := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |g ω|
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hk_le : |g ω| ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
    dsimp [g_k]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hk_le h
  have h_lhs : Tendsto (fun k ↦ ∫ ω, f_k k ω * g_k k ω ∂P) atTop
      (𝓝 (∫ ω, f ω * g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |f ω * g ω|)
      (fun k ↦ ((hf_k_mem2 k).integrable_mul (hg_k_mem2 k)).aestronglyMeasurable) hfg_int.norm
      (fun k ↦ ?_) ?_
    · filter_upwards [hf_nn, hf_k_le_f k] with ω h0 hle
      dsimp at h0 hle
      have hk0 : 0 ≤ f_k k ω := le_max_left 0 _
      have hgk_le : |g_k k ω| ≤ |g ω| := by
        dsimp [g_k]
        split_ifs
        · exact le_rfl
        · simp [abs_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg h0]
      exact mul_le_mul hle hgk_le (abs_nonneg _) h0
    · filter_upwards [h_f_tendsto] with ω hω
      exact hω.mul (h_g_tendsto ω)
  have h_rhs : Tendsto (fun k ↦ ∫ ω, P[f_k k | mZ] ω * g_k k ω ∂P) atTop
      (𝓝 (∫ ω, P[f | mZ] ω * g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |P[f | mZ] ω * g ω|)
      (fun k ↦ (((hf_k_mem2 k).condExp one_le_two).integrable_mul
        (hg_k_mem2 k)).aestronglyMeasurable) hce_int.norm (fun k ↦ ?_) ?_
    · filter_upwards [hce_nn, hce_k_nn k, hce_k_le k] with ω h0 hk0 hle
      dsimp at h0 hk0 hle
      have hgk_le : |g_k k ω| ≤ |g ω| := by
        dsimp [g_k]
        split_ifs
        · exact le_rfl
        · simp [abs_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg h0]
      exact mul_le_mul hle hgk_le (abs_nonneg _) h0
    · filter_upwards [h_ce_tendsto] with ω hω
      exact hω.mul (h_g_tendsto ω)
  exact tendsto_nhds_unique (h_lhs.congr h_eq_k) h_rhs

end DaudinOrthogonalityAndFactorization

section DaudinCharacterizations

/-- **Daudin's (1980) $L^2$ characterization of conditional independence
($\sigma$-algebra form).** Two $\sigma$-algebras `mX` and `mY` are conditionally independent
given `mZ` under `P` if and only if every `L²` `mX ⊔ mZ`-measurable `f` satisfies
`∫ (f - P[f | mZ]) * g ∂P = 0` against every `L²` `mY ⊔ mZ`-measurable `g`. -/
theorem condIndep_iff_forall_integral_sub_condExp_mul_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {mX mY mZ : MeasurableSpace Ω}
    (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) (hmZ : mZ ≤ mΩ) :
    CondIndep mZ mX mY hmZ P ↔
      ∀ (f g : Ω → ℝ), AEStronglyMeasurable[mX ⊔ mZ] f P →
        AEStronglyMeasurable[mY ⊔ mZ] g P → MemLp f 2 P → MemLp g 2 P →
        ∫ ω, (f ω - P[f | mZ] ω) * g ω ∂P = 0 := by
  refine ⟨fun hCI f g hf_meas hg_meas hf2 hg2 ↦
      hCI.integral_sub_condExp_mul_eq_zero hmX hmY hf_meas hg_meas hf2 hg2,
    fun h_orth ↦ ?_⟩
  refine (TauCeti.Probability.condIndep_of_indicator_condExp_eq hmY hmZ hmX ?_).symm
  intro tX htX
  let f : Ω → ℝ := tX.indicator (fun _ ↦ (1 : ℝ))
  have hmX_tX : MeasurableSet[mΩ] tX := hmX _ htX
  have hf_meas : AEStronglyMeasurable[mX ⊔ mZ] f P :=
    (((stronglyMeasurable_const_at mX 1).indicator htX).mono le_sup_left).aestronglyMeasurable
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator hmX_tX
  have hf2 : MemLp f 2 P :=
    MemLp.of_bound (((stronglyMeasurable_const_at mX 1).indicator htX).mono
      hmX).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ tX <;> simp [f, hω])
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hmY hmZ) hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_right)).symm
  intro tYZ htYZ _
  let g : Ω → ℝ := tYZ.indicator (fun _ ↦ (1 : ℝ))
  have hmYZ_tYZ : MeasurableSet[mΩ] tYZ := (sup_le hmY hmZ) _ htYZ
  have hg_meas : AEStronglyMeasurable[mY ⊔ mZ] g P :=
    ((stronglyMeasurable_const_at (mY ⊔ mZ) 1).indicator htYZ).aestronglyMeasurable
  have hg2 : MemLp g 2 P :=
    MemLp.of_bound (hg_meas.mono (sup_le hmY hmZ)) 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ tYZ <;> simp [g, hω])
  have h0 := h_orth f g hf_meas hg_meas hf2 hg2
  have h_ind : (fun ω ↦ (f ω - P[f | mZ] ω) * g ω) =
      tYZ.indicator (fun ω ↦ f ω - P[f | mZ] ω) := by
    ext ω
    by_cases hω : ω ∈ tYZ <;> simp [g, hω]
  rw [h_ind, integral_indicator hmYZ_tYZ,
    integral_sub hf_int.integrableOn integrable_condExp.integrableOn] at h0
  exact (sub_eq_zero.mp h0).symm

/-- **Daudin's $L^2$ orthogonality for random variables.** If `X ⟂ᵢ[Z, hZ; P] Y`, then for all
measurable `φ : α × γ → ℝ` and `ψ : β × γ → ℝ` whose compositions belong to `L²(P)`,
`∫ (φ(X, Z) - P[φ(X, Z) | σ(Z)]) * ψ(Y, Z) ∂P = 0`. -/
theorem CondIndepFun.integral_sub_condExp_mul_eq_zero {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : X ⟂ᵢ[Z, hZ; P] Y) {φ : α × γ → ℝ} {ψ : β × γ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφ2 : MemLp (fun ω ↦ φ (X ω, Z ω)) 2 P) (hψ2 : MemLp (fun ω ↦ ψ (Y ω, Z ω)) 2 P) :
    ∫ ω, (φ (X ω, Z ω) -
      P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω) *
      ψ (Y ω, Z ω) ∂P = 0 := by
  have hCI' := (condIndepFun_iff_condIndep (MeasurableSpace.comap Z inferInstance) hZ.comap_le
    X Y P).mp hCI
  have hXZ_meas : Measurable[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ (X ω, Z ω)) :=
    ((comap_measurable X).mono le_sup_left le_rfl).prodMk
      ((comap_measurable Z).mono le_sup_right le_rfl)
  have hYZ_meas : Measurable[MeasurableSpace.comap Y inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ (Y ω, Z ω)) :=
    ((comap_measurable Y).mono le_sup_left le_rfl).prodMk
      ((comap_measurable Z).mono le_sup_right le_rfl)
  exact hCI'.integral_sub_condExp_mul_eq_zero hX.comap_le hY.comap_le
    (hφ.comp hXZ_meas).stronglyMeasurable.aestronglyMeasurable
    (hψ.comp hYZ_meas).stronglyMeasurable.aestronglyMeasurable hφ2 hψ2

/-- **Nonnegative $L^1$ factorization for conditionally independent random variables.** If
`X ⟂ᵢ[Z, hZ; P] Y`, `φ(X, Z) ≥ 0` a.e. is integrable, and both `φ(X, Z) * ψ(Y, Z)` and
`P[φ(X, Z) | σ(Z)] * ψ(Y, Z)` are integrable (without an $L^2$ hypothesis on `ψ(Y, Z)`), then
`∫ φ(X, Z) * ψ(Y, Z) ∂P = ∫ P[φ(X, Z) | σ(Z)] * ψ(Y, Z) ∂P`. -/
theorem CondIndepFun.integral_mul_eq_integral_condExp_mul_of_nonneg {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hCI : X ⟂ᵢ[Z, hZ; P] Y) {φ : α × γ → ℝ} {ψ : β × γ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφ_nn : 0 ≤ᵐ[P] fun ω ↦ φ (X ω, Z ω))
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Z ω)) P)
    (hprod_int : Integrable (fun ω ↦ φ (X ω, Z ω) * ψ (Y ω, Z ω)) P)
    (hce_int : Integrable (fun ω ↦
      P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω * ψ (Y ω, Z ω)) P) :
    ∫ ω, φ (X ω, Z ω) * ψ (Y ω, Z ω) ∂P =
      ∫ ω, P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω *
        ψ (Y ω, Z ω) ∂P := by
  have hCI' := (condIndepFun_iff_condIndep (MeasurableSpace.comap Z inferInstance) hZ.comap_le
    X Y P).mp hCI
  have hXZ_meas : Measurable[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ (X ω, Z ω)) :=
    ((comap_measurable X).mono le_sup_left le_rfl).prodMk
      ((comap_measurable Z).mono le_sup_right le_rfl)
  have hYZ_meas : Measurable[MeasurableSpace.comap Y inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] (fun ω ↦ (Y ω, Z ω)) :=
    ((comap_measurable Y).mono le_sup_left le_rfl).prodMk
      ((comap_measurable Z).mono le_sup_right le_rfl)
  exact hCI'.integral_mul_eq_integral_condExp_mul_of_nonneg hX.comap_le hY.comap_le
    (hφ.comp hXZ_meas).stronglyMeasurable.aestronglyMeasurable
    (hψ.comp hYZ_meas).stronglyMeasurable.aestronglyMeasurable
    hφ_nn hφ_int hprod_int hce_int

/-- **Daudin's (1980) $L^2$ characterization of conditional independence (random-variable form).**
For measurable `X : Ω → α`, `Y : Ω → β`, `Z : Ω → γ`, `X ⟂ᵢ[Z, hZ; P] Y` holds if and only if
every pair of measurable functions `φ : α × γ → ℝ` and `ψ : β × γ → ℝ` with `φ(X, Z), ψ(Y, Z)`
in `L²(P)` satisfies `∫ (φ(X, Z) - P[φ(X, Z) | σ(Z)]) * ψ(Y, Z) ∂P = 0`. -/
theorem condIndepFun_iff_forall_integral_sub_condExp_mul_eq_zero {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    (X ⟂ᵢ[Z, hZ; P] Y) ↔
      ∀ (φ : α × γ → ℝ) (ψ : β × γ → ℝ), Measurable φ → Measurable ψ →
        MemLp (fun ω ↦ φ (X ω, Z ω)) 2 P → MemLp (fun ω ↦ ψ (Y ω, Z ω)) 2 P →
        ∫ ω, (φ (X ω, Z ω) -
          P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω) *
          ψ (Y ω, Z ω) ∂P = 0 := by
  refine ⟨fun hCI φ ψ hφ hψ hφ2 hψ2 ↦
      hCI.integral_sub_condExp_mul_eq_zero hX hY hZ hφ hψ hφ2 hψ2,
    fun h_orth ↦ ?_⟩
  let mX := MeasurableSpace.comap X inferInstance
  let mY := MeasurableSpace.comap Y inferInstance
  let mZ := MeasurableSpace.comap Z inferInstance
  rw [condIndepFun_iff_condIndep]
  refine (TauCeti.Probability.condIndep_of_indicator_condExp_eq hY.comap_le hZ.comap_le
    hX.comap_le ?_).symm
  rintro H ⟨s, hs, rfl⟩
  let f : Ω → ℝ := (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ))
  let φ : α × γ → ℝ := fun p ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.1
  have hφ : Measurable φ := (measurable_const.indicator hs).comp measurable_fst
  have hf_eq : (fun ω ↦ φ (X ω, Z ω)) = f := by
    ext ω
    by_cases hω : X ω ∈ s <;> simp [φ, f, hω]
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator (hX hs)
  have hφ2 : MemLp (fun ω ↦ φ (X ω, Z ω)) 2 P := by
    rw [hf_eq]
    exact MemLp.of_bound hf_int.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : X ω ∈ s <;> simp [f, hω])
  have h_set_eq : ∀ S, MeasurableSet[mY ⊔ mZ] S →
      ∫ ω in S, P[f | mZ] ω ∂P = ∫ ω in S, f ω ∂P := by
    intro S hS
    apply MeasurableSpace.induction_on_inter
      (C := fun S _ ↦ ∫ ω in S, P[f | mZ] ω ∂P = ∫ ω in S, f ω ∂P)
      (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mY mZ)
      (MeasurableSpace.isPiSystem_inter_measurableSet mY mZ)
    · simp
    · rintro _ ⟨_, _, ⟨t, ht, rfl⟩, ⟨u, hu, rfl⟩, rfl⟩
      let ψ : β × γ → ℝ := fun p ↦
        t.indicator (fun _ ↦ (1 : ℝ)) p.1 * u.indicator (fun _ ↦ (1 : ℝ)) p.2
      have hψ : Measurable ψ :=
        ((measurable_const.indicator ht).comp measurable_fst).mul
          ((measurable_const.indicator hu).comp measurable_snd)
      have hψ_eq : (fun ω ↦ ψ (Y ω, Z ω)) = (Y ⁻¹' t ∩ Z ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h1 : Y ω ∈ t <;> by_cases h2 : Z ω ∈ u <;> simp [ψ, h1, h2]
      have hψ2 : MemLp (fun ω ↦ ψ (Y ω, Z ω)) 2 P := by
        rw [hψ_eq]
        refine MemLp.of_bound ((integrable_const (1 : ℝ)).indicator
          ((hY ht).inter (hZ hu))).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ Y ⁻¹' t ∩ Z ⁻¹' u <;> simp [hω]
      have h0 := h_orth φ ψ hφ hψ hφ2 hψ2
      have h_ind : (fun ω ↦ (φ (X ω, Z ω) - P[f | mZ] ω) * ψ (Y ω, Z ω)) =
          (Y ⁻¹' t ∩ Z ⁻¹' u).indicator (fun ω ↦ f ω - P[f | mZ] ω) := by
        ext ω
        have h1 : φ (X ω, Z ω) = f ω := congrFun hf_eq ω
        have h2 : ψ (Y ω, Z ω) = (Y ⁻¹' t ∩ Z ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) ω :=
          congrFun hψ_eq ω
        rw [h1, h2]
        by_cases hω : ω ∈ Y ⁻¹' t ∩ Z ⁻¹' u <;> simp [hω]
      rw [show P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] = P[f | mZ]
        from by rw [hf_eq]] at h0
      rw [h_ind, integral_indicator ((hY ht).inter (hZ hu)),
        integral_sub hf_int.integrableOn integrable_condExp.integrableOn] at h0
      exact (sub_eq_zero.mp h0).symm
    · intro T hT hT_eq
      have hmT : MeasurableSet[mΩ] T := (sup_le hY.comap_le hZ.comap_le) _ hT
      have h1 := integral_add_compl₀ hmT.nullMeasurableSet (integrable_condExp (m := mZ) (μ := P)
        (f := f))
      have h2 := integral_add_compl₀ hmT.nullMeasurableSet hf_int
      have h_tot : ∫ ω, P[f | mZ] ω ∂P = ∫ ω, f ω ∂P := integral_condExp hZ.comap_le
      linarith
    · intro seq hdisj hseq h_ind
      have hm_seq : ∀ i, MeasurableSet[mΩ] (seq i) := fun i ↦
        (sup_le hY.comap_le hZ.comap_le) _ (hseq i)
      have h1 := hasSum_integral_iUnion hm_seq hdisj
        (integrable_condExp (m := mZ) (μ := P) (f := f)).integrableOn
      have h2 := hasSum_integral_iUnion hm_seq hdisj hf_int.integrableOn
      exact h1.unique ((funext h_ind : (fun i ↦ ∫ ω in seq i, P[f | mZ] ω ∂P) =
        fun i ↦ ∫ ω in seq i, f ω ∂P) ▸ h2)
    · exact hS
  exact (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hY.comap_le hZ.comap_le) hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun S hS _ ↦ h_set_eq S hS)
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_right)).symm

end DaudinCharacterizations

section SeparationWitnesses

/-- Real mass of a singleton under `c • Measure.dirac x`. -/
private lemma real_smul_dirac_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (c : ℝ≥0∞) (x ω : α) :
    (c • Measure.dirac x).real {ω} = if x = ω then c.toReal else 0 := by
  rw [measureReal_def, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton ω),
    Set.indicator_apply, smul_eq_mul]
  by_cases h : x = ω <;> simp [h]

/-- Positive separation witness: on `Bool × Bool × Bool`, there exists a probability measure `P`
such that the coordinates satisfy `X ⟂ᵢ[Z, hZ; P] Y` and Daudin's $L^2$ integral vanishes for all
`(φ, ψ)`, even though `X` and `Y` are not unconditionally independent. -/
theorem exists_nontrivial_condIndepFun_daudin :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → Bool) (_ : Measurable X) (_ : Measurable Y) (hZ : Measurable Z),
      (X ⟂ᵢ[Z, hZ; P] Y) ∧ ¬ IndepFun X Y P ∧
      (∀ (φ ψ : Bool × Bool → ℝ), Measurable φ → Measurable ψ →
        MemLp (fun ω ↦ φ (X ω, Z ω)) 2 P → MemLp (fun ω ↦ ψ (Y ω, Z ω)) 2 P →
        ∫ ω, (φ (X ω, Z ω) -
          P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω) *
          ψ (Y ω, Z ω) ∂P = 0) := by
  classical
  let w : Bool × Bool × Bool → ℝ≥0∞ := fun ω ↦
    if ω.2.2 then ENNReal.ofReal (1 / 8)
    else if (!ω.1 && !ω.2.1) then ENNReal.ofReal (1 / 2)
    else 0
  let P : Measure (Bool × Bool × Bool) := Measure.sum fun ω ↦ w ω • Measure.dirac ω
  have hP_real : ∀ ω : Bool × Bool × Bool, P.real {ω} = (w ω).toReal := fun ω ↦ by
    rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton ω)]
    have h_tsum : (∑' x : Bool × Bool × Bool, (w x • Measure.dirac x) {ω}) = w ω := by
      rw [tsum_eq_single ω]
      · simp
      · intro x hx
        simp [Measure.dirac_apply' _ (measurableSet_singleton ω), hx]
    rw [h_tsum]
  have hP_real_val : ∀ x y z : Bool,
      P.real {(x, y, z)} =
        if z then (1 / 8 : ℝ) else if (x = false ∧ y = false) then (1 / 2 : ℝ) else 0 :=
    fun x y z ↦ by
      rw [hP_real]
      cases x <;> cases y <;> cases z <;> norm_num [w]
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one, Fintype.sum_prod_type,
      Fintype.sum_bool, w]
    norm_num [← ENNReal.ofReal_add]
  let X : Bool × Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
  let Z : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2
  have hX : Measurable X := measurable_fst
  have hY : Measurable Y := measurable_fst.comp measurable_snd
  have hZ : Measurable Z := measurable_snd.comp measurable_snd
  have h_sum_z : ∀ z : Bool,
      (∑ ω : Bool × Bool × Bool, if Z ω = z then P.real {ω} else 0) = (1 / 2 : ℝ) := fun z ↦ by
    cases z
    · simp [Fintype.sum_prod_type, hP_real_val, Z]
    · simp [Fintype.sum_prod_type, hP_real_val, Z]; norm_num
  have h_ce_eval : ∀ (A : Set (Bool × Bool × Bool)) (g : Bool → ℝ),
      (∀ z : Bool, (1 / 2 : ℝ) * g z =
        ∑ ω : Bool × Bool × Bool, if Z ω = z ∧ ω ∈ A then P.real {ω} else 0) →
      P⟦A | MeasurableSpace.comap Z inferInstance⟧ =ᵐ[P] fun ω ↦ g (Z ω) := by
    intro A g hg
    have hmA : MeasurableSet A := MeasurableSet.of_discrete
    have hA_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hmA
    have hg_meas : AEStronglyMeasurable[MeasurableSpace.comap Z inferInstance]
        (fun ω ↦ g (Z ω)) P :=
      ((measurable_of_countable g).comp
        (comap_measurable Z)).stronglyMeasurable.aestronglyMeasurable
    refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hA_int
      (fun S _ _ ↦ (Integrable.of_finite).integrableOn) ?_ hg_meas).symm
    rintro _ ⟨U, -, rfl⟩ _
    have hmZU : MeasurableSet (Z ⁻¹' U) := hZ MeasurableSet.of_discrete
    rw [← integral_indicator hmZU, ← integral_indicator hmZU,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    have h_split : ∀ (z : Bool),
        (∑ ω : Bool × Bool × Bool, if Z ω = z then
          P.real {ω} * (if ω ∈ Z ⁻¹' U then g (Z ω) else 0) else 0) =
        (∑ ω : Bool × Bool × Bool, if Z ω = z then
          P.real {ω} * (if ω ∈ Z ⁻¹' U then A.indicator (fun _ ↦ (1 : ℝ)) ω else 0) else 0) := by
      intro z
      by_cases hz : z ∈ U
      · have h1 : (∑ ω : Bool × Bool × Bool, if Z ω = z then
            P.real {ω} * (if ω ∈ Z ⁻¹' U then g (Z ω) else 0) else 0) =
            (1 / 2 : ℝ) * g z := by
          calc (∑ ω : Bool × Bool × Bool, if Z ω = z then
                P.real {ω} * (if ω ∈ Z ⁻¹' U then g (Z ω) else 0) else 0)
              = ∑ ω : Bool × Bool × Bool,
                  if Z ω = z then P.real {ω} * g z else 0 := by
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                split_ifs with hωz hωU
                · rw [hωz]
                · exfalso; exact hωU (by simpa [hωz] using hz)
                · rfl
            _ = (∑ ω : Bool × Bool × Bool, if Z ω = z then P.real {ω} else 0) * g z := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                split_ifs <;> ring
            _ = (1 / 2 : ℝ) * g z := by rw [h_sum_z z]
        have h2 : (∑ ω : Bool × Bool × Bool, if Z ω = z then
            P.real {ω} * (if ω ∈ Z ⁻¹' U then A.indicator (fun _ ↦ (1 : ℝ)) ω else 0)
            else 0) = ∑ ω : Bool × Bool × Bool, if Z ω = z ∧ ω ∈ A then P.real {ω} else 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hωz : Z ω = z <;> by_cases hωA : ω ∈ A
          · have hωU : ω ∈ Z ⁻¹' U := by simpa [hωz] using hz
            simp [hωz, hωA, hωU]
          · simp [hωz, hωA]
          · simp [hωz]
          · simp [hωz]
        rw [h1, h2, hg z]
      · have h_zero : ∀ h : Bool × Bool × Bool → ℝ,
            (∑ ω : Bool × Bool × Bool, if Z ω = z then
              P.real {ω} * (if ω ∈ Z ⁻¹' U then h ω else 0) else 0) = 0 := fun h ↦ by
          refine Finset.sum_eq_zero fun ω _ ↦ ?_
          split_ifs with hωz hωU
          · exfalso; apply hz; simpa [hωz] using hωU
          · simp
          · simp
        rw [h_zero _, h_zero _]
    have h_bool_sum : ∀ f0 : Bool × Bool × Bool → ℝ,
        (∑ ω : Bool × Bool × Bool, f0 ω) =
          (∑ ω : Bool × Bool × Bool, if Z ω = true then f0 ω else 0) +
          (∑ ω : Bool × Bool × Bool, if Z ω = false then f0 ω else 0) := fun f0 ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      cases Z ω <;> simp
    simp only [smul_eq_mul]
    rw [h_bool_sum (fun ω ↦ P.real {ω} * (Z ⁻¹' U).indicator (fun x ↦ g (Z x)) ω),
      h_bool_sum (fun ω ↦ P.real {ω} * (Z ⁻¹' U).indicator (A.indicator (fun _ ↦ (1 : ℝ))) ω)]
    have h_ind_eq : ∀ h : Bool × Bool × Bool → ℝ, ∀ ω,
        (Z ⁻¹' U).indicator h ω = if ω ∈ Z ⁻¹' U then h ω else 0 := fun _ _ ↦ rfl
    simp_rw [h_ind_eq]
    exact congrArg₂ (· + ·) (h_split true) (h_split false)
  have hCI : X ⟂ᵢ[Z, hZ; P] Y := by
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY]
    intro s t _ _
    let pA : Set (Bool × Bool × Bool) → Bool → ℝ := fun A z ↦
      2 * ∑ ω : Bool × Bool × Bool, if Z ω = z ∧ ω ∈ A then P.real {ω} else 0
    have h_eq1 := h_ce_eval (X ⁻¹' s ∩ Y ⁻¹' t) (pA (X ⁻¹' s ∩ Y ⁻¹' t)) fun z ↦ by simp [pA]
    have h_eq2 := h_ce_eval (X ⁻¹' s) (pA (X ⁻¹' s)) fun z ↦ by simp [pA]
    have h_eq3 := h_ce_eval (Y ⁻¹' t) (pA (Y ⁻¹' t)) fun z ↦ by simp [pA]
    filter_upwards [h_eq1, h_eq2, h_eq3] with ω h1 h2 h3
    rw [h1, h2, h3]
    have h_tf : ∀ z : Bool,
        pA (X ⁻¹' s ∩ Y ⁻¹' t) z = pA (X ⁻¹' s) z * pA (Y ⁻¹' t) z := by
      intro z
      dsimp [pA]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hP_real_val, X, Y, Z,
        Set.mem_inter_iff, Set.mem_preimage]
      cases z
      · by_cases hsf : false ∈ s <;> by_cases htf : false ∈ t <;>
          simp [hsf, htf]
      · by_cases hst : true ∈ s <;> by_cases hsf : false ∈ s <;>
          by_cases htt : true ∈ t <;> by_cases htf : false ∈ t <;>
          simp [hst, hsf, htt, htf] <;> norm_num
    exact h_tf (Z ω)
  have h_not_ind : ¬ IndepFun X Y P := by
    intro hInd
    have hmul := hInd.measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton true) (measurableSet_singleton true)
    have h_real := congrArg ENNReal.toReal hmul
    simp only [ENNReal.toReal_mul, ← measureReal_def] at h_real
    have h1 : P.real (X ⁻¹' {true} ∩ Y ⁻¹' {true}) = 1 / 8 := by
      rw [← integral_indicator_one ((hX (measurableSet_singleton true)).inter
        (hY (measurableSet_singleton true))), integral_fintype Integrable.of_finite]
      simp [Fintype.sum_prod_type, hP_real_val, X, Y]
    have h2 : P.real (X ⁻¹' {true}) = 1 / 4 := by
      rw [← integral_indicator_one (hX (measurableSet_singleton true)),
        integral_fintype Integrable.of_finite]
      simp [Fintype.sum_prod_type, hP_real_val, X]; norm_num
    have h3 : P.real (Y ⁻¹' {true}) = 1 / 4 := by
      rw [← integral_indicator_one (hY (measurableSet_singleton true)),
        integral_fintype Integrable.of_finite]
      simp [Fintype.sum_prod_type, hP_real_val, Y]; norm_num
    rw [h1, h2, h3] at h_real
    norm_num at h_real
  refine ⟨Bool × Bool × Bool, inferInstance, inferInstance, inferInstance, P, hP, X, Y, Z,
    hX, hY, hZ, hCI, h_not_ind, fun φ ψ hφ hψ hφ2 hψ2 ↦ ?_⟩
  exact (condIndepFun_iff_forall_integral_sub_condExp_mul_eq_zero hX hY hZ).mp hCI φ ψ
    hφ hψ hφ2 hψ2

/-- Negative separation witness: on `Bool × Bool × Bool`, there exists a probability measure `P`
and bounded measurable test functions `(φ, ψ)` whose Daudin integral is nonzero (`1 / 4 ≠ 0`),
hence conditional independence `X ⟂ᵢ[Z, hZ; P] Y` fails. -/
theorem exists_nontrivial_not_condIndepFun_daudin :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → Bool) (_ : Measurable X) (_ : Measurable Y) (hZ : Measurable Z),
      ¬ (X ⟂ᵢ[Z, hZ; P] Y) ∧
      ∃ (φ ψ : Bool × Bool → ℝ), Measurable φ ∧ Measurable ψ ∧
        MemLp (fun ω ↦ φ (X ω, Z ω)) 2 P ∧ MemLp (fun ω ↦ ψ (Y ω, Z ω)) 2 P ∧
        ∫ ω, (φ (X ω, Z ω) -
          P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω) *
          ψ (Y ω, Z ω) ∂P ≠ 0 := by
  let P : Measure (Bool × Bool × Bool) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (true, true, true) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (false, false, true)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let X : Bool × Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
  let Z : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2
  have hX : Measurable X := measurable_fst
  have hY : Measurable Y := measurable_fst.comp measurable_snd
  have hZ : Measurable Z := measurable_snd.comp measurable_snd
  have hP_real : ∀ ω : Bool × Bool × Bool, P.real {ω} =
      (if (true, true, true) = ω then (1 / 2 : ℝ) else 0) +
      (if (false, false, true) = ω then (1 / 2 : ℝ) else 0) := fun ω ↦ by
    have hc : (ENNReal.ofReal (1 / 2) : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [measureReal_def, add_apply, ENNReal.toReal_add]
    · rw [← measureReal_def, ← measureReal_def, real_smul_dirac_singleton,
        real_smul_dirac_singleton, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton ω)]
      exact ENNReal.mul_ne_top hc (by simp [Set.indicator_apply]; split_ifs <;> simp)
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton ω)]
      exact ENNReal.mul_ne_top hc (by simp [Set.indicator_apply]; split_ifs <;> simp)
  let φ : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else 0
  let ψ : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else 0
  have hφ : Measurable φ := measurable_of_countable φ
  have hψ : Measurable ψ := measurable_of_countable ψ
  have hφ2 : MemLp (fun ω ↦ φ (X ω, Z ω)) 2 P :=
    MemLp.of_bound (Measurable.stronglyMeasurable (hφ.comp (hX.prodMk hZ))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by cases X ω <;> simp [φ])
  have hψ2 : MemLp (fun ω ↦ ψ (Y ω, Z ω)) 2 P :=
    MemLp.of_bound (Measurable.stronglyMeasurable (hψ.comp (hY.prodMk hZ))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by cases Y ω <;> simp [ψ])
  have h_ce : P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun _ ↦ (1 / 2 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le (hφ2.integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
    rintro _ ⟨U, -, rfl⟩ _
    have hmZU : MeasurableSet (Z ⁻¹' U) := hZ MeasurableSet.of_discrete
    rw [← integral_indicator hmZU, ← integral_indicator hmZU,
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    by_cases hTU : true ∈ U
    · simp [Fintype.sum_prod_type, hP_real, X, Z, φ, hTU]
      norm_num
    · simp [Fintype.sum_prod_type, hP_real, X, Z, φ, hTU]
  have h_ne : ∫ ω, (φ (X ω, Z ω) -
      P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω) *
      ψ (Y ω, Z ω) ∂P ≠ 0 := by
    have h_congr : ∫ ω, (φ (X ω, Z ω) -
        P[fun ω' ↦ φ (X ω', Z ω') | MeasurableSpace.comap Z inferInstance] ω) *
        ψ (Y ω, Z ω) ∂P =
        ∫ ω, (φ (X ω, Z ω) - (1 / 2 : ℝ)) * ψ (Y ω, Z ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [h_ce] with ω hω
      rw [hω]
    rw [h_congr, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, hP_real, X, Y, Z, φ, ψ]
    norm_num
  refine ⟨Bool × Bool × Bool, inferInstance, inferInstance, inferInstance, P, hP, X, Y, Z,
    hX, hY, hZ, ?_, φ, ψ, hφ, hψ, hφ2, hψ2, h_ne⟩
  intro hCI
  exact h_ne ((condIndepFun_iff_forall_integral_sub_condExp_mul_eq_zero hX hY hZ).mp hCI
    φ ψ hφ hψ hφ2 hψ2)

end SeparationWitnesses

end ProbabilityTheory
