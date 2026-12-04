module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Probability.ConditionalExpectation

/-!
# Tangent Sequences, Conditional Independence, and Decoupled Processes

Measure-theoretic foundations of decoupling in probability theory without standing
standard-Borel assumptions on the sample space or state space:

1. **Equality of conditional laws (`PaperLib.ProbabilityTheory.CondIdentDistrib`)**:
   almost-everywhere equality `P⟦X ⁻¹' B | m₁⟧ =ᵐ[P] P⟦Y ⁻¹' B | m₂⟧` for measurable sets `B`,
   equivalence and congruence properties, pushforward stability, marginal recovery
   (`CondIdentDistrib.identDistrib`), characterization at `⊥`, regular conditional kernel
   characterization on standard Borel spaces (`condIdentDistrib_iff_condExpKernel_map`), and
   transfer of conditional expectations (`CondIdentDistrib.condExp_comp_eq`,
   `CondIdentDistrib.condExp_eq`).
2. **Measure-theoretic conditional independence**
   (`PaperLib.ProbabilityTheory.IsCondIndepFunFamily`):
   finite-intersection conditional probability factorization given `m𝒢`, invariance under
   almost-everywhere modification, injective reindexing, and coordinatewise measurable maps,
   characterizations at `⊥` (`iIndepFun`) and on standard Borel spaces (`iCondIndepFun`), and
   $L^2$ conditional product factorization (`IsCondIndepFunFamily.condExp_mul_ae_eq`) with
   centered conditional orthogonality.
3. **Tangent, conditionally independent adapted, and decoupled sequences**: $\mathbb{N}$- and
   `Fin n`-indexed predicates (`IsTangentSeq`, `IsTangentFinSeq`, `IsCondIndepSeq`,
   `IsCondIndepFinSeq`, `IsDecoupledSeq`, `IsDecoupledFinSeq`), structural/moment/centering APIs,
   restriction from $\mathbb{N}$ to `Fin n`, and concrete positive and separating discrete-coin
   benchmark witnesses on `Bool × Bool`.

## Main declarations

* `PaperLib.ProbabilityTheory.CondIdentDistrib`, `PaperLib.ProbabilityTheory.condIdentDistrib_def`,
  `PaperLib.ProbabilityTheory.condIdentDistrib_bot_iff_identDistrib`,
  `PaperLib.ProbabilityTheory.condIdentDistrib_iff_condExpKernel_map`,
  `PaperLib.ProbabilityTheory.CondIdentDistrib.identDistrib`,
  `PaperLib.ProbabilityTheory.CondIdentDistrib.condExp_comp_eq`,
  `PaperLib.ProbabilityTheory.CondIdentDistrib.condExp_eq`.
* `PaperLib.ProbabilityTheory.IsCondIndepFunFamily`,
  `PaperLib.ProbabilityTheory.isCondIndepFunFamily_def`,
  `PaperLib.ProbabilityTheory.isCondIndepFunFamily_bot_iff_iIndepFun`,
  `PaperLib.ProbabilityTheory.isCondIndepFunFamily_iff_iCondIndepFun`,
  `PaperLib.ProbabilityTheory.IsCondIndepFunFamily.condExp_mul_ae_eq`,
  `PaperLib.ProbabilityTheory.IsCondIndepFunFamily.integral_sub_condExp_mul_sub_condExp_eq_zero`.
* `PaperLib.ProbabilityTheory.IsTangentSeq`, `PaperLib.ProbabilityTheory.IsTangentFinSeq`,
  `PaperLib.ProbabilityTheory.IsCondIndepSeq`, `PaperLib.ProbabilityTheory.IsCondIndepFinSeq`,
  `PaperLib.ProbabilityTheory.IsDecoupledSeq`, `PaperLib.ProbabilityTheory.IsDecoupledFinSeq`.
* `PaperLib.ProbabilityTheory.decouplingCoinPairMeasure`,
  `PaperLib.ProbabilityTheory.decouplingCoinFiltration`,
  `PaperLib.ProbabilityTheory.exists_identDistrib_not_isTangentFinSeq`,
  `PaperLib.ProbabilityTheory.exists_isTangentFinSeq_not_isCondIndepFinSeq`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_isDecoupledFinSeq`.
-/

public section

noncomputable section

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Equality of conditional laws -/

/-- Two random variables `X, Y : Ω → E` have the same conditional law given sub-$\sigma$-algebras
`m₁` and `m₂` under `P` if both are `P`-almost-everywhere measurable and for every measurable set
`B ⊆ E`, `P⟦X ⁻¹' B | m₁⟧ =ᵐ[P] P⟦Y ⁻¹' B | m₂⟧`. -/
def CondIdentDistrib {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (X Y : Ω → E) (m₁ m₂ : MeasurableSpace Ω) (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  AEMeasurable X P ∧ AEMeasurable Y P ∧
    ∀ ⦃B : Set E⦄, MeasurableSet B → P⟦X ⁻¹' B | m₁⟧ =ᵐ[P] P⟦Y ⁻¹' B | m₂⟧

theorem condIdentDistrib_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (X Y : Ω → E) (m₁ m₂ : MeasurableSpace Ω) (P : Measure[mΩ] Ω) :
    CondIdentDistrib X Y m₁ m₂ P ↔
      AEMeasurable X P ∧ AEMeasurable Y P ∧
        ∀ ⦃B : Set E⦄, MeasurableSet B → P⟦X ⁻¹' B | m₁⟧ =ᵐ[P] P⟦Y ⁻¹' B | m₂⟧ := Iff.rfl

@[simp]
theorem condIdentDistrib_zero {Ω E : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (X Y : Ω → E) : CondIdentDistrib X Y m₁ m₂ (0 : Measure[mΩ] Ω) :=
  ⟨aemeasurable_zero_measure, aemeasurable_zero_measure,
    fun _ _ ↦ by simp only [EventuallyEq, ae_zero]; trivial⟩

private lemma indicator_preimage_ae_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {X X' : Ω → E} (hX : X =ᵐ[P] X') (B : Set E) :
    (X ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) =ᵐ[P]
      (X' ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
  filter_upwards [hX] with ω hω
  by_cases hm : X' ω ∈ B <;> simp [Set.indicator, hω, hm]

private lemma integral_indicator_fun_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

private lemma simpleFunc_comp_eq_sum_indicator {Ω E : Type*} [MeasurableSpace E]
    (s : SimpleFunc E ℝ) (Z : Ω → E) :
    ((s : E → ℝ) ∘ Z) =
      ∑ c ∈ s.range, c • (Z ⁻¹' (s ⁻¹' {c})).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
  ext ω
  rw [Function.comp_apply, Finset.sum_apply, Finset.sum_eq_single (s (Z ω))]
  · simp
  · intro c _ hne
    rw [Pi.smul_apply, Set.indicator_of_notMem (by simpa [eq_comm] using hne), smul_zero]
  · exact fun hx ↦ absurd (s.mem_range_self (Z ω)) hx

namespace CondIdentDistrib

section Basic
variable {Ω E E' : Type*} {m m₁ m₂ m₃ mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [MeasurableSpace E'] {X Y Z : Ω → E} {P : Measure[mΩ] Ω}

/-- Almost-everywhere measurability of the first variable in `CondIdentDistrib`. -/
theorem aemeasurable_fst (h : CondIdentDistrib X Y m₁ m₂ P) : AEMeasurable X P := h.1
/-- Almost-everywhere measurability of the second variable in `CondIdentDistrib`. -/
theorem aemeasurable_snd (h : CondIdentDistrib X Y m₁ m₂ P) : AEMeasurable Y P := h.2.1
/-- Almost-everywhere equality of conditional preimage probabilities from `CondIdentDistrib`. -/
theorem condProb_preimage_eq (h : CondIdentDistrib X Y m₁ m₂ P) {B : Set E}
    (hB : MeasurableSet B) : P⟦X ⁻¹' B | m₁⟧ =ᵐ[P] P⟦Y ⁻¹' B | m₂⟧ := h.2.2 hB

/-- Reflexivity of `CondIdentDistrib` for an almost-everywhere measurable random variable. -/
protected theorem refl (hX : AEMeasurable X P) : CondIdentDistrib X X m m P :=
  ⟨hX, hX, fun _ _ ↦ EventuallyEq.rfl⟩

/-- Symmetry of `CondIdentDistrib`. -/
@[symm]
protected theorem symm (h : CondIdentDistrib X Y m₁ m₂ P) : CondIdentDistrib Y X m₂ m₁ P :=
  ⟨h.aemeasurable_snd, h.aemeasurable_fst, fun _ hB ↦ (h.condProb_preimage_eq hB).symm⟩

/-- Transitivity of `CondIdentDistrib` across three conditioning $\sigma$-algebras. -/
protected theorem trans (h₁ : CondIdentDistrib X Y m₁ m₂ P)
    (h₂ : CondIdentDistrib Y Z m₂ m₃ P) : CondIdentDistrib X Z m₁ m₃ P :=
  ⟨h₁.aemeasurable_fst, h₂.aemeasurable_snd,
    fun _ hB ↦ (h₁.condProb_preimage_eq hB).trans (h₂.condProb_preimage_eq hB)⟩

/-- Almost-everywhere congruence of `CondIdentDistrib` in both random variables. -/
theorem congr_ae {X' Y' : Ω → E} (h : CondIdentDistrib X Y m₁ m₂ P)
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') : CondIdentDistrib X' Y' m₁ m₂ P :=
  ⟨h.aemeasurable_fst.congr hX, h.aemeasurable_snd.congr hY, fun B hB ↦
    (condExp_congr_ae (indicator_preimage_ae_eq hX.symm B)).trans <|
      (h.condProb_preimage_eq hB).trans (condExp_congr_ae (indicator_preimage_ae_eq hY B))⟩

/-- Post-composition with a measurable map preserves equality of conditional laws. -/
protected theorem comp {g : E → E'} (h : CondIdentDistrib X Y m₁ m₂ P) (hg : Measurable g) :
    CondIdentDistrib (g ∘ X) (g ∘ Y) m₁ m₂ P :=
  ⟨hg.comp_aemeasurable h.aemeasurable_fst, hg.comp_aemeasurable h.aemeasurable_snd,
    fun _ hB ↦ h.condProb_preimage_eq (hg hB)⟩

/-- Right-addition of a constant preserves equality of conditional laws. -/
theorem add_const [Add E] [MeasurableAdd E] (h : CondIdentDistrib X Y m₁ m₂ P) (c : E) :
    CondIdentDistrib (fun ω ↦ X ω + c) (fun ω ↦ Y ω + c) m₁ m₂ P := h.comp (measurable_add_const c)
/-- Subtraction of a constant preserves equality of conditional laws. -/
theorem sub_const [Sub E] [MeasurableSub E] (h : CondIdentDistrib X Y m₁ m₂ P) (c : E) :
    CondIdentDistrib (fun ω ↦ X ω - c) (fun ω ↦ Y ω - c) m₁ m₂ P := h.comp (measurable_sub_const c)
/-- Left-multiplication by a constant preserves equality of conditional laws. -/
theorem const_mul [Mul E] [MeasurableMul E] (h : CondIdentDistrib X Y m₁ m₂ P) (c : E) :
    CondIdentDistrib (fun ω ↦ c * X ω) (fun ω ↦ c * Y ω) m₁ m₂ P := h.comp (measurable_const_mul c)
/-- Pointwise negation preserves equality of conditional laws. -/
protected theorem neg [Neg E] [MeasurableNeg E] (h : CondIdentDistrib X Y m₁ m₂ P) :
    CondIdentDistrib (-X) (-Y) m₁ m₂ P := h.comp measurable_neg
/-- Pointwise squaring preserves equality of conditional laws. -/
protected theorem sq [Pow E ℕ] [MeasurablePow E ℕ] (h : CondIdentDistrib X Y m₁ m₂ P) :
    CondIdentDistrib (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) m₁ m₂ P :=
  h.comp (measurable_id.pow_const 2)

/-- Equality of conditional laws under a finite measure implies equality of unconditional laws. -/
theorem identDistrib [IsFiniteMeasure P] (h : CondIdentDistrib X Y m₁ m₂ P)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) : IdentDistrib X Y P P := by
  let X' : Ω → E := h.aemeasurable_fst.mk X
  let Y' : Ω → E := h.aemeasurable_snd.mk Y
  have hX' : Measurable X' := h.aemeasurable_fst.measurable_mk
  have hY' : Measurable Y' := h.aemeasurable_snd.measurable_mk
  have h' : CondIdentDistrib X' Y' m₁ m₂ P :=
    h.congr_ae h.aemeasurable_fst.ae_eq_mk h.aemeasurable_snd.ae_eq_mk
  refine ⟨h.aemeasurable_fst, h.aemeasurable_snd, ?_⟩
  rw [Measure.map_congr h.aemeasurable_fst.ae_eq_mk,
    Measure.map_congr h.aemeasurable_snd.ae_eq_mk]
  ext B hB
  rw [Measure.map_apply hX' hB, Measure.map_apply hY' hB,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)]
  change P.real (X' ⁻¹' B) = P.real (Y' ⁻¹' B)
  rw [← integral_indicator_fun_one (hX' hB), ← integral_condExp hm₁,
    integral_congr_ae (h'.condProb_preimage_eq hB),
    integral_condExp hm₂, integral_indicator_fun_one (hY' hB)]
end Basic

section CondExp
variable {Ω E : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {X Y : Ω → E} {P : Measure[mΩ] Ω}

private lemma simpleFunc_comp_integrable [IsFiniteMeasure P] {X' : Ω → E} (hX' : Measurable X')
    (s : SimpleFunc E ℝ) : Integrable (s ∘ X') P := by
  obtain ⟨C, hC⟩ := s.exists_forall_norm_le
  exact Integrable.of_bound (s.stronglyMeasurable.comp_measurable hX').aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ hC (X' ω))

private lemma condExp_simpleFunc_comp_eq_of_measurable [IsFiniteMeasure P]
    (h : CondIdentDistrib X Y m₁ m₂ P) (hX : Measurable X) (hY : Measurable Y)
    (s : SimpleFunc E ℝ) : P[s ∘ X | m₁] =ᵐ[P] P[s ∘ Y | m₂] := by
  rw [simpleFunc_comp_eq_sum_indicator s X, simpleFunc_comp_eq_sum_indicator s Y]
  have hintX : ∀ c ∈ s.range, Integrable (c • (X ⁻¹' (s ⁻¹' {c})).indicator fun _ ↦ (1 : ℝ)) P :=
    fun c _ ↦ ((integrable_const (1 : ℝ)).indicator (hX (s.measurableSet_preimage {c}))).smul c
  have hintY : ∀ c ∈ s.range, Integrable (c • (Y ⁻¹' (s ⁻¹' {c})).indicator fun _ ↦ (1 : ℝ)) P :=
    fun c _ ↦ ((integrable_const (1 : ℝ)).indicator (hY (s.measurableSet_preimage {c}))).smul c
  have hterm : ∀ c ∈ s.range,
      P[c • (X ⁻¹' (s ⁻¹' {c})).indicator (fun _ ↦ (1 : ℝ)) | m₁] =ᵐ[P]
        P[c • (Y ⁻¹' (s ⁻¹' {c})).indicator (fun _ ↦ (1 : ℝ)) | m₂] := fun c _ ↦
    (condExp_smul c _ m₁).trans <|
      ((h.condProb_preimage_eq (s.measurableSet_preimage {c})).fun_comp (c • ·)).trans
        (condExp_smul c _ m₂).symm
  refine (condExp_finsetSum hintX m₁).trans (EventuallyEq.trans ?_
    (condExp_finsetSum hintY m₂).symm)
  filter_upwards [(ae_ball_iff s.range.countable_toSet).mpr hterm] with ω hω
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl hω

/-- If `X` and `Y` have the same conditional law given `m₁` and `m₂` under a finite measure `P`,
then for every measurable `φ : E → ℝ` with `φ ∘ X` integrable, `P[φ ∘ X | m₁] =ᵐ[P] P[φ ∘ Y | m₂]`.
-/
theorem condExp_comp_eq [IsFiniteMeasure P] (h : CondIdentDistrib X Y m₁ m₂ P)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {φ : E → ℝ} (hφ : Measurable φ)
    (hφX : Integrable (φ ∘ X) P) : P[φ ∘ X | m₁] =ᵐ[P] P[φ ∘ Y | m₂] := by
  let X' : Ω → E := h.aemeasurable_fst.mk X
  let Y' : Ω → E := h.aemeasurable_snd.mk Y
  have hX' : Measurable X' := h.aemeasurable_fst.measurable_mk
  have hY' : Measurable Y' := h.aemeasurable_snd.measurable_mk
  have hX_ae : X =ᵐ[P] X' := h.aemeasurable_fst.ae_eq_mk
  have hY_ae : Y =ᵐ[P] Y' := h.aemeasurable_snd.ae_eq_mk
  have h' : CondIdentDistrib X' Y' m₁ m₂ P := h.congr_ae hX_ae hY_ae
  have hφX' : Integrable (φ ∘ X') P := hφX.congr (hX_ae.mono fun _ hω ↦ congrArg φ hω)
  have hφY' : Integrable (φ ∘ Y') P := ((h'.identDistrib hm₁ hm₂).comp hφ).integrable_snd hφX'
  let sn : ℕ → SimpleFunc E ℝ := fun n ↦ SimpleFunc.approxOn φ hφ Set.univ 0 (Set.mem_univ 0) n
  have hsn_lim : ∀ x : E, Tendsto (fun n ↦ sn n x) atTop (𝓝 (φ x)) := fun _ ↦
    SimpleFunc.tendsto_approxOn hφ (Set.mem_univ 0) (subset_closure (Set.mem_univ _))
  have hsn_bdd : ∀ n (x : E), ‖sn n x‖ ≤ ‖φ x‖ + ‖φ x‖ := fun n x ↦
    SimpleFunc.norm_approxOn_zero_le hφ (Set.mem_univ 0) x n
  have hL1_eq : condExpL1 hm₁ P (φ ∘ X') = condExpL1 hm₂ P (φ ∘ Y') := by
    have hn_eq : ∀ n, condExpL1 hm₂ P (sn n ∘ Y') = condExpL1 hm₁ P (sn n ∘ X') := fun n ↦ by
      rw [Lp.ext_iff]
      exact (condExp_ae_eq_condExpL1 hm₂ _).symm.trans <|
        (condExp_simpleFunc_comp_eq_of_measurable h' hX' hY' (sn n)).symm.trans
          (condExp_ae_eq_condExpL1 hm₁ _)
    have hcond_X := tendsto_condExpL1_of_dominated_convergence (μ := P) hm₁
      (fun ω ↦ ‖φ (X' ω)‖ + ‖φ (X' ω)‖)
      (fun n ↦ (simpleFunc_comp_integrable hX' (sn n)).aestronglyMeasurable)
      (hφX'.norm.add hφX'.norm) (fun n ↦ Eventually.of_forall fun ω ↦ hsn_bdd n (X' ω))
      (Eventually.of_forall fun ω ↦ hsn_lim (X' ω))
    have hcond_Y := tendsto_condExpL1_of_dominated_convergence (μ := P) hm₂
      (fun ω ↦ ‖φ (Y' ω)‖ + ‖φ (Y' ω)‖)
      (fun n ↦ (simpleFunc_comp_integrable hY' (sn n)).aestronglyMeasurable)
      (hφY'.norm.add hφY'.norm) (fun n ↦ Eventually.of_forall fun ω ↦ hsn_bdd n (Y' ω))
      (Eventually.of_forall fun ω ↦ hsn_lim (Y' ω))
    exact (tendsto_nhds_unique_of_eventuallyEq hcond_Y hcond_X (Eventually.of_forall hn_eq)).symm
  have hX_ce := condExp_congr_ae (m := m₁) (hX_ae.mono fun _ hω ↦ congrArg φ hω)
  have hY_ce := condExp_congr_ae (m := m₂) (hY_ae.symm.mono fun _ hω ↦ congrArg φ hω)
  have hL1 := condExp_ae_eq_condExpL1 (μ := P) hm₁ (φ ∘ X')
  rw [hL1_eq] at hL1
  exact hX_ce.trans (hL1.trans ((condExp_ae_eq_condExpL1 (μ := P) hm₂ (φ ∘ Y')).symm.trans hY_ce))

/-- Transfer of conditional expectations for integrable real random variables under
`CondIdentDistrib`. -/
theorem condExp_eq {X Y : Ω → ℝ} [IsFiniteMeasure P] (h : CondIdentDistrib X Y m₁ m₂ P)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hX : Integrable X P) : P[X | m₁] =ᵐ[P] P[Y | m₂] :=
  h.condExp_comp_eq hm₁ hm₂ measurable_id hX
end CondExp

end CondIdentDistrib

/-- Conditioning on `⊥` under a probability measure reduces `CondIdentDistrib` to `IdentDistrib`. -/
theorem condIdentDistrib_bot_iff_identDistrib {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {X Y : Ω → E} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] :
    CondIdentDistrib X Y ⊥ ⊥ P ↔ IdentDistrib X Y P P := by
  refine ⟨fun h ↦ h.identDistrib bot_le bot_le, fun h ↦ ?_⟩
  let X' : Ω → E := h.aemeasurable_fst.mk X
  let Y' : Ω → E := h.aemeasurable_snd.mk Y
  have hX' : Measurable X' := h.aemeasurable_fst.measurable_mk
  have hY' : Measurable Y' := h.aemeasurable_snd.measurable_mk
  have h' : IdentDistrib X' Y' P P :=
    (IdentDistrib.of_ae_eq h.aemeasurable_fst h.aemeasurable_fst.ae_eq_mk).symm.trans <|
      h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd h.aemeasurable_snd.ae_eq_mk)
  suffices CondIdentDistrib X' Y' ⊥ ⊥ P from
    this.congr_ae h.aemeasurable_fst.ae_eq_mk.symm h.aemeasurable_snd.ae_eq_mk.symm
  refine ⟨hX'.aemeasurable, hY'.aemeasurable, fun B hB ↦ ?_⟩
  rw [condExp_bot, condExp_bot, integral_indicator_fun_one (hX' hB),
    integral_indicator_fun_one (hY' hB)]
  simp only [measureReal_def, h'.measure_mem_eq hB]; exact EventuallyEq.rfl

/-- On standard Borel spaces, `CondIdentDistrib` for measurable random variables `X, Y : Ω → E`
is equivalent to almost-everywhere equality of the pushforwards of `condExpKernel P m₁` and
`condExpKernel P m₂`. -/
theorem condIdentDistrib_iff_condExpKernel_map {Ω E : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [mE : MeasurableSpace E] [StandardBorelSpace E]
    {X Y : Ω → E} {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hX : Measurable X) (hY : Measurable Y) :
    CondIdentDistrib X Y m₁ m₂ P ↔
      ∀ᵐ ω ∂P, (condExpKernel P m₁ ω).map X = (condExpKernel P m₂ ω).map Y := by
  have hset : ∀ {B : Set E}, MeasurableSet B →
      (P⟦X ⁻¹' B | m₁⟧ =ᵐ[P] P⟦Y ⁻¹' B | m₂⟧ ↔
        ∀ᵐ ω ∂P, (condExpKernel P m₁ ω).map X B = (condExpKernel P m₂ ω).map Y B) := by
    intro B hB
    have hk₁ := condExpKernel_ae_eq_condExp hm₁ (μ := P) (hX hB)
    have hk₂ := condExpKernel_ae_eq_condExp hm₂ (μ := P) (hY hB)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [hk₁, hk₂, h] with ω hω₁ hω₂ hω
      rw [Measure.map_apply hX hB, Measure.map_apply hY hB,
        ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      exact hω₁.trans (hω.trans hω₂.symm)
    · filter_upwards [hk₁, hk₂, h] with ω hω₁ hω₂ hω
      rw [Measure.map_apply hX hB, Measure.map_apply hY hB] at hω
      rw [← hω₁, ← hω₂, measureReal_def, measureReal_def, hω]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hX.aemeasurable, hY.aemeasurable, fun B hB ↦ ?_⟩⟩
  · let S : Set (Set E) := countableGeneratingSet E
    have : Countable S := countable_countableGeneratingSet.to_subtype
    let f : Finset S → Set E := fun s ↦ ⋂ A ∈ s, (A : Set E)
    let C : Set (Set E) := Set.range f
    have hC_cnt : C.Countable := Set.countable_range f
    have hC_meas : ∀ B ∈ C, MeasurableSet B := by
      rintro _ ⟨s, rfl⟩
      exact Finset.measurableSet_biInter s fun A _ ↦ measurableSet_countableGeneratingSet A.2
    have hC_pi : IsPiSystem C := by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
      classical
      refine ⟨s₁ ∪ s₂, ?_⟩
      ext x; simp only [f, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      exact ⟨fun h ↦ ⟨fun A hA ↦ h A (.inl hA), fun A hA ↦ h A (.inr hA)⟩,
        fun ⟨h1, h2⟩ A hA ↦ Or.elim hA (h1 A) (h2 A)⟩
    have hC_gen : mE = generateFrom C := by
      refine le_antisymm ?_ (generateFrom_le hC_meas)
      rw [← generateFrom_countableGeneratingSet (α := E)]
      refine generateFrom_mono fun A hA ↦ ⟨{⟨A, hA⟩}, ?_⟩
      ext x; simp only [f, Set.mem_iInter, Finset.mem_singleton]
      exact ⟨fun h ↦ h ⟨A, hA⟩ rfl, fun hx B hBA ↦ by subst hBA; exact hx⟩
    have hae_all : ∀ᵐ ω ∂P, ∀ B ∈ C,
        (condExpKernel P m₁ ω).map X B = (condExpKernel P m₂ ω).map Y B :=
      (ae_ball_iff hC_cnt).mpr fun B hB ↦
        (hset (hC_meas B hB)).mp (h.condProb_preimage_eq (hC_meas B hB))
    filter_upwards [hae_all] with ω hω
    exact ext_of_generate_finite C hC_gen hC_pi (fun B hB ↦ hω B hB) (hω Set.univ ⟨∅, by simp [f]⟩)
  · refine (hset hB).mpr ?_
    filter_upwards [h] with ω hω using by rw [hω]

/-! ### 2. Measure-theoretic conditional independence -/

/-- A family of random variables `e : ∀ i, Ω → β i` is conditionally independent given `m𝒢` under
`P` if each `e i` is `P`-almost-everywhere measurable and for every finite set `s : Finset ι` and
measurable sets `B i ⊆ β i` (`i ∈ s`),
`P⟦⋂ i ∈ s, e i ⁻¹' B i | m𝒢⟧ =ᵐ[P] ∏ i ∈ s, P⟦e i ⁻¹' B i | m𝒢⟧`. -/
def IsCondIndepFunFamily {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (m𝒢 : MeasurableSpace Ω) (e : ∀ i, Ω → β i)
    (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  (∀ i, AEMeasurable (e i) P) ∧
    ∀ (s : Finset ι) {B : ∀ i, Set (β i)}, (∀ i ∈ s, MeasurableSet (B i)) →
      P⟦⋂ i ∈ s, e i ⁻¹' B i | m𝒢⟧ =ᵐ[P] ∏ i ∈ s, P⟦e i ⁻¹' B i | m𝒢⟧

theorem isCondIndepFunFamily_def {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (m𝒢 : MeasurableSpace Ω) (e : ∀ i, Ω → β i)
    (P : Measure[mΩ] Ω) :
    IsCondIndepFunFamily m𝒢 e P ↔
      (∀ i, AEMeasurable (e i) P) ∧
        ∀ (s : Finset ι) {B : ∀ i, Set (β i)}, (∀ i ∈ s, MeasurableSet (B i)) →
          P⟦⋂ i ∈ s, e i ⁻¹' B i | m𝒢⟧ =ᵐ[P] ∏ i ∈ s, P⟦e i ⁻¹' B i | m𝒢⟧ := Iff.rfl

@[simp]
theorem isCondIndepFunFamily_zero {Ω ι : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (e : ∀ i, Ω → β i) :
    IsCondIndepFunFamily m𝒢 e (0 : Measure[mΩ] Ω) :=
  ⟨fun _ ↦ aemeasurable_zero_measure, fun _ _ _ ↦ by simp only [EventuallyEq, ae_zero]; trivial⟩

private lemma isCondIndepFunFamily_of_isEmpty {Ω ι : Type*} [IsEmpty ι]
    {m𝒢 mΩ : MeasurableSpace Ω} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (hm𝒢 : m𝒢 ≤ mΩ) (e : ∀ i, Ω → β i) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] :
    IsCondIndepFunFamily m𝒢 e P := by
  refine ⟨fun i ↦ isEmptyElim i, fun s _ _ ↦ ?_⟩
  obtain rfl : s = ∅ := Finset.eq_empty_of_isEmpty s
  simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.indicator_univ, Finset.prod_empty]
  rw [condExp_const hm𝒢 (1 : ℝ)]; rfl

private lemma preimage_cast_eq {Ω ι : Type*} {β : ι → Type*} (e : ∀ i, Ω → β i)
    {i₁ i₂ : ι} (h : i₁ = i₂) (B : Set (β i₁)) : e i₂ ⁻¹' (h ▸ B) = e i₁ ⁻¹' B := by
  subst h; rfl

namespace IsCondIndepFunFamily

section Basic
variable {Ω ι κ : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {β : ι → Type*}
  [∀ i, MeasurableSpace (β i)] {e : ∀ i, Ω → β i} {P : Measure[mΩ] Ω}

/-- Coordinatewise `P`-almost-everywhere measurability from `IsCondIndepFunFamily`. -/
theorem aemeasurable (h : IsCondIndepFunFamily m𝒢 e P) (i : ι) : AEMeasurable (e i) P := h.1 i
/-- Finite-intersection conditional probability factorization from `IsCondIndepFunFamily`. -/
theorem condProb_biInter_eq (h : IsCondIndepFunFamily m𝒢 e P) (s : Finset ι)
    {B : ∀ i, Set (β i)} (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    P⟦⋂ i ∈ s, e i ⁻¹' B i | m𝒢⟧ =ᵐ[P] ∏ i ∈ s, P⟦e i ⁻¹' B i | m𝒢⟧ := h.2 s hB

private lemma measurableSet_cast {i₁ i₂ : ι} (h : i₁ = i₂) {B : Set (β i₁)}
    (hB : MeasurableSet B) : MeasurableSet (h ▸ B) := by subst h; exact hB

/-- Almost-everywhere coordinatewise modification preserves `IsCondIndepFunFamily`. -/
theorem congr_ae {e' : ∀ i, Ω → β i} (h : IsCondIndepFunFamily m𝒢 e P)
    (he : ∀ i, e i =ᵐ[P] e' i) : IsCondIndepFunFamily m𝒢 e' P := by
  refine ⟨fun i ↦ (h.aemeasurable i).congr (he i), fun s B hB ↦ ?_⟩
  have hinter_ae :
      (⋂ i ∈ s, e' i ⁻¹' B i).indicator (fun _ : Ω ↦ (1 : ℝ)) =ᵐ[P]
        (⋂ i ∈ s, e i ⁻¹' B i).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i _ ↦ he i] with ω hω
    have hiff : (ω ∈ ⋂ i ∈ s, e' i ⁻¹' B i) ↔ ω ∈ ⋂ i ∈ s, e i ⁻¹' B i := by
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun i hi ↦ by rw [hω i hi]
    by_cases hm : ω ∈ ⋂ i ∈ s, e i ⁻¹' B i <;> simp [hm, hiff.mpr, mt hiff.mp]
  have hprod_ae : (∏ i ∈ s, P⟦e i ⁻¹' B i | m𝒢⟧) =ᵐ[P] ∏ i ∈ s, P⟦e' i ⁻¹' B i | m𝒢⟧ := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i _ ↦
      condExp_congr_ae (indicator_preimage_ae_eq (he i) (B i))] with ω hω
    simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hω
  exact (condExp_congr_ae hinter_ae).trans ((h.condProb_biInter_eq s hB).trans hprod_ae)

/-- Reindexing along an injective map preserves `IsCondIndepFunFamily`. -/
theorem comp_injective {j : κ → ι} (h : IsCondIndepFunFamily m𝒢 e P)
    (hj : Function.Injective j) : IsCondIndepFunFamily m𝒢 (fun k ↦ e (j k)) P := by
  classical
  refine ⟨fun k ↦ h.aemeasurable (j k), fun s B hB ↦ ?_⟩
  let B' : ∀ i, Set (β i) := fun i ↦
    if hex : ∃ k ∈ s, j k = i then hex.choose_spec.2 ▸ B hex.choose else Set.univ
  have hpre_eq : ∀ k ∈ s, e (j k) ⁻¹' B' (j k) = e (j k) ⁻¹' B k := by
    intro k hk
    have hex : ∃ k' ∈ s, j k' = j k := ⟨k, hk, rfl⟩
    simp only [B', hex, ↓reduceDIte]
    rw [preimage_cast_eq e hex.choose_spec.2, hj hex.choose_spec.2]
  have hB'_meas : ∀ i ∈ s.image j, MeasurableSet (B' i) := by
    intro i hi
    have hex : ∃ k ∈ s, j k = i := Finset.mem_image.mp hi
    simp only [B', hex, ↓reduceDIte]
    exact measurableSet_cast hex.choose_spec.2 (hB hex.choose hex.choose_spec.1)
  rw [show (⋂ k ∈ s, e (j k) ⁻¹' B k) = ⋂ i ∈ s.image j, e i ⁻¹' B' i by
      rw [Finset.set_biInter_finset_image]
      exact Set.iInter₂_congr fun k hk ↦ (hpre_eq k hk).symm,
    ← show (∏ i ∈ s.image j, P⟦e i ⁻¹' B' i | m𝒢⟧) = ∏ k ∈ s, P⟦e (j k) ⁻¹' B k | m𝒢⟧ by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ hj h)]
      exact Finset.prod_congr rfl fun k hk ↦ by rw [hpre_eq k hk]]
  exact h.condProb_biInter_eq (s.image j) hB'_meas

/-- Coordinatewise post-composition with measurable maps preserves `IsCondIndepFunFamily`. -/
theorem comp {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)] {g : ∀ i, β i → γ i}
    (h : IsCondIndepFunFamily m𝒢 e P) (hg : ∀ i, Measurable (g i)) :
    IsCondIndepFunFamily m𝒢 (fun i ω ↦ g i (e i ω)) P :=
  ⟨fun i ↦ (hg i).comp_aemeasurable (h.aemeasurable i),
    fun s _ hB ↦ h.condProb_biInter_eq s fun i hi ↦ hg i (hB i hi)⟩

/-- Binary conditional probability factorization for distinct coordinates `i ≠ j`. -/
theorem condProb_inter_eq (h : IsCondIndepFunFamily m𝒢 e P) {i j : ι} (hij : i ≠ j)
    {B₁ : Set (β i)} {B₂ : Set (β j)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    P⟦e i ⁻¹' B₁ ∩ e j ⁻¹' B₂ | m𝒢⟧ =ᵐ[P]
      P⟦e i ⁻¹' B₁ | m𝒢⟧ * P⟦e j ⁻¹' B₂ | m𝒢⟧ := by
  classical
  let B : ∀ k, Set (β k) := fun k ↦
    if hki : k = i then hki.symm ▸ B₁ else if hkj : k = j then hkj.symm ▸ B₂ else Set.univ
  have hBi : B i = B₁ := by simp [B]
  have hBj : B j = B₂ := by simp [B, hij.symm]
  have hB_meas : ∀ k ∈ ({i, j} : Finset ι), MeasurableSet (B k) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkj
    · rwa [hBi]
    · rw [Finset.mem_singleton.mp hkj, hBj]; exact hB₂
  have hpair := h.condProb_biInter_eq {i, j} hB_meas
  rwa [Finset.set_biInter_insert, Finset.set_biInter_singleton, hBi, hBj,
    Finset.prod_pair hij, hBi, hBj] at hpair
end Basic

section MulCondExp
variable {Ω ι : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {e : ι → Ω → ℝ} {P : Measure[mΩ] Ω}

private lemma condExp_mul_simpleFunc_of_measurable [IsFiniteMeasure P]
    (h : IsCondIndepFunFamily m𝒢 e P) (he : ∀ k, Measurable (e k))
    {i j : ι} (hij : i ≠ j) (f g : SimpleFunc ℝ ℝ) :
    P[(f ∘ e i) * (g ∘ e j) | m𝒢] =ᵐ[P] P[f ∘ e i | m𝒢] * P[g ∘ e j | m𝒢] := by
  let term : ℝ × ℝ → Ω → ℝ := fun p ↦
    (p.1 * p.2) • (e i ⁻¹' (f ⁻¹' {p.1}) ∩ e j ⁻¹' (g ⁻¹' {p.2})).indicator (fun _ ↦ (1 : ℝ))
  have hprod_expand : ((f : ℝ → ℝ) ∘ e i) * ((g : ℝ → ℝ) ∘ e j) =
      ∑ p ∈ f.range ×ˢ g.range, term p := by
    ext ω
    change ((f : ℝ → ℝ) ∘ e i) ω * ((g : ℝ → ℝ) ∘ e j) ω = (∑ p ∈ f.range ×ˢ g.range, term p) ω
    rw [congrFun (simpleFunc_comp_eq_sum_indicator f (e i)) ω,
      congrFun (simpleFunc_comp_eq_sum_indicator g (e j)) ω, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_apply]
    refine Finset.sum_congr rfl fun ⟨c₁, c₂⟩ _ ↦ ?_
    by_cases h₁ : e i ω ∈ f ⁻¹' {c₁} <;> by_cases h₂ : e j ω ∈ g ⁻¹' {c₂} <;>
      simp [term, h₁, h₂, mul_comm]
  have hint_f : ∀ c ∈ f.range, Integrable (c • (e i ⁻¹' (f ⁻¹' {c})).indicator fun _ ↦ (1 : ℝ)) P :=
    fun c _ ↦ ((integrable_const (1 : ℝ)).indicator (he i (f.measurableSet_preimage {c}))).smul c
  have hint_g : ∀ c ∈ g.range, Integrable (c • (e j ⁻¹' (g ⁻¹' {c})).indicator fun _ ↦ (1 : ℝ)) P :=
    fun c _ ↦ ((integrable_const (1 : ℝ)).indicator (he j (g.measurableSet_preimage {c}))).smul c
  have hint_fg : ∀ p ∈ f.range ×ˢ g.range, Integrable (term p) P := fun p _ ↦
    ((integrable_const (1 : ℝ)).indicator
      ((he i (f.measurableSet_preimage {p.1})).inter
        (he j (g.measurableSet_preimage {p.2})))).smul (p.1 * p.2)
  have hp_ae : ∀ p ∈ f.range ×ˢ g.range, P[term p | m𝒢] =ᵐ[P]
      (p.1 • P⟦e i ⁻¹' (f ⁻¹' {p.1}) | m𝒢⟧) * (p.2 • P⟦e j ⁻¹' (g ⁻¹' {p.2}) | m𝒢⟧) := by
    intro ⟨c₁, c₂⟩ _
    filter_upwards [condExp_smul (c₁ * c₂)
      ((e i ⁻¹' (f ⁻¹' {c₁}) ∩ e j ⁻¹' (g ⁻¹' {c₂})).indicator fun _ : Ω ↦ (1 : ℝ)) m𝒢,
      h.condProb_inter_eq hij (f.measurableSet_preimage {c₁}) (g.measurableSet_preimage {c₂})]
      with ω hsm hinter
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hsm hinter ⊢
    rw [hsm, hinter]; ring
  rw [hprod_expand, simpleFunc_comp_eq_sum_indicator f (e i),
    simpleFunc_comp_eq_sum_indicator g (e j)]
  filter_upwards [condExp_finsetSum hint_fg m𝒢,
    (ae_ball_iff (f.range ×ˢ g.range).countable_toSet).mpr hp_ae,
    condExp_finsetSum hint_f m𝒢, condExp_finsetSum hint_g m𝒢,
    (ae_ball_iff f.range.countable_toSet).mpr fun c _ ↦
      condExp_smul c ((e i ⁻¹' (f ⁻¹' {c})).indicator fun _ ↦ (1 : ℝ)) m𝒢,
    (ae_ball_iff g.range.countable_toSet).mpr fun c _ ↦
      condExp_smul c ((e j ⁻¹' (g ⁻¹' {c})).indicator fun _ ↦ (1 : ℝ)) m𝒢]
    with ω hsumL hp hsumf hsumg hsmf hsmg
  simp only [Pi.mul_apply, Finset.sum_apply] at hsumL hsumf hsumg ⊢
  rw [hsumL, hsumf, hsumg, Finset.sum_congr rfl fun p hp_mem ↦ hp p hp_mem,
    Finset.sum_congr rfl fun c hc ↦ hsmf c hc, Finset.sum_congr rfl fun c hc ↦ hsmg c hc]
  simp only [Pi.mul_apply]
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]

private lemma exists_simpleFunc_approx_id :
    ∃ sn : ℕ → SimpleFunc ℝ ℝ,
      (∀ x : ℝ, Tendsto (fun n ↦ sn n x) atTop (𝓝 x)) ∧
      (∀ n (x : ℝ), ‖sn n x - x‖₊ ≤ ‖x‖₊) := by
  let sn : ℕ → SimpleFunc ℝ ℝ :=
    fun n ↦ SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ 0) n
  refine ⟨sn, fun _ ↦ SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ 0)
    (subset_closure (Set.mem_univ _)), fun n x ↦ ?_⟩
  have hd := SimpleFunc.edist_approxOn_le measurable_id (Set.mem_univ (0 : ℝ)) x n
  rw [edist_comm (0 : ℝ)] at hd
  simpa [edist_nndist, nnDist_eq_nnNorm] using hd

private lemma simpleFunc_comp_memLp_two [IsFiniteMeasure P] (s : SimpleFunc ℝ ℝ) {Z : Ω → ℝ}
    (hZ : Measurable Z) : MemLp ((s : ℝ → ℝ) ∘ Z) 2 P := by
  obtain ⟨C, hC⟩ := s.exists_forall_norm_le
  exact MemLp.of_bound (s.stronglyMeasurable.comp_measurable hZ).aestronglyMeasurable C
    (Eventually.of_forall fun ω ↦ hC (Z ω))

private lemma tendsto_eLpNorm_two_simpleFunc_comp
    {sn : ℕ → SimpleFunc ℝ ℝ} (hlim : ∀ x : ℝ, Tendsto (fun n ↦ sn n x) atTop (𝓝 x))
    (hbdd : ∀ n (x : ℝ), ‖sn n x - x‖₊ ≤ ‖x‖₊) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ : MemLp Z 2 P) :
    Tendsto (fun n ↦ eLpNorm (((sn n : ℝ → ℝ) ∘ Z) - Z) 2 P) atTop (𝓝 0) := by
  have heq : ∀ n, eLpNorm (((sn n : ℝ → ℝ) ∘ Z) - Z) 2 P =
      (∫⁻ ω, ‖sn n (Z ω) - Z ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := fun n ↦ by
    simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (((sn n).stronglyMeasurable.comp_measurable hZ_meas).aestronglyMeasurable.sub
        hZ.aestronglyMeasurable)
  simp_rw [heq]
  have hlin : Tendsto (fun n ↦ ∫⁻ ω, ‖sn n (Z ω) - Z ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦ ∫⁻ ω, ‖(((sn n : ℝ → ℝ) ∘ Z) - Z) ω‖ₑ ^ (2 : ℝ) ∂P)
        atTop (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun ω ↦ ‖Z ω‖ₑ ^ (2 : ℝ))
        (fun n ↦ ((((sn n).measurable.comp hZ_meas).sub hZ_meas).eNorm).pow_const (2 : ℝ))
        (fun n ↦ Eventually.of_forall fun ω ↦
          ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (hbdd n (Z ω))) (by positivity))
        (by simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero
          ENNReal.ofNat_ne_top hZ.eLpNorm_lt_top).ne)
        (Eventually.of_forall fun ω ↦ ?_)
      have hsub : Tendsto (fun n ↦ sn n (Z ω) - Z ω) atTop (𝓝 0) := by
        simpa using (hlim (Z ω)).sub (tendsto_const_nhds (x := Z ω))
      have hnn : Tendsto (fun n ↦ ‖sn n (Z ω) - Z ω‖₊) atTop (𝓝 0) := by
        simpa using hsub.nnNorm
      simpa [Function.comp_def, eNorm_eq_nnNorm] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp
          (ENNReal.tendsto_coe.mpr hnn)
    simpa only [Pi.sub_apply, Function.comp_apply, lintegral_const, zero_mul] using hdom
  simpa [Function.comp_def] using
    ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlin

private lemma tendsto_eLpNorm_one_mul_of_l2 {an bn : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (han : ∀ n, MemLp (an n) 2 P) (hbn : ∀ n, MemLp (bn n) 2 P)
    (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (ha_lim : Tendsto (fun n ↦ eLpNorm (an n - a) 2 P) atTop (𝓝 0))
    (hb_lim : Tendsto (fun n ↦ eLpNorm (bn n - b) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (an n * bn n - a * b) 1 P) atTop (𝓝 0) := by
  have hcs : ∀ {u v : Ω → ℝ}, AEStronglyMeasurable u P → AEStronglyMeasurable v P →
      eLpNorm (u * v) 1 P ≤ eLpNorm u 2 P * eLpNorm v 2 P := fun {u v} hu hv ↦ by
    change eLpNorm (fun x ↦ u x * v x) 1 P ≤ eLpNorm u 2 P * eLpNorm v 2 P
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
      (· * ·) 1 continuous_mul hu hv (Eventually.of_forall fun _ ↦ by simp [norm_mul])
  have hbound : ∀ n, eLpNorm (an n * bn n - a * b) 1 P ≤
      eLpNorm (an n - a) 2 P * (eLpNorm (bn n - b) 2 P + eLpNorm b 2 P) +
        eLpNorm a 2 P * eLpNorm (bn n - b) 2 P := by
    intro n
    have hsplit : an n * bn n - a * b = (an n - a) * bn n + a * (bn n - b) := by
      ext ω; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring
    have hbn_le : eLpNorm (bn n) 2 P ≤ eLpNorm (bn n - b) 2 P + eLpNorm b 2 P := by
      have hb_eq : bn n = (bn n - b) + b := by ext ω; simp
      conv_lhs => rw [hb_eq]
      exact eLpNorm_add_le one_le_two
    rw [hsplit]
    calc
      eLpNorm ((an n - a) * bn n + a * (bn n - b)) 1 P
          ≤ eLpNorm ((an n - a) * bn n) 1 P + eLpNorm (a * (bn n - b)) 1 P :=
        eLpNorm_add_le le_rfl
      _ ≤ eLpNorm (an n - a) 2 P * eLpNorm (bn n) 2 P +
            eLpNorm a 2 P * eLpNorm (bn n - b) 2 P :=
        add_le_add (hcs ((han n).aestronglyMeasurable.sub ha.aestronglyMeasurable)
          (hbn n).aestronglyMeasurable)
          (hcs ha.aestronglyMeasurable ((hbn n).aestronglyMeasurable.sub hb.aestronglyMeasurable))
      _ ≤ eLpNorm (an n - a) 2 P * (eLpNorm (bn n - b) 2 P + eLpNorm b 2 P) +
            eLpNorm a 2 P * eLpNorm (bn n - b) 2 P := by gcongr
  have hterm₁ : Tendsto (fun n ↦ eLpNorm (an n - a) 2 P *
      (eLpNorm (bn n - b) 2 P + eLpNorm b 2 P)) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦ eLpNorm (bn n - b) 2 P + eLpNorm b 2 P) atTop
        (𝓝 (eLpNorm b 2 P)) := by simpa using hb_lim.add tendsto_const_nhds
    simpa using ENNReal.Tendsto.mul ha_lim (Or.inr hb.eLpNorm_lt_top.ne) hsum_lim
      (Or.inr ENNReal.zero_ne_top)
  have hterm₂ : Tendsto (fun n ↦ eLpNorm a 2 P * eLpNorm (bn n - b) 2 P) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hb_lim
      (Or.inr ha.eLpNorm_lt_top.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hterm₁.add hterm₂) (fun _ ↦ zero_le) hbound

/-- For conditionally independent square-integrable real random variables `e i` and `e j` (`i ≠ j`)
under a finite measure `P`, `P[e i * e j | m𝒢] =ᵐ[P] P[e i | m𝒢] * P[e j | m𝒢]`. -/
theorem condExp_mul_ae_eq [IsFiniteMeasure P] (h : IsCondIndepFunFamily m𝒢 e P)
    {i j : ι} (hij : i ≠ j) (hi : MemLp (e i) 2 P) (hj : MemLp (e j) 2 P) :
    P[e i * e j | m𝒢] =ᵐ[P] P[e i | m𝒢] * P[e j | m𝒢] := by
  let e' : ι → Ω → ℝ := fun k ↦ (h.aemeasurable k).mk (e k)
  have he'_meas : ∀ k, Measurable (e' k) := fun k ↦ (h.aemeasurable k).measurable_mk
  have he'_ae : ∀ k, e k =ᵐ[P] e' k := fun k ↦ (h.aemeasurable k).ae_eq_mk
  have h' : IsCondIndepFunFamily m𝒢 e' P := h.congr_ae he'_ae
  have hi' : MemLp (e' i) 2 P := hi.ae_eq (he'_ae i)
  have hj' : MemLp (e' j) 2 P := hj.ae_eq (he'_ae j)
  obtain ⟨sn, hsn_lim, hsn_bdd⟩ := exists_simpleFunc_approx_id
  let un : ℕ → Ω → ℝ := fun n ↦ (sn n : ℝ → ℝ) ∘ e' i
  let vn : ℕ → Ω → ℝ := fun n ↦ (sn n : ℝ → ℝ) ∘ e' j
  have hun_lp : ∀ n, MemLp (un n) 2 P := fun n ↦ simpleFunc_comp_memLp_two (sn n) (he'_meas i)
  have hvn_lp : ∀ n, MemLp (vn n) 2 P := fun n ↦ simpleFunc_comp_memLp_two (sn n) (he'_meas j)
  have hun_lim := tendsto_eLpNorm_two_simpleFunc_comp hsn_lim hsn_bdd (he'_meas i) hi'
  have hvn_lim := tendsto_eLpNorm_two_simpleFunc_comp hsn_lim hsn_bdd (he'_meas j) hj'
  have hce_lim : ∀ {zn : ℕ → Ω → ℝ} {z : Ω → ℝ}, (∀ n, MemLp (zn n) 2 P) → MemLp z 2 P →
      Tendsto (fun n ↦ eLpNorm (zn n - z) 2 P) atTop (𝓝 0) →
        Tendsto (fun n ↦ eLpNorm (P[zn n | m𝒢] - P[z | m𝒢]) 2 P) atTop (𝓝 0) := by
    intro zn z hzn hz hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [← eLpNorm_congr_ae (condExp_sub (memLp_one_iff_integrable.mp ((hzn n).mono_exponent
      one_le_two)) (memLp_one_iff_integrable.mp (hz.mono_exponent one_le_two)) m𝒢)]
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  have hLHS_lim : Tendsto (fun n ↦ eLpNorm (P[e' i * e' j | m𝒢] - P[un n * vn n | m𝒢]) 1 P)
      atTop (𝓝 0) := by
    have hmul_lim := tendsto_eLpNorm_one_mul_of_l2 hun_lp hvn_lp hi' hj' hun_lim hvn_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← eLpNorm_congr_ae (condExp_sub (hi'.integrable_mul hj')
      ((hun_lp n).integrable_mul (hvn_lp n)) m𝒢)]
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans_eq ?_
    rw [← neg_sub, eLpNorm_neg]
  have hRHS_lim : Tendsto (fun n ↦ eLpNorm
      (P[un n | m𝒢] * P[vn n | m𝒢] - P[e' i | m𝒢] * P[e' j | m𝒢]) 1 P) atTop (𝓝 0) :=
    tendsto_eLpNorm_one_mul_of_l2 (fun n ↦ (hun_lp n).condExp one_le_two)
      (fun n ↦ (hvn_lp n).condExp one_le_two) (hi'.condExp one_le_two) (hj'.condExp one_le_two)
      (hce_lim hun_lp hi' hun_lim) (hce_lim hvn_lp hj' hvn_lim)
  have hzero : eLpNorm (P[e' i * e' j | m𝒢] - P[e' i | m𝒢] * P[e' j | m𝒢]) 1 P = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using hLHS_lim.add hRHS_lim) (Eventually.of_forall fun n ↦ ?_)) zero_le
    have hstep := condExp_mul_simpleFunc_of_measurable h' he'_meas hij (sn n) (sn n)
    have hadd_eq : P[e' i * e' j | m𝒢] - P[e' i | m𝒢] * P[e' j | m𝒢] =ᵐ[P]
        (P[e' i * e' j | m𝒢] - P[un n * vn n | m𝒢]) +
          (P[un n | m𝒢] * P[vn n | m𝒢] - P[e' i | m𝒢] * P[e' j | m𝒢]) := by
      filter_upwards [hstep] with ω hω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, un, vn] at hω ⊢
      linarith
    exact (eLpNorm_congr_ae hadd_eq).le.trans (eLpNorm_add_le le_rfl)
  have he'_mul : P[e' i * e' j | m𝒢] =ᵐ[P] P[e' i | m𝒢] * P[e' j | m𝒢] := by
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp hzero] with ω hω
    exact sub_eq_zero.mp hω
  exact (condExp_congr_ae ((he'_ae i).mul (he'_ae j))).trans <|
    he'_mul.trans ((condExp_congr_ae (he'_ae i).symm).mul (condExp_congr_ae (he'_ae j).symm))

/-- Conditionally centered square-integrable coordinates of a conditionally independent family have
almost-everywhere vanishing conditional cross-product given `m𝒢`. -/
theorem condExp_sub_condExp_mul_sub_condExp_ae_eq_zero [IsFiniteMeasure P]
    (h : IsCondIndepFunFamily m𝒢 e P) (hm𝒢 : m𝒢 ≤ mΩ) {i j : ι} (hij : i ≠ j)
    (hi : MemLp (e i) 2 P) (hj : MemLp (e j) 2 P) :
    P[(e i - P[e i | m𝒢]) * (e j - P[e j | m𝒢]) | m𝒢] =ᵐ[P] 0 := by
  have hi_ce : MemLp (P[e i | m𝒢]) 2 P := hi.condExp one_le_two
  have hj_ce : MemLp (P[e j | m𝒢]) 2 P := hj.condExp one_le_two
  have hint_ij : Integrable (e i * e j) P := hi.integrable_mul hj
  have hint_icj : Integrable (e i * P[e j | m𝒢]) P := hi.integrable_mul hj_ce
  have hint_cij : Integrable (P[e i | m𝒢] * e j) P := hi_ce.integrable_mul hj
  have hint_cicj : Integrable (P[e i | m𝒢] * P[e j | m𝒢]) P := hi_ce.integrable_mul hj_ce
  have hexpand : (e i - P[e i | m𝒢]) * (e j - P[e j | m𝒢]) =
      (e i * e j - e i * P[e j | m𝒢]) - (P[e i | m𝒢] * e j - P[e i | m𝒢] * P[e j | m𝒢]) := by
    ext ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring
  rw [hexpand]
  have h1 := h.condExp_mul_ae_eq hij hi hj
  have h2 := condExp_mul_of_stronglyMeasurable_right (m := m𝒢) stronglyMeasurable_condExp
    hint_icj (memLp_one_iff_integrable.mp (hi.mono_exponent one_le_two))
  have h3 := condExp_mul_of_stronglyMeasurable_left (m := m𝒢) stronglyMeasurable_condExp
    hint_cij (memLp_one_iff_integrable.mp (hj.mono_exponent one_le_two))
  have h4 : P[P[e i | m𝒢] * P[e j | m𝒢] | m𝒢] = P[e i | m𝒢] * P[e j | m𝒢] :=
    condExp_of_stronglyMeasurable hm𝒢
      (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp) hint_cicj
  filter_upwards [condExp_sub (hint_ij.sub hint_icj) (hint_cij.sub hint_cicj) m𝒢,
    condExp_sub hint_ij hint_icj m𝒢, condExp_sub hint_cij hint_cicj m𝒢, h1, h2, h3]
    with ω hs hs1 hs2 ha hb hc
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hs hs1 hs2 ha hb hc ⊢
  rw [hs, hs1, hs2, ha, hb, hc, congrFun h4 ω]
  simp only [Pi.mul_apply]; ring

/-- Conditionally centered square-integrable coordinates of a conditionally independent family are
orthogonal in $L^2(P)$. -/
theorem integral_sub_condExp_mul_sub_condExp_eq_zero [IsFiniteMeasure P]
    (h : IsCondIndepFunFamily m𝒢 e P) (hm𝒢 : m𝒢 ≤ mΩ) {i j : ι} (hij : i ≠ j)
    (hi : MemLp (e i) 2 P) (hj : MemLp (e j) 2 P) :
    ∫ ω, (e i ω - P[e i | m𝒢] ω) * (e j ω - P[e j | m𝒢] ω) ∂P = 0 := by
  change ∫ ω, ((e i - P[e i | m𝒢]) * (e j - P[e j | m𝒢])) ω ∂P = 0
  rw [← integral_condExp hm𝒢,
    integral_congr_ae (h.condExp_sub_condExp_mul_sub_condExp_ae_eq_zero hm𝒢 hij hi hj)]
  simp only [Pi.zero_apply, integral_zero]
end MulCondExp

end IsCondIndepFunFamily

/-- Conditioning on `⊥` under a probability measure reduces `IsCondIndepFunFamily` for measurable
random variables to `ProbabilityTheory.iIndepFun`. -/
theorem isCondIndepFunFamily_bot_iff_iIndepFun {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {e : ∀ i, Ω → β i} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] (he : ∀ i, Measurable (e i)) :
    IsCondIndepFunFamily ⊥ e P ↔ iIndepFun e P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  refine ⟨fun h s B hB ↦ ?_, fun h ↦ ⟨fun i ↦ (he i).aemeasurable, fun s B hB ↦ ?_⟩⟩
  · have hinter_meas : MeasurableSet (⋂ i ∈ s, e i ⁻¹' B i) :=
      Finset.measurableSet_biInter s fun i hi ↦ he i (hB i hi)
    obtain ⟨_, hω₀⟩ := (h.condProb_biInter_eq s hB).exists
    rw [condExp_bot, integral_indicator_fun_one hinter_meas] at hω₀
    simp only [Finset.prod_apply, condExp_bot] at hω₀
    have hprod_real :
        (∏ i ∈ s, ∫ ω, (e i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
          (∏ i ∈ s, P (e i ⁻¹' B i)).toReal := by
      rw [ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i hi ↦ integral_indicator_fun_one (he i (hB i hi))
    rw [hprod_real, measureReal_def] at hω₀
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
      (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top P _)).mp hω₀
  · have hinter_meas : MeasurableSet (⋂ i ∈ s, e i ⁻¹' B i) :=
      Finset.measurableSet_biInter s fun i hi ↦ he i (hB i hi)
    refine Eventually.of_forall fun _ ↦ ?_
    rw [condExp_bot, integral_indicator_fun_one hinter_meas, Finset.prod_apply]
    simp_rw [condExp_bot]
    rw [measureReal_def, h s hB, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i hi ↦ (integral_indicator_fun_one (he i (hB i hi))).symm

/-- On a standard Borel space `Ω` with a finite measure `P`, `IsCondIndepFunFamily` for measurable
random variables `e : ∀ i, Ω → β i` is equivalent to `ProbabilityTheory.iCondIndepFun`. -/
theorem isCondIndepFunFamily_iff_iCondIndepFun {Ω ι : Type*} {m𝒢 mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)]
    (hm𝒢 : m𝒢 ≤ mΩ) {e : ∀ i, Ω → β i} {P : Measure[mΩ] Ω}
    [IsFiniteMeasure P] (he : ∀ i, Measurable (e i)) :
    IsCondIndepFunFamily m𝒢 e P ↔ iCondIndepFun m𝒢 hm𝒢 e P := by
  rw [iCondIndepFun_iff m𝒢 hm𝒢 mβ e he P]
  refine ⟨fun h s g hg ↦ ?_, fun h ↦ ⟨fun i ↦ (he i).aemeasurable, fun s B hB ↦ ?_⟩⟩
  · classical
    let B : ∀ i, Set (β i) := fun i ↦
      if hi : i ∈ s then (MeasurableSpace.measurableSet_comap.mp (hg i hi)).choose else Set.univ
    have hB_meas : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ by
      simp only [B, hi, ↓reduceDIte]
      exact (MeasurableSpace.measurableSet_comap.mp (hg i hi)).choose_spec.1
    have hB_pre : ∀ i ∈ s, e i ⁻¹' B i = g i := fun i hi ↦ by
      simp only [B, hi, ↓reduceDIte]
      exact (MeasurableSpace.measurableSet_comap.mp (hg i hi)).choose_spec.2
    rw [Set.iInter₂_congr fun i hi ↦ (hB_pre i hi).symm,
      Finset.prod_congr rfl fun i hi ↦ by rw [← hB_pre i hi]]
    exact h.condProb_biInter_eq s hB_meas
  · exact h s fun i hi ↦ ⟨B i, hB i hi, rfl⟩

/-! ### 3. Tangent, conditionally independent adapted, and decoupled sequences -/

/-- Two $\mathbb{N}$-indexed sequences `d, e : ℕ → Ω → E` are tangent with respect to `ℱ` and `P`
if `d i` and `e i` are `ℱ (i + 1)`-measurable and share the same conditional law given `ℱ i`. -/
def IsTangentSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (d e : ℕ → Ω → E) (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  (∀ i, Measurable[ℱ (i + 1)] (d i)) ∧ (∀ i, Measurable[ℱ (i + 1)] (e i)) ∧
    ∀ i, CondIdentDistrib (d i) (e i) (ℱ i) (ℱ i) P

/-- Finite-horizon tangency of two `Fin n`-indexed sequences `d, e : Fin n → Ω → E` with respect
to `ℱ : Filtration ℕ mΩ` and `P`. -/
def IsTangentFinSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {n : ℕ}
    (ℱ : Filtration ℕ mΩ) (d e : Fin n → Ω → E) (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  (∀ i : Fin n, Measurable[ℱ (i.val + 1)] (d i)) ∧
    (∀ i : Fin n, Measurable[ℱ (i.val + 1)] (e i)) ∧
    ∀ i : Fin n, CondIdentDistrib (d i) (e i) (ℱ i.val) (ℱ i.val) P

/-- An $\mathbb{N}$-indexed sequence `e : ℕ → Ω → E` is a conditionally independent (`CI`) adapted
sequence with respect to `ℱ` and master sub-$\sigma$-algebra `m𝒢 ≤ mΩ` under `P` if each `e i` is
`ℱ (i + 1)`-measurable, `e` is conditionally independent given `m𝒢`, and for each `i` the
conditional law of `e i` given `ℱ i` coincides with its conditional law given `m𝒢`. -/
def IsCondIndepSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (e : ℕ → Ω → E)
    (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  m𝒢 ≤ mΩ ∧ (∀ i, Measurable[ℱ (i + 1)] (e i)) ∧
    IsCondIndepFunFamily m𝒢 e P ∧ ∀ i, CondIdentDistrib (e i) (e i) (ℱ i) m𝒢 P

/-- Finite-horizon conditionally independent (`CI`) adapted sequence `e : Fin n → Ω → E` with
respect to `ℱ : Filtration ℕ mΩ` and master sub-$\sigma$-algebra `m𝒢 ≤ mΩ` under `P`. -/
def IsCondIndepFinSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {n : ℕ}
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (e : Fin n → Ω → E)
    (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  m𝒢 ≤ mΩ ∧ (∀ i : Fin n, Measurable[ℱ (i.val + 1)] (e i)) ∧
    IsCondIndepFunFamily m𝒢 e P ∧ ∀ i : Fin n, CondIdentDistrib (e i) (e i) (ℱ i.val) m𝒢 P

/-- An $\mathbb{N}$-indexed sequence `e` is a decoupled tangent sequence for `d` with respect to
`ℱ` and master sub-$\sigma$-algebra `m𝒢` under `P` if `(d, e)` is tangent with respect to `ℱ` and
`e` is a conditionally independent adapted sequence given `m𝒢`. -/
def IsDecoupledSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (d e : ℕ → Ω → E)
    (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  IsTangentSeq ℱ d e P ∧ IsCondIndepSeq ℱ m𝒢 e P

/-- Finite-horizon decoupled tangent sequence `(d, e)` on `Fin n` with respect to `ℱ` and master
sub-$\sigma$-algebra `m𝒢` under `P`. -/
def IsDecoupledFinSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {n : ℕ}
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (d e : Fin n → Ω → E)
    (P : Measure[mΩ] Ω := by volume_tac) : Prop :=
  IsTangentFinSeq ℱ d e P ∧ IsCondIndepFinSeq ℱ m𝒢 e P

theorem isTangentSeq_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (d e : ℕ → Ω → E) (P : Measure[mΩ] Ω) :
    IsTangentSeq ℱ d e P ↔
      (∀ i, Measurable[ℱ (i + 1)] (d i)) ∧ (∀ i, Measurable[ℱ (i + 1)] (e i)) ∧
        ∀ i, CondIdentDistrib (d i) (e i) (ℱ i) (ℱ i) P := Iff.rfl

theorem isTangentFinSeq_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {n : ℕ}
    (ℱ : Filtration ℕ mΩ) (d e : Fin n → Ω → E) (P : Measure[mΩ] Ω) :
    IsTangentFinSeq ℱ d e P ↔
      (∀ i : Fin n, Measurable[ℱ (i.val + 1)] (d i)) ∧
        (∀ i : Fin n, Measurable[ℱ (i.val + 1)] (e i)) ∧
        ∀ i : Fin n, CondIdentDistrib (d i) (e i) (ℱ i.val) (ℱ i.val) P := Iff.rfl

theorem isCondIndepSeq_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (e : ℕ → Ω → E) (P : Measure[mΩ] Ω) :
    IsCondIndepSeq ℱ m𝒢 e P ↔
      m𝒢 ≤ mΩ ∧ (∀ i, Measurable[ℱ (i + 1)] (e i)) ∧
        IsCondIndepFunFamily m𝒢 e P ∧ ∀ i, CondIdentDistrib (e i) (e i) (ℱ i) m𝒢 P := Iff.rfl

theorem isCondIndepFinSeq_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {n : ℕ}
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (e : Fin n → Ω → E) (P : Measure[mΩ] Ω) :
    IsCondIndepFinSeq ℱ m𝒢 e P ↔
      m𝒢 ≤ mΩ ∧ (∀ i : Fin n, Measurable[ℱ (i.val + 1)] (e i)) ∧
        IsCondIndepFunFamily m𝒢 e P ∧ ∀ i : Fin n, CondIdentDistrib (e i) (e i) (ℱ i.val) m𝒢 P :=
  Iff.rfl

theorem isDecoupledSeq_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (d e : ℕ → Ω → E) (P : Measure[mΩ] Ω) :
    IsDecoupledSeq ℱ m𝒢 d e P ↔ IsTangentSeq ℱ d e P ∧ IsCondIndepSeq ℱ m𝒢 e P := Iff.rfl

theorem isDecoupledFinSeq_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {n : ℕ}
    (ℱ : Filtration ℕ mΩ) (m𝒢 : MeasurableSpace Ω) (d e : Fin n → Ω → E) (P : Measure[mΩ] Ω) :
    IsDecoupledFinSeq ℱ m𝒢 d e P ↔ IsTangentFinSeq ℱ d e P ∧ IsCondIndepFinSeq ℱ m𝒢 e P :=
  Iff.rfl

@[simp]
theorem isTangentFinSeq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (d e : Fin 0 → Ω → E) (P : Measure[mΩ] Ω) :
    IsTangentFinSeq ℱ d e P := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

@[simp, grind =]
theorem isCondIndepFinSeq_zero {Ω E : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (e : Fin 0 → Ω → E) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] :
    IsCondIndepFinSeq ℱ m𝒢 e P ↔ m𝒢 ≤ mΩ :=
  ⟨fun h ↦ h.1, fun hm𝒢 ↦ ⟨hm𝒢, fun i ↦ Fin.elim0 i,
    isCondIndepFunFamily_of_isEmpty hm𝒢 e P, fun i ↦ Fin.elim0 i⟩⟩

@[simp, grind =]
theorem isDecoupledFinSeq_zero {Ω E : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (ℱ : Filtration ℕ mΩ) (d e : Fin 0 → Ω → E) (P : Measure[mΩ] Ω) [IsFiniteMeasure P] :
    IsDecoupledFinSeq ℱ m𝒢 d e P ↔ m𝒢 ≤ mΩ := by simp [isDecoupledFinSeq_def]

namespace IsTangentSeq
section General
variable {Ω E E' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace E']
  {ℱ : Filtration ℕ mΩ} {d e f : ℕ → Ω → E} {P : Measure[mΩ] Ω}

/-- Stepwise `ℱ (i + 1)`-measurability of `d`. -/
theorem measurable_left (h : IsTangentSeq ℱ d e P) (i : ℕ) : Measurable[ℱ (i + 1)] (d i) := h.1 i
/-- Stepwise `ℱ (i + 1)`-measurability of `e`. -/
theorem measurable_right (h : IsTangentSeq ℱ d e P) (i : ℕ) : Measurable[ℱ (i + 1)] (e i) := h.2.1 i
/-- Stepwise equality of conditional laws `CondIdentDistrib (d i) (e i) (ℱ i) (ℱ i) P`. -/
theorem condIdentDistrib (h : IsTangentSeq ℱ d e P) (i : ℕ) :
    CondIdentDistrib (d i) (e i) (ℱ i) (ℱ i) P := h.2.2 i
/-- Reflexivity of `IsTangentSeq` for any `ℱ (i + 1)`-adapted sequence. -/
protected theorem refl (hd : ∀ i, Measurable[ℱ (i + 1)] (d i)) : IsTangentSeq ℱ d d P :=
  ⟨hd, hd, fun i ↦ CondIdentDistrib.refl (((hd i).mono (ℱ.le (i + 1)) le_rfl).aemeasurable)⟩
/-- Symmetry of `IsTangentSeq`. -/
@[symm]
protected theorem symm (h : IsTangentSeq ℱ d e P) : IsTangentSeq ℱ e d P :=
  ⟨h.measurable_right, h.measurable_left, fun i ↦ (h.condIdentDistrib i).symm⟩
/-- Transitivity of `IsTangentSeq`. -/
protected theorem trans (h₁ : IsTangentSeq ℱ d e P) (h₂ : IsTangentSeq ℱ e f P) :
    IsTangentSeq ℱ d f P :=
  ⟨h₁.measurable_left, h₂.measurable_right,
    fun i ↦ (h₁.condIdentDistrib i).trans (h₂.condIdentDistrib i)⟩
/-- Tangent sequences have identically distributed terms at each index under a finite measure. -/
theorem identDistrib [IsFiniteMeasure P] (h : IsTangentSeq ℱ d e P) (i : ℕ) :
    IdentDistrib (d i) (e i) P P := (h.condIdentDistrib i).identDistrib (ℱ.le i) (ℱ.le i)
/-- Coordinatewise post-composition with measurable maps `g i : E → E'` preserves tangency. -/
theorem comp {g : ℕ → E → E'} (h : IsTangentSeq ℱ d e P) (hg : ∀ i, Measurable (g i)) :
    IsTangentSeq ℱ (fun i ω ↦ g i (d i ω)) (fun i ω ↦ g i (e i ω)) P :=
  ⟨fun i ↦ (hg i).comp (h.measurable_left i), fun i ↦ (hg i).comp (h.measurable_right i),
    fun i ↦ (h.condIdentDistrib i).comp (hg i)⟩
/-- Restricting an $\mathbb{N}$-indexed tangent pair to `Fin n` yields `IsTangentFinSeq`. -/
theorem toFinSeq (h : IsTangentSeq ℱ d e P) (n : ℕ) :
    IsTangentFinSeq ℱ (fun i : Fin n ↦ d i.val) (fun i : Fin n ↦ e i.val) P :=
  ⟨fun i ↦ h.measurable_left i.val, fun i ↦ h.measurable_right i.val,
    fun i ↦ h.condIdentDistrib i.val⟩
end General

section Real
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {d e : ℕ → Ω → ℝ} {P : Measure[mΩ] Ω} [IsFiniteMeasure P]

/-- Transfer of `MemLp` across a real-valued tangent pair. -/
theorem memLp_snd {p : ℝ≥0∞} (h : IsTangentSeq ℱ d e P) {i : ℕ} (hd : MemLp (d i) p P) :
    MemLp (e i) p P := (h.identDistrib i).memLp_snd hd
/-- Transfer of `Integrable` across a real-valued tangent pair. -/
theorem integrable_snd (h : IsTangentSeq ℱ d e P) {i : ℕ} (hd : Integrable (d i) P) :
    Integrable (e i) P := (h.identDistrib i).integrable_snd hd
/-- Equality of expectations across a real-valued tangent pair. -/
theorem integral_eq (h : IsTangentSeq ℱ d e P) (i : ℕ) :
    ∫ ω, d i ω ∂P = ∫ ω, e i ω ∂P := (h.identDistrib i).integral_eq
/-- Equality of variances across a real-valued tangent pair. -/
theorem variance_eq (h : IsTangentSeq ℱ d e P) (i : ℕ) :
    variance (d i) P = variance (e i) P := (h.identDistrib i).variance_eq
/-- Subtracting unconditional expectations preserves `IsTangentSeq`. -/
theorem sub_integral (h : IsTangentSeq ℱ d e P) :
    IsTangentSeq ℱ (fun i ω ↦ d i ω - ∫ ω', d i ω' ∂P)
      (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) P := by
  have heq : (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) = fun i ω ↦ e i ω - ∫ ω', d i ω' ∂P := by
    ext i ω; rw [h.integral_eq i]
  rw [heq]; exact h.comp fun i ↦ measurable_sub_const (∫ ω', d i ω' ∂P)
end Real
end IsTangentSeq

namespace IsTangentFinSeq
section General
variable {Ω E E' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace E']
  {n : ℕ} {ℱ : Filtration ℕ mΩ} {d e f : Fin n → Ω → E} {P : Measure[mΩ] Ω}

/-- Stepwise `ℱ (i.val + 1)`-measurability of `d`. -/
theorem measurable_left (h : IsTangentFinSeq ℱ d e P) (i : Fin n) :
    Measurable[ℱ (i.val + 1)] (d i) := h.1 i
/-- Stepwise `ℱ (i.val + 1)`-measurability of `e`. -/
theorem measurable_right (h : IsTangentFinSeq ℱ d e P) (i : Fin n) :
    Measurable[ℱ (i.val + 1)] (e i) := h.2.1 i
/-- Stepwise equality of conditional laws `CondIdentDistrib (d i) (e i) (ℱ i.val) (ℱ i.val) P`. -/
theorem condIdentDistrib (h : IsTangentFinSeq ℱ d e P) (i : Fin n) :
    CondIdentDistrib (d i) (e i) (ℱ i.val) (ℱ i.val) P := h.2.2 i
/-- Reflexivity of `IsTangentFinSeq` for any `ℱ (i.val + 1)`-adapted finite sequence. -/
protected theorem refl (hd : ∀ i : Fin n, Measurable[ℱ (i.val + 1)] (d i)) :
    IsTangentFinSeq ℱ d d P :=
  ⟨hd, hd, fun i ↦ CondIdentDistrib.refl (((hd i).mono (ℱ.le (i.val + 1)) le_rfl).aemeasurable)⟩
/-- Symmetry of `IsTangentFinSeq`. -/
@[symm]
protected theorem symm (h : IsTangentFinSeq ℱ d e P) : IsTangentFinSeq ℱ e d P :=
  ⟨h.measurable_right, h.measurable_left, fun i ↦ (h.condIdentDistrib i).symm⟩
/-- Transitivity of `IsTangentFinSeq`. -/
protected theorem trans (h₁ : IsTangentFinSeq ℱ d e P) (h₂ : IsTangentFinSeq ℱ e f P) :
    IsTangentFinSeq ℱ d f P :=
  ⟨h₁.measurable_left, h₂.measurable_right,
    fun i ↦ (h₁.condIdentDistrib i).trans (h₂.condIdentDistrib i)⟩
/-- Finite tangent sequences have identically distributed terms under a finite measure. -/
theorem identDistrib [IsFiniteMeasure P] (h : IsTangentFinSeq ℱ d e P) (i : Fin n) :
    IdentDistrib (d i) (e i) P P := (h.condIdentDistrib i).identDistrib (ℱ.le i.val) (ℱ.le i.val)
/-- Coordinatewise post-composition with measurable maps preserves `IsTangentFinSeq`. -/
theorem comp {g : Fin n → E → E'} (h : IsTangentFinSeq ℱ d e P) (hg : ∀ i, Measurable (g i)) :
    IsTangentFinSeq ℱ (fun i ω ↦ g i (d i ω)) (fun i ω ↦ g i (e i ω)) P :=
  ⟨fun i ↦ (hg i).comp (h.measurable_left i), fun i ↦ (hg i).comp (h.measurable_right i),
    fun i ↦ (h.condIdentDistrib i).comp (hg i)⟩
end General

section Real
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {ℱ : Filtration ℕ mΩ}
  {d e : Fin n → Ω → ℝ} {P : Measure[mΩ] Ω} [IsFiniteMeasure P]

/-- Transfer of `MemLp` across a finite real-valued tangent pair. -/
theorem memLp_snd {p : ℝ≥0∞} (h : IsTangentFinSeq ℱ d e P) {i : Fin n} (hd : MemLp (d i) p P) :
    MemLp (e i) p P := (h.identDistrib i).memLp_snd hd
/-- Transfer of `Integrable` across a finite real-valued tangent pair. -/
theorem integrable_snd (h : IsTangentFinSeq ℱ d e P) {i : Fin n} (hd : Integrable (d i) P) :
    Integrable (e i) P := (h.identDistrib i).integrable_snd hd
/-- Equality of expectations across a finite real-valued tangent pair. -/
theorem integral_eq (h : IsTangentFinSeq ℱ d e P) (i : Fin n) :
    ∫ ω, d i ω ∂P = ∫ ω, e i ω ∂P := (h.identDistrib i).integral_eq
/-- Equality of variances across a finite real-valued tangent pair. -/
theorem variance_eq (h : IsTangentFinSeq ℱ d e P) (i : Fin n) :
    variance (d i) P = variance (e i) P := (h.identDistrib i).variance_eq
/-- Subtracting unconditional expectations preserves `IsTangentFinSeq`. -/
theorem sub_integral (h : IsTangentFinSeq ℱ d e P) :
    IsTangentFinSeq ℱ (fun i ω ↦ d i ω - ∫ ω', d i ω' ∂P)
      (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) P := by
  have heq : (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) = fun i ω ↦ e i ω - ∫ ω', d i ω' ∂P := by
    ext i ω; rw [h.integral_eq i]
  rw [heq]; exact h.comp fun i ↦ measurable_sub_const (∫ ω', d i ω' ∂P)
end Real
end IsTangentFinSeq

namespace IsCondIndepSeq
section General
variable {Ω E E' : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace E']
  {ℱ : Filtration ℕ mΩ} {e : ℕ → Ω → E} {P : Measure[mΩ] Ω}

/-- Inclusion `m𝒢 ≤ mΩ` of the master conditioning $\sigma$-algebra. -/
theorem le (h : IsCondIndepSeq ℱ m𝒢 e P) : m𝒢 ≤ mΩ := h.1
/-- Stepwise `ℱ (i + 1)`-measurability of `e i`. -/
theorem measurable (h : IsCondIndepSeq ℱ m𝒢 e P) (i : ℕ) : Measurable[ℱ (i + 1)] (e i) := h.2.1 i
/-- Underlying conditional independence of `e` given `m𝒢`. -/
theorem isCondIndepFunFamily (h : IsCondIndepSeq ℱ m𝒢 e P) : IsCondIndepFunFamily m𝒢 e P :=
  h.2.2.1
/-- Equality of the conditional law of `e i` given `ℱ i` and given `m𝒢`. -/
theorem condIdentDistrib_filtration_master (h : IsCondIndepSeq ℱ m𝒢 e P) (i : ℕ) :
    CondIdentDistrib (e i) (e i) (ℱ i) m𝒢 P := h.2.2.2 i
/-- Coordinatewise post-composition with measurable maps preserves `IsCondIndepSeq`. -/
theorem comp {g : ℕ → E → E'} (h : IsCondIndepSeq ℱ m𝒢 e P) (hg : ∀ i, Measurable (g i)) :
    IsCondIndepSeq ℱ m𝒢 (fun i ω ↦ g i (e i ω)) P :=
  ⟨h.le, fun i ↦ (hg i).comp (h.measurable i), h.isCondIndepFunFamily.comp hg,
    fun i ↦ (h.condIdentDistrib_filtration_master i).comp (hg i)⟩
/-- Restricting an $\mathbb{N}$-indexed `CI` adapted sequence to `Fin n` yields
`IsCondIndepFinSeq`. -/
theorem toFinSeq (h : IsCondIndepSeq ℱ m𝒢 e P) (n : ℕ) :
    IsCondIndepFinSeq ℱ m𝒢 (fun i : Fin n ↦ e i.val) P :=
  ⟨h.le, fun i ↦ h.measurable i.val, h.isCondIndepFunFamily.comp_injective Fin.val_injective,
    fun i ↦ h.condIdentDistrib_filtration_master i.val⟩
end General

/-- Subtracting unconditional expectations preserves `IsCondIndepSeq`. -/
theorem sub_integral {Ω : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → ℝ} {P : Measure[mΩ] Ω} (h : IsCondIndepSeq ℱ m𝒢 e P) :
    IsCondIndepSeq ℱ m𝒢 (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) P :=
  h.comp fun i ↦ measurable_sub_const (∫ ω', e i ω' ∂P)
end IsCondIndepSeq

namespace IsCondIndepFinSeq
section General
variable {Ω E E' : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace E']
  {n : ℕ} {ℱ : Filtration ℕ mΩ} {e : Fin n → Ω → E} {P : Measure[mΩ] Ω}

/-- Inclusion `m𝒢 ≤ mΩ` of the master conditioning $\sigma$-algebra. -/
theorem le (h : IsCondIndepFinSeq ℱ m𝒢 e P) : m𝒢 ≤ mΩ := h.1
/-- Stepwise `ℱ (i.val + 1)`-measurability of `e i`. -/
theorem measurable (h : IsCondIndepFinSeq ℱ m𝒢 e P) (i : Fin n) :
    Measurable[ℱ (i.val + 1)] (e i) := h.2.1 i
/-- Underlying conditional independence of `e` given `m𝒢`. -/
theorem isCondIndepFunFamily (h : IsCondIndepFinSeq ℱ m𝒢 e P) : IsCondIndepFunFamily m𝒢 e P :=
  h.2.2.1
/-- Equality of the conditional law of `e i` given `ℱ i.val` and given `m𝒢`. -/
theorem condIdentDistrib_filtration_master (h : IsCondIndepFinSeq ℱ m𝒢 e P) (i : Fin n) :
    CondIdentDistrib (e i) (e i) (ℱ i.val) m𝒢 P := h.2.2.2 i
/-- Coordinatewise post-composition with measurable maps preserves `IsCondIndepFinSeq`. -/
theorem comp {g : Fin n → E → E'} (h : IsCondIndepFinSeq ℱ m𝒢 e P) (hg : ∀ i, Measurable (g i)) :
    IsCondIndepFinSeq ℱ m𝒢 (fun i ω ↦ g i (e i ω)) P :=
  ⟨h.le, fun i ↦ (hg i).comp (h.measurable i), h.isCondIndepFunFamily.comp hg,
    fun i ↦ (h.condIdentDistrib_filtration_master i).comp (hg i)⟩
end General

/-- Subtracting unconditional expectations preserves `IsCondIndepFinSeq`. -/
theorem sub_integral {Ω : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {n : ℕ} {ℱ : Filtration ℕ mΩ}
    {e : Fin n → Ω → ℝ} {P : Measure[mΩ] Ω} (h : IsCondIndepFinSeq ℱ m𝒢 e P) :
    IsCondIndepFinSeq ℱ m𝒢 (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) P :=
  h.comp fun i ↦ measurable_sub_const (∫ ω', e i ω' ∂P)
end IsCondIndepFinSeq

namespace IsDecoupledSeq
section General
variable {Ω E E' : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace E']
  {ℱ : Filtration ℕ mΩ} {d e : ℕ → Ω → E} {P : Measure[mΩ] Ω}

/-- Underlying tangency `IsTangentSeq ℱ d e P`. -/
theorem isTangentSeq (h : IsDecoupledSeq ℱ m𝒢 d e P) : IsTangentSeq ℱ d e P := h.1
/-- Underlying `CI` adaptedness `IsCondIndepSeq ℱ m𝒢 e P`. -/
theorem isCondIndepSeq (h : IsDecoupledSeq ℱ m𝒢 d e P) : IsCondIndepSeq ℱ m𝒢 e P := h.2
/-- Left-transitivity of `IsDecoupledSeq` along a tangent pair `IsTangentSeq ℱ d d' P`. -/
theorem of_isTangentSeq_left {d' : ℕ → Ω → E} (hd : IsTangentSeq ℱ d d' P)
    (hde : IsDecoupledSeq ℱ m𝒢 d' e P) : IsDecoupledSeq ℱ m𝒢 d e P :=
  ⟨hd.trans hde.isTangentSeq, hde.isCondIndepSeq⟩
/-- Stepwise `ℱ (i + 1)`-measurability of `d i`. -/
theorem measurable_left (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) : Measurable[ℱ (i + 1)] (d i) :=
  h.isTangentSeq.measurable_left i
/-- Stepwise `ℱ (i + 1)`-measurability of `e i`. -/
theorem measurable_right (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) : Measurable[ℱ (i + 1)] (e i) :=
  h.isTangentSeq.measurable_right i
/-- Stepwise equality of conditional laws given `ℱ i`. -/
theorem condIdentDistrib (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) :
    CondIdentDistrib (d i) (e i) (ℱ i) (ℱ i) P := h.isTangentSeq.condIdentDistrib i
/-- Inclusion `m𝒢 ≤ mΩ` of the master conditioning $\sigma$-algebra. -/
theorem le (h : IsDecoupledSeq ℱ m𝒢 d e P) : m𝒢 ≤ mΩ := h.isCondIndepSeq.le
/-- Conditional independence of `e` given `m𝒢`. -/
theorem isCondIndepFunFamily (h : IsDecoupledSeq ℱ m𝒢 d e P) : IsCondIndepFunFamily m𝒢 e P :=
  h.isCondIndepSeq.isCondIndepFunFamily
/-- Stepwise equality of the conditional law of `e i` given `ℱ i` and given `m𝒢`. -/
theorem condIdentDistrib_filtration_master (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) :
    CondIdentDistrib (e i) (e i) (ℱ i) m𝒢 P :=
  h.isCondIndepSeq.condIdentDistrib_filtration_master i
/-- In a decoupled pair `(d, e)`, the conditional law of `d i` given `ℱ i` coincides with the
conditional law of `e i` given `m𝒢`. -/
theorem condIdentDistrib_master (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) :
    CondIdentDistrib (d i) (e i) (ℱ i) m𝒢 P :=
  (h.condIdentDistrib i).trans (h.condIdentDistrib_filtration_master i)
/-- Equality of unconditional marginal laws under a finite measure. -/
theorem identDistrib [IsFiniteMeasure P] (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) :
    IdentDistrib (d i) (e i) P P := h.isTangentSeq.identDistrib i
/-- Coordinatewise post-composition with measurable maps preserves `IsDecoupledSeq`. -/
theorem comp {g : ℕ → E → E'} (h : IsDecoupledSeq ℱ m𝒢 d e P) (hg : ∀ i, Measurable (g i)) :
    IsDecoupledSeq ℱ m𝒢 (fun i ω ↦ g i (d i ω)) (fun i ω ↦ g i (e i ω)) P :=
  ⟨h.isTangentSeq.comp hg, h.isCondIndepSeq.comp hg⟩
/-- Restricting an $\mathbb{N}$-indexed decoupled pair to `Fin n` yields `IsDecoupledFinSeq`. -/
theorem toFinSeq (h : IsDecoupledSeq ℱ m𝒢 d e P) (n : ℕ) :
    IsDecoupledFinSeq ℱ m𝒢 (fun i : Fin n ↦ d i.val) (fun i : Fin n ↦ e i.val) P :=
  ⟨h.isTangentSeq.toFinSeq n, h.isCondIndepSeq.toFinSeq n⟩
end General

section Real
variable {Ω : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
  {d e : ℕ → Ω → ℝ} {P : Measure[mΩ] Ω} [IsFiniteMeasure P]

/-- Transfer of `MemLp` across a real-valued decoupled pair. -/
theorem memLp_snd {p : ℝ≥0∞} (h : IsDecoupledSeq ℱ m𝒢 d e P) {i : ℕ} (hd : MemLp (d i) p P) :
    MemLp (e i) p P := h.isTangentSeq.memLp_snd hd
/-- Transfer of `Integrable` across a real-valued decoupled pair. -/
theorem integrable_snd (h : IsDecoupledSeq ℱ m𝒢 d e P) {i : ℕ} (hd : Integrable (d i) P) :
    Integrable (e i) P := h.isTangentSeq.integrable_snd hd
/-- Equality of expectations across a real-valued decoupled pair. -/
theorem integral_eq (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) :
    ∫ ω, d i ω ∂P = ∫ ω, e i ω ∂P := h.isTangentSeq.integral_eq i
/-- Equality of variances across a real-valued decoupled pair. -/
theorem variance_eq (h : IsDecoupledSeq ℱ m𝒢 d e P) (i : ℕ) :
    variance (d i) P = variance (e i) P := h.isTangentSeq.variance_eq i
/-- Subtracting unconditional expectations preserves `IsDecoupledSeq`. -/
theorem sub_integral (h : IsDecoupledSeq ℱ m𝒢 d e P) :
    IsDecoupledSeq ℱ m𝒢 (fun i ω ↦ d i ω - ∫ ω', d i ω' ∂P)
      (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) P :=
  ⟨h.isTangentSeq.sub_integral, h.isCondIndepSeq.sub_integral⟩
end Real
end IsDecoupledSeq

namespace IsDecoupledFinSeq
section General
variable {Ω E E' : Type*} {m𝒢 mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace E']
  {n : ℕ} {ℱ : Filtration ℕ mΩ} {d e : Fin n → Ω → E} {P : Measure[mΩ] Ω}

/-- Underlying finite tangency `IsTangentFinSeq ℱ d e P`. -/
theorem isTangentFinSeq (h : IsDecoupledFinSeq ℱ m𝒢 d e P) : IsTangentFinSeq ℱ d e P := h.1
/-- Underlying finite `CI` adaptedness `IsCondIndepFinSeq ℱ m𝒢 e P`. -/
theorem isCondIndepFinSeq (h : IsDecoupledFinSeq ℱ m𝒢 d e P) : IsCondIndepFinSeq ℱ m𝒢 e P := h.2
/-- Left-transitivity of `IsDecoupledFinSeq` along a tangent pair `IsTangentFinSeq ℱ d d' P`. -/
theorem of_isTangentFinSeq_left {d' : Fin n → Ω → E} (hd : IsTangentFinSeq ℱ d d' P)
    (hde : IsDecoupledFinSeq ℱ m𝒢 d' e P) : IsDecoupledFinSeq ℱ m𝒢 d e P :=
  ⟨hd.trans hde.isTangentFinSeq, hde.isCondIndepFinSeq⟩
/-- Stepwise `ℱ (i.val + 1)`-measurability of `d i`. -/
theorem measurable_left (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    Measurable[ℱ (i.val + 1)] (d i) := h.isTangentFinSeq.measurable_left i
/-- Stepwise `ℱ (i.val + 1)`-measurability of `e i`. -/
theorem measurable_right (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    Measurable[ℱ (i.val + 1)] (e i) := h.isTangentFinSeq.measurable_right i
/-- Stepwise equality of conditional laws given `ℱ i.val`. -/
theorem condIdentDistrib (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    CondIdentDistrib (d i) (e i) (ℱ i.val) (ℱ i.val) P := h.isTangentFinSeq.condIdentDistrib i
/-- Inclusion `m𝒢 ≤ mΩ` of the master conditioning $\sigma$-algebra. -/
theorem le (h : IsDecoupledFinSeq ℱ m𝒢 d e P) : m𝒢 ≤ mΩ := h.isCondIndepFinSeq.le
/-- Conditional independence of `e` given `m𝒢`. -/
theorem isCondIndepFunFamily (h : IsDecoupledFinSeq ℱ m𝒢 d e P) : IsCondIndepFunFamily m𝒢 e P :=
  h.isCondIndepFinSeq.isCondIndepFunFamily
/-- Stepwise equality of the conditional law of `e i` given `ℱ i.val` and given `m𝒢`. -/
theorem condIdentDistrib_filtration_master (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    CondIdentDistrib (e i) (e i) (ℱ i.val) m𝒢 P :=
  h.isCondIndepFinSeq.condIdentDistrib_filtration_master i
/-- In a finite decoupled pair `(d, e)`, the conditional law of `d i` given `ℱ i.val` coincides
with the conditional law of `e i` given `m𝒢`. -/
theorem condIdentDistrib_master (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    CondIdentDistrib (d i) (e i) (ℱ i.val) m𝒢 P :=
  (h.condIdentDistrib i).trans (h.condIdentDistrib_filtration_master i)
/-- Equality of unconditional marginal laws under a finite measure. -/
theorem identDistrib [IsFiniteMeasure P] (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    IdentDistrib (d i) (e i) P P := h.isTangentFinSeq.identDistrib i
/-- Coordinatewise post-composition with measurable maps preserves `IsDecoupledFinSeq`. -/
theorem comp {g : Fin n → E → E'} (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (hg : ∀ i, Measurable (g i)) :
    IsDecoupledFinSeq ℱ m𝒢 (fun i ω ↦ g i (d i ω)) (fun i ω ↦ g i (e i ω)) P :=
  ⟨h.isTangentFinSeq.comp hg, h.isCondIndepFinSeq.comp hg⟩
end General

section Real
variable {Ω : Type*} {m𝒢 mΩ : MeasurableSpace Ω} {n : ℕ} {ℱ : Filtration ℕ mΩ}
  {d e : Fin n → Ω → ℝ} {P : Measure[mΩ] Ω} [IsFiniteMeasure P]

/-- Transfer of `MemLp` across a finite real-valued decoupled pair. -/
theorem memLp_snd {p : ℝ≥0∞} (h : IsDecoupledFinSeq ℱ m𝒢 d e P) {i : Fin n}
    (hd : MemLp (d i) p P) : MemLp (e i) p P := h.isTangentFinSeq.memLp_snd hd
/-- Transfer of `Integrable` across a finite real-valued decoupled pair. -/
theorem integrable_snd (h : IsDecoupledFinSeq ℱ m𝒢 d e P) {i : Fin n} (hd : Integrable (d i) P) :
    Integrable (e i) P := h.isTangentFinSeq.integrable_snd hd
/-- Equality of expectations across a finite real-valued decoupled pair. -/
theorem integral_eq (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    ∫ ω, d i ω ∂P = ∫ ω, e i ω ∂P := h.isTangentFinSeq.integral_eq i
/-- Equality of variances across a finite real-valued decoupled pair. -/
theorem variance_eq (h : IsDecoupledFinSeq ℱ m𝒢 d e P) (i : Fin n) :
    variance (d i) P = variance (e i) P := h.isTangentFinSeq.variance_eq i
/-- Subtracting unconditional expectations preserves `IsDecoupledFinSeq`. -/
theorem sub_integral (h : IsDecoupledFinSeq ℱ m𝒢 d e P) :
    IsDecoupledFinSeq ℱ m𝒢 (fun i ω ↦ d i ω - ∫ ω', d i ω' ∂P)
      (fun i ω ↦ e i ω - ∫ ω', e i ω' ∂P) P :=
  ⟨h.isTangentFinSeq.sub_integral, h.isCondIndepFinSeq.sub_integral⟩
end Real
end IsDecoupledFinSeq

/-! ### 4. Concrete positive and separating discrete-coin benchmark witnesses -/

/-- Product uniform fair-coin probability measure on `Bool × Bool`, used for positive and
separating decoupling benchmark witnesses. -/
def decouplingCoinPairMeasure : Measure (Bool × Bool) :=
  ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)).prod
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true))

theorem decouplingCoinPairMeasure_def :
    decouplingCoinPairMeasure =
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)).prod
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) := by
  rw [decouplingCoinPairMeasure]

private lemma singleCoin_apply (B : Set Bool) :
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) B =
      (2 : ℝ≥0∞)⁻¹ * (B.indicator 1 false + B.indicator 1 true) := by
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet B), mul_add]

private instance instIsProbSingleCoin :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) where
  measure_univ := by rw [singleCoin_apply]; norm_num [ENNReal.inv_mul_cancel]

/-- `decouplingCoinPairMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureDecouplingCoinPairMeasure :
    IsProbabilityMeasure decouplingCoinPairMeasure := by
  rw [decouplingCoinPairMeasure_def]; infer_instance

/-- Natural two-step coin filtration on `Bool × Bool`: `⊥` at time `0`, the first-coordinate
$\sigma$-algebra at time `1`, and the full $\sigma$-algebra on `Bool × Bool` for times `≥ 2`. -/
def decouplingCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl
  le' := fun
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl

@[simp] theorem decouplingCoinFiltration_zero : decouplingCoinFiltration 0 = ⊥ := by
  simp [decouplingCoinFiltration]
@[simp] theorem decouplingCoinFiltration_one :
    decouplingCoinFiltration 1 = MeasurableSpace.comap Prod.fst inferInstance := by
  simp [decouplingCoinFiltration]
@[simp] theorem decouplingCoinFiltration_add_two (k : ℕ) :
    decouplingCoinFiltration (k + 2) = (inferInstance : MeasurableSpace (Bool × Bool)) := by
  simp [decouplingCoinFiltration]

private lemma decouplingCoinPairMeasure_prod (A B : Set Bool) :
    decouplingCoinPairMeasure (A ×ˢ B) =
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) A *
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) B := by
  rw [decouplingCoinPairMeasure_def, Measure.prod_prod]

private lemma decouplingCoinPairMeasure_singleton (a b : Bool) :
    decouplingCoinPairMeasure {(a, b)} = (4 : ℝ≥0∞)⁻¹ := by
  have hsing : ({(a, b)} : Set (Bool × Bool)) = ({a} : Set Bool) ×ˢ ({b} : Set Bool) := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hsing, decouplingCoinPairMeasure_prod, singleCoin_apply, singleCoin_apply]
  cases a <;> cases b <;> norm_num [Set.indicator] <;> rw [← ENNReal.mul_inv] <;> norm_num

private lemma decouplingCoinPairMeasure_fst_true :
    decouplingCoinPairMeasure (Prod.fst ⁻¹' ({true} : Set Bool)) = (2 : ℝ≥0∞)⁻¹ := by
  have hset : Prod.fst ⁻¹' ({true} : Set Bool) = ({true} : Set Bool) ×ˢ (Set.univ : Set Bool) := by
    ext ⟨x, y⟩; simp
  rw [hset, decouplingCoinPairMeasure_prod, measure_univ, mul_one, singleCoin_apply]
  norm_num [Set.indicator]

/-- Separating benchmark witness 1: on `(Bool × Bool, decouplingCoinPairMeasure)` with filtration
`decouplingCoinFiltration`, there exist `ℱ (i + 1)`-adapted sequences `d, e` on `Fin 2` with
identical unconditional marginals `IdentDistrib (d i) (e i)` at every step `i`, yet failing
`IsTangentFinSeq`. -/
theorem exists_identDistrib_not_isTangentFinSeq :
    ∃ d e : Fin 2 → Bool × Bool → Bool,
      (∀ i : Fin 2, Measurable[decouplingCoinFiltration (i.val + 1)] (d i)) ∧
      (∀ i : Fin 2, Measurable[decouplingCoinFiltration (i.val + 1)] (e i)) ∧
      (∀ i : Fin 2, IdentDistrib (d i) (e i) decouplingCoinPairMeasure decouplingCoinPairMeasure) ∧
      ¬ IsTangentFinSeq decouplingCoinFiltration d e decouplingCoinPairMeasure := by
  let d : Fin 2 → Bool × Bool → Bool := ![Prod.fst, Prod.fst]
  let e : Fin 2 → Bool × Bool → Bool := ![Prod.fst, Prod.snd]
  refine ⟨d, e, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _ | i, hi⟩
    · change Measurable[decouplingCoinFiltration 1] Prod.fst
      rw [decouplingCoinFiltration_one]; exact Measurable.of_comap_le le_rfl
    · exact measurable_fst
    · omega
  · rintro ⟨_ | _ | i, hi⟩
    · change Measurable[decouplingCoinFiltration 1] Prod.fst
      rw [decouplingCoinFiltration_one]; exact Measurable.of_comap_le le_rfl
    · exact measurable_snd
    · omega
  · rintro ⟨_ | _ | i, hi⟩
    · exact IdentDistrib.refl measurable_fst.aemeasurable
    · refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, ?_⟩
      change decouplingCoinPairMeasure.map Prod.fst = decouplingCoinPairMeasure.map Prod.snd
      ext B hB
      rw [Measure.map_apply measurable_fst hB, Measure.map_apply measurable_snd hB]
      have h1 : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set Bool) := by ext ⟨x, y⟩; simp
      have h2 : Prod.snd ⁻¹' B = (Set.univ : Set Bool) ×ˢ B := by ext ⟨x, y⟩; simp
      rw [h1, h2, decouplingCoinPairMeasure_prod, decouplingCoinPairMeasure_prod,
        measure_univ, mul_one, one_mul]
    · omega
  · intro htan
    have hcid : decouplingCoinPairMeasure⟦Prod.fst ⁻¹' {true} | decouplingCoinFiltration 1⟧
        =ᵐ[decouplingCoinPairMeasure]
          decouplingCoinPairMeasure⟦Prod.snd ⁻¹' {true} | decouplingCoinFiltration 1⟧ :=
      (htan.condIdentDistrib 1).condProb_preimage_eq (B := {true}) MeasurableSet.of_discrete
    let S : Set (Bool × Bool) := Prod.fst ⁻¹' ({true} : Set Bool)
    have hS_m1 : MeasurableSet[decouplingCoinFiltration 1] S := by
      rw [decouplingCoinFiltration_one]; exact ⟨{true}, MeasurableSet.of_discrete, rfl⟩
    have hS_m : MeasurableSet S := MeasurableSet.of_discrete
    have hint_eq := setIntegral_congr_ae hS_m (hcid.mono fun _ hω _ ↦ hω)
    have hL :
        ∫ ω in S, (decouplingCoinPairMeasure⟦Prod.fst ⁻¹' {true} | decouplingCoinFiltration 1⟧) ω
          ∂decouplingCoinPairMeasure = 1 / 2 := by
      rw [setIntegral_condExp (decouplingCoinFiltration.le 1)
        ((integrable_const (1 : ℝ)).indicator hS_m) hS_m1,
        setIntegral_indicator hS_m, Set.inter_self, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, decouplingCoinPairMeasure_fst_true]
      norm_num
    have hR :
        ∫ ω in S, (decouplingCoinPairMeasure⟦Prod.snd ⁻¹' {true} | decouplingCoinFiltration 1⟧) ω
          ∂decouplingCoinPairMeasure = 1 / 4 := by
      rw [setIntegral_condExp (decouplingCoinFiltration.le 1)
        ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete) hS_m1,
        setIntegral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
        mul_one, measureReal_def]
      have hinter : S ∩ Prod.snd ⁻¹' ({true} : Set Bool) = {(true, true)} := by
        ext ⟨x, y⟩; simp [S, Prod.ext_iff]
      rw [hinter, decouplingCoinPairMeasure_singleton]
      norm_num
    linarith

/-- Separating benchmark witness 2: on `(Bool × Bool, decouplingCoinPairMeasure)` with filtration
`decouplingCoinFiltration`, there exists `d : Fin 2 → Bool × Bool → Bool` with `d 0 ≠ d 1`
satisfying `IsTangentFinSeq decouplingCoinFiltration d d` while failing
`IsCondIndepFinSeq decouplingCoinFiltration ⊥ d`. -/
theorem exists_isTangentFinSeq_not_isCondIndepFinSeq :
    ∃ d : Fin 2 → Bool × Bool → Bool,
      d 0 ≠ d 1 ∧
      IsTangentFinSeq decouplingCoinFiltration d d decouplingCoinPairMeasure ∧
      ¬ IsCondIndepFinSeq decouplingCoinFiltration ⊥ d decouplingCoinPairMeasure := by
  let d : Fin 2 → Bool × Bool → Bool := ![Prod.fst, fun ω ↦ ω.1 && ω.2]
  have hand_meas : Measurable (fun ω : Bool × Bool ↦ ω.1 && ω.2) := by
    classical
    intro B _
    have hB : (fun ω : Bool × Bool ↦ ω.1 && ω.2) ⁻¹' B =
        (if true ∈ B then ({true} : Set Bool) ×ˢ ({true} : Set Bool) else ∅) ∪
        (if false ∈ B then
          (({false} : Set Bool) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({false} : Set Bool)) else ∅) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hB]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
      · exact MeasurableSet.empty
    · split_ifs
      · exact (MeasurableSet.of_discrete.prod MeasurableSet.univ).union
          (MeasurableSet.univ.prod MeasurableSet.of_discrete)
      · exact MeasurableSet.empty
  have hd_meas : ∀ i : Fin 2, Measurable[decouplingCoinFiltration (i.val + 1)] (d i) := by
    rintro ⟨_ | _ | i, hi⟩
    · change Measurable[decouplingCoinFiltration 1] Prod.fst
      rw [decouplingCoinFiltration_one]; exact Measurable.of_comap_le le_rfl
    · exact hand_meas
    · omega
  have hd_amb : ∀ i : Fin 2, Measurable (d i) := by
    rintro ⟨_ | _ | i, hi⟩
    · exact measurable_fst
    · exact hand_meas
    · omega
  refine ⟨d, fun h_eq ↦ by simpa [d] using congrFun h_eq (true, false),
    IsTangentFinSeq.refl hd_meas, fun hci ↦ ?_⟩
  have hindep : iIndepFun d decouplingCoinPairMeasure :=
    (isCondIndepFunFamily_bot_iff_iIndepFun hd_amb).mp hci.isCondIndepFunFamily
  have hmul := hindep.measure_inter_preimage_eq_mul ({0, 1} : Finset (Fin 2))
    (sets := fun _ ↦ ({true} : Set Bool)) (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hmul
  have hd0 : d 0 = Prod.fst := rfl
  have hd1 : d 1 ⁻¹' ({true} : Set Bool) = {(true, true)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp [d]
  have hinter : d 0 ⁻¹' ({true} : Set Bool) ∩ d 1 ⁻¹' ({true} : Set Bool) = {(true, true)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp [d]
  rw [hinter, hd1, hd0, decouplingCoinPairMeasure_fst_true,
    decouplingCoinPairMeasure_singleton] at hmul
  have hreal := congrArg ENNReal.toReal hmul
  norm_num [ENNReal.toReal_mul] at hreal

/-- Positive non-degenerate benchmark witness: the two independent coin coordinates on
`(Bool × Bool, decouplingCoinPairMeasure)` form a non-constant self-decoupled sequence
`IsDecoupledFinSeq decouplingCoinFiltration ⊥ e e`. -/
theorem exists_nontrivial_isDecoupledFinSeq :
    ∃ e : Fin 2 → Bool × Bool → Bool,
      e 0 ≠ e 1 ∧
      IsDecoupledFinSeq decouplingCoinFiltration ⊥ e e decouplingCoinPairMeasure := by
  let e : Fin 2 → Bool × Bool → Bool := ![Prod.fst, Prod.snd]
  have he_meas : ∀ i : Fin 2, Measurable[decouplingCoinFiltration (i.val + 1)] (e i) := by
    rintro ⟨_ | _ | i, hi⟩
    · change Measurable[decouplingCoinFiltration 1] Prod.fst
      rw [decouplingCoinFiltration_one]; exact Measurable.of_comap_le le_rfl
    · exact measurable_snd
    · omega
  have he_amb : ∀ i : Fin 2, Measurable (e i) := fun i ↦
    (he_meas i).mono (decouplingCoinFiltration.le (i.val + 1)) le_rfl
  refine ⟨e, fun h_eq ↦ by simpa [e] using congrFun h_eq (true, false),
    IsTangentFinSeq.refl he_meas, bot_le, he_meas, ?_, ?_⟩
  · classical
    rw [isCondIndepFunFamily_bot_iff_iIndepFun he_amb,
      iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s B _
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · obtain rfl : s = {0, 1} := by ext k; fin_cases k <;> simp [h0, h1]
      rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
        Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      have hprod_set : e 0 ⁻¹' B 0 ∩ e 1 ⁻¹' B 1 = B 0 ×ˢ B 1 := by ext ⟨x, y⟩; simp [e]
      have he0 : e 0 ⁻¹' B 0 = B 0 ×ˢ Set.univ := by ext ⟨x, y⟩; simp [e]
      have he1 : e 1 ⁻¹' B 1 = Set.univ ×ˢ B 1 := by ext ⟨x, y⟩; simp [e]
      rw [hprod_set, he0, he1, decouplingCoinPairMeasure_prod, decouplingCoinPairMeasure_prod,
        decouplingCoinPairMeasure_prod, measure_univ]
      simp
    · obtain rfl : s = {0} := by ext k; fin_cases k <;> simp [h0, h1]
      simp
    · obtain rfl : s = {1} := by ext k; fin_cases k <;> simp [h0, h1]
      simp
    · obtain rfl : s = ∅ := by ext k; fin_cases k <;> simp [h0, h1]
      simp
  · rintro ⟨_ | _ | i, hi⟩
    · exact CondIdentDistrib.refl measurable_fst.aemeasurable
    · refine ⟨measurable_snd.aemeasurable, measurable_snd.aemeasurable, fun B hB ↦ ?_⟩
      have hindep : Indep (MeasurableSpace.comap Prod.snd inferInstance)
          (decouplingCoinFiltration 1) decouplingCoinPairMeasure := by
        rw [decouplingCoinFiltration_one, Indep_iff]
        rintro _ _ ⟨B₂, _, rfl⟩ ⟨B₁, _, rfl⟩
        have h12 : Prod.snd ⁻¹' B₂ ∩ Prod.fst ⁻¹' B₁ = B₁ ×ˢ B₂ := by
          ext ⟨x, y⟩; simp [and_comm]
        have h1 : Prod.fst ⁻¹' B₁ = B₁ ×ˢ (Set.univ : Set Bool) := by ext ⟨x, y⟩; simp
        have h2 : Prod.snd ⁻¹' B₂ = (Set.univ : Set Bool) ×ˢ B₂ := by ext ⟨x, y⟩; simp
        rw [h12, h1, h2, decouplingCoinPairMeasure_prod, decouplingCoinPairMeasure_prod,
          decouplingCoinPairMeasure_prod, measure_univ, mul_one, one_mul, mul_comm]
      have hsm : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
          ((Prod.snd ⁻¹' B).indicator fun _ : Bool × Bool ↦ (1 : ℝ)) :=
        stronglyMeasurable_const.indicator ⟨B, hB, rfl⟩
      exact (condExp_indep_eq measurable_snd.comap_le (decouplingCoinFiltration.le 1) hsm
        hindep).trans (Eventually.of_forall fun _ ↦ by simp [e, condExp_bot])
    · omega

end PaperLib.ProbabilityTheory
