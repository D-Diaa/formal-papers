module

public import PaperLib.Analysis.HarmonicAnalysis.AlmostPeriodicSemihypergroup
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Introversion Operators, Arens Regularity, and Measure Convolution on Semihypergroups

Let $K$ be a locally compact Hausdorff Borel space equipped with a semitopological semihypergroup
convolution on `MeasureTheory.ConeMeasure K` whose Dirac convolutions are probability measures.
This module develops left and right introversion operators on $\mathrm{AP}(K)$, the left and right
Arens products on $\mathrm{AP}(K)^*$, Arens regularity of $\mathrm{AP}(K)$ via Hahn–Banach
weak*-density and the Arzelà–Ascoli theorem, the canonical Jordan decomposition of regular complex
Borel measures in `MeasureTheory.VectorMeasure.regularSubmodule K ℂ`, the $\mathbb{C}$-bilinear
convolution algebra structure on regular complex Borel measures, and the algebra homomorphism
property of measure evaluation into $\mathrm{AP}(K)^*$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `HarmonicAnalysis.leftIntrovert`, `HarmonicAnalysis.rightIntrovert`,
  `HarmonicAnalysis.leftIntrovert_leftIntrovert`: left and right introversion operators on
  $\mathrm{AP}(K)$ and their composition law.
- `HarmonicAnalysis.arensLeftMul`, `HarmonicAnalysis.arensRightMul`,
  `HarmonicAnalysis.arensLeftMul_assoc`, `HarmonicAnalysis.arensLeftMul_eq_arensRightMul`:
  associativity and Arens regularity of the Arens products on $\mathrm{AP}(K)^*$.
- `HarmonicAnalysis.measureEval`, `HarmonicAnalysis.coneMeasureEval`,
  `HarmonicAnalysis.coneMeasureEval_eq_measureEval`,
  `HarmonicAnalysis.coneMeasureEval_arensLeftMul_coneMeasureEval`: evaluation functionals on
  $\mathrm{AP}(K)$ induced by regular measures and intertwining with positive convolution.
- `HarmonicAnalysis.jordanConeDecomp`, `HarmonicAnalysis.jordanConeDecomp_spec`,
  `HarmonicAnalysis.measureConv`, `HarmonicAnalysis.measureConvLM`,
  `HarmonicAnalysis.measureConv_toRegularSubmodule`, `HarmonicAnalysis.measureConv_assoc`,
  `HarmonicAnalysis.measureEval_arensLeftMul_measureEval`: Jordan decomposition into four positive
  regular measures, $\mathbb{C}$-bilinear associative convolution on $M(K)$, and the Arens-product
  homomorphism property of measure evaluation.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace HarmonicAnalysis

/-! ### Part 1: Introversion Operators and Arens Regularity of `AP(K)` -/

section IntroversionAndArens

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  [LocallyCompactSpace K] [T2Space K] [BorelSpace K] [SemitopologicalSemihypergroup K]
  (hprob : DiracProb K)

omit [LocallyCompactSpace K] [T2Space K] in
private lemma integrable_bc (f : K →ᵇ ℂ) (ρ : Measure K) [IsFiniteMeasure ρ] :
    Integrable f ρ :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)

instance instCompleteSpaceAP : CompleteSpace (AP hprob) :=
  (isClosed_AP hprob).completeSpace_coe

/-- Left translation `L_x` restricted to `AP hprob`. -/
@[expose] def leftTranslateAP (x : K) (f : AP hprob) : AP hprob :=
  ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩

/-- Right translation `R_y` restricted to `AP hprob`. -/
@[expose] def rightTranslateAP (y : K) (f : AP hprob) : AP hprob :=
  ⟨rightTranslate hprob y f.1, rightTranslate_mem_AP hprob f.2 y⟩

/-- Left translation `L_x` on `AP hprob` as a continuous linear operator. -/
@[expose] def leftTranslateAPCLM (x : K) : (AP hprob) →L[ℂ] (AP hprob) :=
  LinearMap.mkContinuous
    { toFun := leftTranslateAP hprob x
      map_add' := fun f g ↦ Subtype.ext (leftTranslate_add hprob x f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (leftTranslate_smul hprob x c f.1) }
    1 (fun f ↦ (norm_leftTranslate_le hprob x f.1).trans_eq (one_mul _).symm)

/-- Right translation `R_y` on `AP hprob` as a continuous linear operator. -/
@[expose] def rightTranslateAPCLM (y : K) : (AP hprob) →L[ℂ] (AP hprob) :=
  LinearMap.mkContinuous
    { toFun := rightTranslateAP hprob y
      map_add' := fun f g ↦ Subtype.ext (rightTranslate_add hprob y f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (rightTranslate_smul hprob y c f.1) }
    1 (fun f ↦ (norm_rightTranslate_le hprob y f.1).trans_eq (one_mul _).symm)

private lemma integrable_translateAP {φ : K → AP hprob}
    (hcont : Continuous fun ζ : K ↦ (φ ζ).1)
    (hcomp : IsCompact (closure (Set.range fun ζ : K ↦ (φ ζ).1)))
    {B : ℝ} (hbound : ∀ ζ : K, ‖(φ ζ).1‖ ≤ B) (ρ : Measure K) [IsFiniteMeasure ρ] :
    Integrable φ ρ := by
  let S0 : Set (AP hprob) :=
    (Subtype.val : AP hprob → K →ᵇ ℂ) ⁻¹' closure (Set.range fun ζ : K ↦ (φ ζ).1)
  have hS0 : IsCompact S0 :=
    (isClosed_AP hprob).isClosedEmbedding_subtypeVal.isCompact_preimage hcomp
  have _ : CompactSpace S0 := isCompact_iff_compactSpace.mp hS0
  have _ : SecondCountableTopology S0 := inferInstance
  let φS0 : K → S0 := fun ζ ↦ ⟨φ ζ, subset_closure ⟨ζ, rfl⟩⟩
  have hφS0 : Continuous φS0 := (continuous_induced_rng.mpr hcont).subtype_mk _
  exact Integrable.of_bound
    ((continuous_subtype_val : Continuous (Subtype.val : S0 → AP hprob)).comp_aestronglyMeasurable
      hφS0.aestronglyMeasurable)
    B (Eventually.of_forall hbound)

/-- The left-translate orbit `ζ ↦ L_ζ f` of `f ∈ AP(K)` is Bochner integrable with respect to
any finite Borel measure `ρ`. -/
lemma integrable_leftTranslateAP (f : AP hprob) (ρ : Measure K)
    [IsFiniteMeasure ρ] : Integrable (fun ζ : K ↦ leftTranslateAP hprob ζ f) ρ := by
  have hcont : Continuous fun ζ : K ↦ (leftTranslateAP hprob ζ f).1 := (AP_le_UC hprob f.2).1
  have hcomp : IsCompact (closure (Set.range fun ζ : K ↦ (leftTranslateAP hprob ζ f).1)) := f.2.1
  exact integrable_translateAP hprob hcont hcomp (fun ζ ↦ norm_leftTranslate_le hprob ζ f.1) ρ

/-- The right-translate orbit `ζ ↦ R_ζ f` of `f ∈ AP(K)` is Bochner integrable with respect to
any finite Borel measure `ρ`. -/
lemma integrable_rightTranslateAP (f : AP hprob) (ρ : Measure K)
    [IsFiniteMeasure ρ] : Integrable (fun ζ : K ↦ rightTranslateAP hprob ζ f) ρ := by
  have hcont : Continuous fun ζ : K ↦ (rightTranslateAP hprob ζ f).1 := (AP_le_UC hprob f.2).2
  have hcomp : IsCompact (closure (Set.range fun ζ : K ↦ (rightTranslateAP hprob ζ f).1)) := f.2.2
  exact integrable_translateAP hprob hcont hcomp (fun ζ ↦ norm_rightTranslate_le hprob ζ f.1) ρ

/-- Integrating the left-translate orbit `ζ ↦ L_ζ f` against `δ_s * δ_t` yields `L_t (L_s f)`. -/
lemma integral_leftTranslateAP_conv_dirac (s t : K) (f : AP hprob) :
    (∫ ζ, leftTranslateAP hprob ζ f
        ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K)) =
      leftTranslateAP hprob t (leftTranslateAP hprob s f) := by
  have _ : Nonempty K := ⟨s⟩; apply Subtype.ext; ext y
  change ((AP hprob).subtypeL
    (∫ ζ, leftTranslateAP hprob ζ f
      ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K))) y =
    leftTranslate hprob t (leftTranslate hprob s f.1) y
  rw [← (AP hprob).subtypeL.integral_comp_comm (integrable_leftTranslateAP hprob f _)]
  change (BoundedContinuousFunction.evalCLM ℂ (y : K))
    (∫ x, leftTranslate hprob x f.1
      ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K)) = _
  rw [← (BoundedContinuousFunction.evalCLM ℂ (y : K)).integral_comp_comm
      (integrable_of_compact_closure_range (AP_le_UC hprob f.2).1 f.2.1
        (fun ζ ↦ norm_leftTranslate_le hprob ζ f.1) _)]
  exact integral_leftTranslate_conv_dirac hprob s t y f.1

/-- Integrating the right-translate orbit `ζ ↦ R_ζ f` against `δ_s * δ_t` yields
`R_s (R_t f)`. -/
lemma integral_rightTranslateAP_conv_dirac (s t : K) (f : AP hprob) :
    (∫ ζ, rightTranslateAP hprob ζ f
        ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K)) =
      rightTranslateAP hprob s (rightTranslateAP hprob t f) := by
  have _ : Nonempty K := ⟨s⟩; apply Subtype.ext; ext x
  change ((AP hprob).subtypeL
    (∫ ζ, rightTranslateAP hprob ζ f
      ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K))) x =
    rightTranslate hprob s (rightTranslate hprob t f.1) x
  rw [← (AP hprob).subtypeL.integral_comp_comm (integrable_rightTranslateAP hprob f _)]
  change (BoundedContinuousFunction.evalCLM ℂ (x : K))
    (∫ ζ, rightTranslate hprob ζ f.1
      ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac t) : Measure K)) = _
  rw [← (BoundedContinuousFunction.evalCLM ℂ (x : K)).integral_comp_comm
      (integrable_of_compact_closure_range (AP_le_UC hprob f.2).2 f.2.2
        (fun ζ ↦ norm_rightTranslate_le hprob ζ f.1) _)]
  exact integral_rightTranslate_conv_dirac hprob s t x f.1

private def evalOrbCLM (ω : StrongDual ℂ (AP hprob)) (tr : K → AP hprob →L[ℂ] AP hprob)
    (htr_cont : ∀ h : AP hprob, Continuous fun x ↦ tr x h)
    (htr_norm : ∀ x (h : AP hprob), ‖tr x h‖ ≤ ‖h‖) : AP hprob →L[ℂ] (K →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ω (tr x h))
        (ω.continuous.comp (htr_cont h)) (‖ω‖ * ‖h‖)
        (fun x ↦ (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left (htr_norm x h) (norm_nonneg ω)))
      map_add' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ by
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply, map_add]
      map_smul' := fun _ _ ↦ BoundedContinuousFunction.ext fun _ ↦ by
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply, map_smul,
          RingHom.id_apply, smul_eq_mul] }
    ‖ω‖ (fun h ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (norm_nonneg ω) (norm_nonneg h))
      (fun x ↦ (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left (htr_norm x h) (norm_nonneg ω))))

private lemma norm_le_of_mem_closure_range {α E : Type*} [NormedAddCommGroup E]
    {φ : α → E} {B : ℝ} (hB : ∀ x : α, ‖φ x‖ ≤ B) {g : E} (hg : g ∈ closure (Set.range φ)) :
    ‖g‖ ≤ B :=
  ((isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr
    (by rintro _ ⟨x, rfl⟩; exact hB x)) hg

private lemma isCompact_closure_range_eval_orb (ω : StrongDual ℂ (AP hprob))
    {B0 : ℝ} (hB0 : 0 ≤ B0) {S0 : Set (AP hprob)}
    (hS0_comp : IsCompact S0) (hS0_bound : ∀ g ∈ S0, ‖g‖ ≤ B0) (orb : C(K, S0))
    {U : K → (AP hprob) →L[ℂ] (AP hprob)} (hU_norm : ∀ y : K, ‖U y‖ ≤ 1)
    {ψ : K → K →ᵇ ℂ} (hψ : ∀ y s : K, ψ y s = ω (U y (orb s).1)) :
    IsCompact (closure (Set.range ψ)) := by
  have : CompactSpace S0 := isCompact_iff_compactSpace.mp hS0_comp
  let Φ : K → (S0 →ᵇ ℂ) := fun y ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun h : S0 ↦ ω (U y h.1))
    (ω.continuous.comp ((U y).continuous.comp continuous_subtype_val)) (‖ω‖ * B0)
    (fun h ↦ (ω.le_opNorm (U y h.1)).trans (mul_le_mul_of_nonneg_left
      (((U y).le_opNorm h.1).trans ((mul_le_of_le_one_left (norm_nonneg _) (hU_norm y)).trans
        (hS0_bound h.1 h.2))) (norm_nonneg ω)))
  have hArzela : IsCompact (closure (Set.range Φ)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℂ) (‖ω‖ * B0)) (isCompact_closedBall 0 _) (Set.range Φ)
      (by rintro _ h ⟨y, rfl⟩; rw [mem_closedBall_zero_iff]
          exact (BoundedContinuousFunction.norm_coe_le_norm (Φ y) h).trans
            (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
              (mul_nonneg (norm_nonneg ω) hB0) _)) ?_
    intro h₀; rw [Metric.equicontinuousAt_iff]; intro ε hε; by_cases hω0 : ‖ω‖ = 0
    · refine ⟨ε + 1, by positivity, fun h _ ⟨_, y, rfl⟩ ↦ ?_⟩
      have h0 : ω = 0 := norm_le_zero_iff (a := ω).mp hω0.le
      dsimp only [Φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]; rw [h0]; simpa using hε
    · have hω_pos : 0 < ‖ω‖ := lt_of_le_of_ne (norm_nonneg ω) (Ne.symm hω0)
      refine ⟨ε / ‖ω‖, div_pos hε hω_pos, fun h hh ⟨_, y, rfl⟩ ↦ ?_⟩
      dsimp only [Φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [dist_eq_norm]
      calc ‖ω (U y h₀.1) - ω (U y h.1)‖ = ‖ω (U y (h₀.1 - h.1))‖ := by rw [← map_sub, ← map_sub]
        _ ≤ ‖ω‖ * (‖U y‖ * ‖h₀.1 - h.1‖) :=
            (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((U y).le_opNorm _) (norm_nonneg ω))
        _ ≤ ‖ω‖ * (1 * dist h h₀) := by
            rw [dist_comm h h₀, Subtype.dist_eq, dist_eq_norm]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hU_norm y) (norm_nonneg _)) (norm_nonneg ω)
        _ < ‖ω‖ * (ε / ‖ω‖) := by rw [one_mul]; exact mul_lt_mul_of_pos_left hh hω_pos
        _ = ε := mul_div_cancel₀ ε hω0
  have hJ := (BoundedContinuousFunction.compContinuousCLM ℂ ℂ orb).continuous
  exact (hArzela.image hJ).of_isClosed_subset isClosed_closure
    ((hArzela.image hJ).isClosed.closure_subset_iff.mpr
      (by rintro _ ⟨y, rfl⟩; exact ⟨Φ y, subset_closure ⟨y, rfl⟩,
            BoundedContinuousFunction.ext fun s ↦ (hψ y s).symm⟩))

private lemma isCompact_self_orbit {E : AP hprob →L[ℂ] (K →ᵇ ℂ)} (hE : Continuous E)
    {S0 : Set (AP hprob)} (hS0 : IsCompact S0) {tr : K → AP hprob} (htr : ∀ s : K, tr s ∈ S0)
    {ψ : K → K →ᵇ ℂ} (hψ : ∀ s : K, ψ s = E (tr s)) : IsCompact (closure (Set.range ψ)) :=
  (hS0.image hE).of_isClosed_subset isClosed_closure ((hS0.image hE).isClosed.closure_subset_iff.mpr
    (by rintro _ ⟨s, rfl⟩; exact ⟨tr s, htr s, (hψ s).symm⟩))

private def mkIntrovert (ω : StrongDual ℂ (AP hprob)) (f : AP hprob)
    (tr : K → AP hprob) (htr_cont : Continuous fun x : K ↦ (tr x).1)
    (htr_norm : ∀ x : K, ‖(tr x).1‖ ≤ ‖f‖)
    (hcomp1 : IsCompact (closure (Set.range (leftTranslate hprob ·
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ω (tr x))
        (ω.continuous.comp (continuous_induced_rng.mpr htr_cont)) (‖ω‖ * ‖f‖)
        (fun x ↦ (ω.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (htr_norm x) (norm_nonneg ω))))))))
    (hcomp2 : IsCompact (closure (Set.range (rightTranslate hprob ·
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ω (tr x))
        (ω.continuous.comp (continuous_induced_rng.mpr htr_cont)) (‖ω‖ * ‖f‖)
        (fun x ↦ (ω.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (htr_norm x) (norm_nonneg ω)))))))) : AP hprob :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ω (tr x))
    (ω.continuous.comp (continuous_induced_rng.mpr htr_cont)) (‖ω‖ * ‖f‖)
    (fun x ↦ (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left (htr_norm x) (norm_nonneg ω))),
    ⟨hcomp1, hcomp2⟩⟩

/-- Left introversion operator $T_\omega : \mathrm{AP}(K) \to \mathrm{AP}(K)$ associated to
$\omega \in \mathrm{AP}(K)^*$, defined by $(T_\omega f)(x) = \omega(L_x f)$. -/
def leftIntrovert (ω : StrongDual ℂ (AP hprob)) (f : AP hprob) : AP hprob :=
  let tr := fun x ↦ leftTranslateAP hprob x f
  have htr_cont : Continuous fun x : K ↦ (tr x).1 := (AP_le_UC hprob f.2).1
  have htr_norm : ∀ x : K, ‖(tr x).1‖ ≤ ‖f‖ := fun x ↦ norm_leftTranslate_le hprob x f.1
  let U := leftTranslateAPCLM hprob
  have hU_cont : ∀ h : AP hprob, Continuous fun x ↦ U x h :=
    fun h ↦ continuous_induced_rng.mpr (AP_le_UC hprob h.2).1
  have hU_norm : ∀ x (h : AP hprob), ‖U x h‖ ≤ ‖h‖ := fun x h ↦ norm_leftTranslate_le hprob x h.1
  have hU_op : ∀ y : K, ‖U y‖ ≤ 1 := fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _
  let S0 : Set (AP hprob) := (Subtype.val : AP hprob → K →ᵇ ℂ) ⁻¹'
    closure (Set.range fun s : K ↦ (tr s).1)
  have hS0 : IsCompact S0 :=
    (isClosed_AP hprob).isClosedEmbedding_subtypeVal.isCompact_preimage f.2.1
  let orb : C(K, S0) := ⟨fun s ↦ ⟨tr s, subset_closure ⟨s, rfl⟩⟩,
    continuous_induced_rng.mpr (continuous_induced_rng.mpr htr_cont)⟩
  have hev : ∀ s y : K,
      ∫ ζ, ω (tr ζ) ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac y) : Measure K) =
        ω (U y (tr s)) := fun s y ↦ by
    have _ : Nonempty K := ⟨s⟩
    change _ = ω (leftTranslateAP hprob y (leftTranslateAP hprob s f))
    rw [← integral_leftTranslateAP_conv_dirac hprob s y f,
      (ω.integral_comp_comm (integrable_leftTranslateAP hprob f _)).symm]
  mkIntrovert hprob ω f tr htr_cont htr_norm
    (isCompact_self_orbit hprob (evalOrbCLM hprob ω U hU_cont hU_norm).continuous hS0
      (fun s ↦ subset_closure ⟨s, rfl⟩)
      (fun s ↦ BoundedContinuousFunction.ext fun y ↦ by
        rw [leftTranslate_apply]
        exact (congrArg (fun φ : K → ℂ ↦
          ∫ ζ, φ ζ ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac y) : Measure K))
          (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _)).trans (hev s y)))
    (isCompact_closure_range_eval_orb hprob ω (norm_nonneg f) hS0
      (fun _ hh ↦ norm_le_of_mem_closure_range htr_norm hh) orb hU_op (fun y s ↦
        (congrArg (fun φ : K → ℂ ↦
          ∫ ζ, φ ζ ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac y) : Measure K))
          (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _)).trans (hev s y)))

@[simp] theorem leftIntrovert_apply (ω : StrongDual ℂ (AP hprob)) (f : AP hprob) (x : K) :
    ((leftIntrovert hprob ω f : AP hprob) : K →ᵇ ℂ) x =
      ω ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩ := by
  dsimp only [leftIntrovert, mkIntrovert, leftTranslateAP]
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup
    (fun y : K ↦ ω ⟨leftTranslate hprob y f.1, leftTranslate_mem_AP hprob f.2 y⟩) _ _ _) x

theorem norm_leftIntrovert_le (ω : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    ‖leftIntrovert hprob ω f‖ ≤ ‖ω‖ * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg ω) (norm_nonneg f))).mpr fun x ↦
    (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_leftTranslate_le hprob x f.1)
      (norm_nonneg ω))

@[simp] theorem leftIntrovert_zero_fn (f : AP hprob) :
    leftIntrovert hprob (0 : StrongDual ℂ (AP hprob)) f = 0 := by apply Subtype.ext; ext; simp

@[simp] theorem leftIntrovert_add_fn (n₁ n₂ : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    leftIntrovert hprob (n₁ + n₂) f =
      leftIntrovert hprob n₁ f + leftIntrovert hprob n₂ f := by
  apply Subtype.ext; ext; simp

@[simp] theorem leftIntrovert_smul_fn (c : ℂ) (n : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    leftIntrovert hprob (c • n) f = c • leftIntrovert hprob n f := by apply Subtype.ext; ext; simp

@[simp] theorem leftIntrovert_map_add (n : StrongDual ℂ (AP hprob)) (f g : AP hprob) :
    leftIntrovert hprob n (f + g) = leftIntrovert hprob n f + leftIntrovert hprob n g := by
  apply Subtype.ext; ext x
  change ((leftIntrovert hprob n (f + g) : AP hprob) : K →ᵇ ℂ) x =
    ((leftIntrovert hprob n f : AP hprob) : K →ᵇ ℂ) x +
      ((leftIntrovert hprob n g : AP hprob) : K →ᵇ ℂ) x
  rw [leftIntrovert_apply, leftIntrovert_apply, leftIntrovert_apply, ← map_add]
  exact congrArg n (Subtype.ext (leftTranslate_add hprob x f.1 g.1))

@[simp] theorem leftIntrovert_map_smul (n : StrongDual ℂ (AP hprob)) (c : ℂ) (f : AP hprob) :
    leftIntrovert hprob n (c • f) = c • leftIntrovert hprob n f := by
  apply Subtype.ext; ext x
  change ((leftIntrovert hprob n (c • f) : AP hprob) : K →ᵇ ℂ) x =
    c * ((leftIntrovert hprob n f : AP hprob) : K →ᵇ ℂ) x
  rw [leftIntrovert_apply, leftIntrovert_apply, ← smul_eq_mul, ← map_smul]
  exact congrArg n (Subtype.ext (leftTranslate_smul hprob x c f.1))

/-- Right introversion operator $U_m : \mathrm{AP}(K) \to \mathrm{AP}(K)$ associated to
$m \in \mathrm{AP}(K)^*$, defined by $(U_m f)(x) = m(R_x f)$. -/
def rightIntrovert (m : StrongDual ℂ (AP hprob)) (f : AP hprob) : AP hprob :=
  let tr := fun x ↦ rightTranslateAP hprob x f
  have htr_cont : Continuous fun x : K ↦ (tr x).1 := (AP_le_UC hprob f.2).2
  have htr_norm : ∀ y : K, ‖(tr y).1‖ ≤ ‖f‖ := fun y ↦ norm_rightTranslate_le hprob y f.1
  let U := rightTranslateAPCLM hprob
  have hU_cont : ∀ h : AP hprob, Continuous fun x ↦ U x h :=
    fun h ↦ continuous_induced_rng.mpr (AP_le_UC hprob h.2).2
  have hU_norm : ∀ y (h : AP hprob), ‖U y h‖ ≤ ‖h‖ := fun y h ↦ norm_rightTranslate_le hprob y h.1
  have hU_op : ∀ y : K, ‖U y‖ ≤ 1 := fun _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _
  let S0 : Set (AP hprob) := (Subtype.val : AP hprob → K →ᵇ ℂ) ⁻¹'
    closure (Set.range fun s : K ↦ (tr s).1)
  have hS0 : IsCompact S0 :=
    (isClosed_AP hprob).isClosedEmbedding_subtypeVal.isCompact_preimage f.2.2
  let orb : C(K, S0) := ⟨fun s ↦ ⟨tr s, subset_closure ⟨s, rfl⟩⟩,
    continuous_induced_rng.mpr (continuous_induced_rng.mpr htr_cont)⟩
  have hev : ∀ s y : K,
      ∫ ζ, m (tr ζ) ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac y) : Measure K) =
        m (U s (tr y)) := fun s y ↦ by
    have _ : Nonempty K := ⟨s⟩
    change _ = m (rightTranslateAP hprob s (rightTranslateAP hprob y f))
    rw [← integral_rightTranslateAP_conv_dirac hprob s y f,
      (m.integral_comp_comm (integrable_rightTranslateAP hprob f _)).symm]
  mkIntrovert hprob m f tr htr_cont htr_norm
    (isCompact_closure_range_eval_orb hprob m (norm_nonneg f) hS0
      (fun _ hh ↦ norm_le_of_mem_closure_range htr_norm hh) orb hU_op (fun s y ↦
        (congrArg (fun φ : K → ℂ ↦
          ∫ ζ, φ ζ ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac y) : Measure K))
          (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _)).trans (hev s y)))
    (isCompact_self_orbit hprob (evalOrbCLM hprob m U hU_cont hU_norm).continuous hS0
      (fun y ↦ subset_closure ⟨y, rfl⟩)
      (fun y ↦ BoundedContinuousFunction.ext fun s ↦ by
        rw [rightTranslate_apply]
        exact (congrArg (fun φ : K → ℂ ↦
          ∫ ζ, φ ζ ∂(ConeConv.conv (ConeMeasure.dirac s) (ConeMeasure.dirac y) : Measure K))
          (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _)).trans (hev s y)))

@[simp] theorem rightIntrovert_apply (m : StrongDual ℂ (AP hprob)) (f : AP hprob) (x : K) :
    ((rightIntrovert hprob m f : AP hprob) : K →ᵇ ℂ) x =
      m ⟨rightTranslate hprob x f.1, rightTranslate_mem_AP hprob f.2 x⟩ := by
  dsimp only [rightIntrovert, mkIntrovert, rightTranslateAP]
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup
    (fun y : K ↦ m ⟨rightTranslate hprob y f.1, rightTranslate_mem_AP hprob f.2 y⟩) _ _ _) x

theorem norm_rightIntrovert_le (m : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    ‖rightIntrovert hprob m f‖ ≤ ‖m‖ * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg m) (norm_nonneg f))).mpr fun y ↦
    (m.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_rightTranslate_le hprob y f.1)
      (norm_nonneg m))

@[simp] theorem rightIntrovert_zero_fn (f : AP hprob) :
    rightIntrovert hprob (0 : StrongDual ℂ (AP hprob)) f = 0 := by apply Subtype.ext; ext; simp

@[simp] theorem rightIntrovert_add_fn (p₁ p₂ : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    rightIntrovert hprob (p₁ + p₂) f =
      rightIntrovert hprob p₁ f + rightIntrovert hprob p₂ f := by
  apply Subtype.ext; ext; simp

@[simp] theorem rightIntrovert_smul_fn (c : ℂ) (p : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    rightIntrovert hprob (c • p) f = c • rightIntrovert hprob p f := by apply Subtype.ext; ext; simp

@[simp] theorem rightIntrovert_map_add (m : StrongDual ℂ (AP hprob)) (f g : AP hprob) :
    rightIntrovert hprob m (f + g) = rightIntrovert hprob m f + rightIntrovert hprob m g := by
  apply Subtype.ext; ext x
  change ((rightIntrovert hprob m (f + g) : AP hprob) : K →ᵇ ℂ) x =
    ((rightIntrovert hprob m f : AP hprob) : K →ᵇ ℂ) x +
      ((rightIntrovert hprob m g : AP hprob) : K →ᵇ ℂ) x
  rw [rightIntrovert_apply, rightIntrovert_apply, rightIntrovert_apply, ← map_add]
  exact congrArg m (Subtype.ext (rightTranslate_add hprob x f.1 g.1))

@[simp] theorem rightIntrovert_map_smul (m : StrongDual ℂ (AP hprob)) (c : ℂ) (f : AP hprob) :
    rightIntrovert hprob m (c • f) = c • rightIntrovert hprob m f := by
  apply Subtype.ext; ext x
  change ((rightIntrovert hprob m (c • f) : AP hprob) : K →ᵇ ℂ) x =
    c * ((rightIntrovert hprob m f : AP hprob) : K →ᵇ ℂ) x
  rw [rightIntrovert_apply, rightIntrovert_apply, ← smul_eq_mul, ← map_smul]
  exact congrArg m (Subtype.ext (rightTranslate_smul hprob x c f.1))

/-- First Arens product $m \diamond n$ on $\mathrm{AP}(K)^*$, defined by
$(m \diamond n)(f) = m(T_n f)$. -/
@[expose] def arensLeftMul (m n : StrongDual ℂ (AP hprob)) : StrongDual ℂ (AP hprob) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ m (leftIntrovert hprob n f)
      map_add' := fun f g ↦ by rw [leftIntrovert_map_add, map_add]
      map_smul' := fun c f ↦ by rw [leftIntrovert_map_smul, map_smul, RingHom.id_apply] }
    (‖m‖ * ‖n‖) (fun f ↦ (m.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (norm_leftIntrovert_le hprob n f) (norm_nonneg m)).trans_eq
        (mul_assoc _ _ _).symm))

@[simp] theorem arensLeftMul_apply (m n : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    arensLeftMul hprob m n f = m (leftIntrovert hprob n f) := rfl

theorem norm_arensLeftMul_le (m n : StrongDual ℂ (AP hprob)) :
    ‖arensLeftMul hprob m n‖ ≤ ‖m‖ * ‖n‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg m) (norm_nonneg n)) _

@[simp] theorem arensLeftMul_add_left (m₁ m₂ n : StrongDual ℂ (AP hprob)) :
    arensLeftMul hprob (m₁ + m₂) n = arensLeftMul hprob m₁ n + arensLeftMul hprob m₂ n := by
  ext; simp

@[simp] theorem arensLeftMul_smul_left (c : ℂ) (m n : StrongDual ℂ (AP hprob)) :
    arensLeftMul hprob (c • m) n = c • arensLeftMul hprob m n := by
  ext; simp

@[simp] theorem arensLeftMul_add_right (m n₁ n₂ : StrongDual ℂ (AP hprob)) :
    arensLeftMul hprob m (n₁ + n₂) = arensLeftMul hprob m n₁ + arensLeftMul hprob m n₂ := by
  ext; simp

@[simp] theorem arensLeftMul_smul_right (c : ℂ) (m n : StrongDual ℂ (AP hprob)) :
    arensLeftMul hprob m (c • n) = c • arensLeftMul hprob m n := by
  ext; simp

/-- Second Arens product $m \mathbin{\square} n$ on $\mathrm{AP}(K)^*$, defined by
$(m \mathbin{\square} n)(f) = n(U_m f)$. -/
@[expose] def arensRightMul (m n : StrongDual ℂ (AP hprob)) : StrongDual ℂ (AP hprob) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ n (rightIntrovert hprob m f)
      map_add' := fun f g ↦ by rw [rightIntrovert_map_add, map_add]
      map_smul' := fun c f ↦ by rw [rightIntrovert_map_smul, map_smul, RingHom.id_apply] }
    (‖m‖ * ‖n‖) (fun f ↦ (n.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (norm_rightIntrovert_le hprob m f) (norm_nonneg n)).trans_eq
        (by ring)))

@[simp] theorem arensRightMul_apply (m n : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    arensRightMul hprob m n f = n (rightIntrovert hprob m f) := rfl

theorem norm_arensRightMul_le (m n : StrongDual ℂ (AP hprob)) :
    ‖arensRightMul hprob m n‖ ≤ ‖m‖ * ‖n‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg m) (norm_nonneg n)) _

/-- Composition law for left introversion: $T_n(T_p f) = T_{n \diamond p} f$. -/
theorem leftIntrovert_leftIntrovert (n p : StrongDual ℂ (AP hprob)) (f : AP hprob) :
    leftIntrovert hprob n (leftIntrovert hprob p f) =
      leftIntrovert hprob (arensLeftMul hprob n p) f := by
  apply Subtype.ext; ext x; have _ : Nonempty K := ⟨x⟩
  have hcomm : leftTranslateAP hprob x (leftIntrovert hprob p f) =
      leftIntrovert hprob p (leftTranslateAP hprob x f) := by
    apply Subtype.ext; ext y
    simp only [leftTranslateAP, leftTranslate_apply, leftIntrovert_apply]
    change ∫ ζ, p (leftTranslateAP hprob ζ f)
        ∂(ConeConv.conv (ConeMeasure.dirac x) (ConeMeasure.dirac y) : Measure K) =
      p (leftTranslateAP hprob y (leftTranslateAP hprob x f))
    rw [p.integral_comp_comm (integrable_leftTranslateAP hprob f _),
      integral_leftTranslateAP_conv_dirac hprob x y f]
  simp only [leftIntrovert_apply, arensLeftMul_apply]
  exact congrArg n hcomm

/-- Associativity of the first Arens product on $\mathrm{AP}(K)^*$:
$(m \diamond n) \diamond p = m \diamond (n \diamond p)$. -/
theorem arensLeftMul_assoc (m n p : StrongDual ℂ (AP hprob)) :
    arensLeftMul hprob (arensLeftMul hprob m n) p =
      arensLeftMul hprob m (arensLeftMul hprob n p) := by
  ext f; simp [leftIntrovert_leftIntrovert]

private def apPointEval (x : K) : StrongDual ℂ (AP hprob) :=
  (BoundedContinuousFunction.evalCLM ℂ (x : K)).comp (AP hprob).subtypeL

private lemma mem_closure_span_apPointEval_inter_ball {C : ℝ} (hC : 0 ≤ C)
    (n : StrongDual ℂ (AP hprob)) (hn : ‖n‖ ≤ C) :
    StrongDual.toWeakDual n ∈
      closure (((Submodule.span ℂ (Set.range (apPointEval hprob))).map
          StrongDual.toWeakDual.toLinearMap : Set (WeakDual ℂ (AP hprob))) ∩
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (AP hprob)) C)) := by
  let V := Submodule.span ℂ (Set.range (apPointEval hprob))
  let Vw := V.map StrongDual.toWeakDual.toLinearMap
  let B : Set (WeakDual ℂ (AP hprob)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (AP hprob)) C
  by_contra hnot
  have hB_conv : Convex ℝ B := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂ ⊢
    calc ‖WeakDual.toStrongDual (a • w₁ + b • w₂)‖
        ≤ ‖a • WeakDual.toStrongDual w₁‖ + ‖b • WeakDual.toStrongDual w₂‖ := norm_add_le _ _
      _ = a * ‖WeakDual.toStrongDual w₁‖ + b * ‖WeakDual.toStrongDual w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ (a + b) * C := by rw [add_mul]; gcongr
      _ = C := by rw [hab, one_mul]
  obtain ⟨Φ, u, hΦS, hΦn⟩ := geometric_hahn_banach_closed_point
    ((Vw.restrictScalars ℝ).convex.inter hB_conv).closure isClosed_closure hnot
  obtain ⟨h, hh⟩ := WeakDual.exists_forall_apply_eq_apply
    (WeakDual.extendRCLikeL (𝕜 := ℂ) Φ)
  have hΦ_re : ∀ w : WeakDual ℂ (AP hprob), Φ w = (w h).re := fun w ↦ by
    have hre : ((WeakDual.extendRCLikeL (𝕜 := ℂ) (StrongDual.toWeakDual Φ)) w).re = Φ w :=
      WeakDual.re_extendRCLikeL_apply_apply (𝕜 := ℂ) (StrongDual.toWeakDual Φ) w
    exact hre.symm.trans (congrArg RCLike.re (hh w))
  have hu_pos : 0 < u := by
    have h0B : (0 : WeakDual ℂ (AP hprob)) ∈ B := by
      simp only [B, Set.mem_preimage, map_zero, Metric.mem_closedBall, dist_zero_right, norm_zero]
      exact hC
    simpa using hΦS 0 (subset_closure ⟨Vw.zero_mem, h0B⟩)
  have hnh_gt : u < (n h).re := by simpa [hΦ_re] using hΦn
  have hbound : ∀ x : K, C * ‖(h : K →ᵇ ℂ) x‖ < u := fun x ↦ by
    by_cases hhx : (h : K →ᵇ ℂ) x = 0
    · simp [hhx, hu_pos]
    · let θ : ℂ := (starRingEnd ℂ) ((h : K →ᵇ ℂ) x) / ‖(h : K →ᵇ ℂ) x‖
      have hθ_norm : ‖θ‖ = 1 := by simp [θ, div_self (norm_ne_zero_iff.mpr hhx)]
      let wx : StrongDual ℂ (AP hprob) := ((C : ℂ) * θ) • apPointEval hprob x
      have hwx_B : StrongDual.toWeakDual wx ∈ B := by
        simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
          StrongDual.toStrongDual_toWeakDual, wx, norm_smul, Complex.norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hC, hθ_norm, mul_one]
        exact mul_le_of_le_one_right hC (LinearMap.mkContinuous_norm_le _ zero_le_one
          (fun g ↦ by simpa using (g : K →ᵇ ℂ).norm_coe_le_norm x))
      have hwx_val : (wx h).re = C * ‖(h : K →ᵇ ℂ) x‖ := by
        have hmul : θ * (h : K →ᵇ ℂ) x = (‖(h : K →ᵇ ℂ) x‖ : ℂ) := by
          dsimp [θ]; rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) _),
            Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]; push_cast
          exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hhx))
        change (((C : ℂ) * θ) * (h : K →ᵇ ℂ) x).re = C * ‖(h : K →ᵇ ℂ) x‖
        rw [mul_assoc, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← hwx_val]; exact (hΦ_re (StrongDual.toWeakDual wx)).symm.trans_lt
        (hΦS (StrongDual.toWeakDual wx)
          (subset_closure ⟨⟨wx, V.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩), rfl⟩, hwx_B⟩))
  by_cases hC0 : C = 0
  · subst hC0; simp only [norm_le_zero_iff] at hn; subst hn
    simp only [zero_apply, Complex.zero_re] at hnh_gt; linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hh_le : ‖h‖ ≤ u / C := by
      change ‖(h : K →ᵇ ℂ)‖ ≤ u / C
      rw [BoundedContinuousFunction.norm_le (div_nonneg hu_pos.le hC)]
      exact fun x ↦ (le_div_iff₀' hC_pos).mpr (hbound x).le
    linarith [(Complex.re_le_norm (n h)).trans ((n.le_opNorm h).trans
      ((mul_le_mul hn hh_le (norm_nonneg h) hC).trans_eq (mul_div_cancel₀ u hC0)))]

private lemma continuousOn_orb_weakDual {B0 : ℝ} (hB0 : 0 ≤ B0) {S0 : Set (K →ᵇ ℂ)}
    (hS0_comp : IsCompact S0) (hS0_sub : S0 ⊆ AP hprob)
    (hS0_bound : ∀ g ∈ S0, ‖g‖ ≤ B0) (orb : C(K, S0)) {C : ℝ} (hC : 0 ≤ C) :
    ContinuousOn
      (fun w : WeakDual ℂ (AP hprob) ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : K ↦ (WeakDual.toStrongDual w) ⟨(orb x).1, hS0_sub (orb x).2⟩)
        ((WeakDual.toStrongDual w).continuous.comp (continuous_induced_rng.mpr
          ((continuous_subtype_val : Continuous (Subtype.val : S0 → K →ᵇ ℂ)).comp
            orb.continuous)))
        (‖WeakDual.toStrongDual w‖ * B0)
        (fun x ↦ ((WeakDual.toStrongDual w).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hS0_bound _ (orb x).2) (norm_nonneg _))))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (AP hprob)) C) := by
  let B : Set (WeakDual ℂ (AP hprob)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (AP hprob)) C
  have : CompactSpace S0 := isCompact_iff_compactSpace.mp hS0_comp
  have hw_le : ∀ w : B, ‖WeakDual.toStrongDual w.1‖ ≤ C := fun w ↦ by
    have h := w.2
    simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at h
    exact h
  let Φ : B → (S0 →ᵇ ℂ) := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g : S0 ↦ (WeakDual.toStrongDual w.1) ⟨g.1, hS0_sub g.2⟩)
    ((WeakDual.toStrongDual w.1).continuous.comp (continuous_induced_rng.mpr
      (continuous_subtype_val : Continuous (Subtype.val : S0 → K →ᵇ ℂ)))) (C * B0)
    (fun g ↦ ((WeakDual.toStrongDual w.1).le_opNorm _).trans
      (mul_le_mul (hw_le w) (hS0_bound g.1 g.2) (norm_nonneg _) hC))
  have hArzela : IsCompact (closure (Set.range Φ)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℂ) (C * B0)) (isCompact_closedBall 0 _) (Set.range Φ)
      (by rintro _ g ⟨w, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]
          exact (BoundedContinuousFunction.norm_coe_le_norm (Φ w) g).trans
            (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hC hB0) _)) ?_
    intro g₀; rw [Metric.equicontinuousAt_iff]; intro ε hε; by_cases hC0 : C = 0
    · refine ⟨ε + 1, by positivity, fun g _ ⟨_, w, rfl⟩ ↦ ?_⟩
      have h0 : WeakDual.toStrongDual w.1 = 0 :=
        norm_le_zero_iff (a := WeakDual.toStrongDual w.1).mp (hC0 ▸ hw_le w)
      dsimp only [Φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]; rw [h0]; simpa using hε
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      refine ⟨ε / C, div_pos hε hC_pos, fun g hg ⟨_, w, rfl⟩ ↦ ?_⟩
      dsimp only [Φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [dist_eq_norm, ← map_sub]
      calc ‖(WeakDual.toStrongDual w.1) (⟨g₀.1, hS0_sub g₀.2⟩ - ⟨g.1, hS0_sub g.2⟩)‖
          ≤ ‖WeakDual.toStrongDual w.1‖ * ‖g₀.1 - g.1‖ := (WeakDual.toStrongDual w.1).le_opNorm _
        _ = ‖WeakDual.toStrongDual w.1‖ * dist g g₀ := by
            rw [dist_comm g g₀, ← dist_eq_norm, ← Subtype.dist_eq]
        _ ≤ C * dist g g₀ := mul_le_mul_of_nonneg_right (hw_le w) dist_nonneg
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hg hC_pos
        _ = ε := mul_div_cancel₀ ε hC0
  have hΦ_cont : Continuous Φ := by
    let S := closure (Set.range Φ); have : CompactSpace S := isCompact_iff_compactSpace.mp hArzela
    have hemb : IsClosedEmbedding (fun g : S ↦ fun y ↦ g.1 y) :=
      ((continuous_pi fun y ↦ (BoundedContinuousFunction.evalCLM ℂ y).continuous).comp
        continuous_subtype_val).isClosedEmbedding
        (fun _ _ h ↦ Subtype.ext (BoundedContinuousFunction.ext fun y ↦ congrFun h y))
    let ΦS : B → S := fun w ↦ ⟨Φ w, subset_closure ⟨w, rfl⟩⟩
    have hΦS : Continuous ΦS := hemb.isInducing.continuous_iff.mpr (continuous_pi fun g ↦
      show Continuous (fun w : B ↦ (Φ w) g) from
        (WeakDual.eval_continuous (𝕜 := ℂ) (⟨g.1, hS0_sub g.2⟩ : AP hprob)).comp
          continuous_subtype_val)
    exact continuous_subtype_val.comp hΦS
  let J : (S0 →ᵇ ℂ) →L[ℂ] (K →ᵇ ℂ) := BoundedContinuousFunction.compContinuousCLM ℂ ℂ orb
  have heq : B.domRestrict (fun w : WeakDual ℂ (AP hprob) ↦
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : K ↦ (WeakDual.toStrongDual w) ⟨(orb x).1, hS0_sub (orb x).2⟩)
        ((WeakDual.toStrongDual w).continuous.comp (continuous_induced_rng.mpr
          ((continuous_subtype_val : Continuous (Subtype.val : S0 → K →ᵇ ℂ)).comp
            orb.continuous)))
        (‖WeakDual.toStrongDual w‖ * B0)
        (fun x ↦ ((WeakDual.toStrongDual w).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hS0_bound _ (orb x).2) (norm_nonneg _)))) =
      fun w : B ↦ J (Φ w) :=
    funext fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl
  rw [continuousOn_iff_continuous_domRestrict, heq]; exact J.continuous.comp hΦ_cont

/-- **Arens regularity of $\mathrm{AP}(K)$:** the left and right Arens products on
$\mathrm{AP}(K)^*$ coincide ($m \diamond n = m \mathbin{\square} n$). -/
theorem arensLeftMul_eq_arensRightMul (m n : StrongDual ℂ (AP hprob)) :
    arensLeftMul hprob m n = arensRightMul hprob m n := by
  ext f; let V := Submodule.span ℂ (Set.range (apPointEval hprob))
  have hV_right : ∀ (x : K) (q : StrongDual ℂ (AP hprob)), q ∈ V →
      arensLeftMul hprob (apPointEval hprob x) q f =
        arensRightMul hprob (apPointEval hprob x) q f := fun x q hq ↦ by
    induction hq using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨y, rfl⟩ := h
      simp only [arensLeftMul_apply, arensRightMul_apply, apPointEval,
        ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
        Submodule.subtypeL_apply, leftIntrovert_apply, rightIntrovert_apply]
      exact leftTranslate_apply_eq_rightTranslate_apply hprob x y f.1
    | zero => simp
    | add q₁ q₂ _ _ ih₁ ih₂ =>
      simp only [arensLeftMul_apply, arensRightMul_apply, leftIntrovert_add_fn, map_add,
        add_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | smul c q _ ih =>
      simp only [arensLeftMul_apply, arensRightMul_apply, leftIntrovert_smul_fn, map_smul,
        smul_apply, smul_eq_mul] at ih ⊢; rw [ih]
  have hV_both : ∀ p q : StrongDual ℂ (AP hprob), p ∈ V → q ∈ V →
      arensLeftMul hprob p q f = arensRightMul hprob p q f := fun p q hp hq ↦ by
    induction hp using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact hV_right x q hq
    | zero => simp
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      simp only [arensLeftMul_apply, arensRightMul_apply, rightIntrovert_add_fn, map_add,
        add_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | smul c p _ ih =>
      simp only [arensLeftMul_apply, arensRightMul_apply, rightIntrovert_smul_fn, map_smul,
        smul_apply, smul_eq_mul] at ih ⊢; rw [ih]
  have hdense_step : ∀ {C : ℝ} (hC : 0 ≤ C) (w₀ : StrongDual ℂ (AP hprob)) (hw₀ : ‖w₀‖ ≤ C)
      {F₁ F₂ : WeakDual ℂ (AP hprob) → ℂ}
      (hF₁ : ContinuousOn F₁ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C))
      (hF₂ : ContinuousOn F₂ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C))
      (hagree : ∀ w ∈ V, ‖w‖ ≤ C → F₁ (StrongDual.toWeakDual w) = F₂ (StrongDual.toWeakDual w)),
      F₁ (StrongDual.toWeakDual w₀) = F₂ (StrongDual.toWeakDual w₀) :=
    fun {C} hC w₀ hw₀ {F₁ F₂} hF₁ hF₂ hagree ↦ by
      let B : Set (WeakDual ℂ (AP hprob)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
      have hw₀B : StrongDual.toWeakDual w₀ ∈ B := by
        simp only [B, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
          StrongDual.toStrongDual_toWeakDual]
        exact hw₀
      have hmem_clos : (⟨StrongDual.toWeakDual w₀, hw₀B⟩ : B) ∈
          closure {w : B | WeakDual.toStrongDual w.1 ∈ V} := by
        rw [mem_closure_iff]; intro U hU hwU; obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hU
        obtain ⟨w, hwO, hwV, hwB⟩ := mem_closure_iff.mp
          (mem_closure_span_apPointEval_inter_ball hprob hC w₀ hw₀) O hO_open hwU
        obtain ⟨v, hvV, rfl⟩ := hwV; exact ⟨⟨StrongDual.toWeakDual v, hwB⟩, hwO, by simpa using hvV⟩
      refine ((isClosed_eq hF₁.domRestrict hF₂.domRestrict).closure_subset_iff.mpr fun w hwV ↦ ?_)
        hmem_clos
      have hwB : ‖WeakDual.toStrongDual w.1‖ ≤ C := by
        have h := w.2; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at h
        exact h
      exact hagree _ hwV hwB
  have horb_cont : ∀ (tr : K → K →ᵇ ℂ) (htr_cont : Continuous tr)
      (htr_comp : IsCompact (closure (Set.range tr))) (htr_ap : ∀ x : K, tr x ∈ AP hprob)
      (htr_norm : ∀ x : K, ‖tr x‖ ≤ ‖f‖) {C : ℝ} (hC : 0 ≤ C),
      ContinuousOn (fun w : WeakDual ℂ (AP hprob) ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : K ↦ (WeakDual.toStrongDual w) ⟨tr x, htr_ap x⟩)
          ((WeakDual.toStrongDual w).continuous.comp (continuous_induced_rng.mpr htr_cont))
          (‖WeakDual.toStrongDual w‖ * ‖f‖)
          (fun x ↦ ((WeakDual.toStrongDual w).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (htr_norm x) (norm_nonneg _))))
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C) :=
    fun tr htr_cont htr_comp htr_ap htr_norm {C} hC ↦
      continuousOn_orb_weakDual hprob (norm_nonneg f) htr_comp
        ((isClosed_AP hprob).closure_subset_iff.mpr (by rintro _ ⟨x, rfl⟩; exact htr_ap x))
        (fun _ hg ↦ norm_le_of_mem_closure_range htr_norm hg)
        ⟨fun x ↦ ⟨tr x, subset_closure ⟨x, rfl⟩⟩, continuous_induced_rng.mpr htr_cont⟩ hC
  have hL_mem : ∀ q : WeakDual ℂ (AP hprob),
      BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : K ↦ (WeakDual.toStrongDual q)
            ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩)
          ((WeakDual.toStrongDual q).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).1))
          (‖WeakDual.toStrongDual q‖ * ‖f‖)
          (fun x ↦ ((WeakDual.toStrongDual q).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_leftTranslate_le hprob x f.1) (norm_nonneg _))) ∈
        AP hprob := fun q ↦ by
    have heq : BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : K ↦ (WeakDual.toStrongDual q)
            ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩)
          ((WeakDual.toStrongDual q).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).1))
          (‖WeakDual.toStrongDual q‖ * ‖f‖)
          (fun x ↦ ((WeakDual.toStrongDual q).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_leftTranslate_le hprob x f.1) (norm_nonneg _))) =
        (leftIntrovert hprob (WeakDual.toStrongDual q) f : K →ᵇ ℂ) := by
      ext x; simp [leftIntrovert_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [heq]; exact (leftIntrovert hprob (WeakDual.toStrongDual q) f).2
  have hL_cont : ContinuousOn (fun w : WeakDual ℂ (AP hprob) ↦
      (⟨BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : K ↦ (WeakDual.toStrongDual w)
            ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩)
          ((WeakDual.toStrongDual w).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).1))
          (‖WeakDual.toStrongDual w‖ * ‖f‖)
          (fun x ↦ ((WeakDual.toStrongDual w).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_leftTranslate_le hprob x f.1) (norm_nonneg _))),
        hL_mem w⟩ : AP hprob))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖n‖) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp
      (horb_cont _ (AP_le_UC hprob f.2).1 f.2.1 (leftTranslate_mem_AP hprob f.2)
        (fun x ↦ norm_leftTranslate_le hprob x f.1) (norm_nonneg n)))
  have hR_mem : ∀ p : WeakDual ℂ (AP hprob),
      BoundedContinuousFunction.ofNormedAddCommGroup
          (fun y : K ↦ (WeakDual.toStrongDual p)
            ⟨rightTranslate hprob y f.1, rightTranslate_mem_AP hprob f.2 y⟩)
          ((WeakDual.toStrongDual p).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).2))
          (‖WeakDual.toStrongDual p‖ * ‖f‖)
          (fun y ↦ ((WeakDual.toStrongDual p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_rightTranslate_le hprob y f.1) (norm_nonneg _))) ∈
        AP hprob := fun p ↦ by
    have heq : BoundedContinuousFunction.ofNormedAddCommGroup
          (fun y : K ↦ (WeakDual.toStrongDual p)
            ⟨rightTranslate hprob y f.1, rightTranslate_mem_AP hprob f.2 y⟩)
          ((WeakDual.toStrongDual p).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).2))
          (‖WeakDual.toStrongDual p‖ * ‖f‖)
          (fun y ↦ ((WeakDual.toStrongDual p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_rightTranslate_le hprob y f.1) (norm_nonneg _))) =
        (rightIntrovert hprob (WeakDual.toStrongDual p) f : K →ᵇ ℂ) := by
      ext y; simp [rightIntrovert_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [heq]; exact (rightIntrovert hprob (WeakDual.toStrongDual p) f).2
  have hR_cont : ContinuousOn (fun w : WeakDual ℂ (AP hprob) ↦
      (⟨BoundedContinuousFunction.ofNormedAddCommGroup
          (fun y : K ↦ (WeakDual.toStrongDual w)
            ⟨rightTranslate hprob y f.1, rightTranslate_mem_AP hprob f.2 y⟩)
          ((WeakDual.toStrongDual w).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).2))
          (‖WeakDual.toStrongDual w‖ * ‖f‖)
          (fun y ↦ ((WeakDual.toStrongDual w).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_rightTranslate_le hprob y f.1) (norm_nonneg _))),
        hR_mem w⟩ : AP hprob))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖m‖) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp
      (horb_cont _ (AP_le_UC hprob f.2).2 f.2.2 (rightTranslate_mem_AP hprob f.2)
        (fun y ↦ norm_rightTranslate_le hprob y f.1) (norm_nonneg m)))
  have hstep1 : ∀ p ∈ V, arensLeftMul hprob p n f = arensRightMul hprob p n f := fun p hp ↦ by
    have hL_eq : ∀ q : WeakDual ℂ (AP hprob), ∀ hmem,
        p ⟨BoundedContinuousFunction.ofNormedAddCommGroup
            (fun x : K ↦ (WeakDual.toStrongDual q)
              ⟨leftTranslate hprob x f.1, leftTranslate_mem_AP hprob f.2 x⟩)
            ((WeakDual.toStrongDual q).continuous.comp
              (continuous_induced_rng.mpr (AP_le_UC hprob f.2).1))
            (‖WeakDual.toStrongDual q‖ * ‖f‖)
            (fun x ↦ ((WeakDual.toStrongDual q).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_leftTranslate_le hprob x f.1) (norm_nonneg _))),
            hmem⟩ =
          arensLeftMul hprob p (WeakDual.toStrongDual q) f := fun q hmem ↦ by
      refine congrArg p (Subtype.ext (BoundedContinuousFunction.ext fun x ↦ ?_))
      simp [leftIntrovert_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hhd := hdense_step (norm_nonneg n) n le_rfl
      (Continuous.comp_continuousOn p.continuous hL_cont)
      (WeakDual.eval_continuous (rightIntrovert hprob p f)).continuousOn
      (fun q hq _ ↦
        (hL_eq (StrongDual.toWeakDual q) (hL_mem (StrongDual.toWeakDual q))).trans
          (hV_both p q hp hq))
    exact (hL_eq (StrongDual.toWeakDual n) (hL_mem (StrongDual.toWeakDual n))).symm.trans hhd
  have hR_eq : ∀ p : WeakDual ℂ (AP hprob), ∀ hmem,
      n ⟨BoundedContinuousFunction.ofNormedAddCommGroup
          (fun y : K ↦ (WeakDual.toStrongDual p)
            ⟨rightTranslate hprob y f.1, rightTranslate_mem_AP hprob f.2 y⟩)
          ((WeakDual.toStrongDual p).continuous.comp
            (continuous_induced_rng.mpr (AP_le_UC hprob f.2).2))
          (‖WeakDual.toStrongDual p‖ * ‖f‖)
          (fun y ↦ ((WeakDual.toStrongDual p).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_rightTranslate_le hprob y f.1) (norm_nonneg _))),
          hmem⟩ =
        arensRightMul hprob (WeakDual.toStrongDual p) n f := fun p hmem ↦ by
    refine congrArg n (Subtype.ext (BoundedContinuousFunction.ext fun y ↦ ?_))
    simp [rightIntrovert_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hhd2 := hdense_step (norm_nonneg m) m le_rfl
    (WeakDual.eval_continuous (leftIntrovert hprob n f)).continuousOn
    (Continuous.comp_continuousOn n.continuous hR_cont)
    (fun p hp _ ↦
      (hstep1 p hp).trans (hR_eq (StrongDual.toWeakDual p) (hR_mem (StrongDual.toWeakDual p))).symm)
  exact hhd2.trans (hR_eq (StrongDual.toWeakDual m) (hR_mem (StrongDual.toWeakDual m)))

/-! ### Part 2: Measure Evaluation, Jordan Decomposition, and Measure Convolution Algebra -/

/-- Evaluation functional on $\mathrm{AP}(K)$ induced by a regular complex Borel measure
$\mu \in M(K)$ (`MeasureTheory.VectorMeasure.regularSubmodule K ℂ`). -/
@[expose] def measureEval (μ : VectorMeasure.regularSubmodule K ℂ) : StrongDual ℂ (AP hprob) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ᵛ x, (f : K →ᵇ ℂ) x ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : VectorMeasure K ℂ)]
      map_add' := fun f g ↦ by
        simpa using VectorMeasure.integral_add
          (B := ContinuousLinearMap.mul ℝ ℂ)
          (Integrable.of_bound (f : K →ᵇ ℂ).continuous.aestronglyMeasurable ‖f‖
            (Eventually.of_forall (f : K →ᵇ ℂ).norm_coe_le_norm))
          (Integrable.of_bound (g : K →ᵇ ℂ).continuous.aestronglyMeasurable ‖g‖
            (Eventually.of_forall (g : K →ᵇ ℂ).norm_coe_le_norm))
      map_smul' := fun c f ↦ by
        simpa using VectorMeasure.integral_const_mul (μ : VectorMeasure K ℂ) c (f : K → ℂ) }
    ‖μ‖ (fun f ↦ by
      refine (VectorMeasure.norm_integral_le_of_norm_le_const
        (.of_forall (f : K →ᵇ ℂ).norm_coe_le_norm)).trans ?_
      rw [mul_comm _ ‖f‖, VectorMeasure.regularSubmodule.norm_def]
      gcongr; exact mul_le_of_le_one_right (norm_nonneg f) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ))

@[simp] theorem measureEval_apply (μ : VectorMeasure.regularSubmodule K ℂ) (f : AP hprob) :
    measureEval hprob μ f =
      ∫ᵛ x, (f : K →ᵇ ℂ) x ∂[ContinuousLinearMap.mul ℝ ℂ; (μ : VectorMeasure K ℂ)] := rfl

theorem norm_measureEval_le (μ : VectorMeasure.regularSubmodule K ℂ) :
    ‖measureEval hprob μ‖ ≤ ‖μ‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg μ) _

@[simp] theorem measureEval_add (α β : VectorMeasure.regularSubmodule K ℂ) :
    measureEval hprob (α + β) = measureEval hprob α + measureEval hprob β := by
  ext f; simp only [measureEval_apply, Submodule.coe_add, add_apply]
  simpa using VectorMeasure.integral_add_vectorMeasure
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (Integrable.of_bound (f : K →ᵇ ℂ).continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall (f : K →ᵇ ℂ).norm_coe_le_norm))
    (Integrable.of_bound (f : K →ᵇ ℂ).continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall (f : K →ᵇ ℂ).norm_coe_le_norm))

@[simp] theorem measureEval_smul (c : ℂ) (μ : VectorMeasure.regularSubmodule K ℂ) :
    measureEval hprob (c • μ) = c • measureEval hprob μ := by
  ext f; simp

/-- Evaluation functional on $\mathrm{AP}(K)$ induced by a positive regular Borel measure
$\mu \in M^+(K)$ (`MeasureTheory.ConeMeasure K`). -/
@[expose] def coneMeasureEval (μ : ConeMeasure K) : StrongDual ℂ (AP hprob) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, (f : K →ᵇ ℂ) x ∂(μ : Measure K)
      map_add' := fun f g ↦ by
        simpa using integral_add (integrable_bc (f : K →ᵇ ℂ) _) (integrable_bc (g : K →ᵇ ℂ) _)
      map_smul' := fun c f ↦ by simpa using integral_smul c ((f : K →ᵇ ℂ) : K → ℂ) }
    μ.mass (fun f ↦
      (norm_integral_le_of_norm_le_const
        (Eventually.of_forall (f : K →ᵇ ℂ).norm_coe_le_norm)).trans_eq (mul_comm _ _))

@[simp] theorem coneMeasureEval_apply (μ : ConeMeasure K) (f : AP hprob) :
    coneMeasureEval hprob μ f = ∫ x, (f : K →ᵇ ℂ) x ∂(μ : Measure K) := rfl

theorem norm_coneMeasureEval_le (μ : ConeMeasure K) : ‖coneMeasureEval hprob μ‖ ≤ μ.mass :=
  LinearMap.mkContinuous_norm_le _ μ.mass_nonneg _

omit [LocallyCompactSpace K] [SemitopologicalSemihypergroup K] in
private lemma integral_ofReal_coneMeasure_toRegularSubmodule (μ : ConeMeasure K) (φ : K → ℝ) :
    (∫ᵛ x, (φ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
        (μ.toRegularSubmodule : VectorMeasure K ℂ)]) =
      ((∫ x, φ x ∂(μ : Measure K) : ℝ) : ℂ) := by
  have h1 : (∫ᵛ x, (φ x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
      (μ.toRegularSubmodule : VectorMeasure K ℂ)]) =
      ((∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; (μ : Measure K).toSignedMeasure] : ℝ) : ℂ) := by
    rw [ConeMeasure.toRegularSubmodule_coe]
    exact VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ)
      (σ := (μ : Measure K).toSignedMeasure) (f := φ)
  rw [h1, VectorMeasure.integral_mul_toSignedMeasure]

/-- Compatibility of `coneMeasureEval` and `measureEval` under `ConeMeasure.toRegularSubmodule`. -/
theorem coneMeasureEval_eq_measureEval (μ : ConeMeasure K) :
    coneMeasureEval hprob μ = measureEval hprob μ.toRegularSubmodule := by
  ext f
  let fre : K → ℝ := fun x ↦ ((f : K →ᵇ ℂ) x).re; let fim : K → ℝ := fun x ↦ ((f : K →ᵇ ℂ) x).im
  have hv : ∀ {φ : K → ℝ}, Integrable φ (μ : Measure K) →
      (μ.toRegularSubmodule : VectorMeasure K ℂ).Integrable φ := fun hφ ↦ by
    rwa [ConeMeasure.toRegularSubmodule_coe, VectorMeasure.integrable_scalarMeasureOfReal_iff,
      VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  have hfre : Integrable fre (μ : Measure K) :=
    Complex.reCLM.integrable_comp (integrable_bc (f : K →ᵇ ℂ) _)
  have hfim : Integrable fim (μ : Measure K) :=
    Complex.imCLM.integrable_comp (integrable_bc (f : K →ᵇ ℂ) _)
  have hsum := VectorMeasure.integral_add
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (μ := (μ.toRegularSubmodule : VectorMeasure K ℂ))
    (f := fun x ↦ (fre x : ℂ)) (g := fun x ↦ Complex.I * (fim x : ℂ))
    ((hv hfre).ofReal (𝕜 := ℂ)) (((hv hfim).ofReal (𝕜 := ℂ)).const_mul Complex.I)
  have hsplit : (fun x ↦ (f : K →ᵇ ℂ) x) =
      fun x ↦ (fre x : ℂ) + Complex.I * (fim x : ℂ) :=
    funext fun x ↦ by apply Complex.ext <;> simp [fre, fim]
  calc coneMeasureEval hprob μ f
      = ∫ x, ((fre x : ℂ) + Complex.I * (fim x : ℂ)) ∂(μ : Measure K) := by
          rw [coneMeasureEval_apply, hsplit]
    _ = ((∫ x, fre x ∂(μ : Measure K) : ℝ) : ℂ) +
          Complex.I * ((∫ x, fim x ∂(μ : Measure K) : ℝ) : ℂ) := by
          rw [integral_add (f := fun x ↦ (fre x : ℂ)) (g := fun x ↦ Complex.I * (fim x : ℂ))
              hfre.ofReal (hfim.ofReal.const_mul Complex.I),
            integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]
    _ = (∫ᵛ x, (fre x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
          (μ.toRegularSubmodule : VectorMeasure K ℂ)]) +
          Complex.I * (∫ᵛ x, (fim x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
            (μ.toRegularSubmodule : VectorMeasure K ℂ)]) := by
          rw [integral_ofReal_coneMeasure_toRegularSubmodule,
            integral_ofReal_coneMeasure_toRegularSubmodule]
    _ = ∫ᵛ x, ((fre x : ℂ) + Complex.I * (fim x : ℂ))
          ∂[ContinuousLinearMap.mul ℝ ℂ; (μ.toRegularSubmodule : VectorMeasure K ℂ)] := by
          rw [← VectorMeasure.integral_const_mul, ← hsum]
          change (∫ᵛ x, (fun x ↦ (fre x : ℂ) + Complex.I * (fim x : ℂ)) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; (μ.toRegularSubmodule : VectorMeasure K ℂ)]) = _
          rfl
    _ = measureEval hprob μ.toRegularSubmodule f := by
          rw [measureEval_apply, ← hsplit]

/-- The map $\mu \mapsto \mathrm{coneMeasureEval}(\mu)$ intertwines measure convolution with the
Arens product on $\mathrm{AP}(K)^*$. -/
theorem coneMeasureEval_arensLeftMul_coneMeasureEval (μ ν : ConeMeasure K) :
    arensLeftMul hprob (coneMeasureEval hprob μ) (coneMeasureEval hprob ν) =
      coneMeasureEval hprob (ConeConv.conv μ ν) := by
  ext f; simp only [arensLeftMul_apply, coneMeasureEval_apply, leftIntrovert_apply]
  exact (integral_conv hprob (f : K →ᵇ ℂ) μ ν).symm

/-- Canonical Jordan decomposition of a regular complex Borel measure $\omega \in M(K)$ into
four positive regular Borel measures $(\omega_1, \omega_2, \omega_3, \omega_4) \in M^+(K)^4$. -/
def jordanConeDecomp (ω : VectorMeasure.regularSubmodule K ℂ) :
    ConeMeasure K × ConeMeasure K × ConeMeasure K × ConeMeasure K :=
  have reg_le : ∀ {μ ρ : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [ρ.Regular],
      μ ≤ ρ → μ.Regular := fun {μ ρ} _ _ _ hle ↦
    { toIsFiniteMeasureOnCompacts := ⟨fun C _ ↦ measure_lt_top μ C⟩
      toOuterRegular := ⟨fun A hA r hr ↦ by
        obtain ⟨U, hAU, hUo, hUr⟩ := ‹ρ.Regular›.outerRegular hA (ρ A + (r - μ A))
          (ENNReal.lt_add_right (measure_ne_top ρ A) (tsub_pos_of_lt hr).ne')
        refine ⟨U, hAU, hUo, ?_⟩
        have hdiff : μ U - μ A ≤ ρ U - ρ A := by
          rw [← measure_sdiff hAU hA.nullMeasurableSet (measure_ne_top _ _),
            ← measure_sdiff hAU hA.nullMeasurableSet (measure_ne_top _ _)]; exact hle (U \ A)
        calc μ U = μ A + (μ U - μ A) := (add_tsub_cancel_of_le (measure_mono hAU)).symm
          _ ≤ μ A + (ρ U - ρ A) := add_le_add_right hdiff _
          _ < μ A + (r - μ A) := ENNReal.add_lt_add_left (measure_ne_top μ A)
              ((ENNReal.sub_lt_iff_lt_right (measure_ne_top _ _) (measure_mono hAU)).mpr
                (by simpa [add_comm] using hUr))
          _ = r := add_tsub_cancel_of_le hr.le⟩
      innerRegular := fun U hU r hr ↦ by
        obtain ⟨C, hCU, hCc, hCr⟩ := ‹ρ.Regular›.innerRegular hU (ρ U - (μ U - r))
          (ENNReal.sub_lt_self (measure_ne_top ρ U)
            ((pos_of_gt hr).trans_le (hle U)).ne' (tsub_pos_of_lt hr).ne')
        refine ⟨C, hCU, hCc, ?_⟩
        have hdiff : μ U - μ C ≤ ρ U - ρ C := by
          rw [← measure_sdiff hCU hCc.measurableSet.nullMeasurableSet (measure_ne_top _ _),
            ← measure_sdiff hCU hCc.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
          exact hle (U \ C)
        have hρdiff : ρ U - ρ C < μ U - r :=
          (ENNReal.sub_lt_iff_lt_right (measure_ne_top _ _) (measure_mono hCU)).mpr (by
            calc ρ U = (ρ U - (μ U - r)) + (μ U - r) :=
                  (tsub_add_cancel_of_le (tsub_le_self.trans (hle U))).symm
              _ < ρ C + (μ U - r) :=
                  ENNReal.add_lt_add_right (ENNReal.sub_ne_top (measure_ne_top μ U)) hCr
              _ = (μ U - r) + ρ C := add_comm _ _)
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (tsub_le_tsub_left hnot _) (hdiff.trans_lt hρdiff) }
  let σre := VectorMeasure.scalarMeasureRealPart (ω : VectorMeasure K ℂ)
  let σim := VectorMeasure.scalarMeasureImagPart (ω : VectorMeasure K ℂ)
  have : (ω : VectorMeasure K ℂ).variation.Regular := VectorMeasure.mem_regularSubmodule.mp ω.2
  have hvar : ∀ σ : SignedMeasure K, σ.variation ≤ (ω : VectorMeasure K ℂ).variation →
      σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart ≤
        (ω : VectorMeasure K ℂ).variation := fun σ hσ ↦
    ((by rw [← SignedMeasure.totalVariation_eq_variation]; rfl :
      σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation).le.trans hσ)
  have hre_var := hvar σre (VectorMeasure.variation_scalarMeasureRealPart_le _)
  have him_var := hvar σim (VectorMeasure.variation_scalarMeasureImagPart_le _)
  ({ toMeasure := σre.toJordanDecomposition.posPart,
     regular := reg_le ((Measure.le_add_right le_rfl).trans hre_var) },
   { toMeasure := σre.toJordanDecomposition.negPart,
     regular := reg_le ((Measure.le_add_left le_rfl).trans hre_var) },
   { toMeasure := σim.toJordanDecomposition.posPart,
     regular := reg_le ((Measure.le_add_right le_rfl).trans him_var) },
   { toMeasure := σim.toJordanDecomposition.negPart,
     regular := reg_le ((Measure.le_add_left le_rfl).trans him_var) })

omit [LocallyCompactSpace K] [SemitopologicalSemihypergroup K] in
/-- Every $\omega \in M(K)$ equals $(\omega_1 - \omega_2) + i(\omega_3 - \omega_4)$ for its
Jordan cone decomposition. -/
theorem jordanConeDecomp_spec (ω : VectorMeasure.regularSubmodule K ℂ) :
    let d := jordanConeDecomp ω
    ω = (d.1.toRegularSubmodule - d.2.1.toRegularSubmodule) +
      Complex.I • (d.2.2.1.toRegularSubmodule - d.2.2.2.toRegularSubmodule) := by
  dsimp only [jordanConeDecomp]; apply Subtype.ext
  let σre := VectorMeasure.scalarMeasureRealPart (ω : VectorMeasure K ℂ)
  let σim := VectorMeasure.scalarMeasureImagPart (ω : VectorMeasure K ℂ)
  have hdec : ∀ σ : SignedMeasure K, σ = σ.toJordanDecomposition.posPart.toSignedMeasure -
      σ.toJordanDecomposition.negPart.toSignedMeasure := fun σ ↦ by
    ext s hs; simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hs]
    exact σ.apply_eq_posPart_real_sub_negPart_real hs
  calc (ω : VectorMeasure K ℂ) = VectorMeasure.scalarMeasureOfReal σre +
        Complex.I • VectorMeasure.scalarMeasureOfReal σim :=
      (VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart _).symm
    _ = _ := by rw [hdec σre, hdec σim, map_sub, map_sub]; rfl

private def coneQuadToReg
    (d : ConeMeasure K × ConeMeasure K × ConeMeasure K × ConeMeasure K) :
    VectorMeasure.regularSubmodule K ℂ :=
  (d.1.toRegularSubmodule - d.2.1.toRegularSubmodule) +
    Complex.I • (d.2.2.1.toRegularSubmodule - d.2.2.2.toRegularSubmodule)

private def measureConvQuad
    (d e : ConeMeasure K × ConeMeasure K × ConeMeasure K × ConeMeasure K) :
    VectorMeasure.regularSubmodule K ℂ :=
  let b (α β : ConeMeasure K) := (ConeConv.conv α β).toRegularSubmodule
  ((b d.1 e.1 + b d.2.1 e.2.1 - b d.1 e.2.1 - b d.2.1 e.1) -
    (b d.2.2.1 e.2.2.1 + b d.2.2.2 e.2.2.2 - b d.2.2.1 e.2.2.2 - b d.2.2.2 e.2.2.1)) +
  Complex.I •
    ((b d.1 e.2.2.1 + b d.2.1 e.2.2.2 - b d.1 e.2.2.2 - b d.2.1 e.2.2.1) +
      (b d.2.2.1 e.1 + b d.2.2.2 e.2.1 - b d.2.2.1 e.2.1 - b d.2.2.2 e.1))

omit [LocallyCompactSpace K] [SemitopologicalSemihypergroup K] in
private lemma coneQuadToReg_inj
    {d d' : ConeMeasure K × ConeMeasure K × ConeMeasure K × ConeMeasure K}
    (h : coneQuadToReg d = coneQuadToReg d') :
    (d.1 + d'.2.1 = d'.1 + d.2.1) ∧ (d.2.2.1 + d'.2.2.2 = d'.2.2.1 + d.2.2.2) := by
  have hre_I : ∀ σ : SignedMeasure K,
      VectorMeasure.scalarMeasureRealPart (𝕜 := ℂ)
        (Complex.I • VectorMeasure.scalarMeasureOfReal σ) = 0 :=
    fun σ ↦ by
      ext s
      rw [VectorMeasure.scalarMeasureRealPart_apply, smul_apply,
        VectorMeasure.scalarMeasureOfReal_apply]
      simp
  have him_I : ∀ σ : SignedMeasure K,
      VectorMeasure.scalarMeasureImagPart (𝕜 := ℂ)
        (Complex.I • VectorMeasure.scalarMeasureOfReal σ) = σ :=
    fun σ ↦ by
      ext s
      rw [VectorMeasure.scalarMeasureImagPart_apply, smul_apply,
        VectorMeasure.scalarMeasureOfReal_apply]
      simp
  have hval : (coneQuadToReg d : VectorMeasure K ℂ) = (coneQuadToReg d' : VectorMeasure K ℂ) :=
    congrArg Subtype.val h
  have hre := congrArg (VectorMeasure.scalarMeasureRealPart (𝕜 := ℂ)) hval
  have him := congrArg (VectorMeasure.scalarMeasureImagPart (𝕜 := ℂ)) hval
  simp only [coneQuadToReg, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    ConeMeasure.toRegularSubmodule_coe, map_add, map_sub, smul_sub,
    VectorMeasure.scalarMeasureRealPart_scalarMeasureOfReal,
    VectorMeasure.scalarMeasureImagPart_scalarMeasureOfReal, sub_zero, zero_add] at hre him
  rw [hre_I, hre_I, hre_I, hre_I, sub_self, add_zero, add_zero] at hre
  rw [him_I, him_I, him_I, him_I] at him
  rw [sub_eq_sub_iff_add_eq_add, ← Measure.toSignedMeasure_add,
    ← Measure.toSignedMeasure_add, Measure.toSignedMeasure_eq_toSignedMeasure_iff] at hre him
  exact ⟨ConeMeasure.ext hre, ConeMeasure.ext him⟩

private lemma measureConvQuad_congr
    {d d' e e' : ConeMeasure K × ConeMeasure K × ConeMeasure K × ConeMeasure K}
    (hd : coneQuadToReg d = coneQuadToReg d') (he : coneQuadToReg e = coneQuadToReg e') :
    measureConvQuad d e = measureConvQuad d' e' := by
  obtain ⟨hd1, hd2⟩ := coneQuadToReg_inj hd
  obtain ⟨he1, he2⟩ := coneQuadToReg_inj he
  let b (α β : ConeMeasure K) := (ConeConv.conv α β).toRegularSubmodule
  have hbL : ∀ x₁ x₂ x₁' x₂' y : ConeMeasure K, x₁ + x₂' = x₁' + x₂ →
      b x₁ y - b x₂ y = b x₁' y - b x₂' y := fun x₁ x₂ x₁' x₂' y hx ↦ by
    rw [sub_eq_sub_iff_add_eq_add]
    have h1 := congrArg (fun z ↦ b z y) hx
    simpa only [b, ConeConv.conv_add_left, ConeMeasure.toRegularSubmodule_add] using h1
  have hbR : ∀ x y₁ y₂ y₁' y₂' : ConeMeasure K, y₁ + y₂' = y₁' + y₂ →
      b x y₁ - b x y₂ = b x y₁' - b x y₂' := fun x y₁ y₂ y₁' y₂' hy ↦ by
    rw [sub_eq_sub_iff_add_eq_add]
    have h1 := congrArg (fun z ↦ b x z) hy
    simpa only [b, ConeConv.conv_add_right, ConeMeasure.toRegularSubmodule_add] using h1
  have hpair : ∀ x₁ x₂ x₁' x₂' y₁ y₂ y₁' y₂' : ConeMeasure K,
      x₁ + x₂' = x₁' + x₂ → y₁ + y₂' = y₁' + y₂ →
      (b x₁ y₁ + b x₂ y₂ - b x₁ y₂ - b x₂ y₁) =
        (b x₁' y₁' + b x₂' y₂' - b x₁' y₂' - b x₂' y₁') :=
    fun x₁ x₂ x₁' x₂' y₁ y₂ y₁' y₂' hx hy ↦ by
      have hstep1 : (b x₁ y₁ + b x₂ y₂ - b x₁ y₂ - b x₂ y₁) =
          (b x₁' y₁ + b x₂' y₂ - b x₁' y₂ - b x₂' y₁) := by
        have hL1 := hbL x₁ x₂ x₁' x₂' y₁ hx; have hL2 := hbL x₁ x₂ x₁' x₂' y₂ hx
        calc b x₁ y₁ + b x₂ y₂ - b x₁ y₂ - b x₂ y₁
            = (b x₁ y₁ - b x₂ y₁) - (b x₁ y₂ - b x₂ y₂) := by abel
          _ = (b x₁' y₁ - b x₂' y₁) - (b x₁' y₂ - b x₂' y₂) := by rw [hL1, hL2]
          _ = b x₁' y₁ + b x₂' y₂ - b x₁' y₂ - b x₂' y₁ := by abel
      rw [hstep1]
      have hR1 := hbR x₁' y₁ y₂ y₁' y₂' hy; have hR2 := hbR x₂' y₁ y₂ y₁' y₂' hy
      calc b x₁' y₁ + b x₂' y₂ - b x₁' y₂ - b x₂' y₁
          = (b x₁' y₁ - b x₁' y₂) - (b x₂' y₁ - b x₂' y₂) := by abel
        _ = (b x₁' y₁' - b x₁' y₂') - (b x₂' y₁' - b x₂' y₂') := by rw [hR1, hR2]
        _ = b x₁' y₁' + b x₂' y₂' - b x₁' y₂' - b x₂' y₁' := by abel
  dsimp only [measureConvQuad]
  rw [hpair _ _ _ _ _ _ _ _ hd1 he1, hpair _ _ _ _ _ _ _ _ hd2 he2,
    hpair _ _ _ _ _ _ _ _ hd1 he2, hpair _ _ _ _ _ _ _ _ hd2 he1]

/-- Convolution of two regular complex Borel measures $\mu, \nu \in M(K)$ extending `ConeConv.conv`
$\mathbb{C}$-bilinearly via Jordan decomposition. -/
def measureConv (μ ν : VectorMeasure.regularSubmodule K ℂ) :
    VectorMeasure.regularSubmodule K ℂ :=
  measureConvQuad (jordanConeDecomp μ) (jordanConeDecomp ν)

private lemma measureConv_eq_of_coneQuadToReg
    {μ ν : VectorMeasure.regularSubmodule K ℂ}
    {d e : ConeMeasure K × ConeMeasure K × ConeMeasure K × ConeMeasure K}
    (hd : coneQuadToReg d = μ) (he : coneQuadToReg e = ν) :
    measureConv μ ν = measureConvQuad d e :=
  measureConvQuad_congr (hd.trans (jordanConeDecomp_spec μ)).symm
    (he.trans (jordanConeDecomp_spec ν)).symm

/-- `measureConv` agrees with `ConeConv.conv` on positive regular measures embedded via
`ConeMeasure.toRegularSubmodule`. -/
@[simp] theorem measureConv_toRegularSubmodule (μ ν : ConeMeasure K) :
    measureConv μ.toRegularSubmodule ν.toRegularSubmodule =
      (ConeConv.conv μ ν).toRegularSubmodule := by
  have hd : coneQuadToReg (μ, 0, 0, 0) = μ.toRegularSubmodule := by
    simp [coneQuadToReg]
  have he : coneQuadToReg (ν, 0, 0, 0) = ν.toRegularSubmodule := by
    simp [coneQuadToReg]
  rw [measureConv_eq_of_coneQuadToReg hd he]
  simp [measureConvQuad]

lemma measureConv_add_left (μ₁ μ₂ ν : VectorMeasure.regularSubmodule K ℂ) :
    measureConv (μ₁ + μ₂) ν = measureConv μ₁ ν + measureConv μ₂ ν := by
  have hspec : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      coneQuadToReg (jordanConeDecomp ω) = ω := fun ω ↦ (jordanConeDecomp_spec ω).symm
  let d₁ := jordanConeDecomp μ₁; let d₂ := jordanConeDecomp μ₂; let e := jordanConeDecomp ν
  have hd : coneQuadToReg (d₁.1 + d₂.1, d₁.2.1 + d₂.2.1, d₁.2.2.1 + d₂.2.2.1, d₁.2.2.2 + d₂.2.2.2) =
      μ₁ + μ₂ := by
    calc coneQuadToReg _ = coneQuadToReg d₁ + coneQuadToReg d₂ := by
          simp only [coneQuadToReg, ConeMeasure.toRegularSubmodule_add, smul_add, smul_sub]
          abel
      _ = μ₁ + μ₂ := by rw [hspec μ₁, hspec μ₂]
  rw [measureConv_eq_of_coneQuadToReg hd (hspec ν)]
  change measureConvQuad _ e = measureConvQuad d₁ e + measureConvQuad d₂ e
  dsimp only [measureConvQuad]
  simp only [ConeConv.conv_add_left, ConeMeasure.toRegularSubmodule_add, smul_add, smul_sub]
  abel

lemma measureConv_add_right (μ ν₁ ν₂ : VectorMeasure.regularSubmodule K ℂ) :
    measureConv μ (ν₁ + ν₂) = measureConv μ ν₁ + measureConv μ ν₂ := by
  have hspec : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      coneQuadToReg (jordanConeDecomp ω) = ω := fun ω ↦ (jordanConeDecomp_spec ω).symm
  let d := jordanConeDecomp μ; let e₁ := jordanConeDecomp ν₁; let e₂ := jordanConeDecomp ν₂
  have he : coneQuadToReg (e₁.1 + e₂.1, e₁.2.1 + e₂.2.1, e₁.2.2.1 + e₂.2.2.1, e₁.2.2.2 + e₂.2.2.2) =
      ν₁ + ν₂ := by
    calc coneQuadToReg _ = coneQuadToReg e₁ + coneQuadToReg e₂ := by
          simp only [coneQuadToReg, ConeMeasure.toRegularSubmodule_add, smul_add, smul_sub]
          abel
      _ = ν₁ + ν₂ := by rw [hspec ν₁, hspec ν₂]
  rw [measureConv_eq_of_coneQuadToReg (hspec μ) he]
  change measureConvQuad d _ = measureConvQuad d e₁ + measureConvQuad d e₂
  dsimp only [measureConvQuad]
  simp only [ConeConv.conv_add_right, ConeMeasure.toRegularSubmodule_add, smul_add, smul_sub]
  abel

lemma measureConv_smul_left (c : ℂ) (μ ν : VectorMeasure.regularSubmodule K ℂ) :
    measureConv (c • μ) ν = c • measureConv μ ν := by
  have hspec : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      coneQuadToReg (jordanConeDecomp ω) = ω := fun ω ↦ (jordanConeDecomp_spec ω).symm
  have hnn : ∀ (r : ℝ≥0) (ω : VectorMeasure.regularSubmodule K ℂ),
      measureConv ((r : ℂ) • ω) ν = (r : ℂ) • measureConv ω ν := fun r ω ↦ by
    let d := jordanConeDecomp ω
    have hd : coneQuadToReg (r • d.1, r • d.2.1, r • d.2.2.1, r • d.2.2.2) = (r : ℂ) • ω := by
      calc coneQuadToReg _ = (r : ℂ) • coneQuadToReg d := by
            simp only [coneQuadToReg, ConeMeasure.toRegularSubmodule_smul, smul_add, smul_sub,
              smul_comm (r : ℂ) Complex.I]
        _ = (r : ℂ) • ω := by rw [hspec ω]
    rw [measureConv_eq_of_coneQuadToReg hd (hspec ν)]
    change measureConvQuad _ (jordanConeDecomp ν) = (r : ℂ) • measureConvQuad d (jordanConeDecomp ν)
    dsimp only [measureConvQuad]
    simp only [ConeConv.conv_smul_left, ConeMeasure.toRegularSubmodule_smul, smul_add, smul_sub,
      smul_comm (r : ℂ) Complex.I]
  have hneg : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      measureConv (-ω) ν = -measureConv ω ν := fun ω ↦ by
    let d := jordanConeDecomp ω
    have hd : coneQuadToReg (d.2.1, d.1, d.2.2.2, d.2.2.1) = -ω := by
      calc coneQuadToReg _ = -coneQuadToReg d := by
            simp only [coneQuadToReg, smul_sub]; abel
        _ = -ω := by rw [hspec ω]
    rw [measureConv_eq_of_coneQuadToReg hd (hspec ν)]
    change measureConvQuad _ (jordanConeDecomp ν) = -measureConvQuad d (jordanConeDecomp ν)
    dsimp only [measureConvQuad]; simp only [smul_add, smul_sub]; abel
  have hI : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      measureConv (Complex.I • ω) ν = Complex.I • measureConv ω ν := fun ω ↦ by
    let d := jordanConeDecomp ω
    have hd : coneQuadToReg (d.2.2.2, d.2.2.1, d.1, d.2.1) = Complex.I • ω := by
      calc coneQuadToReg _ = Complex.I • coneQuadToReg d := by
            simp only [coneQuadToReg, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
            abel
        _ = Complex.I • ω := by rw [hspec ω]
    rw [measureConv_eq_of_coneQuadToReg hd (hspec ν)]
    change measureConvQuad _ (jordanConeDecomp ν) =
      Complex.I • measureConvQuad d (jordanConeDecomp ν)
    dsimp only [measureConvQuad]
    simp only [smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  let a₁ := Real.toNNReal (max c.re 0); let a₂ := Real.toNNReal (max (-c.re) 0)
  let b₁ := Real.toNNReal (max c.im 0); let b₂ := Real.toNNReal (max (-c.im) 0)
  have hc : c = ((a₁ : ℂ) - (a₂ : ℂ)) + Complex.I * ((b₁ : ℂ) - (b₂ : ℂ)) := by
    apply Complex.ext <;> (simp [a₁, a₂, b₁, b₂, max_def]; split_ifs <;> linarith)
  rw [hc, add_smul, sub_smul, mul_smul, sub_smul, measureConv_add_left,
    show measureConv ((a₁ : ℂ) • μ - (a₂ : ℂ) • μ) ν =
      measureConv ((a₁ : ℂ) • μ + -((a₂ : ℂ) • μ)) ν by rw [sub_eq_add_neg],
    measureConv_add_left, hneg, hnn, hnn, ← sub_eq_add_neg, hI,
    show measureConv ((b₁ : ℂ) • μ - (b₂ : ℂ) • μ) ν =
      measureConv ((b₁ : ℂ) • μ + -((b₂ : ℂ) • μ)) ν by rw [sub_eq_add_neg],
    measureConv_add_left, hneg, hnn, hnn, ← sub_eq_add_neg, add_smul, sub_smul, mul_smul, sub_smul]

lemma measureConv_smul_right (c : ℂ) (μ ν : VectorMeasure.regularSubmodule K ℂ) :
    measureConv μ (c • ν) = c • measureConv μ ν := by
  have hspec : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      coneQuadToReg (jordanConeDecomp ω) = ω := fun ω ↦ (jordanConeDecomp_spec ω).symm
  have hnn : ∀ (r : ℝ≥0) (ω : VectorMeasure.regularSubmodule K ℂ),
      measureConv μ ((r : ℂ) • ω) = (r : ℂ) • measureConv μ ω := fun r ω ↦ by
    let e := jordanConeDecomp ω
    have he : coneQuadToReg (r • e.1, r • e.2.1, r • e.2.2.1, r • e.2.2.2) = (r : ℂ) • ω := by
      calc coneQuadToReg _ = (r : ℂ) • coneQuadToReg e := by
            simp only [coneQuadToReg, ConeMeasure.toRegularSubmodule_smul, smul_add, smul_sub,
              smul_comm (r : ℂ) Complex.I]
        _ = (r : ℂ) • ω := by rw [hspec ω]
    rw [measureConv_eq_of_coneQuadToReg (hspec μ) he]
    change measureConvQuad (jordanConeDecomp μ) _ = (r : ℂ) • measureConvQuad (jordanConeDecomp μ) e
    dsimp only [measureConvQuad]
    simp only [ConeConv.conv_smul_right, ConeMeasure.toRegularSubmodule_smul, smul_add, smul_sub,
      smul_comm (r : ℂ) Complex.I]
  have hneg : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      measureConv μ (-ω) = -measureConv μ ω := fun ω ↦ by
    let e := jordanConeDecomp ω
    have he : coneQuadToReg (e.2.1, e.1, e.2.2.2, e.2.2.1) = -ω := by
      calc coneQuadToReg _ = -coneQuadToReg e := by
            simp only [coneQuadToReg, smul_sub]; abel
        _ = -ω := by rw [hspec ω]
    rw [measureConv_eq_of_coneQuadToReg (hspec μ) he]
    change measureConvQuad (jordanConeDecomp μ) _ = -measureConvQuad (jordanConeDecomp μ) e
    dsimp only [measureConvQuad]; simp only [smul_add, smul_sub]; abel
  have hI : ∀ ω : VectorMeasure.regularSubmodule K ℂ,
      measureConv μ (Complex.I • ω) = Complex.I • measureConv μ ω := fun ω ↦ by
    let e := jordanConeDecomp ω
    have he : coneQuadToReg (e.2.2.2, e.2.2.1, e.1, e.2.1) = Complex.I • ω := by
      calc coneQuadToReg _ = Complex.I • coneQuadToReg e := by
            simp only [coneQuadToReg, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
            abel
        _ = Complex.I • ω := by rw [hspec ω]
    rw [measureConv_eq_of_coneQuadToReg (hspec μ) he]
    change measureConvQuad (jordanConeDecomp μ) _ =
      Complex.I • measureConvQuad (jordanConeDecomp μ) e
    dsimp only [measureConvQuad]
    simp only [smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  let a₁ := Real.toNNReal (max c.re 0); let a₂ := Real.toNNReal (max (-c.re) 0)
  let b₁ := Real.toNNReal (max c.im 0); let b₂ := Real.toNNReal (max (-c.im) 0)
  have hc : c = ((a₁ : ℂ) - (a₂ : ℂ)) + Complex.I * ((b₁ : ℂ) - (b₂ : ℂ)) := by
    apply Complex.ext <;> (simp [a₁, a₂, b₁, b₂, max_def]; split_ifs <;> linarith)
  rw [hc, add_smul, sub_smul, mul_smul, sub_smul, measureConv_add_right,
    show measureConv μ ((a₁ : ℂ) • ν - (a₂ : ℂ) • ν) =
      measureConv μ ((a₁ : ℂ) • ν + -((a₂ : ℂ) • ν)) by rw [sub_eq_add_neg],
    measureConv_add_right, hneg, hnn, hnn, ← sub_eq_add_neg, hI,
    show measureConv μ ((b₁ : ℂ) • ν - (b₂ : ℂ) • ν) =
      measureConv μ ((b₁ : ℂ) • ν + -((b₂ : ℂ) • ν)) by rw [sub_eq_add_neg],
    measureConv_add_right, hneg, hnn, hnn, ← sub_eq_add_neg, add_smul, sub_smul, mul_smul, sub_smul]

/-- Convolution on `VectorMeasure.regularSubmodule K ℂ` packaged as a $\mathbb{C}$-bilinear
map. -/
@[expose] def measureConvLM :
    VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ]
      VectorMeasure.regularSubmodule K ℂ where
  toFun μ :=
    { toFun := measureConv μ
      map_add' := measureConv_add_right μ
      map_smul' := fun c ν ↦ measureConv_smul_right c μ ν }
  map_add' μ₁ μ₂ := LinearMap.ext fun ν ↦ measureConv_add_left μ₁ μ₂ ν
  map_smul' c μ := LinearMap.ext fun ν ↦ measureConv_smul_left c μ ν

@[simp] theorem measureConvLM_apply (μ ν : VectorMeasure.regularSubmodule K ℂ) :
    measureConvLM μ ν = measureConv μ ν := rfl

/-- Associativity of complex regular measure convolution (axiom (A1)). -/
theorem measureConv_assoc (μ ν ρ : VectorMeasure.regularSubmodule K ℂ) :
    measureConv (measureConv μ ν) ρ = measureConv μ (measureConv ν ρ) := by
  have hcone : ∀ α β γ : ConeMeasure K,
      measureConvLM (measureConvLM α.toRegularSubmodule β.toRegularSubmodule)
        γ.toRegularSubmodule =
      measureConvLM α.toRegularSubmodule
        (measureConvLM β.toRegularSubmodule γ.toRegularSubmodule) := fun α β γ ↦ by
    simp only [measureConvLM_apply, measureConv_toRegularSubmodule, ConeConv.conv_assoc]
  change measureConvLM (measureConvLM μ ν) ρ = measureConvLM μ (measureConvLM ν ρ)
  rw [jordanConeDecomp_spec μ, jordanConeDecomp_spec ν, jordanConeDecomp_spec ρ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hcone]

/-- Integration of $f \in \mathrm{AP}(K)$ against $\mu * \nu$ for complex regular measures
$\mu, \nu \in M(K)$ equals the Arens product $(\mathrm{measureEval}(\mu) \diamond
\mathrm{measureEval}(\nu))(f)$. -/
theorem measureEval_arensLeftMul_measureEval (μ ν : VectorMeasure.regularSubmodule K ℂ) :
    arensLeftMul hprob (measureEval hprob μ) (measureEval hprob ν) =
      measureEval hprob (measureConv μ ν) := by
  let evalLM : VectorMeasure.regularSubmodule K ℂ →ₗ[ℂ] StrongDual ℂ (AP hprob) :=
    { toFun := measureEval hprob
      map_add' := measureEval_add hprob
      map_smul' := measureEval_smul hprob }
  let mulLM :
      StrongDual ℂ (AP hprob) →ₗ[ℂ] StrongDual ℂ (AP hprob) →ₗ[ℂ] StrongDual ℂ (AP hprob) :=
    { toFun m :=
        { toFun := arensLeftMul hprob m
          map_add' := arensLeftMul_add_right hprob m
          map_smul' := fun c n ↦ arensLeftMul_smul_right hprob c m n }
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hcone : ∀ α β : ConeMeasure K,
      mulLM (evalLM α.toRegularSubmodule) (evalLM β.toRegularSubmodule) =
        evalLM (measureConvLM α.toRegularSubmodule β.toRegularSubmodule) := fun α β ↦ by
    change arensLeftMul hprob (measureEval hprob α.toRegularSubmodule)
      (measureEval hprob β.toRegularSubmodule) =
      measureEval hprob (measureConv α.toRegularSubmodule β.toRegularSubmodule)
    rw [← coneMeasureEval_eq_measureEval, ← coneMeasureEval_eq_measureEval,
      coneMeasureEval_arensLeftMul_coneMeasureEval, measureConv_toRegularSubmodule,
      coneMeasureEval_eq_measureEval]
  change mulLM (evalLM μ) (evalLM ν) = evalLM (measureConvLM μ ν)
  rw [jordanConeDecomp_spec μ, jordanConeDecomp_spec ν]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hcone]

end IntroversionAndArens

end HarmonicAnalysis
