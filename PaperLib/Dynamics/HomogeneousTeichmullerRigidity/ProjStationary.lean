module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Sequences

/-!
# Stationary Projective Measure Families and Base Measures

This module develops the stationary-measure existence and strong-irreducibility theorems over
countable-branch transition systems `(T, w)` on compact metric spaces:

- **Word compositions (`wordMap`, `wordWeight`, `wordOp`)**: iterated branch maps, transition
  weights, and left-to-right linear cocycle products along finite words.
- **Stationary projective families (`exists_stationary_projFamily`)**: diagonal-subsequence
  Krylov–Bogolyubov construction starting from a constant family, producing a stationary family
  `μ : X → ProbabilityMeasure (Proj1 E)` with uniform bounded distortion and TV-Lipschitzness.
- **Zero measure on proper subspaces (`stationary_projFamily_null_of_stronglyIrreducible`)**:
  under strong irreducibility of the generator family, `μ x (fvProjSub V) = 0` for every
  proper subspace `V < ⊤` and every `x : X`.
- **Stationary base measures (`exists_stationary_baseMeasure`)**: Krylov–Bogolyubov fixed point
  for countable-branch transfer operators with uniformly summable weights on a compact metric
  space. -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace

namespace Dynamics

/-! ### 1. Word Compositions and Elementary Probability Integral Bounds -/

section WordComp

variable {X : Type*} {I : Type*} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composition of branch maps along a word `l = [i₀, ..., iₙ₋₁]`:
`wordMap T [i₀, ..., iₙ₋₁] x = T iₙ₋₁ (⋯ (T i₀ x))`. -/
def wordMap (T : I → X → X) : List I → X → X
  | [], x => x
  | i :: l, x => wordMap T l (T i x)

@[simp] lemma wordMap_nil (T : I → X → X) (x : X) : wordMap T [] x = x := rfl

@[simp] lemma wordMap_cons (T : I → X → X) (i : I) (l : List I) (x : X) :
    wordMap T (i :: l) x = wordMap T l (T i x) := rfl

lemma wordMap_append (T : I → X → X) (l₁ l₂ : List I) (x : X) :
    wordMap T (l₁ ++ l₂) x = wordMap T l₂ (wordMap T l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons i l₁ ih => exact ih (T i x)

/-- Product of branch weights along a word `l = [i₀, ..., iₙ₋₁]`:
`wordWeight T w [i₀, ..., iₙ₋₁] x = w i₀ x * w i₁ (T i₀ x) * ⋯`. -/
def wordWeight (T : I → X → X) (w : I → X → ℝ) : List I → X → ℝ
  | [], _ => 1
  | i :: l, x => w i x * wordWeight T w l (T i x)

@[simp] lemma wordWeight_nil (T : I → X → X) (w : I → X → ℝ) (x : X) :
    wordWeight T w [] x = 1 := rfl

@[simp] lemma wordWeight_cons (T : I → X → X) (w : I → X → ℝ) (i : I) (l : List I) (x : X) :
    wordWeight T w (i :: l) x = w i x * wordWeight T w l (T i x) := rfl

lemma wordWeight_append (T : I → X → X) (w : I → X → ℝ) (l₁ l₂ : List I) (x : X) :
    wordWeight T w (l₁ ++ l₂) x = wordWeight T w l₁ x * wordWeight T w l₂ (wordMap T l₁ x) := by
  induction l₁ generalizing x with
  | nil => simp
  | cons i l₁ ih => simp [ih (T i x), mul_assoc]

lemma wordWeight_nonneg {T : I → X → X} {w : I → X → ℝ} (hw : ∀ i x, 0 ≤ w i x) :
    ∀ (l : List I) (x : X), 0 ≤ wordWeight T w l x
  | [], _ => zero_le_one
  | i :: l, x => mul_nonneg (hw i x) (wordWeight_nonneg hw l (T i x))

/-- Left-to-right composition of linear operators along a word `l = [i₀, ..., iₙ₋₁]`:
`wordOp M [i₀, ..., iₙ₋₁] = M i₀ ∘L M i₁ ∘L ⋯ ∘L M iₙ₋₁`. -/
def wordOp (M : I → E →L[ℝ] E) : List I → E →L[ℝ] E
  | [] => ContinuousLinearMap.id ℝ E
  | i :: l => (M i).comp (wordOp M l)

@[simp] lemma wordOp_nil (M : I → E →L[ℝ] E) :
    wordOp M [] = ContinuousLinearMap.id ℝ E := rfl

@[simp] lemma wordOp_cons (M : I → E →L[ℝ] E) (i : I) (l : List I) :
    wordOp M (i :: l) = (M i).comp (wordOp M l) := rfl

lemma wordOp_append (M : I → E →L[ℝ] E) (l₁ l₂ : List I) :
    wordOp M (l₁ ++ l₂) = (wordOp M l₁).comp (wordOp M l₂) := by
  induction l₁ with
  | nil => simp [id_comp]
  | cons i l₁ ih => simp [ih, comp_assoc]

lemma wordOp_injective {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i)) :
    ∀ l : List I, Function.Injective (wordOp M l)
  | [] => Function.injective_id
  | i :: l => (hM i).comp (wordOp_injective hM l)

private lemma abs_integral_bcf_le_norm {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (f : Ω →ᵇ ℝ) :
    |∫ z, f z ∂(μ : Measure Ω)| ≤ ‖f‖ := by
  calc |∫ z, f z ∂(μ : Measure Ω)|
      ≤ ∫ z, |f z| ∂(μ : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, ‖f‖ ∂(μ : Measure Ω) :=
        integral_mono (f.integrable _).abs (integrable_const _) fun z ↦ f.norm_coe_le_norm z
    _ = ‖f‖ := by simp

private lemma integral_bcf_le_norm {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (f : Ω →ᵇ ℝ) :
    ∫ z, f z ∂(μ : Measure Ω) ≤ ‖f‖ :=
  (le_abs_self _).trans (abs_integral_bcf_le_norm μ f)

private lemma abs_integral_bcf_comp_le_norm {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (f : Ω →ᵇ ℝ) {g : Ω → Ω}
    (hg : Continuous g) :
    |∫ z, f (g z) ∂(μ : Measure Ω)| ≤ ‖f‖ := by
  calc |∫ z, f (g z) ∂(μ : Measure Ω)|
      ≤ ∫ z, |f (g z)| ∂(μ : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, ‖f‖ ∂(μ : Measure Ω) :=
        integral_mono ((f.compContinuous ⟨g, hg⟩).integrable _).abs (integrable_const _)
          fun z ↦ f.norm_coe_le_norm (g z)
    _ = ‖f‖ := by simp

private lemma prob_measureReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (s : Set Ω) :
    (μ : Measure Ω).real s ≤ 1 := by
  calc (μ : Measure Ω).real s ≤ (μ : Measure Ω).real Set.univ :=
        measureReal_mono (Set.subset_univ s)
    _ = 1 := by simp [Measure.real_def]

end WordComp

/-! ### 2. Stationary Projective Measure Families -/

section StationaryProjFamily

variable {X : Type*} {I : Type*} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of the projective transfer operator as a measure on `Proj1 E`. -/
noncomputable def projStepMeasure [CompleteSpace E] (T : I → X → X) (w : I → X → ℝ)
    (M : I → E →L[ℝ] E) (hM : ∀ i, Function.Injective (M i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (x : X) : Measure (Proj1 E) :=
  Measure.sum fun i ↦
    ENNReal.ofReal (w i x) • ((μ (T i x) : Measure (Proj1 E)).map (projAct (M i) (hM i)))

lemma isProbabilityMeasure_projStepMeasure [CompleteSpace E] (T : I → X → X) (w : I → X → ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    (M : I → E →L[ℝ] E) (hM : ∀ i, Function.Injective (M i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (x : X) :
    IsProbabilityMeasure (projStepMeasure T w M hM μ x) := by
  refine ⟨?_⟩
  rw [projStepMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ i : I,
      (ENNReal.ofReal (w i x) •
        ((μ (T i x) : Measure (Proj1 E)).map (projAct (M i) (hM i)))) Set.univ =
      ENNReal.ofReal (w i x) := fun i ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_projAct (M i) (hM i)).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hw_nonneg i x) (hw_sum x).summable,
    (hw_sum x).tsum_eq, ENNReal.ofReal_one]

/-- One step of the projective transfer operator on families `X → ProbabilityMeasure (Proj1 E)`. -/
noncomputable def projStepProb [CompleteSpace E] (T : I → X → X) (w : I → X → ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    (M : I → E →L[ℝ] E) (hM : ∀ i, Function.Injective (M i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (x : X) : ProbabilityMeasure (Proj1 E) :=
  ⟨projStepMeasure T w M hM μ x,
    isProbabilityMeasure_projStepMeasure T w hw_nonneg hw_sum M hM μ x⟩

lemma lintegral_projStepMeasure [CompleteSpace E] {T : I → X → X} {w : I → X → ℝ}
    {M : I → E →L[ℝ] E} {hM : ∀ i, Function.Injective (M i)}
    (μ : X → ProbabilityMeasure (Proj1 E)) (x : X)
    {g : Proj1 E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ P, g P ∂(projStepMeasure T w M hM μ x) =
      ∑' i : I, ENNReal.ofReal (w i x) *
        ∫⁻ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) := by
  rw [projStepMeasure, lintegral_sum_measure]
  congr 1; ext i
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hg (continuous_projAct (M i) (hM i)).measurable]

lemma integral_projStepProb [CompleteSpace E] {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (x : X) (f : Proj1 E →ᵇ ℝ) :
    ∫ P, f P ∂(projStepProb T w hw_nonneg hw_sum M hM μ x : Measure (Proj1 E)) =
      ∑' i : I, w i x *
        ∫ P, f (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) := by
  have hnn : ∀ (g : Proj1 E →ᵇ ℝ), (∀ P, 0 ≤ g P) →
      ∫ P, g P ∂(projStepProb T w hw_nonneg hw_sum M hM μ x : Measure (Proj1 E)) =
      ∑' i : I, w i x *
        ∫ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) := by
    intro g hg
    let ν := (projStepProb T w hw_nonneg hw_sum M hM μ x : Measure (Proj1 E))
    have h1 : ENNReal.ofReal (∫ P, g P ∂ν) = ∫⁻ P, ENNReal.ofReal (g P) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (g.integrable ν) (Eventually.of_forall hg)
    have h2 : ∫⁻ P, ENNReal.ofReal (g P) ∂ν =
        ∑' i : I, ENNReal.ofReal (w i x *
          ∫ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) := by
      change ∫⁻ P, ENNReal.ofReal (g P) ∂(projStepMeasure T w M hM μ x) = _
      rw [lintegral_projStepMeasure μ x
        (show Measurable (fun P ↦ ENNReal.ofReal (g P)) from
          (ENNReal.continuous_ofReal.comp g.continuous).measurable)]
      congr 1; ext i
      have hgi : Integrable (fun P ↦ g (projAct (M i) (hM i) P))
          (μ (T i x) : Measure (Proj1 E)) :=
        (g.compContinuous ⟨projAct (M i) (hM i), continuous_projAct (M i) (hM i)⟩).integrable _
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun P ↦ hg _),
        ENNReal.ofReal_mul (hw_nonneg i x)]
    have hsum_i : Summable (fun i : I ↦
        w i x * ∫ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) :=
      Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg (hw_nonneg i x) (integral_nonneg fun _ ↦ hg _))
        (fun i ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_integral_bcf_comp_le_norm (μ (T i x)) g
            (continuous_projAct (M i) (hM i)))) (hw_nonneg i x))
        ((hw_sum x).summable.mul_right ‖g‖)
    have h3 : ∑' i : I, ENNReal.ofReal (w i x *
        ∫ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) =
        ENNReal.ofReal (∑' i : I, w i x *
          ∫ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun i ↦ mul_nonneg (hw_nonneg i x) (integral_nonneg fun _ ↦ hg _)) hsum_i).symm
    have h4 : ENNReal.ofReal (∫ P, g P ∂ν) = ENNReal.ofReal (∑' i : I, w i x *
        ∫ P, g (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) := by
      rw [h1, h2, h3]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg)
      (tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i x) (integral_nonneg fun _ ↦ hg _))).mp h4
  let fp : Proj1 E →ᵇ ℝ := f + BoundedContinuousFunction.const (Proj1 E) ‖f‖
  have hfp : ∀ P, 0 ≤ fp P := fun P ↦ by
    change 0 ≤ f P + ‖f‖
    have h := f.norm_coe_le_norm P
    rw [Real.norm_eq_abs] at h
    linarith [neg_abs_le (f P)]
  have hstep := hnn fp hfp
  have hLHS : ∫ P, fp P ∂(projStepProb T w hw_nonneg hw_sum M hM μ x : Measure (Proj1 E)) =
      ∫ P, f P ∂(projStepProb T w hw_nonneg hw_sum M hM μ x : Measure (Proj1 E)) + ‖f‖ := by
    change ∫ P, (f P + ‖f‖) ∂_ = _
    rw [integral_add (f.integrable _) (integrable_const _)]
    simp
  have hsum_f : Summable (fun i : I ↦
      w i x * ∫ P, f (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) :=
    Summable.of_norm_bounded ((hw_sum x).summable.mul_right ‖f‖) fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_bcf_comp_le_norm (μ (T i x)) f (continuous_projAct (M i) (hM i)))
        (hw_nonneg i x)
  have hRHS : (∑' i : I, w i x *
      ∫ P, fp (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) =
      (∑' i : I, w i x *
        ∫ P, f (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E))) + ‖f‖ := by
    have hsplit : ∀ i : I, w i x *
        ∫ P, fp (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) =
        w i x * ∫ P, f (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) +
        w i x * ‖f‖ := fun i ↦ by
      have hi : ∫ P, fp (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) =
          ∫ P, f (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)) + ‖f‖ := by
        change ∫ P, (f (projAct (M i) (hM i) P) + ‖f‖) ∂_ = _
        have hi_int : Integrable (fun P ↦ f (projAct (M i) (hM i) P))
            (μ (T i x) : Measure (Proj1 E)) :=
          (f.compContinuous ⟨_, continuous_projAct (M i) (hM i)⟩).integrable _
        rw [integral_add hi_int (integrable_const _)]
        simp
      rw [hi, mul_add]
    simp_rw [hsplit]
    rw [hsum_f.tsum_add ((hw_sum x).summable.mul_right ‖f‖), tsum_mul_right, (hw_sum x).tsum_eq,
      one_mul]
  linarith

private lemma lintegral_iter_projStepProb [CompleteSpace E] {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    (ν₀ : ProbabilityMeasure (Proj1 E)) (n : ℕ) (x : X)
    {g : Proj1 E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ P, g P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) =
      ∑' l : { l : List I // l.length = n },
        ENNReal.ofReal (wordWeight T w l.1 x) *
          ∫⁻ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E)) := by
  induction n generalizing x g with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : { l : List I // l.length = 0 })
      fun l hl ↦ absurd (Subtype.ext (List.eq_nil_of_length_eq_zero l.2)) hl]
    simp [projAct_id]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∫⁻ P, g P ∂(projStepMeasure T w M hM _ x) = _
    rw [lintegral_projStepMeasure _ x hg]
    let e : I × { l : List I // l.length = n } ≃ { l : List I // l.length = n + 1 } :=
      { toFun := fun p ↦ ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
        invFun := fun l ↦ match l with
          | ⟨i :: rest, h⟩ => (i, ⟨rest, Nat.succ.inj h⟩)
          | ⟨[], h⟩ => absurd h (Nat.succ_ne_zero n).symm
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun l ↦ by
          rcases l with ⟨_ | ⟨i, rest⟩, h⟩
          · exact absurd h (Nat.succ_ne_zero n).symm
          · rfl }
    rw [← e.tsum_eq, tsum_prod']
    congr 1; ext i
    change ENNReal.ofReal (w i x) *
        ∫⁻ P, (g ∘ projAct (M i) (hM i)) P ∂_ = _
    rw [ih (T i x) (hg.comp (continuous_projAct (M i) (hM i)).measurable), ← ENNReal.tsum_mul_left]
    congr 1; ext l
    simp only [e, Equiv.coe_fn_mk, wordWeight_cons, ENNReal.ofReal_mul (hw_nonneg i x), mul_assoc]
    congr 2
    refine lintegral_congr fun P ↦ ?_
    simp only [Function.comp_apply, wordOp_cons]
    rw [← projAct_comp]

private lemma wordWeight_tsum_eq_one {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    (n : ℕ) (x : X) :
    HasSum (fun l : { l : List I // l.length = n } ↦ wordWeight T w l.1 x) 1 := by
  induction n generalizing x with
  | zero =>
    have hsum : HasSum (fun l : { l : List I // l.length = 0 } ↦ wordWeight T w l.1 x)
        (wordWeight T w ([] : List I) x) :=
      hasSum_single (⟨[], rfl⟩ : { l : List I // l.length = 0 }) fun l hl ↦
        absurd (Subtype.ext (List.eq_nil_of_length_eq_zero l.2)) hl
    simpa using hsum
  | succ n ih =>
    let e : I × { l : List I // l.length = n } ≃ { l : List I // l.length = n + 1 } :=
      { toFun := fun p ↦ ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
        invFun := fun l ↦ match l with
          | ⟨i :: rest, h⟩ => (i, ⟨rest, Nat.succ.inj h⟩)
          | ⟨[], h⟩ => absurd h (Nat.succ_ne_zero n).symm
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun l ↦ by
          rcases l with ⟨_ | ⟨i, rest⟩, h⟩
          · exact absurd h (Nat.succ_ne_zero n).symm
          · rfl }
    rw [← e.hasSum_iff]
    have hprod : ∀ i : I, HasSum (fun l : { l : List I // l.length = n } ↦
        wordWeight T w (i :: l.1) x) (w i x) := fun i ↦ by
      simpa [wordWeight_cons] using (ih (T i x)).mul_left (w i x)
    have hsum_all : Summable (fun p : I × { l : List I // l.length = n } ↦
        wordWeight T w (p.1 :: p.2.1) x) := by
      refine summable_of_sum_le (fun p ↦ wordWeight_nonneg hw_nonneg _ x) (c := 1) fun s ↦ ?_
      have hENN : ENNReal.ofReal (∑ p ∈ s, wordWeight T w (p.1 :: p.2.1) x) ≤ 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ wordWeight_nonneg hw_nonneg _ x]
        calc ∑ p ∈ s, ENNReal.ofReal (wordWeight T w (p.1 :: p.2.1) x)
            ≤ ∑' p : I × { l : List I // l.length = n },
                ENNReal.ofReal (wordWeight T w (p.1 :: p.2.1) x) :=
              sum_le_tsum s
          _ = ∑' i : I, ∑' l : { l : List I // l.length = n },
                ENNReal.ofReal (wordWeight T w (i :: l.1) x) := tsum_prod'
          _ = ∑' i : I, ENNReal.ofReal (w i x) := by
              congr 1; ext i
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (fun l ↦ wordWeight_nonneg hw_nonneg _ x) (hprod i).summable, (hprod i).tsum_eq]
          _ = 1 := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hw_nonneg i x) (hw_sum x).summable,
                (hw_sum x).tsum_eq, ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_one] at hENN
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hENN
    have hts : ∑' p : I × { l : List I // l.length = n },
        wordWeight T w (p.1 :: p.2.1) x = 1 := by
      rw [hsum_all.tsum_prod' fun i ↦ (hprod i).summable]
      simp_rw [(hprod _).tsum_eq]
      exact (hw_sum x).tsum_eq
    change HasSum (fun p : I × { l : List I // l.length = n } ↦
      wordWeight T w (p.1 :: p.2.1) x) 1
    exact hts ▸ hsum_all.hasSum

private lemma integral_iter_projStepProb [CompleteSpace E] {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    (ν₀ : ProbabilityMeasure (Proj1 E)) (n : ℕ) (x : X) (f : Proj1 E →ᵇ ℝ) :
    ∫ P, f P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) =
      ∑' l : { l : List I // l.length = n },
        wordWeight T w l.1 x *
          ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E)) := by
  have hwt := wordWeight_tsum_eq_one (T := T) hw_nonneg hw_sum n x
  have hnn : ∀ (g : Proj1 E →ᵇ ℝ), (∀ P, 0 ≤ g P) →
      ∫ P, g P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) =
      ∑' l : { l : List I // l.length = n },
        wordWeight T w l.1 x *
          ∫ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E)) := by
    intro g hg
    let ν := (((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
      ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E))
    have h1 : ENNReal.ofReal (∫ P, g P ∂ν) = ∫⁻ P, ENNReal.ofReal (g P) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (g.integrable ν) (Eventually.of_forall hg)
    have h2 : ∫⁻ P, ENNReal.ofReal (g P) ∂ν =
        ∑' l : { l : List I // l.length = n }, ENNReal.ofReal (wordWeight T w l.1 x *
          ∫ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E))) := by
      dsimp only [ν]
      rw [lintegral_iter_projStepProb hw_nonneg hw_sum hM ν₀ n x
        (show Measurable (fun P ↦ ENNReal.ofReal (g P)) from
          (ENNReal.continuous_ofReal.comp g.continuous).measurable)]
      congr 1; ext l
      have hgl : Integrable (fun P ↦ g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P))
          (ν₀ : Measure (Proj1 E)) :=
        (g.compContinuous ⟨_, continuous_projAct _ (wordOp_injective hM l.1)⟩).integrable _
      rw [← ofReal_integral_eq_lintegral_ofReal hgl (Eventually.of_forall fun _ ↦ hg _),
        ENNReal.ofReal_mul (wordWeight_nonneg hw_nonneg l.1 x)]
    have hsum_l : Summable (fun l : { l : List I // l.length = n } ↦
        wordWeight T w l.1 x *
          ∫ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E))) :=
      Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (wordWeight_nonneg hw_nonneg l.1 x) (integral_nonneg fun _ ↦ hg _))
        (fun l ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_integral_bcf_comp_le_norm ν₀ g
            (continuous_projAct _ (wordOp_injective hM l.1)))) (wordWeight_nonneg hw_nonneg l.1 x))
        (hwt.summable.mul_right ‖g‖)
    have h3 : ∑' l : { l : List I // l.length = n }, ENNReal.ofReal (wordWeight T w l.1 x *
          ∫ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E))) =
        ENNReal.ofReal (∑' l : { l : List I // l.length = n }, wordWeight T w l.1 x *
          ∫ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E))) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun (l : { l : List I // l.length = n }) ↦
          mul_nonneg (wordWeight_nonneg hw_nonneg l.1 x) (integral_nonneg fun _ ↦ hg _))
        hsum_l).symm
    have h4 : ENNReal.ofReal (∫ P, g P ∂ν) = ENNReal.ofReal (∑' l : { l : List I // l.length = n },
        wordWeight T w l.1 x *
          ∫ P, g (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E))) := h1.trans (h2.trans h3)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg)
      (tsum_nonneg fun (l : { l : List I // l.length = n }) ↦
        mul_nonneg (wordWeight_nonneg hw_nonneg l.1 x) (integral_nonneg fun _ ↦ hg _))).mp h4
  let fp : Proj1 E →ᵇ ℝ := f + BoundedContinuousFunction.const (Proj1 E) ‖f‖
  have hfp : ∀ P, 0 ≤ fp P := fun P ↦ by
    change 0 ≤ f P + ‖f‖
    have h := f.norm_coe_le_norm P
    rw [Real.norm_eq_abs] at h
    linarith [neg_abs_le (f P)]
  have hstep := hnn fp hfp
  have hLHS : ∫ P, fp P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) =
      ∫ P, f P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) + ‖f‖ := by
    change ∫ P, (f P + ‖f‖) ∂_ = _
    rw [integral_add (f.integrable _) (integrable_const _)]
    simp
  have hsum_f : Summable (fun l : { l : List I // l.length = n } ↦
      wordWeight T w l.1 x *
        ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
          ∂(ν₀ : Measure (Proj1 E))) :=
    Summable.of_norm_bounded (hwt.summable.mul_right ‖f‖) fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wordWeight_nonneg hw_nonneg l.1 x)]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_bcf_comp_le_norm ν₀ f (continuous_projAct _ (wordOp_injective hM l.1)))
        (wordWeight_nonneg hw_nonneg l.1 x)
  have hRHS : (∑' l : { l : List I // l.length = n }, wordWeight T w l.1 x *
      ∫ P, fp (projAct (wordOp M l.1) (wordOp_injective hM l.1) P) ∂(ν₀ : Measure (Proj1 E))) =
      (∑' l : { l : List I // l.length = n }, wordWeight T w l.1 x *
        ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P) ∂(ν₀ : Measure (Proj1 E))) +
      ‖f‖ := by
    have hsplit : ∀ l : { l : List I // l.length = n }, wordWeight T w l.1 x *
        ∫ P, fp (projAct (wordOp M l.1) (wordOp_injective hM l.1) P) ∂(ν₀ : Measure (Proj1 E)) =
        wordWeight T w l.1 x *
          ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P) ∂(ν₀ : Measure (Proj1 E)) +
        wordWeight T w l.1 x * ‖f‖ := fun l ↦ by
      have hl : ∫ P, fp (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E)) =
          ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
            ∂(ν₀ : Measure (Proj1 E)) + ‖f‖ := by
        change ∫ P, (f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P) + ‖f‖) ∂_ = _
        have hl_int : Integrable
            (fun P ↦ f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P))
            (ν₀ : Measure (Proj1 E)) :=
          (f.compContinuous ⟨_, continuous_projAct _ (wordOp_injective hM l.1)⟩).integrable _
        rw [integral_add hl_int (integrable_const _)]
        simp
      rw [hl, mul_add]
    simp_rw [hsplit]
    rw [hsum_f.tsum_add (hwt.summable.mul_right ‖f‖), tsum_mul_right, hwt.tsum_eq, one_mul]
  linarith

private lemma iter_projStepProb_dist [CompleteSpace E] {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    {D : ℝ} (hdist : ∀ (l : List I) (x y : X), wordWeight T w l x ≤ D * wordWeight T w l y)
    (ν₀ : ProbabilityMeasure (Proj1 E)) (n : ℕ) (x y : X) (f : Proj1 E →ᵇ ℝ) (hf : ∀ P, 0 ≤ f P) :
    ∫ P, f P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) ≤
      D * ∫ P, f P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) y :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) := by
  rw [integral_iter_projStepProb hw_nonneg hw_sum hM ν₀ n x f,
    integral_iter_projStepProb hw_nonneg hw_sum hM ν₀ n y f, ← tsum_mul_left]
  have hsum_x : Summable (fun l : { l : List I // l.length = n } ↦ wordWeight T w l.1 x *
      ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
        ∂(ν₀ : Measure (Proj1 E))) :=
    Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (wordWeight_nonneg hw_nonneg l.1 x) (integral_nonneg fun _ ↦ hf _))
      (fun l ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_integral_bcf_comp_le_norm ν₀ f
          (continuous_projAct _ (wordOp_injective hM l.1)))) (wordWeight_nonneg hw_nonneg l.1 x))
      ((wordWeight_tsum_eq_one (T := T) hw_nonneg hw_sum n x).summable.mul_right ‖f‖)
  have hsum_y : Summable (fun l : { l : List I // l.length = n } ↦ D * (wordWeight T w l.1 y *
      ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P)
        ∂(ν₀ : Measure (Proj1 E)))) :=
    Summable.mul_left D <| Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (wordWeight_nonneg hw_nonneg l.1 y) (integral_nonneg fun _ ↦ hf _))
      (fun l ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_integral_bcf_comp_le_norm ν₀ f
          (continuous_projAct _ (wordOp_injective hM l.1)))) (wordWeight_nonneg hw_nonneg l.1 y))
      ((wordWeight_tsum_eq_one (T := T) hw_nonneg hw_sum n y).summable.mul_right ‖f‖)
  refine Summable.tsum_le_tsum (fun l ↦ ?_) hsum_x hsum_y
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hdist l.1 x y) (integral_nonneg fun _ ↦ hf _)

private lemma iter_projStepProb_lip [MetricSpace X] [CompleteSpace E] {T : I → X → X}
    {w : I → X → ℝ} (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ (l : List I) (x y : X),
      |wordWeight T w l x - wordWeight T w l y| ≤ L * dist x y * wordWeight T w l x)
    (ν₀ : ProbabilityMeasure (Proj1 E)) (n : ℕ) (x y : X) (f : Proj1 E →ᵇ ℝ) :
    |∫ P, f P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) x :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E)) -
      ∫ P, f P ∂(((projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀) y :
        ProbabilityMeasure (Proj1 E)) : Measure (Proj1 E))| ≤
      L * dist x y * ‖f‖ := by
  rw [integral_iter_projStepProb hw_nonneg hw_sum hM ν₀ n x f,
    integral_iter_projStepProb hw_nonneg hw_sum hM ν₀ n y f]
  let g : { l : List I // l.length = n } → ℝ := fun l ↦
    ∫ P, f (projAct (wordOp M l.1) (wordOp_injective hM l.1) P) ∂(ν₀ : Measure (Proj1 E))
  have hg_le : ∀ l, |g l| ≤ ‖f‖ := fun l ↦
    abs_integral_bcf_comp_le_norm ν₀ f (continuous_projAct _ (wordOp_injective hM l.1))
  have hwx := wordWeight_tsum_eq_one (T := T) hw_nonneg hw_sum n x
  have hwy := wordWeight_tsum_eq_one (T := T) hw_nonneg hw_sum n y
  have hsx : Summable (fun l ↦ wordWeight T w l.1 x * g l) :=
    Summable.of_norm_bounded (hwx.summable.mul_right ‖f‖) fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wordWeight_nonneg hw_nonneg l.1 x)]
      exact mul_le_mul_of_nonneg_left (hg_le l) (wordWeight_nonneg hw_nonneg l.1 x)
  have hsy : Summable (fun l ↦ wordWeight T w l.1 y * g l) :=
    Summable.of_norm_bounded (hwy.summable.mul_right ‖f‖) fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wordWeight_nonneg hw_nonneg l.1 y)]
      exact mul_le_mul_of_nonneg_left (hg_le l) (wordWeight_nonneg hw_nonneg l.1 y)
  rw [← hsx.tsum_sub hsy]
  have hdom : Summable (fun l : { l : List I // l.length = n } ↦
      (L * dist x y * ‖f‖) * wordWeight T w l.1 x) :=
    hwx.summable.mul_left (L * dist x y * ‖f‖)
  have hsub_le : ∀ l, |wordWeight T w l.1 x * g l - wordWeight T w l.1 y * g l| ≤
      (L * dist x y * ‖f‖) * wordWeight T w l.1 x := fun l ↦ by
    rw [← sub_mul, abs_mul]
    calc |wordWeight T w l.1 x - wordWeight T w l.1 y| * |g l|
        ≤ (L * dist x y * wordWeight T w l.1 x) * ‖f‖ :=
          mul_le_mul (hlip l.1 x y) (hg_le l) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hL dist_nonneg) (wordWeight_nonneg hw_nonneg l.1 x))
      _ = (L * dist x y * ‖f‖) * wordWeight T w l.1 x := by ring
  have habs_sum : Summable (fun l : { l : List I // l.length = n } ↦
      |wordWeight T w l.1 x * g l - wordWeight T w l.1 y * g l|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hsub_le hdom
  have hnorm_sum : Summable (fun l : { l : List I // l.length = n } ↦
      ‖wordWeight T w l.1 x * g l - wordWeight T w l.1 y * g l‖) := by
    simpa only [Real.norm_eq_abs] using habs_sum
  calc |∑' l, (wordWeight T w l.1 x * g l - wordWeight T w l.1 y * g l)|
      ≤ ∑' l, |wordWeight T w l.1 x * g l - wordWeight T w l.1 y * g l| := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq
          (tsum_congr fun _ ↦ Real.norm_eq_abs _)
    _ ≤ ∑' l, (L * dist x y * ‖f‖) * wordWeight T w l.1 x :=
        Summable.tsum_le_tsum hsub_le habs_sum hdom
    _ = L * dist x y * ‖f‖ := by rw [tsum_mul_left, hwx.tsum_eq, mul_one]

private lemma finset_sum_measure_apply {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure Ω) (A : Set Ω) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert has]

private lemma integrable_finset_sum_measure {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure Ω) {f : Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure Ω) {f : Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ z, f z ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ z, f z ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : Integrable f (ν a) := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable f (ν i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, integral_add_measure ha (integrable_finset_sum_measure s ν hs),
      ih hs, Finset.sum_insert has]

/-- Finite Cesàro average of probability measures `(1 / (N + 1)) ∑_{n=0}^N μₙ`. -/
noncomputable def cesaroProb {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → ProbabilityMeasure Ω)
    (N : ℕ) : ProbabilityMeasure Ω :=
  ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (N + 1), (μ n : Measure Ω), by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

lemma integral_cesaroProb {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : ℕ → ProbabilityMeasure Ω) (N : ℕ) (f : Ω →ᵇ ℝ) :
    ∫ z, f z ∂(cesaroProb μ N : Measure Ω) =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫ z, f z ∂(μ n : Measure Ω) := by
  change ∫ z, f z ∂((((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ n ∈ Finset.range (N + 1), (μ n : Measure Ω)) : Measure Ω) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finset_sum_measure _ _ (fun n _ ↦ f.integrable (μ n : Measure Ω))]

/-- **Existence of Stationary Projective Measure Families**: given a countable-branch transition
system `(T, w)` on a compact metric space `X` whose `n`-step weights `wordWeight T w l` satisfy
uniform bounded distortion (`D`) and uniform multiplicative Lipschitzness (`L`), together with
injective operators `M : I → E →L[ℝ] E` on a finite-dimensional nontrivial real inner product
space `E`, there exists a stationary family `μ : X → ProbabilityMeasure (Proj1 E)` satisfying:
1. Stationarity as measures: `μ x = ∑' i, w i x • (projAct (M i))_* (μ (T i x))`;
2. Uniform bounded distortion on all measurable sets: `(μ x).real A ≤ D * (μ y).real A`;
3. Uniform total-variation Lipschitzness on all measurable sets:
   `|(μ x).real A - (μ y).real A| ≤ L * dist x y` and
   `|∫ f ∂μ x - ∫ f ∂μ y| ≤ L * dist x y * ‖f‖`. -/
theorem exists_stationary_projFamily [MetricSpace X] [CompactSpace X] [Nonempty X]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hdist : ∀ (l : List I) (x y : X), wordWeight T w l x ≤ D * wordWeight T w l y)
    (hlip : ∀ (l : List I) (x y : X),
      |wordWeight T w l x - wordWeight T w l y| ≤ L * dist x y * wordWeight T w l x) :
    ∃ μ : X → ProbabilityMeasure (Proj1 E),
      (∀ x : X, (μ x : Measure (Proj1 E)) = projStepMeasure T w M hM μ x) ∧
      (∀ (x y : X) (A : Set (Proj1 E)), MeasurableSet A →
        (μ x : Measure (Proj1 E)).real A ≤ D * (μ y : Measure (Proj1 E)).real A) ∧
      (∀ (x y : X) (A : Set (Proj1 E)), MeasurableSet A →
        |(μ x : Measure (Proj1 E)).real A - (μ y : Measure (Proj1 E)).real A| ≤
          L * dist x y) ∧
      (∀ (x y : X) (f : Proj1 E →ᵇ ℝ),
        |∫ P, f P ∂(μ x : Measure (Proj1 E)) - ∫ P, f P ∂(μ y : Measure (Proj1 E))| ≤
          L * dist x y * ‖f‖) := by
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Proj1 E))
  let ν₀ : ProbabilityMeasure (Proj1 E) := ⟨Measure.dirac P₀, inferInstance⟩
  let iter : ℕ → X → ProbabilityMeasure (Proj1 E) :=
    fun n ↦ (projStepProb T w hw_nonneg hw_sum M hM)^[n] (fun _ ↦ ν₀)
  let avg : ℕ → X → ProbabilityMeasure (Proj1 E) :=
    fun N x ↦ cesaroProb (fun n ↦ iter n x) N
  have havg_dist : ∀ (N : ℕ) (x y : X) (f : Proj1 E →ᵇ ℝ), (∀ P, 0 ≤ f P) →
      ∫ P, f P ∂(avg N x : Measure (Proj1 E)) ≤
        D * ∫ P, f P ∂(avg N y : Measure (Proj1 E)) := by
    intro N x y f hf
    rw [integral_cesaroProb, integral_cesaroProb]
    have hN : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
    rw [← mul_assoc, mul_comm D, mul_assoc]
    conv_rhs => rw [Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦
        iter_projStepProb_dist hw_nonneg hw_sum hM hdist ν₀ n x y f hf) hN
  have havg_lip : ∀ (N : ℕ) (x y : X) (f : Proj1 E →ᵇ ℝ),
      |∫ P, f P ∂(avg N x : Measure (Proj1 E)) - ∫ P, f P ∂(avg N y : Measure (Proj1 E))| ≤
        L * dist x y * ‖f‖ := by
    intro N x y f
    rw [integral_cesaroProb, integral_cesaroProb, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹)]
    calc ((N + 1 : ℕ) : ℝ)⁻¹ *
          |∑ n ∈ Finset.range (N + 1),
            (∫ P, f P ∂(iter n x : Measure (Proj1 E)) -
              ∫ P, f P ∂(iter n y : Measure (Proj1 E)))|
        ≤ ((N + 1 : ℕ) : ℝ)⁻¹ *
          ∑ n ∈ Finset.range (N + 1),
            |∫ P, f P ∂(iter n x : Measure (Proj1 E)) -
              ∫ P, f P ∂(iter n y : Measure (Proj1 E))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _n ∈ Finset.range (N + 1), (L * dist x y * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦
              iter_projStepProb_lip hw_nonneg hw_sum hM hL hlip ν₀ n x y f) (by positivity)
      _ = L * dist x y * ‖f‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨μ_dense, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ℕ → ProbabilityMeasure (Proj1 E)))).tendsto_subseq
      (x := fun N k ↦ avg N (s k)) (fun _ ↦ Set.mem_univ _)
  have hconv : ∀ x : X, ∃ ν : ProbabilityMeasure (Proj1 E),
      Tendsto (fun m ↦ avg (φ m) x) atTop (𝓝 ν) := by
    intro x
    obtain ⟨ν, -, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (Proj1 E)))).tendsto_subseq
        (x := fun m ↦ avg (φ m) x) (fun _ ↦ Set.mem_univ _)
    refine ⟨ν, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_⟩
    have hcauchy : CauchySeq (fun m ↦ ∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      by_cases hL0 : L * ‖f‖ = 0
      · have hzero : ∀ m, ∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) =
            ∫ P, f P ∂(avg (φ m) (s 0) : Measure (Proj1 E)) := fun m ↦ by
          have h := havg_lip (φ m) x (s 0) f
          have hr : L * dist x (s 0) * ‖f‖ = 0 := by
            calc L * dist x (s 0) * ‖f‖ = (L * ‖f‖) * dist x (s 0) := by ring
              _ = 0 := by rw [hL0, zero_mul]
          rw [hr] at h
          exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
        have hlim0 : Tendsto (fun m ↦ ∫ P, f P ∂(avg (φ m) (s 0) : Measure (Proj1 E)))
            atTop (𝓝 (∫ P, f P ∂(μ_dense 0 : Measure (Proj1 E)))) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
            ((continuous_apply 0).continuousAt.tendsto.comp hφ_lim)) f
        simpa [hzero] using Metric.cauchySeq_iff.mp hlim0.cauchySeq ε hε
      · have hLf_pos : 0 < L * ‖f‖ :=
          lt_of_le_of_ne (mul_nonneg hL (norm_nonneg f)) (Ne.symm hL0)
        have hball : (Metric.ball x (ε / (3 * (L * ‖f‖)))).Nonempty :=
          ⟨x, Metric.mem_ball_self (by positivity)⟩
        obtain ⟨k, hk⟩ := hs_dense.exists_mem_open Metric.isOpen_ball hball
        have hk_dist : dist x (s k) < ε / (3 * (L * ‖f‖)) := by
          simpa [Metric.mem_ball, dist_comm] using hk
        have hlimk : Tendsto (fun m ↦ ∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)))
            atTop (𝓝 (∫ P, f P ∂(μ_dense k : Measure (Proj1 E)))) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
            ((continuous_apply k).continuousAt.tendsto.comp hφ_lim)) f
        obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hlimk.cauchySeq (ε / 3) (by positivity)
        refine ⟨N₀, fun m hm n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have h1 := havg_lip (φ m) x (s k) f
        have h2 := havg_lip (φ n) x (s k) f
        have h3 : |∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)) -
            ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E))| < ε / 3 := by
          simpa [Real.dist_eq] using hN₀ m hm n hn
        have hmul : L * dist x (s k) * ‖f‖ < ε / 3 := by
          calc L * dist x (s k) * ‖f‖ = (L * ‖f‖) * dist x (s k) := by ring
            _ < (L * ‖f‖) * (ε / (3 * (L * ‖f‖))) := mul_lt_mul_of_pos_left hk_dist hLf_pos
            _ = (L * ‖f‖ / (L * ‖f‖)) * (ε / 3) := by ring
            _ = ε / 3 := by rw [div_self hLf_pos.ne', one_mul]
        have htri : |∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ n) x : Measure (Proj1 E))| ≤
            |∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E))| +
            |∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E))| +
            |∫ P, f P ∂(avg (φ n) x : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E))| := by
          have hsub :
              (∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) -
                ∫ P, f P ∂(avg (φ n) x : Measure (Proj1 E))) =
              (∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) -
                ∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E))) +
              (∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)) -
                ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E))) -
              (∫ P, f P ∂(avg (φ n) x : Measure (Proj1 E)) -
                ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E))) := by ring
          rw [hsub]
          have ha := abs_sub
            ((∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) -
                ∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E))) +
              (∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)) -
                ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E))))
            (∫ P, f P ∂(avg (φ n) x : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E)))
          have hb := abs_add_le
            (∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)))
            (∫ P, f P ∂(avg (φ m) (s k) : Measure (Proj1 E)) -
              ∫ P, f P ∂(avg (φ n) (s k) : Measure (Proj1 E)))
          linarith
        linarith
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hsub_lim : Tendsto (fun j ↦ ∫ P, f P ∂(avg (φ (ψ j)) x : Measure (Proj1 E)))
        atTop (𝓝 (∫ P, f P ∂(ν : Measure (Proj1 E)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_lim) f
    have hc_eq : c = ∫ P, f P ∂(ν : Measure (Proj1 E)) :=
      tendsto_nhds_unique (hc.comp hψ_mono.tendsto_atTop) hsub_lim
    rwa [← hc_eq]
  let μ : X → ProbabilityMeasure (Proj1 E) := fun x ↦ (hconv x).choose
  have hμ_lim : ∀ x : X, Tendsto (fun m ↦ avg (φ m) x) atTop (𝓝 (μ x)) :=
    fun x ↦ (hconv x).choose_spec
  have hμ_int_dist : ∀ (x y : X) (f : Proj1 E →ᵇ ℝ), (∀ P, 0 ≤ f P) →
      ∫ P, f P ∂(μ x : Measure (Proj1 E)) ≤ D * ∫ P, f P ∂(μ y : Measure (Proj1 E)) := by
    intro x y f hf
    exact le_of_tendsto_of_tendsto
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ_lim x)) f)
      (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ_lim y)) f).const_mul D)
      (Eventually.of_forall fun m ↦ havg_dist (φ m) x y f hf)
  have hμ_int_lip : ∀ (x y : X) (f : Proj1 E →ᵇ ℝ),
      |∫ P, f P ∂(μ x : Measure (Proj1 E)) - ∫ P, f P ∂(μ y : Measure (Proj1 E))| ≤
        L * dist x y * ‖f‖ := by
    intro x y f
    exact le_of_tendsto
      (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ_lim x)) f).sub
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ_lim y)) f)).abs
      (Eventually.of_forall fun m ↦ havg_lip (φ m) x y f)
  have hμ_stat : ∀ x : X, (μ x : Measure (Proj1 E)) = projStepMeasure T w M hM μ x := by
    intro x
    have hprob : IsProbabilityMeasure (projStepMeasure T w M hM μ x) :=
      isProbabilityMeasure_projStepMeasure T w hw_nonneg hw_sum M hM μ x
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ x : Measure (Proj1 E)))
      (ν := projStepMeasure T w M hM μ x) fun f ↦ ?_
    change ∫ P, f P ∂(μ x : Measure (Proj1 E)) =
      ∫ P, f P ∂(projStepProb T w hw_nonneg hw_sum M hM μ x : Measure (Proj1 E))
    rw [integral_projStepProb hw_nonneg hw_sum hM μ x f]
    have htele : ∀ N : ℕ,
        (∑' i : I, w i x *
          ∫ P, f (projAct (M i) (hM i) P) ∂(avg N (T i x) : Measure (Proj1 E))) -
        ∫ P, f P ∂(avg N x : Measure (Proj1 E)) =
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          (∫ P, f P ∂(iter (N + 1) x : Measure (Proj1 E)) -
            ∫ P, f P ∂(iter 0 x : Measure (Proj1 E))) := by
      intro N
      have hLHS : ∑' i : I, w i x *
          ∫ P, f (projAct (M i) (hM i) P) ∂(avg N (T i x) : Measure (Proj1 E)) =
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
            ∫ P, f P ∂(iter (n + 1) x : Measure (Proj1 E)) := by
        have hstep_n : ∀ n : ℕ, ∫ P, f P ∂(iter (n + 1) x : Measure (Proj1 E)) =
            ∑' i : I, w i x *
              ∫ P, f (projAct (M i) (hM i) P) ∂(iter n (T i x) : Measure (Proj1 E)) := fun n ↦ by
          dsimp only [iter]
          rw [Function.iterate_succ_apply']
          exact integral_projStepProb hw_nonneg hw_sum hM _ x f
        simp_rw [hstep_n]
        have hsum_i : ∀ n : ℕ, Summable (fun i : I ↦ w i x *
            ∫ P, f (projAct (M i) (hM i) P) ∂(iter n (T i x) : Measure (Proj1 E))) := fun n ↦
          Summable.of_norm_bounded ((hw_sum x).summable.mul_right ‖f‖) fun i ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
            exact mul_le_mul_of_nonneg_left
              (abs_integral_bcf_comp_le_norm (iter n (T i x)) f (continuous_projAct (M i) (hM i)))
              (hw_nonneg i x)
        rw [← Summable.tsum_finsetSum (fun n _ ↦ hsum_i n), ← tsum_mul_left]
        congr 1; ext i
        have hfi : ∫ P, f (projAct (M i) (hM i) P) ∂(avg N (T i x) : Measure (Proj1 E)) =
            ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
              ∫ P, f (projAct (M i) (hM i) P) ∂(iter n (T i x) : Measure (Proj1 E)) :=
          integral_cesaroProb (fun n ↦ iter n (T i x)) N
            (f.compContinuous ⟨projAct (M i) (hM i), continuous_projAct (M i) (hM i)⟩)
        rw [hfi, ← Finset.mul_sum]
        ring
      rw [hLHS, integral_cesaroProb, ← mul_sub]
      congr 1
      rw [← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun n ↦ ∫ P, f P ∂(iter n x : Measure (Proj1 E))) (N + 1)]
    have hRHS_lim : Tendsto (fun m ↦
        ∑' i : I, w i x *
          ∫ P, f (projAct (M i) (hM i) P) ∂(avg (φ m) (T i x) : Measure (Proj1 E)))
        atTop (𝓝 (∑' i : I, w i x *
          ∫ P, f (projAct (M i) (hM i) P) ∂(μ (T i x) : Measure (Proj1 E)))) := by
      refine tendsto_tsum_of_dominated_convergence
        ((hw_sum x).summable.mul_right ‖f‖) (fun i ↦ ?_) (Eventually.of_forall fun m i ↦ ?_)
      · exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ_lim (T i x)))
          (f.compContinuous ⟨projAct (M i) (hM i), continuous_projAct (M i) (hM i)⟩)).const_mul
          (w i x)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_bcf_comp_le_norm (avg (φ m) (T i x)) f (continuous_projAct (M i) (hM i)))
          (hw_nonneg i x)
    have hdiff_lim : Tendsto (fun m ↦
        (∑' i : I, w i x *
          ∫ P, f (projAct (M i) (hM i) P) ∂(avg (φ m) (T i x) : Measure (Proj1 E))) -
        ∫ P, f P ∂(avg (φ m) x : Measure (Proj1 E))) atTop (𝓝 0) := by
      simp_rw [htele]
      refine squeeze_zero_norm (a := fun m ↦ ((φ m + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖f‖)) (fun m ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((φ m + 1 : ℕ) : ℝ)⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := abs_integral_bcf_le_norm (iter (φ m + 1) x) f
        have h2 := abs_integral_bcf_le_norm (iter 0 x) f
        linarith [abs_sub (∫ P, f P ∂(iter (φ m + 1) x : Measure (Proj1 E)))
          (∫ P, f P ∂(iter 0 x : Measure (Proj1 E)))]
      · have h0 : Tendsto (fun m ↦ ((φ m + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖f‖)) atTop (𝓝 (0 * (2 * ‖f‖))) :=
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp
              ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))).mul_const (2 * ‖f‖)
        simpa using h0
    have hdiff_lim' := hRHS_lim.sub ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (hμ_lim x)) f)
    linarith [tendsto_nhds_unique hdiff_lim' hdiff_lim]
  refine ⟨μ, hμ_stat, fun x y A hA ↦ ?_, fun x y A hA ↦ ?_, hμ_int_lip⟩
  · exact measure_real_le_mul_of_forall_integral_le hD (hμ_int_dist x y) hA
  · refine abs_measure_real_sub_le_of_forall_integral_sub_le (mul_nonneg hL dist_nonneg)
      (fun f hf ↦ ?_) hA
    have hfn : ‖f‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro P
      rw [Real.norm_eq_abs, abs_of_nonneg (hf P).1]
      exact (hf P).2
    calc |∫ P, f P ∂(μ x : Measure (Proj1 E)) - ∫ P, f P ∂(μ y : Measure (Proj1 E))|
        ≤ L * dist x y * ‖f‖ := hμ_int_lip x y f
      _ ≤ L * dist x y * 1 := mul_le_mul_of_nonneg_left hfn (mul_nonneg hL dist_nonneg)
      _ = L * dist x y := mul_one _

end StationaryProjFamily

/-! ### 3. Strong Irreducibility Implies Zero Measure on Proper Projective Subspaces -/

section StrongIrreducibilityNull

variable {X : Type*} {I : Type*} {E : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [MetricSpace X] [CompactSpace X] [Nonempty X] in
lemma projStepMeasure_real_projSubspace {T : I → X → X} {w : I → X → ℝ}
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    (μ : X → ProbabilityMeasure (Proj1 E)) (x : X) (V : Submodule ℝ E) :
    (projStepMeasure T w M hM μ x).real (fvProjSub V) =
      ∑' i : I, w i x *
        (μ (T i x) : Measure (Proj1 E)).real (fvProjSub (V.comap (M i).toLinearMap)) := by
  have hmeas : MeasurableSet (fvProjSub V) := measurableSet_projSubspace V
  have hsum : Summable (fun i : I ↦ w i x *
      (μ (T i x) : Measure (Proj1 E)).real (fvProjSub (V.comap (M i).toLinearMap))) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw_nonneg i x) measureReal_nonneg)
      (fun i ↦ mul_le_of_le_one_right (hw_nonneg i x) (prob_measureReal_le_one _ _))
      (hw_sum x).summable
  have hENN : (projStepMeasure T w M hM μ x) (fvProjSub V) =
      ENNReal.ofReal (∑' i : I, w i x *
        (μ (T i x) : Measure (Proj1 E)).real (fvProjSub (V.comap (M i).toLinearMap))) := by
    rw [projStepMeasure, Measure.sum_apply _ hmeas,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw_nonneg i x) measureReal_nonneg) hsum]
    congr 1; ext i
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_projAct (M i) (hM i)).measurable hmeas,
      preimage_projAct_projSubspace, ENNReal.ofReal_mul (hw_nonneg i x), Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Measure.real_def, hENN, ENNReal.toReal_ofReal
    (tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i x) measureReal_nonneg)]

/-- **Strong Irreducibility Implies No Proper Subspace Carries Positive Mass**: if a stationary
projective family `μ : X → ProbabilityMeasure (Proj1 E)` has positive transition weights, uniform
bounded distortion, and uniform TV-Lipschitzness, and the generator family `{M i}` is strongly
irreducible, then `(μ x) (fvProjSub V) = 0` for every proper subspace `V < ⊤` and every
`x : X`. -/
theorem stationary_projFamily_null_of_stronglyIrreducible
    {T : I → X → X} {w : I → X → ℝ}
    (hw_pos : ∀ i x, 0 < w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {M : I → E →L[ℝ] E} (hM : ∀ i, Function.Injective (M i))
    (hirred : ∀ (s : Finset (Submodule ℝ E)),
      (∀ U ∈ s, U ≠ ⊤) →
      (∀ i : I, ∀ U ∈ s, Submodule.map (M i).toLinearMap U ∈ s) →
      ∀ U ∈ s, U = ⊥)
    {μ : X → ProbabilityMeasure (Proj1 E)} {D L : ℝ} (hD : 0 < D)
    (hstat : ∀ x : X, (μ x : Measure (Proj1 E)) = projStepMeasure T w M hM μ x)
    (hdist : ∀ (x y : X) (A : Set (Proj1 E)), MeasurableSet A →
      (μ x : Measure (Proj1 E)).real A ≤ D * (μ y : Measure (Proj1 E)).real A)
    (hlip : ∀ (x y : X) (A : Set (Proj1 E)), MeasurableSet A →
      |(μ x : Measure (Proj1 E)).real A - (μ y : Measure (Proj1 E)).real A| ≤ L * dist x y)
    {V : Submodule ℝ E} (hV : V ≠ ⊤) (x : X) :
    (μ x : Measure (Proj1 E)) (fvProjSub V) = 0 := by
  classical
  have hw_nonneg : ∀ i x, 0 ≤ w i x := fun i x ↦ (hw_pos i x).le
  by_contra hne0
  have hreal_pos : 0 < (μ x : Measure (Proj1 E)).real (fvProjSub V) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
  have hex : ∃ d : ℕ, ∃ (W : Submodule ℝ E) (y : X),
      W ≠ ⊤ ∧ Module.finrank ℝ W = d ∧ 0 < (μ y : Measure (Proj1 E)).real (fvProjSub W) :=
    ⟨Module.finrank ℝ V, V, x, hV, rfl, hreal_pos⟩
  let d₀ : ℕ := Nat.find hex
  obtain ⟨W₀, y₀, hW₀_ne, hW₀_dim, hW₀_pos⟩ := Nat.find_spec hex
  have hW₀_dim' : Module.finrank ℝ W₀ = d₀ := hW₀_dim
  have hd₀_min : ∀ (W : Submodule ℝ E) (y : X), W ≠ ⊤ → Module.finrank ℝ W < d₀ →
      (μ y : Measure (Proj1 E)).real (fvProjSub W) = 0 := by
    intro W y hW hlt
    by_contra h0
    have hpos : 0 < (μ y : Measure (Proj1 E)).real (fvProjSub W) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    exact Nat.find_min hex hlt ⟨W, y, hW, rfl, hpos⟩
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hbot : W₀ = ⊥ := Submodule.finrank_eq_zero.mp (hW₀_dim'.trans hd0)
    rw [hbot, fvProjSub_bot] at hW₀_pos
    simp at hW₀_pos
  have hd₀_lt : d₀ < Module.finrank ℝ E := by
    rw [← hW₀_dim']
    exact Submodule.finrank_lt hW₀_ne
  have hdisj : ∀ (W₁ W₂ : Submodule ℝ E) (y : X),
      Module.finrank ℝ W₁ = d₀ → Module.finrank ℝ W₂ = d₀ → W₁ ≠ W₂ →
      (μ y : Measure (Proj1 E)).real (fvProjSub W₁ ∩ fvProjSub W₂) = 0 := by
    intro W₁ W₂ y h1 h2 hne
    rw [← fvProjSub_inf]
    have hinf_lt : W₁ ⊓ W₂ < W₁ := lt_of_le_of_ne inf_le_left fun heq ↦ by
      have hle : W₁ ≤ W₂ := (le_inf_iff.mp heq.ge).2
      exact hne (Submodule.eq_of_le_of_finrank_eq hle (h1.trans h2.symm))
    have hdim_lt : Module.finrank ℝ ↥(W₁ ⊓ W₂) < d₀ := by
      rw [← h1]
      exact Submodule.finrank_lt_finrank_of_lt hinf_lt
    have hinf_ne : W₁ ⊓ W₂ ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hdim_lt
      omega
    exact hd₀_min (W₁ ⊓ W₂) y hinf_ne hdim_lt
  have hfin_sum : ∀ (F : Finset (Submodule ℝ E)) (y : X),
      (∀ W ∈ F, Module.finrank ℝ W = d₀) →
      ∑ W ∈ F, (μ y : Measure (Proj1 E)).real (fvProjSub W) ≤ 1 := by
    intro F y hF
    have haux : ∀ (G : Finset (Submodule ℝ E)), (∀ W ∈ G, Module.finrank ℝ W = d₀) →
        (μ y : Measure (Proj1 E)).real (⋃ W ∈ G, fvProjSub W) =
          ∑ W ∈ G, (μ y : Measure (Proj1 E)).real (fvProjSub W) := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _; simp
      | @insert W G hWG ih =>
        intro hG
        have hWdim : Module.finrank ℝ W = d₀ := hG W (Finset.mem_insert_self W G)
        have hGdim : ∀ U ∈ G, Module.finrank ℝ U = d₀ :=
          fun U hU ↦ hG U (Finset.mem_insert_of_mem hU)
        rw [Finset.set_biUnion_insert, Finset.sum_insert hWG, ← ih hGdim]
        have hmeasG : MeasurableSet (⋃ U ∈ G, fvProjSub U) :=
          G.measurableSet_biUnion fun U _ ↦ measurableSet_projSubspace U
        have hinter0 : (μ y : Measure (Proj1 E)).real
            (fvProjSub W ∩ ⋃ U ∈ G, fvProjSub U) = 0 := by
          rw [Set.inter_iUnion₂]
          refine le_antisymm ?_ measureReal_nonneg
          calc (μ y : Measure (Proj1 E)).real (⋃ U ∈ G, fvProjSub W ∩ fvProjSub U)
              ≤ ∑ U ∈ G, (μ y : Measure (Proj1 E)).real (fvProjSub W ∩ fvProjSub U) :=
                measureReal_biUnion_finset_le G _
            _ = ∑ U ∈ G, (0 : ℝ) := Finset.sum_congr rfl fun U hU ↦
                hdisj W U y hWdim (hGdim U hU) fun heq ↦ hWG (heq ▸ hU)
            _ = 0 := by simp
        have hadd := measure_union_add_inter (μ := (μ y : Measure (Proj1 E)))
          (s := fvProjSub W) hmeasG
        have hadd_real : (μ y : Measure (Proj1 E)).real
              (fvProjSub W ∪ ⋃ U ∈ G, fvProjSub U) +
            (μ y : Measure (Proj1 E)).real (fvProjSub W ∩ ⋃ U ∈ G, fvProjSub U) =
            (μ y : Measure (Proj1 E)).real (fvProjSub W) +
            (μ y : Measure (Proj1 E)).real (⋃ U ∈ G, fvProjSub U) := by
          rw [Measure.real_def, Measure.real_def, Measure.real_def, Measure.real_def,
            ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd,
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        linarith
    rw [← haux F hF]
    exact prob_measureReal_le_one (μ y) _
  let vals : Set ℝ := { r : ℝ | ∃ (W : Submodule ℝ E) (y : X),
    Module.finrank ℝ W = d₀ ∧ r = (μ y : Measure (Proj1 E)).real (fvProjSub W) }
  have hvals_ne : vals.Nonempty := ⟨_, W₀, y₀, hW₀_dim', rfl⟩
  have hvals_bdd : BddAbove vals :=
    ⟨1, by rintro _ ⟨_, y, _, rfl⟩; exact prob_measureReal_le_one (μ y) _⟩
  let m : ℝ := sSup vals
  have hm_pos : 0 < m := lt_of_lt_of_le hW₀_pos (le_csSup hvals_bdd ⟨W₀, y₀, hW₀_dim', rfl⟩)
  have hm_le : ∀ (W : Submodule ℝ E) (y : X), Module.finrank ℝ W = d₀ →
      (μ y : Measure (Proj1 E)).real (fvProjSub W) ≤ m :=
    fun W y hW ↦ le_csSup hvals_bdd ⟨W, y, hW, rfl⟩
  let x₀ : X := Classical.arbitrary X
  let Cset : Set (Submodule ℝ E) :=
    { W : Submodule ℝ E | Module.finrank ℝ W = d₀ ∧
      m / (2 * D) ≤ (μ x₀ : Measure (Proj1 E)).real (fvProjSub W) }
  have hC_finite : Cset.Finite := by
    by_contra hinf
    have hinf' : Cset.Infinite := hinf
    obtain ⟨F, hFC, hFcard⟩ := hinf'.exists_subset_card_eq (Nat.floor (2 * D / m) + 1)
    have hsum1 := hfin_sum F x₀ fun W hW ↦ (hFC hW).1
    have hsum_lb : (F.card : ℝ) * (m / (2 * D)) ≤
        ∑ W ∈ F, (μ x₀ : Measure (Proj1 E)).real (fvProjSub W) := by
      calc (F.card : ℝ) * (m / (2 * D))
          = ∑ _W ∈ F, (m / (2 * D)) := by simp
        _ ≤ ∑ W ∈ F, (μ x₀ : Measure (Proj1 E)).real (fvProjSub W) :=
            Finset.sum_le_sum fun W hW ↦ (hFC hW).2
    have hcard_gt : 2 * D / m < (F.card : ℝ) := by
      rw [hFcard, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (2 * D / m)
    have hgt1 : 1 < (F.card : ℝ) * (m / (2 * D)) := by
      have hpos : 0 < m / (2 * D) := by positivity
      calc (1 : ℝ) = (2 * D / m) * (m / (2 * D)) := by field_simp
        _ < (F.card : ℝ) * (m / (2 * D)) := mul_lt_mul_of_pos_right hcard_gt hpos
    linarith
  have hcont_W : ∀ W : Submodule ℝ E,
      Continuous (fun y : X ↦ (μ y : Measure (Proj1 E)).real (fvProjSub W)) := by
    intro W
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (max L 1), by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hlip z y (fvProjSub W) (measurableSet_projSubspace W)
    have hLmax : L ≤ max L 1 := le_max_left L 1
    have hmax_pos : (0 : ℝ) < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    calc |(μ z : Measure (Proj1 E)).real (fvProjSub W) -
            (μ y : Measure (Proj1 E)).real (fvProjSub W)|
        ≤ L * dist z y := h1
      _ ≤ max L 1 * dist z y := mul_le_mul_of_nonneg_right hLmax dist_nonneg
      _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hz hmax_pos
      _ = ε := mul_div_cancel₀ ε hmax_pos.ne'
  have hC_att : ∀ W : Submodule ℝ E, ∃ y : X, ∀ z : X,
      (μ z : Measure (Proj1 E)).real (fvProjSub W) ≤
        (μ y : Measure (Proj1 E)).real (fvProjSub W) := by
    intro W
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hcont_W W).continuousOn
    exact ⟨y, fun z ↦ hy (Set.mem_univ z)⟩
  let sMax : Finset (Submodule ℝ E) :=
    hC_finite.toFinset.filter fun W ↦ ∃ y : X, (μ y : Measure (Proj1 E)).real (fvProjSub W) = m
  have hsMax_ne : sMax.Nonempty := by
    have hC_ne : hC_finite.toFinset.Nonempty := by
      obtain ⟨r, ⟨W, y, hW, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hvals_ne (half_lt_self hm_pos)
      refine ⟨W, hC_finite.mem_toFinset.mpr ⟨hW, ?_⟩⟩
      have hd := hdist y x₀ (fvProjSub W) (measurableSet_projSubspace W)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D)]
      linarith
    let maxVal : Submodule ℝ E → ℝ := fun W ↦
      (μ (hC_att W).choose : Measure (Proj1 E)).real (fvProjSub W)
    obtain ⟨Wmax, hWmax_mem, hWmax_ge⟩ := Finset.exists_max_image hC_finite.toFinset maxVal hC_ne
    have hWmax_eq : maxVal Wmax = m := by
      apply le_antisymm
      · exact hm_le Wmax _ (hC_finite.mem_toFinset.mp hWmax_mem).1
      · refine csSup_le hvals_ne ?_
        rintro _ ⟨W, y, hW, rfl⟩
        by_cases hbig : m / 2 ≤ (μ y : Measure (Proj1 E)).real (fvProjSub W)
        · have hWC : W ∈ hC_finite.toFinset := by
            rw [hC_finite.mem_toFinset]
            refine ⟨hW, ?_⟩
            have hd := hdist y x₀ (fvProjSub W) (measurableSet_projSubspace W)
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D)]
            linarith
          exact le_trans ((hC_att W).choose_spec y) (hWmax_ge W hWC)
        · push Not at hbig
          have hge : m / 2 ≤ maxVal Wmax := by
            obtain ⟨r, ⟨W', y', hW', rfl⟩, hr⟩ :=
              exists_lt_of_lt_csSup hvals_ne (half_lt_self hm_pos)
            have hW'C : W' ∈ hC_finite.toFinset := by
              rw [hC_finite.mem_toFinset]
              refine ⟨hW', ?_⟩
              have hd := hdist y' x₀ (fvProjSub W') (measurableSet_projSubspace W')
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D)]
              linarith
            exact le_trans hr.le (le_trans ((hC_att W').choose_spec y') (hWmax_ge W' hW'C))
          linarith
    exact ⟨Wmax, Finset.mem_filter.mpr ⟨hWmax_mem, (hC_att Wmax).choose, hWmax_eq⟩⟩
  have hcomap_mem : ∀ (i : I) (W : Submodule ℝ E), W ∈ sMax →
      W.comap (M i).toLinearMap ∈ sMax := by
    intro i W hW
    obtain ⟨hWC, y, hy⟩ := Finset.mem_filter.mp hW
    have hWdim : Module.finrank ℝ W = d₀ := (hC_finite.mem_toFinset.mp hWC).1
    have hle_comap : ∀ j : I,
        Module.finrank ℝ (W.comap (M j).toLinearMap) = d₀ := fun j ↦ by
      let eM : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (M j).toLinearMap
        ⟨hM j, LinearMap.injective_iff_surjective.mp (hM j)⟩
      have heq : W.comap (M j).toLinearMap = W.map eM.symm.toLinearMap := by
        ext z
        simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        constructor
        · intro hz; exact ⟨eM z, hz, eM.symm_apply_apply z⟩
        · rintro ⟨u, hu, rfl⟩
          change eM (eM.symm u) ∈ W
          rwa [eM.apply_symm_apply]
      rw [heq, LinearEquiv.finrank_map_eq, hWdim]
    have hstat_y : m = ∑' j : I, w j y *
        (μ (T j y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M j).toLinearMap)) := by
      rw [← hy, hstat y]
      exact projStepMeasure_real_projSubspace hw_nonneg hw_sum hM μ y W
    have hterm_le : ∀ j : I, w j y *
        (μ (T j y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M j).toLinearMap)) ≤
        w j y * m := fun j ↦
      mul_le_mul_of_nonneg_left (hm_le _ (T j y) (hle_comap j)) (hw_nonneg j y)
    have hsum_lhs : Summable (fun j : I ↦ w j y *
        (μ (T j y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M j).toLinearMap))) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nonneg j y) measureReal_nonneg)
        hterm_le ((hw_sum y).summable.mul_right m)
    have hsum_rhs : Summable (fun j : I ↦ w j y * m) := (hw_sum y).summable.mul_right m
    have hdiff0 : ∑' j : I, (w j y * m - w j y *
        (μ (T j y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M j).toLinearMap))) = 0 := by
      rw [hsum_rhs.tsum_sub hsum_lhs, tsum_mul_right, (hw_sum y).tsum_eq, one_mul, ← hstat_y,
        sub_self]
    have hterm_eq : w i y * m - w i y *
        (μ (T i y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M i).toLinearMap)) = 0 := by
      by_contra hne
      have hpos_i : 0 < w i y * m - w i y *
          (μ (T i y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M i).toLinearMap)) :=
        lt_of_le_of_ne (sub_nonneg.mpr (hterm_le i)) (Ne.symm hne)
      have hge_i : w i y * m - w i y *
          (μ (T i y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M i).toLinearMap)) ≤
          ∑' j : I, (w j y * m - w j y *
            (μ (T j y) : Measure (Proj1 E)).real (fvProjSub (W.comap (M j).toLinearMap))) :=
        (hsum_rhs.sub hsum_lhs).le_tsum i fun j _ ↦ sub_nonneg.mpr (hterm_le j)
      linarith
    have hmi_eq : (μ (T i y) : Measure (Proj1 E)).real
        (fvProjSub (W.comap (M i).toLinearMap)) = m := by
      have h1 : w i y * (m - (μ (T i y) : Measure (Proj1 E)).real
          (fvProjSub (W.comap (M i).toLinearMap))) = 0 := by linarith
      have h2 := (mul_eq_zero.mp h1).resolve_left (hw_pos i y).ne'
      linarith
    refine Finset.mem_filter.mpr ⟨hC_finite.mem_toFinset.mpr ⟨hle_comap i, ?_⟩, T i y, hmi_eq⟩
    have hd := hdist (T i y) x₀ (fvProjSub (W.comap (M i).toLinearMap))
      (measurableSet_projSubspace _)
    rw [hmi_eq] at hd
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * D)]
    linarith
  have hmap_mem : ∀ (i : I) (W : Submodule ℝ E), W ∈ sMax →
      Submodule.map (M i).toLinearMap W ∈ sMax := by
    intro i W hW
    have hsurj : Function.Surjective (M i).toLinearMap :=
      LinearMap.injective_iff_surjective.mp (hM i)
    let f : Submodule ℝ E → Submodule ℝ E := fun U ↦ U.comap (M i).toLinearMap
    have hmaps : Set.MapsTo f (sMax : Set (Submodule ℝ E)) (sMax : Set (Submodule ℝ E)) :=
      fun U hU ↦ hcomap_mem i U hU
    have hinj : Set.InjOn f (sMax : Set (Submodule ℝ E)) := by
      intro U₁ _ U₂ _ heq
      ext z
      obtain ⟨u, rfl⟩ := hsurj z
      have h1 : u ∈ f U₁ ↔ u ∈ f U₂ := by rw [heq]
      exact h1
    have hsurj_on : Set.SurjOn f (sMax : Set (Submodule ℝ E)) (sMax : Set (Submodule ℝ E)) :=
      Finset.surjOn_of_injOn_of_card_le f hmaps hinj le_rfl
    obtain ⟨U, hU_mem, hUf⟩ := hsurj_on hW
    have hU_eq : U = Submodule.map (M i).toLinearMap W := by
      ext z
      obtain ⟨u, rfl⟩ := hsurj z
      simp only [Submodule.mem_map]
      constructor
      · intro hz
        refine ⟨u, ?_, rfl⟩
        rw [← hUf]
        exact hz
      · rintro ⟨v, hv, hvu⟩
        have hvu' : v = u := hM i hvu
        rw [hvu', ← hUf] at hv
        exact hv
    rwa [← hU_eq]
  have hsMax_top : ∀ U ∈ sMax, U ≠ ⊤ := by
    intro U hU htop
    have hdim : Module.finrank ℝ U = d₀ :=
      (hC_finite.mem_toFinset.mp (Finset.mem_filter.mp hU).1).1
    rw [htop, finrank_top] at hdim
    omega
  obtain ⟨U₀, hU₀⟩ := hsMax_ne
  have hbot := hirred sMax hsMax_top hmap_mem U₀ hU₀
  have hdim0 : Module.finrank ℝ U₀ = d₀ :=
    (hC_finite.mem_toFinset.mp (Finset.mem_filter.mp hU₀).1).1
  rw [hbot, finrank_bot] at hdim0
  omega

end StrongIrreducibilityNull

/-! ### 4. Krylov–Bogolyubov Stationary Base Measures -/

section StationaryBaseMeasure

variable {X : Type*} {I : Type*} [Countable I]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- One step of the adjoint transfer operator on base measures on `X`:
`(Q ν)(A) = ∑' i, ∫_{T i ⁻¹' A} w i x dν(x)`. -/
noncomputable def baseStepMeasure (T : I → X → X) (w : I → X → ℝ) (ν : Measure X) : Measure X :=
  Measure.sum fun i ↦ (ν.withDensity fun x ↦ ENNReal.ofReal (w i x)).map (T i)

omit [CompactSpace X] [Nonempty X] in
lemma isProbabilityMeasure_baseStepMeasure {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    (ν : ProbabilityMeasure X) :
    IsProbabilityMeasure (baseStepMeasure T w (ν : Measure X)) := by
  refine ⟨?_⟩
  rw [baseStepMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ i : I,
      (((ν : Measure X).withDensity fun x ↦ ENNReal.ofReal (w i x)).map (T i)) Set.univ =
      ∫⁻ x, ENNReal.ofReal (w i x) ∂(ν : Measure X) := fun i ↦ by
    rw [Measure.map_apply (hT i).measurable MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hterm]
  rw [← lintegral_tsum fun i ↦
    (show Measurable (fun x ↦ ENNReal.ofReal (w i x)) from
      (ENNReal.continuous_ofReal.comp (hw_cont i)).measurable).aemeasurable]
  have h1 : (fun x ↦ ∑' i : I, ENNReal.ofReal (w i x)) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext x
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hw_nonneg i x) (hw_sum x).summable,
      (hw_sum x).tsum_eq, ENNReal.ofReal_one]
  rw [h1, lintegral_const, measure_univ, one_mul]

/-- Adjoint transfer operator `Q : ProbabilityMeasure X → ProbabilityMeasure X`. -/
noncomputable def baseStepProb {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨baseStepMeasure T w (ν : Measure X),
    isProbabilityMeasure_baseStepMeasure hT hw_cont hw_nonneg hw_sum ν⟩

omit [Countable I] [CompactSpace X] [Nonempty X] in
lemma lintegral_baseStepMeasure {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (ν : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(baseStepMeasure T w ν) =
      ∑' i : I, ∫⁻ x, ENNReal.ofReal (w i x) * g (T i x) ∂ν := by
  rw [baseStepMeasure, lintegral_sum_measure]
  congr 1; ext i
  rw [lintegral_map hg (hT i).measurable,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun x ↦ ENNReal.ofReal (w i x)) from
        (ENNReal.continuous_ofReal.comp (hw_cont i)).measurable)
      (show Measurable (fun x ↦ g (T i x)) from hg.comp (hT i).measurable)]
  rfl

omit [Nonempty X] in
lemma integral_baseStepProb {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {b : I → ℝ} (hb_sum : Summable b) (hb_le : ∀ i x, w i x ≤ b i)
    (ν : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(baseStepProb hT hw_cont hw_nonneg hw_sum ν : Measure X) =
      ∫ x, (∑' i : I, w i x * f (T i x)) ∂(ν : Measure X) := by
  have hcont_tsum : ∀ (g : X →ᵇ ℝ), Continuous (fun x : X ↦ ∑' i : I, w i x * g (T i x)) := by
    intro g
    refine continuous_tsum (fun i ↦ (hw_cont i).mul (g.continuous.comp (hT i)))
      (hb_sum.mul_right ‖g‖) fun i x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
    exact mul_le_mul (hb_le i x) (g.norm_coe_le_norm _) (abs_nonneg _)
      (le_trans (hw_nonneg i x) (hb_le i x))
  have hnn : ∀ (g : X →ᵇ ℝ), (∀ x, 0 ≤ g x) →
      ∫ x, g x ∂(baseStepProb hT hw_cont hw_nonneg hw_sum ν : Measure X) =
      ∫ x, (∑' i : I, w i x * g (T i x)) ∂(ν : Measure X) := by
    intro g hg
    let Qν := (baseStepProb hT hw_cont hw_nonneg hw_sum ν : Measure X)
    have hts_int : Integrable (fun x ↦ ∑' i : I, w i x * g (T i x)) (ν : Measure X) :=
      (hcont_tsum g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hts_nn : ∀ x, 0 ≤ ∑' i : I, w i x * g (T i x) :=
      fun x ↦ tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i x) (hg _)
    have hLHS : ENNReal.ofReal (∫ x, g x ∂Qν) = ∫⁻ x, ENNReal.ofReal (g x) ∂Qν :=
      ofReal_integral_eq_lintegral_ofReal (g.integrable Qν) (Eventually.of_forall hg)
    have hRHS : ENNReal.ofReal (∫ x, (∑' i : I, w i x * g (T i x)) ∂(ν : Measure X)) =
        ∫⁻ x, ENNReal.ofReal (∑' i : I, w i x * g (T i x)) ∂(ν : Measure X) :=
      ofReal_integral_eq_lintegral_ofReal hts_int (Eventually.of_forall hts_nn)
    have heq : ∫⁻ x, ENNReal.ofReal (g x) ∂Qν =
        ∫⁻ x, ENNReal.ofReal (∑' i : I, w i x * g (T i x)) ∂(ν : Measure X) := by
      change ∫⁻ x, ENNReal.ofReal (g x) ∂(baseStepMeasure T w (ν : Measure X)) = _
      have hm_prod : ∀ i : I,
          AEMeasurable (fun x ↦ ENNReal.ofReal (w i x) * ENNReal.ofReal (g (T i x)))
            (ν : Measure X) := fun i ↦
        ((ENNReal.continuous_ofReal.comp (hw_cont i)).measurable.mul
          (ENNReal.continuous_ofReal.comp (g.continuous.comp (hT i))).measurable).aemeasurable
      rw [lintegral_baseStepMeasure hT hw_cont (ν : Measure X)
        (show Measurable (fun x ↦ ENNReal.ofReal (g x)) from
          (ENNReal.continuous_ofReal.comp g.continuous).measurable),
        ← lintegral_tsum hm_prod]
      congr 1; ext x
      have hsum_x : Summable (fun i : I ↦ w i x * g (T i x)) :=
        Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw_nonneg i x) (hg _))
          (fun i ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (g.norm_coe_le_norm _))
            (hw_nonneg i x))
          ((hw_sum x).summable.mul_right ‖g‖)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw_nonneg i x) (hg _)) hsum_x]
      congr 1; ext i
      exact (ENNReal.ofReal_mul (hw_nonneg i x)).symm
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg) (integral_nonneg hts_nn)).mp
      (by rw [hLHS, heq, ← hRHS])
  let fp : X →ᵇ ℝ := f + BoundedContinuousFunction.const X ‖f‖
  have hfp : ∀ x, 0 ≤ fp x := fun x ↦ by
    change 0 ≤ f x + ‖f‖
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    linarith [neg_abs_le (f x)]
  have hstep := hnn fp hfp
  have hLHS : ∫ x, fp x ∂(baseStepProb hT hw_cont hw_nonneg hw_sum ν : Measure X) =
      ∫ x, f x ∂(baseStepProb hT hw_cont hw_nonneg hw_sum ν : Measure X) + ‖f‖ := by
    change ∫ x, (f x + ‖f‖) ∂_ = _
    rw [integral_add (f.integrable _) (integrable_const _)]
    simp
  have hfun_eq : (fun x ↦ ∑' i : I, w i x * fp (T i x)) =
      fun x ↦ (∑' i : I, w i x * f (T i x)) + ‖f‖ := by
    ext x
    have hsum_f : Summable (fun i : I ↦ w i x * f (T i x)) :=
      Summable.of_norm_bounded ((hw_sum x).summable.mul_right ‖f‖) fun i ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hw_nonneg i x)
    have hsplit : ∀ i : I, w i x * fp (T i x) = w i x * f (T i x) + w i x * ‖f‖ := fun i ↦ by
      change w i x * (f (T i x) + ‖f‖) = _
      ring
    simp_rw [hsplit]
    rw [hsum_f.tsum_add ((hw_sum x).summable.mul_right ‖f‖), tsum_mul_right, (hw_sum x).tsum_eq,
      one_mul]
  have hRHS : ∫ x, (∑' i : I, w i x * fp (T i x)) ∂(ν : Measure X) =
      ∫ x, (∑' i : I, w i x * f (T i x)) ∂(ν : Measure X) + ‖f‖ := by
    rw [hfun_eq, integral_add
      ((hcont_tsum f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)]
    simp
  linarith

/-- **Krylov–Bogolyubov Stationary Base Measure**: any countable-branch Markov transition system
`(T, w)` on a compact metric space `X` with continuous branches, continuous weights summing to `1`,
and a summable uniform dominating bound `w i x ≤ b i` admits a stationary Borel probability
measure `ν` satisfying `ν = baseStepMeasure T w ν`. -/
theorem exists_stationary_baseMeasure {T : I → X → X} (hT : ∀ i, Continuous (T i))
    {w : I → X → ℝ} (hw_cont : ∀ i, Continuous (w i))
    (hw_nonneg : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ x, HasSum (fun i ↦ w i x) 1)
    {b : I → ℝ} (hb_sum : Summable b) (hb_le : ∀ i x, w i x ≤ b i) :
    ∃ ν : ProbabilityMeasure X,
      (ν : Measure X) = baseStepMeasure T w (ν : Measure X) := by
  let Q : ProbabilityMeasure X → ProbabilityMeasure X :=
    baseStepProb hT hw_cont hw_nonneg hw_sum
  have hQ_cont : Continuous Q := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have hcont_g : Continuous (fun x : X ↦ ∑' i : I, w i x * f (T i x)) :=
      continuous_tsum (fun i ↦ (hw_cont i).mul (f.continuous.comp (hT i)))
        (hb_sum.mul_right ‖f‖) fun i x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
          exact mul_le_mul (hb_le i x) (f.norm_coe_le_norm _) (abs_nonneg _)
            (le_trans (hw_nonneg i x) (hb_le i x))
    have hfun : (fun ν : ProbabilityMeasure X ↦ ∫ x, f x ∂(Q ν : Measure X)) =
        fun ν : ProbabilityMeasure X ↦ ∫ x, (∑' i : I, w i x * f (T i x)) ∂(ν : Measure X) := by
      ext ν
      exact integral_baseStepProb hT hw_cont hw_nonneg hw_sum hb_sum hb_le ν f
    rw [hfun]
    exact ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x ↦ ∑' i : I, w i x * f (T i x), hcont_g⟩ : C(X, ℝ))
  let x₀ : X := Classical.arbitrary X
  let ν₀ : ProbabilityMeasure X := ⟨Measure.dirac x₀, inferInstance⟩
  let iter : ℕ → ProbabilityMeasure X := fun n ↦ Q^[n] ν₀
  let avg : ℕ → ProbabilityMeasure X := fun N ↦ cesaroProb iter N
  obtain ⟨ν, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure X))).tendsto_subseq
      (x := avg) (fun _ ↦ Set.mem_univ _)
  have hQ_lim : Tendsto (fun m ↦ Q (avg (φ m))) atTop (𝓝 (Q ν)) :=
    hQ_cont.continuousAt.tendsto.comp hφ_lim
  refine ⟨ν, ?_⟩
  have hQν : Q ν = ν := by
    refine ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure
        (μ := (Q ν : Measure X)) (ν := (ν : Measure X)) fun f ↦ ?_)
    have htele : ∀ N : ℕ,
        ∫ x, f x ∂(Q (avg N) : Measure X) - ∫ x, f x ∂(avg N : Measure X) =
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          (∫ x, f x ∂(iter (N + 1) : Measure X) - ∫ x, f x ∂(iter 0 : Measure X)) := by
      intro N
      have hcont_g : Continuous (fun x : X ↦ ∑' i : I, w i x * f (T i x)) :=
        continuous_tsum (fun i ↦ (hw_cont i).mul (f.continuous.comp (hT i)))
          (hb_sum.mul_right ‖f‖) fun i x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg i x)]
            exact mul_le_mul (hb_le i x) (f.norm_coe_le_norm _) (abs_nonneg _)
              (le_trans (hw_nonneg i x) (hb_le i x))
      let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hcont_g⟩
      have hQg : ∀ μ : ProbabilityMeasure X,
          ∫ x, f x ∂(Q μ : Measure X) = ∫ x, g x ∂(μ : Measure X) :=
        fun μ ↦ integral_baseStepProb hT hw_cont hw_nonneg hw_sum hb_sum hb_le μ f
      rw [hQg (avg N), integral_cesaroProb, integral_cesaroProb, ← mul_sub]
      have hsum_eq : ∑ n ∈ Finset.range (N + 1), ∫ x, g x ∂(iter n : Measure X) =
          ∑ n ∈ Finset.range (N + 1), ∫ x, f x ∂(iter (n + 1) : Measure X) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← hQg (iter n)]
        change ∫ x, f x ∂(Q (Q^[n] ν₀) : Measure X) = ∫ x, f x ∂(Q^[n + 1] ν₀ : Measure X)
        rw [← Function.iterate_succ_apply' Q n ν₀]
      rw [hsum_eq, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun n ↦ ∫ x, f x ∂(iter n : Measure X)) (N + 1)]
    have hdiff0 : Tendsto (fun m ↦
        ∫ x, f x ∂(Q (avg (φ m)) : Measure X) - ∫ x, f x ∂(avg (φ m) : Measure X))
        atTop (𝓝 0) := by
      simp_rw [htele]
      refine squeeze_zero_norm (a := fun m ↦ ((φ m + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖f‖)) (fun m ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((φ m + 1 : ℕ) : ℝ)⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := abs_integral_bcf_le_norm (iter (φ m + 1)) f
        have h2 := abs_integral_bcf_le_norm (iter 0) f
        linarith [abs_sub (∫ x, f x ∂(iter (φ m + 1) : Measure X))
          (∫ x, f x ∂(iter 0 : Measure X))]
      · have h0 : Tendsto (fun m ↦ ((φ m + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖f‖)) atTop (𝓝 (0 * (2 * ‖f‖))) :=
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp
              ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))).mul_const (2 * ‖f‖)
        simpa using h0
    have hdiff_lim :=
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ_lim) f).sub
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) f)
    linarith [tendsto_nhds_unique hdiff_lim hdiff0]
  exact (congrArg Subtype.val hQν).symm

end StationaryBaseMeasure

end Dynamics
