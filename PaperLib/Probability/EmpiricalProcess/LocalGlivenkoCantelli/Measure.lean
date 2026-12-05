module

public import PaperLib.Probability.EmpiricalProcess.LocalGlivenkoCantelli.Basic
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Product Bernoulli Measures, Markov Kernels, and Uniform Estimation Risk

Measure-theoretic and decision-theoretic layer for the local Glivenko–Cantelli (LGC) theory on
canonical parameter profiles $p : \mathbb{N} \to [0, 1]$ (`unitInterval`): infinite product
Bernoulli measures $\mu(p)$, $n$-sample product laws $\mu_n(p)$, Markov kernels, column
transposition and mutual independence across coordinates, permutation and bit-flip pushforward
equivariance, extended $\ell_\infty$ distance `eSupDist`, clamping `clampProfile`, the empirical
mean (Bernoulli MLE) `bernoulliMLE` with an explicit zero-guard at $n = 0$, uniform risks bridged
to `ProbabilityTheory.estimatorRisk`, exact invariances of the MLE risk, and learnability,
decay, and reflection-symmetry predicates on profile families.

## Main declarations

- `PaperLib.ProbabilityTheory.bernoulliProductMeasure`,
  `PaperLib.ProbabilityTheory.bernoulliProductKernel`,
  `PaperLib.ProbabilityTheory.bernoulliProductMeasure_eval_hasLaw`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_bernoulliProductMeasure`,
  `PaperLib.ProbabilityTheory.measurable_bernoulliProductMeasure`: product measure $\mu(p)$ and
  kernel.
- `PaperLib.ProbabilityTheory.bernoulliSampleMeasure`,
  `PaperLib.ProbabilityTheory.bernoulliSampleKernel`,
  `PaperLib.ProbabilityTheory.measurable_bernoulliSampleMeasure`,
  `PaperLib.ProbabilityTheory.sampleTransposeEquiv`,
  `PaperLib.ProbabilityTheory.map_sampleTransposeEquiv_bernoulliSampleMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_sampleCol_bernoulliSampleMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_sampleCol_bernoulliSampleMeasure`: $n$-sample law
  $\mu_n(p)$, kernel, column transposition, and column independence.
- `PaperLib.ProbabilityTheory.map_perm_bernoulliProductMeasure`,
  `PaperLib.ProbabilityTheory.map_flip_bernoulliProductMeasure`,
  `PaperLib.ProbabilityTheory.map_perm_bernoulliSampleMeasure`,
  `PaperLib.ProbabilityTheory.map_flip_bernoulliSampleMeasure`: permutation and bit-flip
  equivariance.
- `PaperLib.ProbabilityTheory.eSupDist`, `PaperLib.ProbabilityTheory.clampProfile`,
  `PaperLib.ProbabilityTheory.eSupDist_clampProfile_le`,
  `PaperLib.ProbabilityTheory.bernoulliMLE`, `PaperLib.ProbabilityTheory.bernoulliMLE_comp_perm`,
  `PaperLib.ProbabilityTheory.bernoulliMLE_flip`: extended sup distance, clamping into $[0, 1]$,
  and the guarded Bernoulli MLE.
- `PaperLib.ProbabilityTheory.profileLoss`, `PaperLib.ProbabilityTheory.estimatorUniformERisk`,
  `PaperLib.ProbabilityTheory.detEstimatorUniformERisk`,
  `PaperLib.ProbabilityTheory.estimatorUniformRisk`,
  `PaperLib.ProbabilityTheory.mleUniformERisk`, `PaperLib.ProbabilityTheory.mleUniformRisk`,
  `PaperLib.ProbabilityTheory.detEstimatorUniformERisk_clampProfile_le`,
  `PaperLib.ProbabilityTheory.estimatorUniformERisk_map_clampProfile_le`,
  `PaperLib.ProbabilityTheory.estimatorUniformRisk_eq_integral_of_le_one`,
  `PaperLib.ProbabilityTheory.mleUniformERisk_comp_perm`,
  `PaperLib.ProbabilityTheory.mleUniformERisk_bernoulliReflection`,
  `PaperLib.ProbabilityTheory.mleUniformERisk_foldedProb`: uniform risks bridged to
  `estimatorRisk`.
- `PaperLib.ProbabilityTheory.IsLearnableByKernel`, `PaperLib.ProbabilityTheory.IsLearnableBy`,
  `PaperLib.ProbabilityTheory.IsKernelLearnableFamily`,
  `PaperLib.ProbabilityTheory.IsLearnableProfileFamily`,
  `PaperLib.ProbabilityTheory.IsDecayingProfileFamily`,
  `PaperLib.ProbabilityTheory.IsStronglySymmetricProfileFamily`,
  `PaperLib.ProbabilityTheory.isLearnableBy_iff_tendsto_estimatorUniformRisk`: family predicates
  and witnesses.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Infinite Bernoulli Product Measures & Markov Kernels -/

/-- Infinite product Bernoulli probability measure
$\mu(p) = \bigotimes_{j \in \mathbb{N}} \mathrm{Bern}(p_j)$ on $\mathbb{N} \to \mathrm{Bool}$. -/
def bernoulliProductMeasure (p : ℕ → unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun j ↦ bernoulliMeasure true false (p j)

lemma bernoulliProductMeasure_def (p : ℕ → unitInterval) :
    bernoulliProductMeasure p =
      Measure.infinitePi fun j ↦ bernoulliMeasure true false (p j) := by rfl

/-- `bernoulliProductMeasure p` is a probability measure for every profile $p$. -/
instance isProbabilityMeasure_bernoulliProductMeasure (p : ℕ → unitInterval) :
    IsProbabilityMeasure (bernoulliProductMeasure p) := by
  rw [bernoulliProductMeasure_def]; infer_instance

/-- Under `bernoulliProductMeasure p`, coordinate $j$ has law
`bernoulliMeasure true false (p j)`. -/
theorem bernoulliProductMeasure_eval_hasLaw (p : ℕ → unitInterval) (j : ℕ) :
    HasLaw (fun x : ℕ → Bool ↦ x j) (bernoulliMeasure true false (p j))
      (bernoulliProductMeasure p) where
  aemeasurable := (measurable_pi_apply j).aemeasurable
  map_eq := Measure.infinitePi_map_eval _ j

/-- Under `bernoulliProductMeasure p`, the coordinate projections are mutually independent. -/
theorem iIndepFun_eval_bernoulliProductMeasure (p : ℕ → unitInterval) :
    iIndepFun (fun (j : ℕ) (x : ℕ → Bool) ↦ x j) (bernoulliProductMeasure p) := by
  rw [bernoulliProductMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)

private lemma measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hg : Measurable g) (h : ∀ x, f x = g x) : Measurable f :=
  (funext h).symm ▸ hg

private lemma measurable_bernoulliMeasure_apply (s : Set Bool) :
    Measurable (fun q : unitInterval ↦ bernoulliMeasure true false q s) := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · exact measurable_of_eq (measurable_const (a := (1 : ℝ≥0∞))) fun q ↦
      bernoulliMeasure_apply_of_mem_of_mem q hs ht hf
  · refine measurable_of_eq (ENNReal.measurable_ofReal.comp measurable_subtype_coe) fun q ↦ ?_
    rw [bernoulliMeasure_apply_of_mem_of_notMem q hs ht hf, Function.comp_apply,
      ENNReal.ofReal_eq_coe_nnreal q.2.1]; rfl
  · refine measurable_of_eq (ENNReal.measurable_ofReal.comp
      ((measurable_const (a := (1 : ℝ))).sub measurable_subtype_coe)) fun q ↦ ?_
    rw [bernoulliMeasure_apply_of_notMem_of_mem q hs ht hf, Function.comp_apply]
    change (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) = ENNReal.ofReal (1 - (q : ℝ))
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q.2.2)]; rfl
  · exact measurable_of_eq (measurable_const (a := (0 : ℝ≥0∞))) fun q ↦
      bernoulliMeasure_apply_of_notMem_of_notMem q hs ht hf

/-- The map $p \mapsto \mu(p)$ from parameter profiles to probability measures is measurable. -/
theorem measurable_bernoulliProductMeasure : Measurable bernoulliProductMeasure := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
  exact measurable_of_eq (Finset.measurable_prod s fun j _ ↦
    (measurable_bernoulliMeasure_apply (t j)).comp (measurable_pi_apply j)) fun p ↦
    Measure.infinitePi_pi (fun j ↦ bernoulliMeasure true false (p j)) (fun j _ ↦ ht j)

/-- Markov kernel assigning to each profile $p : \mathbb{N} \to [0, 1]$ the infinite product
Bernoulli distribution `bernoulliProductMeasure p`. -/
def bernoulliProductKernel : Kernel (ℕ → unitInterval) (ℕ → Bool) where
  toFun := bernoulliProductMeasure
  measurable' := measurable_bernoulliProductMeasure

lemma bernoulliProductKernel_def :
    bernoulliProductKernel = ⟨bernoulliProductMeasure, measurable_bernoulliProductMeasure⟩ := by rfl

@[simp, grind =] theorem bernoulliProductKernel_apply (p : ℕ → unitInterval) :
    bernoulliProductKernel p = bernoulliProductMeasure p := by rfl

/-- `bernoulliProductKernel` is a Markov kernel. -/
instance isMarkovKernel_bernoulliProductKernel : IsMarkovKernel bernoulliProductKernel :=
  ⟨fun p ↦ by rw [bernoulliProductKernel_apply]; infer_instance⟩

/-- The $n$-sample product Bernoulli law $\mu_n(p) = \mu(p)^{\otimes n}$ on
$\mathrm{Fin}\,n \to \mathbb{N} \to \mathrm{Bool}$. -/
def bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) : Measure (Fin n → ℕ → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliProductMeasure p

lemma bernoulliSampleMeasure_def (n : ℕ) (p : ℕ → unitInterval) :
    bernoulliSampleMeasure n p = Measure.pi fun _ : Fin n ↦ bernoulliProductMeasure p := by rfl

/-- `bernoulliSampleMeasure n p` is a probability measure. -/
instance isProbabilityMeasure_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) :
    IsProbabilityMeasure (bernoulliSampleMeasure n p) := by
  rw [bernoulliSampleMeasure_def]; infer_instance

/-- The map $p \mapsto \mu_n(p)$ is measurable for every sample size $n \in \mathbb{N}$. -/
theorem measurable_bernoulliSampleMeasure (n : ℕ) : Measurable (bernoulliSampleMeasure n) := by
  have hpi : bernoulliSampleMeasure n =
      fun p ↦ Measure.infinitePi fun _ : Fin n ↦ bernoulliProductMeasure p :=
    funext fun p ↦ (Measure.infinitePi_eq_pi _).symm
  rw [hpi]
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
  exact measurable_of_eq (Finset.measurable_prod s fun i _ ↦
    (Measure.measurable_coe (ht i)).comp measurable_bernoulliProductMeasure) fun p ↦
    Measure.infinitePi_pi (fun _ : Fin n ↦ bernoulliProductMeasure p) (fun i _ ↦ ht i)

/-- The $n$-sample Markov kernel assigning `bernoulliSampleMeasure n p` to each profile $p$. -/
def bernoulliSampleKernel (n : ℕ) : Kernel (ℕ → unitInterval) (Fin n → ℕ → Bool) where
  toFun := bernoulliSampleMeasure n
  measurable' := measurable_bernoulliSampleMeasure n

lemma bernoulliSampleKernel_def (n : ℕ) :
    bernoulliSampleKernel n =
      ⟨bernoulliSampleMeasure n, measurable_bernoulliSampleMeasure n⟩ := by rfl

@[simp, grind =] theorem bernoulliSampleKernel_apply (n : ℕ) (p : ℕ → unitInterval) :
    bernoulliSampleKernel n p = bernoulliSampleMeasure n p := by rfl

/-- `bernoulliSampleKernel n` is a Markov kernel. -/
instance isMarkovKernel_bernoulliSampleKernel (n : ℕ) :
    IsMarkovKernel (bernoulliSampleKernel n) :=
  ⟨fun p ↦ by rw [bernoulliSampleKernel_apply]; infer_instance⟩

/-! ### Coordinate Column Transposition & Independence -/

/-- Measurable equivalence transposing an $n$-sample array `(Fin n → ℕ → Bool)` into its sequence
of coordinate columns `(ℕ → Fin n → Bool)`. -/
def sampleTransposeEquiv (n : ℕ) : (Fin n → ℕ → Bool) ≃ᵐ (ℕ → Fin n → Bool) where
  toFun X j i := X i j
  invFun Y i j := Y j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j)

@[simp, grind =] theorem sampleTransposeEquiv_apply (n : ℕ) (X : Fin n → ℕ → Bool)
    (j : ℕ) (i : Fin n) : sampleTransposeEquiv n X j i = X i j := by rfl

@[simp, grind =] theorem sampleTransposeEquiv_symm_apply (n : ℕ) (Y : ℕ → Fin n → Bool)
    (i : Fin n) (j : ℕ) : (sampleTransposeEquiv n).symm Y i j = Y j i := by rfl

/-- Pushing `bernoulliSampleMeasure n p` forward by `sampleTransposeEquiv n` yields the infinite
product of the $n$-sample coordinate-column laws $\mathrm{Bern}(p_j)^{\otimes n}$. -/
theorem map_sampleTransposeEquiv_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) :
    (bernoulliSampleMeasure n p).map (sampleTransposeEquiv n) =
      Measure.infinitePi fun j : ℕ ↦
        Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (p j) := by
  have hrow : bernoulliSampleMeasure n p =
      Measure.infinitePi fun _ : Fin n ↦
        Measure.infinitePi fun j : ℕ ↦ bernoulliMeasure true false (p j) := by
    rw [bernoulliSampleMeasure_def, ← Measure.infinitePi_eq_pi]; rfl
  have hcol : (Measure.infinitePi fun j : ℕ ↦
        Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (p j)) =
      Measure.infinitePi fun j : ℕ ↦
        Measure.infinitePi fun _ : Fin n ↦ bernoulliMeasure true false (p j) := by
    congr 1; funext j; exact (Measure.infinitePi_eq_pi _).symm
  rw [hrow, hcol]
  let e1 := (MeasurableEquiv.curry (Fin n) ℕ Bool).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.prodComm (Fin n) ℕ)
  let e3 := MeasurableEquiv.curry ℕ (Fin n) Bool
  have hcomp : (sampleTransposeEquiv n : (Fin n → ℕ → Bool) → (ℕ → Fin n → Bool)) =
      e3 ∘ e2 ∘ e1 := funext fun _ ↦ rfl
  rw [hcomp, ← Measure.map_map e3.measurable (e2.measurable.comp e1.measurable),
    ← Measure.map_map e2.measurable e1.measurable,
    Measure.infinitePi_map_curry_symm fun (_ : Fin n) j ↦ bernoulliMeasure true false (p j)]
  have hstep2 : (Measure.infinitePi fun q : Fin n × ℕ ↦
      bernoulliMeasure true false (p q.2)).map e2 =
      Measure.infinitePi fun q : ℕ × Fin n ↦ bernoulliMeasure true false (p q.1) := by
    simpa [e2, Equiv.prodComm] using Measure.infinitePi_map_piCongrLeft
      (fun q : ℕ × Fin n ↦ bernoulliMeasure true false (p q.1)) (Equiv.prodComm (Fin n) ℕ)
  rw [hstep2]
  exact Measure.infinitePi_map_curry fun j (_ : Fin n) ↦ bernoulliMeasure true false (p j)

/-- Under `bernoulliSampleMeasure n p`, the $j$-th coordinate column `(X i j)_{i : Fin n}` has law
`Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (p j)`. -/
theorem hasLaw_sampleCol_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) (j : ℕ) :
    HasLaw (fun X : Fin n → ℕ → Bool ↦ fun i : Fin n ↦ X i j)
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (p j))
      (bernoulliSampleMeasure n p) where
  aemeasurable := (measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)).aemeasurable
  map_eq := by
    have hcomp : (fun X : Fin n → ℕ → Bool ↦ fun i : Fin n ↦ X i j) =
        (fun Y : ℕ → Fin n → Bool ↦ Y j) ∘ (sampleTransposeEquiv n) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (sampleTransposeEquiv n).measurable,
      map_sampleTransposeEquiv_bernoulliSampleMeasure, Measure.infinitePi_map_eval]

/-- Under `bernoulliSampleMeasure n p`, the coordinate columns `(X i j)_{i : Fin n}` are mutually
independent across $j \in \mathbb{N}$. -/
theorem iIndepFun_sampleCol_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) :
    iIndepFun (fun (j : ℕ) (X : Fin n → ℕ → Bool) ↦ fun i : Fin n ↦ X i j)
      (bernoulliSampleMeasure n p) := by
  have hm : AEMeasurable (fun (X : Fin n → ℕ → Bool) (j : ℕ) (i : Fin n) ↦ X i j)
      (bernoulliSampleMeasure n p) := (sampleTransposeEquiv n).measurable.aemeasurable
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    (fun j ↦ hasLaw_sampleCol_bernoulliSampleMeasure n p j) hm).mpr
    ⟨hm, map_sampleTransposeEquiv_bernoulliSampleMeasure n p⟩

/-! ### Permutation & Bit-Flip Pushforward Invariance -/

private lemma map_flip_bernoulliMeasure (c : Bool) (q : unitInterval) :
    (bernoulliMeasure true false q).map (fun b : Bool ↦ if c then b else !b) =
      bernoulliMeasure true false (if c then q else unitInterval.symm q) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [map_bernoulliMeasure true false not q]
    simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm,
      add_comm]
  · simp

/-- Permuting coordinates pushes `bernoulliProductMeasure p` forward to
`bernoulliProductMeasure (p ∘ σ)`. -/
theorem map_perm_bernoulliProductMeasure (p : ℕ → unitInterval) (σ : Equiv.Perm ℕ) :
    (bernoulliProductMeasure p).map (fun x j ↦ x (σ j)) = bernoulliProductMeasure (p ∘ σ) :=
  Measure.map_infinitePi_infinitePi_of_inj σ.injective

/-- Coordinatewise bit-flipping controlled by $s : \mathbb{N} \to \mathrm{Bool}$ pushes
`bernoulliProductMeasure p` forward to `bernoulliProductMeasure (bernoulliReflection s p)`. -/
theorem map_flip_bernoulliProductMeasure (s : ℕ → Bool) (p : ℕ → unitInterval) :
    (bernoulliProductMeasure p).map (fun x j ↦ if s j then x j else !x j) =
      bernoulliProductMeasure (bernoulliReflection s p) := by
  rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def,
    Measure.infinitePi_map_pi _ (f := fun j b ↦ if s j then b else !b)
      (fun _ ↦ measurable_of_finite _)]
  congr 1; funext j; rw [map_flip_bernoulliMeasure, ← bernoulliReflection_apply]

/-- Permuting coordinates across all $n$ samples pushes `bernoulliSampleMeasure n p` forward to
`bernoulliSampleMeasure n (p ∘ σ)`. -/
theorem map_perm_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) (σ : Equiv.Perm ℕ) :
    (bernoulliSampleMeasure n p).map (fun X i j ↦ X i (σ j)) =
      bernoulliSampleMeasure n (p ∘ σ) := by
  have hmeas : Measurable (fun (x : ℕ → Bool) (j : ℕ) ↦ x (σ j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
  rw [bernoulliSampleMeasure_def, bernoulliSampleMeasure_def,
    Measure.pi_map_pi (f := fun (_ : Fin n) (x : ℕ → Bool) (j : ℕ) ↦ x (σ j))
      (fun _ ↦ hmeas.aemeasurable)]
  congr 1; funext _; exact map_perm_bernoulliProductMeasure p σ

/-- Coordinatewise bit-flipping across all $n$ samples pushes `bernoulliSampleMeasure n p` forward
to `bernoulliSampleMeasure n (bernoulliReflection s p)`. -/
theorem map_flip_bernoulliSampleMeasure (n : ℕ) (s : ℕ → Bool) (p : ℕ → unitInterval) :
    (bernoulliSampleMeasure n p).map (fun X i j ↦ if s j then X i j else !X i j) =
      bernoulliSampleMeasure n (bernoulliReflection s p) := by
  have hmeas : Measurable (fun (x : ℕ → Bool) (j : ℕ) ↦ if s j then x j else !x j) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_of_finite (fun b : Bool ↦ if s j then b else !b)).comp (measurable_pi_apply j)
  rw [bernoulliSampleMeasure_def, bernoulliSampleMeasure_def,
    Measure.pi_map_pi (f := fun (_ : Fin n) (x : ℕ → Bool) (j : ℕ) ↦ if s j then x j else !x j)
      (fun _ ↦ hmeas.aemeasurable)]
  congr 1; funext _; exact map_flip_bernoulliProductMeasure s p

/-! ### Extended Sup Distance, Clamping, and the Bernoulli MLE -/

/-- Extended $\ell_\infty$ distance $\sup_{j \in \mathbb{N}} \mathrm{edist}(x_j, y_j)$ on
$\mathbb{N} \to \mathbb{R}$, taking values in $[0, \infty]$. -/
def eSupDist (x y : ℕ → ℝ) : ℝ≥0∞ := ⨆ j : ℕ, edist (x j) (y j)

lemma eSupDist_def (x y : ℕ → ℝ) : eSupDist x y = ⨆ j : ℕ, edist (x j) (y j) := by rfl

@[simp, grind =] theorem eSupDist_self (x : ℕ → ℝ) : eSupDist x x = 0 := by simp [eSupDist_def]

theorem eSupDist_comm (x y : ℕ → ℝ) : eSupDist x y = eSupDist y x :=
  iSup_congr fun j ↦ edist_comm (x j) (y j)

theorem edist_le_eSupDist (x y : ℕ → ℝ) (j : ℕ) : edist (x j) (y j) ≤ eSupDist x y :=
  le_iSup (fun k ↦ edist (x k) (y k)) j

theorem eSupDist_le_iff {x y : ℕ → ℝ} {c : ℝ≥0∞} :
    eSupDist x y ≤ c ↔ ∀ j : ℕ, edist (x j) (y j) ≤ c := iSup_le_iff

theorem eSupDist_triangle (x y z : ℕ → ℝ) : eSupDist x z ≤ eSupDist x y + eSupDist y z :=
  eSupDist_le_iff.mpr fun j ↦ (edist_triangle (x j) (y j) (z j)).trans
    (add_le_add (edist_le_eSupDist x y j) (edist_le_eSupDist y z j))

theorem eSupDist_eq_zero_iff {x y : ℕ → ℝ} : eSupDist x y = 0 ↔ x = y :=
  ⟨fun h ↦ funext fun j ↦ edist_eq_zero.mp
    (le_antisymm ((edist_le_eSupDist x y j).trans_eq h) zero_le), fun h ↦ h ▸ eSupDist_self x⟩

theorem eSupDist_comp_perm (x y : ℕ → ℝ) (σ : Equiv.Perm ℕ) :
    eSupDist (x ∘ σ) (y ∘ σ) = eSupDist x y :=
  Equiv.iSup_comp (g := fun j ↦ edist (x j) (y j)) σ

/-- `eSupDist` between `unitInterval` profiles is invariant under coordinatewise reflection. -/
theorem eSupDist_bernoulliReflection (s : ℕ → Bool) (p q : ℕ → unitInterval) :
    eSupDist (fun j ↦ (bernoulliReflection s p j : ℝ))
        (fun j ↦ (bernoulliReflection s q j : ℝ)) =
      eSupDist (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)) := by
  refine iSup_congr fun j ↦ ?_
  cases hs : s j
  · simp only [hs, bernoulliReflection_apply_false, unitInterval.coe_symm_eq, edist_dist,
      Real.dist_eq]
    rw [show 1 - (p j : ℝ) - (1 - (q j : ℝ)) = -((p j : ℝ) - (q j : ℝ)) by ring, abs_neg]
  · simp [hs]

/-- Joint measurability of `eSupDist` on $(\mathbb{N} \to \mathbb{R}) \times
(\mathbb{N} \to \mathbb{R})$. -/
theorem measurable_eSupDist : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ eSupDist z.1 z.2) :=
  Measurable.iSup fun j ↦ ((measurable_pi_apply j).comp measurable_fst).edist
    ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_eSupDist_left (y : ℕ → ℝ) : Measurable (fun x : ℕ → ℝ ↦ eSupDist x y) :=
  measurable_eSupDist.comp (measurable_id.prodMk measurable_const)

theorem measurable_eSupDist_right (x : ℕ → ℝ) : Measurable (fun y : ℕ → ℝ ↦ eSupDist x y) :=
  measurable_eSupDist.comp (measurable_const.prodMk measurable_id)

/-- Two `[0, 1]`-valued sequences have `eSupDist` at most `1`. -/
theorem eSupDist_le_one_of_mem_Icc {x y : ℕ → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) : eSupDist x y ≤ 1 :=
  eSupDist_le_iff.mpr fun j ↦ by
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [(hx j).1, (hy j).2],
      by linarith [(hx j).2, (hy j).1]⟩)

theorem eSupDist_unitInterval_le_one (p q : ℕ → unitInterval) :
    eSupDist (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)) ≤ 1 :=
  eSupDist_le_one_of_mem_Icc (fun j ↦ (p j).2) (fun j ↦ (q j).2)

theorem eSupDist_unitInterval_ne_top (p q : ℕ → unitInterval) :
    eSupDist (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ)) ≠ ⊤ :=
  (lt_of_le_of_lt (eSupDist_unitInterval_le_one p q) ENNReal.one_lt_top).ne

/-- Whenever `eSupDist x y ≠ ⊤`, its real value equals $\sup_{j \in \mathbb{N}} |x_j - y_j|$. -/
theorem toReal_eSupDist_eq_iSup_abs {x y : ℕ → ℝ} (h : eSupDist x y ≠ ⊤) :
    (eSupDist x y).toReal = ⨆ j : ℕ, |x j - y j| := by
  have hle : ∀ j, |x j - y j| ≤ (eSupDist x y).toReal := fun j ↦ by
    simpa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono h (edist_le_eSupDist x y j)
  have hbdd : BddAbove (Set.range fun j : ℕ ↦ |x j - y j|) :=
    ⟨(eSupDist x y).toReal, by rintro _ ⟨j, rfl⟩; exact hle j⟩
  refine le_antisymm ?_ (ciSup_le hle)
  refine ENNReal.toReal_le_of_le_ofReal ((abs_nonneg _).trans (le_ciSup hbdd 0))
    (eSupDist_le_iff.mpr fun j ↦ ?_)
  rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)

/-- On `unitInterval`-valued profiles, `(eSupDist p q).toReal = ⨆ j, |p j - q j|`. -/
theorem toReal_eSupDist_unitInterval (p q : ℕ → unitInterval) :
    (eSupDist (fun j ↦ (p j : ℝ)) (fun j ↦ (q j : ℝ))).toReal =
      ⨆ j : ℕ, |(p j : ℝ) - (q j : ℝ)| :=
  toReal_eSupDist_eq_iSup_abs (eSupDist_unitInterval_ne_top p q)

/-- Coordinatewise clamping map $\mathbb{N} \to \mathbb{R} \to (\mathbb{N} \to [0, 1])$ via
`Set.projIcc`. -/
def clampProfile (y : ℕ → ℝ) : ℕ → unitInterval :=
  fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (y j)

lemma clampProfile_def (y : ℕ → ℝ) :
    clampProfile y = fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (y j) := by rfl

@[simp, grind =] theorem clampProfile_apply (y : ℕ → ℝ) (j : ℕ) :
    clampProfile y j = Set.projIcc (0 : ℝ) 1 zero_le_one (y j) := by rfl

/-- `clampProfile` is measurable from `ℕ → ℝ` to `ℕ → unitInterval`. -/
theorem measurable_clampProfile : Measurable clampProfile :=
  measurable_pi_iff.mpr fun j ↦
    ((continuous_subtype_val.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).measurable.comp
      (measurable_pi_apply j)).subtype_mk

/-- Real-valued coercion of `clampProfile` is measurable. -/
theorem measurable_coe_clampProfile :
    Measurable (fun (y : ℕ → ℝ) (j : ℕ) ↦ (clampProfile y j : ℝ)) :=
  measurable_pi_iff.mpr fun j ↦
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_clampProfile)

theorem coe_clampProfile_eq_of_mem {y : ℕ → ℝ} {j : ℕ} (hy : y j ∈ Set.Icc (0 : ℝ) 1) :
    (clampProfile y j : ℝ) = y j := by simp [clampProfile_apply, Set.projIcc_of_mem zero_le_one hy]

/-- Clamping into $[0, 1]$ never increases extended $\ell_\infty$ distance to a profile
$p : \mathbb{N} \to [0, 1]$. -/
theorem eSupDist_clampProfile_le (y : ℕ → ℝ) (p : ℕ → unitInterval) :
    eSupDist (fun j ↦ (clampProfile y j : ℝ)) (fun j ↦ (p j : ℝ)) ≤
      eSupDist y (fun j ↦ (p j : ℝ)) := by
  refine eSupDist_le_iff.mpr fun j ↦ le_trans ?_ (edist_le_eSupDist y (fun k ↦ (p k : ℝ)) j)
  rw [edist_dist, Real.dist_eq, edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal; simp only [clampProfile_apply]
  have hp0 : (0 : ℝ) ≤ (p j : ℝ) := (p j).2.1
  have hp1 : (p j : ℝ) ≤ 1 := (p j).2.2
  rcases le_total (y j) 0 with hy0 | hy0
  · rw [Set.projIcc_of_le_left zero_le_one hy0,
      abs_of_nonpos (by linarith : (0 : ℝ) - (p j : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : y j - (p j : ℝ) ≤ 0)]; linarith
  · rcases le_total (y j) 1 with hy1 | hy1
    · rw [Set.projIcc_of_mem zero_le_one ⟨hy0, hy1⟩]
    · rw [Set.projIcc_of_right_le zero_le_one hy1,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - (p j : ℝ)),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ y j - (p j : ℝ))]; linarith

/-- Empirical mean (Bernoulli maximum likelihood estimator)
$\hat{p}_{n, j}(X) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}_{X^{(i)}_j = \mathrm{true}}$, explicitly
guarded to return $0$ when $n = 0$. -/
def bernoulliMLE (n : ℕ) (X : Fin n → ℕ → Bool) : ℕ → unitInterval :=
  fun j ↦
    if hn : n = 0 then 0
    else ⟨(∑ i : Fin n, if X i j then (1 : ℝ) else 0) / (n : ℝ),
      div_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg n),
      (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr <|
        (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num).trans_eq
          (by simp : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ))⟩

lemma bernoulliMLE_def (n : ℕ) (X : Fin n → ℕ → Bool) (j : ℕ) :
    (bernoulliMLE n X j : ℝ) =
      if n = 0 then 0 else (∑ i : Fin n, if X i j then (1 : ℝ) else 0) / (n : ℝ) := by
  by_cases hn : n = 0 <;> simp [bernoulliMLE, hn]

@[simp, grind =] theorem coe_bernoulliMLE_zero (X : Fin 0 → ℕ → Bool) (j : ℕ) :
    (bernoulliMLE 0 X j : ℝ) = 0 := by simp [bernoulliMLE_def]

theorem coe_bernoulliMLE_of_pos {n : ℕ} (hn : 0 < n) (X : Fin n → ℕ → Bool) (j : ℕ) :
    (bernoulliMLE n X j : ℝ) = (∑ i : Fin n, if X i j then (1 : ℝ) else 0) / (n : ℝ) := by
  simp [bernoulliMLE_def, hn.ne']

/-- Real-valued coercion of `bernoulliMLE n` is measurable. -/
theorem measurable_coe_bernoulliMLE (n : ℕ) :
    Measurable (fun (X : Fin n → ℕ → Bool) (j : ℕ) ↦ (bernoulliMLE n X j : ℝ)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hn : n = 0
  · subst hn
    exact measurable_of_eq (measurable_const (a := (0 : ℝ))) fun X ↦ coe_bernoulliMLE_zero X j
  · exact measurable_of_eq ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))).div_const (n : ℝ))
      fun X ↦ coe_bernoulliMLE_of_pos (Nat.pos_of_ne_zero hn) X j

/-- `bernoulliMLE n` is measurable into `ℕ → unitInterval`. -/
theorem measurable_bernoulliMLE (n : ℕ) : Measurable (bernoulliMLE n) :=
  measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp (measurable_coe_bernoulliMLE n)).subtype_mk

/-- Permuting coordinates commutes with `bernoulliMLE n` for every $n \in \mathbb{N}$. -/
theorem bernoulliMLE_comp_perm (n : ℕ) (X : Fin n → ℕ → Bool) (σ : Equiv.Perm ℕ) :
    bernoulliMLE n (fun i j ↦ X i (σ j)) = bernoulliMLE n X ∘ σ := by
  funext j; ext; simp [bernoulliMLE_def]

/-- For $n \ge 1$, bit-flipping coordinates reflects `bernoulliMLE n` about $1 / 2$. -/
theorem bernoulliMLE_flip {n : ℕ} (hn : 1 ≤ n) (s : ℕ → Bool) (X : Fin n → ℕ → Bool) :
    bernoulliMLE n (fun i j ↦ if s j then X i j else !X i j) =
      bernoulliReflection s (bernoulliMLE n X) := by
  have hpos : 0 < n := hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  funext j; ext
  cases hs : s j
  · rw [coe_bernoulliMLE_of_pos hpos, bernoulliReflection_apply_false _ hs,
      unitInterval.coe_symm_eq, coe_bernoulliMLE_of_pos hpos]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hsum : (∑ i : Fin n, if !X i j then (1 : ℝ) else 0) +
        (∑ i : Fin n, if X i j then (1 : ℝ) else 0) = (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun i _ ↦ by cases X i j <;> norm_num).trans
        (by simp : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ))
    field_simp [hne]; linarith
  · rw [coe_bernoulliMLE_of_pos hpos, bernoulliReflection_apply_true _ hs,
      coe_bernoulliMLE_of_pos hpos]
    simp only [hs, ↓reduceIte]

/-! ### Uniform Risks Bridged to `estimatorRisk` -/

/-- Extended $\ell_\infty$ loss $\ell(p, y) = \sup_{j \in \mathbb{N}} \mathrm{edist}(y_j, p_j)$
for estimating $p : \mathbb{N} \to [0, 1]$ by $y : \mathbb{N} \to \mathbb{R}$. -/
def profileLoss (p : ℕ → unitInterval) (y : ℕ → ℝ) : ℝ≥0∞ := eSupDist y (fun j ↦ (p j : ℝ))

lemma profileLoss_def (p : ℕ → unitInterval) (y : ℕ → ℝ) :
    profileLoss p y = eSupDist y (fun j ↦ (p j : ℝ)) := by rfl

/-- `profileLoss p` is measurable in the estimate $y : \mathbb{N} \to \mathbb{R}$. -/
theorem measurable_profileLoss (p : ℕ → unitInterval) : Measurable (profileLoss p) :=
  measurable_eSupDist_left (fun j ↦ (p j : ℝ))

/-- Extended uniform $\ell_\infty$ risk of a randomized kernel estimator $\kappa$ at profile $p$,
bridged directly to `ProbabilityTheory.estimatorRisk`. -/
def estimatorUniformERisk (n : ℕ) (κ : Kernel (Fin n → ℕ → Bool) (ℕ → ℝ))
    (p : ℕ → unitInterval) : ℝ≥0∞ :=
  estimatorRisk profileLoss (bernoulliSampleKernel n) κ p

lemma estimatorUniformERisk_def (n : ℕ) (κ : Kernel (Fin n → ℕ → Bool) (ℕ → ℝ))
    (p : ℕ → unitInterval) :
    estimatorUniformERisk n κ p = estimatorRisk profileLoss (bernoulliSampleKernel n) κ p := by rfl

/-- Explicit iterated Lebesgue-integral formula for `estimatorUniformERisk`. -/
theorem estimatorUniformERisk_eq_lintegral (n : ℕ) (κ : Kernel (Fin n → ℕ → Bool) (ℕ → ℝ))
    (p : ℕ → unitInterval) :
    estimatorUniformERisk n κ p =
      ∫⁻ X, (∫⁻ y, eSupDist y (fun j ↦ (p j : ℝ)) ∂(κ X)) ∂(bernoulliSampleMeasure n p) := by
  rw [estimatorUniformERisk_def, estimatorRisk_def,
    Kernel.lintegral_comp _ _ _ (measurable_profileLoss p), bernoulliSampleKernel_apply]; rfl

/-- Extended uniform $\ell_\infty$ risk of a deterministic estimator `est` at profile $p$. -/
def detEstimatorUniformERisk (n : ℕ) (est : (Fin n → ℕ → Bool) → (ℕ → ℝ))
    (p : ℕ → unitInterval) : ℝ≥0∞ :=
  ∫⁻ X, eSupDist (est X) (fun j ↦ (p j : ℝ)) ∂(bernoulliSampleMeasure n p)

lemma detEstimatorUniformERisk_def (n : ℕ) (est : (Fin n → ℕ → Bool) → (ℕ → ℝ))
    (p : ℕ → unitInterval) :
    detEstimatorUniformERisk n est p =
      ∫⁻ X, eSupDist (est X) (fun j ↦ (p j : ℝ)) ∂(bernoulliSampleMeasure n p) := by rfl

/-- For a measurable deterministic estimator `est`, `detEstimatorUniformERisk` coincides with
`estimatorUniformERisk` of `Kernel.deterministic est hmeas`. -/
theorem detEstimatorUniformERisk_eq_estimatorUniformERisk (n : ℕ)
    {est : (Fin n → ℕ → Bool) → (ℕ → ℝ)} (hmeas : Measurable est) (p : ℕ → unitInterval) :
    detEstimatorUniformERisk n est p =
      estimatorUniformERisk n (Kernel.deterministic est hmeas) p := by
  rw [detEstimatorUniformERisk_def, estimatorUniformERisk_eq_lintegral]
  refine lintegral_congr fun X ↦ ?_
  rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_eSupDist_left _)]

/-- Any `[0, 1]`-valued deterministic estimator has `detEstimatorUniformERisk` at most `1`. -/
theorem detEstimatorUniformERisk_le_one_of_unitInterval (n : ℕ)
    {est : (Fin n → ℕ → Bool) → (ℕ → ℝ)} (hmem : ∀ X j, est X j ∈ Set.Icc (0 : ℝ) 1)
    (p : ℕ → unitInterval) : detEstimatorUniformERisk n est p ≤ 1 := by
  rw [detEstimatorUniformERisk_def]
  exact (lintegral_mono fun X ↦ eSupDist_le_one_of_mem_Icc (hmem X) (fun j ↦ (p j).2)).trans_eq
    (by simp)

theorem detEstimatorUniformERisk_ne_top_of_unitInterval (n : ℕ)
    {est : (Fin n → ℕ → Bool) → (ℕ → ℝ)} (hmem : ∀ X j, est X j ∈ Set.Icc (0 : ℝ) 1)
    (p : ℕ → unitInterval) : detEstimatorUniformERisk n est p ≠ ⊤ :=
  (lt_of_le_of_lt (detEstimatorUniformERisk_le_one_of_unitInterval n hmem p) ENNReal.one_lt_top).ne

/-- Clamping a deterministic estimator into $[0, 1]$ never increases `detEstimatorUniformERisk`. -/
theorem detEstimatorUniformERisk_clampProfile_le (n : ℕ)
    (est : (Fin n → ℕ → Bool) → (ℕ → ℝ)) (p : ℕ → unitInterval) :
    detEstimatorUniformERisk n (fun X j ↦ (clampProfile (est X) j : ℝ)) p ≤
      detEstimatorUniformERisk n est p :=
  lintegral_mono fun X ↦ eSupDist_clampProfile_le (est X) p

/-- Pushing a kernel estimator forward by clamping into $[0, 1]$ never increases
`estimatorUniformERisk`. -/
theorem estimatorUniformERisk_map_clampProfile_le (n : ℕ)
    (κ : Kernel (Fin n → ℕ → Bool) (ℕ → ℝ)) (p : ℕ → unitInterval) :
    estimatorUniformERisk n (κ.map (fun y j ↦ (clampProfile y j : ℝ))) p ≤
      estimatorUniformERisk n κ p := by
  rw [estimatorUniformERisk_eq_lintegral, estimatorUniformERisk_eq_lintegral]
  refine lintegral_mono fun X ↦ ?_
  rw [Kernel.map_apply _ measurable_coe_clampProfile,
    lintegral_map (measurable_eSupDist_left _) measurable_coe_clampProfile]
  exact lintegral_mono fun y ↦ eSupDist_clampProfile_le y p

/-- Real-valued uniform $\ell_\infty$ risk `(detEstimatorUniformERisk n est p).toReal`. -/
def estimatorUniformRisk (n : ℕ) (est : (Fin n → ℕ → Bool) → (ℕ → ℝ))
    (p : ℕ → unitInterval) : ℝ := (detEstimatorUniformERisk n est p).toReal

lemma estimatorUniformRisk_def (n : ℕ) (est : (Fin n → ℕ → Bool) → (ℕ → ℝ))
    (p : ℕ → unitInterval) :
    estimatorUniformRisk n est p = (detEstimatorUniformERisk n est p).toReal := by rfl

theorem estimatorUniformRisk_nonneg (n : ℕ) (est : (Fin n → ℕ → Bool) → (ℕ → ℝ))
    (p : ℕ → unitInterval) : 0 ≤ estimatorUniformRisk n est p := ENNReal.toReal_nonneg

theorem estimatorUniformRisk_le_one_of_unitInterval (n : ℕ)
    {est : (Fin n → ℕ → Bool) → (ℕ → ℝ)} (hmem : ∀ X j, est X j ∈ Set.Icc (0 : ℝ) 1)
    (p : ℕ → unitInterval) : estimatorUniformRisk n est p ≤ 1 := by
  rw [estimatorUniformRisk_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    (detEstimatorUniformERisk_le_one_of_unitInterval n hmem p)

/-- For any measurable $[0, 1]$-valued estimator, `estimatorUniformRisk` equals the Bochner
expectation of the real-valued $\ell_\infty$ error. -/
theorem estimatorUniformRisk_eq_integral_of_le_one (n : ℕ)
    {est : (Fin n → ℕ → Bool) → (ℕ → ℝ)} (hmeas : Measurable est)
    (hmem : ∀ X j, est X j ∈ Set.Icc (0 : ℝ) 1) (p : ℕ → unitInterval) :
    estimatorUniformRisk n est p =
      ∫ X, (eSupDist (est X) (fun j ↦ (p j : ℝ))).toReal ∂(bernoulliSampleMeasure n p) := by
  rw [estimatorUniformRisk_def, detEstimatorUniformERisk_def]
  exact (integral_toReal (((measurable_eSupDist_left _).comp hmeas).aemeasurable)
    (Filter.Eventually.of_forall fun X ↦
      lt_of_le_of_lt (eSupDist_le_one_of_mem_Icc (hmem X) (fun j ↦ (p j).2))
        ENNReal.one_lt_top)).symm

/-- Extended uniform $\ell_\infty$ risk of the empirical mean (Bernoulli MLE) `bernoulliMLE n`. -/
def mleUniformERisk (n : ℕ) (p : ℕ → unitInterval) : ℝ≥0∞ :=
  detEstimatorUniformERisk n (fun X j ↦ (bernoulliMLE n X j : ℝ)) p

/-- Real-valued uniform $\ell_\infty$ risk $\Delta_n(p)$ of the empirical mean `bernoulliMLE n`. -/
def mleUniformRisk (n : ℕ) (p : ℕ → unitInterval) : ℝ := (mleUniformERisk n p).toReal

lemma mleUniformERisk_def (n : ℕ) (p : ℕ → unitInterval) :
    mleUniformERisk n p =
      detEstimatorUniformERisk n (fun X j ↦ (bernoulliMLE n X j : ℝ)) p := by rfl

theorem mleUniformRisk_eq_toReal (n : ℕ) (p : ℕ → unitInterval) :
    mleUniformRisk n p = (mleUniformERisk n p).toReal := by rfl

theorem mleUniformERisk_le_one (n : ℕ) (p : ℕ → unitInterval) : mleUniformERisk n p ≤ 1 :=
  detEstimatorUniformERisk_le_one_of_unitInterval n (fun X j ↦ (bernoulliMLE n X j).2) p

theorem mleUniformERisk_ne_top (n : ℕ) (p : ℕ → unitInterval) : mleUniformERisk n p ≠ ⊤ :=
  detEstimatorUniformERisk_ne_top_of_unitInterval n (fun X j ↦ (bernoulliMLE n X j).2) p

theorem mleUniformRisk_nonneg (n : ℕ) (p : ℕ → unitInterval) : 0 ≤ mleUniformRisk n p :=
  ENNReal.toReal_nonneg

theorem mleUniformRisk_le_one (n : ℕ) (p : ℕ → unitInterval) : mleUniformRisk n p ≤ 1 :=
  estimatorUniformRisk_le_one_of_unitInterval n (fun X j ↦ (bernoulliMLE n X j).2) p

theorem mleUniformRisk_eq_integral (n : ℕ) (p : ℕ → unitInterval) :
    mleUniformRisk n p =
      ∫ X, (eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (p j : ℝ))).toReal
        ∂(bernoulliSampleMeasure n p) :=
  estimatorUniformRisk_eq_integral_of_le_one n (measurable_coe_bernoulliMLE n)
    (fun X j ↦ (bernoulliMLE n X j).2) p

/-- Exact permutation invariance of `mleUniformERisk` for every $n \in \mathbb{N}$ (including
$n = 0$). -/
theorem mleUniformERisk_comp_perm (n : ℕ) (p : ℕ → unitInterval) (σ : Equiv.Perm ℕ) :
    mleUniformERisk n (p ∘ σ) = mleUniformERisk n p := by
  have hmap : Measurable (fun (X : Fin n → ℕ → Bool) (i : Fin n) (j : ℕ) ↦ X i (σ j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (σ j)).comp (measurable_pi_apply i)
  have hf : Measurable (fun X : Fin n → ℕ → Bool ↦
      eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ ((p ∘ σ) j : ℝ))) :=
    (measurable_eSupDist_left _).comp (measurable_coe_bernoulliMLE n)
  rw [mleUniformERisk_def, detEstimatorUniformERisk_def, ← map_perm_bernoulliSampleMeasure n p σ,
    lintegral_map hf hmap]
  refine lintegral_congr fun X ↦ ?_
  change eSupDist (fun j ↦ (bernoulliMLE n (fun i k ↦ X i (σ k)) j : ℝ))
      (fun j ↦ (p (σ j) : ℝ)) = _
  rw [bernoulliMLE_comp_perm n X σ]
  exact eSupDist_comp_perm (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (p j : ℝ)) σ

/-- Exact reflection invariance of `mleUniformERisk` for all $n \ge 1$. The guard $n \ge 1$ is
sharp: for $n = 0$, `mleUniformERisk 0 (fun _ ↦ 0) = 0 ≠ 1 = mleUniformERisk 0 (fun _ ↦ 1)`. -/
theorem mleUniformERisk_bernoulliReflection {n : ℕ} (hn : 1 ≤ n) (s : ℕ → Bool)
    (p : ℕ → unitInterval) :
    mleUniformERisk n (bernoulliReflection s p) = mleUniformERisk n p := by
  have hmap : Measurable (fun (X : Fin n → ℕ → Bool) (i : Fin n) (j : ℕ) ↦
      if s j then X i j else !X i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_of_finite (fun b : Bool ↦ if s j then b else !b)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hf : Measurable (fun X : Fin n → ℕ → Bool ↦
      eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (bernoulliReflection s p j : ℝ))) :=
    (measurable_eSupDist_left _).comp (measurable_coe_bernoulliMLE n)
  rw [mleUniformERisk_def, detEstimatorUniformERisk_def,
    ← map_flip_bernoulliSampleMeasure n s p, lintegral_map hf hmap]
  refine lintegral_congr fun X ↦ ?_
  change eSupDist (fun j ↦ (bernoulliMLE n (fun i k ↦ if s k then X i k else !X i k) j : ℝ))
      (fun j ↦ (bernoulliReflection s p j : ℝ)) = _
  rw [bernoulliMLE_flip hn s X]
  exact eSupDist_bernoulliReflection s (bernoulliMLE n X) p

/-- Exact folding invariance of `mleUniformERisk` for all $n \ge 1$. -/
theorem mleUniformERisk_foldedProb {n : ℕ} (hn : 1 ≤ n) (p : ℕ → unitInterval) :
    mleUniformERisk n (fun j ↦ foldedProb (p j)) = mleUniformERisk n p := by
  classical
  let s : ℕ → Bool := fun j ↦ decide ((p j : ℝ) ≤ 1 / 2)
  have hfold : (fun j ↦ foldedProb (p j)) = bernoulliReflection s p := funext fun j ↦ by
    by_cases h : (p j : ℝ) ≤ 1 / 2
    · rw [bernoulliReflection_apply_true p (decide_eq_true h), foldedProb_of_le_half h]
    · rw [bernoulliReflection_apply_false p (decide_eq_false h),
        foldedProb_of_half_le (le_of_not_ge h)]
  rw [hfold, mleUniformERisk_bernoulliReflection hn s p]

theorem mleUniformRisk_comp_perm (n : ℕ) (p : ℕ → unitInterval) (σ : Equiv.Perm ℕ) :
    mleUniformRisk n (p ∘ σ) = mleUniformRisk n p := by
  rw [mleUniformRisk_eq_toReal, mleUniformRisk_eq_toReal, mleUniformERisk_comp_perm]

theorem mleUniformRisk_bernoulliReflection {n : ℕ} (hn : 1 ≤ n) (s : ℕ → Bool)
    (p : ℕ → unitInterval) : mleUniformRisk n (bernoulliReflection s p) = mleUniformRisk n p := by
  rw [mleUniformRisk_eq_toReal, mleUniformRisk_eq_toReal, mleUniformERisk_bernoulliReflection hn]

theorem mleUniformRisk_foldedProb {n : ℕ} (hn : 1 ≤ n) (p : ℕ → unitInterval) :
    mleUniformRisk n (fun j ↦ foldedProb (p j)) = mleUniformRisk n p := by
  rw [mleUniformRisk_eq_toReal, mleUniformRisk_eq_toReal, mleUniformERisk_foldedProb hn]

/-! ### Learnability & Profile Family Predicates -/

section Predicates
variable {F G : Set (ℕ → unitInterval)}

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is *learnable by a kernel sequence* $\kappa$
if `estimatorUniformERisk n (κ n) p → 0` as $n \to \infty$ for every $p \in F$. -/
def IsLearnableByKernel (F : Set (ℕ → unitInterval))
    (κ : (n : ℕ) → Kernel (Fin n → ℕ → Bool) (ℕ → ℝ)) : Prop :=
  ∀ p ∈ F, Tendsto (fun n ↦ estimatorUniformERisk n (κ n) p) atTop (𝓝 0)

section
variable {κ : (n : ℕ) → Kernel (Fin n → ℕ → Bool) (ℕ → ℝ)}
theorem isLearnableByKernel_iff : IsLearnableByKernel F κ ↔
    ∀ p ∈ F, Tendsto (fun n ↦ estimatorUniformERisk n (κ n) p) atTop (𝓝 0) := Iff.rfl

theorem IsLearnableByKernel.mono (h : IsLearnableByKernel F κ) (hGF : G ⊆ F) :
    IsLearnableByKernel G κ := fun p hp ↦ h p (hGF hp)

theorem IsLearnableByKernel.union (hF : IsLearnableByKernel F κ) (hG : IsLearnableByKernel G κ) :
    IsLearnableByKernel (F ∪ G) κ := fun p hp ↦ hp.elim (hF p) (hG p)

theorem IsLearnableByKernel.inter_left (hF : IsLearnableByKernel F κ) :
    IsLearnableByKernel (F ∩ G) κ := hF.mono Set.inter_subset_left

theorem IsLearnableByKernel.inter_right (hG : IsLearnableByKernel G κ) :
    IsLearnableByKernel (F ∩ G) κ := hG.mono Set.inter_subset_right
end

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is *learnable by a deterministic estimator
sequence* `est` if `detEstimatorUniformERisk n (est n) p → 0` as $n \to \infty$ for all
$p \in F$. -/
def IsLearnableBy (F : Set (ℕ → unitInterval))
    (est : (n : ℕ) → (Fin n → ℕ → Bool) → (ℕ → ℝ)) : Prop :=
  ∀ p ∈ F, Tendsto (fun n ↦ detEstimatorUniformERisk n (est n) p) atTop (𝓝 0)

section
variable {est : (n : ℕ) → (Fin n → ℕ → Bool) → (ℕ → ℝ)}
theorem isLearnableBy_iff : IsLearnableBy F est ↔
    ∀ p ∈ F, Tendsto (fun n ↦ detEstimatorUniformERisk n (est n) p) atTop (𝓝 0) := Iff.rfl

theorem IsLearnableBy.mono (h : IsLearnableBy F est) (hGF : G ⊆ F) : IsLearnableBy G est :=
  fun p hp ↦ h p (hGF hp)

theorem IsLearnableBy.union (hF : IsLearnableBy F est) (hG : IsLearnableBy G est) :
    IsLearnableBy (F ∪ G) est := fun p hp ↦ hp.elim (hF p) (hG p)

theorem IsLearnableBy.inter_left (hF : IsLearnableBy F est) : IsLearnableBy (F ∩ G) est :=
  hF.mono Set.inter_subset_left

theorem IsLearnableBy.inter_right (hG : IsLearnableBy G est) : IsLearnableBy (F ∩ G) est :=
  hG.mono Set.inter_subset_right

/-- For finite-risk estimators, `IsLearnableBy F est` in `ℝ≥0∞` is equivalent to convergence of
`estimatorUniformRisk` to `0` in `ℝ`. The finiteness guard rules out `(⊤ : ℝ≥0∞).toReal = 0`. -/
theorem isLearnableBy_iff_tendsto_estimatorUniformRisk
    (hfin : ∀ p ∈ F, ∀ n, detEstimatorUniformERisk n (est n) p ≠ ⊤) :
    IsLearnableBy F est ↔
      ∀ p ∈ F, Tendsto (fun n ↦ estimatorUniformRisk n (est n) p) atTop (𝓝 0) := by
  refine ⟨fun h p hp ↦ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h p hp),
    fun h p hp ↦ ?_⟩
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp (h p hp)
  rw [ENNReal.ofReal_zero] at hof
  exact hof.congr fun n ↦ ENNReal.ofReal_toReal (hfin p hp n)

/-- Specialization of `isLearnableBy_iff_tendsto_estimatorUniformRisk` to `[0, 1]`-valued
estimators. -/
theorem isLearnableBy_iff_tendsto_estimatorUniformRisk_of_unitInterval
    (hmem : ∀ n X j, est n X j ∈ Set.Icc (0 : ℝ) 1) :
    IsLearnableBy F est ↔
      ∀ p ∈ F, Tendsto (fun n ↦ estimatorUniformRisk n (est n) p) atTop (𝓝 0) :=
  isLearnableBy_iff_tendsto_estimatorUniformRisk fun p _ n ↦
    detEstimatorUniformERisk_ne_top_of_unitInterval n (hmem n) p
end

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is *kernel-learnable* if there exists a
sequence of Markov kernels learning $F$. -/
def IsKernelLearnableFamily (F : Set (ℕ → unitInterval)) : Prop :=
  ∃ κ, (∀ n, IsMarkovKernel (κ n)) ∧ IsLearnableByKernel F κ

theorem isKernelLearnableFamily_iff :
    IsKernelLearnableFamily F ↔ ∃ κ, (∀ n, IsMarkovKernel (κ n)) ∧ IsLearnableByKernel F κ :=
  Iff.rfl

theorem IsKernelLearnableFamily.mono (h : IsKernelLearnableFamily F) (hGF : G ⊆ F) :
    IsKernelLearnableFamily G := let ⟨κ, hκ, hl⟩ := h; ⟨κ, hκ, hl.mono hGF⟩

theorem IsKernelLearnableFamily.inter_left (hF : IsKernelLearnableFamily F) :
    IsKernelLearnableFamily (F ∩ G) := hF.mono Set.inter_subset_left

theorem IsKernelLearnableFamily.inter_right (hG : IsKernelLearnableFamily G) :
    IsKernelLearnableFamily (F ∩ G) := hG.mono Set.inter_subset_right

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is *learnable* if there exists a sequence of
measurable deterministic estimators learning $F$. -/
def IsLearnableProfileFamily (F : Set (ℕ → unitInterval)) : Prop :=
  ∃ est, (∀ n, Measurable (est n)) ∧ IsLearnableBy F est

theorem isLearnableProfileFamily_iff :
    IsLearnableProfileFamily F ↔ ∃ est, (∀ n, Measurable (est n)) ∧ IsLearnableBy F est := Iff.rfl

theorem IsLearnableProfileFamily.mono (h : IsLearnableProfileFamily F) (hGF : G ⊆ F) :
    IsLearnableProfileFamily G := let ⟨est, hm, hl⟩ := h; ⟨est, hm, hl.mono hGF⟩

theorem IsLearnableProfileFamily.inter_left (hF : IsLearnableProfileFamily F) :
    IsLearnableProfileFamily (F ∩ G) := hF.mono Set.inter_subset_left

theorem IsLearnableProfileFamily.inter_right (hG : IsLearnableProfileFamily G) :
    IsLearnableProfileFamily (F ∩ G) := hG.mono Set.inter_subset_right

/-- Every deterministically learnable profile family is kernel-learnable. -/
theorem IsLearnableProfileFamily.isKernelLearnableFamily (h : IsLearnableProfileFamily F) :
    IsKernelLearnableFamily F := by
  obtain ⟨est, hmeas, hlearn⟩ := h
  refine ⟨fun n ↦ Kernel.deterministic (est n) (hmeas n), fun _ ↦ inferInstance, fun p hp ↦ ?_⟩
  simpa only [← detEstimatorUniformERisk_eq_estimatorUniformERisk _ (hmeas _)] using hlearn p hp

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is *decaying* if every $p \in F$ satisfies
$\dot{p}_j \to 0$ as $j \to \infty$. -/
def IsDecayingProfileFamily (F : Set (ℕ → unitInterval)) : Prop :=
  ∀ p ∈ F, Tendsto (fun j ↦ (foldedProb (p j) : ℝ)) atTop (𝓝 0)

theorem isDecayingProfileFamily_iff :
    IsDecayingProfileFamily F ↔
      ∀ p ∈ F, Tendsto (fun j ↦ (foldedProb (p j) : ℝ)) atTop (𝓝 0) := Iff.rfl

theorem IsDecayingProfileFamily.mono (h : IsDecayingProfileFamily F) (hGF : G ⊆ F) :
    IsDecayingProfileFamily G := fun p hp ↦ h p (hGF hp)

theorem IsDecayingProfileFamily.union (hF : IsDecayingProfileFamily F)
    (hG : IsDecayingProfileFamily G) : IsDecayingProfileFamily (F ∪ G) :=
  fun p hp ↦ hp.elim (hF p) (hG p)

theorem IsDecayingProfileFamily.inter_left (hF : IsDecayingProfileFamily F) :
    IsDecayingProfileFamily (F ∩ G) := hF.mono Set.inter_subset_left

theorem IsDecayingProfileFamily.inter_right (hG : IsDecayingProfileFamily G) :
    IsDecayingProfileFamily (F ∩ G) := hG.mono Set.inter_subset_right

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is *strongly symmetric* if it is closed
under all coordinatewise reflections about $1 / 2$. -/
def IsStronglySymmetricProfileFamily (F : Set (ℕ → unitInterval)) : Prop :=
  ∀ p ∈ F, ∀ s : ℕ → Bool, bernoulliReflection s p ∈ F

theorem isStronglySymmetricProfileFamily_iff :
    IsStronglySymmetricProfileFamily F ↔
      ∀ p ∈ F, ∀ s : ℕ → Bool, bernoulliReflection s p ∈ F := Iff.rfl

theorem IsStronglySymmetricProfileFamily.union (hF : IsStronglySymmetricProfileFamily F)
    (hG : IsStronglySymmetricProfileFamily G) : IsStronglySymmetricProfileFamily (F ∪ G) :=
  fun p hp s ↦ hp.elim (fun h ↦ Or.inl (hF p h s)) (fun h ↦ Or.inr (hG p h s))

theorem IsStronglySymmetricProfileFamily.inter (hF : IsStronglySymmetricProfileFamily F)
    (hG : IsStronglySymmetricProfileFamily G) : IsStronglySymmetricProfileFamily (F ∩ G) :=
  fun p ⟨hFp, hGp⟩ s ↦ ⟨hF p hFp s, hG p hGp s⟩

end Predicates

/-! ### Positive & Negative Witnesses -/

/-- On the constant-zero profile, the product Bernoulli law is a Dirac mass at `false`, so the MLE
risk vanishes identically for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem mleUniformERisk_const_zero (n : ℕ) :
    mleUniformERisk n (fun _ ↦ (0 : unitInterval)) = 0 := by
  have hprod : bernoulliProductMeasure (fun _ ↦ (0 : unitInterval)) =
      Measure.dirac (fun _ : ℕ ↦ false) := by
    rw [bernoulliProductMeasure_def]; simp only [bernoulliMeasure_zero]
    exact Measure.infinitePi_dirac (fun _ : ℕ ↦ false)
  have hsamp : bernoulliSampleMeasure n (fun _ ↦ (0 : unitInterval)) =
      Measure.dirac (fun (_ : Fin n) (_ : ℕ) ↦ false) := by
    rw [bernoulliSampleMeasure_def, hprod, ← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_dirac (fun (_ : Fin n) (_ : ℕ) ↦ false)
  have hmeas : Measurable (fun X : Fin n → ℕ → Bool ↦
      eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun _ ↦ (0 : ℝ))) :=
    (measurable_eSupDist_left _).comp (measurable_coe_bernoulliMLE n)
  rw [mleUniformERisk_def, detEstimatorUniformERisk_def, hsamp]
  change ∫⁻ X, eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun _ ↦ (0 : ℝ))
      ∂(Measure.dirac (fun _ _ ↦ false)) = 0
  rw [lintegral_dirac' _ hmeas]
  have hzero : (fun j : ℕ ↦ (bernoulliMLE n (fun _ _ ↦ false) j : ℝ)) = fun _ ↦ 0 :=
    funext fun j ↦ by by_cases hn : n = 0 <;> simp [bernoulliMLE_def, hn]
  rw [hzero]; exact eSupDist_self (fun _ ↦ (0 : ℝ))

@[simp, grind =] theorem mleUniformRisk_const_zero (n : ℕ) :
    mleUniformRisk n (fun _ ↦ (0 : unitInterval)) = 0 := by
  rw [mleUniformRisk_eq_toReal, mleUniformERisk_const_zero, ENNReal.toReal_zero]

/-- Sharpness witness for the $n \ge 1$ guard in `mleUniformERisk_bernoulliReflection`: at
$n = 0$, the guarded MLE returns $0$, so its uniform risk on the constant-$1$ profile is $1$. -/
theorem mleUniformERisk_zero_const_one :
    mleUniformERisk 0 (fun _ ↦ (1 : unitInterval)) = 1 := by
  rw [mleUniformERisk_def, detEstimatorUniformERisk_def]
  have hconst : ∀ X : Fin 0 → ℕ → Bool,
      eSupDist (fun j ↦ (bernoulliMLE 0 X j : ℝ)) (fun _ ↦ (1 : ℝ)) = 1 := fun X ↦
    le_antisymm (eSupDist_unitInterval_le_one (bernoulliMLE 0 X) (fun _ ↦ 1)) <| by
      simpa [edist_dist, Real.dist_eq] using
        edist_le_eSupDist (fun j ↦ (bernoulliMLE 0 X j : ℝ)) (fun _ ↦ (1 : ℝ)) 0
  exact (lintegral_congr fun X ↦ by simpa using hconst X).trans (by simp)

/-- On the constant-one profile, the MLE risk vanishes for every $n \ge 1$. -/
theorem mleUniformERisk_const_one {n : ℕ} (hn : 1 ≤ n) :
    mleUniformERisk n (fun _ ↦ (1 : unitInterval)) = 0 := by
  have href : (fun _ : ℕ ↦ (1 : unitInterval)) =
      bernoulliReflection (fun _ ↦ false) (fun _ ↦ (0 : unitInterval)) := funext fun _ ↦ by simp
  rw [href, mleUniformERisk_bernoulliReflection hn, mleUniformERisk_const_zero]

/-- Non-vacuity witness: the singleton family `{0}` is learnable by the Bernoulli MLE. -/
theorem isLearnableProfileFamily_singleton_zero :
    IsLearnableProfileFamily {fun _ : ℕ ↦ (0 : unitInterval)} := by
  refine ⟨fun n X j ↦ (bernoulliMLE n X j : ℝ), fun n ↦ measurable_coe_bernoulliMLE n, ?_⟩
  rintro p rfl
  simpa [mleUniformERisk_def] using
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n ↦ (mleUniformERisk_const_zero n).symm

/-- Non-vacuity witness: the reflected LGC class $\dot{\mathcal{L}}$ is decaying. -/
theorem isDecayingProfileFamily_isInDotLGC : IsDecayingProfileFamily {p | IsInDotLGC p} :=
  fun _ hp ↦ tendsto_foldedProb_zero_of_isInDotLGC hp

/-- Negative witness: the constant midpoint singleton `{1 / 2}` is not a decaying family. -/
theorem not_isDecayingProfileFamily_const_half :
    ¬ IsDecayingProfileFamily {fun _ : ℕ ↦ halfUnit} := fun h ↦ by
  have ht : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using h (fun _ ↦ halfUnit) rfl
  have hval : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at hval

/-- Non-vacuity witness: the reflected LGC class $\dot{\mathcal{L}}$ is strongly symmetric. -/
theorem isStronglySymmetricProfileFamily_isInDotLGC :
    IsStronglySymmetricProfileFamily {p | IsInDotLGC p} :=
  fun p hp s ↦ (isInDotLGC_bernoulliReflection_iff s p).mpr hp

/-- Non-vacuity witness: every sublevel class $\mathcal{P}_{s, t}$ is strongly symmetric. -/
theorem isStronglySymmetricProfileFamily_lgcClassST (s t : ℝ≥0∞) :
    IsStronglySymmetricProfileFamily (lgcClassST s t) :=
  fun p hp b ↦ (mem_lgcClassST_bernoulliReflection_iff b p).mpr hp

/-- Negative witness: the singleton family `{0}` is not strongly symmetric. -/
theorem not_isStronglySymmetricProfileFamily_singleton_zero :
    ¬ IsStronglySymmetricProfileFamily {fun _ : ℕ ↦ (0 : unitInterval)} := fun h ↦ by
  have h0 := congrArg (fun f : ℕ → unitInterval ↦ (f 0 : ℝ)) (h (fun _ ↦ 0) rfl (fun _ ↦ false))
  simp [bernoulliReflection_apply_false] at h0

end PaperLib.ProbabilityTheory
