module

public import PaperLib.Probability.Kernel.UniversallyMeasurable
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Universally Measurable Composition-Products and Trajectory Measures

This module builds universally measurable composition-products
(`MeasureTheory.Measure.univCompProd`) and Ionescu–Tulcea trajectory probability measures
(`ProbabilityTheory.Kernel.univTrajMeasure`) for sequences of universally measurable Markov
transition kernels on countably generated measurable spaces, together with a projective uniqueness
theorem, an equivariant almost-everywhere pushforward theorem, and real-line separation witnesses.

## Main declarations

- `MeasureTheory.Measure.univCompProd`, `MeasureTheory.Measure.univCompProd_def`,
  `MeasureTheory.Measure.univCompProd_apply`,
  `MeasureTheory.Measure.univCompProd_eq_compProd_of_ae_eq`,
  `MeasureTheory.Measure.univCompProd_congr`: universally measurable composition-products.
- `ProbabilityTheory.Kernel.univTrajMeasure`,
  `ProbabilityTheory.Kernel.isProbabilityMeasure_univTrajMeasure`,
  `ProbabilityTheory.Kernel.map_zero_univTrajMeasure`,
  `ProbabilityTheory.Kernel.map_frestrictLe_univTrajMeasure_univCompProd`,
  `ProbabilityTheory.Kernel.univTrajMeasure_eq_of_forall_map_univCompProd`,
  `ProbabilityTheory.Kernel.univTrajMeasure_map_eq_of_ae`,
  `ProbabilityTheory.Kernel.univTrajMeasure_map_eq`: trajectory measures for sequences of
  universally measurable Markov kernels, projective characterization, and equivariant pushforward.
- `ProbabilityTheory.Kernel.exists_universallyMeasurable_not_measurable_kernel_real`,
  `ProbabilityTheory.Kernel.exists_not_universallyMeasurable_kernel_real`: non-vacuity and
  sharpness witnesses on `ℝ`.
-/

public section

open Filter MeasurableSpace MeasureTheory Preorder Set
open scoped ENNReal ProbabilityTheory

section UniversallyMeasurableTraj

namespace MeasureTheory.Measure

variable {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]

/-- Universally measurable composition-product of an $s$-finite measure `μ : Measure α` with a
universally measurable kernel `κ : Kernel[universallyMeasurable α] α β`, yielding a
measure on the ambient product $\sigma$-algebra `mα.prod mβ`. -/
@[expose]
noncomputable def univCompProd (μ : Measure α) [SFinite μ]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ) :
    Measure (α × β) :=
  (@Measure.compProd α β (universallyMeasurable α) mβ μ.toUniversallyMeasurable κ).trim
    (sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable α)))
      le_sup_right)

/-- Definitional unfolding of `MeasureTheory.Measure.univCompProd`. -/
theorem univCompProd_def (μ : Measure α) [SFinite μ]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ) :
    μ.univCompProd κ =
      (@Measure.compProd α β (universallyMeasurable α) mβ μ.toUniversallyMeasurable κ).trim
        (sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable α)))
          le_sup_right) :=
  rfl

/-- Evaluating `μ.univCompProd κ` on a measurable product set `s : Set (α × β)` integrates the
fiber measures `κ a (Prod.mk a ⁻¹' s)` against `μ.toUniversallyMeasurable`. -/
theorem univCompProd_apply (μ : Measure α) [SFinite μ]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ)
    [ProbabilityTheory.IsSFiniteKernel κ] {s : Set (α × β)} (hs : MeasurableSet s) :
    μ.univCompProd κ s = ∫⁻ a, κ a (Prod.mk a ⁻¹' s) ∂μ.toUniversallyMeasurable := by
  have hle : mα.prod mβ ≤ @MeasurableSpace.prod α β (universallyMeasurable α) mβ :=
    sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable α)))
      le_sup_right
  rw [univCompProd, trim_measurableSet_eq hle hs,
    @Measure.compProd_apply α β (universallyMeasurable α) mβ μ.toUniversallyMeasurable κ _ _ s
      (hle _ hs)]

instance instIsFiniteMeasureUnivCompProd (μ : Measure α) [IsFiniteMeasure μ]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ)
    [ProbabilityTheory.IsFiniteKernel κ] :
    IsFiniteMeasure (μ.univCompProd κ) := by
  have hle : mα.prod mβ ≤ @MeasurableSpace.prod α β (universallyMeasurable α) mβ :=
    sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable α)))
      le_sup_right
  have hfin : @IsFiniteMeasure (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ)
      (@Measure.compProd α β (universallyMeasurable α) mβ μ.toUniversallyMeasurable κ) := by
    let _ : MeasurableSpace α := universallyMeasurable α
    exact inferInstance
  exact @isFiniteMeasure_trim (α × β) (mα.prod mβ)
    (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) _ hle hfin

instance instIsProbabilityMeasureUnivCompProd (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ)
    [ProbabilityTheory.IsMarkovKernel κ] :
    IsProbabilityMeasure (μ.univCompProd κ) := by
  refine ⟨?_⟩
  rw [univCompProd_apply μ κ MeasurableSet.univ]
  have h1 (a : α) : κ a (Prod.mk a ⁻¹' univ) = 1 := by
    simpa only [preimage_univ] using measure_univ (μ := κ a)
  simp_rw [h1, lintegral_one]
  exact measure_univ (μ := μ.toUniversallyMeasurable)

/-- If a universally measurable kernel `κ` agrees `μ`-almost everywhere with a standard measurable
kernel `κ'`, then `μ.univCompProd κ = μ ⊗ₘ κ'`. -/
theorem univCompProd_eq_compProd_of_ae_eq (μ : Measure α) [SFinite μ]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ)
    [ProbabilityTheory.IsSFiniteKernel κ]
    (κ' : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsSFiniteKernel κ']
    (hae : κ =ᵐ[μ] κ') :
    μ.univCompProd κ = μ ⊗ₘ κ' := by
  refine Measure.ext fun s hs ↦ ?_
  rw [univCompProd_apply μ κ hs, Measure.compProd_apply hs]
  have hae' : (fun a ↦ κ a (Prod.mk a ⁻¹' s)) =ᵐ[μ.toUniversallyMeasurable]
      fun a ↦ κ' a (Prod.mk a ⁻¹' s) := by
    rw [MeasureTheory.ae_eq_toUniversallyMeasurable_iff]
    filter_upwards [hae] with a ha
    rw [ha]
  rw [lintegral_congr_ae hae']
  exact lintegral_toUniversallyMeasurable_of_aemeasurable μ
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs).aemeasurable

/-- Congruence of `MeasureTheory.Measure.univCompProd` under `μ`-almost everywhere equality of
universally measurable kernels. -/
theorem univCompProd_congr (μ : Measure α) [SFinite μ]
    {κ₁ κ₂ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ}
    [ProbabilityTheory.IsSFiniteKernel κ₁] [ProbabilityTheory.IsSFiniteKernel κ₂]
    (hae : κ₁ =ᵐ[μ] κ₂) :
    μ.univCompProd κ₁ = μ.univCompProd κ₂ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [univCompProd_apply μ κ₁ hs, univCompProd_apply μ κ₂ hs]
  refine lintegral_congr_ae ?_
  rw [MeasureTheory.ae_eq_toUniversallyMeasurable_iff]
  filter_upwards [hae] with a ha
  rw [ha]

end MeasureTheory.Measure

end UniversallyMeasurableTraj

section UniversallyMeasurableTrajDefs

namespace ProbabilityTheory.Kernel

section TrajMeasure

attribute [local instance] MeasureTheory.ProbabilityMeasure.instCountablyGenerated
  MeasureTheory.ProbabilityMeasure.instMeasurableEq

private noncomputable def stepGlue (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)] (n : ℕ) :
    ((Π i : Finset.Iic n, X i) × X (n + 1)) → Π i : Finset.Iic (n + 1), X i :=
  IicProdIoc n (n + 1) ∘ Prod.map id (MeasurableEquiv.piSingleton n)

private lemma measurable_stepGlue {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ) :
    Measurable (stepGlue X n) :=
  measurable_IicProdIoc.comp
    (measurable_fst.prodMk ((MeasurableEquiv.piSingleton n).measurable.comp measurable_snd))

private lemma stepGlue_comp_frestrictLe {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ) :
    (stepGlue X n) ∘ (fun x : Π k, X k ↦ (frestrictLe n x, x (n + 1))) =
      frestrictLe (n + 1) := by
  ext x ⟨i, hi⟩
  simp only [Function.comp_apply, stepGlue, Prod.map_apply, id_eq, IicProdIoc,
    MeasurableEquiv.piSingleton, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
  by_cases h : i ≤ n
  · simp [h, frestrictLe_apply]
  · have hi_eq : i = n + 1 := by
      have : i ≤ n + 1 := Finset.mem_Iic.mp hi
      omega
    subst hi_eq
    simp [h, frestrictLe_apply]

private noncomputable def univPartialStep {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ)
    (P : Measure (Π i : Finset.Iic n, X i)) [IsProbabilityMeasure P]
    (κₙ : Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [IsMarkovKernel κₙ] :
    { Q : Measure (Π i : Finset.Iic (n + 1), X i) // IsProbabilityMeasure Q } :=
  ⟨(P.univCompProd κₙ).map (stepGlue X n), inferInstance⟩

private noncomputable def univPartialProb {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    (n : ℕ) → { P : Measure (Π i : Finset.Iic n, X i) // IsProbabilityMeasure P }
  | 0 =>
      let P₀ := μ₀.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm
      ⟨P₀, inferInstance⟩
  | n + 1 =>
      @univPartialStep X _ n (univPartialProb μ₀ κ n).1 (univPartialProb μ₀ κ n).2 (κ n) _

private noncomputable def univPartialMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    Measure (Π i : Finset.Iic n, X i) :=
  (univPartialProb μ₀ κ n).1

private instance instIsProbabilityMeasureUnivPartialMeasure {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsProbabilityMeasure (univPartialMeasure μ₀ κ n) :=
  (univPartialProb μ₀ κ n).2

private lemma univPartialMeasure_zero {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    univPartialMeasure μ₀ κ 0 =
      μ₀.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm :=
  rfl

private lemma univPartialMeasure_succ {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    univPartialMeasure μ₀ κ (n + 1) =
      ((univPartialMeasure μ₀ κ n).univCompProd (κ n)).map (stepGlue X n) :=
  rfl

private noncomputable def stdApproxKernel {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    Kernel (Π i : Finset.Iic n, X i) (X (n + 1)) :=
  let Pₙ := univPartialMeasure μ₀ κ n
  let f : (Π i : Finset.Iic n, X i) → ProbabilityMeasure (X (n + 1)) :=
    fun h ↦ ⟨κ n h, inferInstance⟩
  have hf : @Measurable (Π i : Finset.Iic n, X i) (ProbabilityMeasure (X (n + 1)))
      (universallyMeasurable _) inferInstance f :=
    measurable_universallyMeasurable_kernel_toProbabilityMeasure (κ n)
  have hae : AEMeasurable f Pₙ := aemeasurable_of_measurable_universallyMeasurable hf Pₙ
  { toFun := Subtype.val ∘ hae.mk f
    measurable' := measurable_subtype_coe.comp hae.measurable_mk }

private instance instIsMarkovKernelStdApproxKernel {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsMarkovKernel (stdApproxKernel μ₀ κ n) := by
  refine ⟨fun h ↦ ?_⟩
  dsimp only [stdApproxKernel, Function.comp_apply]
  exact (((aemeasurable_of_measurable_universallyMeasurable
    (measurable_universallyMeasurable_kernel_toProbabilityMeasure (κ n))
    (univPartialMeasure μ₀ κ n)).mk _) h).prop

private lemma stdApproxKernel_ae_eq {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (fun h ↦ (stdApproxKernel μ₀ κ n h : Measure (X (n + 1)))) =ᵐ[univPartialMeasure μ₀ κ n]
      fun h ↦ κ n h := by
  let Pₙ := univPartialMeasure μ₀ κ n
  let f : (Π i : Finset.Iic n, X i) → ProbabilityMeasure (X (n + 1)) :=
    fun h ↦ ⟨κ n h, inferInstance⟩
  have hf : @Measurable (Π i : Finset.Iic n, X i) (ProbabilityMeasure (X (n + 1)))
      (universallyMeasurable _) inferInstance f :=
    measurable_universallyMeasurable_kernel_toProbabilityMeasure (κ n)
  have hae : AEMeasurable f Pₙ := aemeasurable_of_measurable_universallyMeasurable hf Pₙ
  filter_upwards [hae.ae_eq_mk] with h hh
  dsimp only [stdApproxKernel, Function.comp_apply]
  exact congrArg Subtype.val hh.symm

/-- Ionescu–Tulcea trajectory probability measure on $\prod_{n \in \mathbb{N}} X_n$ for a
sequence of universally measurable Markov transition kernels
`κ n : Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)] (Π i : Finset.Iic n, X i)
(X (n + 1))` starting from an initial probability measure `μ₀ : Measure (X 0)`. -/
noncomputable def univTrajMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    Measure (Π n, X n) :=
  (Kernel.traj (stdApproxKernel μ₀ κ) 0) ∘ₘ
    (μ₀.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm)

/-- The universally measurable Ionescu–Tulcea trajectory measure `univTrajMeasure μ₀ κ` is a
probability measure. -/
instance isProbabilityMeasure_univTrajMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    IsProbabilityMeasure (univTrajMeasure μ₀ κ) := by
  rw [univTrajMeasure]
  infer_instance

private lemma univCompProd_congr_left {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {μ₁ μ₂ : Measure α} [SFinite μ₁] [SFinite μ₂]
    (κ : @ProbabilityTheory.Kernel α β (universallyMeasurable α) mβ)
    (h : μ₁ = μ₂) :
    μ₁.univCompProd κ = μ₂.univCompProd κ := by
  subst h
  rfl

private lemma map_frestrictLe_univTrajMeasure_compProd_std {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, CountablyGenerated (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (univTrajMeasure μ₀ κ).map (frestrictLe n) ⊗ₘ stdApproxKernel μ₀ κ n =
      (univTrajMeasure μ₀ κ).map (fun x ↦ (frestrictLe n x, x (n + 1))) := by
  rw [Measure.compProd_eq_comp_prod, univTrajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe n),
    Kernel.traj_map_frestrictLe, Measure.comp_assoc,
    Measure.map_comp _ _ ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
  congr with x₀ : 1
  rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod,
    Kernel.map_apply _ ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))),
    Kernel.partialTraj_compProd_eq_map_traj zero_le]

private lemma map_frestrictLe_univTrajMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (univTrajMeasure μ₀ κ).map (frestrictLe n) = univPartialMeasure μ₀ κ n := by
  induction n with
  | zero =>
    rw [univTrajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, univPartialMeasure_zero]
    simp
  | succ n ih =>
    rw [← stepGlue_comp_frestrictLe (X := X) n,
      ← Measure.map_map (measurable_stepGlue n)
        ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
    rw [← map_frestrictLe_univTrajMeasure_compProd_std, univPartialMeasure_succ, ih,
      Measure.univCompProd_eq_compProd_of_ae_eq _ (κ n) (stdApproxKernel μ₀ κ n)
        (stdApproxKernel_ae_eq μ₀ κ n).symm]

/-- Pushing forward `univTrajMeasure μ₀ κ` to coordinate `0` recovers the initial distribution
`μ₀`. -/
@[simp]
theorem map_zero_univTrajMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    (univTrajMeasure μ₀ κ).map (fun x ↦ x 0) = μ₀ := by
  let e := MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)
  have h0 : (fun x : Π n, X n ↦ x 0) = e ∘ frestrictLe 0 := by
    ext x
    simp [e]
    rfl
  rw [h0, ← Measure.map_map e.measurable (measurable_frestrictLe 0),
    map_frestrictLe_univTrajMeasure, univPartialMeasure_zero,
    Measure.map_map e.measurable e.symm.measurable]
  simp

/-- At every horizon `n`, `univTrajMeasure μ₀ κ` satisfies the universally measurable step
disintegration identity `((univTrajMeasure μ₀ κ).map (frestrictLe n)).univCompProd (κ n) =
(univTrajMeasure μ₀ κ).map (fun x ↦ (frestrictLe n x, x (n + 1)))`. -/
theorem map_frestrictLe_univTrajMeasure_univCompProd {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    ((univTrajMeasure μ₀ κ).map (frestrictLe n)).univCompProd (κ n) =
      (univTrajMeasure μ₀ κ).map (fun x ↦ (frestrictLe n x, x (n + 1))) := by
  rw [univCompProd_congr_left (κ n) (map_frestrictLe_univTrajMeasure μ₀ κ n),
    Measure.univCompProd_eq_compProd_of_ae_eq _ (κ n) (stdApproxKernel μ₀ κ n)
      (stdApproxKernel_ae_eq μ₀ κ n).symm,
    ← map_frestrictLe_univTrajMeasure μ₀ κ n,
    map_frestrictLe_univTrajMeasure_compProd_std]

/-- **Projective uniqueness for `univTrajMeasure`**: any probability measure `Q` on `Π n, X n`
whose coordinate-`0` marginal is `μ₀` and whose step-`n` finite-horizon joint marginals satisfy
`Q.map (fun x ↦ (frestrictLe n x, x (n + 1))) = (Q.map (frestrictLe n)).univCompProd (κ n)`
coincides with `univTrajMeasure μ₀ κ`. -/
theorem univTrajMeasure_eq_of_forall_map_univCompProd {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, CountablyGenerated (X n)] (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {Q : Measure (Π n, X n)} [IsProbabilityMeasure Q]
    (h0 : Q.map (fun x ↦ x 0) = μ₀)
    (hstep : ∀ n : ℕ,
      Q.map (fun x ↦ (frestrictLe n x, x (n + 1))) =
        (Q.map (frestrictLe n)).univCompProd (κ n)) :
    Q = univTrajMeasure μ₀ κ := by
  have hmap : ∀ n, Q.map (frestrictLe n) = univPartialMeasure μ₀ κ n := by
    intro n
    induction n with
    | zero =>
      let e := MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)
      have he : frestrictLe (π := X) 0 = e.symm ∘ (fun x ↦ x 0) := by
        ext x i
        have : i = default := Subsingleton.elim _ _
        subst this
        simp [e, frestrictLe_apply]
        rfl
      rw [he, ← Measure.map_map e.symm.measurable (measurable_pi_apply 0), h0,
        univPartialMeasure_zero]
    | succ n ih =>
      rw [← stepGlue_comp_frestrictLe (X := X) n,
        ← Measure.map_map (measurable_stepGlue n)
          ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))),
        hstep n, univCompProd_congr_left (κ n) ih, univPartialMeasure_succ]
  have hfam : IsProjectiveMeasureFamily
      (inducedFamily (fun n ↦ (univTrajMeasure μ₀ κ).map (frestrictLe n))) :=
    isProjectiveMeasureFamily_inducedFamily _ fun a b hab ↦ by
      rw [Measure.map_map (measurable_frestrictLe₂ hab) (measurable_frestrictLe b),
        frestrictLe₂_comp_frestrictLe]
  have hlim_Q : IsProjectiveLimit Q
      (inducedFamily (fun n ↦ (univTrajMeasure μ₀ κ).map (frestrictLe n))) := by
    rw [isProjectiveLimit_nat_iff hfam]
    intro n
    rw [inducedFamily_Iic, hmap n, map_frestrictLe_univTrajMeasure]
  have hlim_U : IsProjectiveLimit (univTrajMeasure μ₀ κ)
      (inducedFamily (fun n ↦ (univTrajMeasure μ₀ κ).map (frestrictLe n))) := by
    rw [isProjectiveLimit_nat_iff hfam]
    intro n
    rw [inducedFamily_Iic]
  exact (hlim_U.unique hlim_Q).symm

/-- **Equivariant pushforward of `univTrajMeasure`**: if coordinatewise measurable maps
`f n : X n → Y n` intertwine initial laws and push forward `κ n` to `η n` almost everywhere
along finite-horizon projections of `univTrajMeasure μ₀ κ`, then `(univTrajMeasure μ₀ κ).map
(fun x n ↦ f n (x n)) = univTrajMeasure ν₀ η`. -/
theorem univTrajMeasure_map_eq_of_ae {X Y : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, CountablyGenerated (X n)] [∀ n, CountablyGenerated (Y n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ν₀ : Measure (Y 0)) [IsProbabilityMeasure ν₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)]
    (η : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, Y i)]
      (Π i : Finset.Iic n, Y i) (Y (n + 1)))
    [∀ n, IsMarkovKernel (η n)]
    (f : (n : ℕ) → X n → Y n) (hf : ∀ n, Measurable (f n))
    (h0 : μ₀.map (f 0) = ν₀)
    (hstep : ∀ n : ℕ, ∀ᵐ h ∂((univTrajMeasure μ₀ κ).map (frestrictLe n)),
      (κ n h).map (f (n + 1)) = η n (fun i ↦ f i.1 (h i))) :
    (univTrajMeasure μ₀ κ).map (fun x n ↦ f n (x n)) = univTrajMeasure ν₀ η := by
  let F : (Π n, X n) → (Π n, Y n) := fun x n ↦ f n (x n)
  have hF_meas : Measurable F := Measurable.of_eval fun n ↦ (hf n).comp (measurable_pi_apply n)
  let Q : Measure (Π n, Y n) := (univTrajMeasure μ₀ κ).map F
  have hQ0 : Q.map (fun y ↦ y 0) = ν₀ := by
    rw [Measure.map_map (measurable_pi_apply 0) hF_meas]
    have hcomp : ((fun y : Π n, Y n ↦ y 0) ∘ F) = (f 0) ∘ (fun x ↦ x 0) := rfl
    rw [hcomp, ← Measure.map_map (hf 0) (measurable_pi_apply 0), map_zero_univTrajMeasure, h0]
  refine univTrajMeasure_eq_of_forall_map_univCompProd ν₀ η hQ0 fun n ↦ ?_
  let Fₙ : (Π i : Finset.Iic n, X i) → (Π i : Finset.Iic n, Y i) := fun h i ↦ f i.1 (h i)
  have hFₙ_meas : Measurable Fₙ :=
    Measurable.of_eval fun i ↦ (hf i.1).comp (measurable_pi_apply i)
  have hcomm1 : (fun y : Π n, Y n ↦ (frestrictLe n y, y (n + 1))) ∘ F =
      (Prod.map Fₙ (f (n + 1))) ∘ (fun x : Π n, X n ↦ (frestrictLe n x, x (n + 1))) := by
    ext x <;> rfl
  have hcomm2 : (frestrictLe n) ∘ F = Fₙ ∘ (frestrictLe n) := by
    ext x i
    rfl
  rw [Measure.map_map ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))) hF_meas,
    hcomm1, ← Measure.map_map (hFₙ_meas.prodMap (hf (n + 1)))
      ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
  have hQ_map : Q.map (frestrictLe n) = ((univTrajMeasure μ₀ κ).map (frestrictLe n)).map Fₙ := by
    rw [Measure.map_map (measurable_frestrictLe n) hF_meas, hcomm2,
      ← Measure.map_map hFₙ_meas (measurable_frestrictLe n)]
  rw [univCompProd_congr_left (η n) hQ_map, ← map_frestrictLe_univTrajMeasure_univCompProd]
  let Pₙ := (univTrajMeasure μ₀ κ).map (frestrictLe n)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply (hFₙ_meas.prodMap (hf (n + 1))) hS,
    Measure.univCompProd_apply Pₙ (κ n) (hS.preimage (hFₙ_meas.prodMap (hf (n + 1)))),
    Measure.univCompProd_apply (Pₙ.map Fₙ) (η n) hS]
  have hκ_eq :
      (fun h ↦ κ n h (Prod.mk h ⁻¹' ((Prod.map Fₙ (f (n + 1))) ⁻¹' S))) =ᵐ[
          Pₙ.toUniversallyMeasurable]
        fun h ↦ η n (Fₙ h) (Prod.mk (Fₙ h) ⁻¹' S) := by
    rw [MeasureTheory.ae_eq_toUniversallyMeasurable_iff]
    filter_upwards [hstep n] with h hh
    have hpre : Prod.mk h ⁻¹' (Prod.map Fₙ (f (n + 1)) ⁻¹' S) =
        f (n + 1) ⁻¹' (Prod.mk (Fₙ h) ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply (hf (n + 1)) (measurable_prodMk_left hS), hh]
  rw [lintegral_congr_ae hκ_eq]
  have hle_prod :
      (@Prod.instMeasurableSpace (Π i : Finset.Iic n, Y i) (Y (n + 1))
        MeasurableSpace.pi _) ≤
      (@Prod.instMeasurableSpace (Π i : Finset.Iic n, Y i) (Y (n + 1))
        (universallyMeasurable _) _) :=
    sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable _)))
      le_sup_right
  let g : (Π i : Finset.Iic n, Y i) → ℝ≥0∞ := fun h' ↦ η n h' (Prod.mk h' ⁻¹' S)
  have hg_univ : @Measurable (Π i : Finset.Iic n, Y i) ℝ≥0∞ (universallyMeasurable _)
      inferInstance g :=
    @Kernel.measurable_kernel_prodMk_left (Π i : Finset.Iic n, Y i) (Y (n + 1))
      (universallyMeasurable _) _ (η n) _ S (hle_prod _ hS)
  have hgf_univ : @Measurable (Π i : Finset.Iic n, X i) ℝ≥0∞ (universallyMeasurable _)
      inferInstance (fun a ↦ g (Fₙ a)) :=
    hg_univ.comp hFₙ_meas.universallyMeasurable
  rw [lintegral_toUniversallyMeasurable Pₙ hgf_univ,
    lintegral_toUniversallyMeasurable (Pₙ.map Fₙ) hg_univ,
    ← MeasureTheory.lintegral_map'
      (aemeasurable_of_measurable_universallyMeasurable hg_univ (Pₙ.map Fₙ))
      hFₙ_meas.aemeasurable]

/-- Pointwise variant of `univTrajMeasure_map_eq_of_ae` when the coordinate maps intertwine the
transition kernels everywhere on `Π i : Finset.Iic n, X i`. -/
theorem univTrajMeasure_map_eq {X Y : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, CountablyGenerated (X n)] [∀ n, CountablyGenerated (Y n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ν₀ : Measure (Y 0)) [IsProbabilityMeasure ν₀]
    (κ : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, X i)]
      (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)]
    (η : (n : ℕ) → Kernel[universallyMeasurable (Π i : Finset.Iic n, Y i)]
      (Π i : Finset.Iic n, Y i) (Y (n + 1)))
    [∀ n, IsMarkovKernel (η n)]
    (f : (n : ℕ) → X n → Y n) (hf : ∀ n, Measurable (f n))
    (h0 : μ₀.map (f 0) = ν₀)
    (hstep : ∀ (n : ℕ) (h : Π i : Finset.Iic n, X i),
      (κ n h).map (f (n + 1)) = η n (fun i ↦ f i.1 (h i))) :
    (univTrajMeasure μ₀ κ).map (fun x n ↦ f n (x n)) = univTrajMeasure ν₀ η :=
  univTrajMeasure_map_eq_of_ae μ₀ ν₀ κ η f hf h0 fun n ↦ ae_of_all _ (hstep n)

end TrajMeasure

/-! ### Non-vacuity and sharpness witnesses on `ℝ` -/

section NonVacuityAndSharpnessWitnesses

/-- On the Euclidean real line `ℝ`, there exists a universally measurable Markov kernel
`κ : Kernel[universallyMeasurable ℝ] ℝ ℝ` (built from an analytic non-Borel set via `ofUnivProba`)
that is not Borel measurable, and whose `univTrajMeasure` starting from `δ_0` is a trajectory
probability measure. -/
theorem exists_universallyMeasurable_not_measurable_kernel_real :
    ∃ (κ : Kernel[universallyMeasurable ℝ] ℝ ℝ) (hκ : IsMarkovKernel κ),
      ¬ @Measurable ℝ (Measure ℝ) inferInstance inferInstance κ ∧
      IsProbabilityMeasure
        (@univTrajMeasure (fun _ ↦ ℝ) _ _ (Measure.dirac (0 : ℝ)) _ (fun n ↦
          @Kernel.comap ℝ ℝ (universallyMeasurable ℝ) inferInstance
            (Π _ : Finset.Iic n, ℝ) (universallyMeasurable _) κ
            (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
            ((measurable_pi_apply _).universallyMeasurable))
          (fun _ ↦ ⟨fun _ ↦ hκ.isProbabilityMeasure _⟩)) := by
  classical
  obtain ⟨S, hS_univ, hS_not_meas⟩ := exists_universallyMeasurableSet_not_measurableSet_real
  let p1 : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
  let p0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let f : ℝ → ProbabilityMeasure ℝ := fun x ↦ if x ∈ S then p1 else p0
  have hf_meas :
      @Measurable ℝ (ProbabilityMeasure ℝ) (universallyMeasurable ℝ) inferInstance f := by
    intro T _
    by_cases h1 : p1 ∈ T <;> by_cases h0 : p0 ∈ T
    · have hpre : f ⁻¹' T = Set.univ := by
        ext x; by_cases hx : x ∈ S <;> simp [f, hx, h1, h0]
      rw [hpre]; exact @MeasurableSet.univ ℝ (universallyMeasurable ℝ)
    · have hpre : f ⁻¹' T = S := by
        ext x; by_cases hx : x ∈ S <;> simp [f, hx, h1, h0]
      rw [hpre]; exact hS_univ
    · have hpre : f ⁻¹' T = Sᶜ := by
        ext x; by_cases hx : x ∈ S <;> simp [f, hx, h1, h0]
      rw [hpre]; exact hS_univ.compl
    · have hpre : f ⁻¹' T = ∅ := by
        ext x; by_cases hx : x ∈ S <;> simp [f, hx, h1, h0]
      rw [hpre]; exact @MeasurableSet.empty ℝ (universallyMeasurable ℝ)
  let κ : Kernel[universallyMeasurable ℝ] ℝ ℝ := ofUnivProba f hf_meas
  refine ⟨κ, inferInstance, fun hκ ↦ hS_not_meas ?_, inferInstance⟩
  have hev : Measurable fun x : ℝ ↦ κ x {1} :=
    (Measure.measurable_coe (measurableSet_singleton 1)).comp hκ
  have hpre : S = (fun x : ℝ ↦ κ x {1}) ⁻¹' {1} := by
    ext x
    by_cases hx : x ∈ S <;> simp [κ, f, p1, p0, hx, Measure.dirac_apply']
  rw [hpre]
  exact hev (measurableSet_singleton 1)

/-- On the Euclidean real line `ℝ`, separating along a Vitali set yields a Markov family
`ℝ → Measure ℝ` that fails even `universallyMeasurable ℝ`-measurability, showing sharpness of the
universal measurability hypothesis. -/
theorem exists_not_universallyMeasurable_kernel_real :
    ∃ (κ : ℝ → Measure ℝ), (∀ x, IsProbabilityMeasure (κ x)) ∧
      ¬ @Measurable ℝ (Measure ℝ) (universallyMeasurable ℝ) inferInstance κ := by
  classical
  obtain ⟨V, hV⟩ := exists_not_universallyMeasurableSet_real
  let κ : ℝ → Measure ℝ := fun x ↦ if x ∈ V then Measure.dirac 1 else Measure.dirac 0
  refine ⟨κ, fun x ↦ by by_cases hx : x ∈ V <;> simp only [κ, hx, ↓reduceIte] <;> infer_instance,
    fun hκ ↦ hV ?_⟩
  have hev : @Measurable ℝ ℝ≥0∞ (universallyMeasurable ℝ) inferInstance fun x ↦ κ x {1} :=
    @Measurable.comp ℝ (Measure ℝ) ℝ≥0∞ (universallyMeasurable ℝ) inferInstance inferInstance
      _ _ (Measure.measurable_coe (measurableSet_singleton 1)) hκ
  have hpre : V = (fun x : ℝ ↦ κ x {1}) ⁻¹' {1} := by
    ext x
    by_cases hx : x ∈ V <;> simp [κ, hx, Measure.dirac_apply']
  rw [hpre, ← measurableSet_universallyMeasurable_iff]
  exact hev (measurableSet_singleton 1)

end NonVacuityAndSharpnessWitnesses

end ProbabilityTheory.Kernel

end UniversallyMeasurableTrajDefs
