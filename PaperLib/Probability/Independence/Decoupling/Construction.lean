module

public import PaperLib.Probability.Independence.Decoupling.Defs
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.ConditionalExpectation

/-!
# Product Markov Kernels and Existence of Decoupled Sequences

Product Markov kernel constructions and general existence theorems for decoupled tangent sequences
in probability theory without standing standard-Borel hypotheses on the ambient sample space:

1. **Infinite product of Markov kernels (`PaperLib.ProbabilityTheory.Kernel.infinitePiFamily`)**:
   pointwise infinite product $\omega \mapsto \bigotimes_{i \in \iota} \eta_i(\omega, \cdot)$ of an
   arbitrary indexed family of Markov kernels $\eta_i : \mathrm{Kernel}\,\alpha\,(X_i)$, its Markov
   property, evaluation on finite cylinder rectangles, coordinate marginals, and rectangle
   evaluation of the composition-product measure $\mu \otimes_{\mathrm{m}}
   \mathrm{infinitePiFamily}\,\eta$.
2. **Kwapień–Woyczyński existence of decoupled sequences (`isDecoupledSeq_kwapien`,
   `exists_isDecoupledSeq`, `exists_isDecoupledFinSeq`)**: for any probability space
   $(\Omega, \mathcal{F}, P)$ and any measurable sequence $d : \mathbb{N} \to \Omega \to E$ (or
   $d : \mathrm{Fin}\,n \to \Omega \to E$) valued in a nonempty standard Borel space $E$, explicit
   construction of the enlarged probability space $\Omega \times (\mathbb{N} \to E)$ with measure
   $P \otimes_{\mathrm{m}} \mathrm{infinitePiFamily}\,\eta$ built from regular conditional
   distributions of $d_k$ given $(d_0, \dots, d_{k-1})$, proving measure-preservation of
   $\mathrm{Prod.fst}$ and decoupling of the lifted and coordinate sequences with respect to the
   joint natural filtration and master $\sigma$-algebra $\sigma(\{\tilde{d}_k\})$.
3. **Decoupling via independent copies and prefix functionals (`isDecoupledSeq_of_indep_copies`,
   `isDecoupledFinSeq_of_indep_copies`)**: explicit decoupling on the original probability space for
   sequences $d_k = \Phi_k((X_j)_{j < k}, X_k)$ and $e_k = \Phi_k((X_j)_{j < k}, \tilde{X}_k)$ built
   from mutually independent identically distributed coordinate copies $(X_k, \tilde{X}_k)$ and
   measurable prefix functionals $\Phi_k$, in both $\mathbb{N}$-indexed and `Fin n`-indexed
   horizons.

## Main declarations

* `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily`,
  `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily_def`,
  `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily_apply`,
  `PaperLib.ProbabilityTheory.Kernel.instIsMarkovKernelInfinitePiFamily`,
  `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily_pi`,
  `PaperLib.ProbabilityTheory.Kernel.map_infinitePiFamily_eval`,
  `PaperLib.ProbabilityTheory.compProd_infinitePiFamily_prod`.
* `PaperLib.ProbabilityTheory.kwapienPrefixTuple`, `PaperLib.ProbabilityTheory.kwapienStepKernel`,
  `PaperLib.ProbabilityTheory.kwapienEnlargedMeasure`,
  `PaperLib.ProbabilityTheory.measurePreserving_fst_kwapienEnlargedMeasure`,
  `PaperLib.ProbabilityTheory.kwapienLiftSeq`, `PaperLib.ProbabilityTheory.kwapienDecoupledSeq`,
  `PaperLib.ProbabilityTheory.kwapienFiltration`, `PaperLib.ProbabilityTheory.kwapienMasterSigma`,
  `PaperLib.ProbabilityTheory.isDecoupledSeq_kwapien`,
  `PaperLib.ProbabilityTheory.exists_isDecoupledSeq`,
  `PaperLib.ProbabilityTheory.exists_isDecoupledFinSeq`.
* `PaperLib.ProbabilityTheory.indepCopiesFiltration`,
  `PaperLib.ProbabilityTheory.indepCopiesMasterSigma`,
  `PaperLib.ProbabilityTheory.isDecoupledSeq_of_indep_copies`,
  `PaperLib.ProbabilityTheory.indepCopiesFinFiltration`,
  `PaperLib.ProbabilityTheory.indepCopiesFinMasterSigma`,
  `PaperLib.ProbabilityTheory.isDecoupledFinSeq_of_indep_copies`.
-/

public section

noncomputable section

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Infinite product of Markov kernels -/

namespace Kernel

section InfinitePiFamily
variable {α ι : Type*} {X : ι → Type*} {mα : MeasurableSpace α} [∀ i, MeasurableSpace (X i)]

private lemma measurable_infinitePi_family (η : ∀ i, Kernel α (X i))
    [∀ i, IsMarkovKernel (η i)] :
    Measurable fun a ↦ Measure.infinitePi (fun i ↦ η i a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ isPiSystem_measurableSet) (fun _ ↦ MeasurableSet.univ)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  simp_rw [Measure.infinitePi_pi _ fun i _ ↦ ht i]
  exact Finset.measurable_prod s fun i _ ↦ Kernel.measurable_coe (η i) (ht i)

/-- Arbitrary indexed product $\bigotimes_{i \in \iota} \eta_i$ of a family of Markov kernels
`η : ∀ i, Kernel α (X i)`, assigning to each `a : α` the infinite product probability measure
`Measure.infinitePi (fun i ↦ η i a)` on `Π i, X i`. -/
def infinitePiFamily (η : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (η i)] :
    Kernel α (Π i, X i) where
  toFun a := Measure.infinitePi (fun i ↦ η i a)
  measurable' := measurable_infinitePi_family η

/-- Unfolding identity for `PaperLib.ProbabilityTheory.Kernel.infinitePiFamily`. -/
theorem infinitePiFamily_def (η : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (η i)] :
    (infinitePiFamily η : α → Measure (Π i, X i)) =
      fun a ↦ Measure.infinitePi (fun i ↦ η i a) := by rfl

@[simp, grind =]
theorem infinitePiFamily_apply (η : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (η i)] (a : α) :
    infinitePiFamily η a = Measure.infinitePi (fun i ↦ η i a) := by rfl

/-- An arbitrary product of Markov kernels is a Markov kernel. -/
instance instIsMarkovKernelInfinitePiFamily (η : ∀ i, Kernel α (X i))
    [∀ i, IsMarkovKernel (η i)] : IsMarkovKernel (infinitePiFamily η) where
  isProbabilityMeasure a := by rw [infinitePiFamily_apply]; infer_instance

/-- Evaluation of `Kernel.infinitePiFamily η` on a finite measurable cylinder rectangle
`Set.pi s t` equals the finite product `∏ i ∈ s, η i a (t i)`. -/
theorem infinitePiFamily_pi (η : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (η i)] (a : α)
    {s : Finset ι} {t : ∀ i, Set (X i)} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    infinitePiFamily η a (Set.pi s t) = ∏ i ∈ s, η i a (t i) := by
  rw [infinitePiFamily_apply, Measure.infinitePi_pi _ ht]

/-- Pushing forward `Kernel.infinitePiFamily η` along evaluation at coordinate `i` recovers `η i`.
-/
@[simp]
theorem map_infinitePiFamily_eval (η : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (η i)] (i : ι) :
    (infinitePiFamily η).map (Function.eval i) = η i := by
  ext a s hs
  rw [Kernel.map_apply _ (measurable_pi_apply i) a, infinitePiFamily_apply,
    Measure.infinitePi_map_eval]

end InfinitePiFamily
end Kernel

/-- Evaluation of the composition-product measure `μ ⊗ₘ Kernel.infinitePiFamily η` on a measurable
rectangle `A ×ˢ Set.pi s t` with finite cylinder base `s : Finset ι`. -/
theorem compProd_infinitePiFamily_prod {α ι : Type*} {X : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (X i)] {μ : Measure α} [SFinite μ]
    (η : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (η i)]
    {A : Set α} {s : Finset ι} {t : ∀ i, Set (X i)} (hA : MeasurableSet A)
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    (μ ⊗ₘ Kernel.infinitePiFamily η) (A ×ˢ Set.pi s t) =
      ∫⁻ a in A, (∏ i ∈ s, η i a (t i)) ∂μ := by
  rw [Measure.compProd_apply_prod hA (MeasurableSet.pi s.countable_toSet ht)]
  exact setLIntegral_congr_fun hA fun a _ ↦ Kernel.infinitePiFamily_pi η a ht

/-! ### 2. Kwapień–Woyczyński existence of decoupled sequences -/

section Helpers

private lemma setIntegral_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : MeasurableSet t) :
    ∫ x in s, t.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real (s ∩ t) := by
  rw [setIntegral_indicator ht, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]

private lemma indicator_inter_one {α : Type*} (A B : Set α) :
    (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
      (A.indicator fun _ ↦ (1 : ℝ)) * (B.indicator fun _ ↦ (1 : ℝ)) := by
  ext x; by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

private lemma prob_measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma measurable_pi_of_eval {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[mα] fun a ↦ f a i) : Measurable[mα] f := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]; exact (hf i).comap_le

private lemma comap_pi_eq_iSup {α ι : Type*} {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)]
    (X : ∀ i, α → β i) :
    MeasurableSpace.comap (fun a i ↦ X i a) MeasurableSpace.pi =
      ⨆ i : ι, MeasurableSpace.comap (X i) (mβ i) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]; rfl

private lemma ae_eq_condExp_of_isPiSystem {α : Type*} {m m₀ : MeasurableSpace α}
    {μ : Measure[m₀] α} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {C : Set (Set α)} (hm_eq : m = MeasurableSpace.generateFrom C)
    (hC_pi : IsPiSystem C) (hC_univ : Set.univ ∈ C)
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hgm : StronglyMeasurable[m] g)
    (h_basic : ∀ s ∈ C, ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ) :
    g =ᵐ[μ] μ[f | m] := by
  have h_univ : ∫ x, g x ∂μ = ∫ x, f x ∂μ := by
    rw [← setIntegral_univ (f := g), ← setIntegral_univ (f := f)]
    exact h_basic Set.univ hC_univ
  have h_all : ∀ s, MeasurableSet[m] s → ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hm_eq hC_pi with
    | empty => simp
    | basic t ht => exact h_basic t ht
    | compl t ht iht =>
      have ht₀ : MeasurableSet t := hm t ht
      linarith [integral_add_compl ht₀ hg, integral_add_compl ht₀ hf]
    | iUnion u hu_disj hu_meas ihu =>
      have hu₀ : ∀ n, MeasurableSet (u n) := fun n ↦ hm (u n) (hu_meas n)
      rw [integral_iUnion hu₀ hu_disj hg.integrableOn,
        integral_iUnion hu₀ hu_disj hf.integrableOn]
      simp_rw [ihu]
  exact ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun _ _ _ ↦ hg.integrableOn)
    (fun s hs _ ↦ h_all s hs) hgm.aestronglyMeasurable

end Helpers

section KwapienMaps
variable {Ω E : Type*}

/-- Prefix tuple `(d 0 ω, ..., d (k - 1) ω)` of an $\mathbb{N}$-indexed sequence
`d : ℕ → Ω → E` at horizon `k : ℕ`. -/
def kwapienPrefixTuple (d : ℕ → Ω → E) (k : ℕ) (ω : Ω) : Fin k → E :=
  fun j ↦ d j.val ω

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienPrefixTuple`. -/
theorem kwapienPrefixTuple_def (d : ℕ → Ω → E) (k : ℕ) :
    kwapienPrefixTuple d k = fun ω (j : Fin k) ↦ d j.val ω := by rfl

@[simp, grind =]
theorem kwapienPrefixTuple_apply (d : ℕ → Ω → E) (k : ℕ) (ω : Ω) (j : Fin k) :
    kwapienPrefixTuple d k ω j = d j.val ω := by rfl

/-- Lifted original sequence `d̃ k (ω, y) = d k ω` on the enlarged space `Ω × (ℕ → E)`. -/
def kwapienLiftSeq (d : ℕ → Ω → E) (k : ℕ) (p : Ω × (ℕ → E)) : E :=
  d k p.1

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienLiftSeq`. -/
theorem kwapienLiftSeq_def (d : ℕ → Ω → E) :
    kwapienLiftSeq d = fun k (p : Ω × (ℕ → E)) ↦ d k p.1 := by rfl

@[simp, grind =]
theorem kwapienLiftSeq_apply (d : ℕ → Ω → E) (k : ℕ) (p : Ω × (ℕ → E)) :
    kwapienLiftSeq d k p = d k p.1 := by rfl

/-- Canonical decoupled coordinate sequence `ẽ k (ω, y) = y k` on `Ω × (ℕ → E)`. -/
def kwapienDecoupledSeq (k : ℕ) (p : Ω × (ℕ → E)) : E :=
  p.2 k

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienDecoupledSeq`. -/
theorem kwapienDecoupledSeq_def :
    (kwapienDecoupledSeq : ℕ → Ω × (ℕ → E) → E) = fun k p ↦ p.2 k := by rfl

@[simp, grind =]
theorem kwapienDecoupledSeq_apply (k : ℕ) (p : Ω × (ℕ → E)) :
    kwapienDecoupledSeq k p = p.2 k := by rfl

end KwapienMaps

section KwapienMaster
variable {Ω E : Type*} [mE : MeasurableSpace E]

/-- Master conditioning $\sigma$-algebra `σ({d̃ k : k ∈ ℕ})` on `Ω × (ℕ → E)` generated by the
lifted trajectory `p ↦ (fun k ↦ d k p.1)`. -/
@[instance_reducible]
def kwapienMasterSigma (d : ℕ → Ω → E) : MeasurableSpace (Ω × (ℕ → E)) :=
  MeasurableSpace.comap (fun p k ↦ d k p.1) inferInstance

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienMasterSigma`. -/
theorem kwapienMasterSigma_def (d : ℕ → Ω → E) :
    kwapienMasterSigma d = MeasurableSpace.comap (fun p k ↦ d k p.1) inferInstance := by rfl

/-- `kwapienMasterSigma d` coincides with `⨆ k : ℕ, MeasurableSpace.comap (kwapienLiftSeq d k) mE`.
-/
theorem kwapienMasterSigma_eq_iSup (d : ℕ → Ω → E) :
    kwapienMasterSigma d = ⨆ k : ℕ, MeasurableSpace.comap (kwapienLiftSeq d k) mE :=
  comap_pi_eq_iSup (kwapienLiftSeq d)

@[instance_reducible]
private def kwapienPrefixSigma (d : ℕ → Ω → E) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (kwapienPrefixTuple d k) inferInstance

end KwapienMaster

section KwapienMeasurable
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Measurability of `kwapienPrefixTuple d k` when every coordinate `d m` is measurable. -/
theorem measurable_kwapienPrefixTuple {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k)) (k : ℕ) :
    Measurable (kwapienPrefixTuple d k) :=
  Measurable.of_eval fun j ↦ hd j.val

/-- Measurability of `kwapienLiftSeq d k` on `Ω × (ℕ → E)` when `d k` is measurable. -/
theorem measurable_kwapienLiftSeq {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k)) (k : ℕ) :
    Measurable (kwapienLiftSeq d k) :=
  (hd k).comp measurable_fst

/-- Measurability of `kwapienDecoupledSeq k` on `Ω × (ℕ → E)`. -/
theorem measurable_kwapienDecoupledSeq (k : ℕ) :
    Measurable (kwapienDecoupledSeq k : Ω × (ℕ → E) → E) :=
  (measurable_pi_apply k).comp measurable_snd

/-- Joint natural filtration `ℱ̃ k = σ(d̃ j, ẽ j : j < k)` on `Ω × (ℕ → E)` (with `ℱ̃ 0 = ⊥`). -/
def kwapienFiltration (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k)) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → E))) where
  seq k :=
    (⨆ j : Fin k, MeasurableSpace.comap (kwapienLiftSeq d j.val) inferInstance) ⊔
      (⨆ j : Fin k, MeasurableSpace.comap (kwapienDecoupledSeq j.val) inferInstance)
  mono' _ _ hkm := sup_le_sup
    (iSup_le fun j ↦ le_iSup_of_le (j.castLE hkm) le_rfl)
    (iSup_le fun j ↦ le_iSup_of_le (j.castLE hkm) le_rfl)
  le' _ := sup_le
    (iSup_le fun j ↦ (measurable_kwapienLiftSeq hd j.val).comap_le)
    (iSup_le fun j ↦ (measurable_kwapienDecoupledSeq j.val).comap_le)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienFiltration`. -/
theorem kwapienFiltration_def (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k)) :
    (kwapienFiltration d hd : ℕ → MeasurableSpace (Ω × (ℕ → E))) = fun k ↦
      (⨆ j : Fin k, MeasurableSpace.comap (kwapienLiftSeq d j.val) inferInstance) ⊔
        (⨆ j : Fin k, MeasurableSpace.comap (kwapienDecoupledSeq j.val) inferInstance) := by rfl

theorem kwapienFiltration_apply (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k)) (k : ℕ) :
    kwapienFiltration d hd k =
      (⨆ j : Fin k, MeasurableSpace.comap (kwapienLiftSeq d j.val) inferInstance) ⊔
        (⨆ j : Fin k, MeasurableSpace.comap (kwapienDecoupledSeq j.val) inferInstance) := by rfl

@[simp, grind =]
theorem kwapienFiltration_zero (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k)) :
    kwapienFiltration d hd 0 = ⊥ := by
  simp [kwapienFiltration_apply]

/-- Stepwise `kwapienFiltration d hd (k + 1)`-measurability of `kwapienLiftSeq d k`. -/
theorem measurable_kwapienFiltration_liftSeq {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (k : ℕ) : Measurable[kwapienFiltration d hd (k + 1)] (kwapienLiftSeq d k) := by
  rw [kwapienFiltration_apply]
  exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup_of_le (Fin.last k) le_rfl))

/-- Stepwise `kwapienFiltration d hd (k + 1)`-measurability of `kwapienDecoupledSeq k`. -/
theorem measurable_kwapienFiltration_decoupledSeq {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (k : ℕ) : Measurable[kwapienFiltration d hd (k + 1)] (kwapienDecoupledSeq k) := by
  rw [kwapienFiltration_apply]
  exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup_of_le (Fin.last k) le_rfl))

/-- Inclusion `kwapienMasterSigma d ≤ m_{Ω × (ℕ → E)}` when every `d k` is measurable. -/
theorem kwapienMasterSigma_le {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k)) :
    kwapienMasterSigma d ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → E))) :=
  (Measurable.of_eval fun k ↦ measurable_kwapienLiftSeq hd k).comap_le

private lemma kwapienFiltration_eq_comap_pair (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (k : ℕ) :
    kwapienFiltration d hd k =
      MeasurableSpace.comap
        (fun p : Ω × (ℕ → E) ↦ (kwapienPrefixTuple d k p.1, fun j : Fin k ↦ p.2 j.val))
        inferInstance := by
  rw [kwapienFiltration_apply,
    show (inferInstance : MeasurableSpace ((Fin k → E) × (Fin k → E))) =
      MeasurableSpace.pi.prod MeasurableSpace.pi from rfl,
    MeasurableSpace.comap_prodMk,
    ← comap_pi_eq_iSup (fun j : Fin k ↦ kwapienLiftSeq d j.val),
    ← comap_pi_eq_iSup (fun j : Fin k ↦ kwapienDecoupledSeq j.val)]
  rfl

private lemma setIntegral_fst_compProd_infinitePiFamily {P : Measure Ω} [IsProbabilityMeasure P]
    (η : ℕ → Kernel Ω E) [∀ m, IsMarkovKernel (η m)]
    {h : Ω → ℝ≥0∞} (hh : Measurable h) (hh_lt : ∀ ω, h ω < ⊤)
    {F : Set Ω} (hF : MeasurableSet F) {s : Finset ℕ} {C : ℕ → Set E}
    (hC : ∀ m ∈ s, MeasurableSet (C m)) :
    ∫ p in F ×ˢ Set.pi s C, (h p.1).toReal ∂(P ⊗ₘ Kernel.infinitePiFamily η) =
      (∫⁻ ω in F, h ω * (∏ m ∈ s, η m ω (C m)) ∂P).toReal := by
  have hCyl : MeasurableSet (Set.pi s C) := MeasurableSet.pi s.countable_toSet hC
  rw [integral_toReal (f := fun p : Ω × (ℕ → E) ↦ h p.1) (hh.comp measurable_fst).aemeasurable
      (Eventually.of_forall fun p ↦ hh_lt p.1),
    Measure.setLIntegral_compProd (f := fun p : Ω × (ℕ → E) ↦ h p.1)
      (hh.comp measurable_fst) hF hCyl]
  congr 1
  refine setLIntegral_congr_fun hF fun ω _ ↦ ?_
  dsimp only
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Kernel.infinitePiFamily_pi η ω hC]

private lemma ae_eq_condExp_kwapienFiltration_of_rect {P' : Measure (Ω × (ℕ → E))}
    [IsProbabilityMeasure P'] {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k)) (k : ℕ)
    {f g : Ω × (ℕ → E) → ℝ} (hf : Integrable f P') (hg : Integrable g P')
    (hgm : StronglyMeasurable[kwapienFiltration d hd k] g)
    (h_rect : ∀ (U : Set (Fin k → E)), MeasurableSet U →
      ∀ (C : Fin k → Set E), (∀ j, MeasurableSet (C j)) →
        let R := (kwapienPrefixTuple d k ⁻¹' U) ×ˢ
          Set.pi (Finset.range k) (fun m ↦ if hm : m < k then C ⟨m, hm⟩ else Set.univ)
        ∫ p in R, g p ∂P' = ∫ p in R, f p ∂P') :
    g =ᵐ[P'] P'[f | kwapienFiltration d hd k] := by
  let Ψ : Ω × (ℕ → E) → (Fin k → E) × (Fin k → E) :=
    fun p ↦ (kwapienPrefixTuple d k p.1, fun j : Fin k ↦ p.2 j.val)
  let boxE : Set (Set (Fin k → E)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin k ↦ {C : Set E | MeasurableSet C}
  let S_prod : Set (Set ((Fin k → E) × (Fin k → E))) :=
    Set.image2 (· ×ˢ ·) {U : Set (Fin k → E) | MeasurableSet U} boxE
  have hS_gen : MeasurableSpace.generateFrom S_prod =
      (inferInstance : MeasurableSpace ((Fin k → E) × (Fin k → E))) :=
    generateFrom_eq_prod generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)
  let P_sys : Set (Set (Ω × (ℕ → E))) := {R | ∃ T ∈ S_prod, Ψ ⁻¹' T = R}
  have hP_gen : kwapienFiltration d hd k = MeasurableSpace.generateFrom P_sys := by
    rw [kwapienFiltration_eq_comap_pair d hd k, ← hS_gen, MeasurableSpace.comap_generateFrom]; rfl
  have hP_univ : Set.univ ∈ P_sys :=
    ⟨Set.univ ×ˢ Set.pi Set.univ (fun _ ↦ Set.univ),
      Set.mem_image2_of_mem (by simp) (Set.mem_image_of_mem _ fun _ _ ↦ MeasurableSet.univ),
      by simp⟩
  refine ae_eq_condExp_of_isPiSystem ((kwapienFiltration d hd).le k) hP_gen
    ((isPiSystem_measurableSet.prod isPiSystem_pi).comap Ψ) hP_univ hf hg hgm ?_
  rintro _ ⟨_, ⟨U, hU, _, ⟨C, hC_mem, rfl⟩, rfl⟩, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hC_mem
  have hR_eq : Ψ ⁻¹' (U ×ˢ Set.pi Set.univ C) =
      (kwapienPrefixTuple d k ⁻¹' U) ×ˢ
        Set.pi (Finset.range k) (fun m ↦ if hm : m < k then C ⟨m, hm⟩ else Set.univ) := by
    ext ⟨ω, y⟩
    simp only [Ψ, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range]
    refine and_congr_right fun _ ↦ ⟨fun hy m hm ↦ ?_, fun hy j ↦ ?_⟩
    · simp only [hm, ↓reduceDIte]; exact hy ⟨m, hm⟩
    · simpa [j.isLt] using hy j.val j.isLt
  rw [hR_eq]
  exact h_rect U hU C hC_mem

end KwapienMeasurable

section KwapienKernel
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- Step-`k` pullback Markov kernel for Kwapień–Woyczyński decoupling, obtained by pulling back the
regular conditional distribution `condDistrib (d k) (kwapienPrefixTuple d k) P` along
`kwapienPrefixTuple d k`. -/
def kwapienStepKernel (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ) : Kernel Ω E :=
  (condDistrib (d k) (kwapienPrefixTuple d k) P).comap (kwapienPrefixTuple d k)
    (measurable_kwapienPrefixTuple hd k)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienStepKernel`. -/
theorem kwapienStepKernel_def (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ) :
    kwapienStepKernel d hd P k =
      (condDistrib (d k) (kwapienPrefixTuple d k) P).comap (kwapienPrefixTuple d k)
        (measurable_kwapienPrefixTuple hd k) := by rfl

@[simp, grind =]
theorem kwapienStepKernel_apply (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ) (ω : Ω) :
    kwapienStepKernel d hd P k ω =
      condDistrib (d k) (kwapienPrefixTuple d k) P (kwapienPrefixTuple d k ω) := by rfl

/-- Each step kernel `kwapienStepKernel d hd P k` is a Markov kernel. -/
instance instIsMarkovKernelKwapienStepKernel (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ) :
    IsMarkovKernel (kwapienStepKernel d hd P k) := by
  rw [kwapienStepKernel_def]; infer_instance

/-- Enlarged probability measure `P ⊗ₘ Kernel.infinitePiFamily (kwapienStepKernel d hd P)` on
`Ω × (ℕ → E)` for the Kwapień–Woyczyński decoupling construction. -/
def kwapienEnlargedMeasure (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] : Measure (Ω × (ℕ → E)) :=
  P ⊗ₘ Kernel.infinitePiFamily (kwapienStepKernel d hd P)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.kwapienEnlargedMeasure`. -/
theorem kwapienEnlargedMeasure_def (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    kwapienEnlargedMeasure d hd P =
      P ⊗ₘ Kernel.infinitePiFamily (kwapienStepKernel d hd P) := by rfl

/-- `kwapienEnlargedMeasure d hd P` is a probability measure on `Ω × (ℕ → E)`. -/
instance instIsProbabilityMeasureKwapienEnlargedMeasure (d : ℕ → Ω → E)
    (hd : ∀ k, Measurable (d k)) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (kwapienEnlargedMeasure d hd P) := by
  rw [kwapienEnlargedMeasure_def]; infer_instance

/-- The first-coordinate projection `Prod.fst : Ω × (ℕ → E) → Ω` is measure-preserving from
`kwapienEnlargedMeasure d hd P` to `P`. -/
theorem measurePreserving_fst_kwapienEnlargedMeasure (d : ℕ → Ω → E) (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving Prod.fst (kwapienEnlargedMeasure d hd P) P := by
  refine ⟨measurable_fst, ?_⟩
  rw [kwapienEnlargedMeasure_def]
  exact Measure.fst_compProd P (Kernel.infinitePiFamily (kwapienStepKernel d hd P))

private lemma stronglyMeasurable_stepKernel_kwapienFiltration {d : ℕ → Ω → E}
    (hd : ∀ k, Measurable (d k)) (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ)
    {B : Set E} (hB : MeasurableSet B) :
    StronglyMeasurable[kwapienFiltration d hd k]
      (fun p : Ω × (ℕ → E) ↦ (kwapienStepKernel d hd P k p.1).real B) := by
  have h_kern : Measurable fun u : Fin k → E ↦
      (condDistrib (d k) (kwapienPrefixTuple d k) P u).real B :=
    (Kernel.measurable_coe _ hB).ennreal_toReal
  have h_pref : Measurable[kwapienFiltration d hd k]
      (fun p : Ω × (ℕ → E) ↦ kwapienPrefixTuple d k p.1) := by
    refine measurable_pi_of_eval fun j : Fin k ↦ ?_
    rw [kwapienFiltration_apply]
    exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup_of_le j le_rfl))
  exact (h_kern.comp h_pref).stronglyMeasurable

private lemma condProb_biInter_kwapienMasterSigma {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ℕ) {B : ℕ → Set E}
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    (kwapienEnlargedMeasure d hd P)⟦⋂ i ∈ s, kwapienDecoupledSeq i ⁻¹' B i |
        kwapienMasterSigma d⟧ =ᵐ[kwapienEnlargedMeasure d hd P]
      fun p ↦ ∏ i ∈ s, (kwapienStepKernel d hd P i p.1).real (B i) := by
  let η := kwapienStepKernel d hd P
  let P' := kwapienEnlargedMeasure d hd P
  have hm𝒢 : kwapienMasterSigma d ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → E))) :=
    kwapienMasterSigma_le hd
  let g : Ω × (ℕ → E) → ℝ := fun p ↦ ∏ i ∈ s, (η i p.1).real (B i)
  have hg_meas : ∀ i ∈ s, Measurable[kwapienMasterSigma d]
      (fun p : Ω × (ℕ → E) ↦ (η i p.1).real (B i)) := by
    intro i hi
    have h_kern : Measurable fun u : Fin i → E ↦
        (condDistrib (d i) (kwapienPrefixTuple d i) P u).real (B i) :=
      (Kernel.measurable_coe _ (hB i hi)).ennreal_toReal
    have h_proj : Measurable[kwapienMasterSigma d]
        (fun p : Ω × (ℕ → E) ↦ kwapienPrefixTuple d i p.1) := by
      have heq : (fun p : Ω × (ℕ → E) ↦ kwapienPrefixTuple d i p.1) =
          (fun (f : ℕ → E) (j : Fin i) ↦ f j.val) ∘ (fun p k ↦ d k p.1) := rfl
      rw [heq, kwapienMasterSigma_def]
      exact (Measurable.of_eval fun j : Fin i ↦ measurable_pi_apply j.val).comp
        (Measurable.of_comap_le le_rfl)
    exact h_kern.comp h_proj
  have hg_sm : StronglyMeasurable[kwapienMasterSigma d] g :=
    (Finset.measurable_prod s hg_meas).stronglyMeasurable
  have hg_int : Integrable g P' := Integrable.of_bound (hg_sm.mono hm𝒢).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      simp only [g, measureReal_def, ← ENNReal.toReal_prod]
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (Finset.prod_le_one fun _ _ ↦ prob_le_one))
  have hEv : MeasurableSet (⋂ i ∈ s, (kwapienDecoupledSeq i : Ω × (ℕ → E) → E) ⁻¹' B i) :=
    Finset.measurableSet_biInter s fun i hi ↦ measurable_kwapienDecoupledSeq i (hB i hi)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm𝒢 ((integrable_const (1 : ℝ)).indicator hEv)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun G hG _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  obtain ⟨S, hS, rfl⟩ := hG
  let F : Set Ω := (fun ω k ↦ d k ω) ⁻¹' S
  have hF : MeasurableSet F := (Measurable.of_eval hd) hS
  have hG_rect : ((fun p : Ω × (ℕ → E) ↦ fun k ↦ d k p.1) ⁻¹' S) =
      F ×ˢ Set.pi (∅ : Finset ℕ) (fun _ ↦ Set.univ) := by ext ⟨ω, y⟩; simp [F]
  have hInter_rect : ((fun p : Ω × (ℕ → E) ↦ fun k ↦ d k p.1) ⁻¹' S) ∩
      (⋂ i ∈ s, kwapienDecoupledSeq i ⁻¹' B i) = F ×ˢ Set.pi s B := by
    ext ⟨ω, y⟩; simp [F, kwapienDecoupledSeq]
  let h : Ω → ℝ≥0∞ := fun ω ↦ ∏ i ∈ s, η i ω (B i)
  have hh_meas : Measurable h :=
    Finset.measurable_prod s fun i hi ↦ Kernel.measurable_coe (η i) (hB i hi)
  have hh_lt : ∀ ω, h ω < ⊤ := fun _ ↦
    (Finset.prod_le_one fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top
  calc ∫ p in (fun p : Ω × (ℕ → E) ↦ fun k ↦ d k p.1) ⁻¹' S, g p ∂P'
    _ = ∫ p in F ×ˢ Set.pi (∅ : Finset ℕ) (fun _ ↦ Set.univ), (h p.1).toReal ∂P' := by
      simp_rw [hG_rect, show ∀ p : Ω × (ℕ → E), g p = (h p.1).toReal from fun _ ↦ by
        simp only [g, h, measureReal_def, ENNReal.toReal_prod]]
    _ = (∫⁻ ω in F, h ω * (∏ m ∈ (∅ : Finset ℕ), η m ω Set.univ) ∂P).toReal :=
      setIntegral_fst_compProd_infinitePiFamily η hh_meas hh_lt hF (by simp)
    _ = (∫⁻ ω in F, ∏ i ∈ s, η i ω (B i) ∂P).toReal := by simp [h]
    _ = (P' (F ×ˢ Set.pi s B)).toReal := by
      rw [show P' = P ⊗ₘ Kernel.infinitePiFamily η from rfl,
        compProd_infinitePiFamily_prod η hF hB]
    _ = ∫ p in (fun p : Ω × (ℕ → E) ↦ fun k ↦ d k p.1) ⁻¹' S,
        (⋂ i ∈ s, kwapienDecoupledSeq i ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) p ∂P' := by
      rw [setIntegral_indicator_one hEv, hInter_rect, measureReal_def]

private lemma condProb_kwapienFiltration_decoupled {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) {B : Set E} (hB : MeasurableSet B) :
    (kwapienEnlargedMeasure d hd P)⟦kwapienDecoupledSeq k ⁻¹' B | kwapienFiltration d hd k⟧
      =ᵐ[kwapienEnlargedMeasure d hd P] fun p ↦ (kwapienStepKernel d hd P k p.1).real B := by
  let η := kwapienStepKernel d hd P
  let P' := kwapienEnlargedMeasure d hd P
  have hg_sm := stronglyMeasurable_stepKernel_kwapienFiltration hd P k hB
  have hg_int : Integrable (fun p : Ω × (ℕ → E) ↦ (η k p.1).real B) P' :=
    Integrable.of_bound (hg_sm.mono ((kwapienFiltration d hd).le k)).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_measureReal_le_one (η k p.1) B)
  have hEv : MeasurableSet ((kwapienDecoupledSeq k : Ω × (ℕ → E) → E) ⁻¹' B) :=
    measurable_kwapienDecoupledSeq k hB
  refine (ae_eq_condExp_kwapienFiltration_of_rect hd k
    ((integrable_const (1 : ℝ)).indicator hEv) hg_int hg_sm fun U hU C hC ↦ ?_).symm
  let F : Set Ω := kwapienPrefixTuple d k ⁻¹' U
  have hF : MeasurableSet F := (measurable_kwapienPrefixTuple hd k) hU
  let C' : ℕ → Set E := fun m ↦ if hm : m < k then C ⟨m, hm⟩ else B
  let C₀ : ℕ → Set E := fun m ↦ if hm : m < k then C ⟨m, hm⟩ else Set.univ
  have hpi_eq : Set.pi (Finset.range k) C₀ = Set.pi (Finset.range k) C' :=
    Set.pi_congr rfl fun m hm ↦ by simp [C₀, C', Finset.mem_range.mp hm]
  have hC'_range : ∀ m ∈ Finset.range k, MeasurableSet (C' m) := fun m hm ↦ by
    simp only [C', Finset.mem_range.mp hm, ↓reduceDIte]; exact hC _
  let s_ins : Finset ℕ := insert k (Finset.range k)
  have hC'_ins : ∀ m ∈ s_ins, MeasurableSet (C' m) := fun m hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp [C', hB]
    · exact hC'_range m hm'
  have hR_inter : (F ×ˢ Set.pi (Finset.range k) C₀) ∩ kwapienDecoupledSeq k ⁻¹' B =
      F ×ˢ Set.pi (s_ins : Set ℕ) C' := by
    rw [hpi_eq]; ext ⟨ω, y⟩
    simp only [s_ins, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_range, kwapienDecoupledSeq_apply, Set.mem_preimage]
    refine ⟨fun ⟨⟨hω, hy⟩, hyk⟩ ↦ ⟨hω, fun m hm ↦ ?_⟩,
      fun ⟨hω, hy⟩ ↦ ⟨⟨hω, fun m hm ↦ hy m (Or.inr hm)⟩, by simpa [C'] using hy k (Or.inl rfl)⟩⟩
    rcases hm with rfl | hm'
    · simpa [C'] using hyk
    · exact hy m hm'
  dsimp only
  calc ∫ p in F ×ˢ Set.pi (Finset.range k) C₀, (η k p.1).real B ∂P'
    _ = ∫ p in F ×ˢ Set.pi (Finset.range k) C', (η k p.1 B).toReal ∂P' := by rw [hpi_eq]; rfl
    _ = (∫⁻ ω in F, η k ω B * (∏ m ∈ Finset.range k, η m ω (C' m)) ∂P).toReal :=
      setIntegral_fst_compProd_infinitePiFamily η (Kernel.measurable_coe (η k) hB)
        (fun ω ↦ measure_lt_top (η k ω) B) hF hC'_range
    _ = (∫⁻ ω in F, ∏ m ∈ s_ins, η m ω (C' m) ∂P).toReal := by
      congr 1; refine setLIntegral_congr_fun hF fun ω _ ↦ ?_
      rw [show s_ins = insert k (Finset.range k) from rfl,
        Finset.prod_insert (by simp : k ∉ Finset.range k)]
      simp [C']
    _ = (P' (F ×ˢ Set.pi (s_ins : Set ℕ) C')).toReal := by
      rw [show P' = P ⊗ₘ Kernel.infinitePiFamily η from rfl,
        compProd_infinitePiFamily_prod η hF hC'_ins]
    _ = ∫ p in F ×ˢ Set.pi (Finset.range k) C₀,
        (kwapienDecoupledSeq k ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) p ∂P' := by
      rw [setIntegral_indicator_one hEv, hR_inter, measureReal_def]

private lemma integral_mul_kwapienStepKernel_eq {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) {B : Set E} (hB : MeasurableSet B)
    {W : Ω → ℝ} (hW_sm : StronglyMeasurable[kwapienPrefixSigma d k] W)
    (hW_bdd : ∀ ω, ‖W ω‖ ≤ 1) :
    ∫ ω, W ω * (kwapienStepKernel d hd P k ω).real B ∂P =
      ∫ ω, W ω * (d k ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
  have hm_pref : kwapienPrefixSigma d k ≤ ‹MeasurableSpace Ω› :=
    (measurable_kwapienPrefixTuple hd k).comap_le
  let indB : Ω → ℝ := (d k ⁻¹' B).indicator fun _ ↦ (1 : ℝ)
  have hindB_int : Integrable indB P := (integrable_const (1 : ℝ)).indicator (hd k hB)
  have hWindB_int : Integrable (W * indB) P :=
    Integrable.of_bound
      ((hW_sm.mono hm_pref).aestronglyMeasurable.mul hindB_int.aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, norm_mul]
        have hind_le : ‖indB ω‖ ≤ 1 := by by_cases hω : ω ∈ d k ⁻¹' B <;> simp [indB, hω]
        nlinarith [hW_bdd ω, hind_le, norm_nonneg (W ω), norm_nonneg (indB ω)])
  have hcd_ae : (fun ω ↦ (kwapienStepKernel d hd P k ω).real B) =ᵐ[P]
      P[indB | kwapienPrefixSigma d k] := by
    simp_rw [kwapienStepKernel_apply]
    exact condDistrib_ae_eq_condExp (measurable_kwapienPrefixTuple hd k) (hd k) hB
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := kwapienPrefixSigma d k) hW_sm hWindB_int hindB_int
  exact (integral_congr_ae (hcd_ae.mono fun ω hω ↦ congrArg (W ω * ·) hω)).trans
    ((integral_congr_ae hpull.symm).trans (integral_condExp hm_pref))

private lemma condProb_kwapienFiltration_lift {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) {B : Set E} (hB : MeasurableSet B) :
    (kwapienEnlargedMeasure d hd P)⟦kwapienLiftSeq d k ⁻¹' B | kwapienFiltration d hd k⟧
      =ᵐ[kwapienEnlargedMeasure d hd P] fun p ↦ (kwapienStepKernel d hd P k p.1).real B := by
  let η := kwapienStepKernel d hd P
  let P' := kwapienEnlargedMeasure d hd P
  have hg_sm := stronglyMeasurable_stepKernel_kwapienFiltration hd P k hB
  have hg_int : Integrable (fun p : Ω × (ℕ → E) ↦ (η k p.1).real B) P' :=
    Integrable.of_bound (hg_sm.mono ((kwapienFiltration d hd).le k)).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact prob_measureReal_le_one (η k p.1) B)
  have hEv : MeasurableSet ((kwapienLiftSeq d k : Ω × (ℕ → E) → E) ⁻¹' B) :=
    measurable_kwapienLiftSeq hd k hB
  refine (ae_eq_condExp_kwapienFiltration_of_rect hd k
    ((integrable_const (1 : ℝ)).indicator hEv) hg_int hg_sm fun U hU C hC ↦ ?_).symm
  let F : Set Ω := kwapienPrefixTuple d k ⁻¹' U
  have hF_mpref : MeasurableSet[kwapienPrefixSigma d k] F := ⟨U, hU, rfl⟩
  have hF : MeasurableSet F := (measurable_kwapienPrefixTuple hd k) hU
  let C₀ : ℕ → Set E := fun m ↦ if hm : m < k then C ⟨m, hm⟩ else Set.univ
  have hC₀_range : ∀ m ∈ Finset.range k, MeasurableSet (C₀ m) := fun m hm ↦ by
    simp only [C₀, Finset.mem_range.mp hm, ↓reduceDIte]; exact hC _
  have hR_inter : (F ×ˢ Set.pi (Finset.range k) C₀) ∩ kwapienLiftSeq d k ⁻¹' B =
      (F ∩ d k ⁻¹' B) ×ˢ Set.pi (Finset.range k) C₀ := by
    ext ⟨ω, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, kwapienLiftSeq_apply, Set.mem_preimage]
    tauto
  let W : Ω → ℝ := F.indicator fun ω ↦ ∏ m ∈ Finset.range k, (η m ω).real (C₀ m)
  have hW_mpref : Measurable[kwapienPrefixSigma d k] W := by
    refine (Finset.measurable_prod (Finset.range k) fun m hm ↦ ?_).indicator hF_mpref
    have hmk : m < k := Finset.mem_range.mp hm
    have h_kern : Measurable fun v : Fin m → E ↦
        (condDistrib (d m) (kwapienPrefixTuple d m) P v).real (C₀ m) :=
      (Kernel.measurable_coe _ (hC₀_range m hm)).ennreal_toReal
    have h_proj : Measurable[kwapienPrefixSigma d k] (kwapienPrefixTuple d m) := by
      have heq : kwapienPrefixTuple d m =
          (fun (u : Fin k → E) (i : Fin m) ↦ u (i.castLT (lt_trans i.isLt hmk))) ∘
            kwapienPrefixTuple d k := rfl
      rw [heq]
      exact (Measurable.of_eval fun i : Fin m ↦
        measurable_pi_apply (i.castLT (lt_trans i.isLt hmk))).comp (Measurable.of_comap_le le_rfl)
    exact h_kern.comp h_proj
  have hW_bdd : ∀ ω, ‖W ω‖ ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ F
    · simp only [W, Set.indicator_of_mem hω, measureReal_def, ← ENNReal.toReal_prod]
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (Finset.prod_le_one fun _ _ ↦ prob_le_one)
    · simp [W, hω]
  let indB : Ω → ℝ := (d k ⁻¹' B).indicator fun _ ↦ (1 : ℝ)
  have h_int_eq : ∫ ω, W ω * (η k ω).real B ∂P = ∫ ω, W ω * indB ω ∂P :=
    integral_mul_kwapienStepKernel_eq hd P k hB hW_mpref.stronglyMeasurable hW_bdd
  have hprod_meas : Measurable fun ω ↦ ∏ m ∈ Finset.range k, η m ω (C₀ m) :=
    Finset.measurable_prod (Finset.range k) fun m hm ↦
      Kernel.measurable_coe (η m) (hC₀_range m hm)
  have hh_meas : Measurable fun ω ↦ η k ω B := Kernel.measurable_coe (η k) hB
  dsimp only
  have hLHS_eq : ∫ p in F ×ˢ Set.pi (Finset.range k) C₀, (η k p.1).real B ∂P' =
      ∫ ω, W ω * (η k ω).real B ∂P := by
    change ∫ p in F ×ˢ Set.pi (Finset.range k) C₀,
      (η k p.1 B).toReal ∂(P ⊗ₘ Kernel.infinitePiFamily η) = _
    rw [setIntegral_fst_compProd_infinitePiFamily η hh_meas
      (fun ω ↦ measure_lt_top (η k ω) B) hF hC₀_range]
    have h_lt : ∀ ω, η k ω B * (∏ m ∈ Finset.range k, η m ω (C₀ m)) < ⊤ := fun _ ↦
      (mul_le_one' prob_le_one (Finset.prod_le_one fun _ _ ↦ prob_le_one)).trans_lt
        ENNReal.one_lt_top
    rw [← integral_toReal (f := fun ω ↦ η k ω B * ∏ m ∈ Finset.range k, η m ω (C₀ m))
        (hh_meas.mul hprod_meas).aemeasurable (Eventually.of_forall h_lt),
      ← integral_indicator hF]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ F <;>
      simp [W, hω, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_prod, mul_comm]
  have hRHS_eq : ∫ ω, W ω * indB ω ∂P =
      ∫ p in F ×ˢ Set.pi (Finset.range k) C₀,
        (kwapienLiftSeq d k ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) p ∂P' := by
    rw [setIntegral_indicator_one hEv, hR_inter, measureReal_def,
      show P' = P ⊗ₘ Kernel.infinitePiFamily η from rfl,
      compProd_infinitePiFamily_prod η (hF.inter (hd k hB)) hC₀_range]
    have h_lt : ∀ ω, ∏ m ∈ Finset.range k, η m ω (C₀ m) < ⊤ := fun _ ↦
      (Finset.prod_le_one fun _ _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top
    rw [← integral_toReal hprod_meas.aemeasurable (Eventually.of_forall h_lt),
      ← integral_indicator (hF.inter (hd k hB))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωF : ω ∈ F <;> by_cases hωB : ω ∈ d k ⁻¹' B <;>
      simp [W, indB, hωF, hωB, measureReal_def, ENNReal.toReal_prod]
  exact hLHS_eq.trans (h_int_eq.trans hRHS_eq)

/-- **Kwapień–Woyczyński decoupling theorem** (explicit construction): for any probability space
`(Ω, P)` and any sequence `d : ℕ → Ω → E` of measurable random variables valued in a nonempty
standard Borel space `E`, `kwapienDecoupledSeq` is a decoupled version of `kwapienLiftSeq d` with
respect to `kwapienFiltration d hd` and `kwapienMasterSigma d` under
`kwapienEnlargedMeasure d hd P`. -/
theorem isDecoupledSeq_kwapien {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsDecoupledSeq (kwapienFiltration d hd) (kwapienMasterSigma d)
      (kwapienLiftSeq d) kwapienDecoupledSeq (kwapienEnlargedMeasure d hd P) := by
  let P' := kwapienEnlargedMeasure d hd P
  have hsingle_master : ∀ (k : ℕ) {B : Set E}, MeasurableSet B →
      P'⟦kwapienDecoupledSeq k ⁻¹' B | kwapienMasterSigma d⟧ =ᵐ[P']
        fun p ↦ (kwapienStepKernel d hd P k p.1).real B := fun k {B} hB ↦ by
    simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] using
      condProb_biInter_kwapienMasterSigma hd P {k} (B := fun _ ↦ B) (fun _ _ ↦ hB)
  rw [isDecoupledSeq_def, isTangentSeq_def, isCondIndepSeq_def]
  refine ⟨⟨measurable_kwapienFiltration_liftSeq hd,
      measurable_kwapienFiltration_decoupledSeq hd, fun k ↦ ?_⟩,
    ⟨kwapienMasterSigma_le hd, measurable_kwapienFiltration_decoupledSeq hd, ?_, fun k ↦ ?_⟩⟩
  · rw [condIdentDistrib_def]
    exact ⟨(measurable_kwapienLiftSeq hd k).aemeasurable,
      (measurable_kwapienDecoupledSeq k).aemeasurable, fun B hB ↦
        (condProb_kwapienFiltration_lift hd P k hB).trans
          (condProb_kwapienFiltration_decoupled hd P k hB).symm⟩
  · rw [isCondIndepFunFamily_def]
    refine ⟨fun k ↦ (measurable_kwapienDecoupledSeq k).aemeasurable, fun s B hB ↦ ?_⟩
    have hprod_ae : (fun p : Ω × (ℕ → E) ↦ ∏ i ∈ s, (kwapienStepKernel d hd P i p.1).real (B i))
        =ᵐ[P'] ∏ i ∈ s, P'⟦kwapienDecoupledSeq i ⁻¹' B i | kwapienMasterSigma d⟧ := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i hi ↦
        (hsingle_master i (hB i hi)).symm] with _ hp
      simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hp
    exact (condProb_biInter_kwapienMasterSigma hd P s hB).trans hprod_ae
  · rw [condIdentDistrib_def]
    exact ⟨(measurable_kwapienDecoupledSeq k).aemeasurable,
      (measurable_kwapienDecoupledSeq k).aemeasurable, fun B hB ↦
        (condProb_kwapienFiltration_decoupled hd P k hB).trans (hsingle_master k hB).symm⟩

end KwapienKernel

section KwapienExistential

/-- **Kwapień–Woyczyński existence theorem** (infinite horizon): for any probability space
`(Ω, P)` and any sequence `d : ℕ → Ω → E` of measurable random variables into a nonempty standard
Borel space `E`, there exist an enlarged probability space `(Ω', mΩ', P')`, a measure-preserving
projection `π : Ω' → Ω`, measurable random variables `e' : ℕ → Ω' → E`, and the joint natural
filtration `ℱ'` generated by `(d j ∘ π, e' j : j < k)` such that `e'` is a decoupled version of
`fun k ω' ↦ d k (π ω')` with respect to `ℱ'` and the master $\sigma$-algebra
`σ({d k ∘ π : k ∈ ℕ})`. -/
theorem exists_isDecoupledSeq.{u, v} {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ → Ω → E} (hd : ∀ k, Measurable (d k)) :
    ∃ (Ω' : Type (max u v)) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
      (_ : IsProbabilityMeasure P') (π : Ω' → Ω) (e' : ℕ → Ω' → E) (ℱ' : Filtration ℕ mΩ'),
      MeasurePreserving π P' P ∧
      (∀ k, Measurable (e' k)) ∧
      (∀ k, ℱ' k =
        (⨆ j : Fin k, MeasurableSpace.comap (fun ω' ↦ d j.val (π ω')) inferInstance) ⊔
          (⨆ j : Fin k, MeasurableSpace.comap (e' j.val) inferInstance)) ∧
      IsDecoupledSeq ℱ' (MeasurableSpace.comap (fun ω' k ↦ d k (π ω')) inferInstance)
        (fun k ω' ↦ d k (π ω')) e' P' :=
  ⟨Ω × (ℕ → E), inferInstance, kwapienEnlargedMeasure d hd P, inferInstance, Prod.fst,
    kwapienDecoupledSeq, kwapienFiltration d hd,
    measurePreserving_fst_kwapienEnlargedMeasure d hd P,
    measurable_kwapienDecoupledSeq, fun k ↦ kwapienFiltration_apply d hd k,
    isDecoupledSeq_kwapien hd P⟩

/-- **Kwapień–Woyczyński existence theorem** (finite horizon): for any probability space `(Ω, P)`,
`n : ℕ`, and measurable random variables `d : Fin n → Ω → E` into a nonempty standard Borel space
`E`, there exist an enlarged probability space `(Ω', mΩ', P')`, a measure-preserving projection
`π : Ω' → Ω`, measurable random variables `e' : Fin n → Ω' → E`, and the joint natural filtration
`ℱ'` generated by `(d i ∘ π, e' i : i < k)` such that `e'` is a decoupled version of
`fun i ω' ↦ d i (π ω')` with respect to `ℱ'` and the master $\sigma$-algebra
`σ({d i ∘ π : i ∈ Fin n})`. -/
theorem exists_isDecoupledFinSeq.{u, v} {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {d : Fin n → Ω → E} (hd : ∀ i : Fin n, Measurable (d i)) :
    ∃ (Ω' : Type (max u v)) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
      (_ : IsProbabilityMeasure P') (π : Ω' → Ω) (e' : Fin n → Ω' → E) (ℱ' : Filtration ℕ mΩ'),
      MeasurePreserving π P' P ∧
      (∀ i : Fin n, Measurable (e' i)) ∧
      (∀ k : ℕ, ℱ' k =
        (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (fun ω' ↦ d i (π ω')) inferInstance) ⊔
          (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (e' i) inferInstance)) ∧
      IsDecoupledFinSeq ℱ' (MeasurableSpace.comap (fun ω' (i : Fin n) ↦ d i (π ω')) inferInstance)
        (fun i ω' ↦ d i (π ω')) e' P' := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  let d_ext : ℕ → Ω → E := fun k ω ↦ if hk : k < n then d ⟨k, hk⟩ ω else x₀
  have hd_ext : ∀ k, Measurable (d_ext k) := fun k ↦ by
    by_cases hk : k < n
    · simpa [d_ext, hk] using hd ⟨k, hk⟩
    · simp [d_ext, hk]
  let ℱ₀ := kwapienFiltration d_ext hd_ext
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → E))) :=
    { seq := fun k ↦ ℱ₀ (min k n)
      mono' := fun _ _ hkm ↦ ℱ₀.mono (min_le_min_right n hkm)
      le' := fun k ↦ ℱ₀.le (min k n) }
  have hℱ'_eq : ∀ k : ℕ, ℱ' k =
      (⨆ (i : Fin n) (_ : i.val < k),
        MeasurableSpace.comap (fun p : Ω × (ℕ → E) ↦ d i p.1) inferInstance) ⊔
      (⨆ (i : Fin n) (_ : i.val < k),
        MeasurableSpace.comap (kwapienDecoupledSeq i.val : Ω × (ℕ → E) → E) inferInstance) := by
    intro k; change ℱ₀ (min k n) = _; rw [kwapienFiltration_apply]; congr 1
    · refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
      · have hj_lt_n : j.val < n := lt_of_lt_of_le j.isLt (min_le_right k n)
        have hd_eq : kwapienLiftSeq d_ext j.val = fun p : Ω × (ℕ → E) ↦ d ⟨j.val, hj_lt_n⟩ p.1 := by
          ext p; simp [kwapienLiftSeq, d_ext, hj_lt_n]
        rw [hd_eq]
        exact le_iSup₂_of_le ⟨j.val, hj_lt_n⟩ (lt_of_lt_of_le j.isLt (min_le_left k n)) le_rfl
      · have hd_eq : (fun p : Ω × (ℕ → E) ↦ d i p.1) = kwapienLiftSeq d_ext i.val := by
          ext p; simp [kwapienLiftSeq, d_ext, i.isLt]
        rw [hd_eq]; exact le_iSup_of_le ⟨i.val, lt_min hi i.isLt⟩ le_rfl
    · refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
      · exact le_iSup₂_of_le ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right k n)⟩
          (lt_of_lt_of_le j.isLt (min_le_left k n)) le_rfl
      · exact le_iSup_of_le ⟨i.val, lt_min hi i.isLt⟩ le_rfl
  have hMaster_eq : kwapienMasterSigma d_ext =
      MeasurableSpace.comap (fun (p : Ω × (ℕ → E)) (i : Fin n) ↦ d i p.1) inferInstance := by
    refine le_antisymm ?_ ?_
    · have h_comp : (fun (p : Ω × (ℕ → E)) (k : ℕ) ↦ d_ext k p.1) =
          (fun (g : Fin n → E) (k : ℕ) ↦ if hk : k < n then g ⟨k, hk⟩ else x₀) ∘
            (fun (p : Ω × (ℕ → E)) (i : Fin n) ↦ d i p.1) := by ext p k; simp [d_ext]
      rw [kwapienMasterSigma_def, h_comp, ← MeasurableSpace.comap_comp]
      refine MeasurableSpace.comap_mono (Measurable.comap_le (Measurable.of_eval fun k ↦ ?_))
      split_ifs with hk
      · exact measurable_pi_apply (⟨k, hk⟩ : Fin n)
      · exact measurable_const
    · have h_comp : (fun (p : Ω × (ℕ → E)) (i : Fin n) ↦ d i p.1) =
          (fun (f : ℕ → E) (i : Fin n) ↦ f i.val) ∘
            (fun (p : Ω × (ℕ → E)) (k : ℕ) ↦ d_ext k p.1) := by ext p i; simp [d_ext, i.isLt]
      rw [kwapienMasterSigma_def, h_comp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val).comap_le
  have hdec_fin := (isDecoupledSeq_kwapien hd_ext P).toFinSeq n
  have hd_fin_eq : (fun (i : Fin n) (p : Ω × (ℕ → E)) ↦ kwapienLiftSeq d_ext i.val p) =
      fun (i : Fin n) (p : Ω × (ℕ → E)) ↦ d i p.1 := by
    ext i p; simp [kwapienLiftSeq, d_ext, i.isLt]
  rw [hMaster_eq, hd_fin_eq] at hdec_fin
  have hℱ_val : ∀ i : Fin n, ℱ' i.val = ℱ₀ i.val := fun i ↦
    congrArg ℱ₀ (Nat.min_eq_left (le_of_lt i.isLt))
  have hℱ_succ : ∀ i : Fin n, ℱ' (i.val + 1) = ℱ₀ (i.val + 1) := fun i ↦
    congrArg ℱ₀ (Nat.min_eq_left (Nat.succ_le_of_lt i.isLt))
  refine ⟨Ω × (ℕ → E), inferInstance, kwapienEnlargedMeasure d_ext hd_ext P, inferInstance,
    Prod.fst, fun i ↦ kwapienDecoupledSeq i.val, ℱ',
    measurePreserving_fst_kwapienEnlargedMeasure d_ext hd_ext P,
    fun i ↦ measurable_kwapienDecoupledSeq i.val, hℱ'_eq, ?_⟩
  rw [isDecoupledFinSeq_def, isTangentFinSeq_def, isCondIndepFinSeq_def]
  exact ⟨⟨fun i ↦ hℱ_succ i ▸ hdec_fin.measurable_left i,
      fun i ↦ hℱ_succ i ▸ hdec_fin.measurable_right i,
      fun i ↦ hℱ_val i ▸ hdec_fin.condIdentDistrib i⟩,
    ⟨hdec_fin.le, fun i ↦ hℱ_succ i ▸ hdec_fin.measurable_right i,
      hdec_fin.isCondIndepFunFamily,
      fun i ↦ hℱ_val i ▸ hdec_fin.condIdentDistrib_filtration_master i⟩⟩

end KwapienExistential

/-! ### 3. Decoupling via independent copies and prefix functionals -/

section IndepCopiesAux

@[instance_reducible]
private def familyMasterSigma {Ω ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i, Ω → α i) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω j ↦ X j ω) inferInstance

@[instance_reducible]
private def pairCoordSigma {Ω ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (X X_tilde : ∀ i, Ω → α i) (p : Bool × ι) : MeasurableSpace Ω :=
  MeasurableSpace.comap (if p.1 then X_tilde p.2 else X p.2) inferInstance

@[instance_reducible]
private def stepAugSigma {Ω ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (X X_tilde : ∀ i, Ω → α i) (s : Finset ι) : MeasurableSpace Ω :=
  familyMasterSigma X ⊔ ⨆ i ∈ s, MeasurableSpace.comap (X_tilde i) inferInstance

private lemma indep_of_le_pairCoordSigma {Ω ι : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {X X_tilde : ∀ i, Ω → α i} (hX : ∀ i, Measurable (X i))
    (hX_tilde : ∀ i, Measurable (X_tilde i))
    (h_indep : iIndepFun (fun p : Bool × ι ↦ if p.1 then X_tilde p.2 else X p.2) P)
    {S : Set (Bool × ι)} (hm : m ≤ ⨆ p ∈ S, pairCoordSigma X X_tilde p)
    (b : Bool) (i : ι) (hnot : (b, i) ∉ S) :
    Indep m (MeasurableSpace.comap (if b then X_tilde i else X i) inferInstance) P := by
  have hmW_le : ∀ p, pairCoordSigma X X_tilde p ≤ mΩ := fun ⟨b', j⟩ ↦ by
    cases b'
    · exact (hX j).comap_le
    · exact (hX_tilde j).comap_le
  have h0 := indep_iSup_of_disjoint hmW_le h_indep (Set.disjoint_singleton_right.mpr hnot)
  rw [iSup_singleton] at h0
  exact indep_of_indep_of_le h0 hm le_rfl

private lemma condProb_comp_indep_eq {Ω U_type A E : Type*} {m𝓗 mΩ : MeasurableSpace Ω}
    [MeasurableSpace U_type] [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hm𝓗 : m𝓗 ≤ mΩ)
    {U : Ω → U_type} (hU : Measurable[m𝓗] U) {Y : Ω → A} (hY : Measurable Y)
    (hIndep : Indep m𝓗 (MeasurableSpace.comap Y inferInstance) P)
    {Φ : U_type × A → E} (hΦ : Measurable Φ) {B : Set E} (hB : MeasurableSet B) :
    P⟦(fun ω ↦ Φ (U ω, Y ω)) ⁻¹' B | m𝓗⟧ =ᵐ[P]
      fun ω ↦ ((P.map Y) (Prod.mk (U ω) ⁻¹' (Φ ⁻¹' B))).toReal := by
  have hU₀ : Measurable U := hU.mono hm𝓗 le_rfl
  let ν : Measure A := P.map Y
  have hν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let M : Set (U_type × A) := Φ ⁻¹' B
  have hM : MeasurableSet M := hΦ hB
  let ψ : U_type → ℝ≥0∞ := fun u ↦ ν (Prod.mk u ⁻¹' M)
  have hψ : Measurable ψ := measurable_measure_prodMk_left hM
  let Z : Ω → ℝ := fun ω ↦ (ψ (U ω)).toReal
  have hZ_sm : StronglyMeasurable[m𝓗] Z := (hψ.ennreal_toReal.comp hU).stronglyMeasurable
  have hZ_int : Integrable Z P := Integrable.of_bound (hZ_sm.mono hm𝓗).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hEv : MeasurableSet ((fun ω ↦ Φ (U ω, Y ω)) ⁻¹' B) := (hΦ.comp (hU₀.prodMk hY)) hB
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm𝓗 ((integrable_const (1 : ℝ)).indicator hEv)
    (fun _ _ _ ↦ hZ_int.integrableOn) (fun H hH _ ↦ ?_) hZ_sm.aestronglyMeasurable).symm
  let P_H : Measure Ω := P.restrict H
  have hmap_eq : P_H.map (fun ω ↦ (U ω, Y ω)) = (P_H.map U).prod ν := by
    have hIndep' := hIndep; rw [Indep_iff] at hIndep'
    refine (Measure.prod_eq fun D C hD hC ↦ ?_).symm
    rw [Measure.map_apply (hU₀.prodMk hY) (hD.prod hC),
      Measure.map_apply hU₀ hD, Measure.map_apply hY hC, Measure.restrict_apply (hU₀ hD),
      show (fun ω ↦ (U ω, Y ω)) ⁻¹' (D ×ˢ C) = U ⁻¹' D ∩ Y ⁻¹' C from rfl,
      Measure.restrict_apply ((hU₀ hD).inter (hY hC)),
      show (U ⁻¹' D ∩ Y ⁻¹' C) ∩ H = (U ⁻¹' D ∩ H) ∩ Y ⁻¹' C by ext; simp [and_assoc, and_comm],
      hIndep' (U ⁻¹' D ∩ H) (Y ⁻¹' C) ((hU hD).inter hH) ⟨C, hC, rfl⟩]
  have h_eval : P_H ((fun ω ↦ Φ (U ω, Y ω)) ⁻¹' B) = ∫⁻ ω in H, ψ (U ω) ∂P := by
    calc P_H ((fun ω ↦ Φ (U ω, Y ω)) ⁻¹' B)
      _ = (P_H.map (fun ω ↦ (U ω, Y ω))) M := (Measure.map_apply (hU₀.prodMk hY) hM).symm
      _ = ((P_H.map U).prod ν) M := by rw [hmap_eq]
      _ = ∫⁻ u, ψ u ∂(P_H.map U) := Measure.prod_apply hM
      _ = ∫⁻ ω in H, ψ (U ω) ∂P := lintegral_map hψ hU₀
  calc ∫ ω in H, Z ω ∂P
    _ = (∫⁻ ω in H, ψ (U ω) ∂P).toReal :=
      integral_toReal (hψ.comp hU₀).aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top ν _)
    _ = (P_H ((fun ω ↦ Φ (U ω, Y ω)) ⁻¹' B)).toReal := by rw [h_eval]
    _ = ∫ ω in H, ((fun ω ↦ Φ (U ω, Y ω)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [setIntegral_indicator_one hEv, measureReal_def, Measure.restrict_apply hEv,
        Set.inter_comm]

private lemma isCondIndepFunFamily_of_indep_copies_aux {Ω E ι : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {α U_type : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (U_type i)]
    {X X_tilde : ∀ i, Ω → α i} (hX : ∀ i, Measurable (X i))
    (hX_tilde : ∀ i, Measurable (X_tilde i))
    (h_indep : iIndepFun (fun p : Bool × ι ↦ if p.1 then X_tilde p.2 else X p.2) P)
    {U : ∀ i, Ω → U_type i}
    (hU_master : ∀ i, Measurable[familyMasterSigma X] (U i))
    {Φ : ∀ i, U_type i × α i → E} (hΦ : ∀ i, Measurable (Φ i)) :
    IsCondIndepFunFamily (familyMasterSigma X)
      (fun i ω ↦ Φ i (U i ω, X_tilde i ω)) P ∧
    ∀ (i : ι) {B : Set E}, MeasurableSet B →
      P⟦(fun ω ↦ Φ i (U i ω, X_tilde i ω)) ⁻¹' B | familyMasterSigma X⟧ =ᵐ[P]
        fun ω ↦ ((P.map (X_tilde i)) (Prod.mk (U i ω) ⁻¹' (Φ i ⁻¹' B))).toReal := by
  classical
  have hm𝒢 : familyMasterSigma X ≤ mΩ := (Measurable.of_eval hX).comap_le
  have hm𝒢_le_W : familyMasterSigma X ≤
      ⨆ p ∈ {p : Bool × ι | p.1 = false}, pairCoordSigma X X_tilde p := by
    change MeasurableSpace.comap (fun ω j ↦ X j ω) MeasurableSpace.pi ≤ _
    rw [comap_pi_eq_iSup]
    exact iSup_le fun i ↦ le_iSup₂_of_le (false, i) rfl le_rfl
  let e : ι → Ω → E := fun i ω ↦ Φ i (U i ω, X_tilde i ω)
  have he_meas : ∀ i, Measurable (e i) := fun i ↦
    (hΦ i).comp (((hU_master i).mono hm𝒢 le_rfl).prodMk (hX_tilde i))
  let Z : ∀ i, Set E → Ω → ℝ := fun i B ω ↦
    ((P.map (X_tilde i)) (Prod.mk (U i ω) ⁻¹' (Φ i ⁻¹' B))).toReal
  have hZ_sm : ∀ i {B : Set E}, MeasurableSet B →
      StronglyMeasurable[familyMasterSigma X] (Z i B) := fun i {B} hB ↦
    ((measurable_measure_prodMk_left (hΦ i hB)).ennreal_toReal.comp
      (hU_master i)).stronglyMeasurable
  have hZ_bdd : ∀ i {B : Set E} (ω : Ω), ‖Z i B ω‖ ≤ 1 := fun i {B} _ ↦ by
    have : IsProbabilityMeasure (P.map (X_tilde i)) :=
      ⟨by rw [Measure.map_apply (hX_tilde i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hsingle : ∀ (i : ι) {B : Set E}, MeasurableSet B →
      P⟦e i ⁻¹' B | familyMasterSigma X⟧ =ᵐ[P] Z i B := fun i {B} hB ↦
    condProb_comp_indep_eq hm𝒢 (hU_master i) (hX_tilde i)
      (indep_of_le_pairCoordSigma hX hX_tilde h_indep hm𝒢_le_W true i (by simp)) (hΦ i) hB
  have hbiInter : ∀ (s : Finset ι) {B : ι → Set E}, (∀ i ∈ s, MeasurableSet (B i)) →
      P⟦⋂ i ∈ s, e i ⁻¹' B i | familyMasterSigma X⟧ =ᵐ[P] fun ω ↦ ∏ i ∈ s, Z i (B i) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro B _
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.indicator_univ,
        Finset.prod_empty]
      rw [condExp_const hm𝒢 (1 : ℝ)]
    | insert k s hks ih =>
      intro B hB
      have hBk : MeasurableSet (B k) := hB k (Finset.mem_insert_self k s)
      have hBs : ∀ i ∈ s, MeasurableSet (B i) :=
        fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
      have hm𝓗 : stepAugSigma X X_tilde s ≤ mΩ :=
        sup_le hm𝒢 (iSup₂_le fun i _ ↦ (hX_tilde i).comap_le)
      let idxSet : Set (Bool × ι) := {p | p.1 = false} ∪ {p | p.1 = true ∧ p.2 ∈ s}
      have hm𝓗_le_W : stepAugSigma X X_tilde s ≤ ⨆ p ∈ idxSet, pairCoordSigma X X_tilde p :=
        sup_le (hm𝒢_le_W.trans (iSup₂_mono' fun p hp ↦ ⟨p, Or.inl hp, le_rfl⟩))
          (iSup₂_le fun i hi ↦ le_iSup₂_of_le (true, i) (Or.inr ⟨rfl, hi⟩) le_rfl)
      have hstep_k : P⟦e k ⁻¹' B k | stepAugSigma X X_tilde s⟧ =ᵐ[P] Z k (B k) :=
        condProb_comp_indep_eq hm𝓗 ((hU_master k).mono le_sup_left le_rfl) (hX_tilde k)
          (indep_of_le_pairCoordSigma hX hX_tilde h_indep hm𝓗_le_W true k (by simp [idxSet, hks]))
          (hΦ k) hBk
      let Es : Set Ω := ⋂ i ∈ s, e i ⁻¹' B i
      have hEs_m𝓗 : MeasurableSet[stepAugSigma X X_tilde s] Es :=
        Finset.measurableSet_biInter s fun i hi ↦
          ((hΦ i).comp (((hU_master i).mono le_sup_left le_rfl).prodMk
            (Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))))) (hBs i hi)
      have hEs_mΩ : MeasurableSet Es := hm𝓗 Es hEs_m𝓗
      let ind_k : Ω → ℝ := (e k ⁻¹' B k).indicator fun _ ↦ (1 : ℝ)
      let ind_s : Ω → ℝ := Es.indicator fun _ ↦ (1 : ℝ)
      have hind_k_int : Integrable ind_k P := (integrable_const (1 : ℝ)).indicator (he_meas k hBk)
      have hind_s_int : Integrable ind_s P := (integrable_const (1 : ℝ)).indicator hEs_mΩ
      have hind_ks_int : Integrable (ind_k * ind_s) P := by
        rw [← indicator_inter_one]
        exact (integrable_const (1 : ℝ)).indicator ((he_meas k hBk).inter hEs_mΩ)
      have hZk_sm : StronglyMeasurable[familyMasterSigma X] (Z k (B k)) := hZ_sm k hBk
      have hZ_s_int : Integrable (Z k (B k) * ind_s) P :=
        Integrable.of_bound
          ((hZk_sm.mono hm𝒢).aestronglyMeasurable.mul hind_s_int.aestronglyMeasurable) 1
          (Eventually.of_forall fun ω ↦ by
            simp only [Pi.mul_apply, norm_mul]
            have hs_le : ‖ind_s ω‖ ≤ 1 := by
              by_cases hω : ω ∈ Es <;>
                simp [ind_s, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
            nlinarith [hZ_bdd k (B := B k) ω, hs_le, norm_nonneg (Z k (B k) ω),
              norm_nonneg (ind_s ω)])
      rw [Finset.set_biInter_insert, indicator_inter_one (e k ⁻¹' B k) Es]
      have h_tower : P[ind_k * ind_s | familyMasterSigma X] =ᵐ[P]
          P[P[ind_k * ind_s | stepAugSigma X X_tilde s] | familyMasterSigma X] :=
        (condExp_condExp_of_le
          (le_sup_left : familyMasterSigma X ≤ stepAugSigma X X_tilde s) hm𝓗).symm
      have h_pull1 : P[ind_k * ind_s | stepAugSigma X X_tilde s] =ᵐ[P]
          P[ind_k | stepAugSigma X X_tilde s] * ind_s :=
        condExp_mul_of_stronglyMeasurable_right
          (stronglyMeasurable_const.indicator hEs_m𝓗) hind_ks_int hind_k_int
      have h_sub1 : P[P[ind_k * ind_s | stepAugSigma X X_tilde s] | familyMasterSigma X] =ᵐ[P]
          P[Z k (B k) * ind_s | familyMasterSigma X] :=
        condExp_congr_ae (h_pull1.trans (hstep_k.mul EventuallyEq.rfl))
      have h_pull2 : P[Z k (B k) * ind_s | familyMasterSigma X] =ᵐ[P]
          Z k (B k) * P[ind_s | familyMasterSigma X] :=
        condExp_mul_of_stronglyMeasurable_left hZk_sm hZ_s_int hind_s_int
      refine h_tower.trans (h_sub1.trans (h_pull2.trans ?_))
      filter_upwards [ih hBs] with ω hω
      simp only [Pi.mul_apply, Finset.prod_insert hks]
      exact congrArg (Z k (B k) ω * ·) hω
  refine ⟨?_, hsingle⟩
  rw [isCondIndepFunFamily_def]
  refine ⟨fun i ↦ (he_meas i).aemeasurable, fun s B hB ↦ ?_⟩
  have hprod_ae : (fun ω ↦ ∏ i ∈ s, Z i (B i) ω) =ᵐ[P]
      ∏ i ∈ s, P⟦e i ⁻¹' B i | familyMasterSigma X⟧ := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i hi ↦
      (hsingle i (hB i hi)).symm] with _ hω
    simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hω
  exact (hbiInter s hB).trans hprod_ae

end IndepCopiesAux

section IndepCopiesMaster
variable {Ω : Type*}

/-- Master conditioning $\sigma$-algebra `σ({X k : k ∈ ℕ})` generated by the primary coordinate
sequence `X : ∀ k : ℕ, Ω → α k`. -/
@[instance_reducible]
def indepCopiesMasterSigma {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (X : ∀ k, Ω → α k) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω k ↦ X k ω) inferInstance

/-- Unfolding identity for `PaperLib.ProbabilityTheory.indepCopiesMasterSigma`. -/
theorem indepCopiesMasterSigma_def {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (X : ∀ k, Ω → α k) :
    indepCopiesMasterSigma X = MeasurableSpace.comap (fun ω k ↦ X k ω) inferInstance := by rfl

/-- `indepCopiesMasterSigma X` coincides with `⨆ k : ℕ, MeasurableSpace.comap (X k) inferInstance`.
-/
theorem indepCopiesMasterSigma_eq_iSup {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (X : ∀ k, Ω → α k) :
    indepCopiesMasterSigma X = ⨆ k : ℕ, MeasurableSpace.comap (X k) inferInstance :=
  comap_pi_eq_iSup X

/-- Finite-horizon master conditioning $\sigma$-algebra `σ({X i : i ∈ Fin n})` generated by the
primary coordinate sequence `X : ∀ i : Fin n, Ω → α i`. -/
@[instance_reducible]
def indepCopiesFinMasterSigma {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i, Ω → α i) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω i ↦ X i ω) inferInstance

/-- Unfolding identity for `PaperLib.ProbabilityTheory.indepCopiesFinMasterSigma`. -/
theorem indepCopiesFinMasterSigma_def {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i, Ω → α i) :
    indepCopiesFinMasterSigma X = MeasurableSpace.comap (fun ω i ↦ X i ω) inferInstance := by rfl

/-- `indepCopiesFinMasterSigma X` coincides with
`⨆ i : Fin n, MeasurableSpace.comap (X i) inferInstance`. -/
theorem indepCopiesFinMasterSigma_eq_iSup {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (X : ∀ i, Ω → α i) :
    indepCopiesFinMasterSigma X = ⨆ i : Fin n, MeasurableSpace.comap (X i) inferInstance :=
  comap_pi_eq_iSup X

end IndepCopiesMaster

section IndepCopiesNat
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]

/-- Joint prefix filtration `ℱ k = σ(X j, X_tilde j : j < k)` (with `ℱ 0 = ⊥`) generated by the
strict prefixes of two measurable coordinate sequences `X, X_tilde : ∀ k : ℕ, Ω → α k`. -/
def indepCopiesFiltration (X X_tilde : ∀ k, Ω → α k)
    (hX : ∀ k, Measurable (X k)) (hX_tilde : ∀ k, Measurable (X_tilde k)) :
    Filtration ℕ mΩ where
  seq k :=
    (⨆ j : Fin k, MeasurableSpace.comap (X j.val) inferInstance) ⊔
      (⨆ j : Fin k, MeasurableSpace.comap (X_tilde j.val) inferInstance)
  mono' _ _ hkm := sup_le_sup
    (iSup_le fun j ↦ le_iSup_of_le (j.castLE hkm) le_rfl)
    (iSup_le fun j ↦ le_iSup_of_le (j.castLE hkm) le_rfl)
  le' _ := sup_le
    (iSup_le fun j ↦ (hX j.val).comap_le)
    (iSup_le fun j ↦ (hX_tilde j.val).comap_le)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.indepCopiesFiltration`. -/
theorem indepCopiesFiltration_def (X X_tilde : ∀ k, Ω → α k)
    (hX : ∀ k, Measurable (X k)) (hX_tilde : ∀ k, Measurable (X_tilde k)) :
    (indepCopiesFiltration X X_tilde hX hX_tilde : ℕ → MeasurableSpace Ω) = fun k ↦
      (⨆ j : Fin k, MeasurableSpace.comap (X j.val) inferInstance) ⊔
        (⨆ j : Fin k, MeasurableSpace.comap (X_tilde j.val) inferInstance) := by rfl

theorem indepCopiesFiltration_apply (X X_tilde : ∀ k, Ω → α k)
    (hX : ∀ k, Measurable (X k)) (hX_tilde : ∀ k, Measurable (X_tilde k)) (k : ℕ) :
    indepCopiesFiltration X X_tilde hX hX_tilde k =
      (⨆ j : Fin k, MeasurableSpace.comap (X j.val) inferInstance) ⊔
        (⨆ j : Fin k, MeasurableSpace.comap (X_tilde j.val) inferInstance) := by rfl

@[simp, grind =]
theorem indepCopiesFiltration_zero (X X_tilde : ∀ k, Ω → α k)
    (hX : ∀ k, Measurable (X k)) (hX_tilde : ∀ k, Measurable (X_tilde k)) :
    indepCopiesFiltration X X_tilde hX hX_tilde 0 = ⊥ := by
  simp [indepCopiesFiltration_apply]

/-- Inclusion `indepCopiesMasterSigma X ≤ mΩ` when every `X k` is measurable. -/
theorem indepCopiesMasterSigma_le {X : ∀ k, Ω → α k} (hX : ∀ k, Measurable (X k)) :
    indepCopiesMasterSigma X ≤ mΩ :=
  (Measurable.of_eval hX).comap_le

/-- **Decoupling via independent copies and prefix functionals** ($\mathbb{N}$-indexed): if
`{X k, X_tilde k}_{k ∈ ℕ}` is a mutually independent indexed family with `X_tilde k` identically
distributed to `X k` at every step `k`, then for any measurable prefix functionals
`Φ k : ((j : Fin k) → α j.val) × α k → E`, the sequence `e k ω = Φ k ((X j ω)_{j < k}, X_tilde k ω)`
is a decoupled version of `d k ω = Φ k ((X j ω)_{j < k}, X k ω)` with respect to
`indepCopiesFiltration X X_tilde hX hX_tilde` and `indepCopiesMasterSigma X`. -/
theorem isDecoupledSeq_of_indep_copies {E : Type*} [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X X_tilde : ∀ k, Ω → α k}
    {Φ : ∀ k : ℕ, ((j : Fin k) → α j.val) × α k → E}
    (hX : ∀ k, Measurable (X k)) (hX_tilde : ∀ k, Measurable (X_tilde k))
    (h_indep : iIndepFun (fun p : Bool × ℕ ↦ if p.1 then X_tilde p.2 else X p.2) P)
    (h_ident : ∀ k, IdentDistrib (X_tilde k) (X k) P P) (hΦ : ∀ k, Measurable (Φ k)) :
    IsDecoupledSeq (indepCopiesFiltration X X_tilde hX hX_tilde) (indepCopiesMasterSigma X)
      (fun k ω ↦ Φ k ((fun j ↦ X j.val ω), X k ω))
      (fun k ω ↦ Φ k ((fun j ↦ X j.val ω), X_tilde k ω)) P := by
  let ℱ := indepCopiesFiltration X X_tilde hX hX_tilde
  let U : ∀ k : ℕ, Ω → (∀ j : Fin k, α j.val) := fun k ω j ↦ X j.val ω
  have hU_ℱ : ∀ k, Measurable[ℱ k] (U k) := fun k ↦ by
    refine measurable_pi_of_eval fun j : Fin k ↦ ?_
    rw [show ℱ k = indepCopiesFiltration X X_tilde hX hX_tilde k from rfl,
      indepCopiesFiltration_apply]
    exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup_of_le j le_rfl))
  have hU_master : ∀ k, Measurable[familyMasterSigma X] (U k) := fun k ↦
    (Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.val).comp
      (Measurable.of_comap_le le_rfl)
  have hXk_ℱ : ∀ k, Measurable[ℱ (k + 1)] (X k) := fun k ↦ by
    rw [show ℱ (k + 1) = indepCopiesFiltration X X_tilde hX hX_tilde (k + 1) from rfl,
      indepCopiesFiltration_apply]
    exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup_of_le (Fin.last k) le_rfl))
  have hXtk_ℱ : ∀ k, Measurable[ℱ (k + 1)] (X_tilde k) := fun k ↦ by
    rw [show ℱ (k + 1) = indepCopiesFiltration X X_tilde hX hX_tilde (k + 1) from rfl,
      indepCopiesFiltration_apply]
    exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup_of_le (Fin.last k) le_rfl))
  have hd_adapt : ∀ k, Measurable[ℱ (k + 1)] (fun ω ↦ Φ k (U k ω, X k ω)) := fun k ↦
    (hΦ k).comp (((hU_ℱ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hXk_ℱ k))
  have he_adapt : ∀ k, Measurable[ℱ (k + 1)] (fun ω ↦ Φ k (U k ω, X_tilde k ω)) := fun k ↦
    (hΦ k).comp (((hU_ℱ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk (hXtk_ℱ k))
  have hℱ_le_W : ∀ k, ℱ k ≤ ⨆ p ∈ {p : Bool × ℕ | p.2 < k}, pairCoordSigma X X_tilde p :=
    fun k ↦ sup_le
      (iSup_le fun j ↦ le_iSup₂_of_le (false, j.val) j.isLt le_rfl)
      (iSup_le fun j ↦ le_iSup₂_of_le (true, j.val) j.isLt le_rfl)
  obtain ⟨hci_fam, hmaster_prob⟩ :=
    isCondIndepFunFamily_of_indep_copies_aux hX hX_tilde h_indep hU_master hΦ
  have hℱ_d : ∀ (k : ℕ) {B : Set E}, MeasurableSet B →
      P⟦(fun ω ↦ Φ k (U k ω, X k ω)) ⁻¹' B | ℱ k⟧ =ᵐ[P]
        fun ω ↦ ((P.map (X k)) (Prod.mk (U k ω) ⁻¹' (Φ k ⁻¹' B))).toReal := fun k {B} hB ↦
    condProb_comp_indep_eq (ℱ.le k) (hU_ℱ k) (hX k)
      (indep_of_le_pairCoordSigma hX hX_tilde h_indep (hℱ_le_W k) false k (by simp)) (hΦ k) hB
  have hℱ_e : ∀ (k : ℕ) {B : Set E}, MeasurableSet B →
      P⟦(fun ω ↦ Φ k (U k ω, X_tilde k ω)) ⁻¹' B | ℱ k⟧ =ᵐ[P]
        fun ω ↦ ((P.map (X_tilde k)) (Prod.mk (U k ω) ⁻¹' (Φ k ⁻¹' B))).toReal := fun k {B} hB ↦
    condProb_comp_indep_eq (ℱ.le k) (hU_ℱ k) (hX_tilde k)
      (indep_of_le_pairCoordSigma hX hX_tilde h_indep (hℱ_le_W k) true k (by simp)) (hΦ k) hB
  rw [isDecoupledSeq_def, isTangentSeq_def, isCondIndepSeq_def]
  refine ⟨⟨hd_adapt, he_adapt, fun k ↦ ?_⟩,
    ⟨indepCopiesMasterSigma_le hX, he_adapt, hci_fam, fun k ↦ ?_⟩⟩
  · rw [condIdentDistrib_def]
    refine ⟨((hd_adapt k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable,
      ((he_adapt k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable, fun B hB ↦ ?_⟩
    refine (hℱ_d k hB).trans ?_
    rw [← (h_ident k).map_eq]; exact (hℱ_e k hB).symm
  · rw [condIdentDistrib_def]
    exact ⟨((he_adapt k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable,
      ((he_adapt k).mono (ℱ.le (k + 1)) le_rfl).aemeasurable,
      fun B hB ↦ (hℱ_e k hB).trans (hmaster_prob k hB).symm⟩

end IndepCopiesNat

section IndepCopiesFin
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
  {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]

/-- Finite-horizon joint prefix filtration `ℱ k = σ(X i, X_tilde i : i.val < k)` (with `ℱ 0 = ⊥`)
generated by two measurable finite coordinate sequences `X, X_tilde : ∀ i : Fin n, Ω → α i`. -/
def indepCopiesFinFiltration (X X_tilde : ∀ i, Ω → α i) (hX : ∀ i, Measurable (X i))
    (hX_tilde : ∀ i, Measurable (X_tilde i)) : Filtration ℕ mΩ where
  seq k :=
    (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (X i) inferInstance) ⊔
      (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (X_tilde i) inferInstance)
  mono' _ _ hkm := sup_le_sup
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (lt_of_lt_of_le hi hkm) le_rfl)
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (lt_of_lt_of_le hi hkm) le_rfl)
  le' _ := sup_le
    (iSup₂_le fun i _ ↦ (hX i).comap_le)
    (iSup₂_le fun i _ ↦ (hX_tilde i).comap_le)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.indepCopiesFinFiltration`. -/
theorem indepCopiesFinFiltration_def (X X_tilde : ∀ i, Ω → α i) (hX : ∀ i, Measurable (X i))
    (hX_tilde : ∀ i, Measurable (X_tilde i)) :
    (indepCopiesFinFiltration X X_tilde hX hX_tilde : ℕ → MeasurableSpace Ω) = fun k ↦
      (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (X i) inferInstance) ⊔
        (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (X_tilde i) inferInstance) := by rfl

theorem indepCopiesFinFiltration_apply (X X_tilde : ∀ i, Ω → α i) (hX : ∀ i, Measurable (X i))
    (hX_tilde : ∀ i, Measurable (X_tilde i)) (k : ℕ) :
    indepCopiesFinFiltration X X_tilde hX hX_tilde k =
      (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (X i) inferInstance) ⊔
        (⨆ (i : Fin n) (_ : i.val < k), MeasurableSpace.comap (X_tilde i) inferInstance) := by rfl

@[simp, grind =]
theorem indepCopiesFinFiltration_zero (X X_tilde : ∀ i, Ω → α i) (hX : ∀ i, Measurable (X i))
    (hX_tilde : ∀ i, Measurable (X_tilde i)) :
    indepCopiesFinFiltration X X_tilde hX hX_tilde 0 = ⊥ := by
  simp [indepCopiesFinFiltration_apply]

/-- Inclusion `indepCopiesFinMasterSigma X ≤ mΩ` when every `X i` is measurable. -/
theorem indepCopiesFinMasterSigma_le {X : ∀ i, Ω → α i} (hX : ∀ i, Measurable (X i)) :
    indepCopiesFinMasterSigma X ≤ mΩ :=
  (Measurable.of_eval hX).comap_le

/-- **Decoupling via independent copies and prefix functionals** (`Fin n`-indexed): if
`{X i, X_tilde i}_{i ∈ Fin n}` is a mutually independent indexed family with `X_tilde i`
identically distributed to `X i` at every index `i`, then for any measurable prefix functionals
`Φ k : ((j : Fin k.val) → α (j.castLT (lt_trans j.isLt k.isLt))) × α k → E`, the finite sequence
`e k ω = Φ k ((X j ω)_{j < k}, X_tilde k ω)` is a decoupled version of
`d k ω = Φ k ((X j ω)_{j < k}, X k ω)` with respect to
`indepCopiesFinFiltration X X_tilde hX hX_tilde` and `indepCopiesFinMasterSigma X`. -/
theorem isDecoupledFinSeq_of_indep_copies {E : Type*} [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X X_tilde : ∀ i, Ω → α i}
    {Φ : ∀ k : Fin n,
      ((j : Fin k.val) → α (j.castLT (lt_trans j.isLt k.isLt))) × α k → E}
    (hX : ∀ i, Measurable (X i)) (hX_tilde : ∀ i, Measurable (X_tilde i))
    (h_indep : iIndepFun (fun p : Bool × Fin n ↦ if p.1 then X_tilde p.2 else X p.2) P)
    (h_ident : ∀ i, IdentDistrib (X_tilde i) (X i) P P) (hΦ : ∀ k, Measurable (Φ k)) :
    IsDecoupledFinSeq (indepCopiesFinFiltration X X_tilde hX hX_tilde)
      (indepCopiesFinMasterSigma X)
      (fun k ω ↦ Φ k ((fun j ↦ X (j.castLT (lt_trans j.isLt k.isLt)) ω), X k ω))
      (fun k ω ↦ Φ k ((fun j ↦ X (j.castLT (lt_trans j.isLt k.isLt)) ω), X_tilde k ω)) P := by
  let ℱ := indepCopiesFinFiltration X X_tilde hX hX_tilde
  let U : ∀ k : Fin n, Ω → (∀ j : Fin k.val, α (j.castLT (lt_trans j.isLt k.isLt))) :=
    fun k ω j ↦ X (j.castLT (lt_trans j.isLt k.isLt)) ω
  have hU_ℱ : ∀ k : Fin n, Measurable[ℱ k.val] (U k) := fun k ↦ by
    refine measurable_pi_of_eval fun j : Fin k.val ↦ ?_
    rw [show ℱ k.val = indepCopiesFinFiltration X X_tilde hX hX_tilde k.val from rfl,
      indepCopiesFinFiltration_apply]
    exact Measurable.of_comap_le
      (le_sup_of_le_left (le_iSup₂_of_le (j.castLT (lt_trans j.isLt k.isLt)) j.isLt le_rfl))
  have hU_master : ∀ k : Fin n, Measurable[familyMasterSigma X] (U k) := fun k ↦
    (Measurable.of_eval fun j : Fin k.val ↦
      measurable_pi_apply (j.castLT (lt_trans j.isLt k.isLt))).comp
      (Measurable.of_comap_le le_rfl)
  have hXk_ℱ : ∀ k : Fin n, Measurable[ℱ (k.val + 1)] (X k) := fun k ↦ by
    rw [show ℱ (k.val + 1) = indepCopiesFinFiltration X X_tilde hX hX_tilde (k.val + 1) from rfl,
      indepCopiesFinFiltration_apply]
    exact Measurable.of_comap_le
      (le_sup_of_le_left (le_iSup₂_of_le k (Nat.lt_succ_self k.val) le_rfl))
  have hXtk_ℱ : ∀ k : Fin n, Measurable[ℱ (k.val + 1)] (X_tilde k) := fun k ↦ by
    rw [show ℱ (k.val + 1) = indepCopiesFinFiltration X X_tilde hX hX_tilde (k.val + 1) from rfl,
      indepCopiesFinFiltration_apply]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le k (Nat.lt_succ_self k.val) le_rfl))
  have hd_adapt : ∀ k : Fin n, Measurable[ℱ (k.val + 1)] (fun ω ↦ Φ k (U k ω, X k ω)) := fun k ↦
    (hΦ k).comp (((hU_ℱ k).mono (ℱ.mono (Nat.le_succ k.val)) le_rfl).prodMk (hXk_ℱ k))
  have he_adapt : ∀ k : Fin n, Measurable[ℱ (k.val + 1)] (fun ω ↦ Φ k (U k ω, X_tilde k ω)) :=
    fun k ↦ (hΦ k).comp (((hU_ℱ k).mono (ℱ.mono (Nat.le_succ k.val)) le_rfl).prodMk (hXtk_ℱ k))
  have hℱ_le_W : ∀ k : ℕ, ℱ k ≤ ⨆ p ∈ {p : Bool × Fin n | p.2.val < k},
      pairCoordSigma X X_tilde p := fun k ↦
    sup_le
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le (false, i) hi le_rfl)
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le (true, i) hi le_rfl)
  obtain ⟨hci_fam, hmaster_prob⟩ :=
    isCondIndepFunFamily_of_indep_copies_aux hX hX_tilde h_indep hU_master hΦ
  have hℱ_d : ∀ (k : Fin n) {B : Set E}, MeasurableSet B →
      P⟦(fun ω ↦ Φ k (U k ω, X k ω)) ⁻¹' B | ℱ k.val⟧ =ᵐ[P]
        fun ω ↦ ((P.map (X k)) (Prod.mk (U k ω) ⁻¹' (Φ k ⁻¹' B))).toReal := fun k {B} hB ↦
    condProb_comp_indep_eq (ℱ.le k.val) (hU_ℱ k) (hX k)
      (indep_of_le_pairCoordSigma hX hX_tilde h_indep (hℱ_le_W k.val) false k (by simp)) (hΦ k) hB
  have hℱ_e : ∀ (k : Fin n) {B : Set E}, MeasurableSet B →
      P⟦(fun ω ↦ Φ k (U k ω, X_tilde k ω)) ⁻¹' B | ℱ k.val⟧ =ᵐ[P]
        fun ω ↦ ((P.map (X_tilde k)) (Prod.mk (U k ω) ⁻¹' (Φ k ⁻¹' B))).toReal := fun k {B} hB ↦
    condProb_comp_indep_eq (ℱ.le k.val) (hU_ℱ k) (hX_tilde k)
      (indep_of_le_pairCoordSigma hX hX_tilde h_indep (hℱ_le_W k.val) true k (by simp)) (hΦ k) hB
  rw [isDecoupledFinSeq_def, isTangentFinSeq_def, isCondIndepFinSeq_def]
  refine ⟨⟨hd_adapt, he_adapt, fun k ↦ ?_⟩,
    ⟨indepCopiesFinMasterSigma_le hX, he_adapt, hci_fam, fun k ↦ ?_⟩⟩
  · rw [condIdentDistrib_def]
    refine ⟨((hd_adapt k).mono (ℱ.le (k.val + 1)) le_rfl).aemeasurable,
      ((he_adapt k).mono (ℱ.le (k.val + 1)) le_rfl).aemeasurable, fun B hB ↦ ?_⟩
    refine (hℱ_d k hB).trans ?_
    rw [← (h_ident k).map_eq]; exact (hℱ_e k hB).symm
  · rw [condIdentDistrib_def]
    exact ⟨((he_adapt k).mono (ℱ.le (k.val + 1)) le_rfl).aemeasurable,
      ((he_adapt k).mono (ℱ.le (k.val + 1)) le_rfl).aemeasurable,
      fun B hB ↦ (hℱ_e k hB).trans (hmaster_prob k hB).symm⟩

end IndepCopiesFin

end PaperLib.ProbabilityTheory
