module

public import PaperLib.Dynamics.NilfactorGowers.HostKraCube
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Relative Independent Joinings and Spectral Dichotomy

Furstenberg–Katznelson–Ornstein relative self-joining and spectral dichotomy for an invertible
ergodic measure-preserving system `T : Ω ≃ᵐ Ω` on a standard Borel probability space `(Ω, μ)`:

1. **Invariant sub-$\sigma$-algebras and relative self-joining**: `MeasureTheory.IsInvSubSigma`,
   `MeasureTheory.relProdKernel`, and `MeasureTheory.relProdMeasure` ($\mu \times_m \mu$ over an
   invariant sub-$\sigma$-algebra $m$), together with the product integral identity, swap
   invariance, $(T \times T)$-invariance, and $m$-fiber constancy.
2. **Relative weak-mixing dichotomy**: for any strictly $T$-invariant sub-$\sigma$-algebra $m$, if
   `Prod.map T T` is not ergodic on `relProdMeasure μ m`, the fiberwise Hilbert–Schmidt integral
   operator `MeasureTheory.relKernelOp` and its continuous functional calculus produce a finite-rank
   $T$-invariant bounded $m$-orthonormal unitary-cocycle basis `MeasureTheory.CompactModuleBasis`
   spanning a strictly larger invariant sub-$\sigma$-algebra $m' > m$.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Strictly Invariant Sub-$\sigma$-Algebras and Relative Independent Self-Joining -/

section InvSubSigma

variable {Ω : Type*}

/-- A sub-$\sigma$-algebra `m ≤ m₀` that is strictly invariant under a measurable equivalence
`T : Ω ≃ᵐ Ω`, meaning `m.comap T = m`. -/
def IsInvSubSigma (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) : Prop :=
  m ≤ m₀ ∧ m.comap T = m

lemma isInvSubSigma_def (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) :
    IsInvSubSigma m T = (m ≤ m₀ ∧ m.comap T = m) := by rfl

@[simp, grind =]
lemma isInvSubSigma_iff (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) :
    IsInvSubSigma m T ↔ m ≤ m₀ ∧ m.comap T = m := by rfl

lemma IsInvSubSigma.le {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {T : Ω ≃ᵐ Ω}
    (hm : IsInvSubSigma m T) : m ≤ m₀ := hm.1

lemma IsInvSubSigma.comap_eq {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {T : Ω ≃ᵐ Ω}
    (hm : IsInvSubSigma m T) : m.comap T = m := hm.2

lemma IsInvSubSigma.measurable_toFun {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {T : Ω ≃ᵐ Ω} (hm : IsInvSubSigma m T) : Measurable[m, m] T := by
  rw [measurable_iff_comap_le, hm.2]

lemma IsInvSubSigma.measurable_symm {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {T : Ω ≃ᵐ Ω} (hm : IsInvSubSigma m T) : Measurable[m, m] T.symm := by
  intro s hs
  have hs' : MeasurableSet[m.comap T] s := hm.2.symm ▸ hs
  rcases hs' with ⟨t, ht, hts⟩
  have hst : t = T.symm ⁻¹' s := by
    ext x
    have hmem : T.symm x ∈ T ⁻¹' t ↔ T.symm x ∈ s := by rw [hts]
    simpa [Set.mem_preimage] using hmem
  exact hst ▸ ht

lemma IsInvSubSigma.comap_symm_eq {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {T : Ω ≃ᵐ Ω} (hm : IsInvSubSigma m T) : m.comap T.symm = m := by
  refine le_antisymm (measurable_iff_comap_le.mp hm.measurable_symm) ?_
  intro s hs
  exact ⟨T ⁻¹' s, hm.measurable_toFun hs, by
    rw [← Set.preimage_comp, T.self_comp_symm, Set.preimage_id]⟩

lemma IsInvSubSigma.measurable_zpow {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {T : Ω ≃ᵐ Ω} (hm : IsInvSubSigma m T) (n : ℤ) :
    Measurable[m, m] (⇑(T.toEquiv ^ n)) := by
  cases n with
  | ofNat k => simpa [Equiv.Perm.coe_pow] using hm.measurable_toFun.iterate k
  | negSucc k =>
      simpa [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow] using
        hm.measurable_symm.iterate (k + 1)

lemma IsInvSubSigma.measurable_iterate {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {T : Ω ≃ᵐ Ω} (hm : IsInvSubSigma m T) (n : ℕ) : Measurable[m, m] (T^[n]) :=
  hm.measurable_toFun.iterate n

lemma IsInvSubSigma.isFactorSubSigmaAlgebra {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω ≃ᵐ Ω} (hm : IsInvSubSigma m T) :
    IsFactorSubSigmaAlgebra m μ T := by
  refine ⟨hm.1, fun A hA ↦ ⟨T ⁻¹' A, hm.measurable_toFun hA, Filter.EventuallyEqSet.rfl⟩,
    fun A hA ↦ ⟨T.symm ⁻¹' A, hm.measurable_symm hA, ?_⟩⟩
  rw [← Set.preimage_comp, T.symm_comp_self, Set.preimage_id]

theorem isInvSubSigma_bot [MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) : IsInvSubSigma ⊥ T :=
  ⟨bot_le, by simp⟩

theorem isInvSubSigma_top [m₀ : MeasurableSpace Ω] (T : Ω ≃ᵐ Ω) : IsInvSubSigma m₀ T :=
  ⟨le_rfl, le_antisymm (measurable_iff_comap_le.mp T.measurable) fun s hs ↦
    ⟨T.symm ⁻¹' s, T.symm.measurable hs, by
      rw [← Set.preimage_comp, T.symm_comp_self, Set.preimage_id]⟩⟩

lemma condExp_comp_zpow_ae_eq {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (hm : IsInvSubSigma m T) {f : Ω → ℂ} (hf : Integrable f μ) (n : ℤ) :
    (fun x ↦ μ[f | m] ((T.toEquiv ^ n) x)) =ᵐ[μ] μ[fun x ↦ f ((T.toEquiv ^ n) x) | m] := by
  have hS : MeasurePreserving (⇑(T.toEquiv ^ n)) μ μ :=
    measurePreserving_zpow_of_measurableEquiv hT n
  have hfac : IsFactorSubSigmaAlgebra m μ (⇑(T.toEquiv ^ n)) := by
    refine ⟨hm.1, fun A hA ↦
        ⟨(T.toEquiv ^ n) ⁻¹' A, hm.measurable_zpow n hA, Filter.EventuallyEqSet.rfl⟩,
      fun A hA ↦ ⟨(T.toEquiv ^ (-n)) ⁻¹' A, hm.measurable_zpow (-n) hA, ?_⟩⟩
    rw [← Set.preimage_comp]
    have hcomp : (⇑(T.toEquiv ^ (-n)) ∘ ⇑(T.toEquiv ^ n)) = id := by
      ext x
      rw [Function.comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply, id_eq]
    rw [hcomp, Set.preimage_id]
  exact condExp_comp_ae_eq hS hfac hf

lemma condExp_comp_iterate_ae_eq {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (hm : IsInvSubSigma m T) {f : Ω → ℂ} (hf : Integrable f μ) (n : ℕ) :
    (fun x ↦ μ[f | m] (T^[n] x)) =ᵐ[μ] μ[fun x ↦ f (T^[n] x) | m] := by
  simpa only [zpow_natCast_apply] using condExp_comp_zpow_ae_eq hT hm hf (n : ℤ)

lemma condExp_comp_iterate_real_ae_eq {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (hm : IsInvSubSigma m T) {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) :
    (fun x ↦ μ[f | m] (T^[n] x)) =ᵐ[μ] μ[fun x ↦ f (T^[n] x) | m] := by
  have hfc : Integrable (fun x ↦ (f x : ℂ)) μ := Complex.ofRealCLM.integrable_comp hf
  have h1 := condExp_comp_iterate_ae_eq hT hm hfc n
  have h2 := Complex.reCLM.comp_condExp_comm (m := m) hfc
  have h3 := Complex.reCLM.comp_condExp_comm (m := m)
    ((hT.iterate n).integrable_comp_of_integrable hfc)
  have hre_id : (⇑Complex.reCLM ∘ fun x ↦ (f x : ℂ)) = f := by ext x; simp
  have hre_comp : (⇑Complex.reCLM ∘ (fun x ↦ (f x : ℂ)) ∘ T^[n]) = fun x ↦ f (T^[n] x) := by
    ext x; simp
  rw [hre_id] at h2
  rw [hre_comp] at h3
  filter_upwards [((hT.iterate n).quasiMeasurePreserving.ae_eq_comp h2), h1, h3] with x hx2 hx1 hx3
  have hre : Complex.re (μ[fun y ↦ (f y : ℂ) | m] (T^[n] x)) =
      Complex.re (μ[fun y ↦ (f (T^[n] y) : ℂ) | m] x) := congrArg Complex.re hx1
  have h2' : Complex.re (μ[fun y ↦ (f y : ℂ) | m] (T^[n] x)) = μ[f | m] (T^[n] x) := hx2
  have h3' : Complex.re (μ[fun y ↦ (f (T^[n] y) : ℂ) | m] x) =
      μ[fun y ↦ f (T^[n] y) | m] x := hx3
  linarith

lemma integral_mul_condExp_complex {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgm : AEStronglyMeasurable[m] g μ) :
    ∫ x, f x * g x ∂μ = ∫ x, μ[f | m] x * g x ∂μ := by
  have hint_fg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have hint_cg : Integrable (fun x ↦ μ[f | m] x * g x) μ :=
    (hf.condExp (by norm_num)).integrable_mul hg
  have hpull : μ[fun x ↦ f x * g x | m] =ᵐ[μ] fun x ↦ μ[f | m] x * g x :=
    condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) hgm
      hint_fg (hf.integrable one_le_two)
  calc ∫ x, f x * g x ∂μ
      = ∫ x, μ[fun y ↦ f y * g y | m] x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, μ[f | m] x * g x ∂μ := integral_congr_ae hpull

end InvSubSigma

section RelProdMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Regular conditional probability kernel for a sub-$\sigma$-algebra `m ≤ m₀` lifted to a
Markov kernel `Ω → Measure Ω`. -/
noncomputable def relProdKernel (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    Kernel Ω Ω :=
  Kernel.comap (condExpKernel μ m) id (measurable_id'' hm)

lemma relProdKernel_def (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    relProdKernel μ hm = Kernel.comap (condExpKernel μ m) id (measurable_id'' hm) := by rfl

lemma isMarkovKernel_relProdKernel (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    IsMarkovKernel (relProdKernel μ hm) := by
  rw [relProdKernel_def]; infer_instance

private lemma relProdKernel_comp (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    relProdKernel μ hm ∘ₘ μ = μ := by
  refine (?_ : relProdKernel μ hm ∘ₘ μ = condExpKernel μ m ∘ₘ μ.trim hm).trans
    (condExpKernel_comp_trim hm)
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    @Measure.bind_apply Ω Ω m m₀ _ _ _ hs (Kernel.measurable _).aemeasurable, trim_eq_map hm,
    @lintegral_map Ω Ω m₀ m _ _ _ (Kernel.measurable_coe _ hs) (measurable_id'' hm)]
  rfl

/-- Relative independent self-joining $\mu \times_m \mu$ on $\Omega \times \Omega$ over a
sub-$\sigma$-algebra `m ≤ m₀`. -/
noncomputable def relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    Measure (Ω × Ω) :=
  (relProdKernel μ hm ×ₖ relProdKernel μ hm) ∘ₘ μ

lemma relProdMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    relProdMeasure μ hm = (relProdKernel μ hm ×ₖ relProdKernel μ hm) ∘ₘ μ := by rfl

theorem isFiniteMeasure_relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    IsFiniteMeasure (relProdMeasure μ hm) := by
  rw [relProdMeasure_def]
  have hmk : IsMarkovKernel (relProdKernel μ hm) := isMarkovKernel_relProdKernel μ hm
  infer_instance

theorem isProbabilityMeasure_relProdMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ m₀) :
    IsProbabilityMeasure (relProdMeasure μ hm) := by
  rw [relProdMeasure_def]
  have hmk : IsMarkovKernel (relProdKernel μ hm) := isMarkovKernel_relProdKernel μ hm
  infer_instance

private lemma map_proj_relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {π : Ω × Ω → Ω} (hπ : Measurable π)
    (hrect : ∀ (s : Set Ω) (ν : Measure Ω) [IsProbabilityMeasure ν], ν.prod ν (π ⁻¹' s) = ν s) :
    Measure.map π (relProdMeasure μ hm) = μ := by
  have hmk : IsMarkovKernel (relProdKernel μ hm) := isMarkovKernel_relProdKernel μ hm
  rw [relProdMeasure_def]
  ext s hs
  rw [Measure.map_apply hπ hs, Measure.bind_apply (hπ hs) (Kernel.measurable _).aemeasurable]
  refine (lintegral_congr fun y ↦ ?_).trans
    ((Measure.bind_apply hs (Kernel.measurable _).aemeasurable).symm.trans
      (by rw [relProdKernel_comp μ hm]))
  rw [Kernel.prod_apply, hrect s]

theorem map_fst_relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    Measure.map Prod.fst (relProdMeasure μ hm) = μ :=
  map_proj_relProdMeasure μ hm measurable_fst fun s _ _ ↦ by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω) by ext p; simp, Measure.prod_prod,
      measure_univ, mul_one]

theorem map_snd_relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    Measure.map Prod.snd (relProdMeasure μ hm) = μ :=
  map_proj_relProdMeasure μ hm measurable_snd fun s _ _ ↦ by
    rw [show Prod.snd ⁻¹' s = (Set.univ : Set Ω) ×ˢ s by ext p; simp, Measure.prod_prod,
      measure_univ, one_mul]

theorem measurePreserving_fst_relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    MeasurePreserving Prod.fst (relProdMeasure μ hm) μ :=
  ⟨measurable_fst, map_fst_relProdMeasure μ hm⟩

theorem measurePreserving_snd_relProdMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    MeasurePreserving Prod.snd (relProdMeasure μ hm) μ :=
  ⟨measurable_snd, map_snd_relProdMeasure μ hm⟩

/-- Product integral formula for `L²(μ)` functions over the relative independent self-joining:
$\int F_0(x) F_1(y)\, d(\mu \times_m \mu)(x, y)
  = \int \mathbb{E}[F_0 \mid m]\,\mathbb{E}[F_1 \mid m]\, d\mu$. -/
theorem integral_mul_relProdMeasure {𝕜 : Type*} [RCLike 𝕜] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {F₀ F₁ : Ω → 𝕜} (hF₀ : MemLp F₀ 2 μ) (hF₁ : MemLp F₁ 2 μ) :
    ∫ p, F₀ p.1 * F₁ p.2 ∂relProdMeasure μ hm =
      ∫ y, μ[F₀ | m] y * μ[F₁ | m] y ∂μ := by
  have hmk : IsMarkovKernel (relProdKernel μ hm) := isMarkovKernel_relProdKernel μ hm
  have hfin : IsFiniteMeasure (relProdMeasure μ hm) := isFiniteMeasure_relProdMeasure μ hm
  have hint : Integrable (fun p : Ω × Ω ↦ F₀ p.1 * F₁ p.2) (relProdMeasure μ hm) :=
    (hF₀.comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)).integrable_mul
      (hF₁.comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm))
  rw [relProdMeasure_def, Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [Kernel.integral_comp hint, Kernel.const_apply]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm (hF₀.integrable one_le_two),
    condExp_ae_eq_integral_condExpKernel hm (hF₁.integrable one_le_two)] with y hy₀ hy₁
  rw [Kernel.prod_apply, integral_prod_mul]
  simp only [relProdKernel, Kernel.comap_apply, id_eq, ← hy₀, ← hy₁]

theorem eq_relProdMeasure_of_integral_mul (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (ρ : Measure (Ω × Ω)) [IsFiniteMeasure ρ]
    (hρ : ∀ {F₀ F₁ : Ω → ℂ}, MemLp F₀ ⊤ μ → MemLp F₁ ⊤ μ →
      ∫ p, F₀ p.1 * F₁ p.2 ∂ρ = ∫ y, μ[F₀ | m] y * μ[F₁ | m] y ∂μ) :
    ρ = relProdMeasure μ hm := by
  have hprob : IsProbabilityMeasure (relProdMeasure μ hm) :=
    isProbabilityMeasure_relProdMeasure μ hm
  refine Measure.ext_prod fun {B₁ B₂} hB₁ hB₂ ↦ ?_
  have hmem (B : Set Ω) (hB : MeasurableSet B) : MemLp (B.indicator (1 : Ω → ℂ)) ⊤ μ :=
    memLp_top_of_bound (stronglyMeasurable_const.indicator hB).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ B <;> simp [hy])
  have hint (τ : Measure (Ω × Ω)) :
      ∫ p, B₁.indicator (1 : Ω → ℂ) p.1 * B₂.indicator 1 p.2 ∂τ =
        ((τ (B₁ ×ˢ B₂)).toReal : ℂ) := by
    rw [show (fun p : Ω × Ω ↦ B₁.indicator (1 : Ω → ℂ) p.1 * B₂.indicator 1 p.2) =
        (B₁ ×ˢ B₂).indicator (fun _ ↦ (1 : ℂ)) by
      ext p; by_cases hp₁ : p.1 ∈ B₁ <;> by_cases hp₂ : p.2 ∈ B₂ <;> simp [hp₁, hp₂],
      integral_indicator_const (1 : ℂ) (hB₁.prod hB₂)]
    simp [Measure.real]
  have heq := (hρ (hmem B₁ hB₁) (hmem B₂ hB₂)).trans
    (integral_mul_relProdMeasure μ hm ((hmem B₁ hB₁).mono_exponent le_top)
      ((hmem B₂ hB₂).mono_exponent le_top)).symm
  rw [hint ρ, hint (relProdMeasure μ hm)] at heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (Complex.ofReal_injective heq)

theorem measurePreserving_swap_relProdMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) :
    MeasurePreserving Prod.swap (relProdMeasure μ hm) (relProdMeasure μ hm) := by
  have hprob : IsProbabilityMeasure (relProdMeasure μ hm) :=
    isProbabilityMeasure_relProdMeasure μ hm
  have hfin : IsFiniteMeasure (Measure.map Prod.swap (relProdMeasure μ hm)) :=
    Measure.isFiniteMeasure_map _ _
  refine ⟨measurable_swap, eq_relProdMeasure_of_integral_mul μ hm _ fun {F₀ F₁} hF₀ hF₁ ↦ ?_⟩
  have hmap1 : MeasurePreserving Prod.fst (Measure.map Prod.swap (relProdMeasure μ hm)) μ :=
    ⟨measurable_fst, by
      rw [Measure.map_map measurable_fst measurable_swap]
      exact map_snd_relProdMeasure μ hm⟩
  have hmap2 : MeasurePreserving Prod.snd (Measure.map Prod.swap (relProdMeasure μ hm)) μ :=
    ⟨measurable_snd, by
      rw [Measure.map_map measurable_snd measurable_swap]
      exact map_fst_relProdMeasure μ hm⟩
  have hint : Integrable (fun p : Ω × Ω ↦ F₀ p.1 * F₁ p.2)
      (Measure.map Prod.swap (relProdMeasure μ hm)) :=
    ((hF₀.comp_measurePreserving hmap1).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
      ((hF₁.comp_measurePreserving hmap2).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤))
  rw [integral_map measurable_swap.aemeasurable hint.aestronglyMeasurable]
  simp_rw [Prod.fst_swap, Prod.snd_swap, mul_comm (F₀ _)]
  rw [integral_mul_relProdMeasure μ hm (hF₁.mono_exponent le_top) (hF₀.mono_exponent le_top)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)

theorem measurePreserving_prodMap_relProdMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T) :
    MeasurePreserving (Prod.map T T) (relProdMeasure μ hm.le) (relProdMeasure μ hm.le) := by
  have hprob : IsProbabilityMeasure (relProdMeasure μ hm.le) :=
    isProbabilityMeasure_relProdMeasure μ hm.le
  have hmProd : Measurable (Prod.map T T) := T.measurable.prodMap T.measurable
  have hfin : IsFiniteMeasure (Measure.map (Prod.map T T) (relProdMeasure μ hm.le)) :=
    Measure.isFiniteMeasure_map _ _
  refine ⟨hmProd, eq_relProdMeasure_of_integral_mul μ hm.le _ fun {F₀ F₁} hF₀ hF₁ ↦ ?_⟩
  have hmp {π : Ω × Ω → Ω} (hπ : Measurable π) (hcomm : π ∘ Prod.map T T = T ∘ π)
      (hmapπ : Measure.map π (relProdMeasure μ hm.le) = μ) :
      MeasurePreserving π (Measure.map (Prod.map T T) (relProdMeasure μ hm.le)) μ :=
    ⟨hπ, by
      rw [Measure.map_map hπ hmProd, hcomm, ← Measure.map_map T.measurable hπ, hmapπ, hT.map_eq]⟩
  have hF0m := (hF₀.comp_measurePreserving
    (hmp measurable_fst rfl (map_fst_relProdMeasure μ hm.le))).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hF1m := (hF₁.comp_measurePreserving
    (hmp measurable_snd rfl (map_snd_relProdMeasure μ hm.le))).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  have hmap : ∫ p, F₀ p.1 * F₁ p.2 ∂Measure.map (Prod.map T T) (relProdMeasure μ hm.le) =
      ∫ p, (F₀ ∘ T) p.1 * (F₁ ∘ T) p.2 ∂relProdMeasure μ hm.le :=
    integral_map hmProd.aemeasurable (hF0m.integrable_mul hF1m).aestronglyMeasurable
  rw [hmap, integral_mul_relProdMeasure μ hm.le
    ((hF₀.comp_measurePreserving hT).mono_exponent le_top)
    ((hF₁.comp_measurePreserving hT).mono_exponent le_top)]
  have hae : (fun y ↦ μ[F₀ ∘ T | m] y * μ[F₁ ∘ T | m] y) =ᵐ[μ]
      fun y ↦ (fun z ↦ μ[F₀ | m] z * μ[F₁ | m] z) (T y) := by
    filter_upwards [condExp_comp_ae_eq hT hm.isFactorSubSigmaAlgebra (hF₀.integrable le_top),
      condExp_comp_ae_eq hT hm.isFactorSubSigmaAlgebra (hF₁.integrable le_top)] with y hy₀ hy₁
    exact congrArg₂ (· * ·) hy₀.symm hy₁.symm
  exact (integral_congr_ae hae).trans
    (hT.integral_comp T.measurableEmbedding (fun z ↦ μ[F₀ | m] z * μ[F₁ | m] z))

/-- Any `m`-measurable `L²(μ)` function agrees in the two coordinates almost everywhere with
respect to `relProdMeasure μ hm`. -/
theorem comp_fst_ae_eq_comp_snd_of_stronglyMeasurable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {g : Ω → ℂ} (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m] g) :
    (fun p : Ω × Ω ↦ g p.1) =ᵐ[relProdMeasure μ hm] fun p : Ω × Ω ↦ g p.2 := by
  have hg1 : MemLp (fun p : Ω × Ω ↦ g p.1) 2 (relProdMeasure μ hm) :=
    hg.comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
  have hg2 : MemLp (fun p : Ω × Ω ↦ g p.2) 2 (relProdMeasure μ hm) :=
    hg.comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm)
  have hsub : MemLp (fun p : Ω × Ω ↦ g p.1 - g p.2) 2 (relProdMeasure μ hm) := hg1.sub hg2
  have hsq_int : Integrable (fun p : Ω × Ω ↦ ‖g p.1 - g p.2‖ ^ 2) (relProdMeasure μ hm) :=
    (hsub.norm.integrable_mul hsub.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
  have hsq_zero : ∫ p, ‖g p.1 - g p.2‖ ^ 2 ∂relProdMeasure μ hm = 0 := by
    have hpt (p : Ω × Ω) :
        ((‖g p.1 - g p.2‖ ^ 2 : ℝ) : ℂ) =
          g p.1 * conj (g p.1) + g p.2 * conj (g p.2) -
            g p.1 * conj (g p.2) - conj (g p.1) * g p.2 := by
      have hmul : (g p.1 - g p.2) * conj (g p.1 - g p.2) =
          ((‖g p.1 - g p.2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [← hmul, map_sub]; ring
    have hconj : MemLp (fun x ↦ conj (g x)) 2 μ :=
      (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hg
    have hc1 : MemLp (fun p : Ω × Ω ↦ conj (g p.1)) 2 (relProdMeasure μ hm) :=
      hconj.comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
    have hc2 : MemLp (fun p : Ω × Ω ↦ conj (g p.2)) 2 (relProdMeasure μ hm) :=
      hconj.comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm)
    have hce_g : μ[g | m] = g := condExp_of_stronglyMeasurable hm hgm (hg.integrable one_le_two)
    have hce_cg : μ[fun x ↦ conj (g x) | m] = fun x ↦ conj (g x) :=
      condExp_of_stronglyMeasurable hm
        ((RCLike.conjCLE (K := ℂ)).continuous.comp_stronglyMeasurable hgm)
        (hconj.integrable one_le_two)
    have hgc_asm : AEStronglyMeasurable (fun x ↦ g x * conj (g x)) μ :=
      (hg.integrable_mul hconj).aestronglyMeasurable
    have hint1 :
        ∫ p, g p.1 * conj (g p.1) ∂relProdMeasure μ hm = ∫ x, g x * conj (g x) ∂μ := by
      have h := integral_map (μ := relProdMeasure μ hm) measurable_fst.aemeasurable
        (f := fun x ↦ g x * conj (g x)) (by rwa [map_fst_relProdMeasure μ hm])
      rw [map_fst_relProdMeasure μ hm] at h
      exact h.symm
    have hint2 :
        ∫ p, g p.2 * conj (g p.2) ∂relProdMeasure μ hm = ∫ x, g x * conj (g x) ∂μ := by
      have h := integral_map (μ := relProdMeasure μ hm) measurable_snd.aemeasurable
        (f := fun x ↦ g x * conj (g x)) (by rwa [map_snd_relProdMeasure μ hm])
      rw [map_snd_relProdMeasure μ hm] at h
      exact h.symm
    have hint3 :
        ∫ p, g p.1 * conj (g p.2) ∂relProdMeasure μ hm = ∫ x, g x * conj (g x) ∂μ := by
      rw [integral_mul_relProdMeasure μ hm hg hconj, hce_g, hce_cg]
    have hint4 :
        ∫ p, conj (g p.1) * g p.2 ∂relProdMeasure μ hm = ∫ x, g x * conj (g x) ∂μ := by
      rw [integral_mul_relProdMeasure μ hm hconj hg, hce_g, hce_cg]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have hC : ((∫ p, ‖g p.1 - g p.2‖ ^ 2 ∂relProdMeasure μ hm : ℝ) : ℂ) = 0 := by
      have hof : ∫ p, ((‖g p.1 - g p.2‖ ^ 2 : ℝ) : ℂ) ∂relProdMeasure μ hm =
          ((∫ p, ‖g p.1 - g p.2‖ ^ 2 ∂relProdMeasure μ hm : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hsq_int
      rw [← hof]
      simp_rw [hpt]
      have h11 : Integrable (fun p : Ω × Ω ↦ g p.1 * conj (g p.1)) (relProdMeasure μ hm) :=
        hg1.integrable_mul hc1
      have h22 : Integrable (fun p : Ω × Ω ↦ g p.2 * conj (g p.2)) (relProdMeasure μ hm) :=
        hg2.integrable_mul hc2
      have h12 : Integrable (fun p : Ω × Ω ↦ g p.1 * conj (g p.2)) (relProdMeasure μ hm) :=
        hg1.integrable_mul hc2
      have h21 : Integrable (fun p : Ω × Ω ↦ conj (g p.1) * g p.2) (relProdMeasure μ hm) :=
        hc1.integrable_mul hg2
      have h1122 : Integrable
          (fun p : Ω × Ω ↦ g p.1 * conj (g p.1) + g p.2 * conj (g p.2)) (relProdMeasure μ hm) :=
        h11.add h22
      have h112212 : Integrable
          (fun p : Ω × Ω ↦ g p.1 * conj (g p.1) + g p.2 * conj (g p.2) - g p.1 * conj (g p.2))
          (relProdMeasure μ hm) :=
        h1122.sub h12
      rw [integral_sub h112212 h21, integral_sub h1122 h12, integral_add h11 h22,
        hint1, hint2, hint3, hint4]
      ring
    exact Complex.ofReal_injective hC
  have hae0 : (fun p : Ω × Ω ↦ ‖g p.1 - g p.2‖ ^ 2) =ᵐ[relProdMeasure μ hm] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp
      hsq_zero
  filter_upwards [hae0] with p hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))

end RelProdMeasure

/-! ### 2. Relative Kernel Operator and Relative Weak-Mixing Dichotomy -/

section MulLpOp

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_mul_of_bdd_left {μ : Measure Ω} {p : ℝ≥0∞} {g u : Ω → ℂ} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) (hu : MemLp u p μ) :
    MemLp (fun x ↦ g x * u x) p μ :=
  (hu.norm.const_mul (max M 0)).mono' (hg_meas.mul hu.aestronglyMeasurable) <| by
    filter_upwards [hg_bdd] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (norm_nonneg _)

/-- Bounded multiplication operator $M_g : L^2(\mu) \to L^2(\mu)$ for a bounded measurable
function $g : \Omega \to \mathbb{C}$. -/
noncomputable def mulLpOp {μ : Measure Ω} {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun u :=
        (memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).toLp (fun x ↦ g x * u x)
      map_add' u v := by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp (u + v))).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).toLp _)
            ((memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp v)).toLp _),
          (memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).coeFn_toLp,
          (memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' c u := by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp (c • u))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).toLp _),
          (memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    M fun u ↦ by
      change ‖(memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).toLp (fun x ↦ g x * u x)‖ ≤
        M * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (fun x ↦ g x * u x) 2 μ ≤ ENNReal.ofReal M * eLpNorm u 2 μ := by
        have hpt : ∀ᵐ x ∂μ, ‖g x * u x‖ ≤ M * ‖u x‖ := by
          filter_upwards [hg_bdd] with x hx
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        calc eLpNorm (fun x ↦ g x * u x) 2 μ
            ≤ eLpNorm (fun x ↦ M * ‖u x‖) 2 μ :=
              eLpNorm_mono_ae_real (hg_meas.mul (Lp.aestronglyMeasurable u)) hpt
          _ = eLpNorm (fun x ↦ M • ‖u x‖) 2 μ := rfl
          _ = ‖M‖ₑ * eLpNorm (fun x ↦ ‖u x‖) 2 μ := eLpNorm_const_smul M _ _ _
          _ = ENNReal.ofReal M * eLpNorm u 2 μ := by
              rw [Real.eNorm_eq_ofReal hM, eLpNorm_norm _ (Lp.aestronglyMeasurable u)]
      calc (eLpNorm (fun x ↦ g x * u x) 2 μ).toReal
          ≤ (ENNReal.ofReal M * eLpNorm u 2 μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hle
        _ = M * (eLpNorm u 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

lemma coeFn_mulLpOp {μ : Measure Ω} {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) (u : Lp ℂ 2 μ) :
    (mulLpOp hM hg_meas hg_bdd u : Ω → ℂ) =ᵐ[μ] fun x ↦ g x * u x :=
  (memLp_mul_of_bdd_left hg_meas hg_bdd (Lp.memLp u)).coeFn_toLp

end MulLpOp

section RelKernelOp

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]

private lemma norm_integral_relKernel_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) (u v : Lp ℂ 2 μ) :
    ‖∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm‖ ≤ 1 * ‖u‖ * ‖v‖ := by
  have hu_conj : MemLp (fun x ↦ conj (u x)) 2 μ :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (Lp.memLp u)
  have hu2 : MemLp (fun p : Ω × Ω ↦ conj (u p.2)) 2 (relProdMeasure μ hm) :=
    hu_conj.comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm)
  have hv1 : MemLp (fun p : Ω × Ω ↦ v p.1) 2 (relProdMeasure μ hm) :=
    (Lp.memLp v).comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
  have hnorm_u : ‖hu2.toLp _‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    have hcomp : eLpNorm ((fun x ↦ conj (u x)) ∘ Prod.snd) 2 (relProdMeasure μ hm) =
        eLpNorm (fun x ↦ conj (u x)) 2 μ :=
      eLpNorm_comp_measurePreserving hu_conj.aestronglyMeasurable
        (measurePreserving_snd_relProdMeasure μ hm)
    exact hcomp.trans (eLpNorm_congr_norm_ae hu_conj.aestronglyMeasurable
      (Lp.aestronglyMeasurable u) (Eventually.of_forall fun x ↦ by simp))
  have hnorm_v : ‖hv1.toLp _‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v)
      (measurePreserving_fst_relProdMeasure μ hm)
  have hKu : MemLp (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2)) 2 (relProdMeasure μ hm) :=
    memLp_mul_of_bdd_left ((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable hK_meas)
      (hK_bdd.mono fun _ hp ↦ by simpa using hp) hu2
  have hpt : ∀ᵐ p ∂relProdMeasure μ hm,
      ‖conj (K p) * conj (u p.2) * v p.1‖ ≤ ‖(hu2.toLp _) p‖ * ‖(hv1.toLp _) p‖ := by
    filter_upwards [hK_bdd, hu2.coeFn_toLp, hv1.coeFn_toLp] with p hp hup hvp
    rw [hup, hvp, norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (one_mul _)) (norm_nonneg _)
  have hint_rhs : Integrable (fun p ↦ ‖(hu2.toLp _) p‖ * ‖(hv1.toLp _) p‖)
      (relProdMeasure μ hm) :=
    (Lp.memLp (hu2.toLp _)).norm.integrable_mul (Lp.memLp (hv1.toLp _)).norm
  have hcs :
      ∫ p, ‖(hu2.toLp _) p‖ * ‖(hv1.toLp _) p‖ ∂relProdMeasure μ hm ≤ ‖u‖ * ‖v‖ := by
    have hnorm_eq : ∀ w : Lp ℂ 2 (relProdMeasure μ hm),
        ‖(Lp.memLp w).norm.toLp (fun p ↦ ‖w p‖)‖ = ‖w‖ := fun w ↦ by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable w)]
    let au : Lp ℝ 2 (relProdMeasure μ hm) := (Lp.memLp (hu2.toLp _)).norm.toLp _
    let av : Lp ℝ 2 (relProdMeasure μ hm) := (Lp.memLp (hv1.toLp _)).norm.toLp _
    have hinner :
        ∫ p, ‖(hu2.toLp _) p‖ * ‖(hv1.toLp _) p‖ ∂relProdMeasure μ hm = ⟪au, av⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp (hu2.toLp _)).norm.coeFn_toLp,
        (Lp.memLp (hv1.toLp _)).norm.coeFn_toLp] with p hpu hpv
      rw [hpu, hpv, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
    rw [hinner]
    exact (real_inner_le_norm au av).trans_eq (by
      rw [hnorm_eq, hnorm_eq, hnorm_u, hnorm_v])
  calc ‖∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm‖
      ≤ ∫ p, ‖conj (K p) * conj (u p.2) * v p.1‖ ∂relProdMeasure μ hm :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p, ‖(hu2.toLp _) p‖ * ‖(hv1.toLp _) p‖ ∂relProdMeasure μ hm :=
        integral_mono_ae (hKu.integrable_mul hv1).norm hint_rhs hpt
    _ ≤ ‖u‖ * ‖v‖ := hcs
    _ = 1 * ‖u‖ * ‖v‖ := by ring

private noncomputable def relKernelForm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) :
    Lp ℂ 2 μ →L⋆[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun u :=
        { toFun v := ∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm
          map_add' v₁ v₂ := by
            have hu : MemLp (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2)) 2
                (relProdMeasure μ hm) :=
              memLp_mul_of_bdd_left
                ((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable hK_meas)
                (hK_bdd.mono fun _ hp ↦ by simpa using hp)
                (((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp'
                  (Lp.memLp u)).comp_measurePreserving
                    (measurePreserving_snd_relProdMeasure μ hm))
            have hv (w : Lp ℂ 2 μ) :
                MemLp (fun p : Ω × Ω ↦ w p.1) 2 (relProdMeasure μ hm) :=
              (Lp.memLp w).comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
            have hi1 : Integrable (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2) * v₁ p.1)
                (relProdMeasure μ hm) := hu.integrable_mul (hv v₁)
            have hi2 : Integrable (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2) * v₂ p.1)
                (relProdMeasure μ hm) := hu.integrable_mul (hv v₂)
            rw [← integral_add hi1 hi2]
            refine integral_congr_ae ?_
            have hq := (measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving
            filter_upwards [hq.ae_eq_comp (Lp.coeFn_add v₁ v₂)] with p hp
            simp only [Function.comp_apply, Pi.add_apply] at hp
            rw [hp, mul_add]
          map_smul' c v := by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            have hq := (measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving
            filter_upwards [hq.ae_eq_comp (Lp.coeFn_smul c v)] with p hp
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hp
            rw [hp]; ring }
      map_add' u₁ u₂ := by
        ext v
        have hKu (w : Lp ℂ 2 μ) : MemLp (fun p : Ω × Ω ↦ conj (K p) * conj (w p.2)) 2
            (relProdMeasure μ hm) :=
          memLp_mul_of_bdd_left
            ((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable hK_meas)
            (hK_bdd.mono fun _ hp ↦ by simpa using hp)
            (((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp'
              (Lp.memLp w)).comp_measurePreserving
                (measurePreserving_snd_relProdMeasure μ hm))
        have hv : MemLp (fun p : Ω × Ω ↦ v p.1) 2 (relProdMeasure μ hm) :=
          (Lp.memLp v).comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
        change ∫ p, conj (K p) * conj ((u₁ + u₂ : Lp ℂ 2 μ) p.2) * v p.1 ∂relProdMeasure μ hm =
          (∫ p, conj (K p) * conj (u₁ p.2) * v p.1 ∂relProdMeasure μ hm) +
            ∫ p, conj (K p) * conj (u₂ p.2) * v p.1 ∂relProdMeasure μ hm
        have hi1 : Integrable (fun p : Ω × Ω ↦ conj (K p) * conj (u₁ p.2) * v p.1)
            (relProdMeasure μ hm) := (hKu u₁).integrable_mul hv
        have hi2 : Integrable (fun p : Ω × Ω ↦ conj (K p) * conj (u₂ p.2) * v p.1)
            (relProdMeasure μ hm) := (hKu u₂).integrable_mul hv
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        have hq := (measurePreserving_snd_relProdMeasure μ hm).quasiMeasurePreserving
        filter_upwards [hq.ae_eq_comp (Lp.coeFn_add u₁ u₂)] with p hp
        simp only [Function.comp_apply, Pi.add_apply] at hp
        rw [hp, map_add]; ring
      map_smul' c u := by
        ext v
        change ∫ p, conj (K p) * conj ((c • u : Lp ℂ 2 μ) p.2) * v p.1 ∂relProdMeasure μ hm =
          conj c * ∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        have hq := (measurePreserving_snd_relProdMeasure μ hm).quasiMeasurePreserving
        filter_upwards [hq.ae_eq_comp (Lp.coeFn_smul c u)] with p hp
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hp
        rw [hp, map_mul]; ring }
    1 (norm_integral_relKernel_le μ hm hK_meas hK_bdd)

/-- Fiberwise Hilbert–Schmidt integral operator $A_K : L^2(\mu) \to L^2(\mu)$ associated to a
bounded kernel $K \in L^\infty(\mu \times_m \mu)$. -/
noncomputable def relKernelOp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  InnerProductSpace.continuousLinearMapOfBilin (relKernelForm μ hm hK_meas hK_bdd)

@[simp]
theorem inner_relKernelOp_left (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) (u v : Lp ℂ 2 μ) :
    ⟪relKernelOp μ hm hK_meas hK_bdd u, v⟫_ℂ =
      ∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm := by
  simp [relKernelOp, relKernelForm]

theorem inner_relKernelOp_right (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) (v u : Lp ℂ 2 μ) :
    ⟪v, relKernelOp μ hm hK_meas hK_bdd u⟫_ℂ =
      ∫ p, K p * conj (v p.1) * u p.2 ∂relProdMeasure μ hm := by
  rw [← inner_conj_symm, inner_relKernelOp_left, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

theorem norm_relKernelOp_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) :
    ‖relKernelOp μ hm hK_meas hK_bdd‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [show ‖relKernelOp μ hm hK_meas hK_bdd u‖ = ‖relKernelForm μ hm hK_meas hK_bdd u‖ by
    simp [relKernelOp, InnerProductSpace.continuousLinearMapOfBilin]]
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ zero_le_one _) (norm_nonneg u))

/-- Product integral formula over `relProdMeasure μ hm` for `F₀ ∈ L^∞` and `F₁ ∈ L^1`. -/
theorem integral_mul_relProdMeasure_of_top_left (μ : Measure Ω)
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {F₀ F₁ : Ω → ℂ} (hF₀ : MemLp F₀ ⊤ μ)
    (hF₁ : Integrable F₁ μ) :
    ∫ p, F₀ p.1 * F₁ p.2 ∂relProdMeasure μ hm =
      ∫ y, μ[F₀ | m] y * μ[F₁ | m] y ∂μ := by
  have hmk : IsMarkovKernel (relProdKernel μ hm) := isMarkovKernel_relProdKernel μ hm
  have hfin : IsFiniteMeasure (relProdMeasure μ hm) := isFiniteMeasure_relProdMeasure μ hm
  have hint : Integrable (fun p : Ω × Ω ↦ F₀ p.1 * F₁ p.2) (relProdMeasure μ hm) := by
    have hF₀' : MemLp (fun p : Ω × Ω ↦ F₀ p.1) ⊤ (relProdMeasure μ hm) :=
      hF₀.comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
    have hF₁' : Integrable (fun p : Ω × Ω ↦ F₁ p.2) (relProdMeasure μ hm) :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hF₁).comp_measurePreserving
          (measurePreserving_snd_relProdMeasure μ hm))
    exact (hF₁'.mul_of_top_left hF₀').congr (Eventually.of_forall fun p ↦ mul_comm _ _)
  rw [relProdMeasure_def, Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [Kernel.integral_comp hint, Kernel.const_apply]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm (hF₀.integrable le_top),
    condExp_ae_eq_integral_condExpKernel hm hF₁] with y hy₀ hy₁
  rw [Kernel.prod_apply, integral_prod_mul]
  simp only [relProdKernel, Kernel.comap_apply, id_eq, ← hy₀, ← hy₁]

/-- A Hermitian kernel ($K(y, x) = \overline{K(x, y)}$ a.e.) induces a self-adjoint operator. -/
theorem isSelfAdjoint_relKernelOp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1)
    (hK_symm : (fun p : Ω × Ω ↦ K p.swap) =ᵐ[relProdMeasure μ hm] fun p ↦ conj (K p)) :
    IsSelfAdjoint (relKernelOp μ hm hK_meas hK_bdd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪relKernelOp μ hm hK_meas hK_bdd u, v⟫_ℂ = ⟪u, relKernelOp μ hm hK_meas hK_bdd v⟫_ℂ
  rw [inner_relKernelOp_left, inner_relKernelOp_right]
  have hswap := measurePreserving_swap_relProdMeasure μ hm
  have hsw :
      ∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm =
        ∫ p, conj (K p.swap) * conj (u p.1) * v p.2 ∂relProdMeasure μ hm := by
    have h := hswap.integral_comp (MeasurableEquiv.prodComm (α := Ω) (β := Ω)).measurableEmbedding
      (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2) * v p.1)
    simpa [MeasurableEquiv.prodComm] using h.symm
  rw [hsw]
  refine integral_congr_ae ?_
  filter_upwards [hK_symm] with p hp
  rw [hp, Complex.conj_conj]

/-- A $(T \times T)$-invariant kernel induces an operator commuting with the Koopman isometry. -/
theorem commute_relKernelOp_compMeasurePreserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm.le))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm.le, ‖K p‖ ≤ 1)
    (hK_inv : (fun p : Ω × Ω ↦ K (Prod.map T T p)) =ᵐ[relProdMeasure μ hm.le] K) :
    Commute (relKernelOp μ hm.le hK_meas hK_bdd)
      (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT).toContinuousLinearMap := by
  have hTinv : MeasurePreserving (T.symm : Ω → Ω) μ μ := hT.symm T
  let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hT hTinv (Eventually.of_forall fun x ↦ by simp)
  have hU : ∀ w : Lp ℂ 2 μ, (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT) w = U w := fun w ↦ by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving w hT).trans
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hT hTinv _ w).symm
  rw [commute_iff_eq]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  change ⟪relKernelOp μ hm.le hK_meas hK_bdd
      ((Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT) u), v⟫_ℂ =
    ⟪(Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT)
      (relKernelOp μ hm.le hK_meas hK_bdd u), v⟫_ℂ
  rw [hU, hU]
  have hUadj : ⟪U (relKernelOp μ hm.le hK_meas hK_bdd u), v⟫_ℂ =
      ⟪relKernelOp μ hm.le hK_meas hK_bdd u, U.symm v⟫_ℂ := by
    rw [← U.inner_map_map (relKernelOp μ hm.le hK_meas hK_bdd u) (U.symm v),
      U.apply_symm_apply]
  rw [hUadj, inner_relKernelOp_left, inner_relKernelOp_left]
  have hTT := measurePreserving_prodMap_relProdMeasure μ hT hm
  have hmeas_eq :
      ∫ p, conj (K p) * conj (u p.2) * (U.symm v : Ω → ℂ) p.1 ∂relProdMeasure μ hm.le =
        ∫ p, conj (K (Prod.map T T p)) * conj (u (T p.2)) *
          (U.symm v : Ω → ℂ) (T p.1) ∂relProdMeasure μ hm.le := by
    have h := hTT.integral_comp (T.prodCongr T).measurableEmbedding
      (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2) * (U.symm v : Ω → ℂ) p.1)
    simpa [MeasurableEquiv.prodCongr, Prod.map] using h.symm
  rw [hmeas_eq]
  have hq1 := (measurePreserving_fst_relProdMeasure μ hm.le).quasiMeasurePreserving
  have hq2 := (measurePreserving_snd_relProdMeasure μ hm.le).quasiMeasurePreserving
  have huT : (fun p : Ω × Ω ↦ (U u : Ω → ℂ) p.2) =ᵐ[relProdMeasure μ hm.le]
      fun p ↦ u (T p.2) :=
    hq2.ae_eq_comp (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hT hTinv _ u)
  have hvT : (fun p : Ω × Ω ↦ (U.symm v : Ω → ℂ) (T p.1)) =ᵐ[relProdMeasure μ hm.le]
      fun p ↦ v p.1 := by
    have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ hT hTinv
      (Eventually.of_forall fun x ↦ by simp) v
    have h2 := hT.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [hq1.ae_eq_comp h2] with p hp
    simpa [Function.comp_apply] using hp
  refine integral_congr_ae ?_
  filter_upwards [hK_inv, huT, hvT] with p hpK hpu hpv
  rw [hpK, hpu, hpv]

/-- Commutation with the inverse Koopman isometry $U_{T^{-1}}$. -/
theorem commute_relKernelOp_compMeasurePreserving_symm (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (hm : IsInvSubSigma m T) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm.le))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm.le, ‖K p‖ ≤ 1)
    (hK_inv : (fun p : Ω × Ω ↦ K (Prod.map T T p)) =ᵐ[relProdMeasure μ hm.le] K) :
    Commute (relKernelOp μ hm.le hK_meas hK_bdd)
      (Lp.compMeasurePreservingₗᵢ ℂ (T.symm : Ω → Ω) (hT.symm T)).toContinuousLinearMap := by
  have hcomm := commute_relKernelOp_compMeasurePreserving μ hT hm hK_meas hK_bdd hK_inv
  have hTinv : MeasurePreserving (T.symm : Ω → Ω) μ μ := hT.symm T
  let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢEquiv ℂ hT hTinv (Eventually.of_forall fun x ↦ by simp)
  have hU : ∀ w : Lp ℂ 2 μ, (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT) w = U w := fun w ↦ by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving w hT).trans
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hT hTinv _ w).symm
  have hUinv : ∀ w : Lp ℂ 2 μ,
      (Lp.compMeasurePreservingₗᵢ ℂ (T.symm : Ω → Ω) hTinv) w = U.symm w := fun w ↦ by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving w hTinv).trans
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ hT hTinv _ w).symm
  rw [commute_iff_eq] at hcomm ⊢
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have happly : ∀ w, relKernelOp μ hm.le hK_meas hK_bdd (U w) =
      U (relKernelOp μ hm.le hK_meas hK_bdd w) := fun w ↦ by
    have h := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L w) hcomm
    change relKernelOp μ hm.le hK_meas hK_bdd
        ((Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT) w) =
      (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT)
        (relKernelOp μ hm.le hK_meas hK_bdd w) at h
    rwa [hU, hU] at h
  change relKernelOp μ hm.le hK_meas hK_bdd
      ((Lp.compMeasurePreservingₗᵢ ℂ (T.symm : Ω → Ω) hTinv) u) =
    (Lp.compMeasurePreservingₗᵢ ℂ (T.symm : Ω → Ω) hTinv)
      (relKernelOp μ hm.le hK_meas hK_bdd u)
  rw [hUinv, hUinv]
  apply U.injective
  rw [← happly (U.symm u), U.apply_symm_apply, U.apply_symm_apply]

/-- Multiplication by a bounded `m`-measurable function commutes with `relKernelOp`. -/
theorem commute_relKernelOp_mulLpOp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1)
    {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
    (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    Commute (relKernelOp μ hm hK_meas hK_bdd)
      (mulLpOp hM (hgm.mono hm).aestronglyMeasurable hg_bdd) := by
  have hg_meas : AEStronglyMeasurable g μ := (hgm.mono hm).aestronglyMeasurable
  have hg_lp : MemLp g 2 μ := (memLp_top_of_bound hg_meas M hg_bdd).mono_exponent le_top
  have hcg_meas : AEStronglyMeasurable (fun x ↦ conj (g x)) μ :=
    (RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable hg_meas
  have hcg_bdd : ∀ᵐ x ∂μ, ‖conj (g x)‖ ≤ M := hg_bdd.mono fun _ hx ↦ by simpa using hx
  rw [commute_iff_eq]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  change ⟪relKernelOp μ hm hK_meas hK_bdd (mulLpOp hM hg_meas hg_bdd u), v⟫_ℂ =
    ⟪mulLpOp hM hg_meas hg_bdd (relKernelOp μ hm hK_meas hK_bdd u), v⟫_ℂ
  have hadj : ⟪mulLpOp hM hg_meas hg_bdd (relKernelOp μ hm hK_meas hK_bdd u), v⟫_ℂ =
      ⟪relKernelOp μ hm hK_meas hK_bdd u, mulLpOp hM hcg_meas hcg_bdd v⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulLpOp hM hg_meas hg_bdd (relKernelOp μ hm hK_meas hK_bdd u),
      coeFn_mulLpOp hM hcg_meas hcg_bdd v] with x hx1 hx2
    simp only [RCLike.inner_apply, hx1, hx2, map_mul]
    ring
  rw [hadj, inner_relKernelOp_left, inner_relKernelOp_left]
  have hq1 := (measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving
  have hq2 := (measurePreserving_snd_relProdMeasure μ hm).quasiMeasurePreserving
  have hg12 := comp_fst_ae_eq_comp_snd_of_stronglyMeasurable μ hm hg_lp hgm
  refine integral_congr_ae ?_
  filter_upwards [hq2.ae_eq_comp (coeFn_mulLpOp hM hg_meas hg_bdd u),
    hq1.ae_eq_comp (coeFn_mulLpOp hM hcg_meas hcg_bdd v), hg12] with p hpu hpv hpg
  simp only [Function.comp_apply] at hpu hpv
  rw [hpu, hpv, hpg, map_mul]
  ring

/-- Pointwise a.e. domination of `relKernelOp u` by $\mathbb{E}[\|u\| \mid m]$. -/
theorem ae_norm_relKernelOp_le_condExp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1) (u : Lp ℂ 2 μ) :
    (fun x ↦ ‖(relKernelOp μ hm hK_meas hK_bdd u : Ω → ℂ) x‖) ≤ᵐ[μ]
      μ[fun x ↦ ‖u x‖ | m] := by
  set w : Lp ℂ 2 μ := relKernelOp μ hm hK_meas hK_bdd u
  have hint_w : Integrable (fun x ↦ ‖(w : Ω → ℂ) x‖) μ := (Lp.memLp w).norm.integrable one_le_two
  refine ae_le_of_forall_setIntegral_le hint_w integrable_condExp fun F hF _ ↦ ?_
  let wm : Ω → ℂ := (Lp.aestronglyMeasurable w).mk w
  have hwm_meas : StronglyMeasurable wm := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk
  have hwm_ae : (w : Ω → ℂ) =ᵐ[μ] wm := (Lp.aestronglyMeasurable w).ae_eq_mk
  let vfun : Ω → ℂ := F.indicator (fun x ↦ wm x / (‖wm x‖ : ℂ))
  have hv_meas : StronglyMeasurable vfun :=
    (hwm_meas.div (Complex.ofRealCLM.continuous.comp_stronglyMeasurable hwm_meas.norm)).indicator hF
  have hv_bdd : ∀ x, ‖vfun x‖ ≤ F.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ F
    · simp only [vfun, indicator_of_mem hx]
      by_cases hw0 : wm x = 0
      · simp [hw0]
      · simp [Complex.norm_real, div_self (norm_ne_zero_iff.mpr hw0)]
    · simp [vfun, indicator_of_notMem hx]
  have hv_mem : MemLp vfun 2 μ :=
    (memLp_top_of_bound hv_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (hv_bdd x).trans
        (by by_cases hx : x ∈ F <;> simp [hx]))).mono_exponent le_top
  set v : Lp ℂ 2 μ := hv_mem.toLp vfun
  have hinner_eq : ⟪w, v⟫_ℂ = ((∫ x in F, ‖(w : Ω → ℂ) x‖ ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hof : ∫ x, ((F.indicator (fun y ↦ ‖(w : Ω → ℂ) y‖) x : ℝ) : ℂ) ∂μ =
        ((∫ x in F, ‖(w : Ω → ℂ) x‖ ∂μ : ℝ) : ℂ) := by
      rw [← integral_indicator hF]
      exact Complex.ofRealCLM.integral_comp_comm (hint_w.indicator hF)
    rw [← hof]
    refine integral_congr_ae ?_
    filter_upwards [hwm_ae, hv_mem.coeFn_toLp] with x hwx hvx
    change (v : Ω → ℂ) x = vfun x at hvx
    simp only [RCLike.inner_apply, hvx]
    by_cases hx : x ∈ F
    · simp only [vfun, indicator_of_mem hx, hwx]
      by_cases hw0 : wm x = 0
      · simp [hw0]
      · have hnorm_ne : (‖wm x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
        calc wm x / (‖wm x‖ : ℂ) * conj (wm x)
            = (wm x * conj (wm x)) / (‖wm x‖ : ℂ) := by ring
          _ = ((‖wm x‖ : ℂ) ^ 2) / (‖wm x‖ : ℂ) := by rw [Complex.mul_conj']
          _ = (‖wm x‖ : ℂ) := by field_simp [hnorm_ne]
    · simp [vfun, indicator_of_notMem hx]
  have hnorm_inner : ∫ x in F, ‖(w : Ω → ℂ) x‖ ∂μ = ‖⟪w, v⟫_ℂ‖ := by
    rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg
      (setIntegral_nonneg hF fun _ _ ↦ norm_nonneg _)]
  have hKu : MemLp (fun p : Ω × Ω ↦ conj (K p) * conj (u p.2)) 2 (relProdMeasure μ hm) :=
    memLp_mul_of_bdd_left ((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable hK_meas)
      (hK_bdd.mono fun _ hp ↦ by simpa using hp)
      (((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp'
        (Lp.memLp u)).comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm))
  have hv1 : MemLp (fun p : Ω × Ω ↦ v p.1) 2 (relProdMeasure μ hm) :=
    (Lp.memLp v).comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
  have hF_mem : MemLp (F.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    (memLp_top_of_bound (stronglyMeasurable_const.indicator hF).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ F <;> simp [hx])).mono_exponent le_top
  have hF1_mem : MemLp (fun p : Ω × Ω ↦ F.indicator (fun _ ↦ (1 : ℝ)) p.1) 2
      (relProdMeasure μ hm) :=
    hF_mem.comp_measurePreserving (measurePreserving_fst_relProdMeasure μ hm)
  have hu2_mem : MemLp (fun p : Ω × Ω ↦ ‖u p.2‖) 2 (relProdMeasure μ hm) :=
    (Lp.memLp u).norm.comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm)
  have hpt : ∀ᵐ p ∂relProdMeasure μ hm,
      ‖conj (K p) * conj (u p.2) * v p.1‖ ≤
        F.indicator (fun _ ↦ (1 : ℝ)) p.1 * ‖u p.2‖ := by
    have hq1 := (measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving
    filter_upwards [hK_bdd, hq1.ae_eq_comp hv_mem.coeFn_toLp] with p hpK hpv
    simp only [Function.comp_apply] at hpv
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hpv]
    calc ‖K p‖ * ‖u p.2‖ * ‖vfun p.1‖
        ≤ 1 * ‖u p.2‖ * F.indicator (fun _ ↦ (1 : ℝ)) p.1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpK (norm_nonneg _))
            (hv_bdd p.1) (norm_nonneg _) (by positivity)
      _ = F.indicator (fun _ ↦ (1 : ℝ)) p.1 * ‖u p.2‖ := by ring
  have hce_pull :
      ∫ x, μ[F.indicator (fun _ ↦ (1 : ℝ)) | m] x * μ[fun y ↦ ‖u y‖ | m] x ∂μ =
        ∫ x in F, μ[fun y ↦ ‖u y‖ | m] x ∂μ := by
    have hmul_int : Integrable
        (fun x ↦ F.indicator (fun _ ↦ (1 : ℝ)) x * μ[fun y ↦ ‖u y‖ | m] x) μ :=
      hF_mem.integrable_mul ((Lp.memLp u).norm.condExp (by norm_num))
    have hpull : μ[fun x ↦ F.indicator (fun _ ↦ (1 : ℝ)) x * μ[fun y ↦ ‖u y‖ | m] x | m] =ᵐ[μ]
        fun x ↦ μ[F.indicator (fun _ ↦ (1 : ℝ)) | m] x * μ[fun y ↦ ‖u y‖ | m] x :=
      condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hmul_int
        (hF_mem.integrable one_le_two)
    calc ∫ x, μ[F.indicator (fun _ ↦ (1 : ℝ)) | m] x * μ[fun y ↦ ‖u y‖ | m] x ∂μ
        = ∫ x, μ[fun y ↦ F.indicator (fun _ ↦ (1 : ℝ)) y * μ[fun z ↦ ‖u z‖ | m] y | m] x ∂μ :=
          (integral_congr_ae hpull).symm
      _ = ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x * μ[fun y ↦ ‖u y‖ | m] x ∂μ := integral_condExp hm
      _ = ∫ x in F, μ[fun y ↦ ‖u y‖ | m] x ∂μ := by
          rw [← integral_indicator hF]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ F <;> simp [hx]
  calc ∫ x in F, ‖(w : Ω → ℂ) x‖ ∂μ
      = ‖⟪w, v⟫_ℂ‖ := hnorm_inner
    _ = ‖∫ p, conj (K p) * conj (u p.2) * v p.1 ∂relProdMeasure μ hm‖ := by
        rw [inner_relKernelOp_left]
    _ ≤ ∫ p, ‖conj (K p) * conj (u p.2) * v p.1‖ ∂relProdMeasure μ hm :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p, F.indicator (fun _ ↦ (1 : ℝ)) p.1 * ‖u p.2‖ ∂relProdMeasure μ hm :=
        integral_mono_ae (hKu.integrable_mul hv1).norm (hF1_mem.integrable_mul hu2_mem) hpt
    _ = ∫ x, μ[F.indicator (fun _ ↦ (1 : ℝ)) | m] x * μ[fun y ↦ ‖u y‖ | m] x ∂μ :=
        integral_mul_relProdMeasure μ hm hF_mem (Lp.memLp u).norm
    _ = ∫ x in F, μ[fun y ↦ ‖u y‖ | m] x ∂μ := hce_pull

/-- For an ergodic transformation $T$ and a zero-mean $(T \times T)$-invariant kernel $K$,
`relKernelOp` annihilates every bounded `m`-measurable function. -/
theorem relKernelOp_eq_zero_of_stronglyMeasurable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : Ergodic T μ) (hm : IsInvSubSigma m T) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm.le))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm.le, ‖K p‖ ≤ 1)
    (hK_inv : (fun p : Ω × Ω ↦ K (Prod.map T T p)) =ᵐ[relProdMeasure μ hm.le] K)
    (hK_int : ∫ p, K p ∂relProdMeasure μ hm.le = 0)
    {g : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M) (hgm : StronglyMeasurable[m] g)
    (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    relKernelOp μ hm.le hK_meas hK_bdd
      (((memLp_top_of_bound (hgm.mono hm.le).aestronglyMeasurable M hg_bdd).mono_exponent
        le_top).toLp g) = 0 := by
  let e1 : Lp ℂ 2 μ := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have he1_ae : (e1 : Ω → ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := (memLp_const (1 : ℂ)).coeFn_toLp
  have hAe1_zero : relKernelOp μ hm.le hK_meas hK_bdd e1 = 0 := by
    have hUe1 : (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving) e1 = e1 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving e1 hT.toMeasurePreserving,
        hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp he1_ae, he1_ae] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    have hcomm := commute_relKernelOp_compMeasurePreserving μ hT.toMeasurePreserving hm hK_meas
      hK_bdd hK_inv
    have hinv_op : (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving)
        (relKernelOp μ hm.le hK_meas hK_bdd e1) = relKernelOp μ hm.le hK_meas hK_bdd e1 := by
      have h := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L e1) hcomm.eq
      change relKernelOp μ hm.le hK_meas hK_bdd
        ((Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving) e1) =
        (Lp.compMeasurePreservingₗᵢ ℂ (T : Ω → Ω) hT.toMeasurePreserving)
          (relKernelOp μ hm.le hK_meas hK_bdd e1) at h
      rw [hUe1] at h
      exact h.symm
    have hae_inv :
        ((relKernelOp μ hm.le hK_meas hK_bdd e1 : Ω → ℂ) ∘ T) =ᵐ[μ]
          (relKernelOp μ hm.le hK_meas hK_bdd e1 : Ω → ℂ) := by
      have hinv' : Lp.compMeasurePreserving (T : Ω → Ω) hT.toMeasurePreserving
          (relKernelOp μ hm.le hK_meas hK_bdd e1) = relKernelOp μ hm.le hK_meas hK_bdd e1 :=
        hinv_op
      exact (Lp.coeFn_compMeasurePreserving _ hT.toMeasurePreserving).symm.trans (by rw [hinv'])
    obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable _) hae_inv
    have hc_eq : conj c = 0 := by
      have h1 : ⟪relKernelOp μ hm.le hK_meas hK_bdd e1, e1⟫_ℂ = conj c := by
        rw [L2.inner_def]
        have h2 : ∫ x, ⟪(relKernelOp μ hm.le hK_meas hK_bdd e1 : Ω → ℂ) x, e1 x⟫_ℂ ∂μ =
            ∫ _ : Ω, conj c ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hc, he1_ae] with x hx1 hx2
          simp [RCLike.inner_apply, hx1, hx2]
        rw [h2, integral_const, probReal_univ, one_smul]
      have h2 : ⟪relKernelOp μ hm.le hK_meas hK_bdd e1, e1⟫_ℂ = 0 := by
        rw [inner_relKernelOp_left]
        have hq1 := (measurePreserving_fst_relProdMeasure μ hm.le).quasiMeasurePreserving
        have hq2 := (measurePreserving_snd_relProdMeasure μ hm.le).quasiMeasurePreserving
        have h3 : ∫ p, conj (K p) * conj (e1 p.2) * e1 p.1 ∂relProdMeasure μ hm.le =
            ∫ p, conj (K p) ∂relProdMeasure μ hm.le := by
          refine integral_congr_ae ?_
          filter_upwards [hq1.ae_eq_comp he1_ae, hq2.ae_eq_comp he1_ae] with p hp1 hp2
          simp only [Function.comp_apply] at hp1 hp2
          rw [hp1, hp2]; simp
        rw [h3, integral_conj, hK_int, map_zero]
      exact h1.symm.trans h2
    have hc0 : c = 0 := (map_eq_zero (starRingEnd ℂ)).mp hc_eq
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_zero ℂ 2 μ] with x hx hz
    rw [hx, hz, const_apply, hc0]; rfl
  have hcomm_g := commute_relKernelOp_mulLpOp μ hm.le hK_meas hK_bdd hM hgm hg_bdd
  have hge1 : mulLpOp hM (hgm.mono hm.le).aestronglyMeasurable hg_bdd e1 =
      ((memLp_top_of_bound (hgm.mono hm.le).aestronglyMeasurable M hg_bdd).mono_exponent
        le_top).toLp g := by
    apply Lp.ext
    filter_upwards [coeFn_mulLpOp hM (hgm.mono hm.le).aestronglyMeasurable hg_bdd e1, he1_ae,
      ((memLp_top_of_bound (hgm.mono hm.le).aestronglyMeasurable M hg_bdd).mono_exponent
        le_top).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, mul_one, h3]
  rw [← hge1]
  have h := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L e1) hcomm_g.eq
  change relKernelOp μ hm.le hK_meas hK_bdd
      (mulLpOp hM (hgm.mono hm.le).aestronglyMeasurable hg_bdd e1) =
    mulLpOp hM (hgm.mono hm.le).aestronglyMeasurable hg_bdd
      (relKernelOp μ hm.le hK_meas hK_bdd e1) at h
  rw [h, hAe1_zero, map_zero]

/-- If $A_K$ is self-adjoint and annihilates bounded `m`-measurable functions, every image $A_K u$
has zero conditional expectation given $m$. -/
theorem condExp_relKernelOp_eq_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : Ergodic T μ) (hm : IsInvSubSigma m T) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm.le))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm.le, ‖K p‖ ≤ 1)
    (hK_symm : (fun p : Ω × Ω ↦ K p.swap) =ᵐ[relProdMeasure μ hm.le] fun p ↦ conj (K p))
    (hK_inv : (fun p : Ω × Ω ↦ K (Prod.map T T p)) =ᵐ[relProdMeasure μ hm.le] K)
    (hK_int : ∫ p, K p ∂relProdMeasure μ hm.le = 0) (u : Lp ℂ 2 μ) :
    μ[(relKernelOp μ hm.le hK_meas hK_bdd u : Ω → ℂ) | m] =ᵐ[μ] 0 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_relKernelOp μ hm.le hK_meas hK_bdd hK_symm)
  have hsym' : ∀ a b : Lp ℂ 2 μ,
      ⟪relKernelOp μ hm.le hK_meas hK_bdd a, b⟫_ℂ =
        ⟪a, relKernelOp μ hm.le hK_meas hK_bdd b⟫_ℂ := fun a b ↦ hsym a b
  have hce_zero : ∀ E : Set Ω, MeasurableSet[m] E →
      ∫ x in E, (relKernelOp μ hm.le hK_meas hK_bdd u : Ω → ℂ) x ∂μ = 0 := fun E hE ↦ by
    have hEm : StronglyMeasurable[m] (E.indicator (1 : Ω → ℂ)) :=
      stronglyMeasurable_const.indicator hE
    have hEbdd : ∀ᵐ x ∂μ, ‖E.indicator (1 : Ω → ℂ) x‖ ≤ 1 :=
      Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, Pi.one_apply, norm_one]
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
    have hE_lp : MemLp (E.indicator (1 : Ω → ℂ)) 2 μ :=
      (memLp_top_of_bound (hEm.mono hm.le).aestronglyMeasurable 1 hEbdd).mono_exponent le_top
    have hAE := relKernelOp_eq_zero_of_stronglyMeasurable μ hT hm hK_meas hK_bdd hK_inv hK_int
      zero_le_one hEm hEbdd
    have hinner0 : ⟪hE_lp.toLp _, relKernelOp μ hm.le hK_meas hK_bdd u⟫_ℂ = 0 := by
      rw [← hsym', hAE, inner_zero_left]
    rw [L2.inner_def] at hinner0
    have hint : ∫ x, ⟪(hE_lp.toLp _ : Lp ℂ 2 μ) x,
        (relKernelOp μ hm.le hK_meas hK_bdd u : Ω → ℂ) x⟫_ℂ ∂μ =
        ∫ x in E, (relKernelOp μ hm.le hK_meas hK_bdd u : Ω → ℂ) x ∂μ := by
      rw [← integral_indicator (hm.le E hE)]
      refine integral_congr_ae ?_
      filter_upwards [hE_lp.coeFn_toLp] with x hx
      rw [hx]
      by_cases h : x ∈ E <;> simp [RCLike.inner_apply, h]
    exact hint.symm.trans hinner0
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm.le
    ((Lp.memLp (relKernelOp μ hm.le hK_meas hK_bdd u)).integrable one_le_two)
    (fun _ _ _ ↦ integrableOn_zero) (fun E hE _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
  simp [hce_zero E hE]

/-- If a bounded kernel $K$ is not a.e. zero on $\mu \times_m \mu$, then $A_K \ne 0$. -/
theorem relKernelOp_ne_zero_of_ae_ne_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1)
    (hK_ne : ¬ (K =ᵐ[relProdMeasure μ hm] 0)) :
    relKernelOp μ hm hK_meas hK_bdd ≠ 0 := by
  have hprob : IsProbabilityMeasure (relProdMeasure μ hm) :=
    isProbabilityMeasure_relProdMeasure μ hm
  intro hA0
  apply hK_ne
  have hrect : ∀ B₁ B₂ : Set Ω, MeasurableSet B₁ → MeasurableSet B₂ →
      ∫ p in B₁ ×ˢ B₂, K p ∂relProdMeasure μ hm = 0 := fun B₁ B₂ hB₁ hB₂ ↦ by
    have hmem (B : Set Ω) (hB : MeasurableSet B) : MemLp (B.indicator (1 : Ω → ℂ)) 2 μ :=
      (memLp_top_of_bound (stronglyMeasurable_const.indicator hB).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ B
          · rw [indicator_of_mem hx]; exact le_of_eq norm_one
          · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one)).mono_exponent le_top
    let v₁ := (hmem B₁ hB₁).toLp _
    let v₂ := (hmem B₂ hB₂).toLp _
    have h0 : ⟪v₁, relKernelOp μ hm hK_meas hK_bdd v₂⟫_ℂ = 0 := by
      rw [hA0, zero_apply, inner_zero_right]
    rw [inner_relKernelOp_right] at h0
    rw [← integral_indicator (hB₁.prod hB₂), ← h0]
    have hq1 := (measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving
    have hq2 := (measurePreserving_snd_relProdMeasure μ hm).quasiMeasurePreserving
    refine integral_congr_ae ?_
    filter_upwards [hq1.ae_eq_comp (hmem B₁ hB₁).coeFn_toLp,
      hq2.ae_eq_comp (hmem B₂ hB₂).coeFn_toLp] with p hp1 hp2
    simp only [Function.comp_apply] at hp1 hp2
    rw [hp1, hp2]
    by_cases h1 : p.1 ∈ B₁ <;> by_cases h2 : p.2 ∈ B₂ <;> simp [h1, h2]
  have hreal_zero : ∀ f : Ω × Ω → ℝ, AEStronglyMeasurable f (relProdMeasure μ hm) →
      (∀ᵐ p ∂relProdMeasure μ hm, ‖f p‖ ≤ 1) →
      (∀ B₁ B₂ : Set Ω, MeasurableSet B₁ → MeasurableSet B₂ →
        ∫ p in B₁ ×ˢ B₂, f p ∂relProdMeasure μ hm = 0) →
      f =ᵐ[relProdMeasure μ hm] 0 := fun f hf_meas hf_bdd hf_rect ↦ by
    let fp : Ω × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (f p) 0)
    let fn : Ω × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (-f p) 0)
    have hfp_m : AEMeasurable fp (relProdMeasure μ hm) :=
      (hf_meas.aemeasurable.sup aemeasurable_const).ennreal_ofReal
    have hfn_m : AEMeasurable fn (relProdMeasure μ hm) :=
      (hf_meas.aemeasurable.neg.sup aemeasurable_const).ennreal_ofReal
    have hfp_int : Integrable (fun p ↦ max (f p) 0) (relProdMeasure μ hm) :=
      (memLp_top_of_bound (hf_meas.sup aestronglyMeasurable_const) 1
        (hf_bdd.mono fun p hp ↦ by
          change ‖max (f p) 0‖ ≤ 1
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans hp) zero_le_one)).integrable le_top
    have hfn_int : Integrable (fun p ↦ max (-f p) 0) (relProdMeasure μ hm) :=
      (memLp_top_of_bound (hf_meas.neg.sup aestronglyMeasurable_const) 1
        (hf_bdd.mono fun p hp ↦ by
          change ‖max (-f p) 0‖ ≤ 1
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans (by rwa [abs_neg])) zero_le_one)).integrable le_top
    have hfin_p : IsFiniteMeasure ((relProdMeasure μ hm).withDensity fp) :=
      isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp hfp_int.hasFiniteIntegral).ne
    have hfin_n : IsFiniteMeasure ((relProdMeasure μ hm).withDensity fn) :=
      isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp hfn_int.hasFiniteIntegral).ne
    have hwd_eq : (relProdMeasure μ hm).withDensity fp =
        (relProdMeasure μ hm).withDensity fn := by
      refine Measure.ext_prod fun {B₁ B₂} hB₁ hB₂ ↦ ?_
      have hS := hB₁.prod hB₂
      rw [withDensity_apply _ hS, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hfp_int.integrableOn
          (Eventually.of_forall fun _ ↦ le_max_right _ _),
        ← ofReal_integral_eq_lintegral_ofReal hfn_int.integrableOn
          (Eventually.of_forall fun _ ↦ le_max_right _ _)]
      congr 1
      have hsub : ∫ p in B₁ ×ˢ B₂, (max (f p) 0 - max (-f p) 0) ∂relProdMeasure μ hm = 0 := by
        have heq : (fun p ↦ max (f p) 0 - max (-f p) 0) = f := by
          ext p
          by_cases hp : 0 ≤ f p
          · simp [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
          · have hle : f p ≤ 0 := le_of_not_ge hp
            simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        rw [heq]; exact hf_rect B₁ B₂ hB₁ hB₂
      rw [integral_sub hfp_int.integrableOn hfn_int.integrableOn] at hsub
      linarith
    have hf_int : Integrable f (relProdMeasure μ hm) :=
      (memLp_top_of_bound hf_meas 1 hf_bdd).integrable le_top
    refine hf_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦ ?_
    have hEq := congrArg (fun τ : Measure (Ω × Ω) ↦ τ S) hwd_eq
    rw [withDensity_apply _ hS, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hfp_int.integrableOn
        (Eventually.of_forall fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hfn_int.integrableOn
        (Eventually.of_forall fun _ ↦ le_max_right _ _)] at hEq
    have hre : ∫ p in S, max (f p) 0 ∂relProdMeasure μ hm =
        ∫ p in S, max (-f p) 0 ∂relProdMeasure μ hm :=
      (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hS fun _ _ ↦ le_max_right _ _)
        (setIntegral_nonneg hS fun _ _ ↦ le_max_right _ _)).mp hEq
    have hsplit : ∫ p in S, f p ∂relProdMeasure μ hm =
        (∫ p in S, max (f p) 0 ∂relProdMeasure μ hm) -
          ∫ p in S, max (-f p) 0 ∂relProdMeasure μ hm := by
      rw [← integral_sub hfp_int.integrableOn hfn_int.integrableOn]
      refine setIntegral_congr_fun hS fun p _ ↦ ?_
      by_cases hp : 0 ≤ f p
      · simp [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
      · have hle : f p ≤ 0 := le_of_not_ge hp
        simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
    linarith
  have hK_int : Integrable K (relProdMeasure μ hm) :=
    (memLp_top_of_bound hK_meas 1 hK_bdd).integrable le_top
  have hre0 : (fun p ↦ Complex.re (K p)) =ᵐ[relProdMeasure μ hm] 0 :=
    hreal_zero _ (Complex.reCLM.continuous.comp_aestronglyMeasurable hK_meas)
      (hK_bdd.mono fun _ hp ↦ (Complex.abs_re_le_norm _).trans hp) fun B₁ B₂ hB₁ hB₂ ↦ by
        have h := Complex.reCLM.integral_comp_comm (hK_int.integrableOn (s := B₁ ×ˢ B₂))
        simpa [hrect B₁ B₂ hB₁ hB₂] using h
  have him0 : (fun p ↦ Complex.im (K p)) =ᵐ[relProdMeasure μ hm] 0 :=
    hreal_zero _ (Complex.imCLM.continuous.comp_aestronglyMeasurable hK_meas)
      (hK_bdd.mono fun _ hp ↦ (Complex.abs_im_le_norm _).trans hp) fun B₁ B₂ hB₁ hB₂ ↦ by
        have h := Complex.imCLM.integral_comp_comm (hK_int.integrableOn (s := B₁ ×ˢ B₂))
        simpa [hrect B₁ B₂ hB₁ hB₂] using h
  filter_upwards [hre0, him0] with p hpr hpi
  exact Complex.ext hpr hpi

/-- **Relative Bessel inequality**: for any `m`-orthonormal family $(\varphi_i)_{i < r}$ supported
on an `m`-measurable set $S$, $\sum_i \|A_K \varphi_i\|_2^2 \le \mu(S)$. -/
theorem sum_norm_sq_relKernelOp_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {K : Ω × Ω → ℂ}
    (hK_meas : AEStronglyMeasurable K (relProdMeasure μ hm))
    (hK_bdd : ∀ᵐ p ∂relProdMeasure μ hm, ‖K p‖ ≤ 1)
    {S : Set Ω} (hS : MeasurableSet[m] S) {r : ℕ} (φ : Fin r → Lp ℂ 2 μ)
    (h_orth : ∀ i j : Fin r,
      μ[fun x ↦ (φ i : Ω → ℂ) x * conj ((φ j : Ω → ℂ) x) | m] =ᵐ[μ]
        if i = j then S.indicator (1 : Ω → ℂ) else 0) :
    ∑ i : Fin r, ‖relKernelOp μ hm hK_meas hK_bdd (φ i)‖ ^ 2 ≤ μ.real S := by
  have hprob : IsProbabilityMeasure (relProdMeasure μ hm) :=
    isProbabilityMeasure_relProdMeasure μ hm
  set A := relKernelOp μ hm hK_meas hK_bdd
  have hS_m : StronglyMeasurable[m] (S.indicator (1 : Ω → ℂ)) :=
    stronglyMeasurable_const.indicator hS
  have hS_bdd : ∀ᵐ x ∂μ, ‖S.indicator (1 : Ω → ℂ) x‖ ≤ 1 :=
    Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
  have hS_lp : MemLp (S.indicator (1 : Ω → ℂ)) 2 μ :=
    (memLp_top_of_bound (hS_m.mono hm).aestronglyMeasurable 1 hS_bdd).mono_exponent le_top
  -- First show `‖A (φ i) x‖ ≤ 1` a.e. and `1_S * φ i =ᵐ φ i` and `1_S * A (φ i) =ᵐ A (φ i)`.
  have hce_sq : ∀ i : Fin r,
      μ[fun x ↦ ‖(φ i : Ω → ℂ) x‖ ^ 2 | m] =ᵐ[μ] S.indicator (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    have hint_phi : Integrable (fun x ↦ (φ i : Ω → ℂ) x * conj ((φ i : Ω → ℂ) x)) μ :=
      (Lp.memLp (φ i)).integrable_mul
        ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (Lp.memLp (φ i)))
    have hre := Complex.reCLM.comp_condExp_comm (m := m) hint_phi
    have hfun : (⇑Complex.reCLM ∘ fun x ↦ (φ i : Ω → ℂ) x * conj ((φ i : Ω → ℂ) x)) =
        fun x ↦ ‖(φ i : Ω → ℂ) x‖ ^ 2 := by
      ext x
      rw [Function.comp_apply, Complex.mul_conj', Complex.reCLM_apply, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hfun] at hre
    filter_upwards [hre, h_orth i i] with x hx1 hx2
    rw [← hx1]
    simp only [Function.comp_apply, hx2, ↓reduceIte]
    by_cases hx : x ∈ S
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have hA_bdd : ∀ i : Fin r, ∀ᵐ x ∂μ, ‖(A (φ i) : Ω → ℂ) x‖ ≤ 1 := fun i ↦ by
    have hle1 : (fun x ↦ ‖(φ i : Ω → ℂ) x‖) ≤ᵐ[μ]
        fun x ↦ (1 + ‖(φ i : Ω → ℂ) x‖ ^ 2) / 2 :=
      Eventually.of_forall fun x ↦ by nlinarith [sq_nonneg (‖(φ i : Ω → ℂ) x‖ - 1)]
    have hsq_int : Integrable (fun x ↦ ‖(φ i : Ω → ℂ) x‖ ^ 2) μ :=
      ((Lp.memLp (φ i)).norm.integrable_mul (Lp.memLp (φ i)).norm).congr
        (Eventually.of_forall fun _ ↦ (sq _).symm)
    have hmono := condExp_mono (m := m) ((Lp.memLp (φ i)).norm.integrable one_le_two)
      (((integrable_const (1 : ℝ)).add hsq_int).div_const 2) hle1
    have hlin : μ[fun x ↦ (1 + ‖(φ i : Ω → ℂ) x‖ ^ 2) / 2 | m] =ᵐ[μ]
        fun x ↦ (1 + μ[fun y ↦ ‖(φ i : Ω → ℂ) y‖ ^ 2 | m] x) / 2 := by
      have hdiv : (fun x ↦ (1 + ‖(φ i : Ω → ℂ) x‖ ^ 2) / 2) =
          (2 : ℝ)⁻¹ • ((fun _ ↦ (1 : ℝ)) + fun x ↦ ‖(φ i : Ω → ℂ) x‖ ^ 2) := by
        ext x; simp [Pi.smul_apply, Pi.add_apply]; ring
      rw [hdiv]
      refine (condExp_smul (2 : ℝ)⁻¹ _ m).trans ?_
      filter_upwards [condExp_add (integrable_const (1 : ℝ)) hsq_int m] with x hx
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hx ⊢
      rw [hx, condExp_const hm (1 : ℝ)]
      ring
    filter_upwards [ae_norm_relKernelOp_le_condExp μ hm hK_meas hK_bdd (φ i), hmono, hlin,
      hce_sq i] with x hx1 hx2 hx3 hx4
    have hbound : S.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [hx]
    have h1 : ‖(A (φ i) : Ω → ℂ) x‖ ≤ μ[fun x ↦ (1 + ‖(φ i : Ω → ℂ) x‖ ^ 2) / 2 | m] x :=
      hx1.trans hx2
    rw [hx3, hx4] at h1
    linarith
  have hphi_supp : ∀ i : Fin r,
      mulLpOp zero_le_one (hS_m.mono hm).aestronglyMeasurable hS_bdd (φ i) = φ i := fun i ↦ by
    have hsq_int : Integrable (fun x ↦ ‖(φ i : Ω → ℂ) x‖ ^ 2) μ :=
      ((Lp.memLp (φ i)).norm.integrable_mul (Lp.memLp (φ i)).norm).congr
        (Eventually.of_forall fun _ ↦ (sq _).symm)
    have hzero_sc : ∫ x in Sᶜ, ‖(φ i : Ω → ℂ) x‖ ^ 2 ∂μ = 0 := by
      rw [← setIntegral_condExp hm hsq_int hS.compl]
      refine (setIntegral_congr_ae (hm Sᶜ hS.compl)
        ((hce_sq i).mono fun x hx hxS ↦ by rw [hx, indicator_of_notMem hxS])).trans ?_
      simp
    have hae_sc : ∀ᵐ x ∂μ, x ∈ Sᶜ → ‖(φ i : Ω → ℂ) x‖ ^ 2 = 0 := by
      have h := (setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int.integrableOn).mp hzero_sc
      exact (ae_restrict_iff' (hm Sᶜ hS.compl)).mp h
    apply Lp.ext
    filter_upwards [coeFn_mulLpOp zero_le_one (hS_m.mono hm).aestronglyMeasurable hS_bdd (φ i),
      hae_sc] with x hx hsc
    rw [hx]
    by_cases h : x ∈ S
    · simp [indicator_of_mem h]
    · have h0 : (φ i : Ω → ℂ) x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hsc h))
      simp [indicator_of_notMem h, h0]
  have hA_supp : ∀ i : Fin r,
      (fun x ↦ S.indicator (1 : Ω → ℂ) x * (A (φ i) : Ω → ℂ) x) =ᵐ[μ] (A (φ i) : Ω → ℂ) := by
    intro i
    have hcomm := commute_relKernelOp_mulLpOp μ hm hK_meas hK_bdd zero_le_one hS_m hS_bdd
    have hSm' : AEStronglyMeasurable (S.indicator (1 : Ω → ℂ)) μ :=
      (hS_m.mono hm).aestronglyMeasurable
    have h1 : mulLpOp zero_le_one hSm' hS_bdd (A (φ i)) = A (φ i) := by
      have h := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ L (φ i)) hcomm.eq
      change A (mulLpOp zero_le_one hSm' hS_bdd (φ i)) =
        mulLpOp zero_le_one hSm' hS_bdd (A (φ i)) at h
      rw [hphi_supp i] at h; exact h.symm
    exact (coeFn_mulLpOp zero_le_one hSm' hS_bdd (A (φ i))).symm.trans (by rw [h1])
  have hF_mem : MemLp (fun p : Ω × Ω ↦ S.indicator (1 : Ω → ℂ) p.1 * K p) 2
      (relProdMeasure μ hm) :=
    memLp_mul_of_bdd_left (M := 1)
      ((hS_m.mono hm).aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_fst_relProdMeasure μ hm))
      (Eventually.of_forall fun p ↦ by
        by_cases h : p.1 ∈ S
        · rw [indicator_of_mem h, Pi.one_apply, norm_one]
        · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one)
      ((memLp_top_of_bound hK_meas 1 hK_bdd).mono_exponent le_top)
  let F : Lp ℂ 2 (relProdMeasure μ hm) := hF_mem.toLp _
  have hGi_mem (i : Fin r) :
      MemLp (fun p : Ω × Ω ↦ (A (φ i) : Ω → ℂ) p.1 * conj ((φ i : Ω → ℂ) p.2)) 2
        (relProdMeasure μ hm) :=
    memLp_mul_of_bdd_left
      ((Lp.aestronglyMeasurable (A (φ i))).comp_measurePreserving
        (measurePreserving_fst_relProdMeasure μ hm))
      ((measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving.ae (hA_bdd i))
      (((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp'
        (Lp.memLp (φ i))).comp_measurePreserving (measurePreserving_snd_relProdMeasure μ hm))
  let Gi (i : Fin r) : Lp ℂ 2 (relProdMeasure μ hm) := (hGi_mem i).toLp _
  let G : Lp ℂ 2 (relProdMeasure μ hm) := ∑ i : Fin r, Gi i
  have hF_norm : ‖F‖ ^ 2 ≤ μ.real S := by
    have hnorm : ‖F‖ ^ 2 = ∫ p, ‖S.indicator (1 : Ω → ℂ) p.1 * K p‖ ^ 2 ∂relProdMeasure μ hm := by
      have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F)
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      have hF_eq : (fun p ↦ ⟪(F : Ω × Ω → ℂ) p, (F : Ω × Ω → ℂ) p⟫_ℂ) =ᵐ[relProdMeasure μ hm]
          fun p ↦ ((‖S.indicator (1 : Ω → ℂ) p.1 * K p‖ ^ 2 : ℝ) : ℂ) :=
        hF_mem.coeFn_toLp.mono fun p hp ↦ by
          change (F : Ω × Ω → ℂ) p = _ at hp
          dsimp only; rw [hp, inner_self_eq_norm_sq_to_K]; simp
      have hF_sq : Integrable (fun p ↦ ‖S.indicator (1 : Ω → ℂ) p.1 * K p‖ ^ 2)
          (relProdMeasure μ hm) :=
        (hF_mem.norm.integrable_mul hF_mem.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
      rw [← hre, L2.inner_def, integral_congr_ae hF_eq,
        show (∫ p, ((‖S.indicator (1 : Ω → ℂ) p.1 * K p‖ ^ 2 : ℝ) : ℂ) ∂relProdMeasure μ hm) =
          Complex.ofRealCLM
            (∫ p, ‖S.indicator (1 : Ω → ℂ) p.1 * K p‖ ^ 2 ∂relProdMeasure μ hm) from
          Complex.ofRealCLM.integral_comp_comm hF_sq]
      rfl
    rw [hnorm]
    have hS1 : ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p.1 ∂relProdMeasure μ hm = μ.real S := by
      have haesm : AEStronglyMeasurable (S.indicator (fun _ ↦ (1 : ℝ)))
          (Measure.map Prod.fst (relProdMeasure μ hm)) := by
        rw [map_fst_relProdMeasure μ hm]
        exact (stronglyMeasurable_const.indicator (hm S hS)).aestronglyMeasurable
      have h := integral_map (μ := relProdMeasure μ hm) measurable_fst.aemeasurable haesm
      rw [map_fst_relProdMeasure μ hm, integral_indicator_const (1 : ℝ) (hm S hS),
        smul_eq_mul, mul_one] at h
      exact h.symm
    rw [← hS1]
    have hS1_int : Integrable (fun p : Ω × Ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) p.1)
        (relProdMeasure μ hm) :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr
          ((integrable_const (1 : ℝ)).indicator (hm S hS))).comp_measurePreserving
            (measurePreserving_fst_relProdMeasure μ hm))
    refine integral_mono_ae
      ((hF_mem.norm.integrable_mul hF_mem.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm))
      hS1_int ?_
    filter_upwards [hK_bdd] with p hpK
    rw [norm_mul, mul_pow]
    by_cases h : p.1 ∈ S
    · simp only [h, indicator_of_mem, Pi.one_apply, norm_one, one_pow, one_mul]
      nlinarith [norm_nonneg (K p)]
    · simp [indicator_of_notMem h]
  have hGF : ⟪G, F⟫_ℂ = ((∑ i : Fin r, ‖A (φ i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L2.inner_def]
    have hnorm_sq : ((‖A (φ i)‖ ^ 2 : ℝ) : ℂ) = ⟪A (φ i), A (φ i)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    rw [hnorm_sq, inner_relKernelOp_right]
    refine integral_congr_ae ?_
    have hq1 := (measurePreserving_fst_relProdMeasure μ hm).quasiMeasurePreserving
    filter_upwards [(hGi_mem i).coeFn_toLp, hF_mem.coeFn_toLp, hq1.ae_eq_comp (hA_supp i)]
      with p hgi hf hAs
    simp only [Function.comp_apply] at hAs
    rw [hgi, hf, RCLike.inner_apply, map_mul, Complex.conj_conj]
    have hSreal : conj (S.indicator (1 : Ω → ℂ) p.1) = S.indicator (1 : Ω → ℂ) p.1 := by
      by_cases h : p.1 ∈ S <;> simp [h]
    calc S.indicator (1 : Ω → ℂ) p.1 * K p *
          (conj ((A (φ i) : Ω → ℂ) p.1) * (φ i : Ω → ℂ) p.2)
        = K p * conj (S.indicator (1 : Ω → ℂ) p.1 * (A (φ i) : Ω → ℂ) p.1) *
          (φ i : Ω → ℂ) p.2 := by rw [map_mul, hSreal]; ring
      _ = K p * conj ((A (φ i) : Ω → ℂ) p.1) * (φ i : Ω → ℂ) p.2 := by rw [hAs]
  have hGG : ⟪G, G⟫_ℂ = ((∑ i : Fin r, ‖A (φ i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm (j : Fin r) : ⟪Gi i, Gi j⟫_ℂ = if j = i then ((‖A (φ i)‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [L2.inner_def]
      have h1 : ∫ p, ⟪(Gi i : Ω × Ω → ℂ) p, (Gi j : Ω × Ω → ℂ) p⟫_ℂ ∂relProdMeasure μ hm =
          ∫ p, ((A (φ j) : Ω → ℂ) p.1 * conj ((A (φ i) : Ω → ℂ) p.1)) *
            ((φ i : Ω → ℂ) p.2 * conj ((φ j : Ω → ℂ) p.2)) ∂relProdMeasure μ hm := by
        refine integral_congr_ae ?_
        filter_upwards [(hGi_mem i).coeFn_toLp, (hGi_mem j).coeFn_toLp] with p hpi hpj
        rw [hpi, hpj, RCLike.inner_apply, map_mul, Complex.conj_conj]; ring
      rw [h1]
      have htop : MemLp (fun x ↦ (A (φ j) : Ω → ℂ) x * conj ((A (φ i) : Ω → ℂ) x)) ⊤ μ :=
        memLp_top_of_bound ((Lp.aestronglyMeasurable (A (φ j))).mul
          ((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (A (φ i))))) 1 <| by
          filter_upwards [hA_bdd i, hA_bdd j] with x hxi hxj
          rw [norm_mul, RCLike.norm_conj]
          exact (mul_le_mul hxj hxi (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hint2 : Integrable (fun x ↦ (φ i : Ω → ℂ) x * conj ((φ j : Ω → ℂ) x)) μ :=
        (Lp.memLp (φ i)).integrable_mul
          ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' (Lp.memLp (φ j)))
      rw [integral_mul_relProdMeasure_of_top_left μ hm htop hint2]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        have heq :
            ∫ y, μ[fun x ↦ (A (φ j) : Ω → ℂ) x * conj ((A (φ j) : Ω → ℂ) x) | m] y *
                μ[fun x ↦ (φ j : Ω → ℂ) x * conj ((φ j : Ω → ℂ) x) | m] y ∂μ =
              ∫ y, μ[fun x ↦ (A (φ j) : Ω → ℂ) x * conj ((A (φ j) : Ω → ℂ) x) | m] y *
                S.indicator (1 : Ω → ℂ) y ∂μ :=
          integral_congr_ae ((h_orth j j).mono fun y hy ↦ by dsimp only; rw [hy]; simp)
        rw [heq, ← integral_mul_condExp_complex hm (htop.mono_exponent le_top) hS_lp
          hS_m.aestronglyMeasurable]
        have hnorm_sq : ((‖A (φ j)‖ ^ 2 : ℝ) : ℂ) = ⟪A (φ j), A (φ j)⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
        rw [hnorm_sq, L2.inner_def]
        refine integral_congr_ae ((hA_supp j).mono fun x hx ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply]
        calc (A (φ j) : Ω → ℂ) x * conj ((A (φ j) : Ω → ℂ) x) * S.indicator (1 : Ω → ℂ) x
            = (S.indicator (1 : Ω → ℂ) x * (A (φ j) : Ω → ℂ) x) *
                conj ((A (φ j) : Ω → ℂ) x) := by ring
          _ = (A (φ j) : Ω → ℂ) x * conj ((A (φ j) : Ω → ℂ) x) := by dsimp only at hx; rw [hx]
      · simp only [hji, ↓reduceIte]
        have hne : i ≠ j := Ne.symm hji
        have hz : (fun y ↦ μ[fun x ↦ (A (φ j) : Ω → ℂ) x * conj ((A (φ i) : Ω → ℂ) x) | m] y *
            μ[fun x ↦ (φ i : Ω → ℂ) x * conj ((φ j : Ω → ℂ) x) | m] y) =ᵐ[μ] fun _ ↦ (0 : ℂ) :=
          (h_orth i j).mono fun y hy ↦ by dsimp only; rw [hy]; simp [hne]
        rw [integral_congr_ae hz, integral_zero]
    simp_rw [hterm]; simp
  have hnonneg : 0 ≤ ‖F - G‖ ^ 2 := sq_nonneg _
  have hexp : ‖F - G‖ ^ 2 = ‖F‖ ^ 2 - 2 * Complex.re ⟪G, F⟫_ℂ + ‖G‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm F G]
    simp only [RCLike.re_to_complex, Complex.conj_re]
  have hG_norm : ‖G‖ ^ 2 = ∑ i : Fin r, ‖A (φ i)‖ ^ 2 := by
    have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) G)
    rw [hGG] at hre
    simpa [Complex.coe_algebraMap, ← Complex.ofReal_pow] using hre.symm
  have hGF_re : Complex.re ⟪G, F⟫_ℂ = ∑ i : Fin r, ‖A (φ i)‖ ^ 2 := by
    rw [hGF, Complex.ofReal_re]
  linarith

end RelKernelOp
end MeasureTheory
