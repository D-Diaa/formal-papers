module

public import PaperLib.Probability.RandomWalk.PoissonBoundary.Stationary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Martingale Construction and Existence of the Poisson Boundary

In Lean with standard axioms, Furman's martingale construction of the Poisson boundary for a
countable symmetric measured group $(\Gamma, p)$ on the compact metrizable shift space
$\mathrm{PoissonBoundarySpace}(\Gamma) = (\mathbb{N} \times \Gamma) \to [-1, 1]$, proving
ergodicity and $p$-stationarity of the boundary measure $m = (Z_\infty)_* p^{\otimes\mathbb{N}}$,
isometric surjectivity of the Poisson transform $\mathcal{P}_m$, and pathwise martingale
convergence along random walk trajectories.

## Main declarations

- `ProbabilityTheory.PoissonBoundarySpace`: the canonical compact Hausdorff second-countable
  metrizable Borel $\Gamma$-space $(\mathbb{N} \times \Gamma) \to [-1, 1]$.
- `ProbabilityTheory.walkPrefixFiltration`, `ProbabilityTheory.shiftN`,
  `ProbabilityTheory.harmonicLimit`: the natural prefix filtration, unilateral shifts on path
  space, and the almost-everywhere martingale limit of $n \mapsto h(Z_n \omega)$.
- `ProbabilityTheory.IsPoissonBoundary`: characterization of a Poisson boundary $(B, m)$ of
  $(\Gamma, p)$.
- `ProbabilityTheory.exists_poissonBoundary_space`, `ProbabilityTheory.exists_poissonBoundary`,
  `ProbabilityTheory.exists_poissonBoundary_continuousSMul`: Furman's existence theorem.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

universe u

namespace ProbabilityTheory

section Existence

/-- The canonical compact metrizable `Γ`-space `(ℕ × Γ) → [-1, 1]` carrying the Poisson boundary
of a countable symmetric measured group `(Γ, p)`. -/
@[ext]
structure PoissonBoundarySpace (Γ : Type*) where
  /-- Coordinate evaluation on `ℕ × Γ` taking values in `[-1, 1]`. -/
  toFun : ℕ × Γ → Set.Icc (-1 : ℝ) 1

namespace PoissonBoundarySpace

instance (Γ : Type*) : TopologicalSpace (PoissonBoundarySpace Γ) :=
  TopologicalSpace.induced PoissonBoundarySpace.toFun inferInstance

/-- Canonical homeomorphism between `PoissonBoundarySpace Γ` and `(ℕ × Γ) → [-1, 1]`. -/
def toFunHomeomorph (Γ : Type*) :
    PoissonBoundarySpace Γ ≃ₜ (ℕ × Γ → Set.Icc (-1 : ℝ) 1) where
  toFun := PoissonBoundarySpace.toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance (Γ : Type*) : CompactSpace (PoissonBoundarySpace Γ) :=
  (toFunHomeomorph Γ).symm.compactSpace

instance (Γ : Type*) : T2Space (PoissonBoundarySpace Γ) :=
  (toFunHomeomorph Γ).symm.t2Space

instance (Γ : Type*) [Countable Γ] : SecondCountableTopology (PoissonBoundarySpace Γ) :=
  (toFunHomeomorph Γ).isEmbedding.secondCountableTopology

instance (Γ : Type*) [Countable Γ] :
    TopologicalSpace.MetrizableSpace (PoissonBoundarySpace Γ) :=
  (toFunHomeomorph Γ).isEmbedding.metrizableSpace

instance (Γ : Type*) : MeasurableSpace (PoissonBoundarySpace Γ) :=
  borel (PoissonBoundarySpace Γ)

instance (Γ : Type*) : BorelSpace (PoissonBoundarySpace Γ) := ⟨rfl⟩

instance (Γ : Type*) : Nonempty (PoissonBoundarySpace Γ) :=
  ⟨⟨fun _ ↦ ⟨0, by norm_num⟩⟩⟩

instance (Γ : Type*) [Group Γ] : MulAction Γ (PoissonBoundarySpace Γ) where
  smul γ b := ⟨fun q ↦ b.toFun (q.1, q.2 * γ)⟩
  one_smul b := by
    rcases b with ⟨f⟩
    change PoissonBoundarySpace.mk (fun q ↦ f (q.1, q.2 * 1)) = PoissonBoundarySpace.mk f
    congr 1
    funext q
    exact congr_arg f (Prod.ext rfl (mul_one q.2))
  mul_smul γ₁ γ₂ b := by
    rcases b with ⟨f⟩
    change PoissonBoundarySpace.mk (fun q ↦ f (q.1, q.2 * (γ₁ * γ₂))) =
      PoissonBoundarySpace.mk (fun q ↦ f (q.1, (q.2 * γ₁) * γ₂))
    congr 1
    funext q
    exact congr_arg f (Prod.ext rfl (mul_assoc q.2 γ₁ γ₂).symm)

@[simp]
theorem smul_toFun {Γ : Type*} [Group Γ] (γ : Γ) (b : PoissonBoundarySpace Γ)
    (k : ℕ) (γ₀ : Γ) : (γ • b).toFun (k, γ₀) = b.toFun (k, γ₀ * γ) := rfl

instance (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] :
    ContinuousSMul Γ (PoissonBoundarySpace Γ) where
  continuous_smul := by
    rw [continuous_prod_of_discrete_left]
    intro γ
    refine continuous_induced_rng.mpr (continuous_pi fun q ↦ ?_)
    exact (continuous_apply (q.1, q.2 * γ)).comp continuous_induced_dom

instance (Γ : Type*) [Group Γ] : MeasurableConstSMul Γ (PoissonBoundarySpace Γ) where
  measurable_const_smul γ := by
    let _ : TopologicalSpace Γ := ⊥
    have : DiscreteTopology Γ := ⟨rfl⟩
    exact (continuous_const_smul γ).measurable

end PoissonBoundarySpace

section MartingaleConstruction

/-- The natural prefix filtration `ℱ_n = σ(ω_0, ..., ω_{n-1})` on `ℕ → Γ`. -/
def walkPrefixFiltration (Γ : Type*) [MeasurableSpace Γ] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Γ)) where
  seq n := MeasurableSpace.comap (fun ω : ℕ → Γ ↦ fun k : Fin n ↦ ω k) inferInstance
  mono' m n hmn := by
    intro s ⟨t, ht, hst⟩
    rw [← hst]
    have hproj : Measurable (fun f : Fin n → Γ ↦ fun k : Fin m ↦ f (Fin.castLE hmn k)) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply _
    exact ⟨_, ht.preimage hproj, rfl⟩
  le' n := (Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply (k : ℕ)).comap_le

private theorem iSup_walkPrefixFiltration_eq_pi (Γ : Type*) [MeasurableSpace Γ] :
    (⨆ n, walkPrefixFiltration Γ n) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le (walkPrefixFiltration Γ).le) ?_
  change (⨆ k : ℕ, MeasurableSpace.comap (fun ω : ℕ → Γ ↦ ω k) inferInstance) ≤ _
  refine iSup_le fun k ↦ ?_
  have hmeas : Measurable[walkPrefixFiltration Γ (k + 1)] (fun ω : ℕ → Γ ↦ ω k) := by
    have hproj : Measurable (fun f : Fin (k + 1) → Γ ↦ f ⟨k, Nat.lt_succ_self k⟩) :=
      measurable_pi_apply _
    exact hproj.comp (measurable_iff_comap_le.mpr le_rfl)
  exact hmeas.comap_le.trans (le_iSup (walkPrefixFiltration Γ) (k + 1))

private theorem measurable_walkPrefixFiltration_groupWalk {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] (n : ℕ) :
    Measurable[walkPrefixFiltration Γ n] (groupWalk n : (ℕ → Γ) → Γ) := by
  induction n with
  | zero =>
    have h0 : (groupWalk 0 : (ℕ → Γ) → Γ) = fun _ ↦ 1 := rfl
    rw [h0]
    exact measurable_const
  | succ n ih =>
    have hs : (groupWalk (n + 1) : (ℕ → Γ) → Γ) = fun ω ↦ groupWalk n ω * ω n := rfl
    rw [hs]
    have hn_meas : Measurable[walkPrefixFiltration Γ (n + 1)] (fun ω : ℕ → Γ ↦ ω n) :=
      (measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) :
        Measurable fun f : Fin (n + 1) → Γ ↦ f ⟨n, Nat.lt_succ_self n⟩).comp
        (measurable_iff_comap_le.mpr le_rfl)
    exact (measurable_of_countable (fun x : Γ × Γ ↦ x.1 * x.2)).comp
      ((ih.mono ((walkPrefixFiltration Γ).mono (Nat.le_succ n)) le_rfl).prodMk hn_meas)

/-- The `n`-step shift `ω ↦ (k ↦ ω (n + k))` on `ℕ → Γ`. -/
def shiftN {Γ : Type*} (n : ℕ) (ω : ℕ → Γ) : ℕ → Γ :=
  fun k ↦ ω (n + k)

@[simp]
theorem shiftN_apply {Γ : Type*} (n : ℕ) (ω : ℕ → Γ) (k : ℕ) :
    shiftN n ω k = ω (n + k) := rfl

@[simp]
theorem shiftN_zero {Γ : Type*} (ω : ℕ → Γ) : shiftN 0 ω = ω := by
  ext k
  simp

theorem shiftN_add {Γ : Type*} (m n : ℕ) (ω : ℕ → Γ) :
    shiftN m (shiftN n ω) = shiftN (n + m) ω := by
  ext k
  simp [shiftN, add_assoc]

theorem measurable_shiftN {Γ : Type*} [MeasurableSpace Γ] (n : ℕ) :
    Measurable (shiftN n : (ℕ → Γ) → (ℕ → Γ)) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)

theorem measurePreserving_shiftN {Γ : Type*} [MeasurableSpace Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (n : ℕ) :
    MeasurePreserving (shiftN n)
      (Measure.infinitePi fun _ : ℕ ↦ p) (Measure.infinitePi fun _ : ℕ ↦ p) :=
  ⟨measurable_shiftN n, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective n)⟩

private theorem indep_shiftN_walkPrefixFiltration {Γ : Type*} [MeasurableSpace Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (n : ℕ) :
    Indep (MeasurableSpace.pi.comap (shiftN n : (ℕ → Γ) → (ℕ → Γ)))
      (walkPrefixFiltration Γ n) (Measure.infinitePi fun _ : ℕ ↦ p) := by
  have h1 : MeasurableSpace.pi.comap (shiftN n : (ℕ → Γ) → (ℕ → Γ)) ≤
      TauCeti.Probability.blockSigma (fun i (ω : ℕ → Γ) ↦ ω i) (Set.Ici n) := by
    change MeasurableSpace.comap (shiftN n : (ℕ → Γ) → (ℕ → Γ))
      (⨆ k : ℕ, MeasurableSpace.comap (fun ω : ℕ → Γ ↦ ω k) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ → Γ) ↦ ω i) (Set.mem_Ici.mpr (Nat.le_add_right n k))).comap_le
  have h2 : walkPrefixFiltration Γ n ≤
      TauCeti.Probability.blockSigma (fun i (ω : ℕ → Γ) ↦ ω i) (Set.Iio n) :=
    (@Measurable.of_eval (ℕ → Γ) (Fin n) (fun _ ↦ Γ)
      (TauCeti.Probability.blockSigma (fun i (ω : ℕ → Γ) ↦ ω i) (Set.Iio n)) _
      (fun ω (k : Fin n) ↦ ω k) fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℕ → Γ) ↦ ω i) (Set.mem_Iio.mpr k.isLt)).comap_le
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ p) (X := fun _ (x : Γ) ↦ x) (fun _ ↦ measurable_id))
    measurable_pi_apply (@Set.Iio_disjoint_Ici ℕ _ n n le_rfl)
  exact indep_of_indep_of_le hind.symm h1 h2

private theorem martingale_harmonicWalkProcess {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (h : BoundedRightHarmonic Γ p) :
    Martingale (fun n (ω : ℕ → Γ) ↦ h (groupWalk n ω))
      (walkPrefixFiltration Γ) (Measure.infinitePi fun _ : ℕ ↦ p) := by
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  have hadp : StronglyAdapted (walkPrefixFiltration Γ) (fun n ω ↦ h (groupWalk n ω)) := fun n ↦
    ((measurable_of_countable (⇑h)).comp (measurable_walkPrefixFiltration_groupWalk n))
      |>.stronglyMeasurable
  have hint : ∀ n, Integrable (fun ω ↦ h (groupWalk n ω)) P := fun n ↦
    Integrable.of_bound ((hadp n).mono ((walkPrefixFiltration Γ).le n)).aestronglyMeasurable ‖h‖
      (ae_of_all P fun ω ↦ h.abs_apply_le_norm (groupWalk n ω))
  refine martingale_nat hadp hint fun n ↦ ?_
  have hY_meas : Measurable (fun ω : ℕ → Γ ↦ ω n) := measurable_pi_apply n
  have hY_indep : Indep (MeasurableSpace.comap (fun ω : ℕ → Γ ↦ ω n) inferInstance)
      (walkPrefixFiltration Γ n) P := by
    have hle : MeasurableSpace.comap (fun ω : ℕ → Γ ↦ ω n) inferInstance ≤
        MeasurableSpace.pi.comap (shiftN n : (ℕ → Γ) → (ℕ → Γ)) := by
      have hfac : (fun ω : ℕ → Γ ↦ ω n) = (fun ω' : ℕ → Γ ↦ ω' 0) ∘ shiftN n := by
        ext ω
        simp
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply 0).comap_le
    exact indep_of_indep_of_le_left (indep_shiftN_walkPrefixFiltration p n) hle
  have hf_sm : StronglyMeasurable (fun x : Γ × Γ ↦ h (x.1 * x.2)) :=
    (measurable_of_countable (fun x : Γ × Γ ↦ h (x.1 * x.2))).stronglyMeasurable
  have hint1 : Integrable (fun ω ↦ h (groupWalk n ω * ω n)) P := by
    simpa only [groupWalk_succ] using hint (n + 1)
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((walkPrefixFiltration Γ).le n) (measurable_walkPrefixFiltration_groupWalk n) hY_meas hY_indep
    hf_sm hint1
  have hsucc_eq : (fun ω ↦ h (groupWalk (n + 1) ω)) = (fun ω ↦ h (groupWalk n ω * ω n)) :=
    funext fun ω ↦ by rw [groupWalk_succ]
  rw [hsucc_eq]
  refine EventuallyEq.trans ?_ hcond.symm
  filter_upwards with ω
  rw [Measure.infinitePi_map_eval]
  exact (h.isRightHarmonic.apply_eq (groupWalk n ω)).symm

/-- The `ℙ`-almost everywhere martingale limit `M_∞^h` of `n ↦ h (Z_n ω)`. -/
def harmonicLimit {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (p : Measure Γ) (h : BoundedRightHarmonic Γ p) : (ℕ → Γ) → ℝ :=
  (walkPrefixFiltration Γ).limitProcess (fun n ω ↦ h (groupWalk n ω))
    (Measure.infinitePi fun _ : ℕ ↦ p)

private theorem stronglyMeasurable_harmonicLimit {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (p : Measure Γ) (h : BoundedRightHarmonic Γ p) :
    StronglyMeasurable (harmonicLimit p h) :=
  MeasureTheory.Filtration.stronglyMeasurable_limit_process'

private theorem ae_tendsto_harmonicLimit {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (h : BoundedRightHarmonic Γ p) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p),
      Tendsto (fun n ↦ h (groupWalk n ω)) atTop (𝓝 (harmonicLimit p h ω)) := by
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  have hmg := martingale_harmonicWalkProcess p h
  have hbdd : ∀ n, eLpNorm (fun ω ↦ h (groupWalk n ω)) 1 P ≤ ENNReal.ofReal ‖h‖ := by
    intro n
    refine (eLpNorm_le_of_ae_bound
      ((hmg.stronglyAdapted n).mono ((walkPrefixFiltration Γ).le n)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ h.abs_apply_le_norm (groupWalk n ω))).trans ?_
    simp
  exact hmg.submartingale.ae_tendsto_limitProcess ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)

private theorem ae_abs_harmonicLimit_le {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (h : BoundedRightHarmonic Γ p) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p), |harmonicLimit p h ω| ≤ ‖h‖ := by
  filter_upwards [ae_tendsto_harmonicLimit p h] with ω hω
  have hmem : ∀ n, h (groupWalk n ω) ∈ Set.Icc (-‖h‖) ‖h‖ := fun n ↦
    abs_le.mp (h.abs_apply_le_norm (groupWalk n ω))
  exact abs_le.mpr (isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall hmem))

private theorem ae_eq_condExp_harmonicLimit {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (h : BoundedRightHarmonic Γ p) (n : ℕ) :
    (fun ω ↦ h (groupWalk n ω)) =ᵐ[Measure.infinitePi fun _ : ℕ ↦ p]
      (Measure.infinitePi fun _ : ℕ ↦ p)[harmonicLimit p h | walkPrefixFiltration Γ n] := by
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  have hmg := martingale_harmonicWalkProcess p h
  let g : ℕ → (ℕ → Γ) → ℝ := fun k ω ↦ h (groupWalk k ω)
  let M : ℝ≥0 := ⟨‖h‖ + 1, by linarith [h.norm_nonneg']⟩
  have hunif : UniformIntegrable g 1 P := by
    refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun k ↦ ((hmg.stronglyAdapted k).mono ((walkPrefixFiltration Γ).le k)).aestronglyMeasurable)
      fun ε _ ↦ ⟨M, fun k ↦ ?_⟩
    have hemp : {ω : ℕ → Γ | M ≤ ‖g k ω‖₊} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, not_le]
      exact lt_of_le_of_lt (h.abs_apply_le_norm (groupWalk k ω)) (lt_add_one ‖h‖)
    rw [hemp, Set.indicator_empty]
    simp
  exact hmg.ae_eq_condExp_limitProcess hunif n

private theorem harmonicLimit_smul {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (c : ℝ) (h : BoundedRightHarmonic Γ p) :
    harmonicLimit p (c • h) =ᵐ[Measure.infinitePi fun _ : ℕ ↦ p] c • harmonicLimit p h := by
  filter_upwards [ae_tendsto_harmonicLimit p (c • h), ae_tendsto_harmonicLimit p h]
    with ω h1 h2
  exact tendsto_nhds_unique h1 (h2.const_mul c)

private theorem harmonicLimit_shift {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] (h : BoundedRightHarmonic Γ p) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p),
      harmonicLimit p h ω = harmonicLimit p (h.leftTranslate (ω 0)) (shiftN 1 ω) := by
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  have hγ : ∀ γ₀ : Γ, ∀ᵐ ω ∂P,
      ω 0 = γ₀ → harmonicLimit p h ω = harmonicLimit p (h.leftTranslate γ₀) (shiftN 1 ω) := by
    intro γ₀
    have hshift_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (h.leftTranslate γ₀) (groupWalk n (shiftN 1 ω)))
        atTop (𝓝 (harmonicLimit p (h.leftTranslate γ₀) (shiftN 1 ω))) :=
      (measurePreserving_shiftN p 1).quasiMeasurePreserving.ae
        (ae_tendsto_harmonicLimit p (h.leftTranslate γ₀))
    filter_upwards [ae_tendsto_harmonicLimit p h, hshift_ae] with ω hω1 hω2 h0
    have h1' : Tendsto (fun n ↦ h (groupWalk (n + 1) ω)) atTop (𝓝 (harmonicLimit p h ω)) :=
      hω1.comp (tendsto_add_atTop_nat 1)
    have h2' : Tendsto (fun n ↦ h (groupWalk (n + 1) ω)) atTop
        (𝓝 (harmonicLimit p (h.leftTranslate γ₀) (shiftN 1 ω))) := by
      refine hω2.congr' ?_
      filter_upwards with n
      simp only [BoundedRightHarmonic.leftTranslate_apply]
      rw [show n + 1 = 1 + n by omega, groupWalk_add 1 n ω]
      have hw1 : groupWalk 1 ω = ω 0 := by simp
      rw [hw1, h0]
      rfl
    exact tendsto_nhds_unique h1' h2'
  rw [← ae_all_iff] at hγ
  filter_upwards [hγ] with ω hω
  exact hω (ω 0) rfl

private theorem separableSpace_lp_path (Γ : Type*) [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p] :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (Measure.infinitePi fun _ : ℕ ↦ p)) := by
  let b : Set (Set (ℕ → Γ)) := Set.range fun q : ℕ × Γ ↦ {ω : ℕ → Γ | ω q.1 = q.2}
  have hpi_eq : (MeasurableSpace.pi : MeasurableSpace (ℕ → Γ)) =
      MeasurableSpace.generateFrom b := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change (⨆ n : ℕ, MeasurableSpace.comap (fun ω : ℕ → Γ ↦ ω n) inferInstance) ≤ _
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨t, _, rfl⟩
      have hunion : (fun ω : ℕ → Γ ↦ ω n) ⁻¹' t =
          ⋃ γ ∈ t, {ω : ℕ → Γ | ω n = γ} := by
        ext ω
        simp
      rw [hunion]
      exact MeasurableSet.biUnion (Set.to_countable t) fun γ _ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨(n, γ), rfl⟩
    · rintro _ ⟨⟨n, γ⟩, rfl⟩
      exact (measurable_pi_apply n : Measurable fun ω : ℕ → Γ ↦ ω n) (MeasurableSet.singleton γ)
  have : MeasurableSpace.CountablyGenerated (ℕ → Γ) := ⟨⟨b, Set.countable_range _, hpi_eq⟩⟩
  have : IsSeparable (Measure.infinitePi fun _ : ℕ ↦ p) := isSeparable_of_sigmaFinite _
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

private theorem ae_shift_iterate_eq {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (p : Measure Γ) [IsProbabilityMeasure p]
    {Z_inf : (ℕ → Γ) → PoissonBoundarySpace Γ}
    (hstep : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p),
      Z_inf ω = (ω 0) • Z_inf (shiftN 1 ω)) (n : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p),
      Z_inf ω = groupWalk n ω • Z_inf (shiftN n ω) := by
  induction n with
  | zero =>
    filter_upwards with ω
    simp
  | succ n ih =>
    have hshift_ih := (measurePreserving_shiftN p 1).quasiMeasurePreserving.ae ih
    filter_upwards [hstep, hshift_ih] with ω h0 hn
    rw [h0, hn, ← mul_smul, show n + 1 = 1 + n by omega, groupWalk_add 1 n ω, shiftN_add n 1 ω]
    have hw1 : groupWalk 1 ω = ω 0 := by simp
    rw [hw1]
    rfl

end MartingaleConstruction

section BoundaryPredicateAndExistence

/-- Predicate characterizing a Poisson boundary `(B, m)` of `(Γ, p)`: `m` is an ergodic
`p`-stationary probability measure on `B`, the Poisson transform
`Lp ℝ ⊤ m → BoundedRightHarmonic Γ p` is a surjective linear isometry, and every countable family in
`Lp ℝ ⊤ m` converges along random walk paths `Z_n ω` to a boundary map `Z_∞ ω` pushing `p^{⊗ℕ}`
forward to `m`. -/
def IsPoissonBoundary {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] (p : Measure Γ) (m : Measure B) : Prop :=
  IsErgodicStationaryMeasure p m ∧
    (∀ f : Lp ℝ ⊤ m, IsRightHarmonic p (poissonTransform m f) ∧
      (∃ C : ℝ, ∀ γ : Γ, |poissonTransform m f γ| ≤ C) ∧
      (⨆ γ : Γ, |poissonTransform m f γ|) = ‖f‖) ∧
    (∀ h : BoundedRightHarmonic Γ p, ∃ f : Lp ℝ ⊤ m, poissonTransform m f = h) ∧
    (∀ 𝒜 : Set (Lp ℝ ⊤ m), 𝒜.Countable →
      ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B),
        MeasurableSet Ω₀ ∧
        (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
        Measurable Z_inf ∧
        Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m ∧
        ∀ ω ∈ Ω₀, ∀ f ∈ 𝒜,
          Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop (𝓝 (f (Z_inf ω))))

theorem isPoissonBoundary_def {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] (p : Measure Γ) (m : Measure B) :
    IsPoissonBoundary p m =
      (IsErgodicStationaryMeasure p m ∧
        (∀ f : Lp ℝ ⊤ m, IsRightHarmonic p (poissonTransform m f) ∧
          (∃ C : ℝ, ∀ γ : Γ, |poissonTransform m f γ| ≤ C) ∧
          (⨆ γ : Γ, |poissonTransform m f γ|) = ‖f‖) ∧
        (∀ h : BoundedRightHarmonic Γ p, ∃ f : Lp ℝ ⊤ m, poissonTransform m f = h) ∧
        (∀ 𝒜 : Set (Lp ℝ ⊤ m), 𝒜.Countable →
          ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B),
            MeasurableSet Ω₀ ∧
            (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
            Measurable Z_inf ∧
            Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m ∧
            ∀ ω ∈ Ω₀, ∀ f ∈ 𝒜,
              Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop
                (𝓝 (f (Z_inf ω))))) := rfl

@[simp, grind =]
theorem isPoissonBoundary_iff {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] (p : Measure Γ) (m : Measure B) :
    IsPoissonBoundary p m ↔
      IsErgodicStationaryMeasure p m ∧
        (∀ f : Lp ℝ ⊤ m, IsRightHarmonic p (poissonTransform m f) ∧
          (∃ C : ℝ, ∀ γ : Γ, |poissonTransform m f γ| ≤ C) ∧
          (⨆ γ : Γ, |poissonTransform m f γ|) = ‖f‖) ∧
        (∀ h : BoundedRightHarmonic Γ p, ∃ f : Lp ℝ ⊤ m, poissonTransform m f = h) ∧
        (∀ 𝒜 : Set (Lp ℝ ⊤ m), 𝒜.Countable →
          ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B),
            MeasurableSet Ω₀ ∧
            (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
            Measurable Z_inf ∧
            Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m ∧
            ∀ ω ∈ Ω₀, ∀ f ∈ 𝒜,
              Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop
                (𝓝 (f (Z_inf ω)))) := Iff.rfl

theorem IsPoissonBoundary.isErgodicStationaryMeasure {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] {p : Measure Γ} {m : Measure B}
    (h : IsPoissonBoundary p m) : IsErgodicStationaryMeasure p m := h.1

theorem IsPoissonBoundary.isStationaryActionMeasure {Γ B : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSpace B] [MulAction Γ B] {p : Measure Γ} {m : Measure B}
    (h : IsPoissonBoundary p m) : IsStationaryActionMeasure p m := h.1.isStationaryMeasure

/-- The Poisson transform as a surjective linear isometric equivalence
`Lp ℝ ⊤ m ≃ₗᵢ[ℝ] BoundedRightHarmonic Γ p` on a Poisson boundary `(B, m)`. -/
def IsPoissonBoundary.poissonTransformEquiv {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [MeasurableSpace B] [MulAction Γ B] [MeasurableConstSMul Γ B]
    {p : Measure Γ} (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {m : Measure B} (h : IsPoissonBoundary p m) :
    Lp ℝ ⊤ m ≃ₗᵢ[ℝ] BoundedRightHarmonic Γ p :=
  LinearIsometryEquiv.ofSurjective
    (poissonTransformLI hsym hgen h.1.isStationaryMeasure fun f ↦ (h.2.1 f).2.2.ge)
    (fun y ↦ by
      obtain ⟨f, hf⟩ := h.2.2.1 y
      exact ⟨f, BoundedRightHarmonic.ext fun γ ↦ congr_fun hf γ⟩)

@[simp]
theorem IsPoissonBoundary.poissonTransformEquiv_apply {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [MeasurableSpace B] [MulAction Γ B] [MeasurableConstSMul Γ B]
    {p : Measure Γ} (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {m : Measure B} (h : IsPoissonBoundary p m) (f : Lp ℝ ⊤ m) (γ : Γ) :
    h.poissonTransformEquiv hsym hgen f γ = poissonTransform m f γ := rfl

/-- Boundary convergence along a countable sequence of bounded Borel functions `f : ℕ → B → ℝ`. -/
theorem IsPoissonBoundary.ae_tendsto_poissonTransform_seq {Γ B : Type*} [Group Γ]
    [MeasurableSpace Γ] [MeasurableSpace B] [MulAction Γ B]
    {p : Measure Γ} {m : Measure B} (h : IsPoissonBoundary p m) (f : ℕ → B → ℝ)
    (hf_meas : ∀ k, Measurable (f k)) (hf_bdd : ∀ k, ∃ C : ℝ, ∀ b : B, |f k b| ≤ C) :
    ∃ (Ω₀ : Set (ℕ → Γ)) (Z_inf : (ℕ → Γ) → B),
      MeasurableSet Ω₀ ∧
      (Measure.infinitePi fun _ : ℕ ↦ p) Ω₀ᶜ = 0 ∧
      Measurable Z_inf ∧
      Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m ∧
      ∀ k : ℕ, ∃ fk : Lp ℝ ⊤ m, (⇑fk) =ᵐ[m] f k ∧
        ∀ ω ∈ Ω₀,
          Tendsto (fun n ↦ poissonTransform m fk (groupWalk n ω)) atTop (𝓝 (f k (Z_inf ω))) := by
  have : IsProbabilityMeasure m := h.1.isStationaryMeasure.isProbabilityMeasure_right
  let F : ℕ → Lp ℝ ⊤ m := fun k ↦
    (MemLp.of_bound (hf_meas k).aestronglyMeasurable
      (hf_bdd k).choose (ae_of_all _ (hf_bdd k).choose_spec)).toLp (f k)
  obtain ⟨Ω₁, Z_inf, hΩ₁m, hΩ₁c, hZm, hZmap, hconv⟩ :=
    h.2.2.2 (Set.range F) (Set.countable_range F)
  have hnull_k : ∀ k : ℕ,
      (Measure.infinitePi fun _ : ℕ ↦ p) {ω | F k (Z_inf ω) ≠ f k (Z_inf ω)} = 0 := by
    intro k
    have hae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p), F k (Z_inf ω) = f k (Z_inf ω) := by
      have hae_m : ∀ᵐ b ∂(Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p)),
          F k b = f k b := by
        rw [hZmap]
        exact MemLp.coeFn_toLp _
      exact ae_of_ae_map hZm.aemeasurable hae_m
    exact ae_iff.mp hae
  let N_bad : Set (ℕ → Γ) := ⋃ k : ℕ, {ω | F k (Z_inf ω) ≠ f k (Z_inf ω)}
  have hN_bad_null : (Measure.infinitePi fun _ : ℕ ↦ p) N_bad = 0 :=
    measure_iUnion_null hnull_k
  obtain ⟨N_sup, hsub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hN_bad_null
  refine ⟨Ω₁ ∩ N_supᶜ, Z_inf, hΩ₁m.inter hN_meas.compl, ?_, hZm, hZmap, fun k ↦
    ⟨F k, MemLp.coeFn_toLp _, fun ω hω ↦ ?_⟩⟩
  · rw [Set.compl_inter, compl_compl]
    exact measure_union_null hΩ₁c hN_null
  · have hconv_k := hconv ω hω.1 (F k) ⟨k, rfl⟩
    have heq_k : F k (Z_inf ω) = f k (Z_inf ω) := by
      by_contra hne
      exact hω.2 (hsub (Set.mem_iUnion.mpr ⟨k, hne⟩))
    simpa only [heq_k] using hconv_k

theorem norm_le_poissonTransform_of_ae_tendsto {Γ B : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [MeasurableSpace B] [MulAction Γ B] [MeasurableConstSMul Γ B]
    {p : Measure Γ} (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p)
    {m : Measure B} (hm : IsStationaryActionMeasure p m)
    {Z_inf : (ℕ → Γ) → B} (hZm : Measurable Z_inf)
    (hZmap : Measure.map Z_inf (Measure.infinitePi fun _ : ℕ ↦ p) = m)
    (f : Lp ℝ ⊤ m)
    (hconv : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p),
      Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop (𝓝 (f (Z_inf ω)))) :
    ‖f‖ ≤ ‖poissonTransformCLM hsym hgen hm f‖ := by
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure_right
  let clm := poissonTransformCLM hsym hgen hm f
  have hae_P : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ p), |f (Z_inf ω)| ≤ ‖clm‖ := by
    filter_upwards [hconv] with ω hω
    have hmem : ∀ n, poissonTransform m f (groupWalk n ω) ∈ Set.Icc (-‖clm‖) ‖clm‖ :=
      fun n ↦ abs_le.mp (clm.abs_apply_le_norm (groupWalk n ω))
    exact abs_le.mpr (isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall hmem))
  have hmeas_bad : MeasurableSet {b : B | ¬ |f b| ≤ ‖clm‖} :=
    (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const).compl
  have hae_m : ∀ᵐ b ∂m, |f b| ≤ ‖clm‖ := by
    have hzero : m {b : B | ¬ |f b| ≤ ‖clm‖} = 0 := by
      nth_rw 1 [← hZmap]
      rw [Measure.map_apply hZm hmeas_bad]
      exact ae_iff.mp hae_P
    exact ae_iff.mpr hzero
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg clm) ?_
  refine eLpNormEssSup_le_of_ae_bound ?_
  simpa [Real.norm_eq_abs] using hae_m

/-- Existence of the Poisson boundary on `PoissonBoundarySpace Γ`. -/
theorem exists_poissonBoundary_space
    (Γ : Type*) [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p]
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p) :
    ∃ m : Measure (PoissonBoundarySpace Γ), IsPoissonBoundary p m := by
  let P : Measure (ℕ → Γ) := Measure.infinitePi (fun _ : ℕ ↦ p)
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 P) := separableSpace_lp_path Γ p
  let Φ_lim : BoundedRightHarmonic Γ p → Lp ℝ 2 P := fun h ↦
    (MemLp.of_bound (stronglyMeasurable_harmonicLimit p h).aestronglyMeasurable ‖h‖
      (ae_abs_harmonicLimit_le p h)).toLp (harmonicLimit p h)
  have hΦ_coe : ∀ h : BoundedRightHarmonic Γ p, Φ_lim h =ᵐ[P] harmonicLimit p h := fun h ↦
    MemLp.coeFn_toLp _
  let S : Set (Lp ℝ 2 P) := {u | ∃ h : BoundedRightHarmonic Γ p, ‖h‖ ≤ 1 ∧ u = Φ_lim h}
  have hS_ne : S.Nonempty := ⟨Φ_lim 0, 0, by simp, rfl⟩
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq S
  let g₀ : ℕ → BoundedRightHarmonic Γ p := fun k ↦ (u k).2.choose
  have hg₀_norm : ∀ k : ℕ, ‖g₀ k‖ ≤ 1 := fun k ↦ (u k).2.choose_spec.1
  have hg₀_eq : ∀ k : ℕ, (u k : Lp ℝ 2 P) = Φ_lim (g₀ k) := fun k ↦ (u k).2.choose_spec.2
  let g : ℕ → Γ → BoundedRightHarmonic Γ p := fun k γ₀ ↦ (g₀ k).leftTranslate γ₀
  let Z_inf : (ℕ → Γ) → PoissonBoundarySpace Γ := fun ω ↦
    ⟨fun q ↦ Set.projIcc (-1 : ℝ) 1 (by norm_num) (harmonicLimit p (g q.1 q.2) ω)⟩
  have hZ_meas : Measurable Z_inf := by
    rw [← (PoissonBoundarySpace.toFunHomeomorph Γ).measurableEmbedding.measurable_comp_iff]
    refine measurable_pi_iff.mpr fun q ↦ ?_
    exact (continuous_projIcc (a := (-1 : ℝ)) (b := 1) (h := by norm_num)).measurable.comp
      (stronglyMeasurable_harmonicLimit p (g q.1 q.2)).measurable
  let m : Measure (PoissonBoundarySpace Γ) := P.map Z_inf
  have : IsProbabilityMeasure m :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hZ_step : ∀ᵐ ω ∂P, Z_inf ω = (ω 0) • Z_inf (shiftN 1 ω) := by
    have hq : ∀ q : ℕ × Γ, ∀ᵐ ω ∂P,
        (Z_inf ω).toFun q = ((ω 0) • Z_inf (shiftN 1 ω)).toFun q := by
      rintro ⟨k, γ₀⟩
      filter_upwards [harmonicLimit_shift p (g k γ₀)] with ω hω
      simp only [Z_inf, PoissonBoundarySpace.smul_toFun]
      have htr : (g k γ₀).leftTranslate (ω 0) = g k (γ₀ * ω 0) :=
        ((g₀ k).leftTranslate_mul γ₀ (ω 0)).symm
      rw [hω, htr]
    rw [← ae_all_iff] at hq
    filter_upwards [hq] with ω hω
    exact PoissonBoundarySpace.ext (funext hω)
  have hprod : P.map (fun ω ↦ (ω 0, Z_inf (shiftN 1 ω))) = p.prod m := by
    have h0_meas : Measurable[walkPrefixFiltration Γ 1] (fun ω : ℕ → Γ ↦ ω 0) :=
      (measurable_pi_apply (0 : Fin 1) : Measurable fun f : Fin 1 → Γ ↦ f 0).comp
        (measurable_iff_comap_le.mpr le_rfl)
    have hs_meas : Measurable[MeasurableSpace.pi.comap (shiftN 1 : (ℕ → Γ) → (ℕ → Γ))]
        (Z_inf ∘ shiftN 1) := hZ_meas.comp (measurable_iff_comap_le.mpr le_rfl)
    have hind : IndepFun (fun ω : ℕ → Γ ↦ ω 0) (Z_inf ∘ shiftN 1) P :=
      indep_of_indep_of_le (indep_shiftN_walkPrefixFiltration p 1).symm
        h0_meas.comap_le hs_meas.comap_le
    change P.map (fun ω ↦ (ω 0, (Z_inf ∘ shiftN 1) ω)) = p.prod m
    rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (hZ_meas.comp (measurable_shiftN 1)).aemeasurable,
      Measure.infinitePi_map_eval,
      ← Measure.map_map hZ_meas (measurable_shiftN 1),
      (measurePreserving_shiftN p 1).map_eq]
  have hm_stat : IsStationaryActionMeasure p m := by
    refine Dynamics.isStationaryMeasure_iff.mpr ⟨inferInstance, inferInstance, fun E hE ↦ ?_⟩
    rw [Measure.map_apply hZ_meas hE]
    have hpre_ae : (Z_inf ⁻¹' E : Set (ℕ → Γ)) =ᵐ[P]
        {ω | (ω 0) • Z_inf (shiftN 1 ω) ∈ E} := by
      filter_upwards [hZ_step] with ω hω
      simp [hω]
    rw [measure_congr hpre_ae]
    have hact_meas : Measurable (fun x : Γ × PoissonBoundarySpace Γ ↦ x.1 • x.2) :=
      measurable_smul_prod_of_countable
    have hset : {ω : ℕ → Γ | (ω 0) • Z_inf (shiftN 1 ω) ∈ E} =
        (fun ω ↦ (ω 0, Z_inf (shiftN 1 ω))) ⁻¹'
          ((fun x : Γ × PoissonBoundarySpace Γ ↦ x.1 • x.2) ⁻¹' E) := rfl
    have hmap_e : (P.map fun ω ↦ (ω 0, Z_inf (shiftN 1 ω)))
        ((fun x : Γ × PoissonBoundarySpace Γ ↦ x.1 • x.2) ⁻¹' E) =
        P ((fun ω ↦ (ω 0, Z_inf (shiftN 1 ω))) ⁻¹'
          ((fun x : Γ × PoissonBoundarySpace Γ ↦ x.1 • x.2) ⁻¹' E)) :=
      Measure.map_apply ((measurable_pi_apply 0).prodMk (hZ_meas.comp (measurable_shiftN 1)))
        (hE.preimage hact_meas)
    rw [hset, ← hmap_e, hprod, Measure.prod_apply (hE.preimage hact_meas)]
    rfl
  have hm_erg : IsErgodicStationaryMeasure p m := by
    refine Dynamics.isStationaryErgodicMeasure_iff.mpr ⟨hm_stat, fun E hE hae ↦ ?_⟩
    let A : Set (ℕ → Γ) := Z_inf ⁻¹' E
    have hA_meas : MeasurableSet A := hE.preimage hZ_meas
    have hA_shift : (A : Set (ℕ → Γ)) =ᵐ[P] shiftN 1 ⁻¹' A := by
      let act : Γ × PoissonBoundarySpace Γ → PoissonBoundarySpace Γ := fun x ↦ x.1 • x.2
      have hact_meas : Measurable act := measurable_smul_prod_of_countable
      let D : Set (Γ × PoissonBoundarySpace Γ) := {x | (act x ∈ E) ↔ (x.2 ∈ E)}
      have hD_eq : D = ((act ⁻¹' E) ∩ (Set.univ ×ˢ E)) ∪
          ((act ⁻¹' E)ᶜ ∩ (Set.univ ×ˢ Eᶜ)) := by
        ext ⟨γ, b⟩
        simp only [D, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff, Set.mem_preimage]
        tauto
      have hD_meas : MeasurableSet D := by
        rw [hD_eq]
        exact ((hE.preimage hact_meas).inter (MeasurableSet.univ.prod hE)).union
          ((hE.preimage hact_meas).compl.inter (MeasurableSet.univ.prod hE.compl))
      have hDc_null : (p.prod m) Dᶜ = 0 := by
        rw [Measure.prod_apply hD_meas.compl]
        have hslice : ∀ γ : Γ, Prod.mk γ ⁻¹' Dᶜ =
            symmDiff ((fun b : PoissonBoundarySpace Γ ↦ γ • b) ⁻¹' E) E := by
          intro γ
          ext b
          simp only [D, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
            Set.mem_symmDiff, act]
          tauto
        simp_rw [hslice]
        have hae_null : ∀ᵐ γ ∂p,
            m (symmDiff ((fun b : PoissonBoundarySpace Γ ↦ γ • b) ⁻¹' E) E) = 0 := by
          filter_upwards [hae] with γ hγ
          exact measure_symmDiff_eq_zero_iff.mpr hγ
        exact lintegral_eq_zero_of_ae_eq_zero hae_null
      have hΦ_ae : ∀ᵐ ω ∂P, (ω 0, Z_inf (shiftN 1 ω)) ∈ D := by
        rw [ae_iff]
        have hpre : {ω : ℕ → Γ | ¬ (ω 0, Z_inf (shiftN 1 ω)) ∈ D} =
            (fun ω ↦ (ω 0, Z_inf (shiftN 1 ω))) ⁻¹' Dᶜ := rfl
        have hmap_d : (P.map fun ω ↦ (ω 0, Z_inf (shiftN 1 ω))) Dᶜ =
            P ((fun ω ↦ (ω 0, Z_inf (shiftN 1 ω))) ⁻¹' Dᶜ) :=
          Measure.map_apply ((measurable_pi_apply 0).prodMk
            (hZ_meas.comp (measurable_shiftN 1))) hD_meas.compl
        rw [hpre, ← hmap_d, hprod, hDc_null]
      filter_upwards [hZ_step, hΦ_ae] with ω hstep_ω hD_ω
      simp only [A, Set.mem_preimage, D, Set.mem_ofPred_eq, act] at hD_ω ⊢
      rw [hstep_ω]
      exact hD_ω
    have herg_shift := Measure.ergodic_shift_infinitePi_const p
    have hshift_eq : TauCeti.Probability.shift Γ = shiftN 1 := by
      funext ω k
      rw [TauCeti.Probability.shift_apply ω k, shiftN_apply, add_comm]
    rw [hshift_eq] at herg_shift
    rcases herg_shift.quasiErgodic.ae_empty_or_univ hA_meas.nullMeasurableSet hA_shift.symm
      with h0 | h1
    · left
      rw [Measure.map_apply hZ_meas hE, measure_congr h0, measure_empty]
    · right
      rw [Measure.map_apply hZ_meas hE, measure_congr h1, measure_univ]
  have hcond_id : ∀ (F : PoissonBoundarySpace Γ → ℝ), Measurable F → (∃ C : ℝ, ∀ b, |F b| ≤ C) →
      ∀ n : ℕ, P[F ∘ Z_inf | walkPrefixFiltration Γ n] =ᵐ[P]
        fun ω ↦ ∫ b, F (groupWalk n ω • b) ∂m := by
    intro F hF_meas ⟨C, hC⟩ n
    have hZ_n := ae_shift_iterate_eq p hZ_step n
    have hcomp_ae : (F ∘ Z_inf) =ᵐ[P] fun ω ↦ F (groupWalk n ω • Z_inf (shiftN n ω)) := by
      filter_upwards [hZ_n] with ω hω
      simp [hω]
    refine (condExp_congr_ae hcomp_ae).trans ?_
    have hY_meas : Measurable (Z_inf ∘ shiftN n) := hZ_meas.comp (measurable_shiftN n)
    have hY_indep : Indep
        (MeasurableSpace.comap (Z_inf ∘ shiftN n) inferInstance)
        (walkPrefixFiltration Γ n) P := by
      have hle : MeasurableSpace.comap (Z_inf ∘ shiftN n) inferInstance ≤
          MeasurableSpace.pi.comap (shiftN n : (ℕ → Γ) → (ℕ → Γ)) := by
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hZ_meas.comap_le
      exact indep_of_indep_of_le_left (indep_shiftN_walkPrefixFiltration p n) hle
    have hf_sm : StronglyMeasurable (fun x : Γ × PoissonBoundarySpace Γ ↦ F (x.1 • x.2)) :=
      (hF_meas.comp measurable_smul_prod_of_countable).stronglyMeasurable
    have hint_n : Integrable (fun ω ↦ F (groupWalk n ω • Z_inf (shiftN n ω))) P :=
      Integrable.of_bound
        ((hF_meas.comp measurable_smul_prod_of_countable).comp
          ((measurable_groupWalk n).prodMk hY_meas)).aestronglyMeasurable
        C (ae_of_all P fun ω ↦ hC _)
    have hres := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      ((walkPrefixFiltration Γ).le n) (measurable_walkPrefixFiltration_groupWalk n) hY_meas hY_indep
      hf_sm hint_n
    have hmap_Y : P.map (Z_inf ∘ shiftN n) = m := by
      rw [← Measure.map_map hZ_meas (measurable_shiftN n), (measurePreserving_shiftN p n).map_eq]
    simpa only [hmap_Y, Function.comp_apply] using hres
  have hcond_lp : ∀ (f : Lp ℝ ⊤ m) (n : ℕ),
      P[f ∘ Z_inf | walkPrefixFiltration Γ n] =ᵐ[P]
        fun ω ↦ poissonTransform m f (groupWalk n ω) := by
    intro f n
    let F : PoissonBoundarySpace Γ → ℝ := fun b ↦ max (-‖f‖) (min ‖f‖ (f b))
    have hF_meas : Measurable F :=
      measurable_const.max (measurable_const.min (Lp.stronglyMeasurable f).measurable)
    have hF_bdd : ∀ b, |F b| ≤ ‖f‖ := by
      intro b
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg f)) (min_le_left _ _)⟩
    have hfF_m : (⇑f) =ᵐ[m] F := by
      filter_upwards [ae_abs_le_norm_lp m f] with b hb
      rw [abs_le] at hb
      simp only [F, min_eq_right hb.2, max_eq_right hb.1]
    have hfF_P : (f ∘ Z_inf) =ᵐ[P] (F ∘ Z_inf) := by
      have h1 : ∀ᵐ b ∂(P.map Z_inf), f b = F b := hfF_m
      exact ae_of_ae_map hZ_meas.aemeasurable h1
    refine (condExp_congr_ae hfF_P).trans ?_
    refine (hcond_id F hF_meas ⟨‖f‖, hF_bdd⟩ n).trans ?_
    filter_upwards with ω
    simp only [poissonTransform_apply]
    exact integral_congr_ae
      ((hm_stat.quasiMeasurePreserving hsym hgen (groupWalk n ω)).ae_eq_comp hfF_m.symm)
  have hconv_all : ∀ f : Lp ℝ ⊤ m, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop (𝓝 (f (Z_inf ω))) := by
    intro f
    have hint_f : Integrable (f ∘ Z_inf) P := by
      have hae_P : ∀ᵐ ω ∂P, |f (Z_inf ω)| ≤ ‖f‖ := by
        have h1 : ∀ᵐ b ∂(P.map Z_inf), |f b| ≤ ‖f‖ := ae_abs_le_norm_lp m f
        exact ae_of_ae_map hZ_meas.aemeasurable h1
      exact Integrable.of_bound
        ((Lp.stronglyMeasurable f).measurable.comp hZ_meas).aestronglyMeasurable ‖f‖ hae_P
    have hsm_sup : StronglyMeasurable[⨆ n, walkPrefixFiltration Γ n] (f ∘ Z_inf) := by
      rw [iSup_walkPrefixFiltration_eq_pi]
      exact ((Lp.stronglyMeasurable f).measurable.comp hZ_meas).stronglyMeasurable
    have hlevy := hint_f.tendsto_ae_condExp hsm_sup
    have hcond_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
        P[f ∘ Z_inf | walkPrefixFiltration Γ n] ω = poissonTransform m f (groupWalk n ω) :=
      ae_all_iff.mpr (hcond_lp f)
    filter_upwards [hlevy, hcond_all] with ω hω_lim hω_eq
    exact hω_lim.congr hω_eq
  have hsurj : ∀ h : BoundedRightHarmonic Γ p, ∃ f : Lp ℝ ⊤ m, poissonTransform m f = h := by
    intro h
    have hZ_mp : MeasurePreserving Z_inf P m := ⟨hZ_meas, rfl⟩
    let compLp := Lp.compMeasurePreservingₗᵢ ℝ Z_inf hZ_mp (E := ℝ) (p := 2)
    have hclosed : IsClosed (Set.range compLp) :=
      compLp.isometry.antilipschitzWith.isClosed_range compLp.isometry.uniformContinuous
    have hgen_mem : ∀ k : ℕ, Φ_lim (g₀ k) ∈ Set.range compLp := by
      intro k
      let πk : PoissonBoundarySpace Γ → ℝ := fun b ↦ (b.toFun (k, 1) : ℝ)
      have hπk_meas : Measurable πk :=
        ((continuous_subtype_val : Continuous fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ)).comp
          ((continuous_apply (k, (1 : Γ))).comp
            (continuous_induced_dom :
              Continuous (PoissonBoundarySpace.toFun (Γ := Γ))))).measurable
      have hπk_bdd : ∀ b, |πk b| ≤ 1 := by
        intro b
        have hb := (b.toFun (k, 1)).2
        exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
      let fk : Lp ℝ 2 m :=
        (MemLp.of_bound hπk_meas.aestronglyMeasurable 1 (ae_of_all m hπk_bdd)).toLp πk
      refine ⟨fk, ?_⟩
      ext1
      refine (Lp.coeFn_compMeasurePreserving fk hZ_mp).trans ?_
      refine EventuallyEq.trans ?_ (hΦ_coe (g₀ k)).symm
      have hae_fk : ∀ᵐ ω ∂P, fk (Z_inf ω) = πk (Z_inf ω) :=
        ae_of_ae_map hZ_meas.aemeasurable (MemLp.coeFn_toLp _)
      filter_upwards [hae_fk, ae_abs_harmonicLimit_le p (g₀ k)] with ω hfk_ω hbdd_ω
      dsimp only [Function.comp_apply]
      rw [hfk_ω]
      simp only [πk, Z_inf, g]
      rw [(g₀ k).leftTranslate_one]
      have hle1 : harmonicLimit p (g₀ k) ω ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp (hbdd_ω.trans (hg₀_norm k))
      rw [Set.coe_projIcc, min_eq_right hle1.2, max_eq_right hle1.1]
    have hmem_range : Φ_lim h ∈ Set.range compLp := by
      by_cases h0 : ‖h‖ = 0
      · have heq0 : h = 0 := by
          ext γ
          exact abs_nonpos_iff.mp (h0 ▸ h.abs_apply_le_norm γ)
        subst heq0
        refine ⟨0, ?_⟩
        rw [map_zero]
        ext1
        have h0_lim : harmonicLimit p 0 =ᵐ[P] 0 := by
          filter_upwards [ae_tendsto_harmonicLimit p 0] with ω hω
          exact tendsto_nhds_unique hω tendsto_const_nhds
        exact (Lp.coeFn_zero ℝ 2 P).trans (h0_lim.symm.trans (hΦ_coe 0).symm)
      · have hpos : 0 < ‖h‖ := lt_of_le_of_ne h.norm_nonneg' (Ne.symm h0)
        let h₁ : BoundedRightHarmonic Γ p := ‖h‖⁻¹ • h
        have hh₁_norm : ‖h₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ h0]
        have hh₁_S : Φ_lim h₁ ∈ S := ⟨h₁, hh₁_norm, rfl⟩
        have hh₁_cl : Φ_lim h₁ ∈ closure (Set.range fun k ↦ Φ_lim (g₀ k)) := by
          have hsub_cl : S ⊆ closure (Set.range fun k ↦ Φ_lim (g₀ k)) := by
            intro y hy
            have hy_cl := hu_dense.closure_eq ▸ Set.mem_univ (⟨y, hy⟩ : S)
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hy_cl ε hε
            rw [Subtype.dist_eq, hg₀_eq k] at hk
            exact ⟨Φ_lim (g₀ k), ⟨k, rfl⟩, hk⟩
          exact hsub_cl hh₁_S
        have hh₁_range : Φ_lim h₁ ∈ Set.range compLp :=
          hclosed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hgen_mem) hh₁_cl
        obtain ⟨f₁, hf₁⟩ := hh₁_range
        refine ⟨‖h‖ • f₁, ?_⟩
        rw [map_smul, hf₁]
        ext1
        refine (Lp.coeFn_smul ‖h‖ (Φ_lim h₁)).trans ?_
        filter_upwards [hΦ_coe h₁, hΦ_coe h, harmonicLimit_smul p ‖h‖ h₁] with ω ha hb hc
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb hc ⊢
        rw [hb, ha, ← hc, smul_smul, mul_inv_cancel₀ h0, one_smul]
    obtain ⟨f₂, hf₂⟩ := hmem_range
    have hf₂_ae : (f₂ ∘ Z_inf) =ᵐ[P] harmonicLimit p h := by
      have h1 : compLp f₂ =ᵐ[P] f₂ ∘ Z_inf := Lp.coeFn_compMeasurePreserving f₂ hZ_mp
      rw [hf₂] at h1
      exact h1.symm.trans (hΦ_coe h)
    have hmeas_bad : MeasurableSet {b : PoissonBoundarySpace Γ | ¬ |f₂ b| ≤ ‖h‖} :=
      (measurableSet_le (Lp.stronglyMeasurable f₂).measurable.norm measurable_const).compl
    have hf₂_bdd : ∀ᵐ b ∂m, |f₂ b| ≤ ‖h‖ := by
      rw [ae_iff, Measure.map_apply hZ_meas hmeas_bad]
      have hae_P : ∀ᵐ ω ∂P, |f₂ (Z_inf ω)| ≤ ‖h‖ := by
        filter_upwards [hf₂_ae, ae_abs_harmonicLimit_le p h] with ω heq hle
        rw [show f₂ (Z_inf ω) = (f₂ ∘ Z_inf) ω from rfl, heq]
        exact hle
      exact ae_iff.mp hae_P
    let f : Lp ℝ ⊤ m :=
      (MemLp.of_bound (Lp.stronglyMeasurable f₂).aestronglyMeasurable ‖h‖ hf₂_bdd).toLp f₂
    refine ⟨f, funext fun γ ↦ ?_⟩
    have hf_ae : (f ∘ Z_inf) =ᵐ[P] harmonicLimit p h := by
      have h1 : ∀ᵐ b ∂(P.map Z_inf), f b = f₂ b := MemLp.coeFn_toLp _
      have h2 : (f ∘ Z_inf) =ᵐ[P] (f₂ ∘ Z_inf) := ae_of_ae_map hZ_meas.aemeasurable h1
      exact h2.trans hf₂_ae
    obtain ⟨n, _, hpos⟩ := exists_pos_prob_groupWalk_eq hsym hgen γ
    have heq_n : (fun ω ↦ poissonTransform m f (groupWalk n ω)) =ᵐ[P]
        fun ω ↦ h (groupWalk n ω) := by
      refine (hcond_lp f n).symm.trans ?_
      refine (condExp_congr_ae hf_ae).trans ?_
      exact (ae_eq_condExp_harmonicLimit p h n).symm
    have hinter : ({ω : ℕ → Γ | groupWalk n ω = γ} ∩
        {ω : ℕ → Γ | poissonTransform m f (groupWalk n ω) = h (groupWalk n ω)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : {ω : ℕ → Γ | groupWalk n ω = γ} ⊆
          {ω : ℕ → Γ | ¬ poissonTransform m f (groupWalk n ω) = h (groupWalk n ω)} := by
        intro ω hω hne
        exact Set.eq_empty_iff_forall_notMem.mp hempty ω ⟨hω, hne⟩
      exact hpos (le_antisymm ((measure_mono hsub).trans (ae_iff.mp heq_n).le) zero_le)
    obtain ⟨ω, hω1, hω2⟩ := hinter
    change groupWalk n ω = γ at hω1
    change poissonTransform m f (groupWalk n ω) = h (groupWalk n ω) at hω2
    rw [hω1] at hω2
    exact hω2
  refine ⟨m, hm_erg, fun f ↦ ?_, hsurj, fun 𝒜 h𝒜 ↦ ?_⟩
  · refine ⟨isRightHarmonic_poissonTransform hsym hgen hm_stat f,
      ⟨‖f‖, abs_poissonTransform_le hsym hgen hm_stat f⟩, ?_⟩
    exact le_antisymm (norm_poissonTransformCLM_le hsym hgen hm_stat f)
      (norm_le_poissonTransform_of_ae_tendsto hsym hgen hm_stat hZ_meas rfl f (hconv_all f))
  · have hae_𝒜 : ∀ᵐ ω ∂P, ∀ f ∈ 𝒜,
        Tendsto (fun n ↦ poissonTransform m f (groupWalk n ω)) atTop (𝓝 (f (Z_inf ω))) :=
      (ae_ball_iff h𝒜).mpr fun f _ ↦ hconv_all f
    obtain ⟨N, hsub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_𝒜)
    refine ⟨Nᶜ, Z_inf, hN_meas.compl, by simpa using hN_null, hZ_meas, rfl, fun ω hω f hf ↦ ?_⟩
    by_contra hnot
    exact hω (hsub (by push Not; exact ⟨f, hf, hnot⟩))

/-- **Furman's Poisson Boundary Existence Theorem**: for every countable symmetric measured group
`(Γ, p)`, there exists a compact metrizable `Γ`-space `B` with a measurable `Γ`-action and an
ergodic `p`-stationary Borel probability measure `m` on `B` satisfying `IsPoissonBoundary p m`. -/
theorem exists_poissonBoundary
    {Γ : Type u} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p]
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (_ : CompactSpace B) (_ : T2Space B)
      (_ : SecondCountableTopology B) (_ : TopologicalSpace.MetrizableSpace B)
      (_ : MeasurableSpace B) (_ : BorelSpace B)
      (_ : MulAction Γ B) (_ : MeasurableConstSMul Γ B) (m : Measure B),
      IsPoissonBoundary p m := by
  obtain ⟨m, hm⟩ := exists_poissonBoundary_space Γ p hsym hgen
  exact ⟨PoissonBoundarySpace Γ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, m, hm⟩

/-- **Furman's Poisson Boundary Existence Theorem** (with continuous `Γ`-action for a discrete
topological group `Γ`). -/
theorem exists_poissonBoundary_continuousSMul
    {Γ : Type u} [Group Γ] [Countable Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (p : Measure Γ) [IsProbabilityMeasure p]
    (hsym : IsSymmetricMeasure p) (hgen : IsGeneratingMeasure Γ p) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (_ : CompactSpace B) (_ : T2Space B)
      (_ : SecondCountableTopology B) (_ : TopologicalSpace.MetrizableSpace B)
      (_ : MeasurableSpace B) (_ : BorelSpace B)
      (_ : MulAction Γ B) (_ : ContinuousSMul Γ B) (m : Measure B),
      IsPoissonBoundary p m := by
  obtain ⟨m, hm⟩ := exists_poissonBoundary_space Γ p hsym hgen
  exact ⟨PoissonBoundarySpace Γ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, m, hm⟩

end BoundaryPredicateAndExistence

end Existence

end ProbabilityTheory

end

end
