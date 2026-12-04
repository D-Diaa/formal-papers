module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Conditional Mutual Information, Chain Rules, and Markov-Kernel Data Processing

This module develops general measure-theoretic conditional mutual information on arbitrary
measurable spaces via conditional kernels and relative entropy, the exact `ℝ≥0∞`-valued chain rule
for mutual information, the Markov-kernel data processing inequality (including conditional
independence / Markov-chain inequalities), a bridge to finite-alphabet real-valued conditional
mutual information `InformationTheory.condMutualInfoRVReal`, and explicit non-vacuity witnesses on
`Bool × Bool × Bool`.

## Main declarations

* `ProbabilityTheory.Kernel.measurable_mutualInfo`: measurability of $x \mapsto I(\kappa(x))$ for
  a finite kernel into a binary product when the source is countable or the target is countably
  generated.
* `InformationTheory.condMutualInfoKernel`, `InformationTheory.condMutualInfoKernel_def`,
  `InformationTheory.condMutualInfoKernel_eq_klDiv`: conditional mutual information
  $I(\mu; \kappa) = \int^- I(\kappa(x))\,d\mu(x)$ of a kernel $\kappa : \alpha \leadsto \beta
  \times \gamma$ under $\mu$ and its joint relative-entropy identity
  $D(\mu \otimes_m \kappa \Vert \mu \otimes_m (\kappa_1 \times_k \kappa_2))$.
* `InformationTheory.condMutualInfoJoint`, `InformationTheory.condMutualInfoJoint_def`,
  `InformationTheory.condMutualInfoJoint_eq_klDiv`, `InformationTheory.condMutualInfoJoint_zero`,
  `InformationTheory.condMutualInfoJoint_swap`, `InformationTheory.condMutualInfoJoint_eq_zero_iff`,
  `InformationTheory.condMutualInfoJoint_eq_zero_iff_ae`,
  `InformationTheory.condMutualInfoJoint_eq_zero_iff_kernelIndepFun`: conditional mutual
  information $I(\rho) = I(\rho_1; \rho_{\cdot \mid 1})$ of a finite measure $\rho$ on $\alpha
  \times (\beta \times \gamma)$ with standard Borel $\beta \times \gamma$, symmetry, and
  vanishing criteria.
* `InformationTheory.condMutualInfoJointRV`, `InformationTheory.condMutualInfoJointRV_def`,
  `InformationTheory.condMutualInfoJointRV_comm`,
  `InformationTheory.condMutualInfoJointRV_eq_klDiv`,
  `InformationTheory.condMutualInfoJointRV_eq_zero_iff`,
  `InformationTheory.condMutualInfoJointRV_eq_zero_iff_ae_condDistrib`,
  `InformationTheory.condMutualInfoJointRV_eq_zero_iff_condIndepFun`,
  `InformationTheory.toReal_condMutualInfoJointRV_eq_condMutualInfoRVReal`: random-variable
  conditional mutual information $I_P(Y; Z \mid X)$, symmetry, conditional independence
  characterization (`ProbabilityTheory.CondIndepFun`), and equivalence with
  `InformationTheory.condMutualInfoRVReal` on finite spaces.
* `InformationTheory.mutualInfo_pair_eq_add_condMutualInfoJoint`,
  `InformationTheory.mutualInfoRV_pair_eq_add_condMutualInfoJointRV`,
  `InformationTheory.mutualInfoRV_pair_left_eq_add_condMutualInfoJointRV`: monotonicity on
  arbitrary measurable spaces and the exact chain rule
  $I(Y; (X, Z)) = I(X; Y) + I(Y; Z \mid X)$.
* `InformationTheory.mutualInfo_comp_le`, `InformationTheory.mutualInfo_comp_right_le`,
  `InformationTheory.mutualInfo_comp_left_le`, `InformationTheory.mutualInfo_compProd_fst_snd_le`,
  `InformationTheory.mutualInfo_compProd_thd_snd_le`,
  `InformationTheory.mutualInfo_compProd_snd_thd_le`,
  `InformationTheory.mutualInfo_fst_thd_le_fst_snd_of_condKernel_eq`,
  `InformationTheory.mutualInfo_fst_thd_le_snd_thd_of_condKernel_eq`,
  `InformationTheory.mutualInfoRV_le_and_le_of_condIndepFun`: two-sided and one-sided
  Markov-kernel data processing inequalities on arbitrary measurable spaces and Markov-chain
  corollaries.
* `InformationTheory.markovChainBoolMeasure`, `InformationTheory.xorCouplingBoolMeasure`,
  `InformationTheory.exists_nontrivial_condMutualInfoJoint_witnesses`: explicit `Bool × Bool × Bool`
  witnesses for Markov chains and XOR couplings.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- For a finite kernel `κ : Kernel α (β × γ)` with `α` countable or `β × γ` countably generated,
the fiberwise mutual information map `x ↦ InformationTheory.mutualInfo (κ x)` is measurable. -/
@[fun_prop]
theorem measurable_mutualInfo (κ : Kernel α (β × γ))
    [MeasurableSpace.CountableOrCountablyGenerated α (β × γ)] [IsFiniteKernel κ] :
    Measurable fun x ↦ InformationTheory.mutualInfo (κ x) := by
  have hfun : (fun x ↦ InformationTheory.mutualInfo (κ x)) =
      fun x ↦ InformationTheory.klDiv (κ x) ((fst κ ×ₖ snd κ) x) := by
    ext x
    rw [InformationTheory.mutualInfo_def, prod_apply, fst_apply, snd_apply]
    rfl
  rw [hfun]
  exact measurable_klDiv κ (fst κ ×ₖ snd κ)

end ProbabilityTheory.Kernel

namespace InformationTheory

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

section CondMutualInfo

variable {α β γ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace Ω]

/-- **Kernel conditional mutual information** $I(\mu; \kappa) = \int^- I(\kappa(x))\,d\mu(x)$ of a
kernel $\kappa : \alpha \leadsto \beta \times \gamma$ against a base measure $\mu$ on $\alpha$. -/
noncomputable def condMutualInfoKernel (μ : Measure α) (κ : Kernel α (β × γ)) : ℝ≥0∞ :=
  ∫⁻ x, mutualInfo (κ x) ∂μ

/-- Definitional unfolding of `condMutualInfoKernel` as `∫⁻ x, mutualInfo (κ x) ∂μ`. -/
theorem condMutualInfoKernel_def (μ : Measure α) (κ : Kernel α (β × γ)) :
    condMutualInfoKernel μ κ = ∫⁻ x, mutualInfo (κ x) ∂μ :=
  (rfl)

/-- Conditional mutual information of any kernel against the zero base measure vanishes. -/
@[simp, grind =]
theorem condMutualInfoKernel_zero_left (κ : Kernel α (β × γ)) :
    condMutualInfoKernel (0 : Measure α) κ = 0 := by
  simp [condMutualInfoKernel_def]

/-- Conditional mutual information of a constant kernel `Kernel.const α σ` against `μ` scales
`mutualInfo σ` by the total mass `μ Set.univ`. -/
@[simp, grind =]
theorem condMutualInfoKernel_const (μ : Measure α) (σ : Measure (β × γ)) :
    condMutualInfoKernel μ (Kernel.const α σ) = μ Set.univ * mutualInfo σ := by
  rw [condMutualInfoKernel_def]
  simp [mul_comm]

/-- **Joint relative-entropy representation** of `condMutualInfoKernel`: for a finite measure
`μ` and a finite kernel `κ : Kernel α (β × γ)` with `α` countable or `β × γ` countably generated,
$I(\mu; \kappa) = D(\mu \otimes_m \kappa \Vert \mu \otimes_m (\kappa_1 \times_k \kappa_2))$. -/
theorem condMutualInfoKernel_eq_klDiv (μ : Measure α) (κ : Kernel α (β × γ))
    [MeasurableSpace.CountableOrCountablyGenerated α (β × γ)] [IsFiniteMeasure μ]
    [IsFiniteKernel κ] :
    condMutualInfoKernel μ κ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ (Kernel.fst κ ×ₖ Kernel.snd κ)) := by
  rw [condMutualInfoKernel_def]
  have hfun : (fun x ↦ mutualInfo (κ x)) =
      fun x ↦ klDiv (κ x) ((Kernel.fst κ ×ₖ Kernel.snd κ) x) := by
    ext x
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  rw [hfun, TauCeti.klDiv_compProd_right]

/-- A Markov kernel $\kappa : \alpha \leadsto \beta \times \gamma$ has zero conditional mutual
information under a measure $\mu$ if and only if $\kappa(x)$ is the product of its
marginals for $\mu$-almost every $x$. -/
theorem condMutualInfoKernel_eq_zero_iff (μ : Measure α) (κ : Kernel α (β × γ))
    [MeasurableSpace.CountableOrCountablyGenerated α (β × γ)]
    [IsMarkovKernel κ] :
    condMutualInfoKernel μ κ = 0 ↔ ∀ᵐ x ∂μ, κ x = (κ x).fst.prod (κ x).snd := by
  rw [condMutualInfoKernel_def, lintegral_eq_zero_iff (Kernel.measurable_mutualInfo κ)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, mutualInfo_eq_zero_iff]

/-- **Conditional mutual information** of a finite joint measure $\rho$ on $\alpha \times
(\beta \times \gamma)$ with standard Borel second factor $\beta \times \gamma$, defined as
$I(\rho_1; \rho_{\cdot \mid 1}) = \int^- I(\rho_{\cdot \mid 1}(x))\,d\rho_1(x)$. -/
noncomputable def condMutualInfoJoint (ρ : Measure (α × (β × γ))) [StandardBorelSpace (β × γ)]
    [Nonempty (β × γ)] [IsFiniteMeasure ρ] : ℝ≥0∞ :=
  condMutualInfoKernel ρ.fst ρ.condKernel

/-- Definitional unfolding of `condMutualInfoJoint` as `condMutualInfoKernel ρ.fst ρ.condKernel`. -/
theorem condMutualInfoJoint_def (ρ : Measure (α × (β × γ))) [StandardBorelSpace (β × γ)]
    [Nonempty (β × γ)] [IsFiniteMeasure ρ] :
    condMutualInfoJoint ρ = condMutualInfoKernel ρ.fst ρ.condKernel :=
  (rfl)

private lemma condMutualInfoJoint_congr {ρ₁ ρ₂ : Measure (α × (β × γ))}
    [StandardBorelSpace (β × γ)] [Nonempty (β × γ)]
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    condMutualInfoJoint ρ₁ = condMutualInfoJoint ρ₂ := by
  subst h
  rfl

/-- Conditional mutual information of the zero measure vanishes. -/
@[simp, grind =]
theorem condMutualInfoJoint_zero [StandardBorelSpace (β × γ)] [Nonempty (β × γ)] :
    condMutualInfoJoint (0 : Measure (α × (β × γ))) = 0 := by
  rw [condMutualInfoJoint_def, Measure.fst_zero, condMutualInfoKernel_zero_left]

/-- **Joint relative-entropy representation** of conditional mutual information for a finite measure
$\rho$ on $\alpha \times (\beta \times \gamma)$. -/
theorem condMutualInfoJoint_eq_klDiv (ρ : Measure (α × (β × γ))) [StandardBorelSpace (β × γ)]
    [Nonempty (β × γ)] [IsFiniteMeasure ρ] :
    condMutualInfoJoint ρ =
      klDiv ρ (ρ.fst ⊗ₘ (Kernel.fst ρ.condKernel ×ₖ Kernel.snd ρ.condKernel)) := by
  rw [condMutualInfoJoint_def, condMutualInfoKernel_eq_klDiv, ρ.disintegrate ρ.condKernel]

/-- Conditional mutual information of a finite measure $\rho$ vanishes if and only if $\rho$ agrees
with the conditionally independent composition-product
$\rho_1 \otimes_m ((\rho_{\cdot \mid 1})_1 \times_k (\rho_{\cdot \mid 1})_2)$. -/
@[simp, grind =]
theorem condMutualInfoJoint_eq_zero_iff (ρ : Measure (α × (β × γ))) [StandardBorelSpace (β × γ)]
    [Nonempty (β × γ)] [IsFiniteMeasure ρ] :
    condMutualInfoJoint ρ = 0 ↔
      ρ = ρ.fst ⊗ₘ (Kernel.fst ρ.condKernel ×ₖ Kernel.snd ρ.condKernel) := by
  rw [condMutualInfoJoint_eq_klDiv, klDiv_eq_zero_iff]

/-- Conditional mutual information vanishes if and only if the conditional law
$\rho_{\cdot \mid 1}(x)$ is a product of its marginals for $\rho_1$-almost every $x$. -/
theorem condMutualInfoJoint_eq_zero_iff_ae (ρ : Measure (α × (β × γ)))
    [StandardBorelSpace (β × γ)] [Nonempty (β × γ)] [IsFiniteMeasure ρ] :
    condMutualInfoJoint ρ = 0 ↔
      ∀ᵐ x ∂ρ.fst, ρ.condKernel x = (ρ.condKernel x).fst.prod (ρ.condKernel x).snd := by
  rw [condMutualInfoJoint_def, condMutualInfoKernel_eq_zero_iff]

/-- Conditional mutual information vanishes if and only if the coordinate projections are
independent with respect to the conditional kernel $\rho_{\cdot \mid 1}$ under $\rho_1$. -/
theorem condMutualInfoJoint_eq_zero_iff_kernelIndepFun (ρ : Measure (α × (β × γ)))
    [StandardBorelSpace (β × γ)] [Nonempty (β × γ)] [IsFiniteMeasure ρ] :
    condMutualInfoJoint ρ = 0 ↔ Kernel.IndepFun Prod.fst Prod.snd ρ.condKernel ρ.fst := by
  rw [condMutualInfoJoint_eq_zero_iff,
    Kernel.indepFun_iff_compProd_map_prod_eq_compProd_prod_map_map
      measurable_fst measurable_snd, ← Kernel.fst_eq, ← Kernel.snd_eq]
  have hid : (fun p : β × γ ↦ (p.1, p.2)) = id := rfl
  rw [hid, Kernel.map_id, ρ.disintegrate ρ.condKernel]

/-- Conditional mutual information of a composition-product `μ ⊗ₘ κ` equals
`condMutualInfoKernel μ κ`. -/
@[simp]
theorem condMutualInfoJoint_compProd (μ : Measure α) (κ : Kernel α (β × γ))
    [StandardBorelSpace (β × γ)] [Nonempty (β × γ)] [IsFiniteMeasure μ] [IsMarkovKernel κ] :
    condMutualInfoJoint (μ ⊗ₘ κ) = condMutualInfoKernel μ κ := by
  rw [condMutualInfoJoint_def, Measure.fst_compProd, condMutualInfoKernel_def,
    condMutualInfoKernel_def]
  refine lintegral_congr_ae ?_
  filter_upwards [condKernel_compProd μ κ] with x hx
  rw [hx]

/-- Conditional mutual information of a product `μ.prod σ` with a probability measure `μ` reduces
to the unconditional mutual information `mutualInfo σ`. -/
@[simp]
theorem condMutualInfoJoint_prod (μ : Measure α) (σ : Measure (β × γ))
    [StandardBorelSpace (β × γ)] [Nonempty (β × γ)] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] :
    condMutualInfoJoint (μ.prod σ) = mutualInfo σ := by
  rw [condMutualInfoJoint_congr (Measure.compProd_const (μ := μ) (ν := σ)).symm,
    condMutualInfoJoint_compProd, condMutualInfoKernel_const, measure_univ, one_mul]

/-- Symmetry of conditional mutual information under swapping the two conditioned coordinates. -/
theorem condMutualInfoJoint_swap [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty β] [Nonempty γ] (ρ : Measure (α × (β × γ))) [IsFiniteMeasure ρ] :
    condMutualInfoJoint (ρ.map (Prod.map id Prod.swap)) = condMutualInfoJoint ρ := by
  have hfst : (ρ.map (Prod.map id Prod.swap)).fst = ρ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_swap)]
    rfl
  have hcomp : ρ.map (Prod.map id Prod.swap) = ρ.fst ⊗ₘ (ρ.condKernel.map Prod.swap) := by
    rw [Measure.compProd_map measurable_swap, ρ.disintegrate ρ.condKernel]
  have hcond : (ρ.map (Prod.map id Prod.swap)).condKernel =ᵐ[ρ.fst]
      ρ.condKernel.map Prod.swap := by
    have h := Filter.EventuallyEq.symm
      (eq_condKernel_of_measure_eq_compProd (ρ := ρ.map (Prod.map id Prod.swap))
        (ρ.condKernel.map Prod.swap) (by rw [hfst, hcomp]))
    rwa [hfst] at h
  rw [condMutualInfoJoint_def, condMutualInfoJoint_def, hfst, condMutualInfoKernel_def,
    condMutualInfoKernel_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hcond] with x hx
  rw [hx, Kernel.map_apply _ measurable_swap, mutualInfo_swap]

/-- **Conditional mutual information of random variables** $I_P(Y; Z \mid X)$ under a finite
measure $P$, defined as `condMutualInfoJoint` of the joint pushforward law of $(X, (Y, Z))$. -/
noncomputable def condMutualInfoJointRV (Y : Ω → β) (Z : Ω → γ) (X : Ω → α) (P : Measure Ω)
    [StandardBorelSpace β] [StandardBorelSpace γ] [Nonempty β] [Nonempty γ]
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoJoint (P.map fun ω ↦ (X ω, (Y ω, Z ω)))

/-- Definitional unfolding of `condMutualInfoJointRV`. -/
theorem condMutualInfoJointRV_def (Y : Ω → β) (Z : Ω → γ) (X : Ω → α) (P : Measure Ω)
    [StandardBorelSpace β] [StandardBorelSpace γ] [Nonempty β] [Nonempty γ]
    [IsFiniteMeasure P] :
    condMutualInfoJointRV Y Z X P = condMutualInfoJoint (P.map fun ω ↦ (X ω, (Y ω, Z ω))) :=
  (rfl)

/-- Symmetry of random-variable conditional mutual information in its first two arguments. -/
theorem condMutualInfoJointRV_comm [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty β] [Nonempty γ] {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω}
    [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    condMutualInfoJointRV Y Z X P = condMutualInfoJointRV Z Y X P := by
  have hswap : (P.map fun ω ↦ (X ω, (Z ω, Y ω))) =
      (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map (Prod.map id Prod.swap) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_swap).aemeasurable
      (hX.prodMk (hY.prodMk hZ))]
    rfl
  rw [condMutualInfoJointRV_def, condMutualInfoJointRV_def]
  exact (condMutualInfoJoint_swap _).symm.trans (condMutualInfoJoint_congr hswap.symm)

private lemma condKernel_triple_fst_ae_eq [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty β] [Nonempty γ] {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω}
    [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    let ρ := P.map fun ω ↦ (X ω, (Y ω, Z ω))
    Kernel.fst ρ.condKernel =ᵐ[P.map X] condDistrib Y X P := by
  intro ρ
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX (hY.prodMk hZ)
  have hcond : ρ.condKernel =ᵐ[P.map X] condDistrib (fun ω ↦ (Y ω, Z ω)) X P := by
    have h := Filter.EventuallyEq.symm (eq_condKernel_of_measure_eq_compProd (ρ := ρ)
      (condDistrib (fun ω ↦ (Y ω, Z ω)) X P)
      (by rw [hfst, compProd_map_condDistrib hX (hY.prodMk hZ)]))
    rwa [hfst] at h
  have hcomp := condDistrib_comp (μ := P) hX (hY.prodMk hZ) measurable_fst
  filter_upwards [hcond, hcomp] with x hx1 hx2
  rw [Kernel.fst_apply, hx1, ← Kernel.map_apply _ measurable_fst, ← hx2]
  rfl

private lemma condKernel_triple_snd_ae_eq [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty β] [Nonempty γ] {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω}
    [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    let ρ := P.map fun ω ↦ (X ω, (Y ω, Z ω))
    Kernel.snd ρ.condKernel =ᵐ[P.map X] condDistrib Z X P := by
  intro ρ
  have hfst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX (hY.prodMk hZ)
  have hcond : ρ.condKernel =ᵐ[P.map X] condDistrib (fun ω ↦ (Y ω, Z ω)) X P := by
    have h := Filter.EventuallyEq.symm (eq_condKernel_of_measure_eq_compProd (ρ := ρ)
      (condDistrib (fun ω ↦ (Y ω, Z ω)) X P)
      (by rw [hfst, compProd_map_condDistrib hX (hY.prodMk hZ)]))
    rwa [hfst] at h
  have hcomp := condDistrib_comp (μ := P) hX (hY.prodMk hZ) measurable_snd
  filter_upwards [hcond, hcomp] with x hx1 hx2
  rw [Kernel.snd_apply, hx1, ← Kernel.map_apply _ measurable_snd, ← hx2]
  rfl

/-- **Relative-entropy representation** of random-variable conditional mutual information in terms
of regular conditional distributions `condDistrib`. -/
theorem condMutualInfoJointRV_eq_klDiv [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty β] [Nonempty γ] {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω}
    [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    condMutualInfoJointRV Y Z X P =
      klDiv (P.map fun ω ↦ (X ω, (Y ω, Z ω)))
        (P.map X ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Z X P)) := by
  rw [condMutualInfoJointRV_def, condMutualInfoJoint_eq_klDiv]
  have hfst : (P.map fun ω ↦ (X ω, (Y ω, Z ω))).fst = P.map X :=
    Measure.fst_map_prodMk₀ hX (hY.prodMk hZ)
  have hprod : (Kernel.fst (P.map fun ω ↦ (X ω, (Y ω, Z ω))).condKernel ×ₖ
        Kernel.snd (P.map fun ω ↦ (X ω, (Y ω, Z ω))).condKernel) =ᵐ[P.map X]
      (condDistrib Y X P ×ₖ condDistrib Z X P) := by
    filter_upwards [condKernel_triple_fst_ae_eq hY hZ hX,
      condKernel_triple_snd_ae_eq hY hZ hX] with x hx1 hx2
    rw [Kernel.prod_apply, Kernel.prod_apply, hx1, hx2]
  rw [hfst, Measure.compProd_congr hprod]

/-- Vanishing of `condMutualInfoJointRV Y Z X P` characterizes factorization of the joint law of
`(X, (Y, Z))` as `(P.map X) ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Z X P)` on any measurable
space `Ω`. -/
theorem condMutualInfoJointRV_eq_zero_iff [StandardBorelSpace β] [StandardBorelSpace γ]
    [Nonempty β] [Nonempty γ] {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω}
    [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    condMutualInfoJointRV Y Z X P = 0 ↔
      P.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
        P.map X ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Z X P) := by
  rw [condMutualInfoJointRV_eq_klDiv hY hZ hX, klDiv_eq_zero_iff]

/-- Vanishing of `condMutualInfoJointRV Y Z X P` is equivalent to `P.map X`-almost everywhere
equality of `condDistrib (fun ω ↦ (Y ω, Z ω)) X P` and `condDistrib Y X P ×ₖ condDistrib Z X P`.
-/
theorem condMutualInfoJointRV_eq_zero_iff_ae_condDistrib [StandardBorelSpace β]
    [StandardBorelSpace γ] [Nonempty β] [Nonempty γ] {Y : Ω → β} {Z : Ω → γ} {X : Ω → α}
    {P : Measure Ω} [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    condMutualInfoJointRV Y Z X P = 0 ↔
      condDistrib (fun ω ↦ (Y ω, Z ω)) X P =ᵐ[P.map X]
        condDistrib Y X P ×ₖ condDistrib Z X P := by
  rw [condMutualInfoJointRV_eq_zero_iff hY hZ hX, ← compProd_map_condDistrib hX (hY.prodMk hZ),
    Kernel.compProd_eq_iff]

/-- On a standard Borel sample space `Ω`, conditional mutual information
`condMutualInfoJointRV Y Z X P` vanishes if and only if `Y` and `Z` are conditionally independent
given `X` (`Y ⟂ᵢ[X, hX; P] Z`). -/
theorem condMutualInfoJointRV_eq_zero_iff_condIndepFun [StandardBorelSpace Ω]
    [StandardBorelSpace β] [StandardBorelSpace γ] [Nonempty β] [Nonempty γ]
    {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : Measurable Y) (hZ : Measurable Z) (hX : Measurable X) :
    condMutualInfoJointRV Y Z X P = 0 ↔ Y ⟂ᵢ[X, hX; P] Z := by
  rw [condMutualInfoJointRV_eq_zero_iff hY.aemeasurable hZ.aemeasurable hX.aemeasurable,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY hZ hX,
    ← Measure.compProd_eq_comp_prod]

end CondMutualInfo

section ChainRuleAndMonotonicity

variable {α β γ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace Ω]

/-- **Coordinate monotonicity** of mutual information on arbitrary measurable spaces:
$I(Y; Z) \le I(Y; (X, Z))$. -/
theorem mutualInfo_le_mutualInfo_assoc (ρ : Measure (α × (β × γ))) [IsProbabilityMeasure ρ] :
    mutualInfo ρ.snd ≤ mutualInfo (ρ.map fun p ↦ (p.2.1, (p.1, p.2.2))) := by
  have hm : Measurable (fun p : α × β × γ ↦ (p.2.1, (p.1, p.2.2))) := by fun_prop
  have hproj : (ρ.map fun p ↦ (p.2.1, (p.1, p.2.2))).map (Prod.map id Prod.snd) = ρ.snd :=
    Measure.map_map (measurable_id.prodMap measurable_snd) hm
  rw [← hproj]
  exact mutualInfo_map_prodMap_le _ measurable_id measurable_snd

/-- Dropping the third coordinate cannot increase mutual information on arbitrary measurable spaces:
$I(X; Y) \le I(X; (Y, Z))$. -/
theorem mutualInfo_map_fst_le (ρ : Measure (α × (β × γ))) [IsProbabilityMeasure ρ] :
    mutualInfo (ρ.map fun p ↦ (p.1, p.2.1)) ≤ mutualInfo ρ := by
  have heq : (ρ.map fun p : α × β × γ ↦ (p.1, p.2.1)) = ρ.map (Prod.map id Prod.fst) := rfl
  rw [heq]
  exact mutualInfo_map_prodMap_le ρ measurable_id measurable_fst

/-- Dropping the second coordinate cannot increase mutual information on arbitrary measurable
spaces: $I(X; Z) \le I(X; (Y, Z))$. -/
theorem mutualInfo_map_snd_le (ρ : Measure (α × (β × γ))) [IsProbabilityMeasure ρ] :
    mutualInfo (ρ.map fun p ↦ (p.1, p.2.2)) ≤ mutualInfo ρ := by
  have heq : (ρ.map fun p : α × β × γ ↦ (p.1, p.2.2)) = ρ.map (Prod.map id Prod.snd) := rfl
  rw [heq]
  exact mutualInfo_map_prodMap_le ρ measurable_id measurable_snd

/-- Adding an extra random variable on the left cannot decrease mutual information on arbitrary
measurable spaces: $I_P(X; Z) \le I_P((X, Y); Z)$. -/
theorem mutualInfoRV_le_prod_left {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV X Z P ≤ mutualInfoRV (fun ω ↦ (X ω, Y ω)) Z P := by
  have h := mutualInfoRV_comp_le (hX.prodMk hY) hZ measurable_fst measurable_id
  simpa only [Function.comp_def, id_eq] using h

/-- Adding an extra random variable on the right cannot decrease mutual information on arbitrary
measurable spaces: $I_P(Y; Z) \le I_P(Y; (X, Z))$. -/
theorem mutualInfoRV_le_prod_right {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX : AEMeasurable X P) :
    mutualInfoRV Y Z P ≤ mutualInfoRV Y (fun ω ↦ (X ω, Z ω)) P := by
  have h := mutualInfoRV_comp_le hY (hX.prodMk hZ) measurable_id measurable_snd
  simpa only [Function.comp_def, id_eq] using h

/-- Adding an extra random variable in the first slot on the left cannot decrease mutual
information: $I_P(Y; Z) \le I_P((X, Y); Z)$. -/
theorem mutualInfoRV_le_prod_left_snd {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV Y Z P ≤ mutualInfoRV (fun ω ↦ (X ω, Y ω)) Z P := by
  have h := mutualInfoRV_comp_le (hX.prodMk hY) hZ measurable_snd measurable_id
  simpa only [Function.comp_def, id_eq] using h

/-- Adding an extra random variable in the second slot on the right cannot decrease mutual
information: $I_P(X; Y) \le I_P(X; (Y, Z))$. -/
theorem mutualInfoRV_le_prod_right_fst {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    mutualInfoRV X Y P ≤ mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P := by
  have h := mutualInfoRV_comp_le hX (hY.prodMk hZ) measurable_id measurable_fst
  simpa only [Function.comp_def, id_eq] using h

/-- **Chain rule for mutual information** in `ℝ≥0∞`: for any probability measure $\rho$ on
$\alpha \times (\beta \times \gamma)$ with standard Borel spaces $\beta$ and $\gamma$,
$I(Y; (X, Z)) = I(X; Y) + I(Y; Z \mid X)$. -/
theorem mutualInfo_pair_eq_add_condMutualInfoJoint
    [StandardBorelSpace β] [StandardBorelSpace γ] [Nonempty β] [Nonempty γ]
    (ρ : Measure (α × (β × γ))) [IsProbabilityMeasure ρ] :
    mutualInfo (ρ.map fun p ↦ (p.2.1, (p.1, p.2.2))) =
      mutualInfo (ρ.map fun p ↦ (p.1, p.2.1)) + condMutualInfoJoint ρ := by
  let μ : Measure α := ρ.fst
  let κ : Kernel α (β × γ) := ρ.condKernel
  let ρY : Measure β := ρ.map fun p ↦ p.2.1
  let ρXY : Measure (α × β) := ρ.map fun p ↦ (p.1, p.2.1)
  have heTo : Measurable (fun p : α × (β × γ) ↦ (p.2.1, (p.1, p.2.2))) := by fun_prop
  have heInv : Measurable (fun q : β × (α × γ) ↦ (q.2.1, (q.1, q.2.2))) := by fun_prop
  let e : α × (β × γ) ≃ᵐ β × (α × γ) :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2))
      invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      measurable_toFun := heTo
      measurable_invFun := heInv }
  let σ : Measure (β × (α × γ)) := ρ.map e
  have hσ_fst : σ.fst = ρY := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    rfl
  have hσ_snd : σ.snd = μ ⊗ₘ Kernel.snd κ := by
    rw [Kernel.snd_eq, Measure.compProd_map measurable_snd, ρ.disintegrate ρ.condKernel,
      Measure.snd, Measure.map_map measurable_snd e.measurable]
    rfl
  have hprod_map : (μ ⊗ₘ (Kernel.const α ρY ×ₖ Kernel.snd κ)).map e = σ.fst.prod σ.snd := by
    rw [hσ_fst, hσ_snd]
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
      Measure.prod_apply hs]
    have hlhs : ∀ x : α, (Kernel.const α ρY ×ₖ Kernel.snd κ) x (Prod.mk x ⁻¹' (e ⁻¹' s)) =
        ∫⁻ y : β, Kernel.snd κ x {z | (y, (x, z)) ∈ s} ∂ρY := fun x ↦ by
      rw [Kernel.prod_apply, Kernel.const_apply,
        Measure.prod_apply (measurable_prodMk_left (e.measurable hs))]
      rfl
    have hrhs : ∀ y : β, (μ ⊗ₘ Kernel.snd κ) (Prod.mk y ⁻¹' s) =
        ∫⁻ x : α, Kernel.snd κ x {z | (y, (x, z)) ∈ s} ∂μ := fun y ↦ by
      rw [Measure.compProd_apply (measurable_prodMk_left hs)]
      rfl
    simp_rw [hlhs, hrhs]
    let t : Set ((α × β) × γ) := (fun p : (α × β) × γ ↦ (p.1.2, (p.1.1, p.2))) ⁻¹' s
    have ht : MeasurableSet t := (by fun_prop : Measurable fun p : (α × β) × γ ↦
      (p.1.2, (p.1.1, p.2))) hs
    have hmeas : Measurable fun p : α × β ↦ Kernel.snd κ p.1 {z | (p.2, (p.1, z)) ∈ s} :=
      ((Kernel.snd κ).prodMkRight β).measurable_kernel_prodMk_left ht
    exact lintegral_lintegral_swap hmeas.aemeasurable
  have hρXY_eq : ρXY = μ ⊗ₘ Kernel.fst κ := by
    rw [Kernel.fst_eq, Measure.compProd_map measurable_fst, ρ.disintegrate ρ.condKernel]
    rfl
  have hρXY_fst : ρXY.fst = μ := by
    rw [hρXY_eq, Measure.fst_compProd]
  have hρXY_snd : ρXY.snd = ρY := by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  calc mutualInfo (ρ.map fun p ↦ (p.2.1, (p.1, p.2.2)))
      = klDiv (ρ.map e) ((μ ⊗ₘ (Kernel.const α ρY ×ₖ Kernel.snd κ)).map e) := by
          rw [mutualInfo_def, hprod_map]
          rfl
    _ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ (Kernel.const α ρY ×ₖ Kernel.snd κ)) := by
          rw [klDiv_map_measurableEquiv, ρ.disintegrate ρ.condKernel]
    _ = ∫⁻ x, klDiv (κ x) ((Kernel.const α ρY ×ₖ Kernel.snd κ) x) ∂μ :=
          TauCeti.klDiv_compProd_right
    _ = ∫⁻ x, (mutualInfo (κ x) + klDiv (Kernel.fst κ x) (Kernel.const α ρY x)) ∂μ := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Kernel.prod_apply, Kernel.const_apply, Kernel.snd_apply, Kernel.fst_apply]
          exact klDiv_prod_snd_eq_mutualInfo_add (κ x) ρY
    _ = (∫⁻ x, mutualInfo (κ x) ∂μ) +
          ∫⁻ x, klDiv (Kernel.fst κ x) (Kernel.const α ρY x) ∂μ :=
          lintegral_add_left (Kernel.measurable_mutualInfo κ) _
    _ = condMutualInfoJoint ρ + klDiv (μ ⊗ₘ Kernel.fst κ) (μ ⊗ₘ Kernel.const α ρY) := by
          rw [condMutualInfoJoint_def, condMutualInfoKernel_def, TauCeti.klDiv_compProd_right]
    _ = mutualInfo (ρ.map fun p ↦ (p.1, p.2.1)) + condMutualInfoJoint ρ := by
          rw [add_comm, ← hρXY_eq, Measure.compProd_const, ← hρXY_fst, ← hρXY_snd, ← mutualInfo_def]

/-- **Chain rule for random-variable mutual information** in `ℝ≥0∞`:
$I_P(Y; (X, Z)) = I_P(X; Y) + I_P(Y; Z \mid X)$. -/
theorem mutualInfoRV_pair_eq_add_condMutualInfoJointRV
    [StandardBorelSpace β] [StandardBorelSpace γ] [Nonempty β] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV Y (fun ω ↦ (X ω, Z ω)) P =
      mutualInfoRV X Y P + condMutualInfoJointRV Y Z X P := by
  let ρ := P.map fun ω ↦ (X ω, (Y ω, Z ω))
  have h1 : ρ.map (fun p ↦ (p.2.1, (p.1, p.2.2))) = P.map fun ω ↦ (Y ω, (X ω, Z ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk (hY.prodMk hZ))]
    rfl
  have h2 : ρ.map (fun p ↦ (p.1, p.2.1)) = P.map fun ω ↦ (X ω, Y ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk (hY.prodMk hZ))]
    rfl
  rw [mutualInfoRV_def, mutualInfoRV_def, condMutualInfoJointRV_def, ← h1, ← h2]
  exact mutualInfo_pair_eq_add_condMutualInfoJoint ρ

/-- Left-pair chain rule for random-variable mutual information in `ℝ≥0∞`:
$I_P((X, Z); Y) = I_P(X; Y) + I_P(Z; Y \mid X)$. -/
theorem mutualInfoRV_pair_left_eq_add_condMutualInfoJointRV [StandardBorelSpace β]
    [StandardBorelSpace γ] [Nonempty β] [Nonempty γ] {X : Ω → α} {Z : Ω → β} {Y : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    (hY : AEMeasurable Y P) :
    mutualInfoRV (fun ω ↦ (X ω, Z ω)) Y P =
      mutualInfoRV X Y P + condMutualInfoJointRV Z Y X P := by
  rw [mutualInfoRV_comm (hX.prodMk hZ) hY,
    mutualInfoRV_pair_eq_add_condMutualInfoJointRV hX hY hZ,
    condMutualInfoJointRV_comm hY hZ hX]

end ChainRuleAndMonotonicity

section FintypeBridge

/-- On finite singleton spaces, `condMutualInfoJointRV Y Z X P` is finite for any probability
measure `P`. -/
theorem condMutualInfoJointRV_ne_top_of_fintype {α β γ Ω : Type*} [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Nonempty β] [Nonempty γ] [MeasurableSpace Ω]
    (Y : Ω → β) (Z : Ω → γ) (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (hX : AEMeasurable X P) :
    condMutualInfoJointRV Y Z X P ≠ ∞ := by
  have htop : mutualInfoRV Y (fun ω ↦ (X ω, Z ω)) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype Y (fun ω ↦ (X ω, Z ω)) P
  rw [mutualInfoRV_pair_eq_add_condMutualInfoJointRV hX hY hZ, ENNReal.add_ne_top] at htop
  exact htop.2

/-- **Finite-alphabet bridge**: on finite spaces with measurable singletons, the real value of
measure-theoretic `condMutualInfoJointRV Y Z X P` coincides with Shannon-entropy
`condMutualInfoRVReal Y Z X P`. -/
theorem toReal_condMutualInfoJointRV_eq_condMutualInfoRVReal {α β γ Ω : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Nonempty β] [Nonempty γ] [MeasurableSpace Ω]
    {Y : Ω → β} {Z : Ω → γ} {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (hX : AEMeasurable X P) :
    (condMutualInfoJointRV Y Z X P).toReal = condMutualInfoRVReal Y Z X P := by
  have hchain := mutualInfoRV_pair_eq_add_condMutualInfoJointRV hX hY hZ
  have hfin_mi : mutualInfoRV X Y P ≠ ∞ := mutualInfoRV_ne_top_of_fintype X Y P
  have hfin_cmi : condMutualInfoJointRV Y Z X P ≠ ∞ :=
    condMutualInfoJointRV_ne_top_of_fintype Y Z X P hY hZ hX
  have hreal : (mutualInfoRV Y (fun ω ↦ (X ω, Z ω)) P).toReal =
      (mutualInfoRV X Y P).toReal + (condMutualInfoJointRV Y Z X P).toReal := by
    rw [hchain, ENNReal.toReal_add hfin_mi hfin_cmi]
  rw [toReal_mutualInfoRV_eq_add_sub_joint hY (hX.prodMk hZ),
    toReal_mutualInfoRV_eq_add_sub_joint hX hY] at hreal
  have heTripleTo : Measurable (fun p : β × (α × γ) ↦ ((p.1, p.2.2), p.2.1)) := by fun_prop
  have heTripleInv : Measurable (fun q : (β × γ) × α ↦ (q.1.1, (q.2, q.1.2))) := by fun_prop
  let eTriple : β × (α × γ) ≃ᵐ (β × γ) × α :=
    { toFun := fun p ↦ ((p.1, p.2.2), p.2.1)
      invFun := fun q ↦ (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun := heTripleTo
      measurable_invFun := heTripleInv }
  have hH_triple : shannonEntropyRVReal (fun ω ↦ (Y ω, (X ω, Z ω))) P =
      shannonEntropyRVReal (fun ω ↦ ((Y ω, Z ω), X ω)) P :=
    (shannonEntropyRVReal_comp_equiv eTriple (hY.prodMk (hX.prodMk hZ))).symm
  have hH_XZ : shannonEntropyRVReal (fun ω ↦ (X ω, Z ω)) P =
      shannonEntropyRVReal (fun ω ↦ (Z ω, X ω)) P :=
    (shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hX.prodMk hZ)).symm
  have hH_XY : shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) P =
      shannonEntropyRVReal (fun ω ↦ (Y ω, X ω)) P :=
    (shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hX.prodMk hY)).symm
  rw [condMutualInfoRVReal_eq_joint hY hZ hX]
  linarith

end FintypeBridge

section MarkovDataProcessing

variable {α β γ δ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] [MeasurableSpace Ω]

/-- **Two-sided Markov-kernel data processing inequality** for mutual information on arbitrary
measurable spaces: applying independent Markov kernels `η` and `κ` to the two factors of `ρ`
cannot increase mutual information. -/
theorem mutualInfo_comp_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (η : Kernel α γ) (κ : Kernel β δ) [IsMarkovKernel η] [IsMarkovKernel κ] :
    mutualInfo ((η ∥ₖ κ) ∘ₘ ρ) ≤ mutualInfo ρ := by
  let σ : Measure (γ × δ) := (η ∥ₖ κ) ∘ₘ ρ
  have hfst : σ.fst = η ∘ₘ ρ.fst := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _), Measure.fst,
      lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Kernel.parallelComp_apply, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have hsnd : σ.snd = κ ∘ₘ ρ.snd := by
    ext t ht
    rw [Measure.snd_apply ht, Measure.bind_apply (measurable_snd ht) (Kernel.aemeasurable _),
      Measure.bind_apply ht (Kernel.aemeasurable _), Measure.snd,
      lintegral_map (Kernel.measurable_coe _ ht) measurable_snd]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Kernel.parallelComp_apply, ← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  have hprod : σ.fst.prod σ.snd = (η ∥ₖ κ) ∘ₘ (ρ.fst.prod ρ.snd) := by
    rw [hfst, hsnd, Measure.prod_comp_left, Measure.prod_comp_right, Measure.comp_assoc,
      Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]
  rw [mutualInfo_def, mutualInfo_def, hprod]
  exact klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) (η ∥ₖ κ)

/-- **Right-sided Markov-kernel data processing inequality** on arbitrary measurable spaces. -/
theorem mutualInfo_comp_right_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ : Kernel β γ) [IsMarkovKernel κ] :
    mutualInfo ((Kernel.id ∥ₖ κ) ∘ₘ ρ) ≤ mutualInfo ρ :=
  mutualInfo_comp_le ρ Kernel.id κ

/-- **Left-sided Markov-kernel data processing inequality** on arbitrary measurable spaces. -/
theorem mutualInfo_comp_left_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (η : Kernel α γ) [IsMarkovKernel η] :
    mutualInfo ((η ∥ₖ Kernel.id) ∘ₘ ρ) ≤ mutualInfo ρ :=
  mutualInfo_comp_le ρ η Kernel.id

/-- Pushing `((x, y), z) ↦ (x, z)` forward under `ρ ⊗ₘ κ.comap Prod.snd measurable_snd` equals
the parallel kernel composition `(Kernel.id ∥ₖ κ) ∘ₘ ρ`. -/
theorem map_compProd_comap_snd (ρ : Measure (α × β)) [SFinite ρ] (κ : Kernel β γ)
    [IsSFiniteKernel κ] :
    (ρ ⊗ₘ κ.comap (Prod.snd : α × β → β) measurable_snd).map (fun p ↦ (p.1.1, p.2)) =
      (Kernel.id ∥ₖ κ) ∘ₘ ρ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (measurable_fst.fst.prodMk measurable_snd hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs), Kernel.comap_apply]
  rfl

/-- **Composition-product Markov-kernel data processing inequality** (right-kernel form) on
arbitrary measurable spaces: for any probability measure `ρ : Measure (α × β)` and Markov kernel
`κ : Kernel β γ`, $I(X; Z) \le I(X; Y)$ under `(x, (y, z))` distributed as
`ρ ⊗ₘ κ.comap Prod.snd measurable_snd`. -/
theorem mutualInfo_compProd_fst_snd_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ : Kernel β γ) [IsMarkovKernel κ] :
    mutualInfo ((ρ ⊗ₘ κ.comap (Prod.snd : α × β → β) measurable_snd).map
        fun p ↦ (p.1.1, p.2)) ≤ mutualInfo ρ := by
  rw [map_compProd_comap_snd]
  exact mutualInfo_comp_right_le ρ κ

/-- Pushing `((x, y), z) ↦ (z, y)` forward under `ρ ⊗ₘ η.comap Prod.fst measurable_fst` equals
the parallel kernel composition `(η ∥ₖ Kernel.id) ∘ₘ ρ`. -/
theorem map_compProd_comap_fst (ρ : Measure (α × β)) [SFinite ρ] (η : Kernel α γ)
    [IsSFiniteKernel η] :
    (ρ ⊗ₘ η.comap (Prod.fst : α × β → α) measurable_fst).map (fun p ↦ (p.2, p.1.2)) =
      (η ∥ₖ Kernel.id) ∘ₘ ρ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (measurable_snd.prodMk measurable_fst.snd hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_apply_symm hs,
    lintegral_dirac' _ (measurable_measure_prodMk_right hs), Kernel.comap_apply]
  rfl

/-- **Composition-product Markov-kernel data processing inequality** (left-kernel form, `(z, y)`
order) on arbitrary measurable spaces: for any probability measure `ρ : Measure (α × β)` and Markov
kernel `η : Kernel α γ`, $I(Z; Y) \le I(X; Y)$. -/
theorem mutualInfo_compProd_thd_snd_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (η : Kernel α γ) [IsMarkovKernel η] :
    mutualInfo ((ρ ⊗ₘ η.comap (Prod.fst : α × β → α) measurable_fst).map
        fun p ↦ (p.2, p.1.2)) ≤ mutualInfo ρ := by
  rw [map_compProd_comap_fst]
  exact mutualInfo_comp_left_le ρ η

/-- **Composition-product Markov-kernel data processing inequality** (left-kernel form, `(y, z)`
order) on arbitrary measurable spaces: $I(Y; Z) \le I(X; Y)$. -/
theorem mutualInfo_compProd_snd_thd_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (η : Kernel α γ) [IsMarkovKernel η] :
    mutualInfo ((ρ ⊗ₘ η.comap (Prod.fst : α × β → α) measurable_fst).map
        fun p ↦ (p.1.2, p.2)) ≤ mutualInfo ρ := by
  have hswap : ((ρ ⊗ₘ η.comap (Prod.fst : α × β → α) measurable_fst).map
        fun p ↦ (p.1.2, p.2)) =
      ((ρ ⊗ₘ η.comap (Prod.fst : α × β → α) measurable_fst).map
        fun p ↦ (p.2, p.1.2)).map Prod.swap := by
    rw [Measure.map_map measurable_swap (by fun_prop)]
    rfl
  rw [hswap, mutualInfo_swap]
  exact mutualInfo_compProd_thd_snd_le ρ η

/-- **Markov-chain data processing inequality** ($I(X; Z) \le I(X; Y)$): if the conditional kernel
of `Z` given `(X, Y)` factors $\mu_{XY}$-almost everywhere through `Y` via a Markov kernel `κ`,
then `I(X; Z) ≤ I(X; Y)`. -/
theorem mutualInfo_fst_thd_le_fst_snd_of_condKernel_eq [StandardBorelSpace γ] [Nonempty γ]
    (μ : Measure ((α × β) × γ)) [IsProbabilityMeasure μ]
    (κ : Kernel β γ) [IsMarkovKernel κ]
    (hκ : μ.condKernel =ᵐ[μ.fst] κ.prodMkLeft α) :
    mutualInfo (μ.map fun p ↦ (p.1.1, p.2)) ≤ mutualInfo μ.fst := by
  have hdis : μ = μ.fst ⊗ₘ κ.prodMkLeft α := by
    conv_lhs => rw [← μ.disintegrate μ.condKernel]
    exact Measure.compProd_congr hκ
  conv_lhs => rw [hdis]
  exact mutualInfo_compProd_fst_snd_le μ.fst κ

/-- **Markov-chain data processing inequality** ($I(X; Z) \le I(Y; Z)$): if the conditional kernel
of `Z` given `(X, Y)` factors $\mu_{XY}$-almost everywhere through `Y` via a Markov kernel `κ`,
then `I(X; Z) ≤ I(Y; Z)`. -/
theorem mutualInfo_fst_thd_le_snd_thd_of_condKernel_eq
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace γ] [Nonempty γ]
    (μ : Measure ((α × β) × γ)) [IsProbabilityMeasure μ]
    (κ : Kernel β γ) [IsMarkovKernel κ]
    (hκ : μ.condKernel =ᵐ[μ.fst] κ.prodMkLeft α) :
    mutualInfo (μ.map fun p ↦ (p.1.1, p.2)) ≤ mutualInfo (μ.map fun p ↦ (p.1.2, p.2)) := by
  have hdis : μ = μ.fst ⊗ₘ κ.prodMkLeft α := by
    conv_lhs => rw [← μ.disintegrate μ.condKernel]
    exact Measure.compProd_congr hκ
  let ρSwap : Measure (β × α) := μ.fst.map Prod.swap
  let η : Kernel β α := ρSwap.condKernel
  let σ : Measure (β × γ) := μ.map fun p ↦ (p.1.2, p.2)
  have hρSwap_fst : ρSwap.fst = μ.fst.snd := Measure.fst_map_swap
  have hσ_eq : σ = ρSwap.fst ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, hdis,
      Measure.compProd_apply ((by fun_prop : Measurable fun p : (α × β) × γ ↦ (p.1.2, p.2)) hs),
      Measure.compProd_apply hs, hρSwap_fst, Measure.snd,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    rfl
  have hXZ : μ.map (fun p ↦ (p.1.1, p.2)) = (η ×ₖ κ) ∘ₘ ρSwap.fst := by
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, hdis,
      Measure.compProd_apply ((by fun_prop : Measurable fun p : (α × β) × γ ↦ (p.1.1, p.2)) hs),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    have hlhs_simp : (∫⁻ p : α × β, (κ.prodMkLeft α) p
          (Prod.mk p ⁻¹' ((fun q : (α × β) × γ ↦ (q.1.1, q.2)) ⁻¹' s)) ∂μ.fst) =
        ∫⁻ p : α × β, κ p.2 (Prod.mk p.1 ⁻¹' s) ∂μ.fst := by
      refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [Kernel.prodMkLeft_apply]
      rfl
    have hswap_id : μ.fst = ρSwap.map Prod.swap := by
      rw [Measure.map_map measurable_swap measurable_swap]
      have hid : (Prod.swap ∘ Prod.swap : α × β → α × β) = id := by
        ext ⟨_, _⟩ <;> rfl
      rw [hid, Measure.map_id]
    have hmeas_ba : Measurable fun ba : β × α ↦ κ ba.1 (Prod.mk ba.2 ⁻¹' s) := by
      let t : Set ((β × α) × γ) := (fun q : (β × α) × γ ↦ (q.1.2, q.2)) ⁻¹' s
      have ht : MeasurableSet t := (measurable_fst.snd.prodMk measurable_snd) hs
      exact (κ.prodMkRight α).measurable_kernel_prodMk_left ht
    have hmeas_ab : Measurable fun p : α × β ↦ κ p.2 (Prod.mk p.1 ⁻¹' s) :=
      hmeas_ba.comp measurable_swap
    rw [hlhs_simp, hswap_id, lintegral_map hmeas_ab measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    conv_lhs => rw [← ρSwap.disintegrate η, Measure.lintegral_compProd hmeas_ba]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Kernel.prod_apply, Measure.prod_apply hs]
  have hcomp : (η ∥ₖ Kernel.id) ∘ₘ σ = μ.map (fun p ↦ (p.1.1, p.2)) := by
    rw [hσ_eq, Measure.compProd_eq_comp_prod, Measure.comp_assoc,
      Kernel.parallelComp_comp_prod, Kernel.comp_id, Kernel.id_comp, ← hXZ]
  rw [← hcomp]
  exact mutualInfo_comp_left_le σ η

/-- **Conditional-independence Markov-chain data processing inequality**: if `X ⟂ᵢ[Y, hY; P] Z` on
a standard Borel space `Ω` with standard Borel nonempty `α` and `γ`, then `I_P(X; Z) ≤ I_P(X; Y)`
and `I_P(X; Z) ≤ I_P(Y; Z)`. -/
theorem mutualInfoRV_le_and_le_of_condIndepFun [StandardBorelSpace Ω]
    [StandardBorelSpace α] [StandardBorelSpace γ] [Nonempty α] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : X ⟂ᵢ[Y, hY; P] Z) :
    mutualInfoRV X Z P ≤ mutualInfoRV X Y P ∧ mutualInfoRV X Z P ≤ mutualInfoRV Y Z P := by
  have hcmi : condMutualInfoJointRV X Z Y P = 0 :=
    (condMutualInfoJointRV_eq_zero_iff_condIndepFun hX hZ hY).2 h
  have h1 : mutualInfoRV X Z P ≤ mutualInfoRV X Y P := by
    calc mutualInfoRV X Z P
        ≤ mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P :=
          mutualInfoRV_le_prod_right hX.aemeasurable hZ.aemeasurable hY.aemeasurable
      _ = mutualInfoRV Y X P + condMutualInfoJointRV X Z Y P :=
          mutualInfoRV_pair_eq_add_condMutualInfoJointRV
            hY.aemeasurable hX.aemeasurable hZ.aemeasurable
      _ = mutualInfoRV X Y P := by
          rw [hcmi, add_zero, mutualInfoRV_comm hY.aemeasurable hX.aemeasurable]
  have h2 : mutualInfoRV X Z P ≤ mutualInfoRV Y Z P := by
    calc mutualInfoRV X Z P
        = mutualInfoRV Z X P := mutualInfoRV_comm hX.aemeasurable hZ.aemeasurable
      _ ≤ mutualInfoRV Z (fun ω ↦ (Y ω, X ω)) P :=
          mutualInfoRV_le_prod_right hZ.aemeasurable hX.aemeasurable hY.aemeasurable
      _ = mutualInfoRV Y Z P + condMutualInfoJointRV Z X Y P :=
          mutualInfoRV_pair_eq_add_condMutualInfoJointRV
            hY.aemeasurable hZ.aemeasurable hX.aemeasurable
      _ = mutualInfoRV Y Z P := by
          rw [condMutualInfoJointRV_comm hZ.aemeasurable hX.aemeasurable hY.aemeasurable,
            hcmi, add_zero]
  exact ⟨h1, h2⟩

end MarkovDataProcessing

section Witnesses

private noncomputable def bscQuarterKernel : Kernel Bool Bool :=
  Kernel.boolKernel
    ((3 / 4 : ℝ≥0) • Measure.dirac false + (4⁻¹ : ℝ≥0) • Measure.dirac true)
    ((4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true)

private lemma bscQuarterKernel_def :
    bscQuarterKernel = Kernel.boolKernel
      ((3 / 4 : ℝ≥0) • Measure.dirac false + (4⁻¹ : ℝ≥0) • Measure.dirac true)
      ((4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true) :=
  (rfl)

private lemma isProbabilityMeasure_bscQuarter_false :
    IsProbabilityMeasure
      ((3 / 4 : ℝ≥0) • Measure.dirac false + (4⁻¹ : ℝ≥0) • Measure.dirac true) where
  measure_univ := by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) + 4⁻¹ = 1)

private lemma isProbabilityMeasure_bscQuarter_true :
    IsProbabilityMeasure
      ((4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true) where
  measure_univ := by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (4⁻¹ : ℝ≥0) + 3 / 4 = 1)

private lemma isMarkovKernel_bscQuarterKernel : IsMarkovKernel bscQuarterKernel := by
  have _ := isProbabilityMeasure_bscQuarter_false
  have _ := isProbabilityMeasure_bscQuarter_true
  rw [bscQuarterKernel_def]
  infer_instance

/-- Explicit Markov-chain joint probability measure on `Bool × Bool × Bool` modeling $X \to Y \to
Z$ where $Y \sim \mathrm{Unif}(\{\mathrm{false}, \mathrm{true}\})$ and $X, Z \mid Y$ are
conditionally independent through a binary symmetric channel of crossover probability $1/4$. -/
noncomputable def markovChainBoolMeasure : Measure (Bool × Bool × Bool) :=
  let _ : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  (uniformBoolMeasure ⊗ₘ (bscQuarterKernel ×ₖ bscQuarterKernel)).map
    fun p ↦ (p.2.1, (p.1, p.2.2))

/-- Definitional unfolding of `markovChainBoolMeasure`. -/
theorem markovChainBoolMeasure_def :
    markovChainBoolMeasure =
      (uniformBoolMeasure ⊗ₘ
        (Kernel.boolKernel
          ((3 / 4 : ℝ≥0) • Measure.dirac false + (4⁻¹ : ℝ≥0) • Measure.dirac true)
          ((4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true) ×ₖ
         Kernel.boolKernel
          ((3 / 4 : ℝ≥0) • Measure.dirac false + (4⁻¹ : ℝ≥0) • Measure.dirac true)
          ((4⁻¹ : ℝ≥0) • Measure.dirac false + (3 / 4 : ℝ≥0) • Measure.dirac true))).map
        fun p ↦ (p.2.1, (p.1, p.2.2)) :=
  (rfl)

/-- `markovChainBoolMeasure` is a probability measure on `Bool × Bool × Bool`. -/
instance instIsProbabilityMeasureMarkovChainBoolMeasure :
    IsProbabilityMeasure markovChainBoolMeasure := by
  have _ := isProbabilityMeasure_bscQuarter_false
  have _ := isProbabilityMeasure_bscQuarter_true
  rw [markovChainBoolMeasure_def]
  infer_instance

/-- Explicit XOR-coupling joint probability measure on `Bool × Bool × Bool`: $(X, Y)$ are
independent uniform bits and $Z = X \oplus Y$. -/
noncomputable def xorCouplingBoolMeasure : Measure (Bool × Bool × Bool) :=
  (uniformBoolMeasure.prod uniformBoolMeasure).map fun p ↦ (p.1, (p.2, bne p.1 p.2))

/-- Definitional unfolding of `xorCouplingBoolMeasure`. -/
theorem xorCouplingBoolMeasure_def :
    xorCouplingBoolMeasure =
      (uniformBoolMeasure.prod uniformBoolMeasure).map fun p ↦ (p.1, (p.2, bne p.1 p.2)) :=
  (rfl)

/-- `xorCouplingBoolMeasure` is a probability measure on `Bool × Bool × Bool`. -/
instance instIsProbabilityMeasureXorCouplingBoolMeasure :
    IsProbabilityMeasure xorCouplingBoolMeasure := by
  rw [xorCouplingBoolMeasure_def]
  infer_instance

@[simp]
private lemma bscQuarterKernel_singleton (y z : Bool) :
    bscQuarterKernel y {z} =
      if y = z then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  cases y <;> cases z <;> simp [bscQuarterKernel_def, ENNReal.smul_def]

private lemma markovChainBoolMeasure_eq_bsc :
    markovChainBoolMeasure =
      (uniformBoolMeasure ⊗ₘ (bscQuarterKernel ×ₖ bscQuarterKernel)).map
        fun p ↦ (p.2.1, (p.1, p.2.2)) :=
  (rfl)

private lemma markovChainBoolMeasure_xy_singleton (x y : Bool) :
    (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.1)) {(x, y)} =
      if x = y then ((3 / 8 : ℝ≥0) : ℝ≥0∞) else ((8⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let _ : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  rw [markovChainBoolMeasure_eq_bsc, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_singleton (x, y))]
  have hcomp : ((fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)) ∘
      fun p : Bool × Bool × Bool ↦ (p.2.1, (p.1, p.2.2))) =
      fun p ↦ (p.2.1, p.1) := rfl
  have hpre : (fun p : Bool × Bool × Bool ↦ (p.2.1, p.1)) ⁻¹' {(x, y)} =
      {y} ×ˢ ({x} ×ˢ Set.univ) := by
    ext ⟨y', x', z'⟩
    simp [and_comm]
  rw [hcomp, hpre, Measure.compProd_apply_prod (measurableSet_singleton y)
    ((measurableSet_singleton x).prod MeasurableSet.univ), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Kernel.prod_apply_prod,
    measure_univ, mul_one, uniformBoolMeasure_singleton, bscQuarterKernel_singleton y x,
    show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) from (ENNReal.coe_inv (by norm_num)).symm]
  cases x <;> cases y <;>
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ← ENNReal.coe_mul,
      ENNReal.coe_inj] <;>
    norm_num

private lemma markovChainBoolMeasure_xz_singleton (x z : Bool) :
    (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.2)) {(x, z)} =
      if x = z then ((5 / 16 : ℝ≥0) : ℝ≥0∞) else ((3 / 16 : ℝ≥0) : ℝ≥0∞) := by
  let _ : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
  rw [markovChainBoolMeasure_eq_bsc, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_singleton (x, z))]
  have hcomp : ((fun p : Bool × Bool × Bool ↦ (p.1, p.2.2)) ∘
      fun p : Bool × Bool × Bool ↦ (p.2.1, (p.1, p.2.2))) =
      fun p ↦ (p.2.1, p.2.2) := rfl
  have hpre : (fun p : Bool × Bool × Bool ↦ (p.2.1, p.2.2)) ⁻¹' {(x, z)} =
      Set.univ ×ˢ ({x} ×ˢ {z}) := by
    ext ⟨y', x', z'⟩
    simp
  rw [hcomp, hpre, Measure.compProd_apply_prod MeasurableSet.univ
    ((measurableSet_singleton x).prod (measurableSet_singleton z)), Measure.restrict_univ,
    lintegral_fintype, Fintype.sum_bool]
  simp only [Kernel.prod_apply_prod, uniformBoolMeasure_singleton, bscQuarterKernel_singleton,
    show (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) from (ENNReal.coe_inv (by norm_num)).symm]
  cases x <;> cases z <;>
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ENNReal.coe_inj] <;>
    norm_num

private lemma markovChainBoolMeasure_marginals :
    (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.1)).fst = uniformBoolMeasure ∧
    (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.1)).snd = uniformBoolMeasure ∧
    (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.2)).fst = uniformBoolMeasure ∧
    (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.2)).snd = uniformBoolMeasure := by
  have hinv2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv (by norm_num)).symm
  have hxy_fst : (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.1)).fst = uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.fst_apply (measurableSet_singleton x),
      show Prod.fst ⁻¹' ({x} : Set Bool) = {(x, false)} ∪ {(x, true)} by
        ext ⟨a, b⟩; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton _),
      markovChainBoolMeasure_xy_singleton, markovChainBoolMeasure_xy_singleton,
      uniformBoolMeasure_singleton, hinv2]
    cases x <;>
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ← ENNReal.coe_add,
        ENNReal.coe_inj] <;>
      norm_num
  have hxy_snd : (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.1)).snd = uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.snd_apply (measurableSet_singleton y),
      show Prod.snd ⁻¹' ({y} : Set Bool) = {(false, y)} ∪ {(true, y)} by
        ext ⟨a, b⟩; cases a <;> simp,
      measure_union (by simp) (measurableSet_singleton _),
      markovChainBoolMeasure_xy_singleton, markovChainBoolMeasure_xy_singleton,
      uniformBoolMeasure_singleton, hinv2]
    cases y <;>
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ← ENNReal.coe_add,
        ENNReal.coe_inj] <;>
      norm_num
  have hxz_fst : (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.2)).fst = uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.fst_apply (measurableSet_singleton x),
      show Prod.fst ⁻¹' ({x} : Set Bool) = {(x, false)} ∪ {(x, true)} by
        ext ⟨a, b⟩; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton _),
      markovChainBoolMeasure_xz_singleton, markovChainBoolMeasure_xz_singleton,
      uniformBoolMeasure_singleton, hinv2]
    cases x <;>
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ← ENNReal.coe_add,
        ENNReal.coe_inj] <;>
      norm_num
  have hxz_snd : (markovChainBoolMeasure.map fun p ↦ (p.1, p.2.2)).snd = uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.snd_apply (measurableSet_singleton z),
      show Prod.snd ⁻¹' ({z} : Set Bool) = {(false, z)} ∪ {(true, z)} by
        ext ⟨a, b⟩; cases a <;> simp,
      measure_union (by simp) (measurableSet_singleton _),
      markovChainBoolMeasure_xz_singleton, markovChainBoolMeasure_xz_singleton,
      uniformBoolMeasure_singleton, hinv2]
    cases z <;>
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ← ENNReal.coe_add,
        ENNReal.coe_inj] <;>
      norm_num
  exact ⟨hxy_fst, hxy_snd, hxz_fst, hxz_snd⟩

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4⁻¹ : ℝ≥0∞) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma xorCoupling_xz_eq_prod :
    (xorCouplingBoolMeasure.map fun q ↦ (q.1, q.2.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun ⟨x, z⟩ ↦ ?_
  rw [xorCouplingBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_singleton (x, z)), uniformBoolProd_singleton]
  have hcomp : ((fun q : Bool × Bool × Bool ↦ (q.1, q.2.2)) ∘
      fun p : Bool × Bool ↦ (p.1, (p.2, bne p.1 p.2))) =
      fun p ↦ (p.1, bne p.1 p.2) := rfl
  have hpre : (fun p : Bool × Bool ↦ (p.1, bne p.1 p.2)) ⁻¹' {(x, z)} = {(x, bne x z)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> cases x <;> cases z <;> simp
  rw [hcomp, hpre, uniformBoolProd_singleton]

private lemma antiDiagBool_singleton (x z : Bool) :
    (diagonalBoolMeasure.map (Prod.map (id : Bool → Bool) not)) {(x, z)} =
      if x ≠ z then (2⁻¹ : ℝ≥0∞) else 0 := by
  rw [Measure.map_apply (measurable_id.prodMap Measurable.of_discrete)
    (measurableSet_singleton (x, z))]
  have hpre : Prod.map (id : Bool → Bool) not ⁻¹' {(x, z)} = {(x, !z)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> cases x <;> cases z <;> simp
  rw [hpre, diagonalBoolMeasure_singleton]
  cases x <;> cases z <;> simp

private lemma xorCoupling_cond_eq_compProd :
    (xorCouplingBoolMeasure.map fun q ↦ (q.2.1, (q.1, q.2.2))) =
      uniformBoolMeasure ⊗ₘ Kernel.boolKernel diagonalBoolMeasure
        (diagonalBoolMeasure.map (Prod.map id not)) := by
  let κXor : Kernel Bool (Bool × Bool) :=
    Kernel.boolKernel diagonalBoolMeasure (diagonalBoolMeasure.map (Prod.map id not))
  have _ : IsMarkovKernel κXor := by
    have _ : IsProbabilityMeasure (diagonalBoolMeasure.map (Prod.map id not)) := inferInstance
    infer_instance
  refine Measure.ext_of_singleton fun ⟨y, ⟨x, z⟩⟩ ↦ ?_
  rw [xorCouplingBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_singleton (y, (x, z)))]
  have hcomp : ((fun q : Bool × Bool × Bool ↦ (q.2.1, (q.1, q.2.2))) ∘
      fun p : Bool × Bool ↦ (p.1, (p.2, bne p.1 p.2))) =
      fun p ↦ (p.2, (p.1, bne p.1 p.2)) := rfl
  have hpre : (fun p : Bool × Bool ↦ (p.2, (p.1, bne p.1 p.2))) ⁻¹' {(y, (x, z))} =
      if z = bne x y then {(x, y)} else ∅ := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> cases y <;> cases x <;> cases z <;> simp
  have hrhs : (uniformBoolMeasure ⊗ₘ κXor) {(y, (x, z))} =
      (2⁻¹ : ℝ≥0∞) * κXor y {(x, z)} := by
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton y) (measurableSet_singleton (x, z)),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      uniformBoolMeasure_singleton]
  have hinv4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  rw [hrhs, hcomp, hpre]
  cases y <;> cases x <;> cases z <;>
    simp only [κXor, Kernel.boolKernel_apply, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, ↓reduceIte, bne_self_eq_false, Bool.bne_false, Bool.bne_true,
      diagonalBoolMeasure_singleton, antiDiagBool_singleton, uniformBoolProd_singleton,
      measure_empty, mul_zero, ne_eq, not_true_eq_false, not_false_eq_true, hinv4]

private lemma xorCoupling_condMutualInfoJoint :
    condMutualInfoJointRV (fun q ↦ q.1) (fun q ↦ q.2.2) (fun q ↦ q.2.1)
      xorCouplingBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  let κXor : Kernel Bool (Bool × Bool) :=
    Kernel.boolKernel diagonalBoolMeasure (diagonalBoolMeasure.map (Prod.map id not))
  have _ : IsMarkovKernel κXor := by
    have _ : IsProbabilityMeasure (diagonalBoolMeasure.map (Prod.map id not)) := inferInstance
    infer_instance
  have hanti : mutualInfo (diagonalBoolMeasure.map (Prod.map id not)) =
      ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · rw [← mutualInfo_diagonalBoolMeasure]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id Measurable.of_discrete
    · have hinv : (diagonalBoolMeasure.map (Prod.map id not)).map (Prod.map id not) =
          diagonalBoolMeasure := by
        rw [Measure.map_map (measurable_id.prodMap Measurable.of_discrete)
          (measurable_id.prodMap Measurable.of_discrete)]
        have hid : (Prod.map (id : Bool → Bool) not ∘ Prod.map (id : Bool → Bool) not) = id := by
          ext ⟨a, b⟩ <;> simp
        rw [hid, Measure.map_id]
      nth_rw 1 [← mutualInfo_diagonalBoolMeasure, ← hinv]
      exact mutualInfo_map_prodMap_le _ measurable_id Measurable.of_discrete
  rw [condMutualInfoJointRV_def, condMutualInfoJoint_congr xorCoupling_cond_eq_compProd,
    condMutualInfoJoint_compProd, condMutualInfoKernel_def]
  have hconst : (fun y : Bool ↦ mutualInfo (κXor y)) =
      fun _ ↦ ENNReal.ofReal (Real.log 2) := by
    ext y
    cases y
    · simp [κXor, mutualInfo_diagonalBoolMeasure]
    · simp [κXor, hanti]
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Non-vacuity and sharpness witnesses on `Bool × Bool × Bool`:
(a) a genuine Markov chain $X \to Y \to Z$ satisfying $I(X; Z \mid Y) = 0$ and
$0 < I(X; Z) < I(X; Y)$;
(b) an XOR coupling satisfying $I(X; Y) = I(X; Z) = 0$ while
$I(X; (Y, Z)) = I(X; Z \mid Y) = \log 2 > 0$. -/
theorem exists_nontrivial_condMutualInfoJoint_witnesses :
    (∃ (P : Measure (Bool × Bool × Bool)) (_hP : IsProbabilityMeasure P),
      condMutualInfoJointRV (fun p ↦ p.1) (fun p ↦ p.2.2) (fun p ↦ p.2.1) P = 0 ∧
      0 < mutualInfoRV (fun p ↦ p.1) (fun p ↦ p.2.2) P ∧
      mutualInfoRV (fun p ↦ p.1) (fun p ↦ p.2.2) P <
        mutualInfoRV (fun p ↦ p.1) (fun p ↦ p.2.1) P) ∧
    (∃ (Q : Measure (Bool × Bool × Bool)) (_hQ : IsProbabilityMeasure Q),
      mutualInfoRV (fun q ↦ q.1) (fun q ↦ q.2.1) Q = 0 ∧
      mutualInfoRV (fun q ↦ q.1) (fun q ↦ q.2.2) Q = 0 ∧
      mutualInfoRV (fun q ↦ q.1) (fun q ↦ q.2) Q = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoJointRV (fun q ↦ q.1) (fun q ↦ q.2.2) (fun q ↦ q.2.1) Q =
        ENNReal.ofReal (Real.log 2) ∧
      0 < condMutualInfoJointRV (fun q ↦ q.1) (fun q ↦ q.2.2) (fun q ↦ q.2.1) Q) := by
  refine ⟨⟨markovChainBoolMeasure, inferInstance, ?_, ?_, ?_⟩,
    ⟨xorCouplingBoolMeasure, inferInstance, ?_, ?_, ?_, xorCoupling_condMutualInfoJoint, ?_⟩⟩
  · let _ : IsMarkovKernel bscQuarterKernel := isMarkovKernel_bscQuarterKernel
    have hid : (markovChainBoolMeasure.map fun p ↦ (p.2.1, (p.1, p.2.2))) =
        uniformBoolMeasure ⊗ₘ (bscQuarterKernel ×ₖ bscQuarterKernel) := by
      rw [markovChainBoolMeasure_eq_bsc, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id
    rw [condMutualInfoJointRV_def, condMutualInfoJoint_congr hid, condMutualInfoJoint_compProd,
      condMutualInfoKernel_def]
    simp_rw [Kernel.prod_apply, mutualInfo_prod, lintegral_zero]
  · rw [mutualInfoRV_def, pos_iff_ne_zero]
    intro h0
    have hprod := (mutualInfo_eq_zero_iff).1 h0
    have hff := congrArg (fun m : Measure (Bool × Bool) ↦ m {(false, false)}) hprod
    rw [markovChainBoolMeasure_xz_singleton, markovChainBoolMeasure_marginals.2.2.1,
      markovChainBoolMeasure_marginals.2.2.2, uniformBoolProd_singleton] at hff
    simp only [↓reduceIte] at hff
    have hne : (5 / 16 : ℝ≥0) ≠ 4⁻¹ := by norm_num
    exact hne (ENNReal.coe_inj.1 (by simpa using hff))
  · have hne : ∀ p : Bool × Bool, (uniformBoolMeasure.prod uniformBoolMeasure) {p} ≠ 0 := by
      intro p
      rw [uniformBoolProd_singleton]
      simp
    have hXZ_val : mutualInfoRV (fun p ↦ p.1) (fun p ↦ p.2.2) markovChainBoolMeasure =
        ENNReal.ofReal ((5 * Real.log 5 + 3 * Real.log 3 - 16 * Real.log 2) / 8) := by
      rw [mutualInfoRV_def, mutualInfo_def, markovChainBoolMeasure_marginals.2.2.1,
        markovChainBoolMeasure_marginals.2.2.2, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
        markovChainBoolMeasure_xz_singleton, uniformBoolProd_singleton, measure_univ,
        ENNReal.toReal_one, add_sub_cancel_right]
      norm_num
      have h5 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        ring
      have h3 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        ring
      rw [h5, h3]
      ring_nf
    have hXY_val : mutualInfoRV (fun p ↦ p.1) (fun p ↦ p.2.1) markovChainBoolMeasure =
        ENNReal.ofReal ((3 * Real.log 3 - 4 * Real.log 2) / 4) := by
      rw [mutualInfoRV_def, mutualInfo_def, markovChainBoolMeasure_marginals.1,
        markovChainBoolMeasure_marginals.2.1, TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
        markovChainBoolMeasure_xy_singleton, uniformBoolProd_singleton, measure_univ,
        ENNReal.toReal_one, add_sub_cancel_right]
      norm_num
      have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
        Real.log_div (by norm_num) (by norm_num)
      have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [h32, h12]
      ring_nf
    rw [hXZ_val, hXY_val, ENNReal.ofReal_lt_ofReal_iff]
    · have hpow : Real.log ((5 : ℝ) ^ 5) < Real.log ((3 : ℝ) ^ 3 * (2 : ℝ) ^ 8) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
        Real.log_pow] at hpow
      push_cast at hpow
      linarith
    · have hpow0 : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hpow0
      push_cast at hpow0
      linarith
  · have hxy : (xorCouplingBoolMeasure.map fun q ↦ (q.1, q.2.1)) =
        uniformBoolMeasure.prod uniformBoolMeasure := by
      rw [xorCouplingBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id
    rw [mutualInfoRV_def, hxy, mutualInfo_prod]
  · rw [mutualInfoRV_def, xorCoupling_xz_eq_prod, mutualInfo_prod]
  · have hxy : mutualInfoRV (fun q ↦ q.2.1) (fun q ↦ q.1) xorCouplingBoolMeasure = 0 := by
      rw [mutualInfoRV_comm (by fun_prop) (by fun_prop)]
      have hxy' : (xorCouplingBoolMeasure.map fun q ↦ (q.1, q.2.1)) =
          uniformBoolMeasure.prod uniformBoolMeasure := by
        rw [xorCouplingBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
        exact Measure.map_id
      rw [mutualInfoRV_def, hxy', mutualInfo_prod]
    have hpair : (fun q : Bool × Bool × Bool ↦ q.2) = fun q ↦ (q.2.1, q.2.2) := rfl
    rw [hpair,
      mutualInfoRV_pair_eq_add_condMutualInfoJointRV (by fun_prop) (by fun_prop) (by fun_prop),
      hxy, zero_add, xorCoupling_condMutualInfoJoint]
  · rw [xorCoupling_condMutualInfoJoint, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two

end Witnesses

end InformationTheory
