module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.LautumInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Symmetrized KL Information, Conditional Lautum Information, and Palomar–Verdú Expansions

This module develops **symmetrized Kullback–Leibler information**
$I_{\mathrm{SKL}}(\rho) = I(\rho) + L(\rho) = D_{\mathrm{J}}(\rho, \rho_1 \otimes \rho_2)$ on
general measurable spaces, **conditional lautum information** $L_P(X; Y \mid Z)$ and
**conditional symmetrized KL information** $I_{\mathrm{SKL}, P}(X; Y \mid Z)$ on standard Borel
spaces, Palomar–Verdú's coordinate-projection expansion of $L_P(X; (Y, Z)) - L_P(X; Y)$, and
monotonicity of $L_P$ and $I_{\mathrm{SKL}, P}$ under dropping conditioning coordinates.

## Main declarations

* `InformationTheory.symKLInfo`, `InformationTheory.symKLInfo_def`,
  `InformationTheory.symKLInfo_eq_add`, `InformationTheory.symKLInfo_eq_jeffreysDiv`,
  `InformationTheory.symKLInfo_swap`, `InformationTheory.symKLInfo_eq_zero_iff`,
  `InformationTheory.symKLInfoRV`, `InformationTheory.symKLInfoRV_def`,
  `InformationTheory.symKLInfoRV_eq_add`, `InformationTheory.symKLInfoRV_comm`,
  `InformationTheory.symKLInfoRV_eq_zero_iff_indepFun`: symmetrized KL information and its
  equivalence with Jeffreys divergence against the marginal product.
* `InformationTheory.condLautumInfoRV`, `InformationTheory.condLautumInfoRV_def`,
  `InformationTheory.condLautumInfoRV_comm`,
  `InformationTheory.condLautumInfoRV_eq_zero_of_indepFun`,
  `InformationTheory.condSymKLInfoRV`, `InformationTheory.condSymKLInfoRV_def`,
  `InformationTheory.condSymKLInfoRV_comm`,
  `InformationTheory.condSymKLInfoRV_eq_zero_of_indepFun`: conditional lautum and conditional
  symmetrized KL information.
* `InformationTheory.lautumInfoRV_prod_right_eq_add_lintegral`,
  `InformationTheory.lautumInfoRV_prod_left_eq_add_lintegral`,
  `InformationTheory.lautumInfoRV_le_prod_right`, `InformationTheory.lautumInfoRV_le_prod_left`,
  `InformationTheory.symKLInfoRV_le_prod_right`, `InformationTheory.symKLInfoRV_le_prod_left`,
  `InformationTheory.symKLInfoRV_prod_right_sub_eq`: Palomar–Verdú lautum and SKL expansions and
  monotonicity.
* `InformationTheory.exists_symKLInfo_pos_and_zero`: Boolean product vs correlated mixture
  witness.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

section SymKLInfo

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]

/-- The **symmetrized KL information** of a joint measure $\rho$ on $\alpha \times \beta$, equal to
$I(\rho) + L(\rho) = D_{\mathrm{J}}(\rho, \rho_1 \otimes \rho_2)$. -/
noncomputable def symKLInfo (ρ : Measure (α × β)) : ℝ≥0∞ :=
  mutualInfo ρ + lautumInfo ρ

/-- Definitional unfolding of `symKLInfo`. -/
theorem symKLInfo_def (ρ : Measure (α × β)) :
    symKLInfo ρ = mutualInfo ρ + lautumInfo ρ := by rfl

/-- Additive expansion of `symKLInfo` into mutual information plus lautum information. -/
theorem symKLInfo_eq_add (ρ : Measure (α × β)) :
    symKLInfo ρ = mutualInfo ρ + lautumInfo ρ := by rfl

/-- Identification of `symKLInfo` with Jeffreys divergence against the product of marginals. -/
theorem symKLInfo_eq_jeffreysDiv (ρ : Measure (α × β)) :
    symKLInfo ρ = jeffreysDiv ρ (ρ.fst.prod ρ.snd) := by
  rw [symKLInfo_def, mutualInfo_def, lautumInfo_def, jeffreysDiv_def]

/-- For a probability measure $\rho$ on $\alpha \times \beta$, symmetrized KL information
vanishes if and only if $\rho$ equals the product of its marginals. -/
@[simp, grind =]
theorem symKLInfo_eq_zero_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] :
    symKLInfo ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [symKLInfo_def, add_eq_zero, mutualInfo_eq_zero_iff, lautumInfo_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- Symmetrized KL information is invariant under swapping coordinates of a probability measure. -/
theorem symKLInfo_swap (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    symKLInfo (ρ.map Prod.swap) = symKLInfo ρ := by
  rw [symKLInfo_def, mutualInfo_swap, lautumInfo_swap, ← symKLInfo_def]

/-- The **symmetrized KL information of two random variables** $X : \Omega \to \alpha$ and
$Y : \Omega \to \beta$ under a measure $P$ on $\Omega$. -/
noncomputable def symKLInfoRV (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  symKLInfo (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `symKLInfoRV`. -/
theorem symKLInfoRV_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    symKLInfoRV X Y P = symKLInfo (P.map fun ω ↦ (X ω, Y ω)) := by rfl

/-- Decomposition of `symKLInfoRV` as `mutualInfoRV X Y P + lautumInfoRV X Y P`. -/
theorem symKLInfoRV_eq_add (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    symKLInfoRV X Y P = mutualInfoRV X Y P + lautumInfoRV X Y P := by
  rw [symKLInfoRV_def, symKLInfo_def, mutualInfoRV_def, lautumInfoRV_def]

/-- Symmetry of symmetrized KL information of two almost-everywhere measurable random variables. -/
theorem symKLInfoRV_comm {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symKLInfoRV X Y P = symKLInfoRV Y X P := by
  rw [symKLInfoRV_eq_add, mutualInfoRV_comm hX hY, lautumInfoRV_comm hX hY, ← symKLInfoRV_eq_add]

/-- Two almost-everywhere measurable random variables under a probability measure $P$ are
independent if and only if their symmetrized KL information vanishes. -/
theorem symKLInfoRV_eq_zero_iff_indepFun {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    symKLInfoRV X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [symKLInfoRV_eq_add, add_eq_zero, mutualInfoRV_eq_zero_iff_indepFun hX hY,
    lautumInfoRV_eq_zero_iff_indepFun hX hY, and_self]

end SymKLInfo

section ConditionalLautumAndSymKL

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [MeasurableSpace Ω]

/-- The **conditional lautum information** $L_P(X; Y \mid Z) \in [0, \infty]$ of two random
variables $X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ given $Z : \Omega \to \gamma$ under a
finite measure $P$, defined by integrating the fiberwise lautum information of the regular
conditional distribution $\kappa_{(X,Y)\mid Z}$ against $Z_\# P$. -/
noncomputable def condLautumInfoRV (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  ∫⁻ z, lautumInfo (ρ.condKernel z) ∂ρ.fst

/-- Definitional unfolding of `condLautumInfoRV`. -/
theorem condLautumInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    condLautumInfoRV X Y Z P =
      let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
      ∫⁻ z, lautumInfo (ρ.condKernel z) ∂ρ.fst := by rfl

/-- The **conditional symmetrized KL information** $I_{\mathrm{SKL}, P}(X; Y \mid Z) =
I_P(X; Y \mid Z) + L_P(X; Y \mid Z)$. -/
noncomputable def condSymKLInfoRV (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV X Y Z P + condLautumInfoRV X Y Z P

/-- Definitional unfolding of `condSymKLInfoRV`. -/
theorem condSymKLInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    condSymKLInfoRV X Y Z P = condMutualInfoRV X Y Z P + condLautumInfoRV X Y Z P := by rfl

/-- Conditional lautum information is symmetric in its first two random-variable arguments. -/
theorem condLautumInfoRV_comm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condLautumInfoRV X Y Z P = condLautumInfoRV Y X Z P := by
  let ρ₁ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρ₂ := P.map fun ω ↦ (Z ω, (Y ω, X ω))
  have : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ₂ := Measure.isFiniteMeasure_map _ _
  have hρ₂ : ρ₂ = ρ₁.map (Prod.map id Prod.swap) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_swap).aemeasurable (hZ.prodMk (hX.prodMk hY))]
    rfl
  have hfst : ρ₂.fst = ρ₁.fst := by
    rw [hρ₂, Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_swap)]
    rfl
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ (ρ₁.condKernel.map Prod.swap) := by
    rw [hfst, hρ₂]
    conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_swap) hs,
      Measure.compProd_apply hs, Measure.compProd_apply
        ((measurable_id.prodMap measurable_swap) hs)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.map_apply _ measurable_swap,
      Measure.map_apply measurable_swap (measurable_prodMk_left hs)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd (ρ₁.condKernel.map Prod.swap) hcomp
  rw [condLautumInfoRV_def, condLautumInfoRV_def]
  dsimp only
  rw [hfst]
  refine lintegral_congr_ae ?_
  filter_upwards [hfst ▸ hae] with z hz
  rw [← hz, Kernel.map_apply _ measurable_swap, lautumInfo_swap]

/-- Conditional symmetrized KL information is symmetric in its first two arguments. -/
theorem condSymKLInfoRV_comm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condSymKLInfoRV X Y Z P = condSymKLInfoRV Y X Z P := by
  rw [condSymKLInfoRV_def, condMutualInfoRV_comm hX hY hZ, condLautumInfoRV_comm hX hY hZ,
    ← condSymKLInfoRV_def]

/-- If $X$ is independent of $(Y, Z)$ under $P$, then $L_P(X; Y \mid Z) = 0$. -/
theorem condLautumInfoRV_eq_zero_of_indepFun {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (hind : X ⟂ᵢ[P] fun ω ↦ (Y ω, Z ω)) :
    condLautumInfoRV X Y Z P = 0 := by
  let ρ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  have hm_ρ : AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) P := hZ.prodMk (hX.prodMk hY)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let ρZY := P.map fun ω ↦ (Z ω, Y ω)
  have : IsProbabilityMeasure ρZY :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hY) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let κ : Kernel γ (α × β) := Kernel.prod (Kernel.const γ (P.map X)) ρZY.condKernel
  have hcomp : ρ = ρ.fst ⊗ₘ κ := by
    have hprod : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
        (P.map X).prod (P.map fun ω ↦ (Y ω, Z ω)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX (hY.prodMk hZ)).1 hind
    have hρ_eq : ρ = (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map
        (fun q : α × (β × γ) ↦ (q.2.2, (q.1, q.2.1))) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk (hY.prodMk hZ))]
      rfl
    have hYZ_eq : P.map (fun ω ↦ (Y ω, Z ω)) = ρZY.map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hZ.prodMk hY)]
      rfl
    have hfst : ρ.fst = ρZY.fst := by
      rw [Measure.fst_map_prodMk₀ hZ (hX.prodMk hY), Measure.fst_map_prodMk₀ hZ hY]
    rw [hfst, hρ_eq, hprod, hYZ_eq]
    conv_lhs => rw [← ρZY.disintegrate ρZY.condKernel]
    ext s hs
    have hm1 : Measurable (fun q : α × (β × γ) ↦ (q.2.2, (q.1, q.2.1))) := by fun_prop
    rw [Measure.map_apply hm1 hs, Measure.prod_apply (hm1 hs),
      Measure.compProd_apply hs]
    have hswap : ∀ x : α,
        ((ρZY.fst ⊗ₘ ρZY.condKernel).map Prod.swap) {p : β × γ | (p.2, (x, p.1)) ∈ s} =
          ∫⁻ z, ρZY.condKernel z {y : β | (z, (x, y)) ∈ s} ∂ρZY.fst := fun x ↦ by
      have hm2 : MeasurableSet {p : β × γ | (p.2, (x, p.1)) ∈ s} :=
        (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)) hs
      rw [Measure.map_apply measurable_swap hm2,
        Measure.compProd_apply (measurable_swap hm2)]
      rfl
    have hswap' :
        ∀ x : α,
          ((ρZY.fst ⊗ₘ ρZY.condKernel).map Prod.swap)
            (Prod.mk x ⁻¹' ((fun q : α × (β × γ) ↦ (q.2.2, (q.1, q.2.1))) ⁻¹' s)) =
          ∫⁻ z, ρZY.condKernel z {y : β | (z, (x, y)) ∈ s} ∂ρZY.fst := hswap
    rw [lintegral_congr hswap']
    have hm_int : Measurable
        (fun p : α × γ ↦ ρZY.condKernel p.2 {y : β | (p.2, (p.1, y)) ∈ s}) := by
      have hset : MeasurableSet ((fun q : (α × γ) × β ↦ (q.1.2, (q.1.1, q.2))) ⁻¹' s) :=
        (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)) hs
      exact (Kernel.comap ρZY.condKernel Prod.snd measurable_snd).measurable_kernel_prodMk_left hset
    rw [lintegral_lintegral_swap hm_int.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ hcomp
  rw [condLautumInfoRV_def]
  refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans lintegral_zero
  rw [← hz]
  dsimp [κ]
  rw [Kernel.prod_apply, Kernel.const_apply, lautumInfo_prod]

/-- If $X$ is independent of $(Y, Z)$ under $P$, then $I_{\mathrm{SKL}, P}(X; Y \mid Z) = 0$. -/
theorem condSymKLInfoRV_eq_zero_of_indepFun {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (hind : X ⟂ᵢ[P] fun ω ↦ (Y ω, Z ω)) :
    condSymKLInfoRV X Y Z P = 0 := by
  rw [condSymKLInfoRV_def, condMutualInfoRV_eq_zero_of_indepFun hX hY hZ hind,
    condLautumInfoRV_eq_zero_of_indepFun hX hY hZ hind, zero_add]

end ConditionalLautumAndSymKL

section PalomarVerduExpansion

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]

private lemma klDiv_map_measurableEquiv_symkl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma lautumInfoRV_prod_right_eq_add_lintegral_aux
    [StandardBorelSpace γ] [Nonempty γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    let μ_YZ := P.map fun ω ↦ (Y ω, Z ω)
    let ρ := P.map fun ω ↦ ((X ω, Y ω), Z ω)
    lautumInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      lautumInfoRV X Y P +
        ∫⁻ p : α × β, klDiv (μ_YZ.condKernel p.2) (ρ.condKernel p)
          ∂((P.map X).prod (P.map Y)) := by
  intro μ_YZ ρ
  let μ_XY := P.map fun ω ↦ (X ω, Y ω)
  have hm_XY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hm_YZ : AEMeasurable (fun ω ↦ (Y ω, Z ω)) P := hY.prodMk hZ
  have hm_ρ : AEMeasurable (fun ω ↦ ((X ω, Y ω), Z ω)) P := hm_XY.prodMk hZ
  have hm_joint : AEMeasurable (fun ω ↦ (X ω, (Y ω, Z ω))) P := hX.prodMk hm_YZ
  have : IsProbabilityMeasure μ_XY :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_XY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ_YZ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_YZ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_ρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, (Y ω, Z ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_joint MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let e : α × (β × γ) ≃ᵐ (α × β) × γ := MeasurableEquiv.prodAssoc.symm
  have hmap_joint : (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map e = ρ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hm_joint]
    rfl
  let κYZ : Kernel (α × β) γ :=
    Kernel.comap μ_YZ.condKernel Prod.snd measurable_snd
  have hmap_prod :
      (((P.map fun ω ↦ (X ω, (Y ω, Z ω))).fst).prod
        (P.map fun ω ↦ (X ω, (Y ω, Z ω))).snd).map e =
        ((P.map X).prod (P.map Y)) ⊗ₘ κYZ := by
    rw [Measure.fst_map_prodMk₀ hX hm_YZ, Measure.snd_map_prodMk₀ hX hm_YZ]
    have hYZ_dis : μ_YZ = (P.map Y) ⊗ₘ μ_YZ.condKernel := by
      have hfst_YZ : μ_YZ.fst = P.map Y := Measure.fst_map_prodMk₀ hY hZ
      conv_lhs => rw [← μ_YZ.disintegrate μ_YZ.condKernel]
      rw [hfst_YZ]
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs),
      Measure.compProd_apply hs]
    have h1 : ∀ x : α,
        μ_YZ {yz : β × γ | ((x, yz.1), yz.2) ∈ s} =
          ∫⁻ y : β, μ_YZ.condKernel y {z : γ | ((x, y), z) ∈ s} ∂P.map Y := fun x ↦ by
      have hset : MeasurableSet {yz : β × γ | ((x, yz.1), yz.2) ∈ s} :=
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hs
      conv_lhs => rw [hYZ_dis, Measure.compProd_apply hset]
      rfl
    have h1' :
        ∀ x : α,
          μ_YZ (Prod.mk x ⁻¹' (e ⁻¹' s)) =
            ∫⁻ y : β, μ_YZ.condKernel y {z : γ | ((x, y), z) ∈ s} ∂P.map Y := h1
    rw [lintegral_congr h1', MeasureTheory.lintegral_prod]
    · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [Kernel.comap_apply]
      rfl
    · exact (κYZ.measurable_kernel_prodMk_left hs).aemeasurable
  have hρ_fst : ρ.fst = μ_XY := Measure.fst_map_prodMk₀ hm_XY hZ
  have hXY_fst : μ_XY.fst = P.map X := Measure.fst_map_prodMk₀ hX hY
  have hXY_snd : μ_XY.snd = P.map Y := Measure.snd_map_prodMk₀ hX hY
  rw [lautumInfoRV_def, lautumInfo_def,
    ← klDiv_map_measurableEquiv_symkl _ _ e, hmap_joint, hmap_prod]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [hρ_fst, TauCeti.klDiv_compProd_eq_add_lintegral]
  congr 1
  rw [lautumInfoRV_def, lautumInfo_def, hXY_fst, hXY_snd]

/-- **Palomar–Verdú lautum information expansion** (right-coordinate chain expansion): for
almost-everywhere measurable random variables $X, Y, Z$ under a probability measure $P$ with
$Z$ taking values in a nonempty standard Borel space,
$L_P(X; (Y, Z)) = L_P(X; Y) +
\int D(P_{Z \mid Y=y} \Vert P_{Z \mid X=x, Y=y})\,d(P_X \otimes P_Y)$. -/
theorem lautumInfoRV_prod_right_eq_add_lintegral [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    let μ_YZ := P.map fun ω ↦ (Y ω, Z ω)
    let ρ := P.map fun ω ↦ ((X ω, Y ω), Z ω)
    lautumInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      lautumInfoRV X Y P +
        ∫⁻ p : α × β, klDiv (μ_YZ.condKernel p.2) (ρ.condKernel p)
          ∂((P.map X).prod (P.map Y)) :=
  lautumInfoRV_prod_right_eq_add_lintegral_aux hX hY hZ

/-- **Symmetrized Palomar–Verdú lautum expansion** (left-coordinate chain expansion):
$L_P((X, Z); Y) = L_P(X; Y) +
\int D(P_{Z \mid X=x} \Vert P_{Z \mid X=x, Y=y})\,d(P_X \otimes P_Y)$. -/
theorem lautumInfoRV_prod_left_eq_add_lintegral [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    let μ_XZ := P.map fun ω ↦ (X ω, Z ω)
    let ρ := P.map fun ω ↦ ((Y ω, X ω), Z ω)
    lautumInfoRV (fun ω ↦ (X ω, Z ω)) Y P =
      lautumInfoRV X Y P +
        ∫⁻ p : β × α, klDiv (μ_XZ.condKernel p.2) (ρ.condKernel p)
          ∂((P.map Y).prod (P.map X)) := by
  rw [lautumInfoRV_comm (hX.prodMk hZ) hY, lautumInfoRV_comm hX hY]
  exact lautumInfoRV_prod_right_eq_add_lintegral hY hX hZ

/-- **Monotonicity of lautum information** under dropping a coordinate on the right:
$L_P(X; Y) \le L_P(X; (Y, Z))$. -/
theorem lautumInfoRV_le_prod_right [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    lautumInfoRV X Y P ≤ lautumInfoRV X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [lautumInfoRV_prod_right_eq_add_lintegral hX hY hZ]
  exact le_self_add

/-- **Monotonicity of lautum information** under dropping a coordinate on the left:
$L_P(X; Y) \le L_P((X, Z); Y)$. -/
theorem lautumInfoRV_le_prod_left [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    lautumInfoRV X Y P ≤ lautumInfoRV (fun ω ↦ (X ω, Z ω)) Y P := by
  rw [lautumInfoRV_comm (hX.prodMk hZ) hY, lautumInfoRV_comm hX hY]
  exact lautumInfoRV_le_prod_right hY hX hZ

private lemma mutualInfoRV_prod_swap_right {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P = mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P := by
  have hm_joint : AEMeasurable (fun ω ↦ (X ω, (Y ω, Z ω))) P := hX.prodMk (hY.prodMk hZ)
  have hm_swap : AEMeasurable (fun ω ↦ (X ω, (Z ω, Y ω))) P := hX.prodMk (hZ.prodMk hY)
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, (Y ω, Z ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_joint MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω, (Z ω, Y ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm_swap MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hswap : (P.map fun ω ↦ (X ω, (Z ω, Y ω))) =
      (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map (Prod.map id Prod.swap) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_swap).aemeasurable
      hm_joint]
    rfl
  have hinv : (P.map fun ω ↦ (X ω, (Y ω, Z ω))) =
      (P.map fun ω ↦ (X ω, (Z ω, Y ω))).map (Prod.map id Prod.swap) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_swap).aemeasurable
      hm_swap]
    rfl
  rw [mutualInfoRV_def, mutualInfoRV_def]
  exact le_antisymm
    (by rw [hswap]; exact mutualInfo_map_prodMap_le _ measurable_id measurable_swap)
    (by rw [hinv]; exact mutualInfo_map_prodMap_le _ measurable_id measurable_swap)

/-- **Monotonicity of symmetrized KL information** under dropping a coordinate on the right:
$I_{\mathrm{SKL}, P}(X; Y) \le I_{\mathrm{SKL}, P}(X; (Y, Z))$. -/
theorem symKLInfoRV_le_prod_right [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    symKLInfoRV X Y P ≤ symKLInfoRV X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [symKLInfoRV_eq_add, symKLInfoRV_eq_add]
  refine add_le_add ?_ (lautumInfoRV_le_prod_right hX hY hZ)
  rw [← mutualInfoRV_prod_swap_right hX hY hZ, mutualInfoRV_prod_right_eq_add hX hZ hY]
  exact le_self_add

/-- **Monotonicity of symmetrized KL information** under dropping a coordinate on the left:
$I_{\mathrm{SKL}, P}(X; Y) \le I_{\mathrm{SKL}, P}((X, Z); Y)$. -/
theorem symKLInfoRV_le_prod_left [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace γ] [Nonempty γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    symKLInfoRV X Y P ≤ symKLInfoRV (fun ω ↦ (X ω, Z ω)) Y P := by
  rw [symKLInfoRV_comm (hX.prodMk hZ) hY, symKLInfoRV_comm hX hY]
  exact symKLInfoRV_le_prod_right hY hX hZ

/-- **Palomar–Verdú SKL difference decomposition**: when $I_P(X; Y) < \infty$ and
$L_P(X; Y) < \infty$, the nonnegative difference
$I_{\mathrm{SKL}, P}(X; (Y, Z)) - I_{\mathrm{SKL}, P}(X; Y)$ splits exactly into conditional mutual
information plus the integrated reverse conditional KL term:
$(I_{\mathrm{SKL}, P}(X; (Y, Z))).\mathrm{toReal} - (I_{\mathrm{SKL}, P}(X; Y)).\mathrm{toReal} =
  (I_P(X; Z \mid Y)).\mathrm{toReal} + (\int D(P_{Z \mid Y} \Vert P_{Z \mid X, Y}))_{\mathbb{R}}$
whenever all extended-nonnegative quantities are finite. -/
theorem symKLInfoRV_prod_right_sub_eq [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace γ] [Nonempty γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hI_fin : mutualInfoRV X Y P ≠ ∞) (hL_fin : lautumInfoRV X Y P ≠ ∞)
    (hcond_fin : condMutualInfoRV X Z Y P ≠ ∞)
    (hlautum_gap_fin :
      ∫⁻ p : α × β,
        klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel p.2)
          ((P.map fun ω ↦ ((X ω, Y ω), Z ω)).condKernel p)
        ∂((P.map X).prod (P.map Y)) ≠ ∞) :
    (symKLInfoRV X (fun ω ↦ (Y ω, Z ω)) P).toReal - (symKLInfoRV X Y P).toReal =
      (condMutualInfoRV X Z Y P).toReal +
        (∫⁻ p : α × β,
          klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel p.2)
            ((P.map fun ω ↦ ((X ω, Y ω), Z ω)).condKernel p)
          ∂((P.map X).prod (P.map Y))).toReal := by
  have hmi_eq : mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoRV X Y P + condMutualInfoRV X Z Y P := by
    rw [← mutualInfoRV_prod_swap_right hX hY hZ, mutualInfoRV_prod_right_eq_add hX hZ hY]
  have h1 : symKLInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      symKLInfoRV X Y P + (condMutualInfoRV X Z Y P +
        ∫⁻ p : α × β,
          klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel p.2)
            ((P.map fun ω ↦ ((X ω, Y ω), Z ω)).condKernel p)
          ∂((P.map X).prod (P.map Y))) := by
    rw [symKLInfoRV_eq_add, symKLInfoRV_eq_add, hmi_eq,
      lautumInfoRV_prod_right_eq_add_lintegral hX hY hZ]
    ac_rfl
  have hsym_fin : symKLInfoRV X Y P ≠ ∞ := by
    rw [symKLInfoRV_eq_add]
    exact ENNReal.add_ne_top.mpr ⟨hI_fin, hL_fin⟩
  have hrhs_fin : condMutualInfoRV X Z Y P +
      ∫⁻ p : α × β,
        klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel p.2)
          ((P.map fun ω ↦ ((X ω, Y ω), Z ω)).condKernel p)
        ∂((P.map X).prod (P.map Y)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hcond_fin, hlautum_gap_fin⟩
  rw [h1, ENNReal.toReal_add hsym_fin hrhs_fin, ENNReal.toReal_add hcond_fin hlautum_gap_fin]
  ring

end PalomarVerduExpansion

section Witnesses

/-- Non-vacuity witness on `Bool × Bool`: the uniform product measure has zero lautum and
symmetrized KL information, whereas the strictly positive convex mixture
`(1/4) δ_(false,false) + (1/4) δ_(true,true) + (1/2) u` has strictly positive finite lautum and
symmetrized KL information. -/
theorem exists_symKLInfo_pos_and_zero :
    let u₁ : Measure Bool :=
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac true
    let u : Measure (Bool × Bool) := u₁.prod u₁
    let ρ : Measure (Bool × Bool) :=
      ((4⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) +
        ((4⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true) +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • u
    IsProbabilityMeasure u ∧ IsProbabilityMeasure ρ ∧
      lautumInfo u = 0 ∧ symKLInfo u = 0 ∧
      0 < lautumInfo ρ ∧ lautumInfo ρ ≠ ∞ ∧
      0 < symKLInfo ρ ∧ symKLInfo ρ ≠ ∞ := by
  intro u₁ u ρ
  have hu1 : IsProbabilityMeasure u₁ := ⟨by
    simp only [u₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)⟩
  have hu : IsProbabilityMeasure u := by dsimp [u]; infer_instance
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)⟩
  have hl0 : lautumInfo u = 0 := lautumInfo_prod u₁ u₁
  have hs0 : symKLInfo u = 0 := by rw [symKLInfo_def, mutualInfo_prod, hl0, add_zero]
  have hdiag_fst :
      ((Measure.dirac (false, false) : Measure (Bool × Bool)).fst) = Measure.dirac false := by
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  have hdiag_fst2 :
      ((Measure.dirac (true, true) : Measure (Bool × Bool)).fst) = Measure.dirac true := by
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  have hdiag_snd :
      ((Measure.dirac (false, false) : Measure (Bool × Bool)).snd) = Measure.dirac false := by
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
  have hdiag_snd2 :
      ((Measure.dirac (true, true) : Measure (Bool × Bool)).snd) = Measure.dirac true := by
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
  have hu_fst : u.fst = u₁ := Measure.fst_prod
  have hu_snd : u.snd = u₁ := Measure.snd_prod
  have h4 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)
  have hfst : ρ.fst = u₁ := by
    ext s _
    simp only [ρ, Measure.fst_apply (MeasurableSet.of_discrete : MeasurableSet s),
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hm1 : Measure.dirac (false, false) (Prod.fst ⁻¹' s) = Measure.dirac false s := by
      rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete,
        ← Measure.fst, hdiag_fst]
    have hm2 : Measure.dirac (true, true) (Prod.fst ⁻¹' s) = Measure.dirac true s := by
      rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete,
        ← Measure.fst, hdiag_fst2]
    have hm3 : u (Prod.fst ⁻¹' s) = u₁ s := by
      rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete, ← Measure.fst, hu_fst]
    rw [hm1, hm2, hm3]
    simp only [u₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ((4⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s +
          ((4⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s)
        = (((4⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) *
            Measure.dirac false s +
          (((4⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) *
            Measure.dirac true s := by ring
      _ = _ := by rw [h4]
  have hsnd : ρ.snd = u₁ := by
    ext s _
    simp only [ρ, Measure.snd_apply (MeasurableSet.of_discrete : MeasurableSet s),
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hm1 : Measure.dirac (false, false) (Prod.snd ⁻¹' s) = Measure.dirac false s := by
      rw [← Measure.map_apply measurable_snd MeasurableSet.of_discrete,
        ← Measure.snd, hdiag_snd]
    have hm2 : Measure.dirac (true, true) (Prod.snd ⁻¹' s) = Measure.dirac true s := by
      rw [← Measure.map_apply measurable_snd MeasurableSet.of_discrete,
        ← Measure.snd, hdiag_snd2]
    have hm3 : u (Prod.snd ⁻¹' s) = u₁ s := by
      rw [← Measure.map_apply measurable_snd MeasurableSet.of_discrete, ← Measure.snd, hu_snd]
    rw [hm1, hm2, hm3]
    simp only [u₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ((4⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s +
          ((4⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s)
        = (((4⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) *
            Measure.dirac false s +
          (((4⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) *
            Measure.dirac true s := by ring
      _ = _ := by rw [h4]
  have hprod_eq : ρ.fst.prod ρ.snd = u := by rw [hfst, hsnd]
  have hu1_false : u₁ {false} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp [u₁, Measure.dirac_apply']
  have hu1_true : u₁ {true} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp [u₁, Measure.dirac_apply']
  have hu_pt : u {(false, false)} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have hset : ({(false, false)} : Set (Bool × Bool)) = {false} ×ˢ {false} := by
      ext ⟨a, b⟩; simp
    rw [hset, Measure.prod_prod, hu1_false, ← ENNReal.coe_mul]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)
  have hne : ρ ≠ ρ.fst.prod ρ.snd := by
    rw [hprod_eq]
    intro heq
    have hpt := congrArg (fun m : Measure (Bool × Bool) ↦ m {(false, false)}) heq
    simp only [ρ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Prod.mk.injEq, and_self, ↓reduceIte, Pi.one_apply, mul_one,
      Bool.true_eq_false, mul_zero, add_zero, hu_pt] at hpt
    have hpt' := congrArg ENNReal.toReal hpt
    rw [ENNReal.toReal_add ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)] at hpt'
    norm_num [ENNReal.toReal_mul] at hpt'
  have hl_pos : 0 < lautumInfo ρ :=
    pos_iff_ne_zero.mpr (mt lautumInfo_eq_zero_iff.mp hne)
  have hs_pos : 0 < symKLInfo ρ :=
    pos_iff_ne_zero.mpr (mt symKLInfo_eq_zero_iff.mp hne)
  have hρ_ac_u : ρ ≪ u := by
    intro s hs
    have hu_pt2 : u {(true, true)} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      have hset : ({(true, true)} : Set (Bool × Bool)) = {true} ×ˢ {true} := by
        ext ⟨a, b⟩; simp
      rw [hset, Measure.prod_prod, hu1_true, ← ENNReal.coe_mul]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ext; norm_num)
    have hd1 : Measure.dirac (false, false) s = 0 := by
      by_contra h
      have hmem : (false, false) ∈ s := by
        by_contra hn
        exact h (by simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), hn])
      have hu_pos : 0 < u s := by
        have hle : u {(false, false)} ≤ u s := measure_mono (Set.singleton_subset_iff.mpr hmem)
        rw [hu_pt] at hle
        exact lt_of_lt_of_le (by simp) hle
      exact hu_pos.ne' hs
    have hd2 : Measure.dirac (true, true) s = 0 := by
      by_contra h
      have hmem : (true, true) ∈ s := by
        by_contra hn
        exact h (by simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), hn])
      have hu_pos : 0 < u s := by
        have hle : u {(true, true)} ≤ u s := measure_mono (Set.singleton_subset_iff.mpr hmem)
        rw [hu_pt2] at hle
        exact lt_of_lt_of_le (by simp) hle
      exact hu_pos.ne' hs
    simp [ρ, hd1, hd2, hs]
  have hu_ac_ρ : u ≪ ρ := by
    intro s hs
    simp only [ρ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_eq_zero] at hs
    have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    exact (mul_eq_zero.mp hs.2).resolve_left hhalf
  have hmi_fin : mutualInfo ρ ≠ ∞ := by
    rw [mutualInfo_def, hprod_eq]
    exact klDiv_ne_top hρ_ac_u Integrable.of_finite
  have hl_fin : lautumInfo ρ ≠ ∞ := by
    rw [lautumInfo_def, hprod_eq]
    exact klDiv_ne_top hu_ac_ρ Integrable.of_finite
  have hs_fin : symKLInfo ρ ≠ ∞ := by
    rw [symKLInfo_def]
    exact ENNReal.add_ne_top.mpr ⟨hmi_fin, hl_fin⟩
  exact ⟨hu, hρ, hl0, hs0, hl_pos, hl_fin, hs_pos, hs_fin⟩

end Witnesses

end InformationTheory
end
