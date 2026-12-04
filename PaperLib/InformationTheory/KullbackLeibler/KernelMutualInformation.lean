module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Conditional Mutual Information, Chain Rule, and Lusin Fiber Factorization

This module develops conditional mutual information $I_P(X; Y \mid Z)$ of random variables on
standard Borel spaces via regular conditional probability kernels
(`MeasureTheory.Measure.condKernel`), together with almost-everywhere and measurable-equivalence
invariance of random-variable mutual information, the general chain rule
$I_P(X; (Y, Z)) = I_P(X; Z) + I_P(X; Y \mid Z)$, the finite discrete conditioning decomposition
$I_P(X; Y \mid Z) = \sum_z P(Z = z)\,I_{P(\cdot \mid Z = z)}(X; Y)$, vanishing under conditional
independence or degenerate conditioning, the self-information upper bound $I_P(X; Y) \le I_P(X; X)$,
Lusin fiber factorization on standard Borel spaces, and explicit Boolean parity witnesses.

## Main declarations

* `InformationTheory.kernelMutualInfoRV_congr_ae`,
  `InformationTheory.kernelMutualInfoRV_eq_of_comp_ae`,
  `InformationTheory.kernelMutualInfoRV_comp_equiv`,
  `InformationTheory.kernelCond_eq_self_of_measure_eq_one`,
  `InformationTheory.kernelMutualInfoRV_cond_of_measure_eq_one`: a.e. congruence, two-sided
  measurable equivalence invariance, and full-measure conditioning invariance for `mutualInfoRV`.
* `InformationTheory.kernelCondMutualInfoRV`, `InformationTheory.kernelCondMutualInfoRV_def`,
  `InformationTheory.kernelCondMutualInfoRV_zero`,
  `InformationTheory.kernelCondMutualInfoRV_congr_ae`,
  `InformationTheory.kernelCondMutualInfoRV_cond_of_measure_eq_one`,
  `InformationTheory.kernelCondMutualInfoRV_comm`: conditional mutual information
  $I_P(X; Y \mid Z) = \int I(\kappa_{X,Y \mid Z}(z))\,d(Z_\# P)(z)$, null and full-measure
  evaluations, almost-everywhere congruence, and coordinate symmetry.
* `InformationTheory.kernelMutualInfoRV_prod_right`,
  `InformationTheory.kernelMutualInfoRV_prod_left`:
  chain rules $I_P(X; (Y, Z)) = I_P(X; Z) + I_P(X; Y \mid Z)$ and
  $I_P((X, Y); Z) = I_P(X; Z) + I_P(Y; Z \mid X)$ for probability measures on arbitrary
  conditioned measurable spaces.
* `InformationTheory.kernelCondMutualInfoRV_eq_sum_cond`,
  `InformationTheory.kernelMutualInfoRV_prod_right_eq_add_sum_cond`: finite discrete conditioning
  decomposition $I_P(X; Y \mid Z) = \sum_z P(Z^{-1}(\{z\}))\,I_{P[\mid Z^{-1}(\{z\})]}(X; Y)$ and
  combined discrete chain rule.
* `InformationTheory.kernelCondMutualInfoRV_eq_zero_of_indepFun_prod`,
  `InformationTheory.kernelCondMutualInfoRV_eq_zero_of_const_middle`,
  `InformationTheory.kernelCondMutualInfoRV_eq_zero_of_const_left`,
  `InformationTheory.kernelCondMutualInfoRV_eq_mutualInfoRV_of_const_right`,
  `InformationTheory.kernelMutualInfoRV_le_self`,
  `InformationTheory.kernelMutualInfoRV_le_self_right`,
  `InformationTheory.kernelMutualInfoRV_eq_self_of_comp`:
  vanishing of $I_P(X; Y \mid Z)$ when $Y \perp\!\!\!\perp (X, Z)$ or $X$ or $Y$ is $P$-a.s.
  constant, reduction $I_P(X; Y \mid Z) = I_P(X; Y)$ when $Z$ is $P$-almost surely constant, and
  the self-information bounds $I_P(X; Y) \le I_P(X; X)$ and $I_P(X; Y) \le I_P(Y; Y)$ with
  equality when $X = f \circ Y$ $P$-almost surely.
* `InformationTheory.exists_measurable_factor_of_lusin_fiber_bool`,
  `InformationTheory.exists_measurable_factor_of_lusin_fiber_pi_bool`: Borel measurable
  factorization
  $g = h \circ f$ on a Borel subset $A$ of a standard Borel space via Lusin's analytic separation
  theorem for `Bool` and `Bool`-product targets.
* `InformationTheory.kernelMutualInfoRV_bool_fst_snd_zero`,
  `InformationTheory.kernelCondMutualInfoRV_bool_const_zero`,
  `InformationTheory.kernelCondMutualInfoRV_bool_xor`,
  `InformationTheory.exists_bool_kernelCondMutualInfoRV_zero_and_pos`: non-vacuity witnesses on
  `Bool × Bool` showing $I_P(X; Y) = 0$ and $I_P(X; Y \mid Z) = 0$ for constant $Z$, while
  $I_P(X; Y \mid X \oplus Y) = \log 2 \in (0, \infty)$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section MutualInfoInvariance

variable {Ω α β α' β' : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace α'] [MeasurableSpace β']

/-- Random-variable mutual information depends only on the `P`-almost-everywhere equivalence
classes of `X` and `Y`. -/
theorem kernelMutualInfoRV_congr_ae {X X' : Ω → α} {Y Y' : Ω → β} {P : Measure Ω}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    mutualInfoRV X Y P = mutualInfoRV X' Y' P := by
  rw [mutualInfoRV_def, mutualInfoRV_def]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [hX, hY] with ω hx hy
  exact Prod.ext hx hy

/-- **Two-sided measurable a.e. equivalence invariance** of random-variable mutual information:
if `(X, Y)` and `(X', Y')` factor through one another `P`-almost everywhere via measurable maps,
they have identical mutual information under any probability measure `P`. -/
theorem kernelMutualInfoRV_eq_of_comp_ae {X : Ω → α} {Y : Ω → β} {X' : Ω → α'} {Y' : Ω → β'}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → α'} {g : β → β'} {f' : α' → α} {g' : β' → β}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hX' : f ∘ X =ᵐ[P] X') (hY' : g ∘ Y =ᵐ[P] Y')
    (hX_inv : f' ∘ X' =ᵐ[P] X) (hY_inv : g' ∘ Y' =ᵐ[P] Y) :
    mutualInfoRV X' Y' P = mutualInfoRV X Y P := by
  have hX'a : AEMeasurable X' P := (hf.comp_aemeasurable hX).congr hX'
  have hY'a : AEMeasurable Y' P := (hg.comp_aemeasurable hY).congr hY'
  refine le_antisymm ?_ ?_
  · rw [← kernelMutualInfoRV_congr_ae hX' hY']
    exact mutualInfoRV_comp_le hX hY hf hg
  · rw [← kernelMutualInfoRV_congr_ae hX_inv hY_inv]
    exact mutualInfoRV_comp_le hX'a hY'a hf' hg'

/-- Random-variable mutual information is invariant under composing both variables with measurable
equivalences. -/
theorem kernelMutualInfoRV_comp_equiv (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') {X : Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV (e₁ ∘ X) (e₂ ∘ Y) P = mutualInfoRV X Y P :=
  kernelMutualInfoRV_eq_of_comp_ae hX hY e₁.measurable e₂.measurable e₁.symm.measurable
    e₂.symm.measurable Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    (ae_of_all P fun ω ↦ e₁.symm_apply_apply (X ω))
    (ae_of_all P fun ω ↦ e₂.symm_apply_apply (Y ω))

/-- Conditioning a probability measure `P` on a measurable event `E` with `P E = 1` returns `P`
unchanged. -/
theorem kernelCond_eq_self_of_measure_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) (hPE : P E = 1) :
    P[|E] = P := by
  rw [ProbabilityTheory.cond, hPE, inv_one, one_smul,
    Measure.restrict_congr_set (ae_eq_univ.mpr ((prob_compl_eq_zero_iff hE).mpr hPE)),
    Measure.restrict_univ]

/-- Conditioning a probability measure `P` on a measurable event `E` with `P E = 1` leaves
random-variable mutual information unchanged. -/
theorem kernelMutualInfoRV_cond_of_measure_eq_one (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) (hPE : P E = 1) :
    mutualInfoRV X Y (P[|E]) = mutualInfoRV X Y P := by
  rw [kernelCond_eq_self_of_measure_eq_one P hE hPE]

end MutualInfoInvariance

section CondMutualInfo

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

/-- The **conditional mutual information** $I_P(X; Y \mid Z)$ of random variables
$X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ given $Z : \Omega \to \gamma$ under a finite
measure $P$ on $\Omega$, defined as the average mutual information of the regular conditional law
of $(X, Y)$ given $Z$. -/
noncomputable def kernelCondMutualInfoRV
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ≥0∞ := by
  classical
  exact if hP : IsFiniteMeasure P then
    ∫⁻ z, mutualInfo ((P.map fun ω ↦ (Z ω, (X ω, Y ω))).condKernel z)
      ∂(P.map fun ω ↦ (Z ω, (X ω, Y ω))).fst
  else 0

/-- Definitional unfolding of `kernelCondMutualInfoRV` for any finite measure `P`. -/
theorem kernelCondMutualInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    kernelCondMutualInfoRV X Y Z P =
      ∫⁻ z, mutualInfo ((P.map fun ω ↦ (Z ω, (X ω, Y ω))).condKernel z)
        ∂(P.map fun ω ↦ (Z ω, (X ω, Y ω))).fst := by
  classical
  unfold kernelCondMutualInfoRV
  split_ifs
  rfl

/-- Conditional mutual information under the zero measure vanishes. -/
@[simp, grind =]
theorem kernelCondMutualInfoRV_zero (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    kernelCondMutualInfoRV X Y Z (0 : Measure Ω) = 0 := by
  rw [kernelCondMutualInfoRV_def]
  simp

/-- Conditional mutual information depends only on the `P`-almost-everywhere equivalence classes
of `X`, `Y`, and `Z`. -/
theorem kernelCondMutualInfoRV_congr_ae {X X' : Ω → α} {Y Y' : Ω → β} {Z Z' : Ω → γ}
    {P : Measure Ω} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') (hZ : Z =ᵐ[P] Z') :
    kernelCondMutualInfoRV X Y Z P = kernelCondMutualInfoRV X' Y' Z' P := by
  classical
  by_cases hP : IsFiniteMeasure P
  · rw [kernelCondMutualInfoRV_def, kernelCondMutualInfoRV_def]
    have hmap : (P.map fun ω ↦ (Z ω, (X ω, Y ω))) = P.map fun ω ↦ (Z' ω, (X' ω, Y' ω)) := by
      refine Measure.map_congr ?_
      filter_upwards [hX, hY, hZ] with ω hx hy hz
      exact Prod.ext hz (Prod.ext hx hy)
    have hcongr : ∀ {m₁ m₂ : Measure (γ × (α × β))} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂],
        m₁ = m₂ →
          (∫⁻ z, mutualInfo (m₁.condKernel z) ∂m₁.fst) =
            ∫⁻ z, mutualInfo (m₂.condKernel z) ∂m₂.fst := by
      rintro m₁ _ _ _ rfl
      rfl
    exact hcongr hmap
  · simp [kernelCondMutualInfoRV, hP]

/-- Conditioning a probability measure `P` on a measurable event `E` with `P E = 1` leaves
conditional mutual information unchanged. -/
theorem kernelCondMutualInfoRV_cond_of_measure_eq_one (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) (hPE : P E = 1) :
    kernelCondMutualInfoRV X Y Z (P[|E]) = kernelCondMutualInfoRV X Y Z P := by
  rw [kernelCond_eq_self_of_measure_eq_one P hE hPE]

private lemma ext_prod_prod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ ν : Measure (X × (Y × Z))} [IsFiniteMeasure μ]
    (h : ∀ {s : Set X} {t : Set Y} {u : Set Z},
      MeasurableSet s → MeasurableSet t → MeasurableSet u → μ (s ×ˢ (t ×ˢ u)) = ν (s ×ˢ (t ×ˢ u))) :
    μ = ν := by
  refine Measure.ext_prod fun {s} {w} hs hw ↦ ?_
  have hslice : (μ.restrict (s ×ˢ univ)).snd = (ν.restrict (s ×ˢ univ)).snd := by
    refine Measure.ext_prod fun {t} {u} ht hu ↦ ?_
    rw [Measure.snd_apply (ht.prod hu), Measure.snd_apply (ht.prod hu),
      Measure.restrict_apply (measurable_snd (ht.prod hu)),
      Measure.restrict_apply (measurable_snd (ht.prod hu))]
    have heq : Prod.snd ⁻¹' (t ×ˢ u) ∩ (s ×ˢ univ) = s ×ˢ (t ×ˢ u) := by
      ext ⟨x, y, z⟩
      simp [and_comm]
    rw [heq, h hs ht hu]
  have hw_eq : μ (s ×ˢ w) = (μ.restrict (s ×ˢ univ)).snd w := by
    rw [Measure.snd_apply hw, Measure.restrict_apply (measurable_snd hw)]
    congr 1
    ext ⟨x, y, z⟩
    simp [and_comm]
  have hw_eq' : ν (s ×ˢ w) = (ν.restrict (s ×ˢ univ)).snd w := by
    rw [Measure.snd_apply hw, Measure.restrict_apply (measurable_snd hw)]
    congr 1
    ext ⟨x, y, z⟩
    simp [and_comm]
  rw [hw_eq, hw_eq', hslice]

/-- Conditional mutual information $I_P(X; Y \mid Z)$ is symmetric in `X` and `Y`. -/
theorem kernelCondMutualInfoRV_comm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    kernelCondMutualInfoRV X Y Z P = kernelCondMutualInfoRV Y X Z P := by
  rw [kernelCondMutualInfoRV_def, kernelCondMutualInfoRV_def]
  let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ν : Measure (γ × (β × α)) := P.map fun ω ↦ (Z ω, (Y ω, X ω))
  have hν_map : ν = μ.map (Prod.map id Prod.swap) := by
    dsimp only [ν, μ]
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_swap).aemeasurable
      (hZ.prodMk (hX.prodMk hY))]
    rfl
  have hν_fst : ν.fst = μ.fst := by
    rw [hν_map, Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_swap)]
    rfl
  let κ : Kernel γ (β × α) := μ.condKernel.map Prod.swap
  have hκ : ν = ν.fst ⊗ₘ κ := by
    refine ext_prod_prod fun {C} {B} {A} hC hB hA ↦ ?_
    rw [Measure.compProd_apply_prod hC (hB.prod hA), hν_fst]
    have hkern : ∀ z : γ, κ z (B ×ˢ A) = μ.condKernel z (A ×ˢ B) := fun z ↦ by
      rw [Kernel.map_apply _ measurable_swap, Measure.map_apply measurable_swap (hB.prod hA)]
      congr 1
      ext ⟨x, y⟩
      simp
    simp_rw [hkern]
    have hμ_dis : ∫⁻ z in C, μ.condKernel z (A ×ˢ B) ∂μ.fst = μ (C ×ˢ (A ×ˢ B)) := by
      rw [← Measure.compProd_apply_prod hC (hA.prod hB), μ.disintegrate]
    rw [hμ_dis, hν_map,
      Measure.map_apply (measurable_id.prodMap measurable_swap) (hC.prod (hB.prod hA))]
    congr 1
    ext ⟨z, x, y⟩
    simp [and_comm]
  have hae : ∀ᵐ z ∂ν.fst, (μ.condKernel z).map Prod.swap = ν.condKernel z := by
    filter_upwards [ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hκ] with z hz
    rw [← hz, Kernel.map_apply _ measurable_swap]
  rw [hν_fst]
  refine lintegral_congr_ae ?_
  filter_upwards [hν_fst ▸ hae] with z hz
  rw [← hz, mutualInfo_swap]

end CondMutualInfo

section ChainRule

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- **Chain rule for random-variable mutual information (right product)**:
$I_P(X; (Y, Z)) = I_P(X; Z) + I_P(X; Y \mid Z)$ for any probability measure $P$ when $\alpha, \beta$
are standard Borel and $\gamma$ is an arbitrary measurable space. -/
theorem kernelMutualInfoRV_prod_right [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoRV X Z P + kernelCondMutualInfoRV X Y Z P := by
  let ρ : Measure (α × (β × γ)) := P.map fun ω ↦ (X ω, (Y ω, Z ω))
  let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let κ : Kernel γ (α × β) := μ.condKernel
  let η : Kernel γ (α × β) := Kernel.const γ (P.map X) ×ₖ Kernel.snd κ
  let e : α × (β × γ) ≃ᵐ γ × (α × β) :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  have hρ_map : ρ.map e = μ := by
    dsimp only [ρ, μ]
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hX.prodMk (hY.prodMk hZ))]
    rfl
  have hμ_fst : μ.fst = P.map Z := Measure.fst_map_prodMk₀ hZ (hX.prodMk hY)
  have hρ_fst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX (hY.prodMk hZ)
  have hρ_snd : ρ.snd = P.map fun ω ↦ (Y ω, Z ω) := Measure.snd_map_prodMk₀ hX (hY.prodMk hZ)
  have hprod_map : (ρ.fst.prod ρ.snd).map e = μ.fst ⊗ₘ η := by
    refine ext_prod_prod fun {C} {A} {B} hC hA hB ↦ ?_
    rw [Measure.map_apply e.measurable (hC.prod (hA.prod hB)),
      Measure.compProd_apply_prod hC (hA.prod hB)]
    have hpre : e ⁻¹' (C ×ˢ (A ×ˢ B)) = A ×ˢ (B ×ˢ C) := by
      ext ⟨x, y, z⟩
      simp [e, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm]
      tauto
    rw [hpre, Measure.prod_prod, hρ_fst]
    have hkern : ∀ z : γ, η z (A ×ˢ B) = P.map X A * κ z (Prod.snd ⁻¹' B) := fun z ↦ by
      rw [Kernel.prod_apply_prod, Kernel.const_apply, Kernel.snd_apply,
        Measure.map_apply measurable_snd hB]
    simp_rw [hkern, lintegral_const_mul _ (Kernel.measurable_coe κ (measurable_snd hB))]
    congr 1
    have hμ_slice : ∫⁻ z in C, κ z (Prod.snd ⁻¹' B) ∂μ.fst = μ (C ×ˢ (Prod.snd ⁻¹' B)) := by
      rw [← Measure.compProd_apply_prod hC (measurable_snd hB), μ.disintegrate]
    rw [hμ_slice, hρ_snd, Measure.map_apply_of_aemeasurable (hZ.prodMk (hX.prodMk hY))
      (hC.prod (measurable_snd hB)), Measure.map_apply_of_aemeasurable (hY.prodMk hZ) (hB.prod hC)]
    congr 1
    ext ω
    simp [and_comm]
  have hkl_e : klDiv ρ (ρ.fst.prod ρ.snd) = klDiv (ρ.map e) ((ρ.fst.prod ρ.snd).map e) := by
    refine le_antisymm ?_ (klDiv_map_le ρ (ρ.fst.prod ρ.snd) e.measurable)
    have hback := klDiv_map_le (ρ.map e) ((ρ.fst.prod ρ.snd).map e) e.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hback
  have h1 : mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      ∫⁻ z, klDiv (κ z) (η z) ∂μ.fst := by
    rw [mutualInfoRV_def]
    have hρ_eq : mutualInfo (P.map fun ω ↦ (X ω, (Y ω, Z ω))) = klDiv ρ (ρ.fst.prod ρ.snd) :=
      mutualInfo_def ρ
    rw [hρ_eq, hkl_e, hρ_map, hprod_map]
    conv_lhs => arg 1; rw [← μ.disintegrate κ]
    exact TauCeti.klDiv_compProd_right
  have hpt : ∀ z : γ, klDiv (κ z) (η z) = mutualInfo (κ z) + klDiv (κ z).fst (P.map X) :=
    fun z ↦ by
      have hηz : η z = (P.map X).prod (κ z).snd := by
        rw [Kernel.prod_apply, Kernel.const_apply, Kernel.snd_apply, ← Measure.snd]
      rw [hηz, klDiv_prod_snd_eq_mutualInfo_add (κ z) (P.map X)]
  have hmeas_mi : Measurable fun z : γ ↦ mutualInfo (κ z) := by
    have heq : (fun z : γ ↦ mutualInfo (κ z)) =
        fun z ↦ klDiv (κ z) ((Kernel.fst κ ×ₖ Kernel.snd κ) z) := by
      ext z
      rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply,
        ← Measure.fst, ← Measure.snd]
    rw [heq]
    exact Kernel.measurable_klDiv κ (Kernel.fst κ ×ₖ Kernel.snd κ)
  have hzx_eq : μ.fst ⊗ₘ Kernel.fst κ = P.map fun ω ↦ (Z ω, X ω) := by
    refine Measure.ext_prod fun {C} {A} hC hA ↦ ?_
    rw [Measure.compProd_apply_prod hC hA]
    have hkern : ∀ z : γ, Kernel.fst κ z A = κ z (A ×ˢ univ) := fun z ↦ by
      rw [Kernel.fst_apply, Measure.map_apply measurable_fst hA, Set.prod_univ]
    simp_rw [hkern]
    have hdis : ∫⁻ z in C, κ z (A ×ˢ univ) ∂μ.fst = μ (C ×ˢ (A ×ˢ univ)) := by
      rw [← Measure.compProd_apply_prod hC (hA.prod MeasurableSet.univ), μ.disintegrate]
    rw [hdis, Measure.map_apply_of_aemeasurable (hZ.prodMk (hX.prodMk hY))
      (hC.prod (hA.prod MeasurableSet.univ)),
      Measure.map_apply_of_aemeasurable (hZ.prodMk hX) (hC.prod hA)]
    congr 1
    ext ω
    simp
  have h2 : ∫⁻ z, klDiv (κ z).fst (P.map X) ∂μ.fst = mutualInfoRV X Z P := by
    have hrew : (fun z : γ ↦ klDiv (κ z).fst (P.map X)) =
        fun z ↦ klDiv (Kernel.fst κ z) (Kernel.const γ (P.map X) z) := rfl
    rw [hrew, ← TauCeti.klDiv_compProd_right (μ := μ.fst) (κ := Kernel.fst κ)
      (η := Kernel.const γ (P.map X)), hzx_eq, Measure.compProd_const, hμ_fst,
      ← Measure.fst_map_prodMk₀ hZ hX, ← Measure.snd_map_prodMk₀ hZ hX,
      ← mutualInfo_def, ← mutualInfoRV_def, mutualInfoRV_comm hZ hX]
  rw [h1]
  simp_rw [hpt]
  rw [lintegral_add_left hmeas_mi, h2, kernelCondMutualInfoRV_def, add_comm]

/-- **Chain rule for random-variable mutual information (left product)**:
$I_P((X, Y); Z) = I_P(X; Z) + I_P(Y; Z \mid X)$ for any probability measure $P$ when $\beta, \gamma$
are standard Borel and $\alpha$ is an arbitrary measurable space. -/
theorem kernelMutualInfoRV_prod_left
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV (fun ω ↦ (X ω, Y ω)) Z P =
      mutualInfoRV X Z P + kernelCondMutualInfoRV Y Z X P := by
  have hswap : mutualInfoRV (fun ω ↦ (X ω, Y ω)) Z P = mutualInfoRV (fun ω ↦ (Y ω, X ω)) Z P :=
    (kernelMutualInfoRV_comp_equiv MeasurableEquiv.prodComm (MeasurableEquiv.refl γ)
      (hX.prodMk hY) hZ).symm
  rw [hswap, mutualInfoRV_comm (hY.prodMk hX) hZ, kernelMutualInfoRV_prod_right Z Y X P hZ hY hX,
    mutualInfoRV_comm hZ hX, kernelCondMutualInfoRV_comm hZ hY hX]

end ChainRule

section DiscreteConditioning

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

private lemma kernelCondMutualInfoRV_eq_sum_cond_measurable [Fintype γ] [DiscreteMeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    kernelCondMutualInfoRV X Y Z P =
      ∑ z : γ, P (Z ⁻¹' {z}) * mutualInfoRV X Y (P[|Z ⁻¹' {z}]) := by
  classical
  let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let κFun : γ → Measure (α × β) := fun z ↦
    if P (Z ⁻¹' {z}) = 0 then P.map fun ω ↦ (X ω, Y ω)
    else (P[|Z ⁻¹' {z}]).map fun ω ↦ (X ω, Y ω)
  let κ : Kernel γ (α × β) :=
    { toFun := κFun
      measurable' := Measurable.of_discrete }
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun z ↦ ?_⟩
    dsimp only [κ, Kernel.coe_mk, κFun]
    split_ifs with hz
    · infer_instance
    · have : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
      infer_instance
  have hμ_fst : μ.fst = P.map Z := Measure.fst_map_prodMk hZ (hX.prodMk hY)
  have hμ_fst_sing : ∀ z : γ, μ.fst {z} = P (Z ⁻¹' {z}) := fun z ↦ by
    rw [hμ_fst, Measure.map_apply hZ (measurableSet_singleton z)]
  have hdis : μ = μ.fst ⊗ₘ κ := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht]
    have hset : ∫⁻ z in s, κ z t ∂μ.fst =
        ∑ z : γ, if z ∈ s then μ.fst {z} * κ z t else 0 := by
      rw [lintegral_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Measure.restrict_apply (measurableSet_singleton z)]
      by_cases hzs : z ∈ s
      · have hinter : ({z} : Set γ) ∩ s = {z} := by ext a; simp [hzs]
        rw [hinter]
        split_ifs
        exact mul_comm _ _
      · have hinter : ({z} : Set γ) ∩ s = ∅ := by ext a; simp [hzs]
        rw [hinter]
        simp [hzs]
    rw [hset]
    have hterm : ∀ z : γ,
        (if z ∈ s then μ.fst {z} * κ z t else 0) =
          if z ∈ s then P ((Z ⁻¹' {z}) ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' t) else 0 := fun z ↦ by
      dsimp only [κ, Kernel.coe_mk, κFun]
      split_ifs with hzs hz0
      · rw [hμ_fst_sing z, hz0, zero_mul]
        exact (measure_mono_null inter_subset_left hz0).symm
      · rw [hμ_fst_sing z, Measure.map_apply (hX.prodMk hY) ht,
          cond_apply (hZ (measurableSet_singleton z)) P _,
          ← mul_assoc, ENNReal.mul_inv_cancel hz0 (measure_ne_top P _), one_mul]
      · rfl
    simp_rw [hterm, ← Finset.sum_filter]
    have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ s) : Set γ)
        fun z ↦ (Z ⁻¹' {z}) ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' t := by
      intro z₁ _ z₂ _ hne
      refine disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
      exact hω₁.1.symm.trans hω₂.1
    rw [← measure_biUnion_finset hdisj (fun z _ ↦
        (hZ (measurableSet_singleton z)).inter ((hX.prodMk hY) ht)),
      Measure.map_apply (hZ.prodMk (hX.prodMk hY)) (hs.prod ht)]
    congr 1
    ext ω
    simp
  have hae : ∀ᵐ z ∂μ.fst, κ z = μ.condKernel z :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hdis
  rw [kernelCondMutualInfoRV_def, lintegral_congr_ae (hae.mono fun z hz ↦ by rw [← hz]),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_comm, hμ_fst_sing z]
  by_cases hz0 : P (Z ⁻¹' {z}) = 0
  · simp [hz0]
  · dsimp only [κ, Kernel.coe_mk, κFun]
    split_ifs
    rw [mutualInfoRV_def X Y (P[|Z ⁻¹' {z}])]

/-- **Discrete conditioning decomposition**: for a finite discrete random variable
$Z : \Omega \to \gamma$ and a probability measure $P$, conditional mutual information decomposes as
the $P$-weighted sum of conditional-event mutual informations $I_{P[\mid Z^{-1}(\{z\})]}(X; Y)$. -/
theorem kernelCondMutualInfoRV_eq_sum_cond [Fintype γ] [DiscreteMeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    kernelCondMutualInfoRV X Y Z P =
      ∑ z : γ, P (Z ⁻¹' {z}) * mutualInfoRV X Y (P[|Z ⁻¹' {z}]) := by
  let X' := hX.mk X
  let Y' := hY.mk Y
  let Z' := hZ.mk Z
  rw [kernelCondMutualInfoRV_congr_ae hX.ae_eq_mk hY.ae_eq_mk hZ.ae_eq_mk,
    kernelCondMutualInfoRV_eq_sum_cond_measurable X' Y' Z' P hX.measurable_mk hY.measurable_mk
      hZ.measurable_mk]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hs_ae : (Z ⁻¹' {z} : Set Ω) =ᵐ[P] Z' ⁻¹' {z} :=
    hZ.ae_eq_mk.mono fun ω hω ↦ by simp [Z', hω]
  have hcond_eq : P[|Z ⁻¹' {z}] = P[|Z' ⁻¹' {z}] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hs_ae,
      Measure.restrict_congr_set hs_ae]
  rw [measure_congr hs_ae, hcond_eq]
  congr 1
  exact (kernelMutualInfoRV_congr_ae (cond_absolutelyContinuous.ae_eq hX.ae_eq_mk)
    (cond_absolutelyContinuous.ae_eq hY.ae_eq_mk)).symm

/-- **Discrete-conditioning chain rule**: for a finite discrete random variable
$Z : \Omega \to \gamma$ and a probability measure $P$,
$I_P(X; (Y, Z)) = I_P(X; Z) + \sum_{z \in \gamma} P(Z^{-1}(\{z\}))\,
I_{P[\mid Z^{-1}(\{z\})]}(X; Y)$. -/
theorem kernelMutualInfoRV_prod_right_eq_add_sum_cond [Fintype γ] [DiscreteMeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoRV X Z P + ∑ z : γ, P (Z ⁻¹' {z}) * mutualInfoRV X Y (P[|Z ⁻¹' {z}]) := by
  rw [kernelMutualInfoRV_prod_right X Y Z P hX hY hZ,
    kernelCondMutualInfoRV_eq_sum_cond X Y Z P hX hY hZ]

end DiscreteConditioning

section ConditionalIndependenceAndSelfBound

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- **Vanishing under conditional independence**: if $Y$ is independent of $(X, Z)$ under a
probability measure $P$, then $I_P(X; Y \mid Z) = 0$ (even when $I_P(X; Z) = \infty$). -/
theorem kernelCondMutualInfoRV_eq_zero_of_indepFun_prod [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Y (fun ω ↦ (X ω, Z ω)) P) :
    kernelCondMutualInfoRV X Y Z P = 0 := by
  let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let μZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
  have hμ_fst : μ.fst = μZX.fst := by
    rw [Measure.fst_map_prodMk₀ hZ (hX.prodMk hY), Measure.fst_map_prodMk₀ hZ hX]
  let κ : Kernel γ (α × β) := μZX.condKernel ×ₖ Kernel.const γ (P.map Y)
  have hind_law : P.map (fun ω ↦ (Y ω, (X ω, Z ω))) =
      (P.map Y).prod (P.map fun ω ↦ (X ω, Z ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY (hX.prodMk hZ)).mp hindep
  have hdis : μ = μ.fst ⊗ₘ κ := by
    refine ext_prod_prod fun {C} {A} {B} hC hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hC (hA.prod hB), hμ_fst]
    have hkern : ∀ z : γ, κ z (A ×ˢ B) = μZX.condKernel z A * P.map Y B := fun z ↦ by
      rw [Kernel.prod_apply_prod, Kernel.const_apply]
    simp_rw [hkern, lintegral_mul_const _ (Kernel.measurable_coe μZX.condKernel hA)]
    have hzx_slice : ∫⁻ z in C, μZX.condKernel z A ∂μZX.fst = μZX (C ×ˢ A) := by
      rw [← Measure.compProd_apply_prod hC hA, μZX.disintegrate]
    rw [hzx_slice, mul_comm,
      Measure.map_apply_of_aemeasurable (hZ.prodMk (hX.prodMk hY)) (hC.prod (hA.prod hB))]
    have hpre : (fun ω ↦ (Z ω, (X ω, Y ω))) ⁻¹' (C ×ˢ (A ×ˢ B)) =
        (fun ω ↦ (Y ω, (X ω, Z ω))) ⁻¹' (B ×ˢ (A ×ˢ C)) := by
      ext ω
      simp only [mem_preimage, mem_prod]
      tauto
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hY.prodMk (hX.prodMk hZ))
      (hB.prod (hA.prod hC)), hind_law, Measure.prod_prod]
    congr 1
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hZ) (hA.prod hC),
      Measure.map_apply_of_aemeasurable (hZ.prodMk hX) (hC.prod hA)]
    congr 1
    ext ω
    simp [and_comm]
  have hae : ∀ᵐ z ∂μ.fst, κ z = μ.condKernel z :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hdis
  rw [kernelCondMutualInfoRV_def]
  refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans (lintegral_zero)
  rw [← hz]
  dsimp only [κ]
  rw [Kernel.prod_apply, Kernel.const_apply, mutualInfo_prod]

private lemma map_prodMk_const_eq_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsFiniteMeasure ν] (y₀ : Y) :
    ν.map (fun x ↦ (x, y₀)) = ν.prod (Measure.dirac y₀) := by
  refine (Measure.prod_eq fun {A} {B} hA hB ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop : Measurable fun x : X ↦ (x, y₀)) (hA.prod hB),
    Measure.dirac_apply' y₀ hB]
  by_cases hy : y₀ ∈ B
  · have hpre : (fun x : X ↦ (x, y₀)) ⁻¹' (A ×ˢ B) = A := by
      ext x
      simp [hy]
    rw [hpre, indicator_of_mem hy, Pi.one_apply, mul_one]
  · have hpre : (fun x : X ↦ (x, y₀)) ⁻¹' (A ×ˢ B) = ∅ := by
      ext x
      simp [hy]
    rw [hpre, indicator_of_notMem hy, mul_zero, measure_empty]

private lemma kernelCondMutualInfoRV_const_middle_aux [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (y₀ : β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    kernelCondMutualInfoRV X (fun _ ↦ y₀) Z P = 0 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact kernelCondMutualInfoRV_zero X (fun _ ↦ y₀) Z
  rw [kernelCondMutualInfoRV_def]
  by_cases hZX : AEMeasurable (fun ω ↦ (Z ω, X ω)) P
  · have hZ : AEMeasurable Z P := measurable_fst.comp_aemeasurable hZX
    have hX : AEMeasurable X P := measurable_snd.comp_aemeasurable hZX
    let g : α → α × β := fun x ↦ (x, y₀)
    have hg : Measurable g := by fun_prop
    let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, y₀))
    let μZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
    have hμ_fst : μ.fst = μZX.fst := by
      rw [Measure.fst_map_prodMk₀ hZ (hX.prodMk aemeasurable_const),
        Measure.fst_map_prodMk₀ hZ hX]
    let κ : Kernel γ (α × β) := μZX.condKernel.map g
    have hdis : μ = μ.fst ⊗ₘ κ := by
      refine ext_prod_prod fun {C} {A} {B} hC hA hB ↦ ?_
      rw [Measure.compProd_apply_prod hC (hA.prod hB), hμ_fst]
      have hkern : ∀ z : γ, κ z (A ×ˢ B) =
          μZX.condKernel z (g ⁻¹' (A ×ˢ B)) := fun z ↦ by
        rw [Kernel.map_apply _ hg, Measure.map_apply hg (hA.prod hB)]
      simp_rw [hkern]
      have hslice : ∫⁻ z in C, μZX.condKernel z (g ⁻¹' (A ×ˢ B)) ∂μZX.fst =
          μZX (C ×ˢ (g ⁻¹' (A ×ˢ B))) := by
        rw [← Measure.compProd_apply_prod hC (hg (hA.prod hB)), μZX.disintegrate]
      rw [hslice]
      dsimp only [μ, μZX]
      rw [Measure.map_apply_of_aemeasurable hZX (hC.prod (hg (hA.prod hB))),
        Measure.map_apply_of_aemeasurable (hZ.prodMk (hX.prodMk aemeasurable_const))
          (hC.prod (hA.prod hB))]
      rfl
    have hae : ∀ᵐ z ∂μ.fst, κ z = μ.condKernel z :=
      ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hdis
    refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans lintegral_zero
    rw [← hz]
    dsimp only [κ]
    rw [Kernel.map_apply _ hg]
    dsimp only [g]
    rw [map_prodMk_const_eq_prod _ y₀, mutualInfo_prod]
  · have hnot : ¬ AEMeasurable (fun ω ↦ (Z ω, (X ω, y₀))) P := by
      intro hmeas
      exact hZX ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp_aemeasurable
        hmeas)
    have : Nonempty (γ × (α × β)) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      apply hP0
      ext s
      have hs0 : s = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ hne.false (Z ω, (X ω, y₀))
      simp [hs0]
    let c : γ × (α × β) := Classical.ofNonempty
    let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, y₀))
    have hmap : μ = Measure.dirac c :=
      Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0
    have hdir : μ = μ.fst ⊗ₘ Kernel.const γ (Measure.dirac c.2) := by
      rw [hmap]
      refine Measure.ext_prod fun {C} {W} hC hW ↦ ?_
      have hfst_dir : (Measure.dirac c).fst = Measure.dirac c.1 := by
        rw [Measure.fst, Measure.map_dirac' measurable_fst c]
      rw [Measure.compProd_apply_prod hC hW, hfst_dir]
      simp_rw [Kernel.const_apply]
      rw [← lintegral_indicator hC, lintegral_dirac' _ (measurable_const.indicator hC)]
      by_cases hc₁ : c.1 ∈ C <;> by_cases hc₂ : c.2 ∈ W <;>
        simp [Measure.dirac_apply' _ hW, Measure.dirac_apply' _ (hC.prod hW), hc₁, hc₂]
    have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
      (Kernel.const γ (Measure.dirac c.2)) hdir
    change ∫⁻ z, mutualInfo (μ.condKernel z) ∂μ.fst = 0
    refine (lintegral_congr_ae (hae.mono fun z hz ↦ ?_)).trans lintegral_zero
    rw [← hz, Kernel.const_apply]
    have hdir2 : Measure.dirac c.2 = (Measure.dirac c.2.1).prod (Measure.dirac c.2.2) := by
      rw [Measure.dirac_prod_dirac]
    rw [hdir2, mutualInfo_prod]

/-- **Vanishing under degenerate middle variable**: if $Y$ is $P$-almost surely equal to a
constant $y_0$, then $I_P(X; Y \mid Z) = 0$. -/
theorem kernelCondMutualInfoRV_eq_zero_of_const_middle [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) {Y : Ω → β} (Z : Ω → γ) (P : Measure Ω)
    (hY : ∃ y₀, ∀ᵐ ω ∂P, Y ω = y₀) :
    kernelCondMutualInfoRV X Y Z P = 0 := by
  classical
  by_cases hP : IsFiniteMeasure P
  · obtain ⟨y₀, hy₀⟩ := hY
    rw [kernelCondMutualInfoRV_congr_ae Filter.EventuallyEq.rfl hy₀ Filter.EventuallyEq.rfl]
    exact kernelCondMutualInfoRV_const_middle_aux X y₀ Z P
  · simp [kernelCondMutualInfoRV, hP]

/-- **Vanishing under degenerate left variable**: if $X$ is $P$-almost surely equal to a
constant $x_0$, then $I_P(X; Y \mid Z) = 0$. -/
theorem kernelCondMutualInfoRV_eq_zero_of_const_left [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hX_const : ∃ x₀, ∀ᵐ ω ∂P, X ω = x₀) :
    kernelCondMutualInfoRV X Y Z P = 0 := by
  rw [kernelCondMutualInfoRV_comm hX hY hZ]
  exact kernelCondMutualInfoRV_eq_zero_of_const_middle Y Z P hX_const

/-- **Reduction under degenerate conditioning**: if $Z$ is $P$-almost surely equal to a
constant $z_0$ under a probability measure $P$, then $I_P(X; Y \mid Z) = I_P(X; Y)$. -/
theorem kernelCondMutualInfoRV_eq_mutualInfoRV_of_const_right [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) {Z : Ω → γ} (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ_const : ∃ z₀, ∀ᵐ ω ∂P, Z ω = z₀) :
    kernelCondMutualInfoRV X Y Z P = mutualInfoRV X Y P := by
  obtain ⟨z₀, hz₀⟩ := hZ_const
  rw [kernelCondMutualInfoRV_congr_ae Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hz₀,
    kernelCondMutualInfoRV_def]
  let μ : Measure (γ × (α × β)) := P.map fun ω ↦ (z₀, (X ω, Y ω))
  let ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have hμ_prod : μ = (Measure.dirac z₀).prod ρ := by
    symm
    refine Measure.prod_eq fun {C} {W} hC hW ↦ ?_
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk (hX.prodMk hY)) (hC.prod hW),
      Measure.dirac_apply' z₀ hC]
    by_cases hz : z₀ ∈ C
    · have hpre : (fun ω ↦ (z₀, (X ω, Y ω))) ⁻¹' (C ×ˢ W) = (fun ω ↦ (X ω, Y ω)) ⁻¹' W := by
        ext ω
        simp [hz]
      rw [hpre, indicator_of_mem hz, Pi.one_apply, one_mul,
        Measure.map_apply_of_aemeasurable (hX.prodMk hY) hW]
    · have hpre : (fun ω ↦ (z₀, (X ω, Y ω))) ⁻¹' (C ×ˢ W) = ∅ := by
        ext ω
        simp [hz]
      rw [hpre, indicator_of_notMem hz, zero_mul, measure_empty]
  have hμ_fst : μ.fst = Measure.dirac z₀ := by
    rw [hμ_prod, Measure.fst_prod]
  have hdis : μ = μ.fst ⊗ₘ Kernel.const γ ρ := by
    rw [hμ_fst, hμ_prod, Measure.compProd_const]
  have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (Kernel.const γ ρ) hdis
  change ∫⁻ z, mutualInfo (μ.condKernel z) ∂μ.fst = _
  rw [lintegral_congr_ae (hae.mono fun z hz ↦ by rw [← hz, Kernel.const_apply]),
    hμ_fst, lintegral_dirac' _ measurable_const, mutualInfoRV_def]

/-- **Self-information upper bound**: for any probability measure $P$, arbitrary measurable space
$\alpha$, and standard Borel space $\beta$, $I_P(X; Y) \le I_P(X; X)$. -/
theorem kernelMutualInfoRV_le_self [StandardBorelSpace β] [Nonempty β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≤ mutualInfoRV X X P := by
  let ρ : Measure (α × β) := P.map fun ω ↦ (X ω, Y ω)
  have hρ_fst : ρ.fst = P.map X := Measure.fst_map_prodMk₀ hX hY
  let κ : Kernel α β := ρ.condKernel
  let η : Kernel (α × α) (α × β) :=
    (Kernel.deterministic Prod.fst measurable_fst) ×ₖ (κ.comap Prod.snd measurable_snd)
  let diag : α → α × α := fun x ↦ (x, x)
  have hdiag : Measurable diag := by fun_prop
  let μ_diag : Measure (α × α) := ρ.fst.map diag
  let μ_prod : Measure (α × α) := ρ.fst.prod ρ.fst
  have hη_markov : IsMarkovKernel η := by
    dsimp only [η]
    infer_instance
  have hcomp_diag : η ∘ₘ μ_diag = ρ := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) (Kernel.measurable η).aemeasurable,
      lintegral_map (Kernel.measurable_coe η (hs.prod ht)) hdiag]
    have hpt : ∀ x : α, η (diag x) (s ×ˢ t) = s.indicator (fun x ↦ κ x t) x := fun x ↦ by
      dsimp only [diag]
      rw [Kernel.prod_apply_prod, Kernel.deterministic_apply, Kernel.comap_apply,
        Measure.dirac_apply' x hs]
      by_cases hx : x ∈ s <;> simp [hx]
    simp_rw [hpt, lintegral_indicator hs]
    rw [← Measure.compProd_apply_prod hs ht, ρ.disintegrate]
  have hcomp_prod : η ∘ₘ μ_prod = ρ.fst.prod ρ.snd := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) (Kernel.measurable η).aemeasurable,
      lintegral_prod _ (Kernel.measurable_coe η (hs.prod ht)).aemeasurable]
    have hpt : ∀ x₁ x₂ : α, η (x₁, x₂) (s ×ˢ t) = Measure.dirac x₁ s * κ x₂ t := fun x₁ x₂ ↦ by
      rw [Kernel.prod_apply_prod, Kernel.deterministic_apply, Kernel.comap_apply]
    have hdir_meas : Measurable fun x₁ : α ↦ Measure.dirac x₁ s := by
      have heq : (fun x₁ : α ↦ Measure.dirac x₁ s) = s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x₁
        rw [Measure.dirac_apply' x₁ hs]
        by_cases hx : x₁ ∈ s <;> simp [hx]
      rw [heq]
      exact measurable_const.indicator hs
    simp_rw [hpt, lintegral_const_mul _ (Kernel.measurable_coe κ ht),
      lintegral_mul_const _ hdir_meas]
    have hfst_int : ∫⁻ x₁ : α, Measure.dirac x₁ s ∂ρ.fst = ρ.fst s := by
      simp_rw [Measure.dirac_apply' _ hs]
      rw [lintegral_indicator hs]
      simp only [Pi.one_apply, setLIntegral_const, one_mul]
    have hsnd_int : ∫⁻ x₂ : α, κ x₂ t ∂ρ.fst = ρ.snd t := by
      rw [← setLIntegral_univ, ← Measure.compProd_apply_prod MeasurableSet.univ ht,
        ρ.disintegrate, Measure.snd_apply ht, Set.univ_prod]
    rw [hfst_int, hsnd_int, Measure.prod_prod]
  have hxx : μ_diag = P.map fun ω ↦ (X ω, X ω) := by
    dsimp only [μ_diag]
    rw [hρ_fst, AEMeasurable.map_map_of_aemeasurable hdiag.aemeasurable hX]
    rfl
  have hxx_fst : (P.map fun ω ↦ (X ω, X ω)).fst = ρ.fst := by
    rw [Measure.fst_map_prodMk₀ hX hX, hρ_fst]
  have hxx_snd : (P.map fun ω ↦ (X ω, X ω)).snd = ρ.fst := by
    rw [Measure.snd_map_prodMk₀ hX hX, hρ_fst]
  have hkl_le : klDiv ρ (ρ.fst.prod ρ.snd) ≤ klDiv μ_diag μ_prod := by
    calc
      klDiv ρ (ρ.fst.prod ρ.snd) = klDiv (η ∘ₘ μ_diag) (η ∘ₘ μ_prod) := by
        rw [hcomp_diag, hcomp_prod]
      _ ≤ klDiv μ_diag μ_prod := klDiv_comp_right_le μ_diag μ_prod η
  have hxx_mi : klDiv μ_diag μ_prod = mutualInfoRV X X P := by
    rw [mutualInfoRV_def, mutualInfo_def]
    dsimp only [μ_prod]
    rw [hxx, hxx_fst, hxx_snd]
  rw [mutualInfoRV_def, mutualInfo_def]
  exact hkl_le.trans (le_of_eq hxx_mi)

/-- **Right self-information upper bound**: for any probability measure $P$, standard Borel space
$\alpha$, and arbitrary measurable space $\beta$, $I_P(X; Y) \le I_P(Y; Y)$. -/
theorem kernelMutualInfoRV_le_self_right [StandardBorelSpace α] [Nonempty α]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P ≤ mutualInfoRV Y Y P := by
  rw [mutualInfoRV_comm hX hY]
  exact kernelMutualInfoRV_le_self Y X P hY hX

/-- **Deterministic functional equality**: if $X = f \circ Y$ $P$-almost surely for a measurable map
$f : \beta \to \alpha$ from a standard Borel space $\beta$, then $I_P(X; Y) = I_P(X; X)$. -/
theorem kernelMutualInfoRV_eq_self_of_comp [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) {f : β → α} (hf : Measurable f) (hcomp : f ∘ Y =ᵐ[P] X) :
    mutualInfoRV X Y P = mutualInfoRV X X P := by
  have hX : AEMeasurable X P := (hf.comp_aemeasurable hY).congr hcomp
  refine le_antisymm (kernelMutualInfoRV_le_self X Y P hX hY) ?_
  have hle := mutualInfoRV_comp_le hX hY measurable_id hf
  rw [Function.id_comp, kernelMutualInfoRV_congr_ae Filter.EventuallyEq.rfl hcomp] at hle
  exact hle

end ConditionalIndependenceAndSelfBound

section LusinFactorization

/-- **Lusin fiber factorization for `Bool`-valued maps**: if $f : X \to Y$ and
$g : X \to \mathrm{Bool}$ are Borel measurable maps between standard Borel spaces and $g$ is
constant on the fibers of $f$ restricted to a Borel set $A \subseteq X$, then there exists a Borel
measurable map $h : Y \to \mathrm{Bool}$ such that $h(f(x)) = g(x)$ for all $x \in A$. -/
theorem exists_measurable_factor_of_lusin_fiber_bool {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} {g : X → Bool} {A : Set X}
    (hf : Measurable f) (hg : Measurable g) (hA : MeasurableSet A)
    (hfiber : ∀ x₁ ∈ A, ∀ x₂ ∈ A, f x₁ = f x₂ → g x₁ = g x₂) :
    ∃ h : Y → Bool, Measurable h ∧ ∀ x ∈ A, h (f x) = g x := by
  classical
  obtain ⟨τY, hBorelY, hPolishY⟩ := StandardBorelSpace.polish (α := Y)
  let _ : TopologicalSpace Y := τY
  have _ : BorelSpace Y := hBorelY
  have _ : PolishSpace Y := hPolishY
  let A₁ : Set X := A ∩ g ⁻¹' {true}
  let A₀ : Set X := A ∩ g ⁻¹' {false}
  have hA₁ : MeasurableSet A₁ := hA.inter (hg (measurableSet_singleton true))
  have hA₀ : MeasurableSet A₀ := hA.inter (hg (measurableSet_singleton false))
  have hdisj : Disjoint (f '' A₁) (f '' A₀) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
    have hg_eq := hfiber x₁ hx₁.1 x₂ hx₂.1 hfx.symm
    have h1 : g x₁ = true := hx₁.2
    have h2 : g x₂ = false := hx₂.2
    rw [h1, h2] at hg_eq
    exact Bool.false_ne_true hg_eq.symm
  obtain ⟨U, hS₁U, hDisjU, hU_meas⟩ :=
    (hA₁.analyticSet_image hf).measurablySeparable (hA₀.analyticSet_image hf) hdisj
  refine ⟨fun y ↦ if y ∈ U then true else false,
    Measurable.ite hU_meas measurable_const measurable_const, fun x hx ↦ ?_⟩
  cases hxg : g x
  · have hmem : f x ∈ f '' A₀ := ⟨x, ⟨hx, hxg⟩, rfl⟩
    have hnot : f x ∉ U := disjoint_left.mp hDisjU hmem
    simp [hnot]
  · have hmem : f x ∈ f '' A₁ := ⟨x, ⟨hx, hxg⟩, rfl⟩
    simp [hS₁U hmem]

/-- **Lusin fiber factorization for `Bool`-product maps**: extension of
`exists_measurable_factor_of_lusin_fiber_bool` to maps $g : X \to (\iota \to \mathrm{Bool})$ indexed
by any type $\iota$. -/
theorem exists_measurable_factor_of_lusin_fiber_pi_bool {X Y ι : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} {g : X → (ι → Bool)} {A : Set X}
    (hf : Measurable f) (hg : Measurable g) (hA : MeasurableSet A)
    (hfiber : ∀ x₁ ∈ A, ∀ x₂ ∈ A, f x₁ = f x₂ → g x₁ = g x₂) :
    ∃ h : Y → (ι → Bool), Measurable h ∧ ∀ x ∈ A, h (f x) = g x := by
  have hcoord : ∀ i : ι, ∃ hᵢ : Y → Bool, Measurable hᵢ ∧ ∀ x ∈ A, hᵢ (f x) = g x i := fun i ↦
    exists_measurable_factor_of_lusin_fiber_bool hf ((measurable_pi_apply i).comp hg) hA
      fun x₁ hx₁ x₂ hx₂ heq ↦ congrFun (hfiber x₁ hx₁ x₂ hx₂ heq) i
  choose h hh_meas hh_eq using hcoord
  exact ⟨fun y i ↦ h i y, measurable_pi_iff.mpr hh_meas, fun x hx ↦ funext fun i ↦ hh_eq i x hx⟩

end LusinFactorization

section Witnesses

private noncomputable def boolProdUniform : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private lemma boolProdUniform_singleton (p : Bool × Bool) :
    boolProdUniform {p} = (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨b₁, b₂⟩
  rw [boolProdUniform, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma xor_preimage_false :
    (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false} = {(false, false)} ∪ {(true, true)} := by
  ext ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp

private lemma xor_preimage_true :
    (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true} = {(false, true)} ∪ {(true, false)} := by
  ext ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp

private lemma four_inv_add_four_inv : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma two_mul_four_inv : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma boolProdUniform_xor_preimage (z : Bool) :
    boolProdUniform ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {z}) = (2 : ℝ≥0∞)⁻¹ := by
  cases z
  · rw [xor_preimage_false, measure_union (by simp) (measurableSet_singleton _),
      boolProdUniform_singleton, boolProdUniform_singleton, four_inv_add_four_inv]
  · rw [xor_preimage_true, measure_union (by simp) (measurableSet_singleton _),
      boolProdUniform_singleton, boolProdUniform_singleton, four_inv_add_four_inv]

private lemma cond_boolProdUniform_xor_false :
    boolProdUniform[|(fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false}] = diagonalBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun ⟨b₁, b₂⟩ ↦ ?_
  rw [cond_apply (Measurable.of_discrete (measurableSet_singleton false)),
    boolProdUniform_xor_preimage false, inv_inv, diagonalBoolMeasure_singleton]
  cases b₁ <;> cases b₂
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false}) ∩ {(false, false)} =
        {(false, false)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hinter, boolProdUniform_singleton]
    exact two_mul_four_inv
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false}) ∩ {(false, true)} = ∅ := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    simp [hinter]
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false}) ∩ {(true, false)} = ∅ := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    simp [hinter]
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false}) ∩ {(true, true)} =
        {(true, true)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hinter, boolProdUniform_singleton]
    exact two_mul_four_inv

private lemma cond_boolProdUniform_xor_true :
    boolProdUniform[|(fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true}] =
      diagonalBoolMeasure.map (Prod.map id not) := by
  refine Measure.ext_iff_singleton.mpr fun ⟨b₁, b₂⟩ ↦ ?_
  rw [cond_apply (Measurable.of_discrete (measurableSet_singleton true)),
    boolProdUniform_xor_preimage true, inv_inv,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (b₁, b₂))]
  have hpre : Prod.map id not ⁻¹' {(b₁, b₂)} = {(b₁, !b₂)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases b₁ <;> cases b₂ <;> simp
  rw [hpre, diagonalBoolMeasure_singleton]
  cases b₁ <;> cases b₂
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true}) ∩ {(false, false)} = ∅ := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    simp [hinter]
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true}) ∩ {(false, true)} =
        {(false, true)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hinter, boolProdUniform_singleton]
    exact two_mul_four_inv
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true}) ∩ {(true, false)} =
        {(true, false)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hinter, boolProdUniform_singleton]
    exact two_mul_four_inv
  · have hinter : ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true}) ∩ {(true, true)} = ∅ := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    simp [hinter]

/-- Independent uniform Boolean coordinates have zero mutual information. -/
theorem kernelMutualInfoRV_bool_fst_snd_zero :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd
      (uniformBoolMeasure.prod uniformBoolMeasure) = 0 := by
  rw [mutualInfoRV_def]
  have hid : (fun p : Bool × Bool ↦ (p.1, p.2)) = id := rfl
  rw [hid, Measure.map_id, mutualInfo_prod]

/-- Conditioning independent uniform Boolean coordinates on a constant variable yields zero
conditional mutual information. -/
theorem kernelCondMutualInfoRV_bool_const_zero :
    kernelCondMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (fun _ ↦ false)
      (uniformBoolMeasure.prod uniformBoolMeasure) = 0 := by
  change kernelCondMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (fun _ ↦ false)
    boolProdUniform = 0
  have : IsProbabilityMeasure boolProdUniform := by
    dsimp only [boolProdUniform]
    infer_instance
  have hind : IndepFun (Prod.snd : Bool × Bool → Bool)
      (fun p : Bool × Bool ↦ (p.1, false)) boolProdUniform := by
    have hmeas2 : Measurable (fun p : Bool × Bool ↦ (p.1, false)) := by fun_prop
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable hmeas2.aemeasurable]
    refine Measure.ext_iff_singleton.mpr fun ⟨y, x, z⟩ ↦ ?_
    have hsing_prod : ({(y, (x, z))} : Set (Bool × (Bool × Bool))) = {y} ×ˢ {(x, z)} :=
      Set.singleton_prod_singleton.symm
    have hrhs : ((boolProdUniform.map Prod.snd).prod
          (boolProdUniform.map fun p : Bool × Bool ↦ (p.1, false))) {(y, (x, z))} =
        boolProdUniform (Prod.snd ⁻¹' {y}) *
          boolProdUniform ((fun p : Bool × Bool ↦ (p.1, false)) ⁻¹' {(x, z)}) := by
      rw [hsing_prod, Measure.prod_prod,
        Measure.map_apply measurable_snd (measurableSet_singleton y),
        Measure.map_apply hmeas2 (measurableSet_singleton (x, z))]
    rw [Measure.map_apply (measurable_snd.prodMk hmeas2) (measurableSet_singleton (y, (x, z))),
      hrhs]
    cases z
    · have hpre1 : (fun p : Bool × Bool ↦ (p.2, (p.1, false))) ⁻¹' {(y, (x, false))} =
          {(x, y)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> cases x <;> cases y <;> simp
      have hpre2 : (Prod.snd : Bool × Bool → Bool) ⁻¹' {y} = {(false, y)} ∪ {(true, y)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> cases y <;> simp
      have hpre3 : (fun p : Bool × Bool ↦ (p.1, false)) ⁻¹' {(x, false)} =
          {(x, false)} ∪ {(x, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> cases x <;> simp
      rw [hpre1, hpre2, hpre3, measure_union (by simp) (measurableSet_singleton _),
        measure_union (by simp) (measurableSet_singleton _),
        boolProdUniform_singleton, boolProdUniform_singleton, boolProdUniform_singleton,
        boolProdUniform_singleton, boolProdUniform_singleton,
        four_inv_add_four_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
      norm_num
    · have hpre1 : (fun p : Bool × Bool ↦ (p.2, (p.1, false))) ⁻¹' {(y, (x, true))} = ∅ := by
        ext ⟨a, b⟩; simp
      have hpre3 : (fun p : Bool × Bool ↦ (p.1, false)) ⁻¹' {(x, true)} = ∅ := by
        ext ⟨a, b⟩; simp
      simp [hpre1, hpre3]
  exact kernelCondMutualInfoRV_eq_zero_of_indepFun_prod measurable_fst.aemeasurable
    measurable_snd.aemeasurable aemeasurable_const hind

/-- Exact evaluation on independent uniform Boolean coins $(X, Y)$ conditioned on their parity
$Z = X \oplus Y$: $I_P(X; Y \mid X \oplus Y) = \log 2$ (even though $I_P(X; Y) = 0$). -/
theorem kernelCondMutualInfoRV_bool_xor :
    kernelCondMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (fun p ↦ xor p.1 p.2)
      (uniformBoolMeasure.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2) := by
  change kernelCondMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (fun p ↦ xor p.1 p.2)
    boolProdUniform = _
  have : IsProbabilityMeasure boolProdUniform := by
    dsimp only [boolProdUniform]
    infer_instance
  rw [kernelCondMutualInfoRV_eq_sum_cond (Prod.fst : Bool × Bool → Bool) Prod.snd
    (fun p ↦ xor p.1 p.2) boolProdUniform measurable_fst.aemeasurable
    measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable, Fintype.sum_bool]
  have hmi_false : mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd
      boolProdUniform[|(fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false}] =
      ENNReal.ofReal (Real.log 2) := by
    rw [cond_boolProdUniform_xor_false, mutualInfoRV_def]
    have hid : (fun p : Bool × Bool ↦ (p.1, p.2)) = id := rfl
    rw [hid, Measure.map_id, mutualInfo_diagonalBoolMeasure]
  have hmi_true : mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd
      boolProdUniform[|(fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true}] =
      ENNReal.ofReal (Real.log 2) := by
    rw [cond_boolProdUniform_xor_true, mutualInfoRV_def]
    have hid : (fun p : Bool × Bool ↦ (p.1, p.2)) = id := rfl
    rw [hid, Measure.map_id]
    refine le_antisymm ?_ ?_
    · rw [← mutualInfo_diagonalBoolMeasure]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id Measurable.of_discrete
    · rw [← mutualInfo_diagonalBoolMeasure]
      have hback : (diagonalBoolMeasure.map (Prod.map id not)).map (Prod.map id not) =
          diagonalBoolMeasure := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        have hcomp : Prod.map (id : Bool → Bool) not ∘ Prod.map id not = id := by
          ext ⟨x, y⟩ <;> simp
        rw [hcomp, Measure.map_id]
      conv_lhs => rw [← hback]
      exact mutualInfo_map_prodMap_le _ measurable_id Measurable.of_discrete
  rw [boolProdUniform_xor_preimage false, boolProdUniform_xor_preimage true, hmi_false, hmi_true,
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Non-vacuity witness on `Bool × Bool`: on the same product space with independent uniform
Boolean coordinates $(X, Y)$ satisfying $I_P(X; Y) = 0$, conditioning on a constant $Z_0$ gives
$I_P(X; Y \mid Z_0) = 0$, whereas conditioning on the XOR parity $Z_1 = X \oplus Y$ yields
$I_P(X; Y \mid Z_1) = \log 2 \in (0, \infty)$. -/
theorem exists_bool_kernelCondMutualInfoRV_zero_and_pos :
    ∃ (P : Measure (Bool × Bool)) (X Y : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ mutualInfoRV X Y P = 0 ∧
      (∃ Z₀ : Bool × Bool → Bool, kernelCondMutualInfoRV X Y Z₀ P = 0) ∧
      ∃ Z₁ : Bool × Bool → Bool,
        0 < kernelCondMutualInfoRV X Y Z₁ P ∧ kernelCondMutualInfoRV X Y Z₁ P ≠ ∞ := by
  refine ⟨uniformBoolMeasure.prod uniformBoolMeasure, Prod.fst, Prod.snd, inferInstance,
    kernelMutualInfoRV_bool_fst_snd_zero, ⟨fun _ ↦ false, kernelCondMutualInfoRV_bool_const_zero⟩,
    ⟨fun p ↦ xor p.1 p.2, ?_, ?_⟩⟩
  · rw [kernelCondMutualInfoRV_bool_xor, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [kernelCondMutualInfoRV_bool_xor]
    exact ENNReal.ofReal_ne_top

end Witnesses

end InformationTheory
