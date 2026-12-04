module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Conditional

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Probability.Kernel.SharedCondLaw
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Composition.ParallelComp
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Conditional

/-!
# Wyner's Common Information

Conditional-independence couplings and **Wyner's common information**
$C_W(X; Y) = \inf_{X \perp Y \mid W} I(X, Y; W)$ on standard Borel spaces under standard Lean
axioms.

## Main declarations

* `PaperLib.InformationTheory.IsCondIndepCoupling`,
  `PaperLib.InformationTheory.isCondIndepCoupling_def`,
  `PaperLib.InformationTheory.isCondIndepCoupling_iff`: conditional-independence coupling predicate.
* `PaperLib.InformationTheory.wynerCommonInfo`,
  `PaperLib.InformationTheory.wynerCommonInfo_def`,
  `PaperLib.InformationTheory.wynerCommonInfo_le_of_isCondIndepCoupling`,
  `PaperLib.InformationTheory.le_wynerCommonInfo`,
  `PaperLib.InformationTheory.wynerCommonInfo_zero`,
  `PaperLib.InformationTheory.wynerCommonInfo_dirac`,
  `PaperLib.InformationTheory.wynerCommonInfo_prod`.
* `PaperLib.InformationTheory.mutualInfoRV_le_of_condIndepFun`,
  `PaperLib.InformationTheory.mutualInfo_le_wynerCommonInfo`,
  `PaperLib.InformationTheory.wynerCommonInfo_eq_zero_iff`,
  `PaperLib.InformationTheory.wynerCommonInfo_le_shannonEntropy_fst`,
  `PaperLib.InformationTheory.wynerCommonInfo_le_shannonEntropy_snd`.
* `PaperLib.InformationTheory.wynerCommonInfo_comp_le`,
  `PaperLib.InformationTheory.wynerCommonInfo_map_equiv`,
  `PaperLib.InformationTheory.wynerCommonInfo_swap`,
  `PaperLib.InformationTheory.wynerCommonInfo_prod_le_add`,
  `PaperLib.InformationTheory.wynerCommonInfo_pi_le_sum`.
* `PaperLib.InformationTheory.condJoint`, `PaperLib.InformationTheory.condJoint_def`,
  `PaperLib.InformationTheory.condJoint_zero`,
  `PaperLib.InformationTheory.wynerCommonInfo_le_cond_add_shannonEntropy`,
  `PaperLib.InformationTheory.mul_wynerCommonInfo_cond_prod_le`.
* `PaperLib.InformationTheory.wynerCommonInfo_uniformBool_prod`,
  `PaperLib.InformationTheory.wynerCommonInfo_uniformBoolMeasure_prod`,
  `PaperLib.InformationTheory.wynerCommonInfo_diagonalBoolMeasure`,
  `PaperLib.InformationTheory.exists_wynerCommonInfo_zero_and_pos`.

## References

* Aaron D. Wyner, *The common information of two dependent random variables*, IEEE Transactions on
  Information Theory **21** (1975), 163–179, doi:10.1109/tit.1975.1055346.
* Himanshu Tyagi, *Common Information and Secret Key Capacity*, IEEE Transactions on Information
  Theory (2013), doi:10.1109/tit.2013.2264355.
* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Imre Csiszár and János Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling, vol. 99, Springer Nature Switzerland, 2021, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.
-/

public section

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.InformationTheory

section CouplingAndDefinition

/-- A **conditional-independence coupling** of `π : Measure (α × β)` is a standard Borel
probability space `(Ω', P')`, measurable `X' : Ω' → α`, `Y' : Ω' → β` with law `π`, and
measurable `W : Ω' → γ` into a standard Borel space `γ` with `X' ⊥ Y' ∣ W`. -/
def IsCondIndepCoupling {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) {Ω' γ : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace γ] (P' : Measure Ω') (X' : Ω' → α) (Y' : Ω' → β)
    (W : Ω' → γ) : Prop :=
  ∃ hP : IsProbabilityMeasure P', let _ := hP; Measurable X' ∧ Measurable Y' ∧ ∃ hW : Measurable W,
    HasLaw (fun ω ↦ (X' ω, Y' ω)) π P' ∧ ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap W inferInstance) (Measurable.comap_le hW) X' Y' P'

/-- Definitional unfolding of `IsCondIndepCoupling`. -/
theorem isCondIndepCoupling_def {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) {Ω' γ : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace γ] (P' : Measure Ω') (X' : Ω' → α) (Y' : Ω' → β)
    (W : Ω' → γ) : IsCondIndepCoupling π P' X' Y' W = (∃ hP : IsProbabilityMeasure P', let _ := hP
      Measurable X' ∧ Measurable Y' ∧ ∃ hW : Measurable W, HasLaw (fun ω ↦ (X' ω, Y' ω)) π P' ∧
        ProbabilityTheory.CondIndepFun (MeasurableSpace.comap W inferInstance)
          (Measurable.comap_le hW) X' Y' P') := by rfl

/-- Logical characterization of `IsCondIndepCoupling`. -/
@[grind =]
theorem isCondIndepCoupling_iff {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {Ω' γ : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace γ] {P' : Measure Ω'} {X' : Ω' → α} {Y' : Ω' → β}
    {W : Ω' → γ} : IsCondIndepCoupling π P' X' Y' W ↔ ∃ hP : IsProbabilityMeasure P', let _ := hP
      Measurable X' ∧ Measurable Y' ∧ ∃ hW : Measurable W, HasLaw (fun ω ↦ (X' ω, Y' ω)) π P' ∧
        ProbabilityTheory.CondIndepFun (MeasurableSpace.comap W inferInstance)
          (Measurable.comap_le hW) X' Y' P' := Iff.rfl

private lemma isCondIndepCoupling_isProbabilityMeasure {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] {π : Measure (α × β)} {Ω' γ : Type}
    [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [MeasurableSpace γ]
    {P' : Measure Ω'} {X' : Ω' → α} {Y' : Ω' → β} {W : Ω' → γ}
    (h : IsCondIndepCoupling π P' X' Y' W) : IsProbabilityMeasure π := by
  rcases h with ⟨hP, _, _, _, hlaw, _⟩
  exact ⟨by rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable .univ,
    preimage_univ, measure_univ]⟩

private lemma isCondIndepCoupling_symm {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {Ω' γ : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace γ] {P' : Measure Ω'} {X' : Ω' → α} {Y' : Ω' → β}
    {W : Ω' → γ} (h : IsCondIndepCoupling π P' X' Y' W) :
    IsCondIndepCoupling (π.map Prod.swap) P' Y' X' W := by
  rcases h with ⟨hP, hX, hY, hW, hlaw, hCI⟩
  refine ⟨hP, hY, hX, hW, ⟨(hY.prodMk hX).aemeasurable, ?_⟩, hCI.symm⟩
  rw [← hlaw.map_eq, Measure.map_map measurable_swap (hX.prodMk hY)]; rfl

private lemma isCondIndepCoupling_comp {α β α' β' : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    {π : Measure (α × β)} {Ω' γ : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace γ] {P' : Measure Ω'} {X' : Ω' → α} {Y' : Ω' → β}
    {W : Ω' → γ} (h : IsCondIndepCoupling π P' X' Y' W) {f : α → α'} {g : β → β'}
    (hf : Measurable f) (hg : Measurable g) :
    IsCondIndepCoupling (π.map (Prod.map f g)) P' (f ∘ X') (g ∘ Y') W := by
  rcases h with ⟨hP, hX, hY, hW, hlaw, hCI⟩
  refine ⟨hP, hf.comp hX, hg.comp hY, hW, ⟨((hf.comp hX).prodMk (hg.comp hY)).aemeasurable, ?_⟩,
    hCI.comp hf hg⟩
  rw [← hlaw.map_eq, Measure.map_map (hf.prodMap hg) (hX.prodMk hY)]; rfl

/-- **Wyner's common information** $C_W(\pi) \in [0, \infty]$ of `π : Measure (α × β)`. -/
noncomputable def wynerCommonInfo {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω')
    (P' : Measure Ω') (γ : Type) (_ : MeasurableSpace γ) (_ : StandardBorelSpace γ)
    (X' : Ω' → α) (Y' : Ω' → β) (W : Ω' → γ),
    IsCondIndepCoupling π P' X' Y' W ∧ r = mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W P' }

/-- Definitional unfolding of `wynerCommonInfo`. -/
theorem wynerCommonInfo_def {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) : wynerCommonInfo π =
      sInf { r : ℝ≥0∞ | ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω')
        (P' : Measure Ω') (γ : Type) (_ : MeasurableSpace γ) (_ : StandardBorelSpace γ)
        (X' : Ω' → α) (Y' : Ω' → β) (W : Ω' → γ),
        IsCondIndepCoupling π P' X' Y' W ∧ r = mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W P' } := by rfl

/-- Any conditional-independence coupling of `π` bounds `wynerCommonInfo π` from above. -/
theorem wynerCommonInfo_le_of_isCondIndepCoupling {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (π : Measure (α × β)) {Ω' γ : Type}
    [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [MeasurableSpace γ] [StandardBorelSpace γ]
    {P' : Measure Ω'} {X' : Ω' → α} {Y' : Ω' → β} {W : Ω' → γ}
    (h : IsCondIndepCoupling π P' X' Y' W) :
    wynerCommonInfo π ≤ mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W P' :=
  sInf_le ⟨Ω', inferInstance, inferInstance, P', γ, inferInstance, inferInstance, X', Y', W, h, rfl⟩

/-- Lower-bound principle for `wynerCommonInfo π`. -/
theorem le_wynerCommonInfo {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) {a : ℝ≥0∞}
    (h : ∀ (Ω' : Type) [MeasurableSpace Ω'] [StandardBorelSpace Ω'] (P' : Measure Ω') (γ : Type)
      [MeasurableSpace γ] [StandardBorelSpace γ] (X' : Ω' → α) (Y' : Ω' → β) (W : Ω' → γ),
      IsCondIndepCoupling π P' X' Y' W → a ≤ mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W P') :
    a ≤ wynerCommonInfo π :=
  le_sInf <| by rintro r ⟨Ω', _, _, P', γ, _, _, X', Y', W, hc, rfl⟩; exact h Ω' P' γ X' Y' W hc

/-- The zero measure admits no probability couplings, so its Wyner common information is `⊤`. -/
@[simp]
theorem wynerCommonInfo_zero {α β : Type} [MeasurableSpace α] [MeasurableSpace β] :
    wynerCommonInfo (0 : Measure (α × β)) = ⊤ := by
  rw [wynerCommonInfo_def, eq_top_iff]; refine le_sInf ?_
  rintro _ ⟨_, _, _, _, _, _, _, _, _, _, hc, _⟩
  exact absurd (isCondIndepCoupling_isProbabilityMeasure hc).measure_univ (by simp)

private lemma condIndepFun_const_unit {Ω α β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hind : X ⟂ᵢ[P] Y) :
    ProbabilityTheory.CondIndepFun (MeasurableSpace.comap (fun _ : Ω ↦ ()) inferInstance)
      (Measurable.comap_le measurable_const) X Y P := by
  have hm_bot : MeasurableSpace.comap (fun _ : Ω ↦ ()) (inferInstance : MeasurableSpace Unit) =
      ⊥ := MeasurableSpace.ext fun s ↦ ⟨by
    rintro ⟨t, _, rfl⟩; by_cases h : () ∈ t
    · rw [show (fun _ : Ω ↦ ()) ⁻¹' t = univ by ext _; simp [h]]; exact @MeasurableSet.univ Ω ⊥
    · rw [show (fun _ : Ω ↦ ()) ⁻¹' t = ∅ by ext _; simp [h]]; exact @MeasurableSet.empty Ω ⊥,
    by intro hs; rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
       exacts [⟨∅, .empty, rfl⟩, ⟨univ, .univ, rfl⟩]⟩
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hY]; intro s t hs ht
  simp only [hm_bot, condExp_bot]; refine Filter.Eventually.of_forall fun _ ↦ ?_
  simp only [integral_indicator (hX hs), integral_indicator (hY ht),
    integral_indicator ((hX hs).inter (hY ht)), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) s t hs ht,
    ENNReal.toReal_mul]

private lemma mutualInfoRV_const_right {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → α} (hZ : Measurable Z) (c : Unit) :
    mutualInfoRV Z (fun _ ↦ c) P = 0 := by
  rw [mutualInfoRV_def, mutualInfo_eq_zero_iff]
  have hprod : P.map (fun ω ↦ (Z ω, c)) = (P.map Z).prod (Measure.dirac c) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (hZ.prodMk measurable_const) (hs.prod ht), Measure.prod_prod]
    by_cases hc : c ∈ t
    · rw [show (fun ω ↦ (Z ω, c)) ⁻¹' (s ×ˢ t) = Z ⁻¹' s by ext; simp [hc],
        Measure.map_apply hZ hs, Measure.dirac_apply' c ht, indicator_of_mem hc, Pi.one_apply,
        mul_one]
    · rw [show (fun ω ↦ (Z ω, c)) ⁻¹' (s ×ˢ t) = ∅ by ext; simp [hc], measure_empty,
        Measure.dirac_apply' c ht, indicator_of_notMem hc, mul_zero]
  simp [hprod]

/-- Every Dirac measure `(x, y)` on `α × β` has zero Wyner common information. -/
@[simp]
theorem wynerCommonInfo_dirac {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (y : β) : wynerCommonInfo (Measure.dirac (x, y)) = 0 := by
  have hc : IsCondIndepCoupling (Measure.dirac (x, y)) (Measure.dirac ())
      (fun _ : Unit ↦ x) (fun _ : Unit ↦ y) (fun _ : Unit ↦ ()) :=
    ⟨inferInstance, measurable_const, measurable_const, measurable_const,
      ⟨measurable_const.aemeasurable, by rw [Measure.map_const, measure_univ, one_smul]⟩,
      condIndepFun_const_unit measurable_const measurable_const (indepFun_const_left _ _)⟩
  exact le_antisymm ((wynerCommonInfo_le_of_isCondIndepCoupling _ hc).trans_eq
    (mutualInfoRV_const_right measurable_const ())) bot_le

/-- Every product of probability measures on standard Borel spaces has zero Wyner common info. -/
@[simp]
theorem wynerCommonInfo_prod {α β : Type} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : wynerCommonInfo (μ.prod ν) = 0 := by
  have hind : (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; change (μ.prod ν).map id = _; simp
  have hc : IsCondIndepCoupling (μ.prod ν) (μ.prod ν) Prod.fst Prod.snd (fun _ ↦ ()) :=
    ⟨inferInstance, measurable_fst, measurable_snd, measurable_const, HasLaw.id,
      condIndepFun_const_unit measurable_fst measurable_snd hind⟩
  exact le_antisymm ((wynerCommonInfo_le_of_isCondIndepCoupling _ hc).trans_eq
    (mutualInfoRV_const_right (measurable_fst.prodMk measurable_snd) ())) bot_le

end CouplingAndDefinition

section LowerAndEntropyBounds

/-- **Markov-chain data processing inequality**: if $X \perp Y \mid W$ under $P$, then
$I_P(X; Y) \le I_P(X; W)$. -/
theorem mutualInfoRV_le_of_condIndepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {W : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hCI : X ⟂ᵢ[W, hW; P] Y) :
    mutualInfoRV X Y P ≤ mutualInfoRV X W P := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty α := ⟨X (Classical.arbitrary Ω)⟩; have : Nonempty β := ⟨Y (Classical.arbitrary Ω)⟩
  let κ : Kernel γ β := condDistrib Y W P; let K : Kernel (α × γ) (α × β) := Kernel.id ∥ₖ κ
  have hdir : ∀ s : Set α, MeasurableSet s → Measurable (fun x : α ↦ Measure.dirac x s) :=
    fun s hs ↦ by simp_rw [show ∀ x, Measure.dirac x s = s.indicator 1 x from
      fun x ↦ Measure.dirac_apply' x hs]; exact measurable_const.indicator hs
  have hprod : K ∘ₘ ((P.map X).prod (P.map W)) = (P.map X).prod (P.map Y) := by
    refine Measure.ext_prod_iff.mpr fun {s t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) K.aemeasurable, Measure.prod_prod]
    simp_rw [show ∀ p : α × γ, K p (s ×ˢ t) = Measure.dirac p.1 s * κ p.2 t from fun p ↦ by
      rw [Kernel.parallelComp_apply_prod, Kernel.id_apply]]
    rw [lintegral_prod_mul (hdir s hs).aemeasurable (Kernel.measurable_coe κ ht).aemeasurable,
      ← Measure.bind_apply ht κ.aemeasurable, condDistrib_comp_map hW.aemeasurable hY.aemeasurable,
      show (fun x : α ↦ Measure.dirac x s) = s.indicator 1 from funext fun x ↦
        Measure.dirac_apply' x hs, lintegral_indicator_one hs]
  have hjoint : K ∘ₘ (P.map fun ω ↦ (X ω, W ω)) = P.map fun ω ↦ (X ω, Y ω) := by
    refine Measure.ext_prod_iff.mpr fun {s t} hs ht ↦ ?_
    rw [Measure.bind_apply (hs.prod ht) K.aemeasurable, Measure.map_apply (hX.prodMk hY)
        (hs.prod ht), show (fun p : α × γ ↦ K p (s ×ˢ t)) = fun p ↦ Measure.dirac p.1 s * κ p.2 t
        from funext fun p ↦ by rw [Kernel.parallelComp_apply_prod, Kernel.id_apply],
      lintegral_map (f := fun p : α × γ ↦ Measure.dirac p.1 s * κ p.2 t)
        (((hdir s hs).comp measurable_fst).mul ((Kernel.measurable_coe κ ht).comp measurable_snd))
        (hX.prodMk hW), show (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ ((W ω, X ω), Y ω)) ⁻¹' ((univ ×ˢ s) ×ˢ t) from by ext; simp,
      ← Measure.map_apply ((hW.prodMk hX).prodMk hY) ((MeasurableSet.univ.prod hs).prod ht),
      hCI.map_prod_eq_compProd_prodMkRight hY hX hW, Measure.compProd_apply_prod
        (MeasurableSet.univ.prod hs) ht, setLIntegral_map (MeasurableSet.univ.prod hs)
        (Kernel.measurable_coe _ ht) (hW.prodMk hX),
      show (fun ω ↦ (W ω, X ω)) ⁻¹' (univ ×ˢ s) = X ⁻¹' s from by ext; simp,
      ← lintegral_indicator (hX hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hx : X ω ∈ s <;> simp [Measure.dirac_apply' _ hs, hx, κ]
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def,
    Measure.fst_map_prodMk hX hY, Measure.snd_map_prodMk hX hY, Measure.fst_map_prodMk hX hW,
    Measure.snd_map_prodMk hX hW, ← hjoint, ← hprod]; exact klDiv_comp_right_le _ _ K

/-- **Mutual-information lower bound**: `mutualInfo π ≤ wynerCommonInfo π`. -/
theorem mutualInfo_le_wynerCommonInfo {α β : Type} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] (π : Measure (α × β)) :
    mutualInfo π ≤ wynerCommonInfo π := by
  refine le_wynerCommonInfo π fun Ω' _ _ P' γ _ _ X' Y' W hc ↦ ?_
  rcases hc with ⟨_, hX, hY, hW, hlaw, hCI⟩
  have hI3 : mutualInfoRV X' W P' ≤ mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W P' := by
    change mutualInfoRV (Prod.fst ∘ fun ω ↦ (X' ω, Y' ω)) (id ∘ W) P' ≤ _
    exact mutualInfoRV_comp_le (hX.prodMk hY).aemeasurable hW.aemeasurable measurable_fst
      measurable_id
  exact (by rw [mutualInfoRV_def, hlaw.map_eq] : mutualInfo π = mutualInfoRV X' Y' P').trans_le
    ((mutualInfoRV_le_of_condIndepFun hX hY hW hCI).trans hI3)

/-- `wynerCommonInfo π = 0 ↔ π = π.fst.prod π.snd` on standard Borel spaces. -/
theorem wynerCommonInfo_eq_zero_iff {α β : Type} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] (π : Measure (α × β)) [IsProbabilityMeasure π] :
    wynerCommonInfo π = 0 ↔ π = π.fst.prod π.snd :=
  ⟨fun h0 ↦ mutualInfo_eq_zero_iff.mp <| le_antisymm ((mutualInfo_le_wynerCommonInfo π).trans_eq h0)
      bot_le, fun hprod ↦ by conv_lhs => rw [hprod]; exact wynerCommonInfo_prod π.fst π.snd⟩

private lemma countable_support_measure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    {x : α | μ {x} ≠ 0}.Countable := by
  have hcs := (summable_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) fun s : Finset α ↦ by
    have hle : ∑ x ∈ s, μ {x} ≤ 1 := by rw [sum_measure_singleton]; exact prob_le_one
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle).countable_support
  exact hcs.mono fun x hx ↦ by
    rw [Function.mem_support, ne_eq, ENNReal.toReal_eq_zero_iff]
    exact not_or.mpr ⟨hx, measure_ne_top μ _⟩

private lemma klDiv_dirac_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {x : α} (hx : μ {x} ≠ 0) :
    klDiv (Measure.dirac x) μ = ENNReal.ofReal (-Real.log (μ.real {x})) := by
  have hac : Measure.dirac x ≪ μ := fun s hs ↦ by
    by_cases h : x ∈ s
    · exact absurd (measure_mono_null (singleton_subset_iff.mpr h) hs) hx
    · simp [h]
  have hrn : (Measure.dirac x).rnDeriv μ =ᵐ[μ] ({x} : Set α).indicator (fun _ ↦ (μ {x})⁻¹) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      (measurable_const.indicator (measurableSet_singleton x)) fun t ht _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hac t, setLIntegral_indicator (measurableSet_singleton x),
      setLIntegral_const, Measure.dirac_apply' x ht, inter_comm]
    by_cases hxt : x ∈ t
    · rw [indicator_of_mem hxt, Pi.one_apply, inter_eq_right.mpr (singleton_subset_iff.mpr hxt),
        mul_comm, ENNReal.mul_inv_cancel hx (measure_ne_top μ _)]
    · rw [indicator_of_notMem hxt, inter_singleton_eq_empty.mpr hxt, measure_empty, mul_zero]
  have h1 : ∀ y ∈ ({x} : Set α)ᶜ,
      ENNReal.ofReal (klFun (({x} : Set α).indicator (fun _ ↦ (μ {x})⁻¹) y).toReal) = 1 :=
    fun y (hy : y ∉ ({x} : Set α)) ↦ by rw [indicator_of_notMem hy]; simp [klFun_zero]
  have hcompl : ∫⁻ y in ({x} : Set α)ᶜ,
      ENNReal.ofReal (klFun (({x} : Set α).indicator (fun _ ↦ (μ {x})⁻¹) y).toReal) ∂μ =
      μ {x}ᶜ := by
    rw [setLIntegral_congr_fun (measurableSet_singleton x).compl h1, setLIntegral_one]
  have hcongr : ∫⁻ y, ENNReal.ofReal (klFun ((Measure.dirac x).rnDeriv μ y).toReal) ∂μ =
      ∫⁻ y, ENNReal.ofReal (klFun (({x} : Set α).indicator (fun _ ↦ (μ {x})⁻¹) y).toReal) ∂μ :=
    lintegral_congr_ae (hrn.mono fun y hy ↦ by dsimp only; rw [hy])
  have hx_pos : 0 < μ.real {x} := ENNReal.toReal_pos hx (measure_ne_top μ _)
  have hx_le1 : μ.real {x} ≤ 1 := by
    simpa [Measure.real] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {x}))
  have h1_sub : 1 - μ {x} = ENNReal.ofReal (1 - μ.real {x}) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]; rfl
  have hkl_nn : 0 ≤ klFun (μ.real {x})⁻¹ := klFun_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
  rw [klDiv_eq_lintegral_klFun_of_ac hac, hcongr,
    ← lintegral_add_compl _ (measurableSet_singleton x), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hcompl,
    indicator_of_mem (mem_singleton x), measure_compl (measurableSet_singleton x)
      (measure_ne_top μ _), measure_univ, ENNReal.toReal_inv,
    show (μ {x}).toReal = μ.real {x} from rfl, h1_sub,
    ← ENNReal.ofReal_toReal (measure_ne_top μ {x}), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hkl_nn) (sub_nonneg.mpr hx_le1)]
  congr 1; rw [klFun_apply]; have hx_ne : μ.real {x} ≠ 0 := hx_pos.ne'
  have hmul : μ.real {x} * ((μ.real {x})⁻¹ * Real.log (μ.real {x})⁻¹ + 1 - (μ.real {x})⁻¹) +
      (1 - μ.real {x}) = Real.log (μ.real {x})⁻¹ := by field_simp; ring
  rw [show (μ {x}).toReal = μ.real {x} from rfl, hmul, Real.log_inv]

private lemma mutualInfoRV_id_fst_eq_shannonEntropy {α β : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) [IsProbabilityMeasure π] (hπ : ∑' x : α, π.fst {x} = 1) :
    mutualInfoRV (fun p : α × β ↦ p) Prod.fst π = shannonEntropy π.fst := by
  let μ := π.fst; let C : Set α := {x : α | μ {x} ≠ 0}
  have hC_count : C.Countable := countable_support_measure_singleton μ
  have hC_meas : MeasurableSet C := hC_count.measurableSet
  have hμC : μ C = 1 := by
    have : Countable C := hC_count.to_subtype
    have h1 : ∑' x : C, μ {x.1} = 1 :=
      (tsum_subtype_eq_of_support_subset (f := fun x ↦ μ {x}) (fun _ hx ↦ hx)).trans hπ
    have hC_eq : C = ⋃ x : C, {x.1} := ext fun a ↦
      ⟨fun ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, mem_singleton a⟩, fun ha ↦ by
        rcases mem_iUnion.mp ha with ⟨⟨b, hb⟩, h⟩; rw [mem_singleton_iff] at h; exact h ▸ hb⟩
    have hu : μ (⋃ x : C, ({x.1} : Set α)) = ∑' x : C, μ {x.1} :=
      measure_iUnion (fun x y hxy ↦ disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy))
        (fun _ ↦ measurableSet_singleton _)
    rw [← hC_eq] at hu; exact hu.trans h1
  have hμCc : μ Cᶜ = 0 := by
    rw [measure_compl hC_meas (measure_ne_top μ _), measure_univ, hμC, tsub_self]
  let σ : Measure ((α × β) × α) := π.map fun p ↦ (p, p.1)
  let κ₀ : Kernel (α × β) α := Kernel.deterministic Prod.fst measurable_fst
  have hσ_eq : σ = π ⊗ₘ κ₀ := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (by fun_prop : Measurable fun p : α × β ↦ (p, p.1)) (hs.prod ht),
      Measure.compProd_apply_prod hs ht]
    simp_rw [κ₀, Kernel.deterministic_apply' measurable_fst _ ht]
    rw [show (fun p : α × β ↦ (p, p.1)) ⁻¹' (s ×ˢ t) = s ∩ Prod.fst ⁻¹' t by ext; simp,
      ← lintegral_indicator_one (hs.inter (measurable_fst ht)), ← lintegral_indicator hs]
    refine lintegral_congr fun p ↦ ?_
    by_cases hps : p ∈ s <;> by_cases hpt : p.1 ∈ t <;> simp [hps, hpt]
  have hσ_fst : σ.fst = π := by
    dsimp only [σ]; rw [Measure.fst, Measure.map_map measurable_fst
      (by fun_prop : Measurable fun p : α × β ↦ (p, p.1))]; exact Measure.map_id
  have hσ_snd : σ.snd = μ := by
    dsimp only [σ, μ]; rw [Measure.snd, Measure.map_map measurable_snd
      (by fun_prop : Measurable fun p : α × β ↦ (p, p.1))]; rfl
  rw [mutualInfoRV_def]; change mutualInfo σ = shannonEntropy μ
  rw [mutualInfo_def, hσ_fst, hσ_snd, hσ_eq, ← Measure.compProd_const (μ := π) (ν := μ),
    TauCeti.klDiv_compProd_eq_add_lintegral, klDiv_self, zero_add]
  have hkl_eq : (∫⁻ p : α × β, klDiv (κ₀ p) (Kernel.const (α × β) μ p) ∂π) =
      ∫⁻ x : α, klDiv (Measure.dirac x) μ ∂μ := by
    have hpt : ∀ p : α × β, klDiv (κ₀ p) (Kernel.const (α × β) μ p) = klDiv (Measure.dirac p.1) μ :=
      fun p ↦ by simp only [κ₀, Kernel.deterministic_apply, Kernel.const_apply]
    simp_rw [hpt]; exact (lintegral_map (ProbabilityTheory.Kernel.measurable_klDiv
      (Kernel.id : Kernel α α) (Kernel.const α μ)) measurable_fst).symm
  have houter : (fun x : α ↦ klDiv (Measure.dirac x) μ) =ᵐ[μ]
      fun x ↦ if x ∈ C then ENNReal.ofReal (-Real.log (μ.real {x})) else 0 := by
    refine ae_iff.mpr (measure_mono_null ?_ hμCc); intro x hx hxC; apply hx
    dsimp only; simp only [hxC, ↓reduceIte]; exact klDiv_dirac_of_singleton_ne_zero μ hxC
  rw [hkl_eq, lintegral_congr_ae houter,
    show (fun x ↦ if x ∈ C then ENNReal.ofReal (-Real.log (μ.real {x})) else 0) =
      C.indicator (fun x ↦ ENNReal.ofReal (-Real.log (μ.real {x}))) from
      funext fun x ↦ by by_cases hx : x ∈ C <;> simp [hx],
    lintegral_indicator hC_meas, lintegral_countable _ hC_count, shannonEntropy_def]
  simp_rw [mul_comm _ (μ _), show ∀ x : C, μ {x.1} * ENNReal.ofReal (-Real.log (μ.real {x.1})) =
      ENNReal.ofReal (Real.negMulLog (μ.real {x.1})) from fun x ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x.1}),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1; rw [Real.negMulLog, Measure.real]; ring]
  refine tsum_subtype_eq_of_support_subset
    (f := fun x ↦ ENNReal.ofReal (Real.negMulLog (μ.real {x}))) fun x hx h0 ↦ ?_
  rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero] at hx
  exact hx (by simp [Measure.real, h0])

/-- **First-marginal Shannon entropy upper bound**: `wynerCommonInfo π ≤ shannonEntropy π.fst`. -/
theorem wynerCommonInfo_le_shannonEntropy_fst {α β : Type}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (π : Measure (α × β)) [IsProbabilityMeasure π] (hπ : ∑' x : α, π.fst {x} = 1) :
    wynerCommonInfo π ≤ shannonEntropy π.fst :=
  (wynerCommonInfo_le_of_isCondIndepCoupling π ⟨inferInstance, measurable_fst, measurable_snd,
    measurable_fst, HasLaw.id, condIndepFun_self_left measurable_snd measurable_fst⟩).trans_eq
    (mutualInfoRV_id_fst_eq_shannonEntropy π hπ)

end LowerAndEntropyBounds

section DataProcessingAndSymmetry

/-- **Two-sided data processing inequality** for Wyner's common information. -/
theorem wynerCommonInfo_comp_le {α β α' β' : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    (π : Measure (α × β)) {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g) :
    wynerCommonInfo (π.map (Prod.map f g)) ≤ wynerCommonInfo π := by
  refine le_wynerCommonInfo π fun Ω' _ _ P' γ _ _ X' Y' W hc ↦ ?_
  rcases hc with ⟨hP, hX, hY, hW, hlaw, hCI⟩
  refine (wynerCommonInfo_le_of_isCondIndepCoupling _
    (isCondIndepCoupling_comp ⟨hP, hX, hY, hW, hlaw, hCI⟩ hf hg)).trans ?_
  change mutualInfoRV (Prod.map f g ∘ fun ω ↦ (X' ω, Y' ω)) (id ∘ W) P' ≤ _
  exact mutualInfoRV_comp_le (hX.prodMk hY).aemeasurable hW.aemeasurable (hf.prodMap hg)
    measurable_id

/-- **Invariance under product measurable equivalences** for Wyner's common information. -/
theorem wynerCommonInfo_map_equiv {α β α' β' : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    (π : Measure (α × β)) (f : α ≃ᵐ α') (g : β ≃ᵐ β') :
    wynerCommonInfo (π.map (Prod.map f g)) = wynerCommonInfo π := by
  refine le_antisymm (wynerCommonInfo_comp_le π f.measurable g.measurable) ?_
  have hback := wynerCommonInfo_comp_le (π.map (Prod.map f g)) f.symm.measurable g.symm.measurable
  rwa [Measure.map_map (f.symm.measurable.prodMap g.symm.measurable)
    (f.measurable.prodMap g.measurable), show Prod.map (⇑f.symm) (⇑g.symm) ∘ Prod.map (⇑f) (⇑g) = id
      from by funext ⟨x, y⟩; simp, Measure.map_id] at hback

/-- **Coordinate-swap symmetry** of Wyner's common information. -/
theorem wynerCommonInfo_swap {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (π : Measure (α × β)) : wynerCommonInfo (π.map Prod.swap) = wynerCommonInfo π := by
  have hle : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure (X × Y)),
      wynerCommonInfo (μ.map Prod.swap) ≤ wynerCommonInfo μ := fun μ ↦
    le_wynerCommonInfo μ fun Ω' _ _ P' γ _ _ X' Y' W hc ↦ by
      rcases hc with ⟨hP, hX, hY, hW, hlaw, hCI⟩
      refine (wynerCommonInfo_le_of_isCondIndepCoupling _
        (isCondIndepCoupling_symm ⟨hP, hX, hY, hW, hlaw, hCI⟩)).trans ?_
      change mutualInfoRV (Prod.swap ∘ fun ω ↦ (X' ω, Y' ω)) (id ∘ W) P' ≤ _
      exact mutualInfoRV_comp_le (hX.prodMk hY).aemeasurable hW.aemeasurable measurable_swap
        measurable_id
  refine le_antisymm (hle π) ?_; have hback := hle (π.map Prod.swap)
  rwa [Measure.map_map measurable_swap measurable_swap,
    show Prod.swap ∘ Prod.swap = id from funext fun ⟨_, _⟩ ↦ rfl, Measure.map_id] at hback

/-- **Second-marginal Shannon entropy upper bound**: `wynerCommonInfo π ≤ shannonEntropy π.snd`. -/
theorem wynerCommonInfo_le_shannonEntropy_snd {α β : Type}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (π : Measure (α × β)) [IsProbabilityMeasure π] (hπ : ∑' y : β, π.snd {y} = 1) :
    wynerCommonInfo π ≤ shannonEntropy π.snd := by
  rw [← wynerCommonInfo_swap π]
  refine (wynerCommonInfo_le_shannonEntropy_fst (π.map Prod.swap) ?_).trans_eq ?_
  · rwa [Measure.fst_map_swap]
  · rw [Measure.fst_map_swap]

end DataProcessingAndSymmetry

section ProductSubadditivity

private lemma klDiv_map_left_inv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : A → B} {g : B → A} (hf : Measurable f) (hg : Measurable g) (hgf : g ∘ f = id) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hf) ?_; have hback := klDiv_map_le (μ.map f) (ν.map f) hg
  rwa [Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_map hg hf, hgf, Measure.map_id]
    at hback

private lemma condExp_prod_indicator_eq {Ω₁ Ω₂ γ₁ γ₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (W₁ : Ω₁ → γ₁) (W₂ : Ω₂ → γ₂) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    {C₁ : Set Ω₁} {C₂ : Set Ω₂} (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂) :
    (P₁.prod P₂)[(C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ)) |
        (MeasurableSpace.comap W₁ inferInstance).prod
          (MeasurableSpace.comap W₂ inferInstance)] =ᵐ[P₁.prod P₂]
      fun ω ↦ P₁[C₁.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W₁ inferInstance] ω.1 *
        P₂[C₂.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W₂ inferInstance] ω.2 := by
  let φ : Ω₁ × Ω₂ → ℝ := fun ω ↦
    P₁[C₁.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W₁ inferInstance] ω.1 *
      P₂[C₂.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W₂ inferInstance] ω.2
  have hmW_le := MeasurableSpace.prod_mono hW₁.comap_le hW₂.comap_le
  have hφ_sm : StronglyMeasurable[(MeasurableSpace.comap W₁ inferInstance).prod
      (MeasurableSpace.comap W₂ inferInstance)] φ :=
    (stronglyMeasurable_condExp.comp_measurable (@measurable_fst Ω₁ Ω₂
      (MeasurableSpace.comap W₁ inferInstance) (MeasurableSpace.comap W₂ inferInstance))).mul
      (stronglyMeasurable_condExp.comp_measurable (@measurable_snd Ω₁ Ω₂
        (MeasurableSpace.comap W₁ inferInstance) (MeasurableSpace.comap W₂ inferInstance)))
  have hφ_int : Integrable φ (P₁.prod P₂) :=
    (integrable_condExp (μ := P₁) (m := MeasurableSpace.comap W₁ inferInstance)).mul_prod
      (integrable_condExp (μ := P₂) (m := MeasurableSpace.comap W₂ inferInstance))
  have hf_int : Integrable ((C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ))) (P₁.prod P₂) :=
    Integrable.indicator (integrable_const 1) (hC₁.prod hC₂)
  have hind_mul : (C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ)) = fun ω : Ω₁ × Ω₂ ↦
      C₁.indicator (fun _ ↦ (1 : ℝ)) ω.1 * C₂.indicator (fun _ ↦ (1 : ℝ)) ω.2 := by
    funext ⟨ω₁, ω₂⟩; by_cases h1 : ω₁ ∈ C₁ <;> by_cases h2 : ω₂ ∈ C₂ <;> simp [h1, h2]
  have hset_int : ∀ s : Set (Ω₁ × Ω₂), MeasurableSet[(MeasurableSpace.comap W₁ inferInstance).prod
      (MeasurableSpace.comap W₂ inferInstance)] s → ∫ ω in s, φ ω ∂(P₁.prod P₂) =
        ∫ ω in s, (C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂(P₁.prod P₂) := fun s hs ↦ by
    refine MeasurableSpace.induction_on_inter (C := fun t _ ↦ ∫ ω in t, φ ω ∂(P₁.prod P₂) =
        ∫ ω in t, (C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂(P₁.prod P₂))
      (@generateFrom_prod Ω₁ Ω₂ (MeasurableSpace.comap W₁ inferInstance)
        (MeasurableSpace.comap W₂ inferInstance)).symm
      (@isPiSystem_prod Ω₁ Ω₂ (MeasurableSpace.comap W₁ inferInstance)
        (MeasurableSpace.comap W₂ inferInstance)) (by simp) ?_ ?_ ?_ s hs
    · rintro t ⟨S₁, hS₁, S₂, hS₂, rfl⟩
      rw [hind_mul, setIntegral_prod_mul, setIntegral_prod_mul,
        setIntegral_condExp hW₁.comap_le (Integrable.indicator (integrable_const 1) hC₁) hS₁,
        setIntegral_condExp hW₂.comap_le (Integrable.indicator (integrable_const 1) hC₂) hS₂]
    · intro t htm ht_ind
      have h_add := integral_add_compl₀ (hmW_le _ htm).nullMeasurableSet hφ_int
      have h_add' := integral_add_compl₀ (hmW_le _ htm).nullMeasurableSet hf_int
      have huniv : ∫ ω, φ ω ∂(P₁.prod P₂) =
          ∫ ω, (C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂(P₁.prod P₂) := by
        rw [hind_mul, integral_prod_mul, integral_prod_mul,
          integral_condExp hW₁.comap_le, integral_condExp hW₂.comap_le]
      linarith
    · intro t_seq hdisj htm_seq ht_seq
      have h1 := hasSum_integral_iUnion (fun i ↦ hmW_le _ (htm_seq i)) hdisj hφ_int.integrableOn
      have h2 := hasSum_integral_iUnion (fun i ↦ hmW_le _ (htm_seq i)) hdisj hf_int.integrableOn
      exact h1.unique ((funext ht_seq : (fun i ↦ ∫ ω in t_seq i, φ ω ∂(P₁.prod P₂)) =
        fun i ↦ ∫ ω in t_seq i, (C₁ ×ˢ C₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂(P₁.prod P₂)) ▸ h2)
  exact (ae_eq_condExp_of_forall_setIntegral_eq hmW_le hf_int (fun _ _ _ ↦ hφ_int.integrableOn)
    (fun s hs _ ↦ hset_int s hs) hφ_sm.aestronglyMeasurable).symm

private lemma comap_prodMap {E₁ E₂ F₁ F₂ : Type*}
    [MeasurableSpace F₁] [MeasurableSpace F₂] (f₁ : E₁ → F₁) (f₂ : E₂ → F₂) :
    MeasurableSpace.comap (Prod.map f₁ f₂) inferInstance =
      (MeasurableSpace.comap f₁ inferInstance).prod (MeasurableSpace.comap f₂ inferInstance) := by
  change MeasurableSpace.comap (Prod.map f₁ f₂) (MeasurableSpace.prod _ _) =
    MeasurableSpace.prod _ _
  rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp, MeasurableSpace.prod, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]; rfl

private lemma condIndep_congr_all {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {mW₁ mW₂ mX₁ mX₂ mY₁ mY₂ : MeasurableSpace Ω}
    (hW : mW₁ = mW₂) (hX : mX₁ = mX₂) (hY : mY₁ = mY₂) (hmW₁ : mW₁ ≤ m₀) (hmW₂ : mW₂ ≤ m₀) :
    CondIndep (mΩ := m₀) mW₁ mX₁ mY₁ hmW₁ μ ↔ CondIndep (mΩ := m₀) mW₂ mX₂ mY₂ hmW₂ μ := by
  cases hW; cases hX; cases hY; exact Iff.rfl

private lemma condIndepFun_prodMap_of_condIndepFun {Ω₁ Ω₂ γ₁ γ₂ α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → α₁} {Y₁ : Ω₁ → β₁} {W₁ : Ω₁ → γ₁} {X₂ : Ω₂ → α₂} {Y₂ : Ω₂ → β₂} {W₂ : Ω₂ → γ₂}
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hW₁ : Measurable W₁)
    (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂) (hW₂ : Measurable W₂)
    (hCI₁ : X₁ ⟂ᵢ[W₁, hW₁; P₁] Y₁) (hCI₂ : X₂ ⟂ᵢ[W₂, hW₂; P₂] Y₂) :
    (Prod.map X₁ X₂) ⟂ᵢ[(Prod.map W₁ W₂), (hW₁.prodMap hW₂); P₁.prod P₂] (Prod.map Y₁ Y₂) := by
  rw [condIndepFun_iff_condIndep, condIndep_congr_all (μ := P₁.prod P₂)
    (comap_prodMap W₁ W₂) (comap_prodMap X₁ X₂) (comap_prodMap Y₁ Y₂)
    (hW₁.prodMap hW₂).comap_le (MeasurableSpace.prod_mono hW₁.comap_le hW₂.comap_le)]
  refine CondIndepSets.condIndep (MeasurableSpace.prod_mono hX₁.comap_le hX₂.comap_le)
    (MeasurableSpace.prod_mono hY₁.comap_le hY₂.comap_le)
    (@isPiSystem_prod Ω₁ Ω₂ (MeasurableSpace.comap X₁ inferInstance)
      (MeasurableSpace.comap X₂ inferInstance))
    (@isPiSystem_prod Ω₁ Ω₂ (MeasurableSpace.comap Y₁ inferInstance)
      (MeasurableSpace.comap Y₂ inferInstance))
    (@generateFrom_prod Ω₁ Ω₂ (MeasurableSpace.comap X₁ inferInstance)
      (MeasurableSpace.comap X₂ inferInstance)).symm
    (@generateFrom_prod Ω₁ Ω₂ (MeasurableSpace.comap Y₁ inferInstance)
      (MeasurableSpace.comap Y₂ inferInstance)).symm ?_
  rw [condIndepSets_iff]
  · rintro _ _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ ⟨B₁, hB₁, B₂, hB₂, rfl⟩; rw [prod_inter_prod]
    filter_upwards [condExp_prod_indicator_eq W₁ W₂ hW₁ hW₂ ((hX₁.comap_le _ hA₁).inter
        (hY₁.comap_le _ hB₁)) ((hX₂.comap_le _ hA₂).inter (hY₂.comap_le _ hB₂))
        (P₁ := P₁) (P₂ := P₂),
      condExp_prod_indicator_eq W₁ W₂ hW₁ hW₂ (hX₁.comap_le _ hA₁) (hX₂.comap_le _ hA₂)
        (P₁ := P₁) (P₂ := P₂),
      condExp_prod_indicator_eq W₁ W₂ hW₁ hW₂ (hY₁.comap_le _ hB₁) (hY₂.comap_le _ hB₂)
        (P₁ := P₁) (P₂ := P₂),
      Measure.quasiMeasurePreserving_fst.ae (((condIndepFun_iff _ _ X₁ Y₁ hX₁ hY₁ P₁).mp hCI₁)
        A₁ B₁ hA₁ hB₁),
      Measure.quasiMeasurePreserving_snd.ae (((condIndepFun_iff _ _ X₂ Y₂ hX₂ hY₂ P₂).mp hCI₂)
        A₂ B₂ hA₂ hB₂)] with ω hABω hAω hBω h1ω h2ω
    rw [hABω, Pi.mul_apply, hAω, hBω, h1ω, h2ω]; simp only [Pi.mul_apply]; ring
  · rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩; exact (hX₁.comap_le _ hA₁).prod (hX₂.comap_le _ hA₂)
  · rintro _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩; exact (hY₁.comap_le _ hB₁).prod (hY₂.comap_le _ hB₂)

private lemma prod_prod_map_prodProdProdComm {A₁ A₂ B₁ B₂ : Type*}
    [MeasurableSpace A₁] [MeasurableSpace A₂] [MeasurableSpace B₁] [MeasurableSpace B₂]
    (ν₁ : Measure A₁) (ν₁' : Measure B₁) (ν₂ : Measure A₂) (ν₂' : Measure B₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₁']
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₂']
    (e : (A₁ × B₁) × (A₂ × B₂) ≃ᵐ (A₁ × A₂) × (B₁ × B₂))
    (he : ∀ p : (A₁ × B₁) × (A₂ × B₂), e p = ((p.1.1, p.2.1), (p.1.2, p.2.2))) :
    ((ν₁.prod ν₁').prod (ν₂.prod ν₂')).map e = (ν₁.prod ν₂).prod (ν₁'.prod ν₂') := by
  let e₁ : (A₁ × B₁) × (A₂ × B₂) ≃ᵐ A₁ × (B₁ × (A₂ × B₂)) := MeasurableEquiv.prodAssoc
  let e₂ : A₁ × (B₁ × (A₂ × B₂)) ≃ᵐ A₁ × ((B₁ × A₂) × B₂) :=
    (MeasurableEquiv.refl A₁).prodCongr MeasurableEquiv.prodAssoc.symm
  let e₃ : A₁ × ((B₁ × A₂) × B₂) ≃ᵐ A₁ × ((A₂ × B₁) × B₂) :=
    (MeasurableEquiv.refl A₁).prodCongr (MeasurableEquiv.prodComm.prodCongr (.refl B₂))
  let e₄ : A₁ × ((A₂ × B₁) × B₂) ≃ᵐ A₁ × (A₂ × (B₁ × B₂)) :=
    (MeasurableEquiv.refl A₁).prodCongr MeasurableEquiv.prodAssoc
  let e₅ : A₁ × (A₂ × (B₁ × B₂)) ≃ᵐ (A₁ × A₂) × (B₁ × B₂) := MeasurableEquiv.prodAssoc.symm
  have hp1 : MeasurePreserving e₁ ((ν₁.prod ν₁').prod (ν₂.prod ν₂'))
      (ν₁.prod (ν₁'.prod (ν₂.prod ν₂'))) := ⟨e₁.measurable, Measure.prodAssoc_prod⟩
  let pa := (MeasurableEquiv.prodAssoc : (B₁ × A₂) × B₂ ≃ᵐ B₁ × (A₂ × B₂))
  have hp2 : MeasurePreserving e₂ (ν₁.prod (ν₁'.prod (ν₂.prod ν₂')))
      (ν₁.prod ((ν₁'.prod ν₂).prod ν₂')) := (MeasurePreserving.id ν₁).prod
    ⟨pa.symm.measurable, by
      change (ν₁'.prod (ν₂.prod ν₂')).map pa.symm = _
      rw [← Measure.prodAssoc_prod (μ := ν₁') (ν := ν₂) (τ := ν₂'),
        Measure.map_map pa.symm.measurable pa.measurable]; simp [pa]⟩
  have hp3 : MeasurePreserving e₃ (ν₁.prod ((ν₁'.prod ν₂).prod ν₂'))
      (ν₁.prod ((ν₂.prod ν₁').prod ν₂')) := (MeasurePreserving.id ν₁).prod
    ((⟨measurable_swap, Measure.prod_swap⟩ :
      MeasurePreserving Prod.swap (ν₁'.prod ν₂) (ν₂.prod ν₁')).prod (.id ν₂'))
  have hp4 : MeasurePreserving e₄ (ν₁.prod ((ν₂.prod ν₁').prod ν₂'))
      (ν₁.prod (ν₂.prod (ν₁'.prod ν₂'))) := (MeasurePreserving.id ν₁).prod
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hp5 : MeasurePreserving e₅ (ν₁.prod (ν₂.prod (ν₁'.prod ν₂')))
      ((ν₁.prod ν₂).prod (ν₁'.prod ν₂')) := ⟨e₅.measurable, by
    rw [← Measure.prodAssoc_prod (μ := ν₁) (ν := ν₂) (τ := ν₁'.prod ν₂'),
      Measure.map_map e₅.measurable MeasurableEquiv.prodAssoc.measurable]; simp [e₅]⟩
  rw [show (e : (A₁ × B₁) × (A₂ × B₂) → (A₁ × A₂) × (B₁ × B₂)) = e₅ ∘ e₄ ∘ e₃ ∘ e₂ ∘ e₁ from
    funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ he _, (hp5.comp (hp4.comp (hp3.comp (hp2.comp hp1)))).map_eq]

private lemma mutualInfoRV_prodMap_eq_add {Ω₁ Ω₂ α₁ α₂ γ₁ γ₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Z₁ : Ω₁ → α₁} {W₁ : Ω₁ → γ₁} {Z₂ : Ω₂ → α₂} {W₂ : Ω₂ → γ₂}
    (hZ₁ : Measurable Z₁) (hW₁ : Measurable W₁) (hZ₂ : Measurable Z₂) (hW₂ : Measurable W₂) :
    mutualInfoRV (Prod.map Z₁ Z₂) (Prod.map W₁ W₂) (P₁.prod P₂) =
      mutualInfoRV Z₁ W₁ P₁ + mutualInfoRV Z₂ W₂ P₂ := by
  let μ₁ := P₁.map (fun ω₁ ↦ (Z₁ ω₁, W₁ ω₁)); let μ₂ := P₂.map (fun ω₂ ↦ (Z₂ ω₂, W₂ ω₂))
  let e : (α₁ × γ₁) × (α₂ × γ₂) ≃ᵐ (α₁ × α₂) × (γ₁ × γ₂) :=
    ⟨⟨fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)), fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩,
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)),
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))⟩
  have hmap_joint : (P₁.prod P₂).map (fun ω ↦ (Prod.map Z₁ Z₂ ω, Prod.map W₁ W₂ ω)) =
      (μ₁.prod μ₂).map e := by
    rw [← (Measure.map_prod_map P₁ P₂ (hZ₁.prodMk hW₁) (hZ₂.prodMk hW₂)).symm,
      Measure.map_map e.measurable ((hZ₁.prodMk hW₁).prodMap (hZ₂.prodMk hW₂))]; rfl
  have hfst : ((μ₁.prod μ₂).map e).fst = μ₁.fst.prod μ₂.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
      show Prod.fst ∘ (e : (α₁ × γ₁) × (α₂ × γ₂) → (α₁ × α₂) × (γ₁ × γ₂)) =
        Prod.map Prod.fst Prod.fst from rfl,
      ← Measure.map_prod_map μ₁ μ₂ measurable_fst measurable_fst]; rfl
  have hsnd : ((μ₁.prod μ₂).map e).snd = μ₁.snd.prod μ₂.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
      show Prod.snd ∘ (e : (α₁ × γ₁) × (α₂ × γ₂) → (α₁ × α₂) × (γ₁ × γ₂)) =
        Prod.map Prod.snd Prod.snd from rfl,
      ← Measure.map_prod_map μ₁ μ₂ measurable_snd measurable_snd]; rfl
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfoRV_def]
  change mutualInfo ((P₁.prod P₂).map (fun ω ↦ (Prod.map Z₁ Z₂ ω, Prod.map W₁ W₂ ω))) =
    mutualInfo μ₁ + mutualInfo μ₂
  rw [hmap_joint, mutualInfo_def, mutualInfo_def, mutualInfo_def, hfst, hsnd,
    ← prod_prod_map_prodProdProdComm μ₁.fst μ₁.snd μ₂.fst μ₂.snd e (fun _ ↦ rfl),
    klDiv_map_left_inv (μ₁.prod μ₂) ((μ₁.fst.prod μ₁.snd).prod (μ₂.fst.prod μ₂.snd))
      e.measurable e.symm.measurable (funext fun _ ↦ e.symm_apply_apply _),
    TauCeti.klDiv_prod_prod]

/-- **Binary product subadditivity** for Wyner's common information. -/
theorem wynerCommonInfo_prod_le_add {α₁ β₁ α₂ β₂ : Type}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (π₁ : Measure (α₁ × β₁)) (π₂ : Measure (α₂ × β₂)) :
    wynerCommonInfo ((π₁.prod π₂).map fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ≤
      wynerCommonInfo π₁ + wynerCommonInfo π₂ := by
  let π₁₂ := (π₁.prod π₂).map fun p : (α₁ × β₁) × (α₂ × β₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  rw [add_comm, ← tsub_le_iff_right]
  refine le_wynerCommonInfo π₂ fun Ω₂ _ _ P₂ γ₂ _ _ X₂ Y₂ W₂ hc₂ ↦ ?_
  rw [tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
  refine le_wynerCommonInfo π₁ fun Ω₁ _ _ P₁ γ₁ _ _ X₁ Y₁ W₁ hc₁ ↦ ?_
  rw [tsub_le_iff_right, add_comm]; rcases hc₁ with ⟨_, hX₁, hY₁, hW₁, hlaw₁, hCI₁⟩
  rcases hc₂ with ⟨_, hX₂, hY₂, hW₂, hlaw₂, hCI₂⟩
  have hc₁₂ : IsCondIndepCoupling π₁₂ (P₁.prod P₂) (Prod.map X₁ X₂) (Prod.map Y₁ Y₂)
      (Prod.map W₁ W₂) := by
    refine ⟨inferInstance, hX₁.prodMap hX₂, hY₁.prodMap hY₂, hW₁.prodMap hW₂,
      ⟨((hX₁.prodMap hX₂).prodMk (hY₁.prodMap hY₂)).aemeasurable, ?_⟩,
      condIndepFun_prodMap_of_condIndepFun hX₁ hY₁ hW₁ hX₂ hY₂ hW₂ hCI₁ hCI₂⟩
    have h12 : (P₁.prod P₂).map (Prod.map (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁))
        (fun ω₂ ↦ (X₂ ω₂, Y₂ ω₂))) = π₁.prod π₂ := by
      rw [← Measure.map_prod_map P₁ P₂ (hX₁.prodMk hY₁) (hX₂.prodMk hY₂), hlaw₁.map_eq,
        hlaw₂.map_eq]
    change (P₁.prod P₂).map ((fun p : (α₁ × β₁) × (α₂ × β₂) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
      Prod.map (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) (fun ω₂ ↦ (X₂ ω₂, Y₂ ω₂))) = π₁₂
    rw [← Measure.map_map (by fun_prop) ((hX₁.prodMk hY₁).prodMap (hX₂.prodMk hY₂)), h12]
  calc wynerCommonInfo π₁₂
      ≤ mutualInfoRV (fun ω ↦ (Prod.map X₁ X₂ ω, Prod.map Y₁ Y₂ ω)) (Prod.map W₁ W₂)
          (P₁.prod P₂) := wynerCommonInfo_le_of_isCondIndepCoupling π₁₂ hc₁₂
    _ ≤ mutualInfoRV (Prod.map (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) (fun ω₂ ↦ (X₂ ω₂, Y₂ ω₂)))
          (Prod.map W₁ W₂) (P₁.prod P₂) :=
        mutualInfoRV_comp_le (f := fun p : (α₁ × β₁) × (α₂ × β₂) ↦
            ((p.1.1, p.2.1), (p.1.2, p.2.2))) (g := id)
          ((hX₁.prodMk hY₁).prodMap (hX₂.prodMk hY₂)).aemeasurable
          (hW₁.prodMap hW₂).aemeasurable (by fun_prop) measurable_id
    _ = mutualInfoRV (fun ω₂ ↦ (X₂ ω₂, Y₂ ω₂)) W₂ P₂ +
          mutualInfoRV (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) W₁ P₁ := by
        rw [add_comm]; exact mutualInfoRV_prodMap_eq_add (hX₁.prodMk hY₁) hW₁ (hX₂.prodMk hY₂) hW₂

private lemma wynerCommonInfo_pi_fin_le_sum :
    ∀ (n : ℕ) {α β : Fin n → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
      (ρ : ∀ i : Fin n, Measure (α i × β i)) [∀ i, IsProbabilityMeasure (ρ i)],
      wynerCommonInfo ((Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ≤
        ∑ i : Fin n, wynerCommonInfo (ρ i)
  | 0, α, β, _, _, ρ, _ => by
    let μ := (Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
    have : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
    have heq : μ = Measure.dirac ((fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i) :
        (∀ i : Fin 0, α i) × (∀ i : Fin 0, β i)) := by
      ext s _; rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simp
      · rw [show s = univ by ext q; simp [Subsingleton.elim q p, hp], measure_univ, measure_univ]
    rw [show wynerCommonInfo ((Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
        wynerCommonInfo μ from rfl, heq, wynerCommonInfo_dirac, Finset.univ_eq_empty,
      Finset.sum_empty]
  | n + 1, α, β, _, _, ρ, hρ => by
    let eα := MeasurableEquiv.piFinSuccAbove α 0; let eβ := MeasurableEquiv.piFinSuccAbove β 0
    let e := MeasurableEquiv.piFinSuccAbove (fun i ↦ α i × β i) 0
    let ρ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j) × β (Fin.succAbove 0 j)) :=
      fun j ↦ ρ (Fin.succAbove 0 j)
    let g_tail : (∀ j : Fin n, α (Fin.succAbove 0 j) × β (Fin.succAbove 0 j)) →
        (∀ j : Fin n, α (Fin.succAbove 0 j)) × (∀ j : Fin n, β (Fin.succAbove 0 j)) :=
      fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
    have hg_tail : Measurable g_tail :=
      (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
    have hmap_equiv :
        ((Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)).map (Prod.map eα eβ) =
        ((ρ 0).prod ((Measure.pi ρ').map g_tail)).map
          fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by
      rw [Measure.map_map (eα.measurable.prodMap eβ.measurable) (by fun_prop),
        ← Measure.map_id (μ := ρ 0), Measure.map_prod_map (ρ 0) (Measure.pi ρ') measurable_id
          hg_tail, ← (measurePreserving_piFinSuccAbove ρ 0).map_eq,
        Measure.map_map (by fun_prop) e.measurable,
        Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [← wynerCommonInfo_map_equiv _ eα eβ, hmap_equiv]
    refine (wynerCommonInfo_prod_le_add (ρ 0) ((Measure.pi ρ').map g_tail)).trans ?_
    rw [Fin.sum_univ_succAbove _ 0]; gcongr; exact wynerCommonInfo_pi_fin_le_sum n ρ'

/-- **Finite product subadditivity** for Wyner's common information: for independent pairs
`ρ i` indexed by a finite type `ι`, `wynerCommonInfo` of the joint tuple law is at most
`∑ i : ι, wynerCommonInfo (ρ i)`. -/
theorem wynerCommonInfo_pi_le_sum {ι : Type} [Fintype ι] {α β : ι → Type}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (ρ : ∀ i : ι, Measure (α i × β i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    wynerCommonInfo ((Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ≤
      ∑ i : ι, wynerCommonInfo (ρ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eα := MeasurableEquiv.piCongrLeft α e; let eβ := MeasurableEquiv.piCongrLeft β e
  let eAll := MeasurableEquiv.piCongrLeft (fun i ↦ α i × β i) e
  let ρ' : ∀ k : Fin (Fintype.card ι), Measure (α (e k) × β (e k)) := fun k ↦ ρ (e k)
  have hmap : ((Measure.pi ρ').map fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)).map
      (Prod.map eα eβ) = (Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2) := by
    rw [Measure.map_map (eα.measurable.prodMap eβ.measurable) (by fun_prop),
      ← Measure.pi_map_piCongrLeft e ρ, Measure.map_map (by fun_prop) eAll.measurable]
    congr 1; funext f; ext1
    · funext i; rw [← e.apply_symm_apply i]
      simp only [Function.comp_apply, Prod.map_fst, eα, eAll,
        MeasurableEquiv.piCongrLeft_apply_apply]
    · funext i; rw [← e.apply_symm_apply i]
      simp only [Function.comp_apply, Prod.map_snd, eβ, eAll,
        MeasurableEquiv.piCongrLeft_apply_apply]
  rw [← hmap, wynerCommonInfo_map_equiv]
  exact (wynerCommonInfo_pi_fin_le_sum (Fintype.card ι) ρ').trans_eq
    (e.sum_comp fun i ↦ wynerCommonInfo (ρ i))

end ProductSubadditivity

section ConditioningBounds

/-- The conditional joint distribution of `(X, Y)` given `Z = z` for a measure `π` on
`(α × β) × γ`, defined by conditioning `π` on `Prod.snd ⁻¹' {z}` and projecting onto `α × β`. -/
noncomputable def condJoint {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (π : Measure ((α × β) × γ)) (z : γ) : Measure (α × β) :=
  (π[| Prod.snd ⁻¹' {z}]).map Prod.fst

/-- Definitional unfolding of `condJoint`. -/
theorem condJoint_def {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (π : Measure ((α × β) × γ)) (z : γ) :
    condJoint π z = (π[| Prod.snd ⁻¹' {z}]).map Prod.fst := by rfl

/-- Conditional joint distribution of the zero measure vanishes. -/
@[simp]
theorem condJoint_zero {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (z : γ) : condJoint (0 : Measure ((α × β) × γ)) z = 0 := by
  simp [condJoint_def, ProbabilityTheory.cond]

private lemma measurable_boolIte {Ω₀ Ω₁ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [MeasurableSpace E] {F₀ : Ω₀ → E} {F₁ : Ω₁ → E} (hF₀ : Measurable F₀) (hF₁ : Measurable F₁) :
    Measurable fun ω : Bool × (Ω₀ × Ω₁) ↦ if ω.1 then F₁ ω.2.2 else F₀ ω.2.1 :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    (hF₁.comp (measurable_snd.comp measurable_snd)) (hF₀.comp (measurable_fst.comp measurable_snd))

private lemma measurable_boolLatent {Ω₀ Ω₁ γ₀ γ₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [MeasurableSpace γ₀] [MeasurableSpace γ₁] {W₀ : Ω₀ → γ₀} {W₁ : Ω₁ → γ₁}
    (hW₀ : Measurable W₀) (hW₁ : Measurable W₁) (c₀ : γ₀) (c₁ : γ₁) :
    Measurable fun ω : Bool × (Ω₀ × Ω₁) ↦
      if ω.1 then (true, c₀, W₁ ω.2.2) else (false, W₀ ω.2.1, c₁) :=
  measurable_boolIte (measurable_const.prodMk (hW₀.prodMk measurable_const))
    (measurable_const.prodMk (measurable_const.prodMk hW₁))

private lemma prod_bool_map_ite_snd {Ω₀ Ω₁ E : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [MeasurableSpace E] {q : Measure Bool}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    (F₀ : Ω₀ → E) (F₁ : Ω₁ → E) (hF₀ : Measurable F₀) (hF₁ : Measurable F₁) :
    (q.prod (P₀.prod P₁)).map (fun ω : Bool × (Ω₀ × Ω₁) ↦ if ω.1 then F₁ ω.2.2 else F₀ ω.2.1) =
      q {false} • P₀.map F₀ + q {true} • P₁.map F₁ := by
  have hF := measurable_boolIte (Ω₀ := Ω₀) (Ω₁ := Ω₁) hF₀ hF₁
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), lintegral_fintype, Fintype.sum_bool,
    add_comm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show Prod.mk false ⁻¹' ((fun ω : Bool × (Ω₀ × Ω₁) ↦
        if ω.1 then F₁ ω.2.2 else F₀ ω.2.1) ⁻¹' s) = (F₀ ⁻¹' s) ×ˢ univ by ext ⟨_, _⟩; simp,
    show Prod.mk true ⁻¹' ((fun ω : Bool × (Ω₀ × Ω₁) ↦
        if ω.1 then F₁ ω.2.2 else F₀ ω.2.1) ⁻¹' s) = univ ×ˢ (F₁ ⁻¹' s) by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul,
    Measure.map_apply hF₀ hs, Measure.map_apply hF₁ hs, mul_comm _ (q {false}),
    mul_comm _ (q {true})]

private lemma boolMix_map_compProd {Ω₀ Ω₁ γ₀ γ₁ U : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace γ₀] [MeasurableSpace γ₁]
    [MeasurableSpace U] {q : Measure Bool} [IsProbabilityMeasure q]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {W₀ : Ω₀ → γ₀} {W₁ : Ω₁ → γ₁} (hW₀ : Measurable W₀) (hW₁ : Measurable W₁)
    (c₀ : γ₀) (c₁ : γ₁) (F₀ : Ω₀ → U) (F₁ : Ω₁ → U) (hF₀ : Measurable F₀) (hF₁ : Measurable F₁)
    (η₀ : Kernel γ₀ U) (η₁ : Kernel γ₁ U) [IsMarkovKernel η₀] [IsMarkovKernel η₁]
    (h0 : P₀.map (fun ω₀ ↦ (W₀ ω₀, F₀ ω₀)) = P₀.map W₀ ⊗ₘ η₀)
    (h1 : P₁.map (fun ω₁ ↦ (W₁ ω₁, F₁ ω₁)) = P₁.map W₁ ⊗ₘ η₁) :
    let P' : Measure (Bool × (Ω₀ × Ω₁)) := q.prod (P₀.prod P₁)
    let W' : Bool × (Ω₀ × Ω₁) → Bool × (γ₀ × γ₁) :=
      fun ω ↦ if ω.1 then (true, c₀, W₁ ω.2.2) else (false, W₀ ω.2.1, c₁)
    let sTrue : Set (Bool × (γ₀ × γ₁)) := {p | p.1 = true}
    have hsT : MeasurableSet sTrue := measurable_fst (measurableSet_singleton true)
    P'.map (fun ω ↦ (W' ω, if ω.1 then F₁ ω.2.2 else F₀ ω.2.1)) = P'.map W' ⊗ₘ
      Kernel.piecewise hsT (η₁.comap (fun p ↦ p.2.2) (by fun_prop))
        (η₀.comap (fun p ↦ p.2.1) (by fun_prop)) := by
  intro P' W' sTrue hsT
  have hW' : Measurable W' := measurable_boolLatent hW₀ hW₁ c₀ c₁
  have hF' := measurable_boolIte (Ω₀ := Ω₀) (Ω₁ := Ω₁) hF₀ hF₁
  have hPW : P'.map W' = q {false} • (P₀.map W₀).map (fun w₀ ↦ (false, w₀, c₁)) +
      q {true} • (P₁.map W₁).map (fun w₁ ↦ (true, c₀, w₁)) := by
    rw [show W' = fun ω : Bool × (Ω₀ × Ω₁) ↦
        if ω.1 then (true, c₀, W₁ ω.2.2) else (false, W₀ ω.2.1, c₁) from rfl,
      prod_bool_map_ite_snd (q := q) _ _ (measurable_const.prodMk (hW₀.prodMk measurable_const))
        (measurable_const.prodMk (measurable_const.prodMk hW₁)),
      Measure.map_map (by fun_prop) hW₀, Measure.map_map (by fun_prop) hW₁]; rfl
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  let s₀ := (fun w₀ ↦ (false, w₀, c₁)) ⁻¹' s; let s₁ := (fun w₁ ↦ (true, c₀, w₁)) ⁻¹' s
  have hs₀ : MeasurableSet s₀ := hs.preimage (by fun_prop)
  have hs₁ : MeasurableSet s₁ := hs.preimage (by fun_prop)
  have hpre0 : Prod.mk false ⁻¹' ((fun ω ↦ (W' ω, if ω.1 then F₁ ω.2.2 else F₀ ω.2.1)) ⁻¹'
      (s ×ˢ t)) = ((fun ω₀ ↦ (W₀ ω₀, F₀ ω₀)) ⁻¹' (s₀ ×ˢ t)) ×ˢ univ := by ext ⟨_, _⟩; simp [W', s₀]
  have hpre1 : Prod.mk true ⁻¹' ((fun ω ↦ (W' ω, if ω.1 then F₁ ω.2.2 else F₀ ω.2.1)) ⁻¹'
      (s ×ˢ t)) = univ ×ˢ ((fun ω₁ ↦ (W₁ ω₁, F₁ ω₁)) ⁻¹' (s₁ ×ˢ t)) := by ext ⟨_, _⟩; simp [W', s₁]
  rw [Measure.map_apply (hW'.prodMk hF') (hs.prod ht),
    Measure.prod_apply ((hW'.prodMk hF') (hs.prod ht)), lintegral_fintype, Fintype.sum_bool,
    add_comm, hpre0, hpre1, Measure.prod_prod, Measure.prod_prod,
    show P₁ univ = 1 from measure_univ, show P₀ univ = 1 from measure_univ, mul_one, one_mul,
    ← Measure.map_apply (hW₀.prodMk hF₀) (hs₀.prod ht),
    ← Measure.map_apply (hW₁.prodMk hF₁) (hs₁.prod ht), h0, h1,
    Measure.compProd_apply_prod hs₀ ht, Measure.compProd_apply_prod hs₁ ht,
    Measure.compProd_apply_prod hs ht, hPW, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    setLIntegral_map hs (Kernel.measurable_coe _ ht) (by fun_prop),
    setLIntegral_map hs (Kernel.measurable_coe _ ht) (by fun_prop), smul_eq_mul, smul_eq_mul,
    mul_comm _ (q {false}), mul_comm _ (q {true})]
  congr 2

private lemma condIndepFun_boolMix {α β Ω₀ Ω₁ γ₀ γ₁ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀]
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace γ₀] [MeasurableSpace γ₁]
    {q : Measure Bool} [IsProbabilityMeasure q]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {X₀ : Ω₀ → α} {Y₀ : Ω₀ → β} {W₀ : Ω₀ → γ₀} {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {W₁ : Ω₁ → γ₁}
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (hW₀ : Measurable W₀)
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hW₁ : Measurable W₁)
    (hCI₀ : X₀ ⟂ᵢ[W₀, hW₀; P₀] Y₀) (hCI₁ : X₁ ⟂ᵢ[W₁, hW₁; P₁] Y₁) (c₀ : γ₀) (c₁ : γ₁) :
    let P' : Measure (Bool × (Ω₀ × Ω₁)) := q.prod (P₀.prod P₁)
    let X' : Bool × (Ω₀ × Ω₁) → α := fun ω ↦ if ω.1 then X₁ ω.2.2 else X₀ ω.2.1
    let Y' : Bool × (Ω₀ × Ω₁) → β := fun ω ↦ if ω.1 then Y₁ ω.2.2 else Y₀ ω.2.1
    let W' : Bool × (Ω₀ × Ω₁) → Bool × (γ₀ × γ₁) :=
      fun ω ↦ if ω.1 then (true, c₀, W₁ ω.2.2) else (false, W₀ ω.2.1, c₁)
    have hW' : Measurable W' := measurable_boolLatent hW₀ hW₁ c₀ c₁
    X' ⟂ᵢ[W', hW'; P'] Y' := by
  intro P' X' Y' W' hW'
  have : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  have : Nonempty α := ⟨X₀ (Classical.arbitrary Ω₀)⟩
  have : Nonempty β := ⟨Y₀ (Classical.arbitrary Ω₀)⟩
  have hX' : Measurable X' := measurable_boolIte hX₀ hX₁
  have hY' : Measurable Y' := measurable_boolIte hY₀ hY₁
  let sTrue : Set (Bool × (γ₀ × γ₁)) := {p | p.1 = true}
  have hsT : MeasurableSet sTrue := measurable_fst (measurableSet_singleton true)
  let κX := Kernel.piecewise hsT ((condDistrib X₁ W₁ P₁).comap (fun p ↦ p.2.2) (by fun_prop))
    ((condDistrib X₀ W₀ P₀).comap (fun p ↦ p.2.1) (by fun_prop))
  let κY := Kernel.piecewise hsT ((condDistrib Y₁ W₁ P₁).comap (fun p ↦ p.2.2) (by fun_prop))
    ((condDistrib Y₀ W₀ P₀).comap (fun p ↦ p.2.1) (by fun_prop))
  have hmkX : IsMarkovKernel κX := Kernel.IsMarkovKernel.piecewise
  have hmkY : IsMarkovKernel κY := Kernel.IsMarkovKernel.piecewise
  have hPX := boolMix_map_compProd (q := q) (P₀ := P₀) (P₁ := P₁) hW₀ hW₁ c₀ c₁ X₀ X₁ hX₀ hX₁
    (condDistrib X₀ W₀ P₀) (condDistrib X₁ W₁ P₁)
    (compProd_map_condDistrib hW₀.aemeasurable hX₀.aemeasurable).symm
    (compProd_map_condDistrib hW₁.aemeasurable hX₁.aemeasurable).symm
  have hPY := boolMix_map_compProd (q := q) (P₀ := P₀) (P₁ := P₁) hW₀ hW₁ c₀ c₁ Y₀ Y₁ hY₀ hY₁
    (condDistrib Y₀ W₀ P₀) (condDistrib Y₁ W₁ P₁)
    (compProd_map_condDistrib hW₀.aemeasurable hY₀.aemeasurable).symm
    (compProd_map_condDistrib hW₁.aemeasurable hY₁.aemeasurable).symm
  have hPXY0 : P₀.map (fun ω₀ ↦ (W₀ ω₀, (X₀ ω₀, Y₀ ω₀))) =
      P₀.map W₀ ⊗ₘ (condDistrib X₀ W₀ P₀ ×ₖ condDistrib Y₀ W₀ P₀) := by
    rw [Measure.compProd_eq_comp_prod]
    exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX₀ hY₀ hW₀).mp hCI₀
  have hPXY1 : P₁.map (fun ω₁ ↦ (W₁ ω₁, (X₁ ω₁, Y₁ ω₁))) =
      P₁.map W₁ ⊗ₘ (condDistrib X₁ W₁ P₁ ×ₖ condDistrib Y₁ W₁ P₁) := by
    rw [Measure.compProd_eq_comp_prod]
    exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX₁ hY₁ hW₁).mp hCI₁
  have hPXY := boolMix_map_compProd (q := q) (P₀ := P₀) (P₁ := P₁) hW₀ hW₁ c₀ c₁
    (fun ω₀ ↦ (X₀ ω₀, Y₀ ω₀)) (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) (hX₀.prodMk hY₀) (hX₁.prodMk hY₁)
    (condDistrib X₀ W₀ P₀ ×ₖ condDistrib Y₀ W₀ P₀)
    (condDistrib X₁ W₁ P₁ ×ₖ condDistrib Y₁ W₁ P₁) hPXY0 hPXY1
  have hpiece : Kernel.piecewise hsT
      ((condDistrib X₁ W₁ P₁ ×ₖ condDistrib Y₁ W₁ P₁).comap (fun p ↦ p.2.2) (by fun_prop))
      ((condDistrib X₀ W₀ P₀ ×ₖ condDistrib Y₀ W₀ P₀).comap (fun p ↦ p.2.1) (by fun_prop)) =
      κX ×ₖ κY := by
    ext p : 1; rw [Kernel.piecewise_apply]; by_cases hp : p ∈ sTrue <;>
      simp only [hp, ↓reduceIte, Kernel.comap_apply, Kernel.prod_apply, κX, κY,
        Kernel.piecewise_apply]
  have heq_map : (fun ω : Bool × (Ω₀ × Ω₁) ↦ (W' ω, X' ω, Y' ω)) =
      fun ω ↦ (W' ω, if ω.1 then (X₁ ω.2.2, Y₁ ω.2.2) else (X₀ ω.2.1, Y₀ ω.2.1)) :=
    funext fun ω ↦ by cases hb : ω.1 <;> simp [X', Y', hb]
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX' hY' hW',
    ← Measure.compProd_eq_comp_prod, heq_map, hPXY, hpiece]
  refine Measure.compProd_congr ?_
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hW'.aemeasurable hX'.aemeasurable
      (κ := κX) hPX, condDistrib_ae_eq_of_measure_eq_compProd hW'.aemeasurable hY'.aemeasurable
      (κ := κY) hPY] with w hwX hwY
  rw [Kernel.prod_apply, Kernel.prod_apply, hwX, hwY]

private lemma le_mul_wynerCommonInfo_add {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {π : Measure (α × β)} {p B A : ℝ≥0∞} (hp0 : p ≠ 0) (hp_lt : p ≠ ⊤)
    (h : ∀ (Ω' γ' : Type) [MeasurableSpace Ω'] [StandardBorelSpace Ω']
      [MeasurableSpace γ'] [StandardBorelSpace γ']
      (P' : Measure Ω') [IsProbabilityMeasure P'] (X' : Ω' → α) (Y' : Ω' → β) (W' : Ω' → γ'),
      IsCondIndepCoupling π P' X' Y' W' →
      A ≤ p * mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W' P' + B) : A ≤ p * wynerCommonInfo π + B := by
  rw [← tsub_le_iff_right]
  have hdiv : (A - B) / p ≤ wynerCommonInfo π := by
    refine le_wynerCommonInfo π fun Ω' _ _ P' γ' _ _ X' Y' W' hc ↦ ?_
    have : IsProbabilityMeasure P' := hc.1
    rw [ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl hp_lt), mul_comm (mutualInfoRV _ _ _) p,
      tsub_le_iff_right]; exact h Ω' γ' P' X' Y' W' hc
  rw [ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl hp_lt), mul_comm (wynerCommonInfo π) p] at hdiv
  exact hdiv

private lemma wynerCommonInfo_boolMix_couple_le {α β : Type}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (π : Measure ((α × β) × Bool)) [IsProbabilityMeasure π]
    (hmix : π.snd {false} • condJoint π false + π.snd {true} • condJoint π true = π.fst)
    {Ω₀ γ₀ Ω₁ γ₁ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀]
    [MeasurableSpace γ₀] [StandardBorelSpace γ₀] [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
    [MeasurableSpace γ₁] [StandardBorelSpace γ₁]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (X₀ : Ω₀ → α) (Y₀ : Ω₀ → β) (W₀ : Ω₀ → γ₀)
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (X₁ : Ω₁ → α) (Y₁ : Ω₁ → β) (W₁ : Ω₁ → γ₁)
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀) (hW₀ : Measurable W₀)
    (hCI₀ : X₀ ⟂ᵢ[W₀, hW₀; P₀] Y₀)
    (hlaw₀ : π.snd {false} ≠ 0 → HasLaw (fun ω₀ ↦ (X₀ ω₀, Y₀ ω₀)) (condJoint π false) P₀)
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hW₁ : Measurable W₁)
    (hCI₁ : X₁ ⟂ᵢ[W₁, hW₁; P₁] Y₁)
    (hlaw₁ : π.snd {true} ≠ 0 → HasLaw (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) (condJoint π true) P₁) :
    wynerCommonInfo π.fst ≤
      π.snd {false} * mutualInfoRV (fun ω₀ ↦ (X₀ ω₀, Y₀ ω₀)) W₀ P₀ +
      π.snd {true} * mutualInfoRV (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) W₁ P₁ + shannonEntropy π.snd := by
  let q := π.snd; let p₀ := q {false}; let p₁ := q {true}
  let a₀ : ℝ≥0 := p₀.toNNReal; let a₁ : ℝ≥0 := p₁.toNNReal
  have ha₀ : (a₀ : ℝ≥0∞) = p₀ := ENNReal.coe_toNNReal (measure_ne_top q _)
  have ha₁ : (a₁ : ℝ≥0∞) = p₁ := ENNReal.coe_toNNReal (measure_ne_top q _)
  have hp_sum : p₀ + p₁ = 1 := by
    have hu : (univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    rw [← measure_univ (μ := q), hu, measure_union (by simp) (measurableSet_singleton true)]
  have hab : a₀ + a₁ = 1 := ENNReal.coe_inj.mp (by rw [ENNReal.coe_add, ha₀, ha₁]; exact hp_sum)
  have : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  have : Nonempty Ω₁ := nonempty_of_isProbabilityMeasure P₁
  let c₀ := W₀ (Classical.arbitrary Ω₀); let c₁ := W₁ (Classical.arbitrary Ω₁)
  let P' : Measure (Bool × (Ω₀ × Ω₁)) := q.prod (P₀.prod P₁)
  let X' : Bool × (Ω₀ × Ω₁) → α := fun ω ↦ if ω.1 then X₁ ω.2.2 else X₀ ω.2.1
  let Y' : Bool × (Ω₀ × Ω₁) → β := fun ω ↦ if ω.1 then Y₁ ω.2.2 else Y₀ ω.2.1
  let W' : Bool × (Ω₀ × Ω₁) → Bool × (γ₀ × γ₁) :=
    fun ω ↦ if ω.1 then (true, c₀, W₁ ω.2.2) else (false, W₀ ω.2.1, c₁)
  have hX' : Measurable X' := measurable_boolIte hX₀ hX₁
  have hY' : Measurable Y' := measurable_boolIte hY₀ hY₁
  have hW' : Measurable W' := measurable_boolLatent hW₀ hW₁ c₀ c₁
  let Z₀ : Ω₀ → α × β := fun ω₀ ↦ (X₀ ω₀, Y₀ ω₀); let Z₁ : Ω₁ → α × β := fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)
  let Z' : Bool × (Ω₀ × Ω₁) → α × β := fun ω ↦ (X' ω, Y' ω)
  let μ₀ := P₀.map fun ω₀ ↦ (Z₀ ω₀, W₀ ω₀); let μ₁ := P₁.map fun ω₁ ↦ (Z₁ ω₁, W₁ ω₁)
  let M : Measure ((α × β) × (Bool × (γ₀ × γ₁))) := P'.map fun ω ↦ (Z' ω, W' ω)
  have hP'_map_fst : P'.map Z' = p₀ • P₀.map Z₀ + p₁ • P₁.map Z₁ := by
    rw [show Z' = fun ω : Bool × (Ω₀ × Ω₁) ↦ if ω.1 then Z₁ ω.2.2 else Z₀ ω.2.1 from
      funext fun ω ↦ by cases hb : ω.1 <;> simp [Z', X', Y', Z₀, Z₁, hb]]
    exact prod_bool_map_ite_snd (q := q) Z₀ Z₁ (hX₀.prodMk hY₀) (hX₁.prodMk hY₁)
  have hlaw_Z' : P'.map Z' = π.fst := by
    rw [hP'_map_fst, ← hmix]
    have h0 : p₀ • P₀.map Z₀ = p₀ • condJoint π false := by
      by_cases hp : p₀ = 0
      · simp [hp]
      · rw [(hlaw₀ hp).map_eq]
    have h1 : p₁ • P₁.map Z₁ = p₁ • condJoint π true := by
      by_cases hp : p₁ = 0
      · simp [hp]
      · rw [(hlaw₁ hp).map_eq]
    rw [h0, h1]
  have hcoupling : IsCondIndepCoupling π.fst P' X' Y' W' :=
    ⟨inferInstance, hX', hY', hW', ⟨(hX'.prodMk hY').aemeasurable, hlaw_Z'⟩,
      condIndepFun_boolMix hX₀ hY₀ hW₀ hX₁ hY₁ hW₁ hCI₀ hCI₁ c₀ c₁⟩
  let g₀ : (α × β) × γ₀ → (α × β) × (Bool × (γ₀ × γ₁)) := Prod.map id (fun w₀ ↦ (false, w₀, c₁))
  let g₁ : (α × β) × γ₁ → (α × β) × (Bool × (γ₀ × γ₁)) := Prod.map id (fun w₁ ↦ (true, c₀, w₁))
  have hM_mix : M = a₀ • (μ₀.map g₀) + a₁ • (μ₁.map g₁) := by
    let F₀ : Ω₀ → (α × β) × (Bool × (γ₀ × γ₁)) := fun ω₀ ↦ g₀ (Z₀ ω₀, W₀ ω₀)
    let F₁ : Ω₁ → (α × β) × (Bool × (γ₀ × γ₁)) := fun ω₁ ↦ g₁ (Z₁ ω₁, W₁ ω₁)
    have hF₀ : Measurable F₀ := (by fun_prop : Measurable g₀).comp ((hX₀.prodMk hY₀).prodMk hW₀)
    have hF₁ : Measurable F₁ := (by fun_prop : Measurable g₁).comp ((hX₁.prodMk hY₁).prodMk hW₁)
    have heq : (fun ω : Bool × (Ω₀ × Ω₁) ↦ (Z' ω, W' ω)) =
        fun ω ↦ if ω.1 then F₁ ω.2.2 else F₀ ω.2.1 := funext fun ⟨b, _, _⟩ ↦ by cases b <;> rfl
    have hm0 : P₀.map F₀ = μ₀.map g₀ :=
      (Measure.map_map (by fun_prop : Measurable g₀) ((hX₀.prodMk hY₀).prodMk hW₀)).symm
    have hm1 : P₁.map F₁ = μ₁.map g₁ :=
      (Measure.map_map (by fun_prop : Measurable g₁) ((hX₁.prodMk hY₁).prodMk hW₁)).symm
    change P'.map (fun ω ↦ (Z' ω, W' ω)) = _
    rw [heq, prod_bool_map_ite_snd (q := q) F₀ F₁ hF₀ hF₁, hm0, hm1,
      show q {false} = (a₀ : ℝ≥0∞) from ha₀.symm, show q {true} = (a₁ : ℝ≥0∞) from ha₁.symm]; rfl
  have hMsnd : M.snd = p₀ • (μ₀.snd.map fun w₀ ↦ (false, w₀, c₁)) +
      p₁ • (μ₁.snd.map fun w₁ ↦ (true, c₀, w₁)) := by
    have heq_snd : M.snd = P'.map (fun ω ↦ if ω.1 then (true, c₀, W₁ ω.2.2) else
        (false, W₀ ω.2.1, c₁)) := by
      rw [Measure.snd, Measure.map_map measurable_snd ((hX'.prodMk hY').prodMk hW')]; rfl
    rw [heq_snd, prod_bool_map_ite_snd (q := q) (fun ω₀ ↦ (false, W₀ ω₀, c₁))
        (fun ω₁ ↦ (true, c₀, W₁ ω₁)) (measurable_const.prodMk (hW₀.prodMk measurable_const))
        (measurable_const.prodMk (measurable_const.prodMk hW₁)),
      Measure.snd, Measure.snd, Measure.map_map (by fun_prop) measurable_snd,
      Measure.map_map (by fun_prop) measurable_snd,
      Measure.map_map (by fun_prop) ((hX₀.prodMk hY₀).prodMk hW₀),
      Measure.map_map (by fun_prop) ((hX₁.prodMk hY₁).prodMk hW₁)]; rfl
  have hMprod : M.fst.prod M.snd =
      a₀ • ((M.fst.prod μ₀.snd).map g₀) + a₁ • ((M.fst.prod μ₁.snd).map g₁) := by
    have hg0_m : (M.fst.prod μ₀.snd).map g₀ =
        M.fst.prod (μ₀.snd.map fun w₀ ↦ (false, w₀, c₁)) := by
      rw [show g₀ = Prod.map id (fun w₀ ↦ (false, w₀, c₁)) from rfl,
        ← Measure.map_prod_map M.fst μ₀.snd measurable_id (by fun_prop), Measure.map_id]
    have hg1_m : (M.fst.prod μ₁.snd).map g₁ =
        M.fst.prod (μ₁.snd.map fun w₁ ↦ (true, c₀, w₁)) := by
      rw [show g₁ = Prod.map id (fun w₁ ↦ (true, c₀, w₁)) from rfl,
        ← Measure.map_prod_map M.fst μ₁.snd measurable_id (by fun_prop), Measure.map_id]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    simp only [hg0_m, hg1_m, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.prod_prod, hMsnd, ha₀, ha₁]; ring
  have hmi_le : mutualInfo M ≤
      p₀ * klDiv μ₀ (M.fst.prod μ₀.snd) + p₁ * klDiv μ₁ (M.fst.prod μ₁.snd) := by
    rw [mutualInfo_def]; nth_rw 1 [hM_mix]; nth_rw 1 [hMprod]
    refine (klDiv_smul_add_smul_le_add hab).trans_eq ?_
    rw [ha₀, ha₁, klDiv_map_left_inv μ₀ (M.fst.prod μ₀.snd) (by fun_prop)
        (measurable_id.prodMap (measurable_fst.comp measurable_snd)) rfl,
      klDiv_map_left_inv μ₁ (M.fst.prod μ₁.snd) (by fun_prop)
        (measurable_id.prodMap (measurable_snd.comp measurable_snd)) rfl]
  have hM_fst : M.fst = P'.map Z' := Measure.fst_map_prodMk (hX'.prodMk hY') hW'
  have hjs : p₀ * klDiv μ₀.fst M.fst + p₁ * klDiv μ₁.fst M.fst ≤ shannonEntropy q := by
    let σB : Measure (Bool × (α × β)) := q ⊗ₘ Kernel.boolKernel μ₀.fst μ₁.fst
    have hσB_fst : σB.fst = q := Measure.fst_compProd q (Kernel.boolKernel μ₀.fst μ₁.fst)
    have hσB_snd : σB.snd = M.fst := by
      rw [Measure.snd_compProd, ProbabilityTheory.boolKernel_comp_measure, hM_fst, hP'_map_fst,
        Measure.fst_map_prodMk (hX₀.prodMk hY₀) hW₀, Measure.fst_map_prodMk (hX₁.prodMk hY₁) hW₁,
        add_comm]
    have hmi_σB : mutualInfo σB = p₀ * klDiv μ₀.fst M.fst + p₁ * klDiv μ₁.fst M.fst := by
      rw [mutualInfo_def, hσB_fst, hσB_snd, ← Measure.compProd_const (μ := q) (ν := M.fst),
        TauCeti.klDiv_compProd_eq_add_lintegral, klDiv_self, zero_add, lintegral_fintype,
        Fintype.sum_bool, add_comm]; simp [p₀, p₁, mul_comm]
    rw [← hmi_σB]
    calc mutualInfo σB
        = mutualInfoRV Prod.snd Prod.fst σB := by rw [mutualInfoRV_def, ← mutualInfo_swap σB]; rfl
      _ ≤ mutualInfoRV id Prod.fst σB := mutualInfoRV_comp_le measurable_id.aemeasurable
          measurable_fst.aemeasurable measurable_snd measurable_id
      _ = shannonEntropy q := by
          rw [← hσB_fst]; refine mutualInfoRV_id_fst_eq_shannonEntropy σB ?_
          rw [hσB_fst, tsum_fintype, Fintype.sum_bool, add_comm]; exact hp_sum
  calc wynerCommonInfo π.fst
      ≤ mutualInfoRV Z' W' P' := wynerCommonInfo_le_of_isCondIndepCoupling π.fst hcoupling
    _ = mutualInfo M := by rw [mutualInfoRV_def]
    _ ≤ p₀ * klDiv μ₀ (M.fst.prod μ₀.snd) + p₁ * klDiv μ₁ (M.fst.prod μ₁.snd) := hmi_le
    _ = p₀ * mutualInfo μ₀ + p₁ * mutualInfo μ₁ +
          (p₀ * klDiv μ₀.fst M.fst + p₁ * klDiv μ₁.fst M.fst) := by
        rw [klDiv_prod_snd_eq_mutualInfo_add, klDiv_prod_snd_eq_mutualInfo_add]
        simp only [mul_add]; abel
    _ ≤ p₀ * mutualInfoRV Z₀ W₀ P₀ + p₁ * mutualInfoRV Z₁ W₁ P₁ + shannonEntropy q := by
        rw [mutualInfoRV_def, mutualInfoRV_def]; gcongr

/-- **Binary-mixture conditioning bound** for Wyner's common information. -/
theorem wynerCommonInfo_le_cond_add_shannonEntropy {α β : Type}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (π : Measure ((α × β) × Bool)) [IsProbabilityMeasure π] :
    wynerCommonInfo π.fst ≤
      (∑ b : Bool, π.snd {b} * wynerCommonInfo (condJoint π b)) + shannonEntropy π.snd := by
  let q := π.snd; let p₀ := q {false}; let p₁ := q {true}
  have hp₀_lt : p₀ ≠ ⊤ := measure_ne_top q _; have hp₁_lt : p₁ ≠ ⊤ := measure_ne_top q _
  have hmix_fst : p₀ • (condJoint π false) + p₁ • (condJoint π true) = π.fst := by
    ext S hS
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, condJoint_def, condJoint_def,
      Measure.map_apply measurable_fst hS, Measure.map_apply measurable_fst hS,
      Measure.fst_apply hS]
    have hterm : ∀ b : Bool, q {b} * (π[| Prod.snd ⁻¹' {b}]) (Prod.fst ⁻¹' S) =
        π ((Prod.fst ⁻¹' S) ∩ (Prod.snd ⁻¹' {b})) := fun b ↦ by
      rw [ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton b))]
      have hq_eq : q {b} = π (Prod.snd ⁻¹' {b}) := Measure.snd_apply (measurableSet_singleton b)
      by_cases hb : q {b} = 0
      · rw [hb, zero_mul, inter_comm]
        exact (measure_mono_null inter_subset_left (hq_eq.symm.trans hb)).symm
      · rw [← mul_assoc, hq_eq, ENNReal.mul_inv_cancel (hq_eq ▸ hb) (measure_ne_top π _),
          one_mul, inter_comm]
    rw [hterm false, hterm true, ← measure_union]
    · congr 1; ext ⟨z, b⟩; cases b <;> simp
    · exact disjoint_left.mpr fun ⟨_, _⟩ ⟨_, hb1⟩ ⟨_, hb2⟩ ↦
        Bool.false_ne_true (hb1.symm.trans hb2)
    · exact (measurable_fst hS).inter (measurable_snd (measurableSet_singleton true))
  have h_fix₁ : ∀ (Ω₁ γ₁ : Type) [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
      [MeasurableSpace γ₁] [StandardBorelSpace γ₁]
      (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (X₁ : Ω₁ → α) (Y₁ : Ω₁ → β) (W₁ : Ω₁ → γ₁),
      Measurable X₁ → Measurable Y₁ → (hW₁ : Measurable W₁) → X₁ ⟂ᵢ[W₁, hW₁; P₁] Y₁ →
      (p₁ ≠ 0 → HasLaw (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) (condJoint π true) P₁) →
      wynerCommonInfo π.fst ≤ p₀ * wynerCommonInfo (condJoint π false) +
        p₁ * mutualInfoRV (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) W₁ P₁ + shannonEntropy q := by
    intro Ω₁ γ₁ _ _ _ _ P₁ _ X₁ Y₁ W₁ hX₁ hY₁ hW₁ hCI₁ hlaw₁
    by_cases hp0 : p₀ = 0
    · obtain ⟨⟨⟨x₀, y₀⟩, _⟩⟩ := nonempty_of_isProbabilityMeasure π
      simpa [q, p₀, p₁, hp0] using wynerCommonInfo_boolMix_couple_le π hmix_fst (Measure.dirac ())
        (fun _ ↦ x₀) (fun _ ↦ y₀) (fun _ ↦ ()) P₁ X₁ Y₁ W₁
        measurable_const measurable_const measurable_const
        (condIndepFun_const_unit measurable_const measurable_const (indepFun_const_left _ _))
        (fun hne ↦ absurd hp0 hne) hX₁ hY₁ hW₁ hCI₁ hlaw₁
    · rw [add_assoc]
      refine le_mul_wynerCommonInfo_add hp0 hp₀_lt fun Ω₀ γ₀ _ _ _ _ P₀ _ X₀ Y₀ W₀ hc₀ ↦ ?_
      rcases hc₀ with ⟨_, hX₀, hY₀, hW₀, hlaw₀, hCI₀⟩
      simpa [add_assoc] using wynerCommonInfo_boolMix_couple_le π hmix_fst P₀ X₀ Y₀ W₀
        P₁ X₁ Y₁ W₁ hX₀ hY₀ hW₀ hCI₀ (fun _ ↦ hlaw₀) hX₁ hY₁ hW₁ hCI₁ hlaw₁
  rw [Fintype.sum_bool, add_comm (p₁ * wynerCommonInfo (condJoint π true))]
  by_cases hp1 : p₁ = 0
  · obtain ⟨⟨⟨x₀, y₀⟩, _⟩⟩ := nonempty_of_isProbabilityMeasure π
    simpa [hp1, q, p₀, p₁] using h_fix₁ Unit Unit (Measure.dirac ()) (fun _ ↦ x₀) (fun _ ↦ y₀)
      (fun _ ↦ ()) measurable_const measurable_const measurable_const
      (condIndepFun_const_unit measurable_const measurable_const (indepFun_const_left _ _))
      (fun hne ↦ absurd hp1 hne)
  · rw [add_comm (p₀ * wynerCommonInfo (condJoint π false)), add_assoc]
    have hfin : wynerCommonInfo π.fst ≤ p₁ * wynerCommonInfo (condJoint π true) +
        (p₀ * wynerCommonInfo (condJoint π false) + shannonEntropy q) := by
      refine le_mul_wynerCommonInfo_add hp1 hp₁_lt fun Ω₁ γ₁ _ _ _ _ P₁ _ X₁ Y₁ W₁ hc₁ ↦ ?_
      rcases hc₁ with ⟨_, hX₁, hY₁, hW₁, hlaw₁, hCI₁⟩
      simpa [add_assoc, add_left_comm, add_comm] using
        h_fix₁ Ω₁ γ₁ P₁ X₁ Y₁ W₁ hX₁ hY₁ hW₁ hCI₁ (fun _ ↦ hlaw₁)
    simpa [q, p₀, p₁, add_assoc, add_left_comm, add_comm] using hfin

private lemma klDiv_restrict_le {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    klDiv (μ.restrict s) (ν.restrict s) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap; · simp [klDiv_of_not_ac hμν]
  have hac : μ.restrict s ≪ ν.restrict s := hμν.restrict s
  have hrn : (μ.restrict s).rnDeriv (ν.restrict s) =ᵐ[ν.restrict s] μ.rnDeriv ν := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _) fun t ht _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hac t, Measure.restrict_apply ht,
      ← withDensity_apply (μ := ν.restrict s) (μ.rnDeriv ν) ht,
      ← restrict_withDensity hs, Measure.restrict_apply ht, Measure.withDensity_rnDeriv_eq _ _ hμν]
  rw [klDiv_eq_lintegral_klFun_of_ac hac, klDiv_eq_lintegral_klFun_of_ac hμν]
  calc ∫⁻ x, ENNReal.ofReal (klFun ((μ.restrict s).rnDeriv (ν.restrict s) x).toReal)
        ∂(ν.restrict s)
      = ∫⁻ x in s, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν :=
        lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
    _ ≤ ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν := setLIntegral_le_lintegral _ _

/-- **Product-event conditioning bound**: if `A : Set α` and `B : Set β` are measurable with
`0 < π (A ×ˢ B)`, then `π (A ×ˢ B) * wynerCommonInfo (π[| A ×ˢ B]) ≤ wynerCommonInfo π`. -/
theorem mul_wynerCommonInfo_cond_prod_le {α β : Type}
    [MeasurableSpace α] [MeasurableSpace β] (π : Measure (α × β))
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpos : 0 < π (A ×ˢ B)) :
    π (A ×ˢ B) * wynerCommonInfo (π[| A ×ˢ B]) ≤ wynerCommonInfo π := by
  refine le_wynerCommonInfo π fun Ω' _ _ P' γ _ _ X' Y' W hc ↦ ?_
  have : IsProbabilityMeasure π := isCondIndepCoupling_isProbabilityMeasure hc
  have hpi_ne_top : π (A ×ˢ B) ≠ ⊤ := measure_ne_top π _
  have hpi_ne_zero : π (A ×ˢ B) ≠ 0 := hpos.ne'
  rcases hc with ⟨hP, hX, hY, hW, hlaw, hCI⟩
  let E : Set Ω' := (fun ω ↦ (X' ω, Y' ω)) ⁻¹' (A ×ˢ B)
  have hE : MeasurableSet E := (hX.prodMk hY) (hA.prod hB)
  have hPE_eq : P' E = π (A ×ˢ B) := by
    rw [← hlaw.map_eq, Measure.map_apply (hX.prodMk hY) (hA.prod hB)]
  let Q' : Measure Ω' := P'[| E]
  have hQ'_prob : IsProbabilityMeasure Q' := cond_isProbabilityMeasure (hPE_eq ▸ hpi_ne_zero)
  let ρ₁ : α → ℝ≥0∞ := A.indicator (fun _ ↦ (P' E)⁻¹)
  let ρ₂ : β → ℝ≥0∞ := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hQ'_eq : Q' = (P'.withDensity (ρ₁ ∘ X')).withDensity (ρ₂ ∘ Y') := by
    rw [← withDensity_mul P' ((measurable_const.indicator hA).comp hX)
      ((measurable_const.indicator hB).comp hY)]; ext s hs
    rw [ProbabilityTheory.cond_apply hE, withDensity_apply _ hs,
      show (ρ₁ ∘ X' * ρ₂ ∘ Y') = E.indicator (fun _ ↦ (P' E)⁻¹) from funext fun ω ↦ by
        by_cases hx : X' ω ∈ A <;> by_cases hy : Y' ω ∈ B <;> simp [ρ₁, ρ₂, E, hx, hy],
      setLIntegral_indicator hE, setLIntegral_const, mul_comm]
  have hfin1 : IsFiniteMeasure (P'.withDensity (ρ₁ ∘ X')) := by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    calc ∫⁻ ω, (ρ₁ ∘ X') ω ∂P'
        ≤ ∫⁻ _, (P' E)⁻¹ ∂P' := lintegral_mono fun ω ↦ by
          dsimp only [Function.comp_apply, ρ₁]; by_cases hx : X' ω ∈ A <;> simp [hx]
      _ < ⊤ := by
          rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.inv_lt_top.mpr (hPE_eq ▸ hpos)
  have hCI1 := hCI.withDensity_left hX hW hY (measurable_const.indicator hA : Measurable ρ₁)
  have hfin2 : IsFiniteMeasure ((P'.withDensity (ρ₁ ∘ X')).withDensity (ρ₂ ∘ Y')) :=
    hQ'_eq ▸ inferInstance
  have hCI2' := hCI1.withDensity_right hX hW hY (measurable_const.indicator hB : Measurable ρ₂)
  have hCI2 : X' ⟂ᵢ[W, hW; Q'] Y' := by convert hCI2' using 1
  have hWCI_cond := wynerCommonInfo_le_of_isCondIndepCoupling (π[| A ×ˢ B])
    ⟨hQ'_prob, hX, hY, hW, hlaw.cond (hA.prod hB), hCI2⟩
  let μ : Measure ((α × β) × γ) := P'.map fun ω ↦ ((X' ω, Y' ω), W ω)
  let T : Set ((α × β) × γ) := (A ×ˢ B) ×ˢ univ
  have hT : MeasurableSet T := (hA.prod hB).prod .univ
  have hμT : μ T = π (A ×ˢ B) := by
    rw [Measure.map_apply ((hX.prodMk hY).prodMk hW) hT, ← hPE_eq]; congr 1; ext; simp [T, E]
  have hQ'_map : Q'.map (fun ω ↦ ((X' ω, Y' ω), W ω)) = μ[| T] := by
    have hpre : (fun ω ↦ ((X' ω, Y' ω), W ω)) ⁻¹' T = E := by ext; simp [T, E]
    simpa only [hpre] using ((hasLaw_map ((hX.prodMk hY).prodMk hW).aemeasurable).cond hT).map_eq
  have hμ_fst : μ.fst = π := by
    rw [Measure.fst, Measure.map_map measurable_fst ((hX.prodMk hY).prodMk hW)]; exact hlaw.map_eq
  have hμT_fst : (μ[| T]).fst = π[| A ×ˢ B] := by
    ext S hS
    rw [Measure.fst_apply hS, ProbabilityTheory.cond_apply hT,
      ProbabilityTheory.cond_apply (hA.prod hB), hμT, ← hμ_fst,
      Measure.fst_apply ((hA.prod hB).inter hS)]
    congr 2; ext ⟨_, _⟩; simp [T, and_comm]
  let c : ℝ≥0 := (π (A ×ˢ B)).toNNReal
  have hc_coe : (c : ℝ≥0∞) = π (A ×ˢ B) := ENNReal.coe_toNNReal hpi_ne_top
  have hc_ne0 : c ≠ 0 := fun h0 ↦ hpi_ne_zero (by rw [← hc_coe, h0, ENNReal.coe_zero])
  have hcond_ref : (μ[| T]).fst.prod μ.snd = c⁻¹ • (μ.fst.prod μ.snd).restrict T := by
    rw [hμT_fst, hμ_fst, ProbabilityTheory.cond, ← hc_coe, ← ENNReal.coe_inv hc_ne0,
      Measure.prod_smul_left, ← Measure.prod_restrict (A ×ˢ B) univ, Measure.restrict_univ]; rfl
  have hcond_eq : μ[| T] = c⁻¹ • μ.restrict T := by
    rw [ProbabilityTheory.cond, hμT, ← hc_coe, ← ENNReal.coe_inv hc_ne0]; rfl
  have : IsProbabilityMeasure (μ[| T]) := cond_isProbabilityMeasure (hμT ▸ hpi_ne_zero)
  have hmi_cond : π (A ×ˢ B) * mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W Q' ≤
      mutualInfoRV (fun ω ↦ (X' ω, Y' ω)) W P' := by
    rw [mutualInfoRV_def, mutualInfoRV_def, hQ'_map]
    change π (A ×ˢ B) * mutualInfo (μ[| T]) ≤ mutualInfo μ
    calc π (A ×ˢ B) * mutualInfo (μ[| T])
        ≤ π (A ×ˢ B) * klDiv (μ[| T]) ((μ[| T]).fst.prod μ.snd) := by
          gcongr; exact mutualInfo_le_klDiv_fst_prod (μ[| T]) μ.snd
      _ = (c : ℝ≥0∞) * klDiv (c⁻¹ • μ.restrict T) (c⁻¹ • (μ.fst.prod μ.snd).restrict T) := by
          rw [hc_coe, hcond_ref, hcond_eq]
      _ = ((c * c⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv (μ.restrict T) ((μ.fst.prod μ.snd).restrict T) := by
          rw [klDiv_smul_same, ← mul_assoc, ENNReal.coe_mul]
      _ = klDiv (μ.restrict T) ((μ.fst.prod μ.snd).restrict T) := by
          rw [mul_inv_cancel₀ hc_ne0, ENNReal.coe_one, one_mul]
      _ ≤ klDiv μ (μ.fst.prod μ.snd) := klDiv_restrict_le μ (μ.fst.prod μ.snd) hT
      _ = mutualInfo μ := (mutualInfo_def μ).symm
  exact (mul_le_mul_of_nonneg_left hWCI_cond bot_le).trans hmi_cond

end ConditioningBounds

section Witnesses

/-- On `Bool × Bool`, `(PMF.uniformFintype Bool).toMeasure.prod ...` has zero Wyner common info. -/
theorem wynerCommonInfo_uniformBool_prod :
    wynerCommonInfo ((PMF.uniformFintype Bool).toMeasure.prod
      (PMF.uniformFintype Bool).toMeasure) = 0 := wynerCommonInfo_prod _ _

/-- On `Bool × Bool`, `uniformBoolMeasure.prod uniformBoolMeasure` has zero Wyner common info. -/
theorem wynerCommonInfo_uniformBoolMeasure_prod :
    wynerCommonInfo (uniformBoolMeasure.prod uniformBoolMeasure) = 0 := wynerCommonInfo_prod _ _

/-- Exact evaluation on `diagonalBoolMeasure`: $C_W(\rho_{\mathrm{diag}}) = \log 2$. -/
@[simp]
theorem wynerCommonInfo_diagonalBoolMeasure :
    wynerCommonInfo diagonalBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  refine le_antisymm ?_ ?_
  · have hsum : ∑' b : Bool, diagonalBoolMeasure.fst {b} = 1 := by
      rw [fst_diagonalBoolMeasure, tsum_fintype, Fintype.sum_bool,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton, ENNReal.inv_two_add_inv_two]
    have hle := wynerCommonInfo_le_shannonEntropy_fst diagonalBoolMeasure hsum
    have hsh : shannonEntropy diagonalBoolMeasure.fst = ENNReal.ofReal (Real.log 2) := by
      rw [fst_diagonalBoolMeasure, shannonEntropy_def, tsum_fintype, Fintype.sum_bool]
      have hb : ∀ b : Bool, uniformBoolMeasure.real {b} = (2 : ℝ)⁻¹ := fun b ↦ by
        simp [Measure.real]
      rw [hb true, hb false]; simp only [Real.negMulLog, Real.log_inv]
      have hnn : 0 ≤ -(2 : ℝ)⁻¹ * -Real.log 2 := by nlinarith [Real.log_nonneg one_le_two]
      rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
    exact hle.trans_eq hsh
  · rw [← mutualInfo_diagonalBoolMeasure]; exact mutualInfo_le_wynerCommonInfo diagonalBoolMeasure

/-- Non-vacuity witness on `Bool × Bool`: zero and strictly positive finite Wyner common info. -/
theorem exists_wynerCommonInfo_zero_and_pos :
    (∃ π : Measure (Bool × Bool), IsProbabilityMeasure π ∧ wynerCommonInfo π = 0) ∧
      ∃ ρ : Measure (Bool × Bool), IsProbabilityMeasure ρ ∧
        0 < wynerCommonInfo ρ ∧ wynerCommonInfo ρ ≠ ∞ := by
  refine ⟨⟨(PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure,
      inferInstance, wynerCommonInfo_uniformBool_prod⟩,
    ⟨diagonalBoolMeasure, inferInstance, ?_, ?_⟩⟩
  · rw [wynerCommonInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  · rw [wynerCommonInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top

end Witnesses

end PaperLib.InformationTheory
