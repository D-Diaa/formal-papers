/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementThetaDecay
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSiegelReduction
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicMatrixPoisson
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
/-!
# Adelic Parabolic Partition-of-Unity Unfolding on Norm-One Automorphic Quotients

Constructs `exists_unipotent_parabolic_partition` over $U_s(F) \backslash P_s(F)$ on
$\mathrm{GL}_n(\mathbb{A}_F)^1$ and proves parabolic coset unfolding helpers.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelicUnipNormOne`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.ratParabolicNormOne`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.ratUnipNormOne`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_unipotent_parabolic_partition`

## Source correspondence

Godement–Jacquet (1972), §12: maximal parabolic and unipotent subgroup unfolding on norm-one
automorphic quotients $\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1$.

## Source clarifications

None.
-/
public noncomputable section

open AutomorphicForm

open MeasureTheory hiding RightCosetQuotient
open Complex Filter Function IsDedekindDomain Matrix Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace Set Topology TauCeti
open TauCeti.GlobalNumberFields PaperLib.GodementJacquet.MellinContinuation
open PaperLib.GodementJacquet.ParabolicRank
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise SchwartzMap nonZeroDivisors

namespace PaperLib

open GodementJacquet.StandardL AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL
/-- Second-countable topology on `ℂ` via `ℝ × ℝ`. -/
noncomputable local instance instSecondCountableComplexGPU : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
section ParabolicCosetUnfolding
/-- Borel measure type on the norm-one automorphic quotient `GL_n(F) \ GL_n(𝔸_F)^1`. -/
abbrev NormOneQuotMeas (F : Type*) [Field F] [NumberField F] (n : ℕ) :=
  @Measure (RightCosetQuotient (rationalNormOneGL F n))
    (borel (RightCosetQuotient (rationalNormOneGL F n)))

/-- Parabolic-tower quotient-unfolding property for a norm-one quotient measure `μQ₁`. -/
@[expose] def TowerUnfoldProp {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n) : Prop :=
  let _ : MeasurableSpace (adelicNormOneGL F n) := borel (adelicNormOneGL F n)
  let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
    borel (RightCosetQuotient (rationalNormOneGL F n))
  ∀ (Λ' : Subgroup (adelicNormOneGL F n)), Λ' ≤ rationalNormOneGL F n →
    let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
    ∃ μΛ' : Measure (RightCosetQuotient Λ'),
      Measure.IsOpenPosMeasure μΛ' ∧
      (∀ K : Set (RightCosetQuotient Λ'), IsCompact K → μΛ' K < ⊤) ∧
      IsRightInvariantCosetMeasure Λ' μΛ' ∧
      ∀ H : adelicNormOneGL F n → ℝ≥0∞, Measurable H → IsLeftSubgroupInvariant Λ' H →
        (∫⁻ z, leftCosetEval (rationalNormOneGL F n)
          (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf (rationalNormOneGL F n)),
            leftCosetEval (Λ'.subgroupOf (rationalNormOneGL F n))
              (fun γ : rationalNormOneGL F n ↦ H ((γ : adelicNormOneGL F n) * g)) c) z ∂μQ₁) =
          ∫⁻ w, leftCosetEval Λ' H w ∂μΛ'

private lemma summable_of_finite_support_gu {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ι → α} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun _ hc ↦
    Function.notMem_support.mp fun hm ↦ hc (hf.mem_toFinset.mpr hm)

private lemma rightRel_subgroupOf_iff_gu {G₀ : Type*} [Group G₀] (K H : Subgroup G₀) (a b : K) :
    @HasEquiv.Equiv K (@instHasEquivOfSetoid K (QuotientGroup.rightRel (H.subgroupOf K))) a b ↔
      (b : G₀) * (a : G₀)⁻¹ ∈ H := by
  change QuotientGroup.rightRel (H.subgroupOf K) a b ↔ _
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]

lemma continuous_matToVec_inv_mul_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ matToVec ((g⁻¹).val * M)) :=
  ((continuous_pi fun p ↦ (continuous_apply (finProdFinEquiv.symm p).2).comp
    (continuous_apply (finProdFinEquiv.symm p).1)).comp
    ((Units.continuous_val.comp continuous_inv).matrix_mul continuous_const)).congr
    fun _ ↦ funext fun p ↦ (matToVec_apply _ p).symm

lemma continuous_matToVec_const_mul_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ matToVec (M * g.val)) :=
  ((continuous_pi fun p ↦ (continuous_apply (finProdFinEquiv.symm p).2).comp
    (continuous_apply (finProdFinEquiv.symm p).1)).comp
    (continuous_const.matrix_mul Units.continuous_val)).congr
    fun _ ↦ funext fun p ↦ (matToVec_apply _ p).symm

private lemma countable_of_discrete_gu (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [DiscreteTopology X] : Countable X := by
  have _ : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨s, hs_cnt, hs_d⟩ := TopologicalSpace.exists_countable_dense X
  have hsu : s = Set.univ := (isClosed_discrete s).closure_eq.symm.trans hs_d.closure_eq
  have _ : Countable (Set.univ : Set X) := hsu ▸ hs_cnt.to_subtype
  exact (Equiv.Set.univ X).symm.countable_iff.mpr inferInstance

lemma countable_matrix_rat_gu (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Countable (Matrix (Fin n) (Fin n) F) := by
  let b := Module.finBasis ℚ F
  have _ : Countable F := Function.Injective.countable (f := fun x : F ↦ b.equivFun x)
    fun _ _ h ↦ b.equivFun.injective h
  exact inferInstanceAs (Countable (Fin n → Fin n → F))

lemma countable_gl_rat_gu (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Countable (GL (Fin n) F) := by
  have _ : Countable (Matrix (Fin n) (Fin n) F) := countable_matrix_rat_gu F n
  exact Function.Injective.countable (f := fun g : GL (Fin n) F ↦ g.val) fun _ _ h ↦ Units.ext h

private lemma finite_inter_compact_of_discrete_gu {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] (Λ : Subgroup G₀) [DiscreteTopology Λ] {K : Set G₀} (hK : IsCompact K) :
    {γ : Λ | (γ : G₀) ∈ K}.Finite := by
  obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Λ)} : Set Λ))
  have h1W₀ : (1 : G₀) ∈ W₀ := by
    have hm : (1 : Λ) ∈ Subtype.val ⁻¹' W₀ := hW₀_pre ▸ Set.mem_singleton (1 : Λ); exact hm
  have hW₀_one : ∀ g ∈ W₀, g ∈ Λ → g = 1 := fun g hgW hgΛ ↦
    congrArg Subtype.val (Set.mem_singleton_iff.mp (hW₀_pre ▸ hgW : (⟨g, hgΛ⟩ : Λ) ∈ {(1 : Λ)}))
  have hnhds : (fun p : G₀ × G₀ ↦ p.1 * p.2⁻¹) ⁻¹' W₀ ∈ 𝓝 ((1 : G₀), (1 : G₀)) :=
    (hW₀_open.preimage (continuous_fst.mul continuous_snd.inv)).mem_nhds (by simpa using h1W₀)
  rw [nhds_prod_eq] at hnhds; obtain ⟨Va, hVa, Vb, hVb, hVab⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp (Filter.inter_mem hVa hVb)
  obtain ⟨F_K, hF_cov⟩ := hK.elim_finite_subcover (fun x : G₀ ↦ (· * x) '' V)
    (fun x ↦ (Homeomorph.mulRight x).isOpenMap V hV_open)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, h1V, one_mul x⟩)
  have hex_pick : ∀ z : {γ : Λ | (γ : G₀) ∈ K}, ∃ p : F_K, (z.1 : G₀) ∈ (· * p.1) '' V :=
    fun z ↦ let ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF_cov z.2); ⟨⟨x, hxF⟩, hzx⟩
  choose pick hpick using hex_pick
  refine Set.finite_coe_iff.mp (Finite.of_injective pick fun z₁ z₂ heq ↦ ?_)
  obtain ⟨v₁, hv₁, hv₁_eq⟩ := hpick z₁; obtain ⟨v₂, hv₂, hv₂_eq⟩ := heq ▸ hpick z₂
  have hrel : (z₁.1 * z₂.1⁻¹ : Λ).1 = v₁ * v₂⁻¹ := by
    change (z₁.1 : G₀) * (z₂.1 : G₀)⁻¹ = v₁ * v₂⁻¹; rw [← hv₁_eq, ← hv₂_eq]; group
  exact Subtype.ext (mul_inv_eq_one.mp (Subtype.ext
    (hW₀_one _ (hrel ▸ @hVab (v₁, v₂) ⟨(hV_sub hv₁).1, (hV_sub hv₂).2⟩) (z₁.1 * z₂.1⁻¹).2)))

lemma measurable_tsum_complex_gu {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℂ} (hf_m : ∀ i, Measurable (f i)) (hf_s : ∀ a, Summable (fun i ↦ f i a)) :
    Measurable (fun a ↦ ∑' i, f i a) := by
  have heq : (fun a ↦ ∑' i, f i a) = fun a ↦
      ((∑' i, (f i a).re : ℝ) : ℂ) + ((∑' i, (f i a).im : ℝ) : ℂ) * Complex.I :=
    funext fun a ↦ by
      have hre : (∑' i, f i a).re = ∑' i, (f i a).re := Complex.reCLM.map_tsum (hf_s a)
      have him : (∑' i, f i a).im = ∑' i, (f i a).im := Complex.imCLM.map_tsum (hf_s a)
      rw [← hre, ← him]; exact (Complex.re_add_im (∑' i, f i a)).symm
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp
      (Measurable.tsum fun i ↦ Complex.continuous_re.measurable.comp (hf_m i))).add
    ((Complex.continuous_ofReal.measurable.comp
      (Measurable.tsum fun i ↦ Complex.continuous_im.measurable.comp (hf_m i))).mul
        measurable_const)

private def rightMulCoset_equiv_gu {G₀ : Type*} [Group G₀] {H : Subgroup G₀} (g₀ : G₀) :
    RightCosetQuotient H ≃ RightCosetQuotient H where
  toFun := rightMulCoset H g₀
  invFun := rightMulCoset H g₀⁻¹
  left_inv c := by
    obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    rw [rightMulCoset_mk, rightMulCoset_mk, mul_inv_cancel_right]
  right_inv c := by
    obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    rw [rightMulCoset_mk, rightMulCoset_mk, inv_mul_cancel_right]

private lemma coset_inv_gu {G₀ β : Type*} [Group G₀] {Λ Λ' : Subgroup G₀}
    {u : G₀ → β} (hu : IsLeftSubgroupInvariant Λ' u) (g : G₀) :
    IsLeftSubgroupInvariant (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) :=
  fun k hk _ ↦ by dsimp only; rw [Subgroup.coe_mul, mul_assoc]; exact hu (k : G₀) hk _

private lemma sum_inv_gu {G₀ β : Type*} [Group G₀] [AddCommMonoid β] [TopologicalSpace β]
    {Λ Λ' : Subgroup G₀} {u : G₀ → β}
    (hu : IsLeftSubgroupInvariant Λ' u) :
    IsLeftSubgroupInvariant Λ (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
      leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c) :=
  fun γ₀ hγ₀ g ↦ by
    dsimp only; conv_rhs => rw [← (rightMulCoset_equiv_gu ⟨γ₀, hγ₀⟩).tsum_eq]
    refine tsum_congr fun c ↦ ?_; obtain ⟨k, rfl⟩ := Quotient.exists_rep c
    change _ = leftCosetEval _ _ (rightMulCoset _ ⟨γ₀, hγ₀⟩ (Quotient.mk _ k))
    rw [rightMulCoset_mk, leftCosetEval_mk (coset_inv_gu hu _),
      leftCosetEval_mk (coset_inv_gu hu g)]
    change u ((k : G₀) * (γ₀ * g)) = u (((k : G₀) * γ₀) * g); rw [mul_assoc]

private lemma integral_htower_complex_gu {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [SecondCountableTopology G₀]
    (Λ : Subgroup G₀) [DiscreteTopology Λ] (Λ' : Subgroup G₀) (hΛ' : Λ' ≤ Λ)
    (μΛ : @Measure (RightCosetQuotient Λ) (borel (RightCosetQuotient Λ)))
    (hfinΛ : @IsFiniteMeasure _ (borel (RightCosetQuotient Λ)) μΛ)
    (μΛ' : @Measure (RightCosetQuotient Λ') (borel (RightCosetQuotient Λ')))
    (htower : ∀ H : G₀ → ℝ≥0∞, @Measurable G₀ ℝ≥0∞ (borel G₀) _ H → IsLeftSubgroupInvariant Λ' H →
      (let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
       let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
       (∫⁻ z, leftCosetEval Λ (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
         leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H ((γ : G₀) * g)) c) z ∂μΛ) =
         ∫⁻ w, leftCosetEval Λ' H w ∂μΛ'))
    {H : G₀ → ℂ} (hH_meas : @Measurable G₀ ℂ (borel G₀) _ H) (hH_inv : IsLeftSubgroupInvariant Λ' H)
    {B : ℝ} (hsum_norm : ∀ g : G₀, Summable (fun c : RightCosetQuotient (Λ'.subgroupOf Λ) ↦
      leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ ‖H ((γ : G₀) * g)‖) c) ∧
      (∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ ‖H ((γ : G₀) * g)‖) c) ≤ B) :
    let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
    let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
    Integrable (leftCosetEval Λ' H) μΛ' ∧
    (∫ z, leftCosetEval Λ (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
      leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H ((γ : G₀) * g)) c) z ∂μΛ) =
      ∫ w, leftCosetEval Λ' H w ∂μΛ' := by
  let _ : MeasurableSpace G₀ := borel G₀; have _ : BorelSpace G₀ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ) := borel (RightCosetQuotient Λ)
  have _ : BorelSpace (RightCosetQuotient Λ) := ⟨rfl⟩; have _ : IsFiniteMeasure μΛ := hfinΛ
  let _ : MeasurableSpace (RightCosetQuotient Λ') := borel (RightCosetQuotient Λ')
  have _ : BorelSpace (RightCosetQuotient Λ') := ⟨rfl⟩
  have _ : SecondCountableTopology Λ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : Countable Λ := countable_of_discrete_gu Λ
  have _ : Countable (RightCosetQuotient (Λ'.subgroupOf Λ)) := Quotient.countable
  have _ : DiscreteTopology Λ' :=
    DiscreteTopology.of_continuous_injective (f := fun x : Λ' ↦ (⟨x.1, hΛ' x.2⟩ : Λ))
      (continuous_subtype_val.subtype_mk _) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have hnorm_inv : IsLeftSubgroupInvariant Λ' (fun g ↦ ‖H g‖) :=
    fun x hx y ↦ congrArg norm (hH_inv x hx y)
  have h_nn : ∀ {u : G₀ → ℝ}, Measurable u → IsLeftSubgroupInvariant Λ' u →
      (∀ g, 0 ≤ u g) → (∀ g, u g ≤ ‖H g‖) →
      (∀ g, Summable (fun c : RightCosetQuotient (Λ'.subgroupOf Λ) ↦
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c)) ∧
      Integrable (leftCosetEval Λ (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c)) μΛ ∧
      Integrable (leftCosetEval Λ' u) μΛ' ∧
      (∫ z, leftCosetEval Λ (fun g ↦ ∑' c : RightCosetQuotient (Λ'.subgroupOf Λ),
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c) z ∂μΛ) =
        ∫ w, leftCosetEval Λ' u w ∂μΛ' := by
    intro u hu_m hu_inv hu_nn hu_le
    have hsu : ∀ g, Summable (fun c ↦ leftCosetEval (Λ'.subgroupOf Λ)
        (fun γ : Λ ↦ u ((γ : G₀) * g)) c) := fun g ↦
      Summable.of_nonneg_of_le
        (fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (coset_inv_gu hu_inv g)]; exact hu_nn _)
        (fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (coset_inv_gu hu_inv g), leftCosetEval_mk (coset_inv_gu hnorm_inv g)]
          exact hu_le _) (hsum_norm g).1
    let Su : G₀ → ℝ := fun g ↦
      ∑' c, leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c
    have hSu_m : Measurable Su := Measurable.tsum fun c ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      have hc : (fun g ↦ leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g))
          (Quotient.mk _ k)) = fun g ↦ u ((k : G₀) * g) :=
        funext fun g ↦ leftCosetEval_mk (coset_inv_gu hu_inv g) k
      rw [hc]; exact hu_m.comp (continuous_const.mul continuous_id).measurable
    have hSu_nn : ∀ g, 0 ≤ Su g := fun g ↦ tsum_nonneg fun c ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk (coset_inv_gu hu_inv g)]; exact hu_nn _
    have hSu_int : Integrable (leftCosetEval Λ Su) μΛ :=
      (integrable_const B).mono'
        (measurable_leftCosetEval_of_discrete Λ (sum_inv_gu hu_inv) hSu_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ by
          obtain ⟨g, rfl⟩ := Quotient.exists_rep z
          rw [leftCosetEval_mk (sum_inv_gu hu_inv), Real.norm_of_nonneg (hSu_nn g)]
          exact ((hsu g).tsum_le_tsum (fun c ↦ by
            obtain ⟨k, rfl⟩ := Quotient.exists_rep c
            rw [leftCosetEval_mk (coset_inv_gu hu_inv g),
              leftCosetEval_mk (coset_inv_gu hnorm_inv g)]
            exact hu_le _) (hsum_norm g).1).trans (hsum_norm g).2)
    have h_ofR_inv : IsLeftSubgroupInvariant Λ' (fun g ↦ ENNReal.ofReal (u g)) :=
      fun x hx y ↦ congrArg ENNReal.ofReal (hu_inv x hx y)
    have hlin := htower (fun g ↦ ENNReal.ofReal (u g)) hu_m.ennreal_ofReal h_ofR_inv
    have hlhs_lin : (∫⁻ z, leftCosetEval Λ (fun g ↦ ∑' c, leftCosetEval (Λ'.subgroupOf Λ)
        (fun γ : Λ ↦ ENNReal.ofReal (u ((γ : G₀) * g))) c) z ∂μΛ) =
        ENNReal.ofReal (∫ z, leftCosetEval Λ Su z ∂μΛ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hSu_int (Filter.Eventually.of_forall fun z ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep z; rw [leftCosetEval_mk (sum_inv_gu hu_inv)]
        exact hSu_nn g)]
      refine lintegral_congr fun z ↦ ?_
      obtain ⟨g, rfl⟩ := Quotient.exists_rep z
      rw [leftCosetEval_mk (sum_inv_gu h_ofR_inv), leftCosetEval_mk (sum_inv_gu hu_inv),
        ENNReal.ofReal_tsum_of_nonneg (fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (coset_inv_gu hu_inv g)]; exact hu_nn _) (hsu g)]
      exact tsum_congr fun c ↦ by
        obtain ⟨k, rfl⟩ := Quotient.exists_rep c
        rw [leftCosetEval_mk (coset_inv_gu h_ofR_inv g), leftCosetEval_mk (coset_inv_gu hu_inv g)]
    have hrhs_eq : leftCosetEval Λ' (fun g ↦ ENNReal.ofReal (u g)) =
        fun w ↦ ENNReal.ofReal (leftCosetEval Λ' u w) := funext fun w ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep w
      rw [leftCosetEval_mk h_ofR_inv, leftCosetEval_mk hu_inv]
    rw [hlhs_lin, hrhs_eq] at hlin
    have hu_qm := measurable_leftCosetEval_of_discrete Λ' hu_inv hu_m
    have hu_qnn : ∀ w, 0 ≤ leftCosetEval Λ' u w := fun w ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep w; rw [leftCosetEval_mk hu_inv]; exact hu_nn g
    have hu_int : Integrable (leftCosetEval Λ' u) μΛ' :=
      ⟨hu_qm.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hu_qnn), ← hlin]
        exact ENNReal.ofReal_lt_top⟩
    refine ⟨hsu, hSu_int, hu_int, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hu_qnn)
      hu_qm.aestronglyMeasurable, ← hlin, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep z; rw [leftCosetEval_mk (sum_inv_gu hu_inv)]
        exact hSu_nn g)]
  obtain ⟨hsn_c, hSn_int, hint_norm_Λ', _⟩ :=
    h_nn hH_meas.norm hnorm_inv (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
  have hH_int : Integrable (leftCosetEval Λ' H) μΛ' :=
    hint_norm_Λ'.mono' (measurable_leftCosetEval_of_discrete Λ' hH_inv hH_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep w
        rw [leftCosetEval_mk hH_inv, leftCosetEval_mk hnorm_inv])
  have h_real : ∀ {u : G₀ → ℝ}, Measurable u → IsLeftSubgroupInvariant Λ' u → (∀ g, |u g| ≤ ‖H g‖) →
      (∀ g, Summable (fun c ↦ leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c)) ∧
      Integrable (leftCosetEval Λ (fun g ↦ ∑' c,
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c)) μΛ ∧
      Integrable (leftCosetEval Λ' u) μΛ' ∧
      (∫ z, leftCosetEval Λ (fun g ↦ ∑' c,
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c) z ∂μΛ) =
        ∫ w, leftCosetEval Λ' u w ∂μΛ' := by
    intro u hu_m hu_inv hu_abs
    let u_p : G₀ → ℝ := fun g ↦ max (u g) 0; let u_m : G₀ → ℝ := fun g ↦ max (-u g) 0
    have hp_inv : IsLeftSubgroupInvariant Λ' u_p := fun x hx y ↦ by dsimp [u_p]; rw [hu_inv x hx y]
    have hm_inv : IsLeftSubgroupInvariant Λ' u_m := fun x hx y ↦ by dsimp [u_m]; rw [hu_inv x hx y]
    have hp := h_nn (u := u_p) (hu_m.max measurable_const) hp_inv (fun _ ↦ le_max_right _ _)
      (fun g ↦ max_le ((le_abs_self _).trans (hu_abs g)) (norm_nonneg _))
    have hm := h_nn (u := u_m) (hu_m.neg.max measurable_const) hm_inv (fun _ ↦ le_max_right _ _)
      (fun g ↦ max_le ((neg_le_abs _).trans (hu_abs g)) (norm_nonneg _))
    have hu_sub : ∀ g, u g = u_p g - u_m g := fun g ↦ by
      dsimp [u_p, u_m]; rcases le_total 0 (u g) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hpt_c : ∀ g c, leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c =
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u_p ((γ : G₀) * g)) c -
          leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u_m ((γ : G₀) * g)) c := fun g c ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk (coset_inv_gu hu_inv g), leftCosetEval_mk (coset_inv_gu hp_inv g),
        leftCosetEval_mk (coset_inv_gu hm_inv g), hu_sub]
    have hsu : ∀ g, Summable (fun c ↦ leftCosetEval (Λ'.subgroupOf Λ)
        (fun γ : Λ ↦ u ((γ : G₀) * g)) c) :=
      fun g ↦ ((hp.1 g).sub (hm.1 g)).congr fun c ↦ (hpt_c g c).symm
    have hlhs_pt : leftCosetEval Λ (fun g ↦ ∑' c,
        leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u ((γ : G₀) * g)) c) =
        fun z ↦ leftCosetEval Λ (fun g ↦ ∑' c,
          leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u_p ((γ : G₀) * g)) c) z -
        leftCosetEval Λ (fun g ↦ ∑' c,
          leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ u_m ((γ : G₀) * g)) c) z := funext fun z ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep z
      rw [leftCosetEval_mk (sum_inv_gu hu_inv), leftCosetEval_mk (sum_inv_gu hp_inv),
        leftCosetEval_mk (sum_inv_gu hm_inv), ← (hp.1 g).tsum_sub (hm.1 g)]
      exact tsum_congr (hpt_c g)
    have hrhs_pt : leftCosetEval Λ' u = fun w ↦ leftCosetEval Λ' u_p w - leftCosetEval Λ' u_m w :=
      funext fun w ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep w
        rw [leftCosetEval_mk hu_inv, leftCosetEval_mk hp_inv, leftCosetEval_mk hm_inv, hu_sub]
    refine ⟨hsu, hlhs_pt ▸ hp.2.1.sub hm.2.1, hrhs_pt ▸ hp.2.2.1.sub hm.2.2.1, ?_⟩
    rw [hlhs_pt, hrhs_pt, integral_sub hp.2.1 hm.2.1, integral_sub hp.2.2.1 hm.2.2.1,
      hp.2.2.2, hm.2.2.2]
  let H_re : G₀ → ℝ := fun g ↦ (H g).re; let H_im : G₀ → ℝ := fun g ↦ (H g).im
  have hre_inv : IsLeftSubgroupInvariant Λ' H_re :=
    fun x hx y ↦ congrArg Complex.re (hH_inv x hx y)
  have him_inv : IsLeftSubgroupInvariant Λ' H_im :=
    fun x hx y ↦ congrArg Complex.im (hH_inv x hx y)
  have hre := h_real (u := H_re) (Complex.continuous_re.measurable.comp hH_meas) hre_inv
    (fun g ↦ Complex.abs_re_le_norm (H g))
  have him := h_real (u := H_im) (Complex.continuous_im.measurable.comp hH_meas) him_inv
    (fun g ↦ Complex.abs_im_le_norm (H g))
  let SH : G₀ → ℂ := fun g ↦
    ∑' c, leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H ((γ : G₀) * g)) c
  have hSH_sn : ∀ g, Summable (fun c ↦ ‖leftCosetEval (Λ'.subgroupOf Λ)
      (fun γ : Λ ↦ H ((γ : G₀) * g)) c‖) := fun g ↦
    (hsn_c g).congr fun c ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk (coset_inv_gu hnorm_inv g), leftCosetEval_mk (coset_inv_gu hH_inv g)]
  have hSH_s : ∀ g, Summable (fun c ↦ leftCosetEval (Λ'.subgroupOf Λ)
      (fun γ : Λ ↦ H ((γ : G₀) * g)) c) := fun g ↦ (hSH_sn g).of_norm
  have hSH_m : Measurable SH := measurable_tsum_complex_gu
    (fun c ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      rw [show (fun g ↦ leftCosetEval (Λ'.subgroupOf Λ)
          (fun γ : Λ ↦ H ((γ : G₀) * g)) (Quotient.mk _ k)) = fun g ↦ H ((k : G₀) * g) from
        funext fun g ↦ leftCosetEval_mk (coset_inv_gu hH_inv g) k]
      exact hH_meas.comp (continuous_const.mul continuous_id).measurable) hSH_s
  have hSH_int : Integrable (leftCosetEval Λ SH) μΛ :=
    hSn_int.mono' (measurable_leftCosetEval_of_discrete Λ (sum_inv_gu hH_inv)
      hSH_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep z
        rw [leftCosetEval_mk (sum_inv_gu hH_inv), leftCosetEval_mk (sum_inv_gu hnorm_inv)]
        exact (norm_tsum_le_tsum_norm (hSH_sn g)).trans_eq (tsum_congr fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (coset_inv_gu hH_inv g),
            leftCosetEval_mk (coset_inv_gu hnorm_inv g)]))
  refine ⟨hH_int, Complex.ext ?_ ?_⟩
  · change Complex.reCLM (∫ z, leftCosetEval Λ SH z ∂μΛ) =
      Complex.reCLM (∫ w, leftCosetEval Λ' H w ∂μΛ')
    rw [← Complex.reCLM.integral_comp_comm hSH_int, ← Complex.reCLM.integral_comp_comm hH_int]
    have hl : ∀ z, Complex.reCLM (leftCosetEval Λ SH z) = leftCosetEval Λ
        (fun g ↦ ∑' c, leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H_re ((γ : G₀) * g)) c) z :=
      fun z ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep z
        rw [leftCosetEval_mk (sum_inv_gu hH_inv), leftCosetEval_mk (sum_inv_gu hre_inv),
          Complex.reCLM.map_tsum (hSH_s g)]
        exact tsum_congr fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (coset_inv_gu hH_inv g), leftCosetEval_mk (coset_inv_gu hre_inv g)]
          rfl
    have hr : ∀ w, Complex.reCLM (leftCosetEval Λ' H w) = leftCosetEval Λ' H_re w := fun w ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep w
      rw [leftCosetEval_mk hH_inv, leftCosetEval_mk hre_inv]; rfl
    simp_rw [hl, hr]; exact hre.2.2.2
  · change Complex.imCLM (∫ z, leftCosetEval Λ SH z ∂μΛ) =
      Complex.imCLM (∫ w, leftCosetEval Λ' H w ∂μΛ')
    rw [← Complex.imCLM.integral_comp_comm hSH_int, ← Complex.imCLM.integral_comp_comm hH_int]
    have hl : ∀ z, Complex.imCLM (leftCosetEval Λ SH z) = leftCosetEval Λ
        (fun g ↦ ∑' c, leftCosetEval (Λ'.subgroupOf Λ) (fun γ : Λ ↦ H_im ((γ : G₀) * g)) c) z :=
      fun z ↦ by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep z
        rw [leftCosetEval_mk (sum_inv_gu hH_inv), leftCosetEval_mk (sum_inv_gu him_inv),
          Complex.imCLM.map_tsum (hSH_s g)]
        exact tsum_congr fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (coset_inv_gu hH_inv g), leftCosetEval_mk (coset_inv_gu him_inv g)]
          rfl
    have hr : ∀ w, Complex.imCLM (leftCosetEval Λ' H w) = leftCosetEval Λ' H_im w := fun w ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep w
      rw [leftCosetEval_mk hH_inv, leftCosetEval_mk him_inv]; rfl
    simp_rw [hl, hr]; exact him.2.2.2

lemma twoBlockUnipotentGL_eq_maximalUnipotentUnit_gu {n s : ℕ} (hsn : s ≤ n)
    {R : Type*} [CommRing R] (X : Fin s × Fin (n - s) → R) :
    twoBlockUnipotentGL hsn X = maximalUnipotentUnit n s
      (Matrix.of fun (i : {i : Fin n // i.1 < s}) (j : {j : Fin n // s ≤ j.1}) ↦
        X (⟨i.1.1, i.2⟩, ⟨j.1.1 - s, by have := j.1.2; have := j.2; omega⟩)) := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  rw [twoBlockUnipotentGL_val_apply, val_maximalUnipotentUnit, maximalUnipotentMatrix_apply,
    upperRightEmbed_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i.1 < s <;> [simp [hi, show ¬ (s ≤ i.1) by omega]; simp [hi]]
  · simp only [hij, ↓reduceIte, Matrix.one_apply_ne hij, zero_add]
    by_cases hi : i.1 < s <;> [by_cases hj : s ≤ j.1 <;> simp [hi, hj]; simp [hi]]

/-- Embedding of upper-right `(s, n - s)` adelic unipotent matrices into `adelicNormOneGL F n`. -/
@[expose] def adelicUnipNormOne {F : Type*} [Field F] [NumberField F] {n s : ℕ} (hsn : s ≤ n)
    (X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) : adelicNormOneGL F n :=
  ⟨twoBlockUnipotentGL hsn X, by
    rw [mem_adelicNormOneGL_iff, glAdelicNorm_apply F,
      twoBlockUnipotentGL_eq_maximalUnipotentUnit_gu hsn X]
    have hdet : Matrix.GeneralLinearGroup.det (maximalUnipotentUnit n s
        (Matrix.of fun (i : {i : Fin n // i.1 < s}) (j : {j : Fin n // s ≤ j.1}) ↦
          X (⟨i.1.1, i.2⟩, ⟨j.1.1 - s, by have := j.1.2; have := j.2; omega⟩))) = 1 :=
      Units.ext (det_maximalUnipotentMatrix_eq_one n s _)
    rw [hdet, map_one]⟩

/-- `adelicUnipNormOne hsn` sends `0` to `1`. -/
@[simp]
theorem adelicUnipNormOne_zero {F : Type*} [Field F] [NumberField F] {n s : ℕ}
    (hsn : s ≤ n) : adelicUnipNormOne (F := F) hsn 0 = 1 :=
  Subtype.ext (twoBlockUnipotentGL_zero hsn)

private lemma adelicUnipNormOne_add_gu {F : Type*} [Field F] [NumberField F] {n s : ℕ}
    (hsn : s ≤ n) (X Y : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) :
    adelicUnipNormOne hsn (X + Y) = adelicUnipNormOne hsn X * adelicUnipNormOne hsn Y :=
  Subtype.ext (twoBlockUnipotentGL_add hsn X Y)

private lemma adelicUnipNormOne_neg_gu {F : Type*} [Field F] [NumberField F] {n s : ℕ}
    (hsn : s ≤ n) (X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) :
    adelicUnipNormOne hsn (-X) = (adelicUnipNormOne hsn X)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← adelicUnipNormOne_add_gu, neg_add_cancel, adelicUnipNormOne_zero]

private lemma continuous_adelicUnipNormOne_gu {F : Type*} [Field F] [NumberField F] {n s : ℕ}
    (hsn : s ≤ n) : Continuous (adelicUnipNormOne (F := F) hsn) :=
  (continuous_twoBlockUnipotentGL hsn).subtype_mk _

/-- Rational standard maximal `(s, n - s)` parabolic subgroup inside `adelicNormOneGL F n`. -/
@[expose] def ratParabolicNormOne (F : Type*) [Field F] [NumberField F] {n : ℕ} (s : ℕ) :
    Subgroup (adelicNormOneGL F n) :=
  ((maximalParabolicSubgroup n s F).map
    (rationalGLHom (𝓞 F) F n)).comap (adelicNormOneGL F n).subtype

lemma ratParabolicNormOne_le_gu (F : Type*) [Field F] [NumberField F] {n : ℕ} (s : ℕ) :
    ratParabolicNormOne F (n := n) s ≤ rationalNormOneGL F n :=
  fun _ ⟨p₀, _, hp₀⟩ ↦ mem_rationalNormOneGL_iff.mpr ⟨p₀, hp₀.symm⟩

/-- Rational `(s, n - s)` unipotent radical subgroup inside `adelicNormOneGL F n`. -/
@[expose] def ratUnipNormOne (F : Type*) [Field F] [NumberField F] {n s : ℕ} (hsn : s ≤ n) :
    Subgroup (adelicNormOneGL F n) where
  carrier := { g₁ | ∃ q : Fin s × Fin (n - s) → F,
    g₁ = adelicUnipNormOne hsn (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q p)) }
  one_mem' := ⟨0, by
    rw [show (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) ((0 : Fin s × Fin (n - s) → F) p)) = 0 from
      funext fun _ ↦ map_zero _, adelicUnipNormOne_zero]⟩
  mul_mem' := by rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, by
    rw [← adelicUnipNormOne_add_gu]; congr 1; funext p; rw [Pi.add_apply, Pi.add_apply, map_add]⟩
  inv_mem' := by rintro _ ⟨q, rfl⟩; exact ⟨-q, by
    rw [← adelicUnipNormOne_neg_gu]; congr 1; funext p; rw [Pi.neg_apply, Pi.neg_apply, map_neg]⟩

private lemma ratUnipNormOne_le_parabolic_gu (F : Type*) [Field F] [NumberField F] {n s : ℕ}
    (hsn : s ≤ n) : ratUnipNormOne F hsn ≤ ratParabolicNormOne F s := by
  rintro _ ⟨q, rfl⟩; refine ⟨twoBlockUnipotentGL hsn q, ?_, ?_⟩
  · rw [twoBlockUnipotentGL_eq_maximalUnipotentUnit_gu hsn q]
    exact maximalUnipotentSubgroup_le_maximalParabolicSubgroup n s F
      (maximalUnipotentUnit_mem_maximalUnipotentSubgroup n s _)
  · apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change algebraMap F (AdeleRing (𝓞 F) F) ((twoBlockUnipotentGL hsn q).val i j) =
      (twoBlockUnipotentGL hsn (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q p))).val i j
    rw [twoBlockUnipotentGL_val_apply, twoBlockUnipotentGL_val_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.1 < s <;> [simp [hi, show ¬ (s ≤ i.1) by omega]; simp [hi]]
    · simp only [hij, ↓reduceIte, zero_add]
      by_cases hi : i.1 < s <;> [by_cases hj : s ≤ j.1 <;> simp [hi, hj]; simp [hi]]

private lemma conj_adelicUnip_by_ratParabolic_gu {F : Type*} [Field F] [NumberField F] {n s : ℕ}
    (hsn : s ≤ n) {p₁ : adelicNormOneGL F n} (hp₁ : p₁ ∈ ratParabolicNormOne F s)
    (X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) :
    ∃ Y : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F,
      p₁ * adelicUnipNormOne hsn X * p₁⁻¹ = adelicUnipNormOne hsn Y := by
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := hp₁; have hp₀' := mem_maximalParabolicSubgroup_iff.mp hp₀
  have hp_ad : p₁.1 ∈ maximalParabolicSubgroup n s (AdeleRing (𝓞 F) F) :=
    mem_maximalParabolicSubgroup_iff.mpr fun i j hi hj ↦ by
      rw [show p₁.1 = rationalGLHom (𝓞 F) F n p₀ from hp₀_eq.symm]
      change algebraMap F (AdeleRing (𝓞 F) F) (p₀.val i j) = 0; rw [hp₀' i j hi hj, map_zero]
  have hu_ad : (adelicUnipNormOne hsn X).1 ∈ maximalUnipotentSubgroup n s (AdeleRing (𝓞 F) F) := by
    change twoBlockUnipotentGL hsn X ∈ _; rw [twoBlockUnipotentGL_eq_maximalUnipotentUnit_gu hsn X]
    exact maximalUnipotentUnit_mem_maximalUnipotentSubgroup n s _
  obtain ⟨B, hB⟩ := (mem_maximalUnipotentSubgroup_iff_exists_matrix _).mp
    (conj_mem_maximalUnipotentSubgroup hp_ad hu_ad)
  let Y : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F := fun (a, b) ↦
    B ⟨⟨a.1, lt_of_lt_of_le a.2 hsn⟩, a.2⟩ ⟨⟨s + b.1, by have := b.2; omega⟩, Nat.le_add_right _ _⟩
  refine ⟨Y, Subtype.ext ?_⟩
  change p₁.1 * (adelicUnipNormOne hsn X).1 * p₁.1⁻¹ = twoBlockUnipotentGL hsn Y
  rw [← hB, twoBlockUnipotentGL_eq_maximalUnipotentUnit_gu hsn Y]; congr 1; ext i j
  exact congrArg₂ B (Subtype.ext (Fin.ext rfl))
    (Subtype.ext (Fin.ext (by dsimp only; have := j.2; omega)))

/-- Borel-measurable left-`U_s(𝔸_F)`-invariant partition of unity over `U_s(F) \ P_s(F)`. -/
theorem exists_unipotent_parabolic_partition (F : Type*) [Field F] [NumberField F]
    {n s : ℕ} (hsn : s ≤ n) :
    let G₁ := adelicNormOneGL F n
    let P_s := ratParabolicNormOne F (n := n) s
    let Γ_UP := (ratUnipNormOne F hsn).subgroupOf P_s
    ∃ W : G₁ → ℝ,
      @Measurable G₁ ℝ (borel G₁) _ W ∧ (∀ g₁, 0 ≤ W g₁) ∧
      (∀ (X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) (g₁ : G₁),
        W (adelicUnipNormOne hsn X * g₁) = W g₁) ∧
      (∀ g₁ : G₁, HasSum (fun c : RightCosetQuotient Γ_UP ↦
        leftCosetEval Γ_UP (fun p : P_s ↦ W ((p : G₁) * g₁)) c) 1) := by
  let G₁ := adelicNormOneGL F n; let P_s := ratParabolicNormOne F (n := n) s
  let Γ_U := ratUnipNormOne F hsn; let Γ_UP := Γ_U.subgroupOf P_s
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : LocallyCompactSpace G₁ := (isClosed_adelicNormOneGL F n).locallyCompactSpace
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology (rationalNormOneGL F n) := discreteTopology_rationalNormOneGL F n
  have hPs_le : P_s ≤ rationalNormOneGL F n := ratParabolicNormOne_le_gu F s
  have _ : SecondCountableTopology P_s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology P_s :=
    DiscreteTopology.of_continuous_injective
      (f := fun p : P_s ↦ (⟨p.1, hPs_le p.2⟩ : rationalNormOneGL F n))
      (continuous_subtype_val.subtype_mk _) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  have _ : Countable P_s := countable_of_discrete_gu P_s
  have _ : Countable (RightCosetQuotient Γ_UP) := Quotient.countable
  choose Ka hKa_comp hKa_nhds using fun a : AdeleRing (𝓞 F) F ↦ exists_compact_mem_nhds a
  obtain ⟨t_a, ht_a⟩ := isCompact_univ.elim_finite_subcover
    (fun a : AdeleRing (𝓞 F) F ↦ (QuotientAddGroup.mk : _ → AdelicAddQuotient F) '' interior (Ka a))
    (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior)
    (fun z _ ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep z
      exact Set.mem_iUnion.mpr ⟨a, a, mem_interior_iff_mem_nhds.mpr (hKa_nhds a), rfl⟩)
  let C_ad : Set (AdeleRing (𝓞 F) F) := ⋃ a ∈ t_a, Ka a
  have hCad_comp : IsCompact C_ad := t_a.finite_toSet.isCompact_biUnion fun a _ ↦ hKa_comp a
  have hCad_cov : ∀ a : AdeleRing (𝓞 F) F, ∃ q : F, ∃ c ∈ C_ad,
      a = algebraMap F (AdeleRing (𝓞 F) F) q + c := fun a ↦ by
    obtain ⟨a₀, ha₀_t, c, hc_int, hc_eq⟩ :=
      Set.mem_iUnion₂.mp (ht_a (Set.mem_univ (QuotientAddGroup.mk a)))
    obtain ⟨q, hq⟩ := QuotientAddGroup.eq.mp hc_eq
    exact ⟨q, c, Set.mem_biUnion ha₀_t (interior_subset hc_int), by
      calc a = (-c + a) + c := by abel
        _ = algebraMap F _ q + c := by rw [← hq]⟩
  let Ω_U : Set G₁ := adelicUnipNormOne hsn '' (Set.univ.pi fun _ ↦ C_ad)
  have hΩU_comp : IsCompact Ω_U :=
    (isCompact_univ_pi fun _ ↦ hCad_comp).image (continuous_adelicUnipNormOne_gu hsn)
  have hU_decomp : ∀ X, ∃ γ_u ∈ Γ_U, ∃ ω_u ∈ Ω_U, adelicUnipNormOne hsn X = γ_u * ω_u :=
    fun X ↦ by
      choose q_p c_p hc_p hX_p using fun p ↦ hCad_cov (X p)
      exact ⟨adelicUnipNormOne hsn (fun p ↦ algebraMap F _ (q_p p)), ⟨q_p, rfl⟩,
        adelicUnipNormOne hsn c_p, ⟨c_p, fun p _ ↦ hc_p p, rfl⟩,
        by rw [← adelicUnipNormOne_add_gu]; congr 1; exact funext hX_p⟩
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G₁)
  let O_at : G₁ → Set G₁ := fun x ↦ (· * x) '' interior K₀
  have hO_at_open : ∀ x, IsOpen (O_at x) :=
    fun x ↦ (Homeomorph.mulRight x).isOpenMap _ isOpen_interior
  obtain ⟨Sc, hSc_cnt, hSc_cov⟩ := TopologicalSpace.isOpen_iUnion_countable O_at hO_at_open
  have hSc_univ : (⋃ x ∈ Sc, O_at x) = Set.univ := hSc_cov.trans (Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨x, 1, mem_interior_iff_mem_nhds.mpr hK₀_nhds, one_mul x⟩)
  have hSc_ne : Sc.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by
    have hm : (1 : G₁) ∈ ⋃ x ∈ (∅ : Set G₁), O_at x := (he ▸ hSc_univ) ▸ Set.mem_univ 1; simp at hm
  obtain ⟨xs, rfl⟩ := hSc_cnt.exists_eq_range hSc_ne
  let V : ℕ → Set G₁ := fun m ↦
    ⋃ X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F, (adelicUnipNormOne hsn X * ·) '' O_at (xs m)
  have hV_open : ∀ m, IsOpen (V m) :=
    fun m ↦ isOpen_iUnion fun _ ↦ (Homeomorph.mulLeft _).isOpenMap _ (hO_at_open _)
  have hV_unip : ∀ m X (y : G₁), adelicUnipNormOne hsn X * y ∈ V m ↔ y ∈ V m := fun m X y ↦
    ⟨fun ⟨_, ⟨X', rfl⟩, z, hz, hzy⟩ ↦ Set.mem_iUnion.mpr ⟨-X + X', z, hz, by
        dsimp only at hzy ⊢; rw [adelicUnipNormOne_add_gu, adelicUnipNormOne_neg_gu, mul_assoc]
        exact (eq_inv_mul_of_mul_eq hzy.symm).symm⟩,
     fun ⟨_, ⟨X', rfl⟩, z, hz, hzy⟩ ↦ Set.mem_iUnion.mpr ⟨X + X', z, hz, by
        dsimp only at hzy ⊢; rw [adelicUnipNormOne_add_gu, mul_assoc, hzy]⟩⟩
  have hV_ind_unip : ∀ m X (y : G₁),
      (V m).indicator (1 : G₁ → ℝ) (adelicUnipNormOne hsn X * y) = (V m).indicator 1 y := by
    intro m X y; by_cases hy : y ∈ V m
    · rw [Set.indicator_of_mem ((hV_unip m X y).mpr hy), Set.indicator_of_mem hy]; rfl
    · rw [Set.indicator_of_notMem (mt (hV_unip m X y).mp hy), Set.indicator_of_notMem hy]
  have hV_conj : ∀ m (p : P_s) X (g₁ : G₁),
      (V m).indicator (1 : G₁ → ℝ) ((p : G₁) * (adelicUnipNormOne hsn X * g₁)) =
        (V m).indicator (1 : G₁ → ℝ) ((p : G₁) * g₁) := fun m p X g₁ ↦ by
    obtain ⟨Y, hY⟩ := conj_adelicUnip_by_ratParabolic_gu hsn p.2 X
    rw [show (p : G₁) * (adelicUnipNormOne hsn X * g₁) =
      adelicUnipNormOne hsn Y * ((p : G₁) * g₁) by rw [← hY]; group, hV_ind_unip]
  have hV_inv_ΓUP : ∀ m (g₁ : G₁),
      IsLeftSubgroupInvariant Γ_UP (fun p : P_s ↦ (V m).indicator (1 : G₁ → ℝ) ((p : G₁) * g₁)) :=
    fun m g₁ u ⟨_, hq⟩ p ↦ by
      dsimp only; rw [Subgroup.coe_mul, mul_assoc, show ((u : P_s) : G₁) = _ from hq, hV_ind_unip]
  have hsupp_fin : ∀ m (g₁ : G₁), (Function.support fun c : RightCosetQuotient Γ_UP ↦
      leftCosetEval Γ_UP
        (fun p : P_s ↦ (V m).indicator (1 : G₁ → ℝ) ((p : G₁) * g₁)) c).Finite := by
    intro m g₁; let K_m : Set G₁ := (· * xs m) '' K₀
    have hCt_comp : IsCompact ((fun r : (G₁ × G₁) × G₁ ↦ r.1.1 * r.1.2 * r.2) ''
        ((Ω_U ×ˢ K_m) ×ˢ {g₁⁻¹})) :=
      ((hΩU_comp.prod (hK₀_comp.image (continuous_id.mul continuous_const))).prod
        isCompact_singleton).image (((continuous_fst.comp continuous_fst).mul
          (continuous_snd.comp continuous_fst)).mul continuous_snd)
    refine ((finite_inter_compact_of_discrete_gu P_s hCt_comp).image
        (Quotient.mk (QuotientGroup.rightRel Γ_UP))).subset fun c hc ↦ ?_
    obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    rw [Function.mem_support, leftCosetEval_mk (hV_inv_ΓUP m g₁)] at hc
    have hpV : (p : G₁) * g₁ ∈ V m := by by_contra hn; exact hc (Set.indicator_of_notMem hn _)
    obtain ⟨X, y, hyO, hy_eq⟩ := Set.mem_iUnion.mp hpV; dsimp only at hy_eq
    obtain ⟨γ_u, hγ_u, ω_u, hω_u, hX_fac⟩ := hU_decomp X
    let u_P : P_s := ⟨γ_u⁻¹, ratUnipNormOne_le_parabolic_gu F hsn (Γ_U.inv_mem hγ_u)⟩
    refine ⟨u_P * p, ?_, Quotient.sound ?_⟩
    · rw [Set.mem_ofPred_eq, Subgroup.coe_mul]
      have heq : γ_u⁻¹ * (p : G₁) = ω_u * y * g₁⁻¹ := by
        have h1 : γ_u * (ω_u * y) = (p : G₁) * g₁ := by rw [← mul_assoc, ← hX_fac, hy_eq]
        calc γ_u⁻¹ * (p : G₁) = γ_u⁻¹ * ((p : G₁) * g₁) * g₁⁻¹ := by group
          _ = ω_u * y * g₁⁻¹ := by rw [← h1]; group
      change γ_u⁻¹ * (p : G₁) ∈ _; rw [heq]
      exact ⟨((ω_u, y), g₁⁻¹), ⟨⟨hω_u, Set.image_mono interior_subset hyO⟩, rfl⟩, rfl⟩
    · rw [(rightRel_subgroupOf_iff_gu P_s Γ_U (u_P * p) p), Subgroup.coe_mul,
        show (p : G₁) * ((u_P : G₁) * (p : G₁))⁻¹ = (u_P : G₁)⁻¹ by group]
      change (γ_u⁻¹)⁻¹ ∈ Γ_U; rw [inv_inv]; exact hγ_u
  let S_m : ℕ → G₁ → ℝ := fun m g₁ ↦ ∑' c : RightCosetQuotient Γ_UP,
    leftCosetEval Γ_UP (fun p : P_s ↦ (V m).indicator (1 : G₁ → ℝ) ((p : G₁) * g₁)) c
  have hSm_meas : ∀ m, Measurable (S_m m) := fun m ↦ Measurable.tsum fun c ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    rw [show (fun g₁ ↦ leftCosetEval Γ_UP
        (fun q : P_s ↦ (V m).indicator (1 : G₁ → ℝ) ((q : G₁) * g₁)) (Quotient.mk _ p)) =
      fun g₁ ↦ (V m).indicator 1 ((p : G₁) * g₁) from
      funext fun g₁ ↦ leftCosetEval_mk (hV_inv_ΓUP m g₁) p]
    exact (Measurable.indicator measurable_const (hV_open m).measurableSet).comp
      (continuous_const.mul continuous_id).measurable
  have hSm_unip : ∀ m X g₁, S_m m (adelicUnipNormOne hsn X * g₁) = S_m m g₁ :=
    fun m X g₁ ↦ tsum_congr fun c ↦ by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk (hV_inv_ΓUP m _), leftCosetEval_mk (hV_inv_ΓUP m _), hV_conj]
  have hSm_Ps : ∀ m (p₀ : P_s) g₁, S_m m ((p₀ : G₁) * g₁) = S_m m g₁ := fun m p₀ g₁ ↦ by
    dsimp only [S_m]; conv_rhs => rw [← (rightMulCoset_equiv_gu p₀).tsum_eq]
    refine tsum_congr fun c ↦ ?_; obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    change _ = leftCosetEval _ _ (rightMulCoset _ p₀ (Quotient.mk _ p))
    rw [rightMulCoset_mk, leftCosetEval_mk (hV_inv_ΓUP m _), leftCosetEval_mk (hV_inv_ΓUP m _)]
    change (V m).indicator 1 ((p : G₁) * ((p₀ : G₁) * g₁)) =
      (V m).indicator 1 (((p : G₁) * (p₀ : G₁)) * g₁); rw [mul_assoc]
  let U_m : ℕ → Set G₁ := fun m ↦ {g₁ | 0 < S_m m g₁}
  have hUm_cov : ∀ g₁ : G₁, ∃ m, g₁ ∈ U_m m := fun g₁ ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp (hSc_univ ▸ Set.mem_univ g₁)
    have hgV : g₁ ∈ V m :=
      Set.mem_iUnion.mpr ⟨0, g₁, hx, by dsimp only; rw [adelicUnipNormOne_zero, one_mul]⟩
    refine ⟨m, show 0 < S_m m g₁ from zero_lt_one.trans_le ?_⟩
    have h1 := (summable_of_finite_support_gu (hsupp_fin m g₁)).le_tsum (Quotient.mk _ (1 : P_s))
      fun c _ ↦ by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep c; rw [leftCosetEval_mk (hV_inv_ΓUP m g₁)]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rwa [leftCosetEval_mk (hV_inv_ΓUP m g₁), Subgroup.coe_one, one_mul,
      Set.indicator_of_mem hgV, Pi.one_apply] at h1
  let A_m : ℕ → Set G₁ := fun m ↦ U_m m \ ⋃ k ∈ Finset.range m, U_m k
  have hAm_meas : ∀ m, MeasurableSet (A_m m) := fun m ↦
    (measurableSet_lt measurable_const (hSm_meas m)).diff
      (Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_lt measurable_const (hSm_meas k))
  have hAm_disj : Pairwise (Disjoint on A_m) :=
    fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun y h₁ h₂ ↦ by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact h₂.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) h₁.1)
      · exact hne rfl
      · exact h₁.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) h₂.1)
  have hUm_Ps : ∀ k (p : P_s) (g₁ : G₁), (p : G₁) * g₁ ∈ U_m k ↔ g₁ ∈ U_m k :=
    fun k p g₁ ↦ by change 0 < S_m k ((p : G₁) * g₁) ↔ 0 < S_m k g₁; rw [hSm_Ps]
  have hAm_Ps : ∀ m (p : P_s) (g₁ : G₁), (p : G₁) * g₁ ∈ A_m m ↔ g₁ ∈ A_m m :=
    fun m p g₁ ↦ by simp only [A_m, Set.mem_sdiff, Set.mem_iUnion, hUm_Ps]
  have hUm_unip : ∀ k X (g₁ : G₁), adelicUnipNormOne hsn X * g₁ ∈ U_m k ↔ g₁ ∈ U_m k :=
    fun k X g₁ ↦ by change 0 < S_m k (adelicUnipNormOne hsn X * g₁) ↔ 0 < S_m k g₁; rw [hSm_unip]
  have hAm_unip : ∀ m X (g₁ : G₁), adelicUnipNormOne hsn X * g₁ ∈ A_m m ↔ g₁ ∈ A_m m :=
    fun m X g₁ ↦ by simp only [A_m, Set.mem_sdiff, Set.mem_iUnion, hUm_unip]
  let W : G₁ → ℝ := fun y ↦ ∑' m : ℕ,
    (A_m m).indicator (fun z ↦ (V m).indicator (1 : G₁ → ℝ) z / S_m m z) y
  have hW_at : ∀ {m₀ y}, y ∈ A_m m₀ → W y = (V m₀).indicator 1 y / S_m m₀ y := fun {m₀ y} hy ↦ by
    dsimp only [W]; rw [tsum_eq_single m₀]; · exact Set.indicator_of_mem hy _
    · exact fun m hm ↦ Set.indicator_of_notMem (Set.disjoint_left.mp (hAm_disj hm.symm) hy) _
  classical
  have hm_mem : ∀ y : G₁, y ∈ A_m (Nat.find (hUm_cov y)) := fun y ↦
    ⟨Nat.find_spec (hUm_cov y), by
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      exact fun k hk ↦ Nat.find_min (hUm_cov y) hk⟩
  refine ⟨W, Measurable.tsum fun m ↦ Measurable.indicator
    ((Measurable.indicator measurable_const (hV_open m).measurableSet).div (hSm_meas m))
    (hAm_meas m), fun y ↦ ?_, fun X y ↦ ?_, fun g₁ ↦ ?_⟩
  · rw [hW_at (hm_mem y)]
    exact div_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) (hm_mem y).1.le
  · rw [hW_at ((hAm_unip _ X y).mpr (hm_mem y)), hW_at (hm_mem y), hSm_unip, hV_ind_unip]
  · let m₀ := Nat.find (hUm_cov g₁); have hgm₀ := hm_mem g₁
    have hW_inv_c : IsLeftSubgroupInvariant Γ_UP (fun p : P_s ↦ W ((p : G₁) * g₁)) :=
      fun u ⟨_, hq⟩ p ↦ by
        dsimp only; rw [hW_at ((hAm_Ps m₀ (u * p) g₁).mpr hgm₀), hW_at ((hAm_Ps m₀ p g₁).mpr hgm₀),
          Subgroup.coe_mul, mul_assoc, show ((u : P_s) : G₁) = _ from hq, hSm_unip, hSm_Ps,
          hV_ind_unip]
    have hterm_eq : (fun c : RightCosetQuotient Γ_UP ↦
        leftCosetEval Γ_UP (fun p : P_s ↦ W ((p : G₁) * g₁)) c) =
        fun c ↦ leftCosetEval Γ_UP (fun p : P_s ↦
          (V m₀).indicator (1 : G₁ → ℝ) ((p : G₁) * g₁)) c / S_m m₀ g₁ := funext fun c ↦ by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk hW_inv_c, leftCosetEval_mk (hV_inv_ΓUP m₀ g₁),
        hW_at ((hAm_Ps m₀ p g₁).mpr hgm₀), hSm_Ps]
    have hsum_Sm : HasSum (fun c : RightCosetQuotient Γ_UP ↦
        leftCosetEval Γ_UP (fun p : P_s ↦ (V m₀).indicator (1 : G₁ → ℝ) ((p : G₁) * g₁)) c)
        (S_m m₀ g₁) := (summable_of_finite_support_gu (hsupp_fin m₀ g₁)).hasSum
    rw [hterm_eq]
    simpa only [div_self (show 0 < S_m m₀ g₁ from hgm₀.1).ne'] using hsum_Sm.div_const (S_m m₀ g₁)

private lemma continuous_mul_sub_gu {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} (H : Subgroup (GL (Fin n) R)) :
    Continuous (fun p : H × H ↦ p.1 * p.2) :=
  ((continuous_mul_gl (R := R) (n := n)).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private lemma continuous_mul_sub_gu_comp {X R : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} (H : Subgroup (GL (Fin n) R))
    {f g : X → H} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) :=
  (continuous_mul_sub_gu H).comp (hf.prodMk hg)

private lemma isQuotientMap_prodMap_quot_mk_gu {X X' Y : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] {s : Setoid Y}
    {f : X → X'} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hq_open : IsOpenMap (Quotient.mk s)) :
    Topology.IsQuotientMap (Prod.map f (Quotient.mk s)) :=
  (hf_open.prodMap hq_open).isQuotientMap
    (hf_cont.prodMap continuous_quot_mk)
    (hf_surj.prodMap Quotient.exists_rep)

private lemma continuous_slice_left_gu {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F_fn : X → Y → Z} (hc : Continuous (Function.uncurry F_fn)) (x₀ : X) :
    Continuous (F_fn x₀) :=
  hc.comp ((continuous_const (y := x₀)).prodMk continuous_id)

private lemma gu_grp_conj_ba {G : Type*} [Group G] (u b a : G) :
    (u * b) * (u * a)⁻¹ = u * (b * a⁻¹) * u⁻¹ := by group

private lemma gu_grp_mul_inv_right {G : Type*} [Group G] (u v g : G) :
    (u * g) * (v * g)⁻¹ = u * v⁻¹ := by group

private lemma unip_coset_integral_eq_zero_gu {F : Type*} [Field F] [NumberField F]
    {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) (x : Set.Ioi (0 : ℝ))
    {c_wt : adelicNormOneGL F n → ℂ}
    (hc_unip : ∀ (X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) (g₁ : adelicNormOneGL F n),
      c_wt (adelicUnipNormOne hsn.le X * g₁) = c_wt g₁)
    (hHU_meas : @Measurable (adelicNormOneGL F n) ℂ (borel _) _
      (fun g₁ ↦ c_wt g₁ * φ (adelicRadialSection F n x * g₁.1)))
    (hHU_inv : IsLeftSubgroupInvariant (ratUnipNormOne F hsn.le)
      (fun g₁ ↦ c_wt g₁ * φ (adelicRadialSection F n x * g₁.1))) :
    let _ : MeasurableSpace (RightCosetQuotient (ratUnipNormOne F hsn.le)) :=
      borel (RightCosetQuotient (ratUnipNormOne F hsn.le))
    ∀ (μ_ΓU : Measure (RightCosetQuotient (ratUnipNormOne F hsn.le))),
      Measure.IsOpenPosMeasure μ_ΓU →
      (∀ K : Set (RightCosetQuotient (ratUnipNormOne F hsn.le)), IsCompact K → μ_ΓU K < ⊤) →
      IsRightInvariantCosetMeasure (ratUnipNormOne F hsn.le) μ_ΓU →
      Integrable (leftCosetEval (ratUnipNormOne F hsn.le)
        (fun g₁ ↦ c_wt g₁ * φ (adelicRadialSection F n x * g₁.1))) μ_ΓU →
      (∫ w, leftCosetEval (ratUnipNormOne F hsn.le)
        (fun g₁ ↦ c_wt g₁ * φ (adelicRadialSection F n x * g₁.1)) w ∂μ_ΓU) = 0 := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n; set Γ_U := ratUnipNormOne F hsn.le
  set H_U : G₁ → ℂ := fun g₁ ↦ c_wt g₁ * φ (adelicRadialSection F n x * g₁.1)
  dsimp only; intro μ_ΓU hpos_ΓU hloc_ΓU hinv_ΓU hHU_int_ΓU
  let _ : MeasurableSpace (RightCosetQuotient Γ_U) := borel (RightCosetQuotient Γ_U)
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  have _ : BorelSpace (RightCosetQuotient Γ_U) := ⟨rfl⟩
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  have _ : Measure.IsOpenPosMeasure μ_ΓU := hpos_ΓU
  have _ : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : LocallyCompactSpace G₁ := (isClosed_adelicNormOneGL F n).locallyCompactSpace
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  have hΓU_le : Γ_U ≤ Λ₁ :=
    (ratUnipNormOne_le_parabolic_gu F hsn.le).trans (ratParabolicNormOne_le_gu F s)
  have _ : DiscreteTopology Γ_U :=
    DiscreteTopology.of_continuous_injective (f := fun u : Γ_U ↦ (⟨u.1, hΓU_le u.2⟩ : Λ₁))
      (continuous_subtype_val.subtype_mk _) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  let Q_U := Fin s × Fin (n - s) → AdelicAddQuotient F
  have _ : SecondCountableTopology (AdelicAddQuotient F) := by
    have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
    exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : SecondCountableTopology (RightCosetQuotient Γ_U) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_rightCosetQuotient Γ_U
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  let μ_QU : Measure Q_U := Measure.pi fun _ ↦ adelicAddQuotientProbMeasure F
  have _ : IsProbabilityMeasure μ_QU := inferInstance; let πΓ : G₁ → RightCosetQuotient Γ_U :=
    Quotient.mk (QuotientGroup.rightRel Γ_U)
  let actU : Q_U → RightCosetQuotient Γ_U → RightCosetQuotient Γ_U := fun q w ↦
    Quotient.liftOn w (fun g₁ ↦ πΓ (adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)) * g₁))
      fun a b hab ↦ Quotient.sound <| by
        obtain ⟨r_ab, hr_ab⟩ :=
          QuotientGroup.rightRel_apply.mp (hab : QuotientGroup.rightRel Γ_U a b)
        refine QuotientGroup.rightRel_apply.mpr ⟨r_ab, ?_⟩
        have hc : adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)) *
            adelicUnipNormOne hsn.le (fun p ↦ algebraMap F _ (r_ab p)) =
            adelicUnipNormOne hsn.le (fun p ↦ algebraMap F _ (r_ab p)) *
            adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)) := by
          rw [← adelicUnipNormOne_add_gu, ← adelicUnipNormOne_add_gu, add_comm]
        calc (adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)) * b) *
              (adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)) * a)⁻¹
            = adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)) * (b * a⁻¹) *
                (adelicUnipNormOne hsn.le (fun p ↦ Quotient.out (q p)))⁻¹ := gu_grp_conj_ba _ _ _
          _ = adelicUnipNormOne hsn.le (fun p ↦ algebraMap F _ (r_ab p)) := by
                rw [hr_ab, hc, mul_inv_cancel_right]
  have hactU_mk : ∀ X g₁, actU (fun p ↦ QuotientAddGroup.mk (X p)) (πΓ g₁) =
      πΓ (adelicUnipNormOne hsn.le X * g₁) := fun X g₁ ↦ Quotient.sound <| by
    have hex_r : ∀ p, ∃ r_p : F,
        X p - Quotient.out (QuotientAddGroup.mk (X p) : AdelicAddQuotient F) =
          algebraMap F (AdeleRing (𝓞 F) F) r_p := fun p ↦ by
      have hm : -Quotient.out (QuotientAddGroup.mk (X p) : AdelicAddQuotient F) + X p ∈
          AdeleRing.principalSubgroup (𝓞 F) F := QuotientAddGroup.eq.mp
        (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (X p) : AdelicAddQuotient F))
      obtain ⟨r_p, hr_p⟩ := hm
      exact ⟨r_p, by
        calc X p - Quotient.out (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)
            = -Quotient.out (QuotientAddGroup.mk (X p) : AdelicAddQuotient F) + X p := by abel
          _ = algebraMap F (AdeleRing (𝓞 F) F) r_p := hr_p.symm⟩
    choose r_vec hr_vec using hex_r
    refine QuotientGroup.rightRel_apply.mpr ⟨r_vec, ?_⟩
    let X_out : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F :=
      fun p ↦ Quotient.out (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)
    calc (adelicUnipNormOne hsn.le X * g₁) * (adelicUnipNormOne hsn.le X_out * g₁)⁻¹
        = adelicUnipNormOne hsn.le (X + -X_out) := by
          rw [gu_grp_mul_inv_right,
            ← adelicUnipNormOne_neg_gu, ← adelicUnipNormOne_add_gu]
      _ = adelicUnipNormOne hsn.le (fun p ↦ algebraMap F _ (r_vec p)) := by
          congr 1; funext p; rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, hr_vec p]
  have hactU_add : ∀ q₁ q₂ w, actU (q₁ + q₂) w = actU q₁ (actU q₂ w) := fun q₁ q₂ w ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep w
    let X₁ := fun p ↦ Quotient.out (q₁ p); let X₂ := fun p ↦ Quotient.out (q₂ p)
    have hq₁ : q₁ = fun p ↦ QuotientAddGroup.mk (X₁ p) :=
      funext fun p ↦ (QuotientAddGroup.out_eq' (q₁ p)).symm
    have hq₂ : q₂ = fun p ↦ QuotientAddGroup.mk (X₂ p) :=
      funext fun p ↦ (QuotientAddGroup.out_eq' (q₂ p)).symm
    have hq₁₂ : q₁ + q₂ = fun p ↦ QuotientAddGroup.mk ((X₁ + X₂) p) := funext fun p ↦ by
      rw [Pi.add_apply, Pi.add_apply, QuotientAddGroup.mk_add, congrFun hq₁ p, congrFun hq₂ p]
    rw [hq₁₂, hactU_mk, adelicUnipNormOne_add_gu, mul_assoc]
    conv_rhs => rw [hq₂, hactU_mk, hq₁, hactU_mk]
  have hactU_zero : ∀ w, actU 0 w = w := fun w ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep w
    have hz : (0 : Q_U) = fun p ↦ (QuotientAddGroup.mk
        ((0 : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) p) : AdelicAddQuotient F) :=
      funext fun _ ↦ (QuotientAddGroup.mk_zero (AdeleRing.principalSubgroup (𝓞 F) F)).symm
    rw [hz, hactU_mk, adelicUnipNormOne_zero, one_mul]
  have hactU_cont : Continuous (Function.uncurry actU) := by
    let πQ : (Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) → Q_U :=
      fun X p ↦ QuotientAddGroup.mk (X p)
    have hopen_pi : IsOpenMap πQ := by
      intro U hU; rw [isOpen_pi_iff] at hU ⊢; rintro _ ⟨X, hXU, rfl⟩
      obtain ⟨J, V_p, hVp, hbox⟩ := hU X hXU
      refine ⟨J, fun p ↦ QuotientAddGroup.mk '' V_p p, fun p hp ↦
        ⟨QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ (hVp p hp).1, ⟨X p, (hVp p hp).2, rfl⟩⟩,
        fun q' hq' ↦ ?_⟩
      have hex_y : ∀ p, ∃ y_p : AdeleRing (𝓞 F) F,
          (p ∈ J → y_p ∈ V_p p) ∧ (QuotientAddGroup.mk y_p : AdelicAddQuotient F) = q' p :=
        fun p ↦ by
          by_cases hp : p ∈ J
          · obtain ⟨y_p, hy_p, hy_e⟩ := hq' p hp; exact ⟨y_p, fun _ ↦ hy_p, hy_e⟩
          · exact ⟨Quotient.out (q' p), fun h ↦ absurd h hp, QuotientAddGroup.out_eq' (q' p)⟩
      choose y_v hy_in hy_mk using hex_y
      exact ⟨y_v, hbox fun p hp ↦ hy_in p hp, funext hy_mk⟩
    have hcont_pi : Continuous πQ :=
      continuous_pi fun p ↦ continuous_quot_mk.comp (continuous_apply p)
    have hsurj_pi : Function.Surjective πQ :=
      fun q ↦ ⟨fun p ↦ Quotient.out (q p), funext fun p ↦ QuotientAddGroup.out_eq' (q p)⟩
    have hq_prod := isQuotientMap_prodMap_quot_mk_gu hopen_pi hcont_pi hsurj_pi
      (AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Γ_U)
    have hcomp_act : Function.uncurry actU ∘ Prod.map πQ πΓ =
        fun r ↦ πΓ (adelicUnipNormOne hsn.le r.1 * r.2) := funext fun ⟨X, g₁⟩ ↦ hactU_mk X g₁
    rw [hq_prod.continuous_iff, hcomp_act]
    exact continuous_quot_mk.comp
      (continuous_mul_sub_gu_comp (adelicNormOneGL F n)
        ((continuous_adelicUnipNormOne_gu hsn.le).comp continuous_fst) continuous_snd)
  have hactU_c : ∀ q₀ : Q_U, Continuous (actU q₀) :=
    fun q₀ ↦ continuous_slice_left_gu hactU_cont q₀
  have hactU_mp : ∀ q : Q_U, Measure.map (actU q) μ_ΓU = μ_ΓU := fun q ↦ by
    let h_q : RightCosetQuotient Γ_U ≃ₜ RightCosetQuotient Γ_U :=
      { toFun := actU q, invFun := actU (-q)
        left_inv := fun w ↦ by rw [← hactU_add, neg_add_cancel, hactU_zero]
        right_inv := fun w ↦ by rw [← hactU_add, add_neg_cancel, hactU_zero]
        continuous_toFun := hactU_c q, continuous_invFun := hactU_c (-q) }
    let μ_q := Measure.map h_q μ_ΓU
    have hpos_q : Measure.IsOpenPosMeasure μ_q := ⟨fun O hO hOne ↦ by
      rw [Measure.map_apply h_q.continuous.measurable hO.measurableSet]
      exact ((hO.preimage h_q.continuous).measure_pos μ_ΓU (hOne.preimage h_q.surjective)).ne'⟩
    have hloc_q : ∀ K, IsCompact K → μ_q K < ⊤ := fun K hK ↦ by
      dsimp only [μ_q]; rw [(Homeomorph.measurableEmbedding h_q).map_apply, ← Homeomorph.image_symm]
      exact hloc_ΓU _ (hK.image h_q.symm.continuous)
    have hinv_q : IsRightInvariantCosetMeasure Γ_U μ_q := fun g₀ ↦ by
      have hrm_c : Continuous (rightMulCoset Γ_U g₀) := continuous_def.mpr fun W hW ↦
        isOpen_coinduced.mpr <| hW.preimage <|
          (show rightMulCoset Γ_U g₀ ∘ πΓ = fun y ↦ πΓ (y * g₀) from
            funext (rightMulCoset_mk Γ_U g₀)).symm ▸
            continuous_quot_mk.comp
              (continuous_mul_sub_gu_comp (adelicNormOneGL F n) continuous_id continuous_const)
      have hcomm : rightMulCoset Γ_U g₀ ∘ h_q = h_q ∘ rightMulCoset Γ_U g₀ := funext fun w ↦ by
        obtain ⟨y, rfl⟩ := Quotient.exists_rep w
        change rightMulCoset Γ_U g₀ (πΓ (_ * y)) = actU q (rightMulCoset Γ_U g₀ (πΓ y))
        rw [rightMulCoset_mk, rightMulCoset_mk]
        change πΓ ((_ * y) * g₀) = πΓ (_ * (y * g₀)); rw [mul_assoc]
      dsimp only [μ_q]
      rw [Measure.map_map hrm_c.measurable h_q.continuous.measurable, hcomm,
        ← Measure.map_map h_q.continuous.measurable hrm_c.measurable, hinv_ΓU g₀]
    obtain ⟨c_q, _, hc_q_eq⟩ := rightInvariantCosetMeasure_eq_smul_of_locallyFinite Γ_U μ_q μ_ΓU
      hpos_q hloc_q hinv_q hpos_ΓU hloc_ΓU hinv_ΓU
    obtain ⟨K₁, hK₁_comp, hK₁_nhds⟩ := exists_compact_mem_nhds (1 : G₁)
    let K_inv : Set (RightCosetQuotient Γ_U) :=
      Function.uncurry actU '' (Set.univ ×ˢ (πΓ '' K₁))
    have hKinv_comp : IsCompact K_inv :=
      (isCompact_univ.prod (hK₁_comp.image continuous_quot_mk)).image hactU_cont
    have hKinv_pos : μ_ΓU K_inv ≠ 0 :=
      (((AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Γ_U _
          isOpen_interior).measure_pos μ_ΓU
        ⟨πΓ 1, 1, mem_interior_iff_mem_nhds.mpr hK₁_nhds, rfl⟩).trans_le
          (measure_mono fun _ ⟨y, hy, hw⟩ ↦
            hw ▸ ⟨(0, πΓ y), ⟨trivial, y, interior_subset hy, rfl⟩, hactU_zero (πΓ y)⟩)).ne'
    have hpre_Kinv : (h_q : _ → _) ⁻¹' K_inv = K_inv := by
      ext w
      simp only [K_inv, Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and]
      exact ⟨fun ⟨⟨q', w'⟩, hw', he⟩ ↦ ⟨(-q + q', w'), hw', by
          dsimp [Function.uncurry] at he ⊢; rw [hactU_add, he]; exact h_q.left_inv w⟩,
        fun ⟨⟨q', w'⟩, hw', he⟩ ↦ ⟨(q + q', w'), hw', by
          dsimp [Function.uncurry] at he ⊢; rw [hactU_add, he]; rfl⟩⟩
    have hev := congrArg (fun ν : Measure (RightCosetQuotient Γ_U) ↦ ν K_inv) hc_q_eq
    dsimp only [μ_q] at hev
    rw [(Homeomorph.measurableEmbedding h_q).map_apply,
      hpre_Kinv, _root_.smul_apply, smul_eq_mul] at hev
    have hc1 : ENNReal.ofReal c_q = 1 :=
      ((ENNReal.mul_left_inj hKinv_pos (hloc_ΓU K_inv hKinv_comp).ne).mp
        (by rw [one_mul]; exact hev)).symm
    rwa [hc1, one_smul] at hc_q_eq
  have _ : IsLocallyFiniteMeasure μ_ΓU := ⟨fun w ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep w
    obtain ⟨Kg, hKg_c, hKg_n⟩ := exists_compact_mem_nhds g₁
    exact ⟨πΓ '' Kg,
      (AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Γ_U).image_mem_nhds hKg_n,
      hloc_ΓU _ (hKg_c.image continuous_quot_mk)⟩⟩
  let F_prod : Q_U × RightCosetQuotient Γ_U → ℂ := fun r ↦ leftCosetEval Γ_U H_U (actU r.1 r.2)
  have hF_meas : Measurable F_prod :=
    (measurable_leftCosetEval_of_discrete Γ_U hHU_inv hHU_meas).comp hactU_cont.measurable
  have hF_int : Integrable F_prod (μ_QU.prod μ_ΓU) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    have hsn_q : ∀ q, (∫⁻ w, ‖F_prod (q, w)‖ₑ ∂μ_ΓU) = ∫⁻ w, ‖leftCosetEval Γ_U H_U w‖ₑ ∂μ_ΓU :=
      fun q ↦ by
        rw [← lintegral_map (measurable_leftCosetEval_of_discrete Γ_U hHU_inv hHU_meas).eNorm
          (hactU_c q).measurable, hactU_mp q]
    simp_rw [hsn_q]; rw [lintegral_const, measure_univ, mul_one]; exact hHU_int_ΓU.2
  calc (∫ w, leftCosetEval Γ_U H_U w ∂μ_ΓU)
      = ∫ q : Q_U, (∫ w, F_prod (q, w) ∂μ_ΓU) ∂μ_QU := by
          symm
          rw [integral_congr_ae (Filter.Eventually.of_forall fun q : Q_U ↦
            (by rw [← integral_map (hactU_c q).measurable.aemeasurable
              (measurable_leftCosetEval_of_discrete Γ_U hHU_inv hHU_meas).aestronglyMeasurable,
              hactU_mp q] :
              (∫ w, F_prod (q, w) ∂μ_ΓU) = ∫ w, leftCosetEval Γ_U H_U w ∂μ_ΓU)),
            integral_const, probReal_univ, one_smul]
    _ = ∫ w, (∫ q : Q_U, F_prod (q, w) ∂μ_QU) ∂μ_ΓU := MeasureTheory.integral_integral_swap hF_int
    _ = 0 := by
          have hw0 : ∀ w, (∫ q : Q_U, F_prod (q, w) ∂μ_QU) = 0 := fun w ↦ by
            obtain ⟨g₁, rfl⟩ := Quotient.exists_rep w
            obtain ⟨Ψ, hΨ_mk, _, hΨ_zero⟩ := hφ.2.2.1 s hs1 hsn (adelicRadialSection F n x * g₁.1)
            have hq_pt : ∀ q : Q_U, F_prod (q, πΓ g₁) = c_wt g₁ * Ψ q := fun q ↦ by
              let X := fun p ↦ Quotient.out (q p)
              have hq_eq : q = fun p ↦ QuotientAddGroup.mk (X p) :=
                funext fun p ↦ (QuotientAddGroup.out_eq' (q p)).symm
              dsimp only [F_prod]
              rw [hq_eq, hactU_mk X g₁, leftCosetEval_mk hHU_inv]
              dsimp only [H_U]; rw [hc_unip]
              change c_wt g₁ *
                φ (adelicRadialSection F n x * (twoBlockUnipotentGL hsn.le X * g₁.1)) = _
              rw [← mul_assoc, adelicRadialSection_comm F n x, mul_assoc, hΨ_mk X]
            change (∫ q : Q_U, F_prod (q, πΓ g₁) ∂μ_QU) = 0
            simp_rw [hq_pt]; rw [integral_const_mul, hΨ_zero, mul_zero]
          simp_rw [hw0]; exact integral_zero _ _

lemma integral_parabolicCosetSum_eq_zero_gu {F : Type*} [Field F] [NumberField F]
    {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    (htower_Q₁ : TowerUnfoldProp μQ₁)
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) (x : Set.Ioi (0 : ℝ))
    {K_s : adelicNormOneGL F n → ℂ}
    (hKs_meas : @Measurable (adelicNormOneGL F n) ℂ (borel (adelicNormOneGL F n)) _ K_s)
    (hKs_Ps : IsLeftSubgroupInvariant (ratParabolicNormOne F s) K_s)
    (hKs_unip : ∀ (X : Fin s × Fin (n - s) → AdeleRing (𝓞 F) F) (g₁ : adelicNormOneGL F n),
      K_s (adelicUnipNormOne hsn.le X * g₁) = K_s g₁)
    {C_K : ℝ} {N_K : ℕ} (hCK : 0 < C_K)
    (hKs_sum : ∀ g₁ : adelicNormOneGL F n,
      Summable (fun c : RightCosetQuotient
          ((ratParabolicNormOne F s).subgroupOf (rationalNormOneGL F n)) ↦
        leftCosetEval ((ratParabolicNormOne F s).subgroupOf (rationalNormOneGL F n))
          (fun γ : rationalNormOneGL F n ↦ ‖K_s ((γ : adelicNormOneGL F n) * g₁)‖) c) ∧
      (∑' c : RightCosetQuotient
          ((ratParabolicNormOne F s).subgroupOf (rationalNormOneGL F n)),
        leftCosetEval ((ratParabolicNormOne F s).subgroupOf (rationalNormOneGL F n))
          (fun γ : rationalNormOneGL F n ↦ ‖K_s ((γ : adelicNormOneGL F n) * g₁)‖) c) ≤
        C_K * (mahlerHeight g₁.1) ^ N_K) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    (∫ z, leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ (∑' c : RightCosetQuotient
          ((ratParabolicNormOne F s).subgroupOf (rationalNormOneGL F n)),
        leftCosetEval ((ratParabolicNormOne F s).subgroupOf (rationalNormOneGL F n))
          (fun γ : rationalNormOneGL F n ↦ K_s ((γ : adelicNormOneGL F n) * g₁)) c) *
        φ (adelicRadialSection F n x * g₁.1)) z ∂μQ₁) = 0 := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n
  let P_s := ratParabolicNormOne F (n := n) s; let Γ_U := ratUnipNormOne F hsn.le
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩; have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  let _ : MeasurableSpace (RightCosetQuotient Γ_U) := borel _
  have _ : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  have hPs_le : P_s ≤ Λ₁ := ratParabolicNormOne_le_gu F s
  have hΓU_Ps : Γ_U ≤ P_s := ratUnipNormOne_le_parabolic_gu F hsn.le
  have hΓU_le : Γ_U ≤ Λ₁ := hΓU_Ps.trans hPs_le
  obtain ⟨W, hW_meas, hW_nn, hW_unip, hW_sum⟩ := exists_unipotent_parabolic_partition F hsn.le
  obtain ⟨μ_ΓU, hpos_ΓU, hloc_ΓU, hinv_ΓU, hunfold_ΓU⟩ := htower_Q₁ Γ_U hΓU_le
  obtain ⟨C_φ, hCφ_pos, hφ_dec⟩ := hφ.2.2.2 N_K
  have hφ_Λ₁ : ∀ (γ : Λ₁) (g₁ : G₁),
      φ (adelicRadialSection F n x * ((γ : G₁) * g₁).1) = φ (adelicRadialSection F n x * g₁.1) :=
    fun γ g₁ ↦ by
      obtain ⟨γ₀, hγ₀⟩ := mem_rationalNormOneGL_iff.mp γ.2
      change φ (adelicRadialSection F n x * ((γ : G₁).1 * g₁.1)) = _
      rw [← mul_assoc, adelicRadialSection_comm F n x (γ : G₁).1, mul_assoc, hγ₀, hφ.2.1 γ₀]
  let H_U : G₁ → ℂ := fun g₁ ↦ (W g₁ : ℂ) * K_s g₁ * φ (adelicRadialSection F n x * g₁.1)
  have hHU_meas : Measurable H_U :=
    ((Complex.continuous_ofReal.measurable.comp hW_meas).mul hKs_meas).mul
      (hφ.1.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hHU_inv : IsLeftSubgroupInvariant Γ_U H_U := by
    rintro u ⟨q, rfl⟩ g₁; dsimp only [H_U]; rw [hW_unip, hKs_unip, hφ_Λ₁ ⟨_, hΓU_le ⟨q, rfl⟩⟩ g₁]
  let proj_Ps : RightCosetQuotient (Γ_U.subgroupOf Λ₁) → RightCosetQuotient (P_s.subgroupOf Λ₁) :=
    Quotient.map id fun a b hab ↦ (rightRel_subgroupOf_iff_gu Λ₁ P_s a b).mpr
      (hΓU_Ps ((rightRel_subgroupOf_iff_gu Λ₁ Γ_U a b).mp hab))
  let fib_d : RightCosetQuotient (Γ_U.subgroupOf Λ₁) → RightCosetQuotient (Γ_U.subgroupOf P_s) :=
    fun w ↦ Quotient.liftOn w
      (fun γ ↦
        let c_γ := proj_Ps (Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf Λ₁)) γ)
        Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf P_s))
          ⟨((γ * c_γ.out⁻¹ : Λ₁) : G₁), (rightRel_subgroupOf_iff_gu Λ₁ P_s c_γ.out γ).mp
            (Quotient.exact (Quotient.out_eq c_γ))⟩)
      fun γ₁ γ₂ hrel ↦ by
        have hc1 : proj_Ps (Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf Λ₁)) γ₁) =
            proj_Ps (Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf Λ₁)) γ₂) :=
          congrArg proj_Ps (Quotient.sound hrel)
        refine Quotient.sound ((rightRel_subgroupOf_iff_gu P_s Γ_U _ _).mpr ?_)
        let co : G₁ :=
          ((proj_Ps (Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf Λ₁)) γ₂)).out : Λ₁)
        change ((γ₂ : G₁) * co⁻¹) *
          ((γ₁ : G₁) * (((proj_Ps (Quotient.mk _ γ₁)).out : Λ₁) : G₁)⁻¹)⁻¹ ∈ Γ_U
        rw [hc1]
        rw [show ((γ₂ : G₁) * co⁻¹) * ((γ₁ : G₁) * co⁻¹)⁻¹ = (γ₂ : G₁) * (γ₁ : G₁)⁻¹ by group]
        exact (rightRel_subgroupOf_iff_gu Λ₁ Γ_U γ₁ γ₂).mp hrel
  let e_fib : RightCosetQuotient (P_s.subgroupOf Λ₁) × RightCosetQuotient (Γ_U.subgroupOf P_s) ≃
      RightCosetQuotient (Γ_U.subgroupOf Λ₁) :=
    { toFun := fun p ↦ Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf Λ₁))
        (⟨p.2.out.1, hPs_le p.2.out.2⟩ * p.1.out)
      invFun := fun w ↦ (proj_Ps w, fib_d w)
      left_inv := fun ⟨c, d⟩ ↦ by
        let γ_cd : Λ₁ := ⟨d.out.1, hPs_le d.out.2⟩ * c.out
        have hproj : proj_Ps (Quotient.mk _ γ_cd) = c :=
          (Quotient.sound <| (rightRel_subgroupOf_iff_gu Λ₁ P_s γ_cd c.out).mpr <| by
            change ((c.out : Λ₁) : G₁) *
              (((d.out : P_s) : G₁) * ((c.out : Λ₁) : G₁))⁻¹ ∈ P_s
            rw [show ((c.out : Λ₁) : G₁) * (((d.out : P_s) : G₁) * ((c.out : Λ₁) : G₁))⁻¹ =
              ((d.out : P_s) : G₁)⁻¹ by group]
            exact P_s.inv_mem d.out.2).trans (Quotient.out_eq c)
        refine Prod.ext hproj ((Quotient.sound ?_).trans (Quotient.out_eq d))
        rw [rightRel_subgroupOf_iff_gu P_s Γ_U]
        change ((d.out : P_s) : G₁) * ((((d.out : P_s) : G₁) * ((c.out : Λ₁) : G₁)) *
          (((proj_Ps (Quotient.mk _ γ_cd)).out : Λ₁) : G₁)⁻¹)⁻¹ ∈ Γ_U
        have hcancel : ((d.out : P_s) : G₁) *
            ((((d.out : P_s) : G₁) * ((c.out : Λ₁) : G₁)) * ((c.out : Λ₁) : G₁)⁻¹)⁻¹ = 1 := by
          group
        rw [hproj, hcancel]; exact Γ_U.one_mem
      right_inv := fun w ↦ by
        obtain ⟨γ, rfl⟩ := Quotient.exists_rep w
        let c := proj_Ps (Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf Λ₁)) γ)
        let p' : P_s := ⟨((γ * c.out⁻¹ : Λ₁) : G₁),
          (rightRel_subgroupOf_iff_gu Λ₁ P_s c.out γ).mp (Quotient.exact (Quotient.out_eq c))⟩
        let d := Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf P_s)) p'
        have hd : ((d.out : P_s) : G₁) * (p' : G₁)⁻¹ ∈ Γ_U :=
          (rightRel_subgroupOf_iff_gu P_s Γ_U p' d.out).mp (Quotient.exact (Quotient.out_eq d).symm)
        refine Quotient.sound ((rightRel_subgroupOf_iff_gu Λ₁ Γ_U _ γ).mpr ?_)
        change (γ : G₁) * (((d.out : P_s) : G₁) * ((c.out : Λ₁) : G₁))⁻¹ ∈ Γ_U
        rw [show (γ : G₁) * (((d.out : P_s) : G₁) * ((c.out : Λ₁) : G₁))⁻¹ =
          (((d.out : P_s) : G₁) * (p' : G₁)⁻¹)⁻¹ by
            change _ = (((d.out : P_s) : G₁) * ((γ : G₁) * ((c.out : Λ₁) : G₁)⁻¹)⁻¹)⁻¹; group]
        exact Γ_U.inv_mem hd }
  have hW_cinv : ∀ y : G₁, IsLeftSubgroupInvariant (Γ_U.subgroupOf P_s)
      (fun p : P_s ↦ W ((p : G₁) * y)) :=
    fun y u ⟨_, hq⟩ p ↦ by
      dsimp only; rw [Subgroup.coe_mul, mul_assoc, show ((u : P_s) : G₁) = _ from hq, hW_unip]
  have hHU_cinv : ∀ g₁, IsLeftSubgroupInvariant (Γ_U.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ H_U ((γ : G₁) * g₁)) := fun g₁ u hu k ↦ by
    dsimp only; rw [Subgroup.coe_mul, mul_assoc]; exact hHU_inv u hu _
  have hKs_cinv : ∀ g₁, IsLeftSubgroupInvariant (P_s.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) := fun g₁ p hp k ↦ by
    dsimp only; rw [Subgroup.coe_mul, mul_assoc]; exact hKs_Ps p hp _
  have hHU_ninv : ∀ g₁, IsLeftSubgroupInvariant (Γ_U.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) :=
    fun g₁ u hu k ↦ congrArg (‖·‖) (hHU_cinv g₁ u hu k)
  have hKs_ninv : ∀ g₁, IsLeftSubgroupInvariant (P_s.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) :=
    fun g₁ p hp k ↦ congrArg (‖·‖) (hKs_cinv g₁ p hp k)
  have hfib_c : ∀ g₁ c d, leftCosetEval (Γ_U.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ H_U ((γ : G₁) * g₁)) (e_fib (c, d)) =
      Complex.ofReal (leftCosetEval (Γ_U.subgroupOf P_s)
        (fun p : P_s ↦ W ((p : G₁) * (((c.out : Λ₁) : G₁) * g₁))) d) *
      (leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c *
        φ (adelicRadialSection F n x * g₁.1)) := fun g₁ c d ↦ by
    dsimp only [e_fib, Equiv.coe_fn_mk]
    rw [leftCosetEval_mk (hHU_cinv g₁)]
    have h2 : leftCosetEval (Γ_U.subgroupOf P_s)
        (fun p : P_s ↦ W ((p : G₁) * (((c.out : Λ₁) : G₁) * g₁))) d =
        W (((d.out : P_s) : G₁) * (((c.out : Λ₁) : G₁) * g₁)) := by
      conv_lhs =>
        rw [← (Quotient.out_eq d :
          Quotient.mk (QuotientGroup.rightRel (Γ_U.subgroupOf P_s)) d.out = d)]
      exact leftCosetEval_mk (hW_cinv _) _
    have h3 : leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c =
        K_s (((c.out : Λ₁) : G₁) * g₁) := by
      conv_lhs =>
        rw [← (Quotient.out_eq c :
          Quotient.mk (QuotientGroup.rightRel (P_s.subgroupOf Λ₁)) c.out = c)]
      exact leftCosetEval_mk (hKs_cinv g₁) _
    rw [h2, h3]; dsimp only [H_U]
    rw [Subgroup.coe_mul, mul_assoc ((d.out : P_s) : G₁), hKs_Ps d.out.1 d.out.2,
      hφ_Λ₁ ⟨d.out.1, hPs_le d.out.2⟩ (((c.out : Λ₁) : G₁) * g₁), hφ_Λ₁ c.out g₁, mul_assoc]
  have hfib_n : ∀ g₁ c d, leftCosetEval (Γ_U.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) (e_fib (c, d)) =
      leftCosetEval (Γ_U.subgroupOf P_s)
        (fun p : P_s ↦ W ((p : G₁) * (((c.out : Λ₁) : G₁) * g₁))) d *
      (leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c *
        ‖φ (adelicRadialSection F n x * g₁.1)‖) := fun g₁ c d ↦ by
    have hn_eq : ∀ w, leftCosetEval (Γ_U.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) w =
        ‖leftCosetEval (Γ_U.subgroupOf Λ₁) (fun γ : Λ₁ ↦ H_U ((γ : G₁) * g₁)) w‖ := fun w ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep w
      rw [leftCosetEval_mk (hHU_ninv g₁), leftCosetEval_mk (hHU_cinv g₁)]
    have hk_eq : leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c =
        ‖leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c‖ := by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      rw [leftCosetEval_mk (hKs_ninv g₁), leftCosetEval_mk (hKs_cinv g₁)]
    have hw_nn : 0 ≤ leftCosetEval (Γ_U.subgroupOf P_s)
        (fun p : P_s ↦ W ((p : G₁) * (((c.out : Λ₁) : G₁) * g₁))) d := by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep d; rw [leftCosetEval_mk (hW_cinv _)]; exact hW_nn _
    rw [hn_eq, hfib_c, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, hk_eq]
  have hHU_sum_norm : ∀ g₁ : G₁,
      Summable (fun w ↦ leftCosetEval (Γ_U.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) w) ∧
      (∑' w, leftCosetEval (Γ_U.subgroupOf Λ₁) (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) w) ≤
        C_K * C_φ := fun g₁ ↦ by
    have htnn : ∀ w, 0 ≤ leftCosetEval (Γ_U.subgroupOf Λ₁)
        (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) w := fun w ↦ by
      obtain ⟨k, rfl⟩ := Quotient.exists_rep w
      rw [leftCosetEval_mk (hHU_ninv g₁)]; exact norm_nonneg _
    have henn : (∑' w, ENNReal.ofReal (leftCosetEval (Γ_U.subgroupOf Λ₁)
        (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) w)) ≤ ENNReal.ofReal (C_K * C_φ) := by
      rw [← e_fib.tsum_eq, tsum_prod']
      have dinner : ∀ c, (∑' d, ENNReal.ofReal (leftCosetEval (Γ_U.subgroupOf Λ₁)
          (fun γ : Λ₁ ↦ ‖H_U ((γ : G₁) * g₁)‖) (e_fib (c, d)))) =
          ENNReal.ofReal (leftCosetEval (P_s.subgroupOf Λ₁)
            (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c * ‖φ (adelicRadialSection F n x * g₁.1)‖) := by
        intro c; simp_rw [hfib_n g₁ c]
        have hAnn : 0 ≤ leftCosetEval (P_s.subgroupOf Λ₁)
            (fun γ : Λ₁ ↦ ‖K_s ((γ : G₁) * g₁)‖) c * ‖φ (adelicRadialSection F n x * g₁.1)‖ := by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (hKs_ninv g₁)]; positivity
        have hWd := hW_sum (((c.out : Λ₁) : G₁) * g₁)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ mul_nonneg (by
            obtain ⟨p, rfl⟩ := Quotient.exists_rep d
            rw [leftCosetEval_mk (hW_cinv _)]; exact hW_nn _) hAnn)
          (hWd.summable.mul_right _), hWd.summable.tsum_mul_right, hWd.tsum_eq, one_mul]
      simp_rw [dinner]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun c ↦ by
          obtain ⟨k, rfl⟩ := Quotient.exists_rep c
          rw [leftCosetEval_mk (hKs_ninv g₁)]; positivity)
        ((hKs_sum g₁).1.mul_right _), (hKs_sum g₁).1.tsum_mul_right]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm_pos : 0 < (mahlerHeight g₁.1) ^ N_K := pow_pos (mahlerHeight_pos g₁.1) N_K
      calc _ ≤ (C_K * (mahlerHeight g₁.1) ^ N_K) * (C_φ * (((mahlerHeight g₁.1) ^ N_K)⁻¹)) :=
            mul_le_mul (hKs_sum g₁).2 (hφ_dec x g₁) (norm_nonneg _) (by positivity)
        _ = C_K * C_φ * ((mahlerHeight g₁.1) ^ N_K * ((mahlerHeight g₁.1) ^ N_K)⁻¹) := by ring
        _ = C_K * C_φ := by rw [mul_inv_cancel₀ hm_pos.ne', mul_one]
    have hsum_r := (ENNReal.summable_toReal (henn.trans_lt ENNReal.ofReal_lt_top).ne).congr
      fun w ↦ ENNReal.toReal_ofReal (htnn w)
    rw [← ENNReal.ofReal_tsum_of_nonneg htnn hsum_r] at henn
    exact ⟨hsum_r, (ENNReal.ofReal_le_ofReal_iff (mul_pos hCK hCφ_pos).le).mp henn⟩
  have hHU_tsum_eq : ∀ g₁ : G₁,
      (∑' w, leftCosetEval (Γ_U.subgroupOf Λ₁) (fun γ : Λ₁ ↦ H_U ((γ : G₁) * g₁)) w) =
      (∑' c, leftCosetEval (P_s.subgroupOf Λ₁) (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c) *
        φ (adelicRadialSection F n x * g₁.1) := fun g₁ ↦ by
    have hsp_n : Summable (fun p ↦ ‖leftCosetEval (Γ_U.subgroupOf Λ₁)
        (fun γ : Λ₁ ↦ H_U ((γ : G₁) * g₁)) (e_fib p)‖) :=
      (e_fib.summable_iff.mpr (hHU_sum_norm g₁).1).congr fun p ↦ by
        obtain ⟨k, hk⟩ := Quotient.exists_rep (e_fib p)
        rw [Function.comp_apply, ← hk, leftCosetEval_mk (hHU_ninv g₁),
          leftCosetEval_mk (hHU_cinv g₁)]
    have hsp := hsp_n.of_norm
    have hKs_sc : Summable (fun c ↦ leftCosetEval (P_s.subgroupOf Λ₁)
        (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c) :=
      Summable.of_norm ((hKs_sum g₁).1.congr fun c ↦ by
        obtain ⟨k, rfl⟩ := Quotient.exists_rep c
        rw [leftCosetEval_mk (hKs_ninv g₁), leftCosetEval_mk (hKs_cinv g₁)])
    rw [← e_fib.tsum_eq, hsp.tsum_prod' (fun b ↦ (hsp_n.prod_factor b).of_norm),
      ← hKs_sc.tsum_mul_right]
    refine tsum_congr fun c ↦ ?_
    simp_rw [hfib_c g₁ c]
    have hWc := Complex.ofRealCLM.hasSum (hW_sum (((c.out : Λ₁) : G₁) * g₁))
    change (∑' d, Complex.ofRealCLM (leftCosetEval (Γ_U.subgroupOf P_s)
      (fun p : P_s ↦ W ((p : G₁) * (((c.out : Λ₁) : G₁) * g₁))) d) * _) = _
    rw [hWc.summable.tsum_mul_right, hWc.tsum_eq, Complex.ofRealCLM_apply,
      Complex.ofReal_one, one_mul]
  obtain ⟨hHU_int_ΓU, hHU_unfold⟩ := integral_htower_complex_gu Λ₁ Γ_U hΓU_le μQ₁ hfinQ₁
    μ_ΓU hunfold_ΓU hHU_meas hHU_inv hHU_sum_norm
  rw [show leftCosetEval Λ₁ (fun g₁ ↦ (∑' c, leftCosetEval (P_s.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ K_s ((γ : G₁) * g₁)) c) * φ (adelicRadialSection F n x * g₁.1)) =
    leftCosetEval Λ₁ (fun g₁ ↦ ∑' w, leftCosetEval (Γ_U.subgroupOf Λ₁)
      (fun γ : Λ₁ ↦ H_U ((γ : G₁) * g₁)) w) by
      congr 1; exact funext fun g₁ ↦ (hHU_tsum_eq g₁).symm, hHU_unfold]
  exact unip_coset_integral_eq_zero_gu hs1 hsn hφ x (c_wt := fun g₁ ↦ (W g₁ : ℂ) * K_s g₁)
    (fun X g₁ ↦ by rw [hW_unip, hKs_unip]) hHU_meas hHU_inv
    μ_ΓU hpos_ΓU hloc_ΓU hinv_ΓU hHU_int_ΓU

/-- Left-shifted matrix lattice sum of a Schwartz–Bruhat function `Ψ` over `S_sub`. -/
@[expose] def leftMatSum {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S_sub : Set (Matrix (Fin n) (Fin n) F)) (Ψ : AdelicVecSchwartz F (n * n))
    (r : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n) : ℂ :=
  ∑' Z : S_sub, Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
    (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Z.1))

/-- Explicit series formula for `leftMatSum`. -/
theorem leftMatSum_gu_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S_sub : Set (Matrix (Fin n) (Fin n) F)) (Ψ : AdelicVecSchwartz F (n * n))
    (r : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n) :
    leftMatSum S_sub Ψ r g₁ =
      ∑' Z : S_sub, Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Z.1)) := rfl

lemma leftMatSum_inv_and_int_gu {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (μQ₁ : NormOneQuotMeas F n)
    (hfinQ₁ : @IsFiniteMeasure _ (borel (RightCosetQuotient (rationalNormOneGL F n))) μQ₁)
    {S_sub : Set (Matrix (Fin n) (Fin n) F)}
    (hS_gl : ∀ (g₀ : GL (Fin n) F) {M}, M ∈ S_sub → g₀.val * M ∈ S_sub)
    (Ψ : AdelicVecSchwartz F (n * n)) (r x : Set.Ioi (0 : ℝ))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    IsLeftSubgroupInvariant (rationalNormOneGL F n)
      (fun g₁ ↦ leftMatSum S_sub Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1)) ∧
    Integrable (leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ leftMatSum S_sub Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1))) μQ₁ := by
  let G₁ := adelicNormOneGL F n; let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace G₁ := borel G₁; have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩; have _ : IsFiniteMeasure μQ₁ := hfinQ₁
  have _ : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : SecondCountableTopology G₁ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : DiscreteTopology Λ₁ := discreteTopology_rationalNormOneGL F n
  have _ : Countable (Matrix (Fin n) (Fin n) F) := countable_matrix_rat_gu F n
  have _ : Countable S_sub := Subtype.countable
  have hinv_s : IsLeftSubgroupInvariant Λ₁
      (fun g₁ ↦ leftMatSum S_sub Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1)) := by
    intro γ₀ hγ₀ g₁; obtain ⟨g₀, hg₀⟩ := mem_rationalNormOneGL_iff.mp hγ₀
    dsimp only; rw [Subgroup.coe_mul]
    rw [show φ (adelicRadialSection F n x * (γ₀.1 * g₁.1)) = φ (adelicRadialSection F n x * g₁.1) by
      rw [← mul_assoc, adelicRadialSection_comm F n x γ₀.1, mul_assoc, hg₀, hφ.2.1 g₀]]
    change leftMatSum S_sub Ψ r (γ₀ * g₁) * φ (adelicRadialSection F n x * g₁.1) = _; congr 1
    let e_gl : S_sub ≃ S_sub :=
      { toFun := fun Z ↦ ⟨(g₀⁻¹).val * Z.1, hS_gl g₀⁻¹ Z.2⟩
        invFun := fun Z ↦ ⟨g₀.val * Z.1, hS_gl g₀ Z.2⟩
        left_inv := fun Z ↦ Subtype.ext (by simp [← Matrix.mul_assoc])
        right_inv := fun Z ↦ Subtype.ext (by simp [← Matrix.mul_assoc]) }
    dsimp only [leftMatSum]; conv_rhs => rw [← e_gl.tsum_eq]
    refine tsum_congr fun Z ↦ congrArg (Ψ ∘ matToVec) ?_
    change ((adelicRadialSection F n r * (γ₀.1 * g₁.1))⁻¹).val * _ = _
    rw [← mul_assoc, adelicRadialSection_comm F n r γ₀.1, mul_assoc, _root_.mul_inv_rev,
      Units.val_mul, Matrix.mul_assoc, hg₀, ← map_inv]; congr 1
    rw [show (rationalGLHom (𝓞 F) F n g₀⁻¹).val =
      (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (g₀⁻¹).val from
      Matrix.ext fun i j ↦ rationalGLHom_val_apply (𝓞 F) F n g₀⁻¹ i j, ← map_mul]; rfl
  obtain ⟨C_M, _, K_M, hM_b⟩ := exists_leftMat_mahler_bound hn Ψ r
  obtain ⟨C_φ, _, hφ_b⟩ := hφ.2.2.2 K_M
  have hsa : ∀ g₁ : G₁, Summable (fun M : Matrix (Fin n) (Fin n) F ↦
      ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix M))‖) :=
    fun g₁ ↦ (summable_norm_adelicMatSchwartz_bimul Ψ
      (adelicRadialSection F n r * g₁.1)⁻¹ 1).congr fun M ↦ by rw [Units.val_one, Matrix.mul_one]
  have hm_s : Measurable (fun g₁ : G₁ ↦
      leftMatSum S_sub Ψ r g₁ * φ (adelicRadialSection F n x * g₁.1)) :=
    (measurable_tsum_complex_gu
      (fun Z ↦ (Ψ.continuous.comp ((continuous_matToVec_inv_mul_gu _).comp
        ((continuous_const (y := adelicRadialSection F n r)).mul
          continuous_subtype_val))).measurable)
      (fun g₁ ↦ ((hsa g₁).comp_injective Subtype.val_injective).of_norm)).mul
      (hφ.1.comp (continuous_const.mul continuous_subtype_val)).measurable
  refine ⟨hinv_s, (integrable_const (C_M * C_φ)).mono'
    (measurable_leftCosetEval_of_discrete Λ₁ hinv_s hm_s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)⟩
  obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z; rw [leftCosetEval_mk hinv_s, norm_mul]
  have hZ_le : ‖leftMatSum S_sub Ψ r g₁‖ ≤ C_M * (mahlerHeight g₁.1) ^ K_M := by
    let fM : Matrix (Fin n) (Fin n) F → ℝ := fun M ↦
      ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix M))‖
    have hsZ : Summable (fun Z : S_sub ↦ fM Z.1) := (hsa g₁).comp_injective Subtype.val_injective
    have h1 : ‖leftMatSum S_sub Ψ r g₁‖ ≤ ∑' Z : S_sub, fM Z.1 := by
      dsimp only [leftMatSum]; exact norm_tsum_le_tsum_norm hsZ
    exact h1.trans ((Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hsZ (hsa g₁)).trans (hM_b g₁))
  have hm_pos : 0 < (mahlerHeight g₁.1) ^ K_M := pow_pos (mahlerHeight_pos g₁.1) K_M
  calc _ ≤ (C_M * (mahlerHeight g₁.1) ^ K_M) * (C_φ * (((mahlerHeight g₁.1) ^ K_M)⁻¹)) :=
        mul_le_mul hZ_le (hφ_b x g₁) (norm_nonneg _) (by positivity)
    _ = C_M * C_φ * ((mahlerHeight g₁.1) ^ K_M * ((mahlerHeight g₁.1) ^ K_M)⁻¹) := by ring
    _ = C_M * C_φ := by rw [mul_inv_cancel₀ hm_pos.ne', mul_one]

lemma contragredient_pullback_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (μQ₁ : NormOneQuotMeas F n)
    (hcontra_μQ₁ :
      let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
        borel (RightCosetQuotient (rationalNormOneGL F n))
      Measure.map (contragredientNormOneQuot F n) μQ₁ = μQ₁)
    {f : adelicNormOneGL F n → ℂ}
    (hf_inv : IsLeftSubgroupInvariant (rationalNormOneGL F n) f)
    (hf_int :
      let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
        borel (RightCosetQuotient (rationalNormOneGL F n))
      Integrable (leftCosetEval (rationalNormOneGL F n) f) μQ₁) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalNormOneGL F n)) :=
      borel (RightCosetQuotient (rationalNormOneGL F n))
    IsLeftSubgroupInvariant (rationalNormOneGL F n) (fun g₁ ↦ f (contragredientNormOneGL F n g₁)) ∧
    Integrable (leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ f (contragredientNormOneGL F n g₁))) μQ₁ ∧
    (∫ z, leftCosetEval (rationalNormOneGL F n)
      (fun g₁ ↦ f (contragredientNormOneGL F n g₁)) z ∂μQ₁) =
      ∫ z, leftCosetEval (rationalNormOneGL F n) f z ∂μQ₁ := by
  let Λ₁ := rationalNormOneGL F n
  let _ : MeasurableSpace (RightCosetQuotient Λ₁) := borel (RightCosetQuotient Λ₁)
  have _ : BorelSpace (RightCosetQuotient Λ₁) := ⟨rfl⟩
  have hfc_inv : IsLeftSubgroupInvariant Λ₁ (fun g₁ ↦ f (contragredientNormOneGL F n g₁)) := by
    intro γ₀ hγ₀ g₁
    change f (contragredientNormOneGL F n (γ₀ * g₁)) = _; rw [map_mul]
    exact hf_inv (contragredientNormOneGL F n γ₀) (by
      obtain ⟨g₀, hg₀⟩ := mem_rationalNormOneGL_iff.mp hγ₀
      refine mem_rationalNormOneGL_iff.mpr ⟨contragredientGL g₀, ?_⟩
      rw [coe_contragredientNormOneGL, hg₀]
      exact (contragredientGL_map (algebraMap F (AdeleRing (𝓞 F) F)) g₀).symm)
      (contragredientNormOneGL F n g₁)
  have hcomp_pt : ∀ z, leftCosetEval Λ₁ (fun g₁ ↦ f (contragredientNormOneGL F n g₁)) z =
      leftCosetEval Λ₁ f (contragredientNormOneQuot F n z) := fun z ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z
    rw [contragredientNormOneQuot_mk, leftCosetEval_mk hfc_inv, leftCosetEval_mk hf_inv]
  refine ⟨hfc_inv, ?_, ?_⟩
  · rw [show leftCosetEval Λ₁ (fun g₁ ↦ f (contragredientNormOneGL F n g₁)) =
      leftCosetEval Λ₁ f ∘ contragredientNormOneQuot F n from funext hcomp_pt]
    have hemb := (contragredientNormOneQuot F n).toMeasurableEquiv.measurableEmbedding
    exact hemb.integrable_map_iff.mp (hcontra_μQ₁.symm ▸ hf_int)
  · rw [integral_congr_ae (Filter.Eventually.of_forall hcomp_pt),
      ← integral_map (contragredientNormOneQuot F n).continuous.measurable.aemeasurable
        (hcontra_μQ₁.symm ▸ hf_int.aestronglyMeasurable), hcontra_μQ₁]

lemma isLeftInv_godementIntegrand_gu {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicVecSchwartz F (n * n))
    {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ : IsCuspidalDecayProfile φ)
    (x : Set.Ioi (0 : ℝ)) :
    IsLeftSubgroupInvariant (rationalNormOneGL F n)
      (fun g₁ : adelicNormOneGL F n ↦ (∑' γ : GL (Fin n) F,
        Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix γ.val *
          (adelicRadialSection F n x * g₁.1).val))) *
        φ (adelicRadialSection F n x * g₁.1)) := by
  intro γ₀ hγ₀ g₁; obtain ⟨g₀, hg₀⟩ := mem_rationalNormOneGL_iff.mp hγ₀
  dsimp only; rw [Subgroup.coe_mul]
  rw [show φ (adelicRadialSection F n x * (γ₀.1 * g₁.1)) = φ (adelicRadialSection F n x * g₁.1) by
    rw [← mul_assoc, adelicRadialSection_comm F n x γ₀.1, mul_assoc, hg₀, hφ.2.1 g₀]]; congr 1
  conv_rhs => rw [← (Equiv.mulRight g₀).tsum_eq]
  refine tsum_congr fun γ ↦ congrArg (Φ ∘ matToVec) ?_
  change _ * (adelicRadialSection F n x * (γ₀.1 * g₁.1)).val = _
  rw [← mul_assoc (adelicRadialSection F n x), adelicRadialSection_comm F n x γ₀.1, mul_assoc,
    hg₀, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc]; congr 1
  rw [show (rationalGLHom (𝓞 F) F n g₀).val =
    (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix g₀.val from
    Matrix.ext fun i j ↦ rationalGLHom_val_apply (𝓞 F) F n g₀ i j, Equiv.coe_mulRight,
    Units.val_mul, map_mul]

lemma gl_ne_zero_gu {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] (γ : GL (Fin n) F) :
    (γ.val : Matrix (Fin n) (Fin n) F) ≠ 0 := fun h0 ↦ by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit).ne_zero (by rw [h0, Matrix.det_zero])

lemma inv_rad_gu {F : Type*} [Field F] [NumberField F] {n : ℕ} {β : Type*}
    [AddCommMonoid β] [TopologicalSpace β]
    (v : GL (Fin n) (AdeleRing (𝓞 F) F) → β) (x : Set.Ioi (0 : ℝ)) :
    IsLeftSubgroupInvariant (rationalNormOneGL F n)
      (fun g₁ : adelicNormOneGL F n ↦ ∑' γ : GL (Fin n) F,
        v (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * g₁.1)) :=
  fun γ₀ hγ₀ g₁ ↦ by
    obtain ⟨g₀, hg₀⟩ := mem_rationalNormOneGL_iff.mp hγ₀
    dsimp only; rw [Subgroup.coe_mul]; conv_rhs => rw [← (Equiv.mulRight g₀).tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    change v (adelicRadialSection F n x * rationalGLHom (𝓞 F) F n γ * (γ₀.1 * g₁.1)) = _
    rw [Equiv.coe_mulRight, hg₀, map_mul]; group

end ParabolicCosetUnfolding

end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
