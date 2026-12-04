module

public import PaperLib.Statistics.Asymptotic.TwoSample.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Copula.Measure
import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Probability.Independence.InfinitePi

/-!
# Two-Sample $U$-Statistics: $L^2$ Remainder and Cairoli Doob Maximal Inequality

Two-parameter martingale orthogonality, exact $O((m n)^{-1})$ $L^2$ remainder identities, and
Cairoli's two-parameter Doob $L^2$ maximal inequality ($16 M N \int W^2$) for doubly centered
kernels on independent i.i.d. sequences over arbitrary probability spaces, proved strictly under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.integral_sq_twoSampleDegenerateSum_infinitePi_eq`,
  `ProbabilityTheory.integral_sq_twoSampleDegenerateSum_eq`: exact $L^2$ orthogonality of
  rectangular sums $\sum_{i < a} \sum_{j < b} W(X_i, Y_j)$.
- `ProbabilityTheory.integral_sq_twoSampleUStatRemainder_eq`,
  `ProbabilityTheory.integral_sq_twoSampleUStatRemainder_le_of_abs_le`: exact fixed-sample $L^2$
  remainder formula and $C^2 / (m n)$ bound.
- `ProbabilityTheory.integral_sq_sup_twoSampleDegenerateSum_infinitePi_le`,
  `ProbabilityTheory.integral_sq_sup_twoSampleDegenerateSum_le`: Cairoli's two-parameter Doob
  $L^2$ maximal inequality.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private abbrev infPiFil {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (S₁ S₂ : Set ℕ) : MeasurableSpace ((ℕ → α) × (ℕ → β)) :=
  (⨆ i ∈ S₁, MeasurableSpace.comap (fun p : (ℕ → α) × (ℕ → β) ↦ p.1 i) inferInstance) ⊔
    (⨆ j ∈ S₂, MeasurableSpace.comap (fun p : (ℕ → α) × (ℕ → β) ↦ p.2 j) inferInstance)

private lemma infPiFil_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (S₁ S₂ : Set ℕ) :
    infPiFil (α := α) (β := β) S₁ S₂ ≤ (inferInstance : MeasurableSpace ((ℕ → α) × (ℕ → β))) :=
  sup_le (iSup₂_le fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).comap_le)
    (iSup₂_le fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd).comap_le)

private lemma measurable_infPiFil_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S₁ S₂ : Set ℕ} {i : ℕ} (hi : i ∈ S₁) :
    Measurable[infPiFil S₁ S₂] (fun p : (ℕ → α) × (ℕ → β) ↦ p.1 i) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_left (le_iSup₂ (f := fun k _ ↦
    MeasurableSpace.comap (fun p : (ℕ → α) × (ℕ → β) ↦ p.1 k) inferInstance) i hi))

private lemma measurable_infPiFil_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S₁ S₂ : Set ℕ} {j : ℕ} (hj : j ∈ S₂) :
    Measurable[infPiFil S₁ S₂] (fun p : (ℕ → α) × (ℕ → β) ↦ p.2 j) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_right (le_iSup₂ (f := fun k _ ↦
    MeasurableSpace.comap (fun p : (ℕ → α) × (ℕ → β) ↦ p.2 k) inferInstance) j hj))

private lemma infPi_mp_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i j : ℕ) :
    MeasurePreserving (Prod.map (Function.eval i) (Function.eval j))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) (μ.prod ν) :=
  (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) i).prod
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) j)

private lemma indep_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m₁ m₂ m₁' m₂' : MeasurableSpace Ω} (h : Indep m₁ m₂ P) (h1 : m₁' ≤ m₁) (h2 : m₂' ≤ m₂) :
    Indep m₁' m₂' P :=
  (Indep_iff _ _ P).mpr fun _ _ ht1 ht2 ↦ (Indep_iff _ _ P).mp h _ _ (h1 _ ht1) (h2 _ ht2)

private lemma measurePreserving_takeFin_infinitePi {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure γ) [IsProbabilityMeasure ρ] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → γ) (i : Fin n) ↦ ω i.val)
      (Measure.infinitePi fun _ : ℕ ↦ ρ) (Measure.pi fun _ : Fin n ↦ ρ) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
    (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs),
    show (fun (ω : ℕ → γ) (i : Fin n) ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) from by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Finset.mem_coe, Finset.mem_range]
      exact ⟨fun h k hk ↦ by simpa [dite_eq_left hk] using h ⟨k, hk⟩,
        fun h i ↦ by simpa [dite_eq_left i.isLt] using h i.val i.isLt⟩,
    Measure.infinitePi_pi _ fun k hk ↦ by rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  exact (Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ by simp).symm

private lemma iIndep_sumElim_comap {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    iIndep (Sum.elim (fun i ↦ MeasurableSpace.comap (X i) inferInstance)
      (fun j ↦ MeasurableSpace.comap (Y j) inferInstance)) P := by
  classical
  let m₁ (i : ℕ) := MeasurableSpace.comap (X i) inferInstance
  let m₂ (j : ℕ) := MeasurableSpace.comap (Y j) inferInstance
  rw [iIndep_iff]; intro s f hf
  let s₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  have hinter : ⋂ k ∈ s, f k = (⋂ i ∈ s₁, f (Sum.inl i)) ∩ (⋂ j ∈ s₂, f (Sum.inr j)) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, s₁, s₂, Finset.mem_preimage]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h _ hi, fun j hj ↦ h _ hj⟩,
      fun ⟨h1, h2⟩ k hk ↦ by cases k with | inl i => exact h1 i hk | inr j => exact h2 j hk⟩
  have hInd : Indep (⨆ i, m₁ i) (⨆ j, m₂ j) P := by
    rwa [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi,
      MeasurableSpace.comap_process_pi] at hXY_indep
  have hProd : ∏ k ∈ s, P (f k) =
      (∏ i ∈ s₁, P (f (Sum.inl i))) * (∏ j ∈ s₂, P (f (Sum.inr j))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun k : ℕ ⊕ ℕ ↦ k.isLeft),
      show s.filter (fun k : ℕ ⊕ ℕ ↦ k.isLeft) = s₁.map ⟨Sum.inl, Sum.inl_injective⟩ from
        by ext (i | j) <;> simp [s₁],
      show s.filter (fun k : ℕ ⊕ ℕ ↦ ¬k.isLeft) = s₂.map ⟨Sum.inr, Sum.inr_injective⟩ from
        by ext (i | j) <;> simp [s₂], Finset.prod_map, Finset.prod_map]
    rfl
  rw [hinter, (Indep_iff _ _ P).mp hInd _ _ (Finset.measurableSet_biInter s₁ fun i hi ↦
      le_iSup m₁ i _ (hf (Sum.inl i) (Finset.mem_preimage.mp hi)))
    (Finset.measurableSet_biInter s₂ fun j hj ↦
      le_iSup m₂ j _ (hf (Sum.inr j) (Finset.mem_preimage.mp hj))),
    (iIndep_iff _ _).mp ((iIndepFun_iff_iIndep _ _ _).mp hX_indep) s₁
      (fun i hi ↦ hf (Sum.inl i) (Finset.mem_preimage.mp hi)),
    (iIndep_iff _ _).mp ((iIndepFun_iff_iIndep _ _ _).mp hY_indep) s₂
      (fun j hj ↦ hf (Sum.inr j) (Finset.mem_preimage.mp hj)), hProd]

private lemma ae_eq_condExp_zero_of_indep_right {Ω α β : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    (hm : m ≤ mΩ) {U : Ω → α} (hUm : Measurable[m] U) (hU_law : HasLaw U μ P)
    {V : Ω → β} (hVm : Measurable[mΩ] V) (hV_law : HasLaw V ν P)
    (hInd : Indep (MeasurableSpace.comap V inferInstance) m P)
    {W : α → β → ℝ} (_hWm : Measurable fun q : α × β ↦ W q.1 q.2)
    (hW_int : Integrable (fun q : α × β ↦ W q.1 q.2) (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) : P[fun ω ↦ W (U ω) (V ω) | m] =ᵐ[P] 0 := by
  have hf_int : Integrable (fun ω ↦ W (U ω) (V ω)) P :=
    (((indepFun_iff_hasLaw_prodMk_prod hU_law hV_law).mp ((IndepFun_iff_Indep _ _ _).mpr
      (indep_mono hInd.symm (measurable_iff_comap_le.mp hUm) le_rfl))).measurePreserving
      ((hUm.le hm).prodMk hVm)).integrable_comp_of_integrable hW_int
  symm; refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ (integrable_zero Ω ℝ P).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable
  let indU : Ω → ℝ × α := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, U ω)
  have hindU_m : Measurable[m] indU := (@measurable_const ℝ Ω _ m 1).indicator hs |>.prodMk hUm
  have hindU_orig : Measurable[mΩ] indU := hindU_m.le hm
  have hpair_law : P.map (fun ω ↦ (indU ω, V ω)) = (P.map indU).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hindU_orig.aemeasurable hVm.aemeasurable).mp
      ((IndepFun_iff_Indep _ _ _).mpr (indep_mono hInd.symm
        (measurable_iff_comap_le.mp hindU_m) le_rfl)), hV_law.map_eq]
  have : IsProbabilityMeasure (P.map indU) :=
    (Measure.isProbabilityMeasure_map_iff hindU_orig.aemeasurable).mpr inferInstance
  have hsnd : MeasurePreserving (fun z : ℝ × α ↦ z.2) (P.map indU) μ :=
    ⟨measurable_snd, by rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      hindU_orig.aemeasurable, show Prod.snd ∘ indU = U from rfl, hU_law.map_eq]⟩
  have hG_int : Integrable (fun p : (ℝ × α) × β ↦ p.1.1 * W p.1.2 p.2) ((P.map indU).prod ν) :=
    ((hsnd.prod (MeasurePreserving.id ν)).integrable_comp_of_integrable hW_int).bdd_mul (c := 1)
      (measurable_fst.comp measurable_fst).aestronglyMeasurable
      (measurePreserving_fst.quasiMeasurePreserving.ae ((ae_map_iff hindU_orig.aemeasurable
        (measurableSet_le measurable_fst.norm measurable_const)).mpr
        (.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [indU, hω])))
  have hG_asm : AEStronglyMeasurable (fun p : (ℝ × α) × β ↦ p.1.1 * W p.1.2 p.2)
      (P.map (fun ω ↦ (indU ω, V ω))) := by
    rw [hpair_law]; exact hG_int.aestronglyMeasurable
  rw [show ∫ _ in s, (0 : Ω → ℝ) _ ∂P = 0 by simp, ← integral_indicator (hm s hs),
    show (fun ω ↦ s.indicator (fun ω ↦ W (U ω) (V ω)) ω) = fun ω ↦
      (fun p : (ℝ × α) × β ↦ p.1.1 * W p.1.2 p.2) (indU ω, V ω) by
      ext ω; by_cases hω : ω ∈ s <;> simp [indU, hω],
    ← integral_map (hindU_orig.prodMk hVm).aemeasurable hG_asm,
    hpair_law, integral_prod _ hG_int]
  simp_rw [integral_const_mul]; symm; refine integral_eq_zero_of_ae ?_
  filter_upwards [hsnd.quasiMeasurePreserving.ae hW_left] with z hz; simp [hz]

private lemma condExp_infinitePi_W_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hWm : Measurable fun q : α × β ↦ W q.1 q.2)
    (hW_int : Integrable (fun q : α × β ↦ W q.1 q.2) (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    (S₁ S₂ : Set ℕ) (i j : ℕ) (hdisj : (i ∈ S₁ ∧ j ∉ S₂) ∨ (j ∈ S₂ ∧ i ∉ S₁)) :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν))[
        fun p ↦ W (p.1 i) (p.2 j) | infPiFil S₁ S₂] =ᵐ[
      (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)] 0 := by
  let Pinf := (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  have hLf (k : ℕ) : HasLaw (fun p : (ℕ → α) × (ℕ → β) ↦ p.1 k) μ Pinf :=
    ((measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k).comp measurePreserving_fst).hasLaw
  have hLs (k : ℕ) : HasLaw (fun p : (ℕ → α) × (ℕ → β) ↦ p.2 k) ν Pinf :=
    ((measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) k).comp measurePreserving_snd).hasLaw
  have hXf : iIndepFun (fun (k : ℕ) (p : (ℕ → α) × (ℕ → β)) ↦ p.1 k) Pinf :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (k : ℕ) (p : (ℕ → α) × (ℕ → β)) ↦ p.1 k)
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst)).mpr <| by
      rw [show Pinf.map (fun (p : (ℕ → α) × (ℕ → β)) (k : ℕ) ↦ p.1 k) =
        Measure.infinitePi fun _ : ℕ ↦ μ from measurePreserving_fst.map_eq]
      congr 1; funext k; exact (hLf k).map_eq.symm
  have hYs : iIndepFun (fun (k : ℕ) (p : (ℕ → α) × (ℕ → β)) ↦ p.2 k) Pinf :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (k : ℕ) (p : (ℕ → α) × (ℕ → β)) ↦ p.2 k)
      (fun k ↦ (measurable_pi_apply k).comp measurable_snd)).mpr <| by
      rw [show Pinf.map (fun (p : (ℕ → α) × (ℕ → β)) (k : ℕ) ↦ p.2 k) =
        Measure.infinitePi fun _ : ℕ ↦ ν from measurePreserving_snd.map_eq]
      congr 1; funext k; exact (hLs k).map_eq.symm
  have hXY : IndepFun (fun (p : (ℕ → α) × (ℕ → β)) (k : ℕ) ↦ p.1 k)
      (fun (p : (ℕ → α) × (ℕ → β)) (k : ℕ) ↦ p.2 k) Pinf := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change Pinf.map id = (Pinf.map Prod.fst).prod (Pinf.map Prod.snd)
    rw [Measure.map_id, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  let m₀ : ℕ ⊕ ℕ → MeasurableSpace ((ℕ → α) × (ℕ → β)) := Sum.elim
    (fun k ↦ MeasurableSpace.comap (fun p : (ℕ → α) × (ℕ → β) ↦ p.1 k) inferInstance)
    (fun k ↦ MeasurableSpace.comap (fun p : (ℕ → α) × (ℕ → β) ↦ p.2 k) inferInstance)
  have hm_le : ∀ k, m₀ k ≤ (inferInstance : MeasurableSpace ((ℕ → α) × (ℕ → β))) := by
    rintro (i' | j') <;>
      [exact ((measurable_pi_apply i').comp measurable_fst).comap_le;
        exact ((measurable_pi_apply j').comp measurable_snd).comap_le]
  have h_all := iIndep_sumElim_comap hXf hYs hXY
  have hm_eq : (infPiFil S₁ S₂ : MeasurableSpace ((ℕ → α) × (ℕ → β))) =
      ⨆ k ∈ (Sum.inl '' S₁ ∪ Sum.inr '' S₂), m₀ k := by
    simp only [infPiFil, m₀, iSup_union, iSup_image]; rfl
  have hInd_k (k : ℕ ⊕ ℕ) (hk : k ∉ Sum.inl '' S₁ ∪ Sum.inr '' S₂) :
      Indep (m₀ k) (infPiFil S₁ S₂) Pinf := by
    rw [show m₀ k = ⨆ x ∈ ({k} : Set (ℕ ⊕ ℕ)), m₀ x by simp, hm_eq]
    exact indep_iSup_of_disjoint hm_le h_all (Set.disjoint_singleton_left.mpr hk)
  rcases hdisj with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · exact ae_eq_condExp_zero_of_indep_right (infPiFil S₁ S₂) (infPiFil_le S₁ S₂)
      (measurable_infPiFil_fst hi) (hLf i) ((measurable_pi_apply j).comp measurable_snd)
      (hLs j) (hInd_k (Sum.inr j) (by simp [hj])) hWm hW_int hW_left
  · exact ae_eq_condExp_zero_of_indep_right (infPiFil S₁ S₂) (infPiFil_le S₁ S₂)
      (measurable_infPiFil_snd hj) (hLs j) ((measurable_pi_apply i).comp measurable_fst)
      (hLf i) (hInd_k (Sum.inl i) (by simp [hi])) (hWm.comp measurable_swap)
      (Measure.measurePreserving_swap.integrable_comp_of_integrable hW_int) hW_right

private lemma condExp_add_finsetSum_eq {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    {g : Ω → ℝ} (hgm : StronglyMeasurable[m] g) (hg : Integrable g P)
    {s : Finset ℕ} {F : ℕ → Ω → ℝ} (hF : ∀ k ∈ s, Integrable (F k) P)
    (hF0 : ∀ k ∈ s, P[F k | m] =ᵐ[P] 0) :
    P[fun ω ↦ g ω + ∑ k ∈ s, F k ω | m] =ᵐ[P] g := by
  have h0 : P[fun ω ↦ ∑ k ∈ s, F k ω | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_finsetSum (m := m) (μ := P) hF,
      (Filter.eventually_all_finset s).mpr hF0] with ω hp hall
    have h1 : P[∑ k ∈ s, F k | m] ω = (∑ k ∈ s, P[F k | m]) ω := hp
    rw [show (fun ω ↦ ∑ k ∈ s, F k ω) = ∑ k ∈ s, F k from funext fun _ ↦ by
      simp [Finset.sum_apply], h1, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk ↦ hall k hk
  filter_upwards [condExp_add hg (integrable_finsetSum s hF) m, h0] with ω hadd hp
  have hce : P[g | m] ω = g ω := congrArg (fun f ↦ f ω) (condExp_of_stronglyMeasurable hm hgm hg)
  have ha : P[g + fun ω ↦ ∑ k ∈ s, F k ω | m] ω =
      (P[g | m] + P[fun ω ↦ ∑ k ∈ s, F k ω | m]) ω := hadd
  have hp' : P[fun ω ↦ ∑ k ∈ s, F k ω | m] ω = 0 := hp
  change P[g + fun ω ↦ ∑ k ∈ s, F k ω | m] ω = g ω
  rw [ha, Pi.add_apply, hce, hp', add_zero]

private lemma exists_measurable_ae_eq_doublyCentered {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0) :
    ∃ W' : α → β → ℝ, (Measurable fun q : α × β ↦ W' q.1 q.2) ∧
      ((fun q : α × β ↦ W' q.1 q.2) =ᵐ[μ.prod ν] fun q ↦ W q.1 q.2) ∧
      (∀ᵐ x ∂μ, ∫ y, W' x y ∂ν = 0) ∧ (∀ᵐ y ∂ν, ∫ x, W' x y ∂μ = 0) := by
  let W' : α → β → ℝ := fun a b ↦ hW2.aestronglyMeasurable.mk (fun q : α × β ↦ W q.1 q.2) (a, b)
  have hW'_ae : (fun q : α × β ↦ W' q.1 q.2) =ᵐ[μ.prod ν] (fun q ↦ W q.1 q.2) :=
    hW2.aestronglyMeasurable.ae_eq_mk.symm
  refine ⟨W', hW2.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hW'_ae, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod hW'_ae, hW_left] with x hx h0
    rw [integral_congr_ae hx, h0]
  · filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hW'_ae), hW_right] with y hy h0
    simp only [Prod.fst_swap, Prod.snd_swap] at hy; rw [integral_congr_ae hy, h0]

private lemma integral_mul_twoSampleDegenerate_eq_zero {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    {i₁ i₂ j₁ j₂ : ℕ} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ∫ p : (ℕ → α) × (ℕ → β), W (p.1 i₁) (p.2 j₁) * W (p.1 i₂) (p.2 j₂)
        ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) = 0 := by
  let Pinf := (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  obtain ⟨W', hW'_meas, hW'_ae, hW'_left, hW'_right⟩ :=
    exists_measurable_ae_eq_doublyCentered μ ν hW2 hW_left hW_right
  have hW'_mem := hW2.ae_eq hW'_ae.symm
  have h_ae (i j : ℕ) : (fun p : (ℕ → α) × (ℕ → β) ↦ W (p.1 i) (p.2 j)) =ᵐ[Pinf]
      (fun p ↦ W' (p.1 i) (p.2 j)) :=
    (infPi_mp_eval μ ν i j).quasiMeasurePreserving.ae hW'_ae.symm
  rw [integral_congr_ae (show (fun p : (ℕ → α) × (ℕ → β) ↦
      W (p.1 i₁) (p.2 j₁) * W (p.1 i₂) (p.2 j₂)) =ᵐ[Pinf]
      fun p ↦ W' (p.1 i₁) (p.2 j₁) * W' (p.1 i₂) (p.2 j₂) from by
      filter_upwards [h_ae i₁ j₁, h_ae i₂ j₂] with p h1 h2; rw [h1, h2])]
  let S₁ : Set ℕ := if i₁ = i₂ then {i₁, i₂} else {i₂}
  let S₂ : Set ℕ := if i₁ = i₂ then {j₂} else {j₁, j₂}
  have hm1 : MemLp (fun p : (ℕ → α) × (ℕ → β) ↦ W' (p.1 i₁) (p.2 j₁)) 2 Pinf :=
    hW'_mem.comp_measurePreserving (infPi_mp_eval μ ν i₁ j₁)
  have hm2 : MemLp (fun p : (ℕ → α) × (ℕ → β) ↦ W' (p.1 i₂) (p.2 j₂)) 2 Pinf :=
    hW'_mem.comp_measurePreserving (infPi_mp_eval μ ν i₂ j₂)
  have hi₂_mem : i₂ ∈ S₁ := by dsimp only [S₁]; split_ifs <;> simp
  have hj₂_mem : j₂ ∈ S₂ := by dsimp only [S₂]; split_ifs <;> simp
  rw [← integral_condExp (infPiFil_le S₁ S₂)]; refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right
    (hW'_meas.comp ((measurable_infPiFil_fst hi₂_mem).prodMk
      (measurable_infPiFil_snd hj₂_mem))).stronglyMeasurable
    (hm1.integrable_mul hm2) (hm1.integrable one_le_two),
    condExp_infinitePi_W_eq_zero μ ν hW'_meas (hW'_mem.integrable one_le_two)
      hW'_left hW'_right S₁ S₂ i₁ j₁ (by
        by_cases hi : i₁ = i₂
        · left; have hj : j₁ ≠ j₂ := fun hj' ↦ hne (Prod.ext hi hj'); simp [S₁, S₂, hi, hj]
        · right; simp [S₁, S₂, hi])] with p hp hc0
  have hp' : Pinf[fun x ↦ W' (x.1 i₁) (x.2 j₁) * W' (x.1 i₂) (x.2 j₂) | infPiFil S₁ S₂] p =
      Pinf[fun x ↦ W' (x.1 i₁) (x.2 j₁) | infPiFil S₁ S₂] p * W' (p.1 i₂) (p.2 j₂) := hp
  have hc0' : Pinf[fun x ↦ W' (x.1 i₁) (x.2 j₁) | infPiFil S₁ S₂] p = 0 := hc0
  rw [show Pinf[fun x ↦ W' (x.1 i₁) (x.2 j₁) * W' (x.1 i₂) (x.2 j₂) | infPiFil S₁ S₂] p = 0 from
    by rw [hp', hc0', zero_mul]]; rfl

/-- Exact $L^2$ orthogonality identity on `(Measure.infinitePi _).prod (Measure.infinitePi _)`. -/
theorem integral_sq_twoSampleDegenerateSum_infinitePi_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    (a b : ℕ) :
    ∫ p : (ℕ → α) × (ℕ → β),
        (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, W (p.1 i) (p.2 j)) ^ 2
        ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) =
      (a : ℝ) * (b : ℝ) * ∫ q : α × β, (W q.1 q.2) ^ 2 ∂(μ.prod ν) := by
  classical
  let Pinf := (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  have hmem (i j : ℕ) : MemLp (fun p : (ℕ → α) × (ℕ → β) ↦ W (p.1 i) (p.2 j)) 2 Pinf :=
    hW2.comp_measurePreserving (infPi_mp_eval μ ν i j)
  have h_expand (p : (ℕ → α) × (ℕ → β)) :
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, W (p.1 i) (p.2 j)) ^ 2 =
        ∑ ab₁ ∈ Finset.range a ×ˢ Finset.range b, ∑ ab₂ ∈ Finset.range a ×ˢ Finset.range b,
          W (p.1 ab₁.1) (p.2 ab₁.2) * W (p.1 ab₂.1) (p.2 ab₂.2) := by
    rw [← Finset.sum_product' (s := Finset.range a) (t := Finset.range b)
      (f := fun i j ↦ W (p.1 i) (p.2 j)), sq, Finset.sum_mul_sum]
  simp_rw [h_expand]
  rw [integral_finsetSum _ fun ab₁ _ ↦
    integrable_finsetSum _ fun ab₂ _ ↦ (hmem ab₁.1 ab₁.2).integrable_mul (hmem ab₂.1 ab₂.2)]
  have h_row (ab₁ : ℕ × ℕ) (hab₁ : ab₁ ∈ Finset.range a ×ˢ Finset.range b) :
      ∫ p : (ℕ → α) × (ℕ → β), ∑ ab₂ ∈ Finset.range a ×ˢ Finset.range b,
          W (p.1 ab₁.1) (p.2 ab₁.2) * W (p.1 ab₂.1) (p.2 ab₂.2) ∂Pinf =
        ∫ q : α × β, (W q.1 q.2) ^ 2 ∂(μ.prod ν) := by
    rw [integral_finsetSum (s := Finset.range a ×ˢ Finset.range b)
        (f := fun (ab₂ : ℕ × ℕ) (p : (ℕ → α) × (ℕ → β)) ↦
          W (p.1 ab₁.1) (p.2 ab₁.2) * W (p.1 ab₂.1) (p.2 ab₂.2))
        (fun ab₂ _ ↦ (hmem ab₁.1 ab₁.2).integrable_mul (hmem ab₂.1 ab₂.2)),
      Finset.sum_eq_single ab₁ (fun ab₂ _ hne ↦
        integral_mul_twoSampleDegenerate_eq_zero μ ν hW2 hW_left hW_right hne.symm)
        (fun hnot ↦ absurd hab₁ hnot)]
    simp_rw [← sq]
    exact integral_comp_mp (infPi_mp_eval μ ν ab₁.1 ab₁.2) (hW2.aestronglyMeasurable.pow 2)
  rw [Finset.sum_congr rfl h_row, Finset.sum_const, Finset.card_product, Finset.card_range,
    Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Exact fixed-sample $L^2$ remainder formula for $1 \le m$ and $1 \le n$:
$\mathbb{E}[R_{m, n}^2] = (\mathrm{Var}(h) - \mathrm{Var}(\varphi_1) - \mathrm{Var}(\varphi_2))
/ (m n)$. -/
theorem integral_sq_twoSampleUStatRemainder_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → β → ℝ} (hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν)) :
    ∫ q : (Fin m → α) × (Fin n → β), (twoSampleUStatRemainder μ ν h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) =
      (Var[fun q : α × β ↦ h q.1 q.2; μ.prod ν] -
        Var[twoSampleProjLeft μ ν h; μ] - Var[twoSampleProjRight μ ν h; ν]) /
        ((m : ℝ) * (n : ℝ)) := by
  let Pmn := (Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)
  have hh_int := hh2.integrable one_le_two
  have hW2 := memLp_two_twoSampleDegenerateKernel μ ν hh2
  have hrem_mem : MemLp (fun q : (Fin m → α) × (Fin n → β) ↦
      twoSampleUStatRemainder μ ν h q.1 q.2) 2 Pmn := by
    simp_rw [twoSampleUStatRemainder_eq_sum_degenerateKernel hm hn μ ν h]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
      hW2.comp_measurePreserving ((measurePreserving_eval (fun _ : Fin m ↦ μ) i).prod
        (measurePreserving_eval (fun _ : Fin n ↦ ν) j))).const_mul _
  have hcmp := integral_comp_mp ((measurePreserving_takeFin_infinitePi μ m).prod
    (measurePreserving_takeFin_infinitePi ν n)) (hrem_mem.aestronglyMeasurable.pow 2)
  simp only [Pi.pow_apply] at hcmp; rw [← hcmp]; dsimp only [Prod.map]
  have h_sum_eq (p : (ℕ → α) × (ℕ → β)) :
      ∑ i : Fin m, ∑ j : Fin n, twoSampleDegenerateKernel μ ν h (p.1 i.val) (p.2 j.val) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          twoSampleDegenerateKernel μ ν h (p.1 i) (p.2 j) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin n,
      twoSampleDegenerateKernel μ ν h (p.1 i) (p.2 j.val)) m]
    exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range
      (fun j ↦ twoSampleDegenerateKernel μ ν h (p.1 i) (p.2 j)) n
  simp_rw [twoSampleUStatRemainder_eq_sum_degenerateKernel hm hn μ ν h, mul_pow, h_sum_eq,
    integral_const_mul]
  rw [integral_sq_twoSampleDegenerateSum_infinitePi_eq μ ν hW2
    (ae_integral_twoSampleDegenerateKernel_right μ ν hh_int)
    (ae_integral_twoSampleDegenerateKernel_left μ ν hh_int) m n,
    integral_sq_twoSampleDegenerateKernel_eq μ ν hh2]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- Fixed-sample $L^2$ remainder bound $C^2 / (m n)$ for a.e. $C$-bounded kernels. -/
theorem integral_sq_twoSampleUStatRemainder_le_of_abs_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → β → ℝ} (hh_meas : AEStronglyMeasurable (fun q : α × β ↦ h q.1 q.2) (μ.prod ν))
    {C : ℝ} (hC : 0 ≤ C) (hh_bd : ∀ᵐ q ∂(μ.prod ν), |h q.1 q.2| ≤ C) :
    ∫ q : (Fin m → α) × (Fin n → β), (twoSampleUStatRemainder μ ν h q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)) ≤
      C ^ 2 / ((m : ℝ) * (n : ℝ)) := by
  have hh2 : MemLp (fun q : α × β ↦ h q.1 q.2) 2 (μ.prod ν) :=
    MemLp.of_bound hh_meas C (hh_bd.mono fun q hq ↦ by simpa [Real.norm_eq_abs] using hq)
  rw [integral_sq_twoSampleUStatRemainder_eq hm hn μ ν hh2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsq_le : ∫ q : α × β, ((fun q : α × β ↦ h q.1 q.2) ^ 2) q ∂(μ.prod ν) ≤ C ^ 2 := by
    refine (integral_mono_ae hh2.integrable_sq (integrable_const _)
      (hh_bd.mono fun q hq ↦ ?_)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    dsimp only [Pi.pow_apply]; rw [← sq_abs (h q.1 q.2)]
    exact sq_le_sq' (by linarith [abs_nonneg (h q.1 q.2)]) hq
  rw [variance_eq_sub hh2]
  linarith [sq_nonneg (∫ q : α × β, h q.1 q.2 ∂(μ.prod ν)),
    variance_nonneg (twoSampleProjLeft μ ν h) μ, variance_nonneg (twoSampleProjRight μ ν h) ν]

private lemma stronglyMeasurable_finsetSup'_abs {Ω ι : Type*} [m : MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ b ∈ s, StronglyMeasurable[m] (f b)) :
    StronglyMeasurable[m] (fun ω ↦ s.sup' hs fun b ↦ |f b ω|) := by
  rw [show (fun ω ↦ s.sup' hs fun b ↦ |f b ω|) = s.sup' hs fun b ω ↦ |f b ω| from
    funext fun ω ↦ (Finset.sup'_apply hs (fun b ω ↦ |f b ω|) ω).symm]
  exact Finset.sup'_induction (s := s) (H := hs) (f := fun b ω ↦ |f b ω|)
    (p := fun g : Ω → ℝ ↦ StronglyMeasurable[m] g) (fun _ ha _ hb ↦ ha.sup hb)
    fun b hb ↦ by simpa only [Real.norm_eq_abs] using (hf b hb).norm

private lemma aestronglyMeasurable_finsetSup'_abs {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ b ∈ s, AEStronglyMeasurable (f b) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun b ↦ |f b ω|) P := by
  rw [show (fun ω ↦ s.sup' hs fun b ↦ |f b ω|) = s.sup' hs fun b ω ↦ |f b ω| from
    funext fun ω ↦ (Finset.sup'_apply hs (fun b ω ↦ |f b ω|) ω).symm]
  exact Finset.sup'_induction (s := s) (H := hs) (f := fun b ω ↦ |f b ω|)
    (p := fun g : Ω → ℝ ↦ AEStronglyMeasurable g P) (fun _ ha _ hb ↦ ha.sup hb)
    fun b hb ↦ by simpa only [Real.norm_eq_abs] using (hf b hb).norm

private lemma aesm_twoSampleDegenerateSum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν)) (a b : ℕ) :
    AEStronglyMeasurable (fun p : (ℕ → α) × (ℕ → β) ↦
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, W (p.1 i) (p.2 j))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  rw [show (fun p : (ℕ → α) × (ℕ → β) ↦
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, W (p.1 i) (p.2 j)) =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, (fun p ↦ W (p.1 i) (p.2 j)) from
    funext fun _ ↦ by simp only [Finset.sum_apply]]
  exact Finset.aestronglyMeasurable_sum _ fun i _ ↦ Finset.aestronglyMeasurable_sum _ fun j _ ↦
    (hW2.comp_measurePreserving (infPi_mp_eval μ ν i j)).aestronglyMeasurable

private lemma integral_sq_sup_twoSampleDegenerateSum_infinitePi_le_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hW_meas : Measurable fun q : α × β ↦ W q.1 q.2)
    (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    (M N : ℕ) :
    ∫ p : (ℕ → α) × (ℕ → β),
        (Finset.sup' ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1)))
          (Finset.Nonempty.product Finset.nonempty_range_add_one Finset.nonempty_range_add_one)
          fun ab ↦ |∑ i ∈ Finset.range ab.1, ∑ j ∈ Finset.range ab.2, W (p.1 i) (p.2 j)|) ^ 2
        ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) ≤
      16 * (M : ℝ) * (N : ℝ) * ∫ q : α × β, (W q.1 q.2) ^ 2 ∂(μ.prod ν) := by
  let Pinf := (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  have hW_mem (i j : ℕ) : MemLp (fun p : (ℕ → α) × (ℕ → β) ↦ W (p.1 i) (p.2 j)) 2 Pinf :=
    hW2.comp_measurePreserving (infPi_mp_eval μ ν i j)
  have hW_int := hW2.integrable one_le_two
  let S (a b : ℕ) (p : (ℕ → α) × (ℕ → β)) : ℝ :=
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, W (p.1 i) (p.2 j)
  have hS_mem (a b : ℕ) : MemLp (S a b) 2 Pinf :=
    memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦ hW_mem i j
  have hS_meas (S₁ S₂ : Set ℕ) {a b : ℕ} (ha : ∀ i ∈ Finset.range a, i ∈ S₁)
      (hb : ∀ j ∈ Finset.range b, j ∈ S₂) : StronglyMeasurable[infPiFil S₁ S₂] (S a b) :=
    Measurable.stronglyMeasurable (mα := infPiFil S₁ S₂) <|
      Finset.measurable_sum (Finset.range a) fun i hi ↦ Finset.measurable_sum (Finset.range b)
        fun j hj ↦ hW_meas.comp ((measurable_infPiFil_fst (ha i hi)).prodMk
          (measurable_infPiFil_snd (hb j hj)))
  let ℱY : Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → α) × (ℕ → β))) :=
    { seq := fun b ↦ infPiFil (Set.Iio M) (Set.Iio b)
      mono' := fun _ _ hb ↦ sup_le_sup_left
        (biSup_mono fun j hj ↦ lt_of_lt_of_le (Set.mem_Iio.mp hj) hb) _
      le' := fun b ↦ infPiFil_le _ (Set.Iio b) }
  have hSY_adp : StronglyAdapted ℱY (fun b ↦ S M b) := fun b ↦
    hS_meas _ _ (fun _ hi ↦ Finset.mem_range.mp hi) (fun _ hj ↦ Finset.mem_range.mp hj)
  have hSY_mg : Martingale (fun b ↦ S M b) ℱY Pinf := by
    refine martingale_nat hSY_adp (fun b ↦ (hS_mem M b).integrable one_le_two) fun b ↦ ?_
    rw [show S M (b + 1) = fun p ↦ S M b p + ∑ i ∈ Finset.range M, W (p.1 i) (p.2 b) from
      funext fun p ↦ by simp [S, Finset.sum_range_succ, Finset.sum_add_distrib]]
    exact (condExp_add_finsetSum_eq (ℱY b) (ℱY.le b) (hSY_adp b)
      ((hS_mem M b).integrable one_le_two) (fun i _ ↦ (hW_mem i b).integrable one_le_two)
      fun i hi ↦ condExp_infinitePi_W_eq_zero μ ν hW_meas hW_int hW_left hW_right (Set.Iio M)
        (Set.Iio b) i b
        (Or.inl ⟨Finset.mem_range.mp hi, Set.mem_Iio.not.mpr (lt_irrefl b)⟩)).symm
  have h_inner_bound : ∫ p : (ℕ → α) × (ℕ → β), (Finset.sup' (Finset.range (N + 1))
        Finset.nonempty_range_add_one fun b ↦ |S M b p|) ^ 2 ∂Pinf ≤
      4 * ∫ p, (S M N p) ^ 2 ∂Pinf := by
    have hdoob := MeasureTheory.Martingale.integral_rpow_partialSups_norm_le hSY_mg
      (p := 2) (by norm_num) (by simpa only [ENNReal.ofReal_ofNat] using hS_mem M N)
    simp only [Pi.partialSups_apply, partialSups_eq_sup'_range, Real.norm_eq_abs,
      Real.rpow_two] at hdoob
    norm_num at hdoob; exact hdoob
  let M_Y (a : ℕ) (p : (ℕ → α) × (ℕ → β)) : ℝ :=
    Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one fun b ↦ |S a b p|
  let ℱX : Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → α) × (ℕ → β))) :=
    { seq := fun a ↦ infPiFil (Set.Iio a) (Set.Iio (N + 1))
      mono' := fun _ _ ha ↦ sup_le_sup_right
        (biSup_mono fun i hi ↦ lt_of_lt_of_le (Set.mem_Iio.mp hi) ha) _
      le' := fun a ↦ infPiFil_le (Set.Iio a) _ }
  have hS_adpX (a b : ℕ) (hb : b ∈ Finset.range (N + 1)) : StronglyMeasurable[ℱX a] (S a b) :=
    hS_meas _ _ (fun _ hi ↦ Finset.mem_range.mp hi)
      fun _ hj ↦ lt_trans (Finset.mem_range.mp hj) (Finset.mem_range.mp hb)
  have hMY_adp : StronglyAdapted ℱX M_Y := fun a ↦
    @stronglyMeasurable_finsetSup'_abs ((ℕ → α) × (ℕ → β)) ℕ (ℱX a) (Finset.range (N + 1))
      Finset.nonempty_range_add_one (fun b p ↦ S a b p) (hS_adpX a)
  have hMY_mem (a : ℕ) : MemLp (M_Y a) 2 Pinf := by
    have h_aem : AEStronglyMeasurable (M_Y a) Pinf :=
      ((hMY_adp a).mono (ℱX.le a)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq h_aem).mpr <|
      (integrable_finsetSum (Finset.range (N + 1)) fun b _ ↦
        (hS_mem a b).integrable_sq).mono' (h_aem.pow 2) (.of_forall fun p ↦ ?_)
    obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (N + 1))
      Finset.nonempty_range_add_one (fun b ↦ |S a b p|)
    calc ‖M_Y a p ^ 2‖ = (S a b₀ p) ^ 2 := by
          dsimp only [M_Y]; rw [Real.norm_of_nonneg (sq_nonneg _), hb₀_eq, sq_abs]
      _ ≤ ∑ b ∈ Finset.range (N + 1), (S a b p) ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ S a b p ^ 2) (fun _ _ ↦ sq_nonneg _) hb₀
  have hMY_sub : Submartingale M_Y ℱX Pinf := by
    refine submartingale_nat hMY_adp (fun a ↦ (hMY_mem a).integrable one_le_two) fun a ↦ ?_
    have h_abs_le (b : ℕ) (hb : b ∈ Finset.range (N + 1)) :
        (fun p ↦ |S a b p|) ≤ᵐ[Pinf] Pinf[M_Y (a + 1) | ℱX a] := by
      have h_step : Pinf[S (a + 1) b | ℱX a] =ᵐ[Pinf] S a b := by
        rw [show S (a + 1) b = fun p ↦ S a b p + ∑ j ∈ Finset.range b, W (p.1 a) (p.2 j) from
          funext fun p ↦ by simp [S, Finset.sum_range_succ]]
        exact condExp_add_finsetSum_eq (ℱX a) (ℱX.le a) (hS_adpX a b hb)
          ((hS_mem a b).integrable one_le_two) (fun j _ ↦ (hW_mem a j).integrable one_le_two)
          fun j hj ↦ condExp_infinitePi_W_eq_zero μ ν hW_meas hW_int hW_left hW_right (Set.Iio a)
            (Set.Iio (N + 1)) a j (Or.inr ⟨lt_trans (Finset.mem_range.mp hj)
              (Finset.mem_range.mp hb), Set.mem_Iio.not.mpr (lt_irrefl a)⟩)
      have hpos := condExp_mono (m := ℱX a) ((hS_mem (a + 1) b).integrable one_le_two)
        ((hMY_mem (a + 1)).integrable one_le_two)
        (.of_forall fun p ↦ (le_abs_self _).trans (Finset.le_sup' (fun b' ↦ |S (a + 1) b' p|) hb))
      have hneg := condExp_mono (m := ℱX a) ((hS_mem (a + 1) b).neg.integrable one_le_two)
        ((hMY_mem (a + 1)).integrable one_le_two)
        (.of_forall fun p ↦ (neg_le_abs _).trans (Finset.le_sup' (fun b' ↦ |S (a + 1) b' p|) hb))
      filter_upwards [h_step, hpos, hneg, condExp_neg (S (a + 1) b) (ℱX a) (μ := Pinf)] with
        p h1 h2 h3 h4
      have h3' : -Pinf[S (a + 1) b | ℱX a] p ≤ Pinf[M_Y (a + 1) | ℱX a] p := by
        simpa only [Pi.neg_apply, h4] using h3
      exact abs_le.mpr ⟨by linarith [h1], by simpa [h1] using h2⟩
    filter_upwards [(Filter.eventually_all_finset (Finset.range (N + 1))).mpr h_abs_le] with p hp
    exact Finset.sup'_le _ _ hp
  have hsup_eq (p : (ℕ → α) × (ℕ → β)) (H : (Finset.range (M + 1)).Nonempty) :
      (Finset.range (M + 1)).sup' H (fun a ↦ M_Y a p) =
        ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1))).sup'
          (Finset.nonempty_range_add_one.product Finset.nonempty_range_add_one)
          (fun ab ↦ |S ab.1 ab.2 p|) :=
    (Finset.sup'_product_left
      (Finset.nonempty_range_add_one.product Finset.nonempty_range_add_one)
      (fun ab ↦ |S ab.1 ab.2 p|)).symm
  have h_outer_doob := hMY_sub.integral_sq_partialSups_le_strong
    (.of_forall fun p ↦ by simp [M_Y, S]) M (hMY_mem M)
  simp_rw [Pi.partialSups_apply, partialSups_eq_sup'_range, hsup_eq] at h_outer_doob
  have hMY_0 : ∫ p, (M_Y 0 p) ^ 2 ∂Pinf = 0 := by simp [M_Y, S]
  have hSMN_sq := integral_sq_twoSampleDegenerateSum_infinitePi_eq μ ν hW2 hW_left hW_right M N
  linarith [h_outer_doob, hMY_0, h_inner_bound, hSMN_sq]

/-- **Cairoli's two-parameter Doob $L^2$ maximal inequality** on
`(Measure.infinitePi _).prod (Measure.infinitePi _)`. -/
theorem integral_sq_sup_twoSampleDegenerateSum_infinitePi_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    (M N : ℕ) :
    ∫ p : (ℕ → α) × (ℕ → β),
        (Finset.sup' ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1)))
          (Finset.Nonempty.product Finset.nonempty_range_add_one Finset.nonempty_range_add_one)
          fun ab ↦ |∑ i ∈ Finset.range ab.1, ∑ j ∈ Finset.range ab.2, W (p.1 i) (p.2 j)|) ^ 2
        ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) ≤
      16 * (M : ℝ) * (N : ℝ) * ∫ q : α × β, (W q.1 q.2) ^ 2 ∂(μ.prod ν) := by
  let Pinf := (Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  obtain ⟨W', hW'_meas, hW'_ae, hW'_left, hW'_right⟩ :=
    exists_measurable_ae_eq_doublyCentered μ ν hW2 hW_left hW_right
  have h_all_ij : ∀ᵐ p ∂Pinf, ∀ i ∈ Finset.range (M + 1), ∀ j ∈ Finset.range (N + 1),
      W (p.1 i) (p.2 j) = W' (p.1 i) (p.2 j) :=
    (Filter.eventually_all_finset (Finset.range (M + 1))).mpr fun i _ ↦
      (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun j _ ↦
        (infPi_mp_eval μ ν i j).quasiMeasurePreserving.ae hW'_ae.symm
  let supF (w : α → β → ℝ) (p : (ℕ → α) × (ℕ → β)) : ℝ :=
    (Finset.sup' ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1)))
      (Finset.Nonempty.product Finset.nonempty_range_add_one Finset.nonempty_range_add_one)
      fun ab ↦ |∑ i ∈ Finset.range ab.1, ∑ j ∈ Finset.range ab.2, w (p.1 i) (p.2 j)|) ^ 2
  have hcongr_lhs : ∫ p, supF W p ∂Pinf = ∫ p, supF W' p ∂Pinf := by
    refine integral_congr_ae (h_all_ij.mono fun p hp ↦ congrArg (· ^ 2) <|
      Finset.sup'_congr (H := Finset.Nonempty.product Finset.nonempty_range_add_one
        Finset.nonempty_range_add_one) rfl fun ab hab ↦ congrArg (|·|) ?_)
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
      hp i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Finset.mem_range.mp ha)))
        j (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hj) (Finset.mem_range.mp hb)))
  change ∫ p, supF W p ∂Pinf ≤ _
  rw [hcongr_lhs, integral_congr_ae (hW'_ae.symm.mono fun q hq ↦ congrArg (· ^ 2) hq)]
  exact integral_sq_sup_twoSampleDegenerateSum_infinitePi_le_of_measurable μ ν
    hW'_meas (hW2.ae_eq hW'_ae.symm) hW'_left hW'_right M N

private lemma hasLaw_prod_infinitePi_of_iIndepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β}
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hX_law : ∀ i, HasLaw (X i) μ P) (hY_law : ∀ j, HasLaw (Y j) ν P)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    HasLaw (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P := by
  have hXa := aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  have hYa := aemeasurable_pi_iff.mpr fun j ↦ (hY_law j).aemeasurable
  refine ⟨hXa.prodMk hYa, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hXa hYa).mp hXY_indep,
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun i ↦ (hX_law i).aemeasurable).mp hX_indep,
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun j ↦ (hY_law j).aemeasurable).mp hY_indep]
  congr 2 <;> [funext i; funext j] <;> [exact (hX_law i).map_eq; exact (hY_law j).map_eq]

/-- Exact $L^2$ orthogonality identity on an arbitrary probability space $(\Omega, P)$ with
independent i.i.d. sequences $X \sim \mu^{\otimes \mathbb{N}}$ and
$Y \sim \nu^{\otimes \mathbb{N}}$. -/
theorem integral_sq_twoSampleDegenerateSum_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hX_law : ∀ i, HasLaw (X i) μ P) (hY_law : ∀ j, HasLaw (Y j) ν P)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    (a b : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, W (X i ω) (Y j ω)) ^ 2 ∂P =
      (a : ℝ) * (b : ℝ) * ∫ q : α × β, (W q.1 q.2) ^ 2 ∂(μ.prod ν) :=
  ((hasLaw_prod_infinitePi_of_iIndepFun hX_law hY_law hX_indep hY_indep hXY_indep).integral_comp
    ((aesm_twoSampleDegenerateSum μ ν hW2 a b).pow 2)).trans
    (integral_sq_twoSampleDegenerateSum_infinitePi_eq μ ν hW2 hW_left hW_right a b)

/-- **Cairoli's two-parameter Doob $L^2$ maximal inequality** on an arbitrary probability space
$(\Omega, P)$ with independent i.i.d. sequences $X \sim \mu^{\otimes \mathbb{N}}$ and
$Y \sim \nu^{\otimes \mathbb{N}}$. -/
theorem integral_sq_sup_twoSampleDegenerateSum_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hX_law : ∀ i, HasLaw (X i) μ P) (hY_law : ∀ j, HasLaw (Y j) ν P)
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    {W : α → β → ℝ} (hW2 : MemLp (fun q : α × β ↦ W q.1 q.2) 2 (μ.prod ν))
    (hW_left : ∀ᵐ x ∂μ, ∫ y, W x y ∂ν = 0) (hW_right : ∀ᵐ y ∂ν, ∫ x, W x y ∂μ = 0)
    (M N : ℕ) :
    ∫ ω, (Finset.sup' ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1)))
          (Finset.Nonempty.product Finset.nonempty_range_add_one Finset.nonempty_range_add_one)
          fun ab ↦ |∑ i ∈ Finset.range ab.1, ∑ j ∈ Finset.range ab.2, W (X i ω) (Y j ω)|) ^ 2
        ∂P ≤ 16 * (M : ℝ) * (N : ℝ) * ∫ q : α × β, (W q.1 q.2) ^ 2 ∂(μ.prod ν) := by
  have hΦ := hasLaw_prod_infinitePi_of_iIndepFun hX_law hY_law hX_indep hY_indep hXY_indep
  have h_asm := aestronglyMeasurable_finsetSup'_abs
    (Finset.Nonempty.product Finset.nonempty_range_add_one Finset.nonempty_range_add_one :
      ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1))).Nonempty)
    (fun ab (p : (ℕ → α) × (ℕ → β)) ↦
      ∑ i ∈ Finset.range ab.1, ∑ j ∈ Finset.range ab.2, W (p.1 i) (p.2 j))
    fun ab _ ↦ aesm_twoSampleDegenerateSum μ ν hW2 ab.1 ab.2
  exact (hΦ.integral_comp (h_asm.pow 2)).trans_le
    (integral_sq_sup_twoSampleDegenerateSum_infinitePi_le μ ν hW2 hW_left hW_right M N)

end ProbabilityTheory
