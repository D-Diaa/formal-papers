module

public import PaperLib.Dynamics.OrnsteinWeiss.Basic
public import TauCeti.GroupTheory.Amenable.Foelner

import PaperLib.Dynamics.TopologicalEntropy.AmenableFoelner
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Amenable Kolmogorov–Sinai Entropy under Countable-to-One Factors

This module proves that a countable-to-one `G`-equivariant measure-preserving factor map between
probability-preserving actions of a countable infinite amenable group on standard Borel spaces
preserves amenable Kolmogorov–Sinai entropy
(`MeasureTheory.amenableKSEntropy_eq_of_countable_fibers`).

## Main declarations

- `MeasureTheory.amenableKSEntropy_eq_of_countable_fibers`: if `π : X → Y` is a `G`-equivariant
  measure-preserving factor map between actions of a countable infinite group `G` admitting Følner
  sets on standard Borel probability spaces `(X, μ)` and `(Y, ν)` such that every fiber `π ⁻¹' {y}`
  is countable, then `amenableKSEntropy G μ = amenableKSEntropy G ν`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace MeasureTheory

section FinpartitionHelpers

private lemma univ_ne_bot_of_nonempty (X : Type*) [Nonempty X] : (Set.univ : Set X) ≠ ⊥ := by
  rw [Set.bot_eq_empty]
  exact Set.Nonempty.ne_empty ⟨Classical.arbitrary X, Set.mem_univ _⟩

private lemma card_parts_top_le' {X : Type*} :
    (⊤ : Finpartition (Set.univ : Set X)).parts.card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  have ha' := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ ha)
  have hb' := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hb)
  exact ha'.trans hb'.symm

private lemma card_parts_preimage_le' {X Y : Type*}
    (P : Finpartition (Set.univ : Set Y)) (f : X → Y) :
    (P.preimage f).parts.card ≤ P.parts.card := by
  rw [Finpartition.parts_preimage]
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le

private lemma sum_erase_empty_image' {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

private lemma sum_parts_preimage' {X Y M : Type*} [AddCommMonoid M]
    (P : Finpartition (Set.univ : Set Y)) (f : X → Y) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (P.preimage f).parts, g B = ∑ A ∈ P.parts, g (f ⁻¹' A) :=
  sum_erase_empty_image' P.parts (f ⁻¹' ·)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage f) g hg

private lemma sum_parts_inf' {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image' (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← Finset.sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

end FinpartitionHelpers

section CondShearer

private lemma condPartitionEntropy_infFin_eq_sum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (P : Fin n → Finpartition (Set.univ : Set X))
      (R₀ : Finpartition (Set.univ : Set X)),
      condPartitionEntropy μ (Finpartition.infFin n P) R₀ =
        ∑ i : Fin n, condPartitionEntropy μ (P i)
          ((Finpartition.infFin i.1 fun j : Fin i.1 ↦
            P (Fin.castLT j (lt_trans j.2 i.2))) ⊓ R₀)
  | 0, P, R₀ => by simp [condPartitionEntropy_def]
  | n + 1, P, R₀ => by
    let P' : Fin n → Finpartition (Set.univ : Set X) := fun j ↦ P j.castSucc
    have hstep : condPartitionEntropy μ (Finpartition.infFin (n + 1) P) R₀ =
        condPartitionEntropy μ (Finpartition.infFin n P') R₀ +
          condPartitionEntropy μ (P ⟨n, Nat.lt_succ_self n⟩)
            (Finpartition.infFin n P' ⊓ R₀) := by
      simp only [condPartitionEntropy_def, Finpartition.infFin_succ]
      rw [show (Finpartition.infFin n P' ⊓ P ⟨n, Nat.lt_succ_self n⟩) ⊓ R₀ =
          P ⟨n, Nat.lt_succ_self n⟩ ⊓ (Finpartition.infFin n P' ⊓ R₀) by ac_rfl]
      ring
    rw [hstep, Fin.sum_univ_castSucc, condPartitionEntropy_infFin_eq_sum n P' R₀]
    congr 1

private lemma sum_condPartitionEntropy_subset_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ)
    (P : Fin n → Finpartition (Set.univ : Set X))
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A)
    {R₀ R₁ : Finpartition (Set.univ : Set X)}
    (hR₀ : ∀ B ∈ R₀.parts, MeasurableSet B) (hR_le : R₀ ≤ R₁) (F : Finset (Fin n)) :
    ∑ i ∈ F, condPartitionEntropy μ (P i)
        ((Finpartition.infFin i.1 fun j : Fin i.1 ↦
          P (Fin.castLT j (lt_trans j.2 i.2))) ⊓ R₀) ≤
      condPartitionEntropy μ (F.inf P) R₁ := by
  classical
  let k : ℕ := F.card
  let e : Fin k ↪o Fin n := F.orderEmbOfFin rfl
  have hF_eq : F = Finset.univ.image e := by ext x; simp [e]
  have hinf_eq : F.inf P = Finpartition.infFin k (fun a : Fin k ↦ P (e a)) := by
    rw [hF_eq, Finset.inf_image, Finpartition.infFin_def]; rfl
  rw [hinf_eq, condPartitionEntropy_infFin_eq_sum k (fun a : Fin k ↦ P (e a)) R₁, hF_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.sum_le_sum fun a _ ↦ condPartitionEntropy_mono_right (hP (e a)) ?_ ?_
  · refine fun _ ↦ Finpartition.measurableSet_of_mem_inf ?_ hR₀
    exact fun _ ↦ Finpartition.measurableSet_of_mem_infFin fun j _ ↦ hP _ _
  · refine inf_le_inf ?_ hR_le
    refine Finset.le_inf fun b _ ↦ ?_
    have hlt : (e (Fin.castLT b (lt_trans b.2 a.2))).1 < (e a).1 := e.strictMono b.2
    exact Finset.inf_le
      (f := fun j : Fin (e a).1 ↦ P (Fin.castLT j (lt_trans j.2 (e a).2)))
      (Finset.mem_univ ⟨(e (Fin.castLT b (lt_trans b.2 a.2))).1, hlt⟩)

private lemma groupRefinement_image_mul_right' {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq G] (P : Finpartition (Set.univ : Set X)) (K : Finset G) (g : G) :
    P.groupRefinement (K.image (· * g)) = (P.groupRefinement K).preimage (g • ·) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K _ ih =>
    rw [Finset.image_insert, Finpartition.groupRefinement_insert,
      Finpartition.groupRefinement_insert, Finpartition.preimage_inf, ih,
      ← Finpartition.preimage_comp]
    congr 1
    have hcomp : ((k • ·) ∘ (g • ·) : X → X) = ((k * g) • ·) :=
      funext fun x ↦ (mul_smul k g x).symm
    rw [hcomp]

private lemma card_parts_groupRefinement_le {G X : Type*} [Group G] [MulAction G X]
    (P : Finpartition (Set.univ : Set X)) (F : Finset G) :
    (P.groupRefinement F).parts.card ≤ P.parts.card ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finpartition.groupRefinement_empty, Finset.card_empty, pow_zero]
    exact card_parts_top_le'
  | insert g F hg ih =>
    rw [Finpartition.groupRefinement_insert, Finset.card_insert_of_notMem hg, pow_succ']
    calc (P.preimage (g • ·) ⊓ P.groupRefinement F).parts.card
        ≤ (P.preimage (g • ·)).parts.card * (P.groupRefinement F).parts.card :=
          Finpartition.card_parts_inf_le_mul _ _
      _ ≤ P.parts.card * P.parts.card ^ F.card :=
          Nat.mul_le_mul (card_parts_preimage_le' P (g • ·)) ih

private lemma card_bad_symmDiff_le {G : Type*} [Group G] [DecidableEq G]
    (K E : Finset G) :
    ((K.image Inv.inv * E).filter (fun s ↦ ¬ K.image (· * s) ⊆ E)).card ≤
      ∑ k ∈ K, ((k⁻¹ • E) ∆ E).card := by
  let S_bad := (K.image Inv.inv * E).filter (fun s ↦ ¬ K.image (· * s) ⊆ E)
  have hsub : S_bad ⊆ K.biUnion fun k ↦ ((k⁻¹ • E) ∆ E) := by
    intro s hs
    obtain ⟨hs_mul, hs_not⟩ := Finset.mem_filter.mp hs
    by_cases hsE : s ∈ E
    · rw [Finset.not_subset] at hs_not
      obtain ⟨ks, hks, hksE⟩ := hs_not
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hks
      refine Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_symmDiff.mpr (Or.inr ⟨hsE, fun hmem ↦ ?_⟩)⟩
      obtain ⟨e, he, hes⟩ := Finset.mem_smul_finset.mp hmem
      have : k * s = e := by rw [← hes, smul_eq_mul, mul_inv_cancel_left]
      exact hksE (this ▸ he)
    · obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_mul.mp hs_mul
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_symmDiff.mpr
        (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨e, he, rfl⟩, hsE⟩)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma condPartitionEntropy_groupRefinement_shearer_le
    {G X : Type*} [Group G] [MulAction G X] [DecidableEq G]
    [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {P R : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hR : ∀ B ∈ R.parts, MeasurableSet B)
    {K E : Finset G} (h1 : (1 : G) ∈ K) :
    (K.card : ℝ) * condPartitionEntropy μ (P.groupRefinement E) (R.groupRefinement E) ≤
      (E.card : ℝ) * condPartitionEntropy μ (P.groupRefinement K) (R.groupRefinement K) +
        (∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ)) * (K.card : ℝ) *
          Real.log (P.parts.card : ℝ) := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let eE : E ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  let Pv : Fin E.card → Finpartition (Set.univ : Set X) :=
    fun i ↦ P.preimage (((eE.symm i : E) : G) • ·)
  have hPv_meas (i : Fin E.card) : ∀ A ∈ (Pv i).parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul _)
  have hinf_eq : Finpartition.infFin E.card Pv = P.groupRefinement E := by
    rw [Finpartition.infFin_def, Finpartition.groupRefinement_def]
    refine le_antisymm
      (Finset.le_inf fun e he ↦ (Finset.inf_le (Finset.mem_univ (eE ⟨e, he⟩))).trans_eq
        (by simp [Pv]))
      (Finset.le_inf fun i _ ↦ Finset.inf_le (eE.symm i).2)
  let R₀ : Finpartition (Set.univ : Set X) := R.groupRefinement E
  have hR₀_meas : ∀ B ∈ R₀.parts, MeasurableSet B :=
    fun _ ↦ R.measurableSet_of_mem_groupRefinement hR E
  let C (i : Fin E.card) : Finpartition (Set.univ : Set X) :=
    (Finpartition.infFin i.1 fun j : Fin i.1 ↦ Pv (Fin.castLT j (lt_trans j.2 i.2))) ⊓ R₀
  have hC_meas (i : Fin E.card) : ∀ B ∈ (C i).parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ Finpartition.measurableSet_of_mem_infFin fun j _ ↦ hPv_meas _ _) hR₀_meas
  let S : Finset G := K.image Inv.inv * E
  let F : G → Finset (Fin E.card) := fun g ↦
    ((K.image (· * g)) ∩ E).attach.image fun e ↦ eE ⟨e.1, (Finset.mem_inter.mp e.2).2⟩
  have hk_cov (i : Fin E.card) : K.card ≤ (S.filter fun g ↦ i ∈ F g).card := by
    let e : G := ((eE.symm i : E) : G)
    have heE : e ∈ E := (eE.symm i).2
    let φ : K → G := fun k ↦ (k : G)⁻¹ * e
    have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ Subtype.ext <|
      inv_injective (mul_right_cancel (b := e) h)
    have hφ_mem (k : K) : φ k ∈ S.filter fun g ↦ i ∈ F g := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr
        ⟨(k : G)⁻¹, Finset.mem_image_of_mem Inv.inv k.2, e, heE, rfl⟩, ?_⟩
      have he_mem : e ∈ (K.image (· * φ k)) ∩ E := Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨k.1, k.2, by simp [φ]⟩, heE⟩
      refine Finset.mem_image.mpr ⟨⟨e, he_mem⟩, Finset.mem_attach _ _, ?_⟩
      simp [e]
    calc K.card = Fintype.card K := (Fintype.card_coe K).symm
      _ ≤ Fintype.card (S.filter fun g ↦ i ∈ F g) :=
          Fintype.card_le_of_injective (fun k ↦ ⟨φ k, hφ_mem k⟩) fun k₁ k₂ h ↦
            hφ_inj (congrArg Subtype.val h)
      _ = (S.filter fun g ↦ i ∈ F g).card := Fintype.card_coe _
  have hFg_eq (g : G) : (F g).inf Pv = P.groupRefinement ((K.image (· * g)) ∩ E) := by
    rw [Finpartition.groupRefinement_def]
    refine le_antisymm
      (Finset.le_inf fun e he ↦ (Finset.inf_le (Finset.mem_image.mpr
        ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)).trans_eq (by simp [Pv]))
      (Finset.le_inf fun i hi ↦ by
        obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.inf_le he).trans_eq (by simp [Pv]))
  have hchain : (K.card : ℝ) * condPartitionEntropy μ (P.groupRefinement E) R₀ ≤
      ∑ g ∈ S, condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
        (R.groupRefinement ((K.image (· * g)) ∩ E)) := by
    calc (K.card : ℝ) * condPartitionEntropy μ (P.groupRefinement E) R₀
        = ∑ i : Fin E.card, (K.card : ℝ) * condPartitionEntropy μ (Pv i) (C i) := by
          rw [← hinf_eq, condPartitionEntropy_infFin_eq_sum, Finset.mul_sum]
      _ ≤ ∑ i : Fin E.card, ((S.filter fun g ↦ i ∈ F g).card : ℝ) *
            condPartitionEntropy μ (Pv i) (C i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hk_cov i)) (condPartitionEntropy_nonneg (hPv_meas i) (hC_meas i))
      _ = ∑ i : Fin E.card, ∑ _g ∈ S.filter (fun g ↦ i ∈ F g),
            condPartitionEntropy μ (Pv i) (C i) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ g ∈ S, ∑ i ∈ F g, condPartitionEntropy μ (Pv i) (C i) := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          simp_rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ g ∈ S, condPartitionEntropy μ ((F g).inf Pv)
            (R.groupRefinement ((K.image (· * g)) ∩ E)) :=
          Finset.sum_le_sum fun g _ ↦ sum_condPartitionEntropy_subset_le E.card Pv hPv_meas
            hR₀_meas (R.groupRefinement_anti_subset Finset.inter_subset_right) (F g)
      _ = ∑ g ∈ S, condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
            (R.groupRefinement ((K.image (· * g)) ∩ E)) := by
          refine Finset.sum_congr rfl fun g _ ↦ by rw [hFg_eq g]
  let S_good := S.filter fun g ↦ K.image (· * g) ⊆ E
  let S_bad := S.filter fun g ↦ ¬ K.image (· * g) ⊆ E
  have hS_good_sub : S_good ⊆ E := fun g hg ↦ by
    obtain ⟨_, hsub⟩ := Finset.mem_filter.mp hg
    exact hsub (Finset.mem_image.mpr ⟨1, h1, one_mul g⟩)
  have hgood_eq (g : G) (hg : g ∈ S_good) :
      condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
        (R.groupRefinement ((K.image (· * g)) ∩ E)) =
        condPartitionEntropy μ (P.groupRefinement K) (R.groupRefinement K) := by
    rw [Finset.inter_eq_left.mpr (Finset.mem_filter.mp hg).2,
      groupRefinement_image_mul_right', groupRefinement_image_mul_right']
    have hPK : ∀ A ∈ (P.groupRefinement K).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP K
    have hRK : ∀ B ∈ (R.groupRefinement K).parts, MeasurableSet B :=
      fun _ ↦ R.measurableSet_of_mem_groupRefinement hR K
    have hmp_g := measurePreserving_smul g μ
    rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
      hmp_g.partitionEntropy_preimage (fun _ ↦ Finpartition.measurableSet_of_mem_inf hPK hRK),
      hmp_g.partitionEntropy_preimage hRK]
  have hbad_le (g : G) :
      condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
        (R.groupRefinement ((K.image (· * g)) ∩ E)) ≤
          (K.card : ℝ) * Real.log (P.parts.card : ℝ) := by
    let J := (K.image (· * g)) ∩ E
    have hPJ_meas : ∀ A ∈ (P.groupRefinement J).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP J
    have hRJ_meas : ∀ B ∈ (R.groupRefinement J).parts, MeasurableSet B :=
      fun _ ↦ R.measurableSet_of_mem_groupRefinement hR J
    have hJ_card : J.card ≤ K.card :=
      (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
    have hP_card_pos : 0 < P.parts.card :=
      (P.parts_nonempty (univ_ne_bot_of_nonempty X)).card_pos
    have hJ_card_pos : 0 < (P.groupRefinement J).parts.card :=
      ((P.groupRefinement J).parts_nonempty (univ_ne_bot_of_nonempty X)).card_pos
    calc condPartitionEntropy μ (P.groupRefinement J) (R.groupRefinement J)
        ≤ partitionEntropy μ (P.groupRefinement J) :=
          condPartitionEntropy_le_partitionEntropy hPJ_meas hRJ_meas
      _ ≤ Real.log ((P.groupRefinement J).parts.card : ℝ) :=
          partitionEntropy_le_log_card hPJ_meas
      _ ≤ Real.log ((P.parts.card ^ J.card : ℕ) : ℝ) := by
          refine Real.log_le_log (Nat.cast_pos.mpr hJ_card_pos) ?_
          exact_mod_cast card_parts_groupRefinement_le P J
      _ = (J.card : ℝ) * Real.log (P.parts.card : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
      _ ≤ (K.card : ℝ) * Real.log (P.parts.card : ℝ) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ_card) ?_
          exact Real.log_nonneg (Nat.one_le_cast.mpr hP_card_pos)
  have hK_nn : 0 ≤ condPartitionEntropy μ (P.groupRefinement K) (R.groupRefinement K) :=
    condPartitionEntropy_nonneg
      (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP K)
      (fun _ ↦ R.measurableSet_of_mem_groupRefinement hR K)
  have hlog_nn : 0 ≤ (K.card : ℝ) * Real.log (P.parts.card : ℝ) := by
    have hP_card_pos : 0 < P.parts.card :=
      (P.parts_nonempty (univ_ne_bot_of_nonempty X)).card_pos
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr hP_card_pos))
  calc (K.card : ℝ) * condPartitionEntropy μ (P.groupRefinement E) R₀
      ≤ ∑ g ∈ S, condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
          (R.groupRefinement ((K.image (· * g)) ∩ E)) := hchain
    _ = ∑ g ∈ S_good, condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
            (R.groupRefinement ((K.image (· * g)) ∩ E)) +
          ∑ g ∈ S_bad, condPartitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E))
            (R.groupRefinement ((K.image (· * g)) ∩ E)) :=
        (Finset.sum_filter_add_sum_filter_not S (fun g ↦ K.image (· * g) ⊆ E) _).symm
    _ ≤ ∑ _g ∈ S_good, condPartitionEntropy μ (P.groupRefinement K) (R.groupRefinement K) +
          ∑ _g ∈ S_bad, (K.card : ℝ) * Real.log (P.parts.card : ℝ) :=
        add_le_add (Finset.sum_le_sum fun g hg ↦ (hgood_eq g hg).le)
          (Finset.sum_le_sum fun g _ ↦ hbad_le g)
    _ = (S_good.card : ℝ) * condPartitionEntropy μ (P.groupRefinement K) (R.groupRefinement K) +
          (S_bad.card : ℝ) * ((K.card : ℝ) * Real.log (P.parts.card : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E.card : ℝ) * condPartitionEntropy μ (P.groupRefinement K) (R.groupRefinement K) +
          (∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ)) * (K.card : ℝ) *
            Real.log (P.parts.card : ℝ) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS_good_sub)) hK_nn)
          ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        exact_mod_cast card_bad_symmDiff_le K E

private lemma amenablePartitionEntropy_diff_le_condPartitionEntropy
    {G X Y : Type*} [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [MulAction G X] [MulAction G Y] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν]
    {π : X → Y} (hmp : MeasurePreserving π μ ν) (heq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {K : Finset G} (h1 : (1 : G) ∈ K) :
    amenablePartitionEntropy G μ (P ⊓ Q.preimage π) - amenablePartitionEntropy G ν Q ≤
      condPartitionEntropy μ (P.groupRefinement K) ((Q.preimage π).groupRefinement K) /
        (K.card : ℝ) := by
  classical
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  obtain ⟨F, hFne, hFoel⟩ := TauCeti.HasFoelnerSets.exists_isFoelner_seq hG
  let Q_X := Q.preimage π
  have hQ_X : ∀ B ∈ Q_X.parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ hmp.measurable
  have hPQ_X : ∀ C ∈ (P ⊓ Q_X).parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hQ_X
  have hfac : MulAction.IsModZeroFactorMap G μ ν π := ⟨hmp, fun g ↦ Eventually.of_forall (heq g)⟩
  have hinf_eq (E : Finset G) :
      P.groupRefinement E ⊓ Q_X.groupRefinement E = (P ⊓ Q_X).groupRefinement E := by
    rw [Finpartition.groupRefinement_def, Finpartition.groupRefinement_def,
      Finpartition.groupRefinement_def]
    refine le_antisymm ?_ (le_inf
      (Finset.le_inf fun g hg ↦ (Finset.inf_le hg).trans
        (by rw [Finpartition.preimage_inf]; exact inf_le_left))
      (Finset.le_inf fun g hg ↦ (Finset.inf_le hg).trans
        (by rw [Finpartition.preimage_inf]; exact inf_le_right)))
    exact Finset.le_inf fun g hg ↦ by
      rw [Finpartition.preimage_inf]
      exact inf_le_inf (Finset.inf_le hg) (Finset.inf_le hg)
  have hK_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1⟩)
  have hlim_num : Tendsto (fun n : ℕ ↦
      partitionEntropy μ ((P ⊓ Q_X).groupRefinement (F n)) / ((F n).card : ℝ))
      atTop (𝓝 (amenablePartitionEntropy G μ (P ⊓ Q_X))) :=
    tendsto_partitionEntropy_div_of_isFoelner hFne hFoel hPQ_X
  have hlim_den : Tendsto (fun n : ℕ ↦
      partitionEntropy ν (Q.groupRefinement (F n)) / ((F n).card : ℝ))
      atTop (𝓝 (amenablePartitionEntropy G ν Q)) :=
    tendsto_partitionEntropy_div_of_isFoelner hFne hFoel hQ
  have hlim_err : Tendsto (fun n : ℕ ↦
      ((∑ k ∈ K, (((k⁻¹ • F n) ∆ F n).card : ℝ)) / ((F n).card : ℝ)) *
        Real.log (P.parts.card : ℝ)) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun n : ℕ ↦
        ∑ k ∈ K, (((k⁻¹ • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum K fun k _ ↦ hFoel.tendsto_card_smul_symmDiff_div_card k⁻¹
    simpa [Finset.sum_div] using hsum0.mul_const (Real.log (P.parts.card : ℝ))
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      condPartitionEntropy μ (P.groupRefinement (F n)) (Q_X.groupRefinement (F n)) /
        ((F n).card : ℝ))
      atTop (𝓝 (amenablePartitionEntropy G μ (P ⊓ Q_X) - amenablePartitionEntropy G ν Q)) := by
    have h_eq (n : ℕ) :
        condPartitionEntropy μ (P.groupRefinement (F n)) (Q_X.groupRefinement (F n)) /
          ((F n).card : ℝ) =
          partitionEntropy μ ((P ⊓ Q_X).groupRefinement (F n)) / ((F n).card : ℝ) -
            partitionEntropy ν (Q.groupRefinement (F n)) / ((F n).card : ℝ) := by
      rw [condPartitionEntropy_def, hinf_eq, partitionEntropy_groupRefinement_preimage_eq hfac hQ,
        sub_div]
    simp_rw [h_eq]
    exact hlim_num.sub hlim_den
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      condPartitionEntropy μ (P.groupRefinement K) (Q_X.groupRefinement K) / (K.card : ℝ) +
        ((∑ k ∈ K, (((k⁻¹ • F n) ∆ F n).card : ℝ)) / ((F n).card : ℝ)) *
          Real.log (P.parts.card : ℝ))
      atTop (𝓝 (condPartitionEntropy μ (P.groupRefinement K) (Q_X.groupRefinement K) /
        (K.card : ℝ))) := by
    simpa using tendsto_const_nhds.add hlim_err
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
  have hsh := condPartitionEntropy_groupRefinement_shearer_le (μ := μ) hP hQ_X (E := F n) h1
  calc condPartitionEntropy μ (P.groupRefinement (F n)) (Q_X.groupRefinement (F n)) /
        ((F n).card : ℝ)
      = ((K.card : ℝ) * condPartitionEntropy μ (P.groupRefinement (F n))
          (Q_X.groupRefinement (F n))) / ((K.card : ℝ) * ((F n).card : ℝ)) := by
          field_simp [hK_pos.ne', hFn_pos.ne']
    _ ≤ ((F n).card * condPartitionEntropy μ (P.groupRefinement K) (Q_X.groupRefinement K) +
          (∑ k ∈ K, (((k⁻¹ • F n) ∆ F n).card : ℝ)) * (K.card : ℝ) *
            Real.log (P.parts.card : ℝ)) / ((K.card : ℝ) * ((F n).card : ℝ)) :=
          div_le_div_of_nonneg_right hsh (by positivity)
    _ = condPartitionEntropy μ (P.groupRefinement K) (Q_X.groupRefinement K) / (K.card : ℝ) +
          ((∑ k ∈ K, (((k⁻¹ • F n) ∆ F n).card : ℝ)) / ((F n).card : ℝ)) *
            Real.log (P.parts.card : ℝ) := by
          field_simp [hK_pos.ne', hFn_pos.ne']

end CondShearer

section FiberAndApproximation

private lemma partitionEntropy_condKernel_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel Y X) [IsMarkovKernel κ]
    {π : X → Y} {y : Y} (hy_null : κ y (π ⁻¹' {y})ᶜ = 0)
    {A : Set X} (hA : MeasurableSet A) {k : ℕ} (hk : 1 ≤ k)
    (hcard : ∀ S : Finset X, (S : Set X) ⊆ A ∩ π ⁻¹' {y} → S.card ≤ k)
    {R : Finpartition (Set.univ : Set X)} (hR : ∀ B ∈ R.parts, MeasurableSet B) :
    partitionEntropy (κ y) R ≤
      Real.log 2 + Real.log k + (κ y).real Aᶜ * Real.log (R.parts.card : ℝ) := by
  classical
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure (κ y)
  let B : Finpartition (Set.univ : Set X) := Finpartition.bipartition A
  have hB : ∀ E ∈ B.parts, MeasurableSet E :=
    fun _ ↦ Finpartition.measurableSet_of_mem_bipartition hA
  have hR_le : partitionEntropy (κ y) R ≤ partitionEntropy (κ y) B +
      condPartitionEntropy (κ y) R B := by
    rw [← partitionEntropy_inf_eq_add_condPartitionEntropy]
    exact partitionEntropy_anti
      (fun _ ↦ Finpartition.measurableSet_of_mem_inf hR hB) inf_le_left
  have hB_le : partitionEntropy (κ y) B ≤ Real.log 2 := by
    have hcard_pos : 0 < B.parts.card :=
      (B.parts_nonempty (univ_ne_bot_of_nonempty X)).card_pos
    exact (partitionEntropy_le_log_card hB).trans
      (Real.log_le_log (Nat.cast_pos.mpr hcard_pos)
        (Nat.cast_le.mpr (Finpartition.card_parts_bipartition_le A)))
  have hcond_eq : condPartitionEntropy (κ y) R B =
      ∑ E ∈ B.parts, (κ y).real E *
        ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) := by
    rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
      sum_parts_inf' R B _ (by simp), Finset.sum_comm]
    have hsum_R (E : Set X) (hE : E ∈ B.parts) :
        ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ E)) =
          Real.negMulLog ((κ y).real E) +
            (κ y).real E *
              ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) := by
      by_cases hE0 : (κ y).real E = 0
      · have hCE0 (C : Set X) : (κ y).real (C ∩ E) = 0 := le_antisymm
          ((measureReal_mono (μ := κ y) Set.inter_subset_right).trans_eq hE0) measureReal_nonneg
        simp [hCE0, hE0]
      · have hsum1 : ∑ C ∈ R.parts, (κ y).real (C ∩ E) = (κ y).real E := by
          have hunion : (⋃ C ∈ R.parts, C ∩ E) = E := by
            ext x
            have hsup : (⋃ C ∈ R.parts, C) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
            refine ⟨fun hx ↦ let ⟨_, _, hxCE⟩ := Set.mem_iUnion₂.mp hx; hxCE.2, fun hxE ↦ ?_⟩
            obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
            exact Set.mem_iUnion₂.mpr ⟨C, hC, hxC, hxE⟩
          conv_rhs => rw [← hunion]
          exact (measureReal_biUnion_finset (μ := κ y) (f := fun C ↦ C ∩ E)
            (fun _ h₁ _ h₂ hne ↦
              (R.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
            (fun C hC ↦ (hR C hC).inter (hB E hE))).symm
        have hexp (C : Set X) : Real.negMulLog ((κ y).real (C ∩ E)) =
            ((κ y).real (C ∩ E) / (κ y).real E) * Real.negMulLog ((κ y).real E) +
              (κ y).real E * Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) := by
          conv_lhs => rw [show (κ y).real (C ∩ E) =
            (κ y).real E * ((κ y).real (C ∩ E) / (κ y).real E) from
              (mul_div_cancel₀ _ hE0).symm]
          exact Real.negMulLog_mul _ _
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum1,
          div_self hE0, one_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsum_R, Finset.sum_add_distrib, add_sub_cancel_left]
  have hterm_E (E : Set X) (hE : E ∈ B.parts) (S : Finset (Set X)) (hS_ne : S.Nonempty)
      (hS_sub : S ⊆ R.parts)
      (hS_zero : ∀ C ∈ R.parts, C ∉ S → (κ y).real (C ∩ E) = 0) :
      (κ y).real E * ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) ≤
        (κ y).real E * Real.log (S.card : ℝ) := by
    by_cases hE0 : (κ y).real E = 0
    · simp [hE0]
    · have hsum_S : ∑ C ∈ S, (κ y).real (C ∩ E) / (κ y).real E = 1 := by
        have hsum_all : ∑ C ∈ R.parts, (κ y).real (C ∩ E) = (κ y).real E := by
          have hunion : (⋃ C ∈ R.parts, C ∩ E) = E := by
            ext x
            have hsup : (⋃ C ∈ R.parts, C) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
            refine ⟨fun hx ↦ let ⟨_, _, hxCE⟩ := Set.mem_iUnion₂.mp hx; hxCE.2, fun hxE ↦ ?_⟩
            obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
            exact Set.mem_iUnion₂.mpr ⟨C, hC, hxC, hxE⟩
          conv_rhs => rw [← hunion]
          exact (measureReal_biUnion_finset (μ := κ y) (f := fun C ↦ C ∩ E)
            (fun _ h₁ _ h₂ hne ↦
              (R.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
            (fun C hC ↦ (hR C hC).inter (hB E hE))).symm
        rw [← Finset.sum_div, Finset.sum_subset hS_sub hS_zero, hsum_all, div_self hE0]
      have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
      have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
        (w := fun _ ↦ (S.card : ℝ)⁻¹)
        (p := fun C ↦ (κ y).real (C ∩ E) / (κ y).real E)
        (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun _ _ ↦ Set.mem_Ici.mpr (div_nonneg measureReal_nonneg measureReal_nonneg))
      simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one, Real.negMulLog, Real.log_inv,
        mul_neg, neg_mul, neg_neg] at hj
      have hsum_neg : ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) ≤
          Real.log (S.card : ℝ) := by
        have hsub_eq : ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) =
            ∑ C ∈ S, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) := by
          refine (Finset.sum_subset hS_sub fun C hCR hCS ↦ ?_).symm
          simp [hS_zero C hCR hCS]
        rw [hsub_eq]
        have hmul_sum : (S.card : ℝ)⁻¹ *
            ∑ C ∈ S, Real.negMulLog ((κ y).real (C ∩ E) / (κ y).real E) =
            ∑ C ∈ S, -((S.card : ℝ)⁻¹ * (((κ y).real (C ∩ E) / (κ y).real E) *
              Real.log ((κ y).real (C ∩ E) / (κ y).real E))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          dsimp [Real.negMulLog]; ring
        exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp
          (by rw [hmul_sum]; exact hj)
      exact mul_le_mul_of_nonneg_left hsum_neg measureReal_nonneg
  have hB_sub_pair : B.parts ⊆ {A, Aᶜ} := by
    intro E hE
    rw [Finpartition.parts_bipartition, Finset.mem_erase] at hE
    exact hE.2
  have hdisj_pair : A ≠ Aᶜ := fun h ↦ by
    by_cases hx : Classical.arbitrary X ∈ A
    · have : Classical.arbitrary X ∈ Aᶜ := h ▸ hx; exact this hx
    · have : Classical.arbitrary X ∈ A := h.symm ▸ hx; exact hx this
  have hA_term : ∀ (hmem : A ∈ B.parts),
      (κ y).real A * ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ A) / (κ y).real A) ≤
        Real.log k := by
    intro hmem
    let S := R.parts.filter fun C ↦ (κ y).real (C ∩ A) ≠ 0
    by_cases hA0 : (κ y).real A = 0
    · simp only [hA0, zero_mul]
      exact Real.log_nonneg (Nat.one_le_cast.mpr hk)
    · have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsum0 : ∑ C ∈ R.parts, (κ y).real (C ∩ A) = 0 := Finset.sum_eq_zero fun C hC ↦ by
          by_contra hnz
          have hmemS : C ∈ S := Finset.mem_filter.mpr ⟨hC, hnz⟩
          rw [hemp] at hmemS
          exact Finset.notMem_empty C hmemS
        have hunion : (⋃ C ∈ R.parts, C ∩ A) = A := by
          ext x
          have hsup : (⋃ C ∈ R.parts, C) = Set.univ := by
            simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
          refine ⟨fun hx ↦ let ⟨_, _, hxCE⟩ := Set.mem_iUnion₂.mp hx; hxCE.2, fun hxA ↦ ?_⟩
          obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
          exact Set.mem_iUnion₂.mpr ⟨C, hC, hxC, hxA⟩
        have heqA : (κ y).real A = 0 := by
          have hbi := measureReal_biUnion_finset (μ := κ y) (f := fun C ↦ C ∩ A)
            (fun _ h₁ _ h₂ hne ↦
              (R.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
            (fun C hC ↦ (hR C hC).inter hA)
          rw [hunion] at hbi
          exact hbi.trans hsum0
        exact hA0 heqA
      have hS_sub : S ⊆ R.parts := Finset.filter_subset _ _
      have hS_zero : ∀ C ∈ R.parts, C ∉ S → (κ y).real (C ∩ A) = 0 := fun C hC hCS ↦ by
        by_contra hnz; exact hCS (Finset.mem_filter.mpr ⟨hC, hnz⟩)
      have hS_card : S.card ≤ k := by
        have hpick : ∀ C ∈ S, ∃ x : X, x ∈ C ∩ A ∩ π ⁻¹' {y} := fun C hC ↦ by
          have hnz : (κ y).real (C ∩ A) ≠ 0 := (Finset.mem_filter.mp hC).2
          have hm : (κ y) (C ∩ A) ≠ 0 := fun hm0 ↦ hnz (by simp [Measure.real, hm0])
          by_contra hemp
          push Not at hemp
          have hsub : C ∩ A ⊆ (π ⁻¹' {y})ᶜ := fun x hx hxy ↦ hemp x ⟨hx, hxy⟩
          exact hm (measure_mono_null hsub hy_null)
        choose pt hpt using hpick
        let T := S.attach.image fun C ↦ pt C.1 C.2
        have hinj : Set.InjOn (fun C : S ↦ pt C.1 C.2) Set.univ := by
          intro C₁ _ C₂ _ h12
          dsimp only at h12
          by_contra hne
          have hCne : C₁.1 ≠ C₂.1 := fun h ↦ hne (Subtype.ext h)
          have hdisj := R.disjoint (hS_sub C₁.2) (hS_sub C₂.2) hCne
          have h1x := (hpt C₁.1 C₁.2).1.1
          have h2x := (hpt C₂.1 C₂.2).1.1
          rw [← h12] at h2x
          exact Set.disjoint_left.mp hdisj h1x h2x
        have hT_sub : (T : Set X) ⊆ A ∩ π ⁻¹' {y} := by
          intro x hx
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨(hpt C.1 C.2).1.2, (hpt C.1 C.2).2⟩
        have hT_card : T.card = S.card := by
          rw [Finset.card_image_of_injOn (fun a ha b hb h ↦ hinj trivial trivial h),
            Finset.card_attach]
        exact hT_card ▸ hcard T hT_sub
      calc (κ y).real A * ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ A) / (κ y).real A)
          ≤ (κ y).real A * Real.log (S.card : ℝ) := hterm_E A hmem S hS_ne hS_sub hS_zero
        _ ≤ 1 * Real.log (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ A) |>.trans_eq (by simp))
              (Real.log_nonneg (Nat.one_le_cast.mpr hS_ne.card_pos))
        _ ≤ Real.log k := by
            rw [one_mul]; exact Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos)
              (Nat.cast_le.mpr hS_card)
  have hAc_term : ∀ (hmem : Aᶜ ∈ B.parts),
      (κ y).real Aᶜ * ∑ C ∈ R.parts, Real.negMulLog ((κ y).real (C ∩ Aᶜ) / (κ y).real Aᶜ) ≤
        (κ y).real Aᶜ * Real.log (R.parts.card : ℝ) := fun hmem ↦ by
    have hR_ne : R.parts.Nonempty := R.parts_nonempty (univ_ne_bot_of_nonempty X)
    exact hterm_E Aᶜ hmem R.parts hR_ne Finset.Subset.rfl (fun _ _ h ↦ absurd ‹_› h)
  have hcond_le : condPartitionEntropy (κ y) R B ≤
      Real.log k + (κ y).real Aᶜ * Real.log (R.parts.card : ℝ) := by
    rw [hcond_eq]
    have hR_ne : R.parts.Nonempty := R.parts_nonempty (univ_ne_bot_of_nonempty X)
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hk)
    have hlogR_nn : 0 ≤ (κ y).real Aᶜ * Real.log (R.parts.card : ℝ) :=
      mul_nonneg measureReal_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hR_ne.card_pos))
    by_cases hA_mem : A ∈ B.parts <;> by_cases hAc_mem : Aᶜ ∈ B.parts
    · have hB_eq : B.parts = {A, Aᶜ} := Finset.Subset.antisymm hB_sub_pair
        (Finset.insert_subset_iff.mpr ⟨hA_mem, Finset.singleton_subset_iff.mpr hAc_mem⟩)
      rw [hB_eq, Finset.sum_pair hdisj_pair]
      exact add_le_add (hA_term hA_mem) (hAc_term hAc_mem)
    · have hB_eq : B.parts = {A} := Finset.Subset.antisymm (fun E hE ↦ by
        rcases Finset.mem_insert.mp (hB_sub_pair hE) with rfl | h'
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp h'] at hE; exact absurd hE hAc_mem)
        (Finset.singleton_subset_iff.mpr hA_mem)
      rw [hB_eq, Finset.sum_singleton]
      exact (hA_term hA_mem).trans (le_add_of_nonneg_right hlogR_nn)
    · have hB_eq : B.parts = {Aᶜ} := Finset.Subset.antisymm (fun E hE ↦ by
        rcases Finset.mem_insert.mp (hB_sub_pair hE) with rfl | h'
        · exact absurd hE hA_mem
        · exact h')
        (Finset.singleton_subset_iff.mpr hAc_mem)
      rw [hB_eq, Finset.sum_singleton]
      exact (hAc_term hAc_mem).trans (le_add_of_nonneg_left hlogk_nn)
    · have hB_eq : B.parts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun E hE ↦ by
        rcases Finset.mem_insert.mp (hB_sub_pair hE) with rfl | h'
        · exact hA_mem hE
        · exact hAc_mem (Finset.mem_singleton.mp h' ▸ hE)
      rw [hB_eq, Finset.sum_empty]
      exact add_nonneg hlogk_nn hlogR_nn
  linarith

private lemma slot_diff_le {M : ℕ} (hM : 1 ≤ M) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (heq : min M (Nat.floor ((M : ℝ) * u)) = min M (Nat.floor ((M : ℝ) * v))) :
    |u - v| ≤ (1 : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((min M (Nat.floor ((M : ℝ) * t)) : ℕ) : ℝ) ≤ (M : ℝ) * t ∧
      (M : ℝ) * t ≤ ((min M (Nat.floor ((M : ℝ) * t)) : ℕ) : ℝ) + 1 := by
    intro t ht0 ht1
    by_cases hlt : Nat.floor ((M : ℝ) * t) < M
    · rw [Nat.min_eq_right hlt.le]
      exact ⟨Nat.floor_le (mul_nonneg hM_pos.le ht0), (Nat.lt_floor_add_one _).le⟩
    · rw [Nat.min_eq_left (not_lt.mp hlt)]
      have hfloor_ge : (M : ℝ) ≤ Nat.floor ((M : ℝ) * t) := by exact_mod_cast not_lt.mp hlt
      have hfloor_le : (Nat.floor ((M : ℝ) * t) : ℝ) ≤ (M : ℝ) * t :=
        Nat.floor_le (mul_nonneg hM_pos.le ht0)
      have hM_le_Mt : (M : ℝ) ≤ (M : ℝ) * t := hfloor_ge.trans hfloor_le
      have hMt_le_M : (M : ℝ) * t ≤ (M : ℝ) := by nlinarith
      exact ⟨hM_le_Mt, by linarith⟩
  have ⟨hu_lo, hu_hi⟩ := hbound u hu0 hu1
  have ⟨hv_lo, hv_hi⟩ := hbound v hv0 hv1
  rw [← heq] at hv_lo hv_hi
  have hdiff : |(M : ℝ) * (u - v)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hM_pos] at hdiff
  rw [abs_sub_comm] at hdiff ⊢
  rw [le_div_iff₀ hM_pos]
  linarith

private lemma exists_discretized_partition_condPartitionEntropy_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : X → Y} (hmp : MeasurePreserving π μ ν)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hdis : ν ⊗ₘ κ = μ.map (fun x ↦ (π x, x)))
    (R : Finpartition (Set.univ : Set X)) (hR : ∀ B ∈ R.parts, MeasurableSet B)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : Finpartition (Set.univ : Set Y),
      (∀ D ∈ Q.parts, MeasurableSet D) ∧
      condPartitionEntropy μ R (Q.preimage π) ≤
        (∫ y : Y, partitionEntropy (κ y) R ∂ν) + η := by
  classical
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have _ : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have hR_ne : R.parts.Nonempty := R.parts_nonempty (univ_ne_bot_of_nonempty X)
  have hR_pos : (0 : ℝ) < R.parts.card := Nat.cast_pos.mpr hR_ne.card_pos
  let ε₀ : ℝ := η / (R.parts.card : ℝ)
  have hε₀_pos : 0 < ε₀ := div_pos hη hR_pos
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε₀ hε₀_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ_pos
  let M : ℕ := M₀ + 1
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_inv_lt : (1 : ℝ) / (M : ℝ) < δ := by
    simpa [M, Nat.cast_add, Nat.cast_one] using hM₀
  let φ : Set X → Y → ℝ := fun B y ↦ (κ y B).toReal
  have hφ_meas (B : Set X) (hB : MeasurableSet B) : Measurable (φ B) :=
    (Kernel.measurable_coe κ hB).ennreal_toReal
  have hφ_bounds (B : Set X) (y : Y) : 0 ≤ φ B y ∧ φ B y ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, by
      simpa [φ] using ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ B)).trans_eq (measure_univ (μ := κ y)))⟩
  let slot : ℝ → Fin (M + 1) := fun u ↦
    ⟨min M (Nat.floor ((M : ℝ) * max 0 u)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hslot_meas : Measurable slot :=
    (measurable_from_top : Measurable fun k : ℕ ↦
      (⟨min M k, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (M + 1))).comp
        (Nat.measurable_floor.comp (Continuous.measurable (by fun_prop)))
  let fPart : R.parts → Finpartition (Set.univ : Set Y) :=
    fun B ↦ Finpartition.ofFibers (fun y ↦ slot (φ B.1 y))
  let Q : Finpartition (Set.univ : Set Y) := Finset.univ.inf fPart
  have hfPart_meas (B : R.parts) : ∀ D ∈ (fPart B).parts, MeasurableSet D := by
    intro D hD
    refine Finpartition.measurableSet_of_mem_ofFibers (κ := Fin (M + 1)) ?_ hD
    exact hslot_meas.comp (hφ_meas B.1 (hR B.1 B.2))
  have hQ_meas : ∀ D ∈ Q.parts, MeasurableSet D := by
    have hinf_meas : ∀ S : Finset R.parts, ∀ D ∈ (S.inf fPart).parts, MeasurableSet D := fun S ↦ by
      induction S using Finset.induction_on with
      | empty =>
        intro D hD
        rw [Finset.inf_empty] at hD
        exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hD)) ▸ MeasurableSet.univ
      | insert B S hBS ih =>
        intro D hD
        rw [Finset.inf_insert] at hD
        exact Finpartition.measurableSet_of_mem_inf (hfPart_meas B) ih hD
    exact hinf_meas Finset.univ
  have h_prod_meas (B : Set X) (hB : MeasurableSet B) (D : Set Y) (hD : MeasurableSet D) :
      μ.real (B ∩ π ⁻¹' D) = ∫ y in D, φ B y ∂ν := by
    let ψ : X → Y × X := fun x ↦ (π x, x)
    have hψ_meas : Measurable ψ := hmp.measurable.prodMk measurable_id
    have hpre : ψ ⁻¹' (D ×ˢ B) = B ∩ π ⁻¹' D := by
      ext x; simp [ψ, Set.mem_inter_iff, and_comm]
    have hme : μ (B ∩ π ⁻¹' D) = ∫⁻ y in D, κ y B ∂ν := by
      calc μ (B ∩ π ⁻¹' D) = (μ.map ψ) (D ×ˢ B) := by
            rw [Measure.map_apply hψ_meas (hD.prod hB), hpre]
        _ = (ν ⊗ₘ κ) (D ×ˢ B) := by rw [← hdis]
        _ = ∫⁻ y in D, κ y B ∂ν := Measure.compProd_apply_prod hD hB
    rw [Measure.real, hme]
    have hae_fin : ∀ᵐ y ∂(ν.restrict D), κ y B < ⊤ :=
      ae_of_all _ fun y ↦ measure_lt_top (κ y) B
    exact (integral_toReal (Kernel.measurable_coe κ hB).aemeasurable hae_fin).symm
  have hD_avg (D : Set Y) (hD : D ∈ Q.parts) (hD_pos : 0 < ν.real D) (B : R.parts) :
      ∀ y ∈ D, |((∫ z in D, φ B.1 z ∂ν) / ν.real D) - φ B.1 y| ≤ (1 : ℝ) / (M : ℝ) := by
    intro y hyD
    have hDM : MeasurableSet D := hQ_meas D hD
    have hle_fib : Q ≤ fPart B := Finset.inf_le (Finset.mem_univ B)
    obtain ⟨F₀, hF₀, hDF₀⟩ := hle_fib hD
    obtain ⟨y₀, rfl⟩ := (Finpartition.mem_ofFibers_parts).mp hF₀
    have hslot_eq (z : Y) (hz : z ∈ D) : slot (φ B.1 z) = slot (φ B.1 y₀) := by
      have hzF : z ∈ (fun w ↦ slot (φ B.1 w)) ⁻¹' {slot (φ B.1 y₀)} := hDF₀ hz
      simpa using hzF
    have hφ_int : IntegrableOn (φ B.1) D ν :=
      (IntegrableOn.of_bound (measure_lt_top ν D)
        (hφ_meas B.1 (hR B.1 B.2)).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bounds B.1 z).1]
          exact (hφ_bounds B.1 z).2))
    have hdiff_pt (z : Y) (hz : z ∈ D) : |φ B.1 z - φ B.1 y| ≤ (1 : ℝ) / (M : ℝ) := by
      have heq' : min M (Nat.floor ((M : ℝ) * φ B.1 z)) =
          min M (Nat.floor ((M : ℝ) * φ B.1 y)) := by
        have h1 := congrArg Fin.val ((hslot_eq z hz).trans (hslot_eq y hyD).symm)
        simpa [slot, max_eq_right (hφ_bounds B.1 z).1, max_eq_right (hφ_bounds B.1 y).1] using h1
      exact slot_diff_le hM_pos (hφ_bounds B.1 z).1 (hφ_bounds B.1 z).2
        (hφ_bounds B.1 y).1 (hφ_bounds B.1 y).2 heq'
    have hlo : ∫ z in D, (φ B.1 y - (1 : ℝ) / (M : ℝ)) ∂ν ≤ ∫ z in D, φ B.1 z ∂ν := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hφ_int hDM ?_
      intro z hz
      linarith [(abs_le.mp (hdiff_pt z hz)).1]
    have hhi : ∫ z in D, φ B.1 z ∂ν ≤ ∫ z in D, (φ B.1 y + (1 : ℝ) / (M : ℝ)) ∂ν := by
      refine setIntegral_mono_on hφ_int (integrableOn_const (hs := measure_ne_top _ _)) hDM ?_
      intro z hz
      linarith [(abs_le.mp (hdiff_pt z hz)).2]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hlo hhi
    have hlo' : φ B.1 y - (1 : ℝ) / (M : ℝ) ≤ (∫ z in D, φ B.1 z ∂ν) / ν.real D :=
      (le_div_iff₀ hD_pos).mpr (by rw [Measure.real_def] at *; linarith)
    have hhi' : (∫ z in D, φ B.1 z ∂ν) / ν.real D ≤ φ B.1 y + (1 : ℝ) / (M : ℝ) :=
      (div_le_iff₀ hD_pos).mpr (by rw [Measure.real_def] at *; linarith)
    rw [abs_le]; constructor <;> linarith
  have hc_bounds (D : Set Y) (hD : MeasurableSet D) (hD_pos : 0 < ν.real D)
      (B : Set X) (hB : MeasurableSet B) :
      0 ≤ (∫ z in D, φ B z ∂ν) / ν.real D ∧ (∫ z in D, φ B z ∂ν) / ν.real D ≤ 1 := by
    have hφ_int : IntegrableOn (φ B) D ν :=
      IntegrableOn.of_bound (measure_lt_top ν D)
        (hφ_meas B hB).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bounds B z).1]
          exact (hφ_bounds B z).2)
    have h0 : 0 ≤ ∫ z in D, φ B z ∂ν :=
      setIntegral_nonneg hD fun z _ ↦ (hφ_bounds B z).1
    have h1 : ∫ z in D, φ B z ∂ν ≤ ν.real D := by
      have hle := setIntegral_mono_on hφ_int (integrableOn_const (hs := measure_ne_top _ _)) hD
        fun z _ ↦ (hφ_bounds B z).2
      simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using hle
    exact ⟨div_nonneg h0 hD_pos.le, (div_le_one hD_pos).mpr h1⟩
  have hQ_X_meas : ∀ C ∈ (Q.preimage π).parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ_meas hmp.measurable
  have hcond_eq_Q : condPartitionEntropy μ R (Q.preimage π) =
      ∑ D ∈ Q.parts, ν.real D *
        ∑ B ∈ R.parts, Real.negMulLog ((∫ z in D, φ B z ∂ν) / ν.real D) := by
    rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
      sum_parts_inf' R (Q.preimage π) _ (by simp), Finset.sum_comm]
    have hsum_pre (C : Set X) (hC : C ∈ (Q.preimage π).parts) :
        ∑ B ∈ R.parts, Real.negMulLog (μ.real (B ∩ C)) =
          Real.negMulLog (μ.real C) +
            μ.real C * ∑ B ∈ R.parts, Real.negMulLog (μ.real (B ∩ C) / μ.real C) := by
      by_cases hC0 : μ.real C = 0
      · have hBC0 (B : Set X) : μ.real (B ∩ C) = 0 := le_antisymm
          ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hC0) measureReal_nonneg
        simp [hBC0, hC0]
      · have hsum1 : ∑ B ∈ R.parts, μ.real (B ∩ C) = μ.real C := by
          have hunion : (⋃ B ∈ R.parts, B ∩ C) = C := by
            ext x
            have hsup : (⋃ B ∈ R.parts, B) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
            refine ⟨fun hx ↦ let ⟨_, _, hxBC⟩ := Set.mem_iUnion₂.mp hx; hxBC.2, fun hxC ↦ ?_⟩
            obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
            exact Set.mem_iUnion₂.mpr ⟨B, hB, hxB, hxC⟩
          conv_rhs => rw [← hunion]
          exact (measureReal_biUnion_finset (μ := μ) (f := fun B ↦ B ∩ C)
            (fun _ h₁ _ h₂ hne ↦
              (R.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
            (fun B hB ↦ (hR B hB).inter (hQ_X_meas C hC))).symm
        have hexp (B : Set X) : Real.negMulLog (μ.real (B ∩ C)) =
            (μ.real (B ∩ C) / μ.real C) * Real.negMulLog (μ.real C) +
              μ.real C * Real.negMulLog (μ.real (B ∩ C) / μ.real C) := by
          conv_lhs => rw [show μ.real (B ∩ C) = μ.real C * (μ.real (B ∩ C) / μ.real C) from
            (mul_div_cancel₀ _ hC0).symm]
          exact Real.negMulLog_mul _ _
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum1,
          div_self hC0, one_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsum_pre, Finset.sum_add_distrib, add_sub_cancel_left]
    rw [sum_parts_preimage' Q π _ (by simp)]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDM : MeasurableSet D := hQ_meas D hD
    have hnu_eq : μ.real (π ⁻¹' D) = ν.real D := by
      rw [Measure.real, Measure.real, hmp.measure_preimage hDM.nullMeasurableSet]
    rw [hnu_eq]
    congr 1
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [h_prod_meas B (hR B hB) D hDM]
  have hent_int : Integrable (fun y : Y ↦ partitionEntropy (κ y) R) ν := by
    have hmeas : Measurable (fun y : Y ↦ partitionEntropy (κ y) R) := by
      simp_rw [partitionEntropy_def]
      exact Finset.measurable_sum R.parts fun B hB ↦
        Real.continuous_negMulLog.measurable.comp (hφ_meas B (hR B hB))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log (R.parts.card : ℝ)) ?_
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (partitionEntropy_nonneg (μ := κ y) R)]
    exact partitionEntropy_le_log_card (μ := κ y) hR
  have hD_le (D : Set Y) (hD : D ∈ Q.parts) :
      ν.real D * ∑ B ∈ R.parts, Real.negMulLog ((∫ z in D, φ B z ∂ν) / ν.real D) ≤
        (∫ y in D, partitionEntropy (κ y) R ∂ν) + η * ν.real D := by
    have hDM : MeasurableSet D := hQ_meas D hD
    by_cases hD0 : ν.real D = 0
    · rw [hD0, zero_mul, mul_zero, add_zero]
      exact setIntegral_nonneg hDM fun y _ ↦ partitionEntropy_nonneg (μ := κ y) R
    · have hD_pos : 0 < ν.real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hD0)
      have h_pt (y : Y) (hy : y ∈ D) :
          ∑ B ∈ R.parts, Real.negMulLog ((∫ z in D, φ B z ∂ν) / ν.real D) ≤
            partitionEntropy (κ y) R + η := by
        have hsum_le : ∑ B ∈ R.parts,
            Real.negMulLog ((∫ z in D, φ B z ∂ν) / ν.real D) ≤
            ∑ B ∈ R.parts, (Real.negMulLog (φ B y) + ε₀) := by
          refine Finset.sum_le_sum fun B hB ↦ ?_
          have hb_avg := hc_bounds D hDM hD_pos B (hR B hB)
          have hb_pt := hφ_bounds B y
          have hdist : dist ((∫ z in D, φ B z ∂ν) / ν.real D) (φ B y) < δ := by
            rw [Real.dist_eq]
            exact (hD_avg D hD hD_pos ⟨B, hB⟩ y hy).trans_lt hM_inv_lt
          have hnm := hδ _ hb_avg _ hb_pt hdist
          rw [Real.dist_eq] at hnm
          linarith [(abs_lt.mp hnm).2]
        have hphi_eq : ∀ B : Set X, φ B y = (κ y).real B := fun _ ↦ rfl
        simp_rw [hphi_eq] at hsum_le
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← partitionEntropy_def,
          show (R.parts.card : ℝ) * ε₀ = η by simp [ε₀, mul_div_cancel₀ _ hR_pos.ne']] at hsum_le
        exact hsum_le
      have hconst_int : IntegrableOn
          (fun _ ↦ ∑ B ∈ R.parts, Real.negMulLog ((∫ z in D, φ B z ∂ν) / ν.real D)) D ν :=
        integrableOn_const (hs := measure_ne_top _ _)
      have hrhs_int : IntegrableOn (fun y : Y ↦ partitionEntropy (κ y) R + η) D ν :=
        (hent_int.integrableOn).add (integrableOn_const (hs := measure_ne_top _ _))
      have hint_mono := setIntegral_mono_on hconst_int hrhs_int hDM h_pt
      rw [setIntegral_const, smul_eq_mul,
        integral_add hent_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
        setIntegral_const, smul_eq_mul] at hint_mono
      simpa [mul_comm η (ν.real D)] using hint_mono
  have hQ_union : (⋃ D ∈ Q.parts, D) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  have hsum_nu : ∑ D ∈ Q.parts, ν.real D = 1 := by
    have h1 := (measureReal_biUnion_finset (μ := ν) (f := id)
      (fun _ h₁ _ h₂ hne ↦ Q.disjoint h₁ h₂ hne) hQ_meas).symm
    simpa [hQ_union] using h1
  have hsum_int :
      ∑ D ∈ Q.parts, ∫ y in D, partitionEntropy (κ y) R ∂ν =
        ∫ y : Y, partitionEntropy (κ y) R ∂ν := by
    have hbi := (integral_biUnion_finset Q.parts (s := id) hQ_meas Q.disjoint
      (fun _ _ ↦ hent_int.integrableOn)).symm
    simpa [hQ_union] using hbi
  refine ⟨Q, hQ_meas, ?_⟩
  calc condPartitionEntropy μ R (Q.preimage π)
      = ∑ D ∈ Q.parts, ν.real D *
          ∑ B ∈ R.parts, Real.negMulLog ((∫ z in D, φ B z ∂ν) / ν.real D) := hcond_eq_Q
    _ ≤ ∑ D ∈ Q.parts, ((∫ y in D, partitionEntropy (κ y) R ∂ν) + η * ν.real D) :=
        Finset.sum_le_sum hD_le
    _ = (∑ D ∈ Q.parts, ∫ y in D, partitionEntropy (κ y) R ∂ν) +
          η * ∑ D ∈ Q.parts, ν.real D := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∫ y : Y, partitionEntropy (κ y) R ∂ν) + η := by
        rw [hsum_int, hsum_nu, mul_one]

end FiberAndApproximation

section MainTheorem

private noncomputable def exhaustionFinset (G : Type*) [DecidableEq G] [One G] [Infinite G] :
    ℕ → Finset G
  | 0 => {1}
  | n + 1 => insert (Infinite.exists_notMem_finset (exhaustionFinset G n)).choose
      (exhaustionFinset G n)

private lemma one_mem_exhaustionFinset (G : Type*) [DecidableEq G] [One G] [Infinite G]
    (n : ℕ) : (1 : G) ∈ exhaustionFinset G n := by
  induction n with
  | zero => exact Finset.mem_singleton_self 1
  | succ n ih => exact Finset.mem_insert_of_mem ih

private lemma add_one_le_card_exhaustionFinset (G : Type*) [DecidableEq G] [One G] [Infinite G]
    (n : ℕ) : n + 1 ≤ (exhaustionFinset G n).card := by
  induction n with
  | zero => simp [exhaustionFinset]
  | succ n ih =>
    have hnot := (Infinite.exists_notMem_finset (exhaustionFinset G n)).choose_spec
    rw [exhaustionFinset, Finset.card_insert_of_notMem hnot]
    omega

/-- **Countable-to-One Factor Entropy Preservation**: If `π : X → Y` is a `G`-equivariant
measure-preserving factor map between probability-preserving actions of a countable infinite group
`G` admitting Følner sets on standard Borel spaces `(X, μ)` and `(Y, ν)` such that every fiber
`π ⁻¹' {y}` is countable, then `amenableKSEntropy G μ = amenableKSEntropy G ν`. -/
theorem amenableKSEntropy_eq_of_countable_fibers
    {G X Y : Type*} [Group G] [Countable G] [Infinite G]
    (hG : TauCeti.HasFoelnerSets G)
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [MulAction G X] [MulAction G Y] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν]
    {π : X → Y} (hmp : MeasurePreserving π μ ν)
    (heq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (hcnt : ∀ y : Y, (π ⁻¹' {y}).Countable) :
    amenableKSEntropy G μ = amenableKSEntropy G ν := by
  classical
  have hfac : MulAction.IsModZeroFactor G ν μ :=
    ⟨π, hmp, fun g ↦ Eventually.of_forall (heq g)⟩
  refine le_antisymm ?_ (amenableKSEntropy_le_of_isModZeroFactor hfac)
  by_cases htop : amenableKSEntropy G ν = ⊤
  · rw [htop]; exact le_top
  rw [amenableKSEntropy_def]
  refine iSup₂_le fun P hP ↦ ?_
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have _ : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let ψ : X → Y × X := fun x ↦ (π x, x)
  have hψ_meas : Measurable ψ := hmp.measurable.prodMk measurable_id
  let ρ : Measure (Y × X) := μ.map ψ
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).mpr inferInstance
  have hρ_fst : ρ.fst = ν := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply hψ_meas (hs.preimage measurable_fst)]
    have hpre : ψ ⁻¹' (Prod.fst ⁻¹' s) = π ⁻¹' s := rfl
    rw [hpre, hmp.measure_preimage hs.nullMeasurableSet]
  let κ : Kernel Y X := ρ.condKernel
  have hdis : ν ⊗ₘ κ = ρ := by
    have hdis' := Measure.disintegrate ρ κ
    rwa [hρ_fst] at hdis'
  have hy_ae : ∀ᵐ y ∂ν, κ y (π ⁻¹' {y})ᶜ = 0 := by
    let E : Set (Y × X) := {p : Y × X | p.1 ≠ π p.2}
    have hE_eq : MeasurableSet {p : Y × X | p.1 = π p.2} :=
      measurableSet_eq_fun measurable_fst (hmp.measurable.comp measurable_snd)
    have hE : MeasurableSet E := hE_eq.compl
    have hpre_E : ψ ⁻¹' E = ∅ := by ext x; simp [E, ψ]
    have hρE : ρ E = 0 := by rw [Measure.map_apply hψ_meas hE, hpre_E, measure_empty]
    have hcomp_E : ∫⁻ y : Y, κ y (Prod.mk y ⁻¹' E) ∂ν = 0 := by
      rw [← Measure.compProd_apply hE, hdis, hρE]
    have h_ae0 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE)).mp hcomp_E
    filter_upwards [h_ae0] with y hy
    have hpre_y : Prod.mk y ⁻¹' E = (π ⁻¹' {y})ᶜ := by
      ext x; simp [E, eq_comm]
    rwa [← hpre_y]
  let K : ℕ → Finset G := exhaustionFinset G
  have hK1 (n : ℕ) : (1 : G) ∈ K n := one_mem_exhaustionFinset G n
  have hK_card (n : ℕ) : n + 1 ≤ (K n).card := add_one_le_card_exhaustionFinset G n
  have hK_pos (n : ℕ) : (0 : ℝ) < (K n).card := Nat.cast_pos.mpr (by have := hK_card n; omega)
  let F : ℕ → Y → ℝ := fun n y ↦
    partitionEntropy (κ y) (P.groupRefinement (K n)) / ((K n).card : ℝ)
  have hP_ne : P.parts.Nonempty := P.parts_nonempty (univ_ne_bot_of_nonempty X)
  have hlogP_nn : 0 ≤ Real.log (P.parts.card : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr hP_ne.card_pos)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) ν := by
    have hR : ∀ B ∈ (P.groupRefinement (K n)).parts, MeasurableSet B :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (K n)
    have hmeas : Measurable fun y : Y ↦ partitionEntropy (κ y) (P.groupRefinement (K n)) := by
      simp_rw [partitionEntropy_def]
      exact Finset.measurable_sum _ fun B hB ↦
        Real.continuous_negMulLog.measurable.comp
          ((Kernel.measurable_coe κ (hR B hB)).ennreal_toReal)
    exact (hmeas.div_const ((K n).card : ℝ)).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ y ∂ν, ‖F n y‖ ≤ Real.log (P.parts.card : ℝ) := by
    refine ae_of_all _ fun y ↦ ?_
    have hR : ∀ B ∈ (P.groupRefinement (K n)).parts, MeasurableSet B :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (K n)
    have hnn : 0 ≤ F n y :=
      div_nonneg (partitionEntropy_nonneg (μ := κ y) _) (hK_pos n).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_iff₀ (hK_pos n)]
    have hkn_pos : 0 < (P.groupRefinement (K n)).parts.card :=
      ((P.groupRefinement (K n)).parts_nonempty (univ_ne_bot_of_nonempty X)).card_pos
    calc partitionEntropy (κ y) (P.groupRefinement (K n))
        ≤ Real.log ((P.groupRefinement (K n)).parts.card : ℝ) :=
          partitionEntropy_le_log_card (μ := κ y) hR
      _ ≤ Real.log ((P.parts.card ^ (K n).card : ℕ) : ℝ) := by
          refine Real.log_le_log (Nat.cast_pos.mpr hkn_pos) ?_
          exact_mod_cast card_parts_groupRefinement_le P (K n)
      _ = Real.log (P.parts.card : ℝ) * ((K n).card : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow, mul_comm]
  have hF_lim : ∀ᵐ y ∂ν, Tendsto (fun n ↦ F n y) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hy_ae] with y hy_null
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let L : ℝ := max 1 (Real.log (P.parts.card : ℝ))
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog_le_L : Real.log (P.parts.card : ℝ) ≤ L := le_max_right _ _
    let ε₁ : ℝ := (δ / 2) / L
    have hε₁_pos : 0 < ε₁ := div_pos (half_pos hδ) hL_pos
    obtain ⟨A, hA_meas, k, hk_ge, hA_card, hA_compl⟩ :
        ∃ (A : Set X), MeasurableSet A ∧ ∃ k : ℕ, 1 ≤ k ∧
          (∀ S : Finset X, (S : Set X) ⊆ A ∩ π ⁻¹' {y} → S.card ≤ k) ∧
          (κ y).real Aᶜ < ε₁ := by
      rcases (π ⁻¹' {y}).eq_empty_or_nonempty with hemp | hne
      · refine ⟨∅, MeasurableSet.empty, 1, le_rfl, fun S hS ↦ ?_, ?_⟩
        · have hSe : S = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset hS (by simp [hemp]))
          simp [hSe]
        · have hcompl : (κ y) (∅ : Set X)ᶜ = 0 := by
            have hsub : (∅ : Set X)ᶜ ⊆ (π ⁻¹' {y})ᶜ := by simp [hemp]
            exact measure_mono_null hsub hy_null
          have hreal0 : (κ y).real (∅ : Set X)ᶜ = 0 := by
            rw [Measure.real, hcompl, ENNReal.toReal_zero]
          rwa [hreal0]
      · obtain ⟨f, hf⟩ := (hcnt y).exists_surjective hne
        let Am : ℕ → Finset X := fun m ↦ (Finset.range m).image fun i ↦ (f i : X)
        have hAm_mono : Monotone fun m ↦ (Am m : Set X) := fun m n hmn x hx ↦ by
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, Am] at hx ⊢
          obtain ⟨i, hi, rfl⟩ := hx
          exact ⟨i, hi.trans_le hmn, rfl⟩
        have hAm_union : (⋃ m : ℕ, (Am m : Set X)) = π ⁻¹' {y} := by
          ext x
          simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Am]
          constructor
          · rintro ⟨m, i, _, rfl⟩; exact (f i).2
          · intro hx
            obtain ⟨i, hi⟩ := hf ⟨x, hx⟩
            exact ⟨i + 1, i, Nat.lt_succ_self i, congrArg Subtype.val hi⟩
        have htend : Tendsto (fun m ↦ κ y (Am m : Set X)) atTop (𝓝 (κ y (π ⁻¹' {y}))) := by
          rw [← hAm_union]
          exact tendsto_measure_iUnion_atTop hAm_mono
        have hky1 : κ y (π ⁻¹' {y}) = 1 := by
          have := measure_mono_null (Set.Subset.rfl : (π ⁻¹' {y})ᶜ ⊆ (π ⁻¹' {y})ᶜ) hy_null
          have hadd := measure_add_measure_compl (μ := κ y)
            (MeasurableSet.preimage (measurableSet_singleton y) hmp.measurable)
          rw [hy_null, add_zero, measure_univ] at hadd
          exact hadd
        rw [hky1] at htend
        have htend_real : Tendsto (fun m ↦ (κ y).real (Am m : Set X)) atTop (𝓝 1) := by
          simp_rw [Measure.real_def]
          have hcomp := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
          exact ENNReal.toReal_one ▸ hcomp
        obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend_real) ε₁ hε₁_pos
        refine ⟨(Am m : Set X), (Am m).measurableSet, max 1 (Am m).card, le_max_left _ _,
          fun S hS ↦ ?_, ?_⟩
        · have hSub : S ⊆ Am m := fun x hx ↦ Finset.mem_coe.mp (hS hx).1
          exact (Finset.card_le_card hSub).trans (le_max_right _ _)
        · have hAm_meas : MeasurableSet (Am m : Set X) := (Am m).measurableSet
          have hcomp : (κ y).real (Am m : Set X)ᶜ = 1 - (κ y).real (Am m : Set X) := by
            rw [measureReal_compl hAm_meas, Measure.real, measure_univ, ENNReal.toReal_one]
          have hdist := hm m le_rfl
          rw [Real.dist_eq, abs_sub_lt_iff] at hdist
          linarith [hdist.2]
    let B : ℝ := Real.log 2 + Real.log k
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (δ / 2) / max 1 (|B| + 1) by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hR : ∀ C ∈ (P.groupRefinement (K n)).parts, MeasurableSet C :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (K n)
    have hcond := partitionEntropy_condKernel_le κ hy_null hA_meas hk_ge hA_card hR
    have hcard_log :
        Real.log ((P.groupRefinement (K n)).parts.card : ℝ) ≤
          ((K n).card : ℝ) * Real.log (P.parts.card : ℝ) := by
      have hkn_pos : 0 < (P.groupRefinement (K n)).parts.card :=
        ((P.groupRefinement (K n)).parts_nonempty (univ_ne_bot_of_nonempty X)).card_pos
      calc Real.log ((P.groupRefinement (K n)).parts.card : ℝ)
          ≤ Real.log ((P.parts.card ^ (K n).card : ℕ) : ℝ) := by
            refine Real.log_le_log (Nat.cast_pos.mpr hkn_pos) ?_
            exact_mod_cast card_parts_groupRefinement_le P (K n)
        _ = ((K n).card : ℝ) * Real.log (P.parts.card : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    have hF_nn : 0 ≤ F n y :=
      div_nonneg (partitionEntropy_nonneg (μ := κ y) _) (hK_pos n).le
    have hdiv_le : F n y ≤ B / ((K n).card : ℝ) + (κ y).real Aᶜ * Real.log (P.parts.card : ℝ) := by
      dsimp only [F, B]
      have h1 : B + (κ y).real Aᶜ * Real.log ((P.groupRefinement (K n)).parts.card : ℝ) ≤
          B + (κ y).real Aᶜ * (((K n).card : ℝ) * Real.log (P.parts.card : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard_log measureReal_nonneg)
      calc partitionEntropy (κ y) (P.groupRefinement (K n)) / ((K n).card : ℝ)
          ≤ (B + (κ y).real Aᶜ * (((K n).card : ℝ) * Real.log (P.parts.card : ℝ))) /
              ((K n).card : ℝ) :=
            div_le_div_of_nonneg_right (hcond.trans h1) (hK_pos n).le
        _ = B / ((K n).card : ℝ) + (κ y).real Aᶜ * Real.log (P.parts.card : ℝ) := by
            field_simp [(hK_pos n).ne']
    have hterm1 : B / ((K n).card : ℝ) < δ / 2 := by
      have hK_ge_N1 : ((N : ℝ) + 1) ≤ (K n).card := by
        have := hK_card n
        exact_mod_cast (show N + 1 ≤ (K n).card by omega)
      have hB_le : B ≤ max 1 (|B| + 1) :=
        (le_abs_self B).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      have hmax_pos : (0 : ℝ) < max 1 (|B| + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hinv_le : (1 : ℝ) / ((K n).card : ℝ) ≤ (1 : ℝ) / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hK_ge_N1
      calc B / ((K n).card : ℝ)
          ≤ max 1 (|B| + 1) * (1 / ((K n).card : ℝ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hB_le (hK_pos n).le
        _ ≤ max 1 (|B| + 1) * (1 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hinv_le hmax_pos.le
        _ < max 1 (|B| + 1) * ((δ / 2) / max 1 (|B| + 1)) :=
            mul_lt_mul_of_pos_left hN hmax_pos
        _ = δ / 2 := mul_div_cancel₀ _ hmax_pos.ne'
    have hterm2 : (κ y).real Aᶜ * Real.log (P.parts.card : ℝ) ≤ δ / 2 := by
      calc (κ y).real Aᶜ * Real.log (P.parts.card : ℝ)
          ≤ ε₁ * L := mul_le_mul hA_compl.le hlog_le_L hlogP_nn hε₁_pos.le
        _ = δ / 2 := div_mul_cancel₀ _ hL_pos.ne'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn]
    linarith
  have hdom : Tendsto (fun n ↦ ∫ y : Y, F n y ∂ν) atTop (𝓝 (∫ _ : Y, (0 : ℝ) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.log (P.parts.card : ℝ))
      hF_meas (integrable_const _) hF_bound hF_lim
  simp only [integral_zero] at hdom
  refine ENNReal.ofReal_le_iff_le_toReal htop |>.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hdom) (ε / 2) (half_pos hε)
  have hFn_lt : (∫ y : Y, F n y ∂ν) < ε / 2 := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hn n le_rfl)).2
    exact this
  have hInt_lt : ∫ y : Y, partitionEntropy (κ y) (P.groupRefinement (K n)) ∂ν <
      (ε / 2) * (K n).card := by
    have hdiv_int : ∫ y : Y, F n y ∂ν =
        (∫ y : Y, partitionEntropy (κ y) (P.groupRefinement (K n)) ∂ν) / (K n).card := by
      simp [F, integral_div]
    rw [hdiv_int, div_lt_iff₀ (hK_pos n)] at hFn_lt
    exact hFn_lt
  have hRn : ∀ C ∈ (P.groupRefinement (K n)).parts, MeasurableSet C :=
    fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (K n)
  obtain ⟨Q, hQ_meas, hQ_cond⟩ :=
    exists_discretized_partition_condPartitionEntropy_le μ ν hmp κ hdis
      (P.groupRefinement (K n)) hRn (mul_pos (half_pos hε) (hK_pos n))
  have hQ_X_meas : ∀ C ∈ (Q.preimage π).parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ_meas hmp.measurable
  have hQ_ref_le : (Q.preimage π).groupRefinement (K n) ≤ Q.preimage π := by
    simpa [Finpartition.groupRefinement_singleton_one] using
      (Q.preimage π).groupRefinement_anti_subset (Finset.singleton_subset_iff.mpr (hK1 n))
  have hcond_mono :
      condPartitionEntropy μ (P.groupRefinement (K n)) ((Q.preimage π).groupRefinement (K n)) ≤
        condPartitionEntropy μ (P.groupRefinement (K n)) (Q.preimage π) :=
    condPartitionEntropy_mono_right hRn
      (fun _ ↦ (Q.preimage π).measurableSet_of_mem_groupRefinement hQ_X_meas (K n)) hQ_ref_le
  have hdiff_lt :
      amenablePartitionEntropy G μ (P ⊓ Q.preimage π) - amenablePartitionEntropy G ν Q < ε := by
    have h1 := amenablePartitionEntropy_diff_le_condPartitionEntropy hG μ ν hmp heq hP hQ_meas
      (hK1 n)
    have h2 : condPartitionEntropy μ (P.groupRefinement (K n)) (Q.preimage π) <
        ε * (K n).card := by linarith
    have h3 : condPartitionEntropy μ (P.groupRefinement (K n))
        ((Q.preimage π).groupRefinement (K n)) / (K n).card < ε :=
      (div_lt_iff₀ (hK_pos n)).mpr (hcond_mono.trans_lt h2)
    linarith
  have hP_le_inf : amenablePartitionEntropy G μ P ≤
      amenablePartitionEntropy G μ (P ⊓ Q.preimage π) := by
    have hPQ_meas : ∀ C ∈ (P ⊓ Q.preimage π).parts, MeasurableSet C :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hQ_X_meas
    have h0 := amenablePartitionEntropy_le_add (G := G) (μ := μ) hPQ_meas hP
    rwa [condPartitionEntropy_eq_zero_of_le μ inf_le_left, add_zero] at h0
  have hQ_le_KS : amenablePartitionEntropy G ν Q ≤ (amenableKSEntropy G ν).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal htop).mp
      (ofReal_amenablePartitionEntropy_le_amenableKSEntropy hQ_meas)
  linarith

end MainTheorem

end MeasureTheory
