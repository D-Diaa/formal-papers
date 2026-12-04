module

public import PaperLib.Topology.ZeroDimBaire.EllisPartition
public import PaperLib.Topology.Dimension.ZeroDimensional
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.Topology.Instances.SequenceMetric
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Pears--Stone Embedding and Closed-Embedding Theorems in Generalized Baire Space

This module defines the canonical discrete space of continuum cardinality
`TopologicalSpace.ContinuumDiscrete` (`#ContinuumDiscrete = 𝔠`), develops minimal disjoint
word-cylinder decompositions of open subsets of generalized Baire spaces `ℕ → Ω`, establishes a
general closed-embedding upgrade for completely metrizable subspaces of `ℕ → Ω` when `Ω` is
infinite and discrete, and proves both parts of the Pears--Stone theorem (Pears 1975, Ch. 7,
Thm. 3.1; Stone 1962, Thm. 2):

1. Every ultranormal metrizable space `X : Type u` of cardinality at most `continuum.{u}` embeds
   topologically into `ℕ → Ω` for any discrete space `Ω : Type v` of cardinality `continuum.{v}`.
2. If `X` is furthermore completely metrizable, then `X` admits a closed topological embedding into
   `ℕ → Ω`.

Positive witnesses on `ℕ → Bool`, `ℕ → ℕ`, and `ℚ`, together with negative and sharpness witnesses
(`ℝ` does not embed into `ℕ → ContinuumDiscrete`, and `ℚ` embeds yet admits no closed embedding),
verify non-vacuity and tightness of all hypotheses.

## Main declarations

- `TopologicalSpace.ContinuumDiscrete`, `TopologicalSpace.ContinuumDiscrete.equivReal`,
  `TopologicalSpace.ContinuumDiscrete.equivReal_apply`,
  `TopologicalSpace.ContinuumDiscrete.equivReal_symm_apply`,
  `TopologicalSpace.card_continuumDiscrete`.
- `PiNat.prodHomeomorphSelf`, `PiNat.prodHomeomorphSelf_apply`,
  `PiNat.prodHomeomorphSelf_symm_apply`,
  `PiNat.exists_pairwiseDisjoint_wordCylinder_of_isOpen`,
  `PiNat.exists_pairwiseDisjoint_sigmaFin_cylinder_of_isOpen`,
  `Topology.IsEmbedding.exists_isClosedEmbedding_pi_nat`.
- `UltranormalSpace.exists_isEmbedding_pi_nat`,
  `UltranormalSpace.exists_isEmbedding_pi_nat_continuumDiscrete`,
  `UltranormalSpace.exists_isClosedEmbedding_pi_nat`,
  `UltranormalSpace.exists_isClosedEmbedding_pi_nat_continuumDiscrete`.
- `UltranormalSpace.exists_isClosedEmbedding_cantor_continuumDiscrete`,
  `UltranormalSpace.exists_isClosedEmbedding_baire_continuumDiscrete`,
  `UltranormalSpace.exists_isEmbedding_rat_continuumDiscrete`,
  `UltranormalSpace.not_exists_isEmbedding_real_continuumDiscrete`,
  `UltranormalSpace.not_exists_isClosedEmbedding_rat_continuumDiscrete`.
-/

@[expose] public section

open Cardinal Function Set TopologicalSpace Topology

universe u v

namespace TopologicalSpace

section ContinuumDiscrete

/-- The canonical discrete topological space of cardinality continuum, realized via `ℝ`. -/
@[ext]
structure ContinuumDiscrete : Type where
  /-- Underlying real number. -/
  val : ℝ

namespace ContinuumDiscrete

/-- Canonical bijection between `ContinuumDiscrete` and `ℝ`. -/
def equivReal : ContinuumDiscrete ≃ ℝ where
  toFun := ContinuumDiscrete.val
  invFun := ContinuumDiscrete.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `ContinuumDiscrete.equivReal`. -/
@[simp, grind =]
theorem equivReal_apply (x : ContinuumDiscrete) : equivReal x = x.val := rfl

/-- Inverse evaluation of `ContinuumDiscrete.equivReal`. -/
@[simp, grind =]
theorem equivReal_symm_apply (x : ℝ) : equivReal.symm x = ⟨x⟩ := rfl

instance instTopologicalSpace : TopologicalSpace ContinuumDiscrete := ⊥

instance instDiscreteTopology : DiscreteTopology ContinuumDiscrete := ⟨rfl⟩

instance instNonempty : Nonempty ContinuumDiscrete := ⟨⟨0⟩⟩

instance instNontrivial : Nontrivial ContinuumDiscrete :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by simp [ContinuumDiscrete.ext_iff] at h⟩⟩

end ContinuumDiscrete

/-- `ContinuumDiscrete` has cardinality equal to the continuum `𝔠`. -/
@[simp]
theorem card_continuumDiscrete : Cardinal.mk ContinuumDiscrete = Cardinal.continuum.{0} :=
  (Cardinal.mk_congr ContinuumDiscrete.equivReal).trans Cardinal.mk_real

end ContinuumDiscrete

end TopologicalSpace

namespace PiNat

section ProductAndCylinders

/-- Canonical homeomorphism `(ℕ → Ω) × (ℕ → Ω) ≃ₜ (ℕ → Ω)` interleaving two sequences via
`Equiv.natSumNatEquivNat`. -/
def prodHomeomorphSelf (Ω : Type*) [TopologicalSpace Ω] :
    (ℕ → Ω) × (ℕ → Ω) ≃ₜ (ℕ → Ω) :=
  (Homeomorph.sumArrowHomeomorphProdArrow (ι := ℕ) (ι' := ℕ) (X := Ω)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ Ω) Equiv.natSumNatEquivNat)

/-- Forward evaluation of `PiNat.prodHomeomorphSelf` at an interleaved index. -/
@[simp, grind =]
theorem prodHomeomorphSelf_apply {Ω : Type*} [TopologicalSpace Ω]
    (p : (ℕ → Ω) × (ℕ → Ω)) (k : ℕ ⊕ ℕ) :
    prodHomeomorphSelf Ω p (Sum.elim (fun x ↦ 2 * x) (fun x ↦ 2 * x + 1) k) =
      Sum.elim p.1 p.2 k := by
  rw [← Equiv.natSumNatEquivNat_apply]
  change (Homeomorph.piCongrLeft (Y := fun _ ↦ Ω) Equiv.natSumNatEquivNat)
    ((Homeomorph.sumArrowHomeomorphProdArrow (ι := ℕ) (ι' := ℕ) (X := Ω)).symm p)
    (Equiv.natSumNatEquivNat k) = _
  rw [Homeomorph.piCongrLeft_apply_apply]
  cases k <;> rfl

/-- Inverse evaluation of `PiNat.prodHomeomorphSelf`. -/
@[simp, grind =]
theorem prodHomeomorphSelf_symm_apply {Ω : Type*} [TopologicalSpace Ω] (f : ℕ → Ω) :
    (prodHomeomorphSelf Ω).symm f =
      (fun n ↦ f (Equiv.natSumNatEquivNat (Sum.inl n)),
       fun n ↦ f (Equiv.natSumNatEquivNat (Sum.inr n))) := by
  rfl

/-- Every open subset `U` of `ℕ → Ω` (for discrete `Ω`) decomposes into a pairwise-disjoint family
of clopen word cylinders indexed by minimal prefix words `J ⊆ List Ω`. -/
theorem exists_pairwiseDisjoint_wordCylinder_of_isOpen {Ω : Type v} [TopologicalSpace Ω]
    [DiscreteTopology Ω] (U : Set (ℕ → Ω)) (hUo : IsOpen U) :
    ∃ J : Set (List Ω),
      (∀ w ∈ J, wordCylinder w ⊆ U) ∧
      J.Pairwise (Disjoint on wordCylinder) ∧
      (⋃ w ∈ J, wordCylinder w) = U := by
  classical
  have hcyl_ex : ∀ y : U, ∃ k : ℕ, cylinder y.1 k ⊆ U := by
    intro ⟨y, hyU⟩
    obtain ⟨v, ⟨z, k, rfl⟩, hyz, hvU⟩ :=
      (isTopologicalBasis_cylinders (fun _ ↦ Ω)).exists_subset_of_mem_open hyU hUo
    rw [← mem_cylinder_iff_eq.mp hyz] at hvU
    exact ⟨k, hvU⟩
  let kmin : U → ℕ := fun y ↦ Nat.find (hcyl_ex y)
  let wmin : U → List Ω := fun y ↦ (res y.1 (kmin y)).reverse
  let J : Set (List Ω) := Set.range wmin
  refine ⟨J, ?_, ?_, ?_⟩
  · rintro w ⟨y, rfl⟩
    dsimp [wmin]
    rw [wordCylinder_reverse_res]
    exact Nat.find_spec (hcyl_ex y)
  · rintro w₁ ⟨y₁, rfl⟩ w₂ ⟨y₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases prefix_or_prefix_of_mem_wordCylinder hz₁ hz₂ with hpref | hpref
    · have hlen : kmin y₁ ≤ kmin y₂ := by
        simpa [wmin, List.length_reverse, res_length] using hpref.length_le
      have hy₂_mem : y₂.1 ∈ cylinder y₁.1 (kmin y₁) := by
        rw [← wordCylinder_reverse_res]
        exact hpref.wordCylinder_subset
          (by rw [wordCylinder_reverse_res]; exact self_mem_cylinder _ _)
      have hcyl_eq : cylinder y₂.1 (kmin y₁) = cylinder y₁.1 (kmin y₁) :=
        mem_cylinder_iff_eq.mp hy₂_mem
      have hsub : cylinder y₂.1 (kmin y₁) ⊆ U := hcyl_eq ▸ Nat.find_spec (hcyl_ex y₁)
      have hle2 : kmin y₂ ≤ kmin y₁ := Nat.find_min' (hcyl_ex y₂) hsub
      have hlen_eq : (wmin y₂).length ≤ (wmin y₁).length := by
        simp [wmin, List.length_reverse, res_length, hle2]
      exact hne (hpref.eq_of_length_le hlen_eq)
    · have hy₁_mem : y₁.1 ∈ cylinder y₂.1 (kmin y₂) := by
        rw [← wordCylinder_reverse_res]
        exact hpref.wordCylinder_subset
          (by rw [wordCylinder_reverse_res]; exact self_mem_cylinder _ _)
      have hcyl_eq : cylinder y₁.1 (kmin y₂) = cylinder y₂.1 (kmin y₂) :=
        mem_cylinder_iff_eq.mp hy₁_mem
      have hsub : cylinder y₁.1 (kmin y₂) ⊆ U := hcyl_eq ▸ Nat.find_spec (hcyl_ex y₂)
      have hle1 : kmin y₁ ≤ kmin y₂ := Nat.find_min' (hcyl_ex y₁) hsub
      have hlen_eq : (wmin y₁).length ≤ (wmin y₂).length := by
        simp [wmin, List.length_reverse, res_length, hle1]
      exact hne (hpref.eq_of_length_le hlen_eq).symm
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro w ⟨y, rfl⟩
      dsimp [wmin]
      rw [wordCylinder_reverse_res]
      exact Nat.find_spec (hcyl_ex y)
    · intro y hyU
      refine mem_iUnion₂.mpr ⟨wmin ⟨y, hyU⟩, ⟨⟨y, hyU⟩, rfl⟩, ?_⟩
      dsimp [wmin]
      rw [wordCylinder_reverse_res]
      exact self_mem_cylinder y _

/-- Sigma-indexed finite-tuple variant of `PiNat.exists_pairwiseDisjoint_wordCylinder_of_isOpen`:
every open `U ⊆ (ℕ → Ω)` decomposes into pairwise-disjoint clopen cylinders indexed by
`J ⊆ Σ k : ℕ, Fin k → Ω`. -/
theorem exists_pairwiseDisjoint_sigmaFin_cylinder_of_isOpen {Ω : Type v} [TopologicalSpace Ω]
    [DiscreteTopology Ω] (U : Set (ℕ → Ω)) (hUo : IsOpen U) :
    ∃ J : Set (Σ k : ℕ, Fin k → Ω),
      (∀ p ∈ J, wordCylinder (List.ofFn p.2) ⊆ U) ∧
      J.Pairwise (Disjoint on fun p ↦ wordCylinder (List.ofFn p.2)) ∧
      (⋃ p ∈ J, wordCylinder (List.ofFn p.2)) = U := by
  obtain ⟨J₀, hJ₀sub, hJ₀disj, hJ₀cov⟩ :=
    exists_pairwiseDisjoint_wordCylinder_of_isOpen U hUo
  let toSig : List Ω → Σ k : ℕ, Fin k → Ω := fun w ↦ ⟨w.length, fun i ↦ w[i.1]⟩
  have hofFn_toSig (w : List Ω) : List.ofFn (toSig w).2 = w := by
    refine List.ext_getElem (by simp [toSig]) fun i hi₁ hi₂ ↦ by simp [toSig]
  have htoSig_inj : Injective toSig := fun w₁ w₂ h ↦ by
    simpa [hofFn_toSig] using congrArg (fun p : Σ k : ℕ, Fin k → Ω ↦ List.ofFn p.2) h
  refine ⟨toSig '' J₀, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hofFn_toSig]
    exact hJ₀sub w hw
  · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
    change Disjoint (wordCylinder (List.ofFn (toSig w₁).2))
      (wordCylinder (List.ofFn (toSig w₂).2))
    rw [hofFn_toSig, hofFn_toSig]
    exact hJ₀disj hw₁ hw₂ fun h ↦ hne (congrArg toSig h)
  · ext x
    simp only [mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨p, ⟨w, hw, rfl⟩, hx⟩
      rw [hofFn_toSig] at hx
      rw [← hJ₀cov]
      exact mem_iUnion₂.mpr ⟨w, hw, hx⟩
    · intro hx
      rw [← hJ₀cov] at hx
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hx
      exact ⟨toSig w, ⟨w, hw, rfl⟩, by rwa [hofFn_toSig]⟩

end ProductAndCylinders

end PiNat

section ClosedUpgrade

private lemma isGδ_range_of_isCompletelyMetrizableSpace {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {Ω : Type v} [TopologicalSpace Ω] [DiscreteTopology Ω]
    {h₀ : X → (ℕ → Ω)} (hh₀ : IsEmbedding h₀) : IsGδ (Set.range h₀) := by
  have hcm : IsCompletelyMetrizableSpace (Set.range h₀) :=
    hh₀.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hclosure : IsGδ (closure (Set.range h₀)) := isClosed_closure.isGδ
  exact TauCeti.isGδ_of_isCompletelyMetrizableSpace hclosure

private lemma exists_nat_open_iInter_eq_of_isGδ {Y : Type*} [TopologicalSpace Y] {G : Set Y}
    (hG : IsGδ G) : ∃ U : ℕ → Set Y, (∀ m, IsOpen (U m)) ∧ (⋂ m, U m) = G := by
  obtain ⟨T, hTo, hTcnt, rfl⟩ := hG
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, by simp⟩
  · obtain ⟨u, hu⟩ := hTcnt.exists_eq_range hTne
    refine ⟨u, fun m ↦ hTo (u m) (hu ▸ mem_range_self m), ?_⟩
    rw [hu, sInter_range]

/-- **Closed-embedding upgrade for generalized Baire spaces**: if `X` is completely metrizable
and embeds topologically into `ℕ → Ω` for an infinite discrete space `Ω`, then `X` admits a closed
topological embedding into `ℕ → Ω`. -/
theorem Topology.IsEmbedding.exists_isClosedEmbedding_pi_nat
    {X : Type u} [TopologicalSpace X] [IsCompletelyMetrizableSpace X]
    {Ω : Type v} [TopologicalSpace Ω] [DiscreteTopology Ω] [Infinite Ω]
    {h₀ : X → (ℕ → Ω)} (hh₀ : IsEmbedding h₀) :
    ∃ h : X → (ℕ → Ω), IsClosedEmbedding h := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | _
  · refine ⟨h₀, hh₀, ?_⟩
    rw [Set.range_eq_empty]
    exact isClosed_empty
  let G : Set (ℕ → Ω) := Set.range h₀
  have hG_gdelta : IsGδ G := isGδ_range_of_isCompletelyMetrizableSpace hh₀
  obtain ⟨U, hUo, hUG⟩ := exists_nat_open_iInter_eq_of_isGδ hG_gdelta
  choose J hJsub hJdisj hJcov using fun m ↦
    PiNat.exists_pairwiseDisjoint_wordCylinder_of_isOpen (U m) (hUo m)
  obtain ⟨eList⟩ := Cardinal.eq.mp (Cardinal.mk_list_eq_mk Ω)
  let e (m : ℕ) (w : J m) : Ω := eList w.1
  have he_inj (m : ℕ) : Injective (e m) := fun w₁ w₂ heq ↦
    Subtype.ext (eList.injective heq)
  have hβ_ex : ∀ (m : ℕ) (y : G), ∃ w : J m, y.1 ∈ PiNat.wordCylinder w.1 := by
    intro m ⟨y, hyG⟩
    have hyU : y ∈ U m := by
      rw [← hUG] at hyG
      exact mem_iInter.mp hyG m
    rw [← hJcov m] at hyU
    obtain ⟨w, hwJ, hyw⟩ := mem_iUnion₂.mp hyU
    exact ⟨⟨w, hwJ⟩, hyw⟩
  let β (m : ℕ) (y : G) : J m := (hβ_ex m y).choose
  have hβ_mem (m : ℕ) (y : G) : y.1 ∈ PiNat.wordCylinder (β m y).1 :=
    (hβ_ex m y).choose_spec
  have hβ_unique (m : ℕ) (y : G) (w : J m) (hyw : y.1 ∈ PiNat.wordCylinder w.1) :
      β m y = w := by
    by_contra hne
    have hSne : (β m y).1 ≠ w.1 := fun h ↦ hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hJdisj m (β m y).2 w.2 hSne) (hβ_mem m y) hyw
  let ψ₀ : G → (ℕ → Ω) × (ℕ → Ω) := fun y ↦ (y.1, fun m ↦ e m (β m y))
  have hψ₀_cont : Continuous ψ₀ := by
    refine continuous_subtype_val.prodMk (continuous_pi fun m ↦ ?_)
    rw [continuous_discrete_rng]
    intro a
    have hpre : (fun y : G ↦ e m (β m y)) ⁻¹' {a} =
        ⋃ (w : J m) (_ : e m w = a), (Subtype.val : G → (ℕ → Ω)) ⁻¹' PiNat.wordCylinder w.1 := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop]
      constructor
      · intro h
        exact ⟨β m y, h, hβ_mem m y⟩
      · rintro ⟨w, hwa, hyw⟩
        rw [hβ_unique m y w hyw, hwa]
    rw [hpre]
    exact isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦
      (PiNat.isOpen_wordCylinder w.1).preimage continuous_subtype_val
  have hψ₀_ind : IsInducing ψ₀ :=
    IsInducing.of_comp hψ₀_cont continuous_fst IsInducing.subtypeVal
  have hψ₀_inj : Injective ψ₀ := fun y₁ y₂ heq ↦
    Subtype.ext (congrArg Prod.fst heq)
  have hψ₀_closed : IsClosed (Set.range ψ₀) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨z, w⟩ hzw
    change (z, w) ∉ Set.range ψ₀ at hzw
    by_cases hzG : z ∈ G
    · have hne : ψ₀ ⟨z, hzG⟩ ≠ (z, w) := fun h ↦ hzw ⟨⟨z, hzG⟩, h⟩
      have hne_snd : (fun m ↦ e m (β m ⟨z, hzG⟩)) ≠ w := fun h ↦
        hne (Prod.ext rfl h)
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hne_snd
      let p := β m ⟨z, hzG⟩
      let N : Set ((ℕ → Ω) × (ℕ → Ω)) :=
        PiNat.wordCylinder p.1 ×ˢ ((fun u : ℕ → Ω ↦ u m) ⁻¹' {w m})
      refine ⟨N, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨hy₁, hy₂⟩ ⟨y, rfl⟩
        change e m (β m y) = w m at hy₂
        have hy_mem : y.1 ∈ PiNat.wordCylinder p.1 := hy₁
        have hβ_eq : β m y = p := hβ_unique m y p hy_mem
        dsimp [p] at hβ_eq
        exact hm (by rw [← hβ_eq, hy₂])
      · exact (PiNat.isOpen_wordCylinder p.1).prod
          ((isOpen_discrete {w m}).preimage (continuous_apply m))
      · exact hβ_mem m ⟨z, hzG⟩
      · rfl
    · have hz_not_iInter : z ∉ ⋂ m, U m := by rwa [hUG]
      rw [mem_iInter, not_forall] at hz_not_iInter
      obtain ⟨m, hzm⟩ := hz_not_iInter
      by_cases hex_p : ∃ p : J m, e m p = w m
      · obtain ⟨p, hp⟩ := hex_p
        let N : Set ((ℕ → Ω) × (ℕ → Ω)) :=
          (PiNat.wordCylinder p.1)ᶜ ×ˢ ((fun u : ℕ → Ω ↦ u m) ⁻¹' {w m})
        refine ⟨N, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨hy₁, hy₂⟩ ⟨y, rfl⟩
          change e m (β m y) = w m at hy₂
          have hβ_eq : β m y = p := he_inj m (hy₂.trans hp.symm)
          exact hy₁ (hβ_eq ▸ hβ_mem m y)
        · exact (PiNat.isClosed_wordCylinder p.1).isOpen_compl.prod
            ((isOpen_discrete {w m}).preimage (continuous_apply m))
        · exact fun hz_cyl ↦ hzm (hJsub m p.1 p.2 hz_cyl)
        · rfl
      · let N : Set ((ℕ → Ω) × (ℕ → Ω)) :=
          Set.univ ×ˢ ((fun u : ℕ → Ω ↦ u m) ⁻¹' {w m})
        refine ⟨N, ?_, ?_, mem_univ z, rfl⟩
        · rintro _ ⟨_, hy₂⟩ ⟨y, rfl⟩
          exact hex_p ⟨β m y, hy₂⟩
        · exact isOpen_univ.prod ((isOpen_discrete {w m}).preimage (continuous_apply m))
  have hψ₀_ce : IsClosedEmbedding ψ₀ := ⟨⟨hψ₀_ind, hψ₀_inj⟩, hψ₀_closed⟩
  let h : X → (ℕ → Ω) := fun x ↦ PiNat.prodHomeomorphSelf Ω (ψ₀ (hh₀.toHomeomorph x))
  refine ⟨h, ?_⟩
  exact (PiNat.prodHomeomorphSelf Ω).isClosedEmbedding.comp
    (hψ₀_ce.comp hh₀.toHomeomorph.isClosedEmbedding)

end ClosedUpgrade

namespace UltranormalSpace

section PearsStone

private lemma dist_le_of_mem_of_diam_le {X : Type*} [MetricSpace X] {s : Set X}
    {x y : X} {r : ℝ} (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ r)
    (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ r :=
  (Metric.dist_le_diam_of_mem hbdd hx hy).trans hdiam

private lemma exists_nat_ball_subset_of_isOpen {X : Type*} [MetricSpace X] {U : Set X}
    (hUo : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ n : ℕ, Metric.ball x (1 / (n + 1 : ℝ)) ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  exact ⟨n, (Metric.ball_subset_ball hn.le).trans hball⟩

private lemma eq_of_forall_dist_le_one_div {X : Type*} [MetricSpace X] {x y : X}
    (h : ∀ n : ℕ, dist x y ≤ 1 / (n + 1 : ℝ)) : x = y := by
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  by_contra hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_not_ge hpos)
  exact not_lt_of_ge (h n) hn

/-- **Pears--Stone embedding theorem**: every ultranormal metrizable space `X : Type u` of
cardinality at most `continuum.{u}` admits a topological embedding into the generalized Baire space
`ℕ → Ω` for any discrete space `Ω : Type v` of cardinality `continuum.{v}`. -/
theorem exists_isEmbedding_pi_nat
    {X : Type u} [TopologicalSpace X] [UltranormalSpace X] [MetrizableSpace X]
    (hcard : Cardinal.mk X ≤ Cardinal.continuum.{u})
    {Ω : Type v} [TopologicalSpace Ω] [DiscreteTopology Ω]
    (hΩ : Cardinal.mk Ω = Cardinal.continuum.{v}) :
    ∃ h : X → (ℕ → Ω), IsEmbedding h := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | _
  · refine ⟨isEmptyElim, ⟨⟨TopologicalSpace.ext (funext fun U ↦ propext ?_)⟩,
      fun x ↦ hEmpty.elim x⟩⟩
    have hU : U = ∅ := Subsingleton.elim U ∅
    subst hU
    simp only [isOpen_induced_iff, isOpen_empty]
    exact ⟨fun _ ↦ ⟨∅, isOpen_empty, rfl⟩, fun _ ↦ trivial⟩
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› := rfl
  choose J O hembJ hOc hOne hOdisj hOcov hObdd using fun n : ℕ ↦
    exists_pairwiseDisjoint_isClopen_cover_of_metric m hm (by positivity : (0 : ℝ) < 1 / (n + 1))
  have hJ_le_Ω : ∀ n : ℕ, Nonempty (J n ↪ Ω) := fun n ↦ by
    obtain ⟨emb⟩ := hembJ n
    apply Cardinal.lift_mk_le'.mp
    calc Cardinal.lift.{v, u} (Cardinal.mk (J n))
        ≤ Cardinal.lift.{v, u} (Cardinal.mk X) := Cardinal.lift_le.mpr ⟨emb⟩
      _ ≤ Cardinal.lift.{v, u} Cardinal.continuum.{u} := Cardinal.lift_le.mpr hcard
      _ = Cardinal.continuum.{max u v} := Cardinal.lift_continuum
      _ = Cardinal.lift.{u, v} Cardinal.continuum.{v} := Cardinal.lift_continuum.symm
      _ = Cardinal.lift.{u, v} (Cardinal.mk Ω) := by rw [hΩ]
  let φ (n : ℕ) : J n ↪ Ω := (hJ_le_Ω n).some
  have hidx_ex : ∀ (n : ℕ) (x : X), ∃ j : J n, x ∈ O n j := fun n x ↦
    mem_iUnion.mp (hOcov n ▸ mem_univ x)
  let idx (n : ℕ) (x : X) : J n := (hidx_ex n x).choose
  have hidx_mem (n : ℕ) (x : X) : x ∈ O n (idx n x) := (hidx_ex n x).choose_spec
  have hidx_eq (n : ℕ) (x : X) (j : J n) (hxj : x ∈ O n j) : idx n x = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hOdisj n hne) (hidx_mem n x) hxj
  let h : X → (ℕ → Ω) := fun x n ↦ φ n (idx n x)
  have h_cont : Continuous h := by
    refine continuous_pi fun n ↦ ?_
    rw [continuous_discrete_rng]
    intro ω
    have hpre : (fun x ↦ h x n) ⁻¹' {ω} = ⋃ (j : J n) (_ : φ n j = ω), O n j := by
      ext x
      simp only [h, mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop]
      constructor
      · intro hω
        exact ⟨idx n x, hω, hidx_mem n x⟩
      · rintro ⟨j, hj, hxj⟩
        rw [hidx_eq n x j hxj, hj]
    rw [hpre]
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hOc n j).isOpen
  have h_inj : Injective h := by
    intro x y hxy
    refine @eq_of_forall_dist_le_one_div X m x y fun n ↦ ?_
    have hcoord : φ n (idx n x) = φ n (idx n y) := congrFun hxy n
    have hid : idx n x = idx n y := (φ n).injective hcoord
    have hy_mem : y ∈ O n (idx n x) := hid ▸ hidx_mem n y
    exact @dist_le_of_mem_of_diam_le X m (O n (idx n x)) x y (1 / (n + 1 : ℝ))
      (hObdd n (idx n x)).1 (hObdd n (idx n x)).2 (hidx_mem n x) hy_mem
  have h_ind : IsInducing h := by
    rw [isInducing_iff]
    refine le_antisymm (continuous_iff_le_induced.mp h_cont) ?_
    intro U hUo
    rw [isOpen_induced_iff]
    have hopen_m : @IsOpen X m.toUniformSpace.toTopologicalSpace U := hUo
    have hlocal : ∀ x : U, ∃ W : Set (ℕ → Ω), IsOpen W ∧ h x.1 ∈ W ∧ h ⁻¹' W ⊆ U := by
      rintro ⟨x, hxU⟩
      obtain ⟨n, hball⟩ := @exists_nat_ball_subset_of_isOpen X m U hopen_m x hxU
      let W : Set (ℕ → Ω) := (fun f : ℕ → Ω ↦ f (n + 1)) ⁻¹' {h x (n + 1)}
      refine ⟨W, (isOpen_discrete {h x (n + 1)}).preimage (continuous_apply (n + 1)),
        rfl, fun y hy ↦ ?_⟩
      change h y (n + 1) = h x (n + 1) at hy
      have hid : idx (n + 1) y = idx (n + 1) x := (φ (n + 1)).injective hy
      have hy_mem : y ∈ O (n + 1) (idx (n + 1) x) := hid ▸ hidx_mem (n + 1) y
      have hdist : @dist X m.toDist y x < 1 / (n + 1 : ℝ) := by
        calc @dist X m.toDist y x
            ≤ 1 / ((n + 1 : ℕ) + 1 : ℝ) :=
              @dist_le_of_mem_of_diam_le X m (O (n + 1) (idx (n + 1) x)) y x
                (1 / ((n + 1 : ℕ) + 1 : ℝ)) (hObdd (n + 1) (idx (n + 1) x)).1
                (hObdd (n + 1) (idx (n + 1) x)).2 hy_mem (hidx_mem (n + 1) x)
          _ < 1 / (n + 1 : ℝ) := by
              push_cast
              exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact hball hdist
    choose W hWo hxW hWU using hlocal
    refine ⟨⋃ x : U, W x, isOpen_iUnion hWo, ?_⟩
    ext y
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨x, hyWx⟩
      exact hWU x hyWx
    · intro hyU
      exact ⟨⟨y, hyU⟩, hxW ⟨y, hyU⟩⟩
  exact ⟨h, h_ind, h_inj⟩

/-- **Pears--Stone embedding theorem** into `ℕ → ContinuumDiscrete`. -/
theorem exists_isEmbedding_pi_nat_continuumDiscrete
    {X : Type u} [TopologicalSpace X] [UltranormalSpace X] [MetrizableSpace X]
    (hcard : Cardinal.mk X ≤ Cardinal.continuum.{u}) :
    ∃ h : X → (ℕ → ContinuumDiscrete), IsEmbedding h :=
  exists_isEmbedding_pi_nat hcard card_continuumDiscrete

/-- **Pears--Stone closed-embedding theorem**: every ultranormal completely metrizable space
`X : Type u` of cardinality at most `continuum.{u}` admits a closed topological embedding into
`ℕ → Ω` for any discrete space `Ω : Type v` of cardinality `continuum.{v}`. -/
theorem exists_isClosedEmbedding_pi_nat
    {X : Type u} [TopologicalSpace X] [UltranormalSpace X] [IsCompletelyMetrizableSpace X]
    (hcard : Cardinal.mk X ≤ Cardinal.continuum.{u})
    {Ω : Type v} [TopologicalSpace Ω] [DiscreteTopology Ω]
    (hΩ : Cardinal.mk Ω = Cardinal.continuum.{v}) :
    ∃ h : X → (ℕ → Ω), IsClosedEmbedding h := by
  obtain ⟨h₀, hh₀⟩ := exists_isEmbedding_pi_nat hcard hΩ
  have _ : Infinite Ω := by
    rw [← Cardinal.aleph0_le_mk_iff, hΩ]
    exact Cardinal.aleph0_le_continuum
  exact hh₀.exists_isClosedEmbedding_pi_nat

/-- **Pears--Stone closed-embedding theorem** into `ℕ → ContinuumDiscrete`. -/
theorem exists_isClosedEmbedding_pi_nat_continuumDiscrete
    {X : Type u} [TopologicalSpace X] [UltranormalSpace X] [IsCompletelyMetrizableSpace X]
    (hcard : Cardinal.mk X ≤ Cardinal.continuum.{u}) :
    ∃ h : X → (ℕ → ContinuumDiscrete), IsClosedEmbedding h :=
  exists_isClosedEmbedding_pi_nat hcard card_continuumDiscrete

end PearsStone

section Witnesses

/-- Positive compact witness: Cantor space `ℕ → Bool` embeds as a closed subspace of
`ℕ → ContinuumDiscrete`. -/
theorem exists_isClosedEmbedding_cantor_continuumDiscrete :
    ∃ h : (ℕ → Bool) → (ℕ → ContinuumDiscrete), IsClosedEmbedding h := by
  have _ : UltranormalSpace (ℕ → Bool) := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  have hcard : Cardinal.mk (ℕ → Bool) ≤ Cardinal.continuum.{0} := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool,
      Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_uzero]
    simp [Cardinal.two_power_aleph0]
  exact exists_isClosedEmbedding_pi_nat_continuumDiscrete hcard

/-- Positive non-compact witness: Baire space `ℕ → ℕ` embeds as a closed subspace of
`ℕ → ContinuumDiscrete`. -/
theorem exists_isClosedEmbedding_baire_continuumDiscrete :
    ∃ h : (ℕ → ℕ) → (ℕ → ContinuumDiscrete), IsClosedEmbedding h := by
  have _ : UltranormalSpace (ℕ → ℕ) := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  have hcard : Cardinal.mk (ℕ → ℕ) ≤ Cardinal.continuum.{0} := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat, Cardinal.lift_uzero,
      Cardinal.aleph0_power_aleph0]
  exact exists_isClosedEmbedding_pi_nat_continuumDiscrete hcard

/-- Positive non-complete witness: `ℚ` embeds topologically into `ℕ → ContinuumDiscrete`. -/
theorem exists_isEmbedding_rat_continuumDiscrete :
    ∃ h : ℚ → (ℕ → ContinuumDiscrete), IsEmbedding h := by
  have _ : UltranormalSpace ℚ := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  have hcard : Cardinal.mk ℚ ≤ Cardinal.continuum.{0} := by
    rw [Cardinal.mkRat]
    exact Cardinal.aleph0_le_continuum
  exact exists_isEmbedding_pi_nat_continuumDiscrete hcard

/-- Negative witness: `ℝ` does not embed topologically into `ℕ → ContinuumDiscrete`. -/
theorem not_exists_isEmbedding_real_continuumDiscrete :
    ¬ ∃ h : ℝ → (ℕ → ContinuumDiscrete), IsEmbedding h := by
  rintro ⟨h, hh⟩
  have hzd : ZeroDimensionalSpace ℝ :=
    zeroDimensionalSpace_def.mpr (hh.isInducing.hasSmallInductiveDimensionLT
      (inferInstance : ZeroDimensionalSpace (ℕ → ContinuumDiscrete)))
  exact not_zeroDimensionalSpace_real hzd

/-- Negative sharpness witness: `ℚ` admits no closed topological embedding into
`ℕ → ContinuumDiscrete`, demonstrating that completeness (`IsCompletelyMetrizableSpace`) is
essential in `UltranormalSpace.exists_isClosedEmbedding_pi_nat`. -/
theorem not_exists_isClosedEmbedding_rat_continuumDiscrete :
    ¬ ∃ h : ℚ → (ℕ → ContinuumDiscrete), IsClosedEmbedding h := by
  rintro ⟨h, hh⟩
  have _ : IsCompletelyMetrizableSpace ℚ := hh.IsCompletelyMetrizableSpace
  have _ : BaireSpace ℚ := BaireSpace.of_completelyPseudoMetrizable
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hU_open (n : ℕ) : IsOpen ({e n}ᶜ : Set ℚ) := isClosed_singleton.isOpen_compl
  have hU_dense (n : ℕ) : Dense ({e n}ᶜ : Set ℚ) := by
    refine dense_iff_inter_open.mpr fun U hUo ⟨q, hqU⟩ ↦ ?_
    obtain ⟨m, hball⟩ := exists_nat_ball_subset_of_isOpen hUo hqU
    let a : ℚ := q + 1 / (m + 2 : ℚ)
    let b : ℚ := q + 1 / (m + 3 : ℚ)
    have ha_dist : dist a q < 1 / (m + 1 : ℝ) := by
      have hdist : dist a q = (1 : ℝ) / ((m : ℝ) + 2) := by
        simp only [a, Rat.dist_eq, add_sub_cancel_left, Rat.cast_div, Rat.cast_one, Rat.cast_add,
          Rat.cast_natCast, Rat.cast_ofNat]
        rw [abs_of_pos (by positivity)]
      rw [hdist]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hb_dist : dist b q < 1 / (m + 1 : ℝ) := by
      have hdist : dist b q = (1 : ℝ) / ((m : ℝ) + 3) := by
        simp only [b, Rat.dist_eq, add_sub_cancel_left, Rat.cast_div, Rat.cast_one, Rat.cast_add,
          Rat.cast_natCast, Rat.cast_ofNat]
        rw [abs_of_pos (by positivity)]
      rw [hdist]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    by_cases ha : a = e n
    · refine ⟨b, hball hb_dist, ?_⟩
      intro hb
      have heq : a = b := ha.trans hb.symm
      have hinv : (1 : ℚ) / (m + 2 : ℚ) = 1 / (m + 3 : ℚ) := add_left_cancel heq
      have hden : (m + 2 : ℚ) = (m + 3 : ℚ) := by
        simpa [one_div] using congrArg Inv.inv hinv
      linarith
    · exact ⟨a, hball ha_dist, ha⟩
  have hd : Dense (⋂ n : ℕ, ({e n}ᶜ : Set ℚ)) := dense_iInter_of_isOpen hU_open hU_dense
  have hem : (⋂ n : ℕ, ({e n}ᶜ : Set ℚ)) = ∅ := by
    ext q
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_forall, not_not]
    simpa [eq_comm] using he q
  rw [hem] at hd
  exact (hd.inter_open_nonempty Set.univ isOpen_univ ⟨(0 : ℚ), mem_univ _⟩).ne_empty (by simp)

end Witnesses

end UltranormalSpace
