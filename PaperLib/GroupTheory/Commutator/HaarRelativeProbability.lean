module

public import Mathlib.MeasureTheory.Group.Circle
public import PaperLib.GroupTheory.Nilpotent.RelativeIsoclinism
public import TauCeti.RepresentationTheory.Compact.Haar

import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Haar-Measure Relative $n$-th Nilpotency Degree and Continuous Relative $n$-Isoclinism

This module develops the Haar-measure relative $n$-th nilpotency degree
`PaperLib.Group.haarRelNilpotencyDegree` for closed subgroups of compact topological groups, proves
its coincidence with the finite multiple relative commutativity degree `Group.multRelCommProb` on
finite discrete groups, defines continuous relative $n$-isoclinism
`PaperLib.Group.ContinuousRelNIsoclinism`, and establishes invariance of
`PaperLib.Group.haarRelNilpotencyDegree` under continuous relative $n$-isoclinism, central-factor
absorption, and continuous group isomorphisms.

## Main definitions

- `PaperLib.Group.haarRelNilpotencyDegree`: for a compact topological group `G`, a closed subgroup
  `H : Subgroup G`, and `n : ℕ`, the normalized product Haar measure of the commuting locus
  `{(f, g) : (Fin n → H) × G | iteratedElemCommutator n (fun i ↦ (f i : G)) g = 1}` computed
  with respect to `TauCeti.haarProb`.
- `PaperLib.Group.ContinuousRelNIsoclinism` and `PaperLib.Group.IsContinuousRelNIsoclinic`: a
  relative $n$-isoclinism between subgroup pairs `(H₁, G₁)` and `(H₂, G₂)` whose quotient
  isomorphism `G₁ ⧸ Z_n(G₁) ≃* G₂ ⧸ Z_n(G₂)` is a topological isomorphism.

## Main results

- `PaperLib.Subgroup.isClosed_upperCentralSeries` and
  `PaperLib.Subgroup.isClosed_subgroupOf_upperCentralSeries`: closedness of the $n$-th upper
  central series subgroup and its restriction to any subgroup in a Hausdorff topological group.
- `PaperLib.Subgroup.upperCentralSeries_eq_subgroupOf_of_sup_eq_top`: equality
  `Z_n(H) = Z_n(G).subgroupOf H` whenever `H ⊔ Z_n(G) = ⊤`.
- `PaperLib.Group.haarProb_unique`, `PaperLib.Group.map_haarProb_eq_of_surjective`, and
  `PaperLib.Group.measurePreserving_haarProb_of_surjective`: uniqueness and pushforward invariance
  of `TauCeti.haarProb` under continuous surjective group homomorphisms between compact topological
  groups.
- `PaperLib.Group.haarRelNilpotencyDegree_le_one`,
  `PaperLib.Group.haarRelNilpotencyDegree_eq_one_of_iteratedCommutator_eq_bot`, and
  `PaperLib.Group.haarRelNilpotencyDegree_eq_multRelCommProb_of_finite`: basic bounds and
  coincidence with `Group.multRelCommProb` on finite discrete groups.
- `PaperLib.Group.haarRelNilpotencyDegree_eq_of_isContinuousRelNIsoclinic`: invariance of the Haar
  relative $n$-th nilpotency degree under continuous relative $n$-isoclinism for compact
  Hausdorff second-countable groups.
- `PaperLib.Group.haarRelNilpotencyDegree_eq_of_sup_upperCentralSeries_eq_top`: invariance under
  passing to `H` or `⊤` when `H ⊔ Z_n(G) = ⊤`.
- `PaperLib.Group.haarRelNilpotencyDegree_map_continuousMulEquiv`: invariance under continuous group
  isomorphisms and automorphisms.
- `PaperLib.Circle.haarRelNilpotencyDegree_eq_one` and
  `PaperLib.DihedralGroup.haarRelNilpotencyDegree_three`: concrete evaluations on the compact
  circle group and the finite dihedral group $D_3$.

## References

- T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer, 1985,
  DOI: `10.1007/978-3-662-12918-0`.
- A. Erfanian, R. Rezaei, and P. Lescot, *On the relative commutativity degree of a subgroup of a
  finite group*, Comm. Algebra **35** (2007), 4183–4197, DOI: `10.1080/00927870701545044`.
- W. H. Gustafson, *What is the probability that two group elements commute?*, Amer. Math.
  Monthly **80** (1973), 1031–1034, DOI: `10.1080/00029890.1973.11993437`.
- P. Hall, *The classification of prime-power groups*, J. Reine Angew. Math. **182** (1940),
  130–141, DOI: `10.1515/crll.1940.182.130`.
- L. Ribes and P. Zalesskii, *Profinite Groups*, Springer, 2010,
  DOI: `10.1007/978-3-642-01642-4`, ISBN: `978-3-642-01641-7`.

All proofs use only standard Lean axioms.
-/

public section

open scoped commutatorElement ENNReal
open MeasureTheory Set

universe u v w

namespace PaperLib

/-! ### Closedness and Central-Factor Properties of the Upper Central Series -/

private lemma map_mk'_upperCentralSeries (G : Type u) [_root_.Group G] (n : ℕ) :
    (_root_.Subgroup.upperCentralSeries G n).map
        (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨z, hz, rfl⟩
  exact (QuotientGroup.eq_one_iff z).mpr hz

private lemma map_mk'_upperCentralSeries_eq_top {G : Type u} [_root_.Group G]
    {H : _root_.Subgroup G} {n : ℕ} (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    H.map (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) = ⊤ := by
  have htop :
      (⊤ : _root_.Subgroup G).map
          (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) = ⊤ := by
    rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr QuotientGroup.mk_surjective]
  rw [← htop, ← hH, _root_.Subgroup.map_sup, map_mk'_upperCentralSeries G n, sup_bot_eq]

namespace Subgroup

/-- In a Hausdorff topological group, every term `Subgroup.upperCentralSeries G n` of the upper
central series is closed. -/
theorem isClosed_upperCentralSeries {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    ∀ n : ℕ, IsClosed (_root_.Subgroup.upperCentralSeries G n : Set G)
  | 0 => by
      simp [_root_.Subgroup.upperCentralSeries_zero]
  | n + 1 => by
      have hEq :
          (_root_.Subgroup.upperCentralSeries G (n + 1) : Set G) =
            ⋂ g : G, (fun x : G ↦ ⁅x, g⁆) ⁻¹'
              (_root_.Subgroup.upperCentralSeries G n : Set G) := by
        ext x
        simp [_root_.Subgroup.mem_upperCentralSeries_succ_iff]
      rw [hEq]
      refine isClosed_iInter fun g ↦ (isClosed_upperCentralSeries n).preimage ?_
      have hcomm : (fun x : G ↦ ⁅x, g⁆) = fun x : G ↦ x * g * x⁻¹ * g⁻¹ := by
        funext x
        simp [commutatorElement_def]
      rw [hcomm]
      fun_prop

/-- In a Hausdorff topological group, `(Subgroup.upperCentralSeries G n).subgroupOf H` is a
closed subgroup of `H`. -/
theorem isClosed_subgroupOf_upperCentralSeries {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : _root_.Subgroup G) (n : ℕ) :
    IsClosed (((_root_.Subgroup.upperCentralSeries G n).subgroupOf H : _root_.Subgroup H) :
      Set H) := by
  change IsClosed (((↑) : H → G) ⁻¹' (_root_.Subgroup.upperCentralSeries G n : Set G))
  exact (isClosed_upperCentralSeries n).preimage continuous_subtype_val

/-- If `H ⊔ Z_n(G) = ⊤`, then the $n$-th upper central series of `H` coincides with
`(Z_n(G)).subgroupOf H`. -/
theorem upperCentralSeries_eq_subgroupOf_of_sup_eq_top {G : Type u} [_root_.Group G]
    {H : _root_.Subgroup G} {n : ℕ} (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    _root_.Subgroup.upperCentralSeries H n =
      (_root_.Subgroup.upperCentralSeries G n).subgroupOf H := by
  refine le_antisymm ?_ (_root_.Subgroup.inf_upperCentralSeries_le_upperCentralSeries H n)
  intro x hx
  rw [_root_.Subgroup.mem_subgroupOf, _root_.Subgroup.mem_upperCentralSeries_iff_leftIteratedComm]
  rw [_root_.Subgroup.mem_upperCentralSeries_iff_leftIteratedComm] at hx
  intro f
  have hmap := map_mk'_upperCentralSeries_eq_top hH
  have hex : ∀ i : Fin n, ∃ h : H,
      (f i : G ⧸ _root_.Subgroup.upperCentralSeries G n) =
        ((h : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) := fun i ↦ by
    have hmem : (f i : G ⧸ _root_.Subgroup.upperCentralSeries G n) ∈
        H.map (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) := by
      rw [hmap]
      trivial
    rcases _root_.Subgroup.mem_map.mp hmem with ⟨y, hy, hyq⟩
    exact ⟨⟨y, hy⟩, hyq.symm⟩
  choose h hh using hex
  have hcongr :
      _root_.Group.leftIteratedComm n (Fin.cons (x : G) f) =
        _root_.Group.leftIteratedComm n (Fin.cons (x : G) (fun i ↦ (h i : G))) := by
    apply _root_.Group.leftIteratedComm_congr_upperCentralSeries n
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa using hh j
  rw [hcongr]
  have hcoe :
      _root_.Group.leftIteratedComm n (Fin.cons (x : G) (fun i ↦ (h i : G))) =
        H.subtype (_root_.Group.leftIteratedComm n (Fin.cons x h)) := by
    have hmap' := MonoidHom.map_leftIteratedComm H.subtype n (Fin.cons x h)
    refine Eq.trans ?_ hmap'.symm
    congr 1
    ext i
    cases i using Fin.cases <;> simp
  rw [hcoe, hx h, map_one]

end Subgroup

/-! ### Pushforward of Normalized Haar Probability Measure -/

namespace Group

/-- Uniqueness of normalized Haar probability measure on a compact topological group: any Haar
probability measure coincides with `TauCeti.haarProb G`. -/
theorem haarProb_unique {G : Type u} [_root_.Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ = TauCeti.haarProb G :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (TauCeti.haarProb G)

/-- A continuous surjective group homomorphism between compact topological groups pushes forward
`TauCeti.haarProb G₁` to `TauCeti.haarProb G₂`. -/
theorem map_haarProb_eq_of_surjective {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (f : G₁ →* G₂) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    Measure.map f (TauCeti.haarProb G₁) = TauCeti.haarProb G₂ := by
  have _ : (Measure.map f (TauCeti.haarProb G₁)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure (TauCeti.haarProb G₁) f hf_cont hf_surj
  have _ : IsProbabilityMeasure (Measure.map f (TauCeti.haarProb G₁)) :=
    ⟨by rw [Measure.map_apply hf_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact haarProb_unique

/-- Measure-preserving form of `PaperLib.Group.map_haarProb_eq_of_surjective`. -/
theorem measurePreserving_haarProb_of_surjective {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (f : G₁ →* G₂) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    MeasurePreserving f (TauCeti.haarProb G₁) (TauCeti.haarProb G₂) :=
  ⟨hf_cont.measurable, map_haarProb_eq_of_surjective f hf_cont hf_surj⟩

/-! ### Haar Relative $n$-th Nilpotency Degree -/

/-- The Haar-measure relative $n$-th nilpotency degree of a closed subgroup `H` in a compact
topological group `G`: the normalized product Haar probability that an $(n + 1)$-tuple
`(f, g) : (Fin n → H) × G` satisfies `[f 0, ..., f (n - 1), g] = 1`. -/
noncomputable def haarRelNilpotencyDegree {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) (hH : IsClosed (H : Set G)) : ℝ≥0∞ :=
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G))
    {p : (Fin n → H) × G |
      _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1}

/-- Definitional unfolding of `PaperLib.Group.haarRelNilpotencyDegree` given `[CompactSpace H]`. -/
theorem haarRelNilpotencyDegree_def {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) (hH : IsClosed (H : Set G)) [CompactSpace H] :
    haarRelNilpotencyDegree n H hH =
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G))
        {p : (Fin n → H) × G |
          _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1} := by
  rfl

/-- The Haar relative $n$-th nilpotency degree is always at most `1`. -/
theorem haarRelNilpotencyDegree_le_one {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) (hH : IsClosed (H : Set G)) :
    haarRelNilpotencyDegree n H hH ≤ 1 := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  rw [haarRelNilpotencyDegree_def]
  exact prob_le_one

/-- If the relative $n$-fold commutator subgroup `[H, ..., H, ⊤]` is trivial, then the Haar
relative $n$-th nilpotency degree equals `1`. -/
theorem haarRelNilpotencyDegree_eq_one_of_iteratedCommutator_eq_bot {G : Type u} [_root_.Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (n : ℕ) (H : _root_.Subgroup G) (hH : IsClosed (H : Set G))
    (hbot : _root_.Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : _root_.Subgroup G) = ⊥) :
    haarRelNilpotencyDegree n H hH = 1 := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  rw [haarRelNilpotencyDegree_def]
  have huniv :
      {p : (Fin n → H) × G |
          _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1} =
        Set.univ := by
    ext ⟨f, g⟩
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have hmem :
        _root_.Group.iteratedElemCommutator n (fun i ↦ (f i : G)) g ∈
          _root_.Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : _root_.Subgroup G) :=
      _root_.Group.iteratedElemCommutator_mem_iteratedCommutator
        (fun i ↦ (f i).2) (_root_.Subgroup.mem_top g)
    rw [hbot, _root_.Subgroup.mem_bot] at hmem
    exact hmem
  rw [huniv, measure_univ]

/-- Product of `Measure.count` over `Fin n` on a finite measurable space is `Measure.count`. -/
private lemma measure_pi_count {α : Type u} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ (Measure.count : Measure α)) = Measure.count := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ (Measure.count : Measure α))
    (μ' := (Measure.count : Measure (Fin n → α))) fun s _ ↦ ?_
  rw [Measure.count_apply_finite _ (Set.toFinite _)]
  have hprod :
      ∏ i : Fin n, (Measure.count : Measure α) (s i) =
        ∏ i : Fin n, ((Set.toFinite (s i)).toFinset.card : ℝ≥0∞) :=
    Finset.prod_congr rfl fun i _ ↦ Measure.count_apply_finite (s i) (Set.toFinite _)
  rw [hprod, ← Nat.cast_prod]
  congr 1
  have heq : (Set.toFinite (Set.univ.pi s)).toFinset =
      Fintype.piFinset fun i ↦ (Set.toFinite (s i)).toFinset := by
    ext f
    simp
  rw [heq, Fintype.card_piFinset]

/-- Product of `Measure.count` on two finite measurable spaces is `Measure.count`. -/
private lemma measure_prod_count {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β] :
    (Measure.count : Measure α).prod (Measure.count : Measure β) = Measure.count := by
  classical
  refine Measure.prod_eq (μ := (Measure.count : Measure α)) (ν := (Measure.count : Measure β))
    (μν := (Measure.count : Measure (α × β))) fun s t _ _ ↦ ?_
  rw [Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite s),
    Measure.count_apply_finite _ (Set.toFinite t), ← Nat.cast_mul]
  congr 1
  have heq : (Set.toFinite (s ×ˢ t)).toFinset =
      (Set.toFinite s).toFinset ×ˢ (Set.toFinite t).toFinset := by
    ext ⟨a, b⟩
    simp
  rw [heq, Finset.card_product]

/-- On a finite discrete topological group, `PaperLib.Group.haarRelNilpotencyDegree n H`
coincides with the multiple relative commutativity degree `Group.multRelCommProb n H ⊤`. -/
theorem haarRelNilpotencyDegree_eq_multRelCommProb_of_finite {G : Type u} [_root_.Group G]
    [Finite G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) :
    haarRelNilpotencyDegree n H (isClosed_discrete _) =
      ENNReal.ofReal (_root_.Group.multRelCommProb n H (⊤ : _root_.Subgroup G) : ℝ) := by
  classical
  -- Step 1: Express product normalized Haar probability in terms of `Measure.count`.
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype H := Fintype.ofFinite H
  have hH : TauCeti.haarProb H = (Nat.card H : ℝ≥0∞)⁻¹ • Measure.count :=
    TauCeti.haarProb_eq_smul_count H
  have hG : TauCeti.haarProb G = (Nat.card G : ℝ≥0∞)⁻¹ • Measure.count :=
    TauCeti.haarProb_eq_smul_count G
  have hpi :
      Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb H) =
        ((Nat.card H : ℝ≥0∞)⁻¹ ^ n) • (Measure.count : Measure (Fin n → H)) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul, ← measure_pi_count n, Measure.pi_pi]
    have hprod :
        ∏ i : Fin n, TauCeti.haarProb H (s i) =
          ∏ i : Fin n, ((Nat.card H : ℝ≥0∞)⁻¹ * Measure.count (s i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hH, smul_apply, smul_eq_mul]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod :
      (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G) =
        (((Nat.card H : ℝ≥0∞)⁻¹ ^ n) * (Nat.card G : ℝ≥0∞)⁻¹) •
          (Measure.count : Measure ((Fin n → H) × G)) := by
    rw [hpi, hG, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      measure_prod_count, mul_comm]
  -- Step 2: Match the commuting locus cardinality against `multRelCommProb`.
  rw [haarRelNilpotencyDegree_def, hprod, smul_apply, smul_eq_mul]
  let S : Set ((Fin n → H) × G) :=
    {p : (Fin n → H) × G |
      _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1}
  have hcount : Measure.count S = (Nat.card {p : (Fin n → H) × G // p ∈ S} : ℝ≥0∞) := by
    rw [Measure.count_apply_finite S (Set.toFinite S), Nat.card_eq_fintype_card,
      ← Set.toFinset_card]
    congr 1
    exact congrArg Finset.card (by ext p; simp [S])
  change (((Nat.card H : ℝ≥0∞)⁻¹ ^ n) * (Nat.card G : ℝ≥0∞)⁻¹) * Measure.count S = _
  rw [hcount]
  have hcardS :
      Nat.card {p : (Fin n → H) × G // p ∈ S} =
        Nat.card {p : (Fin n → H) × (⊤ : _root_.Subgroup G) //
          _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨⟨f, g⟩, hg⟩ ↦ ⟨⟨f, ⟨g, _root_.Subgroup.mem_top g⟩⟩, hg⟩
        invFun := fun ⟨⟨f, g⟩, hg⟩ ↦ ⟨⟨f, (g : G)⟩, hg⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl }
  have hcardTop : Nat.card (⊤ : _root_.Subgroup G) = Nat.card G :=
    Nat.card_congr _root_.Subgroup.topEquiv.toEquiv
  rw [hcardS, _root_.Group.multRelCommProb_def, hcardTop]
  have hposH : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hposG : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hdenPos : (0 : ℝ) < (Nat.card H : ℝ) ^ n * (Nat.card G : ℝ) :=
    mul_pos (pow_pos hposH n) hposG
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_natCast, ENNReal.ofReal_div_of_pos hdenPos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (pow_nonneg hposH.le n), ENNReal.ofReal_pow hposH.le,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (ENNReal.pow_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') n))
      (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
    ENNReal.inv_pow]

/-! ### Continuous Relative $n$-Isoclinism -/

/-- A continuous relative $n$-isoclinism between subgroup pairs `(H₁, G₁)` and `(H₂, G₂)` in
topological groups: a `Group.RelNIsoclinism n H₁ H₂` whose induced upper-central quotient
isomorphism `G₁ ⧸ Z_n(G₁) ≃* G₂ ⧸ Z_n(G₂)` is a homeomorphism. -/
@[ext]
structure ContinuousRelNIsoclinism (n : ℕ) {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (H₁ : _root_.Subgroup G₁) (H₂ : _root_.Subgroup G₂)
    extends _root_.Group.RelNIsoclinism n H₁ H₂ where
  /-- Continuity of the upper-central quotient isomorphism. -/
  continuous_quotUpperEquiv : Continuous toRelNIsoclinism.quotUpperEquiv
  /-- Continuity of the inverse upper-central quotient isomorphism. -/
  continuous_quotUpperEquiv_symm : Continuous toRelNIsoclinism.quotUpperEquiv.symm

/-- Two subgroup pairs `(H₁, G₁)` and `(H₂, G₂)` in topological groups are continuously
relatively $n$-isoclinic if there exists a `PaperLib.Group.ContinuousRelNIsoclinism n H₁ H₂`. -/
def IsContinuousRelNIsoclinic (n : ℕ) {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (H₁ : _root_.Subgroup G₁) (H₂ : _root_.Subgroup G₂) : Prop :=
  Nonempty (ContinuousRelNIsoclinism n H₁ H₂)

/-- Definitional unfolding of `PaperLib.Group.IsContinuousRelNIsoclinic`. -/
theorem isContinuousRelNIsoclinic_def (n : ℕ) {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (H₁ : _root_.Subgroup G₁) (H₂ : _root_.Subgroup G₂) :
    IsContinuousRelNIsoclinic n H₁ H₂ = Nonempty (ContinuousRelNIsoclinism n H₁ H₂) := by
  rfl

/-- Characterization of `PaperLib.Group.IsContinuousRelNIsoclinic` as nonemptiness of
`PaperLib.Group.ContinuousRelNIsoclinism`. -/
theorem isContinuousRelNIsoclinic_iff (n : ℕ) {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (H₁ : _root_.Subgroup G₁) (H₂ : _root_.Subgroup G₂) :
    IsContinuousRelNIsoclinic n H₁ H₂ ↔ Nonempty (ContinuousRelNIsoclinism n H₁ H₂) := by
  rfl

namespace ContinuousRelNIsoclinism

variable {n : ℕ} {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
  [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [_root_.Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
  {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂} {H₃ : _root_.Subgroup G₃}

/-- The topological group isomorphism `G₁ ⧸ Z_n(G₁) ≃ₜ* G₂ ⧸ Z_n(G₂)` carried by a continuous
relative $n$-isoclinism. -/
def quotUpperContinuousEquiv (e : ContinuousRelNIsoclinism n H₁ H₂) :
    G₁ ⧸ _root_.Subgroup.upperCentralSeries G₁ n ≃ₜ*
      G₂ ⧸ _root_.Subgroup.upperCentralSeries G₂ n where
  toMulEquiv := e.quotUpperEquiv
  continuous_toFun := e.continuous_quotUpperEquiv
  continuous_invFun := e.continuous_quotUpperEquiv_symm

/-- Evaluation of `quotUpperContinuousEquiv`. -/
@[simp]
theorem quotUpperContinuousEquiv_apply (e : ContinuousRelNIsoclinism n H₁ H₂)
    (x : G₁ ⧸ _root_.Subgroup.upperCentralSeries G₁ n) :
    e.quotUpperContinuousEquiv x = e.quotUpperEquiv x := by
  rfl

/-- Evaluation of `quotUpperContinuousEquiv.symm`. -/
@[simp]
theorem quotUpperContinuousEquiv_symm_apply (e : ContinuousRelNIsoclinism n H₁ H₂)
    (y : G₂ ⧸ _root_.Subgroup.upperCentralSeries G₂ n) :
    e.quotUpperContinuousEquiv.symm y = e.quotUpperEquiv.symm y := by
  rfl

/-- On compact Hausdorff groups, continuity of `e.quotUpperEquiv` automatically implies
continuity of its inverse, upgrading `RelNIsoclinism` to `ContinuousRelNIsoclinism`. -/
def ofCompact [CompactSpace G₁] [T2Space G₂] (e : _root_.Group.RelNIsoclinism n H₁ H₂)
    (hcont : Continuous e.quotUpperEquiv) : ContinuousRelNIsoclinism n H₁ H₂ where
  toRelNIsoclinism := e
  continuous_quotUpperEquiv := hcont
  continuous_quotUpperEquiv_symm := by
    have _ : IsClosed (_root_.Subgroup.upperCentralSeries G₂ n : Set G₂) :=
      PaperLib.Subgroup.isClosed_upperCentralSeries n
    exact (hcont.homeoOfEquivCompactToT2 (f := e.quotUpperEquiv.toEquiv)).continuous_invFun

/-- Underlying `RelNIsoclinism` of `ContinuousRelNIsoclinism.ofCompact`. -/
@[simp]
theorem toRelNIsoclinism_ofCompact [CompactSpace G₁] [T2Space G₂]
    (e : _root_.Group.RelNIsoclinism n H₁ H₂) (hcont : Continuous e.quotUpperEquiv) :
    (ofCompact e hcont).toRelNIsoclinism = e := by
  rfl

/-- Reflexivity of continuous relative $n$-isoclinism. -/
def refl (n : ℕ) (H : _root_.Subgroup G₁) : ContinuousRelNIsoclinism n H H where
  toRelNIsoclinism := _root_.Group.RelNIsoclinism.refl n H
  continuous_quotUpperEquiv := by
    rw [_root_.Group.RelNIsoclinism.refl_quotUpperEquiv]
    exact continuous_id
  continuous_quotUpperEquiv_symm := by
    rw [_root_.Group.RelNIsoclinism.refl_quotUpperEquiv]
    exact continuous_id

/-- Underlying `RelNIsoclinism` of `ContinuousRelNIsoclinism.refl`. -/
@[simp]
theorem toRelNIsoclinism_refl (n : ℕ) (H : _root_.Subgroup G₁) :
    (refl n H).toRelNIsoclinism = _root_.Group.RelNIsoclinism.refl n H := by
  rfl

/-- Symmetry of continuous relative $n$-isoclinism. -/
def symm (e : ContinuousRelNIsoclinism n H₁ H₂) : ContinuousRelNIsoclinism n H₂ H₁ where
  toRelNIsoclinism := e.toRelNIsoclinism.symm
  continuous_quotUpperEquiv := by
    rw [_root_.Group.RelNIsoclinism.symm_quotUpperEquiv]
    exact e.continuous_quotUpperEquiv_symm
  continuous_quotUpperEquiv_symm := by
    rw [_root_.Group.RelNIsoclinism.symm_quotUpperEquiv]
    exact e.continuous_quotUpperEquiv

/-- Underlying `RelNIsoclinism` of `ContinuousRelNIsoclinism.symm`. -/
@[simp]
theorem toRelNIsoclinism_symm (e : ContinuousRelNIsoclinism n H₁ H₂) :
    e.symm.toRelNIsoclinism = _root_.Group.RelNIsoclinism.symm e.toRelNIsoclinism := by
  rfl

/-- Transitivity of continuous relative $n$-isoclinism. -/
def trans (e₁ : ContinuousRelNIsoclinism n H₁ H₂) (e₂ : ContinuousRelNIsoclinism n H₂ H₃) :
    ContinuousRelNIsoclinism n H₁ H₃ where
  toRelNIsoclinism := e₁.toRelNIsoclinism.trans e₂.toRelNIsoclinism
  continuous_quotUpperEquiv := by
    rw [_root_.Group.RelNIsoclinism.trans_quotUpperEquiv]
    exact e₂.continuous_quotUpperEquiv.comp e₁.continuous_quotUpperEquiv
  continuous_quotUpperEquiv_symm := by
    rw [_root_.Group.RelNIsoclinism.trans_quotUpperEquiv]
    exact e₁.continuous_quotUpperEquiv_symm.comp e₂.continuous_quotUpperEquiv_symm

/-- Underlying `RelNIsoclinism` of `ContinuousRelNIsoclinism.trans`. -/
@[simp]
theorem toRelNIsoclinism_trans (e₁ : ContinuousRelNIsoclinism n H₁ H₂)
    (e₂ : ContinuousRelNIsoclinism n H₂ H₃) :
    (e₁.trans e₂).toRelNIsoclinism =
      _root_.Group.RelNIsoclinism.trans e₁.toRelNIsoclinism e₂.toRelNIsoclinism := by
  rfl

/-- Every continuous group isomorphism mapping `H₁` onto `H₂` induces a continuous relative
$n$-isoclinism. -/
def ofContinuousMulEquiv (n : ℕ) (e : G₁ ≃ₜ* G₂)
    {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (hH : H₁.map (e.toMulEquiv : G₁ →* G₂) = H₂) : ContinuousRelNIsoclinism n H₁ H₂ where
  quotUpperEquiv :=
    QuotientGroup.congr (_root_.Subgroup.upperCentralSeries G₁ n)
      (_root_.Subgroup.upperCentralSeries G₂ n) e.toMulEquiv
      (_root_.Subgroup.map_upperCentralSeries_mulEquiv e.toMulEquiv n)
  map_subgroup := by
    ext q
    simp only [_root_.Subgroup.mem_map, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨e h, hH ▸ _root_.Subgroup.mem_map_of_mem _ hh, rfl⟩
    · rintro ⟨h₂, hh₂, rfl⟩
      rw [← hH, _root_.Subgroup.mem_map] at hh₂
      rcases hh₂ with ⟨h₁, hh₁, rfl⟩
      exact ⟨(h₁ : G₁ ⧸ _root_.Subgroup.upperCentralSeries G₁ n), ⟨h₁, hh₁, rfl⟩, rfl⟩
  relCommEquiv :=
    (e.toMulEquiv.subgroupMap
      (_root_.Subgroup.iteratedCommutator n (fun _ ↦ H₁) (⊤ : _root_.Subgroup G₁))).trans
      (MulEquiv.subgroupCongr (by
        rw [_root_.Subgroup.map_iteratedCommutator, ← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top.mpr e.surjective]
        simp only [hH]))
  comm_diag f g₁ k g₂ hf hg := by
    change e (_root_.Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g₁) = _
    rw [MonoidHom.map_iteratedElemCommutator]
    exact _root_.Group.iteratedElemCommutator_congr_upperCentralSeries n hf hg
  continuous_quotUpperEquiv := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact QuotientGroup.continuous_mk.comp e.continuous
  continuous_quotUpperEquiv_symm := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact QuotientGroup.continuous_mk.comp e.continuous_invFun

/-- Action of `(ofContinuousMulEquiv n e hH).quotUpperEquiv` on coset representatives. -/
@[simp]
theorem quotUpperEquiv_ofContinuousMulEquiv_mk (n : ℕ) (e : G₁ ≃ₜ* G₂)
    {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (hH : H₁.map (e.toMulEquiv : G₁ →* G₂) = H₂) (x : G₁) :
    (ofContinuousMulEquiv n e hH).quotUpperEquiv
        (x : G₁ ⧸ _root_.Subgroup.upperCentralSeries G₁ n) =
      ((e x : G₂) : G₂ ⧸ _root_.Subgroup.upperCentralSeries G₂ n) := by
  rfl

/-- Adding `Z_n(G)` to `H` does not change `[H, ..., H, ⊤]`. -/
private lemma iteratedCommutator_sup_upperCentralSeries_eq {G : Type u} [_root_.Group G] (n : ℕ)
    (H : _root_.Subgroup G) :
    _root_.Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : _root_.Subgroup G) =
      _root_.Subgroup.iteratedCommutator n
        (fun _ ↦ H ⊔ _root_.Subgroup.upperCentralSeries G n) (⊤ : _root_.Subgroup G) := by
  rw [_root_.Subgroup.iteratedCommutator_const_top_eq_closure,
    _root_.Subgroup.iteratedCommutator_const_top_eq_closure]
  apply le_antisymm
  · refine _root_.Subgroup.closure_mono ?_
    rintro _ ⟨f, g, rfl⟩
    exact ⟨fun i ↦ ⟨(f i : G), _root_.Subgroup.mem_sup_left (f i).2⟩, g, rfl⟩
  · rw [_root_.Subgroup.closure_le]
    rintro _ ⟨f, g, rfl⟩
    have hmap :
        (H ⊔ _root_.Subgroup.upperCentralSeries G n).map
            (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) =
          H.map (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) := by
      rw [_root_.Subgroup.map_sup, map_mk'_upperCentralSeries G n, sup_bot_eq]
    have hex : ∀ i, ∃ h : H,
        ((f i : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) =
          ((h : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) := fun i ↦ by
      have hmem : ((f i : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) ∈
          H.map (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) := by
        rw [← hmap]
        exact _root_.Subgroup.mem_map_of_mem _ (f i).2
      rcases _root_.Subgroup.mem_map.mp hmem with ⟨x, hx, hxq⟩
      exact ⟨⟨x, hx⟩, hxq.symm⟩
    choose h hh using hex
    rw [_root_.Group.iteratedElemCommutator_congr_upperCentralSeries n hh rfl]
    exact _root_.Subgroup.subset_closure ⟨h, g, rfl⟩

/-- Every subgroup pair `(H, G₁)` is canonically continuously relatively $n$-isoclinic to
`(H ⊔ Z_n(G₁), G₁)`. -/
def supUpperCentralSeriesLeft (n : ℕ) (H : _root_.Subgroup G₁) :
    ContinuousRelNIsoclinism n H (H ⊔ _root_.Subgroup.upperCentralSeries G₁ n) where
  quotUpperEquiv := MulEquiv.refl _
  map_subgroup := by
    have hid : (MulEquiv.refl (G₁ ⧸ _root_.Subgroup.upperCentralSeries G₁ n)).toMonoidHom =
        MonoidHom.id _ := rfl
    rw [hid, _root_.Subgroup.map_id, _root_.Subgroup.map_sup,
      map_mk'_upperCentralSeries G₁ n, sup_bot_eq]
  relCommEquiv := MulEquiv.subgroupCongr (iteratedCommutator_sup_upperCentralSeries_eq n H)
  comm_diag _ _ _ _ hf hg := _root_.Group.iteratedElemCommutator_congr_upperCentralSeries n hf hg
  continuous_quotUpperEquiv := continuous_id
  continuous_quotUpperEquiv_symm := continuous_id

/-- The quotient isomorphism of `supUpperCentralSeriesLeft` is the identity equivalence. -/
@[simp]
theorem quotUpperEquiv_supUpperCentralSeriesLeft (n : ℕ) (H : _root_.Subgroup G₁) :
    (supUpperCentralSeriesLeft n H).quotUpperEquiv = MulEquiv.refl _ := by
  rfl

/-- Under `H ⊔ Z_n(G) = ⊤`, the $n$-fold relative commutator subgroup `[H, ..., H, ⊤]` coincides
with `[H, ..., H, H]`. -/
private lemma iteratedCommutator_const_self_eq_top_of_sup_eq_top {G : Type u} [_root_.Group G]
    (n : ℕ) {H : _root_.Subgroup G} (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    _root_.Subgroup.iteratedCommutator n (fun _ ↦ H) H =
      _root_.Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : _root_.Subgroup G) := by
  have hmap := map_mk'_upperCentralSeries_eq_top hH
  apply le_antisymm
  · cases n with
    | zero => exact le_top
    | succ m => exact _root_.Subgroup.commutator_mono le_rfl le_top
  · rw [_root_.Subgroup.iteratedCommutator_const_top_eq_closure, _root_.Subgroup.closure_le]
    rintro _ ⟨f, g, rfl⟩
    have hmem : (g : G ⧸ _root_.Subgroup.upperCentralSeries G n) ∈
        H.map (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries G n)) := by
      rw [hmap]
      trivial
    rcases _root_.Subgroup.mem_map.mp hmem with ⟨k, hk, hkq⟩
    rw [_root_.Group.iteratedElemCommutator_congr_upperCentralSeries n (fun _ ↦ rfl) hkq.symm]
    exact _root_.Group.iteratedElemCommutator_mem_iteratedCommutator (fun i ↦ (f i).2) hk

/-- When `H` is a compact subgroup of a Hausdorff topological group `G` satisfying
`H ⊔ Z_n(G) = ⊤`, the pair `(⊤, H)` is continuously relatively $n$-isoclinic to `(H, G)`. -/
noncomputable def ofSupUpperCentralSeriesEqTop {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (n : ℕ) (H : _root_.Subgroup G) [CompactSpace H]
    (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    ContinuousRelNIsoclinism n (⊤ : _root_.Subgroup H) H := by
  have hZ :
      _root_.Subgroup.upperCentralSeries H n =
        (_root_.Subgroup.upperCentralSeries G n).subgroupOf H :=
    PaperLib.Subgroup.upperCentralSeries_eq_subgroupOf_of_sup_eq_top hH
  have hmap := map_mk'_upperCentralSeries_eq_top hH
  let qEquiv :
      H ⧸ _root_.Subgroup.upperCentralSeries H n ≃*
        G ⧸ _root_.Subgroup.upperCentralSeries G n :=
    (((QuotientGroup.quotientMulEquivOfEq hZ).trans
      (QuotientGroup.subgroupQuotUpperEquivMap n H)).trans
      (MulEquiv.subgroupCongr hmap)).trans
      _root_.Subgroup.topEquiv
  have hqEquiv_mk : ∀ x : H,
      qEquiv (x : H ⧸ _root_.Subgroup.upperCentralSeries H n) =
        ((x : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) := fun x ↦ by
    change (QuotientGroup.subgroupQuotUpperEquivMap n H
      (x : H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H) :
        G ⧸ _root_.Subgroup.upperCentralSeries G n) = _
    rw [QuotientGroup.coe_subgroupQuotUpperEquivMap, QuotientGroup.subgroupQuotUpperToQuot_mk]
  have hqCont : Continuous qEquiv := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    have hcomp : qEquiv ∘ ((↑) : H → H ⧸ _root_.Subgroup.upperCentralSeries H n) =
        fun x : H ↦ ((x : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) := by
      funext x
      exact hqEquiv_mk x
    rw [hcomp]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hcommEq :
      (_root_.Subgroup.iteratedCommutator n
          (fun _ ↦ (⊤ : _root_.Subgroup H)) (⊤ : _root_.Subgroup H)).map H.subtype =
        _root_.Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : _root_.Subgroup G) := by
    rw [_root_.Subgroup.map_iteratedCommutator, ← MonoidHom.range_eq_map,
      _root_.Subgroup.range_subtype]
    exact iteratedCommutator_const_self_eq_top_of_sup_eq_top n hH
  let cEquiv :
      ↥(_root_.Subgroup.iteratedCommutator n
          (fun _ ↦ (⊤ : _root_.Subgroup H)) (⊤ : _root_.Subgroup H)) ≃*
        ↥(_root_.Subgroup.iteratedCommutator n (fun _ ↦ H) (⊤ : _root_.Subgroup G)) :=
    (_root_.Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).trans
      (MulEquiv.subgroupCongr hcommEq)
  have _ : IsClosed (_root_.Subgroup.upperCentralSeries G n : Set G) :=
    PaperLib.Subgroup.isClosed_upperCentralSeries n
  exact
    { quotUpperEquiv := qEquiv
      map_subgroup := by
        have htopH :
            (⊤ : _root_.Subgroup H).map
                (QuotientGroup.mk' (_root_.Subgroup.upperCentralSeries H n)) = ⊤ := by
          rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr QuotientGroup.mk_surjective]
        rw [htopH, hmap, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr qEquiv.surjective]
      relCommEquiv := cEquiv
      comm_diag := fun f h₁ k g₂ hf hg ↦ by
        have hval :
            (cEquiv
              ⟨_root_.Group.iteratedElemCommutator n (fun i ↦ (f i : H)) h₁,
                _root_.Group.iteratedElemCommutator_mem_iteratedCommutator
                  (fun i ↦ (f i).2) (_root_.Subgroup.mem_top h₁)⟩ : G) =
              _root_.Group.iteratedElemCommutator n (fun i ↦ ((f i : H) : G)) (h₁ : G) := by
          change (H.subtype
            (_root_.Group.iteratedElemCommutator n (fun i ↦ (f i : H)) h₁) : G) = _
          exact MonoidHom.map_iteratedElemCommutator H.subtype n (fun i ↦ (f i : H)) h₁
        rw [hval]
        refine _root_.Group.iteratedElemCommutator_congr_upperCentralSeries n ?_ ?_
        · intro i
          simpa only [hqEquiv_mk] using hf i
        · simpa only [hqEquiv_mk] using hg
      continuous_quotUpperEquiv := hqCont
      continuous_quotUpperEquiv_symm :=
        (hqCont.homeoOfEquivCompactToT2 (f := qEquiv.toEquiv)).continuous_invFun }

/-- Action of `(ofSupUpperCentralSeriesEqTop n H hH).quotUpperEquiv` on coset representatives. -/
@[simp]
theorem quotUpperEquiv_ofSupUpperCentralSeriesEqTop_mk {G : Type u} [_root_.Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (n : ℕ) (H : _root_.Subgroup G)
    [CompactSpace H] (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) (x : H) :
    (ofSupUpperCentralSeriesEqTop n H hH).quotUpperEquiv
        (x : H ⧸ _root_.Subgroup.upperCentralSeries H n) =
      ((x : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) := by
  unfold ofSupUpperCentralSeriesEqTop
  dsimp only
  change (QuotientGroup.subgroupQuotUpperEquivMap n H
    (x : H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H) :
      G ⧸ _root_.Subgroup.upperCentralSeries G n) = _
  rw [QuotientGroup.coe_subgroupQuotUpperEquivMap, QuotientGroup.subgroupQuotUpperToQuot_mk]

end ContinuousRelNIsoclinism

namespace IsContinuousRelNIsoclinic

variable {n : ℕ} {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
  [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [_root_.Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
  {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂} {H₃ : _root_.Subgroup G₃}

/-- Reflexivity of `PaperLib.Group.IsContinuousRelNIsoclinic`. -/
theorem refl (n : ℕ) (H : _root_.Subgroup G₁) : IsContinuousRelNIsoclinic n H H :=
  ⟨ContinuousRelNIsoclinism.refl n H⟩

/-- Symmetry of `PaperLib.Group.IsContinuousRelNIsoclinic`. -/
theorem symm (h : IsContinuousRelNIsoclinic n H₁ H₂) : IsContinuousRelNIsoclinic n H₂ H₁ :=
  h.map ContinuousRelNIsoclinism.symm

/-- Transitivity of `PaperLib.Group.IsContinuousRelNIsoclinic`. -/
theorem trans (h₁ : IsContinuousRelNIsoclinic n H₁ H₂) (h₂ : IsContinuousRelNIsoclinic n H₂ H₃) :
    IsContinuousRelNIsoclinic n H₁ H₃ :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Continuous group isomorphisms induce continuous relative $n$-isoclinisms. -/
theorem of_continuousMulEquiv (n : ℕ) (e : G₁ ≃ₜ* G₂)
    (hH : H₁.map (e.toMulEquiv : G₁ →* G₂) = H₂) : IsContinuousRelNIsoclinic n H₁ H₂ :=
  ⟨ContinuousRelNIsoclinism.ofContinuousMulEquiv n e hH⟩

/-- Propositional form of `ContinuousRelNIsoclinism.supUpperCentralSeriesLeft`. -/
theorem sup_upperCentralSeries_left (n : ℕ) (H : _root_.Subgroup G₁) :
    IsContinuousRelNIsoclinic n H (H ⊔ _root_.Subgroup.upperCentralSeries G₁ n) :=
  ⟨ContinuousRelNIsoclinism.supUpperCentralSeriesLeft n H⟩

/-- Propositional form of `ContinuousRelNIsoclinism.ofSupUpperCentralSeriesEqTop`. -/
theorem of_sup_upperCentralSeries_eq_top {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (n : ℕ) (H : _root_.Subgroup G) [CompactSpace H]
    (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    IsContinuousRelNIsoclinic n (⊤ : _root_.Subgroup H) H :=
  ⟨ContinuousRelNIsoclinism.ofSupUpperCentralSeriesEqTop n H hH⟩

end IsContinuousRelNIsoclinic

/-! ### Compact Invariance Theorems -/

/-- Continuity of `Group.leftIteratedComm` in a topological group. -/
private lemma continuous_leftIteratedComm {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∀ n : ℕ, Continuous (_root_.Group.leftIteratedComm n : (Fin (n + 1) → G) → G)
  | 0 => continuous_apply 0
  | n + 1 => by
      have hEq :
          (_root_.Group.leftIteratedComm (n + 1) : (Fin (n + 2) → G) → G) =
            fun f ↦
              _root_.Group.leftIteratedComm n (Fin.init f) * f (Fin.last (n + 1)) *
                (_root_.Group.leftIteratedComm n (Fin.init f))⁻¹ *
                (f (Fin.last (n + 1)))⁻¹ := by
        funext f
        rw [_root_.Group.leftIteratedComm_succ, commutatorElement_def]
      rw [hEq]
      have hinit : Continuous (fun f : Fin (n + 2) → G ↦ Fin.init f) :=
        continuous_pi fun i ↦ continuous_apply i.castSucc
      have hleft :
          Continuous (fun f : Fin (n + 2) → G ↦ _root_.Group.leftIteratedComm n (Fin.init f)) :=
        (continuous_leftIteratedComm n).comp hinit
      fun_prop

/-- Continuity of `Group.iteratedElemCommutator` on `(Fin n → H) × G`. -/
private lemma continuous_iteratedElemCommutator {G : Type u} [_root_.Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) (H : _root_.Subgroup G) :
    Continuous
      (fun p : (Fin n → H) × G ↦
        _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2) := by
  cases n with
  | zero => exact continuous_snd
  | succ m =>
      have hEq :
          (fun p : (Fin (m + 1) → H) × G ↦
              _root_.Group.iteratedElemCommutator (m + 1) (fun i ↦ (p.1 i : G)) p.2) =
            fun p ↦
              _root_.Group.leftIteratedComm m (fun i ↦ (p.1 i : G)) * p.2 *
                (_root_.Group.leftIteratedComm m (fun i ↦ (p.1 i : G)))⁻¹ * p.2⁻¹ := by
        funext p
        rw [_root_.Group.iteratedElemCommutator_succ, commutatorElement_def]
      rw [hEq]
      have hcoe : Continuous (fun p : (Fin (m + 1) → H) × G ↦ fun i ↦ (p.1 i : G)) :=
        continuous_pi fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
      have hleft : Continuous (fun p : (Fin (m + 1) → H) × G ↦
          _root_.Group.leftIteratedComm m (fun i ↦ (p.1 i : G))) :=
        (continuous_leftIteratedComm m).comp hcoe
      fun_prop

/-- Continuity of `QuotientGroup.subgroupQuotUpperToQuot` on a topological group. -/
private lemma continuous_subgroupQuotUpperToQuot {G : Type u} [_root_.Group G] [TopologicalSpace G]
    (n : ℕ) (H : _root_.Subgroup G) :
    Continuous (QuotientGroup.subgroupQuotUpperToQuot n H) := by
  rw [(QuotientGroup.isQuotientMap_mk
    ((_root_.Subgroup.upperCentralSeries G n).subgroupOf H)).continuous_iff]
  have hcomp :
      QuotientGroup.subgroupQuotUpperToQuot n H ∘
          ((↑) : H → ↥H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H) =
        fun x : H ↦ ((x : G) : G ⧸ _root_.Subgroup.upperCentralSeries G n) := by
    funext x
    exact QuotientGroup.subgroupQuotUpperToQuot_mk n H x
  rw [hcomp]
  exact QuotientGroup.continuous_mk.comp continuous_subtype_val

/-- Reduction of `haarRelNilpotencyDegree` to the product Haar measure of the quotient commuting
locus `(H / (H ∩ Z_n(G)))^n × (G / Z_n(G))`, together with closedness of that locus. -/
private lemma haarRelNilpotencyDegree_eq_quotient {G : Type u} [_root_.Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) (hH : IsClosed (H : Set G))
    [MeasurableSpace (G ⧸ _root_.Subgroup.upperCentralSeries G n)]
    [BorelSpace (G ⧸ _root_.Subgroup.upperCentralSeries G n)]
    [MeasurableSpace (↥H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H)]
    [BorelSpace (↥H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H)] :
    have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    have _ : IsClosed (_root_.Subgroup.upperCentralSeries G n : Set G) :=
      PaperLib.Subgroup.isClosed_upperCentralSeries n
    have _ :
        IsClosed (((_root_.Subgroup.upperCentralSeries G n).subgroupOf H : _root_.Subgroup H) :
          Set H) :=
      PaperLib.Subgroup.isClosed_subgroupOf_upperCentralSeries H n
    haarRelNilpotencyDegree n H hH =
      ((Measure.pi fun _ : Fin n ↦
          TauCeti.haarProb (↥H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H)).prod
          (TauCeti.haarProb (G ⧸ _root_.Subgroup.upperCentralSeries G n)))
        {q | QuotientGroup.relIteratedCommMap n H q.1 q.2 = 1} ∧
      IsClosed {q : (Fin n → ↥H ⧸ (_root_.Subgroup.upperCentralSeries G n).subgroupOf H) ×
          (G ⧸ _root_.Subgroup.upperCentralSeries G n) |
        QuotientGroup.relIteratedCommMap n H q.1 q.2 = 1} := by
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let Z := _root_.Subgroup.upperCentralSeries G n
  have _ : IsClosed (Z : Set G) := PaperLib.Subgroup.isClosed_upperCentralSeries n
  have _ : IsClosed ((Z.subgroupOf H : _root_.Subgroup H) : Set H) :=
    PaperLib.Subgroup.isClosed_subgroupOf_upperCentralSeries H n
  let Q := G ⧸ Z
  let K := ↥H ⧸ Z.subgroupOf H
  let π : G →* Q := QuotientGroup.mk' Z
  let ρ : H →* K := QuotientGroup.mk' (Z.subgroupOf H)
  have hmp_π : MeasurePreserving π (TauCeti.haarProb G) (TauCeti.haarProb Q) :=
    measurePreserving_haarProb_of_surjective π QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hmp_ρ : MeasurePreserving ρ (TauCeti.haarProb H) (TauCeti.haarProb K) :=
    measurePreserving_haarProb_of_surjective ρ QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  let Φ : (Fin n → H) × G → (Fin n → K) × Q := Prod.map (fun f i ↦ ρ (f i)) π
  have hmp_Φ :
      MeasurePreserving Φ
        ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G))
        ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb K).prod (TauCeti.haarProb Q)) :=
    (MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin n ↦ hmp_ρ)).prod hmp_π
  have hΦ_cont : Continuous Φ :=
    (continuous_pi fun i ↦ QuotientGroup.continuous_mk.comp (continuous_apply i)).prodMap
      QuotientGroup.continuous_mk
  have hΦ_surj : Function.Surjective Φ :=
    Function.Surjective.prodMap
      (fun f ↦ by
        choose h hh using fun i ↦ QuotientGroup.mk_surjective (f i)
        exact ⟨h, funext hh⟩)
      QuotientGroup.mk_surjective
  let S : Set ((Fin n → H) × G) :=
    {p | _root_.Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1}
  let T : Set ((Fin n → K) × Q) :=
    {q | QuotientGroup.relIteratedCommMap n H q.1 q.2 = 1}
  have hpre : S = Φ ⁻¹' T := by
    ext ⟨f, g⟩
    simp only [S, T, Φ, mem_ofPred_eq, mem_preimage, Prod.map_apply, ← Subtype.coe_inj,
      OneMemClass.coe_one]
    exact Iff.of_eq
      (congrArg (· = (1 : G)) (QuotientGroup.coe_relIteratedCommMap_mk n H f g)).symm
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage (continuous_iteratedElemCommutator n H)
  have hT_closed : IsClosed T := by
    have himg : Φ '' S = T := by
      rw [hpre, Set.image_preimage_eq _ hΦ_surj]
    rw [← himg]
    exact (hS_closed.isCompact.image hΦ_cont).isClosed
  refine ⟨?_, hT_closed⟩
  rw [haarRelNilpotencyDegree_def]
  change ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G)) S =
    ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb K).prod (TauCeti.haarProb Q)) T
  rw [hpre, hmp_Φ.measure_preimage hT_closed.measurableSet.nullMeasurableSet]

/-- The Haar relative $n$-th nilpotency degree is invariant under continuous relative
$n$-isoclinism between closed subgroups of compact Hausdorff second-countable groups. -/
theorem haarRelNilpotencyDegree_eq_of_isContinuousRelNIsoclinic {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    {n : ℕ} {H₁ : _root_.Subgroup G₁} {H₂ : _root_.Subgroup G₂}
    (hH₁ : IsClosed (H₁ : Set G₁)) (hH₂ : IsClosed (H₂ : Set G₂))
    (h : IsContinuousRelNIsoclinic n H₁ H₂) :
    haarRelNilpotencyDegree n H₁ hH₁ = haarRelNilpotencyDegree n H₂ hH₂ := by
  rcases h with ⟨e⟩
  -- Step 1: Equip quotient groups with Borel measurable structures and push forward to quotients.
  have _ : CompactSpace H₁ := isCompact_iff_compactSpace.mp hH₁.isCompact
  have _ : CompactSpace H₂ := isCompact_iff_compactSpace.mp hH₂.isCompact
  have _ : SecondCountableTopology H₁ := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology H₂ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let Z₁ := _root_.Subgroup.upperCentralSeries G₁ n
  let Z₂ := _root_.Subgroup.upperCentralSeries G₂ n
  have _ : IsClosed (Z₁ : Set G₁) := PaperLib.Subgroup.isClosed_upperCentralSeries n
  have _ : IsClosed (Z₂ : Set G₂) := PaperLib.Subgroup.isClosed_upperCentralSeries n
  have _ : IsClosed ((Z₁.subgroupOf H₁ : _root_.Subgroup H₁) : Set H₁) :=
    PaperLib.Subgroup.isClosed_subgroupOf_upperCentralSeries H₁ n
  have _ : IsClosed ((Z₂.subgroupOf H₂ : _root_.Subgroup H₂) : Set H₂) :=
    PaperLib.Subgroup.isClosed_subgroupOf_upperCentralSeries H₂ n
  let Q₁ := G₁ ⧸ Z₁
  let Q₂ := G₂ ⧸ Z₂
  let K₁ := ↥H₁ ⧸ Z₁.subgroupOf H₁
  let K₂ := ↥H₂ ⧸ Z₂.subgroupOf H₂
  let _ : MeasurableSpace Q₁ := borel Q₁
  have _ : BorelSpace Q₁ := ⟨rfl⟩
  let _ : MeasurableSpace Q₂ := borel Q₂
  have _ : BorelSpace Q₂ := ⟨rfl⟩
  let _ : MeasurableSpace K₁ := borel K₁
  have _ : BorelSpace K₁ := ⟨rfl⟩
  let _ : MeasurableSpace K₂ := borel K₂
  have _ : BorelSpace K₂ := ⟨rfl⟩
  obtain ⟨hdeg₁, _⟩ := haarRelNilpotencyDegree_eq_quotient n H₁ hH₁
  obtain ⟨hdeg₂, hT₂_closed⟩ := haarRelNilpotencyDegree_eq_quotient n H₂ hH₂
  -- Step 2: Show the induced isomorphism `K₁ ≃* K₂` is continuous via closed embedding into `Q₂`.
  have hsubCont : Continuous e.toRelNIsoclinism.subgroupQuotEquiv := by
    have hemb : Topology.IsClosedEmbedding (QuotientGroup.subgroupQuotUpperToQuot n H₂) :=
      (continuous_subgroupQuotUpperToQuot n H₂).isClosedEmbedding
        (QuotientGroup.subgroupQuotUpperToQuot_injective n H₂)
    rw [hemb.isInducing.continuous_iff]
    have hcomp :
        QuotientGroup.subgroupQuotUpperToQuot n H₂ ∘ e.toRelNIsoclinism.subgroupQuotEquiv =
          e.quotUpperEquiv ∘ QuotientGroup.subgroupQuotUpperToQuot n H₁ := by
      funext x
      exact e.toRelNIsoclinism.subgroupQuotUpperToQuot_subgroupQuotEquiv x
    rw [hcomp]
    exact e.continuous_quotUpperEquiv.comp (continuous_subgroupQuotUpperToQuot n H₁)
  -- Step 3: Compare quotient commuting loci via measure-preserving product map `Ψ`.
  have hmp_sub :
      MeasurePreserving e.toRelNIsoclinism.subgroupQuotEquiv
        (TauCeti.haarProb K₁) (TauCeti.haarProb K₂) :=
    measurePreserving_haarProb_of_surjective e.toRelNIsoclinism.subgroupQuotEquiv.toMonoidHom
      hsubCont e.toRelNIsoclinism.subgroupQuotEquiv.surjective
  have hmp_quot :
      MeasurePreserving e.quotUpperEquiv (TauCeti.haarProb Q₁) (TauCeti.haarProb Q₂) :=
    measurePreserving_haarProb_of_surjective e.quotUpperEquiv.toMonoidHom
      e.continuous_quotUpperEquiv e.quotUpperEquiv.surjective
  let Ψ : (Fin n → K₁) × Q₁ → (Fin n → K₂) × Q₂ :=
    Prod.map (fun f i ↦ e.toRelNIsoclinism.subgroupQuotEquiv (f i)) e.quotUpperEquiv
  have hmp_Ψ :
      MeasurePreserving Ψ
        ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb K₁).prod (TauCeti.haarProb Q₁))
        ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb K₂).prod (TauCeti.haarProb Q₂)) :=
    (MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin n ↦ hmp_sub)).prod hmp_quot
  have hpreΨ :
      {q : (Fin n → K₁) × Q₁ | QuotientGroup.relIteratedCommMap n H₁ q.1 q.2 = 1} =
        Ψ ⁻¹' {q : (Fin n → K₂) × Q₂ | QuotientGroup.relIteratedCommMap n H₂ q.1 q.2 = 1} := by
    ext ⟨f, q⟩
    simp only [Ψ, mem_ofPred_eq, mem_preimage, Prod.map_apply]
    rw [← e.toRelNIsoclinism.relIteratedCommMap_comp,
      map_eq_one_iff e.relCommEquiv e.relCommEquiv.injective]
  rw [hdeg₁, hdeg₂, hpreΨ, hmp_Ψ.measure_preimage hT₂_closed.measurableSet.nullMeasurableSet]

/-- If `H` is a closed (compact) subgroup of a compact Hausdorff second-countable group `G`
satisfying `H ⊔ Z_n(G) = ⊤`, then the Haar $n$-th nilpotency degree of `H` equals the relative
degree of `H` in `G`. -/
theorem haarRelNilpotencyDegree_top_subgroup_eq_of_sup_upperCentralSeries_eq_top {G : Type u}
    [_root_.Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) [CompactSpace H]
    (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    haarRelNilpotencyDegree n (⊤ : _root_.Subgroup H) isClosed_univ =
      haarRelNilpotencyDegree n H
        (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace H)).isClosed := by
  have _ : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact haarRelNilpotencyDegree_eq_of_isContinuousRelNIsoclinic isClosed_univ _
    (IsContinuousRelNIsoclinic.of_sup_upperCentralSeries_eq_top n H hH)

/-- If `H` is a closed subgroup of a compact Hausdorff second-countable group `G` satisfying
`H ⊔ Z_n(G) = ⊤`, then the Haar relative $n$-th nilpotency degree of `H` in `G` equals the
absolute degree of `G`. -/
theorem haarRelNilpotencyDegree_eq_top_of_sup_upperCentralSeries_eq_top {G : Type u}
    [_root_.Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) (hH_closed : IsClosed (H : Set G))
    (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    haarRelNilpotencyDegree n H hH_closed =
      haarRelNilpotencyDegree n (⊤ : _root_.Subgroup G) isClosed_univ := by
  have hIso : IsContinuousRelNIsoclinic n H (⊤ : _root_.Subgroup G) := by
    rw [← hH]
    exact IsContinuousRelNIsoclinic.sup_upperCentralSeries_left n H
  exact haarRelNilpotencyDegree_eq_of_isContinuousRelNIsoclinic hH_closed isClosed_univ hIso

/-- Combined central-factor invariance: if `H ⊔ Z_n(G) = ⊤`, then the Haar relative $n$-th
nilpotency degrees of `(⊤, H)`, `(H, G)`, and `(⊤, G)` all coincide. -/
theorem haarRelNilpotencyDegree_eq_of_sup_upperCentralSeries_eq_top {G : Type u}
    [_root_.Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (n : ℕ) (H : _root_.Subgroup G) [CompactSpace H]
    (hH : H ⊔ _root_.Subgroup.upperCentralSeries G n = ⊤) :
    let hH_closed : IsClosed (H : Set G) :=
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace H)).isClosed
    haarRelNilpotencyDegree n (⊤ : _root_.Subgroup H) isClosed_univ =
        haarRelNilpotencyDegree n H hH_closed ∧
      haarRelNilpotencyDegree n H hH_closed =
        haarRelNilpotencyDegree n (⊤ : _root_.Subgroup G) isClosed_univ :=
  ⟨haarRelNilpotencyDegree_top_subgroup_eq_of_sup_upperCentralSeries_eq_top n H hH,
    haarRelNilpotencyDegree_eq_top_of_sup_upperCentralSeries_eq_top n H _ hH⟩

/-- Continuous group isomorphisms (and in particular continuous automorphisms) preserve the Haar
relative $n$-th nilpotency degree without requiring second-countability. -/
theorem haarRelNilpotencyDegree_map_continuousMulEquiv {G₁ : Type u} {G₂ : Type v}
    [_root_.Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [_root_.Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (φ : G₁ ≃ₜ* G₂) (n : ℕ) (H : _root_.Subgroup G₁) (hH : IsClosed (H : Set G₁)) :
    haarRelNilpotencyDegree n H hH =
      haarRelNilpotencyDegree n (H.map (φ.toMulEquiv : G₁ →* G₂))
        (by simpa [_root_.Subgroup.coe_map] using φ.toHomeomorph.isClosedMap _ hH) := by
  let H' : _root_.Subgroup G₂ := H.map (φ.toMulEquiv : G₁ →* G₂)
  have hH' : IsClosed (H' : Set G₂) := by
    simpa [H', _root_.Subgroup.coe_map] using φ.toHomeomorph.isClosedMap _ hH
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have _ : CompactSpace H' := isCompact_iff_compactSpace.mp hH'.isCompact
  let φH : H ≃ₜ* H' :=
    { toMulEquiv := φ.toMulEquiv.subgroupMap H
      continuous_toFun :=
        Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (φ.continuous_invFun.comp continuous_subtype_val) _ }
  have hmpH : MeasurePreserving φH (TauCeti.haarProb H) (TauCeti.haarProb H') :=
    measurePreserving_haarProb_of_surjective φH.toMulEquiv.toMonoidHom φH.continuous
      φH.surjective
  have hmpG : MeasurePreserving φ (TauCeti.haarProb G₁) (TauCeti.haarProb G₂) :=
    measurePreserving_haarProb_of_surjective φ.toMulEquiv.toMonoidHom φ.continuous φ.surjective
  let e : ((Fin n → H) × G₁) ≃ᵐ ((Fin n → H') × G₂) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ φH.toHomeomorph.toMeasurableEquiv).prodCongr
      φ.toHomeomorph.toMeasurableEquiv
  have hmap :
      Measure.map e
          ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G₁)) =
        (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H').prod (TauCeti.haarProb G₂) := by
    have hmp :
        MeasurePreserving e
          ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H).prod (TauCeti.haarProb G₁))
          ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb H').prod (TauCeti.haarProb G₂)) :=
      (MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin n ↦ hmpH)).prod hmpG
    exact hmp.map_eq
  rw [haarRelNilpotencyDegree_def, haarRelNilpotencyDegree_def, ← hmap,
    MeasurableEquiv.map_apply]
  congr 1
  ext ⟨f, g⟩
  simp only [mem_ofPred_eq, mem_preimage]
  have hiter :
      _root_.Group.iteratedElemCommutator n (fun i ↦ ((e (f, g)).1 i : G₂)) (e (f, g)).2 =
        φ (_root_.Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g) := by
    rw [MonoidHom.map_iteratedElemCommutator]
    rfl
  change _root_.Group.iteratedElemCommutator n (fun i ↦ (f i : G₁)) g = 1 ↔
    _root_.Group.iteratedElemCommutator n (fun i ↦ ((e (f, g)).1 i : G₂)) (e (f, g)).2 = 1
  rw [hiter]
  exact (map_eq_one_iff φ.toMulEquiv φ.injective).symm

end Group

/-! ### Concrete Group Evaluations -/

namespace Circle

/-- For every closed subgroup `H` of the compact circle group `Circle` and every `n ≥ 1`, the Haar
relative $n$-th nilpotency degree equals `1`. -/
theorem haarRelNilpotencyDegree_eq_one (n : ℕ) (hn : 1 ≤ n) (H : _root_.Subgroup _root_.Circle)
    (hH : IsClosed (H : Set _root_.Circle)) :
    PaperLib.Group.haarRelNilpotencyDegree n H hH = 1 := by
  refine PaperLib.Group.haarRelNilpotencyDegree_eq_one_of_iteratedCommutator_eq_bot n H hH ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [_root_.Subgroup.iteratedCommutator_const_eq_bot_iff]
  intro f k
  rw [_root_.Group.iteratedElemCommutator_succ, commutatorElement_def]
  simp [mul_comm]

end Circle

namespace DihedralGroup

/-- On the finite discrete dihedral group $D_3$, the Haar relative $1$-st nilpotency degree of
`⊤` equals `1 / 2`. -/
theorem haarRelNilpotencyDegree_three :
    ∃ (_ : TopologicalSpace (_root_.DihedralGroup 3))
      (_ : DiscreteTopology (_root_.DihedralGroup 3))
      (_ : MeasurableSpace (_root_.DihedralGroup 3))
      (_ : BorelSpace (_root_.DihedralGroup 3)),
      PaperLib.Group.haarRelNilpotencyDegree 1 (⊤ : _root_.Subgroup (_root_.DihedralGroup 3))
          isClosed_univ =
        ENNReal.ofReal (1 / 2 : ℝ) := by
  let _ : TopologicalSpace (_root_.DihedralGroup 3) := ⊥
  have _ : DiscreteTopology (_root_.DihedralGroup 3) := ⟨rfl⟩
  let _ : MeasurableSpace (_root_.DihedralGroup 3) := ⊤
  have _ : BorelSpace (_root_.DihedralGroup 3) := ⟨by
    refine le_antisymm ?_ le_top
    intro s _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hEq :
      PaperLib.Group.haarRelNilpotencyDegree 1 (⊤ : _root_.Subgroup (_root_.DihedralGroup 3))
          isClosed_univ =
        PaperLib.Group.haarRelNilpotencyDegree 1 (⊤ : _root_.Subgroup (_root_.DihedralGroup 3))
          (isClosed_discrete _) :=
    rfl
  rw [hEq, PaperLib.Group.haarRelNilpotencyDegree_eq_multRelCommProb_of_finite,
    _root_.Group.multRelCommProb_one_eq_relCommProb, _root_.DihedralGroup.relCommProb_top_top_three]
  norm_num

end DihedralGroup

end PaperLib
