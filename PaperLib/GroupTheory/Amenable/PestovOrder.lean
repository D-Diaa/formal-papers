module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.GroupTheory.Amenable.UEB
public import PaperLib.GroupTheory.SpecificGroups.ThompsonF
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Finite-Oscillation Criterion and Pestov's Extreme Amenability Theorem

This module establishes the finite-oscillation criterion for extreme amenability of arbitrary
topological groups and proves Pestov's 1998 theorem that every topological group whose topology is
induced by a strongly transitive order-preserving action on a linearly ordered set (with the
discrete topology) is extremely amenable. As immediate corollaries, we obtain extreme amenability
(and hence amenability) for `OrderIso.permSubgroup DyadicRational`,
`OrderIso.permSubgroup UnitDyadicRational`, Thompson's group $F$ in the pointwise convergence
topologies on $\mathbb{Z}[1/2]$ and $D = (0, 1) \cap \mathbb{Z}[1/2]$, and the countable dense
subgroup `dyadicDenseFreeSubgroup.map OrderIso.toPermHom` of
$\mathrm{Aut}(\mathbb{Z}[1/2], \le)$, witnessing a strict separation between pointwise extreme
amenability and discrete amenability on a countable group.

## Main declarations

- `TauCeti.isExtremelyAmenable_iff_forall_finset_exists_oscillation`: finite-oscillation
  characterization of `TauCeti.IsExtremelyAmenable`.
- `MulAction.PreservesLinearOrder`, `MulAction.preservesLinearOrder_def`,
  `MulAction.preservesLinearOrder_iff`, `MulAction.PreservesLinearOrder.toOrderIso`,
  `MulAction.PreservesLinearOrder.eq_of_smul_finset_eq`,
  `MulAction.PreservesLinearOrder.smul_eq_self_of_finite`,
  `MulAction.PreservesLinearOrder.of_le_orderIso_permSubgroup`,
  `MulAction.not_preservesLinearOrder_perm_int`: order-preserving group actions, finite-set
  uniqueness, finite rigidity, and a negative witness on `Equiv.Perm ℤ`.
- `TauCeti.isExtremelyAmenable_of_orderPreserving_isStronglyTransitive`: Pestov's extreme
  amenability theorem for strongly transitive order-preserving actions (both finite and infinite
  carriers).
- `Subgroup.isExtremelyAmenable_of_le_orderIso_permSubgroup`,
  `TauCeti.isExtremelyAmenable_map_toPermHom_of_isStronglyTransitive`: specialization to subgroups
  of `OrderIso.permSubgroup X` with the pointwise convergence topology.
- `TauCeti.isExtremelyAmenable_orderIso_permSubgroup_dyadic`,
  `TauCeti.isExtremelyAmenable_orderIso_permSubgroup_unitDyadic`,
  `TauCeti.isExtremelyAmenable_thompsonGroupFReal_dyadic`,
  `TauCeti.isExtremelyAmenable_thompsonGroupFUnit_unitDyadic`,
  `TauCeti.isExtremelyAmenable_dyadicDenseFreeSubgroup_pointwise`,
  `TauCeti.exists_countable_subgroup_perm_extremelyAmenable_and_not_discrete_amenable`:
  applications to dyadic order automorphisms, Thompson's group $F$, and countable strict
  separation between pointwise extreme amenability and discrete amenability.
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped BoundedContinuousFunction Pointwise

/-! ### 1. Finite-oscillation characterization of extreme amenability -/

namespace TauCeti

/-- **Finite-oscillation characterization of extreme amenability**. A topological group `G` is
extremely amenable if and only if for every finite `F : Finset G`, every finite
`S : Finset (ComplexUCB G)`, and every `ε > 0`, there exists `x : G` such that
`‖(f : G →ᵇ ℂ) (g * x) - (f : G →ᵇ ℂ) x‖ < ε` for all `g ∈ F` and `f ∈ S`. -/
theorem isExtremelyAmenable_iff_forall_finset_exists_oscillation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsExtremelyAmenable G ↔
      ∀ (F : Finset G) (S : Finset (ComplexUCB G)) (ε : ℝ), 0 < ε →
        ∃ x : G, ∀ g ∈ F, ∀ f ∈ S, ‖(f : G →ᵇ ℂ) (g * x) - (f : G →ᵇ ℂ) x‖ < ε := by
  classical
  rw [isExtremelyAmenable_iff]
  constructor
  · rintro ⟨χ, hχ⟩ F S ε hε
    let V : Set (WeakDual.characterSpace ℂ (ComplexUCB G)) :=
      ⋂ g ∈ F, ⋂ f ∈ S, {ψ | ‖ψ (ComplexUCB.leftTranslation g⁻¹ f) - ψ f‖ < ε}
    have hVopen : IsOpen V := isOpen_biInter_finset fun g _ ↦ isOpen_biInter_finset fun f _ ↦
      isOpen_lt (continuous_norm.comp
        (((WeakDual.eval_continuous (ComplexUCB.leftTranslation g⁻¹ f)).comp
            continuous_subtype_val).sub
          ((WeakDual.eval_continuous f).comp continuous_subtype_val))) continuous_const
    have hχV : χ ∈ V := by
      simp only [V, mem_iInter, mem_ofPred_eq]
      intro g _ f _
      simpa [-map_inv, hχ g⁻¹ f] using hε
    obtain ⟨_, hmemV, x, rfl⟩ :=
      mem_closure_iff_nhds.mp (ComplexUCB.denseRange_diracCharacter χ) V (hVopen.mem_nhds hχV)
    refine ⟨x, fun g hg f hf ↦ ?_⟩
    have hgx := (mem_iInter₂.mp (mem_iInter₂.mp hmemV g hg) f hf)
    simpa [-map_inv, ComplexUCB.diracCharacter_apply, ComplexUCB.leftTranslation_apply] using hgx
  · intro hosc
    let C : G × ComplexUCB G × ℕ → Set (WeakDual.characterSpace ℂ (ComplexUCB G)) := fun p ↦
      {χ | ‖χ (ComplexUCB.leftTranslation p.1 p.2.1) - χ p.2.1‖ ≤ 1 / (p.2.2 + 1 : ℝ)}
    have hCclosed : ∀ p, IsClosed (C p) := fun p ↦
      isClosed_le (continuous_norm.comp
        (((WeakDual.eval_continuous (ComplexUCB.leftTranslation p.1 p.2.1)).comp
            continuous_subtype_val).sub
          ((WeakDual.eval_continuous p.2.1).comp continuous_subtype_val))) continuous_const
    have hfip : ∀ I : Finset (G × ComplexUCB G × ℕ),
        (Set.univ ∩ ⋂ p ∈ I, C p).Nonempty := by
      intro I
      let F : Finset G := I.image fun p ↦ p.1⁻¹
      let S : Finset (ComplexUCB G) := I.image fun p ↦ p.2.1
      let N : ℕ := I.sup fun p ↦ p.2.2
      obtain ⟨x, hx⟩ := hosc F S (1 / (N + 1 : ℝ)) (by positivity)
      refine ⟨ComplexUCB.diracCharacter x, mem_univ _, mem_iInter₂.mpr fun p hp ↦ ?_⟩
      have hlt := hx p.1⁻¹ (mem_image_of_mem _ hp) p.2.1 (mem_image_of_mem _ hp)
      have hleN : p.2.2 ≤ N := le_sup (f := fun q : G × ComplexUCB G × ℕ ↦ q.2.2) hp
      have hdiv : (1 : ℝ) / (N + 1 : ℝ) ≤ 1 / (p.2.2 + 1 : ℝ) := by
        gcongr
      simpa [C, ComplexUCB.diracCharacter_apply, ComplexUCB.leftTranslation_apply] using
        hlt.le.trans hdiv
    obtain ⟨χ, -, hχ⟩ := isCompact_univ.inter_iInter_nonempty C hCclosed hfip
    refine ⟨χ, fun g f ↦ sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hle : ‖χ (ComplexUCB.leftTranslation g f) - χ f‖ ≤ 1 / (n + 1 : ℝ) :=
      mem_iInter.mp hχ (g, f, n)
    linarith

end TauCeti

/-! ### 2. Order-preserving group actions and finite rigidity -/

namespace MulAction

/-- An action of `G` on a linearly ordered type `X` *preserves the linear order* if every element
`g : G` acts monotonically on `X`. -/
def PreservesLinearOrder (G X : Type*) [LinearOrder X] [SMul G X] : Prop :=
  ∀ (g : G) (x y : X), x ≤ y → g • x ≤ g • y

/-- Definitional equality for `MulAction.PreservesLinearOrder`. -/
theorem preservesLinearOrder_def (G X : Type*) [LinearOrder X] [SMul G X] :
    PreservesLinearOrder G X = ∀ (g : G) (x y : X), x ≤ y → g • x ≤ g • y := rfl

/-- Unfolding equivalence for `MulAction.PreservesLinearOrder`. -/
@[simp, grind =]
theorem preservesLinearOrder_iff {G X : Type*} [LinearOrder X] [SMul G X] :
    PreservesLinearOrder G X ↔ ∀ (g : G) (x y : X), x ≤ y → g • x ≤ g • y := Iff.rfl

/-- Every element of a group acting order-preservingly acts monotonically. -/
theorem PreservesLinearOrder.monotone {G X : Type*} [LinearOrder X] [SMul G X]
    (hord : PreservesLinearOrder G X) (g : G) : Monotone (g • · : X → X) :=
  fun _ _ hxy ↦ hord g _ _ hxy

/-- Every element of a group acting order-preservingly acts strictly monotonically. -/
theorem PreservesLinearOrder.strictMono {G X : Type*} [Group G] [LinearOrder X] [MulAction G X]
    (hord : PreservesLinearOrder G X) (g : G) : StrictMono (g • · : X → X) :=
  fun _ _ hxy ↦ lt_of_le_of_ne (hord g _ _ hxy.le) fun heq ↦ hxy.ne (MulAction.injective g heq)

/-- The order automorphism `X ≃o X` induced by an element `g : G` of an order-preserving group
action. -/
def PreservesLinearOrder.toOrderIso {G X : Type*} [Group G] [LinearOrder X] [MulAction G X]
    (hord : PreservesLinearOrder G X) (g : G) : X ≃o X where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := (hord.strictMono g).le_iff_le

/-- Pointwise evaluation of `PreservesLinearOrder.toOrderIso`. -/
@[simp, grind =]
theorem PreservesLinearOrder.toOrderIso_apply {G X : Type*} [Group G] [LinearOrder X]
    [MulAction G X] (hord : PreservesLinearOrder G X) (g : G) (x : X) :
    hord.toOrderIso g x = g • x := rfl

/-- **Finite-set uniqueness for order-preserving actions**: if `g₁ • A = g₂ • A` as finite subsets
of a linearly ordered set `X` under an order-preserving group action, then `g₁` and `g₂` agree
pointwise on `A`. -/
theorem PreservesLinearOrder.eq_of_smul_finset_eq {G X : Type*} [Group G] [LinearOrder X]
    [DecidableEq X] [MulAction G X] (hord : PreservesLinearOrder G X) {g₁ g₂ : G} {A : Finset X}
    (hA : g₁ • A = g₂ • A) : ∀ a ∈ A, g₁ • a = g₂ • a := by
  let e : Fin A.card ↪o X := A.orderEmbOfFin rfl
  let e₁ : Fin A.card ↪o X := e.trans (hord.toOrderIso g₁).toOrderEmbedding
  let e₂ : Fin A.card ↪o X := e.trans (hord.toOrderIso g₂).toOrderEmbedding
  have hval : (Set.powersetCard.ofFinEmbEquiv e₁ : Finset X) =
      (Set.powersetCard.ofFinEmbEquiv e₂ : Finset X) := by
    have hmap : ∀ g : G,
        (Set.powersetCard.ofFinEmbEquiv
          (e.trans (hord.toOrderIso g).toOrderEmbedding) : Finset X) = g • A := by
      intro g
      ext z
      simp only [Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb,
        Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_smul_finset]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, Finset.orderEmbOfFin_mem A rfl i, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
        rcases ha' with ⟨i, rfl⟩
        exact ⟨i, rfl⟩
    rw [hmap g₁, hmap g₂, hA]
  have heq : e₁ = e₂ := Set.powersetCard.ofFinEmbEquiv.injective (Subtype.ext hval)
  intro a ha
  have ha' : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
  rcases ha' with ⟨i, rfl⟩
  simpa [e₁, e₂] using DFunLike.congr_fun heq i

/-- **Finite rigidity for order-preserving actions**: every order-preserving group action on a
finite linearly ordered set is trivial. -/
theorem PreservesLinearOrder.smul_eq_self_of_finite {G X : Type*} [Group G] [LinearOrder X]
    [MulAction G X] [Finite X] (hord : PreservesLinearOrder G X) (g : G) (x : X) :
    g • x = x := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have huniv : g • (Finset.univ : Finset X) = (1 : G) • (Finset.univ : Finset X) := by
    ext y
    simp only [Finset.mem_smul_finset, Finset.mem_univ, true_and, one_smul, iff_true]
    exact ⟨g⁻¹ • y, smul_inv_smul g y⟩
  simpa using hord.eq_of_smul_finset_eq huniv x (Finset.mem_univ x)

/-- Every subgroup of `OrderIso.permSubgroup X` acts order-preservingly on `X`. -/
theorem PreservesLinearOrder.of_le_orderIso_permSubgroup {X : Type*} [LinearOrder X]
    {G : Subgroup (Equiv.Perm X)} (hG : G ≤ OrderIso.permSubgroup X) :
    PreservesLinearOrder G X := fun g x y hxy ↦
  ((OrderIso.mem_permSubgroup_iff.mp (hG g.2)) x y).mp hxy

/-- **Negative witness for `MulAction.PreservesLinearOrder`**: the full symmetric group
`Equiv.Perm ℤ` does not preserve the linear order on `ℤ`, as witnessed by `Equiv.swap 0 1`. -/
theorem not_preservesLinearOrder_perm_int : ¬ PreservesLinearOrder (Equiv.Perm ℤ) ℤ := by
  intro h
  have h01 : Equiv.swap (0 : ℤ) 1 • (0 : ℤ) ≤ Equiv.swap (0 : ℤ) 1 • (1 : ℤ) :=
    h (Equiv.swap 0 1) 0 1 (by decide)
  simp [Equiv.Perm.smul_def] at h01

end MulAction

/-! ### 3. Pestov's extreme amenability theorem -/

namespace TauCeti

private theorem exists_oscillation_of_orderPreserving_isStronglyTransitive_infinite
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LinearOrder X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [Infinite X]
    (hord : MulAction.PreservesLinearOrder G X)
    (htrans : MulAction.IsStronglyTransitive G X)
    (hind : Topology.IsInducing (MulAction.toPermHom G X))
    (F : Finset G) (S : Finset (ComplexUCB G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : G, ∀ g ∈ F, ∀ f ∈ S, ‖(f : G →ᵇ ℂ) (g * x) - (f : G →ᵇ ℂ) x‖ < ε := by
  classical
  have hU_mem : {u : G | ∀ f ∈ S, ∀ y : G,
      ‖(f : G →ᵇ ℂ) (u * y) - (f : G →ᵇ ℂ) y‖ < ε / 4} ∈ 𝓝 (1 : G) := by
    have hfin : ∀ f ∈ S,
        ∀ᶠ u in 𝓝 (1 : G), ∀ y : G, ‖(f : G →ᵇ ℂ) (u * y) - (f : G →ᵇ ℂ) y‖ < ε / 4 :=
      fun f _ ↦ mem_complexUCB_iff.mp f.2 (ε / 4) (by positivity)
    exact (Filter.eventually_all_finset S).mpr hfin
  rw [hind.nhds_eq_comap, map_one] at hU_mem
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU_mem
  obtain ⟨s, hs, hsV⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hV
  let A : Finset X := hs.toFinset
  have hfix : ∀ y₁ y₂ : G, y₁⁻¹ • A = y₂⁻¹ • A →
      ∀ f ∈ S, ‖(f : G →ᵇ ℂ) y₁ - (f : G →ᵇ ℂ) y₂‖ < ε / 4 := by
    intro y₁ y₂ hA f hf
    have hpt : ∀ a ∈ A, y₁⁻¹ • a = y₂⁻¹ • a := hord.eq_of_smul_finset_eq hA
    have hu_fix : MulAction.toPermHom G X (y₁ * y₂⁻¹) ∈ fixingSubgroup (Equiv.Perm X) s := by
      rw [mem_fixingSubgroup_iff]
      intro a ha
      have haA : a ∈ A := hs.mem_toFinset.mpr ha
      change (y₁ * y₂⁻¹) • a = a
      rw [mul_smul, ← hpt a haA, smul_inv_smul]
    have hu := hVU (hsV hu_fix) f hf y₂
    simpa [mul_assoc] using hu
  let Φ : G → (↥S → ℂ) := fun y f ↦ (f.1 : G →ᵇ ℂ) y
  let K : Set (↥S → ℂ) := Set.pi Set.univ fun f : ↥S ↦ Metric.closedBall (0 : ℂ) ‖f.1‖
  have hK : IsCompact K := isCompact_univ_pi fun f ↦ isCompact_closedBall (0 : ℂ) ‖f.1‖
  have hΦK : ∀ y : G, Φ y ∈ K := fun y f _ ↦ by
    simpa [Φ, Metric.mem_closedBall, dist_zero_right] using
      (f.1 : G →ᵇ ℂ).norm_coe_le_norm y
  obtain ⟨t, htfin, hKsub⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 4) (by positivity)
  have : Finite ↥t := htfin.to_subtype
  let r : ℕ := A.card
  let B : Finset X := A ∪ F.biUnion fun g ↦ g⁻¹ • A
  have hex_y : ∀ e : {e : Finset X // e.card = r}, ∃ y : G, y⁻¹ • A = e.1 := fun e ↦ by
    obtain ⟨h, hh⟩ := MulAction.isStronglyTransitive_iff.mp htrans r
      ⟨A, rfl⟩ ⟨e.1, e.2⟩
    refine ⟨h⁻¹, ?_⟩
    simpa [Set.powersetCard.coe_smul] using congrArg Subtype.val hh
  choose y_of hy_of using hex_y
  have hex_col : ∀ e : {e : Finset X // e.card = r},
      ∃ c : ↥t, Φ (y_of e) ∈ Metric.ball c.1 (ε / 4) := fun e ↦ by
    obtain ⟨c, hc, hball⟩ := mem_iUnion₂.mp (hKsub (hΦK (y_of e)))
    exact ⟨⟨c, hc⟩, hball⟩
  choose col hcol using hex_col
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey r (fun _ : ↥t ↦ B.card)
  let ι : Fin N ↪ X := Fin.valEmbedding.trans (Infinite.natEmbedding X)
  obtain ⟨c, T, hTcard, hTmono⟩ := Finset.isHypergraphRamsey_iff.mp (hN.of_embedding ι) col
  obtain ⟨w, hw⟩ := MulAction.isStronglyTransitive_iff.mp htrans B.card
    ⟨B, rfl⟩ ⟨T, hTcard⟩
  let x : G := w⁻¹
  have hxB : x⁻¹ • B = T := by
    simpa [x, Set.powersetCard.coe_smul] using congrArg Subtype.val hw
  refine ⟨x, fun g hg f hf ↦ ?_⟩
  let e₀ : {e : Finset X // e.card = r} := ⟨x⁻¹ • A, by simp [r]⟩
  let eg : {e : Finset X // e.card = r} := ⟨(g * x)⁻¹ • A, by simp [r]⟩
  have he₀_sub : e₀.1 ⊆ T := hxB ▸ Finset.smul_finset_subset_smul_finset Finset.subset_union_left
  have heg_sub : eg.1 ⊆ T := by
    have hsubB : g⁻¹ • A ⊆ B :=
      (Finset.subset_biUnion_of_mem (fun k : G ↦ k⁻¹ • A) hg).trans Finset.subset_union_right
    have heq : eg.1 = x⁻¹ • (g⁻¹ • A) := by simp [eg, mul_inv_rev, mul_smul]
    rw [heq, ← hxB]
    exact Finset.smul_finset_subset_smul_finset hsubB
  have hcol0 : col e₀ = c := Finset.isUniformMono_iff.mp hTmono e₀.1 e₀.2 he₀_sub
  have hcolg : col eg = c := Finset.isUniformMono_iff.mp hTmono eg.1 eg.2 heg_sub
  have h1 : ‖(f : G →ᵇ ℂ) (g * x) - (f : G →ᵇ ℂ) (y_of eg)‖ < ε / 4 :=
    hfix (g * x) (y_of eg) (hy_of eg).symm f hf
  have h2 : ‖(f : G →ᵇ ℂ) (y_of eg) - c.1 ⟨f, hf⟩‖ < ε / 4 := by
    have hb : ‖Φ (y_of eg) - c.1‖ < ε / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, hcolg] using hcol eg
    exact (norm_le_pi_norm (Φ (y_of eg) - c.1) ⟨f, hf⟩).trans_lt hb
  have h3 : ‖c.1 ⟨f, hf⟩ - (f : G →ᵇ ℂ) (y_of e₀)‖ < ε / 4 := by
    have hb : ‖Φ (y_of e₀) - c.1‖ < ε / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, hcol0] using hcol e₀
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (Φ (y_of e₀) - c.1) ⟨f, hf⟩).trans_lt hb
  have h4 : ‖(f : G →ᵇ ℂ) (y_of e₀) - (f : G →ᵇ ℂ) x‖ < ε / 4 := by
    rw [norm_sub_rev]
    exact hfix x (y_of e₀) (hy_of e₀).symm f hf
  have htri : ‖(f : G →ᵇ ℂ) (g * x) - (f : G →ᵇ ℂ) x‖ ≤
      ‖(f : G →ᵇ ℂ) (g * x) - (f : G →ᵇ ℂ) (y_of eg)‖ +
        ‖(f : G →ᵇ ℂ) (y_of eg) - c.1 ⟨f, hf⟩‖ +
        ‖c.1 ⟨f, hf⟩ - (f : G →ᵇ ℂ) (y_of e₀)‖ +
        ‖(f : G →ᵇ ℂ) (y_of e₀) - (f : G →ᵇ ℂ) x‖ := by
    simp only [← dist_eq_norm]
    calc dist ((f : G →ᵇ ℂ) (g * x)) ((f : G →ᵇ ℂ) x)
        ≤ dist ((f : G →ᵇ ℂ) (g * x)) ((f : G →ᵇ ℂ) (y_of eg)) +
            dist ((f : G →ᵇ ℂ) (y_of eg)) (c.1 ⟨f, hf⟩) +
            dist (c.1 ⟨f, hf⟩) ((f : G →ᵇ ℂ) x) :=
          dist_triangle4 _ _ _ _
      _ ≤ dist ((f : G →ᵇ ℂ) (g * x)) ((f : G →ᵇ ℂ) (y_of eg)) +
            dist ((f : G →ᵇ ℂ) (y_of eg)) (c.1 ⟨f, hf⟩) +
            (dist (c.1 ⟨f, hf⟩) ((f : G →ᵇ ℂ) (y_of e₀)) +
              dist ((f : G →ᵇ ℂ) (y_of e₀)) ((f : G →ᵇ ℂ) x)) := by
          gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  linarith

/-- **Pestov's Extreme Amenability Theorem (1998)**. Let `X` be a linearly ordered set with the
discrete topology, and let `G` be a topological group acting order-preservingly and strongly
transitively on `X` such that the topology on `G` is induced by the action homomorphism
`MulAction.toPermHom G X : G →* Equiv.Perm X`. Then `G` is extremely amenable. -/
theorem isExtremelyAmenable_of_orderPreserving_isStronglyTransitive
    {G X : Type*} [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
    [LinearOrder X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X]
    (hord : MulAction.PreservesLinearOrder G X)
    (htrans : MulAction.IsStronglyTransitive G X)
    (hind : Topology.IsInducing (MulAction.toPermHom G X)) :
    IsExtremelyAmenable G := by
  rcases finite_or_infinite X with hfin | hinf
  · have : Finite X := hfin
    have hconst : (MulAction.toPermHom G X : G → Equiv.Perm X) = fun _ ↦ 1 := by
      funext g
      ext x
      exact hord.smul_eq_self_of_finite g x
    have htop : tG = ⊤ := by
      rw [hind.eq_induced, hconst, induced_const]
    exact IsExtremelyAmenable.of_eq_top htop
  · have : Infinite X := hinf
    exact isExtremelyAmenable_iff_forall_finset_exists_oscillation.mpr fun F S ε hε ↦
      exists_oscillation_of_orderPreserving_isStronglyTransitive_infinite hord htrans hind F S hε

end TauCeti

/-- **Pestov's theorem for subgroups of `OrderIso.permSubgroup X`**: every subgroup `G` of
`Equiv.Perm X` contained in `OrderIso.permSubgroup X` that acts strongly transitively on `X` is
extremely amenable in the pointwise convergence topology. -/
theorem Subgroup.isExtremelyAmenable_of_le_orderIso_permSubgroup
    {X : Type*} [LinearOrder X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
    {G : Subgroup (Equiv.Perm X)} (hG : G ≤ OrderIso.permSubgroup X)
    (htrans : MulAction.IsStronglyTransitive G X) :
    TauCeti.IsExtremelyAmenable G := by
  have hind : Topology.IsInducing (MulAction.toPermHom G X) := by
    have hfun : (MulAction.toPermHom G X : G → Equiv.Perm X) = Subtype.val := by
      funext g
      ext x
      rfl
    rw [hfun]
    exact Topology.IsInducing.subtypeVal
  exact TauCeti.isExtremelyAmenable_of_orderPreserving_isStronglyTransitive
    (MulAction.PreservesLinearOrder.of_le_orderIso_permSubgroup hG) htrans hind

/-! ### 4. Applications to dyadic order groups, Thompson's group $F$, and countable separation -/

namespace TauCeti

/-- Every strongly transitive subgroup `H ≤ (X ≃o X)` embeds via `OrderIso.toPermHom` as an
extremely amenable topological subgroup of `Equiv.Perm X`. -/
theorem isExtremelyAmenable_map_toPermHom_of_isStronglyTransitive
    {X : Type*} [LinearOrder X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
    {H : Subgroup (X ≃o X)} (hH : MulAction.IsStronglyTransitive H X) :
    IsExtremelyAmenable (H.map OrderIso.toPermHom) := by
  have hle : H.map OrderIso.toPermHom ≤ OrderIso.permSubgroup X := by
    rintro _ ⟨h, _, rfl⟩
    exact ⟨h, rfl⟩
  have htrans : MulAction.IsStronglyTransitive (H.map OrderIso.toPermHom) X := by
    rw [MulAction.isStronglyTransitive_iff] at hH ⊢
    intro n A B
    obtain ⟨⟨h, hh⟩, hAB⟩ := hH n A B
    refine ⟨⟨OrderIso.toPermHom h, h, hh, rfl⟩, ?_⟩
    exact hAB
  exact Subgroup.isExtremelyAmenable_of_le_orderIso_permSubgroup hle htrans

/-- The order automorphism group $\mathrm{Aut}(\mathbb{Z}[1/2], \le)$ is extremely amenable in the
pointwise convergence topology on `DyadicRational`. -/
theorem isExtremelyAmenable_orderIso_permSubgroup_dyadic :
    IsExtremelyAmenable (OrderIso.permSubgroup DyadicRational) := by
  have htrans : MulAction.IsStronglyTransitive (OrderIso.permSubgroup DyadicRational)
      DyadicRational := by
    rw [MulAction.isStronglyTransitive_iff]
    intro n A B
    obtain ⟨e, he⟩ := MulAction.isStronglyTransitive_iff.mp
      DyadicRational.isStronglyTransitive_orderIso n A B
    exact ⟨⟨OrderIso.toPermHom e, e, rfl⟩, he⟩
  exact Subgroup.isExtremelyAmenable_of_le_orderIso_permSubgroup le_rfl htrans

/-- The order automorphism group $\mathrm{Aut}(D, \le)$ of the unit dyadic rationals is extremely
amenable in the pointwise convergence topology on `UnitDyadicRational`. -/
theorem isExtremelyAmenable_orderIso_permSubgroup_unitDyadic :
    IsExtremelyAmenable (OrderIso.permSubgroup UnitDyadicRational) := by
  have htrans : MulAction.IsStronglyTransitive (OrderIso.permSubgroup UnitDyadicRational)
      UnitDyadicRational := by
    rw [MulAction.isStronglyTransitive_iff]
    intro n A B
    obtain ⟨e, he⟩ := MulAction.isStronglyTransitive_iff.mp
      UnitDyadicRational.isStronglyTransitive_orderIso n A B
    exact ⟨⟨OrderIso.toPermHom e, e, rfl⟩, he⟩
  exact Subgroup.isExtremelyAmenable_of_le_orderIso_permSubgroup le_rfl htrans

/-- Thompson's group $F$ on $\mathbb{Z}[1/2]$ (as a subgroup of `Equiv.Perm DyadicRational` with
the pointwise convergence topology) is extremely amenable. -/
theorem isExtremelyAmenable_thompsonGroupFReal_dyadic :
    IsExtremelyAmenable (ThompsonGroupFReal.dyadicSubgroup.map OrderIso.toPermHom) :=
  isExtremelyAmenable_map_toPermHom_of_isStronglyTransitive
    ThompsonGroupFReal.isStronglyTransitive_dyadicSubgroup

/-- Thompson's group $F$ on $D = (0, 1) \cap \mathbb{Z}[1/2]$ (as a subgroup of
`Equiv.Perm UnitDyadicRational` with the pointwise convergence topology) is extremely amenable. -/
theorem isExtremelyAmenable_thompsonGroupFUnit_unitDyadic :
    IsExtremelyAmenable (ThompsonGroupFUnit.unitDyadicSubgroup.map OrderIso.toPermHom) := by
  refine isExtremelyAmenable_map_toPermHom_of_isStronglyTransitive ?_
  refine (MulAction.isStronglyTransitive_iff_forall_orderEmbedding (fun g ↦ g.1.monotone)).mpr
    fun _ x y ↦ ?_
  obtain ⟨g, hg⟩ := ThompsonGroupFUnit.exists_smul_strictMono_eq x.strictMono y.strictMono
  exact ⟨⟨ThompsonGroupFUnit.toUnitDyadicOrderIsoHom g, g, rfl⟩, hg⟩

/-- The countable dense subgroup `dyadicDenseFreeSubgroup.map OrderIso.toPermHom` of
$\mathrm{Aut}(\mathbb{Z}[1/2], \le)$ is extremely amenable in the pointwise convergence topology on
`DyadicRational`. -/
theorem isExtremelyAmenable_dyadicDenseFreeSubgroup_pointwise :
    IsExtremelyAmenable (dyadicDenseFreeSubgroup.map OrderIso.toPermHom) :=
  isExtremelyAmenable_map_toPermHom_of_isStronglyTransitive
    dyadicDenseFreeSubgroup.isStronglyTransitive

/-- **Countable strict separation between pointwise extreme amenability and discrete amenability**:
there exists a countable, nontrivial subgroup `H ≤ OrderIso.permSubgroup DyadicRational` that is
extremely amenable (and hence amenable) in the pointwise convergence topology inherited from
`Equiv.Perm DyadicRational`, yet is not amenable under any discrete topology. -/
theorem exists_countable_subgroup_perm_extremelyAmenable_and_not_discrete_amenable :
    ∃ H : Subgroup (Equiv.Perm DyadicRational),
      H ≤ OrderIso.permSubgroup DyadicRational ∧
      Countable H ∧ Nontrivial H ∧
      IsExtremelyAmenable H ∧ Amenable H ∧
      ∀ (t : TopologicalSpace H) [ht : @IsTopologicalGroup H t _],
        @DiscreteTopology H t → ¬ @Amenable H _ t ht := by
  let H : Subgroup (Equiv.Perm DyadicRational) := dyadicDenseFreeSubgroup.map OrderIso.toPermHom
  let φ : dyadicDenseFreeSubgroup →* H :=
    { toFun := fun g ↦ ⟨OrderIso.toPermHom g.1, g.1, g.2, rfl⟩
      map_one' := by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (OrderIso.toPermHom_injective (congrArg Subtype.val hab))
  have hnt : Nontrivial H :=
    ⟨⟨φ (dyadicDenseFreeSubgroup.freeGroupLift (FreeGroup.of (0 : Fin 2))), 1, fun heq ↦
      FreeGroup.of_ne_one (0 : Fin 2) <|
        (hφ_inj.comp dyadicDenseFreeSubgroup.freeGroupLift_injective) (by simpa using heq)⟩⟩
  refine ⟨H, ?_, hφ_surj.countable, hnt, isExtremelyAmenable_dyadicDenseFreeSubgroup_pointwise,
    isExtremelyAmenable_dyadicDenseFreeSubgroup_pointwise.amenable, ?_⟩
  · rintro _ ⟨h, _, rfl⟩
    exact ⟨h, rfl⟩
  · intro t ht hdisc
    let _ : TopologicalSpace H := t
    have _ : DiscreteTopology H := hdisc
    exact dyadicDenseFreeSubgroup.not_amenable_of_discrete φ hφ_inj

end TauCeti
