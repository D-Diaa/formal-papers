module

public import PaperLib.GroupTheory.Profinite.SubgroupTopology
public import PaperLib.Topology.Category.DirectedInverseLimit

/-!
# Relative Profinite Completions and Cofinality Isomorphisms

This module constructs the relative profinite completion
$\mathcal{K}_{\mathcal{N}}(G) = \varprojlim_{N \in \mathcal{N}} G / N$ of an abelian group `G` over
an arbitrary or filtered-from-below family `𝒩` of additive subgroups, establishes its universal
lifting API, profinite topological group structure, and canonical dense-range homomorphism
`AddSubgroup.iotaHom`, and proves the explicit cofinality topological group isomorphism
`AddSubgroup.cofinalCompletionEquiv` (following Bourbaki, *General Topology*, Chapter III, §7, and
Ribes–Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, §§1.1 and 3.2):

1. **Discrete quotients and transition epimorphisms**:
   `AddSubgroup.ProfiniteQuotient` (carrying the discrete topology unconditionally) and
   `AddSubgroup.transitionHom` along `N ≤ M` in `AddSubgroup G`.
2. **Relative profinite completion (`AddSubgroup.ProfiniteCompletion`) and universal lift API**:
   Built on `Topology.DirectedInverseLimit` over `𝒩ᵒᵈ`, equipped with `TopologicalSpace`,
   `T2Space`, `TotallyDisconnectedSpace`, `AddCommGroup`, `IsTopologicalAddGroup`, compactness under
   finite index (`compactSpace_profiniteCompletion`), coordinate projections `AddSubgroup.projHom`,
   the universal coherent lifting API (`ProfiniteCompletion.liftFun`, `projHom_liftFun`,
   `continuous_liftFun`), and `AddSubgroup.iotaHom` with dense image (`denseRange_iotaHom`) and
   kernel `⨅ N ∈ 𝒩, N` (`ker_iotaHom`).
3. **Cofinality topological group isomorphism (`AddSubgroup.cofinalCompletionEquiv`)**:
   Upgrades `Topology.DirectedInverseLimit.cofinalHomeomorph` to an explicit continuous additive
   equivalence `ProfiniteCompletion 𝒩 ≃ₜ+ ProfiniteCompletion ℳ` forgetting coordinates outside a
   cofinal subfamily `ℳ`, commuting with `iotaHom` and preserving injectivity of `iotaHom`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `AddSubgroup.ProfiniteQuotient`, `AddSubgroup.profiniteQuotientEquiv`,
  `AddSubgroup.transitionHom`
* `AddSubgroup.ProfiniteCompletion`, `AddSubgroup.compactSpace_profiniteCompletion`,
  `AddSubgroup.subsingleton_profiniteCompletion_singleton_top`, `AddSubgroup.projHom`,
  `AddSubgroup.ProfiniteCompletion.ext`, `AddSubgroup.ProfiniteCompletion.liftFun`,
  `AddSubgroup.ProfiniteCompletion.projHom_liftFun`,
  `AddSubgroup.ProfiniteCompletion.continuous_liftFun`
* `AddSubgroup.iotaHom`, `AddSubgroup.projHom_surjective`, `AddSubgroup.continuous_iotaHom`,
  `AddSubgroup.nhds_zero_hasBasis_ker_projHom`, `AddSubgroup.denseRange_iotaHom`,
  `AddSubgroup.ker_iotaHom`, `AddSubgroup.injective_iotaHom_iff`
* `AddSubgroup.cofinalCompletionEquiv`, `AddSubgroup.projHom_cofinalCompletionEquiv`,
  `AddSubgroup.cofinalCompletionEquiv_iotaHom`, `AddSubgroup.cofinalCompletionEquiv_symm_iotaHom`,
  `AddSubgroup.ker_iotaHom_eq_of_isCofinalIn`,
  `AddSubgroup.injective_iotaHom_iff_of_isCofinalIn`
-/

public section

universe u

namespace AddSubgroup

section DiscreteQuotientAndTransitions

variable {G : Type u} [AddCommGroup G]

/-- Type synonym for `G ⧸ N` equipped unconditionally with the discrete topology `⊥`, used as the
fibre at `N` in `AddSubgroup.ProfiniteCompletion`. -/
def ProfiniteQuotient (N : AddSubgroup G) : Type u := G ⧸ N

/-- Additive commutative group structure on `AddSubgroup.ProfiniteQuotient N`. -/
instance instAddCommGroupProfiniteQuotient (N : AddSubgroup G) :
    AddCommGroup (ProfiniteQuotient N) := inferInstanceAs (AddCommGroup (G ⧸ N))

/-- Discrete topology `⊥` on `AddSubgroup.ProfiniteQuotient N`. -/
instance instTopologicalSpaceProfiniteQuotient (N : AddSubgroup G) :
    TopologicalSpace (ProfiniteQuotient N) := ⊥

/-- `AddSubgroup.ProfiniteQuotient N` is a discrete topological space. -/
instance instDiscreteTopologyProfiniteQuotient (N : AddSubgroup G) :
    DiscreteTopology (ProfiniteQuotient N) := ⟨rfl⟩

/-- `AddSubgroup.ProfiniteQuotient N` is a topological additive group. -/
instance instIsTopologicalAddGroupProfiniteQuotient (N : AddSubgroup G) :
    IsTopologicalAddGroup (ProfiniteQuotient N) := inferInstance

/-- `AddSubgroup.ProfiniteQuotient N` is Hausdorff. -/
instance instT2SpaceProfiniteQuotient (N : AddSubgroup G) :
    T2Space (ProfiniteQuotient N) := inferInstance

/-- `AddSubgroup.ProfiniteQuotient N` is totally disconnected. -/
instance instTotallyDisconnectedSpaceProfiniteQuotient (N : AddSubgroup G) :
    TotallyDisconnectedSpace (ProfiniteQuotient N) := inferInstance

/-- When `N` has finite index in `G`, `AddSubgroup.ProfiniteQuotient N` is finite. -/
instance instFiniteProfiniteQuotient (N : AddSubgroup G) [N.FiniteIndex] :
    Finite (ProfiniteQuotient N) := inferInstanceAs (Finite (G ⧸ N))

/-- When `N` has finite index in `G`, `AddSubgroup.ProfiniteQuotient N` is compact. -/
instance instCompactSpaceProfiniteQuotient (N : AddSubgroup G) [N.FiniteIndex] :
    CompactSpace (ProfiniteQuotient N) := inferInstance

/-- Canonical additive equivalence `ProfiniteQuotient N ≃+ (G ⧸ N)`. -/
def profiniteQuotientEquiv (N : AddSubgroup G) : ProfiniteQuotient N ≃+ (G ⧸ N) :=
  AddEquiv.refl (G ⧸ N)

/-- Canonical transition epimorphism `(G ⧸ N) →+ (G ⧸ M)` induced by `N ≤ M`. -/
def transitionHom {N M : AddSubgroup G} (hle : N ≤ M) : (G ⧸ N) →+ (G ⧸ M) :=
  QuotientAddGroup.lift N (QuotientAddGroup.mk' M) fun x hx ↦
    (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)

/-- Definitional unfolding of `AddSubgroup.transitionHom`. -/
theorem transitionHom_def {N M : AddSubgroup G} (hle : N ≤ M) :
    transitionHom hle = QuotientAddGroup.lift N (QuotientAddGroup.mk' M)
      (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr (hle hx)) := by rfl

/-- Evaluating `transitionHom hle` on `QuotientAddGroup.mk' N x` yields
`QuotientAddGroup.mk' M x`. -/
@[grind =]
theorem transitionHom_mk {N M : AddSubgroup G} (hle : N ≤ M) (x : G) :
    transitionHom hle (QuotientAddGroup.mk' N x) = QuotientAddGroup.mk' M x := by rfl

@[simp, grind =]
theorem transitionHom_coe_mk {N M : AddSubgroup G} (hle : N ≤ M) (x : G) :
    transitionHom hle (x : G ⧸ N) = (x : G ⧸ M) := by rfl

/-- The transition homomorphism along `le_refl N` is the identity homomorphism on `G ⧸ N`. -/
@[simp]
theorem transitionHom_refl (N : AddSubgroup G) :
    transitionHom (le_refl N) = AddMonoidHom.id (G ⧸ N) := by ext x; rfl

/-- Evaluating `transitionHom (le_refl N)` on `q : G ⧸ N` returns `q`. -/
theorem transitionHom_refl_apply {N : AddSubgroup G} (q : G ⧸ N) :
    transitionHom (le_refl N) q = q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q; rfl

/-- Contravariant composition law for `AddSubgroup.transitionHom` along `P ≤ M ≤ N`. -/
theorem transitionHom_comp {P M N : AddSubgroup G} (hPM : P ≤ M) (hMN : M ≤ N) :
    (transitionHom hMN).comp (transitionHom hPM) = transitionHom (hPM.trans hMN) := by
  ext x; rfl

/-- Elementwise composition law for `AddSubgroup.transitionHom` along `P ≤ M ≤ N`. -/
theorem transitionHom_comp_apply {P M N : AddSubgroup G} (hPM : P ≤ M) (hMN : M ≤ N)
    (q : G ⧸ P) :
    transitionHom hMN (transitionHom hPM q) = transitionHom (hPM.trans hMN) q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective P q; rfl

/-- Every transition homomorphism `(G ⧸ N) →+ (G ⧸ M)` (`N ≤ M`) is surjective. -/
theorem transitionHom_surjective {N M : AddSubgroup G} (hle : N ≤ M) :
    Function.Surjective (transitionHom hle) := fun q ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective M q
  exact ⟨QuotientAddGroup.mk' N x, transitionHom_mk hle x⟩

end DiscreteQuotientAndTransitions

section RelativeCompletion

variable {G : Type u} [AddCommGroup G]

private def profiniteBond {𝒩 : Set (AddSubgroup G)} :
    ∀ ⦃γ₁ γ₂ : 𝒩ᵒᵈ⦄, γ₁ ≤ γ₂ →
      ProfiniteQuotient (OrderDual.ofDual γ₂).1 → ProfiniteQuotient (OrderDual.ofDual γ₁).1 :=
  fun ⦃_ _⦄ h q ↦
    (profiniteQuotientEquiv _).symm (transitionHom h (profiniteQuotientEquiv _ q))

/-- The relative profinite completion $\mathcal{K}_{\mathcal{N}}(G) = \varprojlim_{N \in
\mathcal{N}} G / N$ of an abelian group `G` over `𝒩ᵒᵈ` (`M ≤ N` in `𝒩ᵒᵈ` iff `N ≤ M`). -/
structure ProfiniteCompletion (𝒩 : Set (AddSubgroup G)) : Type u where
  /-- Underlying coherent thread in the inverse limit of discrete quotients `G ⧸ N`. -/
  toLimit :
    Topology.DirectedInverseLimit (fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1)
      (fun ⦃_ _⦄ h q ↦
        (profiniteQuotientEquiv _).symm (transitionHom h (profiniteQuotientEquiv _ q)))

private theorem toLimit_injective (𝒩 : Set (AddSubgroup G)) :
    Function.Injective (ProfiniteCompletion.toLimit (G := G) (𝒩 := 𝒩))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Subspace topology on `AddSubgroup.ProfiniteCompletion 𝒩`. -/
instance instTopologicalSpaceProfiniteCompletion (𝒩 : Set (AddSubgroup G)) :
    TopologicalSpace (ProfiniteCompletion 𝒩) :=
  TopologicalSpace.induced ProfiniteCompletion.toLimit
    Topology.DirectedInverseLimit.instTopologicalSpace

private def toLimitHomeomorph (𝒩 : Set (AddSubgroup G)) :
    ProfiniteCompletion 𝒩 ≃ₜ
      Topology.DirectedInverseLimit (fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1)
        profiniteBond where
  toFun := ProfiniteCompletion.toLimit
  invFun := ProfiniteCompletion.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_induced_dom (f := ProfiniteCompletion.toLimit)
      (t := Topology.DirectedInverseLimit.instTopologicalSpace)
  continuous_invFun :=
    (continuous_induced_rng (f := ProfiniteCompletion.toLimit) (g := ProfiniteCompletion.mk)
      (t₂ := Topology.DirectedInverseLimit.instTopologicalSpace)
      (t₁ := Topology.DirectedInverseLimit.instTopologicalSpace)).mpr continuous_id

/-- `AddSubgroup.ProfiniteCompletion 𝒩` is Hausdorff for every family `𝒩`. -/
instance instT2SpaceProfiniteCompletion (𝒩 : Set (AddSubgroup G)) :
    T2Space (ProfiniteCompletion 𝒩) :=
  ⟨fun x y hxy ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation ((toLimit_injective 𝒩).ne hxy)
    exact ⟨ProfiniteCompletion.toLimit ⁻¹' u, ProfiniteCompletion.toLimit ⁻¹' v,
      hu.preimage (toLimitHomeomorph 𝒩).continuous, hv.preimage (toLimitHomeomorph 𝒩).continuous,
      hxu, hyv, huv.preimage ProfiniteCompletion.toLimit⟩⟩

/-- `AddSubgroup.ProfiniteCompletion 𝒩` is totally disconnected for every family `𝒩`. -/
instance instTotallyDisconnectedSpaceProfiniteCompletion (𝒩 : Set (AddSubgroup G)) :
    TotallyDisconnectedSpace (ProfiniteCompletion 𝒩) :=
  ⟨fun s _ hs x hx y hy ↦ by
    have htd : TotallyDisconnectedSpace
        (Topology.DirectedInverseLimit (fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1)
          profiniteBond) :=
      inferInstanceAs (TotallyDisconnectedSpace
        (Topology.DirectedInverseLimitSet (fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1)
          profiniteBond))
    have himg : IsPreconnected (ProfiniteCompletion.toLimit '' s) :=
      hs.image ProfiniteCompletion.toLimit (toLimitHomeomorph 𝒩).continuous.continuousOn
    exact toLimit_injective 𝒩
      (htd.isTotallyDisconnected_univ _ (Set.subset_univ _) himg
        (Set.mem_image_of_mem ProfiniteCompletion.toLimit hx)
        (Set.mem_image_of_mem ProfiniteCompletion.toLimit hy))⟩

/-- Coordinatewise additive commutative group structure on `AddSubgroup.ProfiniteCompletion 𝒩`. -/
instance instAddCommGroupProfiniteCompletion (𝒩 : Set (AddSubgroup G)) :
    AddCommGroup (ProfiniteCompletion 𝒩) where
  zero := ⟨⟨0, by intro _ _ h; exact map_zero (transitionHom h)⟩⟩
  add x y := ⟨⟨x.toLimit.1 + y.toLimit.1, by
    intro _ _ h
    exact (map_add (transitionHom h) _ _).trans
      (congrArg₂ (· + ·) (x.toLimit.2 h) (y.toLimit.2 h))⟩⟩
  neg x := ⟨⟨-x.toLimit.1, by
    intro _ _ h
    exact (map_neg (transitionHom h) _).trans (congrArg Neg.neg (x.toLimit.2 h))⟩⟩
  sub x y := ⟨⟨x.toLimit.1 - y.toLimit.1, by
    intro _ _ h
    exact (map_sub (transitionHom h) _ _).trans
      (congrArg₂ (· - ·) (x.toLimit.2 h) (y.toLimit.2 h))⟩⟩
  nsmul n x := ⟨⟨n • x.toLimit.1, by
    intro _ _ h
    exact (map_nsmul (transitionHom h) _ _).trans (congrArg (n • ·) (x.toLimit.2 h))⟩⟩
  zsmul n x := ⟨⟨n • x.toLimit.1, by
    intro _ _ h
    exact (map_zsmul (transitionHom h) _ _).trans (congrArg (n • ·) (x.toLimit.2 h))⟩⟩
  add_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    exact congrArg ProfiniteCompletion.mk (Subtype.ext (add_assoc a.1 b.1 c.1))
  zero_add a := by
    rcases a with ⟨a⟩; exact congrArg ProfiniteCompletion.mk (Subtype.ext (zero_add a.1))
  add_zero a := by
    rcases a with ⟨a⟩; exact congrArg ProfiniteCompletion.mk (Subtype.ext (add_zero a.1))
  neg_add_cancel a := by
    rcases a with ⟨a⟩; exact congrArg ProfiniteCompletion.mk (Subtype.ext (neg_add_cancel a.1))
  add_comm a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    exact congrArg ProfiniteCompletion.mk (Subtype.ext (add_comm a.1 b.1))
  sub_eq_add_neg a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    exact congrArg ProfiniteCompletion.mk (Subtype.ext (sub_eq_add_neg a.1 b.1))
  nsmul_zero a := by
    rcases a with ⟨a⟩; exact congrArg ProfiniteCompletion.mk (Subtype.ext (zero_smul ℕ a.1))
  nsmul_succ n a := by
    rcases a with ⟨a⟩; exact congrArg ProfiniteCompletion.mk (Subtype.ext (succ_nsmul a.1 n))
  zsmul_zero' a := by
    rcases a with ⟨a⟩; exact congrArg ProfiniteCompletion.mk (Subtype.ext (zero_smul ℤ a.1))
  zsmul_succ' n a := by
    rcases a with ⟨a⟩
    exact congrArg ProfiniteCompletion.mk (Subtype.ext (SubNegMonoid.zsmul_succ' n a.1))
  zsmul_neg' n a := by
    rcases a with ⟨a⟩
    exact congrArg ProfiniteCompletion.mk (Subtype.ext (SubNegMonoid.zsmul_neg' n a.1))

/-- `AddSubgroup.ProfiniteCompletion 𝒩` is a nonempty inhabited group. -/
instance instInhabitedProfiniteCompletion (𝒩 : Set (AddSubgroup G)) :
    Inhabited (ProfiniteCompletion 𝒩) := ⟨0⟩

private theorem isInducing_toLimit_val (𝒩 : Set (AddSubgroup G)) :
    Topology.IsInducing (fun x : ProfiniteCompletion 𝒩 ↦ x.toLimit.1) :=
  Topology.DirectedInverseLimit.isInducing_val.comp (toLimitHomeomorph 𝒩).isInducing

/-- `AddSubgroup.ProfiniteCompletion 𝒩` is a topological additive group. -/
instance instIsTopologicalAddGroupProfiniteCompletion (𝒩 : Set (AddSubgroup G)) :
    IsTopologicalAddGroup (ProfiniteCompletion 𝒩) where
  continuous_add := by
    refine (isInducing_toLimit_val 𝒩).continuous_iff.mpr ?_
    change Continuous ((fun p :
        (∀ γ : 𝒩ᵒᵈ, ProfiniteQuotient (OrderDual.ofDual γ).1) ×
        (∀ γ : 𝒩ᵒᵈ, ProfiniteQuotient (OrderDual.ofDual γ).1) ↦ p.1 + p.2) ∘
      Prod.map (fun x : ProfiniteCompletion 𝒩 ↦ x.toLimit.1)
        (fun x : ProfiniteCompletion 𝒩 ↦ x.toLimit.1))
    exact continuous_add.comp
      ((isInducing_toLimit_val 𝒩).continuous.prodMap (isInducing_toLimit_val 𝒩).continuous)
  continuous_neg := by
    refine (isInducing_toLimit_val 𝒩).continuous_iff.mpr ?_
    change Continuous ((fun a : ∀ γ : 𝒩ᵒᵈ, ProfiniteQuotient (OrderDual.ofDual γ).1 ↦ -a) ∘
      (fun x : ProfiniteCompletion 𝒩 ↦ x.toLimit.1))
    exact continuous_neg.comp (isInducing_toLimit_val 𝒩).continuous

/-- Whenever every subgroup in `𝒩` has finite index in `G`, `ProfiniteCompletion 𝒩` is compact. -/
theorem compactSpace_profiniteCompletion_of_forall_finiteIndex {𝒩 : Set (AddSubgroup G)}
    (hfin : ∀ N ∈ 𝒩, N.FiniteIndex) : CompactSpace (ProfiniteCompletion 𝒩) := by
  have : ∀ γ : 𝒩ᵒᵈ, CompactSpace (ProfiniteQuotient (OrderDual.ofDual γ).1) := fun γ ↦ by
    have : (OrderDual.ofDual γ).1.FiniteIndex := hfin (OrderDual.ofDual γ).1 (OrderDual.ofDual γ).2
    infer_instance
  have : CompactSpace
      (Topology.DirectedInverseLimit (fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1)
        profiniteBond) :=
    Topology.compactSpace_directedInverseLimit
      (P := fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1) (f := profiniteBond)
      fun _ _ _ ↦ continuous_of_discreteTopology
  exact (toLimitHomeomorph 𝒩).symm.compactSpace

/-- For any filtered finite-index subgroup family `𝒩`, `ProfiniteCompletion 𝒩` is compact. -/
theorem compactSpace_profiniteCompletion {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) : CompactSpace (ProfiniteCompletion 𝒩) :=
  compactSpace_profiniteCompletion_of_forall_finiteIndex fun _ hN ↦ h𝒩.finiteIndex hN

/-- Coordinate projection homomorphism $\varphi_N : \mathcal{K}_{\mathcal{N}}(G) \to G / N$. -/
def projHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩) :
    ProfiniteCompletion 𝒩 →+ G ⧸ N where
  toFun x := x.toLimit.1 (OrderDual.toDual ⟨N, hN⟩)
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Two elements of `ProfiniteCompletion 𝒩` are equal iff all `projHom` coordinates agree. -/
@[ext]
theorem ProfiniteCompletion.ext {𝒩 : Set (AddSubgroup G)} {x y : ProfiniteCompletion 𝒩}
    (h : ∀ ⦃N : AddSubgroup G⦄ (hN : N ∈ 𝒩), projHom hN x = projHom hN y) : x = y := by
  exact toLimit_injective 𝒩 (Topology.DirectedInverseLimit.ext fun γ ↦ h (OrderDual.ofDual γ).2)

/-- The relative profinite completion over the singleton `{⊤}` is subsingleton. -/
theorem subsingleton_profiniteCompletion_singleton_top :
    Subsingleton (ProfiniteCompletion ({⊤} : Set (AddSubgroup G))) :=
  ⟨fun _ _ ↦ ProfiniteCompletion.ext fun N hN ↦ by
    rw [Set.mem_singleton_iff] at hN; subst hN
    exact @Subsingleton.elim _ QuotientAddGroup.subsingleton_quotient_top _ _⟩

/-- Coherence $\varphi_{NM}(\varphi_N(x)) = \varphi_M(x)$ whenever $N \le M$ in `𝒩`. -/
@[simp]
theorem transitionHom_projHom {𝒩 : Set (AddSubgroup G)} {N M : AddSubgroup G}
    (hN : N ∈ 𝒩) (hM : M ∈ 𝒩) (hle : N ≤ M) (x : ProfiniteCompletion 𝒩) :
    transitionHom hle (projHom hN x) = projHom hM x := by
  exact x.toLimit.2 (γ₁ := OrderDual.toDual ⟨M, hM⟩) (γ₂ := OrderDual.toDual ⟨N, hN⟩) hle

/-- Every preimage along `projHom hN` is open in `ProfiniteCompletion 𝒩`. -/
theorem isOpen_preimage_projHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩)
    (S : Set (G ⧸ N)) : IsOpen (projHom hN ⁻¹' S) := by
  let γ₀ : 𝒩ᵒᵈ := OrderDual.toDual ⟨N, hN⟩
  let T : Set (ProfiniteQuotient (OrderDual.ofDual γ₀).1) := S
  have hcont : Continuous (fun x : ProfiniteCompletion 𝒩 ↦ x.toLimit.1 γ₀) :=
    (continuous_apply γ₀).comp (isInducing_toLimit_val 𝒩).continuous
  exact (isOpen_discrete T).preimage hcont

/-- `projHom hN` is continuous into `G ⧸ N` equipped with any topology. -/
theorem continuous_projHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩)
    [TopologicalSpace (G ⧸ N)] : Continuous (projHom hN) :=
  continuous_def.mpr fun S _ ↦ isOpen_preimage_projHom hN S

/-- The kernel of `projHom hN` is an open subgroup of `ProfiniteCompletion 𝒩`. -/
theorem isOpen_ker_projHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩) :
    IsOpen ((projHom hN).ker : Set (ProfiniteCompletion 𝒩)) :=
  isOpen_preimage_projHom hN {0}

/-- The kernel of `projHom hN` is a closed subgroup of `ProfiniteCompletion 𝒩`. -/
theorem isClosed_ker_projHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩) :
    IsClosed ((projHom hN).ker : Set (ProfiniteCompletion 𝒩)) := by
  change IsClosed (projHom hN ⁻¹' {(0 : G ⧸ N)})
  rw [← isOpen_compl_iff, ← Set.preimage_compl]
  exact isOpen_preimage_projHom hN ({(0 : G ⧸ N)}ᶜ)

/-- Universal coherent lift from an arbitrary type `X` into `ProfiniteCompletion 𝒩` induced by a
compatible family of maps `φ hN : X → G ⧸ N` (`N ∈ 𝒩`). -/
def ProfiniteCompletion.liftFun {X : Type*} {𝒩 : Set (AddSubgroup G)}
    (φ : ∀ ⦃N : AddSubgroup G⦄, N ∈ 𝒩 → X → G ⧸ N)
    (hφ : ∀ ⦃N M : AddSubgroup G⦄ (hN : N ∈ 𝒩) (hM : M ∈ 𝒩) (hle : N ≤ M) (x : X),
      transitionHom hle (φ hN x) = φ hM x) :
    X → ProfiniteCompletion 𝒩 :=
  fun x ↦ ⟨Topology.DirectedInverseLimit.lift
    (P := fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1) (f := profiniteBond)
    (fun γ y ↦ (φ (OrderDual.ofDual γ).2 y : ProfiniteQuotient (OrderDual.ofDual γ).1))
    (fun γ₁ γ₂ h y ↦ hφ (OrderDual.ofDual γ₂).2 (OrderDual.ofDual γ₁).2 h y) x⟩

@[simp, grind =]
theorem ProfiniteCompletion.projHom_liftFun {X : Type*} {𝒩 : Set (AddSubgroup G)}
    (φ : ∀ ⦃N : AddSubgroup G⦄, N ∈ 𝒩 → X → G ⧸ N)
    (hφ : ∀ ⦃N M : AddSubgroup G⦄ (hN : N ∈ 𝒩) (hM : M ∈ 𝒩) (hle : N ≤ M) (x : X),
      transitionHom hle (φ hN x) = φ hM x)
    {N : AddSubgroup G} (hN : N ∈ 𝒩) (x : X) :
    projHom hN (ProfiniteCompletion.liftFun φ hφ x) = φ hN x := by rfl

/-- Continuity criterion for `ProfiniteCompletion.liftFun`: if every preimage of a subset of
`G ⧸ N` under `φ hN` is open in `X`, then `ProfiniteCompletion.liftFun φ hφ` is continuous. -/
theorem ProfiniteCompletion.continuous_liftFun {X : Type*} [TopologicalSpace X]
    {𝒩 : Set (AddSubgroup G)}
    (φ : ∀ ⦃N : AddSubgroup G⦄, N ∈ 𝒩 → X → G ⧸ N)
    (hφ : ∀ ⦃N M : AddSubgroup G⦄ (hN : N ∈ 𝒩) (hM : M ∈ 𝒩) (hle : N ≤ M) (x : X),
      transitionHom hle (φ hN x) = φ hM x)
    (hopen : ∀ ⦃N : AddSubgroup G⦄ (hN : N ∈ 𝒩) (S : Set (G ⧸ N)), IsOpen (φ hN ⁻¹' S)) :
    Continuous (ProfiniteCompletion.liftFun φ hφ) := by
  refine continuous_induced_rng.mpr ?_
  exact Topology.DirectedInverseLimit.continuous_lift
    (P := fun γ : 𝒩ᵒᵈ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1) (f := profiniteBond)
    (fun γ y ↦ (φ (OrderDual.ofDual γ).2 y : ProfiniteQuotient (OrderDual.ofDual γ).1))
    (fun γ₁ γ₂ h y ↦ hφ (OrderDual.ofDual γ₂).2 (OrderDual.ofDual γ₁).2 h y)
    fun γ ↦ continuous_def.mpr fun S _ ↦ hopen (OrderDual.ofDual γ).2 S

/-- Canonical completion homomorphism $\iota_{\mathcal{N}} : G \to \mathcal{K}_{\mathcal{N}}(G)$
sending `x : G` to the constant coset thread `([x]_N)_{N ∈ 𝒩}`. -/
def iotaHom (𝒩 : Set (AddSubgroup G)) : G →+ ProfiniteCompletion 𝒩 where
  toFun := ProfiniteCompletion.liftFun (fun N _ x ↦ QuotientAddGroup.mk' N x)
    (fun _ _ _ _ hle x ↦ transitionHom_mk hle x)
  map_zero' := by ext N hN; simp
  map_add' x y := by ext N hN; simp

@[simp, grind =]
theorem projHom_iotaHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩) (x : G) :
    projHom hN (iotaHom 𝒩 x) = QuotientAddGroup.mk' N x := by rfl

/-- Every coordinate projection `projHom hN : ProfiniteCompletion 𝒩 →+ G ⧸ N` is surjective. -/
theorem projHom_surjective {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩) :
    Function.Surjective (projHom hN) := fun q ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N q
  exact ⟨iotaHom 𝒩 x, projHom_iotaHom hN x⟩

/-- `iotaHom 𝒩` is continuous with respect to `profiniteTopology 𝒩` on `G`. -/
theorem continuous_iotaHom (𝒩 : Set (AddSubgroup G)) :
    @Continuous G (ProfiniteCompletion 𝒩) (profiniteTopology 𝒩) _ (iotaHom 𝒩) :=
  @ProfiniteCompletion.continuous_liftFun G _ G (profiniteTopology 𝒩) 𝒩
    (fun N _ x ↦ QuotientAddGroup.mk' N x) (fun _ _ _ _ hle x ↦ transitionHom_mk hle x)
    fun N hN S ↦ by
      have hcont := @continuous_quotientAddGroup_mk_of_mem_profiniteTopology G _ 𝒩 N hN
        (instTopologicalSpaceProfiniteQuotient N) (instDiscreteTopologyProfiniteQuotient N)
      exact @IsOpen.preimage G (ProfiniteQuotient N) (profiniteTopology 𝒩) _ _ hcont S trivial

/-- When `𝒩` is a filtered finite-index subgroup family, the kernels `(projHom N.2).ker` (`N : 𝒩`)
form a neighborhood basis of `0` in `ProfiniteCompletion 𝒩`. -/
theorem nhds_zero_hasBasis_ker_projHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) :
    Filter.HasBasis (nhds (0 : ProfiniteCompletion 𝒩)) (fun _ : 𝒩 ↦ True)
      (fun N ↦ ((projHom N.2).ker : Set (ProfiniteCompletion 𝒩))) := by
  rw [Filter.hasBasis_iff]
  refine fun W ↦ ⟨fun hW ↦ ?_, fun ⟨N, _, hsub⟩ ↦
    Filter.mem_of_superset ((isOpen_ker_projHom N.2).mem_nhds (zero_mem _)) hsub⟩
  have hcomap : W ∈ Filter.comap (fun x : ProfiniteCompletion 𝒩 ↦ x.toLimit.1)
      (nhds (0 : ∀ γ : 𝒩ᵒᵈ, ProfiniteQuotient (OrderDual.ofDual γ).1)) := by
    rw [(isInducing_toLimit_val 𝒩).nhds_eq_comap (0 : ProfiniteCompletion 𝒩)] at hW
    exact hW
  obtain ⟨W', hW', hsub⟩ := Filter.mem_comap.mp hcomap
  rw [nhds_pi, Filter.mem_pi] at hW'
  obtain ⟨I, hIfin, t, ht, hIt⟩ := hW'
  classical
  let s : Finset (AddSubgroup G) := hIfin.toFinset.image fun γ ↦ (OrderDual.ofDual γ).1
  have hs : (↑s : Set (AddSubgroup G)) ⊆ 𝒩 := fun N hN ↦ by
    rcases Finset.mem_image.mp hN with ⟨γ, _, rfl⟩; exact (OrderDual.ofDual γ).2
  obtain ⟨M, hM, hle⟩ := h𝒩.exists_le_finset s hs
  refine ⟨⟨M, hM⟩, trivial, fun u hu ↦ hsub (hIt fun γ hγ ↦ ?_)⟩
  have hMγ : M ≤ (OrderDual.ofDual γ).1 :=
    hle (OrderDual.ofDual γ).1 (Finset.mem_image_of_mem _ (hIfin.mem_toFinset.mpr hγ))
  have hu0 : u.toLimit.1 γ = 0 := by
    have hproj : projHom (OrderDual.ofDual γ).2 u = 0 := by
      rw [← transitionHom_projHom hM (OrderDual.ofDual γ).2 hMγ u,
        AddMonoidHom.mem_ker.mp hu, map_zero]
    exact hproj
  dsimp only
  rw [hu0]
  exact mem_of_mem_nhds (ht γ)

/-- When `𝒩` is a filtered finite-index subgroup family, `iotaHom 𝒩` has dense image in
`ProfiniteCompletion 𝒩`. -/
theorem denseRange_iotaHom {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩) :
    DenseRange (iotaHom 𝒩) := by
  intro u
  have hbasis : Filter.HasBasis (nhds u) (fun _ : 𝒩 ↦ True)
      (fun N ↦ (u + ·) '' ((projHom N.2).ker : Set (ProfiniteCompletion 𝒩))) := by
    rw [← map_add_left_nhds_zero u]; exact (nhds_zero_hasBasis_ker_projHom h𝒩).map (u + ·)
  rw [mem_closure_iff_nhds_basis hbasis]
  rintro ⟨N, hN⟩ -
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective N (projHom hN u)
  refine ⟨iotaHom 𝒩 x, ⟨x, rfl⟩, ⟨iotaHom 𝒩 x - u, ?_, add_sub_cancel u (iotaHom 𝒩 x)⟩⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, projHom_iotaHom, hx, sub_self]

/-- The kernel of `iotaHom 𝒩` equals `⨅ N ∈ 𝒩, N`. -/
theorem ker_iotaHom (𝒩 : Set (AddSubgroup G)) : (iotaHom 𝒩).ker = ⨅ N ∈ 𝒩, N := by
  ext x
  simp only [AddMonoidHom.mem_ker, ProfiniteCompletion.ext_iff, projHom_iotaHom, map_zero,
    AddSubgroup.mem_iInf]
  exact forall₂_congr fun N _ ↦ QuotientAddGroup.eq_zero_iff x

/-- `iotaHom 𝒩` is injective if and only if `⨅ N ∈ 𝒩, N = ⊥`. -/
theorem injective_iotaHom_iff {𝒩 : Set (AddSubgroup G)} :
    Function.Injective (iotaHom 𝒩) ↔ (⨅ N ∈ 𝒩, N : AddSubgroup G) = ⊥ := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ker_iotaHom]

end RelativeCompletion

section CofinalityIsomorphism

variable {G : Type u} [AddCommGroup G]

/-- When `𝒩` is a filtered finite-index subgroup family, `𝒩ᵒᵈ` is upward-directed. -/
theorem isDirected_orderDual {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) : IsDirected 𝒩ᵒᵈ (· ≤ ·) :=
  ⟨fun γ₁ γ₂ ↦ by
    obtain ⟨N₃, hN₃, hle⟩ := h𝒩.directed (OrderDual.ofDual γ₁).2 (OrderDual.ofDual γ₂).2
    exact ⟨OrderDual.toDual ⟨N₃, hN₃⟩, hle.trans inf_le_left, hle.trans inf_le_right⟩⟩

/-- Explicit cofinality topological group isomorphism
$\Theta_{\mathcal{N}\mathcal{M}} : \mathcal{K}_{\mathcal{N}}(G) \xrightarrow{\sim}
\mathcal{K}_{\mathcal{M}}(G)$ for a filtered finite-index family `𝒩` and cofinal subfamily `ℳ`,
given in the forward direction by forgetting coordinates outside `ℳ`. -/
noncomputable def cofinalCompletionEquiv {ℳ 𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) (hcof : IsCofinalIn ℳ 𝒩) :
    ProfiniteCompletion 𝒩 ≃ₜ+ ProfiniteCompletion ℳ :=
  let _ : IsDirected 𝒩ᵒᵈ (· ≤ ·) := isDirected_orderDual h𝒩
  let P : 𝒩ᵒᵈ → Type u := fun γ ↦ ProfiniteQuotient (OrderDual.ofDual γ).1
  let Q : ℳᵒᵈ → Type u := fun m ↦ ProfiniteQuotient (OrderDual.ofDual m).1
  let Γ' : Set 𝒩ᵒᵈ := { γ : 𝒩ᵒᵈ | (OrderDual.ofDual γ).1 ∈ ℳ }
  have h_cof : ∀ γ : 𝒩ᵒᵈ, ∃ γ' ∈ Γ', γ ≤ γ' := fun γ ↦ by
    obtain ⟨M, hM, hle⟩ := hcof.exists_le (OrderDual.ofDual γ).2
    exact ⟨OrderDual.toDual ⟨M, hcof.subset hM⟩, hM, hle⟩
  have hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : 𝒩ᵒᵈ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (q : P γ₃),
      profiniteBond (h₁₂.trans h₂₃) q = profiniteBond h₁₂ (profiniteBond h₂₃ q) :=
    fun ⦃_ _ _⦄ h₁₂ h₂₃ q ↦ (transitionHom_comp_apply h₂₃ h₁₂ q).symm
  have hf_cont : ∀ ⦃γ₁ γ₂ : 𝒩ᵒᵈ⦄ (h : γ₁ ≤ γ₂), Continuous (profiniteBond (𝒩 := 𝒩) h) :=
    fun _ _ _ ↦ continuous_of_discreteTopology
  let h1 : Topology.DirectedInverseLimit P profiniteBond ≃ₜ
      Topology.DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.1) (fun ⦃_ _⦄ h ↦ profiniteBond h) :=
    Topology.DirectedInverseLimit.cofinalHomeomorph (P := P) (f := profiniteBond) (Γ' := Γ')
      h_cof hf_comp hf_cont
  let toIdx : ℳᵒᵈ → Γ' := fun m ↦
    ⟨OrderDual.toDual ⟨(OrderDual.ofDual m).1, hcof.subset (OrderDual.ofDual m).2⟩,
      (OrderDual.ofDual m).2⟩
  let fromIdx : Γ' → ℳᵒᵈ := fun γ' ↦ OrderDual.toDual ⟨(OrderDual.ofDual γ'.1).1, γ'.2⟩
  let h2 : Topology.DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.1) (fun ⦃_ _⦄ h ↦ profiniteBond h) ≃ₜ
      Topology.DirectedInverseLimit Q profiniteBond :=
    { toFun := fun y ↦ ⟨fun m ↦ y.1 (toIdx m),
        fun m₁ m₂ h ↦ y.2 (γ₁ := toIdx m₁) (γ₂ := toIdx m₂) h⟩
      invFun := fun z ↦ ⟨fun γ' ↦ z.1 (fromIdx γ'),
        fun γ'₁ γ'₂ h ↦ z.2 (γ₁ := fromIdx γ'₁) (γ₂ := fromIdx γ'₂) h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_pi fun m ↦ Topology.DirectedInverseLimit.continuous_proj
        (P := fun γ' : Γ' ↦ P γ'.1) (f := fun ⦃_ _⦄ h ↦ profiniteBond h) (toIdx m)).subtype_mk _
      continuous_invFun := (continuous_pi fun γ' ↦ Topology.DirectedInverseLimit.continuous_proj
        (P := Q) (f := profiniteBond) (fromIdx γ')).subtype_mk _ }
  let hHomeo : ProfiniteCompletion 𝒩 ≃ₜ ProfiniteCompletion ℳ :=
    ((toLimitHomeomorph 𝒩).trans (h1.trans h2)).trans (toLimitHomeomorph ℳ).symm
  ContinuousAddEquiv.mk' hHomeo fun x y ↦ by cases x; cases y; rfl

/-- `cofinalCompletionEquiv` acts by forgetting coordinates outside `ℳ`. -/
@[simp]
theorem projHom_cofinalCompletionEquiv {ℳ 𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) (hcof : IsCofinalIn ℳ 𝒩)
    {M : AddSubgroup G} (hM : M ∈ ℳ) (x : ProfiniteCompletion 𝒩) :
    projHom hM (cofinalCompletionEquiv h𝒩 hcof x) = projHom (hcof.subset hM) x := by
  cases x; rfl

/-- `cofinalCompletionEquiv` commutes with `iotaHom 𝒩` and `iotaHom ℳ`. -/
@[simp]
theorem cofinalCompletionEquiv_iotaHom {ℳ 𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) (hcof : IsCofinalIn ℳ 𝒩) (x : G) :
    cofinalCompletionEquiv h𝒩 hcof (iotaHom 𝒩 x) = iotaHom ℳ x := by
  ext M hM; simp

/-- Inverse compatibility `(cofinalCompletionEquiv h𝒩 hcof).symm ∘ iotaHom ℳ = iotaHom 𝒩`. -/
@[simp]
theorem cofinalCompletionEquiv_symm_iotaHom {ℳ 𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) (hcof : IsCofinalIn ℳ 𝒩) (x : G) :
    (cofinalCompletionEquiv h𝒩 hcof).symm (iotaHom ℳ x) = iotaHom 𝒩 x :=
  (cofinalCompletionEquiv h𝒩 hcof).toHomeomorph.symm_apply_eq.mpr
    (cofinalCompletionEquiv_iotaHom h𝒩 hcof x).symm

/-- Cofinal subgroup families give canonical completion maps with identical kernels. -/
theorem ker_iotaHom_eq_of_isCofinalIn {ℳ 𝒩 : Set (AddSubgroup G)} (hcof : IsCofinalIn ℳ 𝒩) :
    (iotaHom ℳ).ker = (iotaHom 𝒩).ker := by
  rw [ker_iotaHom, ker_iotaHom, hcof.iInf_eq]

/-- Cofinal subgroup families have simultaneously injective or non-injective `iotaHom`. -/
theorem injective_iotaHom_iff_of_isCofinalIn {ℳ 𝒩 : Set (AddSubgroup G)}
    (hcof : IsCofinalIn ℳ 𝒩) :
    Function.Injective (iotaHom ℳ) ↔ Function.Injective (iotaHom 𝒩) := by
  rw [injective_iotaHom_iff, injective_iotaHom_iff, hcof.iInf_eq]

end CofinalityIsomorphism

end AddSubgroup
