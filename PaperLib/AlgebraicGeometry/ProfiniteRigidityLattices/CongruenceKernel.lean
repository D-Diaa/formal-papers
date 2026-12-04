module

public import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Arithmetic Congruence Topologies and the Congruence Kernel

For an abstract group $\Gamma$ and a collection $\mathcal{B}$ of finite-index normal subgroups of
$\Gamma$, this module develops the profinite theory of congruence filter bases, congruence
subgroups, congruence completions, and Serre's congruence kernel:

- Congruence subgroups (`Subgroup.IsCongruenceSubgroupFor`), downward-directed congruence filter
  bases (`Group.IsCongruenceFilterBase`), and the congruence subgroup property
  (`Group.HasCongruenceSubgroupProperty`), together with normal-core reduction to finite-index
  normal subgroups (`Group.hasCongruenceSubgroupProperty_iff_forall_finiteIndexNormalSubgroup`) and
  closure of $\mathcal{B}$-congruence subgroups under upward inclusion and finite intersections.
- The projective-limit diagram (`Group.congruenceDiagram`) and congruence completion
  $\overline{\Gamma}^{\mathcal{B}}$ (`Group.congruenceCompletion`) in `ProfiniteGrp`, coordinate
  projections (`Group.congruenceCoordinateHom`), the canonical group homomorphism
  $\eta_{\Gamma, \mathcal{B}} : \Gamma \to \overline{\Gamma}^{\mathcal{B}}$
  (`Group.congruenceEta`), the continuous comparison homomorphism
  $\pi_{\mathcal{B}} : \widehat{\Gamma} \to \overline{\Gamma}^{\mathcal{B}}$
  (`Group.congruenceComparisonHom`), and the closed normal congruence kernel
  $C(\Gamma, \mathcal{B}) = \ker(\pi_{\mathcal{B}}) \trianglelefteq \widehat{\Gamma}$
  (`Group.congruenceKernel`).
- Density of $\eta_{\Gamma, \mathcal{B}}(\Gamma)$ in $\overline{\Gamma}^{\mathcal{B}}$
  (`Group.denseRange_congruenceEta`), surjectivity of $\pi_{\mathcal{B}}$
  (`Group.congruenceComparisonHom_surjective`), the separatedness criterion
  $\ker(\eta_{\Gamma, \mathcal{B}}) = \bigcap_{N \in \mathcal{B}} N$
  (`Group.congruenceEta_injective_iff`), and the exact equivalence between the congruence subgroup
  property, vanishing of $C(\Gamma, \mathcal{B})$, and bijectivity of $\pi_{\mathcal{B}}$
  (`Group.congruenceKernel_eq_bot_iff_hasCongruenceSubgroupProperty`,
  `Group.congruenceKernel_eq_bot_iff_bijective`, `Group.hasCongruenceSubgroupProperty_tfae`,
  `Group.congruenceCompletionEquivOfCSP`).
- Examples on the infinite cyclic group `Multiplicative ℤ`: the full family `Set.univ` of
  finite-index normal subgroups has trivial congruence kernel, whereas for every prime $p$ the
  $p$-adic congruence filter base `Group.padicCongruenceBase` is separated, fails the congruence
  subgroup property, and has nontrivial congruence kernel.

## Main declarations

- `Subgroup.IsCongruenceSubgroupFor`: predicate that a subgroup $H \le \Gamma$ contains a member of
  $\mathcal{B}$.
- `Group.IsCongruenceFilterBase`: nonempty downward-directed family of finite-index normal
  subgroups of $\Gamma$.
- `Group.HasCongruenceSubgroupProperty`: every finite-index subgroup of $\Gamma$ is a
  $\mathcal{B}$-congruence subgroup.
- `Group.congruenceDiagram`, `Group.congruenceCompletion`, `Group.congruenceCoordinateHom`,
  `Group.congruenceEta`, `Group.congruenceComparisonHom`, `Group.congruenceKernel`: the congruence
  completion $\overline{\Gamma}^{\mathcal{B}}$, its canonical maps, and the congruence kernel
  $C(\Gamma, \mathcal{B})$.
- `Group.denseRange_congruenceEta`, `Group.congruenceComparisonHom_surjective`,
  `Group.congruenceEta_injective_iff`: density, surjectivity, and separatedness for congruence
  completions.
- `Group.congruenceKernel_eq_bot_iff_hasCongruenceSubgroupProperty`,
  `Group.congruenceKernel_eq_bot_iff_bijective`, `Group.hasCongruenceSubgroupProperty_tfae`,
  `Group.congruenceCompletionEquivOfCSP`: Serre's exact vanishing criterion for the congruence
  kernel and the induced topological group isomorphism.
- `Group.intModFiniteIndexNormalSubgroup`, `Group.padicCongruenceBase`,
  `Group.not_hasCongruenceSubgroupProperty_padicCongruenceBase`,
  `Group.congruenceKernel_padicCongruenceBase_ne_bot`,
  `Group.instNontrivialCongruenceKernelPadicCongruenceBase`: $p$-adic congruence filter bases and
  nontrivial congruence-kernel examples on `Multiplicative ℤ`.
-/

public section

open CategoryTheory

universe u

namespace Subgroup

section CongruenceSubgroupBasic

variable {Γ : Type u} [Group Γ]

/-- Given a collection `B` of finite-index normal subgroups of `Γ`, a subgroup `H ≤ Γ` is a
`B`-congruence subgroup if there exists `N ∈ B` such that `N ≤ H`. -/
@[expose]
def IsCongruenceSubgroupFor (B : Set (FiniteIndexNormalSubgroup Γ)) (H : Subgroup Γ) : Prop :=
  ∃ N ∈ B, N.toSubgroup ≤ H

/-- Definitional equality for `Subgroup.IsCongruenceSubgroupFor`. -/
lemma isCongruenceSubgroupFor_def (B : Set (FiniteIndexNormalSubgroup Γ)) (H : Subgroup Γ) :
    H.IsCongruenceSubgroupFor B = ∃ N ∈ B, N.toSubgroup ≤ H :=
  rfl

/-- A subgroup `H ≤ Γ` is a `B`-congruence subgroup if and only if it contains some `N ∈ B`. -/
lemma isCongruenceSubgroupFor_iff {B : Set (FiniteIndexNormalSubgroup Γ)} {H : Subgroup Γ} :
    H.IsCongruenceSubgroupFor B ↔ ∃ N ∈ B, N.toSubgroup ≤ H :=
  Iff.rfl

/-- Every member of `B` is itself a `B`-congruence subgroup of `Γ`. -/
lemma isCongruenceSubgroupFor_of_mem {B : Set (FiniteIndexNormalSubgroup Γ)}
    {N : FiniteIndexNormalSubgroup Γ} (hN : N ∈ B) :
    N.toSubgroup.IsCongruenceSubgroupFor B :=
  ⟨N, hN, le_rfl⟩

/-- The collection of `B`-congruence subgroups of `Γ` is upward closed under inclusion. -/
theorem IsCongruenceSubgroupFor.mono {B : Set (FiniteIndexNormalSubgroup Γ)}
    {H₁ H₂ : Subgroup Γ} (h₁ : H₁.IsCongruenceSubgroupFor B) (hle : H₁ ≤ H₂) :
    H₂.IsCongruenceSubgroupFor B := by
  rcases h₁ with ⟨N, hNB, hNH⟩
  exact ⟨N, hNB, hNH.trans hle⟩

end CongruenceSubgroupBasic

end Subgroup

namespace Group

section FilterBaseAndCSP

variable {Γ : Type u} [Group Γ]

/-- A collection `B` of finite-index normal subgroups of `Γ` is a congruence filter base if `B` is
nonempty and downward directed under inclusion: for all `N₁, N₂ ∈ B`, there exists `N₃ ∈ B` with
`N₃ ≤ N₁ ⊓ N₂`. -/
@[expose]
def IsCongruenceFilterBase (B : Set (FiniteIndexNormalSubgroup Γ)) : Prop :=
  B.Nonempty ∧
    ∀ ⦃N₁ : FiniteIndexNormalSubgroup Γ⦄, N₁ ∈ B →
      ∀ ⦃N₂ : FiniteIndexNormalSubgroup Γ⦄, N₂ ∈ B →
        ∃ N₃ ∈ B, N₃ ≤ N₁ ⊓ N₂

/-- Definitional equality for `Group.IsCongruenceFilterBase`. -/
lemma isCongruenceFilterBase_def (B : Set (FiniteIndexNormalSubgroup Γ)) :
    IsCongruenceFilterBase B =
      (B.Nonempty ∧
        ∀ ⦃N₁ : FiniteIndexNormalSubgroup Γ⦄, N₁ ∈ B →
          ∀ ⦃N₂ : FiniteIndexNormalSubgroup Γ⦄, N₂ ∈ B →
            ∃ N₃ ∈ B, N₃ ≤ N₁ ⊓ N₂) :=
  rfl

/-- A set `B` of finite-index normal subgroups is a congruence filter base if and only if `B` is
nonempty and downward directed under `≤`. -/
lemma isCongruenceFilterBase_iff {B : Set (FiniteIndexNormalSubgroup Γ)} :
    IsCongruenceFilterBase B ↔
      B.Nonempty ∧
        ∀ ⦃N₁ : FiniteIndexNormalSubgroup Γ⦄, N₁ ∈ B →
          ∀ ⦃N₂ : FiniteIndexNormalSubgroup Γ⦄, N₂ ∈ B →
            ∃ N₃ ∈ B, N₃ ≤ N₁ ⊓ N₂ :=
  Iff.rfl

/-- A congruence filter base `B` on `Γ` is nonempty. -/
lemma IsCongruenceFilterBase.nonempty {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) : B.Nonempty :=
  hB.1

/-- Two members of a congruence filter base `B` contain a common member of `B` inside their
intersection. -/
lemma IsCongruenceFilterBase.exists_le_inf {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) {N₁ N₂ : FiniteIndexNormalSubgroup Γ}
    (h₁ : N₁ ∈ B) (h₂ : N₂ ∈ B) : ∃ N₃ ∈ B, N₃ ≤ N₁ ⊓ N₂ :=
  hB.2 h₁ h₂

/-- Any finite subset `s` of a congruence filter base `B` admits a single member `N ∈ B` contained
in every member of `s`. -/
theorem IsCongruenceFilterBase.exists_le_finset_inf {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) (s : Finset ↥B) :
    ∃ N ∈ B, ∀ j ∈ s, N ≤ j.1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨N₀, hN₀⟩ := hB.nonempty
    exact ⟨N₀, hN₀, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N', hN', hs⟩ := ih
    obtain ⟨N, hN, hle⟩ := hB.exists_le_inf a.2 hN'
    refine ⟨N, hN, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hle.trans inf_le_left
    · exact (hle.trans inf_le_right).trans (hs j hjs)

/-- The pair `(Γ, B)` has the congruence subgroup property if every finite-index subgroup `H ≤ Γ`
is a `B`-congruence subgroup. -/
@[expose]
def HasCongruenceSubgroupProperty (B : Set (FiniteIndexNormalSubgroup Γ)) : Prop :=
  ∀ (H : Subgroup Γ) [H.FiniteIndex], H.IsCongruenceSubgroupFor B

/-- Definitional equality for `Group.HasCongruenceSubgroupProperty`. -/
lemma hasCongruenceSubgroupProperty_def (B : Set (FiniteIndexNormalSubgroup Γ)) :
    HasCongruenceSubgroupProperty B =
      ∀ (H : Subgroup Γ) [H.FiniteIndex], H.IsCongruenceSubgroupFor B :=
  rfl

/-- The pair `(Γ, B)` has the congruence subgroup property if and only if every finite-index
subgroup of `Γ` contains a member of `B`. -/
lemma hasCongruenceSubgroupProperty_iff {B : Set (FiniteIndexNormalSubgroup Γ)} :
    HasCongruenceSubgroupProperty B ↔
      ∀ (H : Subgroup Γ) [H.FiniteIndex], ∃ N ∈ B, N.toSubgroup ≤ H :=
  Iff.rfl

/-- Normal-core characterization of the congruence subgroup property in terms of bundled
finite-index normal subgroups: every finite-index subgroup of `Γ` contains a member of `B` if and
only if every `M : FiniteIndexNormalSubgroup Γ` contains a member of `B`. -/
theorem hasCongruenceSubgroupProperty_iff_forall_finiteIndexNormalSubgroup
    {B : Set (FiniteIndexNormalSubgroup Γ)} :
    HasCongruenceSubgroupProperty B ↔
      ∀ M : FiniteIndexNormalSubgroup Γ, ∃ N ∈ B, N ≤ M := by
  constructor
  · intro h M
    exact h M.toSubgroup
  · intro h H hH
    obtain ⟨N, hNB, hNM⟩ := h (FiniteIndexNormalSubgroup.ofSubgroup H.normalCore)
    exact ⟨N, hNB, fun x hx ↦ H.normalCore_le (hNM hx)⟩

/-- Normal-core characterization of the congruence subgroup property in terms of unbundled normal
subgroups: every finite-index subgroup `H ≤ Γ` is a `B`-congruence subgroup if and only if every
finite-index normal subgroup `M ◁ Γ` is a `B`-congruence subgroup. -/
theorem hasCongruenceSubgroupProperty_iff_forall_normal
    {B : Set (FiniteIndexNormalSubgroup Γ)} :
    HasCongruenceSubgroupProperty B ↔
      ∀ (M : Subgroup Γ) [M.Normal] [M.FiniteIndex], M.IsCongruenceSubgroupFor B := by
  rw [hasCongruenceSubgroupProperty_iff_forall_finiteIndexNormalSubgroup]
  exact ⟨fun h M _ _ ↦ h (FiniteIndexNormalSubgroup.ofSubgroup M),
    fun h M ↦ h M.toSubgroup⟩

end FilterBaseAndCSP

end Group

namespace Subgroup

section CongruenceSubgroupClosure

variable {Γ : Type u} [Group Γ]

/-- For any congruence filter base `B` on `Γ`, the full group `⊤ : Subgroup Γ` is a
`B`-congruence subgroup. -/
theorem isCongruenceSubgroupFor_top {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : Group.IsCongruenceFilterBase B) :
    (⊤ : Subgroup Γ).IsCongruenceSubgroupFor B := by
  obtain ⟨N, hNB⟩ := hB.nonempty
  exact ⟨N, hNB, le_top⟩

/-- For any congruence filter base `B` on `Γ`, the binary intersection of two `B`-congruence
subgroups of `Γ` is a `B`-congruence subgroup. -/
theorem IsCongruenceSubgroupFor.inf {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : Group.IsCongruenceFilterBase B) {H₁ H₂ : Subgroup Γ}
    (h₁ : H₁.IsCongruenceSubgroupFor B) (h₂ : H₂.IsCongruenceSubgroupFor B) :
    (H₁ ⊓ H₂).IsCongruenceSubgroupFor B := by
  rcases h₁ with ⟨N₁, hN₁B, hN₁⟩
  rcases h₂ with ⟨N₂, hN₂B, hN₂⟩
  rcases hB.exists_le_inf hN₁B hN₂B with ⟨N₃, hN₃B, hN₃⟩
  exact ⟨N₃, hN₃B,
    le_inf ((SetLike.coe_subset_coe.mpr (hN₃.trans inf_le_left)).trans hN₁)
      ((SetLike.coe_subset_coe.mpr (hN₃.trans inf_le_right)).trans hN₂)⟩

/-- For any congruence filter base `B` on `Γ`, a finite intersection of `B`-congruence subgroups of
`Γ` is a `B`-congruence subgroup. -/
theorem IsCongruenceSubgroupFor.biInf {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : Group.IsCongruenceFilterBase B) {ι : Type*} (s : Finset ι) {H : ι → Subgroup Γ}
    (hs : ∀ i ∈ s, (H i).IsCongruenceSubgroupFor B) :
    (⨅ i ∈ s, H i).IsCongruenceSubgroupFor B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, iInf_of_empty, iInf_top] using isCongruenceSubgroupFor_top hB
  | insert a s _ ih =>
    rw [Finset.iInf_insert]
    exact (hs a (Finset.mem_insert_self a s)).inf hB
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

end CongruenceSubgroupClosure

end Subgroup

namespace Group

section CongruenceCompletionAndKernel

variable {Γ : Type u} [Group Γ]

/-- Viewing `B` as a full poset subcategory of `FiniteIndexNormalSubgroup Γ`, `congruenceDiagram B`
is the diagram of finite quotients `Γ ⧸ N` (`N ∈ B`) in `ProfiniteGrp`. -/
@[expose]
def congruenceDiagram (B : Set (FiniteIndexNormalSubgroup Γ)) : ↥B ⥤ ProfiniteGrp.{u} :=
  (Monotone.functor (f := fun N : ↥B ↦ (N.1 : FiniteIndexNormalSubgroup (GrpCat.of Γ)))
    fun _ _ h ↦ h) ⋙ ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of Γ)

/-- Definitional equality for `Group.congruenceDiagram`. -/
lemma congruenceDiagram_def (B : Set (FiniteIndexNormalSubgroup Γ)) :
    congruenceDiagram B =
      ((Monotone.functor (f := fun N : ↥B ↦ (N.1 : FiniteIndexNormalSubgroup (GrpCat.of Γ)))
        fun _ _ h ↦ h) ⋙ ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of Γ)) :=
  rfl

/-- The `B`-congruence completion $\overline{\Gamma}^{\mathcal{B}} = \varprojlim_{N \in B} \Gamma/N$
as a projective limit in `ProfiniteGrp`. -/
@[expose]
def congruenceCompletion (B : Set (FiniteIndexNormalSubgroup Γ)) : ProfiniteGrp.{u} :=
  ProfiniteGrp.limit (congruenceDiagram B)

/-- Definitional equality for `Group.congruenceCompletion`. -/
lemma congruenceCompletion_def (B : Set (FiniteIndexNormalSubgroup Γ)) :
    congruenceCompletion B = ProfiniteGrp.limit (congruenceDiagram B) :=
  rfl

/-- The coordinate group homomorphism from the `B`-congruence completion of `Γ` onto the finite
quotient `Γ ⧸ N` for `N ∈ B`. -/
@[expose]
def congruenceCoordinateHom (B : Set (FiniteIndexNormalSubgroup Γ)) (N : ↥B) :
    congruenceCompletion B →* Γ ⧸ N.1.toSubgroup := by
  let f := ((ProfiniteGrp.limitCone (congruenceDiagram B)).π.app N).hom.toMonoidHom
  change congruenceCompletion B →* Γ ⧸ N.1.toSubgroup at f
  exact f

/-- Evaluating `Group.congruenceCoordinateHom` at `N ∈ B` extracts the `N`-coordinate in `Γ ⧸ N`. -/
@[simp, grind =]
theorem congruenceCoordinateHom_apply (B : Set (FiniteIndexNormalSubgroup Γ)) (N : ↥B)
    (x : congruenceCompletion B) :
    congruenceCoordinateHom B N x = x.val N :=
  rfl

/-- Each coordinate projection `congruenceCompletion B → Γ ⧸ N` is continuous with respect to the
discrete topology on `Γ ⧸ N`. -/
theorem continuous_congruenceCoordinateHom (B : Set (FiniteIndexNormalSubgroup Γ)) (N : ↥B) :
    @Continuous (congruenceCompletion B) (Γ ⧸ N.1.toSubgroup) inferInstance ⊥
      (congruenceCoordinateHom B N) :=
  ((ProfiniteGrp.limitCone (congruenceDiagram B)).π.app N).hom.continuous_toFun

/-- Two elements of `congruenceCompletion B` are equal if and only if all of their `B`-coordinates
agree. -/
theorem congruenceCompletion_ext {B : Set (FiniteIndexNormalSubgroup Γ)}
    {x y : congruenceCompletion B}
    (h : ∀ N : ↥B, congruenceCoordinateHom B N x = congruenceCoordinateHom B N y) :
    x = y :=
  ProfiniteGrp.limit_ext _ x y h

/-- The canonical group homomorphism $\eta_{\Gamma, B} : \Gamma \to \overline{\Gamma}^B$ sending
`γ` to the compatible family of cosets `(γ mod N)_{N ∈ B}`. -/
@[expose]
def congruenceEta (B : Set (FiniteIndexNormalSubgroup Γ)) : Γ →* congruenceCompletion B where
  toFun γ := ⟨fun _ ↦ QuotientGroup.mk γ, fun _ _ _ ↦ rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional equality for `Group.congruenceEta` on elements. -/
lemma congruenceEta_def (B : Set (FiniteIndexNormalSubgroup Γ)) (γ : Γ) :
    congruenceEta B γ = ⟨fun _ ↦ QuotientGroup.mk γ, fun _ _ _ ↦ rfl⟩ :=
  rfl

/-- For every `N ∈ B` and `γ : Γ`, the `N`-coordinate of `congruenceEta B γ` is the coset of `γ`
modulo `N`. -/
@[simp high, grind =]
theorem congruenceCoordinateHom_congruenceEta (B : Set (FiniteIndexNormalSubgroup Γ))
    (N : ↥B) (γ : Γ) :
    congruenceCoordinateHom B N (congruenceEta B γ) = QuotientGroup.mk γ :=
  rfl

/-- The canonical continuous comparison homomorphism
$\pi_B : \widehat{\Gamma} \to \overline{\Gamma}^B$ projecting a compatible family over all
finite-index normal subgroups onto its `B`-indexed coordinates. -/
@[expose]
def congruenceComparisonHom (B : Set (FiniteIndexNormalSubgroup Γ)) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) →ₜ* congruenceCompletion B where
  toFun x := ⟨fun N ↦ x.val N.1, fun _ _ f ↦ x.property (homOfLE (leOfHom f))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun N ↦ ?_) _
    let instTop : TopologicalSpace (Γ ⧸ N.1.toSubgroup) := ⊥
    exact (TauCeti.ProfiniteCompletion.continuous_coordinateHom Γ N.1).congr
      (TauCeti.ProfiniteCompletion.coordinateHom_apply Γ N.1)

/-- Definitional equality for `Group.congruenceComparisonHom` on elements. -/
lemma congruenceComparisonHom_def (B : Set (FiniteIndexNormalSubgroup Γ))
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :
    congruenceComparisonHom B x =
      ⟨fun N ↦ x.val N.1, fun _ _ f ↦ x.property (homOfLE (leOfHom f))⟩ :=
  rfl

/-- For every `N ∈ B`, the `N`-coordinate of `congruenceComparisonHom B x` coincides with the
`N`-coordinate of `x` in the full profinite completion. -/
@[simp high, grind =]
theorem congruenceCoordinateHom_congruenceComparisonHom
    (B : Set (FiniteIndexNormalSubgroup Γ)) (N : ↥B)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :
    congruenceCoordinateHom B N (congruenceComparisonHom B x) =
      TauCeti.ProfiniteCompletion.coordinateHom Γ N.1 x := by
  rw [congruenceCoordinateHom_apply, TauCeti.ProfiniteCompletion.coordinateHom_apply]
  rfl

/-- The comparison homomorphism `congruenceComparisonHom B` maps the canonical image of `γ : Γ` in
the profinite completion to `congruenceEta B γ`. -/
@[simp, grind =]
theorem congruenceComparisonHom_etaFn (B : Set (FiniteIndexNormalSubgroup Γ)) (γ : Γ) :
    congruenceComparisonHom B (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) γ) =
      congruenceEta B γ :=
  rfl

/-- Compatibility of the comparison homomorphism with the canonical group homomorphisms into the
full profinite completion and the `B`-congruence completion:
$\pi_B \circ \eta_\Gamma = \eta_{\Gamma, B}$. -/
@[simp]
theorem congruenceComparisonHom_comp_eta (B : Set (FiniteIndexNormalSubgroup Γ)) :
    (congruenceComparisonHom B : _ →* congruenceCompletion B).comp
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Γ)).hom = congruenceEta B :=
  rfl

/-- The congruence kernel $C(\Gamma, B) := \ker(\pi_B) \trianglelefteq \widehat{\Gamma}$ of `(Γ, B)`
inside the full profinite completion of `Γ`. -/
@[expose]
def congruenceKernel (B : Set (FiniteIndexNormalSubgroup Γ)) :
    Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :=
  (congruenceComparisonHom B).toMonoidHom.ker

/-- Definitional equality for `Group.congruenceKernel`. -/
lemma congruenceKernel_def (B : Set (FiniteIndexNormalSubgroup Γ)) :
    congruenceKernel B = (congruenceComparisonHom B).toMonoidHom.ker :=
  rfl

/-- An element of the profinite completion lies in `congruenceKernel B` if and only if its image
under `congruenceComparisonHom B` is `1`. -/
@[simp, grind =]
theorem mem_congruenceKernel_iff (B : Set (FiniteIndexNormalSubgroup Γ))
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :
    x ∈ congruenceKernel B ↔ congruenceComparisonHom B x = 1 :=
  Iff.rfl

/-- An element of $\widehat{\Gamma}$ belongs to the congruence kernel `congruenceKernel B` if and
only if its coordinate in `Γ ⧸ N` is trivial for every `N ∈ B`. -/
theorem mem_congruenceKernel_iff_forall_coordinateHom (B : Set (FiniteIndexNormalSubgroup Γ))
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :
    x ∈ congruenceKernel B ↔
      ∀ N ∈ B, TauCeti.ProfiniteCompletion.coordinateHom Γ N x = 1 := by
  rw [mem_congruenceKernel_iff]
  refine ⟨fun hx N hNB ↦ ?_, fun hx ↦ congruenceCompletion_ext fun N ↦ ?_⟩
  · have hN := congrArg (congruenceCoordinateHom B ⟨N, hNB⟩) hx
    rwa [congruenceCoordinateHom_congruenceComparisonHom, map_one] at hN
  · rw [congruenceCoordinateHom_congruenceComparisonHom, map_one]
    exact hx N.1 N.2

/-- The congruence kernel $C(\Gamma, B)$ is a normal subgroup of $\widehat{\Gamma}$. -/
instance instNormalCongruenceKernel (B : Set (FiniteIndexNormalSubgroup Γ)) :
    (congruenceKernel B).Normal :=
  MonoidHom.normal_ker _

/-- The congruence kernel $C(\Gamma, B)$ is a closed subset of $\widehat{\Gamma}$. -/
theorem isClosed_congruenceKernel (B : Set (FiniteIndexNormalSubgroup Γ)) :
    IsClosed
      (congruenceKernel B : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ))) :=
  isClosed_singleton.preimage (congruenceComparisonHom B).continuous_toFun

/-- As a closed subgroup of the profinite group $\widehat{\Gamma}$, the congruence kernel
$C(\Gamma, B)$ is compact (and hence profinite). -/
instance instCompactSpaceCongruenceKernel (B : Set (FiniteIndexNormalSubgroup Γ)) :
    CompactSpace ↥(congruenceKernel B) :=
  isCompact_iff_compactSpace.mp (isClosed_congruenceKernel B).isCompact

end CongruenceCompletionAndKernel

section VanishingCriterion

variable {Γ : Type u} [Group Γ]

/-- For a congruence filter base `B` on `Γ`, the canonical image `congruenceEta B (Γ)` is dense in
the congruence completion `congruenceCompletion B`. -/
theorem denseRange_congruenceEta {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) :
    DenseRange (congruenceEta B) := by
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨y, hy⟩, hyU⟩
  have hy_s : y ∈ s := by
    rw [← hsv] at hyU
    exact hyU
  rcases (isOpen_pi_iff.mp hsO) y hy_s with ⟨J, fJ, hJ1, hJ2⟩
  obtain ⟨N₀, hN₀B, hN₀J⟩ := hB.exists_le_finset_inf J
  let n₀ : ↥B := ⟨N₀, hN₀B⟩
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (congruenceCoordinateHom B n₀ ⟨y, hy⟩)
  refine ⟨congruenceEta B γ, ?_, γ, rfl⟩
  rw [← hsv]
  apply hJ2
  intro j hj
  let f : n₀ ⟶ j := homOfLE (hN₀J j hj)
  have hval : (congruenceEta B γ).val n₀ = y n₀ := hγ
  have heq : (congruenceEta B γ).val j = y j :=
    calc
      (congruenceEta B γ).val j
        = (congruenceDiagram B).map f ((congruenceEta B γ).val n₀) :=
          ((congruenceEta B γ).property f).symm
      _ = (congruenceDiagram B).map f (y n₀) := congrArg _ hval
      _ = y j := hy f
  rw [heq]
  exact (hJ1 j hj).2

/-- For a congruence filter base `B` on `Γ`, the canonical comparison homomorphism
$\pi_B : \widehat{\Gamma} \to \overline{\Gamma}^B$ is surjective. -/
theorem congruenceComparisonHom_surjective {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) :
    Function.Surjective (congruenceComparisonHom B) := by
  refine TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange Γ
    (congruenceComparisonHom B) ?_
  simpa only [congruenceComparisonHom_etaFn] using denseRange_congruenceEta hB

/-- The kernel of $\eta_{\Gamma, B} : \Gamma \to \overline{\Gamma}^B$ is the intersection
$\bigcap_{N \in B} N$. -/
@[simp, grind =]
theorem ker_congruenceEta (B : Set (FiniteIndexNormalSubgroup Γ)) :
    (congruenceEta B).ker = ⨅ N : ↥B, N.1.toSubgroup := by
  ext γ
  rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
  refine ⟨fun h N ↦ ?_, fun h ↦ congruenceCompletion_ext fun N ↦ ?_⟩
  · have hN := congrArg (congruenceCoordinateHom B N) h
    rwa [congruenceCoordinateHom_congruenceEta, map_one, QuotientGroup.eq_one_iff] at hN
  · rw [congruenceCoordinateHom_congruenceEta, map_one, QuotientGroup.eq_one_iff]
    exact h N

/-- The canonical homomorphism $\eta_{\Gamma, B} : \Gamma \to \overline{\Gamma}^B$ is injective if
and only if $\bigcap_{N \in B} N = \{1\}$. -/
theorem congruenceEta_injective_iff {B : Set (FiniteIndexNormalSubgroup Γ)} :
    Function.Injective (congruenceEta B) ↔ (⨅ N : ↥B, N.1.toSubgroup) = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_congruenceEta]

/-- If `(Γ, B)` has the congruence subgroup property, then its congruence kernel vanishes. -/
theorem congruenceKernel_eq_bot_of_hasCongruenceSubgroupProperty
    {B : Set (FiniteIndexNormalSubgroup Γ)} (hcsp : HasCongruenceSubgroupProperty B) :
    congruenceKernel B = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro c hc
  rw [mem_congruenceKernel_iff_forall_coordinateHom] at hc
  refine ProfiniteGrp.limit_ext _ _ _ fun M ↦ ?_
  obtain ⟨N, hNB, hNM⟩ :=
    hasCongruenceSubgroupProperty_iff_forall_finiteIndexNormalSubgroup.mp hcsp M
  have hcN : c.val N = 1 :=
    (TauCeti.ProfiniteCompletion.coordinateHom_apply Γ N c).symm.trans (hc N hNB)
  have hmap := c.property (homOfLE hNM)
  rw [hcN] at hmap
  exact hmap.symm.trans (map_one ((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of Γ)).map
    (homOfLE hNM)).hom)

/-- For a congruence filter base `B` on `Γ`, the congruence kernel vanishes if and only if the
comparison homomorphism $\pi_B : \widehat{\Gamma} \to \overline{\Gamma}^B$ is bijective. -/
theorem congruenceKernel_eq_bot_iff_bijective {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) :
    congruenceKernel B = ⊥ ↔ Function.Bijective (congruenceComparisonHom B) := by
  rw [congruenceKernel_def, MonoidHom.ker_eq_bot_iff]
  exact ⟨fun hinj ↦ ⟨hinj, congruenceComparisonHom_surjective hB⟩, fun h ↦ h.1⟩

/-- **Exact vanishing criterion for the congruence kernel.** For a congruence filter base `B` on
`Γ`, the congruence kernel $C(\Gamma, B)$ vanishes if and only if `(Γ, B)` has the congruence
subgroup property. -/
theorem congruenceKernel_eq_bot_iff_hasCongruenceSubgroupProperty
    {B : Set (FiniteIndexNormalSubgroup Γ)} (hB : IsCongruenceFilterBase B) :
    congruenceKernel B = ⊥ ↔ HasCongruenceSubgroupProperty B := by
  refine ⟨fun hker ↦ ?_, congruenceKernel_eq_bot_of_hasCongruenceSubgroupProperty⟩
  rw [hasCongruenceSubgroupProperty_iff_forall_finiteIndexNormalSubgroup]
  intro M
  have hbij : Function.Bijective (congruenceComparisonHom B) :=
    (congruenceKernel_eq_bot_iff_bijective hB).mp hker
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (congruenceComparisonHom B) hbij)
    (congruenceComparisonHom B).continuous_toFun
  let UM : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :=
    TauCeti.ProfiniteCompletion.coordinateHom Γ M ⁻¹' {1}
  have hUM_open : IsOpen UM :=
    @Continuous.isOpen_preimage _ _ _ ⊥ _
      (TauCeti.ProfiniteCompletion.continuous_coordinateHom Γ M) {1} trivial
  have h1_UM : (1 : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) ∈ UM :=
    map_one (TauCeti.ProfiniteCompletion.coordinateHom Γ M)
  have hW_open : IsOpen (e '' UM) := e.isOpenMap UM hUM_open
  have h1_W : (1 : congruenceCompletion B) ∈ e '' UM :=
    ⟨1, h1_UM, map_one (congruenceComparisonHom B)⟩
  rcases isOpen_induced_iff.mp hW_open with ⟨s, hsO, hsv⟩
  have h1_s : (1 : congruenceCompletion B).val ∈ s := by
    rw [← hsv] at h1_W
    exact h1_W
  rcases (isOpen_pi_iff.mp hsO) _ h1_s with ⟨J, fJ, hJ1, hJ2⟩
  obtain ⟨N₀, hN₀B, hN₀J⟩ := hB.exists_le_finset_inf J
  refine ⟨N₀, hN₀B, fun γ hγ ↦ ?_⟩
  have hηW : congruenceEta B γ ∈ e '' UM := by
    rw [← hsv]
    apply hJ2
    intro j hj
    have hγj : (congruenceEta B γ).val j = (1 : congruenceCompletion B).val j := by
      change (QuotientGroup.mk γ : Γ ⧸ j.1.toSubgroup) = 1
      exact (QuotientGroup.eq_one_iff γ).mpr (hN₀J j hj hγ)
    rw [hγj]
    exact (hJ1 j hj).2
  rcases hηW with ⟨x, hxUM, hx_eq⟩
  have hx_eta : x = ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) γ := by
    apply hbij.1
    calc
      congruenceComparisonHom B x = e x := rfl
      _ = congruenceEta B γ := hx_eq
      _ = congruenceComparisonHom B (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) γ) :=
        (congruenceComparisonHom_etaFn B γ).symm
  rw [hx_eta] at hxUM
  have hcoord : TauCeti.ProfiniteCompletion.coordinateHom Γ M
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) γ) = 1 := hxUM
  rwa [TauCeti.ProfiniteCompletion.coordinateHom_etaFn, QuotientGroup.eq_one_iff] at hcoord

/-- For a congruence filter base `B` on `Γ`, `(Γ, B)` has the congruence subgroup property if and
only if the comparison homomorphism $\pi_B : \widehat{\Gamma} \to \overline{\Gamma}^B$ is
bijective. -/
theorem hasCongruenceSubgroupProperty_iff_bijective {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) :
    HasCongruenceSubgroupProperty B ↔ Function.Bijective (congruenceComparisonHom B) :=
  (congruenceKernel_eq_bot_iff_hasCongruenceSubgroupProperty hB).symm.trans
    (congruenceKernel_eq_bot_iff_bijective hB)

/-- Three-way equivalence (`List.TFAE`) for a congruence filter base `B` on `Γ`:
(a) `(Γ, B)` has the congruence subgroup property;
(b) the congruence kernel $C(\Gamma, B)$ vanishes;
(c) the comparison map $\pi_B : \widehat{\Gamma} \to \overline{\Gamma}^B$ is bijective. -/
theorem hasCongruenceSubgroupProperty_tfae {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) :
    List.TFAE [
      HasCongruenceSubgroupProperty B,
      congruenceKernel B = ⊥,
      Function.Bijective (congruenceComparisonHom B)] := by
  tfae_have 1 ↔ 2 := (congruenceKernel_eq_bot_iff_hasCongruenceSubgroupProperty hB).symm
  tfae_have 2 ↔ 3 := congruenceKernel_eq_bot_iff_bijective hB
  tfae_finish

/-- When `B` is a congruence filter base on `Γ` satisfying `HasCongruenceSubgroupProperty B`, the
comparison map $\pi_B$ upgrades to an isomorphism of topological groups
$\widehat{\Gamma} \simeq_{\mathrm{top}} \overline{\Gamma}^B$. -/
@[expose]
noncomputable def congruenceCompletionEquivOfCSP {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) (hcsp : HasCongruenceSubgroupProperty B) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) ≃ₜ* congruenceCompletion B :=
  { Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (congruenceComparisonHom B)
        ((hasCongruenceSubgroupProperty_iff_bijective hB).mp hcsp))
      (congruenceComparisonHom B).continuous_toFun with
    map_mul' := map_mul (congruenceComparisonHom B) }

/-- Definitional equality for `Group.congruenceCompletionEquivOfCSP` on elements. -/
lemma congruenceCompletionEquivOfCSP_def {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) (hcsp : HasCongruenceSubgroupProperty B)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :
    congruenceCompletionEquivOfCSP hB hcsp x = congruenceComparisonHom B x :=
  rfl

/-- Evaluating `congruenceCompletionEquivOfCSP hB hcsp` at `x` agrees with
`congruenceComparisonHom B x`. -/
@[simp, grind =]
theorem congruenceCompletionEquivOfCSP_apply {B : Set (FiniteIndexNormalSubgroup Γ)}
    (hB : IsCongruenceFilterBase B) (hcsp : HasCongruenceSubgroupProperty B)
    (x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :
    congruenceCompletionEquivOfCSP hB hcsp x = congruenceComparisonHom B x :=
  rfl

/-- Applying `congruenceComparisonHom B` to `(congruenceCompletionEquivOfCSP hB hcsp).symm y`
recovers `y`. -/
@[simp, grind =]
theorem congruenceComparisonHom_congruenceCompletionEquivOfCSP_symm
    {B : Set (FiniteIndexNormalSubgroup Γ)} (hB : IsCongruenceFilterBase B)
    (hcsp : HasCongruenceSubgroupProperty B) (y : congruenceCompletion B) :
    congruenceComparisonHom B ((congruenceCompletionEquivOfCSP hB hcsp).symm y) = y :=
  (congruenceCompletionEquivOfCSP hB hcsp).apply_symm_apply y

/-- The inverse isomorphism `(congruenceCompletionEquivOfCSP hB hcsp).symm` sends
`congruenceEta B γ` to the canonical image of `γ` in the full profinite completion. -/
@[simp, grind =]
theorem congruenceCompletionEquivOfCSP_symm_congruenceEta
    {B : Set (FiniteIndexNormalSubgroup Γ)} (hB : IsCongruenceFilterBase B)
    (hcsp : HasCongruenceSubgroupProperty B) (γ : Γ) :
    (congruenceCompletionEquivOfCSP hB hcsp).symm (congruenceEta B γ) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) γ := by
  apply (congruenceCompletionEquivOfCSP hB hcsp).injective
  rw [ContinuousMulEquiv.apply_symm_apply, congruenceCompletionEquivOfCSP_apply,
    congruenceComparisonHom_etaFn]

end VanishingCriterion

section UniversalFilterBase

variable {Γ : Type u} [Group Γ]

/-- The full family `Set.univ` of all finite-index normal subgroups of `Γ` is a congruence filter
base on `Γ`. -/
theorem isCongruenceFilterBase_univ :
    IsCongruenceFilterBase (Set.univ : Set (FiniteIndexNormalSubgroup Γ)) :=
  ⟨⟨FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup Γ), Set.mem_univ _⟩,
    fun N₁ _ N₂ _ ↦ ⟨N₁ ⊓ N₂, Set.mem_univ _, le_rfl⟩⟩

/-- Every group `Γ` has the congruence subgroup property with respect to the full family `Set.univ`
of all finite-index normal subgroups of `Γ`. -/
theorem hasCongruenceSubgroupProperty_univ :
    HasCongruenceSubgroupProperty (Set.univ : Set (FiniteIndexNormalSubgroup Γ)) :=
  hasCongruenceSubgroupProperty_iff_forall_finiteIndexNormalSubgroup.mpr
    fun M ↦ ⟨M, Set.mem_univ M, le_rfl⟩

/-- The congruence kernel of the full family `Set.univ` of finite-index normal subgroups vanishes
on every group `Γ`. -/
@[simp, grind =]
theorem congruenceKernel_univ :
    congruenceKernel (Set.univ : Set (FiniteIndexNormalSubgroup Γ)) = ⊥ :=
  congruenceKernel_eq_bot_of_hasCongruenceSubgroupProperty hasCongruenceSubgroupProperty_univ

/-- The comparison homomorphism for `Set.univ` is bijective on every group `Γ`. -/
theorem bijective_congruenceComparisonHom_univ :
    Function.Bijective (congruenceComparisonHom (Set.univ : Set (FiniteIndexNormalSubgroup Γ))) :=
  (congruenceKernel_eq_bot_iff_bijective isCongruenceFilterBase_univ).mp congruenceKernel_univ

end UniversalFilterBase

section MultiplicativeIntExamples

/-- For a nonzero natural number `n`, `intModFiniteIndexNormalSubgroup n` is the finite-index normal
subgroup of `Multiplicative ℤ` corresponding to `nℤ = ker(ℤ → ZMod n)`. -/
@[expose]
def intModFiniteIndexNormalSubgroup (n : ℕ) [NeZero n] :
    FiniteIndexNormalSubgroup (Multiplicative ℤ) :=
  FiniteIndexNormalSubgroup.ofSubgroup ((Int.castAddHom (ZMod n)).toMultiplicative).ker

/-- Definitional equality for `Group.intModFiniteIndexNormalSubgroup`. -/
lemma intModFiniteIndexNormalSubgroup_def (n : ℕ) [NeZero n] :
    intModFiniteIndexNormalSubgroup n =
      FiniteIndexNormalSubgroup.ofSubgroup ((Int.castAddHom (ZMod n)).toMultiplicative).ker :=
  rfl

/-- An element `x : Multiplicative ℤ` lies in `intModFiniteIndexNormalSubgroup n` if and only if
`(n : ℤ)` divides `x.toAdd`. -/
@[simp, grind =]
theorem mem_intModFiniteIndexNormalSubgroup_iff (n : ℕ) [NeZero n] (x : Multiplicative ℤ) :
    x ∈ intModFiniteIndexNormalSubgroup n ↔ (n : ℤ) ∣ x.toAdd := by
  change (Int.castAddHom (ZMod n)).toMultiplicative x = 1 ↔ (n : ℤ) ∣ x.toAdd
  change (x.toAdd : ZMod n) = 0 ↔ (n : ℤ) ∣ x.toAdd
  exact ZMod.intCast_zmod_eq_zero_iff_dvd x.toAdd n

/-- Divisibility reverses inclusion on the congruence subgroups `nℤ` of `Multiplicative ℤ`: if
`m ∣ n`, then `nℤ ≤ mℤ`. -/
theorem intModFiniteIndexNormalSubgroup_le_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (hdvd : m ∣ n) :
    intModFiniteIndexNormalSubgroup n ≤ intModFiniteIndexNormalSubgroup m := by
  intro x hx
  rw [mem_intModFiniteIndexNormalSubgroup_iff] at hx ⊢
  exact (Int.ofNat_dvd.mpr hdvd).trans hx

/-- For a prime `p`, `padicCongruenceBase p` is the $p$-adic congruence filter base
$\{p^k \mathbb{Z} \mid k \in \mathbb{N}\}$ of finite-index normal subgroups of
`Multiplicative ℤ`. -/
@[expose]
def padicCongruenceBase (p : ℕ) [Fact p.Prime] :
    Set (FiniteIndexNormalSubgroup (Multiplicative ℤ)) :=
  Set.range fun k : ℕ ↦ intModFiniteIndexNormalSubgroup (p ^ k)

/-- Definitional equality for `Group.padicCongruenceBase`. -/
lemma padicCongruenceBase_def (p : ℕ) [Fact p.Prime] :
    padicCongruenceBase p = Set.range fun k : ℕ ↦ intModFiniteIndexNormalSubgroup (p ^ k) :=
  rfl

/-- A finite-index normal subgroup `N` of `Multiplicative ℤ` belongs to `padicCongruenceBase p` if
and only if `N = intModFiniteIndexNormalSubgroup (p ^ k)` for some `k : ℕ`. -/
theorem mem_padicCongruenceBase_iff (p : ℕ) [Fact p.Prime]
    (N : FiniteIndexNormalSubgroup (Multiplicative ℤ)) :
    N ∈ padicCongruenceBase p ↔ ∃ k : ℕ, intModFiniteIndexNormalSubgroup (p ^ k) = N :=
  Iff.rfl

/-- For every prime `p`, the $p$-adic family `padicCongruenceBase p` is a congruence filter base on
`Multiplicative ℤ`. -/
theorem isCongruenceFilterBase_padicCongruenceBase (p : ℕ) [Fact p.Prime] :
    IsCongruenceFilterBase (padicCongruenceBase p) := by
  refine ⟨⟨intModFiniteIndexNormalSubgroup (p ^ 0), 0, rfl⟩, ?_⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
  exact ⟨intModFiniteIndexNormalSubgroup (p ^ max k₁ k₂), ⟨max k₁ k₂, rfl⟩,
    le_inf (intModFiniteIndexNormalSubgroup_le_of_dvd (Nat.pow_dvd_pow p (le_max_left k₁ k₂)))
      (intModFiniteIndexNormalSubgroup_le_of_dvd (Nat.pow_dvd_pow p (le_max_right k₁ k₂)))⟩

/-- For every prime `p`, the $p$-adic congruence subgroups $p^k \mathbb{Z}$ intersect trivially:
$\bigcap_{k \ge 0} p^k \mathbb{Z} = \{0\}$. -/
theorem iInf_padicCongruenceBase_eq_bot (p : ℕ) [Fact p.Prime] :
    (⨅ N : ↥(padicCongruenceBase p), N.1.toSubgroup) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  by_contra hx1
  have hx0 : x.toAdd ≠ 0 := fun h ↦ hx1 (Multiplicative.toAdd.injective h)
  let k := x.toAdd.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hx0
  have hmem : x ∈ intModFiniteIndexNormalSubgroup (p ^ k) :=
    hx ⟨intModFiniteIndexNormalSubgroup (p ^ k), k, rfl⟩
  rw [mem_intModFiniteIndexNormalSubgroup_iff] at hmem
  have hdvd : p ^ k ∣ k := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hmem
    simpa [k] using hnat
  have hle : p ^ k ≤ k := Nat.le_of_dvd hk_pos hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : k < p ^ k := k.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp2 k)
  exact hlt.not_ge hle

/-- For every prime `p`, the canonical map from `Multiplicative ℤ` into its $p$-adic congruence
completion is injective. -/
theorem congruenceEta_padicCongruenceBase_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (congruenceEta (padicCongruenceBase p)) :=
  congruenceEta_injective_iff.mpr (iInf_padicCongruenceBase_eq_bot p)

/-- The intersection of all finite-index normal subgroups of `Multiplicative ℤ` is trivial. -/
theorem iInf_univ_multiplicativeInt_eq_bot :
    (⨅ N : ↥(Set.univ : Set (FiniteIndexNormalSubgroup (Multiplicative ℤ))),
      N.1.toSubgroup) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine eq_bot_iff.mpr ?_
  rw [← iInf_padicCongruenceBase_eq_bot 2]
  exact le_iInf fun N ↦
    iInf_le (fun M : ↥(Set.univ : Set (FiniteIndexNormalSubgroup (Multiplicative ℤ))) ↦
      M.1.toSubgroup) ⟨N.1, Set.mem_univ N.1⟩

/-- For any prime `q ≠ p`, the finite-index subgroup `qℤ` of `Multiplicative ℤ` contains no
$p$-power subgroup $p^k \mathbb{Z}$, and hence is not a `padicCongruenceBase p`-congruence
subgroup. -/
theorem not_isCongruenceSubgroupFor_padicCongruenceBase_of_prime_ne (p q : ℕ)
    [Fact p.Prime] [Fact q.Prime] (hpq : q ≠ p) :
    ¬ (intModFiniteIndexNormalSubgroup q).toSubgroup.IsCongruenceSubgroupFor
      (padicCongruenceBase p) := by
  rintro ⟨_, ⟨k, rfl⟩, hle⟩
  have hx : Multiplicative.ofAdd ((p ^ k : ℕ) : ℤ) ∈ intModFiniteIndexNormalSubgroup (p ^ k) := by
    rw [mem_intModFiniteIndexNormalSubgroup_iff]
    exact dvd_rfl
  have hxq : Multiplicative.ofAdd ((p ^ k : ℕ) : ℤ) ∈ intModFiniteIndexNormalSubgroup q := hle hx
  rw [mem_intModFiniteIndexNormalSubgroup_iff] at hxq
  have hq : q.Prime := Fact.out
  have hdvd_p : q ∣ p := hq.dvd_of_dvd_pow (Int.ofNat_dvd.mp hxq)
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd_p with hq1 | hqp
  · exact hq.ne_one hq1
  · exact hpq hqp

/-- For every prime `p`, the $p$-adic congruence filter base on `Multiplicative ℤ` fails the
congruence subgroup property. -/
theorem not_hasCongruenceSubgroupProperty_padicCongruenceBase (p : ℕ) [Fact p.Prime] :
    ¬ HasCongruenceSubgroupProperty (padicCongruenceBase p) := by
  intro hcsp
  let q : ℕ := if p = 2 then 3 else 2
  have hq : q.Prime := by
    dsimp [q]
    split_ifs <;> decide
  have hpq : q ≠ p := by
    dsimp [q]
    split_ifs with hp2
    · omega
    · exact Ne.symm hp2
  have : Fact q.Prime := ⟨hq⟩
  exact not_isCongruenceSubgroupFor_padicCongruenceBase_of_prime_ne p q hpq
    (hcsp (intModFiniteIndexNormalSubgroup q).toSubgroup)

/-- For every prime `p`, the congruence kernel of `(Multiplicative ℤ, padicCongruenceBase p)` is
nontrivial ($C(\mathbb{Z}, \mathcal{B}_p) \neq \{1\}$). -/
theorem congruenceKernel_padicCongruenceBase_ne_bot (p : ℕ) [Fact p.Prime] :
    congruenceKernel (padicCongruenceBase p) ≠ ⊥ := by
  rw [Ne, congruenceKernel_eq_bot_iff_hasCongruenceSubgroupProperty
    (isCongruenceFilterBase_padicCongruenceBase p)]
  exact not_hasCongruenceSubgroupProperty_padicCongruenceBase p

/-- The congruence kernel of `(Multiplicative ℤ, padicCongruenceBase p)` is `Nontrivial` for every
prime `p`. -/
scoped instance instNontrivialCongruenceKernelPadicCongruenceBase (p : ℕ) [Fact p.Prime] :
    Nontrivial ↥(congruenceKernel (padicCongruenceBase p)) :=
  (congruenceKernel (padicCongruenceBase p)).bot_or_nontrivial.resolve_left
    (congruenceKernel_padicCongruenceBase_ne_bot p)

/-- On `Multiplicative ℤ`, there exists a separated congruence filter base satisfying the
congruence subgroup property and having trivial congruence kernel. -/
theorem exists_isCongruenceFilterBase_congruenceKernel_eq_bot :
    ∃ B : Set (FiniteIndexNormalSubgroup (Multiplicative ℤ)),
      IsCongruenceFilterBase B ∧
        (⨅ N : ↥B, N.1.toSubgroup) = ⊥ ∧
          HasCongruenceSubgroupProperty B ∧
            congruenceKernel B = ⊥ :=
  ⟨Set.univ, isCongruenceFilterBase_univ, iInf_univ_multiplicativeInt_eq_bot,
    hasCongruenceSubgroupProperty_univ, congruenceKernel_univ⟩

/-- On `Multiplicative ℤ`, there exists a separated congruence filter base failing the congruence
subgroup property and having nontrivial congruence kernel. -/
theorem exists_isCongruenceFilterBase_congruenceKernel_ne_bot :
    ∃ B : Set (FiniteIndexNormalSubgroup (Multiplicative ℤ)),
      IsCongruenceFilterBase B ∧
        (⨅ N : ↥B, N.1.toSubgroup) = ⊥ ∧
          ¬ HasCongruenceSubgroupProperty B ∧
            congruenceKernel B ≠ ⊥ := by
  let instFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨padicCongruenceBase 2, isCongruenceFilterBase_padicCongruenceBase 2,
    iInf_padicCongruenceBase_eq_bot 2,
    not_hasCongruenceSubgroupProperty_padicCongruenceBase 2,
    congruenceKernel_padicCongruenceBase_ne_bot 2⟩

/-- On `Multiplicative ℤ`, the nonempty pair `{2ℤ, 3ℤ}` of incomparable prime-index normal
subgroups is not downward directed. -/
theorem exists_nonempty_not_isCongruenceFilterBase :
    ∃ B : Set (FiniteIndexNormalSubgroup (Multiplicative ℤ)),
      B.Nonempty ∧ ¬ IsCongruenceFilterBase B := by
  let B : Set (FiniteIndexNormalSubgroup (Multiplicative ℤ)) :=
    {intModFiniteIndexNormalSubgroup 2, intModFiniteIndexNormalSubgroup 3}
  refine ⟨B, ⟨intModFiniteIndexNormalSubgroup 2, Set.mem_insert _ _⟩, fun hB ↦ ?_⟩
  obtain ⟨N, hNB, hle⟩ := hB.exists_le_inf (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases Set.mem_insert_iff.mp hNB with rfl | hN3
  · have hx : Multiplicative.ofAdd (2 : ℤ) ∈ intModFiniteIndexNormalSubgroup 2 := by
      rw [mem_intModFiniteIndexNormalSubgroup_iff]
      exact dvd_rfl
    have hx3 : Multiplicative.ofAdd (2 : ℤ) ∈ intModFiniteIndexNormalSubgroup 3 :=
      (hle.trans inf_le_right) hx
    rw [mem_intModFiniteIndexNormalSubgroup_iff] at hx3
    rcases (show (3 : ℤ) ∣ 2 from hx3) with ⟨c, hc⟩
    omega
  · rw [Set.mem_singleton_iff] at hN3
    subst hN3
    have hx : Multiplicative.ofAdd (3 : ℤ) ∈ intModFiniteIndexNormalSubgroup 3 := by
      rw [mem_intModFiniteIndexNormalSubgroup_iff]
      exact dvd_rfl
    have hx2 : Multiplicative.ofAdd (3 : ℤ) ∈ intModFiniteIndexNormalSubgroup 2 :=
      (hle.trans inf_le_left) hx
    rw [mem_intModFiniteIndexNormalSubgroup_iff] at hx2
    rcases (show (2 : ℤ) ∣ 3 from hx2) with ⟨c, hc⟩
    omega

end MultiplicativeIntExamples

end Group
