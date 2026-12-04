module

public import PaperLib.Combinatorics.SimpleGraph.Tangle.InfTangle

/-!
# Diestel's Realization Lemma, Ultrafilter Tangles, and Critical Vertex Sets

Under standard Lean axioms, infrastructure on top of
`PaperLib.Combinatorics.SimpleGraph.Tangle.InfTangle` for:

1. **Diestel's realization lemma** (`exists_infTangle_mem_tangleUltrafilter`): every family
   $\mathcal{C} \subseteq \mathcal{C}_X$ with infinite vertex union $V[\mathcal{C}]$ belongs to
   $U(\tau, X)$ for some $\aleph_0$-tangle $\tau \in \Theta(G)$, and conversely every
   $\mathcal{C} \in U(\tau, X)$ has infinite vertex union $V[\mathcal{C}]$.
2. **End tangles vs. ultrafilter tangles**: characterization of end tangles as those
   $\aleph_0$-tangles whose induced ultrafilters are all principal, definition of the set
   $\mathcal{X}_\tau$ of finite separators at which $U(\tau, X)$ is free, and closure of
   $\mathcal{X}_\tau$ under supersets and finite intersections.
3. **Critical vertex sets $X_\tau$ and Kurkofka--Pitz Lemma 4.4**: existence and uniqueness of
   the minimum element $X_\tau \in \mathcal{X}_\tau$ for every ultrafilter tangle $\tau$,
   together with the theorem that every $x \in X_\tau$ has infinitely many neighbors inside
   $V[\mathcal{C}]$ whenever $X_\tau \subseteq X$ and $\mathcal{C} \in U(\tau, X)$.
4. **Locally finite connected graphs**: every $\aleph_0$-tangle is an end tangle, giving the
   canonical bijection `SimpleGraph.endEquivInfTangleOfLocallyFinite : G.GraphEnd ≃ G.InfTangle`.

## Main declarations

* Diestel's realization lemma and ultrafilter support properties:
  `SimpleGraph.compUnion_infinite_of_mem_tangleUltrafilter`,
  `SimpleGraph.exists_infTangle_mem_tangleUltrafilter`,
  `SimpleGraph.tangleUltrafilter_eq_pure_of_cofinite_supp`
* End tangles vs. ultrafilter tangles:
  `SimpleGraph.endTangle_tangleUltrafilter_eq_pure`,
  `SimpleGraph.mem_range_endTangle_iff_forall_principal`,
  `SimpleGraph.freeUltrafilterSeps`, `SimpleGraph.mem_freeUltrafilterSeps_iff`,
  `SimpleGraph.IsUltrafilterTangle`, `SimpleGraph.isUltrafilterTangle_iff`,
  `SimpleGraph.not_isUltrafilterTangle_iff_mem_range_endTangle`,
  `SimpleGraph.freeUltrafilterSeps_upper`, `SimpleGraph.freeUltrafilterSeps_inter`
* Critical vertex sets $X_\tau$ and Kurkofka--Pitz Lemma 4.4:
  `SimpleGraph.criticalVertexSet`, `SimpleGraph.criticalVertexSet_mem_freeUltrafilterSeps`,
  `SimpleGraph.criticalVertexSet_subset_of_mem_freeUltrafilterSeps`,
  `SimpleGraph.mem_freeUltrafilterSeps_iff_criticalVertexSet_subset`,
  `SimpleGraph.infinite_neighbors_in_compUnion_of_mem_criticalVertexSet`
* Locally finite specialization and witnesses:
  `SimpleGraph.bijective_endTangle_of_locallyFinite`,
  `SimpleGraph.endEquivInfTangleOfLocallyFinite`,
  `SimpleGraph.natStar`, positive and negative witnesses for `SimpleGraph.IsUltrafilterTangle`
  and `SimpleGraph.criticalVertexSet` on `SimpleGraph.natStar` and `SimpleGraph.hasse ℤ`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Diestel's Realization Lemma and Cofinite-Support Rigidity -/

section RealizationLemma

variable {V : Type u} {G : SimpleGraph V}

/-- An ultrafilter equals `pure a` if and only if `{a}` belongs to it. -/
private lemma eq_pure_iff_singleton_mem {α : Type*} {U : Ultrafilter α} {a : α} :
    U = pure a ↔ ({a} : Set α) ∈ U := by
  constructor
  · rintro rfl; exact Ultrafilter.mem_pure.mpr rfl
  · intro ha
    apply Ultrafilter.coe_le_coe.mp
    intro s hs
    exact Filter.mem_of_superset ha (Set.singleton_subset_iff.mpr hs)

/-- Every family $\mathcal{C} \in U(\tau, X)$ chosen by an $\aleph_0$-tangle has infinite
vertex union $V[\mathcal{C}]$. -/
theorem compUnion_infinite_of_mem_tangleUltrafilter {τ : G.InfTangle} {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} (h𝒞 : 𝒞 ∈ G.tangleUltrafilter τ X) :
    (G.compUnion 𝒞).Infinite := by
  have hbig : ((X : Set V) ∪ G.compUnion 𝒞).Infinite :=
    τ.bigSide_infinite ((mem_tangleUltrafilter_iff G).mp h𝒞)
  exact (hbig.sdiff X.finite_toSet).mono (by
    rintro v ⟨hv1, hv2⟩
    exact hv1.resolve_left hv2)

/-- If a component $C$ of $G - X$ has cofinite support in $V \setminus X$, then every
$\aleph_0$-tangle induces the principal ultrafilter `pure C` at $X$. -/
theorem tangleUltrafilter_eq_pure_of_cofinite_supp (τ : G.InfTangle) {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} (hC : ((X : Set V)ᶜ \ (C : Set V)).Finite) :
    G.tangleUltrafilter τ X = pure C := by
  rw [eq_pure_iff_singleton_mem]
  by_contra hnot
  have hcompl : ({C} : Set (G.ComponentCompl (X : Set V)))ᶜ ∈ G.tangleUltrafilter τ X :=
    Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hinf := compUnion_infinite_of_mem_tangleUltrafilter hcompl
  have hsub : G.compUnion ({C} : Set (G.ComponentCompl (X : Set V)))ᶜ ⊆
      (X : Set V)ᶜ \ (C : Set V) := by
    rw [compUnion_compl]
    intro v hv
    refine ⟨hv.1, fun hvC ↦ hv.2 ?_⟩
    exact (mem_compUnion_iff G).mpr ⟨C, rfl, hvC⟩
  exact hinf (hC.subset hsub)

/-- **Ultrafilter extension to $\aleph_0$-tangles**: for any finite separator $X$ and any family
$\mathcal{C} \subseteq \mathcal{C}_X$ with infinite vertex union $V[\mathcal{C}]$, there exists an
$\aleph_0$-tangle $\tau \in \Theta(G)$ with $\mathcal{C} \in U(\tau, X)$. -/
theorem exists_infTangle_mem_tangleUltrafilter {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} (hinf : (G.compUnion 𝒞).Infinite) :
    ∃ τ : G.InfTangle, 𝒞 ∈ G.tangleUltrafilter τ X := by
  classical
  have : Infinite V := Set.infinite_univ_iff.mp (hinf.mono (Set.subset_univ _))
  have hneBot : (Filter.cofinite ⊓ Filter.principal (G.compUnion 𝒞)).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    have hfin : sᶜ.Finite := hs
    obtain ⟨v, hvC, hvs⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨v, not_not.mp hvs, hvC⟩
  let F : Ultrafilter V := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal (G.compUnion 𝒞))
  have hF_le : (F : Filter V) ≤ Filter.cofinite ⊓ Filter.principal (G.compUnion 𝒞) :=
    Ultrafilter.of_le _
  have hF_cof : (F : Filter V) ≤ Filter.cofinite := hF_le.trans inf_le_left
  have hF_mem : G.compUnion 𝒞 ∈ F :=
    (hF_le.trans inf_le_right) (Filter.mem_principal_self _)
  have hF_compl_fin : ∀ Y : Finset V, (Y : Set V)ᶜ ∈ F := fun Y ↦
    hF_cof Y.finite_toSet.compl_mem_cofinite
  let compOf (Y : Finset V) (v : V) : G.ComponentCompl (Y : Set V) :=
    if h : v ∉ (Y : Set V) then G.componentComplMk h else Classical.arbitrary _
  have hcompOf_eq : ∀ {Y : Finset V} {v : V} (hv : v ∉ (Y : Set V)),
      compOf Y v = G.componentComplMk hv := fun hv ↦ dite_eq_left_of_eq_true (eq_true hv)
  let u : G.UltrafilterLim :=
    ⟨fun Y ↦ F.map (compOf Y), by
      intro Y₁ Y₂ h₁₂
      change (F.map (compOf Y₂)).map (G.compBondMap h₁₂) = F.map (compOf Y₁)
      rw [Ultrafilter.map_map]
      ext 𝒟
      simp only [Ultrafilter.mem_map]
      have h_eq : {v : V | (G.compBondMap h₁₂ ∘ compOf Y₂) v ∈ 𝒟} ∩ (Y₂ : Set V)ᶜ =
          {v : V | compOf Y₁ v ∈ 𝒟} ∩ (Y₂ : Set V)ᶜ := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Function.comp_apply]
        refine and_congr_left fun hv₂ ↦ ?_
        have hv₁ : v ∉ (Y₁ : Set V) := fun hv₁ ↦ hv₂ (Finset.coe_subset.mpr h₁₂ hv₁)
        rw [hcompOf_eq hv₂, hcompOf_eq hv₁, compBondMap_apply, ComponentCompl.hom_mk]
      have hY₂ : (Y₂ : Set V)ᶜ ∈ F := hF_compl_fin Y₂
      constructor
      · intro hmem
        have hinter : {v : V | (G.compBondMap h₁₂ ∘ compOf Y₂) v ∈ 𝒟} ∩ (Y₂ : Set V)ᶜ ∈ F :=
          Filter.inter_mem hmem hY₂
        rw [h_eq] at hinter
        exact Filter.mem_of_superset hinter Set.inter_subset_left
      · intro hmem
        have hinter : {v : V | compOf Y₁ v ∈ 𝒟} ∩ (Y₂ : Set V)ᶜ ∈ F :=
          Filter.inter_mem hmem hY₂
        rw [← h_eq] at hinter
        exact Filter.mem_of_superset hinter Set.inter_subset_left⟩
  refine ⟨G.ultrafilterLimToInfTangle u, ?_⟩
  have heq : G.tangleUltrafilter (G.ultrafilterLimToInfTangle u) X = u.1 X :=
    congrArg (fun x : G.UltrafilterLim ↦ x.1 X)
      (G.infTangleToUltrafilterLim_ultrafilterLimToInfTangle u)
  rw [heq]
  change compOf X ⁻¹' 𝒞 ∈ F
  refine Filter.mem_of_superset hF_mem fun v hv ↦ ?_
  obtain ⟨C, hC, hvC⟩ := (mem_compUnion_iff G).mp hv
  have hvX : v ∉ (X : Set V) := C.notMem_of_mem hvC
  change compOf X v ∈ 𝒞
  rw [hcompOf_eq hvX]
  have hCeq : G.componentComplMk hvX = C := hvC.choose_spec
  rwa [hCeq]

end RealizationLemma

/-! ### 2. End Tangles, Ultrafilter Tangles, and Free-Ultrafilter Separators $\mathcal{X}_\tau$ -/

section UltrafilterTangles

variable {V : Type u} (G : SimpleGraph V)

/-- For every end $\omega$ and every finite separator $X$, the induced ultrafilter
$U(\tau_\omega, X)$ is the principal ultrafilter `pure (ω.endComponent X.finite_toSet)`. -/
@[simp, grind =] theorem endTangle_tangleUltrafilter_eq_pure (ω : G.GraphEnd) (X : Finset V) :
    G.tangleUltrafilter (G.endTangle ω) X = pure (ω.endComponent X.finite_toSet) := by
  rw [eq_pure_iff_singleton_mem, mem_tangleUltrafilter_iff, mem_endTangle_iff]
  have hsep : (G.canonicalSep X {ω.endComponent X.finite_toSet}).1.1 ∩
      (G.canonicalSep X {ω.endComponent X.finite_toSet}).1.2 = (X : Set V) :=
    compl_compUnion_inter _
  have heq : (ω.endComponent (G.canonicalSep X {ω.endComponent X.finite_toSet}).2.2 : Set V) =
      (ω.endComponent X.finite_toSet : Set V) := by
    have aux : ∀ {K₁ K₂ : Set V} (h₁ : K₁.Finite) (h₂ : K₂.Finite), K₁ = K₂ →
        (ω.endComponent h₁ : Set V) = (ω.endComponent h₂ : Set V) := by
      rintro _ _ _ _ rfl; rfl
    exact aux _ _ hsep
  rw [heq]
  intro v hv
  refine ⟨Or.inr ((mem_compUnion_iff G).mpr ⟨_, rfl, hv⟩), fun hnot ↦ ?_⟩
  exact hnot ((mem_compUnion_iff G).mpr ⟨_, rfl, hv⟩)

/-- An $\aleph_0$-tangle $\tau$ is an end tangle if and only if every induced ultrafilter
$U(\tau, X)$ is principal. -/
theorem mem_range_endTangle_iff_forall_principal {τ : G.InfTangle} :
    τ ∈ Set.range G.endTangle ↔
      ∀ X : Finset V, ∃ C : G.ComponentCompl (X : Set V), G.tangleUltrafilter τ X = pure C := by
  constructor
  · rintro ⟨ω, rfl⟩ X
    exact ⟨ω.endComponent X.finite_toSet, G.endTangle_tangleUltrafilter_eq_pure ω X⟩
  · intro hall
    choose comp hcomp using hall
    have hsec : (fun K : (Finset V)ᵒᵖ ↦ comp K.unop) ∈ G.end := by
      intro L K f
      have hKL : K.unop ⊆ L.unop := CategoryTheory.le_of_op_hom f
      have hbond : G.ultrafilterBondMap hKL (G.tangleUltrafilter τ L.unop) =
          G.tangleUltrafilter τ K.unop := G.tangleUltrafilter_bond τ hKL
      rw [hcomp L.unop, hcomp K.unop, ultrafilterBondMap_def, Ultrafilter.map_pure] at hbond
      exact Ultrafilter.pure_injective hbond
    let d : G.end := ⟨fun K ↦ comp K.unop, hsec⟩
    let ω : G.GraphEnd := G.graphEndEquivEnd.symm d
    refine ⟨ω, ?_⟩
    apply G.infTangleEquivUltrafilterLim.injective
    ext X 𝒞
    change 𝒞 ∈ G.tangleUltrafilter (G.endTangle ω) X ↔ 𝒞 ∈ G.tangleUltrafilter τ X
    rw [G.endTangle_tangleUltrafilter_eq_pure, hcomp X, endComponent_graphEndEquivEnd_symm]
    rfl

/-- The collection $\mathcal{X}_\tau$ of finite vertex sets $X$ at which the induced ultrafilter
$U(\tau, X)$ is free (non-principal). -/
def freeUltrafilterSeps (τ : G.InfTangle) : Set (Finset V) :=
  {X : Finset V | ∀ C : G.ComponentCompl (X : Set V), G.tangleUltrafilter τ X ≠ pure C}

/-- Definitional expansion of `SimpleGraph.freeUltrafilterSeps`. -/
lemma freeUltrafilterSeps_def (τ : G.InfTangle) :
    G.freeUltrafilterSeps τ =
      {X : Finset V | ∀ C : G.ComponentCompl (X : Set V), G.tangleUltrafilter τ X ≠ pure C} := rfl

@[simp, grind =] lemma mem_freeUltrafilterSeps_iff {τ : G.InfTangle} {X : Finset V} :
    X ∈ G.freeUltrafilterSeps τ ↔
      ∀ C : G.ComponentCompl (X : Set V), G.tangleUltrafilter τ X ≠ pure C := Iff.rfl

/-- An $\aleph_0$-tangle $\tau$ is an *ultrafilter tangle* if $U(\tau, X)$ is free for at least
one finite vertex set $X$ (equivalently, $\mathcal{X}_\tau$ is nonempty). -/
def IsUltrafilterTangle (τ : G.InfTangle) : Prop :=
  (G.freeUltrafilterSeps τ).Nonempty

/-- Definitional expansion of `SimpleGraph.IsUltrafilterTangle`. -/
lemma isUltrafilterTangle_def (τ : G.InfTangle) :
    G.IsUltrafilterTangle τ ↔ (G.freeUltrafilterSeps τ).Nonempty := Iff.rfl

@[simp, grind =] lemma isUltrafilterTangle_iff {τ : G.InfTangle} :
    G.IsUltrafilterTangle τ ↔ (G.freeUltrafilterSeps τ).Nonempty := Iff.rfl

/-- An $\aleph_0$-tangle fails to be an ultrafilter tangle if and only if it is an end tangle. -/
theorem not_isUltrafilterTangle_iff_mem_range_endTangle {τ : G.InfTangle} :
    ¬ G.IsUltrafilterTangle τ ↔ τ ∈ Set.range G.endTangle := by
  rw [isUltrafilterTangle_iff, Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem,
    G.mem_range_endTangle_iff_forall_principal]
  simp only [mem_freeUltrafilterSeps_iff, not_forall, not_not]

variable {G}

/-- A free ultrafilter $U(\tau, X)$ contains the complement of every finite subset of
$\mathcal{C}_X$. -/
lemma compl_mem_tangleUltrafilter_of_finite {τ : G.InfTangle} {X : Finset V}
    (hX : X ∈ G.freeUltrafilterSeps τ) {ℱ : Set (G.ComponentCompl (X : Set V))} (hfin : ℱ.Finite) :
    ℱᶜ ∈ G.tangleUltrafilter τ X := by
  rcases Ultrafilter.le_cofinite_or_eq_pure (G.tangleUltrafilter τ X) with hcof | ⟨C, hC⟩
  · exact hcof hfin.compl_mem_cofinite
  · exact absurd hC (hX C)

/-- The free-ultrafilter separator family $\mathcal{X}_\tau$ is upward closed: if
$X \in \mathcal{X}_\tau$ and $X \subseteq Y$, then $Y \in \mathcal{X}_\tau$. -/
theorem freeUltrafilterSeps_upper {τ : G.InfTangle} {X Y : Finset V}
    (hX : X ∈ G.freeUltrafilterSeps τ) (hXY : X ⊆ Y) : Y ∈ G.freeUltrafilterSeps τ := by
  intro D hD
  have hbond := G.tangleUltrafilter_bond τ hXY
  rw [hD, ultrafilterBondMap_def, Ultrafilter.map_pure] at hbond
  exact hX (G.compBondMap hXY D) hbond.symm

/-- Components of $G - X$ meeting a finite set $S$ form a finite subset of $\mathcal{C}_X$. -/
private lemma finite_components_meeting {X : Finset V} {S : Set V} (hS : S.Finite) :
    {C : G.ComponentCompl (X : Set V) | ((C : Set V) ∩ S).Nonempty}.Finite := by
  classical
  let pick : {C : G.ComponentCompl (X : Set V) | ((C : Set V) ∩ S).Nonempty} → S :=
    fun C ↦ ⟨C.2.choose, C.2.choose_spec.2⟩
  have hinj : Function.Injective pick := by
    intro C₁ C₂ heq
    apply Subtype.ext
    have hval : C₁.2.choose = C₂.2.choose := congrArg Subtype.val heq
    exact ComponentCompl.pairwise_disjoint.eq
      (Set.not_disjoint_iff.mpr ⟨C₁.2.choose, C₁.2.choose_spec.1, hval ▸ C₂.2.choose_spec.1⟩)
  have : Finite S := hS.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective pick hinj)

/-- If a map $f : \alpha \to \beta$ is injective on a set $A \in U$ where $U$ is a free
ultrafilter on $\alpha$, then $U.\mathrm{map}\ f$ is also free. -/
private lemma map_ne_pure_of_injOn {α β : Type*} {U : Ultrafilter α} {f : α → β} {A : Set α}
    (hfree : ∀ a : α, U ≠ pure a) (hA : A ∈ U) (hinj : Set.InjOn f A) :
    ∀ b : β, U.map f ≠ pure b := by
  intro b hb
  have hpre : f ⁻¹' {b} ∈ U :=
    Ultrafilter.mem_map.mp (hb ▸ Ultrafilter.mem_pure.mpr rfl)
  have hinter : A ∩ f ⁻¹' {b} ∈ U := Filter.inter_mem hA hpre
  obtain ⟨a, haA, hab⟩ := Filter.nonempty_of_mem hinter
  have hsing : ({a} : Set α) ∈ U := Filter.mem_of_superset hinter fun x ⟨hxA, hxb⟩ ↦
    Set.mem_singleton_iff.mpr (hinj hxA haA (hxb.trans hab.symm))
  exact hfree a (eq_pure_iff_singleton_mem.mpr hsing)

/-- The free-ultrafilter separator family $\mathcal{X}_\tau$ is closed under binary intersections:
if $X, Y \in \mathcal{X}_\tau$, then $X \cap Y \in \mathcal{X}_\tau$. -/
theorem freeUltrafilterSeps_inter [DecidableEq V] {τ : G.InfTangle} {X Y : Finset V}
    (hX : X ∈ G.freeUltrafilterSeps τ) (hY : Y ∈ G.freeUltrafilterSeps τ) :
    X ∩ Y ∈ G.freeUltrafilterSeps τ := by
  have hXY : X ∪ Y ∈ G.freeUltrafilterSeps τ :=
    freeUltrafilterSeps_upper hX Finset.subset_union_left
  let ℱ : Set (G.ComponentCompl (X : Set V)) :=
    {C | ((C : Set V) ∩ (Y : Set V)).Nonempty}
  let 𝒢 : Set (G.ComponentCompl (Y : Set V)) :=
    {D | ((D : Set V) ∩ (X : Set V)).Nonempty}
  have hℱ_mem : ℱᶜ ∈ G.tangleUltrafilter τ X :=
    compl_mem_tangleUltrafilter_of_finite hX (finite_components_meeting Y.finite_toSet)
  have h𝒢_mem : 𝒢ᶜ ∈ G.tangleUltrafilter τ Y :=
    compl_mem_tangleUltrafilter_of_finite hY (finite_components_meeting X.finite_toSet)
  have hℱ_pull : G.compBondMap Finset.subset_union_left ⁻¹' ℱᶜ ∈ G.tangleUltrafilter τ (X ∪ Y) := by
    rwa [← mem_ultrafilterBondMap_iff, G.tangleUltrafilter_bond τ Finset.subset_union_left]
  have h𝒢_pull :
      G.compBondMap Finset.subset_union_right ⁻¹' 𝒢ᶜ ∈ G.tangleUltrafilter τ (X ∪ Y) := by
    rwa [← mem_ultrafilterBondMap_iff, G.tangleUltrafilter_bond τ Finset.subset_union_right]
  let A : Set (G.ComponentCompl ((X ∪ Y : Finset V) : Set V)) :=
    G.compBondMap Finset.subset_union_left ⁻¹' ℱᶜ ∩
      G.compBondMap Finset.subset_union_right ⁻¹' 𝒢ᶜ
  have hA_mem : A ∈ G.tangleUltrafilter τ (X ∪ Y) := Filter.inter_mem hℱ_pull h𝒢_pull
  have hsub_inter : X ∩ Y ⊆ X ∪ Y := Finset.inter_subset_left.trans Finset.subset_union_left
  have hK_eq_hom : ∀ K ∈ A,
      (G.compBondMap hsub_inter K : Set V) = (K : Set V) := by
    intro K hK
    refine Set.Subset.antisymm ?_ (K.subset_hom (Finset.coe_subset.mpr hsub_inter))
    intro v hv
    obtain ⟨w, hwK⟩ := K.nonempty
    obtain ⟨p, hp⟩ := (G.compBondMap hsub_inter K).exists_walk_mem
      (K.subset_hom (Finset.coe_subset.mpr hsub_inter) hwK) hv
    have hp_avoid : ∀ z ∈ p.support, z ∉ ((X ∩ Y : Finset V) : Set V) :=
      fun z hz ↦ (G.compBondMap hsub_inter K).notMem_of_mem (hp z hz)
    have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ K →
        (∀ z ∈ q.support, z ∉ ((X ∩ Y : Finset V) : Set V)) → b ∈ K := by
      intro a b q
      induction q with
      | nil => intro ha _; exact ha
      | cons hadj r ih =>
        rename_i u₁ u₂ u₃
        intro hu₁ hq
        have hu₂_notXY : u₂ ∉ ((X ∩ Y : Finset V) : Set V) := hq u₂ (by simp)
        have hu₂_not_union : u₂ ∉ ((X ∪ Y : Finset V) : Set V) := by
          intro hu₂U
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hu₂U) with hu₂X | hu₂Y
          · have hu₂_notY : u₂ ∉ (Y : Set V) := fun hu₂Y ↦
              hu₂_notXY (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hu₂X, Finset.mem_coe.mp hu₂Y⟩))
            have hu₁_homY : u₁ ∈ G.compBondMap Finset.subset_union_right K :=
              K.subset_hom (Finset.coe_subset.mpr Finset.subset_union_right) hu₁
            have hu₂_homY : u₂ ∈ G.compBondMap Finset.subset_union_right K :=
              ComponentCompl.mem_of_adj u₁ u₂ hu₁_homY hu₂_notY hadj
            exact hK.2 ⟨u₂, hu₂_homY, Finset.mem_coe.mpr hu₂X⟩
          · have hu₂_notX : u₂ ∉ (X : Set V) := fun hu₂X ↦
              hu₂_notXY (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hu₂X, hu₂Y⟩))
            have hu₁_homX : u₁ ∈ G.compBondMap Finset.subset_union_left K :=
              K.subset_hom (Finset.coe_subset.mpr Finset.subset_union_left) hu₁
            have hu₂_homX : u₂ ∈ G.compBondMap Finset.subset_union_left K :=
              ComponentCompl.mem_of_adj u₁ u₂ hu₁_homX hu₂_notX hadj
            exact hK.1 ⟨u₂, hu₂_homX, Finset.mem_coe.mpr hu₂Y⟩
        exact ih (ComponentCompl.mem_of_adj u₁ u₂ hu₁ hu₂_not_union hadj)
          (fun z hz ↦ hq z (by simp [hz]))
    exact hstay p hwK hp_avoid
  have hinj : Set.InjOn (G.compBondMap hsub_inter) A := by
    intro K₁ hK₁ K₂ hK₂ heq
    apply ComponentCompl.coe_inj.mp
    rw [← hK_eq_hom K₁ hK₁, ← hK_eq_hom K₂ hK₂, heq]
  rw [mem_freeUltrafilterSeps_iff, ← G.tangleUltrafilter_bond τ hsub_inter]
  exact map_ne_pure_of_injOn hXY hA_mem hinj

end UltrafilterTangles

/-! ### 3. Critical Vertex Sets $X_\tau$ and Kurkofka--Pitz Lemma 4.4 -/

section CriticalVertexSet

variable {V : Type u} (G : SimpleGraph V)

/-- Every ultrafilter tangle $\tau$ admits a unique minimum element $X_0 \in \mathcal{X}_\tau$
under inclusion. -/
theorem exists_min_freeUltrafilterSeps {τ : G.InfTangle} (hτ : G.IsUltrafilterTangle τ) :
    ∃ X₀ ∈ G.freeUltrafilterSeps τ, ∀ X ∈ G.freeUltrafilterSeps τ, X₀ ⊆ X := by
  classical
  have hcard : {n : ℕ | ∃ X ∈ G.freeUltrafilterSeps τ, X.card = n}.Nonempty :=
    let ⟨X, hX⟩ := hτ; ⟨X.card, X, hX, rfl⟩
  let m : ℕ := Nat.find hcard
  obtain ⟨X₀, hX₀, hX₀_card⟩ := Nat.find_spec hcard
  refine ⟨X₀, hX₀, fun X hX ↦ ?_⟩
  have hmin : m ≤ (X₀ ∩ X).card :=
    Nat.find_min' hcard ⟨X₀ ∩ X, freeUltrafilterSeps_inter hX₀ hX, rfl⟩
  have hle : (X₀ ∩ X).card ≤ X₀.card := Finset.card_le_card Finset.inter_subset_left
  have heq_card : (X₀ ∩ X).card = X₀.card := le_antisymm hle (hX₀_card ▸ hmin)
  have heq : X₀ ∩ X = X₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq_card.ge
  exact heq ▸ Finset.inter_subset_right

/-- The unique minimum element $X_\tau \in \mathcal{X}_\tau$ of the free-ultrafilter separator
family of an ultrafilter tangle $\tau$ — the *critical vertex set* of $\tau$. -/
noncomputable def criticalVertexSet (τ : G.InfTangle) (hτ : G.IsUltrafilterTangle τ) : Finset V :=
  (G.exists_min_freeUltrafilterSeps hτ).choose

/-- Definitional expansion of `SimpleGraph.criticalVertexSet`. -/
lemma criticalVertexSet_def (τ : G.InfTangle) (hτ : G.IsUltrafilterTangle τ) :
    G.criticalVertexSet τ hτ = (G.exists_min_freeUltrafilterSeps hτ).choose := rfl

/-- The critical vertex set $X_\tau$ belongs to $\mathcal{X}_\tau$, i.e., $U(\tau, X_\tau)$ is
free. -/
theorem criticalVertexSet_mem_freeUltrafilterSeps (τ : G.InfTangle)
    (hτ : G.IsUltrafilterTangle τ) :
    G.criticalVertexSet τ hτ ∈ G.freeUltrafilterSeps τ :=
  (G.exists_min_freeUltrafilterSeps hτ).choose_spec.1

/-- The critical vertex set $X_\tau$ is contained in every separator $X \in \mathcal{X}_\tau$. -/
theorem criticalVertexSet_subset_of_mem_freeUltrafilterSeps {τ : G.InfTangle}
    (hτ : G.IsUltrafilterTangle τ) {X : Finset V} (hX : X ∈ G.freeUltrafilterSeps τ) :
    G.criticalVertexSet τ hτ ⊆ X :=
  (G.exists_min_freeUltrafilterSeps hτ).choose_spec.2 X hX

/-- A finite vertex set $X$ lies in $\mathcal{X}_\tau$ if and only if $X_\tau \subseteq X$. -/
@[grind =] theorem mem_freeUltrafilterSeps_iff_criticalVertexSet_subset {τ : G.InfTangle}
    (hτ : G.IsUltrafilterTangle τ) {X : Finset V} :
    X ∈ G.freeUltrafilterSeps τ ↔ G.criticalVertexSet τ hτ ⊆ X :=
  ⟨G.criticalVertexSet_subset_of_mem_freeUltrafilterSeps hτ,
    freeUltrafilterSeps_upper (G.criticalVertexSet_mem_freeUltrafilterSeps τ hτ)⟩

/-- **Infinite neighborhood of critical vertices**: for every ultrafilter tangle $\tau$, every
critical vertex $x \in X_\tau$, every finite vertex set $X \supseteq X_\tau$, and every
$\mathcal{C} \in U(\tau, X)$, $x$ has infinitely many neighbors in $V[\mathcal{C}]$. -/
theorem infinite_neighbors_in_compUnion_of_mem_criticalVertexSet {τ : G.InfTangle}
    (hτ : G.IsUltrafilterTangle τ) {x : V} (hx : x ∈ G.criticalVertexSet τ hτ) {X : Finset V}
    (hX : G.criticalVertexSet τ hτ ⊆ X) {𝒞 : Set (G.ComponentCompl (X : Set V))}
    (h𝒞 : 𝒞 ∈ G.tangleUltrafilter τ X) :
    {v ∈ G.compUnion 𝒞 | G.Adj x v}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hX_free : X ∈ G.freeUltrafilterSeps τ :=
    (G.mem_freeUltrafilterSeps_iff_criticalVertexSet_subset hτ).mpr hX
  let ℱ : Set (G.ComponentCompl (X : Set V)) :=
    {C | ((C : Set V) ∩ {v ∈ G.compUnion 𝒞 | G.Adj x v}).Nonempty}
  have hℱ_mem : ℱᶜ ∈ G.tangleUltrafilter τ X :=
    compl_mem_tangleUltrafilter_of_finite hX_free (finite_components_meeting hfin)
  let 𝒞' : Set (G.ComponentCompl (X : Set V)) := 𝒞 ∩ ℱᶜ
  have h𝒞'_mem : 𝒞' ∈ G.tangleUltrafilter τ X := Filter.inter_mem h𝒞 hℱ_mem
  let Y : Finset V := X.erase x
  have hYX : Y ⊆ X := Finset.erase_subset x X
  have hC_eq_hom : ∀ C ∈ 𝒞', (G.compBondMap hYX C : Set V) = (C : Set V) := by
    intro C hC
    refine Set.Subset.antisymm ?_ (C.subset_hom (Finset.coe_subset.mpr hYX))
    intro v hv
    obtain ⟨w, hwC⟩ := C.nonempty
    obtain ⟨p, hp⟩ := (G.compBondMap hYX C).exists_walk_mem
      (C.subset_hom (Finset.coe_subset.mpr hYX) hwC) hv
    have hp_avoidY : ∀ z ∈ p.support, z ∉ (Y : Set V) :=
      fun z hz ↦ (G.compBondMap hYX C).notMem_of_mem (hp z hz)
    have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ C →
        (∀ z ∈ q.support, z ∉ (Y : Set V)) → b ∈ C := by
      intro a b q
      induction q with
      | nil => intro ha _; exact ha
      | cons hadj r ih =>
        rename_i u₁ u₂ u₃
        intro hu₁ hq
        have hu₂_notY : u₂ ∉ (Y : Set V) := hq u₂ (by simp)
        have hu₂_notX : u₂ ∉ (X : Set V) := by
          intro hu₂X
          have hu₂_eq : u₂ = x := by
            by_contra hne
            exact hu₂_notY (Finset.mem_coe.mpr
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hu₂X⟩))
          subst hu₂_eq
          have hu₁_in : u₁ ∈ G.compUnion 𝒞 := (mem_compUnion_iff G).mpr ⟨C, hC.1, hu₁⟩
          exact hC.2 ⟨u₁, hu₁, hu₁_in, hadj.symm⟩
        exact ih (ComponentCompl.mem_of_adj u₁ u₂ hu₁ hu₂_notX hadj)
          (fun z hz ↦ hq z (by simp [hz]))
    exact hstay p hwC hp_avoidY
  have hinj : Set.InjOn (G.compBondMap hYX) 𝒞' := by
    intro C₁ hC₁ C₂ hC₂ heq
    apply ComponentCompl.coe_inj.mp
    rw [← hC_eq_hom C₁ hC₁, ← hC_eq_hom C₂ hC₂, heq]
  have hY_free : Y ∈ G.freeUltrafilterSeps τ := by
    rw [mem_freeUltrafilterSeps_iff, ← G.tangleUltrafilter_bond τ hYX]
    exact map_ne_pure_of_injOn hX_free h𝒞'_mem hinj
  have hsub : G.criticalVertexSet τ hτ ⊆ Y :=
    G.criticalVertexSet_subset_of_mem_freeUltrafilterSeps hτ hY_free
  exact Finset.notMem_erase x X (hsub hx)

end CriticalVertexSet

/-! ### 4. Locally Finite Connected Graphs -/

section LocallyFinite

variable {V : Type u} (G : SimpleGraph V)

/-- In a locally finite connected graph, every `ComponentCompl X` is finite, so every ultrafilter
on `G.ComponentCompl X` is principal and `G.endTangle : G.GraphEnd → G.InfTangle` is bijective. -/
theorem bijective_endTangle_of_locallyFinite [LocallyFinite G] (hconn : G.Connected) :
    Function.Bijective G.endTangle := by
  refine ⟨G.endTangle_injective, fun τ ↦ ?_⟩
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  rw [← Set.mem_range, G.mem_range_endTangle_iff_forall_principal]
  intro X
  rcases Ultrafilter.le_cofinite_or_eq_pure (G.tangleUltrafilter τ X) with hcof | ⟨C, hC⟩
  · exfalso
    have hfin : (Set.univ : Set (G.ComponentCompl (X : Set V))).Finite := Set.finite_univ
    have hemp : (∅ : Set (G.ComponentCompl (X : Set V))) ∈ G.tangleUltrafilter τ X := by
      simpa using hcof hfin.compl_mem_cofinite
    exact Filter.empty_notMem _ hemp
  · exact ⟨C, hC⟩

/-- The canonical bijection `G.GraphEnd ≃ G.InfTangle` for any locally finite connected graph. -/
noncomputable def endEquivInfTangleOfLocallyFinite [LocallyFinite G] (hconn : G.Connected) :
    G.GraphEnd ≃ G.InfTangle :=
  Equiv.ofBijective G.endTangle (G.bijective_endTangle_of_locallyFinite hconn)

/-- Definitional expansion of `SimpleGraph.endEquivInfTangleOfLocallyFinite`. -/
lemma endEquivInfTangleOfLocallyFinite_def [LocallyFinite G] (hconn : G.Connected) :
    G.endEquivInfTangleOfLocallyFinite hconn =
      Equiv.ofBijective G.endTangle (G.bijective_endTangle_of_locallyFinite hconn) := rfl

@[simp, grind =] lemma endEquivInfTangleOfLocallyFinite_apply [LocallyFinite G]
    (hconn : G.Connected) (ω : G.GraphEnd) :
    G.endEquivInfTangleOfLocallyFinite hconn ω = G.endTangle ω := rfl

end LocallyFinite

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The infinite star graph $S_{\aleph_0}$ on `Option ℕ`, with center `none` adjacent to every
leaf `some n`. -/
def natStar : SimpleGraph (Option ℕ) where
  Adj u v := (u = none ∧ ∃ n, v = some n) ∨ (v = none ∧ ∃ n, u = some n)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> cases h⟩

/-- Definitional expansion of `SimpleGraph.natStar`. -/
lemma natStar_adj_iff {u v : Option ℕ} :
    natStar.Adj u v ↔ (u = none ∧ ∃ n, v = some n) ∨ (v = none ∧ ∃ n, u = some n) := Iff.rfl

/-- Positive nontrivial witness for `SimpleGraph.IsUltrafilterTangle` and
`SimpleGraph.criticalVertexSet`: the infinite star $S_{\aleph_0}$ admits an ultrafilter tangle
whose critical vertex set is `{none}`. -/
theorem exists_ultrafilterTangle_criticalVertexSet_natStar :
    ∃ (τ : natStar.InfTangle) (hτ : natStar.IsUltrafilterTangle τ),
      natStar.criticalVertexSet τ hτ = {none} := by
  let X₀ : Finset (Option ℕ) := {none}
  have hinf : (natStar.compUnion
      (Set.univ : Set (natStar.ComponentCompl (X₀ : Set (Option ℕ))))).Infinite := by
    rw [compUnion_univ]
    refine (Set.infinite_range_of_injective (Option.some_injective ℕ)).mono ?_
    rintro _ ⟨n, rfl⟩
    simp [X₀]
  obtain ⟨τ, _⟩ := exists_infTangle_mem_tangleUltrafilter hinf
  have hfree_center : X₀ ∈ natStar.freeUltrafilterSeps τ := by
    intro C hC
    have hinfC := compUnion_infinite_of_mem_tangleUltrafilter
      (hC ▸ Ultrafilter.mem_pure.mpr (Set.mem_singleton C))
    obtain ⟨v, hv⟩ := C.nonempty
    have hv_ne : v ≠ none := by
      have := C.notMem_of_mem hv
      simpa [X₀] using this
    obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.mp hv_ne
    have hsub : natStar.compUnion
        ({C} : Set (natStar.ComponentCompl (X₀ : Set (Option ℕ)))) ⊆ {some n} := by
      intro w hw
      obtain ⟨D, hD, hwD⟩ := (mem_compUnion_iff natStar).mp hw
      rw [Set.mem_singleton_iff.mp hD] at hwD
      obtain ⟨p, hp⟩ := C.exists_walk_mem hv hwD
      cases p with
      | nil => exact rfl
      | cons hadj q =>
        rename_i u
        have hu_not : u ∉ (X₀ : Set (Option ℕ)) := C.notMem_of_mem (hp u (by simp))
        rcases hadj with ⟨h1, _⟩ | ⟨rfl, _⟩
        · cases h1
        · exact absurd (Finset.mem_coe.mpr (Finset.mem_singleton_self none)) hu_not
    exact hinfC ((Set.finite_singleton (some n)).subset hsub)
  have hτ : natStar.IsUltrafilterTangle τ := ⟨X₀, hfree_center⟩
  refine ⟨τ, hτ, Finset.Subset.antisymm ?_ ?_⟩
  · exact natStar.criticalVertexSet_subset_of_mem_freeUltrafilterSeps hτ hfree_center
  · rw [Finset.singleton_subset_iff]
    by_contra hnot
    have hemp : natStar.criticalVertexSet τ hτ = ∅ := by
      have hsub := natStar.criticalVertexSet_subset_of_mem_freeUltrafilterSeps hτ hfree_center
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hxe : x = none := Finset.mem_singleton.mp (hsub hx)
      exact hnot (hxe ▸ hx)
    have hconn : natStar.Connected := by
      refine (connected_iff _).mpr ⟨?_, ⟨none⟩⟩
      intro u v
      have hreach : ∀ x : Option ℕ, natStar.Reachable none x := fun x ↦ by
        cases x with
        | none => exact .refl _
        | some n => exact Adj.reachable (Or.inl ⟨rfl, n, rfl⟩)
      exact (hreach u).symm.trans (hreach v)
    have hsub :
        Subsingleton (natStar.ComponentCompl ((∅ : Finset (Option ℕ)) : Set (Option ℕ))) := by
      change Subsingleton
        (natStar.induce ((∅ : Finset (Option ℕ)) : Set (Option ℕ))ᶜ).ConnectedComponent
      rw [Finset.coe_empty, Set.compl_empty]
      have _ := hconn.preconnected.subsingleton_connectedComponent
      exact (induceUnivIso natStar).connectedComponentEquiv.subsingleton
    have hfree_empty : (∅ : Finset (Option ℕ)) ∈ natStar.freeUltrafilterSeps τ :=
      hemp ▸ natStar.criticalVertexSet_mem_freeUltrafilterSeps τ hτ
    let C₀ : natStar.ComponentCompl ((∅ : Finset (Option ℕ)) : Set (Option ℕ)) :=
      natStar.componentComplMk (v := none) (by simp)
    have hpure : natStar.tangleUltrafilter τ ∅ = pure C₀ := by
      rw [eq_pure_iff_singleton_mem]
      have huniv :
          ({C₀} : Set (natStar.ComponentCompl ((∅ : Finset (Option ℕ)) : Set (Option ℕ)))) =
            Set.univ :=
        Set.eq_univ_of_forall fun C ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim C C₀)
      rw [huniv]
      exact Filter.univ_mem
    exact hfree_empty C₀ hpure

/-- Negative nontrivial witness for `SimpleGraph.IsUltrafilterTangle`: the positive end tangle
of `SimpleGraph.hasse ℤ` is not an ultrafilter tangle. -/
theorem not_isUltrafilterTangle_hasseIntPosRay :
    ¬ (hasse ℤ).IsUltrafilterTangle ((hasse ℤ).endTangle hasseIntPosRay.toEnd) :=
  (hasse ℤ).not_isUltrafilterTangle_iff_mem_range_endTangle.mpr ⟨hasseIntPosRay.toEnd, rfl⟩

end Witnesses

end SimpleGraph
