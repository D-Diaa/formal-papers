module

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

import PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Generating Graphs, Frattini Diameter Lifting, and Relative Gaschütz Möbius Formulas

For a group `G`, `Group.generatingGraph G` ($\Gamma(G)$) has vertices `{g : G // g ≠ 1}` with
distinct `x, y` adjacent iff `Subgroup.closure {x.1, y.1} = ⊤`, and
`Group.nonIsolatedGeneratingGraph G` ($\Delta(G)$) is induced on non-isolated vertices
(`Group.IsNonIsolatedInGeneratingGraph`). For `X : Set G`, `Group.IsRelativelyDGenerated G X k`
and `Group.minRelGenerators G X` ($d_X(G)$) capture relative generation. For normal `N ≤ G` in
finite `G`, downward Möbius inversion on `Subgroup G` shows `Group.normalCosetGenFiberCount` is
independent of `g` (`Group.invariantCosetGenCount`, $\phi_{G, N}(X, k)$), yields Gaschütz
relative lifting, and expresses `Group.conditionalGenProb` ($P_{G, N}(X, k)$) as a Möbius sum.

## Main declarations

- `Group.generatingGraph`, `Group.IsNonIsolatedInGeneratingGraph`,
  `Group.nonIsolatedGeneratingGraph`, `Group.nonIsolatedGeneratingGraphInduceIso`,
  `MulEquiv.generatingGraphIso`, `MulEquiv.nonIsolatedGeneratingGraphIso`,
  `Group.nonempty_nonIsolatedGeneratingGraph_iff`,
  `Group.not_isNonIsolatedInGeneratingGraph_of_mem_frattini`,
  `Group.ediam_nonIsolatedGeneratingGraph_le_max_two_quotient_of_le_frattini`,
  `Group.ediam_nonIsolatedGeneratingGraph_le_quotient_of_le_frattini`,
  `Group.ediam_nonIsolatedGeneratingGraph_le_two_iff_forall_exists_common`,
  `Group.ediam_nonIsolatedGeneratingGraph_le_three_of_forall_exists_chain`,
  `Group.IsRelativelyDGenerated`, `Group.minRelGenerators`, `Group.normalCosetGenFiberCount`,
  `Group.conditionalGenProb`, `Group.invariantCosetGenCount`,
  `Group.normalCosetGenFiberCount_eq_sum_mu`, `Group.exists_lift_generators_of_minRelGenerators_le`,
  `Group.conditionalGenProb_eq_sum_mu`, `Group.mem_frattini_two_multiplicative_zmod_four`.
-/

@[expose] public section

open scoped Pointwise

/-! ### Generating graph and non-isolated subgraph -/

namespace Group

variable {G : Type*} [Group G]

variable (G) in
/-- The **generating graph** $\Gamma(G)$ on `{g : G // g ≠ 1}`, with distinct vertices adjacent
iff they generate `G`. -/
def generatingGraph : SimpleGraph {g : G // g ≠ 1} where
  Adj x y := x ≠ y ∧ Subgroup.closure ({x.1, y.1} : Set G) = ⊤
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem generatingGraph_adj {x y : {g : G // g ≠ 1}} :
    (generatingGraph G).Adj x y ↔ x ≠ y ∧ Subgroup.closure ({x.1, y.1} : Set G) = ⊤ := Iff.rfl

/-- If `{a, b}` generates `G`, then `G` is `2`-generated (`Group.IsDGenerated G 2`). -/
theorem isDGenerated_two_of_closure_pair {a b : G}
    (h : Subgroup.closure ({a, b} : Set G) = ⊤) : IsDGenerated G 2 := by
  classical exact ⟨{a, b}, Finset.card_le_two, by simpa using h⟩

/-- `g : G` is **non-isolated in $\Gamma(G)$** if `g ≠ 1` and some `h ≠ 1`, `h ≠ g` satisfies
`Subgroup.closure {g, h} = ⊤`. -/
def IsNonIsolatedInGeneratingGraph (g : G) : Prop :=
  g ≠ 1 ∧ ∃ h : G, h ≠ 1 ∧ g ≠ h ∧ Subgroup.closure ({g, h} : Set G) = ⊤

theorem isNonIsolatedInGeneratingGraph_def {g : G} :
    IsNonIsolatedInGeneratingGraph g ↔
      g ≠ 1 ∧ ∃ h : G, h ≠ 1 ∧ g ≠ h ∧ Subgroup.closure ({g, h} : Set G) = ⊤ := Iff.rfl

/-- A non-identity element is non-isolated in $\Gamma(G)$ iff its neighborhood is nonempty. -/
theorem isNonIsolatedInGeneratingGraph_iff_neighborSet_nonempty (x : {g : G // g ≠ 1}) :
    IsNonIsolatedInGeneratingGraph x.1 ↔ ((generatingGraph G).neighborSet x).Nonempty :=
  ⟨fun ⟨_, h, hh1, hne, hcl⟩ ↦ ⟨⟨h, hh1⟩, mt (congr_arg Subtype.val) hne, hcl⟩,
   fun ⟨⟨h, hh1⟩, hne, hcl⟩ ↦ ⟨x.2, h, hh1, fun heq ↦ hne (Subtype.ext heq), hcl⟩⟩

theorem IsNonIsolatedInGeneratingGraph.ne_one {g : G}
    (hg : IsNonIsolatedInGeneratingGraph g) : g ≠ 1 := hg.1

theorem IsNonIsolatedInGeneratingGraph.exists_closure_eq_top {g : G}
    (hg : IsNonIsolatedInGeneratingGraph g) : ∃ h : G, Subgroup.closure ({g, h} : Set G) = ⊤ :=
  let ⟨_, h, _, _, hcl⟩ := hg; ⟨h, hcl⟩

theorem IsNonIsolatedInGeneratingGraph.isDGenerated_two {g : G}
    (hg : IsNonIsolatedInGeneratingGraph g) : IsDGenerated G 2 :=
  let ⟨_, hcl⟩ := hg.exists_closure_eq_top; isDGenerated_two_of_closure_pair hcl

variable (G) in
/-- The **non-isolated generating graph** $\Delta(G)$ on non-isolated vertices of $\Gamma(G)$. -/
def nonIsolatedGeneratingGraph : SimpleGraph {g : G // IsNonIsolatedInGeneratingGraph g} where
  Adj x y := x.1 ≠ y.1 ∧ Subgroup.closure ({x.1, y.1} : Set G) = ⊤
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem nonIsolatedGeneratingGraph_adj
    {x y : {g : G // IsNonIsolatedInGeneratingGraph g}} :
    (nonIsolatedGeneratingGraph G).Adj x y ↔
      x.1 ≠ y.1 ∧ Subgroup.closure ({x.1, y.1} : Set G) = ⊤ := Iff.rfl

variable (G) in
/-- Canonical isomorphism identifying `Group.nonIsolatedGeneratingGraph G` with the induced
subgraph of `Group.generatingGraph G` on non-isolated vertices. -/
def nonIsolatedGeneratingGraphInduceIso :
    nonIsolatedGeneratingGraph G ≃g
      (generatingGraph G).induce {x : {g : G // g ≠ 1} | IsNonIsolatedInGeneratingGraph x.1} where
  toFun x := ⟨⟨x.1, x.2.ne_one⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro x y; simp [Subtype.ext_iff]

@[simp, grind =] theorem nonIsolatedGeneratingGraphInduceIso_apply_val
    (x : {g : G // IsNonIsolatedInGeneratingGraph g}) :
    ((nonIsolatedGeneratingGraphInduceIso G x : {g : G // g ≠ 1}) : G) = x.1 := rfl

@[simp, grind =] theorem nonIsolatedGeneratingGraphInduceIso_symm_apply_val
    (y : {x : {g : G // g ≠ 1} | IsNonIsolatedInGeneratingGraph x.1}) :
    ((nonIsolatedGeneratingGraphInduceIso G).symm y : G) = y.1.1 := rfl

end Group

/-! ### Graph isomorphisms induced by group isomorphisms -/

private lemma closure_pair_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (a b : G) :
    Subgroup.closure ({e a, e b} : Set H) = ⊤ ↔ Subgroup.closure ({a, b} : Set G) = ⊤ := by
  rw [show Subgroup.closure ({e a, e b} : Set H) =
      (Subgroup.closure ({a, b} : Set G)).map e.toMonoidHom from by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Subgroup.map_top_of_surjective _ e.surjective]⟩
  have hc := congr_arg (Subgroup.comap e.toMonoidHom) h
  rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at hc

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

@[simp, grind =] theorem isNonIsolatedInGeneratingGraph_map_iff (e : G ≃* H) (g : G) :
    Group.IsNonIsolatedInGeneratingGraph (e g) ↔ Group.IsNonIsolatedInGeneratingGraph g :=
  ⟨fun ⟨hg1, h, hh1, hne, hcl⟩ ↦ ⟨fun h0 ↦ hg1 (h0 ▸ map_one e), e.symm h,
      fun h0 ↦ hh1 (by simpa using congr_arg e h0), fun h0 ↦ hne (by simpa using congr_arg e h0),
      (closure_pair_map_mulEquiv e g (e.symm h)).mp (by simpa using hcl)⟩,
   fun ⟨hg1, h, hh1, hne, hcl⟩ ↦ ⟨fun h0 ↦ hg1 (e.injective (h0.trans (map_one e).symm)), e h,
      fun h0 ↦ hh1 (e.injective (h0.trans (map_one e).symm)), fun h0 ↦ hne (e.injective h0),
      (closure_pair_map_mulEquiv e g h).mpr hcl⟩⟩

/-- Graph isomorphism `Group.generatingGraph G ≃g Group.generatingGraph H` induced by `e`. -/
def generatingGraphIso (e : G ≃* H) : Group.generatingGraph G ≃g Group.generatingGraph H where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective (h.trans (map_one e).symm))⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (e.symm.injective (h.trans (map_one e.symm).symm))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y; simp only [Group.generatingGraph_adj, ne_eq, Subtype.ext_iff, Equiv.coe_fn_mk,
      e.injective.eq_iff, closure_pair_map_mulEquiv]

@[simp, grind =] theorem generatingGraphIso_apply_val (e : G ≃* H) (x : {g : G // g ≠ 1}) :
    (e.generatingGraphIso x : H) = e x.1 := rfl

@[simp, grind =] theorem generatingGraphIso_symm_apply_val (e : G ≃* H) (y : {h : H // h ≠ 1}) :
    (e.generatingGraphIso.symm y : G) = e.symm y.1 := rfl

/-- Graph isomorphism `Group.nonIsolatedGeneratingGraph G ≃g Group.nonIsolatedGeneratingGraph H`
induced by `e : G ≃* H`. -/
def nonIsolatedGeneratingGraphIso (e : G ≃* H) :
    Group.nonIsolatedGeneratingGraph G ≃g Group.nonIsolatedGeneratingGraph H where
  toFun x := ⟨e x.1, (e.isNonIsolatedInGeneratingGraph_map_iff x.1).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (e.symm.isNonIsolatedInGeneratingGraph_map_iff y.1).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y; simp only [Group.nonIsolatedGeneratingGraph_adj, ne_eq, Equiv.coe_fn_mk,
      e.injective.eq_iff, closure_pair_map_mulEquiv]

@[simp, grind =] theorem nonIsolatedGeneratingGraphIso_apply_val (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInGeneratingGraph g}) :
    (e.nonIsolatedGeneratingGraphIso x : H) = e x.1 := rfl

@[simp, grind =] theorem nonIsolatedGeneratingGraphIso_symm_apply_val (e : G ≃* H)
    (y : {h : H // Group.IsNonIsolatedInGeneratingGraph h}) :
    (e.nonIsolatedGeneratingGraphIso.symm y : G) = e.symm y.1 := rfl

/-- Isomorphic groups have equal extended diameter on $\Delta(G)$. -/
theorem ediam_nonIsolatedGeneratingGraph (e : G ≃* H) :
    (Group.nonIsolatedGeneratingGraph G).ediam = (Group.nonIsolatedGeneratingGraph H).ediam := by
  let iso := e.nonIsolatedGeneratingGraphIso
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist, SimpleGraph.ediam_eq_iSup_iSup_edist,
    ← iso.surjective.iSup_comp]
  exact iSup_congr fun u ↦ by
    rw [← iso.surjective.iSup_comp]; exact iSup_congr fun v ↦ (iso.edist_eq u v).symm

/-- Isomorphic groups have equal diameter on $\Delta(G)$. -/
theorem diam_nonIsolatedGeneratingGraph (e : G ≃* H) :
    (Group.nonIsolatedGeneratingGraph G).diam = (Group.nonIsolatedGeneratingGraph H).diam :=
  congr_arg ENat.toNat e.ediam_nonIsolatedGeneratingGraph

/-- Isomorphic groups have equivalent preconnectedness of $\Delta(G)$. -/
theorem preconnected_nonIsolatedGeneratingGraph_iff (e : G ≃* H) :
    (Group.nonIsolatedGeneratingGraph G).Preconnected ↔
      (Group.nonIsolatedGeneratingGraph H).Preconnected :=
  let iso := e.nonIsolatedGeneratingGraphIso
  ⟨fun h u v ↦ by simpa using (h (iso.symm u) (iso.symm v)).map iso.toHom,
   fun h u v ↦ by simpa using (h (iso u) (iso v)).map iso.symm.toHom⟩

/-- Isomorphic groups have equivalent connectedness of $\Delta(G)$. -/
theorem connected_nonIsolatedGeneratingGraph_iff (e : G ≃* H) :
    (Group.nonIsolatedGeneratingGraph G).Connected ↔
      (Group.nonIsolatedGeneratingGraph H).Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff,
    e.preconnected_nonIsolatedGeneratingGraph_iff]
  exact and_congr_right fun _ ↦ e.nonIsolatedGeneratingGraphIso.toEquiv.nonempty_congr

end MulEquiv

/-! ### Structural properties, Frattini lifting, and diameter criteria -/

namespace Group

variable {G : Type*} [Group G]

private lemma closure_image_mk'_eq_top_iff {N : Subgroup G} [N.Normal] (S : Set G) :
    Subgroup.closure (QuotientGroup.mk' N '' S) = ⊤ ↔ Subgroup.closure S ⊔ N = ⊤ := by
  rw [← MonoidHom.map_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congr_arg (Subgroup.comap (QuotientGroup.mk' N)) h
    rwa [QuotientGroup.comap_map_mk', Subgroup.comap_top, sup_comm] at hc
  · have hm := congr_arg (Subgroup.map (QuotientGroup.mk' N)) h
    rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hm

private lemma closure_pair_quotient_eq_top_iff {N : Subgroup G} [N.Normal] (a b : G) :
    Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set (G ⧸ N)) = ⊤ ↔
      Subgroup.closure ({a, b} : Set G) ⊔ N = ⊤ := by
  simpa only [Set.image_pair] using closure_image_mk'_eq_top_iff (N := N) ({a, b} : Set G)

private lemma pair_ne_one_and_ne_of_closure_eq_top {a b : G} (hnc : ¬ IsCyclic G)
    (hcl : Subgroup.closure ({a, b} : Set G) = ⊤) : a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b :=
  ⟨by rintro rfl; exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨b, eq_top_iff.mpr <|
      hcl ▸ (Subgroup.closure_le _).mpr (Set.pair_subset (one_mem _) (Subgroup.mem_zpowers b))⟩),
   by rintro rfl; exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, eq_top_iff.mpr <|
      hcl ▸ (Subgroup.closure_le _).mpr (Set.pair_subset (Subgroup.mem_zpowers a) (one_mem _))⟩),
   by rintro rfl; exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, by
      rwa [Subgroup.zpowers_eq_closure, ← Set.pair_eq_singleton]⟩)⟩

/-- In a non-cyclic group `G`, any element of a generating pair is non-isolated in $\Gamma(G)$. -/
theorem isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic {a b : G}
    (hnc : ¬ IsCyclic G) (hcl : Subgroup.closure ({a, b} : Set G) = ⊤) :
    IsNonIsolatedInGeneratingGraph a :=
  let ⟨ha, hb, hab⟩ := pair_ne_one_and_ne_of_closure_eq_top hnc hcl; ⟨ha, b, hb, hab, hcl⟩

private lemma adj_nonIsolated_of_closure (u v : Subtype (IsNonIsolatedInGeneratingGraph (G := G)))
    (hnc : ¬ IsCyclic G) (hcl : Subgroup.closure ({u.1, v.1} : Set G) = ⊤) :
    (nonIsolatedGeneratingGraph G).Adj u v :=
  ⟨(pair_ne_one_and_ne_of_closure_eq_top hnc hcl).2.2, hcl⟩

private def nonIsoMk (hnc : ¬ IsCyclic G) {a b : G}
    (hcl : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Subtype (IsNonIsolatedInGeneratingGraph (G := G)) :=
  ⟨a, isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic hnc hcl⟩

/-- If `G` is not `2`-generated, then `Group.generatingGraph G` is edgeless (`⊥`). -/
theorem generatingGraph_eq_bot_of_not_isDGenerated (h : ¬ IsDGenerated G 2) :
    generatingGraph G = ⊥ := by
  ext x y; exact ⟨fun hadj ↦ (h (isDGenerated_two_of_closure_pair hadj.2)).elim, False.elim⟩

/-- If `G` is not `2`-generated, then the vertex type of $\Delta(G)$ is empty. -/
theorem isEmpty_nonIsolatedGeneratingGraph_of_not_isDGenerated (h : ¬ IsDGenerated G 2) :
    IsEmpty {g : G // IsNonIsolatedInGeneratingGraph g} := ⟨fun x ↦ h x.2.isDGenerated_two⟩

/-- For finite `G`, $\Delta(G)$ is nonempty iff `G` is `2`-generated and `3 ≤ Nat.card G`. -/
theorem nonempty_nonIsolatedGeneratingGraph_iff [Finite G] :
    Nonempty {g : G // IsNonIsolatedInGeneratingGraph g} ↔ IsDGenerated G 2 ∧ 3 ≤ Nat.card G := by
  classical
  cases nonempty_fintype G
  refine ⟨fun ⟨⟨g, hg1, h, hh1, hne, hcl⟩⟩ ↦ ⟨isDGenerated_two_of_closure_pair hcl, ?_⟩,
    fun ⟨h2, hcard⟩ ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card]
    have hc : ({(1 : G), g, h} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hg1.symm, hh1.symm]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact hc ▸ Finset.card_le_univ _
  · by_cases hcyc : IsCyclic G
    · obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
      have ha1 : a ≠ 1 := by
        rintro rfl; rw [Subgroup.zpowers_one_eq_bot] at ha
        have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦
          (Subgroup.mem_bot.mp (ha.symm ▸ Subgroup.mem_top x)).trans
            (Subgroup.mem_bot.mp (ha.symm ▸ Subgroup.mem_top y)).symm⟩
        rw [Nat.card_eq_fintype_card] at hcard; omega
      obtain ⟨b, hb⟩ : ∃ b : G, b ∉ ({(1 : G), a} : Finset G) := by
        by_contra! hall
        have := Finset.eq_univ_iff_forall.mpr hall ▸ Finset.card_le_two (a := (1 : G)) (b := a)
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact ⟨⟨a, ha1, b, hb.1, Ne.symm hb.2, eq_top_iff.mpr
        (ha ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))⟩⟩
    · obtain ⟨s, hs⟩ := isDGenerated_iff_exists_fin_range.mp h2
      have hp : Set.range s = ({s 0, s 1} : Set G) := by ext; simp [Fin.exists_fin_two, eq_comm]
      exact ⟨⟨s 0, isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic hcyc (hp ▸ hs)⟩⟩

/-- In non-cyclic FG `G`, every element of `frattini G` is isolated in $\Gamma(G)$. -/
theorem not_isNonIsolatedInGeneratingGraph_of_mem_frattini [Group.FG G] (hnc : ¬ IsCyclic G)
    {g : G} (hg : g ∈ frattini G) : ¬ IsNonIsolatedInGeneratingGraph g := by
  have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
  rintro ⟨_, h, _, _, hcl⟩
  exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨h, frattini_nongenerating <| eq_top_iff.mpr <|
    hcl ▸ (Subgroup.closure_le _).mpr (Set.pair_subset (Subgroup.mem_sup_right hg)
      (Subgroup.mem_sup_left (Subgroup.mem_zpowers h)))⟩)

/-- In FG `G` with normal `N ≤ frattini G`, any pair generating `G ⧸ N` generates `G`. -/
theorem closure_pair_eq_top_of_quotient_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) {a b : G}
    (hq : Subgroup.closure ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Set (G ⧸ N)) = ⊤) :
    Subgroup.closure ({a, b} : Set G) = ⊤ := by
  have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
  exact frattini_nongenerating
    (eq_top_iff.mpr ((closure_pair_quotient_eq_top_iff a b).mp hq ▸ sup_le_sup_left hN _))

private lemma not_isCyclic_quotient_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) (hnc : ¬ IsCyclic G) : ¬ IsCyclic (G ⧸ N) := fun hcyc ↦ by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
  have ha := closure_pair_eq_top_of_quotient_of_le_frattini hN (a := a) (b := a)
    (by rwa [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure])
  rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure] at ha
  exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, ha⟩)

/-- In non-cyclic FG `G` with normal `N ≤ frattini G`, projecting a non-isolated vertex of
$\Gamma(G)$ gives a non-isolated vertex of $\Gamma(G / N)$. -/
theorem isNonIsolatedInGeneratingGraph_quotient_of_le_frattini [Group.FG G] {N : Subgroup G}
    [N.Normal] (hN : N ≤ frattini G) (hnc : ¬ IsCyclic G) {g : G}
    (hg : IsNonIsolatedInGeneratingGraph g) :
    IsNonIsolatedInGeneratingGraph (QuotientGroup.mk' N g) :=
  let ⟨h, hcl⟩ := hg.exists_closure_eq_top
  isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic
    (not_isCyclic_quotient_of_le_frattini hN hnc)
    ((closure_pair_quotient_eq_top_iff g h).mpr (by rw [hcl, top_sup_eq]))

private lemma lift_walk_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) (hnc : ¬ IsCyclic G) :
    ∀ {u' v' : Subtype (IsNonIsolatedInGeneratingGraph (G := G ⧸ N))}
      (p : (nonIsolatedGeneratingGraph (G ⧸ N)).Walk u' v'), 0 < p.length →
      ∀ (u v : Subtype (IsNonIsolatedInGeneratingGraph (G := G))),
        QuotientGroup.mk' N u.1 = u'.1 → QuotientGroup.mk' N v.1 = v'.1 →
        ∃ q : (nonIsolatedGeneratingGraph G).Walk u v, q.length = p.length
  | _, _, .nil, hpos, _, _, _, _ => (Nat.lt_irrefl 0 hpos).elim
  | _, _, .cons hxy .nil, _, u, v, hu, hv =>
    ⟨.cons (adj_nonIsolated_of_closure u v hnc <|
      closure_pair_eq_top_of_quotient_of_le_frattini hN (by rw [hu, hv]; exact hxy.2)) .nil, rfl⟩
  | _, _, .cons (v := y') hxy (.cons hyz p), _, u, v, hu, hv => by
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective N y'.1
    have hcl := closure_pair_eq_top_of_quotient_of_le_frattini hN (a := u.1) (b := b)
      (by rw [hu, hb]; exact hxy.2)
    let y := nonIsoMk hnc (by rwa [Set.pair_comm] : Subgroup.closure ({b, u.1} : Set G) = ⊤)
    obtain ⟨q, hq⟩ := lift_walk_of_le_frattini hN hnc (.cons hyz p) (Nat.succ_pos _) y v hb hv
    exact ⟨.cons (adj_nonIsolated_of_closure u y hnc hcl) q, by simp [hq]⟩

/-- **Frattini diameter lifting.** For non-cyclic finitely generated `G` and normal
`N ≤ frattini G`, `ediam Δ(G) ≤ max 2 (ediam Δ(G / N))`. Sharp on $Q_8$ modulo $\Phi(Q_8)$, where
$\Delta(Q_8 / \Phi(Q_8)) \cong K_3$ has diameter `1` while $\Delta(Q_8)$ has diameter `2`. -/
theorem ediam_nonIsolatedGeneratingGraph_le_max_two_quotient_of_le_frattini [Group.FG G]
    {N : Subgroup G} [N.Normal] (hN : N ≤ frattini G) (hnc : ¬ IsCyclic G) :
    (nonIsolatedGeneratingGraph G).ediam ≤ max 2 (nonIsolatedGeneratingGraph (G ⧸ N)).ediam := by
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v; · subst huv; simp
  let u' : Subtype IsNonIsolatedInGeneratingGraph :=
    ⟨QuotientGroup.mk' N u.1, isNonIsolatedInGeneratingGraph_quotient_of_le_frattini hN hnc u.2⟩
  let v' : Subtype IsNonIsolatedInGeneratingGraph :=
    ⟨QuotientGroup.mk' N v.1, isNonIsolatedInGeneratingGraph_quotient_of_le_frattini hN hnc v.2⟩
  by_cases hqeq : u' = v'
  · obtain ⟨w, hcl_uw⟩ := u.2.exists_closure_eq_top
    have hmk : QuotientGroup.mk' N u.1 = QuotientGroup.mk' N v.1 := congr_arg Subtype.val hqeq
    have hcl_vw := closure_pair_eq_top_of_quotient_of_le_frattini hN (a := v.1) (b := w) <| by
      rw [← hmk]; exact (closure_pair_quotient_eq_top_iff u.1 w).mpr (by rw [hcl_uw, top_sup_eq])
    let wv := nonIsoMk hnc (by rwa [Set.pair_comm] : Subgroup.closure ({w, u.1} : Set G) = ⊤)
    exact (SimpleGraph.Walk.cons (adj_nonIsolated_of_closure u wv hnc hcl_uw)
      (.cons (adj_nonIsolated_of_closure wv v hnc (by rwa [Set.pair_comm])) .nil)).edist_le.trans
      (le_max_left _ _)
  · refine le_trans (le_trans ?_ (SimpleGraph.edist_le_ediam (u := u') (v := v')))
      (le_max_right _ _)
    by_cases htop : (nonIsolatedGeneratingGraph (G ⧸ N)).edist u' v' = ⊤; · simp [htop]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
      hqeq (SimpleGraph.edist_eq_zero_iff.mp (by rw [← hk, h0]; rfl))
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    obtain ⟨q, hq⟩ := lift_walk_of_le_frattini hN hnc p (hp ▸ hkpos) u v rfl rfl
    rw [← hk, ← hp, ← hq]; exact q.edist_le

/-- If `N ≤ frattini G` is normal in non-cyclic finitely generated `G` and `2 ≤ ediam Δ(G / N)`,
then `ediam Δ(G) ≤ ediam Δ(G / N)`. -/
theorem ediam_nonIsolatedGeneratingGraph_le_quotient_of_le_frattini [Group.FG G]
    {N : Subgroup G} [N.Normal] (hN : N ≤ frattini G) (hnc : ¬ IsCyclic G)
    (h2 : 2 ≤ (nonIsolatedGeneratingGraph (G ⧸ N)).ediam) :
    (nonIsolatedGeneratingGraph G).ediam ≤ (nonIsolatedGeneratingGraph (G ⧸ N)).ediam :=
  (ediam_nonIsolatedGeneratingGraph_le_max_two_quotient_of_le_frattini hN hnc).trans
    (max_le h2 le_rfl)

/-- In any cyclic group `G`, any two elements share a common complementary generator. -/
theorem exists_closure_pair_common_of_isCyclic [IsCyclic G] (a₁ a₂ : G) :
    ∃ b : G, Subgroup.closure ({a₁, b} : Set G) = ⊤ ∧ Subgroup.closure ({a₂, b} : Set G) = ⊤ :=
  let ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  ⟨g, eq_top_iff.mpr (hg ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))),
    eq_top_iff.mpr (hg ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))⟩

/-- For any cyclic group `G`, `(nonIsolatedGeneratingGraph G).ediam ≤ 2`. -/
theorem ediam_nonIsolatedGeneratingGraph_le_two_of_isCyclic [IsCyclic G] :
    (nonIsolatedGeneratingGraph G).ediam ≤ 2 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  have hgen : ∀ x : G, Subgroup.closure ({x, g} : Set G) = ⊤ := fun x ↦
    eq_top_iff.mpr (hg ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v; · subst huv; simp
  by_cases hug : u.1 = g
  · exact ((SimpleGraph.edist_eq_one_iff_adj (G := nonIsolatedGeneratingGraph G)).mpr
      ⟨mt Subtype.ext huv, by rw [hug, Set.pair_comm]; exact hgen v.1⟩).le.trans (by decide)
  by_cases hvg : v.1 = g
  · exact ((SimpleGraph.edist_eq_one_iff_adj (G := nonIsolatedGeneratingGraph G)).mpr
      ⟨mt Subtype.ext huv, by rw [hvg]; exact hgen u.1⟩).le.trans (by decide)
  have hg1 : g ≠ 1 := fun h1 ↦ by
    subst h1; rw [Subgroup.zpowers_one_eq_bot] at hg
    exact u.2.ne_one (Subgroup.mem_bot.mp (hg.symm ▸ Subgroup.mem_top u.1))
  let w : Subtype IsNonIsolatedInGeneratingGraph :=
    ⟨g, hg1, u.1, u.2.ne_one, Ne.symm hug, by rw [Set.pair_comm]; exact hgen u.1⟩
  have huw : (nonIsolatedGeneratingGraph G).Adj u w := ⟨hug, hgen u.1⟩
  have hwv : (nonIsolatedGeneratingGraph G).Adj w v :=
    ⟨Ne.symm hvg, by rw [Set.pair_comm]; exact hgen v.1⟩
  exact (SimpleGraph.Walk.cons huw (.cons hwv .nil)).edist_le

private lemma exists_common_of_closure_pair {a₁ a₂ : G}
    (h : Subgroup.closure ({a₁, a₂} : Set G) = ⊤) :
    ∃ b : G, Subgroup.closure ({a₁, b} : Set G) = ⊤ ∧ Subgroup.closure ({a₂, b} : Set G) = ⊤ := by
  refine ⟨a₁ * a₂, eq_top_iff.mpr (h ▸ (Subgroup.closure_le _).mpr ?_),
    eq_top_iff.mpr (h ▸ (Subgroup.closure_le _).mpr ?_)⟩
  · refine Set.pair_subset (Subgroup.subset_closure (by simp)) ?_
    simpa [inv_mul_cancel_left] using Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : a₁ ∈ ({a₁, a₁ * a₂} : Set G))))
      (Subgroup.subset_closure (by simp : a₁ * a₂ ∈ ({a₁, a₁ * a₂} : Set G)))
  · refine Set.pair_subset ?_ (Subgroup.subset_closure (by simp))
    simpa [mul_inv_cancel_right] using Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp : a₁ * a₂ ∈ ({a₂, a₁ * a₂} : Set G)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : a₂ ∈ ({a₂, a₁ * a₂} : Set G))))

/-- In any Klein four-group `G`, any two generating pairs admit a common complementary generator. -/
theorem exists_closure_pair_common_of_isKleinFour [IsKleinFour G] {a₁ b₁ a₂ b₂ : G}
    (h₁ : Subgroup.closure ({a₁, b₁} : Set G) = ⊤)
    (h₂ : Subgroup.closure ({a₂, b₂} : Set G) = ⊤) :
    ∃ b : G, Subgroup.closure ({a₁, b} : Set G) = ⊤ ∧ Subgroup.closure ({a₂, b} : Set G) = ⊤ := by
  classical
  have : Finite G := IsKleinFour.instFinite; cases nonempty_fintype G
  by_cases heq : a₁ = a₂; · subst heq; exact ⟨b₁, h₁, h₁⟩
  refine exists_common_of_closure_pair (eq_top_iff.mpr fun x _ ↦ ?_)
  have hx : x ∈ ({a₁ * a₂, a₁, a₂, (1 : G)} : Finset G) := IsKleinFour.eq_finset_univ
    (pair_ne_one_and_ne_of_closure_eq_top IsKleinFour.not_isCyclic h₁).1
    (pair_ne_one_and_ne_of_closure_eq_top IsKleinFour.not_isCyclic h₂).1 heq ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · exact one_mem _

/-- **Algebraic common-neighbor characterization of `ediam Δ(G) ≤ 2`.** -/
theorem ediam_nonIsolatedGeneratingGraph_le_two_iff_forall_exists_common :
    (nonIsolatedGeneratingGraph G).ediam ≤ 2 ↔
      ∀ a₁ b₁ a₂ b₂ : G, Subgroup.closure ({a₁, b₁} : Set G) = ⊤ →
        Subgroup.closure ({a₂, b₂} : Set G) = ⊤ →
        ∃ b : G, Subgroup.closure ({a₁, b} : Set G) = ⊤ ∧
          Subgroup.closure ({a₂, b} : Set G) = ⊤ := by
  by_cases hcyc : IsCyclic G
  · exact ⟨fun _ a₁ _ a₂ _ _ _ ↦ exists_closure_pair_common_of_isCyclic a₁ a₂,
      fun _ ↦ ediam_nonIsolatedGeneratingGraph_le_two_of_isCyclic⟩
  refine ⟨fun hdiam a₁ b₁ a₂ b₂ h₁ h₂ ↦ ?_,
    fun hcommon ↦ SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_⟩
  · let u := nonIsoMk hcyc h₁; let v := nonIsoMk hcyc h₂
    have hdist := (SimpleGraph.edist_le_ediam (G := nonIsolatedGeneratingGraph G)
      (u := u) (v := v)).trans hdiam
    by_cases h0 : (nonIsolatedGeneratingGraph G).edist u v = 0
    · cases congr_arg Subtype.val (SimpleGraph.edist_eq_zero_iff.mp h0); exact ⟨b₁, h₁, h₁⟩
    by_cases h1 : (nonIsolatedGeneratingGraph G).edist u v = 1
    · exact exists_common_of_closure_pair (SimpleGraph.edist_eq_one_iff_adj.mp h1).2
    have h2 : (nonIsolatedGeneratingGraph G).edist u v = 2 := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hdist)
      rw [← hk] at hdist h0 h1 ⊢
      have : k ≤ 2 := by exact_mod_cast hdist
      have : k ≠ 0 := fun h ↦ h0 (by simp [h]); have : k ≠ 1 := fun h ↦ h1 (by simp [h])
      simp [show k = 2 by omega]
    obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.mp h2).2.2
    rw [SimpleGraph.mem_commonNeighbors] at hw; exact ⟨w.1, hw.1.2, hw.2.2⟩
  · obtain ⟨b₁, hb₁⟩ := u.2.exists_closure_eq_top; obtain ⟨b₂, hb₂⟩ := v.2.exists_closure_eq_top
    obtain ⟨b, h₁, h₂⟩ := hcommon u.1 b₁ v.1 b₂ hb₁ hb₂
    let w := nonIsoMk hcyc (by rwa [Set.pair_comm] : Subgroup.closure ({b, u.1} : Set G) = ⊤)
    exact (SimpleGraph.Walk.cons (adj_nonIsolated_of_closure u w hcyc h₁)
      (.cons (adj_nonIsolated_of_closure w v hcyc (by rwa [Set.pair_comm])) .nil)).edist_le

section CommonNeighbor
variable (hcommon : ∀ a₁ b₁ a₂ b₂ : G, Subgroup.closure ({a₁, b₁} : Set G) = ⊤ →
  Subgroup.closure ({a₂, b₂} : Set G) = ⊤ →
  ∃ b : G, Subgroup.closure ({a₁, b} : Set G) = ⊤ ∧ Subgroup.closure ({a₂, b} : Set G) = ⊤)
include hcommon
/-- Common-neighbor criterion for `ediam Δ(G) ≤ 2`. -/
theorem ediam_nonIsolatedGeneratingGraph_le_two_of_forall_exists_common :
    (nonIsolatedGeneratingGraph G).ediam ≤ 2 :=
  ediam_nonIsolatedGeneratingGraph_le_two_iff_forall_exists_common.mpr hcommon

theorem preconnected_nonIsolatedGeneratingGraph_of_forall_exists_common :
    (nonIsolatedGeneratingGraph G).Preconnected :=
  SimpleGraph.preconnected_of_ediam_ne_top <| ne_top_of_le_ne_top (by decide)
    (ediam_nonIsolatedGeneratingGraph_le_two_of_forall_exists_common hcommon)

theorem diam_nonIsolatedGeneratingGraph_le_two_of_forall_exists_common :
    (nonIsolatedGeneratingGraph G).diam ≤ 2 := by
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat
    (ediam_nonIsolatedGeneratingGraph_le_two_of_forall_exists_common hcommon) (by decide)
end CommonNeighbor

/-- Converse: `ediam Δ(G) ≤ 2` implies the algebraic common-neighbor property. -/
theorem forall_exists_common_of_ediam_nonIsolatedGeneratingGraph_le_two
    (hdiam : (nonIsolatedGeneratingGraph G).ediam ≤ 2) :
    ∀ a₁ b₁ a₂ b₂ : G, Subgroup.closure ({a₁, b₁} : Set G) = ⊤ →
      Subgroup.closure ({a₂, b₂} : Set G) = ⊤ →
      ∃ b : G, Subgroup.closure ({a₁, b} : Set G) = ⊤ ∧ Subgroup.closure ({a₂, b} : Set G) = ⊤ :=
  ediam_nonIsolatedGeneratingGraph_le_two_iff_forall_exists_common.mp hdiam

section ThreeStepChain
variable (hchain : ∀ a₁ b₁ a₂ b₂ : G, Subgroup.closure ({a₁, b₁} : Set G) = ⊤ →
  Subgroup.closure ({a₂, b₂} : Set G) = ⊤ →
  ∃ c₁ c₂ : G, Subgroup.closure ({a₁, c₁} : Set G) = ⊤ ∧
    Subgroup.closure ({c₁, c₂} : Set G) = ⊤ ∧ Subgroup.closure ({c₂, a₂} : Set G) = ⊤)
include hchain
/-- **Algebraic $3$-step chain criterion for `ediam Δ(G) ≤ 3`.** -/
theorem ediam_nonIsolatedGeneratingGraph_le_three_of_forall_exists_chain :
    (nonIsolatedGeneratingGraph G).ediam ≤ 3 := by
  by_cases hcyc : IsCyclic G
  · exact ediam_nonIsolatedGeneratingGraph_le_two_of_isCyclic.trans (by decide)
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨b₁, hb₁⟩ := u.2.exists_closure_eq_top; obtain ⟨b₂, hb₂⟩ := v.2.exists_closure_eq_top
  obtain ⟨c₁, c₂, h₁, h₂, h₃⟩ := hchain u.1 b₁ v.1 b₂ hb₁ hb₂
  let w₁ := nonIsoMk hcyc h₂; let w₂ := nonIsoMk hcyc h₃
  exact (SimpleGraph.Walk.cons (adj_nonIsolated_of_closure u w₁ hcyc h₁)
    (.cons (adj_nonIsolated_of_closure w₁ w₂ hcyc h₂)
      (.cons (adj_nonIsolated_of_closure w₂ v hcyc h₃) .nil))).edist_le

theorem preconnected_nonIsolatedGeneratingGraph_of_forall_exists_chain :
    (nonIsolatedGeneratingGraph G).Preconnected :=
  SimpleGraph.preconnected_of_ediam_ne_top <| ne_top_of_le_ne_top (by decide)
    (ediam_nonIsolatedGeneratingGraph_le_three_of_forall_exists_chain hchain)

theorem diam_nonIsolatedGeneratingGraph_le_three_of_forall_exists_chain :
    (nonIsolatedGeneratingGraph G).diam ≤ 3 := by
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat
    (ediam_nonIsolatedGeneratingGraph_le_three_of_forall_exists_chain hchain) (by decide)
end ThreeStepChain

/-- When $\Delta(G)$ is nonempty and `ediam ≠ ⊤`, it is connected and `diam = ediam.toNat`. -/
theorem connected_nonIsolatedGeneratingGraph_of_ediam_ne_top
    [Nonempty {g : G // IsNonIsolatedInGeneratingGraph g}]
    (h : (nonIsolatedGeneratingGraph G).ediam ≠ ⊤) :
    (nonIsolatedGeneratingGraph G).Connected ∧
      (nonIsolatedGeneratingGraph G).diam = (nonIsolatedGeneratingGraph G).ediam.toNat :=
  ⟨SimpleGraph.connected_of_ediam_ne_top h, rfl⟩

/-! ### Relative generation, Gaschütz relative lifting, and Möbius probability formula -/

section RelativeDefs
variable (G)
/-- `G` is **relatively `k`-generated over `X`** if `X ∪ Set.range g` generates `G` for some
`g : Fin k → G`. -/
def IsRelativelyDGenerated (X : Set G) (k : ℕ) : Prop :=
  ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) = ⊤

theorem isRelativelyDGenerated_def (X : Set G) (k : ℕ) :
    IsRelativelyDGenerated G X k ↔
      ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) = ⊤ := Iff.rfl

/-- Relative `k`-generation over `∅` coincides with `Group.IsDGenerated G k`. -/
theorem isRelativelyDGenerated_empty_iff_isDGenerated (k : ℕ) :
    IsRelativelyDGenerated G ∅ k ↔ IsDGenerated G k := by
  rw [isRelativelyDGenerated_def, isDGenerated_iff_exists_fin_range]; simp

/-- The **minimal relative generator count** $d_X(G)$ of `G` over `X : Set G`. -/
noncomputable def minRelGenerators (X : Set G) : ℕ := sInf {k : ℕ | IsRelativelyDGenerated G X k}

theorem minRelGenerators_def (X : Set G) :
    minRelGenerators G X = sInf {k : ℕ | IsRelativelyDGenerated G X k} := rfl

/-- The **coset generating fiber count** for `g : Fin k → G`. -/
noncomputable def normalCosetGenFiberCount (N : Subgroup G) (X : Set G) {k : ℕ}
    (g : Fin k → G) : ℕ :=
  Nat.card {n : Fin k → N // Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) = ⊤}

theorem normalCosetGenFiberCount_def (N : Subgroup G) (X : Set G) {k : ℕ} (g : Fin k → G) :
    normalCosetGenFiberCount G N X g = Nat.card {n : Fin k → N //
      Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) = ⊤} := rfl

/-- The **conditional generating probability** $P_{G, N}(X, k)$. -/
noncomputable def conditionalGenProb (N : Subgroup G) (X : Set G) (k : ℕ) : ℚ :=
  (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) = ⊤} : ℚ) /
    (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤} : ℚ)

theorem conditionalGenProb_def (N : Subgroup G) (X : Set G) (k : ℕ) :
    conditionalGenProb G N X k =
      (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) = ⊤} : ℚ) /
        (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤} : ℚ) := rfl

/-- The **invariant coset generating count** $\phi_{G, N}(X, k)$. -/
noncomputable def invariantCosetGenCount (N : Subgroup G) (X : Set G) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤ then
    normalCosetGenFiberCount G N X h.choose else 0
end RelativeDefs

theorem IsRelativelyDGenerated.mono {X : Set G} {k₁ k₂ : ℕ}
    (h : IsRelativelyDGenerated G X k₁) (hle : k₁ ≤ k₂) : IsRelativelyDGenerated G X k₂ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun i ↦ if hi : i.1 < k₁ then g ⟨i.1, hi⟩ else 1, eq_top_iff.mpr <| hg ▸
    Subgroup.closure_mono (Set.union_subset_union_right X ?_)⟩
  rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, j.2.trans_le hle⟩, by simp [j.2]⟩

theorem IsRelativelyDGenerated.mono_set {X Y : Set G} {k : ℕ}
    (h : IsRelativelyDGenerated G X k) (hXY : X ⊆ Y) : IsRelativelyDGenerated G Y k :=
  let ⟨g, hg⟩ := h
  ⟨g, eq_top_iff.mpr (hg ▸ Subgroup.closure_mono (Set.union_subset_union_left _ hXY))⟩

theorem IsRelativelyDGenerated.of_surjective {H : Type*} [Group H] {X : Set G} {k : ℕ}
    (h : IsRelativelyDGenerated G X k) (f : G →* H) (hf : Function.Surjective f) :
    IsRelativelyDGenerated H (f '' X) k :=
  let ⟨g, hg⟩ := h
  ⟨f ∘ g, by rw [Set.range_comp, ← Set.image_union, ← MonoidHom.map_closure, hg,
    Subgroup.map_top_of_surjective f hf]⟩

/-- A generating pair `{a, b}` shows `G` is relatively `1`-generated over `{a}`. -/
theorem isRelativelyDGenerated_of_closure_pair {a b : G}
    (h : Subgroup.closure ({a, b} : Set G) = ⊤) : IsRelativelyDGenerated G {a} 1 :=
  ⟨fun _ ↦ b, by simpa [Set.range_const, Set.pair_comm] using h⟩

/-- Existence of `g : Fin k → G` with `closure (X ∪ range g) ⊔ N = ⊤` is equivalent to relative
`k`-generation of `G ⧸ N` over `QuotientGroup.mk' N '' X`. -/
theorem exists_closure_sup_eq_top_iff_isRelativelyDGenerated_quotient
    (N : Subgroup G) [N.Normal] (X : Set G) (k : ℕ) :
    (∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) ↔
      IsRelativelyDGenerated (G ⧸ N) (QuotientGroup.mk' N '' X) k := by
  have hiff : ∀ g : Fin k → G,
      Subgroup.closure (QuotientGroup.mk' N '' X ∪ Set.range (QuotientGroup.mk' N ∘ g)) = ⊤ ↔
        Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤ := fun g ↦ by
    simpa only [Set.image_union, Set.range_comp] using
      closure_image_mk'_eq_top_iff (N := N) (X ∪ Set.range g)
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk' N ∘ g, (hiff g).mpr hg⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  choose g hg using fun i ↦ QuotientGroup.mk'_surjective N (q i)
  exact ⟨g, (hiff g).mp (by rwa [show QuotientGroup.mk' N ∘ g = q from funext hg])⟩

/-- For finitely generated `G`, `minRelGenerators G X ≤ k ↔ IsRelativelyDGenerated G X k`. -/
theorem minRelGenerators_le_iff [Group.FG G] (X : Set G) (k : ℕ) :
    minRelGenerators G X ≤ k ↔ IsRelativelyDGenerated G X k :=
  have hne : {m : ℕ | IsRelativelyDGenerated G X m}.Nonempty :=
    ⟨Group.rank G, ((isRelativelyDGenerated_empty_iff_isDGenerated G _).mpr
      (isDGenerated_rank G)).mono_set (Set.empty_subset X)⟩
  ⟨fun hle ↦ (Nat.sInf_mem hne).mono hle, fun hk ↦ Nat.sInf_le hk⟩

variable (G) in
/-- For finitely generated `G`, `minRelGenerators G ∅ = Group.rank G`. -/
@[simp] theorem minRelGenerators_empty_eq_rank [Group.FG G] :
    minRelGenerators G ∅ = Group.rank G :=
  le_antisymm ((minRelGenerators_le_iff ∅ _).mpr
      ((isRelativelyDGenerated_empty_iff_isDGenerated G _).mpr (isDGenerated_rank G)))
    (isDGenerated_iff_rank_le.mp ((isRelativelyDGenerated_empty_iff_isDGenerated G _).mp
      ((minRelGenerators_le_iff ∅ _).mp le_rfl)))

/-- When no `k`-tuple generates `G` modulo `N` relative to `X`, `invariantCosetGenCount` is `0`. -/
theorem invariantCosetGenCount_eq_zero_of_not_exists {N : Subgroup G} {X : Set G} {k : ℕ}
    (h : ¬ ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    invariantCosetGenCount G N X k = 0 := by classical simp [invariantCosetGenCount, h]

/-- When no `k`-tuple generates `G` modulo `N` relative to `X`, `conditionalGenProb` is `0`. -/
theorem conditionalGenProb_eq_zero_of_not_exists {N : Subgroup G} {X : Set G} {k : ℕ}
    (h : ¬ ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    conditionalGenProb G N X k = 0 := by
  have hz : Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨g, hg⟩ ↦ h ⟨g, hg⟩⟩)
  rw [conditionalGenProb_def, hz, Nat.cast_zero, div_zero]

private lemma closure_union_range_mul_sup_eq (N : Subgroup G) (X : Set G) {k : ℕ}
    (g : Fin k → G) (n : Fin k → N) :
    Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) ⊔ N =
      Subgroup.closure (X ∪ Set.range g) ⊔ N := by
  have hle : ∀ (g' : Fin k → G) (m : Fin k → N),
      Subgroup.closure (X ∪ Set.range (fun i ↦ g' i * (m i : G))) ⊔ N ≤
        Subgroup.closure (X ∪ Set.range g') ⊔ N := fun g' m ↦
    sup_le ((Subgroup.closure_le _).mpr <| by
      rintro x (hx | ⟨i, rfl⟩)
      · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl hx))
      · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)))
          (Subgroup.mem_sup_right (m i).2)) le_sup_right
  refine le_antisymm (hle g n) ?_
  simpa [mul_inv_cancel_right] using hle (fun i ↦ g i * (n i : G)) (fun i ↦ (n i)⁻¹)

private lemma card_coset_le_subgroup_of_mem (N : Subgroup G) [N.Normal] (X : Set G)
    {k : ℕ} (g : Fin k → G) {H : Subgroup G} (hXH : X ⊆ (H : Set G)) (hHN : H ⊔ N = ⊤) :
    Nat.card {n : Fin k → N // Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) ≤ H} =
      Nat.card (H ⊓ N : Subgroup G) ^ k := by
  have hrep : ∀ i : Fin k, ∃ n : N, g i * (n : G) ∈ H := fun i ↦ by
    obtain ⟨h, hh, m, hm, hEq⟩ := Set.mem_mul.mp <| (show (H : Set G) * (N : Set G) = Set.univ by
      rw [← Subgroup.mul_normal, hHN, Subgroup.coe_top]) ▸ Set.mem_univ (g i)
    exact ⟨⟨m⁻¹, N.inv_mem hm⟩, by simpa [← hEq, mul_assoc] using hh⟩
  choose n₀ hn₀ using hrep
  let e : {n : Fin k → N // Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) ≤ H} ≃
      (Fin k → (H ⊓ N : Subgroup G)) :=
    ⟨fun n i ↦ ⟨(n₀ i : G)⁻¹ * (n.1 i : G),
        (show (g i * (n₀ i : G))⁻¹ * (g i * (n.1 i : G)) = (n₀ i : G)⁻¹ * (n.1 i : G) by group) ▸
          H.mul_mem (H.inv_mem (hn₀ i)) (n.2 (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))),
        N.mul_mem (N.inv_mem (n₀ i).2) (n.1 i).2⟩,
     fun m ↦ ⟨fun i ↦ ⟨(n₀ i : G) * (m i : G), N.mul_mem (n₀ i).2 (Subgroup.mem_inf.mp (m i).2).2⟩,
       by rw [Subgroup.closure_le]; rintro x (hx | ⟨i, rfl⟩); · exact hXH hx
          dsimp only; rw [← mul_assoc]; exact H.mul_mem (hn₀ i) (Subgroup.mem_inf.mp (m i).2).1⟩,
     fun _ ↦ Subtype.ext <| funext fun _ ↦ Subtype.ext (mul_inv_cancel_left _ _),
     fun _ ↦ funext fun _ ↦ Subtype.ext (inv_mul_cancel_left _ _)⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]

private lemma card_coset_le_subgroup_of_not_mem (N : Subgroup G) (X : Set G) {k : ℕ}
    {g : Fin k → G} (hg : Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) {H : Subgroup G}
    (hH : ¬ (X ⊆ (H : Set G) ∧ H ⊔ N = ⊤)) :
    Nat.card {n : Fin k → N // Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) ≤ H} =
      0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨n, hn⟩ ↦
    hH ⟨fun _ hx ↦ hn (Subgroup.subset_closure (Or.inl hx)),
      eq_top_iff.mpr (hg ▸ closure_union_range_mul_sup_eq N X g n ▸ sup_le_sup_right hn N)⟩⟩)

/-- **Subgroup-lattice Möbius expansion of `normalCosetGenFiberCount`.** -/
theorem normalCosetGenFiberCount_eq_sum_mu [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ} {g : Fin k → G}
    (hg : Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    (normalCosetGenFiberCount G N X g : ℤ) =
      ∑ᶠ H ∈ {H : Subgroup G | X ⊆ (H : Set G) ∧ H ⊔ N = ⊤},
        IncidenceAlgebra.mu ℤ H ⊤ * (Nat.card (H ⊓ N : Subgroup G) : ℤ) ^ k := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (Subgroup G) := .ofInjective _ SetLike.coe_injective
  let cl (n : Fin k → N) : Subgroup G := Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G)))
  let f : Subgroup G → ℤ := fun H ↦ (Nat.card {n : Fin k → N // cl n = H} : ℤ)
  let S : Subgroup G → ℤ := fun K ↦ (Nat.card {n : Fin k → N // cl n ≤ K} : ℤ)
  have hpart : ∀ K : Subgroup G, S K = ∑ H ∈ Finset.Iic K, f H := fun K ↦ by
    dsimp only [S, f]; norm_cast
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun n : {n : Fin k → N // cl n ≤ K} ↦ cl n.1) (t := Finset.Iic K)
      (fun n _ ↦ Finset.mem_Iic.mpr n.2)]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩,
      fun y ↦ ⟨⟨y.1, y.2.le.trans (Finset.mem_Iic.mp hH)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hinv := IncidenceAlgebra.moebius_inversion_bot f S hpart ⊤
  change (normalCosetGenFiberCount G N X g : ℤ) = _ at hinv
  rw [hinv, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    show (Set.toFinite {H : Subgroup G | X ⊆ (H : Set G) ∧ H ⊔ N = ⊤}).toFinset =
      Finset.univ.filter (fun H : Subgroup G ↦ X ⊆ (H : Set G) ∧ H ⊔ N = ⊤) from by ext; simp,
    show Finset.Iic (⊤ : Subgroup G) = Finset.univ from by ext; simp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun H _ ↦ ?_; dsimp only [S, cl]
  by_cases hH : X ⊆ (H : Set G) ∧ H ⊔ N = ⊤
  · simp only [hH, card_coset_le_subgroup_of_mem N X g hH.1 hH.2]; push_cast; rfl
  · simp only [hH, card_coset_le_subgroup_of_not_mem N X hg hH, Nat.cast_zero, mul_zero, ↓reduceIte]

/-- **Gaschütz fiber-count invariance.** `normalCosetGenFiberCount G N X g` is independent of `g`
satisfying `Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤`. -/
theorem normalCosetGenFiberCount_eq_of_sup_eq_top [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ} {g₁ g₂ : Fin k → G}
    (hg₁ : Subgroup.closure (X ∪ Set.range g₁) ⊔ N = ⊤)
    (hg₂ : Subgroup.closure (X ∪ Set.range g₂) ⊔ N = ⊤) :
    normalCosetGenFiberCount G N X g₁ = normalCosetGenFiberCount G N X g₂ := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (Subgroup G) := .ofInjective _ SetLike.coe_injective
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  exact_mod_cast (normalCosetGenFiberCount_eq_sum_mu N X hg₁).trans
    (normalCosetGenFiberCount_eq_sum_mu N X hg₂).symm

/-- Every `k`-tuple `g` with `closure (X ∪ range g) ⊔ N = ⊤` attains `invariantCosetGenCount`. -/
theorem normalCosetGenFiberCount_eq_invariantCosetGenCount [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ} {g : Fin k → G}
    (hg : Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    normalCosetGenFiberCount G N X g = invariantCosetGenCount G N X k := by
  classical
  have hex : ∃ g' : Fin k → G, Subgroup.closure (X ∪ Set.range g') ⊔ N = ⊤ := ⟨g, hg⟩
  simp only [invariantCosetGenCount, hex, ↓reduceDIte]
  exact normalCosetGenFiberCount_eq_of_sup_eq_top N X hg hex.choose_spec

private lemma card_sup_mul_invariantCosetGenCount [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) (k : ℕ) :
    Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤} *
        invariantCosetGenCount G N X k =
      Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) = ⊤} * Nat.card N ^ k := by
  classical
  cases nonempty_fintype G
  let A := {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) = ⊤}
  let B := {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤}
  let Ω := {p : B × (Fin k → N) //
    Subgroup.closure (X ∪ Set.range (fun i ↦ p.1.1 i * (p.2 i : G))) = ⊤}
  have hLHS : Fintype.card Ω = Fintype.card B * invariantCosetGenCount G N X k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun p : Ω ↦ p.1.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ b : B, (Finset.univ.filter fun p : Ω ↦ p.1.1 = b).card =
        invariantCosetGenCount G N X k := fun b ↦ by
      rw [← normalCosetGenFiberCount_eq_invariantCosetGenCount N X b.2,
        normalCosetGenFiberCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1.1.2, by simpa [(Finset.mem_filter.mp x.2).2] using x.1.2⟩,
         fun n ↦ ⟨⟨(b, n.1), n.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
         fun ⟨⟨⟨b', _⟩, _⟩, hm⟩ ↦ by cases (Finset.mem_filter.mp hm).2; rfl, fun _ ↦ rfl⟩
    rw [Finset.sum_congr rfl fun b _ ↦ hfib b, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hRHS : Fintype.card Ω = Fintype.card A * Nat.card N ^ k := by
    let e : Ω ≃ A × (Fin k → N) :=
      ⟨fun p ↦ (⟨fun i ↦ p.1.1.1 i * (p.1.2 i : G), p.2⟩, p.1.2),
       fun q ↦ ⟨(⟨fun i ↦ q.1.1 i * (q.2 i : G)⁻¹, by
           rw [← closure_union_range_mul_sup_eq N X _ q.2,
             show (fun i ↦ q.1.1 i * (q.2 i : G)⁻¹ * (q.2 i : G)) = q.1.1 from
               funext fun _ ↦ inv_mul_cancel_right _ _, q.1.2, top_sup_eq]⟩, q.2), by
         simpa [funext fun i ↦ inv_mul_cancel_right (q.1.1 i) (q.2 i : G)] using q.1.2⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦
         Subtype.ext (Prod.ext (Subtype.ext (funext fun _ ↦ mul_inv_cancel_right _ _)) rfl),
       fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Subtype.ext (funext fun _ ↦ inv_mul_cancel_right _ _)) rfl⟩
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.card_eq_fintype_card]
  simpa [A, B, Nat.card_eq_fintype_card] using hLHS.symm.trans hRHS

/-- Exact identity $\phi_{G, N}(X, k) = |N|^k \cdot P_{G, N}(X, k)$. -/
theorem invariantCosetGenCount_eq_card_pow_mul_conditionalGenProb [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) (k : ℕ) :
    (invariantCosetGenCount G N X k : ℚ) = (Nat.card N : ℚ) ^ k * conditionalGenProb G N X k := by
  by_cases hex : ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤
  · obtain ⟨g, hg⟩ := hex
    have hBne : (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤} : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨⟨g, hg⟩⟩, inferInstance⟩).ne'
    have hnat : (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤} : ℚ) *
        (invariantCosetGenCount G N X k : ℚ) =
        (Nat.card {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) = ⊤} : ℚ) *
          (Nat.card N : ℚ) ^ k := by exact_mod_cast card_sup_mul_invariantCosetGenCount N X k
    rw [conditionalGenProb_def, ← mul_div_assoc, eq_div_iff hBne, mul_comm, hnat, mul_comm]
  · rw [invariantCosetGenCount_eq_zero_of_not_exists hex,
      conditionalGenProb_eq_zero_of_not_exists hex, mul_zero, Nat.cast_zero]

/-- Positivity of `invariantCosetGenCount G N X k` when `minRelGenerators G X ≤ k`. -/
theorem invariantCosetGenCount_pos_of_minRelGenerators_le [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ} (hk : minRelGenerators G X ≤ k) :
    0 < invariantCosetGenCount G N X k := by
  have : Group.FG G := Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  obtain ⟨g₀, hg₀⟩ := (minRelGenerators_le_iff X k).mp hk
  refine Nat.pos_of_mul_pos_left (a := Nat.card
    {g : Fin k → G // Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤}) ?_
  rw [card_sup_mul_invariantCosetGenCount N X k]
  exact Nat.mul_pos (Nat.card_pos_iff.mpr ⟨⟨⟨g₀, hg₀⟩⟩, inferInstance⟩) (pow_pos Nat.card_pos k)

/-- Positivity of `conditionalGenProb G N X k` when `minRelGenerators G X ≤ k`. -/
theorem conditionalGenProb_pos_of_minRelGenerators_le [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ} (hk : minRelGenerators G X ≤ k) :
    0 < conditionalGenProb G N X k := by
  have hphi : (0 : ℚ) < invariantCosetGenCount G N X k := by
    exact_mod_cast invariantCosetGenCount_pos_of_minRelGenerators_le N X hk
  rw [invariantCosetGenCount_eq_card_pow_mul_conditionalGenProb N X k] at hphi
  exact pos_of_mul_pos_right hphi (pow_pos (Nat.cast_pos.mpr Nat.card_pos) k).le

/-- **Gaschütz's relative generator-lifting theorem.** -/
theorem exists_lift_generators_of_minRelGenerators_le [Finite G]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ} (hk : minRelGenerators G X ≤ k)
    {g : Fin k → G} (hg : Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    ∃ n : Fin k → N, Subgroup.closure (X ∪ Set.range (fun i ↦ g i * (n i : G))) = ⊤ := by
  have hpos : 0 < normalCosetGenFiberCount G N X g := by
    rw [normalCosetGenFiberCount_eq_invariantCosetGenCount N X hg]
    exact invariantCosetGenCount_pos_of_minRelGenerators_le N X hk
  obtain ⟨⟨n, hn⟩, -⟩ := Nat.card_pos_iff.mp hpos; exact ⟨n, hn⟩

private lemma card_inf_mul_index_eq_card_of_sup_eq_top [Finite G] {H N : Subgroup G} [N.Normal]
    (hHN : H ⊔ N = ⊤) : Nat.card (H ⊓ N : Subgroup G) * H.index = Nat.card N := by
  have hrel : N.relIndex H = N.index := by
    rw [← Subgroup.relIndex_sup_right H N, hHN, Subgroup.relIndex_top_right]
  have hsub : Nat.card (H ⊓ N : Subgroup G) * N.relIndex H = Nat.card H := by
    have h1 := (N.subgroupOf H).card_mul_index
    have hcard : Nat.card (N.subgroupOf H) = Nat.card (H ⊓ N : Subgroup G) := Nat.card_congr
      ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rwa [hcard] at h1
  refine Nat.mul_right_cancel (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := N))) ?_
  calc Nat.card (H ⊓ N : Subgroup G) * H.index * N.index
      = (Nat.card (H ⊓ N : Subgroup G) * N.relIndex H) * H.index := by rw [hrel]; ring
    _ = Nat.card H * H.index := by rw [hsub]
    _ = Nat.card N * N.index := H.card_mul_index.trans N.card_mul_index.symm

/-- **Subgroup-lattice Möbius formula for `conditionalGenProb`.** -/
theorem conditionalGenProb_eq_sum_mu [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    (N : Subgroup G) [N.Normal] (X : Set G) {k : ℕ}
    (hex : ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    conditionalGenProb G N X k =
      ∑ᶠ H ∈ {H : Subgroup G | X ⊆ (H : Set G) ∧ H ⊔ N = ⊤},
        (IncidenceAlgebra.mu ℤ H ⊤ : ℚ) / (H.index : ℚ) ^ k := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (Subgroup G) := .ofInjective _ SetLike.coe_injective
  obtain ⟨g, hg⟩ := hex
  have hmuQ : (Nat.card N : ℚ) ^ k * conditionalGenProb G N X k =
      ∑ H ∈ (Set.toFinite {H : Subgroup G | X ⊆ (H : Set G) ∧ H ⊔ N = ⊤}).toFinset,
        (IncidenceAlgebra.mu ℤ H ⊤ : ℚ) * (Nat.card (H ⊓ N : Subgroup G) : ℚ) ^ k := by
    rw [← invariantCosetGenCount_eq_card_pow_mul_conditionalGenProb N X k,
      ← normalCosetGenFiberCount_eq_invariantCosetGenCount N X hg]
    exact_mod_cast (normalCosetGenFiberCount_eq_sum_mu N X hg).trans
      (finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _))
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  refine mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.card_pos (α := N)).ne')) ?_
  rw [hmuQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hidx_ne : (H.index : ℚ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite)
  have hpow : (Nat.card (H ⊓ N : Subgroup G) : ℚ) ^ k * (H.index : ℚ) ^ k = (Nat.card N : ℚ) ^ k :=
    by rw [← mul_pow]; exact_mod_cast congr_arg (· ^ k)
        (card_inf_mul_index_eq_card_of_sup_eq_top ((Set.Finite.mem_toFinset _).mp hH).2)
  field_simp [hidx_ne]; rw [← hpow]; ring

/-- When `N ≤ frattini G` in finite `G` and some `k`-tuple generates `G` modulo `N` relative to
`X`, `conditionalGenProb G N X k = 1`. -/
theorem conditionalGenProb_eq_one_of_le_frattini [Finite G] {N : Subgroup G}
    (hN : N ≤ frattini G) (X : Set G) {k : ℕ}
    (hex : ∃ g : Fin k → G, Subgroup.closure (X ∪ Set.range g) ⊔ N = ⊤) :
    conditionalGenProb G N X k = 1 := by
  obtain ⟨g, hg⟩ := hex
  have heq : ∀ g' : Fin k → G, Subgroup.closure (X ∪ Set.range g') = ⊤ ↔
      Subgroup.closure (X ∪ Set.range g') ⊔ N = ⊤ := fun _ ↦
    ⟨fun h ↦ by rw [h, top_sup_eq],
     fun h ↦ frattini_nongenerating (eq_top_iff.mpr (h ▸ sup_le_sup_left hN _))⟩
  rw [conditionalGenProb_def, Nat.card_congr (Equiv.subtypeEquivRight heq),
    div_self (Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨⟨⟨g, hg⟩⟩, inferInstance⟩).ne')]

/-! ### Concrete nontrivial witnesses -/

private lemma eq_one_or_ofAdd_one_zmod_two (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by revert x; decide

/-- In `Multiplicative (ZMod 4)`, `Multiplicative.ofAdd 2` lies in `frattini`. -/
theorem mem_frattini_two_multiplicative_zmod_four :
    Multiplicative.ofAdd (2 : ZMod 4) ∈ frattini (Multiplicative (ZMod 4)) := by
  rw [frattini_multiplicative_zmod_four]; exact Subgroup.mem_zpowers _

/-- In `Multiplicative (ZMod 4)`, `Multiplicative.ofAdd 2` is non-isolated in $\Gamma(C_4)$
despite belonging to `frattini`, witnessing sharpness of non-cyclicity. -/
theorem isNonIsolatedInGeneratingGraph_two_multiplicative_zmod_four :
    IsNonIsolatedInGeneratingGraph (Multiplicative.ofAdd (2 : ZMod 4)) := by
  refine ⟨by decide, Multiplicative.ofAdd 1, by decide, by decide, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hgen : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4)) = ⊤ := eq_top_iff.mpr
    fun y _ ↦ ⟨(Multiplicative.toAdd y).val, Multiplicative.toAdd.injective (by simp)⟩
  exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) (hgen.symm ▸ Subgroup.mem_top x)

/-- Negative witness on `Multiplicative (ZMod 2)`: `Multiplicative.ofAdd 1 ≠ 1` is isolated. -/
theorem not_isNonIsolatedInGeneratingGraph_one_multiplicative_zmod_two :
    ¬ IsNonIsolatedInGeneratingGraph (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rintro ⟨_, h, hh1, hne, _⟩; rcases eq_one_or_ofAdd_one_zmod_two h with rfl | rfl <;> contradiction

private theorem isKleinFour_multiplicative_zmod_two_prod :
    IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) where
  card_four := by rw [Nat.card_eq_fintype_card]; decide
  exponent_two := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one
        (G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) fun x ↦ by revert x; decide)
      with h1 | h2
    · have h := Monoid.pow_exponent_eq_one
        (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2)))
      rw [h1, pow_one] at h; exact absurd h (by decide)
    · exact h2

/-- Negative witness for `Group.IsRelativelyDGenerated`: `C₂ × C₂` is not `1`-generated over `∅`. -/
theorem not_isRelativelyDGenerated_klein_four_empty_one :
    ¬ IsRelativelyDGenerated (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∅ 1 := by
  have := isKleinFour_multiplicative_zmod_two_prod; rintro ⟨g, hg⟩
  refine IsKleinFour.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g 0, ?_⟩)
  rw [Subgroup.zpowers_eq_closure]; simpa [Set.range_unique] using hg

/-- Positive witness: `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` is `2`-generated. -/
theorem isDGenerated_two_klein_four :
    IsDGenerated (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 := by
  refine isDGenerated_two_of_closure_pair (a := (Multiplicative.ofAdd 1, 1))
    (b := (1, Multiplicative.ofAdd 1)) (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ ?_)
  rcases eq_one_or_ofAdd_one_zmod_two a with rfl | rfl <;>
    rcases eq_one_or_ofAdd_one_zmod_two b with rfl | rfl
  · exact one_mem _
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · exact (show (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) *
        (1, Multiplicative.ofAdd 1) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) by simp) ▸
      Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

/-- On `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, `ediam Δ(G) ≤ 2`. -/
theorem ediam_nonIsolatedGeneratingGraph_klein_four_le_two :
    (nonIsolatedGeneratingGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).ediam ≤ 2 :=
  have := isKleinFour_multiplicative_zmod_two_prod
  ediam_nonIsolatedGeneratingGraph_le_two_of_forall_exists_common
    fun _ _ _ _ h₁ h₂ ↦ exists_closure_pair_common_of_isKleinFour h₁ h₂

end Group
