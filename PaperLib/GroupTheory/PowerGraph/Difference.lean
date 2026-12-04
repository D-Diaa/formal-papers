module

public import PaperLib.GroupTheory.PowerGraph.Intersection
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Difference Power Graphs of Groups

Building on the intersection power graph `Group.intersectionPowerGraph G`
($\mathcal{G}_1(G)$, Bera 2018; imported from `PaperLib.GroupTheory.PowerGraph.Intersection`)
and the power graph `Group.powerGraph G`, this module develops the *difference graph*
`Group.differencePowerGraph G` ($\mathcal{D}(G)$, Bera–Cameron 2026) obtained from the
edge-difference `Group.intersectionPowerGraph G \ Group.powerGraph G` by deleting all isolated
vertices.

1. **Order-divisibility criteria in the power graph**: non-divisibility of orders precludes
   power-graph adjacency (`Group.not_powerGraph_adj_of_orderOf_not_dvd`), and within a common
   cyclic subgroup order divisibility characterizes adjacency
   (`Group.powerGraph_adj_iff_orderOf_dvd_of_mem_zpowers`).
2. **Difference power graph (`Group.differencePowerGraph`)**: non-identity adjacency helper
   `Group.intersectionPowerGraph_adj_of_ne_one`, non-isolated vertex predicate
   `Group.IsNonIsolatedInDifferencePowerGraph`, canonical simple graph on the non-isolated subtype,
   canonical induced-subgraph isomorphism `Group.differencePowerGraphInduceIso`, and functorial
   `MulEquiv.differencePowerGraphIso`.
3. **Structural obstructions and twin classes**: isolation of elements of prime order
   (`Group.not_isNonIsolatedInDifferencePowerGraph_of_prime_orderOf`), isolation of cyclic-group
   generators (`Group.not_isNonIsolatedInDifferencePowerGraph_of_zpowers_eq_top`), independence of
   every cyclic generator class (`Group.not_differencePowerGraph_adj_of_zpowers_eq`), identical
   open neighborhoods across equal cyclic subgroups, bipartite copy extraction from disjoint pairs
   of cyclic subgroups with nontrivial intersection, and concrete benchmark witnesses on
   `Multiplicative (ZMod 6)` (empty) and `Multiplicative (ZMod 12)` (nontrivial).

## Main declarations

- `Group.intersectionPowerGraph_adj_of_ne_one`.
- `Group.not_powerGraph_adj_of_orderOf_not_dvd`,
  `Group.powerGraph_adj_iff_orderOf_dvd_of_mem_zpowers`.
- `Group.IsNonIsolatedInDifferencePowerGraph`, `Group.differencePowerGraph`,
  `Group.differencePowerGraphInduceIso`, `MulEquiv.isNonIsolatedInDifferencePowerGraph_map_iff`,
  `MulEquiv.differencePowerGraphIso`.
- `Group.IsNonIsolatedInDifferencePowerGraph.ne_one`,
  `Group.IsNonIsolatedInDifferencePowerGraph.inv`,
  `Group.isNonIsolatedInDifferencePowerGraph_inv_iff`,
  `Group.not_isNonIsolatedInDifferencePowerGraph_of_prime_orderOf`,
  `Group.not_isNonIsolatedInDifferencePowerGraph_of_zpowers_eq_top`,
  `Group.isNonIsolatedInDifferencePowerGraph_of_zpowers_eq`,
  `Group.not_differencePowerGraph_adj_of_zpowers_eq`,
  `Group.differencePowerGraph_adj_congr`,
  `Group.differencePowerGraph_adj_of_orderOf_not_dvd`,
  `Group.copyCompleteBipartiteOfDisjointSets`.
- `Group.isEmpty_differencePowerGraph_zmod_six`,
  `Group.nonempty_differencePowerGraph_zmod_twelve`.
-/

@[expose] public section

namespace Group

/-! ### 1. Intersection Power Graph Helper -/

section IntersectionPowerGraph

variable {G : Type*} [Group G]

/-- Two non-identity elements `u, v : G` are adjacent in `Group.intersectionPowerGraph G` if and
only if `u ≠ v` and `Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥`. -/
theorem intersectionPowerGraph_adj_of_ne_one {u v : G} (hu : u ≠ 1) (hv : v ≠ 1) :
    (intersectionPowerGraph G).Adj u v ↔
      u ≠ v ∧ Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥ := by
  simp [hu, hv]

end IntersectionPowerGraph

/-! ### 2. Order-Divisibility Criteria in the Power Graph -/

section OrderDivisibility

variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers_local {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

/-- If `x` and `y` are elements of a group `G` such that neither `orderOf x ∣ orderOf y` nor
`orderOf y ∣ orderOf x`, then `x` and `y` are not adjacent in `Group.powerGraph G`. -/
theorem not_powerGraph_adj_of_orderOf_not_dvd {x y : G}
    (hxy : ¬ orderOf x ∣ orderOf y) (hyx : ¬ orderOf y ∣ orderOf x) :
    ¬ (powerGraph G).Adj x y := by
  rintro ⟨-, hmem | hmem⟩
  · exact hxy (orderOf_dvd_of_mem_zpowers_local hmem)
  · exact hyx (orderOf_dvd_of_mem_zpowers_local hmem)

/-- Within any finite-order cyclic subgroup `Subgroup.zpowers z`, two distinct elements `x` and `y`
are adjacent in `Group.powerGraph G` if and only if `orderOf x ∣ orderOf y` or
`orderOf y ∣ orderOf x`. -/
theorem powerGraph_adj_iff_orderOf_dvd_of_mem_zpowers {x y z : G}
    (hz : IsOfFinOrder z) (hx : x ∈ Subgroup.zpowers z) (hy : y ∈ Subgroup.zpowers z) :
    (powerGraph G).Adj x y ↔ x ≠ y ∧ (orderOf x ∣ orderOf y ∨ orderOf y ∣ orderOf x) := by
  refine ⟨fun ⟨hne, hmem⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hdvd⟩ ↦ ⟨hne, ?_⟩⟩
  · exact hmem.imp orderOf_dvd_of_mem_zpowers_local orderOf_dvd_of_mem_zpowers_local
  · let Z := Subgroup.zpowers z
    have hZfin : Finite Z := by
      have hcard : Nat.card Z = orderOf z := Nat.card_zpowers z
      exact Nat.finite_of_card_ne_zero (hcard ▸ hz.orderOf_pos.ne')
    let xZ : Z := ⟨x, hx⟩
    let yZ : Z := ⟨y, hy⟩
    have hox : orderOf xZ = orderOf x := Subgroup.orderOf_mk x hx
    have hoy : orderOf yZ = orderOf y := Subgroup.orderOf_mk y hy
    rcases hdvd with hxy | hyx
    · left
      have hle : Subgroup.zpowers xZ ≤ Subgroup.zpowers yZ :=
        IsCyclic.subgroup_le_iff_card_dvd.mpr
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hox, hoy]; exact hxy)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers xZ))
      exact ⟨k, congrArg Subtype.val hk⟩
    · right
      have hle : Subgroup.zpowers yZ ≤ Subgroup.zpowers xZ :=
        IsCyclic.subgroup_le_iff_card_dvd.mpr
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hoy, hox]; exact hyx)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers yZ))
      exact ⟨k, congrArg Subtype.val hk⟩

end OrderDivisibility

/-! ### 3. Difference Power Graph -/

section DifferencePowerGraph

variable {G : Type*} [Group G]

/-- Adjacency in the spanning edge-difference `intersectionPowerGraph G \ powerGraph G` holds if
and only if `u` and `v` are non-identity elements with `Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥`
and neither lies in the cyclic subgroup generated by the other. -/
theorem intersectionPowerGraph_sdiff_powerGraph_adj {u v : G} :
    (intersectionPowerGraph G \ powerGraph G).Adj u v ↔
      Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥ ∧
        u ∉ Subgroup.zpowers v ∧ v ∉ Subgroup.zpowers u := by
  rw [SimpleGraph.sdiff_adj, intersectionPowerGraph_adj, powerGraph_adj]
  constructor
  · rintro ⟨⟨hne, h1 | h1 | hinf⟩, hnp⟩
    · subst h1; exact (hnp ⟨hne, Or.inl (one_mem _)⟩).elim
    · subst h1; exact (hnp ⟨hne, Or.inr (one_mem _)⟩).elim
    · refine ⟨hinf, fun huv ↦ hnp ⟨hne, Or.inl huv⟩, fun hvu ↦ hnp ⟨hne, Or.inr hvu⟩⟩
  · rintro ⟨hinf, huv, hvu⟩
    have hne : u ≠ v := fun heq ↦ huv (heq ▸ Subgroup.mem_zpowers v)
    refine ⟨⟨hne, Or.inr (Or.inr hinf)⟩, ?_⟩
    rintro ⟨-, h | h⟩
    · exact huv h
    · exact hvu h

/-- An element `g : G` is **non-isolated in the difference power graph** if it is incident to at
least one edge in `Group.intersectionPowerGraph G \ Group.powerGraph G`. -/
def IsNonIsolatedInDifferencePowerGraph (g : G) : Prop :=
  ∃ h : G, (intersectionPowerGraph G \ powerGraph G).Adj g h

/-- Definitional expansion of `Group.IsNonIsolatedInDifferencePowerGraph`. -/
lemma isNonIsolatedInDifferencePowerGraph_def {g : G} :
    IsNonIsolatedInDifferencePowerGraph g ↔
      ∃ h : G, (intersectionPowerGraph G \ powerGraph G).Adj g h := Iff.rfl

@[simp, grind =]
theorem isNonIsolatedInDifferencePowerGraph_iff {g : G} :
    IsNonIsolatedInDifferencePowerGraph g ↔
      ∃ h : G, Subgroup.zpowers g ⊓ Subgroup.zpowers h ≠ ⊥ ∧
        g ∉ Subgroup.zpowers h ∧ h ∉ Subgroup.zpowers g := by
  simp only [isNonIsolatedInDifferencePowerGraph_def,
    intersectionPowerGraph_sdiff_powerGraph_adj]

/-- Every non-isolated vertex of the difference power graph is distinct from `1`. -/
theorem IsNonIsolatedInDifferencePowerGraph.ne_one {g : G}
    (hg : IsNonIsolatedInDifferencePowerGraph g) : g ≠ 1 := by
  obtain ⟨h, -, hg_not, -⟩ := isNonIsolatedInDifferencePowerGraph_iff.mp hg
  rintro rfl
  exact hg_not (one_mem _)

/-- `1` is isolated in `intersectionPowerGraph G \ powerGraph G`. -/
theorem not_isNonIsolatedInDifferencePowerGraph_one :
    ¬ IsNonIsolatedInDifferencePowerGraph (1 : G) :=
  fun h ↦ h.ne_one rfl

/-- Non-isolatedness in the difference power graph is closed under group inversion. -/
theorem IsNonIsolatedInDifferencePowerGraph.inv {g : G}
    (hg : IsNonIsolatedInDifferencePowerGraph g) :
    IsNonIsolatedInDifferencePowerGraph g⁻¹ := by
  obtain ⟨h, hinf, hg_not, hh_not⟩ := isNonIsolatedInDifferencePowerGraph_iff.mp hg
  rw [isNonIsolatedInDifferencePowerGraph_iff]
  refine ⟨h⁻¹, ?_, ?_, ?_⟩
  · rwa [Subgroup.zpowers_inv, Subgroup.zpowers_inv]
  · rwa [Subgroup.zpowers_inv, inv_mem_iff]
  · rwa [Subgroup.zpowers_inv, inv_mem_iff]

/-- An element `g⁻¹` is non-isolated in the difference power graph if and only if `g` is. -/
theorem isNonIsolatedInDifferencePowerGraph_inv_iff {g : G} :
    IsNonIsolatedInDifferencePowerGraph g⁻¹ ↔ IsNonIsolatedInDifferencePowerGraph g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsNonIsolatedInDifferencePowerGraph.inv⟩

/-- Non-isolatedness in the difference power graph depends only on the cyclic subgroup generated by
`g`. -/
theorem isNonIsolatedInDifferencePowerGraph_of_zpowers_eq {g₁ g₂ : G}
    (hz : Subgroup.zpowers g₁ = Subgroup.zpowers g₂)
    (h₁ : IsNonIsolatedInDifferencePowerGraph g₁) :
    IsNonIsolatedInDifferencePowerGraph g₂ := by
  obtain ⟨h, hinf, hg_not, hh_not⟩ := isNonIsolatedInDifferencePowerGraph_iff.mp h₁
  refine isNonIsolatedInDifferencePowerGraph_iff.mpr ⟨h, hz ▸ hinf, ?_, hz ▸ hh_not⟩
  intro hg₂
  exact hg_not ((Subgroup.zpowers_le.mpr hg₂) (hz ▸ Subgroup.mem_zpowers g₁))

variable (G) in
/-- The **difference power graph** $\mathcal{D}(G)$ of a group `G` (Bera–Cameron, 2026): the simple
graph on `{g : G // IsNonIsolatedInDifferencePowerGraph g}` obtained from
`Group.intersectionPowerGraph G \ Group.powerGraph G` by removing all isolated vertices. -/
def differencePowerGraph : SimpleGraph {g : G // IsNonIsolatedInDifferencePowerGraph g} where
  Adj x y :=
    Subgroup.zpowers x.1 ⊓ Subgroup.zpowers y.1 ≠ ⊥ ∧
      x.1 ∉ Subgroup.zpowers y.1 ∧ y.1 ∉ Subgroup.zpowers x.1
  symm := ⟨fun x y ⟨hinf, hxy, hyx⟩ ↦
    ⟨inf_comm (Subgroup.zpowers x.1) (Subgroup.zpowers y.1) ▸ hinf, hyx, hxy⟩⟩
  loopless := ⟨fun x ⟨_, hx, _⟩ ↦ hx (Subgroup.mem_zpowers x.1)⟩

variable (G) in
/-- Definitional expansion of `Group.differencePowerGraph`. -/
lemma differencePowerGraph_def :
    differencePowerGraph G =
      { Adj := fun x y ↦
          Subgroup.zpowers x.1 ⊓ Subgroup.zpowers y.1 ≠ ⊥ ∧
            x.1 ∉ Subgroup.zpowers y.1 ∧ y.1 ∉ Subgroup.zpowers x.1
        symm := ⟨fun x y ⟨hinf, hxy, hyx⟩ ↦
          ⟨inf_comm (Subgroup.zpowers x.1) (Subgroup.zpowers y.1) ▸ hinf, hyx, hxy⟩⟩
        loopless := ⟨fun x ⟨_, hx, _⟩ ↦ hx (Subgroup.mem_zpowers x.1)⟩ } := rfl

@[simp, grind =]
theorem differencePowerGraph_adj {x y : {g : G // IsNonIsolatedInDifferencePowerGraph g}} :
    (differencePowerGraph G).Adj x y ↔
      Subgroup.zpowers x.1 ⊓ Subgroup.zpowers y.1 ≠ ⊥ ∧
        x.1 ∉ Subgroup.zpowers y.1 ∧ y.1 ∉ Subgroup.zpowers x.1 :=
  Iff.rfl

variable (G) in
/-- Canonical graph isomorphism identifying `Group.differencePowerGraph G` with the induced
subgraph of `Group.intersectionPowerGraph G \ Group.powerGraph G` on its non-isolated vertices. -/
def differencePowerGraphInduceIso :
    differencePowerGraph G ≃g
      (intersectionPowerGraph G \ powerGraph G).induce
        {g : G | IsNonIsolatedInDifferencePowerGraph g} where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change (intersectionPowerGraph G \ powerGraph G).Adj x.1 y.1 ↔
      (differencePowerGraph G).Adj x y
    rw [intersectionPowerGraph_sdiff_powerGraph_adj, differencePowerGraph_adj]

@[simp, grind =]
theorem differencePowerGraphInduceIso_apply_val
    (x : {g : G // IsNonIsolatedInDifferencePowerGraph g}) :
    ((differencePowerGraphInduceIso G x :
      {g : G | IsNonIsolatedInDifferencePowerGraph g}) : G) = x.1 := rfl

@[simp, grind =]
theorem differencePowerGraphInduceIso_symm_apply_val
    (y : {g : G | IsNonIsolatedInDifferencePowerGraph g}) :
    ((differencePowerGraphInduceIso G).symm y : G) = y.1 := rfl

end DifferencePowerGraph

end Group

namespace MulEquiv

section DifferenceIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma zpowers_inf_ne_bot_map_iff (e : G ≃* H) {u v : G} :
    Subgroup.zpowers (e u) ⊓ Subgroup.zpowers (e v) ≠ ⊥ ↔
      Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥ := by
  rw [ne_eq, Subgroup.eq_bot_iff_forall, ne_eq, Subgroup.eq_bot_iff_forall]
  refine not_congr ⟨fun h x ⟨hxu, hxv⟩ ↦ ?_, fun h y ⟨hyu, hyv⟩ ↦ ?_⟩
  · apply e.injective
    rw [map_one]
    refine h (e x) ⟨?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxu
      exact ⟨k, by simp [map_zpow]⟩
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxv
      exact ⟨k, by simp [map_zpow]⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x = 1 := h x ⟨by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyu
      exact ⟨k, e.injective (by simpa [map_zpow] using hk)⟩, by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyv
      exact ⟨k, e.injective (by simpa [map_zpow] using hk)⟩⟩
    simp [hx]

private lemma mem_zpowers_map_iff_diff (e : G ≃* H) {x y : G} :
    e x ∈ Subgroup.zpowers (e y) ↔ x ∈ Subgroup.zpowers y := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by simpa [map_zpow] using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by simp [← hk, map_zpow]⟩⟩

/-- Group isomorphisms preserve and reflect `Group.IsNonIsolatedInDifferencePowerGraph`. -/
theorem isNonIsolatedInDifferencePowerGraph_map_iff (e : G ≃* H) {g : G} :
    Group.IsNonIsolatedInDifferencePowerGraph (e g) ↔
      Group.IsNonIsolatedInDifferencePowerGraph g := by
  simp only [Group.isNonIsolatedInDifferencePowerGraph_iff]
  refine ⟨fun ⟨y, hinf, hg_not, hy_not⟩ ↦ ?_, fun ⟨h, hinf, hg_not, hh_not⟩ ↦
    ⟨e h, (zpowers_inf_ne_bot_map_iff e).mpr hinf,
      mt (mem_zpowers_map_iff_diff e).mp hg_not,
      mt (mem_zpowers_map_iff_diff e).mp hh_not⟩⟩
  obtain ⟨h, rfl⟩ := e.surjective y
  exact ⟨h, (zpowers_inf_ne_bot_map_iff e).mp hinf,
    mt (mem_zpowers_map_iff_diff e).mpr hg_not,
    mt (mem_zpowers_map_iff_diff e).mpr hy_not⟩

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.differencePowerGraph G` and `Group.differencePowerGraph H`. -/
def differencePowerGraphIso (e : G ≃* H) :
    Group.differencePowerGraph G ≃g Group.differencePowerGraph H where
  toFun x := ⟨e x.1, e.isNonIsolatedInDifferencePowerGraph_map_iff.mpr x.2⟩
  invFun y := ⟨e.symm y.1, e.symm.isNonIsolatedInDifferencePowerGraph_map_iff.mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    simp [Group.differencePowerGraph_adj, zpowers_inf_ne_bot_map_iff, mem_zpowers_map_iff_diff]

/-- Definitional expansion of `MulEquiv.differencePowerGraphIso`. -/
lemma differencePowerGraphIso_def (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInDifferencePowerGraph g}) :
    (e.differencePowerGraphIso x : H) = e x.1 := rfl

@[simp, grind =]
theorem differencePowerGraphIso_apply_val (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInDifferencePowerGraph g}) :
    (e.differencePowerGraphIso x : H) = e x.1 := rfl

@[simp, grind =]
theorem differencePowerGraphIso_symm_apply_val (e : G ≃* H)
    (y : {h : H // Group.IsNonIsolatedInDifferencePowerGraph h}) :
    (e.differencePowerGraphIso.symm y : G) = e.symm y.1 := rfl

@[simp]
theorem differencePowerGraphIso_refl :
    (MulEquiv.refl G).differencePowerGraphIso = SimpleGraph.Iso.refl := rfl

@[simp]
theorem differencePowerGraphIso_symm (e : G ≃* H) :
    e.symm.differencePowerGraphIso = e.differencePowerGraphIso.symm := rfl

@[simp]
theorem differencePowerGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).differencePowerGraphIso =
      e₁.differencePowerGraphIso.trans e₂.differencePowerGraphIso := rfl

end DifferenceIso

end MulEquiv

namespace Group

/-! ### 4. Prime-Order Isolation, Generator Twin Classes, and Bipartite Copies -/

section StructuralProperties

variable {G : Type*} [Group G]

/-- **Bera–Cameron Prime-Order Isolation** (Bera–Cameron 2026): any element `g : G` of prime order
is isolated in `intersectionPowerGraph G \ powerGraph G`, hence does not belong to the vertex set
of `Group.differencePowerGraph G`. -/
theorem not_isNonIsolatedInDifferencePowerGraph_of_prime_orderOf {g : G}
    (hp : (orderOf g).Prime) :
    ¬ IsNonIsolatedInDifferencePowerGraph g := by
  rintro ⟨h, hadj⟩
  obtain ⟨hinf, hg_not, -⟩ := intersectionPowerGraph_sdiff_powerGraph_adj.mp hadj
  let Z := Subgroup.zpowers g
  have hZcard : Nat.card Z = orderOf g := Nat.card_zpowers g
  have hZprime : Fact (Nat.card Z).Prime := ⟨hZcard ▸ hp⟩
  let K : Subgroup Z := (Z ⊓ Subgroup.zpowers h).subgroupOf Z
  have hK : K = ⊥ ∨ K = ⊤ := Subgroup.eq_bot_or_eq_top_of_prime_card (G := Z) (H := K)
  rcases hK with hKbot | hKtop
  · apply hinf
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hxK : (⟨x, hx.1⟩ : Z) ∈ K := Subgroup.mem_subgroupOf.mpr hx
    rw [hKbot, Subgroup.mem_bot] at hxK
    exact congrArg Subtype.val hxK
  · have hgK : (⟨g, Subgroup.mem_zpowers g⟩ : Z) ∈ K := hKtop ▸ Subgroup.mem_top _
    exact hg_not (Subgroup.mem_subgroupOf.mp hgK).2

/-- Any generator `g : G` of the entire group (`Subgroup.zpowers g = ⊤`) is universal in
`Group.powerGraph G`, hence isolated in `intersectionPowerGraph G \ powerGraph G`. -/
theorem not_isNonIsolatedInDifferencePowerGraph_of_zpowers_eq_top {g : G}
    (htop : Subgroup.zpowers g = ⊤) :
    ¬ IsNonIsolatedInDifferencePowerGraph g := by
  rintro ⟨h, hadj⟩
  obtain ⟨-, -, hh_not⟩ := intersectionPowerGraph_sdiff_powerGraph_adj.mp hadj
  exact hh_not (htop.symm ▸ Subgroup.mem_top h)

/-- In a finite group `G`, any element `g : G` with `orderOf g = Nat.card G` is isolated in
`intersectionPowerGraph G \ powerGraph G`. -/
theorem not_isNonIsolatedInDifferencePowerGraph_of_orderOf_eq_natCard [Finite G] {g : G}
    (hord : orderOf g = Nat.card G) :
    ¬ IsNonIsolatedInDifferencePowerGraph g :=
  not_isNonIsolatedInDifferencePowerGraph_of_zpowers_eq_top
    ((Subgroup.zpowers g).card_eq_iff_eq_top.mp ((Nat.card_zpowers g).trans hord))

/-- **Bera–Cameron Generator Independence** (Bera–Cameron 2026): two vertices `x` and `y`
generating the same cyclic subgroup (`Subgroup.zpowers x.1 = Subgroup.zpowers y.1`) are never
adjacent in `Group.differencePowerGraph G`. Consequently, for every `a : G`, the set of generators
of `Subgroup.zpowers a` inside `differencePowerGraph G` induces an edgeless subgraph. -/
theorem not_differencePowerGraph_adj_of_zpowers_eq
    {x y : {g : G // IsNonIsolatedInDifferencePowerGraph g}}
    (hz : Subgroup.zpowers x.1 = Subgroup.zpowers y.1) :
    ¬ (differencePowerGraph G).Adj x y := by
  rintro ⟨-, hxy, -⟩
  exact hxy (hz ▸ Subgroup.mem_zpowers x.1)

/-- For every `a : G`, the subset of vertices of `Group.differencePowerGraph G` generating
`Subgroup.zpowers a` is an independent set (induces an empty subgraph). -/
theorem isIndepSet_differencePowerGraph_generators (a : G) :
    (differencePowerGraph G).IsIndepSet
      {x : {g : G // IsNonIsolatedInDifferencePowerGraph g} |
        Subgroup.zpowers x.1 = Subgroup.zpowers a} := by
  intro x hx y hy _
  exact not_differencePowerGraph_adj_of_zpowers_eq (hx.trans hy.symm)

/-- Adjacency in `Group.differencePowerGraph G` depends only on the cyclic subgroups generated by
the endpoints (vertices generating the same cyclic subgroup are non-adjacent twins). -/
theorem differencePowerGraph_adj_congr
    {x₁ x₂ y₁ y₂ : {g : G // IsNonIsolatedInDifferencePowerGraph g}}
    (hx : Subgroup.zpowers x₁.1 = Subgroup.zpowers x₂.1)
    (hy : Subgroup.zpowers y₁.1 = Subgroup.zpowers y₂.1) :
    (differencePowerGraph G).Adj x₁ y₁ ↔ (differencePowerGraph G).Adj x₂ y₂ := by
  have hsub : ∀ {a₁ a₂ b₁ b₂ : G},
      Subgroup.zpowers a₁ = Subgroup.zpowers a₂ →
      Subgroup.zpowers b₁ = Subgroup.zpowers b₂ →
      (a₁ ∈ Subgroup.zpowers b₁ ↔ a₂ ∈ Subgroup.zpowers b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb
    rw [← Subgroup.zpowers_le, ← Subgroup.zpowers_le, ha, hb]
  rw [differencePowerGraph_adj, differencePowerGraph_adj, hsub hx hy, hsub hy hx, hx, hy]

/-- Sufficient order-non-divisibility criterion for adjacency in
`intersectionPowerGraph G \ powerGraph G`: if `Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥` and
neither `orderOf u ∣ orderOf v` nor `orderOf v ∣ orderOf u`, then `u` and `v` are adjacent in
`intersectionPowerGraph G \ powerGraph G` (and hence both belong to `differencePowerGraph G`). -/
theorem differencePowerGraph_adj_of_orderOf_not_dvd {u v : G}
    (hinf : Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥)
    (huv : ¬ orderOf u ∣ orderOf v) (hvu : ¬ orderOf v ∣ orderOf u) :
    ∃ (hu : IsNonIsolatedInDifferencePowerGraph u) (hv : IsNonIsolatedInDifferencePowerGraph v),
      (differencePowerGraph G).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hu_not : u ∉ Subgroup.zpowers v := fun h ↦ huv (orderOf_dvd_of_mem_zpowers_local h)
  have hv_not : v ∉ Subgroup.zpowers u := fun h ↦ hvu (orderOf_dvd_of_mem_zpowers_local h)
  have hu : IsNonIsolatedInDifferencePowerGraph u :=
    isNonIsolatedInDifferencePowerGraph_iff.mpr ⟨v, hinf, hu_not, hv_not⟩
  have hv : IsNonIsolatedInDifferencePowerGraph v :=
    isNonIsolatedInDifferencePowerGraph_iff.mpr
      ⟨u, inf_comm (Subgroup.zpowers u) (Subgroup.zpowers v) ▸ hinf, hv_not, hu_not⟩
  exact ⟨hu, hv, hinf, hu_not, hv_not⟩

/-- Given two disjoint embeddings `f : Fin m ↪ G` and `g : Fin n ↪ G` (`0 < m`, `0 < n`) such that
every `f i` and `g j` are adjacent in `intersectionPowerGraph G \ powerGraph G`,
`Group.differencePowerGraph G` contains a subgraph copy of
`completeBipartiteGraph (Fin m) (Fin n)`. -/
noncomputable def copyCompleteBipartiteOfDisjointSets {m n : ℕ}
    (f : Fin m ↪ G) (g : Fin n ↪ G)
    (hdisj : ∀ i j, f i ≠ g j)
    (hadj : ∀ i j, Subgroup.zpowers (f i) ⊓ Subgroup.zpowers (g j) ≠ ⊥ ∧
      f i ∉ Subgroup.zpowers (g j) ∧ g j ∉ Subgroup.zpowers (f i))
    (hm : 0 < m) (hn : 0 < n) :
    SimpleGraph.Copy (completeBipartiteGraph (Fin m) (Fin n)) (differencePowerGraph G) where
  toHom :=
    { toFun := Sum.elim
        (fun i ↦ ⟨f i, isNonIsolatedInDifferencePowerGraph_iff.mpr
          ⟨g ⟨0, hn⟩, hadj i ⟨0, hn⟩⟩⟩)
        (fun j ↦ ⟨g j, isNonIsolatedInDifferencePowerGraph_iff.mpr
          ⟨f ⟨0, hm⟩, inf_comm (Subgroup.zpowers (f ⟨0, hm⟩)) (Subgroup.zpowers (g j)) ▸
            (hadj ⟨0, hm⟩ j).1, (hadj ⟨0, hm⟩ j).2.2, (hadj ⟨0, hm⟩ j).2.1⟩⟩)
      map_rel' := by
        rintro (i | j) (i' | j') h
        · simp at h
        · exact hadj i j'
        · obtain ⟨hinf, h1, h2⟩ := hadj i' j
          exact ⟨inf_comm (Subgroup.zpowers (f i')) (Subgroup.zpowers (g j)) ▸ hinf, h2, h1⟩
        · simp at h }
  injective' := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (f.injective (congrArg Subtype.val h))
    · exact (hdisj i j' (congrArg Subtype.val h)).elim
    · exact (hdisj i' j (congrArg Subtype.val h).symm).elim
    · exact congrArg Sum.inr (g.injective (congrArg Subtype.val h))

end StructuralProperties

/-! ### 5. Concrete Benchmark Witnesses -/

section Witnesses

private lemma zpowers_ofAdd_eq_top {n : ℕ} [NeZero n] (a : ZMod n) (hcop : a.val.Coprime n) :
    Subgroup.zpowers (Multiplicative.ofAdd a) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
  rw [Subgroup.mem_zpowers_iff]
  have hunit : IsUnit a := by
    have h1 := (ZMod.isUnit_iff_coprime a.val n).mpr hcop
    rwa [ZMod.natCast_zmod_val] at h1
  obtain ⟨u, rfl⟩ := hunit
  refine ⟨((u⁻¹ * Multiplicative.toAdd x).val : ℤ), ?_⟩
  change Multiplicative.ofAdd ((((u⁻¹ * Multiplicative.toAdd x).val : ℤ) • (u : ZMod n))) = x
  have hmul : (((u⁻¹ * Multiplicative.toAdd x).val : ℤ) • (u : ZMod n)) =
      ((u⁻¹ * Multiplicative.toAdd x) : ZMod n) * (u : ZMod n) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hmul, mul_right_comm, Units.inv_mul, one_mul]
  rfl

private lemma orderOf_ofAdd_prime {n p : ℕ} (hp : p.Prime) (a : ZMod n)
    (hpow : p • a = 0) (hne : a ≠ 0) :
    orderOf (Multiplicative.ofAdd a) = p := by
  refine orderOf_eq_prime (p := p) (hp := ⟨hp⟩) ?_ ?_
  · change Multiplicative.ofAdd (p • a) = Multiplicative.ofAdd 0
    rw [hpow]
  · intro h
    exact hne (Multiplicative.ofAdd.injective h)

/-- In the cyclic group `Multiplicative (ZMod 6)` of order `6`, every element has order `1`, `2`,
`3`, or `6`, so every vertex of `intersectionPowerGraph \ powerGraph` is isolated and the vertex
type of `Group.differencePowerGraph (Multiplicative (ZMod 6))` is empty. -/
theorem isEmpty_differencePowerGraph_zmod_six :
    IsEmpty {g : Multiplicative (ZMod 6) // IsNonIsolatedInDifferencePowerGraph g} := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 6, Multiplicative.ofAdd a = g :=
    ⟨Multiplicative.toAdd g, rfl⟩
  have hval : a.val < 6 := a.val_lt
  have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5) with
      h | h | h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (.inl (Fin.ext h))))
    · exact .inr (.inr (.inr (.inr (.inl (Fin.ext h)))))
    · exact .inr (.inr (.inr (.inr (.inr (Fin.ext h)))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hg.ne_one rfl
  · exact not_isNonIsolatedInDifferencePowerGraph_of_zpowers_eq_top
      (zpowers_ofAdd_eq_top (1 : ZMod 6) (by decide)) hg
  · refine not_isNonIsolatedInDifferencePowerGraph_of_prime_orderOf ?_ hg
    rw [orderOf_ofAdd_prime Nat.prime_three (2 : ZMod 6) (by decide) (by decide)]
    exact Nat.prime_three
  · refine not_isNonIsolatedInDifferencePowerGraph_of_prime_orderOf ?_ hg
    rw [orderOf_ofAdd_prime Nat.prime_two (3 : ZMod 6) (by decide) (by decide)]
    exact Nat.prime_two
  · refine not_isNonIsolatedInDifferencePowerGraph_of_prime_orderOf ?_ hg
    rw [orderOf_ofAdd_prime Nat.prime_three (4 : ZMod 6) (by decide) (by decide)]
    exact Nat.prime_three
  · exact not_isNonIsolatedInDifferencePowerGraph_of_zpowers_eq_top
      (zpowers_ofAdd_eq_top (5 : ZMod 6) (by decide)) hg

/-- In the cyclic group `Multiplicative (ZMod 12)` of order `12`, the elements corresponding to
`2` (order `6`) and `3` (order `4`) share the nontrivial element `6` (order `2`) without either
lying in the cyclic subgroup generated by the other, witnessing nonemptiness and an explicit edge
of `Group.differencePowerGraph (Multiplicative (ZMod 12))`. -/
theorem nonempty_differencePowerGraph_zmod_twelve :
    ∃ x y : {g : Multiplicative (ZMod 12) // IsNonIsolatedInDifferencePowerGraph g},
      (differencePowerGraph (Multiplicative (ZMod 12))).Adj x y := by
  let u : Multiplicative (ZMod 12) := Multiplicative.ofAdd (2 : ZMod 12)
  let v : Multiplicative (ZMod 12) := Multiplicative.ofAdd (3 : ZMod 12)
  let w : Multiplicative (ZMod 12) := Multiplicative.ofAdd (6 : ZMod 12)
  have hw_ne : w ≠ 1 := fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)
  have hwu : w ∈ Subgroup.zpowers u :=
    ⟨3, by change Multiplicative.ofAdd ((3 : ℤ) • (2 : ZMod 12)) = w; decide⟩
  have hwv : w ∈ Subgroup.zpowers v :=
    ⟨2, by change Multiplicative.ofAdd ((2 : ℤ) • (3 : ZMod 12)) = w; decide⟩
  have hinf : Subgroup.zpowers u ⊓ Subgroup.zpowers v ≠ ⊥ :=
    fun hbot ↦ hw_ne (Subgroup.mem_bot.mp (hbot ▸ ⟨hwu, hwv⟩))
  have hu_not : u ∉ Subgroup.zpowers v := by
    rintro ⟨k, hk⟩
    have hk' : (k % 4) • (3 : ZMod 12) = (2 : ZMod 12) := by
      have h4 : (4 : ℤ) • (3 : ZMod 12) = 0 := by decide
      have hdiv : k = (k / 4) * 4 + k % 4 := by omega
      have h1 : k • (3 : ZMod 12) = (2 : ZMod 12) := Multiplicative.ofAdd.injective hk
      rw [hdiv, add_zsmul, mul_zsmul, h4, zsmul_zero, zero_add] at h1
      exact h1
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
      (rw [h] at hk'; revert hk'; decide)
  have hv_not : v ∉ Subgroup.zpowers u := by
    rintro ⟨k, hk⟩
    have hk' : (k % 6) • (2 : ZMod 12) = (3 : ZMod 12) := by
      have h6 : (6 : ℤ) • (2 : ZMod 12) = 0 := by decide
      have hdiv : k = (k / 6) * 6 + k % 6 := by omega
      have h1 : k • (2 : ZMod 12) = (3 : ZMod 12) := Multiplicative.ofAdd.injective hk
      rw [hdiv, add_zsmul, mul_zsmul, h6, zsmul_zero, zero_add] at h1
      exact h1
    have h0 : 0 ≤ k % 6 := Int.emod_nonneg k (by decide)
    have h6 : k % 6 < 6 := Int.emod_lt_of_pos k (by decide)
    rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with
      h | h | h | h | h | h <;> (rw [h] at hk'; revert hk'; decide)
  have hu : IsNonIsolatedInDifferencePowerGraph u :=
    isNonIsolatedInDifferencePowerGraph_iff.mpr ⟨v, hinf, hu_not, hv_not⟩
  have hv : IsNonIsolatedInDifferencePowerGraph v :=
    isNonIsolatedInDifferencePowerGraph_iff.mpr
      ⟨u, inf_comm (Subgroup.zpowers u) (Subgroup.zpowers v) ▸ hinf, hv_not, hu_not⟩
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hinf, hu_not, hv_not⟩

end Witnesses

end Group
