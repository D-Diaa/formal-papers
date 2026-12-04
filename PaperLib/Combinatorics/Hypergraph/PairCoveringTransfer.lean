module

public import PaperLib.Combinatorics.Hypergraph.HomClosureTuran

public import Mathlib.Data.Fintype.Perm

/-!
# Pair-Covering Extensions and Pair-Covering Lagrangian Transfer

Reusable extremal hypergraph theory for `UniformHypergraph` and
`PaperLib.Combinatorics.Hypergraph.HomClosureTuran`, developing pair-covering extensions and the
Lagrangian transfer reduction from arbitrary forbidden families to pair-covering families:

1. **Pair-covering predicates and canonical extension families**: `CoversPairs`,
   `UniformHasNoIsolated`, `pairCoverBound`, `IsPairCoveringExt`, `SatisfiesPairCoverConditions`,
   canonical isomorphism-representative extensions `pairCoverExts`, combined extension family
   `pairCoverExtsFamily`, and isomorphism invariance (`coversPairs_congr_iso`,
   `uniformHasNoIsolated_congr_iso`).
2. **Effective finite enumeration, finiteness, and nonemptiness**: computable canonical finite
   enumeration `pairCoverExtsFinset`, coincidence with `pairCoverExts` (`coe_pairCoverExtsFinset`),
   finiteness (`finite_pairCoverExts`, `finite_pairCoverExtsFamily`), nonemptiness for uniformity
   `r ≥ 2` (`pairCoverExts_nonempty`), and preservation of nonempty-edge families
   (`hasNonemptyEdges_pairCoverExtsFamily`).
3. **Minimum-support maximizers and pair-covering transfer**: existence of minimum-support optimal
   simplex weights (`exists_minSupport_maximizer`), induced pair-covering subgraph preservation
   (`pairCoveringTransfer_minSupport`), the Turán-density identity
   `turanDensity r (pairCoverExtsFamily r 𝒜) = normClassLagrangian (forbClass r 𝒜)`
   (`turanDensity_pairCoverExtsFamily_eq`), and the combined theorem (`pairCoveringTransfer`).

## Main declarations

- `Hypergraph.CoversPairs`, `Hypergraph.coversPairs_def`, `Hypergraph.coversPairs_iff`,
  `Hypergraph.coversPairs_congr_iso`
- `Hypergraph.UniformHasNoIsolated`, `Hypergraph.uniformHasNoIsolated_def`,
  `Hypergraph.uniformHasNoIsolated_iff`, `Hypergraph.uniformHasNoIsolated_congr_iso`
- `Hypergraph.pairCoverBound`, `Hypergraph.pairCoverBound_def`,
  `Hypergraph.IsPairCoveringExt`, `Hypergraph.isPairCoveringExt_def`,
  `Hypergraph.isPairCoveringExt_iff`, `Hypergraph.SatisfiesPairCoverConditions`,
  `Hypergraph.satisfiesPairCoverConditions_def`, `Hypergraph.satisfiesPairCoverConditions_iff`
- `Hypergraph.pairCoverExts`, `Hypergraph.pairCoverExts_def`, `Hypergraph.mem_pairCoverExts_iff`,
  `Hypergraph.pairCoverExtsFamily`, `Hypergraph.pairCoverExtsFamily_def`,
  `Hypergraph.mem_pairCoverExtsFamily_iff`
- `Hypergraph.pairCoverExtsFinset`, `Hypergraph.pairCoverExtsFinset_def`,
  `Hypergraph.mem_pairCoverExtsFinset_iff`, `Hypergraph.coe_pairCoverExtsFinset`,
  `Hypergraph.finite_pairCoverExts`, `Hypergraph.finite_pairCoverExtsFamily`,
  `Hypergraph.pairCoverExts_nonempty`, `Hypergraph.hasNonemptyEdges_pairCoverExtsFamily`
- `Hypergraph.exists_minSupport_maximizer`, `Hypergraph.pairCoveringTransfer_minSupport`,
  `Hypergraph.turanDensity_pairCoverExtsFamily_eq`, `Hypergraph.pairCoveringTransfer`
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### 1. Pair-covering predicates and canonical extension families -/

section PairCoveringDefs

/-- A uniform hypergraph `H` **covers pairs** if every pair of distinct vertices lies in at
least one hyperedge of `H`. -/
def CoversPairs {r : ℕ} {V : Type*} (H : UniformHypergraph r V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e

/-- Definitional unfolding of `CoversPairs`. -/
lemma coversPairs_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) :
    CoversPairs H = ∀ ⦃u v : V⦄, u ≠ v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := by rfl

/-- Characterization of `CoversPairs`. -/
lemma coversPairs_iff {r : ℕ} {V : Type*} {H : UniformHypergraph r V} :
    CoversPairs H ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := Iff.rfl

private lemma coversPairs_of_iso {r : ℕ} {U V : Type*} {F : UniformHypergraph r U}
    {G : UniformHypergraph r V} (ψ : F.Iso G) (hF : CoversPairs F) : CoversPairs G := by
  rw [coversPairs_iff] at hF ⊢
  intro u v huv
  have hne : ψ.symm u ≠ ψ.symm v := fun h ↦ huv (ψ.symm.injective h)
  obtain ⟨e, heF, hu, hv⟩ := hF hne
  exact ⟨e.map ψ.toEmbedding, ψ.map_mem_edges_iff.mpr heF,
    Finset.mem_map.mpr ⟨ψ.symm u, hu, by simp [← Iso.coe_toEquiv, Iso.symm_toEquiv]⟩,
    Finset.mem_map.mpr ⟨ψ.symm v, hv, by simp [← Iso.coe_toEquiv, Iso.symm_toEquiv]⟩⟩

/-- `CoversPairs` is invariant under hypergraph isomorphism. -/
theorem coversPairs_congr_iso {r : ℕ} {U V : Type*} {F : UniformHypergraph r U}
    {G : UniformHypergraph r V} (hiso : F.IsIso G) : CoversPairs F ↔ CoversPairs G := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact ⟨coversPairs_of_iso φ, coversPairs_of_iso φ.symm⟩

/-- A uniform hypergraph `H` **has no isolated vertices** if every vertex belongs to at least
one hyperedge of `H`. -/
def UniformHasNoIsolated {r : ℕ} {V : Type*} (H : UniformHypergraph r V) : Prop :=
  ∀ v : V, ∃ e ∈ H.edges, v ∈ e

/-- Definitional unfolding of `UniformHasNoIsolated`. -/
lemma uniformHasNoIsolated_def {r : ℕ} {V : Type*} (H : UniformHypergraph r V) :
    UniformHasNoIsolated H = ∀ v : V, ∃ e ∈ H.edges, v ∈ e := by rfl

/-- Characterization of `UniformHasNoIsolated`. -/
lemma uniformHasNoIsolated_iff {r : ℕ} {V : Type*} {H : UniformHypergraph r V} :
    UniformHasNoIsolated H ↔ ∀ v : V, ∃ e ∈ H.edges, v ∈ e := Iff.rfl

private lemma uniformHasNoIsolated_of_iso {r : ℕ} {U V : Type*} {F : UniformHypergraph r U}
    {G : UniformHypergraph r V} (ψ : F.Iso G) (hF : UniformHasNoIsolated F) :
    UniformHasNoIsolated G := by
  rw [uniformHasNoIsolated_iff] at hF ⊢
  intro w
  obtain ⟨e, heF, hw⟩ := hF (ψ.symm w)
  exact ⟨e.map ψ.toEmbedding, ψ.map_mem_edges_iff.mpr heF,
    Finset.mem_map.mpr ⟨ψ.symm w, hw, by simp [← Iso.coe_toEquiv, Iso.symm_toEquiv]⟩⟩

/-- `UniformHasNoIsolated` is invariant under hypergraph isomorphism. -/
theorem uniformHasNoIsolated_congr_iso {r : ℕ} {U V : Type*} {F : UniformHypergraph r U}
    {G : UniformHypergraph r V} (hiso : F.IsIso G) :
    UniformHasNoIsolated F ↔ UniformHasNoIsolated G := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact ⟨uniformHasNoIsolated_of_iso φ, uniformHasNoIsolated_of_iso φ.symm⟩

/-- Pair-covering order bound `B_pc(r, v_J) = v_J + (r - 2) * C(v_J, 2)`. -/
def pairCoverBound (r vJ : ℕ) : ℕ :=
  vJ + (r - 2) * vJ.choose 2

/-- Definitional unfolding of `pairCoverBound`. -/
lemma pairCoverBound_def (r vJ : ℕ) :
    pairCoverBound r vJ = vJ + (r - 2) * vJ.choose 2 := by rfl

/-- `(Q, ι)` is a **`J`-pair-covering extension** if `ι : U → V` is an injective homomorphism
from `J` to `Q` and every pair of distinct vertices in `ι(U)` lies in some hyperedge of `Q`. -/
def IsPairCoveringExt {r : ℕ} {U V : Type*} [DecidableEq V] (J : UniformHypergraph r U)
    (Q : UniformHypergraph r V) (ι : U → V) : Prop :=
  Function.Injective ι ∧ J.IsHom Q ι ∧
    ∀ ⦃x y : U⦄, x ≠ y → ∃ e ∈ Q.edges, ι x ∈ e ∧ ι y ∈ e

/-- Definitional unfolding of `IsPairCoveringExt`. -/
lemma isPairCoveringExt_def {r : ℕ} {U V : Type*} [DecidableEq V] (J : UniformHypergraph r U)
    (Q : UniformHypergraph r V) (ι : U → V) :
    IsPairCoveringExt J Q ι =
      (Function.Injective ι ∧ J.IsHom Q ι ∧
        ∀ ⦃x y : U⦄, x ≠ y → ∃ e ∈ Q.edges, ι x ∈ e ∧ ι y ∈ e) := by rfl

/-- Characterization of `IsPairCoveringExt`. -/
lemma isPairCoveringExt_iff {r : ℕ} {U V : Type*} [DecidableEq V] {J : UniformHypergraph r U}
    {Q : UniformHypergraph r V} {ι : U → V} :
    IsPairCoveringExt J Q ι ↔
      Function.Injective ι ∧ J.IsHom Q ι ∧
        ∀ ⦃x y : U⦄, x ≠ y → ∃ e ∈ Q.edges, ι x ∈ e ∧ ι y ∈ e := Iff.rfl

/-- All pair-covering extension conditions on `Q` for `J`: `Q` has no isolated vertices,
`|V| ≤ pairCoverBound r |U|`, and `Q` admits a `J`-pair-covering extension `ι : U → V`. -/
def SatisfiesPairCoverConditions {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (J : UniformHypergraph r U) (Q : UniformHypergraph r V) : Prop :=
  UniformHasNoIsolated Q ∧ Fintype.card V ≤ pairCoverBound r (Fintype.card U) ∧
    ∃ ι : U → V, IsPairCoveringExt J Q ι

/-- Definitional unfolding of `SatisfiesPairCoverConditions`. -/
lemma satisfiesPairCoverConditions_def {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (J : UniformHypergraph r U) (Q : UniformHypergraph r V) :
    SatisfiesPairCoverConditions J Q =
      (UniformHasNoIsolated Q ∧ Fintype.card V ≤ pairCoverBound r (Fintype.card U) ∧
        ∃ ι : U → V, IsPairCoveringExt J Q ι) := by rfl

/-- Characterization of `SatisfiesPairCoverConditions`. -/
lemma satisfiesPairCoverConditions_iff {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {J : UniformHypergraph r U} {Q : UniformHypergraph r V} :
    SatisfiesPairCoverConditions J Q ↔
      UniformHasNoIsolated Q ∧ Fintype.card V ≤ pairCoverBound r (Fintype.card U) ∧
        ∃ ι : U → V, IsPairCoveringExt J Q ι := Iff.rfl

/-- Canonical finite family `Ext_r(J)` of canonical isomorphism representatives of
`J`-pair-covering extensions satisfying `SatisfiesPairCoverConditions`. -/
def pairCoverExts (r : ℕ) {U : Type*} [Fintype U] (J : UniformHypergraph r U) :
    Set (Σ k : ℕ, UniformHypergraph r (Fin k)) :=
  {Q | SatisfiesPairCoverConditions J Q.2 ∧ IsCanonIsoRep Q.2}

/-- Definitional unfolding of `pairCoverExts`. -/
lemma pairCoverExts_def (r : ℕ) {U : Type*} [Fintype U] (J : UniformHypergraph r U) :
    pairCoverExts r J = {Q | SatisfiesPairCoverConditions J Q.2 ∧ IsCanonIsoRep Q.2} := by rfl

/-- Membership characterization for `pairCoverExts`. -/
@[simp, grind =] lemma mem_pairCoverExts_iff {r : ℕ} {U : Type*} [Fintype U]
    {J : UniformHypergraph r U} {Q : Σ k : ℕ, UniformHypergraph r (Fin k)} :
    Q ∈ pairCoverExts r J ↔ SatisfiesPairCoverConditions J Q.2 ∧ IsCanonIsoRep Q.2 := Iff.rfl

/-- Combined pair-covering extension family `⋃ J ∈ 𝒜, pairCoverExts r J.2`. -/
def pairCoverExtsFamily (r : ℕ) (𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Set (Σ k : ℕ, UniformHypergraph r (Fin k)) :=
  ⋃ J ∈ 𝒜, pairCoverExts r J.2

/-- Definitional unfolding of `pairCoverExtsFamily`. -/
lemma pairCoverExtsFamily_def (r : ℕ) (𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    pairCoverExtsFamily r 𝒜 = ⋃ J ∈ 𝒜, pairCoverExts r J.2 := by rfl

/-- Membership characterization for `pairCoverExtsFamily`. -/
@[simp, grind =] lemma mem_pairCoverExtsFamily_iff {r : ℕ}
    {𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {Q : Σ k : ℕ, UniformHypergraph r (Fin k)} :
    Q ∈ pairCoverExtsFamily r 𝒜 ↔ ∃ J ∈ 𝒜, Q ∈ pairCoverExts r J.2 := by
  simp only [pairCoverExtsFamily, Set.mem_iUnion, mem_pairCoverExts_iff, Sigma.exists]
  exact ⟨fun ⟨a, b, h𝒜, hS, hC⟩ ↦ ⟨a, b, h𝒜, hS, hC⟩,
    fun ⟨a, b, h𝒜, hS, hC⟩ ↦ ⟨a, b, h𝒜, hS, hC⟩⟩

end PairCoveringDefs

/-! ### 2. Effective finite enumeration, finiteness, and nonemptiness -/

section PairCoverEnum

private lemma satisfiesPairCoverConditions_mapEquiv {r : ℕ} {U V W : Type*}
    [Fintype U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {J : UniformHypergraph r U} {Q : UniformHypergraph r V} (e : V ≃ W)
    (h : SatisfiesPairCoverConditions J Q) :
    SatisfiesPairCoverConditions J (Q.mapEquiv e) := by
  rw [satisfiesPairCoverConditions_iff] at h ⊢
  rcases h with ⟨hnoiso, hcard, ι, hι⟩
  rcases isPairCoveringExt_iff.mp hι with ⟨hinj, hhom, hpair⟩
  refine ⟨(uniformHasNoIsolated_congr_iso (isIso_iff.mpr ⟨Q.isoMapEquiv e⟩)).mp hnoiso,
    by simpa [Fintype.card_congr e] using hcard,
    fun u ↦ e (ι u), isPairCoveringExt_iff.mpr
      ⟨e.injective.comp hinj, isHom_iff.mpr fun ej hej ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · have himg : ej.image (fun u ↦ e (ι u)) = (ej.image ι).map e.toEmbedding := by
      ext w; simp only [Finset.mem_map, mem_image, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, hwu⟩ ↦ ⟨ι u, ⟨u, hu, rfl⟩, hwu⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, hwu⟩ ↦ ⟨u, hu, hwu⟩⟩
    rw [himg]
    exact map_mem_mapEquiv_edges_iff.mpr ((isHom_iff.mp hhom) ej hej)
  · obtain ⟨edge, hedge, hx, hy⟩ := hpair hxy
    exact ⟨edge.map e.toEmbedding, map_mem_mapEquiv_edges_iff.mpr hedge,
      Finset.mem_map.mpr ⟨ι x, hx, rfl⟩, Finset.mem_map.mpr ⟨ι y, hy, rfl⟩⟩

/-- Computable finite enumeration of `pairCoverExts r J`. -/
def pairCoverExtsFinset (r : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    (J : UniformHypergraph r U) : Finset (Σ k : ℕ, UniformHypergraph r (Fin k)) :=
  (allHypergraphsUpTo r (pairCoverBound r (Fintype.card U))).filter fun Q ↦
    ((∀ v : Fin Q.1, ∃ e ∈ Q.2.edges, v ∈ e) ∧
      ∃ ι : U → Fin Q.1, (∀ x y : U, ι x = ι y → x = y) ∧
        (∀ e ∈ J.edges, e.image ι ∈ Q.2.edges) ∧
        ∀ x y : U, x ≠ y → ∃ e ∈ Q.2.edges, ι x ∈ e ∧ ι y ∈ e) ∧
    ∀ σ : Equiv.Perm (Fin Q.1),
      hypergraphBitCode Q.2 ≤ hypergraphBitCode (Q.2.mapEquiv σ)

/-- Definitional unfolding of `pairCoverExtsFinset`. -/
lemma pairCoverExtsFinset_def (r : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    (J : UniformHypergraph r U) :
    pairCoverExtsFinset r J =
      (allHypergraphsUpTo r (pairCoverBound r (Fintype.card U))).filter fun Q ↦
        ((∀ v : Fin Q.1, ∃ e ∈ Q.2.edges, v ∈ e) ∧
          ∃ ι : U → Fin Q.1, (∀ x y : U, ι x = ι y → x = y) ∧
            (∀ e ∈ J.edges, e.image ι ∈ Q.2.edges) ∧
            ∀ x y : U, x ≠ y → ∃ e ∈ Q.2.edges, ι x ∈ e ∧ ι y ∈ e) ∧
        ∀ σ : Equiv.Perm (Fin Q.1),
          hypergraphBitCode Q.2 ≤ hypergraphBitCode (Q.2.mapEquiv σ) := by rfl

/-- Membership characterization for `pairCoverExtsFinset`. -/
@[simp, grind =] theorem mem_pairCoverExtsFinset_iff (r : ℕ) {U : Type*} [Fintype U]
    [DecidableEq U] (J : UniformHypergraph r U) (Q : Σ k : ℕ, UniformHypergraph r (Fin k)) :
    Q ∈ pairCoverExtsFinset r J ↔
      SatisfiesPairCoverConditions J Q.2 ∧ IsCanonIsoRep Q.2 := by
  rw [pairCoverExtsFinset_def, mem_filter, mem_allHypergraphsUpTo_iff,
    satisfiesPairCoverConditions_iff, uniformHasNoIsolated_iff, isCanonIsoRep_def]
  have hiff :
      (∃ ι : U → Fin Q.1, (∀ x y : U, ι x = ι y → x = y) ∧
        (∀ e ∈ J.edges, e.image ι ∈ Q.2.edges) ∧
        ∀ x y : U, x ≠ y → ∃ e ∈ Q.2.edges, ι x ∈ e ∧ ι y ∈ e) ↔
      ∃ ι : U → Fin Q.1, IsPairCoveringExt J Q.2 ι := by
    constructor
    · rintro ⟨ι, hinj, hhom, hpair⟩
      exact ⟨ι, isPairCoveringExt_iff.mpr
        ⟨fun _ _ h ↦ hinj _ _ h, isHom_iff.mpr hhom, fun x y hxy ↦ hpair x y hxy⟩⟩
    · rintro ⟨ι, hι⟩
      rcases isPairCoveringExt_iff.mp hι with ⟨hinj, hhom, hpair⟩
      exact ⟨ι, fun _ _ h ↦ hinj h, isHom_iff.mp hhom, fun x y hxy ↦ hpair hxy⟩
  refine ⟨fun ⟨hcard, ⟨hnoiso, hι⟩, hCan⟩ ↦ ⟨⟨hnoiso, by simpa using hcard, hiff.mp hι⟩, hCan⟩,
    fun ⟨⟨hnoiso, hcard, hι⟩, hCan⟩ ↦ ⟨by simpa using hcard, ⟨hnoiso, hiff.mpr hι⟩, hCan⟩⟩

/-- The coercion of `pairCoverExtsFinset r J` to a set equals `pairCoverExts r J`. -/
theorem coe_pairCoverExtsFinset (r : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    (J : UniformHypergraph r U) :
    (pairCoverExtsFinset r J : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) =
      pairCoverExts r J := by
  ext Q
  simp only [mem_coe, mem_pairCoverExtsFinset_iff, mem_pairCoverExts_iff]

/-- `pairCoverExts r J` is finite. -/
theorem finite_pairCoverExts (r : ℕ) {U : Type*} [Fintype U]
    (J : UniformHypergraph r U) : (pairCoverExts r J).Finite := by
  classical
  rw [← coe_pairCoverExtsFinset r J]
  exact Finset.finite_toSet _

/-- If `𝒜` is finite, then `pairCoverExtsFamily r 𝒜` is finite. -/
theorem finite_pairCoverExtsFamily {r : ℕ}
    {𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h𝒜 : 𝒜.Finite) :
    (pairCoverExtsFamily r 𝒜).Finite := by
  have hset : pairCoverExtsFamily r 𝒜 = ⋃ J ∈ 𝒜, pairCoverExts r J.2 := by
    ext Q; simp only [mem_pairCoverExtsFamily_iff, Set.mem_iUnion, Sigma.exists, exists_prop]
  rw [hset]
  exact h𝒜.biUnion fun J _ ↦ finite_pairCoverExts r J.2

/-- If `2 ≤ r` and `J` has at least one hyperedge, then `pairCoverExts r J` is nonempty. -/
theorem pairCoverExts_nonempty {r : ℕ} (hr : 2 ≤ r) {U : Type*} [Fintype U]
    {J : UniformHypergraph r U} (hJ : J.edges.Nonempty) :
    (pairCoverExts r J).Nonempty := by
  classical
  obtain ⟨e₀, he₀⟩ := hJ
  have hcardU : 2 ≤ Fintype.card U :=
    hr.trans ((J.edge_card e₀ he₀).symm.trans_le (card_le_univ e₀))
  let P : Finset (Finset U) :=
    (univ : Finset U).powersetCard 2 |>.filter fun p ↦ ¬ ∃ e ∈ J.edges, p ⊆ e
  let W := U ⊕ (↥P × Fin (r - 2))
  let mkAux : ↥P → Fin (r - 2) → W := fun p i ↦ Sum.inr (p, i)
  have hmkAux_inj : ∀ p : ↥P, Function.Injective (mkAux p) := fun p _ _ h ↦
    (Prod.mk.inj (Sum.inr.inj h)).2
  let pairEdge (p : ↥P) : Finset W :=
    p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (univ : Finset (Fin (r - 2))).map ⟨mkAux p, hmkAux_inj p⟩
  have hpairEdge_card : ∀ p : ↥P, (pairEdge p).card = r := fun p ↦ by
    have hdisj : Disjoint (p.1.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((univ : Finset (Fin (r - 2))).map ⟨mkAux p, hmkAux_inj p⟩) :=
      disjoint_left.mpr fun w hw₁ hw₂ ↦ by
        rcases mem_map.mp hw₁ with ⟨_, _, h1⟩
        rcases mem_map.mp hw₂ with ⟨_, _, h2⟩
        exact Sum.inl_ne_inr (h1.trans h2.symm)
    have hp2 : p.1.card = 2 := (mem_powersetCard.mp (mem_filter.mp p.2).1).2
    dsimp only [pairEdge]
    rw [card_union_of_disjoint hdisj, card_map, card_map, card_univ, Fintype.card_fin, hp2]
    omega
  let Q₀ : UniformHypergraph r W :=
    { edges :=
        J.edges.image (fun e ↦ e.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ P.attach.image pairEdge
      edge_card := fun e he ↦ by
        rcases mem_union.mp he with he₁ | he₂
        · rcases mem_image.mp he₁ with ⟨f, hf, rfl⟩; rw [card_map]; exact J.edge_card f hf
        · rcases mem_image.mp he₂ with ⟨p, _, rfl⟩; exact hpairEdge_card p }
  have hpair_cov : ∀ ⦃x y : U⦄, x ≠ y → ∃ e ∈ Q₀.edges, Sum.inl x ∈ e ∧ Sum.inl y ∈ e := by
    intro x y hxy
    have hmem2 : ({x, y} : Finset U) ∈ (univ : Finset U).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hxy⟩
    by_cases hcov : ∃ e ∈ J.edges, ({x, y} : Finset U) ⊆ e
    · rcases hcov with ⟨e, heJ, hsub⟩
      exact ⟨e.map ⟨Sum.inl, Sum.inl_injective⟩, mem_union_left _ (mem_image_of_mem _ heJ),
        mem_map.mpr ⟨x, hsub (mem_insert_self x {y}), rfl⟩,
        mem_map.mpr ⟨y, hsub (mem_insert_of_mem (mem_singleton_self y)), rfl⟩⟩
    · have hpP : ({x, y} : Finset U) ∈ P := mem_filter.mpr ⟨hmem2, hcov⟩
      exact ⟨pairEdge ⟨{x, y}, hpP⟩,
        mem_union_right _ (mem_image_of_mem pairEdge (mem_attach _ _)),
        mem_union_left _ (mem_map.mpr ⟨x, mem_insert_self x {y}, rfl⟩),
        mem_union_left _ (mem_map.mpr ⟨y, mem_insert_of_mem (mem_singleton_self y), rfl⟩)⟩
  have hnoiso : UniformHasNoIsolated Q₀ := uniformHasNoIsolated_iff.mpr fun w ↦ by
    rcases w with u | ⟨p, i⟩
    · have hne : ∃ v : U, v ≠ u := by
        by_contra h; push Not at h
        have h1 : Fintype.card U ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
        omega
      obtain ⟨v, hvu⟩ := hne
      obtain ⟨e, he, _, hu⟩ := hpair_cov hvu
      exact ⟨e, he, hu⟩
    · exact ⟨pairEdge p, mem_union_right _ (mem_image_of_mem pairEdge (mem_attach _ p)),
        mem_union_right _ (mem_map.mpr ⟨i, mem_univ i, rfl⟩)⟩
  have hcardW : Fintype.card W ≤ pairCoverBound r (Fintype.card U) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, pairCoverBound_def]
    have hPcard : P.card ≤ (Fintype.card U).choose 2 :=
      (card_le_card (filter_subset _ _)).trans_eq (by rw [card_powersetCard, card_univ])
    calc Fintype.card U + P.card * (r - 2)
        ≤ Fintype.card U + (Fintype.card U).choose 2 * (r - 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hPcard) _
      _ = Fintype.card U + (r - 2) * (Fintype.card U).choose 2 := by rw [Nat.mul_comm]
  have hcond₀ : SatisfiesPairCoverConditions J Q₀ := by
    refine satisfiesPairCoverConditions_iff.mpr ⟨hnoiso, hcardW, Sum.inl,
      isPairCoveringExt_iff.mpr ⟨Sum.inl_injective, isHom_iff.mpr fun e he ↦ ?_, hpair_cov⟩⟩
    have himg : e.image Sum.inl = e.map ⟨(Sum.inl : U → W), Sum.inl_injective⟩ := by
      ext z; simp only [mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    rw [himg]
    exact mem_union_left _ (mem_image_of_mem _ he)
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let Q₁ := Q₀.mapEquiv eW
  obtain ⟨σ, hcanon⟩ := exists_canonIsoRep Q₁
  refine ⟨⟨Fintype.card W, Q₁.mapEquiv σ⟩, mem_pairCoverExts_iff.mpr ⟨?_, hcanon⟩⟩
  rw [mapEquiv_trans]
  exact satisfiesPairCoverConditions_mapEquiv (eW.trans σ) hcond₀

/-- If every hypergraph in `𝒜` has a hyperedge, then every member of `pairCoverExtsFamily r 𝒜`
has a hyperedge. -/
theorem hasNonemptyEdges_pairCoverExtsFamily {r : ℕ}
    {𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h𝒜ne : FamilyHasNonemptyEdges 𝒜) :
    FamilyHasNonemptyEdges (pairCoverExtsFamily r 𝒜) := by
  rw [familyHasNonemptyEdges_def]
  intro Q hQ
  rw [mem_pairCoverExtsFamily_iff] at hQ
  rcases hQ with ⟨J, hJ𝒜, hQJ⟩
  obtain ⟨e₀, he₀⟩ := (familyHasNonemptyEdges_def _).mp h𝒜ne J hJ𝒜
  rcases satisfiesPairCoverConditions_iff.mp (mem_pairCoverExts_iff.mp hQJ).1 with
    ⟨_, _, ι, hι⟩
  exact ⟨e₀.image ι, (isHom_iff.mp (isPairCoveringExt_iff.mp hι).2.1) e₀ he₀⟩

end PairCoverEnum

/-! ### 3. Minimum-support maximizers and pair-covering transfer -/

section PairCoveringTransfer

private lemma embeds_trans_local {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

private lemma embeds_of_iso_embeds {r : ℕ} {U V W : Type*} [DecidableEq W]
    {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r V} {H : UniformHypergraph r W}
    (φ : F₁.Iso F₂) (h : F₂.Embeds H) : F₁.Embeds H := by
  classical
  rcases embeds_iff.mp h with ⟨g, hg⟩
  exact (hg.comp φ.isInducedEmbed.isEmbed).embeds

private lemma isFree_of_iso {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} (ψ : F.Iso G)
    (hG : G.IsFree ℱ) : F.IsFree ℱ :=
  isFree_iff.mpr fun K hK hKF ↦
    (isFree_iff.mp hG) K hK (embeds_trans_local hKF ψ.isInducedEmbed.isEmbed.embeds)

private lemma isFree_congr_iso {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} (hiso : F.IsIso G) :
    F.IsFree ℱ ↔ G.IsFree ℱ := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact ⟨isFree_of_iso φ.symm, isFree_of_iso φ⟩

private lemma induceFinset_embeds {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) : (H.induceFinset S).Embeds H := by
  refine embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective,
    isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [show e.image Subtype.val = e.map (Function.Embedding.subtype (· ∈ S)) from
    (Finset.map_eq_image (Function.Embedding.subtype (· ∈ S)) e).symm]
  exact mem_edges_induceFinset_iff.mp he

private lemma filter_ne_zero_nonempty_of_mem_simplex {V : Type*} [Fintype V]
    {x : V → ℝ} (hx : x ∈ simplexSet V) : (Finset.univ.filter (x · ≠ 0)).Nonempty := by
  classical
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hx0 : ∀ w : V, x w = 0 := fun w ↦ by
    by_contra hw
    have hwS : w ∈ Finset.univ.filter (x · ≠ 0) := mem_filter.mpr ⟨mem_univ w, hw⟩
    rw [h] at hwS
    exact notMem_empty w hwS
  have h1 := (mem_simplexSet_iff.mp hx).2
  simp [hx0] at h1

private lemma swapWeight_mem_simplexSet {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} (hx : x ∈ simplexSet V) {u v : V} (huv : u ≠ v) :
    (fun w ↦ if w = u then x u + x v else if w = v then 0 else x w) ∈ simplexSet V := by
  let y : V → ℝ := fun w ↦ if w = u then x u + x v else if w = v then 0 else x w
  have hxnn : ∀ w, 0 ≤ x w := (mem_simplexSet_iff.mp hx).1
  refine mem_simplexSet_iff.mpr ⟨fun w ↦ ?_, ?_⟩
  · change 0 ≤ y w; dsimp only [y]; split_ifs
    · exact add_nonneg (hxnn u) (hxnn v)
    · exact le_rfl
    · exact hxnn w
  · have h1 := add_sum_erase (univ : Finset V) y (mem_univ u)
    have h2 := add_sum_erase ((univ : Finset V).erase u) y
      (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)
    have h3 : ∑ w ∈ ((univ : Finset V).erase u).erase v, y w =
        ∑ w ∈ ((univ : Finset V).erase u).erase v, x w := sum_congr rfl fun w hw ↦ by
      simp [y, (mem_erase.mp (mem_erase.mp hw).2).1, (mem_erase.mp hw).1]
    have hx1 := add_sum_erase (univ : Finset V) x (mem_univ u)
    have hx2 := add_sum_erase ((univ : Finset V).erase u) x
      (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)
    have hyu : y u = x u + x v := by simp [y]
    have hyv : y v = 0 := by simp [y, huv.symm]
    linarith [(mem_simplexSet_iff.mp hx).2]

private lemma empty_isFree_of_familyHasNonemptyEdges {r : ℕ} {V : Type*} [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hℱ : FamilyHasNonemptyEdges ℱ) :
    (empty r V).IsFree ℱ := by
  rw [isFree_iff]
  intro F hF hFemb
  obtain ⟨e, he⟩ := (familyHasNonemptyEdges_def _).mp hℱ F hF
  rcases embeds_iff.mp hFemb with ⟨f, hf⟩
  have hmem := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
  simp at hmem

private lemma partBlowup_isFree_pairCoverExtsFamily {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {𝒜 : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    {G : UniformHypergraph r V} (hG : G.IsFree 𝒜) (c : V → ℕ) :
    (G.partBlowup c).IsFree (pairCoverExtsFamily r 𝒜) := by
  rw [isFree_iff]
  intro Q hQ hQemb
  rw [mem_pairCoverExtsFamily_iff] at hQ
  rcases hQ with ⟨J, hJ𝒜, hQJ⟩
  rcases satisfiesPairCoverConditions_iff.mp (mem_pairCoverExts_iff.mp hQJ).1 with
    ⟨_, _, ι, hι⟩
  rcases isPairCoveringExt_iff.mp hι with ⟨hιinj, hιhom, hιpair⟩
  rcases embeds_iff.mp hQemb with ⟨φ, hφ⟩
  rcases isEmbed_iff.mp hφ with ⟨hφinj, hφhom⟩
  let ψ : Fin J.1 → V := fun a ↦ (φ (ι a)).1
  have hψinj : Function.Injective ψ := fun a b hab ↦ by
    by_contra hne
    obtain ⟨e, heQ, hae, hbe⟩ := hιpair hne
    have hmem := mem_edges_partBlowup_iff.mp ((isHom_iff.mp hφhom) e heQ)
    have hinj_fst :
        Set.InjOn Sigma.fst ((e.image φ : Finset (Σ u : V, Fin (c u))) :
          Set (Σ u : V, Fin (c u))) :=
      injOn_of_card_image_eq (hmem.2.1.trans hmem.1.symm)
    exact hne (hιinj (hφinj (hinj_fst (mem_image_of_mem φ hae) (mem_image_of_mem φ hbe) hab)))
  have hψhom : J.2.IsHom G ψ := isHom_iff.mpr fun ej hej ↦ by
    have heB : (ej.image ι).image φ ∈ (G.partBlowup c).edges :=
      (isHom_iff.mp hφhom) _ ((isHom_iff.mp hιhom) ej hej)
    have himg : ej.image ψ = ((ej.image ι).image φ).image Sigma.fst := by
      rw [Finset.image_image, Finset.image_image]; rfl
    rw [himg]
    exact (mem_edges_partBlowup_iff.mp heB).2.2
  exact (isFree_iff.mp hG) J hJ𝒜 (embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψinj, hψhom⟩⟩)

/-- Existence of an optimal simplex weight with minimum nonzero support cardinality. -/
theorem exists_minSupport_maximizer {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) :
    ∃ x : V → ℝ, H.IsOptimalWeight x ∧
      ∀ y : V → ℝ, H.IsOptimalWeight y →
        #(Finset.univ.filter (x · ≠ 0)) ≤ #(Finset.univ.filter (y · ≠ 0)) := by
  classical
  obtain ⟨z, hz⟩ := H.exists_isOptimalWeight
  let P : ℕ → Prop := fun k ↦ ∃ x : V → ℝ, H.IsOptimalWeight x ∧ #(univ.filter (x · ≠ 0)) = k
  have hP : ∃ k, P k := ⟨#(univ.filter (z · ≠ 0)), z, hz, rfl⟩
  obtain ⟨x, hx, hxcard⟩ := Nat.find_spec hP
  exact ⟨x, hx, fun y hy ↦ hxcard ▸ Nat.find_min' hP ⟨y, hy, rfl⟩⟩

private lemma coversPairs_induceFinset_minSupport {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {x : V → ℝ}
    (hx : H.IsOptimalWeight x)
    (hmin : ∀ y : V → ℝ, H.IsOptimalWeight y →
      #(Finset.univ.filter (x · ≠ 0)) ≤ #(Finset.univ.filter (y · ≠ 0))) :
    let S : Finset V := Finset.univ.filter (x · ≠ 0)
    CoversPairs (H.induceFinset S) := by
  classical
  dsimp only
  set S : Finset V := Finset.univ.filter (x · ≠ 0)
  let D : UniformHypergraph r ↥S := H.induceFinset S
  obtain ⟨hx_mem, hx_eq⟩ := isOptimalWeight_iff.mp hx
  have hxnn : ∀ w, 0 ≤ x w := (mem_simplexSet_iff.mp hx_mem).1
  rw [coversPairs_iff]
  intro a b hab
  by_contra hno
  let u : V := a.1
  let v : V := b.1
  have huS : u ∈ S := a.2
  have hvS : v ∈ S := b.2
  have huv : u ≠ v := fun h ↦ hab (Subtype.ext h)
  have hxu_pos : 0 < x u := lt_of_le_of_ne (hxnn u) (Ne.symm (mem_filter.mp huS).2)
  have hxv_pos : 0 < x v := lt_of_le_of_ne (hxnn v) (Ne.symm (mem_filter.mp hvS).2)
  let y₁ : V → ℝ := fun w ↦ if w = u then x u + x v else if w = v then 0 else x w
  let y₂ : V → ℝ := fun w ↦ if w = v then x v + x u else if w = u then 0 else x w
  have hy₁_mem : y₁ ∈ simplexSet V := swapWeight_mem_simplexSet hx_mem huv
  have hy₂_mem : y₂ ∈ simplexSet V := swapWeight_mem_simplexSet hx_mem huv.symm
  have hedge_id : ∀ e ∈ H.edges,
      x u * (∏ w ∈ e, y₁ w) + x v * (∏ w ∈ e, y₂ w) = (x u + x v) * (∏ w ∈ e, x w) := by
    intro e he
    have hy₁_ne : ∀ w, w ≠ u → w ≠ v → y₁ w = x w := fun w h1 h2 ↦ by simp [y₁, h1, h2]
    have hy₂_ne : ∀ w, w ≠ u → w ≠ v → y₂ w = x w := fun w h1 h2 ↦ by simp [y₂, h1, h2]
    by_cases hu : u ∈ e <;> by_cases hv : v ∈ e
    · have hnotS : ¬ e ⊆ S := fun heS ↦ by
        let e' : Finset ↥S := e.subtype (· ∈ S)
        have hmap : e'.map (Function.Embedding.subtype (· ∈ S)) = e := by
          ext z; simp only [e', Finset.mem_map]
          exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (mem_subtype.mp hw),
            fun hz ↦ ⟨⟨z, heS hz⟩, mem_subtype.mpr hz, rfl⟩⟩
        have he' : e' ∈ D.edges := mem_edges_induceFinset_iff.mpr (hmap ▸ he)
        exact hno ⟨e', he', mem_subtype.mpr hu, mem_subtype.mpr hv⟩
      obtain ⟨w, hwe, hwS⟩ := not_subset.mp hnotS
      have hwu : w ≠ u := fun h ↦ hwS (h ▸ huS)
      have hwv : w ≠ v := fun h ↦ hwS (h ▸ hvS)
      have hxw : x w = 0 := by by_contra h; exact hwS (mem_filter.mpr ⟨mem_univ w, h⟩)
      rw [prod_eq_zero hwe hxw, prod_eq_zero hwe ((hy₁_ne w hwu hwv).trans hxw),
        prod_eq_zero hwe ((hy₂_ne w hwu hwv).trans hxw)]
      ring
    · have hp1 : ∏ w ∈ e, y₁ w = (x u + x v) * ∏ w ∈ e.erase u, x w := by
        rw [← mul_prod_erase e y₁ hu, show y₁ u = x u + x v by simp [y₁]]
        exact congrArg _ (prod_congr rfl fun w hw ↦
          hy₁_ne w (mem_erase.mp hw).1 fun h ↦ hv (h ▸ (mem_erase.mp hw).2))
      have hp2 : ∏ w ∈ e, y₂ w = 0 := by
        rw [← mul_prod_erase e y₂ hu, show y₂ u = 0 by simp [y₂, huv], zero_mul]
      rw [hp1, hp2, ← mul_prod_erase e x hu]
      ring
    · have hp1 : ∏ w ∈ e, y₁ w = 0 := by
        rw [← mul_prod_erase e y₁ hv, show y₁ v = 0 by simp [y₁, huv.symm], zero_mul]
      have hp2 : ∏ w ∈ e, y₂ w = (x v + x u) * ∏ w ∈ e.erase v, x w := by
        rw [← mul_prod_erase e y₂ hv, show y₂ v = x v + x u by simp [y₂]]
        exact congrArg _ (prod_congr rfl fun w hw ↦
          hy₂_ne w (fun h ↦ hu (h ▸ (mem_erase.mp hw).2)) (mem_erase.mp hw).1)
      rw [hp1, hp2, ← mul_prod_erase e x hv]
      ring
    · rw [prod_congr rfl fun w hw ↦ hy₁_ne w (fun h ↦ hu (h ▸ hw)) (fun h ↦ hv (h ▸ hw)),
        prod_congr rfl fun w hw ↦ hy₂_ne w (fun h ↦ hu (h ▸ hw)) (fun h ↦ hv (h ▸ hw))]
      ring
  have hpoly_id :
      x u * H.lagrangianPoly y₁ + x v * H.lagrangianPoly y₂ =
        (x u + x v) * H.lagrangianPoly x := by
    simp only [lagrangianPoly_def, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl hedge_id
  have hy₁_le : H.lagrangianPoly y₁ ≤ H.lagrangianPoly x :=
    hx_eq.symm ▸ H.lagrangianPoly_le_lagrangian hy₁_mem
  have hy₂_le : H.lagrangianPoly y₂ ≤ H.lagrangianPoly x :=
    hx_eq.symm ▸ H.lagrangianPoly_le_lagrangian hy₂_mem
  have hy₁_eq : H.lagrangianPoly y₁ = H.lagrangian := by nlinarith [hx_eq]
  have hy₁_opt : H.IsOptimalWeight y₁ := isOptimalWeight_iff.mpr ⟨hy₁_mem, hy₁_eq⟩
  have hsub : univ.filter (y₁ · ≠ 0) ⊆ S.erase v := fun w hw ↦ by
    have hwnz := (mem_filter.mp hw).2
    have hwv : w ≠ v := fun h ↦ by subst h; simp [y₁, huv.symm] at hwnz
    refine mem_erase.mpr ⟨hwv, mem_filter.mpr ⟨mem_univ w, fun hxw ↦ ?_⟩⟩
    by_cases hwu : w = u
    · exact (mem_filter.mp huS).2 (hwu ▸ hxw)
    · simp [y₁, hwu, hwv, hxw] at hwnz
  exact Nat.lt_irrefl S.card ((hmin y₁ hy₁_opt).trans_lt
    ((card_le_card hsub).trans_lt (card_erase_lt_of_mem hvS)))

private lemma lagrangian_induceFinset_eq_of_isOptimalWeight {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {x : V → ℝ}
    (hx : H.IsOptimalWeight x) :
    let S : Finset V := Finset.univ.filter (x · ≠ 0)
    (H.induceFinset S).lagrangian = H.lagrangian := by
  classical
  dsimp only
  set S : Finset V := Finset.univ.filter (x · ≠ 0)
  obtain ⟨hx_mem, hx_eq⟩ := isOptimalWeight_iff.mp hx
  have hSne : S.Nonempty := filter_ne_zero_nonempty_of_mem_simplex hx_mem
  rw [H.lagrangian_induceFinset (Or.inr hSne)]
  refine le_antisymm (H.lagrangian_induce_le S) ?_
  have hpoly : H.lagrangianPoly x = (H.induce S).lagrangianPoly x := by
    rw [lagrangianPoly_def, lagrangianPoly_def, ← sum_filter_add_sum_filter_not H.edges (· ⊆ S),
      edges_induce]
    have hzero : ∑ e ∈ H.edges.filter (fun f ↦ ¬ f ⊆ S), ∏ w ∈ e, x w = 0 :=
      sum_eq_zero fun e he ↦ by
        obtain ⟨w, hwe, hwS⟩ := not_subset.mp (mem_filter.mp he).2
        exact prod_eq_zero hwe (by by_contra h; exact hwS (mem_filter.mpr ⟨mem_univ w, h⟩))
    rw [hzero, add_zero]
  rw [← hx_eq, hpoly]
  exact (H.induce S).lagrangianPoly_le_lagrangian hx_mem

private lemma not_isFree_pairCoverExts_of_coversPairs_embeds {r j : ℕ} (hr : 2 ≤ r)
    {V : Type*} [DecidableEq V] {J : UniformHypergraph r (Fin j)} (hJe : J.edges.Nonempty)
    {D : UniformHypergraph r V} (hcov : CoversPairs D) (hemb : J.Embeds D) :
    ¬ D.IsFree (pairCoverExts r J) := by
  classical
  intro hDfree
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  obtain ⟨e₀, he₀⟩ := hJe
  have hvJ : 2 ≤ j := hr.trans
    ((J.edge_card e₀ he₀).symm.trans_le ((card_le_univ e₀).trans_eq (Fintype.card_fin j)))
  let P : Finset (Finset (Fin j)) := (univ : Finset (Fin j)).powersetCard 2
  have hedge_exists : ∀ p : ↥P, ∃ e ∈ D.edges, p.1.image f ⊆ e := fun p ↦ by
    have hp2 : (p.1.image f).card = 2 :=
      (card_image_of_injective _ hfinj).trans (mem_powersetCard.mp p.2).2
    obtain ⟨u, v, huv, hpimg⟩ := card_eq_two.mp hp2
    obtain ⟨e, heD, hue, hve⟩ := (coversPairs_iff.mp hcov) huv
    exact ⟨e, heD, hpimg ▸ fun z hz ↦ by
      rcases mem_insert.mp hz with rfl | hz'
      · exact hue
      · rw [mem_singleton.mp hz']; exact hve⟩
  let edgeOf : ↥P → Finset V := fun p ↦ (hedge_exists p).choose
  have hedgeOf_mem : ∀ p : ↥P, edgeOf p ∈ D.edges := fun p ↦ (hedge_exists p).choose_spec.1
  have hedgeOf_sub : ∀ p : ↥P, p.1.image f ⊆ edgeOf p := fun p ↦ (hedge_exists p).choose_spec.2
  let W : Finset V := P.attach.biUnion edgeOf
  have hmemW : ∀ (p : ↥P) {z : V}, z ∈ edgeOf p → z ∈ W := fun p _ hz ↦
    mem_biUnion.mpr ⟨p, mem_attach _ p, hz⟩
  have hf_mem_W : ∀ a : Fin j, f a ∈ W := fun a ↦ by
    have hne : ∃ b : Fin j, b ≠ a := by
      by_contra h; push Not at h
      have h1 : Fintype.card (Fin j) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun x y ↦ (h x).trans (h y).symm
      rw [Fintype.card_fin] at h1; omega
    obtain ⟨b, hba⟩ := hne
    have hpP : ({a, b} : Finset (Fin j)) ∈ P :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hba.symm⟩
    exact hmemW ⟨{a, b}, hpP⟩
      (hedgeOf_sub ⟨{a, b}, hpP⟩ (mem_image_of_mem f (mem_insert_self a {b})))
  have hW_eq : W = (univ : Finset (Fin j)).image f ∪
      P.attach.biUnion (fun p ↦ edgeOf p \ p.1.image f) := by
    ext z; simp only [W, mem_union, mem_biUnion, mem_attach, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      by_cases hzp : z ∈ p.1.image f
      · left; rcases mem_image.mp hzp with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
      · right; exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, hzp⟩⟩
    · rintro (⟨a, rfl⟩ | ⟨p, hzp⟩)
      · simpa [W] using hf_mem_W a
      · exact ⟨p, (Finset.mem_sdiff.mp hzp).1⟩
  have hW_card : W.card ≤ pairCoverBound r j := by
    rw [hW_eq, pairCoverBound_def]
    have h1 : ((univ : Finset (Fin j)).image f).card ≤ j := card_image_le.trans_eq (by simp)
    have h2 : (P.attach.biUnion (fun p ↦ edgeOf p \ p.1.image f)).card ≤
        (r - 2) * j.choose 2 := by
      calc _ ≤ ∑ p ∈ P.attach, (edgeOf p \ p.1.image f).card := card_biUnion_le
        _ = ∑ _p ∈ P.attach, (r - 2) := sum_congr rfl fun p _ ↦ by
            have hp2 : (p.1.image f).card = 2 :=
              (card_image_of_injective _ hfinj).trans (mem_powersetCard.mp p.2).2
            rw [card_sdiff_of_subset (hedgeOf_sub p), D.edge_card _ (hedgeOf_mem p), hp2]
        _ = (r - 2) * j.choose 2 := by
            rw [sum_const, card_attach, smul_eq_mul, card_powersetCard, card_univ,
              Fintype.card_fin, Nat.mul_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)
  let E' : Finset (Finset V) := (J.edges.image (Finset.image f)) ∪ (P.attach.image edgeOf)
  have hE' : E' ⊆ (D.induce W).edges := fun e he ↦ by
    rw [mem_induce_edges_iff]; rcases mem_union.mp he with he₁ | he₂
    · rcases mem_image.mp he₁ with ⟨ej, hej, rfl⟩
      exact ⟨(isHom_iff.mp hfhom) ej hej, fun _ hz ↦ by
        rcases mem_image.mp hz with ⟨a, _, rfl⟩; exact hf_mem_W a⟩
    · rcases mem_image.mp he₂ with ⟨p, _, rfl⟩
      exact ⟨hedgeOf_mem p, fun _ hz ↦ hmemW p hz⟩
  let Q₀ := D.restrictSubhypergraph W E' hE'
  have hsub_edge_mem : ∀ p : ↥P, (edgeOf p).subtype (· ∈ W) ∈ Q₀.edges := fun p ↦ by
    have himg : ((edgeOf p).subtype (· ∈ W)).image Subtype.val = edgeOf p := by
      ext z; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun hz ↦ ⟨hmemW p hz, hz⟩⟩
    rw [mem_edges_restrictSubhypergraph_iff, himg]
    exact mem_union_right _ (mem_image_of_mem edgeOf (mem_attach _ p))
  have hnoiso : UniformHasNoIsolated Q₀ := uniformHasNoIsolated_iff.mpr fun w ↦ by
    obtain ⟨p, -, hwp⟩ := mem_biUnion.mp w.2
    exact ⟨(edgeOf p).subtype (· ∈ W), hsub_edge_mem p, mem_subtype.mpr hwp⟩
  let ι : Fin j → ↥W := fun a ↦ ⟨f a, hf_mem_W a⟩
  have hιinj : Function.Injective ι := fun a b h ↦ hfinj (congrArg Subtype.val h)
  have hιhom : J.IsHom Q₀ ι := isHom_iff.mpr fun ej hej ↦ by
    have himg : (ej.image ι).image Subtype.val = ej.image f := by
      ext z; simp only [mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hxz⟩ ↦ ⟨a, ha, hxz⟩,
        fun ⟨a, ha, hfa⟩ ↦ ⟨ι a, ⟨a, ha, rfl⟩, hfa⟩⟩
    rw [mem_edges_restrictSubhypergraph_iff, himg]
    exact mem_union_left _ (mem_image_of_mem _ hej)
  have hιpair : ∀ ⦃a b : Fin j⦄, a ≠ b → ∃ e ∈ Q₀.edges, ι a ∈ e ∧ ι b ∈ e := by
    intro a b hab
    have hpP : ({a, b} : Finset (Fin j)) ∈ P :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hab⟩
    let p : ↥P := ⟨{a, b}, hpP⟩
    have hsub := hedgeOf_sub p
    exact ⟨(edgeOf p).subtype (· ∈ W), hsub_edge_mem p,
      mem_subtype.mpr (hsub (mem_image_of_mem f (mem_insert_self a {b}))),
      mem_subtype.mpr (hsub (mem_image_of_mem f (mem_insert_of_mem (mem_singleton_self b))))⟩
  have hcond₀ : SatisfiesPairCoverConditions J Q₀ := satisfiesPairCoverConditions_iff.mpr
    ⟨hnoiso, by simpa using hW_card, ι, isPairCoveringExt_iff.mpr ⟨hιinj, hιhom, hιpair⟩⟩
  let eW : ↥W ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  let Q₁ := Q₀.mapEquiv eW
  obtain ⟨σ, hcanon⟩ := exists_canonIsoRep Q₁
  let Q : Σ k : ℕ, UniformHypergraph r (Fin k) := ⟨W.card, Q₁.mapEquiv σ⟩
  have hQeq : Q.2 = Q₀.mapEquiv (eW.trans σ) := by dsimp only [Q, Q₁]; rw [mapEquiv_trans]
  have hQmem : Q ∈ pairCoverExts r J := mem_pairCoverExts_iff.mpr ⟨by
    rw [show Q.2 = Q₀.mapEquiv (eW.trans σ) from hQeq]
    exact satisfiesPairCoverConditions_mapEquiv (eW.trans σ) hcond₀, hcanon⟩
  exact (isFree_iff.mp hDfree) Q hQmem
    (embeds_of_iso_embeds (hQeq ▸ (Q₀.isoMapEquiv (eW.trans σ)).symm)
      (D.restrictSubhypergraph_embeds W E' hE'))

/-- Minimum-support half of pair-covering transfer: if `H` is `(pairCoverExtsFamily r 𝒜)`-free
and `x` is a minimum-support optimal weight for `H`, then `H.induceFinset supp(x)` is `𝒜`-free,
covers pairs, and has the same Lagrangian as `H`. -/
theorem pairCoveringTransfer_minSupport {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) {𝒜 : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    (h𝒜ne : FamilyHasNonemptyEdges 𝒜) (H : UniformHypergraph r V) (x : V → ℝ)
    (hHfree : H.IsFree (pairCoverExtsFamily r 𝒜))
    (hx : H.IsOptimalWeight x)
    (hmin : ∀ y : V → ℝ, H.IsOptimalWeight y →
      #(Finset.univ.filter (x · ≠ 0)) ≤ #(Finset.univ.filter (y · ≠ 0))) :
    let S : Finset V := Finset.univ.filter (x · ≠ 0)
    let D : UniformHypergraph r ↥S := H.induceFinset S
    D.IsFree 𝒜 ∧ CoversPairs D ∧ D.lagrangian = H.lagrangian := by
  classical
  dsimp only
  set S : Finset V := Finset.univ.filter (x · ≠ 0)
  set D : UniformHypergraph r ↥S := H.induceFinset S
  have hcov : CoversPairs D := coversPairs_induceFinset_minSupport H hx hmin
  have hlag_eq : D.lagrangian = H.lagrangian := lagrangian_induceFinset_eq_of_isOptimalWeight H hx
  have hD_free : D.IsFree 𝒜 := by
    rw [isFree_iff]
    intro J hJ𝒜 hJemb
    have hnot : ¬ D.IsFree (pairCoverExts r J.2) :=
      not_isFree_pairCoverExts_of_coversPairs_embeds hr
        ((familyHasNonemptyEdges_def _).mp h𝒜ne J hJ𝒜) hcov hJemb
    rw [isFree_iff] at hnot
    push Not at hnot
    obtain ⟨Q, hQ, hQD⟩ := hnot
    exact (isFree_iff.mp hHfree) Q (mem_pairCoverExtsFamily_iff.mpr ⟨J, hJ𝒜, hQ⟩)
      (embeds_trans_local hQD (induceFinset_embeds H S))
  exact ⟨hD_free, hcov, hlag_eq⟩

/-- Turán-density half of pair-covering transfer: for `2 ≤ r` and any family `𝒜` whose members
all have nonempty edge sets,
`turanDensity r (pairCoverExtsFamily r 𝒜) = normClassLagrangian (forbClass r 𝒜)`. -/
theorem turanDensity_pairCoverExtsFamily_eq (r : ℕ) (hr : 2 ≤ r)
    {𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (h𝒜ne : FamilyHasNonemptyEdges 𝒜) :
    turanDensity r (pairCoverExtsFamily r 𝒜) = normClassLagrangian (forbClass r 𝒜) := by
  classical
  let ℱ' := pairCoverExtsFamily r 𝒜
  have hnorm_nn : 0 ≤ normClassLagrangian (forbClass r 𝒜) :=
    normClassLagrangian_nonneg (forbClass r 𝒜)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hlower : normClassLagrangian (forbClass r 𝒜) ≤ turanDensity r ℱ' := by
    rw [normClassLagrangian_def, classLagrangian_def]
    rw [show turanDensity r ℱ' = (r.factorial : ℝ) * (turanDensity r ℱ' / (r.factorial : ℝ)) by
      have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp]
    refine mul_le_mul_of_nonneg_left
      (Real.sSup_le ?_ (div_nonneg (turanDensity_nonneg r ℱ') (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _)
    rintro _ ⟨G, hG, hGpos, rfl⟩
    refine (le_div_iff₀' hfac_pos).mpr ?_
    have : Nonempty (Fin G.1) := Fin.pos_iff_nonempty.mp hGpos
    have hG_free : G.2.IsFree 𝒜 := mem_forbClass_iff.mp hG
    rcases G.2.exists_isOptimalWeight with ⟨x, hx⟩
    have hx' := mem_simplexSet_iff.mp (isOptimalWeight_iff.mp hx).1
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin G.1, 0 < x v₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ v : Fin G.1, x v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ le_antisymm (hall v) (hx'.1 v)
      linarith [hx'.2]
    let c : ℕ → Fin G.1 → ℕ := fun n v ↦ ⌊(n : ℝ) * x v⌋₊
    let B (n : ℕ) := G.2.partBlowup (c n)
    let V (n : ℕ) : ℕ := Fintype.card (Σ v : Fin G.1, Fin (c n v))
    have hV_top : Tendsto V atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt ((b + 1 : ℝ) / x v₀)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : (n : ℝ) * x v₀ < (c n v₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hbn : (b : ℝ) + 1 < (n : ℝ) * x v₀ :=
        (div_lt_iff₀ hv₀).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
      have hnat : c n v₀ ≤ V n := by
        dsimp only [V]
        rw [Fintype.card_sigma]
        simpa only [Fintype.card_fin] using
          Finset.single_le_sum (f := fun v : Fin G.1 ↦ c n v)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
      have hV_ge : (c n v₀ : ℝ) ≤ (V n : ℝ) := by exact_mod_cast hnat
      exact_mod_cast (by linarith : (b : ℝ) ≤ (V n : ℝ))
    have htur_tend : Tendsto
        (fun n : ℕ ↦ (turanNumber r ℱ' (V n) : ℝ) / ((V n).choose r : ℝ))
        atTop (nhds (turanDensity r ℱ')) :=
      (tendsto_turanNumber_div_choose_turanDensity r ℱ').comp hV_top
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases G.2.exists_nat_le_edgeDensity_partBlowup_floor (by omega : 1 ≤ r) hx hε with
      ⟨N₀, hN₀⟩
    have hle_ev : ∀ᶠ n : ℕ in atTop,
        (r.factorial : ℝ) * G.2.lagrangian - ε ≤
          (turanNumber r ℱ' (V n) : ℝ) / ((V n).choose r : ℝ) := by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hB_le : #(B n).edges ≤ turanNumber r ℱ' (V n) :=
        card_edges_le_turanNumber_of_fintype (partBlowup_isFree_pairCoverExtsFamily hG_free (c n))
      have hdens_le : ((B n).edgeDensity : ℝ) ≤
          (turanNumber r ℱ' (V n) : ℝ) / ((V n).choose r : ℝ) := by
        rw [edgeDensity_def]; push_cast
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hB_le) (by positivity)
      exact (hN₀ n hn).trans hdens_le
    linarith [ge_of_tendsto htur_tend hle_ev]
  have hupper : turanDensity r ℱ' ≤ normClassLagrangian (forbClass r 𝒜) := by
    refine le_of_tendsto (tendsto_factorial_mul_turanNumber_div_pow_turanDensity r ℱ') ?_
    filter_upwards [Filter.eventually_ge_atTop r] with n hrn
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hrn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    obtain ⟨H, hHfree, hHedges⟩ := exists_isFree_card_edges_eq_turanNumber
      (empty_isFree_of_familyHasNonemptyEdges (V := Fin n)
        (hasNonemptyEdges_pairCoverExtsFamily h𝒜ne))
    obtain ⟨x, hx, hmin⟩ := exists_minSupport_maximizer H
    obtain ⟨hDfree, _, hDlag⟩ := pairCoveringTransfer_minSupport hr h𝒜ne H x hHfree hx hmin
    set S : Finset (Fin n) := Finset.univ.filter (x · ≠ 0)
    let D₀ : UniformHypergraph r ↥S := H.induceFinset S
    let eS : ↥S ≃ Fin S.card := (S.orderIsoOfFin rfl).symm.toEquiv
    let D : UniformHypergraph r (Fin S.card) := D₀.mapEquiv eS
    have hD_free : ⟨S.card, D⟩ ∈ forbClass r 𝒜 :=
      mem_forbClass_iff.mpr ((isFree_congr_iso (isIso_iff.mpr ⟨D₀.isoMapEquiv eS⟩)).mp hDfree)
    have hS_pos : 0 < S.card :=
      (filter_ne_zero_nonempty_of_mem_simplex (isOptimalWeight_iff.mp hx).1).card_pos
    calc (r.factorial : ℝ) * (turanNumber r ℱ' n : ℝ) / (n : ℝ) ^ r
        = (r.factorial : ℝ) * ((#H.edges : ℝ) / (Fintype.card (Fin n) : ℝ) ^ r) := by
            rw [hHedges, Fintype.card_fin, mul_div_assoc']
      _ ≤ (r.factorial : ℝ) * H.lagrangian :=
            mul_le_mul_of_nonneg_left H.card_edges_div_pow_le_lagrangian hfac_pos.le
      _ = normLagrangian D := by
            rw [normLagrangian_def, lagrangian_mapEquiv, hDlag]
      _ ≤ normClassLagrangian (forbClass r 𝒜) := le_normClassLagrangian hD_free hS_pos
  exact le_antisymm hupper hlower

/-- **Pair-covering transfer lemma**: for `2 ≤ r` and any family `𝒜` of `r`-uniform hypergraphs
each having at least one edge, `turanDensity r (pairCoverExtsFamily r 𝒜)` equals
`normClassLagrangian (forbClass r 𝒜)`, and every minimum-support optimal simplex weight of a
`(pairCoverExtsFamily r 𝒜)`-free finite hypergraph induces a pair-covering subgraph in
`forbClass r 𝒜` with the same Lagrangian. -/
theorem pairCoveringTransfer (r : ℕ) (hr : 2 ≤ r)
    {𝒜 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (h𝒜ne : FamilyHasNonemptyEdges 𝒜) :
    turanDensity r (pairCoverExtsFamily r 𝒜) = normClassLagrangian (forbClass r 𝒜) ∧
      ∀ (m : ℕ) (H : UniformHypergraph r (Fin m)) (x : Fin m → ℝ),
        H.IsFree (pairCoverExtsFamily r 𝒜) →
        H.IsOptimalWeight x →
        (∀ y : Fin m → ℝ, H.IsOptimalWeight y →
          #(Finset.univ.filter (x · ≠ 0)) ≤ #(Finset.univ.filter (y · ≠ 0))) →
        let S : Finset (Fin m) := Finset.univ.filter (x · ≠ 0)
        let D : UniformHypergraph r (Fin S.card) :=
          (H.induceFinset S).mapEquiv (S.orderIsoOfFin rfl).symm.toEquiv
        ⟨S.card, D⟩ ∈ forbClass r 𝒜 ∧ CoversPairs D ∧ D.lagrangian = H.lagrangian := by
  refine ⟨turanDensity_pairCoverExtsFamily_eq r hr h𝒜ne,
    fun m H x hHfree hx hmin ↦ ?_⟩
  dsimp only
  set S : Finset (Fin m) := Finset.univ.filter (x · ≠ 0)
  let D₀ : UniformHypergraph r ↥S := H.induceFinset S
  let eS : ↥S ≃ Fin S.card := (S.orderIsoOfFin rfl).symm.toEquiv
  let D : UniformHypergraph r (Fin S.card) := D₀.mapEquiv eS
  obtain ⟨hD₀free, hD₀cov, hD₀lag⟩ := pairCoveringTransfer_minSupport hr h𝒜ne H x hHfree hx hmin
  refine ⟨mem_forbClass_iff.mpr ((isFree_congr_iso (isIso_iff.mpr ⟨D₀.isoMapEquiv eS⟩)).mp hD₀free),
    (coversPairs_congr_iso (isIso_iff.mpr ⟨D₀.isoMapEquiv eS⟩)).mp hD₀cov, ?_⟩
  simpa [D, D₀] using hD₀lag

end PairCoveringTransfer

end Hypergraph
