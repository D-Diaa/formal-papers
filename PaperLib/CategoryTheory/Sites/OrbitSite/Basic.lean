module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cofinal Open Subgroups, the Orbit Site, and Atomic Sheaf Characterization

This module develops the orbit site $(\mathcal{O}_G, J_{\mathrm{at}})$ of a topological group $G$
equipped with a cofinal system $\mathcal{H}$ of open subgroups, together with the right Ore
condition, site-equivalence continuity, and equalizer characterization of atomic sheaves:

1. **Cofinal systems of open subgroups (`CategoryTheory.IsCofinalOpenSubgroups`)**:
   A set $\mathcal{H}$ of subgroups of $G$ consists of open subgroups and refines every open
   subgroup of $G$, ensuring nonemptiness (`IsCofinalOpenSubgroups.nonempty`), downward
   directedness under finite intersections (`IsCofinalOpenSubgroups.exists_le_inf`), and refinement
   under conjugation by group elements (`IsCofinalOpenSubgroups.exists_le_map_conj_inv`).
2. **Orbit category (`CategoryTheory.OrbitObj`)**:
   Objects are pairs $\langle H, h_H \rangle$ with $H \in \mathcal{H}$ representing the discrete
   transitive left $G$-sets $G / H$, and morphisms $H \longrightarrow K$ are $G$-equivariant maps
   $(G / H) \to[G] (G / K)$. The constructor `OrbitObj.ofConj` maps $g \in N_G(H, K)$ (satisfying
   $g H g^{-1} \le K$) to $x H \mapsto x g^{-1} K$, surjects onto $H \longrightarrow K$
   (`OrbitObj.surjective_ofConj`), and satisfies `OrbitObj.ofConj_eq_iff` ($g_1 g_2^{-1} \in K$).
3. **Right Ore condition and atomic topology**:
   `OrbitObj.rightOreCondition` verifies the right Ore condition on `OrbitObj G ℋ` for any
   topological group $G$ with cofinal open subgroups $\mathcal{H}$, yielding
   `OrbitObj.atomicTopology G ℋ`, and `isContinuous_atomic_of_equivalence` shows that any
   equivalence of right Ore categories induces continuous functors for their atomic topologies.
4. **Atomic sheaf characterization**:
   For any right Ore category $\mathcal{C}$, `Presieve.isSheaf_atomic_iff` and its bundled
   counterparts (`Presheaf.isSheaf_atomic_iff_type`, `Presheaf.isSheaf_atomic_iff_addCommGrpCat`,
   `Presheaf.isSheaf_atomic_iff_ringCat`, `Presheaf.isSheaf_atomic_iff_commRingCat`) characterize
   sheaves for the atomic topology as presheaves sending every morphism $f : U \to V$ to an
   injective map whose image consists precisely of sections equalized by all parallel pairs
   $u, v : W \to U$ with $u \gg f = v \gg f$.
5. **Directed colimits over cofinal open subgroups (`CategoryTheory.OrbitColimit`)**:
   For any presheaf $P : \mathcal{O}_G^{\mathrm{op}} \to \mathbf{Type}$, `OrbitColimit P` forms
   the quotient of $\bigsqcup_{H \in \mathcal{H}} P(G/H)$ along inclusion transitions, carries a
   canonical left $G$-action via `OrbitObj.ofConj g⁻¹`, and for atomic sheaves satisfies
   $P(G/H) \simeq (\mathrm{colim}\, P)^H$ (`OrbitColimit.fixedPointsEquiv`).

## Main declarations

- `CategoryTheory.IsCofinalOpenSubgroups`, `CategoryTheory.isCofinalOpenSubgroups_iff`,
  `CategoryTheory.IsCofinalOpenSubgroups.nonempty`,
  `CategoryTheory.IsCofinalOpenSubgroups.exists_le_inf`,
  `CategoryTheory.IsCofinalOpenSubgroups.exists_le_map_conj_inv`,
  `CategoryTheory.IsCofinalOpenSubgroups.exists_le_conj_mem`,
  `CategoryTheory.instIsCofinalOpenSubgroupsOpenSubgroups`.
- `CategoryTheory.OrbitObj`, `CategoryTheory.OrbitObj.inclHom`, `CategoryTheory.OrbitObj.ofConj`,
  `CategoryTheory.OrbitObj.ofConj_eq_iff`, `CategoryTheory.OrbitObj.surjective_ofConj`,
  `CategoryTheory.OrbitObj.exists_ofConj_eq`, `CategoryTheory.OrbitObj.cosetSmulVal`.
- `CategoryTheory.OrbitObj.rightOreCondition`, `CategoryTheory.OrbitObj.atomicTopology`,
  `CategoryTheory.OrbitObj.mem_atomicTopology_iff`,
  `CategoryTheory.isContinuous_atomic_of_equivalence`.
- `CategoryTheory.Presieve.isSheaf_atomic_iff_forall_singleton`,
  `CategoryTheory.Presieve.isSheaf_atomic_iff`,
  `CategoryTheory.Presheaf.isSheaf_atomic_iff_type`,
  `CategoryTheory.Presheaf.isSheaf_atomic_iff_addCommGrpCat`,
  `CategoryTheory.Presheaf.isSheaf_atomic_iff_ringCat`,
  `CategoryTheory.Presheaf.isSheaf_atomic_iff_commRingCat`.
- `CategoryTheory.orbitColimitRel`, `CategoryTheory.orbitColimitSetoid`,
  `CategoryTheory.OrbitColimit`, `CategoryTheory.OrbitColimit.mk`,
  `CategoryTheory.OrbitColimit.lift`, `CategoryTheory.OrbitColimit.lift₂`,
  `CategoryTheory.OrbitColimit.const`, `CategoryTheory.OrbitColimit.fixedPointsEquiv`,
  `CategoryTheory.OrbitColimit.map`.
- `CategoryTheory.sheafOfModulesEquivOfAtomicEquivalence`.
-/

@[expose] public section

universe w v v₁ v₂ u u₁ u₂

namespace CategoryTheory

open Opposite Limits

/-! ### 1. Cofinal Systems of Open Subgroups -/

section CofinalOpenSubgroups

/-- A family `ℋ` of subgroups of a topological group `G` is a *cofinal system of open subgroups* if
every member of `ℋ` is open and every open subgroup of `G` contains a member of `ℋ`. -/
class IsCofinalOpenSubgroups {G : Type u} [Group G] [TopologicalSpace G]
    (ℋ : Set (Subgroup G)) : Prop where
  /-- Every subgroup in `ℋ` is open in `G`. -/
  isOpen_mem : ∀ H ∈ ℋ, IsOpen (H : Set G)
  /-- Every open subgroup of `G` contains a member of `ℋ`. -/
  exists_le_of_isOpen : ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ H ∈ ℋ, H ≤ U

/-- Unfolding characterization of `CategoryTheory.IsCofinalOpenSubgroups`. -/
@[grind =]
theorem isCofinalOpenSubgroups_iff {G : Type u} [Group G] [TopologicalSpace G]
    (ℋ : Set (Subgroup G)) :
    IsCofinalOpenSubgroups ℋ ↔
      (∀ H ∈ ℋ, IsOpen (H : Set G)) ∧
        ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ H ∈ ℋ, H ≤ U :=
  ⟨fun h ↦ ⟨h.isOpen_mem, h.exists_le_of_isOpen⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsCofinalOpenSubgroups

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Every cofinal system of open subgroups is nonempty (since `⊤` is open). -/
theorem nonempty (ℋ : Set (Subgroup G)) [hℋ : IsCofinalOpenSubgroups ℋ] : ℋ.Nonempty := by
  obtain ⟨H, hH, -⟩ := hℋ.exists_le_of_isOpen ⊤ isOpen_univ
  exact ⟨H, hH⟩

/-- Any two subgroups in a cofinal system of open subgroups admit a common lower bound in `ℋ`. -/
theorem exists_le_inf {ℋ : Set (Subgroup G)} [hℋ : IsCofinalOpenSubgroups ℋ]
    {H K : Subgroup G} (hH : H ∈ ℋ) (hK : K ∈ ℋ) :
    ∃ L ∈ ℋ, L ≤ H ⊓ K :=
  hℋ.exists_le_of_isOpen (H ⊓ K) ((hℋ.isOpen_mem H hH).inter (hℋ.isOpen_mem K hK))

/-- Conjugating an open subgroup by an element of a topological group produces an open subgroup. -/
theorem isOpen_map_conj [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) (g : G) :
    IsOpen ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  have hpre : ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (fun x : G ↦ g⁻¹ * x * g) ⁻¹' (H : Set G) := by
    ext y
    simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Set.mem_preimage]
    constructor
    · rintro ⟨h, hh, rfl⟩
      simpa [mul_assoc] using hh
    · intro hy
      refine ⟨g⁻¹ * y * g, hy, ?_⟩
      simp [mul_assoc]
  rw [hpre]
  exact hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- For `H ∈ ℋ` and `g : G` in a topological group, there exists `L ∈ ℋ` with
`L ≤ H.map (MulAut.conj g⁻¹)` (equivalently `∀ l ∈ L, g * l * g⁻¹ ∈ H`). -/
theorem exists_le_map_conj_inv [IsTopologicalGroup G] {ℋ : Set (Subgroup G)}
    [hℋ : IsCofinalOpenSubgroups ℋ] {H : Subgroup G} (hH : H ∈ ℋ) (g : G) :
    ∃ L ∈ ℋ, L ≤ H.map (MulAut.conj g⁻¹).toMonoidHom :=
  hℋ.exists_le_of_isOpen _ (isOpen_map_conj (hℋ.isOpen_mem H hH) g⁻¹)

/-- Elementwise conjugation form of `exists_le_map_conj_inv`: for `H ∈ ℋ` and `g : G`, there
exists `L ∈ ℋ` such that `g * l * g⁻¹ ∈ H` for all `l ∈ L`. -/
theorem exists_le_conj_mem [IsTopologicalGroup G] {ℋ : Set (Subgroup G)}
    [hℋ : IsCofinalOpenSubgroups ℋ] {H : Subgroup G} (hH : H ∈ ℋ) (g : G) :
    ∃ L ∈ ℋ, ∀ l ∈ L, g * l * g⁻¹ ∈ H := by
  obtain ⟨L, hL, hle⟩ := exists_le_map_conj_inv hH g
  refine ⟨L, hL, fun l hl ↦ ?_⟩
  obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp (hle hl)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at heq
  rw [← heq]
  simpa [mul_assoc] using hh

/-- For `H ∈ ℋ` and `g : G` in a topological group, there exists `L ∈ ℋ` with
`L ≤ H.map (MulAut.conj g)`. -/
theorem exists_le_map_conj [IsTopologicalGroup G] {ℋ : Set (Subgroup G)}
    [hℋ : IsCofinalOpenSubgroups ℋ] {H : Subgroup G} (hH : H ∈ ℋ) (g : G) :
    ∃ L ∈ ℋ, L ≤ H.map (MulAut.conj g).toMonoidHom := by
  simpa only [inv_inv] using exists_le_map_conj_inv hH g⁻¹

end IsCofinalOpenSubgroups

/-- The collection of all open subgroups of a topological group is cofinal. -/
instance instIsCofinalOpenSubgroupsOpenSubgroups (G : Type u) [Group G] [TopologicalSpace G] :
    IsCofinalOpenSubgroups {U : Subgroup G | IsOpen (U : Set G)} where
  isOpen_mem _ hU := hU
  exists_le_of_isOpen U hU := ⟨U, hU, le_rfl⟩

/-- On a discrete group, `Set.univ : Set (Subgroup G)` is a cofinal system of open subgroups. -/
theorem isCofinalOpenSubgroups_univ_of_discreteTopology (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    IsCofinalOpenSubgroups (Set.univ : Set (Subgroup G)) where
  isOpen_mem H _ := isOpen_discrete (H : Set G)
  exists_le_of_isOpen U _ := ⟨U, trivial, le_rfl⟩

end CofinalOpenSubgroups

/-! ### 2. The Orbit Category `OrbitObj G ℋ` -/

section OrbitCategory

/-- Objects of the orbit site of `G` with respect to a family `ℋ` of subgroups, indexing the
transitive left `G`-sets `G ⧸ H.subgroup` for `H.subgroup ∈ ℋ`. -/
structure OrbitObj (G : Type u) [Group G] (ℋ : Set (Subgroup G)) where
  /-- Underlying subgroup `H ≤ G`. -/
  subgroup : Subgroup G
  /-- Membership witness `subgroup ∈ ℋ`. -/
  mem : subgroup ∈ ℋ

namespace OrbitObj

section Basic

variable {G : Type u} [Group G] {ℋ : Set (Subgroup G)}

/-- Extensionality of objects in `CategoryTheory.OrbitObj G ℋ` by their underlying subgroups. -/
@[ext]
theorem ext {H K : OrbitObj G ℋ} (h : H.subgroup = K.subgroup) : H = K := by
  cases H; cases K; cases h; rfl

/-- Category instance on `OrbitObj G ℋ` whose morphisms `H ⟶ K` are `G`-equivariant maps
`(G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)`. -/
instance instCategory : Category.{u} (OrbitObj G ℋ) where
  Hom H K := (G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)
  id _ := MulActionHom.id G
  comp f g := g.comp f
  id_comp := MulActionHom.comp_id
  comp_id := MulActionHom.id_comp
  assoc _ _ _ := rfl

/-- `FunLike` instance viewing morphisms `H ⟶ K` in `OrbitObj G ℋ` as coset maps. -/
instance instFunLikeHom (H K : OrbitObj G ℋ) :
    FunLike (H ⟶ K) (G ⧸ H.subgroup) (G ⧸ K.subgroup) :=
  inferInstanceAs (FunLike ((G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)) _ _)

/-- `MulActionHomClass` instance witnessing `G`-equivariance of morphisms in `OrbitObj G ℋ`. -/
instance instMulActionHomClassHom (H K : OrbitObj G ℋ) :
    MulActionHomClass (H ⟶ K) G (G ⧸ H.subgroup) (G ⧸ K.subgroup) :=
  inferInstanceAs (MulActionHomClass ((G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)) _ _ _)

/-- Pointwise extensionality for morphisms in `OrbitObj G ℋ`. -/
@[ext]
theorem hom_ext {H K : OrbitObj G ℋ} {φ₁ φ₂ : H ⟶ K}
    (h : ∀ q : G ⧸ H.subgroup, φ₁ q = φ₂ q) : φ₁ = φ₂ :=
  MulActionHom.ext h

/-- The identity morphism in `OrbitObj G ℋ` fixes every coset. -/
@[simp, grind =]
theorem id_apply (H : OrbitObj G ℋ) (q : G ⧸ H.subgroup) : (𝟙 H : H ⟶ H) q = q := rfl

/-- Composition of morphisms in `OrbitObj G ℋ` evaluates sequentially. -/
@[simp, grind =]
theorem comp_apply {H K L : OrbitObj G ℋ} (φ : H ⟶ K) (ψ : K ⟶ L) (q : G ⧸ H.subgroup) :
    (φ ≫ ψ) q = ψ (φ q) := rfl

/-- Any morphism `φ : H ⟶ K` in `OrbitObj G ℋ` is uniquely determined by `φ (1 H)`. -/
theorem hom_ext_one {H K : OrbitObj G ℋ} {φ₁ φ₂ : H ⟶ K}
    (h : φ₁ ((1 : G) : G ⧸ H.subgroup) = φ₂ ((1 : G) : G ⧸ H.subgroup)) : φ₁ = φ₂ := by
  ext q
  refine QuotientGroup.induction_on q fun x ↦ ?_
  calc φ₁ (x : G ⧸ H.subgroup)
      = φ₁ (x • ((1 : G) : G ⧸ H.subgroup)) := by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    _ = x • φ₁ ((1 : G) : G ⧸ H.subgroup) := map_smul φ₁ x _
    _ = x • φ₂ ((1 : G) : G ⧸ H.subgroup) := by rw [h]
    _ = φ₂ (x • ((1 : G) : G ⧸ H.subgroup)) := (map_smul φ₂ x _).symm
    _ = φ₂ (x : G ⧸ H.subgroup) := by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- Inclusion morphism `G ⧸ H.subgroup →[G] G ⧸ K.subgroup` induced by `H.subgroup ≤ K.subgroup`.
-/
def inclHom {H K : OrbitObj G ℋ} (h : H.subgroup ≤ K.subgroup) : H ⟶ K where
  toFun q :=
    Quotient.liftOn' q (fun x : G ↦ (x : G ⧸ K.subgroup)) fun _ _ hrel ↦
      QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hrel))
  map_smul' _ q := QuotientGroup.induction_on q fun _ ↦ rfl

/-- Evaluating `inclHom h` on `x H` returns `x K`. -/
@[simp, grind =]
theorem inclHom_mk {H K : OrbitObj G ℋ} (h : H.subgroup ≤ K.subgroup) (x : G) :
    inclHom h (x : G ⧸ H.subgroup) = (x : G ⧸ K.subgroup) := rfl

/-- The inclusion morphism from `H` to itself is the identity. -/
@[simp, grind =]
theorem inclHom_refl (H : OrbitObj G ℋ) : inclHom (le_rfl : H.subgroup ≤ H.subgroup) = 𝟙 H := by
  ext q
  exact QuotientGroup.induction_on q fun _ ↦ rfl

/-- Composition of inclusion morphisms corresponds to transitivity of subgroup inclusions. -/
@[simp, grind =]
theorem inclHom_comp {H K L : OrbitObj G ℋ} (h₁ : H.subgroup ≤ K.subgroup)
    (h₂ : K.subgroup ≤ L.subgroup) :
    inclHom h₁ ≫ inclHom h₂ = inclHom (h₁.trans h₂) := by
  ext q
  exact QuotientGroup.induction_on q fun _ ↦ rfl

/-- Subconjugacy morphism `H ⟶ K` in `OrbitObj G ℋ` induced by `g : G` satisfying
`∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup`, sending `x H` to `x g⁻¹ K`. -/
def ofConj {H K : OrbitObj G ℋ} (g : G)
    (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup) : H ⟶ K where
  toFun q :=
    Quotient.liftOn' q (fun x : G ↦ ((x * g⁻¹ : G) : G ⧸ K.subgroup)) fun x₁ x₂ hrel ↦
      QuotientGroup.eq.mpr (by
        have hx := QuotientGroup.leftRel_apply.mp hrel
        have heq : (x₁ * g⁻¹)⁻¹ * (x₂ * g⁻¹) = g * (x₁⁻¹ * x₂) * g⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        rw [heq]
        exact hg _ hx)
  map_smul' a q :=
    QuotientGroup.induction_on q fun x ↦ by
      change (((a * x) * g⁻¹ : G) : G ⧸ K.subgroup) = ((a * (x * g⁻¹) : G) : G ⧸ K.subgroup)
      rw [mul_assoc]

/-- Evaluating `ofConj g hg` on `x H` returns `(x * g⁻¹) K`. -/
@[simp, grind =]
theorem ofConj_mk {H K : OrbitObj G ℋ} (g : G)
    (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup) (x : G) :
    ofConj g hg (x : G ⧸ H.subgroup) = ((x * g⁻¹ : G) : G ⧸ K.subgroup) := rfl

/-- When `g ∈ K.subgroup` and `H.subgroup ≤ K.subgroup`, `ofConj g hg` equals `inclHom`. -/
theorem ofConj_of_mem {H K : OrbitObj G ℋ} {g : G} (hgK : g ∈ K.subgroup)
    (hHK : H.subgroup ≤ K.subgroup)
    (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup := fun _ hh ↦
      K.subgroup.mul_mem (K.subgroup.mul_mem hgK (hHK hh)) (K.subgroup.inv_mem hgK)) :
    ofConj g hg = inclHom hHK := by
  ext q
  refine QuotientGroup.induction_on q fun x ↦ ?_
  simp only [ofConj_mk, inclHom_mk]
  exact QuotientGroup.mk_mul_of_mem x (K.subgroup.inv_mem hgK)

/-- `ofConj 1` equals `inclHom`. -/
@[simp, grind =]
theorem ofConj_one_eq_inclHom {H K : OrbitObj G ℋ} (hHK : H.subgroup ≤ K.subgroup)
    (hg : ∀ h ∈ H.subgroup, (1 : G) * h * (1 : G)⁻¹ ∈ K.subgroup) :
    ofConj (1 : G) hg = inclHom hHK :=
  ofConj_of_mem K.subgroup.one_mem hHK hg

/-- `ofConj 1` on the same object is the identity morphism. -/
@[grind =]
theorem ofConj_one_id (H : OrbitObj G ℋ)
    (hg : ∀ h ∈ H.subgroup, (1 : G) * h * (1 : G)⁻¹ ∈ H.subgroup) :
    ofConj (1 : G) hg = 𝟙 H := by
  rw [ofConj_one_eq_inclHom le_rfl hg, inclHom_refl]

/-- Composition of `ofConj` morphisms corresponds to reversing group multiplication. -/
theorem ofConj_comp {H K L : OrbitObj G ℋ} (g₁ g₂ : G)
    (hg₁ : ∀ h ∈ H.subgroup, g₁ * h * g₁⁻¹ ∈ K.subgroup)
    (hg₂ : ∀ k ∈ K.subgroup, g₂ * k * g₂⁻¹ ∈ L.subgroup) :
    ofConj g₁ hg₁ ≫ ofConj g₂ hg₂ =
      ofConj (g₂ * g₁) (fun h hh ↦ by
        have hcomp : (g₂ * g₁) * h * (g₂ * g₁)⁻¹ = g₂ * (g₁ * h * g₁⁻¹) * g₂⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        rw [hcomp]
        exact hg₂ _ (hg₁ h hh)) := by
  ext q
  refine QuotientGroup.induction_on q fun x ↦ ?_
  simp only [comp_apply, ofConj_mk, mul_inv_rev, mul_assoc]

/-- Precomposing `ofConj g hg` with `inclHom` yields `ofConj g`. -/
theorem inclHom_comp_ofConj {L H K : OrbitObj G ℋ} (hLH : L.subgroup ≤ H.subgroup) (g : G)
    (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup) :
    inclHom hLH ≫ ofConj g hg = ofConj g (fun l hl ↦ hg l (hLH hl)) := by
  apply hom_ext_one
  simp

/-- Postcomposing `ofConj g hg` with `inclHom` yields `ofConj g`. -/
theorem ofConj_comp_inclHom {H K L : OrbitObj G ℋ} (g : G)
    (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup) (hKL : K.subgroup ≤ L.subgroup) :
    ofConj g hg ≫ inclHom hKL = ofConj g (fun h hh ↦ hKL (hg h hh)) := by
  apply hom_ext_one
  simp

/-- Equality criterion for `OrbitObj.ofConj`: `ofConj g₁ hg₁ = ofConj g₂ hg₂` if and only if
`g₁ * g₂⁻¹ ∈ K.subgroup`. -/
theorem ofConj_eq_iff {H K : OrbitObj G ℋ} (g₁ g₂ : G)
    (hg₁ : ∀ h ∈ H.subgroup, g₁ * h * g₁⁻¹ ∈ K.subgroup)
    (hg₂ : ∀ h ∈ H.subgroup, g₂ * h * g₂⁻¹ ∈ K.subgroup) :
    ofConj g₁ hg₁ = ofConj g₂ hg₂ ↔ g₁ * g₂⁻¹ ∈ K.subgroup := by
  constructor
  · intro heq
    have h1 := DFunLike.congr_fun heq ((1 : G) : G ⧸ H.subgroup)
    simp only [ofConj_mk, one_mul] at h1
    have hmem := QuotientGroup.eq.mp h1
    simpa only [inv_inv] using hmem
  · intro hmem
    apply hom_ext_one
    simp only [ofConj_mk, one_mul]
    exact QuotientGroup.eq.mpr (by simpa only [inv_inv] using hmem)

/-- Right-coset formulation of `OrbitObj.ofConj_eq_iff`: `ofConj g₁ hg₁ = ofConj g₂ hg₂` if and
only if `g₁` and `g₂` lie in the same right coset of `K.subgroup`. -/
theorem ofConj_eq_iff_rightRel {H K : OrbitObj G ℋ} (g₁ g₂ : G)
    (hg₁ : ∀ h ∈ H.subgroup, g₁ * h * g₁⁻¹ ∈ K.subgroup)
    (hg₂ : ∀ h ∈ H.subgroup, g₂ * h * g₂⁻¹ ∈ K.subgroup) :
    ofConj g₁ hg₁ = ofConj g₂ hg₂ ↔ QuotientGroup.rightRel K.subgroup g₁ g₂ := by
  rw [ofConj_eq_iff, QuotientGroup.rightRel_apply]
  exact ⟨fun h ↦ by simpa using K.subgroup.inv_mem h,
    fun h ↦ by simpa using K.subgroup.inv_mem h⟩

/-- Right-coset equality formulation of `OrbitObj.ofConj_eq_iff`:
`ofConj g₁ hg₁ = ofConj g₂ hg₂` if and only if `(· * g₁) '' K = (· * g₂) '' K`. -/
theorem ofConj_eq_iff_rightCoset {H K : OrbitObj G ℋ} (g₁ g₂ : G)
    (hg₁ : ∀ h ∈ H.subgroup, g₁ * h * g₁⁻¹ ∈ K.subgroup)
    (hg₂ : ∀ h ∈ H.subgroup, g₂ * h * g₂⁻¹ ∈ K.subgroup) :
    ofConj g₁ hg₁ = ofConj g₂ hg₂ ↔
      (fun k ↦ k * g₁) '' (K.subgroup : Set G) =
        (fun k ↦ k * g₂) '' (K.subgroup : Set G) := by
  rw [ofConj_eq_iff]
  constructor
  · intro hmem
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨k * (g₁ * g₂⁻¹), K.subgroup.mul_mem hk hmem, ?_⟩,
      fun ⟨k, hk, hkx⟩ ↦ ⟨k * (g₂ * g₁⁻¹), K.subgroup.mul_mem hk ?_, ?_⟩⟩
    · calc k * (g₁ * g₂⁻¹) * g₂ = k * g₁ := by simp [mul_assoc]
        _ = x := hkx
    · simpa using K.subgroup.inv_mem hmem
    · calc k * (g₂ * g₁⁻¹) * g₁ = k * g₂ := by simp [mul_assoc]
        _ = x := hkx
  · intro heq
    have hx : g₁ ∈ (fun k ↦ k * g₂) '' (K.subgroup : Set G) := by
      rw [← heq]
      exact ⟨1, K.subgroup.one_mem, one_mul g₁⟩
    rcases hx with ⟨k, hk, hkg⟩
    have hkeq : g₁ * g₂⁻¹ = k := by rw [← hkg, mul_assoc, mul_inv_cancel, mul_one]
    rwa [hkeq]

/-- Every morphism `φ : H ⟶ K` in `OrbitObj G ℋ` is induced by some `g : G` satisfying
`∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup`. -/
theorem exists_ofConj_eq {H K : OrbitObj G ℋ} (φ : H ⟶ K) :
    ∃ (g : G) (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup), φ = ofConj g hg := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H.subgroup))
  refine ⟨a⁻¹, fun h hh ↦ ?_, ?_⟩
  · have hfix : (h : G) • ((1 : G) : G ⧸ H.subgroup) = ((1 : G) : G ⧸ H.subgroup) := by
      rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
      exact hh
    have hphi : ((h * a : G) : G ⧸ K.subgroup) = (a : G ⧸ K.subgroup) := by
      calc ((h * a : G) : G ⧸ K.subgroup)
          = h • (a : G ⧸ K.subgroup) := rfl
        _ = h • φ ((1 : G) : G ⧸ H.subgroup) := by rw [ha]
        _ = φ (h • ((1 : G) : G ⧸ H.subgroup)) := (map_smul φ h _).symm
        _ = φ ((1 : G) : G ⧸ H.subgroup) := by rw [hfix]
        _ = (a : G ⧸ K.subgroup) := ha.symm
    have hmem : (a⁻¹ * (h * a)) ∈ K.subgroup := QuotientGroup.eq.mp hphi.symm
    simpa [mul_assoc] using hmem
  · apply hom_ext_one
    simp [← ha]

/-- Surjectivity of `N_G(H, K) → (H ⟶ K)` sending `g` to `OrbitObj.ofConj g`. -/
theorem surjective_ofConj (H K : OrbitObj G ℋ) :
    Function.Surjective
      (fun p : {g : G // ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup} ↦ ofConj p.1 p.2) := by
  intro φ
  obtain ⟨g, hg, rfl⟩ := exists_ofConj_eq φ
  exact ⟨⟨g, hg⟩, rfl⟩

/-- Well-defined scalar action of a left coset `q : G ⧸ K` on an element `x` fixed by `K`. -/
def cosetSmulVal {X : Type*} [MulAction G X] {K : Subgroup G} (q : G ⧸ K)
    (x : MulAction.fixedPoints K X) : X :=
  Quotient.liftOn' q (fun a : G ↦ a • x.1) fun a₁ a₂ hrel ↦ by
    have hfix : (a₁⁻¹ * a₂) • x.1 = x.1 := x.2 ⟨a₁⁻¹ * a₂, QuotientGroup.leftRel_apply.mp hrel⟩
    calc a₁ • x.1
        = a₁ • ((a₁⁻¹ * a₂) • x.1) := by rw [hfix]
      _ = (a₁ * (a₁⁻¹ * a₂)) • x.1 := (mul_smul a₁ _ _).symm
      _ = a₂ • x.1 := by rw [mul_inv_cancel_left]

/-- Acting by the coset `a K` on `x ∈ X^K` evaluates to `a • x.1`. -/
@[simp, grind =]
theorem cosetSmulVal_mk {X : Type*} [MulAction G X] {K : Subgroup G} (a : G)
    (x : MulAction.fixedPoints K X) :
    cosetSmulVal (a : G ⧸ K) x = a • x.1 := rfl

/-- Evaluating `cosetSmulVal` at `φ (1 H)` for a morphism `φ : H ⟶ K` produces an element fixed
by `H.subgroup`. -/
theorem cosetSmulVal_apply_one_mem_fixedPoints {X : Type*} [MulAction G X] {H K : OrbitObj G ℋ}
    (φ : H ⟶ K) (x : MulAction.fixedPoints K.subgroup X) :
    cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) x ∈ MulAction.fixedPoints H.subgroup X := by
  obtain ⟨g, hg, rfl⟩ := exists_ofConj_eq φ
  simp only [ofConj_mk, one_mul, cosetSmulVal_mk]
  intro ⟨h, hh⟩
  have hmem : g * h * g⁻¹ ∈ K.subgroup := hg h hh
  have hfix : (g * h * g⁻¹) • x.1 = x.1 := x.2 ⟨g * h * g⁻¹, hmem⟩
  calc (h : G) • (g⁻¹ • x.1)
      = (h * g⁻¹) • x.1 := (mul_smul h g⁻¹ x.1).symm
    _ = (g⁻¹ * (g * h * g⁻¹)) • x.1 := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    _ = g⁻¹ • ((g * h * g⁻¹) • x.1) := mul_smul g⁻¹ _ _
    _ = g⁻¹ • x.1 := by rw [hfix]

/-- Evaluating `cosetSmulVal` along `inclHom h` is the identity on underlying elements. -/
@[grind =]
theorem cosetSmulVal_inclHom_apply_one {X : Type*} [MulAction G X] {H K : OrbitObj G ℋ}
    (h : H.subgroup ≤ K.subgroup) (x : MulAction.fixedPoints K.subgroup X) :
    cosetSmulVal (inclHom h ((1 : G) : G ⧸ H.subgroup)) x = x.1 :=
  one_smul G x.1

/-- Evaluating `cosetSmulVal` along `ofConj g hg` sends `x` to `g⁻¹ • x.1`. -/
@[grind =]
theorem cosetSmulVal_ofConj_apply_one {X : Type*} [MulAction G X] {H K : OrbitObj G ℋ}
    (g : G) (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup)
    (x : MulAction.fixedPoints K.subgroup X) :
    cosetSmulVal (ofConj g hg ((1 : G) : G ⧸ H.subgroup)) x = g⁻¹ • x.1 := by
  simp

/-- Functoriality of `cosetSmulVal` under composition of morphisms in `OrbitObj G ℋ`. -/
theorem cosetSmulVal_comp {X : Type*} [MulAction G X] {H K L : OrbitObj G ℋ}
    (φ : H ⟶ K) (ψ : K ⟶ L) (x : MulAction.fixedPoints L.subgroup X) :
    cosetSmulVal ((φ ≫ ψ) ((1 : G) : G ⧸ H.subgroup)) x =
      cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup))
        ⟨cosetSmulVal (ψ ((1 : G) : G ⧸ K.subgroup)) x,
          cosetSmulVal_apply_one_mem_fixedPoints ψ x⟩ := by
  obtain ⟨g₁, hg₁, rfl⟩ := exists_ofConj_eq φ
  obtain ⟨g₂, hg₂, rfl⟩ := exists_ofConj_eq ψ
  rw [ofConj_comp]
  simp [mul_inv_rev, mul_smul]

end Basic

section CofinalHelpers

variable {G : Type u} [Group G] [TopologicalSpace G] {ℋ : Set (Subgroup G)}
  [hℋ : IsCofinalOpenSubgroups ℋ]

/-- When `ℋ` is cofinal, `OrbitObj G ℋ` is nonempty. -/
instance instNonempty : Nonempty (OrbitObj G ℋ) :=
  let ⟨H, hH⟩ := IsCofinalOpenSubgroups.nonempty ℋ
  ⟨⟨H, hH⟩⟩

/-- Any open subgroup of `G` contains the subgroup of some object in `OrbitObj G ℋ`. -/
theorem exists_le_of_isOpen (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    ∃ H : OrbitObj G ℋ, H.subgroup ≤ U := by
  obtain ⟨H, hH, hle⟩ := hℋ.exists_le_of_isOpen U hU
  exact ⟨⟨H, hH⟩, hle⟩

/-- Any two objects `H, K : OrbitObj G ℋ` admit a common subobject `L` with
`L.subgroup ≤ H.subgroup ⊓ K.subgroup`. -/
theorem exists_le_inf (H K : OrbitObj G ℋ) :
    ∃ L : OrbitObj G ℋ, L.subgroup ≤ H.subgroup ⊓ K.subgroup := by
  obtain ⟨L, hL, hle⟩ := IsCofinalOpenSubgroups.exists_le_inf H.mem K.mem
  exact ⟨⟨L, hL⟩, hle⟩

/-- In a topological group with cofinal open subgroups `ℋ`, any `H : OrbitObj G ℋ` and `g : G`
admit `L : OrbitObj G ℋ` with `∀ l ∈ L.subgroup, g⁻¹ * l * g ∈ H.subgroup`. -/
theorem exists_le_conj_inv_mem [IsTopologicalGroup G] (H : OrbitObj G ℋ) (g : G) :
    ∃ L : OrbitObj G ℋ, ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup := by
  obtain ⟨L, hL, hmem⟩ := IsCofinalOpenSubgroups.exists_le_conj_mem H.mem g⁻¹
  exact ⟨⟨L, hL⟩, hmem⟩

end CofinalHelpers

end OrbitObj

end OrbitCategory

end CategoryTheory

/-! ### 3. Right Ore Condition, Atomic Topology, and Site Equivalence Continuity -/

namespace CategoryTheory

namespace OrbitObj

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ℋ : Set (Subgroup G)) [hℋ : IsCofinalOpenSubgroups ℋ]

/-- Every cospan `H₁ ⟶ K ⟵ H₂` in `OrbitObj G ℋ` can be completed to a commutative square. -/
theorem rightOreCondition : GrothendieckTopology.RightOreCondition (OrbitObj G ℋ) := by
  intro K H₁ H₂ f₁ f₂
  obtain ⟨g₁, hg₁, rfl⟩ := exists_ofConj_eq f₁
  obtain ⟨g₂, hg₂, rfl⟩ := exists_ofConj_eq f₂
  have h1open : IsOpen ((H₁.subgroup.map (MulAut.conj g₁).toMonoidHom : Subgroup G) : Set G) :=
    IsCofinalOpenSubgroups.isOpen_map_conj (hℋ.isOpen_mem H₁.subgroup H₁.mem) g₁
  have h2open : IsOpen ((H₂.subgroup.map (MulAut.conj g₂).toMonoidHom : Subgroup G) : Set G) :=
    IsCofinalOpenSubgroups.isOpen_map_conj (hℋ.isOpen_mem H₂.subgroup H₂.mem) g₂
  obtain ⟨L, hL, hle⟩ := hℋ.exists_le_of_isOpen
    ((H₁.subgroup.map (MulAut.conj g₁).toMonoidHom) ⊓
      (H₂.subgroup.map (MulAut.conj g₂).toMonoidHom))
    (h1open.inter h2open)
  have hL₁ : ∀ l ∈ L, g₁⁻¹ * l * (g₁⁻¹)⁻¹ ∈ H₁.subgroup := by
    intro l hl
    obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp (hle hl).1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at heq
    rw [← heq]
    simpa [mul_assoc] using hh
  have hL₂ : ∀ l ∈ L, g₂⁻¹ * l * (g₂⁻¹)⁻¹ ∈ H₂.subgroup := by
    intro l hl
    obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp (hle hl).2
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at heq
    rw [← heq]
    simpa [mul_assoc] using hh
  refine ⟨⟨L, hL⟩, ofConj g₁⁻¹ hL₁, ofConj g₂⁻¹ hL₂, ?_⟩
  rw [ofConj_comp, ofConj_comp, ofConj_eq_iff]
  simp

/-- The atomic Grothendieck topology $J_{\mathrm{at}}$ on the orbit category `OrbitObj G ℋ`. -/
def atomicTopology : GrothendieckTopology (OrbitObj G ℋ) :=
  GrothendieckTopology.atomic (rightOreCondition G ℋ)

/-- Definitional unfolding of `OrbitObj.atomicTopology`. -/
theorem atomicTopology_def :
    atomicTopology G ℋ = GrothendieckTopology.atomic (rightOreCondition G ℋ) := rfl

/-- A sieve `S` on `H : OrbitObj G ℋ` is covering for `atomicTopology G ℋ` iff it is nonempty. -/
@[simp, grind =]
theorem mem_atomicTopology_iff {H : OrbitObj G ℋ} {S : Sieve H} :
    S ∈ atomicTopology G ℋ H ↔ ∃ (K : OrbitObj G ℋ) (f : K ⟶ H), S f :=
  Iff.rfl

end OrbitObj

/-- Any equivalence `e : C ≌ D` between right Ore categories makes `e.functor` continuous for
their atomic Grothendieck topologies. -/
theorem isContinuous_atomic_of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (hC : GrothendieckTopology.RightOreCondition C)
    (hD : GrothendieckTopology.RightOreCondition D) (e : C ≌ D) :
    Functor.IsContinuous e.functor
      (GrothendieckTopology.atomic hC) (GrothendieckTopology.atomic hD) := by
  have hcompat : CompatiblePreserving.{max u₁ v₁ u₂ v₂}
      (GrothendieckTopology.atomic hD) e.functor :=
    compatiblePreservingOfDownwardsClosed (GrothendieckTopology.atomic hD) e.functor
      fun {c d} _ ↦ ⟨e.inverse.obj d, e.counitIso.app d⟩
  have hcov : CoverPreserving (GrothendieckTopology.atomic hC)
      (GrothendieckTopology.atomic hD) e.functor :=
    ⟨fun {U S} ⟨V, f, hf⟩ ↦ ⟨e.functor.obj V, e.functor.map f,
      Sieve.image_mem_functorPushforward e.functor S hf⟩⟩
  exact Functor.isContinuous_of_coverPreserving hcompat hcov

/-- Any equivalence `e : C ≌ D` between right Ore categories makes `e.inverse` continuous for
their atomic Grothendieck topologies. -/
theorem isContinuous_symm_atomic_of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (hC : GrothendieckTopology.RightOreCondition C)
    (hD : GrothendieckTopology.RightOreCondition D) (e : C ≌ D) :
    Functor.IsContinuous e.inverse
      (GrothendieckTopology.atomic hD) (GrothendieckTopology.atomic hC) :=
  isContinuous_atomic_of_equivalence hD hC e.symm

end CategoryTheory

/-! ### 4. Equalizer Characterization of Atomic Sheaves -/

namespace CategoryTheory

open Opposite

section AtomicSheaves

/-- A presheaf of types on a right Ore category is a sheaf for the atomic topology if and only if
it is a sheaf for every singleton presieve `{f}`. -/
theorem Presieve.isSheaf_atomic_iff_forall_singleton {C : Type u₁} [Category.{v₁} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V), Presieve.IsSheafFor P (Presieve.singleton f) := by
  refine ⟨fun hP U V f ↦ ?_, fun hP V S hS ↦ ?_⟩
  · exact hP.isSheafFor (Presieve.singleton f) ⟨U, f, Sieve.le_generate _ U f ⟨⟩⟩
  · obtain ⟨U, f, hf⟩ := hS
    refine (hP f).of_singleton hf fun {Y} g hg ↦ ?_
    obtain ⟨Z, a, b, hcomm⟩ := hro g f
    exact ⟨Z, a, b, hcomm, (hP a).isSeparatedFor⟩

/-- Equalizer characterization of `Type`-valued atomic sheaves: a presheaf `P : Cᵒᵖ ⥤ Type w` on a
right Ore category is a sheaf for `atomic hro` if and only if for every morphism `f : U ⟶ V`,
`P.map f.op` is injective and its image consists of elements `y : P.obj (op U)` satisfying
`P.map u.op y = P.map v.op y` for all `u, v : W ⟶ U` with `u ≫ f = v ≫ f`. -/
theorem Presieve.isSheaf_atomic_iff {C : Type u₁} [Category.{v₁} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : P.obj (op U),
            (∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) →
              y ∈ Set.range (P.map f.op) := by
  rw [Presieve.isSheaf_atomic_iff_forall_singleton hro P]
  refine forall₃_congr fun U V f ↦ ?_
  constructor
  · intro hf
    refine ⟨Presieve.isSeparatedFor_singleton.mp hf.isSeparatedFor, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, -⟩ := (Presieve.isSheafFor_singleton.mp hf) y (fun {W} u v huv ↦ hy u v huv)
    exact ⟨x, hx⟩
  · rintro ⟨hinj, hrange⟩
    rw [Presieve.isSheafFor_singleton]
    intro y hy
    obtain ⟨x, hx⟩ := hrange y fun {W} u v huv ↦ hy u v huv
    exact ⟨x, hx, fun x' hx' ↦ hinj (hx'.trans hx.symm)⟩

/-- Range-iff variant of `Presieve.isSheaf_atomic_iff` for `P : Cᵒᵖ ⥤ Type w`. -/
theorem Presieve.isSheaf_atomic_iff_range {C : Type u₁} [Category.{v₁} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : P.obj (op U),
            y ∈ Set.range (P.map f.op) ↔
              ∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y := by
  rw [Presieve.isSheaf_atomic_iff hro P]
  refine forall₃_congr fun U V f ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun y ↦ ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  rintro ⟨x, rfl⟩ W u v huv
  simp only [← comp_apply, ← Functor.map_comp, ← op_comp, huv]

/-- Bundled `Presheaf.IsSheaf` equalizer characterization for `Type w`-valued presheaves. -/
theorem Presheaf.isSheaf_atomic_iff_type {C : Type u₁} [Category.{v₁} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : P.obj (op U),
            (∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) →
              y ∈ Set.range (P.map f.op) := by
  rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_atomic_iff]

/-- Generic equalizer characterization of atomic sheaves valued in a concrete category whose
forgetful functor preserves limits and reflects isomorphisms. -/
theorem Presheaf.isSheaf_atomic_iff_of_forget {C : Type u} [Category.{u} C]
    (hro : GrothendieckTopology.RightOreCondition C)
    {A : Type u₂} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    [Limits.HasLimits A] [Limits.PreservesLimits (forget A)]
    [(forget A).ReflectsIsomorphisms] (P : Cᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : ToType (P.obj (op U)),
            (∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) →
              y ∈ Set.range (P.map f.op) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (GrothendieckTopology.atomic hro) P (forget A),
    Presheaf.isSheaf_atomic_iff_type]
  rfl

/-- Equalizer characterization of `AddCommGrpCat`-valued sheaves for the atomic topology. -/
theorem Presheaf.isSheaf_atomic_iff_addCommGrpCat {C : Type u} [Category.{u} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : P.obj (op U),
            (∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) →
              y ∈ Set.range (P.map f.op) :=
  Presheaf.isSheaf_atomic_iff_of_forget hro P

/-- Equalizer characterization of `RingCat`-valued sheaves for the atomic topology. -/
theorem Presheaf.isSheaf_atomic_iff_ringCat {C : Type u} [Category.{u} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ RingCat.{u}) :
    Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : P.obj (op U),
            (∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) →
              y ∈ Set.range (P.map f.op) :=
  Presheaf.isSheaf_atomic_iff_of_forget hro P

/-- Equalizer characterization of `CommRingCat`-valued sheaves for the atomic topology. -/
theorem Presheaf.isSheaf_atomic_iff_commRingCat {C : Type u} [Category.{u} C]
    (hro : GrothendieckTopology.RightOreCondition C) (P : Cᵒᵖ ⥤ CommRingCat.{u}) :
    Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P ↔
      ∀ ⦃U V : C⦄ (f : U ⟶ V),
        Function.Injective (P.map f.op) ∧
          ∀ y : P.obj (op U),
            (∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) →
              y ∈ Set.range (P.map f.op) :=
  Presheaf.isSheaf_atomic_iff_of_forget hro P

/-- Every morphism `f : U ⟶ V` maps to an injective function under a `Type`-valued atomic sheaf. -/
theorem Presheaf.IsSheaf.map_injective_of_atomic {C : Type u₁} [Category.{v₁} C]
    {hro : GrothendieckTopology.RightOreCondition C} {P : Cᵒᵖ ⥤ Type w}
    (hP : Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P) {U V : C} (f : U ⟶ V) :
    Function.Injective (P.map f.op) :=
  ((Presheaf.isSheaf_atomic_iff_type hro P).mp hP f).1

/-- Descent criterion for sections of a `Type`-valued atomic sheaf along any morphism `f : U ⟶ V`.
-/
theorem Presheaf.IsSheaf.exists_map_eq_of_atomic {C : Type u₁} [Category.{v₁} C]
    {hro : GrothendieckTopology.RightOreCondition C} {P : Cᵒᵖ ⥤ Type w}
    (hP : Presheaf.IsSheaf (GrothendieckTopology.atomic hro) P) {U V : C} (f : U ⟶ V)
    {y : P.obj (op U)}
    (hy : ∀ ⦃W : C⦄ (u v : W ⟶ U), u ≫ f = v ≫ f → P.map u.op y = P.map v.op y) :
    ∃ x : P.obj (op V), P.map f.op x = y :=
  ((Presheaf.isSheaf_atomic_iff_type hro P).mp hP f).2 y hy

end AtomicSheaves

/-! ### 5. Directed Colimits of Presheaves over Cofinal Open Subgroups -/

section OrbitColimitRel

variable {G : Type u} [Group G] {ℋ : Set (Subgroup G)}

/-- Transition equivalence relation on `Σ H : OrbitObj G ℋ, P.obj (op H)` identifying sections
that become equal after restricting to a common smaller subgroup `L ∈ ℋ`. -/
def orbitColimitRel (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w)
    (p₁ p₂ : Σ H : OrbitObj G ℋ, P.obj (op H)) : Prop :=
  ∃ (L : OrbitObj G ℋ) (h₁ : L.subgroup ≤ p₁.1.subgroup) (h₂ : L.subgroup ≤ p₂.1.subgroup),
    P.map (OrbitObj.inclHom h₁).op p₁.2 = P.map (OrbitObj.inclHom h₂).op p₂.2

/-- Unfolding characterization of `CategoryTheory.orbitColimitRel`. -/
theorem orbitColimitRel_def (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w)
    (p₁ p₂ : Σ H : OrbitObj G ℋ, P.obj (op H)) :
    orbitColimitRel P p₁ p₂ ↔
      ∃ (L : OrbitObj G ℋ) (h₁ : L.subgroup ≤ p₁.1.subgroup) (h₂ : L.subgroup ≤ p₂.1.subgroup),
        P.map (OrbitObj.inclHom h₁).op p₁.2 = P.map (OrbitObj.inclHom h₂).op p₂.2 :=
  Iff.rfl

end OrbitColimitRel

section OrbitColimit

variable {G : Type u} [Group G] [TopologicalSpace G] {ℋ : Set (Subgroup G)}
  [IsCofinalOpenSubgroups ℋ]

/-- Setoid defining the directed colimit of `P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w` over `ℋ`. -/
def orbitColimitSetoid (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) :
    Setoid (Σ H : OrbitObj G ℋ, P.obj (op H)) where
  r := orbitColimitRel P
  iseqv :=
    { refl := fun p ↦ ⟨p.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨L, h₁, h₂, heq⟩ ↦ ⟨L, h₂, h₁, heq.symm⟩
      trans := by
        rintro ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ⟨H₃, x₃⟩ ⟨L₁, h₁₁, h₁₂, heq₁⟩ ⟨L₂, h₂₂, h₂₃, heq₂⟩
        obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf L₁ L₂
        have k₁ : L.subgroup ≤ L₁.subgroup := hL.trans inf_le_left
        have k₂ : L.subgroup ≤ L₂.subgroup := hL.trans inf_le_right
        refine ⟨L, k₁.trans h₁₁, k₂.trans h₂₃, ?_⟩
        have hcomp₁ := congrArg (P.map (OrbitObj.inclHom k₁).op) heq₁
        have hcomp₂ := congrArg (P.map (OrbitObj.inclHom k₂).op) heq₂
        simp only [← Functor.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp] at hcomp₁ hcomp₂
        exact hcomp₁.trans hcomp₂ }

/-- Directed colimit $\varinjlim_{H \in \mathcal{H}} P(G/H)$ of a presheaf `P` over the poset of
cofinal open subgroups `ℋ`. -/
def OrbitColimit (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) : Type (max u w) :=
  _root_.Quotient (orbitColimitSetoid P)

namespace OrbitColimit

/-- Canonical insertion `P(G/H) → OrbitColimit P` for `H : OrbitObj G ℋ`. -/
def mk (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (H : OrbitObj G ℋ) (x : P.obj (op H)) :
    OrbitColimit P :=
  _root_.Quotient.mk (orbitColimitSetoid P) ⟨H, x⟩

/-- Induction principle on `OrbitColimit P` reducing to representatives `mk P H x`. -/
theorem induction_on {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} {motive : OrbitColimit P → Prop}
    (a : OrbitColimit P) (h : ∀ (H : OrbitObj G ℋ) (x : P.obj (op H)), motive (mk P H x)) :
    motive a :=
  _root_.Quotient.inductionOn a fun p ↦ h p.1 p.2

/-- Equality criterion in `OrbitColimit P`. -/
theorem mk_eq_mk_iff (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) {H₁ H₂ : OrbitObj G ℋ}
    {x₁ : P.obj (op H₁)} {x₂ : P.obj (op H₂)} :
    mk P H₁ x₁ = mk P H₂ x₂ ↔
      ∃ (L : OrbitObj G ℋ) (h₁ : L.subgroup ≤ H₁.subgroup) (h₂ : L.subgroup ≤ H₂.subgroup),
        P.map (OrbitObj.inclHom h₁).op x₁ = P.map (OrbitObj.inclHom h₂).op x₂ :=
  _root_.Quotient.eq (r := orbitColimitSetoid P)

/-- Restricting a section along `inclHom` represents the same element in `OrbitColimit P`. -/
@[simp]
theorem mk_inclHom (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) {L H : OrbitObj G ℋ}
    (h : L.subgroup ≤ H.subgroup) (x : P.obj (op H)) :
    mk P L (P.map (OrbitObj.inclHom h).op x) = mk P H x :=
  (mk_eq_mk_iff P).mpr ⟨L, le_rfl, h, by simp⟩

/-- Any two elements of `OrbitColimit P` admit representatives at a common subgroup `L ∈ ℋ`. -/
theorem exists_rep_pair (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (a b : OrbitColimit P) :
    ∃ (L : OrbitObj G ℋ) (x y : P.obj (op L)), a = mk P L x ∧ b = mk P L y := by
  induction a using induction_on with
  | h H₁ x₁ =>
    induction b using induction_on with
    | h H₂ x₂ =>
      obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf H₁ H₂
      refine ⟨L, P.map (OrbitObj.inclHom (hL.trans inf_le_left)).op x₁,
        P.map (OrbitObj.inclHom (hL.trans inf_le_right)).op x₂, ?_, ?_⟩
      · exact (mk_inclHom P _ x₁).symm
      · exact (mk_inclHom P _ x₂).symm

/-- Any three elements of `OrbitColimit P` admit representatives at a common subgroup `L ∈ ℋ`. -/
theorem exists_rep_triple (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (a b c : OrbitColimit P) :
    ∃ (L : OrbitObj G ℋ) (x y z : P.obj (op L)),
      a = mk P L x ∧ b = mk P L y ∧ c = mk P L z := by
  obtain ⟨L₁, x₁, y₁, rfl, rfl⟩ := exists_rep_pair P a b
  induction c using induction_on with
  | h H₃ x₃ =>
    obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf L₁ H₃
    have k₁ : L.subgroup ≤ L₁.subgroup := hL.trans inf_le_left
    have k₃ : L.subgroup ≤ H₃.subgroup := hL.trans inf_le_right
    refine ⟨L, P.map (OrbitObj.inclHom k₁).op x₁, P.map (OrbitObj.inclHom k₁).op y₁,
      P.map (OrbitObj.inclHom k₃).op x₃, ?_, ?_, ?_⟩
    · exact (mk_inclHom P k₁ x₁).symm
    · exact (mk_inclHom P k₁ y₁).symm
    · exact (mk_inclHom P k₃ x₃).symm

/-- Universal cocone map out of `OrbitColimit P`. -/
def lift {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} {β : Type*}
    (f : ∀ H : OrbitObj G ℋ, P.obj (op H) → β)
    (hf : ∀ {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (x : P.obj (op H)),
      f L (P.map (OrbitObj.inclHom h).op x) = f H x) :
    OrbitColimit P → β :=
  _root_.Quotient.lift (fun p ↦ f p.1 p.2) fun ⟨H₁, x₁⟩ ⟨H₂, x₂⟩ ⟨L, h₁, h₂, heq⟩ ↦ by
    calc f H₁ x₁ = f L (P.map (OrbitObj.inclHom h₁).op x₁) := (hf h₁ x₁).symm
      _ = f L (P.map (OrbitObj.inclHom h₂).op x₂) := by rw [heq]
      _ = f H₂ x₂ := hf h₂ x₂

/-- Evaluating `OrbitColimit.lift` on a representative `mk P H x` yields `f H x`. -/
@[simp]
theorem lift_mk {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} {β : Type*}
    (f : ∀ H : OrbitObj G ℋ, P.obj (op H) → β)
    (hf : ∀ {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (x : P.obj (op H)),
      f L (P.map (OrbitObj.inclHom h).op x) = f H x)
    (H : OrbitObj G ℋ) (x : P.obj (op H)) :
    lift f hf (mk P H x) = f H x := rfl

/-- Constant element in `OrbitColimit P` determined by a family `(c H)`. -/
noncomputable def const {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} (c : ∀ H : OrbitObj G ℋ, P.obj (op H)) :
    OrbitColimit P :=
  mk P (Classical.arbitrary (OrbitObj G ℋ)) (c _)

/-- Compatibility characterization for `OrbitColimit.const`. -/
theorem const_eq_mk {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} (c : ∀ H : OrbitObj G ℋ, P.obj (op H))
    (hc : ∀ {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup),
      P.map (OrbitObj.inclHom h).op (c H) = c L)
    (H : OrbitObj G ℋ) :
    const c = mk P H (c H) := by
  dsimp [const]
  obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf (Classical.arbitrary (OrbitObj G ℋ)) H
  refine (mk_eq_mk_iff P).mpr ⟨L, hL.trans inf_le_left, hL.trans inf_le_right, ?_⟩
  rw [hc, hc]

/-- Levelwise binary operation lifted to `OrbitColimit P → OrbitColimit P → OrbitColimit P`. -/
noncomputable def lift₂ {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (f : ∀ H : OrbitObj G ℋ, P.obj (op H) → P.obj (op H) → P.obj (op H))
    (a b : OrbitColimit P) : OrbitColimit P :=
  let h := exists_rep_pair P a b
  mk P h.choose (f h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)

/-- Evaluation of `OrbitColimit.lift₂` on common-level representatives. -/
theorem lift₂_mk {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (f : ∀ H : OrbitObj G ℋ, P.obj (op H) → P.obj (op H) → P.obj (op H))
    (hf : ∀ {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (x y : P.obj (op H)),
      P.map (OrbitObj.inclHom h).op (f H x y) =
        f L (P.map (OrbitObj.inclHom h).op x) (P.map (OrbitObj.inclHom h).op y))
    (H : OrbitObj G ℋ) (x y : P.obj (op H)) :
    lift₂ f (mk P H x) (mk P H y) = mk P H (f H x y) := by
  dsimp [lift₂]
  generalize_proofs h
  have hxy := h.choose_spec.choose_spec.choose_spec
  obtain ⟨L₁, h₁₁, h₁₂, hx⟩ := (mk_eq_mk_iff P).mp hxy.1
  obtain ⟨L₂, h₂₁, h₂₂, hy⟩ := (mk_eq_mk_iff P).mp hxy.2
  obtain ⟨M, hM⟩ := OrbitObj.exists_le_inf L₁ L₂
  have k₁ : M.subgroup ≤ L₁.subgroup := hM.trans inf_le_left
  have k₂ : M.subgroup ≤ L₂.subgroup := hM.trans inf_le_right
  refine (mk_eq_mk_iff P).mpr ⟨M, k₁.trans h₁₂, k₁.trans h₁₁, ?_⟩
  have hx' := congrArg (P.map (OrbitObj.inclHom k₁).op) hx
  have hy' := congrArg (P.map (OrbitObj.inclHom k₂).op) hy
  simp only [← Functor.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp] at hx' hy'
  rw [hf, hf, ← hx', ← hy']

section MulAction

variable [IsTopologicalGroup G]

/-- Auxiliary representative action of `g : G` on a pair `⟨H, x⟩`. -/
noncomputable def smulAux (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (g : G)
    (p : Σ H : OrbitObj G ℋ, P.obj (op H)) : OrbitColimit P :=
  let h := OrbitObj.exists_le_conj_inv_mem p.1 g
  mk P h.choose (P.map (OrbitObj.ofConj g⁻¹ h.choose_spec).op p.2)

private theorem smulAux_eq (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (g : G) (H L : OrbitObj G ℋ)
    (hg : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup) (x : P.obj (op H)) :
    smulAux P g ⟨H, x⟩ = mk P L (P.map (OrbitObj.ofConj g⁻¹ hg).op x) := by
  dsimp [smulAux]
  let L₀ := (OrbitObj.exists_le_conj_inv_mem H g).choose
  obtain ⟨M, hM⟩ := OrbitObj.exists_le_inf L₀ L
  have k₁ : M.subgroup ≤ L₀.subgroup := hM.trans inf_le_left
  have k₂ : M.subgroup ≤ L.subgroup := hM.trans inf_le_right
  refine (mk_eq_mk_iff P).mpr ⟨M, k₁, k₂, ?_⟩
  simp only [← Functor.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp_ofConj]

theorem smulAux_congr (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (g : G)
    {p₁ p₂ : Σ H : OrbitObj G ℋ, P.obj (op H)} (h : orbitColimitRel P p₁ p₂) :
    smulAux P g p₁ = smulAux P g p₂ := by
  rcases p₁ with ⟨H₁, x₁⟩
  rcases p₂ with ⟨H₂, x₂⟩
  obtain ⟨M, h₁, h₂, heq⟩ := h
  obtain ⟨L, hgM⟩ := OrbitObj.exists_le_conj_inv_mem M g
  have hg₁ : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H₁.subgroup := fun l hl ↦ h₁ (hgM l hl)
  have hg₂ : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H₂.subgroup := fun l hl ↦ h₂ (hgM l hl)
  rw [smulAux_eq P g H₁ L hg₁ x₁, smulAux_eq P g H₂ L hg₂ x₂]
  have hf₁ : OrbitObj.ofConj g⁻¹ hgM ≫ OrbitObj.inclHom h₁ = OrbitObj.ofConj g⁻¹ hg₁ := by
    rw [OrbitObj.ofConj_comp_inclHom]
  have hf₂ : OrbitObj.ofConj g⁻¹ hgM ≫ OrbitObj.inclHom h₂ = OrbitObj.ofConj g⁻¹ hg₂ := by
    rw [OrbitObj.ofConj_comp_inclHom]
  have hmap : P.map (OrbitObj.ofConj g⁻¹ hg₁).op x₁ =
      P.map (OrbitObj.ofConj g⁻¹ hg₂).op x₂ := by
    calc P.map (OrbitObj.ofConj g⁻¹ hg₁).op x₁
        = P.map (OrbitObj.ofConj g⁻¹ hgM).op (P.map (OrbitObj.inclHom h₁).op x₁) := by
            rw [← Functor.map_comp_apply, ← op_comp, hf₁]
      _ = P.map (OrbitObj.ofConj g⁻¹ hgM).op (P.map (OrbitObj.inclHom h₂).op x₂) := by
            rw [heq]
      _ = P.map (OrbitObj.ofConj g⁻¹ hg₂).op x₂ := by
            rw [← Functor.map_comp_apply, ← op_comp, hf₂]
  rw [hmap]

/-- Left `G`-action on `OrbitColimit P` sending `[⟨H, x⟩]` under `g` to `[⟨L, P(σ_{g⁻¹})(x)⟩]`
for any `L ∈ ℋ` satisfying `L ≤ g H g⁻¹`. -/
noncomputable instance instMulAction (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) :
    MulAction G (OrbitColimit P) where
  smul g := _root_.Quotient.lift (smulAux P g) fun _ _ h ↦ smulAux_congr P g h
  one_smul a := by
    induction a using induction_on with
    | h H x =>
      change smulAux P 1 ⟨H, x⟩ = mk P H x
      rw [smulAux_eq P 1 H H (fun h hh ↦ by simpa using hh) x]
      have hid : OrbitObj.ofConj (1 : G)⁻¹ (fun h hh ↦ by simpa using hh) = 𝟙 H := by
        simp only [inv_one]
        exact OrbitObj.ofConj_one_id H _
      rw [hid, op_id, Functor.map_id, id_apply]
  mul_smul g₁ g₂ a := by
    induction a using induction_on with
    | h H x =>
      change smulAux P (g₁ * g₂) ⟨H, x⟩ =
        _root_.Quotient.lift (smulAux P g₁) (fun _ _ h ↦ smulAux_congr P g₁ h)
          (smulAux P g₂ ⟨H, x⟩)
      obtain ⟨L₂, hg₂⟩ := OrbitObj.exists_le_conj_inv_mem H g₂
      obtain ⟨L₁, hg₁⟩ := OrbitObj.exists_le_conj_inv_mem L₂ g₁
      have hg₁₂ : ∀ l ∈ L₁.subgroup, (g₁ * g₂)⁻¹ * l * ((g₁ * g₂)⁻¹)⁻¹ ∈ H.subgroup := by
        intro l hl
        have hcomp : (g₁ * g₂)⁻¹ * l * ((g₁ * g₂)⁻¹)⁻¹ =
            g₂⁻¹ * (g₁⁻¹ * l * (g₁⁻¹)⁻¹) * (g₂⁻¹)⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        rw [hcomp]
        exact hg₂ _ (hg₁ l hl)
      rw [smulAux_eq P (g₁ * g₂) H L₁ hg₁₂ x, smulAux_eq P g₂ H L₂ hg₂ x]
      change mk P L₁ _ = smulAux P g₁ ⟨L₂, _⟩
      rw [smulAux_eq P g₁ L₂ L₁ hg₁ _]
      have hcomp_mor : OrbitObj.ofConj g₁⁻¹ hg₁ ≫ OrbitObj.ofConj g₂⁻¹ hg₂ =
          OrbitObj.ofConj (g₁ * g₂)⁻¹ hg₁₂ := by
        rw [OrbitObj.ofConj_comp]
        apply OrbitObj.hom_ext_one
        simp [mul_inv_rev]
      rw [← Functor.map_comp_apply, ← op_comp, hcomp_mor]

/-- Formula for `g • OrbitColimit.mk P H x` using any `L : OrbitObj G ℋ` with
`∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup`. -/
theorem smul_mk (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (g : G) {H L : OrbitObj G ℋ}
    (hg : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup) (x : P.obj (op H)) :
    g • mk P H x = mk P L (P.map (OrbitObj.ofConj g⁻¹ hg).op x) :=
  smulAux_eq P g H L hg x

/-- Every `h ∈ H.subgroup` fixes `OrbitColimit.mk P H x`. -/
theorem smul_mk_of_mem (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) {H : OrbitObj G ℋ} {h : G}
    (hh : h ∈ H.subgroup) (x : P.obj (op H)) :
    h • mk P H x = mk P H x := by
  have hconj : ∀ l ∈ H.subgroup, h⁻¹ * l * (h⁻¹)⁻¹ ∈ H.subgroup := fun l hl ↦
    H.subgroup.mul_mem (H.subgroup.mul_mem (H.subgroup.inv_mem hh) hl) (by simpa using hh)
  rw [smul_mk P h hconj x, OrbitObj.ofConj_of_mem (H.subgroup.inv_mem hh) le_rfl hconj,
    OrbitObj.inclHom_refl, op_id, Functor.map_id, id_apply]

/-- `H.subgroup` is contained in the stabilizer of `OrbitColimit.mk P H x`. -/
theorem le_stabilizer_mk (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (H : OrbitObj G ℋ) (x : P.obj (op H)) :
    H.subgroup ≤ MulAction.stabilizer G (mk P H x) := fun _ hh ↦
  smul_mk_of_mem P hh x

/-- Every `OrbitColimit.mk P H x` is fixed by `H.subgroup`. -/
theorem mk_mem_fixedPoints (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) (H : OrbitObj G ℋ) (x : P.obj (op H)) :
    mk P H x ∈ MulAction.fixedPoints H.subgroup (OrbitColimit P) := fun ⟨_, hh⟩ ↦
  smul_mk_of_mem P hh x

/-- For a sheaf `P` on the atomic orbit site, `OrbitColimit.mk P H` is injective. -/
theorem mk_injective {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) P) (H : OrbitObj G ℋ) :
    Function.Injective (mk P H) := by
  intro x₁ x₂ hmk
  obtain ⟨L, h₁, _, heq⟩ := (mk_eq_mk_iff P).mp hmk
  exact ((isSheaf_iff_isSheaf_of_type _ P).2 hP).map_injective_of_atomic
    (OrbitObj.inclHom h₁) heq

/-- For a sheaf `P` on the atomic orbit site, every `H`-fixed element of `OrbitColimit P` comes
from a section in `P(G/H)`. -/
theorem exists_mk_eq_of_mem_fixedPoints {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) P) (H : OrbitObj G ℋ)
    {a : OrbitColimit P} (ha : a ∈ MulAction.fixedPoints H.subgroup (OrbitColimit P)) :
    ∃ x : P.obj (op H), mk P H x = a := by
  induction a using induction_on with
  | h K y =>
    obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf H K
    have hLH : L.subgroup ≤ H.subgroup := hL.trans inf_le_left
    have hLK : L.subgroup ≤ K.subgroup := hL.trans inf_le_right
    let z : P.obj (op L) := P.map (OrbitObj.inclHom hLK).op y
    have hza : mk P L z = mk P K y := mk_inclHom P hLK y
    have hz_desc : ∀ ⦃W : OrbitObj G ℋ⦄ (u v : W ⟶ L),
        u ≫ OrbitObj.inclHom hLH = v ≫ OrbitObj.inclHom hLH →
          P.map u.op z = P.map v.op z := by
      intro W u v huv
      obtain ⟨g₁, hg₁, rfl⟩ := OrbitObj.exists_ofConj_eq u
      obtain ⟨g₂, hg₂, rfl⟩ := OrbitObj.exists_ofConj_eq v
      rw [OrbitObj.ofConj_comp_inclHom, OrbitObj.ofConj_comp_inclHom, OrbitObj.ofConj_eq_iff]
        at huv
      have hsmul1 : g₁⁻¹ • mk P L z = mk P W (P.map (OrbitObj.ofConj g₁ hg₁).op z) := by
        have hg₁' : ∀ w ∈ W.subgroup, (g₁⁻¹)⁻¹ * w * ((g₁⁻¹)⁻¹)⁻¹ ∈ L.subgroup := by
          simpa using hg₁
        rw [smul_mk P g₁⁻¹ hg₁' z]
        have heq_mor : OrbitObj.ofConj (g₁⁻¹)⁻¹ hg₁' = OrbitObj.ofConj g₁ hg₁ := by
          apply OrbitObj.hom_ext_one; simp
        rw [heq_mor]
      have hsmul2 : g₂⁻¹ • mk P L z = mk P W (P.map (OrbitObj.ofConj g₂ hg₂).op z) := by
        have hg₂' : ∀ w ∈ W.subgroup, (g₂⁻¹)⁻¹ * w * ((g₂⁻¹)⁻¹)⁻¹ ∈ L.subgroup := by
          simpa using hg₂
        rw [smul_mk P g₂⁻¹ hg₂' z]
        have heq_mor : OrbitObj.ofConj (g₂⁻¹)⁻¹ hg₂' = OrbitObj.ofConj g₂ hg₂ := by
          apply OrbitObj.hom_ext_one; simp
        rw [heq_mor]
      have hfix : (g₁ * g₂⁻¹) • mk P L z = mk P L z := by
        rw [hza]; exact ha ⟨g₁ * g₂⁻¹, huv⟩
      have hmk_eq : mk P W (P.map (OrbitObj.ofConj g₁ hg₁).op z) =
          mk P W (P.map (OrbitObj.ofConj g₂ hg₂).op z) := by
        rw [← hsmul1, ← hsmul2]
        calc g₁⁻¹ • mk P L z
            = g₁⁻¹ • ((g₁ * g₂⁻¹) • mk P L z) := by rw [hfix]
          _ = (g₁⁻¹ * (g₁ * g₂⁻¹)) • mk P L z := (mul_smul _ _ _).symm
          _ = g₂⁻¹ • mk P L z := by rw [inv_mul_cancel_left]
      exact mk_injective hP W hmk_eq
    obtain ⟨x, hx⟩ := ((isSheaf_iff_isSheaf_of_type _ P).2 hP).exists_map_eq_of_atomic
      (OrbitObj.inclHom hLH) hz_desc
    refine ⟨x, ?_⟩
    rw [← hza, ← hx, mk_inclHom]

/-- Canonical bijection $P(G/H) \simeq (\mathrm{colim}\, P)^H$ for any atomic sheaf `P`. -/
noncomputable def fixedPointsEquiv {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) P) (H : OrbitObj G ℋ) :
    P.obj (op H) ≃ MulAction.fixedPoints H.subgroup (OrbitColimit P) :=
  Equiv.ofBijective (fun x ↦ ⟨mk P H x, mk_mem_fixedPoints P H x⟩)
    ⟨fun _ _ h ↦ mk_injective hP H (congrArg Subtype.val h),
      fun ⟨_, ha⟩ ↦ by
        obtain ⟨x, hx⟩ := exists_mk_eq_of_mem_fixedPoints hP H ha
        exact ⟨x, Subtype.ext hx⟩⟩

/-- Forward evaluation of `OrbitColimit.fixedPointsEquiv`. -/
@[simp]
theorem fixedPointsEquiv_apply {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) P) (H : OrbitObj G ℋ)
    (x : P.obj (op H)) :
    (fixedPointsEquiv hP H x : OrbitColimit P) = mk P H x := rfl

/-- Inverse evaluation of `OrbitColimit.fixedPointsEquiv` satisfies `mk P H (symm y) = y`. -/
@[simp]
theorem mk_fixedPointsEquiv_symm {P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w}
    (hP : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) P) (H : OrbitObj G ℋ)
    (y : MulAction.fixedPoints H.subgroup (OrbitColimit P)) :
    mk P H ((fixedPointsEquiv hP H).symm y) = y.1 :=
  congrArg Subtype.val ((fixedPointsEquiv hP H).apply_symm_apply y)

/-- Functorial `G`-equivariant map `OrbitColimit P →[G] OrbitColimit Q` induced by `α : P ⟶ Q`. -/
noncomputable def map {P Q : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} (α : P ⟶ Q) :
    OrbitColimit P →[G] OrbitColimit Q where
  toFun := lift (fun H x ↦ mk Q H (α.app (op H) x)) fun {L H} h x ↦ by
    have hnat := congrArg (fun f ↦ f x) (α.naturality (OrbitObj.inclHom h).op)
    dsimp at hnat
    rw [hnat, mk_inclHom]
  map_smul' g a := by
    induction a using induction_on with
    | h H x =>
      obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
      rw [smul_mk P g hg x]
      change lift _ _ (mk P L _) = g • lift _ _ (mk P H x)
      rw [lift_mk, lift_mk, smul_mk Q g hg (α.app (op H) x)]
      have hnat := congrArg (fun f ↦ f x) (α.naturality (OrbitObj.ofConj g⁻¹ hg).op)
      dsimp at hnat
      rw [hnat]

/-- Evaluating `OrbitColimit.map α` on `mk P H x`. -/
@[simp]
theorem map_mk {P Q : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w} (α : P ⟶ Q) (H : OrbitObj G ℋ)
    (x : P.obj (op H)) :
    map α (mk P H x) = mk Q H (α.app (op H) x) := rfl

end MulAction

end OrbitColimit

end OrbitColimit

/-! ### 6. Site-Equivalence Transport for `SheafOfModules` -/

section Transport

/-- An equivalence `e : C ≌ D` between right Ore categories together with a ring-sheaf
isomorphism `α : R_C.obj ≅ e.functor.op ⋙ R_D.obj` induces an equivalence of categories of
sheaves of modules `SheafOfModules.{v} R_C ≌ SheafOfModules.{v} R_D`. -/
noncomputable def sheafOfModulesEquivOfAtomicEquivalence
    {C : Type u₁} [Category.{v₁} C] (hC : GrothendieckTopology.RightOreCondition C)
    {D : Type u₂} [Category.{v₂} D] (hD : GrothendieckTopology.RightOreCondition D)
    (e : C ≌ D)
    (R_D : Sheaf (GrothendieckTopology.atomic hD) RingCat.{u})
    (R_C : Sheaf (GrothendieckTopology.atomic hC) RingCat.{u})
    (α : R_C.obj ≅ e.functor.op ⋙ R_D.obj) :
    SheafOfModules.{v} R_C ≌ SheafOfModules.{v} R_D :=
  let _ : Functor.IsContinuous e.functor
      (GrothendieckTopology.atomic hC) (GrothendieckTopology.atomic hD) :=
    isContinuous_atomic_of_equivalence hC hD e
  let _ : Functor.IsContinuous e.inverse
      (GrothendieckTopology.atomic hD) (GrothendieckTopology.atomic hC) :=
    isContinuous_symm_atomic_of_equivalence hC hD e
  let φ : R_C ⟶ (e.functor.sheafPushforwardContinuous RingCat.{u}
      (GrothendieckTopology.atomic hC) (GrothendieckTopology.atomic hD)).obj R_D := ⟨α.hom⟩
  let ψ : R_D ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{u}
      (GrothendieckTopology.atomic hD) (GrothendieckTopology.atomic hC)).obj R_C :=
    ⟨Functor.whiskerRight (NatTrans.op e.counit) R_D.obj ≫ e.inverse.op.whiskerLeft α.inv⟩
  have h₁ : Functor.whiskerRight (NatTrans.op e.counit) R_D.obj =
      (Functor.whiskerRight (NatTrans.op e.counit) R_D.obj ≫ e.inverse.op.whiskerLeft α.inv) ≫
        e.inverse.op.whiskerLeft α.hom := by
    rw [Category.assoc, ← Functor.whiskerLeft_comp, α.inv_hom_id]; ext X; simp
  have h₂ : α.hom ≫ e.functor.op.whiskerLeft
        (Functor.whiskerRight (NatTrans.op e.counit) R_D.obj ≫ e.inverse.op.whiskerLeft α.inv) ≫
        Functor.whiskerRight (NatTrans.op e.unit) R_C.obj = 𝟙 R_C.obj := by
    apply NatTrans.ext; funext X
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      NatTrans.op_app, NatTrans.id_app, Functor.comp_obj, Functor.op_obj]
    have hnat := α.inv.naturality (e.unit.app X.unop).op
    dsimp at hnat
    rw [Category.assoc (R_D.obj.map _), ← hnat, ← Category.assoc (R_D.obj.map _),
      ← Functor.map_comp, ← op_comp, e.functor_unit_comp, op_id]; simp
  (SheafOfModules.pushforwardPushforwardEquivalence e φ ψ h₁ h₂).symm

end Transport

end CategoryTheory
