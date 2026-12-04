module

public import TauCeti.RepresentationTheory.HarishChandra.Basic

import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Harish-Chandra Cuspidality and Parabolic Transitivity

For a group `G`, a commutative coefficient ring `k`, and a subgroup `P ≤ G` equipped with a
surjective Levi projection `π : P →* L` of kernel `U = π.ker`, Harish-Chandra induction
`Rep.harishChandraInd` and Harish-Chandra restriction `Rep.harishChandraRes` relate `k`-linear
representations of `G` and `L`. This module develops the foundational theory of Harish-Chandra
cuspidal representations and nested parabolic transitivity:

* **Harish-Chandra cuspidality** (`Rep.IsCuspidalAlong`, `Rep.IsCuspidalFamily`): a representation
  `N` of `G` is cuspidal along `(P, π)` when its Harish-Chandra restriction `N^U` is a subsingleton
  (equivalently, every `π.ker`-fixed vector in `N` vanishes), and cuspidal relative to an indexed
  family of Levi projections when it is cuspidal along each member.
* **Cuspidal orthogonality**: by the adjunctions `R^G_{L⊂P} ⊣ *R^G_{L⊂P}` (over any commutative
  ring `k`) and `*R^G_{L⊂P} ⊣ R^G_{L⊂P}` (when `P` has finite index in `G` and `π.ker` is finite
  of cardinality invertible in `k`), cuspidality is equivalent to the vanishing of all `G`-morphisms
  from, respectively to, Harish-Chandra induced representations.
* **Parabolic transitivity and nested cuspidality**: for nested subgroups `Q ≤ P ≤ G` where
  `π.ker` lies in `Q` and `ψ : (Q.subgroupOf P).map π →* M` is surjective, composition defines a
  surjective Levi projection `Subgroup.nestedLeviProj hQP π ψ : Q →* M`. Iterated Harish-Chandra
  restriction and induction are naturally isomorphic to single-stage restriction and induction
  (`Rep.harishChandraResTransIso`, `Rep.harishChandraIndTransIso`), so cuspidality persists down
  nested parabolic towers (`Rep.isCuspidalAlong_nested_iff`, `Rep.IsCuspidalAlong.nested`).

## Main declarations

* `Subgroup.nestedLeviProj`, `Subgroup.surjective_nestedLeviProj`,
  `Subgroup.mem_ker_nestedLeviProj_iff`, `Subgroup.map_subtype_ker_le_ker_nestedLeviProj`,
  `Subgroup.map_ker_nestedLeviProj_eq_map_ker`: composite Levi projection `Q →* M` for nested
  subgroups `Q ≤ P ≤ G` and its kernel structure.
* `Rep.IsCuspidalAlong`: cuspidality of a `G`-representation along a surjective homomorphism
  `π : P →* L` on a subgroup `P ≤ G`.
* `Rep.isCuspidalAlong_iff_forall_eq_zero`: elementwise fixed-point vanishing characterization of
  `Rep.IsCuspidalAlong`.
* `Rep.IsCuspidalFamily`: cuspidality relative to an indexed family of surjective Levi projections.
* `Rep.isCuspidalAlong_iff_hom_from_harishChandraInd_eq_zero`,
  `Rep.isCuspidalFamily_iff_hom_from_harishChandraInd_eq_zero`: cuspidality characterized by
  vanishing of morphisms out of Harish-Chandra induced representations.
* `Rep.isCuspidalAlong_iff_hom_to_harishChandraInd_eq_zero`,
  `Rep.isCuspidalFamily_iff_hom_to_harishChandraInd_eq_zero`: cuspidality characterized by
  vanishing of morphisms into Harish-Chandra induced representations under finite-index and
  invertible-kernel-order hypotheses.
* `Rep.harishChandraResTransIso`: natural isomorphism of iterated Harish-Chandra restriction.
* `Rep.harishChandraIndTransIso`: natural isomorphism of iterated Harish-Chandra induction.
* `Rep.isCuspidalAlong_nested_iff`, `Rep.IsCuspidalAlong.nested`: behavior of cuspidality across
  nested parabolic decompositions.
* `Rep.exists_nontrivial_isCuspidalAlong`, `Rep.exists_nontrivial_not_isCuspidalAlong`:
  nontrivial positive and negative cuspidality witnesses over `ℚ` on `Equiv.Perm (Fin 3)`.
-/

public section

open CategoryTheory

universe w u v v'

/-! ### Composite Levi projections along nested subgroups -/

namespace Subgroup

section NestedLeviProj

variable {G : Type*} {L : Type*} {M : Type*} [Group G] [Group L] [Group M]

/-- Given nested subgroups `Q ≤ P` of `G`, a group homomorphism `π : P →* L`, and a group
homomorphism `ψ : (Q.subgroupOf P).map π →* M` on the image of `Q` in `L`, **the composite Levi
projection** `Q →* M` sends `q : Q` to `ψ (π q)`. -/
@[expose]
def nestedLeviProj {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) : Q →* M where
  toFun q := ψ ⟨π ⟨q, hQP q.2⟩, ⟨⟨q, hQP q.2⟩, q.2, rfl⟩⟩
  map_one' := by
    convert map_one ψ
    ext
    exact map_one π
  map_mul' q₁ q₂ := by
    rw [← map_mul ψ]
    congr 1
    ext
    exact map_mul π ⟨q₁, hQP q₁.2⟩ ⟨q₂, hQP q₂.2⟩

/-- Definitional unfolding of the underlying function of `Subgroup.nestedLeviProj`. -/
theorem nestedLeviProj_def {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) :
    ⇑(nestedLeviProj hQP π ψ) =
      fun (q : Q) ↦ ψ ⟨π ⟨q, hQP q.2⟩, ⟨⟨q, hQP q.2⟩, q.2, rfl⟩⟩ :=
  (rfl)

/-- Pointwise evaluation of `Subgroup.nestedLeviProj` on `q : Q`. -/
@[simp, grind =]
theorem nestedLeviProj_apply {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (q : Q) :
    nestedLeviProj hQP π ψ q = ψ ⟨π ⟨q, hQP q.2⟩, ⟨⟨q, hQP q.2⟩, q.2, rfl⟩⟩ :=
  (rfl)

/-- If `ψ : (Q.subgroupOf P).map π →* M` is surjective, then the composite Levi projection
`Subgroup.nestedLeviProj hQP π ψ : Q →* M` is surjective. -/
theorem surjective_nestedLeviProj {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ) :
    Function.Surjective (nestedLeviProj hQP π ψ) := by
  intro m
  obtain ⟨⟨_, p, hpQ, rfl⟩, rfl⟩ := hψ m
  exact ⟨⟨(p : G), Subgroup.mem_subgroupOf.mp hpQ⟩, rfl⟩

/-- An element `q : Q` lies in the kernel of `Subgroup.nestedLeviProj hQP π ψ` if and only if its
image under `π` in `(Q.subgroupOf P).map π` lies in `ψ.ker`. -/
theorem mem_ker_nestedLeviProj_iff {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (q : Q) :
    q ∈ (nestedLeviProj hQP π ψ).ker ↔
      (⟨π ⟨q, hQP q.2⟩, ⟨⟨q, hQP q.2⟩, q.2, rfl⟩⟩ : (Q.subgroupOf P).map π) ∈ ψ.ker := by
  simp only [MonoidHom.mem_ker, nestedLeviProj_apply]

/-- When `π.ker` is contained in `Q`, every element `u ∈ π.ker` lies (as an element of `Q`) in the
kernel of `Subgroup.nestedLeviProj hQP π ψ`. -/
theorem mem_ker_nestedLeviProj_of_mem_ker {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (hker : ∀ u : P, u ∈ π.ker → (u : G) ∈ Q) (ψ : (Q.subgroupOf P).map π →* M)
    {u : P} (hu : u ∈ π.ker) :
    (⟨(u : G), hker u hu⟩ : Q) ∈ (nestedLeviProj hQP π ψ).ker := by
  rw [mem_ker_nestedLeviProj_iff, MonoidHom.mem_ker]
  convert map_one ψ
  ext
  exact π.mem_ker.mp hu

/-- Viewed as subgroups of `G`, the kernel `π.ker` is contained in
`(Subgroup.nestedLeviProj hQP π ψ).ker` whenever `π.ker` lies in `Q`. -/
theorem map_subtype_ker_le_ker_nestedLeviProj {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (hker : ∀ u : P, u ∈ π.ker → (u : G) ∈ Q) (ψ : (Q.subgroupOf P).map π →* M) :
    π.ker.map P.subtype ≤ (nestedLeviProj hQP π ψ).ker.map Q.subtype := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨⟨(u : G), hker u hu⟩, mem_ker_nestedLeviProj_of_mem_ker hQP π hker ψ hu, rfl⟩

/-- Every element of `ψ.ker` lifts to an element of `(Subgroup.nestedLeviProj hQP π ψ).ker` with
the same image in `L` under `π`. -/
theorem exists_mem_ker_nestedLeviProj_eq {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) (u : (Q.subgroupOf P).map π) (hu : u ∈ ψ.ker) :
    ∃ q ∈ (nestedLeviProj hQP π ψ).ker, π ⟨q, hQP q.2⟩ = (u : L) := by
  rcases u with ⟨_, p, hpQ, rfl⟩
  refine ⟨⟨(p : G), Subgroup.mem_subgroupOf.mp hpQ⟩, ?_, rfl⟩
  rwa [mem_ker_nestedLeviProj_iff]

/-- Viewed as subgroups of `L`, the image under `π` of `(Subgroup.nestedLeviProj hQP π ψ).ker`
equals `ψ.ker`. -/
theorem map_ker_nestedLeviProj_eq_map_ker {Q P : Subgroup G} (hQP : Q ≤ P) (π : P →* L)
    (ψ : (Q.subgroupOf P).map π →* M) :
    ((nestedLeviProj hQP π ψ).ker.map (Subgroup.inclusion hQP)).map π =
      ψ.ker.map ((Q.subgroupOf P).map π).subtype := by
  ext l
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨⟨π ⟨q, hQP q.2⟩, ⟨⟨q, hQP q.2⟩, q.2, rfl⟩⟩,
      (mem_ker_nestedLeviProj_iff hQP π ψ q).mp hq, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, hπq⟩ := exists_mem_ker_nestedLeviProj_eq hQP π ψ u hu
    exact ⟨⟨q, hQP q.2⟩, ⟨q, hq, rfl⟩, hπq⟩

end NestedLeviProj

end Subgroup

namespace Rep

section Helpers

private theorem subsingleton_of_id_eq_zero {k : Type*} [CommRing k] {G : Type*} [Monoid G]
    {A : Rep k G} (h : (𝟙 A : A ⟶ A) = 0) : Subsingleton A :=
  ⟨fun x y ↦ by
    have hx : x = 0 := by simpa using congrArg (fun φ : A ⟶ A ↦ φ.hom x) h
    have hy : y = 0 := by simpa using congrArg (fun φ : A ⟶ A ↦ φ.hom y) h
    exact hx.trans hy.symm⟩

private theorem subsingleton_of_iso {k : Type*} [CommRing k] {G : Type*} [Monoid G]
    {A B : Rep k G} (e : A ≅ B) (h : Subsingleton A) : Subsingleton B :=
  ⟨fun x y ↦
    (Rep.hom_inv_apply A B e x).symm.trans
      ((congrArg e.hom.hom (h.elim (e.inv.hom x) (e.inv.hom y))).trans
        (Rep.hom_inv_apply A B e y))⟩

end Helpers

/-! ### Harish-Chandra cuspidality along a Levi projection -/

section CuspidalAlong

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  (P : Subgroup G) {L : Type v'} [Group L] (π : P →* L) (hπ : Function.Surjective π)

/-- A `k`-linear representation `N` of `G` is **cuspidal along** a surjective homomorphism
`π : P →* L` on a subgroup `P ≤ G` when its Harish-Chandra restriction
`(harishChandraRes k P π hπ).obj N` vanishes (is a subsingleton). -/
def IsCuspidalAlong (N : Rep.{max w u v} k G) : Prop :=
  Subsingleton ((harishChandraRes.{w} k P π hπ).obj N)

/-- Definitional unfolding of `Rep.IsCuspidalAlong` as `Subsingleton` of the Harish-Chandra
restriction. -/
theorem isCuspidalAlong_def (N : Rep.{max w u v} k G) :
    IsCuspidalAlong P π hπ N = Subsingleton ((harishChandraRes.{w} k P π hπ).obj N) :=
  (rfl)

/-- Characterization of `Rep.IsCuspidalAlong` as `Subsingleton` of the Harish-Chandra
restriction. -/
@[simp, grind =]
theorem isCuspidalAlong_iff (N : Rep.{max w u v} k G) :
    IsCuspidalAlong P π hπ N ↔ Subsingleton ((harishChandraRes.{w} k P π hπ).obj N) :=
  Iff.rfl

/-- Elementwise characterization of `Rep.IsCuspidalAlong`: a representation `N` of `G` is cuspidal
along `(P, π)` if and only if every vector in `N` fixed by all elements of `π.ker` is `0`. -/
theorem isCuspidalAlong_iff_forall_eq_zero (N : Rep.{max w u v} k G) :
    IsCuspidalAlong P π hπ N ↔
      ∀ v : N, (∀ u : P, u ∈ π.ker → N.ρ (u : G) v = v) → v = 0 := by
  rw [isCuspidalAlong_iff]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ⟨fun x y ↦ Subtype.ext ?_⟩⟩
  · have hv' : v ∈ Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype) :=
      fun u ↦ hv u.1 u.2
    exact congrArg Subtype.val
      (h.elim (⟨v, hv'⟩ : (harishChandraRes.{w} k P π hπ).obj N) 0)
  · have hx : x.1 = 0 := h x.1 fun u hu ↦ x.2 ⟨u, hu⟩
    have hy : y.1 = 0 := h y.1 fun u hu ↦ y.2 ⟨u, hu⟩
    exact hx.trans hy.symm

/-- Submodule characterization of `Rep.IsCuspidalAlong`: the `π.ker`-invariants submodule of the
restriction of `N` to `P` is `⊥`. -/
theorem isCuspidalAlong_iff_invariants_eq_bot (N : Rep.{max w u v} k G) :
    IsCuspidalAlong P π hπ N ↔
      Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype) = ⊥ := by
  rw [isCuspidalAlong_iff_forall_eq_zero, Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ h v fun u hu ↦ hv ⟨u, hu⟩, fun h v hv ↦ h v fun u ↦ hv u.1 u.2⟩

/-- Every subsingleton representation is cuspidal along `(P, π)`. -/
theorem IsCuspidalAlong.of_subsingleton (N : Rep.{max w u v} k G) [Subsingleton N] :
    IsCuspidalAlong P π hπ N := by
  rw [isCuspidalAlong_iff_forall_eq_zero]
  exact fun v _ ↦ Subsingleton.elim v 0

variable {P π hπ} in
/-- Cuspidality along `(P, π)` transfers along isomorphisms of `G`-representations. -/
theorem IsCuspidalAlong.of_iso {N N' : Rep.{max w u v} k G} (e : N ≅ N')
    (h : IsCuspidalAlong P π hπ N) : IsCuspidalAlong P π hπ N' := by
  rw [isCuspidalAlong_iff] at h ⊢
  exact subsingleton_of_iso ((harishChandraRes.{w} k P π hπ).mapIso e) h

/-- Isomorphic representations of `G` are simultaneously cuspidal along `(P, π)`. -/
theorem isCuspidalAlong_congr {N N' : Rep.{max w u v} k G} (e : N ≅ N') :
    IsCuspidalAlong P π hπ N ↔ IsCuspidalAlong P π hπ N' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-! ### Cuspidal orthogonality (single parabolic) -/

variable {P π hπ} in
/-- Every morphism from a Harish-Chandra induced representation along `(P, π)` into a
`(P, π)`-cuspidal representation is `0`. -/
theorem IsCuspidalAlong.hom_from_harishChandraInd_eq_zero {N : Rep.{max w u v} k G}
    (h : IsCuspidalAlong P π hπ N) {M : Rep.{max w u v} k L}
    (f : (harishChandraInd.{w} k P π).obj M ⟶ N) : f = 0 := by
  rw [isCuspidalAlong_iff] at h
  apply ((harishChandraIndResAdjunction.{w} k P π hπ).homEquiv M N).injective
  ext m
  exact h.elim _ _

/-- **Cuspidal orthogonality (from Harish-Chandra induction).** Over any commutative ring `k`, a
representation `N` of `G` is cuspidal along `(P, π)` if and only if every `G`-morphism
`(harishChandraInd k P π).obj M ⟶ N` vanishes for every representation `M` of `L`. -/
theorem isCuspidalAlong_iff_hom_from_harishChandraInd_eq_zero (N : Rep.{max w u v} k G) :
    IsCuspidalAlong P π hπ N ↔
      ∀ (M : Rep.{max w u v} k L) (f : (harishChandraInd.{w} k P π).obj M ⟶ N), f = 0 := by
  refine ⟨fun h _ f ↦ h.hom_from_harishChandraInd_eq_zero f, fun h ↦ ?_⟩
  rw [isCuspidalAlong_iff]
  let adj := harishChandraIndResAdjunction.{w} k P π hπ
  let X := (harishChandraRes.{w} k P π hπ).obj N
  have hid : (adj.homEquiv X N).symm (𝟙 X) = (adj.homEquiv X N).symm 0 :=
    (h X _).trans (h X _).symm
  exact subsingleton_of_id_eq_zero ((adj.homEquiv X N).symm.injective hid)

section Finite

variable [P.FiniteIndex] [Fintype π.ker] [Invertible (Fintype.card π.ker : k)]

variable {P π hπ} in
/-- When `P` has finite index in `G` and `π.ker` is finite of cardinality invertible in `k`, every
morphism from a `(P, π)`-cuspidal representation into a Harish-Chandra induced representation along
`(P, π)` is `0`. -/
theorem IsCuspidalAlong.hom_to_harishChandraInd_eq_zero {N : Rep.{max w u v} k G}
    (h : IsCuspidalAlong P π hπ N) {M : Rep.{max w u v} k L}
    (f : N ⟶ (harishChandraInd.{w} k P π).obj M) : f = 0 := by
  classical
  rw [isCuspidalAlong_iff] at h
  apply ((harishChandraResIndAdjunction.{w} k P π hπ).homEquiv N M).symm.injective
  ext x
  have hx : x = 0 := h.elim x 0
  subst hx
  simp

/-- **Cuspidal orthogonality (into Harish-Chandra induction).** When `P` has finite index in `G`
and `π.ker` is finite of cardinality invertible in `k`, a representation `N` of `G` is cuspidal
along `(P, π)` if and only if every `G`-morphism `N ⟶ (harishChandraInd k P π).obj M` vanishes for
every representation `M` of `L`. -/
theorem isCuspidalAlong_iff_hom_to_harishChandraInd_eq_zero (N : Rep.{max w u v} k G) :
    IsCuspidalAlong P π hπ N ↔
      ∀ (M : Rep.{max w u v} k L) (f : N ⟶ (harishChandraInd.{w} k P π).obj M), f = 0 := by
  classical
  refine ⟨fun h _ f ↦ h.hom_to_harishChandraInd_eq_zero f, fun h ↦ ?_⟩
  rw [isCuspidalAlong_iff]
  let adj := harishChandraResIndAdjunction.{w} k P π hπ
  let X := (harishChandraRes.{w} k P π hπ).obj N
  have hid : adj.homEquiv N X (𝟙 X) = adj.homEquiv N X 0 :=
    (h X _).trans (h X _).symm
  exact subsingleton_of_id_eq_zero ((adj.homEquiv N X).injective hid)

end Finite

end CuspidalAlong

/-! ### Harish-Chandra cuspidality relative to a family of Levi projections -/

section CuspidalFamily

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ι : Type*}
  (P : ι → Subgroup G) {L : ι → Type v'} [∀ i, Group (L i)]
  (π : ∀ i, P i →* L i) (hπ : ∀ i, Function.Surjective (π i))

/-- A `k`-linear representation `N` of `G` is **cuspidal relative to an indexed family**
`{(P i, π i : P i →* L i)}_{i : ι}` of surjective Levi projections when it is cuspidal along
`(P i, π i)` for every index `i : ι`. -/
def IsCuspidalFamily (N : Rep.{max w u v} k G) : Prop :=
  ∀ i, IsCuspidalAlong (P i) (π i) (hπ i) N

/-- Definitional unfolding of `Rep.IsCuspidalFamily`. -/
theorem isCuspidalFamily_def (N : Rep.{max w u v} k G) :
    IsCuspidalFamily P π hπ N = ∀ i, IsCuspidalAlong (P i) (π i) (hπ i) N :=
  (rfl)

/-- Characterization of `Rep.IsCuspidalFamily` as pointwise cuspidality along every index `i`. -/
@[simp, grind =]
theorem isCuspidalFamily_iff (N : Rep.{max w u v} k G) :
    IsCuspidalFamily P π hπ N ↔ ∀ i, IsCuspidalAlong (P i) (π i) (hπ i) N :=
  Iff.rfl

/-- Every subsingleton representation is cuspidal relative to any family of Levi projections. -/
theorem IsCuspidalFamily.of_subsingleton (N : Rep.{max w u v} k G) [Subsingleton N] :
    IsCuspidalFamily P π hπ N :=
  fun i ↦ IsCuspidalAlong.of_subsingleton (P i) (π i) (hπ i) N

variable {P π hπ} in
/-- Family cuspidality transfers along isomorphisms of `G`-representations. -/
theorem IsCuspidalFamily.of_iso {N N' : Rep.{max w u v} k G} (e : N ≅ N')
    (h : IsCuspidalFamily P π hπ N) : IsCuspidalFamily P π hπ N' :=
  fun i ↦ (h i).of_iso e

/-- Isomorphic representations of `G` are simultaneously cuspidal relative to `(P, π)`. -/
theorem isCuspidalFamily_congr {N N' : Rep.{max w u v} k G} (e : N ≅ N') :
    IsCuspidalFamily P π hπ N ↔ IsCuspidalFamily P π hπ N' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- **Family cuspidal orthogonality (from Harish-Chandra induction).** Over any commutative ring
`k`, a representation `N` of `G` is cuspidal relative to `(P, π)` if and only if every `G`-morphism
`(harishChandraInd k (P i) (π i)).obj M ⟶ N` vanishes for every index `i` and representation `M` of
`L i`. -/
theorem isCuspidalFamily_iff_hom_from_harishChandraInd_eq_zero (N : Rep.{max w u v} k G) :
    IsCuspidalFamily P π hπ N ↔
      ∀ (i : ι) (M : Rep.{max w u v} k (L i))
        (f : (harishChandraInd.{w} k (P i) (π i)).obj M ⟶ N), f = 0 := by
  simp_rw [isCuspidalFamily_iff, isCuspidalAlong_iff_hom_from_harishChandraInd_eq_zero]

/-- **Family cuspidal orthogonality (into Harish-Chandra induction).** When each `P i` has finite
index in `G` and each `(π i).ker` is finite of cardinality invertible in `k`, a representation `N`
of `G` is cuspidal relative to `(P, π)` if and only if every `G`-morphism
`N ⟶ (harishChandraInd k (P i) (π i)).obj M` vanishes for every index `i` and representation `M` of
`L i`. -/
theorem isCuspidalFamily_iff_hom_to_harishChandraInd_eq_zero
    [∀ i, (P i).FiniteIndex]
    [∀ i, Fintype (π i).ker] [∀ i, Invertible (Fintype.card (π i).ker : k)]
    (N : Rep.{max w u v} k G) :
    IsCuspidalFamily P π hπ N ↔
      ∀ (i : ι) (M : Rep.{max w u v} k (L i))
        (f : N ⟶ (harishChandraInd.{w} k (P i) (π i)).obj M), f = 0 := by
  simp_rw [isCuspidalFamily_iff, isCuspidalAlong_iff_hom_to_harishChandraInd_eq_zero]

end CuspidalFamily

/-! ### Transitivity of Harish-Chandra restriction and induction -/

section Transitivity

variable {G L M : Type v} [Group G] [Group L] [Group M]

section Functors

variable (k : Type u) [CommRing k] {Q P : Subgroup G} (hQP : Q ≤ P)
  (π : P →* L) (hπ : Function.Surjective π)
  (hker : ∀ u : P, u ∈ π.ker → (u : G) ∈ Q)
  (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)

private noncomputable def harishChandraResTransLinearEquiv (N : Rep.{max w u v} k G) :
    ((harishChandraRes.{w} k P π hπ ⋙
        harishChandraRes.{w} k ((Q.subgroupOf P).map π) ψ hψ).obj N) ≃ₗ[k]
      ((harishChandraRes.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ)).obj N) where
  toFun x := ⟨x.1.1, fun u ↦ by
    have hu : (⟨π ⟨u.1, hQP u.1.2⟩, ⟨⟨u.1, hQP u.1.2⟩, u.1.2, rfl⟩⟩ :
        (Q.subgroupOf P).map π) ∈ ψ.ker :=
      (Subgroup.mem_ker_nestedLeviProj_iff hQP π ψ u.1).mp u.2
    have hx : (((kerInvariants π hπ (res P.subtype N)).ρ (π ⟨u.1, hQP u.1.2⟩)) x.1).1 = x.1.1 :=
      congrArg Subtype.val (x.2 ⟨_, hu⟩)
    exact (coe_kerInvariants_ρ_apply π hπ (res P.subtype N) ⟨u.1, hQP u.1.2⟩ x.1).symm.trans hx⟩
  invFun y :=
    ⟨⟨y.1, fun u ↦ y.2 ⟨⟨(u.1 : G), hker u.1 u.2⟩,
        Subgroup.mem_ker_nestedLeviProj_of_mem_ker hQP π hker ψ u.2⟩⟩,
      fun u ↦ by
        obtain ⟨q, hq, hπq⟩ := Subgroup.exists_mem_ker_nestedLeviProj_eq hQP π ψ u.1 u.2
        apply Subtype.ext
        let y' : (harishChandraRes.{w} k P π hπ).obj N :=
          ⟨y.1, fun u' ↦ y.2 ⟨⟨(u'.1 : G), hker u'.1 u'.2⟩,
            Subgroup.mem_ker_nestedLeviProj_of_mem_ker hQP π hker ψ u'.2⟩⟩
        change (((kerInvariants π hπ (res P.subtype N)).ρ (u.1 : L)) y').1 = y.1
        rw [← hπq, coe_kerInvariants_ρ_apply π hπ (res P.subtype N) ⟨q, hQP q.2⟩ y']
        exact y.2 ⟨q, hq⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem harishChandraResTransLinearEquiv_comm (N : Rep.{max w u v} k G) (m : M) :
    (harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).toLinearMap.comp
        (((harishChandraRes.{w} k P π hπ ⋙
          harishChandraRes.{w} k ((Q.subgroupOf P).map π) ψ hψ).obj N).ρ m) =
      (((harishChandraRes.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ)).obj N).ρ m).comp
        (harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).toLinearMap := by
  obtain ⟨q, rfl⟩ := Subgroup.surjective_nestedLeviProj hQP π ψ hψ m
  ext x
  apply Subtype.ext
  let qbar : (Q.subgroupOf P).map π := ⟨π ⟨q, hQP q.2⟩, ⟨⟨q, hQP q.2⟩, q.2, rfl⟩⟩
  have h1 := coe_kerInvariants_ρ_apply (Subgroup.nestedLeviProj hQP π ψ)
    (Subgroup.surjective_nestedLeviProj hQP π ψ hψ) (res Q.subtype N) q
    (harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N x)
  have h2 := congrArg Subtype.val (coe_kerInvariants_ρ_apply ψ hψ
    (res ((Q.subgroupOf P).map π).subtype ((harishChandraRes.{w} k P π hπ).obj N)) qbar x)
  have h3 := coe_kerInvariants_ρ_apply π hπ (res P.subtype N) ⟨q, hQP q.2⟩ x.1
  exact (h2.trans h3).trans h1.symm

private theorem harishChandraResTransLinearEquiv_symm_comm (N : Rep.{max w u v} k G) (m : M) :
    (harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).symm.toLinearMap.comp
        (((harishChandraRes.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
          (Subgroup.surjective_nestedLeviProj hQP π ψ hψ)).obj N).ρ m) =
      (((harishChandraRes.{w} k P π hπ ⋙
        harishChandraRes.{w} k ((Q.subgroupOf P).map π) ψ hψ).obj N).ρ m).comp
        (harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).symm.toLinearMap := by
  ext y : 1
  apply (harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).injective
  have h := LinearMap.congr_fun
    (harishChandraResTransLinearEquiv_comm.{w} k hQP π hπ hker ψ hψ N m)
    ((harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

private noncomputable def harishChandraResTransIsoApp (N : Rep.{max w u v} k G) :
    (harishChandraRes.{w} k P π hπ ⋙
        harishChandraRes.{w} k ((Q.subgroupOf P).map π) ψ hψ).obj N ≅
      (harishChandraRes.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ)).obj N where
  hom := Rep.ofHom ⟨(harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).toLinearMap,
    harishChandraResTransLinearEquiv_comm.{w} k hQP π hπ hker ψ hψ N⟩
  inv := Rep.ofHom
    ⟨(harishChandraResTransLinearEquiv.{w} k hQP π hπ hker ψ hψ N).symm.toLinearMap,
      harishChandraResTransLinearEquiv_symm_comm.{w} k hQP π hπ hker ψ hψ N⟩
  hom_inv_id := by
    ext x
    exact Subtype.ext (Subtype.ext rfl)
  inv_hom_id := by
    ext y
    exact Subtype.ext rfl

/-- **Transitivity of Harish-Chandra restriction.** Given nested subgroups `Q ≤ P` of `G`, a
surjective homomorphism `π : P →* L` whose kernel lies in `Q`, and a surjective homomorphism
`ψ : (Q.subgroupOf P).map π →* M`, successive Harish-Chandra restriction along `(P, π)` and
`((Q.subgroupOf P).map π, ψ)` is naturally isomorphic to Harish-Chandra restriction along
`(Q, Subgroup.nestedLeviProj hQP π ψ)`. -/
noncomputable def harishChandraResTransIso :
    harishChandraRes.{w} k P π hπ ⋙ harishChandraRes.{w} k ((Q.subgroupOf P).map π) ψ hψ ≅
      harishChandraRes.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ) :=
  NatIso.ofComponents
    (fun N ↦ harishChandraResTransIsoApp.{w} k hQP π hπ hker ψ hψ N)
    (fun {N₁ _} f ↦ by
      ext x
      apply Subtype.ext
      simp only [Functor.comp_map, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
        LinearMap.comp_apply]
      have hL := congrArg Subtype.val
        (coe_harishChandraRes_map_hom_apply k ((Q.subgroupOf P).map π) ψ hψ
          ((harishChandraRes.{w} k P π hπ).map f) x)
      have hL2 := coe_harishChandraRes_map_hom_apply k P π hπ f x.1
      have hR := coe_harishChandraRes_map_hom_apply k Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ) f
        ((harishChandraResTransIsoApp.{w} k hQP π hπ hker ψ hψ N₁).hom.hom x)
      exact (hL.trans hL2).trans hR.symm)

-- Tagged `@[simp↓]` so `simp` fires before rewriting the implicit functor-object types in `Hom`.
/-- Underlying vector of the forward component of `Rep.harishChandraResTransIso`. -/
@[simp↓]
theorem coe_harishChandraResTransIso_hom_app_apply (N : Rep.{max w u v} k G)
    (v : (harishChandraRes.{w} k P π hπ ⋙
      harishChandraRes.{w} k ((Q.subgroupOf P).map π) ψ hψ).obj N) :
    (((harishChandraResTransIso.{w} k hQP π hπ hker ψ hψ).hom.app N).hom v).1 = v.1.1 :=
  (rfl)

/-- Underlying vector of the inverse component of `Rep.harishChandraResTransIso`. -/
@[simp↓]
theorem coe_harishChandraResTransIso_inv_app_apply (N : Rep.{max w u v} k G)
    (v : (harishChandraRes.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
      (Subgroup.surjective_nestedLeviProj hQP π ψ hψ)).obj N) :
    ((((harishChandraResTransIso.{w} k hQP π hπ hker ψ hψ).inv.app N).hom v).1).1 = v.1 :=
  (rfl)

/-- **Transitivity of Harish-Chandra induction.** Given nested subgroups `Q ≤ P` of `G`, a
surjective homomorphism `π : P →* L` whose kernel lies in `Q`, and a surjective homomorphism
`ψ : (Q.subgroupOf P).map π →* M`, successive Harish-Chandra induction along
`((Q.subgroupOf P).map π, ψ)` and `(P, π)` is naturally isomorphic to Harish-Chandra induction along
`(Q, Subgroup.nestedLeviProj hQP π ψ)`. -/
noncomputable def harishChandraIndTransIso :
    harishChandraInd.{w} k ((Q.subgroupOf P).map π) ψ ⋙ harishChandraInd.{w} k P π ≅
      harishChandraInd.{w} k Q (Subgroup.nestedLeviProj hQP π ψ) :=
  (((harishChandraIndResAdjunction.{w} k ((Q.subgroupOf P).map π) ψ hψ).comp
      (harishChandraIndResAdjunction.{w} k P π hπ)).ofNatIsoRight
        (harishChandraResTransIso.{w} k hQP π hπ hker ψ hψ)).leftAdjointUniq
    (harishChandraIndResAdjunction.{w} k Q (Subgroup.nestedLeviProj hQP π ψ)
      (Subgroup.surjective_nestedLeviProj hQP π ψ hψ))

end Functors

/-! ### Persistence of cuspidality across nested parabolic towers -/

section NestedCuspidality

variable {k : Type u} [CommRing k]

/-- A representation `N` of `G` is cuspidal along `(Q, Subgroup.nestedLeviProj hQP π ψ)` if and only
if its Harish-Chandra restriction `(harishChandraRes k P π hπ).obj N` is cuspidal along
`((Q.subgroupOf P).map π, ψ)`. -/
theorem isCuspidalAlong_nested_iff {Q P : Subgroup G} (hQP : Q ≤ P)
    (π : P →* L) (hπ : Function.Surjective π)
    (hker : ∀ u : P, u ∈ π.ker → (u : G) ∈ Q)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    (N : Rep.{max w u v} k G) :
    IsCuspidalAlong Q (Subgroup.nestedLeviProj hQP π ψ)
        (Subgroup.surjective_nestedLeviProj hQP π ψ hψ) N ↔
      IsCuspidalAlong ((Q.subgroupOf P).map π) ψ hψ ((harishChandraRes.{w} k P π hπ).obj N) := by
  rw [isCuspidalAlong_iff, isCuspidalAlong_iff]
  let e := (harishChandraResTransIso.{w} k hQP π hπ hker ψ hψ).app N
  exact ⟨fun h ↦ subsingleton_of_iso e.symm h, fun h ↦ subsingleton_of_iso e h⟩

/-- **Persistence of cuspidality down nested parabolics.** If `N` is cuspidal along `(P, π)` and
`π.ker` lies in `Q ≤ P`, then `N` is cuspidal along `(Q, Subgroup.nestedLeviProj hQP π ψ)` for every
surjective homomorphism `ψ : (Q.subgroupOf P).map π →* M`. -/
theorem IsCuspidalAlong.nested {Q P : Subgroup G} (hQP : Q ≤ P)
    {π : P →* L} {hπ : Function.Surjective π}
    (hker : ∀ u : P, u ∈ π.ker → (u : G) ∈ Q)
    (ψ : (Q.subgroupOf P).map π →* M) (hψ : Function.Surjective ψ)
    {N : Rep.{max w u v} k G} (hN : IsCuspidalAlong P π hπ N) :
    IsCuspidalAlong Q (Subgroup.nestedLeviProj hQP π ψ)
      (Subgroup.surjective_nestedLeviProj hQP π ψ hψ) N := by
  rw [isCuspidalAlong_nested_iff hQP π hπ hker ψ hψ]
  have : Subsingleton ((harishChandraRes.{w} k P π hπ).obj N) := hN
  exact IsCuspidalAlong.of_subsingleton ((Q.subgroupOf P).map π) ψ hψ _

end NestedCuspidality

end Transitivity

/-! ### Nontrivial cuspidal and non-cuspidal witnesses over `ℚ` -/

section Witnesses

private def permThreeSignProj : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* ℤˣ :=
  Equiv.Perm.sign.comp (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype

private theorem permThreeSignProj_apply (g : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :
    permThreeSignProj g = Equiv.Perm.sign (g : Equiv.Perm (Fin 3)) :=
  (rfl)

private theorem surjective_permThreeSignProj : Function.Surjective permThreeSignProj := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_top _⟩, ?_⟩
    exact Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)

private def permThreeZeroSumSubmodule : Submodule ℚ (Fin 3 → ℚ) :=
  LinearMap.ker (∑ i : Fin 3, LinearMap.proj i)

private noncomputable def permThreeStdRepresentation :
    Representation ℚ (Equiv.Perm (Fin 3)) permThreeZeroSumSubmodule where
  toFun g :=
    (LinearMap.funLeft ℚ ℚ (⇑g⁻¹)).restrict (p := permThreeZeroSumSubmodule) fun f hf ↦ by
      rw [permThreeZeroSumSubmodule, LinearMap.mem_ker] at hf ⊢
      simp only [LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.funLeft_apply] at hf ⊢
      rwa [Equiv.sum_comp g⁻¹ f]
  map_one' := by
    ext f i
    rfl
  map_mul' g₁ g₂ := by
    ext f i
    rfl

private noncomputable def permThreeStdRep : Rep ℚ (Equiv.Perm (Fin 3)) :=
  Rep.of permThreeStdRepresentation

private instance instNontrivialPermThreeStdRep : Nontrivial permThreeStdRep := by
  let v₀ : Fin 3 → ℚ := ![1, -1, 0]
  have hv₀ : v₀ ∈ permThreeZeroSumSubmodule := by
    rw [permThreeZeroSumSubmodule, LinearMap.mem_ker, LinearMap.sum_apply, Fin.sum_univ_three]
    norm_num [v₀]
  refine ⟨⟨0, ⟨v₀, hv₀⟩, fun h ↦ ?_⟩⟩
  have h0 : (0 : ℚ) = v₀ 0 := congrArg (fun x : permThreeZeroSumSubmodule ↦ x.1 0) h
  norm_num [v₀] at h0

/-- Nontrivial positive witness for `Rep.IsCuspidalAlong` over `ℚ`: along the sign projection
`Equiv.Perm (Fin 3) →* ℤˣ`, the two-dimensional standard zero-sum representation of
`Equiv.Perm (Fin 3)` over `ℚ` has no nonzero `A₃`-fixed vectors and is therefore cuspidal. -/
theorem exists_nontrivial_isCuspidalAlong :
    ∃ (P : Subgroup (Equiv.Perm (Fin 3))) (π : P →* ℤˣ) (hπ : Function.Surjective π)
      (N : Rep.{0} ℚ (Equiv.Perm (Fin 3))),
      Nontrivial N ∧ IsCuspidalAlong P π hπ N := by
  refine ⟨⊤, permThreeSignProj, surjective_permThreeSignProj, permThreeStdRep, inferInstance, ?_⟩
  rw [isCuspidalAlong_iff_forall_eq_zero]
  intro v hv
  let c : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  have hc :
      (⟨c, Subgroup.mem_top c⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ∈ permThreeSignProj.ker := by
    rw [MonoidHom.mem_ker, permThreeSignProj_apply]
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  have hvc := hv ⟨c, Subgroup.mem_top c⟩ hc
  have h0 : v.1 (c⁻¹ 0) = v.1 0 := congrArg (fun x : permThreeZeroSumSubmodule ↦ x.1 0) hvc
  have h1 : v.1 (c⁻¹ 1) = v.1 1 := congrArg (fun x : permThreeZeroSumSubmodule ↦ x.1 1) hvc
  have hc0 : c⁻¹ 0 = 2 := by decide
  have hc1 : c⁻¹ 1 = 0 := by decide
  rw [hc0] at h0
  rw [hc1] at h1
  have hsum : v.1 0 + v.1 1 + v.1 2 = 0 := by
    have hv2 : v.1 ∈ LinearMap.ker (∑ i : Fin 3, LinearMap.proj i) := v.2
    rw [LinearMap.mem_ker, LinearMap.sum_apply, Fin.sum_univ_three] at hv2
    simpa using hv2
  have hv0 : v.1 0 = 0 := by linarith
  have hv1 : v.1 1 = 0 := by linarith
  have hv2 : v.1 2 = 0 := by linarith
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- Nontrivial negative witness for `Rep.IsCuspidalAlong` over `ℚ`: along the sign projection
`Equiv.Perm (Fin 3) →* ℤˣ`, the one-dimensional trivial representation of `Equiv.Perm (Fin 3)`
over `ℚ` is nontrivial and not cuspidal. -/
theorem exists_nontrivial_not_isCuspidalAlong :
    ∃ (P : Subgroup (Equiv.Perm (Fin 3))) (π : P →* ℤˣ) (hπ : Function.Surjective π)
      (N : Rep.{0} ℚ (Equiv.Perm (Fin 3))),
      Nontrivial N ∧ ¬ IsCuspidalAlong P π hπ N := by
  refine ⟨⊤, permThreeSignProj, surjective_permThreeSignProj,
    Rep.trivial ℚ (Equiv.Perm (Fin 3)) ℚ, ⟨⟨(0 : ℚ), (1 : ℚ), zero_ne_one⟩⟩, ?_⟩
  rw [isCuspidalAlong_iff_forall_eq_zero]
  exact fun h ↦ one_ne_zero (h (1 : ℚ) fun _ _ ↦ rfl)

end Witnesses

end Rep
