module

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Instances.ZMod

import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Abelian Von Neumann Kernels and Almost Periodic Topological Groups

For a topological group $G$, the **abelian von Neumann kernel**
`TopologicalGroup.vonNeumannKernel G` is the intersection of the kernels of all continuous
circle-valued characters $\chi \in \mathrm{PontryaginDual}\ G$. A topological group $G$ satisfies
`TopologicalGroup.IsMaximallyAlmostPeriodic G` when this kernel is trivial (`⊥`), and
`TopologicalGroup.IsMinimallyAlmostPeriodic G` when it equals `⊤` (so every continuous
circle-valued character on $G$ is trivial).

Because `Circle` is commutative, every commutator lies in `TopologicalGroup.vonNeumannKernel G`,
and triviality of this kernel forces $G$ to be abelian. Accordingly, these circle-character
notions agree with classical von Neumann maximal and minimal almost periodicity (defined via all
continuous finite-dimensional unitary representations) for **abelian** topological groups; canonical
`[CommGroup G]` / `[AddCommGroup G]` entry points are provided in `namespace PaperLib`
(`PaperLib.TopologicalGroup.*` and `PaperLib.TopologicalAddGroup.*`), alongside the general
character-separation API in `TopologicalGroup` and `TopologicalAddGroup`.

Using Comfort–Ross character separation (`PaperLib.Topology.Algebra.Group.ComfortRoss`) and
divisibility of $\mathbb{R}/\mathbb{Z}$ (`PaperLib.Topology.Algebra.Group.BohrTopology`), this
module establishes the permanence theory for circle-character maximal and minimal almost
periodicity (both multiplicative and additive), proves that every bounded-exponent abelian
topological group is maximally almost periodic if and only if its finite-index open subgroups
intersect trivially, and provides nontrivial positive and negative witnesses under standard Lean
axioms.

## Main declarations

* `TopologicalGroup.vonNeumannKernel`, `TopologicalGroup.vonNeumannKernel_def`,
  `TopologicalGroup.mem_vonNeumannKernel_iff`, `TopologicalGroup.instNormalVonNeumannKernel`,
  `TopologicalGroup.vonNeumannKernel_normal`, `TopologicalGroup.isClosed_vonNeumannKernel`:
  the abelian von Neumann kernel as a closed normal subgroup, and additive counterparts in
  `TopologicalAddGroup`.
* `TopologicalGroup.IsMaximallyAlmostPeriodic`, `TopologicalGroup.isMaximallyAlmostPeriodic_def`,
  `TopologicalGroup.isMaximallyAlmostPeriodic_iff`,
  `TopologicalGroup.isMaximallyAlmostPeriodic_iff_forall_ne_one`,
  `TopologicalGroup.isMaximallyAlmostPeriodic_iff_separatesPoints`,
  `TopologicalGroup.IsMaximallyAlmostPeriodic.t2Space`,
  `TopologicalGroup.IsMaximallyAlmostPeriodic.of_continuous_injective`,
  `TopologicalGroup.IsMaximallyAlmostPeriodic.subgroup`,
  `TopologicalGroup.IsMaximallyAlmostPeriodic.of_le`,
  `TopologicalGroup.isMaximallyAlmostPeriodic_of_isPrecompact_t2`,
  `TopologicalGroup.isMaximallyAlmostPeriodic_pi`,
  `TopologicalGroup.isMaximallyAlmostPeriodic_pi_iff`:
  characterizations and permanence of circle-character maximal almost periodicity (with additive
  counterparts in `TopologicalAddGroup`, including `G →ₜ+ Additive Circle` and `G →ₜ+ UnitAddCircle`
  variants).
* `TopologicalGroup.IsMinimallyAlmostPeriodic`, `TopologicalGroup.isMinimallyAlmostPeriodic_def`,
  `TopologicalGroup.isMinimallyAlmostPeriodic_iff`,
  `TopologicalGroup.isMinimallyAlmostPeriodic_iff_forall_eq_one`,
  `TopologicalGroup.isMinimallyAlmostPeriodic_iff_subsingleton_pontryaginDual`,
  `TopologicalGroup.IsMinimallyAlmostPeriodic.of_continuous_surjective`,
  `TopologicalGroup.IsMinimallyAlmostPeriodic.quotient`,
  `TopologicalGroup.IsMinimallyAlmostPeriodic.of_le`,
  `TopologicalGroup.isMinimallyAlmostPeriodic_top`,
  `TopologicalGroup.not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic`,
  `TopologicalGroup.not_isMaximallyAlmostPeriodic_top`:
  circle-character minimal almost periodicity, indiscrete groups, and additive counterparts in
  `TopologicalAddGroup`.
* `TopologicalAddGroup.isMaximallyAlmostPeriodic_of_iInf_openAddSubgroup_eq_bot`,
  `TopologicalAddGroup.isMaximallyAlmostPeriodic_iff_iInf_finiteIndex_openAddSubgroup_eq_bot`:
  open-subgroup and finite-index open-subgroup characterization of maximal almost periodicity for
  bounded-exponent abelian topological groups.
* `PaperLib.TopologicalGroup.vonNeumannKernel`,
  `PaperLib.TopologicalGroup.IsMaximallyAlmostPeriodic`,
  `PaperLib.TopologicalGroup.IsMinimallyAlmostPeriodic`,
  `PaperLib.TopologicalGroup.commutator_mem_vonNeumannKernel`,
  `PaperLib.TopologicalGroup.IsMaximallyAlmostPeriodic.mul_comm`, and additive counterparts in
  `PaperLib.TopologicalAddGroup`: canonical abelian-restricted API and commutator obstructions.
* Nontrivial positive and negative witnesses on `Circle`, `UnitAddCircle`, `ZMod p`, `Bohr G`, and
  indiscrete `Multiplicative (ZMod 2)` and `ZMod 2`.
-/

public section

open Filter Function Set Topology

/-! ### Von Neumann Kernel and Almost Periodic Multiplicative Groups -/

namespace TopologicalGroup

section VonNeumannKernel

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The **abelian von Neumann kernel** of a topological group `G`: the intersection of the kernels
of all continuous 1-dimensional circle-valued characters `χ : PontryaginDual G`. For abelian
topological groups (`[CommGroup G]`), this coincides with the classical von Neumann kernel. -/
@[expose] noncomputable def vonNeumannKernel : Subgroup G :=
  ⨅ χ : PontryaginDual G, (χ : G →* Circle).ker

/-- Definitional unfolding of `TopologicalGroup.vonNeumannKernel`. -/
theorem vonNeumannKernel_def :
    vonNeumannKernel G = ⨅ χ : PontryaginDual G, (χ : G →* Circle).ker := rfl

variable {G}

/-- Membership in `vonNeumannKernel G` holds if and only if every continuous character
`χ : PontryaginDual G` vanishes at `g`. -/
theorem mem_vonNeumannKernel_iff {g : G} :
    g ∈ vonNeumannKernel G ↔ ∀ χ : PontryaginDual G, χ g = 1 := by
  simp [vonNeumannKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- Membership in `vonNeumannKernel G` in terms of `G →ₜ* Circle`. -/
theorem mem_vonNeumannKernel_iff_continuousMonoidHom {g : G} :
    g ∈ vonNeumannKernel G ↔ ∀ χ : G →ₜ* Circle, χ g = 1 :=
  mem_vonNeumannKernel_iff

variable (G)

/-- The von Neumann kernel of any topological group is a normal subgroup. -/
instance instNormalVonNeumannKernel : (vonNeumannKernel G).Normal := by
  rw [vonNeumannKernel_def]
  exact Subgroup.normal_iInf_normal fun χ : PontryaginDual G ↦
    (χ : G →* Circle).normal_ker

/-- The von Neumann kernel of any topological group is a normal subgroup. -/
theorem vonNeumannKernel_normal : (vonNeumannKernel G).Normal :=
  inferInstance

/-- The von Neumann kernel of any group equipped with a topology is closed. -/
theorem isClosed_vonNeumannKernel : IsClosed (vonNeumannKernel G : Set G) := by
  have hEq : (vonNeumannKernel G : Set G) = ⋂ χ : PontryaginDual G, χ ⁻¹' ({1} : Set Circle) := by
    ext g
    simp only [SetLike.mem_coe, mem_vonNeumannKernel_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hEq]
  exact isClosed_iInter fun χ ↦ isClosed_singleton.preimage (map_continuous χ)

end VonNeumannKernel

section AlmostPeriodicPredicates

/-- A topological group `G` is **maximally almost periodic** (with respect to continuous
circle-valued characters) if its von Neumann kernel is trivial (`⊥`). -/
class IsMaximallyAlmostPeriodic (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  /-- The von Neumann kernel of `G` is trivial. -/
  vonNeumannKernel_eq_bot : vonNeumannKernel G = ⊥

/-- Definitional characterization of `TopologicalGroup.IsMaximallyAlmostPeriodic`. -/
theorem isMaximallyAlmostPeriodic_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsMaximallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊥ :=
  ⟨fun h ↦ h.vonNeumannKernel_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `TopologicalGroup.IsMaximallyAlmostPeriodic`. -/
@[simp, grind =]
theorem isMaximallyAlmostPeriodic_iff {G : Type*} [Group G] [TopologicalSpace G] :
    IsMaximallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊥ :=
  isMaximallyAlmostPeriodic_def G

/-- A topological group `G` is **minimally almost periodic** (with respect to continuous
circle-valued characters) if its von Neumann kernel is the whole group (`⊤`). -/
class IsMinimallyAlmostPeriodic (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  /-- The von Neumann kernel of `G` is the whole group. -/
  vonNeumannKernel_eq_top : vonNeumannKernel G = ⊤

/-- Definitional characterization of `TopologicalGroup.IsMinimallyAlmostPeriodic`. -/
theorem isMinimallyAlmostPeriodic_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsMinimallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊤ :=
  ⟨fun h ↦ h.vonNeumannKernel_eq_top, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `TopologicalGroup.IsMinimallyAlmostPeriodic`. -/
@[simp, grind =]
theorem isMinimallyAlmostPeriodic_iff {G : Type*} [Group G] [TopologicalSpace G] :
    IsMinimallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊤ :=
  isMinimallyAlmostPeriodic_def G

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- A group `G` is maximally almost periodic iff every non-identity element admits a continuous
character `χ : G →ₜ* Circle` with `χ g ≠ 1`. -/
theorem isMaximallyAlmostPeriodic_iff_forall_ne_one :
    IsMaximallyAlmostPeriodic G ↔ ∀ g : G, g ≠ 1 → ∃ χ : G →ₜ* Circle, χ g ≠ 1 := by
  rw [isMaximallyAlmostPeriodic_iff, eq_bot_iff]
  constructor
  · intro hle g hg
    by_contra hall
    push Not at hall
    exact hg (Subgroup.mem_bot.mp (hle (mem_vonNeumannKernel_iff_continuousMonoidHom.mpr hall)))
  · intro hsep g hg
    by_contra hg1
    obtain ⟨χ, hχ⟩ := hsep g (Subgroup.mem_bot.not.mp hg1)
    exact hχ (mem_vonNeumannKernel_iff_continuousMonoidHom.mp hg χ)

/-- A group `G` is maximally almost periodic iff continuous circle-valued characters separate
distinct points of `G`. -/
theorem isMaximallyAlmostPeriodic_iff_separatesPoints :
    IsMaximallyAlmostPeriodic G ↔ ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_one]
  constructor
  · intro h x y hxy
    obtain ⟨χ, hχ⟩ := h (x * y⁻¹) (mul_inv_eq_one.not.mpr hxy)
    exact ⟨χ, fun heq ↦ hχ (by rw [map_mul, map_inv, heq, mul_inv_cancel])⟩
  · intro h g hg
    obtain ⟨χ, hχ⟩ := h g 1 hg
    exact ⟨χ, by simpa [map_one] using hχ⟩

/-- Pulling back a continuous character along `f : H →ₜ* G` shows that `vonNeumannKernel H`
maps into `vonNeumannKernel G` (equivalently, `vonNeumannKernel H ≤ (vonNeumannKernel G).comap f`).
-/
theorem vonNeumannKernel_le_comap (f : H →ₜ* G) :
    vonNeumannKernel H ≤ (vonNeumannKernel G).comap (f : H →* G) := fun h hh ↦ by
  rw [Subgroup.mem_comap, mem_vonNeumannKernel_iff]
  intro χ
  exact mem_vonNeumannKernel_iff_continuousMonoidHom.mp hh (χ.comp f)

/-- Every continuous homomorphism `f : H →ₜ* G` maps `vonNeumannKernel H` into
`vonNeumannKernel G`. -/
theorem map_vonNeumannKernel_le (f : H →ₜ* G) :
    (vonNeumannKernel H).map (f : H →* G) ≤ vonNeumannKernel G :=
  Subgroup.map_le_iff_le_comap.mpr (vonNeumannKernel_le_comap f)

/-- Maximal almost periodicity pulls back along any continuous injective homomorphism
`f : H →ₜ* G`. -/
theorem IsMaximallyAlmostPeriodic.of_continuous_injective (f : H →ₜ* G)
    (hf : Function.Injective f) (hG : IsMaximallyAlmostPeriodic G) :
    IsMaximallyAlmostPeriodic H := by
  rw [isMaximallyAlmostPeriodic_iff, eq_bot_iff]
  intro h hh
  have hmem : f h ∈ vonNeumannKernel G := vonNeumannKernel_le_comap f hh
  rw [hG.vonNeumannKernel_eq_bot, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (hf (hmem.trans (map_one f).symm))

/-- Every subgroup of a maximally almost periodic topological group is maximally almost periodic. -/
theorem IsMaximallyAlmostPeriodic.subgroup (S : Subgroup G) (hG : IsMaximallyAlmostPeriodic G) :
    IsMaximallyAlmostPeriodic S :=
  hG.of_continuous_injective ⟨S.subtype, continuous_subtype_val⟩ S.subtype_injective

/-- Binary product of maximally almost periodic groups. -/
theorem isMaximallyAlmostPeriodic_prod (hG : IsMaximallyAlmostPeriodic G)
    (hH : IsMaximallyAlmostPeriodic H) : IsMaximallyAlmostPeriodic (G × H) := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_one]
  intro p hp
  by_cases hp1 : p.1 ≠ 1
  · obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_forall_ne_one.mp hG p.1 hp1
    exact ⟨χ.comp (ContinuousMonoidHom.fst G H), hχ⟩
  · have hp2 : p.2 ≠ 1 := fun h2 ↦ hp (Prod.ext (not_ne_iff.mp hp1) h2)
    obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_forall_ne_one.mp hH p.2 hp2
    exact ⟨χ.comp (ContinuousMonoidHom.snd G H), hχ⟩

/-- A group `G` is minimally almost periodic iff every continuous character `G →ₜ* Circle` is
identically `1`. -/
theorem isMinimallyAlmostPeriodic_iff_forall_eq_one :
    IsMinimallyAlmostPeriodic G ↔ ∀ (χ : G →ₜ* Circle) (g : G), χ g = 1 := by
  rw [isMinimallyAlmostPeriodic_iff, eq_top_iff]
  exact ⟨fun h χ g ↦ mem_vonNeumannKernel_iff_continuousMonoidHom.mp (h trivial) χ,
    fun h g _ ↦ mem_vonNeumannKernel_iff_continuousMonoidHom.mpr fun χ ↦ h χ g⟩

/-- A group `G` is minimally almost periodic iff its Pontryagin dual is subsingleton. -/
theorem isMinimallyAlmostPeriodic_iff_subsingleton_pontryaginDual :
    IsMinimallyAlmostPeriodic G ↔ Subsingleton (PontryaginDual G) := by
  rw [isMinimallyAlmostPeriodic_iff_forall_eq_one, subsingleton_iff]
  constructor
  · intro h χ ψ
    ext g
    exact congrArg Subtype.val ((h χ g).trans (h ψ g).symm)
  · intro h χ g
    have h1 : (χ : PontryaginDual G) = 1 := h χ 1
    simpa using DFunLike.congr_fun h1 g

/-- Minimal almost periodicity pushes forward along continuous surjective homomorphisms. -/
theorem IsMinimallyAlmostPeriodic.of_continuous_surjective (f : H →ₜ* G)
    (hf : Function.Surjective f) (hH : IsMinimallyAlmostPeriodic H) :
    IsMinimallyAlmostPeriodic G := by
  rw [isMinimallyAlmostPeriodic_iff, eq_top_iff]
  intro g _
  obtain ⟨h, rfl⟩ := hf g
  have hh : h ∈ vonNeumannKernel H := hH.vonNeumannKernel_eq_top.symm ▸ Subgroup.mem_top h
  exact map_vonNeumannKernel_le f ⟨h, hh, rfl⟩

/-- Every quotient of a minimally almost periodic topological group is minimally almost periodic. -/
theorem IsMinimallyAlmostPeriodic.quotient (N : Subgroup G) [N.Normal]
    (hG : IsMinimallyAlmostPeriodic G) : IsMinimallyAlmostPeriodic (G ⧸ N) :=
  hG.of_continuous_surjective ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
    (QuotientGroup.mk'_surjective N)

/-- No nontrivial group can be both minimally and maximally almost periodic. -/
theorem not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic [Nontrivial G]
    (hmin : IsMinimallyAlmostPeriodic G) : ¬ IsMaximallyAlmostPeriodic G := by
  intro hmax
  have htop_bot : (⊤ : Subgroup G) = ⊥ :=
    hmin.vonNeumannKernel_eq_top.symm.trans hmax.vonNeumannKernel_eq_bot
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top g))

end AlmostPeriodicPredicates

section AlmostPeriodicConstructions

/-- Every maximally almost periodic topological group is Hausdorff (`T2Space`), since the canonical
evaluation map into `PontryaginDual G → Circle` is continuous and injective. -/
theorem IsMaximallyAlmostPeriodic.t2Space (G : Type*) [Group G] [TopologicalSpace G]
    [hG : IsMaximallyAlmostPeriodic G] : T2Space G := by
  let Φ : G → (PontryaginDual G → Circle) := fun g χ ↦ χ g
  have hΦ_cont : Continuous Φ := continuous_pi fun χ ↦ map_continuous χ
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_separatesPoints.mp hG x y hne
    exact hχ (congrFun hxy χ)
  exact T2Space.of_injective_continuous hΦ_inj hΦ_cont

/-- Monotonicity of the von Neumann kernel under refinement of topologies: a finer topology
(`t₁ ≤ t₂`) admits more continuous characters and therefore has a smaller von Neumann kernel. -/
theorem vonNeumannKernel_mono {G : Type*} [Group G] {t₁ t₂ : TopologicalSpace G} (hle : t₁ ≤ t₂) :
    @vonNeumannKernel G _ t₁ ≤ @vonNeumannKernel G _ t₂ := by
  intro g hg
  rw [@mem_vonNeumannKernel_iff_continuousMonoidHom G _ t₁] at hg
  rw [@mem_vonNeumannKernel_iff_continuousMonoidHom G _ t₂]
  intro χ
  let f : G →* Circle := @ContinuousMonoidHom.toMonoidHom G Circle _ _ t₂ _ χ
  have hχ₂ : @Continuous G Circle t₂ _ f :=
    @ContinuousMonoidHom.continuous_toFun G Circle _ _ t₂ _ χ
  have hcont₁ : @Continuous G Circle t₁ _ f :=
    (@continuous_def G Circle t₁ _).mpr fun U hUo ↦
      hle _ ((@continuous_def G Circle t₂ _).mp hχ₂ U hUo)
  let χ₁ : @ContinuousMonoidHom G Circle _ _ t₁ _ :=
    @ContinuousMonoidHom.mk G Circle _ _ t₁ _ f hcont₁
  exact hg χ₁

/-- Maximal almost periodicity passes to finer topologies: if `t₁ ≤ t₂` and `(G, t₂)` is
maximally almost periodic, then `(G, t₁)` is maximally almost periodic. -/
theorem IsMaximallyAlmostPeriodic.of_le {G : Type*} [Group G] {t₁ t₂ : TopologicalSpace G}
    (hle : t₁ ≤ t₂) (h₂ : @IsMaximallyAlmostPeriodic G _ t₂) :
    @IsMaximallyAlmostPeriodic G _ t₁ := by
  rw [@isMaximallyAlmostPeriodic_iff G _ t₁, eq_bot_iff]
  exact (vonNeumannKernel_mono hle).trans (le_of_eq h₂.vonNeumannKernel_eq_bot)

/-- Every precompact Hausdorff abelian topological group is maximally almost periodic, by
Comfort–Ross character separation. -/
theorem isMaximallyAlmostPeriodic_of_isPrecompact_t2 {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [IsPrecompact G] : IsMaximallyAlmostPeriodic G :=
  isMaximallyAlmostPeriodic_iff_separatesPoints.mpr fun _ _ hxy ↦
    exists_character_apply_ne_of_isPrecompact hxy

/-- An arbitrary Cartesian product of maximally almost periodic groups is maximally almost
periodic. -/
theorem isMaximallyAlmostPeriodic_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsMaximallyAlmostPeriodic (G i)) :
    IsMaximallyAlmostPeriodic (∀ i, G i) := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_one]
  intro x hx
  have hex : ∃ i, x i ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_forall_ne_one.mp (hG i) (x i) hi
  let proj : (∀ j, G j) →ₜ* G i := ⟨Pi.evalMonoidHom G i, continuous_apply i⟩
  exact ⟨χ.comp proj, hχ⟩

/-- An arbitrary Cartesian product `∀ i, G i` is maximally almost periodic if and only if each
factor `G i` is maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_pi_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] :
    IsMaximallyAlmostPeriodic (∀ i, G i) ↔ ∀ i, IsMaximallyAlmostPeriodic (G i) := by
  classical
  refine ⟨fun h i ↦ ?_, isMaximallyAlmostPeriodic_pi⟩
  let ιHom : G i →ₜ* (∀ j, G j) :=
    { toFun := Pi.mulSingle i
      map_one' := Pi.mulSingle_one i
      map_mul' := Pi.mulSingle_mul i
      continuous_toFun := continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using continuous_id'
        · simp [hj, continuous_const] }
  exact h.of_continuous_injective ιHom (Pi.mulSingle_injective i)

/-- Minimal almost periodicity passes to coarser topologies: if `t₁ ≤ t₂` and `(G, t₁)` is
minimally almost periodic, then `(G, t₂)` is minimally almost periodic. -/
theorem IsMinimallyAlmostPeriodic.of_le {G : Type*} [Group G] {t₁ t₂ : TopologicalSpace G}
    (hle : t₁ ≤ t₂) (h₁ : @IsMinimallyAlmostPeriodic G _ t₁) :
    @IsMinimallyAlmostPeriodic G _ t₂ := by
  rw [@isMinimallyAlmostPeriodic_iff G _ t₂, eq_top_iff]
  exact (le_of_eq h₁.vonNeumannKernel_eq_top.symm).trans (vonNeumannKernel_mono hle)

/-- Every group equipped with the indiscrete topology `⊤` is minimally almost periodic. -/
theorem isMinimallyAlmostPeriodic_top (G : Type*) [Group G] :
    @IsMinimallyAlmostPeriodic G _ ⊤ := by
  rw [@isMinimallyAlmostPeriodic_iff_forall_eq_one G _ ⊤]
  intro χ g
  have hcont : @Continuous G Circle (⊤ : TopologicalSpace G) _ χ := map_continuous χ
  have hnhds : @nhds G (⊤ : TopologicalSpace G) g = ⊤ := @nhds_top G g
  have ht : Tendsto χ ⊤ (𝓝 (χ g)) :=
    hnhds ▸ @Continuous.tendsto G Circle (⊤ : TopologicalSpace G) _ χ hcont g
  have hp : Tendsto χ (pure (1 : G)) (𝓝 (χ g)) := ht.mono_left le_top
  exact (tendsto_nhds_unique hp (tendsto_pure_nhds χ (1 : G))).trans (map_one χ)

/-- No nontrivial group equipped with the indiscrete topology `⊤` is maximally almost periodic. -/
theorem not_isMaximallyAlmostPeriodic_top (G : Type*) [Group G] [Nontrivial G] :
    ¬ @IsMaximallyAlmostPeriodic G _ ⊤ :=
  @not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic G _ ⊤ _
    (isMinimallyAlmostPeriodic_top G)

end AlmostPeriodicConstructions

end TopologicalGroup

/-! ### Additive Von Neumann Kernel and Almost Periodic Additive Groups -/

namespace TopologicalAddGroup

section AdditiveEquivs

private def mulCharToAddCircleChar {G : Type*} [AddGroup G] [TopologicalSpace G]
    (χ : Multiplicative G →ₜ* Circle) : G →ₜ+ Additive Circle where
  toFun g := Additive.ofMul (χ (Multiplicative.ofAdd g))
  map_zero' := by simp [map_one]
  map_add' x y := by rw [ofAdd_add, map_mul]; rfl
  continuous_toFun := continuous_ofMul.comp (χ.continuous.comp continuous_ofAdd)

private def addCircleCharToMulChar {G : Type*} [AddGroup G] [TopologicalSpace G]
    (φ : G →ₜ+ Additive Circle) : Multiplicative G →ₜ* Circle where
  toFun x := Additive.toMul (φ (Multiplicative.toAdd x))
  map_one' := by simp [map_zero]
  map_mul' x y := by rw [toAdd_mul, map_add]; rfl
  continuous_toFun := continuous_toMul.comp (φ.continuous.comp continuous_toAdd)

private noncomputable def unitAddCircleCharToAddCircleChar {G : Type*} [AddGroup G]
    [TopologicalSpace G] (ψ : G →ₜ+ UnitAddCircle) : G →ₜ+ Additive Circle where
  toFun g := unitAddCircleEquivAdditiveCircle (ψ g)
  map_zero' := by simp [map_zero]
  map_add' x y := by simp [map_add]
  continuous_toFun := unitAddCircleEquivAdditiveCircle.continuous.comp ψ.continuous

@[simp]
private lemma unitAddCircleCharToAddCircleChar_apply {G : Type*} [AddGroup G]
    [TopologicalSpace G] (ψ : G →ₜ+ UnitAddCircle) (g : G) :
    unitAddCircleCharToAddCircleChar ψ g = unitAddCircleEquivAdditiveCircle (ψ g) :=
  rfl

private noncomputable def addCircleCharToUnitAddCircleChar {G : Type*} [AddGroup G]
    [TopologicalSpace G] (φ : G →ₜ+ Additive Circle) : G →ₜ+ UnitAddCircle where
  toFun g := unitAddCircleEquivAdditiveCircle.symm (φ g)
  map_zero' := by simp [map_zero]
  map_add' x y := by simp [map_add]
  continuous_toFun := unitAddCircleEquivAdditiveCircle.symm.continuous.comp φ.continuous

@[simp]
private lemma addCircleCharToUnitAddCircleChar_apply {G : Type*} [AddGroup G]
    [TopologicalSpace G] (φ : G →ₜ+ Additive Circle) (g : G) :
    addCircleCharToUnitAddCircleChar φ g = unitAddCircleEquivAdditiveCircle.symm (φ g) :=
  rfl

private def mulHomToAdditive {G H : Type*} [AddGroup G] [TopologicalSpace G]
    [AddGroup H] [TopologicalSpace H] (f : G →ₜ+ H) : Multiplicative G →ₜ* Multiplicative H where
  toFun x := Multiplicative.ofAdd (f (Multiplicative.toAdd x))
  map_one' := by simp [map_zero]
  map_mul' x y := by rw [toAdd_mul, map_add, ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp (f.continuous.comp continuous_toAdd)

end AdditiveEquivs

section VonNeumannKernel

variable (G : Type*) [AddGroup G] [TopologicalSpace G]

/-- The additive **von Neumann kernel** of a topological additive group `G`, defined as the
additive subgroup corresponding to `TopologicalGroup.vonNeumannKernel (Multiplicative G)`. -/
@[expose] noncomputable def vonNeumannKernel : AddSubgroup G :=
  (TopologicalGroup.vonNeumannKernel (Multiplicative G)).toAddSubgroup

/-- Definitional unfolding of `TopologicalAddGroup.vonNeumannKernel`. -/
theorem vonNeumannKernel_def :
    vonNeumannKernel G = (TopologicalGroup.vonNeumannKernel (Multiplicative G)).toAddSubgroup :=
  rfl

variable {G}

/-- Membership in `TopologicalAddGroup.vonNeumannKernel G` in terms of
`PontryaginDual (Multiplicative G)`. -/
@[simp, grind =]
theorem mem_vonNeumannKernel_iff {g : G} :
    g ∈ vonNeumannKernel G ↔
      ∀ χ : PontryaginDual (Multiplicative G), χ (Multiplicative.ofAdd g) = 1 :=
  @TopologicalGroup.mem_vonNeumannKernel_iff (Multiplicative G) _ _ (Multiplicative.ofAdd g)

/-- Membership in `TopologicalAddGroup.vonNeumannKernel G` in terms of
`Multiplicative G →ₜ* Circle`. -/
theorem mem_vonNeumannKernel_iff_continuousMonoidHom {g : G} :
    g ∈ vonNeumannKernel G ↔
      ∀ χ : Multiplicative G →ₜ* Circle, χ (Multiplicative.ofAdd g) = 1 :=
  mem_vonNeumannKernel_iff

/-- Membership in `TopologicalAddGroup.vonNeumannKernel G` in terms of continuous additive
homomorphisms `G →ₜ+ Additive Circle`. -/
theorem mem_vonNeumannKernel_iff_additiveCircle {g : G} :
    g ∈ vonNeumannKernel G ↔ ∀ χ : G →ₜ+ Additive Circle, χ g = 0 := by
  rw [mem_vonNeumannKernel_iff_continuousMonoidHom]
  constructor
  · intro h χ
    exact Additive.toMul.injective (h (addCircleCharToMulChar χ))
  · intro h χ
    exact h (mulCharToAddCircleChar χ)

/-- Membership in `TopologicalAddGroup.vonNeumannKernel G` in terms of continuous additive
homomorphisms `G →ₜ+ UnitAddCircle`. -/
theorem mem_vonNeumannKernel_iff_unitAddCircle {g : G} :
    g ∈ vonNeumannKernel G ↔ ∀ χ : G →ₜ+ UnitAddCircle, χ g = 0 := by
  rw [mem_vonNeumannKernel_iff_additiveCircle]
  constructor
  · intro h ψ
    exact unitAddCircleEquivAdditiveCircle.injective
      ((h (unitAddCircleCharToAddCircleChar ψ)).trans
        (map_zero unitAddCircleEquivAdditiveCircle).symm)
  · intro h φ
    exact unitAddCircleEquivAdditiveCircle.symm.injective
      ((h (addCircleCharToUnitAddCircleChar φ)).trans
        (map_zero unitAddCircleEquivAdditiveCircle.symm).symm)

variable (G)

/-- The additive von Neumann kernel of any topological additive group is normal. -/
instance instNormalVonNeumannKernel : (vonNeumannKernel G).Normal := by
  have hnorm := TopologicalGroup.vonNeumannKernel_normal (Multiplicative G)
  refine ⟨fun n hn g ↦ ?_⟩
  exact hnorm.conj_mem (Multiplicative.ofAdd n) hn (Multiplicative.ofAdd g)

/-- The additive von Neumann kernel of any topological additive group is normal. -/
theorem vonNeumannKernel_normal : (vonNeumannKernel G).Normal :=
  inferInstance

/-- The additive von Neumann kernel of any additive group equipped with a topology is closed. -/
theorem isClosed_vonNeumannKernel : IsClosed (vonNeumannKernel G : Set G) :=
  TopologicalGroup.isClosed_vonNeumannKernel (Multiplicative G)

end VonNeumannKernel

section AlmostPeriodicPredicates

/-- A topological additive group `G` is **maximally almost periodic** if its additive von Neumann
kernel is trivial (`⊥`). -/
class IsMaximallyAlmostPeriodic (G : Type*) [AddGroup G] [TopologicalSpace G] : Prop where
  /-- The additive von Neumann kernel of `G` is trivial. -/
  vonNeumannKernel_eq_bot : vonNeumannKernel G = ⊥

/-- Definitional characterization of `TopologicalAddGroup.IsMaximallyAlmostPeriodic`. -/
theorem isMaximallyAlmostPeriodic_def (G : Type*) [AddGroup G] [TopologicalSpace G] :
    IsMaximallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊥ :=
  ⟨fun h ↦ h.vonNeumannKernel_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `TopologicalAddGroup.IsMaximallyAlmostPeriodic`. -/
@[simp, grind =]
theorem isMaximallyAlmostPeriodic_iff {G : Type*} [AddGroup G] [TopologicalSpace G] :
    IsMaximallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊥ :=
  isMaximallyAlmostPeriodic_def G

/-- Equivalence between additive maximal almost periodicity of `G` and multiplicative maximal
almost periodicity of `Multiplicative G`. -/
theorem isMaximallyAlmostPeriodic_iff_multiplicative {G : Type*} [AddGroup G]
    [TopologicalSpace G] :
    IsMaximallyAlmostPeriodic G ↔
      TopologicalGroup.IsMaximallyAlmostPeriodic (Multiplicative G) := by
  rw [isMaximallyAlmostPeriodic_iff, TopologicalGroup.isMaximallyAlmostPeriodic_iff,
    Subgroup.ext_iff, AddSubgroup.ext_iff]
  simp only [mem_vonNeumannKernel_iff, TopologicalGroup.mem_vonNeumannKernel_iff,
    AddSubgroup.mem_bot, Subgroup.mem_bot, Multiplicative.forall]
  rfl

/-- A topological additive group `G` is **minimally almost periodic** if its additive von Neumann
kernel is the whole group (`⊤`). -/
class IsMinimallyAlmostPeriodic (G : Type*) [AddGroup G] [TopologicalSpace G] : Prop where
  /-- The additive von Neumann kernel of `G` is the whole group. -/
  vonNeumannKernel_eq_top : vonNeumannKernel G = ⊤

/-- Definitional characterization of `TopologicalAddGroup.IsMinimallyAlmostPeriodic`. -/
theorem isMinimallyAlmostPeriodic_def (G : Type*) [AddGroup G] [TopologicalSpace G] :
    IsMinimallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊤ :=
  ⟨fun h ↦ h.vonNeumannKernel_eq_top, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `TopologicalAddGroup.IsMinimallyAlmostPeriodic`. -/
@[simp, grind =]
theorem isMinimallyAlmostPeriodic_iff {G : Type*} [AddGroup G] [TopologicalSpace G] :
    IsMinimallyAlmostPeriodic G ↔ vonNeumannKernel G = ⊤ :=
  isMinimallyAlmostPeriodic_def G

/-- Equivalence between additive minimal almost periodicity of `G` and multiplicative minimal
almost periodicity of `Multiplicative G`. -/
theorem isMinimallyAlmostPeriodic_iff_multiplicative {G : Type*} [AddGroup G]
    [TopologicalSpace G] :
    IsMinimallyAlmostPeriodic G ↔
      TopologicalGroup.IsMinimallyAlmostPeriodic (Multiplicative G) := by
  rw [isMinimallyAlmostPeriodic_iff, TopologicalGroup.isMinimallyAlmostPeriodic_iff,
    Subgroup.ext_iff, AddSubgroup.ext_iff]
  simp only [mem_vonNeumannKernel_iff, TopologicalGroup.mem_vonNeumannKernel_iff,
    AddSubgroup.mem_top, Subgroup.mem_top, Multiplicative.forall]

variable {G H : Type*} [AddGroup G] [TopologicalSpace G] [AddGroup H] [TopologicalSpace H]

/-- An additive group `G` is maximally almost periodic iff every nonzero element `g : G` admits
`χ : Multiplicative G →ₜ* Circle` with `χ (Multiplicative.ofAdd g) ≠ 1`. -/
theorem isMaximallyAlmostPeriodic_iff_forall_ne_zero :
    IsMaximallyAlmostPeriodic G ↔
      ∀ g : G, g ≠ 0 → ∃ χ : Multiplicative G →ₜ* Circle, χ (Multiplicative.ofAdd g) ≠ 1 := by
  rw [isMaximallyAlmostPeriodic_iff_multiplicative,
    TopologicalGroup.isMaximallyAlmostPeriodic_iff_forall_ne_one]
  exact ⟨fun h g hg ↦ h (Multiplicative.ofAdd g) (by simpa using hg),
    fun h g hg ↦ h (Multiplicative.toAdd g) (by simpa using hg)⟩

/-- An additive group `G` is maximally almost periodic iff every nonzero element admits a
continuous additive character `G →ₜ+ Additive Circle` not vanishing at it. -/
theorem isMaximallyAlmostPeriodic_iff_forall_ne_zero_additiveCircle :
    IsMaximallyAlmostPeriodic G ↔ ∀ g : G, g ≠ 0 → ∃ χ : G →ₜ+ Additive Circle, χ g ≠ 0 := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_zero]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := h g hg
    exact ⟨mulCharToAddCircleChar χ, hχ⟩
  · obtain ⟨χ, hχ⟩ := h g hg
    exact ⟨addCircleCharToMulChar χ, hχ⟩

/-- An additive group `G` is maximally almost periodic iff every nonzero element admits a
continuous additive character `G →ₜ+ UnitAddCircle` not vanishing at it. -/
theorem isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle :
    IsMaximallyAlmostPeriodic G ↔ ∀ g : G, g ≠ 0 → ∃ χ : G →ₜ+ UnitAddCircle, χ g ≠ 0 := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_zero_additiveCircle]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := h g hg
    refine ⟨addCircleCharToUnitAddCircleChar φ, fun h0 ↦ hφ ?_⟩
    exact unitAddCircleEquivAdditiveCircle.symm.injective
      (h0.trans (map_zero unitAddCircleEquivAdditiveCircle.symm).symm)
  · obtain ⟨ψ, hψ⟩ := h g hg
    refine ⟨unitAddCircleCharToAddCircleChar ψ, fun h0 ↦ hψ ?_⟩
    exact unitAddCircleEquivAdditiveCircle.injective
      (h0.trans (map_zero unitAddCircleEquivAdditiveCircle).symm)

/-- An additive group `G` is maximally almost periodic iff `Multiplicative G →ₜ* Circle` separates
distinct points of `G`. -/
theorem isMaximallyAlmostPeriodic_iff_separatesPoints :
    IsMaximallyAlmostPeriodic G ↔
      ∀ x y : G, x ≠ y → ∃ χ : Multiplicative G →ₜ* Circle,
        χ (Multiplicative.ofAdd x) ≠ χ (Multiplicative.ofAdd y) := by
  rw [isMaximallyAlmostPeriodic_iff_multiplicative,
    TopologicalGroup.isMaximallyAlmostPeriodic_iff_separatesPoints]
  exact ⟨fun h x y hxy ↦ h (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) (by simpa using hxy),
    fun h x y hxy ↦ h (Multiplicative.toAdd x) (Multiplicative.toAdd y) (by simpa using hxy)⟩

/-- An additive group `G` is maximally almost periodic iff `G →ₜ+ Additive Circle` separates
distinct points of `G`. -/
theorem isMaximallyAlmostPeriodic_iff_separatesPoints_additiveCircle :
    IsMaximallyAlmostPeriodic G ↔
      ∀ x y : G, x ≠ y → ∃ χ : G →ₜ+ Additive Circle, χ x ≠ χ y := by
  rw [isMaximallyAlmostPeriodic_iff_separatesPoints]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := h x y hxy
    exact ⟨mulCharToAddCircleChar χ, hχ⟩
  · obtain ⟨χ, hχ⟩ := h x y hxy
    exact ⟨addCircleCharToMulChar χ, hχ⟩

/-- An additive group `G` is maximally almost periodic iff `G →ₜ+ UnitAddCircle` separates
distinct points of `G`. -/
theorem isMaximallyAlmostPeriodic_iff_separatesPoints_unitAddCircle :
    IsMaximallyAlmostPeriodic G ↔
      ∀ x y : G, x ≠ y → ∃ χ : G →ₜ+ UnitAddCircle, χ x ≠ χ y := by
  rw [isMaximallyAlmostPeriodic_iff_separatesPoints_additiveCircle]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := h x y hxy
    exact ⟨addCircleCharToUnitAddCircleChar φ, fun heq ↦
      hφ (unitAddCircleEquivAdditiveCircle.symm.injective heq)⟩
  · obtain ⟨ψ, hψ⟩ := h x y hxy
    exact ⟨unitAddCircleCharToAddCircleChar ψ, fun heq ↦
      hψ (unitAddCircleEquivAdditiveCircle.injective heq)⟩

/-- Maximal almost periodicity pulls back along any continuous injective additive homomorphism
`f : H →ₜ+ G`. -/
theorem IsMaximallyAlmostPeriodic.of_continuous_injective (f : H →ₜ+ G)
    (hf : Function.Injective f) (hG : IsMaximallyAlmostPeriodic G) :
    IsMaximallyAlmostPeriodic H := by
  rw [isMaximallyAlmostPeriodic_iff_multiplicative] at hG ⊢
  exact hG.of_continuous_injective (mulHomToAdditive f) hf

/-- Every additive subgroup of a maximally almost periodic topological group is maximally almost
periodic. -/
theorem IsMaximallyAlmostPeriodic.addSubgroup (S : AddSubgroup G)
    (hG : IsMaximallyAlmostPeriodic G) : IsMaximallyAlmostPeriodic S :=
  hG.of_continuous_injective ⟨S.subtype, continuous_subtype_val⟩ S.subtype_injective

/-- Binary product of maximally almost periodic additive groups. -/
theorem isMaximallyAlmostPeriodic_prod (hG : IsMaximallyAlmostPeriodic G)
    (hH : IsMaximallyAlmostPeriodic H) : IsMaximallyAlmostPeriodic (G × H) := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle]
  intro p hp
  by_cases hp1 : p.1 ≠ 0
  · obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle.mp hG p.1 hp1
    exact ⟨χ.comp (ContinuousAddMonoidHom.fst G H), hχ⟩
  · have hp2 : p.2 ≠ 0 := fun h2 ↦ hp (Prod.ext (not_ne_iff.mp hp1) h2)
    obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle.mp hH p.2 hp2
    exact ⟨χ.comp (ContinuousAddMonoidHom.snd G H), hχ⟩

/-- An additive group `G` is minimally almost periodic iff every continuous character
`G →ₜ+ UnitAddCircle` is identically `0`. -/
theorem isMinimallyAlmostPeriodic_iff_forall_eq_zero_unitAddCircle :
    IsMinimallyAlmostPeriodic G ↔ ∀ (χ : G →ₜ+ UnitAddCircle) (g : G), χ g = 0 := by
  rw [isMinimallyAlmostPeriodic_iff, eq_top_iff]
  exact ⟨fun h χ g ↦ mem_vonNeumannKernel_iff_unitAddCircle.mp (h trivial) χ,
    fun h g _ ↦ mem_vonNeumannKernel_iff_unitAddCircle.mpr fun χ ↦ h χ g⟩

/-- Minimal almost periodicity pushes forward along continuous surjective additive
homomorphisms. -/
theorem IsMinimallyAlmostPeriodic.of_continuous_surjective (f : H →ₜ+ G)
    (hf : Function.Surjective f) (hH : IsMinimallyAlmostPeriodic H) :
    IsMinimallyAlmostPeriodic G := by
  rw [isMinimallyAlmostPeriodic_iff_multiplicative] at hH ⊢
  exact hH.of_continuous_surjective (mulHomToAdditive f) hf

/-- Every quotient of a minimally almost periodic additive topological group is minimally almost
periodic. -/
theorem IsMinimallyAlmostPeriodic.quotient (N : AddSubgroup G) [N.Normal]
    (hG : IsMinimallyAlmostPeriodic G) : IsMinimallyAlmostPeriodic (G ⧸ N) :=
  hG.of_continuous_surjective ⟨QuotientAddGroup.mk' N, QuotientAddGroup.continuous_mk⟩
    (QuotientAddGroup.mk'_surjective N)

/-- No nontrivial additive group can be both minimally and maximally almost periodic. -/
theorem not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic [Nontrivial G]
    (hmin : IsMinimallyAlmostPeriodic G) : ¬ IsMaximallyAlmostPeriodic G := by
  rw [isMinimallyAlmostPeriodic_iff_multiplicative] at hmin
  rw [isMaximallyAlmostPeriodic_iff_multiplicative]
  exact TopologicalGroup.not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic hmin

end AlmostPeriodicPredicates

section AlmostPeriodicConstructions

/-- Every maximally almost periodic additive topological group is Hausdorff (`T2Space`). -/
theorem IsMaximallyAlmostPeriodic.t2Space (G : Type*) [AddGroup G] [TopologicalSpace G]
    [hG : IsMaximallyAlmostPeriodic G] : T2Space G := by
  have _ := isMaximallyAlmostPeriodic_iff_multiplicative.mp hG
  exact TopologicalGroup.IsMaximallyAlmostPeriodic.t2Space (Multiplicative G)

/-- Maximal almost periodicity passes to finer topologies for additive groups: if `t₁ ≤ t₂` and
`(G, t₂)` is maximally almost periodic, then `(G, t₁)` is maximally almost periodic. -/
theorem IsMaximallyAlmostPeriodic.of_le {G : Type*} [AddGroup G] {t₁ t₂ : TopologicalSpace G}
    (hle : t₁ ≤ t₂) (h₂ : @IsMaximallyAlmostPeriodic G _ t₂) :
    @IsMaximallyAlmostPeriodic G _ t₁ := by
  rw [@isMaximallyAlmostPeriodic_iff_multiplicative G _ t₁]
  exact @TopologicalGroup.IsMaximallyAlmostPeriodic.of_le (Multiplicative G) _ t₁ t₂ hle
    ((@isMaximallyAlmostPeriodic_iff_multiplicative G _ t₂).mp h₂)

/-- Every precompact Hausdorff abelian topological additive group is maximally almost periodic, by
additive Comfort–Ross character separation. -/
theorem isMaximallyAlmostPeriodic_of_isPrecompact_t2 {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [IsPrecompact G] :
    IsMaximallyAlmostPeriodic G :=
  isMaximallyAlmostPeriodic_iff_separatesPoints_unitAddCircle.mpr fun _ _ hxy ↦
    exists_addCharacter_apply_ne_of_isPrecompact hxy

/-- An arbitrary Cartesian product of maximally almost periodic additive groups is maximally
almost periodic. -/
theorem isMaximallyAlmostPeriodic_pi {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsMaximallyAlmostPeriodic (G i)) :
    IsMaximallyAlmostPeriodic (∀ i, G i) := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle]
  intro x hx
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨χ, hχ⟩ := isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle.mp (hG i) (x i) hi
  let proj : (∀ j, G j) →ₜ+ G i := ⟨Pi.evalAddMonoidHom G i, continuous_apply i⟩
  exact ⟨χ.comp proj, hχ⟩

/-- An arbitrary Cartesian product `∀ i, G i` of additive groups is maximally almost periodic if
and only if each factor `G i` is maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_pi_iff {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)]
    [∀ i, TopologicalSpace (G i)] :
    IsMaximallyAlmostPeriodic (∀ i, G i) ↔ ∀ i, IsMaximallyAlmostPeriodic (G i) := by
  classical
  refine ⟨fun h i ↦ ?_, isMaximallyAlmostPeriodic_pi⟩
  let ιHom : G i →ₜ+ (∀ j, G j) :=
    { toFun := Pi.single i
      map_zero' := Pi.single_zero i
      map_add' := Pi.single_add i
      continuous_toFun := continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using continuous_id'
        · simp [hj, continuous_const] }
  exact h.of_continuous_injective ιHom (Pi.single_injective i)

/-- Minimal almost periodicity passes to coarser additive topologies. -/
theorem IsMinimallyAlmostPeriodic.of_le {G : Type*} [AddGroup G] {t₁ t₂ : TopologicalSpace G}
    (hle : t₁ ≤ t₂) (h₁ : @IsMinimallyAlmostPeriodic G _ t₁) :
    @IsMinimallyAlmostPeriodic G _ t₂ := by
  rw [@isMinimallyAlmostPeriodic_iff_multiplicative G _ t₂]
  exact @TopologicalGroup.IsMinimallyAlmostPeriodic.of_le (Multiplicative G) _ t₁ t₂ hle
    ((@isMinimallyAlmostPeriodic_iff_multiplicative G _ t₁).mp h₁)

/-- Every additive group equipped with the indiscrete topology `⊤` is minimally almost
periodic. -/
theorem isMinimallyAlmostPeriodic_top (G : Type*) [AddGroup G] :
    @IsMinimallyAlmostPeriodic G _ ⊤ := by
  rw [@isMinimallyAlmostPeriodic_iff_multiplicative G _ ⊤]
  exact TopologicalGroup.isMinimallyAlmostPeriodic_top (Multiplicative G)

/-- No nontrivial additive group equipped with the indiscrete topology `⊤` is maximally almost
periodic. -/
theorem not_isMaximallyAlmostPeriodic_top (G : Type*) [AddGroup G] [Nontrivial G] :
    ¬ @IsMaximallyAlmostPeriodic G _ ⊤ :=
  @not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic G _ ⊤ _
    (isMinimallyAlmostPeriodic_top G)

end AlmostPeriodicConstructions

/-! ### Bounded-Exponent Open Finite-Index Subgroup Characterization -/

section BoundedExponent

private lemma circle_mem_centeredArc_iff_eq_one_of_pow_eq_one {n : ℕ} (hn : 0 < n)
    {z : Circle} (hz : z ^ n = 1) :
    z ∈ Circle.centeredArc (Real.pi / n) ↔ z = 1 := by
  constructor
  · intro harc
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle_pi : Real.pi / (n : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hn_ge
    have harg_lt : |Complex.arg z| < Real.pi / (n : ℝ) :=
      (Circle.mem_centeredArc hle_pi).mp harc
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul_lt : |(n : ℝ) * Complex.arg z| < Real.pi := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact (lt_div_iff₀' hn_pos).mp harg_lt
    have hexp : Circle.exp ((n : ℝ) * Complex.arg z) = 1 := by
      rw [Circle.exp_natCast_mul, Circle.exp_arg, hz]
    have harg_mul : Complex.arg (Circle.exp ((n : ℝ) * Complex.arg z)) = (n : ℝ) * Complex.arg z :=
      Circle.arg_exp (neg_lt_of_abs_lt hmul_lt) (lt_of_abs_lt hmul_lt).le
    have hzero : (n : ℝ) * Complex.arg z = 0 := by
      rw [← harg_mul, hexp, Circle.coe_one, Complex.arg_one]
    exact Circle.arg_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hn_pos.ne')
  · rintro rfl
    refine ⟨0, ?_, Circle.exp_zero⟩
    simpa [abs_zero] using div_pos Real.pi_pos (Nat.cast_pos.mpr hn)

private lemma finite_circle_pow_eq_one {n : ℕ} (hn : 0 < n) :
    Finite { z : Circle // z ^ n = 1 } := by
  have _ : NeZero n := ⟨hn.ne'⟩
  let ι : { z : Circle // z ^ n = 1 } → rootsOfUnity n ℂ := fun z ↦
    rootsOfUnity.mkOfPowEq (z.1 : ℂ) (by
      have h1 : ((z.1 ^ n : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
        congrArg (fun u : Circle ↦ (u : ℂ)) z.2
      simpa using h1)
  have hι_inj : Function.Injective ι := fun z w h ↦ Subtype.ext <| Circle.coe_injective <| by
    have hval : ((ι z : ℂˣ) : ℂ) = ((ι w : ℂˣ) : ℂ) :=
      congrArg (fun u : rootsOfUnity n ℂ ↦ ((u : ℂˣ) : ℂ)) h
    exact hval
  exact Finite.of_injective ι hι_inj

/-- If the open additive subgroups of a topological abelian group `G` have trivial intersection,
then `G` is maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_of_iInf_openAddSubgroup_eq_bot {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : ⨅ U : OpenAddSubgroup G, U.toAddSubgroup = ⊥) :
    IsMaximallyAlmostPeriodic G := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle]
  intro x hx
  have hx_not_mem : x ∉ ⨅ U : OpenAddSubgroup G, U.toAddSubgroup := by
    simpa [h] using hx
  rw [AddSubgroup.mem_iInf] at hx_not_mem
  push Not at hx_not_mem
  obtain ⟨U, hxU⟩ := hx_not_mem
  have _ : DiscreteTopology (G ⧸ U.toAddSubgroup) := QuotientAddGroup.discreteTopology U.isOpen
  have hqx : (QuotientAddGroup.mk' U.toAddSubgroup x : G ⧸ U.toAddSubgroup) ≠ 0 := by
    intro h0
    exact hxU ((QuotientAddGroup.eq_zero_iff x).mp h0)
  obtain ⟨ψ, hψ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hqx
  let χ : G →ₜ+ UnitAddCircle :=
    { toFun := fun g ↦ ψ (QuotientAddGroup.mk' U.toAddSubgroup g)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp
      continuous_toFun := continuous_of_discreteTopology.comp QuotientAddGroup.continuous_mk }
  exact ⟨χ, hψ⟩

/-- **Bounded-exponent open finite-index subgroup characterization**: a topological abelian group
`G` of finite exponent (`n • x = 0` for all `x : G` with `0 < n`) is maximally almost periodic if
and only if the finite-index open subgroups of `G` have trivial intersection. -/
theorem isMaximallyAlmostPeriodic_iff_iInf_finiteIndex_openAddSubgroup_eq_bot {G : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {n : ℕ} (hn : 0 < n) (hexp : ∀ x : G, n • x = 0) :
    IsMaximallyAlmostPeriodic G ↔
      ⨅ (U : OpenAddSubgroup G) (_ : U.toAddSubgroup.FiniteIndex), U.toAddSubgroup = ⊥ := by
  constructor
  · intro hMAP
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_iInf] at hx
    rw [← hMAP.vonNeumannKernel_eq_bot, mem_vonNeumannKernel_iff]
    intro χ
    let φ : G →+ Additive Circle := (mulCharToAddCircleChar χ).toAddMonoidHom
    have hpow : ∀ y : G, (χ (Multiplicative.ofAdd y)) ^ n = 1 := fun y ↦ by
      calc (χ (Multiplicative.ofAdd y)) ^ n
          = χ ((Multiplicative.ofAdd y) ^ n) := (map_pow χ _ n).symm
        _ = χ (Multiplicative.ofAdd (n • y)) := by rw [← ofAdd_nsmul]
        _ = χ (Multiplicative.ofAdd 0) := by rw [hexp y]
        _ = 1 := map_one χ
    have hK_eq : (φ.ker : Set G) =
        (fun y : G ↦ χ (Multiplicative.ofAdd y)) ⁻¹' Circle.centeredArc (Real.pi / n) := by
      ext y
      change φ y = 0 ↔ χ (Multiplicative.ofAdd y) ∈ Circle.centeredArc (Real.pi / n)
      rw [circle_mem_centeredArc_iff_eq_one_of_pow_eq_one hn (hpow y)]
      exact Iff.rfl
    have hK_open : IsOpen (φ.ker : Set G) := by
      rw [hK_eq]
      exact (Circle.isOpen_centeredArc (Real.pi / n)).preimage
        (χ.continuous.comp continuous_ofAdd)
    let U : OpenAddSubgroup G := ⟨φ.ker, hK_open⟩
    have _ : Finite { z : Circle // z ^ n = 1 } := finite_circle_pow_eq_one hn
    let liftMap : G ⧸ φ.ker → { z : Circle // z ^ n = 1 } := fun q ↦
      ⟨Additive.toMul (QuotientAddGroup.kerLift φ q), by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        change (χ (Multiplicative.ofAdd y)) ^ n = 1
        exact hpow y⟩
    have h_inj : Function.Injective liftMap := fun q₁ q₂ hq ↦ by
      apply QuotientAddGroup.kerLift_injective φ
      apply Additive.toMul.injective
      exact congrArg Subtype.val hq
    have _ : Finite (G ⧸ U.toAddSubgroup) := Finite.of_injective liftMap h_inj
    have hfin : U.toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    have hxU : x ∈ U.toAddSubgroup := (AddSubgroup.mem_iInf.mp (hx U)) hfin
    exact hxU
  · intro hInf
    refine isMaximallyAlmostPeriodic_of_iInf_openAddSubgroup_eq_bot ?_
    rw [eq_bot_iff, ← hInf]
    refine le_iInf₂ fun U hU ↦ ?_
    exact iInf_le (fun V : OpenAddSubgroup G ↦ V.toAddSubgroup) U

end BoundedExponent

end TopologicalAddGroup

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

namespace TopologicalGroup

/-- Positive witness: `Circle` is maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_circle : IsMaximallyAlmostPeriodic Circle :=
  isMaximallyAlmostPeriodic_of_isPrecompact_t2

/-- Negative witness for minimal almost periodicity: `Circle` is nontrivial and maximally almost
periodic, hence not minimally almost periodic. -/
theorem not_isMinimallyAlmostPeriodic_circle : ¬ IsMinimallyAlmostPeriodic Circle :=
  fun hmin ↦ not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic hmin
    isMaximallyAlmostPeriodic_circle

/-- Negative witness: `Multiplicative (ZMod 2)` with the indiscrete topology `⊤` is minimally
almost periodic. -/
theorem isMinimallyAlmostPeriodic_top_multiplicative_zmod_two :
    @IsMinimallyAlmostPeriodic (Multiplicative (ZMod 2)) _ ⊤ :=
  isMinimallyAlmostPeriodic_top (Multiplicative (ZMod 2))

/-- Negative witness: `Multiplicative (ZMod 2)` with the indiscrete topology `⊤` is not
maximally almost periodic. -/
theorem not_isMaximallyAlmostPeriodic_top_multiplicative_zmod_two :
    ¬ @IsMaximallyAlmostPeriodic (Multiplicative (ZMod 2)) _ ⊤ :=
  not_isMaximallyAlmostPeriodic_top (Multiplicative (ZMod 2))

end TopologicalGroup

namespace TopologicalAddGroup

/-- Positive witness: `UnitAddCircle = ℝ ⧸ ℤ` is maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_unitAddCircle : IsMaximallyAlmostPeriodic UnitAddCircle :=
  isMaximallyAlmostPeriodic_of_isPrecompact_t2

/-- Negative witness for minimal almost periodicity: `UnitAddCircle` is nontrivial and maximally
almost periodic, hence not minimally almost periodic. -/
theorem not_isMinimallyAlmostPeriodic_unitAddCircle :
    ¬ IsMinimallyAlmostPeriodic UnitAddCircle := by
  have _ : Nontrivial UnitAddCircle :=
    ⟨⟨0, QuotientAddGroup.mk (1 / 2 : ℝ), fun h0 ↦ by
      have hmem : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
        (QuotientAddGroup.eq_zero_iff (1 / 2 : ℝ)).mp h0.symm
      obtain ⟨k, hk⟩ := hmem
      dsimp only at hk
      rw [zsmul_eq_mul, mul_one] at hk
      have hlt : (k : ℝ) < 1 := by linarith
      have hgt : (0 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : k < 1 := by exact_mod_cast hlt
      have hk_gt : 0 < k := by exact_mod_cast hgt
      omega⟩⟩
  exact fun hmin ↦ not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic hmin
    isMaximallyAlmostPeriodic_unitAddCircle

/-- Every discrete abelian topological group is maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_of_discreteTopology {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] : IsMaximallyAlmostPeriodic G := by
  rw [isMaximallyAlmostPeriodic_iff_forall_ne_zero_unitAddCircle]
  intro g hg
  obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hg
  exact ⟨⟨χ, continuous_of_discreteTopology⟩, hχ⟩

/-- Positive witness: for every `[NeZero p]`, the finite discrete cyclic group `ZMod p` is
maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_zmod (p : ℕ) [NeZero p] :
    IsMaximallyAlmostPeriodic (ZMod p) :=
  isMaximallyAlmostPeriodic_of_isPrecompact_t2

/-- For every prime `p`, `ZMod p` is nontrivial and maximally almost periodic, hence not minimally
almost periodic. -/
theorem not_isMinimallyAlmostPeriodic_zmod_of_prime (p : ℕ) [Fact p.Prime] :
    ¬ IsMinimallyAlmostPeriodic (ZMod p) :=
  fun hmin ↦ not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic hmin
    (isMaximallyAlmostPeriodic_zmod p)

/-- Positive witness: for every abelian group `G`, the Bohr topological group `Bohr G` is
maximally almost periodic. -/
theorem isMaximallyAlmostPeriodic_bohr (G : Type*) [AddCommGroup G] :
    IsMaximallyAlmostPeriodic (Bohr G) :=
  isMaximallyAlmostPeriodic_of_isPrecompact_t2

/-- For every nontrivial abelian group `G`, `Bohr G` is not minimally almost periodic. -/
theorem not_isMinimallyAlmostPeriodic_bohr (G : Type*) [AddCommGroup G] [Nontrivial G] :
    ¬ IsMinimallyAlmostPeriodic (Bohr G) :=
  fun hmin ↦ not_isMaximallyAlmostPeriodic_of_isMinimallyAlmostPeriodic hmin
    (isMaximallyAlmostPeriodic_bohr G)

/-- Negative witness: `ZMod 2` with the indiscrete topology `⊤` is minimally almost periodic. -/
theorem isMinimallyAlmostPeriodic_top_zmod_two :
    @IsMinimallyAlmostPeriodic (ZMod 2) _ ⊤ :=
  isMinimallyAlmostPeriodic_top (ZMod 2)

/-- Negative witness: `ZMod 2` with the indiscrete topology `⊤` is not maximally almost
periodic. -/
theorem not_isMaximallyAlmostPeriodic_top_zmod_two :
    ¬ @IsMaximallyAlmostPeriodic (ZMod 2) _ ⊤ :=
  not_isMaximallyAlmostPeriodic_top (ZMod 2)

end TopologicalAddGroup

end Witnesses

end
