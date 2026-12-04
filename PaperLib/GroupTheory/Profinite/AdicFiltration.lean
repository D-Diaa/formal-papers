module

public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.GroupTheory.CompletedGroup.Basic
public import TauCeti.GroupTheory.PLowerCentralSeries

import TauCeti.Algebra.Group.Subgroup.FiniteFiltration

/-!
# Principal Filtrations and Filtration-Adic Group Topologies

This module develops normal descending filtrations on groups together with their filtration-adic
group topologies and two-sided uniform group structures. Given an antitone sequence
$F : \mathbb{N} \to \mathrm{Subgroup}(G)$ of normal subgroups of a group $G$, the family
$\{F_n \mid n \in \mathbb{N}\}$ forms a `GroupFilterBasis` at the identity $1 \in G$, equipping
$G$ with a nonarchimedean topological group structure in which each $F_n$ is clopen and cofinal
among open subgroups, and in which the left and right group uniformities coincide even for
non-abelian $G$.

## Main declarations

- `PaperLib.Subgroup.IsPrincipalFiltration`, `PaperLib.Subgroup.IsSeparatedFiltration`,
  `PaperLib.Subgroup.IsStronglyCentralFiltration`,
  `PaperLib.Subgroup.IsStronglyCentralFiltration.lowerCentralSeries_le`,
  `PaperLib.Subgroup.iInf_comap_eq`, `PaperLib.Subgroup.iInf_comp_eq_of_tendsto_atTop`: principal
  filtrations ($F_0 = \top$, antitone, normal terms), separated filtrations
  ($\bigcap_n F_n = \bot$), strongly central filtrations ($[F_m, F_n] \le F_{m + n + 1}$),
  domination of the lower central series, and binary intersection (`inf`, `inf_left`, `inf_right`),
  pullback (`comap`, `comap_of_injective`), surjective pushforward (`map_of_surjective`), and
  monotone/cofinal reindexing (`comp_monotone`, `comp_of_tendsto_atTop`) closure laws.
- `PaperLib.Subgroup.adicGroupFilterBasis`, `PaperLib.Subgroup.adicTopology`,
  `PaperLib.Subgroup.eq_adicTopology_of_hasBasis_nhds_one`,
  `PaperLib.Subgroup.adicOpenNormalSubgroup`, `PaperLib.Subgroup.isOpen_subgroup_adicTopology_iff`:
  the filtration-adic `GroupFilterBasis`, unique topological group structure with antitone
  neighborhood basis $(F_n)$ at $1$, bundled open normal subgroups, clopenness of filtration terms,
  and cofinality among open subgroups.
- `PaperLib.Subgroup.nonarchimedeanGroup_adicTopology`, `PaperLib.Subgroup.adicUniformSpace`,
  `PaperLib.Subgroup.adicUniformSpace_eq_leftUniformSpace`,
  `PaperLib.Subgroup.isUniformGroup_adicUniformSpace`, `PaperLib.Subgroup.t2Space_adicTopology_iff`,
  `PaperLib.Subgroup.t0Space_adicTopology_iff`,
  `PaperLib.Subgroup.isClosed_singleton_one_adicTopology_iff`,
  `PaperLib.Subgroup.discreteTopology_adicTopology_iff`,
  `PaperLib.Subgroup.t2Space_adicTopology_iff_exists_forall_eq_bot`,
  `PaperLib.Subgroup.t2Space_adicTopology_iff_discreteTopology`: nonarchimedean property,
  coincidence of left and right uniformities, two-sided uniform group structure,
  Hausdorff/$T_0$/closed-identity and discrete characterizations, and finite-group stabilization.
- `PaperLib.Subgroup.continuous_adicTopology_iff`,
  `PaperLib.Subgroup.uniformContinuous_adicUniformSpace_iff`,
  `PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries`,
  `PaperLib.Subgroup.isPrincipalFiltration_lowerCentralSeries`,
  `PaperLib.Subgroup.isPrincipalFiltration_pLowerCentralSeries`,
  `PaperLib.Subgroup.isPrincipalFiltration_degreeFiltration`,
  `PaperLib.Subgroup.dyadicZFiltration`: continuity and uniform continuity criteria for group
  homomorphisms, canonical filtrations from lower central series, lower $p$-central series, and
  tower completions, and concrete nontrivial witnesses on `Multiplicative ℤ` and arbitrary
  nontrivial groups.

## References

- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Addison-Wesley, 1966.
- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer-Verlag, Berlin, 1998.
- J. D. Dixon, M. P. F. du Sautoy, A. Mann, D. Segal, *Analytic Pro-$p$ Groups*, Cambridge
  University Press, 1999.
- M. Lazard, *Sur les groupes nilpotents et les anneaux de Lie*, Ann. Sci. Éc. Norm. Supér. **71**
  (1954), 101–190.
- J. S. Wilson, *Profinite Groups*, Clarendon Press, Oxford, 1998.
-/

public section

open CategoryTheory
open scoped commutatorElement Pointwise Topology Uniformity

namespace PaperLib.Subgroup

open _root_.Subgroup

/-! ### Principal, separated, and strongly central filtrations -/

section Filtrations

variable {G H : Type*} [Group G] [Group H]

/-- A sequence `F : ℕ → Subgroup G` is a *principal filtration* of `G` if `F 0 = ⊤`, `F` is
antitone (`F n ≤ F m` whenever `m ≤ n`), and every term `F n` is normal in `G`. -/
class IsPrincipalFiltration (F : ℕ → Subgroup G) : Prop where
  /-- Degree zero of a principal filtration is the whole group `⊤`. -/
  zero_eq_top : F 0 = ⊤
  /-- A principal filtration is antitone with respect to subgroup inclusion. -/
  antitone : Antitone F
  /-- Every term of a principal filtration is a normal subgroup. -/
  normal : ∀ n, (F n).Normal

attribute [scoped instance] IsPrincipalFiltration.normal

/-- `IsPrincipalFiltration F` holds if and only if `F 0 = ⊤`, `F` is antitone, and every `F n` is
normal in `G`. -/
@[grind =]
lemma isPrincipalFiltration_iff (F : ℕ → Subgroup G) :
    IsPrincipalFiltration F ↔ F 0 = ⊤ ∧ Antitone F ∧ ∀ n, (F n).Normal :=
  ⟨fun h ↦ ⟨h.zero_eq_top, h.antitone, h.normal⟩,
    fun ⟨h0, hanti, hnorm⟩ ↦ ⟨h0, hanti, hnorm⟩⟩

/-- A sequence `F : ℕ → Subgroup G` is a *separated filtration* if the intersection of all its
terms is the trivial subgroup `⊥`. -/
@[expose]
def IsSeparatedFiltration (F : ℕ → Subgroup G) : Prop :=
  ⨅ n, F n = ⊥

/-- Explicit equational unfolding of `IsSeparatedFiltration`. -/
lemma isSeparatedFiltration_def (F : ℕ → Subgroup G) :
    IsSeparatedFiltration F = (⨅ n, F n = ⊥) :=
  rfl

/-- `IsSeparatedFiltration F` holds if and only if the intersection `⨅ n, F n` equals `⊥`. -/
@[simp, grind =]
lemma isSeparatedFiltration_iff {F : ℕ → Subgroup G} :
    IsSeparatedFiltration F ↔ ⨅ n, F n = ⊥ :=
  Iff.rfl

/-- A sequence `F : ℕ → Subgroup G` is a *strongly central filtration* of `G` if `F 0 = ⊤`,
`F` is antitone, and `⁅F m, F n⁆ ≤ F (m + n + 1)` for all `m, n : ℕ`. -/
@[expose]
def IsStronglyCentralFiltration (F : ℕ → Subgroup G) : Prop :=
  F 0 = ⊤ ∧ Antitone F ∧ ∀ m n, ⁅F m, F n⁆ ≤ F (m + n + 1)

/-- Explicit equational unfolding of `IsStronglyCentralFiltration`. -/
lemma isStronglyCentralFiltration_def (F : ℕ → Subgroup G) :
    IsStronglyCentralFiltration F =
      (F 0 = ⊤ ∧ Antitone F ∧ ∀ m n, ⁅F m, F n⁆ ≤ F (m + n + 1)) :=
  rfl

/-- `IsStronglyCentralFiltration F` holds if and only if `F 0 = ⊤`, `F` is antitone, and
`⁅F m, F n⁆ ≤ F (m + n + 1)` for all `m, n : ℕ`. -/
@[grind =]
lemma isStronglyCentralFiltration_iff {F : ℕ → Subgroup G} :
    IsStronglyCentralFiltration F ↔
      F 0 = ⊤ ∧ Antitone F ∧ ∀ m n, ⁅F m, F n⁆ ≤ F (m + n + 1) :=
  Iff.rfl

/-- Every term of a strongly central filtration is normal in `G`. -/
theorem IsStronglyCentralFiltration.normal {F : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) (n : ℕ) : (F n).Normal := by
  rw [← normalizer_eq_top_iff, ← top_le_iff, ← hF.1, le_normalizer_iff_commutator_le_left]
  exact (hF.2.2 n 0).trans (hF.2.1 (by omega))

/-- Every strongly central filtration is a principal filtration. -/
theorem IsStronglyCentralFiltration.isPrincipalFiltration {F : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) : IsPrincipalFiltration F :=
  ⟨hF.1, hF.2.1, hF.normal⟩

/-- Every strongly central filtration is a descending central series in `G`. -/
theorem IsStronglyCentralFiltration.isDescendingCentralSeries {F : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) : IsDescendingCentralSeries F := by
  refine ⟨hF.1, fun x n hx g ↦ ?_⟩
  have hg : g ∈ F 0 := hF.1.symm ▸ mem_top g
  simpa using hF.2.2 n 0 (commutator_mem_commutator hx hg)

/-- Every strongly central filtration on `G` dominates the lower central series of `G` termwise. -/
theorem IsStronglyCentralFiltration.lowerCentralSeries_le {F : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) (n : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ F n :=
  descending_central_series_ge_lower F hF.isDescendingCentralSeries n

/-- Termwise intersection of two principal filtrations on `G` is a principal filtration. -/
theorem IsPrincipalFiltration.inf {F F' : ℕ → Subgroup G}
    (hF : IsPrincipalFiltration F) (hF' : IsPrincipalFiltration F') :
    IsPrincipalFiltration (fun n ↦ F n ⊓ F' n) where
  zero_eq_top := by simp [hF.zero_eq_top, hF'.zero_eq_top]
  antitone := fun _ _ hmn ↦ inf_le_inf (hF.antitone hmn) (hF'.antitone hmn)
  normal := fun n ↦ normal_inf_normal (F n) (F' n)

/-- Termwise intersection `fun n ↦ F n ⊓ F' n` is separated whenever `F` is separated. -/
theorem IsSeparatedFiltration.inf_left {F F' : ℕ → Subgroup G}
    (hF : IsSeparatedFiltration F) :
    IsSeparatedFiltration (fun n ↦ F n ⊓ F' n) := by
  rw [isSeparatedFiltration_iff] at hF ⊢
  exact le_bot_iff.mp ((iInf_mono fun _ ↦ inf_le_left).trans_eq hF)

/-- Termwise intersection `fun n ↦ F n ⊓ F' n` is separated whenever `F'` is separated. -/
theorem IsSeparatedFiltration.inf_right {F F' : ℕ → Subgroup G}
    (hF' : IsSeparatedFiltration F') :
    IsSeparatedFiltration (fun n ↦ F n ⊓ F' n) := by
  rw [isSeparatedFiltration_iff] at hF' ⊢
  exact le_bot_iff.mp ((iInf_mono fun _ ↦ inf_le_right).trans_eq hF')

/-- Termwise intersection of two strongly central filtrations on `G` is strongly central. -/
theorem IsStronglyCentralFiltration.inf {F F' : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) (hF' : IsStronglyCentralFiltration F') :
    IsStronglyCentralFiltration (fun n ↦ F n ⊓ F' n) := by
  rw [isStronglyCentralFiltration_iff] at hF hF' ⊢
  refine ⟨by simp [hF.1, hF'.1], fun _ _ hmn ↦ inf_le_inf (hF.2.1 hmn) (hF'.2.1 hmn),
    fun m n ↦ le_inf ?_ ?_⟩
  · exact (commutator_mono inf_le_left inf_le_left).trans (hF.2.2 m n)
  · exact (commutator_mono inf_le_right inf_le_right).trans (hF'.2.2 m n)

/-- Preimage of a principal filtration on `H` along a group homomorphism `f : G →* H` is a
principal filtration on `G`. -/
theorem IsPrincipalFiltration.comap {F : ℕ → Subgroup H}
    (hF : IsPrincipalFiltration F) (f : G →* H) :
    IsPrincipalFiltration (fun n ↦ (F n).comap f) where
  zero_eq_top := by simp [hF.zero_eq_top]
  antitone := fun _ _ hmn ↦ comap_mono (hF.antitone hmn)
  normal := fun n ↦ (hF.normal n).comap f

/-- Countable intersection commutes with subgroup preimage along any group homomorphism
`f : G →* H`. -/
theorem iInf_comap_eq (f : G →* H) (F : ℕ → Subgroup H) :
    (⨅ n, (F n).comap f) = (⨅ n, F n).comap f :=
  (comap_iInf f F).symm

/-- Preimage of a separated filtration on `H` along an injective group homomorphism `f : G →* H`
is separated on `G`. -/
theorem IsSeparatedFiltration.comap_of_injective {F : ℕ → Subgroup H}
    (hF : IsSeparatedFiltration F) {f : G →* H} (hf : Function.Injective f) :
    IsSeparatedFiltration (fun n ↦ (F n).comap f) := by
  rw [IsSeparatedFiltration, iInf_comap_eq, hF]
  ext x
  simp only [mem_comap, mem_bot]
  exact ⟨fun hx ↦ hf (hx.trans (map_one f).symm), fun hx ↦ hx.symm ▸ map_one f⟩

/-- Preimage of a strongly central filtration on `H` along any group homomorphism `f : G →* H` is
strongly central on `G`. -/
theorem IsStronglyCentralFiltration.comap {F : ℕ → Subgroup H}
    (hF : IsStronglyCentralFiltration F) (f : G →* H) :
    IsStronglyCentralFiltration (fun n ↦ (F n).comap f) := by
  rw [isStronglyCentralFiltration_iff] at hF ⊢
  refine ⟨by simp [hF.1], fun _ _ hmn ↦ comap_mono (hF.2.1 hmn), fun m n ↦ ?_⟩
  rw [← map_le_iff_le_comap, map_commutator]
  exact (commutator_mono (map_comap_le f (F m)) (map_comap_le f (F n))).trans (hF.2.2 m n)

/-- Image of a principal filtration on `G` along a surjective group homomorphism `f : G →* H` is a
principal filtration on `H`. -/
theorem IsPrincipalFiltration.map_of_surjective {F : ℕ → Subgroup G}
    (hF : IsPrincipalFiltration F) {f : G →* H} (hf : Function.Surjective f) :
    IsPrincipalFiltration (fun n ↦ (F n).map f) where
  zero_eq_top := by simp [hF.zero_eq_top, map_top_of_surjective f hf]
  antitone := fun _ _ hmn ↦ map_mono (hF.antitone hmn)
  normal := fun n ↦ (hF.normal n).map f hf

/-- Image of a strongly central filtration on `G` along a surjective group homomorphism `f : G →* H`
is strongly central on `H`. -/
theorem IsStronglyCentralFiltration.map_of_surjective {F : ℕ → Subgroup G}
    (hF : IsStronglyCentralFiltration F) {f : G →* H} (hf : Function.Surjective f) :
    IsStronglyCentralFiltration (fun n ↦ (F n).map f) := by
  rw [isStronglyCentralFiltration_iff] at hF ⊢
  refine ⟨by simp [hF.1, map_top_of_surjective f hf], fun _ _ hmn ↦ map_mono (hF.2.1 hmn),
    fun m n ↦ ?_⟩
  rw [← map_commutator]
  exact map_mono (hF.2.2 m n)

/-- Reindexing a principal filtration along a monotone map `ρ : ℕ → ℕ` with `ρ 0 = 0` yields
a principal filtration. -/
theorem IsPrincipalFiltration.comp_monotone {F : ℕ → Subgroup G}
    (hF : IsPrincipalFiltration F) {ρ : ℕ → ℕ} (hρ : Monotone ρ) (hρ0 : ρ 0 = 0) :
    IsPrincipalFiltration (F ∘ ρ) where
  zero_eq_top := by simp [hρ0, hF.zero_eq_top]
  antitone := hF.antitone.comp_monotone hρ
  normal := fun n ↦ hF.normal (ρ n)

/-- Reindexing an antitone subgroup sequence along a map `ρ : ℕ → ℕ` tending to `atTop` preserves
the countable intersection. -/
theorem iInf_comp_eq_of_tendsto_atTop {F : ℕ → Subgroup G} (hanti : Antitone F)
    {ρ : ℕ → ℕ} (hρ : Filter.Tendsto ρ Filter.atTop Filter.atTop) :
    (⨅ n, F (ρ n)) = ⨅ k, F k := by
  refine le_antisymm (le_iInf fun k ↦ ?_) (le_iInf fun n ↦ iInf_le F (ρ n))
  rcases (Filter.tendsto_atTop.mp hρ k).exists with ⟨n, hn⟩
  exact (iInf_le (F ∘ ρ) n).trans (hanti hn)

/-- Reindexing an antitone separated filtration along a map `ρ : ℕ → ℕ` tending to `atTop`
yields a separated filtration. -/
theorem IsSeparatedFiltration.comp_of_tendsto_atTop {F : ℕ → Subgroup G}
    (hF : IsSeparatedFiltration F) (hanti : Antitone F) {ρ : ℕ → ℕ}
    (hρ : Filter.Tendsto ρ Filter.atTop Filter.atTop) :
    IsSeparatedFiltration (F ∘ ρ) := by
  rw [IsSeparatedFiltration] at hF ⊢
  exact (iInf_comp_eq_of_tendsto_atTop hanti hρ).trans hF

end Filtrations

/-! ### Filtration-adic group filter basis, topology, and open normal subgroups -/

section AdicTopology

variable {G : Type*} [Group G] (F : ℕ → Subgroup G) (hanti : Antitone F)
  [hnorm : ∀ n, (F n).Normal]

/-- The `GroupFilterBasis` on `G` formed by the carriers `(F n : Set G)` of an antitone sequence of
normal subgroups `F : ℕ → Subgroup G`. -/
@[expose, instance_reducible]
def adicGroupFilterBasis : GroupFilterBasis G where
  sets := Set.range fun n ↦ (F n : Set G)
  nonempty := Set.range_nonempty _
  inter_sets := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨F (max m n), ⟨max m n, rfl⟩,
      Set.subset_inter (hanti (le_max_left m n)) (hanti (le_max_right m n))⟩
  one' := by
    rintro _ ⟨n, rfl⟩
    exact (F n).one_mem
  mul' := by
    rintro _ ⟨n, rfl⟩
    refine ⟨F n, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (F n).mul_mem ha hb
  inv' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨F n, ⟨n, rfl⟩, fun _ hx ↦ (F n).inv_mem hx⟩
  conj' := by
    rintro g _ ⟨n, rfl⟩
    exact ⟨F n, ⟨n, rfl⟩, fun x hx ↦ (hnorm n).conj_mem x hx g⟩

/-- A set belongs to `adicGroupFilterBasis F hanti` if and only if it is the underlying set
`(F n : Set G)` of some filtration term. -/
@[grind =]
lemma mem_adicGroupFilterBasis_iff {U : Set G} :
    U ∈ adicGroupFilterBasis F hanti ↔ ∃ n, (F n : Set G) = U :=
  Iff.rfl

/-- Every carrier `(F n : Set G)` belongs to `adicGroupFilterBasis F hanti`. -/
lemma coe_mem_adicGroupFilterBasis (n : ℕ) :
    (F n : Set G) ∈ adicGroupFilterBasis F hanti :=
  ⟨n, rfl⟩

/-- The filtration-adic topology on `G` associated to an antitone sequence `F : ℕ → Subgroup G`
of normal subgroups. -/
@[expose, instance_reducible]
def adicTopology : TopologicalSpace G :=
  (adicGroupFilterBasis F hanti).topology

/-- Explicit equational unfolding of `adicTopology`. -/
lemma adicTopology_def :
    adicTopology F hanti = (adicGroupFilterBasis F hanti).topology :=
  rfl

/-- A group `G` equipped with `adicTopology F hanti` is a topological group. -/
theorem isTopologicalGroup_adicTopology :
    @IsTopologicalGroup G (adicTopology F hanti) _ :=
  (adicGroupFilterBasis F hanti).isTopologicalGroup

/-- The neighborhoods of `1` in `adicTopology F hanti` admit `(F n : Set G)` as an antitone
basis. -/
theorem hasAntitoneBasis_nhds_one_adicTopology :
    (@nhds G (adicTopology F hanti) 1).HasAntitoneBasis fun n ↦ (F n : Set G) := by
  refine ⟨⟨fun U ↦ ?_⟩, fun m n hmn ↦ hanti hmn⟩
  rw [(adicGroupFilterBasis F hanti).nhds_one_hasBasis.mem_iff]
  simp only [mem_adicGroupFilterBasis_iff, id_eq]
  exact ⟨fun ⟨_, ⟨n, rfl⟩, hVU⟩ ↦ ⟨n, trivial, hVU⟩,
    fun ⟨n, _, hVU⟩ ↦ ⟨F n, ⟨n, rfl⟩, hVU⟩⟩

/-- For every `g : G`, the neighborhoods of `g` in `adicTopology F hanti` admit the left cosets
`(g * ·) '' (F n : Set G)` as a filter basis. -/
theorem hasBasis_nhds_adicTopology (g : G) :
    (@nhds G (adicTopology F hanti) g).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (g * ·) '' (F n : Set G) := by
  refine ⟨fun U ↦ ?_⟩
  rw [((adicGroupFilterBasis F hanti).nhds_hasBasis g).mem_iff]
  simp only [mem_adicGroupFilterBasis_iff, true_and]
  exact ⟨fun ⟨_, ⟨n, rfl⟩, hVU⟩ ↦ ⟨n, hVU⟩,
    fun ⟨n, hVU⟩ ↦ ⟨F n, ⟨n, rfl⟩, hVU⟩⟩

/-- Uniqueness of the filtration-adic topology: any topological group topology `t` on `G` whose
neighborhood filter at `1` admits `(F n : Set G)` as a basis coincides with
`adicTopology F hanti`. -/
theorem eq_adicTopology_of_hasBasis_nhds_one {t : TopologicalSpace G}
    (htg : @IsTopologicalGroup G t _)
    (hbasis : (@nhds G t 1).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (F n : Set G)) :
    t = adicTopology F hanti :=
  IsTopologicalGroup.ext htg (isTopologicalGroup_adicTopology F hanti)
    (hbasis.eq_of_same_basis (hasAntitoneBasis_nhds_one_adicTopology F hanti).toHasBasis)

/-- Every filtration subgroup `F n` is open in `adicTopology F hanti`. -/
theorem isOpen_adicTopology (n : ℕ) :
    @IsOpen G (adicTopology F hanti) (F n : Set G) := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  exact (F n).isOpen_of_mem_nhds
    ((adicGroupFilterBasis F hanti).mem_nhds_one (coe_mem_adicGroupFilterBasis F hanti n))

/-- The `n`-th filtration term `F n` bundled as an `OpenNormalSubgroup` of `G` with respect to
`adicTopology F hanti`. -/
@[expose]
def adicOpenNormalSubgroup (n : ℕ) : @OpenNormalSubgroup G _ (adicTopology F hanti) :=
  let _ : TopologicalSpace G := adicTopology F hanti
  { toSubgroup := F n
    isOpen' := isOpen_adicTopology F hanti n
    isNormal' := hnorm n }

/-- The underlying subgroup of `adicOpenNormalSubgroup F hanti n` is `F n`. -/
@[simp]
lemma toSubgroup_adicOpenNormalSubgroup (n : ℕ) :
    @OpenSubgroup.toSubgroup G _ (adicTopology F hanti)
      (@OpenNormalSubgroup.toOpenSubgroup G _ (adicTopology F hanti)
        (adicOpenNormalSubgroup F hanti n)) = F n :=
  rfl

/-- The underlying set of `adicOpenNormalSubgroup F hanti n` is `(F n : Set G)`. -/
@[simp, grind =]
lemma coe_adicOpenNormalSubgroup (n : ℕ) :
    @SetLike.coe (@OpenNormalSubgroup G _ (adicTopology F hanti)) G
      (@OpenNormalSubgroup.instSetLike G _ (adicTopology F hanti))
      (adicOpenNormalSubgroup F hanti n) = (F n : Set G) :=
  rfl

/-- An element belongs to `adicOpenNormalSubgroup F hanti n` if and only if it belongs to `F n`. -/
@[simp, grind =]
lemma mem_adicOpenNormalSubgroup_iff {n : ℕ} {g : G} :
    @Membership.mem G (@OpenNormalSubgroup G _ (adicTopology F hanti))
      (@SetLike.instMembership (@OpenNormalSubgroup G _ (adicTopology F hanti)) G
        (@OpenNormalSubgroup.instSetLike G _ (adicTopology F hanti)))
      (adicOpenNormalSubgroup F hanti n) g ↔ g ∈ F n :=
  Iff.rfl

/-- Every filtration subgroup `F n` is closed in `adicTopology F hanti`. -/
theorem isClosed_adicTopology (n : ℕ) :
    @IsClosed G (adicTopology F hanti) (F n : Set G) := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  exact (F n).isClosed_of_isOpen (isOpen_adicTopology F hanti n)

/-- Cofinality of filtration terms: a subgroup `U : Subgroup G` is open in `adicTopology F hanti`
if and only if `F n ≤ U` for some `n : ℕ`. -/
theorem isOpen_subgroup_adicTopology_iff (U : Subgroup G) :
    @IsOpen G (adicTopology F hanti) (U : Set G) ↔ ∃ n, F n ≤ U := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  refine ⟨fun hU ↦ ?_, fun ⟨n, hn⟩ ↦ isOpen_mono hn (isOpen_adicTopology F hanti n)⟩
  rcases (hasAntitoneBasis_nhds_one_adicTopology F hanti).toHasBasis.mem_iff.mp
    (hU.mem_nhds U.one_mem) with ⟨n, -, hn⟩
  exact ⟨n, hn⟩

/-! ### Nonarchimedean, two-sided uniform group, Hausdorff, and discrete criteria -/

/-- The filtration-adic topology `adicTopology F hanti` makes `G` a nonarchimedean topological
group. -/
theorem nonarchimedeanGroup_adicTopology :
    @NonarchimedeanGroup G _ (adicTopology F hanti) := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  refine { is_nonarchimedean := fun U hU ↦ ?_ }
  rcases (hasAntitoneBasis_nhds_one_adicTopology F hanti).toHasBasis.mem_iff.mp hU with
    ⟨n, -, hn⟩
  exact ⟨(adicOpenNormalSubgroup F hanti n).toOpenSubgroup, hn⟩

/-- The filtration-adic uniform structure on `G`, defined as the right uniformity of the
topological group `(G, adicTopology F hanti)`. -/
@[expose, instance_reducible]
def adicUniformSpace : UniformSpace G :=
  @IsTopologicalGroup.rightUniformSpace G _ (adicTopology F hanti)
    (isTopologicalGroup_adicTopology F hanti)

/-- Explicit equational unfolding of `adicUniformSpace`. -/
lemma adicUniformSpace_def :
    adicUniformSpace F hanti =
      @IsTopologicalGroup.rightUniformSpace G _ (adicTopology F hanti)
        (isTopologicalGroup_adicTopology F hanti) :=
  rfl

/-- The topology induced by `adicUniformSpace F hanti` coincides with `adicTopology F hanti`. -/
@[simp]
lemma toTopologicalSpace_adicUniformSpace :
    (adicUniformSpace F hanti).toTopologicalSpace = adicTopology F hanti :=
  rfl

/-- Because every `F n` is normal in `G`, the right uniformity `adicUniformSpace F hanti` coincides
with the left uniformity on `(G, adicTopology F hanti)`, even for non-abelian `G`. -/
theorem adicUniformSpace_eq_leftUniformSpace :
    adicUniformSpace F hanti =
      @IsTopologicalGroup.leftUniformSpace G _ (adicTopology F hanti)
        (isTopologicalGroup_adicTopology F hanti) := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  apply UniformSpace.ext
  have hbasis := (hasAntitoneBasis_nhds_one_adicTopology F hanti).toHasBasis
  have hr := hbasis.comap (fun p : G × G ↦ p.2 * p.1⁻¹)
  have hl := hbasis.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  have heq : ∀ n, (fun p : G × G ↦ p.2 * p.1⁻¹) ⁻¹' (F n : Set G) =
      (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (F n : Set G) := by
    intro n
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun h ↦ by simpa [mul_assoc] using (hnorm n).conj_mem' (y * x⁻¹) h x,
      fun h ↦ by simpa [mul_assoc] using (hnorm n).conj_mem (x⁻¹ * y) h x⟩
  change Filter.comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1) =
    Filter.comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 1)
  exact hr.ext hl (fun n _ ↦ ⟨n, trivial, (heq n).symm.subset⟩)
    (fun n _ ↦ ⟨n, trivial, (heq n).subset⟩)

/-- Equipped with `adicUniformSpace F hanti`, any group `G` (possibly non-abelian) is a two-sided
uniform group (`IsUniformGroup`). -/
theorem isUniformGroup_adicUniformSpace :
    @IsUniformGroup G (adicUniformSpace F hanti) _ := by
  let _ : UniformSpace G := adicUniformSpace F hanti
  have htop : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  have hright : IsRightUniformGroup G := { htop with uniformity_eq := rfl }
  have hleft : IsLeftUniformGroup G :=
    { htop with
      uniformity_eq :=
        congrArg (fun u : UniformSpace G ↦ u.uniformity)
          (adicUniformSpace_eq_leftUniformSpace F hanti) }
  exact IsUniformGroup.of_left_right

/-- The filtration-adic topology `adicTopology F hanti` is Hausdorff (`T2Space`) if and only if
`⨅ n, F n = ⊥`. -/
theorem t2Space_adicTopology_iff :
    @T2Space G (adicTopology F hanti) ↔ ⨅ n, F n = ⊥ := by
  let _ : TopologicalSpace G := adicTopology F hanti
  rw [(adicGroupFilterBasis F hanti).t2Space_iff rfl]
  have hs : (adicGroupFilterBasis F hanti).sets = Set.range fun n ↦ (F n : Set G) := rfl
  rw [hs, Set.sInter_range, ← coe_iInf, ← coe_bot, SetLike.coe_set_eq]

/-- The filtration-adic topology `adicTopology F hanti` is $T_0$ (`T0Space`) if and only if
`⨅ n, F n = ⊥`. -/
theorem t0Space_adicTopology_iff :
    @T0Space G (adicTopology F hanti) ↔ ⨅ n, F n = ⊥ := by
  let _ : UniformSpace G := adicUniformSpace F hanti
  have _ : IsUniformGroup G := isUniformGroup_adicUniformSpace F hanti
  refine ⟨fun _ ↦ (t2Space_adicTopology_iff F hanti).mp inferInstance,
    fun h ↦ by have _ := (t2Space_adicTopology_iff F hanti).mpr h; infer_instance⟩

/-- The identity singleton `{1}` is closed in `adicTopology F hanti` if and only if
`⨅ n, F n = ⊥`. -/
theorem isClosed_singleton_one_adicTopology_iff :
    @IsClosed G (adicTopology F hanti) ({1} : Set G) ↔ ⨅ n, F n = ⊥ := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  rw [← IsTopologicalGroup.t2Space_iff_one_closed]
  exact t2Space_adicTopology_iff F hanti

/-- The filtration-adic topology `adicTopology F hanti` is discrete if and only if `F n = ⊥` for
some `n : ℕ`. -/
theorem discreteTopology_adicTopology_iff :
    @DiscreteTopology G (adicTopology F hanti) ↔ ∃ n, F n = ⊥ := by
  let _ : TopologicalSpace G := adicTopology F hanti
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  rw [discreteTopology_iff_isOpen_singleton_one, ← coe_bot,
    isOpen_subgroup_adicTopology_iff F hanti ⊥]
  simp only [le_bot_iff]

/-- On a finite group `G`, `adicTopology F hanti` is Hausdorff if and only if `F` stabilizes at
`⊥` from some index `N` onward. -/
theorem t2Space_adicTopology_iff_exists_forall_eq_bot [Finite G] :
    @T2Space G (adicTopology F hanti) ↔ ∃ N, ∀ n, N ≤ n → F n = ⊥ := by
  rw [t2Space_adicTopology_iff]
  exact ⟨fun h ↦ TauCeti.Subgroup.exists_forall_eq_bot_of_antitone_iInf_eq_bot F hanti h,
    fun ⟨N, hN⟩ ↦ le_bot_iff.mp ((iInf_le F N).trans_eq (hN N le_rfl))⟩

/-- On a finite group `G`, `adicTopology F hanti` is Hausdorff if and only if it is discrete. -/
theorem t2Space_adicTopology_iff_discreteTopology [Finite G] :
    @T2Space G (adicTopology F hanti) ↔ @DiscreteTopology G (adicTopology F hanti) := by
  rw [t2Space_adicTopology_iff_exists_forall_eq_bot, discreteTopology_adicTopology_iff]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, hN N le_rfl⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ le_bot_iff.mp ((hanti hn).trans_eq hN)⟩⟩

end AdicTopology

/-! ### Filtered continuity, canonical central filtrations, and nontrivial witnesses -/

section ContinuityAndExamples

variable {G H : Type*} [Group G] [Group H]

/-- A group homomorphism `f : G →* H` is continuous with respect to filtration-adic topologies
`adicTopology F hanti` and `adicTopology F' hanti'` if and only if for every `m : ℕ` there exists
`n : ℕ` such that `F n ≤ (F' m).comap f`. -/
theorem continuous_adicTopology_iff (F : ℕ → Subgroup G) (hanti : Antitone F)
    [∀ n, (F n).Normal] (F' : ℕ → Subgroup H) (hanti' : Antitone F') [∀ m, (F' m).Normal]
    (f : G →* H) :
    @Continuous G H (adicTopology F hanti) (adicTopology F' hanti') f ↔
      ∀ m, ∃ n, F n ≤ (F' m).comap f := by
  let _ : TopologicalSpace G := adicTopology F hanti
  let _ : TopologicalSpace H := adicTopology F' hanti'
  have _ : IsTopologicalGroup G := isTopologicalGroup_adicTopology F hanti
  have _ : IsTopologicalGroup H := isTopologicalGroup_adicTopology F' hanti'
  have hbG := (hasAntitoneBasis_nhds_one_adicTopology F hanti).toHasBasis
  have hbH := (hasAntitoneBasis_nhds_one_adicTopology F' hanti').toHasBasis
  have hcont : Continuous f ↔ Filter.Tendsto f (𝓝 1) (𝓝 1) :=
    ⟨fun hf ↦ map_one f ▸ hf.tendsto 1, fun hf ↦ continuous_of_continuousAt_one f (by
      rw [ContinuousAt, map_one]; exact hf)⟩
  rw [hcont, hbG.tendsto_iff hbH]
  simp only [true_implies, true_and]
  rfl

/-- A group homomorphism `f : G →* H` is uniformly continuous with respect to filtration-adic
uniform structures `adicUniformSpace F hanti` and `adicUniformSpace F' hanti'` if and only if for
every `m : ℕ` there exists `n : ℕ` such that `F n ≤ (F' m).comap f`. -/
theorem uniformContinuous_adicUniformSpace_iff (F : ℕ → Subgroup G) (hanti : Antitone F)
    [∀ n, (F n).Normal] (F' : ℕ → Subgroup H) (hanti' : Antitone F') [∀ m, (F' m).Normal]
    (f : G →* H) :
    @UniformContinuous G H (adicUniformSpace F hanti) (adicUniformSpace F' hanti') f ↔
      ∀ m, ∃ n, F n ≤ (F' m).comap f := by
  let _ : UniformSpace G := adicUniformSpace F hanti
  let _ : UniformSpace H := adicUniformSpace F' hanti'
  have _ : IsUniformGroup G := isUniformGroup_adicUniformSpace F hanti
  have _ : IsUniformGroup H := isUniformGroup_adicUniformSpace F' hanti'
  exact ⟨fun hf ↦ (continuous_adicTopology_iff F hanti F' hanti' f).mp hf.continuous,
    fun hf ↦ uniformContinuous_monoidHom_of_continuous
      ((continuous_adicTopology_iff F hanti F' hanti' f).mpr hf)⟩

private lemma commutator_commutator_le_of_rotate (H₁ H₂ H₃ N : Subgroup G) [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  let π := QuotientGroup.mk' N
  have h1' : ⁅⁅H₂.map π, H₃.map π⁆, H₁.map π⁆ = ⊥ := by
    rwa [← map_commutator, ← map_commutator, _root_.Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have h2' : ⁅⁅H₃.map π, H₁.map π⁆, H₂.map π⁆ = ⊥ := by
    rwa [← map_commutator, ← map_commutator, _root_.Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have h3 := commutator_commutator_eq_bot_of_rotate h1' h2'
  rwa [← map_commutator, ← map_commutator, _root_.Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk'] at h3

/-- The lower central series `(⊤ : Subgroup G).lowerCentralSeries` of any group `G` is a strongly
central filtration. -/
theorem isStronglyCentralFiltration_lowerCentralSeries :
    IsStronglyCentralFiltration ((⊤ : Subgroup G).lowerCentralSeries) := by
  refine ⟨lowerCentralSeries_zero ⊤, lowerCentralSeries_antitone ⊤, fun m n ↦ ?_⟩
  induction n generalizing m with
  | zero =>
    simp [lowerCentralSeries_zero, lowerCentralSeries_succ]
  | succ n ih =>
    have h1 : ⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G).lowerCentralSeries m⁆,
        (⊤ : Subgroup G).lowerCentralSeries n⁆ ≤
        (⊤ : Subgroup G).lowerCentralSeries (m + (n + 1) + 1) := by
      rw [commutator_comm ⊤, ← lowerCentralSeries_succ ⊤ m,
        show m + (n + 1) + 1 = (m + 1) + n + 1 by omega]
      exact ih (m + 1)
    have h2 :
        ⁅⁅(⊤ : Subgroup G).lowerCentralSeries m, (⊤ : Subgroup G).lowerCentralSeries n⁆,
          (⊤ : Subgroup G)⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries (m + (n + 1) + 1) := by
      rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, lowerCentralSeries_succ]
      exact commutator_mono (ih m) le_rfl
    rw [lowerCentralSeries_succ, commutator_comm]
    exact commutator_commutator_le_of_rotate _ _ _ _ h1 h2

/-- The lower central series `(⊤ : Subgroup G).lowerCentralSeries` of any group `G` is a principal
filtration. -/
instance isPrincipalFiltration_lowerCentralSeries :
    IsPrincipalFiltration ((⊤ : Subgroup G).lowerCentralSeries) :=
  isStronglyCentralFiltration_lowerCentralSeries.isPrincipalFiltration

/-- For a nilpotent group `G`, the lower central series `(⊤ : Subgroup G).lowerCentralSeries` is a
separated filtration. -/
theorem isSeparatedFiltration_lowerCentralSeries [hG : Group.IsNilpotent G] :
    IsSeparatedFiltration ((⊤ : Subgroup G).lowerCentralSeries) := by
  rw [isSeparatedFiltration_iff]
  rcases nilpotent_iff_lowerCentralSeries.mp hG with ⟨n, hn⟩
  exact le_bot_iff.mp ((iInf_le _ n).trans_eq hn)

/-- For any natural number `p`, the lower `p`-central series
`(⊤ : Subgroup G).pLowerCentralSeries p` of `G` is a principal filtration. -/
instance isPrincipalFiltration_pLowerCentralSeries (p : ℕ) :
    IsPrincipalFiltration ((⊤ : Subgroup G).pLowerCentralSeries p) where
  zero_eq_top := pLowerCentralSeries_zero p ⊤
  antitone := pLowerCentralSeries_antitone p ⊤
  normal := fun n ↦ pLowerCentralSeries_normal p ⊤ n

/-- For a prime `p` and a finite `p`-group `G`, the lower `p`-central series
`(⊤ : Subgroup G).pLowerCentralSeries p` is a separated filtration. -/
theorem isSeparatedFiltration_pLowerCentralSeries {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) :
    IsSeparatedFiltration ((⊤ : Subgroup G).pLowerCentralSeries p) := by
  rw [isSeparatedFiltration_iff]
  have htop : IsPGroup p (⊤ : Subgroup G) := hG.to_subgroup ⊤
  rcases htop.exists_pLowerCentralSeries_eq_bot with ⟨n, hn⟩
  exact le_bot_iff.mp ((iInf_le _ n).trans_eq hn)

section DegreeFiltration

universe u

/-- The degree filtration `TauCeti.CompletedGroup.degreeFiltration T` of the completed group of a
tower `T : ℕᵒᵖ ⥤ GrpCat.{u}` is a principal filtration. -/
instance isPrincipalFiltration_degreeFiltration (T : ℕᵒᵖ ⥤ GrpCat.{u}) :
    IsPrincipalFiltration (TauCeti.CompletedGroup.degreeFiltration T) where
  zero_eq_top := TauCeti.CompletedGroup.degreeFiltration_zero T
  antitone := TauCeti.CompletedGroup.degreeFiltration_antitone T
  normal := fun n ↦ TauCeti.CompletedGroup.degreeFiltration_normal T n

/-- The degree filtration `TauCeti.CompletedGroup.degreeFiltration T` of the completed group of a
tower `T : ℕᵒᵖ ⥤ GrpCat.{u}` is separated. -/
theorem isSeparatedFiltration_degreeFiltration (T : ℕᵒᵖ ⥤ GrpCat.{u}) :
    IsSeparatedFiltration (TauCeti.CompletedGroup.degreeFiltration T) := by
  rw [isSeparatedFiltration_iff]
  exact TauCeti.CompletedGroup.iInf_degreeFiltration T

end DegreeFiltration

/-- The constant filtration `fun _ : ℕ ↦ (⊤ : Subgroup G)` on any group `G` is a principal
filtration. -/
instance isPrincipalFiltration_const_top :
    IsPrincipalFiltration (fun _ : ℕ ↦ (⊤ : Subgroup G)) where
  zero_eq_top := rfl
  antitone := antitone_const
  normal := fun _ ↦ inferInstance

/-- On a nontrivial group `G`, the constant trivial sequence `fun _ : ℕ ↦ (⊥ : Subgroup G)` is not
a principal filtration because its degree-zero term is not `⊤`. -/
theorem not_isPrincipalFiltration_const_bot [Nontrivial G] :
    ¬ IsPrincipalFiltration (fun _ : ℕ ↦ (⊥ : Subgroup G)) := by
  intro h
  exact bot_ne_top h.zero_eq_top

/-- On a nontrivial group `G`, the constant filtration `fun _ : ℕ ↦ (⊤ : Subgroup G)` is not
separated. -/
theorem not_isSeparatedFiltration_const_top [Nontrivial G] :
    ¬ IsSeparatedFiltration (fun _ : ℕ ↦ (⊤ : Subgroup G)) := by
  rw [isSeparatedFiltration_iff, iInf_const]
  exact top_ne_bot

/-- On any non-abelian group `G` (`⁅(⊤ : Subgroup G), ⊤⁆ ≠ ⊥`), the principal filtration jumping
from `⊤` at degree `0` to `⊥` at all positive degrees is not strongly central. -/
theorem not_isStronglyCentralFiltration_single_bot
    (hcomm : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥) :
    ¬ IsStronglyCentralFiltration (fun n : ℕ ↦ if n = 0 then (⊤ : Subgroup G) else ⊥) := by
  intro h
  have h00 := h.2.2 0 0
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h00
  exact hcomm (le_bot_iff.mp h00)

/-- On a nontrivial group `G`, the filtration-adic topology of the constant filtration
`fun _ : ℕ ↦ (⊤ : Subgroup G)` is not Hausdorff. -/
theorem not_t2Space_adicTopology_const_top [Nontrivial G] :
    ¬ @T2Space G (adicTopology (fun _ : ℕ ↦ (⊤ : Subgroup G)) antitone_const) := by
  rw [t2Space_adicTopology_iff, ← isSeparatedFiltration_iff]
  exact not_isSeparatedFiltration_const_top

/-- The dyadic filtration on `Multiplicative ℤ`, sending `n : ℕ` to the cyclic subgroup
generated by `Multiplicative.ofAdd ((2 : ℤ) ^ n)` (corresponding to `2 ^ n • ℤ ⊆ ℤ`). -/
@[expose]
def dyadicZFiltration (n : ℕ) : Subgroup (Multiplicative ℤ) :=
  zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ n))

/-- Explicit equational unfolding of `dyadicZFiltration`. -/
lemma dyadicZFiltration_def (n : ℕ) :
    dyadicZFiltration n = zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ n)) :=
  rfl

/-- An element of `Multiplicative ℤ` belongs to `dyadicZFiltration n` if and only if
`(2 : ℤ) ^ n` divides its underlying integer. -/
@[simp, grind =]
lemma mem_dyadicZFiltration_iff {n : ℕ} {x : Multiplicative ℤ} :
    x ∈ dyadicZFiltration n ↔ ((2 : ℤ) ^ n) ∣ Multiplicative.toAdd x := by
  rw [dyadicZFiltration, mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have h := congrArg Multiplicative.toAdd hk
    simpa [mul_comm] using h.symm
  · apply Multiplicative.toAdd.injective
    simpa [mul_comm] using hk.symm

/-- The dyadic filtration `dyadicZFiltration` on `Multiplicative ℤ` is a principal filtration. -/
instance isPrincipalFiltration_dyadicZFiltration :
    IsPrincipalFiltration dyadicZFiltration where
  zero_eq_top := by
    ext x
    simp [mem_dyadicZFiltration_iff]
  antitone := by
    intro m n hmn x hx
    rw [mem_dyadicZFiltration_iff] at hx ⊢
    exact (pow_dvd_pow (2 : ℤ) hmn).trans hx
  normal := fun _ ↦ inferInstance

/-- The dyadic filtration `dyadicZFiltration` on `Multiplicative ℤ` is separated. -/
theorem isSeparatedFiltration_dyadicZFiltration :
    IsSeparatedFiltration dyadicZFiltration := by
  rw [isSeparatedFiltration_iff, eq_bot_iff]
  intro x hx
  rw [mem_bot]
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  by_contra hne
  have habs : 0 < (Multiplicative.toAdd x).natAbs := Int.natAbs_pos.mpr hne
  have hdvd : (2 : ℤ) ^ (Multiplicative.toAdd x).natAbs ∣ Multiplicative.toAdd x :=
    mem_dyadicZFiltration_iff.mp (mem_iInf.mp hx (Multiplicative.toAdd x).natAbs)
  have hdvd_nat : 2 ^ (Multiplicative.toAdd x).natAbs ∣ (Multiplicative.toAdd x).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have hle : 2 ^ (Multiplicative.toAdd x).natAbs ≤ (Multiplicative.toAdd x).natAbs :=
    Nat.le_of_dvd habs hdvd_nat
  exact (Nat.lt_two_pow_self (n := (Multiplicative.toAdd x).natAbs)).not_ge hle

/-- Equipped with the dyadic filtration-adic topology, `Multiplicative ℤ` is Hausdorff
(`T2Space`). -/
theorem t2Space_adicTopology_dyadicZFiltration :
    @T2Space (Multiplicative ℤ)
      (adicTopology dyadicZFiltration IsPrincipalFiltration.antitone) :=
  (t2Space_adicTopology_iff dyadicZFiltration IsPrincipalFiltration.antitone).mpr
    isSeparatedFiltration_dyadicZFiltration

/-- Every term `dyadicZFiltration n` of the dyadic filtration on `Multiplicative ℤ` is nontrivial
(`≠ ⊥`). -/
theorem dyadicZFiltration_ne_bot (n : ℕ) : dyadicZFiltration n ≠ ⊥ := by
  intro h
  have hmem : Multiplicative.ofAdd ((2 : ℤ) ^ n) ∈ dyadicZFiltration n := mem_zpowers _
  rw [h, mem_bot] at hmem
  have hzero : ((2 : ℤ) ^ n) = 0 := by simpa using congrArg Multiplicative.toAdd hmem
  exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hzero

/-- Equipped with the dyadic filtration-adic topology, `Multiplicative ℤ` is not discrete. -/
theorem not_discreteTopology_adicTopology_dyadicZFiltration :
    ¬ @DiscreteTopology (Multiplicative ℤ)
      (adicTopology dyadicZFiltration IsPrincipalFiltration.antitone) := by
  rw [discreteTopology_adicTopology_iff]
  rintro ⟨n, hn⟩
  exact dyadicZFiltration_ne_bot n hn

end ContinuityAndExamples

end PaperLib.Subgroup
