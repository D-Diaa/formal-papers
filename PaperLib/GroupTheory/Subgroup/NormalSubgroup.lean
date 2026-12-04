module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.JordanHolder

import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# Lattice of Normal Subgroups and Jordan–Hölder Structure

This module defines the bundled complete modular lattice `PaperLib.NormalSubgroup G` of normal
subgroups of a group $G$, proves Dedekind's modular law on `PaperLib.NormalSubgroup G`, and
establishes the second isomorphism theorem and Jordan–Hölder theorem for principal composition
series.

## Main declarations

- `PaperLib.NormalSubgroup`, `PaperLib.NormalSubgroup.coe_sup`,
  `PaperLib.NormalSubgroup.coe_mul_comm`: bundled normal subgroups of a group $G$, equipped with
  `SetLike`, `SubgroupClass`, and `CompleteLattice` instances, with binary join equal to the
  commutative pointwise product $M N = N M$.
- `PaperLib.NormalSubgroup.ofSubgroup`, `PaperLib.NormalSubgroup.comap`,
  `PaperLib.NormalSubgroup.comap_bot`, `PaperLib.NormalSubgroup.comap_sInf`,
  `PaperLib.NormalSubgroup.comap_iInf`, `PaperLib.NormalSubgroup.mapOfSurjective`,
  `PaperLib.NormalSubgroup.mapOfSurjective_sup`, `PaperLib.NormalSubgroup.mapOfSurjective_sSup`,
  `PaperLib.NormalSubgroup.mapOfSurjective_iSup`, `PaperLib.NormalSubgroup.equivSubgroup`:
  constructor from a `[N.Normal]` subgroup, complete-infimum-preserving pullback,
  complete-join-preserving pushforward along a surjective homomorphism, and order isomorphism with
  `Subgroup A` for commutative groups.
- `PaperLib.NormalSubgroup.FactorQuotient`, `PaperLib.NormalSubgroup.factorQuotientEquivSubgroupOf`:
  principal factor quotient $\mathcal{Q}(M, N) = N / (M \cap N)$ and its canonical isomorphism with
  the subquotient `↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup`.
- `PaperLib.NormalSubgroup.sup_inf_assoc_of_le`,
  `PaperLib.NormalSubgroup.instIsModularLatticeNormalSubgroup`: Dedekind modularity
  $(H \sqcup K) \sqcap N = H \sqcup (K \sqcap N)$ for $H \le N$, yielding an automatic
  `JordanHolderLattice (PaperLib.NormalSubgroup G)` instance with covering steps `· ⋖ ·`.
- `PaperLib.NormalSubgroup.quotientInfEquivSupQuotient`,
  `PaperLib.JordanHolderLattice.Iso.normalSubgroupMulEquiv`,
  `PaperLib.CompositionSeries.principal_jordan_holder`: explicit second isomorphism on normal
  subgroups, multiplicative equivalence of subquotients across `JordanHolderLattice.Iso`, and the
  Jordan–Hölder theorem for principal composition series.

## References

- N. Bourbaki, *Algebra I, Chapters 1–3*, Springer-Verlag, Berlin, 1998.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag, New York, 1982.
- R. Schmidt, *Subgroup Lattices of Groups*, Walter de Gruyter, Berlin, 1994.
-/

public section

open scoped Pointwise

namespace PaperLib

/-- A bundled normal subgroup of a group $G$. -/
structure NormalSubgroup (G : Type*) [Group G] extends Subgroup G where
  /-- A bundled `NormalSubgroup` is normal in the ambient group $G$. -/
  isNormal' : toSubgroup.Normal := by infer_instance

namespace NormalSubgroup

section Basic

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The forgetful projection from `NormalSubgroup G` to `Subgroup G` is injective. -/
theorem toSubgroup_injective :
    Function.Injective (toSubgroup : NormalSubgroup G → Subgroup G) := by
  rintro ⟨N₁, _⟩ ⟨N₂, _⟩ h
  cases h
  rfl

/-- Two normal subgroups are equal if and only if their underlying subgroups coincide. -/
@[simp, grind =]
theorem toSubgroup_inj {M N : NormalSubgroup G} :
    M.toSubgroup = N.toSubgroup ↔ M = N :=
  toSubgroup_injective.eq_iff

/-- Underlying-set membership on `NormalSubgroup G`. -/
instance instSetLikeNormalSubgroup : SetLike (NormalSubgroup G) G where
  coe N := N.toSubgroup
  coe_injective _ _ h := toSubgroup_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `NormalSubgroup G`. -/
instance instPartialOrderNormalSubgroup : PartialOrder (NormalSubgroup G) :=
  PartialOrder.ofSetLike (NormalSubgroup G)

/-- `NormalSubgroup G` forms a `SubgroupClass` of $G$. -/
instance instSubgroupClassNormalSubgroup : SubgroupClass (NormalSubgroup G) G where
  mul_mem {N} := N.toSubgroup.mul_mem
  one_mem N := N.toSubgroup.one_mem
  inv_mem {N} := N.toSubgroup.inv_mem

/-- Coercion from `NormalSubgroup G` to `Subgroup G`. -/
instance instCoeOutNormalSubgroupSubgroup : CoeOut (NormalSubgroup G) (Subgroup G) where
  coe := toSubgroup

/-- The underlying subgroup of every `N : NormalSubgroup G` is normal in $G$. -/
instance instNormalToSubgroup (N : NormalSubgroup G) : N.toSubgroup.Normal :=
  N.isNormal'

/-- Two normal subgroups are equal if and only if they have the same elements. -/
@[ext]
theorem ext {M N : NormalSubgroup G} (h : ∀ x : G, x ∈ M ↔ x ∈ N) : M = N :=
  SetLike.ext h

/-- Membership in `N.toSubgroup` agrees with membership in `N : NormalSubgroup G`. -/
@[simp, grind =]
theorem mem_toSubgroup {N : NormalSubgroup G} {x : G} :
    x ∈ N.toSubgroup ↔ x ∈ N :=
  Iff.rfl

/-- The underlying set of `N.toSubgroup` coincides with the coercion `(N : Set G)`. -/
@[simp]
theorem coe_toSubgroup (N : NormalSubgroup G) :
    (N.toSubgroup : Set G) = (N : Set G) :=
  rfl

/-- Inclusion of underlying subgroups is equivalent to order comparison in `NormalSubgroup G`. -/
@[simp, grind =]
theorem toSubgroup_le {M N : NormalSubgroup G} :
    M.toSubgroup ≤ N.toSubgroup ↔ M ≤ N :=
  Iff.rfl

/-- Strict inclusion of underlying subgroups is equivalent to strict order in `NormalSubgroup G`. -/
@[simp, grind =]
theorem toSubgroup_lt {M N : NormalSubgroup G} :
    M.toSubgroup < N.toSubgroup ↔ M < N :=
  Iff.rfl

/-- Bundle a subgroup $N \le G$ carrying `[N.Normal]` as an element of `NormalSubgroup G`. -/
@[expose]
def ofSubgroup (N : Subgroup G) [N.Normal] : NormalSubgroup G :=
  ⟨N, inferInstance⟩

/-- Explicit equational unfolding of `NormalSubgroup.ofSubgroup`. -/
theorem ofSubgroup_def (N : Subgroup G) [N.Normal] :
    ofSubgroup N = ⟨N, inferInstance⟩ :=
  rfl

/-- The underlying subgroup of `ofSubgroup N` is `N`. -/
@[simp, grind =]
theorem toSubgroup_ofSubgroup (N : Subgroup G) [N.Normal] :
    (ofSubgroup N).toSubgroup = N :=
  rfl

/-- Membership in `ofSubgroup N` is equivalent to membership in `N`. -/
@[simp, grind =]
theorem mem_ofSubgroup (N : Subgroup G) [N.Normal] {x : G} :
    x ∈ ofSubgroup N ↔ x ∈ N :=
  Iff.rfl

/-- Re-bundling `N.toSubgroup` via `ofSubgroup` recovers `N`. -/
@[simp]
theorem ofSubgroup_toSubgroup (N : NormalSubgroup G) :
    ofSubgroup N.toSubgroup = N :=
  rfl

/-- Order comparison on `ofSubgroup` coincides with subgroup inclusion. -/
@[simp]
theorem ofSubgroup_le_ofSubgroup {M N : Subgroup G} [M.Normal] [N.Normal] :
    ofSubgroup M ≤ ofSubgroup N ↔ M ≤ N :=
  Iff.rfl

/-- `NormalSubgroup.ofSubgroup` is injective on normal subgroups of $G$. -/
@[simp]
theorem ofSubgroup_inj {M N : Subgroup G} [M.Normal] [N.Normal] :
    ofSubgroup M = ofSubgroup N ↔ M = N :=
  ⟨congrArg toSubgroup, fun h ↦ by subst h; rfl⟩

/-- The whole group $\top$ as a normal subgroup of $G$. -/
instance instTopNormalSubgroup : Top (NormalSubgroup G) where
  top := ofSubgroup ⊤

/-- The trivial subgroup $\bot$ as a normal subgroup of $G$. -/
instance instBotNormalSubgroup : Bot (NormalSubgroup G) where
  bot := ofSubgroup ⊥

/-- Intersection $M \sqcap N$ of two normal subgroups. -/
instance instInfNormalSubgroup : Min (NormalSubgroup G) where
  min M N := ofSubgroup (M.toSubgroup ⊓ N.toSubgroup)

/-- Join $M \sqcup N$ of two normal subgroups. -/
instance instSupNormalSubgroup : Max (NormalSubgroup G) where
  max M N := ofSubgroup (M.toSubgroup ⊔ N.toSubgroup)

/-- Infimum of a set of normal subgroups. -/
instance instInfSetNormalSubgroup : InfSet (NormalSubgroup G) where
  sInf S := ⟨⨅ N ∈ S, N.toSubgroup,
    Subgroup.normal_iInf_normal fun N ↦ Subgroup.normal_iInf_normal fun _ ↦ N.isNormal'⟩

/-- Supremum of a set of normal subgroups. -/
instance instSupSetNormalSubgroup : SupSet (NormalSubgroup G) where
  sSup S := ⟨⨆ N ∈ S, N.toSubgroup,
    Subgroup.biSup_normal S toSubgroup fun N _ ↦ N.isNormal'⟩

/-- Inhabited instance on `NormalSubgroup G` defaulted to $\bot$. -/
instance instInhabitedNormalSubgroup : Inhabited (NormalSubgroup G) where
  default := ⊥

/-- The underlying subgroup of `⊤ : NormalSubgroup G` is `⊤ : Subgroup G`. -/
@[simp, grind =]
theorem toSubgroup_top : (⊤ : NormalSubgroup G).toSubgroup = ⊤ :=
  rfl

/-- The underlying subgroup of `⊥ : NormalSubgroup G` is `⊥ : Subgroup G`. -/
@[simp, grind =]
theorem toSubgroup_bot : (⊥ : NormalSubgroup G).toSubgroup = ⊥ :=
  rfl

/-- The underlying subgroup of a binary meet `M ⊓ N` is `M.toSubgroup ⊓ N.toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_inf (M N : NormalSubgroup G) :
    (M ⊓ N).toSubgroup = M.toSubgroup ⊓ N.toSubgroup :=
  rfl

/-- The underlying subgroup of a binary join `M ⊔ N` is `M.toSubgroup ⊔ N.toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_sup (M N : NormalSubgroup G) :
    (M ⊔ N).toSubgroup = M.toSubgroup ⊔ N.toSubgroup :=
  rfl

/-- The underlying subgroup of `sInf S` is the indexed intersection over `N ∈ S`. -/
@[simp, grind =]
theorem toSubgroup_sInf (S : Set (NormalSubgroup G)) :
    (sInf S).toSubgroup = ⨅ N ∈ S, N.toSubgroup :=
  rfl

/-- The underlying subgroup of `sSup S` is the indexed join over `N ∈ S`. -/
@[simp, grind =]
theorem toSubgroup_sSup (S : Set (NormalSubgroup G)) :
    (sSup S).toSubgroup = ⨆ N ∈ S, N.toSubgroup :=
  rfl

/-- Lattice structure on `NormalSubgroup G` induced by `toSubgroup`. -/
instance instLatticeNormalSubgroup : Lattice (NormalSubgroup G) :=
  toSubgroup_injective.lattice toSubgroup .rfl .rfl toSubgroup_sup toSubgroup_inf

/-- Bounded order structure on `NormalSubgroup G` with $\bot$ and $\top$. -/
instance instBoundedOrderNormalSubgroup : BoundedOrder (NormalSubgroup G) :=
  BoundedOrder.lift toSubgroup (fun _ _ ↦ id) toSubgroup_top toSubgroup_bot

/-- Complete lattice structure on `NormalSubgroup G`. -/
instance instCompleteLatticeNormalSubgroup : CompleteLattice (NormalSubgroup G) :=
  toSubgroup_injective.completeLattice toSubgroup .rfl .rfl toSubgroup_sup toSubgroup_inf
    toSubgroup_sSup toSubgroup_sInf toSubgroup_top toSubgroup_bot

/-- The underlying subgroup of an indexed infimum `⨅ i, f i` is `⨅ i, (f i).toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_iInf {ι : Sort*} (f : ι → NormalSubgroup G) :
    (⨅ i, f i).toSubgroup = ⨅ i, (f i).toSubgroup := by
  change (sInf (Set.range f)).toSubgroup = ⨅ i, (f i).toSubgroup
  rw [toSubgroup_sInf, iInf_range]

/-- The underlying subgroup of an indexed supremum `⨆ i, f i` is `⨆ i, (f i).toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_iSup {ι : Sort*} (f : ι → NormalSubgroup G) :
    (⨆ i, f i).toSubgroup = ⨆ i, (f i).toSubgroup := by
  change (sSup (Set.range f)).toSubgroup = ⨆ i, (f i).toSubgroup
  rw [toSubgroup_sSup, iSup_range]

/-- Bundling `⊤ : Subgroup G` via `ofSubgroup` yields `⊤ : NormalSubgroup G`. -/
@[simp]
theorem ofSubgroup_top : ofSubgroup (⊤ : Subgroup G) = ⊤ :=
  rfl

/-- Bundling `⊥ : Subgroup G` via `ofSubgroup` yields `⊥ : NormalSubgroup G`. -/
@[simp]
theorem ofSubgroup_bot : ofSubgroup (⊥ : Subgroup G) = ⊥ :=
  rfl

/-- An element belongs to `⊥ : NormalSubgroup G` if and only if it equals `1`. -/
@[simp]
theorem mem_bot {x : G} : x ∈ (⊥ : NormalSubgroup G) ↔ x = 1 :=
  Subgroup.mem_bot

/-- Every element of $G$ belongs to `⊤ : NormalSubgroup G`. -/
@[simp]
theorem mem_top (x : G) : x ∈ (⊤ : NormalSubgroup G) :=
  Subgroup.mem_top x

/-- Membership in `M ⊓ N` is equivalent to membership in both `M` and `N`. -/
@[simp]
theorem mem_inf {M N : NormalSubgroup G} {x : G} : x ∈ M ⊓ N ↔ x ∈ M ∧ x ∈ N :=
  Iff.rfl

/-- For normal subgroups $M, N \trianglelefteq G$, the underlying set of their join $M \sqcup N$
equals their pointwise product $M N$. -/
theorem coe_sup (M N : NormalSubgroup G) :
    ((M ⊔ N : NormalSubgroup G) : Set G) = (M : Set G) * (N : Set G) :=
  Subgroup.mul_normal M.toSubgroup N.toSubgroup

/-- Pointwise multiplication of underlying sets of normal subgroups $M, N \trianglelefteq G$ is
commutative: $M N = N M$. -/
theorem coe_mul_comm (M N : NormalSubgroup G) :
    (M : Set G) * (N : Set G) = (N : Set G) * (M : Set G) := by
  rw [← coe_sup, sup_comm, coe_sup]

/-- On a nontrivial group $G$, the lattice `NormalSubgroup G` is nontrivial ($\bot \ne \top$). -/
instance instNontrivialNormalSubgroup [Nontrivial G] : Nontrivial (NormalSubgroup G) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg toSubgroup h)⟩

/-- On a subsingleton group $G$, `NormalSubgroup G` is a `Unique` type. -/
instance instUniqueNormalSubgroup [Subsingleton G] : Unique (NormalSubgroup G) where
  default := ⊥
  uniq N := toSubgroup_injective (Subsingleton.elim N.toSubgroup ⊥)

/-- Pullback of a normal subgroup along a group homomorphism $f : G \to H$. -/
@[expose]
def comap (f : G →* H) (N : NormalSubgroup H) : NormalSubgroup G :=
  ⟨N.toSubgroup.comap f, N.isNormal'.comap f⟩

/-- Explicit equational unfolding of `NormalSubgroup.comap`. -/
theorem comap_def (f : G →* H) (N : NormalSubgroup H) :
    N.comap f = ⟨N.toSubgroup.comap f, N.isNormal'.comap f⟩ :=
  rfl

/-- The underlying subgroup of `N.comap f` is `N.toSubgroup.comap f`. -/
@[simp, grind =]
theorem toSubgroup_comap (f : G →* H) (N : NormalSubgroup H) :
    (N.comap f).toSubgroup = N.toSubgroup.comap f :=
  rfl

/-- Membership in `N.comap f` is equivalent to `f x ∈ N`. -/
@[simp, grind =]
theorem mem_comap {f : G →* H} {N : NormalSubgroup H} {x : G} :
    x ∈ N.comap f ↔ f x ∈ N :=
  Iff.rfl

/-- Pulling back a normal subgroup along the identity homomorphism leaves it unchanged. -/
@[simp]
theorem comap_id (N : NormalSubgroup G) : N.comap (MonoidHom.id G) = N :=
  toSubgroup_injective (Subgroup.comap_id N.toSubgroup)

/-- Pullback of normal subgroups is contravariant with respect to homomorphism composition. -/
theorem comap_comp (g : H →* K) (f : G →* H) (N : NormalSubgroup K) :
    N.comap (g.comp f) = (N.comap g).comap f :=
  rfl

/-- Pullback of normal subgroups along a homomorphism $f : G \to H$ is monotone. -/
theorem comap_mono {f : G →* H} : Monotone (comap f) :=
  fun _ _ h ↦ Subgroup.comap_mono h

/-- The preimage of `⊤ : NormalSubgroup H` along any homomorphism is `⊤`. -/
@[simp]
theorem comap_top (f : G →* H) : (⊤ : NormalSubgroup H).comap f = ⊤ :=
  rfl

/-- The preimage of `⊥ : NormalSubgroup H` along $f : G \to H$ is `ofSubgroup f.ker`. -/
@[simp]
theorem comap_bot (f : G →* H) : (⊥ : NormalSubgroup H).comap f = ofSubgroup f.ker :=
  rfl

/-- Pullback of normal subgroups commutes with binary meets. -/
@[simp]
theorem comap_inf (f : G →* H) (M N : NormalSubgroup H) :
    (M ⊓ N).comap f = M.comap f ⊓ N.comap f :=
  rfl

/-- Preimage of normal subgroups along a homomorphism $f : G \to H$ commutes with `sInf`. -/
@[simp]
theorem comap_sInf (f : G →* H) (S : Set (NormalSubgroup H)) :
    (sInf S).comap f = ⨅ N ∈ S, N.comap f := by
  apply toSubgroup_injective
  simp [Subgroup.comap_iInf]

/-- Preimage of normal subgroups along a homomorphism $f : G \to H$ commutes with arbitrary
indexed infima. -/
@[simp]
theorem comap_iInf {ι : Sort*} (f : G →* H) (F : ι → NormalSubgroup H) :
    (⨅ i, F i).comap f = ⨅ i, (F i).comap f := by
  apply toSubgroup_injective
  simp [Subgroup.comap_iInf]

/-- Pushforward of a normal subgroup along a surjective group homomorphism $f : G \to H$. -/
@[expose]
def mapOfSurjective {f : G →* H} (hf : Function.Surjective f) (N : NormalSubgroup G) :
    NormalSubgroup H :=
  ⟨N.toSubgroup.map f, N.isNormal'.map f hf⟩

/-- Explicit equational unfolding of `NormalSubgroup.mapOfSurjective`. -/
theorem mapOfSurjective_def {f : G →* H} (hf : Function.Surjective f) (N : NormalSubgroup G) :
    N.mapOfSurjective hf = ⟨N.toSubgroup.map f, N.isNormal'.map f hf⟩ :=
  rfl

/-- The underlying subgroup of `N.mapOfSurjective hf` is `N.toSubgroup.map f`. -/
@[simp, grind =]
theorem toSubgroup_mapOfSurjective {f : G →* H} (hf : Function.Surjective f)
    (N : NormalSubgroup G) :
    (N.mapOfSurjective hf).toSubgroup = N.toSubgroup.map f :=
  rfl

/-- An element belongs to `N.mapOfSurjective hf` if and only if it is the image of some `x ∈ N`. -/
@[simp, grind =]
theorem mem_mapOfSurjective {f : G →* H} (hf : Function.Surjective f)
    {N : NormalSubgroup G} {y : H} :
    y ∈ N.mapOfSurjective hf ↔ ∃ x ∈ N, f x = y :=
  Subgroup.mem_map

/-- Direct image of normal subgroups along a surjective homomorphism is monotone. -/
theorem mapOfSurjective_mono {f : G →* H} (hf : Function.Surjective f) :
    Monotone (mapOfSurjective hf) :=
  fun _ _ h ↦ Subgroup.map_mono h

/-- Direct image of `⊥ : NormalSubgroup G` along a surjective homomorphism is `⊥`. -/
@[simp]
theorem mapOfSurjective_bot {f : G →* H} (hf : Function.Surjective f) :
    (⊥ : NormalSubgroup G).mapOfSurjective hf = ⊥ :=
  toSubgroup_injective (Subgroup.map_bot f)

/-- Direct image of `⊤ : NormalSubgroup G` along a surjective homomorphism is `⊤`. -/
@[simp]
theorem mapOfSurjective_top {f : G →* H} (hf : Function.Surjective f) :
    (⊤ : NormalSubgroup G).mapOfSurjective hf = ⊤ :=
  toSubgroup_injective (Subgroup.map_top_of_surjective f hf)

/-- Direct image of normal subgroups along a surjective homomorphism commutes with binary joins. -/
@[simp]
theorem mapOfSurjective_sup {f : G →* H} (hf : Function.Surjective f)
    (M N : NormalSubgroup G) :
    (M ⊔ N).mapOfSurjective hf = M.mapOfSurjective hf ⊔ N.mapOfSurjective hf :=
  toSubgroup_injective (Subgroup.map_sup M.toSubgroup N.toSubgroup f)

/-- Direct image of normal subgroups along a surjective homomorphism commutes with `sSup`. -/
@[simp]
theorem mapOfSurjective_sSup {f : G →* H} (hf : Function.Surjective f)
    (S : Set (NormalSubgroup G)) :
    (sSup S).mapOfSurjective hf = ⨆ N ∈ S, N.mapOfSurjective hf := by
  apply toSubgroup_injective
  simp [Subgroup.map_iSup]

/-- Direct image of normal subgroups along a surjective homomorphism commutes with arbitrary
indexed suprema. -/
@[simp]
theorem mapOfSurjective_iSup {ι : Sort*} {f : G →* H} (hf : Function.Surjective f)
    (F : ι → NormalSubgroup G) :
    (⨆ i, F i).mapOfSurjective hf = ⨆ i, (F i).mapOfSurjective hf := by
  apply toSubgroup_injective
  simp [Subgroup.map_iSup]

/-- For a commutative group $A$, every subgroup is normal, giving an order isomorphism
`NormalSubgroup A ≃o Subgroup A`. -/
@[expose]
def equivSubgroup (A : Type*) [CommGroup A] : NormalSubgroup A ≃o Subgroup A where
  toFun := toSubgroup
  invFun N := ⟨N, Subgroup.normal_of_isMulCommutative N⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Applying `NormalSubgroup.equivSubgroup A` extracts the underlying subgroup. -/
@[simp]
theorem equivSubgroup_apply {A : Type*} [CommGroup A] (N : NormalSubgroup A) :
    equivSubgroup A N = N.toSubgroup :=
  rfl

/-- The underlying subgroup of `(NormalSubgroup.equivSubgroup A).symm N` is `N`. -/
@[simp]
theorem equivSubgroup_symm_apply {A : Type*} [CommGroup A] (N : Subgroup A) :
    ((equivSubgroup A).symm N).toSubgroup = N :=
  rfl

/-- The principal factor quotient $\mathcal{Q}(M, N) = N / (M \cap N)$ associated to an ordered
pair $(M, N)$ of normal subgroups of $G$, defined uniformly without requiring $M \le N$. -/
@[expose]
def FactorQuotient (M N : NormalSubgroup G) : Type _ :=
  ↥N.toSubgroup ⧸ (M ⊓ N).toSubgroup.subgroupOf N.toSubgroup

/-- Group structure on the principal factor quotient `FactorQuotient M N`. -/
instance instGroupFactorQuotient (M N : NormalSubgroup G) : Group (FactorQuotient M N) :=
  inferInstanceAs (Group (↥N.toSubgroup ⧸ (M ⊓ N).toSubgroup.subgroupOf N.toSubgroup))

/-- Commutative group structure on `FactorQuotient M N` when the ambient group is commutative. -/
instance instCommGroupFactorQuotient {A : Type*} [CommGroup A] (M N : NormalSubgroup A) :
    CommGroup (FactorQuotient M N) :=
  inferInstanceAs (CommGroup (↥N.toSubgroup ⧸ (M ⊓ N).toSubgroup.subgroupOf N.toSubgroup))

/-- Canonical group isomorphism identifying the principal factor quotient `FactorQuotient M N`
($N / (M \cap N)$) with the subquotient `↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup`
(which equals $N / M$ whenever $M \le N$). -/
@[expose]
def factorQuotientEquivSubgroupOf (M N : NormalSubgroup G) :
    FactorQuotient M N ≃* ↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup :=
  QuotientGroup.quotientMulEquivOfEq (by
    rw [toSubgroup_inf, Subgroup.inf_subgroupOf_right])

/-- Explicit equational unfolding of `NormalSubgroup.factorQuotientEquivSubgroupOf`. -/
theorem factorQuotientEquivSubgroupOf_def (M N : NormalSubgroup G) :
    factorQuotientEquivSubgroupOf M N =
      QuotientGroup.quotientMulEquivOfEq (by
        rw [toSubgroup_inf, Subgroup.inf_subgroupOf_right]) :=
  rfl

/-- `NormalSubgroup.factorQuotientEquivSubgroupOf` maps the coset of `x : N.toSubgroup` to its
coset modulo `M.toSubgroup.subgroupOf N.toSubgroup`. -/
@[simp]
theorem factorQuotientEquivSubgroupOf_mk (M N : NormalSubgroup G) (x : N.toSubgroup) :
    @DFunLike.coe
        (FactorQuotient M N ≃* ↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup)
        (FactorQuotient M N)
        (fun _ ↦ ↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup)
        EquivLike.toFunLike
        (factorQuotientEquivSubgroupOf M N)
        (QuotientGroup.mk (s := (M.toSubgroup ⊓ N.toSubgroup).subgroupOf N.toSubgroup) x) =
      QuotientGroup.mk (s := M.toSubgroup.subgroupOf N.toSubgroup) x :=
  rfl

/-- The inverse of `NormalSubgroup.factorQuotientEquivSubgroupOf` sends the coset of
`x : N.toSubgroup` to its coset in `FactorQuotient M N`. -/
@[simp]
theorem factorQuotientEquivSubgroupOf_symm_mk (M N : NormalSubgroup G) (x : N.toSubgroup) :
    (factorQuotientEquivSubgroupOf M N).symm
        (QuotientGroup.mk (s := M.toSubgroup.subgroupOf N.toSubgroup) x) =
      QuotientGroup.mk (s := (M ⊓ N).toSubgroup.subgroupOf N.toSubgroup) x :=
  rfl

end Basic

section ModularAndJordanHolder

variable {G : Type*} [Group G]

/-- Dedekind's modular identity on `NormalSubgroup G`: whenever $H \le N$,
$(H \sqcup K) \sqcap N = H \sqcup (K \sqcap N)$. -/
theorem sup_inf_assoc_of_le {H K N : NormalSubgroup G} (h : H ≤ N) :
    (H ⊔ K) ⊓ N = H ⊔ (K ⊓ N) := by
  apply toSubgroup_injective
  simp only [toSubgroup_inf, toSubgroup_sup]
  calc
    (H.toSubgroup ⊔ K.toSubgroup) ⊓ N.toSubgroup
        = N.toSubgroup ⊓ (K.toSubgroup ⊔ H.toSubgroup) := by
          rw [inf_comm, sup_comm]
    _ = (N.toSubgroup ⊓ K.toSubgroup) ⊔ H.toSubgroup :=
          (Subgroup.inf_sup_assoc_of_le (Subgroup.mul_normal K.toSubgroup H.toSubgroup) h).symm
    _ = H.toSubgroup ⊔ (K.toSubgroup ⊓ N.toSubgroup) := by
          rw [sup_comm, inf_comm]

/-- The lattice `NormalSubgroup G` of normal subgroups of any group $G$ is modular. -/
instance instIsModularLatticeNormalSubgroup : IsModularLattice (NormalSubgroup G) where
  sup_inf_le_assoc_of_le _ _ h := (sup_inf_assoc_of_le h).le

/-- Explicit second isomorphism theorem for normal subgroups $H, K \trianglelefteq G$:
$K / (H \sqcap K) \simeq (H \sqcup K) / H$, acting on cosets by the subgroup inclusion
$K \hookrightarrow H \sqcup K$. -/
@[expose]
noncomputable def quotientInfEquivSupQuotient (H K : NormalSubgroup G) :
    ↥K.toSubgroup ⧸ (H ⊓ K).toSubgroup.subgroupOf K.toSubgroup ≃*
      ↥(H ⊔ K).toSubgroup ⧸ H.toSubgroup.subgroupOf (H ⊔ K).toSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [toSubgroup_inf, Subgroup.inf_subgroupOf_right])).trans <|
    (QuotientGroup.quotientInfEquivProdNormalQuotient K.toSubgroup H.toSubgroup).trans
      (QuotientGroup.equivQuotientSubgroupOfOfEq rfl (sup_comm K.toSubgroup H.toSubgroup))

/-- `NormalSubgroup.quotientInfEquivSupQuotient` sends the coset of `x : K.toSubgroup` to the coset
of its inclusion into `H ⊔ K`. -/
@[simp]
theorem quotientInfEquivSupQuotient_mk (H K : NormalSubgroup G) (x : K.toSubgroup) :
    @DFunLike.coe
        (↥K.toSubgroup ⧸ (H.toSubgroup ⊓ K.toSubgroup).subgroupOf K.toSubgroup ≃*
          ↥(H.toSubgroup ⊔ K.toSubgroup) ⧸ H.toSubgroup.subgroupOf (H.toSubgroup ⊔ K.toSubgroup))
        (↥K.toSubgroup ⧸ (H.toSubgroup ⊓ K.toSubgroup).subgroupOf K.toSubgroup)
        (fun _ ↦
          ↥(H.toSubgroup ⊔ K.toSubgroup) ⧸ H.toSubgroup.subgroupOf (H.toSubgroup ⊔ K.toSubgroup))
        EquivLike.toFunLike
        (quotientInfEquivSupQuotient H K)
        (QuotientGroup.mk (s := (H.toSubgroup ⊓ K.toSubgroup).subgroupOf K.toSubgroup) x) =
      QuotientGroup.mk
        (s := H.toSubgroup.subgroupOf (H.toSubgroup ⊔ K.toSubgroup))
        (Subgroup.inclusion (le_sup_right : K.toSubgroup ≤ H.toSubgroup ⊔ K.toSubgroup) x) :=
  rfl

end ModularAndJordanHolder

end NormalSubgroup

/-- A `JordanHolderLattice.Iso` between intervals $X = (X_1, X_2)$ and $Y = (Y_1, Y_2)$ in
`NormalSubgroup G` induces a group isomorphism between their subquotients
$X_2 / (X_1 \cap X_2) \simeq Y_2 / (Y_1 \cap Y_2)$. -/
noncomputable def JordanHolderLattice.Iso.normalSubgroupMulEquiv {G : Type*} [Group G]
    {X Y : NormalSubgroup G × NormalSubgroup G} (h : _root_.JordanHolderLattice.Iso X Y) :
    (↥X.2.toSubgroup ⧸ X.1.toSubgroup.subgroupOf X.2.toSubgroup) ≃*
      (↥Y.2.toSubgroup ⧸ Y.1.toSubgroup.subgroupOf Y.2.toSubgroup) :=
  Classical.choice <| by
    induction h with
    | rel A B hAB =>
      rcases A with ⟨x, xsy⟩
      rcases B with ⟨xiy, y⟩
      rcases hAB with ⟨_, rfl, rfl⟩
      exact ⟨(NormalSubgroup.quotientInfEquivSupQuotient x y).symm⟩
    | refl _ =>
      exact ⟨MulEquiv.refl _⟩
    | symm _ _ _ ih =>
      exact ih.map MulEquiv.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨e₁⟩ := ih₁
      obtain ⟨e₂⟩ := ih₂
      exact ⟨e₁.trans e₂⟩

/-- **Jordan–Hölder Theorem for Principal Composition Series**: any two composition series in
`NormalSubgroup G` with the same endpoints have equal length and pairing-isomorphic normal
subquotient factors. -/
theorem CompositionSeries.principal_jordan_holder {G : Type*} [Group G]
    (s₁ s₂ : _root_.CompositionSeries (NormalSubgroup G))
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    s₁.length = s₂.length ∧
      ∃ e : Fin s₁.length ≃ Fin s₂.length, ∀ i : Fin s₁.length,
        Nonempty
          ((↥(s₁ i.succ).toSubgroup ⧸
              (s₁ i.castSucc).toSubgroup.subgroupOf (s₁ i.succ).toSubgroup) ≃*
            (↥(s₂ (e i).succ).toSubgroup ⧸
              (s₂ (e i).castSucc).toSubgroup.subgroupOf (s₂ (e i).succ).toSubgroup)) := by
  have heq := _root_.CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  refine ⟨heq.length_eq, ?_⟩
  rcases heq with ⟨e, he⟩
  exact ⟨e, fun i ↦ ⟨JordanHolderLattice.Iso.normalSubgroupMulEquiv (he i)⟩⟩

end PaperLib
