module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Solvable

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Borel–Torus Levi Decompositions and Split Group Extensions

This module develops the group-theoretic structure of internal Borel–torus Levi decompositions
$B = T \ltimes U$ of subgroups $B, T, U \le G$ of a group $G$, including uniqueness of Levi torus
and unipotent factors, complementarity of $T_{\le B}$ and $U_{\le B}$ inside $B$, the canonical
Levi projection $\pi_{B, T, U} : B \to^* T$, the canonical quotient isomorphism
$B / U_{\le B} \simeq^* T$, the bundled split group extension
$1 \to U_{\le B} \to B \to T \to 1$, $\Gamma$-equivariance under multiplicative actions
stabilizing $B$, $T$, and $U$, and concrete instances on commutative groups and semidirect products
$U \rtimes_\varphi T$.

## Main declarations

- `Subgroup.IsBorelTorusLevi`, `Subgroup.isBorelTorusLevi_iff`: `Prop` mixin asserting that a
  subgroup triple $(B, T, U)$ in a group $G$ forms an internal Borel–torus Levi decomposition
  $B = T \ltimes U$ ($T \le B$, $U \le B$, $B$ solvable, $T$ commutative, $U$ normalized by $B$,
  $T \cap U = \bot$, and $B = T U$).
- `Subgroup.IsBorelTorusLevi.leviFactor`, `Subgroup.IsBorelTorusLevi.unipotentFactor`,
  `Subgroup.IsBorelTorusLevi.existsUnique_mul_decomposition`,
  `Subgroup.IsBorelTorusLevi.isComplement'_subgroupOf`,
  `Subgroup.IsBorelTorusLevi.isComplement'_subgroupOf_symm`: canonical torus and unipotent factors
  of $b \in B$, unique factorization $b = t u$, and subgroup complementarity of $T_{\le B}$ and
  $U_{\le B}$ inside $B$.
- `Subgroup.borelTorusLeviProj`, `Subgroup.borelTorusQuotientEquiv`,
  `Subgroup.borelTorusGroupExtension`, `Subgroup.borelTorusSplitting`: the surjective Levi
  projection $\pi_{B, T, U} : B \to^* T$ with kernel $U_{\le B}$, the canonical quotient
  isomorphism $B / U_{\le B} \simeq^* T$, and the bundled split `GroupExtension`
  $1 \to U_{\le B} \to B \to T \to 1$ with section $T \hookrightarrow B$.
- `Subgroup.smulSubgroupEndo`, `Subgroup.quotientSmulEndo`,
  `Subgroup.borelTorusLeviProj_smul`, `Subgroup.borelTorusQuotientEquiv_quotientSmulEndo`:
  induced subgroup and quotient endomorphisms for $\Gamma$-actions stabilizing $B$ and $U$, and
  $\Gamma$-equivariance of $\pi_{B, T, U}$ and $B / U_{\le B} \simeq^* T$.
- `Subgroup.instIsBorelTorusLeviTopTopBot`, `Subgroup.instIsBorelTorusLeviSemidirectProduct`,
  `Subgroup.exists_isBorelTorusLevi_semidirectProduct`, `Subgroup.not_isBorelTorusLevi_top`,
  `Subgroup.exists_not_isBorelTorusLevi`: canonical instances on commutative groups and semidirect
  products $U \rtimes_\varphi T$, together with non-abelian non-vacuity and non-tautology
  witnesses.

## Source correspondence

- `sec:borel-torus-levi` — Module overview of internal Borel–torus Levi decompositions, Levi
  projections, quotient isomorphisms, split extensions, and equivariant transport.
- `def:borel-torus-levi` — `Subgroup.IsBorelTorusLevi`, `Subgroup.isBorelTorusLevi_iff`,
  `Subgroup.IsBorelTorusLevi.leviFactor`, `Subgroup.IsBorelTorusLevi.leviFactor_def`,
  `Subgroup.IsBorelTorusLevi.unipotentFactor`, `Subgroup.IsBorelTorusLevi.unipotentFactor_def`,
  `Subgroup.borelTorusLeviProj`, `Subgroup.borelTorusLeviProj_def`,
  `Subgroup.borelTorusQuotientEquiv`, `Subgroup.borelTorusQuotientEquiv_def`,
  `Subgroup.borelTorusGroupExtension`, `Subgroup.borelTorusGroupExtension_def`,
  `Subgroup.borelTorusSplitting`, `Subgroup.borelTorusSplitting_def`,
  `Subgroup.smulSubgroupEndo`, `Subgroup.smulSubgroupEndo_def`,
  `Subgroup.smulSubgroupEndo_apply`, `Subgroup.quotientSmulEndo`,
  `Subgroup.quotientSmulEndo_def`, `Subgroup.quotientSmulEndo_mk`.
- `thm:borel-torus-levi-decomposition` — `Subgroup.IsBorelTorusLevi.isSolvable_borel`,
  `Subgroup.IsBorelTorusLevi.map_subgroupOf_unipotent`,
  `Subgroup.IsBorelTorusLevi.torus_mul_comm`,
  `Subgroup.IsBorelTorusLevi.torus_subtype_mul_comm`,
  `Subgroup.IsBorelTorusLevi.commGroupTorus`,
  `Subgroup.IsBorelTorusLevi.levi_torus_unique`,
  `Subgroup.IsBorelTorusLevi.levi_unipotent_unique`,
  `Subgroup.IsBorelTorusLevi.mul_leviFactor_unipotentFactor`,
  `Subgroup.IsBorelTorusLevi.leviFactor_eq_of_eq_mul`,
  `Subgroup.IsBorelTorusLevi.unipotentFactor_eq_of_eq_mul`,
  `Subgroup.IsBorelTorusLevi.leviFactor_inclusion`,
  `Subgroup.IsBorelTorusLevi.leviFactor_unipotent`,
  `Subgroup.IsBorelTorusLevi.unipotentFactor_inclusion`,
  `Subgroup.IsBorelTorusLevi.unipotentFactor_unipotent`,
  `Subgroup.IsBorelTorusLevi.existsUnique_mul_decomposition`,
  `Subgroup.IsBorelTorusLevi.isComplement'_subgroupOf`,
  `Subgroup.IsBorelTorusLevi.isComplement'_subgroupOf_symm`,
  `Subgroup.IsBorelTorusLevi.normal_subgroupOf_unipotent`,
  `Subgroup.exists_mem_unipotent_eq_borelTorusLeviProj_mul`,
  `Subgroup.borelTorusLeviProj_mk_of_eq_mul`,
  `Subgroup.borelTorusLeviProj_inclusion`,
  `Subgroup.borelTorusLeviProj_inclusion_apply`,
  `Subgroup.surjective_borelTorusLeviProj`,
  `Subgroup.ker_borelTorusLeviProj`,
  `Subgroup.borelTorusLeviProj_unipotent`,
  `Subgroup.borelTorusQuotientEquiv_mk`,
  `Subgroup.borelTorusQuotientEquiv_symm_apply`,
  `Subgroup.borelTorusGroupExtension_inl`,
  `Subgroup.borelTorusGroupExtension_rightHom`,
  `Subgroup.borelTorusSplitting_apply`,
  `Subgroup.borelTorusSplitting_range`,
  `Subgroup.borelTorusLeviProj_smul`,
  `Subgroup.borelTorusQuotientEquiv_quotientSmulEndo`,
  `Subgroup.instIsBorelTorusLeviTopTopBot`,
  `Subgroup.instIsBorelTorusLeviSemidirectProduct`,
  `Subgroup.semidirectProduct_inr_range_ne_bot`,
  `Subgroup.semidirectProduct_inl_range_ne_bot`,
  `Subgroup.exists_isBorelTorusLevi_semidirectProduct`,
  `Subgroup.not_isBorelTorusLevi_top`,
  `Subgroup.exists_not_isBorelTorusLevi`.
-/

@[expose] public section

namespace Subgroup

section BorelTorusLeviDecomposition

variable {G : Type*} [Group G]

/-- Mixin predicate asserting that subgroups $B, T, U \le G$ of a group $G$ form an internal
Borel–torus Levi decomposition $B = T \ltimes U$: $T \le B$, $U \le B$, $B$ is a solvable group,
$T$ is commutative, $B$ normalizes $U$, $T \cap U = \bot$, and every $b \in B$ factors as $b = t u$
with $t \in T$ and $u \in U$. -/
class IsBorelTorusLevi (B T U : Subgroup G) : Prop where
  /-- The maximal torus subgroup $T$ is contained in the Borel subgroup $B$. -/
  torus_le_borel : T ≤ B
  /-- The unipotent radical $U$ is contained in the Borel subgroup $B$. -/
  unipotent_le_borel : U ≤ B
  /-- The Borel subgroup $B$ is solvable. -/
  isSolvable_borel : Group.IsSolvable B
  /-- Elements of the torus subgroup $T$ commute pairwise in $G$. -/
  torus_mul_comm : ∀ ⦃x : G⦄, x ∈ T → ∀ ⦃y : G⦄, y ∈ T → x * y = y * x
  /-- Conjugation by elements of $B$ stabilizes the unipotent radical $U$. -/
  conj_unipotent_mem : ∀ ⦃b : G⦄, b ∈ B → ∀ ⦃u : G⦄, u ∈ U → b * u * b⁻¹ ∈ U
  /-- The intersection of $T$ and $U$ is the trivial subgroup. -/
  torus_inf_unipotent_eq_bot : T ⊓ U = ⊥
  /-- Every element of $B$ factors as a product of an element of $T$ and an element of $U$. -/
  exists_mul_decomposition : ∀ ⦃b : G⦄, b ∈ B → ∃ t ∈ T, ∃ u ∈ U, b = t * u

/-- Unfolding characterization of `Subgroup.IsBorelTorusLevi`. -/
@[simp, grind =]
theorem isBorelTorusLevi_iff (B T U : Subgroup G) :
    IsBorelTorusLevi B T U ↔
      T ≤ B ∧ U ≤ B ∧ Group.IsSolvable B ∧
        (∀ ⦃x : G⦄, x ∈ T → ∀ ⦃y : G⦄, y ∈ T → x * y = y * x) ∧
        (∀ ⦃b : G⦄, b ∈ B → ∀ ⦃u : G⦄, u ∈ U → b * u * b⁻¹ ∈ U) ∧
        T ⊓ U = ⊥ ∧
        ∀ ⦃b : G⦄, b ∈ B → ∃ t ∈ T, ∃ u ∈ U, b = t * u :=
  ⟨fun h ↦ ⟨h.torus_le_borel, h.unipotent_le_borel, h.isSolvable_borel, h.torus_mul_comm,
      h.conj_unipotent_mem, h.torus_inf_unipotent_eq_bot, h.exists_mul_decomposition⟩,
    fun ⟨hTB, hUB, hsolv, hcomm, hconj, hinf, hdec⟩ ↦
      ⟨hTB, hUB, hsolv, hcomm, hconj, hinf, hdec⟩⟩

namespace IsBorelTorusLevi

/-- In a Borel–torus Levi decomposition $B = T \ltimes U$, the subgroup $U_{\le B}$
(`Subgroup.subgroupOf` of $U$ in $B$) maps onto $U$ under `Subgroup.subtype`. -/
theorem map_subgroupOf_unipotent {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) :
    (U.subgroupOf B).map B.subtype = U :=
  Subgroup.map_subgroupOf_eq_of_le h.unipotent_le_borel

/-- In a Borel–torus Levi decomposition $B = T \ltimes U$, multiplication on the subgroup $T$ is
commutative. -/
theorem torus_subtype_mul_comm {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (x y : T) :
    x * y = y * x :=
  Subtype.ext (h.torus_mul_comm x.2 y.2)

/-- Commutative group structure on the torus subgroup $T$ of a Borel–torus Levi decomposition
$B = T \ltimes U$. -/
@[instance_reducible]
def commGroupTorus {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) : CommGroup T where
  mul_comm := h.torus_subtype_mul_comm

/-- Uniqueness of the Levi torus factor in $b = t u$ for a Borel–torus Levi decomposition
$B = T \ltimes U$: if $t_1, t_2 \in T$ and $u_1, u_2 \in U$ satisfy $t_1 u_1 = t_2 u_2$, then
$t_1 = t_2$. -/
theorem levi_torus_unique {B T U : Subgroup G} (h : IsBorelTorusLevi B T U)
    {t₁ t₂ u₁ u₂ : G} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (heq : t₁ * u₁ = t₂ * u₂) : t₁ = t₂ := by
  have hmem : t₂⁻¹ * t₁ ∈ T ⊓ U := by
    refine ⟨T.mul_mem (T.inv_mem ht₂) ht₁, ?_⟩
    have hmul : t₂⁻¹ * t₁ = u₂ * u₁⁻¹ := by
      calc
        t₂⁻¹ * t₁ = t₂⁻¹ * (t₁ * u₁) * u₁⁻¹ := by group
        _ = t₂⁻¹ * (t₂ * u₂) * u₁⁻¹ := by rw [heq]
        _ = u₂ * u₁⁻¹ := by group
    rw [hmul]
    exact U.mul_mem hu₂ (U.inv_mem hu₁)
  rw [h.torus_inf_unipotent_eq_bot, Subgroup.mem_bot] at hmem
  exact (inv_mul_eq_one.mp hmem).symm

/-- Uniqueness of the unipotent factor in $b = t u$ for a Borel–torus Levi decomposition
$B = T \ltimes U$: if $t_1, t_2 \in T$ and $u_1, u_2 \in U$ satisfy $t_1 u_1 = t_2 u_2$, then
$u_1 = u_2$. -/
theorem levi_unipotent_unique {B T U : Subgroup G} (h : IsBorelTorusLevi B T U)
    {t₁ t₂ u₁ u₂ : G} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (heq : t₁ * u₁ = t₂ * u₂) : u₁ = u₂ := by
  have ht : t₁ = t₂ := h.levi_torus_unique ht₁ ht₂ hu₁ hu₂ heq
  subst ht
  exact mul_left_cancel heq

/-- The unique torus factor $t(b) \in T$ in the Levi decomposition $b = t(b) u(b)$ of $b \in B$. -/
noncomputable def leviFactor {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (b : B) : T :=
  ⟨Classical.choose (h.exists_mul_decomposition b.2),
    (Classical.choose_spec (h.exists_mul_decomposition b.2)).1⟩

/-- Definitional unfolding of `Subgroup.IsBorelTorusLevi.leviFactor`. -/
lemma leviFactor_def {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (b : B) :
    h.leviFactor b =
      ⟨Classical.choose (h.exists_mul_decomposition b.2),
        (Classical.choose_spec (h.exists_mul_decomposition b.2)).1⟩ := rfl

/-- The unique unipotent factor $u(b) \in U$ in the Levi decomposition $b = t(b) u(b)$ of
$b \in B$. -/
noncomputable def unipotentFactor {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (b : B) : U :=
  ⟨Classical.choose (Classical.choose_spec (h.exists_mul_decomposition b.2)).2,
    (Classical.choose_spec (Classical.choose_spec (h.exists_mul_decomposition b.2)).2).1⟩

/-- Definitional unfolding of `Subgroup.IsBorelTorusLevi.unipotentFactor`. -/
lemma unipotentFactor_def {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (b : B) :
    h.unipotentFactor b =
      ⟨Classical.choose (Classical.choose_spec (h.exists_mul_decomposition b.2)).2,
        (Classical.choose_spec (Classical.choose_spec (h.exists_mul_decomposition b.2)).2).1⟩ :=
  rfl

/-- Every element $b \in B$ equals the product of its torus factor
`Subgroup.IsBorelTorusLevi.leviFactor` and unipotent factor
`Subgroup.IsBorelTorusLevi.unipotentFactor`. -/
@[simp, grind =]
theorem mul_leviFactor_unipotentFactor {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (b : B) :
    (h.leviFactor b : G) * (h.unipotentFactor b : G) = (b : G) :=
  (Classical.choose_spec (Classical.choose_spec (h.exists_mul_decomposition b.2)).2).2.symm

/-- If $b \in B$ factors as $b = t u$ with $t \in T$ and $u \in U$, then its torus factor
`Subgroup.IsBorelTorusLevi.leviFactor` equals $t$. -/
lemma leviFactor_eq_of_eq_mul {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) {b : B} {t u : G}
    (ht : t ∈ T) (hu : u ∈ U) (heq : (b : G) = t * u) :
    h.leviFactor b = ⟨t, ht⟩ :=
  Subtype.ext <| h.levi_torus_unique (h.leviFactor b).2 ht (h.unipotentFactor b).2 hu
    ((h.mul_leviFactor_unipotentFactor b).trans heq)

/-- If $b \in B$ factors as $b = t u$ with $t \in T$ and $u \in U$, then its unipotent factor
`Subgroup.IsBorelTorusLevi.unipotentFactor` equals $u$. -/
lemma unipotentFactor_eq_of_eq_mul {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) {b : B}
    {t u : G} (ht : t ∈ T) (hu : u ∈ U) (heq : (b : G) = t * u) :
    h.unipotentFactor b = ⟨u, hu⟩ :=
  Subtype.ext <| h.levi_unipotent_unique (h.leviFactor b).2 ht (h.unipotentFactor b).2 hu
    ((h.mul_leviFactor_unipotentFactor b).trans heq)

/-- The torus factor `Subgroup.IsBorelTorusLevi.leviFactor` of an element $t \in T$ embedded in
$B$ is $t$ itself. -/
@[simp, grind =]
theorem leviFactor_inclusion {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (t : T) :
    h.leviFactor ⟨t.1, h.torus_le_borel t.2⟩ = t :=
  h.leviFactor_eq_of_eq_mul t.2 U.one_mem (mul_one t.1).symm

/-- The torus factor `Subgroup.IsBorelTorusLevi.leviFactor` of an element $u \in U$ embedded in
$B$ is $1 \in T$. -/
@[simp, grind =]
theorem leviFactor_unipotent {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) {u : G}
    (hu : u ∈ U) :
    h.leviFactor ⟨u, h.unipotent_le_borel hu⟩ = 1 :=
  h.leviFactor_eq_of_eq_mul T.one_mem hu (one_mul u).symm

/-- The unipotent factor `Subgroup.IsBorelTorusLevi.unipotentFactor` of an element $t \in T$
embedded in $B$ is $1 \in U$. -/
@[simp, grind =]
theorem unipotentFactor_inclusion {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (t : T) :
    h.unipotentFactor ⟨t.1, h.torus_le_borel t.2⟩ = 1 :=
  h.unipotentFactor_eq_of_eq_mul t.2 U.one_mem (mul_one t.1).symm

/-- The unipotent factor `Subgroup.IsBorelTorusLevi.unipotentFactor` of an element $u \in U$
embedded in $B$ is $u$ itself. -/
@[simp, grind =]
theorem unipotentFactor_unipotent {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) {u : G}
    (hu : u ∈ U) :
    h.unipotentFactor ⟨u, h.unipotent_le_borel hu⟩ = ⟨u, hu⟩ :=
  h.unipotentFactor_eq_of_eq_mul T.one_mem hu (one_mul u).symm

/-- Every element $b \in B$ in a Borel–torus Levi decomposition $B = T \ltimes U$ admits a unique
pair $(t, u) \in T \times U$ such that $b = t u$. -/
theorem existsUnique_mul_decomposition {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) (b : B) :
    ∃! p : T × U, (b : G) = (p.1 : G) * (p.2 : G) := by
  refine ⟨(h.leviFactor b, h.unipotentFactor b), (h.mul_leviFactor_unipotentFactor b).symm, ?_⟩
  rintro ⟨t, u⟩ htu
  exact Prod.ext (h.leviFactor_eq_of_eq_mul t.2 u.2 htu).symm
    (h.unipotentFactor_eq_of_eq_mul t.2 u.2 htu).symm

/-- In a Borel–torus Levi decomposition $B = T \ltimes U$, the restricted torus subgroup
$T_{\le B}$ and unipotent radical $U_{\le B}$ are complementary subgroups in $B$. -/
theorem isComplement'_subgroupOf {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) :
    (T.subgroupOf B).IsComplement' (U.subgroupOf B) := by
  rw [isComplement'_def, isComplement_iff_existsUnique]
  intro b
  refine ⟨(⟨⟨(h.leviFactor b).1, h.torus_le_borel (h.leviFactor b).2⟩, (h.leviFactor b).2⟩,
      ⟨⟨(h.unipotentFactor b).1, h.unipotent_le_borel (h.unipotentFactor b).2⟩,
        (h.unipotentFactor b).2⟩),
    Subtype.ext (h.mul_leviFactor_unipotentFactor b), ?_⟩
  rintro ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ htu
  have hG : (b : G) = (t : G) * (u : G) := (congrArg Subtype.val htu).symm
  have ht_eq := congrArg Subtype.val (h.leviFactor_eq_of_eq_mul ht hu hG)
  have hu_eq := congrArg Subtype.val (h.unipotentFactor_eq_of_eq_mul ht hu hG)
  exact Prod.ext (Subtype.ext (Subtype.ext ht_eq.symm)) (Subtype.ext (Subtype.ext hu_eq.symm))

/-- Symmetric subgroup complementarity in a Borel–torus Levi decomposition $B = T \ltimes U$: the
unipotent radical $U_{\le B}$ and restricted torus subgroup $T_{\le B}$ are complementary in
$B$. -/
theorem isComplement'_subgroupOf_symm {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) :
    (U.subgroupOf B).IsComplement' (T.subgroupOf B) :=
  h.isComplement'_subgroupOf.symm

/-- In a Borel–torus Levi decomposition $B = T \ltimes U$, the subgroup $U_{\le B}$
(`Subgroup.subgroupOf` of $U$ in $B$) is normal in $B$. -/
theorem normal_subgroupOf_unipotent {B T U : Subgroup G} (h : IsBorelTorusLevi B T U) :
    (U.subgroupOf B).Normal :=
  ⟨fun _ hu b ↦ h.conj_unipotent_mem b.2 hu⟩

end IsBorelTorusLevi

/-- The canonical Levi projection homomorphism $\pi_{B, T, U} : B \to^* T$ of an internal
Borel–torus Levi decomposition $B = T \ltimes U$, sending $b = t u \in B$ to its unique torus
component $t \in T$. -/
noncomputable def borelTorusLeviProj (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] :
    B →* T where
  toFun := h.leviFactor
  map_one' := h.leviFactor_eq_of_eq_mul T.one_mem U.one_mem (mul_one 1).symm
  map_mul' b₁ b₂ := by
    set t₁ := h.leviFactor b₁
    set u₁ := h.unipotentFactor b₁
    set t₂ := h.leviFactor b₂
    set u₂ := h.unipotentFactor b₂
    have hconj : (t₂ : G)⁻¹ * (u₁ : G) * (t₂ : G) ∈ U := by
      have hinv : (t₂ : G)⁻¹ ∈ B := B.inv_mem (h.torus_le_borel t₂.2)
      simpa using h.conj_unipotent_mem hinv u₁.2
    have hprod : ((b₁ * b₂ : B) : G) =
        ((t₁ * t₂ : T) : G) * (((t₂ : G)⁻¹ * (u₁ : G) * (t₂ : G)) * (u₂ : G)) := by
      calc
        ((b₁ * b₂ : B) : G) = (b₁ : G) * (b₂ : G) := rfl
        _ = ((t₁ : G) * (u₁ : G)) * ((t₂ : G) * (u₂ : G)) := by
          rw [h.mul_leviFactor_unipotentFactor b₁, h.mul_leviFactor_unipotentFactor b₂]
        _ = ((t₁ : G) * (t₂ : G)) * (((t₂ : G)⁻¹ * (u₁ : G) * (t₂ : G)) * (u₂ : G)) := by group
    exact h.leviFactor_eq_of_eq_mul (t₁ * t₂).2 (U.mul_mem hconj u₂.2) hprod

/-- Definitional unfolding of `Subgroup.borelTorusLeviProj` on elements of $B$. -/
lemma borelTorusLeviProj_def (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] (b : B) :
    borelTorusLeviProj B T U b = h.leviFactor b := rfl

/-- Every element $b \in B$ factors as the product of its Levi projection
`Subgroup.borelTorusLeviProj` in $T$ and an element $u \in U$. -/
theorem exists_mem_unipotent_eq_borelTorusLeviProj_mul (B T U : Subgroup G)
    [h : IsBorelTorusLevi B T U] (b : B) :
    ∃ u ∈ U, (b : G) = (borelTorusLeviProj B T U b : G) * u :=
  ⟨(h.unipotentFactor b : G), (h.unipotentFactor b).2, (h.mul_leviFactor_unipotentFactor b).symm⟩

/-- If $b \in B$ factors as $b = t u$ with $t \in T$ and $u \in U$, then
`Subgroup.borelTorusLeviProj` maps $b$ to $t$. -/
theorem borelTorusLeviProj_mk_of_eq_mul {B T U : Subgroup G} [h : IsBorelTorusLevi B T U]
    {b t u : G} (hb : b ∈ B) (ht : t ∈ T) (hu : u ∈ U) (heq : b = t * u) :
    borelTorusLeviProj B T U ⟨b, hb⟩ = ⟨t, ht⟩ :=
  h.leviFactor_eq_of_eq_mul (b := ⟨b, hb⟩) ht hu heq

/-- The Levi projection `Subgroup.borelTorusLeviProj` is the identity on elements of $T$ embedded
in $B$. -/
@[simp, grind =]
theorem borelTorusLeviProj_inclusion (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] (t : T) :
    borelTorusLeviProj B T U ⟨t.1, h.torus_le_borel t.2⟩ = t :=
  borelTorusLeviProj_mk_of_eq_mul (h.torus_le_borel t.2) t.2 U.one_mem (mul_one t.1).symm

/-- Evaluating `Subgroup.borelTorusLeviProj` after `Subgroup.inclusion` on $t \in T$ returns
$t$. -/
@[simp, grind =]
theorem borelTorusLeviProj_inclusion_apply (B T U : Subgroup G) [h : IsBorelTorusLevi B T U]
    (t : T) :
    borelTorusLeviProj B T U (inclusion h.torus_le_borel t) = t :=
  borelTorusLeviProj_inclusion B T U t

/-- For any Borel–torus Levi decomposition $B = T \ltimes U$, the Levi projection
`Subgroup.borelTorusLeviProj` is surjective. -/
theorem surjective_borelTorusLeviProj (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] :
    Function.Surjective (borelTorusLeviProj B T U) :=
  fun t ↦ ⟨⟨t.1, h.torus_le_borel t.2⟩, borelTorusLeviProj_inclusion B T U t⟩

/-- The kernel of the Levi projection `Subgroup.borelTorusLeviProj` ($B \to^* T$) is the unipotent
radical $U_{\le B}$ (`Subgroup.subgroupOf` of $U$ in $B$). -/
theorem ker_borelTorusLeviProj (B T U : Subgroup G) [IsBorelTorusLevi B T U] :
    (borelTorusLeviProj B T U).ker = U.subgroupOf B := by
  ext b
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  obtain ⟨u, hu, heq⟩ := exists_mem_unipotent_eq_borelTorusLeviProj_mul B T U b
  constructor
  · intro ht
    have ht1 : (borelTorusLeviProj B T U b : G) = 1 := congrArg Subtype.val ht
    rwa [heq, ht1, one_mul]
  · intro hb
    exact borelTorusLeviProj_mk_of_eq_mul b.2 T.one_mem hb (one_mul b.1).symm

/-- The Levi projection `Subgroup.borelTorusLeviProj` maps every element $u \in U$ of the unipotent
radical to $1 \in T$. -/
@[simp, grind =]
theorem borelTorusLeviProj_unipotent (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] {u : G}
    (hu : u ∈ U) :
    borelTorusLeviProj B T U ⟨u, h.unipotent_le_borel hu⟩ = 1 := by
  rw [← MonoidHom.mem_ker, ker_borelTorusLeviProj B T U, Subgroup.mem_subgroupOf]
  exact hu

/-- Canonical multiplicative isomorphism $B / U_{\le B} \xrightarrow{\sim} T$ induced by the Levi
projection `Subgroup.borelTorusLeviProj` and the inclusion $T \hookrightarrow B$. -/
noncomputable def borelTorusQuotientEquiv (B T U : Subgroup G) [IsBorelTorusLevi B T U]
    [(U.subgroupOf B).Normal] :
    (B ⧸ U.subgroupOf B) ≃* T :=
  (QuotientGroup.quotientMulEquivOfEq (ker_borelTorusLeviProj B T U).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (borelTorusLeviProj B T U)
      (surjective_borelTorusLeviProj B T U))

/-- Definitional unfolding of `Subgroup.borelTorusQuotientEquiv`. -/
lemma borelTorusQuotientEquiv_def (B T U : Subgroup G) [IsBorelTorusLevi B T U]
    [(U.subgroupOf B).Normal] :
    borelTorusQuotientEquiv B T U =
      (QuotientGroup.quotientMulEquivOfEq (ker_borelTorusLeviProj B T U).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (borelTorusLeviProj B T U)
          (surjective_borelTorusLeviProj B T U)) := rfl

/-- Evaluating `Subgroup.borelTorusQuotientEquiv` on the coset of $b \in B$ returns
`Subgroup.borelTorusLeviProj` at $b$. -/
@[simp, grind =]
theorem borelTorusQuotientEquiv_mk (B T U : Subgroup G) [IsBorelTorusLevi B T U]
    [(U.subgroupOf B).Normal] (b : B) :
    borelTorusQuotientEquiv B T U (QuotientGroup.mk b) = borelTorusLeviProj B T U b := rfl

/-- Evaluating `MulEquiv.symm` of `Subgroup.borelTorusQuotientEquiv` on $t \in T$ gives the coset
of $t$ in $B / U_{\le B}$. -/
@[simp, grind =]
theorem borelTorusQuotientEquiv_symm_apply (B T U : Subgroup G) [h : IsBorelTorusLevi B T U]
    [(U.subgroupOf B).Normal] (t : T) :
    (borelTorusQuotientEquiv B T U).symm t =
      (QuotientGroup.mk ⟨t.1, h.torus_le_borel t.2⟩ : B ⧸ U.subgroupOf B) := by
  apply (borelTorusQuotientEquiv B T U).injective
  rw [MulEquiv.apply_symm_apply, borelTorusQuotientEquiv_mk, borelTorusLeviProj_inclusion]

/-- Bundled short exact `GroupExtension` $1 \to U_{\le B} \to B \to T \to 1$ associated to an
internal Borel–torus Levi decomposition $B = T \ltimes U$, with kernel inclusion
`(U.subgroupOf B).subtype` and quotient projection `Subgroup.borelTorusLeviProj`. -/
noncomputable def borelTorusGroupExtension (B T U : Subgroup G) [IsBorelTorusLevi B T U] :
    GroupExtension (U.subgroupOf B) B T where
  inl := (U.subgroupOf B).subtype
  rightHom := borelTorusLeviProj B T U
  inl_injective := subtype_injective (U.subgroupOf B)
  range_inl_eq_ker_rightHom :=
    (range_subtype (U.subgroupOf B)).trans (ker_borelTorusLeviProj B T U).symm
  rightHom_surjective := surjective_borelTorusLeviProj B T U

/-- Definitional unfolding of `Subgroup.borelTorusGroupExtension`. -/
lemma borelTorusGroupExtension_def (B T U : Subgroup G) [IsBorelTorusLevi B T U] :
    borelTorusGroupExtension B T U =
      { inl := (U.subgroupOf B).subtype
        rightHom := borelTorusLeviProj B T U
        inl_injective := subtype_injective (U.subgroupOf B)
        range_inl_eq_ker_rightHom :=
          (range_subtype (U.subgroupOf B)).trans (ker_borelTorusLeviProj B T U).symm
        rightHom_surjective := surjective_borelTorusLeviProj B T U } := rfl

/-- The kernel inclusion of `Subgroup.borelTorusGroupExtension` is the subgroup inclusion
`(U.subgroupOf B).subtype`. -/
@[simp, grind =]
theorem borelTorusGroupExtension_inl (B T U : Subgroup G) [IsBorelTorusLevi B T U] :
    (borelTorusGroupExtension B T U).inl = (U.subgroupOf B).subtype := rfl

/-- The quotient projection of `Subgroup.borelTorusGroupExtension` is the Levi projection
`Subgroup.borelTorusLeviProj`. -/
@[simp, grind =]
theorem borelTorusGroupExtension_rightHom (B T U : Subgroup G) [IsBorelTorusLevi B T U] :
    (borelTorusGroupExtension B T U).rightHom = borelTorusLeviProj B T U := rfl

/-- Canonical group-extension `Splitting` of `Subgroup.borelTorusGroupExtension` given by the
subgroup inclusion $T \hookrightarrow B$. -/
noncomputable def borelTorusSplitting (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] :
    (borelTorusGroupExtension B T U).Splitting where
  toMonoidHom := inclusion h.torus_le_borel
  rightInverse_rightHom := borelTorusLeviProj_inclusion B T U

/-- Definitional unfolding of `Subgroup.borelTorusSplitting`. -/
lemma borelTorusSplitting_def (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] :
    borelTorusSplitting B T U =
      { toMonoidHom := inclusion h.torus_le_borel
        rightInverse_rightHom := borelTorusLeviProj_inclusion B T U } := rfl

/-- Evaluating `Subgroup.borelTorusSplitting` on $t \in T$ embeds $t$ into $B$ via
`Subgroup.inclusion`. -/
@[simp, grind =]
theorem borelTorusSplitting_apply (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] (t : T) :
    borelTorusSplitting B T U t = inclusion h.torus_le_borel t := rfl

/-- The image subgroup of `Subgroup.borelTorusSplitting` in $B$ is the restricted torus subgroup
$T_{\le B}$. -/
@[simp, grind =]
theorem borelTorusSplitting_range (B T U : Subgroup G) [h : IsBorelTorusLevi B T U] :
    (borelTorusSplitting B T U).toMonoidHom.range = T.subgroupOf B :=
  inclusion_range h.torus_le_borel

end BorelTorusLeviDecomposition

section EquivariantTransport

variable {Γ G : Type*} [Monoid Γ] [Group G] [MulDistribMulAction Γ G]

/-- Endomorphism of a subgroup $B \le G$ induced by an element $\gamma \in \Gamma$ acting on $G$ by
multiplicative endomorphisms stabilizing $B$. -/
def smulSubgroupEndo (B : Subgroup G) (γ : Γ) (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) : B →* B where
  toFun b := ⟨γ • b.1, hB b.2⟩
  map_one' := Subtype.ext (smul_one γ)
  map_mul' b₁ b₂ := Subtype.ext (smul_mul' γ b₁.1 b₂.1)

/-- Definitional unfolding of `Subgroup.smulSubgroupEndo` as a `MonoidHom`. -/
lemma smulSubgroupEndo_def (B : Subgroup G) (γ : Γ) (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) :
    (smulSubgroupEndo B γ hB : B → B) = fun b ↦ ⟨γ • b.1, hB b.2⟩ := rfl

/-- Pointwise evaluation of `Subgroup.smulSubgroupEndo`. -/
@[simp, grind =]
lemma smulSubgroupEndo_apply (B : Subgroup G) (γ : Γ) (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B)
    (b : B) :
    smulSubgroupEndo B γ hB b = ⟨γ • b.1, hB b.2⟩ := rfl

/-- Transported endomorphism of the subgroup quotient $B / U_{\le B}$ induced by an element
$\gamma \in \Gamma$ acting on $G$ by multiplicative endomorphisms stabilizing $B$ and $U$. -/
def quotientSmulEndo (B U : Subgroup G) [(U.subgroupOf B).Normal] (γ : Γ)
    (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) (hU : ∀ ⦃u : G⦄, u ∈ U → γ • u ∈ U) :
    (B ⧸ U.subgroupOf B) →* (B ⧸ U.subgroupOf B) :=
  QuotientGroup.map (U.subgroupOf B) (U.subgroupOf B) (smulSubgroupEndo B γ hB) fun _ hu ↦ hU hu

/-- Definitional unfolding of `Subgroup.quotientSmulEndo`. -/
lemma quotientSmulEndo_def (B U : Subgroup G) [(U.subgroupOf B).Normal] (γ : Γ)
    (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) (hU : ∀ ⦃u : G⦄, u ∈ U → γ • u ∈ U) :
    quotientSmulEndo B U γ hB hU =
      QuotientGroup.map (U.subgroupOf B) (U.subgroupOf B) (smulSubgroupEndo B γ hB)
        fun _ hu ↦ hU hu := rfl

/-- Pointwise evaluation of `Subgroup.quotientSmulEndo` on a coset in $B / U_{\le B}$. -/
@[simp, grind =]
lemma quotientSmulEndo_mk (B U : Subgroup G) [(U.subgroupOf B).Normal] (γ : Γ)
    (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) (hU : ∀ ⦃u : G⦄, u ∈ U → γ • u ∈ U) (b : B) :
    quotientSmulEndo B U γ hB hU (QuotientGroup.mk b) = QuotientGroup.mk ⟨γ • b.1, hB b.2⟩ := rfl

/-- $\Gamma$-equivariance of `Subgroup.borelTorusLeviProj` under any action of a monoid $\Gamma$ on
$G$ by multiplicative endomorphisms stabilizing $B$, $T$, and $U$. -/
theorem borelTorusLeviProj_smul (B T U : Subgroup G) [IsBorelTorusLevi B T U] (γ : Γ)
    (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) (hT : ∀ ⦃t : G⦄, t ∈ T → γ • t ∈ T)
    (hU : ∀ ⦃u : G⦄, u ∈ U → γ • u ∈ U) (b : B) :
    borelTorusLeviProj B T U ⟨γ • b.1, hB b.2⟩ =
      ⟨γ • (borelTorusLeviProj B T U b).1, hT (borelTorusLeviProj B T U b).2⟩ := by
  obtain ⟨u, hu, hb⟩ := exists_mem_unipotent_eq_borelTorusLeviProj_mul B T U b
  refine borelTorusLeviProj_mk_of_eq_mul (hB b.2) (hT (borelTorusLeviProj B T U b).2) (hU hu) ?_
  rw [hb, smul_mul']

/-- $\Gamma$-equivariance of the canonical quotient isomorphism `Subgroup.borelTorusQuotientEquiv`
($B / U_{\le B} \simeq^* T$) under any action of a monoid $\Gamma$ on $G$ by multiplicative
endomorphisms stabilizing $B$, $T$, and $U$. -/
theorem borelTorusQuotientEquiv_quotientSmulEndo (B T U : Subgroup G) [IsBorelTorusLevi B T U]
    [(U.subgroupOf B).Normal] (γ : Γ)
    (hB : ∀ ⦃b : G⦄, b ∈ B → γ • b ∈ B) (hT : ∀ ⦃t : G⦄, t ∈ T → γ • t ∈ T)
    (hU : ∀ ⦃u : G⦄, u ∈ U → γ • u ∈ U) (q : B ⧸ U.subgroupOf B) :
    borelTorusQuotientEquiv B T U (quotientSmulEndo B U γ hB hU q) =
      ⟨γ • (borelTorusQuotientEquiv B T U q).1, hT (borelTorusQuotientEquiv B T U q).2⟩ := by
  rcases Quotient.exists_rep q with ⟨b, rfl⟩
  exact borelTorusLeviProj_smul B T U γ hB hT hU b

end EquivariantTransport

section SemidirectProductInstances

/- Concrete `Prop` instance on `(⊤, ⊤, ⊥)` for a commutative group `A`: all arguments are concrete
constructors, so typeclass search terminates immediately without diamonds. -/
/-- For any commutative group $A$, the tautological subgroup triple $(\top, \top, \bot)$ forms a
Borel–torus Levi decomposition $A = A \ltimes \{1\}$. -/
instance instIsBorelTorusLeviTopTopBot (A : Type*) [CommGroup A] :
    IsBorelTorusLevi (⊤ : Subgroup A) (⊤ : Subgroup A) (⊥ : Subgroup A) := by
  have : CommGroup (⊤ : Subgroup A) := Subgroup.toCommGroup (⊤ : Subgroup A)
  refine ⟨le_rfl, bot_le, inferInstance, fun x _ y _ ↦ mul_comm x y, ?_, inf_bot_eq _, ?_⟩
  · intro b _ u hu
    rw [Subgroup.mem_bot] at hu ⊢
    simp [hu]
  · intro b _
    exact ⟨b, Subgroup.mem_top b, 1, Subgroup.mem_bot.mpr rfl, (mul_one b).symm⟩

/- Concrete `Prop` instance on `(⊤, SemidirectProduct.inr.range, SemidirectProduct.inl.range)` for
`U ⋊[φ] T`: all subgroup arguments have concrete heads, so typeclass search cannot loop. -/
/-- For any solvable group $U$, commutative group $T$, and action
$\varphi : T \to^* \mathrm{Aut}(U)$, the semidirect product $U \rtimes_\varphi T$ admits the
canonical Borel–torus Levi decomposition $(\top, \mathrm{range}(\mathrm{inr}),
\mathrm{range}(\mathrm{inl}))$. -/
instance instIsBorelTorusLeviSemidirectProduct (U T : Type*) [Group U] [Group.IsSolvable U]
    [CommGroup T] (φ : T →* MulAut U) :
    IsBorelTorusLevi (⊤ : Subgroup (U ⋊[φ] T))
      SemidirectProduct.inr.range SemidirectProduct.inl.range := by
  have : Group.IsSolvable (U ⋊[φ] T) :=
    Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
      fun x hx ↦ ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
  refine ⟨le_top, le_top, inferInstance, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · rintro b _ _ ⟨u, rfl⟩
    refine ⟨(b * SemidirectProduct.inl u * b⁻¹).left, ?_⟩
    ext <;> simp
  · rw [eq_bot_iff]
    rintro x ⟨⟨t, ht⟩, ⟨u, hu⟩⟩
    rw [Subgroup.mem_bot]
    have h1 : x.left = 1 := by simpa using congr_arg SemidirectProduct.left ht.symm
    have h2 : x.right = 1 := by simpa using congr_arg SemidirectProduct.right hu.symm
    exact SemidirectProduct.ext h1 h2
  · intro b _
    refine ⟨SemidirectProduct.inr b.right, ⟨b.right, rfl⟩,
      SemidirectProduct.inl ((φ b.right)⁻¹ b.left), ⟨(φ b.right)⁻¹ b.left, rfl⟩, ?_⟩
    ext <;> simp

/-- When $T$ is nontrivial, the torus subgroup $\mathrm{range}(\mathrm{inr})$ of
$U \rtimes_\varphi T$ is nontrivial ($\ne \bot$). -/
theorem semidirectProduct_inr_range_ne_bot (U T : Type*) [Group U] [Group T] [Nontrivial T]
    (φ : T →* MulAut U) : (SemidirectProduct.inr.range : Subgroup (U ⋊[φ] T)) ≠ ⊥ := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  intro hbot
  have hmem : (SemidirectProduct.inr t : U ⋊[φ] T) ∈ SemidirectProduct.inr.range := ⟨t, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  exact ht (by simpa using congr_arg SemidirectProduct.right hmem)

/-- When $U$ is nontrivial, the unipotent subgroup $\mathrm{range}(\mathrm{inl})$ of
$U \rtimes_\varphi T$ is nontrivial ($\ne \bot$). -/
theorem semidirectProduct_inl_range_ne_bot (U T : Type*) [Group U] [Nontrivial U] [Group T]
    (φ : T →* MulAut U) : (SemidirectProduct.inl.range : Subgroup (U ⋊[φ] T)) ≠ ⊥ := by
  obtain ⟨u, hu⟩ := exists_ne (1 : U)
  intro hbot
  have hmem : (SemidirectProduct.inl u : U ⋊[φ] T) ∈ SemidirectProduct.inl.range := ⟨u, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hu (by simpa using congr_arg SemidirectProduct.left hmem)

/-- Non-vacuity witness for `Subgroup.IsBorelTorusLevi` with both a nontrivial torus and a
nontrivial unipotent radical on the non-abelian semidirect product
$(\mathbb{Z}/3\mathbb{Z}) \rtimes \mathbb{Z}$. -/
theorem exists_isBorelTorusLevi_semidirectProduct :
    ∃ B T U : Subgroup (Multiplicative (ZMod 3) ⋊[zpowersHom
      (MulAut (Multiplicative (ZMod 3))) (MulEquiv.inv (Multiplicative (ZMod 3)))]
      Multiplicative ℤ), T ≠ ⊥ ∧ U ≠ ⊥ ∧ IsBorelTorusLevi B T U :=
  ⟨⊤, SemidirectProduct.inr.range, SemidirectProduct.inl.range,
    semidirectProduct_inr_range_ne_bot _ _ _, semidirectProduct_inl_range_ne_bot _ _ _,
    inferInstance⟩

/-- On any nontrivial group $G$, the triple $(\top, \top, \top)$ does not satisfy
`Subgroup.IsBorelTorusLevi` because $\top \cap \top = \top \ne \bot$. -/
theorem not_isBorelTorusLevi_top {G : Type*} [Group G] [Nontrivial G] :
    ¬ IsBorelTorusLevi (⊤ : Subgroup G) ⊤ ⊤ := by
  intro h
  have hbot : (⊤ : Subgroup G) = ⊥ := by simpa using h.torus_inf_unipotent_eq_bot
  exact top_ne_bot hbot

/-- Non-tautology witness for `Subgroup.IsBorelTorusLevi` on any nontrivial group $G$. -/
theorem exists_not_isBorelTorusLevi {G : Type*} [Group G] [Nontrivial G] :
    ∃ B T U : Subgroup G, ¬ IsBorelTorusLevi B T U :=
  ⟨⊤, ⊤, ⊤, not_isBorelTorusLevi_top⟩

end SemidirectProductInstances

end Subgroup
