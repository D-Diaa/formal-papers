module

public import PaperLib.GroupTheory.MeklerGroup.Defs
public import PaperLib.GroupTheory.MeklerGroup.NiceGraph
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import PaperLib.GroupTheory.MeklerGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Hodges's Commutation Criterion and Centralizer Dimension Bounds in Mekler Groups

This module develops the abelianized centralizer submodule and dimension theory of Mekler's group
$H_p(\Gamma)$ associated to a simple graph $\Gamma = (V, E)$: the
$(\mathbb{Z}/p\mathbb{Z})$-submodule
$W_\Gamma(a) = \ker(\omega_\Gamma(a.\mathrm{ab}, -))$ of $V \to_0 \mathbb{Z}/p\mathbb{Z}$, the
canonical centralizer projection $\rho_a : C_{H_p(\Gamma)}(a) \to W_\Gamma(a)$, and its quotient
isomorphism $\bar{\rho}_a : C_{H_p(\Gamma)}(a) / (Z(H_p(\Gamma)) \cap C_{H_p(\Gamma)}(a))
\xrightarrow{\sim} W_\Gamma(a)$; the $(\mathbb{Z}/p\mathbb{Z})$-linear triple evaluation map
$\varepsilon_{u_0, v_1, w_0}$; Hodges's commutation criterion characterizing $W_\Gamma(a)$ and
$C_{H_p(\Gamma)}(a)$ via common neighbor sets $T_\Gamma(\mathrm{supp}(a))$, connected components of
the induced complement graph $\Gamma^c|_{\mathrm{supp}(a)}$, and closed vertex neighborhoods
$\{v\} \cup N_\Gamma(v)$; and the exact dimension formulas and uniform upper bounds for
$W_\Gamma(a)$ over $\mathbb{Z}/p\mathbb{Z}$ across infinite-degree singleton support, finite-degree
singleton support, and support length $> 1$ in Mekler-nice graphs.

## Main declarations

- `SimpleGraph.MeklerGroup.centralizerAbSubmodule`, `SimpleGraph.MeklerGroup.centralizerAbHom`,
  `SimpleGraph.MeklerGroup.centralizerQuotientCenterMulEquiv`: The abelianized centralizer submodule
  $W_\Gamma(a) = \ker(\omega_\Gamma(a.\mathrm{ab}, -)) \le (V \to_0 \mathbb{Z}/p\mathbb{Z})$, the
  surjective homomorphism $\rho_a : C_{H_p(\Gamma)}(a) \to \mathrm{Multiplicative}(W_\Gamma(a))$,
  and the quotient group isomorphism
  $C_{H_p(\Gamma)}(a) / (Z(H_p(\Gamma)) \cap C_{H_p(\Gamma)}(a)) \simeq^*
  \mathrm{Multiplicative}(W_\Gamma(a))$.
- `SimpleGraph.MeklerGroup.evalTripleLinear`: The $(\mathbb{Z}/p\mathbb{Z})$-linear triple
  evaluation map $x \mapsto (x(u_0), x(v_1), x(w_0))$.
- `SimpleGraph.MeklerGroup.mem_centralizer_singleton_iff`,
  `SimpleGraph.MeklerGroup.mem_commonNeighborsSet_of_mem_centralizerAbSubmodule`,
  `SimpleGraph.MeklerGroup.ab_mul_eq_of_mem_centralizerAbSubmodule_of_complConnectedIn`,
  `SimpleGraph.MeklerGroup.centralizerAbSubmodule_eq_supported_of_ab_eq_single`,
  `SimpleGraph.MeklerGroup.commute_gen_pow_mul_center_iff`: Hodges's commutation criterion on
  centralizer membership, common neighbors outside $\mathrm{supp}(a)$, constant ratios on
  $\Gamma^c|_{\mathrm{supp}(a)}$-components, and singleton-support closed neighborhoods.
- `SimpleGraph.MeklerGroup.not_module_finite_centralizerAbSubmodule_of_infinite_neighborSet`,
  `SimpleGraph.MeklerGroup.exists_linearIndependent_centralizerAbSubmodule_of_infinite_neighborSet`,
  `SimpleGraph.MeklerGroup.finrank_centralizerAbSubmodule_vertexLike`,
  `SimpleGraph.MeklerGroup.exists_injective_evalTripleLinear_of_one_lt_supportLength`,
  `SimpleGraph.MeklerGroup.finrank_centralizerAbSubmodule_le_three_of_one_lt_supportLength`,
  `SimpleGraph.MeklerGroup.finrank_centralizerAbSubmodule_le_max`: Infinite-degree non-finiteness,
  finite-degree exact dimension $|N_\Gamma(v)| + 1$, uniform bound $\le 3$ for $\ell(a) > 1$ in
  Mekler-nice graphs, and combined uniform bound $\le \max(3, n_0 + 1)$.
-/

@[expose] public section

namespace SimpleGraph.MeklerGroup

open scoped commutatorElement

section CentralizerSubmodule

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

variable (Γ) in
/-- The $(\mathbb{Z}/p\mathbb{Z})$-submodule $W_\Gamma(a) = \ker(\omega_\Gamma(a.\mathrm{ab}, -))$
of $V \to_0 \mathbb{Z}/p\mathbb{Z}$ consisting of all finitely supported functions $x$ whose
non-edge cocycle with $a.\mathrm{ab}$ vanishes, defined as the kernel of
`SimpleGraph.nonEdgeCocycleBilin` evaluated at $a.\mathrm{ab}$. -/
noncomputable def centralizerAbSubmodule (a : MeklerGroup p Γ) :
    Submodule (ZMod p) (V →₀ ZMod p) :=
  (nonEdgeCocycleBilin Γ a.ab).ker

variable (Γ) in
/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.centralizerAbSubmodule`. -/
lemma centralizerAbSubmodule_def (a : MeklerGroup p Γ) :
    centralizerAbSubmodule Γ a = (nonEdgeCocycleBilin Γ a.ab).ker := rfl

variable (Γ) in
/-- `SimpleGraph.MeklerGroup.centralizerAbSubmodule` equals the kernel of the linear map
`SimpleGraph.nonEdgeCocycleBilin` evaluated at $a.\mathrm{ab}$. -/
theorem centralizerAbSubmodule_eq_ker (a : MeklerGroup p Γ) :
    centralizerAbSubmodule Γ a = (nonEdgeCocycleBilin Γ a.ab).ker := rfl

/-- A finitely supported vector $x \in V \to_0 \mathbb{Z}/p\mathbb{Z}$ belongs to
`SimpleGraph.MeklerGroup.centralizerAbSubmodule` if and only if
$\omega_\Gamma(a.\mathrm{ab}, x) = 0$. -/
@[simp, grind =]
lemma mem_centralizerAbSubmodule_iff {a : MeklerGroup p Γ} {x : V →₀ ZMod p} :
    x ∈ centralizerAbSubmodule Γ a ↔ nonEdgeCocycle Γ a.ab x = 0 := by
  rw [centralizerAbSubmodule_def, LinearMap.mem_ker, nonEdgeCocycleBilin_apply]

/-- A finitely supported vector $x \in V \to_0 \mathbb{Z}/p\mathbb{Z}$ belongs to
`SimpleGraph.MeklerGroup.centralizerAbSubmodule` if and only if
$a.\mathrm{ab}(u)\,x(v) = a.\mathrm{ab}(v)\,x(u)$ for every pair of distinct non-adjacent vertices
$u \ne v$ in $\Gamma$. -/
lemma mem_centralizerAbSubmodule_iff_forall {a : MeklerGroup p Γ} {x : V →₀ ZMod p} :
    x ∈ centralizerAbSubmodule Γ a ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ Γ.Adj u v → a.ab u * x v = a.ab v * x u := by
  rw [mem_centralizerAbSubmodule_iff, nonEdgeCocycle_eq_zero_iff]

/-- For an odd prime $p$, an element $b \in H_p(\Gamma)$ lies in the centralizer
$C_{H_p(\Gamma)}(a)$ if and only if $b.\mathrm{ab} \in W_\Gamma(a)$. -/
theorem mem_centralizer_singleton_iff [Fact p.Prime] (hp : p ≠ 2)
    {a b : MeklerGroup p Γ} :
    b ∈ Subgroup.centralizer {a} ↔ b.ab ∈ centralizerAbSubmodule Γ a := by
  rw [Subgroup.mem_centralizer_singleton_iff, Commute.symm_iff,
    ← commutatorElement_eq_one_iff_commute, commutatorElement_eq_one_iff hp,
    mem_centralizerAbSubmodule_iff]

/-- For an odd prime $p$, a vector $x \in V \to_0 \mathbb{Z}/p\mathbb{Z}$ belongs to $W_\Gamma(a)$
if and only if $x = b.\mathrm{ab}$ for some $b \in C_{H_p(\Gamma)}(a)$. -/
theorem mem_centralizerAbSubmodule_iff_exists_mem_centralizer [Fact p.Prime] (hp : p ≠ 2)
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} :
    x ∈ centralizerAbSubmodule Γ a ↔
      ∃ b ∈ Subgroup.centralizer ({a} : Set (MeklerGroup p Γ)), b.ab = x := by
  refine ⟨fun hx ↦ ⟨⟨x, 0⟩, (mem_centralizer_singleton_iff hp).mpr hx, rfl⟩, ?_⟩
  rintro ⟨b, hb, rfl⟩
  exact (mem_centralizer_singleton_iff hp).mp hb

/-- For an odd prime $p$, the underlying set of $W_\Gamma(a)$ equals the image of the centralizer
$C_{H_p(\Gamma)}(a)$ under the abelianization coordinate projection $b \mapsto b.\mathrm{ab}$. -/
theorem coe_centralizerAbSubmodule_eq_image_ab [Fact p.Prime] (hp : p ≠ 2)
    (a : MeklerGroup p Γ) :
    (centralizerAbSubmodule Γ a : Set (V →₀ ZMod p)) =
      (fun b : MeklerGroup p Γ ↦ b.ab) ''
        (Subgroup.centralizer ({a} : Set (MeklerGroup p Γ)) : Set (MeklerGroup p Γ)) := by
  ext x
  exact mem_centralizerAbSubmodule_iff_exists_mem_centralizer hp

/-- Over an odd prime $p$, the canonical group homomorphism
$\rho_a : C_{H_p(\Gamma)}(a) \to \mathrm{Multiplicative}(W_\Gamma(a))$ induced by the
abelianization coordinate projection $g \mapsto g.\mathrm{ab}$. -/
noncomputable def centralizerAbHom [Fact p.Prime] (hp : p ≠ 2) (a : MeklerGroup p Γ) :
    Subgroup.centralizer ({a} : Set (MeklerGroup p Γ)) →*
      Multiplicative (centralizerAbSubmodule Γ a) where
  toFun g := Multiplicative.ofAdd ⟨g.1.ab, (mem_centralizer_singleton_iff hp).mp g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.centralizerAbHom`. -/
lemma centralizerAbHom_def [Fact p.Prime] (hp : p ≠ 2) (a : MeklerGroup p Γ)
    (g : Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))) :
    centralizerAbHom hp a g =
      Multiplicative.ofAdd ⟨g.1.ab, (mem_centralizer_singleton_iff hp).mp g.2⟩ := rfl

/-- Evaluating `SimpleGraph.MeklerGroup.centralizerAbHom` on $g \in C_{H_p(\Gamma)}(a)$ yields
$g.\mathrm{ab}$ as an element of `SimpleGraph.MeklerGroup.centralizerAbSubmodule`. -/
@[simp, grind =]
lemma toAdd_centralizerAbHom_apply [Fact p.Prime] (hp : p ≠ 2) (a : MeklerGroup p Γ)
    (g : Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))) :
    Multiplicative.toAdd (centralizerAbHom hp a g) =
      ⟨g.1.ab, (mem_centralizer_singleton_iff hp).mp g.2⟩ := rfl

/-- Over an odd prime $p$, `SimpleGraph.MeklerGroup.centralizerAbHom` is surjective. -/
theorem centralizerAbHom_surjective [Fact p.Prime] (hp : p ≠ 2) (a : MeklerGroup p Γ) :
    Function.Surjective (centralizerAbHom hp a) := fun x ↦
  ⟨⟨⟨(Multiplicative.toAdd x).1, 0⟩,
    (mem_centralizer_singleton_iff hp).mpr (Multiplicative.toAdd x).2⟩, rfl⟩

/-- Canonical multiplicative group isomorphism identifying the centralizer quotient
$C_{H_p(\Gamma)}(a) / (Z(H_p(\Gamma)) \cap C_{H_p(\Gamma)}(a))$ over an odd prime $p$ and a graph
$\Gamma$ in which every vertex has a distinct non-neighbor with
$\mathrm{Multiplicative}(W_\Gamma(a))$. -/
noncomputable def centralizerQuotientCenterMulEquiv [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (a : MeklerGroup p Γ) :
    Subgroup.centralizer ({a} : Set (MeklerGroup p Γ)) ⧸
        (Subgroup.center (MeklerGroup p Γ)).subgroupOf
          (Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))) ≃*
      Multiplicative (centralizerAbSubmodule Γ a) where
  toFun := QuotientGroup.lift
    ((Subgroup.center (MeklerGroup p Γ)).subgroupOf
      (Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))))
    (centralizerAbHom hp a) fun _ hg ↦ by
      rw [MonoidHom.mem_ker, ← toAdd_eq_zero, Subtype.ext_iff]
      exact ab_eq_zero_of_mem_center hp hnoUniv hg
  invFun x := QuotientGroup.mk ⟨⟨(Multiplicative.toAdd x).1, 0⟩,
    (mem_centralizer_singleton_iff hp).mpr (Multiplicative.toAdd x).2⟩
  left_inv := by
    rintro ⟨g⟩
    exact QuotientGroup.eq.mpr (mem_center_of_ab_eq_zero (by simp))
  right_inv _ := rfl
  map_mul' := map_mul _

/-- Definitional unfolding lemma for
`SimpleGraph.MeklerGroup.centralizerQuotientCenterMulEquiv`. -/
lemma centralizerQuotientCenterMulEquiv_def [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (a : MeklerGroup p Γ)
    (q : Subgroup.centralizer ({a} : Set (MeklerGroup p Γ)) ⧸
      (Subgroup.center (MeklerGroup p Γ)).subgroupOf
        (Subgroup.centralizer ({a} : Set (MeklerGroup p Γ)))) :
    centralizerQuotientCenterMulEquiv hp hnoUniv a q =
      QuotientGroup.lift
        ((Subgroup.center (MeklerGroup p Γ)).subgroupOf
          (Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))))
        (centralizerAbHom hp a)
        (fun _ hg ↦ by
          rw [MonoidHom.mem_ker, ← toAdd_eq_zero, Subtype.ext_iff]
          exact ab_eq_zero_of_mem_center hp hnoUniv hg)
        q := rfl

/-- Evaluating `SimpleGraph.MeklerGroup.centralizerQuotientCenterMulEquiv` on the coset of
$g \in C_{H_p(\Gamma)}(a)$ yields $\mathrm{ofAdd}(g.\mathrm{ab})$. -/
lemma centralizerQuotientCenterMulEquiv_mk [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (a : MeklerGroup p Γ)
    (g : Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))) :
    centralizerQuotientCenterMulEquiv hp hnoUniv a (QuotientGroup.mk g) =
      Multiplicative.ofAdd ⟨g.1.ab, (mem_centralizer_singleton_iff hp).mp g.2⟩ := rfl

/-- Under `SimpleGraph.MeklerGroup.centralizerQuotientCenterMulEquiv`, the coset of
$g \in C_{H_p(\Gamma)}(a)$ maps to $g.\mathrm{ab} \in W_\Gamma(a)$. -/
@[simp, grind =]
lemma toAdd_centralizerQuotientCenterMulEquiv_mk [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (a : MeklerGroup p Γ)
    (g : Subgroup.centralizer ({a} : Set (MeklerGroup p Γ))) :
    Multiplicative.toAdd
      (centralizerQuotientCenterMulEquiv hp hnoUniv a (QuotientGroup.mk g)) =
      ⟨g.1.ab, (mem_centralizer_singleton_iff hp).mp g.2⟩ := rfl

/-- The inverse of `SimpleGraph.MeklerGroup.centralizerQuotientCenterMulEquiv` sends
$x \in \mathrm{Multiplicative}(W_\Gamma(a))$ to the coset of $(x, 0) \in C_{H_p(\Gamma)}(a)$ modulo
$Z(H_p(\Gamma)) \cap C_{H_p(\Gamma)}(a)$. -/
@[simp, grind =]
lemma centralizerQuotientCenterMulEquiv_symm_apply [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (a : MeklerGroup p Γ)
    (x : Multiplicative (centralizerAbSubmodule Γ a)) :
    (centralizerQuotientCenterMulEquiv hp hnoUniv a).symm x =
      QuotientGroup.mk ⟨⟨(Multiplicative.toAdd x).1, 0⟩,
        (mem_centralizer_singleton_iff hp).mpr (Multiplicative.toAdd x).2⟩ := rfl

/-- Evaluation of a finitely supported function $x \in V \to_0 \mathbb{Z}/p\mathbb{Z}$ at three
vertices $(u_0, v_1, w_0)$ as a $(\mathbb{Z}/p\mathbb{Z})$-linear map into
$(\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/p\mathbb{Z})$. -/
def evalTripleLinear (u₀ v₁ w₀ : V) :
    (V →₀ ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p × ZMod p) where
  toFun x := (x u₀, x v₁, x w₀)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Definitional unfolding lemma for `SimpleGraph.MeklerGroup.evalTripleLinear`. -/
lemma evalTripleLinear_def (u₀ v₁ w₀ : V) :
    (evalTripleLinear (p := p) u₀ v₁ w₀ :
        (V →₀ ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p × ZMod p)) =
      { toFun := fun x ↦ (x u₀, x v₁, x w₀)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp } := rfl

/-- Evaluating `SimpleGraph.MeklerGroup.evalTripleLinear` at $x$ returns the triple
$(x(u_0), x(v_1), x(w_0))$. -/
@[simp, grind =]
lemma evalTripleLinear_apply (u₀ v₁ w₀ : V) (x : V →₀ ZMod p) :
    evalTripleLinear (p := p) u₀ v₁ w₀ x = (x u₀, x v₁, x w₀) := rfl

end CentralizerSubmodule

section HodgesCommutationCriterion

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- For prime $p$, if $x \in W_\Gamma(a)$, then every vertex
$w \in \mathrm{supp}(x) \setminus \mathrm{supp}(a)$ belongs to the common neighbor set
$T_\Gamma(\mathrm{supp}(a))$. -/
theorem mem_commonNeighborsSet_of_mem_centralizerAbSubmodule [Fact p.Prime]
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} (hx : x ∈ centralizerAbSubmodule Γ a)
    {w : V} (hw : w ∈ x.support) (hwa : w ∉ a.support) :
    w ∈ Γ.commonNeighborsSet (a.support : Set V) := by
  rw [mem_commonNeighborsSet_iff]
  intro u hu
  rw [Finset.mem_coe, mem_support_iff] at hu
  rw [Finsupp.mem_support_iff] at hw
  rw [mem_support_iff, not_not] at hwa
  have huw : u ≠ w := fun h ↦ hu (h ▸ hwa)
  by_contra hnadj
  have heq := (mem_centralizerAbSubmodule_iff_forall.mp hx) huw (fun h ↦ hnadj h.symm)
  rw [hwa, zero_mul] at heq
  exact mul_ne_zero hu hw heq

/-- For an odd prime $p$, if $a$ and $b$ commute in $H_p(\Gamma)$, every vertex in
$\mathrm{supp}(b) \setminus \mathrm{supp}(a)$ belongs to $T_\Gamma(\mathrm{supp}(a))$. -/
theorem mem_commonNeighborsSet_of_commute_of_notMem_support [Fact p.Prime] (hp : p ≠ 2)
    {a b : MeklerGroup p Γ} (hab : Commute a b)
    {w : V} (hw : w ∈ b.support) (hwa : w ∉ a.support) :
    w ∈ Γ.commonNeighborsSet (a.support : Set V) := by
  have hx : b.ab ∈ centralizerAbSubmodule Γ a :=
    (mem_centralizer_singleton_iff hp).mp (Subgroup.mem_centralizer_singleton_iff.mpr hab.symm)
  rw [support_def] at hw
  exact mem_commonNeighborsSet_of_mem_centralizerAbSubmodule hx hw hwa

/-- For prime $p$, if $x \in W_\Gamma(a)$ and $u, v \in V$ lie in the same connected component of
the induced complement graph $\Gamma^c|_{\mathrm{supp}(a)}$, then
$a.\mathrm{ab}(u)\,x(v) = a.\mathrm{ab}(v)\,x(u)$. -/
theorem ab_mul_eq_of_mem_centralizerAbSubmodule_of_complConnectedIn [Fact p.Prime]
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} (hx : x ∈ centralizerAbSubmodule Γ a)
    {u v : V} (hconn : Γ.ComplConnectedIn (a.support : Set V) u v) :
    a.ab u * x v = a.ab v * x u := by
  rw [complConnectedIn_iff] at hconn
  induction hconn with
  | rel y z hyz =>
    by_cases hyz_eq : y = z
    · subst hyz_eq; rfl
    · exact (mem_centralizerAbSubmodule_iff_forall.mp hx) hyz_eq hyz.2.2
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans w y z hwy _ ih₁ ih₂ =>
    by_cases hwy_eq : w = y
    · subst hwy_eq; exact ih₂
    · have hy : a.ab y ≠ 0 := mem_support_iff.mp
        (Finset.mem_coe.mp ((complConnectedIn_iff.mpr hwy).mem_right_of_ne hwy_eq))
      apply mul_left_cancel₀ hy
      calc
        a.ab y * (a.ab w * x z) = a.ab w * (a.ab y * x z) := by ring
        _ = a.ab w * (a.ab z * x y) := by rw [ih₂]
        _ = a.ab z * (a.ab w * x y) := by ring
        _ = a.ab z * (a.ab y * x w) := by rw [ih₁]
        _ = a.ab y * (a.ab z * x w) := by ring

/-- For prime $p$, if $x \in W_\Gamma(a)$ and $u, v \in \mathrm{supp}(a)$ lie in the same connected
component of $\Gamma^c|_{\mathrm{supp}(a)}$, then
$x(u)\,(a.\mathrm{ab}(u))^{-1} = x(v)\,(a.\mathrm{ab}(v))^{-1}$ in $\mathbb{Z}/p\mathbb{Z}$. -/
lemma ratio_eq_of_mem_centralizerAbSubmodule_of_complConnectedIn [Fact p.Prime]
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} (hx : x ∈ centralizerAbSubmodule Γ a)
    {u v : V} (hu : u ∈ a.support) (hv : v ∈ a.support)
    (hconn : Γ.ComplConnectedIn (a.support : Set V) u v) :
    x u * (a.ab u)⁻¹ = x v * (a.ab v)⁻¹ := by
  have hu_ne : a.ab u ≠ 0 := mem_support_iff.mp hu
  have hv_ne : a.ab v ≠ 0 := mem_support_iff.mp hv
  have heq := ab_mul_eq_of_mem_centralizerAbSubmodule_of_complConnectedIn hx hconn
  calc
    x u * (a.ab u)⁻¹ = x u * (a.ab v * (a.ab v)⁻¹) * (a.ab u)⁻¹ := by
      rw [mul_inv_cancel₀ hv_ne, mul_one]
    _ = (a.ab v * x u) * (a.ab u)⁻¹ * (a.ab v)⁻¹ := by ring
    _ = (a.ab u * x v) * (a.ab u)⁻¹ * (a.ab v)⁻¹ := by rw [← heq]
    _ = x v * (a.ab u * (a.ab u)⁻¹) * (a.ab v)⁻¹ := by ring
    _ = x v * (a.ab v)⁻¹ := by rw [mul_inv_cancel₀ hu_ne, mul_one]

/-- For prime $p$, if $x \in W_\Gamma(a)$ and $v \in \mathrm{supp}(a)$ is connected to $u \in V$ in
$\Gamma^c|_{\mathrm{supp}(a)}$, then $x(v) = x(u)\,(a.\mathrm{ab}(u))^{-1}\,a.\mathrm{ab}(v)$. -/
theorem eq_mul_inv_mul_of_mem_centralizerAbSubmodule_of_complConnectedIn [Fact p.Prime]
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} (hx : x ∈ centralizerAbSubmodule Γ a)
    {u v : V} (hv : v ∈ a.support) (hconn : Γ.ComplConnectedIn (a.support : Set V) u v) :
    x v = x u * (a.ab u)⁻¹ * a.ab v := by
  have hu : u ∈ a.support :=
    Finset.mem_coe.mp (hconn.mem_left_of_mem_right (Finset.mem_coe.mpr hv))
  have hv_ne : a.ab v ≠ 0 := mem_support_iff.mp hv
  have hrat := ratio_eq_of_mem_centralizerAbSubmodule_of_complConnectedIn hx hu hv hconn
  calc
    x v = x v * ((a.ab v)⁻¹ * a.ab v) := by rw [inv_mul_cancel₀ hv_ne, mul_one]
    _ = (x v * (a.ab v)⁻¹) * a.ab v := by ring
    _ = x u * (a.ab u)⁻¹ * a.ab v := by rw [hrat]

/-- For an odd prime $p$, if $a$ and $b$ commute in $H_p(\Gamma)$ and $u, v \in V$ lie in the same
connected component of $\Gamma^c|_{\mathrm{supp}(a)}$, then
$a.\mathrm{ab}(u)\,b.\mathrm{ab}(v) = a.\mathrm{ab}(v)\,b.\mathrm{ab}(u)$. -/
theorem ab_mul_eq_of_commute_of_complConnectedIn [Fact p.Prime] (hp : p ≠ 2)
    {a b : MeklerGroup p Γ} (hab : Commute a b)
    {u v : V} (hconn : Γ.ComplConnectedIn (a.support : Set V) u v) :
    a.ab u * b.ab v = a.ab v * b.ab u := by
  have hx : b.ab ∈ centralizerAbSubmodule Γ a :=
    (mem_centralizer_singleton_iff hp).mp (Subgroup.mem_centralizer_singleton_iff.mpr hab.symm)
  exact ab_mul_eq_of_mem_centralizerAbSubmodule_of_complConnectedIn hx hconn

/-- For prime $p$, if $a \in H_p(\Gamma)$ satisfies $a.\mathrm{ab} = \mathrm{single}(v, \alpha)$
with $\alpha \ne 0$, then $W_\Gamma(a)$ equals the submodule of functions supported on the closed
neighborhood $\{v\} \cup N_\Gamma(v)$. -/
theorem centralizerAbSubmodule_eq_supported_of_ab_eq_single [Fact p.Prime]
    {a : MeklerGroup p Γ} {v : V} {α : ZMod p} (hα : α ≠ 0) (hab : a.ab = Finsupp.single v α) :
    centralizerAbSubmodule Γ a =
      Finsupp.supported (ZMod p) (ZMod p) (insert v (Γ.neighborSet v)) := by
  ext x
  rw [mem_centralizerAbSubmodule_iff_forall, Finsupp.mem_supported]
  constructor
  · intro hx w hw
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hw
    by_cases hwv : w = v
    · subst hwv; exact Set.mem_insert w _
    · refine Set.mem_insert_of_mem v ?_
      rw [mem_neighborSet]
      by_contra hnadj
      have heq := hx (Ne.symm hwv) hnadj
      classical
      rw [hab, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwv, zero_mul] at heq
      exact mul_ne_zero hα hw heq
  · intro hx u w huw hnadj
    classical
    rw [hab]
    by_cases huv : u = v
    · subst huv
      have hwu : w ≠ u := huw.symm
      have hw_not_mem : w ∉ x.support := fun hw ↦
        (hx hw).elim (fun h ↦ hwu h) (fun hadj ↦ hnadj hadj)
      rw [Finsupp.notMem_support_iff.mp hw_not_mem, mul_zero, Finsupp.single_eq_of_ne hwu, zero_mul]
    · by_cases hwv : w = v
      · subst hwv
        have hu_not_mem : u ∉ x.support := fun hu ↦
          (hx hu).elim (fun h ↦ huw h) (fun hadj ↦ hnadj hadj.symm)
        rw [Finsupp.single_eq_of_ne huv, zero_mul, Finsupp.notMem_support_iff.mp hu_not_mem,
          mul_zero]
      · rw [Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne hwv, zero_mul, zero_mul]

/-- For an odd prime $p$, natural exponent $m \in \mathbb{N}$ with $(m : \mathbb{Z}/p\mathbb{Z})
\ne 0$, and $z \in H_p(\Gamma)$ with $z.\mathrm{ab} = 0$, an element $b \in H_p(\Gamma)$ commutes
with $x_v^m z$ if and only if every vertex $w \in \mathrm{supp}(b)$ satisfies $w = v$ or
$\Gamma.\mathrm{Adj}\,v\,w$. -/
theorem commute_gen_pow_mul_center_iff [Fact p.Prime] (hp : p ≠ 2)
    {v : V} {m : ℕ} (hm : (m : ZMod p) ≠ 0) {z b : MeklerGroup p Γ} (hz : z.ab = 0) :
    Commute ((gen p Γ v) ^ m * z) b ↔ ∀ w ∈ b.support, w = v ∨ Γ.Adj v w := by
  have hab : ((gen p Γ v) ^ m * z).ab = Finsupp.single v (m : ZMod p) := by
    simp only [mul_ab, gen_pow, hz, add_zero]
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_eq_one_iff hp,
    ← mem_centralizerAbSubmodule_iff, centralizerAbSubmodule_eq_supported_of_ab_eq_single hm hab,
    Finsupp.mem_supported, ← support_def, Set.subset_def]
  simp only [Finset.mem_coe, Set.mem_insert_iff, mem_neighborSet]

end HodgesCommutationCriterion

section CentralizerDimensionBounds

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- For prime $p$, if $a \in H_p(\Gamma)$ satisfies $a.\mathrm{ab} = \mathrm{single}(v, \alpha)$
with $\alpha \ne 0$ and $v$ has infinitely many neighbors in $\Gamma$, then $W_\Gamma(a)$ is not a
finitely generated $(\mathbb{Z}/p\mathbb{Z})$-module. -/
theorem not_module_finite_centralizerAbSubmodule_of_infinite_neighborSet [Fact p.Prime]
    {a : MeklerGroup p Γ} {v : V} {α : ZMod p} (hα : α ≠ 0)
    (hab : a.ab = Finsupp.single v α) (hinf : (Γ.neighborSet v).Infinite) :
    ¬ Module.Finite (ZMod p) (centralizerAbSubmodule Γ a) := by
  rw [centralizerAbSubmodule_eq_supported_of_ab_eq_single hα hab]
  intro hfin
  have : Module.Finite (ZMod p) (↥(insert v (Γ.neighborSet v)) →₀ ZMod p) :=
    Module.Finite.equiv
      (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (insert v (Γ.neighborSet v)))
  have hfin_idx : Finite ↥(insert v (Γ.neighborSet v)) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ZMod p))
  exact hinf ((Set.finite_coe_iff.mp hfin_idx).subset (Set.subset_insert v _))

/-- For prime $p$, if $\mathrm{supp}(a) = \{v\}$ and $v$ has infinitely many neighbors in $\Gamma$,
then $W_\Gamma(a)$ is not a finitely generated $(\mathbb{Z}/p\mathbb{Z})$-module. -/
theorem not_module_finite_centralizerAbSubmodule_of_support_eq_singleton [Fact p.Prime]
    {a : MeklerGroup p Γ} {v : V} (hsupp : a.support = {v}) (hinf : (Γ.neighborSet v).Infinite) :
    ¬ Module.Finite (ZMod p) (centralizerAbSubmodule Γ a) := by
  obtain ⟨hα, hab⟩ := Finsupp.support_eq_singleton.mp ((support_def a).symm.trans hsupp)
  exact not_module_finite_centralizerAbSubmodule_of_infinite_neighborSet hα hab hinf

/-- For prime $p$, if $a \in H_p(\Gamma)$ satisfies $a.\mathrm{ab} = \mathrm{single}(v, \alpha)$
with $\alpha \ne 0$ and $v$ has infinitely many neighbors in $\Gamma$, then for every
$n \in \mathbb{N}$ the submodule $W_\Gamma(a)$ contains a $(\mathbb{Z}/p\mathbb{Z})$-linearly
independent family indexed by $\mathrm{Fin}\,n$. -/
lemma exists_linearIndependent_centralizerAbSubmodule_of_infinite_neighborSet [Fact p.Prime]
    {a : MeklerGroup p Γ} {v : V} {α : ZMod p} (hα : α ≠ 0)
    (hab : a.ab = Finsupp.single v α) (hinf : (Γ.neighborSet v).Infinite) (n : ℕ) :
    ∃ f : Fin n → centralizerAbSubmodule Γ a, LinearIndependent (ZMod p) f := by
  rw [centralizerAbSubmodule_eq_supported_of_ab_eq_single hα hab]
  have hinf_ins : (insert v (Γ.neighborSet v)).Infinite := hinf.mono (Set.subset_insert v _)
  have : Infinite ↥(insert v (Γ.neighborSet v)) := hinf_ins.to_subtype
  let e := (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p)
    (insert v (Γ.neighborSet v))).symm
  let b := (Finsupp.basisSingleOne (R := ZMod p) (ι := ↥(insert v (Γ.neighborSet v)))).map e
  exact ⟨fun i : Fin n ↦ b (Infinite.natEmbedding _ i),
    b.linearIndependent.comp _ ((Infinite.natEmbedding _).injective.comp Fin.val_injective)⟩

/-- For prime $p$, if $a \in H_p(\Gamma)$ satisfies $a.\mathrm{ab} = \mathrm{single}(v, \alpha)$
with $\alpha \ne 0$ and $v$ has finitely many neighbors in $\Gamma$, then $W_\Gamma(a)$ is a
finitely generated $(\mathbb{Z}/p\mathbb{Z})$-module. -/
lemma module_finite_centralizerAbSubmodule_vertexLike [Fact p.Prime]
    {a : MeklerGroup p Γ} {v : V} {α : ZMod p} (hα : α ≠ 0)
    (hab : a.ab = Finsupp.single v α) (hfin : (Γ.neighborSet v).Finite) :
    Module.Finite (ZMod p) (centralizerAbSubmodule Γ a) := by
  rw [centralizerAbSubmodule_eq_supported_of_ab_eq_single hα hab]
  have : Finite ↥(insert v (Γ.neighborSet v)) := (hfin.insert v).to_subtype
  exact Module.Finite.equiv
    (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (insert v (Γ.neighborSet v))).symm

/-- For prime $p$, if $a \in H_p(\Gamma)$ satisfies $a.\mathrm{ab} = \mathrm{single}(v, \alpha)$
with $\alpha \ne 0$ and $v$ has finitely many neighbors in $\Gamma$, then
$\dim_{\mathbb{Z}/p\mathbb{Z}} W_\Gamma(a) = |N_\Gamma(v)| + 1$. -/
theorem finrank_centralizerAbSubmodule_vertexLike [Fact p.Prime]
    {a : MeklerGroup p Γ} {v : V} {α : ZMod p} (hα : α ≠ 0)
    (hab : a.ab = Finsupp.single v α) (hfin : (Γ.neighborSet v).Finite) :
    Module.finrank (ZMod p) (centralizerAbSubmodule Γ a) = (Γ.neighborSet v).ncard + 1 := by
  rw [centralizerAbSubmodule_eq_supported_of_ab_eq_single hα hab]
  have h1 := LinearEquiv.finrank_eq
    (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (insert v (Γ.neighborSet v)))
  rw [h1, Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ZMod p)),
    Nat.card_coe_set_eq]
  exact Set.ncard_insert_of_notMem Γ.notMem_neighborSet_self hfin

/-- Over a prime $p$ and a Mekler-nice graph $\Gamma$, if $a \in H_p(\Gamma)$ satisfies
$\ell(a) > 1$, then there exist three vertices $u_0, v_1, w_0 \in V$ such that the restricted
triple evaluation map $\varepsilon_{u_0, v_1, w_0}|_{W_\Gamma(a)}$ is injective. -/
lemma exists_injective_evalTripleLinear_of_one_lt_supportLength [Fact p.Prime]
    (hΓ : Γ.IsMeklerNice) {a : MeklerGroup p Γ} (hsupp : 1 < a.supportLength) :
    ∃ u₀ v₁ w₀ : V,
      Function.Injective
        ((evalTripleLinear (p := p) u₀ v₁ w₀).domRestrict (centralizerAbSubmodule Γ a)) := by
  rcases one_lt_supportLength_iff.mp hsupp with ⟨u₀, v₀, hu₀, hv₀, hu₀v₀⟩
  have hsub : (Γ.commonNeighborsSet (a.support : Set V)).Subsingleton :=
    hΓ.subsingleton_commonNeighborsSet (Finset.mem_coe.mpr hu₀) (Finset.mem_coe.mpr hv₀) hu₀v₀
  have hw₀_ex : ∃ w₀ : V, ∀ w ∈ Γ.commonNeighborsSet (a.support : Set V), w = w₀ := by
    by_cases hT : (Γ.commonNeighborsSet (a.support : Set V)).Nonempty
    · rcases hT with ⟨w₀, hw₀⟩
      exact ⟨w₀, fun w hw ↦ hsub hw hw₀⟩
    · exact ⟨u₀, fun w hw ↦ (hT ⟨w, hw⟩).elim⟩
  have hv₁_ex : ∃ v₁ : V, ∀ u ∈ a.support,
      Γ.ComplConnectedIn (a.support : Set V) u₀ u ∨
        Γ.ComplConnectedIn (a.support : Set V) v₁ u := by
    by_cases hC : ∃ v₁ ∈ a.support, ¬ Γ.ComplConnectedIn (a.support : Set V) u₀ v₁
    · rcases hC with ⟨v₁, hv₁, hnv₁⟩
      exact ⟨v₁, fun u hu ↦ or_iff_not_imp_left.mpr
        (hΓ.complConnectedIn_of_not_complConnectedIn (Finset.mem_coe.mpr hu₀)
          (Finset.mem_coe.mpr hv₁) (Finset.mem_coe.mpr hu) hnv₁)⟩
    · exact ⟨u₀, fun u hu ↦ Or.inl (by_contra fun hnu ↦ hC ⟨u, hu, hnu⟩)⟩
  rcases hw₀_ex with ⟨w₀, hw₀⟩
  rcases hv₁_ex with ⟨v₁, hv₁⟩
  refine ⟨u₀, v₁, w₀, ?_⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ hx0
  have hxu₀ : x u₀ = 0 := congrArg Prod.fst hx0
  have hxv₁ : x v₁ = 0 := congrArg (Prod.fst ∘ Prod.snd) hx0
  have hxw₀ : x w₀ = 0 := congrArg (Prod.snd ∘ Prod.snd) hx0
  ext u
  simp only [Submodule.coe_zero, Finsupp.zero_apply]
  by_cases hu : u ∈ a.support
  · rcases hv₁ u hu with hconn₀ | hconn₁
    · rw [eq_mul_inv_mul_of_mem_centralizerAbSubmodule_of_complConnectedIn hx hu hconn₀,
        hxu₀, zero_mul, zero_mul]
    · rw [eq_mul_inv_mul_of_mem_centralizerAbSubmodule_of_complConnectedIn hx hu hconn₁,
        hxv₁, zero_mul, zero_mul]
  · by_contra hxu
    have hu_T : u ∈ Γ.commonNeighborsSet (a.support : Set V) :=
      mem_commonNeighborsSet_of_mem_centralizerAbSubmodule hx (Finsupp.mem_support_iff.mpr hxu) hu
    exact hxu (hw₀ u hu_T ▸ hxw₀)

/-- Over a prime $p$ and a Mekler-nice graph $\Gamma$, if $\ell(a) > 1$, then $W_\Gamma(a)$ is
finite-dimensional over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem module_finite_centralizerAbSubmodule_of_one_lt_supportLength [Fact p.Prime]
    (hΓ : Γ.IsMeklerNice) {a : MeklerGroup p Γ} (hsupp : 1 < a.supportLength) :
    Module.Finite (ZMod p) (centralizerAbSubmodule Γ a) := by
  rcases exists_injective_evalTripleLinear_of_one_lt_supportLength hΓ hsupp with ⟨u₀, v₁, w₀, hinj⟩
  exact Module.Finite.of_injective
    ((evalTripleLinear (p := p) u₀ v₁ w₀).domRestrict (centralizerAbSubmodule Γ a)) hinj

/-- Over a prime $p$ and a Mekler-nice graph $\Gamma$, if $\ell(a) > 1$, then
$\dim_{\mathbb{Z}/p\mathbb{Z}} W_\Gamma(a) \le 3$. -/
theorem finrank_centralizerAbSubmodule_le_three_of_one_lt_supportLength [Fact p.Prime]
    (hΓ : Γ.IsMeklerNice) {a : MeklerGroup p Γ} (hsupp : 1 < a.supportLength) :
    Module.finrank (ZMod p) (centralizerAbSubmodule Γ a) ≤ 3 := by
  rcases exists_injective_evalTripleLinear_of_one_lt_supportLength hΓ hsupp with ⟨u₀, v₁, w₀, hinj⟩
  have hle : Module.finrank (ZMod p) (centralizerAbSubmodule Γ a) ≤
      Module.finrank (ZMod p) (ZMod p × ZMod p × ZMod p) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_self] at hle
  omega

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$, if $a \in H_p(\Gamma) \setminus
Z(H_p(\Gamma))$ has the property that whenever $\mathrm{supp}(a) = \{v\}$ the vertex $v$ has
finitely many neighbors in $\Gamma$, then $W_\Gamma(a)$ is finite-dimensional over
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem module_finite_centralizerAbSubmodule_of_forall_support_eq_singleton
    [Fact p.Prime] (hp : p ≠ 2) (hΓ : Γ.IsMeklerNice)
    {a : MeklerGroup p Γ} (ha : a ∉ Subgroup.center (MeklerGroup p Γ))
    (hfin₁ : ∀ v : V, a.support = {v} → (Γ.neighborSet v).Finite) :
    Module.Finite (ZMod p) (centralizerAbSubmodule Γ a) := by
  have hne0 : a.supportLength ≠ 0 := by
    rwa [ne_eq, ← mem_center_iff_supportLength_eq_zero hp hΓ.exists_ne_not_adj]
  by_cases h1 : a.supportLength = 1
  · rcases supportLength_eq_one_iff.mp h1 with ⟨v, hv⟩
    obtain ⟨hα, hab⟩ := Finsupp.support_eq_singleton.mp ((support_def a).symm.trans hv)
    exact module_finite_centralizerAbSubmodule_vertexLike hα hab (hfin₁ v hv)
  · exact module_finite_centralizerAbSubmodule_of_one_lt_supportLength hΓ (by omega)

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$ whose finite vertex neighborhoods have
cardinality at most $n_0$, if $a \in H_p(\Gamma) \setminus Z(H_p(\Gamma))$ has a finite
neighborhood $N_\Gamma(v)$ whenever $\mathrm{supp}(a) = \{v\}$, then
$\dim_{\mathbb{Z}/p\mathbb{Z}} W_\Gamma(a) \le \max(3, n_0 + 1)$. -/
theorem finrank_centralizerAbSubmodule_le_max [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) {n₀ : ℕ}
    (hdeg : ∀ v : V, (Γ.neighborSet v).Finite → (Γ.neighborSet v).ncard ≤ n₀)
    {a : MeklerGroup p Γ} (ha : a ∉ Subgroup.center (MeklerGroup p Γ))
    (hfin₁ : ∀ v : V, a.support = {v} → (Γ.neighborSet v).Finite) :
    Module.finrank (ZMod p) (centralizerAbSubmodule Γ a) ≤ max 3 (n₀ + 1) := by
  have hne0 : a.supportLength ≠ 0 := by
    rwa [ne_eq, ← mem_center_iff_supportLength_eq_zero hp hΓ.exists_ne_not_adj]
  by_cases h1 : a.supportLength = 1
  · rcases supportLength_eq_one_iff.mp h1 with ⟨v, hv⟩
    obtain ⟨hα, hab⟩ := Finsupp.support_eq_singleton.mp ((support_def a).symm.trans hv)
    rw [finrank_centralizerAbSubmodule_vertexLike hα hab (hfin₁ v hv)]
    have hle := hdeg v (hfin₁ v hv)
    omega
  · have hle3 := finrank_centralizerAbSubmodule_le_three_of_one_lt_supportLength (a := a) hΓ
      (by omega)
    omega

end CentralizerDimensionBounds

section Witnesses

/-- Concrete positive centralizer-submodule witness in $H_3(C_5)$: the basis vector
$\mathrm{single}(1, 1)$ lies in $W_{C_5}(x_0)$ since vertices $0$ and $1$ are adjacent in $C_5$. -/
theorem cycleGraph_five_mem_centralizerAbSubmodule :
    Finsupp.single (1 : Fin 5) (1 : ZMod 3) ∈
      centralizerAbSubmodule (SimpleGraph.cycleGraph 5)
        (gen 3 (SimpleGraph.cycleGraph 5) 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← gen_ab (p := 3) (Γ := SimpleGraph.cycleGraph 5) 1,
    ← mem_centralizer_singleton_iff (by decide : (3 : ℕ) ≠ 2),
    Subgroup.mem_centralizer_singleton_iff]
  exact cycleGraph_five_commute_gen.symm

/-- Concrete negative centralizer-submodule witness in $H_3(C_5)$: the basis vector
$\mathrm{single}(2, 1)$ does not lie in $W_{C_5}(x_0)$ since vertices $0$ and $2$ are distinct and
non-adjacent in $C_5$. -/
theorem cycleGraph_five_not_mem_centralizerAbSubmodule :
    Finsupp.single (2 : Fin 5) (1 : ZMod 3) ∉
      centralizerAbSubmodule (SimpleGraph.cycleGraph 5)
        (gen 3 (SimpleGraph.cycleGraph 5) 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← gen_ab (p := 3) (Γ := SimpleGraph.cycleGraph 5) 2,
    ← mem_centralizer_singleton_iff (by decide : (3 : ℕ) ≠ 2),
    Subgroup.mem_centralizer_singleton_iff, Commute.symm_iff]
  exact cycleGraph_five_not_commute_gen

/-- Concrete vertex-like centralizer dimension witness in $H_3(C_5)$: the abelianized centralizer
$W_{C_5}(x_0)$ over the $5$-cycle graph has dimension $|N_{C_5}(0)| + 1 = 3$ over
$\mathbb{Z}/3\mathbb{Z}$. -/
theorem cycleGraph_five_finrank_centralizerAbSubmodule_gen :
    Module.finrank (ZMod 3)
      (centralizerAbSubmodule (SimpleGraph.cycleGraph 5)
        (gen 3 (SimpleGraph.cycleGraph 5) 0)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [finrank_centralizerAbSubmodule_vertexLike (one_ne_zero : (1 : ZMod 3) ≠ 0) (gen_ab 0)
    (Set.toFinite _)]
  have hset : (SimpleGraph.cycleGraph 5).neighborSet 0 = ({1, 4} : Set (Fin 5)) := by
    ext x
    fin_cases x <;> decide
  rw [hset, Set.ncard_pair (by decide)]

/-- Concrete non-vacuity witness for support length $> 1$ in the Mekler-nice graph $C_5$: the
product $x_0 x_2 \in H_3(C_5)$ has support length $> 1$ and finite-dimensional abelianized
centralizer of dimension at most $3$. -/
theorem cycleGraph_five_exists_one_lt_supportLength_finrank_le_three :
    ∃ a : MeklerGroup 3 (SimpleGraph.cycleGraph 5),
      1 < a.supportLength ∧
      Module.Finite (ZMod 3) (centralizerAbSubmodule (SimpleGraph.cycleGraph 5) a) ∧
      Module.finrank (ZMod 3) (centralizerAbSubmodule (SimpleGraph.cycleGraph 5) a) ≤ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := gen 3 (SimpleGraph.cycleGraph 5) 0 * gen 3 (SimpleGraph.cycleGraph 5) 2
  have hlen : 1 < a.supportLength :=
    one_lt_supportLength_iff.mpr
      ⟨0, 2, mem_support_iff.mpr (by simp [a]), mem_support_iff.mpr (by simp [a]), by decide⟩
  exact ⟨a, hlen,
    module_finite_centralizerAbSubmodule_of_one_lt_supportLength cycleGraph_five_isMeklerNice hlen,
    finrank_centralizerAbSubmodule_le_three_of_one_lt_supportLength cycleGraph_five_isMeklerNice
      hlen⟩

/-- Concrete infinite-degree non-finiteness witness: for the complete graph $\top$ on $\mathbb{N}$
and $p = 3$, the abelianized centralizer submodule of $x_0$ is not finitely generated over
$\mathbb{Z}/3\mathbb{Z}$. -/
theorem top_nat_not_module_finite_centralizerAbSubmodule_gen :
    ¬ Module.Finite (ZMod 3)
      (centralizerAbSubmodule (⊤ : SimpleGraph ℕ) (gen 3 (⊤ : SimpleGraph ℕ) 0)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hinf : ((⊤ : SimpleGraph ℕ).neighborSet 0).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + 1)
      (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ ?_
    simp
  exact not_module_finite_centralizerAbSubmodule_of_infinite_neighborSet
    (one_ne_zero : (1 : ZMod 3) ≠ 0) (gen_ab 0) hinf

end Witnesses

end SimpleGraph.MeklerGroup
