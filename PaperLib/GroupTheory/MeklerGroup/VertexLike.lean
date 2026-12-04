module

public import PaperLib.GroupTheory.MeklerGroup.Centralizer

import PaperLib.GroupTheory.MeklerGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Characterization of Vertex-Like Elements and Group-Theoretic Graph Recovery

This module establishes the group-theoretic characterizations of vertex-like elements in Mekler's
group $H_p(\Gamma)$ over an odd prime $p$ and recovers the underlying graph $\Gamma = (V, E)$ from
the pure group structure of $H_p(\Gamma)$. Specifically, we prove:

1. Over a graph where every vertex admits a distinct non-neighbor, an element $g \in H_p(\Gamma)$
   is vertex-like if and only if $g.\mathrm{ab} = \mathrm{single}(v, \alpha)$ for some $v \in V$
   and $\alpha \in (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$, if and only if $\ell(g) = 1$; in
   particular, no vertex-like element is central and $1$ is not vertex-like.
2. Over a Mekler-nice graph $\Gamma$, any element $a \in H_p(\Gamma)$ with $\ell(a) > 1$ has
   $\omega_\Gamma$-isotropic abelianized centralizer submodule $W_\Gamma(a)$ (for every prime $p$)
   and hence an abelian centralizer $C_{H_p(\Gamma)}(a)$ (for odd prime $p$).
3. Hodges's characterization over a Mekler-nice graph: $g \in H_p(\Gamma)$ is vertex-like if and
   only if $g \notin Z(H_p(\Gamma))$ and $C_{H_p(\Gamma)}(g)$ is non-abelian.
4. Finite-degree dimension threshold ($n_0 \ge 3$): when all vertex neighborhoods in a Mekler-nice
   graph are finite of cardinality at least $n_0 \ge 3$, a non-central element $g$ is vertex-like
   if and only if $\dim_{\mathbb{Z}/p\mathbb{Z}} W_\Gamma(g) \ge n_0 + 1$.
5. First-order power-product criterion for $(\mathbb{Z}/p\mathbb{Z})$-linear independence of $d$
   vectors in $W_\Gamma(g)$ via $d$ commuting elements with no nontrivial central power product.
6. Five-way equivalence (`List.TFAE`) characterizing infinite-degree vertex-like elements over a
   Mekler-nice graph with finite vertex degrees bounded above by $n_0$.
7. Group-theoretic recovery of vertex equality $u = v$ and graph adjacency
   $\Gamma.\mathrm{Adj}\,u\,v$ from central coset power relations and commutation of
   vertex-like elements, together with concrete witnesses in $H_3(C_5)$.

## Main declarations

- `SimpleGraph.MeklerGroup.isVertexLike_iff_exists_ab_eq_single`,
  `SimpleGraph.MeklerGroup.isVertexLike_iff_supportLength_eq_one`,
  `SimpleGraph.MeklerGroup.not_mem_center_of_isVertexLike`,
  `SimpleGraph.MeklerGroup.not_isVertexLike_one`: Abelianization and support-length-$1$ criteria
  for vertex-like elements and disjointness from $Z(H_p(\Gamma))$.
- `SimpleGraph.MeklerGroup.nonEdgeCocycle_eq_zero_of_one_lt_supportLength`,
  `SimpleGraph.MeklerGroup.commute_of_mem_centralizer_of_one_lt_supportLength`: Vanishing of
  $\omega_\Gamma$ on $W_\Gamma(a)$ and commutativity of $C_{H_p(\Gamma)}(a)$ when $\ell(a) > 1$ in
  a Mekler-nice graph.
- `SimpleGraph.MeklerGroup.isVertexLike_iff_nonabelian_centralizer`,
  `SimpleGraph.MeklerGroup.isVertexLike_iff_le_finrank_centralizerAbSubmodule`: Hodges's
  non-abelian centralizer characterization and finite-degree dimension threshold ($n_0 \ge 3$).
- `SimpleGraph.MeklerGroup.exists_linearIndependent_centralizerAbSubmodule_iff`: Power-product
  criterion for $(\mathbb{Z}/p\mathbb{Z})$-linear independence in $W_\Gamma(g)$.
- `SimpleGraph.MeklerGroup.exists_infinite_neighborSet_vertexLike_iff_not_finite_centralizer`,
  `SimpleGraph.MeklerGroup.exists_infinite_neighborSet_vertexLike_iff_not_finrank_le_max`,
  `SimpleGraph.MeklerGroup.exists_infinite_neighborSet_vertexLike_iff_exists_linearIndependent`,
  `SimpleGraph.MeklerGroup.exists_infinite_neighborSet_vertexLike_iff_exists_commute_prod`,
  `SimpleGraph.MeklerGroup.exists_infinite_neighborSet_vertexLike_tfae`: Five-way equivalence for
  infinite-degree vertex-like elements.
- `SimpleGraph.MeklerGroup.vertexLike_same_vertex_iff`,
  `SimpleGraph.MeklerGroup.vertexLike_same_vertex_iff_exists_lt`,
  `SimpleGraph.MeklerGroup.vertexLike_adj_iff`,
  `SimpleGraph.MeklerGroup.vertexLike_adj_iff_forall_lt`: Group-theoretic recovery of vertex
  equality and graph adjacency on vertex-like elements.
-/

@[expose] public section

namespace SimpleGraph.MeklerGroup

open scoped commutatorElement

section SupportLengthOneCriteria

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

private lemma pow_mod_eq (g : MeklerGroup p Γ) (k : ℕ) : g ^ (k % p) = g ^ k := by
  rw [npow_eq, npow_eq, ZMod.natCast_mod]

private lemma natCast_ne_zero_of_pos_of_lt {k : ℕ} (hk₀ : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := fun h0 ↦
  absurd (Nat.le_of_dvd hk₀ ((ZMod.natCast_eq_zero_iff k p).mp h0)) hkp.not_ge

private lemma mod_pos_and_lt_of_natCast_ne_zero [NeZero p] {k : ℕ} (hk : (k : ZMod p) ≠ 0) :
    0 < k % p ∧ k % p < p :=
  ⟨Nat.pos_of_ne_zero fun hmod ↦
    hk ((ZMod.natCast_eq_zero_iff k p).mpr (Nat.dvd_of_mod_eq_zero hmod)),
    Nat.mod_lt k (NeZero.pos p)⟩

/-- Over an odd prime $p$ and a graph $\Gamma$ in which every vertex admits a distinct
non-neighbor, an element $g \in H_p(\Gamma)$ is vertex-like if and only if
$g.\mathrm{ab} = \mathrm{single}(v, \alpha)$ for some vertex $v \in V$ and nonzero scalar
$\alpha \in (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$. -/
theorem isVertexLike_iff_exists_ab_eq_single [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ} :
    g.IsVertexLike ↔ ∃ (v : V) (α : ZMod p), α ≠ 0 ∧ g.ab = Finsupp.single v α := by
  rw [isVertexLike_iff]
  constructor
  · rintro ⟨v, m, z, hm, hz, rfl⟩
    have hzab : z.ab = 0 := (mem_center_iff_ab_eq_zero hp hnoUniv).mp hz
    exact ⟨v, (m : ZMod p), hm, by simp [hzab]⟩
  · rintro ⟨v, α, hα, hab⟩
    have hm : (α.val : ZMod p) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
    refine ⟨v, α.val, ((gen p Γ v) ^ α.val)⁻¹ * g, hm, mem_center_of_ab_eq_zero ?_,
      (mul_inv_cancel_left _ _).symm⟩
    simp [hab]

/-- Over an odd prime $p$ and a graph $\Gamma$ in which every vertex admits a distinct
non-neighbor, an element $g \in H_p(\Gamma)$ is vertex-like if and only if $\ell(g) = 1$. -/
theorem isVertexLike_iff_supportLength_eq_one [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) {g : MeklerGroup p Γ} :
    g.IsVertexLike ↔ g.supportLength = 1 := by
  rw [isVertexLike_iff_exists_ab_eq_single hp hnoUniv, supportLength_eq_one_iff]
  constructor
  · rintro ⟨v, α, hα, hab⟩
    classical
    exact ⟨v, (support_def g).trans (by simp [hab, Finsupp.support_single, hα])⟩
  · rintro ⟨v, hsupp⟩
    obtain ⟨hα, hab⟩ := Finsupp.support_eq_singleton.mp ((support_def g).symm.trans hsupp)
    exact ⟨v, g.ab v, hα, hab⟩

/-- Over an odd prime $p$ and a graph $\Gamma$ in which every vertex admits a distinct
non-neighbor, no vertex-like element of $H_p(\Gamma)$ lies in the center $Z(H_p(\Gamma))$. -/
theorem not_mem_center_of_isVertexLike [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    {g : MeklerGroup p Γ} (hg : g.IsVertexLike) :
    g ∉ Subgroup.center (MeklerGroup p Γ) := by
  rw [mem_center_iff_supportLength_eq_zero hp hnoUniv,
    (isVertexLike_iff_supportLength_eq_one hp hnoUniv).mp hg]
  exact one_ne_zero

/-- Over an odd prime $p$ and a graph $\Gamma$ in which every vertex admits a distinct
non-neighbor, the identity element $1 \in H_p(\Gamma)$ is not vertex-like. -/
theorem not_isVertexLike_one [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) :
    ¬ (1 : MeklerGroup p Γ).IsVertexLike := by
  rw [isVertexLike_iff_supportLength_eq_one hp hnoUniv, supportLength_one]
  exact zero_ne_one

end SupportLengthOneCriteria

section AbelianAndNonabelianCentralizers

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

private lemma apply_eq_zero_of_notMem_support_of_not_adj [Fact p.Prime]
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} (hx : x ∈ centralizerAbSubmodule Γ a)
    {u v : V} (hu : u ∈ a.support) (hv : v ∉ a.support) (hnadj : ¬ Γ.Adj u v) : x v = 0 := by
  by_contra hxv
  have hv_T := mem_commonNeighborsSet_of_mem_centralizerAbSubmodule hx
    (Finsupp.mem_support_iff.mpr hxv) hv
  exact hnadj ((mem_commonNeighborsSet_iff.mp hv_T) u (Finset.mem_coe.mpr hu)).symm

private lemma apply_eq_zero_of_notMem_commonNeighborsSet [Fact p.Prime]
    {a : MeklerGroup p Γ} {x : V →₀ ZMod p} (hx : x ∈ centralizerAbSubmodule Γ a)
    {u : V} (hu : u ∉ a.support) (hu_T : u ∉ Γ.commonNeighborsSet (a.support : Set V)) :
    x u = 0 := by
  by_contra hxu
  exact hu_T (mem_commonNeighborsSet_of_mem_centralizerAbSubmodule hx
    (Finsupp.mem_support_iff.mpr hxu) hu)

/-- Over any prime $p$ and a Mekler-nice graph $\Gamma$, if $a \in H_p(\Gamma)$ satisfies
$\ell(a) > 1$, then $\omega_\Gamma(x, y) = 0$ for all $x, y \in W_\Gamma(a)$. -/
theorem nonEdgeCocycle_eq_zero_of_one_lt_supportLength [Fact p.Prime] (hΓ : Γ.IsMeklerNice)
    {a : MeklerGroup p Γ} (hsupp : 1 < a.supportLength) {x y : V →₀ ZMod p}
    (hx : x ∈ centralizerAbSubmodule Γ a) (hy : y ∈ centralizerAbSubmodule Γ a) :
    nonEdgeCocycle Γ x y = 0 := by
  rw [nonEdgeCocycle_eq_zero_iff]
  intro u v huv hnadj
  by_cases hu : u ∈ a.support
  · by_cases hv : v ∈ a.support
    · have hconn :=
        complConnectedIn_of_not_adj (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hnadj
      rw [eq_mul_inv_mul_of_mem_centralizerAbSubmodule_of_complConnectedIn hx hv hconn,
        eq_mul_inv_mul_of_mem_centralizerAbSubmodule_of_complConnectedIn hy hv hconn]
      ring
    · rw [apply_eq_zero_of_notMem_support_of_not_adj hx hu hv hnadj,
        apply_eq_zero_of_notMem_support_of_not_adj hy hu hv hnadj, mul_zero, zero_mul]
  · by_cases hv : v ∈ a.support
    · have hnadj' : ¬ Γ.Adj v u := fun h ↦ hnadj h.symm
      rw [apply_eq_zero_of_notMem_support_of_not_adj hx hv hu hnadj',
        apply_eq_zero_of_notMem_support_of_not_adj hy hv hu hnadj', zero_mul, mul_zero]
    · rcases one_lt_supportLength_iff.mp hsupp with ⟨u₀, v₀, hu₀, hv₀, hu₀v₀⟩
      have hsub := hΓ.subsingleton_commonNeighborsSet
        (Finset.mem_coe.mpr hu₀) (Finset.mem_coe.mpr hv₀) hu₀v₀
      by_cases hu_T : u ∈ Γ.commonNeighborsSet (a.support : Set V)
      · have hv_T : v ∉ Γ.commonNeighborsSet (a.support : Set V) :=
          fun hv_in ↦ huv (hsub hu_T hv_in)
        rw [apply_eq_zero_of_notMem_commonNeighborsSet hx hv hv_T,
          apply_eq_zero_of_notMem_commonNeighborsSet hy hv hv_T, mul_zero, zero_mul]
      · rw [apply_eq_zero_of_notMem_commonNeighborsSet hx hu hu_T,
          apply_eq_zero_of_notMem_commonNeighborsSet hy hu hu_T, zero_mul, mul_zero]

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$, if $a \in H_p(\Gamma)$ satisfies
$\ell(a) > 1$, then its centralizer $C_{H_p(\Gamma)}(a)$ is abelian: $b c = c b$ for all
$b, c \in C_{H_p(\Gamma)}(a)$. -/
theorem commute_of_mem_centralizer_of_one_lt_supportLength [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) {a : MeklerGroup p Γ} (hsupp : 1 < a.supportLength)
    {b c : MeklerGroup p Γ} (hb : b ∈ Subgroup.centralizer {a})
    (hc : c ∈ Subgroup.centralizer {a}) : b * c = c * b := by
  rw [mem_centralizer_singleton_iff hp] at hb hc
  rw [← commute_iff_eq, ← commutatorElement_eq_one_iff_commute, commutatorElement_eq_one_iff hp]
  exact nonEdgeCocycle_eq_zero_of_one_lt_supportLength hΓ hsupp hb hc

/-- **Hodges's non-abelian centralizer characterization**: over an odd prime $p$ and a Mekler-nice
graph $\Gamma$, an element $g \in H_p(\Gamma)$ is vertex-like if and only if
$g \notin Z(H_p(\Gamma))$ and its centralizer $C_{H_p(\Gamma)}(g)$ is non-abelian. -/
theorem isVertexLike_iff_nonabelian_centralizer [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) (g : MeklerGroup p Γ) :
    g.IsVertexLike ↔ g ∉ Subgroup.center (MeklerGroup p Γ) ∧
      ∃ b ∈ Subgroup.centralizer {g}, ∃ c ∈ Subgroup.centralizer {g}, b * c ≠ c * b := by
  constructor
  · intro hg
    have hvg := not_mem_center_of_isVertexLike hp hΓ.exists_ne_not_adj hg
    rcases isVertexLike_iff.mp hg with ⟨v, m, z, hm, hz, rfl⟩
    have hz_ab : z.ab = 0 := (mem_center_iff_ab_eq_zero hp hΓ.exists_ne_not_adj).mp hz
    have hmem : ∀ {w : V}, Γ.Adj v w →
        gen p Γ w ∈ Subgroup.centralizer {(gen p Γ v) ^ m * z} := fun hadj ↦ by
      rw [Subgroup.mem_centralizer_singleton_iff, Commute.symm_iff,
        commute_gen_pow_mul_center_iff hp hm hz_ab]
      intro u hu
      rw [support_gen one_ne_zero, Finset.mem_singleton] at hu
      exact Or.inr (hu ▸ hadj)
    rcases hΓ.exists_two_neighbors v with ⟨w₁, w₂, hw₁₂, hadj₁, hadj₂, hnadj⟩
    refine ⟨hvg, gen p Γ w₁, hmem hadj₁, gen p Γ w₂, hmem hadj₂, ?_⟩
    rw [ne_eq, ← commute_iff_eq, commute_gen_gen_iff hp, not_or]
    exact ⟨hw₁₂, hnadj⟩
  · rintro ⟨hg_nc, b, hb, c, hc, hbc⟩
    rw [isVertexLike_iff_supportLength_eq_one hp hΓ.exists_ne_not_adj]
    have hne0 : g.supportLength ≠ 0 := by
      rwa [ne_eq, ← mem_center_iff_supportLength_eq_zero hp hΓ.exists_ne_not_adj]
    by_contra hne1
    exact hbc (commute_of_mem_centralizer_of_one_lt_supportLength hp hΓ (by omega) hb hc)

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$ in which every vertex has a finite
neighborhood of cardinality at least $n_0 \ge 3$, an element $g \in H_p(\Gamma) \setminus
Z(H_p(\Gamma))$ is vertex-like if and only if
$\dim_{\mathbb{Z}/p\mathbb{Z}} W_\Gamma(g) \ge n_0 + 1$. -/
theorem isVertexLike_iff_le_finrank_centralizerAbSubmodule [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) {n₀ : ℕ} (hn₀ : 3 ≤ n₀)
    (hfin : ∀ v : V, (Γ.neighborSet v).Finite)
    (hdeg_ge : ∀ v : V, n₀ ≤ (Γ.neighborSet v).ncard)
    {g : MeklerGroup p Γ} (hg_nc : g ∉ Subgroup.center (MeklerGroup p Γ)) :
    g.IsVertexLike ↔ n₀ + 1 ≤ Module.finrank (ZMod p) (centralizerAbSubmodule Γ g) := by
  constructor
  · intro hg
    rcases (isVertexLike_iff_exists_ab_eq_single hp hΓ.exists_ne_not_adj).mp hg with
      ⟨v, α, hα, hab⟩
    rw [finrank_centralizerAbSubmodule_vertexLike hα hab (hfin v)]
    have hle := hdeg_ge v
    omega
  · intro hge
    rw [isVertexLike_iff_supportLength_eq_one hp hΓ.exists_ne_not_adj]
    have hne0 : g.supportLength ≠ 0 := by
      rwa [ne_eq, ← mem_center_iff_supportLength_eq_zero hp hΓ.exists_ne_not_adj]
    by_contra hne1
    have hle3 := finrank_centralizerAbSubmodule_le_three_of_one_lt_supportLength (a := g) hΓ
      (by omega)
    omega

end AbelianAndNonabelianCentralizers

section InfiniteDegreeEquivalences

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- Over an odd prime $p$ and a graph $\Gamma$ in which every vertex admits a distinct
non-neighbor, $W_\Gamma(g)$ contains a $(\mathbb{Z}/p\mathbb{Z})$-linearly independent family of
$d$ vectors if and only if there exist $d$ elements $y_0, \dots, y_{d - 1} \in H_p(\Gamma)$
commuting with $g$ whose nontrivial power products $\prod_{i < d} y_i^{c_i}$ ($c \in
\{0, \dots, p - 1\}^d \setminus \{0\}$) never lie in $Z(H_p(\Gamma))$. -/
theorem exists_linearIndependent_centralizerAbSubmodule_iff [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w) (d : ℕ) (g : MeklerGroup p Γ) :
    (∃ f : Fin d → centralizerAbSubmodule Γ g, LinearIndependent (ZMod p) f) ↔
      ∃ y : Fin d → MeklerGroup p Γ, (∀ i : Fin d, Commute (y i) g) ∧
        ∀ c : Fin d → Fin p, c ≠ 0 →
          (List.ofFn fun i : Fin d ↦ y i ^ (c i).val).prod ∉
            Subgroup.center (MeklerGroup p Γ) := by
  constructor
  · rintro ⟨f, hf⟩
    have hf' : ∀ c : Fin d → ZMod p, ∑ i, c i • (f i).1 = 0 → ∀ i, c i = 0 := by
      simpa [Subtype.ext_iff] using (Fintype.linearIndependent_iff (R := ZMod p) (v := f)).mp hf
    choose y hy_cent hy_ab using fun i : Fin d ↦
      (mem_centralizerAbSubmodule_iff_exists_mem_centralizer hp).mp (f i).2
    refine ⟨y, fun i ↦ Subgroup.mem_centralizer_singleton_iff.mp (hy_cent i),
      fun c hc hmem ↦ hc ?_⟩
    rw [mem_center_iff_ab_eq_zero hp hnoUniv, prod_ofFn_pow_ab] at hmem
    simp only [hy_ab] at hmem
    ext i
    exact Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff (c i).val p).mp (hf' (fun j ↦ ((c j).val : ZMod p)) hmem i))
      (c i).isLt
  · rintro ⟨y, hy_comm, hy_ind⟩
    have hy_mem : ∀ i : Fin d, (y i).ab ∈ centralizerAbSubmodule Γ g := fun i ↦ by
      rw [← mem_centralizer_singleton_iff hp, Subgroup.mem_centralizer_singleton_iff]
      exact hy_comm i
    let f : Fin d → centralizerAbSubmodule Γ g := fun i ↦ ⟨(y i).ab, hy_mem i⟩
    refine ⟨f, (Fintype.linearIndependent_iff (R := ZMod p) (v := f)).mpr fun c hc i ↦ ?_⟩
    have hc_coe : ∑ j, c j • (y j).ab = 0 := by
      simpa [f, Subtype.ext_iff] using hc
    by_contra hci
    let c' : Fin d → Fin p := fun j ↦ ⟨(c j).val, (c j).val_lt⟩
    have hc' : c' ≠ 0 := fun h0 ↦
      hci ((ZMod.val_eq_zero (c i)).mp (congrArg Fin.val (congrFun h0 i)))
    refine hy_ind c' hc' ?_
    rw [mem_center_iff_ab_eq_zero hp hnoUniv, prod_ofFn_pow_ab]
    simpa only [c', ZMod.natCast_zmod_val] using hc_coe

/-- For nonzero modulus $p$, decomposing $g = x_v^m z$ around an infinite-degree vertex $v$ with
$(m : \mathbb{Z}/p\mathbb{Z}) \ne 0$ and $z \in Z(H_p(\Gamma))$ is equivalent to decomposing
$g = x_v^m z$ with canonical residue $0 < m < p$. -/
theorem exists_infinite_neighborSet_vertexLike_iff_exists_lt [NeZero p] (g : MeklerGroup p Γ) :
    (∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (Γ.neighborSet v).Infinite ∧ (m : ZMod p) ≠ 0 ∧
          z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z) ↔
      ∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (Γ.neighborSet v).Infinite ∧ 0 < m ∧ m < p ∧
          z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z := by
  constructor
  · rintro ⟨v, m, z, hinf, hm, hz, rfl⟩
    obtain ⟨hpos, hlt⟩ := mod_pos_and_lt_of_natCast_ne_zero hm
    exact ⟨v, m % p, z, hinf, hpos, hlt, hz, by rw [pow_mod_eq]⟩
  · rintro ⟨v, m, z, hinf, hpos, hlt, hz, rfl⟩
    exact ⟨v, m, z, hinf, natCast_ne_zero_of_pos_of_lt hpos hlt, hz, rfl⟩

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$, an element $g \in H_p(\Gamma)$ is of
the form $x_v^m z$ around a vertex $v$ with $N_\Gamma(v)$ infinite, $(m : \mathbb{Z}/p\mathbb{Z})
\ne 0$, and $z \in Z(H_p(\Gamma))$ if and only if $g \notin Z(H_p(\Gamma))$ and $W_\Gamma(g)$ is
not a finitely generated $(\mathbb{Z}/p\mathbb{Z})$-module. -/
theorem exists_infinite_neighborSet_vertexLike_iff_not_finite_centralizer [Fact p.Prime]
    (hp : p ≠ 2) (hΓ : Γ.IsMeklerNice) (g : MeklerGroup p Γ) :
    (∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (Γ.neighborSet v).Infinite ∧ (m : ZMod p) ≠ 0 ∧
          z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z) ↔
      g ∉ Subgroup.center (MeklerGroup p Γ) ∧
        ¬ Module.Finite (ZMod p) (centralizerAbSubmodule Γ g) := by
  constructor
  · rintro ⟨v, m, z, hinf, hm, hz, rfl⟩
    have hz_ab : z.ab = 0 := (mem_center_iff_ab_eq_zero hp hΓ.exists_ne_not_adj).mp hz
    have hab : ((gen p Γ v) ^ m * z).ab = Finsupp.single v (m : ZMod p) := by simp [hz_ab]
    exact ⟨not_mem_center_of_isVertexLike hp hΓ.exists_ne_not_adj
      (isVertexLike_iff.mpr ⟨v, m, z, hm, hz, rfl⟩),
      not_module_finite_centralizerAbSubmodule_of_infinite_neighborSet hm hab hinf⟩
  · rintro ⟨hg_nc, hnot_fin⟩
    have hne0 : g.supportLength ≠ 0 := by
      rwa [ne_eq, ← mem_center_iff_supportLength_eq_zero hp hΓ.exists_ne_not_adj]
    have h1 : g.supportLength = 1 := by
      by_contra hne1
      exact hnot_fin (module_finite_centralizerAbSubmodule_of_one_lt_supportLength hΓ (by omega))
    rcases isVertexLike_iff.mp ((isVertexLike_iff_supportLength_eq_one hp hΓ.exists_ne_not_adj).mpr
      h1) with ⟨v, m, z, hm, hz, rfl⟩
    have hz_ab : z.ab = 0 := (mem_center_iff_ab_eq_zero hp hΓ.exists_ne_not_adj).mp hz
    have hab : ((gen p Γ v) ^ m * z).ab = Finsupp.single v (m : ZMod p) := by simp [hz_ab]
    exact ⟨v, m, z,
      fun hfin ↦ hnot_fin (module_finite_centralizerAbSubmodule_vertexLike hm hab hfin), hm, hz,
      rfl⟩

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$ whose finite vertex neighborhoods have
cardinality at most $n_0$, an element $g \in H_p(\Gamma)$ is an infinite-degree vertex-like element
if and only if $g \notin Z(H_p(\Gamma))$ and it is not the case that $W_\Gamma(g)$ is
finite-dimensional over $\mathbb{Z}/p\mathbb{Z}$ of dimension at most $\max(3, n_0 + 1)$. -/
theorem exists_infinite_neighborSet_vertexLike_iff_not_finrank_le_max [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) {n₀ : ℕ}
    (hdeg : ∀ v : V, (Γ.neighborSet v).Finite → (Γ.neighborSet v).ncard ≤ n₀)
    (g : MeklerGroup p Γ) :
    (∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (Γ.neighborSet v).Infinite ∧ (m : ZMod p) ≠ 0 ∧
          z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z) ↔
      g ∉ Subgroup.center (MeklerGroup p Γ) ∧
        ¬ (Module.Finite (ZMod p) (centralizerAbSubmodule Γ g) ∧
            Module.finrank (ZMod p) (centralizerAbSubmodule Γ g) ≤ max 3 (n₀ + 1)) := by
  rw [exists_infinite_neighborSet_vertexLike_iff_not_finite_centralizer hp hΓ]
  refine and_congr_right fun hg_nc ↦ not_congr ⟨fun hfin ↦ ⟨hfin, ?_⟩, And.left⟩
  exact finrank_centralizerAbSubmodule_le_max hp hΓ hdeg hg_nc fun v hv ↦
    Set.not_infinite.mp fun hinf ↦
      not_module_finite_centralizerAbSubmodule_of_support_eq_singleton hv hinf hfin

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$ whose finite vertex neighborhoods have
cardinality at most $n_0$, an element $g \in H_p(\Gamma)$ is an infinite-degree vertex-like element
if and only if $g \notin Z(H_p(\Gamma))$ and $W_\Gamma(g)$ contains a
$(\mathbb{Z}/p\mathbb{Z})$-linearly independent family indexed by
$\mathrm{Fin}(\max(3, n_0 + 1) + 1)$. -/
theorem exists_infinite_neighborSet_vertexLike_iff_exists_linearIndependent [Fact p.Prime]
    (hp : p ≠ 2) (hΓ : Γ.IsMeklerNice) {n₀ : ℕ}
    (hdeg : ∀ v : V, (Γ.neighborSet v).Finite → (Γ.neighborSet v).ncard ≤ n₀)
    (g : MeklerGroup p Γ) :
    (∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (Γ.neighborSet v).Infinite ∧ (m : ZMod p) ≠ 0 ∧
          z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z) ↔
      g ∉ Subgroup.center (MeklerGroup p Γ) ∧
        ∃ f : Fin (max 3 (n₀ + 1) + 1) → centralizerAbSubmodule Γ g,
          LinearIndependent (ZMod p) f := by
  constructor
  · intro h
    have h1 := (exists_infinite_neighborSet_vertexLike_iff_not_finrank_le_max hp hΓ hdeg g).mp h
    rcases h with ⟨v, m, z, hinf, hm, hz, rfl⟩
    have hz_ab : z.ab = 0 := (mem_center_iff_ab_eq_zero hp hΓ.exists_ne_not_adj).mp hz
    have hab : ((gen p Γ v) ^ m * z).ab = Finsupp.single v (m : ZMod p) := by simp [hz_ab]
    exact ⟨h1.1,
      exists_linearIndependent_centralizerAbSubmodule_of_infinite_neighborSet hm hab hinf _⟩
  · rintro ⟨hg_nc, f, hf⟩
    rw [exists_infinite_neighborSet_vertexLike_iff_not_finrank_le_max hp hΓ hdeg]
    refine ⟨hg_nc, fun ⟨hfin, hle⟩ ↦ ?_⟩
    have hcard := hf.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega

/-- Over an odd prime $p$ and a Mekler-nice graph $\Gamma$ whose finite vertex neighborhoods have
cardinality at most $n_0$, an element $g \in H_p(\Gamma)$ is an infinite-degree vertex-like element
if and only if $g \notin Z(H_p(\Gamma))$ and there exists a family
$y : \mathrm{Fin}(\max(3, n_0 + 1) + 1) \to H_p(\Gamma)$ commuting with $g$ whose nontrivial power
products never lie in $Z(H_p(\Gamma))$. -/
theorem exists_infinite_neighborSet_vertexLike_iff_exists_commute_prod [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) {n₀ : ℕ}
    (hdeg : ∀ v : V, (Γ.neighborSet v).Finite → (Γ.neighborSet v).ncard ≤ n₀)
    (g : MeklerGroup p Γ) :
    (∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
        (Γ.neighborSet v).Infinite ∧ (m : ZMod p) ≠ 0 ∧
          z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z) ↔
      g ∉ Subgroup.center (MeklerGroup p Γ) ∧
        ∃ y : Fin (max 3 (n₀ + 1) + 1) → MeklerGroup p Γ,
          (∀ i : Fin (max 3 (n₀ + 1) + 1), Commute (y i) g) ∧
          ∀ c : Fin (max 3 (n₀ + 1) + 1) → Fin p, c ≠ 0 →
            (List.ofFn fun i : Fin (max 3 (n₀ + 1) + 1) ↦ y i ^ (c i).val).prod ∉
              Subgroup.center (MeklerGroup p Γ) := by
  rw [exists_infinite_neighborSet_vertexLike_iff_exists_linearIndependent hp hΓ hdeg,
    exists_linearIndependent_centralizerAbSubmodule_iff hp hΓ.exists_ne_not_adj]

/-- **Five-way equivalence for infinite-degree vertex-like elements**: over an odd prime $p$ and a
Mekler-nice graph $\Gamma$ whose finite vertex neighborhoods have cardinality at most $n_0$, with
$D = \max(3, n_0 + 1) + 1$, the following five conditions on $g \in H_p(\Gamma)$ are equivalent:
1. $g = x_v^m z$ for some $v \in V$ with $N_\Gamma(v)$ infinite, $(m : \mathbb{Z}/p\mathbb{Z}) \ne
   0$, and $z \in Z(H_p(\Gamma))$;
2. $g \notin Z(H_p(\Gamma))$ and $W_\Gamma(g)$ is not finitely generated over
   $\mathbb{Z}/p\mathbb{Z}$;
3. $g \notin Z(H_p(\Gamma))$ and $W_\Gamma(g)$ is not finite-dimensional of dimension at most
   $\max(3, n_0 + 1)$;
4. $g \notin Z(H_p(\Gamma))$ and $W_\Gamma(g)$ contains $D$ linearly independent vectors over
   $\mathbb{Z}/p\mathbb{Z}$;
5. $g \notin Z(H_p(\Gamma))$ and there exist $D$ elements of $H_p(\Gamma)$ commuting with $g$ whose
   nontrivial power products never lie in $Z(H_p(\Gamma))$. -/
theorem exists_infinite_neighborSet_vertexLike_tfae [Fact p.Prime] (hp : p ≠ 2)
    (hΓ : Γ.IsMeklerNice) {n₀ : ℕ}
    (hdeg : ∀ v : V, (Γ.neighborSet v).Finite → (Γ.neighborSet v).ncard ≤ n₀)
    (g : MeklerGroup p Γ) :
    List.TFAE
      [∃ (v : V) (m : ℕ) (z : MeklerGroup p Γ),
          (Γ.neighborSet v).Infinite ∧ (m : ZMod p) ≠ 0 ∧
            z ∈ Subgroup.center (MeklerGroup p Γ) ∧ g = (gen p Γ v) ^ m * z,
       g ∉ Subgroup.center (MeklerGroup p Γ) ∧
          ¬ Module.Finite (ZMod p) (centralizerAbSubmodule Γ g),
       g ∉ Subgroup.center (MeklerGroup p Γ) ∧
          ¬ (Module.Finite (ZMod p) (centralizerAbSubmodule Γ g) ∧
              Module.finrank (ZMod p) (centralizerAbSubmodule Γ g) ≤ max 3 (n₀ + 1)),
       g ∉ Subgroup.center (MeklerGroup p Γ) ∧
          ∃ f : Fin (max 3 (n₀ + 1) + 1) → centralizerAbSubmodule Γ g,
            LinearIndependent (ZMod p) f,
       g ∉ Subgroup.center (MeklerGroup p Γ) ∧
          ∃ y : Fin (max 3 (n₀ + 1) + 1) → MeklerGroup p Γ,
            (∀ i : Fin (max 3 (n₀ + 1) + 1), Commute (y i) g) ∧
            ∀ c : Fin (max 3 (n₀ + 1) + 1) → Fin p, c ≠ 0 →
              (List.ofFn fun i : Fin (max 3 (n₀ + 1) + 1) ↦ y i ^ (c i).val).prod ∉
                Subgroup.center (MeklerGroup p Γ)] := by
  tfae_have 1 ↔ 2 := exists_infinite_neighborSet_vertexLike_iff_not_finite_centralizer hp hΓ g
  tfae_have 1 ↔ 3 := exists_infinite_neighborSet_vertexLike_iff_not_finrank_le_max hp hΓ hdeg g
  tfae_have 1 ↔ 4 :=
    exists_infinite_neighborSet_vertexLike_iff_exists_linearIndependent hp hΓ hdeg g
  tfae_have 1 ↔ 5 := exists_infinite_neighborSet_vertexLike_iff_exists_commute_prod hp hΓ hdeg g
  tfae_finish

end InfiniteDegreeEquivalences

section GraphRecovery

variable {V : Type*} {p : ℕ} {Γ : SimpleGraph V}

/-- **Group-theoretic recovery of vertex equality**: over an odd prime $p$ and a graph $\Gamma$ in
which every vertex admits a distinct non-neighbor, two vertex-like elements $g_1 = x_u^{m_1} z_1$
and $g_2 = x_v^{m_2} z_2$ ($(m_1 : \mathbb{Z}/p\mathbb{Z}) \ne 0$,
$(m_2 : \mathbb{Z}/p\mathbb{Z}) \ne 0$, $z_1, z_2 \in Z(H_p(\Gamma))$) represent the same vertex
$u = v$ if and only if $g_1^k g_2^{-1} \in Z(H_p(\Gamma))$ for some $k \in \mathbb{N}$ with
$(k : \mathbb{Z}/p\mathbb{Z}) \ne 0$. -/
theorem vertexLike_same_vertex_iff [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    {u v : V} {m₁ m₂ : ℕ} (hm₁ : (m₁ : ZMod p) ≠ 0) (hm₂ : (m₂ : ZMod p) ≠ 0)
    {z₁ z₂ : MeklerGroup p Γ} (hz₁ : z₁ ∈ Subgroup.center (MeklerGroup p Γ))
    (hz₂ : z₂ ∈ Subgroup.center (MeklerGroup p Γ)) :
    u = v ↔ ∃ k : ℕ, (k : ZMod p) ≠ 0 ∧
      ((gen p Γ u) ^ m₁ * z₁) ^ k * ((gen p Γ v) ^ m₂ * z₂)⁻¹ ∈
        Subgroup.center (MeklerGroup p Γ) := by
  have hz₁_ab : z₁.ab = 0 := ab_eq_zero_of_mem_center hp hnoUniv hz₁
  have hz₂_ab : z₂.ab = 0 := ab_eq_zero_of_mem_center hp hnoUniv hz₂
  constructor
  · rintro rfl
    let κ : ZMod p := (m₂ : ZMod p) * (m₁ : ZMod p)⁻¹
    have hκ : (κ.val : ZMod p) ≠ 0 := by
      rw [ZMod.natCast_zmod_val]
      exact mul_ne_zero hm₂ (inv_ne_zero hm₁)
    refine ⟨κ.val, hκ, mem_center_of_ab_eq_zero ?_⟩
    simp [hz₁_ab, hz₂_ab, Finsupp.smul_single, smul_eq_mul, κ, inv_mul_cancel_right₀ hm₁]
  · rintro ⟨k, hk, hmem⟩
    have heval := congrArg (fun f ↦ f u) (ab_eq_zero_of_mem_center hp hnoUniv hmem)
    simp only [mul_ab, inv_ab, npow_ab, gen_pow, hz₁_ab, hz₂_ab, add_zero, Finsupp.add_apply,
      Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at heval
    by_contra huv
    classical
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv, neg_zero, add_zero] at heval
    exact mul_ne_zero hk hm₁ heval

/-- Bounded-exponent form of `SimpleGraph.MeklerGroup.vertexLike_same_vertex_iff`: over an odd
prime $p$ and a graph $\Gamma$ in which every vertex admits a distinct non-neighbor, two
vertex-like elements $g_1 = x_u^{m_1} z_1$ and $g_2 = x_v^{m_2} z_2$ represent the same vertex
$u = v$ if and only if $g_1^k g_2^{-1} \in Z(H_p(\Gamma))$ for some canonical residue
$0 < k < p$. -/
theorem vertexLike_same_vertex_iff_exists_lt [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    {u v : V} {m₁ m₂ : ℕ} (hm₁ : (m₁ : ZMod p) ≠ 0) (hm₂ : (m₂ : ZMod p) ≠ 0)
    {z₁ z₂ : MeklerGroup p Γ} (hz₁ : z₁ ∈ Subgroup.center (MeklerGroup p Γ))
    (hz₂ : z₂ ∈ Subgroup.center (MeklerGroup p Γ)) :
    u = v ↔ ∃ k : ℕ, 0 < k ∧ k < p ∧
      ((gen p Γ u) ^ m₁ * z₁) ^ k * ((gen p Γ v) ^ m₂ * z₂)⁻¹ ∈
        Subgroup.center (MeklerGroup p Γ) := by
  rw [vertexLike_same_vertex_iff hp hnoUniv hm₁ hm₂ hz₁ hz₂]
  constructor
  · rintro ⟨k, hk, hmem⟩
    obtain ⟨hpos, hlt⟩ := mod_pos_and_lt_of_natCast_ne_zero hk
    exact ⟨k % p, hpos, hlt, by rwa [pow_mod_eq]⟩
  · rintro ⟨k, hpos, hlt, hmem⟩
    exact ⟨k, natCast_ne_zero_of_pos_of_lt hpos hlt, hmem⟩

/-- **Group-theoretic recovery of graph adjacency**: over an odd prime $p$ and a graph $\Gamma$ in
which every vertex admits a distinct non-neighbor, two vertex-like elements $g_1 = x_u^{m_1} z_1$
and $g_2 = x_v^{m_2} z_2$ ($(m_1 : \mathbb{Z}/p\mathbb{Z}) \ne 0$,
$(m_2 : \mathbb{Z}/p\mathbb{Z}) \ne 0$, $z_1, z_2 \in Z(H_p(\Gamma))$) satisfy
$\Gamma.\mathrm{Adj}\,u\,v$ if and only if $g_1$ and $g_2$ commute and $g_1^k g_2^{-1} \notin
Z(H_p(\Gamma))$ for every $k \in \mathbb{N}$ with $(k : \mathbb{Z}/p\mathbb{Z}) \ne 0$. -/
theorem vertexLike_adj_iff [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    {u v : V} {m₁ m₂ : ℕ} (hm₁ : (m₁ : ZMod p) ≠ 0) (hm₂ : (m₂ : ZMod p) ≠ 0)
    {z₁ z₂ : MeklerGroup p Γ} (hz₁ : z₁ ∈ Subgroup.center (MeklerGroup p Γ))
    (hz₂ : z₂ ∈ Subgroup.center (MeklerGroup p Γ)) :
    Γ.Adj u v ↔ Commute ((gen p Γ u) ^ m₁ * z₁) ((gen p Γ v) ^ m₂ * z₂) ∧
      ∀ k : ℕ, (k : ZMod p) ≠ 0 →
        ((gen p Γ u) ^ m₁ * z₁) ^ k * ((gen p Γ v) ^ m₂ * z₂)⁻¹ ∉
          Subgroup.center (MeklerGroup p Γ) := by
  have hz₁_ab : z₁.ab = 0 := ab_eq_zero_of_mem_center hp hnoUniv hz₁
  have hz₂_ab : z₂.ab = 0 := ab_eq_zero_of_mem_center hp hnoUniv hz₂
  have hsame := vertexLike_same_vertex_iff (u := u) (v := v) hp hnoUniv hm₁ hm₂ hz₁ hz₂
  have hsupp : ((gen p Γ v) ^ m₂ * z₂).support = {v} :=
    (support_mul_of_ab_eq_zero_right ((gen p Γ v) ^ m₂) hz₂_ab).trans (support_gen_pow hm₂)
  rw [commute_gen_pow_mul_center_iff hp hm₁ hz₁_ab, hsupp]
  simp only [Finset.mem_singleton, forall_eq, eq_comm (a := v)]
  exact ⟨fun hadj ↦ ⟨Or.inr hadj, fun k hk hmem ↦ Γ.ne_of_adj hadj (hsame.mpr ⟨k, hk, hmem⟩)⟩,
    fun ⟨huv, hnot⟩ ↦ huv.resolve_left fun h ↦ by
      obtain ⟨k, hk, hmem⟩ := hsame.mp h
      exact hnot k hk hmem⟩

/-- Bounded-exponent form of `SimpleGraph.MeklerGroup.vertexLike_adj_iff`: over an odd prime $p$
and a graph $\Gamma$ in which every vertex admits a distinct non-neighbor, two vertex-like elements
$g_1 = x_u^{m_1} z_1$ and $g_2 = x_v^{m_2} z_2$ satisfy $\Gamma.\mathrm{Adj}\,u\,v$ if and only if
$g_1$ and $g_2$ commute and $g_1^k g_2^{-1} \notin Z(H_p(\Gamma))$ for every canonical residue
$0 < k < p$. -/
theorem vertexLike_adj_iff_forall_lt [Fact p.Prime] (hp : p ≠ 2)
    (hnoUniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ Γ.Adj u w)
    {u v : V} {m₁ m₂ : ℕ} (hm₁ : (m₁ : ZMod p) ≠ 0) (hm₂ : (m₂ : ZMod p) ≠ 0)
    {z₁ z₂ : MeklerGroup p Γ} (hz₁ : z₁ ∈ Subgroup.center (MeklerGroup p Γ))
    (hz₂ : z₂ ∈ Subgroup.center (MeklerGroup p Γ)) :
    Γ.Adj u v ↔ Commute ((gen p Γ u) ^ m₁ * z₁) ((gen p Γ v) ^ m₂ * z₂) ∧
      ∀ k : ℕ, 0 < k → k < p →
        ((gen p Γ u) ^ m₁ * z₁) ^ k * ((gen p Γ v) ^ m₂ * z₂)⁻¹ ∉
          Subgroup.center (MeklerGroup p Γ) := by
  rw [vertexLike_adj_iff hp hnoUniv hm₁ hm₂ hz₁ hz₂]
  refine and_congr_right' ⟨fun hall k hpos hlt ↦ hall k (natCast_ne_zero_of_pos_of_lt hpos hlt),
    fun hall k hk ↦ ?_⟩
  obtain ⟨hpos, hlt⟩ := mod_pos_and_lt_of_natCast_ne_zero hk
  rw [← pow_mod_eq]
  exact hall (k % p) hpos hlt

end GraphRecovery

section Witnesses

/-- Concrete Hodges centralizer witness in $H_3(C_5)$: the vertex generator $x_0$ over the
Mekler-nice $5$-cycle graph is non-central and has a non-abelian centralizer. -/
theorem cycleGraph_five_gen_nonabelian_centralizer :
    gen 3 (SimpleGraph.cycleGraph 5) 0 ∉
      Subgroup.center (MeklerGroup 3 (SimpleGraph.cycleGraph 5)) ∧
    ∃ b ∈ Subgroup.centralizer {gen 3 (SimpleGraph.cycleGraph 5) 0},
      ∃ c ∈ Subgroup.centralizer {gen 3 (SimpleGraph.cycleGraph 5) 0}, b * c ≠ c * b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (isVertexLike_iff_nonabelian_centralizer (by decide : (3 : ℕ) ≠ 2)
    cycleGraph_five_isMeklerNice (gen 3 (SimpleGraph.cycleGraph 5) 0)).mp (gen_isVertexLike 0)

/-- Concrete support-length-$2$ centralizer witness in $H_3(C_5)$: the product $x_0 x_2$ over the
Mekler-nice $5$-cycle graph has support length $> 1$ and an abelian centralizer. -/
theorem cycleGraph_five_abelian_centralizer_mul_gen :
    1 < (gen 3 (SimpleGraph.cycleGraph 5) 0 *
      gen 3 (SimpleGraph.cycleGraph 5) 2).supportLength ∧
    ∀ b ∈ Subgroup.centralizer
        {gen 3 (SimpleGraph.cycleGraph 5) 0 * gen 3 (SimpleGraph.cycleGraph 5) 2},
      ∀ c ∈ Subgroup.centralizer
        {gen 3 (SimpleGraph.cycleGraph 5) 0 * gen 3 (SimpleGraph.cycleGraph 5) 2},
        b * c = c * b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := gen 3 (SimpleGraph.cycleGraph 5) 0 * gen 3 (SimpleGraph.cycleGraph 5) 2
  have hlen : 1 < a.supportLength :=
    one_lt_supportLength_iff.mpr
      ⟨0, 2, mem_support_iff.mpr (by simp [a]), mem_support_iff.mpr (by simp [a]), by decide⟩
  exact ⟨hlen, fun b hb c hc ↦
    commute_of_mem_centralizer_of_one_lt_supportLength (by decide : (3 : ℕ) ≠ 2)
      cycleGraph_five_isMeklerNice hlen hb hc⟩

/-- Concrete positive graph-recovery witness in $H_3(C_5)$: the generators $x_0$ and $x_1$ for the
adjacent vertices $0 \sim_{C_5} 1$ commute and satisfy $x_0^k x_1^{-1} \notin Z(H_3(C_5))$ for
every $k \in \mathbb{N}$ with $(k : \mathbb{Z}/3\mathbb{Z}) \ne 0$. -/
theorem cycleGraph_five_vertexLike_adj_zero_one :
    Commute (gen 3 (SimpleGraph.cycleGraph 5) 0) (gen 3 (SimpleGraph.cycleGraph 5) 1) ∧
    ∀ k : ℕ, (k : ZMod 3) ≠ 0 →
      (gen 3 (SimpleGraph.cycleGraph 5) 0) ^ k * (gen 3 (SimpleGraph.cycleGraph 5) 1)⁻¹ ∉
        Subgroup.center (MeklerGroup 3 (SimpleGraph.cycleGraph 5)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (1 : ZMod 3) ≠ 0 := one_ne_zero
  have hone : (1 : MeklerGroup 3 (SimpleGraph.cycleGraph 5)) ∈
      Subgroup.center (MeklerGroup 3 (SimpleGraph.cycleGraph 5)) := Subgroup.one_mem _
  have hadj : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
  simpa only [pow_one, mul_one] using
    (vertexLike_adj_iff (by decide : (3 : ℕ) ≠ 2) cycleGraph_five_isMeklerNice.exists_ne_not_adj
      h1 h1 hone hone).mp hadj

/-- Concrete negative graph-recovery witness in $H_3(C_5)$: for the non-adjacent vertices
$0 \not\sim_{C_5} 2$, the group-theoretic adjacency criterion between $x_0$ and $x_2$ fails. -/
theorem cycleGraph_five_vertexLike_not_adj_zero_two :
    ¬ (Commute (gen 3 (SimpleGraph.cycleGraph 5) 0) (gen 3 (SimpleGraph.cycleGraph 5) 2) ∧
      ∀ k : ℕ, (k : ZMod 3) ≠ 0 →
        (gen 3 (SimpleGraph.cycleGraph 5) 0) ^ k * (gen 3 (SimpleGraph.cycleGraph 5) 2)⁻¹ ∉
          Subgroup.center (MeklerGroup 3 (SimpleGraph.cycleGraph 5))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (1 : ZMod 3) ≠ 0 := one_ne_zero
  have hone : (1 : MeklerGroup 3 (SimpleGraph.cycleGraph 5)) ∈
      Subgroup.center (MeklerGroup 3 (SimpleGraph.cycleGraph 5)) := Subgroup.one_mem _
  have hnadj : ¬ (SimpleGraph.cycleGraph 5).Adj 0 2 := by decide
  simpa only [pow_one, mul_one] using
    (vertexLike_adj_iff (by decide : (3 : ℕ) ≠ 2) cycleGraph_five_isMeklerNice.exists_ne_not_adj
      h1 h1 hone hone (u := 0) (v := 2)).not.mp hnadj

end Witnesses

end SimpleGraph.MeklerGroup
