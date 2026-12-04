module

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Transfer

import PaperLib.GroupTheory.Finite.Hall.Basic
import PaperLib.GroupTheory.Finite.Hall.Solvable
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Frattini Argument, Nilpotency, Sylow Non-Simplicity, Burnside Transfer, and Hall Theory

A unified development of five classical pillars of finite group theory built on Mathlib and
`PaperLib.GroupTheory.Finite.Hall` under standard Lean axioms:

1. **The Frattini Argument**: for a finite group $G$, normal subgroup $N \trianglelefteq G$, prime
   $p$, and $P \in \mathrm{Syl}_p(N)$ (or $P \in \mathrm{Syl}_p(G)$ with $P \le N$), both the join
   characterization $N \vee N_G(P) = G$ and the elementwise factorization $G = N \cdot N_G(P)$.
2. **Self-Normalizing Sylow Overgroups**: if $N_G(P) \le H \le G$ for $P \in \mathrm{Syl}_p(G)$,
   then $N_G(H) = H$ via the Frattini argument applied to $H \trianglelefteq N_G(H)$; in
   particular, $N_G(N_G(P)) = N_G(P)$.
3. **Five-Fold Equivalence for Finite Nilpotent Groups**: `List.TFAE` linking nilpotency of $G$,
   normality of all Sylow subgroups, internal direct-product decomposition into Sylow subgroups,
   containment $[G, G] \le \Phi(G)$ of the commutator subgroup in the Frattini subgroup, and
   subnormality of every subgroup of $G$, together with standalone biconditionals.
4. **Sylow Non-Simplicity Criteria**: no finite group of order $p q$, $p^2 q$, or $p q r$ (for any
   primes $p, q, r$) is simple.
5. **Burnside's Abelian-Sylow Transfer Theorem**: if $N_G(P) \le C_G(P)$ (equivalently
   $P \le Z(N_G(P))$), the Sylow transfer homomorphism $G \to P$ is surjective and its kernel is a
   normal $p$-complement, yielding the smallest-prime cyclic Sylow normal $p$-complement corollary.
6. **Philip Hall's Solvable Theorems**: existence, conjugacy, dominance, and complementation of Hall
   $\pi$-subgroups in finite solvable groups for arbitrary prime sets $\pi \subseteq \mathbb{N}$.
7. **Concrete Non-Vacuity Witnesses**: explicit witnesses on $\mathrm{Sym}(3)$,
   $\mathbb{Z}/6\mathbb{Z}$, $A_4$, $\mathrm{Sym}(4)$, and
   $\mathrm{Sym}(3) \times \mathbb{Z}/5\mathbb{Z}$.

## Main results

- `PaperLib.GroupTheory.SylowSmithArtin.frattiniArgument_sup_eq_top`
- `PaperLib.GroupTheory.SylowSmithArtin.frattiniArgument_normalizer_mul`
- `PaperLib.GroupTheory.SylowSmithArtin.frattiniArgument_sup_eq_top_of_le`
- `PaperLib.GroupTheory.SylowSmithArtin.frattiniArgument_normalizer_mul_of_le`
- `PaperLib.GroupTheory.SylowSmithArtin.normalizer_eq_self_of_sylow_normalizer_le`
- `PaperLib.GroupTheory.SylowSmithArtin.sylow_normalizer_self_normalizing`
- `PaperLib.GroupTheory.SylowSmithArtin.nilpotent_tfae_normalSylow_frattini`
- `PaperLib.GroupTheory.SylowSmithArtin.isNilpotent_iff_commutator_le_frattini`
- `PaperLib.GroupTheory.SylowSmithArtin.isNilpotent_iff_forall_isSubnormal`
- `PaperLib.GroupTheory.SylowSmithArtin.isSimple_card_pq_p2q_false`
- `PaperLib.GroupTheory.SylowSmithArtin.isSimple_card_pq_false`
- `PaperLib.GroupTheory.SylowSmithArtin.isSimple_card_p2q_false`
- `PaperLib.GroupTheory.SylowSmithArtin.isSimple_card_pqr_of_lt`
- `PaperLib.GroupTheory.SylowSmithArtin.isSimple_card_pqr_false`
- `PaperLib.GroupTheory.SylowSmithArtin.burnside_normal_pComplement_of_normalizer_le_centralizer`
- `PaperLib.GroupTheory.SylowSmithArtin.burnside_normal_pComplement_of_min_prime_cyclic`
- `PaperLib.GroupTheory.SylowSmithArtin.hall_exists_conjugate_piSubgroup_of_solvable`

## References

- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing (2007), ISBN 978-0-8218-4342-0.
- D. J. S. Robinson, *A Course in the Theory of Groups*, GTM 80, Springer (1982),
  DOI 10.1007/978-1-4684-0128-8.
- K. Doerk and T. O. Hawkes, *Finite Soluble Groups*, de Gruyter (1992),
  DOI 10.1515/9783110870138.
-/

public section

open scoped Pointwise

namespace PaperLib.GroupTheory.SylowSmithArtin

/-! ### 1. The Frattini Argument and Self-Normalizing Sylow Overgroups -/

/-- **Frattini Argument (Join Form)**: if $N \trianglelefteq G$ is a normal subgroup of a finite
group $G$ and $P \in \mathrm{Syl}_p(N)$ is a Sylow $p$-subgroup of $N$, then
$N \vee N_G(P) = G$. -/
theorem frattiniArgument_sup_eq_top
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    N ⊔ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) = ⊤ := by
  rw [sup_comm]
  exact Sylow.normalizer_sup_eq_top P

/-- **Frattini Argument (Factorization Form)**: if $N \trianglelefteq G$ is a normal subgroup of a
finite group $G$ and $P \in \mathrm{Syl}_p(N)$, then $G = N \cdot N_G(P)$, i.e., every $g \in G$
factors as $g = n k$ with $n \in N$ and $k \in N_G(P)$. -/
theorem frattiniArgument_normalizer_mul
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    ∀ g : G, ∃ n ∈ N,
      ∃ k ∈ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G), g = n * k := by
  intro g
  have hsup :
      (N ⊔ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) : Subgroup G) = ⊤ :=
    frattiniArgument_sup_eq_top N P
  have hg :
      g ∈ (↑(Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) ⊔ N) : Set G) := by
    rw [sup_comm, hsup]
    trivial
  rw [Subgroup.mul_normal] at hg
  rcases Set.mem_mul.mp hg with ⟨k, hk, n, hn, rfl⟩
  refine ⟨k * n * k⁻¹, ‹N.Normal›.conj_mem n hn k, k, hk, ?_⟩
  group

/-- **Frattini Argument for Ambient Sylow Subgroups (Join Form)**: if $N \trianglelefteq G$ and
$P \in \mathrm{Syl}_p(G)$ satisfies $P \le N$, then $N \vee N_G(P) = G$. -/
theorem frattiniArgument_sup_eq_top_of_le
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hPN : (P : Subgroup G) ≤ N) :
    N ⊔ Subgroup.normalizer (P : Set G) = ⊤ := by
  rw [sup_comm]
  exact Sylow.normalizer_sup_eq_top' P hPN

/-- **Frattini Argument for Ambient Sylow Subgroups (Factorization Form)**: if $N \trianglelefteq G$
and $P \in \mathrm{Syl}_p(G)$ satisfies $P \le N$, then every $g \in G$ factors as $g = n k$ with
$n \in N$ and $k \in N_G(P)$. -/
theorem frattiniArgument_normalizer_mul_of_le
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hPN : (P : Subgroup G) ≤ N) :
    ∀ g : G, ∃ n ∈ N, ∃ k ∈ Subgroup.normalizer (P : Set G), g = n * k := by
  intro g
  have hsup : (N ⊔ Subgroup.normalizer (P : Set G) : Subgroup G) = ⊤ :=
    frattiniArgument_sup_eq_top_of_le N P hPN
  have hg : g ∈ (↑(Subgroup.normalizer (P : Set G) ⊔ N) : Set G) := by
    rw [sup_comm, hsup]
    trivial
  rw [Subgroup.mul_normal] at hg
  rcases Set.mem_mul.mp hg with ⟨k, hk, n, hn, rfl⟩
  refine ⟨k * n * k⁻¹, ‹N.Normal›.conj_mem n hn k, k, hk, ?_⟩
  group

/-- **Self-Normalizing Property of Sylow Overgroups**: if $P \in \mathrm{Syl}_p(G)$ and
$N_G(P) \le H \le G$, then $N_G(H) = H$. -/
theorem normalizer_eq_self_of_sylow_normalizer_le
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) {H : Subgroup G} (hNH : Subgroup.normalizer (P : Set G) ≤ H) :
    Subgroup.normalizer (H : Set G) = H := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  intro g hg
  let M := Subgroup.normalizer (H : Set G)
  have hHM : H ≤ M := Subgroup.le_normalizer
  have hPM : (P : Subgroup G) ≤ M := Subgroup.le_normalizer.trans (hNH.trans hHM)
  let H_M : Subgroup M := H.subgroupOf M
  have : H_M.Normal := inferInstance
  let P_M : Sylow p M := P.subtype hPM
  have hPM_le : (P_M : Subgroup M) ≤ H_M := by
    intro x hx
    exact (Subgroup.le_normalizer.trans hNH) hx
  obtain ⟨n, hn, k, hk, hgk⟩ :=
    frattiniArgument_normalizer_mul_of_le H_M P_M hPM_le ⟨g, hg⟩
  have hk_norm : (k : G) ∈ Subgroup.normalizer (P : Set G) := by
    have hk_fwd : ∀ x ∈ (P : Subgroup G), (k : G) * x * (k : G)⁻¹ ∈ (P : Subgroup G) := by
      intro x hx
      exact (Subgroup.mem_normalizer_iff.mp hk ⟨x, hPM hx⟩).mp hx
    have hk_bwd : ∀ x ∈ (P : Subgroup G), (k : G)⁻¹ * x * (k : G) ∈ (P : Subgroup G) := by
      intro x hx
      have hkinv : k⁻¹ * ⟨x, hPM hx⟩ * k ∈ (P_M : Subgroup M) := by
        simpa only [inv_inv] using
          (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hk) ⟨x, hPM hx⟩).mp hx
      exact hkinv
    change (k : G) ∈ Subgroup.normalizer (P : Subgroup G)
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨hk_fwd x, fun hx ↦ ?_⟩
    have hmem := hk_bwd _ hx
    have heq : (k : G)⁻¹ * ((k : G) * x * (k : G)⁻¹) * (k : G) = x := by group
    rwa [heq] at hmem
  have hg_eq : g = (n : G) * (k : G) := Subtype.ext_iff.mp hgk
  rw [hg_eq]
  exact H.mul_mem hn (hNH hk_norm)

/-- **Self-Normalizing Property of Sylow Normalizers**: for any finite group $G$ and
$P \in \mathrm{Syl}_p(G)$, $N_G(N_G(P)) = N_G(P)$. -/
theorem sylow_normalizer_self_normalizing
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Subgroup.normalizer (Subgroup.normalizer (P : Set G) : Set G) =
      Subgroup.normalizer (P : Set G) :=
  normalizer_eq_self_of_sylow_normalizer_le P le_rfl

/-! ### 2. Five-Fold Characterization of Finite Nilpotent Groups -/

private lemma commutator_le_of_normal_prime_index
    {G : Type*} [Group G] {K : Subgroup G} [K.Normal] (hK : K.index.Prime) :
    commutator G ≤ K := by
  have hcard : Nat.card (G ⧸ K) = K.index := K.index_eq_card.symm
  have : Fact K.index.Prime := ⟨hK⟩
  have hcyc : IsCyclic (G ⧸ K) := isCyclic_of_prime_card hcard
  have hcomm : IsMulCommutative (G ⧸ K) := inferInstance
  rw [commutator, Subgroup.commutator_le]
  intro g₁ _ g₂ _
  rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_commute]
  exact hcomm.1.comm _ _

private lemma commutator_le_frattini_of_isNilpotent
    {G : Type*} [Group G] [Finite G] (hNil : Group.IsNilpotent G) :
    commutator G ≤ frattini G := by
  rw [frattini, Order.radical, le_iInf₂_iff]
  intro K hK
  have h13 : Group.IsNilpotent G ↔ ∀ M : Subgroup G, IsCoatom M → M.Normal :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3
  have : K.Normal := h13.mp hNil K hK
  have hK_prime : K.index.Prime := (Subgroup.isCoatom_iff_index_prime K).mp hK
  exact commutator_le_of_normal_prime_index hK_prime

private lemma isNilpotent_of_commutator_le_frattini
    {G : Type*} [Group G] [Finite G] (h : commutator G ≤ frattini G) :
    Group.IsNilpotent G := by
  have h13 : Group.IsNilpotent G ↔ ∀ M : Subgroup G, IsCoatom M → M.Normal :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3
  refine h13.mpr fun K hK ↦ ?_
  exact Subgroup.Normal.of_commutator_le G (h.trans (frattini_le_coatom hK))

private lemma forall_isSubnormal_of_isNilpotent
    {G : Type*} [Group G] [Finite G] (hNil : Group.IsNilpotent G) :
    ∀ H : Subgroup G, H.IsSubnormal := by
  have hnc : NormalizerCondition G := Group.normalizerCondition_of_isNilpotent
  suffices h : ∀ n : ℕ, ∀ H : Subgroup G, H.index = n → H.IsSubnormal from
    fun H ↦ h H.index H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hidx
    by_cases htop : H = ⊤
    · subst htop
      exact Subgroup.IsSubnormal.top
    · have hH_lt_top : H < ⊤ := lt_top_iff_ne_top.mpr htop
      have hH_lt_norm : H < Subgroup.normalizer (H : Set G) := hnc H hH_lt_top
      let K := Subgroup.normalizer (H : Set G)
      have hmul : H.relIndex K * K.index = H.index :=
        Subgroup.relIndex_mul_index Subgroup.le_normalizer
      have hH_pos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      have hrel_ne1 : H.relIndex K ≠ 1 := by
        intro h1
        rw [Subgroup.relIndex_eq_one] at h1
        exact hH_lt_norm.not_ge h1
      have hrel_gt : 1 < H.relIndex K := by
        have hrel_pos : 0 < H.relIndex K := by
          rcases eq_or_ne (H.relIndex K) 0 with h0 | hne
          · rw [h0, zero_mul] at hmul
            omega
          · omega
        omega
      have hK_pos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
      have hlt_idx : K.index < n := by
        rw [← hidx, ← hmul]
        exact lt_mul_of_one_lt_left hK_pos hrel_gt
      have hK_sub : K.IsSubnormal := ih K.index hlt_idx K rfl
      exact Subgroup.IsSubnormal.iff_eq_top_or_exists.mpr
        (Or.inr ⟨K, hH_lt_norm, hK_sub, inferInstance⟩)

private lemma isNilpotent_of_forall_isSubnormal
    {G : Type*} [Group G] [Finite G] (hsub : ∀ H : Subgroup G, H.IsSubnormal) :
    Group.IsNilpotent G := by
  have h13 : Group.IsNilpotent G ↔ ∀ M : Subgroup G, IsCoatom M → M.Normal :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3
  refine h13.mpr fun K hK ↦ ?_
  rcases Subgroup.IsSubnormal.iff_eq_top_or_exists.mp (hsub K) with htop | ⟨M, hKM, _, hnorm⟩
  · exact absurd htop hK.ne_top
  · have hM : M = ⊤ := hK.2 M hKM
    subst hM
    exact ⟨fun n hn g ↦ hnorm.conj_mem ⟨n, Subgroup.mem_top n⟩ hn ⟨g, Subgroup.mem_top g⟩⟩

/-- **Five-Fold Equivalence for Finite Nilpotent Groups**: for a finite group $G$, the following
five conditions are equivalent:
1. $G$ is nilpotent;
2. every Sylow subgroup of $G$ is normal;
3. $G$ is isomorphic to the direct product of its Sylow subgroups;
4. the commutator subgroup $[G, G]$ is contained in the Frattini subgroup $\Phi(G)$;
5. every subgroup of $G$ is subnormal. -/
theorem nilpotent_tfae_normalSylow_frattini
    (G : Type*) [Group G] [Finite G] :
    List.TFAE
      [Group.IsNilpotent G,
       ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal,
       Nonempty
         ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (P : Subgroup G)) ≃* G),
       commutator G ≤ frattini G,
       ∀ H : Subgroup G, H.IsSubnormal] := by
  have hbase := Group.isNilpotent_of_finite_tfae (G := G)
  tfae_have 1 ↔ 2 := hbase.out 1 4
  tfae_have 2 ↔ 3 := hbase.out 4 5
  tfae_have 1 → 4 := commutator_le_frattini_of_isNilpotent
  tfae_have 4 → 1 := isNilpotent_of_commutator_le_frattini
  tfae_have 1 → 5 := forall_isSubnormal_of_isNilpotent
  tfae_have 5 → 1 := isNilpotent_of_forall_isSubnormal
  tfae_finish

/-- A finite group $G$ is nilpotent if and only if all of its Sylow subgroups are normal. -/
theorem isNilpotent_iff_forall_normal_sylow (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal :=
  (nilpotent_tfae_normalSylow_frattini G).out 1 2

/-- A finite group $G$ is nilpotent if and only if it is isomorphic to the direct product of its
Sylow subgroups. -/
theorem isNilpotent_iff_nonempty_sylow_mulEquiv (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔
      Nonempty
        ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (P : Subgroup G)) ≃* G) :=
  (nilpotent_tfae_normalSylow_frattini G).out 1 3

/-- A finite group $G$ is nilpotent if and only if $[G, G] \le \Phi(G)$. -/
theorem isNilpotent_iff_commutator_le_frattini (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔ commutator G ≤ frattini G :=
  (nilpotent_tfae_normalSylow_frattini G).out 1 4

/-- A finite group $G$ is nilpotent if and only if every subgroup of $G$ is subnormal. -/
theorem isNilpotent_iff_forall_isSubnormal (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ H : Subgroup G, H.IsSubnormal :=
  (nilpotent_tfae_normalSylow_frattini G).out 1 5

/-- In a finite group $G$, $[G, G] \le \Phi(G)$ if and only if every subgroup of $G$ is
subnormal. -/
theorem commutator_le_frattini_iff_forall_isSubnormal (G : Type*) [Group G] [Finite G] :
    commutator G ≤ frattini G ↔ ∀ H : Subgroup G, H.IsSubnormal :=
  (nilpotent_tfae_normalSylow_frattini G).out 4 5

/-- In a finite group $G$, all Sylow subgroups are normal if and only if $[G, G] \le \Phi(G)$. -/
theorem forall_normal_sylow_iff_commutator_le_frattini (G : Type*) [Group G] [Finite G] :
    (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) ↔
      commutator G ≤ frattini G :=
  (nilpotent_tfae_normalSylow_frattini G).out 2 4

/-! ### 3. Sylow Non-Simplicity for Orders $p q$, $p^2 q$, and $p q r$ -/

private lemma card_sylow_ne_one_of_isSimpleGroup
    {G : Type*} [Group G] [Finite G] (hsimple : IsSimpleGroup G)
    {p : ℕ} [hp : Fact p.Prime] (hdvd : p ∣ Nat.card G)
    (hlt : p ^ (Nat.card G).factorization p < Nat.card G) :
    Nat.card (Sylow p G) ≠ 1 := by
  intro h1
  have hsub : Subsingleton (Sylow p G) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have hP_norm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := Sylow.card_eq_multiplicity P
  rcases hsimple.eq_bot_or_eq_top_of_normal (P : Subgroup G) with hbot | htop
  · have hcard1 : Nat.card P = 1 := by rw [hbot]; simp
    have hfac_pos : 0 < (Nat.card G).factorization p :=
      hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
    have hpow_gt : 1 < p ^ (Nat.card G).factorization p :=
      one_lt_pow₀ hp.out.one_lt hfac_pos.ne'
    omega
  · have hcardG : Nat.card P = Nat.card G := by rw [htop]; simp
    omega

private lemma card_sylow_mul_pred_le_card_orderOf_eq
    {G : Type*} [Group G] [Fintype G] {s : ℕ} [hs : Fact s.Prime]
    (hcard : ∀ S : Sylow s G, Nat.card S = s) :
    Nat.card (Sylow s G) * (s - 1) ≤ (Finset.univ.filter fun g : G ↦ orderOf g = s).card := by
  classical
  let f : Sylow s G → Finset G := fun S ↦ (S : Set G).toFinset \ {1}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow s G)) f := by
    intro S₁ _ S₂ _ hne
    change Disjoint (f S₁) (f S₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_sdiff, Set.mem_toFinset, SetLike.mem_coe, Finset.mem_singleton] at hx₁ hx₂
    have hinf_dvd : Nat.card ↥((S₁ : Subgroup G) ⊓ (S₂ : Subgroup G)) ∣ Nat.card S₁ :=
      Subgroup.card_dvd_of_le inf_le_left
    rw [hcard S₁] at hinf_dvd
    rcases (Nat.dvd_prime hs.out).mp hinf_dvd with h1 | hs_eq
    · have hbot : (S₁ : Subgroup G) ⊓ (S₂ : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp h1
      have hx_inf : x ∈ (S₁ : Subgroup G) ⊓ (S₂ : Subgroup G) := ⟨hx₁.1, hx₂.1⟩
      rw [hbot, Subgroup.mem_bot] at hx_inf
      exact hx₁.2 hx_inf
    · have hle1 : (S₁ : Subgroup G) ⊓ (S₂ : Subgroup G) = (S₁ : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hs_eq, hcard S₁])
      have hS12 : (S₁ : Subgroup G) ≤ (S₂ : Subgroup G) := hle1 ▸ inf_le_right
      have heq : S₁ = S₂ :=
        Sylow.ext (Subgroup.eq_of_le_of_card_ge hS12 (by rw [hcard S₁, hcard S₂]))
      exact hne heq
  have hsub :
      (Finset.univ : Finset (Sylow s G)).biUnion f ⊆
        Finset.univ.filter fun g : G ↦ orderOf g = s := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨S, _, hxS⟩
    rw [Finset.mem_sdiff, Set.mem_toFinset, SetLike.mem_coe, Finset.mem_singleton] at hxS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    have hdvd : orderOf x ∣ Nat.card S := Subgroup.orderOf_dvd_natCard S.toSubgroup hxS.1
    rw [hcard S] at hdvd
    exact ((Nat.dvd_prime hs.out).mp hdvd).resolve_left (mt orderOf_eq_one_iff.mp hxS.2)
  have hcard_biUnion :
      ((Finset.univ : Finset (Sylow s G)).biUnion f).card =
        Nat.card (Sylow s G) * (s - 1) := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Sylow s G)), (f S).card = s - 1 := by
      intro S _
      have h1 : (1 : G) ∈ (S : Set G).toFinset := by simp
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1),
        Finset.card_singleton, Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact congrArg (· - 1) (hcard S)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  exact hcard_biUnion ▸ Finset.card_le_card hsub

private lemma not_isSimpleGroup_of_prime_pow_card
    {G : Type*} [Group G] [Finite G] {p k : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) (hcard : Nat.card G = p ^ k) : ¬ IsSimpleGroup G := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have hnil : Group.IsNilpotent G := hpg.isNilpotent
  have hdvd : p ∣ Nat.card G := hcard ▸ dvd_pow_self p (by omega)
  obtain ⟨H, hidx, hnorm⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  intro hsimple
  rcases hsimple.eq_bot_or_eq_top_of_normal H with hbot | htop
  · have hmul : Nat.card H * H.index = Nat.card G := H.card_mul_index
    have hcard1 : Nat.card H = 1 := by rw [hbot, Subgroup.card_bot]
    rw [hcard1, one_mul, hidx, hcard] at hmul
    have hlt : p < p ^ k := lt_self_pow₀ hp.one_lt hk
    omega
  · rw [htop, Subgroup.index_top] at hidx
    exact hp.ne_one hidx.symm

private lemma factorization_pow_mul_prime_left
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ a * q).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hq.ne_zero,
    Nat.factorization_pow, hq.factorization, Finsupp.coe_add, Pi.add_apply,
    Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
    Finsupp.single_eq_of_ne hpq, add_zero]

private lemma factorization_pow_mul_prime_right
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ a * q).factorization q = 1 := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hq.ne_zero,
    Nat.factorization_pow, hp.factorization, hq.factorization, Finsupp.coe_add, Pi.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hpq.symm, mul_zero,
    Finsupp.single_eq_same, zero_add]

private lemma not_prime_dvd_pred_of_lt
    {p q : ℕ} (hp : p.Prime) (hpq : p < q) : ¬ q ∣ p - 1 := by
  intro hdvd
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hle : q ≤ p - 1 := Nat.le_of_dvd hpos hdvd
  omega

private lemma isSimple_card_twelve_false
    {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 12) :
    ¬ IsSimpleGroup G := by
  classical
  intro hsimple
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have hfac2 : (Nat.card G).factorization 2 = 2 := by
    rw [hcard, h12]
    exact factorization_pow_mul_prime_left Nat.prime_two Nat.prime_three (by decide)
  have hfac3 : (Nat.card G).factorization 3 = 1 := by
    rw [hcard, h12]
    exact factorization_pow_mul_prime_right Nat.prime_two Nat.prime_three (by decide)
  have hcard3 : ∀ Q : Sylow 3 G, Nat.card Q = 3 := fun Q ↦ by
    rw [Sylow.card_eq_multiplicity, hfac3, pow_one]
  have hcard2 : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P ↦ by
    rw [Sylow.card_eq_multiplicity, hfac2]; norm_num
  have hn3_ne : Nat.card (Sylow 3 G) ≠ 1 :=
    card_sylow_ne_one_of_isSimpleGroup hsimple (by omega) (by rw [hfac3, hcard]; decide)
  have hn2_ne : Nat.card (Sylow 2 G) ≠ 1 :=
    card_sylow_ne_one_of_isSimpleGroup hsimple (by omega) (by rw [hfac2, hcard]; decide)
  let Q₀ : Sylow 3 G := Classical.arbitrary _
  have hQ₀_idx : Q₀.index = 4 := by
    have hm := Q₀.toSubgroup.card_mul_index
    rw [hcard3 Q₀, hcard] at hm; omega
  have hn3_dvd : Nat.card (Sylow 3 G) ∣ 2 ^ 2 := by
    simpa using (hQ₀_idx ▸ Sylow.card_dvd_index Q₀)
  have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
  have hn3_eq : Nat.card (Sylow 3 G) = 4 := by
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hn3_dvd with ⟨k, hk, hpow⟩
    interval_cases k
    · exact absurd hpow hn3_ne
    · rw [hpow] at hn3_mod; exact absurd hn3_mod (by decide)
    · exact hpow
  have : Fintype G := Fintype.ofFinite G
  have hord3 : 8 ≤ (Finset.univ.filter fun g : G ↦ orderOf g = 3).card := by
    have h := card_sylow_mul_pred_le_card_orderOf_eq hcard3
    rwa [hn3_eq] at h
  have hsub2 : Subsingleton (Sylow 2 G) := by
    refine ⟨fun P₁ P₂ ↦ ?_⟩
    by_contra hne
    have hinf_lt : (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) < (P₁ : Subgroup G) :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hne <| Sylow.ext <|
        Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_right) (by rw [hcard2 P₁, hcard2 P₂])
    have hinf_dvd : Nat.card ↥((P₁ : Subgroup G) ⊓ (P₂ : Subgroup G)) ∣ 2 ^ 2 := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) ≤ P₁)
      rw [hcard2 P₁] at h; simpa using h
    have hinf_ne4 : Nat.card ↥((P₁ : Subgroup G) ⊓ (P₂ : Subgroup G)) ≠ 4 := fun heq4 ↦
      hinf_lt.ne <| Subgroup.eq_of_le_of_card_ge
        (inf_le_left : (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) ≤ P₁) (by rw [heq4, hcard2 P₁])
    have hinf_le2 : Nat.card ↥((P₁ : Subgroup G) ⊓ (P₂ : Subgroup G)) ≤ 2 := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hinf_dvd with ⟨k, hk, hkpow⟩
      interval_cases k <;> omega
    let F₁ : Finset G := (P₁ : Set G).toFinset
    let F₂ : Finset G := (P₂ : Set G).toFinset
    have h1 : F₁.card = 4 := by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hcard2 P₁
    have h2 : F₂.card = 4 := by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hcard2 P₂
    have hinter : (F₁ ∩ F₂).card ≤ 2 := by
      have heq : F₁ ∩ F₂ = ((P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) : Set G).toFinset := by
        ext x; simp [F₁, F₂]
      rw [heq, Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hinf_le2
    have hunion_card : 6 ≤ (F₁ ∪ F₂).card := by
      have hcu := Finset.card_union_add_card_inter F₁ F₂; omega
    have hdisj : Disjoint (F₁ ∪ F₂) (Finset.univ.filter fun g : G ↦ orderOf g = 3) := by
      rw [Finset.disjoint_left]
      intro x hxP hx3
      have hord_eq : orderOf x = 3 := (Finset.mem_filter.mp hx3).2
      rw [Finset.mem_union, Set.mem_toFinset, SetLike.mem_coe, Set.mem_toFinset,
        SetLike.mem_coe] at hxP
      rcases hxP with hx1 | hx2
      · have hd := Subgroup.orderOf_dvd_natCard P₁.toSubgroup hx1
        rw [hcard2 P₁, hord_eq] at hd; exact absurd hd (by decide)
      · have hd := Subgroup.orderOf_dvd_natCard P₂.toSubgroup hx2
        rw [hcard2 P₂, hord_eq] at hd; exact absurd hd (by decide)
    have htot :=
      Finset.card_le_univ ((F₁ ∪ F₂) ∪ (Finset.univ.filter fun g : G ↦ orderOf g = 3))
    rw [Finset.card_union_of_disjoint hdisj, ← Nat.card_eq_fintype_card, hcard] at htot
    omega
  exact hn2_ne Nat.card_unique

/-- **Sylow Non-Simplicity for Orders $p q$ and $p^2 q$**: for any primes $p, q$ and
$a \in \{1, 2\}$, no finite group of order $p^a q$ is simple. -/
theorem isSimple_card_pq_p2q_false
    {G : Type*} [Group G] [Finite G] {p q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p ^ a * q)
    (ha : a = 1 ∨ a = 2) : ¬ IsSimpleGroup G := by
  by_cases hpq : p = q
  · subst hpq
    have hpow : Nat.card G = p ^ (a + 1) := by rw [hcard]; ring
    exact not_isSimpleGroup_of_prime_pow_card hp (by omega) hpow
  · intro hsimple
    have hp_fact : Fact p.Prime := ⟨hp⟩
    have hq_fact : Fact q.Prime := ⟨hq⟩
    have hfac_p : (Nat.card G).factorization p = a :=
      hcard ▸ factorization_pow_mul_prime_left hp hq hpq
    have hfac_q : (Nat.card G).factorization q = 1 :=
      hcard ▸ factorization_pow_mul_prime_right hp hq hpq
    have hp_dvd : p ∣ Nat.card G := by
      rw [hcard]
      rcases ha with rfl | rfl
      · simp
      · exact ⟨p * q, by ring⟩
    have hq_dvd : q ∣ Nat.card G := hcard ▸ dvd_mul_left q (p ^ a)
    have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
    have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
    have hnp_ne : Nat.card (Sylow p G) ≠ 1 :=
      card_sylow_ne_one_of_isSimpleGroup hsimple hp_dvd
        (by rw [hfac_p, hcard]; nlinarith [hq.two_le])
    have hnq_ne : Nat.card (Sylow q G) ≠ 1 :=
      card_sylow_ne_one_of_isSimpleGroup hsimple hq_dvd
        (by rw [hfac_q, pow_one, hcard]; nlinarith [hq.two_le])
    rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p
    · let Q : Sylow q G := Classical.arbitrary _
      have hQ_card : Nat.card Q = q := by rw [Sylow.card_eq_multiplicity, hfac_q, pow_one]
      have hQ_idx : Q.index = p ^ a := by
        have hm := Q.toSubgroup.card_mul_index
        rw [hQ_card, hcard] at hm
        exact Nat.eq_of_mul_eq_mul_left hq.pos (hm.trans (mul_comm (p ^ a) q))
      have hnq_dvd : Nat.card (Sylow q G) ∣ p ^ a := hQ_idx ▸ Sylow.card_dvd_index Q
      have hnq_mod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hnq_dvd
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [pow_zero] at hk_eq; exact hnq_ne hk_eq
      · rcases eq_or_ne k 1 with rfl | hk1
        · rw [pow_one] at hk_eq; rw [hk_eq] at hnq_mod
          exact not_prime_dvd_pred_of_lt hp hp_lt_q
            ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hnq_mod.symm)
        · have hk2 : k = 2 := by omega
          have ha2 : a = 2 := by omega
          rw [hk2] at hk_eq; rw [hk_eq] at hnq_mod
          have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
          have hdvd_sub : q ∣ p ^ 2 - 1 := (Nat.modEq_iff_dvd' hp2_ge).mp hnq_mod.symm
          have hsub_eq : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp2_ge, hp.one_lt.le]; ring
          rw [hsub_eq] at hdvd_sub
          rcases hq.dvd_mul.mp hdvd_sub with hdvd1 | hdvd2
          · exact not_prime_dvd_pred_of_lt hp hp_lt_q hdvd1
          · have hq_le : q ≤ p + 1 := Nat.le_of_dvd (by omega) hdvd2
            have hq_eq : q = p + 1 := by omega
            have hp2 : p = 2 := by
              rcases hp.eq_two_or_odd with rfl | hodd
              · rfl
              · exfalso
                have hdvd2 : 2 ∣ q := ⟨(p + 1) / 2, by omega⟩
                rcases (Nat.dvd_prime hq).mp hdvd2 with h21 | h2q
                · exact absurd h21 (by decide)
                · rw [← h2q] at hp_lt_q; have := hp.two_le; omega
            have hq3 : q = 3 := by rw [hp2] at hq_eq; exact hq_eq.trans (by decide)
            rw [hp2, hq3, ha2] at hcard
            exact isSimple_card_twelve_false hcard hsimple
    · let P : Sylow p G := Classical.arbitrary _
      have hP_card : Nat.card P = p ^ a := by rw [Sylow.card_eq_multiplicity, hfac_p]
      have hP_idx : P.index = q := by
        have hm := P.toSubgroup.card_mul_index
        rw [hP_card, hcard] at hm
        exact Nat.eq_of_mul_eq_mul_left hpa_pos hm
      have hnp_dvd : Nat.card (Sylow p G) ∣ q := hP_idx ▸ Sylow.card_dvd_index P
      have hnp_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
      rcases (Nat.dvd_prime hq).mp hnp_dvd with h1 | hq_eq
      · exact hnp_ne h1
      · rw [hq_eq] at hnp_mod
        exact not_prime_dvd_pred_of_lt hq hq_lt_p
          ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hnp_mod.symm)

/-- **Sylow Non-Simplicity for Order $p q$**: no finite group of order $p q$ (for primes $p, q$) is
simple. -/
theorem isSimple_card_pq_false
    {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) :
    ¬ IsSimpleGroup G :=
  isSimple_card_pq_p2q_false hp hq (by rw [hcard, pow_one]) (Or.inl rfl)

/-- **Sylow Non-Simplicity for Order $p^2 q$**: no finite group of order $p^2 q$ (for primes $p, q$)
is simple. -/
theorem isSimple_card_p2q_false
    {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p ^ 2 * q) :
    ¬ IsSimpleGroup G :=
  isSimple_card_pq_p2q_false hp hq hcard (Or.inr rfl)

private lemma factorization_three_primes_left
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) :
    (p * q * r).factorization p = 1 := by
  rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.factorization_mul hp.ne_zero hq.ne_zero, hq.factorization, hr.factorization,
    Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hp.factorization_self,
    Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpr, add_zero, add_zero]

private lemma card_sylow_ge_succ_of_ne_one
    {G : Type*} [Group G] [Finite G] {s : ℕ} [hs : Fact s.Prime]
    (hne : Nat.card (Sylow s G) ≠ 1) : s + 1 ≤ Nat.card (Sylow s G) := by
  have hpos : 0 < Nat.card (Sylow s G) := Nat.card_pos
  have hdvd : s ∣ Nat.card (Sylow s G) - 1 :=
    (Nat.modEq_iff_dvd' hpos).mp (card_sylow_modEq_one s G).symm
  have hle : s ≤ Nat.card (Sylow s G) - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma disjoint_singleton_one_filter_orderOf
    {G : Type*} [Group G] [Fintype G] {s : ℕ} (hs : s ≠ 1) :
    Disjoint ({1} : Finset G) (Finset.univ.filter fun g : G ↦ orderOf g = s) := by
  classical
  rw [Finset.disjoint_left]
  rintro x hx1 hxs
  rw [Finset.mem_singleton] at hx1; subst hx1
  rw [Finset.mem_filter, orderOf_one] at hxs
  exact hs hxs.2.symm

private lemma disjoint_filter_orderOf_of_ne
    {G : Type*} [Group G] [Fintype G] {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) :
    Disjoint (Finset.univ.filter fun g : G ↦ orderOf g = s₁)
      (Finset.univ.filter fun g : G ↦ orderOf g = s₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)

private lemma three_primes_order_counting_absurd
    {p q r np nq sp sq sr : ℕ}
    (hp2 : 2 ≤ p) (hpq : p < q) (hqr : q < r)
    (hnp : p + 1 ≤ np) (hnq : q + 1 ≤ nq)
    (hsp : np * (p - 1) ≤ sp) (hsq : nq * (q - 1) ≤ sq) (hsr : p * q * (r - 1) ≤ sr)
    (hsum : 1 + sp + sq + sr ≤ p * q * r) : False := by
  have hsp_lb : p ^ 2 - 1 ≤ sp := by
    have h1 := Nat.mul_le_mul_right (p - 1) hnp
    have h2 : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
    exact (h2 ▸ h1).trans hsp
  have hsq_lb : q ^ 2 - 1 ≤ sq := by
    have h1 := Nat.mul_le_mul_right (q - 1) hnq
    have h2 : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
    exact (h2 ▸ h1).trans hsq
  have hr_eq : p * q * (r - 1) = p * q * r - p * q := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hpq_le : p * q ≤ q ^ 2 - q := by
    have h1 := Nat.mul_le_mul_right q (by omega : p ≤ q - 1)
    have h2 : (q - 1) * q = q ^ 2 - q := by rw [Nat.sub_mul, one_mul, ← pow_two]
    exact h2 ▸ h1
  have : 4 ≤ p ^ 2 := by have h := Nat.pow_le_pow_left hp2 2; norm_num at h; exact h
  have hq2_ge9 : 9 ≤ q ^ 2 := by
    have h := Nat.pow_le_pow_left (by omega : 3 ≤ q) 2; norm_num at h; exact h
  have hpq_le_pqr : p * q ≤ p * q * r := Nat.le_mul_of_pos_right (p * q) (by omega)
  omega

private lemma card_sylow_largest_prime_eq_mul
    {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) [Fact r.Prime]
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p * q * r)
    (hcard_r : ∀ R : Sylow r G, Nat.card R = r)
    (hnr_ne : Nat.card (Sylow r G) ≠ 1) :
    Nat.card (Sylow r G) = p * q := by
  have hpr : p < r := hpq.trans hqr
  let R : Sylow r G := Classical.arbitrary _
  have hR_idx : R.index = p * q := by
    have hm := R.toSubgroup.card_mul_index
    rw [hcard_r R, hcard] at hm
    exact Nat.eq_of_mul_eq_mul_left hr.pos (hm.trans (mul_comm (p * q) r))
  have hnr_dvd : Nat.card (Sylow r G) ∣ p * q := hR_idx ▸ Sylow.card_dvd_index R
  have hnr_mod : Nat.card (Sylow r G) ≡ 1 [MOD r] := card_sylow_modEq_one r G
  rcases (Nat.dvd_mul.mp hnr_dvd) with ⟨d₁, d₂, hd₁, hd₂, hmul⟩
  rcases (Nat.dvd_prime hp).mp hd₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl
  · simp at hmul; exact absurd hmul.symm hnr_ne
  · rw [one_mul] at hmul; rw [← hmul] at hnr_mod
    exact absurd ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hnr_mod.symm)
      (not_prime_dvd_pred_of_lt hq hqr)
  · rw [mul_one] at hmul; rw [← hmul] at hnr_mod
    exact absurd ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hnr_mod.symm)
      (not_prime_dvd_pred_of_lt hp hpr)
  · exact hmul.symm

/-- **Sylow Non-Simplicity for Order $p q r$ (Ordered Primes)**: no finite group of order $p q r$
with primes $p < q < r$ is simple. -/
theorem isSimple_card_pqr_of_lt
    {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hcard : Nat.card G = p * q * r) :
    ¬ IsSimpleGroup G := by
  classical
  intro hsimple
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hpr : p < r := hpq.trans hqr
  have hfac_p : (Nat.card G).factorization p = 1 :=
    hcard ▸ factorization_three_primes_left hp hq hr hpq.ne hpr.ne
  have hfac_q : (Nat.card G).factorization q = 1 :=
    (by rw [hcard]; ring : Nat.card G = q * p * r) ▸
      factorization_three_primes_left hq hp hr hpq.ne.symm hqr.ne
  have hfac_r : (Nat.card G).factorization r = 1 :=
    (by rw [hcard]; ring : Nat.card G = r * p * q) ▸
      factorization_three_primes_left hr hp hq hpr.ne.symm hqr.ne.symm
  have hcard_p : ∀ P : Sylow p G, Nat.card P = p := fun P ↦ by
    rw [Sylow.card_eq_multiplicity, hfac_p, pow_one]
  have hcard_q : ∀ Q : Sylow q G, Nat.card Q = q := fun Q ↦ by
    rw [Sylow.card_eq_multiplicity, hfac_q, pow_one]
  have hcard_r : ∀ R : Sylow r G, Nat.card R = r := fun R ↦ by
    rw [Sylow.card_eq_multiplicity, hfac_r, pow_one]
  have hpq_gt : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hpr_gt : 1 < p * r := by nlinarith [hp.two_le, hr.two_le]
  have hqr_gt : 1 < q * r := by nlinarith [hq.two_le, hr.two_le]
  have hnp_ne : Nat.card (Sylow p G) ≠ 1 :=
    card_sylow_ne_one_of_isSimpleGroup hsimple (hcard ▸ ⟨q * r, by ring⟩)
      (by rw [hfac_p, pow_one, hcard]; nlinarith [hp.two_le, hqr_gt])
  have hnq_ne : Nat.card (Sylow q G) ≠ 1 :=
    card_sylow_ne_one_of_isSimpleGroup hsimple (hcard ▸ ⟨p * r, by ring⟩)
      (by rw [hfac_q, pow_one, hcard]; nlinarith [hq.two_le, hpr_gt])
  have hnr_ne : Nat.card (Sylow r G) ≠ 1 :=
    card_sylow_ne_one_of_isSimpleGroup hsimple (hcard ▸ dvd_mul_left r (p * q))
      (by rw [hfac_r, pow_one, hcard]; nlinarith [hr.two_le, hpq_gt])
  have hnr_eq : Nat.card (Sylow r G) = p * q :=
    card_sylow_largest_prime_eq_mul hp hq hr hpq hqr hcard hcard_r hnr_ne
  have : Fintype G := Fintype.ofFinite G
  let S₁ : Finset G := {1}
  let Sp : Finset G := Finset.univ.filter fun g : G ↦ orderOf g = p
  let Sq : Finset G := Finset.univ.filter fun g : G ↦ orderOf g = q
  let Sr : Finset G := Finset.univ.filter fun g : G ↦ orderOf g = r
  have hsum_le : 1 + Sp.card + Sq.card + Sr.card ≤ p * q * r := by
    have h12 : Disjoint (S₁ ∪ Sp) Sq :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_singleton_one_filter_orderOf hq.ne_one, disjoint_filter_orderOf_of_ne hpq.ne⟩
    have h123 : Disjoint (S₁ ∪ Sp ∪ Sq) Sr :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨disjoint_singleton_one_filter_orderOf hr.ne_one, disjoint_filter_orderOf_of_ne hpr.ne⟩,
          disjoint_filter_orderOf_of_ne hqr.ne⟩
    have huniv := Finset.card_le_univ (S₁ ∪ Sp ∪ Sq ∪ Sr)
    rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
      Finset.card_union_of_disjoint (disjoint_singleton_one_filter_orderOf hp.ne_one),
      ← Nat.card_eq_fintype_card, hcard, Finset.card_singleton] at huniv
    exact huniv
  exact three_primes_order_counting_absurd hp.two_le hpq hqr
    (card_sylow_ge_succ_of_ne_one hnp_ne) (card_sylow_ge_succ_of_ne_one hnq_ne)
    (card_sylow_mul_pred_le_card_orderOf_eq hcard_p)
    (card_sylow_mul_pred_le_card_orderOf_eq hcard_q)
    (hnr_eq ▸ card_sylow_mul_pred_le_card_orderOf_eq hcard_r) hsum_le

/-- **Sylow Non-Simplicity for Order $p q r$ (General Primes)**: no finite group of order $p q r$
for any primes $p, q, r$ is simple. -/
theorem isSimple_card_pqr_false
    {G : Type*} [Group G] [Finite G] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hcard : Nat.card G = p * q * r) :
    ¬ IsSimpleGroup G := by
  by_cases hpq : p = q
  · subst hpq; exact isSimple_card_p2q_false hp hr (by rw [hcard]; ring)
  · by_cases hpr : p = r
    · subst hpr; exact isSimple_card_p2q_false hp hq (by rw [hcard]; ring)
    · by_cases hqr : q = r
      · subst hqr; exact isSimple_card_p2q_false hq hp (by rw [hcard]; ring)
      · rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p <;>
          rcases lt_or_gt_of_ne hqr with hq_lt_r | hr_lt_q
        · exact isSimple_card_pqr_of_lt hp hq hr hp_lt_q hq_lt_r hcard
        · rcases lt_or_gt_of_ne hpr with hp_lt_r | hr_lt_p
          · exact isSimple_card_pqr_of_lt hp hr hq hp_lt_r hr_lt_q (by rw [hcard]; ring)
          · exact isSimple_card_pqr_of_lt hr hp hq hr_lt_p hp_lt_q (by rw [hcard]; ring)
        · rcases lt_or_gt_of_ne hpr with hp_lt_r | hr_lt_p
          · exact isSimple_card_pqr_of_lt hq hp hr hq_lt_p hp_lt_r (by rw [hcard]; ring)
          · exact isSimple_card_pqr_of_lt hq hr hp hq_lt_r hr_lt_p (by rw [hcard]; ring)
        · exact isSimple_card_pqr_of_lt hr hq hp hr_lt_q hq_lt_p (by rw [hcard]; ring)

/-! ### 4. Burnside's Abelian-Sylow Transfer Theorem -/

/-- Equivalence between $N_G(P) \le C_G(P)$ and $P \le Z(N_G(P))$ formulated via `subgroupOf`. -/
theorem normalizer_le_centralizer_iff_subgroupOf_le_center
    {G : Type*} [Group G] {p : ℕ} (P : Sylow p G) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) ↔
      (P : Subgroup G).subgroupOf (Subgroup.normalizer (P : Set G)) ≤
        Subgroup.center (Subgroup.normalizer (P : Set G)) := by
  constructor
  · intro hle x hx
    rw [Subgroup.mem_center_iff]
    intro y; ext; exact (hle y.2 x.1 hx).symm
  · intro hle y hy x hx
    have hx_sub : (⟨x, Subgroup.le_normalizer hx⟩ : Subgroup.normalizer (P : Set G)) ∈
        (P : Subgroup G).subgroupOf (Subgroup.normalizer (P : Set G)) := hx
    exact (Subtype.ext_iff.mp ((Subgroup.mem_center_iff.mp (hle hx_sub)) ⟨y, hy⟩)).symm

/-- Equivalence between $N_G(P) \le C_G(P)$ and $P \le Z(N_G(P))$ formulated via the image of
$Z(N_G(P))$ in $G$. -/
theorem normalizer_le_centralizer_iff_le_map_center
    {G : Type*} [Group G] {p : ℕ} (P : Sylow p G) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) ↔
      (P : Subgroup G) ≤
        (Subgroup.center (Subgroup.normalizer (P : Set G))).map
          (Subgroup.normalizer (P : Set G)).subtype := by
  rw [normalizer_le_centralizer_iff_subgroupOf_le_center]
  constructor
  · intro hle x hx; exact ⟨⟨x, Subgroup.le_normalizer hx⟩, hle hx, rfl⟩
  · rintro hle ⟨x, hxN⟩ hxP
    rcases hle hxP with ⟨⟨y, hyN⟩, hyC, hyx⟩
    exact (Subtype.ext hyx : (⟨y, hyN⟩ : Subgroup.normalizer (P : Set G)) = ⟨x, hxN⟩) ▸ hyC

/-- **Burnside's Abelian-Sylow Transfer Theorem**: if $G$ is a finite group and
$P \in \mathrm{Syl}_p(G)$ satisfies $N_G(P) \le C_G(P)$, then the Sylow transfer homomorphism
`MonoidHom.transferSylow P hP : G →* P` is surjective and its kernel $K$ is a normal
$p$-complement ($K \trianglelefteq G$, $K \cdot P = G$ with $K \cap P = \{1\}$, $p \nmid |K|$, and
$|K| = [G : P]$). -/
theorem burnside_normal_pComplement_of_normalizer_le_centralizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G)
    (hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    Function.Surjective (MonoidHom.transferSylow P hP) ∧
      (MonoidHom.transferSylow P hP).ker.Normal ∧
      (MonoidHom.transferSylow P hP).ker.IsComplement' P ∧
      ¬ p ∣ Nat.card (MonoidHom.transferSylow P hP).ker ∧
      Nat.card (MonoidHom.transferSylow P hP).ker = P.index := by
  have hcomp : (MonoidHom.transferSylow P hP).ker.IsComplement' P :=
    MonoidHom.ker_transferSylow_isComplement' P hP
  have hsurj : Function.Surjective (MonoidHom.transferSylow P hP) := by
    have hbij :
        Function.Bijective
          ((MonoidHom.transferSylow P hP).domRestrict (P : Subgroup G)) :=
      (MonoidHom.transferSylow_domRestrict_eq_pow P hP).symm ▸
        (P.isPGroup.powEquiv' P.not_dvd_index).bijective
    intro y; obtain ⟨x, hx⟩ := hbij.2 y; exact ⟨(x : G), hx⟩
  exact ⟨hsurj, inferInstance, hcomp, MonoidHom.not_dvd_card_ker_transferSylow P hP,
    hcomp.index_eq_card.symm⟩

/-- **Burnside's Transfer Theorem (Center-of-Normalizer `subgroupOf` Form)**: if
$P \le Z(N_G(P))$ as a subgroup of $N_G(P)$, then $P$ admits a normal $p$-complement in $G$. -/
theorem burnside_normal_pComplement_of_subgroupOf_le_center
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G)
    (hP : (P : Subgroup G).subgroupOf (Subgroup.normalizer (P : Set G)) ≤
      Subgroup.center (Subgroup.normalizer (P : Set G))) :
    ∃ K : Subgroup G,
      K.Normal ∧ K.IsComplement' P ∧ ¬ p ∣ Nat.card K ∧ Nat.card K = P.index := by
  have hle := (normalizer_le_centralizer_iff_subgroupOf_le_center P).mpr hP
  obtain ⟨_, hnorm, hcomp, hndvd, hcard⟩ :=
    burnside_normal_pComplement_of_normalizer_le_centralizer P hle
  exact ⟨(MonoidHom.transferSylow P hle).ker, hnorm, hcomp, hndvd, hcard⟩

/-- **Burnside's Transfer Theorem (Center-of-Normalizer Image Form)**: if $P$ is contained in
the image of $Z(N_G(P))$ in $G$, then $P$ admits a normal $p$-complement in $G$. -/
theorem burnside_normal_pComplement_of_le_map_center
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G)
    (hP : (P : Subgroup G) ≤
      (Subgroup.center (Subgroup.normalizer (P : Set G))).map
        (Subgroup.normalizer (P : Set G)).subtype) :
    ∃ K : Subgroup G,
      K.Normal ∧ K.IsComplement' P ∧ ¬ p ∣ Nat.card K ∧ Nat.card K = P.index := by
  have hle := (normalizer_le_centralizer_iff_le_map_center P).mpr hP
  obtain ⟨_, hnorm, hcomp, hndvd, hcard⟩ :=
    burnside_normal_pComplement_of_normalizer_le_centralizer P hle
  exact ⟨(MonoidHom.transferSylow P hle).ker, hnorm, hcomp, hndvd, hcard⟩

/-- **Burnside's Smallest-Prime Cyclic Sylow Theorem**: if $p$ is the smallest prime factor of
$|G|$ (`(Nat.card G).minFac = p`) and $P \in \mathrm{Syl}_p(G)$ is cyclic, then the Sylow
transfer homomorphism `G →* P` is surjective and its kernel is a normal $p$-complement. -/
theorem burnside_normal_pComplement_of_min_prime_cyclic
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : (Nat.card G).minFac = p) (P : Sylow p G) (hP : IsCyclic P) :
    Function.Surjective (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hp)) ∧
      (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hp)).ker.Normal ∧
      (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hp)).ker.IsComplement' P ∧
      ¬ p ∣ Nat.card (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hp)).ker ∧
      Nat.card (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hp)).ker = P.index :=
  burnside_normal_pComplement_of_normalizer_le_centralizer P (hP.normalizer_le_centralizer hp)

/-- **Burnside's Smallest-Prime Cyclic Sylow Theorem (Divisor Form)**: if $p \mid |G|$ is the
smallest prime dividing $|G|$ and $P \in \mathrm{Syl}_p(G)$ is cyclic, then $P$ admits a normal
$p$-complement in $G$. -/
theorem burnside_normal_pComplement_of_least_prime_cyclic
    {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hdvd : p ∣ Nat.card G) (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (P : Sylow p G) (hP : IsCyclic P) :
    ∃ K : Subgroup G,
      K.Normal ∧ K.IsComplement' P ∧ ¬ p ∣ Nat.card K ∧ Nat.card K = P.index := by
  have hne1 : Nat.card G ≠ 1 := fun h1 ↦ hp.out.ne_one (Nat.dvd_one.mp (h1 ▸ hdvd))
  have hmf : (Nat.card G).minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp.out.two_le hdvd)
    (hmin (Nat.card G).minFac (Nat.minFac_prime hne1) (Nat.minFac_dvd (Nat.card G)))
  obtain ⟨_, hnorm, hcomp, hndvd, hcard⟩ :=
    burnside_normal_pComplement_of_min_prime_cyclic hmf P hP
  exact ⟨_, hnorm, hcomp, hndvd, hcard⟩

/-! ### 5. Philip Hall's Theorem for Finite Solvable Groups -/

/-- **Philip Hall's Theorem for Finite Solvable Groups**: for any finite solvable group $G$ and any
set of primes $\pi \subseteq \mathbb{N}$:
1. $G$ admits a Hall $\pi$-subgroup;
2. any two Hall $\pi$-subgroups of $G$ are conjugate in $G$;
3. every $\pi$-subgroup of $G$ is contained in a $G$-conjugate of any Hall $\pi$-subgroup of $G$. -/
theorem hall_exists_conjugate_piSubgroup_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    (∃ H : Subgroup G, H.IsHallPiSubgroup π) ∧
      (∀ H₁ H₂ : Subgroup G,
        H₁.IsHallPiSubgroup π → H₂.IsHallPiSubgroup π →
          ∃ g : G, MulAut.conj g • H₁ = H₂) ∧
      (∀ H K : Subgroup G,
        H.IsHallPiSubgroup π → IsPiGroup π K → ∃ g : G, K ≤ MulAut.conj g • H) := by
  refine ⟨Group.IsSolvable.exists_isHallPiSubgroup π, fun H₁ H₂ h₁ h₂ ↦ h₁.exists_conj_eq h₂,
    fun H K hH hK ↦ ?_⟩
  obtain ⟨g, hg⟩ := hH.exists_conj_le_of_isPiGroup hK
  refine ⟨g⁻¹, fun x hx ↦ ?_⟩
  have hmem_conj : MulAut.conj g⁻¹ • (MulAut.conj g • x) ∈ MulAut.conj g⁻¹ • H :=
    Subgroup.smul_mem_pointwise_smul (MulAut.conj g • x) (MulAut.conj g⁻¹) H
      (hg (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) K hx))
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hmem_conj

/-- **Philip Hall's Existence Theorem**: every finite solvable group $G$ admits a Hall
$\pi$-subgroup for any $\pi \subseteq \mathbb{N}$. -/
theorem hall_exists_piSubgroup_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π :=
  Group.IsSolvable.exists_isHallPiSubgroup π

/-- **Philip Hall's Conjugacy Theorem**: any two Hall $\pi$-subgroups of a finite solvable group
$G$ are conjugate in $G$. -/
theorem hall_conjugate_piSubgroup_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {π : Set ℕ}
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ :=
  h₁.exists_conj_eq h₂

/-- **Philip Hall's Dominance Theorem (Right Conjugate Containment)**: every $\pi$-subgroup $K$ of
a finite solvable group $G$ is contained in a $G$-conjugate $g H g^{-1}$ of any Hall
$\pi$-subgroup $H \le G$. -/
theorem hall_piSubgroup_le_conjugate_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {π : Set ℕ}
    {H K : Subgroup G} (hH : H.IsHallPiSubgroup π) (hK : IsPiGroup π K) :
    ∃ g : G, K ≤ MulAut.conj g • H :=
  (hall_exists_conjugate_piSubgroup_of_solvable π).2.2 H K hH hK

/-- **Philip Hall's Dominance Theorem (Left Conjugate Containment)**: some $G$-conjugate
$g K g^{-1}$ of any $\pi$-subgroup $K$ of a finite solvable group $G$ is contained in any Hall
$\pi$-subgroup $H \le G$. -/
theorem hall_conjugate_piSubgroup_le_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {π : Set ℕ}
    {H K : Subgroup G} (hH : H.IsHallPiSubgroup π) (hK : IsPiGroup π K) :
    ∃ g : G, MulAut.conj g • K ≤ H :=
  hH.exists_conj_le_of_isPiGroup hK

/-- **Philip Hall's Complementation Theorem**: every finite solvable group $G$ admits a Hall
$\pi$-subgroup $H$ and a Hall $\pi^c$-subgroup $K$ such that $H$ and $K$ are complements in $G$. -/
theorem hall_complement_piSubgroup_of_solvable
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H K : Subgroup G,
      H.IsHallPiSubgroup π ∧ K.IsHallPiSubgroup πᶜ ∧ H.IsComplement' K := by
  classical
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  obtain ⟨K, hK⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) πᶜ
  have hcard_mul : Nat.card H * Nat.card K = Nat.card G := by
    rw [hH.natCard_eq_prod, hK.natCard_eq_prod]
    have hcompl :
        (Nat.card G).primeFactors.filter (· ∈ πᶜ) =
          (Nat.card G).primeFactors.filter (fun p ↦ p ∉ π) := by ext p; simp
    rw [hcompl, Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
  exact ⟨H, K, hH, hK, Subgroup.isComplement'_of_card_mul_and_disjoint hcard_mul
    (IsPiGroup.disjoint_of_disjoint disjoint_compl_right hH.1 hK.1)⟩

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- $\mathrm{Sym}(3)$ is not nilpotent, its commutator subgroup is not contained in its Frattini
subgroup, and $\langle (0\ 1) \rangle \le \mathrm{Sym}(3)$ is not subnormal. -/
theorem permFinThree_not_isNilpotent_and_not_commutator_le_frattini :
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
      ¬ commutator (Equiv.Perm (Fin 3)) ≤ frattini (Equiv.Perm (Fin 3)) ∧
      ¬ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsSubnormal := by
  have hnot_nil : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
    intro hnil
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 :
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsHallPiSubgroup ({2} : Set ℕ) :=
      Subgroup.isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three
    obtain ⟨P, hP⟩ := (Subgroup.isHallPiSubgroup_singleton_iff (p := 2)).mp h2
    have hnorm : (P : Subgroup (Equiv.Perm (Fin 3))).Normal :=
      (isNilpotent_iff_forall_normal_sylow (Equiv.Perm (Fin 3))).mp hnil 2 P
    rw [hP] at hnorm
    exact Subgroup.not_normal_zpowers_swap_zero_one_fin_three hnorm
  have hnot_frat :
      ¬ commutator (Equiv.Perm (Fin 3)) ≤ frattini (Equiv.Perm (Fin 3)) :=
    mt (isNilpotent_iff_commutator_le_frattini (Equiv.Perm (Fin 3))).mpr hnot_nil
  have hnot_sub : ¬ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsSubnormal := by
    intro hsub
    have hcard2 : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
    have hcard6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm]
      simp [Nat.factorial]
    rcases Subgroup.IsSubnormal.iff_eq_top_or_exists.mp hsub with htop | ⟨M, hlt, _, hnorm⟩
    · have hcard := congrArg (fun H : Subgroup (Equiv.Perm (Fin 3)) ↦ Nat.card H) htop
      rw [hcard2, Subgroup.card_top, hcard6] at hcard
      omega
    · have hne2 : Nat.card M ≠ 2 := by
        intro h2
        exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by rw [hcard2, h2]))
      have hdvd_z : 2 ∣ Nat.card M := by
        rw [← hcard2]
        exact Subgroup.card_dvd_of_le hlt.le
      have hdvd6 : Nat.card M ∣ 6 := hcard6 ▸ Subgroup.card_subgroup_dvd_card M
      have hle6 : Nat.card M ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
      have hM_top : M = ⊤ := by
        interval_cases hM : Nat.card M <;> first
          | exact absurd hdvd6 (by decide)
          | exact absurd hdvd_z (by decide)
          | exact absurd rfl hne2
          | exact Subgroup.eq_top_of_card_eq M (hcard6.symm ▸ hM)
      subst hM_top
      have hnorm' : (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).Normal :=
        ⟨fun n hn g ↦ hnorm.conj_mem ⟨n, Subgroup.mem_top n⟩ hn ⟨g, Subgroup.mem_top g⟩⟩
      exact Subgroup.not_normal_zpowers_swap_zero_one_fin_three hnorm'
  exact ⟨hnot_nil, hnot_frat, hnot_sub⟩

/-- Explicit Hall $\{2\}$-subgroup $\langle (0\ 1) \rangle$ and Hall $\{3\}$-subgroup $A_3$ of
$\mathrm{Sym}(3)$. -/
theorem permFinThree_hall_two_and_three :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsHallPiSubgroup ({2} : Set ℕ) ∧
      (alternatingGroup (Fin 3)).IsHallPiSubgroup ({3} : Set ℕ) := by
  refine ⟨Subgroup.isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three, ?_⟩
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm]; simp [Nat.factorial]
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hindA3 : (alternatingGroup (Fin 3)).index = 2 := by
    have hm := (alternatingGroup (Fin 3)).card_mul_index
    rw [hcardA3, hcardS3] at hm; omega
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p _ hp3 ↦ ?_⟩
  · rw [hcardA3] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  · rw [Set.mem_singleton_iff.mp hp3, hindA3]; decide

/-- Explicit Hall $\{2\}$-subgroup of order $8$ and Hall $\{3\}$-subgroup
$\langle (0\ 1\ 2) \rangle$ of order $3$ in $\mathrm{Sym}(4)$. -/
theorem permFinFour_hall_two_and_three :
    (∃ H₂ : Subgroup (Equiv.Perm (Fin 4)),
      H₂.IsHallPiSubgroup ({2} : Set ℕ) ∧ Nat.card H₂ = 8 ∧ H₂.index = 3) ∧
      (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2)).IsHallPiSubgroup
        ({3} : Set ℕ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_S4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm]; simp [Nat.factorial]
  have hfac2 : (Nat.card (Equiv.Perm (Fin 4))).factorization 2 = 3 := by
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [hcard_S4, h24]
    exact factorization_pow_mul_prime_left Nat.prime_two Nat.prime_three (by decide)
  let P₂ : Sylow 2 (Equiv.Perm (Fin 4)) := Classical.arbitrary _
  have hP₂_card : Nat.card (P₂ : Subgroup (Equiv.Perm (Fin 4))) = 8 := by
    rw [Sylow.card_eq_multiplicity, hfac2]; norm_num
  have hP₂_idx : (P₂ : Subgroup (Equiv.Perm (Fin 4))).index = 3 := by
    have hm := P₂.toSubgroup.card_mul_index
    rw [hP₂_card, hcard_S4] at hm; omega
  have hP₂_hall : (P₂ : Subgroup (Equiv.Perm (Fin 4))).IsHallPiSubgroup ({2} : Set ℕ) :=
    (Subgroup.isHallPiSubgroup_singleton_iff (p := 2)).mpr ⟨P₂, rfl⟩
  refine ⟨⟨P₂, hP₂_hall, hP₂_card, hP₂_idx⟩, ?_⟩
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hg3 : g ^ 3 = 1 := by ext x; fin_cases x <;> decide
  have hg1 : g ≠ 1 := by decide
  have hord : orderOf g = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hg3)).resolve_left
      (mt orderOf_eq_one_iff.mp hg1)
  have hcard_z : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hord]
  have hind : (Subgroup.zpowers g).index = 8 := by
    have hm := (Subgroup.zpowers g).card_mul_index
    rw [hcard_z, hcard_S4] at hm; omega
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p _ hp3 ↦ ?_⟩
  · rw [hcard_z] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  · rw [Set.mem_singleton_iff.mp hp3, hind]; decide

/-- Explicit Hall $\{3\}$-subgroup $\langle (0\ 1\ 2) \rangle$ of $\mathrm{Sym}(4)$. -/
theorem permFinFour_hall_three_subgroup :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2)).IsHallPiSubgroup
      ({3} : Set ℕ) :=
  permFinFour_hall_two_and_three.2

/-- Concrete Burnside transfer normal $2$-complement witness in $\mathrm{Sym}(3)$: a Sylow
$2$-subgroup $P \in \mathrm{Syl}_2(\mathrm{Sym}(3))$ has order $2$ (smallest prime dividing $6$),
satisfies $N_{\mathrm{Sym}(3)}(P) \le C_{\mathrm{Sym}(3)}(P)$, and yields a surjective transfer
homomorphism onto $P$ whose kernel is a normal $2$-complement of order $3$. -/
theorem permFinThree_burnside_normal_two_complement :
    ∃ (P : Sylow 2 (Equiv.Perm (Fin 3)))
      (hP : Subgroup.normalizer (P : Set (Equiv.Perm (Fin 3))) ≤
        Subgroup.centralizer (P : Set (Equiv.Perm (Fin 3)))),
      Function.Surjective (MonoidHom.transferSylow P hP) ∧
      (MonoidHom.transferSylow P hP).ker.Normal ∧
      (MonoidHom.transferSylow P hP).ker.IsComplement' P ∧
      ¬ 2 ∣ Nat.card (MonoidHom.transferSylow P hP).ker ∧
      Nat.card (MonoidHom.transferSylow P hP).ker = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP_eq⟩ :=
    (Subgroup.isHallPiSubgroup_singleton_iff (p := 2)).mp
      Subgroup.isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm]; simp [Nat.factorial]
  have hcardP : Nat.card P = 2 := by
    rw [hP_eq, Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have hcyc : IsCyclic P := isCyclic_of_prime_card (p := 2) hcardP
  have hmf : (Nat.card (Equiv.Perm (Fin 3))).minFac = 2 := by rw [hcardS3]; decide
  obtain ⟨hsurj, hnorm, hcomp, hndvd, hidx⟩ :=
    burnside_normal_pComplement_of_min_prime_cyclic hmf P hcyc
  have hP_idx : P.index = 3 := by
    have hm := P.toSubgroup.card_mul_index
    rw [hcardP, hcardS3] at hm; omega
  exact ⟨P, hcyc.normalizer_le_centralizer hmf, hsurj, hnorm, hcomp, hndvd, hidx.trans hP_idx⟩

/-- Nilpotency, Frattini commutator containment, and non-simplicity witnesses on
$\mathbb{Z}/6\mathbb{Z}$, $\mathrm{Sym}(3)$, $A_4$, $\mathrm{Sym}(4)$, and
$\mathrm{Sym}(3) \times \mathbb{Z}/5\mathbb{Z}$. -/
private theorem concrete_nilpotent_and_nonSimple_witnesses :
    (Group.IsNilpotent (Multiplicative (ZMod 6)) ∧
      commutator (Multiplicative (ZMod 6)) ≤ frattini (Multiplicative (ZMod 6)) ∧
      (∀ H : Subgroup (Multiplicative (ZMod 6)), H.IsSubnormal) ∧
      ¬ IsSimpleGroup (Multiplicative (ZMod 6))) ∧
    ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) ∧
    (¬ IsSimpleGroup (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) ∧
      ¬ commutator (alternatingGroup (Fin 4)) ≤ frattini (alternatingGroup (Fin 4))) ∧
    (¬ Group.IsNilpotent (Equiv.Perm (Fin 4)) ∧
      ¬ commutator (Equiv.Perm (Fin 4)) ≤ frattini (Equiv.Perm (Fin 4))) ∧
    ¬ IsSimpleGroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) := by
  have hZ6_nil : Group.IsNilpotent (Multiplicative (ZMod 6)) := inferInstance
  have hZ6_frat :
      commutator (Multiplicative (ZMod 6)) ≤ frattini (Multiplicative (ZMod 6)) :=
    (isNilpotent_iff_commutator_le_frattini _).mp hZ6_nil
  have hZ6_sub : ∀ H : Subgroup (Multiplicative (ZMod 6)), H.IsSubnormal :=
    (isNilpotent_iff_forall_isSubnormal _).mp hZ6_nil
  have hZ6_ns : ¬ IsSimpleGroup (Multiplicative (ZMod 6)) :=
    isSimple_card_pq_false Nat.prime_two Nat.prime_three
      (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  have hS3_ns : ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) :=
    isSimple_card_pq_false Nat.prime_two Nat.prime_three
      (by rw [Nat.card_perm]; simp [Nat.factorial])
  have hA4_ns : ¬ IsSimpleGroup (alternatingGroup (Fin 4)) :=
    isSimple_card_p2q_false Nat.prime_two Nat.prime_three
      (by rw [nat_card_alternatingGroup]; simp [Nat.factorial])
  have hA4_not_nil : ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := by
    intro hnil
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    let g₁ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let x : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hg1_pow : g₁ ^ 3 = 1 := by ext y; fin_cases y <;> decide
    have hord1 : orderOf g₁ = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp
        (orderOf_dvd_iff_pow_eq_one.mpr hg1_pow)).resolve_left
        (mt orderOf_eq_one_iff.mp (by decide))
    have hcard1 : Nat.card (Subgroup.zpowers g₁) = 3 := by rw [Nat.card_zpowers, hord1]
    have hind1 : ¬ 3 ∣ (Subgroup.zpowers g₁).index := by
      have hm := (Subgroup.zpowers g₁).card_mul_index
      rw [hcard1, hcardA4] at hm
      have hidx : (Subgroup.zpowers g₁).index = 4 := by omega
      rw [hidx]; decide
    have hpg1 : IsPGroup 3 (Subgroup.zpowers g₁) :=
      IsPGroup.of_card (p := 3) (n := 1) (by rw [hcard1, pow_one])
    let P₁ : Sylow 3 (alternatingGroup (Fin 4)) := hpg1.toSylow hind1
    have hnorm1 : (P₁ : Subgroup (alternatingGroup (Fin 4))).Normal :=
      (isNilpotent_iff_forall_normal_sylow (alternatingGroup (Fin 4))).mp hnil 3 P₁
    have hconj : x * g₁ * x⁻¹ ∈ Subgroup.zpowers g₁ :=
      (hpg1.mem_toSylow hind1).mp
        (hnorm1.conj_mem g₁ ((hpg1.mem_toSylow hind1).mpr (Subgroup.mem_zpowers g₁)) x)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
    have hfix : ∀ m : ℤ, ((g₁ ^ m : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 3 = 3 := by
      have h0 : (g₁ : Equiv.Perm (Fin 4)) 3 = 3 := by decide
      intro m
      induction m with
      | zero => rfl
      | succ n ih => rw [zpow_add, zpow_one, Subgroup.coe_mul, Equiv.Perm.mul_apply, h0, ih]
      | pred n ih =>
        have hinv : ((g₁⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 3 = 3 := by decide
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Subgroup.coe_mul, Equiv.Perm.mul_apply,
          hinv, ih]
    have h3 : ((x * g₁ * x⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 3 = 3 := by
      have hcoe := congrArg (fun z : alternatingGroup (Fin 4) ↦ (z : Equiv.Perm (Fin 4)) 3) hk
      exact hcoe.symm.trans (hfix k)
    revert h3
    decide
  have hA4_not_frat :
      ¬ commutator (alternatingGroup (Fin 4)) ≤ frattini (alternatingGroup (Fin 4)) :=
    mt (isNilpotent_iff_commutator_le_frattini (alternatingGroup (Fin 4))).mpr hA4_not_nil
  have hS4_not_nil : ¬ Group.IsNilpotent (Equiv.Perm (Fin 4)) := fun hnil ↦
    hA4_not_nil (inferInstance : Group.IsNilpotent (alternatingGroup (Fin 4)))
  have hS4_not_frat :
      ¬ commutator (Equiv.Perm (Fin 4)) ≤ frattini (Equiv.Perm (Fin 4)) :=
    mt (isNilpotent_iff_commutator_le_frattini (Equiv.Perm (Fin 4))).mpr hS4_not_nil
  have hG30_ns : ¬ IsSimpleGroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) := by
    have hcard5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    refine isSimple_card_pqr_false Nat.prime_two Nat.prime_three Nat.prime_five ?_
    rw [Nat.card_prod, Nat.card_perm, hcard5]; simp [Nat.factorial]
  exact ⟨⟨hZ6_nil, hZ6_frat, hZ6_sub, hZ6_ns⟩, hS3_ns, ⟨hA4_ns, hA4_not_nil, hA4_not_frat⟩,
    ⟨hS4_not_nil, hS4_not_frat⟩, hG30_ns⟩

end PaperLib.GroupTheory.SylowSmithArtin

end
