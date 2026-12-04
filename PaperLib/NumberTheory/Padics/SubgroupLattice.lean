module

public import TauCeti.NumberTheory.Padics.DyadicUnits
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Quotient

/-!
# Closed Subgroup Lattice of $\mathbb{Z}_p^\times$ and Dirichlet Generators

This module develops three interconnected results on the subgroup structure of
$p$-adic unit groups $\mathbb{Z}_p^\times$:

1. **Odd-prime closed-subgroup classification and indices** (`namespace PadicInt`, $p \neq 2$):
   every finite subgroup of $\mathbb{Z}_p^\times$ lies in the cyclic group $\mu_{p-1}(\mathbb{Z}_p)$
   of order $p - 1$; every closed subgroup $G \le \mathbb{Z}_p^\times$ is procyclic and splits
   uniquely along `TauCeti.padicIntUnitsEquivProd p` as $G_{\mathrm{fin}} \times G_{\mathrm{pro}}$
   with $G_{\mathrm{fin}} \le \mu_{p-1}(\mathbb{Z}_p)$ and $G_{\mathrm{pro}} = 1$ or
   $G_{\mathrm{pro}} = 1 + p^k \mathbb{Z}_p$ ($k \ge 1$); open closed subgroups are characterized by
   $G_{\mathrm{pro}} \neq 1$; and exact index and relative-index formulas are proved for both open
   and finite subgroups.
2. **Complete dyadic closed-subgroup lattice** (`namespace PadicInt`, $p = 2$):
   explicit model units `PadicInt.oneAddTwoPowUnit k` ($1 + 2^k$) and `PadicInt.dyadicTwistedUnit k`
   ($2^k - 1$), the twisted subgroups `PadicInt.dyadicTwistedSubgroup k`, their exact indices,
   even parts, join with $\{\pm 1\}$ (`TauCeti.unitsPlusMinus k`), all six index-$2$ lattice edges
   (Cases I--VI), and completeness of both the closed-subgroup classification and the index-$2$ edge
   classification.
3. **Dirichlet prime topological generators for open procyclic subgroups** (`namespace PadicInt`):
   for every prime $p$ and open procyclic subgroup $G = \overline{\langle \alpha \rangle} \le
   \mathbb{Z}_p^\times$, there exists $N \ge 1$ such that every $p$-adic unit agreeing with $\alpha$
   modulo $p^N$ topologically generates $G$, yielding arbitrarily large prime topological generators
   $q > B$ ($q \neq p$) via Dirichlet's theorem, specialized to all odd-prime open subgroups and all
   procyclic dyadic open subgroups (including $1 + 2^k \mathbb{Z}_2$ and the twisted subgroups).

## Main declarations

- Section 1 (Odd primes): `PadicInt.finite_subgroup_le_rootsOfUnity`,
  `PadicInt.isClosed_sup_unitsPrincipal`,
  `PadicInt.closedSubgroup_eq_inf_rootsOfUnity_sup_inf_unitsPrincipal`,
  `PadicInt.closedSubgroup_splitting_unique`,
  `PadicInt.closedSubgroup_units_odd_classification`,
  `PadicInt.closedSubgroup_map_padicIntUnitsEquivProd`,
  `PadicInt.exists_topologicalClosure_zpowers_eq_of_isClosed_of_ne_two`,
  `PadicInt.isOpen_iff_inf_unitsPrincipal_ne_bot_of_isClosed`,
  `PadicInt.index_sup_unitsPrincipal`,
  `PadicInt.relIndex_sup_unitsPrincipal`,
  `PadicInt.relIndex_of_le_rootsOfUnity`.
- Section 2 (Dyadic lattice): `PadicInt.oneAddTwoPowUnit`, `PadicInt.dyadicTwistedUnit`,
  `PadicInt.dyadicTwistedSubgroup`, `PadicInt.topologicalClosure_zpowers_oneAddTwoPowUnit`,
  `PadicInt.dyadicTwistedSubgroup_inf_unitsPrincipal_two`, `PadicInt.index_dyadicTwistedSubgroup`,
  `PadicInt.neg_one_notMem_dyadicTwistedSubgroup`,
  `PadicInt.unitsPlusMinus_eq_dyadicTwistedSubgroup_sup_neg_one`,
  `PadicInt.closedSubgroup_units_two_eq`,
  `PadicInt.relIndex_unitsPrincipal_two_unitsPlusMinus`,
  `PadicInt.relIndex_unitsPlusMinus_succ`,
  `PadicInt.relIndex_dyadicTwistedSubgroup_unitsPlusMinus`,
  `PadicInt.relIndex_unitsPrincipal_succ_dyadicTwistedSubgroup`,
  `PadicInt.relIndex_bot_zpowers_neg_one_two`,
  `PadicInt.closedSubgroup_units_two_relIndex_eq_two_classification`.
- Section 3 (Dirichlet generators): `PadicInt.exists_level_topologicalClosure_zpowers_eq_of_isOpen`,
  `PadicInt.exists_level_intCast_topologicalClosure_zpowers_eq_of_isOpen`,
  `PadicInt.exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen`,
  `PadicInt.exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen_of_ne_two`,
  `PadicInt.exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen_of_neg_one_notMem`,
  `PadicInt.exists_prime_gt_topologicalClosure_zpowers_eq_unitsPrincipal_two`,
  `PadicInt.exists_prime_gt_topologicalClosure_zpowers_eq_dyadicTwistedSubgroup`.
-/

public section

namespace PadicInt

/-! ### 1. Odd-Prime Closed Subgroup Classification and Indices -/

section OddClosedSubgroups

variable {p : ℕ} [hp : Fact p.Prime]

private lemma mem_unitsPrincipal_of_pow_sub_one_mem {k : ℕ} (hk : 1 ≤ k) {v : ℤ_[p]ˣ}
    (hv1 : v ∈ TauCeti.unitsPrincipal p 1) (hvp : v ^ (p - 1) ∈ TauCeti.unitsPrincipal p k) :
    v ∈ TauCeti.unitsPrincipal p k := by
  have hpk : v ^ p ^ (k - 1) ∈ TauCeti.unitsPrincipal p k := by
    simpa [Nat.add_sub_cancel' hk] using TauCeti.pow_pow_mem_unitsPrincipal one_pos hv1 (k - 1)
  have hcop : Nat.Coprime (p - 1) (p ^ (k - 1)) :=
    ((Nat.coprime_self_sub_left hp.out.one_lt.le).mpr (Nat.coprime_one_left p)).pow_right (k - 1)
  have hbez := Nat.gcd_eq_gcd_ab (p - 1) (p ^ (k - 1))
  rw [hcop.gcd_eq_one] at hbez
  have hv_eq : v = (v ^ (p - 1)) ^ Nat.gcdA (p - 1) (p ^ (k - 1)) *
      (v ^ p ^ (k - 1)) ^ Nat.gcdB (p - 1) (p ^ (k - 1)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez,
      Int.natCast_one, zpow_one]
  rw [hv_eq]
  exact mul_mem (zpow_mem hvp _) (zpow_mem hpk _)

/-- For an odd prime $p$, every finite subgroup of $\mathbb{Z}_p^\times$ is contained in the
cyclic subgroup $\mu_{p-1}(\mathbb{Z}_p)$ of $(p - 1)$-st roots of unity. -/
theorem finite_subgroup_le_rootsOfUnity (hp2 : p ≠ 2) {G : Subgroup ℤ_[p]ˣ} [Finite G] :
    G ≤ rootsOfUnity (p - 1) ℤ_[p] := by
  intro u hu
  rw [← TauCeti.torsion_padicIntUnits_of_ne_two p hp2]
  exact G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨u, hu⟩ : G))

private lemma isOpen_sup_unitsPrincipal (F : Subgroup ℤ_[p]ˣ) (k : ℕ) :
    IsOpen ((F ⊔ TauCeti.unitsPrincipal p k : Subgroup ℤ_[p]ˣ) : Set ℤ_[p]ˣ) :=
  Subgroup.isOpen_mono le_sup_right (TauCeti.isOpen_unitsPrincipal p k)

/-- For any prime $p$, $F \le \mu_{p-1}(\mathbb{Z}_p)$, and $k \in \mathbb{N}$, the join
$F \sqcup U^{(k)}$ is closed in $\mathbb{Z}_p^\times$. -/
theorem isClosed_sup_unitsPrincipal (F : Subgroup ℤ_[p]ˣ) (k : ℕ) :
    IsClosed ((F ⊔ TauCeti.unitsPrincipal p k : Subgroup ℤ_[p]ˣ) : Set ℤ_[p]ˣ) :=
  (F ⊔ TauCeti.unitsPrincipal p k).isClosed_of_isOpen (isOpen_sup_unitsPrincipal F k)

/-- For an odd prime $p$, every closed subgroup $G \le \mathbb{Z}_p^\times$ splits as the join of
its root-of-unity part and its principal-unit part. -/
theorem closedSubgroup_eq_inf_rootsOfUnity_sup_inf_unitsPrincipal (hp2 : p ≠ 2)
    {G : Subgroup ℤ_[p]ˣ} (hG : IsClosed (G : Set ℤ_[p]ˣ)) :
    G = (G ⊓ rootsOfUnity (p - 1) ℤ_[p]) ⊔ (G ⊓ TauCeti.unitsPrincipal p 1) := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro u hu
  set ζ : rootsOfUnity (p - 1) ℤ_[p] := (TauCeti.padicIntUnitsEquivProd p u).1
  set v : TauCeti.unitsPrincipal p 1 := (TauCeti.padicIntUnitsEquivProd p u).2
  have huv : (ζ : ℤ_[p]ˣ) * (v : ℤ_[p]ˣ) = u := by
    have h := (TauCeti.padicIntUnitsEquivProd p).symm_apply_apply u
    rw [TauCeti.padicIntUnitsEquivProd_symm_apply] at h
    exact h
  have hζpow : (ζ : ℤ_[p]ˣ) ^ (p - 1) = 1 := (mem_rootsOfUnity (p - 1) (ζ : ℤ_[p]ˣ)).mp ζ.2
  have hvp_mem : (v : ℤ_[p]ˣ) ^ (p - 1) ∈ G ⊓ TauCeti.unitsPrincipal p 1 := by
    refine Subgroup.mem_inf.mpr ⟨?_, (TauCeti.unitsPrincipal p 1).pow_mem v.2 _⟩
    have hpow : u ^ (p - 1) = (v : ℤ_[p]ˣ) ^ (p - 1) := by
      rw [← huv, mul_pow, hζpow, one_mul]
    rw [← hpow]
    exact G.pow_mem hu (p - 1)
  have hv_mem : (v : ℤ_[p]ˣ) ∈ G ⊓ TauCeti.unitsPrincipal p 1 := by
    rcases eq_or_ne (G ⊓ TauCeti.unitsPrincipal p 1) ⊥ with hbot | hne
    · rw [hbot, Subgroup.mem_bot] at hvp_mem
      have hfin : IsOfFinOrder (v : ℤ_[p]ˣ) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt hp.out.one_lt, hvp_mem⟩
      have hv1 : (v : ℤ_[p]ˣ) = 1 := by
        by_contra h1
        exact TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal one_pos (fun h ↦ absurd h hp2)
          v.2 h1 hfin
      rw [hv1]
      exact one_mem _
    · obtain ⟨k, hk, hEq⟩ := TauCeti.exists_eq_unitsPrincipal_of_isClosed one_pos
        (fun h ↦ absurd h hp2) (hG.inter (TauCeti.isClosed_unitsPrincipal p 1)) inf_le_right hne
      rw [hEq] at hvp_mem ⊢
      exact mem_unitsPrincipal_of_pow_sub_one_mem hk v.2 hvp_mem
  have hζ_mem : (ζ : ℤ_[p]ˣ) ∈ G ⊓ rootsOfUnity (p - 1) ℤ_[p] := by
    refine Subgroup.mem_inf.mpr ⟨?_, ζ.2⟩
    have : (ζ : ℤ_[p]ˣ) = u * (v : ℤ_[p]ˣ)⁻¹ := eq_mul_inv_of_mul_eq huv
    rw [this]
    exact G.mul_mem hu (G.inv_mem hv_mem.1)
  rw [← huv]
  exact Subgroup.mul_mem_sup hζ_mem hv_mem

/-- Uniqueness of the Teichm\"uller--principal splitting: if $G = A \sqcup B$ with
$A \le \mu_{p-1}(\mathbb{Z}_p)$ and $B \le 1 + p\mathbb{Z}_p$, then $A$ and $B$ are uniquely
determined as the intersections of $G$ with $\mu_{p-1}(\mathbb{Z}_p)$ and $1 + p\mathbb{Z}_p$. -/
theorem closedSubgroup_splitting_unique {G A B : Subgroup ℤ_[p]ˣ}
    (hA : A ≤ rootsOfUnity (p - 1) ℤ_[p]) (hB : B ≤ TauCeti.unitsPrincipal p 1)
    (hG : G = A ⊔ B) :
    A = G ⊓ rootsOfUnity (p - 1) ℤ_[p] ∧ B = G ⊓ TauCeti.unitsPrincipal p 1 := by
  have hdisj : Disjoint (rootsOfUnity (p - 1) ℤ_[p]) (TauCeti.unitsPrincipal p 1) :=
    (TauCeti.isComplement'_rootsOfUnity_unitsPrincipal_one p).disjoint
  constructor
  · refine le_antisymm (le_inf (hG ▸ le_sup_left) hA) fun x hx ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp (hG ▸ hx.1)
    have hb1 : b = 1 := Subgroup.disjoint_def.mp hdisj
      (by
        have := (rootsOfUnity (p - 1) ℤ_[p]).mul_mem ((rootsOfUnity (p - 1) ℤ_[p]).inv_mem (hA ha))
          hx.2
        rwa [inv_mul_cancel_left] at this)
      (hB hb)
    rwa [hb1, mul_one]
  · refine le_antisymm (le_inf (hG ▸ le_sup_right) hB) fun x hx ↦ ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp (hG ▸ hx.1)
    have ha1 : a = 1 := Subgroup.disjoint_def.mp hdisj (hA ha)
      (by
        have := (TauCeti.unitsPrincipal p 1).mul_mem hx.2
          ((TauCeti.unitsPrincipal p 1).inv_mem (hB hb))
        rwa [mul_inv_cancel_right] at this)
    rwa [ha1, one_mul]

/-- Under `TauCeti.padicIntUnitsEquivProd p`, every closed subgroup $G$ of $\mathbb{Z}_p^\times$
(for $p \neq 2$) maps to the product of its root-of-unity and principal-unit components. -/
theorem closedSubgroup_map_padicIntUnitsEquivProd (hp2 : p ≠ 2) {G : Subgroup ℤ_[p]ˣ}
    (hG : IsClosed (G : Set ℤ_[p]ˣ)) :
    G.map (TauCeti.padicIntUnitsEquivProd p).toMonoidHom =
      ((G ⊓ rootsOfUnity (p - 1) ℤ_[p]).subgroupOf (rootsOfUnity (p - 1) ℤ_[p])).prod
        ((G ⊓ TauCeti.unitsPrincipal p 1).subgroupOf (TauCeti.unitsPrincipal p 1)) := by
  have hsplit := closedSubgroup_eq_inf_rootsOfUnity_sup_inf_unitsPrincipal hp2 hG
  ext ⟨ζ, v⟩
  rw [Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨u, hu, heq⟩
    have huv : (ζ : ℤ_[p]ˣ) * (v : ℤ_[p]ˣ) = u := by
      have hsymm := congrArg (TauCeti.padicIntUnitsEquivProd p).symm heq
      simpa using hsymm.symm
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp (hsplit ▸ hu)
    have hpair : (⟨a, ha.2⟩, ⟨b, hb.2⟩) = (ζ, v) := by
      apply (TauCeti.padicIntUnitsEquivProd p).symm.injective
      simpa [huv] using hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨ha, hb⟩
  · rintro ⟨hζ, hv⟩
    refine ⟨(ζ : ℤ_[p]ˣ) * (v : ℤ_[p]ˣ), hsplit ▸ Subgroup.mul_mem_sup hζ hv, ?_⟩
    simpa using (TauCeti.padicIntUnitsEquivProd p).apply_symm_apply (ζ, v)

/-- Classification of closed subgroups of $\mathbb{Z}_p^\times$ for an odd prime $p$: every closed
subgroup $G \le \mathbb{Z}_p^\times$ either lies in $\mu_{p-1}(\mathbb{Z}_p)$ (finite cyclic) or
splits uniquely as $(G \cap \mu_{p-1}(\mathbb{Z}_p)) \sqcup U^{(k)}$ for a unique $k \ge 1$. -/
theorem closedSubgroup_units_odd_classification (hp2 : p ≠ 2) {G : Subgroup ℤ_[p]ˣ}
    (hG : IsClosed (G : Set ℤ_[p]ˣ)) :
    G ≤ rootsOfUnity (p - 1) ℤ_[p] ∨
      ∃! k : ℕ, 1 ≤ k ∧ G = (G ⊓ rootsOfUnity (p - 1) ℤ_[p]) ⊔ TauCeti.unitsPrincipal p k := by
  have hsplit := closedSubgroup_eq_inf_rootsOfUnity_sup_inf_unitsPrincipal hp2 hG
  rcases eq_or_ne (G ⊓ TauCeti.unitsPrincipal p 1) ⊥ with hbot | hne
  · left
    rw [hsplit, hbot, sup_bot_eq]
    exact inf_le_right
  · right
    obtain ⟨k, hk, hEq⟩ := TauCeti.exists_eq_unitsPrincipal_of_isClosed one_pos
      (fun h ↦ absurd h hp2) (hG.inter (TauCeti.isClosed_unitsPrincipal p 1)) inf_le_right hne
    refine ⟨k, ⟨hk, by rw [← hEq]; exact hsplit⟩, ?_⟩
    rintro l ⟨hl, hGl⟩
    have huniq := (closedSubgroup_splitting_unique (inf_le_right)
      (TauCeti.unitsPrincipal_antitone p hl) hGl).2
    exact TauCeti.unitsPrincipal_injective hp2 (huniq.trans hEq)

private lemma topologicalClosure_zpowers_mul_eq_sup (hp2 : p ≠ 2)
    {ζ v : ℤ_[p]ˣ} (hζ : ζ ∈ rootsOfUnity (p - 1) ℤ_[p]) {k : ℕ} (hk : 1 ≤ k)
    (hv : v ∈ TauCeti.unitsPrincipal p k) (hv' : v ∉ TauCeti.unitsPrincipal p (k + 1)) :
    (Subgroup.zpowers (ζ * v)).topologicalClosure =
      Subgroup.zpowers ζ ⊔ TauCeti.unitsPrincipal p k := by
  refine le_antisymm ?_ ?_
  · exact Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr (Subgroup.mul_mem_sup (Subgroup.mem_zpowers ζ) hv))
      (isClosed_sup_unitsPrincipal _ _)
  · set H := (Subgroup.zpowers (ζ * v)).topologicalClosure
    have hζpow : ζ ^ (p - 1) = 1 := (mem_rootsOfUnity (p - 1) ζ).mp hζ
    have hvpow_mem : v ^ (p - 1) ∈ H := by
      have : (ζ * v) ^ (p - 1) = v ^ (p - 1) := by rw [mul_pow, hζpow, one_mul]
      rw [← this]
      exact Subgroup.le_topologicalClosure _ (Subgroup.npow_mem_zpowers (ζ * v) (p - 1))
    have hvpow_k : v ^ (p - 1) ∈ TauCeti.unitsPrincipal p k :=
      (TauCeti.unitsPrincipal p k).pow_mem hv (p - 1)
    have hvpow_not : v ^ (p - 1) ∉ TauCeti.unitsPrincipal p (k + 1) := fun h ↦
      hv' (mem_unitsPrincipal_of_pow_sub_one_mem (by omega)
        (TauCeti.unitsPrincipal_antitone p hk hv) h)
    have hUle : TauCeti.unitsPrincipal p k ≤ H := by
      rw [← TauCeti.topologicalClosure_zpowers_eq_unitsPrincipal hk (fun h ↦ absurd h hp2)
        hvpow_k hvpow_not]
      exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hvpow_mem)
        (Subgroup.isClosed_topologicalClosure _)
    have hζH : ζ ∈ H := by
      have h1 : ζ * v ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
      simpa using H.mul_mem h1 (H.inv_mem (hUle hv))
    exact sup_le (Subgroup.zpowers_le.mpr hζH) hUle

/-- For an odd prime $p$, every closed subgroup of $\mathbb{Z}_p^\times$ is procyclic. -/
theorem exists_topologicalClosure_zpowers_eq_of_isClosed_of_ne_two (hp2 : p ≠ 2)
    {G : Subgroup ℤ_[p]ˣ} (hG : IsClosed (G : Set ℤ_[p]ˣ)) :
    ∃ α : ℤ_[p]ˣ, (Subgroup.zpowers α).topologicalClosure = G := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  let F : Subgroup ℤ_[p]ˣ := G ⊓ rootsOfUnity (p - 1) ℤ_[p]
  have hcyc : IsCyclic F := by
    let e : F ≃* (F.subgroupOf (rootsOfUnity (p - 1) ℤ_[p])) :=
      (Subgroup.subgroupOfEquivOfLe inf_le_right).symm
    exact isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨⟨ζ, hζ⟩, hζgen⟩ := hcyc
  have hF : Subgroup.zpowers ζ = G ⊓ rootsOfUnity (p - 1) ℤ_[p] := by
    refine le_antisymm (Subgroup.zpowers_le.mpr hζ) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := hζgen ⟨x, hx⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  rcases closedSubgroup_units_odd_classification hp2 hG with hfin | ⟨k, ⟨hk, hGk⟩, -⟩
  · refine ⟨ζ, ?_⟩
    rw [show Subgroup.zpowers ζ = G by rw [hF, inf_eq_left.mpr hfin],
      hG.subgroup_topologicalClosure_eq]
  · obtain ⟨v, hv, hv'⟩ := TauCeti.exists_mem_unitsPrincipal_and_notMem_succ_of_pos p hk
    exact ⟨ζ * v, by rw [topologicalClosure_zpowers_mul_eq_sup hp2 hζ.2 hk hv hv', hF, ← hGk]⟩

/-- For an odd prime $p$, a closed subgroup $G \le \mathbb{Z}_p^\times$ is open if and only if
its principal-unit part $G \cap (1 + p\mathbb{Z}_p)$ is nontrivial. -/
theorem isOpen_iff_inf_unitsPrincipal_ne_bot_of_isClosed (hp2 : p ≠ 2)
    {G : Subgroup ℤ_[p]ˣ} (hG : IsClosed (G : Set ℤ_[p]ˣ)) :
    IsOpen (G : Set ℤ_[p]ˣ) ↔ G ⊓ TauCeti.unitsPrincipal p 1 ≠ ⊥ := by
  constructor
  · intro hopen hbot
    obtain ⟨f, hf⟩ := TauCeti.exists_unitsPrincipal_le_of_isOpen hopen
    have hle : TauCeti.unitsPrincipal p (max f 1) ≤ G ⊓ TauCeti.unitsPrincipal p 1 :=
      le_inf ((TauCeti.unitsPrincipal_antitone p (le_max_left f 1)).trans hf)
        (TauCeti.unitsPrincipal_antitone p (le_max_right f 1))
    exact TauCeti.unitsPrincipal_ne_bot p (max f 1) (le_bot_iff.mp (hbot ▸ hle))
  · intro hne
    obtain ⟨k, -, hEq⟩ := TauCeti.exists_eq_unitsPrincipal_of_isClosed one_pos
      (fun h ↦ absurd h hp2) (hG.inter (TauCeti.isClosed_unitsPrincipal p 1)) inf_le_right hne
    exact Subgroup.isOpen_mono (hEq ▸ inf_le_left) (TauCeti.isOpen_unitsPrincipal p k)

private lemma relIndex_unitsPrincipal_sup_rootsOfUnity {F : Subgroup ℤ_[p]ˣ}
    (hF : F ≤ rootsOfUnity (p - 1) ℤ_[p]) {k : ℕ} (hk : 1 ≤ k) :
    (TauCeti.unitsPrincipal p k).relIndex (F ⊔ TauCeti.unitsPrincipal p k) = Nat.card F := by
  have hdisj : Disjoint F (TauCeti.unitsPrincipal p k) :=
    (TauCeti.isComplement'_rootsOfUnity_unitsPrincipal_one p).disjoint.mono hF
      (TauCeti.unitsPrincipal_antitone p hk)
  let G := F ⊔ TauCeti.unitsPrincipal p k
  let φ : F →* G ⧸ (TauCeti.unitsPrincipal p k).subgroupOf G :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_left)
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_one φ).mpr fun a ha ↦ Subtype.ext ?_, fun q ↦ ?_⟩
    · dsimp only [φ] at ha
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf] at ha
      exact Subgroup.disjoint_def.mp hdisj a.2 ha
    · obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hg
      refine ⟨⟨a, ha⟩, ?_⟩
      change (QuotientGroup.mk (⟨a, Subgroup.mem_sup_left ha⟩ : G) :
          G ⧸ (TauCeti.unitsPrincipal p k).subgroupOf G) =
        QuotientGroup.mk (⟨a * b, Subgroup.mul_mem_sup ha hb⟩ : G)
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa using hb
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

private lemma finite_rootsOfUnity_padicInt : Finite (rootsOfUnity (p - 1) ℤ_[p]) :=
  Nat.finite_of_card_ne_zero (by
    rw [TauCeti.card_rootsOfUnity_padicInt p]
    exact Nat.sub_ne_zero_of_lt hp.out.one_lt)

/-- For any prime $p$, $F \le \mu_{p-1}(\mathbb{Z}_p)$, and $k \ge 1$, the index of
$F \sqcup U^{(k)}$ in $\mathbb{Z}_p^\times$ is $((p - 1) / |F|) \cdot p^{k - 1}$. -/
theorem index_sup_unitsPrincipal {F : Subgroup ℤ_[p]ˣ}
    (hF : F ≤ rootsOfUnity (p - 1) ℤ_[p]) {k : ℕ} (hk : 1 ≤ k) :
    (F ⊔ TauCeti.unitsPrincipal p k).index = ((p - 1) / Nat.card F) * p ^ (k - 1) := by
  have hmul := Subgroup.relIndex_mul_index (le_sup_right : TauCeti.unitsPrincipal p k ≤ F ⊔ _)
  rw [relIndex_unitsPrincipal_sup_rootsOfUnity hF hk,
    TauCeti.index_unitsPrincipal_of_pos p hk] at hmul
  have := finite_rootsOfUnity_padicInt (p := p)
  have : Finite F := Finite.of_injective (Subgroup.inclusion hF) (Subgroup.inclusion_injective hF)
  have hdvd : Nat.card F ∣ p - 1 := by
    rw [← TauCeti.card_rootsOfUnity_padicInt p]
    simpa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hF).toEquiv] using
      Subgroup.card_subgroup_dvd_card (F.subgroupOf (rootsOfUnity (p - 1) ℤ_[p]))
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := F))
  rw [hmul, ← mul_assoc, Nat.mul_div_cancel' hdvd, mul_comm]

/-- For any prime $p$ and open closed subgroups $F_1 \sqcup U^{(k_1)} \le F_2 \sqcup U^{(k_2)}$
with $F_1 \le F_2 \le \mu_{p-1}(\mathbb{Z}_p)$ and $1 \le k_2 \le k_1$, the relative index is
$(|F_2| / |F_1|) \cdot p^{k_1 - k_2}$. -/
theorem relIndex_sup_unitsPrincipal {F₁ F₂ : Subgroup ℤ_[p]ˣ}
    (hF₁₂ : F₁ ≤ F₂) (hF₂ : F₂ ≤ rootsOfUnity (p - 1) ℤ_[p]) {k₁ k₂ : ℕ}
    (hk₂ : 1 ≤ k₂) (hk : k₂ ≤ k₁) :
    (F₁ ⊔ TauCeti.unitsPrincipal p k₁).relIndex (F₂ ⊔ TauCeti.unitsPrincipal p k₂) =
      (Nat.card F₂ / Nat.card F₁) * p ^ (k₁ - k₂) := by
  have hmul := Subgroup.relIndex_mul_index
    (sup_le_sup hF₁₂ (TauCeti.unitsPrincipal_antitone p hk))
  rw [index_sup_unitsPrincipal (hF₁₂.trans hF₂) (hk₂.trans hk),
    index_sup_unitsPrincipal hF₂ hk₂] at hmul
  have := finite_rootsOfUnity_padicInt (p := p)
  have : Finite F₂ :=
    Finite.of_injective (Subgroup.inclusion hF₂) (Subgroup.inclusion_injective hF₂)
  have : Finite F₁ :=
    Finite.of_injective (Subgroup.inclusion hF₁₂) (Subgroup.inclusion_injective hF₁₂)
  have hdvd₁₂ : Nat.card F₁ ∣ Nat.card F₂ := by
    simpa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hF₁₂).toEquiv] using
      Subgroup.card_subgroup_dvd_card (F₁.subgroupOf F₂)
  have hdvd₂ : Nat.card F₂ ∣ p - 1 := by
    rw [← TauCeti.card_rootsOfUnity_padicInt p]
    simpa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hF₂).toEquiv] using
      Subgroup.card_subgroup_dvd_card (F₂.subgroupOf (rootsOfUnity (p - 1) ℤ_[p]))
  have hidx₂_pos : 0 < ((p - 1) / Nat.card F₂) * p ^ (k₂ - 1) :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) hdvd₂) Nat.card_pos)
      (pow_pos hp.out.pos _)
  apply Nat.eq_of_mul_eq_mul_right hidx₂_pos
  rw [hmul]
  have hdiv : (Nat.card F₂ / Nat.card F₁) * ((p - 1) / Nat.card F₂) = (p - 1) / Nat.card F₁ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := F₁))
    rw [Nat.mul_div_cancel' (hdvd₁₂.trans hdvd₂), ← mul_assoc, Nat.mul_div_cancel' hdvd₁₂,
      Nat.mul_div_cancel' hdvd₂]
  calc
    ((p - 1) / Nat.card F₁) * p ^ (k₁ - 1)
        = (Nat.card F₂ / Nat.card F₁) * ((p - 1) / Nat.card F₂) *
            (p ^ (k₁ - k₂) * p ^ (k₂ - 1)) := by
          rw [hdiv, ← pow_add, show k₁ - k₂ + (k₂ - 1) = k₁ - 1 by omega]
    _ = (Nat.card F₂ / Nat.card F₁) * p ^ (k₁ - k₂) *
          (((p - 1) / Nat.card F₂) * p ^ (k₂ - 1)) := by ring

/-- For finite subgroups $G_1 \le G_2 \le \mu_{p-1}(\mathbb{Z}_p)$, the relative index is
$|G_2| / |G_1|$. -/
theorem relIndex_of_le_rootsOfUnity {G₁ G₂ : Subgroup ℤ_[p]ˣ}
    (h₁₂ : G₁ ≤ G₂) (h₂ : G₂ ≤ rootsOfUnity (p - 1) ℤ_[p]) :
    G₁.relIndex G₂ = Nat.card G₂ / Nat.card G₁ := by
  have := finite_rootsOfUnity_padicInt (p := p)
  have : Finite G₂ := Finite.of_injective (Subgroup.inclusion h₂) (Subgroup.inclusion_injective h₂)
  have : Finite G₁ :=
    Finite.of_injective (Subgroup.inclusion h₁₂) (Subgroup.inclusion_injective h₁₂)
  have hcard := Subgroup.relIndex_mul_card (H := G₁) (K := G₂)
  rw [inf_eq_left.mpr h₁₂] at hcard
  exact Nat.eq_div_of_mul_eq_left (Nat.card_pos (α := G₁)).ne' hcard

end OddClosedSubgroups

/-! ### 2. Complete Dyadic Closed-Subgroup Lattice ($p = 2$) -/

section DyadicLattice

/-- The dyadic principal unit $1 + 2^k \in \mathbb{Z}_2^\times$ for $k \ge 1$ (and $1$ at $k = 0$).
For $k \ge 2$, it topologically generates $U^{(k)} = 1 + 2^k \mathbb{Z}_2$. -/
noncomputable def oneAddTwoPowUnit (k : ℕ) : ℤ_[2]ˣ :=
  if h : 1 ≤ k then
    (PadicInt.isUnit_one_add_of_dvd (dvd_pow_self (2 : ℤ_[2]) (n := k) (by omega))).unit
  else 1

@[simp, grind =]
theorem coe_oneAddTwoPowUnit {k : ℕ} (hk : 1 ≤ k) :
    (oneAddTwoPowUnit k : ℤ_[2]) = 1 + (2 : ℤ_[2]) ^ k := by
  rw [oneAddTwoPowUnit, dite_eq_left hk, IsUnit.unit_spec]

theorem oneAddTwoPowUnit_mem_unitsPrincipal {k : ℕ} (hk : 1 ≤ k) :
    oneAddTwoPowUnit k ∈ TauCeti.unitsPrincipal 2 k := by
  rw [TauCeti.mem_unitsPrincipal_iff, coe_oneAddTwoPowUnit hk, add_sub_cancel_left]
  exact dvd_rfl

theorem oneAddTwoPowUnit_notMem_unitsPrincipal_succ {k : ℕ} (hk : 1 ≤ k) :
    oneAddTwoPowUnit k ∉ TauCeti.unitsPrincipal 2 (k + 1) := by
  rw [TauCeti.mem_unitsPrincipal_iff, coe_oneAddTwoPowUnit hk, add_sub_cancel_left,
    Nat.cast_ofNat, pow_dvd_pow_iff (by norm_num : (2 : ℤ_[2]) ≠ 0) PadicInt.p_nonunit]
  omega

/-- For $k \ge 2$, the principal unit group $U^{(k)} = 1 + 2^k \mathbb{Z}_2$ is topologically
generated by $1 + 2^k$. -/
theorem topologicalClosure_zpowers_oneAddTwoPowUnit {k : ℕ} (hk : 2 ≤ k) :
    (Subgroup.zpowers (oneAddTwoPowUnit k)).topologicalClosure = TauCeti.unitsPrincipal 2 k :=
  TauCeti.topologicalClosure_zpowers_eq_unitsPrincipal (by omega) (fun _ ↦ hk)
    (oneAddTwoPowUnit_mem_unitsPrincipal (by omega))
    (oneAddTwoPowUnit_notMem_unitsPrincipal_succ (by omega))

/-- The dyadic twisted unit $2^k - 1 \in \mathbb{Z}_2^\times$ for $k \ge 1$ (and $1$ at $k = 0$),
so that `dyadicTwistedUnit 2 = 3` and `dyadicTwistedUnit 3 = 7`. -/
noncomputable def dyadicTwistedUnit (k : ℕ) : ℤ_[2]ˣ :=
  if h : 1 ≤ k then
    -(PadicInt.isUnit_one_add_of_dvd
        (dvd_neg.mpr (dvd_pow_self (2 : ℤ_[2]) (n := k) (by omega)))).unit
  else 1

@[simp, grind =]
theorem coe_dyadicTwistedUnit {k : ℕ} (hk : 1 ≤ k) :
    (dyadicTwistedUnit k : ℤ_[2]) = (2 : ℤ_[2]) ^ k - 1 := by
  rw [dyadicTwistedUnit, dite_eq_left hk, Units.val_neg, IsUnit.unit_spec]
  ring

theorem coe_dyadicTwistedUnit_eq_neg_one_add {k : ℕ} (hk : 1 ≤ k) :
    (dyadicTwistedUnit k : ℤ_[2]) = -1 + (2 : ℤ_[2]) ^ k := by
  rw [coe_dyadicTwistedUnit hk]; ring

theorem coe_dyadicTwistedUnit_two : (dyadicTwistedUnit 2 : ℤ_[2]) = 3 := by
  rw [coe_dyadicTwistedUnit (by omega)]; norm_num

theorem coe_dyadicTwistedUnit_three : (dyadicTwistedUnit 3 : ℤ_[2]) = 7 := by
  rw [coe_dyadicTwistedUnit (by omega)]; norm_num

theorem neg_dyadicTwistedUnit_mem_unitsPrincipal {k : ℕ} (hk : 1 ≤ k) :
    -dyadicTwistedUnit k ∈ TauCeti.unitsPrincipal 2 k :=
  TauCeti.neg_mem_unitsPrincipal_two_of_val_eq (coe_dyadicTwistedUnit_eq_neg_one_add hk)

theorem neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ {k : ℕ} (hk : 1 ≤ k) :
    -dyadicTwistedUnit k ∉ TauCeti.unitsPrincipal 2 (k + 1) :=
  TauCeti.neg_notMem_unitsPrincipal_two_succ_of_val_eq (coe_dyadicTwistedUnit_eq_neg_one_add hk)

/-- The dyadic twisted closed subgroup $U^{[k]} = \overline{\langle 2^k - 1 \rangle} \le
\mathbb{Z}_2^\times$. For $k \ge 2$, it is open of index $2^{k-1}$, meets $1 + 4\mathbb{Z}_2$ in
$1 + 2^{k+1}\mathbb{Z}_2$, and does not contain $-1$. -/
noncomputable def dyadicTwistedSubgroup (k : ℕ) : Subgroup ℤ_[2]ˣ :=
  (Subgroup.zpowers (dyadicTwistedUnit k)).topologicalClosure

theorem dyadicTwistedSubgroup_def (k : ℕ) :
    dyadicTwistedSubgroup k = (Subgroup.zpowers (dyadicTwistedUnit k)).topologicalClosure := by
  rw [dyadicTwistedSubgroup]

theorem isClosed_dyadicTwistedSubgroup (k : ℕ) :
    IsClosed (dyadicTwistedSubgroup k : Set ℤ_[2]ˣ) :=
  Subgroup.isClosed_topologicalClosure _

/-- For $k \ge 2$, the even part of $U^{[k]}$ is $U^{(k+1)} = 1 + 2^{k+1}\mathbb{Z}_2$. -/
theorem dyadicTwistedSubgroup_inf_unitsPrincipal_two {k : ℕ} (hk : 2 ≤ k) :
    dyadicTwistedSubgroup k ⊓ TauCeti.unitsPrincipal 2 2 = TauCeti.unitsPrincipal 2 (k + 1) :=
  TauCeti.topologicalClosure_zpowers_inf_unitsPrincipal_two_of_val_eq hk
    (coe_dyadicTwistedUnit_eq_neg_one_add (by omega))

/-- For $k \ge 2$, $U^{(k+1)} \le U^{[k]}$. -/
theorem unitsPrincipal_succ_le_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.unitsPrincipal 2 (k + 1) ≤ dyadicTwistedSubgroup k :=
  TauCeti.unitsPrincipal_succ_le_topologicalClosure_zpowers_two hk
    (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
    (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))

theorem isOpen_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k) :
    IsOpen (dyadicTwistedSubgroup k : Set ℤ_[2]ˣ) :=
  Subgroup.isOpen_mono (unitsPrincipal_succ_le_dyadicTwistedSubgroup hk)
    (TauCeti.isOpen_unitsPrincipal 2 (k + 1))

/-- For $k \ge 2$, $[\mathbb{Z}_2^\times : U^{[k]}] = 2^{k - 1}$. -/
theorem index_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k) :
    (dyadicTwistedSubgroup k).index = 2 ^ (k - 1) :=
  TauCeti.index_topologicalClosure_zpowers_two hk
    (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
    (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))

/-- For $k \ge 2$, $-1 \notin U^{[k]}$. -/
theorem neg_one_notMem_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k) :
    (-1 : ℤ_[2]ˣ) ∉ dyadicTwistedSubgroup k :=
  TauCeti.neg_one_notMem_topologicalClosure_zpowers_two
    (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
    (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))

/-- For $k \ge 2$, $U^{[k]} \le V^{(k)} = \{\pm 1\} \times U^{(k)}$. -/
theorem dyadicTwistedSubgroup_le_unitsPlusMinus {k : ℕ} (hk : 2 ≤ k) :
    dyadicTwistedSubgroup k ≤ TauCeti.unitsPlusMinus k :=
  Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr (TauCeti.mem_unitsPlusMinus_iff.mpr
      (Or.inr (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega)))))
    (TauCeti.isClosed_unitsPlusMinus k)

/-- For $k \ge 2$, adjoining $-1$ to the twisted subgroup $U^{[k]}$ yields $V^{(k)}$:
$V^{(k)} = U^{[k]} \sqcup \{\pm 1\}$. -/
theorem unitsPlusMinus_eq_dyadicTwistedSubgroup_sup_neg_one {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.unitsPlusMinus k = dyadicTwistedSubgroup k ⊔ Subgroup.zpowers (-1) := by
  refine le_antisymm ?_
    (sup_le (dyadicTwistedSubgroup_le_unitsPlusMinus hk)
      (Subgroup.zpowers_le.mpr (TauCeti.neg_one_mem_unitsPlusMinus k)))
  set H : Subgroup ℤ_[2]ˣ := dyadicTwistedSubgroup k ⊔ Subgroup.zpowers (-1)
  have hclosed : IsClosed (H : Set ℤ_[2]ˣ) :=
    H.isClosed_of_isOpen (Subgroup.isOpen_mono le_sup_left (isOpen_dyadicTwistedSubgroup hk))
  have hgen_mem : dyadicTwistedUnit k ∈ dyadicTwistedSubgroup k :=
    Subgroup.le_topologicalClosure (Subgroup.zpowers (dyadicTwistedUnit k))
      (Subgroup.mem_zpowers (dyadicTwistedUnit k))
  have hneg_gen : -dyadicTwistedUnit k ∈ H := by
    rw [← neg_one_mul]
    exact H.mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers (-1)))
      (Subgroup.mem_sup_left hgen_mem)
  have hU : TauCeti.unitsPrincipal 2 k ≤ H := by
    rw [← TauCeti.topologicalClosure_zpowers_eq_unitsPrincipal (by omega) (fun _ ↦ hk)
      (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
      (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))]
    exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hneg_gen) hclosed
  exact TauCeti.unitsPlusMinus_le_iff.mpr ⟨hU, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩

/-- The level $k \ge 2$ of `dyadicTwistedSubgroup k` is uniquely determined by the subgroup. -/
theorem dyadicTwistedSubgroup_inj {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    dyadicTwistedSubgroup k = dyadicTwistedSubgroup l ↔ k = l :=
  TauCeti.topologicalClosure_zpowers_two_eq_iff hk hl
    (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
    (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))
    (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
    (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))

/-- Complete classification of all closed subgroups of $\mathbb{Z}_2^\times$ in terms of the five
canonical families $\perp$, $\{\pm 1\}$, $U^{(k)}$, $V^{(k)}$, and $U^{[k]}$ ($k \ge 2$). -/
theorem closedSubgroup_units_two_eq {A : Subgroup ℤ_[2]ˣ} (hA : IsClosed (A : Set ℤ_[2]ˣ)) :
    A = ⊥ ∨
      A = Subgroup.zpowers (-1 : ℤ_[2]ˣ) ∨
      (∃ k : ℕ, 2 ≤ k ∧ A = TauCeti.unitsPrincipal 2 k) ∨
      (∃ k : ℕ, 2 ≤ k ∧ A = TauCeti.unitsPlusMinus k) ∨
      (∃ k : ℕ, 2 ≤ k ∧ A = dyadicTwistedSubgroup k) := by
  rcases eq_or_ne A ⊥ with rfl | hne
  · exact Or.inl rfl
  rcases TauCeti.closedSubgroup_units_two_classification hA hne with
    ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | ⟨k, u, hk, hu, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk,
      (TauCeti.topologicalClosure_zpowers_two_eq_iff hk hk
        (TauCeti.neg_mem_unitsPrincipal_two_of_val_eq hu)
        (TauCeti.neg_notMem_unitsPrincipal_two_succ_of_val_eq hu)
        (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
        (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))).mpr rfl⟩)))

/-! #### Index-$2$ Lattice Edges in $\mathbb{Z}_2^\times$ (Cases I--VI) -/

private lemma relIndex_unitsPrincipal_two_succ {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.unitsPrincipal 2 (k + 1)).relIndex (TauCeti.unitsPrincipal 2 k) = 2 := by
  simpa only [pow_one] using TauCeti.relIndex_unitsPrincipal 2 (by omega : 0 < k) 1

/-- Case II: $[V^{(k)} : U^{(k)}] = 2$ for $k \ge 2$. -/
theorem relIndex_unitsPrincipal_two_unitsPlusMinus {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.unitsPrincipal 2 k).relIndex (TauCeti.unitsPlusMinus k) = 2 :=
  TauCeti.relIndex_unitsPrincipal_unitsPlusMinus hk

/-- Case III: $[V^{(k)} : V^{(k+1)}] = 2$ for $k \ge 2$. -/
theorem relIndex_unitsPlusMinus_succ {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.unitsPlusMinus (k + 1)).relIndex (TauCeti.unitsPlusMinus k) = 2 := by
  have hmul := Subgroup.relIndex_mul_index
    (TauCeti.unitsPlusMinus_antitone (show k ≤ k + 1 by omega))
  rw [TauCeti.index_unitsPlusMinus (f := k + 1) (by omega), TauCeti.index_unitsPlusMinus hk] at hmul
  apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (k - 2))
  rw [hmul, ← pow_succ']
  congr 1; omega

/-- Case IV: $[V^{(k)} : U^{[k]}] = 2$ for $k \ge 2$. -/
theorem relIndex_dyadicTwistedSubgroup_unitsPlusMinus {k : ℕ} (hk : 2 ≤ k) :
    (dyadicTwistedSubgroup k).relIndex (TauCeti.unitsPlusMinus k) = 2 := by
  have hmul := Subgroup.relIndex_mul_index (dyadicTwistedSubgroup_le_unitsPlusMinus hk)
  rw [index_dyadicTwistedSubgroup hk, TauCeti.index_unitsPlusMinus hk] at hmul
  apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (k - 2))
  rw [hmul, ← pow_succ']
  congr 1; omega

/-- Case V: $[U^{[k]} : U^{(k+1)}] = 2$ for $k \ge 2$. -/
theorem relIndex_unitsPrincipal_succ_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.unitsPrincipal 2 (k + 1)).relIndex (dyadicTwistedSubgroup k) = 2 :=
  TauCeti.relIndex_unitsPrincipal_succ_topologicalClosure_zpowers_two hk
    (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
    (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))

/-- Case VI: $[\{\pm 1\} : \{1\}] = 2$. -/
theorem relIndex_bot_zpowers_neg_one_two :
    (⊥ : Subgroup ℤ_[2]ˣ).relIndex (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) = 2 := by
  have hcard := Subgroup.relIndex_mul_card (H := (⊥ : Subgroup ℤ_[2]ˣ))
    (K := Subgroup.zpowers (-1 : ℤ_[2]ˣ))
  rw [bot_inf_eq, Subgroup.card_bot, mul_one, Nat.card_zpowers,
    orderOf_eq_prime (by simp : (-1 : ℤ_[2]ˣ) ^ 2 = 1)
      (ne_of_apply_ne Units.val (by norm_num))] at hcard
  exact hcard

private lemma finite_zpowers_neg_one_two : Finite (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩).finite_zpowers

private lemma index_eq_zero_of_finite_two {K : Subgroup ℤ_[2]ˣ} [Finite K] : K.index = 0 := by
  by_contra hne
  have : K.FiniteIndex := ⟨hne⟩
  have : Finite (ℤ_[2]ˣ ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite ℤ_[2]ˣ :=
    Finite.of_equiv ((ℤ_[2]ˣ ⧸ K) × K) Subgroup.groupEquivQuotientProdSubgroup.symm
  exact not_finite_iff_infinite.mpr (TauCeti.infinite_unitsPrincipal 2 0).to_subtype
    (Finite.of_injective _ Subtype.val_injective)

private lemma eq_of_pow_two_mul_eq_pow_two {a b : ℕ} (h : 2 * 2 ^ a = 2 ^ b) : b = a + 1 := by
  rw [← pow_succ'] at h
  exact (Nat.pow_right_injective (by omega : 2 ≤ 2) h).symm

/-- Completeness of the index-$2$ edges in the dyadic closed-subgroup lattice: every inclusion
$H_1 \le H_2$ of closed subgroups of $\mathbb{Z}_2^\times$ with $[H_2 : H_1] = 2$ belongs to one
of Cases I--VI. -/
theorem closedSubgroup_units_two_relIndex_eq_two_classification {H₁ H₂ : Subgroup ℤ_[2]ˣ}
    (hH₁ : IsClosed (H₁ : Set ℤ_[2]ˣ)) (hH₂ : IsClosed (H₂ : Set ℤ_[2]ˣ))
    (hle : H₁ ≤ H₂) (hidx : H₁.relIndex H₂ = 2) :
    (∃ k : ℕ, 2 ≤ k ∧ H₁ = TauCeti.unitsPrincipal 2 (k + 1) ∧ H₂ = TauCeti.unitsPrincipal 2 k) ∨
      (∃ k : ℕ, 2 ≤ k ∧ H₁ = TauCeti.unitsPrincipal 2 k ∧ H₂ = TauCeti.unitsPlusMinus k) ∨
      (∃ k : ℕ, 2 ≤ k ∧ H₁ = TauCeti.unitsPlusMinus (k + 1) ∧ H₂ = TauCeti.unitsPlusMinus k) ∨
      (∃ k : ℕ, 2 ≤ k ∧ H₁ = dyadicTwistedSubgroup k ∧ H₂ = TauCeti.unitsPlusMinus k) ∨
      (∃ k : ℕ, 2 ≤ k ∧ H₁ = TauCeti.unitsPrincipal 2 (k + 1) ∧ H₂ = dyadicTwistedSubgroup k) ∨
      (H₁ = ⊥ ∧ H₂ = Subgroup.zpowers (-1 : ℤ_[2]ˣ)) := by
  have hmul := Subgroup.relIndex_mul_index hle
  rw [hidx] at hmul
  have := finite_zpowers_neg_one_two
  rcases closedSubgroup_units_two_eq hH₂ with
    rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [Subgroup.relIndex_bot_right] at hidx; omega
  · rcases closedSubgroup_units_two_eq hH₁ with
      rfl | rfl | ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, hl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · rw [Subgroup.relIndex_self] at hidx; omega
    · exact (TauCeti.infinite_unitsPrincipal 2 l ((Set.toFinite _).subset hle)).elim
    · exact (TauCeti.infinite_unitsPrincipal 2 l
        ((Set.toFinite _).subset ((TauCeti.unitsPrincipal_le_unitsPlusMinus l).trans hle))).elim
    · exact (TauCeti.infinite_unitsPrincipal 2 (l + 1)
        ((Set.toFinite _).subset
          ((unitsPrincipal_succ_le_dyadicTwistedSubgroup hl).trans hle))).elim
  · rw [TauCeti.index_unitsPrincipal_two] at hmul
    rcases closedSubgroup_units_two_eq hH₁ with
      rfl | rfl | ⟨l, hl, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [index_eq_zero_of_finite_two] at hmul; exact absurd hmul (by positivity)
    · rw [index_eq_zero_of_finite_two] at hmul; exact absurd hmul (by positivity)
    · rw [TauCeti.index_unitsPrincipal_two] at hmul
      have hlk : l = k + 1 := by have := eq_of_pow_two_mul_eq_pow_two hmul; omega
      exact Or.inl ⟨k, hk, hlk ▸ rfl, rfl⟩
    · exact absurd (TauCeti.neg_one_mem_unitsPrincipal_two_iff.mp
        (hle (TauCeti.neg_one_mem_unitsPlusMinus l))) (by omega)
    · exact (TauCeti.notMem_unitsPrincipal_two_of_neg_mem le_rfl
        (TauCeti.unitsPrincipal_antitone 2 hl (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega)))
        (TauCeti.unitsPrincipal_antitone 2 hk
          (hle (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))))).elim
  · rw [TauCeti.index_unitsPlusMinus hk] at hmul
    rcases closedSubgroup_units_two_eq hH₁ with
      rfl | rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [index_eq_zero_of_finite_two] at hmul; exact absurd hmul (by positivity)
    · rw [index_eq_zero_of_finite_two] at hmul; exact absurd hmul (by positivity)
    · rw [TauCeti.index_unitsPrincipal_two] at hmul
      have hlk : l = k := by have := eq_of_pow_two_mul_eq_pow_two hmul; omega
      exact Or.inr (Or.inl ⟨k, hk, hlk ▸ rfl, rfl⟩)
    · rw [TauCeti.index_unitsPlusMinus hl] at hmul
      have hlk : l = k + 1 := by have := eq_of_pow_two_mul_eq_pow_two hmul; omega
      exact Or.inr (Or.inr (Or.inl ⟨k, hk, hlk ▸ rfl, rfl⟩))
    · rw [index_dyadicTwistedSubgroup hl] at hmul
      have hlk : l = k := by have := eq_of_pow_two_mul_eq_pow_two hmul; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hlk ▸ rfl, rfl⟩)))
  · rw [index_dyadicTwistedSubgroup hk] at hmul
    rcases closedSubgroup_units_two_eq hH₁ with
      rfl | rfl | ⟨l, hl, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [index_eq_zero_of_finite_two] at hmul; exact absurd hmul (by positivity)
    · rw [index_eq_zero_of_finite_two] at hmul; exact absurd hmul (by positivity)
    · rw [TauCeti.index_unitsPrincipal_two] at hmul
      have hlk : l = k + 1 := by have := eq_of_pow_two_mul_eq_pow_two hmul; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hlk ▸ rfl, rfl⟩))))
    · exact (neg_one_notMem_dyadicTwistedSubgroup hk
        (hle (TauCeti.neg_one_mem_unitsPlusMinus l))).elim
    · rw [index_dyadicTwistedSubgroup hl] at hmul
      have hlk : l = k + 1 := by have := eq_of_pow_two_mul_eq_pow_two hmul; omega
      subst hlk
      have hgen : dyadicTwistedUnit (k + 1) ∈ dyadicTwistedSubgroup k :=
        hle (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
      have hnot2 : dyadicTwistedUnit (k + 1) ∉ TauCeti.unitsPrincipal 2 2 :=
        TauCeti.notMem_unitsPrincipal_two_of_neg_mem le_rfl
          (TauCeti.unitsPrincipal_antitone 2 (by omega)
            (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega)))
      exact ((TauCeti.neg_mem_unitsPrincipal_and_notMem_succ_of_mem_topologicalClosure_zpowers_two
        (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
        (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega)) hgen hnot2).2
        (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))).elim

end DyadicLattice

/-! ### 3. Dirichlet Prime Topological Generators for Open Procyclic Subgroups -/

section DirichletGenerators

variable {p : ℕ} [hp : Fact p.Prime]

private lemma mul_inv_mem_unitsPrincipal_of_toZModPow_eq {n : ℕ} {α β : ℤ_[p]ˣ}
    (h : toZModPow n (β : ℤ_[p]) = toZModPow n (α : ℤ_[p])) :
    β * α⁻¹ ∈ TauCeti.unitsPrincipal p n := by
  rw [TauCeti.mem_unitsPrincipal_iff_toZModPow, Units.val_mul, map_mul, h, ← map_mul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

/-- An integer coprime to $p$ maps to a unit of $\mathbb{Z}_p$. -/
theorem isUnit_intCast_of_isCoprime {q : ℤ} (hq : IsCoprime q (p : ℤ)) :
    IsUnit (q : ℤ_[p]) := by
  rw [PadicInt.isUnit_intCast_iff]
  intro hdvd
  obtain ⟨a, b, hab⟩ := hq
  have hp1 : (p : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hdvd a) (dvd_mul_of_dvd_right dvd_rfl b)
  exact hp.out.not_isUnit (isUnit_of_dvd_one (Int.ofNat_dvd.mp hp1))

/-- Congruence stability of topological generators: if $G = \overline{\langle \alpha \rangle}$ is an
open procyclic subgroup of $\mathbb{Z}_p^\times$, then there exists $N \ge 1$ such that every unit
$\beta \in \mathbb{Z}_p^\times$ satisfying $\beta \equiv \alpha \pmod{p^N}$ topologically generates
$G$. -/
theorem exists_level_topologicalClosure_zpowers_eq_of_isOpen {α : ℤ_[p]ˣ}
    (hopen : IsOpen ((Subgroup.zpowers α).topologicalClosure : Set ℤ_[p]ˣ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ β : ℤ_[p]ˣ, toZModPow N (β : ℤ_[p]) = toZModPow N (α : ℤ_[p]) →
        (Subgroup.zpowers β).topologicalClosure = (Subgroup.zpowers α).topologicalClosure := by
  set G := (Subgroup.zpowers α).topologicalClosure
  have hclosed : IsClosed (G : Set ℤ_[p]ˣ) := Subgroup.isClosed_topologicalClosure _
  by_cases hp2 : p = 2
  · subst hp2
    have hne : G ≠ ⊥ := by
      intro hbot
      obtain ⟨f, hf⟩ := TauCeti.exists_unitsPrincipal_le_of_isOpen hopen
      exact TauCeti.unitsPrincipal_ne_bot 2 f (le_bot_iff.mp (hbot ▸ hf))
    rcases closedSubgroup_units_two_eq hclosed with
      hbot | hpm | ⟨k, hk, hGk⟩ | ⟨k, hk, hGk⟩ | ⟨k, hk, hGk⟩
    · exact absurd hbot hne
    · obtain ⟨f, hf⟩ := TauCeti.exists_unitsPrincipal_le_of_isOpen hopen
      have := finite_zpowers_neg_one_two
      exact (TauCeti.infinite_unitsPrincipal 2 f ((Set.toFinite _).subset (hpm ▸ hf))).elim
    · refine ⟨k + 1, by omega, fun β hβ ↦ ?_⟩
      have hα_mem : α ∈ TauCeti.unitsPrincipal 2 k :=
        hGk ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers α)
      have hα_not : α ∉ TauCeti.unitsPrincipal 2 (k + 1) := fun hmem ↦ by
        have hle : TauCeti.unitsPrincipal 2 k ≤ TauCeti.unitsPrincipal 2 (k + 1) :=
          hGk ▸ Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hmem)
            (TauCeti.isClosed_unitsPrincipal 2 (k + 1))
        have hEq := (TauCeti.unitsPrincipal_inj (p := 2) (by omega) (by omega)).mp
          (le_antisymm hle (TauCeti.unitsPrincipal_antitone 2 (Nat.le_succ k)))
        omega
      have hdiff := mul_inv_mem_unitsPrincipal_of_toZModPow_eq hβ
      have hβ_mem : β ∈ TauCeti.unitsPrincipal 2 k := by
        simpa using (TauCeti.unitsPrincipal 2 k).mul_mem
          (TauCeti.unitsPrincipal_antitone 2 (Nat.le_succ k) hdiff) hα_mem
      have hβ_not : β ∉ TauCeti.unitsPrincipal 2 (k + 1) := fun hmem ↦ hα_not (by
        have := (TauCeti.unitsPrincipal 2 (k + 1)).mul_mem (inv_mem hdiff) hmem
        rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at this)
      rw [hGk]
      exact TauCeti.topologicalClosure_zpowers_eq_unitsPrincipal (by omega) (fun _ ↦ hk)
        hβ_mem hβ_not
    · exact absurd ⟨α, hGk⟩ TauCeti.not_exists_topologicalClosure_zpowers_eq_unitsPlusMinus
    · refine ⟨k + 1, by omega, fun β hβ ↦ ?_⟩
      have hα_mem : α ∈ dyadicTwistedSubgroup k :=
        hGk ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers α)
      have hα_not2 : α ∉ TauCeti.unitsPrincipal 2 2 := fun h2 ↦ by
        have hle : G ≤ TauCeti.unitsPrincipal 2 2 :=
          Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr h2)
            (TauCeti.isClosed_unitsPrincipal 2 2)
        rw [hGk] at hle
        exact TauCeti.notMem_unitsPrincipal_two_of_neg_mem le_rfl
          (TauCeti.unitsPrincipal_antitone 2 hk
            (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega)))
          (hle (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
      have ⟨hnegα, hnegα'⟩ :=
        TauCeti.neg_mem_unitsPrincipal_and_notMem_succ_of_mem_topologicalClosure_zpowers_two
          (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
          (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega)) hα_mem hα_not2
      have hdiff := mul_inv_mem_unitsPrincipal_of_toZModPow_eq hβ
      have hnegβ : -β ∈ TauCeti.unitsPrincipal 2 k := by
        have : -β = (β * α⁻¹) * (-α) := by rw [mul_neg, inv_mul_cancel_right]
        rw [this]
        exact mul_mem (TauCeti.unitsPrincipal_antitone 2 (Nat.le_succ k) hdiff) hnegα
      have hnegβ' : -β ∉ TauCeti.unitsPrincipal 2 (k + 1) := fun hmem ↦ hnegα' (by
        have : -α = (β * α⁻¹)⁻¹ * (-β) := by
          rw [mul_inv_rev, inv_inv, mul_neg, mul_assoc, inv_mul_cancel, mul_one]
        rw [this]
        exact mul_mem (inv_mem hdiff) hmem)
      rw [hGk]
      exact (TauCeti.topologicalClosure_zpowers_two_eq_iff hk hk hnegβ hnegβ'
        (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
        (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega))).mpr rfl
  · have hne : G ⊓ TauCeti.unitsPrincipal p 1 ≠ ⊥ :=
      (isOpen_iff_inf_unitsPrincipal_ne_bot_of_isClosed hp2 hclosed).mp hopen
    obtain ⟨k, hk, hEq⟩ := TauCeti.exists_eq_unitsPrincipal_of_isClosed one_pos
      (fun h ↦ absurd h hp2) (hclosed.inter (TauCeti.isClosed_unitsPrincipal p 1)) inf_le_right hne
    have hsplit : G = (G ⊓ rootsOfUnity (p - 1) ℤ_[p]) ⊔ TauCeti.unitsPrincipal p k := by
      rw [← hEq]
      exact closedSubgroup_eq_inf_rootsOfUnity_sup_inf_unitsPrincipal hp2 hclosed
    set ζ : rootsOfUnity (p - 1) ℤ_[p] := (TauCeti.padicIntUnitsEquivProd p α).1
    set v : TauCeti.unitsPrincipal p 1 := (TauCeti.padicIntUnitsEquivProd p α).2
    have hα : (ζ : ℤ_[p]ˣ) * (v : ℤ_[p]ˣ) = α := by
      have h := (TauCeti.padicIntUnitsEquivProd p).symm_apply_apply α
      rw [TauCeti.padicIntUnitsEquivProd_symm_apply] at h
      exact h
    have hα_pair : (ζ, v) ∈ G.map (TauCeti.padicIntUnitsEquivProd p).toMonoidHom :=
      ⟨α, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers α), rfl⟩
    rw [closedSubgroup_map_padicIntUnitsEquivProd hp2 hclosed, Subgroup.mem_prod,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hα_pair
    have hv_k : (v : ℤ_[p]ˣ) ∈ TauCeti.unitsPrincipal p k := hEq ▸ hα_pair.2
    have hv_not : (v : ℤ_[p]ˣ) ∉ TauCeti.unitsPrincipal p (k + 1) := fun hv1 ↦ by
      have hle : G ≤ (G ⊓ rootsOfUnity (p - 1) ℤ_[p]) ⊔ TauCeti.unitsPrincipal p (k + 1) :=
        Subgroup.topologicalClosure_minimal _
          (Subgroup.zpowers_le.mpr (hα ▸ Subgroup.mul_mem_sup hα_pair.1 hv1))
          (isClosed_sup_unitsPrincipal _ _)
      have hUk : TauCeti.unitsPrincipal p k ≤ TauCeti.unitsPrincipal p (k + 1) := by
        have h1 : TauCeti.unitsPrincipal p k ≤
            ((G ⊓ rootsOfUnity (p - 1) ℤ_[p]) ⊔ TauCeti.unitsPrincipal p (k + 1)) ⊓
              TauCeti.unitsPrincipal p 1 :=
          le_inf ((hsplit ▸ le_sup_right).trans hle) (TauCeti.unitsPrincipal_antitone p hk)
        rwa [← (closedSubgroup_splitting_unique inf_le_right
          (TauCeti.unitsPrincipal_antitone p (by omega)) rfl).2] at h1
      have := TauCeti.unitsPrincipal_injective hp2
        (le_antisymm hUk (TauCeti.unitsPrincipal_antitone p (Nat.le_succ k)))
      omega
    have hF_eq : Subgroup.zpowers (ζ : ℤ_[p]ˣ) = G ⊓ rootsOfUnity (p - 1) ℤ_[p] := by
      refine le_antisymm (Subgroup.zpowers_le.mpr hα_pair.1) ?_
      have hle : G ≤ Subgroup.zpowers (ζ : ℤ_[p]ˣ) ⊔ TauCeti.unitsPrincipal p k :=
        Subgroup.topologicalClosure_minimal _
          (Subgroup.zpowers_le.mpr (hα ▸ Subgroup.mul_mem_sup (Subgroup.mem_zpowers _) hv_k))
          (isClosed_sup_unitsPrincipal _ _)
      have h1 : G ⊓ rootsOfUnity (p - 1) ℤ_[p] ≤
          (Subgroup.zpowers (ζ : ℤ_[p]ˣ) ⊔ TauCeti.unitsPrincipal p k) ⊓
            rootsOfUnity (p - 1) ℤ_[p] := inf_le_inf_right _ hle
      rwa [← (closedSubgroup_splitting_unique (Subgroup.zpowers_le.mpr ζ.2)
        (TauCeti.unitsPrincipal_antitone p hk) rfl).1] at h1
    refine ⟨k + 1, by omega, fun β hβ ↦ ?_⟩
    have hdiff := mul_inv_mem_unitsPrincipal_of_toZModPow_eq hβ
    set v' : ℤ_[p]ˣ := (β * α⁻¹) * (v : ℤ_[p]ˣ)
    have hβ_eq : β = (ζ : ℤ_[p]ˣ) * v' := by
      dsimp only [v']
      rw [← mul_assoc, mul_comm (ζ : ℤ_[p]ˣ), mul_assoc, hα, inv_mul_cancel_right]
    have hv'_k : v' ∈ TauCeti.unitsPrincipal p k :=
      mul_mem (TauCeti.unitsPrincipal_antitone p (Nat.le_succ k) hdiff) hv_k
    have hv'_not : v' ∉ TauCeti.unitsPrincipal p (k + 1) := fun hmem ↦ hv_not (by
      have : (v : ℤ_[p]ˣ) = (β * α⁻¹)⁻¹ * v' := by dsimp only [v']; rw [inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem hdiff) hmem)
    rw [hβ_eq, topologicalClosure_zpowers_mul_eq_sup hp2 ζ.2 hk hv'_k hv'_not, hF_eq, ← hsplit]

/-- Integer congruence specialization of `exists_level_topologicalClosure_zpowers_eq_of_isOpen`:
there exists $N \ge 1$ such that every rational integer $q$ coprime to $p$ with
$(q : \mathbb{Z}/p^N\mathbb{Z}) = \alpha \bmod p^N$ topologically generates
$\overline{\langle \alpha \rangle}$. -/
theorem exists_level_intCast_topologicalClosure_zpowers_eq_of_isOpen {α : ℤ_[p]ˣ}
    (hopen : IsOpen ((Subgroup.zpowers α).topologicalClosure : Set ℤ_[p]ˣ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (q : ℤ) (hq : IsCoprime q (p : ℤ)),
        (q : ZMod (p ^ N)) = toZModPow N (α : ℤ_[p]) →
        (Subgroup.zpowers (isUnit_intCast_of_isCoprime hq).unit).topologicalClosure =
          (Subgroup.zpowers α).topologicalClosure := by
  obtain ⟨N, hN, hstab⟩ := exists_level_topologicalClosure_zpowers_eq_of_isOpen hopen
  refine ⟨N, hN, fun q hq hmod ↦ hstab (isUnit_intCast_of_isCoprime hq).unit ?_⟩
  rw [IsUnit.unit_spec, map_intCast]
  exact hmod

/-- **Dirichlet prime topological generators**: for any prime $p$, any open procyclic subgroup
$G = \overline{\langle \alpha \rangle} \le \mathbb{Z}_p^\times$, and any bound $B \in \mathbb{N}$,
there exists a prime $q > B$ with $q \neq p$ whose image in $\mathbb{Z}_p^\times$ topologically
generates $G$. -/
theorem exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen {α : ℤ_[p]ˣ}
    (hopen : IsOpen ((Subgroup.zpowers α).topologicalClosure : Set ℤ_[p]ˣ)) (B : ℕ) :
    ∃ (q : ℕ) (u : ℤ_[p]ˣ), B < q ∧ q.Prime ∧ q ≠ p ∧ (u : ℤ_[p]) = q ∧
      (Subgroup.zpowers u).topologicalClosure = (Subgroup.zpowers α).topologicalClosure := by
  obtain ⟨N, -, hstab⟩ := exists_level_topologicalClosure_zpowers_eq_of_isOpen hopen
  have hpow_ne : p ^ N ≠ 0 := (pow_pos hp.out.pos N).ne'
  have : NeZero (p ^ N) := ⟨hpow_ne⟩
  set a : ZMod (p ^ N) := toZModPow N (α : ℤ_[p])
  have hcop : a.val.Coprime (p ^ N) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact α.isUnit.map (toZModPow N)
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B p) hpow_ne hcop
  have hq_ne_p : q ≠ p := by
    have : p < q := lt_of_le_of_lt (le_max_right B p) hq_gt
    omega
  have hp_cop : p.Coprime q := (Nat.coprime_primes hp.out hq_prime).mpr hq_ne_p.symm
  let u : ℤ_[p]ˣ := (PadicInt.isUnit_natCast_of_coprime (p := p) hp_cop).unit
  refine ⟨q, u, lt_of_le_of_lt (le_max_left B p) hq_gt, hq_prime, hq_ne_p,
    IsUnit.unit_spec _, hstab u ?_⟩
  rw [show (u : ℤ_[p]) = (q : ℤ_[p]) from IsUnit.unit_spec _, map_natCast,
    (ZMod.natCast_eq_natCast_iff q a.val (p ^ N)).mpr hq_mod, ZMod.natCast_zmod_val]

/-- Every open subgroup of $\mathbb{Z}_p^\times$ ($p \neq 2$) admits arbitrarily large prime
topological generators $q > B$ ($q \neq p$). -/
theorem exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen_of_ne_two (hp2 : p ≠ 2)
    {G : Subgroup ℤ_[p]ˣ} (hopen : IsOpen (G : Set ℤ_[p]ˣ)) (B : ℕ) :
    ∃ (q : ℕ) (u : ℤ_[p]ˣ), B < q ∧ q.Prime ∧ q ≠ p ∧ (u : ℤ_[p]) = q ∧
      (Subgroup.zpowers u).topologicalClosure = G := by
  obtain ⟨α, rfl⟩ := exists_topologicalClosure_zpowers_eq_of_isClosed_of_ne_two hp2
    (G.isClosed_of_isOpen hopen)
  exact exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen hopen B

/-- Every open subgroup of $\mathbb{Z}_2^\times$ not containing $-1$ is procyclic and admits
arbitrarily large odd prime topological generators $q > B$. -/
theorem exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen_of_neg_one_notMem
    {G : Subgroup ℤ_[2]ˣ} (hopen : IsOpen (G : Set ℤ_[2]ˣ)) (hneg : (-1 : ℤ_[2]ˣ) ∉ G) (B : ℕ) :
    ∃ (q : ℕ) (u : ℤ_[2]ˣ), B < q ∧ q.Prime ∧ q ≠ 2 ∧ (u : ℤ_[2]) = q ∧
      (Subgroup.zpowers u).topologicalClosure = G := by
  obtain ⟨α, rfl⟩ := TauCeti.exists_topologicalClosure_zpowers_eq_of_isClosed_of_neg_one_notMem
    (G.isClosed_of_isOpen hopen) hneg
  exact exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen hopen B

/-- For $k \ge 2$ and any bound $B \in \mathbb{N}$, there exists an odd prime $q > B$ topologically
generating $U^{(k)} = 1 + 2^k \mathbb{Z}_2$. -/
theorem exists_prime_gt_topologicalClosure_zpowers_eq_unitsPrincipal_two {k : ℕ} (hk : 2 ≤ k)
    (B : ℕ) :
    ∃ (q : ℕ) (u : ℤ_[2]ˣ), B < q ∧ q.Prime ∧ q ≠ 2 ∧ (u : ℤ_[2]) = q ∧
      (Subgroup.zpowers u).topologicalClosure = TauCeti.unitsPrincipal 2 k := by
  rw [← topologicalClosure_zpowers_oneAddTwoPowUnit hk]
  exact exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen
    (by
      rw [topologicalClosure_zpowers_oneAddTwoPowUnit hk]
      exact TauCeti.isOpen_unitsPrincipal 2 k)
    B

/-- For $k \ge 2$ and any bound $B \in \mathbb{N}$, there exists an odd prime $q > B$ topologically
generating the dyadic twisted subgroup $U^{[k]} = \overline{\langle 2^k - 1 \rangle}$. -/
theorem exists_prime_gt_topologicalClosure_zpowers_eq_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k)
    (B : ℕ) :
    ∃ (q : ℕ) (u : ℤ_[2]ˣ), B < q ∧ q.Prime ∧ q ≠ 2 ∧ (u : ℤ_[2]) = q ∧
      (Subgroup.zpowers u).topologicalClosure = dyadicTwistedSubgroup k :=
  exists_prime_gt_topologicalClosure_zpowers_eq_of_isOpen (isOpen_dyadicTwistedSubgroup hk) B

end DirichletGenerators

end PadicInt
