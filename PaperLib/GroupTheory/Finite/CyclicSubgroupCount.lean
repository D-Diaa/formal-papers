/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup

import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Cyclic Subgroup Posets of Coprime Products and Prime-Power Minimization

Order isomorphisms for the poset `Group.cyclicSubgroups` ($C(G)$) of finite coprime binary and
indexed direct products, multiplicative cardinality factorization of $|C(G)|$, divisor-count
formulas for cyclic subgroup counts of finite cyclic groups, and the Jafari–Madadi / Richards
cyclic-subgroup minimization theorem for finite $p$-groups and finite nilpotent groups, together
with the Klein four-group sharpness witness, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Group.cyclicSubgroupsProdOrderIso`: order isomorphism
  `Group.cyclicSubgroups (G₁ × G₂) ≃o Group.cyclicSubgroups G₁ × Group.cyclicSubgroups G₂` for
  finite groups of coprime orders.
* `Group.cyclicSubgroupsPiOrderIso`: order isomorphism
  `Group.cyclicSubgroups (∀ i, G i) ≃o ∀ i, Group.cyclicSubgroups (G i)` for finite families of
  finite groups of pairwise coprime orders.

## Main results

* **Coprime product poset API and cardinalities**:
  `Group.coe_fst_cyclicSubgroupsProdOrderIso_apply`,
  `Group.coe_snd_cyclicSubgroupsProdOrderIso_apply`,
  `Group.coe_cyclicSubgroupsProdOrderIso_symm_apply`,
  `Group.coe_cyclicSubgroupsPiOrderIso_apply`,
  `Group.coe_cyclicSubgroupsPiOrderIso_symm_apply`,
  `Group.natCard_cyclicSubgroups_prod_of_coprime`,
  `Group.natCard_cyclicSubgroups_pi_of_pairwise_coprime`.
* **Cyclic group counts**:
  `IsCyclic.natCard_cyclicSubgroups`,
  `Group.natCard_cyclicSubgroups_multiplicative_zmod`,
  `IsCyclic.natCard_cyclicSubgroups_of_card_eq_prime_pow`,
  `Group.natCard_cyclicSubgroups_multiplicative_zmod_prime_pow`.
* **Prime-power and nilpotent minimization theorems**:
  `Group.natCard_cyclicSubgroups_ge_of_card_eq_prime_pow`,
  `Group.natCard_cyclicSubgroups_eq_iff_isCyclic_of_card_eq_prime_pow`,
  `Group.IsNilpotent.natCard_cyclicSubgroups_ge`,
  `Group.IsNilpotent.natCard_cyclicSubgroups_eq_iff_isCyclic`,
  `Group.natCard_cyclicSubgroups_kleinFour`.

## References

* I. M. Richards, *A remark on the number of cyclic subgroups of a finite group*, Amer. Math.
  Monthly **91** (1984), 571–572.
* M. H. Jafari and A. R. Madadi, *On the number of cyclic subgroups of a finite group*, Bull.
  Korean Math. Soc. **54** (2017), 2141–2147.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, Providence, RI, 2008.

## Tags

cyclic subgroups, finite groups, p-groups, nilpotent groups, divisor count
-/

public section

/-! ### Coprime Product Poset Isomorphisms -/

namespace Group

private lemma isCyclic_map {G H : Type*} [Group G] [Group H] (f : G →* H) {K : Subgroup G}
    (hK : IsCyclic K) : IsCyclic (K.map f) := by
  have : IsCyclic K := hK
  exact isCyclic_of_surjective (f.subgroupMap K) (f.subgroupMap_surjective K)

private lemma isCyclic_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂))
    (H₁ : cyclicSubgroups G₁) (H₂ : cyclicSubgroups G₂) :
    IsCyclic ↥(H₁.1.prod H₂.1) := by
  have hcyc₁ : IsCyclic H₁.1 := H₁.2
  have hcyc₂ : IsCyclic H₂.1 := H₂.2
  have hcopH : (Nat.card H₁.1).Coprime (Nat.card H₂.1) :=
    (hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card H₁.1)).coprime_dvd_right
      (Subgroup.card_subgroup_dvd_card H₂.1)
  exact (Subgroup.prodEquiv H₁.1 H₂.1).isCyclic.mpr
    (Group.isCyclic_prod_iff.mpr ⟨hcyc₁, hcyc₂, hcopH⟩)

/-- For finite groups $G_1, G_2$ of coprime orders, the poset `Group.cyclicSubgroups (G₁ × G₂)`
is order-isomorphic to `Group.cyclicSubgroups G₁ × Group.cyclicSubgroups G₂` via coordinate
projections and product subgroups. -/
def cyclicSubgroupsProdOrderIso {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    cyclicSubgroups (G₁ × G₂) ≃o cyclicSubgroups G₁ × cyclicSubgroups G₂ where
  toFun H :=
    (⟨H.1.map (MonoidHom.fst G₁ G₂), isCyclic_map (MonoidHom.fst G₁ G₂) H.2⟩,
     ⟨H.1.map (MonoidHom.snd G₁ G₂), isCyclic_map (MonoidHom.snd G₁ G₂) H.2⟩)
  invFun P := ⟨P.1.1.prod P.2.1, isCyclic_prod_of_coprime hcop P.1 P.2⟩
  left_inv H := Subtype.ext
    ((areCoprimeMulTorsion_of_natCoprime_card hcop).eq_prod_map H.1).symm
  right_inv P := Prod.ext
    (Subtype.ext <| congr_arg Prod.fst <|
      (areCoprimeMulTorsion_of_natCoprime_card hcop).subgroupOrderIso.right_inv (P.1.1, P.2.1))
    (Subtype.ext <| congr_arg Prod.snd <|
      (areCoprimeMulTorsion_of_natCoprime_card hcop).subgroupOrderIso.right_inv (P.1.1, P.2.1))
  map_rel_iff' {H₁ H₂} := by
    change H₁.1.map (MonoidHom.fst G₁ G₂) ≤ H₂.1.map (MonoidHom.fst G₁ G₂) ∧
        H₁.1.map (MonoidHom.snd G₁ G₂) ≤ H₂.1.map (MonoidHom.snd G₁ G₂) ↔ H₁.1 ≤ H₂.1
    exact (areCoprimeMulTorsion_of_natCoprime_card hcop).subgroupOrderIso.map_rel_iff'

/-- First coordinate projection of `Group.cyclicSubgroupsProdOrderIso`. -/
@[simp]
theorem coe_fst_cyclicSubgroupsProdOrderIso_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : (Nat.card G₁).Coprime (Nat.card G₂))
    (H : cyclicSubgroups (G₁ × G₂)) :
    ((cyclicSubgroupsProdOrderIso hcop H).1 : Subgroup G₁) = H.1.map (MonoidHom.fst G₁ G₂) := by
  rfl

/-- Second coordinate projection of `Group.cyclicSubgroupsProdOrderIso`. -/
@[simp]
theorem coe_snd_cyclicSubgroupsProdOrderIso_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : (Nat.card G₁).Coprime (Nat.card G₂))
    (H : cyclicSubgroups (G₁ × G₂)) :
    ((cyclicSubgroupsProdOrderIso hcop H).2 : Subgroup G₂) = H.1.map (MonoidHom.snd G₁ G₂) := by
  rfl

/-- Inverse of `Group.cyclicSubgroupsProdOrderIso` forms the product subgroup `P.1.1.prod P.2.1`. -/
@[simp]
theorem coe_cyclicSubgroupsProdOrderIso_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : (Nat.card G₁).Coprime (Nat.card G₂))
    (P : cyclicSubgroups G₁ × cyclicSubgroups G₂) :
    ((cyclicSubgroupsProdOrderIso hcop).symm P : Subgroup (G₁ × G₂)) = P.1.1.prod P.2.1 := by
  rfl

private lemma isCyclic_pi_of_pairwise_coprime {ι : Type*} [Finite ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, IsCyclic (H i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (H i)).Coprime (Nat.card (H j))) :
    IsCyclic (∀ i, H i) := by
  classical
  let _ := Fintype.ofFinite ι
  let g : ∀ i, H i := fun i ↦ (IsCyclic.exists_generator (α := H i)).choose
  refine isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr
      fun x ↦ Subgroup.pi_mem_of_mulSingle_mem x fun i ↦ ?_⟩
  have hgi : Pi.mulSingle i (g i) ∈ Subgroup.zpowers g := by
    let M : ℕ := ∏ j ∈ Finset.univ.erase i, orderOf (g j)
    have hpow : g ^ M = Pi.mulSingle i (g i ^ M) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hji]
        exact orderOf_dvd_iff_pow_eq_one.mp
          (Finset.dvd_prod_of_mem (fun k ↦ orderOf (g k))
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
    have hM_mem : Pi.mulSingle i (g i) ^ M ∈ Subgroup.zpowers g := by
      rw [← Pi.mulSingle_pow, ← hpow]
      exact Subgroup.npow_mem_zpowers g M
    have hord_mem : Pi.mulSingle i (g i) ^ orderOf (g i) ∈ Subgroup.zpowers g := by
      rw [← Pi.mulSingle_pow, pow_orderOf_eq_one, Pi.mulSingle_one]
      exact (Subgroup.zpowers g).one_mem
    have hcop_M : Nat.Coprime M (orderOf (g i)) :=
      Nat.Coprime.prod_left fun j hj ↦
        ((hcop (Finset.mem_erase.mp hj).1).coprime_dvd_left
          (orderOf_dvd_natCard (g j))).coprime_dvd_right (orderOf_dvd_natCard (g i))
    exact Subgroup.mem_of_pow_mem_of_coprime hM_mem hord_mem hcop_M
  obtain ⟨k, hk⟩ := (IsCyclic.exists_generator (α := H i)).choose_spec (x i)
  rw [← hk, Pi.mulSingle_zpow]
  exact (Subgroup.zpowers g).zpow_mem hgi k

private lemma isCyclic_pi_univ_of_pairwise_coprime {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j)))
    (K : ∀ i, cyclicSubgroups (G i)) :
    IsCyclic ↥(Subgroup.pi Set.univ fun i ↦ (K i).1) := by
  let e : Subgroup.pi Set.univ (fun i ↦ (K i).1) ≃* ∀ i, (K i).1 :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcopK : Pairwise fun i j ↦ (Nat.card (K i).1).Coprime (Nat.card (K j).1) :=
    fun i j hij ↦
      ((hcop hij).coprime_dvd_left (Subgroup.card_subgroup_dvd_card (K i).1)).coprime_dvd_right
        (Subgroup.card_subgroup_dvd_card (K j).1)
  exact e.isCyclic.mpr (@isCyclic_pi_of_pairwise_coprime _ _ _ _ (fun i ↦ (K i).2) hcopK)

/-- For a finite family of finite groups $(G_i)_{i \in \iota}$ of pairwise coprime cardinalities,
`Group.cyclicSubgroups (∀ i, G i)` is order-isomorphic to `∀ i, Group.cyclicSubgroups (G i)`. -/
def cyclicSubgroupsPiOrderIso {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    cyclicSubgroups (∀ i, G i) ≃o ∀ i, cyclicSubgroups (G i) where
  toFun H i := ⟨H.1.map (Pi.evalMonoidHom G i), isCyclic_map (Pi.evalMonoidHom G i) H.2⟩
  invFun K := ⟨Subgroup.pi Set.univ fun i ↦ (K i).1,
    isCyclic_pi_univ_of_pairwise_coprime hcop K⟩
  left_inv H := Subtype.ext
    ((arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop).eq_pi_map H.1).symm
  right_inv K := funext fun i ↦ Subtype.ext <| congr_fun
    ((arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop).piSubgroupOrderIso.right_inv
      fun j ↦ (K j).1) i
  map_rel_iff' {H₁ H₂} := by
    have hT := arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card hcop
    refine ⟨fun h ↦ ?_, fun h i ↦ Subgroup.map_mono h⟩
    change H₁.1 ≤ H₂.1
    rw [hT.eq_pi_map H₁.1, hT.eq_pi_map H₂.1]
    exact fun x hx i hi ↦ h i (hx i hi)

/-- Coordinate evaluation of `Group.cyclicSubgroupsPiOrderIso`. -/
@[simp]
theorem coe_cyclicSubgroupsPiOrderIso_apply {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j)))
    (H : cyclicSubgroups (∀ i, G i)) (i : ι) :
    (cyclicSubgroupsPiOrderIso hcop H i : Subgroup (G i)) = H.1.map (Pi.evalMonoidHom G i) := by
  rfl

/-- Inverse of `Group.cyclicSubgroupsPiOrderIso` forms `Subgroup.pi Set.univ`. -/
@[simp]
theorem coe_cyclicSubgroupsPiOrderIso_symm_apply {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j)))
    (K : ∀ i, cyclicSubgroups (G i)) :
    ((cyclicSubgroupsPiOrderIso hcop).symm K : Subgroup (∀ i, G i)) =
      Subgroup.pi Set.univ fun i ↦ (K i).1 := by
  rfl

/-- For finite groups $G_1, G_2$ of coprime orders, $|C(G_1 \times G_2)| = |C(G_1)| |C(G_2)|$. -/
theorem natCard_cyclicSubgroups_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    Nat.card (cyclicSubgroups (G₁ × G₂)) =
      Nat.card (cyclicSubgroups G₁) * Nat.card (cyclicSubgroups G₂) := by
  rw [Nat.card_congr (cyclicSubgroupsProdOrderIso hcop).toEquiv, Nat.card_prod]

/-- For a finite family of finite groups $(G_i)_{i \in \iota}$ of pairwise coprime cardinalities,
$|C(\prod_i G_i)| = \prod_i |C(G_i)|$. -/
theorem natCard_cyclicSubgroups_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    Nat.card (cyclicSubgroups (∀ i, G i)) = ∏ i, Nat.card (cyclicSubgroups (G i)) := by
  rw [Nat.card_congr (cyclicSubgroupsPiOrderIso hcop).toEquiv, Nat.card_pi]

end Group

/-! ### Cyclic Subgroup Counts of Finite Cyclic Groups -/

namespace IsCyclic

/-- A finite cyclic group $G$ has $\tau(|G|)$ cyclic subgroups (all subgroups of $G$). -/
theorem natCard_cyclicSubgroups (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Group.cyclicSubgroups G) = (Nat.card G).divisors.card := by
  rw [IsCyclic.cyclicSubgroups_eq_univ G, Nat.card_congr (Equiv.Set.univ (Subgroup G)),
    TauCeti.card_subgroups_eq_card_divisors]

end IsCyclic

namespace Group

/-- For nonzero $n$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ has
$\tau(n)$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (cyclicSubgroups (Multiplicative (ZMod n))) = n.divisors.card := by
  rw [IsCyclic.natCard_cyclicSubgroups, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Group

namespace IsCyclic

/-- A cyclic group of prime-power order $p^n$ has exactly $n + 1$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_of_card_eq_prime_pow {G : Type*} [Group G] [IsCyclic G]
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ n) :
    Nat.card (Group.cyclicSubgroups G) = n + 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  rw [IsCyclic.natCard_cyclicSubgroups, hcard, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range]

end IsCyclic

namespace Group

/-- For prime $p$ and $n \in \mathbb{N}$, $\mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ has
exactly $n + 1$ cyclic subgroups. -/
theorem natCard_cyclicSubgroups_multiplicative_zmod_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.card (cyclicSubgroups (Multiplicative (ZMod (p ^ n)))) = n + 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [natCard_cyclicSubgroups_multiplicative_zmod, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range]

/-! ### Prime-Power and Nilpotent Minimization Theorems -/

private lemma mul_pred_add_lt_pow_succ {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k * (p - 1) + p < p ^ (k + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r with
  | zero =>
    rw [zero_add, show (1 + 1 : ℕ) = 2 by rfl, pow_two]
    zify [show 1 ≤ p by omega]
    nlinarith
  | succ r ih =>
    have hih := ih (Nat.le_add_left 1 r)
    have hmul : p * ((r + 1) * (p - 1) + p) < p ^ (r + 1 + 1 + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hih (by omega)
    zify [show 1 ≤ p by omega] at hmul ⊢
    have hdiff : ((r + 1 + 1 : ℕ) : ℤ) * ((p : ℤ) - 1) + p ≤
        (p : ℤ) * (((r + 1 : ℕ) : ℤ) * ((p : ℤ) - 1) + p) := by
      have h1 : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      have h2 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
      have hr : (0 : ℤ) ≤ r := Nat.cast_nonneg r
      have hsq : 0 ≤ ((p : ℤ) - 1) * (((p : ℤ) - 1) * r + ((p : ℤ) - 2)) +
          (p : ℤ) * ((p : ℤ) - 1) :=
        add_nonneg (mul_nonneg h1 (add_nonneg (mul_nonneg h1 hr) h2)) (mul_nonneg (by omega) h1)
      push_cast at hsq ⊢
      linarith [hsq]
    exact lt_of_le_of_lt hdiff hmul

private lemma mul_pred_lt_pow_sub_pow {p m n : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (hmn : m < n) :
    (n - m) * (p ^ (m - 1) * (p - 1)) < p ^ n - p ^ m := by
  set k := n - m
  have hk : 1 ≤ k := by omega
  have hbase := mul_pred_add_lt_pow_succ hp hk
  have hpow_pos : 0 < p ^ (m - 1) := pow_pos (by omega) (m - 1)
  have hmul := Nat.mul_lt_mul_of_pos_left hbase hpow_pos
  have hpm : p ^ (m - 1) * p = p ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hpn : p ^ (m - 1) * p ^ (k + 1) = p ^ n := by
    rw [← pow_add, show m - 1 + (k + 1) = n by omega]
  rw [mul_add, hpm, hpn,
    show p ^ (m - 1) * (k * (p - 1)) = k * (p ^ (m - 1) * (p - 1)) by ring] at hmul
  omega

private lemma natCard_cyclicSubgroups_ge_add_two_of_not_isCyclic_of_card_eq_prime_pow
    {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ n)
    (hnc : ¬ IsCyclic G) : n + 2 ≤ Nat.card (cyclicSubgroups G) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  -- Step 1: A non-cyclic group of order `p ^ n` has `n ≥ 2` and a max-order element `x` of
  -- order `p ^ m` with `1 ≤ m < n`.
  have hn2 : 2 ≤ n := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp
        (by rw [← Nat.card_eq_fintype_card, hcard, pow_zero])
      exact hnc isCyclic_of_subsingleton
    · have : Fact p.Prime := ⟨hp⟩
      exact hnc (isCyclic_of_prime_card (by simpa using hcard))
  obtain ⟨x, -, hx_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset G) orderOf Finset.univ_nonempty
  obtain ⟨m, hm_le, hx_ord⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard x)
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp <| by
    rw [hcard]
    exact one_lt_pow₀ hp.one_lt (by omega)
  have hm1 : 1 ≤ m := by
    obtain ⟨y, hy⟩ := exists_ne (1 : G)
    have hy1 : 1 < orderOf y := lt_of_le_of_ne (orderOf_pos y)
      (Ne.symm (mt orderOf_eq_one_iff.mp hy))
    have hpm1 : 1 < p ^ m := hx_ord ▸ hy1.trans_le (hx_max y (Finset.mem_univ y))
    by_contra hm0
    rw [show m = 0 by omega, pow_zero] at hpm1
    exact lt_irrefl 1 hpm1
  have hm_lt : m < n := by
    refine lt_of_le_of_ne hm_le fun hmn ↦ hnc ?_
    exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, by rw [hx_ord, hmn, hcard]⟩
  -- Step 2: Partition `C(G)` at `H = ⟨x⟩` into `S₁` (`≤ H`, size `m + 1`) and `S₂` (`¬ ≤ H`).
  let H : Subgroup G := Subgroup.zpowers x
  have hH_card : Nat.card H = p ^ m := by rw [Nat.card_zpowers, hx_ord]
  let C : Finset (Subgroup G) := Finset.univ.filter fun K : Subgroup G ↦ IsCyclic K
  let S₁ : Finset (Subgroup G) := C.filter fun K : Subgroup G ↦ K ≤ H
  let S₂ : Finset (Subgroup G) := C.filter fun K : Subgroup G ↦ ¬ K ≤ H
  have hC_card : Nat.card (cyclicSubgroups G) = C.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe C]
    refine Fintype.card_congr
      { toFun := fun K ↦ ⟨K.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.2⟩⟩
        invFun := fun K ↦ ⟨K.1, (Finset.mem_filter.mp K.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hS₁_card : S₁.card = m + 1 := by
    have hle_eq : S₁ = Finset.univ.filter fun K : Subgroup G ↦ K ≤ H := by
      ext K
      simp only [S₁, C, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hKH
      exact Subgroup.isCyclic_of_le hKH
    rw [hle_eq, ← Fintype.card_coe (Finset.univ.filter fun K : Subgroup G ↦ K ≤ H)]
    have heq : Nat.card (Subgroup H) = m + 1 := by
      rw [← Nat.card_congr (Equiv.Set.univ (Subgroup H)), ← IsCyclic.cyclicSubgroups_eq_univ H]
      exact IsCyclic.natCard_cyclicSubgroups_of_card_eq_prime_pow hp hH_card
    rw [← heq, Nat.card_eq_fintype_card]
    refine Fintype.card_congr ?_
    refine Equiv.symm ((Subgroup.MapSubtype.orderIso H).toEquiv.trans ?_)
    exact
      { toFun := fun K ↦ ⟨K.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.2⟩⟩
        invFun := fun K ↦ ⟨K.1, (Finset.mem_filter.mp K.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  -- Step 3: Map `T = G \ H` fiberwise by `y ↦ Subgroup.zpowers y` into `S₂`, bounding each fiber
  -- by `φ(p ^ j) ≤ p ^ (m - 1) * (p - 1)`.
  let T : Finset G := Finset.univ.filter fun y : G ↦ y ∉ H
  have hT_card : T.card = p ^ n - p ^ m := by
    have hH_mem : (Finset.univ.filter fun y : G ↦ y ∈ H).card = p ^ m := by
      rw [← hH_card, Nat.card_eq_fintype_card, ← Fintype.card_subtype (· ∈ H)]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (· ∈ H)
    rw [hH_mem, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at hsum
    change p ^ m + T.card = p ^ n at hsum
    omega
  have hmaps : Set.MapsTo (fun y : G ↦ Subgroup.zpowers y) ↑T ↑S₂ := fun y hy ↦ by
    have hyT : y ∉ H := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance⟩, ?_⟩)
    exact fun hle ↦ hyT (Subgroup.zpowers_le.mp hle)
  have hfib : ∀ K ∈ S₂,
      (T.filter fun y ↦ Subgroup.zpowers y = K).card ≤ p ^ (m - 1) * (p - 1) := by
    intro K hK
    have hK_mem := Finset.mem_filter.mp hK
    have hK_cyc : IsCyclic K := (Finset.mem_filter.mp hK_mem.1).2
    have hK_nle : ¬ K ≤ H := hK_mem.2
    obtain ⟨z, hz_eq⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hK_cyc
    have hz_ne1 : z ≠ 1 := fun hz1 ↦ hK_nle (by rw [← hz_eq, hz1]; simp)
    obtain ⟨j, _, hz_ord⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard z)
    have hj_le_m : j ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (hz_ord ▸ hx_ord ▸ hx_max z (Finset.mem_univ z))
    have hj1 : 1 ≤ j := by
      have hz1 : 1 < p ^ j := hz_ord ▸ lt_of_le_of_ne (orderOf_pos z)
        (Ne.symm (mt orderOf_eq_one_iff.mp hz_ne1))
      by_contra hj0
      rw [show j = 0 by omega, pow_zero] at hz1
      exact lt_irrefl 1 hz1
    have hK_card : Nat.card K = p ^ j := by rw [← hz_eq, Nat.card_zpowers, hz_ord]
    let _ : Fintype K := Fintype.ofFinite K
    have hinj : (T.filter fun y ↦ Subgroup.zpowers y = K).card ≤
        (Finset.univ.filter fun a : K ↦ orderOf a = p ^ j).card := by
      rw [← Fintype.card_coe (T.filter fun y ↦ Subgroup.zpowers y = K),
        ← Fintype.card_coe (Finset.univ.filter fun a : K ↦ orderOf a = p ^ j)]
      refine Fintype.card_le_of_injective
        (fun y ↦
          ⟨⟨y.1,
              have hy_eq : Subgroup.zpowers (y : G) = K := (Finset.mem_filter.mp y.2).2
              le_of_eq hy_eq (Subgroup.mem_zpowers (y : G))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← Subgroup.orderOf_coe, ← Nat.card_zpowers,
                (Finset.mem_filter.mp y.2).2, hK_card]⟩⟩)
        (fun y₁ y₂ h ↦ Subtype.ext (congrArg (fun a ↦ (a.1 : G)) h))
    have htot : (Finset.univ.filter fun a : K ↦ orderOf a = p ^ j).card = (p ^ j).totient :=
      @IsCyclic.card_orderOf_eq_totient K _ hK_cyc _ (p ^ j)
        (by rw [← Nat.card_eq_fintype_card, hK_card])
    have htot_eq : (p ^ j).totient = p ^ (j - 1) * (p - 1) := by
      rw [show p ^ j = p ^ ((j - 1) + 1) by rw [Nat.sub_add_cancel hj1],
        Nat.totient_prime_pow hp (Nat.succ_pos (j - 1)), Nat.succ_sub_one]
    calc
      (T.filter fun y ↦ Subgroup.zpowers y = K).card ≤ (p ^ j).totient := hinj.trans_eq htot
      _ = p ^ (j - 1) * (p - 1) := htot_eq
      _ ≤ p ^ (m - 1) * (p - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
  -- Step 4: Compare `|T| ≤ |S₂| * p ^ (m - 1) * (p - 1)` against `(n - m) * p ^ (m - 1) * (p - 1)
  -- < p ^ n - p ^ m` to conclude `n - m < |S₂|`.
  have hS₂_bound : p ^ n - p ^ m ≤ S₂.card * (p ^ (m - 1) * (p - 1)) := by
    rw [← hT_card, Finset.card_eq_sum_card_fiberwise hmaps]
    exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hlt_S₂ : n - m < S₂.card := Nat.lt_of_mul_lt_mul_right
    ((mul_pred_lt_pow_sub_pow hp.two_le hm1 hm_lt).trans_le hS₂_bound)
  have hpart : S₁.card + S₂.card = C.card := Finset.card_filter_add_card_filter_not (s := C) (· ≤ H)
  rw [hC_card, ← hpart, hS₁_card]
  omega

/-- Every finite group of prime-power order $p^n$ has at least $n + 1$ cyclic subgroups
(Richards 1984; Jafari–Madadi 2017). -/
theorem natCard_cyclicSubgroups_ge_of_card_eq_prime_pow {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) : n + 1 ≤ Nat.card (cyclicSubgroups G) := by
  by_cases hcyc : IsCyclic G
  · exact (IsCyclic.natCard_cyclicSubgroups_of_card_eq_prime_pow hp hcard).ge
  · exact le_trans (by omega)
      (natCard_cyclicSubgroups_ge_add_two_of_not_isCyclic_of_card_eq_prime_pow hp hcard hcyc)

/-- A finite group of prime-power order $p^n$ has exactly $n + 1$ cyclic subgroups if and only if
it is cyclic (Richards 1984; Jafari–Madadi 2017). -/
theorem natCard_cyclicSubgroups_eq_iff_isCyclic_of_card_eq_prime_pow {G : Type*} [Group G]
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ n) :
    Nat.card (cyclicSubgroups G) = n + 1 ↔ IsCyclic G := by
  refine ⟨fun heq ↦ ?_, fun hcyc ↦ IsCyclic.natCard_cyclicSubgroups_of_card_eq_prime_pow hp hcard⟩
  by_contra hnc
  have hge := natCard_cyclicSubgroups_ge_add_two_of_not_isCyclic_of_card_eq_prime_pow hp hcard hnc
  omega

private lemma natCard_cyclicSubgroups_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (cyclicSubgroups G) = Nat.card (cyclicSubgroups H) := by
  refine Nat.card_congr
    { toFun := fun K ↦ ⟨e.mapSubgroup K.1, (e.subgroupMap K.1).isCyclic.mp K.2⟩
      invFun := fun L ↦ ⟨e.symm.mapSubgroup L.1, (e.symm.subgroupMap L.1).isCyclic.mp L.2⟩
      left_inv := fun K ↦ Subtype.ext (e.mapSubgroup.left_inv K.1)
      right_inv := fun L ↦ Subtype.ext (e.mapSubgroup.right_inv L.1) }

private noncomputable def chooseSylowFamily (G : Type*) [Group G] :
    (p : (Nat.card G).primeFactors) → Sylow p.1 G := fun p ↦
  let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  default

private lemma pairwise_coprime_sylowFamily {G : Type*} [Group G] [Finite G]
    (P : (p : (Nat.card G).primeFactors) → Sylow p.1 G) :
    Pairwise fun p q : (Nat.card G).primeFactors ↦
      (Nat.card (P p : Subgroup G)).Coprime (Nat.card (P q : Subgroup G)) := by
  intro p q hpq
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  exact IsPGroup.coprime_card_of_ne p.1 q.1 (fun h ↦ hpq (Subtype.ext h)) _ _
    (P p).isPGroup (P q).isPGroup

private lemma prod_eq_prod_of_le_of_pos {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) (hpos : ∀ i ∈ s, 0 < f i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha] at heq
    have ha_le := hle a (Finset.mem_insert_self a s)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      Finset.prod_le_prod fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    have ha_pos := hpos a (Finset.mem_insert_self a s)
    have hs_pos : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi)
    have h_eqs : f a = g a ∧ ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
      refine ⟨le_antisymm ha_le ?_, le_antisymm hs_le ?_⟩ <;> nlinarith
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi_s
    · exact h_eqs.1
    · exact ih (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj)) h_eqs.2 i hi_s

/-- Every finite nilpotent group $G$ has at least $\tau(|G|)$ cyclic subgroups
(Jafari–Madadi 2017; Richards 1984). -/
theorem IsNilpotent.natCard_cyclicSubgroups_ge (G : Type*) [Group G] [Finite G]
    [Group.IsNilpotent G] : (Nat.card G).divisors.card ≤ Nat.card (cyclicSubgroups G) := by
  let P := chooseSylowFamily G
  let e := Group.IsNilpotent.sylowChoiceDirectProductEquiv P
  rw [← natCard_cyclicSubgroups_congr e,
    natCard_cyclicSubgroups_pi_of_pairwise_coprime (pairwise_coprime_sylowFamily P),
    Nat.card_divisors (Nat.card_pos (α := G)).ne',
    ← Finset.prod_coe_sort (Nat.card G).primeFactors
      fun p ↦ (Nat.card G).factorization p + 1]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have : Fact p.1.Prime := ⟨hp⟩
  exact natCard_cyclicSubgroups_ge_of_card_eq_prime_pow hp (P p).card_eq_multiplicity

/-- A finite nilpotent group $G$ has exactly $\tau(|G|)$ cyclic subgroups if and only if $G$ is
cyclic (Jafari–Madadi 2017; Richards 1984). -/
theorem IsNilpotent.natCard_cyclicSubgroups_eq_iff_isCyclic (G : Type*) [Group G] [Finite G]
    [Group.IsNilpotent G] :
    Nat.card (cyclicSubgroups G) = (Nat.card G).divisors.card ↔ IsCyclic G := by
  refine ⟨fun heq ↦ ?_, fun hcyc ↦ @IsCyclic.natCard_cyclicSubgroups G _ _ hcyc⟩
  let P := chooseSylowFamily G
  let e := Group.IsNilpotent.sylowChoiceDirectProductEquiv P
  have hcopP := pairwise_coprime_sylowFamily P
  rw [← natCard_cyclicSubgroups_congr e,
    natCard_cyclicSubgroups_pi_of_pairwise_coprime hcopP,
    Nat.card_divisors (Nat.card_pos (α := G)).ne',
    ← Finset.prod_coe_sort (Nat.card G).primeFactors
      fun p ↦ (Nat.card G).factorization p + 1] at heq
  have hle : ∀ p ∈ (Finset.univ : Finset (Nat.card G).primeFactors),
      (Nat.card G).factorization p.1 + 1 ≤ Nat.card (cyclicSubgroups (P p : Subgroup G)) :=
    fun p _ ↦ by
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have : Fact p.1.Prime := ⟨hp⟩
      exact natCard_cyclicSubgroups_ge_of_card_eq_prime_pow hp (P p).card_eq_multiplicity
  have hforall :=
    prod_eq_prod_of_le_of_pos Finset.univ _ _ hle (fun _ _ ↦ Nat.succ_pos _) heq.symm
  have hcyc : ∀ p : (Nat.card G).primeFactors, IsCyclic (P p : Subgroup G) := fun p ↦ by
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact p.1.Prime := ⟨hp⟩
    exact (natCard_cyclicSubgroups_eq_iff_isCyclic_of_card_eq_prime_pow hp
      (P p).card_eq_multiplicity).mp (hforall p (Finset.mem_univ p)).symm
  exact e.isCyclic.mp (@isCyclic_pi_of_pairwise_coprime _ _ _ _ hcyc hcopP)

/-- Concrete non-cyclic $2$-group witness on the Klein four-group $C_2 \times C_2$ (order $2^2$,
divisor count $3$): $|C(C_2 \times C_2)| = 4 > 3$. -/
theorem natCard_cyclicSubgroups_kleinFour :
    Nat.card (cyclicSubgroups (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 := by
  let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have h2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  have hsq : ∀ x : V, x ^ 2 = 1 := fun ⟨a, b⟩ ↦ Prod.ext (h2 a) (h2 b)
  have hzpow : ∀ x y : V, y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := fun x y ↦ by
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ (Subgroup.zpowers x).one_mem)
      (fun hx ↦ hx ▸ Subgroup.mem_zpowers x)⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← Int.mul_ediv_add_emod k 2, zpow_add, zpow_mul, zpow_ofNat, hsq x, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  let f : V → cyclicSubgroups V := fun x ↦ ⟨Subgroup.zpowers x, zpowers_mem_cyclicSubgroups x⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun K ↦ ?_⟩
    · have hzp : Subgroup.zpowers x₁ = Subgroup.zpowers x₂ := congrArg Subtype.val h
      by_cases hx₁ : x₁ = 1
      · subst hx₁
        have hx₂ : x₂ ∈ Subgroup.zpowers (1 : V) := hzp ▸ Subgroup.mem_zpowers x₂
        simpa [eq_comm] using hx₂
      · have hx₁_mem : x₁ ∈ Subgroup.zpowers x₂ := hzp ▸ Subgroup.mem_zpowers x₁
        exact ((hzpow x₂ x₁).mp hx₁_mem).resolve_left hx₁
    · obtain ⟨x, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K.1).mp K.2
      exact ⟨x, Subtype.ext hx⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Group
