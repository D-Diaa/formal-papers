module

public import PaperLib.GroupTheory.Factorization.Basic
public import PaperLib.GroupTheory.Finite.PiNilpotent

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Hall $\pi$-Subgroups in Factorized and Trifactorized Groups

This module develops the interaction between Hall $\pi$-subgroups and group factorizations,
culminating in Huppert's theorem (VI.4.6) on local factorizations of Hall $\pi$-subgroups in
factorized finite groups and trifactorizations (`G = K C = K D = D C`).

1. **The $\pi$-part of a natural number (`Nat.piPart`)**: definition, basic divisibility and
   multiplicativity laws (`Nat.piPart_dvd`, `Nat.piPart_mul`,
   `Nat.dvd_piPart_of_dvd_of_prime_dvd`, `Nat.piPart_le_of_dvd_of_prime_dvd`), and the cardinality
   bridge `Subgroup.IsHallPiSubgroup.natCard_eq_piPart`.
2. **Normal-subgroup Hall intersections and local factorization arithmetic**:
   `Subgroup.IsHallPiSubgroup.inf_normal_subgroupOf` via `N.IsLocalFactorization H (H ⊔ N)` and
   `index_right_eq_relIndex`, the general product-cardinality formula
   `Subgroup.natCard_mul_coe_mul_inf`, and the arithmetic and Hall criteria
   `Subgroup.IsFactorization.isLocalFactorization_of_natCard_eq_piPart` and
   `Subgroup.IsFactorization.isLocalFactorization_of_isHallPiSubgroup`.
3. **Trifactorizations**: global and local trifactorizations (`Subgroup.IsTrifactorization`,
   `Subgroup.IsLocalTrifactorization`), compatibility with `subgroupOf` and `MulEquiv`, and the
   existence predicate `Group.IsTrifactorised` with isomorphism invariance.
4. **Huppert VI.4.6**: `Subgroup.IsFactorization.exists_isHallPiSubgroup_isLocalFactorization` and
   its normal-factor trifactorization corollary
   `Subgroup.IsTrifactorization.exists_isHallPiSubgroup_isLocalTrifactorization`.
5. **Domain-authentic `[Nontrivial]` witnesses**: a concrete trifactorization of
   `Equiv.Perm (Fin 4)` (`S₄`) by `alternatingGroup (Fin 4)` (`A₄`), the stabilizer of `3`
   (`S₃`), and the `8`-element dihedral subgroup `D₈`, together with Hall factorizations on
   `Equiv.Perm (Fin 4)` and `Equiv.Perm (Fin 3)` (`S₃`) via Huppert VI.4.6.

## Main declarations

- **$\pi$-part arithmetic and Hall bridge**: `Nat.piPart`, `Nat.piPart_def`, `Nat.piPart_one`,
  `Nat.piPart_zero`, `Nat.piPart_pos`, `Nat.piPart_dvd`, `Nat.piPart_mul`,
  `Nat.dvd_piPart_of_dvd_of_prime_dvd`, `Nat.piPart_le_of_dvd_of_prime_dvd`,
  `Subgroup.IsHallPiSubgroup.natCard_eq_piPart`.
- **Normal-subgroup Hall intersection & local factorization arithmetic**:
  `Subgroup.IsHallPiSubgroup.inf_normal_subgroupOf`, `Subgroup.natCard_mul_coe_mul_inf`,
  `Subgroup.IsFactorization.isLocalFactorization_of_natCard_eq_piPart`,
  `Subgroup.IsFactorization.isLocalFactorization_of_isHallPiSubgroup`.
- **Trifactorizations**: `Subgroup.IsTrifactorization`, `Subgroup.isTrifactorization_def`,
  `Subgroup.isTrifactorization_iff`, `Subgroup.IsTrifactorization.kc`,
  `Subgroup.IsTrifactorization.kd`, `Subgroup.IsTrifactorization.dc`,
  `Subgroup.IsTrifactorization.ck`, `Subgroup.IsTrifactorization.dk`,
  `Subgroup.IsTrifactorization.cd`, `Subgroup.isTrifactorization_map_mulEquiv_iff`,
  `Subgroup.IsLocalTrifactorization`, `Subgroup.isLocalTrifactorization_def`,
  `Subgroup.isLocalTrifactorization_iff`, `Subgroup.isLocalTrifactorization_top_iff`,
  `Subgroup.isLocalTrifactorization_iff_isTrifactorization_subgroupOf`,
  `Subgroup.IsLocalTrifactorization.isTrifactorization_subgroupOf`, `Group.IsTrifactorised`,
  `Group.isTrifactorised_def`, `Group.isTrifactorised_iff`, `MulEquiv.isTrifactorised_congr`.
- **Huppert VI.4.6**: `Subgroup.IsFactorization.exists_isHallPiSubgroup_isLocalFactorization`,
  `Subgroup.IsTrifactorization.exists_isHallPiSubgroup_isLocalTrifactorization`.
- **Domain-authentic witnesses**: `Subgroup.dihedralEightPermFour`,
  `Subgroup.dihedralEightPermFour_def`, `Subgroup.natCard_dihedralEightPermFour`,
  `Subgroup.perm_fin_four_trifactorization_witness`,
  `Subgroup.perm_fin_three_hall_factorization_witness`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. $\pi$-part of natural numbers and Hall subgroup cardinality -/

namespace Nat

/-- The $\pi$-part $n_\pi = \prod_{p \in \mathcal{P}(n) \cap \pi} p^{v_p(n)}$ of a natural number
`n` with respect to a set of natural numbers `π`. -/
noncomputable def piPart (π : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ n.primeFactors.filter (· ∈ π), p ^ n.factorization p

/-- Definitional expansion of `Nat.piPart`. -/
theorem piPart_def (π : Set ℕ) [DecidablePred (· ∈ π)] (n : ℕ) :
    piPart π n = ∏ p ∈ n.primeFactors.filter (· ∈ π), p ^ n.factorization p := by
  classical
  simp only [piPart]
  congr! 2

/-- The $\pi$-part of `1` is `1`. -/
@[simp, grind =]
theorem piPart_one (π : Set ℕ) : piPart π 1 = 1 := by
  classical
  simp [piPart_def]

/-- The $\pi$-part of `0` is `1`. -/
@[simp, grind =]
theorem piPart_zero (π : Set ℕ) : piPart π 0 = 1 := by
  classical
  simp [piPart_def]

/-- The $\pi$-part `Nat.piPart π n` divides `n`. -/
theorem piPart_dvd (π : Set ℕ) (n : ℕ) : piPart π n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · classical
    rw [piPart_def]
    have hs := Finset.prod_sdiff (f := fun p ↦ p ^ n.factorization p)
      (Finset.filter_subset (· ∈ π) n.primeFactors)
    rw [← Nat.prod_primeFactors_pow_factorization hn, mul_comm] at hs
    exact ⟨_, hs.symm⟩

/-- The $\pi$-part of a positive natural number is strictly positive. -/
theorem piPart_pos (π : Set ℕ) {n : ℕ} (hn : 0 < n) : 0 < piPart π n :=
  Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (zero_dvd_iff.mp (h0 ▸ piPart_dvd π n))

private lemma factorization_piPart (π : Set ℕ) (n p : ℕ) :
    (piPart π n).factorization p =
      @ite ℕ (p ∈ π) (Classical.propDecidable _) (n.factorization p) 0 := by
  classical
  rw [piPart_def, Nat.factorization_prod_apply]
  · have hsum : ∀ q ∈ ({q ∈ n.primeFactors | q ∈ π} : Finset ℕ),
        (q ^ n.factorization q).factorization p = if q = p then n.factorization p else 0 := by
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow,
        Finsupp.single_apply]
      split_ifs with hqp
      · subst hqp
        rfl
      · rfl
    rw [Finset.sum_congr rfl hsum]
    by_cases hp_mem : p ∈ n.primeFactors
    · by_cases hpπ : p ∈ π
      · rw [ite_eq_left hpπ, Finset.sum_ite_eq']
        exact ite_eq_left (Finset.mem_filter.mpr ⟨hp_mem, hpπ⟩)
      · rw [ite_eq_right hpπ, Finset.sum_ite_eq']
        exact ite_eq_right fun h ↦ hpπ (Finset.mem_filter.mp h).2
    · have hfac0 : n.factorization p = 0 := by
        rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp_mem
      rw [hfac0, ite_self, Finset.sum_ite_eq']
      exact ite_eq_right fun h ↦ hp_mem (Finset.mem_filter.mp h).1
  · exact fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

/-- Multiplicativity of `Nat.piPart` on nonzero natural numbers. -/
theorem piPart_mul (π : Set ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    piPart π (m * n) = piPart π m * piPart π n := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
  refine Nat.eq_of_factorization_eq (piPart_pos π hmn_pos).ne'
    (Nat.mul_ne_zero (piPart_pos π hm_pos).ne' (piPart_pos π hn_pos).ne') fun p ↦ ?_
  rw [Nat.factorization_mul (piPart_pos π hm_pos).ne' (piPart_pos π hn_pos).ne',
    Finsupp.add_apply, factorization_piPart, factorization_piPart, factorization_piPart,
    Nat.factorization_mul hm hn, Finsupp.add_apply]
  by_cases hpπ : p ∈ π <;> simp [hpπ]

/-- Any divisor `d ∣ n` of a positive `n` whose prime factors all lie in `π` divides
`Nat.piPart π n`. -/
theorem dvd_piPart_of_dvd_of_prime_dvd {π : Set ℕ} {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hπ : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ π) : d ∣ piPart π n := by
  classical
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn.ne' (zero_dvd_iff.mp hd)
  rw [← Nat.factorization_le_iff_dvd hd0 (piPart_pos π hn).ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · have hpπ : p ∈ π := hπ p hp hpd
      rw [factorization_piPart, ite_eq_left hpπ]
      exact (Nat.factorization_le_iff_dvd hd0 hn.ne').mpr hd p
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime d hp]
    exact Nat.zero_le _

/-- Any divisor `d ∣ n` of a positive `n` whose prime factors all lie in `π` satisfies
`d ≤ Nat.piPart π n`. -/
theorem piPart_le_of_dvd_of_prime_dvd {π : Set ℕ} {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hπ : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ π) : d ≤ piPart π n :=
  Nat.le_of_dvd (piPart_pos π hn) (dvd_piPart_of_dvd_of_prime_dvd hn hd hπ)

end Nat

namespace Subgroup

/-- The cardinality of a Hall $\pi$-subgroup of a finite group `G` equals the $\pi$-part
`Nat.piPart π (Nat.card G)`. -/
theorem IsHallPiSubgroup.natCard_eq_piPart {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {H : Subgroup G} (hH : H.IsHallPiSubgroup π) : Nat.card H = Nat.piPart π (Nat.card G) := by
  classical
  exact hH.natCard_eq_prod.trans (Nat.piPart_def π (Nat.card G)).symm

/-! ### 2. Normal-subgroup Hall intersection & local factorization arithmetic -/

/-- Intersecting a Hall $\pi$-subgroup `H` of a finite group `G` with a normal subgroup `N ◁ G`
yields a Hall $\pi$-subgroup `(H ⊓ N).subgroupOf N` of `N`. -/
theorem IsHallPiSubgroup.inf_normal_subgroupOf {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {H N : Subgroup G} [N.Normal] (hH : H.IsHallPiSubgroup π) :
    ((H ⊓ N).subgroupOf N).IsHallPiSubgroup π := by
  have hcomm : Commute (H : Set G) (N : Set G) :=
    commute_coe_of_le_normalizer_right le_normalizer_of_normal
  have hHN_loc : H.IsLocalFactorization N (H ⊔ N) :=
    isLocalFactorization_iff.mpr
      ⟨le_sup_left, le_sup_right, ((coe_sup_eq_mul_iff_commute H N).mpr hcomm).symm⟩
  have hNH_loc : N.IsLocalFactorization H (H ⊔ N) := hHN_loc.symm
  have hidx_eq :
      (H.subgroupOf (H ⊔ N)).index = ((H ⊓ N).subgroupOf N).index := by
    have hidx := hNH_loc.isFactorization_subgroupOf.index_right_eq_relIndex
    have hinf : N.subgroupOf (H ⊔ N) ⊓ H.subgroupOf (H ⊔ N) = (H ⊓ N).subgroupOf (H ⊔ N) := by
      rw [inf_comm]
      rfl
    rw [hinf, Subgroup.relIndex_subgroupOf le_sup_right, Subgroup.relIndex] at hidx
    exact hidx
  have hH_sub : (H.subgroupOf (H ⊔ N)).IsHallPiSubgroup π := hH.subgroupOf le_sup_left
  refine isHallPiSubgroup_iff_of_finite.mpr ⟨?_, fun p hp hpπ hdvd ↦ ?_⟩
  · exact (hH.isPiGroup.to_le inf_le_left).of_equiv (subgroupOfEquivOfLe inf_le_right).symm
  · exact hH_sub.not_dvd_index hp hpπ (hidx_eq ▸ hdvd)

/-- General subgroup product-cardinality identity for arbitrary subgroups `P, Q ≤ G`:
`Nat.card ↥((P : Set G) * (Q : Set G)) * Nat.card ↥(P ⊓ Q) = Nat.card P * Nat.card Q`. -/
theorem natCard_mul_coe_mul_inf {G : Type*} [Group G] (P Q : Subgroup G) :
    Nat.card ↥((P : Set G) * (Q : Set G)) * Nat.card ↥(P ⊓ Q) = Nat.card P * Nat.card Q := by
  classical
  let f : P × Q → ↥((P : Set G) * (Q : Set G)) :=
    fun x ↦ ⟨(x.1 : G) * x.2, Set.mul_mem_mul x.1.2 x.2.2⟩
  let e : ↥((P : Set G) * (Q : Set G)) × ↥(P ⊓ Q) ≃ P × Q :=
    (Equiv.sigmaEquivProd ↥((P : Set G) * (Q : Set G)) ↥(P ⊓ Q)).symm.trans <|
      (Equiv.sigmaCongrRight fun y ↦
        let hy := Set.mem_mul.mp y.2
        let a₀ := hy.choose
        let ha₀ := hy.choose_spec
        let b₀ := ha₀.2.choose
        let hb₀ := ha₀.2.choose_spec
        (mulFiberEquiv ha₀.1 hb₀.1).trans
          (Equiv.subtypeEquivRight fun _ ↦ by
            rw [Subtype.ext_iff]
            exact Eq.congr_right hb₀.2)).trans
        (Equiv.sigmaFiberEquiv f)
  simpa only [Nat.card_prod] using Nat.card_congr e

/-- Arithmetic local-factorization criterion: if `G = A B`, `H` is a Hall $\pi$-subgroup of `G`,
and `A₁ ≤ A ⊓ H`, `B₁ ≤ B ⊓ H` have cardinalities `Nat.piPart π (Nat.card A)` and
`Nat.piPart π (Nat.card B)`, then `A₁` and `B₁` locally factor `H`. -/
theorem IsFactorization.isLocalFactorization_of_natCard_eq_piPart {G : Type*} [Group G] [Finite G]
    {π : Set ℕ} {A B H A₁ B₁ : Subgroup G} (hAB : A.IsFactorization B)
    (hH : H.IsHallPiSubgroup π) (hA₁A : A₁ ≤ A) (hA₁H : A₁ ≤ H)
    (hA₁_card : Nat.card A₁ = Nat.piPart π (Nat.card A)) (hB₁B : B₁ ≤ B) (hB₁H : B₁ ≤ H)
    (hB₁_card : Nat.card B₁ = Nat.piPart π (Nat.card B)) :
    A₁.IsLocalFactorization B₁ H := by
  have hmul_sub : (A₁ : Set G) * (B₁ : Set G) ⊆ (H : Set G) := mul_subset hA₁H hB₁H
  have hcard_mul :
      Nat.card ↥((A₁ : Set G) * (B₁ : Set G)) * Nat.card ↥(A₁ ⊓ B₁) =
        Nat.card H * Nat.piPart π (Nat.card ↥(A ⊓ B)) := by
    calc
      Nat.card ↥((A₁ : Set G) * (B₁ : Set G)) * Nat.card ↥(A₁ ⊓ B₁)
          = Nat.card A₁ * Nat.card B₁ := natCard_mul_coe_mul_inf A₁ B₁
      _ = Nat.piPart π (Nat.card A) * Nat.piPart π (Nat.card B) := by rw [hA₁_card, hB₁_card]
      _ = Nat.piPart π (Nat.card A * Nat.card B) :=
          (Nat.piPart_mul π Nat.card_pos.ne' Nat.card_pos.ne').symm
      _ = Nat.piPart π (Nat.card G * Nat.card ↥(A ⊓ B)) := by rw [hAB.card_mul_card_inf]
      _ = Nat.piPart π (Nat.card G) * Nat.piPart π (Nat.card ↥(A ⊓ B)) :=
          Nat.piPart_mul π Nat.card_pos.ne' Nat.card_pos.ne'
      _ = Nat.card H * Nat.piPart π (Nat.card ↥(A ⊓ B)) := by rw [hH.natCard_eq_piPart]
  have hinf_pi : IsPiGroup π ↥(A₁ ⊓ B₁) := hH.isPiGroup.to_le (inf_le_left.trans hA₁H)
  have hinf_le : Nat.card ↥(A₁ ⊓ B₁) ≤ Nat.piPart π (Nat.card ↥(A ⊓ B)) :=
    Nat.piPart_le_of_dvd_of_prime_dvd Nat.card_pos (card_dvd_of_le (inf_le_inf hA₁A hB₁B))
      (isPiGroup_iff_prime_dvd_card.mp hinf_pi)
  have hH_le_mul : Nat.card H ≤ Nat.card ↥((A₁ : Set G) * (B₁ : Set G)) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := ↥(A₁ ⊓ B₁)))
    calc
      Nat.card H * Nat.card ↥(A₁ ⊓ B₁)
          ≤ Nat.card H * Nat.piPart π (Nat.card ↥(A ⊓ B)) := Nat.mul_le_mul_left _ hinf_le
      _ = Nat.card ↥((A₁ : Set G) * (B₁ : Set G)) * Nat.card ↥(A₁ ⊓ B₁) := hcard_mul.symm
  have hncard_le : ((H : Set G)).ncard ≤ ((A₁ : Set G) * (B₁ : Set G)).ncard := by
    simpa only [← SetLike.coe_sort_coe, Nat.card_coe_set_eq] using hH_le_mul
  exact isLocalFactorization_iff.mpr
    ⟨hA₁H, hB₁H, Set.eq_of_subset_of_ncard_le hmul_sub hncard_le (Set.toFinite _)⟩

/-- Hall criterion for local factorization: if `G = A B`, `H` is a Hall $\pi$-subgroup of `G`,
and `A₁ ≤ A ⊓ H`, `B₁ ≤ B ⊓ H` are Hall $\pi$-subgroups of `A` and `B` respectively, then `A₁` and
`B₁` locally factor `H`. -/
theorem IsFactorization.isLocalFactorization_of_isHallPiSubgroup {G : Type*} [Group G] [Finite G]
    {π : Set ℕ} {A B H A₁ B₁ : Subgroup G} (hAB : A.IsFactorization B)
    (hH : H.IsHallPiSubgroup π) (hA₁A : A₁ ≤ A) (hA₁H : A₁ ≤ H)
    (hA₁ : (A₁.subgroupOf A).IsHallPiSubgroup π) (hB₁B : B₁ ≤ B) (hB₁H : B₁ ≤ H)
    (hB₁ : (B₁.subgroupOf B).IsHallPiSubgroup π) :
    A₁.IsLocalFactorization B₁ H := by
  have hA₁_card : Nat.card A₁ = Nat.piPart π (Nat.card A) :=
    (Nat.card_congr (subgroupOfEquivOfLe hA₁A).symm.toEquiv).trans hA₁.natCard_eq_piPart
  have hB₁_card : Nat.card B₁ = Nat.piPart π (Nat.card B) :=
    (Nat.card_congr (subgroupOfEquivOfLe hB₁B).symm.toEquiv).trans hB₁.natCard_eq_piPart
  exact hAB.isLocalFactorization_of_natCard_eq_piPart
    hH hA₁A hA₁H hA₁_card hB₁B hB₁H hB₁_card

/-! ### 3. Trifactorizations (`G = K C = K D = D C`) -/

section Trifactorization

variable {G : Type*} [Group G]

/-- Three subgroups `K, C, D ≤ G` form a *global trifactorization* of `G` (`G = K C = K D = D C`)
if each pair among `{K, C, D}` factorizes `G`. -/
def IsTrifactorization (K C D : Subgroup G) : Prop :=
  K.IsFactorization C ∧ K.IsFactorization D ∧ D.IsFactorization C

/-- Definitional expansion of `Subgroup.IsTrifactorization`. -/
theorem isTrifactorization_def (K C D : Subgroup G) :
    K.IsTrifactorization C D = (K.IsFactorization C ∧ K.IsFactorization D ∧ D.IsFactorization C) :=
  rfl

/-- Logical characterization of `Subgroup.IsTrifactorization`. -/
@[simp, grind =]
theorem isTrifactorization_iff {K C D : Subgroup G} :
    K.IsTrifactorization C D ↔ K.IsFactorization C ∧ K.IsFactorization D ∧ D.IsFactorization C :=
  Iff.rfl

/-- First factor pair `G = K C` of a trifactorization `K.IsTrifactorization C D`. -/
theorem IsTrifactorization.kc {K C D : Subgroup G} (h : K.IsTrifactorization C D) :
    K.IsFactorization C :=
  h.1

/-- Second factor pair `G = K D` of a trifactorization `K.IsTrifactorization C D`. -/
theorem IsTrifactorization.kd {K C D : Subgroup G} (h : K.IsTrifactorization C D) :
    K.IsFactorization D :=
  h.2.1

/-- Third factor pair `G = D C` of a trifactorization `K.IsTrifactorization C D`. -/
theorem IsTrifactorization.dc {K C D : Subgroup G} (h : K.IsTrifactorization C D) :
    D.IsFactorization C :=
  h.2.2

/-- Reversed first factor pair `G = C K` of a trifactorization `K.IsTrifactorization C D`. -/
theorem IsTrifactorization.ck {K C D : Subgroup G} (h : K.IsTrifactorization C D) :
    C.IsFactorization K :=
  h.kc.symm

/-- Reversed second factor pair `G = D K` of a trifactorization `K.IsTrifactorization C D`. -/
theorem IsTrifactorization.dk {K C D : Subgroup G} (h : K.IsTrifactorization C D) :
    D.IsFactorization K :=
  h.kd.symm

/-- Reversed third factor pair `G = C D` of a trifactorization `K.IsTrifactorization C D`. -/
theorem IsTrifactorization.cd {K C D : Subgroup G} (h : K.IsTrifactorization C D) :
    C.IsFactorization D :=
  h.dc.symm

/-- Group isomorphisms preserve and reflect global trifactorizations. -/
theorem isTrifactorization_map_mulEquiv_iff {G' : Type*} [Group G'] {K C D : Subgroup G}
    (e : G ≃* G') :
    (K.map (e : G →* G')).IsTrifactorization (C.map (e : G →* G')) (D.map (e : G →* G')) ↔
      K.IsTrifactorization C D := by
  simp only [isTrifactorization_iff, isFactorization_map_mulEquiv_iff]

/-- Four subgroups `K, C, D, H ≤ G` form a *local trifactorization* of `H`
(`H = K C = K D = D C`) if every pair among `{K, C, D}` locally factorizes `H`. -/
def IsLocalTrifactorization (K C D H : Subgroup G) : Prop :=
  K.IsLocalFactorization C H ∧ K.IsLocalFactorization D H ∧ D.IsLocalFactorization C H

/-- Definitional expansion of `Subgroup.IsLocalTrifactorization`. -/
theorem isLocalTrifactorization_def (K C D H : Subgroup G) :
    K.IsLocalTrifactorization C D H =
      (K.IsLocalFactorization C H ∧ K.IsLocalFactorization D H ∧ D.IsLocalFactorization C H) :=
  rfl

/-- Logical characterization of `Subgroup.IsLocalTrifactorization`. -/
@[simp, grind =]
theorem isLocalTrifactorization_iff {K C D H : Subgroup G} :
    K.IsLocalTrifactorization C D H ↔
      K.IsLocalFactorization C H ∧ K.IsLocalFactorization D H ∧ D.IsLocalFactorization C H :=
  Iff.rfl

/-- First local factor pair `H = K C` of a local trifactorization. -/
theorem IsLocalTrifactorization.kc {K C D H : Subgroup G} (h : K.IsLocalTrifactorization C D H) :
    K.IsLocalFactorization C H :=
  h.1

/-- Second local factor pair `H = K D` of a local trifactorization. -/
theorem IsLocalTrifactorization.kd {K C D H : Subgroup G} (h : K.IsLocalTrifactorization C D H) :
    K.IsLocalFactorization D H :=
  h.2.1

/-- Third local factor pair `H = D C` of a local trifactorization. -/
theorem IsLocalTrifactorization.dc {K C D H : Subgroup G} (h : K.IsLocalTrifactorization C D H) :
    D.IsLocalFactorization C H :=
  h.2.2

/-- Reversed first local factor pair `H = C K` of a local trifactorization. -/
theorem IsLocalTrifactorization.ck {K C D H : Subgroup G} (h : K.IsLocalTrifactorization C D H) :
    C.IsLocalFactorization K H :=
  h.kc.symm

/-- Reversed second local factor pair `H = D K` of a local trifactorization. -/
theorem IsLocalTrifactorization.dk {K C D H : Subgroup G} (h : K.IsLocalTrifactorization C D H) :
    D.IsLocalFactorization K H :=
  h.kd.symm

/-- Reversed third local factor pair `H = C D` of a local trifactorization. -/
theorem IsLocalTrifactorization.cd {K C D H : Subgroup G} (h : K.IsLocalTrifactorization C D H) :
    C.IsLocalFactorization D H :=
  h.dc.symm

/-- A local trifactorization of `⊤` is equivalent to a global trifactorization of `G`. -/
theorem isLocalTrifactorization_top_iff {K C D : Subgroup G} :
    K.IsLocalTrifactorization C D ⊤ ↔ K.IsTrifactorization C D := by
  simp only [isLocalTrifactorization_iff, isLocalFactorization_top_iff, isTrifactorization_iff]

/-- Local-to-global bridge for trifactorizations: for `K, C, D ≤ H`, `(K, C, D)` locally
trifactorize `H` in `G` if and only if their `subgroupOf H` images globally trifactorize `H`. -/
theorem isLocalTrifactorization_iff_isTrifactorization_subgroupOf {K C D H : Subgroup G}
    (hKH : K ≤ H) (hCH : C ≤ H) (hDH : D ≤ H) :
    K.IsLocalTrifactorization C D H ↔
      (K.subgroupOf H).IsTrifactorization (C.subgroupOf H) (D.subgroupOf H) := by
  simp only [isLocalTrifactorization_iff, isTrifactorization_iff,
    isLocalFactorization_iff_isFactorization_subgroupOf hKH hCH,
    isLocalFactorization_iff_isFactorization_subgroupOf hKH hDH,
    isLocalFactorization_iff_isFactorization_subgroupOf hDH hCH]

/-- View a local trifactorization of `H` as a global trifactorization inside `H`. -/
theorem IsLocalTrifactorization.isTrifactorization_subgroupOf {K C D H : Subgroup G}
    (h : K.IsLocalTrifactorization C D H) :
    (K.subgroupOf H).IsTrifactorization (C.subgroupOf H) (D.subgroupOf H) :=
  (isLocalTrifactorization_iff_isTrifactorization_subgroupOf
    h.kc.left_le h.kc.right_le h.kd.right_le).mp h

end Trifactorization

end Subgroup

namespace Group

/-- A group `G` is *trifactorised* (`Group.IsTrifactorised G`) if it admits three subgroups
`K, C, D ≤ G` forming a trifactorization `G = K C = K D = D C`. -/
def IsTrifactorised (G : Type*) [Group G] : Prop :=
  ∃ K C D : Subgroup G, K.IsTrifactorization C D

/-- Definitional expansion of `Group.IsTrifactorised`. -/
theorem isTrifactorised_def (G : Type*) [Group G] :
    IsTrifactorised G = ∃ K C D : Subgroup G, K.IsTrifactorization C D :=
  rfl

/-- Logical characterization of `Group.IsTrifactorised`. -/
@[simp, grind =]
theorem isTrifactorised_iff {G : Type*} [Group G] :
    IsTrifactorised G ↔ ∃ K C D : Subgroup G, K.IsTrifactorization C D :=
  Iff.rfl

end Group

namespace MulEquiv

/-- Group isomorphisms preserve `Group.IsTrifactorised`. -/
theorem isTrifactorised_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsTrifactorised G ↔ Group.IsTrifactorised H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨K, C, D, htri⟩ := Group.isTrifactorised_iff.mp h
    exact Group.isTrifactorised_iff.mpr
      ⟨K.map e.toMonoidHom, C.map e.toMonoidHom, D.map e.toMonoidHom,
        (Subgroup.isTrifactorization_map_mulEquiv_iff e).mpr htri⟩
  · obtain ⟨K, C, D, htri⟩ := Group.isTrifactorised_iff.mp h
    exact Group.isTrifactorised_iff.mpr
      ⟨K.map e.symm.toMonoidHom, C.map e.symm.toMonoidHom, D.map e.symm.toMonoidHom,
        (Subgroup.isTrifactorization_map_mulEquiv_iff e.symm).mpr htri⟩

end MulEquiv

/-! ### 4. Huppert VI.4.6 (`exists_isHallPiSubgroup_isLocalFactorization`) -/

namespace Subgroup

private lemma conj_smul_map_subgroupOf_le {G : Type*} [Group G] {A : Subgroup G}
    {A₀ : Subgroup A} {g : G} (hg : g ∈ A) :
    MulAut.conj g • A₀.map A.subtype ≤ A := by
  intro x hx
  rw [mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv] at hx
  have hmem : MulAut.conj g⁻¹ x ∈ A := map_subtype_le A₀ hx
  have hcalc : x = g * MulAut.conj g⁻¹ x * g⁻¹ := by
    rw [MulAut.conj_apply]
    group
  exact hcalc ▸ A.mul_mem (A.mul_mem hg hmem) (A.inv_mem hg)

private lemma isHallPiSubgroup_conj_smul_map_subgroupOf {G : Type*} [Group G] {π : Set ℕ}
    {A : Subgroup G} {A₀ : Subgroup A} (hA₀ : A₀.IsHallPiSubgroup π) {g : G} (hg : g ∈ A) :
    ((MulAut.conj g • A₀.map A.subtype).subgroupOf A).IsHallPiSubgroup π := by
  have heq : (MulAut.conj g • A₀.map A.subtype).subgroupOf A =
      MulAut.conj (⟨g, hg⟩ : A) • A₀ := by
    ext x
    rw [mem_subgroupOf, mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, MulAut.smul_def, ← map_inv, ← map_inv]
    have hval : ((MulAut.conj (⟨g, hg⟩ : A)⁻¹ x : A) : G) = MulAut.conj g⁻¹ (x : G) := by
      simp
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := mem_map.mp hx
      have hy_eq : y = MulAut.conj (⟨g, hg⟩ : A)⁻¹ x := Subtype.ext (hyx.trans hval.symm)
      exact hy_eq ▸ hy
    · intro hx
      exact mem_map.mpr ⟨MulAut.conj (⟨g, hg⟩ : A)⁻¹ x, hx, hval⟩
  rw [heq]
  exact hA₀.conj_smul ⟨g, hg⟩

/-- **Huppert VI.4.6**: if a finite group `G` factorizes as `G = A B` and `G`, `A`, `B` all satisfy
`Group.SatisfiesPiSylow π`, then there exist Hall $\pi$-subgroups `G_π ≤ G`, `A_π ≤ A`, and
`B_π ≤ B` such that `A_π` and `B_π` locally factor `G_π` (`G_π = A_π B_π`). -/
theorem IsFactorization.exists_isHallPiSubgroup_isLocalFactorization
    {G : Type*} [Group G] [Finite G] (π : Set ℕ) {A B : Subgroup G}
    (hAB : A.IsFactorization B)
    (hG : Group.SatisfiesPiSylow π G)
    (hA : Group.SatisfiesPiSylow π A)
    (hB : Group.SatisfiesPiSylow π B) :
    ∃ G_π A_π B_π : Subgroup G,
      G_π.IsHallPiSubgroup π ∧
      A_π ≤ A ∧ (A_π.subgroupOf A).IsHallPiSubgroup π ∧
      B_π ≤ B ∧ (B_π.subgroupOf B).IsHallPiSubgroup π ∧
      A_π.IsLocalFactorization B_π G_π := by
  obtain ⟨A₀, hA₀⟩ := hA.exists_isHallPiSubgroup
  obtain ⟨B₀, hB₀⟩ := hB.exists_isHallPiSubgroup
  have hA₀_pi : IsPiGroup π (A₀.map A.subtype) :=
    hA₀.isPiGroup.of_equiv (A₀.equivMapOfInjective A.subtype A.subtype_injective)
  have hB₀_pi : IsPiGroup π (B₀.map B.subtype) :=
    hB₀.isPiGroup.of_equiv (B₀.equivMapOfInjective B.subtype B.subtype_injective)
  obtain ⟨H₀, hH₀, hA₀H₀⟩ := hG.exists_le_isHallPiSubgroup hA₀_pi
  obtain ⟨H₁, hH₁, hB₀H₁⟩ := hG.exists_le_isHallPiSubgroup hB₀_pi
  obtain ⟨g, hg⟩ := hG.exists_conj_eq hH₁ hH₀
  obtain ⟨a, ha, b, hb, hab⟩ := hAB.exists_mul_eq g
  let G_π : Subgroup G := MulAut.conj a⁻¹ • H₀
  let A_π : Subgroup G := MulAut.conj a⁻¹ • A₀.map A.subtype
  let B_π : Subgroup G := MulAut.conj b • B₀.map B.subtype
  have hG_π : G_π.IsHallPiSubgroup π := hH₀.conj_smul a⁻¹
  have hA_π_le_A : A_π ≤ A := conj_smul_map_subgroupOf_le (A.inv_mem ha)
  have hB_π_le_B : B_π ≤ B := conj_smul_map_subgroupOf_le hb
  have hA_π_hall : (A_π.subgroupOf A).IsHallPiSubgroup π :=
    isHallPiSubgroup_conj_smul_map_subgroupOf hA₀ (A.inv_mem ha)
  have hB_π_hall : (B_π.subgroupOf B).IsHallPiSubgroup π :=
    isHallPiSubgroup_conj_smul_map_subgroupOf hB₀ hb
  have hA_π_le_G : A_π ≤ G_π := smul_mono_right (MulAut.conj a⁻¹) hA₀H₀
  have hB_π_le_G : B_π ≤ G_π := by
    have hconj_eq : MulAut.conj b • H₁ = G_π := by
      have hmul : MulAut.conj a • (MulAut.conj b • H₁) = H₀ := by
        simpa [← mul_smul, ← map_mul, hab] using hg
      change MulAut.conj b • H₁ = MulAut.conj a⁻¹ • H₀
      rw [← hmul, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    exact hconj_eq ▸ smul_mono_right (MulAut.conj b) hB₀H₁
  exact ⟨G_π, A_π, B_π, hG_π, hA_π_le_A, hA_π_hall, hB_π_le_B, hB_π_hall,
    hAB.isLocalFactorization_of_isHallPiSubgroup
      hG_π hA_π_le_A hA_π_le_G hA_π_hall hB_π_le_B hB_π_le_G hB_π_hall⟩

/-- Normal-factor trifactorization corollary of Huppert VI.4.6: if `G` is finite and
trifactorized by `K, C, D` with `K ◁ G`, and `G, C, D` satisfy `Group.SatisfiesPiSylow π`, then
`G_π = K_π C_π = K_π D_π = D_π C_π` where `K_π = G_π ⊓ K`. -/
theorem IsTrifactorization.exists_isHallPiSubgroup_isLocalTrifactorization
    {G : Type*} [Group G] [Finite G] (π : Set ℕ) {K C D : Subgroup G}
    [K.Normal] (hKCD : K.IsTrifactorization C D)
    (hG : Group.SatisfiesPiSylow π G)
    (hC : Group.SatisfiesPiSylow π C)
    (hD : Group.SatisfiesPiSylow π D) :
    ∃ G_π K_π C_π D_π : Subgroup G,
      G_π.IsHallPiSubgroup π ∧
      K_π ≤ K ∧ (K_π.subgroupOf K).IsHallPiSubgroup π ∧
      C_π ≤ C ∧ (C_π.subgroupOf C).IsHallPiSubgroup π ∧
      D_π ≤ D ∧ (D_π.subgroupOf D).IsHallPiSubgroup π ∧
      K_π.IsLocalTrifactorization C_π D_π G_π := by
  obtain ⟨G_π, D_π, C_π, hG_π, hD_π_le_D, hD_π_hall, hC_π_le_C, hC_π_hall, hD_loc⟩ :=
    hKCD.dc.exists_isHallPiSubgroup_isLocalFactorization π hG hD hC
  let K_π : Subgroup G := G_π ⊓ K
  have hK_π_le_K : K_π ≤ K := inf_le_right
  have hK_π_le_G : K_π ≤ G_π := inf_le_left
  have hK_π_hall : (K_π.subgroupOf K).IsHallPiSubgroup π := hG_π.inf_normal_subgroupOf
  have hKC_loc : K_π.IsLocalFactorization C_π G_π :=
    hKCD.kc.isLocalFactorization_of_isHallPiSubgroup hG_π hK_π_le_K hK_π_le_G hK_π_hall
      hC_π_le_C hD_loc.right_le hC_π_hall
  have hKD_loc : K_π.IsLocalFactorization D_π G_π :=
    hKCD.kd.isLocalFactorization_of_isHallPiSubgroup hG_π hK_π_le_K hK_π_le_G hK_π_hall
      hD_π_le_D hD_loc.left_le hD_π_hall
  exact ⟨G_π, K_π, C_π, D_π, hG_π, hK_π_le_K, hK_π_hall, hC_π_le_C, hC_π_hall,
    hD_π_le_D, hD_π_hall, isLocalTrifactorization_iff.mpr ⟨hKC_loc, hKD_loc, hD_loc⟩⟩

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- The $8$-element dihedral subgroup $\langle (0\;1\;2\;3), (0\;2) \rangle$ inside
`Equiv.Perm (Fin 4)` (`S₄`). -/
def dihedralEightPermFour : Subgroup (Equiv.Perm (Fin 4)) :=
  closure ({finRotate 4, Equiv.swap (0 : Fin 4) 2} : Set (Equiv.Perm (Fin 4)))

/-- Definitional expansion of `Subgroup.dihedralEightPermFour`. -/
theorem dihedralEightPermFour_def :
    dihedralEightPermFour =
      closure ({finRotate 4, Equiv.swap (0 : Fin 4) 2} : Set (Equiv.Perm (Fin 4))) :=
  rfl

private lemma mem_dihedralEightPermFour_iff {σ : Equiv.Perm (Fin 4)} :
    σ ∈ dihedralEightPermFour ↔ ∀ i : Fin 4, σ (i + 2) = σ i + 2 := by
  let r : Equiv.Perm (Fin 4) := finRotate 4
  let s : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
  let P : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {τ : Equiv.Perm (Fin 4) | ∀ i : Fin 4, τ (i + 2) = τ i + 2}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {a b} ha hb i ↦ by
        simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at ha hb ⊢
        rw [hb i, ha (b i)]
      inv_mem' := fun {a} ha i ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        apply a.injective
        rw [ha (a⁻¹ i)]
        change a (a.symm (i + 2)) = a (a.symm i) + 2
        simp }
  have hrP : r ∈ P := by
    change ∀ i : Fin 4, finRotate 4 (i + 2) = finRotate 4 i + 2
    decide
  have hsP : s ∈ P := by
    change ∀ i : Fin 4, Equiv.swap (0 : Fin 4) 2 (i + 2) = Equiv.swap (0 : Fin 4) 2 i + 2
    decide
  have hDP : dihedralEightPermFour ≤ P := by
    rw [dihedralEightPermFour_def, closure_le]
    rintro τ (rfl | rfl)
    · exact hrP
    · exact hsP
  have hPD : P ≤ dihedralEightPermFour := by
    intro τ hτ
    have hcases : ∀ x : Equiv.Perm (Fin 4), (∀ i : Fin 4, x (i + 2) = x i + 2) →
        x = 1 ∨ x = r ∨ x = r ^ 2 ∨ x = r ^ 3 ∨
        x = s ∨ x = s * r ∨ x = s * r ^ 2 ∨ x = s * r ^ 3 := by
      decide
    have hrD : r ∈ dihedralEightPermFour := subset_closure (Or.inl rfl)
    have hsD : s ∈ dihedralEightPermFour := subset_closure (Or.inr rfl)
    rcases hcases τ hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dihedralEightPermFour.one_mem
    · exact hrD
    · exact pow_mem hrD 2
    · exact pow_mem hrD 3
    · exact hsD
    · exact dihedralEightPermFour.mul_mem hsD hrD
    · exact dihedralEightPermFour.mul_mem hsD (pow_mem hrD 2)
    · exact dihedralEightPermFour.mul_mem hsD (pow_mem hrD 3)
  have heq : dihedralEightPermFour = P := le_antisymm hDP hPD
  rw [heq]
  rfl

/-- `Subgroup.dihedralEightPermFour` has order `8` in `Equiv.Perm (Fin 4)`. -/
theorem natCard_dihedralEightPermFour : Nat.card dihedralEightPermFour = 8 := by
  classical
  have heq : (dihedralEightPermFour : Set (Equiv.Perm (Fin 4))).toFinset =
      Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ ∀ i : Fin 4, σ (i + 2) = σ i + 2 := by
    ext σ
    simp only [Set.mem_toFinset, SetLike.mem_coe, mem_dihedralEightPermFour_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard_fin :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        ∀ i : Fin 4, σ (i + 2) = σ i + 2).card = 8 := by
    decide
  rw [← SetLike.coe_sort_coe, Nat.card_eq_card_toFinset, heq, hcard_fin]

private lemma piPart_singleton_two_eq (n k m : ℕ) (hm : ¬ 2 ∣ m) (hm0 : m ≠ 0)
    (hn : n = 2 ^ k * m) : Nat.piPart {2} n = 2 ^ k := by
  classical
  have h2k0 : 2 ^ k ≠ 0 := by positivity
  rw [hn, Nat.piPart_mul {2} h2k0 hm0]
  have h1 : Nat.piPart {2} (2 ^ k) = 2 ^ k := by
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [Nat.piPart_def]
      have hpf : (2 ^ k).primeFactors.filter (· ∈ ({2} : Set ℕ)) = {2} := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Set.mem_singleton_iff,
          Finset.mem_singleton]
        refine ⟨fun h ↦ h.2, ?_⟩
        rintro rfl
        exact ⟨⟨Nat.prime_two, dvd_pow_self 2 hk, h2k0⟩, rfl⟩
      rw [hpf, Finset.prod_singleton, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Nat.prime_two.factorization_self, mul_one]
  have h2 : Nat.piPart {2} m = 1 := by
    rw [Nat.piPart_def]
    have hpf : m.primeFactors.filter (· ∈ ({2} : Set ℕ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      rintro rfl
      exact hm hdvd
    rw [hpf, Finset.prod_empty]
  rw [h1, h2, mul_one]

private lemma isFactorization_alternatingGroup_of_mem_sign_neg_one {α : Type*} [Fintype α]
    [DecidableEq α] {H : Subgroup (Equiv.Perm α)} {t : Equiv.Perm α} (ht : t ∈ H)
    (ht_sign : Equiv.Perm.sign t = -1) :
    (alternatingGroup α).IsFactorization H := by
  refine isFactorization_iff_exists_mul_eq.mpr fun g ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
  · exact ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hg, 1, H.one_mem, mul_one g⟩
  · refine ⟨g * t⁻¹, Equiv.Perm.mem_alternatingGroup.mpr ?_, t, ht, inv_mul_cancel_right g t⟩
    rw [map_mul, map_inv, hg, ht_sign]
    decide

/-- Domain-authentic trifactorization witness on `Equiv.Perm (Fin 4)` (`S₄`, order `24`):
taking `K = alternatingGroup (Fin 4)` (normal, order `12`), `C = MulAction.stabilizer _ 3`
(order `6`), and `D = dihedralEightPermFour` (`D₈`, order `8`), all three pairs factorize `S₄`
with nontrivial pairwise intersections (`K ⊓ C ≠ ⊥`, `K ⊓ D ≠ ⊥`, `D ⊓ C ≠ ⊥`), so
`Group.IsTrifactorised (Equiv.Perm (Fin 4))`, and Huppert VI.4.6 produces a local `{2}`-Hall
trifactorization `G₂ = K₂ C₂ = K₂ D₂ = D₂ C₂` of order `8 = 4 · 2`. -/
theorem perm_fin_four_trifactorization_witness :
    let K : Subgroup (Equiv.Perm (Fin 4)) := alternatingGroup (Fin 4)
    let C : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)
    let D : Subgroup (Equiv.Perm (Fin 4)) := dihedralEightPermFour
    Nontrivial (Equiv.Perm (Fin 4)) ∧
      K.Normal ∧
      Nat.card K = 12 ∧ Nat.card C = 6 ∧ Nat.card D = 8 ∧
      K.IsTrifactorization C D ∧
      K ⊓ C ≠ ⊥ ∧ K ⊓ D ≠ ⊥ ∧ D ⊓ C ≠ ⊥ ∧
      Group.IsTrifactorised (Equiv.Perm (Fin 4)) ∧
      ∃ G₂ K₂ C₂ D₂ : Subgroup (Equiv.Perm (Fin 4)),
        G₂.IsHallPiSubgroup {2} ∧ Nat.card G₂ = 8 ∧
        K₂ ≤ K ∧ (K₂.subgroupOf K).IsHallPiSubgroup {2} ∧ Nat.card K₂ = 4 ∧
        C₂ ≤ C ∧ (C₂.subgroupOf C).IsHallPiSubgroup {2} ∧ Nat.card C₂ = 2 ∧
        D₂ ≤ D ∧ (D₂.subgroupOf D).IsHallPiSubgroup {2} ∧ Nat.card D₂ = 8 ∧
        K₂.IsLocalTrifactorization C₂ D₂ G₂ := by
  let K : Subgroup (Equiv.Perm (Fin 4)) := alternatingGroup (Fin 4)
  let C : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)
  let D : Subgroup (Equiv.Perm (Fin 4)) := dihedralEightPermFour
  have hs01_C : Equiv.swap (0 : Fin 4) 1 ∈ C := by
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
    decide
  have hs02_D : Equiv.swap (0 : Fin 4) 2 ∈ D := subset_closure (Or.inr rfl)
  have hKC : K.IsFactorization C :=
    isFactorization_alternatingGroup_of_mem_sign_neg_one hs01_C (by decide)
  have hKD : K.IsFactorization D :=
    isFactorization_alternatingGroup_of_mem_sign_neg_one hs02_D (by decide)
  have hCD : C.IsFactorization D := by
    refine (isFactorization_iff_exists_mul_eq.mpr fun σ ↦ ?_).symm
    have hrot4 : ∀ m : Fin 4, ((finRotate 4) ^ (m.val + 1)) 3 = m := by decide
    let b : Equiv.Perm (Fin 4) := (finRotate 4) ^ ((σ 3).val + 1)
    have hb : b ∈ D := pow_mem (subset_closure (Or.inl rfl)) ((σ 3).val + 1)
    have ha : b⁻¹ * σ ∈ C := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
      have hb3 : b 3 = σ 3 := hrot4 (σ 3)
      calc
        (b⁻¹ * σ) 3 = b⁻¹ (b 3) := congrArg (⇑b⁻¹) hb3.symm
        _ = 3 := b.symm_apply_apply 3
    exact ⟨b, hb, b⁻¹ * σ, ha, mul_inv_cancel_left b σ⟩
  have hKCD : K.IsTrifactorization C D := isTrifactorization_iff.mpr ⟨hKC, hKD, hCD.symm⟩
  have hKC_ne : K ⊓ C ≠ ⊥ := by
    let x : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hxK : x ∈ K := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    have hxC : x ∈ C := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
      decide
    intro hbot
    have hx1 : x = 1 := mem_bot.mp (hbot ▸ (show x ∈ K ⊓ C from ⟨hxK, hxC⟩))
    revert hx1
    decide
  have hKD_ne : K ⊓ D ≠ ⊥ := by
    let x : Equiv.Perm (Fin 4) := (finRotate 4) ^ (2 : ℕ)
    have hxK : x ∈ K := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    have hxD : x ∈ D := pow_mem (subset_closure (Or.inl rfl)) 2
    intro hbot
    have hx1 : x = 1 := mem_bot.mp (hbot ▸ (show x ∈ K ⊓ D from ⟨hxK, hxD⟩))
    revert hx1
    decide
  have hDC_ne : D ⊓ C ≠ ⊥ := by
    let x : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    have hxC : x ∈ C := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
      decide
    intro hbot
    have hx1 : x = 1 := mem_bot.mp (hbot ▸ (show x ∈ D ⊓ C from ⟨hs02_D, hxC⟩))
    revert hx1
    decide
  have hcardK : Nat.card K = 12 := alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)
  have hcardC : Nat.card C = 6 := by
    classical
    have heq : (C : Set (Equiv.Perm (Fin 4))).toFinset =
        Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 3 = 3 := by
      ext σ
      simp [C, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
    have hcard_fin :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ 3 = 3).card = 6 := by
      decide
    rw [← SetLike.coe_sort_coe, Nat.card_eq_card_toFinset, heq, hcard_fin]
  have hcardD : Nat.card D = 8 := natCard_dihedralEightPermFour
  have hS4_solv : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  have hG_sylow : Group.SatisfiesPiSylow {2} (Equiv.Perm (Fin 4)) :=
    Group.IsSolvable.satisfiesPiSylow {2}
  have hC_sylow : Group.SatisfiesPiSylow {2} C := Group.IsSolvable.satisfiesPiSylow {2}
  have hD_sylow : Group.SatisfiesPiSylow {2} D := Group.IsSolvable.satisfiesPiSylow {2}
  obtain ⟨G₂, K₂, C₂, D₂, hG₂, hK₂K, hK₂, hC₂C, hC₂, hD₂D, hD₂, htri_loc⟩ :=
    hKCD.exists_isHallPiSubgroup_isLocalTrifactorization {2} hG_sylow hC_sylow hD_sylow
  have hcardG₂ : Nat.card G₂ = 8 := by
    rw [hG₂.natCard_eq_piPart, Nat.card_perm, Nat.card_fin]
    exact piPart_singleton_two_eq _ 3 3 (by decide) (by decide) (by decide)
  have hcardK₂ : Nat.card K₂ = 4 := by
    rw [← Nat.card_congr (subgroupOfEquivOfLe hK₂K).toEquiv, hK₂.natCard_eq_piPart, hcardK]
    exact piPart_singleton_two_eq _ 2 3 (by decide) (by decide) (by decide)
  have hcardC₂ : Nat.card C₂ = 2 := by
    rw [← Nat.card_congr (subgroupOfEquivOfLe hC₂C).toEquiv, hC₂.natCard_eq_piPart, hcardC]
    exact piPart_singleton_two_eq _ 1 3 (by decide) (by decide) (by decide)
  have hcardD₂ : Nat.card D₂ = 8 := by
    rw [← Nat.card_congr (subgroupOfEquivOfLe hD₂D).toEquiv, hD₂.natCard_eq_piPart, hcardD]
    exact piPart_singleton_two_eq _ 3 1 (by decide) (by decide) (by decide)
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, inferInstance, hcardK, hcardC, hcardD,
    hKCD, hKC_ne, hKD_ne, hDC_ne, ⟨K, C, D, hKCD⟩,
    G₂, K₂, C₂, D₂, hG₂, hcardG₂, hK₂K, hK₂, hcardK₂, hC₂C, hC₂, hcardC₂,
    hD₂D, hD₂, hcardD₂, htri_loc⟩

/-- Domain-authentic Hall factorization witness on `Equiv.Perm (Fin 3)` (`S₃`, order `6`):
`A = alternatingGroup (Fin 3)` (order `3`) and `B = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)`
(order `2`) factorize `S₃`, and for every set of primes `π`, Huppert VI.4.6 yields Hall
$\pi$-subgroups `G_π, A_π, B_π` with `A_π.IsLocalFactorization B_π G_π`. -/
theorem perm_fin_three_hall_factorization_witness (π : Set ℕ) :
    let A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    let B : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap (0 : Fin 3) 1)
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      A.IsFactorization B ∧
      ∃ G_π A_π B_π : Subgroup (Equiv.Perm (Fin 3)),
        G_π.IsHallPiSubgroup π ∧
        A_π ≤ A ∧ (A_π.subgroupOf A).IsHallPiSubgroup π ∧
        B_π ≤ B ∧ (B_π.subgroupOf B).IsHallPiSubgroup π ∧
        A_π.IsLocalFactorization B_π G_π := by
  let A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  let B : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap (0 : Fin 3) 1)
  have hAB : A.IsFactorization B :=
    isFactorization_alternatingGroup_of_mem_sign_neg_one (mem_zpowers _) (by decide)
  have hS3_solv : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, hcard, hAB,
    hAB.exists_isHallPiSubgroup_isLocalFactorization π
      (Group.IsSolvable.satisfiesPiSylow π)
      (Group.IsSolvable.satisfiesPiSylow π)
      (Group.IsSolvable.satisfiesPiSylow π)⟩

end Witnesses

end Subgroup
