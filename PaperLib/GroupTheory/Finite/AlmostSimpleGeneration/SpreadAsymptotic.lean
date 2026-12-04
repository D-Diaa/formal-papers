module

public import PaperLib.GroupTheory.Finite.GeneratingGraph
public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.Order.TSolvable.AlternatingAut
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.Perm.SylowFive

/-!
# Lie-Type Simple Groups, CFSG Outer-Quotient Reduction, and $A_5$ Generating Graph

This module develops foundational definitions and proved reductions for finite simple groups of
Lie type, large almost simple groups with non-cyclic outer quotients, the generating graph of
$A_5$, and left-right inner-automorphism coset generation symmetry:

1. **Lie-type simple groups and CFSG reduction** (`PaperLib.Group.IsLieTypeSimple`,
   `PaperLib.Group.maxSporadicOrder`, `PaperLib.Group.isCyclic_outAut_alternatingGroup_fin`, and
   `PaperLib.Group.IsAlmostSimple` +
   `isLieTypeSimple_socle_of_not_isCyclic_quotient_of_gt_maxSporadicOrder`):
   finiteness, nonabelian simplicity, isomorphism invariance, and witnesses for
   `PaperLib.Group.IsLieTypeSimple` proved under standard Lean axioms; the Monster order upper
   bound $|\mathbb{M}|$ across all $26$ sporadic simple groups; cyclicity of $\mathrm{Out}(A_n)$
   for $n \ge 7$ proved under standard Lean axioms; and the `@[megatheorem_corollary]` reduction
   showing that any finite almost simple group $G$ with non-cyclic quotient $G / S$ and
   $|S| > |\mathbb{M}|$ has a finite simple socle $S$ of Lie type.
2. **Connectedness of $\Delta(A_5)$**
   (`PaperLib.Group.connected_nonIsolatedGeneratingGraph_alternatingGroup_fin_five`):
   proved under standard Lean axioms via common $5$-cycle generators across the $6$ Sylow
   $5$-subgroups of $A_5$.
3. **Left-right inner-automorphism coset generation symmetry**
   (`PaperLib.Group.natCard_cosetGen_left_eq_right`):
   equality of `Nat.card` for left and right inner-coset generation fibers
   $\{s \in S \mid \langle x, \mathrm{conj}(s) y \rangle = H\}$ and
   $\{t \in S \mid \langle x, y \mathrm{conj}(t) \rangle = H\}$.

## Main definitions

- `PaperLib.Group.IsLieTypeSimple`: predicate characterizing finite simple groups of Lie type.
- `PaperLib.Group.maxSporadicOrder`: maximum order among the $26$ sporadic simple groups
  ($|\mathbb{M}|$).

## Main results

- `PaperLib.Group.isLieTypeSimple_iff`, `PaperLib.MulEquiv.isLieTypeSimple_iff`,
  `PaperLib.Group.IsLieTypeSimple.finite`, `PaperLib.Group.IsLieTypeSimple.isNonabelianSimple`,
  `PaperLib.Group.isLieTypeSimple_validLieTypeIndex_group`,
  `PaperLib.Group.isLieTypeSimple_suzuki_eight`,
  `PaperLib.Group.not_isLieTypeSimple_multiplicative_zmod_two`.
- `PaperLib.Group.three_hundred_sixty_le_maxSporadicOrder`,
  `PaperLib.Group.sporadicName_expectedOrder_le_maxSporadicOrder`,
  `PaperLib.Group.isCyclic_outAut_alternatingGroup_fin`, and in `PaperLib.Group.IsAlmostSimple`,
  `isLieTypeSimple_socle_of_not_isCyclic_quotient_of_gt_maxSporadicOrder` (reduction to Lie type
  for large almost simple groups with non-cyclic outer quotient).
- `PaperLib.Group.connected_nonIsolatedGeneratingGraph_alternatingGroup_fin_five`.
- `PaperLib.Group.natCard_cosetGen_left_eq_right`.

## References

- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs, Vol. 40, Number 1, American Mathematical Society (1994).
  DOI: `10.1090/surv/040.1`, ISBN: `978-0-8218-0334-9`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics, Vol. 251, Springer
  (2009). DOI: `10.1007/978-1-84800-988-2`, ISBN: `978-1-84800-987-5`.
- T. Breuer, R. M. Guralnick, and W. M. Kantor, *Probabilistic generation of finite simple groups,
  II*, J. Algebra **320** (2008), 443–494. DOI: `10.1016/j.jalgebra.2007.10.028`.
- T. Breuer, R. M. Guralnick, A. Lucchini, A. Maróti, and G. P. Nagy, *Hamiltonian cycles in the
  generating graphs of finite groups*, Bull. London Math. Soc. **42** (2010), 621–633.
  DOI: `10.1112/blms/bdq017`.
-/

public section

namespace PaperLib

namespace Group

open _root_.Group

/-! ### 1. Lie-type simple groups and CFSG reduction for large almost simple groups -/

/-- A group $S$ is a **finite simple group of Lie type** if $S$ is a simple group and is
multiplicatively isomorphic to the classification carrier `d.Group` of some valid Lie-type index
`d : TauCeti.ValidLieTypeIndex` (untwisted Chevalley, twisted Steinberg, Suzuki, Ree, or the Tits
group ${}^2 F_4(2)'$). -/
@[expose] def IsLieTypeSimple (S : Type*) [Group S] : Prop :=
  IsSimpleGroup S ∧ ∃ d : TauCeti.ValidLieTypeIndex, Nonempty (S ≃* d.Group)

/-- Logical characterization unfolding `PaperLib.Group.IsLieTypeSimple`. -/
@[grind =]
theorem isLieTypeSimple_iff {S : Type*} [Group S] :
    IsLieTypeSimple S ↔
      IsSimpleGroup S ∧ ∃ d : TauCeti.ValidLieTypeIndex, Nonempty (S ≃* d.Group) := Iff.rfl

/-- Every group satisfying `PaperLib.Group.IsLieTypeSimple` is finite. -/
theorem IsLieTypeSimple.finite {S : Type*} [Group S] (h : IsLieTypeSimple S) : Finite S :=
  let ⟨_, d, ⟨e⟩⟩ := h
  Finite.of_equiv d.Group e.symm.toEquiv

/-- Every group satisfying `PaperLib.Group.IsLieTypeSimple` is a nonabelian simple group, since
every Lie-type carrier `d.Group` is a derived central quotient and no simple derived central
quotient is commutative. -/
theorem IsLieTypeSimple.isNonabelianSimple {S : Type*} [Group S] (h : IsLieTypeSimple S) :
    IsNonabelianSimple S := by
  obtain ⟨hS, d, ⟨e⟩⟩ := h
  have : IsSimpleGroup S := hS
  have : IsSimpleGroup d.Group := e.symm.isSimpleGroup
  exact IsNonabelianSimple.of_mulEquiv e.symm

/-- Positive witness: for every valid Lie-type index `d` whose carrier `d.Group` is simple,
`d.Group` satisfies `PaperLib.Group.IsLieTypeSimple`. -/
theorem isLieTypeSimple_validLieTypeIndex_group (d : TauCeti.ValidLieTypeIndex)
    [h : IsSimpleGroup d.Group] : IsLieTypeSimple d.Group :=
  ⟨h, d, ⟨MulEquiv.refl _⟩⟩

/-- Concrete nontrivial positive witness proved under standard Lean axioms: the Suzuki simple
group $\mathrm{Sz}(8)$ (`TauCeti.suzukiGroup 1`) is nonabelian simple and satisfies
`PaperLib.Group.IsLieTypeSimple`. -/
theorem isLieTypeSimple_suzuki_eight :
    IsNonabelianSimple ↥(TauCeti.suzukiGroup 1) ∧
      IsLieTypeSimple ↥(TauCeti.suzukiGroup 1) := by
  have hv : (TauCeti.LieTypeIndex.suzuki 1).Valid := by simp [TauCeti.LieTypeIndex.valid_iff]
  let d : TauCeti.ValidLieTypeIndex := ⟨.suzuki 1, hv⟩
  let e := TauCeti.ValidLieTypeIndex.suzukiGroupEquivGroupSuzuki 1 hv
  have : IsNonabelianSimple d.Group := TauCeti.ValidLieTypeIndex.isNonabelianSimple_suzuki hv
  have hns : IsNonabelianSimple ↥(TauCeti.suzukiGroup 1) := IsNonabelianSimple.of_mulEquiv e.symm
  exact ⟨hns, hns.toIsSimpleGroup, d, ⟨e⟩⟩

/-- Negative witness proved under standard Lean axioms: the prime-order cyclic group
`Multiplicative (ZMod 2)` does not satisfy `PaperLib.Group.IsLieTypeSimple`. -/
theorem not_isLieTypeSimple_multiplicative_zmod_two :
    ¬ IsLieTypeSimple (Multiplicative (ZMod 2)) :=
  fun h ↦ h.isNonabelianSimple.not_isMulCommutative inferInstance

/-- Maximum order among the $26$ sporadic simple groups, equal to the order of the Monster group
$\mathbb{M}$ (`TauCeti.SporadicName.M.expectedOrder`). -/
@[expose] def maxSporadicOrder : ℕ := TauCeti.SporadicName.M.expectedOrder

/-- The Monster group order `PaperLib.Group.maxSporadicOrder` is at least $|A_6| = 360$. -/
theorem three_hundred_sixty_le_maxSporadicOrder : 360 ≤ maxSporadicOrder :=
  le_trans (by decide : 360 ≤ 7920)
    TauCeti.SporadicName.M.seven_thousand_nine_hundred_twenty_le_expectedOrder

/-- Every sporadic simple group's expected order is bounded above by
`PaperLib.Group.maxSporadicOrder`. -/
theorem sporadicName_expectedOrder_le_maxSporadicOrder (s : TauCeti.SporadicName) :
    s.expectedOrder ≤ maxSporadicOrder := by
  dsimp only [maxSporadicOrder]
  cases s <;> norm_num

/-- Outer automorphism cyclicity of alternating groups of degree $n \ge 7$, proved under standard
Lean axioms: since $\mathrm{Aut}(A_n) \cong S_n$ (`alternatingGroup.mulAutEquivPerm`) and
$[S_n : A_n] = 2$, $\mathrm{Out}(A_n)$ has prime order $2$ and is therefore cyclic. -/
theorem isCyclic_outAut_alternatingGroup_fin {n : ℕ} (hn : 7 ≤ n) :
    IsCyclic (MulAut.OutAut (alternatingGroup (Fin n))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let eAut := alternatingGroup.mulAutEquivPerm hn
  have hmap : (alternatingGroup (Fin n)).map eAut.toMonoidHom =
      MulAut.innerAut (alternatingGroup (Fin n)) := by
    ext φ
    rw [Subgroup.mem_map, MulAut.mem_innerAut_iff]
    refine ⟨fun ⟨σ, hσ, hφ⟩ ↦ ⟨⟨σ, hσ⟩, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s.1, s.2, ?_⟩⟩
    · rw [← hφ]; ext; rfl
    · rw [← hs]; ext; rfl
  let eOut := QuotientGroup.congr (alternatingGroup (Fin n))
    (MulAut.innerAut (alternatingGroup (Fin n))) eAut hmap
  have hcard : Nat.card (MulAut.OutAut (alternatingGroup (Fin n))) = 2 := by
    rw [← Nat.card_congr eOut.toEquiv, ← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  exact isCyclic_of_prime_card hcard

/-- **CFSG reduction for large almost simple groups with non-cyclic outer quotient**: if $G$ is a
finite group with almost-simple socle $S \trianglelefteq G$ (`S.IsAlmostSimpleSocle`), non-cyclic
quotient $G / S$, and $|S| > |\mathbb{M}|$ (`maxSporadicOrder < Nat.card S`), then $S$ is a finite
simple group of Lie type (`PaperLib.Group.IsLieTypeSimple S`). -/
@[megatheorem_corollary]
theorem IsAlmostSimple.isLieTypeSimple_socle_of_not_isCyclic_quotient_of_gt_maxSporadicOrder
    {G : Type*} [Group G] [Finite G] {S : Subgroup G} [S.Normal]
    (hS : S.IsAlmostSimpleSocle) (hnc : ¬ IsCyclic (G ⧸ S))
    (hcard : maxSporadicOrder < Nat.card S) : IsLieTypeSimple S := by
  have hns : IsNonabelianSimple S := hS.isNonabelianSimple
  obtain ⟨i, hi_nc, ⟨eS⟩⟩ := TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple S
  cases i with
  | cyclic _ _ => exact (hi_nc trivial).elim
  | alternating n hn =>
    exfalso
    by_cases hn7 : 7 ≤ n
    · have : IsCyclic (MulAut.OutAut (alternatingGroup (Fin n))) :=
        isCyclic_outAut_alternatingGroup_fin hn7
      have : IsCyclic (MulAut.OutAut S) := isCyclic_of_surjective
        (MulAut.OutAut.congr eS.symm).toMonoidHom (MulAut.OutAut.congr eS.symm).surjective
      let eQ : (G ⧸ S) ≃* hS.quotientToOutAut.range :=
        MulEquiv.ofBijective hS.quotientToOutAut.rangeRestrict
          ⟨fun a b hab ↦ hS.quotientToOutAut_injective (congrArg Subtype.val hab),
            hS.quotientToOutAut.rangeRestrict_surjective⟩
      exact hnc (isCyclic_of_surjective eQ.symm.toMonoidHom eQ.symm.surjective)
    · have hcardS : Nat.card S ≤ 360 := by
        rw [Nat.card_congr eS.toEquiv,
          TauCeti.CFSGIndex.natCard_group_eq_expectedOrder_alternating n hn,
          TauCeti.CFSGIndex.expectedOrder_alternating]
        have hfac := (Nat.factorial_le (by omega : n ≤ 6)).trans (by decide : Nat.factorial 6 ≤ 720)
        omega
      have h360 := three_hundred_sixty_le_maxSporadicOrder
      omega
  | lie d => exact ⟨hns.toIsSimpleGroup, d, ⟨eS⟩⟩
  | sporadic s =>
    exfalso
    have hcardS : Nat.card S = s.expectedOrder := by
      rw [Nat.card_congr eS.toEquiv, (TauCeti.CFSGIndex.sporadic s).natCard_group_eq_expectedOrder,
        TauCeti.CFSGIndex.expectedOrder_sporadic]
    have hle := sporadicName_expectedOrder_le_maxSporadicOrder s
    omega

/-! ### 2. Connectedness of the non-isolated generating graph of $A_5$ -/

private def sylowFiveGenPerm : Fin 6 → Equiv.Perm (Fin 5)
  | 0 => Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  | 1 => Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 1
  | 2 => Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1
  | 3 => Equiv.swap 0 2 * Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 1
  | 4 => Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 4 * Equiv.swap 0 1
  | 5 => Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 1

private lemma sylowFiveGenPerm_mem_alternatingGroup (i : Fin 6) :
    sylowFiveGenPerm i ∈ alternatingGroup (Fin 5) := by
  fin_cases i <;> exact Equiv.Perm.mem_alternatingGroup.mpr (by decide)

private def sylowFiveGenA5 (i : Fin 6) : alternatingGroup (Fin 5) :=
  ⟨sylowFiveGenPerm i, sylowFiveGenPerm_mem_alternatingGroup i⟩

private lemma orderOf_sylowFiveGenPerm (i : Fin 6) : orderOf (sylowFiveGenPerm i) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine orderOf_eq_prime (by fin_cases i <;> (ext j; fin_cases j <;> decide)) fun h1 ↦ ?_
  have h0 := congrArg (fun f : Equiv.Perm (Fin 5) ↦ f 0) h1
  fin_cases i <;> exact absurd h0 (by decide)

private lemma orderOf_sylowFiveGenA5 (i : Fin 6) : orderOf (sylowFiveGenA5 i) = 5 :=
  (Subgroup.orderOf_mk (sylowFiveGenPerm i) (sylowFiveGenPerm_mem_alternatingGroup i)).trans
    (orderOf_sylowFiveGenPerm i)

private lemma sylowFiveGenA5_pow_five (i : Fin 6) : sylowFiveGenA5 i ^ (5 : ℕ) = 1 := by
  have h := pow_orderOf_eq_one (sylowFiveGenA5 i)
  rwa [orderOf_sylowFiveGenA5 i] at h

private lemma sylowFiveGenA5_pow_four (i : Fin 6) :
    sylowFiveGenA5 i ^ (4 : ℕ) = (sylowFiveGenA5 i)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, sylowFiveGenA5_pow_five])).symm

private lemma mem_zpowers_sylowFiveGenA5_iff (g : alternatingGroup (Fin 5)) (i : Fin 6) :
    g ∈ Subgroup.zpowers (sylowFiveGenA5 i) ↔
      g = 1 ∨ g.1 = sylowFiveGenPerm i ∨ g.1 = sylowFiveGenPerm i ^ 2 ∨
        g.1 = sylowFiveGenPerm i ^ 3 ∨ g.1 = sylowFiveGenPerm i ^ 4 := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    let r : ℕ := (z % 5).toNat
    have h0 : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
    have hr_lt : r < 5 := by
      have h1 : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
      omega
    have hval : ((sylowFiveGenA5 i ^ z : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) =
        sylowFiveGenPerm i ^ r := by
      have hmod := zpow_mod_orderOf (sylowFiveGenPerm i) z
      rw [orderOf_sylowFiveGenPerm i] at hmod
      have hcast : ((r : ℤ)) = z % (5 : ℕ) := Int.toNat_of_nonneg h0
      change sylowFiveGenPerm i ^ z = sylowFiveGenPerm i ^ r
      rw [← hmod, ← hcast, zpow_natCast]
    interval_cases r
    · exact Or.inl (Subtype.ext (by simpa using hval))
    · exact Or.inr (Or.inl (by simpa using hval))
    · exact Or.inr (Or.inr (Or.inl hval))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hval)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hval)))
  · rcases hg with rfl | h1 | h2 | h3 | h4
    · exact Subgroup.one_mem _
    · exact (Subtype.ext h1 : g = sylowFiveGenA5 i) ▸ Subgroup.mem_zpowers _
    · exact (Subtype.ext h2 : g = sylowFiveGenA5 i ^ (2 : ℕ)) ▸
        Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
    · exact (Subtype.ext h3 : g = sylowFiveGenA5 i ^ (3 : ℕ)) ▸
        Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3
    · exact (Subtype.ext h4 : g = sylowFiveGenA5 i ^ (4 : ℕ)) ▸
        Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 4

private lemma closure_sylowFiveGenA5_eq_top_of_not_norm (x : alternatingGroup (Fin 5)) (i : Fin 6)
    (hnot : x * sylowFiveGenA5 i * x⁻¹ ∉ Subgroup.zpowers (sylowFiveGenA5 i)) :
    Subgroup.closure ({x, sylowFiveGenA5 i} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  let c := sylowFiveGenA5 i
  let H := Subgroup.closure ({x, c} : Set (alternatingGroup (Fin 5)))
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hcH : c ∈ H := Subgroup.subset_closure (by simp)
  let cH : H := ⟨c, hcH⟩
  have hord_cH : orderOf cH = 5 := (Subgroup.orderOf_mk c hcH).trans (orderOf_sylowFiveGenA5 i)
  let P : Subgroup H := Subgroup.zpowers cH
  have hcardP : Nat.card P = 5 := (Nat.card_zpowers cH).trans hord_cH
  have h5_dvd : 5 ∣ Nat.card H := by
    have hd := P.card_subgroup_dvd_card
    rwa [hcardP] at hd
  let Hperm : Subgroup (Equiv.Perm (Fin 5)) := H.map (alternatingGroup (Fin 5)).subtype
  have hcard_eq : Nat.card Hperm = Nat.card H :=
    Subgroup.card_map_of_injective (alternatingGroup (Fin 5)).subtype_injective
  have hnot_mem_P : (⟨x, hxH⟩ : H) * cH * (⟨x, hxH⟩ : H)⁻¹ ∉ P := fun hmemP ↦ by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmemP
    exact hnot (Subgroup.mem_zpowers_iff.mpr ⟨z, congrArg Subtype.val hz⟩)
  have hmem_card : Nat.card H ∈ ({5, 10, 20, 60, 120} : Finset ℕ) :=
    hcard_eq ▸ TauCeti.natCard_mem_of_five_dvd_natCard (Nat.card_fin 5) Hperm (hcard_eq ▸ h5_dvd)
  have hle60 : Nat.card H ≤ 60 :=
    Nat.le_of_dvd (by decide) (hcardA5 ▸ H.card_subgroup_dvd_card)
  have hdvd20_or_eq60 : Nat.card H ∣ 20 ∨ Nat.card H = 60 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_card
    rcases hmem_card with h5 | h10 | h20 | h60 | h120
    · left; rw [h5]; decide
    · left; rw [h10]; decide
    · left; rw [h20]
    · exact Or.inr h60
    · omega
  rcases hdvd20_or_eq60 with hcardH_dvd20 | hcardH_eq60
  · exfalso
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hP5 : IsPGroup 5 P := IsPGroup.iff_card.mpr ⟨1, by rw [hcardP, pow_one]⟩
    obtain ⟨R, hPR⟩ := hP5.exists_le_sylow
    have hcardR : Nat.card R = 5 :=
      R.card_eq_of_dvd_of_not_sq_dvd h5_dvd fun h25 ↦
        absurd (h25.trans hcardH_dvd20) (by decide)
    have hPR_eq : P = R := Subgroup.eq_of_le_of_card_ge hPR (by rw [hcardP, hcardR])
    have hR_idx4 : R.index ∣ 4 := by
      have hmul : R.index * 5 = Nat.card H := by
        rw [← (R : Subgroup H).index_mul_card, hcardR]
      exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 5) (hmul ▸ hcardH_dvd20)
    have hdvd4 : Nat.card (Sylow 5 H) ∣ 4 := R.card_dvd_index.trans hR_idx4
    have hmod1 : Nat.card (Sylow 5 H) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 H
    have hcardSyl1 : Nat.card (Sylow 5 H) = 1 := by
      generalize Nat.card (Sylow 5 H) = m at hdvd4 hmod1
      have hm4 : m ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      unfold Nat.ModEq at hmod1
      interval_cases m <;> omega
    have : Subsingleton (Sylow 5 H) := (Nat.card_eq_one_iff_unique.mp hcardSyl1).1
    have hPnorm : P.Normal := hPR_eq.symm ▸ R.normal_of_subsingleton
    exact hnot_mem_P (hPnorm.conj_mem cH (Subgroup.mem_zpowers cH) ⟨x, hxH⟩)
  · exact Subgroup.eq_top_of_card_eq H (hcardH_eq60.trans hcardA5.symm)

private lemma sylowFiveGenA5_conj_not_mem_zpowers {a b : Fin 6} (hab : a ≠ b) :
    sylowFiveGenA5 b * sylowFiveGenA5 a * (sylowFiveGenA5 b)⁻¹ ∉
      Subgroup.zpowers (sylowFiveGenA5 a) := by
  intro hnorm
  have hne_pows :
      sylowFiveGenPerm b * sylowFiveGenPerm a * (sylowFiveGenPerm b)⁻¹ ≠ sylowFiveGenPerm a ∧
      sylowFiveGenPerm b * sylowFiveGenPerm a * (sylowFiveGenPerm b)⁻¹ ≠ sylowFiveGenPerm a ^ 2 ∧
      sylowFiveGenPerm b * sylowFiveGenPerm a * (sylowFiveGenPerm b)⁻¹ ≠ sylowFiveGenPerm a ^ 3 ∧
      sylowFiveGenPerm b * sylowFiveGenPerm a * (sylowFiveGenPerm b)⁻¹ ≠ sylowFiveGenPerm a ^ 4 :=
    by revert hab; fin_cases a <;> fin_cases b <;> decide
  rcases (mem_zpowers_sylowFiveGenA5_iff _ a).mp hnorm with h1 | hp1 | hp2 | hp3 | hp4
  · have hca1 : sylowFiveGenA5 a = 1 := by
      calc sylowFiveGenA5 a
          = (sylowFiveGenA5 b)⁻¹ *
              (sylowFiveGenA5 b * sylowFiveGenA5 a * (sylowFiveGenA5 b)⁻¹) *
              sylowFiveGenA5 b := by group
        _ = (sylowFiveGenA5 b)⁻¹ * 1 * sylowFiveGenA5 b := by rw [h1]
        _ = 1 := by group
    have h := orderOf_sylowFiveGenA5 a
    rw [hca1, orderOf_one] at h
    omega
  · exact hne_pows.1 hp1
  · exact hne_pows.2.1 hp2
  · exact hne_pows.2.2.1 hp3
  · exact hne_pows.2.2.2 hp4

private lemma exists_pow_sylowFiveGenPerm_eq (a : Fin 6) (j : Fin 5) :
    ∃ m : Fin 5, j = (sylowFiveGenPerm a ^ (m : ℕ)) 0 := by
  revert j
  fin_cases a <;> decide

private lemma mem_zpowers_sylowFiveGenA5_of_conj_eq (x : alternatingGroup (Fin 5)) (a : Fin 6)
    (hcomm : x * sylowFiveGenA5 a * x⁻¹ = sylowFiveGenA5 a) :
    x ∈ Subgroup.zpowers (sylowFiveGenA5 a) := by
  have hcomm_perm : x.1 * sylowFiveGenPerm a = sylowFiveGenPerm a * x.1 :=
    congrArg Subtype.val (eq_mul_of_mul_inv_eq hcomm)
  obtain ⟨k, hk⟩ := exists_pow_sylowFiveGenPerm_eq a (x.1 0)
  have hpow_comm : ∀ m : ℕ, x.1 ((sylowFiveGenPerm a ^ m) 0) =
      (sylowFiveGenPerm a ^ (k : ℕ)) ((sylowFiveGenPerm a ^ m) 0) := by
    intro m
    induction m with
    | zero => exact hk
    | succ m ih =>
      have hstep : x.1 ((sylowFiveGenPerm a ^ (m + 1)) 0) =
          sylowFiveGenPerm a (x.1 ((sylowFiveGenPerm a ^ m) 0)) := by
        rw [pow_succ']
        exact Equiv.Perm.ext_iff.mp hcomm_perm ((sylowFiveGenPerm a ^ m) 0)
      have hc_pow : sylowFiveGenPerm a * sylowFiveGenPerm a ^ (k : ℕ) =
          sylowFiveGenPerm a ^ (k : ℕ) * sylowFiveGenPerm a :=
        (Commute.pow_right (Commute.refl (sylowFiveGenPerm a)) (k : ℕ)).eq
      rw [hstep, ih, pow_succ']
      exact Equiv.Perm.ext_iff.mp hc_pow ((sylowFiveGenPerm a ^ m) 0)
  have hx_eq : x.1 = sylowFiveGenPerm a ^ (k : ℕ) := Equiv.Perm.ext fun j ↦ by
    obtain ⟨m, rfl⟩ := exists_pow_sylowFiveGenPerm_eq a j
    exact hpow_comm m
  exact (Subtype.ext hx_eq : x = sylowFiveGenA5 a ^ (k : ℕ)) ▸
    Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

private lemma mul_self_eq_one_of_pow_four_alternatingGroup_fin_five
    {x : alternatingGroup (Fin 5)} (hx4 : x ^ (4 : ℕ) = 1) : x * x = 1 := by
  by_contra hx2_ne
  have hx2_perm_ne : x.1 ^ (2 : ℕ) ≠ 1 := fun h1 ↦ hx2_ne (Subtype.ext (by simpa [sq] using h1))
  have ⟨p, hp⟩ : ∃ p : Fin 5, (x.1 ^ (2 : ℕ)) p ≠ p := by
    by_contra! hall
    exact hx2_perm_ne (Equiv.Perm.ext hall)
  have hx4_perm : x.1 ^ (4 : ℕ) = 1 := congrArg Subtype.val hx4
  let q1 := x.1 p
  let q2 := (x.1 ^ (2 : ℕ)) p
  let q3 := (x.1 ^ (3 : ℕ)) p
  have hp_q2 : q2 ≠ p := hp
  have hp_q1 : q1 ≠ p := fun h ↦ hp (by
    change x.1 (x.1 p) = p
    rw [show x.1 p = p from h, show x.1 p = p from h])
  have hp_q3 : q3 ≠ p := fun h ↦ hp_q1 (by
    have h4p : (x.1 ^ (4 : ℕ)) p = x.1 p := by
      change x.1 ((x.1 ^ (3 : ℕ)) p) = x.1 p
      rw [show (x.1 ^ (3 : ℕ)) p = p from h]
    rw [hx4_perm, Equiv.Perm.one_apply] at h4p
    exact h4p.symm)
  have hq1_q2 : q2 ≠ q1 := fun h ↦ hp_q1 (x.1.injective h)
  have hq1_q3 : q3 ≠ q1 := fun h ↦ hp_q2 (x.1.injective h)
  have hq2_q3 : q3 ≠ q2 := fun h ↦ hq1_q2 (x.1.injective h)
  let τ : Equiv.Perm (Fin 5) := Equiv.swap p q3 * Equiv.swap p q2 * Equiv.swap p q1
  have hx_eq_τ : x.1 = τ := by
    have hτ_p : τ p = q1 := by
      simp [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp_q1 hq1_q2.symm,
        Equiv.swap_apply_of_ne_of_ne hp_q1 hq1_q3.symm]
    have hτ_q1 : τ q1 = q2 := by
      simp [τ, Equiv.swap_apply_right, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hp_q2 hq2_q3.symm]
    have hτ_q2 : τ q2 = q3 := by
      dsimp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hp_q2 hq1_q2, Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hτ_q3 : τ q3 = p := by
      dsimp only [τ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hp_q3 hq1_q3, Equiv.swap_apply_of_ne_of_ne hp_q3 hq2_q3,
        Equiv.swap_apply_right]
    have hx_q3 : x.1 q3 = p := by
      change (x.1 ^ (4 : ℕ)) p = p
      rw [hx4_perm]
      rfl
    refine Equiv.Perm.ext fun r ↦ ?_
    by_cases hrp : r = p
    · rw [hrp, hτ_p]
    · by_cases hr1 : r = q1
      · rw [hr1, hτ_q1]; rfl
      · by_cases hr2 : r = q2
        · rw [hr2, hτ_q2]; rfl
        · by_cases hr3 : r = q3
          · rw [hr3, hτ_q3, hx_q3]
          · have hτ_r : τ r = r := by
              simp [τ, Equiv.swap_apply_of_ne_of_ne hrp hr1,
                Equiv.swap_apply_of_ne_of_ne hrp hr2, Equiv.swap_apply_of_ne_of_ne hrp hr3]
            have hxr_not : x.1 r ≠ p ∧ x.1 r ≠ q1 ∧ x.1 r ≠ q2 ∧ x.1 r ≠ q3 :=
              ⟨fun h ↦ hr3 (x.1.injective (h.trans hx_q3.symm)),
               fun h ↦ hrp (x.1.injective h), fun h ↦ hr1 (x.1.injective h),
               fun h ↦ hr2 (x.1.injective h)⟩
            have hfive : ({p, q1, q2, q3, r} : Finset (Fin 5)).card = 5 := by
              rw [Finset.card_insert_of_notMem
                    (by simp [hp_q1.symm, hp_q2.symm, hp_q3.symm, Ne.symm hrp]),
                Finset.card_insert_of_notMem (by simp [hq1_q2.symm, hq1_q3.symm, Ne.symm hr1]),
                Finset.card_insert_of_notMem (by simp [hq2_q3.symm, Ne.symm hr2]),
                Finset.card_pair (Ne.symm hr3)]
            have huniv : ({p, q1, q2, q3, r} : Finset (Fin 5)) = Finset.univ :=
              Finset.eq_univ_of_card _ (hfive.trans (Fintype.card_fin 5).symm)
            have hmem_xr : x.1 r ∈ ({p, q1, q2, q3, r} : Finset (Fin 5)) :=
              huniv.symm ▸ Finset.mem_univ _
            simp only [Finset.mem_insert, Finset.mem_singleton, hxr_not.1, hxr_not.2.1,
              hxr_not.2.2.1, hxr_not.2.2.2, false_or] at hmem_xr
            rw [hmem_xr, hτ_r]
  have hsign : Equiv.Perm.sign τ = -1 := by
    simp only [τ, map_mul, Equiv.Perm.sign_swap hp_q3.symm, Equiv.Perm.sign_swap hp_q2.symm,
      Equiv.Perm.sign_swap hp_q1.symm]
    decide
  have hsign1 : Equiv.Perm.sign x.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
  rw [hx_eq_τ, hsign] at hsign1
  exact absurd hsign1 (by decide)

private lemma exists_fixed_point_of_involution_alternatingGroup_fin_five
    {x : alternatingGroup (Fin 5)} (hx1 : x ≠ 1) (hx2 : x * x = 1) :
    ∃ f : Fin 5, x.1 f = f := by
  have hx_ne1 : x.1 ≠ 1 := Subtype.coe_ne_coe.mpr hx1
  have hx_sq : ∀ r : Fin 5, x.1 (x.1 r) = r := fun r ↦
    Equiv.Perm.ext_iff.mp (congrArg Subtype.val hx2) r
  have ⟨p, hp⟩ : ∃ p : Fin 5, x.1 p ≠ p := by
    by_contra! hall
    exact hx_ne1 (Equiv.Perm.ext hall)
  let q := x.1 p
  have hpq : q ≠ p := hp
  have hxq : x.1 q = p := hx_sq p
  have ⟨r, hrp, hrq, hsr⟩ : ∃ r : Fin 5, r ≠ p ∧ r ≠ q ∧ x.1 r ≠ r := by
    by_contra! hall_fix
    have hx_swap : x.1 = Equiv.swap p q := Equiv.Perm.ext fun u ↦ by
      by_cases hup : u = p
      · rw [hup, Equiv.swap_apply_left]
      · by_cases huq : u = q
        · rw [huq, hxq, Equiv.swap_apply_right]
        · rw [hall_fix u hup huq, Equiv.swap_apply_of_ne_of_ne hup huq]
    have hsign : Equiv.Perm.sign x.1 = -1 := by rw [hx_swap, Equiv.Perm.sign_swap hpq.symm]
    exact absurd (hsign.symm.trans (Equiv.Perm.mem_alternatingGroup.mp x.2)) (by decide)
  let s := x.1 r
  have hrs : r ≠ s := hsr.symm
  have hsp : s ≠ p := fun h ↦ hrq (x.1.injective (h.trans hxq.symm))
  have hsq' : s ≠ q := fun h ↦ hrp (x.1.injective h)
  have hxs : x.1 s = r := hx_sq r
  have hx_eq_prod : x.1 = Equiv.swap p q * Equiv.swap r s := Equiv.Perm.ext fun u ↦ by
    by_cases hup : u = p
    · rw [hup, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrp.symm hsp.symm,
        Equiv.swap_apply_left]
    · by_cases huq : u = q
      · rw [huq, hxq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrq.symm hsq'.symm,
          Equiv.swap_apply_right]
      · by_cases hur : u = r
        · rw [hur, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hsp hsq']
        · by_cases hus : u = s
          · rw [hus, hxs, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hrp hrq]
          · have hfive : ({p, q, r, s, u} : Finset (Fin 5)).card = 5 := by
              rw [Finset.card_insert_of_notMem
                    (by simp [hpq.symm, hrp.symm, hsp.symm, Ne.symm hup]),
                Finset.card_insert_of_notMem (by simp [hrq.symm, hsq'.symm, Ne.symm huq]),
                Finset.card_insert_of_notMem (by simp [hrs, Ne.symm hur]),
                Finset.card_pair (Ne.symm hus)]
            have huniv : ({p, q, r, s, u} : Finset (Fin 5)) = Finset.univ :=
              Finset.eq_univ_of_card _ (hfive.trans (Fintype.card_fin 5).symm)
            have hxu_not : x.1 u ≠ p ∧ x.1 u ≠ q ∧ x.1 u ≠ r ∧ x.1 u ≠ s :=
              ⟨fun h ↦ huq (x.1.injective (h.trans hxq.symm)),
               fun h ↦ hup (x.1.injective h), fun h ↦ hus (x.1.injective (h.trans hxs.symm)),
               fun h ↦ hur (x.1.injective h)⟩
            have hmem_xu : x.1 u ∈ ({p, q, r, s, u} : Finset (Fin 5)) :=
              huniv.symm ▸ Finset.mem_univ _
            simp only [Finset.mem_insert, Finset.mem_singleton, hxu_not.1, hxu_not.2.1,
              hxu_not.2.2.1, hxu_not.2.2.2, false_or] at hmem_xu
            rw [hmem_xu, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hur hus,
              Equiv.swap_apply_of_ne_of_ne hup huq]
  have hcard4 : ({p, q, r, s} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    have hle4 : ({p, q, r, s} : Finset (Fin 5)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <| by simp
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard4
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf_not
  rcases hf_not with ⟨hfp, hfq, hfr, hfs⟩
  exact ⟨f, by rw [hx_eq_prod, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hfr hfs,
    Equiv.swap_apply_of_ne_of_ne hfp hfq]⟩

private lemma inv_of_norm_two_sylowFiveGenA5 {x : alternatingGroup (Fin 5)} (hx1 : x ≠ 1)
    {a b : Fin 6} (hab : a ≠ b)
    (hna : x * sylowFiveGenA5 a * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 a))
    (hnb : x * sylowFiveGenA5 b * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 b)) :
    x * x = 1 ∧ x * sylowFiveGenA5 a * x⁻¹ = (sylowFiveGenA5 a)⁻¹ := by
  have hconj_sq : ∀ (d : Fin 6) (y : alternatingGroup (Fin 5)) (m : ℕ),
      y * sylowFiveGenA5 d * y⁻¹ = sylowFiveGenA5 d ^ m →
      (y * y) * sylowFiveGenA5 d * (y * y)⁻¹ = sylowFiveGenA5 d ^ (m * m) := by
    intro d y m hm
    have hmap : (MulAut.conj y) (sylowFiveGenA5 d) = sylowFiveGenA5 d ^ m := hm
    calc (y * y) * sylowFiveGenA5 d * (y * y)⁻¹
        = (MulAut.conj y) ((MulAut.conj y) (sylowFiveGenA5 d)) := by
            simp [MulAut.conj_apply, mul_assoc]
      _ = (MulAut.conj y) (sylowFiveGenA5 d ^ m) := by rw [hmap]
      _ = ((MulAut.conj y) (sylowFiveGenA5 d)) ^ m := map_pow _ _ _
      _ = (sylowFiveGenA5 d ^ m) ^ m := by rw [hmap]
      _ = sylowFiveGenA5 d ^ (m * m) := (pow_mul _ m m).symm
  have hx_not_zpow : ∀ d e : Fin 6, d ≠ e →
      x * sylowFiveGenA5 e * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 e) →
      x ∉ Subgroup.zpowers (sylowFiveGenA5 d) := by
    intro d e hde hne hmem_d
    have hcard5 : Nat.card (Subgroup.zpowers (sylowFiveGenA5 d)) = 5 :=
      (Nat.card_zpowers _).trans (orderOf_sylowFiveGenA5 d)
    have hcd_eq : Subgroup.zpowers x = Subgroup.zpowers (sylowFiveGenA5 d) := by
      have hle : Subgroup.zpowers x ≤ Subgroup.zpowers (sylowFiveGenA5 d) :=
        Subgroup.zpowers_le.mpr hmem_d
      rcases (Nat.dvd_prime (by decide)).mp (hcard5 ▸ Subgroup.card_dvd_of_le hle) with h1 | h5
      · exact (hx1 (Subgroup.mem_bot.mp
          ((Subgroup.eq_bot_of_card_eq _ h1) ▸ Subgroup.mem_zpowers x))).elim
      · exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard5, h5])
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (hcd_eq.symm ▸ Subgroup.mem_zpowers (sylowFiveGenA5 d))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hne
    have hstep : ∀ n : ℕ, (x ^ n) * sylowFiveGenA5 e * (x ^ n)⁻¹ ∈
        Subgroup.zpowers (sylowFiveGenA5 e) := by
      intro n
      induction n with
      | zero => simp [Subgroup.mem_zpowers]
      | succ n ih =>
        obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp ih
        refine Subgroup.mem_zpowers_iff.mpr ⟨m * q, ?_⟩
        calc sylowFiveGenA5 e ^ (m * q)
            = (sylowFiveGenA5 e ^ m) ^ q := zpow_mul (sylowFiveGenA5 e) m q
          _ = (x * sylowFiveGenA5 e * x⁻¹) ^ q := by rw [hm]
          _ = (MulAut.conj x) (sylowFiveGenA5 e ^ q) := (map_zpow (MulAut.conj x) _ q).symm
          _ = x * ((x ^ n) * sylowFiveGenA5 e * (x ^ n)⁻¹) * x⁻¹ := by rw [hq]; rfl
          _ = (x ^ (n + 1)) * sylowFiveGenA5 e * (x ^ (n + 1))⁻¹ := by simp [pow_succ', mul_assoc]
    have hord_x5 : orderOf x = 5 := (Nat.card_zpowers x).symm.trans (hcd_eq ▸ hcard5)
    let r : ℕ := (z % (orderOf x : ℤ)).toNat
    have h0 : 0 ≤ z % (orderOf x : ℤ) := Int.emod_nonneg z (by omega)
    have hxz : x ^ z = x ^ r := by
      rw [← zpow_mod_orderOf x z, ← Int.toNat_of_nonneg h0, zpow_natCast]
    exact sylowFiveGenA5_conj_not_mem_zpowers hde.symm (by rw [← hz, hxz]; exact hstep r)
  have hx4_comm : ∀ d : Fin 6,
      x * sylowFiveGenA5 d * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 d) →
      x ∉ Subgroup.zpowers (sylowFiveGenA5 d) →
      (x ^ (4 : ℕ)) * sylowFiveGenA5 d * (x ^ (4 : ℕ))⁻¹ = sylowFiveGenA5 d := by
    intro d hd hnot_z
    have h16 : sylowFiveGenA5 d ^ 16 = sylowFiveGenA5 d := by
      rw [show (16 : ℕ) = 5 * 3 + 1 by rfl, pow_add, pow_mul, sylowFiveGenA5_pow_five d,
        one_pow, one_mul, pow_one]
    have h4_eq : (x * x) * (x * x) = x ^ (4 : ℕ) := by simp [pow_succ, mul_assoc]
    rcases (mem_zpowers_sylowFiveGenA5_iff _ d).mp hd with h1 | hp1 | hp2 | hp3 | hp4
    · have hcd1 : sylowFiveGenA5 d = 1 := by
        calc sylowFiveGenA5 d = x⁻¹ * (x * sylowFiveGenA5 d * x⁻¹) * x := by group
          _ = x⁻¹ * 1 * x := by rw [h1]
          _ = 1 := by group
      have h := orderOf_sylowFiveGenA5 d
      rw [hcd1, orderOf_one] at h
      omega
    · exact (hnot_z (mem_zpowers_sylowFiveGenA5_of_conj_eq x d (Subtype.ext hp1))).elim
    · have h4 := hconj_sq d (x * x) 4 (hconj_sq d x 2 (Subtype.ext hp2))
      rwa [h4_eq, h16] at h4
    · have h2 := hconj_sq d x 3 (Subtype.ext hp3)
      rw [show 3 * 3 = 5 + 4 by rfl, pow_add, sylowFiveGenA5_pow_five d, one_mul] at h2
      have h4 := hconj_sq d (x * x) 4 h2
      rwa [h4_eq, h16] at h4
    · have h2 := hconj_sq d x 4 (Subtype.ext hp4)
      rw [h16] at h2
      have h4 := hconj_sq d (x * x) 1 (by simpa using h2)
      rwa [h4_eq, pow_one] at h4
  have hx4_eq_one : x ^ (4 : ℕ) = 1 := by
    have ha4 := hx4_comm a hna (hx_not_zpow a b hab hnb)
    have hb4 := hx4_comm b hnb (hx_not_zpow b a hab.symm hna)
    have hcent : x ^ (4 : ℕ) ∈ Subgroup.centralizer
        ({sylowFiveGenA5 b, sylowFiveGenA5 a} : Set (alternatingGroup (Fin 5))) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro g (rfl | rfl)
      · exact (eq_mul_of_mul_inv_eq hb4).symm
      · exact (eq_mul_of_mul_inv_eq ha4).symm
    have hpair := closure_sylowFiveGenA5_eq_top_of_not_norm (sylowFiveGenA5 b) a
      (sylowFiveGenA5_conj_not_mem_zpowers hab)
    rwa [← Subgroup.centralizer_closure, hpair, Subgroup.coe_top, Subgroup.centralizer_univ,
      IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hcent
  have hx2_eq_one : x * x = 1 := mul_self_eq_one_of_pow_four_alternatingGroup_fin_five hx4_eq_one
  refine ⟨hx2_eq_one, ?_⟩
  have hnot_3 : sylowFiveGenA5 a ≠ sylowFiveGenA5 a ^ 4 := fun hsq ↦ by
    have hmul4 : sylowFiveGenA5 a ^ (3 : ℕ) * sylowFiveGenA5 a = 1 * sylowFiveGenA5 a := by
      rw [← pow_succ, ← hsq, one_mul]
    have hdvd : orderOf (sylowFiveGenA5 a) ∣ 3 :=
      orderOf_dvd_of_pow_eq_one (mul_right_cancel hmul4)
    rw [orderOf_sylowFiveGenA5 a] at hdvd
    exact absurd hdvd (by decide)
  rcases (mem_zpowers_sylowFiveGenA5_iff _ a).mp hna with h1 | hp1 | hp2 | hp3 | hp4
  · have hca1 : sylowFiveGenA5 a = 1 := by
      calc sylowFiveGenA5 a = x⁻¹ * (x * sylowFiveGenA5 a * x⁻¹) * x := by group
        _ = x⁻¹ * 1 * x := by rw [h1]
        _ = 1 := by group
    have h := orderOf_sylowFiveGenA5 a
    rw [hca1, orderOf_one] at h
    omega
  · exact (hx_not_zpow a b hab hnb
      (mem_zpowers_sylowFiveGenA5_of_conj_eq x a (Subtype.ext hp1))).elim
  · have h2 := hconj_sq a x 2 (Subtype.ext hp2)
    rw [hx2_eq_one, one_mul, inv_one, mul_one] at h2
    exact (hnot_3 h2).elim
  · have h2 := hconj_sq a x 3 (Subtype.ext hp3)
    rw [hx2_eq_one, one_mul, inv_one, mul_one, show 3 * 3 = 5 + 4 by rfl, pow_add,
      sylowFiveGenA5_pow_five a, one_mul] at h2
    exact (hnot_3 h2).elim
  · exact (Subtype.ext hp4).trans (sylowFiveGenA5_pow_four a)

private def sylowFiveInvCand (f : Fin 5) (a : Fin 6) (j : Fin 5) : Fin 5 :=
  if j = f then f
  else if j = sylowFiveGenPerm a f then (sylowFiveGenPerm a ^ (4 : ℕ)) f
  else if j = (sylowFiveGenPerm a ^ (2 : ℕ)) f then (sylowFiveGenPerm a ^ (3 : ℕ)) f
  else if j = (sylowFiveGenPerm a ^ (3 : ℕ)) f then (sylowFiveGenPerm a ^ (2 : ℕ)) f
  else sylowFiveGenPerm a f

private lemma sylowFiveInvCand_values (f : Fin 5) (a : Fin 6) :
    f = sylowFiveInvCand f a f ∧
      (sylowFiveGenPerm a ^ (4 : ℕ)) f = sylowFiveInvCand f a (sylowFiveGenPerm a f) ∧
      (sylowFiveGenPerm a ^ (3 : ℕ)) f = sylowFiveInvCand f a ((sylowFiveGenPerm a ^ (2 : ℕ)) f) ∧
      (sylowFiveGenPerm a ^ (2 : ℕ)) f = sylowFiveInvCand f a ((sylowFiveGenPerm a ^ (3 : ℕ)) f) ∧
      sylowFiveGenPerm a f = sylowFiveInvCand f a ((sylowFiveGenPerm a ^ (4 : ℕ)) f) := by
  fin_cases f <;> fin_cases a <;> decide

private lemma sylowFiveInvCand_not_three (f : Fin 5) (a b d : Fin 6)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ¬ (sylowFiveInvCand f a (sylowFiveGenPerm b f) = (sylowFiveGenPerm b ^ (4 : ℕ)) f ∧
        sylowFiveInvCand f a ((sylowFiveGenPerm b ^ (2 : ℕ)) f) =
          (sylowFiveGenPerm b ^ (3 : ℕ)) f ∧
        sylowFiveInvCand f a (sylowFiveGenPerm d f) = (sylowFiveGenPerm d ^ (4 : ℕ)) f ∧
        sylowFiveInvCand f a ((sylowFiveGenPerm d ^ (2 : ℕ)) f) =
          (sylowFiveGenPerm d ^ (3 : ℕ)) f) := by
  revert hab had hbd
  fin_cases a <;> fin_cases b <;> fin_cases d <;> revert f <;> decide

private lemma not_norm_three_sylowFiveGenA5 {x : alternatingGroup (Fin 5)} (hx1 : x ≠ 1)
    {a b d : Fin 6} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ¬ (x * sylowFiveGenA5 a * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 a) ∧
        x * sylowFiveGenA5 b * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 b) ∧
        x * sylowFiveGenA5 d * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 d)) := by
  rintro ⟨hna, hnb, hnd⟩
  obtain ⟨hx2, hinva⟩ := inv_of_norm_two_sylowFiveGenA5 hx1 hab hna hnb
  obtain ⟨_, hinvb⟩ := inv_of_norm_two_sylowFiveGenA5 hx1 hab.symm hnb hna
  obtain ⟨_, hinvd⟩ := inv_of_norm_two_sylowFiveGenA5 hx1 had.symm hnd hna
  obtain ⟨f, hxf⟩ := exists_fixed_point_of_involution_alternatingGroup_fin_five hx1 hx2
  have hx_sq : ∀ r : Fin 5, x.1 (x.1 r) = r := fun r ↦
    Equiv.Perm.ext_iff.mp (congrArg Subtype.val hx2) r
  have hconj_pow_f : ∀ m : Fin 6,
      x * sylowFiveGenA5 m * x⁻¹ = (sylowFiveGenA5 m)⁻¹ →
      x.1 (sylowFiveGenPerm m f) = (sylowFiveGenPerm m ^ (4 : ℕ)) f ∧
        x.1 ((sylowFiveGenPerm m ^ (2 : ℕ)) f) = (sylowFiveGenPerm m ^ (3 : ℕ)) f := by
    intro m hinvm
    have hm4 : x * sylowFiveGenA5 m * x⁻¹ = sylowFiveGenA5 m ^ (4 : ℕ) :=
      hinvm.trans (sylowFiveGenA5_pow_four m).symm
    have hm4_perm : x.1 * sylowFiveGenPerm m = (sylowFiveGenPerm m ^ (4 : ℕ)) * x.1 :=
      congrArg Subtype.val (eq_mul_of_mul_inv_eq hm4)
    have h1 : x.1 (sylowFiveGenPerm m f) = (sylowFiveGenPerm m ^ (4 : ℕ)) f := by
      simpa [Equiv.Perm.mul_apply, hxf] using Equiv.Perm.ext_iff.mp hm4_perm f
    have hm8 : x * (sylowFiveGenA5 m ^ (2 : ℕ)) * x⁻¹ = sylowFiveGenA5 m ^ (3 : ℕ) := by
      have hmap : (MulAut.conj x) (sylowFiveGenA5 m) = sylowFiveGenA5 m ^ (4 : ℕ) := hm4
      calc x * (sylowFiveGenA5 m ^ (2 : ℕ)) * x⁻¹
          = (MulAut.conj x) (sylowFiveGenA5 m ^ (2 : ℕ)) := rfl
        _ = ((MulAut.conj x) (sylowFiveGenA5 m)) ^ (2 : ℕ) := map_pow _ _ _
        _ = (sylowFiveGenA5 m ^ (4 : ℕ)) ^ (2 : ℕ) := by rw [hmap]
        _ = sylowFiveGenA5 m ^ (5 + 3) := (pow_mul _ 4 2).symm
        _ = sylowFiveGenA5 m ^ (3 : ℕ) := by rw [pow_add, sylowFiveGenA5_pow_five m, one_mul]
    have hm8_perm : x.1 * (sylowFiveGenPerm m ^ (2 : ℕ)) =
        (sylowFiveGenPerm m ^ (3 : ℕ)) * x.1 :=
      congrArg Subtype.val (eq_mul_of_mul_inv_eq hm8)
    exact ⟨h1, by simpa [Equiv.Perm.mul_apply, hxf] using Equiv.Perm.ext_iff.mp hm8_perm f⟩
  obtain ⟨ha1, ha2⟩ := hconj_pow_f a hinva
  obtain ⟨hb1, hb2⟩ := hconj_pow_f b hinvb
  obtain ⟨hd1, hd2⟩ := hconj_pow_f d hinvd
  have ha3 : x.1 ((sylowFiveGenPerm a ^ (3 : ℕ)) f) = (sylowFiveGenPerm a ^ (2 : ℕ)) f := by
    rw [← ha2, hx_sq]
  have ha4 : x.1 ((sylowFiveGenPerm a ^ (4 : ℕ)) f) = sylowFiveGenPerm a f := by
    rw [← ha1, hx_sq]
  have horb : ∀ j : Fin 5, j = f ∨ j = sylowFiveGenPerm a f ∨
      j = (sylowFiveGenPerm a ^ (2 : ℕ)) f ∨ j = (sylowFiveGenPerm a ^ (3 : ℕ)) f ∨
      j = (sylowFiveGenPerm a ^ (4 : ℕ)) f := by
    intro j
    fin_cases f <;> fin_cases a <;> fin_cases j <;> decide
  have hval := sylowFiveInvCand_values f a
  have hx_cand : ∀ j : Fin 5, x.1 j = sylowFiveInvCand f a j := fun j ↦ by
    rcases horb j with rfl | rfl | rfl | rfl | rfl
    · exact hxf.trans hval.1
    · exact ha1.trans hval.2.1
    · exact ha2.trans hval.2.2.1
    · exact ha3.trans hval.2.2.2.1
    · exact ha4.trans hval.2.2.2.2
  rw [hx_cand] at hb1 hb2 hd1 hd2
  exact sylowFiveInvCand_not_three f a b d hab had hbd ⟨hb1, hb2, hd1, hd2⟩

/-- Positive witness proved under standard Lean axioms: the non-isolated generating graph
$\Delta(A_5)$ of the nonabelian simple group `alternatingGroup (Fin 5)` is connected (every pair
of nontrivial elements of $A_5$ shares a common $5$-cycle generator, giving spread $\ge 1$ and
diameter $2$). -/
theorem connected_nonIsolatedGeneratingGraph_alternatingGroup_fin_five :
    (nonIsolatedGeneratingGraph (alternatingGroup (Fin 5))).Connected := by
  let A₅ := alternatingGroup (Fin 5)
  have hnc : ¬ IsCyclic A₅ := fun hcyc ↦ by
    have : IsMulCommutative A₅ := ⟨⟨fun a b ↦ Commute.all a b⟩⟩
    exact IsNonabelianSimple.not_isMulCommutative (G := A₅) inferInstance
  have hcommon : ∀ x y : A₅, x ≠ 1 → y ≠ 1 →
      ∃ i : Fin 6, Subgroup.closure ({x, sylowFiveGenA5 i} : Set A₅) = ⊤ ∧
        Subgroup.closure ({y, sylowFiveGenA5 i} : Set A₅) = ⊤ := by
    classical
    intro x y hx hy
    have hcard_le2 : ∀ z : A₅, z ≠ 1 →
        (Finset.univ.filter fun i : Fin 6 ↦
          z * sylowFiveGenA5 i * z⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 i)).card ≤ 2 := by
      intro z hz
      by_contra! hgt2
      obtain ⟨S, hSBz, hScard⟩ := Finset.exists_subset_card_eq hgt2
      obtain ⟨a, b, d, hab, had, hbd, hS⟩ := Finset.card_eq_three.mp hScard
      exact not_norm_three_sylowFiveGenA5 hz hab had hbd
        ⟨(Finset.mem_filter.mp (hSBz (hS ▸ by simp))).2,
         (Finset.mem_filter.mp (hSBz (hS ▸ by simp))).2,
         (Finset.mem_filter.mp (hSBz (hS ▸ by simp))).2⟩
    let Bx := Finset.univ.filter fun i : Fin 6 ↦
      x * sylowFiveGenA5 i * x⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 i)
    let By := Finset.univ.filter fun i : Fin 6 ↦
      y * sylowFiveGenA5 i * y⁻¹ ∈ Subgroup.zpowers (sylowFiveGenA5 i)
    have hlt6 : (Bx ∪ By).card < (Finset.univ : Finset (Fin 6)).card := by
      have hcu := Finset.card_union_le Bx By
      have hBx : Bx.card ≤ 2 := hcard_le2 x hx
      have hBy : By.card ≤ 2 := hcard_le2 y hy
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, _, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt6
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hi_not
    exact ⟨i,
      closure_sylowFiveGenA5_eq_top_of_not_norm x i fun h ↦ hi_not.1 ⟨Finset.mem_univ i, h⟩,
      closure_sylowFiveGenA5_eq_top_of_not_norm y i fun h ↦ hi_not.2 ⟨Finset.mem_univ i, h⟩⟩
  have hpre : (nonIsolatedGeneratingGraph A₅).Preconnected := by
    intro u v
    obtain ⟨i, hu, hv⟩ := hcommon u.1 v.1 u.2.ne_one v.2.ne_one
    let w : {g : A₅ // IsNonIsolatedInGeneratingGraph g} :=
      ⟨sylowFiveGenA5 i,
        isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic hnc
          (by rwa [Set.pair_comm])⟩
    have hadj : ∀ (z : {g : A₅ // IsNonIsolatedInGeneratingGraph g}),
        Subgroup.closure ({z.1, sylowFiveGenA5 i} : Set A₅) = ⊤ →
        (nonIsolatedGeneratingGraph A₅).Adj z w := fun z hz ↦
      ⟨fun heq ↦ by
        have hval : z.1 = sylowFiveGenA5 i := heq
        rw [hval, Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure] at hz
        exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨sylowFiveGenA5 i, hz⟩), hz⟩
    exact (hadj u hu).reachable.trans (hadj v hv).symm.reachable
  have hc01 : sylowFiveGenA5 0 ≠ 1 := fun h1 ↦ by
    have h := orderOf_sylowFiveGenA5 0
    rw [h1, orderOf_one] at h
    omega
  obtain ⟨i, h0i, _⟩ := hcommon (sylowFiveGenA5 0) (sylowFiveGenA5 0) hc01 hc01
  have : Nonempty {g : A₅ // IsNonIsolatedInGeneratingGraph g} :=
    ⟨⟨sylowFiveGenA5 0, isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic hnc h0i⟩⟩
  exact ⟨hpre⟩

/-! ### 3. Left-right inner-automorphism coset generation symmetry -/

/-- Left-right inner-automorphism coset symmetry: for any group $S$ and $x, y \in \mathrm{Aut}(S)$,
multiplication by $y^{-1}$ via the automorphism action establishes a bijection between
$\{s \in S \mid \langle x, \mathrm{conj}(s) y \rangle = H\}$ and
$\{t \in S \mid \langle x, y \mathrm{conj}(t) \rangle = H\}$, so both sets have equal
`Nat.card`. -/
theorem natCard_cosetGen_left_eq_right {S : Type*} [Group S]
    (x y : MulAut S) (H : Subgroup (MulAut S)) :
    Nat.card {s : S // Subgroup.closure ({x, MulAut.conj s * y} : Set (MulAut S)) = H} =
      Nat.card {t : S // Subgroup.closure ({x, y * MulAut.conj t} : Set (MulAut S)) = H} := by
  have hconj_comm : ∀ s : S, MulAut.conj s * y = y * MulAut.conj (y.symm s) := by
    intro s
    ext r
    simp [MulAut.conj_apply]
  have hconj_comm' : ∀ t : S, y * MulAut.conj t = MulAut.conj (y t) * y := by
    intro t
    rw [hconj_comm (y t), y.symm_apply_apply]
  refine Nat.card_congr
    { toFun := fun ⟨s, hs⟩ ↦ ⟨y.symm s, by rwa [← hconj_comm s]⟩
      invFun := fun ⟨t, ht⟩ ↦ ⟨y t, by rwa [← hconj_comm' t]⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (y.apply_symm_apply s)
      right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (y.symm_apply_apply t) }

end Group

namespace MulEquiv

/-- `PaperLib.Group.IsLieTypeSimple` is invariant under group isomorphisms. -/
theorem isLieTypeSimple_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsLieTypeSimple G ↔ Group.IsLieTypeSimple H :=
  and_congr
    ⟨fun hG ↦ have : IsSimpleGroup G := hG; e.symm.isSimpleGroup,
      fun hH ↦ have : IsSimpleGroup H := hH; e.isSimpleGroup⟩
    (exists_congr fun _ ↦ ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩)

end MulEquiv

end PaperLib

end
