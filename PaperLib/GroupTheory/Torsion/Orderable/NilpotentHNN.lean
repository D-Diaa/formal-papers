module

public import PaperLib.GroupTheory.BassSerre.MinimalSubtree
public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.SubgroupGrowth.Polycyclic
public import PaperLib.GroupTheory.Torsion.Orderable.HNN

import Mathlib.GroupTheory.FiniteAbelian.Basic
import PaperLib.GroupTheory.Torsion.Orderable.Basic
import TauCeti.GroupTheory.Index.Map

/-!
# Left-Orderability and Local Indicability of Nilpotent HNN Extensions

This module establishes the rational homomorphism extension theorem for finitely generated
nilpotent groups, nontrivial rational characters on finitely generated torsion-free nilpotent
groups, leaf deletion on finite Serre trees and nontrivial rational characters on trees of
finitely generated torsion-free nilpotent groups, and the main local indicability and
left-orderability theorems for HNN extensions of torsion-free nilpotent groups:

1. **Extension of rational characters on finitely generated nilpotent groups**:
   `PaperLib.Group.exists_hom_multiplicative_rat_ext_of_isNilpotent` extends any homomorphism
   `f : H →* Multiplicative ℚ` from a subgroup `H ≤ K` whose abelianization image has finite
   index in `Abelianization K` to `K →* Multiplicative ℚ`, via upward/downward finite-index
   induction along the lower central series using the Three-Subgroups Lemma and commutator
   bilinearity.
2. **Nontrivial rational characters**:
   `PaperLib.Group.exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent` constructs a
   nontrivial homomorphism `K →* Multiplicative ℚ` for every nontrivial finitely generated
   torsion-free nilpotent group `K`.
3. **Finite Serre trees of nilpotent groups**:
   `PaperLib.SerreGraph.IsTree.exists_leaf_of_finite` extracts a leaf and convex leaf-deleted
   subtree from any finite Serre tree with at least two vertices, and
   `PaperLib.GraphOfGroups.π₁Tree.exists_nontrivial_hom_multiplicative_rat_of_tree_isNilpotent`
   constructs a nontrivial homomorphism `π₁Tree 𝔸 Set.univ →* Multiplicative ℚ` whenever every
   vertex group is finitely generated torsion-free nilpotent and at least one is nontrivial.
4. **Local indicability and left-orderability of nilpotent HNN extensions**:
   `PaperLib.HNNExtension.isLocallyIndicable_of_fg_isNilpotent_isMulTorsionFree`,
   `PaperLib.HNNExtension.isLeftOrderable_of_fg_isNilpotent_isMulTorsionFree`,
   `PaperLib.HNNExtension.isLeftOrderable_of_isNilpotent_of_isMulTorsionFree`, and
   `PaperLib.Group.isLeftOrderable_of_isNilpotent_of_isMulTorsionFree`, together with the
   non-central-to-central witness on `TauCeti.HeisenbergGroup ℤ`
   (`PaperLib.HNNExtension.isLeftOrderable_heisenberg_zpowers_x_z`) and torsion sharpness
   witnesses on `ℤˣ`.

## Main declarations

- `PaperLib.Group.exists_hom_multiplicative_rat_ext_of_isNilpotent`: rational character extension
  from abelianization-full-rank subgroups of finitely generated nilpotent groups.
- `PaperLib.Group.exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent`: nontrivial rational
  character on any nontrivial finitely generated torsion-free nilpotent group.
- `PaperLib.SerreGraph.IsTree.exists_leaf_of_finite`: leaf extraction and convex leaf deletion
  on finite Serre trees.
- `PaperLib.GraphOfGroups.π₁Tree.exists_nontrivial_hom_multiplicative_rat_of_tree_isNilpotent`:
  nontrivial rational character on the fundamental group of a finite Serre tree of finitely
  generated torsion-free nilpotent groups.
- `PaperLib.HNNExtension.isLocallyIndicable_of_fg_isNilpotent_isMulTorsionFree`,
  `PaperLib.HNNExtension.isLeftOrderable_of_fg_isNilpotent_isMulTorsionFree`,
  `PaperLib.HNNExtension.isLeftOrderable_of_isNilpotent_of_isMulTorsionFree`,
  `PaperLib.Group.isLocallyIndicable_of_isNilpotent_of_isMulTorsionFree`,
  `PaperLib.Group.isLeftOrderable_of_isNilpotent_of_isMulTorsionFree`.
- `PaperLib.HeisenbergGroup.mem_zpowers_genX_iff`,
  `PaperLib.HeisenbergGroup.mem_zpowers_genZ_iff`,
  `PaperLib.HeisenbergGroup.zpowersXEquivZ`,
  `PaperLib.HNNExtension.isLocallyIndicable_heisenberg_zpowers_x_z`,
  `PaperLib.HNNExtension.isLeftOrderable_heisenberg_zpowers_x_z`,
  `PaperLib.HNNExtension.not_isLocallyIndicable_units_int_bot`,
  `PaperLib.HNNExtension.not_isLeftOrderable_units_int_top`: positive and negative witnesses.

## References

- Adam Clay and Dale Rolfsen, *Ordered Groups and Topology*, Graduate Studies in Mathematics,
  vol. 176, American Mathematical Society, Providence, RI, 2016, DOI: 10.1090/gsm/176.
- Jean-Pierre Serre, *Trees*, Springer-Verlag, Berlin, 1980, DOI: 10.1007/978-3-642-61856-7.
- R. G. Burns and V. W. D. Hale, "A Note on Group Rings of Certain Torsion-Free Groups",
  *Canadian Mathematical Bulletin* 15 (1972), no. 3, 441–445, DOI: 10.4153/cmb-1972-080-3.
- A. H. Rhemtulla and Dale Rolfsen, "Local indicability in ordered groups: Braids and elementary
  amenable groups", *Proceedings of the American Mathematical Society* 130 (2002), no. 9,
  2569–2577, DOI: 10.1090/s0002-9939-02-06413-4.
- V. V. Bludov and A. M. W. Glass, "Word problems, embeddings, and free products of right-ordered
  groups with amalgamated subgroup", *Proceedings of the London Mathematical Society* 99 (2009),
  no. 3, 585–608, DOI: 10.1112/plms/pdp008.
-/

public section

open scoped commutatorElement

namespace PaperLib.Group

open _root_.Group

section NilpotentExtension

private lemma commutator_lowerCentralSeries_one_le (K : Type*) [Group K] (k : ℕ) :
    ⁅(⊤ : Subgroup K).lowerCentralSeries 1, (⊤ : Subgroup K).lowerCentralSeries k⁆ ≤
      (⊤ : Subgroup K).lowerCentralSeries (k + 2) := by
  let N := (⊤ : Subgroup K).lowerCentralSeries (k + 2)
  let π := QuotientGroup.mk' N
  have hstep :
      ⁅⁅(⊤ : Subgroup K), (⊤ : Subgroup K).lowerCentralSeries k⁆, (⊤ : Subgroup K)⁆ ≤ N := by
    rw [Subgroup.commutator_comm (⊤ : Subgroup K) _, ← Subgroup.lowerCentralSeries_succ,
      ← Subgroup.lowerCentralSeries_succ]
  have hstep' : ⁅⁅(⊤ : Subgroup K).lowerCentralSeries k, (⊤ : Subgroup K)⁆,
      (⊤ : Subgroup K)⁆ ≤ N := by
    rw [← Subgroup.lowerCentralSeries_succ, ← Subgroup.lowerCentralSeries_succ]
  have hbot := Subgroup.commutator_commutator_eq_bot_of_rotate
    (H₁ := (⊤ : Subgroup K).map π) (H₂ := (⊤ : Subgroup K).map π)
    (H₃ := ((⊤ : Subgroup K).lowerCentralSeries k).map π)
    (by
      rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
      exact hstep)
    (by
      rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
      exact hstep')
  rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk'] at hbot
  exact hbot

private noncomputable def lowerCentralQuotientZeroEquivAbelianization (K : Type*) [Group K] :
    LowerCentralQuotient K 0 ≃* Group.Abelianization K :=
  let π₀ : ↥((⊤ : Subgroup K).lowerCentralSeries 0) →* Group.Abelianization K :=
    Group.Abelianization.of.comp ((⊤ : Subgroup K).lowerCentralSeries 0).subtype
  have hπ₀_surj : Function.Surjective π₀ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨g, trivial⟩, rfl⟩
  have hker : π₀.ker = ((⊤ : Subgroup K).lowerCentralSeries 1).subgroupOf
      ((⊤ : Subgroup K).lowerCentralSeries 0) := by
    ext ⟨x, hx⟩
    change (x : K) ∈ Group.Abelianization.of.ker ↔ x ∈ (⊤ : Subgroup K).lowerCentralSeries 1
    rw [Group.Abelianization.ker_of, Subgroup.top_lowerCentralSeries_one]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π₀ hπ₀_surj)

private lemma finiteIndex_map_lowerCentralQuotient_of_abelianization {K : Type*} [Group K]
    [Group.FG K] (H : Subgroup K)
    (hfull : (H.map (Group.Abelianization.of : K →* Group.Abelianization K)).FiniteIndex) (k : ℕ) :
    (((H.lowerCentralSeries k).subgroupOf ((⊤ : Subgroup K).lowerCentralSeries k)).map
      (QuotientGroup.mk' (((⊤ : Subgroup K).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup K).lowerCentralSeries k)))).FiniteIndex := by
  let γK := (⊤ : Subgroup K).lowerCentralSeries
  let γH := H.lowerCentralSeries
  let M : Subgroup (Group.Abelianization K) := H.map Group.Abelianization.of
  have _ : M.FiniteIndex := hfull
  let m₀ : ℕ := M.index
  have hm₀ : m₀ ≠ 0 := Subgroup.index_ne_zero
  induction k with
  | zero =>
    let e₀ := lowerCentralQuotientZeroEquivAbelianization K
    let Q₀ := ((γH 0).subgroupOf (γK 0)).map (QuotientGroup.mk' ((γK 1).subgroupOf (γK 0)))
    have hmap : M.map e₀.symm.toMonoidHom = Q₀ := by
      ext y
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective y
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
        QuotientGroup.mk'_apply, Q₀, M]
      constructor
      · rintro ⟨_, ⟨x, hxH, rfl⟩, hy⟩
        refine ⟨⟨x, trivial⟩, hxH, ?_⟩
        apply e₀.injective
        rw [← hy, e₀.apply_symm_apply]
        rfl
      · rintro ⟨⟨x, hxK⟩, hxH, hx_eq⟩
        refine ⟨Group.Abelianization.of x, ⟨x, hxH, rfl⟩, ?_⟩
        apply e₀.injective
        rw [e₀.apply_symm_apply, ← hx_eq]
        rfl
    have hM_fi := Subgroup.FiniteIndex.map_of_surjective (f := e₀.symm.toMonoidHom) M
      e₀.symm.surjective
    rwa [hmap] at hM_fi
  | succ k ih =>
    let Qk := ((γH k).subgroupOf (γK k)).map (QuotientGroup.mk' ((γK (k + 1)).subgroupOf (γK k)))
    have _ : Qk.FiniteIndex := ih
    let mk : ℕ := Qk.index
    have hmk : mk ≠ 0 := Subgroup.index_ne_zero
    let m : ℕ := m₀ * mk
    have hm : m ≠ 0 := mul_ne_zero hm₀ hmk
    let Qk1 := ((γH (k + 1)).subgroupOf (γK (k + 1))).map
      (QuotientGroup.mk' ((γK (k + 2)).subgroupOf (γK (k + 1))))
    have hpow_le : (powMonoidHom (α := LowerCentralQuotient K (k + 1)) m).range ≤ Qk1 := by
      let S : Subgroup (LowerCentralQuotient K (k + 1)) :=
        Qk1.comap (powMonoidHom (α := LowerCentralQuotient K (k + 1)) m)
      suffices htop : S = ⊤ by
        rintro _ ⟨w, rfl⟩
        have hw : w ∈ S := htop ▸ Subgroup.mem_top w
        exact hw
      have hγ_le : γK (k + 1) ≤
          (S.comap (QuotientGroup.mk' ((γK (k + 2)).subgroupOf (γK (k + 1))))).map
            (γK (k + 1)).subtype := by
        have hcomm_le : ⁅γK k, (⊤ : Subgroup K)⁆ ≤
            (S.comap (QuotientGroup.mk' ((γK (k + 2)).subgroupOf (γK (k + 1))))).map
              (γK (k + 1)).subtype := by
          rw [Subgroup.commutator_le]
          intro y hy g _
          have hgy : ⁅g, y⁆ ∈ γK (k + 1) := commutatorElement_mem_lowerCentralSeries_succ g hy
          have hy_comm : ⁅y, g⁆ ∈ γK (k + 1) := by
            rw [← commutatorElement_inv g y]
            exact (γK (k + 1)).inv_mem hgy
          refine ⟨⟨⁅y, g⁆, hy_comm⟩, ?_, rfl⟩
          change (((⟨⁅y, g⁆, hy_comm⟩ : ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)) ^ m) ∈ Qk1
          have hinv_eq : ((⟨⁅y, g⁆, hy_comm⟩ : ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)) =
              (((⟨⁅g, y⁆, hgy⟩ : ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)))⁻¹ := by
            rw [← QuotientGroup.mk_inv]
            congr 1
            ext
            simp [commutatorElement_inv]
          rw [hinv_eq, inv_pow]
          refine Qk1.inv_mem ?_
          have hβ : lowerCentralCommutatorBihom K k
              (g : LowerCentralSeriesQuotient K (k + 2))
              ((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k) =
              ((⟨⁅g, y⁆, hgy⟩ : ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)) :=
            lowerCentralCommutatorBihom_def K k g ⟨y, hy⟩
          rw [← hβ]
          have hg_pow : (Group.Abelianization.of g) ^ m₀ ∈ M :=
            M.pow_index_mem (Group.Abelianization.of g)
          rw [← map_pow] at hg_pow
          obtain ⟨h, hhH, hh_eq⟩ := hg_pow
          have hz_mem : h⁻¹ * g ^ m₀ ∈ γK 1 := by
            change h⁻¹ * g ^ m₀ ∈ (⊤ : Subgroup K).lowerCentralSeries 1
            rw [Subgroup.top_lowerCentralSeries_one, ← Group.Abelianization.ker_of,
              MonoidHom.mem_ker,
              map_mul, map_inv, hh_eq, inv_mul_cancel]
          set z : K := h⁻¹ * g ^ m₀
          have hg_eq : g ^ m₀ = h * z := (mul_inv_cancel_left h (g ^ m₀)).symm
          have hy_pow : (((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k)) ^ mk ∈ Qk :=
            Qk.pow_index_mem _
          rw [← QuotientGroup.mk_pow] at hy_pow
          obtain ⟨⟨y', hy'K⟩, hy'H, hy'_eq⟩ := hy_pow
          have hy'H_mem : y' ∈ γH k := Subgroup.mem_subgroupOf.mp hy'H
          have hy'_mk : ((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k) ^ mk =
              ((⟨y', hy'K⟩ : ↥(γK k)) : LowerCentralQuotient K k) := by
            rw [← QuotientGroup.mk_pow]
            exact hy'_eq.symm
          have hpow_step : (lowerCentralCommutatorBihom K k
                (g : LowerCentralSeriesQuotient K (k + 2))
                ((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k)) ^ m =
              lowerCentralCommutatorBihom K k
                ((g ^ m₀ : K) : LowerCentralSeriesQuotient K (k + 2))
                ((⟨y', hy'K⟩ : ↥(γK k)) : LowerCentralQuotient K k) := by
            calc (lowerCentralCommutatorBihom K k (g : LowerCentralSeriesQuotient K (k + 2))
                  ((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k)) ^ (m₀ * mk)
                = ((lowerCentralCommutatorBihom K k (g : LowerCentralSeriesQuotient K (k + 2))
                    ((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k)) ^ m₀) ^ mk := pow_mul ..
              _ = (lowerCentralCommutatorBihom K k ((g : LowerCentralSeriesQuotient K (k + 2)) ^ m₀)
                    ((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k)) ^ mk := by
                  rw [map_pow]; rfl
              _ = lowerCentralCommutatorBihom K k
                    ((g ^ m₀ : K) : LowerCentralSeriesQuotient K (k + 2))
                    (((⟨y, hy⟩ : ↥(γK k)) : LowerCentralQuotient K k) ^ mk) := by
                  rw [← QuotientGroup.mk_pow, ← map_pow]
              _ = lowerCentralCommutatorBihom K k
                    ((g ^ m₀ : K) : LowerCentralSeriesQuotient K (k + 2))
                    ((⟨y', hy'K⟩ : ↥(γK k)) : LowerCentralQuotient K k) := by
                  rw [hy'_mk]
          rw [hpow_step, hg_eq, QuotientGroup.mk_mul, map_mul, MonoidHom.mul_apply,
            lowerCentralCommutatorBihom_def, lowerCentralCommutatorBihom_def]
          have hz_comm : ⁅z, y'⁆ ∈ γK (k + 2) :=
            commutator_lowerCentralSeries_one_le K k
              (Subgroup.commutator_mem_commutator hz_mem hy'K)
          have hz_one : ((⟨⁅z, y'⁆, commutatorElement_mem_lowerCentralSeries_succ z hy'K⟩ :
                ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hz_comm
          rw [hz_one, mul_one]
          have hhy' : ⁅y', h⁆ ∈ γH (k + 1) := Subgroup.commutator_mem_commutator hy'H_mem hhH
          have hhy'_K : ⁅y', h⁆ ∈ γK (k + 1) :=
            Subgroup.lowerCentralSeries_mono (k + 1) le_top hhy'
          have hinv_hy : ((⟨⁅h, y'⁆, commutatorElement_mem_lowerCentralSeries_succ h hy'K⟩ :
                ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)) =
              (((⟨⁅y', h⁆, hhy'_K⟩ : ↥(γK (k + 1))) : LowerCentralQuotient K (k + 1)))⁻¹ := by
            rw [← QuotientGroup.mk_inv]
            congr 1
            ext
            simp [commutatorElement_inv]
          rw [hinv_hy]
          exact Qk1.inv_mem ⟨⟨⁅y', h⁆, hhy'_K⟩, Subgroup.mem_subgroupOf.mpr hhy', rfl⟩
        exact hcomm_le
      rw [Subgroup.eq_top_iff']
      intro w
      obtain ⟨⟨x, hxK⟩, rfl⟩ := QuotientGroup.mk_surjective w
      obtain ⟨⟨x', hx'K⟩, hx', hx_eq⟩ := hγ_le hxK
      have hx_sub : (⟨x', hx'K⟩ : ↥(γK (k + 1))) = ⟨x, hxK⟩ := Subtype.ext hx_eq
      exact hx_sub ▸ hx'
    have hpow_fi : (powMonoidHom (α := LowerCentralQuotient K (k + 1)) m).range.FiniteIndex :=
      Subgroup.finiteIndex_range_powMonoidHom_of_fg (LowerCentralQuotient K (k + 1)) hm
    exact Subgroup.finiteIndex_of_le hpow_le

private lemma finiteIndex_lowerCentralSeries_subgroupOf_of_map_abelianization {K : Type*} [Group K]
    [Group.FG K] [Group.IsNilpotent K] (H : Subgroup K)
    (hfull : (H.map (Group.Abelianization.of : K →* Group.Abelianization K)).FiniteIndex) :
    ∀ k : ℕ, ((H.lowerCentralSeries k).subgroupOf
        ((⊤ : Subgroup K).lowerCentralSeries k)).FiniteIndex := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent K›
  have haux : ∀ (m k : ℕ), (⊤ : Subgroup K).lowerCentralSeries (k + m) = ⊥ →
      ((H.lowerCentralSeries k).subgroupOf
        ((⊤ : Subgroup K).lowerCentralSeries k)).FiniteIndex := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [Nat.add_zero] at hk
      have _ : Subsingleton ↥((⊤ : Subgroup K).lowerCentralSeries k) :=
        (MulEquiv.subgroupCongr hk).toEquiv.subsingleton
      infer_instance
    | succ m ih =>
      intro k hk
      have hnext : ((H.lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup K).lowerCentralSeries (k + 1))).FiniteIndex :=
        ih (k + 1) (by rwa [Nat.add_right_comm])
      let γK := (⊤ : Subgroup K).lowerCentralSeries
      let γH := H.lowerCentralSeries
      let q := QuotientGroup.mk' ((γK (k + 1)).subgroupOf (γK k))
      let A : Subgroup ↥(γK k) := (γH k).subgroupOf (γK k)
      have hmap_fi : (A.map q).FiniteIndex :=
        finiteIndex_map_lowerCentralQuotient_of_abelianization H hfull k
      have hfac := A.index_map_mul_relIndex_ker q (QuotientGroup.mk'_surjective _)
      have hker_eq : q.ker = (γK (k + 1)).subgroupOf (γK k) := QuotientGroup.ker_mk' _
      have hsub_le : (γH (k + 1)).subgroupOf (γK k) ≤ A :=
        Subgroup.subgroupOf_mono (γK k) (H.lowerCentralSeries_antitone (Nat.le_succ k))
      have hdvd : A.relIndex q.ker ∣ ((γH (k + 1)).subgroupOf (γK k)).relIndex q.ker :=
        Subgroup.relIndex_dvd_of_le_left q.ker hsub_le
      have hrel_eq : ((γH (k + 1)).subgroupOf (γK k)).relIndex q.ker =
          (γH (k + 1)).relIndex (γK (k + 1)) := by
        rw [hker_eq]
        exact Subgroup.relIndex_subgroupOf
          ((⊤ : Subgroup K).lowerCentralSeries_antitone (Nat.le_succ k))
      have hrel_ne : ((γH (k + 1)).subgroupOf (γK k)).relIndex q.ker ≠ 0 := by
        rw [hrel_eq]
        exact hnext.index_ne_zero
      have hA_ker_ne : A.relIndex q.ker ≠ 0 := ne_zero_of_dvd_ne_zero hrel_ne hdvd
      refine ⟨?_⟩
      rw [← hfac]
      exact mul_ne_zero hmap_fi.index_ne_zero hA_ker_ne
  intro k
  by_cases hkc : k ≤ c
  · exact haux (c - k) k (by rwa [Nat.add_sub_of_le hkc])
  · have hbot : (⊤ : Subgroup K).lowerCentralSeries k = ⊥ :=
      le_bot_iff.mp (hc ▸ (⊤ : Subgroup K).lowerCentralSeries_antitone (Nat.le_of_not_ge hkc))
    have _ : Subsingleton ↥((⊤ : Subgroup K).lowerCentralSeries k) :=
      (MulEquiv.subgroupCongr hbot).toEquiv.subsingleton
    infer_instance

private lemma exists_nontrivial_hom_multiplicative_rat_of_not_finiteIndex {A : Type*} [CommGroup A]
    [Group.FG A] (M : Subgroup A) (hM : ¬ M.FiniteIndex) :
    ∃ ψ : A →* Multiplicative ℚ, ψ ≠ 1 ∧ M ≤ ψ.ker := by
  let Q := A ⧸ M
  have hQ_inf : ¬ Finite Q := fun hfin ↦ hM (Subgroup.finiteIndex_iff_finite_quotient.mpr hfin)
  let T := CommGroup.torsion Q
  let F := Q ⧸ T
  have _ : Nontrivial F := by
    by_contra hnot
    have hsub : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnot
    have hT_top : T = ⊤ := QuotientGroup.subsingleton_iff.mp hsub
    have hQ_tor : IsMulTorsion Q := CommGroup.torsion_eq_top_iff.mp hT_top
    exact hQ_inf (CommGroup.finite_of_fg_isMulTorsion Q hQ_tor)
  have _ : IsMulTorsionFree F := inferInstance
  have _ : Module.Finite ℤ (Additive F) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have _ : Module.Free ℤ (Additive F) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ (Additive F)
  obtain ⟨i⟩ := b.index_nonempty
  let φ : F →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (b.coord i (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [ofAdd_add] }
  have hφ_surj : Function.Surjective φ := fun z ↦
    ⟨Additive.toMul (Multiplicative.toAdd z • b i), by simp [φ]⟩
  let ι : Multiplicative ℤ →* Multiplicative ℚ :=
    { toFun := fun z ↦ Multiplicative.ofAdd (z.toAdd : ℚ)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [ofAdd_add] }
  let π : A →* F := (QuotientGroup.mk' T).comp (QuotientGroup.mk' M)
  let ψ : A →* Multiplicative ℚ := (ι.comp φ).comp π
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective T).comp (QuotientGroup.mk'_surjective M)
  obtain ⟨y, hy⟩ := hφ_surj (Multiplicative.ofAdd (1 : ℤ))
  obtain ⟨a, ha⟩ := hπ_surj y
  refine ⟨ψ, fun h1 ↦ ?_, fun m hm ↦ ?_⟩
  · have hψa : ψ a = 1 := DFunLike.congr_fun h1 a
    change ι (φ (π a)) = 1 at hψa
    rw [ha, hy] at hψa
    have hq : (1 : ℚ) = 0 := Multiplicative.ofAdd.injective hψa
    exact one_ne_zero hq
  · rw [MonoidHom.mem_ker]
    have hm' : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
    simp [ψ, π, hm']

/-- **Extension of Rational Characters on Finitely Generated Nilpotent Groups.** If `K` is a
finitely generated nilpotent group and `H ≤ K` is a subgroup whose image in `Abelianization K` has
finite index, then every homomorphism `f : H →* Multiplicative ℚ` extends to a homomorphism
`F : K →* Multiplicative ℚ` with `F.comp H.subtype = f`. -/
theorem exists_hom_multiplicative_rat_ext_of_isNilpotent {K : Type*} [Group K]
    [Group.FG K] [Group.IsNilpotent K] (H : Subgroup K)
    (hfull : (H.map (Group.Abelianization.of : K →* Group.Abelianization K)).FiniteIndex)
    (f : H →* Multiplicative ℚ) :
    ∃ F : K →* Multiplicative ℚ, F.comp H.subtype = f := by
  have hfi1 : ((H.lowerCentralSeries 1).subgroupOf
      ((⊤ : Subgroup K).lowerCentralSeries 1)).FiniteIndex :=
    finiteIndex_lowerCentralSeries_subgroupOf_of_map_abelianization H hfull 1
  have hf_comm : ∀ h : H, (h : K) ∈ commutator K → f h = 1 := by
    intro h hhK
    have hh1 : (h : K) ∈ (⊤ : Subgroup K).lowerCentralSeries 1 := by
      rwa [Subgroup.top_lowerCentralSeries_one]
    obtain ⟨n, hn_pos, _, hn_mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      hfi1.index_ne_zero ⟨(h : K), hh1⟩
    have hn_H1 : (h : K) ^ n ∈ H.lowerCentralSeries 1 := Subgroup.mem_subgroupOf.mp hn_mem
    rw [← Subgroup.top_subtype_lowerCentralSeries H 1] at hn_H1
    obtain ⟨c, hc_mem, hc_eq⟩ := hn_H1
    have hpow_c : h ^ n = c := Subtype.ext (by simpa using hc_eq.symm)
    have hfc1 : f (h ^ n) = 1 := by
      rw [hpow_c]
      exact Group.Abelianization.commutator_le_ker f (by
        rwa [← Subgroup.top_lowerCentralSeries_one])
    rw [map_pow] at hfc1
    have hq : (n : ℚ) * Multiplicative.toAdd (f h) = 0 := by
      have := congrArg Multiplicative.toAdd hfc1
      simpa [nsmul_eq_mul] using this
    have htoAdd : Multiplicative.toAdd (f h) = 0 :=
      (mul_eq_zero.mp hq).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
    exact Multiplicative.toAdd.injective (by simpa using htoAdd)
  let M : Subgroup (Group.Abelianization K) := H.map Group.Abelianization.of
  have _ : M.FiniteIndex := hfull
  let π : H →* M :=
    ((Group.Abelianization.of : K →* Group.Abelianization K).comp H.subtype).codRestrict M
      fun h ↦ ⟨(h : K), h.2, rfl⟩
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  have hker_le : π.ker ≤ f.ker := by
    intro h hh
    rw [MonoidHom.mem_ker] at hh ⊢
    have hof : Group.Abelianization.of (h : K) = 1 := congrArg Subtype.val hh
    exact hf_comm h (by rwa [← Group.Abelianization.ker_of])
  let eM : (H ⧸ π.ker) ≃* M := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
  let fbar : M →* Multiplicative ℚ :=
    (QuotientGroup.lift π.ker f fun _ hh ↦ MonoidHom.mem_ker.mp (hker_le hh)).comp
      eM.symm.toMonoidHom
  have hfbar : ∀ h : H, fbar ⟨Group.Abelianization.of (h : K), ⟨(h : K), h.2, rfl⟩⟩ = f h := by
    intro h
    have heq : (⟨Group.Abelianization.of (h : K), ⟨(h : K), h.2, rfl⟩⟩ : M) =
      eM (QuotientGroup.mk h) :=
      rfl
    dsimp only [fbar]
    rw [heq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eM.symm_apply_apply]
    rfl
  let m : ℕ := M.index
  have hm_ne : m ≠ 0 := Subgroup.index_ne_zero
  let Fbar : Group.Abelianization K →* Multiplicative ℚ :=
    { toFun := fun a ↦
        Multiplicative.ofAdd ((m : ℚ)⁻¹ * Multiplicative.toAdd (fbar ⟨a ^ m, M.pow_index_mem a⟩))
      map_one' := by
        have h1 : (⟨(1 : Group.Abelianization K) ^ m, M.pow_index_mem 1⟩ : M) = 1 :=
          Subtype.ext (one_pow m)
        rw [h1, map_one, toAdd_one, mul_zero, ofAdd_zero]
      map_mul' := fun a b ↦ by
        have hmul : (⟨(a * b) ^ m, M.pow_index_mem (a * b)⟩ : M) =
            ⟨a ^ m, M.pow_index_mem a⟩ * ⟨b ^ m, M.pow_index_mem b⟩ :=
          Subtype.ext (mul_pow a b m)
        rw [hmul, map_mul fbar, toAdd_mul, mul_add, ofAdd_add] }
  refine ⟨Fbar.comp Group.Abelianization.of, MonoidHom.ext fun h ↦ ?_⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Fbar, MonoidHom.coe_mk, OneHom.coe_mk]
  have hpow_m : (⟨(Group.Abelianization.of (h : K)) ^ m, M.pow_index_mem _⟩ : M) =
      (⟨Group.Abelianization.of (h : K), ⟨(h : K), h.2, rfl⟩⟩ : M) ^ m :=
    Subtype.ext rfl
  rw [hpow_m, map_pow, hfbar h, toAdd_pow, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm_ne), ofAdd_toAdd]

/-- **Nontrivial Rational Character on Finitely Generated Torsion-Free Nilpotent Groups.** Every
nontrivial finitely generated torsion-free nilpotent group `K` admits a nontrivial homomorphism
`f : K →* Multiplicative ℚ`. -/
theorem exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent {K : Type*} [Group K]
    [Group.FG K] [Group.IsNilpotent K] [IsMulTorsionFree K] [Nontrivial K] :
    ∃ f : K →* Multiplicative ℚ, f ≠ 1 := by
  let M : Subgroup (Group.Abelianization K) := (⊥ : Subgroup K).map Group.Abelianization.of
  have hnot : ¬ M.FiniteIndex := by
    intro hfull
    have _ : ((⊥ : Subgroup K).lowerCentralSeries 0 |>.subgroupOf
        ((⊤ : Subgroup K).lowerCentralSeries 0)).FiniteIndex :=
      finiteIndex_lowerCentralSeries_subgroupOf_of_map_abelianization (⊥ : Subgroup K) hfull 0
    have hbot_fi : (⊥ : Subgroup K).FiniteIndex := by
      let e0 : ↥((⊤ : Subgroup K).lowerCentralSeries 0) ≃* K := Subgroup.topEquiv
      have hbot_sub : (⊥ : Subgroup K).subgroupOf ((⊤ : Subgroup K).lowerCentralSeries 0) = ⊥ :=
        Subgroup.bot_subgroupOf _
      have _ : (⊥ : Subgroup ↥((⊤ : Subgroup K).lowerCentralSeries 0)).FiniteIndex := by
        rwa [← hbot_sub]
      have hmap : (⊥ : Subgroup ↥((⊤ : Subgroup K).lowerCentralSeries 0)).map e0.toMonoidHom =
          (⊥ : Subgroup K) := Subgroup.map_bot _
      have hmap_fi := Subgroup.FiniteIndex.map_of_surjective (f := e0.toMonoidHom)
        (⊥ : Subgroup ↥((⊤ : Subgroup K).lowerCentralSeries 0)) e0.surjective
      rwa [hmap] at hmap_fi
    have hfin : Finite K := Subgroup.finiteIndex_bot_iff.mp hbot_fi
    obtain ⟨x, hx1⟩ := exists_ne (1 : K)
    exact hx1 (@isOfFinOrder_of_finite K _ _ x).eq_one'
  have _ : Group.FG (Group.Abelianization K) :=
    Group.fg_of_surjective (f := (Group.Abelianization.of : K →* Group.Abelianization K))
      QuotientGroup.mk_surjective
  obtain ⟨ψ, hψ_ne, _⟩ := exists_nontrivial_hom_multiplicative_rat_of_not_finiteIndex M hnot
  refine ⟨ψ.comp Group.Abelianization.of, fun h1 ↦ hψ_ne (MonoidHom.ext fun q ↦ ?_)⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact DFunLike.congr_fun h1 x

end NilpotentExtension

end PaperLib.Group

namespace PaperLib.SerreGraph

open TauCeti TauCeti.SerreGraph

section FiniteTreeLeaf

private lemma path_exists_cons_of_ne {Γ : SerreGraph} {a b : Γ.V} (p : Γ.Path a b)
    (hp : Path.IsReduced Γ p) (hne : a ≠ b) :
    ∃ (w : Γ.V) (q : Γ.Path a w) (f : w ⟶ b),
      p = q.cons f ∧ Path.IsReduced Γ q ∧ p.length = q.length + 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons w _ q f => exact ⟨w, q, f, rfl, hp.of_cons Γ, rfl⟩

/-- **Leaf Extraction on Finite Serre Trees.** Every finite Serre tree `Γ` with at least two
vertices has a leaf vertex `v` joined by a unique incoming dart `d₀` from a neighbor `w ≠ v`, and
the induced subgraph on `{x : Γ.V | x ≠ v}` is a Serre tree with `Nat.card Γ.V - 1` vertices. -/
theorem IsTree.exists_leaf_of_finite {Γ : SerreGraph} [Finite Γ.V]
    (hΓ : Γ.IsTree) [Nontrivial Γ.V] :
    ∃ (v w : Γ.V) (d₀ : Γ.E), v ≠ w ∧ Γ.src d₀ = w ∧ Γ.tgt d₀ = v ∧
      (∀ d : Γ.E, Γ.tgt d = v → d = d₀) ∧
      (Γ.inducedSubgraph {x : Γ.V | x ≠ v}).IsTree ∧
      Nat.card (Γ.inducedSubgraph {x : Γ.V | x ≠ v}).V = Nat.card Γ.V - 1 := by
  classical
  let _ := Fintype.ofFinite Γ.V
  let r : Γ.V := Classical.arbitrary Γ.V
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u : Γ.V ↦ Γ.dist r u)
    Finset.univ_nonempty
  obtain ⟨u₀, hu₀⟩ := exists_ne r
  have hdu₀ : 0 < Γ.dist r u₀ := Nat.pos_of_ne_zero fun h0 ↦
    hu₀ ((dist_eq_zero_iff (hΓ.nonempty_path r u₀)).mp h0).symm
  have hdv : 0 < Γ.dist r v := hdu₀.trans_le (hv_max u₀ (Finset.mem_univ u₀))
  have hrv : r ≠ v := fun h ↦ by subst h; simp at hdv
  obtain ⟨w, q, f, hp_eq, _, _⟩ :=
    path_exists_cons_of_ne (hΓ.reducedPath r v) (hΓ.reducedPath_isReduced r v) hrv
  let d₀ : Γ.E := f.1
  have hvw : v ≠ w := by
    have hne := hΓ.isAcyclic.src_ne_tgt d₀
    dsimp only [d₀] at hne
    rw [f.2.1, f.2.2] at hne
    exact hne.symm
  have hsrc₀ : Γ.src d₀ = w := f.2.1
  have htgt₀ : Γ.tgt d₀ = v := f.2.2
  have huniq : ∀ d : Γ.E, Γ.tgt d = v → d = d₀ := by
    intro d hd
    let u := Γ.src d
    let pu := hΓ.reducedPath r u
    have hpu_red : Path.IsReduced Γ pu := hΓ.reducedPath_isReduced r u
    let arr : u ⟶ v := ⟨d, rfl, hd⟩
    by_cases hred : Path.IsReduced Γ (pu.cons arr)
    · have heq := (hΓ.eq_reducedPath_of_isReduced hred).trans hp_eq
      have hdarts := congrArg (Path.darts Γ) heq
      have hlast := congrArg List.getLast? hdarts
      simp only [Path.darts_cons, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    · have hru : r ≠ u := by
        intro hru_eq
        have hnil : ∀ {a b : Γ.V}, a = b → ∀ (arr' : b ⟶ v),
            Path.IsReduced Γ ((hΓ.reducedPath a b).cons arr') := by
          intro a b h arr'
          subst h
          rw [hΓ.reducedPath_self]
          exact Path.isReduced_toPath Γ arr'
        exact hred (hnil hru_eq arr)
      obtain ⟨z, q', g, hpu_eq, hq'_red, hpu_len⟩ := path_exists_cons_of_ne pu hpu_red hru
      have hrev : d = Γ.rev g.1 := by
        by_contra hne
        have hred' : Path.IsReduced Γ ((q'.cons g).cons arr) :=
          (Path.isReduced_cons_cons Γ q' g arr).mpr ⟨hpu_eq ▸ hpu_red, hne⟩
        exact hred (hpu_eq.symm ▸ hred')
      have hzv : z = v := by
        calc z = Γ.src g.1 := g.2.1.symm
          _ = Γ.tgt (Γ.rev g.1) := (Γ.tgt_rev g.1).symm
          _ = Γ.tgt d := by rw [hrev]
          _ = v := hd
      subst hzv
      have hdist_u : Γ.dist r u = q'.length + 1 := by
        rw [← hpu_len]
        exact hΓ.isAcyclic.dist_eq_length hpu_red
      have hdist_v : Γ.dist r z = q'.length :=
        hΓ.isAcyclic.dist_eq_length hq'_red
      have hle := hv_max u (Finset.mem_univ u)
      rw [hdist_u, hdist_v] at hle
      omega
  let S : Set Γ.V := {x : Γ.V | x ≠ v}
  have hS_ne : S.Nonempty := ⟨w, hvw.symm⟩
  have hS_conv : Γ.IsConvex S := by
    rw [isConvex_iff]
    intro a ha b _ s hs e he hsrc_v
    obtain ⟨q₁, _, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ s he
    have hq₁_red : Path.IsReduced Γ (q₁.cons (Γ.dart e)) :=
      (hqr ▸ hs).of_comp_left Γ
    have hrev_tgt : Γ.tgt (Γ.rev e) = v := by rw [Γ.tgt_rev]; exact hsrc_v
    have he_rev : Γ.rev e = d₀ := huniq (Γ.rev e) hrev_tgt
    have ha_ne : a ≠ Γ.src e := hsrc_v.symm ▸ ha
    obtain ⟨_, q₂, g, hq₁_eq, _, _⟩ :=
      path_exists_cons_of_ne q₁ (hq₁_red.of_cons Γ) ha_ne
    have hg_tgt : Γ.tgt g.1 = v := g.2.2.trans hsrc_v
    have hg_eq : g.1 = d₀ := huniq g.1 hg_tgt
    have hcontra : (Γ.dart e).1 = Γ.rev g.1 := by
      rw [dart_val, hg_eq, ← he_rev, Γ.rev_rev]
    rw [hq₁_eq] at hq₁_red
    exact ((Path.isReduced_cons_cons Γ q₂ g (Γ.dart e)).mp hq₁_red).2 hcontra
  have hΓ' : (Γ.inducedSubgraph S).IsTree := hΓ.inducedSubgraph hS_ne hS_conv
  have _ : Finite (Γ.inducedSubgraph S).V := inferInstanceAs (Finite ↥S)
  let _ := Fintype.ofFinite (Γ.inducedSubgraph S).V
  let eV : Option (Γ.inducedSubgraph S).V ≃ Γ.V :=
    { toFun := fun o ↦ match o with | none => v | some x => x.1
      invFun := fun x ↦ if hx : x = v then none else some ⟨x, hx⟩
      left_inv := fun o ↦ by
        cases o with
        | none => change (if hx : v = v then none else _) = none; simp
        | some x =>
          change (if hx : x.1 = v then none else some ⟨x.1, hx⟩) = some x
          rw [dite_eq_right (fun hx ↦ absurd hx x.2)]
          exact congrArg some (Subtype.eta x x.2)
      right_inv := fun x ↦ by
        by_cases hx : x = v
        · simp [hx]
        · simp [hx] }
  have hcard : Nat.card (Γ.inducedSubgraph S).V = Nat.card Γ.V - 1 := by
    have h1 := Fintype.card_congr eV
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h1
    omega
  exact ⟨v, w, d₀, hvw, hsrc₀, htgt₀, huniq, hΓ', hcard⟩

end FiniteTreeLeaf

end PaperLib.SerreGraph

namespace PaperLib.GraphOfGroups.π₁Tree

open TauCeti TauCeti.GraphOfGroups TauCeti.GraphOfGroups.π₁Tree

section TreeNilpotent

private lemma exists_nontrivial_hom_of_tree_base {Γ : SerreGraph}
    (hΓ : Γ.IsTree) (hcard : Nat.card Γ.V = 1) (𝔸 : GraphOfGroups Γ)
    [∀ v : Γ.V, _root_.Group.FG (𝔸.vertexGroup v)]
    [∀ v : Γ.V, _root_.Group.IsNilpotent (𝔸.vertexGroup v)]
    [∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v)]
    (hne : ∃ v₀ : Γ.V, Nontrivial (𝔸.vertexGroup v₀)) :
    ∃ f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ, f ≠ 1 := by
  obtain ⟨hsub, hneV⟩ := Nat.card_eq_one_iff_unique.mp hcard
  let _ : Unique Γ.V := ⟨⟨hneV.some⟩, fun a ↦ hsub.elim a hneV.some⟩
  let _ : IsEmpty Γ.E := ⟨fun e ↦ hΓ.isAcyclic.src_ne_tgt e (Subsingleton.elim _ _)⟩
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀_eq : v₀ = default := Subsingleton.elim v₀ default
  have _ : Nontrivial (𝔸.vertexGroup default) := hv₀_eq ▸ hv₀
  obtain ⟨g, hg⟩ := PaperLib.Group.exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent
    (K := 𝔸.vertexGroup default)
  let e := vertexEquivOfIsEmpty 𝔸 Set.univ
  refine ⟨g.comp e.symm.toMonoidHom, fun h1 ↦ hg (MonoidHom.ext fun a ↦ ?_)⟩
  have hfa := DFunLike.congr_fun h1 (e a)
  change g (e.symm (e a)) = 1 at hfa
  rwa [e.symm_apply_apply] at hfa

private noncomputable abbrev inducedSubgraphGraphOfGroups {Γ : SerreGraph} (S : Set Γ.V)
    (𝔸 : GraphOfGroups Γ) : GraphOfGroups (Γ.inducedSubgraph S) where
  vertexGroup u := 𝔸.vertexGroup u.1
  edgeGroup y := 𝔸.edgeGroup ((Γ.inducedInclusion S).mapGeomEdge y)
  ω e := (𝔸.ω e.1).comp
    (MulEquiv.cast (M := 𝔸.edgeGroup)
      ((Γ.inducedInclusion S).mapGeomEdge_toGeomEdge e)).toMonoidHom
  ω_injective e := (𝔸.ω_injective e.1).comp (MulEquiv.injective _)

private lemma exists_nontrivial_hom_of_tree_not_finiteIndex {Γ : SerreGraph}
    (𝔸 : GraphOfGroups Γ) (v w : Γ.V) (d₀ : Γ.E) (hvw : v ≠ w)
    (hsrc₀ : Γ.src d₀ = w) (htgt₀ : Γ.tgt d₀ = v)
    (huniq : ∀ d : Γ.E, Γ.tgt d = v → d = d₀)
    [_root_.Group.FG (𝔸.vertexGroup v)]
    (hM : ¬ (((((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp
      (𝔸.ω d₀)).range).map (_root_.Group.Abelianization.of : 𝔸.vertexGroup v →* _)).FiniteIndex)) :
    ∃ f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ, f ≠ 1 := by
  classical
  let imgV : Subgroup (𝔸.vertexGroup v) :=
    ((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp (𝔸.ω d₀)).range
  let M : Subgroup (_root_.Group.Abelianization (𝔸.vertexGroup v)) :=
    imgV.map _root_.Group.Abelianization.of
  have _ : _root_.Group.FG (_root_.Group.Abelianization (𝔸.vertexGroup v)) :=
    _root_.Group.fg_of_surjective (f := (_root_.Group.Abelianization.of : 𝔸.vertexGroup v →* _))
      QuotientGroup.mk_surjective
  obtain ⟨ψbar, hψbar_ne, hψbar_ker⟩ :=
    PaperLib.Group.exists_nontrivial_hom_multiplicative_rat_of_not_finiteIndex M hM
  let ψ : 𝔸.vertexGroup v →* Multiplicative ℚ := ψbar.comp _root_.Group.Abelianization.of
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ hψbar_ne (MonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun h1 x)
  have hψ_ω : ∀ c : 𝔸.edgeGroup (Γ.toGeomEdge d₀),
      ψ (MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀ (𝔸.ω d₀ c)) = 1 := fun c ↦ by
    have hmem :
        _root_.Group.Abelianization.of (MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀ (𝔸.ω d₀ c)) ∈
        M := ⟨_, ⟨c, rfl⟩, rfl⟩
    exact MonoidHom.mem_ker.mp (hψbar_ker hmem)
  let Φ : ∀ u : Γ.V, 𝔸.vertexGroup u →* Multiplicative ℚ := fun u ↦
    if hu : u = v then ψ.comp (MulEquiv.cast (M := 𝔸.vertexGroup) hu).toMonoidHom else 1
  have hrel : ∀ (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
      (1 : Multiplicative ℚ) * Φ (Γ.tgt e) (𝔸.ω e c) * (1 : Multiplicative ℚ)⁻¹ =
        Φ (Γ.src e) (𝔸.α e c) := by
    intro e c
    rw [one_mul, inv_one, mul_one]
    by_cases ht : Γ.tgt e = v
    · have he_d₀ : e = d₀ := huniq e ht
      subst e
      have hs : Γ.src d₀ ≠ v := hsrc₀ ▸ hvw.symm
      dsimp only [Φ]
      split_ifs
      exact hψ_ω c
    · by_cases hs : Γ.src e = v
      · have hrev_d₀ : Γ.rev e = d₀ := huniq (Γ.rev e) (by rw [Γ.tgt_rev]; exact hs)
        have he_rev : e = Γ.rev d₀ := by rw [← hrev_d₀, Γ.rev_rev]
        subst e
        have ht' : Γ.tgt (Γ.rev d₀) ≠ v := by rw [Γ.tgt_rev, hsrc₀]; exact hvw.symm
        dsimp only [Φ]
        split_ifs
        simp only [MonoidHom.coe_comp, MulEquiv.toMonoidHom_eq_coe,
          TauCeti.GraphOfGroups.α_rev_apply, MulEquiv.cast_apply]
        exact (hψ_ω _).symm
      · simp [Φ, ht, hs]
  let f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ :=
    lift Φ (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ inv_one.symm) hrel
  refine ⟨f, fun h1 ↦ hψ_ne (MonoidHom.ext fun a ↦ ?_)⟩
  have ha := DFunLike.congr_fun h1 (TauCeti.GraphOfGroups.π₁Tree.of Set.univ v a)
  simpa [f, Φ] using ha

private lemma exists_nontrivial_of_leaf_finiteIndex {Γ : SerreGraph}
    (𝔸 : GraphOfGroups Γ) [∀ v : Γ.V, _root_.Group.FG (𝔸.vertexGroup v)]
    [∀ v : Γ.V, _root_.Group.IsNilpotent (𝔸.vertexGroup v)]
    [∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v)]
    (hne : ∃ v₀ : Γ.V, Nontrivial (𝔸.vertexGroup v₀))
    (v w : Γ.V) (d₀ : Γ.E) (hvw : v ≠ w) (hsrc₀ : Γ.src d₀ = w) (htgt₀ : Γ.tgt d₀ = v)
    (hM : ((((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp
      (𝔸.ω d₀)).range).map (_root_.Group.Abelianization.of : 𝔸.vertexGroup v →* _)).FiniteIndex) :
    ∃ u₀ : Γ.V, u₀ ≠ v ∧ Nontrivial (𝔸.vertexGroup u₀) := by
  let imgV : Subgroup (𝔸.vertexGroup v) :=
    ((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp (𝔸.ω d₀)).range
  let M : Subgroup (_root_.Group.Abelianization (𝔸.vertexGroup v)) :=
    imgV.map _root_.Group.Abelianization.of
  by_contra hnone
  push Not at hnone
  have hsub_u : ∀ u : Γ.V, u ≠ v → Subsingleton (𝔸.vertexGroup u) := fun u hu ↦ hnone u hu
  have _ : Subsingleton (𝔸.vertexGroup w) := hsub_u w hvw.symm
  have _ : Subsingleton (𝔸.vertexGroup (Γ.src d₀)) := hsrc₀ ▸ inferInstance
  have _ : Subsingleton (𝔸.edgeGroup (Γ.toGeomEdge d₀)) := (𝔸.α_injective d₀).subsingleton
  have himg_bot : imgV = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    rw [Subsingleton.elim c 1, map_one, Subgroup.mem_bot]
  have hM_bot : M = ⊥ := by simp [M, himg_bot]
  have hfin_ab : Finite (_root_.Group.Abelianization (𝔸.vertexGroup v)) :=
    Subgroup.finiteIndex_bot_iff.mp (hM_bot ▸ hM)
  have hsub_v : Subsingleton (𝔸.vertexGroup v) := by
    by_contra hnot
    have _ : Nontrivial (𝔸.vertexGroup v) := not_subsingleton_iff_nontrivial.mp hnot
    obtain ⟨g, hg⟩ := PaperLib.Group.exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent
      (K := 𝔸.vertexGroup v)
    let gbar := _root_.Group.Abelianization.lift g
    have hgbar_one : gbar = 1 := MonoidHom.ext fun q ↦ by
      have hfin_q := @isOfFinOrder_of_finite _ _ hfin_ab q
      obtain ⟨k, hk_pos, hk_pow⟩ := hfin_q.exists_pow_eq_one
      have hqpow : (gbar q) ^ k = 1 := by rw [← map_pow, hk_pow, map_one]
      have htoAdd : (k : ℚ) * Multiplicative.toAdd (gbar q) = 0 := by
        have := congrArg Multiplicative.toAdd hqpow
        simpa [nsmul_eq_mul] using this
      have hz : Multiplicative.toAdd (gbar q) = 0 :=
        (mul_eq_zero.mp htoAdd).resolve_left (Nat.cast_ne_zero.mpr hk_pos.ne')
      exact Multiplicative.toAdd.injective (by simpa using hz)
    exact hg (MonoidHom.ext fun x ↦ by
      simpa [gbar] using DFunLike.congr_fun hgbar_one (_root_.Group.Abelianization.of x))
  obtain ⟨v₀, hv₀⟩ := hne
  by_cases hv₀_eq : v₀ = v
  · exact not_nontrivial_iff_subsingleton.mpr (hv₀_eq ▸ hsub_v) hv₀
  · exact not_nontrivial_iff_subsingleton.mpr (hsub_u v₀ hv₀_eq) hv₀

private lemma exists_nontrivial_hom_of_tree_finiteIndex_step {Γ : SerreGraph}
    (𝔸 : GraphOfGroups Γ) (v w : Γ.V) (d₀ : Γ.E)
    [_root_.Group.FG (𝔸.vertexGroup v)] [_root_.Group.IsNilpotent (𝔸.vertexGroup v)]
    (hvw : v ≠ w) (hsrc₀ : Γ.src d₀ = w) (htgt₀ : Γ.tgt d₀ = v)
    (huniq : ∀ d : Γ.E, Γ.tgt d = v → d = d₀)
    (hM : ((((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp
      (𝔸.ω d₀)).range).map (_root_.Group.Abelianization.of : 𝔸.vertexGroup v →* _)).FiniteIndex)
    (φ' : π₁Tree (inducedSubgraphGraphOfGroups {x : Γ.V | x ≠ v} 𝔸) Set.univ →*
      Multiplicative ℚ) (hφ' : φ' ≠ 1) :
    ∃ f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ, f ≠ 1 := by
  classical
  let S : Set Γ.V := {x : Γ.V | x ≠ v}
  let Γ' := Γ.inducedSubgraph S
  let j := Γ.inducedInclusion S
  let 𝔸' := inducedSubgraphGraphOfGroups S 𝔸
  let imgV : Subgroup (𝔸.vertexGroup v) :=
    ((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp (𝔸.ω d₀)).range
  let hwS : w ∈ S := hvw.symm
  let f_edge : 𝔸.edgeGroup (Γ.toGeomEdge d₀) →* Multiplicative ℚ :=
    (φ'.comp (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ ⟨w, hwS⟩)).comp
      ((MulEquiv.cast (M := 𝔸.vertexGroup) hsrc₀).toMonoidHom.comp (𝔸.α d₀))
  let ω₀ : 𝔸.edgeGroup (Γ.toGeomEdge d₀) →* 𝔸.vertexGroup v :=
    (MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp (𝔸.ω d₀)
  have hω₀_inj : Function.Injective ω₀ :=
    (MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).injective.comp (𝔸.ω_injective d₀)
  let eω : 𝔸.edgeGroup (Γ.toGeomEdge d₀) ≃* imgV := MonoidHom.ofInjective hω₀_inj
  let g₀ : imgV →* Multiplicative ℚ := f_edge.comp eω.symm.toMonoidHom
  obtain ⟨ψ, hψ⟩ := PaperLib.Group.exists_hom_multiplicative_rat_ext_of_isNilpotent imgV hM g₀
  have hψ_ext : ∀ c : 𝔸.edgeGroup (Γ.toGeomEdge d₀),
      ψ (MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀ (𝔸.ω d₀ c)) =
        φ' (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ ⟨w, hwS⟩
          (MulEquiv.cast (M := 𝔸.vertexGroup) hsrc₀ (𝔸.α d₀ c))) := fun c ↦ by
    calc ψ (MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀ (𝔸.ω d₀ c))
        = (ψ.comp imgV.subtype) (eω c) := rfl
      _ = g₀ (eω c) := by rw [hψ]
      _ = f_edge c := by
          rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eω.symm_apply_apply]
  let Φ : ∀ u : Γ.V, 𝔸.vertexGroup u →* Multiplicative ℚ := fun u ↦
    if hu : u = v then ψ.comp (MulEquiv.cast (M := 𝔸.vertexGroup) hu).toMonoidHom
    else φ'.comp (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ ⟨u, hu⟩)
  have hΦ_ne : ∀ {u : Γ.V} (hu : u ≠ v) (a : 𝔸.vertexGroup u),
      Φ u a = φ' (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ ⟨u, hu⟩ a) := fun hu a ↦ by
    dsimp only [Φ]
    split_ifs with h_eq
    · exact absurd h_eq hu
    · rfl
  have hrel : ∀ (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
      (1 : Multiplicative ℚ) * Φ (Γ.tgt e) (𝔸.ω e c) * (1 : Multiplicative ℚ)⁻¹ =
        Φ (Γ.src e) (𝔸.α e c) := by
    intro e c
    rw [one_mul, inv_one, mul_one]
    have hcongr_of : ∀ {u₁ u₂ : Γ'.V}, u₁ = u₂ →
        ∀ {x₁ : 𝔸'.vertexGroup u₁} {x₂ : 𝔸'.vertexGroup u₂}, x₁ ≍ x₂ →
        φ' (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ u₁ x₁) =
          φ' (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ u₂ x₂) := by
      intro u₁ u₂ hu x₁ x₂ hx
      cases hu
      cases hx
      rfl
    by_cases ht : Γ.tgt e = v
    · have he_d₀ : e = d₀ := huniq e ht
      subst e
      rw [hΦ_ne (u := Γ.src d₀) (by rw [hsrc₀]; exact hvw.symm)]
      dsimp only [Φ]
      split_ifs
      exact (hψ_ext c).trans (hcongr_of
        (Subtype.ext (show w = Γ.src d₀ from hsrc₀.symm))
        (by rw [MulEquiv.cast_apply]; exact cast_heq _ _))
    · by_cases hs : Γ.src e = v
      · have hrev_d₀ : Γ.rev e = d₀ := huniq (Γ.rev e) (by rw [Γ.tgt_rev]; exact hs)
        have he_rev : e = Γ.rev d₀ := by rw [← hrev_d₀, Γ.rev_rev]
        subst e
        have ht' : Γ.tgt (Γ.rev d₀) ≠ v := by rw [Γ.tgt_rev, hsrc₀]; exact hvw.symm
        rw [hΦ_ne (u := Γ.tgt (Γ.rev d₀)) ht']
        dsimp only [Φ]
        split_ifs
        simp only [MulEquiv.toMonoidHom_eq_coe, TauCeti.GraphOfGroups.ω_rev_apply,
          TauCeti.GraphOfGroups.α_rev_apply, MulEquiv.cast_apply]
        let c' := MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev d₀) c
        have hcast_l :
            _root_.cast (congrArg 𝔸.vertexGroup (Γ.tgt_rev d₀).symm) (𝔸.α d₀ c') ≍
            MulEquiv.cast (M := 𝔸.vertexGroup) hsrc₀ (𝔸.α d₀ c') :=
          (cast_heq _ _).trans (cast_heq _ _).symm
        have hcast_r :
            _root_.cast (congrArg 𝔸.vertexGroup hs) (𝔸.ω d₀ c') =
            MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀ (𝔸.ω d₀ c') :=
          eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
        have hφ_eq := hcongr_of
          (Subtype.ext (show Γ.tgt (Γ.rev d₀) = w by rw [Γ.tgt_rev, hsrc₀]) :
            (⟨Γ.tgt (Γ.rev d₀), ht'⟩ : Γ'.V) = ⟨w, hwS⟩)
          hcast_l
        change φ' (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸') Set.univ ⟨Γ.tgt (Γ.rev d₀), ht'⟩
              (_root_.cast (congrArg 𝔸.vertexGroup (Γ.tgt_rev d₀).symm) (𝔸.α d₀ c'))) =
            ψ (_root_.cast (congrArg 𝔸.vertexGroup hs) (𝔸.ω d₀ c'))
        rw [hφ_eq, hcast_r]
        exact (hψ_ext c').symm
      · let e' : Γ'.E := ⟨e, hs, ht⟩
        rw [hΦ_ne ht, hΦ_ne hs]
        let c' := (MulEquiv.cast (M := 𝔸.edgeGroup) (j.mapGeomEdge_toGeomEdge e')).symm c
        have hω' : 𝔸'.ω e' c' = 𝔸.ω e c := by
          dsimp only [𝔸', inducedSubgraphGraphOfGroups]
          exact congrArg (𝔸.ω e)
            (MulEquiv.apply_symm_apply
              (MulEquiv.cast (M := 𝔸.edgeGroup) (j.mapGeomEdge_toGeomEdge e')) c)
        have hα' : 𝔸'.α e' c' = 𝔸.α e c := by
          rw [𝔸'.α_apply, 𝔸.α_apply]
          apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          have hc_heq :
              MulEquiv.cast (M := 𝔸.edgeGroup) (j.mapGeomEdge_toGeomEdge (Γ'.rev e'))
                (MulEquiv.cast (M := 𝔸'.edgeGroup) (Γ'.toGeomEdge_rev e').symm c') ≍
              MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c := by
            refine (cast_heq _ _).trans <| (cast_heq _ _).trans ?_
            exact (cast_heq _ _).trans (cast_heq _ _).symm
          have hω_heq : 𝔸'.ω (Γ'.rev e')
                (MulEquiv.cast (M := 𝔸'.edgeGroup) (Γ'.toGeomEdge_rev e').symm c') ≍
              𝔸.ω (Γ.rev e)
                (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e).symm c) := by
            change 𝔸.ω (Γ.rev e) _ ≍ 𝔸.ω (Γ.rev e) _
            exact congr_arg_heq (𝔸.ω (Γ.rev e)) (eq_of_heq hc_heq)
          exact hω_heq.trans (cast_heq _ _).symm
        have hrel' :=
          TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸') (T := Set.univ) e' c'
        rw [TauCeti.GraphOfGroups.π₁Tree.edge_eq_one (Set.mem_univ e'),
          one_mul, inv_one, mul_one] at hrel'
        have hmap := congrArg φ' hrel'
        rw [hω', hα'] at hmap
        exact hmap
  let f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ :=
    lift Φ (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ ↦ inv_one.symm) hrel
  refine ⟨f, fun h1 ↦ hφ' (hom_ext (fun u' ↦ ?_) (fun e' ↦ by simp))⟩
  have hf_u := congrArg (fun g : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ ↦
    g.comp (TauCeti.GraphOfGroups.π₁Tree.of Set.univ u'.1)) h1
  simp only [f, lift_comp_of, MonoidHom.one_comp] at hf_u
  ext a
  have ha := DFunLike.congr_fun hf_u a
  dsimp only [Φ] at ha
  split_ifs at ha with h_eq
  · exact absurd h_eq u'.2
  · exact congrArg Multiplicative.toAdd ha

/-- **Nontrivial Rational Character on Finite Serre Trees of Nilpotent Groups.** If `Γ` is a
finite Serre tree and `𝔸` is a graph of groups over `Γ` whose vertex groups are finitely
generated, nilpotent, and torsion-free, with at least one nontrivial vertex group, then
`π₁Tree 𝔸 Set.univ` admits a nontrivial homomorphism to `Multiplicative ℚ`. -/
theorem exists_nontrivial_hom_multiplicative_rat_of_tree_isNilpotent
    {Γ : SerreGraph} [Finite Γ.V] (hΓ : Γ.IsTree) (𝔸 : GraphOfGroups Γ)
    [∀ v : Γ.V, _root_.Group.FG (𝔸.vertexGroup v)]
    [∀ v : Γ.V, _root_.Group.IsNilpotent (𝔸.vertexGroup v)]
    [∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v)]
    (hne : ∃ v₀ : Γ.V, Nontrivial (𝔸.vertexGroup v₀)) :
    ∃ f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ, f ≠ 1 := by
  classical
  suffices h : ∀ (n : ℕ) (Γ : SerreGraph) [Finite Γ.V], Γ.IsTree →
      ∀ (𝔸 : GraphOfGroups Γ) [∀ v : Γ.V, _root_.Group.FG (𝔸.vertexGroup v)]
      [∀ v : Γ.V, _root_.Group.IsNilpotent (𝔸.vertexGroup v)]
      [∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v)],
      (∃ v₀ : Γ.V, Nontrivial (𝔸.vertexGroup v₀)) → Nat.card Γ.V = n →
      ∃ f : π₁Tree 𝔸 Set.univ →* Multiplicative ℚ, f ≠ 1 from
    h (Nat.card Γ.V) Γ hΓ 𝔸 hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ _ hΓ 𝔸 _ _ _ hne hn
    have _ : Nonempty Γ.V := (Γ.connected_iff.mp hΓ.connected).1
    have hpos : 0 < Nat.card Γ.V := Nat.card_pos
    rcases Nat.lt_trichotomy (Nat.card Γ.V) 1 with hlt | heq1 | hgt1
    · omega
    · exact exists_nontrivial_hom_of_tree_base hΓ heq1 𝔸 hne
    · have _ : Nontrivial Γ.V := Finite.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨v, w, d₀, hvw, hsrc₀, htgt₀, huniq, hΓ', hcard'⟩ :=
        PaperLib.SerreGraph.IsTree.exists_leaf_of_finite hΓ
      let S : Set Γ.V := {x : Γ.V | x ≠ v}
      let Γ' := Γ.inducedSubgraph S
      by_cases hM : ((((MulEquiv.cast (M := 𝔸.vertexGroup) htgt₀).toMonoidHom.comp
          (𝔸.ω d₀)).range).map
          (_root_.Group.Abelianization.of : 𝔸.vertexGroup v →* _)).FiniteIndex
      · obtain ⟨u₀, hu₀_ne, hu₀_nt⟩ :=
          exists_nontrivial_of_leaf_finiteIndex 𝔸 hne v w d₀ hvw hsrc₀ htgt₀ hM
        let 𝔸' := inducedSubgraphGraphOfGroups S 𝔸
        have _ : Finite Γ'.V := inferInstanceAs (Finite ↥S)
        have hlt : Nat.card Γ'.V < n := by rw [← hn, hcard']; omega
        obtain ⟨φ', hφ'⟩ := ih (Nat.card Γ'.V) hlt Γ' hΓ' 𝔸' ⟨⟨u₀, hu₀_ne⟩, hu₀_nt⟩ rfl
        exact exists_nontrivial_hom_of_tree_finiteIndex_step 𝔸 v w d₀ hvw hsrc₀ htgt₀ huniq hM
          φ' hφ'
      · exact exists_nontrivial_hom_of_tree_not_finiteIndex 𝔸 v w d₀ hvw hsrc₀ htgt₀ huniq hM

end TreeNilpotent

end PaperLib.GraphOfGroups.π₁Tree

namespace PaperLib.HNNExtension

open _root_.HNNExtension

section NilpotentHNN

private lemma isNilpotent_of_injective {G H : Type*} [Group G] [Group H]
    [_root_.Group.IsNilpotent H] (f : G →* H) (hf : Function.Injective f) :
    _root_.Group.IsNilpotent G :=
  (_root_.Group.isNilpotent_congr (MonoidHom.ofInjective hf)).mpr inferInstance

private lemma fg_of_injective_of_isPolycyclic {G H : Type*} [Group G] [Group H]
    [_root_.Group.IsPolycyclic H] (f : G →* H) (hf : Function.Injective f) :
    _root_.Group.FG G := by
  have _ : _root_.Group.IsPolycyclic f.range := _root_.Group.IsPolycyclic.subgroup f.range
  have _ : _root_.Group.FG f.range := _root_.Group.IsPolycyclic.fg
  exact _root_.Group.fg_of_surjective (f := (MonoidHom.ofInjective hf).symm.toMonoidHom)
    (MonoidHom.ofInjective hf).symm.surjective

private noncomputable def stabilizerEquivBase {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) (x : (bassSerreGTree φ).V) :
    G ≃* MulAction.stabilizer (HNNExtension G A B φ) x :=
  let g := (MulAction.exists_smul_eq (HNNExtension G A B φ) (bassSerreBaseVertex φ) x).choose
  have hg : g • bassSerreBaseVertex φ = x :=
    (MulAction.exists_smul_eq (HNNExtension G A B φ) (bassSerreBaseVertex φ) x).choose_spec
  have hstab : MulAction.stabilizer (HNNExtension G A B φ) x =
      (_root_.HNNExtension.of (φ := φ)).range.map (MulAut.conj g).toMonoidHom := by
    rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, stabilizer_bassSerreBaseVertex]
  (MonoidHom.ofInjective (_root_.HNNExtension.of_injective (φ := φ))).trans
    ((MulEquiv.subgroupMap (MulAut.conj g) (_root_.HNNExtension.of (φ := φ)).range).trans
      (MulEquiv.subgroupCongr hstab.symm))

private lemma isIndicable_of_hyperbolic_subgroup {G : Type*} [Group G]
    [_root_.Group.IsPolycyclic G] [_root_.Group.IsNilpotent G] [IsMulTorsionFree G]
    {A B : Subgroup G} (φ : A ≃* B) (H : Subgroup (HNNExtension G A B φ))
    [_root_.Group.FG H] [Nontrivial H]
    (hhyp : ∃ h : H, ((bassSerreGTree φ).restrictSubgroup H).IsHyperbolic h) :
    _root_.Group.IsIndicable H := by
  classical
  let TH := (bassSerreGTree φ).restrictSubgroup H
  let S := TH.minimalSubtree hhyp
  have hmin : S.IsMinimal := TH.minimalSubtree_isMinimal hhyp
  have _ : Finite (S.toSerreGraph.quotientGraph H).V := hmin.finite_quotientGraph_V
  have _ : Finite (S.toSerreGraph.quotientGraph H).E := hmin.finite_quotientGraph_E
  obtain ⟨T₀, L, ⟨e⟩⟩ :=
    TauCeti.SerreGraph.exists_quotientGraphOfGroups_equiv S.toSerreGraph H S.isTree
  let Δ := S.toSerreGraph.quotientGraph H
  let 𝔸 := L.quotientGraphOfGroups
  by_cases hT₀ : T₀.darts = Set.univ
  · have hΔ_tree : Δ.IsTree := by
      refine (Δ.isTree_iff).mpr
        ⟨(Δ.restrictInclusion T₀.darts T₀.rev_mem).connected_of_surjective
          Function.surjective_id T₀.isTree.connected, ?_⟩
      rw [Δ.isAcyclic_iff]
      intro u p hp
      exact (Δ.isAcyclic_restrict_iff T₀.darts T₀.rev_mem).mp T₀.isTree.isAcyclic
        u p hp fun _ _ ↦ hT₀ ▸ Set.mem_univ _
    have hemb : ∀ v : Δ.V, ∃ f : 𝔸.vertexGroup v →* G, Function.Injective f := fun v ↦ by
      let x : (bassSerreGTree φ).V := (L.liftV v).1
      let eG := stabilizerEquivBase φ x
      let toStab : 𝔸.vertexGroup v →* MulAction.stabilizer (HNNExtension G A B φ) x :=
        { toFun := fun a ↦ ⟨a.1.1, congrArg Subtype.val a.2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have htoStab : Function.Injective toStab := fun a b h ↦
        Subtype.ext (Subtype.ext
          (congrArg (fun z : MulAction.stabilizer (HNNExtension G A B φ) x ↦ z.1) h))
      exact ⟨eG.symm.toMonoidHom.comp toStab, eG.symm.injective.comp htoStab⟩
    choose fV hfV using hemb
    have _ : ∀ v : Δ.V, _root_.Group.FG (𝔸.vertexGroup v) := fun v ↦
      fg_of_injective_of_isPolycyclic (fV v) (hfV v)
    have _ : ∀ v : Δ.V, _root_.Group.IsNilpotent (𝔸.vertexGroup v) := fun v ↦
      isNilpotent_of_injective (fV v) (hfV v)
    have _ : ∀ v : Δ.V, IsMulTorsionFree (𝔸.vertexGroup v) := fun v ↦
      (hfV v).isMulTorsionFree
    have hneV : ∃ v₀ : Δ.V, Nontrivial (𝔸.vertexGroup v₀) := by
      by_contra hnone
      push Not at hnone
      have hid : MonoidHom.id (TauCeti.GraphOfGroups.π₁Tree 𝔸 T₀.darts) = 1 :=
        TauCeti.GraphOfGroups.π₁Tree.hom_ext
          (fun v ↦ MonoidHom.ext fun a ↦ by
            have _ := hnone v
            simp [Subsingleton.elim a 1])
          fun d ↦ by simp [TauCeti.GraphOfGroups.π₁Tree.edge_eq_one (hT₀ ▸ Set.mem_univ d)]
      have hsub_H : Subsingleton H := by
        refine ⟨fun a b ↦ e.symm.injective ?_⟩
        have ha := DFunLike.congr_fun hid (e.symm a)
        have hb := DFunLike.congr_fun hid (e.symm b)
        exact ha.trans hb.symm
      exact not_nontrivial_iff_subsingleton.mpr hsub_H inferInstance
    obtain ⟨f', hf'⟩ :=
      PaperLib.GraphOfGroups.π₁Tree.exists_nontrivial_hom_multiplicative_rat_of_tree_isNilpotent
        hΔ_tree 𝔸 hneV
    let toUniv : TauCeti.GraphOfGroups.π₁Tree 𝔸 T₀.darts →*
        TauCeti.GraphOfGroups.π₁Tree 𝔸 Set.univ :=
      TauCeti.GraphOfGroups.π₁Tree.lift
        (fun v ↦ TauCeti.GraphOfGroups.π₁Tree.of Set.univ v)
        (fun d ↦ TauCeti.GraphOfGroups.π₁Tree.edge Set.univ d)
        (fun d _ ↦ TauCeti.GraphOfGroups.π₁Tree.edge_eq_one (Set.mem_univ d))
        (fun d ↦ TauCeti.GraphOfGroups.π₁Tree.edge_rev d)
        (fun d c ↦ TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv d c)
    have htoUniv_surj : Function.Surjective toUniv := by
      let fromUniv : TauCeti.GraphOfGroups.π₁Tree 𝔸 Set.univ →*
          TauCeti.GraphOfGroups.π₁Tree 𝔸 T₀.darts :=
        TauCeti.GraphOfGroups.π₁Tree.lift
          (fun v ↦ TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v)
          (fun d ↦ TauCeti.GraphOfGroups.π₁Tree.edge T₀.darts d)
          (fun d _ ↦ TauCeti.GraphOfGroups.π₁Tree.edge_eq_one (hT₀ ▸ Set.mem_univ d))
          (fun d ↦ TauCeti.GraphOfGroups.π₁Tree.edge_rev d)
          (fun d c ↦ TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv d c)
      refine Function.RightInverse.surjective (g := fromUniv) fun x ↦ ?_
      have hid : toUniv.comp fromUniv = MonoidHom.id _ :=
        TauCeti.GraphOfGroups.π₁Tree.hom_ext
          (fun v ↦ MonoidHom.ext fun a ↦ by simp [toUniv, fromUniv])
          fun d ↦ by simp [toUniv, fromUniv]
      exact DFunLike.congr_fun hid x
    let f : H →* Multiplicative ℚ := (f'.comp toUniv).comp e.symm.toMonoidHom
    have hf : f ≠ 1 := fun h1 ↦ hf' (MonoidHom.ext fun z ↦ by
      obtain ⟨y, rfl⟩ := htoUniv_surj z
      simpa [f] using DFunLike.congr_fun h1 (e y))
    exact PaperLib.Group.isIndicable_of_fg_of_nontrivial_hom_additive_rat f hf
  · have hex : ∃ d₀ : Δ.E, d₀ ∉ T₀.darts := by
      by_contra hnone
      push Not at hnone
      exact hT₀ (Set.eq_univ_of_forall hnone)
    obtain ⟨d₀, hd₀⟩ := hex
    have hrev_d₀ : Δ.rev d₀ ∉ T₀.darts := fun h ↦
      hd₀ (Δ.rev_rev d₀ ▸ T₀.rev_mem _ h)
    let h : Δ.E → Multiplicative ℤ := fun d ↦
      if d = d₀ then Multiplicative.ofAdd 1
      else if d = Δ.rev d₀ then Multiplicative.ofAdd (-1)
      else 1
    have hT : ∀ d ∈ T₀.darts, h d = 1 := fun d hd ↦ by
      have h1 : d ≠ d₀ := fun heq ↦ hd₀ (heq ▸ hd)
      have h2 : d ≠ Δ.rev d₀ := fun heq ↦ hrev_d₀ (heq ▸ hd)
      simp [h, h1, h2]
    have hrev : ∀ d : Δ.E, h (Δ.rev d) = (h d)⁻¹ := fun d ↦ by
      by_cases h1 : d = d₀
      · subst h1
        have hne : Δ.rev d ≠ d := Δ.rev_ne d
        simp [h, hne]
      · by_cases h2 : d = Δ.rev d₀
        · subst h2
          rw [Δ.rev_rev]
          have hne : Δ.rev d₀ ≠ d₀ := Δ.rev_ne d₀
          simp [h, hne]
        · have h1' : Δ.rev d ≠ d₀ := fun heq ↦ h2 (by rw [← heq, Δ.rev_rev])
          have h2' : Δ.rev d ≠ Δ.rev d₀ := fun heq ↦ h1 (Δ.rev_injective heq)
          simp [h, h1, h2, h1', h2']
    let ψ : TauCeti.GraphOfGroups.π₁Tree 𝔸 T₀.darts →* Multiplicative ℤ :=
      TauCeti.GraphOfGroups.π₁Tree.lift (fun _ ↦ 1) h hT hrev fun _ _ ↦ by simp
    have hψ_d₀ : ψ (TauCeti.GraphOfGroups.π₁Tree.edge T₀.darts d₀) =
        Multiplicative.ofAdd (1 : ℤ) := by
      simp [ψ, h]
    refine ⟨ψ.comp e.symm.toMonoidHom, fun z ↦ ?_⟩
    refine ⟨e ((TauCeti.GraphOfGroups.π₁Tree.edge T₀.darts d₀) ^ Multiplicative.toAdd z), ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply, map_zpow,
      hψ_d₀, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- **Local Indicability of Finitely Generated Torsion-Free Nilpotent HNN Extensions.** If `G` is
a finitely generated torsion-free nilpotent group and `φ : A ≃* B` is an isomorphism between
subgroups `A, B ≤ G`, then `HNNExtension G A B φ` is locally indicable. -/
theorem isLocallyIndicable_of_fg_isNilpotent_isMulTorsionFree {G : Type*} [Group G]
    [_root_.Group.FG G] [_root_.Group.IsNilpotent G] [IsMulTorsionFree G]
    {A B : Subgroup G} (φ : A ≃* B) :
    _root_.Group.IsLocallyIndicable (HNNExtension G A B φ) := by
  have _ : _root_.Group.IsPolycyclic G := _root_.Group.IsPolycyclic.of_fg_isNilpotent
  intro H hHFG hH_ne
  let E := HNNExtension G A B φ
  have _ : _root_.Group.FG H := (_root_.Group.fg_iff_subgroup_fg H).mpr hHFG
  obtain ⟨x₀, hx₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne
  have _ : Nontrivial H := ⟨⟨x₀, 1, hx₀_ne⟩⟩
  let TH := (bassSerreGTree φ).restrictSubgroup H
  by_cases hell : TH.IsEllipticSubgroup ⊤
  · obtain ⟨v, hv⟩ := TauCeti.GTree.isEllipticSubgroup_iff_forall.mp hell
    let v' : (bassSerreGTree φ).V := v
    let eG := stabilizerEquivBase φ v'
    let toStab₀ : H →* MulAction.stabilizer E v' :=
      { toFun := fun h ↦ ⟨h.1, hv h (Subgroup.mem_top h)⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have htoStab₀ : Function.Injective toStab₀ := fun a b hab ↦
      Subtype.ext (congrArg (fun z : MulAction.stabilizer E v' ↦ z.1) hab)
    let ι : H →* G := eG.symm.toMonoidHom.comp toStab₀
    have hι : Function.Injective ι := eG.symm.injective.comp htoStab₀
    have _ : _root_.Group.IsNilpotent H := isNilpotent_of_injective ι hι
    have _ : IsMulTorsionFree H := hι.isMulTorsionFree
    obtain ⟨f, hf⟩ :=
      PaperLib.Group.exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent (K := H)
    exact PaperLib.Group.isIndicable_of_fg_of_nontrivial_hom_additive_rat f hf
  · exact isIndicable_of_hyperbolic_subgroup φ H (TH.exists_isHyperbolic_of_fg hell)

/-- **Left-Orderability of Finitely Generated Torsion-Free Nilpotent HNN Extensions.** If `G` is
a finitely generated torsion-free nilpotent group and `φ : A ≃* B` is an isomorphism between
subgroups `A, B ≤ G`, then `HNNExtension G A B φ` is left-orderable. -/
theorem isLeftOrderable_of_fg_isNilpotent_isMulTorsionFree {G : Type*} [Group G]
    [_root_.Group.FG G] [_root_.Group.IsNilpotent G] [IsMulTorsionFree G]
    {A B : Subgroup G} (φ : A ≃* B) :
    _root_.Group.IsLeftOrderable (HNNExtension G A B φ) :=
  (isLocallyIndicable_of_fg_isNilpotent_isMulTorsionFree φ).isLeftOrderable

/-- **Left-Orderability of General Torsion-Free Nilpotent HNN Extensions.** If `G` is any
(not necessarily finitely generated) torsion-free nilpotent group and `φ : A ≃* B` is an
isomorphism between subgroups `A, B ≤ G`, then `HNNExtension G A B φ` is left-orderable. -/
theorem isLeftOrderable_of_isNilpotent_of_isMulTorsionFree {G : Type*} [Group G]
    [_root_.Group.IsNilpotent G] [IsMulTorsionFree G] {A B : Subgroup G} (φ : A ≃* B) :
    _root_.Group.IsLeftOrderable (HNNExtension G A B φ) := by
  refine isLeftOrderable_of_forall_fg fun A₀ G₀ hA₀ hB₀ _ hG₀_fg ↦ ?_
  have _ : _root_.Group.FG G₀ := (_root_.Group.fg_iff_subgroup_fg G₀).mpr hG₀_fg
  exact isLeftOrderable_of_fg_isNilpotent_isMulTorsionFree
    (restrictSubgroupEquiv φ A₀ G₀ hA₀ hB₀)

end NilpotentHNN

end PaperLib.HNNExtension

namespace PaperLib.Group

open _root_.Group

/-- **Local Indicability of Torsion-Free Nilpotent Groups.** Every torsion-free nilpotent group
is locally indicable. -/
theorem isLocallyIndicable_of_isNilpotent_of_isMulTorsionFree {G : Type*} [Group G]
    [IsNilpotent G] [IsMulTorsionFree G] : IsLocallyIndicable G := by
  intro H hHFG hH_ne
  have _ : _root_.Group.FG H := (_root_.Group.fg_iff_subgroup_fg H).mpr hHFG
  obtain ⟨x, hx_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne
  have _ : Nontrivial H := ⟨⟨x, 1, hx_ne⟩⟩
  obtain ⟨f, hf⟩ := exists_nontrivial_hom_multiplicative_rat_of_fg_isNilpotent (K := H)
  exact isIndicable_of_fg_of_nontrivial_hom_additive_rat f hf

/-- **Left-Orderability of Torsion-Free Nilpotent Groups.** Every torsion-free nilpotent group is
left-orderable. -/
theorem isLeftOrderable_of_isNilpotent_of_isMulTorsionFree {G : Type*} [Group G]
    [IsNilpotent G] [IsMulTorsionFree G] : IsLeftOrderable G :=
  (isLocallyIndicable_of_isNilpotent_of_isMulTorsionFree (G := G)).isLeftOrderable

end PaperLib.Group

namespace PaperLib.HeisenbergGroup

open TauCeti TauCeti.HeisenbergGroup

private lemma zpow_genX (k : ℤ) : (genX : HeisenbergGroup ℤ) ^ k = ⟨k, 0, 0⟩ := by
  rw [zpow_of_mul_xy_eq_zero (by simp)]
  ext <;> simp

private lemma zpow_genZ (k : ℤ) : (genZ : HeisenbergGroup ℤ) ^ k = ⟨0, 0, k⟩ := by
  rw [zpow_of_mul_xy_eq_zero (by simp)]
  ext <;> simp

/-- An element of `HeisenbergGroup ℤ` belongs to `Subgroup.zpowers genX` iff its `y` and `z`
coordinates vanish. -/
theorem mem_zpowers_genX_iff (a : HeisenbergGroup ℤ) :
    a ∈ Subgroup.zpowers (genX : HeisenbergGroup ℤ) ↔ a.y = 0 ∧ a.z = 0 := by
  simp only [Subgroup.mem_zpowers_iff, zpow_genX]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hy, hz⟩ ↦ ⟨a.x, by ext <;> simp [hy, hz]⟩⟩
  rw [← hk]
  exact ⟨rfl, rfl⟩

/-- An element of `HeisenbergGroup ℤ` belongs to `Subgroup.zpowers genZ` iff its `x` and `y`
coordinates vanish. -/
theorem mem_zpowers_genZ_iff (a : HeisenbergGroup ℤ) :
    a ∈ Subgroup.zpowers (genZ : HeisenbergGroup ℤ) ↔ a.x = 0 ∧ a.y = 0 := by
  simp only [Subgroup.mem_zpowers_iff, zpow_genZ]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨a.z, by ext <;> simp [hx, hy]⟩⟩
  rw [← hk]
  exact ⟨rfl, rfl⟩

/-- Explicit isomorphism `Subgroup.zpowers genX ≃* Subgroup.zpowers genZ` in `HeisenbergGroup ℤ`
sending `⟨k, 0, 0⟩ ↦ ⟨0, 0, k⟩`. -/
@[expose] def zpowersXEquivZ :
    Subgroup.zpowers (genX : HeisenbergGroup ℤ) ≃*
      Subgroup.zpowers (genZ : HeisenbergGroup ℤ) where
  toFun a := ⟨⟨0, 0, a.1.x⟩, (mem_zpowers_genZ_iff _).mpr ⟨rfl, rfl⟩⟩
  invFun b := ⟨⟨b.1.z, 0, 0⟩, (mem_zpowers_genX_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv a := Subtype.ext <| by
    obtain ⟨hy, hz⟩ := (mem_zpowers_genX_iff a.1).mp a.2
    ext <;> simp [hy, hz]
  right_inv b := Subtype.ext <| by
    obtain ⟨hx, hy⟩ := (mem_zpowers_genZ_iff b.1).mp b.2
    ext <;> simp [hx, hy]
  map_mul' a b := Subtype.ext <| by
    obtain ⟨_hay, _⟩ := (mem_zpowers_genX_iff a.1).mp a.2
    ext <;> simp

/-- Definitional unfolding of `PaperLib.HeisenbergGroup.zpowersXEquivZ`. -/
theorem zpowersXEquivZ_def :
    zpowersXEquivZ =
      { toFun := fun a ↦ ⟨⟨0, 0, a.1.x⟩, (mem_zpowers_genZ_iff _).mpr ⟨rfl, rfl⟩⟩
        invFun := fun b ↦ ⟨⟨b.1.z, 0, 0⟩, (mem_zpowers_genX_iff _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun a ↦ Subtype.ext <| by
          obtain ⟨hy, hz⟩ := (mem_zpowers_genX_iff a.1).mp a.2
          ext <;> simp [hy, hz]
        right_inv := fun b ↦ Subtype.ext <| by
          obtain ⟨hx, hy⟩ := (mem_zpowers_genZ_iff b.1).mp b.2
          ext <;> simp [hx, hy]
        map_mul' := fun a b ↦ Subtype.ext <| by
          obtain ⟨_hay, _⟩ := (mem_zpowers_genX_iff a.1).mp a.2
          ext <;> simp } := rfl

/-- `PaperLib.HeisenbergGroup.zpowersXEquivZ` sends `genX` to `genZ`. -/
@[simp, grind =] theorem zpowersXEquivZ_genX :
    zpowersXEquivZ ⟨genX, Subgroup.mem_zpowers genX⟩ = ⟨genZ, Subgroup.mem_zpowers genZ⟩ :=
  Subtype.ext <| by ext <;> simp [zpowersXEquivZ]

/-- `PaperLib.HeisenbergGroup.zpowersXEquivZ.symm` sends `genZ` to `genX`. -/
@[simp, grind =] theorem zpowersXEquivZ_symm_genZ :
    zpowersXEquivZ.symm ⟨genZ, Subgroup.mem_zpowers genZ⟩ = ⟨genX, Subgroup.mem_zpowers genX⟩ :=
  Subtype.ext <| by ext <;> simp [zpowersXEquivZ]

end PaperLib.HeisenbergGroup

namespace PaperLib.HNNExtension

open _root_.HNNExtension

section Witnesses

private lemma isNilpotent_heisenbergGroup_int :
    _root_.Group.IsNilpotent (TauCeti.HeisenbergGroup ℤ) := by
  refine ⟨2, (Subgroup.eq_top_iff' _).mpr fun a ↦
    Subgroup.mem_upperCentralSeries_succ_iff.mpr fun b ↦ ?_⟩
  rw [Subgroup.upperCentralSeries_one]
  exact TauCeti.HeisenbergGroup.zAxis_le_center
    (TauCeti.HeisenbergGroup.commutatorElement_mem_zAxis a b)

private lemma fg_heisenbergGroup_int : _root_.Group.FG (TauCeti.HeisenbergGroup ℤ) :=
  _root_.Group.fg_iff.mpr ⟨_, TauCeti.HeisenbergGroup.closure_range_genFamily_int (n := 2) le_rfl,
    Set.finite_range _⟩

private lemma isMulTorsionFree_heisenbergGroup_int :
    IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) :=
  (TauCeti.HeisenbergGroup.isBiOrderable (R := ℤ)).isLeftOrderable.isMulTorsionFree

/-- Positive witness: the HNN extension of the integer Heisenberg group identifying the
non-central generator `genX = (1, 0, 0)` with the central generator `genZ = (0, 0, 1)` is locally
indicable. -/
theorem isLocallyIndicable_heisenberg_zpowers_x_z :
    _root_.Group.IsLocallyIndicable
      (HNNExtension (TauCeti.HeisenbergGroup ℤ)
        (Subgroup.zpowers TauCeti.HeisenbergGroup.genX)
        (Subgroup.zpowers TauCeti.HeisenbergGroup.genZ)
        PaperLib.HeisenbergGroup.zpowersXEquivZ) := by
  have _ : _root_.Group.FG (TauCeti.HeisenbergGroup ℤ) := fg_heisenbergGroup_int
  have _ : _root_.Group.IsNilpotent (TauCeti.HeisenbergGroup ℤ) := isNilpotent_heisenbergGroup_int
  have _ : IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) := isMulTorsionFree_heisenbergGroup_int
  exact isLocallyIndicable_of_fg_isNilpotent_isMulTorsionFree
    PaperLib.HeisenbergGroup.zpowersXEquivZ

/-- Positive witness: the HNN extension of the integer Heisenberg group identifying `zpowers genX`
with `zpowers genZ` is left-orderable. -/
theorem isLeftOrderable_heisenberg_zpowers_x_z :
    _root_.Group.IsLeftOrderable
      (HNNExtension (TauCeti.HeisenbergGroup ℤ)
        (Subgroup.zpowers TauCeti.HeisenbergGroup.genX)
        (Subgroup.zpowers TauCeti.HeisenbergGroup.genZ)
        PaperLib.HeisenbergGroup.zpowersXEquivZ) :=
  isLocallyIndicable_heisenberg_zpowers_x_z.isLeftOrderable

/-- Negative sharpness witness: `HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl ⊥)` is over a finitely
generated nilpotent (abelian) base group with `2`-torsion and is not locally indicable. -/
theorem not_isLocallyIndicable_units_int_bot :
    ¬ _root_.Group.IsLocallyIndicable
      (HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup ℤˣ))) :=
  fun hLI ↦ not_isLeftOrderable_units_int_bot hLI.isLeftOrderable

/-- Negative sharpness witness: `HNNExtension ℤˣ ⊤ ⊤ (MulEquiv.refl ⊤)` is not left-orderable
because `-1 ∈ ℤˣ` yields a nontrivial element of order `2`. -/
theorem not_isLeftOrderable_units_int_top :
    ¬ _root_.Group.IsLeftOrderable
      (HNNExtension ℤˣ ⊤ ⊤ (MulEquiv.refl (⊤ : Subgroup ℤˣ))) := by
  intro hLO
  have htor := hLO.isMulTorsionFree
  have hne : (_root_.HNNExtension.of (-1 : ℤˣ) :
      HNNExtension ℤˣ ⊤ ⊤ (MulEquiv.refl (⊤ : Subgroup ℤˣ))) ≠ 1 := fun h ↦
    (by decide : (-1 : ℤˣ) ≠ 1)
      (_root_.HNNExtension.of_injective (φ := MulEquiv.refl (⊤ : Subgroup ℤˣ))
        (h.trans (map_one _).symm))
  have hpow : (_root_.HNNExtension.of (-1 : ℤˣ) :
      HNNExtension ℤˣ ⊤ ⊤ (MulEquiv.refl (⊤ : Subgroup ℤˣ))) ^ 2 =
      (1 : HNNExtension ℤˣ ⊤ ⊤ (MulEquiv.refl (⊤ : Subgroup ℤˣ))) ^ 2 := by
    rw [← map_pow, one_pow]
    exact (congrArg _root_.HNNExtension.of (by decide : (-1 : ℤˣ) ^ 2 = 1)).trans (map_one _)
  exact hne (@eq_of_pow_eq_pow_of_commute _ _ htor 2 (by decide) _ _ (Commute.one_right _) hpow)

end Witnesses

end PaperLib.HNNExtension
