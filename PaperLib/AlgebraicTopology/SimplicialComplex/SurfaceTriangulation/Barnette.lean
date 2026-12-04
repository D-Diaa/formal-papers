module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.CutDisk

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Shrinkability

/-!
# Barnette's Classification of Irreducible $\mathbb{RP}^2$ Triangulations

Purely combinatorial classification of combinatorially irreducible closed surface triangulations
with Euler characteristic $\chi(K) = 1$ as simplicially equivalent to $P_1$ (on $6$ vertices) or
$P_2$ (on $7$ vertices), together with uniqueness of the six-vertex triangulation of
$\mathbb{RP}^2$.

## Main declarations

- `AbstractSimplicialComplex.PinchedDisk.IsPinchedSphere.exists_wheel_in_fourCycle`: chordless
  $4$-cycle wheel lemma in the coned cut-disk sphere.
- Inside `AbstractSimplicialComplex.IsClosedSurfaceTriangulation`:
  - `exists_simplicialEquiv_P1_or_P2_of_eulerChar_eq_one`: every combinatorially irreducible closed
    surface triangulation `K` with $\chi(K) = 1$ is simplicially equivalent to $P_1$ or $P_2$.
  - `exists_simplicialEquiv_P1_of_natCard_eq_six`: every closed surface triangulation `K` with
    $\chi(K) = 1$ on $6$ vertices is simplicially equivalent to $P_1$.
- Inside `AbstractSimplicialComplex.IsProjectivePlaneTriangulation`:
  - `exists_simplicialEquiv_P1_or_P2_of_irreducible`: every combinatorially
    irreducible real projective plane triangulation is simplicially equivalent to $P_1$ or $P_2$.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Chordless $4$-cycle wheel lemma in the cut-disk sphere -/

namespace PinchedDisk
namespace IsPinchedSphere

section CutDiskWheel
open PreAbstractSimplicialComplex (cycAdj cycAdj_iff)

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {P : PinchedDisk K}

/-- Chordless $4$-cycle wheel lemma: if an interior vertex `w ∉ {P.a, P.b, P.c}` has
`i, i + 2 ∈ P.bdryN w` and `i + 1 ∉ P.bdryN w`, then there exists an interior vertex
`y ∉ {P.a, P.b, P.c}` (`y ≠ w`) with `P.bdryN y = {i, i + 1, i + 2}` and
`P.S.oneSkeleton.Adj (Sum.inl w) (Sum.inl y)`. -/
theorem exists_wheel_in_fourCycle (hP : P.IsPinchedSphere)
    (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible)
    {w : ι} (hw : w ∉ ({P.a, P.b, P.c} : Finset ι)) (i : Fin 6)
    (hi0 : i ∈ P.bdryN w) (hi1 : (⟨(i.1 + 1) % 6, by omega⟩ : Fin 6) ∉ P.bdryN w)
    (hi2 : (⟨(i.1 + 2) % 6, by omega⟩ : Fin 6) ∈ P.bdryN w) :
    ∃ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) ∧ y ≠ w ∧
      P.bdryN y = {i, ⟨(i.1 + 1) % 6, by omega⟩, ⟨(i.1 + 2) % 6, by omega⟩} ∧
      P.S.oneSkeleton.Adj (Sum.inl w) (Sum.inl y) := by
  have : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
  let i₂ : Fin 6 := ⟨(i.1 + 2) % 6, by omega⟩
  have hi2_ne_i : i₂ ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i₂] at this; omega
  have hne01 : P.v i ≠ P.v i₁ := hP.hv_inj.ne fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i₁] at this; omega
  have hadj01 : P.S.oneSkeleton.Adj (P.v i) (P.v i₁) :=
    (hP.v_adj_iff hK i i₁).mpr (cycAdj_iff.mpr (Or.inl rfl))
  have hcardS : 5 ≤ Nat.card (ι ⊕ Fin 4) := by
    have h6 := hK.six_le_natCard_of_eulerChar_le_one (by omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcab : P.S.IsCombinatorialCable (P.v i) (P.v i₁) :=
    isCombinatorialCable_iff.mpr ⟨hadj01, fun hrod ↦ by
      obtain ⟨u, hnf⟩ := inNonfacialTriangle_iff.mp
        ((hP.hS.isCombinatorialRod_iff_inNonfacialTriangle hcardS).mp hrod)
      exact hP.not_isNonfacialTriangle_S hK hchi hirr hnf⟩
  let V' := {u : ι ⊕ Fin 4 // u ≠ P.v i₁}
  let S' : AbstractSimplicialComplex V' := P.S.edgeShrink (P.v i) (P.v i₁) hne01
  have hS' : S'.IsClosedSurfaceTriangulation := hP.hS.edgeShrink_of_isCombinatorialCable hne01 hcab
  have hS'_chi : S'.eulerChar = 2 := ((edgeShrink_eulerChar_eq_iff hP.hS.isSurfaceTriangulation
    hne01 hadj01 (hP.hS.isSurfaceTriangulation.isNonCollidingShrink_of_isCombinatorialCable hcab)
    hS'.isSurfaceTriangulation).mpr fun hnf' ↦ by
      obtain ⟨u, hnf⟩ := inNonfacialTriangle_iff.mp hnf'
      exact hP.not_isNonfacialTriangle_S hK hchi hirr hnf).trans hP.hS_chi
  have hw_ne1 : (Sum.inl w : ι ⊕ Fin 4) ≠ P.v i₁ := fun h ↦
    hP.inl_not_mem_range_v hw ⟨i₁, h.symm⟩
  have hne21 : P.v i₂ ≠ P.v i₁ := hP.hv_inj.ne fun h ↦ by
    have := congrArg Fin.val h; dsimp only [i₁, i₂] at this; omega
  let q₀ : V' := ⟨P.v i, hne01⟩
  let qw : V' := ⟨Sum.inl w, hw_ne1⟩
  let q₂ : V' := ⟨P.v i₂, hne21⟩
  have hqw_ne0 : qw ≠ q₀ := fun h ↦
    hP.inl_not_mem_range_v hw ⟨i, (congrArg Subtype.val h).symm⟩
  have hq2_ne0 : q₂ ≠ q₀ := fun h ↦ hi2_ne_i (hP.hv_inj (congrArg Subtype.val h))
  have hqw_ne2 : qw ≠ q₂ := fun h ↦
    hP.inl_not_mem_range_v hw ⟨i₂, (congrArg Subtype.val h).symm⟩
  have hnf_S' : S'.IsNonfacialTriangle q₀ qw q₂ := by
    refine isNonfacialTriangle_iff_not_mem.mpr ⟨hqw_ne0.symm, hqw_ne2, hq2_ne0.symm,
      (edgeShrink_adj_left_iff hqw_ne0).mpr (Or.inl (P.mem_bdryN_iff.mp hi0).symm),
      (edgeShrink_adj_ne_iff hqw_ne0 hq2_ne0).mpr (P.mem_bdryN_iff.mp hi2),
      (edgeShrink_adj_left_iff hq2_ne0).mpr (Or.inr
        ((hP.v_adj_iff hK i₁ i₂).mpr (cycAdj_iff.mpr
          (Or.inl (by dsimp only [i₁, i₂]; omega))))),
      fun hm ↦ ?_⟩
    rcases (edgeShrink_triple_left_iff hqw_ne0 hq2_ne0).mp hm with hm0 | hm1
    · have hadj02 : P.S.oneSkeleton.Adj (P.v i) (P.v i₂) := oneSkeleton_adj.mpr
        ⟨hP.hv_inj.ne hi2_ne_i.symm, (P.S.isRelLowerSet_faces hm0).2
          (by simp [Finset.insert_subset_iff, q₂]) (Finset.insert_nonempty _ _)⟩
      have hc := (hP.v_adj_iff hK i i₂).mp hadj02
      rw [cycAdj_iff] at hc; dsimp only [i₂] at hc; omega
    · have hadjw1 : P.S.oneSkeleton.Adj (Sum.inl w) (P.v i₁) := oneSkeleton_adj.mpr
        ⟨hw_ne1, (P.S.isRelLowerSet_faces hm1).2
          (by simp [Finset.insert_subset_iff, qw]) (Finset.insert_nonempty _ _)⟩
      exact hi1 (P.mem_bdryN_iff.mpr hadjw1)
  have hdisc_S' : ¬ (cutDualGraph S' q₀ qw q₂).Connected := fun hconn ↦ by
    rcases hS'.exists_cap2_or_pinch_of_connected hnf_S' hconn with
      hle0 | ⟨S'', -, hS'', hchi'', -⟩
    · omega
    · have := hS''.eulerChar_le_two; omega
  obtain ⟨VA, VB, KA, KB, hKA, hKB, h0A, hwA, h2A, h0B, hwB, h2B, hVunion, hVinter,
    -, -, -, htri_side, -, -, -, -⟩ := hS'.exists_separating_decomp hnf_S' hdisc_S'
  let q_ap : V' := ⟨Sum.inr 3, (hP.v_ne_apex i₁).symm⟩
  have hap_ne0 : q_ap ≠ q₀ := fun h ↦ hP.v_ne_apex i (congrArg Subtype.val h).symm
  have hap_new : q_ap ≠ qw := fun h ↦ by cases congrArg Subtype.val h
  have hap_ne2 : q_ap ≠ q₂ := fun h ↦ hP.v_ne_apex i₂ (congrArg Subtype.val h).symm
  have hap_not_C : q_ap ∉ ({q₀, qw, q₂} : Finset V') := by simp [hap_ne0, hap_new, hap_ne2]
  have hex_side : ∃ (W : Set V') (KW : AbstractSimplicialComplex W),
      KW.IsClosedSurfaceTriangulation ∧ q_ap ∉ W ∧
      ∀ t : Finset V', t ∈ S' → t.card = 3 →
        (∀ x ∈ t, x ∈ W) ∨ (∀ x ∈ t, x ∉ W ∨ x ∈ ({q₀, qw, q₂} : Finset V')) := by
    rcases (hVunion ▸ Set.mem_univ q_ap : q_ap ∈ VA ∪ VB) with hapA | hapB
    · refine ⟨VB, KB, hKB, fun hapB ↦ hap_not_C (by
        have hm : q_ap ∈ ({q₀, qw, q₂} : Set V') := hVinter ▸ Set.mem_inter hapA hapB
        simpa using hm), fun t ht htc ↦ (htri_side t ht htc).symm.imp id fun hA x hxt ↦ ?_⟩
      by_cases hxB : x ∈ VB
      · exact Or.inr (by
          have hm : x ∈ ({q₀, qw, q₂} : Set V') := hVinter ▸ Set.mem_inter (hA x hxt) hxB
          simpa using hm)
      · exact Or.inl hxB
    · refine ⟨VA, KA, hKA, fun hapA ↦ hap_not_C (by
        have hm : q_ap ∈ ({q₀, qw, q₂} : Set V') := hVinter ▸ Set.mem_inter hapA hapB
        simpa using hm), fun t ht htc ↦ (htri_side t ht htc).imp id fun hB x hxt ↦ ?_⟩
      by_cases hxA : x ∈ VA
      · exact Or.inr (by
          have hm : x ∈ ({q₀, qw, q₂} : Set V') := hVinter ▸ Set.mem_inter hxA (hB x hxt)
          simpa using hm)
      · exact Or.inl hxA
  obtain ⟨W, KW, hKW, hap_notW, hW_sep⟩ := hex_side
  have hedge_sep : ∀ x y : V', S'.oneSkeleton.Adj x y →
      x ∈ W → x ∉ ({q₀, qw, q₂} : Finset V') → y ∈ W := fun x y hxy hxW hxnot ↦ by
    obtain ⟨t, ht, hsub, htc⟩ :=
      hS'.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hxy).2
    exact (hW_sep t ht htc).elim (fun hW ↦ hW y (hsub (by simp))) fun hnotW ↦
      ((hnotW x (hsub (by simp))).elim (fun h ↦ h hxW) hxnot).elim
  have hv_notW : ∀ r : Fin 6, r ∉ ({i, i₁, i₂} : Finset (Fin 6)) →
      ∀ hr : P.v r ≠ P.v i₁, (⟨P.v r, hr⟩ : V') ∉ W := fun r hrnot hr hW ↦ by
    have hqr_ne0 : (⟨P.v r, hr⟩ : V') ≠ q₀ := fun h ↦
      hrnot (by simp [hP.hv_inj (congrArg Subtype.val h)])
    have hqr_new : (⟨P.v r, hr⟩ : V') ≠ qw := fun h ↦
      hP.inl_not_mem_range_v hw ⟨r, congrArg Subtype.val h⟩
    have hqr_ne2 : (⟨P.v r, hr⟩ : V') ≠ q₂ := fun h ↦
      hrnot (by simp [hP.hv_inj (congrArg Subtype.val h)])
    have hadj_ap : S'.oneSkeleton.Adj ⟨P.v r, hr⟩ q_ap :=
      (edgeShrink_adj_ne_iff hqr_ne0 hap_ne0).mpr ((hP.apex_adj_iff _).mpr ⟨r, rfl⟩).symm
    exact hap_notW (hedge_sep _ _ hadj_ap hW (by simp [hqr_ne0, hqr_new, hqr_ne2]))
  have hex_int : ∃ qy ∈ W, qy ∉ ({q₀, qw, q₂} : Finset V') := by
    by_contra hall; push Not at hall
    have hle :=
      Set.ncard_le_ncard (s := W) (t := ↑({q₀, qw, q₂} : Finset V')) hall (Set.toFinite _)
    have hW_ge4 := hKW.four_le_natCard
    have hc3 : ({q₀, qw, q₂} : Finset V').card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hqw_ne0.symm, hq2_ne0.symm]),
        Finset.card_pair hqw_ne2]
    rw [Set.ncard_coe_finset, hc3, ← Nat.card_coe_set_eq W] at hle; omega
  obtain ⟨qy, hqyW, hqy_not⟩ := hex_int
  obtain ⟨y, hy_not_abc, hqy_eq⟩ : ∃ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) ∧
      qy.1 = Sum.inl y := by
    rcases hP.eq_apex_or_mem_range_v_or_inl qy.1 with hq_ap | ⟨r, hr_eq⟩ | ⟨y, hy, hq_inl⟩
    · exact (hap_notW ((Subtype.ext hq_ap : qy = q_ap) ▸ hqyW)).elim
    · have hqr_eq : (⟨P.v r, hr_eq ▸ qy.2⟩ : V') = qy := Subtype.ext hr_eq
      have hr_in : r ∈ ({i, i₁, i₂} : Finset (Fin 6)) := by_contra fun hrnot ↦
        hv_notW r hrnot (hr_eq ▸ qy.2) (hqr_eq.symm ▸ hqyW)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      rcases hr_in with rfl | rfl | rfl
      · exact (hqy_not ((Subtype.ext hr_eq.symm : qy = q₀) ▸ Finset.mem_insert_self _ _)).elim
      · exact (qy.2 hr_eq.symm).elim
      · exact (hqy_not ((Subtype.ext hr_eq.symm : qy = q₂) ▸ by simp)).elim
    · exact ⟨y, hy, hq_inl⟩
  have hy_ne_w : y ≠ w := fun h ↦ hqy_not
    ((Subtype.ext (hqy_eq.trans (congrArg Sum.inl h)) : qy = qw) ▸ by simp)
  have hBy_sub : ∀ {z : ι}, z ∉ ({P.a, P.b, P.c} : Finset ι) →
      ∀ hz1 : (Sum.inl z : ι ⊕ Fin 4) ≠ P.v i₁,
      (⟨Sum.inl z, hz1⟩ : V') ∈ W → z ≠ w →
      P.bdryN z ⊆ {i, i₁, i₂} := fun {z} hz_not hz1 hzW hzw r hr ↦ by
    by_contra hrnot
    have hr1 : P.v r ≠ P.v i₁ := hP.hv_inj.ne fun h ↦ hrnot (by simp [h, i₁])
    have hqz_ne0 : (⟨Sum.inl z, hz1⟩ : V') ≠ q₀ := fun h ↦
      hP.inl_not_mem_range_v hz_not ⟨i, (congrArg Subtype.val h).symm⟩
    have hqz_new : (⟨Sum.inl z, hz1⟩ : V') ≠ qw := fun h ↦
      hzw (Sum.inl_injective (congrArg Subtype.val h))
    have hqz_ne2 : (⟨Sum.inl z, hz1⟩ : V') ≠ q₂ := fun h ↦
      hP.inl_not_mem_range_v hz_not ⟨i₂, (congrArg Subtype.val h).symm⟩
    have hqr_ne0 : (⟨P.v r, hr1⟩ : V') ≠ q₀ := fun h ↦
      hrnot (by simp [hP.hv_inj (congrArg Subtype.val h)])
    have hadj' : S'.oneSkeleton.Adj ⟨Sum.inl z, hz1⟩ ⟨P.v r, hr1⟩ :=
      (edgeShrink_adj_ne_iff hqz_ne0 hqr_ne0).mpr (P.mem_bdryN_iff.mp hr)
    exact hv_notW r hrnot hr1 (hedge_sep _ _ hadj' hzW (by simp [hqz_ne0, hqz_new, hqz_ne2]))
  have hy1 : (Sum.inl y : ι ⊕ Fin 4) ≠ P.v i₁ := hqy_eq ▸ qy.2
  have hqy_mk : (⟨Sum.inl y, hy1⟩ : V') = qy := Subtype.ext hqy_eq.symm
  have hBy : P.bdryN y ⊆ {i, i₁, i₂} := hBy_sub hy_not_abc hy1 (hqy_mk.symm ▸ hqyW) hy_ne_w
  have hnb_sub : {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl y) u} ⊆
      ({Sum.inl w, P.v i, P.v i₁, P.v i₂} : Set (ι ⊕ Fin 4)) := fun u hadj ↦ by
    rcases hP.eq_apex_or_mem_range_v_or_inl u with rfl | ⟨r, rfl⟩ | ⟨z, hz_not, rfl⟩
    · exact (hP.inl_not_mem_range_v hy_not_abc ((hP.apex_adj_iff _).mp hadj.symm)).elim
    · have hm := hBy (P.mem_bdryN_iff.mpr hadj)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
    · by_cases hzw : z = w
      · simp [hzw]
      · exfalso
        have hz1 : (Sum.inl z : ι ⊕ Fin 4) ≠ P.v i₁ := fun h ↦
          hP.inl_not_mem_range_v hz_not ⟨i₁, h.symm⟩
        have hadj' : S'.oneSkeleton.Adj qy ⟨Sum.inl z, hz1⟩ := hqy_mk ▸
          (edgeShrink_adj_ne_iff
            (fun h ↦ hP.inl_not_mem_range_v hy_not_abc ⟨i, (congrArg Subtype.val h).symm⟩)
            (fun h ↦
              hP.inl_not_mem_range_v hz_not ⟨i, (congrArg Subtype.val h).symm⟩)).mpr hadj
        have hBz := hBy_sub hz_not hz1 (hedge_sep _ _ hadj' hqyW hqy_not) hzw
        obtain ⟨r, hry, hrz⟩ := hP.antipodal_bridge hK hchi hirr hy_not_abc hz_not hadj
        have hm_r := hBy hry; have hm_r3 := hBz hrz
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i₁, i₂] at hm_r hm_r3
        omega
  have h4card : ({Sum.inl w, P.v i, P.v i₁, P.v i₂} : Set (ι ⊕ Fin 4)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not
        exact ⟨fun h ↦ hP.inl_not_mem_range_v hw ⟨i, h.symm⟩, hw_ne1,
          fun h ↦ hP.inl_not_mem_range_v hw ⟨i₂, h.symm⟩⟩) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hP.hv_inj.eq_iff,
          Fin.ext_iff, i₁, i₂]; omega) (Set.toFinite _),
      Set.ncard_pair hne21.symm]
  have hnb_eq := Set.eq_of_subset_of_ncard_le hnb_sub
    (by rw [h4card]; exact hP.deg_S_inl_ge_four hK hchi hirr hy_not_abc) (Set.toFinite _)
  have hwy : P.S.oneSkeleton.Adj (Sum.inl w) (Sum.inl y) :=
    (show Sum.inl w ∈ {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl y) u} by
      rw [hnb_eq]; simp).symm
  have hBy_eq : P.bdryN y = {i, i₁, i₂} := Finset.Subset.antisymm hBy fun r hr ↦ by
    rw [P.mem_bdryN_iff]
    change P.v r ∈ {u : ι ⊕ Fin 4 | P.S.oneSkeleton.Adj (Sum.inl y) u}
    rw [hnb_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp
  exact ⟨y, hy_not_abc, hy_ne_w, hBy_eq, hwy⟩

end CutDiskWheel
end IsPinchedSphere
end PinchedDisk

/-! ### 2. Alternating-triple and contiguous-arc classification (Steps 3–4) -/

section BarnetteRP2
open PreAbstractSimplicialComplex
  (cycNext cycPrev cycNext_val cycPrev_val cycAdj cycAdj_iff cycAdj_iff_eq_next_or_prev)

private lemma card_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma adj_of_mem_triple {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {a b c : ι} (hab : a ≠ b) (h : ({a, b, c} : Finset ι) ∈ K) : K.oneSkeleton.Adj a b :=
  oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces h).2
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty a {b})⟩

private lemma fin6_alt_card (k : Fin 6) :
    ({k, ⟨(k.1 + 2) % 6, by omega⟩, ⟨(k.1 + 4) % 6, by omega⟩} : Finset (Fin 6)).card = 3 := by
  revert k; decide

private lemma fin6_alt_cases (k : Fin 6) :
    ({k, ⟨(k.1 + 2) % 6, by omega⟩, ⟨(k.1 + 4) % 6, by omega⟩} : Finset (Fin 6)) = {0, 2, 4} ∨
    ({k, ⟨(k.1 + 2) % 6, by omega⟩, ⟨(k.1 + 4) % 6, by omega⟩} : Finset (Fin 6)) = {1, 3, 5} := by
  revert k; decide

private lemma fin6_shift_even (t : Fin 6) :
    (({0, 2, 4} : Finset (Fin 6)).image fun k : Fin 6 ↦
      (⟨(t.1 + k.1) % 6, by omega⟩ : Fin 6)) = {0, 2, 4} ∨
    (({0, 2, 4} : Finset (Fin 6)).image fun k : Fin 6 ↦
      (⟨(t.1 + k.1) % 6, by omega⟩ : Fin 6)) = {1, 3, 5} := by
  revert t; decide

private lemma fin6_shift_odd (t : Fin 6) :
    (({1, 3, 5} : Finset (Fin 6)).image fun k : Fin 6 ↦
      (⟨(t.1 + k.1) % 6, by omega⟩ : Fin 6)) = {0, 2, 4} ∨
    (({1, 3, 5} : Finset (Fin 6)).image fun k : Fin 6 ↦
      (⟨(t.1 + k.1) % 6, by omega⟩ : Fin 6)) = {1, 3, 5} := by
  revert t; decide

private lemma fin6_shift_012_zero (k : Fin 6) :
    (⟨(0 + k.1) % 6, by omega⟩ : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) ↔
      k ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  revert k; decide

private lemma fin6_shift_501_five (k : Fin 6) :
    (⟨(5 + k.1) % 6, by omega⟩ : Fin 6) ∈ ({5, 0, 1} : Finset (Fin 6)) ↔
      k ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  revert k; decide

private lemma fin6_shift_135_one (k : Fin 6) :
    (⟨(1 + k.1) % 6, by omega⟩ : Fin 6) ∈ ({1, 3, 5} : Finset (Fin 6)) ↔
      k ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  revert k; decide

private lemma vec6_inj {ι : Type*} {v0 v1 v2 v3 v4 v5 : ι}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5) :
    Function.Injective ![v0, v1, v2, v3, v4, v5] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    dsimp only [Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢ <;> tauto

private lemma vec7_inj {ι : Type*} {v0 v1 v2 v3 v4 v5 v6 : ι}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h06 : v0 ≠ v6) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h56 : v5 ≠ v6) :
    Function.Injective ![v0, v1, v2, v3, v4, v5, v6] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    dsimp only [Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢ <;> tauto

private lemma mem_perm12 {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {x y z : ι} (h : ({x, z, y} : Finset ι) ∈ K) : ({x, y, z} : Finset ι) ∈ K :=
  (show ({x, z, y} : Finset ι) = {x, y, z} by ext; simp; tauto) ▸ h

private lemma mem_perm01 {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {x y z : ι} (h : ({y, x, z} : Finset ι) ∈ K) : ({x, y, z} : Finset ι) ∈ K :=
  (show ({y, x, z} : Finset ι) = {x, y, z} by ext; simp; tauto) ▸ h

private lemma mem_perm_rot {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {x y z : ι} (h : ({z, x, y} : Finset ι) ∈ K) : ({x, y, z} : Finset ι) ∈ K :=
  (show ({z, x, y} : Finset ι) = {x, y, z} by ext; simp; tauto) ▸ h

private lemma mem_perm_rot2 {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {x y z : ι} (h : ({y, z, x} : Finset ι) ∈ K) : ({x, y, z} : Finset ι) ∈ K :=
  (show ({y, z, x} : Finset ι) = {x, y, z} by ext; simp; tauto) ▸ h

namespace PinchedDisk

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}

private lemma IsPinchedSphere.not_eq_z {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (hK : K.IsClosedSurfaceTriangulation) {y : ι} (hy : y ∉ ({P.a, P.b, P.c} : Finset ι)) :
    y ≠ P.z 0 ∧ y ≠ P.z 1 ∧ y ≠ P.z 2 := by
  have hz := (hP.z_zero_one_two hK).2.2.2.2.2.2
  rw [← hz] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; tauto

/-- Step 3 of Barnette's $\mathbb{RP}^2$ proof: if an interior vertex `w ∉ {a, b, c}` has
`P.bdryN w = {0, 2, 4}`, then `K` is simplicially equivalent to $P_2$. -/
private lemma IsPinchedSphere.equiv_P2_of_bdryN_even {P : PinchedDisk K} (hP : P.IsPinchedSphere)
    (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible) {w : ι} (hw : w ∉ ({P.a, P.b, P.c} : Finset ι))
    (hwB : P.bdryN w = {0, 2, 4}) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP2.toPreAbstractSimplicialComplex) := by
  obtain ⟨x₁, hx₁, hx₁w, hx₁B, hwx₁⟩ := hP.exists_wheel_in_fourCycle hK hchi hirr hw 0
    (by simp [hwB]) (by simp [hwB]) (by simp [hwB])
  obtain ⟨x₃, hx₃, hx₃w, hx₃B, hwx₃⟩ := hP.exists_wheel_in_fourCycle hK hchi hirr hw 2
    (by simp [hwB]) (by simp [hwB]) (by simp [hwB])
  obtain ⟨x₅, hx₅, hx₅w, hx₅B, hwx₅⟩ := hP.exists_wheel_in_fourCycle hK hchi hirr hw 4
    (by simp [hwB]) (by simp [hwB]) (by simp [hwB])
  have hx₁B' : P.bdryN x₁ = {0, 1, 2} := hx₁B
  have hx₃B' : P.bdryN x₃ = {2, 3, 4} := hx₃B
  have hx₅B' : P.bdryN x₅ = {4, 5, 0} := hx₅B
  obtain ⟨hz01, hz02, hz12, hz3, hz4, hz5, _⟩ := hP.z_zero_one_two hK
  have hx13 : x₁ ≠ x₃ := fun h ↦ by
    have : (1 : Fin 6) ∈ P.bdryN x₃ := h ▸ by simp [hx₁B']
    simp [hx₃B'] at this
  have hx15 : x₁ ≠ x₅ := fun h ↦ by
    have : (1 : Fin 6) ∈ P.bdryN x₅ := h ▸ by simp [hx₁B']
    simp [hx₅B'] at this
  have hx35 : x₃ ≠ x₅ := fun h ↦ by
    have : (3 : Fin 6) ∈ P.bdryN x₅ := h ▸ by simp [hx₃B']
    simp [hx₅B'] at this
  obtain ⟨hw0, hw1, hw2⟩ := hP.not_eq_z hK hw
  obtain ⟨h10, h11, h12⟩ := hP.not_eq_z hK hx₁
  obtain ⟨h30, h31, h32⟩ := hP.not_eq_z hK hx₃
  obtain ⟨h50, h51, h52⟩ := hP.not_eq_z hK hx₅
  have hg := vec7_inj hz01.symm hz12 h11.symm hw1.symm h31.symm h51.symm
    hz02 h10.symm hw0.symm h30.symm h50.symm h12.symm hw2.symm h32.symm h52.symm
    hx₁w hx13 hx15 hx₃w.symm hx₅w.symm hx35
  exact hK.nonempty_equiv_projectivePlaneP2_of_injective
    ![P.z 1, P.z 0, P.z 2, x₁, w, x₃, x₅] hg
    (hP.facial_bdry2_int hK hchi hirr 1 0 (cycAdj_iff.mpr (Or.inr rfl))
      (by simp [hx₁B']) (by simp [hx₁B']))
    (hz4 ▸ hz3 ▸ hP.facial_bdry2_int hK hchi hirr 4 3 (cycAdj_iff.mpr (Or.inr rfl))
      (by simp [hx₃B']) (by simp [hx₃B']))
    (hP.facial_bdry2_int hK hchi hirr 1 2 (cycAdj_iff.mpr (Or.inl rfl))
      (by simp [hx₁B']) (by simp [hx₁B']))
    (hz4 ▸ hz5 ▸ hP.facial_bdry2_int hK hchi hirr 4 5 (cycAdj_iff.mpr (Or.inl rfl))
      (by simp [hx₅B']) (by simp [hx₅B']))
    (hz4 ▸ hP.facial_bdry_int2 hK hchi hirr 4 (by simp [hwB]) (by simp [hx₃B']) hwx₃)
    (hz4 ▸ hP.facial_bdry_int2 hK hchi hirr 4 (by simp [hwB]) (by simp [hx₅B']) hwx₅)
    (hz3 ▸ hP.facial_bdry2_int hK hchi hirr 3 2 (cycAdj_iff.mpr (Or.inr rfl))
      (by simp [hx₃B']) (by simp [hx₃B']))
    (hz5 ▸ hP.facial_bdry2_int hK hchi hirr 0 5 (cycAdj_iff.mpr (Or.inr rfl))
      (by simp [hx₅B']) (by simp [hx₅B']))
    (hP.facial_bdry_int2 hK hchi hirr 0 (by simp [hx₁B']) (by simp [hwB]) hwx₁.symm)
    (hP.facial_bdry_int2 hK hchi hirr 0 (by simp [hwB]) (by simp [hx₅B']) hwx₅)
    (hP.facial_bdry_int2 hK hchi hirr 2 (by simp [hx₁B']) (by simp [hwB]) hwx₁.symm)
    (hP.facial_bdry_int2 hK hchi hirr 2 (by simp [hwB]) (by simp [hx₃B']) hwx₃)

private lemma IsPinchedSphere.no_gap_of_no_alt {Q : PinchedDisk K} (hQ : Q.IsPinchedSphere)
    (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible)
    (hQ_no : ∀ y : ι, y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
      Q.bdryN y ≠ {0, 2, 4} ∧ Q.bdryN y ≠ {1, 3, 5})
    {x : ι} (hx : x ∉ ({Q.a, Q.b, Q.c} : Finset ι)) (i : Fin 6)
    (hi0 : i ∈ Q.bdryN x) (hi2 : (⟨(i.1 + 2) % 6, by omega⟩ : Fin 6) ∈ Q.bdryN x) :
    (⟨(i.1 + 1) % 6, by omega⟩ : Fin 6) ∈ Q.bdryN x := by
  by_contra hi1
  obtain ⟨y, hy, -, hyB, hxy⟩ := hQ.exists_wheel_in_fourCycle hK hchi hirr hx i hi0 hi1 hi2
  obtain ⟨r, hrx, hry⟩ := hQ.antipodal_bridge hK hchi hirr hx hy hxy
  obtain ⟨hno_ant, _, hle3⟩ := hQ.bdryN_bounds hK hchi hirr hx
  rw [hyB] at hry
  have hr4 : r = ⟨(i.1 + 4) % 6, by omega⟩ := by
    have hcases : r = ⟨(i.1 + 3) % 6, by omega⟩ ∨ r = ⟨(i.1 + 4) % 6, by omega⟩ ∨
        r = ⟨(i.1 + 5) % 6, by omega⟩ := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hry ⊢; omega
    rcases hcases with rfl | hr4 | rfl
    · exact (hno_ant i hi0 hrx).elim
    · exact hr4
    · have hidx : (⟨(((i.1 + 2) % 6) + 3) % 6, by omega⟩ : Fin 6) = ⟨(i.1 + 5) % 6, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact (hno_ant ⟨(i.1 + 2) % 6, by omega⟩ hi2 (hidx.symm ▸ hrx)).elim
  have hsub3 : ({i, ⟨(i.1 + 2) % 6, by omega⟩, ⟨(i.1 + 4) % 6, by omega⟩} : Finset (Fin 6)) ⊆
      Q.bdryN x := by simp [Finset.insert_subset_iff, hi0, hi2, hr4 ▸ hrx]
  have heq := (Finset.eq_of_subset_of_card_le hsub3 (hle3.trans (by rw [fin6_alt_card i]))).symm
  exact (fin6_alt_cases i).elim (fun h ↦ (hQ_no x hx).1 (heq.trans h))
    fun h ↦ (hQ_no x hx).2 (heq.trans h)

private lemma shift_no_alt (P : PinchedDisk K)
    (hno_alt : ∀ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) →
      P.bdryN y ≠ {0, 2, 4} ∧ P.bdryN y ≠ {1, 3, 5})
    (s : Fin 6) {y : ι} (hy : y ∉ ({(P.shift s).a, (P.shift s).b, (P.shift s).c} : Finset ι)) :
    (P.shift s).bdryN y ≠ {0, 2, 4} ∧ (P.shift s).bdryN y ≠ {1, 3, 5} := by
  have hy' : y ∉ ({P.a, P.b, P.c} : Finset ι) := hy
  have hconv : ∀ (S0 : Finset (Fin 6)), (P.shift s).bdryN y = S0 →
      P.bdryN y = S0.image fun k : Fin 6 ↦ (⟨(s.1 + k.1) % 6, by omega⟩ : Fin 6) :=
    fun S0 hS0 ↦ by
      ext r; simp only [Finset.mem_image]
      refine ⟨fun hr ↦ ⟨⟨(r.1 + 6 - s.1) % 6, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩,
        fun ⟨k, hk, hkr⟩ ↦ by subst hkr; exact (P.mem_bdryN_shift_iff s).mp (hS0 ▸ hk)⟩
      rw [← hS0, P.mem_bdryN_shift_iff]
      have hidx : (⟨(s.1 + (r.1 + 6 - s.1) % 6) % 6, by omega⟩ : Fin 6) = r :=
        Fin.ext (by dsimp only; omega)
      exact hidx.symm ▸ hr
  exact ⟨fun h0 ↦ (fin6_shift_even s).elim (fun h ↦ (hno_alt y hy').1 ((hconv _ h0).trans h))
      (fun h ↦ (hno_alt y hy').2 ((hconv _ h0).trans h)),
    fun h1 ↦ (fin6_shift_odd s).elim (fun h ↦ (hno_alt y hy').1 ((hconv _ h1).trans h))
      (fun h ↦ (hno_alt y hy').2 ((hconv _ h1).trans h))⟩

private lemma IsPinchedSphere.exists_unique_bdry_edge_apex {Q : PinchedDisk K}
    (hQ : Q.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible) (i : Fin 6) :
    ∃ x : ι, x ∉ ({Q.a, Q.b, Q.c} : Finset ι) ∧
      ({i, ⟨(i.1 + 1) % 6, by omega⟩} : Finset (Fin 6)) ⊆ Q.bdryN x ∧
      ∀ y : ι, y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
        ({i, ⟨(i.1 + 1) % 6, by omega⟩} : Finset (Fin 6)) ⊆ Q.bdryN y → y = x := by
  let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
  have hadj01 : Q.S.oneSkeleton.Adj (Q.v i) (Q.v i₁) :=
    (hQ.v_adj_iff hK i i₁).mpr (cycAdj_iff.mpr (Or.inl rfl))
  obtain ⟨u₁, u₂, hu12, hu1a, hu1b, hu2a, hu2b, hm1, hm2, hall_e⟩ :=
    hQ.hS.exists_two_triangles_of_edge hadj01
  obtain ⟨u, hua, hub, hu_ap, hmu⟩ : ∃ u, u ≠ Q.v i ∧ u ≠ Q.v i₁ ∧ u ≠ Sum.inr 3 ∧
      ({Q.v i, Q.v i₁, u} : Finset (ι ⊕ Fin 4)) ∈ Q.S :=
    if h1 : u₁ = Sum.inr 3 then ⟨u₂, hu2a, hu2b, fun h2 ↦ hu12 (h1.trans h2.symm), hm2⟩
    else ⟨u₁, hu1a, hu1b, h1, hm1⟩
  have hu_nv : u ∉ Set.range Q.v := fun ⟨r, hr⟩ ↦ by
    subst hr
    have hc0 := (hQ.v_adj_iff hK i r).mp (adj_of_mem_triple hua.symm (mem_perm12 hmu))
    have hc1 := (hQ.v_adj_iff hK i₁ r).mp (adj_of_mem_triple hub.symm (mem_perm_rot hmu))
    rw [cycAdj_iff] at hc0 hc1; dsimp only [i₁] at hc1; omega
  obtain ⟨x, hx_not, rfl⟩ : ∃ x : ι, x ∉ ({Q.a, Q.b, Q.c} : Finset ι) ∧ u = Sum.inl x := by
    rcases u with x | k
    · exact ⟨x, fun hx ↦ hu_nv ((hQ.mem_range_v_iff _).mpr (by simpa using hx)), rfl⟩
    · fin_cases k
      · exact (hu_nv ((hQ.mem_range_v_iff _).mpr (by simp))).elim
      · exact (hu_nv ((hQ.mem_range_v_iff _).mpr (by simp))).elim
      · exact (hu_nv ((hQ.mem_range_v_iff _).mpr (by simp))).elim
      · exact (hu_ap rfl).elim
  have hx_sub : ({i, i₁} : Finset (Fin 6)) ⊆ Q.bdryN x := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Q.mem_bdryN_iff, Q.mem_bdryN_iff]
    exact ⟨adj_of_mem_triple hua (mem_perm_rot2 hmu),
      adj_of_mem_triple hub (mem_perm12 (mem_perm_rot2 hmu))⟩
  refine ⟨x, hx_not, hx_sub, fun y hy hy_sub ↦ ?_⟩
  have hy0 := Q.mem_bdryN_iff.mp (hy_sub (Finset.mem_insert_self i {i₁}))
  have hy1 := Q.mem_bdryN_iff.mp
    (hy_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)))
  have hmy : ({Q.v i, Q.v i₁, Sum.inl y} : Finset (ι ⊕ Fin 4)) ∈ Q.S := by_contra fun hnot ↦
    hQ.not_isNonfacialTriangle_S hK hchi hirr (isNonfacialTriangle_iff_not_mem.mpr
      ⟨hadj01.ne, hy1.symm.ne, hy0.symm.ne, hadj01, hy1.symm, hy0.symm, hnot⟩)
  have hm_ap : ({Q.v i, Q.v i₁, (Sum.inr 3 : ι ⊕ Fin 4)} : Finset (ι ⊕ Fin 4)) ∈ Q.S := by
    have hn : cycNext (by decide) i = i₁ := Fin.ext (cycNext_val (by decide) i)
    exact mem_perm_rot (hn ▸ hQ.apex_tri_mem i)
  have hx_ne_ap : ({Q.v i, Q.v i₁, Sum.inl x} : Finset (ι ⊕ Fin 4)) ≠
      {Q.v i, Q.v i₁, (Sum.inr 3 : ι ⊕ Fin 4)} := fun h ↦ by
    have hm : (Sum.inr 3 : ι ⊕ Fin 4) ∈ ({Q.v i, Q.v i₁, Sum.inl x} : Finset (ι ⊕ Fin 4)) := by
      rw [h]; simp
    simp [(hQ.v_ne_apex i).symm, (hQ.v_ne_apex i₁).symm] at hm
  have hy_ne_ap : ({Q.v i, Q.v i₁, Sum.inl y} : Finset (ι ⊕ Fin 4)) ≠
      {Q.v i, Q.v i₁, (Sum.inr 3 : ι ⊕ Fin 4)} := fun h ↦ by
    have hm : (Sum.inr 3 : ι ⊕ Fin 4) ∈ ({Q.v i, Q.v i₁, Sum.inl y} : Finset (ι ⊕ Fin 4)) := by
      rw [h]; simp
    simp [(hQ.v_ne_apex i).symm, (hQ.v_ne_apex i₁).symm] at hm
  have heq_xy : ({Q.v i, Q.v i₁, Sum.inl y} : Finset (ι ⊕ Fin 4)) =
      {Q.v i, Q.v i₁, Sum.inl x} := by
    rcases hall_e _ hmu (card_triple hadj01.ne hua.symm hub.symm)
      (by simp [Finset.insert_subset_iff]) with h1 | h1 <;>
      rcases hall_e _ hmy (card_triple hadj01.ne hy0.symm.ne hy1.symm.ne)
        (by simp [Finset.insert_subset_iff]) with h2 | h2 <;>
      rcases hall_e _ hm_ap (card_triple hadj01.ne (hQ.v_ne_apex i) (hQ.v_ne_apex i₁))
        (by simp [Finset.insert_subset_iff]) with h3 | h3 <;> first
      | exact (hx_ne_ap (h1.trans h3.symm)).elim
      | exact (hy_ne_ap (h2.trans h3.symm)).elim
      | exact h2.trans h1.symm
  have hm_yx : (Sum.inl y : ι ⊕ Fin 4) ∈ ({Q.v i, Q.v i₁, Sum.inl x} : Finset (ι ⊕ Fin 4)) := by
    rw [← heq_xy]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_yx
  rcases hm_yx with h | h | h
  · exact (hQ.inl_not_mem_range_v hy ⟨i, h.symm⟩).elim
  · exact (hQ.inl_not_mem_range_v hy ⟨i₁, h.symm⟩).elim
  · exact Sum.inl_injective h

private lemma IsPinchedSphere.exists_bdry_apices {Q : PinchedDisk K} (hQ : Q.IsPinchedSphere)
    (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible)
    (hQ_no : ∀ y : ι, y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
      Q.bdryN y ≠ {0, 2, 4} ∧ Q.bdryN y ≠ {1, 3, 5}) :
    ∃ bApex : Fin 6 → ι,
      (∀ i : Fin 6, bApex i ∉ ({Q.a, Q.b, Q.c} : Finset ι) ∧
        ({i, ⟨(i.1 + 1) % 6, by omega⟩} : Finset (Fin 6)) ⊆ Q.bdryN (bApex i)) ∧
      (∀ (i : Fin 6) (y : ι), y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
        ({i, ⟨(i.1 + 1) % 6, by omega⟩} : Finset (Fin 6)) ⊆ Q.bdryN y → y = bApex i) ∧
      (∀ (i : Fin 6) (y : ι), y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
        (⟨(i.1 + 1) % 6, by omega⟩ : Fin 6) ∈ Q.bdryN y →
        y = bApex i ∨ y = bApex ⟨(i.1 + 1) % 6, by omega⟩) ∧
      (∀ i : Fin 6, bApex i ≠ bApex ⟨(i.1 + 1) % 6, by omega⟩ →
        Q.S.oneSkeleton.Adj (Sum.inl (bApex i)) (Sum.inl (bApex ⟨(i.1 + 1) % 6, by omega⟩))) := by
  let bApex : Fin 6 → ι := fun i ↦ (hQ.exists_unique_bdry_edge_apex hK hchi hirr i).choose
  have hb_spec : ∀ i : Fin 6, bApex i ∉ ({Q.a, Q.b, Q.c} : Finset ι) ∧
      ({i, ⟨(i.1 + 1) % 6, by omega⟩} : Finset (Fin 6)) ⊆ Q.bdryN (bApex i) ∧
      ∀ y : ι, y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
        ({i, ⟨(i.1 + 1) % 6, by omega⟩} : Finset (Fin 6)) ⊆ Q.bdryN y → y = bApex i :=
    fun i ↦ (hQ.exists_unique_bdry_edge_apex hK hchi hirr i).choose_spec
  have hmem_two : ∀ (i : Fin 6) (y : ι), y ∉ ({Q.a, Q.b, Q.c} : Finset ι) →
      (⟨(i.1 + 1) % 6, by omega⟩ : Fin 6) ∈ Q.bdryN y →
      y = bApex i ∨ y = bApex ⟨(i.1 + 1) % 6, by omega⟩ := fun i y hy hi1 ↦ by
    let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
    let i₂ : Fin 6 := ⟨(i.1 + 2) % 6, by omega⟩
    obtain ⟨hno_ant, hge2, -⟩ := hQ.bdryN_bounds hK hchi hirr hy
    obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hi1]; omega : 0 < ((Q.bdryN y).erase i₁).card)
    have hrB := Finset.mem_of_mem_erase hr_mem
    have hr_ne : r ≠ i₁ := Finset.ne_of_mem_erase hr_mem
    have hcases : r = i ∨ r = i₂ ∨ r = ⟨(i.1 + 3) % 6, by omega⟩ ∨
        r = ⟨(i.1 + 4) % 6, by omega⟩ ∨ r = ⟨(i.1 + 5) % 6, by omega⟩ := by
      have := Fin.val_ne_of_ne hr_ne; simp only [Fin.ext_iff, i₁, i₂] at this ⊢; omega
    have hi2_eq : (⟨(i₁.1 + 1) % 6, by omega⟩ : Fin 6) = i₂ :=
      Fin.ext (by dsimp only [i₁, i₂]; omega)
    rcases hcases with hri | hr2 | hr3 | hr4 | hr5
    · exact Or.inl ((hb_spec i).2.2 y hy
        (Finset.insert_subset_iff.mpr ⟨hri ▸ hrB, Finset.singleton_subset_iff.mpr hi1⟩))
    · exact Or.inr ((hb_spec i₁).2.2 y hy (hi2_eq ▸ Finset.insert_subset_iff.mpr
        ⟨hi1, Finset.singleton_subset_iff.mpr (hr2 ▸ hrB)⟩))
    · have hm : i₂ ∈ Q.bdryN y := by
        have := hQ.no_gap_of_no_alt hK hchi hirr hQ_no hy i₁ hi1
          (by convert hr3 ▸ hrB using 1; exact Fin.ext (by dsimp only [i₁]; omega))
        convert this using 1; exact Fin.ext (by dsimp only [i₁, i₂]; omega)
      exact Or.inr ((hb_spec i₁).2.2 y hy
        (hi2_eq ▸ Finset.insert_subset_iff.mpr ⟨hi1, Finset.singleton_subset_iff.mpr hm⟩))
    · exact (hno_ant i₁ hi1
        (by convert hr4 ▸ hrB using 1; exact Fin.ext (by dsimp only [i₁]; omega))).elim
    · have hm : i ∈ Q.bdryN y := by
        have := hQ.no_gap_of_no_alt hK hchi hirr hQ_no hy ⟨(i.1 + 5) % 6, by omega⟩ (hr5 ▸ hrB)
          (by convert hi1 using 1; exact Fin.ext (by dsimp only [i₁]; omega))
        convert this using 1; exact Fin.ext (by dsimp only; omega)
      exact Or.inl ((hb_spec i).2.2 y hy
        (Finset.insert_subset_iff.mpr ⟨hm, Finset.singleton_subset_iff.mpr hi1⟩))
  have hadj_ap : ∀ i : Fin 6, bApex i ≠ bApex ⟨(i.1 + 1) % 6, by omega⟩ →
      Q.S.oneSkeleton.Adj (Sum.inl (bApex i)) (Sum.inl (bApex ⟨(i.1 + 1) % 6, by omega⟩)) :=
    fun i hne_ap ↦ by
      let i₁ : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
      let i₂ : Fin 6 := ⟨(i.1 + 2) % 6, by omega⟩
      let L := Q.S.vertexLink (Q.v i₁)
      have hcyc_L := isInteriorVertex_iff.mp (hQ.hS.isInteriorVertex (Q.v i₁))
      have hi1_mem : i₁ ∈ Q.bdryN (bApex i) :=
        (hb_spec i).2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁))
      have hxi_in_L : Sum.inl (bApex i) ∈ L.vertices := mem_vertices_vertexLink_iff.mpr
        (Q.mem_bdryN_iff.mp hi1_mem).symm
      have hdeg2 : {w | L.oneSkeleton.Adj (Sum.inl (bApex i)) w}.ncard = 2 :=
        (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc_L).2.2.2.2
          (Sum.inl (bApex i)) hxi_in_L
      obtain ⟨u, hu_adj_L, hu_ne_vi⟩ : ∃ u, L.oneSkeleton.Adj (Sum.inl (bApex i)) u ∧
          u ≠ Q.v i := by
        have _ := hQ.hS.isSurfaceTriangulation.finite
        by_contra hall; push Not at hall
        have hsub1 : {w | L.oneSkeleton.Adj (Sum.inl (bApex i)) w} ⊆ {Q.v i} := fun w hw ↦
          Set.mem_singleton_iff.mpr (hall w hw)
        have hle1 := (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans
          (Set.ncard_singleton (Q.v i)).le
        omega
      have hu_in_L := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hu_adj_L
      have hu_adj_v1 : Q.S.oneSkeleton.Adj (Q.v i₁) u := mem_vertices_vertexLink_iff.mp hu_in_L
      obtain ⟨hne_u, h1x_ne, h1u_ne, hm_tri⟩ := oneSkeleton_vertexLink_adj_iff.mp hu_adj_L
      have hu_ne_ap : u ≠ Sum.inr 3 := fun h ↦ by
        subst h
        exact hQ.hapex_no_int ⟨{Q.v i₁, Sum.inl (bApex i), Sum.inr 3}, hm_tri,
          card_triple h1x_ne (hQ.v_ne_apex i₁) (by simp)⟩
          (by simp) (bApex i) (hb_spec i).1 (by simp)
      by_cases hr : u ∈ Set.range Q.v
      · obtain ⟨r, rfl⟩ := hr
        have hcyc1 := (hQ.v_adj_iff hK i₁ r).mp hu_adj_v1
        have hr_cases : r = i ∨ r = i₂ := by
          rw [cycAdj_iff] at hcyc1; dsimp only [i₁] at hcyc1
          simp only [Fin.ext_iff, i₂]; omega
        rcases hr_cases with rfl | rfl
        · exact (hu_ne_vi rfl).elim
        · exfalso
          have hi2_in : i₂ ∈ Q.bdryN (bApex i) := Q.mem_bdryN_iff.mpr
            (adj_of_mem_triple hne_u (mem_perm_rot hm_tri))
          have hi2_eq : (⟨(i₁.1 + 1) % 6, by omega⟩ : Fin 6) = i₂ :=
            Fin.ext (by dsimp only [i₁, i₂]; omega)
          exact hne_ap ((hb_spec i₁).2.2 (bApex i) (hb_spec i).1 (hi2_eq ▸
            Finset.insert_subset_iff.mpr ⟨hi1_mem, Finset.singleton_subset_iff.mpr hi2_in⟩))
      · obtain ⟨y, hy_not, rfl⟩ : ∃ y : ι, y ∉ ({Q.a, Q.b, Q.c} : Finset ι) ∧ u = Sum.inl y := by
          rcases u with y | k
          · exact ⟨y, fun hy ↦ hr ((hQ.mem_range_v_iff _).mpr (by simpa using hy)), rfl⟩
          · fin_cases k
            · exact (hr ((hQ.mem_range_v_iff _).mpr (by simp))).elim
            · exact (hr ((hQ.mem_range_v_iff _).mpr (by simp))).elim
            · exact (hr ((hQ.mem_range_v_iff _).mpr (by simp))).elim
            · exact (hu_ne_ap rfl).elim
        have hy_cases := hmem_two i y hy_not (Q.mem_bdryN_iff.mpr hu_adj_v1.symm)
        have hy_eq : y = bApex i₁ :=
          hy_cases.resolve_left fun h ↦ hne_u (congrArg Sum.inl h.symm)
        subst hy_eq
        exact adj_of_mem_triple hne_u (mem_perm_rot hm_tri)
  exact ⟨bApex, fun i ↦ ⟨(hb_spec i).1, (hb_spec i).2.1⟩, fun i y ↦ (hb_spec i).2.2 y,
    hmem_two, hadj_ap⟩

private lemma IsPinchedSphere.equiv_P2_of_card_two_no_alt {P : PinchedDisk K}
    (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible)
    (hno_alt : ∀ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) →
      P.bdryN y ≠ {0, 2, 4} ∧ P.bdryN y ≠ {1, 3, 5})
    {w : ι} (hw : w ∉ ({P.a, P.b, P.c} : Finset ι)) (hw2 : (P.bdryN w).card = 2) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP2.toPreAbstractSimplicialComplex) := by
  obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hw2
  obtain ⟨hno_ant_w, -, -⟩ := hP.bdryN_bounds hK hchi hirr hw
  have hpB : p ∈ P.bdryN w := hpq_eq ▸ Finset.mem_insert_self p {q}
  have hqB : q ∈ P.bdryN w := hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hcyc_pq : cycAdj 6 p q := by
    have hpq_v := Fin.val_ne_of_ne hpq
    have hna_p : q ≠ ⟨(p.1 + 3) % 6, by omega⟩ := fun h ↦ hno_ant_w p hpB (h ▸ hqB)
    have hcases : q = ⟨(p.1 + 1) % 6, by omega⟩ ∨ p = ⟨(q.1 + 1) % 6, by omega⟩ ∨
        q = ⟨(p.1 + 2) % 6, by omega⟩ ∨ p = ⟨(q.1 + 2) % 6, by omega⟩ := by
      have := Fin.val_ne_of_ne hna_p; simp only [Fin.ext_iff] at this ⊢; omega
    rcases hcases with h1 | h1 | h2 | h2
    · exact cycAdj_iff.mpr (Or.inl (congrArg Fin.val h1))
    · exact cycAdj_iff.mpr (Or.inr (congrArg Fin.val h1))
    · exfalso
      have hm := hP.no_gap_of_no_alt hK hchi hirr hno_alt hw p hpB (h2 ▸ hqB)
      rw [hpq_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
      have := congrArg Fin.val h2; dsimp only at this hm; omega
    · exfalso
      have hm := hP.no_gap_of_no_alt hK hchi hirr hno_alt hw q hqB (h2 ▸ hpB)
      rw [hpq_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
      have := congrArg Fin.val h2; dsimp only at this hm; omega
  obtain ⟨s, hsB⟩ : ∃ s : Fin 6, (P.shift s).bdryN w = {0, 1} := by
    rcases (cycAdj_iff_eq_next_or_prev (by decide) p q).mp hcyc_pq with rfl | rfl
    · refine ⟨p, ?_⟩
      ext k; rw [P.mem_bdryN_shift_iff, hpq_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycNext_val]; omega
    · refine ⟨cycPrev (by decide) p, ?_⟩
      ext k; rw [P.mem_bdryN_shift_iff, hpq_eq, Finset.pair_comm]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cycPrev_val]; omega
  let Q := P.shift s
  have hQ : Q.IsPinchedSphere := hP.shift s
  obtain ⟨bAp, hb_sub, hb_uniq, hb_two, hb_adj⟩ :=
    hQ.exists_bdry_apices hK hchi hirr fun y hy ↦ P.shift_no_alt hno_alt s hy
  have hwQ : w ∉ ({Q.a, Q.b, Q.c} : Finset ι) := hw
  have hb0_eq_w : bAp 0 = w := (hb_uniq 0 w hwQ (by simp [Q, hsB])).symm
  have hB0 : Q.bdryN (bAp 0) = {0, 1} := hb0_eq_w ▸ hsB
  have h5_in5 : (5 : Fin 6) ∈ Q.bdryN (bAp 5) := (hb_sub 5).2 (Finset.mem_insert_self 5 _)
  have h0_in5 : (0 : Fin 6) ∈ Q.bdryN (bAp 5) :=
    (hb_sub 5).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h1_in1 : (1 : Fin 6) ∈ Q.bdryN (bAp 1) := (hb_sub 1).2 (Finset.mem_insert_self 1 _)
  have h2_in1 : (2 : Fin 6) ∈ Q.bdryN (bAp 1) :=
    (hb_sub 1).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h3_in3 : (3 : Fin 6) ∈ Q.bdryN (bAp 3) := (hb_sub 3).2 (Finset.mem_insert_self 3 _)
  have h4_in3 : (4 : Fin 6) ∈ Q.bdryN (bAp 3) :=
    (hb_sub 3).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne50 : bAp 5 ≠ bAp 0 := fun h ↦ by
    have : (5 : Fin 6) ∈ Q.bdryN (bAp 0) := h ▸ h5_in5
    simp [hB0] at this
  have hne01 : bAp 0 ≠ bAp 1 := fun h ↦ by
    have : (2 : Fin 6) ∈ Q.bdryN (bAp 0) := h.symm ▸ h2_in1
    simp [hB0] at this
  have hadj_05 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 0)) (Sum.inl (bAp 5)) := (hb_adj 5 hne50).symm
  have hadj_01 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 0)) (Sum.inl (bAp 1)) := hb_adj 0 hne01
  obtain ⟨hno_ant5, _, hle3_5⟩ := hQ.bdryN_bounds hK hchi hirr (hb_sub 5).1
  have hB5 : Q.bdryN (bAp 5) = {4, 5, 0} := by
    obtain ⟨r, hr0, hr5⟩ := hQ.antipodal_bridge hK hchi hirr (hb_sub 0).1 (hb_sub 5).1 hadj_05
    rw [hB0] at hr0; simp only [Finset.mem_insert, Finset.mem_singleton] at hr0
    have h4_in : (4 : Fin 6) ∈ Q.bdryN (bAp 5) := by
      rcases hr0 with rfl | rfl
      · exact (hno_ant5 0 h0_in5 hr5).elim
      · exact hr5
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨h4_in, Finset.insert_subset_iff.mpr
        ⟨h5_in5, Finset.singleton_subset_iff.mpr h0_in5⟩⟩)
      (hle3_5.trans (card_triple (by decide) (by decide) (by decide)).symm.le)).symm
  have hb4_eq : bAp 4 = bAp 5 := (hb_uniq 4 (bAp 5) (hb_sub 5).1 (by simp [hB5])).symm
  obtain ⟨hno_ant1, _, hle3_1⟩ := hQ.bdryN_bounds hK hchi hirr (hb_sub 1).1
  have hB1 : Q.bdryN (bAp 1) = {1, 2, 3} := by
    obtain ⟨r, hr0, hr1⟩ := hQ.antipodal_bridge hK hchi hirr (hb_sub 0).1 (hb_sub 1).1 hadj_01
    rw [hB0] at hr0; simp only [Finset.mem_insert, Finset.mem_singleton] at hr0
    have h3_in : (3 : Fin 6) ∈ Q.bdryN (bAp 1) := by
      rcases hr0 with rfl | rfl
      · exact hr1
      · exact (hno_ant1 1 h1_in1 hr1).elim
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨h1_in1, Finset.insert_subset_iff.mpr
        ⟨h2_in1, Finset.singleton_subset_iff.mpr h3_in⟩⟩)
      (hle3_1.trans (card_triple (by decide) (by decide) (by decide)).symm.le)).symm
  have hb2_eq : bAp 2 = bAp 1 := (hb_uniq 2 (bAp 1) (hb_sub 1).1 (by simp [hB1])).symm
  have hne13 : bAp 1 ≠ bAp 3 := fun h ↦ by
    have : (4 : Fin 6) ∈ Q.bdryN (bAp 1) := h.symm ▸ h4_in3
    simp [hB1] at this
  have hne35 : bAp 3 ≠ bAp 5 := fun h ↦ by
    have : (3 : Fin 6) ∈ Q.bdryN (bAp 5) := h ▸ h3_in3
    simp [hB5] at this
  have hB3 : Q.bdryN (bAp 3) = {3, 4} := by
    refine Finset.Subset.antisymm (fun r hr ↦ ?_) (hb_sub 3).2
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h3ne := Fin.val_ne_of_ne hnot.1; have h4ne := Fin.val_ne_of_ne hnot.2
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 5 := by
      simp only [Fin.ext_iff] at h3ne h4ne ⊢; omega
    obtain ⟨hno_ant3, -, -⟩ := hQ.bdryN_bounds hK hchi hirr (hb_sub 3).1
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hno_ant3 3 h3_in3 hr
    · exact hno_ant3 4 h4_in3 hr
    · exact hne13 (hb2_eq.symm.trans (hb_uniq 2 (bAp 3) (hb_sub 3).1
        (Finset.insert_subset_iff.mpr ⟨hr, Finset.singleton_subset_iff.mpr h3_in3⟩)).symm)
    · exact hne35 ((hb_uniq 4 (bAp 3) (hb_sub 3).1
        (Finset.insert_subset_iff.mpr ⟨h4_in3, Finset.singleton_subset_iff.mpr hr⟩)).trans hb4_eq)
  have hadj_13 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 1)) (Sum.inl (bAp 3)) :=
    hb2_eq ▸ hb_adj 2 (hb2_eq.symm ▸ hne13)
  have hadj_35 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 3)) (Sum.inl (bAp 5)) :=
    hb4_eq ▸ hb_adj 3 (hb4_eq.symm ▸ hne35)
  obtain ⟨hz01, hz02, hz12, hz3, hz4, hz5, hz_abc⟩ := hQ.z_zero_one_two hK
  have hadj_51 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 5)) (Sum.inl (bAp 1)) := by
    obtain ⟨c', b5', hp5, hp_b5, hadjK_z5⟩ := hQ.proj_adj_of_adj_ne_apex
      (Q.mem_bdryN_iff.mp h5_in5).symm (hQ.v_ne_apex 5) (by simp)
    have hc' : c' = Q.z 2 := Option.some_injective ι (hp5.symm.trans (hz5 ▸ (hQ.z_spec 5).2))
    have hb5' : b5' = bAp 5 := Option.some_injective ι hp_b5.symm
    rw [hc', hb5'] at hadjK_z5
    have hrod : K.IsCombinatorialRod (Q.z 2) (bAp 5) := by
      by_contra hnr
      exact isCombinatoriallyIrreducible_iff.mp hirr _ _ (isCombinatorialCable_iff.mpr
        ⟨hadjK_z5, hnr⟩)
    obtain ⟨u, hnf_u⟩ := inNonfacialTriangle_iff.mp
      ((hK.isCombinatorialRod_iff_of_eulerChar_le_one (by omega)).mp hrod)
    obtain ⟨-, hu_ne5, hu_nez2, -, hadj_b5_u, hadj_z2_u, hnot_tri⟩ :=
      isNonfacialTriangle_iff_not_mem.mp hnf_u
    have hu_not_abc : u ∉ ({Q.a, Q.b, Q.c} : Finset ι) := fun hu_abc ↦ by
      rw [← hz_abc] at hu_abc; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_abc
      rcases hu_abc with rfl | rfl | rfl
      · have hm := hQ.facial_bdry2_int hK hchi hirr 5 0 (cycAdj_iff.mpr (Or.inl rfl)) h5_in5 h0_in5
        exact hnot_tri (mem_perm12 (hz5 ▸ hm))
      · have hm := hQ.facial_bdry2_int hK hchi hirr 5 4 (cycAdj_iff.mpr (Or.inr rfl))
          h5_in5 (by simp [hB5])
        exact hnot_tri (mem_perm12 (hz4 ▸ hz5 ▸ hm))
      · exact hu_nez2 rfl
    have hu_eq_1 : u = bAp 1 := by
      rcases hQ.lift_int_edge hK hu_not_abc hadj_z2_u.symm with ⟨hz2_not, _⟩ | ⟨_, r, hzr, hur⟩
      · exact (hz2_not (hQ.z_spec 2).1).elim
      · rcases (hQ.z_eq_iff hK 2 r).mp hzr.symm with rfl | rfl
        · exact (hb_two 1 u hu_not_abc (Q.mem_bdryN_iff.mpr hur)).elim id
            fun h2 ↦ hb2_eq.symm ▸ h2
        · rcases hb_two 4 u hu_not_abc (Q.mem_bdryN_iff.mpr hur) with h4 | h5
          · exact (hu_ne5 (hb4_eq ▸ h4).symm).elim
          · exact (hu_ne5 h5.symm).elim
    subst hu_eq_1
    exact (hQ.lift_int_edge hK (hb_sub 5).1 hadj_b5_u).elim And.right fun ⟨h1_abc, _⟩ ↦
      ((hb_sub 1).1 h1_abc).elim
  have hne51 : bAp 5 ≠ bAp 1 := fun h ↦ by
    have : (5 : Fin 6) ∈ Q.bdryN (bAp 1) := h ▸ h5_in5
    simp [hB1] at this
  have hne03 : bAp 0 ≠ bAp 3 := fun h ↦ by
    have : (3 : Fin 6) ∈ Q.bdryN (bAp 0) := h.symm ▸ h3_in3
    simp [hB0] at this
  obtain ⟨hb0_z0, hb0_z1, hb0_z2⟩ := hQ.not_eq_z hK (hb_sub 0).1
  obtain ⟨hb1_z0, hb1_z1, hb1_z2⟩ := hQ.not_eq_z hK (hb_sub 1).1
  obtain ⟨hb3_z0, hb3_z1, hb3_z2⟩ := hQ.not_eq_z hK (hb_sub 3).1
  obtain ⟨hb5_z0, hb5_z1, hb5_z2⟩ := hQ.not_eq_z hK (hb_sub 5).1
  have hg := vec7_inj hb5_z0.symm hz01 hb0_z0.symm hb1_z0.symm hz02 hb3_z0.symm
    hb5_z1 hne50 hne51 hb5_z2 hne35.symm hb0_z1.symm hb1_z1.symm hz12 hb3_z1.symm
    hne01 hb0_z2 hne03 hb1_z2 hne13 hb3_z2.symm
  exact hK.nonempty_equiv_projectivePlaneP2_of_injective
    ![Q.z 0, bAp 5, Q.z 1, bAp 0, bAp 1, Q.z 2, bAp 3] hg
    (hQ.facial_bdry_int2 hK hchi hirr 0 h0_in5 (by simp [hB0]) hadj_05.symm)
    (mem_perm12 (hz5 ▸
      hQ.facial_bdry2_int hK hchi hirr 0 5 (cycAdj_iff.mpr (Or.inr rfl)) h0_in5 h5_in5))
    (hQ.facial_bdry2_int hK hchi hirr 0 1 (cycAdj_iff.mpr (Or.inl rfl))
      (by simp [hB0]) (by simp [hB0]))
    (hz3 ▸ hz4 ▸
      hQ.facial_bdry2_int hK hchi hirr 3 4 (cycAdj_iff.mpr (Or.inl rfl)) h3_in3 h4_in3)
    (mem_perm12 (hz3 ▸
      hQ.facial_bdry2_int hK hchi hirr 3 2 (cycAdj_iff.mpr (Or.inr rfl)) (by simp [hB1]) h2_in1))
    (hz3 ▸ hQ.facial_bdry_int2 hK hchi hirr 3 (by simp [hB1]) h3_in3 hadj_13)
    (mem_perm_rot2 (hz4 ▸ hz5 ▸
      hQ.facial_bdry2_int hK hchi hirr 4 5 (cycAdj_iff.mpr (Or.inl rfl)) (by simp [hB5]) h5_in5))
    (mem_perm01 (hz4 ▸
      hQ.facial_bdry_int2 hK hchi hirr 4 (by simp [hB5]) h4_in3 hadj_35.symm))
    (hQ.facial_int3 hK hchi hirr hadj_05.symm hadj_01 hadj_51)
    (hQ.facial_int3 hK hchi hirr hadj_51 hadj_13 hadj_35.symm)
    (hQ.facial_bdry_int2 hK hchi hirr 1 (by simp [hB0]) h1_in1 hadj_01)
    (mem_perm12
      (hQ.facial_bdry2_int hK hchi hirr 1 2 (cycAdj_iff.mpr (Or.inl rfl)) h1_in1 h2_in1))

private lemma IsPinchedSphere.equiv_P1_of_all_card_three {P : PinchedDisk K}
    (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible)
    (hno_alt : ∀ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) →
      P.bdryN y ≠ {0, 2, 4} ∧ P.bdryN y ≠ {1, 3, 5})
    (hall3 : ∀ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) → (P.bdryN y).card = 3) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP1.toPreAbstractSimplicialComplex) := by
  obtain ⟨bAp0, hb0_sub, _, _, _⟩ := hP.exists_bdry_apices hK hchi hirr hno_alt
  have hc3_0 : (P.bdryN (bAp0 0)).card = 3 := hall3 (bAp0 0) (hb0_sub 0).1
  have h0_in0 : (0 : Fin 6) ∈ P.bdryN (bAp0 0) := (hb0_sub 0).2 (Finset.mem_insert_self 0 _)
  have h1_in0 : (1 : Fin 6) ∈ P.bdryN (bAp0 0) :=
    (hb0_sub 0).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hB0_cases : P.bdryN (bAp0 0) = {0, 1, 2} ∨ P.bdryN (bAp0 0) = {5, 0, 1} := by
    obtain ⟨hno_ant, -, -⟩ := hP.bdryN_bounds hK hchi hirr (hb0_sub 0).1
    have hsub01 : ({0, 1} : Finset (Fin 6)) ⊆ P.bdryN (bAp0 0) := (hb0_sub 0).2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hsub01, hc3_0, Finset.card_pair (by decide)] :
        (P.bdryN (bAp0 0) \ {0, 1}).card = 1)
    obtain ⟨hrB, hrnot⟩ := Finset.mem_sdiff.mp (hr.symm ▸ Finset.mem_singleton_self r)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    have h0n := Fin.val_ne_of_ne hrnot.1; have h1n := Fin.val_ne_of_ne hrnot.2
    have hcases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
      simp only [Fin.ext_iff] at h0n h1n ⊢; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h0_in0, Finset.insert_subset_iff.mpr
          ⟨h1_in0, Finset.singleton_subset_iff.mpr hrB⟩⟩)
        (by rw [hc3_0, card_triple (by decide) (by decide) (by decide)])).symm
    · exact (hno_ant 0 h0_in0 hrB).elim
    · exact (hno_ant 1 h1_in0 hrB).elim
    · exact Or.inr (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hrB, Finset.insert_subset_iff.mpr
          ⟨h0_in0, Finset.singleton_subset_iff.mpr h1_in0⟩⟩)
        (by rw [hc3_0, card_triple (by decide) (by decide) (by decide)])).symm
  obtain ⟨s, hsB⟩ : ∃ s : Fin 6, (P.shift s).bdryN (bAp0 0) = {0, 1, 2} := by
    rcases hB0_cases with h012 | h501
    · refine ⟨0, ?_⟩; ext k; rw [P.mem_bdryN_shift_iff, h012]; exact fin6_shift_012_zero k
    · refine ⟨5, ?_⟩; ext k; rw [P.mem_bdryN_shift_iff, h501]; exact fin6_shift_501_five k
  let Q := P.shift s
  have hQ : Q.IsPinchedSphere := hP.shift s
  have hQ_all3 : ∀ y : ι, y ∉ ({Q.a, Q.b, Q.c} : Finset ι) → (Q.bdryN y).card = 3 :=
    fun y hy ↦ by
      have hbij : Q.bdryN y = (P.bdryN y).image fun r ↦ ⟨(r.1 + 6 - s.1) % 6, by omega⟩ := by
        ext k; simp only [Q, P.mem_bdryN_shift_iff, Finset.mem_image]
        exact ⟨fun hk ↦ ⟨_, hk, Fin.ext (by dsimp only; omega)⟩,
          fun ⟨r, hr, hrk⟩ ↦ by
            subst hrk
            have hidx : (⟨(s.1 + (r.1 + 6 - s.1) % 6) % 6, by omega⟩ : Fin 6) = r :=
              Fin.ext (by dsimp only; omega)
            exact hidx.symm ▸ hr⟩
      rw [hbij, Finset.card_image_of_injOn (fun r₁ _ r₂ _ h ↦
        Fin.ext (by have := Fin.mk.inj h; omega)), hall3 y hy]
  obtain ⟨bAp, hb_sub, hb_uniq, _, hb_adj⟩ :=
    hQ.exists_bdry_apices hK hchi hirr fun y hy ↦ P.shift_no_alt hno_alt s hy
  have hb0_eq : bAp 0 = bAp0 0 := (hb_uniq 0 (bAp0 0) (hb0_sub 0).1 (by simp [Q, hsB])).symm
  have hB0 : Q.bdryN (bAp 0) = {0, 1, 2} := hb0_eq ▸ hsB
  have hb1_eq : bAp 1 = bAp 0 := (hb_uniq 1 (bAp 0) (hb_sub 0).1 (by simp [hB0])).symm
  have h2_in2 : (2 : Fin 6) ∈ Q.bdryN (bAp 2) := (hb_sub 2).2 (Finset.mem_insert_self 2 _)
  have h3_in2 : (3 : Fin 6) ∈ Q.bdryN (bAp 2) :=
    (hb_sub 2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne12 : bAp 1 ≠ bAp 2 := fun h ↦ by
    have : (3 : Fin 6) ∈ Q.bdryN (bAp 0) := (hb1_eq.symm.trans h) ▸ h3_in2
    simp [hB0] at this
  have hB2 : Q.bdryN (bAp 2) = {2, 3, 4} := by
    obtain ⟨hno_ant2, -, -⟩ := hQ.bdryN_bounds hK hchi hirr (hb_sub 2).1
    have hc3 := hQ_all3 (bAp 2) (hb_sub 2).1
    have hsub23 : ({2, 3} : Finset (Fin 6)) ⊆ Q.bdryN (bAp 2) := (hb_sub 2).2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hsub23, hc3, Finset.card_pair (by decide)] :
        (Q.bdryN (bAp 2) \ {2, 3}).card = 1)
    obtain ⟨hrB, hrnot⟩ := Finset.mem_sdiff.mp (hr.symm ▸ Finset.mem_singleton_self r)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    have h2n := Fin.val_ne_of_ne hrnot.1; have h3n := Fin.val_ne_of_ne hrnot.2
    have hcases : r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5 := by
      simp only [Fin.ext_iff] at h2n h3n ⊢; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (hno_ant2 3 h3_in2 hrB).elim
    · exact (hne12 (hb_uniq 1 (bAp 2) (hb_sub 2).1
        (Finset.insert_subset_iff.mpr ⟨hrB, Finset.singleton_subset_iff.mpr h2_in2⟩)).symm).elim
    · exact (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h2_in2, Finset.insert_subset_iff.mpr
          ⟨h3_in2, Finset.singleton_subset_iff.mpr hrB⟩⟩)
        (by rw [hc3, card_triple (by decide) (by decide) (by decide)])).symm
    · exact (hno_ant2 2 h2_in2 hrB).elim
  have hb3_eq : bAp 3 = bAp 2 := (hb_uniq 3 (bAp 2) (hb_sub 2).1 (by simp [hB2])).symm
  have h4_in4 : (4 : Fin 6) ∈ Q.bdryN (bAp 4) := (hb_sub 4).2 (Finset.mem_insert_self 4 _)
  have h5_in4 : (5 : Fin 6) ∈ Q.bdryN (bAp 4) :=
    (hb_sub 4).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne34 : bAp 3 ≠ bAp 4 := fun h ↦ by
    have : (5 : Fin 6) ∈ Q.bdryN (bAp 2) := (hb3_eq.symm.trans h) ▸ h5_in4
    simp [hB2] at this
  have hB4 : Q.bdryN (bAp 4) = {4, 5, 0} := by
    obtain ⟨hno_ant4, -, -⟩ := hQ.bdryN_bounds hK hchi hirr (hb_sub 4).1
    have hc3 := hQ_all3 (bAp 4) (hb_sub 4).1
    have hsub45 : ({4, 5} : Finset (Fin 6)) ⊆ Q.bdryN (bAp 4) := (hb_sub 4).2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hsub45, hc3, Finset.card_pair (by decide)] :
        (Q.bdryN (bAp 4) \ {4, 5}).card = 1)
    obtain ⟨hrB, hrnot⟩ := Finset.mem_sdiff.mp (hr.symm ▸ Finset.mem_singleton_self r)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    have h4n := Fin.val_ne_of_ne hrnot.1; have h5n := Fin.val_ne_of_ne hrnot.2
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      simp only [Fin.ext_iff] at h4n h5n ⊢; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h4_in4, Finset.insert_subset_iff.mpr
          ⟨h5_in4, Finset.singleton_subset_iff.mpr hrB⟩⟩)
        (by rw [hc3, card_triple (by decide) (by decide) (by decide)])).symm
    · exact (hno_ant4 4 h4_in4 hrB).elim
    · exact (hno_ant4 5 h5_in4 hrB).elim
    · exact (hne34 (hb_uniq 3 (bAp 4) (hb_sub 4).1
        (Finset.insert_subset_iff.mpr ⟨hrB, Finset.singleton_subset_iff.mpr h4_in4⟩)).symm).elim
  have hb5_eq : bAp 5 = bAp 4 := (hb_uniq 5 (bAp 4) (hb_sub 4).1 (by simp [hB4])).symm
  have hne50 : bAp 5 ≠ bAp 0 := fun h ↦ by
    have : (4 : Fin 6) ∈ Q.bdryN (bAp 0) := (hb5_eq.symm.trans h) ▸ h4_in4
    simp [hB0] at this
  have hadj_02 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 0)) (Sum.inl (bAp 2)) :=
    hb1_eq ▸ hb_adj 1 (hb1_eq.symm ▸ hne12)
  have hadj_24 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 2)) (Sum.inl (bAp 4)) :=
    hb3_eq ▸ hb_adj 3 (hb3_eq.symm ▸ hne34)
  have hadj_40 : Q.S.oneSkeleton.Adj (Sum.inl (bAp 4)) (Sum.inl (bAp 0)) :=
    hb5_eq ▸ hb_adj 5 (hb5_eq.symm ▸ hne50)
  obtain ⟨hz01, hz02, hz12, hz3, hz4, hz5, _⟩ := hQ.z_zero_one_two hK
  obtain ⟨hb0_z0, hb0_z1, hb0_z2⟩ := hQ.not_eq_z hK (hb_sub 0).1
  obtain ⟨hb2_z0, hb2_z1, hb2_z2⟩ := hQ.not_eq_z hK (hb_sub 2).1
  obtain ⟨hb4_z0, hb4_z1, hb4_z2⟩ := hQ.not_eq_z hK (hb_sub 4).1
  have hne02 : bAp 0 ≠ bAp 2 := hb1_eq ▸ hne12
  have hne24 : bAp 2 ≠ bAp 4 := hb3_eq ▸ hne34
  have hne40 : bAp 4 ≠ bAp 0 := hb5_eq ▸ hne50
  have hg := vec6_inj hz01 hz02 hb2_z0.symm hb0_z0.symm hb4_z0.symm
    hz12 hb2_z1.symm hb0_z1.symm hb4_z1.symm hb2_z2.symm hb0_z2.symm hb4_z2.symm
    hne02.symm hne24 hne40.symm
  exact hK.nonempty_equiv_projectivePlaneP1_of_injective
    ![Q.z 0, Q.z 1, Q.z 2, bAp 2, bAp 0, bAp 4] hg
    (hz3 ▸ hz4 ▸
      hQ.facial_bdry2_int hK hchi hirr 3 4 (cycAdj_iff.mpr (Or.inl rfl)) h3_in2 (by simp [hB2]))
    (hQ.facial_bdry2_int hK hchi hirr 0 1 (cycAdj_iff.mpr (Or.inl rfl))
      (by simp [hB0]) (by simp [hB0]))
    (hz3 ▸ hQ.facial_bdry2_int hK hchi hirr 3 2 (cycAdj_iff.mpr (Or.inr rfl)) h3_in2 h2_in2)
    (hz5 ▸
      hQ.facial_bdry2_int hK hchi hirr 0 5 (cycAdj_iff.mpr (Or.inr rfl)) (by simp [hB4]) h5_in4)
    (hQ.facial_bdry_int2 hK hchi hirr 0 (by simp [hB0]) (by simp [hB4]) hadj_40.symm)
    (hQ.facial_bdry2_int hK hchi hirr 1 2 (cycAdj_iff.mpr (Or.inl rfl))
      (by simp [hB0]) (by simp [hB0]))
    (hz4 ▸ hz5 ▸
      hQ.facial_bdry2_int hK hchi hirr 4 5 (cycAdj_iff.mpr (Or.inl rfl)) h4_in4 h5_in4)
    (hz4 ▸ hQ.facial_bdry_int2 hK hchi hirr 4 (by simp [hB2]) h4_in4 hadj_24)
    (hQ.facial_bdry_int2 hK hchi hirr 2 h2_in2 (by simp [hB0]) hadj_02.symm)
    (hQ.facial_int3 hK hchi hirr hadj_02.symm hadj_40.symm hadj_24)

private lemma IsPinchedSphere.equiv_P1_or_P2_of_no_alt {P : PinchedDisk K}
    (hP : P.IsPinchedSphere) (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 1)
    (hirr : K.IsCombinatoriallyIrreducible)
    (hno_alt : ∀ y : ι, y ∉ ({P.a, P.b, P.c} : Finset ι) →
      P.bdryN y ≠ {0, 2, 4} ∧ P.bdryN y ≠ {1, 3, 5}) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP1.toPreAbstractSimplicialComplex) ∨
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP2.toPreAbstractSimplicialComplex) := by
  by_cases hex2 : ∃ w : ι, w ∉ ({P.a, P.b, P.c} : Finset ι) ∧ (P.bdryN w).card = 2
  · obtain ⟨w, hw, hw2⟩ := hex2
    exact Or.inr (hP.equiv_P2_of_card_two_no_alt hK hchi hirr hno_alt hw hw2)
  · refine Or.inl (hP.equiv_P1_of_all_card_three hK hchi hirr hno_alt fun y hy ↦ ?_)
    obtain ⟨-, hge2, hle3⟩ := hP.bdryN_bounds hK hchi hirr hy
    have hne2 : (P.bdryN y).card ≠ 2 := fun h2 ↦ hex2 ⟨y, hy, h2⟩
    omega

end PinchedDisk

/-! ### 3. Main classification theorems -/

/-- Barnette's classification on $\mathbb{RP}^2$: every combinatorially irreducible closed surface
triangulation `K` with $\chi(K) = 1$ is simplicially equivalent to $P_1$ or $P_2$. -/
theorem IsClosedSurfaceTriangulation.exists_simplicialEquiv_P1_or_P2_of_eulerChar_eq_one
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP1.toPreAbstractSimplicialComplex) ∨
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP2.toPreAbstractSimplicialComplex) := by
  classical
  obtain ⟨P, hP⟩ := exists_pinchedDisk hK hchi hirr
  by_cases hex0 : ∃ w : ι, w ∉ ({P.a, P.b, P.c} : Finset ι) ∧ P.bdryN w = {0, 2, 4}
  · obtain ⟨w, hw, hwB⟩ := hex0
    exact Or.inr (hP.equiv_P2_of_bdryN_even hK hchi hirr hw hwB)
  · by_cases hex1 : ∃ w : ι, w ∉ ({P.a, P.b, P.c} : Finset ι) ∧ P.bdryN w = {1, 3, 5}
    · obtain ⟨w, hw, hwB⟩ := hex1
      refine Or.inr ((hP.shift 1).equiv_P2_of_bdryN_even hK hchi hirr hw ?_)
      ext k; rw [P.mem_bdryN_shift_iff, hwB]; exact fin6_shift_135_one k
    · push Not at hex0 hex1
      exact hP.equiv_P1_or_P2_of_no_alt hK hchi hirr fun y hy ↦ ⟨hex0 y hy, hex1 y hy⟩

namespace IsProjectivePlaneTriangulation

/-- Every combinatorially irreducible combinatorial real projective plane triangulation is
simplicially equivalent to $P_1$ or $P_2$. -/
theorem exists_simplicialEquiv_P1_or_P2_of_irreducible
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : K.IsProjectivePlaneTriangulation)
    (hirr : K.IsCombinatoriallyIrreducible) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP1.toPreAbstractSimplicialComplex) ∨
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP2.toPreAbstractSimplicialComplex) :=
  (isProjectivePlaneTriangulation_iff.mp hK).1.exists_simplicialEquiv_P1_or_P2_of_eulerChar_eq_one
    (isProjectivePlaneTriangulation_iff.mp hK).2.2 hirr

end IsProjectivePlaneTriangulation

/-- Uniqueness of the six-vertex $\mathbb{RP}^2$ triangulation: every closed surface triangulation
`K` with $\chi(K) = 1$ and `Nat.card ι = 6` is simplicially equivalent to $P_1$. -/
theorem IsClosedSurfaceTriangulation.exists_simplicialEquiv_P1_of_natCard_eq_six
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hcard : Nat.card ι = 6) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP1.toPreAbstractSimplicialComplex) := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have hf1 : K.faceCount 1 = 15 := by
    have := hK.faceCount_one_eq; rw [faceCount_zero_eq_natCard K, hcard, hchi] at this; omega
  have hall_adj : ∀ u v : ι, u ≠ v → K.oneSkeleton.Adj u v := by
    have hsub : {e : Finset ι | e ∈ K.toPreAbstractSimplicialComplex ∧ e.card = 2} ⊆
        ↑((Finset.univ : Finset ι).powersetCard 2) := fun e he ↦
      Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he.2⟩)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard, ← PreAbstractSimplicialComplex.faceCount_def,
        toPreAbstractSimplicialComplex_faceCount, hf1]; decide) (Set.toFinite _)
    intro u v huv
    exact oneSkeleton_adj.mpr ⟨huv, (heq.symm ▸ Finset.mem_coe.mpr
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩) :
        ({u, v} : Finset ι) ∈
          {e : Finset ι | e ∈ K.toPreAbstractSimplicialComplex ∧ e.card = 2}).1⟩
  have hirr : K.IsCombinatoriallyIrreducible := by
    refine isCombinatoriallyIrreducible_iff.mpr fun u v hc ↦ ?_
    obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
    obtain ⟨w₁, w₂, -, -, -, -, -, -, -, hall_uv⟩ := hK.exists_two_triangles_of_edge hadj
    have hex_w : ∃ w : ι, w ∉ ({u, v, w₁, w₂} : Finset ι) := by
      by_contra hall; push Not at hall
      have hle4 : (({u, v, w₁, w₂} : Finset ι)).card ≤ 4 := (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
      have hu := Finset.eq_univ_iff_forall.mpr hall
      rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at hle4; omega
    obtain ⟨w, hw⟩ := hex_w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; push Not at hw
    obtain ⟨hwu, hwv, hww₁, hww₂⟩ := hw
    refine hnrod ((hK.isCombinatorialRod_iff_of_eulerChar_le_one
      (by omega)).mpr (inNonfacialTriangle_iff.mpr ⟨w, isNonfacialTriangle_iff_not_mem.mpr
        ⟨hadj.ne, hwv.symm, hwu.symm, hadj, hall_adj v w hwv.symm, hall_adj u w hwu.symm,
          fun hm ↦ ?_⟩⟩))
    rcases hall_uv {u, v, w} hm (card_triple hadj.ne hwu.symm hwv.symm)
      (by simp [Finset.insert_subset_iff]) with h1 | h2
    · have hm1 : w ∈ ({u, v, w₁} : Finset ι) := h1 ▸ by simp
      simp [hwu, hwv, hww₁] at hm1
    · have hm2 : w ∈ ({u, v, w₂} : Finset ι) := h2 ▸ by simp
      simp [hwu, hwv, hww₂] at hm2
  rcases hK.exists_simplicialEquiv_P1_or_P2_of_eulerChar_eq_one hchi hirr with hP1 | ⟨⟨e2⟩⟩
  · exact hP1
  · exfalso
    have hc := Fintype.card_congr e2.toEquiv
    rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fin] at hc; omega

end BarnetteRP2
end AbstractSimplicialComplex
