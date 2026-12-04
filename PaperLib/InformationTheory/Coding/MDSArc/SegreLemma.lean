module

public import PaperLib.InformationTheory.Coding.MDSArc.TangentFunction

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# Coordinate-Free Segre's Lemma of Tangents, Segre's Oval Theorem, and Tangent Interpolation

Building on `PaperLib.InformationTheory.Coding.MDSArc.TangentFunction`, this module proves:

1. **Coordinate-free Segre's Lemma of Tangents**
   (`PaperLib.InformationTheory.segre_lemma_of_tangents`):
   For an MDS basis set `S ⊆ V` over `F` (`|F| = q`, `dim_F V = k ≤ #S`) with
   `t = q + k - 1 - #S ≥ 1`, any `(k - 3)`-subset `D ⊆ S`, any assignment `Φ` of tangent functional
   systems, and all `x, y, z ∈ S \ D`,
   `T_{D ∪ {x}}(y) T_{D ∪ {y}}(z) T_{D ∪ {z}}(x) =`
   `(-1)^(t + 1) T_{D ∪ {x}}(z) T_{D ∪ {y}}(x) T_{D ∪ {z}}(y)`.
2. **Segre's Oval Theorem**
   (`PaperLib.InformationTheory.IsMDSBasisSet.card_le_add_one_of_finrank_three_odd`):
   In dimension `3` over a finite field of odd cardinality, `#S ≤ q + 1`.
3. **Lagrange interpolation vanishing**
   (`PaperLib.InformationTheory.sum_tangentFunOf_mul_prod_vecListDet_inv_eq_zero`):
   For disjoint `Y, E ⊆ S` with `#Y + 2 = k`, `#E = t + 2`, and `t ≥ 1`,
   `∑_{a ∈ E} T_Y(a) ∏_{z ∈ E \ {a}} det(z, a, Y)⁻¹ = 0`.

## Main results

* `PaperLib.InformationTheory.segre_lemma_of_tangents`,
  `PaperLib.InformationTheory.segre_lemma_of_tangents_canonical`,
  `PaperLib.InformationTheory.IsMDSBasisSet.card_le_add_one_of_finrank_three_odd`.
* `PaperLib.InformationTheory.sum_tangentFunOf_mul_prod_vecListDet_inv_eq_zero`,
  `PaperLib.InformationTheory.sum_tangentFun_mul_prod_vecListDet_inv_eq_zero`.

## References

* B. Segre, *Ovals in a finite projective plane*, Canadian Journal of Mathematics (1955),
  `doi:10.4153/cjm-1955-045-x`.
* S. Ball, *On sets of vectors of a finite vector space in which every subset of basis size is a
  basis*, Journal of the European Mathematical Society **14** (2012), no. 3, 733–748,
  `doi:10.4171/jems/316`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`, ISBN 978-0-19-850295-1.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
-/

public section

noncomputable section

open Finset Function Polynomial TauCeti

namespace PaperLib.InformationTheory

section PencilAndSegre

private lemma pencil_tangent_system_of_triple {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {S D : Finset (Fin k → F)} (hS : IsMDSBasisSet F S)
    (hD_sub : D ⊆ S) (hD_card : #D + 3 = k)
    {x y z : Fin k → F} (hx : x ∈ S \ D) (hy : y ∈ S \ D) (hz : z ∈ S \ D)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    let D_list := D.toList
    let Y_list := x :: D_list
    let S_star := S \ insert x (insert y (insert z D))
    ∃ (ratioUnit : ↥S_star → Fˣ),
      Function.Injective ratioUnit ∧
      (∀ w : ↥S_star, (ratioUnit w : F) =
        vecListDet (w.1 :: z :: Y_list) / vecListDet (w.1 :: y :: Y_list)) ∧
      let Λ : Finset Fˣ := Finset.univ \ Finset.univ.image ratioUnit
      ∃ emb : Fˣ ↪ Module.Dual F (Fin k → F),
        (∀ u : Fˣ, emb u = pencilFunctional y z Y_list (some (u : F))) ∧
        IsTangentFunctionalSystem F S (insert x D) (Λ.map emb) := by
  intro D_list Y_list S_star
  set Y := insert x D
  have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
  have hY_sub : Y ⊆ S := Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hD_sub
  have hyY : y ∈ S \ Y := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, fun hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hD
    · exact hxy rfl
    · exact (Finset.mem_sdiff.mp hy).2 hD⟩
  have hzY : z ∈ S \ Y := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hD
    · exact hzx rfl
    · exact (Finset.mem_sdiff.mp hz).2 hD⟩
  have hY_nd : Y_list.Nodup := List.nodup_cons.mpr
    ⟨fun hm ↦ hxD (Finset.mem_toList.mp hm), Finset.nodup_toList D⟩
  have hY_fin : Y_list.toFinset = Y := by ext w; simp [Y_list, D_list, Y]
  have hlen_Y : Y_list.length + 2 = k := by
    simp [Y_list, D_list, Finset.length_toList]
    omega
  have hlen : (y :: z :: Y_list).length = k := by simp [hlen_Y]
  have hbasis := det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen_Y hyY hzY hyz
  have hwY_of_star : ∀ w : ↥S_star, w.1 ∈ S \ Y ∧ w.1 ≠ y ∧ w.1 ≠ z := by
    rintro ⟨vw, hvw⟩
    dsimp only
    obtain ⟨hwS, hwnot⟩ := Finset.mem_sdiff.mp hvw
    refine ⟨Finset.mem_sdiff.mpr ⟨hwS, fun hm ↦ hwnot ?_⟩,
      fun h ↦ hwnot (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _)),
      fun h ↦ hwnot (by
        rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self z D)))⟩
    rcases Finset.mem_insert.mp hm with hwx | hd
    · rw [hwx]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))
  let ratioUnit : ↥S_star → Fˣ := fun w ↦
    Units.mk0 (vecListDet (w.1 :: z :: Y_list) / vecListDet (w.1 :: y :: Y_list))
      (div_ne_zero
        (det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen_Y (hwY_of_star w).1 hzY
          (hwY_of_star w).2.2)
        (det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen_Y (hwY_of_star w).1 hyY
          (hwY_of_star w).2.1))
  have hsec_inj := secantParam_injOn hS hY_sub hY_nd hY_fin hlen_Y hyY hzY hyz
  have hratio_inj : Function.Injective ratioUnit := by
    intro w₁ w₂ heq
    apply Subtype.ext
    apply hsec_inj (hwY_of_star w₁).1 (hwY_of_star w₂).1
    have hval := congrArg Units.val heq
    simpa [secantParam_def, (hwY_of_star w₁).2.1, (hwY_of_star w₂).2.1, ratioUnit] using hval
  let Λ : Finset Fˣ := Finset.univ \ Finset.univ.image ratioUnit
  let emb : Fˣ ↪ Module.Dual F (Fin k → F) :=
    ⟨fun u ↦ pencilFunctional y z Y_list (some (u : F)), fun u₁ u₂ heq ↦
      Units.ext (Option.some.inj (pencilFunctional_ker_inj hbasis (congrArg LinearMap.ker heq)))⟩
  refine ⟨ratioUnit, hratio_inj, fun _ ↦ rfl, emb, fun _ ↦ rfl, ?_⟩
  rw [isTangentFunctionalSystem_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hα
    exact pencilFunctional_ne_zero hbasis (some (u : F))
  · intro α hα
    obtain ⟨u, huΛ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hα)
    refine (isTangentHyperplane_def _ _ _ _).mpr ⟨(exists_dual_ker_eq_iff_finrank_add_one _).mpr
      ⟨_, pencilFunctional_ne_zero hbasis _, rfl⟩,
      fun w hw ↦ y_subset_ker_pencilFunctional y z Y_list (some (u : F)) w
        (List.mem_toFinset.mp (hY_fin.symm ▸ hw)), ?_⟩
    intro s hsS hs_ker
    by_contra hsY
    have hs_sdiff : s ∈ S \ Y := Finset.mem_sdiff.mpr ⟨hsS, hsY⟩
    have hp_eq := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen_Y
      hyY hzY hyz hs_sdiff (some (u : F))).mp hs_ker
    by_cases hsy : s = y
    · simp [secantParam_def, hsy] at hp_eq
    · by_cases hsz : s = z
      · subst s
        have hzy : z ≠ y := hyz.symm
        simp only [secantParam_def, hzy, ↓reduceIte,
          vecListDet_eq_zero_of_not_nodup (by simp : ¬ (z :: z :: Y_list).Nodup), zero_div,
          Option.some.injEq] at hp_eq
        exact u.ne_zero hp_eq
      · have hs_star : s ∈ S_star := Finset.mem_sdiff.mpr ⟨hsS, fun hm ↦ by
          rcases Finset.mem_insert.mp hm with hsx | hm1
          · exact hsY (hsx ▸ Finset.mem_insert_self x D)
          · rcases Finset.mem_insert.mp hm1 with hsy' | hm2
            · exact hsy hsy'
            · rcases Finset.mem_insert.mp hm2 with hsz' | hm3
              · exact hsz hsz'
              · exact hsY (Finset.mem_insert_of_mem hm3)⟩
        let sSub : ↥S_star := ⟨s, hs_star⟩
        have hu_eq : u = ratioUnit sSub := by
          apply Units.ext
          simp only [secantParam_def, hsy, ↓reduceIte, Option.some.injEq] at hp_eq
          simpa [ratioUnit, sSub] using hp_eq
        exact (Finset.mem_sdiff.mp huΛ).2
          (hu_eq ▸ Finset.mem_image_of_mem ratioUnit (Finset.mem_univ sSub))
  · intro α₁ h₁ α₂ h₂ hker
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨u₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    congr 1
    exact Units.ext (Option.some.inj (pencilFunctional_ker_inj hbasis hker))
  · intro H hH
    obtain ⟨hdim, hYH, hdisj⟩ := (isTangentHyperplane_def _ _ _ _).mp hH
    rw [Module.finrank_fin_fun] at hdim
    obtain ⟨p, rfl⟩ := exists_pencil_of_hyperplane_containing hlen hbasis hdim
      (fun w hw ↦ hYH (hY_fin ▸ List.mem_toFinset.mpr hw))
    cases p with
    | none =>
      have hy_in := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen_Y
        hyY hzY hyz hyY none).mpr (by simp [secantParam_def])
      exact absurd (hdisj y (Finset.mem_sdiff.mp hyY).1 hy_in) (Finset.mem_sdiff.mp hyY).2
    | some c =>
      have hc0 : c ≠ 0 := by
        rintro rfl
        have hz_in : z ∈ LinearMap.ker (pencilFunctional y z Y_list (some 0)) := by
          simp [pencilFunctional_some, LinearMap.mem_ker,
            vecListDet_eq_zero_of_not_nodup (by simp : ¬ (z :: z :: Y_list).Nodup)]
        exact (Finset.mem_sdiff.mp hzY).2 (hdisj z (Finset.mem_sdiff.mp hzY).1 hz_in)
      let u : Fˣ := Units.mk0 c hc0
      have huΛ : u ∈ Λ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hmem ↦ by
        obtain ⟨w, -, hw_eq⟩ := Finset.mem_image.mp hmem
        have hw_in := (mem_ker_pencilFunctional_iff_eq_secantParam hS hY_sub hY_nd hY_fin hlen_Y
          hyY hzY hyz (hwY_of_star w).1 (some c)).mpr (by
            have hval := congrArg Units.val hw_eq
            simpa [secantParam_def, (hwY_of_star w).2.1, u, ratioUnit] using hval.symm)
        exact (Finset.mem_sdiff.mp (hwY_of_star w).1).2
          (hdisj w.1 (Finset.mem_sdiff.mp w.2).1 hw_in)⟩
      exact ⟨emb u, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb huΛ), rfl⟩

private lemma tangent_ratio_eq_neg_prod_sdiff {k : ℕ} {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {S D : Finset (Fin k → F)} (hS : IsMDSBasisSet F S)
    (hD_sub : D ⊆ S) (hD_card : #D + 3 = k)
    {x y z : Fin k → F} (hx : x ∈ S \ D) (hy : y ∈ S \ D) (hz : z ∈ S \ D)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    {φ : Finset (Module.Dual F (Fin k → F))}
    (hφ : IsTangentFunctionalSystem F S (insert x D) φ) :
    let D_list := D.toList
    let S_star := S \ insert x (insert y (insert z D))
    tangentFunOf φ z / tangentFunOf φ y =
      -∏ w ∈ S_star, (vecListDet (w :: y :: x :: D_list) / vecListDet (w :: z :: x :: D_list)) := by
  intro D_list S_star
  let Y_list := x :: D_list
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨ratioUnit, hratio_inj, hratio_val, emb, hemb_val, hφ_can⟩ :=
    pencil_tangent_system_of_triple hS hD_sub hD_card hx hy hz hxy hyz hzx
  let Λ : Finset Fˣ := Finset.univ \ Finset.univ.image ratioUnit
  obtain ⟨c_unit, hc_unit⟩ := tangentFunOf_eq_unit_mul hφ hφ_can
  rw [hc_unit z, hc_unit y, mul_div_mul_left _ _ c_unit.ne_zero]
  have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
  have hY_nd : Y_list.Nodup := List.nodup_cons.mpr
    ⟨fun hm ↦ hxD (Finset.mem_toList.mp hm), Finset.nodup_toList D⟩
  have hY_fin : Y_list.toFinset = insert x D := by ext w; simp [Y_list, D_list]
  have hlen_Y : Y_list.length + 2 = k := by simp [Y_list, D_list, Finset.length_toList]; omega
  have hyY : y ∈ S \ insert x D := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, fun hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hd
    · exact hxy rfl
    · exact (Finset.mem_sdiff.mp hy).2 hd⟩
  have hzY : z ∈ S \ insert x D := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hd
    · exact hzx rfl
    · exact (Finset.mem_sdiff.mp hz).2 hd⟩
  have hbasis := det_pair_cons_ne_zero hS
    (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hD_sub) hY_nd hY_fin hlen_Y hyY hzY hyz
  have hswap : vecListDet (z :: y :: Y_list) = -vecListDet (y :: z :: Y_list) := by
    simpa using vecListDet_swap_adjacent [] Y_list y z
  have hyy : vecListDet (y :: y :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
  have hzz : vecListDet (z :: z :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
  dsimp only [Y_list, D_list] at hyy hzz hswap hbasis
  have hcan_ratio : tangentFunOf (Λ.map emb) z / tangentFunOf (Λ.map emb) y =
      ∏ u ∈ Λ, (u : F) := by
    rw [tangentFunOf_apply, tangentFunOf_apply, Finset.prod_map, Finset.prod_map,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [hemb_val, pencilFunctional_some, LinearMap.sub_apply, LinearMap.smul_apply,
      vecListDetConsLinear_apply, smul_eq_mul, hyy, hzz, hswap, mul_zero, sub_zero, zero_sub]
    field_simp [hbasis]
  rw [hcan_ratio]
  have hprod_split : (∏ u ∈ Λ, u) * (∏ u ∈ Finset.univ.image ratioUnit, u) = ∏ u : Fˣ, u :=
    Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image ratioUnit))
  rw [FiniteField.prod_univ_units_id_eq_neg_one] at hprod_split
  have hΛ_units : (∏ u ∈ Λ, u) = -(∏ u ∈ Finset.univ.image ratioUnit, u)⁻¹ := by
    apply mul_right_cancel (b := ∏ u ∈ Finset.univ.image ratioUnit, u)
    rw [hprod_split, neg_mul, inv_mul_cancel]
  have hΛ_val : (∏ u ∈ Λ, (u : F)) =
      -((∏ w : ↥(S \ insert x (insert y (insert z D))), (ratioUnit w : F)))⁻¹ := by
    have hcast : ((∏ u ∈ Λ, u : Fˣ) : F) = ∏ u ∈ Λ, (u : F) := by simp
    rw [← hcast, hΛ_units, Units.val_neg, Units.val_inv_eq_inv_val,
      Finset.prod_image (fun a _ b _ h ↦ hratio_inj h)]
    simp
  rw [hΛ_val, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_bij (fun w _ ↦ w.1) (fun w _ ↦ w.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩) fun w _ ↦ ?_
  rw [hratio_val w, inv_div]

/-- **Segre's Oval Theorem**: in a `3`-dimensional vector space `V` over a finite field `F` of
odd cardinality (`Odd (Fintype.card F)`), every MDS basis set `S ⊆ V` satisfies
`#S ≤ Fintype.card F + 1`. -/
theorem IsMDSBasisSet.card_le_add_one_of_finrank_three_odd {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S : Finset V}
    (hS : IsMDSBasisSet F S) (hk : Module.finrank F V = 3) (hodd : Odd (Fintype.card F)) :
    #S ≤ Fintype.card F + 1 := by
  classical
  by_contra! hgt
  have hq_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
    Finset.exists_subset_card_eq (by omega : Fintype.card F + 2 ≤ #S)
  let bV : Module.Basis (Fin 3) F V := (Module.finBasis F V).reindex (finCongr hk)
  let S_fin : Finset (Fin 3 → F) := S₀.map bV.equivFun.toEmbedding
  have hmds : IsMDSBasisSet F S_fin := (hS.subset hS₀_sub).map_linearEquiv bV.equivFun
  have hcard : #S_fin = Fintype.card F + 2 := by rw [Finset.card_map, hS₀_card]
  obtain ⟨T₃, hT₃_sub, hT₃_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #S_fin)
  obtain ⟨x, y, z, hxy, hxz, hyz, hT₃_eq⟩ := Finset.card_eq_three.mp hT₃_card
  have hx : x ∈ S_fin \ ∅ := by rw [Finset.sdiff_empty]; exact hT₃_sub (hT₃_eq ▸ by simp)
  have hy : y ∈ S_fin \ ∅ := by rw [Finset.sdiff_empty]; exact hT₃_sub (hT₃_eq ▸ by simp)
  have hz : z ∈ S_fin \ ∅ := by rw [Finset.sdiff_empty]; exact hT₃_sub (hT₃_eq ▸ by simp)
  have hcard_tan : ∀ w ∈ S_fin \ ∅, #(canonicalTangentSystem F S_fin (insert w ∅)) = 0 := by
    intro w hw
    rw [(isTangentFunctionalSystem_canonical F S_fin (insert w ∅)).card_eq,
      card_tangentHyperplanes_fin hmds (by omega)
        (Finset.insert_subset (by simpa using hw) (Finset.empty_subset _)) (by simp)]
    omega
  have hrx := tangent_ratio_eq_neg_prod_sdiff hmds (Finset.empty_subset _) rfl
    hx hy hz hxy hyz hxz.symm (isTangentFunctionalSystem_canonical F S_fin (insert x ∅))
  have hry := tangent_ratio_eq_neg_prod_sdiff hmds (Finset.empty_subset _) rfl
    hy hz hx hyz hxz.symm hxy (isTangentFunctionalSystem_canonical F S_fin (insert y ∅))
  have hrz := tangent_ratio_eq_neg_prod_sdiff hmds (Finset.empty_subset _) rfl
    hz hx hy hxz.symm hxy hyz (isTangentFunctionalSystem_canonical F S_fin (insert z ∅))
  rw [Finset.card_eq_zero.mp (hcard_tan x hx)] at hrx
  rw [Finset.card_eq_zero.mp (hcard_tan y hy)] at hry
  rw [Finset.card_eq_zero.mp (hcard_tan z hz)] at hrz
  simp only [tangentFunOf_apply, Finset.prod_empty, div_one, Finset.toList_empty] at hrx hry hrz
  set S_star := S_fin \ insert x (insert y (insert z ∅))
  have hS_star_y : S_fin \ insert y (insert z (insert x ∅)) = S_star := by
    ext w; simp [S_star]; tauto
  have hS_star_z : S_fin \ insert z (insert x (insert y ∅)) = S_star := by
    ext w; simp [S_star]; tauto
  rw [hS_star_y] at hry
  rw [hS_star_z] at hrz
  have hmul : (1 : F) * 1 * 1 =
      -(∏ w ∈ S_star, (vecListDet [w, y, x] / vecListDet [w, z, x])) *
        -(∏ w ∈ S_star, (vecListDet [w, z, y] / vecListDet [w, x, y])) *
        -(∏ w ∈ S_star, (vecListDet [w, x, z] / vecListDet [w, y, z])) := by
    rw [← hrx, ← hry, ← hrz]
  have hprod_each : ∀ w ∈ S_star,
      (vecListDet [w, y, x] / vecListDet [w, z, x]) *
        (vecListDet [w, z, y] / vecListDet [w, x, y]) *
        (vecListDet [w, x, z] / vecListDet [w, y, z]) = -1 := by
    intro w hw
    have hw_sdiff : w ∈ S_fin \ ({x, y, z} : Finset _) := by simpa [S_star] using hw
    have hnd_each : ∀ a b : Fin 3 → F, a ∈ ({x, y, z} : Finset _) →
        b ∈ ({x, y, z} : Finset _) → a ≠ b → vecListDet [w, a, b] ≠ 0 := by
      intro a b ha hb hab
      have hnd : ([w, a, b] : List (Fin 3 → F)).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, by simpa using hab, List.nodup_singleton _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact (Finset.mem_sdiff.mp hw_sdiff).2 ha
        · exact (Finset.mem_sdiff.mp hw_sdiff).2 hb
      refine (isMDSBasisSet_fin_iff_vecListDet_ne_zero S_fin).mp hmds [w, a, b] hnd rfl ?_
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp hw_sdiff).1
      · exact hT₃_sub (hT₃_eq ▸ ha)
      · exact hT₃_sub (hT₃_eq ▸ hb)
    have hd1 := hnd_each z x (by simp) (by simp) hxz.symm
    have hd2 := hnd_each x y (by simp) (by simp) hxy
    have hd3 := hnd_each y z (by simp) (by simp) hyz
    have hsw1 : vecListDet [w, y, x] = -vecListDet [w, x, y] := by
      simpa using vecListDet_swap_adjacent [w] [] x y
    have hsw2 : vecListDet [w, z, y] = -vecListDet [w, y, z] := by
      simpa using vecListDet_swap_adjacent [w] [] y z
    have hsw3 : vecListDet [w, x, z] = -vecListDet [w, z, x] := by
      simpa using vecListDet_swap_adjacent [w] [] z x
    rw [hsw1, hsw2, hsw3]
    field_simp [hd1, hd2, hd3]
  have hS_star_card : #S_star = Fintype.card F - 1 := by
    have h3_eq : S_star = S_fin \ T₃ := by simp [S_star, hT₃_eq]
    rw [h3_eq, Finset.card_sdiff_of_subset hT₃_sub, hcard, hT₃_card]
    omega
  have heven_star : Even (#S_star) := by
    rw [hS_star_card]
    obtain ⟨m, hm⟩ := hodd
    have := Fintype.one_lt_card (α := F)
    exact ⟨m, by omega⟩
  have hcomb : (∏ w ∈ S_star, (vecListDet [w, y, x] / vecListDet [w, z, x])) *
      (∏ w ∈ S_star, (vecListDet [w, z, y] / vecListDet [w, x, y])) *
      (∏ w ∈ S_star, (vecListDet [w, x, z] / vecListDet [w, y, z])) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl hprod_each, Finset.prod_const, heven_star.neg_one_pow]
  rw [neg_mul_neg, mul_neg, hcomb] at hmul
  have hchar_ne_2 : ringChar F ≠ 2 := by
    intro h2
    have : CharP F 2 := h2 ▸ ringChar.of_eq rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨d, _, hcard_F⟩ := FiniteField.card F 2
    have heven_F : Even (Fintype.card F) := by
      rw [hcard_F]
      rcases Nat.exists_eq_succ_of_ne_zero d.ne_zero with ⟨d', hd'⟩
      rw [hd']
      exact ⟨2 ^ d', by rw [Nat.pow_succ]; omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven_F
  exact (Ring.neg_one_ne_one_of_char_ne_two hchar_ne_2).symm (by simpa using hmul)

private lemma neg_one_pow_sdiff_eq_tangent_parity (F : Type*) [Field F] [Fintype F]
    {k s_card : ℕ} (hk_le : k ≤ s_card) (hupper : s_card ≤ Fintype.card F + k - 1) :
    (-1 : F) ^ (s_card - k + 1) = (-1 : F) ^ (Fintype.card F + k - 1 - s_card + 1) := by
  by_cases hchar2 : ringChar F = 2
  · have : CharP F 2 := hchar2 ▸ ringChar.of_eq rfl
    rw [CharTwo.neg_one_eq_one]
    simp
  · obtain ⟨p, hchar⟩ := CharP.exists F
    have hp : p.Prime := CharP.char_is_prime F p
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d, _, hcard_F⟩ := FiniteField.card F p
    have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left fun h2 ↦
      hchar2 (by rw [ringChar.eq F p]; exact h2)
    have hq_odd : Odd (Fintype.card F) := by rw [hcard_F]; exact hp_odd.pow
    obtain ⟨m, hm⟩ := hq_odd
    have hsum_even : Even ((s_card - k + 1) + (Fintype.card F + k - 1 - s_card + 1)) :=
      ⟨m + 1, by omega⟩
    have hmul_one : (-1 : F) ^ (s_card - k + 1) *
        (-1 : F) ^ (Fintype.card F + k - 1 - s_card + 1) = 1 := by
      rw [← pow_add, hsum_even.neg_one_pow]
    have hsq : (-1 : F) ^ (Fintype.card F + k - 1 - s_card + 1) *
        (-1 : F) ^ (Fintype.card F + k - 1 - s_card + 1) = 1 := by
      rw [← mul_pow]; simp
    exact mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (hmul_one.trans hsq.symm)

private lemma segre_lemma_fin {k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S D : Finset (Fin k → F)} (hS : IsMDSBasisSet F S) (hk_le : k ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + k - 1 - #S)
    (hD_sub : D ⊆ S) (hD_card : #D + 3 = k)
    {Φ : Finset (Fin k → F) → Finset (Module.Dual F (Fin k → F))}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = k → IsTangentFunctionalSystem F S Y (Φ Y))
    {x y z : Fin k → F} (hx : x ∈ S \ D) (hy : y ∈ S \ D) (hz : z ∈ S \ D) :
    let t := Fintype.card F + k - 1 - #S
    tangentFunOf (Φ (insert x D)) y * tangentFunOf (Φ (insert y D)) z *
        tangentFunOf (Φ (insert z D)) x =
      (-1 : F) ^ (t + 1) * tangentFunOf (Φ (insert x D)) z *
        tangentFunOf (Φ (insert y D)) x * tangentFunOf (Φ (insert z D)) y := by
  intro t
  have hsys : ∀ w ∈ S \ D, IsTangentFunctionalSystem F S (insert w D) (Φ (insert w D)) := by
    intro w hw
    refine hΦ (insert w D) (Finset.insert_subset (Finset.mem_sdiff.mp hw).1 hD_sub) ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2]
    omega
  have hne_sys : ∀ w ∈ S \ D, (Φ (insert w D)).Nonempty := by
    intro w hw
    apply Finset.card_pos.mp
    rw [(hsys w hw).card_eq, card_tangentHyperplanes_fin hS hk_le
      (Finset.insert_subset (Finset.mem_sdiff.mp hw).1 hD_sub)
      (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2]; omega)]
    exact ht_pos
  by_cases hxy : x = y
  · subst y
    have h0 := tangentFunOf_eq_zero_of_mem (hsys x hx) (hne_sys x hx)
      (Finset.mem_insert_self x D)
    rw [h0]; ring
  · by_cases hyz : y = z
    · subst z
      have h0 := tangentFunOf_eq_zero_of_mem (hsys y hy) (hne_sys y hy)
        (Finset.mem_insert_self y D)
      rw [h0]; ring
    · by_cases hzx : z = x
      · subst z
        have h0 := tangentFunOf_eq_zero_of_mem (hsys x hx) (hne_sys x hx)
          (Finset.mem_insert_self x D)
        rw [h0]; ring
      · have hrx := tangent_ratio_eq_neg_prod_sdiff hS hD_sub hD_card hx hy hz
          hxy hyz hzx (hsys x hx)
        have hry := tangent_ratio_eq_neg_prod_sdiff hS hD_sub hD_card hy hz hx
          hyz hzx hxy (hsys y hy)
        have hrz := tangent_ratio_eq_neg_prod_sdiff hS hD_sub hD_card hz hx hy
          hzx hxy hyz (hsys z hz)
        set D_list := D.toList
        set S_star := S \ insert x (insert y (insert z D))
        have hS_star_y : S \ insert y (insert z (insert x D)) = S_star := by
          ext w; simp [S_star]; tauto
        have hS_star_z : S \ insert z (insert x (insert y D)) = S_star := by
          ext w; simp [S_star]; tauto
        rw [hS_star_y] at hry
        rw [hS_star_z] at hrz
        have hprod_each : ∀ w ∈ S_star,
            (vecListDet (w :: y :: x :: D_list) / vecListDet (w :: z :: x :: D_list)) *
              (vecListDet (w :: z :: y :: D_list) / vecListDet (w :: x :: y :: D_list)) *
              (vecListDet (w :: x :: z :: D_list) / vecListDet (w :: y :: z :: D_list)) = -1 := by
          intro w hw
          obtain ⟨hwS, hwnot⟩ := Finset.mem_sdiff.mp hw
          have hnd_each : ∀ a b : Fin k → F, a ∈ ({x, y, z} : Finset _) →
              b ∈ ({x, y, z} : Finset _) → a ≠ b → vecListDet (w :: a :: b :: D_list) ≠ 0 := by
            intro a b ha hb hab
            have hmem_sdiff : ∀ v ∈ ({x, y, z} : Finset _), v ∈ S \ D := by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl <;> assumption
            have hbD : b ∉ D := (Finset.mem_sdiff.mp (hmem_sdiff b hb)).2
            have hbS : b ∈ S := (Finset.mem_sdiff.mp (hmem_sdiff b hb)).1
            have haS : a ∈ S \ insert b D := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp (hmem_sdiff a ha)).1, fun hm ↦ by
                rcases Finset.mem_insert.mp hm with rfl | haD
                · exact hab rfl
                · exact (Finset.mem_sdiff.mp (hmem_sdiff a ha)).2 haD⟩
            have hw_sub : w ∈ S \ insert b D := Finset.mem_sdiff.mpr ⟨hwS, fun hm ↦ hwnot (by
              rcases Finset.mem_insert.mp hm with rfl | hwD
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl | rfl <;> simp
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem hwD)))⟩
            have hwa : w ≠ a := fun h ↦ hwnot (by
              subst w
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl <;> simp)
            exact det_pair_cons_ne_zero hS (Finset.insert_subset hbS hD_sub)
              (List.nodup_cons.mpr ⟨fun hm ↦ hbD (Finset.mem_toList.mp hm), Finset.nodup_toList D⟩)
              (by ext u; simp)
              (by simp [Finset.length_toList]; omega) hw_sub haS hwa
          have hd1 := hnd_each z x (by simp) (by simp) hzx
          have hd2 := hnd_each x y (by simp) (by simp) hxy
          have hd3 := hnd_each y z (by simp) (by simp) hyz
          have hsw1 : vecListDet (w :: y :: x :: D_list) =
              -vecListDet (w :: x :: y :: D_list) := by
            simpa using vecListDet_swap_adjacent [w] D_list x y
          have hsw2 : vecListDet (w :: z :: y :: D_list) =
              -vecListDet (w :: y :: z :: D_list) := by
            simpa using vecListDet_swap_adjacent [w] D_list y z
          have hsw3 : vecListDet (w :: x :: z :: D_list) =
              -vecListDet (w :: z :: x :: D_list) := by
            simpa using vecListDet_swap_adjacent [w] D_list z x
          rw [hsw1, hsw2, hsw3]
          field_simp [hd1, hd2, hd3]
        have hT₃_sub : insert x (insert y (insert z D)) ⊆ S :=
          Finset.insert_subset (Finset.mem_sdiff.mp hx).1
            (Finset.insert_subset (Finset.mem_sdiff.mp hy).1
              (Finset.insert_subset (Finset.mem_sdiff.mp hz).1 hD_sub))
        have hT₃_card : #(insert x (insert y (insert z D))) = k := by
          rw [Finset.card_insert_of_notMem (by
              simp [hxy, Ne.symm hzx, (Finset.mem_sdiff.mp hx).2]),
            Finset.card_insert_of_notMem (by
              simp [hyz, (Finset.mem_sdiff.mp hy).2]),
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz).2]
          omega
        have hS_star_card : #S_star = #S - k := by
          dsimp [S_star]
          rw [Finset.card_sdiff_of_subset hT₃_sub, hT₃_card]
        have hratio_prod :
            (tangentFunOf (Φ (insert x D)) z / tangentFunOf (Φ (insert x D)) y) *
              (tangentFunOf (Φ (insert y D)) x / tangentFunOf (Φ (insert y D)) z) *
              (tangentFunOf (Φ (insert z D)) y / tangentFunOf (Φ (insert z D)) x) =
              (-1 : F) ^ (t + 1) := by
          rw [hrx, hry, hrz, neg_mul_neg, mul_neg, ← Finset.prod_mul_distrib,
            ← Finset.prod_mul_distrib, Finset.prod_congr rfl hprod_each, Finset.prod_const,
            hS_star_card]
          have hneg : -((-1 : F) ^ (#S - k)) = (-1 : F) ^ (#S - k + 1) := by
            rw [pow_succ]; ring
          rw [hneg, neg_one_pow_sdiff_eq_tangent_parity F hk_le (by omega)]
        have hy_ne := tangentFunOf_ne_zero_of_mem_sdiff (hsys x hx) (Finset.mem_sdiff.mp hy).1
          (by simp [Ne.symm hxy, (Finset.mem_sdiff.mp hy).2])
        have hz_ne := tangentFunOf_ne_zero_of_mem_sdiff (hsys y hy) (Finset.mem_sdiff.mp hz).1
          (by simp [Ne.symm hyz, (Finset.mem_sdiff.mp hz).2])
        have hx_ne := tangentFunOf_ne_zero_of_mem_sdiff (hsys z hz) (Finset.mem_sdiff.mp hx).1
          (by simp [Ne.symm hzx, (Finset.mem_sdiff.mp hx).2])
        field_simp [hy_ne, hz_ne, hx_ne] at hratio_prod
        have hsq : (-1 : F) ^ (t + 1) * (-1 : F) ^ (t + 1) = 1 := by rw [← mul_pow]; simp
        calc tangentFunOf (Φ (insert x D)) y * tangentFunOf (Φ (insert y D)) z *
              tangentFunOf (Φ (insert z D)) x
            = tangentFunOf (Φ (insert x D)) y * tangentFunOf (Φ (insert y D)) z *
                tangentFunOf (Φ (insert z D)) x * ((-1 : F) ^ (t + 1) * (-1 : F) ^ (t + 1)) := by
              rw [hsq, mul_one]
          _ = (-1 : F) ^ (t + 1) * (tangentFunOf (Φ (insert x D)) y *
                tangentFunOf (Φ (insert y D)) z * tangentFunOf (Φ (insert z D)) x *
                (-1 : F) ^ (t + 1)) := by ring
          _ = (-1 : F) ^ (t + 1) * (tangentFunOf (Φ (insert x D)) z *
                tangentFunOf (Φ (insert y D)) x * tangentFunOf (Φ (insert z D)) y) := by
              rw [← hratio_prod]
          _ = (-1 : F) ^ (t + 1) * tangentFunOf (Φ (insert x D)) z *
                tangentFunOf (Φ (insert y D)) x * tangentFunOf (Φ (insert z D)) y := by ring

/-- **Coordinate-free Segre's Lemma of Tangents**: let `S ⊆ V` be an MDS basis set in a
`k`-dimensional vector space `V` over a finite field `F` (`|F| = q`) with `k ≤ #S` and
`t = q + k - 1 - #S ≥ 1`, let `D ⊆ S` have cardinality `k - 3`, and let `Φ` assign a tangent
functional system `Φ Y` to every `(k - 2)`-subset `Y ⊆ S`. Then for all `x, y, z ∈ S \ D`,
`T_{D ∪ {x}}(y) T_{D ∪ {y}}(z) T_{D ∪ {z}}(x) =`
`(-1)^(t + 1) T_{D ∪ {x}}(z) T_{D ∪ {y}}(x) T_{D ∪ {z}}(y)`. -/
theorem segre_lemma_of_tangents {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    (hD_sub : D ⊆ S) (hD_card : #D + 3 = Module.finrank F V)
    {Φ : Finset V → Finset (Module.Dual F V)}
    (hΦ : ∀ Y ⊆ S, #Y + 2 = Module.finrank F V → IsTangentFunctionalSystem F S Y (Φ Y))
    {x y z : V} (hx : x ∈ S \ D) (hy : y ∈ S \ D) (hz : z ∈ S \ D) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    tangentFunOf (Φ (insert x D)) y * tangentFunOf (Φ (insert y D)) z *
        tangentFunOf (Φ (insert z D)) x =
      (-1 : F) ^ (t + 1) * tangentFunOf (Φ (insert x D)) z *
        tangentFunOf (Φ (insert y D)) x * tangentFunOf (Φ (insert z D)) y := by
  classical
  dsimp only
  set k := Module.finrank F V
  let bV : Module.Basis (Fin k) F V := Module.finBasis F V
  let e := bV.equivFun
  let S' := S.map e.toEmbedding
  let D' := D.map e.toEmbedding
  let embDual : Module.Dual F V ↪ Module.Dual F (Fin k → F) :=
    ⟨fun α ↦ α.comp (e.symm : (Fin k → F) →ₗ[F] V), fun α₁ α₂ h ↦
      LinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun h (e v)⟩
  let Φ' : Finset (Fin k → F) → Finset (Module.Dual F (Fin k → F)) :=
    fun Y' ↦ (Φ (Y'.map e.symm.toEmbedding)).map embDual
  have hmap_inv : ∀ T : Finset V, (T.map e.toEmbedding).map e.symm.toEmbedding = T := by
    intro T
    ext v
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨v', hv', rfl⟩, rfl⟩
      simpa using hv'
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, by simp⟩
  have hΦ' : ∀ Y' ⊆ S', #Y' + 2 = k → IsTangentFunctionalSystem F S' Y' (Φ' Y') := by
    intro Y' hY' hY'_card
    have hsub : Y'.map e.symm.toEmbedding ⊆ S := by
      calc Y'.map e.symm.toEmbedding ⊆ S'.map e.symm.toEmbedding := Finset.map_subset_map.mpr hY'
        _ = S := hmap_inv S
    have hsys := hΦ (Y'.map e.symm.toEmbedding) hsub (by simpa using hY'_card)
    have hS'' : S = S'.map e.symm.toEmbedding := (hmap_inv S).symm
    have hsys' : IsTangentFunctionalSystem F (S'.map e.symm.toEmbedding)
        (Y'.map e.symm.toEmbedding) (Φ (Y'.map e.symm.toEmbedding)) := hS'' ▸ hsys
    exact hsys'.map_linearEquiv e.symm
  have heval : ∀ w ∈ S \ D, ∀ u : V,
      tangentFunOf (Φ' (insert (e w) D')) (e u) = tangentFunOf (Φ (insert w D)) u := by
    intro w _ u
    have hmap_ins : (insert (e w) D').map e.symm.toEmbedding = insert w D := by
      rw [Finset.map_insert]
      congr 1
      · simp
      · exact hmap_inv D
    dsimp only [Φ']
    rw [hmap_ins, tangentFunOf_apply, tangentFunOf_apply, Finset.prod_map]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    change α (e.symm (e u)) = α u
    rw [e.symm_apply_apply]
  have hx' : e x ∈ S' \ D' := by
    simp only [S', D', Finset.mem_sdiff, Finset.mem_map_equiv]
    simpa using hx
  have hy' : e y ∈ S' \ D' := by
    simp only [S', D', Finset.mem_sdiff, Finset.mem_map_equiv]
    simpa using hy
  have hz' : e z ∈ S' \ D' := by
    simp only [S', D', Finset.mem_sdiff, Finset.mem_map_equiv]
    simpa using hz
  have hfin := segre_lemma_fin (hS.map_linearEquiv e) (by simpa [S'] using hk_le)
    (by simpa [S'] using ht_pos) (Finset.map_subset_map.mpr hD_sub)
    (by simpa [D'] using hD_card) hΦ' hx' hy' hz'
  dsimp only at hfin
  have hcard_S' : #S' = #S := Finset.card_map _
  rw [hcard_S', heval x hx, heval y hy, heval z hz, heval x hx, heval y hy, heval z hz] at hfin
  exact hfin

/-- Specialization of `segre_lemma_of_tangents` to the canonical `tangentFun F S`. -/
theorem segre_lemma_of_tangents_canonical {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq V]
    {S D : Finset V} (hS : IsMDSBasisSet F S) (hk_le : Module.finrank F V ≤ #S)
    (ht_pos : 1 ≤ Fintype.card F + Module.finrank F V - 1 - #S)
    (hD_sub : D ⊆ S) (hD_card : #D + 3 = Module.finrank F V)
    {x y z : V} (hx : x ∈ S \ D) (hy : y ∈ S \ D) (hz : z ∈ S \ D) :
    let t := Fintype.card F + Module.finrank F V - 1 - #S
    tangentFun F S (insert x D) y * tangentFun F S (insert y D) z *
        tangentFun F S (insert z D) x =
      (-1 : F) ^ (t + 1) * tangentFun F S (insert x D) z *
        tangentFun F S (insert y D) x * tangentFun F S (insert z D) y := by
  simp only [tangentFun_def]
  exact segre_lemma_of_tangents hS hk_le ht_pos hD_sub hD_card
    (fun Y _ _ ↦ isTangentFunctionalSystem_canonical F S Y) hx hy hz

end PencilAndSegre

/-! ### 4. Lagrange interpolation vanishing of the tangent function -/

section TangentInterpolation

private lemma exists_tangent_complement_basis {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {S Y : Finset (Fin k → F)} {Y_list : List (Fin k → F)}
    (hS : IsMDSBasisSet F S) (hk_le : k ≤ #S) (hY_sub : Y ⊆ S)
    (hY_nd : Y_list.Nodup) (hY_fin : Y_list.toFinset = Y) (hlen_Y : Y_list.length + 2 = k)
    {α₀ : Module.Dual F (Fin k → F)} (hα₀_tan : IsTangentHyperplane F S Y (LinearMap.ker α₀)) :
    ∃ v u : Fin k → F,
      α₀ v = 1 ∧ α₀ u = 0 ∧ vecListDet (v :: u :: Y_list) ≠ 0 := by
  have hY_card : #Y = k - 2 := by
    rw [← hY_fin, List.toFinset_card_of_nodup hY_nd]
    omega
  have hY_li : LinearIndependent F (Subtype.val : ↥Y → (Fin k → F)) :=
    hS.linearIndepOn_of_card_le hY_sub (by rw [Module.finrank_fin_fun]; omega)
      (by rwa [Module.finrank_fin_fun])
  have hspan_Y_dim : Module.finrank F (Submodule.span F (Y : Set (Fin k → F))) = k - 2 := by
    have hrng : (Set.range (Subtype.val : ↥Y → (Fin k → F))) = (Y : Set _) := by simp
    rw [← hrng, finrank_span_eq_card hY_li, Fintype.card_coe Y, hY_card]
  have hH_dim : Module.finrank F (LinearMap.ker α₀) + 1 = k := by
    have := ((isTangentHyperplane_def _ _ _ _).mp hα₀_tan).1
    rwa [Module.finrank_fin_fun] at this
  have hnot_le : ¬ (LinearMap.ker α₀ ≤ Submodule.span F (Y : Set (Fin k → F))) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨u, hu_ker, hu_not_Y⟩ := Set.not_subset.mp hnot_le
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    rw [h0, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at hH_dim
    omega
  obtain ⟨v₀, hv₀⟩ : ∃ w, α₀ w ≠ 0 := by
    by_contra! hall
    exact hα₀_ne (LinearMap.ext hall)
  let v : Fin k → F := (α₀ v₀)⁻¹ • v₀
  have hv_one : α₀ v = 1 := by simp [v, inv_mul_cancel₀ hv₀]
  refine ⟨v, u, hv_one, hu_ker, ?_⟩
  have hlen : (v :: u :: Y_list).length = k := by simp [hlen_Y]
  rw [vecListDet_ne_zero_iff_linearIndependent hlen,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  have hrng_eq : (Set.range fun i : Fin k ↦ (v :: u :: Y_list).get (i.cast hlen.symm)) =
      insert v (insert u (Y : Set (Fin k → F))) := by
    ext w
    simp only [Set.mem_range, List.get_eq_getElem, Fin.val_cast, Set.mem_insert_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨⟨_ | _ | m, hm⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hY_fin ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
    · rintro (rfl | rfl | hwY)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · have hwL : w ∈ Y_list := List.mem_toFinset.mp (hY_fin.symm ▸ hwY)
        exact ⟨⟨Y_list.idxOf w + 2, by
          have := List.idxOf_lt_length_iff.mpr hwL; omega⟩,
          by simp [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hwL)]⟩
  rw [hrng_eq]
  have huY_li : LinearIndepOn F id (insert u (Y : Set (Fin k → F))) :=
    (linearIndepOn_insert (fun huY ↦ hu_not_Y (Submodule.subset_span huY))).mpr
      ⟨hY_li, by simpa using hu_not_Y⟩
  have hv_not_span : v ∉ Submodule.span F (insert u (Y : Set (Fin k → F))) := by
    intro hv_mem
    have hsub_ker : Submodule.span F (insert u (Y : Set (Fin k → F))) ≤ LinearMap.ker α₀ := by
      rw [Submodule.span_le]
      rintro w (rfl | hwY)
      · exact hu_ker
      · exact ((isTangentHyperplane_def _ _ _ _).mp hα₀_tan).2.1 hwY
    have : α₀ v = 0 := hsub_ker hv_mem
    rw [hv_one] at this
    exact one_ne_zero this
  have hvuY_li : LinearIndepOn F id (insert v (insert u (Y : Set (Fin k → F)))) :=
    (linearIndepOn_insert (fun hvu ↦ hv_not_span (Submodule.subset_span hvu))).mpr
      ⟨huY_li, by simpa using hv_not_span⟩
  have hu_not_fin : u ∉ Y := fun hm ↦ hu_not_Y (Submodule.subset_span hm)
  have hv_not_fin : v ∉ insert u Y := fun hm ↦
    hv_not_span (Submodule.subset_span (by simpa using hm))
  have hcoe_fin : (insert v (insert u (Y : Set (Fin k → F)))) =
      ((insert v (insert u Y) : Finset (Fin k → F)) : Set _) := by simp
  rw [hcoe_fin] at hvuY_li ⊢
  have hcoe_li : LinearIndependent F (Subtype.val : ↥(insert v (insert u Y)) → (Fin k → F)) :=
    hvuY_li
  have hrng2 : (Set.range (Subtype.val : ↥(insert v (insert u Y)) → (Fin k → F))) =
      ((insert v (insert u Y) : Finset _) : Set _) := Subtype.range_coe
  rw [← hrng2, finrank_span_eq_card hcoe_li, Fintype.card_coe,
    Finset.card_insert_of_notMem hv_not_fin, Finset.card_insert_of_notMem hu_not_fin]
  omega

private lemma exists_quotient_coords_det_formula {k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {S Y : Finset (Fin k → F)} {Y_list : List (Fin k → F)}
    (hS : IsMDSBasisSet F S) (hk_le : k ≤ #S) (hY_sub : Y ⊆ S)
    (hY_nd : Y_list.Nodup) (hY_fin : Y_list.toFinset = Y) (hlen_Y : Y_list.length + 2 = k)
    {α₀ : Module.Dual F (Fin k → F)} (hα₀_tan : IsTangentHyperplane F S Y (LinearMap.ker α₀)) :
    ∃ (v u : Fin k → F) (yCoord : (Fin k → F) →ₗ[F] F),
      vecListDet (v :: u :: Y_list) ≠ 0 ∧
      (∀ w : Fin k → F, w - α₀ w • v - yCoord w • u ∈ Submodule.span F (Y : Set (Fin k → F))) ∧
      (∀ z a : Fin k → F, vecListDet (z :: a :: Y_list) =
        vecListDet (v :: u :: Y_list) * (α₀ z * yCoord a - yCoord z * α₀ a)) := by
  obtain ⟨v, u, hv_one, hu_zero, hΔ₀⟩ :=
    exists_tangent_complement_basis hS hk_le hY_sub hY_nd hY_fin hlen_Y hα₀_tan
  set Δ₀ := vecListDet (v :: u :: Y_list)
  have hlen_basis : (v :: u :: Y_list).length = k := by simp [hlen_Y]
  let b : Fin k → (Fin k → F) := fun r ↦ (v :: u :: Y_list)[r.1]'(by rw [hlen_basis]; exact r.2)
  have hli_b : LinearIndependent F b := by
    have hb_eq : b = fun i : Fin k ↦ (v :: u :: Y_list).get (i.cast hlen_basis.symm) := rfl
    rw [hb_eq]
    exact (vecListDet_ne_zero_iff_linearIndependent hlen_basis).mp hΔ₀
  have hspan_b : Submodule.span F (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli_b, Fintype.card_fin, Module.finrank_fin_fun]
  let yCoord : (Fin k → F) →ₗ[F] F := (-Δ₀⁻¹) • vecListDetConsLinear (v :: Y_list)
  have hdecomp : ∀ w : Fin k → F,
      w - α₀ w • v - yCoord w • u ∈ Submodule.span F (Y : Set (Fin k → F)) := by
    have hswap : vecListDet (u :: v :: Y_list) = -Δ₀ := by
      simpa [Δ₀] using vecListDet_swap_adjacent [] Y_list v u
    have hvv : vecListDet (v :: v :: Y_list) = 0 := vecListDet_eq_zero_of_not_nodup (by simp)
    let S_Y := Submodule.span F (Y : Set (Fin k → F))
    let qMap : (Fin k → F) →ₗ[F] (Fin k → F) ⧸ S_Y :=
      S_Y.mkQ.comp (LinearMap.id - α₀.smulRight v - yCoord.smulRight u)
    suffices hq0 : ∀ w, qMap w = 0 from
      fun w ↦ (Submodule.Quotient.mk_eq_zero S_Y).mp (hq0 w)
    intro w
    have hw_mem : w ∈ Submodule.span F (Set.range b) := hspan_b.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ ↦ qMap z = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun c _ _ h1 ↦ by simp [h1]) hw_mem
    rintro _ ⟨⟨_ | _ | m, hm⟩, rfl⟩
    · simp [qMap, b, yCoord, hv_one, hvv]
    · have hy_u : yCoord u = 1 := by
        simp only [yCoord, LinearMap.smul_apply, vecListDetConsLinear_apply, smul_eq_mul, hswap]
        field_simp [hΔ₀]
      simp [qMap, b, hu_zero, hy_u]
    · set ym := Y_list[m]'(by simp at hlen_basis; omega)
      have hym_Y : ym ∈ Y := hY_fin ▸ List.mem_toFinset.mpr (List.getElem_mem _)
      have hx_ym : α₀ ym = 0 := ((isTangentHyperplane_def _ _ _ _).mp hα₀_tan).2.1 hym_Y
      have hy_ym : yCoord ym = 0 := by
        have hd0 : vecListDet (ym :: v :: Y_list) = 0 :=
          vecListDet_eq_zero_of_not_nodup fun h ↦
            (List.nodup_cons.mp h).1 (List.mem_cons_of_mem v (List.getElem_mem _))
        simp [yCoord, hd0]
      have hmk0 : S_Y.mkQ ym = 0 :=
        (Submodule.Quotient.mk_eq_zero S_Y).mpr (Submodule.subset_span hym_Y)
      simp [qMap, b, ym, hx_ym, hy_ym, hmk0]
  refine ⟨v, u, yCoord, hΔ₀, hdecomp, fun z a ↦ ?_⟩
  have hvan_Y : ∀ w ∈ Submodule.span F (Y : Set (Fin k → F)), ∀ tail : Fin k → F,
      vecListDet (w :: tail :: Y_list) = 0 := fun w hw tail ↦ by
    rw [← vecListDetConsLinear_apply]
    refine Submodule.span_induction (p := fun r _ ↦ vecListDetConsLinear (tail :: Y_list) r = 0)
      (fun y hy ↦ by
        rw [vecListDetConsLinear_apply]
        exact vecListDet_eq_zero_of_not_nodup fun h ↦
          (List.nodup_cons.mp h).1 (List.mem_cons_of_mem tail
            (List.mem_toFinset.mp (hY_fin.symm ▸ hy))))
      (by rw [map_zero]) (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hw
  set rz := z - α₀ z • v - yCoord z • u
  set ra := a - α₀ a • v - yCoord a • u
  have hz_eq : z = (α₀ z • v + yCoord z • u) + rz := by dsimp only [rz]; abel
  have ha_eq : a = (α₀ a • v + yCoord a • u) + ra := by dsimp only [ra]; abel
  have step1 : vecListDet (z :: a :: Y_list) =
      vecListDet ((α₀ z • v + yCoord z • u) :: a :: Y_list) := by
    conv_lhs => rw [hz_eq, ← vecListDetConsLinear_apply, map_add]
    have hr0 : vecListDetConsLinear (a :: Y_list) rz = 0 := by
      rw [vecListDetConsLinear_apply]
      exact hvan_Y rz (hdecomp z) a
    rw [hr0, add_zero, vecListDetConsLinear_apply]
  have step2 : vecListDet ((α₀ z • v + yCoord z • u) :: a :: Y_list) =
      vecListDet ((α₀ z • v + yCoord z • u) :: (α₀ a • v + yCoord a • u) :: Y_list) := by
    have hsw : vecListDet ((α₀ z • v + yCoord z • u) :: a :: Y_list) =
        -vecListDet (a :: (α₀ z • v + yCoord z • u) :: Y_list) := by
      simpa using vecListDet_swap_adjacent [] Y_list a (α₀ z • v + yCoord z • u)
    conv_lhs => rw [hsw, ha_eq, ← vecListDetConsLinear_apply, map_add]
    have hr0 : vecListDetConsLinear ((α₀ z • v + yCoord z • u) :: Y_list) ra = 0 := by
      rw [vecListDetConsLinear_apply]
      exact hvan_Y ra (hdecomp a) _
    rw [hr0, add_zero, vecListDetConsLinear_apply]
    have hsw2 : vecListDet ((α₀ a • v + yCoord a • u) :: (α₀ z • v + yCoord z • u) :: Y_list) =
        -vecListDet ((α₀ z • v + yCoord z • u) :: (α₀ a • v + yCoord a • u) :: Y_list) := by
      simpa using vecListDet_swap_adjacent [] Y_list
        (α₀ z • v + yCoord z • u) (α₀ a • v + yCoord a • u)
    rw [hsw2, neg_neg]
  rw [step1, step2, ← vecListDetConsLinear_apply, map_add, map_smul, map_smul,
    vecListDetConsLinear_apply, vecListDetConsLinear_apply, smul_eq_mul, smul_eq_mul,
    show vecListDet (v :: (α₀ a • v + yCoord a • u) :: Y_list) =
      -vecListDet ((α₀ a • v + yCoord a • u) :: v :: Y_list) from by
        simpa using vecListDet_swap_adjacent [] Y_list (α₀ a • v + yCoord a • u) v,
    show vecListDet (u :: (α₀ a • v + yCoord a • u) :: Y_list) =
      -vecListDet ((α₀ a • v + yCoord a • u) :: u :: Y_list) from by
        simpa using vecListDet_swap_adjacent [] Y_list (α₀ a • v + yCoord a • u) u,
    ← vecListDetConsLinear_apply (v :: Y_list), ← vecListDetConsLinear_apply (u :: Y_list),
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [vecListDetConsLinear_apply, smul_eq_mul,
    vecListDet_eq_zero_of_not_nodup (by simp : ¬ (v :: v :: Y_list).Nodup),
    vecListDet_eq_zero_of_not_nodup (by simp : ¬ (u :: u :: Y_list).Nodup),
    show vecListDet (u :: v :: Y_list) = -vecListDet (v :: u :: Y_list) from by
      simpa using vecListDet_swap_adjacent ([] : List (Fin k → F)) Y_list v u]
  ring

private lemma degree_prod_linear_le {F α : Type*} [Field F] (s : Finset α) (a b : α → F) :
    (∏ i ∈ s, (C (a i) + C (b i) * X)).degree ≤ (#s : WithBot ℕ) := by
  refine le_trans (Polynomial.degree_prod_le s _)
    (le_trans (Finset.sum_le_sum (g := fun _ ↦ (1 : WithBot ℕ)) fun i _ ↦ ?_) ?_)
  · refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
    · refine le_trans (Polynomial.degree_mul_le _ _) ?_
      simpa using add_le_add (Polynomial.degree_C_le (a := b i)) (Polynomial.degree_X_le (R := F))
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_rfl

/-- **Lagrange interpolation vanishing of the tangent function**: for an MDS basis set
`S ⊆ Fin k → F` (`|F| = q`), `t = q + k - 1 - #S ≥ 1`, disjoint subsets `Y, E ⊆ S` with
`#Y + 2 = k` and `#E = t + 2`, any ordering `Y_list` of `Y`, and any tangent functional system `φ`
for `(S, Y)`,
`∑ a ∈ E, tangentFunOf φ a * ∏ z ∈ E.erase a, (vecListDet (z :: a :: Y_list))⁻¹ = 0`. -/
theorem sum_tangentFunOf_mul_prod_vecListDet_inv_eq_zero {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {S Y E : Finset (Fin k → F)} (hS : IsMDSBasisSet F S)
    (ht_pos : 1 ≤ Fintype.card F + k - 1 - #S)
    (hY_sub : Y ⊆ S) (hE_sub : E ⊆ S) (hdisj : Disjoint Y E)
    (hY_card : #Y + 2 = k)
    (hE_card : #E = Fintype.card F + k - 1 - #S + 2)
    {Y_list : List (Fin k → F)} (hY_nd : Y_list.Nodup) (hY_fin : Y_list.toFinset = Y)
    {φ : Finset (Module.Dual F (Fin k → F))} (hφ : IsTangentFunctionalSystem F S Y φ) :
    (∑ a ∈ E, tangentFunOf φ a *
        ∏ z ∈ E.erase a, (vecListDet (z :: a :: Y_list))⁻¹) = 0 := by
  set t := Fintype.card F + k - 1 - #S
  have hk_le : k ≤ #S := by
    have hYE : #(Y ∪ E) ≤ #S := Finset.card_le_card (Finset.union_subset hY_sub hE_sub)
    rw [Finset.card_union_of_disjoint hdisj] at hYE
    omega
  have hlen_Y : Y_list.length + 2 = k := by
    rw [← List.toFinset_card_of_nodup hY_nd, hY_fin, hY_card]
  have hφ_card : #φ = t := by
    rw [hφ.card_eq, card_tangentHyperplanes_fin hS hk_le hY_sub hY_card]
  obtain ⟨α₀, hα₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < #φ)
  have hα₀_tan : IsTangentHyperplane F S Y (LinearMap.ker α₀) :=
    ((isTangentFunctionalSystem_def _ _ _ _).mp hφ).2.mapsTo hα₀_mem
  obtain ⟨v, u, yCoord, hΔ₀, hdecomp, hdet_raw⟩ :=
    exists_quotient_coords_det_formula hS hk_le hY_sub hY_nd hY_fin hlen_Y hα₀_tan
  set Δ₀ := vecListDet (v :: u :: Y_list)
  let xCoord : (Fin k → F) →ₗ[F] F := α₀
  have hx_ne : ∀ a ∈ E, xCoord a ≠ 0 := by
    intro a haE h0
    have haY : a ∈ Y := ((isTangentHyperplane_def _ _ _ _).mp hα₀_tan).2.2 a (hE_sub haE) h0
    exact Finset.disjoint_left.mp hdisj haY haE
  let ξ : ↥E → F := fun a ↦ yCoord a.1 / xCoord a.1
  have hdet_formula : ∀ z a : ↥E,
      vecListDet (z.1 :: a.1 :: Y_list) =
        Δ₀ * xCoord z.1 * xCoord a.1 * (ξ a - ξ z) := by
    intro z a
    have hxz := hx_ne z.1 z.2
    have hxa := hx_ne a.1 a.2
    calc vecListDet (z.1 :: a.1 :: Y_list)
        = Δ₀ * (xCoord z.1 * yCoord a.1 - yCoord z.1 * xCoord a.1) := hdet_raw z.1 a.1
      _ = Δ₀ * (xCoord z.1 * (xCoord a.1 * (yCoord a.1 / xCoord a.1)) -
            xCoord a.1 * (xCoord z.1 * (yCoord z.1 / xCoord z.1))) := by
          rw [mul_div_cancel₀ _ hxa, mul_div_cancel₀ _ hxz]
          ring
      _ = Δ₀ * xCoord z.1 * xCoord a.1 * (ξ a - ξ z) := by
          dsimp [ξ]
          ring
  have hξ_inj : Function.Injective ξ := by
    intro a z heq
    by_contra haz
    have haz_val : a.1 ≠ z.1 := fun h ↦ haz (Subtype.ext h)
    have haSY : a.1 ∈ S \ Y := Finset.mem_sdiff.mpr ⟨hE_sub a.2,
      fun haY ↦ Finset.disjoint_left.mp hdisj haY a.2⟩
    have hzSY : z.1 ∈ S \ Y := Finset.mem_sdiff.mpr ⟨hE_sub z.2,
      fun hzY ↦ Finset.disjoint_left.mp hdisj hzY z.2⟩
    have hne0 := det_pair_cons_ne_zero hS hY_sub hY_nd hY_fin hlen_Y hzSY haSY haz_val.symm
    rw [hdet_formula z a, heq, sub_self, mul_zero] at hne0
    exact hne0 rfl
  classical
  let P : F[X] := ∏ α ∈ φ.erase α₀, (C (α v) + C (α u) * X)
  have hP_deg : P.degree < ↑(Fintype.card ↥E - 1) := by
    refine lt_of_le_of_lt (degree_prod_linear_le (φ.erase α₀) (· v) (· u)) ?_
    rw [Finset.card_erase_of_mem hα₀_mem, hφ_card, Fintype.card_coe E, hE_card]
    exact Nat.cast_lt.mpr (by omega)
  have hT_eval : ∀ a : ↥E, tangentFunOf φ a.1 = (xCoord a.1) ^ t * P.eval (ξ a) := by
    intro a
    rw [tangentFunOf_apply, ← Finset.mul_prod_erase φ _ hα₀_mem]
    have hα_eval : ∀ α ∈ φ.erase α₀, α a.1 = xCoord a.1 * (α v + α u * ξ a) := by
      intro α hα
      have hα_tan : IsTangentHyperplane F S Y (LinearMap.ker α) :=
        ((isTangentFunctionalSystem_def _ _ _ _).mp hφ).2.mapsTo (Finset.mem_of_mem_erase hα)
      have hr_zero : α (a.1 - xCoord a.1 • v - yCoord a.1 • u) = 0 := by
        refine Submodule.span_induction (p := fun w _ ↦ α w = 0)
          (fun y hy ↦ ((isTangentHyperplane_def _ _ _ _).mp hα_tan).2.1 hy) (by simp)
          (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun c _ _ h1 ↦ by simp [h1]) (hdecomp a.1)
      simp only [map_sub, map_smul, smul_eq_mul] at hr_zero
      have hxa := hx_ne a.1 a.2
      dsimp [ξ]
      field_simp [hxa]
      linear_combination hr_zero
    have hprod_eq : (∏ α ∈ φ.erase α₀, α a.1) =
        (xCoord a.1) ^ (t - 1) * P.eval (ξ a) := by
      rw [Finset.prod_congr rfl hα_eval, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem hα₀_mem, hφ_card, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      simp
    rw [hprod_eq]
    change xCoord a.1 * ((xCoord a.1) ^ (t - 1) * P.eval (ξ a)) = _
    rw [← mul_assoc, ← pow_succ']
    have ht_eq : t - 1 + 1 = t := by omega
    rw [ht_eq]
  set C_all : F := (Δ₀⁻¹) ^ (t + 1) * ∏ w ∈ E, (xCoord w)⁻¹
  have hterm_eq : ∀ a : ↥E,
      tangentFunOf φ a.1 * (∏ z ∈ E.erase a.1, (vecListDet (z :: a.1 :: Y_list))⁻¹) =
        C_all * ((grsNodalUnit hξ_inj a : F) * P.eval (ξ a)) := by
    intro a
    have hprod_erase :
        (∏ z ∈ E.erase a.1, (vecListDet (z :: a.1 :: Y_list))⁻¹) =
          (Δ₀⁻¹) ^ (t + 1) * (∏ z ∈ E.erase a.1, (xCoord z)⁻¹) *
            ((xCoord a.1)⁻¹) ^ (t + 1) * (grsNodalUnit hξ_inj a : F) := by
      have hbij : (∏ z ∈ E.erase a.1, (vecListDet (z :: a.1 :: Y_list))⁻¹) =
          ∏ z ∈ (Finset.univ : Finset ↥E).erase a, (vecListDet (z.1 :: a.1 :: Y_list))⁻¹ := by
        refine (Finset.prod_bij (fun z _ ↦ z.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (Subtype.ext h), z.2⟩
        · intro z₁ _ z₂ _ h
          exact Subtype.ext h
        · intro z hz
          exact ⟨⟨z, Finset.mem_of_mem_erase hz⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩
      rw [hbij]
      have hrewrite : ∀ z ∈ (Finset.univ : Finset ↥E).erase a,
          (vecListDet (z.1 :: a.1 :: Y_list))⁻¹ =
            Δ₀⁻¹ * (xCoord z.1)⁻¹ * (xCoord a.1)⁻¹ * (ξ a - ξ z)⁻¹ := by
        intro z _
        rw [hdet_formula z a]
        simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
      have herase_E : #((Finset.univ : Finset ↥E).erase a) = t + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          Fintype.card_coe E, hE_card]
        omega
      have hprod_x : (∏ z ∈ (Finset.univ : Finset ↥E).erase a, (xCoord z.1)⁻¹) =
          ∏ z ∈ E.erase a.1, (xCoord z)⁻¹ := by
        refine Finset.prod_bij (fun z _ ↦ z.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          (fun _ _ ↦ rfl)
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (Subtype.ext h), z.2⟩
        · intro z hz
          exact ⟨⟨z, Finset.mem_of_mem_erase hz⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩
      have hnodal : (∏ z ∈ (Finset.univ : Finset ↥E).erase a, (ξ a - ξ z)⁻¹) =
          (grsNodalUnit hξ_inj a : F) := (coe_grsNodalUnit hξ_inj a).symm
      rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, herase_E, hprod_x, hnodal]
    rw [hT_eval a, hprod_erase]
    have hx_split : ∏ w ∈ E, (xCoord w)⁻¹ = (xCoord a.1)⁻¹ * ∏ z ∈ E.erase a.1, (xCoord z)⁻¹ :=
      (Finset.mul_prod_erase E (fun w ↦ (xCoord w)⁻¹) a.2).symm
    have hxa := hx_ne a.1 a.2
    have hpow_cancel : (xCoord a.1) ^ t * ((xCoord a.1)⁻¹) ^ (t + 1) = (xCoord a.1)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hxa, one_pow, one_mul]
    dsimp [C_all]
    rw [hx_split]
    linear_combination
      (Δ₀⁻¹) ^ (t + 1) * (∏ z ∈ E.erase a.1, (xCoord z)⁻¹) *
        (grsNodalUnit hξ_inj a : F) * P.eval (ξ a) * hpow_cancel
  have hsum_coe : (∑ a ∈ E, tangentFunOf φ a *
      ∏ z ∈ E.erase a, (vecListDet (z :: a :: Y_list))⁻¹) =
      ∑ a : ↥E, tangentFunOf φ a.1 *
        ∏ z ∈ E.erase a.1, (vecListDet (z :: a.1 :: Y_list))⁻¹ :=
    (Finset.sum_coe_sort E _).symm
  rw [hsum_coe, Finset.sum_congr rfl fun a _ ↦ hterm_eq a, ← Finset.mul_sum,
    sum_grsNodalUnit_mul_eval_eq_zero hξ_inj hP_deg, mul_zero]

/-- Specialization of `sum_tangentFunOf_mul_prod_vecListDet_inv_eq_zero` to the canonical
`tangentFun F S Y`. -/
theorem sum_tangentFun_mul_prod_vecListDet_inv_eq_zero {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {S Y E : Finset (Fin k → F)} (hS : IsMDSBasisSet F S)
    (ht_pos : 1 ≤ Fintype.card F + k - 1 - #S)
    (hY_sub : Y ⊆ S) (hE_sub : E ⊆ S) (hdisj : Disjoint Y E)
    (hY_card : #Y + 2 = k)
    (hE_card : #E = Fintype.card F + k - 1 - #S + 2)
    {Y_list : List (Fin k → F)} (hY_nd : Y_list.Nodup) (hY_fin : Y_list.toFinset = Y) :
    (∑ a ∈ E, tangentFun F S Y a *
        ∏ z ∈ E.erase a, (vecListDet (z :: a :: Y_list))⁻¹) = 0 := by
  simp only [tangentFun_def]
  exact sum_tangentFunOf_mul_prod_vecListDet_inv_eq_zero hS ht_pos hY_sub hE_sub hdisj hY_card
    hE_card hY_nd hY_fin (isTangentFunctionalSystem_canonical F S Y)

end TangentInterpolation

end PaperLib.InformationTheory
