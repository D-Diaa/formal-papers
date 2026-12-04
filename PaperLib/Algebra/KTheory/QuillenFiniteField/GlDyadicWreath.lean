/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomWreath
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

import Mathlib.Tactic.Linarith
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer
import PaperLib.RepresentationTheory.Homological.Mackey

/-!
# Wreath-Product Degree-`(4k+2)` Vanishing and Mackey Transfer on `G ≀ C_2`

Establishes the mod-`2` wreath-product vanishing and corestriction-restriction identities on
`CyclicWreath G 2` used in Quillen (1972) §6:
* `ker_res_base_zero_of_diag_vanish_above`: a class in `H^{4k+2}(G ≀ C_2; ZMod 2)` vanishing on
  the base `G^2` and having vanishing `diagCohomProj` in slices `t ≥ 2k + 2` is zero.
* `wreathBase_corestriction_res_base`: restriction of base corestriction to `G^2` is `1 + swap^*`.
* `wreathBase_corestriction_res_diag`: restriction of base corestriction to the diagonal `G × C_2`
  vanishes identically in characteristic `2`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §6.
-/

public noncomputable section

open CategoryTheory
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Wreath-Product Degree-`(4k+2)` Vanishing and Mackey Transfer on `G ≀ C_2` -/

section WreathModTwoHelpers

theorem cohomologyRingMap_apply_deg_two {H H' : Type} [Group H] [Group H']
    (φ : H' →* H) (x : groupCohomology.CohomologyRing (ZMod 2) H) (n : ℕ) :
    (groupCohomology.cohomologyRingMap (k := ZMod 2) φ x) n =
      groupCohomology.map φ (𝟙 (Rep.trivial (ZMod 2) H' (ZMod 2))) n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m α =>
    rw [groupCohomology.cohomologyRingMap_of]
    by_cases h : m = n
    · subst h; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  | add x y hx hy => simp [hx, hy]

/-- **Degree-`(4k+2)` Wreath Kernel Vanishing**: for any finite group `G`, if
`Δ ∈ H^{4k+2}(CyclicWreath G 2; ZMod 2)` vanishes on the base `G^2` AND its diagonal projection
`diagCohomProj` vanishes in all slices `t ≥ 2k + 2`, then `Δ = 0`. -/
theorem ker_res_base_zero_of_diag_vanish_above (G : Type) [Group G] [Finite G] (k : ℕ)
    (Δ : groupCohomology (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2)) (4 * k + 2))
    (hB : groupCohomology.map (wreathBaseIncl G 2)
      (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) (4 * k + 2) Δ = 0)
    (hD : ∀ (t : ℕ) (ht : t ≤ 4 * k + 2), 2 * k + 2 ≤ t →
      diagCohomProj G 2 (4 * k + 2) t ht
        (groupCohomology.map (wreathDiagHom G 2)
          (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) (4 * k + 2) Δ) = 0) :
    Δ = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let n := 4 * k + 2
  obtain ⟨c, hc⟩ := ker_res_base_eq_sum_wreathPower G 2 n Δ hB
  have hc0 : ∀ (d : ℕ) (hd : 2 * d < n) (j : WreathHarmIdx G 2 d), c d hd j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      have hge : 2 * k + 2 ≤ n - d := by omega
      have ht_le : n - d ≤ n := Nat.sub_le n d
      have h0 := hD (n - d) ht_le hge
      rw [hc, map_sum, map_sum] at h0
      have heval_gt : ∀ (d' : ℕ) (hd' : 2 * d' < n) (hgt : d < d') (j : WreathHarmIdx G 2 d'),
          diagCohomProj G 2 n (n - d) ht_le
            (groupCohomology.map (wreathDiagHom G 2)
              (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) n
              ((by omega : (n - 2 * d') + 2 * d' = n) ▸
                wreathPowerClass G 2 (n - 2 * d') d' (wreathHarmCycle G 2 d' j))) = 0 := by
        intro d' hd' hgt j
        have hstep : ∀ (m : ℕ) (hm : (n - 2 * d') + 2 * d' = m) (ht' : n - d ≤ m)
            (_hgt' : (n - 2 * d') + (2 - 1) * d' < n - d),
            diagCohomProj G 2 m (n - d) ht'
              (groupCohomology.map (wreathDiagHom G 2)
                (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) m
                (hm ▸ wreathPowerClass G 2 (n - 2 * d') d' (wreathHarmCycle G 2 d' j))) = 0 := by
          rintro _ rfl ht' hgt'
          exact diagCohomProj_res_diag_wreathPowerClass_eq_zero_of_gt G 2 (n - 2 * d') d'
            (n - d) ht' hgt' (wreathHarmCycle G 2 d' j)
        exact hstep n (by omega) ht_le (by omega)
      have heval_eq : ∀ (j : WreathHarmIdx G 2 d),
          diagCohomProj G 2 n (n - d) ht_le
            (groupCohomology.map (wreathDiagHom G 2)
              (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) n
              ((by omega : (n - 2 * d) + 2 * d = n) ▸
                wreathPowerClass G 2 (n - 2 * d) d (wreathHarmCycle G 2 d j))) =
          (by omega : n - (n - d) = d).symm ▸ (steenrodConst 2 d •
            (groupCohomologyIso (Rep.trivial (ZMod 2) G (ZMod 2)) d
              (normBarResolution (ZMod 2) G)).inv
              (((normBarResolution (ZMod 2) G).complex.linearYonedaObj (ZMod 2)
                (Rep.trivial (ZMod 2) G (ZMod 2))).homologyπ d (wreathHarmCycle G 2 d j))) := by
        intro j
        have hstep : ∀ (m : ℕ) (hm : (n - 2 * d) + 2 * d = m) (t : ℕ)
            (_ht_eq : (n - 2 * d) + (2 - 1) * d = t) (ht' : t ≤ m) (hsub : m - t = d),
            diagCohomProj G 2 m t ht'
              (groupCohomology.map (wreathDiagHom G 2)
                (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) m
                (hm ▸ wreathPowerClass G 2 (n - 2 * d) d (wreathHarmCycle G 2 d j))) =
            hsub.symm ▸ (steenrodConst 2 d •
              (groupCohomologyIso (Rep.trivial (ZMod 2) G (ZMod 2)) d
                (normBarResolution (ZMod 2) G)).inv
                (((normBarResolution (ZMod 2) G).complex.linearYonedaObj (ZMod 2)
                  (Rep.trivial (ZMod 2) G (ZMod 2))).homologyπ d (wreathHarmCycle G 2 d j))) := by
          rintro _ rfl _ rfl _ht' _hsub
          exact diagCohomProj_res_diag_wreathPowerClass_top G 2 (n - 2 * d) d
            (wreathHarmCycle G 2 d j)
        exact hstep n (by omega) (n - d) (by omega) ht_le (by omega)
      rw [Finset.sum_eq_single ⟨d, by omega⟩] at h0
      · rw [dite_eq_left hd, map_sum, map_sum] at h0
        have h0' : ∑ j : WreathHarmIdx G 2 d, c d hd j •
            ((by omega : n - (n - d) = d).symm ▸ (steenrodConst 2 d •
              (groupCohomologyIso (Rep.trivial (ZMod 2) G (ZMod 2)) d
                (normBarResolution (ZMod 2) G)).inv
                (((normBarResolution (ZMod 2) G).complex.linearYonedaObj (ZMod 2)
                  (Rep.trivial (ZMod 2) G (ZMod 2))).homologyπ d (wreathHarmCycle G 2 d j)))) =
            0 := by
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
          rw [map_smul, map_smul, heval_eq]
        have hcast_sum : ∀ (m : ℕ) (hm : m = d)
            (f : WreathHarmIdx G 2 d → groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) d),
            (∑ j : WreathHarmIdx G 2 d, c d hd j • (hm.symm ▸ (steenrodConst 2 d • f j) :
              groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) m)) = 0 →
            steenrodConst 2 d • (∑ j : WreathHarmIdx G 2 d, c d hd j • f j) = 0 := by
          rintro _ rfl f hf
          rw [Finset.smul_sum]
          exact (Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _).trans hf
        have h1 := hcast_sum (n - (n - d)) (by omega) _ h0'
        have h2 := (smul_eq_zero.mp h1).resolve_left (steenrodConst_ne_zero 2 d)
        exact Fintype.linearIndependent_iff.mp (linearIndependent_wreathHarmClass G 2 d) (c d hd) h2
      · intro d' _ hne
        split_ifs with hd'
        · rw [map_sum, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [map_smul, map_smul]
          have hne' : d'.val ≠ d := fun heq ↦ hne (Fin.ext heq)
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · rw [ih d'.val hlt hd' j, zero_smul]
          · rw [heval_gt d'.val hd' hgt j, smul_zero]
        · rw [map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hc]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  split_ifs with hd
  · refine Finset.sum_eq_zero fun j _ ↦ by rw [hc0 d.val hd j, zero_smul]
  · rfl

theorem wreathBaseIncl_injective (G : Type) [Group G] :
    Function.Injective (wreathBaseIncl G 2) := fun _ _ hab ↦
  congrArg SemidirectProduct.left hab

theorem finite_cyclicWreath (G : Type) [Group G] [Finite G] (ℓ : ℕ) [NeZero ℓ] :
    Finite (CyclicWreath G ℓ) :=
  Finite.of_equiv ((ZMod ℓ → G) × CyclicGrp ℓ)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun w ↦ (w.left, w.right)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma wreathBaseSubgroup_normal_conj (G : Type) [Group G]
    (w : CyclicWreath G 2) (b : (wreathBaseIncl G 2).range) :
    w⁻¹ * b.1 * w ∈ (wreathBaseIncl G 2).range := by
  rcases b.2 with ⟨f, hf⟩
  have hr : (w⁻¹ * b.1 * w).right = 1 := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, ← hf]
    change w⁻¹.right * 1 * w.right = 1
    rw [mul_one, ← SemidirectProduct.mul_right, inv_mul_cancel]; rfl
  refine ⟨(w⁻¹ * b.1 * w).left, SemidirectProduct.ext rfl ?_⟩
  exact hr.symm

private lemma corestriction_eq_map_of_mem_all {H : Type} [Group H] [Finite H]
    (A : Rep (ZMod 2) H) (K' : Subgroup H) (hmem : ∀ b : H, b ∈ K') (m : ℕ) :
    TauCeti.groupCohomology.corestriction K' A m =
      groupCohomology.map (A := Rep.res K'.subtype A) (B := A)
        ({ toFun := fun b ↦ ⟨b, hmem b⟩
           map_one' := rfl
           map_mul' := fun _ _ ↦ rfl } : H →* K')
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) m := by
  have hK' : K' = ⊤ := eq_top_iff.mpr fun b _ ↦ hmem b
  subst hK'
  let eTop : H →* (⊤ : Subgroup H) :=
    { toFun := fun b ↦ ⟨b, Subgroup.mem_top b⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φTop : Rep.res eTop (Rep.res (⊤ : Subgroup H).subtype A) ⟶ A :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have h1 := TauCeti.groupCohomology.map_subtype_id_comp_corestriction (⊤ : Subgroup H) A m
  rw [Subgroup.index_top, one_smul] at h1
  have h2 : groupCohomology.map eTop φTop m ≫
      groupCohomology.map (⊤ : Subgroup H).subtype (𝟙 _) m = 𝟙 _ := by
    rw [← groupCohomology.map_comp]
    exact (groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl)
      (LinearMap.ext fun _ ↦ rfl) m).trans (groupCohomology.map_id m)
  calc TauCeti.groupCohomology.corestriction (⊤ : Subgroup H) A m
      = 𝟙 _ ≫ _ := (Category.id_comp _).symm
    _ = (groupCohomology.map eTop φTop m ≫ groupCohomology.map (⊤ : Subgroup H).subtype (𝟙 _) m)
        ≫ _ := by rw [h2]
    _ = groupCohomology.map eTop φTop m ≫ (_ ≫ _) := Category.assoc _ _ _
    _ = groupCohomology.map eTop φTop m := by rw [h1, Category.comp_id]

private lemma mackeySummandMap_wreathBase_eq (G : Type) [Group G] [Finite G] (m : ℕ)
    (g : CyclicWreath G 2)
    (ξ : groupCohomology (Rep.res (wreathBaseIncl G 2).range.subtype
      (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2))) m) :
    have : Finite (CyclicWreath G 2) := finite_cyclicWreath G 2
    let B := (wreathBaseIncl G 2).range
    let A := Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2)
    groupCohomology.mackeySummandMap B B g A m ξ =
      groupCohomology.map
        ({ toFun := fun b : B ↦ ⟨g⁻¹ * b.1 * g, wreathBaseSubgroup_normal_conj G g b⟩
           map_one' := Subtype.ext (by simp)
           map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : B →* B)
        (𝟙 (Rep.res
          ({ toFun := fun b : B ↦ ⟨g⁻¹ * b.1 * g, wreathBaseSubgroup_normal_conj G g b⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : B →* B)
          (Rep.res B.subtype A))) m ξ := by
  intro _ B A
  let K : Subgroup B := (TauCeti.mackeySubgroup g B B).subgroupOf B
  have hK_mem : ∀ b : B, b ∈ K := fun b ↦ by
    change b.1 ∈ TauCeti.mackeySubgroup g B B
    rw [TauCeti.mem_mackeySubgroup_iff]
    exact ⟨b.2, wreathBaseSubgroup_normal_conj G g b⟩
  let eK : B →* K :=
    { toFun := fun b ↦ ⟨b, hK_mem b⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φK : Rep.res eK (Rep.res K.subtype (Rep.res B.subtype A)) ⟶ Rep.res B.subtype A :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hmc :
      groupCohomology.map (TauCeti.mackeyToH g B B) (Rep.mackeyConjIso B B g A).hom m ≫
        groupCohomology.map eK φK m =
      groupCohomology.map ((TauCeti.mackeyToH g B B).comp eK)
        ((Rep.resFunctor eK).map (Rep.mackeyConjIso B B g A).hom ≫ φK) m :=
    (groupCohomology.map_comp (TauCeti.mackeyToH g B B) eK
      (Rep.mackeyConjIso B B g A).hom φK m).symm
  rw [groupCohomology.mackeySummandMap_apply,
    corestriction_eq_map_of_mem_all (Rep.res B.subtype A) K hK_mem m,
    groupCohomology.mackeyConjRes_def]
  change (groupCohomology.map (TauCeti.mackeyToH g B B) (Rep.mackeyConjIso B B g A).hom m ≫
    groupCohomology.map eK φK m) ξ = _
  rw [hmc]
  refine ConcreteCategory.congr_hom (groupCohomology.map_congr ?_ ?_ m) ξ
  · apply MonoidHom.ext; intro b; apply Subtype.ext
    exact TauCeti.coe_mackeyToH_apply g B B ⟨b, hK_mem b⟩
  · apply LinearMap.ext; intro x
    change (Rep.Hom.hom (Rep.mackeyConjIso B B g A).hom) x = x
    rw [Rep.mackeyConjIso_hom_hom_apply]; rfl

private lemma map_comp_two_apply {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
    {A₁ : Rep (ZMod 2) G₁} {A₂ : Rep (ZMod 2) G₂} {A₃ : Rep (ZMod 2) G₃}
    (f : G₂ →* G₁) (g : G₃ →* G₂) (φ : Rep.res f A₁ ⟶ A₂) (ψ : Rep.res g A₂ ⟶ A₃) (m : ℕ)
    (x : groupCohomology A₁ m) :
    groupCohomology.map g ψ m (groupCohomology.map f φ m x) =
      groupCohomology.map (f.comp g) ((Rep.resFunctor g).map φ ≫ ψ) m x := by
  rw [← ConcreteCategory.comp_apply, ← groupCohomology.map_comp]

private lemma wreathBase_doubleCoset_ne (G : Type) [Group G] :
    let B := (wreathBaseIncl G 2).range
    DoubleCoset.mk B B (1 : CyclicWreath G 2) ≠
      DoubleCoset.mk B B (SemidirectProduct.inr (cyclicGrpGen 2)) := by
  intro B hEq
  rw [DoubleCoset.eq] at hEq
  rcases hEq with ⟨b₁, hb₁, b₂, hb₂, hmul⟩
  rcases hb₁ with ⟨f₁, rfl⟩; rcases hb₂ with ⟨f₂, rfl⟩
  have hr := congrArg SemidirectProduct.right hmul
  simp only [SemidirectProduct.mul_right, wreathBaseIncl_eq] at hr
  change cyclicGrpGen 2 = 1 * 1 * 1 at hr
  rw [one_mul, mul_one] at hr
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hr)

private lemma wreathBase_doubleCoset_mem (G : Type) [Group G]
    (D : DoubleCoset.Quotient ((wreathBaseIncl G 2).range : Set (CyclicWreath G 2))
      ((wreathBaseIncl G 2).range : Set (CyclicWreath G 2))) :
    D = DoubleCoset.mk (wreathBaseIncl G 2).range (wreathBaseIncl G 2).range
        (1 : CyclicWreath G 2) ∨
      D = DoubleCoset.mk (wreathBaseIncl G 2).range (wreathBaseIncl G 2).range
        (SemidirectProduct.inr (cyclicGrpGen 2)) := by
  let B := (wreathBaseIncl G 2).range
  let s : CyclicWreath G 2 := SemidirectProduct.inr (cyclicGrpGen 2)
  let w := D.out
  have hD : D = DoubleCoset.mk B B w := (Quotient.out_eq D).symm
  rw [hD]
  have h01 : Multiplicative.toAdd w.right = 0 ∨ Multiplicative.toAdd w.right = 1 := by
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact hz (Multiplicative.toAdd w.right)
  rcases h01 with h0 | h1
  · left
    have hw1 : w.right = 1 := Multiplicative.toAdd.injective (by simpa using h0)
    have hwB : w ∈ B := ⟨w.left, SemidirectProduct.ext rfl hw1.symm⟩
    rw [DoubleCoset.eq]; exact ⟨w⁻¹, B.inv_mem hwB, 1, B.one_mem, by simp⟩
  · right
    have hws : w.right = cyclicGrpGen 2 := Multiplicative.toAdd.injective h1
    have hwb : w * s⁻¹ ∈ B := by
      refine ⟨(w * s⁻¹).left, SemidirectProduct.ext rfl ?_⟩
      rw [SemidirectProduct.mul_right, hws]
      change 1 = cyclicGrpGen 2 * (SemidirectProduct.inr (cyclicGrpGen 2))⁻¹.right
      have hs_inv : (s⁻¹).right = (cyclicGrpGen 2)⁻¹ := by
        have := congrArg SemidirectProduct.right (mul_inv_cancel s)
        rw [SemidirectProduct.mul_right] at this
        exact (mul_eq_one_iff_eq_inv.mp this).symm
      rw [hs_inv, mul_inv_cancel]
    rw [DoubleCoset.eq]
    exact ⟨(w * s⁻¹)⁻¹, B.inv_mem hwb, 1, B.one_mem, by dsimp only [s]; group⟩

private lemma wreathBase_conj_swap_eq (G : Type) [Group G]
    (eB : (ZMod 2 → G) ≃* (wreathBaseIncl G 2).range)
    (heB : ∀ f, (eB f).1 = wreathBaseIncl G 2 f) :
    let B := (wreathBaseIncl G 2).range
    let s : CyclicWreath G 2 := SemidirectProduct.inr (cyclicGrpGen 2)
    let conjS : B →* B :=
      { toFun := fun b ↦ ⟨s⁻¹ * b.1 * s, wreathBaseSubgroup_normal_conj G s b⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    let swapB : (ZMod 2 → G) →* (ZMod 2 → G) :=
      { toFun := fun f i ↦ f (i + 1)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    eB.symm.toMonoidHom.comp (conjS.comp eB.toMonoidHom) = swapB := by
  intro B s conjS swapB
  ext f i
  have hleft : ((s⁻¹ * (eB f).1 * s).left) i = f (i + 1) := by
    have hs_inv : s⁻¹ = SemidirectProduct.inr (cyclicGrpGen 2)⁻¹ := by
      rw [inv_eq_iff_mul_eq_one]
      apply SemidirectProduct.ext <;> simp [s]
    have h_inrl : ∀ x : CyclicGrp 2,
        (SemidirectProduct.inr x : CyclicWreath G 2).left = 1 := fun _ ↦ rfl
    have h_inrr : ∀ x : CyclicGrp 2,
        (SemidirectProduct.inr x : CyclicWreath G 2).right = x := fun _ ↦ rfl
    have h_bl : (wreathBaseIncl G 2 f).left = f := rfl
    have h_br : (wreathBaseIncl G 2 f).right = 1 := rfl
    rw [hs_inv, heB f, mul_assoc]
    change (SemidirectProduct.inr (cyclicGrpGen 2)⁻¹ * (wreathBaseIncl G 2 f *
      SemidirectProduct.inr (cyclicGrpGen 2))).left i = f (i + 1)
    simp only [SemidirectProduct.mul_left, h_inrl, h_inrr, h_bl, h_br, map_one, mul_one, one_mul]
    change f (cyclicShiftPerm (cyclicGrpGen 2)⁻¹ i) = f (i + 1)
    congr 1
    change (Multiplicative.toAdd (cyclicGrpGen 2)⁻¹ + i : ZMod 2) = i + 1
    rw [toAdd_inv, show Multiplicative.toAdd (cyclicGrpGen 2) = (1 : ZMod 2) from rfl]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rw [hneg, add_comm]
  have hval : (eB (eB.symm ⟨s⁻¹ * (eB f).1 * s, wreathBaseSubgroup_normal_conj G s (eB f)⟩)).1 =
      s⁻¹ * (eB f).1 * s := congrArg Subtype.val (eB.apply_symm_apply _)
  have h1 := congrFun (congrArg SemidirectProduct.left hval) i
  have h2 : ((eB (eB.symm ⟨s⁻¹ * (eB f).1 * s, wreathBaseSubgroup_normal_conj G s (eB f)⟩)).1).left
      i = eB.symm ⟨s⁻¹ * (eB f).1 * s, wreathBaseSubgroup_normal_conj G s (eB f)⟩ i := by
    rw [heB]; rfl
  exact h2.symm.trans (h1.trans hleft)

/-- **Mackey Restriction of Base Corestriction to `B = G^2`**:
for `B = (wreathBaseIncl G 2).range ≤ W = CyclicWreath G 2`,
`res_B^W(cor_B^W η) = η + swap^*(η)`. -/
theorem wreathBase_corestriction_res_base (G : Type) [Group G] [Finite G] (m : ℕ)
    (η : groupCohomology (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) m) :
    have : Finite (CyclicWreath G 2) := finite_cyclicWreath G 2
    let B := (wreathBaseIncl G 2).range
    let eB : (ZMod 2 → G) ≃* B := MulEquiv.ofBijective (wreathBaseIncl G 2).rangeRestrict
      ⟨fun _ _ h ↦ wreathBaseIncl_injective G (congrArg Subtype.val h),
        (wreathBaseIncl G 2).rangeRestrict_surjective⟩
    let swapB : (ZMod 2 → G) →* (ZMod 2 → G) :=
      { toFun := fun f i ↦ f (i + 1)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    groupCohomology.map (wreathBaseIncl G 2) (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) m
        (TauCeti.groupCohomology.corestriction B
          (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2)) m
          (groupCohomology.map eB.symm.toMonoidHom
            (𝟙 (Rep.res B.subtype (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2)))) m η)) =
      η + groupCohomology.map swapB (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) m η := by
  classical
  intro _ B eB swapB
  let W := CyclicWreath G 2
  let A := Rep.trivial (ZMod 2) W (ZMod 2)
  let s : W := SemidirectProduct.inr (cyclicGrpGen 2)
  let : Fintype (DoubleCoset.Quotient (B : Set W) (B : Set W)) := Fintype.ofFinite _
  let φ₁ : Rep.res eB.toMonoidHom (Rep.res B.subtype A) ⟶
      Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let φ₃ : Rep.res eB.symm.toMonoidHom (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2)) ⟶
      Rep.res B.subtype A := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let ξ : groupCohomology (Rep.res B.subtype A) m :=
    groupCohomology.map eB.symm.toMonoidHom φ₃ m η
  have hfacB : wreathBaseIncl G 2 = B.subtype.comp eB.toMonoidHom := MonoidHom.ext fun _ ↦ rfl
  have hstep1 : groupCohomology.map (wreathBaseIncl G 2)
        (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) m
        (TauCeti.groupCohomology.corestriction B A m ξ) =
      groupCohomology.map eB.toMonoidHom φ₁ m
        (groupCohomology.map B.subtype (𝟙 (Rep.res B.subtype A)) m
          (TauCeti.groupCohomology.corestriction B A m ξ)) := by
    rw [map_comp_two_apply]
    refine ConcreteCategory.congr_hom (groupCohomology.map_congr hfacB ?_ m) _
    apply LinearMap.ext; intro x; rfl
  have hξ_eq : groupCohomology.map eB.symm.toMonoidHom
      (𝟙 (Rep.res B.subtype (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2)))) m η = ξ :=
    ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) m) η
  rw [hξ_eq, hstep1]
  have hmack := ConcreteCategory.congr_hom
    (groupCohomology.corestriction_comp_res_eq_sum_mackeySummandMap_out B B A m) ξ
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at hmack
  have huniv : (Finset.univ : Finset (DoubleCoset.Quotient (B : Set W) (B : Set W))) =
      {DoubleCoset.mk B B (1 : W), DoubleCoset.mk B B s} := by
    ext D; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact wreathBase_doubleCoset_mem G D
  rw [hmack, huniv, Finset.sum_pair (wreathBase_doubleCoset_ne G), map_add]
  have hconj_eq : ∀ (g : W) (h : W),
      DoubleCoset.mk B B g = DoubleCoset.mk B B h →
      groupCohomology.mackeySummandMap B B g A m ξ =
      groupCohomology.mackeySummandMap B B h A m ξ := fun g h hEq ↦
    ConcreteCategory.congr_hom (groupCohomology.mackeySummandMap_eq_of_mk_eq B B hEq A m) ξ
  rw [hconj_eq _ 1 (Quotient.out_eq _), hconj_eq _ s (Quotient.out_eq _),
    mackeySummandMap_wreathBase_eq G m 1 ξ, mackeySummandMap_wreathBase_eq G m s ξ]
  let conj1 : B →* B :=
    { toFun := fun b ↦ ⟨1⁻¹ * b.1 * 1, wreathBaseSubgroup_normal_conj G 1 b⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  let conjS : B →* B :=
    { toFun := fun b ↦ ⟨s⁻¹ * b.1 * s, wreathBaseSubgroup_normal_conj G s b⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  let φ_c1 : Rep.res conj1 (Rep.res B.subtype A) ⟶ Rep.res B.subtype A :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let φ_cS : Rep.res conjS (Rep.res B.subtype A) ⟶ Rep.res B.subtype A :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have h1term : groupCohomology.map eB.toMonoidHom φ₁ m
      (groupCohomology.map conj1 (𝟙 (Rep.res conj1 (Rep.res B.subtype A))) m ξ) = η := by
    have heq : groupCohomology.map conj1 (𝟙 (Rep.res conj1 (Rep.res B.subtype A))) m ξ =
        groupCohomology.map conj1 φ_c1 m ξ := rfl
    rw [heq]
    dsimp only [ξ]
    rw [map_comp_two_apply, map_comp_two_apply]
    have hid : (eB.symm.toMonoidHom.comp conj1).comp eB.toMonoidHom = MonoidHom.id _ := by
      ext f : 1
      have h1 : conj1 (eB f) = eB f := Subtype.ext (by simp [conj1])
      change eB.symm (conj1 (eB f)) = f
      rw [h1, eB.symm_apply_apply]
    refine (ConcreteCategory.congr_hom (groupCohomology.map_congr hid ?_ m) η).trans
      (ConcreteCategory.congr_hom (groupCohomology.map_id m) η)
    exact LinearMap.ext fun _ ↦ rfl
  have hsterm : groupCohomology.map eB.toMonoidHom φ₁ m
      (groupCohomology.map conjS (𝟙 (Rep.res conjS (Rep.res B.subtype A))) m ξ) =
      groupCohomology.map swapB (𝟙 (Rep.trivial (ZMod 2) (ZMod 2 → G) (ZMod 2))) m η := by
    have heq : groupCohomology.map conjS (𝟙 (Rep.res conjS (Rep.res B.subtype A))) m ξ =
        groupCohomology.map conjS φ_cS m ξ := rfl
    rw [heq]
    dsimp only [ξ]
    rw [map_comp_two_apply, map_comp_two_apply]
    have hsw : (eB.symm.toMonoidHom.comp conjS).comp eB.toMonoidHom = swapB :=
      (MonoidHom.comp_assoc _ _ _).trans (wreathBase_conj_swap_eq G eB (fun _ ↦ rfl))
    refine ConcreteCategory.congr_hom (groupCohomology.map_congr hsw ?_ m) η
    exact LinearMap.ext fun _ ↦ rfl
  rw [h1term, hsterm]

/-- **Mackey Vanishing of Base Corestriction on the Diagonal `D = G × C_2`**:
whenever `G` is finite ABELIAN, `res_D^W(cor_B^W η) = 0` in every degree `m`! -/
theorem wreathBase_corestriction_res_diag (G : Type) [CommGroup G] [Finite G] (m : ℕ)
    (η : groupCohomology (Rep.res (wreathBaseIncl G 2).range.subtype
      (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2))) m) :
    have : Finite (CyclicWreath G 2) := finite_cyclicWreath G 2
    groupCohomology.map (wreathDiagHom G 2)
      (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) m
      (TauCeti.groupCohomology.corestriction (wreathBaseIncl G 2).range
        (Rep.trivial (ZMod 2) (CyclicWreath G 2) (ZMod 2)) m η) = 0 := by
  classical
  intro _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := CyclicWreath G 2
  let B := (wreathBaseIncl G 2).range
  let D := (wreathDiagHom G 2).range
  let A := Rep.trivial (ZMod 2) W (ZMod 2)
  let eD : G × CyclicGrp 2 ≃* D := MulEquiv.ofBijective (wreathDiagHom G 2).rangeRestrict
    ⟨fun _ _ h ↦ wreathDiagHom_injective G 2 (congrArg Subtype.val h),
      (wreathDiagHom G 2).rangeRestrict_surjective⟩
  have hD_comm : ∀ a b : D, a * b = b * a := fun a b ↦ by
    rw [← eD.apply_symm_apply a, ← eD.apply_symm_apply b, ← map_mul eD, ← map_mul eD,
      mul_comm (eD.symm a)]
  let : CommGroup D := { (inferInstance : Group D) with mul_comm := hD_comm }
  let : Fintype (DoubleCoset.Quotient (D : Set W) (B : Set W)) := Fintype.ofFinite _
  have hfacD : wreathDiagHom G 2 = D.subtype.comp eD.toMonoidHom := MonoidHom.ext fun _ ↦ rfl
  have hstep : groupCohomology.map (wreathDiagHom G 2)
        (𝟙 (Rep.trivial (ZMod 2) (G × CyclicGrp 2) (ZMod 2))) m
        (TauCeti.groupCohomology.corestriction B A m η) =
      groupCohomology.map eD.toMonoidHom
        (𝟙 (Rep.res eD.toMonoidHom (Rep.res D.subtype A))) m
        (groupCohomology.map D.subtype (𝟙 (Rep.res D.subtype A)) m
          (TauCeti.groupCohomology.corestriction B A m η)) := by
    conv_rhs => rw [← ConcreteCategory.comp_apply, ← groupCohomology.map_comp]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr hfacD.symm rfl m) _
  rw [hstep]
  suffices h0 : groupCohomology.map D.subtype (𝟙 (Rep.res D.subtype A)) m
      (TauCeti.groupCohomology.corestriction B A m η) = 0 by rw [h0, map_zero]; rfl
  have hmack := ConcreteCategory.congr_hom
    (groupCohomology.corestriction_comp_res_eq_sum_mackeySummandMap_out B D A m) η
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at hmack
  rw [hmack]
  refine Finset.sum_eq_zero fun Q _ ↦ ?_
  let K : Subgroup D := (TauCeti.mackeySubgroup Q.out B D).subgroupOf D
  let sD : D := eD (1, cyclicGrpGen 2)
  have hsD_pow : sD ^ 2 = 1 := by
    rw [← map_pow]
    have h2 : ((1 : G), cyclicGrpGen 2) ^ 2 = 1 := by
      refine Prod.ext (by simp) ?_
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (cyclicGrpGen 2 ^ 2) = Multiplicative.toAdd (1 : CyclicGrp 2)
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [h2, map_one]
  have hsD_not : sD ∉ K := by
    intro hmem
    have hBmem : Q.out⁻¹ * sD.1 * Q.out ∈ B := (TauCeti.mem_mackeySubgroup_iff.mp hmem).2
    rcases hBmem with ⟨f, hf⟩
    have hr := congrArg SemidirectProduct.right hf
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right] at hr
    have hs_r : sD.1.right = cyclicGrpGen 2 := rfl
    rw [hs_r] at hr
    have hinv : Q.out⁻¹.right * cyclicGrpGen 2 * Q.out.right = cyclicGrpGen 2 := by
      rw [mul_right_comm, ← SemidirectProduct.mul_right, inv_mul_cancel]; rfl
    rw [hinv] at hr
    exact zero_ne_one (congrArg Multiplicative.toAdd hr)
  rw [groupCohomology.mackeySummandMap_apply]
  exact ConcreteCategory.congr_hom
    (corestriction_eq_zero_of_exists_prime_order 2 K sD hsD_not hsD_pow m) _

end WreathModTwoHelpers

end PaperLib.Algebra.KTheory.QuillenFiniteField
