/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelRing

/-!
# Codimension-2 Geometry of Non-Reflection Weyl Elements

For a finite crystallographic reduced root system `P : RootPairing ι F M N` over a field `F` of
characteristic zero with base `b : P.Base`, this file proves that every Weyl group element `w ≠ 1`
that is not a Coxeter reflection satisfies `dim_F(im(1 - w_N)) ≥ 2`.

Consequently, whenever `x, y ∈ P.weylGroup` are incomparable in Bruhat order, the difference
`x - y : N → N` has rank at least `2`, yielding two linearly independent linear forms
`x(v₁) - y(v₁)` and `x(v₂) - y(v₂)` in `N` (hence coprime in `soergelRing F N`). This is the
geometric input for splitting extensions of standard bimodules `R_x, R_y` along incomparable pairs
in Soergel (2007).

## Main results

* `SoergelBimodule.two_le_finrank_range_sub_weylCoweightEquiv`: if `w ≠ 1` and `w` is not a
  Coxeter reflection, then
  `2 ≤ Module.finrank F (LinearMap.range (1 - weylCoweightEquiv P w))`.
* `SoergelBimodule.exists_linearIndependent_sub_weylCoweightEquiv`: yields two linearly
  independent elements of `im(weylCoweightEquiv P x - weylCoweightEquiv P y)`.
* `SoergelBimodule.not_isReflection_inv_mul_of_incomparable`: Bruhat-incomparable elements `x, y`
  satisfy `x ≠ y` and `¬ IsReflection (x⁻¹ * y)`.
-/

public section

namespace SoergelBimodule

open RootPairing TauCeti Module

/-! ### Avoiding a finite union of proper subspaces over an infinite field -/

section SubspaceAvoidance

private theorem exists_notMem_finset_of_lt {F V : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] {s : Finset (Submodule F V)}
    (hs : ∀ U ∈ s, U < ⊤) : ∃ v : V, ∀ U ∈ s, v ∉ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert U s hUs ih =>
    have hUlt : U < ⊤ := hs U (Finset.mem_insert_self U s)
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ U := by
      by_contra h
      push Not at h
      exact hUlt.ne (eq_top_iff.mpr fun v _ ↦ h v)
    obtain ⟨y, hy⟩ := ih fun W hW ↦ hs W (Finset.mem_insert_of_mem hW)
    by_cases hyU : y ∈ U
    · have hbad : ∀ W ∈ insert U s, Set.Subsingleton {t : F | x + t • y ∈ W} := by
        intro W hW t₁ ht₁ t₂ ht₂
        simp only [Set.mem_ofPred_eq] at ht₁ ht₂
        have hdiff : (t₁ - t₂) • y ∈ W := by
          simpa only [sub_smul, add_sub_add_left_eq_sub] using W.sub_mem ht₁ ht₂
        by_contra hne
        have hunit : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
        have hyW : y ∈ W := by
          simpa [inv_smul_smul₀ hunit] using W.smul_mem (t₁ - t₂)⁻¹ hdiff
        rcases Finset.mem_insert.mp hW with rfl | hWs
        · have hxW : x ∈ W := by
            have := W.sub_mem ht₁ (W.smul_mem t₁ hyU)
            simpa using this
          exact hx hxW
        · exact hy W hWs hyW
      have hfin : (⋃ W ∈ insert U s, {t : F | x + t • y ∈ W}).Finite :=
        (insert U s).finite_toSet.biUnion fun W hW ↦ (hbad W hW).finite
      obtain ⟨t, ht⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hfin)
      refine ⟨x + t • y, fun W hW hmem ↦ ht.2 ?_⟩
      exact Set.mem_biUnion hW hmem
    · exact ⟨y, fun W hW ↦ by
        rcases Finset.mem_insert.mp hW with rfl | hWs
        · exact hyU
        · exact hy W hWs⟩

private theorem exists_mem_subspace_notMem_finset {F V : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] (H : Submodule F V) {s : Finset (Submodule F V)}
    (hs : ∀ U ∈ s, ¬ H ≤ U) : ∃ v ∈ H, ∀ U ∈ s, v ∉ U := by
  classical
  let s' : Finset (Submodule F H) := s.image (fun U ↦ U.comap H.subtype)
  have hs' : ∀ W ∈ s', W < ⊤ := by
    intro W hW
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hW
    refine lt_top_iff_ne_top.mpr fun htop ↦ hs U hU fun v hv ↦ ?_
    have : (⟨v, hv⟩ : H) ∈ U.comap H.subtype := by rw [htop]; trivial
    exact this
  obtain ⟨⟨v, hv⟩, hv'⟩ := exists_notMem_finset_of_lt hs'
  exact ⟨v, hv, fun U hU hmem ↦ hv' (U.comap H.subtype) (Finset.mem_image_of_mem _ hU) hmem⟩

end SubspaceAvoidance

/-! ### Restriction to `ℚ` -/

section RatHelpers

variable {ι F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] [Module ℚ M] [Module ℚ N]
  [IsScalarTower ℚ F M] [IsScalarTower ℚ F N]
  (P : RootPairing ι F M N) [P.IsRootSystem] [P.IsCrystallographic]

private noncomputable def baseRestrictRat (b : P.Base) :
    (P.restrictScalars' ℚ).Base where
  support := b.support
  linearIndepOn_root := by
    have hli : LinearIndepOn ℚ P.root b.support :=
      b.linearIndepOn_root.restrict_scalars' ℚ
    refine hli.of_comp (Submodule.span ℚ (Set.range P.root)).subtype
  linearIndepOn_coroot := by
    have hli : LinearIndepOn ℚ P.coroot b.support :=
      b.linearIndepOn_coroot.restrict_scalars' ℚ
    refine hli.of_comp (Submodule.span ℚ (Set.range P.coroot)).subtype
  root_mem_or_neg_mem i := by
    let f : Submodule.span ℚ (Set.range P.root) →+ M :=
      (Submodule.span ℚ (Set.range P.root)).subtype.toAddMonoidHom
    have hfinj : Function.Injective f := Subtype.val_injective
    have hmap :
        (AddSubmonoid.closure ((P.restrictScalars' ℚ).root '' (b.support : Set ι))).map f =
          AddSubmonoid.closure (P.root '' (b.support : Set ι)) := by
      rw [AddMonoidHom.map_mclosure]
      congr 1
      ext m
      simp [f, Set.mem_image]
    have hiff (x : Submodule.span ℚ (Set.range P.root)) :
        x ∈ AddSubmonoid.closure ((P.restrictScalars' ℚ).root '' (b.support : Set ι)) ↔
          f x ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)) := by
      rw [← hmap, AddSubmonoid.mem_map]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hfinj hyx ▸ hy⟩
    have hri : f ((P.restrictScalars' ℚ).root i) = P.root i := rfl
    rw [hiff, hiff, map_neg, hri]
    exact b.root_mem_or_neg_mem i
  coroot_mem_or_neg_mem i := by
    let f : Submodule.span ℚ (Set.range P.coroot) →+ N :=
      (Submodule.span ℚ (Set.range P.coroot)).subtype.toAddMonoidHom
    have hfinj : Function.Injective f := Subtype.val_injective
    have hmap :
        (AddSubmonoid.closure ((P.restrictScalars' ℚ).coroot '' (b.support : Set ι))).map f =
          AddSubmonoid.closure (P.coroot '' (b.support : Set ι)) := by
      rw [AddMonoidHom.map_mclosure]
      congr 1
      ext n
      simp [f, Set.mem_image]
    have hiff (x : Submodule.span ℚ (Set.range P.coroot)) :
        x ∈ AddSubmonoid.closure ((P.restrictScalars' ℚ).coroot '' (b.support : Set ι)) ↔
          f x ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set ι)) := by
      rw [← hmap, AddSubmonoid.mem_map]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hfinj hyx ▸ hy⟩
    have hci : f ((P.restrictScalars' ℚ).coroot i) = P.coroot i := rfl
    rw [hiff, hiff, map_neg, hci]
    exact b.coroot_mem_or_neg_mem i

private lemma restrictScalarsRat_isCrystallographic :
    (P.restrictScalars' ℚ).IsCrystallographic where
  exists_value i j := by
    refine ⟨P.pairingIn ℤ i j, ?_⟩
    apply FaithfulSMul.algebraMap_injective ℚ F
    rw [RootPairing.restrictScalars_pairing, ← P.algebraMap_pairingIn ℤ i j]
    simp

private lemma restrictScalarsRat_isReduced [P.IsReduced] :
    (P.restrictScalars' ℚ).IsReduced := by
  refine ⟨fun i j h ↦ ?_⟩
  have hF : ¬ LinearIndependent F ![P.root i, P.root j] := by
    intro hli
    apply h
    have hliℚ : LinearIndependent ℚ ![P.root i, P.root j] := hli.restrict_scalars' ℚ
    have hcomp :
        (Submodule.span ℚ (Set.range P.root)).subtype ∘
          ![(P.restrictScalars' ℚ).root i, (P.restrictScalars' ℚ).root j] =
        ![P.root i, P.root j] := by
      ext k; fin_cases k <;> rfl
    rw [← hcomp] at hliℚ
    exact hliℚ.of_comp (Submodule.span ℚ (Set.range P.root)).subtype
  rcases RootPairing.IsReduced.eq_or_eq_neg i j hF with hij | hij
  · left; exact Subtype.ext hij
  · right; exact Subtype.ext hij

private lemma reflection_rat_coe (i : ι) (x : Submodule.span ℚ (Set.range P.root)) :
    (((P.restrictScalars' ℚ).reflection i x : _) : M) = P.reflection i (x : M) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply]
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, RootPairing.restrictScalars_coe_root]
  congr 1
  have hpair : algebraMap ℚ F ((P.restrictScalars' ℚ).coroot' i x) = P.coroot' i (x : M) := by
    simpa [RootPairing.coroot'] using
      RootPairing.restrictScalars_toLinearMap_apply_apply (K := ℚ) (P := P) x
        ((P.restrictScalars' ℚ).coroot i)
  rw [← hpair, algebraMap_smul]

private theorem exists_weylGroup_rat (w : P.weylGroup) :
    ∃ v : (P.restrictScalars' ℚ).weylGroup,
      ∀ x : Submodule.span ℚ (Set.range P.root), ((v • x : _) : M) = w • (x : M) := by
  let Pℚ := P.restrictScalars' ℚ
  rcases w with ⟨w, hw⟩
  induction hw using RootPairing.weylGroup.induction with
  | mem i => exact ⟨RootPairing.weylGroup.ofIdx Pℚ i, reflection_rat_coe P i⟩
  | one => exact ⟨1, fun x ↦ by simp⟩
  | mul w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
    obtain ⟨v₁, hv₁⟩ := ih₁
    obtain ⟨v₂, hv₂⟩ := ih₂
    refine ⟨v₁ * v₂, fun x ↦ ?_⟩
    rw [mul_smul, hv₁, hv₂]
    change w₁ • (w₂ • (x : M)) = (w₁ * w₂) • (x : M)
    rw [mul_smul]

private lemma weylGroup_rat_ext {v₁ v₂ : (P.restrictScalars' ℚ).weylGroup}
    (h : ∀ x : Submodule.span ℚ (Set.range P.root), ((v₁ • x : _) : M) = ((v₂ • x : _) : M)) :
    v₁ = v₂ := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective (P.restrictScalars' ℚ)
  ext x
  exact h x

private noncomputable def weylGroupEquivRat :
    P.weylGroup ≃* (P.restrictScalars' ℚ).weylGroup := by
  let Pℚ := P.restrictScalars' ℚ
  let φ : P.weylGroup →* Pℚ.weylGroup :=
    { toFun := fun w ↦ (exists_weylGroup_rat P w).choose
      map_one' := weylGroup_rat_ext P fun x ↦ by
        rw [(exists_weylGroup_rat P 1).choose_spec x]
        simp
      map_mul' := fun w₁ w₂ ↦ weylGroup_rat_ext P fun x ↦ by
        rw [(exists_weylGroup_rat P (w₁ * w₂)).choose_spec x, mul_smul,
          ← (exists_weylGroup_rat P w₂).choose_spec x,
          ← (exists_weylGroup_rat P w₁).choose_spec _, ← mul_smul] }
  have hφ_ofIdx : ∀ i : ι,
      φ (RootPairing.weylGroup.ofIdx P i) = RootPairing.weylGroup.ofIdx Pℚ i := by
    intro i
    refine weylGroup_rat_ext P fun x ↦ ?_
    change (((exists_weylGroup_rat P (RootPairing.weylGroup.ofIdx P i)).choose • x : _) : M) = _
    rw [(exists_weylGroup_rat P _).choose_spec x]
    exact (reflection_rat_coe P i x).symm
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro w₁ w₂ h
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := P)) fun i ↦ ?_
    have h1 := (exists_weylGroup_rat P w₁).choose_spec (Pℚ.root i)
    have h2 := (exists_weylGroup_rat P w₂).choose_spec (Pℚ.root i)
    have hφeq : (exists_weylGroup_rat P w₁).choose = (exists_weylGroup_rat P w₂).choose := h
    rw [hφeq] at h1
    exact h1.symm.trans h2
  · rintro ⟨v, hv⟩
    induction hv using RootPairing.weylGroup.induction with
    | mem i => exact ⟨RootPairing.weylGroup.ofIdx P i, hφ_ofIdx i⟩
    | one => exact ⟨1, map_one φ⟩
    | mul v₁ v₂ hv₁ hv₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁
      obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, by rw [map_mul, hw₁, hw₂]; rfl⟩

private lemma weylGroupEquivRat_smul (w : P.weylGroup)
    (y : Submodule.span ℚ (Set.range P.root)) :
    (((weylGroupEquivRat P w • y : _) : M)) = w • (y : M) :=
  (exists_weylGroup_rat P w).choose_spec y

private lemma weylGroupEquivRat_ofIdx (i : ι) :
    weylGroupEquivRat P (RootPairing.weylGroup.ofIdx P i) =
      RootPairing.weylGroup.ofIdx (P.restrictScalars' ℚ) i :=
  weylGroup_rat_ext P fun x ↦
    (weylGroupEquivRat_smul P (RootPairing.weylGroup.ofIdx P i) x).trans
      (reflection_rat_coe P i x).symm

end RatHelpers

/-! ### Codimension-2 Theorem -/

section CodimensionTwo

variable {ι F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] (P : RootPairing ι F M N) [Finite ι]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Over `ℚ`, any nontrivial Weyl-group element whose fixed space on the weight space has
codimension `1` is a Coxeter reflection. -/
private theorem isReflection_of_finrank_range_sub_eq_one_rat
    {Mℚ Nℚ : Type*} [AddCommGroup Mℚ] [Module ℚ Mℚ] [AddCommGroup Nℚ] [Module ℚ Nℚ]
    (Pℚ : RootPairing ι ℚ Mℚ Nℚ) [Pℚ.IsRootSystem] [Pℚ.IsCrystallographic] [Pℚ.IsReduced]
    (bℚ : Pℚ.Base) {w : Pℚ.weylGroup} (hw1 : w ≠ 1)
    (hrk : Module.finrank ℚ
      (LinearMap.range (LinearMap.id - (w : RootPairing.Aut Pℚ).weightEquiv.toLinearMap)) = 1) :
    (TauCeti.weylCoxeterSystem Pℚ bℚ).IsReflection w := by
  classical
  have _ : FiniteDimensional ℚ Mℚ := finiteDimensional_weight Pℚ
  have _ : Fintype ι := Fintype.ofFinite ι
  let T : Mℚ →ₗ[ℚ] Mℚ := LinearMap.id - (w : RootPairing.Aut Pℚ).weightEquiv.toLinearMap
  have hrkT : Module.finrank ℚ (LinearMap.range T) = 1 := hrk
  let H : Submodule ℚ Mℚ := LinearMap.ker T
  have hHrank : Module.finrank ℚ H + 1 = Module.finrank ℚ Mℚ := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    change Module.finrank ℚ (LinearMap.range T) + Module.finrank ℚ H = Module.finrank ℚ Mℚ at h
    omega
  let bad : Finset (Submodule ℚ Mℚ) :=
    (Finset.univ.filter fun i : ι ↦ ¬ H ≤ LinearMap.ker (Pℚ.coroot' i)).image
      fun i ↦ LinearMap.ker (Pℚ.coroot' i)
  have hbad : ∀ U ∈ bad, ¬ H ≤ U := by
    intro U hU
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨x, hxH, hxbad⟩ := exists_mem_subspace_notMem_finset H hbad
  have hwx : w • x = x := (sub_eq_zero.mp (hxH : T x = 0)).symm
  obtain ⟨g, hμ⟩ := RootPairing.exists_mem_dominantChamber Pℚ bℚ x
  let μ : Mℚ := g • x
  let u : Pℚ.weylGroup := g * w * g⁻¹
  have hu1 : u ≠ 1 := by
    intro h
    apply hw1
    have h' : g⁻¹ * u * g = g⁻¹ * 1 * g := by rw [h]
    simpa [u, mul_assoc] using h'
  have huμ : u ∈ MulAction.stabilizer Pℚ.weylGroup μ := by
    rw [MulAction.mem_stabilizer_iff]
    simp only [u, μ, mul_smul, inv_smul_smul, hwx]
  rw [← RootPairing.parabolic_wallIndices_eq_stabilizer Pℚ bℚ hμ] at huμ
  have hconv (k : bℚ.support) (y : Mℚ) :
      Pℚ.coroot' (Pℚ.weylGroupToPerm g⁻¹ (k : ι)) (g⁻¹ • y) = Pℚ.coroot' (k : ι) y :=
    RootPairing.coroot'_weylGroupToPerm_smul Pℚ g⁻¹ (k : ι) y
  have hwall_unique : ∀ i j : bℚ.support,
      i ∈ Pℚ.wallIndices bℚ μ → j ∈ Pℚ.wallIndices bℚ μ → i = j := by
    intro i j hi hj
    have hker_eq : ∀ k : bℚ.support, k ∈ Pℚ.wallIndices bℚ μ →
        H = LinearMap.ker (Pℚ.coroot' (Pℚ.weylGroupToPerm g⁻¹ (k : ι))) := by
      intro k hk
      let idx : ι := Pℚ.weylGroupToPerm g⁻¹ (k : ι)
      have hk0 : Pℚ.coroot' (k : ι) (g • x) = 0 := RootPairing.mem_wallIndices.mp hk
      have hzero : Pℚ.coroot' idx x = 0 := by
        have h1 := hconv k (g • x)
        rw [inv_smul_smul] at h1
        exact h1.trans hk0
      have hHle : H ≤ LinearMap.ker (Pℚ.coroot' idx) := by
        by_contra hnot
        exact hxbad _
          (Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩)
          hzero
      have hker_ne_top : LinearMap.ker (Pℚ.coroot' idx) ≠ ⊤ := by
        intro htop
        have h2 : Pℚ.coroot' idx (Pℚ.root idx) = 0 := by
          have : Pℚ.root idx ∈ LinearMap.ker (Pℚ.coroot' idx) := by rw [htop]; trivial
          exact this
        have h2' : Pℚ.coroot' idx (Pℚ.root idx) = 2 := Pℚ.root_coroot_two idx
        rw [h2'] at h2
        norm_num at h2
      have hkerrank : Module.finrank ℚ (LinearMap.ker (Pℚ.coroot' idx)) + 1 =
          Module.finrank ℚ Mℚ := by
        have h := LinearMap.finrank_range_add_finrank_ker (Pℚ.coroot' idx)
        have hle : Module.finrank ℚ (LinearMap.range (Pℚ.coroot' idx)) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range (Pℚ.coroot' idx))
        have hpos : 0 < Module.finrank ℚ (LinearMap.range (Pℚ.coroot' idx)) := by
          refine Module.finrank_pos_iff.mpr ?_
          rw [Submodule.nontrivial_iff_ne_bot]
          intro hbot
          exact hker_ne_top (LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp hbot))
        omega
      exact Submodule.eq_of_le_of_finrank_eq hHle
        (by change Module.finrank ℚ H = Module.finrank ℚ (LinearMap.ker (Pℚ.coroot' idx)); omega)
    have hkeq := (hker_eq i hi).symm.trans (hker_eq j hj)
    have hkeq' : LinearMap.ker (Pℚ.coroot' (i : ι)) = LinearMap.ker (Pℚ.coroot' (j : ι)) := by
      ext y
      simp only [LinearMap.mem_ker]
      rw [← hconv i y, ← hconv j y]
      exact SetLike.ext_iff.mp hkeq (g⁻¹ • y)
    by_contra hij
    let c : ℚ := Pℚ.coroot' (j : ι) (Pℚ.root (i : ι)) / 2
    have hf : Pℚ.coroot' (j : ι) = c • Pℚ.coroot' (i : ι) := by
      ext y
      have hy : y - (Pℚ.coroot' (i : ι) y / 2) • Pℚ.root (i : ι) ∈
          LinearMap.ker (Pℚ.coroot' (i : ι)) := by
        simp [LinearMap.mem_ker]
      rw [hkeq'] at hy
      have hy0 : Pℚ.coroot' (j : ι) (y - (Pℚ.coroot' (i : ι) y / 2) • Pℚ.root (i : ι)) = 0 := hy
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hy0
      simp only [LinearMap.smul_apply, smul_eq_mul, c]
      linarith
    have hcor_eq : Pℚ.coroot (j : ι) = c • Pℚ.coroot (i : ι) := by
      apply (LinearMap.IsPerfPair.bijective_right Pℚ.toLinearMap).injective
      ext y
      simpa [RootPairing.coroot'] using LinearMap.congr_fun hf y
    have h0 : (Finsupp.single (j : ι) (1 : ℚ) - Finsupp.single (i : ι) c) = 0 := by
      have hmem : (Finsupp.single (j : ι) (1 : ℚ) - Finsupp.single (i : ι) c) ∈
          Finsupp.supported ℚ ℚ (bℚ.support : Set ι) := by
        rw [Finsupp.mem_supported]
        intro k hk
        rcases Finset.mem_union.mp (Finsupp.support_sub hk) with h1 | h2
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h1)) ▸ j.2
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) ▸ i.2
      exact (linearIndepOn_iff.mp bℚ.linearIndepOn_coroot) _ hmem (by simp [hcor_eq])
    have hval := congrArg (fun f : ι →₀ ℚ ↦ f (j : ι)) h0
    have hne : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
    simp [hne] at hval
  by_cases hemp : (Pℚ.wallIndices bℚ μ).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hemp
    have hset : Pℚ.wallIndices bℚ μ = {i₀} := by
      ext j
      exact ⟨fun hj ↦ hwall_unique j i₀ hj hi₀, fun h ↦ h ▸ hi₀⟩
    rw [hset] at huμ
    let csℚ := TauCeti.weylCoxeterSystem Pℚ bℚ
    obtain ⟨ω, hωJ, hωeq⟩ := (csℚ.mem_parabolic_iff_exists_wordProd_eq (J := {i₀}) (w := u)).mp huμ
    have hcl : ∀ l : List bℚ.support, (∀ j ∈ l, j ∈ ({i₀} : Set bℚ.support)) →
        csℚ.wordProd l = 1 ∨ csℚ.wordProd l = csℚ.simple i₀ := by
      intro l
      induction l with
      | nil => intro _; exact Or.inl csℚ.wordProd_nil
      | cons a t ih =>
        intro hmem
        have ha : a = i₀ := hmem a (by simp)
        subst ha
        rcases ih fun j hj ↦ hmem j (by simp [hj]) with ht1 | hts
        · right; rw [csℚ.wordProd_cons, ht1, mul_one]
        · left; rw [csℚ.wordProd_cons, hts, csℚ.simple_mul_simple_self]
    rcases hcl ω hωJ with h1 | hs
    · exact absurd (hωeq.symm.trans h1) hu1
    · refine ⟨g⁻¹, i₀, ?_⟩
      have hu_eq : u = csℚ.simple i₀ := hωeq.symm.trans hs
      have h' : g⁻¹ * u * g = g⁻¹ * csℚ.simple i₀ * g := by rw [hu_eq]
      simpa [u, csℚ, mul_assoc] using h'
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at huμ
    let csℚ := TauCeti.weylCoxeterSystem Pℚ bℚ
    obtain ⟨ω, hωJ, hωeq⟩ := (csℚ.mem_parabolic_iff_exists_wordProd_eq (J := ∅) (w := u)).mp huμ
    cases ω with
    | nil => exact absurd (hωeq.symm.trans csℚ.wordProd_nil) hu1
    | cons a t => exact absurd (hωJ a (by simp)) (by simp)

/-- **Codimension `≥ 2` for non-reflection Weyl elements**: if `w ∈ P.weylGroup` is neither `1`
nor a Coxeter reflection of `TauCeti.weylCoxeterSystem P b`, then
`dim_F (range (1 - weylCoweightEquiv P w)) ≥ 2`. -/
theorem two_le_finrank_range_sub_weylCoweightEquiv {w : P.weylGroup} (hw1 : w ≠ 1)
    (hrefl : ¬ (TauCeti.weylCoxeterSystem P b).IsReflection w) :
    2 ≤ Module.finrank F
      (LinearMap.range (LinearMap.id - (weylCoweightEquiv P w).toLinearMap)) := by
  classical
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ F)
  let _ : Module ℚ N := Module.compHom N (algebraMap ℚ F)
  let _ : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : IsScalarTower ℚ F N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : FiniteDimensional F M := finiteDimensional_weight P
  have _ : FiniteDimensional F N := finiteDimensional_coweight P
  let Pℚ := P.restrictScalars' ℚ
  have _ : Pℚ.IsCrystallographic := restrictScalarsRat_isCrystallographic P
  have _ : Pℚ.IsReduced := restrictScalarsRat_isReduced P
  have _ : FiniteDimensional ℚ (Submodule.span ℚ (Set.range P.root)) := finiteDimensional_weight Pℚ
  let bℚ := baseRestrictRat P b
  let wℚ : Pℚ.weylGroup := weylGroupEquivRat P w
  have hwℚ1 : wℚ ≠ 1 := fun h ↦ hw1 ((weylGroupEquivRat P).injective (h.trans (map_one _).symm))
  have hreflℚ : ¬ (TauCeti.weylCoxeterSystem Pℚ bℚ).IsReflection wℚ := by
    rintro ⟨g, i, hgi⟩
    apply hrefl
    refine ⟨(weylGroupEquivRat P).symm g, ⟨i.1, i.2⟩, ?_⟩
    apply (weylGroupEquivRat P).injective
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, weylCoxeterSystem_simple,
      weylGroupEquivRat_ofIdx]
    simpa [weylCoxeterSystem_simple] using hgi
  let Tℚ : Submodule.span ℚ (Set.range P.root) →ₗ[ℚ] Submodule.span ℚ (Set.range P.root) :=
    LinearMap.id - (wℚ : RootPairing.Aut Pℚ).weightEquiv.toLinearMap
  have hrkℚ : 2 ≤ Module.finrank ℚ (LinearMap.range Tℚ) := by
    by_contra hlt
    have hle1 : Module.finrank ℚ (LinearMap.range Tℚ) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hbot := Submodule.finrank_eq_zero.mp h0
      apply hwℚ1
      apply Subtype.ext
      apply RootPairing.Equiv.weightHom_injective Pℚ
      apply LinearEquiv.toLinearMap_injective
      ext y
      have hmem : Tℚ y ∈ LinearMap.range Tℚ := LinearMap.mem_range_self Tℚ y
      rw [hbot, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val (sub_eq_zero.mp hmem).symm
    · exact hreflℚ (isReflection_of_finrank_range_sub_eq_one_rat Pℚ bℚ hwℚ1 h1)
  let TM : M →ₗ[F] M := LinearMap.id - (w : RootPairing.Aut P).weightEquiv.toLinearMap
  have hrkM : 2 ≤ Module.finrank F (LinearMap.range TM) := by
    have hcompat : ∀ y : Submodule.span ℚ (Set.range P.root),
        ((Tℚ y : _) : M) = TM (y : M) := by
      intro y
      change (y : M) - ((wℚ • y : _) : M) = (y : M) - w • (y : M)
      rw [weylGroupEquivRat_smul]
    have hspanℚ : Submodule.span ℚ (P.root '' (b.support : Set ι)) =
        Submodule.span ℚ (Set.range P.root) := by
      apply le_antisymm
      · exact Submodule.span_mono (Set.image_subset_range _ _)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rcases b.root_mem_or_neg_mem i with hpos | hneg
        · exact AddSubmonoid.closure_le.mpr (fun _ hx ↦ Submodule.subset_span hx) hpos
        · have hneg' : -P.root i ∈ Submodule.span ℚ (P.root '' (b.support : Set ι)) :=
            AddSubmonoid.closure_le.mpr (fun _ hx ↦ Submodule.subset_span hx) hneg
          simpa using Submodule.neg_mem _ hneg'
    have hspanF : Submodule.span F (P.root '' (b.support : Set ι)) = ⊤ := by
      rw [← RootPairing.IsRootSystem.span_root_eq_top (P := P)]
      apply le_antisymm
      · exact Submodule.span_mono (Set.image_subset_range _ _)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hiℚ : P.root i ∈ Submodule.span ℚ (P.root '' (b.support : Set ι)) := by
          rw [hspanℚ]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_le_restrictScalars ℚ F _ hiℚ
    let bF : Module.Basis (b.support : Set ι) F M :=
      Module.Basis.mk b.linearIndepOn_root.linearIndependent (by
        rw [← Set.image_eq_range]
        exact hspanF.ge)
    let bℚ' : Module.Basis (bℚ.support : Set ι) ℚ (Submodule.span ℚ (Set.range P.root)) :=
      Module.Basis.mk (v := fun k : (bℚ.support : Set ι) ↦ Pℚ.root k)
        bℚ.linearIndepOn_root.linearIndependent (by
          intro ⟨x, hx⟩ _
          rw [← hspanℚ] at hx
          have hmap : (Submodule.span ℚ (Set.range fun k : (bℚ.support : Set ι) ↦ Pℚ.root k)).map
              (Submodule.span ℚ (Set.range P.root)).subtype =
              Submodule.span ℚ (P.root '' (b.support : Set ι)) := by
            rw [Submodule.map_span]
            congr 1
            ext m
            simp [Set.mem_image, bℚ, baseRestrictRat, Pℚ]
          rw [← hmap] at hx
          obtain ⟨y, hy, hyx⟩ := hx
          exact (Subtype.ext hyx : y = ⟨x, _⟩) ▸ hy)
    have hrepr : ∀ y : Submodule.span ℚ (Set.range P.root), ∀ i : (b.support : Set ι),
        bF.coord i (y : M) = algebraMap ℚ F (bℚ'.coord i y) := by
      intro y i
      have hy : (y : M) = ∑ j : (b.support : Set ι), algebraMap ℚ F (bℚ'.coord j y) • bF j := by
        have h1 := congrArg Subtype.val (bℚ'.sum_repr y).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [algebraMap_smul]
        congr 1
        have h1' : bF j = P.root j := by simp [bF]
        have h2' : bℚ' j = Pℚ.root j := Module.Basis.mk_apply _ _ j
        rw [h1', h2']
        rfl
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, Module.Basis.coord_apply, Finsupp.single_apply]
    let eℚ := Module.finBasis ℚ (LinearMap.range Tℚ)
    let v : Fin (Module.finrank ℚ (LinearMap.range Tℚ)) → LinearMap.range TM := fun k ↦
      ⟨(eℚ k).1.1, by
        obtain ⟨y, hy⟩ := (eℚ k).2
        exact ⟨y.1, by rw [← hcompat, hy]⟩⟩
    have hvli : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcoord : ∀ i : (b.support : Set ι),
          ∑ k, c k * algebraMap ℚ F (bℚ'.coord i (eℚ k).1) = 0 := by
        intro i
        have h0 := congrArg (fun z : LinearMap.range TM ↦ bF.coord i z.1) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
          smul_eq_mul, ZeroMemClass.coe_zero, map_zero] at h0
        simpa only [v, hrepr] using h0
      let f : (Fin (Module.finrank ℚ (LinearMap.range Tℚ)) → ℚ) →ₗ[ℚ]
          (↥(b.support : Set ι) → ℚ) :=
        { toFun := fun d i ↦ ∑ k, d k * bℚ'.coord i (eℚ k).1
          map_add' := fun d₁ d₂ ↦ funext fun i ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r d ↦ funext fun i ↦ by
            simp [mul_assoc, Finset.mul_sum] }
      have hfker : LinearMap.ker f = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro d hd
        have hsum : ∑ k, d k • eℚ k = 0 := by
          apply Subtype.ext
          apply bℚ'.repr.injective
          ext i
          have hi : f d i = 0 := congrFun hd i
          have hci : bℚ'.coord i (∑ k, d k • (eℚ k).1) = 0 := by
            simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul] using hi
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
            map_zero, Finsupp.zero_apply, Module.Basis.coord_apply] using hci
        exact funext ((Fintype.linearIndependent_iff.mp eℚ.linearIndependent) d hsum)
      obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hfker
      intro l
      have hsum0 : ∑ i : (b.support : Set ι),
          (∑ k, c k * algebraMap ℚ F (bℚ'.coord i (eℚ k).1)) *
            algebraMap ℚ F (g (Pi.single i 1) l) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hcoord i, zero_mul]
      have hswap : ∑ k, c k * algebraMap ℚ F
          (∑ i : (b.support : Set ι), bℚ'.coord i (eℚ k).1 * g (Pi.single i 1) l) = 0 := by
        rw [← hsum0]
        simp only [Finset.sum_mul, mul_assoc, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hdelta : ∀ k, (∑ i : (b.support : Set ι), bℚ'.coord i (eℚ k).1 * g (Pi.single i 1) l) =
          if l = k then 1 else 0 := by
        intro k
        have hfk : f (Pi.single k 1) =
            ∑ i : (b.support : Set ι), bℚ'.coord i (eℚ k).1 • Pi.single i 1 := by
          ext j
          simp [f, Pi.single_apply]
        have hgf : g (f (Pi.single k 1)) l =
            (Pi.single k (1 : ℚ) : Fin (Module.finrank ℚ (LinearMap.range Tℚ)) → ℚ) l := by
          simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
            congrFun (DFunLike.congr_fun hg (Pi.single k 1)) l
        rw [hfk, map_sum] at hgf
        simpa [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] using hgf
      simp_rw [hdelta] at hswap
      simpa using hswap
    have hcard := hvli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    exact hrkℚ.trans hcard
  let TN : N →ₗ[F] N := LinearMap.id - (weylCoweightEquiv P w).toLinearMap
  have hfin_eq : Module.finrank F (LinearMap.range TM) = Module.finrank F (LinearMap.range TN) := by
    let eN : N ≃ₗ[F] Module.Dual F M :=
      LinearEquiv.ofBijective P.toLinearMap.flip
        (LinearMap.IsPerfPair.bijective_right P.toLinearMap)
    let TM' : M →ₗ[F] M := LinearMap.id - (w⁻¹ : RootPairing.Aut P).weightEquiv.toLinearMap
    have hconj : eN.toLinearMap ∘ₗ TN = TM'.dualMap ∘ₗ eN.toLinearMap := by
      ext n m
      simp only [eN, TN, TM', LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.ofBijective_apply, LinearMap.flip_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.dualMap_apply, map_sub]
      congr 1
      have h := toLinearMap_smul_weylCoweightEquiv P w ((w⁻¹ : P.weylGroup) • m) n
      change (P.toLinearMap m) ((weylCoweightEquiv P w) n) =
        (P.toLinearMap ((w⁻¹ : P.weylGroup) • m)) n
      simpa [smul_inv_smul] using h
    have hrk1 :
        Module.finrank F (LinearMap.range TN) = Module.finrank F (LinearMap.range TM'.dualMap) := by
      have h1 : (LinearMap.range TN).map eN.toLinearMap = LinearMap.range TM'.dualMap := by
        rw [← LinearMap.range_comp, hconj, LinearMap.range_comp,
          LinearMap.range_eq_top.mpr eN.surjective, Submodule.map_top]
      rw [← h1]
      exact (LinearEquiv.finrank_map_eq eN (LinearMap.range TN)).symm
    have hrk2 :
        Module.finrank F (LinearMap.range TM'.dualMap) =
          Module.finrank F (LinearMap.range TM') := by
      have hker : Module.finrank F (LinearMap.ker TM'.dualMap) =
          Module.finrank F (M ⧸ LinearMap.range TM') := by
        rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
        exact (Submodule.dualQuotEquivDualAnnihilator (LinearMap.range TM')).symm.finrank_eq.trans
          Subspace.dual_finrank_eq
      have h1 := LinearMap.finrank_range_add_finrank_ker TM'.dualMap
      have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range TM')
      rw [Subspace.dual_finrank_eq, hker] at h1
      omega
    have hrk3 :
        Module.finrank F (LinearMap.range TM') = Module.finrank F (LinearMap.range TM) := by
      have hfac : TM' = -((w⁻¹ : RootPairing.Aut P).weightEquiv.toLinearMap ∘ₗ TM) := by
        ext m
        simp only [TM', TM, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
          LinearMap.neg_apply, LinearMap.comp_apply, map_sub]
        have hmul : (w⁻¹ : RootPairing.Aut P).weightEquiv ((w : RootPairing.Aut P).weightEquiv m) =
            m := by
          change ((w⁻¹ : P.weylGroup) • (w • m)) = m
          rw [inv_smul_smul]
        rw [hmul, neg_sub]
      rw [hfac, LinearMap.range_neg, LinearMap.range_comp]
      exact LinearEquiv.finrank_map_eq (w⁻¹ : RootPairing.Aut P).weightEquiv (LinearMap.range TM)
    omega
  exact hrkM.trans_eq hfin_eq

/-- If `x ≠ y` in `P.weylGroup` and `x⁻¹ * y` is not a Coxeter reflection (in particular, if
`x` and `y` are Bruhat-incomparable), then there exist `v₁, v₂ ∈ N` such that
`x(v₁) - y(v₁)` and `x(v₂) - y(v₂)` are linearly independent over `F`. -/
theorem exists_linearIndependent_sub_weylCoweightEquiv {x y : P.weylGroup} (hxy : x ≠ y)
    (hrefl : ¬ (TauCeti.weylCoxeterSystem P b).IsReflection (x⁻¹ * y)) :
    ∃ v₁ v₂ : N, LinearIndependent F
      ![weylCoweightEquiv P x v₁ - weylCoweightEquiv P y v₁,
        weylCoweightEquiv P x v₂ - weylCoweightEquiv P y v₂] := by
  have _ : FiniteDimensional F N := finiteDimensional_coweight P
  have hw1 : x⁻¹ * y ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
  let S := LinearMap.range (LinearMap.id - (weylCoweightEquiv P (x⁻¹ * y)).toLinearMap)
  have hrk : 2 ≤ Module.finrank F S := two_le_finrank_range_sub_weylCoweightEquiv P b hw1 hrefl
  let B := Module.finBasis F S
  let idx0 : Fin (Module.finrank F S) := ⟨0, by omega⟩
  let idx1 : Fin (Module.finrank F S) := ⟨1, by omega⟩
  obtain ⟨v₁, hv₁⟩ := (B idx0).2
  obtain ⟨v₂, hv₂⟩ := (B idx1).2
  refine ⟨v₁, v₂, ?_⟩
  have hli01 : LinearIndependent F ![(B idx0 : N), (B idx1 : N)] := by
    have hinj : Function.Injective ![idx0, idx1] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso; have := congrArg Fin.val hab; norm_num [idx0, idx1] at this
      · exfalso; have := congrArg Fin.val hab; norm_num [idx0, idx1] at this
      · rfl
    have h1 := (B.linearIndependent.comp ![idx0, idx1] hinj).map' S.subtype S.ker_subtype
    convert h1 using 1
    ext k; fin_cases k <;> rfl
  have hliX := hli01.map' (weylCoweightEquiv P x).toLinearMap (LinearEquiv.ker _)
  have h0 : weylCoweightEquiv P x (B idx0 : N) =
      weylCoweightEquiv P x v₁ - weylCoweightEquiv P y v₁ := by
    rw [← hv₁]
    simp [← weylCoweightEquiv_mul]
  have h1 : weylCoweightEquiv P x (B idx1 : N) =
      weylCoweightEquiv P x v₂ - weylCoweightEquiv P y v₂ := by
    rw [← hv₂]
    simp [← weylCoweightEquiv_mul]
  convert hliX using 1
  ext k
  fin_cases k
  · exact h0.symm
  · exact h1.symm

omit [P.IsRootSystem] in
/-- Two Bruhat-incomparable elements `x, y` satisfy `x ≠ y` and `¬ IsReflection (x⁻¹ * y)`. -/
theorem not_isReflection_inv_mul_of_incomparable {x y : P.weylGroup}
    (h1 : ¬ (TauCeti.weylCoxeterSystem P b).BruhatLE x y)
    (h2 : ¬ (TauCeti.weylCoxeterSystem P b).BruhatLE y x) :
    x ≠ y ∧ ¬ (TauCeti.weylCoxeterSystem P b).IsReflection (x⁻¹ * y) := by
  let cs := TauCeti.weylCoxeterSystem P b
  refine ⟨fun h ↦ h1 (h ▸ cs.bruhatLE_refl x), fun hrefl ↦ ?_⟩
  obtain ⟨g, i, hgi⟩ := hrefl
  have hconj : cs.IsReflection (y * x⁻¹) := by
    refine ⟨x * g, i, ?_⟩
    have h1' : y * x⁻¹ = x * (x⁻¹ * y) * x⁻¹ := by group
    rw [h1', hgi]
    dsimp only [cs]
    group
  have hstep := cs.bruhatStep_or_bruhatStep_mul_left hconj x
  simp only [inv_mul_cancel_right] at hstep
  rcases hstep with hlt | hgt
  · exact h1 hlt.bruhatLE
  · exact h2 hgt.bruhatLE

end CodimensionTwo

end SoergelBimodule
