module

public import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy
public import PaperLib.GroupTheory.Coxeter.SmallRootBipodality.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.GroupTheory.Coxeter.DihedralBruhat
import TauCeti.GroupTheory.Coxeter.Geometric.RankTwo

/-!
# Dihedral Parameterization and Lorentzian Descent for Small-Root Bipodality

This helper module proves the Coxeter-geometric ingredients for the even-order finite dihedral
case of Dyer's (2022) bipodality theorem (`PaperLib.GroupTheory.Coxeter.SmallRootBipodality`):

## Main declarations

* `CoxeterSystem.not_mem_rootInversions_of_mem_posSubRoots`: minimal right coset representatives
  invert no positive roots of `H`.
* `CoxeterSystem.geometricForm_lt_one_of_mem_rootInversions`: `B(τ, α_k) < 1` for `τ ∈ Φ(w)` when
  `w ∈ minRightCosetReps (parabolic J)` and `k ∈ J`.
* `CoxeterSystem.linearMap_nonpos_of_posSubRoots`: cone nonpositivity transfer from canonical
  simple roots to all positive roots of a reflection subgroup.
* `CoxeterSystem.exists_finite_dihedral_basis_of_single`: explicit trigonometric parameterization
  of a finite maximal dihedral reflection subgroup containing a simple root.
* `CoxeterSystem.lorentzian_descent_bound`: Lorentzian 3D descent angle bound for `4 ≤ M i j`.

## Source correspondence

* Dyer (2022), *Bipodality of small roots*: reflection-subgroup cone and Lorentzian 3D descent
  supporting `PaperLib.GroupTheory.Coxeter.SmallRootBipodality`.
-/

public section

namespace CoxeterSystem

section CoxeterHelpers

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Reflection-subgroup cone, finite dihedral parameterization, and Lorentzian descent -/

/-- A minimal right coset representative `w ∈ cs.minRightCosetReps H` has no positive root of `H`
in its root inversion set. -/
theorem not_mem_rootInversions_of_mem_posSubRoots {H : Subgroup W} {w : W}
    (hw : w ∈ cs.minRightCosetReps H) {β : B →₀ ℝ} (hβ : β ∈ cs.posSubRoots H) :
    β ∉ cs.rootInversions w := fun hinv ↦ by
  have hmem : (cs.reflectionOfPosRoot ⟨β, hβ.1⟩).1 ∈ cs.subLeftInversions H w :=
    cs.mem_subLeftInversions.mpr
      ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff w ⟨β, hβ.1⟩).mpr hinv, hβ.2⟩
  rw [cs.mem_minRightCosetReps.mp hw] at hmem; exact hmem

/-- For `w ∈ cs.minRightCosetReps (cs.parabolic J)` and `k ∈ J`, every `τ ∈ cs.rootInversions w`
satisfies `M.geometricForm τ (Finsupp.single k 1) < 1`. -/
theorem geometricForm_lt_one_of_mem_rootInversions {J : Set B} {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic J)) {k : B} (hk : k ∈ J) {τ : B →₀ ℝ}
    (hτ : τ ∈ cs.rootInversions w) : M.geometricForm τ (Finsupp.single k 1) < 1 := by
  by_contra hge; push Not at hge
  have hαP : Finsupp.single k 1 ∈ cs.posSubRoots (cs.parabolic J) :=
    ⟨cs.single_mem_posGeometricRoots k,
      by rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic hk⟩
  have hτpos := cs.rootInversions_subset_posGeometricRoots w hτ
  have hdom : cs.Dominates (Finsupp.single k 1) τ :=
    (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm (cs.single_mem_posGeometricRoots k)
      hτpos).mpr ⟨by rw [cs.rootDepth_single]; exact Nat.zero_le _, by rwa [M.geometricForm_comm]⟩
  exact cs.not_mem_rootInversions_of_mem_posSubRoots hw hαP
    ((cs.dominates_iff_forall_mem_rootInversions (cs.single_mem_posGeometricRoots k) hτpos).mp
      hdom w hτ)

/-- If `U` is a submodule containing all roots of `R ⊆ T`, then `w(v) - v ∈ U` for every
`w ∈ Subgroup.closure R`. -/
theorem geometricRepresentation_sub_mem_of_closure {U : Submodule ℝ (B →₀ ℝ)} {R : Set W}
    (hR : ∀ t ∈ R, ∃ γ : cs.posGeometricRoots, γ.1 ∈ U ∧ (cs.reflectionOfPosRoot γ).1 = t)
    {w : W} (hw : w ∈ Subgroup.closure R) (v : B →₀ ℝ) :
    cs.geometricRepresentation w v - v ∈ U := by
  let K : Subgroup W :=
    { carrier := {x : W | ∀ u : B →₀ ℝ, cs.geometricRepresentation x u - u ∈ U}
      one_mem' := fun _ ↦ by simp
      mul_mem' := fun {x y} hx hy u ↦ by
        rw [map_mul, mul_apply_eq_comp,
          ← sub_add_sub_cancel (cs.geometricRepresentation x (cs.geometricRepresentation y u))
            (cs.geometricRepresentation y u) u]
        exact U.add_mem (hx _) (hy u)
      inv_mem' := fun {x} hx u ↦ by
        rw [show cs.geometricRepresentation x⁻¹ u - u =
            -(cs.geometricRepresentation x (cs.geometricRepresentation x⁻¹ u) -
              cs.geometricRepresentation x⁻¹ u) by rw [Representation.self_inv_apply, neg_sub]]
        exact U.neg_mem (hx _) }
  exact ((Subgroup.closure_le K).mpr fun t ht u ↦ by
    obtain ⟨γ, hγU, rfl⟩ := hR t ht
    rw [cs.geometricRepresentation_reflectionOfPosRoot_apply, sub_sub_cancel_left, ← neg_smul]
    exact U.smul_mem _ hγU) hw v

private lemma reflectionOfPosRoot_geometricRepresentation_of_pos' (w : W) (β : cs.posGeometricRoots)
    (hpos : cs.geometricRepresentation w β.1 ∈ cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation w β.1, hpos⟩).1 =
      w * (cs.reflectionOfPosRoot β).1 * w⁻¹ := by
  obtain ⟨u, i, hui⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp β.2).1
  have horb : cs.geometricRepresentation (w * u) (Finsupp.single i 1) =
      cs.geometricRepresentation w β.1 := by rw [map_mul, mul_apply_eq_comp, hui]
  rw [cs.reflectionOfPosRoot_coe_of_eq horb, cs.reflectionOfPosRoot_coe_of_eq hui]; group

/-- If a linear functional is nonpositive on all canonical simple roots of a reflection subgroup
`H`, then it is nonpositive on all positive roots of `H`. -/
theorem linearMap_nonpos_of_posSubRoots {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    (Φ : (B →₀ ℝ) →ₗ[ℝ] ℝ) (hΦ : ∀ β ∈ cs.canonicalSimpleRoots H, Φ β ≤ 0) :
    ∀ γ ∈ cs.posSubRoots H, Φ γ ≤ 0 := by
  let csH := cs.reflectionSubgroupSystem hH
  suffices h : ∀ (n : ℕ) (γ : B →₀ ℝ) (hγ : γ ∈ cs.posSubRoots H),
      csH.length ⟨(cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).1, hγ.2⟩ = n → Φ γ ≤ 0 from
    fun γ hγ ↦ h _ γ hγ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hγ hlen
    by_cases hcan : γ ∈ cs.canonicalSimpleRoots H
    · exact hΦ γ hcan
    · set sγ : H := ⟨(cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).1, hγ.2⟩
      have hsγ_R : csH.IsReflection sγ :=
        (cs.reflectionSubgroupSystem_isReflection_iff hH sγ).mpr
          (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).2
      obtain ⟨μ, b, hred, hprod⟩ := hsγ_R.exists_isReduced_palindrome
      cases μ with
      | nil =>
        exfalso; apply hcan
        have h1 : sγ = csH.simple b := by simpa using hprod.symm
        exact ⟨hγ.1, by
          have : sγ.1 = b.1 := by rw [h1, cs.reflectionSubgroupSystem_simple]
          exact this ▸ b.2⟩
      | cons k μ' =>
        set ω := (k :: μ') ++ [b] ++ (k :: μ').reverse
        have hlen_ω : csH.length sγ = ω.length := by rw [← hprod]; exact hred
        have hk_inv : csH.simple k ∈ csH.leftInversions sγ := by
          rw [← hprod, csH.leftInversions_eq_setOf_mem_leftInvSeq hred]
          exact List.mem_iff_getElem.mpr ⟨0, by simp [ω], by simp [csH.getElem_leftInvSeq, ω]⟩
        have hk_sub : k.1 ∈ cs.leftInversions sγ.1 := by
          have hsub : k.1 ∈ cs.subLeftInversions H sγ.1 := by
            rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH sγ]
            exact ⟨csH.simple k, hk_inv, cs.reflectionSubgroupSystem_simple hH k⟩
          exact (cs.mem_subLeftInversions.mp hsub).1
        have hk_can := cs.mem_canonicalGenerators.mp k.2
        let δ : cs.posGeometricRoots := cs.reflectionOfPosRoot.symm ⟨k.1, hk_can.1⟩
        have hδ_eq : (cs.reflectionOfPosRoot δ).1 = k.1 := by simp [δ]
        have hδ_can : δ.1 ∈ cs.canonicalSimpleRoots H :=
          (cs.mem_canonicalSimpleRoots_iff δ).mpr (hδ_eq.symm ▸ k.2)
        have hδ_ne : δ.1 ≠ γ := fun heq ↦ hcan (heq ▸ hδ_can)
        have hδ_inv : δ.1 ∈ cs.rootInversions sγ.1 :=
          (cs.mem_leftInversions_reflectionOfPosRoot_iff sγ.1 δ).mp (hδ_eq.symm ▸ hk_sub)
        have hB_pos : 0 < M.geometricForm δ.1 γ := by
          have hneg : cs.geometricRepresentation sγ.1⁻¹ δ.1 < 0 :=
            (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hδ_inv).2).2
          rw [(cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).2.inv,
            cs.geometricRepresentation_reflectionOfPosRoot_apply] at hneg
          by_contra hle; push Not at hle
          rw [M.geometricForm_comm] at hle
          have h0 : 0 < δ.1 - (2 * M.geometricForm γ δ.1) • γ := by
            rw [show δ.1 - (2 * M.geometricForm γ δ.1) • γ =
                δ.1 + (-(2 * M.geometricForm γ δ.1)) • γ by module]
            exact add_pos_of_pos_of_nonneg (cs.mem_posGeometricRoots.mp δ.2).2
              (smul_nonneg (by linarith) (cs.mem_posGeometricRoots.mp hγ.1).2.le)
          exact lt_asymm h0 hneg
        have hγ_notinv : γ ∉ cs.rootInversions k.1 := fun hmem ↦ by
          have hEq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter δ).mp hδ_can
          rw [hδ_eq] at hEq
          exact hδ_ne (Set.mem_singleton_iff.mp (hEq ▸ ⟨hmem, hγ⟩)).symm
        set γ' := cs.geometricRepresentation k.1 γ
        have hγ'_pos : γ' ∈ cs.posGeometricRoots := by
          have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff k.1).mpr
            (cs.mem_posGeometricRoots.mp hγ.1).1
          exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr fun hneg ↦
            hγ_notinv (cs.mem_rootInversions.mpr ⟨hγ.1, by rwa [hk_can.1.inv]⟩)
        have hγ'_refl : (cs.reflectionOfPosRoot ⟨γ', hγ'_pos⟩).1 = k.1 * sγ.1 * k.1 := by
          simpa [γ', sγ, hk_can.1.inv] using
            cs.reflectionOfPosRoot_geometricRepresentation_of_pos' k.1 ⟨γ, hγ.1⟩ hγ'_pos
        have hγ'_H : γ' ∈ cs.posSubRoots H :=
          ⟨hγ'_pos, hγ'_refl ▸ mul_mem (mul_mem hk_can.2.1 hγ.2) hk_can.2.1⟩
        set sγ' : H := ⟨(cs.reflectionOfPosRoot ⟨γ', hγ'_pos⟩).1, hγ'_H.2⟩
        have hsγ'_eq : sγ' = csH.wordProd (μ' ++ [b] ++ μ'.reverse) := Subtype.ext <| by
          have h1 : sγ.1 = k.1 * (csH.wordProd (μ' ++ [b] ++ μ'.reverse)).1 * k.1 := by
            have h2 : sγ =
                csH.simple k * csH.wordProd (μ' ++ [b] ++ μ'.reverse) * csH.simple k := by
              rw [← hprod]
              simp only [ω, List.cons_append, List.reverse_cons, csH.wordProd_append,
                csH.wordProd_cons, csH.wordProd_nil, mul_one, mul_assoc]
            simpa [csH, cs.reflectionSubgroupSystem_simple] using congrArg Subtype.val h2
          rw [hγ'_refl, h1]
          simp only [← mul_assoc]
          rw [hk_can.1.mul_self, one_mul, mul_assoc, hk_can.1.mul_self, mul_one]
        have hlen' : csH.length sγ' < n := by
          rw [← hlen, hlen_ω, hsγ'_eq]
          calc csH.length (csH.wordProd (μ' ++ [b] ++ μ'.reverse))
              ≤ (μ' ++ [b] ++ μ'.reverse).length := csH.length_wordProd_le _
            _ < ω.length := by simp [ω]
        have hγ_eq : γ = γ' + (2 * M.geometricForm δ.1 γ) • δ.1 := by
          have : γ' = γ - (2 * M.geometricForm δ.1 γ) • δ.1 := by
            dsimp only [γ']; rw [← hδ_eq, cs.geometricRepresentation_reflectionOfPosRoot_apply]
          rw [this]; module
        rw [hγ_eq, map_add, map_smul, smul_eq_mul]
        nlinarith only [ih _ hlen' γ' hγ'_H rfl, hΦ δ.1 hδ_can, hB_pos]

private lemma not_collinear_of_abs_lt_one {α β : B →₀ ℝ}
    (hα : α ∈ cs.geometricRoots) (hβ : β ∈ cs.geometricRoots)
    (habs : |M.geometricForm α β| < 1) : ¬ ∃ c : ℝ, β = c • α := fun ⟨c, hc⟩ ↦ by
  have hαα := cs.geometricForm_self_of_mem_geometricRoots hα
  have h1 := cs.geometricForm_self_of_mem_geometricRoots hβ
  rw [hc, map_smul, map_smul, LinearMap.smul_apply, hαα, smul_eq_mul, smul_eq_mul, mul_one] at h1
  have h2 : M.geometricForm α β = c := by rw [hc, map_smul, hαα, smul_eq_mul, mul_one]
  rw [h2] at habs; rcases mul_self_eq_one_iff.mp h1 with rfl | rfl <;> norm_num at habs

private lemma finite_maxDihedral_of_abs_lt_one {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (habs : |M.geometricForm α β| < 1) :
    (cs.maxDihedralSubgroup α β : Set W).Finite := by
  classical
  have hαg := (cs.mem_posGeometricRoots.mp hα).1
  have hβg := (cs.mem_posGeometricRoots.mp hβ).1
  have hαα := cs.geometricForm_self_of_mem_geometricRoots hαg
  have hββ := cs.geometricForm_self_of_mem_geometricRoots hβg
  set D := cs.maxDihedralSubgroup α β
  have hD : cs.IsMaxDihedralReflectionSubgroup D :=
    cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup hαg hβg
      (cs.not_collinear_of_abs_lt_one hαg hβg habs)
  by_contra hinf
  obtain ⟨s₁, s₂, hs12, hcan⟩ := Set.ncard_eq_two.mp hD.1.2
  let δ₁ := cs.reflectionOfPosRoot.symm ⟨s₁, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  let δ₂ := cs.reflectionOfPosRoot.symm ⟨s₂, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  have hδ₁ : (cs.reflectionOfPosRoot δ₁).1 = s₁ := by simp [δ₁]
  have hδ₂ : (cs.reflectionOfPosRoot δ₂).1 = s₂ := by simp [δ₂]
  let i₁ : cs.canonicalGenerators D := ⟨s₁, by rw [hcan]; simp⟩
  let i₂ : cs.canonicalGenerators D := ⟨s₂, by rw [hcan]; simp⟩
  have hi12 : i₁ ≠ i₂ := fun h ↦ hs12 (congrArg Subtype.val h)
  let csD := cs.reflectionSubgroupSystem hD.1.1
  have hord0 : orderOf (csD.simple i₁ * csD.simple i₂) = 0 := by_contra fun hne0 ↦ by
    let e : Fin 2 ≃ cs.canonicalGenerators D :=
      { toFun := fun b ↦ if b = 0 then i₁ else i₂, invFun := fun x ↦ if x = i₁ then 0 else 1
        left_inv := fun b ↦ by fin_cases b <;> simp [hi12.symm]
        right_inv := fun x ↦ (hcan ▸ x.2 : x.1 ∈ ({s₁, s₂} : Set W)).elim
          (fun h ↦ by simp [show x = i₁ from Subtype.ext h])
          (fun h ↦ by simp [show x = i₂ from Subtype.ext h, hi12.symm]) }
    let M2 := (cs.reflectionSubgroupMatrix D).reindex e.symm; let csD2 := csD.reindex e.symm
    have hM01 : M2 0 1 = orderOf (csD.simple i₁ * csD.simple i₂) := by
      rw [← csD2.orderOf_simple_mul_simple 0 1]; rfl
    have hMne1 : M2 0 1 ≠ 1 := M2.off_diagonal 0 1 (by decide)
    have hM2_eq : M2 = CoxeterMatrix.I (M2 0 1 - 2) := by
      ext a b; fin_cases a <;> fin_cases b
      · simp [CoxeterMatrix.I]
      · change M2 0 1 = M2 0 1 - 2 + 2; omega
      · change M2 1 0 = M2 0 1 - 2 + 2; rw [M2.symmetric 1 0]; omega
      · simp [CoxeterMatrix.I]
    have : Finite D :=
      (hM2_eq ▸ csD2 : CoxeterSystem (CoxeterMatrix.I (M2 0 1 - 2)) D).finite_dihedral
    exact hinf (Set.toFinite (D : Set W))
  have hdom : cs.Dominates (-δ₁.1) δ₂.1 := ⟨cs.neg_mem_geometricRoots_iff.mpr
      (cs.mem_posGeometricRoots.mp δ₁.2).1, (cs.mem_posGeometricRoots.mp δ₂.2).1, fun w hw2 ↦ by
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff,
      cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
          (cs.mem_posGeometricRoots.mp δ₁.2).1)]
    intro hw1
    obtain ⟨⟨u, v⟩, huv, -⟩ := cs.existsUnique_mul_mem_minRightCosetReps hD.1.1 w⁻¹
    have hdesc (δ : cs.posGeometricRoots) (i : cs.canonicalGenerators D)
        (hi : i.1 = (cs.reflectionOfPosRoot δ).1)
        (hw : cs.geometricRepresentation w δ.1 ∈ cs.negGeometricRoots) : csD.IsLeftDescent u i := by
      have hinv : i.1 ∈ cs.subLeftInversions D w⁻¹ := cs.mem_subLeftInversions.mpr
        ⟨hi ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff w⁻¹ δ).mpr
          (cs.mem_rootInversions.mpr ⟨δ.2, by simpa using hw⟩),
         (cs.mem_canonicalGenerators.mp i.2).2.1⟩
      rw [← huv, cs.subLeftInversions_mul_mem_minRightCosetReps u.2 v.2,
        cs.subLeftInversions_eq_image_reflectionSubgroupSystem hD.1.1 u] at hinv
      obtain ⟨t, ht, hteq⟩ := hinv
      exact (csD.mem_leftInversions.mp ((Subtype.ext
        (hteq.trans (cs.reflectionSubgroupSystem_simple hD.1.1 i).symm) : t = csD.simple i) ▸ ht)).2
    have hd1 := hdesc δ₁ i₁ hδ₁.symm hw1; have hd2 := hdesc δ₂ i₂ hδ₂.symm hw2
    have huP : u ∈ csD.parabolic ({i₁, i₂} : Set (cs.canonicalGenerators D)) := by
      rw [show ({i₁, i₂} : Set (cs.canonicalGenerators D)) = Set.univ from Set.eq_univ_of_forall
        fun x ↦ (hcan ▸ x.2 : x.1 ∈ ({s₁, s₂} : Set W)).elim
          (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h)), csD.parabolic_univ]
      trivial
    have := csD.length_eq_orderOf_of_isLeftDescent_pair huP hd1 hd2
    have := csD.isLeftDescent_iff.mp hd1; omega⟩
  have hB12 : M.geometricForm δ₁.1 δ₂.1 ≤ -1 := by
    have h1 := (cs.dominates_iff_one_le_geometricForm_of_neg_pos
      (cs.neg_mem_negGeometricRoots_iff.mpr δ₁.2) δ₂.2).mp hdom
    rw [map_neg, LinearMap.neg_apply] at h1; linarith
  have hsum_le : M.geometricForm (δ₁.1 + δ₂.1) (δ₁.1 + δ₂.1) ≤ 0 := by
    have h1 := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp δ₁.2).1
    have h2 := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp δ₂.2).1
    simp only [map_add, LinearMap.add_apply, h1, h2, M.geometricForm_comm δ₂.1 δ₁.1]; linarith
  have hsum_span : δ₁.1 + δ₂.1 ∈ Submodule.span ℝ ({α, β} : Set (B →₀ ℝ)) :=
    Submodule.add_mem _
      ((cs.posSubRoots_maxDihedralSubgroup α β ▸
        cs.canonicalSimpleRoots_subset_posSubRoots D ⟨δ₁.2, by rw [hδ₁, hcan]; simp⟩).2)
      ((cs.posSubRoots_maxDihedralSubgroup α β ▸
        cs.canonicalSimpleRoots_subset_posSubRoots D ⟨δ₂.2, by rw [hδ₂, hcan]; simp⟩).2)
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp hsum_span
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0; push Not at h0
    have hsum0 : δ₁.1 + δ₂.1 = 0 := by rw [← hxy, h0.1, h0.2]; simp
    exact ne_of_gt (add_pos (cs.mem_posGeometricRoots.mp δ₁.2).2
      (cs.mem_posGeometricRoots.mp δ₂.2).2) hsum0
  have hsum_pos : 0 < M.geometricForm (δ₁.1 + δ₂.1) (δ₁.1 + δ₂.1) := by
    rw [← hxy]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hαα, hββ, M.geometricForm_comm β α, smul_eq_mul]
    have h1m : 0 < 1 - M.geometricForm α β ^ 2 := by
      have := abs_lt.mp habs; nlinarith only [this.1, this.2]
    rcases hxy_ne with hx | hy
    · have : 0 < (x + M.geometricForm α β * y) ^ 2 + (1 - M.geometricForm α β ^ 2) * y ^ 2 := by
        by_cases hy0 : y = 0
        · rw [hy0]; simpa using sq_pos_of_ne_zero hx
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1m (sq_pos_of_ne_zero hy0))
      nlinarith only [this]
    · have : 0 < (x + M.geometricForm α β * y) ^ 2 + (1 - M.geometricForm α β ^ 2) * y ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1m (sq_pos_of_ne_zero hy))
      nlinarith only [this]
  linarith

/-- Explicit sinusoidal parameterization of a finite maximal dihedral reflection subgroup
`cs.maxDihedralSubgroup (Finsupp.single k 1) γ` when `|B(α_k, γ)| < 1`. -/
theorem exists_finite_dihedral_basis_of_single {k : B} {γ : B →₀ ℝ}
    (hγ : γ ∈ cs.posGeometricRoots) (habs : |M.geometricForm (Finsupp.single k 1) γ| < 1) :
    let α := Finsupp.single k (1 : ℝ)
    let D := cs.maxDihedralSubgroup α γ
    ∃ (r : ℕ) (δ : B →₀ ℝ), 2 ≤ r ∧ δ ∈ cs.canonicalSimpleRoots D ∧
      cs.canonicalSimpleRoots D = {α, δ} ∧
      M.geometricForm α δ = -Real.cos (Real.pi / (r : ℝ)) ∧
      (∀ q < r,
        (Real.sin (((q + 1 : ℕ) : ℝ) * (Real.pi / (r : ℝ))) / Real.sin (Real.pi / (r : ℝ))) • α +
        (Real.sin ((q : ℝ) * (Real.pi / (r : ℝ))) / Real.sin (Real.pi / (r : ℝ))) • δ ∈
          cs.posSubRoots D) ∧
      (∀ η ∈ cs.posSubRoots D, ∃ q < r,
        η = (Real.sin (((q + 1 : ℕ) : ℝ) * (Real.pi / (r : ℝ))) /
            Real.sin (Real.pi / (r : ℝ))) • α +
          (Real.sin ((q : ℝ) * (Real.pi / (r : ℝ))) / Real.sin (Real.pi / (r : ℝ))) • δ) := by
  intro α D
  have hα : α ∈ cs.posGeometricRoots := cs.single_mem_posGeometricRoots k
  have hαg := (cs.mem_posGeometricRoots.mp hα).1
  have hγg := (cs.mem_posGeometricRoots.mp hγ).1
  have hD : cs.IsMaxDihedralReflectionSubgroup D :=
    cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup hαg hγg
      (cs.not_collinear_of_abs_lt_one hαg hγg habs)
  have hfin : (D : Set W).Finite := cs.finite_maxDihedral_of_abs_lt_one hα hγ habs
  have hαD : α ∈ cs.canonicalSimpleRoots D :=
    (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter ⟨α, hα⟩).mpr <| by
      have hsingle : cs.rootInversions (cs.simple k) = {α} := by
        simpa [α] using cs.rootInversions_mul_simple_of_not_isRightDescent
          (g := (1 : W)) (i := k) (by simp [CoxeterSystem.IsRightDescent])
      rw [cs.reflectionOfPosRoot_single, hsingle]
      exact Set.Subset.antisymm (fun _ h ↦ h.1)
        (Set.singleton_subset_iff.mpr ⟨rfl, cs.posSubRoots_maxDihedralSubgroup α γ ▸
          ⟨hα, Submodule.subset_span (Set.mem_insert _ _)⟩⟩)
  obtain ⟨a₀, b₀, v, hab₀, hMab₀, hv, hDconj, hΔD, hposD⟩ :=
    cs.exists_conj_parabolic_of_isMaxDihedral_finite hD hfin
  obtain ⟨a, b, hab, hMab, hα_eq, hΔ_ab, hpos_ab⟩ :
      ∃ a b : B, a ≠ b ∧ M a b ≠ 0 ∧ cs.geometricRepresentation v (Finsupp.single a 1) = α ∧
        cs.canonicalSimpleRoots D = {α, cs.geometricRepresentation v (Finsupp.single b 1)} ∧
        cs.posSubRoots D =
          cs.geometricRepresentation v '' cs.posSubRoots (cs.parabolic ({a, b} : Set B)) := by
    rcases (hΔD ▸ hαD : α ∈ ({cs.geometricRepresentation v (Finsupp.single a₀ 1),
        cs.geometricRepresentation v (Finsupp.single b₀ 1)} : Set (B →₀ ℝ))) with h1 | h1
    · exact ⟨a₀, b₀, hab₀, hMab₀, h1.symm, by rw [hΔD, h1], hposD⟩
    · exact ⟨b₀, a₀, hab₀.symm, by rwa [M.symmetric], h1.symm,
        by rw [hΔD, Set.pair_comm, h1], by rw [Set.pair_comm, hposD]⟩
  set r := M a b; set δ := cs.geometricRepresentation v (Finsupp.single b 1)
  have hr2 : 2 ≤ r := by have := M.off_diagonal a b hab; omega
  have hBαδ : M.geometricForm α δ = -Real.cos (Real.pi / (r : ℝ)) := by
    rw [← hα_eq, cs.geometricForm_geometricRepresentation, M.geometricForm_single_single]; simp [r]
  have hcoeff_sym : ∀ t ≤ r, M.dihedralCoeff a b (r - t) = M.dihedralCoeff a b t := fun t ht ↦ by
    rw [M.dihedralCoeff_eq_sin_div hr2, M.dihedralCoeff_eq_sin_div hr2]; congr 1
    rw [Nat.cast_sub ht, sub_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Real.sin_pi_sub]
  let ρ0 (q : ℕ) : B →₀ ℝ :=
    M.dihedralCoeff a b (q + 1) • Finsupp.single a 1 + M.dihedralCoeff a b q • Finsupp.single b 1
  have hvρ (q : ℕ) : cs.geometricRepresentation v (ρ0 q) =
      (Real.sin (((q + 1 : ℕ) : ℝ) * (Real.pi / (r : ℝ))) / Real.sin (Real.pi / (r : ℝ))) • α +
      (Real.sin ((q : ℝ) * (Real.pi / (r : ℝ))) / Real.sin (Real.pi / (r : ℝ))) • δ := by
    simp only [ρ0, map_add, map_smul, hα_eq, M.dihedralCoeff_eq_sin_div hr2]; rfl
  have hρ0_mem (q : ℕ) (hq : q < r) : ρ0 q ∈ cs.posSubRoots (cs.parabolic ({a, b} : Set B)) := by
    have halt : ∀ (n : ℕ) (x y z : B), z ∈ alternatingWord x y n → z = x ∨ z = y := by
      intro n; induction n with
      | zero => intro _ _ _ h; simp [alternatingWord] at h
      | succ n ih =>
        intro x y z h
        rw [alternatingWord_succ, List.concat_eq_append, List.mem_append, List.mem_singleton] at h
        exact h.elim (fun h' ↦ (ih y x z h').symm) Or.inr
    have ⟨u, huP, c₀, hc₀, hu_eq⟩ : ∃ u ∈ cs.parabolic ({a, b} : Set B), ∃ c₀ ∈ ({a, b} : Set B),
        cs.geometricRepresentation u (Finsupp.single c₀ 1) = ρ0 q := by
      by_cases hev : Even q
      · exact ⟨cs.wordProd (alternatingWord a b q), cs.wordProd_mem_parabolic (fun z hz ↦ by
            rcases halt q a b z hz with rfl | rfl <;> simp), a, by simp, by
          rw [cs.geometricRepresentation_alternatingWord]; simp [hev, ρ0]⟩
      · exact ⟨cs.wordProd (alternatingWord b a q), cs.wordProd_mem_parabolic (fun z hz ↦ by
            rcases halt q b a z hz with rfl | rfl <;> simp), b, by simp, by
          rw [cs.geometricRepresentation_alternatingWord]
          simp only [hev, ↓reduceIte, ρ0, M.dihedralCoeff_comm b a]; rw [add_comm]⟩
    have hrt := hu_eq ▸ (cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
      (cs.single_mem_geometricRoots c₀)
    have hpos : ρ0 q ∈ cs.posGeometricRoots := cs.mem_posGeometricRoots.mpr ⟨hrt, lt_of_le_of_ne
      (add_nonneg
        (smul_nonneg (M.dihedralCoeff_nonneg a b (n := q + 1) (Or.inl (by omega)))
          (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots a)).2.le)
        (smul_nonneg (M.dihedralCoeff_nonneg a b (n := q) (Or.inl (by omega)))
          (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots b)).2.le))
      (cs.ne_zero_of_mem_geometricRoots hrt).symm⟩
    exact ⟨hpos, by
      rw [cs.reflectionOfPosRoot_coe_of_eq hu_eq]
      exact mul_mem (mul_mem huP (cs.simple_mem_parabolic hc₀)) (inv_mem huP)⟩
  refine ⟨r, δ, hr2, by rw [hΔ_ab]; simp, hΔ_ab, hBαδ, fun q hq ↦ by
    rw [hpos_ab, ← hvρ q]; exact ⟨ρ0 q, hρ0_mem q hq, rfl⟩, fun η hη ↦ ?_⟩
  rw [hpos_ab] at hη; obtain ⟨η₀, hη₀, rfl⟩ := hη
  suffices ∃ q < r, ρ0 q = η₀ by obtain ⟨q, hq, rfl⟩ := this; exact ⟨q, hq, hvρ q⟩
  set S : Set (B →₀ ℝ) := {x | ∃ q < r, x = ρ0 q ∨ x = -ρ0 q}
  have hS_neg : ∀ x ∈ S, -x ∈ S := fun _ ⟨q, hq, h⟩ ↦
    h.elim (fun h ↦ ⟨q, hq, Or.inr (congrArg Neg.neg h)⟩)
      (fun h ↦ ⟨q, hq, Or.inl (by rw [h, neg_neg])⟩)
  have hstep : ∀ c₀ ∈ ({a, b} : Set B), ∀ q < r,
      cs.geometricRepresentation (cs.simple c₀) (ρ0 q) ∈ S := by
    intro c₀ hc₀ q hq
    rcases (by simpa using hc₀ : c₀ = a ∨ c₀ = b) with hca | hcb
    · rw [hca]
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · exact ⟨0, hq, Or.inr (by simp [ρ0, cs.geometricRepresentation_simple,
          M.geometricReflection_apply_single_self])⟩
      · refine ⟨r - q, by omega, Or.inl ?_⟩
        dsimp only [ρ0]
        rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_pair a b,
          hcoeff_sym q hq.le]
        have hrec := M.dihedralCoeff_add_two a b (q - 1)
        rw [Nat.sub_add_cancel hqp, show q - 1 + 2 = q + 1 by omega] at hrec
        rw [show r - q + 1 = r - (q - 1) by omega, hcoeff_sym (q - 1) (by omega),
          show 2 * Real.cos (Real.pi / r) * M.dihedralCoeff a b q -
            M.dihedralCoeff a b (q + 1) = M.dihedralCoeff a b (q - 1) by linarith]
    · rw [hcb]
      by_cases hlast : q = r - 1
      · refine ⟨r - 1, by omega, Or.inr ?_⟩
        have h0 := hcoeff_sym 0 (by omega); have h1' := hcoeff_sym 1 (by omega)
        simp only [Nat.sub_zero, M.dihedralCoeff_zero, M.dihedralCoeff_one] at h0 h1'
        have h1 : ρ0 (r - 1) = Finsupp.single b 1 := by
          simp [ρ0, show r - 1 + 1 = r by omega, h0, h1']
        rw [hlast, h1, cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self]
      · refine ⟨r - 2 - q, by omega, Or.inl ?_⟩
        dsimp only [ρ0]
        rw [cs.geometricRepresentation_simple, add_comm,
          M.geometricReflection_apply_pair b a, M.symmetric b a,
          show r - 2 - q + 1 = r - (q + 1) by omega, hcoeff_sym (q + 1) (by omega)]
        have hrec := M.dihedralCoeff_add_two a b q
        rw [show r - 2 - q = r - (q + 2) by omega, hcoeff_sym (q + 2) (by omega),
          show 2 * Real.cos (Real.pi / r) * M.dihedralCoeff a b (q + 1) -
            M.dihedralCoeff a b q = M.dihedralCoeff a b (q + 2) by linarith, add_comm]
  have hS_inv : ∀ u ∈ cs.parabolic ({a, b} : Set B), ∀ x ∈ S,
      cs.geometricRepresentation u x ∈ S := fun u hu ↦ by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
    clear hu
    induction ω with
    | nil => intro x hx; simpa using hx
    | cons c₀ l ih =>
      intro x hx; rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp]
      obtain ⟨q, hq, hqeq | hqeq⟩ := ih (fun z hz ↦ hω z (by simp [hz])) x hx
      · exact hqeq ▸ hstep c₀ (hω c₀ (by simp)) q hq
      · rw [hqeq, map_neg]; exact hS_neg _ (hstep c₀ (hω c₀ (by simp)) q hq)
  obtain ⟨u, s, hus⟩ := (cs.reflectionSubgroupSystem_isReflection_iff
    (cs.isReflectionSubgroup_parabolic ({a, b} : Set B))
    ⟨(cs.reflectionOfPosRoot ⟨η₀, hη₀.1⟩).1, hη₀.2⟩).mpr (cs.reflectionOfPosRoot ⟨η₀, hη₀.1⟩).2
  obtain ⟨c₀, hc₀, hcs₀⟩ : s.1 ∈ cs.simple '' ({a, b} : Set B) := by
    rw [← cs.canonicalGenerators_parabolic]; exact s.2
  have hsη : (cs.reflectionOfPosRoot ⟨η₀, hη₀.1⟩).1 = u.1 * cs.simple c₀ * u.1⁻¹ := by
    simpa [cs.reflectionSubgroupSystem_simple, hcs₀] using congrArg Subtype.val hus
  have hrt := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u.1).mpr
    (cs.single_mem_geometricRoots c₀)
  have hη₀_pm : η₀ = cs.geometricRepresentation u.1 (Finsupp.single c₀ 1) ∨
      η₀ = -cs.geometricRepresentation u.1 (Finsupp.single c₀ 1) := by
    rcases cs.pos_or_neg_of_mem_geometricRoots hrt with hp | hn
    · exact Or.inl (congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext
        (hsη.trans (cs.reflectionOfPosRoot_coe_of_eq
          (β := ⟨_, cs.mem_posGeometricRoots.mpr ⟨hrt, hp⟩⟩) rfl).symm))))
    · have hneg_pos : -cs.geometricRepresentation u.1 (Finsupp.single c₀ 1) ∈
          cs.posGeometricRoots :=
        cs.mem_posGeometricRoots.mpr ⟨cs.neg_mem_geometricRoots_iff.mpr hrt, neg_pos.mpr hn⟩
      have hneg_eq : cs.geometricRepresentation (u.1 * cs.simple c₀) (Finsupp.single c₀ 1) =
          -cs.geometricRepresentation u.1 (Finsupp.single c₀ 1) := by
        rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
          M.geometricReflection_apply_single_self, map_neg]
      have hconj : (cs.reflectionOfPosRoot ⟨_, hneg_pos⟩).1 = u.1 * cs.simple c₀ * u.1⁻¹ := by
        rw [cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, hneg_pos⟩) hneg_eq,
          mul_inv_rev, cs.inv_simple, mul_assoc, mul_assoc, ← mul_assoc (cs.simple c₀),
          cs.simple_mul_simple_self, one_mul, ← mul_assoc]
      exact Or.inr (congrArg Subtype.val (cs.reflectionOfPosRoot.injective
        (Subtype.ext (hsη.trans hconj.symm))))
  have hc₀_S : Finsupp.single c₀ 1 ∈ S := by
    rcases hc₀ with rfl | rfl
    · exact ⟨0, by omega, Or.inl (by simp [ρ0])⟩
    · have h0 := hcoeff_sym 0 (by omega); have h1' := hcoeff_sym 1 (by omega)
      simp only [Nat.sub_zero, M.dihedralCoeff_zero, M.dihedralCoeff_one] at h0 h1'
      exact ⟨r - 1, by omega, Or.inl (by simp [ρ0, show r - 1 + 1 = r by omega, h0, h1'])⟩
  have hη₀_S : η₀ ∈ S := hη₀_pm.elim (fun h ↦ h ▸ hS_inv u.1 u.2 _ hc₀_S)
    (fun h ↦ h ▸ hS_neg _ (hS_inv u.1 u.2 _ hc₀_S))
  obtain ⟨q, hq, hqeq | hqeq⟩ := hη₀_S
  · exact ⟨q, hq, hqeq.symm⟩
  · exfalso
    exact lt_asymm (cs.mem_posGeometricRoots.mp hη₀.1).2
      (hqeq ▸ neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp (hρ0_mem q hq).1).2)

/-- Lorentzian 3D descent angle bound for `w ∈ cs.minRightCosetReps (cs.parabolic {i, j})` with
`4 ≤ M i j`. -/
theorem lorentzian_descent_bound {i j : B} (hij : i ≠ j) (hm4 : 4 ≤ M i j)
    {w : W} (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B)))
    {U : Submodule ℝ (B →₀ ℝ)} (hiU : Finsupp.single i 1 ∈ U) (hjU : Finsupp.single j 1 ∈ U)
    (hLor : ∀ γ ∈ cs.posGeometricRoots, γ ∈ U →
      γ ∉ Submodule.span ℝ ({Finsupp.single i 1, Finsupp.single j 1} : Set (B →₀ ℝ)) →
      1 - Real.cos (Real.pi / (M i j : ℝ)) ^ 2 <
        M.geometricForm γ (Finsupp.single i 1) ^ 2 +
        2 * Real.cos (Real.pi / (M i j : ℝ)) * M.geometricForm γ (Finsupp.single i 1) *
          M.geometricForm γ (Finsupp.single j 1) +
        M.geometricForm γ (Finsupp.single j 1) ^ 2)
    {δ : B →₀ ℝ} (hδ_inv : δ ∈ cs.rootInversions w) (hδU : δ ∈ U)
    (hδ_i : |M.geometricForm δ (Finsupp.single i 1)| < 1)
    (hδ_j : |M.geometricForm δ (Finsupp.single j 1)| < 1)
    (hδ_u : M.geometricForm δ (Finsupp.single i 1) +
      Real.cos (Real.pi / (M i j : ℝ)) * M.geometricForm δ (Finsupp.single j 1) < 0)
    (hδ_y : M.geometricForm δ (Finsupp.single j 1) +
      Real.cos (Real.pi / (M i j : ℝ)) * M.geometricForm δ (Finsupp.single i 1) < 0) :
    let m := M i j
    let s := Real.arccos (-M.geometricForm δ (Finsupp.single j 1)) +
      Real.arccos (-M.geometricForm δ (Finsupp.single i 1))
    (m = 4 → s ≤ 7 * Real.pi / 10) ∧ (m = 6 → s ≤ 3 * Real.pi / 4) ∧
      (8 ≤ m → s ≤ 5 * Real.pi / 6) := by
  classical
  intro m
  set αi : B →₀ ℝ := Finsupp.single i 1; set αj : B →₀ ℝ := Finsupp.single j 1
  set ψ := Real.pi / (m : ℝ); set c := Real.cos ψ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hψ_pos : 0 < ψ := div_pos Real.pi_pos hm0
  have hψ_le : ψ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm4)
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_lt1 : c < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hψ_pos.le, by linarith⟩ hψ_pos
  have hBij : M.geometricForm αi αj = -c := by simp [αi, αj, c, ψ, m]
  have hBii : M.geometricForm αi αi = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.single_mem_geometricRoots i)
  have hBjj : M.geometricForm αj αj = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.single_mem_geometricRoots j)
  have hP_disj : ∀ γ ∈ cs.rootInversions w,
      γ ∉ Submodule.span ℝ ({αi, αj} : Set (B →₀ ℝ)) := fun γ hγinv hγP ↦ by
    have hsub : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)) := by
      have hmax := cs.isMaxDihedralReflectionSubgroup_parabolic_pair hij
      have hsp := (cs.isMaxDihedralReflectionSubgroup_iff_posSubRoots_eq_span hmax.1).mp hmax
      rw [cs.canonicalSimpleRoots_parabolic, Set.image_pair] at hsp
      exact hsp.symm ▸ ⟨cs.rootInversions_subset_posGeometricRoots w hγinv, hγP⟩
    exact cs.not_mem_rootInversions_of_mem_posSubRoots hw hsub hγinv
  let Cand : Set (B →₀ ℝ) := {γ | γ ∈ cs.rootInversions w ∧ γ ∈ U ∧
    |M.geometricForm γ αi| < 1 ∧ |M.geometricForm γ αj| < 1 ∧
    M.geometricForm γ αi + c * M.geometricForm γ αj < 0 ∧
    M.geometricForm γ αj + c * M.geometricForm γ αi < 0}
  have hCand_fin : Cand.Finite := (cs.finite_rootInversions w).subset fun _ h ↦ h.1
  let F (γ : B →₀ ℝ) : ℝ :=
    Real.arccos (-M.geometricForm γ αj) + Real.arccos (-M.geometricForm γ αi)
  have hCand_ne : hCand_fin.toFinset.Nonempty :=
    ⟨δ, hCand_fin.mem_toFinset.mpr ⟨hδ_inv, hδU, hδ_i, hδ_j, hδ_u, hδ_y⟩⟩
  obtain ⟨γs, hγs_mem, hγs_max⟩ := Finset.exists_max_image hCand_fin.toFinset F hCand_ne
  obtain ⟨hγs_inv, hγsU, hγs_i, hγs_j, hγs_u, hγs_y⟩ := hCand_fin.mem_toFinset.mp hγs_mem
  have hF_le : F δ ≤ F γs :=
    hγs_max δ (hCand_fin.mem_toFinset.mpr ⟨hδ_inv, hδU, hδ_i, hδ_j, hδ_u, hδ_y⟩)
  have hangle_props : ∀ {p q : B}, ({p, q} : Set B) = {i, j} → p ≠ q →
      ∀ γ ∈ Cand,
        let α := Real.arccos (-M.geometricForm γ (Finsupp.single p 1))
        let β := Real.arccos (-M.geometricForm γ (Finsupp.single q 1))
        0 < α ∧ α < Real.pi ∧ 0 < β ∧ β < Real.pi ∧ α + β + ψ < Real.pi ∧
          Real.sin α * Real.sin β < c + Real.cos α * Real.cos β := by
    intro p q hpq hpq_ne γ ⟨hγinv, hγU, hγi, hγj, hγu, hγy⟩ α β
    have ⟨hBp, hBq, hup, huq, hBsq⟩ :
        |M.geometricForm γ (Finsupp.single p 1)| < 1 ∧
        |M.geometricForm γ (Finsupp.single q 1)| < 1 ∧
        M.geometricForm γ (Finsupp.single p 1) + c * M.geometricForm γ (Finsupp.single q 1) < 0 ∧
        M.geometricForm γ (Finsupp.single q 1) + c * M.geometricForm γ (Finsupp.single p 1) < 0 ∧
        1 - c ^ 2 < M.geometricForm γ (Finsupp.single p 1) ^ 2 +
          2 * c * M.geometricForm γ (Finsupp.single p 1) * M.geometricForm γ (Finsupp.single q 1) +
          M.geometricForm γ (Finsupp.single q 1) ^ 2 := by
      have hl := hLor γ (cs.rootInversions_subset_posGeometricRoots w hγinv) hγU (hP_disj γ hγinv)
      have hp_mem : p ∈ ({i, j} : Set B) := hpq ▸ Set.mem_insert p {q}
      have hq_mem : q ∈ ({i, j} : Set B) := hpq ▸ Set.mem_insert_of_mem p rfl
      rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
      · exact absurd rfl hpq_ne
      · exact ⟨hγi, hγj, hγu, hγy, hl⟩
      · exact ⟨hγj, hγi, hγy, hγu, by linarith⟩
      · exact absurd rfl hpq_ne
    have hBp' := abs_lt.mp hBp; have hBq' := abs_lt.mp hBq
    have hcosα : Real.cos α = -M.geometricForm γ (Finsupp.single p 1) :=
      Real.cos_arccos (by linarith) (by linarith)
    have hcosβ : Real.cos β = -M.geometricForm γ (Finsupp.single q 1) :=
      Real.cos_arccos (by linarith) (by linarith)
    have hα0 : 0 < α := by
      rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) (by linarith) le_rfl
    have hαpi : α < Real.pi := by
      rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl (by linarith) (by linarith)
    have hβ0 : 0 < β := by
      rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) (by linarith) le_rfl
    have hβpi : β < Real.pi := by
      rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl (by linarith) (by linarith)
    have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
    have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi
    have hsum_pos : 0 < Real.cos α + Real.cos β := by
      nlinarith only [hup, huq, hcosα, hcosβ, hc_pos]
    have hαβ_lt : α + β < Real.pi := by
      by_contra hge; push Not at hge
      have hle : Real.cos α ≤ Real.cos (Real.pi - β) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hα0.le, hαpi.le⟩ (by linarith)
      rw [Real.cos_pi_sub] at hle; linarith
    have hc_ab_pos : 0 < c + Real.cos α * Real.cos β := by
      rcases le_or_gt 0 (Real.cos α) with ha | ha <;> rcases le_or_gt 0 (Real.cos β) with hb | hb
      · nlinarith only [hc_pos, ha, hb]
      · nlinarith only [huq, hcosα, hcosβ, hc_pos, ha, hb, Real.cos_le_one α]
      · nlinarith only [hup, hcosα, hcosβ, hc_pos, ha, hb, Real.cos_le_one β]
      · linarith
    have hss_lt : Real.sin α * Real.sin β < c + Real.cos α * Real.cos β := by
      have hsq : (Real.sin α * Real.sin β) ^ 2 < (c + Real.cos α * Real.cos β) ^ 2 := by
        have h1 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
        have h2 : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
        have hdiff : (c + Real.cos α * Real.cos β) ^ 2 - (Real.sin α * Real.sin β) ^ 2 =
            M.geometricForm γ (Finsupp.single p 1) ^ 2 +
            2 * c * M.geometricForm γ (Finsupp.single p 1) *
              M.geometricForm γ (Finsupp.single q 1) +
            M.geometricForm γ (Finsupp.single q 1) ^ 2 - (1 - c ^ 2) := by
          rw [mul_pow, h1, h2, hcosα, hcosβ]; ring
        linarith
      nlinarith only [hsq, hc_ab_pos, mul_pos hsinα hsinβ]
    have hαβψ : α + β + ψ < Real.pi := by
      have hcos_gt : Real.cos (Real.pi - ψ) < Real.cos (α + β) := by
        rw [Real.cos_pi_sub, Real.cos_add]; linarith
      by_contra hge; push Not at hge
      have hle : Real.cos (α + β) ≤ Real.cos (Real.pi - ψ) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, hαβ_lt.le⟩ (by linarith)
      linarith
    exact ⟨hα0, hαpi, hβ0, hβpi, hαβψ, hss_lt⟩
  have hcan_at : ∀ {p q : B}, ({p, q} : Set B) = {i, j} → p ≠ q →
      ∃ n : ℕ, 2 ≤ n ∧
        Real.arccos (-M.geometricForm γs (Finsupp.single p 1)) = Real.pi / (n : ℝ) := by
    intro p q hpq hpq_ne
    have hp_ij : p ∈ ({i, j} : Set B) := hpq ▸ Set.mem_insert p {q}
    have hq_ij : q ∈ ({i, j} : Set B) := hpq ▸ Set.mem_insert_of_mem p rfl
    set αp := Finsupp.single p (1 : ℝ); set αq := Finsupp.single q (1 : ℝ)
    have hαp_U : αp ∈ U := by rcases hp_ij with rfl | rfl; exacts [hiU, hjU]
    have hBpq : M.geometricForm αp αq = -c := by
      rcases hp_ij with rfl | rfl <;> rcases hq_ij with rfl | rfl
      · exact absurd rfl hpq_ne
      · exact hBij
      · rw [M.geometricForm_comm]; exact hBij
      · exact absurd rfl hpq_ne
    have hBpp : M.geometricForm αp αp = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots (cs.single_mem_geometricRoots p)
    have hγs_Cand : γs ∈ Cand := hCand_fin.mem_toFinset.mp hγs_mem
    have hγs_Bp : |M.geometricForm γs αp| < 1 := by
      rcases hp_ij with rfl | rfl; exacts [hγs_i, hγs_j]
    obtain ⟨hα0, hαpi, hβ0, hβpi, hαβψ, hss_lt⟩ := hangle_props hpq hpq_ne γs hγs_Cand
    set α := Real.arccos (-M.geometricForm γs αp); set β := Real.arccos (-M.geometricForm γs αq)
    have hγs_pos := cs.rootInversions_subset_posGeometricRoots w hγs_inv
    obtain ⟨n, δ', hn2, hδ'_can, hΔD, hBαδ', hρ_mem, hρ_ex⟩ :=
      cs.exists_finite_dihedral_basis_of_single (k := p) hγs_pos
        (by rwa [M.geometricForm_comm])
    set θ' := Real.pi / (n : ℝ)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hθ'_pos : 0 < θ' := div_pos Real.pi_pos hn_pos
    have hθ'_le : θ' ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hn2)
    have hsinθ'_pos : 0 < Real.sin θ' :=
      Real.sin_pos_of_pos_of_lt_pi hθ'_pos (by linarith [Real.pi_pos])
    have hγs_D : γs ∈ cs.posSubRoots (cs.maxDihedralSubgroup αp γs) :=
      (cs.posSubRoots_maxDihedralSubgroup αp γs).symm ▸
        ⟨hγs_pos, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    obtain ⟨t, ht_lt, hγs_eq⟩ := hρ_ex γs hγs_D
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by
      subst ht0; simp only [zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Real.sin_zero,
        zero_div, zero_smul, add_zero, div_self hsinθ'_pos.ne', one_smul] at hγs_eq
      exact cs.not_mem_rootInversions_of_mem_posSubRoots hw
        ⟨cs.single_mem_posGeometricRoots p, by
          rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic hp_ij⟩
        (hγs_eq ▸ hγs_inv)
    by_cases ht_last : t = n - 1
    · refine ⟨n, hn2, ?_⟩
      have hγs_δ' : γs = δ' := by
        rw [hγs_eq, ht_last, show n - 1 + 1 = n by omega,
          show (n : ℝ) * θ' = Real.pi by simp [θ', mul_div_cancel₀ _ hn_pos.ne'],
          Real.sin_pi, zero_div, zero_smul, zero_add, Nat.cast_sub (by omega : 1 ≤ n), sub_mul,
          show (n : ℝ) * θ' = Real.pi by simp [θ', mul_div_cancel₀ _ hn_pos.ne'],
          Nat.cast_one, one_mul, Real.sin_pi_sub, div_self hsinθ'_pos.ne', one_smul]
      dsimp only [α]
      rw [hγs_δ', M.geometricForm_comm, hBαδ', neg_neg, Real.arccos_cos hθ'_pos.le (by linarith)]
    · exfalso
      have hBγp : M.geometricForm γs αp = Real.cos ((t : ℝ) * θ') := by
        rw [hγs_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hBpp, M.geometricForm_comm δ' αp, hBαδ',
          Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
        field_simp [hsinθ'_pos.ne']; ring
      have hα_eq : α = ((n - t : ℕ) : ℝ) * θ' := by
        have h1 : -Real.cos ((t : ℝ) * θ') = Real.cos (((n - t : ℕ) : ℝ) * θ') := by
          rw [Nat.cast_sub ht_lt.le, sub_mul,
            show (n : ℝ) * θ' = Real.pi by simp [θ', mul_div_cancel₀ _ hn_pos.ne'], Real.cos_pi_sub]
        rw [show α = Real.arccos (-M.geometricForm γs αp) from rfl, hBγp, h1,
          Real.arccos_cos (mul_nonneg (Nat.cast_nonneg _) hθ'_pos.le)
            (by have : ((n - t : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - t ≤ n by omega)
                calc ((n - t : ℕ) : ℝ) * θ' ≤ (n : ℝ) * θ' :=
                      mul_le_mul_of_nonneg_right this hθ'_pos.le
                  _ = Real.pi := by simp [θ', mul_div_cancel₀ _ hn_pos.ne'])]
      have hθ'_lt_α : θ' < α := by
        rw [hα_eq]
        have : (1 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 1 < n - t by omega)
        nlinarith only [this, hθ'_pos]
      have hsin_t : Real.sin ((t : ℝ) * θ') = Real.sin α := by
        rw [hα_eq, Nat.cast_sub ht_lt.le, sub_mul,
          show (n : ℝ) * θ' = Real.pi by simp [θ', mul_div_cancel₀ _ hn_pos.ne'], Real.sin_pi_sub]
      have hsin_t1 : Real.sin (((t + 1 : ℕ) : ℝ) * θ') = Real.sin (α - θ') := by
        have h1 : Real.pi - (α - θ') = ((t + 1 : ℕ) : ℝ) * θ' := by
          rw [hα_eq, Nat.cast_sub ht_lt.le, Nat.cast_add, Nat.cast_one]
          have : (n : ℝ) * θ' = Real.pi := by simp [θ', mul_div_cancel₀ _ hn_pos.ne']
          linarith
        rw [← h1, Real.sin_pi_sub]
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
      have hsin_sub_pos : 0 < Real.sin (α - θ') :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hδ'_eq : δ' = (Real.sin θ' / Real.sin α) • γs -
          (Real.sin (α - θ') / Real.sin α) • αp := by
        rw [hsin_t, hsin_t1] at hγs_eq
        have h1 := congrArg (fun v : B →₀ ℝ ↦ (Real.sin θ' / Real.sin α) • v) hγs_eq
        simp only [smul_add, smul_smul] at h1
        have hc1 : Real.sin θ' / Real.sin α * (Real.sin (α - θ') / Real.sin θ') =
            Real.sin (α - θ') / Real.sin α := by field_simp [hsinθ'_pos.ne', hsinα_pos.ne']
        have hc2 : Real.sin θ' / Real.sin α * (Real.sin α / Real.sin θ') = 1 := by
          field_simp [hsinθ'_pos.ne', hsinα_pos.ne']
        rw [hc1, hc2, one_smul] at h1
        rw [h1]; module
      have hδ'_pos : δ' ∈ cs.posGeometricRoots :=
        cs.canonicalSimpleRoots_subset_posGeometricRoots _ hδ'_can
      have hδ'_inv : δ' ∈ cs.rootInversions w := by
        have hwαp : 0 < cs.geometricRepresentation w⁻¹ αp := (cs.mem_posGeometricRoots.mp
          ((cs.posSubRoots_map_conj_of_minRightCosetReps (v := w⁻¹) (by simpa using hw)).1 αp
            ⟨cs.single_mem_posGeometricRoots p, by
              rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic hp_ij⟩)).2
        have hwγs : cs.geometricRepresentation w⁻¹ γs < 0 :=
          (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγs_inv).2).2
        refine cs.mem_rootInversions.mpr ⟨hδ'_pos, cs.mem_negGeometricRoots.mpr
          ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
            (cs.mem_posGeometricRoots.mp hδ'_pos).1, ?_⟩⟩
        rw [hδ'_eq, map_sub, map_smul, map_smul, sub_eq_add_neg, ← neg_smul]
        exact add_neg (smul_neg_of_pos_of_neg (div_pos hsinθ'_pos hsinα_pos) hwγs)
          (smul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hsin_sub_pos hsinα_pos)) hwαp)
      have hδ'_U : δ' ∈ U := by
        rw [hδ'_eq]; exact U.sub_mem (U.smul_mem _ hγsU) (U.smul_mem _ hαp_U)
      have hBδ'p : M.geometricForm δ' αp = -Real.cos θ' := by rw [M.geometricForm_comm]; exact hBαδ'
      have hBδ'q : M.geometricForm δ' αq =
          (Real.sin θ' * M.geometricForm γs αq + c * Real.sin (α - θ')) / Real.sin α := by
        rw [hδ'_eq, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hBpq]
        field_simp [hsinα_pos.ne']; ring
      have hup_γs : M.geometricForm γs αp + c * M.geometricForm γs αq < 0 :=
        hp_ij.elim
          (fun h ↦ hq_ij.elim (fun h' ↦ absurd (h.trans h'.symm) hpq_ne)
            (fun h' ↦ by subst h; subst h'; exact hγs_u))
          (fun h ↦ hq_ij.elim (fun h' ↦ by subst h; subst h'; exact hγs_y)
            (fun h' ↦ absurd (h.trans h'.symm) hpq_ne))
      have huq_γs : M.geometricForm γs αq + c * M.geometricForm γs αp < 0 :=
        hp_ij.elim
          (fun h ↦ hq_ij.elim (fun h' ↦ absurd (h.trans h'.symm) hpq_ne)
            (fun h' ↦ by subst h; subst h'; exact hγs_y))
          (fun h ↦ hq_ij.elim (fun h' ↦ by subst h; subst h'; exact hγs_u)
            (fun h' ↦ absurd (h.trans h'.symm) hpq_ne))
      have huq_δ' : M.geometricForm δ' αq + c * M.geometricForm δ' αp < 0 := by
        have h1 : M.geometricForm δ' αq + c * M.geometricForm δ' αp =
            (Real.sin θ' / Real.sin α) * (M.geometricForm γs αq + c * M.geometricForm γs αp) := by
          simp only [hδ'_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hBpq, hBpp]; ring
        rw [h1]; exact mul_neg_of_pos_of_neg (div_pos hsinθ'_pos hsinα_pos) huq_γs
      have hup_δ' : M.geometricForm δ' αp + c * M.geometricForm δ' αq < 0 := by
        have h1 : M.geometricForm δ' αp + c * M.geometricForm δ' αq =
            (Real.sin θ' / Real.sin α) * (M.geometricForm γs αp + c * M.geometricForm γs αq) -
              (Real.sin (α - θ') / Real.sin α) * (1 - c ^ 2) := by
          simp only [hδ'_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hBpq, hBpp]; ring
        rw [h1]
        have h2 : 0 < 1 - c ^ 2 := by nlinarith only [hc_pos, hc_lt1]
        have h3 : (Real.sin θ' / Real.sin α) *
            (M.geometricForm γs αp + c * M.geometricForm γs αq) < 0 :=
          mul_neg_of_pos_of_neg (div_pos hsinθ'_pos hsinα_pos) hup_γs
        have h4 : 0 < (Real.sin (α - θ') / Real.sin α) * (1 - c ^ 2) :=
          mul_pos (div_pos hsin_sub_pos hsinα_pos) h2
        linarith
      have hBδ'q_gt : -Real.cos (α + β - θ') < M.geometricForm δ' αq := by
        have hcosα : Real.cos α = -M.geometricForm γs αp :=
          Real.cos_arccos (by linarith [(abs_lt.mp hγs_Bp).2]) (by linarith [(abs_lt.mp hγs_Bp).1])
        have hγs_Bq : |M.geometricForm γs αq| < 1 := by
          rcases hq_ij with rfl | rfl; exacts [hγs_i, hγs_j]
        have hcosβ : Real.cos β = -M.geometricForm γs αq :=
          Real.cos_arccos (by linarith [(abs_lt.mp hγs_Bq).2]) (by linarith [(abs_lt.mp hγs_Bq).1])
        have hkey : Real.sin α * (Real.cos (α + β - θ') + M.geometricForm δ' αq) =
            Real.sin (α - θ') * (c + Real.cos α * Real.cos β - Real.sin α * Real.sin β) := by
          rw [hBδ'q, mul_add, mul_div_cancel₀ _ hsinα_pos.ne',
            show α + β - θ' = (α - θ') + β by ring, Real.cos_add]
          have hsin_id : Real.sin θ' = Real.sin α * Real.cos (α - θ') -
              Real.cos α * Real.sin (α - θ') := by
            rw [← Real.sin_sub, show α - (α - θ') = θ' by ring]
          have hq_eq : M.geometricForm γs αq = -Real.cos β := by linarith
          rw [hq_eq, hsin_id]; ring
        have hpos : 0 < Real.sin α * (Real.cos (α + β - θ') + M.geometricForm δ' αq) := by
          rw [hkey]; exact mul_pos hsin_sub_pos (by linarith)
        nlinarith only [hpos, hsinα_pos]
      have hBδ'p_abs : |M.geometricForm δ' αp| < 1 := by
        rw [hBδ'p, abs_neg, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ'_le⟩)]
        simpa [Real.cos_zero] using
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ'_pos.le, by linarith⟩ hθ'_pos
      have hBδ'q_abs : |M.geometricForm δ' αq| < 1 := by
        refine abs_lt.mpr ⟨by linarith [Real.cos_le_one (α + β - θ')], ?_⟩
        have hcos_nn : 0 ≤ Real.cos θ' := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ'_le⟩
        have hcos_le1 : Real.cos θ' ≤ 1 := Real.cos_le_one θ'
        rw [hBδ'p] at huq_δ'; nlinarith only [huq_δ', hc_pos, hc_lt1, hcos_nn, hcos_le1]
      have hδ'_Cand : δ' ∈ Cand := by
        rcases hp_ij with rfl | rfl <;> rcases hq_ij with rfl | rfl
        · exact absurd rfl hpq_ne
        · exact ⟨hδ'_inv, hδ'_U, hBδ'p_abs, hBδ'q_abs, hup_δ', huq_δ'⟩
        · exact ⟨hδ'_inv, hδ'_U, hBδ'q_abs, hBδ'p_abs, huq_δ', hup_δ'⟩
        · exact absurd rfl hpq_ne
      have hF_gt : F γs < F δ' := by
        have hF_eq (γ : B →₀ ℝ) : F γ =
            Real.arccos (-M.geometricForm γ αp) + Real.arccos (-M.geometricForm γ αq) := by
          rcases hp_ij with rfl | rfl <;> rcases hq_ij with rfl | rfl
          · exact absurd rfl hpq_ne
          · dsimp only [F]; ring
          · rfl
          · exact absurd rfl hpq_ne
        rw [hF_eq γs, hF_eq δ', hBδ'p, neg_neg, Real.arccos_cos hθ'_pos.le (by linarith)]
        have harc_gt : α + β - θ' < Real.arccos (-M.geometricForm δ' αq) := by
          rw [← Real.arccos_cos (show 0 ≤ α + β - θ' by linarith)
            (show α + β - θ' ≤ Real.pi by linarith)]
          exact Real.arccos_lt_arccos (by linarith [(abs_lt.mp hBδ'q_abs).2]) (by linarith)
            (Real.cos_le_one _)
        linarith
      exact not_lt_of_ge (hγs_max δ' (hCand_fin.mem_toFinset.mpr hδ'_Cand)) hF_gt
  obtain ⟨k_s, hk_s, hk_eq⟩ := hcan_at (p := i) (q := j) rfl hij
  obtain ⟨r_s, hr_s, hr_eq⟩ := hcan_at (p := j) (q := i) (Set.pair_comm j i) hij.symm
  obtain ⟨-, -, -, -, hsum_lt, -⟩ := hangle_props (p := i) (q := j) rfl hij γs
    (hCand_fin.mem_toFinset.mp hγs_mem)
  rw [hk_eq, hr_eq] at hsum_lt
  have hrecip : (1 : ℝ) / (k_s : ℝ) + 1 / (r_s : ℝ) + 1 / (m : ℝ) < 1 := by
    have h1 : Real.pi * ((1 : ℝ) / (k_s : ℝ) + 1 / (r_s : ℝ) + 1 / (m : ℝ)) < Real.pi * 1 := by
      have : Real.pi * ((1 : ℝ) / (k_s : ℝ) + 1 / (r_s : ℝ) + 1 / (m : ℝ)) =
          Real.pi / (k_s : ℝ) + Real.pi / (r_s : ℝ) + ψ := by simp only [ψ]; ring
      linarith
    exact lt_of_mul_lt_mul_left h1 Real.pi_pos.le
  have hbd := angle_sum_bound_of_recip_lt hm4 hk_s hr_s hrecip
  have hFγs : F γs = Real.pi / (r_s : ℝ) + Real.pi / (k_s : ℝ) := by
    dsimp only [F]; rw [hr_eq, hk_eq]
  exact ⟨fun hm => by linarith [hF_le, hFγs, hbd.1 hm],
    fun hm => by linarith [hF_le, hFγs, hbd.2.1 hm],
    fun hm => by linarith [hF_le, hFγs, hbd.2.2 hm]⟩

end CoxeterHelpers

end CoxeterSystem
