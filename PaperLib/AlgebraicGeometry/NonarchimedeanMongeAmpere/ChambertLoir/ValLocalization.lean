module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValSerre

import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Polarization, Affine Containment, and Special-Fiber Stalks

This file develops auxiliary results for localization on proper flat models:
1. The polarization identity for symmetric multilinear forms on `InvertibleSheaf 𝒳`,
   upgrading equality on very-ample diagonals to arbitrary tuples.
2. Containment of any finite set of points of a projective scheme in a single affine
   nonvanishing locus (`exists_affineOpen_containing_finset_of_isProjectiveOver`).
3. Characterization of the radical of a pseudo-uniformizer in the stalk at a special-fiber
   point of maximal transcendence degree (`radical_span_pseudoUniformizer_eq_maximalIdeal`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre
open scoped BigOperators ZeroObject

namespace AlgebraicGeometry.ValLocalization

section Polarization

/-- A chosen representative in `InvertibleSheaf 𝒳` of `∏ i ∈ S, [ℒs i]` in `Pic(𝒳)`. -/
noncomputable def finsetTensor {𝒳 : Scheme.{u}} {d : ℕ}
    (ℒs : Fin d → InvertibleSheaf 𝒳) (S : Finset (Fin d)) : InvertibleSheaf 𝒳 :=
  Classical.choose (LineBundleClass.mk_surjective (∏ i ∈ S, LineBundleClass.mk (ℒs i)))

lemma mk_finsetTensor {𝒳 : Scheme.{u}} {d : ℕ}
    (ℒs : Fin d → InvertibleSheaf 𝒳) (S : Finset (Fin d)) :
    LineBundleClass.mk (finsetTensor ℒs S) = ∏ i ∈ S, LineBundleClass.mk (ℒs i) :=
  Classical.choose_spec (LineBundleClass.mk_surjective (∏ i ∈ S, LineBundleClass.mk (ℒs i)))

lemma isVeryAmple_finsetTensor {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [CompactSpace 𝒳] {d : ℕ}
    (ℒs : Fin d → InvertibleSheaf 𝒳) (hℒs : ∀ i, (ℒs i).IsVeryAmple R)
    {S : Finset (Fin d)} (hS : S.Nonempty) :
    (finsetTensor ℒs S).IsVeryAmple R := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a T haT ih =>
    by_cases hT : T.Nonempty
    · have hvaT : (finsetTensor ℒs T).IsVeryAmple R := ih hT
      have hva_prod : ((ℒs a).tensorProduct (finsetTensor ℒs T)).IsVeryAmple R :=
        (hℒs a).tensorProduct_of_isGloballyGenerated hvaT.isGloballyGenerated
      have hmk : LineBundleClass.mk (finsetTensor ℒs (insert a T)) =
          LineBundleClass.mk ((ℒs a).tensorProduct (finsetTensor ℒs T)) := by
        rw [mk_finsetTensor, Finset.prod_insert haT, LineBundleClass.mk_tensorProduct,
          mk_finsetTensor]
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
      exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mpr hva_prod
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      have hmk : LineBundleClass.mk (finsetTensor ℒs (insert a ∅)) = LineBundleClass.mk (ℒs a) := by
        rw [mk_finsetTensor]
        simp
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
      exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mpr (hℒs a)

private lemma multilinear_update_finsetTensor {𝒳 : Scheme.{u}} {d : ℕ}
    (B : (Fin d → InvertibleSheaf 𝒳) → ℝ)
    (hcongr : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B ℒs = B ℳs)
    (hadd : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
      B (Function.update ℒs i (L.tensorProduct M)) =
        B (Function.update ℒs i L) + B (Function.update ℒs i M))
    (htriv : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0)
    (ℒs : Fin d → InvertibleSheaf 𝒳) (g : Fin d → InvertibleSheaf 𝒳) (i : Fin d)
    (S : Finset (Fin d)) :
    B (Function.update g i (finsetTensor ℒs S)) =
      ∑ s ∈ S, B (Function.update g i (ℒs s)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : B (Function.update g i (finsetTensor ℒs ∅)) =
        B (Function.update g i (InvertibleSheaf.trivial 𝒳)) := by
      refine hcongr _ _ fun j ↦ ?_
      by_cases hij : j = i
      · subst hij
        simp [mk_finsetTensor, LineBundleClass.mk_trivial]
      · simp [Function.update_of_ne hij]
    rw [heq, htriv, Finset.sum_empty]
  | insert a T haT ih =>
    have heq : B (Function.update g i (finsetTensor ℒs (insert a T))) =
        B (Function.update g i ((ℒs a).tensorProduct (finsetTensor ℒs T))) := by
      refine hcongr _ _ fun j ↦ ?_
      by_cases hij : j = i
      · subst hij
        simp [mk_finsetTensor, Finset.prod_insert haT, LineBundleClass.mk_tensorProduct]
      · simp [Function.update_of_ne hij]
    rw [heq, hadd, ih, Finset.sum_insert haT]

private lemma multilinear_expand_finsetTensor_aux {𝒳 : Scheme.{u}} {d : ℕ}
    (B : (Fin d → InvertibleSheaf 𝒳) → ℝ)
    (hcongr : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B ℒs = B ℳs)
    (hadd : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
      B (Function.update ℒs i (L.tensorProduct M)) =
        B (Function.update ℒs i L) + B (Function.update ℒs i M))
    (htriv : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0)
    (ℒs : Fin d → InvertibleSheaf 𝒳) (S : Finset (Fin d)) (d0 : Fin d) :
    ∀ (k : ℕ), k ≤ d → ∀ (g₀ : Fin d → InvertibleSheaf 𝒳),
      B (fun i ↦ if (i : ℕ) < k then finsetTensor ℒs S else g₀ i) =
        ∑ f ∈ Fintype.piFinset (fun i : Fin d ↦ if (i : ℕ) < k then S else {d0}),
          B (fun i ↦ if (i : ℕ) < k then ℒs (f i) else g₀ i)
  | 0, _, g₀ => by
    have hpi : Fintype.piFinset (fun i : Fin d ↦ if (i : ℕ) < 0 then S else {d0}) =
        {fun _ ↦ d0} := by
      ext f
      simp [funext_iff]
    rw [hpi]
    simp
  | k + 1, hk, g₀ => by
    let idx : Fin d := ⟨k, hk⟩
    let prev : Fin d → InvertibleSheaf 𝒳 :=
      fun i : Fin d ↦ if (i : ℕ) < k then finsetTensor ℒs S else g₀ i
    have hupd_lhs :
        (fun i : Fin d ↦ if (i : ℕ) < k + 1 then finsetTensor ℒs S else g₀ i) =
          Function.update prev idx (finsetTensor ℒs S) := by
      funext i
      by_cases hi : i = idx
      · subst hi; simp [idx]
      · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
        have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
        simp [prev, hiff, Function.update_of_ne hi]
    rw [hupd_lhs, multilinear_update_finsetTensor B hcongr hadd htriv ℒs prev idx S]
    have hstep : ∀ s ∈ S,
        B (Function.update prev idx (ℒs s)) =
          ∑ f ∈ Fintype.piFinset (fun i : Fin d ↦ if (i : ℕ) < k then S else {d0}),
            B (fun i ↦ if (i : ℕ) < k + 1 then
              ℒs (Function.update f idx s i) else g₀ i) := fun s _ ↦ by
      have hupd_eq : Function.update prev idx (ℒs s) =
          fun i : Fin d ↦ if (i : ℕ) < k then finsetTensor ℒs S
            else Function.update g₀ idx (ℒs s) i := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [idx]
        · simp [prev, Function.update_of_ne hi]
      rw [hupd_eq, multilinear_expand_finsetTensor_aux B hcongr hadd htriv ℒs S d0 k
        (Nat.le_of_succ_le hk) (Function.update g₀ idx (ℒs s))]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      congr 1
      funext i
      by_cases hi : i = idx
      · subst hi; simp [idx]
      · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
        have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
        simp [hiff, Function.update_of_ne hi]
    rw [Finset.sum_congr rfl hstep]
    let P₀ := Fintype.piFinset (fun i : Fin d ↦ if (i : ℕ) < k then S else {d0})
    let P₁ := Fintype.piFinset (fun i : Fin d ↦ if (i : ℕ) < k + 1 then S else {d0})
    change ∑ s ∈ S, ∑ f ∈ P₀,
        B (fun i ↦ if (i : ℕ) < k + 1 then ℒs (Function.update f idx s i) else g₀ i) =
      ∑ g ∈ P₁, B (fun i ↦ if (i : ℕ) < k + 1 then ℒs (g i) else g₀ i)
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun p _ ↦ Function.update p.2 idx p.1)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun g hg ↦ ?_)
      (fun p _ ↦ rfl)
    · obtain ⟨hs, hf⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset] at hf ⊢
      intro i
      by_cases hi : i = idx
      · subst hi; simpa [idx] using hs
      · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
        have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
        simpa [hiff, Function.update_of_ne hi] using hf i
    · have h1 : p₁.1 = p₂.1 := by
        simpa using congrArg (fun h ↦ h idx) heq
      have hf1 : p₁.2 ∈ P₀ := (Finset.mem_product.mp hp₁).2
      have hf2 : p₂.2 ∈ P₀ := (Finset.mem_product.mp hp₂).2
      rw [Fintype.mem_piFinset] at hf1 hf2
      have h2 : p₁.2 = p₂.2 := by
        funext i
        by_cases hi : i = idx
        · subst hi
          have ha1 := hf1 idx
          have ha2 := hf2 idx
          simp only [idx, lt_self_iff_false, ↓reduceIte, Finset.mem_singleton] at ha1 ha2
          exact ha1.trans ha2.symm
        · have := congrArg (fun h ↦ h i) heq
          simpa [Function.update_of_ne hi] using this
      exact Prod.ext h1 h2
    · rw [Fintype.mem_piFinset] at hg
      let f₀ : Fin d → Fin d := Function.update g idx d0
      refine ⟨(g idx, f₀), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa [idx] using hg idx
      · rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i = idx
        · subst hi; simp [f₀, idx]
        · have hne : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          have hiff : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
          simpa [f₀, hiff, Function.update_of_ne hi] using hg i
      · funext i
        by_cases hi : i = idx
        · subst hi; simp [f₀]
        · simp [f₀, Function.update_of_ne hi]

private lemma sum_neg_one_pow_sub_card_filter_subset {d : ℕ} (A : Finset (Fin d)) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (A ⊆ ·),
        (-1 : ℝ) ^ (d - S.card)) =
      if A = Finset.univ then 1 else 0 := by
  by_cases hA : A = Finset.univ
  · subst hA
    have hfilt : (Finset.univ : Finset (Finset (Fin d))).filter (Finset.univ ⊆ ·) =
        {Finset.univ} := by
      ext S
      simp [Finset.eq_univ_iff_forall, Finset.subset_iff]
    rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
    simp
  · simp only [hA, ↓reduceIte]
    have hne : (Finset.univ \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      apply hA
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hem] at this
      exact Finset.notMem_empty x this
    let U := Finset.univ \ A
    have hbij :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (A ⊆ ·),
          (-1 : ℝ) ^ (d - S.card) =
          ∑ T ∈ U.powerset, (-1 : ℝ) ^ (d - A.card - T.card) := by
      refine Finset.sum_bij (fun S _ ↦ S \ A)
        (fun S _ ↦ Finset.mem_powerset.mpr (fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩))
        (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
        (fun T hT ↦ ?_)
        (fun S hS ↦ ?_)
      · have hAS1 : A ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have hAS2 : A ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset hAS1, ← Finset.union_sdiff_of_subset hAS2, heq]
      · refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint A T := by
          rw [Finset.disjoint_left]
          intro x hxA hxT
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxT)).2 hxA
        rw [Finset.union_sdiff_cancel_left hdisj]
      · have hAS : A ⊆ S := (Finset.mem_filter.mp hS).2
        rw [Finset.card_sdiff_of_subset hAS, Nat.sub_sub,
          Nat.add_sub_of_le (Finset.card_le_card hAS)]
    rw [hbij]
    have hpow : ∀ T ∈ U.powerset,
        (-1 : ℝ) ^ (d - A.card - T.card) =
          (-1 : ℝ) ^ (d - A.card) * (-1 : ℝ) ^ T.card := fun T hT ↦ by
      have hTU : T.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
      have hU : U.card = d - A.card := by
        simpa [U, Fintype.card_fin] using Finset.card_sdiff_of_subset (Finset.subset_univ A)
      have hle : T.card ≤ d - A.card := hTU.trans_eq hU
      have hinv : (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ T.card = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ (d - A.card - T.card)
          = (-1 : ℝ) ^ (d - A.card - T.card) * ((-1 : ℝ) ^ T.card * (-1 : ℝ) ^ T.card) := by
              rw [hinv, mul_one]
        _ = ((-1 : ℝ) ^ (d - A.card - T.card) * (-1 : ℝ) ^ T.card) * (-1 : ℝ) ^ T.card := by
              ring
        _ = (-1 : ℝ) ^ ((d - A.card - T.card) + T.card) * (-1 : ℝ) ^ T.card := by
              rw [← pow_add]
        _ = (-1 : ℝ) ^ (d - A.card) * (-1 : ℝ) ^ T.card := by
              rw [Nat.sub_add_cancel hle]
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
    have hbin : ∀ V : Finset (Fin d), V.Nonempty →
        ∑ T ∈ V.powerset, (-1 : ℝ) ^ T.card = 0 := by
      intro V hV
      obtain ⟨x, hxV⟩ := hV
      let V' := V.erase x
      have hVeq : insert x V' = V := Finset.insert_erase hxV
      have hxV' : x ∉ V' := Finset.notMem_erase x V
      rw [← hVeq, Finset.powerset_insert V' x, Finset.sum_union]
      · have him : ∑ T ∈ V'.powerset.image (insert x), (-1 : ℝ) ^ T.card =
            - ∑ T ∈ V'.powerset, (-1 : ℝ) ^ T.card := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hxT : x ∉ T := fun hm ↦ hxV' (Finset.mem_powerset.mp hT hm)
            rw [Finset.card_insert_of_notMem hxT, pow_succ, mul_neg_one]
          · intro T₁ hT₁ T₂ hT₂ heq
            have hx1 : x ∉ T₁ := fun hm ↦ hxV' (Finset.mem_powerset.mp hT₁ hm)
            have hx2 : x ∉ T₂ := fun hm ↦ hxV' (Finset.mem_powerset.mp hT₂ hm)
            have := congrArg (Finset.erase · x) heq
            simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
        rw [him, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro T hT₁ hT₂
        obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hT₂
        exact hxV' (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self x W))
    rw [hbin U hne, mul_zero]

/-- **Polarization identity** for symmetric `d`-multilinear forms on `InvertibleSheaf 𝒳`
(`d ≥ 1`). -/
theorem polarization_identity_of_symmetric_multilinear {𝒳 : Scheme.{u}} {d : ℕ} (hd : 0 < d)
    (B : (Fin d → InvertibleSheaf 𝒳) → ℝ)
    (hcongr : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B ℒs = B ℳs)
    (hperm : ∀ (σ : Equiv.Perm (Fin d)) (ℒs : Fin d → InvertibleSheaf 𝒳),
      B (ℒs ∘ ⇑σ) = B ℒs)
    (hadd : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
      B (Function.update ℒs i (L.tensorProduct M)) =
        B (Function.update ℒs i L) + B (Function.update ℒs i M))
    (htriv : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0)
    (ℒs : Fin d → InvertibleSheaf 𝒳) :
    ((Nat.factorial d : ℕ) : ℝ) * B ℒs =
      ∑ S : Finset (Fin d), (-1 : ℝ) ^ (d - S.card) * B (fun _ ↦ finsetTensor ℒs S) := by
  let d0 : Fin d := ⟨0, hd⟩
  have hexp : ∀ S : Finset (Fin d),
      B (fun _ ↦ finsetTensor ℒs S) =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin d ↦ S), B (fun i ↦ ℒs (f i)) := fun S ↦ by
    have h0 := multilinear_expand_finsetTensor_aux B hcongr hadd htriv ℒs S d0 d le_rfl ℒs
    have hL : (fun i : Fin d ↦ if (i : ℕ) < d then finsetTensor ℒs S else ℒs i) =
        fun _ ↦ finsetTensor ℒs S := funext fun i ↦ by simp [i.isLt]
    have hP : (fun i : Fin d ↦ if (i : ℕ) < d then S else {d0}) = fun _ ↦ S :=
      funext fun i ↦ by simp [i.isLt]
    rw [hL, hP] at h0
    refine h0.trans (Finset.sum_congr rfl fun f _ ↦ ?_)
    congr 1
    funext i
    simp [i.isLt]
  simp_rw [hexp, Finset.mul_sum]
  have hswap :
      (∑ S : Finset (Fin d), ∑ f ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
          (-1 : ℝ) ^ (d - S.card) * B (fun i ↦ ℒs (f i))) =
        ∑ f : Fin d → Fin d,
          (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter
            (Finset.univ.image f ⊆ ·), (-1 : ℝ) ^ (d - S.card)) * B (fun i ↦ ℒs (f i)) := by
    have hite : ∀ S : Finset (Fin d),
        ∑ f ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
          (-1 : ℝ) ^ (d - S.card) * B (fun i ↦ ℒs (f i)) =
        ∑ f : Fin d → Fin d,
          if Finset.univ.image f ⊆ S then
            (-1 : ℝ) ^ (d - S.card) * B (fun i ↦ ℒs (f i))
          else 0 := fun S ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h x hx ↦ by obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx; exact h a,
        fun h a ↦ h (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
  rw [hswap]
  have hterm : ∀ f : Fin d → Fin d,
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter
        (Finset.univ.image f ⊆ ·), (-1 : ℝ) ^ (d - S.card)) * B (fun i ↦ ℒs (f i)) =
        if Function.Bijective f then B ℒs else 0 := fun f ↦ by
    rw [sum_neg_one_pow_sub_card_filter_subset]
    have hsurj : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
      rw [Fintype.bijective_iff_surjective_and_card, and_iff_left rfl,
        Finset.eq_univ_iff_forall]
      simp [Function.Surjective]
    by_cases hbij : Function.Bijective f
    · simp only [hsurj.mpr hbij, ↓reduceIte, hbij, one_mul]
      exact hperm (Equiv.ofBijective f hbij) ℒs
    · have hne_univ : Finset.univ.image f ≠ Finset.univ := fun h ↦ hbij (hsurj.mp h)
      simp only [hne_univ, ↓reduceIte, hbij, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  have hcard :
      ((Finset.univ : Finset (Fin d → Fin d)).filter Function.Bijective).card =
        Nat.factorial d := by
    rw [← Fintype.card_coe]
    have heq :
        Fintype.card {f : Fin d → Fin d // f ∈ (Finset.univ : Finset (Fin d → Fin d)).filter
          Function.Bijective} = Fintype.card (Equiv.Perm (Fin d)) :=
      Fintype.card_congr
        ⟨fun f ↦ Equiv.ofBijective f.1 (Finset.mem_filter.mp f.2).2,
         fun σ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩⟩,
         fun f ↦ by ext i; rfl,
         fun σ ↦ by ext i; rfl⟩
    rw [heq, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- If two symmetric multilinear forms on `InvertibleSheaf 𝒳` agree on all very-ample diagonals
`(fun _ ↦ H)` (`H.IsVeryAmple R`), then they agree on all tuples `ℒs : Fin d → InvertibleSheaf 𝒳`.
-/
theorem symmetric_multilinear_eq_of_eq_on_veryAmple_diag {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [𝒳.IsProjectiveOver R]
    [Flat (𝒳 ↘ Spec (.of R))] {d : ℕ}
    (B₁ B₂ : (Fin d → InvertibleSheaf 𝒳) → ℝ)
    (hcongr₁ : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B₁ ℒs = B₁ ℳs)
    (hperm₁ : ∀ (σ : Equiv.Perm (Fin d)) (ℒs : Fin d → InvertibleSheaf 𝒳),
      B₁ (ℒs ∘ ⇑σ) = B₁ ℒs)
    (hadd₁ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
      B₁ (Function.update ℒs i (L.tensorProduct M)) =
        B₁ (Function.update ℒs i L) + B₁ (Function.update ℒs i M))
    (htriv₁ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B₁ (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0)
    (hcongr₂ : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
      (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B₂ ℒs = B₂ ℳs)
    (hperm₂ : ∀ (σ : Equiv.Perm (Fin d)) (ℒs : Fin d → InvertibleSheaf 𝒳),
      B₂ (ℒs ∘ ⇑σ) = B₂ ℒs)
    (hadd₂ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
      B₂ (Function.update ℒs i (L.tensorProduct M)) =
        B₂ (Function.update ℒs i L) + B₂ (Function.update ℒs i M))
    (htriv₂ : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
      B₂ (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0)
    (hdiag : ∀ H : InvertibleSheaf 𝒳, H.IsVeryAmple R →
      B₁ (fun _ ↦ H) = B₂ (fun _ ↦ H))
    (ℒs : Fin d → InvertibleSheaf 𝒳) :
    B₁ ℒs = B₂ ℒs := by
  have _ : CompactSpace 𝒳 :=
    QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  obtain ⟨ℋ, hℋ⟩ := exists_isVeryAmple_of_isProjectiveOver R (X := 𝒳)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : ℒs = fun _ ↦ ℋ := funext fun i ↦ Fin.elim0 i
    rw [heq]
    exact hdiag ℋ hℋ
  · have hstep : ∀ ℳs : Fin d → InvertibleSheaf 𝒳,
        (∀ i, (ℳs i).IsVeryAmple R) → B₁ ℳs = B₂ ℳs := by
      intro ℳs hℳs
      have hfac_ne : ((Nat.factorial d : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      apply mul_left_cancel₀ hfac_ne
      rw [polarization_identity_of_symmetric_multilinear hd B₁ hcongr₁ hperm₁ hadd₁ htriv₁,
        polarization_identity_of_symmetric_multilinear hd B₂ hcongr₂ hperm₂ hadd₂ htriv₂]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 1
      by_cases hS : S.Nonempty
      · exact hdiag (finsetTensor ℳs S) (isVeryAmple_finsetTensor ℳs hℳs hS)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
        have hmk : ∀ _ : Fin d, LineBundleClass.mk (finsetTensor ℳs ∅) =
            LineBundleClass.mk (InvertibleSheaf.trivial 𝒳) := fun _ ↦ by
          simp [mk_finsetTensor, LineBundleClass.mk_trivial]
        have h1 : B₁ (fun _ ↦ finsetTensor ℳs ∅) = 0 := by
          rw [hcongr₁ _ (Function.update (fun _ ↦ InvertibleSheaf.trivial 𝒳) ⟨0, hd⟩
            (InvertibleSheaf.trivial 𝒳)) (fun j ↦ by
              by_cases hj : j = ⟨0, hd⟩
              · subst hj; simpa using hmk ⟨0, hd⟩
              · simpa [Function.update_of_ne hj] using hmk j)]
          exact htriv₁ _ ⟨0, hd⟩
        have h2 : B₂ (fun _ ↦ finsetTensor ℳs ∅) = 0 := by
          rw [hcongr₂ _ (Function.update (fun _ ↦ InvertibleSheaf.trivial 𝒳) ⟨0, hd⟩
            (InvertibleSheaf.trivial 𝒳)) (fun j ↦ by
              by_cases hj : j = ⟨0, hd⟩
              · subst hj; simpa using hmk ⟨0, hd⟩
              · simpa [Function.update_of_ne hj] using hmk j)]
          exact htriv₂ _ ⟨0, hd⟩
        rw [h1, h2]
    have hisVeryAmple_npow : ∀ m : ℕ, 0 < m → (ℋ.npow m).IsVeryAmple R := by
      intro m hm
      induction m with
      | zero => exact (Nat.lt_irrefl 0 hm).elim
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm'
        · have hmk : LineBundleClass.mk (ℋ.npow 1) = LineBundleClass.mk ℋ := by
            simp
          obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
          exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mpr hℋ
        · have hprod := hℋ.tensorProduct_of_isGloballyGenerated (ih hm').isGloballyGenerated
          have hmk : LineBundleClass.mk (ℋ.npow (m + 1)) =
              LineBundleClass.mk (ℋ.tensorProduct (ℋ.npow m)) := by
            simp [InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct, mul_comm]
          obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
          exact (InvertibleSheaf.isVeryAmple_iff_of_iso e).mpr hprod
    have hneg : ∀ (B : (Fin d → InvertibleSheaf 𝒳) → ℝ)
        (hc : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
          (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B ℒs = B ℳs)
        (ha : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
          B (Function.update ℒs i (L.tensorProduct M)) =
            B (Function.update ℒs i L) + B (Function.update ℒs i M))
        (ht : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
          B (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0)
        (g : Fin d → InvertibleSheaf 𝒳) (idx : Fin d) (L : InvertibleSheaf 𝒳),
        B (Function.update g idx L.dual) = -B (Function.update g idx L) := by
      intro B hc ha ht g idx L
      have h0 : B (Function.update g idx (L.tensorProduct L.dual)) =
          B (Function.update g idx (InvertibleSheaf.trivial 𝒳)) := by
        refine hc _ _ fun j ↦ ?_
        by_cases hj : j = idx
        · subst hj
          simp [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
            LineBundleClass.mk_trivial]
        · simp [Function.update_of_ne hj]
      rw [ht, ha] at h0
      linarith
    have hind : ∀ k : ℕ, k ≤ d → ∀ g : Fin d → InvertibleSheaf 𝒳,
        (∀ i : Fin d, k ≤ (i : ℕ) → (g i).IsVeryAmple R) → B₁ g = B₂ g := by
      intro k
      induction k with
      | zero =>
        intro _ g hg
        exact hstep g fun i ↦ hg i (Nat.zero_le _)
      | succ k ih =>
        intro hk g hg
        let idx : Fin d := ⟨k, hk⟩
        obtain ⟨m, hm_pos, hm_va⟩ := ValSerre.exists_tensor_npow_isVeryAmple R (g idx) ℋ hℋ
        let 𝒜 : InvertibleSheaf 𝒳 := (g idx).tensorProduct (ℋ.npow m)
        let ℬ : InvertibleSheaf 𝒳 := ℋ.npow m
        have hℬ_va : ℬ.IsVeryAmple R := hisVeryAmple_npow m hm_pos
        have hmk : LineBundleClass.mk (g idx) =
            LineBundleClass.mk (𝒜.tensorProduct ℬ.dual) := by
          simp [𝒜, ℬ, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk]
        have hdecomp : ∀ (B : (Fin d → InvertibleSheaf 𝒳) → ℝ)
            (hc : ∀ ℒs ℳs : Fin d → InvertibleSheaf 𝒳,
              (∀ i, LineBundleClass.mk (ℒs i) = LineBundleClass.mk (ℳs i)) → B ℒs = B ℳs)
            (ha : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d) (L M : InvertibleSheaf 𝒳),
              B (Function.update ℒs i (L.tensorProduct M)) =
                B (Function.update ℒs i L) + B (Function.update ℒs i M))
            (ht : ∀ (ℒs : Fin d → InvertibleSheaf 𝒳) (i : Fin d),
              B (Function.update ℒs i (InvertibleSheaf.trivial 𝒳)) = 0),
            B g = B (Function.update g idx 𝒜) - B (Function.update g idx ℬ) := by
          intro B hc ha ht
          have hc0 : B g = B (Function.update g idx (𝒜.tensorProduct ℬ.dual)) := by
            refine hc _ _ fun j ↦ ?_
            by_cases hj : j = idx
            · subst hj; simpa using hmk
            · simp [Function.update_of_ne hj]
          rw [hc0, ha, hneg B hc ha ht g idx ℬ]
          ring
        have ihA : B₁ (Function.update g idx 𝒜) = B₂ (Function.update g idx 𝒜) := by
          refine ih (Nat.le_of_succ_le hk) _ fun i hi ↦ ?_
          by_cases heq : i = idx
          · subst heq; exact (by simpa [𝒜] using hm_va)
          · rw [Function.update_of_ne heq]
            exact hg i (by have : (i : ℕ) ≠ k := fun h ↦ heq (Fin.ext h); omega)
        have ihB : B₁ (Function.update g idx ℬ) = B₂ (Function.update g idx ℬ) := by
          refine ih (Nat.le_of_succ_le hk) _ fun i hi ↦ ?_
          by_cases heq : i = idx
          · subst heq; simpa using hℬ_va
          · rw [Function.update_of_ne heq]
            exact hg i (by have : (i : ℕ) ≠ k := fun h ↦ heq (Fin.ext h); omega)
        rw [hdecomp B₁ hcongr₁ hadd₁ htriv₁, hdecomp B₂ hcongr₂ hadd₂ htriv₂, ihA, ihB]
    exact hind d le_rfl ℒs fun i hi ↦ (Nat.not_le.mpr i.isLt hi).elim

end Polarization

section SingleAffineOpen

/-- On any projective `R`-scheme `𝒳`, any finite set `S_pt : Finset 𝒳` is contained in a single
affine open of the form `L₀.obj.nonvanishingLocus s₀`. -/
theorem exists_affineOpen_containing_finset_of_isProjectiveOver (R : Type u) [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [𝒳.IsProjectiveOver R] (S_pt : Finset 𝒳) :
    ∃ (L₀ : InvertibleSheaf 𝒳) (s₀ : Γ(L₀.obj, ⊤)),
      IsAffineOpen (L₀.obj.nonvanishingLocus s₀) ∧
      (∀ x ∈ S_pt, x ∈ L₀.obj.nonvanishingLocus s₀) := by
  classical
  obtain ⟨N, i, _, _⟩ := ProperFiniteness.exists_closedImmersion_projSpace_of_isProjectiveOver
    (R := R) (X := 𝒳)
  let T : Finset (ProperFiniteness.projSpace R N) := S_pt.image i.base
  obtain ⟨D, hD_pos, g, hg⟩ := exists_homogeneous_avoiding_finset
    (fun j : ULift.{u} (Fin (N + 2)) ↦ ProperFiniteness.coord R N j.down)
    (fun j ↦ ProperFiniteness.coord_mem R N j.down)
    (Equiv.ulift.iSup_comp.trans (ProperFiniteness.iSup_chartOpen_eq_top R N)) T
  let OD : InvertibleSheaf (ProperFiniteness.projSpace R N) :=
    ⟨Proj.twistingSheaf (ProperFiniteness.symGraded R N) (D : ℤ), inferInstance⟩
  let s_proj : Γ(OD.obj, ⊤) :=
    Proj.toTwistingSheaf (ProperFiniteness.symGraded R N) rfl ⊤ g
  have hnv_proj :
      OD.obj.nonvanishingLocus s_proj =
        Proj.basicOpen (ProperFiniteness.symGraded R N) g.1 :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin (N + 2)) ↦ ProperFiniteness.coord R N j.down)
      (fun j ↦ ProperFiniteness.coord_mem R N j.down)
      (Equiv.ulift.iSup_comp.trans (ProperFiniteness.iSup_chartOpen_eq_top R N)) D g
  have haff_proj : IsAffineOpen (OD.obj.nonvanishingLocus s_proj) := by
    rw [hnv_proj]
    exact Proj.isAffineOpen_basicOpen (ProperFiniteness.symGraded R N) g.1 g.2 hD_pos
  let L₀ : InvertibleSheaf 𝒳 := (InvertibleSheaf.pullback i).obj OD
  let s₀ : Γ(L₀.obj, ⊤) := i.pullbackSections OD.obj ⊤ s_proj
  have hnv₀ : L₀.obj.nonvanishingLocus s₀ = i ⁻¹ᵁ OD.obj.nonvanishingLocus s_proj :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections i OD ⊤ s_proj
  refine ⟨L₀, s₀, ?_, fun x hx ↦ ?_⟩
  · rw [hnv₀]
    exact haff_proj.preimage i
  · rw [hnv₀, Scheme.Hom.mem_preimage, hnv_proj]
    exact hg (i.base x) (Finset.mem_image_of_mem i.base hx)

end SingleAffineOpen

section TwoPointStalk

private lemma primeSpectrum_asIdeal_eq_bot_of_ne_closedPoint {K : Type u} [NormedField K]
    [IsUltrametricDist K] (z : PrimeSpectrum (NormedField.valuationSubring K))
    (hz : z ≠ IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    z.asIdeal = ⊥ := by
  let R := NormedField.valuationSubring K
  have hlt : z.asIdeal ≠ IsLocalRing.maximalIdeal R := fun heq ↦
    hz (PrimeSpectrum.ext heq)
  have hle : z.asIdeal ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal z.isPrime.ne_top
  obtain ⟨r, hr_max, hr_not⟩ : ∃ r : R, r ∈ IsLocalRing.maximalIdeal R ∧ r ∉ z.asIdeal := by
    by_contra hno
    push Not at hno
    exact hlt (le_antisymm hle fun a ha ↦ hno a ha)
  have hr_norm : ‖(r : K)‖ < 1 :=
    (NormedField.mem_nonunits_valuationSubring_iff (K := K)).mp
      ((IsLocalRing.mem_maximalIdeal r).mp hr_max)
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  by_contra ha0
  have haK : (a : K) ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
  have ha_pos : 0 < ‖(a : K)‖ := norm_pos_iff.mpr haK
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha_pos hr_norm
  let q : R := ⟨(r : K) ^ n / (a : K), by
    change ‖(r : K) ^ n / (a : K)‖ ≤ 1
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hn.le ha_pos.le⟩
  have hmul : r ^ n = a * q := by
    apply Subtype.ext
    change (r : K) ^ n = (a : K) * ((r : K) ^ n / (a : K))
    field_simp [haK]
  have hpow : r ^ n ∈ z.asIdeal := hmul ▸ z.asIdeal.mul_mem_right q ha
  exact hr_not (z.isPrime.mem_of_pow_mem n hpow)

private lemma algebraMap_stalkSpecializes {R : Type u} [CommRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] {y ξ : 𝒳} (hsp : y ⤳ ξ) (c : R) :
    𝒳.presheaf.stalkSpecializes hsp (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap R (𝒳.presheaf.stalk y) c := by
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ)) ≫
          𝒳.presheaf.stalkSpecializes hsp) =
        Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk y))) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over R 𝒳 ξ, ← Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_comp_over]
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma algebraMap_stalkMap_model {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (x : X) (c : NormedField.valuationSubring K) :
    j.stalkMap x (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk (j x)) c) =
      algebraMap K (X.presheaf.stalk x) (c : K) := by
  let R := NormedField.valuationSubring K
  have hspec :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk (j x))) ≫ j.stalkMap x) =
        Spec.map (CommRingCat.ofHom ((algebraMap K (X.presheaf.stalk x)).comp R.subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_comp_over R 𝒳 (j x),
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, h𝒳.isPullback.w, ← Category.assoc,
      Scheme.fromSpecStalk_comp_over K X x, NormedField.specValuationSubringMap_def,
      ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma residueFieldCongr_residue_algebraMap {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {y z : 𝒳} (h : y = z) (c : R) :
    (𝒳.residueFieldCongr h).hom ((𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c)) =
      (𝒳.residue z).hom (algebraMap R (𝒳.presheaf.stalk z) c) := by
  subst h
  simp

private lemma residueFieldCongr_algebraMap {k : Type u} [Field k] {V : Scheme.{u}}
    [V.Over (Spec (.of k))] {x y : V} (h : x = y) (c : k) :
    (V.residueFieldCongr h).hom (algebraMap k (V.residueField x) c) =
      algebraMap k (V.residueField y) c := by
  subst h
  simp

private lemma isLocalHom_baseRingToStalk_of_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of R))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R) :
    IsLocalHom (algebraMap R (𝒳.presheaf.stalk ξ)) := by
  let zξ : Spec (𝒳.presheaf.stalk ξ) := IsLocalRing.closedPoint (𝒳.presheaf.stalk ξ)
  have hcomp := congrArg (fun f : Spec (𝒳.presheaf.stalk ξ) ⟶ Spec (.of R) ↦ f zξ)
    (Scheme.fromSpecStalk_comp_over R 𝒳 ξ)
  have hL : (𝒳.fromSpecStalk ξ ≫ (𝒳 ↘ Spec (.of R))) zξ = IsLocalRing.closedPoint R := by
    change (𝒳 ↘ Spec (.of R)) (𝒳.fromSpecStalk ξ zξ) = _
    rw [Scheme.fromSpecStalk_closedPoint, hξ]
  have hR : Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ))) zξ =
      IsLocalRing.closedPoint R := hcomp.symm.trans hL
  have hcomap : (IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ)).comap
      (algebraMap R (𝒳.presheaf.stalk ξ)) = IsLocalRing.maximalIdeal R :=
    congrArg PrimeSpectrum.asIdeal hR
  refine ⟨fun c hc ↦ ?_⟩
  by_contra hnu
  have hmem : c ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal c).mpr hnu
  rw [← hcomap, Ideal.mem_comap] at hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem hc

private lemma baseRingToFunctionField_model_compat {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (c : NormedField.valuationSubring K) :
    let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    j.functionFieldMap (algebraMap (NormedField.valuationSubring K) 𝒳.functionField c) =
      algebraMap K X.functionField (c : K) := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have hspec :
      Spec.map (CommRingCat.ofHom
          (algebraMap (NormedField.valuationSubring K) 𝒳.functionField) ≫ j.functionFieldMap) =
        Spec.map (CommRingCat.ofHom ((algebraMap K X.functionField).comp
          (NormedField.valuationSubring K).subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒳.isPullback.w,
      ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
      NormedField.specValuationSubringMap_def, ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

private lemma stalk_prime_eq_bot_or_maximalIdeal_of_trdeg_eq {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal))
    (p : PrimeSpectrum (𝒳.presheaf.stalk ξ))
    (hp : p.asIdeal < IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ)) :
    p.asIdeal = ⊥ := by
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let B := 𝒳.presheaf.stalk ξ
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  have _ : Nonempty U := ⟨⟨ξ, hξU⟩⟩
  let η : U := ⟨ξ, hξU⟩
  let p_ξ : Ideal Γ(𝒳, U) := (hU.primeIdealOf η).asIdeal
  let g_ξ : Γ(𝒳, U) →+* B := (𝒳.presheaf.germ U ξ hξU).hom
  let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf η
  have hloc_ξ : IsLocalization.AtPrime B p_ξ := hU.isLocalization_stalk η
  have hg_alg : ∀ a : Γ(𝒳, U), algebraMap Γ(𝒳, U) B a = g_ξ a := fun _ ↦ rfl
  let q : Ideal Γ(𝒳, U) := p.asIdeal.comap g_ξ
  have hq_prime : q.IsPrime := p.isPrime.comap g_ξ
  have hq_le : q ≤ p_ξ := fun a ha ↦ by
    by_contra ha_not
    have hu : IsUnit (g_ξ a) :=
      IsLocalization.map_units B (⟨a, ha_not⟩ : p_ξ.primeCompl)
    have hm : g_ξ a ∈ IsLocalRing.maximalIdeal B := hp.le ha
    exact (IsLocalRing.mem_maximalIdeal _).mp hm hu
  have hq_lt : q < p_ξ := lt_of_le_of_ne hq_le fun hq_eq ↦ by
    have hle_m : IsLocalRing.maximalIdeal B ≤ p.asIdeal := fun b hb ↦ by
      obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj p_ξ.primeCompl b
      change b * g_ξ s.1 = g_ξ a at hrs
      have hs_u : IsUnit (g_ξ s.1) := IsLocalization.map_units B s
      have hga_m : g_ξ a ∈ IsLocalRing.maximalIdeal B := by
        rw [← hrs]
        exact (IsLocalRing.maximalIdeal B).mul_mem_right (g_ξ s.1) hb
      have ha_pξ : a ∈ p_ξ := by
        by_contra ha_not
        exact (IsLocalRing.mem_maximalIdeal _).mp hga_m
          (IsLocalization.map_units B (⟨a, ha_not⟩ : p_ξ.primeCompl))
      have ha_q : a ∈ q := hq_eq.symm ▸ ha_pξ
      have hm : g_ξ a ∈ p.asIdeal := ha_q
      rw [← hrs] at hm
      have hmul := p.asIdeal.mul_mem_right ((hs_u.unit⁻¹ : Bˣ) : B) hm
      simpa [mul_assoc] using hmul
    exact hp.not_ge hle_m
  let q_pt : PrimeSpectrum Γ(𝒳, U) := ⟨q, hq_prime⟩
  let ηy : U := hU.isoSpec.inv q_pt
  let y : 𝒳 := ηy.1
  have hyU : y ∈ U := ηy.2
  have hq_pt_eq : hU.primeIdealOf ηy = q_pt := by
    change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q_pt = q_pt
    rw [Iso.inv_hom_id]
    rfl
  have hsp_y : y ⤳ ξ := by
    have hsp_pt : q_pt ⤳ hU.primeIdealOf η :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hq_le
    have hsp_U : ηy ⤳ η := by
      have h1 : hU.isoSpec.inv q_pt ⤳ hU.isoSpec.inv (hU.primeIdealOf η) :=
        hsp_pt.map hU.isoSpec.inv.continuous
      have h2 : hU.isoSpec.inv (hU.primeIdealOf η) = η := by
        change (hU.isoSpec.hom ≫ hU.isoSpec.inv) η = η
        rw [Iso.hom_inv_id]
        rfl
      rwa [h2] at h1
    exact hsp_U.map continuous_subtype_val
  have hy_ne : y ≠ ξ := fun h ↦ by
    have heq_η : ηy = η := Subtype.ext h
    have hpeq : q_pt = hU.primeIdealOf η := hq_pt_eq ▸ congrArg hU.primeIdealOf heq_η
    exact hq_lt.ne (congrArg PrimeSpectrum.asIdeal hpeq)
  have hy_not_sf : (𝒳 ↘ Spec (.of R)) y ≠ IsLocalRing.closedPoint R := fun hy_sf ↦ by
    have hmax := GraphCompactification.maximal_specialFiber_of_trdeg_ge K 𝒳 (X.varietyDim K)
      (fun w hw ↦ trdeg_residueField_le_varietyDim_of_model K h𝒳 hw) hξ htr.ge
    have hle_ξy : ξ ≤ y := Scheme.le_iff_specializes.mpr hsp_y
    have hle_yξ : y ≤ ξ := hmax.2 hy_sf hle_ξy
    exact hy_ne ((hsp_y.antisymm (Scheme.le_iff_specializes.mp hle_yξ)).eq)
  have hy_range : y ∈ j.opensRange := by
    have hz_bot : ((𝒳 ↘ Spec (.of R)) y).asIdeal = ⊥ :=
      primeSpectrum_asIdeal_eq_bot_of_ne_closedPoint _ hy_not_sf
    have hz_in_range : (𝒳 ↘ Spec (.of R)) y ∈
        Set.range (NormedField.specValuationSubringMap K) := by
      refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
      change Ideal.comap R.subtype ⊥ = ((𝒳 ↘ Spec (.of R)) y).asIdeal
      rw [hz_bot]
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    let isoPB : X ≅ pullback (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) :=
      h𝒳.isPullback.isoPullback
    have hj_eq : j = isoPB.hom ≫
        pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) :=
      (IsPullback.isoPullback_hom_fst h𝒳.isPullback).symm
    have hy_pb : y ∈ Set.range
        (pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K)) := by
      rw [Scheme.Pullback.range_fst]
      exact hz_in_range
    obtain ⟨w, hw⟩ := hy_pb
    rw [← hw]
    change pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) w ∈
      (j.opensRange : Set 𝒳)
    rw [Scheme.Hom.coe_opensRange]
    have hhom : isoPB.inv ≫ j =
        pullback.fst (𝒳 ↘ Spec (.of R)) (NormedField.specValuationSubringMap K) := by
      rw [hj_eq, Iso.inv_hom_id_assoc]
    exact ⟨isoPB.inv w, by rw [← Scheme.Hom.comp_apply, hhom, hw]⟩
  obtain ⟨x, hxj⟩ := hy_range
  by_contra hp_ne
  obtain ⟨b0, hb0_mem, hb0_ne⟩ : ∃ b : B, b ∈ p.asIdeal ∧ b ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hp_ne (eq_bot_iff.mpr hno)
  obtain ⟨⟨a0, s0⟩, hrs0⟩ := IsLocalization.surj p_ξ.primeCompl b0
  change b0 * g_ξ s0.1 = g_ξ a0 at hrs0
  have ha0_q : a0 ∈ q := by
    change g_ξ a0 ∈ p.asIdeal
    rw [← hrs0]
    exact p.asIdeal.mul_mem_right (g_ξ s0.1) hb0_mem
  have ha0_ne : a0 ≠ 0 := fun ha0_zero ↦ by
    have hb0s : b0 * g_ξ s0.1 = 0 := by rw [hrs0, ha0_zero, map_zero]
    have hs_u : IsUnit (g_ξ s0.1) := IsLocalization.map_units B s0
    exact hb0_ne (hs_u.mul_left_eq_zero.mp hb0s)
  have hx_ne : x ≠ genericPoint X := fun hx_gen ↦ by
    have hy_gen : y = genericPoint 𝒳 := by
      rw [← hxj, hx_gen, j.genericPoint_eq_of_isDominant]
    let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηy
    have hloc_y : IsLocalization.AtPrime (𝒳.presheaf.stalk y) q := by
      have h := hU.isLocalization_stalk ηy
      rwa [hq_pt_eq] at h
    have hinj_y : Function.Injective (𝒳.presheaf.germ U y hyU).hom :=
      @IsLocalization.injective Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        fun r (hr : r ∉ q) ↦ mem_nonZeroDivisors_of_ne_zero fun hr0 ↦ hr (hr0 ▸ q.zero_mem)
    have hgb_ne : (𝒳.presheaf.germ U y hyU).hom a0 ≠ 0 := fun h0 ↦
      ha0_ne (hinj_y (h0.trans (map_zero _).symm))
    let e_gen : (𝒳.presheaf.stalk y) ≃+* 𝒳.functionField :=
      (𝒳.presheaf.stalkCongr (.of_eq hy_gen)).commRingCatIsoToRingEquiv
    have hgb_u : IsUnit ((𝒳.presheaf.germ U y hyU).hom a0) := by
      have hu_ff : IsUnit (e_gen ((𝒳.presheaf.germ U y hyU).hom a0)) :=
        isUnit_iff_ne_zero.mpr (fun h0 ↦ hgb_ne (e_gen.injective (h0.trans (map_zero e_gen).symm)))
      simpa using hu_ff.map e_gen.symm.toRingHom
    obtain ⟨u, hu⟩ := hgb_u
    obtain ⟨⟨c, t⟩, hct⟩ :=
      @IsLocalization.surj Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1
    change (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 * (𝒳.presheaf.germ U y hyU).hom t.1 =
      (𝒳.presheaf.germ U y hyU).hom c at hct
    have hca0 : (𝒳.presheaf.germ U y hyU).hom (c * a0) = (𝒳.presheaf.germ U y hyU).hom t.1 := by
      rw [map_mul, ← hct, mul_assoc, mul_comm ((𝒳.presheaf.germ U y hyU).hom t.1), ← mul_assoc,
        ← hu]
      simp
    have ht_q : t.1 ∈ q := by
      rw [← hinj_y hca0]
      exact q.mul_mem_left c ha0_q
    exact t.2 ht_q
  let V := closedSubschemePt X x
  let ι : V ⟶ X := closedSubschemePtι X x
  let _ : V.Over (Spec (.of K)) := ⟨ι ≫ (X ↘ Spec (.of K))⟩
  have _ : IsIntegral V := isIntegral_closedSubschemePt X x
  have _ : IsClosedImmersion ι := isClosedImmersion_closedSubschemePtι X x
  have _ : ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have _ : LocallyOfFiniteType (V ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (ι ≫ (X ↘ Spec (.of K)))
    infer_instance
  have hrange_V : Set.range ι ≠ Set.univ := fun heq ↦ by
    have hgen_mem : genericPoint X ∈ Set.range ι := heq.symm ▸ Set.mem_univ _
    have hcl : Set.range ι = closure ({x} : Set X) := by
      have hcl_v : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
      rw [← Set.image_univ, ← hcl_v,
        ← ι.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous ι.continuous,
        Set.image_singleton, closedSubschemePtι_genericPoint]
    rw [hcl] at hgen_mem
    have hsp1 : x ⤳ genericPoint X := specializes_iff_mem_closure.mpr hgen_mem
    have hsp2 : genericPoint X ⤳ x := genericPoint_specializes x
    exact hx_ne (hsp1.antisymm hsp2).eq
  have hdimV_lt : V.varietyDim K < X.varietyDim K :=
    Scheme.varietyDim_lt_of_isClosedImmersion K ι hrange_V
  let _ : IsIso (j.residueFieldMap x) := inferInstance
  let res_to_y : B →+* 𝒳.residueField y :=
    (𝒳.residue y).hom.comp (𝒳.presheaf.stalkSpecializes hsp_y).hom
  have hker_res : RingHom.ker res_to_y = p.asIdeal := by
    ext b
    simp only [RingHom.mem_ker, res_to_y, RingHom.comp_apply]
    obtain ⟨⟨a, s⟩, hrs⟩ := IsLocalization.surj p_ξ.primeCompl b
    change b * g_ξ s.1 = g_ξ a at hrs
    have hs_nq : s.1 ∉ q := fun hs_q ↦ s.2 (hq_le hs_q)
    let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf ηy
    have hloc_y : IsLocalization.AtPrime (𝒳.presheaf.stalk y) q := by
      have h := hU.isLocalization_stalk ηy
      rwa [hq_pt_eq] at h
    have hinj_y : Function.Injective (𝒳.presheaf.germ U y hyU).hom :=
      @IsLocalization.injective Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        fun r (hr : r ∉ q) ↦ mem_nonZeroDivisors_of_ne_zero fun hr0 ↦ hr (hr0 ▸ q.zero_mem)
    have hs_uy : IsUnit ((𝒳.presheaf.germ U y hyU).hom s.1) :=
      @IsLocalization.map_units Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
        ⟨s.1, hs_nq⟩
    have hs_spec :
        (𝒳.presheaf.stalkSpecializes hsp_y).hom (g_ξ s.1) =
          (𝒳.presheaf.germ U y hyU).hom s.1 :=
      congrFun (congrArg DFunLike.coe
        (congrArg ConcreteCategory.hom (𝒳.presheaf.germ_stalkSpecializes hξU hsp_y))) s.1
    have ha_spec :
        (𝒳.presheaf.stalkSpecializes hsp_y).hom (g_ξ a) =
          (𝒳.presheaf.germ U y hyU).hom a :=
      congrFun (congrArg DFunLike.coe
        (congrArg ConcreteCategory.hom (𝒳.presheaf.germ_stalkSpecializes hξU hsp_y))) a
    have hmul_y :
        res_to_y b * (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom s.1) =
          (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom a) := by
      have := congrArg res_to_y hrs
      simpa [res_to_y, hs_spec, ha_spec] using this
    have hs_res_nz : (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom s.1) ≠ 0 := fun hz ↦
      not_isUnit_zero (hz ▸ hs_uy.map (𝒳.residue y).hom)
    have h_iff_a :
        res_to_y b = 0 ↔ (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom a) = 0 := by
      constructor
      · intro hb0; simp [hb0] at hmul_y; exact hmul_y.symm
      · intro ha0; rw [ha0, mul_eq_zero] at hmul_y; exact hmul_y.resolve_right hs_res_nz
    have ha_iff_q :
        (𝒳.residue y).hom ((𝒳.presheaf.germ U y hyU).hom a) = 0 ↔ a ∈ q := by
      change IsLocalRing.residue (𝒳.presheaf.stalk y) ((𝒳.presheaf.germ U y hyU).hom a) = 0 ↔
        a ∈ q
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
      constructor
      · intro hnu
        by_contra ha_nq
        exact hnu (@IsLocalization.map_units Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _
          hloc_y ⟨a, ha_nq⟩)
      · intro ha_q ⟨u, hu⟩
        obtain ⟨⟨c, t⟩, hct⟩ :=
          @IsLocalization.surj Γ(𝒳, U) _ q.primeCompl (𝒳.presheaf.stalk y) _ _ hloc_y
            (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1
        change (u⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 * (𝒳.presheaf.germ U y hyU).hom t.1 =
          (𝒳.presheaf.germ U y hyU).hom c at hct
        have hca : (𝒳.presheaf.germ U y hyU).hom (c * a) = (𝒳.presheaf.germ U y hyU).hom t.1 := by
          rw [map_mul, ← hct, mul_assoc, mul_comm ((𝒳.presheaf.germ U y hyU).hom t.1), ← mul_assoc,
            ← hu]
          simp
        exact t.2 (hinj_y hca ▸ q.mul_mem_left c ha_q)
    have hga_iff : b ∈ p.asIdeal ↔ a ∈ q := by
      constructor
      · intro hb
        change g_ξ a ∈ p.asIdeal
        rw [← hrs]
        exact p.asIdeal.mul_mem_right (g_ξ s.1) hb
      · intro ha
        have hga : g_ξ a ∈ p.asIdeal := ha
        rw [← hrs] at hga
        have hs_u : IsUnit (g_ξ s.1) := IsLocalization.map_units B s
        have hmul := p.asIdeal.mul_mem_right ((hs_u.unit⁻¹ : Bˣ) : B) hga
        simpa [mul_assoc] using hmul
    exact h_iff_a.trans (ha_iff_q.trans hga_iff.symm)
  let B' := B ⧸ p.asIdeal
  have _ : IsIso (V.residue (genericPoint V)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩
  let e_y_x : 𝒳.residueField y →+* X.residueField x :=
    (j.residueFieldMap x).hom.comp (𝒳.residueFieldCongr hxj.symm).hom.hom
  let φ_x_V : X.residueField x →+* V.functionField :=
    (inv (V.residue (genericPoint V))).hom.comp
      ((ι.residueFieldMap (genericPoint V)).hom.comp
        (X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom.hom)
  let ψ_B_V : B →+* V.functionField := φ_x_V.comp (e_y_x.comp res_to_y)
  have hker_ψ : RingHom.ker ψ_B_V = p.asIdeal := by
    ext b
    change φ_x_V (e_y_x (res_to_y b)) = 0 ↔ b ∈ p.asIdeal
    rw [(RingHom.injective φ_x_V).eq_iff' (map_zero φ_x_V),
      (RingHom.injective e_y_x).eq_iff' (map_zero e_y_x), ← RingHom.mem_ker, hker_res]
  let iB' : B' →+* V.functionField :=
    Ideal.Quotient.lift p.asIdeal ψ_B_V fun b hb ↦ by
      rw [← RingHom.mem_ker, hker_ψ]; exact hb
  have hiB' : Function.Injective iB' := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ψ_B_V b = 0 ↔ Ideal.Quotient.mk p.asIdeal b = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← RingHom.mem_ker, hker_ψ]
  let rB' : R →+* B' := (Ideal.Quotient.mk p.asIdeal).comp (algebraMap R B)
  have hL : ∀ c : R, iB' (rB' c) = algebraMap K V.functionField (c : K) := fun c ↦ by
    have h1 : (𝒳.residue y).hom ((𝒳.presheaf.stalkSpecializes hsp_y).hom (algebraMap R B c)) =
        (𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c) :=
      congrArg (𝒳.residue y).hom (algebraMap_stalkSpecializes 𝒳 hsp_y c)
    have h2 : (𝒳.residueFieldCongr hxj.symm).hom
        ((𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c)) =
        (𝒳.residue (j x)).hom (algebraMap R (𝒳.presheaf.stalk (j x)) c) :=
      residueFieldCongr_residue_algebraMap hxj.symm c
    have h3 : (j.residueFieldMap x).hom
        ((𝒳.residue (j x)).hom (algebraMap R (𝒳.presheaf.stalk (j x)) c)) =
        (X.residue x).hom (algebraMap K (X.presheaf.stalk x) (c : K)) := by
      rw [← algebraMap_stalkMap_model h𝒳 x c]
      exact (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap j x)
        (algebraMap R (𝒳.presheaf.stalk (j x)) c)).symm
    have h4 : (X.residue x).hom (algebraMap K (X.presheaf.stalk x) (c : K)) =
        algebraMap K (X.residueField x) (c : K) := by
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk]
      rfl
    have h5 : (X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom
        (algebraMap K (X.residueField x) (c : K)) =
        algebraMap K (X.residueField (ι (genericPoint V))) (c : K) :=
      residueFieldCongr_algebraMap (closedSubschemePtι_genericPoint X x).symm (c : K)
    have h6 : (ι.residueFieldMap (genericPoint V)).hom
        (algebraMap K (X.residueField (ι (genericPoint V))) (c : K)) =
        algebraMap K (V.residueField (genericPoint V)) (c : K) :=
      ι.residueFieldMap_algebraMap K (genericPoint V) (c : K)
    have h7 : (V.residue (genericPoint V)).hom (algebraMap K V.functionField (c : K)) =
        algebraMap K (V.residueField (genericPoint V)) (c : K) := by
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_apply,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
        RingHom.comp_apply, Scheme.residue_baseRingToStalk]
      rfl
    have h8 : (inv (V.residue (genericPoint V))).hom
        (algebraMap K (V.residueField (genericPoint V)) (c : K)) =
        algebraMap K V.functionField (c : K) := by
      rw [← h7]
      exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (V.residue (genericPoint V)))
        (algebraMap K V.functionField (c : K))
    change (inv (V.residue (genericPoint V))).hom ((ι.residueFieldMap (genericPoint V)).hom
      ((X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom.hom
        ((j.residueFieldMap x).hom ((𝒳.residueFieldCongr hxj.symm).hom.hom
          ((𝒳.residue y).hom ((𝒳.presheaf.stalkSpecializes hsp_y).hom
            (algebraMap R B c))))))) = _
    rw [h1]
    change (inv (V.residue (genericPoint V))).hom ((ι.residueFieldMap (genericPoint V)).hom
      ((X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom.hom
        ((j.residueFieldMap x).hom ((𝒳.residueFieldCongr hxj.symm).hom
          ((𝒳.residue y).hom (algebraMap R (𝒳.presheaf.stalk y) c)))))) = _
    rw [h2, h3, h4]
    change (inv (V.residue (genericPoint V))).hom ((ι.residueFieldMap (genericPoint V)).hom
      ((X.residueFieldCongr (closedSubschemePtι_genericPoint X x).symm).hom
        (algebraMap K (X.residueField x) (c : K)))) = _
    rw [h5, h6, h8]
  let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  let ρ : B' →+* 𝒳.residueField ξ :=
    Ideal.Quotient.lift p.asIdeal (𝒳.residue ξ).hom fun b hb ↦ by
      have hb_m : b ∈ IsLocalRing.maximalIdeal B := hp.le hb
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hb_m
  have hρ : Function.Surjective ρ := fun z ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk p.asIdeal b, rfl⟩
  have hF : ∀ c : R, ρ (rB' c) =
      algebraMap κ (𝒳.residueField ξ) (IsLocalRing.residue R c) := fun c ↦ by
    change (𝒳.residue ξ).hom (algebraMap R B c) =
      specialFiberResidueFieldHom K 𝒳 hξ (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue]
    rfl
  have htr_le := trdeg_le_of_valuationSubring R iB' hiB' rB' hL ρ hρ hF
  rw [htr, ← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := V)] at htr_le
  exact hdimV_lt.not_ge (Nat.cast_le.mp htr_le)

/-- At any special-fiber point `ξ` with `trdeg_{κ(K°)} κ(ξ) = dim_K X`, the radical of the
ideal generated by a pseudo-uniformizer `π` in `𝒪_{𝒳, ξ}` is the maximal ideal `m_ξ`. -/
lemma radical_span_pseudoUniformizer_eq_maximalIdeal {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal))
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Ideal.radical (Ideal.span (Set.singleton
        (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ) π))) =
      IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ) := by
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let R := NormedField.valuationSubring K
  let B := 𝒳.presheaf.stalk ξ
  let πB : B := algebraMap R B π
  have hπ_maxR : π ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal π).mpr
      ((NormedField.mem_nonunits_valuationSubring_iff (K := K)).mpr hπ1)
  have _ : IsLocalHom (algebraMap R B) :=
    isLocalHom_baseRingToStalk_of_closedPoint 𝒳 hξ
  have hπ_maxB : πB ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.mem_maximalIdeal πB).mpr fun hu ↦
      (IsLocalRing.mem_maximalIdeal π).mp hπ_maxR (IsUnit.of_map _ _ hu)
  have hπB_ne : πB ≠ 0 := fun h0 ↦ by
    let iB : B →+* X.functionField :=
      j.functionFieldMap.hom.comp (algebraMap B 𝒳.functionField)
    have hL : iB πB = algebraMap K X.functionField (π : K) := by
      change j.functionFieldMap (algebraMap B 𝒳.functionField (algebraMap R B π)) = _
      rw [← IsScalarTower.algebraMap_apply R B 𝒳.functionField π]
      exact baseRingToFunctionField_model_compat h𝒳 π
    have h0' : algebraMap K X.functionField (π : K) = 0 := by
      rw [← hL, h0, map_zero]
    exact hπ0 (((RingHom.injective (algebraMap K X.functionField)).eq_iff'
      (map_zero _)).mp h0')
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_maxB), inferInstance⟩
  · refine le_sInf fun q ⟨hq_span, hq_prime⟩ ↦ ?_
    have hle : q ≤ IsLocalRing.maximalIdeal B := IsLocalRing.le_maximalIdeal hq_prime.ne_top
    by_contra hnot
    have hlt : q < IsLocalRing.maximalIdeal B := lt_of_le_of_ne hle fun heq ↦
      hnot heq.ge
    have hq_bot : q = ⊥ :=
      stalk_prime_eq_bot_or_maximalIdeal_of_trdeg_eq h𝒳 hξ htr ⟨q, hq_prime⟩ hlt
    have hπ_mem : πB ∈ q := hq_span (Ideal.subset_span (Set.mem_singleton πB))
    rw [hq_bot, Ideal.mem_bot] at hπ_mem
    exact hπB_ne hπ_mem

end TwoPointStalk

end AlgebraicGeometry.ValLocalization
