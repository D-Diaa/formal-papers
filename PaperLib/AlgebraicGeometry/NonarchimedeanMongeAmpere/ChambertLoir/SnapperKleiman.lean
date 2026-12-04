module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperMultilinear
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperNakai

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProperCoherence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import PaperLib.AlgebraicGeometry.Normalization.Nagata

/-!
# Kleiman's Nef Theorem and Nakai–Moishezon Criterion for Proper Varieties

Proves Kleiman's nonnegativity theorem (`snapperIntersection_nonneg_of_isNefOver`,
`snapperSheaf_nonneg_of_isNefOver`) and the perturbation-ampleness theorem
(`isAmple_add_of_isNefOver_of_isAmple`) for arbitrary proper integral varieties over any field `k`:

1. Base cases (`d = 0`, and `d = 1` via curve normalization `X.fromNormalization`).
2. Inductive step `kleiman_step` on projective integral varieties of dimension `d₀ + 1 ≥ 2`,
   showing first that `snapperIntersection` with an ample head and nef tail is `≥ 0`, then ruling
   out nonpositive values on `(0, ∞)` of `P(t) = ((N + t H)^d)` via its largest positive root
   and `nakai_moishezon_step`, and finally extending to mixed nef tuples via `(N_i^{⊗ m} ⊗ H)`.
3. Simultaneous strong induction on `d = X.varietyDim k`, followed by Chow's lemma lifting to all
   proper integral `k`-varieties.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti.AlgebraicGeometry
open scoped Topology

namespace AlgebraicGeometry

section Helpers

private lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma tendsto_sum_finset {α β M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {l : Filter α} (s : Finset β) (f : β → α → M)
    (g : β → M) (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (g b))) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (𝓝 (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma snapperIntersection_congr_mk (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {n : ℕ} {Ls Ms : Fin n → InvertibleSheaf X}
    (hmk : ∀ i, LineBundleClass.mk (Ls i) = LineBundleClass.mk (Ms i)) :
    snapperIntersection k n Ls = snapperIntersection k n Ms := by
  simp only [snapperIntersection_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  exact Finset.prod_congr rfl fun i _ ↦ congrArg Inv.inv (hmk i)

private lemma topologicalKrullDim_support_le_of_isEffectiveCartier {X : Scheme.{u}}
    [IsLocallyNoetherian X] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    {d : ℕ} (hdim : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (I.support : Set X) ≤ (d : WithBot ℕ∞) := by
  have hsub_dim : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) := by
    by_cases hne : Nonempty I.subscheme
    · have hadd := hI.topologicalKrullDim_subscheme_add_one_le.trans hdim
      cases hK : topologicalKrullDim I.subscheme using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe m =>
        cases m using ENat.recTopCoe with
        | top =>
          rw [hK] at hadd
          have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
          rw [htop] at hadd
          exact absurd (top_le_iff.mp (WithBot.coe_le_coe.mp hadd)) (ENat.natCast_ne_top (d + 1))
        | coe n =>
          rw [hK] at hadd
          have hle : n + 1 ≤ d + 1 := by
            have h1 : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
                (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
              simpa [Nat.cast_add] using hadd
            exact_mod_cast h1
          exact_mod_cast (show n ≤ d by omega)
    · have hbot : topologicalKrullDim I.subscheme = ⊥ :=
        Order.krullDim_eq_bot_iff.mpr ⟨fun C ↦ hne ⟨C.isIrreducible.nonempty.some⟩⟩
      rw [hbot]
      exact bot_le
  have hrange : Set.range I.subschemeι = (I.support : Set X) := I.range_subschemeι
  have heq_range : topologicalKrullDim I.subscheme = topologicalKrullDim (Set.range I.subschemeι) :=
    (topologicalKrullDim_range_of_isPreimmersion I.subschemeι).symm
  rw [← hrange, ← heq_range]
  exact hsub_dim

private lemma functionFieldDegree_eq_one_of_isIso_functionFieldMap {W V : Scheme.{u}}
    [IsIntegral W] [IsIntegral V] (g : W ⟶ V) [IsDominant g] [IsIso g.functionFieldMap] :
    SchemeWeilDivisor.functionFieldDegree g = 1 := by
  rw [SchemeWeilDivisor.functionFieldDegree_def]
  have htop : g.functionFieldMap.hom.fieldRange = ⊤ := by
    ext x
    simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
    exact (ConcreteCategory.bijective_of_isIso g.functionFieldMap).2 x
  let e : W.functionField ≃ₗ[g.functionFieldMap.hom.fieldRange]
      g.functionFieldMap.hom.fieldRange :=
    { toFun := fun x ↦ ⟨x, htop.symm ▸ trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

private lemma snapperIntersection_pullback_eq_of_isIso_restrict (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] (U₀ : V.Opens) (hU₀ : (U₀ : Set V).Nonempty)
    [IsIso (g ∣_ U₀)] {d : ℕ} (hV : V.varietyDim k = d) (Ls : Fin d → InvertibleSheaf V) :
    W.varietyDim k = d ∧
      snapperIntersection k d (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) =
        snapperIntersection k d Ls := by
  have _ : IsNoetherian W := isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have hdom_iso := GraphCompactification.isDominant_and_isIso_functionFieldMap_of_isIso_restrict
    g U₀ hU₀
  have _ : IsDominant g := hdom_iso.1
  have _ : IsIso g.functionFieldMap := hdom_iso.2
  have hW : W.varietyDim k = d := by
    have _ : Nonempty U₀ := hU₀.to_subtype
    have hpre_ne : (g ⁻¹ᵁ U₀ : Set W).Nonempty := by
      obtain ⟨x, hx⟩ := hU₀
      exact ⟨((inv (g ∣_ U₀)) ⟨x, hx⟩).1, ((inv (g ∣_ U₀)) ⟨x, hx⟩).2⟩
    have _ : Nonempty (g ⁻¹ᵁ U₀) := hpre_ne.to_subtype
    let _ : U₀.toScheme.Over (Spec (.of k)) := ⟨U₀.ι ≫ (V ↘ Spec (.of k))⟩
    let _ : (g ⁻¹ᵁ U₀).toScheme.Over (Spec (.of k)) := ⟨(g ⁻¹ᵁ U₀).ι ≫ (W ↘ Spec (.of k))⟩
    have _ : U₀.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
    have _ : (g ⁻¹ᵁ U₀).ι.IsOver (Spec (.of k)) := ⟨rfl⟩
    have _ : (g ∣_ U₀).IsOver (Spec (.of k)) := ⟨by
      change ((g ∣_ U₀) ≫ U₀.ι) ≫ (V ↘ Spec (.of k)) = (g ⁻¹ᵁ U₀).ι ≫ (W ↘ Spec (.of k))
      rw [morphismRestrict_ι, Category.assoc,
        HomIsOver.comp_over (f := g) (S := Spec (.of k))]⟩
    have _ : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
    have _ : IsIntegral (g ⁻¹ᵁ U₀).toScheme := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
    have h1 := Scheme.varietyDim_eq_of_isOpenImmersion k (g ⁻¹ᵁ U₀).ι
    have h2 := Scheme.varietyDim_eq_of_iso k (asIso (g ∣_ U₀))
    have h3 := Scheme.varietyDim_eq_of_isOpenImmersion k U₀.ι
    rw [← h1, h2, h3, hV]
  refine ⟨hW, ?_⟩
  rw [snapperIntersection_pullback_eq_degree_mul k g hW hV Ls,
    functionFieldDegree_eq_one_of_isIso_functionFieldMap g, Nat.cast_one, one_mul]

private lemma snapperIntersection_pullback_eq_of_isClosedImmersion_varietyDim_eq
    (k : Type u) [Field k] {W V : Scheme.{u}}
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (ι : W ⟶ V) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))]
    {d : ℕ} (hW : W.varietyDim k = d) (hV : V.varietyDim k = d)
    (Ls : Fin d → InvertibleSheaf V) :
    snapperIntersection k d (fun j ↦ (InvertibleSheaf.pullback ι).obj (Ls j)) =
      snapperIntersection k d Ls := by
  have hrange : Set.range ι = Set.univ := by
    by_contra hne
    let C : Closeds V := ⟨Set.range ι, ι.isClosedEmbedding.isClosed_range⟩
    have hV_fin : topologicalKrullDim V ≠ ⊤ := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim k]
      exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
    have hlt := C.isClosed.topologicalKrullDim_lt hne hV_fin
    have heq_range : topologicalKrullDim W = topologicalKrullDim (C : Set V) :=
      (topologicalKrullDim_range_of_isPreimmersion ι).symm
    rw [← heq_range, Scheme.topologicalKrullDim_eq_varietyDim k,
      Scheme.topologicalKrullDim_eq_varietyDim k, hW, hV] at hlt
    exact lt_irrefl _ hlt
  have _ : Surjective ι := ⟨Set.range_eq_univ.mp hrange⟩
  have _ : IsIso ι := isIso_of_isClosedImmersion_of_surjective ι
  exact (snapperIntersection_pullback_eq_of_isIso_restrict k ι ⊤
    ⟨genericPoint V, trivial⟩ hV Ls).2

private lemma snapperIntersection_subset_perm_eq (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {d : ℕ} (N H : InvertibleSheaf X) (S : Finset (Fin d)) :
    snapperIntersection k d (fun i ↦ if i ∈ S then N else H) =
      snapperIntersection k d (fun i ↦ if i.1 < S.card then N else H) := by
  classical
  let B : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.1 < S.card
  have hS_le : S.card ≤ d := by simpa using S.card_le_univ
  have hB_card : B.card = S.card := by
    have hmap : B = Finset.image (fun j : Fin S.card ↦
        (⟨j.1, lt_of_lt_of_le j.2 hS_le⟩ : Fin d)) Finset.univ := by
      ext i
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by subst hj; exact j.2⟩
    rw [hmap, Finset.card_image_of_injective (s := Finset.univ)
      (f := fun j : Fin S.card ↦ (⟨j.1, lt_of_lt_of_le j.2 hS_le⟩ : Fin d))
      (fun a b hab ↦ by simpa [Fin.ext_iff] using hab), Finset.card_univ, Fintype.card_fin]
  let eB : B ≃ S := Fintype.equivOfCardEq (by simp [hB_card])
  have hBc_card : Fintype.card { a : Fin d // ¬ a ∈ B } =
      Fintype.card { a : Fin d // ¬ a ∈ S } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hB_card]
  let eBc : { a : Fin d // ¬ a ∈ B } ≃ { a : Fin d // ¬ a ∈ S } :=
    Fintype.equivOfCardEq hBc_card
  let σ₀ : (B ⊕ { a : Fin d // ¬ a ∈ B }) ≃ (S ⊕ { a : Fin d // ¬ a ∈ S }) := Equiv.sumCongr eB eBc
  let lB : Fin d ≃ (B ⊕ { a : Fin d // ¬ a ∈ B }) := (Equiv.sumCompl (· ∈ B)).symm
  let lS : (S ⊕ { a : Fin d // ¬ a ∈ S }) ≃ Fin d := Equiv.sumCompl (· ∈ S)
  let σ : Equiv.Perm (Fin d) := (lB.trans σ₀).trans lS
  have hσ_mem : ∀ i : Fin d, σ i ∈ S ↔ i.1 < S.card := by
    intro i
    have hiB : i ∈ B ↔ i.1 < S.card := by simp [B]
    rw [← hiB]
    dsimp only [σ, Equiv.trans_apply]
    cases hq : lB i with
    | inl b =>
      have hb := congrArg (Equiv.sumCompl (· ∈ B)) hq
      simp only [lB, Equiv.apply_symm_apply, Equiv.sumCompl_apply_inl] at hb
      subst hb
      have hlS : lS (σ₀ (Sum.inl b)) = (eB b : Fin d) := rfl
      rw [hlS]
      exact iff_of_true (eB b).2 b.2
    | inr b =>
      have hb := congrArg (Equiv.sumCompl (· ∈ B)) hq
      simp only [lB, Equiv.apply_symm_apply, Equiv.sumCompl_apply_inr] at hb
      subst hb
      have hlS : lS (σ₀ (Sum.inr b)) = (eBc b : Fin d) := rfl
      rw [hlS]
      exact iff_of_false (eBc b).2 b.2
  have hcomp : (fun i ↦ if i.1 < S.card then N else H) =
      (fun i ↦ if i ∈ S then N else H) ∘ σ := by
    funext i
    simp [hσ_mem i]
  rw [hcomp, snapperIntersection_perm]

private lemma snapperIntersection_linear_combo_expand (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] {d : ℕ}
    (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (N H : InvertibleSheaf X) (a b j : ℕ) (hj : j ≤ d) :
    snapperIntersection k d (fun i : Fin d ↦
        if i.1 < d - j then (N.npow b).tensorProduct (H.npow a) else H) =
      ∑ r ∈ Finset.range (d - j + 1),
        (Nat.choose (d - j) r : ℤ) * (b : ℤ) ^ (d - j - r) * (a : ℤ) ^ r *
          snapperIntersection k d (fun i : Fin d ↦ if i.1 < d - (j + r) then N else H) := by
  classical
  let T : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.1 < d - j
  have hT_card : T.card = d - j := by
    have hmap : T = Finset.image (fun m : Fin (d - j) ↦
        (⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le d j)⟩ : Fin d)) Finset.univ := by
      ext i
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ by subst hm; exact m.2⟩
    rw [hmap, Finset.card_image_of_injective (s := Finset.univ)
      (f := fun m : Fin (d - j) ↦ (⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le d j)⟩ : Fin d))
      (fun x y hxy ↦ by simpa [Fin.ext_iff] using hxy), Finset.card_univ, Fintype.card_fin]
  let Ms : Fin d → InvertibleSheaf X := fun i ↦ if i.1 < d - j then H.npow a else H
  have hLHS :
      (fun i : Fin d ↦ if i.1 < d - j then (N.npow b).tensorProduct (H.npow a) else H) =
        fun i : Fin d ↦ if i ∈ T then (N.npow b).tensorProduct (Ms i) else Ms i := by
    funext i
    by_cases h : i.1 < d - j <;> simp [T, Ms, h]
  rw [hLHS, snapperIntersection_tensor_npow_sum k hd (fun _ ↦ N) Ms b T]
  have hterm : ∀ S ∈ T.powerset,
      (b : ℤ) ^ S.card * snapperIntersection k d (fun i ↦ if i ∈ S then N else Ms i) =
        (b : ℤ) ^ S.card * (a : ℤ) ^ (d - j - S.card) *
          snapperIntersection k d (fun i : Fin d ↦ if i.1 < S.card then N else H) := by
    intro S hS
    have hST : S ⊆ T := Finset.mem_powerset.mp hS
    let G : Fin d → InvertibleSheaf X := fun i ↦ if i ∈ S then N else H
    let exp : Fin d → ℕ := fun i ↦ if i ∈ T \ S then a else 1
    have hmk : ∀ i : Fin d, LineBundleClass.mk ((G i).npow (exp i)) =
        LineBundleClass.mk (if i ∈ S then N else Ms i) := by
      intro i
      by_cases hiS : i ∈ S
      · have hin : i ∉ T \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hiS
        simp only [G, exp, hiS, hin, ↓reduceIte, InvertibleSheaf.mk_npow, pow_one]
      · by_cases hiT : i ∈ T
        · have hiTs : i ∈ T \ S := Finset.mem_sdiff.mpr ⟨hiT, hiS⟩
          have hid : i.1 < d - j := (Finset.mem_filter.mp hiT).2
          simp only [G, exp, Ms, hiS, hiTs, hid, ↓reduceIte]
        · have hiTs : i ∉ T \ S := fun h ↦ hiT (Finset.mem_sdiff.mp h).1
          have hid : ¬ (i.1 < d - j) := fun hc ↦ hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          simp only [G, exp, Ms, hiS, hiTs, hid, ↓reduceIte, InvertibleSheaf.mk_npow, pow_one]
    have hcongr := snapperIntersection_congr_mk k hmk
    rw [snapperIntersection_npow_all k hd G exp] at hcongr
    have hprod : (∏ i : Fin d, (exp i : ℤ)) = (a : ℤ) ^ (d - j - S.card) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
        (fun i ↦ i ∈ T \ S) (fun i ↦ (exp i : ℤ))
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∈ T \ S), (exp i : ℤ)) =
          (a : ℤ) ^ (T \ S).card := by
        have hfl : Finset.univ.filter (fun i : Fin d ↦ i ∈ T \ S) = T \ S := by
          ext i; simp
        rw [hfl]
        have hconst : ∀ i ∈ T \ S, (exp i : ℤ) = (a : ℤ) := fun i hi ↦ by
          dsimp only [exp]
          simp only [hi, ↓reduceIte]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i ∈ T \ S), (exp i : ℤ)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hni : i ∉ T \ S := (Finset.mem_filter.mp hi).2
        dsimp only [exp]
        simp only [hni, ↓reduceIte, Nat.cast_one]
      rw [← hsplit, h1, h2, mul_one, Finset.card_sdiff_of_subset hST, hT_card]
    rw [hprod] at hcongr
    rw [← hcongr, snapperIntersection_subset_perm_eq k N H S]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hfib : ∑ S ∈ T.powerset, (b : ℤ) ^ S.card * (a : ℤ) ^ (d - j - S.card) *
        snapperIntersection k d (fun i : Fin d ↦ if i.1 < S.card then N else H) =
      ∑ m ∈ Finset.range (d - j + 1), ∑ S ∈ T.powersetCard m,
        (b : ℤ) ^ S.card * (a : ℤ) ^ (d - j - S.card) *
          snapperIntersection k d (fun i : Fin d ↦ if i.1 < S.card then N else H) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (d - j + 1)) (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans_eq hT_card)))]
    refine Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
  rw [hfib, ← Finset.sum_range_reflect
    (fun m ↦ ∑ S ∈ T.powersetCard m,
      (b : ℤ) ^ S.card * (a : ℤ) ^ (d - j - S.card) *
        snapperIntersection k d (fun i : Fin d ↦ if i.1 < S.card then N else H)) (d - j + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub1 : (d - j + 1 - 1 - r) = d - j - r := by omega
  rw [hsub1]
  have hsum_card : ∑ S ∈ T.powersetCard (d - j - r),
      (b : ℤ) ^ S.card * (a : ℤ) ^ (d - j - S.card) *
        snapperIntersection k d (fun i : Fin d ↦ if i.1 < S.card then N else H) =
      ((T.powersetCard (d - j - r)).card : ℤ) *
        ((b : ℤ) ^ (d - j - r) * (a : ℤ) ^ (d - j - (d - j - r)) *
          snapperIntersection k d (fun i : Fin d ↦ if i.1 < d - j - r then N else H)) := by
    rw [Finset.sum_congr rfl fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp hS).2]]
    simp [Finset.sum_const]
  rw [hsum_card, Finset.card_powersetCard, hT_card]
  have hsub2 : d - j - (d - j - r) = r := by omega
  have hsub3 : d - j - r = d - (j + r) := by omega
  have hch : Nat.choose (d - j) (d - j - r) = Nat.choose (d - j) r :=
    Nat.choose_symm hr_le
  rw [hsub2, hch, hsub3]
  ring

end Helpers

section BaseCases

/-- In dimension `0`, `snapperIntersection` is non-negative (in fact `H⁰(𝒪_X)` finrank). -/
theorem snapperIntersection_nonneg_of_dim_zero (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (Ls : Fin 0 → InvertibleSheaf X) :
    0 ≤ snapperIntersection k 0 Ls := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp [Finset.eq_empty_of_isEmpty]
  rw [snapperIntersection_def, huniv]
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty,
    LineBundleClass.eulerCharThrough_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact Int.natCast_nonneg _

/-- Curve base case (`d = 1`) via normalization `X.fromNormalization` of proper integral curves. -/
theorem snapperIntersection_nonneg_of_dim_one (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hdim : X.varietyDim k = 1) (Ls : Fin 1 → InvertibleSheaf X)
    (hLs : ∀ j, IsNefOver k (Ls j)) :
    0 ≤ snapperIntersection k 1 Ls := by
  have _ : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of k))
  let C := X.normalization
  let ν : C ⟶ X := X.fromNormalization
  have _ : IsIntegral C := Scheme.isIntegral_normalization X
  have _ : IsFinite ν := IsNagataScheme.isFinite_fromNormalization
  have _ : TauCeti.AlgebraicGeometry.IsModification ν :=
    IsNagataScheme.isModification_fromNormalization
  let _ : C.Over (Spec (.of k)) := ⟨ν ≫ (X ↘ Spec (.of k))⟩
  have _ : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (ν ≫ (X ↘ Spec (.of k))))
  have _ : C.IsProperVarietyOver k := Scheme.IsProperVarietyOver.of_isProper k
  have hX_krull : topologicalKrullDim X ≤ 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]; rfl
  have _ : TauCeti.AlgebraicGeometry.IsRegular C :=
    IsNagataScheme.isRegular_normalization_of_topologicalKrullDim_le_one hX_krull
  obtain ⟨U₀, hU₀_dense, _, _⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  have hU₀_ne : (U₀ : Set X).Nonempty := by
    obtain ⟨u, _, hu⟩ := hU₀_dense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
    exact ⟨u, hu⟩
  obtain ⟨hC_dim, hpull⟩ :=
    snapperIntersection_pullback_eq_of_isIso_restrict k ν U₀ hU₀_ne hdim Ls
  rw [← hpull]
  let M : InvertibleSheaf C := (InvertibleSheaf.pullback ν).obj (Ls 0)
  have hM_nef : IsNefOver k M := IsNefOver.pullback ν (hLs 0)
  have hM_deg : 0 ≤ LineBundleClass.intersectionNumber k (𝟙 C) (LineBundleClass.mk M) :=
    (isNefOver_def k M).mp hM_nef C hC_dim (𝟙 C)
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {(0 : Fin 1)}} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; rw [Subsingleton.elim i 0]; simp [h0]
    · left; ext i; rw [Subsingleton.elim i 0]; simp [h0]
  have hne : (∅ : Finset (Fin 1)) ≠ {(0 : Fin 1)} := by simp
  have hsnap_eq : snapperIntersection k 1 (fun j ↦ (InvertibleSheaf.pullback ν).obj (Ls j)) =
      LineBundleClass.intersectionNumber k (𝟙 C) (LineBundleClass.mk M) := by
    have hL0 : (fun j : Fin 1 ↦ (InvertibleSheaf.pullback ν).obj (Ls j)) = fun _ ↦ M := by
      ext j; rw [Subsingleton.elim j 0]
    rw [hL0, snapperIntersection_def, huniv, Finset.sum_pair hne]
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Finset.card_singleton,
      pow_one, neg_one_mul, Finset.prod_singleton]
    have _ : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
    have hC_krull : topologicalKrullDim C = 1 := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim k, hC_dim]; rfl
    have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr hC_krull.le
    have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
      fun _ ↦ inferInstance
    have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
      finiteDimensional_cohomology_one_trivial_of_isProper k hC_krull
    have hinv_deg := LineBundleClass.intersectionNumber_inv k (𝟙 C) (LineBundleClass.mk M)
    have hpb_id : ∀ a : LineBundleClass C, LineBundleClass.pullback (𝟙 C) a = a := fun a ↦ by
      change (LineBundleClass.pullback (𝟙 C)) a = id a
      rw [LineBundleClass.pullback_id]
      rfl
    rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
      hpb_id, hpb_id] at hinv_deg
    have heuler_inv : LineBundleClass.eulerDegree k (LineBundleClass.mk M)⁻¹ =
        LineBundleClass.eulerCharThrough k 1 (LineBundleClass.mk M)⁻¹ -
          LineBundleClass.eulerCharThrough k 1 (1 : LineBundleClass C) := by
      obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective (LineBundleClass.mk M)⁻¹
      rw [← hN, LineBundleClass.eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub,
        LineBundleClass.eulerCharThrough_def, LineBundleClass.eulerCharThrough_def,
        ← LineBundleClass.mk_trivial]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
        pow_one, neg_one_mul, PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_def,
        LineBundleClass.lift_mk]
      ring
    rw [LineBundleClass.intersectionNumber_def, hpb_id]
    linarith
  linarith

end BaseCases

section InductiveStep

/-- If `Ls 0` is ample and all `Ls j` are nef on a proper integral variety of dim `d₀ + 1`,
assuming Kleiman's theorem in dimension `d₀`, then `0 ≤ snapperIntersection k (d₀ + 1) Ls`. -/
private lemma ample_head_nonneg (k : Type u) [Field k] {d₀ : ℕ}
    (hIH_KL : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      [IsProper (W ↘ Spec (.of k))], W.varietyDim k = d₀ →
      ∀ (Ms : Fin d₀ → InvertibleSheaf W), (∀ j, IsNefOver k (Ms j)) →
        0 ≤ snapperIntersection k d₀ Ms)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hdim : X.varietyDim k = d₀ + 1) (Ls : Fin (d₀ + 1) → InvertibleSheaf X)
    (hL0 : (Ls 0).IsAmple) (hLs : ∀ j, IsNefOver k (Ls j)) :
    0 ≤ snapperIntersection k (d₀ + 1) Ls := by
  obtain ⟨m₀, _, hm₀⟩ := hL0.exists_forall_ge_npow_isVeryAmple k
  let m := max m₀ 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hLm_va : ((Ls 0).npow m).IsVeryAmple k := hm₀ m (le_max_left _ _)
  have hLm_gg : ((Ls 0).npow m).IsGloballyGenerated := hLm_va.isGloballyGenerated
  obtain ⟨s, hs_mem⟩ :=
    (InvertibleSheaf.isGloballyGenerated_iff.mp hLm_gg) (genericPoint X)
  have hs0 : s ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs_mem
    exact hs_mem
  let Ls' : Fin (d₀ + 1) → InvertibleSheaf X := Function.update Ls 0 ((Ls 0).npow m)
  have hLs'0 : Ls' 0 = (Ls 0).npow m := Function.update_self 0 _ Ls
  let e_obj : ((Ls 0).npow m).obj ≅ (Ls' 0).obj :=
    eqToIso (congrArg (fun L : InvertibleSheaf X ↦ L.obj) hLs'0.symm)
  let s' : Γ((Ls' 0).obj, ⊤) := e_obj.hom.app ⊤ s
  have hs'0 : s' ≠ 0 := by
    intro h0
    apply hs0
    have hinv : e_obj.inv.app ⊤ s' = s := by
      change (e_obj.hom ≫ e_obj.inv).app ⊤ s = s
      rw [e_obj.hom_inv_id]
      rfl
    rw [← hinv, h0, map_zero]
  obtain ⟨I, hI, _, hcart⟩ :=
    snapperIntersection_cons_isEffectiveCartier k hdim Ls' hs'0
  have hX_krull : topologicalKrullDim X ≤ ((d₀ + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]
  have hLs'_eq : snapperIntersection k (d₀ + 1) Ls' =
      (m : ℤ) * snapperIntersection k (d₀ + 1) Ls := by
    dsimp only [Ls']
    rw [snapperIntersection_update_npow k hX_krull Ls 0 (Ls 0) m, Function.update_eq_self]
  have hsucc : Ls' ∘ Fin.succ = Ls ∘ Fin.succ :=
    funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ Ls
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : (𝟙_ I.subscheme.Modules).IsCoherent := inferInstance
  have _ : ((Scheme.Modules.pushforward I.subschemeι).obj
      (𝟙_ I.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι _
  have hI_dim : topologicalKrullDim (I.support : Set X) ≤ (d₀ : WithBot ℕ∞) :=
    topologicalKrullDim_support_le_of_isEffectiveCartier hI hX_krull
  have hI_supp : IsSupportedOn ((Scheme.Modules.pushforward I.subschemeι).obj
      (𝟙_ I.subscheme.Modules)) I.support :=
    isSupportedOn_pushforward_of_isClosedImmersion I.subschemeι _ I.support
      I.range_subschemeι.le
  have hnonneg_sheaf := snapperSheaf_nonneg_of_isSupportedOn k hIH_KL (d₀ + 1) hX_krull
    I.support hI_dim _ hI_supp (Ls ∘ Fin.succ) (fun j ↦ hLs _)
  rw [hsucc] at hcart
  have hmul_nonneg : 0 ≤ (m : ℤ) * snapperIntersection k (d₀ + 1) Ls := by
    rw [← hLs'_eq, hcart]; exact hnonneg_sheaf
  exact nonneg_of_mul_nonneg_right hmul_nonneg (Int.natCast_pos.mpr hm_pos)

/-- Ampleness criterion for `(N^b ⊗ H^a)` on projective `X` of dim `d₀ + 1` given its positive
self-intersection and the inductive hypotheses for Kleiman and Nakai–Moishezon in dim `≤ d₀`. -/
private lemma isAmple_tensor_npow_of_self_pos (k : Type u) [Field k] {d₀ : ℕ}
    (hIH_NM : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      [W.IsProjectiveOver k], 1 ≤ W.varietyDim k → W.varietyDim k ≤ d₀ →
      ∀ M : InvertibleSheaf W,
        (∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ W)
          [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
            0 < snapperIntersection k (V.varietyDim k)
              (fun _ ↦ (InvertibleSheaf.pullback ι).obj M)) →
        M.IsAmple)
    (hIH_KL : ∀ e : ℕ, e ≤ d₀ →
      ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        [IsProper (W ↘ Spec (.of k))], W.varietyDim k = e →
        ∀ (Ms : Fin e → InvertibleSheaf W), (∀ j, IsNefOver k (Ms j)) →
          0 ≤ snapperIntersection k e Ms)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [X.IsProjectiveOver k]
    (hdim : X.varietyDim k = d₀ + 1) (N H : InvertibleSheaf X) (hN : IsNefOver k N)
    (hH : H.IsAmple) {a b : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (hpos_top : 0 < snapperIntersection k (d₀ + 1)
      (fun _ ↦ (N.npow b).tensorProduct (H.npow a))) :
    ((N.npow b).tensorProduct (H.npow a)).IsAmple := by
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  let M := (N.npow b).tensorProduct (H.npow a)
  refine nakai_moishezon_step k hIH_NM hdim M fun V _ _ ι _ _ hV_pos ↦ ?_
  have _ : IsProper (V ↘ Spec (.of k)) := by
    rw [← HomIsOver.comp_over (f := ι) (S := Spec (.of k))]
    infer_instance
  have hV_le : V.varietyDim k ≤ d₀ + 1 := by
    have h1 : (V.varietyDim k : WithBot ℕ∞) ≤ ((d₀ + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← Scheme.topologicalKrullDim_eq_varietyDim k, ← hdim,
        ← Scheme.topologicalKrullDim_eq_varietyDim k]
      exact ι.isClosedEmbedding.isInducing.topologicalKrullDim_le
    exact_mod_cast h1
  rcases lt_or_eq_of_le hV_le with hV_lt | hV_eq
  · have hV_le_d0 : V.varietyDim k ≤ d₀ := Nat.lt_succ_iff.mp hV_lt
    let e := V.varietyDim k
    let NV := (InvertibleSheaf.pullback ι).obj (N.npow b)
    let HV := (InvertibleSheaf.pullback ι).obj (H.npow a)
    have hNV_nef : IsNefOver k NV := IsNefOver.pullback ι (hN.npow b)
    have hH_cls : (LineBundleClass.mk H).IsAmple := InvertibleSheaf.isAmple_iff.mp hH
    have _ : IsFinite ι := inferInstance
    have hHV_cls_amp : (LineBundleClass.pullback ι (LineBundleClass.mk H)).IsAmple :=
      hH_cls.pullback_of_isFinite ι
    have hHV_amp : HV.IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow,
        ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply]
      exact hHV_cls_amp.pow ha
    have hHV_nef : IsNefOver k HV := isNefOver_of_isAmple k hHV_amp
    have heq_pb : snapperIntersection k e (fun _ ↦ (InvertibleSheaf.pullback ι).obj M) =
        snapperIntersection k e (fun i : Fin e ↦
          if i ∈ (Finset.univ : Finset (Fin e)) then (HV.npow 1).tensorProduct NV else NV) := by
      simp only [snapperIntersection_def]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Finset.mem_univ, ↓reduceIte]
      have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj M) =
          LineBundleClass.mk ((HV.npow 1).tensorProduct NV) := by
        rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
          ← LineBundleClass.pullbackHom_apply, map_mul, LineBundleClass.pullbackHom_apply,
          LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
          LineBundleClass.pullback_mk, mul_comm, LineBundleClass.mk_tensorProduct,
          InvertibleSheaf.mk_npow, pow_one]
      rw [h1]
    have hV_krull : topologicalKrullDim V ≤ (e : WithBot ℕ∞) := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    rw [heq_pb, snapperIntersection_tensor_npow_sum k hV_krull (fun _ ↦ HV) (fun _ ↦ NV) 1
      Finset.univ]
    refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨Finset.univ, Finset.mem_powerset.mpr le_rfl, ?_⟩
    · simp only [Nat.cast_one, one_pow, one_mul]
      refine hIH_KL e hV_le_d0 V rfl _ fun j ↦ ?_
      by_cases hj : j ∈ S
      · simp [hj, hHV_nef]
      · simp [hj, hNV_nef]
    · simp only [Nat.cast_one, one_pow, one_mul, Finset.mem_univ, ↓reduceIte]
      exact snapperIntersection_pos_of_isAmple k hHV_amp
  · have heq := snapperIntersection_pullback_eq_of_isClosedImmersion_varietyDim_eq k ι hV_eq hdim
      (fun _ ↦ M)
    have hcongr : ∀ {e : ℕ} (he : e = d₀ + 1),
        snapperIntersection k e (fun _ ↦ (InvertibleSheaf.pullback ι).obj M) =
          snapperIntersection k (d₀ + 1) (fun _ ↦ (InvertibleSheaf.pullback ι).obj M) := by
      intro e he; subst he; rfl
    rw [hcongr hV_eq, heq]
    exact hpos_top

/-- Kleiman's theorem inductive step on projective integral `k`-varieties of dim `d₀ + 1 ≥ 2`. -/
theorem kleiman_step_projective (k : Type u) [Field k] {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hIH_NM : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
      [W.IsProjectiveOver k], 1 ≤ W.varietyDim k → W.varietyDim k ≤ d₀ →
      ∀ M : InvertibleSheaf W,
        (∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ W)
          [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
            0 < snapperIntersection k (V.varietyDim k)
              (fun _ ↦ (InvertibleSheaf.pullback ι).obj M)) →
        M.IsAmple)
    (hIH_KL : ∀ e : ℕ, e ≤ d₀ →
      ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        [IsProper (W ↘ Spec (.of k))], W.varietyDim k = e →
        ∀ (Ms : Fin e → InvertibleSheaf W), (∀ j, IsNefOver k (Ms j)) →
          0 ≤ snapperIntersection k e Ms)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [X.IsProjectiveOver k]
    (hdim : X.varietyDim k = d₀ + 1) (Ls : Fin (d₀ + 1) → InvertibleSheaf X)
    (hLs : ∀ j, IsNefOver k (Ls j)) :
    0 ≤ snapperIntersection k (d₀ + 1) Ls := by
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  let d := d₀ + 1
  have hdim_d : X.varietyDim k = d := hdim
  have hd_krull : topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim_d]
  obtain ⟨H, hH⟩ := exists_isAmple_of_isProjectiveOver k X
  have hH_nef : IsNefOver k H := isNefOver_of_isAmple k hH
  have hH_pos : 0 < (snapperIntersection k d (fun _ ↦ H) : ℝ) := by
    have hpos : 0 < snapperIntersection k d (fun _ ↦ H) := by
      have hc : ∀ {e : ℕ} (_ : X.varietyDim k = e),
          snapperIntersection k e (fun _ ↦ H) =
            snapperIntersection k (X.varietyDim k) (fun _ ↦ H) := by
        intro e he; subst he; rfl
      rw [hc hdim_d]
      exact snapperIntersection_pos_of_isAmple k hH
    exact Int.cast_pos.mpr hpos
  have hN_pow_amp : ∀ (N : InvertibleSheaf X), IsNefOver k N →
      ∀ a b : ℕ, 0 < a → 0 < b → ((N.npow b).tensorProduct (H.npow a)).IsAmple := by
    intro N hN
    let c : ℕ → ℝ := fun m ↦
      (snapperIntersection k d (fun i : Fin d ↦ if i.1 < d - m then N else H) : ℝ)
    let Q : ℕ → ℝ → ℝ := fun j t ↦
      ∑ r ∈ Finset.range (d - j + 1), (Nat.choose (d - j) r : ℝ) * t ^ r * c (j + r)
    have hQ_cont : ∀ j : ℕ, Continuous (Q j) := fun j ↦
      continuous_sum_finset (Finset.range (d - j + 1))
        (fun r (t : ℝ) ↦ (Nat.choose (d - j) r : ℝ) * t ^ r * c (j + r))
        fun r _ ↦ (continuous_const.mul (continuous_pow r)).mul continuous_const
    have hQ_rat : ∀ (a b j : ℕ), 0 < b → j ≤ d →
        Q j ((a : ℝ) / (b : ℝ)) =
          (snapperIntersection k d (fun i : Fin d ↦
            if i.1 < d - j then (N.npow b).tensorProduct (H.npow a) else H) : ℝ) /
            (b : ℝ) ^ (d - j) := by
      intro a b j hb hj
      have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
      have hexp := snapperIntersection_linear_combo_expand k hd_krull N H a b j hj
      have hexpR := congrArg (Int.cast (R := ℝ)) hexp
      push_cast at hexpR
      rw [hexpR, Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ d - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpow_sub : (b : ℝ) ^ (d - j) = (b : ℝ) ^ (d - j - r) * (b : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr_le]
      rw [div_pow, hpow_sub]
      dsimp only [c]
      field_simp [hb_ne]
    have hQ_d : ∀ t : ℝ, Q d t = (snapperIntersection k d (fun _ ↦ H) : ℝ) := by
      intro t
      dsimp only [Q, c]
      rw [Nat.sub_self, Finset.range_one, Finset.sum_singleton]
      simp
    have hQ_pos_all : ∀ t : ℝ, 0 < t → 0 < Q 0 t := by
      by_contra hneg
      push Not at hneg
      obtain ⟨t₁, ht₁_pos, ht₁_le⟩ := hneg
      let S₀ : Set ℝ := { t : ℝ | 0 < t ∧ Q 0 t ≤ 0 }
      have hS₀_ne : S₀.Nonempty := ⟨t₁, ht₁_pos, ht₁_le⟩
      have hQ_atTop : Tendsto (Q 0) atTop atTop := by
        let rest : ℝ → ℝ := fun t ↦
          ∑ r ∈ Finset.range d, (Nat.choose d r : ℝ) * t ^ r * c r
        have hQ0_split : ∀ t : ℝ, Q 0 t = c d * t ^ d + rest t := fun t ↦ by
          dsimp only [Q, rest]
          rw [Nat.sub_zero, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
            zero_add, add_comm]
          refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun r _ ↦ by simp)
        have hcd_eq : c d = (snapperIntersection k d (fun _ ↦ H) : ℝ) := by
          dsimp only [c]
          exact congrArg (Int.cast (R := ℝ)) (congrArg (snapperIntersection k d)
            (funext fun i ↦ by simp))
        have hd_pos : 0 < d := by omega
        have hdeg : Tendsto (fun t : ℝ ↦ (Q 0 t) / t ^ d) atTop (𝓝 (c d)) := by
          have hrest : Tendsto (fun t : ℝ ↦ rest t / t ^ d) atTop (𝓝 0) := by
            have hsum_lim : Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range d,
                ((Nat.choose d r : ℝ) * c r) * (t ^ r / t ^ d)) atTop
                (𝓝 (∑ _r ∈ Finset.range d, 0)) :=
              tendsto_sum_finset (Finset.range d)
                (fun r (t : ℝ) ↦ ((Nat.choose d r : ℝ) * c r) * (t ^ r / t ^ d))
                (fun _ ↦ 0) fun r hr ↦ by
                have hr_lt : r < d := Finset.mem_range.mp hr
                have hlim_pow : Tendsto (fun t : ℝ ↦ t ^ r / t ^ d) atTop (𝓝 0) := by
                  have hinv : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t ^ (d - r)) atTop (𝓝 0) :=
                    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
                  refine (hinv.congr' ?_)
                  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
                  have : d = r + (d - r) := by omega
                  conv_rhs => rhs; rw [this, pow_add]
                  field_simp [ht.ne']
                simpa using (tendsto_const_nhds (x := (Nat.choose d r : ℝ) * c r)).mul hlim_pow
            simp only [Finset.sum_const_zero] at hsum_lim
            refine hsum_lim.congr fun t ↦ ?_
            dsimp only [rest]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          have h1 : Tendsto (fun t : ℝ ↦ c d + rest t / t ^ d) atTop (𝓝 (c d + 0)) :=
            tendsto_const_nhds.add hrest
          rw [add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [hQ0_split t, add_div, mul_div_cancel_right₀ _ (pow_ne_zero d ht.ne')]
        have hpos_cd : 0 < c d := hcd_eq ▸ hH_pos
        have hdiv_large : ∀ᶠ t : ℝ in atTop, c d / 2 ≤ Q 0 t / t ^ d :=
          (hdeg.eventually (le_mem_nhds (by linarith)))
        refine tendsto_atTop.mpr fun B ↦ ?_
        filter_upwards [hdiv_large, eventually_gt_atTop (0 : ℝ),
          (tendsto_pow_atTop hd_pos.ne').eventually (eventually_ge_atTop (B * 2 / c d + 1))]
          with t h1 h2 h3
        have ht_pow_pos : 0 < t ^ d := pow_pos h2 d
        have hmul : (c d / 2) * t ^ d ≤ Q 0 t := (le_div_iff₀ ht_pow_pos).mp h1
        have hB : B ≤ (c d / 2) * t ^ d := by
          have : B * 2 / c d ≤ t ^ d := by linarith
          calc B = (c d / 2) * (B * 2 / c d) := by field_simp [hpos_cd.ne']
            _ ≤ (c d / 2) * t ^ d := mul_le_mul_of_nonneg_left this (by positivity)
        exact hB.trans hmul
      obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hQ_atTop 1)
      have hS₀_bdd : BddAbove S₀ := ⟨M, fun t ht ↦ by
        by_contra hgt
        push Not at hgt
        have h1 := hM t hgt.le
        linarith [ht.2]⟩
      let t₀ := sSup S₀
      have ht₀_ge : t₁ ≤ t₀ := le_csSup hS₀_bdd ⟨ht₁_pos, ht₁_le⟩
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht₁_pos ht₀_ge
      have hQ_gt : ∀ t : ℝ, t₀ < t → 0 < Q 0 t := fun t ht ↦ by
        by_contra hle
        push Not at hle
        exact absurd (le_csSup hS₀_bdd ⟨ht₀_pos.trans ht, hle⟩) (not_le_of_gt ht)
      have hQ_le_t₀ : Q 0 t₀ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuous_iff.mp (hQ_cont 0) t₀ (Q 0 t₀ / 2) (by linarith)
        obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_lt_csSup hS₀_ne (by linarith : t₀ - δ < t₀)
        have hs_dist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith [le_csSup hS₀_bdd hs_mem]⟩
        have hQ_s := hδ s hs_dist
        rw [Real.dist_eq, abs_lt] at hQ_s
        linarith [hs_mem.2]
      have hchain_rat : ∀ (a b : ℕ), 0 < a → 0 < b → t₀ < (a : ℝ) / (b : ℝ) →
          ∀ j : ℕ, j < d →
            ((a : ℝ) / (b : ℝ)) * Q (j + 1) ((a : ℝ) / (b : ℝ)) ≤
              Q j ((a : ℝ) / (b : ℝ)) := by
        intro a b ha hb hq_gt j hj
        have hQ0_ab : 0 < Q 0 ((a : ℝ) / (b : ℝ)) := hQ_gt _ hq_gt
        have hpos_top : 0 < snapperIntersection k d
            (fun _ ↦ (N.npow b).tensorProduct (H.npow a)) := by
          have h1 := hQ_rat a b 0 hb (Nat.zero_le d)
          rw [Nat.sub_zero] at h1
          have heq_f : (fun i : Fin d ↦
              if i.1 < d then (N.npow b).tensorProduct (H.npow a) else H) =
              fun _ ↦ (N.npow b).tensorProduct (H.npow a) := by
            funext i; simp [i.isLt]
          rw [heq_f] at h1
          rw [h1] at hQ0_ab
          have hb_pos : (0 : ℝ) < (b : ℝ) ^ d := by positivity
          exact Int.cast_pos.mp (pos_of_mul_pos_left (div_pos_iff.mp hQ0_ab |>.elim
            (fun h ↦ mul_pos h.1 hb_pos) (fun h ↦ by linarith [h.2])) hb_pos.le)
        have hM_amp : ((N.npow b).tensorProduct (H.npow a)).IsAmple :=
          isAmple_tensor_npow_of_self_pos k hIH_NM hIH_KL hdim_d N H hN hH ha hb hpos_top
        have hM_nef : IsNefOver k ((N.npow b).tensorProduct (H.npow a)) :=
          (hN.npow b).tensorProduct (hH_nef.npow a)
        let Tj : Fin d → InvertibleSheaf X := fun i ↦
          if i.1 < d - j then (N.npow b).tensorProduct (H.npow a) else H
        have h0_lt : (0 : ℕ) < d - j := Nat.sub_pos_of_lt hj
        have hTj0 : Tj 0 = (N.npow b).tensorProduct (H.npow a) := by simp [Tj, h0_lt]
        have hsplit0 : snapperIntersection k d Tj =
            (b : ℤ) * snapperIntersection k d (Function.update Tj 0 N) +
            (a : ℤ) * snapperIntersection k d (Function.update Tj 0 H) := by
          have heq : Tj = Function.update Tj 0 ((N.npow b).tensorProduct (H.npow a)) := by
            rw [← hTj0, Function.update_eq_self]
          conv_lhs => rw [heq]
          rw [snapperIntersection_update_tensorProduct k hd_krull,
            snapperIntersection_update_npow k hd_krull,
            snapperIntersection_update_npow k hd_krull]
        have htermN : 0 ≤ snapperIntersection k d (Function.update Tj 0 N) := by
          have hd_ge2 : 2 ≤ d := by omega
          let i1 : Fin d := ⟨1, hd_ge2⟩
          let σ := Equiv.swap (0 : Fin d) i1
          rw [← snapperIntersection_perm k σ (Function.update Tj 0 N)]
          refine ample_head_nonneg k (hIH_KL d₀ le_rfl) hdim_d _ ?_ fun idx ↦ ?_
          · have hi1_ne : i1 ≠ 0 := by simp [Fin.ext_iff, i1]
            change Function.update Tj 0 N i1 |>.IsAmple
            rw [Function.update_of_ne hi1_ne]
            by_cases h1 : (1 : ℕ) < d - j
            · simp only [Tj, i1, h1, ↓reduceIte]; exact hM_amp
            · simp only [Tj, i1, h1, ↓reduceIte]; exact hH
          · change Function.update Tj 0 N (σ idx) |> IsNefOver k
            by_cases hidx : σ idx = 0
            · rw [hidx, Function.update_self]; exact hN
            · rw [Function.update_of_ne hidx]
              by_cases hc : (σ idx).1 < d - j
              · simp only [Tj, hc, ↓reduceIte]; exact hM_nef
              · simp only [Tj, hc, ↓reduceIte]; exact hH_nef
        have hpermH : snapperIntersection k d (Function.update Tj 0 H) =
            snapperIntersection k d (fun i : Fin d ↦
              if i.1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H) := by
          let kpt : Fin d := ⟨d - j - 1, by omega⟩
          let σ := Equiv.swap (0 : Fin d) kpt
          rw [← snapperIntersection_perm k σ (Function.update Tj 0 H)]
          congr 1
          funext i
          by_cases hi0 : i = 0
          · subst hi0
            rw [Function.comp_apply, Equiv.swap_apply_left]
            change Function.update Tj 0 H kpt =
              if (0 : Fin d).1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H
            rw [Fin.val_zero]
            by_cases hk0 : kpt = 0
            · rw [hk0, Function.update_self]
              have hd1 : d - j = 1 := by
                have := congrArg Fin.val hk0
                dsimp only [kpt, Fin.val_zero] at this
                omega
              have hnot : ¬ (0 < d - (j + 1)) := by omega
              simp [hnot]
            · rw [Function.update_of_ne hk0]
              have h1 : kpt.1 < d - j := by dsimp only [kpt]; omega
              have hne0 : d - j - 1 ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
              have h2 : 0 < d - (j + 1) := by omega
              simp [Tj, h1, h2]
          · by_cases hik : i = kpt
            · subst hik
              rw [Function.comp_apply, Equiv.swap_apply_right, Function.update_self]
              have hnot : ¬ (kpt.1 < d - (j + 1)) := by dsimp only [kpt]; omega
              simp [hnot]
            · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hi0 hik
              rw [Function.comp_apply, hσi, Function.update_of_ne hi0]
              dsimp only [Tj]
              have hk_val : i.1 ≠ d - j - 1 := fun heq ↦ hik (Fin.ext heq)
              have hiff : i.1 < d - j ↔ i.1 < d - (j + 1) := by omega
              simp [hiff]
        have hineq_int : (a : ℤ) * snapperIntersection k d (fun i : Fin d ↦
              if i.1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H) ≤
            snapperIntersection k d Tj := by
          rw [hsplit0, hpermH]
          have : 0 ≤ (b : ℤ) * snapperIntersection k d (Function.update Tj 0 N) :=
            mul_nonneg (Int.natCast_nonneg b) htermN
          linarith
        have hineq_real : (a : ℝ) * (snapperIntersection k d (fun i : Fin d ↦
              if i.1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H) : ℝ) ≤
            (snapperIntersection k d Tj : ℝ) := by exact_mod_cast hineq_int
        have hdiv_real : ((a : ℝ) * (snapperIntersection k d (fun i : Fin d ↦
              if i.1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H) : ℝ)) /
              (b : ℝ) ^ (d - j) ≤
            (snapperIntersection k d Tj : ℝ) / (b : ℝ) ^ (d - j) :=
          div_le_div_of_nonneg_right hineq_real (by positivity)
        rw [← hQ_rat a b j hb hj.le] at hdiv_real
        rw [hQ_rat a b (j + 1) hb hj]
        have hpow_j : (b : ℝ) ^ (d - j) = (b : ℝ) * (b : ℝ) ^ (d - (j + 1)) := by
          have : d - j = (d - (j + 1)) + 1 := by omega
          rw [this, pow_succ']
        have hleft_eq : ((a : ℝ) / (b : ℝ)) * ((snapperIntersection k d (fun i : Fin d ↦
              if i.1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H) : ℝ) /
              (b : ℝ) ^ (d - (j + 1))) =
            ((a : ℝ) * (snapperIntersection k d (fun i : Fin d ↦
              if i.1 < d - (j + 1) then (N.npow b).tensorProduct (H.npow a) else H) : ℝ)) /
              (b : ℝ) ^ (d - j) := by
          rw [hpow_j]; ring
        exact hleft_eq.le.trans hdiv_real
      have hpow_rat : ∀ (a b : ℕ), 0 < a → 0 < b → t₀ < (a : ℝ) / (b : ℝ) →
          ((a : ℝ) / (b : ℝ)) ^ d * Q d ((a : ℝ) / (b : ℝ)) ≤ Q 0 ((a : ℝ) / (b : ℝ)) := by
        intro a b ha hb hq_gt
        have hdesc : ∀ k_step : ℕ, k_step ≤ d →
            ((a : ℝ) / (b : ℝ)) ^ k_step * Q k_step ((a : ℝ) / (b : ℝ)) ≤
              Q 0 ((a : ℝ) / (b : ℝ)) := by
          intro k_step
          induction k_step with
          | zero => intro _; simp
          | succ k_step ih =>
            intro hk
            have hk_lt : k_step < d := hk
            have hstep := hchain_rat a b ha hb hq_gt k_step hk_lt
            have hnn : 0 ≤ ((a : ℝ) / (b : ℝ)) ^ k_step := by positivity
            calc ((a : ℝ) / (b : ℝ)) ^ (k_step + 1) * Q (k_step + 1) ((a : ℝ) / (b : ℝ))
                = ((a : ℝ) / (b : ℝ)) ^ k_step *
                    (((a : ℝ) / (b : ℝ)) * Q (k_step + 1) ((a : ℝ) / (b : ℝ))) := by ring
              _ ≤ ((a : ℝ) / (b : ℝ)) ^ k_step * Q k_step ((a : ℝ) / (b : ℝ)) :=
                  mul_le_mul_of_nonneg_left hstep hnn
              _ ≤ Q 0 ((a : ℝ) / (b : ℝ)) := ih hk_lt.le
        exact hdesc d le_rfl
      have hseq_rat : ∀ n : ℕ, ∃ q : ℚ, t₀ < (q : ℝ) ∧ (q : ℝ) < t₀ + 1 / ((n : ℝ) + 1) :=
        fun n ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose qn hqn_gt hqn_lt using hseq_rat
      have hqn_lim : Tendsto (fun n : ℕ ↦ (qn n : ℝ)) atTop (𝓝 t₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
          (Eventually.of_forall fun n ↦ (hqn_gt n).le)
          (Eventually.of_forall fun n ↦ (hqn_lt n).le)
        simpa [one_div] using (tendsto_const_nhds (x := t₀)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      have hineq_seq : ∀ n : ℕ,
          (qn n : ℝ) ^ d * (snapperIntersection k d (fun _ ↦ H) : ℝ) ≤ Q 0 (qn n : ℝ) := by
        intro n
        have hq_pos : (0 : ℚ) < qn n := by exact_mod_cast (ht₀_pos.trans (hqn_gt n))
        have ha_pos : 0 < (qn n).num.natAbs := Int.natAbs_pos.mpr
          (Rat.num_ne_zero.mpr hq_pos.ne')
        have hb_pos : 0 < (qn n).den := (qn n).den_pos
        have hnum_eq : ((qn n).num.natAbs : ℤ) = (qn n).num :=
          Int.natAbs_of_nonneg (Rat.num_pos.mpr hq_pos).le
        have hcast_eq : ((qn n).num.natAbs : ℝ) / ((qn n).den : ℝ) = (qn n : ℝ) := by
          rw [← Int.cast_natCast (qn n).num.natAbs, hnum_eq]
          push_cast [Rat.cast_def]
          rfl
        have h1 := hpow_rat (qn n).num.natAbs (qn n).den ha_pos hb_pos (hcast_eq.symm ▸ hqn_gt n)
        rwa [hcast_eq, hQ_d] at h1
      have hlim_L : Tendsto (fun n : ℕ ↦
          (qn n : ℝ) ^ d * (snapperIntersection k d (fun _ ↦ H) : ℝ))
          atTop (𝓝 (t₀ ^ d * (snapperIntersection k d (fun _ ↦ H) : ℝ))) :=
        (hqn_lim.pow d).mul tendsto_const_nhds
      have hlim_R : Tendsto (fun n : ℕ ↦ Q 0 (qn n : ℝ)) atTop (𝓝 (Q 0 t₀)) :=
        (hQ_cont 0).continuousAt.tendsto.comp hqn_lim
      have hfinal := le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hineq_seq)
      have hpos_final : 0 < t₀ ^ d * (snapperIntersection k d (fun _ ↦ H) : ℝ) :=
        mul_pos (pow_pos ht₀_pos d) hH_pos
      linarith
    intro a b ha hb
    have hq_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
    have hQ0_ab := hQ_pos_all _ hq_pos
    have h1 := hQ_rat a b 0 hb (Nat.zero_le d)
    rw [Nat.sub_zero] at h1
    have heq_f : (fun i : Fin d ↦
        if i.1 < d then (N.npow b).tensorProduct (H.npow a) else H) =
        fun _ ↦ (N.npow b).tensorProduct (H.npow a) := by
      funext i; simp [i.isLt]
    rw [heq_f] at h1
    rw [h1] at hQ0_ab
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ d := by positivity
    have hpos_top : 0 < snapperIntersection k d (fun _ ↦ (N.npow b).tensorProduct (H.npow a)) :=
      Int.cast_pos.mp (pos_of_mul_pos_left (div_pos_iff.mp hQ0_ab |>.elim
        (fun h ↦ mul_pos h.1 hb_pos) (fun h ↦ by linarith [h.2])) hb_pos.le)
    exact isAmple_tensor_npow_of_self_pos k hIH_NM hIH_KL hdim_d N H hN hH ha hb hpos_top
  have hm_nonneg : ∀ m : ℕ, 1 ≤ m →
      0 ≤ snapperIntersection k d (fun i ↦ ((Ls i).npow m).tensorProduct H) := by
    intro m hm
    refine ample_head_nonneg k (hIH_KL d₀ le_rfl) hdim_d _ ?_ fun j ↦
      ((hLs j).npow m).tensorProduct hH_nef
    have := hN_pow_amp (Ls 0) (hLs 0) 1 m Nat.one_pos hm
    have hmk : LineBundleClass.mk (((Ls 0).npow m).tensorProduct H) =
        LineBundleClass.mk (((Ls 0).npow m).tensorProduct (H.npow 1)) := by
      rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
        InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, pow_one]
    rw [InvertibleSheaf.isAmple_iff, hmk, ← InvertibleSheaf.isAmple_iff]
    exact this
  have hm_poly : ∀ m : ℕ, 1 ≤ m →
      (0 : ℝ) ≤ (m : ℝ) ^ d * (snapperIntersection k d Ls : ℝ) +
        ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
          (m : ℝ) ^ S.card *
            (snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℝ) := by
    intro m hm
    have h1 := hm_nonneg m hm
    have hexp := snapperIntersection_tensor_npow_sum k hd_krull Ls (fun _ ↦ H) m Finset.univ
    have heq_l : (fun j : Fin d ↦
        if j ∈ (Finset.univ : Finset (Fin d)) then ((Ls j).npow m).tensorProduct H else H) =
        fun j : Fin d ↦ ((Ls j).npow m).tensorProduct H := by funext j; simp
    rw [heq_l] at hexp
    rw [hexp, Finset.powerset_univ] at h1
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin d)))
      (fun S : Finset (Fin d) ↦ (m : ℤ) ^ S.card *
        snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H))
      (Finset.mem_univ (Finset.univ : Finset (Fin d)))
    rw [← hsplit] at h1
    have h1R : (0 : ℝ) ≤ ((m : ℤ) ^ (Finset.univ : Finset (Fin d)).card *
        snapperIntersection k d (fun j ↦
          if j ∈ (Finset.univ : Finset (Fin d)) then Ls j else H) +
        ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
          (m : ℤ) ^ S.card *
            snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℤ) := by
      exact_mod_cast h1
    push_cast at h1R
    simpa using h1R
  have hdiv_tend : Tendsto (fun m : ℕ ↦
      (snapperIntersection k d Ls : ℝ) +
      (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
        (m : ℝ) ^ S.card *
          (snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℝ)) /
        (m : ℝ) ^ d) atTop (𝓝 (snapperIntersection k d Ls : ℝ)) := by
    have hzero : Tendsto (fun m : ℕ ↦
        (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
          (m : ℝ) ^ S.card *
            (snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℝ)) /
          (m : ℝ) ^ d) atTop (𝓝 0) := by
      have hsum : Tendsto (fun m : ℕ ↦
          ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
            (snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℝ) *
              ((m : ℝ) ^ S.card / (m : ℝ) ^ d)) atTop
          (𝓝 (∑ _S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), 0)) :=
        tendsto_sum_finset (Finset.univ.erase (Finset.univ : Finset (Fin d)))
          (fun S (m : ℕ) ↦ (snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℝ) *
            ((m : ℝ) ^ S.card / (m : ℝ) ^ d))
          (fun _ ↦ 0) fun S hS ↦ by
          have hS_ne : S ≠ Finset.univ := Finset.ne_of_mem_erase hS
          have hS_lt : S.card < d :=
            (Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS_ne⟩)).trans_eq
                (Finset.card_fin d)
          have hpow : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ (d - S.card)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
          have hdiv_pow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ S.card / (m : ℝ) ^ d) atTop (𝓝 0) := by
            refine hpow.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with m hm
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
            have hd_eq : d = S.card + (d - S.card) := by omega
            conv_rhs => rhs; rw [hd_eq, pow_add]
            field_simp [hm_pos.ne']
          simpa using tendsto_const_nhds.mul hdiv_pow
      simp only [Finset.sum_const_zero] at hsum
      refine hsum.congr fun m ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ ↦ by ring
    simpa using tendsto_const_nhds.add hzero
  have hnonneg_ev : ∀ᶠ m : ℕ in atTop,
      (0 : ℝ) ≤ (snapperIntersection k d Ls : ℝ) +
        (∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)),
          (m : ℝ) ^ S.card *
            (snapperIntersection k d (fun j ↦ if j ∈ S then Ls j else H) : ℝ)) /
          (m : ℝ) ^ d := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have h1 := div_le_div_of_nonneg_right (hm_poly m hm) hpow_pos.le
    rw [zero_div, add_div, mul_div_cancel_left₀ _ hpow_pos.ne'] at h1
    exact h1
  exact_mod_cast (ge_of_tendsto hdiv_tend hnonneg_ev)

end InductiveStep

section MainTheorems

private lemma kleiman_and_nakai_projective_all_dim (k : Type u) [Field k] :
    ∀ d : ℕ,
      (∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        [IsProper (W ↘ Spec (.of k))], W.varietyDim k = d →
        ∀ (Ms : Fin d → InvertibleSheaf W), (∀ j, IsNefOver k (Ms j)) →
          0 ≤ snapperIntersection k d Ms) ∧
      (∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        [W.IsProjectiveOver k], 1 ≤ W.varietyDim k → W.varietyDim k = d →
        ∀ M : InvertibleSheaf W,
          (∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ W)
            [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
              0 < snapperIntersection k (V.varietyDim k)
                (fun _ ↦ (InvertibleSheaf.pullback ι).obj M)) →
          M.IsAmple) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hKL_le : ∀ e : ℕ, e < d →
        ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
          [IsProper (W ↘ Spec (.of k))], W.varietyDim k = e →
          ∀ (Ms : Fin e → InvertibleSheaf W), (∀ j, IsNefOver k (Ms j)) →
            0 ≤ snapperIntersection k e Ms := fun e he ↦ (ih e he).1
    have hNM_le : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        [W.IsProjectiveOver k], 1 ≤ W.varietyDim k → W.varietyDim k < d →
        ∀ M : InvertibleSheaf W,
          (∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ W)
            [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
              0 < snapperIntersection k (V.varietyDim k)
                (fun _ ↦ (InvertibleSheaf.pullback ι).obj M)) →
          M.IsAmple := fun W _ _ _ _ hlt ↦ (ih (W.varietyDim k) hlt).2 W ‹_› rfl
    have hKL_d : ∀ (W : Scheme.{u}) [W.Over (Spec (.of k))] [IsIntegral W]
        [IsProper (W ↘ Spec (.of k))], W.varietyDim k = d →
        ∀ (Ms : Fin d → InvertibleSheaf W), (∀ j, IsNefOver k (Ms j)) →
          0 ≤ snapperIntersection k d Ms := by
      intro W _ _ _ hW Ms hMs
      rcases d with _ | _ | d₀
      · exact snapperIntersection_nonneg_of_dim_zero k Ms
      · exact snapperIntersection_nonneg_of_dim_one k hW Ms hMs
      · obtain ⟨Y, _, _, hYproj, g, _, hgOver, U₀, hU₀_ne, _⟩ :=
          exists_projective_birational_of_isProper_isIntegral k (X := W)
        have _ : IsProper (Y ↘ Spec (.of k)) := inferInstance
        obtain ⟨hY_dim, hpull⟩ :=
          snapperIntersection_pullback_eq_of_isIso_restrict k g U₀ hU₀_ne hW Ms
        rw [← hpull]
        refine kleiman_step_projective k (Nat.succ_pos d₀)
          (fun W' _ _ _ h1 h2 ↦ hNM_le W' h1 (Nat.lt_succ_of_le h2))
          (fun e he ↦ hKL_le e (Nat.lt_succ_of_le he)) hY_dim
          (fun j ↦ (InvertibleSheaf.pullback g).obj (Ms j))
          (fun j ↦ (hMs j).pullback g)
    refine ⟨hKL_d, fun W _ _ _ hW_pos hW_eq M hpos ↦ ?_⟩
    rcases d with _ | d₀
    · omega
    · exact nakai_moishezon_step k
        (fun W' _ _ _ h1 h2 ↦ hNM_le W' h1 (Nat.lt_succ_of_le h2)) hW_eq M hpos

/-- **Kleiman's Theorem on proper integral `k`-varieties**: every tuple of `d = dim X` nef
invertible sheaves has nonnegative `snapperIntersection`. -/
theorem snapperIntersection_nonneg_of_isNefOver (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (Ls : Fin (X.varietyDim k) → InvertibleSheaf X) (hLs : ∀ j, IsNefOver k (Ls j)) :
    0 ≤ snapperIntersection k (X.varietyDim k) Ls :=
  (kleiman_and_nakai_projective_all_dim k (X.varietyDim k)).1 X rfl Ls hLs

/-- **Kleiman's Dévissage Theorem on arbitrary proper `k`-schemes**: for any coherent sheaf `F`
supported on a closed subset `Z` of Krull dimension `≤ n`, and any nef tuple `Ls : Fin n → Pic(X)`,
`0 ≤ snapperSheaf k m n F Ls`. -/
theorem snapperSheaf_nonneg_of_isNefOver (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (m : ℕ) (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞)) {n : ℕ}
    (Z : Closeds X) (hZ : topologicalKrullDim (Z : Set X) ≤ (n : WithBot ℕ∞))
    (F : X.Modules) [F.IsCoherent] (hF : IsSupportedOn F Z)
    (Ls : Fin n → InvertibleSheaf X) (hLs : ∀ j, IsNefOver k (Ls j)) :
    0 ≤ snapperSheaf k m n F Ls :=
  snapperSheaf_nonneg_of_isSupportedOn k
    (fun Y _ _ _ hY Ms hMs ↦
      (kleiman_and_nakai_projective_all_dim k n).1 Y hY Ms hMs)
    m hm Z hZ F hF Ls hLs

/-- **Nakai–Moishezon Ampleness Criterion** for projective integral `k`-varieties. -/
theorem isAmple_of_pos_on_subvarieties (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X)
    (hpos : ∀ (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsIntegral V] (ι : V ⟶ X)
      [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))], 1 ≤ V.varietyDim k →
        0 < snapperIntersection k (V.varietyDim k)
          (fun _ ↦ (InvertibleSheaf.pullback ι).obj L)) :
    L.IsAmple := by
  rcases Nat.eq_zero_or_pos (X.varietyDim k) with h0 | hpos_X
  · exact isAmple_of_integral_dim_zero k h0 L
  · exact (kleiman_and_nakai_projective_all_dim k (X.varietyDim k)).2 X hpos_X rfl L hpos

/-- **Nef + Ample is Ample**: if `N` is nef and `H` is ample on an integral proper `k`-variety `X`,
then `N ⊗ H` is ample. -/
theorem isAmple_add_of_isNefOver_of_isAmple (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    {N H : InvertibleSheaf X} (hN : IsNefOver k N) (hH : H.IsAmple) :
    (N.tensorProduct H).IsAmple := by
  have _ : X.IsProjectiveOver k := (InvertibleSheaf.isAmple_iff.mp hH).isProjectiveOver
  refine isAmple_of_pos_on_subvarieties k (N.tensorProduct H) fun V _ _ ι _ _ hV_pos ↦ ?_
  have _ : IsProper (V ↘ Spec (.of k)) := by
    rw [← HomIsOver.comp_over (f := ι) (S := Spec (.of k))]
    infer_instance
  let e := V.varietyDim k
  let NV := (InvertibleSheaf.pullback ι).obj N
  let HV := (InvertibleSheaf.pullback ι).obj H
  have hNV_nef : IsNefOver k NV := hN.pullback ι
  have hHV_amp : HV.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, ← LineBundleClass.pullback_mk]
    exact (InvertibleSheaf.isAmple_iff.mp hH).pullback_of_isFinite ι
  have hHV_nef : IsNefOver k HV := isNefOver_of_isAmple k hHV_amp
  have heq :
      snapperIntersection k e (fun _ ↦ (InvertibleSheaf.pullback ι).obj (N.tensorProduct H)) =
      snapperIntersection k e (fun i : Fin e ↦
        if i ∈ (Finset.univ : Finset (Fin e)) then (HV.npow 1).tensorProduct NV else NV) := by
    simp only [snapperIntersection_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finset.mem_univ, ↓reduceIte]
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj (N.tensorProduct H)) =
        LineBundleClass.mk ((HV.npow 1).tensorProduct NV) := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
        LineBundleClass.mk_tensorProduct, map_mul, mul_comm,
        LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
        LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
        ← pow_one (LineBundleClass.mk HV), ← InvertibleSheaf.mk_npow,
        ← LineBundleClass.mk_tensorProduct]
    rw [h1]
  have hV_krull : topologicalKrullDim V ≤ (e : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
  rw [heq, snapperIntersection_tensor_npow_sum k hV_krull (fun _ ↦ HV) (fun _ ↦ NV) 1 Finset.univ]
  refine Finset.sum_pos' (fun S _ ↦ ?_) ⟨Finset.univ, Finset.mem_powerset.mpr le_rfl, ?_⟩
  · simp only [Nat.cast_one, one_pow, one_mul]
    refine snapperIntersection_nonneg_of_isNefOver k _ fun j ↦ ?_
    by_cases hj : j ∈ S
    · simp [hj, hHV_nef]
    · simp [hj, hNV_nef]
  · simp only [Nat.cast_one, one_pow, one_mul, Finset.mem_univ, ↓reduceIte]
    exact snapperIntersection_pos_of_isAmple k hHV_amp

end MainTheorems

end AlgebraicGeometry
