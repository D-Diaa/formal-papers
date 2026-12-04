module

public import PaperLib.LinearAlgebra.Projectivization.CossidentePavese.Basic

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Unconditional Cossidente–Pavese Partial Ovoids on $Q^-(5, q)$

This module instantiates the Cossidente–Pavese partial ovoid construction on the canonical
elliptic quadric `ellipticSixForm α β` over every finite field of cardinality at least `3`
(all odd prime powers $q \ge 3$ and all even prime powers $q \ge 4$), yielding a partial ovoid of
cardinality $(q + 1)^2$.

## Main declarations

- `Projectivization.exists_partialOvoid_ellipticSixForm_zero_of_not_isSquare`,
  `Projectivization.sq_add_one_le_maxPartialOvoidCard_ellipticSixForm_zero`,
  `Projectivization.exists_partialOvoid_ellipticSixForm_charTwo`,
  `Projectivization.exists_partialOvoid_ellipticSixForm_of_three_le_card`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix
open Polynomial

namespace Projectivization

section EllipticSixInstantiation

private lemma rep_mem_of_mem_proj {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} {p : ℙ F V} (hp : p ∈ W.projectivization) : p.rep ∈ W :=
  (Submodule.mk_mem_projectivization_iff W p.rep_ne_zero).mp (by rwa [p.mk_rep])

private def coordPlane (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  { carrier := {v | v 0 = 0 ∧ v 3 = 0 ∧ v 5 = 0}
    add_mem' := fun {u v} hu hv ↦ by simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
    zero_mem' := by simp
    smul_mem' := fun c {v} hv ↦ by simp [hv.1, hv.2.1, hv.2.2] }

private def coordSolid (F : Type*) [Field F] (c : F) : Submodule F (Fin 6 → F) :=
  { carrier := {v | v 0 = 0 ∧ v 5 = c * v 3}
    add_mem' := fun {u v} hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]; ring⟩
    zero_mem' := by simp
    smul_mem' := fun a {v} hv ↦ ⟨by simp [hv.1], by simp [hv.2]; ring⟩ }

private lemma coordSolid_data {F : Type*} [Field F] [Finite F] {α β : F} (c : F)
    (han : (anisoBinaryForm α β).Anisotropic) :
    Module.finrank F (coordSolid F c) = 4 ∧
    IsPartialOvoid (ellipticSixForm α β)
      (((coordSolid F c).projectivization : Set _) ∩ projectiveQuadric (ellipticSixForm α β)) ∧
    (((coordSolid F c).projectivization : Set _) ∩ projectiveQuadric (ellipticSixForm α β)).ncard =
      Nat.card F ^ 2 + 1 := by
  let e : coordSolid F c ≃ₗ[F] (Fin 4 → F) :=
    { toFun := fun v ↦ ![v.1 1, v.1 2, v.1 3, v.1 4]
      invFun := fun w ↦ ⟨![0, w 0, w 1, w 2, w 3, c * w 2], ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun v ↦ Subtype.ext <| by ext i; fin_cases i <;> simp [v.2.1, v.2.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
  have hsim : QuadraticMap.IsSimilitudeWith ((ellipticSixForm α β).restrict (coordSolid F c))
      (ellipticFourForm α β) ((-1 : Fˣ) : F) e.toLinearMap := fun v ↦ by
    change ellipticFourForm α β ![v.1 1, v.1 2, v.1 3, v.1 4] = -1 * ellipticSixForm α β v.1
    rw [ellipticFourForm_apply, ellipticSixForm_apply, v.2.1]; simp
  exact ⟨by rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun],
    isPartialOvoid_projectivization_inter_of_isSimilitudeWith e hsim
      (isPartialOvoid_projectiveQuadric_ellipticFourForm han),
    by rw [ncard_projectivization_inter_of_isSimilitudeWith e hsim,
        ncard_projectiveQuadric_ellipticFourForm han]⟩

private lemma ncard_conic_coordPlane {F : Type*} [Field F] [Finite F] {α β : F} (hα : α ≠ 0) :
    (((coordPlane F).projectivization : Set (ℙ F (Fin 6 → F))) ∩
      projectiveQuadric (ellipticSixForm α β)).ncard = Nat.card F + 1 := by
  classical
  let p₀ : ℙ F (Fin 6 → F) := mk F ![0, 0, 0, 0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 4))
  let f : F → ℙ F (Fin 6 → F) := fun t ↦
    mk F ![0, 1, t, 0, -(α * t ^ 2), 0] (fun h ↦ one_ne_zero (congrFun h 1))
  have hf_inj : Function.Injective f := fun a b h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hc1 : (c : F) = 1 := by simpa [Units.smul_def] using congrFun hc 1
    simpa [Units.smul_def, hc1] using (congrFun hc 2).symm
  have hp₀_not : p₀ ∉ Set.range f := fun ⟨t, h⟩ ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have h1 := congrFun hc 1; simp at h1
  have heq : ((coordPlane F).projectivization : Set (ℙ F (Fin 6 → F))) ∩
      projectiveQuadric (ellipticSixForm α β) = insert p₀ (Set.range f) := by
    ext x; constructor
    · rintro ⟨hxπ, hxQ⟩
      have hmem : x.rep ∈ coordPlane F := rep_mem_of_mem_proj hxπ
      have h0 : x.rep 0 = 0 := hmem.1; have h3 : x.rep 3 = 0 := hmem.2.1
      have h5 : x.rep 5 = 0 := hmem.2.2
      have hQ0 : x.rep 1 * x.rep 4 + α * x.rep 2 ^ 2 = 0 := by
        have hq := mem_projectiveQuadric_iff_rep.mp hxQ
        rw [ellipticSixForm_apply, h0, h3, h5] at hq; linear_combination hq
      by_cases h1 : x.rep 1 = 0
      · have h2 : x.rep 2 = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa [h1] using hQ0)).resolve_left hα)
        have h4 : x.rep 4 ≠ 0 := fun h4 ↦
          x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])
        exact Or.inl <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 (x.rep 4) h4,
            by ext i; fin_cases i <;> simp [Units.smul_def, h0, h1, h2, h3, h5]⟩
      · refine Or.inr ⟨x.rep 2 / x.rep 1, ?_⟩
        rw [← x.mk_rep, mk_eq_mk_iff]
        refine ⟨Units.mk0 (x.rep 1)⁻¹ (inv_ne_zero h1), ?_⟩
        have h4 : (x.rep 1)⁻¹ * x.rep 4 = -(α * (x.rep 2 / x.rep 1) ^ 2) := by
          field_simp [h1]; linear_combination hQ0
        ext i; fin_cases i
        · simp [h0]
        · simp [Units.smul_def, inv_mul_cancel₀ h1]
        · simp [Units.smul_def, div_eq_mul_inv]; ring
        · simp [h3]
        · simpa [Units.smul_def] using h4
        · simp [h5]
    · rintro (rfl | ⟨t, rfl⟩)
      · exact ⟨(Submodule.mk_mem_projectivization_iff _ _).mpr ⟨rfl, rfl, rfl⟩,
          (mk_mem_projectiveQuadric_iff _).mpr (by rw [ellipticSixForm_apply]; simp)⟩
      · exact ⟨(Submodule.mk_mem_projectivization_iff _ _).mpr ⟨rfl, rfl, rfl⟩,
          (mk_mem_projectiveQuadric_iff _).mpr (by rw [ellipticSixForm_apply]; simp)⟩
  rw [heq, Set.ncard_insert_of_notMem hp₀_not (Set.toFinite _),
    Set.ncard_range_of_injective hf_inj]

private lemma pInfty_mem_cossidentePavese_of_coordPlane {F : Type*} [Field F] {α β : F}
    {S S' : Submodule F (Fin 6 → F)} {P P₁ P₂ : ℙ F (Fin 6 → F)}
    (hπ : LinearMap.BilinForm.orthogonal (ellipticSixForm α β).polarBilin P.submodule ⊓ S =
      coordPlane F) (h1 : pInfty F ≠ P₁) (h2 : pInfty F ≠ P₂) :
    pInfty F ∈ cossidentePaveseSet (ellipticSixForm α β) S S' P P₁ P₂ := by
  rw [cossidentePaveseSet_def]
  refine Or.inl (Or.inr ⟨⟨?_, pInfty_mem_projectiveQuadric α β⟩, fun h ↦
    h.elim h1 (fun h' ↦ h2 (Set.mem_singleton_iff.mp h'))⟩)
  change pInfty F ∈ (LinearMap.BilinForm.orthogonal (ellipticSixForm α β).polarBilin
    (LinearMap.BilinForm.orthogonal (ellipticSixForm α β).polarBilin P.submodule ⊓
      S)).projectivization
  rw [pInfty_def, Submodule.mk_mem_projectivization_iff, LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw; rw [hπ] at hw
  rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm, hw.2.2]; simp

private lemma pInfty_ne_mk_of_coord {F : Type*} [Field F] {v : Fin 6 → F} (hv : v ≠ 0)
    (i : Fin 6) (hi : i ≠ 0) (hvi : v i ≠ 0) : pInfty F ≠ mk F v hv := fun h ↦ by
  rw [pInfty_def, mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  have hci := congrFun hc i
  have h0 : (![1, 0, 0, 0, 0, 0] : Fin 6 → F) i = 0 := by fin_cases i <;> simp_all
  rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, h0] at hci
  exact hvi ((mul_eq_zero.mp hci).resolve_left c.ne_zero)

private lemma exists_partialOvoid_ellipticSixForm_cardThree {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {δ : F} (hδ : ¬ IsSquare δ) (hcard : Nat.card F = 3) :
    ∃ O : Set (ℙ F (Fin 6 → F)),
      IsPartialOvoid (ellipticSixForm δ 0) O ∧ pInfty F ∈ O ∧ O.ncard = (Nat.card F + 1) ^ 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
  have h1m1 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have h0m1 : (0 : F) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  have huniv : ({0, 1, -1} : Set F) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [Set.ncard_univ, hcard,
        Set.ncard_insert_of_notMem (by simp [zero_ne_one, h0m1]) (Set.toFinite _),
        Set.ncard_pair h1m1])
  have hF : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := fun x ↦ by
    have : x ∈ ({0, 1, -1} : Set F) := huniv.symm ▸ Set.mem_univ x; simpa using this
  have h3 : (3 : F) = 0 := by
    rcases hF ((1 : F) + 1) with h | h | h
    · exact absurd (by linear_combination h : (2 : F) = 0) h2
    · exact absurd (by linear_combination h : (1 : F) = 0) one_ne_zero
    · linear_combination h
  have hδ_eq : δ = -1 := by
    rcases hF δ with rfl | rfl | rfl
    · exact absurd ⟨0, by ring⟩ hδ
    · exact absurd ⟨1, by ring⟩ hδ
    · rfl
  subst hδ_eq
  have hnz_sq : ∀ x : F, x ≠ 0 → x ^ 2 = 1 := fun x hx ↦ by
    rcases hF x with rfl | rfl | rfl <;> simp_all
  have hsq_add_one : ∀ x : F, x ^ 2 + 1 ≠ 0 := fun x hx ↦ by
    rcases hF x with rfl | rfl | rfl
    · exact one_ne_zero (by linear_combination hx)
    · exact h2 (by linear_combination hx)
    · exact h2 (by linear_combination hx)
  let fA : F × F → Fin 4 → F := fun p ↦ ![0, p.1, p.2, p.1 * p.2]
  let fB : {r : F // r ≠ 0} × F → Fin 4 → F := fun p ↦
    ![p.1.1, p.2, -p.1.1 * p.2, if p.2 = 0 then -p.1.1 else 0]
  have hfA_inj : Function.Injective fA := fun a b h ↦
    Prod.ext (by simpa [fA] using congrFun h 1) (by simpa [fA] using congrFun h 2)
  have hfB_inj : Function.Injective fB := fun a b h ↦
    Prod.ext (Subtype.ext (by simpa [fB] using congrFun h 0)) (by simpa [fB] using congrFun h 1)
  have hdisjAB : Disjoint (Set.range fA) (Set.range fB) :=
    Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨b, hb⟩ ↦
      b.1.2 (by simpa [fA, fB] using (congrFun (ha.trans hb.symm) 0).symm)
  let S₃ : Set (Fin 4 → F) := Set.range fA ∪ Set.range fB
  have hAB : ∀ (z₁ t₁ r₂ z₂ : F) (hr₂ : r₂ ≠ 0),
      ellipticFourForm (-1) 0 (fA (z₁, t₁) - fB (⟨r₂, hr₂⟩, z₂)) ≠ 0 := by
    intro z₁ t₁ r₂ z₂ hr₂ hQ
    rw [ellipticFourForm_apply] at hQ
    simp only [fA, fB, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero, neg_mul, one_mul, sub_neg_eq_add, zero_sub] at hQ
    have hr2sq : r₂ ^ 2 = 1 := hnz_sq r₂ hr₂
    by_cases hz₂ : z₂ = 0
    · subst hz₂; simp only [mul_zero, add_zero, sub_zero, ↓reduceIte, sub_neg_eq_add] at hQ
      have h1 : t₁ ^ 2 + z₁ ^ 2 + r₂ * z₁ * t₁ + 1 = 0 := by linear_combination hQ - hr2sq
      by_cases hz₁ : z₁ = 0
      · subst hz₁; exact hsq_add_one t₁ (by linear_combination h1)
      · by_cases ht₁ : t₁ = 0
        · subst ht₁; exact hsq_add_one z₁ (by linear_combination h1)
        · exact mul_ne_zero (mul_ne_zero hr₂ hz₁) ht₁ (by
            linear_combination h1 - hnz_sq t₁ ht₁ - hnz_sq z₁ hz₁ - h3)
    · simp only [hz₂, ↓reduceIte, sub_zero] at hQ
      set ζ := z₁ / z₂
      set τ := t₁ / (r₂ * z₂)
      have hz₁e : z₁ = z₂ * ζ := (mul_div_cancel₀ z₁ hz₂).symm
      have ht₁e : t₁ = r₂ * z₂ * τ := (mul_div_cancel₀ t₁ (mul_ne_zero hr₂ hz₂)).symm
      have hz2sq : z₂ ^ 2 = 1 := hnz_sq z₂ hz₂
      rw [hz₁e, ht₁e] at hQ
      have hQ' : (τ + 1) ^ 2 + (ζ - 1) ^ 2 + ζ * τ = 0 := by
        linear_combination hQ - ((τ + 1) ^ 2 + ζ * τ) * z₂ ^ 2 * hr2sq -
          ((τ + 1) ^ 2 + ζ * τ + (ζ - 1) ^ 2) * hz2sq
      have hpoly : τ ^ 2 + ζ ^ 2 + ζ * τ - τ + ζ - 1 = 0 := by
        linear_combination hQ' - (τ - ζ + 1) * h3
      rcases hF ζ with hζ | hζ | hζ <;> rw [hζ] at hpoly
      · rcases hF τ with hτ | hτ | hτ <;> rw [hτ] at hpoly
        · exact one_ne_zero (by linear_combination -hpoly)
        · exact one_ne_zero (by linear_combination -hpoly)
        · exact one_ne_zero (by linear_combination hpoly)
      · exact hsq_add_one τ (by linear_combination hpoly)
      · rcases hF τ with hτ | hτ | hτ <;> rw [hτ] at hpoly
        · exact one_ne_zero (by linear_combination -hpoly)
        · exact one_ne_zero (by linear_combination hpoly + h3)
        · exact one_ne_zero (by linear_combination -hpoly + h3)
  have hdiff : ∀ x ∈ S₃, ∀ y ∈ S₃, x ≠ y → ellipticFourForm (-1) 0 (x - y) ≠ 0 := by
    rintro x (⟨⟨z₁, t₁⟩, rfl⟩ | ⟨⟨⟨r₁, hr₁⟩, z₁⟩, rfl⟩)
      y (⟨⟨z₂, t₂⟩, rfl⟩ | ⟨⟨⟨r₂, hr₂⟩, z₂⟩, rfl⟩) hne hQ
    · rw [ellipticFourForm_apply] at hQ
      simp only [fA, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_self, zero_mul, sub_zero, neg_mul, one_mul, sub_neg_eq_add] at hQ
      have h0 : (t₁ - t₂) ^ 2 + (z₁ - z₂) ^ 2 = 0 := by linear_combination hQ
      by_cases hz : z₁ - z₂ = 0
      · have ht : t₁ - t₂ = 0 := sq_eq_zero_iff.mp (by linear_combination h0 - (z₁ - z₂) * hz)
        exact hne (congrArg fA (Prod.ext (sub_eq_zero.mp hz) (sub_eq_zero.mp ht)))
      · exact hsq_add_one ((t₁ - t₂) / (z₁ - z₂)) (by field_simp [hz]; linear_combination h0)
    · exact hAB z₁ t₁ r₂ z₂ hr₂ hQ
    · exact hAB z₂ t₂ r₁ z₁ hr₁ (by rw [← neg_sub, QuadraticMap.map_neg]; exact hQ)
    · rw [ellipticFourForm_apply] at hQ
      simp only [fB, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, sub_zero, neg_mul, one_mul, sub_neg_eq_add] at hQ
      by_cases hrr : r₁ = r₂
      · subst hrr
        have hz : z₁ = z₂ := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
          (mul_eq_zero.mp (show (2 : F) * (z₁ - z₂) ^ 2 = 0 by
            linear_combination hQ - (z₁ - z₂) ^ 2 * hnz_sq r₁ hr₁)).resolve_left h2
        exact hne (by subst hz; rfl)
      · have hr2 : r₂ = -r₁ := by
          rcases hF r₁ with rfl | rfl | rfl
          · exact absurd rfl hr₁
          · rcases hF r₂ with rfl | rfl | rfl
            · exact absurd rfl hr₂
            · exact absurd rfl hrr
            · rfl
          · rcases hF r₂ with rfl | rfl | rfl
            · exact absurd rfl hr₂
            · simp
            · exact absurd rfl hrr
        subst hr2
        have hr1sq : r₁ ^ 2 = 1 := hnz_sq r₁ hr₁
        by_cases hz₁ : z₁ = 0 <;> by_cases hz₂ : z₂ = 0
        · simp only [hz₁, hz₂, ↓reduceIte, mul_zero, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero, sub_neg_eq_add] at hQ
          exact (one_ne_zero (α := F)) (by linear_combination hQ - 4 * hr1sq - h3)
        · simp only [hz₁, hz₂, ↓reduceIte, mul_zero, neg_zero, zero_sub, sub_zero,
            sub_neg_eq_add] at hQ
          exact (one_ne_zero (α := F)) (by
            linear_combination hQ - (z₂ ^ 2 + 2) * hr1sq - 2 * hnz_sq z₂ hz₂ - h3)
        · simp only [hz₁, hz₂, ↓reduceIte, mul_zero, sub_zero, sub_neg_eq_add] at hQ
          exact (one_ne_zero (α := F)) (by
            linear_combination hQ - (z₁ ^ 2 + 2) * hr1sq - 2 * hnz_sq z₁ hz₁ - h3)
        · simp only [hz₁, hz₂, ↓reduceIte, sub_self, mul_zero, sub_zero, sub_neg_eq_add] at hQ
          exact (one_ne_zero (α := F)) (by
            linear_combination hQ - (z₁ + z₂) ^ 2 * hr1sq -
              2 * hnz_sq z₁ hz₁ - 2 * hnz_sq z₂ hz₂ - h3)
  let O : Set (ℙ F (Fin 6 → F)) := insert (pInfty F) (affineQuadricPoint (-1) 0 '' S₃)
  refine ⟨O, ?_, Set.mem_insert _ _, ?_⟩
  · refine ⟨Set.insert_subset (pInfty_mem_projectiveQuadric (K := F) (-1) 0)
      (by rintro _ ⟨x, _, rfl⟩; exact affineQuadricPoint_mem_projectiveQuadric (-1) 0 x), ?_⟩
    rintro a (rfl | ⟨x, hx, rfl⟩) b (rfl | ⟨y, hy, rfl⟩) hne
    · exact absurd rfl hne
    · exact not_arePolarOrthogonal_pInfty_affineQuadricPoint (-1) 0 y
    · exact fun h ↦
        not_arePolarOrthogonal_pInfty_affineQuadricPoint (-1) 0 x (arePolarOrthogonal_symm h)
    · rw [arePolarOrthogonal_affineQuadricPoint_iff]
      exact hdiff x hx y hy (fun h ↦ hne (congrArg _ h))
  · have hp_not : pInfty F ∉ affineQuadricPoint (-1) 0 '' S₃ := fun ⟨x, _, hx⟩ ↦
      not_arePolarOrthogonal_pInfty_affineQuadricPoint (-1) 0 x (by
        rw [hx]
        exact arePolarOrthogonal_self_of_mem_projectiveQuadric
          (pInfty_mem_projectiveQuadric (K := F) (-1) 0))
    have hnz : Nat.card {r : F // r ≠ 0} = 2 := by
      have hset : {r : F | r ≠ 0} = ({1, -1} : Set F) := by
        ext r; rcases hF r with rfl | rfl | rfl <;> simp [zero_ne_one.symm, h0m1.symm]
      change Nat.card ({r : F | r ≠ 0} : Set F) = 2
      rw [Nat.card_coe_set_eq, hset, Set.ncard_pair h1m1]
    rw [Set.ncard_insert_of_notMem hp_not (Set.toFinite _),
      Set.ncard_image_of_injective _ (affineQuadricPoint_injective (-1) 0),
      Set.ncard_union_eq hdisjAB (Set.toFinite _) (Set.toFinite _),
      Set.ncard_range_of_injective hfA_inj, Set.ncard_range_of_injective hfB_inj,
      Nat.card_prod, Nat.card_prod, hcard, hnz]
    norm_num

private lemma exists_partialOvoid_ellipticSixForm_oddGtThree {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {δ : F} (hδ : ¬ IsSquare δ) (hcard : 3 < Nat.card F) :
    ∃ O : Set (ℙ F (Fin 6 → F)),
      IsPartialOvoid (ellipticSixForm δ 0) O ∧ pInfty F ∈ O ∧ O.ncard = (Nat.card F + 1) ^ 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
  have hδ0 : δ ≠ 0 := fun h ↦ hδ (h ▸ ⟨0, by ring⟩)
  have han : (anisoBinaryForm δ 0).Anisotropic :=
    anisotropic_anisoBinaryForm_of_irreducible (irreducible_X_sq_sub_C_of_not_isSquare hδ)
  have h4δ : 4 * δ + (0 : F) ^ 2 ≠ 0 := by
    rw [sq, mul_zero, add_zero]
    exact mul_ne_zero (by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2) hδ0
  obtain ⟨η, hη_not⟩ : ∃ η : F, η ∉ ({0, 1, -1} : Set F) := by
    have hle : ({0, 1, -1} : Set F).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
    by_contra hall; push Not at hall
    have : ({0, 1, -1} : Set F).ncard = Nat.card F := by
      rw [Set.eq_univ_iff_forall.mpr hall, Set.ncard_univ]
    omega
  have hη0 : η ≠ 0 := fun h ↦ hη_not (by simp [h])
  set lam : F := 1 - η ^ 2
  have hlam0 : lam ≠ 0 := fun h ↦ by
    rcases mul_eq_zero.mp (show (η - 1) * (η + 1) = 0 by linear_combination -h) with h1 | h2'
    · exact hη_not (by simp [sub_eq_zero.mp h1])
    · exact hη_not (by simp [eq_neg_of_add_eq_zero_left h2'])
  let Q := ellipticSixForm δ 0
  let S := coordSolid F (-2 : F)
  let S' : Submodule F (Fin 6 → F) :=
    { carrier := {v | v 3 = -v 0 ∧ v 5 = (1 + lam) * v 0 + v 1 + v 4}
      add_mem' := fun {u v} hu hv ↦ ⟨by simp [hu.1, hv.1]; ring, by simp [hu.2, hv.2]; ring⟩
      zero_mem' := by simp
      smul_mem' := fun c {v} hv ↦ ⟨by simp [hv.1], by simp [hv.2]; ring⟩ }
  let P : ℙ F (Fin 6 → F) := mk F ![0, 0, 0, 1, 0, -2] (fun h ↦ one_ne_zero (congrFun h 3))
  let P₁ : ℙ F (Fin 6 → F) := mk F ![1, 0, 0, -1, 0, 1] (fun h ↦ one_ne_zero (congrFun h 0))
  let P₂ : ℙ F (Fin 6 → F) := mk F ![0, 0, 0, 0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 5))
  obtain ⟨hS_dim, hS_ovoid, hS_card⟩ := coordSolid_data (-2 : F) han
  let eS' : S' ≃ₗ[F] (Fin 4 → F) :=
    { toFun := fun v ↦ ![v.1 1 + v.1 0, v.1 2, η * v.1 0, v.1 4 + v.1 0]
      invFun := fun w ↦ ⟨![η⁻¹ * w 2, w 0 - η⁻¹ * w 2, w 1, -(η⁻¹ * w 2), w 3 - η⁻¹ * w 2,
          (1 + lam) * (η⁻¹ * w 2) + (w 0 - η⁻¹ * w 2) + (w 3 - η⁻¹ * w 2)], ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hη0, v.2.1, v.2.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hη0] }
  have heS'_sim : QuadraticMap.IsSimilitudeWith (Q.restrict S') (ellipticFourForm δ 0)
      ((-1 : Fˣ) : F) eS'.toLinearMap := fun v ↦ by
    change ellipticFourForm δ 0 ![v.1 1 + v.1 0, v.1 2, η * v.1 0, v.1 4 + v.1 0] =
      -1 * ellipticSixForm δ 0 v.1
    rw [ellipticFourForm_apply, ellipticSixForm_apply, v.2.1, v.2.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lam]; ring
  have hH_mem : ∀ v : Fin 6 → F,
      v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ↔ v 3 = -v 0 := fun v ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; constructor
    · intro hv
      have h0 := hv ![0, 0, 0, 1, 0, -2]
        (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _)
      rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
        zero_add, mul_zero, one_mul] at h0
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp (show -2 * (v 0 + v 3) = 0 by
        linear_combination h0)).resolve_left (neg_ne_zero.mpr h2))
    · intro hv u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by rwa [submodule_mk] at hu)
      rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm, hv]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
  have hℓ_mem : ∀ u : Fin 6 → F,
      u ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S ↔
        u 1 = 0 ∧ u 2 = 0 ∧ u 3 = -u 0 ∧ u 4 = 0 := fun u ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; constructor
    · intro hu
      have h4 : u 4 = 0 := by
        have h := hu ![0, 1, 0, 0, 0, 0] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h; simpa using h
      have h1 : u 1 = 0 := by
        have h := hu ![0, 0, 0, 0, 1, 0] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h; simpa using h
      have h2' : u 2 = 0 := by
        have h := hu ![0, 0, 1, 0, 0, 0] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
          zero_add, mul_zero, one_mul, mul_one] at h
        exact (mul_eq_zero.mp (show (2 * δ) * u 2 = 0 by linear_combination h)).resolve_left
          (mul_ne_zero h2 hδ0)
      have h3 : u 3 = -u 0 := by
        have h := hu ![0, 0, 0, 1, 0, -2] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
          zero_add, mul_zero, one_mul] at h
        exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp (show -2 * (u 0 + u 3) = 0 by
          linear_combination h)).resolve_left (neg_ne_zero.mpr h2))
      exact ⟨h1, h2', h3, h4⟩
    · rintro ⟨h1, h2', h3, h4⟩ v hv
      rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm, hv.1, hv.2, h1, h2', h3, h4]
      ring
  have hπ_eq : LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ⊓ S = coordPlane F := by
    ext v; simp only [Submodule.mem_inf, hH_mem, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, S, coordSolid, coordPlane]
    exact ⟨fun ⟨h3, h0, h5⟩ ↦ ⟨h0, by simp [h3, h0], by simp [h5, h3, h0]⟩,
      fun ⟨h0, h3, h5⟩ ↦ ⟨by simp [h0, h3], h0, by simp [h3, h5]⟩⟩
  have hℓQ : ((LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization : Set _) ∩
      projectiveQuadric Q = {P₁, P₂} := by
    ext x; constructor
    · rintro ⟨hxℓ, hxQ⟩
      obtain ⟨h1, h2', h3, h4⟩ := (hℓ_mem x.rep).mp (rep_mem_of_mem_proj hxℓ)
      have hQ0 : x.rep 0 * (x.rep 5 - x.rep 0) = 0 := by
        have hq := mem_projectiveQuadric_iff_rep.mp hxQ
        rw [ellipticSixForm_apply, h1, h2', h3, h4] at hq; linear_combination hq
      rcases mul_eq_zero.mp hQ0 with h0 | h50
      · have h5 : x.rep 5 ≠ 0 := fun h5 ↦
          x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2', h3, h4, h5])
        exact Or.inr (Set.mem_singleton_iff.mpr <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 (x.rep 5) h5,
            by ext i; fin_cases i <;> simp [Units.smul_def, h0, h1, h2', h3, h4]⟩)
      · have h5 : x.rep 5 = x.rep 0 := sub_eq_zero.mp h50
        have h0 : x.rep 0 ≠ 0 := fun h0 ↦
          x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2', h3, h4, h5])
        exact Or.inl <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 (x.rep 0) h0,
            by ext i; fin_cases i <;> simp [Units.smul_def, h1, h2', h3, h4, h5]⟩
    · rintro (rfl | rfl) <;>
        exact ⟨(Submodule.mk_mem_projectivization_iff _ _).mpr ((hℓ_mem _).mpr (by simp)),
          (mk_mem_projectiveQuadric_iff _).mpr (by rw [ellipticSixForm_apply]; simp)⟩
  obtain ⟨hΩ_ovoid, hΩ_card⟩ := cossidentePavese_partialOvoid (Module.finrank_fin_fun F)
    (ker_polarBilin_ellipticSixForm_eq_bot h4δ) hS_dim
    (by rw [LinearEquiv.finrank_eq eS', Module.finrank_fin_fun]) hS_ovoid hS_card
    (isPartialOvoid_projectivization_inter_of_isSimilitudeWith eS' heS'_sim
      (isPartialOvoid_projectiveQuadric_ellipticFourForm han))
    ((Submodule.mk_mem_projectivization_iff S _).mpr ⟨rfl, by norm_num⟩)
    (by rw [mk_mem_projectiveQuadric_iff, ellipticSixForm_apply]; simp)
    (fun v hv ↦ (hH_mem v).mpr hv.1)
    (by rw [hπ_eq]; exact ncard_conic_coordPlane hδ0)
    (fun h ↦ by
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h; have := congrFun hc 0; simp at this)
    hℓQ
    (Set.disjoint_left.mpr fun x hx hxQ ↦ by
      have hm := rep_mem_of_mem_proj hx
      obtain ⟨h1, h2', h3, h4⟩ := (hℓ_mem x.rep).mp hm.2
      have h5 : x.rep 5 = (1 + lam) * x.rep 0 := by simpa [h1, h4] using hm.1.2
      have hq := mem_projectiveQuadric_iff_rep.mp hxQ
      rw [ellipticSixForm_apply, h1, h2', h3, h4, h5] at hq
      have h0 : x.rep 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show lam * x.rep 0 ^ 2 = 0 by
        linear_combination hq)).resolve_left hlam0)
      exact x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2', h3, h4, h5]))
    (Set.disjoint_left.mpr fun x hx hxQ ↦ by
      have hm := rep_mem_of_mem_proj hx; rw [hπ_eq] at hm
      have h0 : x.rep 0 = 0 := hm.2.1; have h3 : x.rep 3 = 0 := hm.2.2.1
      have h5 : x.rep 5 = 0 := hm.2.2.2
      have h4 : x.rep 4 = -x.rep 1 := by have h := hm.1.2; rw [h0, h5] at h; linear_combination -h
      have hq := mem_projectiveQuadric_iff_rep.mp hxQ
      rw [ellipticSixForm_apply, h0, h3, h4, h5] at hq
      have h12 : (x.rep 2, x.rep 1) = 0 :=
        han _ (by rw [anisoBinaryForm_apply]; linear_combination -hq)
      have h1 : x.rep 1 = 0 := congrArg Prod.snd h12
      have h2' : x.rep 2 = 0 := congrArg Prod.fst h12
      exact x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2', h3, h4, h5]))
  exact ⟨cossidentePaveseSet Q S S' P P₁ P₂, hΩ_ovoid,
    pInfty_mem_cossidentePavese_of_coordPlane hπ_eq
      (pInfty_ne_mk_of_coord _ 5 (by decide) one_ne_zero)
      (pInfty_ne_mk_of_coord _ 5 (by decide) one_ne_zero), hΩ_card⟩

/-- Over any finite field `F` of odd characteristic and any non-square `δ : F`, the canonical
elliptic quadric `ellipticSixForm δ 0` admits a partial ovoid of cardinality `(q + 1) ^ 2`
containing `pInfty F`. -/
theorem exists_partialOvoid_ellipticSixForm_zero_of_not_isSquare
    {F : Type*} [Field F] [Finite F] [Invertible (2 : F)] {δ : F} (hδ : ¬ IsSquare δ) :
    ∃ O : Set (ℙ F (Fin 6 → F)),
      IsPartialOvoid (ellipticSixForm δ 0) O ∧ pInfty F ∈ O ∧
        O.ncard = (Nat.card F + 1) ^ 2 := by
  have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
  have h1m1 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have hcard_ge3 : 3 ≤ Nat.card F := by
    have htri : ({0, 1, -1} : Set F).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [zero_ne_one, (neg_ne_zero.mpr one_ne_zero).symm])
        (Set.toFinite _), Set.ncard_pair h1m1]
    rw [← htri, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  by_cases h3 : Nat.card F = 3
  · exact exists_partialOvoid_ellipticSixForm_cardThree hδ h3
  · exact exists_partialOvoid_ellipticSixForm_oddGtThree hδ (by omega)

/-- Over any finite field `F` of odd characteristic and any non-square `δ : F`, the maximum partial
ovoid cardinality of `ellipticSixForm δ 0` is at least `(q + 1) ^ 2`. -/
theorem sq_add_one_le_maxPartialOvoidCard_ellipticSixForm_zero
    {F : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    {δ : F} (hδ : ¬ IsSquare δ) :
    (Nat.card F + 1) ^ 2 ≤ maxPartialOvoidCard (ellipticSixForm δ 0) := by
  have : Finite (Fin 6 → F) := Pi.finite
  have : Finite (ℙ F (Fin 6 → F)) := Quotient.finite _
  obtain ⟨O, hO, _, hcard⟩ := exists_partialOvoid_ellipticSixForm_zero_of_not_isSquare hδ
  exact hcard ▸ le_maxPartialOvoidCard_of_isPartialOvoid hO

private lemma irreducible_artinSchreier {F : Type*} [Field F] (h2 : (2 : F) = 0) {a : F}
    (ha : ∀ t : F, t ^ 2 + t ≠ a) : Irreducible (X ^ 2 - C (1 : F) * X - C a) := by
  set p : F[X] := X ^ 2 - C (1 : F) * X - C a
  have hdeg : p.natDegree = 2 := by
    have hp : p = X ^ 2 + (-C (1 : F) * X - C a) := by ring
    rw [hp, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X_pow 2]
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by simp))
      rw [← C_neg]; exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hne : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun u v huv ↦ ?_⟩
  have hu0 : u ≠ 0 := fun h ↦ hne (by simp [huv, h])
  have hv0 : v ≠ 0 := fun h ↦ hne (by simp [huv, h])
  have hsum : u.natDegree + v.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
  by_cases hu : u.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hu0, hu]; rfl))
  · by_cases hv : v.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hv0, hv]; rfl))
    · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hu0, show u.natDegree = 1 by omega]; rfl)
      have hpr : p.IsRoot r := by rw [Polynomial.IsRoot.def, huv, eval_mul, hr, zero_mul]
      simp only [Polynomial.IsRoot.def, p, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hpr
      exact absurd (by linear_combination hpr + r * h2) (ha r)

private lemma exists_artinSchreier_pair_charTwo {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) = 0) (hcard : 3 ≤ Nat.card F) :
    ∃ α γ : F, α ≠ 0 ∧ γ ≠ 0 ∧ γ ≠ α ∧
      Irreducible (X ^ 2 - C (1 : F) * X - C α) ∧
      Irreducible (X ^ 2 - C (1 : F) * X - C (γ * α)) := by
  classical
  let AS : F →+ F :=
    { toFun := fun t ↦ t ^ 2 + t
      map_zero' := by simp
      map_add' := fun x y ↦ by linear_combination x * y * h2 }
  have hker_set : (AS.ker : Set F) = {0, 1} := by
    ext t
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    change t ^ 2 + t = 0 ↔ t = 0 ∨ t = 1
    constructor
    · intro ht
      rcases mul_eq_zero.mp (show t * (t + 1) = 0 by linear_combination ht) with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (by linear_combination h1 - h2)
    · rintro (rfl | rfl)
      · simp
      · linear_combination h2
  have hker_card : Nat.card AS.ker = 2 := by
    change Nat.card (AS.ker : Set F) = 2
    rw [Nat.card_coe_set_eq, hker_set, Set.ncard_pair zero_ne_one]
  have hcard_mul : 2 * Nat.card AS.range = Nat.card F :=
    hker_card ▸ AddSubgroup.card_ker_mul_card_range AS
  have hcomp_card : 2 ≤ (Set.range AS)ᶜ.ncard := by
    have hrg : (Set.range AS).ncard = Nat.card AS.range := by rw [← Nat.card_coe_set_eq]; rfl
    have hsum : (Set.range AS).ncard + (Set.range AS)ᶜ.ncard = Nat.card F := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ]
    omega
  obtain ⟨α, hα_not⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Set.range AS)ᶜ.ncard ≠ 0)
  obtain ⟨b, hb_not, hb_ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < (Set.range AS)ᶜ.ncard)
    (α ^ 2)
  have hα0 : α ≠ 0 := fun h ↦ hα_not ⟨0, by simp [AS, h]⟩
  have hb0 : b ≠ 0 := fun h ↦ hb_not ⟨0, by simp [AS, h]⟩
  set γ : F := b / α
  have hγα : γ * α = b := div_mul_cancel₀ b hα0
  exact ⟨α, γ, hα0, div_ne_zero hb0 hα0, fun h ↦ hb_ne (by rw [← hγα, h, sq]),
    irreducible_artinSchreier h2 fun t ht ↦ hα_not ⟨t, ht⟩,
    irreducible_artinSchreier h2 fun t ht ↦ hb_not ⟨t, hγα ▸ ht⟩⟩

/-- Over any finite field `F` of characteristic `2` with `3 ≤ Nat.card F` (hence `4 ≤ Nat.card F`),
there exists `α : F` such that `X ^ 2 - C 1 * X - C α` is irreducible and `ellipticSixForm α 1`
admits a partial ovoid of cardinality `(q + 1) ^ 2` containing `pInfty F`. -/
theorem exists_partialOvoid_ellipticSixForm_charTwo
    {F : Type*} [Field F] [Finite F] (hchar : ringChar F = 2) (hcard : 3 ≤ Nat.card F) :
    ∃ α : F, Irreducible (X ^ 2 - C (1 : F) * X - C α) ∧
      ∃ O : Set (ℙ F (Fin 6 → F)),
        IsPartialOvoid (ellipticSixForm α 1) O ∧ pInfty F ∈ O ∧
          O.ncard = (Nat.card F + 1) ^ 2 := by
  classical
  have h2 : (2 : F) = 0 := by rw [← Nat.cast_two, ← hchar, ringChar.Nat.cast_ringChar]
  obtain ⟨α, γ, hα0, hγ0, hγ_ne_α, hirr_α, hirr_γα⟩ := exists_artinSchreier_pair_charTwo h2 hcard
  have han_α : (anisoBinaryForm α 1).Anisotropic :=
    anisotropic_anisoBinaryForm_of_irreducible hirr_α
  have han_γα : (anisoBinaryForm (γ * α) 1).Anisotropic :=
    anisotropic_anisoBinaryForm_of_irreducible hirr_γα
  have hdisc : 4 * α + (1 : F) ^ 2 ≠ 0 := by
    rw [show 4 * α + (1 : F) ^ 2 = 1 by linear_combination 2 * α * h2]; exact one_ne_zero
  let Q := ellipticSixForm α 1
  let S := coordSolid F (1 : F)
  let S' : Submodule F (Fin 6 → F) :=
    { carrier := {v | v 3 = 0 ∧ v 5 = (γ + 1) * v 0 + v 1 + v 2 + v 4}
      add_mem' := fun {u v} hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]; ring⟩
      zero_mem' := by simp
      smul_mem' := fun c {v} hv ↦ ⟨by simp [hv.1], by simp [hv.2]; ring⟩ }
  let P : ℙ F (Fin 6 → F) := mk F ![0, 0, 1, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 2))
  let P₁ : ℙ F (Fin 6 → F) := mk F ![1, 0, 1, 0, 0, α] (fun h ↦ one_ne_zero (congrFun h 0))
  let P₂ : ℙ F (Fin 6 → F) := mk F ![0, 0, 0, 0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 5))
  obtain ⟨hS_dim, hS_ovoid, hS_card⟩ := coordSolid_data (1 : F) han_α
  let eS' : S' ≃ₗ[F] (Fin 4 → F) :=
    { toFun := fun v ↦ ![γ * (v.1 1 + v.1 0), v.1 2, γ * v.1 0, v.1 4 + v.1 0]
      invFun := fun w ↦ ⟨![γ⁻¹ * w 2, γ⁻¹ * w 0 - γ⁻¹ * w 2, w 1, 0, w 3 - γ⁻¹ * w 2,
          (γ + 1) * (γ⁻¹ * w 2) + (γ⁻¹ * w 0 - γ⁻¹ * w 2) + w 1 + (w 3 - γ⁻¹ * w 2)], ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hγ0, v.2.1, v.2.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hγ0] }
  have heS'_sim : QuadraticMap.IsSimilitudeWith (Q.restrict S') (ellipticFourForm (γ * α) 1)
      ((Units.mk0 γ hγ0 : Fˣ) : F) eS'.toLinearMap := fun v ↦ by
    change ellipticFourForm (γ * α) 1 ![γ * (v.1 1 + v.1 0), v.1 2, γ * v.1 0, v.1 4 + v.1 0] =
      γ * ellipticSixForm α 1 v.1
    rw [ellipticFourForm_apply, ellipticSixForm_apply, v.2.1, v.2.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(γ * v.1 0 * v.1 2) - γ * α * v.1 2 ^ 2 - γ * v.1 1 * v.1 4 -
      γ * v.1 0 * v.1 1 - γ * v.1 0 * v.1 4 - γ * v.1 0 ^ 2) * h2
  have hH_mem : ∀ v : Fin 6 → F,
      v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ↔ v 3 = 0 := fun v ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; constructor
    · intro hv
      have h0 := hv ![0, 0, 1, 0, 0, 0]
        (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _)
      rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
        zero_add, mul_zero, one_mul, mul_one] at h0
      linear_combination h0 - α * v 2 * h2
    · intro hv u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by rwa [submodule_mk] at hu)
      rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm, hv]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linear_combination α * c * v 2 * h2
  have hℓ_mem : ∀ u : Fin 6 → F,
      u ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S ↔
        u 1 = 0 ∧ u 2 = u 0 ∧ u 3 = 0 ∧ u 4 = 0 := fun u ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; constructor
    · intro hu
      have h4 : u 4 = 0 := by
        have h := hu ![0, 1, 0, 0, 0, 0] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h; simpa using h
      have h1 : u 1 = 0 := by
        have h := hu ![0, 0, 0, 0, 1, 0] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h; simpa using h
      have h3 : u 3 = 0 := by
        have h := hu ![0, 0, 1, 0, 0, 0] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
          zero_add, mul_zero, one_mul, mul_one] at h
        linear_combination h - α * u 2 * h2
      have h20 : u 2 = u 0 := by
        have h := hu ![0, 0, 0, 1, 0, 1] ⟨rfl, by simp⟩
        rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
          zero_add, mul_zero, one_mul, mul_one] at h
        linear_combination h + (u 3 - u 0) * h2
      exact ⟨h1, h20, h3, h4⟩
    · rintro ⟨h1, h20, h3, h4⟩ v hv
      rw [QuadraticMap.polarBilin_apply_apply, polar_ellipticSixForm, hv.1, hv.2, h1, h20, h3, h4]
      linear_combination (α * v 2 * u 0 + v 3 * u 0) * h2
  have hπ_eq : LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ⊓ S = coordPlane F := by
    ext v; simp only [Submodule.mem_inf, hH_mem, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, S, coordSolid, coordPlane]
    exact ⟨fun ⟨h3, h0, h5⟩ ↦ ⟨h0, h3, by simp [h5, h3]⟩,
      fun ⟨h0, h3, h5⟩ ↦ ⟨h3, h0, by simp [h3, h5]⟩⟩
  have hℓQ : ((LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization : Set _) ∩
      projectiveQuadric Q = {P₁, P₂} := by
    ext x; constructor
    · rintro ⟨hxℓ, hxQ⟩
      obtain ⟨h1, h20, h3, h4⟩ := (hℓ_mem x.rep).mp (rep_mem_of_mem_proj hxℓ)
      have hQ0 : x.rep 0 * (x.rep 5 + α * x.rep 0) = 0 := by
        have hq := mem_projectiveQuadric_iff_rep.mp hxQ
        rw [ellipticSixForm_apply, h1, h20, h3, h4] at hq; linear_combination hq
      rcases mul_eq_zero.mp hQ0 with h0 | h50
      · have h5 : x.rep 5 ≠ 0 := fun h5 ↦
          x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h20, h3, h4, h5])
        exact Or.inr (Set.mem_singleton_iff.mpr <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 (x.rep 5) h5,
            by ext i; fin_cases i <;> simp [Units.smul_def, h0, h1, h20, h3, h4]⟩)
      · have h5 : x.rep 5 = α * x.rep 0 := by linear_combination h50 - α * x.rep 0 * h2
        have h0 : x.rep 0 ≠ 0 := fun h0 ↦
          x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h20, h3, h4, h5])
        exact Or.inl <| by
          rw [← x.mk_rep, mk_eq_mk_iff]
          exact ⟨Units.mk0 (x.rep 0) h0,
            by ext i; fin_cases i <;> simp [Units.smul_def, h1, h20, h3, h4, h5, mul_comm]⟩
    · rintro (rfl | rfl)
      · exact ⟨(Submodule.mk_mem_projectivization_iff _ _).mpr ((hℓ_mem _).mpr (by simp)),
          (mk_mem_projectiveQuadric_iff _).mpr (by
            rw [ellipticSixForm_apply]; simp; linear_combination α * h2)⟩
      · exact ⟨(Submodule.mk_mem_projectivization_iff _ _).mpr ((hℓ_mem _).mpr (by simp)),
          (mk_mem_projectiveQuadric_iff _).mpr (by rw [ellipticSixForm_apply]; simp)⟩
  obtain ⟨hΩ_ovoid, hΩ_card⟩ := cossidentePavese_partialOvoid (Module.finrank_fin_fun F)
    (ker_polarBilin_ellipticSixForm_eq_bot hdisc) hS_dim
    (by rw [LinearEquiv.finrank_eq eS', Module.finrank_fin_fun]) hS_ovoid hS_card
    (isPartialOvoid_projectivization_inter_of_isSimilitudeWith eS' heS'_sim
      (isPartialOvoid_projectiveQuadric_ellipticFourForm han_γα))
    ((Submodule.mk_mem_projectivization_iff S _).mpr ⟨rfl, by simp⟩)
    (by rw [mk_mem_projectiveQuadric_iff, ellipticSixForm_apply]; simp [hα0])
    (fun v hv ↦ (hH_mem v).mpr hv.1)
    (by rw [hπ_eq]; exact ncard_conic_coordPlane hα0)
    (fun h ↦ by
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp h; have := congrFun hc 0; simp at this)
    hℓQ
    (Set.disjoint_left.mpr fun x hx hxQ ↦ by
      have hm := rep_mem_of_mem_proj hx
      obtain ⟨h1, h20, h3, h4⟩ := (hℓ_mem x.rep).mp hm.2
      have h5 : x.rep 5 = γ * x.rep 0 := by
        have h := hm.1.2; rw [h1, h20, h4] at h; linear_combination h + x.rep 0 * h2
      have hq := mem_projectiveQuadric_iff_rep.mp hxQ
      rw [ellipticSixForm_apply, h1, h20, h3, h4, h5] at hq
      have hγα_ne : γ + α ≠ 0 := fun h ↦ hγ_ne_α (by linear_combination h - α * h2)
      have h0 : x.rep 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show (γ + α) * x.rep 0 ^ 2 = 0 by
        linear_combination hq)).resolve_left hγα_ne)
      exact x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h20, h3, h4, h5]))
    (Set.disjoint_left.mpr fun x hx hxQ ↦ by
      have hm := rep_mem_of_mem_proj hx; rw [hπ_eq] at hm
      have h0 : x.rep 0 = 0 := hm.2.1; have h3 : x.rep 3 = 0 := hm.2.2.1
      have h5 : x.rep 5 = 0 := hm.2.2.2
      have h4 : x.rep 4 = x.rep 1 + x.rep 2 := by
        have h := hm.1.2; rw [h0, h5] at h; linear_combination -h - (x.rep 1 + x.rep 2) * h2
      have hq := mem_projectiveQuadric_iff_rep.mp hxQ
      rw [ellipticSixForm_apply, h0, h3, h4, h5] at hq
      have h12 : (x.rep 2, x.rep 1) = 0 := han_α _ (by
        rw [anisoBinaryForm_apply]
        linear_combination hq - (x.rep 2 * x.rep 1 + α * x.rep 2 ^ 2) * h2)
      have h1 : x.rep 1 = 0 := congrArg Prod.snd h12
      have h2' : x.rep 2 = 0 := congrArg Prod.fst h12
      exact x.rep_ne_zero (by ext i; fin_cases i <;> simp [h0, h1, h2', h3, h4, h5]))
  exact ⟨α, hirr_α, cossidentePaveseSet Q S S' P P₁ P₂, hΩ_ovoid,
    pInfty_mem_cossidentePavese_of_coordPlane hπ_eq
      (pInfty_ne_mk_of_coord _ 2 (by decide) one_ne_zero)
      (pInfty_ne_mk_of_coord _ 5 (by decide) one_ne_zero), hΩ_card⟩

/-- Over **every** finite field `F` with `3 ≤ Nat.card F` (all odd `q ≥ 3` and all even `q ≥ 4`),
there exist `α, β : F` with `X ^ 2 - C β * X - C α` irreducible and a partial ovoid of
`ellipticSixForm α β` containing `pInfty F` of cardinality `(q + 1) ^ 2`. -/
theorem exists_partialOvoid_ellipticSixForm_of_three_le_card
    {F : Type*} [Field F] [Finite F] (hcard : 3 ≤ Nat.card F) :
    ∃ α β : F, Irreducible (X ^ 2 - C β * X - C α) ∧
      ∃ O : Set (ℙ F (Fin 6 → F)),
        IsPartialOvoid (ellipticSixForm α β) O ∧ pInfty F ∈ O ∧
          O.ncard = (Nat.card F + 1) ^ 2 := by
  by_cases h2 : (2 : F) = 0
  · have hchar : ringChar F = 2 := by
      have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
      · exact absurd h1 CharP.ringChar_ne_one
      · exact h2'
    obtain ⟨α, hirr, O, hO, hp, hOcard⟩ := exists_partialOvoid_ellipticSixForm_charTwo hchar hcard
    exact ⟨α, 1, hirr, O, hO, hp, hOcard⟩
  · have : Invertible (2 : F) := invertibleOfNonzero h2
    have hnot_inj : ¬ Function.Injective (fun x : Fˣ ↦ x ^ 2) := fun hinj ↦ by
      have h1m1 : (-1 : Fˣ) ≠ 1 := fun h ↦ h2 (by
        have h' : (-1 : F) = 1 := congrArg Units.val h; linear_combination -h')
      exact h1m1 (hinj (by simp))
    have hnot_surj : ¬ Function.Surjective (fun x : Fˣ ↦ x ^ 2) :=
      fun hsurj ↦ hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
    rw [Function.Surjective] at hnot_surj; push Not at hnot_surj
    obtain ⟨u, hu⟩ := hnot_surj
    have hδ : ¬ IsSquare (u : F) := fun ⟨a, ha⟩ ↦
      hu (Units.mk0 a fun h ↦ u.ne_zero (by simp [ha, h])) (Units.ext (by simp [sq, ha]))
    obtain ⟨O, hO, hp, hOcard⟩ := exists_partialOvoid_ellipticSixForm_zero_of_not_isSquare hδ
    exact ⟨(u : F), 0, irreducible_X_sq_sub_C_of_not_isSquare hδ, O, hO, hp, hOcard⟩

end EllipticSixInstantiation

end Projectivization
