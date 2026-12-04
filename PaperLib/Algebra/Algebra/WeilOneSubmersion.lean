/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.WeilOneTangent

/-!
# Non-Triviality and Tangent-Submersion Separation in `WeilOne`

This module establishes non-triviality of the canonical tangent structure on `Algebra.WeilOne`
(constructed in `PaperLib.Algebra.Algebra.WeilOneTangent`) and proves tangent-submersion
separation theorems.

In particular, we show that the bundle projection `pNat.app W₀` is not an isomorphism, that
fiberwise addition `addNat.app W₀` differs from `piZeroNat.app W₀`, that the canonical flip
`cNat.app W₀` and symmetry `symm` differ from the identity, and that neither the split
epimorphism `proj : W ⟶ W₀` nor the zero section `zero : W₀ ⟶ W` is a tangent submersion.
Consequently, the tangent display system of tangent submersions in `WeilOne` is not proper.

## Main declarations

* `Algebra.WeilOne.not_isIso_pNat_W₀`: `pNat.app W₀` is not an isomorphism in `WeilOne`.
* `Algebra.WeilOne.addNat_ne_piZeroNat_W₀`: `addNat.app W₀ ≠ piZeroNat.app W₀`.
* `Algebra.WeilOne.cNat_ne_id_W₀`: `cNat.app W₀ ≠ 𝟙 (tangentFunctor.obj (tangentFunctor.obj W₀))`.
* `Algebra.WeilOne.not_isTangentSubmersion_proj`: `proj : W ⟶ W₀` is not a tangent submersion.
* `Algebra.WeilOne.not_isTangentSubmersion_pNat_W₀`: `pNat.app W₀` is not a tangent submersion.
* `Algebra.WeilOne.not_isTangentSubmersion_zero`: `zero : W₀ ⟶ W` is not a tangent submersion.
* `Algebra.WeilOne.not_isProper_isTangentSubmersion`: the class of tangent submersions in
  `WeilOne` is not proper.
* `Algebra.WeilOne.isTangentSubmersion_symm`: `symm : W ⊗ W ⟶ W ⊗ W` is a tangent submersion.
* `Algebra.WeilOne.symm_ne_id`: `symm ≠ 𝟙 (W ⊗ W)`.

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles, fibrations, and display
  systems*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 203–264.
* P. Leung, *Classifying tangent structures using Weil algebras*, Theory Appl. Categ. 32 (2017),
  286–337.
-/

public section

namespace Algebra

namespace WeilOne

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

section Helpers

private lemma toRingHom_eqToHom_var {X Y : WeilOne} (h : X = Y)
    (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    toRingHom (eqToHom h) (var X i j) =
      var Y ⟨i.1, by rw [← h]; exact i.isLt⟩ (Fin.cast (by subst h; rfl) j) := by
  subst h; simp

private lemma associator_hom_eq (X Y Z : WeilOne) :
    (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) :=
  congrArg Iso.hom (associator_def X Y Z)

@[reassoc] private lemma inl_inl_associator (X Y Z : WeilOne) :
    inl X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, associator_hom_eq]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext rfl) rfl

@[reassoc] private lemma inr_inl_associator (X Y Z : WeilOne) :
    inr X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl Y Z ≫ inr X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inr_var, toRingHom_inl_var,
    associator_hom_eq]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext (by simp)) rfl

@[reassoc] private lemma inl_inv_associator (X Y Z : WeilOne) :
    inl X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inl X Y ≫ inl (X ⊗ Y) Z := by
  rw [← inl_inl_associator X Y Z, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private lemma inr_W₀ (X : WeilOne) : inr W₀ X = 𝟙 X := by
  apply hom_ext_var; intro i j; simp only [toRingHom_inr_var, toRingHom_id, RingHom.id_apply]
  exact var_congr (Fin.ext (by simp [W₀_def])) rfl

private lemma w_decomp (a : Carrier W) :
    a = (coeff W a (Monomial.one W) : Carrier W) +
      (coeff W a (Monomial.var W 0 0) : Carrier W) * var W 0 0 := by
  induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [coeff_add, coeff_add]; conv_lhs => rw [ih]
    have hm : m = Monomial.one W ∨ m = Monomial.var W 0 0 := by
      have h0 : ∀ i : Fin W.dims.length, i = 0 := fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt)
      cases h : m 0 with
      | none => exact Or.inl (DFunLike.ext _ _ fun i ↦ by rw [h0 i, h, Monomial.one_apply])
      | some j =>
        obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        exact Or.inr (DFunLike.ext _ _ fun i ↦ by rw [h0 i, h, Monomial.var_apply_self])
    have hne : Monomial.one W ≠ Monomial.var W 0 0 := fun h ↦ by
      have hm0 := congrArg (fun u ↦ u (0 : Fin W.dims.length)) h
      rw [Monomial.one_apply, Monomial.var_apply_self] at hm0; cases hm0
    rcases hm with rfl | rfl
    · rw [← natCast_eq_single, coeff_natCast, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        coeff_natCast, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp only [zero_add, Nat.cast_add, add_assoc]
    · rw [coeff_single, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), coeff_single,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add, single_eq_natCast_mul, ← var_def]
      simp only [Nat.cast_add, add_mul, add_left_comm]

private lemma ww_var_one_mul_zero :
    var (W ⊗ W) 1 0 * var (W ⊗ W) 0 0 =
      single (W ⊗ W) (⟨fun _ ↦ some 0⟩ : Monomial (W ⊗ W)) 1 := by
  rw [mul_comm, var_def, var_def, single_mul_single]
  have hmul : Monomial.mul? (Monomial.var (W ⊗ W) 0 0) (Monomial.var (W ⊗ W) 1 0) =
      some (⟨fun _ ↦ some 0⟩ : Monomial (W ⊗ W)) := Monomial.mul?_eq_some_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp <;> rfl⟩
  rw [hmul, Option.elim_some, mul_one]

private lemma ww_monomial_cases (m : Monomial (W ⊗ W)) :
    m = Monomial.one (W ⊗ W) ∨ m = Monomial.var (W ⊗ W) 0 0 ∨
      m = Monomial.var (W ⊗ W) 1 0 ∨ m = (⟨fun _ ↦ some 0⟩ : Monomial (W ⊗ W)) := by
  let i₀ : Fin (W ⊗ W).dims.length := ⟨0, by decide⟩
  let i₁ : Fin (W ⊗ W).dims.length := ⟨1, by decide⟩
  have h01 : i₀ ≠ i₁ := by decide
  cases h0 : m i₀ <;> cases h1 : m i₁
  · refine Or.inl (DFunLike.ext _ _ fun i ↦ ?_); fin_cases i
    · exact h0.trans (Monomial.one_apply i₀).symm
    · exact h1.trans (Monomial.one_apply i₁).symm
  · rename_i j; obtain rfl := Fin.eq_zero j
    refine Or.inr (Or.inr (Or.inl (DFunLike.ext _ _ fun i ↦ ?_))); fin_cases i
    · exact h0.trans (Monomial.var_apply_ne h01 (0 : Fin (W ⊗ W).dims[1])).symm
    · exact h1.trans (Monomial.var_apply_self i₁ 0).symm
  · rename_i j; obtain rfl := Fin.eq_zero j
    refine Or.inr (Or.inl (DFunLike.ext _ _ fun i ↦ ?_)); fin_cases i
    · exact h0.trans (Monomial.var_apply_self i₀ 0).symm
    · exact h1.trans (Monomial.var_apply_ne h01.symm (0 : Fin (W ⊗ W).dims[0])).symm
  · rename_i j₁ j₂; obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
    refine Or.inr (Or.inr (Or.inr (DFunLike.ext _ _ fun i ↦ ?_))); fin_cases i <;> assumption

private lemma coeff_p_ww (a : Carrier (W ⊗ W)) :
    coeff W (toRingHom (pNat.app W) a) (Monomial.var W 0 0) =
      coeff (W ⊗ W) a (Monomial.var (W ⊗ W) 1 0) := by
  let f : W ⊗ W ⟶ W := pNat.app W
  have hf : f = (proj ▷ W) ≫ (λ_ W).hom := pNat_app W
  change coeff W (toRingHom f a) (Monomial.var W 0 0) =
    coeff (W ⊗ W) a (Monomial.var (W ⊗ W) 1 0)
  have hm0 : toRingHom f (var (W ⊗ W) 0 0) = 0 := by
    rw [hf, toRingHom_comp, RingHom.comp_apply, toRingHom_proj_whiskerRight_0, map_zero]
  have hm1 : toRingHom f (var (W ⊗ W) 1 0) = var W 0 0 := by
    have hv : var (W ⊗ W) 1 0 = toRingHom (inr W W) (var W 0 0) := by
      rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by decide)) rfl
    rw [hv, hf, ← RingHom.comp_apply, ← toRingHom_comp, inr_whiskerRight_assoc,
      leftUnitor_hom_eq, inr_W₀]
    change toRingHom (𝟙 W ≫ 𝟙 W) (var W 0 0) = var W 0 0
    rw [Category.comp_id, toRingHom_id, RingHom.id_apply]
  have hne : Monomial.one W ≠ Monomial.var W 0 0 := fun h ↦ by
    have hm := congrArg (fun m ↦ m (0 : Fin W.dims.length)) h
    rw [Monomial.one_apply, Monomial.var_apply_self] at hm; cases hm
  have h01 : Monomial.var (W ⊗ W) 0 0 ≠ Monomial.var (W ⊗ W) 1 0 := fun h ↦ by
    have hm := congrArg (fun m ↦ m (0 : Fin (W ⊗ W).dims.length)) h
    rw [Monomial.var_apply_self, Monomial.var_apply_ne (by decide)] at hm; cases hm
  have h1one : Monomial.one (W ⊗ W) ≠ Monomial.var (W ⊗ W) 1 0 := fun h ↦ by
    have hm := congrArg (fun u ↦ u (1 : Fin (W ⊗ W).dims.length)) h
    rw [Monomial.one_apply, Monomial.var_apply_self] at hm; cases hm
  have h11 : (⟨fun _ ↦ some 0⟩ : Monomial (W ⊗ W)) ≠ Monomial.var (W ⊗ W) 1 0 := fun h ↦ by
    have hm := congrArg (fun u ↦ u (0 : Fin (W ⊗ W).dims.length)) h
    rw [Monomial.var_apply_ne (by decide)] at hm; cases hm
  induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [map_add, coeff_add, coeff_add, ih]
    congr 1
    rcases ww_monomial_cases m with rfl | rfl | rfl | rfl
    · rw [← natCast_eq_single, map_natCast, coeff_natCast,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), coeff_natCast,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1one)]
    · rw [coeff_single, ite_eq_right_iff.mpr (fun h ↦ absurd h h01), single_eq_natCast_mul,
        ← var_def, map_mul, map_natCast, hm0, mul_zero, coeff_zero]
    · rw [coeff_single, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), single_eq_natCast_mul,
        ← var_def, map_mul, map_natCast, hm1, var_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [coeff_single, ite_eq_right_iff.mpr (fun h ↦ absurd h h11), single_eq_natCast_mul,
        ← ww_var_one_mul_zero, map_mul, map_natCast, map_mul, hm1, hm0, mul_zero, mul_zero,
        coeff_zero]

private lemma coeff_w_proj_ww (a : Carrier (W ⊗ W)) :
    coeff (W ⊗ W₀) (toRingHom (W ◁ proj) a) (Monomial.var (W ⊗ W₀) 0 0) =
      coeff (W ⊗ W) a (Monomial.var (W ⊗ W) 0 0) := by
  have hm0 : toRingHom (W ◁ proj) (var (W ⊗ W) 0 0) = var (W ⊗ W₀) 0 0 := by
    have hv : var (W ⊗ W) 0 0 = toRingHom (inl W W) (var W 0 0) := by
      rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl
    rw [hv, ← RingHom.comp_apply, ← toRingHom_comp, inl_whiskerLeft, toRingHom_inl_var]
    exact var_congr (Fin.ext rfl) rfl
  have hm1 : toRingHom (W ◁ proj) (var (W ⊗ W) 1 0) = 0 := by
    have hv : var (W ⊗ W) 1 0 = toRingHom (inr W W) (var W 0 0) := by
      rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by decide)) rfl
    rw [hv, ← RingHom.comp_apply, ← toRingHom_comp, inr_whiskerLeft, toRingHom_comp,
      RingHom.comp_apply, toRingHom_proj_var, map_zero]
  have hne : Monomial.one (W ⊗ W₀) ≠ Monomial.var (W ⊗ W₀) 0 0 := fun h ↦ by
    have hm := congrArg (fun m ↦ m (0 : Fin (W ⊗ W₀).dims.length)) h
    rw [Monomial.one_apply, Monomial.var_apply_self] at hm; cases hm
  have h01 : Monomial.var (W ⊗ W) 1 0 ≠ Monomial.var (W ⊗ W) 0 0 := fun h ↦ by
    have hm := congrArg (fun m ↦ m (0 : Fin (W ⊗ W).dims.length)) h
    rw [Monomial.var_apply_ne (by decide), Monomial.var_apply_self] at hm; cases hm
  have h0one : Monomial.one (W ⊗ W) ≠ Monomial.var (W ⊗ W) 0 0 := fun h ↦ by
    have hm := congrArg (fun u ↦ u (0 : Fin (W ⊗ W).dims.length)) h
    rw [Monomial.one_apply, Monomial.var_apply_self] at hm; cases hm
  have h11 : (⟨fun _ ↦ some 0⟩ : Monomial (W ⊗ W)) ≠ Monomial.var (W ⊗ W) 0 0 := fun h ↦ by
    have hm := congrArg (fun u ↦ u (1 : Fin (W ⊗ W).dims.length)) h
    rw [Monomial.var_apply_ne (by decide)] at hm; cases hm
  induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [map_add, coeff_add, coeff_add, ih]
    congr 1
    rcases ww_monomial_cases m with rfl | rfl | rfl | rfl
    · rw [← natCast_eq_single, map_natCast, coeff_natCast,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), coeff_natCast,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0one)]
    · rw [coeff_single, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), single_eq_natCast_mul,
        ← var_def, map_mul, map_natCast, hm0, var_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [coeff_single, ite_eq_right_iff.mpr (fun h ↦ absurd h h01), single_eq_natCast_mul,
        ← var_def, map_mul, map_natCast, hm1, mul_zero, coeff_zero]
    · rw [coeff_single, ite_eq_right_iff.mpr (fun h ↦ absurd h h11), single_eq_natCast_mul,
        ← ww_var_one_mul_zero, map_mul, map_natCast, map_mul, hm1, zero_mul, mul_zero,
        coeff_zero]

private lemma coeff_decomp_ww (a : Carrier (W ⊗ W)) (i : Fin (W ⊗ W).dims.length)
    (j : Fin (W ⊗ W).dims[i]) (h : coeff (W ⊗ W) a (Monomial.var (W ⊗ W) i j) = 1) :
    ∃ r : Carrier (W ⊗ W), a = r + var (W ⊗ W) i j := by
  let r : Carrier (W ⊗ W) :=
    ⟨Finsupp.equivFunOnFinite.symm fun m ↦
      if m = Monomial.var (W ⊗ W) i j then 0 else coeff (W ⊗ W) a m⟩
  refine ⟨r, carrier_ext fun m ↦ ?_⟩
  rw [coeff_add, var_def, coeff_single]
  have hr : coeff (W ⊗ W) r m =
      if m = Monomial.var (W ⊗ W) i j then 0 else coeff (W ⊗ W) a m :=
    coeff_equivFunOnFinite_symm _ m
  rw [hr]; by_cases hm : m = Monomial.var (W ⊗ W) i j
  · subst hm; simp [h]
  · simp [hm, Ne.symm hm]

end Helpers

section NonTrivialityAndSubmersions

/-- `pNat.app W₀` is not an isomorphism in `WeilOne`. -/
theorem not_isIso_pNat_W₀ : ¬ IsIso (pNat.app W₀) := by
  intro h
  have hp₀ : pNat.app W₀ = proj := pNat_app_W₀_eq_proj
  have hiso : IsIso proj := hp₀ ▸ h
  have hc := congrArg (fun φ ↦ coeff W (toRingHom φ (var W 0 0)) (Monomial.var W 0 0))
    (IsIso.hom_inv_id proj)
  have hl : toRingHom (proj ≫ inv proj) (var W 0 0) = 0 := by
    rw [toRingHom_comp, RingHom.comp_apply, toRingHom_proj_var, map_zero]
  have hr : toRingHom (𝟙 W) (var W 0 0) = var W 0 0 := by
    rw [toRingHom_id, RingHom.id_apply]
  rw [hl, hr, coeff_zero, var_def, coeff_single,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
  cases hc

/-- At `W₀`, `addNat.app W₀` differs from `piZeroNat.app W₀`. -/
theorem addNat_ne_piZeroNat_W₀ : addNat.app W₀ ≠ piZeroNat.app W₀ := by
  intro h
  have h' : (add ▷ W₀ : Wₙ 2 ⊗ W₀ ⟶ W ⊗ W₀) = pi₀ ▷ W₀ := by
    simpa only [addNat_app, piZeroNat_app] using h
  have hc := congrArg (fun φ ↦ coeff (W ⊗ W₀)
    (toRingHom (inl (Wₙ 2) W₀ ≫ φ) (varWn (1 : Fin 2))) (Monomial.var (W ⊗ W₀) 0 0)) h'
  have h1 : toRingHom (inl (Wₙ 2) W₀ ≫ (add ▷ W₀)) (varWn (1 : Fin 2)) =
      var (W ⊗ W₀) 0 0 := by
    rw [inl_whiskerRight, toRingHom_comp, RingHom.comp_apply, toRingHom_add_varWn,
      toRingHom_inl_var]
    exact var_congr (Fin.ext rfl) rfl
  have h2 : toRingHom (inl (Wₙ 2) W₀ ≫ (pi₀ ▷ W₀)) (varWn (1 : Fin 2)) = 0 := by
    rw [inl_whiskerRight, toRingHom_comp, RingHom.comp_apply, toRingHom_pi₀_varWn_one, map_zero]
  rw [h1, h2, coeff_zero, var_def, coeff_single,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
  cases hc

/-- At `W₀`, `cNat.app W₀` differs from the identity morphism. -/
theorem cNat_ne_id_W₀ : cNat.app W₀ ≠ 𝟙 (tangentFunctor.obj (tangentFunctor.obj W₀)) := by
  intro h
  rw [cNat_app] at h
  have h' : (α_ W W W₀).inv ≫ (symm ▷ W₀) ≫ (α_ W W W₀).hom = 𝟙 (W ⊗ (W ⊗ W₀)) := h
  have hc := congrArg (fun φ ↦ coeff (W ⊗ (W ⊗ W₀))
    (toRingHom (inl W (W ⊗ W₀) ≫ φ) (var W 0 0)) (Monomial.var (W ⊗ (W ⊗ W₀)) 0 0)) h'
  have h1 : toRingHom (inl W (W ⊗ W₀) ≫ ((α_ W W W₀).inv ≫ (symm ▷ W₀) ≫ (α_ W W W₀).hom))
      (var W 0 0) = var (W ⊗ (W ⊗ W₀)) 1 0 := by
    have hcomp : inl W (W ⊗ W₀) ≫ ((α_ W W W₀).inv ≫ (symm ▷ W₀) ≫ (α_ W W W₀).hom) =
        inl W W₀ ≫ inr W (W ⊗ W₀) := by
      rw [← Category.assoc, ← Category.assoc, inl_inv_associator, symm_def, Category.assoc,
        Category.assoc, inl_whiskerRight_assoc, ← Category.assoc (inl W W), inl_braiding_hom,
        inr_inl_associator]
    rw [hcomp, toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, toRingHom_inr_var]
    exact var_congr (Fin.ext (by decide)) rfl
  have h2 : toRingHom (inl W (W ⊗ W₀) ≫ 𝟙 (W ⊗ (W ⊗ W₀))) (var W 0 0) =
      var (W ⊗ (W ⊗ W₀)) 0 0 := by
    rw [Category.comp_id, toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl
  have hne : Monomial.var (W ⊗ (W ⊗ W₀)) (1 : Fin (W ⊗ (W ⊗ W₀)).dims.length) 0 ≠
      Monomial.var (W ⊗ (W ⊗ W₀)) 0 0 := fun he ↦ by
    have hm := congrArg (fun m ↦ m (0 : Fin (W ⊗ (W ⊗ W₀)).dims.length)) he
    rw [Monomial.var_apply_ne (by decide), Monomial.var_apply_self] at hm; cases hm
  rw [h1, h2, var_def, var_def, coeff_single, coeff_single,
    ite_eq_right_iff.mpr (fun he ↦ absurd he hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
  cases hc

/-- `proj : W ⟶ W₀` is not a tangent submersion in `WeilOne`, even though it is a split
epimorphism. -/
theorem not_isTangentSubmersion_proj : ¬ IsTangentSubmersion proj := by
  intro h
  have hwp : TangentCategory.IsWeakPullback (pNat.app W) (W ◁ proj) proj (pNat.app W₀) := by
    have h0 := ((isTangentSubmersion_iff proj).mp h).isWeakPullback
    simpa only [instTangentCategory_p, instTangentCategory_T, tangentFunctor_map] using h0
  have hcomm : pi₀ ≫ proj = (pi₁ ≫ inl W W₀) ≫ pNat.app W₀ := isTerminalUnit.hom_ext _ _
  obtain ⟨s, hs0, hs1⟩ := hwp.exists_lift pi₀ (pi₁ ≫ inl W W₀) hcomm
  let s' : Wₙ 2 ⟶ W ⊗ W := s
  have hs0' : s' ≫ pNat.app W = pi₀ := hs0
  have hs1' : s' ≫ (W ◁ proj) = pi₁ ≫ inl W W₀ := hs1
  let a₀ : Carrier (W ⊗ W) := toRingHom s' (varWn (0 : Fin 2))
  let a₁ : Carrier (W ⊗ W) := toRingHom s' (varWn (1 : Fin 2))
  have ha0 : coeff (W ⊗ W) a₀ (Monomial.var (W ⊗ W) 1 0) = 1 := by
    rw [← coeff_p_ww, ← RingHom.comp_apply, ← toRingHom_comp, hs0', toRingHom_pi₀_varWn_zero,
      var_def, coeff_single, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have ha1 : coeff (W ⊗ W) a₁ (Monomial.var (W ⊗ W) 0 0) = 1 := by
    have hvar : toRingHom (inl W W₀) (var W 0 0) = var (W ⊗ W₀) 0 0 := by
      rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl
    rw [← coeff_w_proj_ww, ← RingHom.comp_apply, ← toRingHom_comp, hs1', toRingHom_comp,
      RingHom.comp_apply, toRingHom_pi₁_varWn_one, hvar, var_def, coeff_single,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  obtain ⟨r₀, hr₀⟩ := coeff_decomp_ww a₀ 1 0 ha0
  obtain ⟨r₁, hr₁⟩ := coeff_decomp_ww a₁ 0 0 ha1
  have hzero : a₀ * a₁ = 0 := by
    rw [← map_mul, varWn_mul_varWn, map_zero]
  let m₁₁ : Monomial (W ⊗ W) := ⟨fun _ ↦ some 0⟩
  have hcoeff := congrArg (fun u ↦ coeff (W ⊗ W) u m₁₁) hzero
  rw [hr₀, hr₁, add_mul, mul_add, mul_add, coeff_add, coeff_add, coeff_add, ww_var_one_mul_zero,
    coeff_single, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_zero] at hcoeff
  omega

/-- `pNat.app W₀` is not a tangent submersion in `WeilOne`. -/
theorem not_isTangentSubmersion_pNat_W₀ : ¬ IsTangentSubmersion (pNat.app W₀) := by
  rw [pNat_app_W₀_eq_proj]
  exact not_isTangentSubmersion_proj

/-- `zero : W₀ ⟶ W` is not a tangent submersion in `WeilOne`. -/
theorem not_isTangentSubmersion_zero : ¬ IsTangentSubmersion zero := by
  intro h
  have hwp : TangentCategory.IsWeakPullback (pNat.app W₀) (W ◁ zero) zero (pNat.app W) := by
    have h0 := ((isTangentSubmersion_iff zero).mp h).isWeakPullback
    simpa only [instTangentCategory_p, instTangentCategory_T, tangentFunctor_map] using h0
  have hcomm : proj ≫ zero = lift ≫ pNat.app W := by rw [pNat_app, lift_whiskerRight_proj]
  obtain ⟨u, _, hu⟩ := hwp.exists_lift proj lift hcomm
  let u' : W ⟶ W ⊗ W₀ := u
  have hu' : u' ≫ (W ◁ zero) = lift := hu
  let b : Carrier (W ⊗ W₀) := toRingHom u' (var W 0 0)
  let m₁₁ : Monomial (W ⊗ W) := ⟨fun _ ↦ some 0⟩
  have hm_eq : toRingHom (W ◁ zero) b =
      (coeff W b (Monomial.one W) : Carrier (W ⊗ W)) +
        (coeff W b (Monomial.var W 0 0) : Carrier (W ⊗ W)) * var (W ⊗ W) 0 0 := by
    have hb : b = (coeff W b (Monomial.one W) : Carrier W) +
        (coeff W b (Monomial.var W 0 0) : Carrier W) * var W 0 0 := w_decomp b
    have hvar : toRingHom (W ◁ zero) (var W 0 0) = var (W ⊗ W) 0 0 := by
      have hv : var (W ⊗ W₀) 0 0 = toRingHom (inl W W₀) (var W 0 0) := by
        rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl
      change toRingHom (W ◁ zero) (var (W ⊗ W₀) 0 0) = _
      rw [hv, ← RingHom.comp_apply, ← toRingHom_comp, inl_whiskerLeft, toRingHom_inl_var]
      exact var_congr (Fin.ext rfl) rfl
    conv_lhs => rw [hb, map_add, map_natCast, map_mul, map_natCast, hvar]
  have h11 : coeff (W ⊗ W) (toRingHom (W ◁ zero) b) m₁₁ = 0 := by
    rw [hm_eq, coeff_add, coeff_natCast, var_def, ← single_eq_natCast_mul, coeff_single]
    let i₀ : Fin (W ⊗ W).dims.length := ⟨0, by decide⟩
    let i₁ : Fin (W ⊗ W).dims.length := ⟨1, by decide⟩
    have h01 : i₁ ≠ i₀ := by decide
    have hne1 : Monomial.one (W ⊗ W) ≠ m₁₁ := fun h0 ↦ by
      have hm := congrArg (fun m ↦ m i₀) h0
      rw [Monomial.one_apply] at hm; cases hm
    have hne2 : Monomial.var (W ⊗ W) 0 0 ≠ m₁₁ := fun h0 ↦ by
      have hm := congrArg (fun m ↦ m i₁) h0
      change (Monomial.var (W ⊗ W) i₀ 0) i₁ = m₁₁ i₁ at hm
      rw [Monomial.var_apply_ne h01] at hm; cases hm
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne1),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne2)]
  have hlhs : toRingHom (W ◁ zero) b = toRingHom lift (var W 0 0) := by
    rw [← RingHom.comp_apply, ← toRingHom_comp, hu']
  have hrhs : coeff (W ⊗ W) (toRingHom lift (var W 0 0)) m₁₁ = 1 := by
    rw [toRingHom_lift_var, mul_comm, ww_var_one_mul_zero, coeff_single,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  rw [hlhs, hrhs] at h11
  cases h11

/-- The class of tangent submersions in `WeilOne` is not proper, because `pNat.app W₀` fails to
be a tangent submersion. -/
theorem not_isProper_isTangentSubmersion :
    ¬ IsTangentDisplayClass.IsProper (IsTangentSubmersion.morphismProperty WeilOne) := by
  intro h
  have hp : IsTangentSubmersion (TangentCategory.p.app W₀) :=
    (IsTangentSubmersion.morphismProperty_iff (TangentCategory.p.app W₀)).mp
      ((IsTangentDisplayClass.isProper_iff _).mp h W₀)
  rw [instTangentCategory_p] at hp
  exact not_isTangentSubmersion_pNat_W₀ hp

/-- `symm : W ⊗ W ⟶ W ⊗ W` is a tangent submersion in `WeilOne`. -/
theorem isTangentSubmersion_symm : IsTangentSubmersion symm :=
  have : IsIso symm := ⟨⟨symm, symm_symm, symm_symm⟩⟩
  IsTangentSubmersion.of_isIso symm

/-- `symm` is distinct from the identity on `W ⊗ W`. -/
theorem symm_ne_id : symm ≠ 𝟙 (W ⊗ W) := by
  intro h
  have hc := congrArg (fun φ ↦ coeff (W ⊗ W) (toRingHom φ (var (W ⊗ W) 0 0))
    (Monomial.var (W ⊗ W) 0 0)) h
  have hne : Monomial.var (W ⊗ W) (1 : Fin (W ⊗ W).dims.length) 0 ≠
      Monomial.var (W ⊗ W) 0 0 := fun he ↦ by
    have hm := congrArg (fun m ↦ m (0 : Fin (W ⊗ W).dims.length)) he
    rw [Monomial.var_apply_ne (by decide), Monomial.var_apply_self] at hm; cases hm
  rw [toRingHom_symm_var_zero, toRingHom_id, RingHom.id_apply, var_def, var_def,
    coeff_single, coeff_single, ite_eq_right_iff.mpr (fun he ↦ absurd he hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
  cases hc

end NonTrivialityAndSubmersions

end WeilOne

end Algebra
