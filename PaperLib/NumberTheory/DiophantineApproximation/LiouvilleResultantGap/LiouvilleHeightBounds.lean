/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Quantitative Liouville Height Bounds and Unified Algebraic Separation

This module establishes self-contained resultant and discriminant separation inequalities over `ℂ`
and `ℝ` under standard Lean axioms, yielding explicit Mahler-measure and absolute multiplicative
Weil-height lower bounds for rational approximations and differences of arbitrary distinct
algebraic numbers:

1. **Quantitative Liouville bounds via Mahler measure and Weil height**
   (`liouville_explicit_mahlerHeight_lowerBound`, `liouville_explicit_absMulHeight₁_lowerBound`,
   `liouville_explicit_den_tight_lowerBound`, `liouville_explicit_den_lowerBound`, and real /
   unreduced-fraction specializations): specializing the resultant separation bound for
   non-conjugate algebraic numbers to a rational point `r : ℚ` yields explicit lower bounds on
   `‖α - r‖` and `|α - r|` with constants determined solely by `(minpoly ℚ α).natDegree`,
   `TauCeti.mahlerMeasure α`, `NumberField.absMulHeight₁ α`, and `‖α‖`, without requiring
   `|α - r| ≤ 1`.
2. **Unified algebraic separation** (`algebraicDiff_liouvilleHeight_lowerBound`,
   `algebraicDiff_liouvilleHeight_lowerBound_absMulHeight₁`, and real specializations): combines
   discriminant separation for algebraic conjugates (`minpoly ℚ α = minpoly ℚ β`) with resultant
   separation for non-conjugates (`minpoly ℚ α ≠ minpoly ℚ β`) to bound `‖α - β‖` from below for
   all distinct algebraic numbers `α ≠ β`.
3. **Non-degenerate positive witness** (`liouville_explicit_sqrtTwo_witness`) at `√2` and `3 / 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace NumberTheory.MahlerLiouvilleMethod

open scoped Polynomial
open Polynomial

/-! ### Private auxiliary lemmas for minimal polynomials, resultants, and discriminants -/

private lemma minpoly_ratCast_complex (r : ℚ) :
    minpoly ℚ (r : ℂ) = X - C r := by
  have hmonic : (X - C r : ℚ[X]).Monic := Polynomial.monic_X_sub_C r
  have haeval : Polynomial.aeval (r : ℂ) (X - C r) = 0 := by simp
  refine (minpoly.eq_of_irreducible_of_monic ?_ haeval hmonic).symm
  exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C r)

private lemma natDegree_minpoly_ratCast_complex (r : ℚ) :
    (minpoly ℚ (r : ℂ)).natDegree = 1 := by
  rw [minpoly_ratCast_complex, Polynomial.natDegree_X_sub_C]

private lemma minpoly_ne_ratCast_of_ne {α : ℂ} {r : ℚ} (hne : (r : ℂ) ≠ α) :
    minpoly ℚ α ≠ minpoly ℚ (r : ℂ) := by
  intro heq
  have haeval : Polynomial.aeval α (minpoly ℚ (r : ℂ)) = 0 := by
    rw [← heq]
    exact minpoly.aeval ℚ α
  rw [minpoly_ratCast_complex] at haeval
  simp only [map_sub, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at haeval
  exact hne haeval.symm

private lemma max_num_den_eq_den_mul_max_norm (r : ℚ) :
    max (r.num.natAbs : ℝ) (r.den : ℝ) = (r.den : ℝ) * max 1 ‖(r : ℂ)‖ := by
  have hden : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hnorm : ‖(r : ℂ)‖ = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    rw [Complex.norm_ratCast]
    have hq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by rw [Rat.cast_def]
    rw [hq, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hnorm, mul_max_of_nonneg _ _ hden.le, mul_one, mul_div_cancel₀ _ hden.ne', max_comm]

private lemma minpoly_ofReal_hb (α : ℝ) : minpoly ℚ (α : ℂ) = minpoly ℚ α :=
  minpoly.algebraMap_eq Complex.ofReal_injective α

private lemma isAlgebraic_ofReal_hb {α : ℝ} (hα : IsAlgebraic ℚ α) :
    IsAlgebraic ℚ (α : ℂ) :=
  hα.isIntegral.map (IsScalarTower.toAlgHom ℚ ℝ ℂ) |>.isAlgebraic

private lemma mahlerMeasure_ofReal_hb (α : ℝ) :
    TauCeti.mahlerMeasure (α : ℂ) = TauCeti.mahlerMeasure α :=
  TauCeti.mahlerMeasure_map Complex.ofRealHom α

private lemma absMulHeight₁_ofReal_hb (α : ℝ) :
    NumberField.absMulHeight₁ (α : ℂ) = NumberField.absMulHeight₁ α :=
  NumberField.absMulHeight₁_map Complex.ofRealHom α

private lemma two_mul_max_mul_max_ge_norm_sub (z w : ℂ) :
    ‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by
  have h1 : 1 ≤ max 1 ‖z‖ := le_max_left 1 _
  have h2 : 1 ≤ max 1 ‖w‖ := le_max_left 1 _
  have hz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 _
  have hw : ‖w‖ ≤ max 1 ‖w‖ := le_max_right 1 _
  calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ max 1 ‖z‖ * max 1 ‖w‖ + max 1 ‖z‖ * max 1 ‖w‖ := by nlinarith
    _ = 2 * max 1 ‖z‖ * max 1 ‖w‖ := by ring

private lemma multiset_prod_max_product {s t : Multiset ℂ} :
    ((s ×ˢ t).map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
      2 ^ (Multiset.card s * Multiset.card t) *
        (s.map fun z ↦ max 1 ‖z‖).prod ^ Multiset.card t *
        (t.map fun w ↦ max 1 ‖w‖).prod ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.prod_add, ih, Multiset.card_cons,
      Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, pow_add, mul_pow, pow_succ]
    have hhead : ((t.map (Prod.mk a)).map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
        2 ^ Multiset.card t * max 1 ‖a‖ ^ Multiset.card t * (t.map fun w ↦ max 1 ‖w‖).prod := by
      rw [Multiset.map_map,
        show (t.map ((fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖) ∘ Prod.mk a)) =
          t.map fun w ↦ (2 * max 1 ‖a‖) * max 1 ‖w‖ from rfl,
        Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_pow]
    rw [hhead]; ring

private lemma norm_resultant_mul_max_le_local {f g : ℂ[X]}
    (hfdeg : 1 ≤ f.natDegree) (hgdeg : 1 ≤ g.natDegree) {α β : ℂ}
    (hα : f.IsRoot α) (hβ : g.IsRoot β) :
    ‖f.resultant g‖ * max 1 ‖α‖ * max 1 ‖β‖ ≤
      2 ^ (f.natDegree * g.natDegree - 1) * f.mahlerMeasure ^ g.natDegree *
        g.mahlerMeasure ^ f.natDegree * ‖α - β‖ := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfdeg
  have hg : g ≠ 0 := by rintro rfl; simp at hgdeg
  have hfc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf)
  have hgc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
  let fm := C f.leadingCoeff⁻¹ * f
  let gm := C g.leadingCoeff⁻¹ * g
  have hfm : fm.Monic := by
    change (C f.leadingCoeff⁻¹ * f).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf
  have hgm : gm.Monic := by
    change (C g.leadingCoeff⁻¹ * g).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hg
  have hnorm_res : ‖f.resultant g‖ =
      ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq ↦ ‖pq.1 - pq.2‖).prod := by
    have hf_eq : f = C f.leadingCoeff * fm := by
      simp [fm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf)]
    have hg_eq : g = C g.leadingCoeff * gm := by
      simp [gm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg)]
    have hres : f.resultant g =
        f.leadingCoeff ^ g.natDegree * (g.leadingCoeff ^ f.natDegree * fm.resultant gm) := by
      conv_lhs => rw [hf_eq, hg_eq]
      rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf),
        natDegree_C_mul (leadingCoeff_ne_zero.mpr hg),
        resultant_C_mul_left, resultant_C_mul_right, natDegree_C_mul hfc, natDegree_C_mul hgc]
    rw [hres, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc,
      resultant_eq_prod_roots_sub fm gm hfm hgm (IsAlgClosed.splits fm) (IsAlgClosed.splits gm),
      roots_C_mul f hfc, roots_C_mul g hgc, Multiset.norm_prod_map]
  let rest := (f.roots ×ˢ g.roots).erase (α, β)
  have hcons : (α, β) ::ₘ rest = f.roots ×ˢ g.roots :=
    Multiset.cons_erase (Multiset.mem_product.mpr ⟨(mem_roots hf).mpr hα, (mem_roots hg).mpr hβ⟩)
  have hrest_le := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
    fun pq (_ : pq ∈ rest) ↦ two_mul_max_mul_max_ge_norm_sub pq.1 pq.2
  have hpow2 : (2 : ℝ) ^ (f.natDegree * g.natDegree) = 2 * 2 ^ (f.natDegree * g.natDegree - 1) := by
    have hmn : 1 ≤ f.natDegree * g.natDegree := Nat.mul_le_mul hfdeg hgdeg
    conv_lhs => rw [show f.natDegree * g.natDegree = (f.natDegree * g.natDegree - 1) + 1 by omega]
    rw [pow_succ']
  have hfull := multiset_prod_max_product (s := f.roots) (t := g.roots)
  rw [← hcons, Multiset.map_cons, Multiset.prod_cons,
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm,
    (IsAlgClosed.splits g).natDegree_eq_card_roots.symm, hpow2] at hfull
  have hrest_eq : max 1 ‖α‖ * max 1 ‖β‖ *
      (rest.map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
      2 ^ (f.natDegree * g.natDegree - 1) * (f.roots.map fun z ↦ max 1 ‖z‖).prod ^ g.natDegree *
        (g.roots.map fun w ↦ max 1 ‖w‖).prod ^ f.natDegree := by linarith
  rw [hnorm_res, ← hcons, Multiset.map_cons, Multiset.prod_cons]
  calc ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        (‖α - β‖ * (rest.map fun pq ↦ ‖pq.1 - pq.2‖).prod) * max 1 ‖α‖ * max 1 ‖β‖
      ≤ ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        (‖α - β‖ * (rest.map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod) *
        max 1 ‖α‖ * max 1 ‖β‖ := by gcongr
    _ = ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree * ‖α - β‖ *
        (max 1 ‖α‖ * max 1 ‖β‖ *
          (rest.map fun pq : ℂ × ℂ ↦ 2 * max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod) := by ring
    _ = _ := by
        rw [hrest_eq, f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
          g.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, mul_pow]; ring

private lemma norm_sub_ge_of_minpoly_ne_local {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hmin : minpoly ℚ α ≠ minpoly ℚ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        (TauCeti.mahlerMeasure α ^ (minpoly ℚ β).natDegree)⁻¹ *
        (TauCeti.mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ *
        max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖α - β‖ := by
  let Fα := TauCeti.primitiveMinpoly α
  let Fβ := TauCeti.primitiveMinpoly β
  let f : ℂ[X] := Fα.map (Int.castRingHom ℂ)
  let g : ℂ[X] := Fβ.map (Int.castRingHom ℂ)
  have hfdeg : f.natDegree = (minpoly ℚ α).natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), TauCeti.natDegree_primitiveMinpoly]
  have hgdeg : g.natDegree = (minpoly ℚ β).natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), TauCeti.natDegree_primitiveMinpoly]
  have hres_ge : 1 ≤ ‖f.resultant g‖ := by
    have hirrα := minpoly.irreducible hα.isIntegral
    have hndvd : ¬ minpoly ℚ α ∣ minpoly ℚ β := fun hdvd ↦
      hmin (eq_of_monic_of_associated (minpoly.monic hα.isIntegral) (minpoly.monic hβ.isIntegral)
        (hirrα.associated_of_dvd (minpoly.irreducible hβ.isIntegral) hdvd))
    have hlcα : (Fα.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos α).ne'
    have hlcβ : (Fβ.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos β).ne'
    have hresQ_ne : (Fα.map (Int.castRingHom ℚ)).resultant (Fβ.map (Int.castRingHom ℚ)) ≠ 0 := by
      rw [TauCeti.map_primitiveMinpoly hα, TauCeti.map_primitiveMinpoly hβ,
        natDegree_C_mul hlcα, natDegree_C_mul hlcβ, resultant_C_mul_left, resultant_C_mul_right]
      exact mul_ne_zero (pow_ne_zero _ hlcα) (mul_ne_zero (pow_ne_zero _ hlcβ)
        (resultant_ne_zero _ _ (hirrα.coprime_iff_not_dvd.mpr hndvd)))
    rw [resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
      (natDegree_map_eq_of_injective (RingHom.injective_int _) Fα)
      (natDegree_map_eq_of_injective (RingHom.injective_int _) Fβ)] at hresQ_ne
    have hresZ_ne : Fα.resultant Fβ ≠ 0 := fun h ↦ hresQ_ne (by simp [h])
    rw [show f.resultant g = ((Fα.resultant Fβ : ℤ) : ℂ) from
      resultant_map_of_natDegree_eq (Int.castRingHom ℂ)
        (natDegree_map_eq_of_injective (RingHom.injective_int _) Fα)
        (natDegree_map_eq_of_injective (RingHom.injective_int _) Fβ), Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hresZ_ne
  have hf_root : f.IsRoot α := by
    rw [IsRoot.def, ← eval₂_eq_eval_map]
    simpa [aeval_def] using TauCeti.aeval_primitiveMinpoly hα
  have hg_root : g.IsRoot β := by
    rw [IsRoot.def, ← eval₂_eq_eval_map]
    simpa [aeval_def] using TauCeti.aeval_primitiveMinpoly hβ
  have hmain := norm_resultant_mul_max_le_local
    (hfdeg ▸ minpoly.natDegree_pos hα.isIntegral) (hgdeg ▸ minpoly.natDegree_pos hβ.isIntegral)
    hf_root hg_root
  have hMα : 0 < TauCeti.mahlerMeasure α := zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure α)
  have hMβ : 0 < TauCeti.mahlerMeasure β := zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure β)
  let D : ℝ := (2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1) *
    TauCeti.mahlerMeasure α ^ (minpoly ℚ β).natDegree *
    TauCeti.mahlerMeasure β ^ (minpoly ℚ α).natDegree
  have hDpos : 0 < D := by positivity
  have hD_eq : 2 ^ (f.natDegree * g.natDegree - 1) * f.mahlerMeasure ^ g.natDegree *
      g.mahlerMeasure ^ f.natDegree = D := by
    dsimp [D, f, g]; rw [← TauCeti.mahlerMeasure_def α, ← TauCeti.mahlerMeasure_def β, hfdeg, hgdeg]
  have h1 : max 1 ‖α‖ * max 1 ‖β‖ ≤ D * ‖α - β‖ :=
    (by ring : max 1 ‖α‖ * max 1 ‖β‖ = 1 * max 1 ‖α‖ * max 1 ‖β‖).trans_le
      ((by gcongr : 1 * max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖f.resultant g‖ * max 1 ‖α‖ * max 1 ‖β‖).trans
        (hD_eq ▸ hmain))
  calc ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree - 1))⁻¹ *
        (TauCeti.mahlerMeasure α ^ (minpoly ℚ β).natDegree)⁻¹ *
        (TauCeti.mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ * max 1 ‖α‖ * max 1 ‖β‖
      = D⁻¹ * (max 1 ‖α‖ * max 1 ‖β‖) := by dsimp [D]; rw [mul_inv, mul_inv]; ring
    _ ≤ D⁻¹ * (D * ‖α - β‖) := by gcongr
    _ = ‖α - β‖ := inv_mul_cancel_left₀ hDpos.ne' _

private lemma norm_sub_ge_of_minpoly_eq_local {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hmin : minpoly ℚ α = minpoly ℚ β) (hne : α ≠ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * ((minpoly ℚ α).natDegree - 1)))⁻¹ *
        (TauCeti.mahlerMeasure α ^ (2 * (minpoly ℚ α).natDegree - 2))⁻¹ *
        max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖α - β‖ := by
  classical
  let Fα := TauCeti.primitiveMinpoly α
  let f : ℂ[X] := Fα.map (Int.castRingHom ℂ)
  let m := (minpoly ℚ α).natDegree
  have hfdeg : f.natDegree = m := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), TauCeti.natDegree_primitiveMinpoly]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hm_pos : 0 < m := minpoly.natDegree_pos hα.isIntegral
    rw [← hfdeg, h0, natDegree_zero] at hm_pos; omega
  have hα_root : α ∈ f.roots := (mem_roots hf_ne).mpr <| by
    rw [IsRoot.def, ← eval₂_eq_eval_map]; simpa [aeval_def] using TauCeti.aeval_primitiveMinpoly hα
  have hβ_root : β ∈ f.roots := (mem_roots hf_ne).mpr <| by
    have hβ_aeval : aeval β Fα = 0 := by
      have hmap := TauCeti.map_primitiveMinpoly hα
      have h1 : aeval β (Fα.map (Int.castRingHom ℚ)) = 0 := by
        rw [hmap, map_mul, hmin, minpoly.aeval ℚ β, mul_zero]
      have hhom : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      simpa [aeval_def, eval₂_map, hhom] using h1
    rw [IsRoot.def, ← eval₂_eq_eval_map]; simpa [aeval_def] using hβ_aeval
  have hβ_er : β ∈ f.roots.erase α := (Multiset.mem_erase_of_ne hne.symm).mpr hβ_root
  have hcard : Multiset.card f.roots = m := by
    rw [← hfdeg]; exact (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hm2 : 2 ≤ m := by
    have h1 : 0 < Multiset.card (f.roots.erase α) :=
      Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hβ_er
    have h2 := Multiset.card_erase_lt_of_mem hα_root
    omega
  have hdiscr_ge : 1 ≤ ‖f.discr‖ := by
    have hneZ : Fα.discr ≠ 0 := (TauCeti.irreducible_primitiveMinpoly hα).squarefree.discr_ne_zero
    rw [show f.discr = ((Fα.discr : ℤ) : ℂ) from
      Polynomial.discr_map_of_natDegree_eq (Int.castRingHom ℂ)
        (natDegree_map_eq_of_injective (RingHom.injective_int _) Fα), Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hneZ
  have hfc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf_ne)
  let fm : ℂ[X] := C f.leadingCoeff⁻¹ * f
  have hfm_monic : fm.Monic := by
    change (C f.leadingCoeff⁻¹ * f).Monic; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf_ne
  have hfm_roots : fm.roots = f.roots := roots_C_mul f hfc
  have hfm_deg : fm.natDegree = m := by rw [natDegree_C_mul hfc, hfdeg]
  have hfm_prod : fm = (f.roots.map fun w ↦ X - C w).prod := by
    rw [← hfm_roots]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfm_monic
      (IsAlgClosed.splits fm).natDegree_eq_card_roots.symm).symm
  have hdiscr_norm : ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * m - 2) *
      (f.roots.map fun w ↦ ((f.roots.erase w).map fun u ↦ ‖w - u‖).prod).prod := by
    have hf_eq : f = C f.leadingCoeff * fm := by
      simp [fm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf_ne)]
    have h1 : f.discr = f.leadingCoeff ^ (2 * m - 2) * fm.discr := by
      conv_lhs => rw [hf_eq]
      rw [TauCeti.discr_C_mul _ (leadingCoeff_ne_zero.mpr hf_ne), hfm_deg]
    have h2 := Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr f.roots
    rw [← hfm_prod] at h2
    have hnorm2 := congr_arg (‖·‖) h2
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Multiset.norm_prod_map] at hnorm2
    rw [h1, norm_mul, norm_pow, ← hnorm2]
  let P : ℂ → ℝ := fun w ↦ ((f.roots.erase w).map fun u ↦ ‖w - u‖).prod
  let Q : ℂ → ℝ := fun w ↦ ((f.roots.erase w).map fun u ↦ 2 * max 1 ‖w‖ * max 1 ‖u‖).prod
  have hP_nonneg : ∀ w, 0 ≤ P w := fun w ↦ Multiset.prod_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨u, _, rfl⟩; exact norm_nonneg _
  have hP_le_Q : ∀ w, P w ≤ Q w := fun w ↦ Multiset.prod_map_le_prod_map₀ _ _
    (fun _ _ ↦ norm_nonneg _) fun u _ ↦ two_mul_max_mul_max_ge_norm_sub w u
  have hPα_mul : P α * (2 * max 1 ‖α‖ * max 1 ‖β‖) ≤ ‖α - β‖ * Q α := by
    have hconsβ : β ::ₘ (f.roots.erase α).erase β = f.roots.erase α := Multiset.cons_erase hβ_er
    dsimp [P, Q]
    rw [← hconsβ, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have hle := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _)
      fun u (_ : u ∈ (f.roots.erase α).erase β) ↦ two_mul_max_mul_max_ge_norm_sub α u
    calc ‖α - β‖ * (((f.roots.erase α).erase β).map fun u ↦ ‖α - u‖).prod *
            (2 * max 1 ‖α‖ * max 1 ‖β‖)
        = ‖α - β‖ * (2 * max 1 ‖α‖ * max 1 ‖β‖) *
            (((f.roots.erase α).erase β).map fun u ↦ ‖α - u‖).prod := by ring
      _ ≤ ‖α - β‖ * (2 * max 1 ‖α‖ * max 1 ‖β‖) *
            (((f.roots.erase α).erase β).map fun u ↦ 2 * max 1 ‖α‖ * max 1 ‖u‖).prod := by gcongr
      _ = _ := by ring
  have hprod_le : (f.roots.map P).prod * (2 * max 1 ‖α‖ * max 1 ‖β‖) ≤
      ‖α - β‖ * (f.roots.map Q).prod := by
    have hconsα : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase hα_root
    rw [← hconsα, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have hrest := Multiset.prod_map_le_prod_map₀ (s := f.roots.erase α) _ _ (fun w _ ↦ hP_nonneg w)
      fun w _ ↦ hP_le_Q w
    calc P α * ((f.roots.erase α).map P).prod * (2 * max 1 ‖α‖ * max 1 ‖β‖)
        = (P α * (2 * max 1 ‖α‖ * max 1 ‖β‖)) * ((f.roots.erase α).map P).prod := by ring
      _ ≤ (‖α - β‖ * Q α) * ((f.roots.erase α).map Q).prod :=
          mul_le_mul hPα_mul hrest (Multiset.prod_nonneg fun x hx ↦ by
            rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩; exact hP_nonneg w)
            (mul_nonneg (norm_nonneg _) (le_trans (hP_nonneg α) (hP_le_Q α)))
      _ = _ := by ring
  have hQ_eval : (f.roots.map Q).prod =
      2 ^ (m * (m - 1)) * (f.roots.map fun w ↦ max 1 ‖w‖).prod ^ (2 * m - 2) := by
    have hQw : ∀ w ∈ f.roots, Q w = 2 ^ (m - 1) * max 1 ‖w‖ ^ (m - 2) *
        (f.roots.map fun u ↦ max 1 ‖u‖).prod := by
      intro w hw
      have hcons : w ::ₘ f.roots.erase w = f.roots := Multiset.cons_erase hw
      have hcard_er : Multiset.card (f.roots.erase w) = m - 1 := by
        rw [Multiset.card_erase_of_mem hw, hcard]; rfl
      have hmul : Q w = (2 * max 1 ‖w‖) ^ (m - 1) *
          ((f.roots.erase w).map fun u ↦ max 1 ‖u‖).prod := by
        dsimp [Q]
        rw [show ((f.roots.erase w).map fun u ↦ 2 * max 1 ‖w‖ * max 1 ‖u‖) =
            (f.roots.erase w).map fun u ↦ (2 * max 1 ‖w‖) * max 1 ‖u‖ from rfl,
          Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard_er]
      rw [hmul, mul_pow, show m - 1 = (m - 2) + 1 by omega, pow_succ]
      conv_rhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [Multiset.map_congr rfl hQw, Multiset.prod_map_mul, Multiset.prod_map_mul,
      Multiset.map_const', Multiset.prod_replicate, Multiset.map_const', Multiset.prod_replicate,
      hcard, ← pow_mul, mul_comm (m - 1) m,
      show (f.roots.map fun w ↦ max 1 ‖w‖ ^ (m - 2)).prod =
        (f.roots.map fun w ↦ max 1 ‖w‖).prod ^ (m - 2) by rw [Multiset.prod_map_pow],
      mul_assoc, ← pow_add, show m - 2 + m = 2 * m - 2 by omega]
  have hmain : max 1 ‖α‖ * max 1 ‖β‖ ≤
      2 ^ (m * (m - 1)) * TauCeti.mahlerMeasure α ^ (2 * m - 2) * ‖α - β‖ := by
    have h1 : 1 * (max 1 ‖α‖ * max 1 ‖β‖) ≤ ‖f.discr‖ * (2 * max 1 ‖α‖ * max 1 ‖β‖) := by
      have h2 : max 1 ‖α‖ * max 1 ‖β‖ ≤ 2 * max 1 ‖α‖ * max 1 ‖β‖ := by
        have : 0 ≤ max 1 ‖α‖ * max 1 ‖β‖ := by positivity
        linarith
      calc 1 * (max 1 ‖α‖ * max 1 ‖β‖) ≤ 1 * (2 * max 1 ‖α‖ * max 1 ‖β‖) := by linarith
        _ ≤ ‖f.discr‖ * (2 * max 1 ‖α‖ * max 1 ‖β‖) := by gcongr
    have h2 : ‖f.discr‖ * (2 * max 1 ‖α‖ * max 1 ‖β‖) ≤
        2 ^ (m * (m - 1)) * TauCeti.mahlerMeasure α ^ (2 * m - 2) * ‖α - β‖ := by
      rw [hdiscr_norm, mul_assoc]
      calc ‖f.leadingCoeff‖ ^ (2 * m - 2) *
            ((f.roots.map P).prod * (2 * max 1 ‖α‖ * max 1 ‖β‖))
          ≤ ‖f.leadingCoeff‖ ^ (2 * m - 2) * (‖α - β‖ * (f.roots.map Q).prod) := by gcongr
        _ = 2 ^ (m * (m - 1)) * (‖f.leadingCoeff‖ * (f.roots.map fun w ↦ max 1 ‖w‖).prod) ^
              (2 * m - 2) * ‖α - β‖ := by rw [hQ_eval, mul_pow]; ring
        _ = 2 ^ (m * (m - 1)) * TauCeti.mahlerMeasure α ^ (2 * m - 2) * ‖α - β‖ := by
            rw [← f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← TauCeti.mahlerMeasure_def α]
    linarith
  have hMα : 0 < TauCeti.mahlerMeasure α := zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure α)
  let D : ℝ := 2 ^ (m * (m - 1)) * TauCeti.mahlerMeasure α ^ (2 * m - 2)
  have hDpos : 0 < D := by positivity
  calc ((2 : ℝ) ^ (m * (m - 1)))⁻¹ * (TauCeti.mahlerMeasure α ^ (2 * m - 2))⁻¹ *
        max 1 ‖α‖ * max 1 ‖β‖
      = D⁻¹ * (max 1 ‖α‖ * max 1 ‖β‖) := by dsimp [D]; rw [mul_inv]; ring
    _ ≤ D⁻¹ * (D * ‖α - β‖) := by gcongr
    _ = ‖α - β‖ := inv_mul_cancel_left₀ hDpos.ne' _

private lemma max_le_mul_max (α β : ℂ) :
    max 1 (max ‖α‖ ‖β‖) ≤ max 1 ‖α‖ * max 1 ‖β‖ := by
  have hα1 : 1 ≤ max 1 ‖α‖ := le_max_left 1 ‖α‖
  have hβ1 : 1 ≤ max 1 ‖β‖ := le_max_left 1 ‖β‖
  refine max_le ?_ (max_le ?_ ?_)
  · simpa using mul_le_mul hα1 hβ1 zero_le_one (zero_le_one.trans hα1)
  · simpa using mul_le_mul (le_max_right 1 ‖α‖) hβ1 zero_le_one (zero_le_one.trans hα1)
  · simpa using mul_le_mul hα1 (le_max_right 1 ‖β‖) (norm_nonneg β) (zero_le_one.trans hα1)

/-! ### Part 1: Explicit Quantitative Liouville Height Bounds -/

/-- Explicit quantitative Liouville inequality in Mahler-measure form over `ℂ`: for any algebraic
$\alpha \in \mathbb{C}$ of degree $d = \deg \mu_{\mathbb{Q},\alpha}$ and any rational
$r \in \mathbb{Q}$ with $r \neq \alpha$,
$$2^{1 - d} M(\alpha)^{-1} \max(|p|, q)^{-d} \max(1, |\alpha|) \max(1, |r|) \le |\alpha - r|$$
where $r = p / q$ in lowest terms. -/
theorem liouville_explicit_mahlerHeight_lowerBound {α : ℂ} (hα : IsAlgebraic ℚ α)
    {r : ℚ} (hne : (r : ℂ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1))⁻¹ *
        (TauCeti.mahlerMeasure α)⁻¹ *
        ((max (r.num.natAbs : ℝ) (r.den : ℝ)) ^ (minpoly ℚ α).natDegree)⁻¹ *
        max 1 ‖α‖ * max 1 ‖(r : ℂ)‖ ≤ ‖α - (r : ℂ)‖ := by
  have hr : IsAlgebraic ℚ (r : ℂ) := isAlgebraic_algebraMap r
  have hsep := norm_sub_ge_of_minpoly_ne_local hα hr (minpoly_ne_ratCast_of_ne hne)
  rwa [natDegree_minpoly_ratCast_complex r, mul_one, pow_one,
    TauCeti.mahlerMeasure_ratCast r] at hsep

/-- Explicit quantitative Liouville inequality in absolute multiplicative Weil height form over
`ℂ`: for algebraic $\alpha \in \mathbb{C}$ of degree $d$ and $r \in \mathbb{Q}$ with $r \neq
\alpha$,
$$2^{1 - d} \bigl(H_{\mathrm{abs}}(\alpha) \max(|p|, q)\bigr)^{-d} \max(1, |\alpha|)
\max(1, |r|) \le |\alpha - r|.$$ -/
theorem liouville_explicit_absMulHeight₁_lowerBound {α : ℂ} (hα : IsAlgebraic ℚ α)
    {r : ℚ} (hne : (r : ℂ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1))⁻¹ *
        ((NumberField.absMulHeight₁ α * max (r.num.natAbs : ℝ) (r.den : ℝ)) ^
          (minpoly ℚ α).natDegree)⁻¹ *
        max 1 ‖α‖ * max 1 ‖(r : ℂ)‖ ≤ ‖α - (r : ℂ)‖ := by
  have h := liouville_explicit_mahlerHeight_lowerBound hα hne
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow α] at h
  convert h using 1; rw [mul_pow, mul_inv]; ring

/-- Cancelled-height denominator Liouville bound over `ℂ`: cancelling one factor of
$\max(1, |r|)$ from $\max(|p|, q) = q \max(1, |r|)$ yields
$$2^{1 - d} M(\alpha)^{-1} q^{-d} \max(1, |r|)^{-(d - 1)} \max(1, |\alpha|) \le |\alpha - r|.$$ -/
theorem liouville_explicit_den_tight_lowerBound {α : ℂ} (hα : IsAlgebraic ℚ α)
    {r : ℚ} (hne : (r : ℂ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1))⁻¹ *
        (TauCeti.mahlerMeasure α)⁻¹ *
        ((r.den : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ *
        ((max 1 ‖(r : ℂ)‖) ^ ((minpoly ℚ α).natDegree - 1))⁻¹ *
        max 1 ‖α‖ ≤ ‖α - (r : ℂ)‖ := by
  have h := liouville_explicit_mahlerHeight_lowerBound hα hne
  have hd : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.isIntegral
  have hr_pos : 0 < max 1 ‖(r : ℂ)‖ := zero_lt_one.trans_le (le_max_left 1 _)
  rw [max_num_den_eq_den_mul_max_norm r, mul_pow, mul_inv,
    show (max 1 ‖(r : ℂ)‖) ^ (minpoly ℚ α).natDegree =
      (max 1 ‖(r : ℂ)‖) ^ ((minpoly ℚ α).natDegree - 1) * max 1 ‖(r : ℂ)‖ by
        rw [← pow_succ, Nat.sub_add_cancel hd], mul_inv] at h
  exact (show _ = _ by field_simp [hr_pos.ne']).trans_le h

/-- Unconditional denominator-only Liouville lower bound over `ℂ` (requiring no restriction
$|\alpha - r| \le 1$): for algebraic $\alpha \in \mathbb{C}$ of degree $d$ and $r \in \mathbb{Q}$
with $r \neq \alpha$,
$$\bigl(2^{d - 1} M(\alpha) \max(1, |\alpha| + 1)^d q^d\bigr)^{-1} \le |\alpha - r|.$$ -/
theorem liouville_explicit_den_lowerBound {α : ℂ} (hα : IsAlgebraic ℚ α)
    {r : ℚ} (hne : (r : ℂ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1) *
        TauCeti.mahlerMeasure α *
        (max 1 (‖α‖ + 1)) ^ (minpoly ℚ α).natDegree *
        (r.den : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ ≤ ‖α - (r : ℂ)‖ := by
  set d := (minpoly ℚ α).natDegree
  have hM1 : 1 ≤ TauCeti.mahlerMeasure α := TauCeti.one_le_mahlerMeasure α
  have hden1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hA1 : (1 : ℝ) ≤ max 1 (‖α‖ + 1) := le_max_left 1 _
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
  by_cases hfar : 1 ≤ ‖α - (r : ℂ)‖
  · have hprod1 : 1 ≤ (2 : ℝ) ^ (d - 1) * TauCeti.mahlerMeasure α *
        (max 1 (‖α‖ + 1)) ^ d * (r.den : ℝ) ^ d :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2ge hM1) (one_le_pow₀ hA1))
        (one_le_pow₀ hden1)
    exact (inv_le_one_of_one_le₀ hprod1).trans hfar
  · push Not at hfar
    have hr_le : ‖(r : ℂ)‖ ≤ ‖α‖ + 1 := by
      have htri := norm_sub_le α (α - (r : ℂ)); rw [sub_sub_cancel] at htri; linarith
    have hnum_le : max (r.num.natAbs : ℝ) (r.den : ℝ) ≤ max 1 (‖α‖ + 1) * (r.den : ℝ) := by
      rw [max_num_den_eq_den_mul_max_norm r, mul_comm]
      exact mul_le_mul_of_nonneg_right (max_le_max_left 1 hr_le) (by positivity)
    have hpow_le : (max (r.num.natAbs : ℝ) (r.den : ℝ)) ^ d ≤
        (max 1 (‖α‖ + 1)) ^ d * (r.den : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnum_le d
    have hpos_num : 0 < (max (r.num.natAbs : ℝ) (r.den : ℝ)) ^ d :=
      pow_pos (lt_of_lt_of_le (by positivity) (le_max_right _ _)) d
    have hinv_le := inv_anti₀ hpos_num hpow_le
    have h1prod : 1 ≤ max 1 ‖α‖ * max 1 ‖(r : ℂ)‖ :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (le_max_left 1 _)
    have hstep : ((2 : ℝ) ^ (d - 1))⁻¹ * (TauCeti.mahlerMeasure α)⁻¹ *
        ((max 1 (‖α‖ + 1)) ^ d * (r.den : ℝ) ^ d)⁻¹ * 1 ≤
      ((2 : ℝ) ^ (d - 1))⁻¹ * (TauCeti.mahlerMeasure α)⁻¹ *
        ((max (r.num.natAbs : ℝ) (r.den : ℝ)) ^ d)⁻¹ * (max 1 ‖α‖ * max 1 ‖(r : ℂ)‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) h1prod zero_le_one
        (by positivity)
    calc ((2 : ℝ) ^ (d - 1) * TauCeti.mahlerMeasure α *
            (max 1 (‖α‖ + 1)) ^ d * (r.den : ℝ) ^ d)⁻¹
        = ((2 : ℝ) ^ (d - 1))⁻¹ * (TauCeti.mahlerMeasure α)⁻¹ *
            ((max 1 (‖α‖ + 1)) ^ d * (r.den : ℝ) ^ d)⁻¹ * 1 := by
          rw [mul_inv, mul_inv, mul_inv, mul_inv]; ring
      _ ≤ ((2 : ℝ) ^ (d - 1))⁻¹ * (TauCeti.mahlerMeasure α)⁻¹ *
            ((max (r.num.natAbs : ℝ) (r.den : ℝ)) ^ d)⁻¹ *
            max 1 ‖α‖ * max 1 ‖(r : ℂ)‖ := by linarith
      _ ≤ ‖α - (r : ℂ)‖ := liouville_explicit_mahlerHeight_lowerBound hα hne

/-- Real specialization of `liouville_explicit_mahlerHeight_lowerBound` for algebraic
$\alpha \in \mathbb{R}$ and rational $r \in \mathbb{Q}$ with $r \neq \alpha$. -/
theorem liouville_explicit_mahlerHeight_lowerBound_real {α : ℝ} (hα : IsAlgebraic ℚ α)
    {r : ℚ} (hne : (r : ℝ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1))⁻¹ *
        (TauCeti.mahlerMeasure α)⁻¹ *
        ((max (r.num.natAbs : ℝ) (r.den : ℝ)) ^ (minpoly ℚ α).natDegree)⁻¹ *
        max 1 |α| * max 1 |(r : ℝ)| ≤ |α - (r : ℝ)| := by
  have hneC : (r : ℂ) ≠ (α : ℂ) := fun h ↦ hne (Complex.ofReal_injective (by simpa using h))
  have h := liouville_explicit_mahlerHeight_lowerBound (isAlgebraic_ofReal_hb hα) hneC
  rw [minpoly_ofReal_hb α, mahlerMeasure_ofReal_hb α, Complex.norm_real, Complex.norm_ratCast,
    show (α : ℂ) - (r : ℂ) = ((α - (r : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real] at h
  simpa only [Real.norm_eq_abs] using h

/-- Real specialization of `liouville_explicit_den_lowerBound` for algebraic
$\alpha \in \mathbb{R}$ and rational $r \in \mathbb{Q}$ with $r \neq \alpha$. -/
theorem liouville_explicit_den_lowerBound_real {α : ℝ} (hα : IsAlgebraic ℚ α)
    {r : ℚ} (hne : (r : ℝ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1) *
        TauCeti.mahlerMeasure α *
        (max 1 (|α| + 1)) ^ (minpoly ℚ α).natDegree *
        (r.den : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ ≤ |α - (r : ℝ)| := by
  have hneC : (r : ℂ) ≠ (α : ℂ) := fun h ↦ hne (Complex.ofReal_injective (by simpa using h))
  have h := liouville_explicit_den_lowerBound (isAlgebraic_ofReal_hb hα) hneC
  rw [minpoly_ofReal_hb α, mahlerMeasure_ofReal_hb α, Complex.norm_real,
    show (α : ℂ) - (r : ℂ) = ((α - (r : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real] at h
  simpa only [Real.norm_eq_abs] using h

/-- Explicit Liouville lower bound for unreduced fractions $p / q$ with $p \in \mathbb{Z}$,
$q \in \mathbb{N}_{> 0}$, and $p / q \neq \alpha$:
$$\bigl(2^{d - 1} M(\alpha) \max(1, |\alpha| + 1)^d q^d\bigr)^{-1} \le |\alpha - p / q|.$$ -/
theorem liouville_explicit_intDiv_lowerBound_real {α : ℝ} (hα : IsAlgebraic ℚ α)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hne : (p : ℝ) / (q : ℝ) ≠ α) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1) *
        TauCeti.mahlerMeasure α *
        (max 1 (|α| + 1)) ^ (minpoly ℚ α).natDegree *
        (q : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ ≤ |α - (p : ℝ) / (q : ℝ)| := by
  set r : ℚ := Rat.divInt p (q : ℤ)
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r, Rat.divInt_eq_div]
  have hden_le : (r.den : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Int.le_of_dvd (Int.natCast_pos.mpr hq) (Rat.den_dvd p (q : ℤ))
  have hMpos : 0 < TauCeti.mahlerMeasure α := zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure α)
  have hApos : 0 < max 1 (|α| + 1) := zero_lt_one.trans_le (le_max_left 1 _)
  have hrpos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hle : ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1) * TauCeti.mahlerMeasure α *
        (max 1 (|α| + 1)) ^ (minpoly ℚ α).natDegree * (q : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ ≤
      ((2 : ℝ) ^ ((minpoly ℚ α).natDegree - 1) * TauCeti.mahlerMeasure α *
        (max 1 (|α| + 1)) ^ (minpoly ℚ α).natDegree * (r.den : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr)
  exact hle.trans (hr_cast ▸ liouville_explicit_den_lowerBound_real hα (hr_cast ▸ hne))

/-! ### Part 2: Unified Separation of Distinct Algebraic Numbers -/

/-- Unified Mahler-measure lower bound on $|\alpha - \beta|$ for arbitrary distinct algebraic
complex numbers $\alpha \neq \beta$ of degrees $m = \deg \mu_{\mathbb{Q},\alpha}$ and
$n = \deg \mu_{\mathbb{Q},\beta}$:
$$2^{-m n} m^{-(m + 2)/2} \bigl(M(\alpha)^n M(\beta)^m\bigr)^{-1} \max(1, |\alpha|, |\beta|)
\le |\alpha - \beta|.$$ -/
theorem algebraicDiff_liouvilleHeight_lowerBound {α β : ℂ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hne : α ≠ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        ((minpoly ℚ α).natDegree : ℝ) ^ (-((((minpoly ℚ α).natDegree : ℝ) + 2) / 2)) *
        (TauCeti.mahlerMeasure α ^ (minpoly ℚ β).natDegree *
          TauCeti.mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ *
        max 1 (max ‖α‖ ‖β‖) ≤ ‖α - β‖ := by
  let m := (minpoly ℚ α).natDegree
  let n := (minpoly ℚ β).natDegree
  have hmR1 : (1 : ℝ) ≤ m := by exact_mod_cast minpoly.natDegree_pos hα.isIntegral
  have hrpow0 : 0 ≤ (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrpow1 : (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hmR1 (by positivity))
  have hMα1 : 1 ≤ TauCeti.mahlerMeasure α := TauCeti.one_le_mahlerMeasure α
  have hMα0 : 0 < TauCeti.mahlerMeasure α := zero_lt_one.trans_le hMα1
  have hMβ0 : 0 < TauCeti.mahlerMeasure β := zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure β)
  by_cases hmin : minpoly ℚ α = minpoly ℚ β
  · have hnm : n = m := by dsimp [m, n]; rw [hmin]
    have hMβ : TauCeti.mahlerMeasure β = TauCeti.mahlerMeasure α :=
      TauCeti.mahlerMeasure_eq_of_minpoly_eq hmin.symm
    have h2 : ((2 : ℝ) ^ (m * n))⁻¹ ≤ ((2 : ℝ) ^ (m * (m - 1)))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by rw [hnm]; exact Nat.mul_le_mul_left m (Nat.sub_le m 1)))
    have hM : (TauCeti.mahlerMeasure α ^ n * TauCeti.mahlerMeasure β ^ m)⁻¹ ≤
        (TauCeti.mahlerMeasure α ^ (2 * m - 2))⁻¹ := by
      rw [hnm, hMβ, ← pow_add, show m + m = 2 * m by omega]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hMα1 (Nat.sub_le (2 * m) 2))
    have hc : ((2 : ℝ) ^ (m * n))⁻¹ * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) ≤
        ((2 : ℝ) ^ (m * (m - 1)))⁻¹ :=
      (mul_le_mul h2 hrpow1 hrpow0 (by positivity)).trans_eq (mul_one _)
    calc ((2 : ℝ) ^ (m * n))⁻¹ * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) *
          (TauCeti.mahlerMeasure α ^ n * TauCeti.mahlerMeasure β ^ m)⁻¹ * max 1 (max ‖α‖ ‖β‖)
        ≤ ((2 : ℝ) ^ (m * (m - 1)))⁻¹ * (TauCeti.mahlerMeasure α ^ (2 * m - 2))⁻¹ *
          (max 1 ‖α‖ * max 1 ‖β‖) :=
          mul_le_mul (mul_le_mul hc hM (by positivity) (by positivity))
            (max_le_mul_max α β) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (m * (m - 1)))⁻¹ * (TauCeti.mahlerMeasure α ^ (2 * m - 2))⁻¹ *
          max 1 ‖α‖ * max 1 ‖β‖ := by ring
      _ ≤ ‖α - β‖ := norm_sub_ge_of_minpoly_eq_local hα hmin hne
  · have h2 : ((2 : ℝ) ^ (m * n))⁻¹ ≤ ((2 : ℝ) ^ (m * n - 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le (m * n) 1))
    have hc : ((2 : ℝ) ^ (m * n))⁻¹ * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) ≤
        ((2 : ℝ) ^ (m * n - 1))⁻¹ :=
      (mul_le_mul h2 hrpow1 hrpow0 (by positivity)).trans_eq (mul_one _)
    calc ((2 : ℝ) ^ (m * n))⁻¹ * (m : ℝ) ^ (-(((m : ℝ) + 2) / 2)) *
          (TauCeti.mahlerMeasure α ^ n * TauCeti.mahlerMeasure β ^ m)⁻¹ * max 1 (max ‖α‖ ‖β‖)
        ≤ ((2 : ℝ) ^ (m * n - 1))⁻¹ *
          (TauCeti.mahlerMeasure α ^ n * TauCeti.mahlerMeasure β ^ m)⁻¹ *
          (max 1 ‖α‖ * max 1 ‖β‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
            (max_le_mul_max α β) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (m * n - 1))⁻¹ * (TauCeti.mahlerMeasure α ^ n)⁻¹ *
          (TauCeti.mahlerMeasure β ^ m)⁻¹ * max 1 ‖α‖ * max 1 ‖β‖ := by rw [mul_inv]; ring
      _ ≤ ‖α - β‖ := norm_sub_ge_of_minpoly_ne_local hα hβ hmin

/-- Unified absolute multiplicative height lower bound on $|\alpha - \beta|$ for arbitrary
distinct algebraic complex numbers $\alpha \neq \beta$. -/
theorem algebraicDiff_liouvilleHeight_lowerBound_absMulHeight₁ {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hne : α ≠ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        ((minpoly ℚ α).natDegree : ℝ) ^ (-((((minpoly ℚ α).natDegree : ℝ) + 2) / 2)) *
        ((NumberField.absMulHeight₁ α * NumberField.absMulHeight₁ β) ^
          ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        max 1 (max ‖α‖ ‖β‖) ≤ ‖α - β‖ := by
  have h := algebraicDiff_liouvilleHeight_lowerBound hα hβ hne
  have heq : TauCeti.mahlerMeasure α ^ (minpoly ℚ β).natDegree *
        TauCeti.mahlerMeasure β ^ (minpoly ℚ α).natDegree =
      (NumberField.absMulHeight₁ α * NumberField.absMulHeight₁ β) ^
        ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree) := by
    rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow α, TauCeti.mahlerMeasure_eq_absMulHeight₁_pow β,
      ← pow_mul, ← pow_mul, mul_comm (minpoly ℚ β).natDegree (minpoly ℚ α).natDegree, mul_pow]
  rwa [heq] at h

/-- Real specialization of `algebraicDiff_liouvilleHeight_lowerBound` in Mahler-measure form
for distinct algebraic real numbers $\alpha \neq \beta$. -/
theorem algebraicDiff_liouvilleHeight_lowerBound_real {α β : ℝ} (hα : IsAlgebraic ℚ α)
    (hβ : IsAlgebraic ℚ β) (hne : α ≠ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        ((minpoly ℚ α).natDegree : ℝ) ^ (-((((minpoly ℚ α).natDegree : ℝ) + 2) / 2)) *
        (TauCeti.mahlerMeasure α ^ (minpoly ℚ β).natDegree *
          TauCeti.mahlerMeasure β ^ (minpoly ℚ α).natDegree)⁻¹ *
        max 1 (max |α| |β|) ≤ |α - β| := by
  have hneC : (α : ℂ) ≠ (β : ℂ) := fun h ↦ hne (Complex.ofReal_injective h)
  have h := algebraicDiff_liouvilleHeight_lowerBound
    (isAlgebraic_ofReal_hb hα) (isAlgebraic_ofReal_hb hβ) hneC
  rw [minpoly_ofReal_hb α, minpoly_ofReal_hb β, mahlerMeasure_ofReal_hb α,
    mahlerMeasure_ofReal_hb β, Complex.norm_real, Complex.norm_real,
    show (α : ℂ) - (β : ℂ) = ((α - β : ℝ) : ℂ) by push_cast; ring, Complex.norm_real] at h
  simpa only [Real.norm_eq_abs] using h

/-- Real specialization of `algebraicDiff_liouvilleHeight_lowerBound_absMulHeight₁` for
distinct algebraic real numbers $\alpha \neq \beta$. -/
theorem algebraicDiff_liouvilleHeight_lowerBound_absMulHeight₁_real {α β : ℝ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hne : α ≠ β) :
    ((2 : ℝ) ^ ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        ((minpoly ℚ α).natDegree : ℝ) ^ (-((((minpoly ℚ α).natDegree : ℝ) + 2) / 2)) *
        ((NumberField.absMulHeight₁ α * NumberField.absMulHeight₁ β) ^
          ((minpoly ℚ α).natDegree * (minpoly ℚ β).natDegree))⁻¹ *
        max 1 (max |α| |β|) ≤ |α - β| := by
  have hneC : (α : ℂ) ≠ (β : ℂ) := fun h ↦ hne (Complex.ofReal_injective h)
  have h := algebraicDiff_liouvilleHeight_lowerBound_absMulHeight₁
    (isAlgebraic_ofReal_hb hα) (isAlgebraic_ofReal_hb hβ) hneC
  rw [minpoly_ofReal_hb α, minpoly_ofReal_hb β, absMulHeight₁_ofReal_hb α,
    absMulHeight₁_ofReal_hb β, Complex.norm_real, Complex.norm_real,
    show (α : ℂ) - (β : ℂ) = ((α - β : ℝ) : ℂ) by push_cast; ring, Complex.norm_real] at h
  simpa only [Real.norm_eq_abs] using h

/-! ### Part 3: Non-Degenerate Positive Witness -/

/-- Non-degenerate positive witness for `liouville_explicit_den_lowerBound_real` at the
irrational quadratic algebraic number `√2` and rational approximation `3 / 2`. -/
theorem liouville_explicit_sqrtTwo_witness :
    0 < ((2 : ℝ) ^ ((minpoly ℚ (Real.sqrt 2)).natDegree - 1) *
        TauCeti.mahlerMeasure (Real.sqrt 2) *
        (max 1 (|Real.sqrt 2| + 1)) ^ (minpoly ℚ (Real.sqrt 2)).natDegree *
        (((3 / 2 : ℚ).den : ℝ)) ^ (minpoly ℚ (Real.sqrt 2)).natDegree)⁻¹ ∧
      ((2 : ℝ) ^ ((minpoly ℚ (Real.sqrt 2)).natDegree - 1) *
        TauCeti.mahlerMeasure (Real.sqrt 2) *
        (max 1 (|Real.sqrt 2| + 1)) ^ (minpoly ℚ (Real.sqrt 2)).natDegree *
        (((3 / 2 : ℚ).den : ℝ)) ^ (minpoly ℚ (Real.sqrt 2)).natDegree)⁻¹ ≤
      |Real.sqrt 2 - ((3 / 2 : ℚ) : ℝ)| := by
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine ⟨X ^ 2 - C 2, ?_, ?_⟩
    · intro h
      have := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h
      simp at this
    · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : ((3 / 2 : ℚ) : ℝ) ≠ Real.sqrt 2 := by
    intro h
    have hsq : (((3 / 2 : ℚ) : ℝ)) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hMpos : 0 < TauCeti.mahlerMeasure (Real.sqrt 2) :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure _)
  have hApos : 0 < max 1 (|Real.sqrt 2| + 1) := zero_lt_one.trans_le (le_max_left 1 _)
  have hden_pos : (0 : ℝ) < ((3 / 2 : ℚ).den : ℝ) := Nat.cast_pos.mpr (3 / 2 : ℚ).pos
  exact ⟨by positivity, liouville_explicit_den_lowerBound_real hsqrt_alg hne⟩

end NumberTheory.MahlerLiouvilleMethod

end
