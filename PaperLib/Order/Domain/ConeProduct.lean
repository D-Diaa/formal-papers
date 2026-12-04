module

public import PaperLib.Order.Domain.PositiveCone
public import Mathlib.CategoryTheory.Limits.Shapes.Products

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Bounds.OrderIso

/-!
# Linear Map Cones, Binary and Small Products, and Separate $\omega$-Continuity

This module develops the structural theory of $\omega$-complete positive cones beyond the basic
definitions: $\omega$-continuity of inverses of bijective linear $\omega$-continuous maps,
$\omega$-continuity of addition, scalar multiplication, and monotone cone differences, automatic
norm-boundedness of cone-linear maps (`Order.IsConeLinear.isConeBounded_unitBall`), the positive
cone structure on `Order.ConeLinearMap P Q` and `Order.ConeDual P`, operator norm bounds for
isomorphisms (`Order.PositiveConeCat.coneNorm_iso_eq_one`), unique transport of positive cone
structures along bijections (`Order.existsUnique_positiveCone_of_equiv`), binary products
(`Order.ConeProd`), separate $\omega$-continuity (`Order.isOmegaContinuous_of_separate`), and
small $\ell^\infty$-type products (`Order.ConePi`) witnessing `CategoryTheory.Limits.HasProducts`
in `Order.PositiveConeCat`.

All declarations are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped NNReal

namespace Order

open PositiveCone

universe u v w

/-! ### 1. Continuity of Inverses, Operations, and Monotone Cone Differences -/

section ContinuityOperations

/-- The inverse of a bijective cone-linear map is cone-linear. -/
theorem isConeLinear_inv_of_bijective {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] {f : P → Q} (hf : IsConeLinear f) (e : P ≃ Q)
    (he : ∀ x : P, e x = f x) : IsConeLinear e.symm := by
  rw [isConeLinear_iff] at hf ⊢
  refine ⟨fun y₁ y₂ ↦ e.injective ?_, fun a y ↦ e.injective ?_⟩
  · rw [e.apply_symm_apply, he, hf.1, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
  · rw [e.apply_symm_apply, he, hf.2, ← he, e.apply_symm_apply]

/-- The inverse of a bijective $\omega$-continuous cone-linear map is $\omega$-continuous. -/
theorem isOmegaContinuous_inv_of_bijective {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] {f : P → Q} (hf : IsConeLinear f)
    (hfc : IsOmegaContinuous f) (e : P ≃ Q) (he : ∀ x : P, e x = f x) :
    IsOmegaContinuous e.symm := by
  have hlin : IsConeLinear e.symm := isConeLinear_inv_of_bijective hf e he
  rw [isOmegaContinuous_cone_iff]
  refine ⟨hlin.mono, fun v hv _ s hs ↦ ?_⟩
  let u : ℕ → P := e.symm ∘ v
  have hu : Monotone u := fun _ _ hmn ↦ hlin.mono (hv hmn)
  have hbdd : IsConeBounded (Set.range u) := IsOrderBounded.isConeBounded
    (isOrderBounded_iff.mpr ⟨e.symm s, by rintro _ ⟨n, rfl⟩; exact hlin.mono (hs.1 ⟨n, rfl⟩)⟩)
  let x : P := coneSup u hu hbdd
  have hx : IsLUB (Set.range u) x := isLUB_coneSup u hu hbdd
  have hfx_lub : IsLUB (Set.range (f ∘ u)) (f x) :=
    (isOmegaContinuous_cone_iff.mp hfc).2 u hu hbdd x hx
  have hfu_eq : f ∘ u = v := funext fun n ↦ by
    change f (e.symm (v n)) = v n; rw [← he, e.apply_symm_apply]
  rw [hfu_eq] at hfx_lub
  have hx_eq : x = e.symm s := e.injective (by rw [he, hfx_lub.unique hs, e.apply_symm_apply])
  simpa [u, hx_eq] using hx

/-- The inverse of a bijective `Order.ConeLinearMap` as an `Order.ConeLinearMap`. -/
@[expose]
noncomputable def ConeLinearMap.symm {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : ConeLinearMap P Q) (e : P ≃ Q)
    (he : ∀ x : P, e x = f x) : ConeLinearMap Q P where
  toFun := e.symm
  map_add' := (isConeLinear_iff.mp (isConeLinear_inv_of_bijective f.isConeLinear e he)).1
  map_smul' := (isConeLinear_iff.mp (isConeLinear_inv_of_bijective f.isConeLinear e he)).2
  omegaContinuous' := isOmegaContinuous_inv_of_bijective f.isConeLinear f.omegaContinuous e he

/-- Evaluation of `Order.ConeLinearMap.symm`. -/
@[simp] theorem ConeLinearMap.symm_apply {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : ConeLinearMap P Q) (e : P ≃ Q)
    (he : ∀ x : P, e x = f x) (y : Q) : f.symm e he y = e.symm y := rfl

/-- Applying `f` after `f.symm e he` yields the identity. -/
theorem ConeLinearMap.apply_symm_apply {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : ConeLinearMap P Q) (e : P ≃ Q)
    (he : ∀ x : P, e x = f x) (y : Q) : f (f.symm e he y) = y := by
  change f (e.symm y) = y; rw [← he, e.apply_symm_apply]

/-- Applying `f.symm e he` after `f` yields the identity. -/
theorem ConeLinearMap.symm_apply_apply {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : ConeLinearMap P Q) (e : P ≃ Q)
    (he : ∀ x : P, e x = f x) (x : P) : f.symm e he (f x) = x := by
  change e.symm (f x) = x; rw [← he, e.symm_apply_apply]

private theorem isLUB_range_prod_iff {α : Type*} {β : Type*} [Preorder α] [Preorder β]
    {u : ℕ → α × β} {p : α × β} :
    IsLUB (Set.range u) p ↔
      IsLUB (Set.range fun n ↦ (u n).1) p.1 ∧ IsLUB (Set.range fun n ↦ (u n).2) p.2 := by
  rw [isLUB_prod, ← Set.range_comp, ← Set.range_comp]; rfl

/-- Addition `P × P → P` on a positive cone is $\omega$-continuous with respect to the standard
product partial order on `P × P`. -/
theorem isOmegaContinuous_add_prod (P : Type u) [PositiveCone P] :
    IsOmegaContinuous (fun p : P × P ↦ p.1 + p.2) := by
  rw [isOmegaContinuous_iff_isLUB]
  intro u p hu hp
  obtain ⟨h1, h2⟩ := isLUB_range_prod_iff.mp hp
  refine ⟨by rintro _ ⟨n, rfl⟩; exact Precone.add_le_add (h1.1 ⟨n, rfl⟩) (h2.1 ⟨n, rfl⟩),
    fun z hz ↦ ?_⟩
  have hupper : ∀ n, (u n).1 + (u n).2 ≤ z := fun n ↦ hz ⟨n, rfl⟩
  have hp1_le : p.1 ≤ z :=
    h1.2 (by rintro _ ⟨k, rfl⟩; exact (Precone.le_add_right _ _).trans (hupper k))
  have hle_diff : ∀ m, (u m).2 ≤ Precone.coneSub z p.1 hp1_le := fun m ↦ by
    have hm_ub : (u m).2 ≤ z := (Precone.le_add_left _ _).trans (hupper m)
    have hp1_sub : p.1 ≤ Precone.coneSub z (u m).2 hm_ub := h1.2 fun _ ⟨n, hn⟩ ↦ hn ▸ by
      have hmn : (u n).1 + (u m).2 ≤ Precone.coneSub z (u m).2 hm_ub + (u m).2 := by
        rw [Precone.coneSub_add_cancel]
        rcases le_total m n with hle | hle
        · exact (Precone.add_le_add le_rfl (hu hle).2).trans (hupper n)
        · exact (Precone.add_le_add (hu hle).1 le_rfl).trans (hupper m)
      rcases (Precone.le_iff_exists_add _ _).mp hmn with ⟨d, hd⟩
      refine (Precone.le_iff_exists_add _ _).mpr ⟨d, Precone.add_right_cancel (c := (u m).2) ?_⟩
      calc Precone.coneSub z (u m).2 hm_ub + (u m).2 = (u n).1 + (u m).2 + d := hd
        _ = (u n).1 + d + (u m).2 := by abel
    have hp1_add : p.1 + (u m).2 ≤ p.1 + Precone.coneSub z p.1 hp1_le := by
      rw [Precone.add_coneSub_cancel]
      exact (Precone.add_le_add hp1_sub (le_rfl : (u m).2 ≤ (u m).2)).trans_eq
        (Precone.coneSub_add_cancel z (u m).2 hm_ub)
    rcases (Precone.le_iff_exists_add _ _).mp hp1_add with ⟨d, hd⟩
    exact (Precone.le_iff_exists_add _ _).mpr
      ⟨d, Precone.add_left_cancel (a := p.1) (by simpa [add_assoc] using hd)⟩
  have hp2_le : p.2 ≤ Precone.coneSub z p.1 hp1_le :=
    h2.2 (by rintro _ ⟨m, rfl⟩; exact hle_diff m)
  simpa [Precone.add_coneSub_cancel] using Precone.add_le_add (le_rfl : p.1 ≤ p.1) hp2_le

/-- Scalar multiplication `ℝ≥0 × P → P` on a positive cone is $\omega$-continuous with respect to
the standard product partial order on `ℝ≥0 × P`. -/
theorem isOmegaContinuous_smul_prod (P : Type u) [PositiveCone P] :
    IsOmegaContinuous (fun p : ℝ≥0 × P ↦ p.1 • p.2) := by
  rw [isOmegaContinuous_iff_isLUB]
  intro u p hu hp
  obtain ⟨h1, h2⟩ := isLUB_range_prod_iff.mp hp
  refine ⟨by rintro _ ⟨n, rfl⟩; exact Precone.smul_le_smul (h1.1 ⟨n, rfl⟩) (h2.1 ⟨n, rfl⟩),
    fun z hz ↦ ?_⟩
  by_cases hp1 : p.1 = 0
  · simp [hp1]
  · have ha_le : ∀ n, (u n).1 • p.2 ≤ z := fun n ↦ by
      by_cases hun : (u n).1 = 0
      · simp [hun]
      · have hp2_le : p.2 ≤ ((u n).1)⁻¹ • z := h2.2 fun _ ⟨m, hm⟩ ↦ hm ▸ by
          have hnm : (u n).1 • (u m).2 ≤ z := by
            rcases le_total n m with hle | hle
            · exact (Precone.smul_le_smul (hu hle).1 le_rfl).trans (hz ⟨m, rfl⟩)
            · exact (Precone.smul_le_smul le_rfl (hu hle).2).trans (hz ⟨n, rfl⟩)
          simpa [smul_smul, inv_mul_cancel₀ hun] using
            Precone.smul_le_smul_left (a := ((u n).1)⁻¹) hnm
        simpa [smul_smul, mul_inv_cancel₀ hun] using Precone.smul_le_smul_left (a := (u n).1) hp2_le
    let v : ℕ → P := fun n ↦ (u n).1 • p.2
    have hv_mono : Monotone v := fun _ _ hmn ↦ Precone.smul_le_smul (hu hmn).1 le_rfl
    have hv_bdd : IsConeBounded (Set.range v) := IsOrderBounded.isConeBounded
      (isOrderBounded_iff.mpr ⟨z, by rintro _ ⟨n, rfl⟩; exact ha_le n⟩)
    let s : P := coneSup v hv_mono hv_bdd
    have hs_lub : IsLUB (Set.range v) s := isLUB_coneSup v hv_mono hv_bdd
    have hsp : s ≤ p.1 • p.2 :=
      hs_lub.2 (by rintro _ ⟨n, rfl⟩; exact Precone.smul_le_smul (h1.1 ⟨n, rfl⟩) le_rfl)
    let d : P := Precone.coneSub (p.1 • p.2) s hsp
    have hd_zero : d = 0 := by
      rw [← coneNorm_eq_zero_iff]
      refine le_antisymm ?_ zero_le
      by_cases hp2 : p.2 = 0
      · have h0 : p.1 • p.2 = 0 := by simp [hp2]
        have hs0 : s = 0 := le_antisymm (by simpa [h0] using hsp) (Precone.zero_le s)
        simp [d, h0, hs0]
      · have hp2_pos : 0 < coneNorm p.2 := coneNorm_pos_iff.mpr hp2
        by_contra! hd_pos
        have hle_p1 : coneNorm d / coneNorm p.2 ≤ p.1 := NNReal.div_le_of_le_mul <| by
          simpa [coneNorm_smul] using coneNorm_mono (Precone.coneSub_le hsp)
        have hlt : p.1 - coneNorm d / coneNorm p.2 < p.1 := by
          have : (0 : ℝ) < (coneNorm d / coneNorm p.2 : ℝ≥0) := div_pos hd_pos hp2_pos
          rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle_p1]; linarith
        have hnot_ub : ¬ (p.1 - coneNorm d / coneNorm p.2 ∈
            upperBounds (Set.range fun n ↦ (u n).1)) := fun hub ↦ hlt.not_ge (h1.2 hub)
        rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
        rcases hnot_ub with ⟨_, ⟨n, rfl⟩, hn_gt⟩
        have hsum_le : v n + d ≤ v n + (p.1 - (u n).1) • p.2 := by
          have hadd : v n + (p.1 - (u n).1) • p.2 = s + d := by
            rw [← add_smul, add_tsub_cancel_of_le (h1.1 ⟨n, rfl⟩), Precone.add_coneSub_cancel]
          rw [hadd]; exact Precone.add_le_add (hs_lub.1 ⟨n, rfl⟩) le_rfl
        rcases (Precone.le_iff_exists_add _ _).mp hsum_le with ⟨c, hc⟩
        have hd_le_rem : d ≤ (p.1 - (u n).1) • p.2 :=
          (Precone.le_iff_exists_add _ _).mpr
            ⟨c, Precone.add_left_cancel (by simpa [add_assoc] using hc)⟩
        have hnorm_d : coneNorm d ≤ (p.1 - (u n).1) * coneNorm p.2 := by
          simpa [coneNorm_smul] using coneNorm_mono hd_le_rem
        have hsub_lt : p.1 - (u n).1 < coneNorm d / coneNorm p.2 := by
          dsimp only at hn_gt
          rw [← NNReal.coe_lt_coe, NNReal.coe_sub (h1.1 ⟨n, rfl⟩)]
          rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle_p1] at hn_gt; linarith
        have hmul_lt : (p.1 - (u n).1) * coneNorm p.2 < coneNorm d := by
          simpa [div_mul_cancel₀ _ hp2_pos.ne'] using mul_lt_mul_of_pos_right hsub_lt hp2_pos
        exact (hnorm_d.trans_lt hmul_lt).false
    have hps : p.1 • p.2 = s := by
      have hc := (Precone.add_coneSub_cancel (p.1 • p.2) s hsp).symm
      change p.1 • p.2 = s + d at hc; rw [hc, hd_zero, add_zero]
    rw [hps]; exact coneSup_le hv_mono hv_bdd ha_le

/-- Pairing two $\omega$-continuous maps into a product preorder is $\omega$-continuous. -/
theorem isOmegaContinuous_prod_mk {α : Type*} {P : Type u} {Q : Type v}
    [Preorder α] [Preorder P] [Preorder Q] {f : α → P} {g : α → Q}
    (hf : IsOmegaContinuous f) (hg : IsOmegaContinuous g) :
    IsOmegaContinuous (fun x ↦ (f x, g x)) := by
  rw [isOmegaContinuous_iff]
  intro u x hu
  exact ⟨fun _ _ hmn ↦ ⟨hf.monotone (hu.monotone hmn), hg.monotone (hu.monotone hmn)⟩,
    isLUB_range_prod_iff.mpr ⟨(hf hu).2, (hg hu).2⟩⟩

/-- Pointwise sum of two $\omega$-continuous maps into a positive cone is $\omega$-continuous. -/
theorem IsOmegaContinuous.add {α : Type*} {Q : Type v} [Preorder α] [PositiveCone Q]
    {f g : α → Q} (hf : IsOmegaContinuous f) (hg : IsOmegaContinuous g) :
    IsOmegaContinuous (fun x ↦ f x + g x) :=
  (isOmegaContinuous_add_prod Q).comp (isOmegaContinuous_prod_mk hf hg)

/-- Pointwise scalar multiple of two $\omega$-continuous maps into `ℝ≥0` and a positive cone is
$\omega$-continuous. -/
theorem IsOmegaContinuous.smul_of_isOmegaContinuous {α : Type*} {Q : Type v}
    [Preorder α] [PositiveCone Q] {a : α → ℝ≥0} {f : α → Q}
    (ha : IsOmegaContinuous a) (hf : IsOmegaContinuous f) :
    IsOmegaContinuous (fun x ↦ a x • f x) :=
  (isOmegaContinuous_smul_prod Q).comp (isOmegaContinuous_prod_mk ha hf)

/-- Scaling an $\omega$-continuous map into a positive cone by a constant `a : ℝ≥0` is
$\omega$-continuous. -/
theorem IsOmegaContinuous.const_smul {α : Type*} {Q : Type v} [Preorder α] [PositiveCone Q]
    (a : ℝ≥0) {f : α → Q} (hf : IsOmegaContinuous f) :
    IsOmegaContinuous (fun x ↦ a • f x) :=
  (isOmegaContinuous_const a).smul_of_isOmegaContinuous hf

/-- Monotone cone difference `x ↦ g x - f x` on an $\omega$-closed subset `A ⊆ P` is
$\omega$-continuous whenever `f` is monotone and `g` is $\omega$-continuous. -/
theorem isOmegaContinuous_coneSub_on {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]
    {A : Set P} (hA : IsOmegaClosed A) {f g : A → Q} (hf : Monotone f)
    (hg : IsOmegaContinuous g) (hle : ∀ x : A, f x ≤ g x)
    (hmono : Monotone (fun x : A ↦ Precone.coneSub (g x) (f x) (hle x))) :
    IsOmegaContinuous (fun x : A ↦ Precone.coneSub (g x) (f x) (hle x)) := by
  rw [isOmegaContinuous_omegaClosed_iff hA]
  refine ⟨hmono, fun u hu hbdd s hs hlu ↦ ?_⟩
  let d : A → Q := fun x ↦ Precone.coneSub (g x) (f x) (hle x)
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hmono (by change (u n : P) ≤ s; exact hlu.1 ⟨n, rfl⟩),
    fun w hw ↦ ?_⟩
  have hgu_lub : IsLUB (Set.range (g ∘ u)) (g ⟨s, hs⟩) :=
    ((isOmegaContinuous_omegaClosed_iff hA).mp hg).2 u hu hbdd s hs hlu
  have hdu_mono : Monotone (d ∘ u) := fun _ _ hmn ↦ hmono (hu hmn)
  have hdu_bdd : IsConeBounded (Set.range (d ∘ u)) := IsOrderBounded.isConeBounded
    (isOrderBounded_iff.mpr ⟨w, by rintro _ ⟨n, rfl⟩; exact hw ⟨n, rfl⟩⟩)
  let t : Q := coneSup (d ∘ u) hdu_mono hdu_bdd
  have hadd_lub : IsLUB (Set.range fun n ↦ f ⟨s, hs⟩ + d (u n)) (f ⟨s, hs⟩ + t) :=
    isOmegaContinuous_iff_isLUB.mp
      ((isOmegaContinuous_const (f ⟨s, hs⟩)).add IsOmegaContinuous.id)
      hdu_mono (isLUB_coneSup _ hdu_mono hdu_bdd)
  have hgs_le : g ⟨s, hs⟩ ≤ f ⟨s, hs⟩ + t := hgu_lub.2 fun _ ⟨n, hn⟩ ↦ hn ▸ by
    have h1 : f (u n) ≤ f ⟨s, hs⟩ := hf (by change (u n : P) ≤ s; exact hlu.1 ⟨n, rfl⟩)
    calc g (u n) = f (u n) + d (u n) :=
          (Precone.add_coneSub_cancel (g (u n)) (f (u n)) (hle (u n))).symm
      _ ≤ f ⟨s, hs⟩ + d (u n) := Precone.add_le_add h1 le_rfl
      _ ≤ f ⟨s, hs⟩ + t := hadd_lub.1 ⟨n, rfl⟩
  have hd_add_le : f ⟨s, hs⟩ + d ⟨s, hs⟩ ≤ f ⟨s, hs⟩ + t := by
    simpa [d, Precone.add_coneSub_cancel] using hgs_le
  rcases (Precone.le_iff_exists_add _ _).mp hd_add_le with ⟨c, hc⟩
  exact ((Precone.le_iff_exists_add _ _).mpr
    ⟨c, Precone.add_left_cancel (by simpa [add_assoc] using hc)⟩).trans
    (coneSup_le hdu_mono hdu_bdd fun n ↦ hw ⟨n, rfl⟩)

/-- Monotone cone difference `x ↦ g x - f x` on a positive cone `P` is $\omega$-continuous
whenever `f` is monotone and `g` is $\omega$-continuous. -/
theorem isOmegaContinuous_coneSub {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]
    {f g : P → Q} (hf : Monotone f) (hg : IsOmegaContinuous g) (hle : ∀ x : P, f x ≤ g x)
    (hmono : Monotone (fun x : P ↦ Precone.coneSub (g x) (f x) (hle x))) :
    IsOmegaContinuous (fun x : P ↦ Precone.coneSub (g x) (f x) (hle x)) := by
  let U : Set P := Set.univ
  have hg' : IsOmegaContinuous (fun x : U ↦ g x.1) := by
    rw [isOmegaContinuous_omegaClosed_iff (isOmegaClosed_univ P)]
    exact ⟨fun _ _ hxy ↦ hg.monotone hxy, fun u hu hbdd s _ hlu ↦
      (isOmegaContinuous_cone_iff.mp hg).2 (Subtype.val ∘ u) (fun _ _ h ↦ hu h) hbdd s hlu⟩
  have hcont' := isOmegaContinuous_coneSub_on (isOmegaClosed_univ P) (fun _ _ hxy ↦ hf hxy)
    hg' (fun x ↦ hle x.1) (fun _ _ hxy ↦ hmono hxy)
  rw [isOmegaContinuous_cone_iff]
  exact ⟨hmono, fun u hu hbdd s hs ↦ ((isOmegaContinuous_omegaClosed_iff (isOmegaClosed_univ P)).mp
    hcont').2 (fun n ↦ ⟨u n, trivial⟩) (fun _ _ hmn ↦ hu hmn) hbdd s trivial hs⟩

end ContinuityOperations

/-! ### 2. Automatic Boundedness and Operator Norm of Cone-Linear Maps -/

section ConeLinearOpNorm

private theorem geom_half_sum_le_one (n : ℕ) :
    (∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0) ^ (k + 1)) + (2⁻¹ : ℝ≥0) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hpow : (2⁻¹ : ℝ≥0) ^ (n + 1) + (2⁻¹ : ℝ≥0) ^ (n + 1) = (2⁻¹ : ℝ≥0) ^ n := by
      rw [pow_succ']
      have h2 : (2⁻¹ : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ n + (2⁻¹ : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ n =
          ((2⁻¹ : ℝ≥0) + 2⁻¹) * (2⁻¹ : ℝ≥0) ^ n := by ring
      rw [h2]; norm_num
    rw [hpow, ih]

/-- Every cone-linear map between positive cones maps the closed unit ball to a cone-bounded
subset, without requiring $\omega$-continuity. -/
theorem IsConeLinear.isConeBounded_unitBall {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] {f : P → Q} (hf : IsConeLinear f) :
    IsConeBounded (f '' unitBall P) := by
  by_contra hnb
  rw [isConeBounded_iff] at hnb; push Not at hnb
  have hstep : ∀ n : ℕ, ∃ x : P, x ∈ unitBall P ∧ (4 : ℝ≥0) ^ (n + 1) < coneNorm (f x) :=
    fun n ↦ let ⟨_, ⟨x, hx, rfl⟩, hgt⟩ := hnb ((4 : ℝ≥0) ^ (n + 1)); ⟨x, hx, hgt⟩
  choose x hx_ball hx_gt using hstep
  let y : ℕ → P := fun n ↦ ∑ k ∈ Finset.range n, ((2⁻¹ : ℝ≥0) ^ (k + 1)) • x k
  have hy_succ : ∀ n, y (n + 1) = y n + ((2⁻¹ : ℝ≥0) ^ (n + 1)) • x n :=
    fun n ↦ Finset.sum_range_succ _ n
  have hy_mono : Monotone y := monotone_nat_of_le_succ fun n ↦ by
    rw [hy_succ]; exact Precone.le_add_right _ _
  have hy_norm : ∀ n, coneNorm (y n) ≤ 1 := fun n ↦ by
    have hsum_le : coneNorm (y n) ≤ ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0) ^ (k + 1) := by
      induction n with
      | zero => simp [y]
      | succ n ih =>
        rw [hy_succ, Finset.sum_range_succ]
        refine (coneNorm_add_le _ _).trans (add_le_add ih ?_)
        rw [coneNorm_smul]
        simpa using mul_le_mul_right (mem_unitBall_iff.mp (hx_ball n)) ((2⁻¹ : ℝ≥0) ^ (n + 1))
    exact hsum_le.trans (le_of_add_le_of_nonneg_left (geom_half_sum_le_one n).le zero_le)
  rcases exists_isLUB_of_monotone_unitBall y hy_mono hy_norm with ⟨z, hz_lub, _⟩
  have hpow_le : ∀ n : ℕ, (2 : ℝ≥0) ^ (n + 1) ≤ coneNorm (f z) := fun n ↦ by
    have hterm_le : ((2⁻¹ : ℝ≥0) ^ (n + 1)) • x n ≤ z :=
      (by rw [hy_succ]; exact Precone.le_add_left _ _ :
        ((2⁻¹ : ℝ≥0) ^ (n + 1)) • x n ≤ y (n + 1)).trans (hz_lub.1 ⟨n + 1, rfl⟩)
    have hfterm_le : ((2⁻¹ : ℝ≥0) ^ (n + 1)) • f (x n) ≤ f z := by
      rw [← (isConeLinear_iff.mp hf).2]; exact hf.mono hterm_le
    have hnorm_le : (2⁻¹ : ℝ≥0) ^ (n + 1) * coneNorm (f (x n)) ≤ coneNorm (f z) := by
      simpa [coneNorm_smul] using coneNorm_mono hfterm_le
    have hpow2 : (2 : ℝ≥0) ^ (n + 1) = (2⁻¹ : ℝ≥0) ^ (n + 1) * (4 : ℝ≥0) ^ (n + 1) := by
      rw [← mul_pow]; norm_num
    rw [hpow2]; exact (mul_le_mul_right (hx_gt n).le _).trans hnorm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (coneNorm (f z) : ℝ)
  have hnat_lt : (n : ℕ) < 2 ^ (n + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
  have hr_lt : (coneNorm (f z) : ℝ) < ((2 : ℝ≥0) ^ (n + 1) : ℝ≥0) := by
    have hcast : ((n : ℝ) < (2 ^ (n + 1) : ℕ)) := by exact_mod_cast hnat_lt
    push_cast at hcast ⊢; exact hn.trans hcast
  have hle := hpow_le n; rw [← NNReal.coe_le_coe] at hle
  exact (hr_lt.trans_le hle).false

/-- The operator norm `sup_{x ∈ unitBall P} coneNorm (f x)` of a map between positive cones. -/
noncomputable def IsConeLinear.opNorm {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : P → Q) : ℝ≥0 :=
  sSup (coneNorm '' (f '' unitBall P))

/-- Unfolding identity for `Order.IsConeLinear.opNorm`. -/
theorem IsConeLinear.opNorm_def {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : P → Q) :
    IsConeLinear.opNorm f = sSup (coneNorm '' (f '' unitBall P)) := by rfl

/-- The image of `unitBall P` under `coneNorm ∘ f` is bounded above in `ℝ≥0` for any cone-linear
map `f`. -/
theorem IsConeLinear.bddAbove_coneNorm_unitBall {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] {f : P → Q} (hf : IsConeLinear f) :
    BddAbove (coneNorm '' (f '' unitBall P)) :=
  hf.isConeBounded_unitBall.bddAbove_coneNorm

/-- An upper bound on `coneNorm (f x)` over the closed unit ball bounds `IsConeLinear.opNorm f`. -/
theorem IsConeLinear.opNorm_le_of_forall_unitBall {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] {f : P → Q} {c : ℝ≥0}
    (h : ∀ x ∈ unitBall P, coneNorm (f x) ≤ c) : IsConeLinear.opNorm f ≤ c := by
  rw [IsConeLinear.opNorm_def]
  refine csSup_le ⟨coneNorm (f 0), f 0, ⟨0, zero_mem_unitBall P, rfl⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact h x hx

/-- For any cone-linear map `f : P → Q` and `x : P`, `coneNorm (f x) ≤ IsConeLinear.opNorm f *
coneNorm x`. -/
theorem IsConeLinear.coneNorm_apply_le {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] {f : P → Q} (hf : IsConeLinear f) (x : P) :
    coneNorm (f x) ≤ IsConeLinear.opNorm f * coneNorm x := by
  by_cases hx : x = 0
  · subst hx; simp [hf.map_zero]
  · have hc0 : coneNorm x ≠ 0 := mt coneNorm_eq_zero_iff.mp hx
    let y : P := (coneNorm x)⁻¹ • x
    have hy : y ∈ unitBall P := by simp [y, inv_mul_cancel₀ hc0]
    have hfy : coneNorm (f y) ≤ IsConeLinear.opNorm f := by
      rw [IsConeLinear.opNorm_def]
      exact le_csSup hf.bddAbove_coneNorm_unitBall ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
    have hxy : coneNorm x • y = x := by simp [y, smul_smul, mul_inv_cancel₀ hc0]
    calc coneNorm (f x) = coneNorm (f (coneNorm x • y)) := by rw [hxy]
      _ = coneNorm (f y) * coneNorm x := by
        rw [(isConeLinear_iff.mp hf).2, coneNorm_smul, mul_comm]
      _ ≤ IsConeLinear.opNorm f * coneNorm x := mul_le_mul_left hfy (coneNorm x)

end ConeLinearOpNorm

/-! ### 3. Positive Cone Structure on `Order.ConeLinearMap` and `Order.ConeDual` -/

namespace ConeLinearMap

section ConeStructure
variable {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]

/-- Additive commutative monoid structure on `Order.ConeLinearMap P Q`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ConeLinearMap P Q) where
  zero := ConeLinearMap.zero P Q
  add f g :=
    { toFun := fun x ↦ f x + g x
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun a x ↦ by simp only [map_smul, smul_add]
      omegaContinuous' := f.omegaContinuous.add g.omegaContinuous }
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul n f :=
    { toFun := fun x ↦ n • f x
      map_add' := fun x y ↦ by simp only [map_add, smul_add]
      map_smul' := fun a x ↦ by
        simp only [map_smul, ← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul, mul_comm]
      omegaContinuous' := by
        have h : (fun x ↦ n • f x) = fun x ↦ (n : ℝ≥0) • f x := funext fun x ↦
          (Nat.cast_smul_eq_nsmul ℝ≥0 n (f x)).symm
        rw [h]; exact f.omegaContinuous.const_smul (n : ℝ≥0) }
  nsmul_zero f := ext fun x ↦ zero_nsmul (f x)
  nsmul_succ n f := ext fun x ↦ succ_nsmul (f x) n
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)

/-- Evaluation of the sum of two `Order.ConeLinearMap`s. -/
@[simp] theorem add_apply (f g : ConeLinearMap P Q) (x : P) : (f + g) x = f x + g x := by rfl

/-- Evaluation of `ℕ`-scalar multiplication on `Order.ConeLinearMap P Q`. -/
@[simp] theorem nsmul_apply (n : ℕ) (f : ConeLinearMap P Q) (x : P) :
    (n • f) x = n • f x := by rfl

/-- `ℝ≥0`-semimodule structure on `Order.ConeLinearMap P Q`. -/
noncomputable instance instModule : Module ℝ≥0 (ConeLinearMap P Q) where
  smul a f :=
    { toFun := fun x ↦ a • f x
      map_add' := fun x y ↦ by simp only [map_add, smul_add]
      map_smul' := fun b x ↦ by simp only [map_smul, smul_smul, mul_comm]
      omegaContinuous' := f.omegaContinuous.const_smul a }
  one_smul f := ext fun x ↦ one_smul ℝ≥0 (f x)
  mul_smul a b f := ext fun x ↦ mul_smul a b (f x)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun x ↦ smul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_smul a b (f x)
  zero_smul f := ext fun x ↦ zero_smul ℝ≥0 (f x)

/-- Evaluation of a scalar multiple of an `Order.ConeLinearMap`. -/
@[simp] theorem smul_apply (a : ℝ≥0) (f : ConeLinearMap P Q) (x : P) :
    (a • f) x = a • f x := by rfl

/-- Pointwise partial order on `Order.ConeLinearMap P Q`. -/
instance instPartialOrder : PartialOrder (ConeLinearMap P Q) where
  le f g := ∀ x : P, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := ext fun x ↦ (hfg x).antisymm (hgf x)

/-- Order characterization on `Order.ConeLinearMap P Q`. -/
@[simp] theorem le_iff {f g : ConeLinearMap P Q} : f ≤ g ↔ ∀ x : P, f x ≤ g x := Iff.rfl

/-- Precone structure on `Order.ConeLinearMap P Q`. -/
noncomputable instance instPrecone : Precone (ConeLinearMap P Q) where
  add_left_cancel' _ _ _ h := ext fun x ↦ Precone.add_left_cancel (DFunLike.congr_fun h x)
  eq_zero_of_add_eq_zero _ _ h :=
    ext fun x ↦ Precone.eq_zero_of_add_eq_zero _ _ (DFunLike.congr_fun h x)
  le_iff_exists_add f g := by
    constructor
    · intro hle
      let dFun : P → Q := fun x ↦ Precone.coneSub (g x) (f x) (hle x)
      have hd_add : ∀ x y : P, dFun (x + y) = dFun x + dFun y := fun x y ↦ by
        dsimp only [dFun]; rw [Precone.coneSub_eq_iff]
        calc g (x + y) = g x + g y := g.map_add x y
          _ = (f x + Precone.coneSub (g x) (f x) (hle x)) +
              (f y + Precone.coneSub (g y) (f y) (hle y)) := by
            rw [Precone.add_coneSub_cancel, Precone.add_coneSub_cancel]
          _ = f (x + y) + _ := by rw [f.map_add]; abel
      have hd_smul : ∀ (a : ℝ≥0) (x : P), dFun (a • x) = a • dFun x := fun a x ↦ by
        dsimp only [dFun]
        rw [Precone.coneSub_eq_iff, g.map_smul, f.map_smul, ← smul_add, Precone.add_coneSub_cancel]
      have hd_lin : IsConeLinear dFun := isConeLinear_iff.mpr ⟨hd_add, hd_smul⟩
      refine ⟨⟨dFun, hd_add, hd_smul,
        isOmegaContinuous_coneSub f.monotone g.omegaContinuous hle hd_lin.mono⟩, ext fun x ↦ ?_⟩
      change g x = f x + dFun x
      exact (Precone.add_coneSub_cancel (g x) (f x) (hle x)).symm
    · rintro ⟨c, hc⟩ x
      exact (Precone.le_iff_exists_add (f x) (g x)).mpr ⟨c x, DFunLike.congr_fun hc x⟩

private theorem omegaSup_map_exists_of_bdd (u : ℕ → ConeLinearMap P Q) (hu : Monotone u)
    (hx_bdd : ∀ x : P, IsConeBounded (Set.range fun n ↦ u n x)) :
    ∃ s : ConeLinearMap P Q, ∀ x : P, IsLUB (Set.range fun n ↦ u n x) (s x) := by
  let sFun : P → Q := fun x ↦ coneSup (fun n ↦ u n x) (fun _ _ hmn ↦ hu hmn x) (hx_bdd x)
  have hs_lub : ∀ x : P, IsLUB (Set.range fun n ↦ u n x) (sFun x) :=
    fun x ↦ isLUB_coneSup _ _ (hx_bdd x)
  have hs_add : ∀ x y : P, sFun (x + y) = sFun x + sFun y := fun x y ↦ by
    have hadd_lub : IsLUB (Set.range fun n ↦ u n (x + y)) (sFun x + sFun y) := by
      simpa [Function.comp_def, map_add] using
        (isOmegaContinuous_iff_isLUB.mp (isOmegaContinuous_add_prod Q)
          (u := fun n ↦ (u n x, u n y)) (x := (sFun x, sFun y))
          (fun _ _ hmn ↦ ⟨hu hmn x, hu hmn y⟩) (isLUB_range_prod_iff.mpr ⟨hs_lub x, hs_lub y⟩))
    exact (hs_lub (x + y)).unique hadd_lub
  have hs_smul : ∀ (a : ℝ≥0) (x : P), sFun (a • x) = a • sFun x := fun a x ↦ by
    have hsmul_lub : IsLUB (Set.range fun n ↦ u n (a • x)) (a • sFun x) := by
      simpa [Function.comp_def, map_smul] using
        (isOmegaContinuous_iff_isLUB.mp (IsOmegaContinuous.const_smul a IsOmegaContinuous.id)
          (u := fun n ↦ u n x) (x := sFun x) (fun _ _ hmn ↦ hu hmn x) (hs_lub x))
    exact (hs_lub (a • x)).unique hsmul_lub
  have hs_lin : IsConeLinear sFun := isConeLinear_iff.mpr ⟨hs_add, hs_smul⟩
  have hs_cont : IsOmegaContinuous sFun := by
    rw [isOmegaContinuous_cone_iff]
    refine ⟨hs_lin.mono, fun v hv _ x hx ↦
      ⟨by rintro _ ⟨k, rfl⟩; exact hs_lin.mono (hx.1 ⟨k, rfl⟩), fun w hw ↦ ?_⟩⟩
    exact (hs_lub x).2 (by
      rintro _ ⟨n, rfl⟩
      exact (isOmegaContinuous_iff_isLUB.mp (u n).omegaContinuous hv hx).2
        (by rintro _ ⟨k, rfl⟩; exact ((hs_lub (v k)).1 ⟨n, rfl⟩).trans (hw ⟨k, rfl⟩)))
  exact ⟨⟨sFun, hs_add, hs_smul, hs_cont⟩, hs_lub⟩

/-- Positive cone structure on `Order.ConeLinearMap P Q` with operator norm
`sSup (coneNorm '' (f '' unitBall P))`. -/
noncomputable instance instPositiveCone : PositiveCone (ConeLinearMap P Q) where
  toPrecone := instPrecone
  coneNorm f := IsConeLinear.opNorm f
  coneNorm_smul a f := by
    by_cases ha : a = 0
    · subst ha
      rw [zero_smul ℝ≥0 f, zero_mul]
      exact le_antisymm (IsConeLinear.opNorm_le_of_forall_unitBall fun _ _ ↦ by simp) zero_le
    · have hne : (coneNorm '' (f '' unitBall P)).Nonempty :=
        ⟨coneNorm (f 0), f 0, ⟨0, zero_mem_unitBall P, rfl⟩, rfl⟩
      have hmul : IsLUB ((fun r ↦ a * r) '' (coneNorm '' (f '' unitBall P)))
          (a * IsConeLinear.opNorm f) :=
        (isLUB_csSup hne f.isConeLinear.bddAbove_coneNorm_unitBall).mul_left zero_le
      have him : coneNorm '' ((a • f) '' unitBall P) =
          (fun r ↦ a * r) '' (coneNorm '' (f '' unitBall P)) := by
        ext r; simp only [Set.mem_image, smul_apply]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨coneNorm (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩,
            by simpa [coneNorm_smul] using h⟩,
          fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩ ↦ ⟨a • f x, ⟨x, hx, rfl⟩,
            by simpa [coneNorm_smul] using h⟩⟩
      rw [IsConeLinear.opNorm_def, him]; exact hmul.csSup_eq (hne.image _)
  eq_zero_of_coneNorm_eq_zero f h := by
    ext x; rw [zero_coe_apply, ← coneNorm_eq_zero_iff]
    exact le_antisymm ((f.isConeLinear.coneNorm_apply_le x).trans (by rw [h, zero_mul])) zero_le
  coneNorm_add_le f g := by
    refine IsConeLinear.opNorm_le_of_forall_unitBall fun x hx ↦ ?_
    have hx1 : coneNorm x ≤ 1 := mem_unitBall_iff.mp hx
    calc coneNorm (f x + g x) ≤ coneNorm (f x) + coneNorm (g x) := coneNorm_add_le _ _
      _ ≤ IsConeLinear.opNorm f * coneNorm x + IsConeLinear.opNorm g * coneNorm x :=
        add_le_add (f.isConeLinear.coneNorm_apply_le x) (g.isConeLinear.coneNorm_apply_le x)
      _ ≤ IsConeLinear.opNorm f * 1 + IsConeLinear.opNorm g * 1 :=
        add_le_add (mul_le_mul_right hx1 _) (mul_le_mul_right hx1 _)
      _ = IsConeLinear.opNorm f + IsConeLinear.opNorm g := by simp
  coneNorm_le_add f g := by
    refine IsConeLinear.opNorm_le_of_forall_unitBall fun x hx ↦ ?_
    calc coneNorm (f x) ≤ coneNorm (f x + g x) := coneNorm_le_add _ _
      _ ≤ IsConeLinear.opNorm (f + g) * coneNorm x := (f + g).isConeLinear.coneNorm_apply_le x
      _ ≤ IsConeLinear.opNorm (f + g) * 1 := mul_le_mul_right (mem_unitBall_iff.mp hx) _
      _ = IsConeLinear.opNorm (f + g) := mul_one _
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    have hx_bdd : ∀ x : P, IsConeBounded (Set.range fun n ↦ u n x) := fun x ↦
      isConeBounded_iff.mpr ⟨coneNorm x, by
        rintro _ ⟨n, rfl⟩
        exact ((u n).isConeLinear.coneNorm_apply_le x).trans
          (by simpa using mul_le_mul_left (h1 n) (coneNorm x))⟩
    rcases omegaSup_map_exists_of_bdd u hu hx_bdd with ⟨s, hs_lub⟩
    refine ⟨s, ⟨by rintro _ ⟨n, rfl⟩ x; exact (hs_lub x).1 ⟨n, rfl⟩,
        fun g hg x ↦ (hs_lub x).2 (by rintro _ ⟨n, rfl⟩; exact hg ⟨n, rfl⟩ x)⟩, ?_⟩
    refine IsConeLinear.opNorm_le_of_forall_unitBall fun x hx ↦ ?_
    rw [← coneSup_eq_of_isLUB (fun _ _ hmn ↦ hu hmn x) (hx_bdd x) (hs_lub x)]
    refine coneNorm_coneSup_le _ _ 1 fun n ↦ ?_
    exact ((u n).isConeLinear.coneNorm_apply_le x).trans
      (by simpa using mul_le_mul (h1 n) (mem_unitBall_iff.mp hx) zero_le zero_le_one)

/-- `coneNorm f` on `Order.ConeLinearMap P Q` coincides with `Order.IsConeLinear.opNorm f`. -/
theorem coneNorm_eq_opNorm (f : ConeLinearMap P Q) :
    coneNorm f = IsConeLinear.opNorm f := by rfl

/-- Defining formula for `coneNorm` on `Order.ConeLinearMap P Q`. -/
theorem coneNorm_def (f : ConeLinearMap P Q) :
    coneNorm f = sSup (coneNorm '' (f '' unitBall P)) := by
  rw [coneNorm_eq_opNorm, IsConeLinear.opNorm_def]

/-- Operator norm bound for `Order.ConeLinearMap`: `coneNorm (f x) ≤ coneNorm f * coneNorm x`. -/
theorem coneNorm_apply_le (f : ConeLinearMap P Q) (x : P) :
    coneNorm (f x) ≤ coneNorm f * coneNorm x :=
  f.isConeLinear.coneNorm_apply_le x

/-- Upper-bound criterion for `coneNorm` on `Order.ConeLinearMap P Q`. -/
theorem coneNorm_le_of_forall_unitBall {f : ConeLinearMap P Q} {c : ℝ≥0}
    (h : ∀ x ∈ unitBall P, coneNorm (f x) ≤ c) : coneNorm f ≤ c :=
  IsConeLinear.opNorm_le_of_forall_unitBall h

/-- A pointwise least upper bound of any subset `S : Set (ConeLinearMap P Q)` is a least upper
bound in `Order.ConeLinearMap P Q`. -/
theorem isLUB_of_forall_isLUB {S : Set (ConeLinearMap P Q)} {f : ConeLinearMap P Q}
    (h : ∀ x : P, IsLUB ((fun g : ConeLinearMap P Q ↦ g x) '' S) (f x)) : IsLUB S f :=
  ⟨fun g hg x ↦ (h x).1 ⟨g, hg, rfl⟩,
    fun w hw x ↦ (h x).2 (by rintro _ ⟨g, hg, rfl⟩; exact hw hg x)⟩

/-- A monotone sequence in `Order.ConeLinearMap P Q` has least upper bound `f` if and only if
`(u n x)` has least upper bound `f x` for every `x : P`. -/
theorem isLUB_iff {u : ℕ → ConeLinearMap P Q} (hu : Monotone u) {f : ConeLinearMap P Q} :
    IsLUB (Set.range u) f ↔ ∀ x : P, IsLUB (Set.range fun n ↦ u n x) (f x) := by
  constructor
  · intro hf x
    obtain ⟨c, hc⟩ := isConeBounded_iff.mp (IsOrderBounded.isConeBounded
      ((isOrderBounded_iff (A := Set.range u)).mpr ⟨f, by rintro _ ⟨n, rfl⟩; exact hf.1 ⟨n, rfl⟩⟩))
    have hux : ∀ y : P, IsConeBounded (Set.range fun n ↦ u n y) := fun y ↦
      isConeBounded_iff.mpr ⟨c * coneNorm y, by
        rintro _ ⟨n, rfl⟩
        exact (coneNorm_apply_le (u n) y).trans (mul_le_mul_left (hc (u n) ⟨n, rfl⟩) _)⟩
    rcases omegaSup_map_exists_of_bdd u hu hux with ⟨s, hs_lub⟩
    have hs_map_lub : IsLUB (Set.range u) s := isLUB_of_forall_isLUB fun y ↦ by
      have him : (fun g : ConeLinearMap P Q ↦ g y) '' Set.range u = Set.range fun n ↦ u n y := by
        ext q; simp
      rw [him]; exact hs_lub y
    rw [DFunLike.congr_fun (hf.unique hs_map_lub) x]
    exact hs_lub x
  · intro h
    refine isLUB_of_forall_isLUB fun x ↦ ?_
    have him : (fun g : ConeLinearMap P Q ↦ g x) '' Set.range u = Set.range fun n ↦ u n x := by
      ext q; simp
    rw [him]; exact h x

end ConeStructure

end ConeLinearMap

/-- On `Order.ConeDual P`, the operator cone norm agrees with `Order.coneDualNorm`. -/
@[simp] theorem coneNorm_coneDual_eq {P : Type u} [PositiveCone P] (ℓ : ConeDual P) :
    coneNorm ℓ = coneDualNorm ℓ := by
  rw [ConeLinearMap.coneNorm_def, coneDualNorm_def]
  have him : coneNorm '' (ℓ '' unitBall P) = ℓ '' unitBall P := by ext r; simp [coneNorm_nnreal]
  rw [him]

/-- Any norm-contractive morphism `Order.ConeHom P Q` has operator cone norm at most `1`. -/
theorem ConeHom.coneNorm_toConeLinearMap_le {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] (f : ConeHom P Q) :
    coneNorm f.toConeLinearMap ≤ 1 :=
  ConeLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦
    (f.coneNorm_le x).trans (mem_unitBall_iff.mp hx)

/-- For a nontrivial cone `P`, the operator norm of a bijective `Order.ConeLinearMap` `f : P → Q`
is nonzero and satisfies `(coneNorm f)⁻¹ ≤ coneNorm (f.symm e he)`. -/
theorem coneNorm_inv_ge_inv_coneNorm {P : Type u} {Q : Type v}
    [PositiveCone P] [PositiveCone Q] [Nontrivial P] (f : ConeLinearMap P Q)
    (e : P ≃ Q) (he : ∀ x : P, e x = f x) :
    coneNorm f ≠ 0 ∧ (coneNorm f)⁻¹ ≤ coneNorm (f.symm e he) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : P)
  have hf0 : coneNorm f ≠ 0 := fun h0 ↦
    hx (e.injective (by rw [he, he, coneNorm_eq_zero_iff.mp h0]; simp))
  refine ⟨hf0, (NNReal.inv_le hf0).mpr ?_⟩
  have hcx : coneNorm x ≠ 0 := mt coneNorm_eq_zero_iff.mp hx
  let u : P := (coneNorm x)⁻¹ • x
  have hcu : coneNorm u = 1 := by simp [u, inv_mul_cancel₀ hcx]
  calc 1 = coneNorm u := hcu.symm
    _ = coneNorm (f.symm e he (f u)) := by rw [ConeLinearMap.symm_apply_apply]
    _ ≤ coneNorm (f.symm e he) * coneNorm (f u) := ConeLinearMap.coneNorm_apply_le _ _
    _ ≤ coneNorm (f.symm e he) * (coneNorm f * coneNorm u) :=
      mul_le_mul_right (ConeLinearMap.coneNorm_apply_le f u) _
    _ = coneNorm f * coneNorm (f.symm e he) := by rw [hcu, mul_one, mul_comm]

/-- Any isomorphism between nontrivial positive cones in `Order.PositiveConeCat` has operator norm
equal to `1`. -/
theorem PositiveConeCat.coneNorm_iso_eq_one {P Q : PositiveConeCat.{u}} (e : P ≅ Q)
    [Nontrivial P] : coneNorm e.hom.hom.toConeLinearMap = 1 := by
  let f : ConeLinearMap P Q := e.hom.hom.toConeLinearMap
  let g : ConeLinearMap Q P := e.inv.hom.toConeLinearMap
  let eqv : P ≃ Q :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        have h := congrArg (fun m : P ⟶ P ↦ m.hom x) e.hom_inv_id
        rwa [PositiveConeCat.hom_comp, PositiveConeCat.hom_id, ConeHom.comp_apply,
          ConeHom.id_apply] at h
      right_inv := fun y ↦ by
        have h := congrArg (fun m : Q ⟶ Q ↦ m.hom y) e.inv_hom_id
        rwa [PositiveConeCat.hom_comp, PositiveConeCat.hom_id, ConeHom.comp_apply,
          ConeHom.id_apply] at h }
  have hfg := coneNorm_inv_ge_inv_coneNorm f eqv fun _ ↦ rfl
  have hsymm_eq : f.symm eqv (fun _ ↦ rfl) = g := ConeLinearMap.ext fun _ ↦ rfl
  rw [hsymm_eq] at hfg
  have h1_le : 1 ≤ coneNorm f := calc
    1 ≤ coneNorm f * coneNorm g := (NNReal.inv_le hfg.1).mp hfg.2
    _ ≤ coneNorm f * 1 := mul_le_mul_right e.inv.hom.coneNorm_toConeLinearMap_le _
    _ = coneNorm f := mul_one _
  exact le_antisymm e.hom.hom.coneNorm_toConeLinearMap_le h1_le

/-! ### 4. Transport of Positive Cone Structures along Bijections -/

section Transport

/-- Transport a `Order.PositiveCone` structure from `P` to `S` along a bijection `f : P ≃ S`. -/
@[expose, instance_reducible]
def PositiveCone.ofEquiv {P : Type u} [PositiveCone P] {S : Type v} (f : P ≃ S) :
    PositiveCone S where
  zero := f 0
  add s₁ s₂ := f (f.symm s₁ + f.symm s₂)
  add_assoc s₁ s₂ s₃ := congrArg f <| by
    change f.symm (f (f.symm s₁ + f.symm s₂)) + f.symm s₃ =
      f.symm s₁ + f.symm (f (f.symm s₂ + f.symm s₃))
    rw [f.symm_apply_apply, f.symm_apply_apply, add_assoc]
  zero_add s := by
    change f (f.symm (f 0) + f.symm s) = s; rw [f.symm_apply_apply, zero_add, f.apply_symm_apply]
  add_zero s := by
    change f (f.symm s + f.symm (f 0)) = s; rw [f.symm_apply_apply, add_zero, f.apply_symm_apply]
  nsmul n s := f (n • f.symm s)
  nsmul_zero _ := congrArg f (zero_nsmul _)
  nsmul_succ n s := congrArg f <| by
    change (n + 1) • f.symm s = f.symm (f (n • f.symm s)) + f.symm s
    rw [f.symm_apply_apply, succ_nsmul]
  add_comm _ _ := congrArg f (add_comm _ _)
  smul a s := f (a • f.symm s)
  one_smul s := by change f ((1 : ℝ≥0) • f.symm s) = s; rw [one_smul, f.apply_symm_apply]
  mul_smul a b s := congrArg f <| by
    change (a * b) • f.symm s = a • f.symm (f (b • f.symm s)); rw [f.symm_apply_apply, mul_smul]
  smul_zero a := congrArg f <| by
    change a • f.symm (f 0) = 0; rw [f.symm_apply_apply, smul_zero]
  smul_add a s₁ s₂ := congrArg f <| by
    change a • f.symm (f (f.symm s₁ + f.symm s₂)) =
      f.symm (f (a • f.symm s₁)) + f.symm (f (a • f.symm s₂))
    rw [f.symm_apply_apply, f.symm_apply_apply, f.symm_apply_apply, smul_add]
  add_smul a b s := congrArg f <| by
    change (a + b) • f.symm s = f.symm (f (a • f.symm s)) + f.symm (f (b • f.symm s))
    rw [f.symm_apply_apply, f.symm_apply_apply, add_smul]
  zero_smul _ := congrArg f (zero_smul ℝ≥0 _)
  le s₁ s₂ := f.symm s₁ ≤ f.symm s₂
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := f.symm.injective (h₁.antisymm h₂)
  add_left_cancel' a b c h := f.symm.injective <| Precone.add_left_cancel (a := f.symm a) <| by
    have h' := congrArg f.symm h
    change f.symm (f (f.symm a + f.symm b)) = f.symm (f (f.symm a + f.symm c)) at h'
    rwa [f.symm_apply_apply, f.symm_apply_apply] at h'
  eq_zero_of_add_eq_zero a b h := f.symm.injective <| by
    have h' := congrArg f.symm h
    change f.symm (f (f.symm a + f.symm b)) = f.symm (f 0) at h'
    rw [f.symm_apply_apply, f.symm_apply_apply] at h'
    have h0 := Precone.eq_zero_of_add_eq_zero (f.symm a) (f.symm b) h'
    change f.symm a = f.symm (f 0); rwa [f.symm_apply_apply]
  le_iff_exists_add a b := by
    change f.symm a ≤ f.symm b ↔ ∃ c : S, b = f (f.symm a + f.symm c)
    rw [Precone.le_iff_exists_add]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨f c, f.symm.injective (by simpa using hc)⟩,
      fun ⟨c, hc⟩ ↦ ⟨f.symm c, by simpa using congrArg f.symm hc⟩⟩
  coneNorm s := coneNorm (f.symm s)
  coneNorm_smul a s := by
    change coneNorm (f.symm (f (a • f.symm s))) = a * coneNorm (f.symm s)
    rw [f.symm_apply_apply, coneNorm_smul]
  eq_zero_of_coneNorm_eq_zero s h := f.symm.injective <| by
    change coneNorm (f.symm s) = 0 at h
    change f.symm s = f.symm (f 0)
    rw [eq_zero_of_coneNorm_eq_zero _ h, f.symm_apply_apply]
  coneNorm_add_le s₁ s₂ := by
    change coneNorm (f.symm (f (f.symm s₁ + f.symm s₂))) ≤
      coneNorm (f.symm s₁) + coneNorm (f.symm s₂)
    rw [f.symm_apply_apply]; exact coneNorm_add_le _ _
  coneNorm_le_add s₁ s₂ := by
    change coneNorm (f.symm s₁) ≤ coneNorm (f.symm (f (f.symm s₁ + f.symm s₂)))
    rw [f.symm_apply_apply]; exact coneNorm_le_add _ _
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    rcases exists_isLUB_of_monotone_unitBall (fun n ↦ f.symm (u n)) hu h1 with ⟨x, hx, hx1⟩
    refine ⟨f x, ⟨fun _ hn ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
    · rcases hn with ⟨n, rfl⟩
      exact show f.symm (u n) ≤ f.symm (f x) by rw [f.symm_apply_apply]; exact hx.1 ⟨n, rfl⟩
    · exact show f.symm (f x) ≤ f.symm y by
        rw [f.symm_apply_apply]; exact hx.2 fun _ ⟨n, hn⟩ ↦ hn ▸ hy ⟨n, rfl⟩
    · exact show coneNorm (f.symm (f x)) ≤ 1 by rwa [f.symm_apply_apply]

/-- Given a positive cone `P` and a bijection `f : P ≃ S`, there exists a `PositiveCone S`
instance making `f` an isomorphism in `Order.PositiveConeCat`, and any `PositiveCone S`
instance making `f` an isomorphism in `Order.PositiveConeCat` agrees with it on `0`, `+`, `•`,
`≤`, and `coneNorm`. -/
theorem existsUnique_positiveCone_of_equiv {P : Type u} [PositiveCone P] {S : Type u}
    (f : P ≃ S) :
    ∃ inst : PositiveCone S,
      (∃ e : @PositiveConeCat.of S inst ≅ PositiveConeCat.of P, ∀ x : P, e.inv.hom x = f x) ∧
      ∀ (inst' : PositiveCone S) (e' : @PositiveConeCat.of S inst' ≅ PositiveConeCat.of P),
        (∀ x : P, e'.inv.hom x = f x) →
        (@Zero.zero S inst'.toZero = @Zero.zero S inst.toZero) ∧
        (∀ s₁ s₂ : S, @HAdd.hAdd S S S (@instHAdd _ inst'.toAdd) s₁ s₂ =
          @HAdd.hAdd S S S (@instHAdd _ inst.toAdd) s₁ s₂) ∧
        (∀ (a : ℝ≥0) (s : S), @HSMul.hSMul ℝ≥0 S S (@instHSMul _ _ inst'.toSMul) a s =
          @HSMul.hSMul ℝ≥0 S S (@instHSMul _ _ inst.toSMul) a s) ∧
        (∀ s₁ s₂ : S, @LE.le S inst'.toLE s₁ s₂ ↔ @LE.le S inst.toLE s₁ s₂) ∧
        (∀ s : S, @coneNorm S inst' s = @coneNorm S inst s) := by
  let inst : PositiveCone S := PositiveCone.ofEquiv f
  let iso : @OrderIso P S _ inst.toLE :=
    { toEquiv := f
      map_rel_iff' := fun {x y} ↦ show f.symm (f x) ≤ f.symm (f y) ↔ x ≤ y by
        rw [f.symm_apply_apply, f.symm_apply_apply] }
  let hf_hom : @ConeHom P S _ inst :=
    { toFun := f
      map_add' := fun x y ↦ show f (x + y) = f (f.symm (f x) + f.symm (f y)) by
        rw [f.symm_apply_apply, f.symm_apply_apply]
      map_smul' := fun a x ↦ show f (a • x) = f (a • f.symm (f x)) by rw [f.symm_apply_apply]
      omegaContinuous' := by
        rw [@isOmegaContinuous_iff_isLUB P S _ inst.toPreorder f]
        intro u x _ hx
        have him : IsLUB (iso '' Set.range u) (iso x) :=
          (@OrderIso.isLUB_image' P S _ inst.toPreorder iso (Set.range u) x).mpr hx
        rwa [← Set.range_comp] at him
      coneNorm_le' := fun x ↦ show coneNorm (f.symm (f x)) ≤ coneNorm x by
        rw [f.symm_apply_apply] }
  let hfinv_hom : @ConeHom S P inst _ :=
    { toFun := f.symm
      map_add' := fun s₁ s₂ ↦ show f.symm (f (f.symm s₁ + f.symm s₂)) = f.symm s₁ + f.symm s₂ by
        rw [f.symm_apply_apply]
      map_smul' := fun a s ↦ show f.symm (f (a • f.symm s)) = a • f.symm s by
        rw [f.symm_apply_apply]
      omegaContinuous' := by
        rw [@isOmegaContinuous_iff_isLUB S P inst.toPreorder _ f.symm]
        intro u s _ hs
        have him : IsLUB (iso.symm '' Set.range u) (iso.symm s) :=
          (@OrderIso.isLUB_image' S P inst.toPreorder _ iso.symm (Set.range u) s).mpr hs
        rwa [← Set.range_comp] at him
      coneNorm_le' := fun _ ↦ le_rfl }
  let e : @PositiveConeCat.of S inst ≅ PositiveConeCat.of P :=
    { hom := @PositiveConeCat.ofHom (@PositiveConeCat.of S inst) (PositiveConeCat.of P) hfinv_hom
      inv := @PositiveConeCat.ofHom (PositiveConeCat.of P) (@PositiveConeCat.of S inst) hf_hom
      hom_inv_id := @PositiveConeCat.hom_ext (@PositiveConeCat.of S inst)
        (@PositiveConeCat.of S inst) _ _ fun s ↦ by
        change f (f.symm s) = s; exact f.apply_symm_apply s
      inv_hom_id := @PositiveConeCat.hom_ext (PositiveConeCat.of P) (PositiveConeCat.of P) _ _
        fun x ↦ by change f.symm (f x) = x; exact f.symm_apply_apply x }
  refine ⟨inst, ⟨e, fun _ ↦ rfl⟩, fun inst' e' he' ↦ ?_⟩
  let S'cat : PositiveConeCat.{u} := @PositiveConeCat.of S inst'
  have h_hom_eq : ∀ s : S, e'.hom.hom s = f.symm s := fun s ↦ by
    apply f.injective; rw [f.apply_symm_apply]
    have h := congrArg (fun m : S'cat ⟶ S'cat ↦ m.hom s) e'.hom_inv_id
    change e'.inv.hom (e'.hom.hom s) = s at h
    exact (he' (e'.hom.hom s)).symm.trans h
  have h_inv_symm : ∀ s : S, e'.inv.hom (f.symm s) = s := fun s ↦
    (he' (f.symm s)).trans (f.apply_symm_apply s)
  refine ⟨e'.inv.hom.map_zero.symm.trans (he' 0), fun s₁ s₂ ↦ ?_, fun a s ↦ ?_,
    fun s₁ s₂ ↦ ⟨fun h12 ↦ ?_, fun h12 ↦ ?_⟩, fun s ↦ le_antisymm ?_ ?_⟩
  · have h := e'.inv.hom.map_add (f.symm s₁) (f.symm s₂)
    change e'.inv.hom (f.symm s₁ + f.symm s₂) =
      @HAdd.hAdd S S S (@instHAdd _ inst'.toAdd) (e'.inv.hom (f.symm s₁))
        (e'.inv.hom (f.symm s₂)) at h
    rw [h_inv_symm s₁, h_inv_symm s₂] at h
    exact h.symm.trans (he' (f.symm s₁ + f.symm s₂))
  · have h := e'.inv.hom.map_smul a (f.symm s)
    change e'.inv.hom (a • f.symm s) =
      @HSMul.hSMul ℝ≥0 S S (@instHSMul _ _ inst'.toSMul) a (e'.inv.hom (f.symm s)) at h
    rw [h_inv_symm s] at h
    exact h.symm.trans (he' (a • f.symm s))
  · have hm := e'.hom.hom.monotone h12
    change e'.hom.hom s₁ ≤ e'.hom.hom s₂ at hm
    rwa [h_hom_eq s₁, h_hom_eq s₂] at hm
  · have hm := e'.inv.hom.monotone (a := f.symm s₁) (b := f.symm s₂) h12
    change @LE.le S inst'.toLE (e'.inv.hom (f.symm s₁)) (e'.inv.hom (f.symm s₂)) at hm
    rwa [h_inv_symm s₁, h_inv_symm s₂] at hm
  · have hn := e'.inv.hom.coneNorm_le (f.symm s)
    change @coneNorm S inst' (e'.inv.hom (f.symm s)) ≤ coneNorm (f.symm s) at hn
    rwa [h_inv_symm s] at hn
  · have hn := e'.hom.hom.coneNorm_le s
    change coneNorm (e'.hom.hom s) ≤ @coneNorm S inst' s at hn
    rwa [h_hom_eq s] at hn

end Transport

/-! ### 5. Binary Products of Positive Cones and Separate $\omega$-Continuity -/

/-- The binary product of two positive cones `P` and `Q`, packaged as a wrapper over `P × Q`
with pointwise algebraic operations, pointwise order, and `max (coneNorm x.fst) (coneNorm
x.snd)`. -/
structure ConeProd (P : Type u) (Q : Type v) : Type (max u v) where
  /-- Construct an element of `Order.ConeProd P Q` from its coordinates. -/
  mk ::
  /-- First coordinate. -/
  fst : P
  /-- Second coordinate. -/
  snd : Q

namespace ConeProd

section Algebraic
variable {P : Type u} {Q : Type v}

/-- Extensionality for `Order.ConeProd`. -/
@[ext] theorem ext {x y : ConeProd P Q} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

/-- `AddCommMonoid` instance on `Order.ConeProd P Q`. -/
instance instAddCommMonoid [AddCommMonoid P] [AddCommMonoid Q] :
    AddCommMonoid (ConeProd P Q) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc x y z := ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := ext (add_zero x.fst) (add_zero x.snd)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := ext (zero_nsmul x.fst) (zero_nsmul x.snd)
  nsmul_succ n x := ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  add_comm x y := ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

/-- `fst` of `0` in `ConeProd P Q`. -/
@[simp] theorem fst_zero [AddCommMonoid P] [AddCommMonoid Q] : (0 : ConeProd P Q).fst = 0 := by rfl
/-- `snd` of `0` in `ConeProd P Q`. -/
@[simp] theorem snd_zero [AddCommMonoid P] [AddCommMonoid Q] : (0 : ConeProd P Q).snd = 0 := by rfl
/-- `fst` of a sum in `ConeProd P Q`. -/
@[simp] theorem fst_add [AddCommMonoid P] [AddCommMonoid Q] (x y : ConeProd P Q) :
    (x + y).fst = x.fst + y.fst := by rfl
/-- `snd` of a sum in `ConeProd P Q`. -/
@[simp] theorem snd_add [AddCommMonoid P] [AddCommMonoid Q] (x y : ConeProd P Q) :
    (x + y).snd = x.snd + y.snd := by rfl

/-- `ℝ≥0`-semimodule instance on `Order.ConeProd P Q`. -/
instance instModule [AddCommMonoid P] [AddCommMonoid Q] [Module ℝ≥0 P] [Module ℝ≥0 Q] :
    Module ℝ≥0 (ConeProd P Q) where
  smul a x := ⟨a • x.fst, a • x.snd⟩
  one_smul x := ext (one_smul ℝ≥0 x.fst) (one_smul ℝ≥0 x.snd)
  mul_smul a b x := ext (mul_smul a b x.fst) (mul_smul a b x.snd)
  smul_zero a := ext (smul_zero a) (smul_zero a)
  smul_add a x y := ext (smul_add a x.fst y.fst) (smul_add a x.snd y.snd)
  add_smul a b x := ext (add_smul a b x.fst) (add_smul a b x.snd)
  zero_smul x := ext (zero_smul ℝ≥0 x.fst) (zero_smul ℝ≥0 x.snd)

/-- `fst` of a scalar multiple in `ConeProd P Q`. -/
@[simp] theorem fst_smul [AddCommMonoid P] [AddCommMonoid Q] [Module ℝ≥0 P] [Module ℝ≥0 Q]
    (a : ℝ≥0) (x : ConeProd P Q) : (a • x).fst = a • x.fst := by rfl
/-- `snd` of a scalar multiple in `ConeProd P Q`. -/
@[simp] theorem snd_smul [AddCommMonoid P] [AddCommMonoid Q] [Module ℝ≥0 P] [Module ℝ≥0 Q]
    (a : ℝ≥0) (x : ConeProd P Q) : (a • x).snd = a • x.snd := by rfl

/-- Pointwise partial order on `Order.ConeProd P Q`. -/
instance instPartialOrder [PartialOrder P] [PartialOrder Q] :
    PartialOrder (ConeProd P Q) where
  le x y := x.fst ≤ y.fst ∧ x.snd ≤ y.snd
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

/-- Order characterization in `Order.ConeProd P Q`. -/
@[simp] theorem le_iff [PartialOrder P] [PartialOrder Q] (x y : ConeProd P Q) :
    x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := Iff.rfl

/-- Order isomorphism between `Order.ConeProd P Q` and `P × Q`. -/
@[expose] def orderIsoProd [PartialOrder P] [PartialOrder Q] : ConeProd P Q ≃o P × Q where
  toFun x := (x.fst, x.snd); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Characterization of least upper bounds in `Order.ConeProd P Q`. -/
theorem isLUB_iff [PartialOrder P] [PartialOrder Q] {S : Set (ConeProd P Q)}
    {p : ConeProd P Q} :
    IsLUB S p ↔ IsLUB (ConeProd.fst '' S) p.fst ∧ IsLUB (ConeProd.snd '' S) p.snd := by
  have h1 : IsLUB S p ↔ IsLUB (orderIsoProd '' S) (orderIsoProd p) :=
    (OrderIso.isLUB_image' (f := (orderIsoProd : ConeProd P Q ≃o P × Q))).symm
  rw [h1, isLUB_prod]
  have him1 : Prod.fst '' (orderIsoProd '' S) = ConeProd.fst '' S := by ext a; simp [orderIsoProd]
  have him2 : Prod.snd '' (orderIsoProd '' S) = ConeProd.snd '' S := by ext b; simp [orderIsoProd]
  rw [him1, him2]; rfl

/-- Characterization of sequence least upper bounds in `Order.ConeProd P Q`. -/
theorem isLUB_range_iff [PartialOrder P] [PartialOrder Q] {u : ℕ → ConeProd P Q}
    {p : ConeProd P Q} :
    IsLUB (Set.range u) p ↔
      IsLUB (Set.range fun n ↦ (u n).fst) p.fst ∧
        IsLUB (Set.range fun n ↦ (u n).snd) p.snd := by
  rw [isLUB_iff, ← Set.range_comp, ← Set.range_comp]; rfl

/-- `Precone` instance on `Order.ConeProd P Q`. -/
instance instPrecone [Precone P] [Precone Q] : Precone (ConeProd P Q) where
  add_left_cancel' _ _ _ h :=
    ext (Precone.add_left_cancel (congrArg fst h)) (Precone.add_left_cancel (congrArg snd h))
  eq_zero_of_add_eq_zero _ _ h :=
    ext (Precone.eq_zero_of_add_eq_zero _ _ (congrArg fst h))
      (Precone.eq_zero_of_add_eq_zero _ _ (congrArg snd h))
  le_iff_exists_add x y := by
    rw [le_iff, Precone.le_iff_exists_add, Precone.le_iff_exists_add]
    exact ⟨fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ⟨⟨c₁, c₂⟩, ext hc₁ hc₂⟩,
      fun ⟨c, hc⟩ ↦ ⟨⟨c.fst, congrArg fst hc⟩, ⟨c.snd, congrArg snd hc⟩⟩⟩

end Algebraic

section Cone
variable {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]

/-- `PositiveCone` instance on `Order.ConeProd P Q` with `coneNorm x = max (coneNorm x.fst)
(coneNorm x.snd)`. -/
instance instPositiveCone : PositiveCone (ConeProd P Q) where
  toPrecone := instPrecone
  coneNorm x := max (coneNorm x.fst) (coneNorm x.snd)
  coneNorm_smul a x := by
    change max (coneNorm (a • x.fst)) (coneNorm (a • x.snd)) =
      a * max (coneNorm x.fst) (coneNorm x.snd)
    rw [coneNorm_smul, coneNorm_smul, NNReal.mul_sup]
  eq_zero_of_coneNorm_eq_zero x h := by
    change max (coneNorm x.fst) (coneNorm x.snd) = 0 at h
    exact ext
      (eq_zero_of_coneNorm_eq_zero x.fst (le_antisymm ((le_max_left _ _).trans h.le) zero_le))
      (eq_zero_of_coneNorm_eq_zero x.snd (le_antisymm ((le_max_right _ _).trans h.le) zero_le))
  coneNorm_add_le x y := by
    change max (coneNorm (x.fst + y.fst)) (coneNorm (x.snd + y.snd)) ≤
      max (coneNorm x.fst) (coneNorm x.snd) + max (coneNorm y.fst) (coneNorm y.snd)
    exact max_le
      ((coneNorm_add_le x.fst y.fst).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((coneNorm_add_le x.snd y.snd).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  coneNorm_le_add x y := by
    change max (coneNorm x.fst) (coneNorm x.snd) ≤
      max (coneNorm (x.fst + y.fst)) (coneNorm (x.snd + y.snd))
    exact max_le ((coneNorm_le_add x.fst y.fst).trans (le_max_left _ _))
      ((coneNorm_le_add x.snd y.snd).trans (le_max_right _ _))
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    rcases exists_isLUB_of_monotone_unitBall (fun n ↦ (u n).fst) (fun _ _ hmn ↦ (hu hmn).1)
        (fun n ↦ (le_max_left _ _).trans (h1 n)) with ⟨s₁, hs₁, hs₁_norm⟩
    rcases exists_isLUB_of_monotone_unitBall (fun n ↦ (u n).snd) (fun _ _ hmn ↦ (hu hmn).2)
        (fun n ↦ (le_max_right _ _).trans (h1 n)) with ⟨s₂, hs₂, hs₂_norm⟩
    exact ⟨⟨s₁, s₂⟩, isLUB_range_iff.mpr ⟨hs₁, hs₂⟩, max_le hs₁_norm hs₂_norm⟩

/-- The cone norm on `Order.ConeProd P Q` is `max (coneNorm x.fst) (coneNorm x.snd)`. -/
@[simp] theorem coneNorm_eq (x : ConeProd P Q) :
    coneNorm x = max (coneNorm x.fst) (coneNorm x.snd) := by rfl

/-- The first projection `ConeProd P Q → P` as a morphism of positive cones. -/
@[expose] def fstHom : ConeHom (ConeProd P Q) P where
  toFun := fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := isOmegaContinuous_cone_iff.mpr
    ⟨fun _ _ hxy ↦ hxy.1, fun _ _ _ _ hs ↦ (isLUB_range_iff.mp hs).1⟩
  coneNorm_le' _ := le_max_left _ _

/-- The second projection `ConeProd P Q → Q` as a morphism of positive cones. -/
@[expose] def sndHom : ConeHom (ConeProd P Q) Q where
  toFun := snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := isOmegaContinuous_cone_iff.mpr
    ⟨fun _ _ hxy ↦ hxy.2, fun _ _ _ _ hs ↦ (isLUB_range_iff.mp hs).2⟩
  coneNorm_le' _ := le_max_right _ _

/-- Universal pairing morphism `R → ConeProd P Q` induced by `f : ConeHom R P` and
`g : ConeHom R Q`. -/
@[expose] def prodHom {R : Type w} [PositiveCone R] (f : ConeHom R P) (g : ConeHom R Q) :
    ConeHom R (ConeProd P Q) where
  toFun z := ⟨f z, g z⟩
  map_add' x y := ext (f.map_add x y) (g.map_add x y)
  map_smul' a x := ext (f.map_smul a x) (g.map_smul a x)
  omegaContinuous' := by
    rw [isOmegaContinuous_cone_iff]
    refine ⟨fun _ _ hxy ↦ ⟨f.monotone hxy, g.monotone hxy⟩, fun u hu hbdd s hs ↦ ?_⟩
    exact isLUB_range_iff.mpr
      ⟨(isOmegaContinuous_cone_iff.mp f.omegaContinuous).2 u hu hbdd s hs,
       (isOmegaContinuous_cone_iff.mp g.omegaContinuous).2 u hu hbdd s hs⟩
  coneNorm_le' z := max_le (f.coneNorm_le z) (g.coneNorm_le z)

/-- Evaluation of `Order.ConeProd.fstHom`. -/
@[simp] theorem fstHom_apply (x : ConeProd P Q) : fstHom x = x.fst := rfl
/-- Evaluation of `Order.ConeProd.sndHom`. -/
@[simp] theorem sndHom_apply (x : ConeProd P Q) : sndHom x = x.snd := rfl
/-- Evaluation of `Order.ConeProd.prodHom`. -/
@[simp] theorem prodHom_apply {R : Type w} [PositiveCone R] (f : ConeHom R P)
    (g : ConeHom R Q) (z : R) : prodHom f g z = ⟨f z, g z⟩ := rfl

end Cone

end ConeProd

section SeparateContinuity

/-- Addition on `Order.ConeProd P P` is $\omega$-continuous. -/
theorem isOmegaContinuous_add_coneProd (P : Type u) [PositiveCone P] :
    IsOmegaContinuous (fun p : ConeProd P P ↦ p.fst + p.snd) := by
  have hcont : IsOmegaContinuous (ConeProd.orderIsoProd (P := P) (Q := P) : ConeProd P P → P × P) :=
    isOmegaContinuous_iff_isLUB.mpr fun _ _ _ hp ↦
      isLUB_range_prod_iff.mpr (ConeProd.isLUB_range_iff.mp hp)
  exact (isOmegaContinuous_add_prod P).comp hcont

/-- Scalar multiplication on `Order.ConeProd (ULiftCone ℝ≥0) P` is $\omega$-continuous. -/
theorem isOmegaContinuous_smul_coneProd (P : Type u) [PositiveCone P] :
    IsOmegaContinuous (fun p : ConeProd (ULiftCone.{v} ℝ≥0) P ↦ p.fst.down • p.snd) := by
  have hcont : IsOmegaContinuous
      (fun p : ConeProd (ULiftCone.{v} ℝ≥0) P ↦ (p.fst.down, p.snd)) := by
    rw [isOmegaContinuous_iff_isLUB]
    intro u p _ hp
    obtain ⟨h1, h2⟩ := ConeProd.isLUB_range_iff.mp hp
    refine isLUB_range_prod_iff.mpr ⟨⟨?_, fun b hb ↦ ?_⟩, h2⟩
    · rintro _ ⟨n, rfl⟩; exact (ULiftCone.le_iff _ _).mp (h1.1 ⟨n, rfl⟩)
    · exact (ULiftCone.le_iff p.fst (ULiftCone.up b)).mp
        (h1.2 (by rintro _ ⟨n, rfl⟩; exact (ULiftCone.le_iff _ _).mpr (hb ⟨n, rfl⟩)))
  exact (isOmegaContinuous_smul_prod P).comp hcont

/-- If `A ⊆ P` and `B ⊆ Q` are $\omega$-closed, then `ConeProd.orderIsoProd ⁻¹' (A ×ˢ B)` is
$\omega$-closed in `Order.ConeProd P Q`. -/
theorem isOmegaClosed_coneProd_preimage {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]
    {A : Set P} {B : Set Q} (hA : IsOmegaClosed A) (hB : IsOmegaClosed B) :
    IsOmegaClosed (ConeProd.orderIsoProd ⁻¹' (A ×ˢ B)) := by
  obtain ⟨hA1, hA2⟩ := isOmegaClosed_iff.mp hA
  obtain ⟨hB1, hB2⟩ := isOmegaClosed_iff.mp hB
  rw [isOmegaClosed_iff]
  refine ⟨fun _ _ hle hx₂ ↦ ⟨hA1 _ _ hle.1 hx₂.1, hB1 _ _ hle.2 hx₂.2⟩,
    fun u hu hmem hbdd s hs ↦ ?_⟩
  rw [ConeProd.isLUB_range_iff] at hs
  obtain ⟨c, hc⟩ := isConeBounded_iff.mp hbdd
  have hbdd1 : IsConeBounded (Set.range fun n ↦ (u n).fst) := isConeBounded_iff.mpr
    ⟨c, by rintro _ ⟨n, rfl⟩; exact (le_max_left _ _).trans (hc (u n) ⟨n, rfl⟩)⟩
  have hbdd2 : IsConeBounded (Set.range fun n ↦ (u n).snd) := isConeBounded_iff.mpr
    ⟨c, by rintro _ ⟨n, rfl⟩; exact (le_max_right _ _).trans (hc (u n) ⟨n, rfl⟩)⟩
  exact ⟨hA2 _ (fun _ _ hmn ↦ (hu hmn).1) (fun n ↦ (hmem n).1) hbdd1 s.fst hs.1,
    hB2 _ (fun _ _ hmn ↦ (hu hmn).2) (fun n ↦ (hmem n).2) hbdd2 s.snd hs.2⟩

/-- The product set `{p : ConeProd P Q | p.fst ∈ A ∧ p.snd ∈ B}` of two $\omega$-closed subsets
is $\omega$-closed in `Order.ConeProd P Q`. -/
theorem isOmegaClosed_coneProd_set {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]
    {A : Set P} {B : Set Q} (hA : IsOmegaClosed A) (hB : IsOmegaClosed B) :
    IsOmegaClosed {p : ConeProd P Q | p.fst ∈ A ∧ p.snd ∈ B} :=
  isOmegaClosed_coneProd_preimage hA hB

/-- Separate $\omega$-continuity on a product of preorders implies joint $\omega$-continuity. -/
theorem isOmegaContinuous_prod_of_separate {α : Type u} {β : Type v} {γ : Type w}
    [Preorder α] [Preorder β] [Preorder γ] (f : α × β → γ)
    (hf₁ : ∀ y : β, IsOmegaContinuous (fun x : α ↦ f (x, y)))
    (hf₂ : ∀ x : α, IsOmegaContinuous (fun y : β ↦ f (x, y))) :
    IsOmegaContinuous f := by
  have hf_mono : Monotone f := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩ ↦
    ((hf₁ y₁).monotone hx).trans ((hf₂ x₂).monotone hy)
  rw [isOmegaContinuous_iff_isLUB]
  intro u ⟨s₁, s₂⟩ hu hlu
  have hu₁ : Monotone fun n ↦ (u n).1 := fun _ _ hmn ↦ (hu hmn).1
  have hu₂ : Monotone fun n ↦ (u n).2 := fun _ _ hmn ↦ (hu hmn).2
  obtain ⟨hlu₁, hlu₂⟩ := isLUB_range_prod_iff.mp hlu
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hf_mono (hlu.1 ⟨n, rfl⟩), fun w hw ↦ ?_⟩
  have h_ns₂_le : ∀ n : ℕ, f ((u n).1, s₂) ≤ w := fun n ↦ by
    refine (isOmegaContinuous_iff_isLUB.mp (hf₂ (u n).1) hu₂ hlu₂).2 ?_
    rintro _ ⟨k, rfl⟩
    rcases le_total n k with hle | hle
    · exact (hf_mono (a := ((u n).1, (u k).2)) (b := u k) ⟨hu₁ hle, le_rfl⟩).trans (hw ⟨k, rfl⟩)
    · exact (hf_mono (a := ((u n).1, (u k).2)) (b := u n) ⟨le_rfl, hu₂ hle⟩).trans (hw ⟨n, rfl⟩)
  exact (isOmegaContinuous_iff_isLUB.mp (hf₁ s₂) hu₁ hlu₁).2 (fun _ ⟨n, hn⟩ ↦ hn ▸ h_ns₂_le n)

/-- **Separate $\omega$-continuity implies joint $\omega$-continuity** on `A × B` for subsets
`A ⊆ P`, `B ⊆ Q` of positive cones. -/
theorem isOmegaContinuous_of_separate {P : Type u} {Q : Type v} {R : Type w}
    [PositiveCone P] [PositiveCone Q] [PositiveCone R] {A : Set P} {B : Set Q}
    (f : A × B → R) (hf₁ : ∀ y : B, IsOmegaContinuous (fun x : A ↦ f (x, y)))
    (hf₂ : ∀ x : A, IsOmegaContinuous (fun y : B ↦ f (x, y))) :
    IsOmegaContinuous f :=
  isOmegaContinuous_prod_of_separate f hf₁ hf₂

/-- Separate $\omega$-continuity on `Order.ConeProd` subtypes implies joint $\omega$-continuity
on `{p : ConeProd P Q | p.fst ∈ A ∧ p.snd ∈ B}`. -/
theorem isOmegaContinuous_of_separate_coneProd {P : Type u} {Q : Type v} {R : Type w}
    [PositiveCone P] [PositiveCone Q] [PositiveCone R] {A : Set P} {B : Set Q}
    (f : {p : ConeProd P Q // p.fst ∈ A ∧ p.snd ∈ B} → R)
    (hf₁ : ∀ y : B, IsOmegaContinuous (fun x : A ↦ f ⟨⟨x.1, y.1⟩, x.2, y.2⟩))
    (hf₂ : ∀ x : A, IsOmegaContinuous (fun y : B ↦ f ⟨⟨x.1, y.1⟩, x.2, y.2⟩)) :
    IsOmegaContinuous f := by
  let g : A × B → R := fun p ↦ f ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
  let e : {p : ConeProd P Q // p.fst ∈ A ∧ p.snd ∈ B} ≃o A × B :=
    { toFun := fun p ↦ (⟨p.1.fst, p.2.1⟩, ⟨p.1.snd, p.2.2⟩)
      invFun := fun p ↦ ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have he : IsOmegaContinuous e := by
    rw [isOmegaContinuous_iff_isLUB]; intro u s _ hs
    simpa [Set.range_comp] using (OrderIso.isLUB_image' (f := e)).mpr hs
  exact (isOmegaContinuous_of_separate g hf₁ hf₂).comp he

end SeparateContinuity

/-! ### 6. Small Products of Positive Cones (`Order.ConePi`) and `HasProducts` -/

/-- The $\ell^\infty$-product of a family of positive cones `P : I → Type u`: elements are
dependent functions `x : ∀ i, P i` with cone-bounded norm family `fun i ↦ coneNorm (x i)`,
equipped with componentwise algebraic operations, componentwise order, and supremum norm
`sSup (Set.range fun i ↦ coneNorm (x i))`. -/
structure ConePi {I : Type w} (P : I → Type u) [∀ i, PositiveCone (P i)] :
    Type (max w u) where
  /-- The underlying dependent function. -/
  toFun : ∀ i, P i
  /-- Uniform norm bound across all coordinates. -/
  bdd : IsConeBounded (Set.range fun i ↦ coneNorm (toFun i))

namespace ConePi

section Algebraic
variable {I : Type w} {P : I → Type u} [∀ i, PositiveCone (P i)]

/-- Extensionality for `Order.ConePi`. -/
@[ext] theorem ext {x y : ConePi P} (h : x.toFun = y.toFun) : x = y := by
  cases x; cases y; congr

/-- Construct an element of `Order.ConePi P` from a norm-bounded dependent family. -/
@[expose]
def mk' (x : ∀ i, P i) (hx : ∃ c : ℝ≥0, ∀ i : I, coneNorm (x i) ≤ c) : ConePi P where
  toFun := x
  bdd := isConeBounded_iff.mpr <| let ⟨c, hc⟩ := hx; ⟨c, by rintro _ ⟨i, rfl⟩; exact hc i⟩

/-- Coordinate evaluation of `Order.ConePi.mk'`. -/
@[simp] theorem mk'_toFun (x : ∀ i, P i) (hx : ∃ c : ℝ≥0, ∀ i : I, coneNorm (x i) ≤ c)
    (i : I) : (mk' x hx).toFun i = x i := rfl

/-- Uniform norm bound extracted from an element of `Order.ConePi P`. -/
theorem exists_norm_le (x : ConePi P) : ∃ c : ℝ≥0, ∀ i : I, coneNorm (x.toFun i) ≤ c :=
  let ⟨c, hc⟩ := isConeBounded_iff.mp x.bdd; ⟨c, fun i ↦ hc _ ⟨i, rfl⟩⟩

/-- `BddAbove` for the range of coordinate norms of an element of `Order.ConePi P`. -/
theorem bddAbove_range_coneNorm (x : ConePi P) :
    BddAbove (Set.range fun i ↦ coneNorm (x.toFun i)) :=
  let ⟨c, hc⟩ := x.exists_norm_le; ⟨c, by rintro _ ⟨i, rfl⟩; exact hc i⟩

/-- `AddCommMonoid` instance on `Order.ConePi P`. -/
instance instAddCommMonoid : AddCommMonoid (ConePi P) where
  zero := mk' 0 ⟨0, fun _ ↦ by simp⟩
  add x y := mk' (fun i ↦ x.toFun i + y.toFun i) <| by
    rcases x.exists_norm_le with ⟨c₁, hc₁⟩; rcases y.exists_norm_le with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun i ↦ (coneNorm_add_le _ _).trans (add_le_add (hc₁ i) (hc₂ i))⟩
  add_assoc x y z := ext (funext fun i ↦ add_assoc (x.toFun i) (y.toFun i) (z.toFun i))
  zero_add x := ext (funext fun i ↦ zero_add (x.toFun i))
  add_zero x := ext (funext fun i ↦ add_zero (x.toFun i))
  nsmul n x := mk' (fun i ↦ n • x.toFun i) <| by
    rcases x.exists_norm_le with ⟨c, hc⟩
    exact ⟨n * c, fun i ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0, coneNorm_smul]; exact mul_le_mul_right (hc i) _⟩
  nsmul_zero x := ext (funext fun i ↦ zero_nsmul (x.toFun i))
  nsmul_succ n x := ext (funext fun i ↦ succ_nsmul (x.toFun i) n)
  add_comm x y := ext (funext fun i ↦ add_comm (x.toFun i) (y.toFun i))

/-- Coordinate of `0` in `ConePi P`. -/
@[simp] theorem zero_toFun (i : I) : (0 : ConePi P).toFun i = 0 := by rfl
/-- Coordinate of a sum in `ConePi P`. -/
@[simp] theorem add_toFun (x y : ConePi P) (i : I) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl
/-- Coordinate of an `ℕ`-multiple in `ConePi P`. -/
@[simp] theorem nsmul_toFun (n : ℕ) (x : ConePi P) (i : I) :
    (n • x).toFun i = n • x.toFun i := by rfl

/-- `ℝ≥0`-semimodule instance on `Order.ConePi P`. -/
instance instModule : Module ℝ≥0 (ConePi P) where
  smul a x := mk' (fun i ↦ a • x.toFun i) <| by
    rcases x.exists_norm_le with ⟨c, hc⟩
    exact ⟨a * c, fun i ↦ by simpa [coneNorm_smul] using mul_le_mul_right (hc i) a⟩
  one_smul x := ext (funext fun i ↦ one_smul ℝ≥0 (x.toFun i))
  mul_smul a b x := ext (funext fun i ↦ mul_smul a b (x.toFun i))
  smul_zero a := ext (funext fun _ ↦ smul_zero a)
  smul_add a x y := ext (funext fun i ↦ smul_add a (x.toFun i) (y.toFun i))
  add_smul a b x := ext (funext fun i ↦ add_smul a b (x.toFun i))
  zero_smul x := ext (funext fun i ↦ zero_smul ℝ≥0 (x.toFun i))

/-- Coordinate of an `ℝ≥0`-scalar multiple in `ConePi P`. -/
@[simp] theorem smul_toFun (a : ℝ≥0) (x : ConePi P) (i : I) :
    (a • x).toFun i = a • x.toFun i := by rfl

/-- Componentwise partial order on `Order.ConePi P`. -/
instance instPartialOrder : PartialOrder (ConePi P) where
  le x y := ∀ i : I, x.toFun i ≤ y.toFun i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i := (h₁ i).trans (h₂ i)
  le_antisymm _ _ h₁ h₂ := ext (funext fun i ↦ (h₁ i).antisymm (h₂ i))

/-- Order characterization in `Order.ConePi P`. -/
@[simp] theorem le_iff (x y : ConePi P) : x ≤ y ↔ ∀ i : I, x.toFun i ≤ y.toFun i := Iff.rfl

/-- Componentwise `Precone` instance on `Order.ConePi P`. -/
instance instPrecone : Precone (ConePi P) where
  add_left_cancel' _ _ _ h :=
    ext (funext fun i ↦ Precone.add_left_cancel (congrFun (congrArg toFun h) i))
  eq_zero_of_add_eq_zero _ _ h :=
    ext (funext fun i ↦ Precone.eq_zero_of_add_eq_zero _ _ (congrFun (congrArg toFun h) i))
  le_iff_exists_add x y := by
    constructor
    · intro hle; rcases y.exists_norm_le with ⟨c, hc⟩
      refine ⟨mk' (fun i ↦ Precone.coneSub (y.toFun i) (x.toFun i) (hle i))
        ⟨c, fun i ↦ (coneNorm_mono (Precone.coneSub_le (hle i))).trans (hc i)⟩,
        ext (funext fun i ↦ (Precone.add_coneSub_cancel (y.toFun i) (x.toFun i) (hle i)).symm)⟩
    · rintro ⟨c, hc⟩ i
      exact (Precone.le_iff_exists_add (x.toFun i) (y.toFun i)).mpr
        ⟨c.toFun i, congrFun (congrArg toFun hc) i⟩

private theorem sSup_range_le_iff (x : ConePi P) (c : ℝ≥0) :
    sSup (Set.range fun i ↦ coneNorm (x.toFun i)) ≤ c ↔ ∀ i : I, coneNorm (x.toFun i) ≤ c := by
  by_cases hI : Nonempty I
  · rw [csSup_le_iff x.bddAbove_range_coneNorm ⟨coneNorm (x.toFun hI.some), hI.some, rfl⟩]
    exact ⟨fun h i ↦ h _ ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩
  · have : IsEmpty I := not_nonempty_iff.mp hI
    rw [Set.range_eq_empty, csSup_empty, bot_eq_zero]
    exact ⟨fun _ i ↦ (IsEmpty.false i).elim, fun _ ↦ zero_le⟩

private theorem le_sSup_range (x : ConePi P) (i : I) :
    coneNorm (x.toFun i) ≤ sSup (Set.range fun i ↦ coneNorm (x.toFun i)) :=
  le_csSup x.bddAbove_range_coneNorm ⟨i, rfl⟩

/-- `PositiveCone` instance on `Order.ConePi P` with supremum norm
`sSup (Set.range fun i ↦ coneNorm (x.toFun i))`. -/
noncomputable instance instPositiveCone : PositiveCone (ConePi P) where
  toPrecone := instPrecone
  coneNorm x := sSup (Set.range fun i ↦ coneNorm (x.toFun i))
  coneNorm_smul a x := by
    refine le_antisymm ?_ ?_
    · rw [sSup_range_le_iff]; intro i
      change coneNorm (a • x.toFun i) ≤ a * sSup (Set.range fun i ↦ coneNorm (x.toFun i))
      rw [coneNorm_smul]; exact mul_le_mul_right (le_sSup_range x i) a
    · by_cases ha : a = 0
      · subst ha; simp
      · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
        rw [← le_inv_mul_iff₀ ha_pos, sSup_range_le_iff]; intro i
        exact (le_inv_mul_iff₀ ha_pos).mpr (by simpa [coneNorm_smul] using le_sSup_range (a • x) i)
  eq_zero_of_coneNorm_eq_zero x h := by
    ext i; rw [zero_toFun, ← coneNorm_eq_zero_iff]
    exact le_antisymm ((le_sSup_range x i).trans h.le) zero_le
  coneNorm_add_le x y := by
    rw [sSup_range_le_iff]; intro i
    exact (coneNorm_add_le _ _).trans (add_le_add (le_sSup_range x i) (le_sSup_range y i))
  coneNorm_le_add x y := by
    rw [sSup_range_le_iff]; intro i
    exact (coneNorm_le_add _ _).trans (le_sSup_range (x + y) i)
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    have hex_i : ∀ i : I, ∃ s : P i, IsLUB (Set.range fun n ↦ (u n).toFun i) s ∧ coneNorm s ≤ 1 :=
      fun i ↦ exists_isLUB_of_monotone_unitBall (fun n ↦ (u n).toFun i)
        (fun _ _ hmn ↦ hu hmn i) fun n ↦ (le_sSup_range (u n) i).trans (h1 n)
    choose s hs_lub hs_norm using hex_i
    refine ⟨mk' s ⟨1, hs_norm⟩,
      ⟨by rintro _ ⟨n, rfl⟩ i; exact (hs_lub i).1 ⟨n, rfl⟩,
       fun y hy i ↦ (hs_lub i).2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩ i)⟩,
      (sSup_range_le_iff _ 1).mpr hs_norm⟩

/-- Defining formula for `coneNorm` on `Order.ConePi P`. -/
theorem coneNorm_def (x : ConePi P) :
    coneNorm x = sSup (Set.range fun i ↦ coneNorm (x.toFun i)) := by rfl

/-- Coordinate norms are bounded by `coneNorm x` in `Order.ConePi P`. -/
theorem coneNorm_apply_le (x : ConePi P) (i : I) :
    coneNorm (x.toFun i) ≤ coneNorm x := le_sSup_range x i

/-- `coneNorm x ≤ c` in `Order.ConePi P` if and only if `∀ i, coneNorm (x.toFun i) ≤ c`. -/
theorem coneNorm_le_iff (x : ConePi P) (c : ℝ≥0) :
    coneNorm x ≤ c ↔ ∀ i : I, coneNorm (x.toFun i) ≤ c := sSup_range_le_iff x c

/-- When the index type `I` is empty, `coneNorm x = 0` for all `x : ConePi P`. -/
@[simp] theorem coneNorm_of_isEmpty [IsEmpty I] (x : ConePi P) : coneNorm x = 0 :=
  le_antisymm ((coneNorm_le_iff x 0).mpr fun i ↦ (IsEmpty.false i).elim) zero_le

/-- When the index type `I` is empty, `Order.ConePi P` has a unique element (`0`). -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (ConePi P) where
  default := 0
  uniq _ := ext (funext fun i ↦ (IsEmpty.false i).elim)

/-- Sequence least upper bounds in `Order.ConePi P` are computed componentwise. -/
theorem isLUB_iff {u : ℕ → ConePi P} {x : ConePi P} :
    IsLUB (Set.range u) x ↔ ∀ i : I, IsLUB (Set.range fun n ↦ (u n).toFun i) (x.toFun i) := by
  classical
  constructor
  · intro hx i
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hx.1 ⟨n, rfl⟩ i, fun b hb ↦ ?_⟩
    have hupd_bdd : ∃ c : ℝ≥0, ∀ j : I, coneNorm (Function.update x.toFun i b j) ≤ c := by
      rcases x.exists_norm_le with ⟨c₀, hc₀⟩
      refine ⟨max c₀ (coneNorm b), fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using (hc₀ j).trans (le_max_left _ _)
    let y : ConePi P := mk' (Function.update x.toFun i b) hupd_bdd
    have hy_ub : y ∈ upperBounds (Set.range u) := by
      rintro _ ⟨n, rfl⟩ j
      by_cases hj : j = i
      · subst hj; simpa [y, mk'_toFun] using hb ⟨n, rfl⟩
      · simpa [y, mk'_toFun, hj] using hx.1 ⟨n, rfl⟩ j
    simpa [y, mk'_toFun] using hx.2 hy_ub i
  · intro h
    exact ⟨by rintro _ ⟨n, rfl⟩ i; exact (h i).1 ⟨n, rfl⟩,
      fun y hy i ↦ (h i).2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩ i)⟩

/-- Projection morphism `Order.ConePi.proj i : ConeHom (ConePi P) (P i)`. -/
@[expose] def proj (i : I) : ConeHom (ConePi P) (P i) where
  toFun x := x.toFun i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := isOmegaContinuous_cone_iff.mpr
    ⟨fun _ _ hxy ↦ hxy i, fun _ _ _ _ hx ↦ (isLUB_iff.mp hx) i⟩
  coneNorm_le' x := coneNorm_apply_le x i

/-- Evaluation of `Order.ConePi.proj`. -/
@[simp] theorem proj_apply (i : I) (x : ConePi P) : proj i x = x.toFun i := rfl

/-- Universal tuple morphism `Order.ConePi.lift f : ConeHom Q (ConePi P)` induced by a family of
morphisms `f : ∀ i, ConeHom Q (P i)`. -/
@[expose] def lift {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom Q (P i)) :
    ConeHom Q (ConePi P) where
  toFun y := mk' (fun i ↦ f i y) ⟨coneNorm y, fun i ↦ (f i).coneNorm_le y⟩
  map_add' y₁ y₂ := ext (funext fun i ↦ (f i).map_add y₁ y₂)
  map_smul' a y := ext (funext fun i ↦ (f i).map_smul a y)
  omegaContinuous' := by
    rw [isOmegaContinuous_cone_iff]
    refine ⟨fun _ _ hy i ↦ (f i).monotone hy, fun u hu hbdd y hy ↦ isLUB_iff.mpr fun i ↦ ?_⟩
    simpa [Function.comp_def] using
      (isOmegaContinuous_cone_iff.mp (f i).omegaContinuous).2 u hu hbdd y hy
  coneNorm_le' y := (coneNorm_le_iff _ _).mpr fun i ↦ (f i).coneNorm_le y

/-- Evaluation of `Order.ConePi.lift`. -/
@[simp] theorem lift_apply {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom Q (P i))
    (y : Q) (i : I) : (lift f y).toFun i = f i y := rfl

/-- Projections after `Order.ConePi.lift` recover the defining family. -/
@[simp] theorem proj_comp_lift {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom Q (P i))
    (i : I) : (proj i).comp (lift f) = f i := ConeHom.ext fun _ ↦ rfl

/-- Uniqueness of morphisms into `Order.ConePi P`. -/
theorem eq_lift_of_proj_comp_eq {Q : Type v} [PositiveCone Q] (f : ∀ i : I, ConeHom Q (P i))
    {g : ConeHom Q (ConePi P)} (hg : ∀ i : I, (proj i).comp g = f i) : g = lift f :=
  ConeHom.ext fun y ↦ ext (funext fun i ↦ DFunLike.congr_fun (hg i) y)

end Algebraic

end ConePi

/-- Small products exist in `Order.PositiveConeCat.{u}`, realized by `Order.ConePi` and its
canonical projections `Order.ConePi.proj`. -/
noncomputable instance PositiveConeCat.instHasProducts :
    HasProducts.{u} PositiveConeCat.{u} :=
  hasProducts_of_limit_fans
    (fun {I} F ↦ Fan.mk (PositiveConeCat.of (ConePi fun i : I ↦ (F i : Type u)))
      fun i ↦ PositiveConeCat.ofHom (ConePi.proj i))
    (fun {I} F ↦ Fan.IsLimit.mk _
      (fun s ↦ PositiveConeCat.ofHom (ConePi.lift fun i ↦ (s.proj i).hom))
      (fun _ _ ↦ PositiveConeCat.hom_ext fun _ ↦ rfl)
      (fun s m hm ↦ PositiveConeCat.hom_ext fun x ↦ ConePi.ext (funext fun i ↦ by
        have hmi := congrArg (fun k : s.pt ⟶ PositiveConeCat.of (F i) ↦ k.hom x) (hm i)
        exact show (m.hom x).toFun i = (s.proj i).hom x from hmi)))

/-! ### 7. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `(ULiftCone.up 1, ULiftCone.up 0)` is a nonzero element of
`ConeProd unitCone.{u} unitCone.{u}` with cone norm `1`. -/
theorem coneProd_unitCone_one_ne_zero :
    (ConeProd.mk (ULiftCone.up (1 : ℝ≥0)) (ULiftCone.up (0 : ℝ≥0)) :
      ConeProd unitCone.{u} unitCone.{u}) ≠ 0 ∧
      coneNorm (ConeProd.mk (ULiftCone.up (1 : ℝ≥0)) (ULiftCone.up (0 : ℝ≥0)) :
        ConeProd unitCone.{u} unitCone.{u}) = 1 := by
  refine ⟨fun h ↦ unitCone_one_ne_zero (congrArg ConeProd.fst h), ?_⟩
  rw [ConeProd.coneNorm_eq]
  change max (coneNorm (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}))
      (coneNorm (ULiftCone.up (0 : ℝ≥0) : unitCone.{u})) = 1
  have h0 : (ULiftCone.up (0 : ℝ≥0) : unitCone.{u}) = 0 := rfl
  rw [coneNorm_unitCone_one, h0, coneNorm_zero]; norm_num

/-- Non-vacuity witness: the constant family `fun _ : PUnit.{u + 1} ↦ ULiftCone.up 1` defines a
nonzero element of `ConePi (fun _ : PUnit.{u + 1} ↦ unitCone.{u})` with cone norm `1`. -/
theorem conePi_unitCone_const_one_ne_zero :
    (ConePi.mk' (fun _ : PUnit.{u + 1} ↦ (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}))
      ⟨1, fun _ ↦ le_of_eq coneNorm_unitCone_one.{u}⟩) ≠ 0 ∧
      coneNorm (ConePi.mk' (fun _ : PUnit.{u + 1} ↦ (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}))
        ⟨1, fun _ ↦ le_of_eq coneNorm_unitCone_one.{u}⟩) = 1 := by
  let x : ConePi (fun _ : PUnit.{u + 1} ↦ (unitCone.{u} : Type u)) :=
    ConePi.mk' (fun _ ↦ (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}))
      ⟨1, fun _ ↦ le_of_eq coneNorm_unitCone_one.{u}⟩
  refine ⟨fun h ↦ unitCone_one_ne_zero (congrFun (congrArg ConePi.toFun h) PUnit.unit), ?_⟩
  refine le_antisymm ((ConePi.coneNorm_le_iff x 1).mpr fun _ ↦
    le_of_eq coneNorm_unitCone_one.{u}) ?_
  have h1 := ConePi.coneNorm_apply_le x PUnit.unit
  change coneNorm (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}) ≤ coneNorm x at h1
  rwa [coneNorm_unitCone_one.{u}] at h1

/-- Non-vacuity witness: the identity map on `unitCone.{u}` has operator cone norm `1`. -/
theorem coneLinearMap_id_unitCone_coneNorm :
    coneNorm (ConeLinearMap.id unitCone.{u}) = 1 := by
  have he : (𝟙 unitCone.{u} : unitCone.{u} ⟶ unitCone.{u}).hom.toConeLinearMap =
      ConeLinearMap.id unitCone.{u} := rfl
  rw [← he]
  have : Nontrivial unitCone.{u} := ⟨⟨ULiftCone.up 1, 0, unitCone_one_ne_zero⟩⟩
  exact PositiveConeCat.coneNorm_iso_eq_one (Iso.refl unitCone.{u})

/-- Non-vacuity witness: `ULiftCone.down` defines a dual functional on `unitCone.{u}` with
cone norm `1`. -/
theorem coneDual_unitCone_eval_coneNorm :
    ∃ ℓ : ConeDual unitCone.{u}, ℓ ≠ 0 ∧ coneNorm ℓ = 1 := by
  let ℓ : ConeDual unitCone.{u} :=
    { toFun := fun x : unitCone.{u} ↦ x.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      omegaContinuous' := isOmegaContinuous_cone_iff.mpr
        ⟨fun _ _ h ↦ h, fun _ _ _ _ hs ↦
          ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hs.1 ⟨n, rfl⟩, fun _ hw ↦ hs.2 fun _ ⟨n, hn⟩ ↦ hn ▸ hw ⟨n, rfl⟩⟩⟩ }
  refine ⟨ℓ, fun h ↦ one_ne_zero (DFunLike.congr_fun h (ULiftCone.up (1 : ℝ≥0))), ?_⟩
  rw [coneNorm_coneDual_eq]
  refine le_antisymm (coneDualNorm_le_of_forall_unitBall fun x hx ↦
    (ULiftCone.coneNorm_eq _).symm.trans_le (mem_unitBall_iff.mp hx)) ?_
  rw [coneDualNorm_def]
  refine le_csSup ⟨1, fun r ⟨x, hx, hr⟩ ↦ hr ▸
    (ULiftCone.coneNorm_eq _).symm.trans_le (mem_unitBall_iff.mp hx)⟩ ?_
  refine ⟨(ULiftCone.up (1 : ℝ≥0) : unitCone.{u}), ?_, rfl⟩
  exact (mem_unitBall_iff (x := (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}))).mpr
    (le_of_eq coneNorm_unitCone_one.{u})

end Order
