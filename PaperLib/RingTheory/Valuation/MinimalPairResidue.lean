module

public import PaperLib.FieldTheory.Transcendence.Ruled
public import PaperLib.RingTheory.Valuation.MinimalPairExt

import PaperLib.RingTheory.Valuation.FundamentalInequality
import PaperLib.RingTheory.Valuation.GaloisDefect
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.GroupTheory.Index

/-!
# Shifted Gauß Structure, Minimal Order, and Residue Field of Minimal Pairs

This module develops the structural theory of minimal pairs `(α, γ)` on simple transcendental
extensions, proving the shifted Gauß theorem, characterizing the ramification index via the
minimal order `e`, computing the residue field `F(X)v = Fv(Z)` (and `[APZ1, Corollary 2.3]`
`k(X)v = k(α)v(Z')`), and establishing the Gauß valuation criterion:

- `AddValuation.IsMinimalPair.exists_pos_nsmul_mem_valueGroup`,
  `AddValuation.IsMinimalPair.minOrder`, `minOrder_def`, `minOrder_pos`,
  `minOrder_nsmul_mem`, `nsmul_mem_valueGroup_iff`, `zsmul_mem_valueGroup_iff`: minimal positive
  multiple `e` of `γ` lying in the base value group.
- `AddValuation.IsMinimalPair.aeval_eq_inf_taylor`, `taylor_coeff_add_nsmul_nonneg`,
  `minOrder_dvd_of_taylor_coeff_add_nsmul_eq_zero`, `minOrder_nsmul_mem_valueGroup_base`:
  shifted Gauß valuation formula on `F[X]` and divisibility of valuations.
- `AddValuation.IsMinimalPair.ramificationIndexOver_eq_minOrder`,
  `ramificationIndex_eq_minOrder`: equality `e(w|_{F⟮X⟯} / w|_F) = minOrder w F γ`.
- `AddValuation.IsMinimalPair.transcendental_residue_mul_sub_pow`,
  `residueIntermediateField_adjoin_eq`,
  `exists_transcendental_residueIntermediateField_adjoin_eq`: residue field `F(X)v = Fv(Z)` when
  `α ∈ F`, and the APZ simple-transcendental residue characterization `k(X)v = k(α)v(Z')` for
  arbitrary minimal pairs `(α, γ)`.
- `AddValuation.IsMinimalPair.aeval_residue_mem_adjoin`, `isGaussValuation_iff`,
  `isGaussValuation_iff_isMinimalPair_zero`, `val_eq_of_not_isGaussValuation`: residue ring
  membership and Gauß valuation criteria.

## Main declarations

- `AddValuation.IsMinimalPair.exists_pos_nsmul_mem_valueGroup`,
  `AddValuation.IsMinimalPair.minOrder`, `AddValuation.IsMinimalPair.minOrder_def`,
  `AddValuation.IsMinimalPair.minOrder_pos`, `AddValuation.IsMinimalPair.minOrder_nsmul_mem`,
  `AddValuation.IsMinimalPair.nsmul_mem_valueGroup_iff`,
  `AddValuation.IsMinimalPair.zsmul_mem_valueGroup_iff`: minimal order `e`.
- `AddValuation.IsMinimalPair.aeval_eq_inf_taylor`,
  `AddValuation.IsMinimalPair.taylor_coeff_add_nsmul_nonneg`,
  `AddValuation.IsMinimalPair.minOrder_dvd_of_taylor_coeff_add_nsmul_eq_zero`,
  `AddValuation.IsMinimalPair.minOrder_nsmul_mem_valueGroup_base`,
  `AddValuation.IsMinimalPair.ramificationIndexOver_eq_minOrder`,
  `AddValuation.IsMinimalPair.ramificationIndex_eq_minOrder`: shifted Gauß formula and
  ramification index.
- `AddValuation.IsMinimalPair.transcendental_residue_mul_sub_pow`,
  `AddValuation.IsMinimalPair.residueIntermediateField_adjoin_eq`,
  `AddValuation.IsMinimalPair.exists_transcendental_residueIntermediateField_adjoin_eq`,
  `AddValuation.IsMinimalPair.aeval_residue_mem_adjoin`,
  `AddValuation.IsMinimalPair.isGaussValuation_iff`,
  `AddValuation.IsMinimalPair.isGaussValuation_iff_isMinimalPair_zero`,
  `AddValuation.IsMinimalPair.val_eq_of_not_isGaussValuation`: residue field generation and
  Gauß criteria.
-/

public section

open IsLocalRing Polynomial
open scoped Cardinal IntermediateField

namespace AddValuation

namespace IsMinimalPair

section Helpers

private lemma add_coe_eq_add_coe_iff {Γ : Type*} [AddCommGroup Γ] {a b : WithTop Γ} (g : Γ) :
    a + (g : WithTop Γ) = b + (g : WithTop Γ) ↔ a = b := by
  cases a <;> cases b <;> simp [← WithTop.coe_add]

private lemma map_multiset_prod_map {α R Γ₀ : Type*} [CommRing R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] (w : AddValuation R Γ₀) (m : Multiset α)
    (f : α → R) : w (m.map f).prod = (m.map (fun x ↦ w (f x))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [w.map_mul, ih]

private lemma coe_sub_coe_ne_top_of_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {a b : WithTop Γ} (ha : a ≠ ⊤) (h : a < b) : 0 < b - a := by
  lift a to Γ using ha
  cases b with
  | top => simp
  | coe β =>
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero, WithTop.coe_lt_coe,
      sub_pos]
    exact WithTop.coe_lt_coe.mp h

private lemma aeval_eq_prod_roots_of_splits {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (Kbar : IntermediateField k Ω) (f : k[X])
    (hs : (f.map (algebraMap k Kbar)).Splits) (x : Ω) :
    Polynomial.aeval x f = ((f.map (algebraMap k Kbar)).leadingCoeff : Ω) *
      ((f.map (algebraMap k Kbar)).roots.map fun β : Kbar ↦ x - (β : Ω)).prod := by
  have h1 : Polynomial.aeval x f = Polynomial.aeval x (f.map (algebraMap k Kbar)) := by
    simp [Polynomial.aeval_map_algebraMap]
  rw [h1]
  conv_lhs => rw [hs.eq_prod_roots]
  rw [Polynomial.aeval_mul, Polynomial.aeval_C]
  congr 1
  change Polynomial.aeval x
    ((f.map (algebraMap k Kbar)).roots.map fun β ↦ Polynomial.X - Polynomial.C β).prod = _
  induction (f.map (algebraMap k Kbar)).roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma aeval_coe_eq_eval_map {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (Kbar : IntermediateField k Ω) (f : k[X]) (β : Kbar) :
    Polynomial.aeval (β : Ω) f = (((f.map (algebraMap k Kbar)).eval β : Kbar) : Ω) := by
  change Polynomial.aeval (Kbar.val β) f = Kbar.val ((f.map (algebraMap k Kbar)).eval β)
  rw [Polynomial.aeval_algHom_apply Kbar.val β f]
  exact congrArg Kbar.val (by simp [Polynomial.aeval_def, Polynomial.eval_map])

private lemma transcendental_of_isAlgebraic_base {k F Ω : Type*} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [Algebra.IsAlgebraic k F]
    {X : Ω} (hX : Transcendental k X) : Transcendental F X :=
  fun halg ↦ hX (isAlgebraic_iff_isIntegral.mpr (isIntegral_trans X halg.isIntegral))

private lemma isAlgebraic_extendScalars_adjoin_simple {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F] (X : Ω) :
    Algebra.IsAlgebraic ↥(k⟮X⟯ : IntermediateField k Ω)
      ↥(IntermediateField.extendScalars (show (k⟮X⟯ : IntermediateField k Ω) ≤
        F⟮X⟯.restrictScalars k from IntermediateField.adjoin_simple_le_iff.mpr
          (IntermediateField.mem_adjoin_simple_self F X))) := by
  let L : IntermediateField k Ω := F⟮X⟯.restrictScalars k
  let hkX : (k⟮X⟯ : IntermediateField k Ω) ≤ L := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_simple_self F X)
  let M := IntermediateField.extendScalars hkX
  let Kbar := _root_.algebraicClosure ↥(k⟮X⟯ : IntermediateField k Ω) Ω
  let N : IntermediateField F Ω :=
    { Kbar.toSubfield with
      algebraMap_mem' := fun y ↦ mem_algebraicClosure_iff.mpr
        (((Algebra.IsAlgebraic.isAlgebraic (R := k) y).algHom F.val).tower_top _) }
  have hle : F⟮X⟯ ≤ N := IntermediateField.adjoin_simple_le_iff.mpr
    (Kbar.algebraMap_mem ⟨X, IntermediateField.mem_adjoin_simple_self k X⟩)
  exact ⟨fun x ↦ ((isIntegral_algHom_iff M.val M.val.injective).mp
    (mem_algebraicClosure_iff'.mp (hle (show M.val x ∈ F⟮X⟯ from x.2)))).isAlgebraic⟩

private lemma aeval_ratFunc_eq {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {X : Ω} (hXF : Transcendental F X) (x : (F⟮X⟯ : IntermediateField F Ω)) :
    let q : RatFunc F := (RatFunc.algEquivOfTranscendental X hXF).symm x
    (x : Ω) = Polynomial.aeval X q.num / Polynomial.aeval X q.denom ∧
      (x ≠ 0 → q.num ≠ 0) := by
  intro q
  have hx_eq : (x : Ω) = Polynomial.aeval X q.num / Polynomial.aeval X q.denom := by
    have h1 : ((RatFunc.algEquivOfTranscendental X hXF q : (F⟮X⟯ : IntermediateField F Ω)) : Ω) =
        (x : Ω) :=
      congrArg Subtype.val ((RatFunc.algEquivOfTranscendental X hXF).apply_symm_apply x)
    exact h1 ▸ RatFunc.algEquivOfTranscendental_apply X hXF q
  exact ⟨hx_eq, fun hx0 h0 ↦ hx0 <| Subtype.ext <| by
    rw [hx_eq, h0, _root_.map_zero, zero_div, ZeroMemClass.coe_zero]⟩

private lemma aeval_ne_zero_of_transcendental {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {X : Ω} (hXF : Transcendental F X) {f : F[X]} (hf0 : f ≠ 0) :
    Polynomial.aeval X f ≠ 0 :=
  fun h0 ↦ hf0 (transcendental_iff_injective.mp hXF (h0.trans (_root_.map_zero _).symm))

private lemma adjoin_simple_restrictScalars_le {k L : Type*} [Field k] [Field L] [Algebra k L]
    {E M : IntermediateField k L} (hEM : E ≤ M) {Z : L} (hZ : Z ∈ M) :
    (E⟮Z⟯).restrictScalars k ≤ M := fun _ hx ↦
  IntermediateField.adjoin_le_subfield ↥E ({Z} : Set L) (K := M.toSubfield)
    (by rintro _ ⟨c, rfl⟩; exact hEM c.2) (Set.singleton_subset_iff.mpr hZ) hx

private lemma val_inv_coe_eq_neg {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω) {d : Fˣ} {g : Γ}
    (hd : w ((d : F) : Ω) = ((-g : Γ) : WithTop Γ)) :
    w (((d : F)⁻¹ : F) : Ω) = (g : WithTop Γ) := by
  have h1 : w ((d : F) : Ω) + w (((d : F)⁻¹ : F) : Ω) = 0 := by
    rw [← w.map_mul]
    change w (F.val (d : F) * F.val (d : F)⁻¹) = 0
    rw [← _root_.map_mul, mul_inv_cancel₀ d.ne_zero, _root_.map_one, w.map_one]
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp
    (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr (inv_ne_zero d.ne_zero)))
  rw [hd, ← hδ, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at h1
  exact hδ ▸ WithTop.coe_inj.mpr (by simpa using eq_neg_of_add_eq_zero_right h1)

end Helpers

section ShiftedGaussStructure

variable {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma isResidueTranscendental_adjoin_of_isAlgebraic_base
    {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F] :
    (w.comap (F⟮X⟯ : IntermediateField F Ω).val.toRingHom).IsResidueTranscendental F := by
  let L : IntermediateField k Ω := F⟮X⟯.restrictScalars k
  let hkX : (k⟮X⟯ : IntermediateField k Ω) ≤ L := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_simple_self F X)
  let M := IntermediateField.extendScalars hkX
  let _ : Algebra.IsAlgebraic ↥(k⟮X⟯ : IntermediateField k Ω) ↥M :=
    isAlgebraic_extendScalars_adjoin_simple F X
  have hresM : (w.comap M.val.toRingHom).IsResidueTranscendental k :=
    (AddValuation.isResidueTranscendental_comap_iff_of_isAlgebraic_top (K := k)
      (w.comap M.val.toRingHom)).mp hres
  let FX := (F⟮X⟯ : IntermediateField F Ω)
  let _ : Algebra k ↥FX := ((algebraMap F ↥FX).comp (algebraMap k F)).toAlgebra
  have _ : IsScalarTower k F ↥FX := .of_algebraMap_eq fun _ ↦ rfl
  let e : ↥M ≃ₐ[k] ↥FX :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun c ↦ Subtype.ext <| IsScalarTower.algebraMap_apply k F Ω c }
  exact (AddValuation.isResidueTranscendental_iff_of_isAlgebraic_base
    (w.comap FX.val.toRingHom)).mpr
      ((AddValuation.isResidueTranscendental_iff_of_algEquiv e rfl).mp hresM)

/-- There exists a positive integer `e` with `e • γ ∈ (w.comap F.val.toRingHom).valueGroup`. -/
theorem exists_pos_nsmul_mem_valueGroup {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) :
    ∃ e : ℕ, 0 < e ∧ e • γ ∈ (w.comap F.val.toRingHom).valueGroup := by
  have hresF := isResidueTranscendental_adjoin_of_isAlgebraic_base hres F
  have hx_mem : X - (α : Ω) ∈ (F⟮X⟯ : IntermediateField F Ω) :=
    sub_mem (IntermediateField.mem_adjoin_simple_self F X) ((F⟮X⟯).algebraMap_mem ⟨(α : Ω), hα⟩)
  have hx_ne : (⟨X - (α : Ω), hx_mem⟩ : (F⟮X⟯ : IntermediateField F Ω)) ≠ 0 := fun h0 ↦ by
    have hXα : X = (α : Ω) := sub_eq_zero.mp (congrArg Subtype.val h0)
    rw [hXα] at hX; exact hX (mem_algebraicClosure_iff.mp α.2)
  obtain ⟨e, a, he, hmul⟩ :=
    exists_nsmul_eq_algebraMap_of_isResidueTranscendental hresF (Units.mk0 _ hx_ne)
  have heq : ((e • γ : Γ) : WithTop Γ) = (w.comap F.val.toRingHom) (a : F) := by
    simpa [WithTop.coe_nsmul, hmin.val_sub_eq] using hmul
  exact ⟨e, he, ((w.comap F.val.toRingHom).mem_valueGroup_field_iff _).mpr
    ⟨a.1, a.ne_zero, heq.symm⟩⟩

/-- The minimal positive integer `e` such that `e • γ` lies in the value group of `w`
restricted to `F` (`0` if no such positive integer exists). -/
noncomputable def minOrder (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω)
    (γ : Γ) : ℕ :=
  sInf {e : ℕ | 0 < e ∧ e • γ ∈ (w.comap F.val.toRingHom).valueGroup}

theorem minOrder_def (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω) (γ : Γ) :
    minOrder w F γ = sInf {e : ℕ | 0 < e ∧ e • γ ∈ (w.comap F.val.toRingHom).valueGroup} := by
  rfl

theorem minOrder_pos {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω}
    {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) : 0 < minOrder w F γ := by
  let S : Set ℕ := {e : ℕ | 0 < e ∧ e • γ ∈ (w.comap F.val.toRingHom).valueGroup}
  obtain ⟨e, he, hmem⟩ := exists_pos_nsmul_mem_valueGroup hX hres hmin F hα
  rw [minOrder_def]
  exact (Nat.sInf_mem (⟨e, he, hmem⟩ : S.Nonempty)).1

theorem minOrder_nsmul_mem (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω) (γ : Γ) :
    minOrder w F γ • γ ∈ (w.comap F.val.toRingHom).valueGroup := by
  let S : Set ℕ := {e : ℕ | 0 < e ∧ e • γ ∈ (w.comap F.val.toRingHom).valueGroup}
  rw [minOrder_def]
  by_cases hS : S.Nonempty
  · exact (Nat.sInf_mem hS).2
  · rw [show {e : ℕ | 0 < e ∧ e • γ ∈ (w.comap F.val.toRingHom).valueGroup} = S from rfl,
      Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty, zero_smul]
    exact (w.comap F.val.toRingHom).valueGroup.zero_mem

theorem nsmul_mem_valueGroup_iff (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω)
    (γ : Γ) (n : ℕ) :
    n • γ ∈ (w.comap F.val.toRingHom).valueGroup ↔ minOrder w F γ ∣ n := by
  let G := (w.comap F.val.toRingHom).valueGroup
  let S : Set ℕ := {e : ℕ | 0 < e ∧ e • γ ∈ G}
  refine ⟨fun hn ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · by_cases hn0 : n = 0; · simp [hn0]
    obtain ⟨he_pos, he_mem⟩ := Nat.sInf_mem (⟨n, Nat.pos_of_ne_zero hn0, hn⟩ : S.Nonempty)
    have hmod_mem : (n % sInf S) • γ ∈ G := by
      let e0 : ℕ := sInf S
      have hm : e0 * (n / e0) + n % e0 = n := Nat.div_add_mod n e0
      have hz : ((n % e0 : ℕ) : ℤ) • γ =
          (n : ℤ) • γ - ((n / e0 : ℕ) : ℤ) • ((e0 : ℤ) • γ) := by
        rw [← mul_smul, ← sub_smul]; congr 1
        have hm' : ((e0 * (n / e0) + n % e0 : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hm
        rw [Nat.cast_add, Nat.cast_mul] at hm'; linarith
      rw [← natCast_zsmul, hz]
      exact G.sub_mem (show (n : ℤ) • γ ∈ G from by rw [natCast_zsmul]; exact hn)
        (G.zsmul_mem (show (e0 : ℤ) • γ ∈ G from by rw [natCast_zsmul]; exact he_mem) _)
    rw [minOrder_def]
    by_contra hnot
    exact (Nat.mod_lt n he_pos).not_ge (Nat.sInf_le
      ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hnot), hmod_mem⟩)
  · rw [hm, mul_comm, mul_smul]; exact G.nsmul_mem (minOrder_nsmul_mem w F γ) m

theorem zsmul_mem_valueGroup_iff (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω)
    (γ : Γ) (m : ℤ) :
    m • γ ∈ (w.comap F.val.toRingHom).valueGroup ↔ (minOrder w F γ : ℤ) ∣ m := by
  let G := (w.comap F.val.toRingHom).valueGroup
  have hnat : m • γ ∈ G ↔ m.natAbs • γ ∈ G := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h, natCast_zsmul]
    · conv_lhs => rw [h, neg_smul, G.neg_mem_iff, natCast_zsmul]
  rw [hnat, nsmul_mem_valueGroup_iff, Int.ofNat_dvd_left]

private lemma sub_minOrder_mod_eq
    (w : AddValuation Ω (WithTop Γ)) (F : IntermediateField k Ω) (γ : Γ)
    {c₁ c₂ : F} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {r₁ r₂ : ℕ}
    (hcr : w ((c₁ : F) : Ω) + r₁ • (γ : WithTop Γ) =
      w ((c₂ : F) : Ω) + r₂ • (γ : WithTop Γ)) :
    r₁ % minOrder w F γ = r₂ % minOrder w F γ := by
  obtain ⟨a₁, ha₁⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr hc₁))
  obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr hc₂))
  have heq_Γ : a₁ + (r₁ : ℤ) • γ = a₂ + (r₂ : ℤ) • γ := WithTop.coe_inj.mp <| by
    simpa only [← ha₁, ← ha₂, ← WithTop.coe_nsmul, natCast_zsmul, ← WithTop.coe_add] using hcr
  have hz : ((r₁ : ℤ) - (r₂ : ℤ)) • γ = a₂ - a₁ := by
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, ← heq_Γ, add_comm]
  have hdvd : (minOrder w F γ : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) :=
    (zsmul_mem_valueGroup_iff w F γ _).mp <| by
      rw [hz]
      exact (w.comap F.val.toRingHom).valueGroup.sub_mem
        (((w.comap F.val.toRingHom).mem_valueGroup_field_iff a₂).mpr ⟨_, hc₂, ha₂.symm⟩)
        (((w.comap F.val.toRingHom).mem_valueGroup_field_iff a₁).mpr ⟨_, hc₁, ha₁.symm⟩)
  exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)

private lemma exists_unit_val_eq_neg_minOrder (w : AddValuation Ω (WithTop Γ))
    (F : IntermediateField k Ω) (γ : Γ) :
    ∃ d : Fˣ, w ((d : F) : Ω) = ((-(minOrder w F γ • γ) : Γ) : WithTop Γ) := by
  have hmem := (w.comap F.val.toRingHom).valueGroup.neg_mem (minOrder_nsmul_mem w F γ)
  obtain ⟨d, hd0, hd_val⟩ := ((w.comap F.val.toRingHom).mem_valueGroup_field_iff _).mp hmem
  exact ⟨Units.mk0 d hd0, by simpa [comap_apply] using hd_val⟩

private lemma val_eq_zero_of_aeval_eq_zero_of_all_val_zero (w : AddValuation Ω (WithTop Γ))
    (F : IntermediateField k Ω) {P : F[X]} (hP0 : P ≠ 0)
    (hP_val : ∀ m ∈ P.support, w ((P.coeff m : F) : Ω) = 0) {t : Ω} (ht0 : t ≠ 0)
    (haev : Polynomial.aeval t P = 0) : w t = 0 := by
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr ht0)
  suffices δ = 0 by rw [← hδ, this, WithTop.coe_zero]
  by_contra hδ0
  obtain ⟨m₀, hm₀, hm₀_min⟩ :=
    Finset.exists_min_image P.support (fun m ↦ m • δ) (Polynomial.support_nonempty.mpr hP0)
  let g : ℕ → Ω := fun m ↦ ((P.coeff m : F) : Ω) * t ^ m
  have hlt : ∀ m ∈ P.support, m ≠ m₀ → w (g m₀) < w (g m) := fun m hm hne ↦ by
    dsimp only [g]
    rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hP_val m₀ hm₀, hP_val m hm,
      zero_add, zero_add, ← hδ, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_lt_coe]
    refine lt_of_le_of_ne (hm₀_min m hm) fun heq ↦ hne ?_
    have hsub : ((m₀ : ℤ) - (m : ℤ)) • δ = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, heq, sub_self]
    have := (smul_eq_zero.mp hsub).resolve_right hδ0
    omega
  have hsum := w.map_sum_eq_of_lt hm₀ hlt
  have haev_sum : ∑ m ∈ P.support, g m = Polynomial.aeval t P := by
    simp [g, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [haev_sum, haev, w.map_zero] at hsum
  dsimp only [g] at hsum
  rw [w.map_mul, w.map_pow, hP_val m₀ hm₀, zero_add, ← hδ, ← WithTop.coe_nsmul] at hsum
  exact WithTop.top_ne_coe hsum

private lemma val_aeval_mul_sub_pow_eq_zero_of_all_val_zero [IsAlgClosed Ω]
    {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    {e : ℕ} (he : 0 < e) (d : Fˣ)
    (hd : w ((d : F) : Ω) = ((-(e • γ) : Γ) : WithTop Γ))
    {P : F[X]} (hP0 : P ≠ 0) (hP_val : ∀ m ∈ P.support, w ((P.coeff m : F) : Ω) = 0) :
    w (Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ e) P) = 0 := by
  classical
  let Kbar := _root_.algebraicClosure F Ω
  have : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed F
  let m_max := P.support.max' (Polynomial.support_nonempty.mpr hP0)
  have hm_max_mem : m_max ∈ P.support := Finset.max'_mem _ _
  let Q : F[X] := ∑ m ∈ P.support, Polynomial.C (P.coeff m * (d : F) ^ m) * Polynomial.X ^ (m * e)
  have hQ_coeff : ∀ m ∈ P.support, Q.coeff (m * e) = P.coeff m * (d : F) ^ m := fun m hm ↦ by
    dsimp only [Q]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd ((Nat.mul_right_cancel_iff he).mp h.symm) hne]
    · exact fun h ↦ absurd hm h
  have hQ_top : Q.coeff (m_max * e) ≠ 0 := by
    rw [hQ_coeff m_max hm_max_mem]
    exact mul_ne_zero (Polynomial.mem_support_iff.mp hm_max_mem) (pow_ne_zero _ d.ne_zero)
  have hQ_deg : Q.natDegree = m_max * e := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      dsimp only [Q]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro m hm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm
        ((Nat.mul_le_mul_right e (Finset.le_max' _ _ hm)).trans_lt hn).ne])
    (Polynomial.le_natDegree_of_ne_zero hQ_top)
  let QK := Q.map (algebraMap F Kbar)
  have hQK0 : QK ≠ 0 := Polynomial.map_ne_zero fun h0 ↦ hQ_top (by rw [h0, Polynomial.coeff_zero])
  have hQK_split := IsAlgClosed.splits QK
  have hQ_aeval : ∀ z : Ω, Polynomial.aeval z Q =
      Polynomial.aeval (((d : F) : Ω) * z ^ e) P := fun z ↦ by
    dsimp only [Q]
    rw [_root_.map_sum, show Polynomial.aeval (((d : F) : Ω) * z ^ e) P =
        ∑ m ∈ P.support, (P.coeff m : Ω) * (((d : F) : Ω) * z ^ e) ^ m by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [_root_.map_mul, _root_.map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_pow]
    change (P.coeff m : Ω) * ((d : F) : Ω) ^ m * z ^ (m * e) =
      (P.coeff m : Ω) * (((d : F) : Ω) ^ m * (z ^ e) ^ m)
    rw [← pow_mul, mul_comm e m, mul_assoc]
  rw [← hQ_aeval (X - (α : Ω)), aeval_eq_prod_roots_of_splits Kbar Q hQK_split (X - (α : Ω)),
    w.map_mul, map_multiset_prod_map]
  have hroot_val : ∀ β ∈ QK.roots, w ((X - (α : Ω)) - (β : Ω)) = (γ : WithTop Γ) := fun β hβ ↦ by
    have hβ_root : Q.aeval (β : Ω) = 0 := by
      rw [aeval_coe_eq_eval_map Kbar Q β,
        Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hQK0).mp hβ), ZeroMemClass.coe_zero]
    rw [hQ_aeval] at hβ_root
    by_cases hβ0 : (β : Ω) = 0
    · rw [hβ0, sub_zero, hmin.val_sub_eq]
    · have hwt := val_eq_zero_of_aeval_eq_zero_of_all_val_zero w F hP0 hP_val
        (mul_ne_zero (Subtype.coe_ne_coe.mpr d.ne_zero) (pow_ne_zero _ hβ0)) hβ_root
      obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hβ0)
      have hwβ : w (β : Ω) = (γ : WithTop Γ) := by
        rw [w.map_mul, w.map_pow, hd, ← hδ, ← WithTop.coe_nsmul, ← WithTop.coe_add,
          ← WithTop.coe_zero, WithTop.coe_inj, neg_add_eq_zero] at hwt
        exact hδ ▸ WithTop.coe_inj.mpr (nsmul_right_injective he.ne' hwt.symm)
      have hβ_k : (β : Ω) ∈ _root_.algebraicClosure k Ω := by
        rw [algebraicClosure.eq_restrictScalars_of_isAlgebraic k F Ω]; exact β.2
      exact le_antisymm (by simpa [sub_sub] using hmin.le_val (α + ⟨(β : Ω), hβ_k⟩))
        ((le_min hmin.val_sub_eq.ge hwβ.ge).trans
          (w.map_le_sub (min_le_left _ _) (min_le_right _ _)))
  have hlc_val :
      w ((QK.leadingCoeff : Kbar) : Ω) = ((-((m_max * e) • γ) : Γ) : WithTop Γ) := by
    have hlc_eq : ((QK.leadingCoeff : Kbar) : Ω) = algebraMap F Ω Q.leadingCoeff := by
      change Kbar.val (Q.map (algebraMap F Kbar)).leadingCoeff = _
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap F Kbar).injective]
      exact IsScalarTower.algebraMap_apply F Kbar Ω Q.leadingCoeff
    rw [hlc_eq, Polynomial.leadingCoeff, hQ_deg, hQ_coeff m_max hm_max_mem, _root_.map_mul,
      _root_.map_pow, w.map_mul, w.map_pow]
    change w ((P.coeff m_max : F) : Ω) + m_max • w ((d : F) : Ω) = _
    rw [hP_val m_max hm_max_mem, zero_add, hd, ← WithTop.coe_nsmul, smul_neg, ← smul_assoc,
      smul_eq_mul]
  have hcards : QK.roots.card = m_max * e := by
    rw [← hQK_split.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap F Kbar).injective, hQ_deg]
  have hsum_rep : (QK.roots.map fun _ : Kbar ↦ (γ : WithTop Γ)).sum =
      (((m_max * e) • γ : Γ) : WithTop Γ) := by
    rw [Multiset.map_const', Multiset.sum_replicate, hcards, WithTop.coe_nsmul]
  rw [hlc_val, Multiset.map_congr rfl hroot_val, hsum_rep, ← WithTop.coe_add, neg_add_cancel,
    WithTop.coe_zero]

/-- The residue `Z := residue (d * (X - α)^e)` is transcendental over
`w.residueIntermediateField F`. -/
theorem transcendental_residue_mul_sub_pow [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)}
    {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) (d : Fˣ)
    (hd : w ((d : F) : Ω) = ((-(minOrder w F γ • γ) : Γ) : WithTop Γ)) :
    let y : Ω := ((d : F) : Ω) * (X - (α : Ω)) ^ minOrder w F γ
    ∃ hy : y ∈ w.valuationSubring,
      Transcendental ↥(w.residueIntermediateField F)
        (IsLocalRing.residue w.valuationSubring ⟨y, hy⟩) := by
  classical
  let e := minOrder w F γ
  have he := minOrder_pos hX hres hmin F hα
  let y : Ω := ((d : F) : Ω) * (X - (α : Ω)) ^ e
  have hy_val : w y = 0 := by
    dsimp only [y]
    rw [w.map_mul, w.map_pow, hd, hmin.val_sub_eq, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      neg_add_cancel, WithTop.coe_zero]
  have hy_mem : y ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hy_val.ge
  refine ⟨hy_mem, ?_⟩
  rintro ⟨Pbar, hPbar0, hPbar_eval⟩
  let lift_c : ℕ → F := fun m ↦ if Pbar.coeff m = 0 then 0 else
    ((w.valuationSubring.mem_residueIntermediateField_iff F).mp (Pbar.coeff m).2).choose
  have hlift_spec : ∀ m, Pbar.coeff m ≠ 0 →
      ∃ hmem : ((lift_c m : F) : Ω) ∈ w.valuationSubring,
        IsLocalRing.residue w.valuationSubring ⟨((lift_c m : F) : Ω), hmem⟩ =
          (Pbar.coeff m : w.ResidueField) := fun m hm ↦ by
    have hsp := ((w.valuationSubring.mem_residueIntermediateField_iff F).mp
      (Pbar.coeff m).2).choose_spec
    have hlc : lift_c m = ((w.valuationSubring.mem_residueIntermediateField_iff F).mp
        (Pbar.coeff m).2).choose := ite_eq_right_iff.mpr fun h ↦ absurd h hm
    exact ⟨hlc ▸ hsp.choose, by simpa [hlc] using hsp.choose_spec⟩
  let P : F[X] := ∑ m ∈ Pbar.support, Polynomial.C (lift_c m) * Polynomial.X ^ m
  have hP_coeff : ∀ m, P.coeff m = if m ∈ Pbar.support then lift_c m else 0 := fun m ↦ by
    dsimp only [P]; rw [Polynomial.finsetSum_coeff]
    by_cases hm : m ∈ Pbar.support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hne
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
      · exact fun h ↦ absurd hm h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      rw [Finset.sum_eq_zero]
      exact fun j hj ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (h ▸ hj) hm
        · rfl
  have hP0 : P ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := Polynomial.support_nonempty.mpr hPbar0
    have hm₀_ne := Polynomial.mem_support_iff.mp hm₀
    obtain ⟨hmem, hres_m0⟩ := hlift_spec m₀ hm₀_ne
    intro h0
    have hc0 : lift_c m₀ = 0 := by
      have := congrArg (fun p : F[X] ↦ p.coeff m₀) h0
      rwa [hP_coeff m₀, ite_eq_left_iff.mpr (fun h ↦ absurd hm₀ h), Polynomial.coeff_zero] at this
    rw [show (⟨((lift_c m₀ : F) : Ω), hmem⟩ : w.valuationSubring) = 0 from
      Subtype.ext (by simp [hc0]), _root_.map_zero] at hres_m0
    exact hm₀_ne (Subtype.ext hres_m0.symm)
  have hP_val : ∀ m ∈ P.support, w ((P.coeff m : F) : Ω) = 0 := fun m hm ↦ by
    have hm_supp : m ∈ Pbar.support := by
      by_contra hnot
      exact Polynomial.mem_support_iff.mp hm
        (by rw [hP_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)])
    have hm_ne := Polynomial.mem_support_iff.mp hm_supp
    obtain ⟨hmem, hres_m⟩ := hlift_spec m hm_ne
    rw [hP_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hm_supp h)]
    exact (w.residue_ne_zero_iff ⟨((lift_c m : F) : Ω), hmem⟩).mp
      (hres_m ▸ Subtype.coe_ne_coe.mpr hm_ne)
  have hPy_mem : Polynomial.aeval y P ∈ w.valuationSubring := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Subring.sum_mem _ fun m hm ↦ (w.mem_valuationSubring_iff).mpr ?_
    change 0 ≤ w (((P.coeff m : F) : Ω) * y ^ m)
    rw [w.map_mul, w.map_pow, hP_val m hm, hy_val, zero_add, nsmul_zero]
  have hPy_res : IsLocalRing.residue w.valuationSubring ⟨Polynomial.aeval y P, hPy_mem⟩ = 0 := by
    let term_c : ∀ m, m ∈ Pbar.support → w.valuationSubring := fun m hm ↦
      ⟨((lift_c m : F) : Ω), (hlift_spec m (Polynomial.mem_support_iff.mp hm)).1⟩
    have hsum_el : (⟨Polynomial.aeval y P, hPy_mem⟩ : w.valuationSubring) =
        ∑ m ∈ Pbar.support.attach,
          term_c m.1 m.2 * (⟨y, hy_mem⟩ : w.valuationSubring) ^ m.1 := by
      apply Subtype.ext; push_cast; dsimp only [P]
      rw [_root_.map_sum, ← Finset.sum_attach Pbar.support]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [term_c]
    rw [hsum_el, _root_.map_sum]
    have hmatch : ∑ m ∈ Pbar.support.attach, IsLocalRing.residue w.valuationSubring
          (term_c m.1 m.2 * (⟨y, hy_mem⟩ : w.valuationSubring) ^ m.1) =
        Polynomial.aeval (IsLocalRing.residue w.valuationSubring ⟨y, hy_mem⟩) Pbar := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        ← Finset.sum_attach Pbar.support]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [_root_.map_mul, _root_.map_pow]
      change IsLocalRing.residue w.valuationSubring (term_c m.1 m.2) * _ =
        (Pbar.coeff m.1 : w.ResidueField) * _
      rw [(hlift_spec m.1 (Polynomial.mem_support_iff.mp m.2)).2]
    rwa [hmatch]
  exact ((w.residue_eq_zero_iff ⟨_, hPy_mem⟩).mp hPy_res).ne'
    (val_aeval_mul_sub_pow_eq_zero_of_all_val_zero hmin F he d hd hP0 hP_val)

private lemma exists_taylor_block_decomp [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) (d : Fˣ)
    (hd : w ((d : F) : Ω) = ((-(minOrder w F γ • γ) : Γ) : WithTop Γ))
    {f : F[X]} (hf0 : f ≠ 0) :
    let e := minOrder w F γ
    let αF : F := ⟨(α : Ω), hα⟩
    let pf := Polynomial.taylor αF f
    let m_inf := pf.support.inf (fun i ↦ w ((pf.coeff i : F) : Ω) + i • (γ : WithTop Γ))
    ∃ (r : ℕ) (c₀ : Fˣ) (P : F[X]) (rem : Ω),
      r < e ∧ P ≠ 0 ∧ (∀ m ∈ P.support, w ((P.coeff m : F) : Ω) = 0) ∧
      w (Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ e) P) = 0 ∧
      w ((c₀ : F) : Ω) + r • (γ : WithTop Γ) = m_inf ∧ m_inf < w rem ∧
      Polynomial.aeval X f = ((c₀ : F) : Ω) * (X - (α : Ω)) ^ r *
        Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ e) P + rem := by
  classical
  let e := minOrder w F γ
  have he := minOrder_pos hX hres hmin F hα
  let αF : F := ⟨(α : Ω), hα⟩
  let pf := Polynomial.taylor αF f
  have hpf0 : pf ≠ 0 := mt (Polynomial.taylor_eq_zero αF f).mp hf0
  let valT : ℕ → WithTop Γ := fun i ↦ w ((pf.coeff i : F) : Ω) + i • (γ : WithTop Γ)
  let m_inf := pf.support.inf valT
  obtain ⟨i₀, hi₀_supp, hi₀_eq⟩ :=
    Finset.exists_mem_eq_inf pf.support (Polynomial.support_nonempty.mpr hpf0) valT
  let S_min := pf.support.filter (fun i ↦ valT i = m_inf)
  have hi₀_min : i₀ ∈ S_min := Finset.mem_filter.mpr ⟨hi₀_supp, hi₀_eq.symm⟩
  have hm_inf_top : m_inf ≠ ⊤ := by
    obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp
      (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr (Polynomial.mem_support_iff.mp hi₀_supp)))
    rw [show m_inf = w ((pf.coeff i₀ : F) : Ω) + i₀ • (γ : WithTop Γ) from hi₀_eq,
      ← hδ, ← WithTop.coe_nsmul, ← WithTop.coe_add]
    exact WithTop.coe_ne_top
  have hmod_eq : ∀ i ∈ S_min, i % e = i₀ % e := fun i hi ↦
    sub_minOrder_mod_eq w F γ (Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hi).1)
      (Polynomial.mem_support_iff.mp hi₀_supp) ((Finset.mem_filter.mp hi).2.trans hi₀_eq)
  let r := i₀ % e
  let c₀_val : F := pf.coeff i₀ * ((d : F)⁻¹) ^ (i₀ / e)
  have hc₀_ne : c₀_val ≠ 0 :=
    mul_ne_zero (Polynomial.mem_support_iff.mp hi₀_supp) (pow_ne_zero _ (inv_ne_zero d.ne_zero))
  let c₀ : Fˣ := Units.mk0 c₀_val hc₀_ne
  have hdinv : w (((d : F)⁻¹ : F) : Ω) = ((e • γ : Γ) : WithTop Γ) := by
    have h1 : w ((d : F) : Ω) + w (((d : F)⁻¹ : F) : Ω) = 0 := by
      rw [← w.map_mul]
      change w (F.val (d : F) * F.val (d : F)⁻¹) = 0
      rw [← _root_.map_mul, mul_inv_cancel₀ d.ne_zero, _root_.map_one, w.map_one]
    rw [hd] at h1
    obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp
      (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr (inv_ne_zero d.ne_zero)))
    rw [← hδ, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at h1
    have h2 := eq_neg_of_add_eq_zero_right h1; rw [neg_neg] at h2
    exact hδ ▸ WithTop.coe_inj.mpr h2
  have hc₀_w : w ((c₀ : F) : Ω) + r • (γ : WithTop Γ) = m_inf := by
    change w ((pf.coeff i₀ : Ω) * (((d : F)⁻¹ : F) : Ω) ^ (i₀ / e)) + r • (γ : WithTop Γ) = m_inf
    rw [w.map_mul, w.map_pow, hdinv, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, smul_smul,
      mul_comm (i₀ / e) e, add_assoc, ← WithTop.coe_add, ← add_nsmul,
      add_comm (e * (i₀ / e)) r, Nat.mod_add_div i₀ e, WithTop.coe_nsmul]
    exact hi₀_eq.symm
  let coeffP : ℕ → F := fun i ↦ pf.coeff i * ((d : F)⁻¹) ^ (i / e) / c₀_val
  let P : F[X] := ∑ i ∈ S_min, Polynomial.C (coeffP i) * Polynomial.X ^ (i / e)
  have hdiv_inj : ∀ i ∈ S_min, ∀ j ∈ S_min, i / e = j / e → i = j := fun i hi j hj hij ↦ by
    rw [← Nat.div_add_mod i e, ← Nat.div_add_mod j e, hij, hmod_eq i hi, hmod_eq j hj]
  have hP_coeff_at : ∀ i ∈ S_min, P.coeff (i / e) = coeffP i := fun i hi ↦ by
    dsimp only [P]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j hj hne
      rw [Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd (hdiv_inj j hj i hi h.symm) hne]
    · exact fun h ↦ absurd hi h
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : F[X] ↦ p.coeff (i₀ / e)) h0
    rw [hP_coeff_at i₀ hi₀_min, Polynomial.coeff_zero] at this
    exact div_ne_zero (mul_ne_zero (Polynomial.mem_support_iff.mp hi₀_supp)
      (pow_ne_zero _ (inv_ne_zero d.ne_zero))) hc₀_ne this
  have hP_val : ∀ m ∈ P.support, w ((P.coeff m : F) : Ω) = 0 := fun m hm ↦ by
    have hex : ∃ i ∈ S_min, i / e = m := by
      by_contra hnot; push Not at hnot
      refine Polynomial.mem_support_iff.mp hm ?_
      dsimp only [P]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      exact fun i hi ↦ by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hnot i hi)]
    obtain ⟨i, hi_min, rfl⟩ := hex
    rw [hP_coeff_at i hi_min]
    have hi_add : i / e * e + r = i := by
      have := Nat.div_add_mod i e; rwa [mul_comm, hmod_eq i hi_min] at this
    have hi_eq := (Finset.mem_filter.mp hi_min).2.trans hc₀_w.symm
    dsimp only [valT] at hi_eq
    rw [← hi_add, add_nsmul, ← add_assoc, ← WithTop.coe_nsmul] at hi_eq
    have hi_eq' : w ((pf.coeff (i / e * e + r) : F) : Ω) +
        (((i / e * e) • γ : Γ) : WithTop Γ) = w ((c₀ : F) : Ω) :=
      (add_coe_eq_add_coe_iff (r • γ)).mp <| by simpa only [← WithTop.coe_nsmul] using hi_eq
    rw [hi_add] at hi_eq'
    change w ((pf.coeff i : Ω) * (((d : F)⁻¹ : F) : Ω) ^ (i / e) / ((c₀ : F) : Ω)) = 0
    rw [w.map_div, w.map_mul, w.map_pow, hdinv, ← WithTop.coe_nsmul, smul_smul, hi_eq']
    obtain ⟨δ, hδ⟩ :=
      WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr hc₀_ne))
    change w ((c₀ : F) : Ω) - w ((c₀ : F) : Ω) = 0
    rw [show w ((c₀ : F) : Ω) = (δ : WithTop Γ) from hδ.symm,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero]
  let rem : Ω := ∑ i ∈ pf.support \ S_min, ((pf.coeff i : F) : Ω) * (X - (α : Ω)) ^ i
  refine ⟨r, c₀, P, rem, Nat.mod_lt i₀ he, hP0, hP_val,
    val_aeval_mul_sub_pow_eq_zero_of_all_val_zero hmin F he d hd hP0 hP_val, hc₀_w, ?_, ?_⟩
  · refine w.map_lt_sum hm_inf_top fun i hi ↦ ?_
    obtain ⟨hi_supp, hi_not⟩ := Finset.mem_sdiff.mp hi
    simpa only [valT, w.map_mul, w.map_pow, hmin.val_sub_eq] using
      lt_of_le_of_ne (Finset.inf_le hi_supp : m_inf ≤ valT i)
        fun heq ↦ hi_not (Finset.mem_filter.mpr ⟨hi_supp, heq.symm⟩)
  · have haev_sum : Polynomial.aeval X f =
        ∑ i ∈ pf.support, ((pf.coeff i : F) : Ω) * (X - (α : Ω)) ^ i := by
      conv_lhs => rw [← Polynomial.sum_taylor_eq f αF, Polynomial.sum_def, _root_.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [pf, Polynomial.aeval_C, Polynomial.aeval_X, αF]
    rw [haev_sum, ← Finset.sum_sdiff (Finset.filter_subset (fun i ↦ valT i = m_inf) pf.support),
      add_comm]
    congr 1
    have hP_eval : Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ e) P =
        ∑ i ∈ S_min, ((coeffP i : F) : Ω) * (((d : F) : Ω) * (X - (α : Ω)) ^ e) ^ (i / e) := by
      dsimp only [P]; rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hP_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_add : r + e * (i / e) = i := by
      have := Nat.div_add_mod i e; rw [add_comm, hmod_eq i hi] at this; exact this
    have hc_eq : (c₀_val * coeffP i * (d : F) ^ (i / e) : F) = pf.coeff i := by
      dsimp only [coeffP]
      rw [mul_div_cancel₀ _ hc₀_ne, mul_assoc, ← mul_pow, inv_mul_cancel₀ d.ne_zero, one_pow,
        mul_one]
    have hcoe : ((c₀ : F) : Ω) * ((coeffP i : F) : Ω) * ((d : F) : Ω) ^ (i / e) =
        ((pf.coeff i : F) : Ω) := by
      change (F.val c₀_val : Ω) * (F.val (coeffP i) : Ω) * (F.val (d : F) : Ω) ^ (i / e) =
        F.val (pf.coeff i)
      simpa only [_root_.map_mul, _root_.map_pow] using congrArg F.val hc_eq
    have hpow_x : (X - (α : Ω)) ^ i = (X - (α : Ω)) ^ r * ((X - (α : Ω)) ^ e) ^ (i / e) := by
      conv_lhs => rw [← hi_add, pow_add, pow_mul]
    rw [hpow_x, mul_pow, ← hcoe]; ring

/-- **Shifted Gauß theorem**: for any `f : F[X]`, `w (f(X))` equals the infimum of
`w (taylor α f).coeff i + i • γ` over `i ∈ (taylor α f).support`. -/
theorem aeval_eq_inf_taylor [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) (f : F[X]) :
    w (Polynomial.aeval X f) = (Polynomial.taylor ⟨(α : Ω), hα⟩ f).support.inf fun i ↦
      w (((Polynomial.taylor ⟨(α : Ω), hα⟩ f).coeff i : F) : Ω) + i • (γ : WithTop Γ) := by
  by_cases hf0 : f = 0; · subst hf0; simp
  obtain ⟨d, hd⟩ := exists_unit_val_eq_neg_minOrder w F γ
  obtain ⟨r, c₀, P, rem, _, _, _, hPy, hc₀, hrem, hdecomp⟩ :=
    exists_taylor_block_decomp hX hres hmin F hα d hd hf0
  rw [hdecomp, w.map_add_eq_of_lt_left]
  · rw [w.map_mul, w.map_mul, w.map_pow, hmin.val_sub_eq, hPy, add_zero, hc₀]
  · calc w (((c₀ : F) : Ω) * (X - (α : Ω)) ^ r *
          Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ minOrder w F γ) P)
        = w ((c₀ : F) : Ω) + r • (γ : WithTop Γ) := by
          rw [w.map_mul, w.map_mul, w.map_pow, hmin.val_sub_eq, hPy, add_zero]
      _ < w rem := hc₀.symm ▸ hrem

/-- Nonnegativity of every Taylor coefficient valuation shifted by `i • γ` when `0 ≤ w (f(X))`. -/
theorem taylor_coeff_add_nsmul_nonneg [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) {f : F[X]} (hf : 0 ≤ w (Polynomial.aeval X f)) (i : ℕ) :
    0 ≤ w (((Polynomial.taylor ⟨(α : Ω), hα⟩ f).coeff i : F) : Ω) + i • (γ : WithTop Γ) := by
  rw [aeval_eq_inf_taylor hX hres hmin F hα f] at hf
  by_cases hi : i ∈ (Polynomial.taylor ⟨(α : Ω), hα⟩ f).support
  · exact hf.trans (Finset.inf_le hi)
  · rw [Polynomial.notMem_support_iff.mp hi, ZeroMemClass.coe_zero, w.map_zero, WithTop.top_add]
    exact le_top

/-- Any Taylor term attaining `w ((taylor α f).coeff i) + i • γ = 0` satisfies `minOrder ∣ i`. -/
theorem minOrder_dvd_of_taylor_coeff_add_nsmul_eq_zero (w : AddValuation Ω (WithTop Γ))
    (F : IntermediateField k Ω) {αF : F} {γ : Γ} {f : F[X]} {i : ℕ}
    (hi : w (((Polynomial.taylor αF f).coeff i : F) : Ω) + i • (γ : WithTop Γ) = 0) :
    minOrder w F γ ∣ i := by
  have hc0 : (Polynomial.taylor αF f).coeff i ≠ 0 := fun h0 ↦ by
    rw [h0, ZeroMemClass.coe_zero, w.map_zero, WithTop.top_add] at hi
    exact WithTop.top_ne_zero hi
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr hc0))
  rw [← hδ, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hi
  refine (nsmul_mem_valueGroup_iff w F γ i).mp ?_
  rw [eq_neg_of_add_eq_zero_right hi]
  exact (w.comap F.val.toRingHom).valueGroup.neg_mem
    (((w.comap F.val.toRingHom).mem_valueGroup_field_iff δ).mpr ⟨_, hc0, hδ.symm⟩)

private lemma aeval_eq_coe_add_nsmul_of_minOrder [IsAlgClosed Ω]
    {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}
    (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) {f : F[X]} (hf0 : f ≠ 0) :
    ∃ (c : F) (_hc : c ≠ 0) (i : ℕ),
      w (Polynomial.aeval X f) = w ((c : F) : Ω) + i • (γ : WithTop Γ) := by
  let pf := Polynomial.taylor ⟨(α : Ω), hα⟩ f
  obtain ⟨i, hi_supp, hi_eq⟩ := Finset.exists_mem_eq_inf pf.support
    (Polynomial.support_nonempty.mpr (mt (Polynomial.taylor_eq_zero _ f).mp hf0))
    (fun i ↦ w ((pf.coeff i : F) : Ω) + i • (γ : WithTop Γ))
  exact ⟨pf.coeff i, Polynomial.mem_support_iff.mp hi_supp, i,
    (aeval_eq_inf_taylor hX hres hmin F hα f).trans hi_eq⟩

/-- Every nonzero element of `F⟮X⟯` has `minOrder w F γ`-th multiple valuation in `F`. -/
theorem minOrder_nsmul_mem_valueGroup_base [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)}
    {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) (x : (F⟮X⟯ : IntermediateField F Ω)) (hx : x ≠ 0) :
    ∃ c : F, w (algebraMap F Ω c) = minOrder w F γ • w (x : Ω) := by
  let e := minOrder w F γ
  have hXF := transcendental_of_isAlgebraic_base (F := F) hX
  let q : RatFunc F := (RatFunc.algEquivOfTranscendental X hXF).symm x
  obtain ⟨hx_eq, hq_num⟩ := aeval_ratFunc_eq hXF x
  have hnum0 : q.num ≠ 0 := hq_num hx
  obtain ⟨c₀, _, hc₀_val⟩ := ((w.comap F.val.toRingHom).mem_valueGroup_field_iff _).mp
    (minOrder_nsmul_mem w F γ)
  have hpoly_val : ∀ f : F[X], f ≠ 0 → ∃ c : F, c ≠ 0 ∧
      w (algebraMap F Ω c) = e • w (Polynomial.aeval X f) := fun f hf0 ↦ by
    obtain ⟨c, hc, i, hi_eq⟩ := aeval_eq_coe_add_nsmul_of_minOrder hX hres hmin F hα hf0
    refine ⟨c ^ e * c₀ ^ i, mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ‹_›), ?_⟩
    rw [_root_.map_mul, _root_.map_pow, _root_.map_pow, w.map_mul, w.map_pow, w.map_pow]
    change e • w ((c : F) : Ω) + i • ((w.comap F.val.toRingHom) c₀) = _
    rw [hc₀_val, hi_eq, smul_add]
    congr 1; dsimp only [e]
    rw [← WithTop.coe_nsmul]
    conv_rhs => rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
    rw [smul_smul, smul_smul, mul_comm i _]
  obtain ⟨a, _, ha⟩ := hpoly_val q.num hnum0
  obtain ⟨b, _, hb⟩ := hpoly_val q.denom q.denom_ne_zero
  obtain ⟨δ₁, hδ₁⟩ := WithTop.ne_top_iff_exists.mp
    (w.ne_top_iff.mpr (aeval_ne_zero_of_transcendental hXF hnum0))
  obtain ⟨δ₂, hδ₂⟩ := WithTop.ne_top_iff_exists.mp
    (w.ne_top_iff.mpr (aeval_ne_zero_of_transcendental hXF q.denom_ne_zero))
  refine ⟨a / b, ?_⟩
  rw [_root_.map_div₀, w.map_div, ha, hb, hx_eq, w.map_div, ← hδ₁, ← hδ₂,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul,
    ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_sub, smul_sub]

/-- Unconditional ramification index over `F` equals `minOrder w F γ`. -/
theorem ramificationIndexOver_eq_minOrder [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) :
    (w.comap (F⟮X⟯ : IntermediateField F Ω).val.toRingHom).valuationSubring.ramificationIndexOver
      F = minOrder w F γ := by
  let vF := w.comap F.val.toRingHom
  let FX := (F⟮X⟯ : IntermediateField F Ω)
  let vFX := w.comap FX.val.toRingHom
  let B_FX := vFX.valuationSubring
  let A_F := B_FX.comap (algebraMap F ↥FX)
  have he := minOrder_pos hX hres hmin F hα
  have : NeZero (minOrder w F γ) := ⟨he.ne'⟩
  have hram : A_F.ramificationIndex B_FX = vF.valueGroup.relIndex vFX.valueGroup :=
    ValuationSubring.ramificationIndex_eq_relIndex_of_addValuation A_F B_FX vF vFX
      (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) vF.valueGroup vFX.valueGroup
      (Set.ext fun g ↦ by
        rw [SetLike.mem_coe, vF.mem_valueGroup_field_iff]
        exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦
          ⟨a, fun h0 ↦ by rw [h0, vF.map_zero] at ha; exact WithTop.top_ne_coe ha, ha⟩⟩)
      (Set.ext fun g ↦ by
        rw [SetLike.mem_coe, vFX.mem_valueGroup_field_iff]
        exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦
          ⟨a, fun h0 ↦ by rw [h0, vFX.map_zero] at ha; exact WithTop.top_ne_coe ha, ha⟩⟩)
  rw [← ValuationSubring.ramificationIndex_eq_ramificationIndexOver A_F B_FX, hram]
  have hx_mem : X - (α : Ω) ∈ (F⟮X⟯ : IntermediateField F Ω) :=
    sub_mem (IntermediateField.mem_adjoin_simple_self F X) (FX.algebraMap_mem ⟨(α : Ω), hα⟩)
  have hγ_mem : γ ∈ vFX.valueGroup := (vFX.mem_valueGroup_field_iff γ).mpr
    ⟨⟨X - (α : Ω), hx_mem⟩, fun h0 ↦ by
      have hXα : X = (α : Ω) := sub_eq_zero.mp (congrArg Subtype.val h0)
      rw [hXα] at hX; exact hX (mem_algebraicClosure_iff.mp α.2),
      by change w (X - (α : Ω)) = (γ : WithTop Γ); exact hmin.val_sub_eq⟩
  let H := vF.valueGroup.addSubgroupOf vFX.valueGroup
  let ψ : ℤ →+ (vFX.valueGroup ⧸ H) :=
    { toFun := fun m ↦ QuotientAddGroup.mk ⟨m • γ, vFX.valueGroup.zsmul_mem hγ_mem m⟩
      map_zero' := by
        change QuotientAddGroup.mk (⟨(0 : ℤ) • γ, _⟩ : vFX.valueGroup) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        have h0 : (⟨(0 : ℤ) • γ, vFX.valueGroup.zsmul_mem hγ_mem 0⟩ : vFX.valueGroup) = 0 :=
          Subtype.ext (zero_smul ℤ γ)
        rw [h0]; exact H.zero_mem
      map_add' := fun a b ↦ by
        rw [← QuotientAddGroup.mk_add]; congr 1; apply Subtype.ext; exact add_zsmul γ a b }
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨⟨δ, hδ⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx0, hx_val⟩ := (vFX.mem_valueGroup_field_iff δ).mp hδ
    have hXF := transcendental_of_isAlgebraic_base (F := F) hX
    let r : RatFunc F := (RatFunc.algEquivOfTranscendental X hXF).symm x
    obtain ⟨hx_eq, hr_num⟩ := aeval_ratFunc_eq hXF x
    have pick_idx : ∀ f : F[X], f ≠ 0 → ∃ c ∈ vF.valueGroup, ∃ i : ℕ,
        w (Polynomial.aeval X f) = ((c + (i : ℤ) • γ : Γ) : WithTop Γ) := fun f hf0 ↦ by
      obtain ⟨c, hc, i, hi_eq⟩ := aeval_eq_coe_add_nsmul_of_minOrder hX hres hmin F hα hf0
      obtain ⟨δc, hδc⟩ :=
        WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr hc))
      refine ⟨δc, (vF.mem_valueGroup_field_iff δc).mpr ⟨c, hc, hδc.symm⟩, i, ?_⟩
      rw [hi_eq, ← hδc, ← WithTop.coe_nsmul, natCast_zsmul, ← WithTop.coe_add]
    obtain ⟨c₁, hc₁, i₁, hi₁⟩ := pick_idx r.num (hr_num hx0)
    obtain ⟨c₂, hc₂, i₂, hi₂⟩ := pick_idx r.denom r.denom_ne_zero
    have hδ_eq : δ = (c₁ - c₂) + ((i₁ : ℤ) - (i₂ : ℤ)) • γ := WithTop.coe_inj.mp <| by
      change w (x : Ω) = _ at hx_val
      rw [← hx_val, hx_eq, w.map_div, hi₁, hi₂, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
      congr 1; rw [sub_smul]; abel
    refine ⟨(i₁ : ℤ) - (i₂ : ℤ), QuotientAddGroup.eq.mpr ?_⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    change -(((i₁ : ℤ) - (i₂ : ℤ)) • γ) + δ ∈ vF.valueGroup
    rw [hδ_eq]; convert vF.valueGroup.sub_mem hc₁ hc₂ using 1; abel
  have hker : ψ.ker = AddSubgroup.zmultiples (minOrder w F γ : ℤ) := by
    ext m; rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (⟨m • γ, vFX.valueGroup.zsmul_mem hγ_mem m⟩ : vFX.valueGroup) = 0 ↔
      _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change m • γ ∈ vF.valueGroup ↔ _
    rw [zsmul_mem_valueGroup_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [smul_eq_mul, mul_comm, ← hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, mul_comm, smul_eq_mul]⟩⟩
  let e_all : (vFX.valueGroup ⧸ H) ≃+ ZMod (minOrder w F γ) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (Int.quotientZMultiplesNatEquivZMod (minOrder w F γ)))
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_congr e_all.toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Ramification index `e(w|_{F⟮X⟯} / w|_F)` equals `minOrder w F γ`. -/
theorem ramificationIndex_eq_minOrder [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F)
    [(w.comap F.val.toRingHom).valuationSubring.valuation.HasExtension
      (w.comap (F⟮X⟯ : IntermediateField F Ω).val.toRingHom).valuationSubring.valuation] :
    (w.comap F.val.toRingHom).valuationSubring.ramificationIndex
      (w.comap (F⟮X⟯ : IntermediateField F Ω).val.toRingHom).valuationSubring =
      minOrder w F γ := by
  rw [ValuationSubring.ramificationIndex_eq_ramificationIndexOver]
  exact ramificationIndexOver_eq_minOrder hX hres hmin F hα

private lemma residue_aeval_poly_mem_adjoin {w : AddValuation Ω (WithTop Γ)}
    (F : IntermediateField k Ω) {y : Ω} (hy : y ∈ w.valuationSubring) (hy0 : w y = 0)
    (P : F[X]) (hP_val : ∀ m ∈ P.support, w ((P.coeff m : F) : Ω) = 0) :
    ∃ hmem : Polynomial.aeval y P ∈ w.valuationSubring,
      IsLocalRing.residue w.valuationSubring ⟨Polynomial.aeval y P, hmem⟩ ∈
        Algebra.adjoin ↥(w.residueIntermediateField F)
          {IsLocalRing.residue w.valuationSubring ⟨y, hy⟩} := by
  have hy_pow : ∀ m, ((P.coeff m : F) : Ω) * y ^ m ∈ w.valuationSubring := fun m ↦ by
    by_cases hm : m ∈ P.support
    · exact (w.mem_valuationSubring_iff).mpr
        (by rw [w.map_mul, w.map_pow, hP_val m hm, hy0, zero_add, nsmul_zero])
    · rw [Polynomial.notMem_support_iff.mp hm, ZeroMemClass.coe_zero, zero_mul]
      exact w.valuationSubring.zero_mem
  have hmem : Polynomial.aeval y P ∈ w.valuationSubring := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    exact Subring.sum_mem _ fun m _ ↦ hy_pow m
  refine ⟨hmem, ?_⟩
  let coeff_mem : ∀ m : P.support, ((P.coeff m.1 : F) : Ω) ∈ w.valuationSubring := fun m ↦
    (w.mem_valuationSubring_iff).mpr (hP_val m.1 m.2).ge
  have hsum_el : (⟨Polynomial.aeval y P, hmem⟩ : w.valuationSubring) =
      ∑ m ∈ P.support.attach,
        ⟨((P.coeff m.1 : F) : Ω), coeff_mem m⟩ * (⟨y, hy⟩ : w.valuationSubring) ^ m.1 := by
    apply Subtype.ext; push_cast
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      ← Finset.sum_attach P.support]
    exact Finset.sum_congr rfl fun m _ ↦ rfl
  rw [hsum_el, _root_.map_sum]
  refine Subalgebra.sum_mem _ fun m _ ↦ ?_
  rw [_root_.map_mul, _root_.map_pow]
  have hcoeff_res : IsLocalRing.residue w.valuationSubring
      ⟨((P.coeff m.1 : F) : Ω), coeff_mem m⟩ ∈ w.residueIntermediateField F :=
    (w.valuationSubring.mem_residueIntermediateField_iff F).mpr ⟨P.coeff m.1, coeff_mem m, rfl⟩
  exact Subalgebra.mul_mem _
    (Subalgebra.algebraMap_mem _ (⟨_, hcoeff_res⟩ : ↥(w.residueIntermediateField F)))
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) m.1)

/-- Residue field of `F⟮X⟯` equals `k_F(Z)` inside `w.ResidueField`. -/
theorem residueIntermediateField_adjoin_eq [IsAlgClosed Ω]
    {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω) [Algebra.IsAlgebraic k F]
    (hα : (α : Ω) ∈ F) (d : Fˣ)
    (hd : w ((d : F) : Ω) = ((-(minOrder w F γ • γ) : Γ) : WithTop Γ))
    {hy : ((d : F) : Ω) * (X - (α : Ω)) ^ minOrder w F γ ∈ w.valuationSubring} :
    w.residueIntermediateField (F⟮X⟯.restrictScalars k) =
      ((w.residueIntermediateField F)⟮IsLocalRing.residue w.valuationSubring
        ⟨((d : F) : Ω) * (X - (α : Ω)) ^ minOrder w F γ, hy⟩⟯).restrictScalars
          ↥(w.residueSubfield (algebraMap k Ω)) := by
  let e := minOrder w F γ
  let y : Ω := ((d : F) : Ω) * (X - (α : Ω)) ^ e
  let Z : w.ResidueField := IsLocalRing.residue w.valuationSubring ⟨y, hy⟩
  have hy0 : w y = 0 := by
    dsimp only [y]; rw [w.map_mul, w.map_pow, hd, hmin.val_sub_eq, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨u, hu_FX⟩, hu_mem, rfl⟩ :=
      (w.valuationSubring.mem_residueIntermediateField_iff _).mp hz
    by_cases hu0 : u = 0
    · rw [show (⟨u, hu_mem⟩ : w.valuationSubring) = 0 from Subtype.ext hu0, _root_.map_zero]
      exact zero_mem _
    by_cases hu_pos : 0 < w u
    · rw [(w.residue_eq_zero_iff ⟨u, hu_mem⟩).mpr hu_pos]; exact zero_mem _
    have hu_val : w u = 0 := le_antisymm (not_lt.mp hu_pos) hu_mem
    have hXF := transcendental_of_isAlgebraic_base (F := F) hX
    let q : RatFunc F := (RatFunc.algEquivOfTranscendental X hXF).symm ⟨u, hu_FX⟩
    obtain ⟨hu_eq_raw, hq_num⟩ := aeval_ratFunc_eq hXF ⟨u, hu_FX⟩
    have hu_eq : u = Polynomial.aeval X q.num / Polynomial.aeval X q.denom := hu_eq_raw
    have hnum0 : q.num ≠ 0 := hq_num (Subtype.coe_ne_coe.mp hu0)
    obtain ⟨r₁, c₁, P₁, rem₁, hr₁, _, hP₁_val, hwP₁, hc₁, hrem₁, hdec₁⟩ :=
      exists_taylor_block_decomp hX hres hmin F hα d hd hnum0
    obtain ⟨r₂, c₂, P₂, rem₂, hr₂, _, hP₂_val, hwP₂, hc₂, hrem₂, hdec₂⟩ :=
      exists_taylor_block_decomp hX hres hmin F hα d hd q.denom_ne_zero
    have hm₁ : w (Polynomial.aeval X q.num) = w ((c₁ : F) : Ω) + r₁ • (γ : WithTop Γ) := by
      rw [hdec₁, w.map_add_eq_of_lt_left]
      · rw [w.map_mul, w.map_mul, w.map_pow, hmin.val_sub_eq, hwP₁, add_zero]
      · rw [w.map_mul, w.map_mul, w.map_pow, hmin.val_sub_eq, hwP₁, add_zero, hc₁]; exact hrem₁
    have hm₂ : w (Polynomial.aeval X q.denom) = w ((c₂ : F) : Ω) + r₂ • (γ : WithTop Γ) := by
      rw [hdec₂, w.map_add_eq_of_lt_left]
      · rw [w.map_mul, w.map_mul, w.map_pow, hmin.val_sub_eq, hwP₂, add_zero]
      · rw [w.map_mul, w.map_mul, w.map_pow, hmin.val_sub_eq, hwP₂, add_zero, hc₂]; exact hrem₂
    obtain ⟨δ₁, hδ₁⟩ := WithTop.ne_top_iff_exists.mp
      (w.ne_top_iff.mpr (aeval_ne_zero_of_transcendental hXF hnum0))
    obtain ⟨δ₂, hδ₂⟩ := WithTop.ne_top_iff_exists.mp
      (w.ne_top_iff.mpr (aeval_ne_zero_of_transcendental hXF q.denom_ne_zero))
    have hm_eq : w (Polynomial.aeval X q.num) = w (Polynomial.aeval X q.denom) := by
      have h1 := hu_val.symm.trans (by rw [hu_eq, w.map_div])
      rw [← hδ₁, ← hδ₂, ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
        WithTop.coe_inj, eq_comm, sub_eq_zero] at h1
      rw [← hδ₁, ← hδ₂, WithTop.coe_inj]; exact h1
    have hcr_eq : w ((c₁ : F) : Ω) + r₁ • (γ : WithTop Γ) =
        w ((c₂ : F) : Ω) + r₂ • (γ : WithTop Γ) := hm₁.symm.trans (hm_eq.trans hm₂)
    have hr_eq : r₁ = r₂ := by
      have hmod := sub_minOrder_mod_eq w F γ c₁.ne_zero c₂.ne_zero hcr_eq
      rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
    subst hr_eq
    have hc_eq : w ((c₁ : F) : Ω) = w ((c₂ : F) : Ω) := (add_coe_eq_add_coe_iff (r₁ • γ)).mp
      (by simpa [WithTop.coe_nsmul] using hcr_eq)
    let denom0 : Ω := ((c₂ : F) : Ω) * (X - (α : Ω)) ^ r₁
    have hden0_ne : denom0 ≠ 0 := mul_ne_zero (Subtype.coe_ne_coe.mpr c₂.ne_zero)
      (pow_ne_zero _ fun h0 ↦ by
        have hXα : X = (α : Ω) := sub_eq_zero.mp h0
        rw [hXα] at hX; exact hX (mem_algebraicClosure_iff.mp α.2))
    have hden0_val : w denom0 = w ((c₁ : F) : Ω) + r₁ • (γ : WithTop Γ) := by
      dsimp only [denom0]; rw [w.map_mul, w.map_pow, hmin.val_sub_eq, hc_eq]
    have hrem₁_pos : 0 < w (rem₁ / denom0) := by
      rw [w.map_div, hden0_val]
      exact coe_sub_coe_ne_top_of_lt (hm₁ ▸ hδ₁ ▸ WithTop.coe_ne_top) (hc₁.symm ▸ hrem₁)
    have hrem₂_pos : 0 < w (rem₂ / denom0) := by
      rw [w.map_div, hden0_val, hc_eq]
      exact coe_sub_coe_ne_top_of_lt (hm₂ ▸ hδ₂ ▸ WithTop.coe_ne_top) (hc₂.symm ▸ hrem₂)
    obtain ⟨hP₁_mem, hP₁_in⟩ := residue_aeval_poly_mem_adjoin F hy hy0 P₁ hP₁_val
    obtain ⟨hP₂_mem, hP₂_in⟩ := residue_aeval_poly_mem_adjoin F hy hy0 P₂ hP₂_val
    have hc₁₂_mem : ((c₁ : F) : Ω) / ((c₂ : F) : Ω) ∈ w.valuationSubring :=
      (w.mem_valuationSubring_iff).mpr (by
        rw [w.map_div, hc_eq]; obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.mp
          (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr c₂.ne_zero))
        rw [← ha₂, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self, WithTop.coe_zero])
    have hc₁₂_res : IsLocalRing.residue w.valuationSubring ⟨_, hc₁₂_mem⟩ ∈
        w.residueIntermediateField F :=
      (w.valuationSubring.mem_residueIntermediateField_iff F).mpr ⟨c₁.1 / c₂.1, hc₁₂_mem, rfl⟩
    have hc₁₂_in : IsLocalRing.residue w.valuationSubring ⟨_, hc₁₂_mem⟩ ∈
        ((w.residueIntermediateField F)⟮Z⟯) :=
      IntermediateField.algebraMap_mem _ (⟨_, hc₁₂_res⟩ : ↥(w.residueIntermediateField F))
    have h_alg_le : Algebra.adjoin ↥(w.residueIntermediateField F) {Z} ≤
        ((w.residueIntermediateField F)⟮Z⟯).toSubalgebra :=
      Algebra.adjoin_le
        (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self _ Z))
    have hN_eq : Polynomial.aeval X q.num / denom0 =
        (((c₁ : F) : Ω) / ((c₂ : F) : Ω)) * Polynomial.aeval y P₁ + rem₁ / denom0 := by
      rw [hdec₁, add_div]; congr 1
      have hy_eq : Polynomial.aeval y P₁ =
          Polynomial.aeval (((c₁.1.1 * (X - (α : Ω)) ^ r₁ : Ω) * 0 + (d : F) : Ω) *
            (X - (α : Ω)) ^ e) P₁ := by
        simp [y]
      dsimp only [denom0]; rw [show e = minOrder w F γ from rfl] at *
      change _ = _ * Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ minOrder w F γ) P₁
      have hXα : X - (α : Ω) ≠ 0 := fun h0 ↦ by
        have h1 : X = (α : Ω) := sub_eq_zero.mp h0; rw [h1] at hX
        exact hX (mem_algebraicClosure_iff.mp α.2)
      field_simp [Subtype.coe_ne_coe.mpr c₂.ne_zero, hXα]
    have hD_eq : Polynomial.aeval X q.denom / denom0 =
        Polynomial.aeval y P₂ + rem₂ / denom0 := by
      rw [hdec₂, add_div]; congr 1
      dsimp only [denom0]
      change _ = Polynomial.aeval (((d : F) : Ω) * (X - (α : Ω)) ^ minOrder w F γ) P₂
      have hXα : X - (α : Ω) ≠ 0 := fun h0 ↦ by
        have h1 : X = (α : Ω) := sub_eq_zero.mp h0; rw [h1] at hX
        exact hX (mem_algebraicClosure_iff.mp α.2)
      field_simp [Subtype.coe_ne_coe.mpr c₂.ne_zero, hXα]
    have hN_mem : Polynomial.aeval X q.num / denom0 ∈ w.valuationSubring :=
      hN_eq ▸ add_mem (mul_mem hc₁₂_mem hP₁_mem) hrem₁_pos.le
    have hD_mem : Polynomial.aeval X q.denom / denom0 ∈ w.valuationSubring :=
      hD_eq ▸ add_mem hP₂_mem hrem₂_pos.le
    have hN_res : IsLocalRing.residue w.valuationSubring ⟨_, hN_mem⟩ =
        IsLocalRing.residue w.valuationSubring ⟨_, hc₁₂_mem⟩ *
          IsLocalRing.residue w.valuationSubring ⟨_, hP₁_mem⟩ := by
      have he1 : (⟨_, hN_mem⟩ : w.valuationSubring) =
          ⟨_, hc₁₂_mem⟩ * ⟨_, hP₁_mem⟩ + ⟨rem₁ / denom0, hrem₁_pos.le⟩ := Subtype.ext hN_eq
      rw [he1, _root_.map_add, _root_.map_mul,
        (w.residue_eq_zero_iff ⟨rem₁ / denom0, hrem₁_pos.le⟩).mpr hrem₁_pos, add_zero]
    have hD_res : IsLocalRing.residue w.valuationSubring ⟨_, hD_mem⟩ =
        IsLocalRing.residue w.valuationSubring ⟨_, hP₂_mem⟩ := by
      have he2 : (⟨_, hD_mem⟩ : w.valuationSubring) =
          ⟨_, hP₂_mem⟩ + ⟨rem₂ / denom0, hrem₂_pos.le⟩ := Subtype.ext hD_eq
      rw [he2, _root_.map_add,
        (w.residue_eq_zero_iff ⟨rem₂ / denom0, hrem₂_pos.le⟩).mpr hrem₂_pos, add_zero]
    have hD_ne : IsLocalRing.residue w.valuationSubring ⟨_, hD_mem⟩ ≠ 0 := by
      rw [hD_res]; exact (w.residue_ne_zero_iff ⟨_, hP₂_mem⟩).mpr hwP₂
    have hu_prod : (⟨u, hu_mem⟩ : w.valuationSubring) * ⟨_, hD_mem⟩ = ⟨_, hN_mem⟩ := by
      apply Subtype.ext
      change u * (Polynomial.aeval X q.denom / denom0) = Polynomial.aeval X q.num / denom0
      rw [hu_eq]; field_simp [aeval_ne_zero_of_transcendental hXF q.denom_ne_zero, hden0_ne]
    have hres_mul := congrArg (IsLocalRing.residue w.valuationSubring) hu_prod
    rw [_root_.map_mul] at hres_mul
    rw [eq_div_of_mul_eq hD_ne (hres_mul.trans hN_res), hD_res]
    exact div_mem (mul_mem hc₁₂_in (h_alg_le hP₁_in)) (h_alg_le hP₂_in)
  · intro z hz
    rw [IntermediateField.mem_restrictScalars] at hz
    have hy_FX : y ∈ F⟮X⟯.restrictScalars k := by
      change y ∈ (F⟮X⟯ : IntermediateField F Ω)
      exact mul_mem ((F⟮X⟯).algebraMap_mem d.1)
        (pow_mem (sub_mem (IntermediateField.mem_adjoin_simple_self F X)
          ((F⟮X⟯).algebraMap_mem ⟨(α : Ω), hα⟩)) e)
    have hbase : w.residueIntermediateField F ≤
        w.residueIntermediateField (F⟮X⟯.restrictScalars k) :=
      w.valuationSubring.residueIntermediateField_mono fun x hx ↦
        (IntermediateField.mem_restrictScalars k).mpr ((F⟮X⟯).algebraMap_mem ⟨x, hx⟩)
    have hZ : Z ∈ (w.residueIntermediateField (F⟮X⟯.restrictScalars k)).toSubfield :=
      (w.valuationSubring.mem_residueIntermediateField_iff _).mpr ⟨⟨y, hy_FX⟩, hy, rfl⟩
    let S := (w.residueIntermediateField (F⟮X⟯.restrictScalars k)).toSubfield
    exact IntermediateField.adjoin_le_subfield ↥(w.residueIntermediateField F) ({Z} : Set _)
      (K := S) (fun r ⟨c, hc⟩ ↦ hc ▸ hbase c.2) (Set.singleton_subset_iff.mpr hZ) hz

/-- **Simple-transcendental residue characterization (`[APZ1, Corollary 2.3]`)**: for any
minimal pair `(α, γ)` of `(w, X)` over `k`, there exists `Z' : w.ResidueField` transcendental
over `k(α)v` such that `k(X)v = k(α)v(Z')` inside `w.ResidueField`. -/
theorem exists_transcendental_residueIntermediateField_adjoin_eq [IsAlgClosed Ω]
    {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}
    (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) :
    ∃ Z' : w.ResidueField,
      Transcendental ↥(w.residueIntermediateField (k⟮(α : Ω)⟯ : IntermediateField k Ω)) Z' ∧
        w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω) =
          ((w.residueIntermediateField (k⟮(α : Ω)⟯ : IntermediateField k Ω))⟮Z'⟯).restrictScalars
            ↥(w.residueSubfield (algebraMap k Ω)) := by
  let Kα : IntermediateField k Ω := k⟮(α : Ω)⟯
  have : Algebra.IsAlgebraic k Kα :=
    IntermediateField.isAlgebraic_adjoin_simple (mem_algebraicClosure_iff'.mp α.2)
  have hα_mem : (α : Ω) ∈ Kα := IntermediateField.mem_adjoin_simple_self k (α : Ω)
  obtain ⟨d, hd⟩ := exists_unit_val_eq_neg_minOrder w Kα γ
  obtain ⟨hy, hZ_trans⟩ := transcendental_residue_mul_sub_pow hX hres hmin Kα hα_mem d hd
  let Z : w.ResidueField := IsLocalRing.residue w.valuationSubring
    ⟨((d : Kα) : Ω) * (X - (α : Ω)) ^ minOrder w Kα γ, hy⟩
  have htop : w.residueIntermediateField (Kα⟮X⟯.restrictScalars k) =
      ((w.residueIntermediateField Kα)⟮Z⟯).restrictScalars
        ↥(w.residueSubfield (algebraMap k Ω)) :=
    residueIntermediateField_adjoin_eq hX hres hmin Kα hα_mem d hd (hy := hy)
  have hle_left : w.residueIntermediateField Kα ≤
      w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω) :=
    hmin.residueIntermediateField_adjoin_center_le
  have hle_right : w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω) ≤
      w.residueIntermediateField (Kα⟮X⟯.restrictScalars k) :=
    w.valuationSubring.residueIntermediateField_mono
      (IntermediateField.adjoin_simple_le_iff.mpr
        ((IntermediateField.mem_restrictScalars k).mpr
          (IntermediateField.mem_adjoin_simple_self Kα X)))
  have hlt : w.residueIntermediateField Kα <
      w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω) := by
    refine lt_of_le_of_ne hle_left fun heq ↦ ?_
    obtain ⟨u, hu_mem, hu_trans⟩ :=
      exists_transcendental_mem_residueIntermediateField_adjoin_simple w hres
    rw [← heq] at hu_mem
    have : FiniteDimensional k Kα :=
      IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp α.2)
    let BKα := w.valuationSubring.comap Kα.val.toRingHom
    let Bk := BKα.comap (algebraMap k Kα)
    have _ : FiniteDimensional (IsLocalRing.ResidueField Bk) (IsLocalRing.ResidueField BKα) :=
      Bk.finiteDimensional_residueField BKα
    have hBk_mem : ∀ c : k, c ∈ Bk ↔ c ∈ w.valuationSubring.comap (algebraMap k Ω) :=
      fun _ ↦ Iff.rfl
    let eBk : Bk ≃+* w.valuationSubring.comap (algebraMap k Ω) :=
      { toFun := fun x ↦ ⟨x.1, (hBk_mem x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hBk_mem x.1).mpr x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
    let e₁ : IsLocalRing.ResidueField Bk ≃+* ↥(w.residueSubfield (algebraMap k Ω)) :=
      (IsLocalRing.ResidueField.mapEquiv eBk).trans
        (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω))
    let e₂ : IsLocalRing.ResidueField BKα ≃+* ↥(w.residueIntermediateField Kα) :=
      (w.valuationSubring.residueFieldEquivResidueSubfield Kα.val.toRingHom).trans
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
    have hcomm : (algebraMap ↥(w.residueSubfield (algebraMap k Ω))
        ↥(w.residueIntermediateField Kα)).comp e₁.toRingHom =
        e₂.toRingHom.comp (algebraMap (IsLocalRing.ResidueField Bk)
          (IsLocalRing.ResidueField BKα)) := by
      apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      apply Subtype.ext
      change w.valuationSubring.residueEmbed (algebraMap k Ω) (IsLocalRing.residue _ _) =
        w.valuationSubring.residueEmbed Kα.val.toRingHom (IsLocalRing.residue _ _)
      rw [ValuationSubring.residueEmbed_residue, ValuationSubring.residueEmbed_residue]; rfl
    let x_pre := e₂.symm ⟨u, hu_mem⟩
    let P_pre := minpoly (IsLocalRing.ResidueField Bk) x_pre
    have hP_pre0 : P_pre ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x_pre)
    have hP_map0 : P_pre.map e₁.toRingHom ≠ 0 :=
      Polynomial.map_ne_zero_iff e₁.injective |>.mpr hP_pre0
    have hP_eval : Polynomial.aeval (⟨u, hu_mem⟩ : ↥(w.residueIntermediateField Kα))
        (P_pre.map e₁.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm,
        show (⟨u, hu_mem⟩ : ↥(w.residueIntermediateField Kα)) = e₂.toRingHom x_pre from
          (e₂.apply_symm_apply _).symm, ← Polynomial.hom_eval₂, ← _root_.map_zero e₂.toRingHom]
      congr 1; exact minpoly.aeval (IsLocalRing.ResidueField Bk) x_pre
    have halg_sub : IsAlgebraic ↥(w.residueSubfield (algebraMap k Ω))
        (⟨u, hu_mem⟩ : ↥(w.residueIntermediateField Kα)) :=
      ⟨P_pre.map e₁.toRingHom, hP_map0, hP_eval⟩
    exact hu_trans (halg_sub.algHom (w.residueIntermediateField Kα).val)
  let L_res := w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω)
  let L_top := ((w.residueIntermediateField Kα)⟮Z⟯)
  let R_top : IntermediateField ↥(w.residueSubfield (algebraMap k Ω)) w.ResidueField :=
    L_top.restrictScalars ↥(w.residueSubfield (algebraMap k Ω))
  have hM_le : L_res ≤ R_top := hle_right.trans htop.le
  have hR_gen : ∃ z : ↥L_top, Transcendental ↥(w.residueIntermediateField Kα) z ∧
      (w.residueIntermediateField Kα)⟮z⟯ = ⊤ :=
    ⟨⟨Z, IntermediateField.mem_adjoin_simple_self _ Z⟩, fun halg ↦ hZ_trans (halg.algHom L_top.val),
      by
        rw [_root_.eq_top_iff]
        rintro x -
        let xval : w.ResidueField := x.1
        have hx : xval ∈ L_top := x.2
        have hsub : ((w.residueIntermediateField Kα)⟮
            (⟨Z, IntermediateField.mem_adjoin_simple_self _ Z⟩ : ↥L_top)⟯).map L_top.val =
            L_top := by
          rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
        rw [← hsub] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        exact L_top.val.injective hyx ▸ hy⟩
  let M_sub : IntermediateField ↥(w.residueIntermediateField Kα) ↥L_top :=
    { carrier := {x : ↥L_top | (x : w.ResidueField) ∈ L_res}
      zero_mem' := L_res.zero_mem
      one_mem' := L_res.one_mem
      add_mem' := fun hx hy ↦ L_res.add_mem hx hy
      mul_mem' := fun hx hy ↦ L_res.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ L_res.inv_mem hx
      algebraMap_mem' := fun c ↦ hle_left c.2 }
  have hM_ne : M_sub ≠ ⊥ := fun hbot ↦ hlt.ne' <| by
    refine le_antisymm ?_ hle_left
    intro x hx
    have hxM : (⟨x, hM_le hx⟩ : ↥L_top) ∈ M_sub := hx
    rw [hbot] at hxM
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxM
    have hcx : (c : w.ResidueField) = x := congrArg Subtype.val hc
    exact hcx ▸ c.2
  obtain ⟨z', hz'_trans, hz'_top⟩ :=
    PaperLib.IntermediateField.exists_transcendental_adjoin_eq_top_of_ne_bot hR_gen hM_ne
  refine ⟨((z' : ↥L_top) : w.ResidueField), ?_, ?_⟩
  · rintro ⟨P, hP0, hPz'⟩
    refine hz'_trans ⟨P, hP0, M_sub.val.injective (L_top.val.injective ?_)⟩
    change L_top.val (M_sub.val (Polynomial.aeval z' P)) = L_top.val (M_sub.val 0)
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      _root_.map_zero, _root_.map_zero]
    exact hPz'
  · apply le_antisymm
    · intro x hx
      rw [IntermediateField.mem_restrictScalars]
      let T := (w.residueIntermediateField Kα)⟮((z' : ↥L_top) : w.ResidueField)⟯
      let S_pre : IntermediateField ↥(w.residueIntermediateField Kα) ↥M_sub :=
        { carrier := {y : ↥M_sub | ((y : ↥L_top) : w.ResidueField) ∈ T}
          zero_mem' := T.zero_mem
          one_mem' := T.one_mem
          add_mem' := fun ha hb ↦ T.add_mem ha hb
          mul_mem' := fun ha hb ↦ T.mul_mem ha hb
          inv_mem' := fun {ha} hha ↦ T.inv_mem hha
          algebraMap_mem' := fun c ↦ T.algebraMap_mem c }
      have hle_S : (w.residueIntermediateField Kα)⟮z'⟯ ≤ S_pre :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
          (IntermediateField.mem_adjoin_simple_self _ _))
      exact hle_S (hz'_top.ge (Set.mem_univ (⟨⟨x, hM_le hx⟩, hx⟩ : ↥M_sub)))
    · intro x hx
      rw [IntermediateField.mem_restrictScalars] at hx
      exact IntermediateField.adjoin_le_subfield ↥(w.residueIntermediateField Kα)
        ({((z' : ↥L_top) : w.ResidueField)} : Set _) (K := L_res.toSubfield)
        (fun r ⟨c, hc⟩ ↦ hc ▸ hle_left c.2) (Set.singleton_subset_iff.mpr z'.2) hx

/-- When `(α : Ω) ∈ ⊥` and `d : k` satisfies `w (algebraMap k Ω d) = -(e • γ)`, every
`f : k[X]` with `w (f(X)) = 0` has residue in `k_v[Z]`. -/
theorem aeval_residue_mem_adjoin [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (hα : (α : Ω) ∈ (⊥ : IntermediateField k Ω))
    {d : k} (hd : w (algebraMap k Ω d) = ((-(minOrder w (⊥ : IntermediateField k Ω) γ • γ) :
      Γ) : WithTop Γ))
    {hy : algebraMap k Ω d * (X - (α : Ω)) ^ minOrder w (⊥ : IntermediateField k Ω) γ ∈
      w.valuationSubring}
    {f : k[X]} (hf : w (Polynomial.aeval X f) = 0) :
    IsLocalRing.residue w.valuationSubring
      ⟨Polynomial.aeval X f, (w.mem_valuationSubring_iff).mpr hf.ge⟩ ∈
      Algebra.adjoin ↥(w.residueIntermediateField (⊥ : IntermediateField k Ω))
        {IsLocalRing.residue w.valuationSubring ⟨_, hy⟩} := by
  let F := (⊥ : IntermediateField k Ω)
  let e := minOrder w F γ
  let y : Ω := algebraMap k Ω d * (X - (α : Ω)) ^ e
  have hf0 : f ≠ 0 := fun h0 ↦ by
    rw [h0, _root_.map_zero, w.map_zero] at hf; exact WithTop.top_ne_zero hf
  have hd0 : d ≠ 0 := fun h0 ↦ by
    rw [h0, _root_.map_zero, w.map_zero] at hd; exact WithTop.top_ne_coe hd
  let dF : Fˣ :=
    Units.mk0 (algebraMap k F d) ((map_ne_zero_iff _ (algebraMap k F).injective).mpr hd0)
  let fF : F[X] := f.map (algebraMap k F)
  have haevF : Polynomial.aeval X fF = Polynomial.aeval X f := by
    simp [fF, Polynomial.aeval_map_algebraMap]
  obtain ⟨r, c₀, P, rem, hr, _, hP_val, _, hc₀, hrem, hdecomp⟩ :=
    exists_taylor_block_decomp hX hres hmin F hα dF hd (Polynomial.map_ne_zero hf0)
  have hm_inf : w ((c₀ : F) : Ω) + r • (γ : WithTop Γ) = 0 := by
    rw [hc₀, ← aeval_eq_inf_taylor hX hres hmin F hα fF, haevF, hf]
  have hr0 : r = 0 := by
    obtain ⟨δ₀, hδ₀⟩ :=
      WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr (Subtype.coe_ne_coe.mpr c₀.ne_zero))
    have hmem_r : r • γ ∈ (w.comap F.val.toRingHom).valueGroup := by
      have hm_eq : δ₀ + (r : ℤ) • γ = 0 := WithTop.coe_inj.mp <| by
        rw [WithTop.coe_add, hδ₀, natCast_zsmul, WithTop.coe_nsmul]
        exact hm_inf
      rw [← natCast_zsmul, eq_neg_of_add_eq_zero_right hm_eq]
      exact (w.comap F.val.toRingHom).valueGroup.neg_mem
        (((w.comap F.val.toRingHom).mem_valueGroup_field_iff δ₀).mpr ⟨_, c₀.ne_zero, hδ₀.symm⟩)
    exact Nat.eq_zero_of_dvd_of_lt ((nsmul_mem_valueGroup_iff w F γ r).mp hmem_r) hr
  subst hr0
  rw [zero_nsmul, add_zero] at hm_inf
  rw [pow_zero, mul_one] at hdecomp
  have hc₀_mem : ((c₀ : F) : Ω) ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hm_inf.ge
  have hy0 : w y = 0 := by
    dsimp only [y]; rw [w.map_mul, w.map_pow, hd, hmin.val_sub_eq, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  obtain ⟨hP_mem, hP_in⟩ := residue_aeval_poly_mem_adjoin F hy hy0 P hP_val
  have hrem_pos : 0 < w rem := by
    have hinf_eq : (Polynomial.taylor ⟨(α : Ω), hα⟩ fF).support.inf
        (fun i ↦ w (((Polynomial.taylor ⟨(α : Ω), hα⟩ fF).coeff i : F) : Ω) +
          i • (γ : WithTop Γ)) = 0 := by
      rw [← aeval_eq_inf_taylor hX hres hmin F hα fF, haevF, hf]
    exact hinf_eq ▸ hrem
  have hres_eq : IsLocalRing.residue w.valuationSubring
      ⟨Polynomial.aeval X f, (w.mem_valuationSubring_iff).mpr hf.ge⟩ =
      IsLocalRing.residue w.valuationSubring ⟨_, hc₀_mem⟩ *
        IsLocalRing.residue w.valuationSubring ⟨_, hP_mem⟩ := by
    have he1 : (⟨Polynomial.aeval X f, (w.mem_valuationSubring_iff).mpr hf.ge⟩ :
        w.valuationSubring) = ⟨_, hc₀_mem⟩ * ⟨_, hP_mem⟩ + ⟨rem, hrem_pos.le⟩ :=
      Subtype.ext (haevF.symm.trans hdecomp)
    rw [he1, _root_.map_add, _root_.map_mul,
      (w.residue_eq_zero_iff ⟨rem, hrem_pos.le⟩).mpr hrem_pos, add_zero]
  rw [hres_eq]
  have hc₀_res : IsLocalRing.residue w.valuationSubring ⟨_, hc₀_mem⟩ ∈
      w.residueIntermediateField F :=
    (w.valuationSubring.mem_residueIntermediateField_iff F).mpr ⟨c₀.1, hc₀_mem, rfl⟩
  exact Subalgebra.mul_mem _
    (Subalgebra.algebraMap_mem _ (⟨_, hc₀_res⟩ : ↥(w.residueIntermediateField F))) hP_in

private lemma isMinimalPair_zero_of_val_eq {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hmin : w.IsMinimalPair k X α γ)
    (hwX : w X = (γ : WithTop Γ)) : w.IsMinimalPair k X 0 γ := by
  have hsub : (γ : WithTop Γ) ≤ w (((0 : _root_.algebraicClosure k Ω) : Ω) - (α : Ω)) := by
    rw [ZeroMemClass.coe_zero, zero_sub, w.map_neg, show (α : Ω) = X - (X - (α : Ω)) by ring]
    exact (le_min hwX.ge hmin.val_sub_eq.ge).trans
      (w.map_le_sub (min_le_left _ _) (min_le_right _ _))
  exact hmin.of_sub_le_of_mem_bot 0 hsub (⊥ : IntermediateField k Ω).zero_mem

/-- **Gauß valuation criterion**: for a minimal pair `(α, γ)` of `(w, X)` over `k`, `w` is a
Gauß valuation on `k⟮X⟯` over `k` if and only if `w X = γ`. -/
theorem isGaussValuation_iff [IsAlgClosed Ω] {w : AddValuation Ω (WithTop Γ)}
    {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) :
    w.IsGaussValuation k X ↔ w X = (γ : WithTop Γ) := by
  refine ⟨fun hg ↦ le_antisymm hmin.val_le_self ?_, fun hwX ↦ ?_⟩
  · by_contra hnot
    have hlt : w X < (γ : WithTop Γ) :=
      lt_of_le_of_ne hmin.val_le_self (fun h ↦ hnot h.symm.le)
    obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hg.1)
    have hδγ : δ < γ := WithTop.coe_lt_coe.mp (hδ ▸ hlt)
    have hα_val : w (α : Ω) = (δ : WithTop Γ) := by
      rw [show (α : Ω) = X - (X - (α : Ω)) by ring,
        w.map_sub_eq_of_lt_left (hlt.trans_eq hmin.val_sub_eq.symm), hδ]
    let f : k[X] := minpoly k (α : Ω)
    have hf0 : f ≠ 0 := (minpoly.monic (mem_algebraicClosure_iff'.mp α.2)).ne_zero
    let fΩ : Polynomial Ω := f.map (algebraMap k Ω)
    let pf := Polynomial.taylor (α : Ω) fΩ
    have haev_ne : Polynomial.aeval X f ≠ 0 := aeval_ne_zero_of_transcendental hX hf0
    have hpf_coeff0 : pf.coeff 0 = 0 := by
      rw [Polynomial.taylor_coeff_zero, Polynomial.eval_map_algebraMap, minpoly.aeval]
    have haev_sum : Polynomial.aeval X f =
        ∑ j ∈ pf.support, pf.coeff j * (X - (α : Ω)) ^ j := by
      rw [← Polynomial.aeval_map_algebraMap Ω X f]
      change Polynomial.aeval X fΩ = _
      conv_lhs => rw [← Polynomial.sum_taylor_eq fΩ (α : Ω), Polynomial.sum_def, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [pf]
    have hterm_gt : ∀ j ∈ pf.support, w (Polynomial.aeval X f) <
        w (pf.coeff j * (X - (α : Ω)) ^ j) := fun j hj ↦ by
      have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦
        Polynomial.mem_support_iff.mp hj (hj0 ▸ hpf_coeff0)
      have hj_coeff : pf.coeff j = ∑ i ∈ f.support,
          algebraMap k Ω (f.coeff i) * (α : Ω) ^ (i - j) * (i.choose j : Ω) := by
        rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply, Polynomial.eval_sum,
          Polynomial.sum_def]
        dsimp only [fΩ]
        rw [Polynomial.support_map_of_injective _ (algebraMap k Ω).injective]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Polynomial.eval_monomial, Polynomial.coeff_map]; ring
      rw [hj_coeff, Finset.sum_mul]
      refine w.map_lt_sum (w.ne_top_iff.mpr haev_ne) fun i hi ↦ ?_
      by_cases hij : j ≤ i
      · have hc_ne : algebraMap k Ω (f.coeff i) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap k Ω).injective).mpr (Polynomial.mem_support_iff.mp hi)
        obtain ⟨δc, hδc⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hc_ne)
        have hnat_nonneg : (0 : WithTop Γ) ≤ w (i.choose j : Ω) := by
          induction (i.choose j) with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_succ]
            exact (le_min ih (by simp)).trans (w.map_add _ 1)
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hα_val,
          hmin.val_sub_eq, ← hδc, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
        have hle1 : ((δc + ((i - j) • δ + j • γ) : Γ) : WithTop Γ) ≤
            (δc : WithTop Γ) + ((i - j) • δ : Γ) + w (i.choose j : Ω) + (j • γ : Γ) := by
          rw [WithTop.coe_add, WithTop.coe_add, ← add_assoc (δc : WithTop Γ)]
          exact add_le_add (le_add_of_nonneg_right hnat_nonneg) le_rfl
        have h1 : w (Polynomial.aeval X f) ≤ ((δc + i • δ : Γ) : WithTop Γ) := by
          rw [hg.2 f, WithTop.coe_add, hδc, WithTop.coe_nsmul, hδ]
          exact Finset.inf_le hi
        have h2 : ((δc + i • δ : Γ) : WithTop Γ) <
            ((δc + ((i - j) • δ + j • γ) : Γ) : WithTop Γ) := by
          rw [WithTop.coe_lt_coe]
          have hnsmul_eq : i • δ = (i - j) • δ + j • δ := by
            rw [← add_nsmul, Nat.sub_add_cancel hij]
          rw [hnsmul_eq]
          exact add_lt_add_right (add_lt_add_right (nsmul_lt_nsmul_right hj_pos.ne' hδγ) _) _
        exact h1.trans_lt (h2.trans_le hle1)
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hij), Nat.cast_zero, mul_zero, zero_mul,
          w.map_zero]
        exact (w.ne_top_iff.mpr haev_ne).lt_top
    have hlt_self : w (Polynomial.aeval X f) < w (Polynomial.aeval X f) := by
      conv_rhs => rw [haev_sum]
      exact w.map_lt_sum (w.ne_top_iff.mpr haev_ne) hterm_gt
    exact lt_irrefl _ hlt_self
  · refine ⟨fun hX0 ↦ by rw [hX0, w.map_zero] at hwX; exact WithTop.top_ne_coe hwX, fun f ↦ ?_⟩
    have hmin0 := isMinimalPair_zero_of_val_eq hmin hwX
    let fF : (⊥ : IntermediateField k Ω)[X] := f.map (algebraMap k (⊥ : IntermediateField k Ω))
    have haevF : Polynomial.aeval X fF = Polynomial.aeval X f := by
      simp [fF, Polynomial.aeval_map_algebraMap]
    rw [← haevF, aeval_eq_inf_taylor hX hres hmin0 (⊥ : IntermediateField k Ω)
      (⊥ : IntermediateField k Ω).zero_mem fF,
      show (⟨((0 : _root_.algebraicClosure k Ω) : Ω),
        (⊥ : IntermediateField k Ω).zero_mem⟩ : ↥(⊥ : IntermediateField k Ω)) = 0 from
        Subtype.ext rfl,
      Polynomial.taylor_zero]
    dsimp only [fF]
    rw [Polynomial.support_map_of_injective _ (algebraMap k (⊥ : IntermediateField k Ω)).injective]
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_map, hwX]; rfl

/-- `w` is a Gauß valuation on `k⟮X⟯` over `k` if and only if `(0, γ)` is a minimal pair. -/
theorem isGaussValuation_iff_isMinimalPair_zero [IsAlgClosed Ω]
    {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}
    (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) :
    w.IsGaussValuation k X ↔ w.IsMinimalPair k X 0 γ := by
  rw [hmin.isGaussValuation_iff hX hres]
  exact ⟨isMinimalPair_zero_of_val_eq hmin, fun h0 ↦ by simpa using h0.val_sub_eq⟩

/-- If `w` is not a Gauß valuation on `k⟮X⟯` over `k`, then `w α = w X < γ`. -/
theorem val_eq_of_not_isGaussValuation [IsAlgClosed Ω]
    {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}
    (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) (hnot : ¬ w.IsGaussValuation k X) :
    w (α : Ω) = w X ∧ w X < (γ : WithTop Γ) := by
  have hlt : w X < (γ : WithTop Γ) :=
    lt_of_le_of_ne hmin.val_le_self (mt (hmin.isGaussValuation_iff hX hres).mpr hnot)
  refine ⟨?_, hlt⟩
  rw [show (α : Ω) = X - (X - (α : Ω)) by ring]
  exact w.map_sub_eq_of_lt_left (hlt.trans_eq hmin.val_sub_eq.symm)

end ShiftedGaussStructure

end IsMinimalPair

end AddValuation
