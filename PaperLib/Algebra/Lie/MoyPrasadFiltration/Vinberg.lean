module

public import PaperLib.Algebra.Lie.MoyPrasadFiltration.Basic
public import Mathlib.Algebra.Lie.Classical

import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Contracting Cocharacters, Vinberg Gradings, and $\mathfrak{sl}_2(\mathbb{Q})$ Witnesses

This module establishes the Hilbert--Mumford contracting-cocharacter sandwich and dual annihilator
characterization for Moy--Prasad current submodules, constructs periodic $\mathbb{Z}/q\mathbb{Z}$
Vinberg gradings `vinbergPiece` and canonical graded Moy--Prasad quotient equivalences, and
provides concrete root-space and Moy--Prasad witnesses on `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`.

## Main declarations

* `TauCeti.CurrentAlgebra.exists_moyPrasadSubmodule_perturbWeight_sandwich`,
  `TauCeti.CurrentAlgebra.apply_eq_zero_of_mem_moyPrasadSubmodule_perturbWeight`,
  `TauCeti.CurrentAlgebra.vanish_moyPrasadStrictSubmodule_and_single_tmul_of_sandwich`,
  `TauCeti.CurrentAlgebra.exists_sandwich_moyPrasadSubmodule_ker_iff`: Hilbert--Mumford
  contracting-cocharacter sandwich and dual annihilator characterization.
* `TauCeti.CurrentAlgebra.vinbergPiece`, `TauCeti.CurrentAlgebra.integralGradeSubmodule`,
  `TauCeti.CurrentAlgebra.integralGradeLieSubalgebra`,
  `TauCeti.CurrentAlgebra.lie_mem_vinbergPiece`,
  `TauCeti.CurrentAlgebra.vinbergPiece_zero_eq_integralGradeSubmodule`,
  `TauCeti.CurrentAlgebra.iSupIndep_vinbergPiece`,
  `TauCeti.CurrentAlgebra.moyPrasadQuotientVinbergEquiv`,
  `TauCeti.CurrentAlgebra.moyPrasadQuotientZeroLieEquiv`,
  `TauCeti.CurrentAlgebra.moyPrasadQuotientOriginZeroLieEquiv`: periodic $\mathbb{Z}/q\mathbb{Z}$
  Vinberg grading and canonical graded Moy--Prasad equivalences.
* `TauCeti.CurrentAlgebra.sl2WeightSubmodule`,
  `TauCeti.CurrentAlgebra.isInternal_sl2WeightSubmodule`,
  `TauCeti.CurrentAlgebra.lie_mem_sl2WeightSubmodule`, `TauCeti.CurrentAlgebra.sl2QuarterPairing`,
  `TauCeti.CurrentAlgebra.isLieAbelian_sl2_moyPrasadQuotient_half`,
  `TauCeti.CurrentAlgebra.nontrivial_sl2_moyPrasadQuotient_half`,
  `TauCeti.CurrentAlgebra.sl2MoyPrasadOriginZeroLieEquiv`,
  `TauCeti.CurrentAlgebra.not_isLieAbelian_sl2_moyPrasadQuotient_origin_zero`: concrete root-space
  and Moy--Prasad witnesses on `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct LaurentSeries DirectSum

namespace TauCeti.CurrentAlgebra

attribute [local instance 1100] HahnSeries.instAlgebra

section Aux

private lemma ceil_sub_le_iff {r b : ℝ} {n : ℤ} : ⌈r - b⌉ ≤ n ↔ r ≤ b + (n : ℝ) := by
  rw [Int.ceil_le]; constructor <;> intro h <;> linarith

private lemma floor_sub_add_one_le_iff {r b : ℝ} {n : ℤ} :
    ⌊r - b⌋ + 1 ≤ n ↔ r < b + (n : ℝ) := by
  rw [show (⌊r - b⌋ + 1 ≤ n ↔ ¬ n ≤ ⌊r - b⌋) by omega, Int.le_floor, not_le]
  constructor <;> intro h <;> linarith

private lemma exists_pos_forall_lt_of_finset {W : Type*} (S : Finset W) (f : W → ℝ)
    (hf : ∀ α ∈ S, 0 < f α) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ α ∈ S, ε < f α := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨α, hα, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image f) (hS.image f))
    exact ⟨(S.image f).min' (hS.image f), hmin ▸ hf α hα, fun ε _ hε β hβ ↦
      hε.trans_le (Finset.min'_le (S.image f) (f β) (Finset.mem_image_of_mem f hβ))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
    exact ⟨1, zero_lt_one, fun _ _ _ _ hα ↦ False.elim (Finset.notMem_empty _ hα)⟩

private lemma le_orderTop_sub_single_coeff {R : Type*} [CommRing R] {f : R⸨X⸩} {N : ℤ}
    (hf : (N : WithTop ℤ) ≤ f.orderTop) :
    ((N + 1 : ℤ) : WithTop ℤ) ≤ (f - HahnSeries.single N (f.coeff N)).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]; intro m hm
  have hm' := WithTop.coe_lt_coe.mp hm; rw [HahnSeries.coeff_sub]
  rcases lt_or_eq_of_le (by omega : m ≤ N) with hlt | rfl
  · rw [HahnSeries.le_orderTop_iff_forall.mp hf m (WithTop.coe_lt_coe.mpr hlt),
      HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
  · rw [HahnSeries.coeff_single_same, sub_self]

private lemma biSup_weight_induction {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {gSub : W → Submodule R L} {P : W → Prop} {Q : L → Prop} (h0 : Q 0)
    (hadd : ∀ x₁ x₂, Q x₁ → Q x₂ → Q (x₁ + x₂)) (hmem : ∀ α, P α → ∀ x ∈ gSub α, Q x) {x : L}
    (hx : x ∈ ⨆ (α : W) (_ : P α), gSub α) : Q x := by
  induction hx using Submodule.iSup_induction' with
  | mem α _ hx' =>
    induction hx' using Submodule.iSup_induction' with
    | mem hα x'' hx'' => exact hmem α hα x'' hx''
    | zero => exact h0
    | add _ _ _ _ ih₁ ih₂ => exact hadd _ _ ih₁ ih₂
  | zero => exact h0
  | add _ _ _ _ ih₁ ih₂ => exact hadd _ _ ih₁ ih₂

private lemma decompose_of_mem_weight {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [DecidableEq W] {gSub : W → Submodule R L} (hg : DirectSum.IsInternal gSub) {α : W} {x : L}
    (hx : x ∈ gSub α) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap gSub) hg).symm x =
      DirectSum.lof R W (fun β ↦ gSub β) α ⟨x, hx⟩ := by
  ext β; rcases eq_or_ne α β with rfl | hne
  · rw [hg.ofBijective_coeLinearMap_of_mem hx, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · rw [hg.ofBijective_coeLinearMap_of_mem_ne hne hx, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne.symm]
end Aux

/-! ### 1. Hilbert--Mumford contracting-cocharacter sandwich and dual annihilator -/

section CocharacterAnnihilator

variable {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommMonoid W]
variable {gSub : W → Submodule R L}

private noncomputable def cocharacterGap (v : W →+ ℝ) (r : ℝ) (α : W) : ℝ :=
  min (((⌊r - v α⌋ : ℝ) + 1) - (r - v α)) ((r - v α) - ((⌈r - v α⌉ : ℝ) - 1))

private lemma exists_cocharacter_radius (v β : W →+ ℝ) (r : ℝ) (S : Finset W) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ α ∈ S, ε * |β α| < cocharacterGap v r α := by
  obtain ⟨ε₀, hε₀, hlt⟩ := exists_pos_forall_lt_of_finset S
    (fun α ↦ cocharacterGap v r α / (|β α| + 1)) fun α _ ↦ div_pos
      (lt_min (by linarith [Int.lt_floor_add_one (r - v α)])
        (by linarith [Int.ceil_lt_add_one (r - v α)])) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt α hα ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (by linarith : |β α| ≤ |β α| + 1) hε_pos.le).trans_lt
    ((lt_div_iff₀ (by positivity)).mp (hlt ε hε_pos hε_lt α hα))

private lemma ceil_le_ceil_perturbWeight {v β : W →+ ℝ} {r ε : ℝ} {α : W}
    (hε_pos : 0 < ε) (hprod : ε * |β α| < cocharacterGap v r α) :
    ⌈r - v α⌉ ≤ ⌈r - perturbWeight v β ε α⌉ := by
  have hright := hprod.trans_le (min_le_right _ _)
  have hpos : ε * β α ≤ ε * |β α| := mul_le_mul_of_nonneg_left (le_abs_self (β α)) hε_pos.le
  have hc : r - (v α + ε * β α) ≤ (⌈r - perturbWeight v β ε α⌉ : ℝ) := by
    simpa only [perturbWeight_apply] using Int.le_ceil (r - perturbWeight v β ε α)
  have hlt_int : ⌈r - v α⌉ - 1 < ⌈r - perturbWeight v β ε α⌉ :=
    Int.cast_lt.mp (by push_cast; linarith : ((⌈r - v α⌉ - 1 : ℤ) : ℝ) < _)
  omega

private lemma moyPrasadSubmodule_sandwich_of_gap (v β : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) {ε : ℝ} (hε_pos : 0 < ε)
    (hgap : ∀ α ∈ S, ε * |β α| < cocharacterGap v r α) :
    moyPrasadStrictSubmodule gSub v r ≤ moyPrasadSubmodule gSub (perturbWeight v β ε) r ∧
      moyPrasadSubmodule gSub (perturbWeight v β ε) r ≤ moyPrasadSubmodule gSub v r := by
  refine ⟨?_, ?_⟩
  · rw [moyPrasadStrictSubmodule_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, f, x, hx, hf, rfl⟩
    by_cases hα : α ∈ S
    · have hprod := (hgap α hα).trans_le (min_le_left _ _)
      have hneg : -(ε * |β α|) ≤ ε * β α := by
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le (β α)) hε_pos.le]
      have hle : ⌈r - perturbWeight v β ε α⌉ ≤ ⌊r - v α⌋ + 1 := by
        rw [Int.ceil_le, perturbWeight_apply]; push_cast; linarith
      exact tmul_mem_moyPrasadSubmodule hx ((WithTop.coe_le_coe.mpr hle).trans hf)
    · rw [hS α hα, Submodule.mem_bot] at hx; simp [hx]
  · rw [moyPrasadSubmodule_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, f, x, hx, hf, rfl⟩
    by_cases hα : α ∈ S
    · exact tmul_mem_moyPrasadSubmodule hx
        ((WithTop.coe_le_coe.mpr (ceil_le_ceil_perturbWeight hε_pos (hgap α hα))).trans hf)
    · rw [hS α hα, Submodule.mem_bot] at hx; simp [hx]

/-- **Hilbert--Mumford small-perturbation sandwich.** Under finite active weight support `S`, for
any `v β : W →+ ℝ` and `r : ℝ`, there exists `ε₀ > 0` such that
`moyPrasadStrictSubmodule gSub v r ≤ moyPrasadSubmodule gSub (perturbWeight v β ε) r` and
`moyPrasadSubmodule gSub (perturbWeight v β ε) r ≤ moyPrasadSubmodule gSub v r` whenever
`0 < ε < ε₀`. -/
theorem exists_moyPrasadSubmodule_perturbWeight_sandwich (v β : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      moyPrasadStrictSubmodule gSub v r ≤ moyPrasadSubmodule gSub (perturbWeight v β ε) r ∧
        moyPrasadSubmodule gSub (perturbWeight v β ε) r ≤ moyPrasadSubmodule gSub v r := by
  obtain ⟨ε₀, hε₀, hrad⟩ := exists_cocharacter_radius v β r S
  exact ⟨ε₀, hε₀, fun ε hpos hlt ↦
    moyPrasadSubmodule_sandwich_of_gap v β hS r hpos (hrad ε hpos hlt)⟩

/-- **Contracted dual annihilator theorem.** Under finite active weight support `S`, there exists
`ε₀ > 0` witnessing the small-perturbation sandwich and vanishing of any linear functional
`q : moyPrasadSubmodule gSub v r →ₗ[R] R` on `moyPrasadSubmodule gSub (perturbWeight v β ε) r`
(`0 < ε < ε₀`) whenever `q` vanishes on `moyPrasadStrictSubmodule gSub v r` and on all exact-depth
monomial modes with `0 ≤ β α`. -/
theorem apply_eq_zero_of_mem_moyPrasadSubmodule_perturbWeight (v β : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ hsand : moyPrasadStrictSubmodule gSub v r ≤
          moyPrasadSubmodule gSub (perturbWeight v β ε) r ∧
          moyPrasadSubmodule gSub (perturbWeight v β ε) r ≤ moyPrasadSubmodule gSub v r,
        ∀ (q : moyPrasadSubmodule gSub v r →ₗ[R] R),
          (∀ u (hu : u ∈ moyPrasadStrictSubmodule gSub v r),
            q ⟨u, moyPrasadStrictSubmodule_le_moyPrasadSubmodule gSub v r hu⟩ = 0) →
          (∀ (α : W) (n : ℤ) (c : R) (x : L) (hx : x ∈ gSub α) (hexact : v α + (n : ℝ) = r),
            0 ≤ β α → q ⟨HahnSeries.single n c ⊗ₜ[R] x,
              single_tmul_mem_moyPrasadSubmodule hx hexact.symm.le c⟩ = 0) →
          ∀ u (hu : u ∈ moyPrasadSubmodule gSub (perturbWeight v β ε) r),
            q ⟨u, hsand.2 hu⟩ = 0 := by
  obtain ⟨ε₀, hε₀, hrad⟩ := exists_cocharacter_radius v β r S
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦
    ⟨moyPrasadSubmodule_sandwich_of_gap v β hS r hε_pos (hrad ε hε_pos hε_lt),
      fun q hq_strict hq_mode u hu ↦ ?_⟩⟩
  let hsand := moyPrasadSubmodule_sandwich_of_gap v β hS r hε_pos (hrad ε hε_pos hε_lt)
  have hker : moyPrasadSubmodule gSub (perturbWeight v β ε) r ≤
      (LinearMap.ker q).map (moyPrasadSubmodule gSub v r).subtype := by
    rw [moyPrasadSubmodule_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, f, x, hx, hf, rfl⟩
    refine ⟨⟨f ⊗ₜ[R] x, hsand.2 (tmul_mem_moyPrasadSubmodule hx hf)⟩, ?_, rfl⟩
    change q ⟨f ⊗ₜ[R] x, _⟩ = 0
    by_cases hα : α ∈ S
    · let n₀ : ℤ := ⌈r - v α⌉
      have hle_n₀ := ceil_le_ceil_perturbWeight hε_pos (hrad ε hε_pos hε_lt α hα)
      by_cases hexact : v α + (n₀ : ℝ) = r
      · have hfl_eq : ⌊r - v α⌋ = n₀ := by
          rw [show r - v α = (n₀ : ℝ) by linarith, Int.floor_intCast]
        by_cases hβ : 0 ≤ β α
        · have hf_n₀ : (n₀ : WithTop ℤ) ≤ f.orderTop := (WithTop.coe_le_coe.mpr hle_n₀).trans hf
          let g : R⸨X⸩ := f - HahnSeries.single n₀ (f.coeff n₀)
          have hg_strict : g ⊗ₜ[R] x ∈ moyPrasadStrictSubmodule gSub v r :=
            tmul_mem_moyPrasadStrictSubmodule hx (hfl_eq ▸ le_orderTop_sub_single_coeff hf_n₀)
          have hsplit : (⟨f ⊗ₜ[R] x, hsand.2 (tmul_mem_moyPrasadSubmodule hx hf)⟩ :
              moyPrasadSubmodule gSub v r) =
              ⟨HahnSeries.single n₀ (f.coeff n₀) ⊗ₜ[R] x,
                single_tmul_mem_moyPrasadSubmodule hx hexact.symm.le (f.coeff n₀)⟩ +
              ⟨g ⊗ₜ[R] x, moyPrasadStrictSubmodule_le_moyPrasadSubmodule gSub v r hg_strict⟩ := by
            ext; simp [g, TensorProduct.sub_tmul]
          rw [hsplit, map_add, hq_mode α n₀ (f.coeff n₀) x hx hexact hβ,
            hq_strict (g ⊗ₜ[R] x) hg_strict, add_zero]
        · refine hq_strict (f ⊗ₜ[R] x) (tmul_mem_moyPrasadStrictSubmodule hx ?_)
          have hc : r - (v α + ε * β α) ≤ (⌈r - perturbWeight v β ε α⌉ : ℝ) := by
            simpa only [perturbWeight_apply] using Int.le_ceil (r - perturbWeight v β ε α)
          have hlt_int : n₀ < ⌈r - perturbWeight v β ε α⌉ := Int.cast_lt.mp
            (by linarith [mul_neg_of_pos_of_neg hε_pos (not_le.mp hβ)] : (n₀ : ℝ) < _)
          exact (WithTop.coe_le_coe.mpr (by omega : ⌊r - v α⌋ + 1 ≤ _)).trans hf
      · refine hq_strict (f ⊗ₜ[R] x) (tmul_mem_moyPrasadStrictSubmodule hx ?_)
        have hlt_n₀ := lt_of_le_of_ne (ceil_sub_le_iff.mp le_rfl) (Ne.symm hexact)
        exact (WithTop.coe_le_coe.mpr ((floor_sub_add_one_le_iff.mpr hlt_n₀).trans hle_n₀)).trans hf
    · rw [hS α hα, Submodule.mem_bot] at hx; subst hx
      have hz : (⟨f ⊗ₜ[R] (0 : L), hsand.2 (tmul_mem_moyPrasadSubmodule (zero_mem _) hf)⟩ :
          moyPrasadSubmodule gSub v r) = 0 := by ext; simp
      rw [hz, map_zero]
  obtain ⟨⟨u', _⟩, hmem, heq⟩ := hker hu; simp only [Submodule.coe_subtype] at heq; subst heq
  exact hmem

/-- **Converse of the contracted dual annihilator theorem.** -/
theorem vanish_moyPrasadStrictSubmodule_and_single_tmul_of_sandwich {v w : W →+ ℝ} {r : ℝ}
    (hstrict : moyPrasadStrictSubmodule gSub v r ≤ moyPrasadSubmodule gSub w r)
    (hw_le : moyPrasadSubmodule gSub w r ≤ moyPrasadSubmodule gSub v r)
    {q : moyPrasadSubmodule gSub v r →ₗ[R] R}
    (hq : ∀ u (hu : u ∈ moyPrasadSubmodule gSub w r), q ⟨u, hw_le hu⟩ = 0) :
    (∀ u (hu : u ∈ moyPrasadStrictSubmodule gSub v r),
      q ⟨u, moyPrasadStrictSubmodule_le_moyPrasadSubmodule gSub v r hu⟩ = 0) ∧
    (∀ (α : W) (n : ℤ) (c : R) (x : L) (hx : x ∈ gSub α) (hexact : v α + (n : ℝ) = r),
      0 ≤ (w - v) α → q ⟨HahnSeries.single n c ⊗ₜ[R] x,
        single_tmul_mem_moyPrasadSubmodule hx hexact.symm.le c⟩ = 0) := by
  refine ⟨fun u hu ↦ hq u (hstrict hu), fun α n c x hx hexact hnonneg ↦ ?_⟩
  simp only [AddMonoidHom.sub_apply] at hnonneg
  exact hq _ (single_tmul_mem_moyPrasadSubmodule hx (by linarith) c)

/-- **Exact equivalence for contracted Moy--Prasad dual annihilators.** -/
theorem exists_sandwich_moyPrasadSubmodule_ker_iff (v : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) (q : moyPrasadSubmodule gSub v r →ₗ[R] R) :
    (∃ (w : W →+ ℝ), moyPrasadStrictSubmodule gSub v r ≤ moyPrasadSubmodule gSub w r ∧
        ∃ hw_le : moyPrasadSubmodule gSub w r ≤ moyPrasadSubmodule gSub v r,
          ∀ u (hu : u ∈ moyPrasadSubmodule gSub w r), q ⟨u, hw_le hu⟩ = 0) ↔
      (∀ u (hu : u ∈ moyPrasadStrictSubmodule gSub v r),
        q ⟨u, moyPrasadStrictSubmodule_le_moyPrasadSubmodule gSub v r hu⟩ = 0) ∧
      ∃ β : W →+ ℝ, ∀ (α : W) (n : ℤ) (c : R) (x : L) (hx : x ∈ gSub α)
        (hexact : v α + (n : ℝ) = r), 0 ≤ β α →
        q ⟨HahnSeries.single n c ⊗ₜ[R] x,
          single_tmul_mem_moyPrasadSubmodule hx hexact.symm.le c⟩ = 0 := by
  constructor
  · rintro ⟨w, hstrict, hw_le, hq⟩
    have hconv := vanish_moyPrasadStrictSubmodule_and_single_tmul_of_sandwich hstrict hw_le hq
    exact ⟨hconv.1, w - v, hconv.2⟩
  · rintro ⟨hq_strict, β, hq_mode⟩
    obtain ⟨ε₀, hε₀, hmain⟩ := apply_eq_zero_of_mem_moyPrasadSubmodule_perturbWeight v β hS r
    obtain ⟨hsand, hvanish⟩ := hmain (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
    exact ⟨perturbWeight v β (ε₀ / 2), hsand.1, hsand.2, hvanish q hq_strict hq_mode⟩
end CocharacterAnnihilator

/-! ### 2. Periodic $\mathbb{Z}/q\mathbb{Z}$ Vinberg grading and graded Moy--Prasad equivalences -/

section VinbergGrading

section Submodule

variable {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommMonoid W]
variable (gSub : W → Submodule R L)

/-- The `i`-th piece (`i : ZMod q`) of the periodic $\mathbb{Z}/q\mathbb{Z}$ Vinberg grading
associated to `v : W →+ ℝ`, `p : ℤ`, and `q : ℕ`. -/
def vinbergPiece (v : W →+ ℝ) (p : ℤ) (q : ℕ) (i : ZMod q) : Submodule R L :=
  ⨆ (α : W) (_ : ∃ k : ℤ, (k : ZMod q) = i ∧
    ∃ n : ℤ, v α + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)), gSub α

/-- Explicit `iSup` formula for `vinbergPiece`. -/
theorem vinbergPiece_def (v : W →+ ℝ) (p : ℤ) (q : ℕ) (i : ZMod q) :
    vinbergPiece gSub v p q i =
      ⨆ (α : W) (_ : ∃ k : ℤ, (k : ZMod q) = i ∧
        ∃ n : ℤ, v α + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)), gSub α := rfl

/-- The integral-grade `R`-submodule $\mathfrak{g}_{v, \mathbb{Z}} \le L$ spanned by weight spaces
`gSub α` with `v α + n = 0` for some `n : ℤ`. -/
def integralGradeSubmodule (v : W →+ ℝ) : Submodule R L :=
  ⨆ (α : W) (_ : ∃ n : ℤ, v α + (n : ℝ) = 0), gSub α

/-- Explicit `iSup` formula for `integralGradeSubmodule`. -/
theorem integralGradeSubmodule_def (v : W →+ ℝ) :
    integralGradeSubmodule gSub v = ⨆ (α : W) (_ : ∃ n : ℤ, v α + (n : ℝ) = 0), gSub α := rfl

variable {gSub}

/-- A weight space `gSub α` is contained in `vinbergPiece gSub v p q i` whenever
`v α + n = (k * p) / q` for some `k, n : ℤ` with `(k : ZMod q) = i`. -/
theorem le_vinbergPiece_of_exists {v : W →+ ℝ} {p : ℤ} {q : ℕ} {i : ZMod q} {α : W}
    (h : ∃ k : ℤ, (k : ZMod q) = i ∧ ∃ n : ℤ, v α + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)) :
    gSub α ≤ vinbergPiece gSub v p q i :=
  le_iSup₂ (f := fun (β : W) (_ : ∃ k : ℤ, (k : ZMod q) = i ∧
    ∃ n : ℤ, v β + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)) ↦ gSub β) α h

/-- For `0 < q`, a weight `α` contributes to `vinbergPiece gSub v p q 1` if and only if
`v α + ⌈p / q - v α⌉ = p / q`. -/
theorem vinberg_grade_one_cond_iff (v : W →+ ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) (α : W) :
    (∃ k : ℤ, (k : ZMod q) = 1 ∧ ∃ n : ℤ, v α + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)) ↔
      v α + (⌈(p : ℝ) / (q : ℝ) - v α⌉ : ℝ) = (p : ℝ) / (q : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨k, hk, n, hn⟩
    obtain ⟨t, ht⟩ : (q : ℤ) ∣ k - 1 := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hk]
    let m : ℤ := n - t * p
    have hm : v α + (m : ℝ) = (p : ℝ) / (q : ℝ) := by
      have hdiv : ((k * p : ℤ) : ℝ) / (q : ℝ) = (p : ℝ) / (q : ℝ) + (t : ℝ) * (p : ℝ) := by
        rw [show k = 1 + (q : ℤ) * t by omega]; push_cast; field_simp [hq_ne]
      change v α + ((n - t * p : ℤ) : ℝ) = (p : ℝ) / (q : ℝ); push_cast; linarith
    have hceil : ⌈(p : ℝ) / (q : ℝ) - v α⌉ = m := by
      rw [show (p : ℝ) / (q : ℝ) - v α = (m : ℝ) by linarith, Int.ceil_intCast]
    rwa [hceil]
  · exact fun hexact ↦ ⟨1, Int.cast_one, ⌈(p : ℝ) / (q : ℝ) - v α⌉, by simpa using hexact⟩

private lemma vinberg_grade_zero_cond_iff (v : W →+ ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) (α : W) :
    (∃ k : ℤ, (k : ZMod q) = 0 ∧ ∃ n : ℤ, v α + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)) ↔
      ∃ n : ℤ, v α + (n : ℝ) = 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨k, hk, n, hn⟩
    obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k q).mp hk
    have hdiv : ((((q : ℤ) * t) * p : ℤ) : ℝ) / (q : ℝ) = (t : ℝ) * (p : ℝ) := by
      push_cast; field_simp [hq_ne]
    exact ⟨n - t * p, by push_cast; linarith⟩
  · exact fun ⟨n, hn⟩ ↦ ⟨0, Int.cast_zero, n, by simpa using hn⟩

/-- For `0 < q`, `vinbergPiece gSub v p q 0` coincides with `integralGradeSubmodule gSub v`. -/
theorem vinbergPiece_zero_eq_integralGradeSubmodule (gSub : W → Submodule R L) (v : W →+ ℝ)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    vinbergPiece gSub v p q 0 = integralGradeSubmodule gSub v :=
  iSup_congr fun α ↦ by rw [vinberg_grade_zero_cond_iff v p hq α]

/-- When `DirectSum.IsInternal gSub`, `0 < q`, and `IsCoprime p (q : ℤ)`, the Vinberg graded
pieces `vinbergPiece gSub v p q` are `R`-linearly independent across `i : ZMod q`. -/
theorem iSupIndep_vinbergPiece [DecidableEq W] (hg : DirectSum.IsInternal gSub)
    (v : W →+ ℝ) {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime p (q : ℤ)) :
    iSupIndep (vinbergPiece gSub v p q) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  intro i; rw [Submodule.disjoint_def]; intro x hxi hxj
  have hproj_zero : ∀ α : W,
      TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α x = 0 := by
    intro α
    by_cases hα : ∃ k : ℤ, (k : ZMod q) = i ∧
        ∃ n : ℤ, v α + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)
    · let Pother : W → Prop := fun β ↦ ∃ j : ZMod q, j ≠ i ∧ ∃ k : ℤ, (k : ZMod q) = j ∧
        ∃ n : ℤ, v β + (n : ℝ) = ((k * p : ℤ) : ℝ) / (q : ℝ)
      have hle_other : (⨆ (j : ZMod q) (_ : j ≠ i), vinbergPiece gSub v p q j) ≤
          ⨆ (β : W) (_ : Pother β), gSub β :=
        iSup₂_le fun j hj ↦ iSup₂_le fun β hβ ↦
          le_iSup₂ (f := fun (γ : W) (_ : Pother γ) ↦ gSub γ) β ⟨j, hj, hβ⟩
      refine internalProjection_eq_zero_of_mem_biSup hg (hle_other hxj) ?_
      rintro ⟨j, hji, k₂, rfl, n₂, hn₂⟩; obtain ⟨k₁, rfl, n₁, hn₁⟩ := hα; apply hji
      have hsub : ((n₂ : ℝ) - (n₁ : ℝ)) * (q : ℝ) = ((k₂ * p : ℤ) : ℝ) - ((k₁ * p : ℤ) : ℝ) := by
        have hdiff : (n₂ : ℝ) - (n₁ : ℝ) =
            ((k₂ * p : ℤ) : ℝ) / (q : ℝ) - ((k₁ * p : ℤ) : ℝ) / (q : ℝ) := by linarith
        field_simp [hq_ne] at hdiff; linarith
      have heq_real : (((q : ℤ) * (n₂ - n₁) : ℤ) : ℝ) = ((p * (k₂ - k₁) : ℤ) : ℝ) := by
        push_cast at hsub ⊢; linarith
      have hdvd_mul : (q : ℤ) ∣ p * (k₂ - k₁) := ⟨n₂ - n₁, (Int.cast_injective heq_real).symm⟩
      exact ((ZMod.intCast_eq_intCast_iff_dvd_sub k₁ k₂ q).mpr
        (hcop.symm.dvd_of_dvd_mul_left hdvd_mul)).symm
    · exact internalProjection_eq_zero_of_mem_biSup hg hxi hα
  apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap gSub) hg).symm.injective; ext α
  rw [map_zero, DirectSum.zero_apply,
    DirectSum.IsInternal.coe_ofBijective_coeLinearMap_symm_apply_eq_internalProjection hg α x,
    hproj_zero α, ZeroMemClass.coe_zero]

section VinbergQuotientEquiv

variable [DecidableEq W]

/-- Homogeneous component map sending `x ∈ gSub α` and `f : R⸨X⸩` to the resonant coefficient
`f.coeff ⌈p / q - v α⌉ • x` in `vinbergPiece gSub v p q 1` when `v α + ⌈p / q - v α⌉ = p / q`. -/
def vinbergComponentMap (v : W →+ ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) (α : W) :
    gSub α →ₗ[R] R⸨X⸩ →ₗ[R] vinbergPiece gSub v p q 1 :=
  let _ := Classical.propDecidable (v α + (⌈(p : ℝ) / (q : ℝ) - v α⌉ : ℝ) = (p : ℝ) / (q : ℝ))
  if h : v α + (⌈(p : ℝ) / (q : ℝ) - v α⌉ : ℝ) = (p : ℝ) / (q : ℝ) then
    have hle : gSub α ≤ vinbergPiece gSub v p q 1 :=
      le_vinbergPiece_of_exists ((vinberg_grade_one_cond_iff v p hq α).mpr h)
    { toFun := fun x ↦ LinearMap.smulRight (HahnSeries.coeff.linearMap ⌈(p : ℝ) / (q : ℝ) - v α⌉)
        (Submodule.inclusion hle x)
      map_add' := fun x y ↦ LinearMap.ext fun f ↦ Subtype.ext (smul_add (f.coeff _) x.1 y.1)
      map_smul' := fun c x ↦ LinearMap.ext fun f ↦ Subtype.ext (smul_comm (f.coeff _) c x.1) }
  else 0

/-- Canonical `R`-linear projection from `currentAlgebra R L` to `vinbergPiece gSub v p q 1`. -/
def currentToVinbergOne (hg : DirectSum.IsInternal gSub) (v : W →+ ℝ)
    (p : ℤ) {q : ℕ} (hq : 0 < q) : currentAlgebra R L →ₗ[R] vinbergPiece gSub v p q 1 :=
  TensorProduct.lift
    ((DirectSum.toModule R W (R⸨X⸩ →ₗ[R] vinbergPiece gSub v p q 1) (vinbergComponentMap v p hq) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap gSub) hg).symm.toLinearMap).flip)

private lemma currentToVinbergOne_tmul_of_mem (hg : DirectSum.IsInternal gSub) (v : W →+ ℝ)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (f : R⸨X⸩) {α : W} {x : L} (hx : x ∈ gSub α) :
    (by
      classical
      exact (currentToVinbergOne hg v p hq (f ⊗ₜ[R] x) : L) =
        if v α + (⌈(p : ℝ) / (q : ℝ) - v α⌉ : ℝ) = (p : ℝ) / (q : ℝ) then
          f.coeff ⌈(p : ℝ) / (q : ℝ) - v α⌉ • x else 0) := by
  classical
  simp only [currentToVinbergOne, TensorProduct.lift.tmul, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decompose_of_mem_weight hg hx,
    DirectSum.toModule_lof, vinbergComponentMap]
  split_ifs <;> rfl

/-- `moyPrasadStrictSubmodule gSub v (p / q)` lies in the kernel of `currentToVinbergOne`. -/
theorem moyPrasadStrictSubmodule_le_ker_currentToVinbergOne (hg : DirectSum.IsInternal gSub)
    (v : W →+ ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (moyPrasadStrictSubmodule gSub v ((p : ℝ) / (q : ℝ))).comap
      (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ))).subtype ≤
      LinearMap.ker ((currentToVinbergOne hg v p hq).comp
        (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ))).subtype) := by
  classical
  intro u hu; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
  have hmem : (u : currentAlgebra R L) ∈ moyPrasadStrictSubmodule gSub v ((p : ℝ) / (q : ℝ)) := hu
  rw [moyPrasadStrictSubmodule_def] at hmem
  refine LinearMap.mem_ker.mp ((Submodule.span_le.mpr ?_) hmem)
  rintro _ ⟨α, f, x, hx, hf, rfl⟩
  change currentToVinbergOne hg v p hq (f ⊗ₜ[R] x) = 0; apply Subtype.ext
  rw [currentToVinbergOne_tmul_of_mem hg v p hq f hx, ZeroMemClass.coe_zero]
  split_ifs with h
  · let N : ℤ := ⌈(p : ℝ) / (q : ℝ) - v α⌉
    have hfl : ⌊(p : ℝ) / (q : ℝ) - v α⌋ = N := by
      rw [show (p : ℝ) / (q : ℝ) - v α = (N : ℝ) by linarith, Int.floor_intCast]
    have hlt : (N : WithTop ℤ) < ((⌊(p : ℝ) / (q : ℝ) - v α⌋ + 1 : ℤ) : WithTop ℤ) :=
      WithTop.coe_lt_coe.mpr (by omega)
    rw [HahnSeries.le_orderTop_iff_forall.mp hf N hlt, zero_smul]
  · rfl

/-- Homogeneous component map embedding `x ∈ gSub α` as the resonant mode
`t^{⌈p / q - v α⌉} ⊗ₜ x` inside `moyPrasadSubmodule gSub v (p / q)`. -/
def vinbergEmbedComponent (v : W →+ ℝ) (p : ℤ) (q : ℕ) (α : W) :
    gSub α →ₗ[R] moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ)) :=
  let _ := Classical.propDecidable (v α + (⌈(p : ℝ) / (q : ℝ) - v α⌉ : ℝ) = (p : ℝ) / (q : ℝ))
  if h : v α + (⌈(p : ℝ) / (q : ℝ) - v α⌉ : ℝ) = (p : ℝ) / (q : ℝ) then
    { toFun := fun x ↦ ⟨HahnSeries.single ⌈(p : ℝ) / (q : ℝ) - v α⌉ (1 : R) ⊗ₜ[R] (x : L),
        single_tmul_mem_moyPrasadSubmodule x.2 (by linarith) 1⟩
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.tmul_add]
      map_smul' := fun _ _ ↦ by ext; simp }
  else 0

/-- Canonical `R`-linear map from `vinbergPiece gSub v p q 1` to the Moy--Prasad quotient at
depth `p / q`. -/
def vinbergOneToQuotient (hg : DirectSum.IsInternal gSub) (v : W →+ ℝ) (p : ℤ) (q : ℕ) :
    vinbergPiece gSub v p q 1 →ₗ[R]
      moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ)) ⧸
        (moyPrasadStrictSubmodule gSub v ((p : ℝ) / (q : ℝ))).comap
          (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ))).subtype :=
  ((moyPrasadStrictSubmodule gSub v ((p : ℝ) / (q : ℝ))).comap
    (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ))).subtype).mkQ ∘ₗ
    DirectSum.toModule R W _ (vinbergEmbedComponent v p q) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap gSub) hg).symm.toLinearMap ∘ₗ
    (vinbergPiece gSub v p q 1).subtype

private lemma vinbergOneToQuotient_of_mem (hg : DirectSum.IsInternal gSub) (v : W →+ ℝ)
    (p : ℤ) (q : ℕ) {α : W} {n : ℤ} {x : L} (hx : x ∈ gSub α)
    (hn : v α + (n : ℝ) = (p : ℝ) / (q : ℝ)) :
    vinbergOneToQuotient hg v p q
      ⟨x, le_vinbergPiece_of_exists ⟨1, Int.cast_one, n, by simpa using hn⟩ hx⟩ =
      Submodule.Quotient.mk ⟨HahnSeries.single n (1 : R) ⊗ₜ[R] x,
        single_tmul_mem_moyPrasadSubmodule hx hn.symm.le 1⟩ := by
  have hceil : ⌈(p : ℝ) / (q : ℝ) - v α⌉ = n := by
    rw [show (p : ℝ) / (q : ℝ) - v α = (n : ℝ) by linarith, Int.ceil_intCast]
  simp only [vinbergOneToQuotient, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap, decompose_of_mem_weight hg hx, DirectSum.toModule_lof,
    Submodule.mkQ_apply, vinbergEmbedComponent]
  split_ifs with h
  · congr 1; ext; simp [hceil]
  · exact False.elim (h (by rwa [hceil]))

/-- **Canonical `R`-linear equivalence between the Moy--Prasad quotient at `r = p / q` (`0 < q`)
and the degree-`1` Vinberg piece `vinbergPiece gSub v p q 1`.** -/
def moyPrasadQuotientVinbergEquiv (hg : DirectSum.IsInternal gSub) (v : W →+ ℝ) (p : ℤ) {q : ℕ}
    (hq : 0 < q) :
    (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ)) ⧸
      (moyPrasadStrictSubmodule gSub v ((p : ℝ) / (q : ℝ))).comap
        (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ))).subtype) ≃ₗ[R]
      vinbergPiece gSub v p q 1 :=
  let fwd := Submodule.liftQ _
    ((currentToVinbergOne hg v p hq).comp
      (moyPrasadSubmodule gSub v ((p : ℝ) / (q : ℝ))).subtype)
    (moyPrasadStrictSubmodule_le_ker_currentToVinbergOne hg v p hq)
  let bwd := vinbergOneToQuotient hg v p q
  LinearEquiv.ofLinearMap fwd bwd
    (by
      classical
      apply LinearMap.ext; rintro ⟨y, hy⟩
      change (fwd ∘ₗ bwd) ⟨y, hy⟩ = ⟨y, hy⟩
      induction hy using Submodule.iSup_induction' with
      | mem α x hx =>
        induction hx using Submodule.iSup_induction' with
        | mem hcond z hz =>
          have hexact := (vinberg_grade_one_cond_iff v p hq α).mp hcond
          have hbwd := vinbergOneToQuotient_of_mem hg v p q hz hexact
          have hsub : (⟨z, le_vinbergPiece_of_exists hcond hz⟩ : vinbergPiece gSub v p q 1) =
              ⟨z, le_vinbergPiece_of_exists ⟨1, Int.cast_one, _, by simpa using hexact⟩ hz⟩ := rfl
          change fwd (bwd ⟨z, le_vinbergPiece_of_exists hcond hz⟩) = _
          rw [hsub, hbwd]; apply Subtype.ext
          change (currentToVinbergOne hg v p hq
            (HahnSeries.single ⌈(p : ℝ) / (q : ℝ) - v α⌉ (1 : R) ⊗ₜ[R] z) : L) = z
          rw [currentToVinbergOne_tmul_of_mem hg v p hq _ hz, ite_eq_left hexact,
            HahnSeries.coeff_single_same, one_smul]
        | zero => exact map_zero (fwd ∘ₗ bwd)
        | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
          have hs : (⟨z₁ + z₂, Submodule.mem_iSup_of_mem α (add_mem hz₁ hz₂)⟩ :
              vinbergPiece gSub v p q 1) =
              ⟨z₁, Submodule.mem_iSup_of_mem α hz₁⟩ +
              ⟨z₂, Submodule.mem_iSup_of_mem α hz₂⟩ := rfl
          rw [hs, map_add, ih₁, ih₂]
      | zero => exact map_zero (fwd ∘ₗ bwd)
      | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
        have hs : (⟨x₁ + x₂, add_mem hx₁ hx₂⟩ : vinbergPiece gSub v p q 1) =
            ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ := rfl
        rw [hs, map_add, ih₁, ih₂])
    (by
      classical
      apply LinearMap.ext; intro qx
      induction qx using Submodule.Quotient.induction_on with | _ u_sub =>
      rcases u_sub with ⟨u, hu⟩
      change bwd (currentToVinbergOne hg v p hq u) = Submodule.Quotient.mk ⟨u, hu⟩
      have hu_span := hu; rw [moyPrasadSubmodule_def] at hu_span
      induction hu_span using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨α, f, x, hx, hf, rfl⟩ := hw
        let r : ℝ := (p : ℝ) / (q : ℝ); let N : ℤ := ⌈r - v α⌉
        by_cases hexact : v α + (N : ℝ) = r
        · have heval : currentToVinbergOne hg v p hq (f ⊗ₜ[R] x) =
              ⟨f.coeff N • x, le_vinbergPiece_of_exists
                ⟨1, Int.cast_one, N, by simpa using hexact⟩ ((gSub α).smul_mem _ hx)⟩ := by
            apply Subtype.ext
            rw [currentToVinbergOne_tmul_of_mem hg v p hq f hx, ite_eq_left hexact]
          rw [heval, vinbergOneToQuotient_of_mem hg v p q ((gSub α).smul_mem _ hx) hexact]
          apply (Submodule.Quotient.eq _).mpr; rw [Submodule.mem_comap]
          change (HahnSeries.single N (1 : R) ⊗ₜ[R] (f.coeff N • x) - f ⊗ₜ[R] x) ∈
            moyPrasadStrictSubmodule gSub v r
          have hsingle : HahnSeries.single N (1 : R) ⊗ₜ[R] (f.coeff N • x) =
              HahnSeries.single N (f.coeff N) ⊗ₜ[R] x := by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            congr 1; ext m; by_cases hm : m = N <;> simp [hm]
          rw [hsingle, ← neg_sub, ← TensorProduct.sub_tmul]
          refine neg_mem (tmul_mem_moyPrasadStrictSubmodule hx ?_)
          have hfl : ⌊r - v α⌋ = N := by
            rw [show r - v α = (N : ℝ) by linarith, Int.floor_intCast]
          rw [hfl]; exact le_orderTop_sub_single_coeff hf
        · have heval : currentToVinbergOne hg v p hq (f ⊗ₜ[R] x) = 0 := by
            apply Subtype.ext
            rw [currentToVinbergOne_tmul_of_mem hg v p hq f hx, ite_eq_right hexact,
              ZeroMemClass.coe_zero]
          rw [heval, map_zero]; symm; rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          have hlt := lt_of_le_of_ne (ceil_sub_le_iff.mp le_rfl) (Ne.symm hexact)
          exact tmul_mem_moyPrasadStrictSubmodule hx
            ((WithTop.coe_le_coe.mpr (floor_sub_add_one_le_iff.mpr hlt)).trans hf)
      | zero => exact map_zero (bwd ∘ₗ currentToVinbergOne hg v p hq)
      | add w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
        rw [← moyPrasadSubmodule_def] at hw₁ hw₂; rw [map_add, map_add, ih₁ hw₁, ih₂ hw₂]; rfl
      | smul c w hw ih =>
        rw [← moyPrasadSubmodule_def] at hw; rw [map_smul, map_smul, ih hw]; rfl)

/-- Inverse evaluation of `moyPrasadQuotientVinbergEquiv` on a homogeneous vector `x ∈ gSub α` at
exact rational depth `v α + n = p / q`. -/
theorem moyPrasadQuotientVinbergEquiv_symm_apply_of_mem (hg : DirectSum.IsInternal gSub)
    (v : W →+ ℝ) (p : ℤ) {q : ℕ} (hq : 0 < q) {α : W} {n : ℤ} {x : L} (hx : x ∈ gSub α)
    (hn : v α + (n : ℝ) = (p : ℝ) / (q : ℝ)) :
    (moyPrasadQuotientVinbergEquiv hg v p hq).symm
      ⟨x, le_vinbergPiece_of_exists ⟨1, Int.cast_one, n, by simpa using hn⟩ hx⟩ =
      Submodule.Quotient.mk
        ⟨HahnSeries.single n (1 : R) ⊗ₜ[R] x,
          single_tmul_mem_moyPrasadSubmodule hx hn.symm.le 1⟩ :=
  vinbergOneToQuotient_of_mem hg v p q hx hn

end VinbergQuotientEquiv

end Submodule

section Lie

variable {R L W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommMonoid W]
variable {gSub : W → Submodule R L}

/-- Bilinear Lie-bracket closure across `biSup`s of weight spaces `gSub α`. -/
theorem lie_mem_biSup_weight {P₁ P₂ P₃ : W → Prop}
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (hP : ∀ α β, P₁ α → P₂ β → P₃ (α + β)) {x y : L}
    (hx : x ∈ ⨆ (α : W) (_ : P₁ α), gSub α) (hy : y ∈ ⨆ (β : W) (_ : P₂ β), gSub β) :
    ⁅x, y⁆ ∈ ⨆ (γ : W) (_ : P₃ γ), gSub γ :=
  biSup_weight_induction (gSub := gSub) (Q := fun a ↦ ⁅a, y⁆ ∈ ⨆ (γ : W) (_ : P₃ γ), gSub γ)
    (by rw [zero_lie]; exact zero_mem _) (fun _ _ h₁ h₂ ↦ by rw [add_lie]; exact add_mem h₁ h₂)
    (fun α hα x₀ hx₀ ↦ biSup_weight_induction (gSub := gSub)
      (Q := fun b ↦ ⁅x₀, b⁆ ∈ ⨆ (γ : W) (_ : P₃ γ), gSub γ) (by rw [lie_zero]; exact zero_mem _)
      (fun _ _ h₁ h₂ ↦ by rw [lie_add]; exact add_mem h₁ h₂)
      (fun β hβ y₀ hy₀ ↦ Submodule.mem_iSup_of_mem (α + β)
        (Submodule.mem_iSup_of_mem (hP α β hα hβ) (hlie α β x₀ hx₀ y₀ hy₀))) hy) hx

/-- Compatibility of `vinbergPiece` with the Lie bracket on `L`:
`⁅vinbergPiece gSub v p q i, vinbergPiece gSub v p q j⁆ ⊆ vinbergPiece gSub v p q (i + j)`. -/
theorem lie_mem_vinbergPiece (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {p : ℤ} {q : ℕ} {i j : ZMod q} {x y : L}
    (hx : x ∈ vinbergPiece gSub v p q i) (hy : y ∈ vinbergPiece gSub v p q j) :
    ⁅x, y⁆ ∈ vinbergPiece gSub v p q (i + j) := by
  refine lie_mem_biSup_weight hlie (fun α β ⟨k₁, hk₁, n₁, hn₁⟩ ⟨k₂, hk₂, n₂, hn₂⟩ ↦
    ⟨k₁ + k₂, by rw [Int.cast_add, hk₁, hk₂], n₁ + n₂, ?_⟩) hx hy
  rw [map_add, Int.cast_add, show (((k₁ + k₂) * p : ℤ) : ℝ) / (q : ℝ) =
    ((k₁ * p : ℤ) : ℝ) / (q : ℝ) + ((k₂ * p : ℤ) : ℝ) / (q : ℝ) by push_cast; ring]; linarith

/-- The integral-grade Lie subalgebra $\mathfrak{g}_{v, \mathbb{Z}} \le L$, whose underlying
submodule is `integralGradeSubmodule gSub v`. -/
def integralGradeLieSubalgebra (gSub : W → Submodule R L)
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) : LieSubalgebra R L where
  toSubmodule := integralGradeSubmodule gSub v
  lie_mem' {x y} hx hy := lie_mem_biSup_weight hlie
    (fun _ _ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ↦ ⟨n₁ + n₂, by rw [map_add]; push_cast; linarith⟩) hx hy

@[simp, grind =]
theorem integralGradeLieSubalgebra_toSubmodule (gSub : W → Submodule R L)
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) (v : W →+ ℝ) :
    (integralGradeLieSubalgebra gSub hlie v).toSubmodule = integralGradeSubmodule gSub v := rfl

@[simp, grind =]
theorem mem_integralGradeLieSubalgebra (gSub : W → Submodule R L)
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) (v : W →+ ℝ) (x : L) :
    x ∈ integralGradeLieSubalgebra gSub hlie v ↔ x ∈ integralGradeSubmodule gSub v := Iff.rfl

/-- At `p = 0, q = 1`, `vinbergPiece gSub v 0 1 1` equals `integralGradeLieSubalgebra`. -/
theorem vinbergPiece_zero_one_eq_integralGradeLieSubalgebra
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) (v : W →+ ℝ) :
    vinbergPiece gSub v 0 1 1 = (integralGradeLieSubalgebra gSub hlie v).toSubmodule := by
  rw [Subsingleton.elim (1 : ZMod 1) 0]
  exact vinbergPiece_zero_eq_integralGradeSubmodule gSub v 0 Nat.one_pos

/-- Additive induction principle on elements of `integralGradeLieSubalgebra gSub hlie v`. -/
theorem integralGradeLieSubalgebra_induction
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) {v : W →+ ℝ}
    {Q : integralGradeLieSubalgebra gSub hlie v → Prop} (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hmem : ∀ (α : W) (n : ℤ) (hn : v α + (n : ℝ) = 0) {z : L} (hz : z ∈ gSub α),
      Q ⟨z, Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem ⟨n, hn⟩ hz)⟩)
    (a : integralGradeLieSubalgebra gSub hlie v) : Q a := by
  rcases a with ⟨z, hz⟩
  have hbundle : ∃ hzK : z ∈ integralGradeSubmodule gSub v, Q ⟨z, hzK⟩ :=
    biSup_weight_induction (gSub := gSub)
      (Q := fun w ↦ ∃ hw : w ∈ integralGradeSubmodule gSub v, Q ⟨w, hw⟩)
      ⟨zero_mem _, h0⟩
      (fun z₁ z₂ ⟨hz₁, ih₁⟩ ⟨hz₂, ih₂⟩ ↦ ⟨add_mem hz₁ hz₂, hadd ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ih₁ ih₂⟩)
      (fun α ⟨n, hn⟩ z₀ hz₀ ↦ ⟨Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem ⟨n, hn⟩ hz₀),
        hmem α n hn hz₀⟩) hz
  exact hbundle.2

/-- Bilinear preservation of Lie brackets for maps out of `integralGradeLieSubalgebra` sending
weight-grade generators to the corresponding monomial cosets in `MoyPrasadQuotient`. -/
theorem moyPrasadQuotientZeroLieEquiv_map_lie
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) (v : W →+ ℝ)
    (φ : integralGradeLieSubalgebra gSub hlie v →ₗ[R] MoyPrasadQuotient gSub hlie v 0 le_rfl)
    (hφ_mem : ∀ {α : W} {n : ℤ} {z : L} (hz : z ∈ gSub α) (hn : v α + (n : ℝ) = 0),
      φ ⟨z, Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem ⟨n, hn⟩ hz)⟩ =
        moyPrasadQuotientMk gSub hlie v 0 le_rfl
          ⟨HahnSeries.single n (1 : R) ⊗ₜ[R] z,
            (mem_moyPrasadLieSubalgebra gSub hlie v 0 le_rfl _).mpr
              (single_tmul_mem_moyPrasadSubmodule hz hn.symm.le 1)⟩)
    (u w : integralGradeLieSubalgebra gSub hlie v) :
    φ ⁅u, w⁆ = (LieSubmodule.Quotient.lieQuotientLieRing
      (moyPrasadStrictLieIdeal gSub hlie v 0 le_rfl 0)).bracket (φ u) (φ w) := by
  let mkQ := LieSubmodule.Quotient.mk (N := moyPrasadStrictLieIdeal gSub hlie v 0 le_rfl 0)
  let b := (LieSubmodule.Quotient.lieQuotientLieRing
    (moyPrasadStrictLieIdeal gSub hlie v 0 le_rfl 0)).bracket
  have hb0l : ∀ q, b 0 q = 0 := fun q ↦ Quotient.inductionOn' q fun _ ↦ congrArg mkQ (zero_lie _)
  have hb0r : ∀ q, b q 0 = 0 := fun q ↦ Quotient.inductionOn' q fun _ ↦ congrArg mkQ (lie_zero _)
  have hbal : ∀ q₁ q₂ q₃, b (q₁ + q₂) q₃ = b q₁ q₃ + b q₂ q₃ := fun q₁ q₂ q₃ ↦
    Quotient.inductionOn₃' q₁ q₂ q₃ fun _ _ _ ↦ congrArg mkQ (add_lie _ _ _)
  have hbar : ∀ q₁ q₂ q₃, b q₁ (q₂ + q₃) = b q₁ q₂ + b q₁ q₃ := fun q₁ q₂ q₃ ↦
    Quotient.inductionOn₃' q₁ q₂ q₃ fun _ _ _ ↦ congrArg mkQ (lie_add _ _ _)
  refine integralGradeLieSubalgebra_induction hlie (Q := fun x ↦ φ ⁅x, w⁆ = b (φ x) (φ w))
    (by rw [zero_lie, map_zero, hb0l])
    (fun a c iha ihc ↦ by rw [add_lie, map_add, map_add, hbal, iha, ihc])
    (fun α n₁ hn₁ x₀ hx₀ ↦ ?_) u
  let u₀ : integralGradeLieSubalgebra gSub hlie v :=
    ⟨x₀, Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem ⟨n₁, hn₁⟩ hx₀)⟩
  refine integralGradeLieSubalgebra_induction hlie (Q := fun y ↦ φ ⁅u₀, y⁆ = b (φ u₀) (φ y))
    (by rw [lie_zero, map_zero, hb0r])
    (fun a c iha ihc ↦ by rw [lie_add, map_add, map_add, hbar, iha, ihc])
    (fun β n₂ hn₂ y₀ hy₀ ↦ ?_) w
  have hn₁₂ : v (α + β) + ((n₁ + n₂ : ℤ) : ℝ) = 0 := by rw [map_add]; push_cast; linarith
  have hxy := hlie α β x₀ hx₀ y₀ hy₀
  let w₀ : integralGradeLieSubalgebra gSub hlie v :=
    ⟨y₀, Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem ⟨n₂, hn₂⟩ hy₀)⟩
  have hsub_eq : ⁅u₀, w₀⁆ = (⟨⁅x₀, y₀⁆, Submodule.mem_iSup_of_mem (α + β)
      (Submodule.mem_iSup_of_mem ⟨n₁ + n₂, hn₁₂⟩ hxy)⟩ :
        integralGradeLieSubalgebra gSub hlie v) := rfl
  change φ ⁅u₀, w₀⁆ = b (φ u₀) (φ w₀)
  rw [hsub_eq, hφ_mem hxy hn₁₂, hφ_mem hx₀ hn₁, hφ_mem hy₀ hn₂]
  have hmk : ∀ a c : moyPrasadLieSubalgebra gSub hlie v 0 le_rfl,
      moyPrasadQuotientMk gSub hlie v 0 le_rfl ⁅a, c⁆ =
        b (moyPrasadQuotientMk gSub hlie v 0 le_rfl a)
          (moyPrasadQuotientMk gSub hlie v 0 le_rfl c) := fun _ _ ↦ by
    rw [moyPrasadQuotientMk_def]; rfl
  rw [← hmk]; congr 1; ext
  simp [LieAlgebra.ExtendScalars.bracket_tmul, HahnSeries.single_mul_single]

section ZeroQuotientLieEquiv
variable [DecidableEq W]

/-- **Canonical `R`-Lie algebra isomorphism between the depth-zero Moy--Prasad quotient
$\mathfrak{k}_{v, 0} / \mathfrak{k}_{v, 0+}$ and `integralGradeLieSubalgebra gSub hlie v`.** -/
def moyPrasadQuotientZeroLieEquiv (hg : DirectSum.IsInternal gSub)
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) (v : W →+ ℝ) :
    MoyPrasadQuotient gSub hlie v 0 le_rfl ≃ₗ⁅R⁆ integralGradeLieSubalgebra gSub hlie v := by
  have hr0 : ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
  let eqSub : moyPrasadSubmodule gSub v 0 ≃ₗ[R]
      moyPrasadSubmodule gSub v (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) :=
    LinearEquiv.ofEq _ _ (by rw [hr0])
  let eqQuot : MoyPrasadQuotient gSub hlie v 0 le_rfl ≃ₗ[R]
      (moyPrasadSubmodule gSub v (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) ⧸
        (moyPrasadStrictSubmodule gSub v (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))).comap
          (moyPrasadSubmodule gSub v (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))).subtype) :=
    Submodule.Quotient.equiv _ _ eqSub (by
      ext ⟨u, hu⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eqSub]
      constructor
      · rintro ⟨⟨a, ha_m⟩, ha_s, heq⟩
        have ha_strict := (mem_moyPrasadStrictLieIdeal gSub hlie v 0 le_rfl 0 ⟨a, ha_m⟩).mp ha_s
        have hau : a = u := (rfl : ((eqSub ⟨a, ha_m⟩ : _) : currentAlgebra R L) = a).symm.trans
          (congrArg Subtype.val heq)
        rwa [hr0, ← hau]
      · intro hu_s; rw [hr0] at hu hu_s
        have hu_m := (mem_moyPrasadLieSubalgebra gSub hlie v 0 le_rfl u).mpr hu
        exact ⟨⟨u, hu_m⟩, (mem_moyPrasadStrictLieIdeal gSub hlie v 0 le_rfl 0 ⟨u, hu_m⟩).mpr hu_s,
          Subtype.ext rfl⟩)
  let eqInt : vinbergPiece gSub v 0 1 1 ≃ₗ[R] integralGradeLieSubalgebra gSub hlie v :=
    LinearEquiv.ofEq _ _ (vinbergPiece_zero_one_eq_integralGradeLieSubalgebra hlie v)
  let eLin : MoyPrasadQuotient gSub hlie v 0 le_rfl ≃ₗ[R] integralGradeLieSubalgebra gSub hlie v :=
    eqQuot.trans ((moyPrasadQuotientVinbergEquiv hg v 0 Nat.one_pos).trans eqInt)
  refine ({ eLin.symm with
    invFun := eLin, left_inv := eLin.right_inv, right_inv := eLin.left_inv
    map_lie' := fun {u w} ↦ moyPrasadQuotientZeroLieEquiv_map_lie hlie v eLin.symm.toLinearMap
      (fun {α n z} hz hn ↦ ?_) u w } :
      integralGradeLieSubalgebra gSub hlie v ≃ₗ⁅R⁆ MoyPrasadQuotient gSub hlie v 0 le_rfl).symm
  have hn' : v α + (n : ℝ) = ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := by simpa [hr0] using hn
  have hstep := moyPrasadQuotientVinbergEquiv_symm_apply_of_mem hg v 0 Nat.one_pos hz hn'
  have hcast : eqInt.symm ⟨z, Submodule.mem_iSup_of_mem α
      (Submodule.mem_iSup_of_mem ⟨n, hn⟩ hz)⟩ =
      ⟨z, le_vinbergPiece_of_exists (p := 0) (q := 1)
        ⟨1, Int.cast_one, n, by simpa using hn'⟩ hz⟩ := rfl
  change eqQuot.symm ((moyPrasadQuotientVinbergEquiv hg v 0 Nat.one_pos).symm (eqInt.symm _)) = _
  rw [hcast, hstep, moyPrasadQuotientMk_def]; rfl

/-- At `v = 0` and depth `r = 0`, when `DirectSum.IsInternal gSub` holds,
`MoyPrasadQuotient gSub hlie 0 0 le_rfl` is canonically isomorphic as an `R`-Lie algebra to `L`. -/
def moyPrasadQuotientOriginZeroLieEquiv (hg : DirectSum.IsInternal gSub)
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β)) :
    MoyPrasadQuotient gSub hlie 0 0 le_rfl ≃ₗ⁅R⁆ L := by
  have htop : integralGradeLieSubalgebra gSub hlie 0 = ⊤ := by
    rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule,
      integralGradeLieSubalgebra_toSubmodule, integralGradeSubmodule_def,
      ← hg.submodule_iSup_eq_top]
    exact iSup_congr fun α ↦ le_antisymm (iSup_le fun _ ↦ le_rfl)
      (le_iSup (fun _ : ∃ n : ℤ, (0 : W →+ ℝ) α + (n : ℝ) = 0 ↦ gSub α) ⟨0, by simp⟩)
  exact (moyPrasadQuotientZeroLieEquiv hg hlie 0).trans
    ((LieEquiv.ofEq _ _ (congrArg SetLike.coe htop)).trans LieSubalgebra.topEquiv)
end ZeroQuotientLieEquiv
end Lie
end VinbergGrading

/-! ### 3. Concrete root-space and Moy--Prasad witnesses on `sl (Fin 2) ℚ` -/

section Sl2Witnesses

/-- Positive root generator $e = E_{0, 1}$ in `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
def sl2E : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
  LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1

/-- Negative root generator $f = E_{1, 0}$ in `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
def sl2F : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
  LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1

/-- Cartan coroot generator $h = E_{0, 0} - E_{1, 1}$ in `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
def sl2H : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
  LieAlgebra.SpecialLinear.singleSubSingle 0 1 1

/-- Standard $\mathbb{Z}$-graded root-space family on `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`,
supported on weights `-2` (`ℚ ∙ sl2F`), `0` (`ℚ ∙ sl2H`), and `2` (`ℚ ∙ sl2E`). -/
def sl2WeightSubmodule (α : ℤ) : Submodule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
  if α = -2 then Submodule.span ℚ {sl2F}
  else if α = 0 then Submodule.span ℚ {sl2H}
  else if α = 2 then Submodule.span ℚ {sl2E}
  else ⊥

/-- Explicit definition of `sl2WeightSubmodule`. -/
theorem sl2WeightSubmodule_def (α : ℤ) :
    sl2WeightSubmodule α =
      if α = -2 then Submodule.span ℚ {sl2F}
      else if α = 0 then Submodule.span ℚ {sl2H}
      else if α = 2 then Submodule.span ℚ {sl2E}
      else ⊥ := rfl

@[simp, grind =]
theorem sl2WeightSubmodule_neg_two : sl2WeightSubmodule (-2) = Submodule.span ℚ {sl2F} := rfl

@[simp, grind =]
theorem sl2WeightSubmodule_zero : sl2WeightSubmodule 0 = Submodule.span ℚ {sl2H} := rfl

@[simp, grind =]
theorem sl2WeightSubmodule_two : sl2WeightSubmodule 2 = Submodule.span ℚ {sl2E} := rfl

/-- `sl2WeightSubmodule α` vanishes outside `{-2, 0, 2}`. -/
theorem sl2WeightSubmodule_of_ne {α : ℤ} (h₁ : α ≠ -2) (h₂ : α ≠ 0) (h₃ : α ≠ 2) :
    sl2WeightSubmodule α = ⊥ := by simp [sl2WeightSubmodule, h₁, h₂, h₃]

private lemma mem_sl2WeightSubmodule_cases {α : ℤ} {x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ}
    (hx : x ∈ sl2WeightSubmodule α) :
    (α = -2 ∧ ∃ c : ℚ, x = c • sl2F) ∨ (α = 0 ∧ ∃ c : ℚ, x = c • sl2H) ∨
      (α = 2 ∧ ∃ c : ℚ, x = c • sl2E) ∨ x = 0 := by
  rcases eq_or_ne α (-2) with rfl | h₁
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact Or.inl ⟨rfl, c, rfl⟩
  rcases eq_or_ne α 0 with rfl | h₂
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact Or.inr (Or.inl ⟨rfl, c, rfl⟩)
  rcases eq_or_ne α 2 with rfl | h₃
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Or.inr (Or.inr (Or.inl ⟨rfl, c, rfl⟩))
  · rw [sl2WeightSubmodule_of_ne h₁ h₂ h₃, Submodule.mem_bot] at hx
    exact Or.inr (Or.inr (Or.inr hx))

private lemma entry_eq_zero_of_mem_biSup_sl2 (α : ℤ) (i j : Fin 2)
    (hgen : ∀ β ≠ α, ∀ w ∈ sl2WeightSubmodule β, w.val i j = 0)
    {y : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ}
    (hy : y ∈ ⨆ (β : ℤ) (_ : β ≠ α), sl2WeightSubmodule β) : y.val i j = 0 :=
  biSup_weight_induction (gSub := sl2WeightSubmodule) (Q := fun z ↦ z.val i j = 0) rfl
    (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) hgen hy

/-- Internal direct-sum decomposition of `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` into its root
spaces `sl2WeightSubmodule`. -/
theorem isInternal_sl2WeightSubmodule : DirectSum.IsInternal sl2WeightSubmodule := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun α ↦ Submodule.disjoint_def.mpr fun x hxα hxne ↦ ?_, eq_top_iff.mpr fun A _ ↦ ?_⟩
  · rcases mem_sl2WeightSubmodule_cases hxα with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ | rfl
    · have hc : c = 0 := by
        simpa [sl2F] using entry_eq_zero_of_mem_biSup_sl2 (-2) 1 0 (fun β hne w hw ↦ by
          rcases mem_sl2WeightSubmodule_cases hw with
            ⟨rfl, -⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | rfl
          · exact False.elim (hne rfl)
          all_goals simp [sl2H, sl2E]) hxne
      simp [hc]
    · have hc : c = 0 := by
        simpa [sl2H] using entry_eq_zero_of_mem_biSup_sl2 0 0 0 (fun β hne w hw ↦ by
          rcases mem_sl2WeightSubmodule_cases hw with
            ⟨rfl, _, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, _, rfl⟩ | rfl
          · simp [sl2F]
          · exact False.elim (hne rfl)
          all_goals simp [sl2E]) hxne
      simp [hc]
    · have hc : c = 0 := by
        simpa [sl2E] using entry_eq_zero_of_mem_biSup_sl2 2 0 1 (fun β hne w hw ↦ by
          rcases mem_sl2WeightSubmodule_cases hw with
            ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, -⟩ | rfl
          · simp [sl2F]
          · simp [sl2H]
          · exact False.elim (hne rfl)
          · rfl) hxne
      simp [hc]
    · rfl
  · rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle A zero_ne_one]
    exact add_mem (add_mem
      (Submodule.mem_iSup_of_mem 2 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_iSup_of_mem (-2) (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
      (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

/-- Weight-space bracket additivity
`⁅sl2WeightSubmodule α, sl2WeightSubmodule β⁆ ⊆ sl2WeightSubmodule (α + β)` on `sl (Fin 2) ℚ`. -/
theorem lie_mem_sl2WeightSubmodule (α β : ℤ) (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
    (hx : x ∈ sl2WeightSubmodule α) (y : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
    (hy : y ∈ sl2WeightSubmodule β) : ⁅x, y⁆ ∈ sl2WeightSubmodule (α + β) := by
  have hHE : ⁅sl2H, sl2E⁆ = (2 : ℚ) • sl2E := TauCeti.lie_singleSubSingle_single zero_ne_one 1
  have hHF : ⁅sl2H, sl2F⁆ = -((2 : ℚ) • sl2F) :=
    TauCeti.lie_singleSubSingle_single_swap zero_ne_one 1
  have hEF : ⁅sl2E, sl2F⁆ = sl2H := TauCeti.lie_single_single_eq_singleSubSingle zero_ne_one 1
  have hFE : ⁅sl2F, sl2E⁆ = -sl2H := by rw [← lie_skew sl2F sl2E, hEF]
  have hEH : ⁅sl2E, sl2H⁆ = -((2 : ℚ) • sl2E) := by rw [← lie_skew sl2E sl2H, hHE]
  have hFH : ⁅sl2F, sl2H⁆ = (2 : ℚ) • sl2F := by rw [← lie_skew sl2F sl2H, hHF, neg_neg]
  have hmemF : sl2F ∈ sl2WeightSubmodule (-2) := Submodule.subset_span rfl
  have hmemH : sl2H ∈ sl2WeightSubmodule 0 := Submodule.subset_span rfl
  have hmemE : sl2E ∈ sl2WeightSubmodule 2 := Submodule.subset_span rfl
  rcases mem_sl2WeightSubmodule_cases hx with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ | rfl
  · rcases mem_sl2WeightSubmodule_cases hy with ⟨rfl, d, rfl⟩ | ⟨rfl, d, rfl⟩ | ⟨rfl, d, rfl⟩ | rfl
    · simp [smul_lie, lie_smul]
    · rw [add_zero, smul_lie, lie_smul, hFH]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmemF))
    · rw [neg_add_cancel, smul_lie, lie_smul, hFE]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (neg_mem hmemH))
    · simp
  · rcases mem_sl2WeightSubmodule_cases hy with ⟨rfl, d, rfl⟩ | ⟨rfl, d, rfl⟩ | ⟨rfl, d, rfl⟩ | rfl
    · rw [zero_add, smul_lie, lie_smul, hHF]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (neg_mem (Submodule.smul_mem _ _ hmemF)))
    · simp [smul_lie, lie_smul]
    · rw [zero_add, smul_lie, lie_smul, hHE]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmemE))
    · simp
  · rcases mem_sl2WeightSubmodule_cases hy with ⟨rfl, d, rfl⟩ | ⟨rfl, d, rfl⟩ | ⟨rfl, d, rfl⟩ | rfl
    · rw [add_neg_cancel, smul_lie, lie_smul, hEF]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmemH)
    · rw [add_zero, smul_lie, lie_smul, hEH]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (neg_mem (Submodule.smul_mem _ _ hmemE)))
    · simp [smul_lie, lie_smul]
    · simp
  · simp

/-- Additive apartment pairing `α ↦ (α : ℝ) / 4` on `ℤ` corresponding to the barycenter `x = 1/4`
of the alcove of $\mathrm{SL}_2$. -/
def sl2QuarterPairing : ℤ →+ ℝ where
  toFun α := (α : ℝ) / 4
  map_zero' := by simp
  map_add' α β := by push_cast; ring

/-- Explicit formula for `sl2QuarterPairing`. -/
theorem sl2QuarterPairing_def (α : ℤ) : sl2QuarterPairing α = (α : ℝ) / 4 := rfl

@[simp, grind =]
theorem sl2QuarterPairing_apply (α : ℤ) : sl2QuarterPairing α = (α : ℝ) / 4 := rfl

/-- At `v = sl2QuarterPairing` and positive depth `r = 1 / 2`, the Moy--Prasad quotient of
`sl (Fin 2) ℚ` is an abelian Lie algebra. -/
theorem isLieAbelian_sl2_moyPrasadQuotient_half :
    IsLieAbelian (MoyPrasadQuotient sl2WeightSubmodule lie_mem_sl2WeightSubmodule
      sl2QuarterPairing (1 / 2) (by norm_num)) :=
  isLieAbelian_moyPrasadQuotient_of_pos sl2WeightSubmodule lie_mem_sl2WeightSubmodule
    sl2QuarterPairing (by norm_num) (by norm_num)

/-- At `v = sl2QuarterPairing` and depth `r = 1 / 2`, the Moy--Prasad quotient of
`sl (Fin 2) ℚ` is nontrivial (witnessed by `1 ⊗ₜ sl2E`). -/
theorem nontrivial_sl2_moyPrasadQuotient_half :
    Nontrivial (MoyPrasadQuotient sl2WeightSubmodule lie_mem_sl2WeightSubmodule
      sl2QuarterPairing (1 / 2) (by norm_num)) := by
  have he_mem : sl2E ∈ sl2WeightSubmodule 2 := Submodule.subset_span rfl
  let u : moyPrasadLieSubalgebra sl2WeightSubmodule lie_mem_sl2WeightSubmodule
      sl2QuarterPairing (1 / 2) (by norm_num) :=
    ⟨HahnSeries.single 0 (1 : ℚ) ⊗ₜ[ℚ] sl2E, (mem_moyPrasadLieSubalgebra _ _ _ _ _ _).mpr
      (single_tmul_mem_moyPrasadSubmodule he_mem (by norm_num : (1 / 2 : ℝ) ≤ _ + ((0 : ℤ) : ℝ)) 1)⟩
  refine ⟨⟨moyPrasadQuotientMk sl2WeightSubmodule lie_mem_sl2WeightSubmodule
    sl2QuarterPairing (1 / 2) (by norm_num) u, 0, ?_⟩⟩
  rw [ne_eq, moyPrasadQuotientMk_eq_zero_iff]; intro hmem
  have hproj := internalProjection_coeff_eq_zero_of_mem_moyPrasadStrictSubmodule
    isInternal_sl2WeightSubmodule hmem (n := 0) (α := 2) (by norm_num)
  have hcoeff : coeff ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) 0
      (HahnSeries.single 0 (1 : ℚ) ⊗ₜ[ℚ] sl2E) = sl2E := by simp
  rw [show (u : currentAlgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)) =
      HahnSeries.single 0 (1 : ℚ) ⊗ₜ[ℚ] sl2E from rfl, hcoeff,
    TauCeti.internalProjection_apply_of_mem isInternal_sl2WeightSubmodule.submodule_iSupIndep
      isInternal_sl2WeightSubmodule.submodule_iSup_eq_top he_mem] at hproj
  have he0 : sl2E = 0 := congrArg Subtype.val hproj
  have h01 : sl2E.val 0 1 = 0 := by rw [he0]; rfl
  norm_num [sl2E] at h01

/-- Canonical `ℚ`-Lie algebra isomorphism between the Moy--Prasad quotient of `sl (Fin 2) ℚ` at
`v = 0, r = 0` and `sl (Fin 2) ℚ` itself. -/
def sl2MoyPrasadOriginZeroLieEquiv :
    MoyPrasadQuotient sl2WeightSubmodule lie_mem_sl2WeightSubmodule 0 0 le_rfl ≃ₗ⁅ℚ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
  moyPrasadQuotientOriginZeroLieEquiv isInternal_sl2WeightSubmodule lie_mem_sl2WeightSubmodule

/-- Negative witness: at `v = 0` and depth `r = 0`, the Moy--Prasad quotient of `sl (Fin 2) ℚ` is
not abelian, showing sharpness of `0 < r` in `isLieAbelian_moyPrasadQuotient_of_pos`. -/
theorem not_isLieAbelian_sl2_moyPrasadQuotient_origin_zero :
    ¬ IsLieAbelian
      (MoyPrasadQuotient sl2WeightSubmodule lie_mem_sl2WeightSubmodule 0 0 le_rfl) := by
  intro hab
  refine LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) ℚ (by decide) ⟨fun x y ↦ ?_⟩
  let e := sl2MoyPrasadOriginZeroLieEquiv
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_lie,
    trivial_lie_zero _ _ (e.symm x) (e.symm y), map_zero]
end Sl2Witnesses
end TauCeti.CurrentAlgebra
