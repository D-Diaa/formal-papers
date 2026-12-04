module

public import TauCeti.Algebra.Lie.Current.Basic
public import TauCeti.LinearAlgebra.Projection

/-!
# Moy--Prasad Current Submodules, Graded Quotients, and Small-Perturbation Identities

This module constructs the Moy--Prasad real-indexed filtration `moyPrasadSubmodule`
($\mathfrak{k}_{v, r}$) and strict filtration `moyPrasadStrictSubmodule` ($\mathfrak{k}_{v, r+}$)
on formal Laurent currents `TauCeti.currentAlgebra R L := R⸨X⸩ ⊗[R] L` over an arbitrary
commutative ring `R`, together with their internal direct-sum Laurent-coefficient characterizations
via `TauCeti.internalProjection`, nonnegative-depth Lie subalgebras and strict Lie ideals,
positive-depth abelianity, the depth-zero Levi `LieModule` action, locally finite jump sets, and
small-perturbation identities.

## Main declarations

* `TauCeti.CurrentAlgebra.moyPrasadSubmodule`, `TauCeti.CurrentAlgebra.moyPrasadStrictSubmodule`,
  `TauCeti.CurrentAlgebra.posWeightCurrentSubmodule`: Moy--Prasad and positive-weight submodules of
  `currentAlgebra R L`, with order monotonicity, comparison to `orderSubmodule` at `v = 0`, and
  `DirectSum.IsInternal` Laurent-coefficient characterizations.
* `TauCeti.CurrentAlgebra.lie_mem_moyPrasadSubmodule`,
  `TauCeti.CurrentAlgebra.lie_mem_moyPrasadStrictSubmodule_left`,
  `TauCeti.CurrentAlgebra.lie_mem_moyPrasadStrictSubmodule_right`,
  `TauCeti.CurrentAlgebra.lie_mem_moyPrasadStrictSubmodule`,
  `TauCeti.CurrentAlgebra.moyPrasadLieSubalgebra`,
  `TauCeti.CurrentAlgebra.moyPrasadStrictLieSubalgebra`,
  `TauCeti.CurrentAlgebra.moyPrasadStrictLieIdeal`,
  `TauCeti.CurrentAlgebra.MoyPrasadQuotient`,
  `TauCeti.CurrentAlgebra.isLieAbelian_moyPrasadQuotient_of_pos`,
  `TauCeti.CurrentAlgebra.instLieModuleMoyPrasadQuotient`: bracket additivity, nonnegative-depth
  Lie subalgebras and strict ideals, positive-depth abelianity, and the adjoint `LieModule` action
  of the depth-zero quotient on depth-`r` quotients.
* `TauCeti.CurrentAlgebra.moyPrasadJumpSet`,
  `TauCeti.CurrentAlgebra.finite_moyPrasadJumpSet_inter_Icc`,
  `TauCeti.CurrentAlgebra.perturbWeight`,
  `TauCeti.CurrentAlgebra.exists_moyPrasadSubmodule_and_strict_eq_perturb`,
  `TauCeti.CurrentAlgebra.exists_moyPrasadStrictSubmodule_perturbWeight_zero_eq`: locally finite
  jump set and small-perturbation identities under finite active weight support.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct LaurentSeries DirectSum

namespace TauCeti.CurrentAlgebra

attribute [local instance 1100] HahnSeries.instAlgebra

section AuxFloor

private lemma ceil_sub_le_iff {r b : ℝ} {n : ℤ} : ⌈r - b⌉ ≤ n ↔ r ≤ b + (n : ℝ) := by
  rw [Int.ceil_le]; constructor <;> intro h <;> linarith

private lemma floor_sub_add_one_le_iff {r b : ℝ} {n : ℤ} :
    ⌊r - b⌋ + 1 ≤ n ↔ r < b + (n : ℝ) := by
  have h1 : ⌊r - b⌋ + 1 ≤ n ↔ ¬ n ≤ ⌊r - b⌋ := by omega
  rw [h1, Int.le_floor, not_le]; constructor <;> intro h <;> linarith

private lemma ceil_le_floor_add_one (a : ℝ) : ⌈a⌉ ≤ ⌊a⌋ + 1 := by
  rw [Int.ceil_le]; push_cast; exact (Int.lt_floor_add_one a).le

private lemma exists_pos_forall_lt_of_finset {W : Type*} (S : Finset W) (f : W → ℝ)
    (hf : ∀ α ∈ S, 0 < f α) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ α ∈ S, ε < f α := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨α, hα, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image f) (hS.image f))
    exact ⟨(S.image f).min' (hS.image f), hmin ▸ hf α hα, fun ε _ hε β hβ ↦
      hε.trans_le (Finset.min'_le (S.image f) (f β) (Finset.mem_image_of_mem f hβ))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
    exact ⟨1, zero_lt_one, fun _ _ _ _ hα ↦ False.elim (Finset.notMem_empty _ hα)⟩

end AuxFloor

/-! ### 1. Moy--Prasad submodules and direct-sum coefficient characterizations -/

section MoyPrasadModule

variable {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommMonoid W]
variable (gSub : W → Submodule R L)

/-- The Moy--Prasad submodule $\mathfrak{k}_{v, r}$ of `currentAlgebra R L`, spanned by pure
tensors `f ⊗ₜ x` (`x ∈ gSub α`) with `(⌈r - v α⌉ : WithTop ℤ) ≤ f.orderTop`. -/
def moyPrasadSubmodule (v : W →+ ℝ) (r : ℝ) : Submodule R (currentAlgebra R L) :=
  Submodule.span R
    {u | ∃ α : W, ∃ f : R⸨X⸩, ∃ x ∈ gSub α, (⌈r - v α⌉ : WithTop ℤ) ≤ f.orderTop ∧ u = f ⊗ₜ[R] x}

/-- Explicit generator-span formula for `moyPrasadSubmodule`. -/
theorem moyPrasadSubmodule_def (v : W →+ ℝ) (r : ℝ) :
    moyPrasadSubmodule gSub v r = Submodule.span R
      {u | ∃ α : W, ∃ f : R⸨X⸩, ∃ x ∈ gSub α,
        (⌈r - v α⌉ : WithTop ℤ) ≤ f.orderTop ∧ u = f ⊗ₜ[R] x} := rfl

/-- The strict Moy--Prasad submodule $\mathfrak{k}_{v, r+}$ of `currentAlgebra R L`, spanned by
pure tensors `f ⊗ₜ x` (`x ∈ gSub α`) with `((⌊r - v α⌋ + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop`. -/
def moyPrasadStrictSubmodule (v : W →+ ℝ) (r : ℝ) : Submodule R (currentAlgebra R L) :=
  Submodule.span R
    {u | ∃ α : W, ∃ f : R⸨X⸩, ∃ x ∈ gSub α,
      ((⌊r - v α⌋ + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop ∧ u = f ⊗ₜ[R] x}

/-- Explicit generator-span formula for `moyPrasadStrictSubmodule`. -/
theorem moyPrasadStrictSubmodule_def (v : W →+ ℝ) (r : ℝ) :
    moyPrasadStrictSubmodule gSub v r = Submodule.span R
      {u | ∃ α : W, ∃ f : R⸨X⸩, ∃ x ∈ gSub α,
        ((⌊r - v α⌋ + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop ∧ u = f ⊗ₜ[R] x} := rfl

/-- The positive-weight current submodule of `currentAlgebra R L`, spanned by pure tensors `f ⊗ₜ x`
supported on strictly `ρ`-positive weights `0 < ρ α`. -/
def posWeightCurrentSubmodule (ρ : W →+ ℝ) : Submodule R (currentAlgebra R L) :=
  Submodule.span R {u | ∃ α : W, 0 < ρ α ∧ ∃ f : R⸨X⸩, ∃ x ∈ gSub α, u = f ⊗ₜ[R] x}

/-- Explicit generator-span formula for `posWeightCurrentSubmodule`. -/
theorem posWeightCurrentSubmodule_def (ρ : W →+ ℝ) :
    posWeightCurrentSubmodule gSub ρ =
      Submodule.span R {u | ∃ α : W, 0 < ρ α ∧ ∃ f : R⸨X⸩, ∃ x ∈ gSub α, u = f ⊗ₜ[R] x} := rfl

variable {gSub}

/-- A pure tensor `f ⊗ₜ x` with `x ∈ gSub α` and `(⌈r - v α⌉ : WithTop ℤ) ≤ f.orderTop` belongs to
`moyPrasadSubmodule gSub v r`. -/
theorem tmul_mem_moyPrasadSubmodule {v : W →+ ℝ} {r : ℝ} {α : W} {f : R⸨X⸩} {x : L}
    (hx : x ∈ gSub α) (hf : (⌈r - v α⌉ : WithTop ℤ) ≤ f.orderTop) :
    f ⊗ₜ[R] x ∈ moyPrasadSubmodule gSub v r :=
  Submodule.subset_span ⟨α, f, x, hx, hf, rfl⟩

/-- A monomial current `c tⁿ ⊗ₜ x` (`x ∈ gSub α`, `r ≤ v α + n`) belongs to
`moyPrasadSubmodule gSub v r`. -/
theorem single_tmul_mem_moyPrasadSubmodule {v : W →+ ℝ} {r : ℝ} {α : W} {n : ℤ} {x : L}
    (hx : x ∈ gSub α) (hr : r ≤ v α + (n : ℝ)) (c : R) :
    HahnSeries.single n c ⊗ₜ[R] x ∈ moyPrasadSubmodule gSub v r :=
  tmul_mem_moyPrasadSubmodule hx
    ((WithTop.coe_le_coe.mpr (ceil_sub_le_iff.mpr hr)).trans HahnSeries.orderTop_single_le)

/-- A pure tensor `f ⊗ₜ x` with `x ∈ gSub α` and `((⌊r - v α⌋ + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop`
belongs to `moyPrasadStrictSubmodule gSub v r`. -/
theorem tmul_mem_moyPrasadStrictSubmodule {v : W →+ ℝ} {r : ℝ} {α : W} {f : R⸨X⸩} {x : L}
    (hx : x ∈ gSub α) (hf : ((⌊r - v α⌋ + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    f ⊗ₜ[R] x ∈ moyPrasadStrictSubmodule gSub v r :=
  Submodule.subset_span ⟨α, f, x, hx, hf, rfl⟩

/-- A monomial current `c tⁿ ⊗ₜ x` (`x ∈ gSub α`, `r < v α + n`) belongs to
`moyPrasadStrictSubmodule gSub v r`. -/
theorem single_tmul_mem_moyPrasadStrictSubmodule {v : W →+ ℝ} {r : ℝ} {α : W} {n : ℤ} {x : L}
    (hx : x ∈ gSub α) (hr : r < v α + (n : ℝ)) (c : R) :
    HahnSeries.single n c ⊗ₜ[R] x ∈ moyPrasadStrictSubmodule gSub v r :=
  tmul_mem_moyPrasadStrictSubmodule hx
    ((WithTop.coe_le_coe.mpr (floor_sub_add_one_le_iff.mpr hr)).trans HahnSeries.orderTop_single_le)

/-- A pure tensor `f ⊗ₜ x` (`x ∈ gSub α`, `0 < ρ α`) belongs to `posWeightCurrentSubmodule`. -/
theorem tmul_mem_posWeightCurrentSubmodule {ρ : W →+ ℝ} {α : W} (hρ : 0 < ρ α) (f : R⸨X⸩) {x : L}
    (hx : x ∈ gSub α) : f ⊗ₜ[R] x ∈ posWeightCurrentSubmodule gSub ρ :=
  Submodule.subset_span ⟨α, hρ, f, x, hx, rfl⟩

variable (gSub)

/-- Increasing the depth `r` shrinks `moyPrasadSubmodule gSub v r`. -/
theorem moyPrasadSubmodule_antitone (v : W →+ ℝ) : Antitone (moyPrasadSubmodule gSub v) :=
  fun _ _ hrs ↦ Submodule.span_le.mpr fun _ ⟨_, _, _, hx, hf, heq⟩ ↦ heq ▸
    tmul_mem_moyPrasadSubmodule hx ((WithTop.coe_le_coe.mpr (Int.ceil_mono (by linarith))).trans hf)

/-- Increasing the depth `r` shrinks `moyPrasadStrictSubmodule gSub v r`. -/
theorem moyPrasadStrictSubmodule_antitone (v : W →+ ℝ) :
    Antitone (moyPrasadStrictSubmodule gSub v) := by
  intro r s hrs; refine Submodule.span_le.mpr ?_; rintro _ ⟨α, f, x, hx, hf, rfl⟩
  have hfl : ⌊r - v α⌋ ≤ ⌊s - v α⌋ := Int.floor_mono (by linarith)
  exact tmul_mem_moyPrasadStrictSubmodule hx ((WithTop.coe_le_coe.mpr (by omega)).trans hf)

/-- `moyPrasadStrictSubmodule gSub v r` is contained in `moyPrasadSubmodule gSub v r`. -/
theorem moyPrasadStrictSubmodule_le_moyPrasadSubmodule (v : W →+ ℝ) (r : ℝ) :
    moyPrasadStrictSubmodule gSub v r ≤ moyPrasadSubmodule gSub v r :=
  Submodule.span_le.mpr fun _ ⟨α, _, _, hx, hf, heq⟩ ↦ heq ▸ tmul_mem_moyPrasadSubmodule hx
    ((WithTop.coe_le_coe.mpr (ceil_le_floor_add_one (r - v α))).trans hf)

/-- Whenever `s < r`, `moyPrasadSubmodule gSub v r ≤ moyPrasadStrictSubmodule gSub v s`. -/
theorem moyPrasadSubmodule_le_moyPrasadStrictSubmodule_of_lt (v : W →+ ℝ) {s r : ℝ} (hsr : s < r) :
    moyPrasadSubmodule gSub v r ≤ moyPrasadStrictSubmodule gSub v s := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨α, f, x, hx, hf, rfl⟩
  have hle : ⌊s - v α⌋ + 1 ≤ ⌈r - v α⌉ :=
    floor_sub_add_one_le_iff.mpr (by linarith [Int.le_ceil (r - v α)])
  exact tmul_mem_moyPrasadStrictSubmodule hx ((WithTop.coe_le_coe.mpr hle).trans hf)

variable {gSub}

/-- Every Laurent coefficient `coeff R L n u` of `u ∈ moyPrasadSubmodule gSub v r` lies in the sum
of weight submodules `gSub α` with `r ≤ v α + n`. -/
theorem coeff_mem_biSup_of_mem_moyPrasadSubmodule {v : W →+ ℝ} {r : ℝ} {u : currentAlgebra R L}
    (hu : u ∈ moyPrasadSubmodule gSub v r) (n : ℤ) :
    coeff R L n u ∈ ⨆ (α : W) (_ : r ≤ v α + (n : ℝ)), gSub α := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, f, x, hx, hf, rfl⟩ := hu; rw [coeff_tmul]
    by_cases h : r ≤ v α + (n : ℝ)
    · exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem h ((gSub α).smul_mem _ hx))
    · have hlt : n < ⌈r - v α⌉ := by contrapose! h; exact ceil_sub_le_iff.mp h
      rw [HahnSeries.le_orderTop_iff_forall.mp hf n (WithTop.coe_lt_coe.mpr hlt), zero_smul]
      exact zero_mem _
  | zero => simp
  | add _ _ _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Every Laurent coefficient `coeff R L n u` of `u ∈ moyPrasadStrictSubmodule gSub v r` lies in
the sum of weight submodules `gSub α` with `r < v α + n`. -/
theorem coeff_mem_biSup_of_mem_moyPrasadStrictSubmodule {v : W →+ ℝ} {r : ℝ}
    {u : currentAlgebra R L} (hu : u ∈ moyPrasadStrictSubmodule gSub v r) (n : ℤ) :
    coeff R L n u ∈ ⨆ (α : W) (_ : r < v α + (n : ℝ)), gSub α := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, f, x, hx, hf, rfl⟩ := hu; rw [coeff_tmul]
    by_cases h : r < v α + (n : ℝ)
    · exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem h ((gSub α).smul_mem _ hx))
    · have hlt : n < ⌊r - v α⌋ + 1 := by contrapose! h; exact floor_sub_add_one_le_iff.mp h
      rw [HahnSeries.le_orderTop_iff_forall.mp hf n (WithTop.coe_lt_coe.mpr hlt), zero_smul]
      exact zero_mem _
  | zero => simp
  | add _ _ _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- Every Laurent coefficient `coeff R L n u` of `u ∈ posWeightCurrentSubmodule gSub ρ` lies in the
sum of weight submodules `gSub α` with `0 < ρ α`. -/
theorem coeff_mem_biSup_of_mem_posWeightCurrentSubmodule {ρ : W →+ ℝ} {u : currentAlgebra R L}
    (hu : u ∈ posWeightCurrentSubmodule gSub ρ) (n : ℤ) :
    coeff R L n u ∈ ⨆ (α : W) (_ : 0 < ρ α), gSub α := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, hρ, f, x, hx, rfl⟩ := hu; rw [coeff_tmul]
    exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hρ ((gSub α).smul_mem _ hx))
  | zero => simp
  | add _ _ _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- At `v = 0`, when `⨆ α, gSub α = ⊤`, `moyPrasadSubmodule gSub 0 r = orderSubmodule R L ⌈r⌉`. -/
theorem moyPrasadSubmodule_zero_eq_orderSubmodule (hg : ⨆ α, gSub α = ⊤) (r : ℝ) :
    moyPrasadSubmodule gSub 0 r = orderSubmodule R L ⌈r⌉ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨_, f, x, -, hf, rfl⟩; rw [AddMonoidHom.zero_apply, sub_zero] at hf
    exact tmul_mem_orderSubmodule R L ⌈r⌉ hf x
  · rw [orderSubmodule_def]; refine Submodule.span_le.mpr ?_; rintro _ ⟨f, x, hf, rfl⟩
    have hx : x ∈ ⨆ α, gSub α := hg.symm ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem _ _ hy =>
      exact tmul_mem_moyPrasadSubmodule hy (by rwa [AddMonoidHom.zero_apply, sub_zero])
    | zero => simp
    | add _ _ _ _ hy₁ hy₂ => rw [TensorProduct.tmul_add]; exact add_mem hy₁ hy₂

/-- At `v = 0`, when `⨆ α, gSub α = ⊤`,
`moyPrasadStrictSubmodule gSub 0 r = orderSubmodule R L (⌊r⌋ + 1)`. -/
theorem moyPrasadStrictSubmodule_zero_eq_orderSubmodule (hg : ⨆ α, gSub α = ⊤) (r : ℝ) :
    moyPrasadStrictSubmodule gSub 0 r = orderSubmodule R L (⌊r⌋ + 1) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨_, f, x, -, hf, rfl⟩; rw [AddMonoidHom.zero_apply, sub_zero] at hf
    exact tmul_mem_orderSubmodule R L (⌊r⌋ + 1) hf x
  · rw [orderSubmodule_def]; refine Submodule.span_le.mpr ?_; rintro _ ⟨f, x, hf, rfl⟩
    have hx : x ∈ ⨆ α, gSub α := hg.symm ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem _ _ hy =>
      exact tmul_mem_moyPrasadStrictSubmodule hy (by rwa [AddMonoidHom.zero_apply, sub_zero])
    | zero => simp
    | add _ _ _ _ hy₁ hy₂ => rw [TensorProduct.tmul_add]; exact add_mem hy₁ hy₂

end MoyPrasadModule

section MoyPrasadInternal

section ProjectionHelpers

variable {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [DecidableEq W] {gSub : W → Submodule R L}

/-- Under `DirectSum.IsInternal gSub`, the `α`-projection vanishes on any element in the sum of
`gSub β` over predicates `P β` failing at `α`. -/
theorem internalProjection_eq_zero_of_mem_biSup (hg : DirectSum.IsInternal gSub)
    {P : W → Prop} {x : L} (hx : x ∈ ⨆ (β : W) (_ : P β), gSub β) {α : W} (hα : ¬ P α) :
    TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α x = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem β _ hy =>
    induction hy using Submodule.iSup_induction' with
    | mem hP _ hz =>
      exact TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne
        hg.submodule_iSupIndep hg.submodule_iSup_eq_top (by rintro rfl; exact hα hP) hz
    | zero => simp
    | add _ _ _ _ hz₁ hz₂ => simp [hz₁, hz₂]
  | zero => simp
  | add _ _ _ _ hy₁ hy₂ => simp [hy₁, hy₂]

private def weightComponent (hg : DirectSum.IsInternal gSub) (α : W) :
    currentAlgebra R L →ₗ[R] currentAlgebra R (gSub α) :=
  LinearMap.lTensor R⸨X⸩
    (TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α)

private lemma coeff_weightComponent (hg : DirectSum.IsInternal gSub) (α : W) (n : ℤ)
    (u : currentAlgebra R L) :
    coeff R (gSub α) n (weightComponent hg α u) =
      TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α
        (coeff R L n u) := by
  induction u using TensorProduct.inductionOn with
  | tmul f x => simp [weightComponent]
  | add u w hu hw => simp [hu, hw]

private lemma exists_finset_sum_lTensor_weightComponent (hg : DirectSum.IsInternal gSub)
    (u : currentAlgebra R L) :
    ∃ A : Finset W,
      ∑ α ∈ A, LinearMap.lTensor R⸨X⸩ (gSub α).subtype (weightComponent hg α u) = u := by
  let d : L ≃ₗ[R] ⨁ β : W, gSub β := (LinearEquiv.ofBijective (DirectSum.coeLinearMap gSub) hg).symm
  have hproj : ∀ β : W, ∀ x : L,
      (TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top β x : L) =
        (d x β : L) := fun β x ↦
    (DirectSum.IsInternal.coe_ofBijective_coeLinearMap_symm_apply_eq_internalProjection
      hg β x).symm
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    classical
    refine ⟨(d x).support, ?_⟩
    simp only [weightComponent, LinearMap.lTensor_tmul, Submodule.coe_subtype, hproj,
      ← TensorProduct.tmul_sum]
    have hsum : DirectSum.coeLinearMap gSub (d x) = x :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap gSub) hg).apply_symm_apply x
    rw [← DirectSum.sum_support_of (d x), map_sum] at hsum
    exact congrArg (f ⊗ₜ[R] ·) (by simpa only [DirectSum.coeLinearMap_of] using hsum)
  | add u w hu hw =>
    obtain ⟨A₁, hA₁⟩ := hu; obtain ⟨A₂, hA₂⟩ := hw; refine ⟨A₁ ∪ A₂, ?_⟩
    have hzero : ∀ (z : currentAlgebra R L) (B : Finset W),
        (∑ α ∈ B, LinearMap.lTensor R⸨X⸩ (gSub α).subtype (weightComponent hg α z) = z) →
        ∀ α ∉ B, weightComponent hg α z = 0 := by
      intro z B hB α hα; rw [← hB, map_sum]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hcomp : TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α ∘ₗ
          (gSub β).subtype = 0 := LinearMap.ext fun ⟨y, hy⟩ ↦
        TauCeti.internalProjection_apply_of_ne hg.submodule_iSupIndep hg.submodule_iSup_eq_top
          (by rintro rfl; exact hα hβ) ⟨y, hy⟩
      change (LinearMap.lTensor R⸨X⸩ _ ∘ₗ LinearMap.lTensor R⸨X⸩ (gSub β).subtype)
        (weightComponent hg β z) = 0
      rw [← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
    simp only [map_add, Finset.sum_add_distrib]
    rw [← Finset.sum_subset Finset.subset_union_left (fun α _ hα ↦ by simp [hzero u A₁ hA₁ α hα]),
      hA₁, ← Finset.sum_subset Finset.subset_union_right
        (fun α _ hα ↦ by simp [hzero w A₂ hA₂ α hα]), hA₂]

end ProjectionHelpers

variable {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [DecidableEq W] [AddCommMonoid W] {gSub : W → Submodule R L}

/-- When `DirectSum.IsInternal gSub` holds, the `α`-weight projection of `coeff R L n u` vanishes
whenever `u ∈ moyPrasadSubmodule gSub v r` and `v α + n < r`. -/
theorem internalProjection_coeff_eq_zero_of_mem_moyPrasadSubmodule (hg : DirectSum.IsInternal gSub)
    {v : W →+ ℝ} {r : ℝ} {u : currentAlgebra R L} (hu : u ∈ moyPrasadSubmodule gSub v r)
    {n : ℤ} {α : W} (hlt : v α + (n : ℝ) < r) :
    TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α
      (coeff R L n u) = 0 :=
  internalProjection_eq_zero_of_mem_biSup hg (coeff_mem_biSup_of_mem_moyPrasadSubmodule hu n)
    (not_le_of_gt hlt)

/-- When `DirectSum.IsInternal gSub` holds, the `α`-weight projection of `coeff R L n u` vanishes
whenever `u ∈ moyPrasadStrictSubmodule gSub v r` and `v α + n ≤ r`. -/
theorem internalProjection_coeff_eq_zero_of_mem_moyPrasadStrictSubmodule
    (hg : DirectSum.IsInternal gSub) {v : W →+ ℝ} {r : ℝ} {u : currentAlgebra R L}
    (hu : u ∈ moyPrasadStrictSubmodule gSub v r) {n : ℤ} {α : W} (hle : v α + (n : ℝ) ≤ r) :
    TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α
      (coeff R L n u) = 0 :=
  internalProjection_eq_zero_of_mem_biSup hg
    (coeff_mem_biSup_of_mem_moyPrasadStrictSubmodule hu n) (not_lt_of_ge hle)

/-- Exact homogeneous-projection characterization of `moyPrasadSubmodule` under
`DirectSum.IsInternal gSub`. -/
theorem mem_moyPrasadSubmodule_iff_internalProjection_coeff (hg : DirectSum.IsInternal gSub)
    {v : W →+ ℝ} {r : ℝ} (u : currentAlgebra R L) :
    u ∈ moyPrasadSubmodule gSub v r ↔
      ∀ (n : ℤ) (α : W), v α + (n : ℝ) < r →
        TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α
          (coeff R L n u) = 0 := by
  refine ⟨fun hu n α hlt ↦ internalProjection_coeff_eq_zero_of_mem_moyPrasadSubmodule hg hu hlt,
    fun h ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_finset_sum_lTensor_weightComponent hg u; rw [← hA]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  have hle : (orderSubmodule R (gSub α) ⌈r - v α⌉).map (LinearMap.lTensor R⸨X⸩ (gSub α).subtype) ≤
      moyPrasadSubmodule gSub v r := by
    rw [Submodule.map_le_iff_le_comap, orderSubmodule_def, Submodule.span_le]
    rintro _ ⟨f, x, hf, rfl⟩; exact tmul_mem_moyPrasadSubmodule x.2 hf
  refine hle (Submodule.mem_map_of_mem ((mem_orderSubmodule_iff R (gSub α) _ _).mpr fun n hn ↦ ?_))
  rw [coeff_weightComponent]; exact h n α (not_le.mp (mt ceil_sub_le_iff.mpr hn.not_ge))

/-- Exact Laurent-coefficient characterization of `moyPrasadSubmodule` under
`DirectSum.IsInternal gSub`. -/
theorem mem_moyPrasadSubmodule_iff_coeff (hg : DirectSum.IsInternal gSub)
    {v : W →+ ℝ} {r : ℝ} (u : currentAlgebra R L) :
    u ∈ moyPrasadSubmodule gSub v r ↔
      ∀ n : ℤ, coeff R L n u ∈ ⨆ (α : W) (_ : r ≤ v α + (n : ℝ)), gSub α :=
  ⟨coeff_mem_biSup_of_mem_moyPrasadSubmodule, fun h ↦
    (mem_moyPrasadSubmodule_iff_internalProjection_coeff hg u).mpr fun n _ hlt ↦
      internalProjection_eq_zero_of_mem_biSup hg (h n) (not_le_of_gt hlt)⟩

/-- Exact homogeneous-projection characterization of `moyPrasadStrictSubmodule` under
`DirectSum.IsInternal gSub`. -/
theorem mem_moyPrasadStrictSubmodule_iff_internalProjection_coeff (hg : DirectSum.IsInternal gSub)
    {v : W →+ ℝ} {r : ℝ} (u : currentAlgebra R L) :
    u ∈ moyPrasadStrictSubmodule gSub v r ↔
      ∀ (n : ℤ) (α : W), v α + (n : ℝ) ≤ r →
        TauCeti.internalProjection hg.submodule_iSupIndep hg.submodule_iSup_eq_top α
          (coeff R L n u) = 0 := by
  refine ⟨fun hu n α hle ↦
    internalProjection_coeff_eq_zero_of_mem_moyPrasadStrictSubmodule hg hu hle, fun h ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_finset_sum_lTensor_weightComponent hg u; rw [← hA]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  have hle : (orderSubmodule R (gSub α) (⌊r - v α⌋ + 1)).map
      (LinearMap.lTensor R⸨X⸩ (gSub α).subtype) ≤ moyPrasadStrictSubmodule gSub v r := by
    rw [Submodule.map_le_iff_le_comap, orderSubmodule_def, Submodule.span_le]
    rintro _ ⟨f, x, hf, rfl⟩; exact tmul_mem_moyPrasadStrictSubmodule x.2 hf
  refine hle (Submodule.mem_map_of_mem ((mem_orderSubmodule_iff R (gSub α) _ _).mpr fun n hn ↦ ?_))
  rw [coeff_weightComponent]; exact h n α (not_lt.mp (mt floor_sub_add_one_le_iff.mpr hn.not_ge))

/-- Exact Laurent-coefficient characterization of `moyPrasadStrictSubmodule` under
`DirectSum.IsInternal gSub`. -/
theorem mem_moyPrasadStrictSubmodule_iff_coeff (hg : DirectSum.IsInternal gSub)
    {v : W →+ ℝ} {r : ℝ} (u : currentAlgebra R L) :
    u ∈ moyPrasadStrictSubmodule gSub v r ↔
      ∀ n : ℤ, coeff R L n u ∈ ⨆ (α : W) (_ : r < v α + (n : ℝ)), gSub α :=
  ⟨coeff_mem_biSup_of_mem_moyPrasadStrictSubmodule, fun h ↦
    (mem_moyPrasadStrictSubmodule_iff_internalProjection_coeff hg u).mpr fun n _ hle ↦
      internalProjection_eq_zero_of_mem_biSup hg (h n) (not_lt_of_ge hle)⟩

end MoyPrasadInternal

/-! ### 2. Lie bracket compatibility, subalgebras, ideals, and abelian quotients -/

section MoyPrasadLie

variable {R L W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommMonoid W]
variable {gSub : W → Submodule R L}

/-- Under `⁅gSub α, gSub β⁆ ⊆ gSub (α + β)`, the Lie bracket maps `moyPrasadSubmodule gSub v r`
and `moyPrasadSubmodule gSub v s` into `moyPrasadSubmodule gSub v (r + s)`. -/
theorem lie_mem_moyPrasadSubmodule
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r s : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadSubmodule gSub v r) (hw : w ∈ moyPrasadSubmodule gSub v s) :
    ⁅u, w⁆ ∈ moyPrasadSubmodule gSub v (r + s) := by
  let : LieRing (Module.End R (currentAlgebra R L)) := LieRing.ofAssociativeRing
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span (moyPrasadSubmodule gSub v (r + s)) _ _
    (LieAlgebra.ad R (currentAlgebra R L)).toLinearMap ?_ u w hu hw
  rintro _ ⟨α, f, x, hx, hf, rfl⟩ _ ⟨β, g, y, hy, hg, rfl⟩
  rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul]
  refine tmul_mem_moyPrasadSubmodule (hlie α β x hx y hy) ?_
  have hceil : ⌈(r + s) - v (α + β)⌉ ≤ ⌈r - v α⌉ + ⌈s - v β⌉ := by
    rw [ceil_sub_le_iff, map_add]; push_cast
    linarith [Int.le_ceil (r - v α), Int.le_ceil (s - v β)]
  have hadd : ((⌈r - v α⌉ + ⌈s - v β⌉ : ℤ) : WithTop ℤ) ≤ f.orderTop + g.orderTop := by
    simpa using add_le_add hf hg
  exact (WithTop.coe_le_coe.mpr hceil).trans (hadd.trans HahnSeries.orderTop_add_le_mul)

/-- Left-strict Moy--Prasad bracket inclusion `⁅k_{v, r+}, k_{v, s}⁆ ⊆ k_{v, (r + s)+}`. -/
theorem lie_mem_moyPrasadStrictSubmodule_left
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r s : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadStrictSubmodule gSub v r) (hw : w ∈ moyPrasadSubmodule gSub v s) :
    ⁅u, w⁆ ∈ moyPrasadStrictSubmodule gSub v (r + s) := by
  let : LieRing (Module.End R (currentAlgebra R L)) := LieRing.ofAssociativeRing
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span (moyPrasadStrictSubmodule gSub v (r + s))
    _ _ (LieAlgebra.ad R (currentAlgebra R L)).toLinearMap ?_ u w hu hw
  rintro _ ⟨α, f, x, hx, hf, rfl⟩ _ ⟨β, g, y, hy, hg, rfl⟩
  rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul]
  refine tmul_mem_moyPrasadStrictSubmodule (hlie α β x hx y hy) ?_
  have hfl : ⌊(r + s) - v (α + β)⌋ + 1 ≤ (⌊r - v α⌋ + 1) + ⌈s - v β⌉ := by
    rw [floor_sub_add_one_le_iff, map_add]; push_cast
    linarith [Int.lt_floor_add_one (r - v α), Int.le_ceil (s - v β)]
  have hadd : (((⌊r - v α⌋ + 1) + ⌈s - v β⌉ : ℤ) : WithTop ℤ) ≤ f.orderTop + g.orderTop := by
    simpa using add_le_add hf hg
  exact (WithTop.coe_le_coe.mpr hfl).trans (hadd.trans HahnSeries.orderTop_add_le_mul)

/-- Right-strict Moy--Prasad bracket inclusion `⁅k_{v, r}, k_{v, s+}⁆ ⊆ k_{v, (r + s)+}`. -/
theorem lie_mem_moyPrasadStrictSubmodule_right
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r s : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadSubmodule gSub v r) (hw : w ∈ moyPrasadStrictSubmodule gSub v s) :
    ⁅u, w⁆ ∈ moyPrasadStrictSubmodule gSub v (r + s) := by
  rw [← lie_skew, add_comm]; exact neg_mem (lie_mem_moyPrasadStrictSubmodule_left hlie hw hu)

/-- Doubly-strict Moy--Prasad bracket inclusion `⁅k_{v, r+}, k_{v, s+}⁆ ⊆ k_{v, (r + s)+}`. -/
theorem lie_mem_moyPrasadStrictSubmodule
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r s : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadStrictSubmodule gSub v r) (hw : w ∈ moyPrasadStrictSubmodule gSub v s) :
    ⁅u, w⁆ ∈ moyPrasadStrictSubmodule gSub v (r + s) :=
  lie_mem_moyPrasadStrictSubmodule_left hlie hu
    (moyPrasadStrictSubmodule_le_moyPrasadSubmodule gSub v s hw)

/-- Depth-zero adjoint stability `⁅k_{v, 0}, k_{v, r}⁆ ⊆ k_{v, r}`. -/
theorem lie_mem_moyPrasadSubmodule_of_mem_zero
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadSubmodule gSub v 0) (hw : w ∈ moyPrasadSubmodule gSub v r) :
    ⁅u, w⁆ ∈ moyPrasadSubmodule gSub v r := by
  simpa only [zero_add] using lie_mem_moyPrasadSubmodule hlie hu hw

/-- Strict depth-zero adjoint annihilation `⁅k_{v, 0+}, k_{v, r}⁆ ⊆ k_{v, r+}`. -/
theorem lie_mem_moyPrasadStrictSubmodule_of_mem_strict_zero
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadStrictSubmodule gSub v 0) (hw : w ∈ moyPrasadSubmodule gSub v r) :
    ⁅u, w⁆ ∈ moyPrasadStrictSubmodule gSub v r := by
  simpa only [zero_add] using lie_mem_moyPrasadStrictSubmodule_left hlie hu hw

/-- Depth-zero stability of strict submodules `⁅k_{v, 0}, k_{v, r+}⁆ ⊆ k_{v, r+}`. -/
theorem lie_mem_moyPrasadStrictSubmodule_of_mem_zero
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    {v : W →+ ℝ} {r : ℝ} {u w : currentAlgebra R L}
    (hu : u ∈ moyPrasadSubmodule gSub v 0) (hw : w ∈ moyPrasadStrictSubmodule gSub v r) :
    ⁅u, w⁆ ∈ moyPrasadStrictSubmodule gSub v r := by
  simpa only [zero_add] using lie_mem_moyPrasadStrictSubmodule_right hlie hu hw

variable (gSub)

/-- For `0 ≤ r`, the Moy--Prasad Lie subalgebra $\mathfrak{k}_{v, r}$ of `currentAlgebra R L`. -/
def moyPrasadLieSubalgebra (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) : LieSubalgebra R (currentAlgebra R L) where
  toSubmodule := moyPrasadSubmodule gSub v r
  lie_mem' {u w} hu hw := moyPrasadSubmodule_antitone gSub v (by linarith : r ≤ r + r)
    (lie_mem_moyPrasadSubmodule hlie hu hw)

@[simp, grind =]
theorem moyPrasadLieSubalgebra_toSubmodule
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (moyPrasadLieSubalgebra gSub hlie v r hr).toSubmodule = moyPrasadSubmodule gSub v r := rfl

@[simp, grind =]
theorem mem_moyPrasadLieSubalgebra
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) (u : currentAlgebra R L) :
    u ∈ moyPrasadLieSubalgebra gSub hlie v r hr ↔ u ∈ moyPrasadSubmodule gSub v r := Iff.rfl

/-- For `0 ≤ r`, the strict Moy--Prasad Lie subalgebra $\mathfrak{k}_{v, r+}$ of
`currentAlgebra R L`. -/
def moyPrasadStrictLieSubalgebra
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) : LieSubalgebra R (currentAlgebra R L) where
  toSubmodule := moyPrasadStrictSubmodule gSub v r
  lie_mem' {u w} hu hw := moyPrasadStrictSubmodule_antitone gSub v (by linarith : r ≤ r + r)
    (lie_mem_moyPrasadStrictSubmodule hlie hu hw)

@[simp, grind =]
theorem moyPrasadStrictLieSubalgebra_toSubmodule
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (moyPrasadStrictLieSubalgebra gSub hlie v r hr).toSubmodule =
      moyPrasadStrictSubmodule gSub v r := rfl

@[simp, grind =]
theorem mem_moyPrasadStrictLieSubalgebra
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) (u : currentAlgebra R L) :
    u ∈ moyPrasadStrictLieSubalgebra gSub hlie v r hr ↔ u ∈ moyPrasadStrictSubmodule gSub v r :=
  Iff.rfl

/-- For `0 ≤ r` and any `s : ℝ` (in particular `r ≤ s`, where
`moyPrasadStrictSubmodule gSub v s ≤ moyPrasadSubmodule gSub v r`), the preimage of
`moyPrasadStrictSubmodule gSub v s` inside `moyPrasadLieSubalgebra gSub hlie v r hr` is a Lie
ideal. -/
def moyPrasadStrictLieIdeal (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) (s : ℝ) :
    LieIdeal R (moyPrasadLieSubalgebra gSub hlie v r hr) where
  toSubmodule := (moyPrasadStrictSubmodule gSub v s).comap
    (moyPrasadLieSubalgebra gSub hlie v r hr).incl.toLinearMap
  lie_mem {u _} hw := moyPrasadStrictSubmodule_antitone gSub v (by linarith [hr] : s ≤ r + s)
    (lie_mem_moyPrasadStrictSubmodule_right hlie u.2 hw)

@[simp, grind =]
theorem moyPrasadStrictLieIdeal_toSubmodule
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) (s : ℝ) :
    (moyPrasadStrictLieIdeal gSub hlie v r hr s).toSubmodule =
      (moyPrasadStrictSubmodule gSub v s).comap
        (moyPrasadLieSubalgebra gSub hlie v r hr).incl.toLinearMap := rfl

@[simp, grind =]
theorem mem_moyPrasadStrictLieIdeal
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) (s : ℝ)
    (u : moyPrasadLieSubalgebra gSub hlie v r hr) :
    u ∈ moyPrasadStrictLieIdeal gSub hlie v r hr s ↔
      (u : currentAlgebra R L) ∈ moyPrasadStrictSubmodule gSub v s := Iff.rfl

/-- For `r ≤ s`, the range of `moyPrasadStrictLieIdeal gSub hlie v r hr s` in `currentAlgebra R L`
equals `moyPrasadStrictSubmodule gSub v s`. -/
theorem map_incl_moyPrasadStrictLieIdeal_eq
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ((moyPrasadStrictLieIdeal gSub hlie v r hr s).toSubmodule).map
      (moyPrasadLieSubalgebra gSub hlie v r hr).toSubmodule.subtype =
      moyPrasadStrictSubmodule gSub v s := by
  change ((moyPrasadStrictSubmodule gSub v s).comap
    (moyPrasadSubmodule gSub v r).subtype).map (moyPrasadSubmodule gSub v r).subtype = _
  exact Submodule.map_comap_eq_self (by
    rw [Submodule.range_subtype]
    exact (moyPrasadStrictSubmodule_antitone gSub v hrs).trans
      (moyPrasadStrictSubmodule_le_moyPrasadSubmodule gSub v r))

/-- The Moy--Prasad graded quotient Lie algebra $\mathfrak{k}_{v, r} / \mathfrak{k}_{v, r+}$ at
depth `0 ≤ r`. -/
abbrev MoyPrasadQuotient (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :=
  moyPrasadLieSubalgebra gSub hlie v r hr ⧸ moyPrasadStrictLieIdeal gSub hlie v r hr r

/-- Canonical quotient Lie algebra homomorphism onto `MoyPrasadQuotient`. -/
def moyPrasadQuotientMk (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    moyPrasadLieSubalgebra gSub hlie v r hr →ₗ⁅R⁆ MoyPrasadQuotient gSub hlie v r hr :=
  (moyPrasadStrictLieIdeal gSub hlie v r hr r).mkQ

/-- Explicit formula for `moyPrasadQuotientMk`. -/
theorem moyPrasadQuotientMk_def
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    moyPrasadQuotientMk gSub hlie v r hr =
      (moyPrasadStrictLieIdeal gSub hlie v r hr r).mkQ := rfl

/-- `moyPrasadQuotientMk` is surjective. -/
theorem moyPrasadQuotientMk_surjective
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    Function.Surjective (moyPrasadQuotientMk gSub hlie v r hr) :=
  (moyPrasadStrictLieIdeal gSub hlie v r hr r).surjective_mkQ

@[simp, grind =]
theorem moyPrasadQuotientMk_eq_zero_iff
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) (u : moyPrasadLieSubalgebra gSub hlie v r hr) :
    moyPrasadQuotientMk gSub hlie v r hr u = 0 ↔
      (u : currentAlgebra R L) ∈ moyPrasadStrictSubmodule gSub v r :=
  (moyPrasadStrictLieIdeal gSub hlie v r hr r).mkQ_eq_zero

/-- For strictly positive depth `0 < r`, `MoyPrasadQuotient gSub hlie v r hr` is abelian. -/
theorem isLieAbelian_moyPrasadQuotient_of_pos
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) {r : ℝ} (hr : 0 ≤ r) (hr_pos : 0 < r) :
    IsLieAbelian (MoyPrasadQuotient gSub hlie v r hr) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | _ u =>
  induction y using Submodule.Quotient.induction_on with | _ w =>
  change (moyPrasadStrictLieIdeal gSub hlie v r hr r).mkQ ⁅u, w⁆ = 0
  rw [LieIdeal.mkQ_eq_zero, mem_moyPrasadStrictLieIdeal]
  exact moyPrasadSubmodule_le_moyPrasadStrictSubmodule_of_lt gSub v
    (by linarith : r < r + r) (lie_mem_moyPrasadSubmodule hlie u.2 w.2)

/-- Bilinear `R`-linear action map of the depth-zero Moy--Prasad quotient on depth-`r` quotients. -/
def moyPrasadZeroActMap
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    MoyPrasadQuotient gSub hlie v 0 le_rfl →ₗ[R]
      (MoyPrasadQuotient gSub hlie v r hr →ₗ[R] MoyPrasadQuotient gSub hlie v r hr) :=
  (moyPrasadStrictLieIdeal gSub hlie v 0 le_rfl 0).toSubmodule.liftQ
    { toFun := fun u ↦ (moyPrasadStrictLieIdeal gSub hlie v r hr r).toSubmodule.liftQ
        { toFun := fun w ↦ moyPrasadQuotientMk gSub hlie v r hr
            ⟨⁅(u : currentAlgebra R L), (w : currentAlgebra R L)⁆,
              lie_mem_moyPrasadSubmodule_of_mem_zero hlie u.2 w.2⟩
          map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; ext; exact lie_add _ _ _
          map_smul' := fun c _ ↦ by rw [← map_smul]; congr 1; ext; exact lie_smul c _ _ }
        (fun _ hw ↦ (moyPrasadQuotientMk_eq_zero_iff gSub hlie v r hr _).mpr
          (lie_mem_moyPrasadStrictSubmodule_of_mem_zero hlie u.2 hw))
      map_add' := fun _ _ ↦ LinearMap.ext fun z ↦ by
        induction z using Submodule.Quotient.induction_on with | _ w =>
        change moyPrasadQuotientMk gSub hlie v r hr _ =
          moyPrasadQuotientMk gSub hlie v r hr _ + moyPrasadQuotientMk gSub hlie v r hr _
        rw [← map_add]; congr 1; ext; exact add_lie _ _ _
      map_smul' := fun c _ ↦ LinearMap.ext fun z ↦ by
        induction z using Submodule.Quotient.induction_on with | _ w =>
        change moyPrasadQuotientMk gSub hlie v r hr _ = c • moyPrasadQuotientMk gSub hlie v r hr _
        rw [← map_smul]; congr 1; ext; exact smul_lie c _ _ }
    (fun _ hu ↦ LinearMap.ext fun z ↦ by
      induction z using Submodule.Quotient.induction_on with | _ w =>
      exact (moyPrasadQuotientMk_eq_zero_iff gSub hlie v r hr _).mpr
        (lie_mem_moyPrasadStrictSubmodule_of_mem_strict_zero hlie hu w.2))

/-- Induced `LieRingModule` action of `MoyPrasadQuotient gSub hlie v 0 le_rfl` on
`MoyPrasadQuotient gSub hlie v r hr`. -/
instance instLieRingModuleMoyPrasadQuotient
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    LieRingModule (MoyPrasadQuotient gSub hlie v 0 le_rfl)
      (MoyPrasadQuotient gSub hlie v r hr) where
  bracket x y := moyPrasadZeroActMap gSub hlie v r hr x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  leibniz_lie x y z := by
    induction x using Submodule.Quotient.induction_on with | _ u₁ =>
    induction y using Submodule.Quotient.induction_on with | _ u₂ =>
    induction z using Submodule.Quotient.induction_on with | _ w =>
    change moyPrasadQuotientMk gSub hlie v r hr _ =
      moyPrasadQuotientMk gSub hlie v r hr _ + moyPrasadQuotientMk gSub hlie v r hr _
    rw [← map_add]; congr 1; ext; exact leibniz_lie _ _ _

/-- Induced `R`-`LieModule` action of `MoyPrasadQuotient gSub hlie v 0 le_rfl` on
`MoyPrasadQuotient gSub hlie v r hr`. -/
instance instLieModuleMoyPrasadQuotient
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r) :
    LieModule R (MoyPrasadQuotient gSub hlie v 0 le_rfl)
      (MoyPrasadQuotient gSub hlie v r hr) where
  smul_lie c x y := (moyPrasadZeroActMap gSub hlie v r hr).map_smul₂ c x y
  lie_smul c x y := (moyPrasadZeroActMap gSub hlie v r hr x).map_smul c y

@[simp]
theorem moyPrasadQuotientMk_lie_action
    (hlie : ∀ α β : W, ∀ x ∈ gSub α, ∀ y ∈ gSub β, ⁅x, y⁆ ∈ gSub (α + β))
    (v : W →+ ℝ) (r : ℝ) (hr : 0 ≤ r)
    (u : moyPrasadLieSubalgebra gSub hlie v 0 le_rfl)
    (w : moyPrasadLieSubalgebra gSub hlie v r hr) :
    ⁅moyPrasadQuotientMk gSub hlie v 0 le_rfl u, moyPrasadQuotientMk gSub hlie v r hr w⁆ =
      moyPrasadQuotientMk gSub hlie v r hr
        ⟨⁅(u : currentAlgebra R L), (w : currentAlgebra R L)⁆,
          lie_mem_moyPrasadSubmodule_of_mem_zero hlie u.2 w.2⟩ := rfl

end MoyPrasadLie

/-! ### 3. Locally finite jump set and small-perturbation theorems -/

section MoyPrasadPerturbation

variable {R L W : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommMonoid W]
variable {gSub : W → Submodule R L}

/-- The Moy--Prasad jump set `{r | ∃ α ∈ S, ∃ n : ℤ, v α + n = r}` associated to `v : W →+ ℝ`
and a finite active weight set `S : Finset W`. -/
def moyPrasadJumpSet (v : W →+ ℝ) (S : Finset W) : Set ℝ :=
  {r | ∃ α ∈ S, ∃ n : ℤ, v α + (n : ℝ) = r}

/-- Explicit set-builder formula for `moyPrasadJumpSet`. -/
theorem moyPrasadJumpSet_def (v : W →+ ℝ) (S : Finset W) :
    moyPrasadJumpSet v S = {r | ∃ α ∈ S, ∃ n : ℤ, v α + (n : ℝ) = r} := rfl

@[simp, grind =]
theorem mem_moyPrasadJumpSet {v : W →+ ℝ} {S : Finset W} {r : ℝ} :
    r ∈ moyPrasadJumpSet v S ↔ ∃ α ∈ S, ∃ n : ℤ, v α + (n : ℝ) = r := Iff.rfl

/-- Every bounded closed interval `[a, b]` intersects `moyPrasadJumpSet v S` in a finite set. -/
theorem finite_moyPrasadJumpSet_inter_Icc (v : W →+ ℝ) (S : Finset W) (a b : ℝ) :
    (moyPrasadJumpSet v S ∩ Set.Icc a b).Finite := by
  refine (S.finite_toSet.biUnion fun α _ ↦
    (Set.finite_Icc ⌈a - v α⌉ ⌊b - v α⌋).image (fun n : ℤ ↦ v α + (n : ℝ))).subset ?_
  rintro r ⟨⟨α, hα, n, rfl⟩, hab⟩
  exact Set.mem_biUnion hα ⟨n, ⟨Int.ceil_le.mpr (by linarith [hab.1]),
    Int.le_floor.mpr (by linarith [hab.2])⟩, rfl⟩

/-- Linear apartment perturbation `α ↦ v α + ε * ρ α` along `ρ : W →+ ℝ`. -/
def perturbWeight (v ρ : W →+ ℝ) (ε : ℝ) : W →+ ℝ := v + ε • ρ

/-- Explicit formula for `perturbWeight`. -/
theorem perturbWeight_def (v ρ : W →+ ℝ) (ε : ℝ) : perturbWeight v ρ ε = v + ε • ρ := rfl

@[simp, grind =]
theorem perturbWeight_apply (v ρ : W →+ ℝ) (ε : ℝ) (α : W) :
    perturbWeight v ρ ε α = v α + ε * ρ α := rfl

/-- Under finite active weight support `S`, for every `r : ℝ` there exists `ε₀ > 0` such that
`moyPrasadSubmodule gSub v r = moyPrasadStrictSubmodule gSub v (r - ε)` whenever `0 < ε < ε₀`. -/
theorem exists_moyPrasadSubmodule_eq_strict_sub (v : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      moyPrasadSubmodule gSub v r = moyPrasadStrictSubmodule gSub v (r - ε) := by
  obtain ⟨ε₀, hε₀, hlt⟩ := exists_pos_forall_lt_of_finset S
    (fun α ↦ (r - v α) - ((⌈r - v α⌉ : ℝ) - 1)) fun α _ ↦ by
      linarith [Int.ceil_lt_add_one (r - v α)]
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ le_antisymm
    (moyPrasadSubmodule_le_moyPrasadStrictSubmodule_of_lt gSub v (by linarith))
    (Submodule.span_le.mpr ?_)⟩
  rintro _ ⟨α, f, x, hx, hf, rfl⟩
  by_cases hα : α ∈ S
  · have hbound := hlt ε hε_pos hε_lt α hα
    have hfl : ⌈r - v α⌉ - 1 ≤ ⌊(r - ε) - v α⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact tmul_mem_moyPrasadSubmodule hx ((WithTop.coe_le_coe.mpr (by omega)).trans hf)
  · rw [hS α hα, Submodule.mem_bot] at hx; simp [hx]

/-- Under finite active weight support `S`, for every `r : ℝ` there exists `ε₀ > 0` such that
`moyPrasadStrictSubmodule gSub v r = moyPrasadSubmodule gSub v (r + ε)` whenever `0 < ε < ε₀`. -/
theorem exists_moyPrasadStrictSubmodule_eq_add (v : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      moyPrasadStrictSubmodule gSub v r = moyPrasadSubmodule gSub v (r + ε) := by
  obtain ⟨ε₀, hε₀, hlt⟩ := exists_pos_forall_lt_of_finset S
    (fun α ↦ ((⌊r - v α⌋ : ℝ) + 1) - (r - v α)) fun α _ ↦ by
      linarith [Int.lt_floor_add_one (r - v α)]
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ le_antisymm (Submodule.span_le.mpr ?_)
    (moyPrasadSubmodule_le_moyPrasadStrictSubmodule_of_lt gSub v (by linarith))⟩
  rintro _ ⟨α, f, x, hx, hf, rfl⟩
  by_cases hα : α ∈ S
  · have hbound := hlt ε hε_pos hε_lt α hα
    have hle : ⌈(r + ε) - v α⌉ ≤ ⌊r - v α⌋ + 1 := Int.ceil_le.mpr (by push_cast; linarith)
    exact tmul_mem_moyPrasadSubmodule hx ((WithTop.coe_le_coe.mpr hle).trans hf)
  · rw [hS α hα, Submodule.mem_bot] at hx; simp [hx]

/-- Joint small-perturbation identities for `moyPrasadSubmodule` and `moyPrasadStrictSubmodule`
under finite active weight support `S`. -/
theorem exists_moyPrasadSubmodule_and_strict_eq_perturb (v : W →+ ℝ) {S : Finset W}
    (hS : ∀ α ∉ S, gSub α = ⊥) (r : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      moyPrasadSubmodule gSub v r = moyPrasadStrictSubmodule gSub v (r - ε) ∧
        moyPrasadStrictSubmodule gSub v r = moyPrasadSubmodule gSub v (r + ε) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_moyPrasadSubmodule_eq_strict_sub v hS r
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_moyPrasadStrictSubmodule_eq_add v hS r
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hpos hlt ↦
    ⟨h₁ ε hpos (hlt.trans_le (min_le_left _ _)), h₂ ε hpos (hlt.trans_le (min_le_right _ _))⟩⟩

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

/-- Depth-zero Iwahori perturbation identity: under `DirectSum.IsInternal gSub` and finite active
weight support `S`, for all sufficiently small `ε > 0`,
`moyPrasadStrictSubmodule gSub (perturbWeight v ρ ε) 0` equals `moyPrasadStrictSubmodule gSub v 0 ⊔
(moyPrasadSubmodule gSub v 0 ⊓ posWeightCurrentSubmodule gSub ρ)`. -/
theorem exists_moyPrasadStrictSubmodule_perturbWeight_zero_eq [DecidableEq W]
    (hg : DirectSum.IsInternal gSub) (v ρ : W →+ ℝ) {S : Finset W} (hS : ∀ α ∉ S, gSub α = ⊥) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      moyPrasadStrictSubmodule gSub (perturbWeight v ρ ε) 0 =
        moyPrasadStrictSubmodule gSub v 0 ⊔
          (moyPrasadSubmodule gSub v 0 ⊓ posWeightCurrentSubmodule gSub ρ) := by
  obtain ⟨ε₀, hε₀, hrad⟩ := exists_cocharacter_radius v ρ 0 S
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ ?_)⟩
  · rintro _ ⟨α, f, x, hx, hf, rfl⟩
    by_cases hα : α ∈ S
    · have hprod := hrad ε hε_pos hε_lt α hα
      have hmul_upper : ε * ρ α ≤ ε * |ρ α| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      by_cases hρ : 0 < ρ α
      · refine Submodule.mem_sup_right ⟨?_, tmul_mem_posWeightCurrentSubmodule hρ f hx⟩
        have h₂ := hprod.trans_le (min_le_right _ _)
        have hfl : ⌈0 - v α⌉ - 1 ≤ ⌊0 - perturbWeight v ρ ε α⌋ := by
          rw [Int.le_floor, perturbWeight_apply]; push_cast; linarith
        exact tmul_mem_moyPrasadSubmodule hx ((WithTop.coe_le_coe.mpr (by omega)).trans hf)
      · refine Submodule.mem_sup_left ?_
        have hnp := mul_nonpos_of_nonneg_of_nonpos hε_pos.le (not_lt.mp hρ)
        have hfl : ⌊0 - v α⌋ ≤ ⌊0 - perturbWeight v ρ ε α⌋ := by
          rw [perturbWeight_apply]; exact Int.floor_mono (by linarith)
        exact tmul_mem_moyPrasadStrictSubmodule hx ((WithTop.coe_le_coe.mpr (by omega)).trans hf)
    · rw [hS α hα, Submodule.mem_bot] at hx; simp [hx]
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨α, f, x, hx, hf, rfl⟩
    by_cases hα : α ∈ S
    · have hprod := (hrad ε hε_pos hε_lt α hα).trans_le (min_le_left _ _)
      have hneg : -(ε * |ρ α|) ≤ ε * ρ α := by
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le (ρ α)) hε_pos.le]
      have hle : ⌊0 - perturbWeight v ρ ε α⌋ + 1 ≤ ⌊0 - v α⌋ + 1 := by
        rw [floor_sub_add_one_le_iff, perturbWeight_apply]; push_cast; linarith
      exact tmul_mem_moyPrasadStrictSubmodule hx ((WithTop.coe_le_coe.mpr hle).trans hf)
    · rw [hS α hα, Submodule.mem_bot] at hx; simp [hx]
  · rintro u ⟨hu₀, hupos⟩; rw [mem_moyPrasadStrictSubmodule_iff_internalProjection_coeff hg]
    intro n α hle; by_cases hρ : 0 < ρ α
    · refine internalProjection_coeff_eq_zero_of_mem_moyPrasadSubmodule hg hu₀ ?_
      rw [perturbWeight_apply] at hle; linarith [mul_pos hε_pos hρ]
    · exact internalProjection_eq_zero_of_mem_biSup hg
        (coeff_mem_biSup_of_mem_posWeightCurrentSubmodule hupos n) hρ

end MoyPrasadPerturbation

end TauCeti.CurrentAlgebra
