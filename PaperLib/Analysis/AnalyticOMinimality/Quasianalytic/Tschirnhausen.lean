/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.ToricCover

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Local Monomialization Combinators and Tschirnhausen Shifts

Develops the `HasLocalMonomialization` interface and combinators (unit scaling, pullback along
covering maps, zero-fiber recentering, simultaneous monomialization from single-function
monomialization), the affine-in-last-variable iterated partial-derivative identity, and the
Tschirnhausen shift eliminating the `(d - 1)`-st fiber coefficient via `IsQuasianalyticClass.ift`.

## Main declarations

* `Real.IsQuasianalyticClass.HasLocalMonomialization`: zero-free local monomialization predicate
  at `0` for nonzero functions in `C m`.
* `Real.IsQuasianalyticClass.hasLocalMonomialization_of_monomial_mul_ne_zero`,
  `Real.IsQuasianalyticClass.hasLocalMonomialization_mul_unit`,
  `Real.IsQuasianalyticClass.hasLocalMonomialization_of_finite_union`,
  `Real.IsQuasianalyticClass.hasLocalMonomialization_of_fiber_zero_init`,
  `Real.IsQuasianalyticClass.localMonomialization_fin_of_single`: combinators for local
  monomialization.
* `Real.IsQuasianalyticClass.iterate_partialDeriv_last_snoc`,
  `Real.IsQuasianalyticClass.iterate_partialDeriv_last_affine`: iterated last-coordinate
  derivatives along fibers and affine substitutions.
* `Real.IsQuasianalyticClass.tschirnhausen_shift`: elimination of the `(d - 1)`-st fiber
  coefficient via the implicit function theorem.

## Source correspondence

Corresponds to the local monomialization combinators and Tschirnhausen shift of
Rolin–Speissegger–Wilkie (2003), *J. Amer. Math. Soc.* 16(4), Section 2.
-/

@[expose] public section

namespace Real

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-! ### 1. Local monomialization predicate and combinators -/

/-- A function `f : (Fin m → ℝ) → ℝ` admits a **local monomialization** at `0` in `C` if there
exist `δ > 0` and finitely many quasianalytic cube maps `Φ r` covering `Metric.ball 0 δ` such
that on every chart, `f (Φ r x) = (∏ i, x_i^{α r i}) * u r x` on `Real.unitCube m` with
`u r ∈ C m` nonvanishing on `Real.unitCube m`. -/
def HasLocalMonomialization (C : FunctionFamily) {m : ℕ} (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ (R : ℕ) (δ : ℝ) (Φ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
    (α : Fin R → (Fin m →₀ ℕ)) (u : Fin R → (Fin m → ℝ) → ℝ),
    0 < δ ∧
    (∀ r, IsQuasianalyticMap C (Φ r)) ∧
    Metric.ball (0 : Fin m → ℝ) δ ⊆ ⋃ r : Fin R, Φ r '' Real.unitCube m ∧
    (∀ r, u r ∈ C m) ∧
    (∀ r, ∀ x ∈ Real.unitCube m, u r x ≠ 0) ∧
    (∀ r, ∀ x ∈ Real.unitCube m, f (Φ r x) = (∏ i : Fin m, (x i) ^ (α r i)) * u r x)

@[simp] theorem hasLocalMonomialization_iff (C : FunctionFamily) {m : ℕ}
    (f : (Fin m → ℝ) → ℝ) :
    HasLocalMonomialization C f ↔
      ∃ (R : ℕ) (δ : ℝ) (Φ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
        (α : Fin R → (Fin m →₀ ℕ)) (u : Fin R → (Fin m → ℝ) → ℝ),
        0 < δ ∧
        (∀ r, IsQuasianalyticMap C (Φ r)) ∧
        Metric.ball (0 : Fin m → ℝ) δ ⊆ ⋃ r : Fin R, Φ r '' Real.unitCube m ∧
        (∀ r, u r ∈ C m) ∧
        (∀ r, ∀ x ∈ Real.unitCube m, u r x ≠ 0) ∧
        (∀ r, ∀ x ∈ Real.unitCube m,
          f (Φ r x) = (∏ i : Fin m, (x i) ^ (α r i)) * u r x) :=
  Iff.rfl

/-- Local monomialization depends only on the values of `f` on `Real.unitCube m`. -/
theorem hasLocalMonomialization_of_eqOn {m : ℕ} {f₁ f₂ : (Fin m → ℝ) → ℝ}
    (heq : ∀ x ∈ Real.unitCube m, f₁ x = f₂ x) (h₁ : HasLocalMonomialization C f₁) :
    HasLocalMonomialization C f₂ := by
  obtain ⟨R, δ, Φ, α, u, hδ, hΦ, hcov, hu, hu_ne, hmon⟩ := h₁
  refine ⟨R, δ, Φ, α, u, hδ, hΦ, hcov, hu, hu_ne, fun r x hx ↦ ?_⟩
  rw [← heq (Φ r x) ((hΦ r).2 x hx), hmon r x hx]

/-- Multiplying by a function `u ∈ C m` nonvanishing on `Real.unitCube m` preserves
`HasLocalMonomialization`. -/
theorem hasLocalMonomialization_mul_unit (hC : IsQuasianalyticClass C) {m : ℕ}
    {f u : (Fin m → ℝ) → ℝ} (hf : HasLocalMonomialization C f) (hu : u ∈ C m)
    (hu_ne : ∀ x ∈ Real.unitCube m, u x ≠ 0) :
    HasLocalMonomialization C (fun x ↦ f x * u x) := by
  obtain ⟨R, δ, Φ, α, v, hδ, hΦ, hcov, hv, hv_ne, hmon⟩ := hf
  refine ⟨R, δ, Φ, α, fun r x ↦ v r x * u (Φ r x), hδ, hΦ, hcov,
    fun r ↦ hC.mul (hv r) ((hΦ r).pullback hC hu),
    fun r x hx ↦ mul_ne_zero (hv_ne r x hx) (hu_ne (Φ r x) ((hΦ r).2 x hx)),
    fun r x hx ↦ ?_⟩
  dsimp only
  rw [hmon r x hx, mul_assoc]

/-- Base case: if `f x = (∏ i, x_i^{β i}) * g x` on `Real.unitCube m` with `g ∈ C m` and
`g 0 ≠ 0`, then `f` admits a one-chart scaling local monomialization at `0`. -/
theorem hasLocalMonomialization_of_monomial_mul_ne_zero (hC : IsQuasianalyticClass C) {m : ℕ}
    {f g : (Fin m → ℝ) → ℝ} (β : Fin m →₀ ℕ) (hg : g ∈ C m) (hg0 : g 0 ≠ 0)
    (heq : ∀ x ∈ Real.unitCube m, f x = (∏ i : Fin m, (x i) ^ (β i)) * g x) :
    HasLocalMonomialization C f := by
  obtain ⟨U, hU, hsub, hcd⟩ := hC.smooth hg
  have hcont : ContinuousAt g 0 :=
    hcd.continuousOn.continuousAt (hU.mem_nhds (hsub (zero_mem_unitCube m)))
  obtain ⟨ρ, hρ_pos, hρ_ne⟩ := Metric.eventually_nhds_iff_ball.mp (hcont.eventually_ne hg0)
  let ε : ℝ := min 1 (ρ / 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos hρ_pos)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_ltρ : ε < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
  have hε_abs : |ε| ≤ 1 := by rwa [abs_of_pos hε_pos]
  let Φ : Fin 1 → (Fin m → ℝ) → (Fin m → ℝ) := fun _ x i ↦ ε * x i
  have hΦ_map : ∀ r, IsQuasianalyticMap C (Φ r) := fun _ ↦
    ⟨fun i ↦ hC.smul ε (hC.proj i), fun x hx ↦ by
      rw [Real.mem_unitCube_iff]
      intro i
      have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
      refine abs_le.mp ?_
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [abs_nonneg (x i)]⟩
  have hcov : Metric.ball (0 : Fin m → ℝ) ε ⊆ ⋃ r : Fin 1, Φ r '' Real.unitCube m := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    refine Set.mem_iUnion.mpr ⟨0, fun i ↦ ε⁻¹ * x i, ?_, ?_⟩
    · rw [Real.mem_unitCube_iff]
      intro i
      refine abs_le.mp ?_
      rw [abs_mul, abs_inv, abs_of_pos hε_pos]
      have hxi : |x i| < ε := by
        rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_le_pi_norm x i) hx
      have hmul := mul_lt_mul_of_pos_left hxi (inv_pos.mpr hε_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hε_pos)] at hmul
      exact le_of_lt hmul
    · ext i
      dsimp only [Φ]
      rw [mul_inv_cancel_left₀ (ne_of_gt hε_pos)]
  let u : Fin 1 → (Fin m → ℝ) → ℝ :=
    fun _ x ↦ ε ^ (∑ i : Fin m, β i) * g (fun i ↦ ε * x i)
  refine ⟨1, ε, Φ, fun _ ↦ β, u, hε_pos, hΦ_map, hcov,
    fun _ ↦ hC.smul _ (hC.comp_scale hg hε_abs), fun _ x hx ↦ ?_, fun _ x hx ↦ ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ (ne_of_gt hε_pos)) (hρ_ne (fun i ↦ ε * x i) ?_)
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ hε_ltρ
    rw [pi_norm_le_iff_of_nonneg (le_of_lt hε_pos)]
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
    nlinarith [abs_nonneg (x i)]
  · rw [heq (Φ 0 x) ((hΦ_map 0).2 x hx)]
    dsimp only [Φ, u]
    have hprod : (∏ i : Fin m, (ε * x i) ^ (β i)) =
        (∏ i : Fin m, (x i) ^ (β i)) * ε ^ (∑ i : Fin m, β i) := by
      rw [← Finset.prod_pow_eq_pow_sum, mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ mul_pow ε (x i) (β i)
    rw [hprod, mul_assoc]

/-- Combining finitely many quasianalytic charts whose ball-images cover a ball around `0`. -/
theorem hasLocalMonomialization_of_finite_union (hC : IsQuasianalyticClass C) {m R : ℕ}
    {f : (Fin m → ℝ) → ℝ} (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
    (hψ : ∀ r, IsQuasianalyticMap C (ψ r))
    (δ : Fin R → ℝ)
    (hmon : ∀ r, ∃ (S : ℕ) (Φ : Fin S → (Fin m → ℝ) → (Fin m → ℝ))
      (α : Fin S → (Fin m →₀ ℕ)) (u : Fin S → (Fin m → ℝ) → ℝ),
      (∀ l, IsQuasianalyticMap C (Φ l)) ∧
      Metric.ball (0 : Fin m → ℝ) (δ r) ⊆ ⋃ l : Fin S, Φ l '' Real.unitCube m ∧
      (∀ l, u l ∈ C m) ∧
      (∀ l, ∀ x ∈ Real.unitCube m, u l x ≠ 0) ∧
      (∀ l, ∀ x ∈ Real.unitCube m,
        f (ψ r (Φ l x)) = (∏ i : Fin m, (x i) ^ (α l i)) * u l x))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Metric.ball (0 : Fin m → ℝ) ρ ⊆ ⋃ r : Fin R, ψ r '' Metric.ball 0 (δ r)) :
    HasLocalMonomialization C f := by
  classical
  choose S Φ α u hΦ hcovS hu hu_ne hmonS using hmon
  let e : Fin (Fintype.card (Σ r : Fin R, Fin (S r))) ≃ Σ r : Fin R, Fin (S r) :=
    (Fintype.equivFin (Σ r : Fin R, Fin (S r))).symm
  refine ⟨Fintype.card (Σ r : Fin R, Fin (S r)), ρ,
    fun t x ↦ ψ (e t).1 (Φ (e t).1 (e t).2 x),
    fun t ↦ α (e t).1 (e t).2,
    fun t ↦ u (e t).1 (e t).2,
    hρ,
    fun t ↦ (hψ (e t).1).comp hC (hΦ (e t).1 (e t).2),
    fun x hx ↦ ?_,
    fun t ↦ hu (e t).1 (e t).2,
    fun t y hy ↦ hu_ne (e t).1 (e t).2 y hy,
    fun t y hy ↦ hmonS (e t).1 (e t).2 y hy⟩
  rcases Set.mem_iUnion.mp (hcov hx) with ⟨r, w, hw, hwx⟩
  rcases Set.mem_iUnion.mp (hcovS r hw) with ⟨l, y, hy, hyl⟩
  refine Set.mem_iUnion.mpr ⟨e.symm ⟨r, l⟩, y, hy, ?_⟩
  dsimp only
  generalize h : e (e.symm ⟨r, l⟩) = p
  rw [e.apply_symm_apply] at h
  subst h
  rw [hyl, hwx]

/-- Single-chart pullback of `HasLocalMonomialization` through a map `T` whose image of every
ball around `0` contains a ball around `0`. -/
theorem hasLocalMonomialization_of_comp_ball (hC : IsQuasianalyticClass C) {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} {T : (Fin m → ℝ) → (Fin m → ℝ)} (hT : IsQuasianalyticMap C T)
    (hT_cov : ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      Metric.ball (0 : Fin m → ℝ) ρ ⊆ T '' Metric.ball 0 δ)
    (hmon : HasLocalMonomialization C (fun w ↦ f (T w))) :
    HasLocalMonomialization C f := by
  obtain ⟨S, δ, Φ, α, u, hδ, hΦ, hcovS, hu, hu_ne, hmonS⟩ := hmon
  obtain ⟨ρ, hρ, hTρ⟩ := hT_cov δ hδ
  refine hasLocalMonomialization_of_finite_union hC (R := 1) (fun _ ↦ T) (fun _ ↦ hT)
    (fun _ ↦ δ) (fun _ ↦ ⟨S, Φ, α, u, hΦ, hcovS, hu, hu_ne, hmonS⟩) hρ ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨0, hTρ hx⟩

/-- Zero-fiber recentering on the first `m` coordinates of `Fin (m + 1) → ℝ`: given a finite
family of quasianalytic maps `ψ r` on `Fin m → ℝ` covering `Metric.ball 0 δ₀`, if at every `r`
and every zero-fiber point `a ∈ Real.unitCube m` with `ψ r a = 0` there is a translate-scale
`ε > 0` such that `w ↦ f (Fin.snoc (ψ r (a + ε • Fin.init w)) (w (Fin.last m)))` admits a local
monomialization, then `f` admits a local monomialization at `0`. -/
theorem hasLocalMonomialization_of_fiber_zero_init (hC : IsQuasianalyticClass C) {m R : ℕ}
    {f : (Fin (m + 1) → ℝ) → ℝ}
    (ψ : Fin R → (Fin m → ℝ) → (Fin m → ℝ)) (hψ : ∀ r, IsQuasianalyticMap C (ψ r))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcov : Metric.ball (0 : Fin m → ℝ) δ₀ ⊆ ⋃ r : Fin R, ψ r '' Real.unitCube m)
    (hfib : ∀ (r : Fin R) (a : Fin m → ℝ) (_ha : a ∈ Real.unitCube m) (_h0 : ψ r a = 0),
      ∃ ε : ℝ, 0 < ε ∧ IsQuasianalyticMap C (fun w ↦ ψ r (a + ε • w)) ∧
        HasLocalMonomialization C (fun w : Fin (m + 1) → ℝ ↦
          f (Fin.snoc (ψ r (a + ε • Fin.init w)) (w (Fin.last m))))) :
    HasLocalMonomialization C f := by
  classical
  choose ε hε_pos hε_map hε_mon using hfib
  choose S δ Φ α u hδ_pos hΦ hcovS hu hu_ne hmonS using hε_mon
  obtain ⟨F, ρm, hρm_pos, hF_cov⟩ := exists_finite_fiber_zero_cover ψ
    (fun r ↦ (hψ r).continuousOn hC) hδ₀ hcov ε δ hε_pos hδ_pos
  let e : Fin F.card ≃ {p // p ∈ F} := F.equivFin.symm
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρm ∧
      ∀ t : Fin F.card, ρ ≤ δ (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2 := by
    by_cases hcard : F.card = 0
    · refine ⟨ρm, hρm_pos, le_rfl, fun t ↦ absurd t.isLt (by omega)⟩
    · have hne : (Finset.univ : Finset (Fin F.card)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hcard⟩, Finset.mem_univ _⟩
      let dmin := Finset.univ.inf' hne
        (fun t : Fin F.card ↦ δ (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2)
      have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun t _ ↦
        hδ_pos (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2
      refine ⟨min ρm dmin, lt_min hρm_pos hdmin_pos, min_le_left _ _, fun t ↦
        le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ t))⟩
  obtain ⟨ρ, hρ_pos, hρ_le_m, hρ_le_d⟩ := hρ_ex
  let Ψ : Fin F.card → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun t w ↦
    Fin.snoc (ψ (e t).1.1 ((e t).1.2.1 +
      ε (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2 • Fin.init w)) (w (Fin.last m))
  have hΨ_map : ∀ t, IsQuasianalyticMap C (Ψ t) := fun t ↦ by
    have hinit := hε_map (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [Ψ] using hC.proj (Fin.last m)
      · simpa [Ψ, Fin.init_def, Function.comp_def] using hC.comp_coord (hinit.1 i) Fin.castSucc
    · intro w hw
      rw [Real.mem_unitCube_iff]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [Ψ] using Real.mem_unitCube_iff.mp hw (Fin.last m)
      · simp only [Ψ, Fin.snoc_castSucc]
        have hw_init : Fin.init w ∈ Real.unitCube m :=
          Real.mem_unitCube_iff.mpr fun k ↦ Real.mem_unitCube_iff.mp hw k.castSucc
        exact Real.mem_unitCube_iff.mp (hinit.2 _ hw_init) i
  refine hasLocalMonomialization_of_finite_union hC Ψ hΨ_map
    (fun t ↦ δ (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2)
    (fun t ↦ ⟨S (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2,
      Φ (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2,
      α (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2,
      u (e t).1.1 (e t).1.2.1 (e t).1.2.2.1 (e t).1.2.2.2,
      hΦ _ _ _ _, hcovS _ _ _ _, hu _ _ _ _, hu_ne _ _ _ _, hmonS _ _ _ _⟩)
    hρ_pos (fun z hz ↦ ?_)
  have hz_norm : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hinit_ball : Fin.init z ∈ Metric.ball (0 : Fin m → ℝ) ρm := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hz_norm hρ_le_m)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro i
    exact norm_le_pi_norm z i.castSucc
  obtain ⟨p, hpF, w₀, hw₀_ball, hw₀_eq⟩ := hF_cov (Fin.init z) hinit_ball
  let t : Fin F.card := e.symm ⟨p, hpF⟩
  have het : e t = ⟨p, hpF⟩ := e.apply_symm_apply ⟨p, hpF⟩
  refine Set.mem_iUnion.mpr ⟨t, Fin.snoc w₀ (z (Fin.last m)), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hw₀_ball ⊢
    rw [het]
    have hδp : 0 < δ p.1 p.2.1 p.2.2.1 p.2.2.2 := hδ_pos p.1 p.2.1 p.2.2.1 p.2.2.2
    rw [pi_norm_lt_iff hδp]
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      have hlast : ‖z (Fin.last m)‖ < ρ :=
        lt_of_le_of_lt (norm_le_pi_norm z (Fin.last m)) hz_norm
      have hρt := hρ_le_d t
      rw [het] at hρt
      exact lt_of_lt_of_le hlast hρt
    · simp only [Fin.snoc_castSucc]
      exact lt_of_le_of_lt (norm_le_pi_norm w₀ i) hw₀_ball
  · dsimp only [Ψ]
    rw [het, Fin.init_snoc, Fin.snoc_last, hw₀_eq, Fin.snoc_init_self]

/-- **Simultaneous local monomialization from single-function local monomialization.**
Given single-function `HasLocalMonomialization` on `Fin m`, any finite family of nonzero
functions `f : Fin s → (Fin m → ℝ) → ℝ` in `C m` is simultaneously locally monomialized at `0`
by monomializing their product `∏ k, f k` and invoking `factor_fin_prod_monomial`. -/
theorem localMonomialization_fin_of_single (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {m : ℕ}
    (hsingle : ∀ g ∈ C m, (∃ x ∈ Real.unitCube m, g x ≠ 0) → HasLocalMonomialization C g)
    {s : ℕ} (f : Fin s → (Fin m → ℝ) → ℝ) (hf : ∀ k, f k ∈ C m)
    (hne : ∀ k, ∃ x ∈ Real.unitCube m, f k x ≠ 0) :
    ∃ (R : ℕ) (δ : ℝ) (Φ : Fin R → (Fin m → ℝ) → (Fin m → ℝ))
      (γ : Fin R → Fin s → (Fin m →₀ ℕ)) (u : Fin R → Fin s → (Fin m → ℝ) → ℝ),
      0 < δ ∧
      (∀ r, IsQuasianalyticMap C (Φ r)) ∧
      Metric.ball (0 : Fin m → ℝ) δ ⊆ ⋃ r : Fin R, Φ r '' Real.unitCube m ∧
      (∀ r k, u r k ∈ C m) ∧
      (∀ r k, ∀ x ∈ Real.unitCube m, u r k x ≠ 0) ∧
      (∀ r k, ∀ x ∈ Real.unitCube m,
        f k (Φ r x) = (∏ i : Fin m, (x i) ^ (γ r k i)) * u r k x) := by
  let P : (Fin m → ℝ) → ℝ := fun x ↦ ∏ k : Fin s, f k x
  have hP_mem : P ∈ C m := hC.finset_prod Finset.univ (f := f) fun k _ ↦ hf k
  have hP_ne : ∃ x ∈ Real.unitCube m, P x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hTP : Real.formalTaylorAt 0 P = 0 :=
      (hC.formalTaylorAt_zero_eq_zero_iff hP_mem).mpr hall
    have hsmooth : ∀ k : Fin s,
        ∃ U, IsOpen U ∧ Real.unitCube m ⊆ U ∧ ContDiffOn ℝ ⊤ (f k) U :=
      fun k ↦ hC.smooth (hf k)
    choose U hU_open hU_sub hU_cd using hsmooth
    let V : Set (Fin m → ℝ) := ⋂ k : Fin s, U k
    have hV_open : IsOpen V := isOpen_iInter_of_finite hU_open
    have hV_sub : Real.unitCube m ⊆ V := Set.subset_iInter hU_sub
    have hV_cd : ∀ k ∈ (Finset.univ : Finset (Fin s)), ContDiffOn ℝ ⊤ (f k) V := fun k _ ↦
      (hU_cd k).mono (Set.iInter_subset U k)
    have hprod_eq := formalTaylorAt_finset_prod hV_open (hV_sub (zero_mem_unitCube m))
      Finset.univ f hV_cd
    rw [hTP] at hprod_eq
    have hzero : ∏ k : Fin s, Real.formalTaylorAt 0 (f k) = 0 := hprod_eq.symm
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp hzero
    obtain ⟨x, hx, hfx⟩ := hne k
    exact hfx ((hC.formalTaylorAt_zero_eq_zero_iff (hf k)).mp hk0 x hx)
  obtain ⟨R, δ, Φ, α, uP, hδ, hΦ, hcov, huP, huP_ne, hmonP⟩ := hsingle P hP_mem hP_ne
  have hfac : ∀ r : Fin R,
      ∃ (γr : Fin s → (Fin m →₀ ℕ)) (ur : Fin s → (Fin m → ℝ) → ℝ),
        (∀ k, ur k ∈ C m) ∧ (∀ k, ∀ x ∈ Real.unitCube m, ur k x ≠ 0) ∧
        (∀ k, ∀ x ∈ Real.unitCube m,
          f k (Φ r x) = (∏ i : Fin m, (x i) ^ (γr k i)) * ur k x) :=
    fun r ↦ hC.factor_fin_prod_monomial hdiv (fun k x ↦ f k (Φ r x))
      (fun k ↦ (hΦ r).pullback hC (hf k)) (α r) (huP r) (huP_ne r) (hmonP r)
  choose γ u hu hu_ne hmon using hfac
  exact ⟨R, δ, Φ, γ, u, hδ, hΦ, hcov, hu, hu_ne, hmon⟩

/-! ### 2. Affine-in-last-variable derivatives and Tschirnhausen shift -/

/-- Iterated 1D derivative under an affine substitution `t ↦ b + c * t`. -/
theorem iterate_deriv_comp_const_add_mul (φ : ℝ → ℝ) (b c : ℝ) :
    ∀ (k : ℕ) (z : ℝ),
      (deriv^[k] (fun t : ℝ ↦ φ (b + c * t))) z = c ^ k * (deriv^[k] φ) (b + c * z)
  | 0, z => by simp
  | k + 1, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (deriv^[k] fun t : ℝ ↦ φ (b + c * t)) =
        fun t : ℝ ↦ c ^ k * (deriv^[k] φ) (b + c * t) := by
      ext t; exact iterate_deriv_comp_const_add_mul φ b c k t
    rw [hfun, deriv_const_mul_field]
    have hstep : deriv (fun t : ℝ ↦ (deriv^[k] φ) (b + c * t)) z =
        c * deriv (deriv^[k] φ) (b + c * z) := by
      have h1 := deriv_comp_mul_left c (fun s : ℝ ↦ (deriv^[k] φ) (b + s)) z
      simpa [deriv_comp_const_add, smul_eq_mul] using h1
    rw [hstep, pow_succ]
    ring

/-- On any fiber `Fin.snoc x ·`, iterating `Real.partialDeriv (Fin.last m)` coincides with the
1D iterated derivative along the fiber. -/
theorem iterate_partialDeriv_last_snoc {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (x : Fin m → ℝ) :
    ∀ (k : ℕ) (z : ℝ),
      ((Real.partialDeriv (Fin.last m))^[k] F) (Fin.snoc x z) =
        (deriv^[k] (fun t : ℝ ↦ F (Fin.snoc x t))) z
  | 0, z => rfl
  | k + 1, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hupd : (fun t : ℝ ↦ ((Real.partialDeriv (Fin.last m))^[k] F)
        (Function.update (Fin.snoc (α := fun _ ↦ ℝ) x z) (Fin.last m) t)) =
        fun t : ℝ ↦ (deriv^[k] (fun s : ℝ ↦ F (Fin.snoc x s))) t := by
      ext t
      have hsnoc : Function.update (Fin.snoc (α := fun _ ↦ ℝ) x z) (Fin.last m) t =
          Fin.snoc (α := fun _ ↦ ℝ) x t := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp
        · simp
      rw [hsnoc]
      exact iterate_partialDeriv_last_snoc F x k t
    rw [Real.partialDeriv_apply, hupd]
    simp only [Fin.snoc_last]

/-- Iterated last partial derivative under an affine-in-last-variable substitution
`z ↦ Fin.snoc (A (Fin.init z)) (B (Fin.init z) + c * z (Fin.last m))`. -/
theorem iterate_partialDeriv_last_affine {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ)
    (A : (Fin m → ℝ) → (Fin m → ℝ)) (B : (Fin m → ℝ) → ℝ) (c : ℝ) (k : ℕ)
    (x : Fin m → ℝ) (z : ℝ) :
    ((Real.partialDeriv (Fin.last m))^[k]
      (fun w ↦ F (Fin.snoc (A (Fin.init w)) (B (Fin.init w) + c * w (Fin.last m)))))
      (Fin.snoc x z) =
      c ^ k * ((Real.partialDeriv (Fin.last m))^[k] F) (Fin.snoc (A x) (B x + c * z)) := by
  rw [iterate_partialDeriv_last_snoc, iterate_partialDeriv_last_snoc]
  have hfun : (fun t : ℝ ↦ F (Fin.snoc (A (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x t)))
      (B (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x t)) +
        c * (Fin.snoc (α := fun _ ↦ ℝ) x t) (Fin.last m)))) =
      fun t : ℝ ↦ F (Fin.snoc (A x) (B x + c * t)) := by
    ext t; simp
  rw [hfun]
  exact iterate_deriv_comp_const_add_mul (fun s ↦ F (Fin.snoc (A x) s)) (B x) c k z

/-- **Tschirnhausen shift via `hC.ift`.** Given `g ∈ C (m + 1)` with `d ≥ 1`,
`((∂_{last})^{d - 1} g) 0 = 0`, and `((∂_{last})^d g) 0 ≠ 0`, there is a quasianalytic map
`T w = Fin.snoc (s₀ • Fin.init w) (h (Fin.init w) + (1 / 2) * w (Fin.last m))` fixing `0` whose
image of every ball around `0` contains a ball around `0`, such that `g ∘ T` has vanishing
`(d - 1)`-st fiber derivative along `z = 0` and nonvanishing `d`-th last derivative at `0`. -/
theorem tschirnhausen_shift (hC : IsQuasianalyticClass C) {m d : ℕ} (hd : 1 ≤ d)
    {g : (Fin (m + 1) → ℝ) → ℝ} (hg : g ∈ C (m + 1))
    (hsub0 : ((Real.partialDeriv (Fin.last m))^[d - 1] g) 0 = 0)
    (htop : ((Real.partialDeriv (Fin.last m))^[d] g) 0 ≠ 0) :
    ∃ (s₀ : ℝ) (T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)),
      0 < s₀ ∧ s₀ ≤ 1 ∧
      IsQuasianalyticMap C T ∧
      T 0 = 0 ∧
      (∀ w, Fin.init (T w) = s₀ • Fin.init w) ∧
      (∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ),
        Metric.ball (0 : Fin (m + 1) → ℝ) ρ ⊆ T '' Metric.ball 0 δ) ∧
      (∀ x ∈ Real.unitCube m,
        ((Real.partialDeriv (Fin.last m))^[d - 1] (fun w ↦ g (T w))) (Fin.snoc x 0) = 0) ∧
      ((Real.partialDeriv (Fin.last m))^[d] (fun w ↦ g (T w))) 0 ≠ 0 := by
  let F : (Fin (m + 1) → ℝ) → ℝ := (Real.partialDeriv (Fin.last m))^[d - 1] g
  have hF_mem : F ∈ C (m + 1) := hC.iterate_partialDeriv (Fin.last m) (d - 1) hg
  have hF_der : Real.partialDeriv (Fin.last m) F 0 ≠ 0 := by
    have hsucc : (d - 1).succ = d := by omega
    dsimp only [F]
    rw [← Function.iterate_succ_apply' (Real.partialDeriv (Fin.last m)) (d - 1) g, hsucc]
    exact htop
  obtain ⟨r, hr_pos, hr_le1, h, hh_mem, hh0, _, hh_eq⟩ := hC.ift hF_mem hsub0 hF_der
  obtain ⟨Uh, hUh_open, hUh_sub, hUh_cd⟩ := hC.smooth hh_mem
  have hh_cont : ContinuousAt h 0 :=
    hUh_cd.continuousOn.continuousAt (hUh_open.mem_nhds (hUh_sub (zero_mem_unitCube m)))
  obtain ⟨ρh, hρh_pos, hρh_ball⟩ :=
    Metric.continuousAt_iff.mp hh_cont (1 / 2 : ℝ) (by norm_num)
  let s : ℝ := min 1 (ρh / 2)
  have hs_pos : 0 < s := lt_min zero_lt_one (half_pos hρh_pos)
  have hs_le1 : s ≤ 1 := min_le_left _ _
  have hs_lt : s < ρh := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρh_pos)
  have hs_abs : |s| ≤ 1 := by rwa [abs_of_pos hs_pos]
  let h₁ : (Fin m → ℝ) → ℝ := fun x ↦ h (fun i ↦ s * x i)
  have hh₁_mem : h₁ ∈ C m := hC.comp_scale hh_mem hs_abs
  have hh₁_0 : h₁ 0 = 0 := by
    have harg : (fun i : Fin m ↦ s * (0 : Fin m → ℝ) i) = 0 := by ext i; simp
    change h (fun i ↦ s * (0 : Fin m → ℝ) i) = 0
    rw [harg, hh0]
  have hh₁_bd : ∀ x ∈ Real.unitCube m, |h₁ x| ≤ 1 / 2 := fun x hx ↦ by
    have hball : dist (fun i ↦ s * x i) 0 < ρh := by
      rw [dist_zero_right]
      refine lt_of_le_of_lt ?_ hs_lt
      rw [pi_norm_le_iff_of_nonneg (le_of_lt hs_pos)]
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
      have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
      nlinarith [abs_nonneg (x i)]
    have hlt := hρh_ball hball
    rw [hh0, Real.dist_eq, sub_zero] at hlt
    exact le_of_lt hlt
  let s₀ : ℝ := r * s
  have hs₀_pos : 0 < s₀ := mul_pos hr_pos hs_pos
  have hs₀_le1 : s₀ ≤ 1 := by nlinarith
  let T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w ↦
    Fin.snoc (s₀ • Fin.init w) (h₁ (Fin.init w) + (1 / 2 : ℝ) * w (Fin.last m))
  have hT_map : IsQuasianalyticMap C T := by
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [T, Fin.snoc_last]
        exact hC.add (hC.comp_coord hh₁_mem Fin.castSucc)
          (hC.smul (1 / 2) (hC.proj (Fin.last m)))
      · simp only [T, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.init_def]
        exact hC.smul s₀ (hC.proj i.castSucc)
    · intro w hw
      rw [Real.mem_unitCube_iff]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [T, Fin.snoc_last]
        have hw_init : Fin.init w ∈ Real.unitCube m :=
          Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hw i.castSucc
        have h1 : |h₁ (Fin.init w)| ≤ 1 / 2 := hh₁_bd _ hw_init
        have h2 : |w (Fin.last m)| ≤ 1 :=
          abs_le.mpr (Real.mem_unitCube_iff.mp hw (Fin.last m))
        refine abs_le.mp (le_trans (abs_add_le _ _) ?_)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · simp only [T, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.init_def]
        have hi : |w i.castSucc| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hw i.castSucc)
        refine abs_le.mp ?_
        rw [abs_mul, abs_of_pos hs₀_pos]
        nlinarith [abs_nonneg (w i.castSucc)]
  have hT0 : T 0 = 0 := by
    have hinit0 : Fin.init (0 : Fin (m + 1) → ℝ) = 0 := rfl
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [T, Fin.snoc_last, hinit0, hh₁_0, Pi.zero_apply, mul_zero, add_zero]
    · simp only [T, Fin.snoc_castSucc, hinit0, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero]
  have hT_init : ∀ w, Fin.init (T w) = s₀ • Fin.init w := fun w ↦ by
    ext i; simp [T]
  have hT_cov : ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      Metric.ball (0 : Fin (m + 1) → ℝ) ρ ⊆ T '' Metric.ball 0 δ := by
    intro δ hδ
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_ball⟩ :=
      Metric.continuousAt_iff.mp hh_cont (δ / 4) (by linarith)
    let ρ : ℝ := min (s₀ * δ) (min (r * ρ₁) (δ / 4))
    have hρ_pos : 0 < ρ :=
      lt_min (mul_pos hs₀_pos hδ) (lt_min (mul_pos hr_pos hρ₁_pos) (by linarith))
    refine ⟨ρ, hρ_pos, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    let u : Fin m → ℝ := Fin.init y
    let v : ℝ := y (Fin.last m)
    let x : Fin m → ℝ := s₀⁻¹ • u
    let z : ℝ := 2 * (v - h (r⁻¹ • u))
    refine ⟨Fin.snoc x z, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.snoc_last, Real.norm_eq_abs, z]
        have hv_lt : |v| < δ / 4 := by
          have h1 : |v| < ρ := by
            rw [← Real.norm_eq_abs]
            exact lt_of_le_of_lt (norm_le_pi_norm y (Fin.last m)) hy
          exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_right _ _))
        have hu_lt : dist (r⁻¹ • u) 0 < ρ₁ := by
          rw [dist_zero_right, pi_norm_lt_iff hρ₁_pos]
          intro i
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr_pos]
          have hui : |u i| < r * ρ₁ := by
            have h1 : |u i| < ρ := by
              rw [← Real.norm_eq_abs]
              exact lt_of_le_of_lt (norm_le_pi_norm y i.castSucc) hy
            exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_left _ _))
          have hmul := mul_lt_mul_of_pos_left hui (inv_pos.mpr hr_pos)
          rwa [inv_mul_cancel_left₀ (ne_of_gt hr_pos)] at hmul
        have hh_lt : |h (r⁻¹ • u)| < δ / 4 := by
          have h1 := hρ₁_ball hu_lt
          rwa [hh0, Real.dist_eq, sub_zero] at h1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : |v - h (r⁻¹ • u)| ≤ |v| + |h (r⁻¹ • u)| := abs_sub v _
        linarith
      · simp only [Fin.snoc_castSucc, x, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_inv, abs_of_pos hs₀_pos]
        have hui : |u i| < s₀ * δ := by
          have h1 : |u i| < ρ := by
            rw [← Real.norm_eq_abs]
            exact lt_of_le_of_lt (norm_le_pi_norm y i.castSucc) hy
          exact lt_of_lt_of_le h1 (min_le_left _ _)
        have hmul := mul_lt_mul_of_pos_left hui (inv_pos.mpr hs₀_pos)
        rwa [inv_mul_cancel_left₀ (ne_of_gt hs₀_pos)] at hmul
    · ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [T, Fin.snoc_last, Fin.init_snoc, h₁, x, z, Pi.smul_apply, smul_eq_mul, s₀]
        have harg : (fun i ↦ s * ((r * s)⁻¹ * u i)) = r⁻¹ • u := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          field_simp [hr_ne, hs_ne]
        rw [harg]
        dsimp only [v]
        ring
      · simp only [T, Fin.snoc_castSucc, Fin.init_snoc, x, Pi.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ (ne_of_gt hs₀_pos)]
        rfl
  have hsub_zero : ∀ x ∈ Real.unitCube m,
      ((Real.partialDeriv (Fin.last m))^[d - 1] (fun w ↦ g (T w))) (Fin.snoc x 0) = 0 := by
    intro x hx
    have hder := iterate_partialDeriv_last_affine g (fun y ↦ s₀ • y) h₁ (1 / 2) (d - 1) x 0
    rw [hder]
    have hsx : (fun i ↦ s * x i) ∈ Real.unitCube m := by
      rw [Real.mem_unitCube_iff]
      intro i
      have hxi : |x i| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hx i)
      refine abs_le.mp ?_
      rw [abs_mul, abs_of_pos hs_pos]
      nlinarith [abs_nonneg (x i)]
    have harg : (Fin.snoc (s₀ • x) (h₁ x + (1 / 2 : ℝ) * 0) : Fin (m + 1) → ℝ) =
        Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ r * (s * x i)) (h (fun i ↦ s * x i)) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [h₁]
      · simp [s₀, mul_assoc]
    rw [harg]
    have h0 := hh_eq (fun i ↦ s * x i) hsx
    dsimp only [F] at h0
    rw [h0, mul_zero]
  have htop_ne : ((Real.partialDeriv (Fin.last m))^[d] (fun w ↦ g (T w))) 0 ≠ 0 := by
    have h0eq : (0 : Fin (m + 1) → ℝ) = Fin.snoc (0 : Fin m → ℝ) 0 := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    rw [h0eq, iterate_partialDeriv_last_affine g (fun y ↦ s₀ • y) h₁ (1 / 2) d 0 0]
    have harg : (Fin.snoc (s₀ • (0 : Fin m → ℝ)) (h₁ 0 + (1 / 2 : ℝ) * 0) : Fin (m + 1) → ℝ) =
        0 := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hh₁_0]
    rw [harg]
    exact mul_ne_zero (pow_ne_zero d (by norm_num)) htop
  exact ⟨s₀, T, hs₀_pos, hs₀_le1, hT_map, hT0, hT_init, hT_cov, hsub_zero, htop_ne⟩

end IsQuasianalyticClass

end Real
