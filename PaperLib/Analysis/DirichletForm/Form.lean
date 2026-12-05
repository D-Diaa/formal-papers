/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Basic

/-!
# Closed Markov Forms, Dirichlet Forms, Order Predicates, and Natural Order

Order-theoretic predicates (`IsPositiveForm`, `IsLocalLpForm`, `IsMonotoneLpForm`) for bilinear
forms on submodules of `Lp ℝ 2 μ`, bundled `ClosedMarkovForm` and `DirichletForm` structures with
real form Hilbert space `FormHilbert`, 1-to-1 bridges to `Analysis.IsBeurlingDenyDirichletForm`,
the natural order `PartialOrder` (`Q₁ ≤ Q₂`), and concrete `Bool` witnesses.

## Main declarations

* `Analysis.IsPositiveForm`, `Analysis.IsLocalLpForm`, `Analysis.IsMonotoneLpForm`,
  `Analysis.isLocalLpForm_iff_abs_inf_eq_zero`,
  `Analysis.isPositiveForm_and_isLocalLpForm_iff_isMonotoneLpForm`,
  `Analysis.isMonotoneLpForm_iff_forall_ae_mul_nonneg`: positivity, locality, and monotonicity
  predicates for bilinear forms on `Lp ℝ 2 μ`.
* `Analysis.IsFormComplete`, `Analysis.ClosedMarkovForm`, `Analysis.ClosedMarkovForm.energy`,
  `Analysis.ClosedMarkovForm.formNormSq`, `Analysis.ClosedMarkovForm.formNorm`,
  `Analysis.ClosedMarkovForm.FormHilbert`, `Analysis.ClosedMarkovForm.FormHilbert.toLp`,
  `Analysis.ClosedMarkovForm.polarization`, `Analysis.ClosedMarkovForm.sq_le_mul`: bundled closed
  symmetric Markov bilinear forms and their real form Hilbert spaces.
* `Analysis.DirichletForm`, `Analysis.DirichletForm.toIsBeurlingDeny`,
  `Analysis.DirichletForm.ofIsBeurlingDeny`: densely defined closed Markov forms and 1-to-1 bridge
  to `Analysis.IsBeurlingDenyDirichletForm`.
* `Analysis.ClosedMarkovForm.instPartialOrder`, `Analysis.DirichletForm.instPartialOrder`: the
  natural order `Q₁ ≤ Q₂` (`Q₁.domain ≤ Q₂.domain` and `Q₂.form u u ≤ Q₁.form u u`).
* `Analysis.DirichletForm.boolTwoPoint`, `Analysis.DirichletForm.boolPureKilling`,
  `Analysis.DirichletForm.boolZero`, `Analysis.boolTwoPoint_toIsBeurlingDeny`,
  `Analysis.boolPureKilling_witness`,
  `Analysis.not_isPositiveForm_and_not_isMonotoneLpForm_boolTwoPoint`,
  `Analysis.boolTwoPoint_le_boolZero`, `Analysis.not_boolTwoPoint_le_boolPureKilling`: concrete
  `[Nontrivial]` witnesses on `Lp ℝ 2 (Measure.count : Measure Bool)`.

## Source correspondence

* Fukushima–Oshima–Takeda, *Dirichlet Forms and Symmetric Markov Processes* (2011), Chapter 1.
* Reed–Simon, *Methods of Modern Mathematical Physics IV* (1978), Section XIII.12.
* Arendt–Warma / Schmidt, natural order and positivity/locality/monotonicity equivalences.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Analysis

section FormPredicates

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {D : Submodule ℝ (Lp ℝ 2 μ)}

/-- A bilinear form `E` on a submodule `D` of `Lp ℝ 2 μ` is positive if `E u v ≥ 0` whenever
`u ≥ 0` and `v ≥ 0`. -/
def IsPositiveForm (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ u v : D, 0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → 0 ≤ E u v

lemma isPositiveForm_def (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsPositiveForm E = (∀ u v : D, 0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → 0 ≤ E u v) := rfl

@[simp, grind =]
lemma isPositiveForm_iff {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsPositiveForm E ↔ ∀ u v : D, 0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → 0 ≤ E u v := Iff.rfl

/-- A bilinear form `E` on `D ≤ Lp ℝ 2 μ` is local (in the lattice/support sense) if `E u v = 0`
whenever `u * v = 0` almost everywhere. -/
def IsLocalLpForm (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ u v : D, (∀ᵐ x ∂μ, (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x = 0) → E u v = 0

lemma isLocalLpForm_def (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsLocalLpForm E =
      (∀ u v : D, (∀ᵐ x ∂μ, (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x = 0) → E u v = 0) := rfl

@[simp, grind =]
lemma isLocalLpForm_iff {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsLocalLpForm E ↔
      ∀ u v : D, (∀ᵐ x ∂μ, (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x = 0) → E u v = 0 := Iff.rfl

private lemma abs_inf_eq_zero_iff_ae_mul_eq_zero (f g : Lp ℝ 2 μ) :
    |f| ⊓ |g| = 0 ↔ ∀ᵐ x ∂μ, f x * g x = 0 := by
  rw [Lp.ext_iff]
  have h1 : (|f| ⊓ |g| : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ min |f x| |g x| := by
    filter_upwards [Lp.coeFn_inf |f| |g|, Lp.coeFn_abs f, Lp.coeFn_abs g] with x hinf hf hg
    rw [hinf, Pi.inf_apply, hf, hg]
  constructor
  · intro h
    filter_upwards [h, h1, Lp.coeFn_zero ℝ 2 μ] with x hx hmin hz
    rw [hmin, hz, Pi.zero_apply] at hx
    rcases min_eq_iff.mp hx with ⟨hfa, _⟩ | ⟨hgb, _⟩
    · simp [abs_eq_zero.mp hfa]
    · simp [abs_eq_zero.mp hgb]
  · intro h
    filter_upwards [h, h1, Lp.coeFn_zero ℝ 2 μ] with x hx hmin hz
    rw [hmin, hz, Pi.zero_apply]
    rcases mul_eq_zero.mp hx with hf0 | hg0
    · simp [hf0]
    · simp [hg0]

/-- Characterization of `IsLocalLpForm E` via disjointness `|u| ⊓ |v| = 0` in the lattice
`Lp ℝ 2 μ`. -/
theorem isLocalLpForm_iff_abs_inf_eq_zero {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsLocalLpForm E ↔ ∀ u v : D, |(u : Lp ℝ 2 μ)| ⊓ |(v : Lp ℝ 2 μ)| = 0 → E u v = 0 := by
  simp only [isLocalLpForm_iff, abs_inf_eq_zero_iff_ae_mul_eq_zero]

/-- A bilinear form `E` on `D ≤ Lp ℝ 2 μ` is monotone if `|u| ≤ |v|` implies `E u u ≤ E v v`. -/
def IsMonotoneLpForm (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ u v : D, |(u : Lp ℝ 2 μ)| ≤ |(v : Lp ℝ 2 μ)| → E u u ≤ E v v

lemma isMonotoneLpForm_def (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsMonotoneLpForm E = (∀ u v : D, |(u : Lp ℝ 2 μ)| ≤ |(v : Lp ℝ 2 μ)| → E u u ≤ E v v) := rfl

@[simp, grind =]
lemma isMonotoneLpForm_iff {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsMonotoneLpForm E ↔ ∀ u v : D, |(u : Lp ℝ 2 μ)| ≤ |(v : Lp ℝ 2 μ)| → E u u ≤ E v v := Iff.rfl

private lemma posPart_mem_of_abs_mem {D : Submodule ℝ (Lp ℝ 2 μ)}
    (hlat : ∀ u : D, |(u : Lp ℝ 2 μ)| ∈ D) (u : D) : (u : Lp ℝ 2 μ) ⊔ 0 ∈ D := by
  have heq : (u : Lp ℝ 2 μ) ⊔ 0 = (1 / 2 : ℝ) • ((u : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ)|) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sup (u : Lp ℝ 2 μ) 0, Lp.coeFn_zero ℝ 2 μ,
      Lp.coeFn_smul (1 / 2 : ℝ) ((u : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ)|),
      Lp.coeFn_add (u : Lp ℝ 2 μ) |(u : Lp ℝ 2 μ)|, Lp.coeFn_abs (u : Lp ℝ 2 μ)]
      with x hs hz hsm hadd hab
    rw [hs, Pi.sup_apply, hz, Pi.zero_apply, hsm, Pi.smul_apply, hadd, Pi.add_apply, hab,
      smul_eq_mul]
    rcases le_total 0 ((u : Lp ℝ 2 μ) x) with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  rw [heq]
  exact D.smul_mem _ (D.add_mem u.2 (hlat u))

private lemma negPart_mem_of_abs_mem {D : Submodule ℝ (Lp ℝ 2 μ)}
    (hlat : ∀ u : D, |(u : Lp ℝ 2 μ)| ∈ D) (u : D) : (-(u : Lp ℝ 2 μ)) ⊔ 0 ∈ D := by
  simpa using posPart_mem_of_abs_mem hlat (-u)

private lemma posPart_sub_negPart (f : Lp ℝ 2 μ) : (f ⊔ 0) - ((-f) ⊔ 0) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (f ⊔ 0) ((-f) ⊔ 0), Lp.coeFn_sup f 0, Lp.coeFn_sup (-f) 0,
    Lp.coeFn_neg f, Lp.coeFn_zero ℝ 2 μ] with x hsub hs1 hs2 hneg hz
  rw [hsub, Pi.sub_apply, hs1, hs2, Pi.sup_apply, Pi.sup_apply, hz, Pi.zero_apply, hneg,
    Pi.neg_apply]
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma ae_posPart_mul_negPart_eq_zero {f g : Lp ℝ 2 μ}
    (hfg : ∀ᵐ x ∂μ, 0 ≤ f x * g x) :
    ∀ᵐ x ∂μ, (f ⊔ 0 : Lp ℝ 2 μ) x * ((-g) ⊔ 0 : Lp ℝ 2 μ) x = 0 := by
  filter_upwards [hfg, Lp.coeFn_sup f 0, Lp.coeFn_sup (-g) 0, Lp.coeFn_neg g,
    Lp.coeFn_zero ℝ 2 μ] with x hx h1 h2 h3 hz
  rw [h1, h2, Pi.sup_apply, Pi.sup_apply, h3, Pi.neg_apply, hz, Pi.zero_apply]
  rcases le_total 0 (f x) with hf0 | hf0 <;> rcases le_total 0 (g x) with hg0 | hg0
  · rw [max_eq_right (neg_nonpos.mpr hg0), mul_zero]
  · by_cases hfeq : f x = 0
    · simp [hfeq]
    · by_cases hgeq : g x = 0
      · simp [hgeq]
      · have hneg : f x * g x < 0 :=
          mul_neg_of_pos_of_neg (lt_of_le_of_ne hf0 (Ne.symm hfeq)) (lt_of_le_of_ne hg0 hgeq)
        linarith
  · rw [max_eq_right hf0, zero_mul]
  · rw [max_eq_right hf0, zero_mul]

private lemma ae_mul_nonneg_of_sub_eq_zero {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hlat : ∀ u : D, |(u : Lp ℝ 2 μ)| ∈ D) (hpos : IsPositiveForm E) (hloc : IsLocalLpForm E)
    {u v : D} (huv : ∀ᵐ x ∂μ, 0 ≤ (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x) : 0 ≤ E u v := by
  let up : D := ⟨(u : Lp ℝ 2 μ) ⊔ 0, posPart_mem_of_abs_mem hlat u⟩
  let un : D := ⟨(-(u : Lp ℝ 2 μ)) ⊔ 0, negPart_mem_of_abs_mem hlat u⟩
  let vp : D := ⟨(v : Lp ℝ 2 μ) ⊔ 0, posPart_mem_of_abs_mem hlat v⟩
  let vn : D := ⟨(-(v : Lp ℝ 2 μ)) ⊔ 0, negPart_mem_of_abs_mem hlat v⟩
  have hu_eq : u = up - un := Subtype.ext (posPart_sub_negPart u.1).symm
  have hv_eq : v = vp - vn := Subtype.ext (posPart_sub_negPart v.1).symm
  have hpn : ∀ᵐ x ∂μ, (up : Lp ℝ 2 μ) x * (vn : Lp ℝ 2 μ) x = 0 :=
    ae_posPart_mul_negPart_eq_zero huv
  have hnp : ∀ᵐ x ∂μ, (un : Lp ℝ 2 μ) x * (vp : Lp ℝ 2 μ) x = 0 := by
    have huv' : ∀ᵐ x ∂μ, 0 ≤ (v : Lp ℝ 2 μ) x * (u : Lp ℝ 2 μ) x :=
      huv.mono fun x hx ↦ by rwa [mul_comm]
    exact (ae_posPart_mul_negPart_eq_zero huv').mono fun x hx ↦ by rwa [mul_comm]
  simp only [hu_eq, hv_eq, map_sub, LinearMap.sub_apply, hloc up vn hpn, hloc un vp hnp]
  linarith [hpos up vp le_sup_right le_sup_right, hpos un vn le_sup_right le_sup_right]

private lemma isMonotoneLpForm_of_forall_ae_mul_nonneg {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ u v : D, E u v = E v u)
    (h : ∀ u v : D, (∀ᵐ x ∂μ, 0 ≤ (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x) → 0 ≤ E u v) :
    IsMonotoneLpForm E := by
  intro u v huv
  rw [← Lp.coeFn_le] at huv
  have hmul : ∀ᵐ x ∂μ, 0 ≤ ((v - u : D) : Lp ℝ 2 μ) x * ((v + u : D) : Lp ℝ 2 μ) x := by
    filter_upwards [huv, Lp.coeFn_abs u.1, Lp.coeFn_abs v.1, Lp.coeFn_sub v.1 u.1,
      Lp.coeFn_add v.1 u.1] with x hx hau hav hsub hadd
    rw [hau, hav] at hx
    change 0 ≤ (v.1 - u.1) x * (v.1 + u.1) x
    rw [hsub, hadd, Pi.sub_apply, Pi.add_apply]
    have hsq : (u.1 x) ^ 2 ≤ (v.1 x) ^ 2 := by
      nlinarith [sq_abs (u.1 x), sq_abs (v.1 x), abs_nonneg (u.1 x), abs_nonneg (v.1 x)]
    linarith [show (v.1 x - u.1 x) * (v.1 x + u.1 x) = (v.1 x) ^ 2 - (u.1 x) ^ 2 by ring]
  have hnn := h (v - u) (v + u) hmul
  simp only [map_sub, map_add, LinearMap.sub_apply, hsymm u v] at hnn
  linarith

/-- For a symmetric bilinear form `E` on a sublattice `D ≤ Lp ℝ 2 μ`, positivity together with
locality is equivalent to monotonicity `|u| ≤ |v| → E u u ≤ E v v`. -/
theorem isPositiveForm_and_isLocalLpForm_iff_isMonotoneLpForm {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ u v : D, E u v = E v u) (hlat : ∀ u : D, |(u : Lp ℝ 2 μ)| ∈ D) :
    IsPositiveForm E ∧ IsLocalLpForm E ↔ IsMonotoneLpForm E := by
  constructor
  · rintro ⟨hpos, hloc⟩
    exact isMonotoneLpForm_of_forall_ae_mul_nonneg hsymm
      (fun u v huv ↦ ae_mul_nonneg_of_sub_eq_zero hlat hpos hloc huv)
  · intro hmon
    refine ⟨fun u v hu hv ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [← Lp.coeFn_nonneg] at hu hv
      have hle : |(u - v : D).1| ≤ |(u + v : D).1| := by
        rw [← Lp.coeFn_le]
        filter_upwards [hu, hv, Lp.coeFn_abs (u.1 - v.1), Lp.coeFn_abs (u.1 + v.1),
          Lp.coeFn_sub u.1 v.1, Lp.coeFn_add u.1 v.1] with x hux hvx ha1 ha2 hsub hadd
        rw [Pi.zero_apply] at hux hvx
        change |(u.1 - v.1 : Lp ℝ 2 μ)| x ≤ |(u.1 + v.1 : Lp ℝ 2 μ)| x
        rw [ha1, ha2, hsub, hadd, Pi.sub_apply, Pi.add_apply, abs_of_nonneg (add_nonneg hux hvx),
          abs_le]
        exact ⟨by linarith, by linarith⟩
      have hleE := hmon (u - v) (u + v) hle
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hsymm v u] at hleE
      linarith
    · have hle_pm : ∀ s₁ s₂ : ℝ, s₁ = 1 ∨ s₁ = -1 → s₂ = 1 ∨ s₂ = -1 →
          |(u + (s₁ • v)).1| ≤ |(u + (s₂ • v)).1| := by
        intro s₁ s₂ hs1 hs2
        rw [← Lp.coeFn_le]
        filter_upwards [huv, Lp.coeFn_abs (u.1 + s₁ • v.1), Lp.coeFn_abs (u.1 + s₂ • v.1),
          Lp.coeFn_add u.1 (s₁ • v.1), Lp.coeFn_add u.1 (s₂ • v.1),
          Lp.coeFn_smul s₁ v.1, Lp.coeFn_smul s₂ v.1] with x hx ha1 ha2 ha3 ha4 hs3 hs4
        change |(u.1 + s₁ • v.1 : Lp ℝ 2 μ)| x ≤ |(u.1 + s₂ • v.1 : Lp ℝ 2 μ)| x
        rw [ha1, ha2, ha3, ha4, Pi.add_apply, Pi.add_apply, hs3, hs4, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        rcases mul_eq_zero.mp hx with h0 | h0
        · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp [h0]
        · simp [h0]
      have h1 := hmon (u + v) (u - v)
        (by simpa [sub_eq_add_neg] using hle_pm 1 (-1) (Or.inl rfl) (Or.inr rfl))
      have h2 := hmon (u - v) (u + v)
        (by simpa [sub_eq_add_neg] using hle_pm (-1) 1 (Or.inr rfl) (Or.inl rfl))
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsymm v u] at h1 h2
      linarith

/-- For a symmetric bilinear form `E` on a sublattice `D ≤ Lp ℝ 2 μ`, monotonicity
`|u| ≤ |v| → E u u ≤ E v v` is equivalent to `0 ≤ᵐ[μ] u * v → 0 ≤ E u v`. -/
theorem isMonotoneLpForm_iff_forall_ae_mul_nonneg {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ u v : D, E u v = E v u) (hlat : ∀ u : D, |(u : Lp ℝ 2 μ)| ∈ D) :
    IsMonotoneLpForm E ↔
      ∀ u v : D, (∀ᵐ x ∂μ, 0 ≤ (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x) → 0 ≤ E u v := by
  refine ⟨fun hmon u v huv ↦ ?_, isMonotoneLpForm_of_forall_ae_mul_nonneg hsymm⟩
  obtain ⟨hpos, hloc⟩ :=
    (isPositiveForm_and_isLocalLpForm_iff_isMonotoneLpForm hsymm hlat).mpr hmon
  exact ae_mul_nonneg_of_sub_eq_zero hlat hpos hloc huv

end FormPredicates

section ClosedMarkovAndDirichletForm

variable {X : Type*} [MeasurableSpace X]

/-- Completeness of a submodule `D ≤ Lp ℝ 2 μ` with respect to the squared form norm
`‖u‖² + E u u`. -/
def IsFormComplete {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : ℕ → D,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) →
    ∃ u : D, Tendsto
      (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
      atTop (nhds 0)

lemma isFormComplete_def {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsFormComplete E =
      (∀ s : ℕ → D,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) →
        ∃ u : D, Tendsto
          (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
          atTop (nhds 0)) := rfl

@[simp, grind =]
lemma isFormComplete_iff {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsFormComplete E ↔
      ∀ s : ℕ → D,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) →
        ∃ u : D, Tendsto
          (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
          atTop (nhds 0) := Iff.rfl

/-- Polarization identity for any symmetric real bilinear form. -/
lemma form_polarization {M : Type*} [AddCommGroup M] [Module ℝ M]
    {E : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} (hsymm : ∀ u v : M, E u v = E v u) (u v : M) :
    E u v = (E (u + v) (u + v) - E (u - v) (u - v)) / 4 := by
  have hadd : E (u + v) (u + v) = E u u + 2 * E u v + E v v := by
    simp only [map_add, LinearMap.add_apply, hsymm v u]; ring
  have hsub : E (u - v) (u - v) = E u u - 2 * E u v + E v v := by
    simp only [map_sub, LinearMap.sub_apply, hsymm v u]; ring
  linarith

/-- Cauchy–Schwarz inequality for any symmetric nonnegative real bilinear form. -/
lemma form_sq_le_mul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {E : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} (hsymm : ∀ u v : M, E u v = E v u)
    (hnonneg : ∀ u : M, 0 ≤ E u u) (u v : M) : (E u v) ^ 2 ≤ E u u * E v v := by
  have hquad (t : ℝ) : 0 ≤ E u u + 2 * t * E u v + t ^ 2 * E v v := by
    have h0 := hnonneg (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm v u] at h0
    linarith
  by_cases hvv : E v v = 0
  · have hlin (t : ℝ) : 0 ≤ E u u + 2 * t * E u v := by simpa [hvv] using hquad t
    have huv : E u v = 0 := by
      by_contra hne
      have ht := hlin (-(E u u + 1) / (2 * E u v))
      have hcalc : 2 * (-(E u u + 1) / (2 * E u v)) * E u v = -(E u u + 1) := by
        field_simp [mul_ne_zero two_ne_zero hne]
      linarith
    rw [huv, hvv]; norm_num
  · have hvv_pos : 0 < E v v := lt_of_le_of_ne (hnonneg v) (Ne.symm hvv)
    have hmin := hquad (-E u v / E v v)
    have hcalc : E u u + 2 * (-E u v / E v v) * E u v + (-E u v / E v v) ^ 2 * E v v =
        (E u u * E v v - (E u v) ^ 2) / E v v := by field_simp [hvv_pos.ne']; ring
    rw [hcalc] at hmin
    have hnum := mul_nonneg hmin hvv_pos.le
    rw [div_mul_cancel₀ _ hvv_pos.ne'] at hnum; linarith

/-- A closed symmetric nonnegative Markov bilinear form on a submodule of `Lp ℝ 2 μ`. -/
@[ext]
structure ClosedMarkovForm (μ : Measure X) where
  /-- The form domain, a real subspace of `Lp ℝ 2 μ`. -/
  domain : Submodule ℝ (Lp ℝ 2 μ)
  /-- The bilinear energy form on `domain`. -/
  form : domain →ₗ[ℝ] domain →ₗ[ℝ] ℝ
  /-- Symmetry: `form u v = form v u`. -/
  symm : ∀ u v : domain, form u v = form v u
  /-- Nonnegativity: `0 ≤ form u u`. -/
  nonneg : ∀ u : domain, 0 ≤ form u u
  /-- Completeness of `domain` under the squared form norm `‖u‖² + form u u`. -/
  complete : ∀ s : ℕ → domain,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + form (s m - s n) (s m - s n) < ε) →
    ∃ u : domain, Tendsto
      (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + form (s n - u) (s n - u))
      atTop (nhds 0)
  /-- Markov contraction property under `unitCutoff`. -/
  markov : ∀ u : domain, ∃ u_star : domain,
    (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
    form u_star u_star ≤ form u u

namespace ClosedMarkovForm

variable {μ : Measure X}

/-- The quadratic energy `Q.form u u` on `Q.domain`. -/
def energy (Q : ClosedMarkovForm μ) (u : Q.domain) : ℝ := Q.form u u

lemma energy_def (Q : ClosedMarkovForm μ) (u : Q.domain) : Q.energy u = Q.form u u := rfl

@[simp, grind =] lemma energy_apply (Q : ClosedMarkovForm μ) (u : Q.domain) :
    Q.energy u = Q.form u u := rfl

lemma energy_nonneg (Q : ClosedMarkovForm μ) (u : Q.domain) : 0 ≤ Q.energy u := Q.nonneg u

/-- The squared form norm `Q.form u u + ‖u‖²` on `Q.domain`. -/
def formNormSq (Q : ClosedMarkovForm μ) (u : Q.domain) : ℝ :=
  Q.form u u + ‖(u : Lp ℝ 2 μ)‖ ^ 2

lemma formNormSq_def (Q : ClosedMarkovForm μ) (u : Q.domain) :
    Q.formNormSq u = Q.form u u + ‖(u : Lp ℝ 2 μ)‖ ^ 2 := rfl

lemma formNormSq_nonneg (Q : ClosedMarkovForm μ) (u : Q.domain) : 0 ≤ Q.formNormSq u :=
  add_nonneg (Q.nonneg u) (sq_nonneg _)

/-- The form norm `√(Q.form u u + ‖u‖²)` on `Q.domain`. -/
def formNorm (Q : ClosedMarkovForm μ) (u : Q.domain) : ℝ := Real.sqrt (Q.formNormSq u)

lemma formNorm_def (Q : ClosedMarkovForm μ) (u : Q.domain) :
    Q.formNorm u = Real.sqrt (Q.formNormSq u) := rfl

lemma formNorm_nonneg (Q : ClosedMarkovForm μ) (u : Q.domain) : 0 ≤ Q.formNorm u :=
  Real.sqrt_nonneg _

@[simp, grind =] lemma formNorm_sq (Q : ClosedMarkovForm μ) (u : Q.domain) :
    Q.formNorm u ^ 2 = Q.formNormSq u := Real.sq_sqrt (Q.formNormSq_nonneg u)

lemma norm_le_formNorm (Q : ClosedMarkovForm μ) (u : Q.domain) :
    ‖(u : Lp ℝ 2 μ)‖ ≤ Q.formNorm u := by
  have hsq : ‖(u : Lp ℝ 2 μ)‖ ^ 2 ≤ Q.formNorm u ^ 2 := by
    rw [Q.formNorm_sq, formNormSq_def]; exact le_add_of_nonneg_left (Q.nonneg u)
  nlinarith [norm_nonneg (u : Lp ℝ 2 μ), Q.formNorm_nonneg u]

/-- Polarization identity for a `ClosedMarkovForm`. -/
theorem polarization (Q : ClosedMarkovForm μ) (u v : Q.domain) :
    Q.form u v = (Q.form (u + v) (u + v) - Q.form (u - v) (u - v)) / 4 :=
  form_polarization Q.symm u v

/-- Cauchy–Schwarz inequality `(Q.form u v) ^ 2 ≤ Q.form u u * Q.form v v`. -/
theorem sq_le_mul (Q : ClosedMarkovForm μ) (u v : Q.domain) :
    (Q.form u v) ^ 2 ≤ Q.form u u * Q.form v v :=
  form_sq_le_mul Q.symm Q.nonneg u v

/-- Square-root Cauchy–Schwarz bound `|Q.form u v| ≤ √(Q.form u u) * √(Q.form v v)`. -/
theorem abs_le_sqrt_mul_sqrt (Q : ClosedMarkovForm μ) (u v : Q.domain) :
    |Q.form u v| ≤ Real.sqrt (Q.form u u) * Real.sqrt (Q.form v v) := by
  have hsq : |Q.form u v| ^ 2 ≤ (Real.sqrt (Q.form u u) * Real.sqrt (Q.form v v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Q.nonneg u), Real.sq_sqrt (Q.nonneg v)]
    exact Q.sq_le_mul u v
  nlinarith [abs_nonneg (Q.form u v),
    mul_nonneg (Real.sqrt_nonneg (Q.form u u)) (Real.sqrt_nonneg (Q.form v v))]

/-- Wrapper equipping `Q.domain` with the complete real Hilbert space inner product
`⟪u, v⟫_Q = Q.form u v + ⟪u, v⟫_{L²}`, whose induced norm is `Q.formNorm`. -/
@[ext]
structure FormHilbert (Q : ClosedMarkovForm μ) where
  /-- The underlying element of `Q.domain`. -/
  val : Q.domain

namespace FormHilbert

variable {Q : ClosedMarkovForm μ}

instance : AddCommGroup (FormHilbert Q) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := FormHilbert.ext (add_assoc _ _ _)
  zero_add _ := FormHilbert.ext (zero_add _); add_zero _ := FormHilbert.ext (add_zero _)
  add_comm _ _ := FormHilbert.ext (add_comm _ _)
  neg_add_cancel _ := FormHilbert.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FormHilbert.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormHilbert.ext (zero_nsmul _); nsmul_succ _ _ := FormHilbert.ext (succ_nsmul _ _)
  zsmul_zero' _ := FormHilbert.ext (zero_zsmul _)
  zsmul_succ' _ _ := FormHilbert.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := FormHilbert.ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℝ (FormHilbert Q) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := FormHilbert.ext (one_smul _ _); mul_smul _ _ _ := FormHilbert.ext (mul_smul _ _ _)
  smul_zero _ := FormHilbert.ext (smul_zero _); smul_add _ _ _ := FormHilbert.ext (smul_add _ _ _)
  add_smul _ _ _ := FormHilbert.ext (add_smul _ _ _); zero_smul _ := FormHilbert.ext (zero_smul _ _)

@[simp, grind =] lemma val_zero : (0 : FormHilbert Q).val = 0 := rfl

@[simp, grind =] lemma val_add (u v : FormHilbert Q) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] lemma val_neg (u : FormHilbert Q) : (-u).val = -u.val := rfl

@[simp, grind =] lemma val_sub (u v : FormHilbert Q) : (u - v).val = u.val - v.val := rfl

@[simp, grind =] lemma val_smul (c : ℝ) (u : FormHilbert Q) : (c • u).val = c • u.val := rfl

/-- The real inner product `Q.form u v + ⟪u, v⟫_{L²}` on `FormHilbert Q`. -/
def formInner (u v : FormHilbert Q) : ℝ :=
  Q.form u.val v.val + inner ℝ (u.val : Lp ℝ 2 μ) (v.val : Lp ℝ 2 μ)

lemma formInner_self (u : FormHilbert Q) : formInner u u = Q.formNormSq u.val := by
  rw [formInner, formNormSq_def, real_inner_self_eq_norm_sq]

/-- The `InnerProductSpace.Core` structure underlying `FormHilbert Q`. -/
@[instance_reducible]
def formCore (Q : ClosedMarkovForm μ) : InnerProductSpace.Core ℝ (FormHilbert Q) where
  inner := formInner
  conj_inner_symm u v := by
    simp only [formInner, starRingEnd_apply, star_trivial, Q.symm v.val u.val,
      real_inner_comm (v.val : Lp ℝ 2 μ)]
  re_inner_nonneg u := by
    rw [RCLike.re_to_real, formInner_self]; exact Q.formNormSq_nonneg u.val
  add_left u v w := by
    simp only [formInner, val_add, map_add, LinearMap.add_apply, Submodule.coe_add,
      inner_add_left]; ring
  smul_left u v c := by
    simp only [formInner, val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Submodule.coe_smul, inner_smul_left, starRingEnd_apply, star_trivial]; ring
  definite u hu := by
    rw [formInner_self, formNormSq_def] at hu
    have hn : ‖(u.val : Lp ℝ 2 μ)‖ = 0 :=
      le_antisymm (by nlinarith [Q.nonneg u.val, norm_nonneg (u.val : Lp ℝ 2 μ)]) (norm_nonneg _)
    exact FormHilbert.ext (Subtype.ext (norm_eq_zero.mp hn))

instance instNormedAddCommGroup : NormedAddCommGroup (FormHilbert Q) :=
  (formCore Q).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (FormHilbert Q) :=
  let _ := formCore Q
  { toInner := (formCore Q).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)).norm_smul_le
    norm_sq_eq_re_inner u := by
      change (Real.sqrt (formInner u u)) ^ 2 = formInner u u
      rw [formInner_self]
      exact Real.sq_sqrt (Q.formNormSq_nonneg u.val)
    conj_inner_symm := (formCore Q).conj_inner_symm
    add_left := (formCore Q).add_left
    smul_left := (formCore Q).smul_left }

@[simp, grind =]
theorem inner_def (u v : FormHilbert Q) :
    ⟪u, v⟫_ℝ = Q.form u.val v.val + ⟪(u.val : Lp ℝ 2 μ), (v.val : Lp ℝ 2 μ)⟫_ℝ := rfl

@[simp, grind =]
theorem norm_eq_formNorm (u : FormHilbert Q) : ‖u‖ = Q.formNorm u.val := by
  change Real.sqrt (RCLike.re (formInner u u)) = Real.sqrt (Q.formNormSq u.val)
  rw [RCLike.re_to_real, formInner_self]

theorem norm_sq_eq_formNormSq (u : FormHilbert Q) : ‖u‖ ^ 2 = Q.formNormSq u.val := by
  rw [norm_eq_formNorm, Q.formNorm_sq]

theorem norm_val_le (u : FormHilbert Q) : ‖(u.val : Lp ℝ 2 μ)‖ ≤ ‖u‖ := by
  rw [norm_eq_formNorm]; exact Q.norm_le_formNorm u.val

instance instCompleteSpace : CompleteSpace (FormHilbert Q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖((u m).val : Lp ℝ 2 μ) - ((u n).val : Lp ℝ 2 μ)‖ ^ 2 +
        Q.form ((u m).val - (u n).val) ((u m).val - (u n).val) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : ‖u m - u n‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN m hm n hn
    have hsq : ‖u m - u n‖ ^ 2 < ε :=
      (by nlinarith [norm_nonneg (u m - u n)] : ‖u m - u n‖ ^ 2 < (Real.sqrt ε) ^ 2).trans_eq
        (Real.sq_sqrt hε.le)
    rw [norm_sq_eq_formNormSq, formNormSq_def, add_comm] at hsq
    exact hsq
  obtain ⟨v, hv⟩ := Q.complete (fun n ↦ (u n).val) hc
  refine ⟨⟨v⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hv
  obtain ⟨N, hN⟩ := hv (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq_formNorm, formNorm_def, formNormSq_def, add_comm]
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (Q.nonneg _))] at hlt
  exact (Real.sqrt_lt' hε).mpr hlt

/-- Continuous 1-Lipschitz inclusion of `FormHilbert Q` into `Lp ℝ 2 μ`. -/
def toLp (Q : ClosedMarkovForm μ) : FormHilbert Q →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : Lp ℝ 2 μ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by simpa using u.norm_val_le)

@[simp, grind =]
theorem toLp_apply (Q : ClosedMarkovForm μ) (u : FormHilbert Q) :
    toLp Q u = (u.val : Lp ℝ 2 μ) := rfl

end FormHilbert

/-- The natural order `Q₁ ≤ Q₂` on `ClosedMarkovForm μ`: `Q₁.domain ≤ Q₂.domain` and
`Q₂.form u u ≤ Q₁.form u u` on `Q₁.domain`. -/
instance instPartialOrder : PartialOrder (ClosedMarkovForm μ) where
  le Q₁ Q₂ := ∃ h : Q₁.domain ≤ Q₂.domain,
    ∀ u : Q₁.domain, Q₂.form ⟨u.1, h u.2⟩ ⟨u.1, h u.2⟩ ≤ Q₁.form u u
  le_refl Q := ⟨le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h12 h23 :=
    ⟨h12.1.trans h23.1, fun u ↦ (h23.2 ⟨u.1, h12.1 u.2⟩).trans (h12.2 u)⟩
  le_antisymm Q₁ Q₂ h12 h21 := by
    have hdom : Q₁.domain = Q₂.domain := le_antisymm h12.1 h21.1
    have hdiag : ∀ u : Q₁.domain, Q₁.form u u = Q₂.form ⟨u.1, h12.1 u.2⟩ ⟨u.1, h12.1 u.2⟩ :=
      fun u ↦ le_antisymm (h21.2 ⟨u.1, h12.1 u.2⟩) (h12.2 u)
    have hbilin : ∀ u v : Q₁.domain,
        Q₁.form u v = Q₂.form ⟨u.1, h12.1 u.2⟩ ⟨v.1, h12.1 v.2⟩ := fun u v ↦ by
      rw [Q₁.polarization, Q₂.polarization]
      have ha : (⟨u.1, h12.1 u.2⟩ : Q₂.domain) + ⟨v.1, h12.1 v.2⟩ =
          ⟨(u + v).1, h12.1 (u + v).2⟩ := rfl
      have hs : (⟨u.1, h12.1 u.2⟩ : Q₂.domain) - ⟨v.1, h12.1 v.2⟩ =
          ⟨(u - v).1, h12.1 (u - v).2⟩ := rfl
      rw [ha, hs, hdiag (u + v), hdiag (u - v)]
    rcases Q₁ with ⟨d₁, f₁, s₁, n₁, c₁, m₁⟩
    rcases Q₂ with ⟨d₂, f₂, s₂, n₂, c₂, m₂⟩
    dsimp only at hdom hbilin
    subst hdom
    congr 1
    exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hbilin u v

lemma le_def (Q₁ Q₂ : ClosedMarkovForm μ) :
    (Q₁ ≤ Q₂) = (∃ h : Q₁.domain ≤ Q₂.domain,
      ∀ u : Q₁.domain, Q₂.form ⟨u.1, h u.2⟩ ⟨u.1, h u.2⟩ ≤ Q₁.form u u) := rfl

@[simp, grind =]
lemma le_iff {Q₁ Q₂ : ClosedMarkovForm μ} :
    Q₁ ≤ Q₂ ↔ ∃ h : Q₁.domain ≤ Q₂.domain,
      ∀ u : Q₁.domain, Q₂.form ⟨u.1, h u.2⟩ ⟨u.1, h u.2⟩ ≤ Q₁.form u u := Iff.rfl

end ClosedMarkovForm

/-- A Dirichlet form on `Lp ℝ 2 μ`: a densely defined `ClosedMarkovForm`. -/
@[ext]
structure DirichletForm (μ : Measure X) extends ClosedMarkovForm μ where
  /-- Density of the form domain in `Lp ℝ 2 μ`. -/
  dense_domain : Dense (domain : Set (Lp ℝ 2 μ))

namespace DirichletForm

variable {μ : Measure X}

/-- Convert a bundled `DirichletForm μ` to `Analysis.IsBeurlingDenyDirichletForm`. -/
theorem toIsBeurlingDeny (Q : DirichletForm μ) :
    IsBeurlingDenyDirichletForm μ Q.domain Q.form :=
  isBeurlingDenyDirichletForm_iff.mpr
    ⟨Q.dense_domain, Q.symm, Q.nonneg, Q.complete, Q.markov⟩

/-- Construct a bundled `DirichletForm μ` from `Analysis.IsBeurlingDenyDirichletForm`. -/
def ofIsBeurlingDeny {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hE : IsBeurlingDenyDirichletForm μ D E) : DirichletForm μ where
  domain := D; form := E; symm := hE.symm; nonneg := hE.nonneg
  complete := hE.complete; markov := hE.markov; dense_domain := hE.dense

@[simp, grind =]
lemma ofIsBeurlingDeny_domain {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hE : IsBeurlingDenyDirichletForm μ D E) : (ofIsBeurlingDeny hE).domain = D := rfl

@[simp, grind =]
theorem ofIsBeurlingDeny_toIsBeurlingDeny (Q : DirichletForm μ) :
    ofIsBeurlingDeny Q.toIsBeurlingDeny = Q := rfl

/-- The natural order `Q₁ ≤ Q₂` on `DirichletForm μ`, inherited from `ClosedMarkovForm μ`. -/
instance instPartialOrder : PartialOrder (DirichletForm μ) where
  le Q₁ Q₂ := Q₁.toClosedMarkovForm ≤ Q₂.toClosedMarkovForm
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm Q₁ Q₂ h12 h21 := by
    rcases Q₁ with ⟨m₁, hd₁⟩; rcases Q₂ with ⟨m₂, hd₂⟩
    have h : m₁ = m₂ := le_antisymm h12 h21; subst h; rfl

lemma le_def (Q₁ Q₂ : DirichletForm μ) :
    (Q₁ ≤ Q₂) = (Q₁.toClosedMarkovForm ≤ Q₂.toClosedMarkovForm) := rfl

@[simp, grind =]
lemma le_iff {Q₁ Q₂ : DirichletForm μ} :
    Q₁ ≤ Q₂ ↔ ∃ h : Q₁.domain ≤ Q₂.domain,
      ∀ u : Q₁.domain, Q₂.form ⟨u.1, h u.2⟩ ⟨u.1, h u.2⟩ ≤ Q₁.form u u := Iff.rfl

lemma toClosedMarkovForm_le_iff {Q₁ Q₂ : DirichletForm μ} :
    Q₁.toClosedMarkovForm ≤ Q₂.toClosedMarkovForm ↔ Q₁ ≤ Q₂ := Iff.rfl

end DirichletForm

end ClosedMarkovAndDirichletForm

section FormWitnesses

private lemma abs_unitCutoff_le (x : ℝ) : |unitCutoff x| ≤ |x| := by
  simpa only [unitCutoff_zero, sub_zero] using abs_unitCutoff_sub_le x 0

/-- Standard two-point bilinear energy form `(u true - u false) * (v true - v false)` on `Bool`. -/
def boolTwoPointBilin : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (u true - u false) * (v true - v false))
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Pure killing bilinear form `u false * v false + u true * v true` on `Bool`. -/
def boolPureKillingBilin : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ u false * v false + u true * v true)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp] lemma boolTwoPointBilin_apply (u v : Bool → ℝ) :
    boolTwoPointBilin u v = (u true - u false) * (v true - v false) := rfl

@[simp] lemma boolPureKillingBilin_apply (u v : Bool → ℝ) :
    boolPureKillingBilin u v = u false * v false + u true * v true := rfl

/-- Two-point Dirichlet form on `Lp ℝ 2 (Measure.count : Measure Bool)` with energy
`(u true - u false) * (v true - v false)`. -/
def DirichletForm.boolTwoPoint : DirichletForm (Measure.count : Measure Bool) :=
  DirichletForm.ofIsBeurlingDeny <| isBeurlingDenyDirichletForm_toCountL2 (E := boolTwoPointBilin)
    (fun u v ↦ by simp; ring) (fun u ↦ by simp [← sq, sq_nonneg])
    (fun u ↦ by simp [← sq, sq_unitCutoff_sub_le])

/-- Pure killing Dirichlet form on `Lp ℝ 2 (Measure.count : Measure Bool)` with energy
`u false * v false + u true * v true`. -/
def DirichletForm.boolPureKilling : DirichletForm (Measure.count : Measure Bool) :=
  DirichletForm.ofIsBeurlingDeny <|
    isBeurlingDenyDirichletForm_toCountL2 (E := boolPureKillingBilin)
      (fun u v ↦ by simp; ring)
      (fun u ↦ by simp only [boolPureKillingBilin_apply, ← sq]; positivity)
      (fun u ↦ by
        simp only [boolPureKillingBilin_apply, Function.comp_apply, ← sq]
        exact add_le_add
          (by nlinarith [abs_unitCutoff_le (u false), sq_abs (unitCutoff (u false)),
            sq_abs (u false), abs_nonneg (unitCutoff (u false)), abs_nonneg (u false)])
          (by nlinarith [abs_unitCutoff_le (u true), sq_abs (unitCutoff (u true)),
            sq_abs (u true), abs_nonneg (unitCutoff (u true)), abs_nonneg (u true)]))

/-- Zero Dirichlet form on `Lp ℝ 2 (Measure.count : Measure Bool)`. -/
def DirichletForm.boolZero : DirichletForm (Measure.count : Measure Bool) :=
  DirichletForm.ofIsBeurlingDeny <| isBeurlingDenyDirichletForm_toCountL2
    (E := (0 : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) →ₗ[ℝ] ℝ))
    (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

@[simp] lemma DirichletForm.boolTwoPoint_form_apply (u v : DirichletForm.boolTwoPoint.domain) :
    DirichletForm.boolTwoPoint.form u v = (u.1 true - u.1 false) * (v.1 true - v.1 false) := rfl

@[simp] lemma DirichletForm.boolPureKilling_form_apply
    (u v : DirichletForm.boolPureKilling.domain) :
    DirichletForm.boolPureKilling.form u v = u.1 false * v.1 false + u.1 true * v.1 true := rfl

@[simp] lemma DirichletForm.boolZero_form_apply (u v : DirichletForm.boolZero.domain) :
    DirichletForm.boolZero.form u v = 0 := rfl

private lemma memLp_count_bool (f : Bool → ℝ) : MemLp f 2 (Measure.count : Measure Bool) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

private def mkBoolLp (f : Bool → ℝ) : DirichletForm.boolTwoPoint.domain :=
  ⟨(memLp_count_bool f).toLp f, Submodule.mem_top⟩

private lemma mkBoolLp_eval (f : Bool → ℝ) (b : Bool) : ((mkBoolLp f).1) b = f b :=
  (Measure.ae_count_iff.mp ((memLp_count_bool f).coeFn_toLp)) b

private lemma mkBoolLp_nonneg {f : Bool → ℝ} (hf : ∀ b, 0 ≤ f b) :
    0 ≤ ((mkBoolLp f) : Lp ℝ 2 (Measure.count : Measure Bool)) := by
  rw [← Lp.coeFn_nonneg]
  exact Eventually.of_forall fun b ↦ by rw [Pi.zero_apply, mkBoolLp_eval]; exact hf b

/-- Positive witness: `DirichletForm.boolTwoPoint` converts to `IsBeurlingDenyDirichletForm`. -/
theorem boolTwoPoint_toIsBeurlingDeny :
    IsBeurlingDenyDirichletForm (Measure.count : Measure Bool)
      DirichletForm.boolTwoPoint.domain DirichletForm.boolTwoPoint.form :=
  DirichletForm.boolTwoPoint.toIsBeurlingDeny

/-- Positive witness: `DirichletForm.boolPureKilling` satisfies `IsBeurlingDenyDirichletForm`,
`IsPositiveForm`, `IsLocalLpForm`, and `IsMonotoneLpForm`. -/
theorem boolPureKilling_witness :
    IsBeurlingDenyDirichletForm (Measure.count : Measure Bool)
        DirichletForm.boolPureKilling.domain DirichletForm.boolPureKilling.form ∧
      IsPositiveForm DirichletForm.boolPureKilling.form ∧
      IsLocalLpForm DirichletForm.boolPureKilling.form ∧
      IsMonotoneLpForm DirichletForm.boolPureKilling.form := by
  refine ⟨DirichletForm.boolPureKilling.toIsBeurlingDeny, fun u v hu hv ↦ ?_,
    fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [← Lp.coeFn_nonneg] at hu hv
    have hu' := fun b ↦ by simpa only [Pi.zero_apply] using Measure.ae_count_iff.mp hu b
    have hv' := fun b ↦ by simpa only [Pi.zero_apply] using Measure.ae_count_iff.mp hv b
    rw [DirichletForm.boolPureKilling_form_apply]
    exact add_nonneg (mul_nonneg (hu' false) (hv' false)) (mul_nonneg (hu' true) (hv' true))
  · have h := Measure.ae_count_iff.mp huv
    rw [DirichletForm.boolPureKilling_form_apply, h false, h true, add_zero]
  · rw [← Lp.coeFn_le] at huv
    have h := Measure.ae_count_iff.mp huv
    have ha (w : Lp ℝ 2 (Measure.count : Measure Bool)) (b : Bool) : |w| b = |w b| :=
      Measure.ae_count_iff.mp (Lp.coeFn_abs w) b
    have hf' : |u.1 false| ≤ |v.1 false| := by simpa [ha] using h false
    have ht' : |u.1 true| ≤ |v.1 true| := by simpa [ha] using h true
    rw [DirichletForm.boolPureKilling_form_apply, DirichletForm.boolPureKilling_form_apply]
    nlinarith [sq_abs (u.1 false), sq_abs (v.1 false), sq_abs (u.1 true), sq_abs (v.1 true),
      abs_nonneg (u.1 false), abs_nonneg (v.1 false), abs_nonneg (u.1 true), abs_nonneg (v.1 true)]

/-- Negative witness: `DirichletForm.boolTwoPoint` violates both `IsPositiveForm` and
`IsMonotoneLpForm` on `Lp ℝ 2 (Measure.count : Measure Bool)`. -/
theorem not_isPositiveForm_and_not_isMonotoneLpForm_boolTwoPoint :
    ¬ IsPositiveForm DirichletForm.boolTwoPoint.form ∧
      ¬ IsMonotoneLpForm DirichletForm.boolTwoPoint.form := by
  constructor
  · intro hpos
    let g₁ : Bool → ℝ := fun b ↦ if b then 0 else 1
    let g₂ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hE := hpos (mkBoolLp g₁) (mkBoolLp g₂)
      (mkBoolLp_nonneg fun b ↦ by cases b <;> norm_num [g₁])
      (mkBoolLp_nonneg fun b ↦ by cases b <;> norm_num [g₂])
    rw [DirichletForm.boolTwoPoint_form_apply, mkBoolLp_eval, mkBoolLp_eval, mkBoolLp_eval,
      mkBoolLp_eval] at hE
    norm_num [g₁, g₂] at hE
  · intro hmon
    let g₁ : Bool → ℝ := fun b ↦ if b then 1 else -1
    let g₂ : Bool → ℝ := fun _ ↦ 1
    have hle : |(mkBoolLp g₁ : Lp ℝ 2 (Measure.count : Measure Bool))| ≤
        |(mkBoolLp g₂ : Lp ℝ 2 (Measure.count : Measure Bool))| := by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_abs (mkBoolLp g₁).1, Lp.coeFn_abs (mkBoolLp g₂).1]
        with b ha1 ha2
      rw [ha1, ha2, mkBoolLp_eval, mkBoolLp_eval]; cases b <;> norm_num [g₁, g₂]
    have hE := hmon (mkBoolLp g₁) (mkBoolLp g₂) hle
    rw [DirichletForm.boolTwoPoint_form_apply, DirichletForm.boolTwoPoint_form_apply,
      mkBoolLp_eval, mkBoolLp_eval, mkBoolLp_eval, mkBoolLp_eval] at hE
    norm_num [g₁, g₂] at hE

/-- Positive natural-order witness: `DirichletForm.boolTwoPoint ≤ DirichletForm.boolZero`. -/
theorem boolTwoPoint_le_boolZero : DirichletForm.boolTwoPoint ≤ DirichletForm.boolZero :=
  ⟨le_rfl, fun u ↦ by
    rw [DirichletForm.boolTwoPoint_form_apply, DirichletForm.boolZero_form_apply]
    exact mul_self_nonneg _⟩

/-- Negative natural-order witness:
`¬ (DirichletForm.boolTwoPoint ≤ DirichletForm.boolPureKilling)`. -/
theorem not_boolTwoPoint_le_boolPureKilling :
    ¬ (DirichletForm.boolTwoPoint ≤ DirichletForm.boolPureKilling) := by
  rintro ⟨_, hle⟩
  let g : Bool → ℝ := fun _ ↦ 1
  have hE := hle (mkBoolLp g)
  rw [DirichletForm.boolTwoPoint_form_apply, DirichletForm.boolPureKilling_form_apply] at hE
  simp only [mkBoolLp_eval] at hE
  norm_num [g] at hE

end FormWitnesses

end Analysis
