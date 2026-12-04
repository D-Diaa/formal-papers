module

public import Mathlib.Data.Pi.Interval
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Multi-Index Holomorphic Taylor Coefficients

This module develops coordinate partial derivatives, iterated multi-index partial derivatives, and
normalized multi-index Taylor coefficients at the origin on `Fin n → ℂ`:

* `Complex.coordDeriv`: first-order holomorphic directional derivative along `e_m`.
* `Complex.iteratedCoordDeriv`: iterated multi-index derivative `∂^β f` via `List.foldr`.
* `Complex.multiTaylorCoeff`: normalized Taylor coefficient `(∏ m, (β m)!)⁻¹ * ∂^β f 0`.
* `Complex.multiTaylorCoeff_monomial`: exact Kronecker-delta evaluation on coordinate monomials.
* `Complex.multiTaylorCoeff_mul`: multi-index Cauchy product formula for holomorphic germs.
* `Complex.multiTaylorCoeff_mul_lexMin_ne_zero`: lexicographic-minimum preservation under
  multiplication by a holomorphic germ nonvanishing at `0`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Metric Set Topology
open scoped ContDiff

namespace Complex

section TaylorCoeffs

/-- First-order holomorphic directional derivative along the `m`-th standard basis coordinate on
`Fin n → ℂ`, defined via the one-variable slice `w ↦ f (z + w • e_m)` at `w = 0`. -/
def coordDeriv {n : ℕ} (m : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  deriv (fun w : ℂ ↦ f (z + w • Pi.single m 1)) 0

/-- Defining formula for `Complex.coordDeriv`. -/
theorem coordDeriv_def {n : ℕ} (m : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordDeriv m f z = deriv (fun w : ℂ ↦ f (z + w • Pi.single m 1)) 0 := rfl

/-- Iterated multi-index holomorphic coordinate derivative `∂^β f` on `Fin n → ℂ`, obtained by
folding `(coordDeriv m)^[β m]` across `m : Fin n`. -/
def iteratedCoordDeriv {n : ℕ} (β : Fin n → ℕ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ((List.finRange n).foldr (fun m g ↦ (coordDeriv m)^[β m] g) f) z

/-- Defining `List.foldr` formula for `Complex.iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_def {n : ℕ} (β : Fin n → ℕ) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    iteratedCoordDeriv β f z =
      ((List.finRange n).foldr (fun m g ↦ (coordDeriv m)^[β m] g) f) z := rfl

/-- Normalized multi-index holomorphic Taylor coefficient `(∏ m, (β m)!)⁻¹ * ∂^β f (0)` of
`f : (Fin n → ℂ) → ℂ` at the origin. -/
def multiTaylorCoeff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (β : Fin n → ℕ) : ℂ :=
  (∏ m : Fin n, ((β m).factorial : ℂ))⁻¹ * iteratedCoordDeriv β f 0

/-- Defining formula for `Complex.multiTaylorCoeff`. -/
theorem multiTaylorCoeff_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (β : Fin n → ℕ) :
    multiTaylorCoeff f β =
      (∏ m : Fin n, ((β m).factorial : ℂ))⁻¹ * iteratedCoordDeriv β f 0 := rfl

private lemma prod_factorial_ne_zero {n : ℕ} (β : Fin n → ℕ) :
    (∏ m : Fin n, ((β m).factorial : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (β m))

@[simp, grind =]
theorem coordDeriv_zero {n : ℕ} (m : Fin n) :
    coordDeriv m (0 : (Fin n → ℂ) → ℂ) = 0 := by
  ext z
  simp [coordDeriv_def]

@[simp, grind =]
theorem coordDeriv_const_smul {n : ℕ} (m : Fin n) (c : ℂ) (f : (Fin n → ℂ) → ℂ) :
    coordDeriv m (c • f) = c • coordDeriv m f := by
  ext z
  simp [coordDeriv_def, deriv_const_mul_field]

@[simp]
theorem coordDeriv_const_mul {n : ℕ} (m : Fin n) (c : ℂ) (f : (Fin n → ℂ) → ℂ) :
    coordDeriv m (fun z ↦ c * f z) = fun z ↦ c * coordDeriv m f z :=
  coordDeriv_const_smul m c f

private lemma iterate_coordDeriv_zero {n : ℕ} (m : Fin n) (k : ℕ) :
    (coordDeriv m)^[k] (0 : (Fin n → ℂ) → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, coordDeriv_zero]

private lemma iterate_coordDeriv_const_smul {n : ℕ} (m : Fin n) (k : ℕ) (c : ℂ)
    (f : (Fin n → ℂ) → ℂ) :
    (coordDeriv m)^[k] (c • f) = c • (coordDeriv m)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      coordDeriv_const_smul]

@[simp, grind =]
theorem iteratedCoordDeriv_zero_left {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    iteratedCoordDeriv (0 : Fin n → ℕ) f z = f z := by
  rw [iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun m g ↦ (coordDeriv m)^[(0 : Fin n → ℕ) m] g) f = f by rw [this]
  intro l
  induction l with
  | nil => rfl
  | cons m tl ih => rw [List.foldr_cons, ih]; rfl

@[simp, grind =]
theorem iteratedCoordDeriv_zero_right {n : ℕ} (β : Fin n → ℕ) (z : Fin n → ℂ) :
    iteratedCoordDeriv β (0 : (Fin n → ℂ) → ℂ) z = 0 := by
  rw [iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) (0 : (Fin n → ℂ) → ℂ) = 0 by
    rw [this]; rfl
  intro l
  induction l with
  | nil => rfl
  | cons m tl ih => rw [List.foldr_cons, ih, iterate_coordDeriv_zero]

@[simp, grind =]
theorem iteratedCoordDeriv_const_smul {n : ℕ} (β : Fin n → ℕ) (c : ℂ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    iteratedCoordDeriv β (c • f) z = c * iteratedCoordDeriv β f z := by
  rw [iteratedCoordDeriv_def, iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) (c • f) =
        c • l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) f by
    rw [this]; rfl
  intro l
  induction l with
  | nil => rfl
  | cons m tl ih => rw [List.foldr_cons, List.foldr_cons, ih, iterate_coordDeriv_const_smul]

/-- Every multi-index Taylor coefficient of the identically zero map vanishes. -/
@[simp, grind =]
theorem multiTaylorCoeff_zero {n : ℕ} (β : Fin n → ℕ) :
    multiTaylorCoeff (0 : (Fin n → ℂ) → ℂ) β = 0 := by
  simp [multiTaylorCoeff_def]

/-- The zero multi-index Taylor coefficient evaluates `f` at the origin. -/
@[simp, grind =]
theorem multiTaylorCoeff_apply_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    multiTaylorCoeff f 0 = f 0 := by
  simp [multiTaylorCoeff_def]

/-- `Complex.multiTaylorCoeff` commutes with scalar multiplication by constants in `ℂ`. -/
@[simp, grind =]
theorem multiTaylorCoeff_smul {n : ℕ} (c : ℂ) (f : (Fin n → ℂ) → ℂ) (β : Fin n → ℕ) :
    multiTaylorCoeff (c • f) β = c * multiTaylorCoeff f β := by
  rw [multiTaylorCoeff_def, multiTaylorCoeff_def, iteratedCoordDeriv_const_smul]
  ring

@[simp]
theorem multiTaylorCoeff_const_mul {n : ℕ} (c : ℂ) (f : (Fin n → ℂ) → ℂ) (β : Fin n → ℕ) :
    multiTaylorCoeff (fun z ↦ c * f z) β = c * multiTaylorCoeff f β :=
  multiTaylorCoeff_smul c f β

private lemma hasDerivAt_coordLine {n : ℕ} (z : Fin n → ℂ) (m : Fin n) (w : ℂ) :
    HasDerivAt (fun ζ : ℂ ↦ z + ζ • Pi.single m (1 : ℂ)) (Pi.single m (1 : ℂ)) w := by
  have h1 : HasDerivAt (fun _ : ℂ ↦ z) 0 w := hasDerivAt_const w z
  have h2 : HasDerivAt (fun ζ : ℂ ↦ ζ • (Pi.single m (1 : ℂ) : Fin n → ℂ))
      ((1 : ℂ) • (Pi.single m (1 : ℂ) : Fin n → ℂ)) w :=
    (hasDerivAt_id w).smul_const (Pi.single m (1 : ℂ) : Fin n → ℂ)
  rw [one_smul] at h2
  convert h1.add h2 using 1
  simp

private lemma coordDeriv_eq_fderiv_of_differentiableAt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hf : DifferentiableAt ℂ f z) (m : Fin n) :
    coordDeriv m f z = fderiv ℂ f z (Pi.single m 1) := by
  have hz : z + (0 : ℂ) • Pi.single m (1 : ℂ) = z := by simp
  have h1 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • Pi.single m (1 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (h1.comp_hasDerivAt 0 (hasDerivAt_coordLine z m 0)).deriv

private lemma exists_isOpen_differentiableOn_of_contDiffAt {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {z₀ : Fin n → ℂ} (hf : ContDiffAt ℂ ∞ f z₀) :
    ∃ U : Set (Fin n → ℂ), IsOpen U ∧ z₀ ∈ U ∧ DifferentiableOn ℂ f U := by
  have hf1 : ContDiffAt ℂ 1 f z₀ := hf.of_le (by simp)
  obtain ⟨U, hU_sub, hU_open, hz₀⟩ := _root_.eventually_nhds_iff.mp (hf1.eventually (by simp))
  refine ⟨U, hU_open, hz₀, fun z hz ↦ ?_⟩
  exact ((hU_sub z hz).differentiableAt one_ne_zero).differentiableWithinAt

private lemma differentiableOn_coordDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (m : Fin n) :
    DifferentiableOn ℂ (coordDeriv m f) U := by
  have hf2 : ContDiffOn ℂ 2 f U := hf.contDiffOn_of_finiteDimensional hU
  intro z hz
  have hdf : DifferentiableAt ℂ (fderiv ℂ f) z :=
    (((hf2.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  have hlin : DifferentiableAt ℂ (fun y ↦ fderiv ℂ f y (Pi.single m 1)) z :=
    (((ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : Fin n → ℂ) :
      ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ)).differentiableAt).comp z hdf
  have heq : coordDeriv m f =ᶠ[𝓝 z] fun y ↦ fderiv ℂ f y (Pi.single m 1) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact coordDeriv_eq_fderiv_of_differentiableAt (hf.differentiableAt (hU.mem_nhds hy)) m
  exact (hlin.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma eqOn_coordDeriv_of_eqOn {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (h : Set.EqOn f₁ f₂ U) (m : Fin n) :
    Set.EqOn (coordDeriv m f₁) (coordDeriv m f₂) U := by
  intro z hz
  rw [coordDeriv_def, coordDeriv_def]
  have hcont : Continuous (fun w : ℂ ↦ z + w • Pi.single m (1 : ℂ)) := by fun_prop
  have hpre : IsOpen ((fun w : ℂ ↦ z + w • Pi.single m (1 : ℂ)) ⁻¹' U) := hU.preimage hcont
  have h0 : (0 : ℂ) ∈ (fun w : ℂ ↦ z + w • Pi.single m (1 : ℂ)) ⁻¹' U := by simpa using hz
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hpre.mem_nhds h0] with w hw
  exact h hw

private lemma eqOn_iterate_coordDeriv_of_eqOn {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (h : Set.EqOn f₁ f₂ U) (m : Fin n) (k : ℕ) :
    Set.EqOn ((coordDeriv m)^[k] f₁) ((coordDeriv m)^[k] f₂) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact eqOn_coordDeriv_of_eqOn hU ih m

private lemma eqOn_foldr_coordDeriv_of_eqOn {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (h : Set.EqOn f₁ f₂ U) (β : Fin n → ℕ)
    (l : List (Fin n)) :
    Set.EqOn (l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) f₁)
      (l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) f₂) U := by
  induction l with
  | nil => exact h
  | cons m tl ih => exact eqOn_iterate_coordDeriv_of_eqOn hU ih m (β m)

/-- Two functions agreeing in a neighborhood of `0` have identical multi-index Taylor coefficients
at `0`. -/
theorem multiTaylorCoeff_congr_nhds {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (h : f₁ =ᶠ[𝓝 0] f₂) (β : Fin n → ℕ) :
    multiTaylorCoeff f₁ β = multiTaylorCoeff f₂ β := by
  obtain ⟨U, hU_sub, hU_open, h0⟩ := _root_.eventually_nhds_iff.mp h
  rw [multiTaylorCoeff_def, multiTaylorCoeff_def, iteratedCoordDeriv_def, iteratedCoordDeriv_def,
    eqOn_foldr_coordDeriv_of_eqOn hU_open hU_sub β (List.finRange n) h0]

private lemma differentiableOn_iterate_coordDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (m : Fin n) (k : ℕ) :
    DifferentiableOn ℂ ((coordDeriv m)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact differentiableOn_coordDeriv hU ih m

private lemma differentiableOn_foldr_coordDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (β : Fin n → ℕ)
    (l : List (Fin n)) :
    DifferentiableOn ℂ (l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) f) U := by
  induction l with
  | nil => exact hf
  | cons m tl ih => exact differentiableOn_iterate_coordDeriv hU ih m (β m)

private lemma coordDeriv_add_on {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (m : Fin n) :
    Set.EqOn (coordDeriv m (f + g)) (coordDeriv m f + coordDeriv m g) U := by
  intro z hz
  have hdf := hf.differentiableAt (hU.mem_nhds hz)
  have hdg := hg.differentiableAt (hU.mem_nhds hz)
  rw [Pi.add_apply, coordDeriv_eq_fderiv_of_differentiableAt (hdf.add hdg) m,
    coordDeriv_eq_fderiv_of_differentiableAt hdf m, coordDeriv_eq_fderiv_of_differentiableAt hdg m,
    fderiv_add hdf hdg, add_apply]

private lemma iterate_coordDeriv_add_on {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (m : Fin n) (k : ℕ) :
    Set.EqOn ((coordDeriv m)^[k] (f + g)) ((coordDeriv m)^[k] f + (coordDeriv m)^[k] g) U := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (eqOn_coordDeriv_of_eqOn hU ih m).trans
      (coordDeriv_add_on hU (differentiableOn_iterate_coordDeriv hU hf m k)
        (differentiableOn_iterate_coordDeriv hU hg m k) m)

private lemma foldr_coordDeriv_add_on {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (β : Fin n → ℕ) (l : List (Fin n)) :
    Set.EqOn (l.foldr (fun m h ↦ (coordDeriv m)^[β m] h) (f + g))
      (l.foldr (fun m h ↦ (coordDeriv m)^[β m] h) f +
        l.foldr (fun m h ↦ (coordDeriv m)^[β m] h) g) U := by
  induction l with
  | nil => intro _ _; rfl
  | cons m tl ih =>
    exact (eqOn_iterate_coordDeriv_of_eqOn hU ih m (β m)).trans
      (iterate_coordDeriv_add_on hU (differentiableOn_foldr_coordDeriv hU hf β tl)
        (differentiableOn_foldr_coordDeriv hU hg β tl) m (β m))

/-- Additivity of `Complex.multiTaylorCoeff` on functions holomorphic (`ContDiffAt ℂ ∞`) at `0`. -/
theorem multiTaylorCoeff_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (hf : ContDiffAt ℂ ∞ f 0) (hg : ContDiffAt ℂ ∞ g 0) (β : Fin n → ℕ) :
    multiTaylorCoeff (f + g) β = multiTaylorCoeff f β + multiTaylorCoeff g β := by
  obtain ⟨Uf, hUf_open, h0f, hdf⟩ := exists_isOpen_differentiableOn_of_contDiffAt hf
  obtain ⟨Ug, hUg_open, h0g, hdg⟩ := exists_isOpen_differentiableOn_of_contDiffAt hg
  let U := Uf ∩ Ug
  have hU : IsOpen U := hUf_open.inter hUg_open
  have h0 : (0 : Fin n → ℂ) ∈ U := ⟨h0f, h0g⟩
  have heq := foldr_coordDeriv_add_on hU (hdf.mono inter_subset_left) (hdg.mono inter_subset_right)
    β (List.finRange n) h0
  rw [multiTaylorCoeff_def, multiTaylorCoeff_def, multiTaylorCoeff_def,
    iteratedCoordDeriv_def, iteratedCoordDeriv_def, iteratedCoordDeriv_def, heq, Pi.add_apply,
    mul_add]

/-- Subtraction law for `Complex.multiTaylorCoeff` on functions holomorphic at `0`. -/
theorem multiTaylorCoeff_sub {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (hf : ContDiffAt ℂ ∞ f 0) (hg : ContDiffAt ℂ ∞ g 0) (β : Fin n → ℕ) :
    multiTaylorCoeff (f - g) β = multiTaylorCoeff f β - multiTaylorCoeff g β := by
  have hsub : f - g = f + (-1 : ℂ) • g := by ext z; simp [sub_eq_add_neg]
  have hg' : ContDiffAt ℂ ∞ ((-1 : ℂ) • g) 0 := ContDiffAt.const_smul (c := (-1 : ℂ)) hg
  rw [hsub, multiTaylorCoeff_add hf hg', multiTaylorCoeff_smul]
  ring

/-- Linearity of `Complex.multiTaylorCoeff` across finite sums of functions holomorphic at `0`. -/
theorem multiTaylorCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → ℂ}
    (hF : ∀ a ∈ s, ContDiffAt ℂ ∞ (F a) 0) (β : Fin n → ℕ) :
    multiTaylorCoeff (fun z ↦ ∑ a ∈ s, F a z) β = ∑ a ∈ s, multiTaylorCoeff (F a) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Fin n → ℂ ↦ (0 : ℂ)) = 0 from rfl]
  | @insert a s ha ih =>
    have hsum : (fun z : Fin n → ℂ ↦ ∑ b ∈ insert a s, F b z) =
        F a + fun z ↦ ∑ b ∈ s, F b z := by ext z; simp [Finset.sum_insert ha]
    have hs_diff : ContDiffAt ℂ ∞ (fun z ↦ ∑ b ∈ s, F b z) 0 :=
      ContDiffAt.sum fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    rw [hsum, multiTaylorCoeff_add (hF a (Finset.mem_insert_self a s)) hs_diff,
      Finset.sum_insert ha, ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))]

private lemma coordDeriv_prod {n : ℕ} {g : Fin n → ℂ → ℂ}
    (hg : ∀ m, Differentiable ℂ (g m)) (m₀ : Fin n) :
    coordDeriv m₀ (fun z ↦ ∏ m : Fin n, g m (z m)) =
      fun z ↦ ∏ m : Fin n, Function.update g m₀ (deriv (g m₀)) m (z m) := by
  ext z
  rw [coordDeriv_def]
  have hsplit : ∀ (u : ℂ → ℂ) (w : ℂ),
      (∏ m : Fin n, Function.update g m₀ u m (z m + (w • Pi.single m₀ (1 : ℂ)) m)) =
        u (z m₀ + w) * ∏ m ∈ Finset.univ.erase m₀, g m (z m) := by
    intro u w
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀), Function.update_self,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact congrArg _ (Finset.prod_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm])
  have hfun : (fun w : ℂ ↦ ∏ m : Fin n, g m ((z + w • (Pi.single m₀ (1 : ℂ) : Fin n → ℂ)) m)) =
      fun w : ℂ ↦ g m₀ (z m₀ + w) * ∏ m ∈ Finset.univ.erase m₀, g m (z m) :=
    funext fun w ↦ by simpa only [Pi.add_apply, Function.update_eq_self] using hsplit (g m₀) w
  have hR := hsplit (deriv (g m₀)) 0
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at hR
  have hslice : HasDerivAt (fun w : ℂ ↦ g m₀ (z m₀ + w)) (deriv (g m₀) (z m₀)) 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ z m₀ + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add (z m₀)
    have h2 : HasDerivAt (g m₀) (deriv (g m₀) (z m₀)) (z m₀ + 0) := by
      simpa using (hg m₀ (z m₀)).hasDerivAt
    simpa only [Function.comp_def, mul_one] using h2.comp 0 h1
  rw [hfun, hR, (hslice.mul_const _).deriv]

private lemma iterate_coordDeriv_prod {n : ℕ} {g : Fin n → ℂ → ℂ}
    (hg : ∀ m, ContDiff ℂ ∞ (g m)) (m₀ : Fin n) (k : ℕ) :
    (coordDeriv m₀)^[k] (fun z ↦ ∏ m : Fin n, g m (z m)) =
      fun z ↦ ∏ m : Fin n, Function.update g m₀ (iteratedDeriv k (g m₀)) m (z m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgk : ∀ m, Differentiable ℂ (Function.update g m₀ (iteratedDeriv k (g m₀)) m) := fun m ↦
      by
        by_cases hm : m = m₀
        · subst hm
          have hlt : ((k : ℕ∞) : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
          simpa using (hg m).differentiable_iteratedDeriv k hlt
        · simpa [hm] using (hg m).differentiable (by simp)
    rw [Function.iterate_succ_apply', ih, coordDeriv_prod hgk, Function.update_idem,
      Function.update_self, iteratedDeriv_succ]

private lemma iteratedCoordDeriv_prod {n : ℕ} {g : Fin n → ℂ → ℂ}
    (hg : ∀ m, ContDiff ℂ ∞ (g m)) (β : Fin n → ℕ) (z : Fin n → ℂ) :
    iteratedCoordDeriv β (fun y ↦ ∏ m : Fin n, g m (y m)) z =
      ∏ m : Fin n, iteratedDeriv (β m) (g m) (z m) := by
  have hcd_iter : ∀ (m : Fin n) (k : ℕ), ContDiff ℂ ∞ (iteratedDeriv k (g m)) := fun m k ↦
    contDiff_of_differentiable_iteratedDeriv fun r _ ↦ by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate]
      have hlt : (((r + k : ℕ) : ℕ∞) : WithTop ℕ∞) < ∞ :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)
      exact (hg m).differentiable_iteratedDeriv (r + k) hlt
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun m₀ F ↦ (coordDeriv m₀)^[β m₀] F) (fun y ↦ ∏ m : Fin n, g m (y m)) =
        fun y ↦ ∏ m : Fin n, (if m ∈ l then iteratedDeriv (β m) (g m) else g m) (y m) := by
    intro l hl
    induction l with
    | nil => simp
    | cons m₀ tl ih =>
      rcases List.nodup_cons.mp hl with ⟨hm₀, htl⟩
      let g_tl : Fin n → ℂ → ℂ := fun m ↦ if m ∈ tl then iteratedDeriv (β m) (g m) else g m
      have hg_tl : ∀ m, ContDiff ℂ ∞ (g_tl m) := fun m ↦ by
        dsimp only [g_tl]; split_ifs; exacts [hcd_iter m (β m), hg m]
      rw [List.foldr_cons, ih htl, iterate_coordDeriv_prod hg_tl m₀ (β m₀)]
      ext y
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      by_cases hm : m = m₀ <;> simp [g_tl, hm, hm₀]
  rw [iteratedCoordDeriv_def, hfold (List.finRange n) (List.nodup_finRange n)]
  exact Finset.prod_congr rfl fun m _ ↦ by simp [List.mem_finRange m]

/-- Exact Kronecker-delta evaluation of `Complex.multiTaylorCoeff` on any coordinate monomial
`z ↦ ∏ m : Fin n, z m ^ γ m`. -/
theorem multiTaylorCoeff_monomial {n : ℕ} (γ β : Fin n → ℕ) :
    multiTaylorCoeff (fun z : Fin n → ℂ ↦ ∏ m : Fin n, z m ^ γ m) β =
      if β = γ then 1 else 0 := by
  have hg : ∀ m : Fin n, ContDiff ℂ ∞ (fun w : ℂ ↦ w ^ γ m) :=
    fun m ↦ contDiff_id.pow (γ m)
  rw [multiTaylorCoeff_def, iteratedCoordDeriv_prod hg β 0]
  have h1d : ∀ m : Fin n,
      iteratedDeriv (β m) (fun w : ℂ ↦ w ^ γ m) 0 =
        if β m = γ m then ((γ m).factorial : ℂ) else 0 := fun m ↦ by
    simpa [Nat.cast_ite] using iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (n := β m) (m := γ m)
  simp_rw [Pi.zero_apply, h1d]
  by_cases hβγ : β = γ
  · subst hβγ; simp only [↓reduceIte]; exact inv_mul_cancel₀ (prod_factorial_ne_zero β)
  · simp only [hβγ, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m : Fin n, β m ≠ γ m := by by_contra! hall; exact hβγ (funext hall)
    have hprod0 : (∏ x : Fin n, if β x = γ x then ((γ x).factorial : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
    rw [hprod0, mul_zero]

/-! ### Iterated Leibniz rule and lexicographic-minimum preservation -/

private def normCoordDeriv {n : ℕ} (m : Fin n) (k : ℕ) (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun z ↦ ((k.factorial : ℂ))⁻¹ * (coordDeriv m)^[k] f z

private lemma differentiableOn_normCoordDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (m : Fin n) (k : ℕ) :
    DifferentiableOn ℂ (normCoordDeriv m k f) U :=
  (differentiableOn_iterate_coordDeriv hU hf m k).const_mul _

private lemma eqOn_normCoordDeriv_of_eqOn {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (h : Set.EqOn f₁ f₂ U) (m : Fin n) (k : ℕ) :
    Set.EqOn (normCoordDeriv m k f₁) (normCoordDeriv m k f₂) U := fun _ hz ↦
  congrArg _ (eqOn_iterate_coordDeriv_of_eqOn hU h m k hz)

private lemma normCoordDeriv_sum_on {n : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hF : ∀ a ∈ s, DifferentiableOn ℂ (F a) U) (m : Fin n) (k : ℕ) :
    Set.EqOn (normCoordDeriv m k (fun z ↦ ∑ a ∈ s, F a z))
      (fun z ↦ ∑ a ∈ s, normCoordDeriv m k (F a) z) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z _
    simp [normCoordDeriv, show (fun _ : Fin n → ℂ ↦ (0 : ℂ)) = 0 from rfl, iterate_coordDeriv_zero]
  | @insert a s ha ih =>
    intro z hz
    have hsum : (fun y : Fin n → ℂ ↦ ∑ b ∈ insert a s, F b y) =
        F a + fun y ↦ ∑ b ∈ s, F b y := by ext y; simp [Finset.sum_insert ha]
    have hs_diff : DifferentiableOn ℂ (fun y ↦ ∑ b ∈ s, F b y) U := fun y hy ↦
      DifferentiableWithinAt.fun_sum fun b hb ↦ hF b (Finset.mem_insert_of_mem hb) y hy
    have hadd := iterate_coordDeriv_add_on hU (hF a (Finset.mem_insert_self a s)) hs_diff m k hz
    rw [hsum, normCoordDeriv, hadd, Pi.add_apply, mul_add]
    change normCoordDeriv m k (F a) z +
        normCoordDeriv m k (fun y ↦ ∑ b ∈ s, F b y) z =
      ∑ b ∈ insert a s, normCoordDeriv m k (F b) z
    rw [Finset.sum_insert ha]
    exact congrArg (normCoordDeriv m k (F a) z + ·)
      (ih (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) hz)

private lemma coordDeriv_mul_on {n : ℕ} {u f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hu : DifferentiableOn ℂ u U) (hf : DifferentiableOn ℂ f U) (m : Fin n) :
    Set.EqOn (coordDeriv m (fun y ↦ u y * f y))
      (fun y ↦ coordDeriv m u y * f y + u y * coordDeriv m f y) U := by
  intro z hz
  have hdu := hu.differentiableAt (hU.mem_nhds hz)
  have hdf := hf.differentiableAt (hU.mem_nhds hz)
  change coordDeriv m (u * f) z = coordDeriv m u z * f z + u z * coordDeriv m f z
  rw [coordDeriv_eq_fderiv_of_differentiableAt (hdu.mul hdf) m,
    coordDeriv_eq_fderiv_of_differentiableAt hdu m,
    coordDeriv_eq_fderiv_of_differentiableAt hdf m, fderiv_mul hdu hdf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma iterate_coordDeriv_mul_on {n : ℕ} {u f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hu : DifferentiableOn ℂ u U) (hf : DifferentiableOn ℂ f U)
    (m : Fin n) (k : ℕ) :
    Set.EqOn ((coordDeriv m)^[k] (fun y ↦ u y * f y))
      (fun y ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u y * (coordDeriv m)^[j] f y)) U := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', eqOn_coordDeriv_of_eqOn hU ih m hz]
    have hterm_diff : ∀ j ∈ Finset.range (k + 1), DifferentiableOn ℂ
        (fun y ↦ (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u y * (coordDeriv m)^[j] f y)) U :=
      fun j _ ↦ ((differentiableOn_iterate_coordDeriv hU hu m (k - j)).mul
        (differentiableOn_iterate_coordDeriv hU hf m j)).const_mul _
    have hsum_d : coordDeriv m (fun y ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u y * (coordDeriv m)^[j] f y)) z =
        ∑ j ∈ Finset.range (k + 1), coordDeriv m (fun y ↦ (k.choose j : ℂ) *
          ((coordDeriv m)^[k - j] u y * (coordDeriv m)^[j] f y)) z := by
      simpa [normCoordDeriv] using normCoordDeriv_sum_on (Finset.range (k + 1)) hU hterm_diff m 1 hz
    rw [hsum_d]
    have hleib : ∀ j ∈ Finset.range (k + 1),
        coordDeriv m (fun y ↦ (k.choose j : ℂ) *
          ((coordDeriv m)^[k - j] u y * (coordDeriv m)^[j] f y)) z =
        (k.choose j : ℂ) * ((coordDeriv m)^[k + 1 - j] u z * (coordDeriv m)^[j] f z) +
          (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z) := by
      intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coordDeriv_const_mul]
      change (k.choose j : ℂ) *
          coordDeriv m (fun y ↦ (coordDeriv m)^[k - j] u y * (coordDeriv m)^[j] f y) z = _
      rw [coordDeriv_mul_on hU (differentiableOn_iterate_coordDeriv hU hu m (k - j))
        (differentiableOn_iterate_coordDeriv hU hf m j) m hz,
        ← Function.iterate_succ_apply' (coordDeriv m) (k - j) u,
        ← Function.iterate_succ_apply' (coordDeriv m) j f]
      have hsub_add : (k - j).succ = k + 1 - j := by omega
      rw [hsub_add, Nat.succ_eq_add_one, mul_add]
    rw [Finset.sum_congr rfl hleib, Finset.sum_add_distrib]
    have hL : (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * ((coordDeriv m)^[k + 1 - j] u z * (coordDeriv m)^[j] f z)) =
        (coordDeriv m)^[k + 1] u z * f z + ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hR : (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z)) =
        (∑ j ∈ Finset.range k,
          (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z)) +
          u z * (coordDeriv m)^[k + 1] f z := by
      rw [Finset.sum_range_succ]; simp
    have hGoal : (∑ j ∈ Finset.range (k + 2),
          ((k + 1).choose j : ℂ) * ((coordDeriv m)^[k + 1 - j] u z * (coordDeriv m)^[j] f z)) =
        (coordDeriv m)^[k + 1] u z * f z +
          (∑ j ∈ Finset.range k, (((k + 1).choose (j + 1) : ℂ) *
            ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z))) +
          u z * (coordDeriv m)^[k + 1] f z := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [add_comm]
    change _ = ∑ j ∈ Finset.range (k + 2),
      ((k + 1).choose j : ℂ) * ((coordDeriv m)^[k + 1 - j] u z * (coordDeriv m)^[j] f z)
    rw [hL, hR, hGoal]
    have hmid : (∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z)) +
        (∑ j ∈ Finset.range k,
          (k.choose j : ℂ) * ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z)) =
        ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℂ) *
          ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j + 1] f z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [← hmid]; ring

private lemma normCoordDeriv_mul_on {n : ℕ} {u f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hu : DifferentiableOn ℂ u U) (hf : DifferentiableOn ℂ f U)
    (m : Fin n) (k : ℕ) :
    Set.EqOn (normCoordDeriv m k (fun y ↦ u y * f y))
      (fun y ↦ ∑ j ∈ Finset.Iic k, normCoordDeriv m (k - j) u y * normCoordDeriv m j f y) U := by
  intro z hz
  rw [normCoordDeriv, iterate_coordDeriv_mul_on hU hu hf m k hz, Finset.mul_sum,
    Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Finset.mem_Iic.mp hj
  have hfac : ((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ) =
      (((k - j).factorial : ℂ))⁻¹ * ((j.factorial : ℂ))⁻¹ := by
    have h1 : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
        (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hkj : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjf : ((j.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkf : ((k.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hkj, hjf, hkf]; linear_combination h1
  simp only [normCoordDeriv]
  calc ((k.factorial : ℂ))⁻¹ * ((k.choose j : ℂ) *
          ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j] f z))
      = (((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ)) *
          ((coordDeriv m)^[k - j] u z * (coordDeriv m)^[j] f z) := by ring
    _ = ((((k - j).factorial : ℂ))⁻¹ * (coordDeriv m)^[k - j] u z) *
          (((j.factorial : ℂ))⁻¹ * (coordDeriv m)^[j] f z) := by rw [hfac]; ring

private def normFoldr {n : ℕ} (l : List (Fin n)) (β : Fin n → ℕ)
    (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  l.foldr (fun m g ↦ normCoordDeriv m (β m) g) f

private lemma normFoldr_eq_inv_prod_mul {n : ℕ} (l : List (Fin n)) (β : Fin n → ℕ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    normFoldr l β f z =
      ((l.map fun m ↦ ((β m).factorial : ℂ)).prod)⁻¹ *
        (l.foldr (fun m g ↦ (coordDeriv m)^[β m] g) f) z := by
  induction l generalizing z with
  | nil => simp [normFoldr]
  | cons m tl ih =>
    have hfun : normFoldr tl β f =
        (((tl.map fun r ↦ ((β r).factorial : ℂ)).prod)⁻¹) •
          tl.foldr (fun r g ↦ (coordDeriv r)^[β r] g) f := funext fun y ↦ ih y
    change normCoordDeriv m (β m) (normFoldr tl β f) z = _
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, mul_inv]
    rw [normCoordDeriv, hfun, iterate_coordDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma multiTaylorCoeff_eq_normFoldr {n : ℕ} (f : (Fin n → ℂ) → ℂ) (β : Fin n → ℕ) :
    multiTaylorCoeff f β = normFoldr (List.finRange n) β f 0 := by
  rw [multiTaylorCoeff_def, iteratedCoordDeriv_def, normFoldr_eq_inv_prod_mul, Fin.prod_univ_def]

private lemma differentiableOn_normFoldr {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (l : List (Fin n)) (β : Fin n → ℕ) :
    DifferentiableOn ℂ (normFoldr l β f) U := by
  induction l with
  | nil => exact hf
  | cons m tl ih => exact differentiableOn_normCoordDeriv hU ih m (β m)

private lemma normFoldr_congr_outside {n : ℕ} (l : List (Fin n)) {β₁ β₂ : Fin n → ℕ}
    (hβ : ∀ m ∈ l, β₁ m = β₂ m) (f : (Fin n → ℂ) → ℂ) :
    normFoldr l β₁ f = normFoldr l β₂ f := by
  induction l with
  | nil => rfl
  | cons m tl ih =>
    change normCoordDeriv m (β₁ m) (normFoldr tl β₁ f) =
      normCoordDeriv m (β₂ m) (normFoldr tl β₂ f)
    rw [hβ m List.mem_cons_self, ih (fun r hr ↦ hβ r (List.mem_cons_of_mem m hr))]

private def listIic {n : ℕ} (l : List (Fin n)) (β : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Finset.Iic β).filter fun γ ↦ ∀ m : Fin n, m ∉ l → γ m = 0

private lemma listIic_nil {n : ℕ} (β : Fin n → ℕ) :
    listIic ([] : List (Fin n)) β = {0} := by
  ext γ
  simp only [listIic, Finset.mem_filter, Finset.mem_Iic, List.not_mem_nil, not_false_eq_true,
    forall_const, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h.2, fun h ↦ by subst h; exact ⟨bot_le, fun _ ↦ rfl⟩⟩

private lemma listIic_finRange {n : ℕ} (β : Fin n → ℕ) :
    listIic (List.finRange n) β = Finset.Iic β := by
  ext γ; simp [listIic, List.mem_finRange]

private lemma normFoldr_mul_on {n : ℕ} {u f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hu : DifferentiableOn ℂ u U) (hf : DifferentiableOn ℂ f U)
    (β : Fin n → ℕ) :
    ∀ (l : List (Fin n)), l.Nodup →
      Set.EqOn (normFoldr l β (fun y ↦ u y * f y))
        (fun y ↦ ∑ γ ∈ listIic l β, normFoldr l (β - γ) u y * normFoldr l γ f y) U := by
  intro l hl
  induction l with
  | nil => intro z _; simp [listIic_nil, normFoldr]
  | cons m tl ih =>
    rcases List.nodup_cons.mp hl with ⟨hmtl, htl⟩
    intro z hz
    have heq := eqOn_normCoordDeriv_of_eqOn hU (ih htl) m (β m) hz
    change normCoordDeriv m (β m) (normFoldr tl β (fun y ↦ u y * f y)) z =
      ∑ γ ∈ listIic (m :: tl) β, normCoordDeriv m ((β - γ) m) (normFoldr tl (β - γ) u) z *
        normCoordDeriv m (γ m) (normFoldr tl γ f) z
    rw [heq]
    have hdiff_prod : ∀ γ ∈ listIic tl β,
        DifferentiableOn ℂ (fun y ↦ normFoldr tl (β - γ) u y * normFoldr tl γ f y) U :=
      fun γ _ ↦ (differentiableOn_normFoldr hU hu tl (β - γ)).mul
        (differentiableOn_normFoldr hU hf tl γ)
    have hsum_on := normCoordDeriv_sum_on (listIic tl β) hU hdiff_prod m (β m) hz
    dsimp only at hsum_on
    rw [hsum_on]
    have hstep : ∀ γ ∈ listIic tl β,
        normCoordDeriv m (β m) (fun y ↦ normFoldr tl (β - γ) u y * normFoldr tl γ f y) z =
          ∑ j ∈ Finset.Iic (β m), normCoordDeriv m (β m - j) (normFoldr tl (β - γ) u) z *
            normCoordDeriv m j (normFoldr tl γ f) z := fun γ _ ↦
      normCoordDeriv_mul_on hU (differentiableOn_normFoldr hU hu tl (β - γ))
        (differentiableOn_normFoldr hU hf tl γ) m (β m) hz
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ Function.update p.1 m p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun δ hδ ↦ ?_) (fun p _ ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hγ, hj⟩
      rcases Finset.mem_filter.mp hγ with ⟨hγle, hγout⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun r ↦ ?_, fun r hr ↦ ?_⟩
      · by_cases hrm : r = m
        · subst hrm; simpa using Finset.mem_Iic.mp hj
        · simpa [hrm] using (Finset.mem_Iic.mp hγle) r
      · have hrm : r ≠ m := fun h ↦ hr (h ▸ List.mem_cons_self)
        simpa [hrm] using hγout r (fun h ↦ hr (List.mem_cons_of_mem m h))
    · rcases Finset.mem_sigma.mp hp₁ with ⟨hγ₁, _⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hγ₂, _⟩
      have hγ₁m : p₁.1 m = 0 := (Finset.mem_filter.mp hγ₁).2 m hmtl
      have hγ₂m : p₂.1 m = 0 := (Finset.mem_filter.mp hγ₂).2 m hmtl
      have hm_eq : p₁.2 = p₂.2 := by simpa using congrFun hEq m
      have h1_eq : p₁.1 = p₂.1 := by
        ext r
        by_cases hrm : r = m
        · subst hrm; exact hγ₁m.trans hγ₂m.symm
        · simpa [hrm] using congrFun hEq r
      exact Sigma.ext h1_eq (heq_of_eq hm_eq)
    · rcases Finset.mem_filter.mp hδ with ⟨hδle, hδout⟩
      let γ := Function.update δ m 0
      refine ⟨⟨γ, δ m⟩, Finset.mem_sigma.mpr ⟨?_, Finset.mem_Iic.mpr (Finset.mem_Iic.mp hδle m)⟩,
        ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun r ↦ ?_, fun r hr ↦ ?_⟩
        · by_cases hrm : r = m
          · subst hrm; simp [γ]
          · simpa [γ, hrm] using Finset.mem_Iic.mp hδle r
        · by_cases hrm : r = m
          · subst hrm; simp [γ]
          · simpa [γ, hrm] using hδout r (List.not_mem_cons_of_ne_of_not_mem hrm hr)
      · ext r; by_cases hrm : r = m <;> simp [γ, hrm]
    · have hsub : normFoldr tl (β - Function.update p.1 m p.2) u = normFoldr tl (β - p.1) u :=
        normFoldr_congr_outside tl (fun r hr ↦ by simp [show r ≠ m from fun h ↦ hmtl (h ▸ hr)]) u
      have hupd : normFoldr tl (Function.update p.1 m p.2) f = normFoldr tl p.1 f :=
        normFoldr_congr_outside tl (fun r hr ↦ by simp [show r ≠ m from fun h ↦ hmtl (h ▸ hr)]) f
      rw [hsub, hupd]; simp

/-- **Multi-index Cauchy product formula**: for functions `u, f : (Fin n → ℂ) → ℂ` holomorphic
(`ContDiffAt ℂ ∞`) at `0`, the multi-index Taylor coefficients of `u * f` are given by the finite
convolution over `γ ∈ Finset.Iic β`. -/
theorem multiTaylorCoeff_mul {n : ℕ} {u f : (Fin n → ℂ) → ℂ}
    (hu : ContDiffAt ℂ ∞ u 0) (hf : ContDiffAt ℂ ∞ f 0) (β : Fin n → ℕ) :
    multiTaylorCoeff (fun z ↦ u z * f z) β =
      ∑ γ ∈ Finset.Iic β, multiTaylorCoeff u (β - γ) * multiTaylorCoeff f γ := by
  obtain ⟨Uu, hUu_open, h0u, hdu⟩ := exists_isOpen_differentiableOn_of_contDiffAt hu
  obtain ⟨Uf, hUf_open, h0f, hdf⟩ := exists_isOpen_differentiableOn_of_contDiffAt hf
  let U := Uu ∩ Uf
  have hU : IsOpen U := hUu_open.inter hUf_open
  have h0 : (0 : Fin n → ℂ) ∈ U := ⟨h0u, h0f⟩
  rw [multiTaylorCoeff_eq_normFoldr,
    normFoldr_mul_on hU (hdu.mono inter_subset_left) (hdf.mono inter_subset_right) β
      (List.finRange n) (List.nodup_finRange n) h0,
    listIic_finRange]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [multiTaylorCoeff_eq_normFoldr, multiTaylorCoeff_eq_normFoldr]

/-- If `f` vanishes at all lexicographically smaller multi-indices than `α₀`, then multiplying by
any holomorphic germ `u` preserves vanishing below `α₀`. -/
theorem multiTaylorCoeff_mul_of_lt_lexMin {n : ℕ} {u f : (Fin n → ℂ) → ℂ}
    (hu : ContDiffAt ℂ ∞ u 0) (hf : ContDiffAt ℂ ∞ f 0) {α₀ : Lex (Fin n → ℕ)}
    (hmin : ∀ β < α₀, multiTaylorCoeff f (ofLex β) = 0)
    {β : Lex (Fin n → ℕ)} (hβ : β < α₀) :
    multiTaylorCoeff (fun z ↦ u z * f z) (ofLex β) = 0 := by
  rw [multiTaylorCoeff_mul hu hf (ofLex β)]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hle : toLex γ ≤ β := Pi.toLex_monotone (Finset.mem_Iic.mp hγ)
  have hγ0 : multiTaylorCoeff f γ = 0 := hmin (toLex γ) (lt_of_le_of_lt hle hβ)
  rw [hγ0, mul_zero]

/-- At the lexicographic minimum `α₀` of `f`, multiplying by a holomorphic germ `u` scales the
leading Taylor coefficient by `u 0`. -/
theorem multiTaylorCoeff_mul_lexMin_eq {n : ℕ} {u f : (Fin n → ℂ) → ℂ}
    (hu : ContDiffAt ℂ ∞ u 0) (hf : ContDiffAt ℂ ∞ f 0) {α₀ : Lex (Fin n → ℕ)}
    (hmin : ∀ β < α₀, multiTaylorCoeff f (ofLex β) = 0) :
    multiTaylorCoeff (fun z ↦ u z * f z) (ofLex α₀) = u 0 * multiTaylorCoeff f (ofLex α₀) := by
  rw [multiTaylorCoeff_mul hu hf (ofLex α₀), Finset.sum_eq_single (ofLex α₀)]
  · rw [show ofLex α₀ - ofLex α₀ = 0 from funext fun _ ↦ Nat.sub_self _,
      multiTaylorCoeff_apply_zero]
  · intro γ hγ hne
    have hlt : γ < ofLex α₀ := lt_of_le_of_ne (Finset.mem_Iic.mp hγ) hne
    have hγ0 : multiTaylorCoeff f γ = 0 := hmin (toLex γ) (Pi.toLex_strictMono hlt)
    rw [hγ0, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_Iic.mpr (le_refl (ofLex α₀))) hmem

/-- **Lexicographic-minimum preservation**: if `u` and `f` are holomorphic at `0` with `u 0 ≠ 0`,
and `α₀` is the lexicographic minimum of the Taylor support of `f`, then `α₀` is also the
lexicographic minimum of `u * f` with leading coefficient `u 0 * multiTaylorCoeff f (ofLex α₀) ≠ 0`.
-/
theorem multiTaylorCoeff_mul_lexMin_ne_zero {n : ℕ} {u f : (Fin n → ℂ) → ℂ}
    (hu : ContDiffAt ℂ ∞ u 0) (hf : ContDiffAt ℂ ∞ f 0) (hu0 : u 0 ≠ 0)
    {α₀ : Lex (Fin n → ℕ)} (hα₀ : multiTaylorCoeff f (ofLex α₀) ≠ 0)
    (hmin : ∀ β < α₀, multiTaylorCoeff f (ofLex β) = 0) :
    multiTaylorCoeff (fun z ↦ u z * f z) (ofLex α₀) = u 0 * multiTaylorCoeff f (ofLex α₀) ∧
      multiTaylorCoeff (fun z ↦ u z * f z) (ofLex α₀) ≠ 0 ∧
      ∀ β < α₀, multiTaylorCoeff (fun z ↦ u z * f z) (ofLex β) = 0 :=
  ⟨multiTaylorCoeff_mul_lexMin_eq hu hf hmin,
    (multiTaylorCoeff_mul_lexMin_eq hu hf hmin).symm ▸ mul_ne_zero hu0 hα₀,
    fun _ hβ ↦ multiTaylorCoeff_mul_of_lt_lexMin hu hf hmin hβ⟩

end TaylorCoeffs

end Complex
