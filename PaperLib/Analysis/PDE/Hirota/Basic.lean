/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Planar Partial Derivatives and the Hirota Bilinear D-Operator

Higher-order coordinate and mixed partial derivatives on `ℝ × ℝ`, higher-order Schwarz–Clairaut
symmetry on open planar domains, and the two-variable Hirota bilinear operator `hirotaD m n f g` on
a normed commutative `ℝ`-algebra `R`.

## Main declarations

* `PlanarPDE.iteratedPartialFst`, `PlanarPDE.iteratedPartialSnd`, `PlanarPDE.mixedPartial`:
  planar operators `∂_x^m`, `∂_y^n`, `∂_x^m ∂_y^n`, with `ContDiffOn.iteratedPartialFst`,
  `ContDiffOn.iteratedPartialSnd`, `ContDiffOn.mixedPartial`, congruence, and linearity rules.
* `PlanarPDE.partialSnd_iteratedPartialFst`, `PlanarPDE.partialFst_iteratedPartialSnd`,
  `PlanarPDE.mixedPartial_comm`, `PlanarPDE.partialFst_mixedPartial`,
  `PlanarPDE.partialSnd_mixedPartial`: higher-order Schwarz–Clairaut symmetry on open sets.
* `PlanarPDE.hirotaD`, `PlanarPDE.hirotaD_def`, `ContDiffOn.hirotaD`,
  `PlanarPDE.hirotaD_swap`, `PlanarPDE.hirotaD_self_eq_zero_of_odd`,
  `PlanarPDE.hirotaD_one_right`, `PlanarPDE.hirotaD_one_left`, `PlanarPDE.hirotaD_succ_fst`,
  `PlanarPDE.hirotaD_succ_snd`, `PlanarPDE.partialFst_hirotaD`,
  `PlanarPDE.partialSnd_hirotaD`, `PlanarPDE.hirotaD_eq_mixedPartial_shift`: Hirota calculus.
* `PlanarPDE.hirotaD_odd_self_witness`, `PlanarPDE.reversedSignHirotaD_ne_partialFst_witness`:
  non-vacuity and sign-convention sharpness witnesses.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace PlanarPDE

/-! ### 1. Higher-Order Planar Partial Derivatives -/

section HigherOrderPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `m`-th partial derivative of `F : ℝ × ℝ → E` in the first coordinate at `p = (x, y)`, defined
as the `m`-th iterated derivative of the horizontal slice `x ↦ F (x, p.2)` at `p.1`. -/
noncomputable def iteratedPartialFst (m : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedDeriv m (fun x ↦ F (x, p.2)) p.1

/-- `n`-th partial derivative of `F : ℝ × ℝ → E` in the second coordinate at `p = (x, y)`, defined
as the `n`-th iterated derivative of the vertical slice `y ↦ F (p.1, y)` at `p.2`. -/
noncomputable def iteratedPartialSnd (n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedDeriv n (fun y ↦ F (p.1, y)) p.2

/-- Mixed planar partial derivative `∂_x^m ∂_y^n F` at `p`, defined by applying `iteratedPartialSnd`
of order `n` followed by `iteratedPartialFst` of order `m`. -/
noncomputable def mixedPartial (m n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedPartialFst m (iteratedPartialSnd n F) p

/-- Definitional unfolding of `iteratedPartialFst`. -/
theorem iteratedPartialFst_def (m : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst m F p = iteratedDeriv m (fun x ↦ F (x, p.2)) p.1 := rfl

/-- Definitional unfolding of `iteratedPartialSnd`. -/
theorem iteratedPartialSnd_def (n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd n F p = iteratedDeriv n (fun y ↦ F (p.1, y)) p.2 := rfl

/-- Definitional unfolding of `mixedPartial`. -/
theorem mixedPartial_def (m n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial m n F p = iteratedPartialFst m (iteratedPartialSnd n F) p := rfl

@[simp] theorem iteratedPartialFst_zero (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst 0 F p = F p := by simp [iteratedPartialFst_def]

@[simp] theorem iteratedPartialFst_one (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst 1 F p = partialFst F p := by simp [iteratedPartialFst_def, partialFst_def]

@[simp] theorem iteratedPartialSnd_zero (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd 0 F p = F p := by simp [iteratedPartialSnd_def]

@[simp] theorem iteratedPartialSnd_one (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd 1 F p = partialSnd F p := by simp [iteratedPartialSnd_def, partialSnd_def]

@[simp] theorem mixedPartial_zero_left (n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial 0 n F p = iteratedPartialSnd n F p := by simp [mixedPartial_def]

@[simp] theorem mixedPartial_zero_right (m : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial m 0 F p = iteratedPartialFst m F p := by
  rw [mixedPartial_def, show iteratedPartialSnd 0 F = F from funext (iteratedPartialSnd_zero F)]

@[simp] theorem iteratedPartialFst_const_succ (m : ℕ) (c : E) (p : ℝ × ℝ) :
    iteratedPartialFst (m + 1) (fun _ ↦ c) p = 0 := by
  simp [iteratedPartialFst_def, iteratedDeriv_const]

@[simp] theorem iteratedPartialSnd_const_succ (n : ℕ) (c : E) (p : ℝ × ℝ) :
    iteratedPartialSnd (n + 1) (fun _ ↦ c) p = 0 := by
  simp [iteratedPartialSnd_def, iteratedDeriv_const]

/-- Order `(0, 0)` mixed partial derivative reproduces `F p`. -/
theorem mixedPartial_zero_zero (F : ℝ × ℝ → E) (p : ℝ × ℝ) : mixedPartial 0 0 F p = F p := by simp

/-- Order `(1, 0)` mixed partial derivative equals `partialFst F p`. -/
theorem mixedPartial_one_zero (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial 1 0 F p = partialFst F p := by simp

/-- Order `(0, 1)` mixed partial derivative equals `partialSnd F p`. -/
theorem mixedPartial_zero_one (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial 0 1 F p = partialSnd F p := by simp

/-- Order `(1, 1)` mixed partial derivative equals `partialFst (partialSnd F) p`. -/
theorem mixedPartial_one_one (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial 1 1 F p = partialFst (partialSnd F) p := by
  rw [mixedPartial_def, iteratedPartialFst_one,
    show iteratedPartialSnd 1 F = partialSnd F from funext (iteratedPartialSnd_one F)]

/-- Outer step recurrence for `iteratedPartialFst`: `∂_x^(m+1) F = ∂_x (∂_x^m F)`. -/
theorem iteratedPartialFst_succ (m : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst (m + 1) F p = partialFst (iteratedPartialFst m F) p := by
  rw [iteratedPartialFst_def, iteratedDeriv_succ, partialFst_def]; rfl

/-- Inner step recurrence for `iteratedPartialFst`: `∂_x^(m+1) F = ∂_x^m (∂_x F)`. -/
theorem iteratedPartialFst_succ' (m : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst (m + 1) F p = iteratedPartialFst m (partialFst F) p := by
  rw [iteratedPartialFst_def, iteratedDeriv_succ', iteratedPartialFst_def]; rfl

/-- Outer step recurrence for `iteratedPartialSnd`: `∂_y^(n+1) F = ∂_y (∂_y^n F)`. -/
theorem iteratedPartialSnd_succ (n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd (n + 1) F p = partialSnd (iteratedPartialSnd n F) p := by
  rw [iteratedPartialSnd_def, iteratedDeriv_succ, partialSnd_def]; rfl

/-- Inner step recurrence for `iteratedPartialSnd`: `∂_y^(n+1) F = ∂_y^n (∂_y F)`. -/
theorem iteratedPartialSnd_succ' (n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd (n + 1) F p = iteratedPartialSnd n (partialSnd F) p := by
  rw [iteratedPartialSnd_def, iteratedDeriv_succ', iteratedPartialSnd_def]; rfl

/-- Outer first-coordinate step recurrence: `∂_x^(m+1) ∂_y^n F = ∂_x (∂_x^m ∂_y^n F)`. -/
theorem mixedPartial_succ_left (m n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial (m + 1) n F p = partialFst (mixedPartial m n F) p :=
  iteratedPartialFst_succ m (iteratedPartialSnd n F) p

/-- Inner second-coordinate step recurrence: `∂_x^m ∂_y^(n+1) F = ∂_x^m ∂_y^n (∂_y F)`. -/
theorem mixedPartial_succ_right' (m n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial m (n + 1) F p = mixedPartial m n (partialSnd F) p := by
  rw [mixedPartial_def, mixedPartial_def, show iteratedPartialSnd (n + 1) F =
    iteratedPartialSnd n (partialSnd F) from funext (iteratedPartialSnd_succ' n F)]

/-- Iterated first partial derivative of a constant map. -/
theorem iteratedPartialFst_const (m : ℕ) (c : E) (p : ℝ × ℝ) :
    iteratedPartialFst m (fun _ ↦ c) p = if m = 0 then c else 0 := by
  rw [iteratedPartialFst_def, iteratedDeriv_const]

/-- Iterated second partial derivative of a constant map. -/
theorem iteratedPartialSnd_const (n : ℕ) (c : E) (p : ℝ × ℝ) :
    iteratedPartialSnd n (fun _ ↦ c) p = if n = 0 then c else 0 := by
  rw [iteratedPartialSnd_def, iteratedDeriv_const]

/-- Mixed partial derivative of a constant map. -/
theorem mixedPartial_const (m n : ℕ) (c : E) (p : ℝ × ℝ) :
    mixedPartial m n (fun _ ↦ c) p = if m = 0 ∧ n = 0 then c else 0 := by
  rw [mixedPartial_def, show iteratedPartialSnd n (fun _ : ℝ × ℝ ↦ c) =
    (fun _ ↦ if n = 0 then c else 0) from funext (iteratedPartialSnd_const n c),
    iteratedPartialFst_const]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

/-- Horizontal-slice germ congruence for `iteratedPartialFst`. -/
theorem iteratedPartialFst_congr_of_eventuallyEq {m : ℕ} {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : (fun x ↦ F (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ G (x, p.2)) :
    iteratedPartialFst m F p = iteratedPartialFst m G p := h.iteratedDeriv_eq m

/-- Vertical-slice germ congruence for `iteratedPartialSnd`. -/
theorem iteratedPartialSnd_congr_of_eventuallyEq {n : ℕ} {F G : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : (fun y ↦ F (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ G (p.1, y)) :
    iteratedPartialSnd n F p = iteratedPartialSnd n G p := h.iteratedDeriv_eq n

/-- Local congruence for `iteratedPartialFst` on an open planar domain `Ω`. -/
theorem iteratedPartialFst_congrOn {m : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → E} {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    iteratedPartialFst m F p = iteratedPartialFst m G p := by
  refine iteratedPartialFst_congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (hΩ.mem_nhds hp)] with x hx using h hx

/-- Local congruence for `iteratedPartialSnd` on an open planar domain `Ω`. -/
theorem iteratedPartialSnd_congrOn {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → E} {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    iteratedPartialSnd n F p = iteratedPartialSnd n G p := by
  refine iteratedPartialSnd_congr_of_eventuallyEq ?_
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (hΩ.mem_nhds hp)] with y hy using h hy

/-- Local congruence for `mixedPartial` on an open planar domain `Ω`. -/
theorem mixedPartial_congrOn {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → E} {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn F G Ω) :
    mixedPartial m n F p = mixedPartial m n G p :=
  iteratedPartialFst_congrOn hΩ hp fun _ hq ↦ iteratedPartialSnd_congrOn hΩ hq h

end HigherOrderPartials

end PlanarPDE

section HigherOrderPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `F` is `C^(n + m)` on an open set `Ω`, then `iteratedPartialFst m F` is `C^n` on `Ω`. -/
theorem ContDiffOn.iteratedPartialFst {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (m : ℕ) (hF : ContDiffOn ℝ (n + (m : ℕ)) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ n (PlanarPDE.iteratedPartialFst m F) Ω := by
  induction m generalizing n with
  | zero =>
    rw [show PlanarPDE.iteratedPartialFst 0 F = F from
      funext (PlanarPDE.iteratedPartialFst_zero F)]
    simpa using hF
  | succ m ih =>
    have hord : n + ((m + 1 : ℕ) : WithTop ℕ∞) = (n + 1) + (m : WithTop ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
    rw [funext (PlanarPDE.iteratedPartialFst_succ m F)]
    exact (ih (hord ▸ hF)).partialFst hΩ

/-- If `F` is `C^(m + n)` on an open set `Ω`, then `iteratedPartialSnd n F` is `C^m` on `Ω`. -/
theorem ContDiffOn.iteratedPartialSnd {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (n : ℕ) (hF : ContDiffOn ℝ (m + (n : ℕ)) F Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ m (PlanarPDE.iteratedPartialSnd n F) Ω := by
  induction n generalizing m with
  | zero =>
    rw [show PlanarPDE.iteratedPartialSnd 0 F = F from
      funext (PlanarPDE.iteratedPartialSnd_zero F)]
    simpa using hF
  | succ n ih =>
    have hord : m + ((n + 1 : ℕ) : WithTop ℕ∞) = (m + 1) + (n : WithTop ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
    rw [funext (PlanarPDE.iteratedPartialSnd_succ n F)]
    exact (ih (hord ▸ hF)).partialSnd hΩ

/-- If `F` is `C^(k + (m + n))` on an open set `Ω`, then `mixedPartial m n F` is `C^k` on `Ω`. -/
theorem ContDiffOn.mixedPartial {k : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → E} (m n : ℕ) (hF : ContDiffOn ℝ (k + ((m + n : ℕ) : WithTop ℕ∞)) F Ω)
    (hΩ : IsOpen Ω) : ContDiffOn ℝ k (PlanarPDE.mixedPartial m n F) Ω := by
  have hord : k + ((m + n : ℕ) : WithTop ℕ∞) = (k + (m : WithTop ℕ∞)) + (n : WithTop ℕ∞) := by
    rw [Nat.cast_add, add_assoc]
  exact ((hord ▸ hF).iteratedPartialSnd n hΩ).iteratedPartialFst m hΩ

end HigherOrderPartials

namespace PlanarPDE

section HigherOrderPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffAt_fst_slice {k : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ k F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    ContDiffAt ℝ k (fun x ↦ F (x, p.2)) p.1 :=
  (hF.contDiffAt (hΩ.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_snd_slice {k : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ k F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    ContDiffAt ℝ k (fun y ↦ F (p.1, y)) p.2 :=
  (hF.contDiffAt (hΩ.mem_nhds hp)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

/-- Additivity of `iteratedPartialFst` on an open planar domain for `C^m` maps. -/
theorem iteratedPartialFst_add {m : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ m F Ω) (hG : ContDiffOn ℝ m G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    iteratedPartialFst m (fun q ↦ F q + G q) p =
      iteratedPartialFst m F p + iteratedPartialFst m G p :=
  iteratedDeriv_fun_add (contDiffAt_fst_slice hΩ hF hp) (contDiffAt_fst_slice hΩ hG hp)

/-- Additivity of `iteratedPartialSnd` on an open planar domain for `C^n` maps. -/
theorem iteratedPartialSnd_add {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ n F Ω) (hG : ContDiffOn ℝ n G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    iteratedPartialSnd n (fun q ↦ F q + G q) p =
      iteratedPartialSnd n F p + iteratedPartialSnd n G p :=
  iteratedDeriv_fun_add (contDiffAt_snd_slice hΩ hF hp) (contDiffAt_snd_slice hΩ hG hp)

/-- Subtractivity of `iteratedPartialFst` on an open planar domain for `C^m` maps. -/
theorem iteratedPartialFst_sub {m : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ m F Ω) (hG : ContDiffOn ℝ m G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    iteratedPartialFst m (fun q ↦ F q - G q) p =
      iteratedPartialFst m F p - iteratedPartialFst m G p :=
  iteratedDeriv_fun_sub (contDiffAt_fst_slice hΩ hF hp) (contDiffAt_fst_slice hΩ hG hp)

/-- Subtractivity of `iteratedPartialSnd` on an open planar domain for `C^n` maps. -/
theorem iteratedPartialSnd_sub {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ n F Ω) (hG : ContDiffOn ℝ n G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    iteratedPartialSnd n (fun q ↦ F q - G q) p =
      iteratedPartialSnd n F p - iteratedPartialSnd n G p :=
  iteratedDeriv_fun_sub (contDiffAt_snd_slice hΩ hF hp) (contDiffAt_snd_slice hΩ hG hp)

@[simp] theorem iteratedPartialFst_neg (m : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst m (fun q ↦ -F q) p = -iteratedPartialFst m F p :=
  iteratedDeriv_fun_neg m (fun x ↦ F (x, p.2)) p.1

@[simp] theorem iteratedPartialSnd_neg (n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd n (fun q ↦ -F q) p = -iteratedPartialSnd n F p :=
  iteratedDeriv_fun_neg n (fun y ↦ F (p.1, y)) p.2

@[simp] theorem iteratedPartialFst_const_smul (m : ℕ) (c : ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialFst m (fun q ↦ c • F q) p = c • iteratedPartialFst m F p :=
  iteratedDeriv_fun_const_smul_field c (fun x ↦ F (x, p.2))

@[simp] theorem iteratedPartialSnd_const_smul (n : ℕ) (c : ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    iteratedPartialSnd n (fun q ↦ c • F q) p = c • iteratedPartialSnd n F p :=
  iteratedDeriv_fun_const_smul_field c (fun y ↦ F (p.1, y))

@[simp] theorem mixedPartial_neg (m n : ℕ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial m n (fun q ↦ -F q) p = -mixedPartial m n F p := by
  rw [mixedPartial_def, show iteratedPartialSnd n (fun q ↦ -F q) =
    (fun q ↦ -iteratedPartialSnd n F q) from funext (iteratedPartialSnd_neg n F),
    iteratedPartialFst_neg, mixedPartial_def]

@[simp] theorem mixedPartial_const_smul (m n : ℕ) (c : ℝ) (F : ℝ × ℝ → E) (p : ℝ × ℝ) :
    mixedPartial m n (fun q ↦ c • F q) p = c • mixedPartial m n F p := by
  rw [mixedPartial_def, show iteratedPartialSnd n (fun q ↦ c • F q) =
    (fun q ↦ c • iteratedPartialSnd n F q) from funext (iteratedPartialSnd_const_smul n c F),
    iteratedPartialFst_const_smul, mixedPartial_def]

/-- Additivity of `mixedPartial` on an open planar domain for `C^(m + n)` maps. -/
theorem mixedPartial_add {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) F Ω)
    (hG : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    mixedPartial m n (fun q ↦ F q + G q) p = mixedPartial m n F p + mixedPartial m n G p := by
  have hle : (n : WithTop ℕ∞) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left n m
  have hord : ((m + n : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + (n : WithTop ℕ∞) := Nat.cast_add m n
  rw [mixedPartial_def, iteratedPartialFst_congrOn hΩ hp fun q hq ↦
    iteratedPartialSnd_add hΩ (hF.of_le hle) (hG.of_le hle) hq]
  exact iteratedPartialFst_add hΩ ((hord ▸ hF).iteratedPartialSnd n hΩ)
    ((hord ▸ hG).iteratedPartialSnd n hΩ) hp

/-- Subtractivity of `mixedPartial` on an open planar domain for `C^(m + n)` maps. -/
theorem mixedPartial_sub {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) F Ω)
    (hG : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    mixedPartial m n (fun q ↦ F q - G q) p = mixedPartial m n F p - mixedPartial m n G p := by
  rw [show (fun q ↦ F q - G q) = fun q ↦ F q + (-G q) from funext fun _ ↦ sub_eq_add_neg _ _,
    mixedPartial_add hΩ hF hG.neg hp, mixedPartial_neg, sub_eq_add_neg]

/-! #### Higher-Order Schwarz–Clairaut Symmetry -/

/-- Commutation of `partialSnd` with `iteratedPartialFst m` for `C^(m + 1)` maps on open `Ω`. -/
theorem partialSnd_iteratedPartialFst {m : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (iteratedPartialFst m F) p = iteratedPartialFst m (partialSnd F) p := by
  induction m generalizing F p with
  | zero =>
    rw [show iteratedPartialFst 0 F = F from funext (iteratedPartialFst_zero F),
      iteratedPartialFst_zero]
  | succ m ih =>
    have hord : ((m + 1 + 1 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [show iteratedPartialFst (m + 1) F = iteratedPartialFst m (partialFst F) from
      funext (iteratedPartialFst_succ' m F), ih ((hord ▸ hF).partialFst hΩ) hp,
      iteratedPartialFst_congrOn hΩ hp fun q hq ↦ (partialFst_partialSnd_eq_partialSnd_partialFst hΩ
        (hF.of_le (by exact_mod_cast Nat.le_add_left 2 m)) hq).symm,
      ← iteratedPartialFst_succ']

/-- Commutation of `partialFst` with `iteratedPartialSnd n` for `C^(n + 1)` maps on open `Ω`. -/
theorem partialFst_iteratedPartialSnd {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (iteratedPartialSnd n F) p = iteratedPartialSnd n (partialFst F) p := by
  induction n generalizing F p with
  | zero =>
    rw [show iteratedPartialSnd 0 F = F from funext (iteratedPartialSnd_zero F),
      iteratedPartialSnd_zero]
  | succ n ih =>
    have hord : ((n + 1 + 1 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [show iteratedPartialSnd (n + 1) F = iteratedPartialSnd n (partialSnd F) from
      funext (iteratedPartialSnd_succ' n F), ih ((hord ▸ hF).partialSnd hΩ) hp,
      iteratedPartialSnd_congrOn hΩ hp fun q hq ↦ partialFst_partialSnd_eq_partialSnd_partialFst hΩ
        (hF.of_le (by exact_mod_cast Nat.le_add_left 2 n)) hq,
      ← iteratedPartialSnd_succ']

/-- **Higher-order Schwarz–Clairaut theorem**: on an open planar domain `Ω`, for a `C^(m + n)` map
`F : ℝ × ℝ → E`, the mixed partial derivative `∂_x^m ∂_y^n F` coincides with `∂_y^n ∂_x^m F`. -/
theorem mixedPartial_comm {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    mixedPartial m n F p = iteratedPartialSnd n (iteratedPartialFst m F) p := by
  induction n generalizing F p with
  | zero => simp
  | succ n ih =>
    have hord : ((m + (n + 1) : ℕ) : WithTop ℕ∞) = ((m + n : ℕ) : WithTop ℕ∞) + 1 := by
      rw [← add_assoc, Nat.cast_add, Nat.cast_one]
    rw [mixedPartial_succ_right', ih ((hord ▸ hF).partialSnd hΩ) hp,
      iteratedPartialSnd_congrOn hΩ hp fun q hq ↦ (partialSnd_iteratedPartialFst hΩ (hF.of_le
        (by exact_mod_cast Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) m)) hq).symm,
      ← iteratedPartialSnd_succ']

private lemma mixedPartial_succ_left_of_contDiffOn_snd {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    mixedPartial (m + 1) n F p = mixedPartial m n (partialFst F) p := by
  rw [mixedPartial_def, iteratedPartialFst_succ',
    iteratedPartialFst_congrOn hΩ hp fun q hq ↦ partialFst_iteratedPartialSnd hΩ hF hq,
    ← mixedPartial_def]

/-- Commutation of `partialFst` with `mixedPartial m n` for `C^(m + n + 1)` maps on open `Ω`. -/
theorem partialFst_mixedPartial {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (mixedPartial m n F) p = mixedPartial m n (partialFst F) p := by
  rw [← mixedPartial_succ_left]
  exact mixedPartial_succ_left_of_contDiffOn_snd hΩ
    (hF.of_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left n m) 1)) hp

/-- Commutation of `partialSnd` with `mixedPartial m n` for `C^(m + n + 1)` maps on open `Ω`. -/
theorem partialSnd_mixedPartial {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (mixedPartial m n F) p = mixedPartial m n (partialSnd F) p := by
  have hord : ((m + n + 1 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : WithTop ℕ∞) + (n : WithTop ℕ∞) := by
    rw [show m + n + 1 = (m + 1) + n by omega, Nat.cast_add]
  have heq : mixedPartial m n F = iteratedPartialFst m (iteratedPartialSnd n F) := rfl
  rw [heq, partialSnd_iteratedPartialFst hΩ ((hord ▸ hF).iteratedPartialSnd n hΩ) hp,
    show partialSnd (iteratedPartialSnd n F) = iteratedPartialSnd (n + 1) F from
      (funext (iteratedPartialSnd_succ n F)).symm, ← mixedPartial_def, mixedPartial_succ_right']

end HigherOrderPartials

/-! ### 2. The Hirota Bilinear D-Operator -/

private lemma neg_one_pow_mul_sub {S : Type*} [CommRing S] {m i : ℕ} (h : i ≤ m) :
    (-1 : S) ^ m * (-1 : S) ^ (m - i) = (-1 : S) ^ i := by
  nth_rw 1 [← Nat.sub_add_cancel h]
  rw [pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma sum_range_succ_alternating_choose {S : Type*} [CommRing S] (k : ℕ) (A B : ℕ → S) :
    ∑ i ∈ Finset.range (k + 1 + 1),
      (-1 : S) ^ (k + 1 - i) * (Nat.choose (k + 1) i : S) * A i * B (k + 1 - i) =
    (∑ i ∈ Finset.range (k + 1),
      (-1 : S) ^ (k - i) * (Nat.choose k i : S) * A (i + 1) * B (k - i)) -
    (∑ i ∈ Finset.range (k + 1),
      (-1 : S) ^ (k - i) * (Nat.choose k i : S) * A i * B (k - i + 1)) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hsplit : ∑ i ∈ Finset.range k, (-1 : S) ^ (k + 1 - (i + 1)) *
      (Nat.choose (k + 1) (i + 1) : S) * A (i + 1) * B (k + 1 - (i + 1)) =
      (∑ i ∈ Finset.range k, (-1 : S) ^ (k - i) * (Nat.choose k i : S) * A (i + 1) * B (k - i)) -
      (∑ i ∈ Finset.range k, (-1 : S) ^ (k - (i + 1)) * (Nat.choose k (i + 1) : S) *
        A (i + 1) * B (k - (i + 1) + 1)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [Nat.succ_sub_succ_eq_sub k i, Nat.choose_succ_succ, Nat.cast_add,
      show k - i = k - (i + 1) + 1 by omega, pow_succ]; ring
  rw [hsplit]; nth_rw 1 [Finset.sum_range_succ]; rw [Finset.sum_range_succ']
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.choose_zero_right, pow_succ]; ring

section HirotaOperator

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- The two-variable **Hirota bilinear differential operator** `D_x^m D_y^n f · g` evaluated at
`p ∈ ℝ × ℝ`, defined by the signed binomial expansion of mixed partial derivatives. -/
noncomputable def hirotaD (m n : ℕ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) : R :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
    ((-1 : R) ^ (m - i) * (-1 : R) ^ (n - j) * ((Nat.choose m i * Nat.choose n j : ℕ) : R)) *
      mixedPartial i j f p * mixedPartial (m - i) (n - j) g p

/-- Definitional unfolding of `hirotaD`. -/
theorem hirotaD_def (m n : ℕ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f g p =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((-1 : R) ^ (m - i) * (-1 : R) ^ (n - j) * ((Nat.choose m i * Nat.choose n j : ℕ) : R)) *
          mixedPartial i j f p * mixedPartial (m - i) (n - j) g p := rfl

/-! #### Concrete Low-Order Evaluations and Structural Identities -/

@[simp] theorem hirotaD_zero_zero (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 0 0 f g p = f p * g p := by simp [hirotaD_def]

/-- First-order horizontal Hirota operator: `D_x f · g = f_x g - f g_x`. -/
theorem hirotaD_one_zero (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 1 0 f g p = partialFst f p * g p - f p * partialFst g p := by
  simp only [hirotaD_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [mixedPartial_zero_right]; ring

/-- First-order vertical Hirota operator: `D_y f · g = f_y g - f g_y`. -/
theorem hirotaD_zero_one (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 0 1 f g p = partialSnd f p * g p - f p * partialSnd g p := by
  simp only [hirotaD_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [mixedPartial_zero_left]; ring

/-- Second-order horizontal Hirota operator: `D_x^2 f · g = f_{xx} g - 2 f_x g_x + f g_{xx}`. -/
theorem hirotaD_two_zero (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 2 0 f g p = iteratedPartialFst 2 f p * g p - 2 * partialFst f p * partialFst g p +
      f p * iteratedPartialFst 2 g p := by
  simp only [hirotaD_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [mixedPartial_zero_right]; ring

/-- Second-order vertical Hirota operator: `D_y^2 f · g = f_{yy} g - 2 f_y g_y + f g_{yy}`. -/
theorem hirotaD_zero_two (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 0 2 f g p = iteratedPartialSnd 2 f p * g p - 2 * partialSnd f p * partialSnd g p +
      f p * iteratedPartialSnd 2 g p := by
  simp only [hirotaD_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [mixedPartial_zero_left]; ring

/-- Mixed second-order Hirota operator:
`D_x D_y f · g = f_{xy} g - f_x g_y - f_y g_x + f g_{xy}`. -/
theorem hirotaD_one_one (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 1 1 f g p = mixedPartial 1 1 f p * g p - partialFst f p * partialSnd g p -
      partialSnd f p * partialFst g p + f p * mixedPartial 1 1 g p := by
  simp only [hirotaD_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num; ring

/-- Diagonal second-order horizontal Hirota identity: `D_x^2 f · f = 2 (f_{xx} f - f_x^2)`. -/
theorem hirotaD_two_zero_self (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 2 0 f f p = 2 * (iteratedPartialFst 2 f p * f p - partialFst f p ^ 2) := by
  rw [hirotaD_two_zero]; ring

/-- Diagonal second-order vertical Hirota identity: `D_y^2 f · f = 2 (f_{yy} f - f_y^2)`. -/
theorem hirotaD_zero_two_self (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 0 2 f f p = 2 * (iteratedPartialSnd 2 f p * f p - partialSnd f p ^ 2) := by
  rw [hirotaD_zero_two]; ring

/-- Diagonal mixed second-order Hirota identity: `D_x D_y f · f = 2 (f_{xy} f - f_x f_y)`. -/
theorem hirotaD_one_one_self (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD 1 1 f f p = 2 * (mixedPartial 1 1 f p * f p - partialFst f p * partialSnd f p) := by
  rw [hirotaD_one_one]; ring

/-- Graded exchange symmetry: `D_x^m D_y^n f · g = (-1)^(m + n) D_x^m D_y^n g · f`. -/
theorem hirotaD_swap (m n : ℕ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f g p = (-1 : R) ^ (m + n) * hirotaD m n g f p := by
  rw [hirotaD_def, hirotaD_def, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.sub_sub_self him, Nat.sub_sub_self hjn, Nat.choose_symm him, Nat.choose_symm hjn, pow_add]
  calc
    ((-1 : R) ^ i * (-1 : R) ^ j * ((m.choose i * n.choose j : ℕ) : R)) *
        mixedPartial (m - i) (n - j) f p * mixedPartial i j g p
      = ((-1 : R) ^ m * (-1 : R) ^ (m - i)) * ((-1 : R) ^ n * (-1 : R) ^ (n - j)) *
          ((m.choose i * n.choose j : ℕ) : R) *
          mixedPartial i j g p * mixedPartial (m - i) (n - j) f p := by
        rw [neg_one_pow_mul_sub him, neg_one_pow_mul_sub hjn]; ring
    _ = ((-1 : R) ^ m * (-1 : R) ^ n) *
          (((-1 : R) ^ (m - i) * (-1 : R) ^ (n - j) * ((m.choose i * n.choose j : ℕ) : R)) *
            mixedPartial i j g p * mixedPartial (m - i) (n - j) f p) := by ring

/-- Every odd-total-order Hirota operator vanishes identically on the diagonal `g = f`. -/
theorem hirotaD_self_eq_zero_of_odd {m n : ℕ} (h : Odd (m + n)) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f f p = 0 := by
  have hswap := hirotaD_swap m n f f p
  rw [h.neg_one_pow, neg_one_mul] at hswap
  have htwo : (2 : ℝ) • hirotaD m n f f p = 0 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    nth_rw 1 [hswap]; exact neg_add_cancel _
  rw [← inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) (hirotaD m n f f p), htwo, smul_zero]

/-- Diagonal vanishing of `D_x f · f`. -/
theorem hirotaD_one_zero_self (f : ℝ × ℝ → R) (p : ℝ × ℝ) : hirotaD 1 0 f f p = 0 :=
  hirotaD_self_eq_zero_of_odd (m := 1) (n := 0) ⟨0, rfl⟩ f p

/-- Diagonal vanishing of `D_y f · f`. -/
theorem hirotaD_zero_one_self (f : ℝ × ℝ → R) (p : ℝ × ℝ) : hirotaD 0 1 f f p = 0 :=
  hirotaD_self_eq_zero_of_odd (m := 0) (n := 1) ⟨0, rfl⟩ f p

/-- Right unit law: `D_x^m D_y^n f · 1 = ∂_x^m ∂_y^n f`. -/
theorem hirotaD_one_right (m n : ℕ) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f (fun _ ↦ 1) p = mixedPartial m n f p := by
  rw [hirotaD_def, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · simp [mixedPartial_const]
    · intro j hj hjn
      have hsub : n - j ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn)
      simp [mixedPartial_const, hsub]
    · exact fun hn ↦ absurd (Finset.self_mem_range_succ n) hn
  · intro i hi him
    have hsub : m - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) him)
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [mixedPartial_const, hsub]
  · exact fun hm ↦ absurd (Finset.self_mem_range_succ m) hm

/-- Left unit law: `D_x^m D_y^n 1 · g = (-1)^(m + n) ∂_x^m ∂_y^n g`. -/
theorem hirotaD_one_left (m n : ℕ) (g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n (fun _ ↦ 1) g p = (-1 : R) ^ (m + n) * mixedPartial m n g p := by
  rw [hirotaD_swap, hirotaD_one_right]

/-! #### Congruence, Regularity, and Bilinearity -/

/-- Local congruence for `hirotaD` on an open planar domain `Ω`. -/
theorem hirotaD_congrOn {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f₁ f₂ g₁ g₂ : ℝ × ℝ → R} {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hf : EqOn f₁ f₂ Ω) (hg : EqOn g₁ g₂ Ω) :
    hirotaD m n f₁ g₁ p = hirotaD m n f₂ g₂ p := by
  rw [hirotaD_def, hirotaD_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixedPartial_congrOn hΩ hp hf, mixedPartial_congrOn hΩ hp hg]

end HirotaOperator

end PlanarPDE

section HirotaOperator

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- If `f` and `g` are `C^(k + (m + n))` on an open planar domain `Ω`, then `hirotaD m n f g` is
`C^k` on `Ω`. -/
theorem ContDiffOn.hirotaD {k : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → R}
    (m n : ℕ) (hf : ContDiffOn ℝ (k + ((m + n : ℕ) : WithTop ℕ∞)) f Ω)
    (hg : ContDiffOn ℝ (k + ((m + n : ℕ) : WithTop ℕ∞)) g Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ k (PlanarPDE.hirotaD m n f g) Ω := by
  refine ContDiffOn.sum fun i hi ↦ ContDiffOn.sum fun j hj ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle1 : k + ((i + j : ℕ) : WithTop ℕ∞) ≤ k + ((m + n : ℕ) : WithTop ℕ∞) :=
    add_le_add_right (by exact_mod_cast Nat.add_le_add him hjn) k
  have hle2 : k + ((m - i + (n - j) : ℕ) : WithTop ℕ∞) ≤ k + ((m + n : ℕ) : WithTop ℕ∞) :=
    add_le_add_right (by exact_mod_cast Nat.add_le_add (Nat.sub_le m i) (Nat.sub_le n j)) k
  exact (contDiffOn_const.mul ((hf.of_le hle1).mixedPartial i j hΩ)).mul
    ((hg.of_le hle2).mixedPartial (m - i) (n - j) hΩ)

end HirotaOperator

namespace PlanarPDE

section HirotaOperator

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

@[simp] theorem hirotaD_zero_left (m n : ℕ) (g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n (fun _ ↦ 0) g p = 0 := by simp [hirotaD_def, mixedPartial_const]

@[simp] theorem hirotaD_zero_right (m n : ℕ) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f (fun _ ↦ 0) p = 0 := by simp [hirotaD_def, mixedPartial_const]

@[simp] theorem hirotaD_neg_left (m n : ℕ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n (fun q ↦ -f q) g p = -hirotaD m n f g p := by
  simp [hirotaD_def, ← Finset.sum_neg_distrib]

@[simp] theorem hirotaD_neg_right (m n : ℕ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f (fun q ↦ -g q) p = -hirotaD m n f g p := by
  simp [hirotaD_def, ← Finset.sum_neg_distrib]

@[simp] theorem hirotaD_smul_left (m n : ℕ) (c : ℝ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n (fun q ↦ c • f q) g p = c • hirotaD m n f g p := by
  simp [hirotaD_def, Finset.smul_sum]

@[simp] theorem hirotaD_smul_right (m n : ℕ) (c : ℝ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m n f (fun q ↦ c • g q) p = c • hirotaD m n f g p := by
  simp [hirotaD_def, Finset.smul_sum]

private lemma mixedPartial_const_mul {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (c : R)
    {f : ℝ × ℝ → R} (hf : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    mixedPartial m n (fun q ↦ c * f q) p = c * mixedPartial m n f p := by
  have hle : (n : WithTop ℕ∞) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left n m
  have hord : ((m + n : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + (n : WithTop ℕ∞) := Nat.cast_add m n
  have hsnd : EqOn (iteratedPartialSnd n (fun q ↦ c * f q))
      (fun q ↦ c * iteratedPartialSnd n f q) Ω := fun q hq ↦
    iteratedDeriv_const_mul c (contDiffAt_snd_slice hΩ (hf.of_le hle) hq)
  rw [mixedPartial_def, iteratedPartialFst_congrOn hΩ hp hsnd, iteratedPartialFst_def]
  exact iteratedDeriv_const_mul c
    (contDiffAt_fst_slice hΩ ((hord ▸ hf).iteratedPartialSnd n hΩ) hp)

/-- Left `R`-linearity of `hirotaD` under constant multiplication on an open planar domain. -/
theorem hirotaD_const_mul_left {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (c : R)
    {f g : ℝ × ℝ → R} (hf : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n (fun q ↦ c * f q) g p = c * hirotaD m n f g p := by
  rw [hirotaD_def, hirotaD_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : ((i + j : ℕ) : WithTop ℕ∞) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [mixedPartial_const_mul hΩ c (hf.of_le hle) hp]; ring

/-- Right `R`-linearity of `hirotaD` under constant multiplication on an open planar domain. -/
theorem hirotaD_const_mul_right {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (c : R)
    {f g : ℝ × ℝ → R} (hg : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) g Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n f (fun q ↦ c * g q) p = c * hirotaD m n f g p := by
  rw [hirotaD_swap, hirotaD_const_mul_left hΩ c hg hp, mul_left_comm, ← hirotaD_swap]

/-- Left additivity of `hirotaD` on an open planar domain for `C^(m + n)` left arguments. -/
theorem hirotaD_add_left {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f₁ f₂ g : ℝ × ℝ → R} (hf₁ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f₁ Ω)
    (hf₂ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f₂ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n (fun q ↦ f₁ q + f₂ q) g p = hirotaD m n f₁ g p + hirotaD m n f₂ g p := by
  rw [hirotaD_def, hirotaD_def, hirotaD_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : ((i + j : ℕ) : WithTop ℕ∞) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [mixedPartial_add hΩ (hf₁.of_le hle) (hf₂.of_le hle) hp]; ring

/-- Right additivity of `hirotaD` on an open planar domain for `C^(m + n)` right arguments. -/
theorem hirotaD_add_right {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g₁ g₂ : ℝ × ℝ → R} (hg₁ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) g₁ Ω)
    (hg₂ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) g₂ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n f (fun q ↦ g₁ q + g₂ q) p = hirotaD m n f g₁ p + hirotaD m n f g₂ p := by
  rw [hirotaD_swap, hirotaD_add_left hΩ hg₁ hg₂ hp, mul_add, ← hirotaD_swap, ← hirotaD_swap]

/-- Left subtractivity of `hirotaD` on an open planar domain for `C^(m + n)` left arguments. -/
theorem hirotaD_sub_left {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f₁ f₂ g : ℝ × ℝ → R} (hf₁ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f₁ Ω)
    (hf₂ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f₂ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n (fun q ↦ f₁ q - f₂ q) g p = hirotaD m n f₁ g p - hirotaD m n f₂ g p := by
  rw [show (fun q ↦ f₁ q - f₂ q) = fun q ↦ f₁ q + (-f₂ q) from funext fun _ ↦ sub_eq_add_neg _ _,
    hirotaD_add_left hΩ hf₁ hf₂.neg hp, hirotaD_neg_left, sub_eq_add_neg]

/-- Right subtractivity of `hirotaD` on an open planar domain for `C^(m + n)` right arguments. -/
theorem hirotaD_sub_right {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g₁ g₂ : ℝ × ℝ → R} (hg₁ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) g₁ Ω)
    (hg₂ : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) g₂ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n f (fun q ↦ g₁ q - g₂ q) p = hirotaD m n f g₁ p - hirotaD m n f g₂ p := by
  rw [hirotaD_swap, hirotaD_sub_left hΩ hg₁ hg₂ hp, mul_sub, ← hirotaD_swap, ← hirotaD_swap]

/-- Finite-sum linearity of `hirotaD` in its first argument on an open planar domain. -/
theorem hirotaD_sum_left {ι : Type*} (s : Finset ι) {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ι → ℝ × ℝ → R} (g : ℝ × ℝ → R)
    (hf : ∀ k ∈ s, ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) (f k) Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n (fun q ↦ ∑ k ∈ s, f k q) g p = ∑ k ∈ s, hirotaD m n (f k) g p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hft : ∀ k ∈ t, ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) (f k) Ω :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [show (fun q ↦ ∑ k ∈ insert a t, f k q) = fun q ↦ f a q + ∑ k ∈ t, f k q from
      funext fun _ ↦ Finset.sum_insert hat,
      hirotaD_add_left hΩ (hf a (Finset.mem_insert_self a t)) (ContDiffOn.sum hft) hp,
      ih hft, Finset.sum_insert hat]

/-- Finite-sum linearity of `hirotaD` in its second argument on an open planar domain. -/
theorem hirotaD_sum_right {ι : Type*} (s : Finset ι) {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (f : ℝ × ℝ → R) {g : ι → ℝ × ℝ → R}
    (hg : ∀ k ∈ s, ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) (g k) Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n f (fun q ↦ ∑ k ∈ s, g k q) p = ∑ k ∈ s, hirotaD m n f (g k) p := by
  rw [hirotaD_swap, hirotaD_sum_left s hΩ f hg hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (hirotaD_swap m n f (g k) p).symm

/-! #### Step Recurrences, Differentiation, and Shift Characterization -/

/-- Horizontal step recurrence: `D_x^(m+1) D_y^n f · g = D_x^m D_y^n f_x · g - D_x^m D_y^n f · g_x`
for `C^(n + 1)` functions `f` and `g` on an open planar domain `Ω`. -/
theorem hirotaD_succ_fst {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → R} (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f Ω)
    (hg : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD (m + 1) n f g p =
      hirotaD m n (partialFst f) g p - hirotaD m n f (partialFst g) p := by
  rw [hirotaD_def, hirotaD_def, hirotaD_def, Finset.sum_comm,
    Finset.sum_comm (s := Finset.range (m + 1)),
    Finset.sum_comm (s := Finset.range (m + 1)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlej : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hlesub : ((n - j + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ (Nat.sub_le n j)
  set c : R := (-1 : R) ^ (n - j) * (n.choose j : R)
  trans c * ∑ i ∈ Finset.range (m + 1 + 1), (-1 : R) ^ (m + 1 - i) * ((m + 1).choose i : R) *
      mixedPartial i j f p * mixedPartial (m + 1 - i) (n - j) g p
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [c, Nat.cast_mul]; ring
  rw [sum_range_succ_alternating_choose m (fun i ↦ mixedPartial i j f p)
    (fun k ↦ mixedPartial k (n - j) g p), mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mixedPartial_succ_left_of_contDiffOn_snd hΩ (hf.of_le hlej) hp]
    simp only [c, Nat.cast_mul]; ring
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mixedPartial_succ_left_of_contDiffOn_snd hΩ (hg.of_le hlesub) hp]
    simp only [c, Nat.cast_mul]; ring

/-- Vertical step recurrence: `D_x^m D_y^(n+1) f · g = D_x^m D_y^n f_y · g - D_x^m D_y^n f · g_y`,
holding pointwise for all planar maps `f, g : ℝ × ℝ → R`. -/
theorem hirotaD_succ_snd (m n : ℕ) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaD m (n + 1) f g p =
      hirotaD m n (partialSnd f) g p - hirotaD m n f (partialSnd g) p := by
  rw [hirotaD_def, hirotaD_def, hirotaD_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set c : R := (-1 : R) ^ (m - i) * (m.choose i : R)
  trans c * ∑ j ∈ Finset.range (n + 1 + 1), (-1 : R) ^ (n + 1 - j) * ((n + 1).choose j : R) *
      mixedPartial i j f p * mixedPartial (m - i) (n + 1 - j) g p
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [c, Nat.cast_mul]; ring
  rw [sum_range_succ_alternating_choose n (fun j ↦ mixedPartial i j f p)
    (fun k ↦ mixedPartial (m - i) k g p), mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    (rw [mixedPartial_succ_right']; simp only [c, Nat.cast_mul]; ring)

private lemma contDiffOn_one_mixedPartial_of_le {i j k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {h : ℝ × ℝ → R} (hh : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h Ω) (hij : i + j ≤ k) :
    ContDiffOn ℝ 1 (mixedPartial i j h) Ω := by
  have hle : ((i + j + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ hij
  have hord : ((i + j + 1 : ℕ) : WithTop ℕ∞) = 1 + ((i + j : ℕ) : WithTop ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact (hord ▸ hh.of_le hle).mixedPartial i j hΩ

/-- Leibniz rule for `partialFst` of `hirotaD m n f g` on an open planar domain `Ω`. -/
theorem partialFst_hirotaD {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → R} (hf : ContDiffOn ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) f Ω)
    (hg : ContDiffOn ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (hirotaD m n f g) p =
      hirotaD m n (partialFst f) g p + hirotaD m n f (partialFst g) p := by
  rw [partialFst_def]; refine HasDerivAt.deriv ?_
  rw [hirotaD_def, hirotaD_def, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i hi ↦ ?_
  rw [← Finset.sum_add_distrib]; refine HasDerivAt.fun_sum fun j hj ↦ ?_
  have hij1 : i + j ≤ m + n := Nat.add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hij2 : m - i + (n - j) ≤ m + n := Nat.add_le_add (Nat.sub_le m i) (Nat.sub_le n j)
  have hdf := ((contDiffOn_one_mixedPartial_of_le hΩ hf hij1).differentiableAt_fst hΩ le_rfl
    hp).hasDerivAt
  have hdg := ((contDiffOn_one_mixedPartial_of_le hΩ hg hij2).differentiableAt_fst hΩ le_rfl
    hp).hasDerivAt
  rw [← partialFst_def] at hdf hdg
  set c : R := (-1 : R) ^ (m - i) * (-1 : R) ^ (n - j) * ((m.choose i * n.choose j : ℕ) : R)
  convert (hdf.mul hdg).const_mul c using 1
  · ext x; simp only [Pi.mul_apply, mul_assoc]
  · rw [partialFst_mixedPartial hΩ (hf.of_le (by exact_mod_cast Nat.succ_le_succ hij1)) hp,
      partialFst_mixedPartial hΩ (hg.of_le (by exact_mod_cast Nat.succ_le_succ hij2)) hp]; ring

/-- Leibniz rule for `partialSnd` of `hirotaD m n f g` on an open planar domain `Ω`. -/
theorem partialSnd_hirotaD {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → R} (hf : ContDiffOn ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) f Ω)
    (hg : ContDiffOn ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (hirotaD m n f g) p =
      hirotaD m n (partialSnd f) g p + hirotaD m n f (partialSnd g) p := by
  rw [partialSnd_def]; refine HasDerivAt.deriv ?_
  rw [hirotaD_def, hirotaD_def, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i hi ↦ ?_
  rw [← Finset.sum_add_distrib]; refine HasDerivAt.fun_sum fun j hj ↦ ?_
  have hij1 : i + j ≤ m + n := Nat.add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hij2 : m - i + (n - j) ≤ m + n := Nat.add_le_add (Nat.sub_le m i) (Nat.sub_le n j)
  have hdf := ((contDiffOn_one_mixedPartial_of_le hΩ hf hij1).differentiableAt_snd hΩ le_rfl
    hp).hasDerivAt
  have hdg := ((contDiffOn_one_mixedPartial_of_le hΩ hg hij2).differentiableAt_snd hΩ le_rfl
    hp).hasDerivAt
  rw [← partialSnd_def] at hdf hdg
  set c : R := (-1 : R) ^ (m - i) * (-1 : R) ^ (n - j) * ((m.choose i * n.choose j : ℕ) : R)
  convert (hdf.mul hdg).const_mul c using 1
  · ext y; simp only [Pi.mul_apply, mul_assoc]
  · rw [partialSnd_mixedPartial hΩ (hf.of_le (by exact_mod_cast Nat.succ_le_succ hij1)) hp,
      partialSnd_mixedPartial hΩ (hg.of_le (by exact_mod_cast Nat.succ_le_succ hij2)) hp]; ring

private lemma neg_one_pow_real_smul (k : ℕ) (x : R) :
    ((-1 : ℝ) ^ k) • x = (-1 : R) ^ k * x := by
  rw [Algebra.smul_def, map_pow, map_neg, map_one]

/-- **Shift-product characterization of the Hirota bilinear operator**: for `C^(m + n)` maps `f`
and `g` on an open planar domain `Ω` containing `p`, `hirotaD m n f g p` equals the `(m, n)` mixed
partial derivative of `h ↦ f (p.1 + h.1, p.2 + h.2) * g (p.1 - h.1, p.2 - h.2)` at `(0, 0)`. -/
theorem hirotaD_eq_mixedPartial_shift {m n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → R} (hf : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) f Ω)
    (hg : ContDiffOn ℝ ((m + n : ℕ) : WithTop ℕ∞) g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaD m n f g p =
      mixedPartial m n (fun h ↦ f (p.1 + h.1, p.2 + h.2) * g (p.1 - h.1, p.2 - h.2)) (0, 0) := by
  have hle_n : (n : WithTop ℕ∞) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_add_left n m
  have hmem_plus : {s : ℝ | (p.1 + s, p.2) ∈ Ω} ∈ 𝓝 (0 : ℝ) :=
    ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hΩ.mem_nhds hp)
  have hmem_minus : {s : ℝ | (p.1 - s, p.2) ∈ Ω} ∈ 𝓝 (0 : ℝ) :=
    ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hΩ.mem_nhds hp)
  have hsnd_ev :
      (fun s : ℝ ↦ iteratedPartialSnd n
        (fun h : ℝ × ℝ ↦ f (p.1 + h.1, p.2 + h.2) * g (p.1 - h.1, p.2 - h.2)) (s, 0)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ ∑ j ∈ Finset.range (n + 1), ((-1 : R) ^ (n - j) * (n.choose j : R)) *
        (iteratedPartialSnd j f (p.1 + s, p.2) * iteratedPartialSnd (n - j) g (p.1 - s, p.2)) := by
    filter_upwards [hmem_plus, hmem_minus] with s hs_plus hs_minus
    rw [iteratedPartialSnd_def]; dsimp only
    have hcf : ContDiffAt ℝ n (fun t : ℝ ↦ f (p.1 + s, p.2 + t)) 0 :=
      (by simpa using contDiffAt_snd_slice hΩ (hf.of_le hle_n) hs_plus :
        ContDiffAt ℝ n (fun y ↦ f (p.1 + s, y)) (p.2 + 0)).comp 0
        (contDiffAt_const.add contDiffAt_id)
    have hcg : ContDiffAt ℝ n (fun t : ℝ ↦ g (p.1 - s, p.2 - t)) 0 :=
      (by simpa using contDiffAt_snd_slice hΩ (hg.of_le hle_n) hs_minus :
        ContDiffAt ℝ n (fun y ↦ g (p.1 - s, y)) (p.2 - 0)).comp 0
        (contDiffAt_const.sub contDiffAt_id)
    rw [iteratedDeriv_fun_mul hcf hcg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : iteratedDeriv j (fun t : ℝ ↦ f (p.1 + s, p.2 + t)) 0 =
        iteratedPartialSnd j f (p.1 + s, p.2) := by
      simpa [iteratedPartialSnd_def] using
        congr_fun (iteratedDeriv_comp_const_add j (fun y ↦ f (p.1 + s, y)) p.2) 0
    have hj2 : iteratedDeriv (n - j) (fun t : ℝ ↦ g (p.1 - s, p.2 - t)) 0 =
        (-1 : R) ^ (n - j) * iteratedPartialSnd (n - j) g (p.1 - s, p.2) := by
      simpa [iteratedPartialSnd_def, neg_one_pow_real_smul] using
        congr_fun (iteratedDeriv_comp_const_sub (n - j) (fun y ↦ g (p.1 - s, y)) p.2) 0
    rw [hj1, hj2]; ring
  have hFG0 : ∀ j ∈ Finset.range (n + 1),
      ContDiffAt ℝ m (fun s : ℝ ↦ iteratedPartialSnd j f (p.1 + s, p.2)) 0 ∧
      ContDiffAt ℝ m (fun s : ℝ ↦ iteratedPartialSnd (n - j) g (p.1 - s, p.2)) 0 := by
    intro j hj
    have hle_fj : ((m : WithTop ℕ∞) + (j : WithTop ℕ∞)) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) m
    have hle_gj : ((m : WithTop ℕ∞) + ((n - j : ℕ) : WithTop ℕ∞)) ≤ ((m + n : ℕ) : WithTop ℕ∞) := by
      rw [← Nat.cast_add]; exact_mod_cast Nat.add_le_add_left (Nat.sub_le n j) m
    exact ⟨(by simpa using contDiffAt_fst_slice hΩ ((hf.of_le hle_fj).iteratedPartialSnd j hΩ) hp :
        ContDiffAt ℝ m (fun x ↦ iteratedPartialSnd j f (x, p.2)) (p.1 + 0)).comp 0
        (contDiffAt_const.add contDiffAt_id),
      (by simpa using contDiffAt_fst_slice hΩ ((hg.of_le hle_gj).iteratedPartialSnd (n - j) hΩ) hp :
        ContDiffAt ℝ m (fun x ↦ iteratedPartialSnd (n - j) g (x, p.2)) (p.1 - 0)).comp 0
        (contDiffAt_const.sub contDiffAt_id)⟩
  rw [mixedPartial_def, iteratedPartialFst_def]; dsimp only
  rw [hsnd_ev.iteratedDeriv_eq m,
    iteratedDeriv_fun_sum fun j hj ↦ contDiffAt_const.mul ((hFG0 j hj).1.mul (hFG0 j hj).2),
    hirotaD_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hF0, hG0⟩ := hFG0 j hj
  rw [iteratedDeriv_const_mul _ (hF0.mul hG0), iteratedDeriv_fun_mul hF0 hG0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi1 : iteratedDeriv i (fun s : ℝ ↦ iteratedPartialSnd j f (p.1 + s, p.2)) 0 =
      mixedPartial i j f p := by
    simpa [mixedPartial_def, iteratedPartialFst_def] using
      congr_fun (iteratedDeriv_comp_const_add i (fun x ↦ iteratedPartialSnd j f (x, p.2)) p.1) 0
  have hi2 : iteratedDeriv (m - i) (fun s : ℝ ↦ iteratedPartialSnd (n - j) g (p.1 - s, p.2)) 0 =
      (-1 : R) ^ (m - i) * mixedPartial (m - i) (n - j) g p := by
    simpa [mixedPartial_def, iteratedPartialFst_def, neg_one_pow_real_smul] using congr_fun
      (iteratedDeriv_comp_const_sub (m - i) (fun x ↦ iteratedPartialSnd (n - j) g (x, p.2)) p.1) 0
  rw [hi1, hi2, Nat.cast_mul]; ring

end HirotaOperator

/-! ### 3. Non-Vacuity and Sign-Convention Sharpness Witnesses -/

/-- Positive and parity-contrast witness for `hirotaD`: for `f(x, y) = x^2 y + x + 1`, every odd
diagonal operator `D_x(f · f)` and `D_x^2 D_y(f · f)` vanishes everywhere on `ℝ × ℝ`, whereas
`∂_x(f^2)(0, 0) = 2 ≠ 0` and the even pairing `D_x^2(f · f)(0, 1) = 2 ≠ 0`. -/
theorem hirotaD_odd_self_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * p.2 + p.1 + 1
    (∀ p : ℝ × ℝ, hirotaD 1 0 f f p = 0) ∧
    (∀ p : ℝ × ℝ, hirotaD 2 1 f f p = 0) ∧
    partialFst (fun p ↦ f p ^ 2) (0, 0) = 2 ∧
    hirotaD 2 0 f f (0, 1) = 2 := by
  dsimp only
  refine ⟨fun p ↦ hirotaD_self_eq_zero_of_odd (by decide) _ p,
    fun p ↦ hirotaD_self_eq_zero_of_odd (by decide) _ p, ?_, ?_⟩
  · rw [partialFst_def]
    have hlin : (fun x : ℝ ↦ (x ^ 2 * (0 : ℝ) + x + 1) ^ 2) = fun x ↦ (x + 1) * (x + 1) := by
      ext x; ring
    rw [hlin]
    have hd : HasDerivAt (fun x : ℝ ↦ (x + 1) * (x + 1)) (1 * (0 + 1) + (0 + 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const 1).mul ((hasDerivAt_id (0 : ℝ)).add_const 1)
    rw [hd.deriv]
    norm_num
  · have h1 : partialFst (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 + p.1 + 1) (0, 1) = 1 := by
      rw [partialFst_def]
      have hsq : (fun x : ℝ ↦ x ^ 2 * (1 : ℝ) + x + 1) = fun x ↦ x * x + x + 1 := by ext x; ring
      rw [hsq]
      have hd : HasDerivAt (fun x : ℝ ↦ x * x + x + 1) ((1 * 0 + 0 * 1) + 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).add (hasDerivAt_id 0)).add_const 1
      rw [hd.deriv]
      norm_num
    have h2 : iteratedPartialFst 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 + p.1 + 1) (0, 1) = 2 := by
      rw [iteratedPartialFst_succ, show iteratedPartialFst 1
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 + p.1 + 1) =
        partialFst (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 + p.1 + 1) from
        funext (iteratedPartialFst_one _), partialFst_def]
      have hfst : (fun x : ℝ ↦ partialFst (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 + p.1 + 1) (x, 1)) =
          fun x : ℝ ↦ 2 * x + 1 := by
        ext x
        rw [partialFst_def]
        have hsq : (fun s : ℝ ↦ s ^ 2 * (1 : ℝ) + s + 1) = fun s ↦ s * s + s + 1 := by
          ext s; ring
        rw [hsq]
        have hd : HasDerivAt (fun s : ℝ ↦ s * s + s + 1) ((1 * x + x * 1) + 1) x :=
          (((hasDerivAt_id x).mul (hasDerivAt_id x)).add (hasDerivAt_id x)).add_const 1
        rw [hd.deriv]
        ring
      rw [hfst]
      simp
    rw [hirotaD_def]
    simp [Finset.sum_range_succ, h1, h2]

/-- Reversed-sign binomial sharpness witness: replacing `(-1)^(m - i + n - j)` by `(-1)^(i + j)`
at `(m, n) = (1, 0)` on `f(x, y) = x` and `g = 1` gives `-1` rather than `∂_x f = 1`, violating
both the right unit reduction `D_x(f · 1) = ∂_x f` and the positive-shift formula. -/
theorem reversedSignHirotaD_ne_partialFst_witness :
    let f : ℝ × ℝ → ℝ := Prod.fst
    let g : ℝ × ℝ → ℝ := fun _ ↦ 1
    let revD10 : ℝ := ∑ i ∈ Finset.range 2,
      ((-1 : ℝ) ^ i * (Nat.choose 1 i : ℝ)) *
        mixedPartial i 0 f (0, 0) * mixedPartial (1 - i) 0 g (0, 0)
    revD10 = -1 ∧ hirotaD 1 0 f g (0, 0) = 1 ∧ revD10 ≠ partialFst f (0, 0) := by
  dsimp only
  have hrev : (∑ i ∈ Finset.range 2,
      ((-1 : ℝ) ^ i * (Nat.choose 1 i : ℝ)) *
        mixedPartial i 0 Prod.fst (0, 0) * mixedPartial (1 - i) 0 (fun _ ↦ (1 : ℝ)) (0, 0)) =
      -1 := by
    simp [Finset.sum_range_succ]
  refine ⟨hrev, ?_, ?_⟩
  · rw [hirotaD_one_right, mixedPartial_one_zero, partialFst_fst]
  · rw [hrev, partialFst_fst]
    norm_num

end PlanarPDE
