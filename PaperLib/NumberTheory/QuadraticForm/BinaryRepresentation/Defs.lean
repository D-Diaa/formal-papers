module

public import Mathlib.Data.Int.Interval
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection
public import TauCeti.NumberTheory.QuadraticOrder.NormOne

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.Stabilizer

/-!
# Representation Shells, Prime-Norm Forms, and Modular Invariance

Core definitions and basic invariance properties for representation numbers of integral binary
quadratic forms on `TauCeti.BinaryQuadraticForm ℤ`: finite search boxes and representation shells,
discriminant parameters and norm polynomials, modular root finsets and prime-norm forms, imaginary
quadratic order unit counts and automorph stabilizer bounds, bounding-box completeness for positive
definite forms, and `SL(2, ℤ)` and reflection invariance.

## Main declarations

* `TauCeti.BinaryQuadraticForm.reprBound`, `TauCeti.BinaryQuadraticForm.searchBox`,
  `TauCeti.BinaryQuadraticForm.reprShell`, `TauCeti.BinaryQuadraticForm.reprCount`: bounding
  radius `B_f(n)`, search box, representation shell `R_f(n)`, and representation number `r_f(n)`.
* `TauCeti.BinaryQuadraticForm.discrParity`, `TauCeti.BinaryQuadraticForm.discrParam`,
  `TauCeti.BinaryQuadraticForm.normPoly`, `TauCeti.BinaryQuadraticForm.modRootFinset`,
  `TauCeti.BinaryQuadraticForm.primeNormForm`, `TauCeti.BinaryQuadraticForm.equivModRootFinset`,
  `TauCeti.BinaryQuadraticForm.orderUnitCount`: discriminant parameters, norm polynomial `f_D(r)`,
  modular root finset `Z_D(p)`, prime-norm form `P_{D,p,r}`, properly equivalent root subset
  `Z_f^{eq}(p)`, and imaginary quadratic unit count `w(D)`.
* `TauCeti.BinaryQuadraticForm.card_stabilizer_of_isPrimitive`,
  `TauCeti.BinaryQuadraticForm.finite_stabilizer_of_discrim_lt_zero`,
  `TauCeti.BinaryQuadraticForm.card_stabilizer_eq_orderUnitCount_primPart`,
  `TauCeti.BinaryQuadraticForm.card_stabilizer_le_six`: automorph stabilizer order, finiteness, and
  universal bound `≤ 6` for forms of negative discriminant.
* `TauCeti.BinaryQuadraticForm.mem_searchBox_of_eval_eq`,
  `TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef`,
  `TauCeti.BinaryQuadraticForm.eval_eq_zero_iff_of_posDef`,
  `TauCeti.BinaryQuadraticForm.reprCount_zero_of_posDef`,
  `TauCeti.BinaryQuadraticForm.reprCount_smul`,
  `TauCeti.BinaryQuadraticForm.reprCount_reflected`: bounding-box completeness and modular and
  reflection invariance for positive definite forms.
-/

@[expose] public section

open Finset MulAction
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-! ### Finite representation shells and representation numbers -/

/-- The bounding radius `B_f(n) = |a| * (1 + |b|) * n` for integer representations of `n : ℕ`. -/
def reprBound (f : BinaryQuadraticForm ℤ) (n : ℕ) : ℤ := |f.a| * (1 + |f.b|) * (n : ℤ)

/-- Defining formula for `reprBound`. -/
theorem reprBound_def (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reprBound n = |f.a| * (1 + |f.b|) * (n : ℤ) := by rfl

/-- Explicit formula for `reprBound` on a form `⟨a, b, c⟩`. -/
@[simp, grind =] theorem reprBound_mk (a b c : ℤ) (n : ℕ) :
    (⟨a, b, c⟩ : BinaryQuadraticForm ℤ).reprBound n = |a| * (1 + |b|) * (n : ℤ) := by rfl

/-- The representation bounding radius at `n = 0` is `0`. -/
@[simp, grind =] theorem reprBound_zero_right (f : BinaryQuadraticForm ℤ) :
    f.reprBound 0 = 0 := by
  simp [reprBound_def]

/-- The representation bounding radius of the zero form is `0`. -/
@[simp, grind =] theorem reprBound_zero_left (n : ℕ) :
    (0 : BinaryQuadraticForm ℤ).reprBound n = 0 := by simp [reprBound_def]

/-- Negating a form preserves its representation bounding radius. -/
@[simp, grind =] theorem reprBound_neg (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    (-f).reprBound n = f.reprBound n := by simp [reprBound_def]

/-- Reflecting a form preserves its representation bounding radius. -/
@[simp, grind =] theorem reprBound_reflected (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reflected.reprBound n = f.reprBound n := by simp [reprBound_def]

/-- `f.reprBound n` is nonnegative for every form `f` and `n : ℕ`. -/
theorem reprBound_nonneg (f : BinaryQuadraticForm ℤ) (n : ℕ) : 0 ≤ f.reprBound n := by
  rw [reprBound_def]; positivity

/-- The finite integer search box `[-B_f(n), B_f(n)] ×ˢ [-B_f(n), B_f(n)] ⊆ ℤ × ℤ`. -/
def searchBox (f : BinaryQuadraticForm ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-f.reprBound n) (f.reprBound n) ×ˢ Icc (-f.reprBound n) (f.reprBound n)

/-- Defining formula for `searchBox`. -/
theorem searchBox_def (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.searchBox n =
      Icc (-f.reprBound n) (f.reprBound n) ×ˢ Icc (-f.reprBound n) (f.reprBound n) := by rfl

/-- Membership in `f.searchBox n` is equivalent to both coordinates having absolute value at most
`f.reprBound n`. -/
@[simp, grind =] theorem mem_searchBox {f : BinaryQuadraticForm ℤ} {n : ℕ} {v : ℤ × ℤ} :
    v ∈ f.searchBox n ↔ |v.1| ≤ f.reprBound n ∧ |v.2| ≤ f.reprBound n := by
  simp [searchBox_def, abs_le]

/-- At `n = 0`, the search box consists solely of `(0, 0)`. -/
@[simp, grind =] theorem searchBox_zero_right (f : BinaryQuadraticForm ℤ) :
    f.searchBox 0 = {(0, 0)} := by ext ⟨x, y⟩; simp

/-- Reflecting a form preserves `searchBox`. -/
@[simp, grind =] theorem searchBox_reflected (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reflected.searchBox n = f.searchBox n := by simp [searchBox_def]

/-- The origin `(0, 0)` belongs to `f.searchBox n` for every form `f` and `n : ℕ`. -/
theorem zero_mem_searchBox (f : BinaryQuadraticForm ℤ) (n : ℕ) : (0, 0) ∈ f.searchBox n := by
  simp [reprBound_nonneg]

/-- The finite representation shell `{(x, y) ∈ f.searchBox n | f.eval x y = n}`. -/
def reprShell (f : BinaryQuadraticForm ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  {v ∈ f.searchBox n | f.eval v.1 v.2 = (n : ℤ)}

/-- Defining formula for `reprShell`. -/
theorem reprShell_def (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reprShell n = {v ∈ f.searchBox n | f.eval v.1 v.2 = (n : ℤ)} := by rfl

/-- Membership in `f.reprShell n` means lying in `f.searchBox n` and satisfying
`f.eval v.1 v.2 = (n : ℤ)`. -/
@[simp, grind =] theorem mem_reprShell {f : BinaryQuadraticForm ℤ} {n : ℕ} {v : ℤ × ℤ} :
    v ∈ f.reprShell n ↔ v ∈ f.searchBox n ∧ f.eval v.1 v.2 = (n : ℤ) := by
  rw [reprShell_def]; exact mem_filter

/-- Every element of `f.reprShell n` lies in `f.searchBox n`. -/
theorem reprShell_subset_searchBox (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reprShell n ⊆ f.searchBox n := filter_subset _ _

/-- At `n = 0`, the representation shell consists solely of `(0, 0)`. -/
@[simp, grind =] theorem reprShell_zero_right (f : BinaryQuadraticForm ℤ) :
    f.reprShell 0 = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_reprShell, searchBox_zero_right, mem_singleton, Prod.mk.injEq, Nat.cast_zero,
    and_iff_left_iff_imp]
  rintro ⟨rfl, rfl⟩; simp [eval_def]

/-- The representation number `r_f(n) = #(f.reprShell n)`. -/
def reprCount (f : BinaryQuadraticForm ℤ) (n : ℕ) : ℕ := #(f.reprShell n)

/-- Defining formula for `reprCount`. -/
theorem reprCount_def (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reprCount n = #(f.reprShell n) := by rfl

/-- For every form `f`, `f.reprCount 0 = 1`. -/
@[simp, grind =] theorem reprCount_zero_right (f : BinaryQuadraticForm ℤ) :
    f.reprCount 0 = 1 := by
  simp [reprCount_def]

/-- For `n > 0`, the zero form has representation count `0`. -/
@[simp, grind =] theorem reprCount_zero_left_of_pos {n : ℕ} (hn : 0 < n) :
    (0 : BinaryQuadraticForm ℤ).reprCount n = 0 := by
  rw [reprCount_def, reprShell_def, card_eq_zero, filter_eq_empty_iff]
  intro v _; simp only [eval_zero, eq_comm, Int.natCast_eq_zero]; exact hn.ne'

/-- Reflection `f.reflected = ⟨f.a, -f.b, f.c⟩` preserves `reprCount` for all `f` and `n`. -/
@[simp, grind =] theorem reprCount_reflected (f : BinaryQuadraticForm ℤ) (n : ℕ) :
    f.reflected.reprCount n = f.reprCount n := by
  rw [reprCount_def, reprCount_def]
  refine card_nbij' (fun v ↦ (v.1, -v.2)) (fun v ↦ (v.1, -v.2)) ?_ ?_
    (fun ⟨_, _⟩ _ ↦ by simp) (fun ⟨_, _⟩ _ ↦ by simp)
  · intro ⟨x, y⟩ h
    rw [mem_coe, mem_reprShell, mem_searchBox, reprBound_reflected, eval_reflected] at h
    exact mem_coe.mpr (mem_reprShell.mpr
      ⟨mem_searchBox.mpr ⟨h.1.1, by simpa using h.1.2⟩, h.2⟩)
  · intro ⟨x, y⟩ h; rw [mem_coe, mem_reprShell, mem_searchBox] at h
    exact mem_coe.mpr (mem_reprShell.mpr ⟨mem_searchBox.mpr ⟨by simpa using h.1.1,
      by simpa using h.1.2⟩, by simpa [eval_reflected] using h.2⟩)

/-! ### Discriminant parameters, norm polynomials, prime-norm forms, and order unit counts -/

/-- The discriminant parity `b_D ∈ {0, 1}`: `0` if `D ≡ 0 (mod 4)` and `1` otherwise. -/
def discrParity (D : ℤ) : ℤ := if D % 4 = 0 then 0 else 1

/-- Defining formula for `discrParity`. -/
theorem discrParity_def (D : ℤ) : discrParity D = if D % 4 = 0 then 0 else 1 := by rfl

/-- The discriminant parity of `0` is `0`. -/
@[simp, grind =] theorem discrParity_zero : discrParity 0 = 0 := by rfl

/-- Any multiple of `4` has discriminant parity `0`. -/
@[simp, grind =] theorem discrParity_four_mul (k : ℤ) : discrParity (4 * k) = 0 := by
  simp [discrParity_def]

/-- `discrParity D` is idempotent: `discrParity D ^ 2 = discrParity D`. -/
@[simp, grind =] theorem discrParity_sq (D : ℤ) : discrParity D ^ 2 = discrParity D := by
  rw [discrParity_def]; split_ifs <;> norm_num

/-- `discrParity D` equals `0` or `1`. -/
theorem discrParity_eq_zero_or_one (D : ℤ) : discrParity D = 0 ∨ discrParity D = 1 := by
  rw [discrParity_def]; split_ifs <;> simp

/-- When `D % 4 = 0`, `discrParity D = 0`. -/
theorem discrParity_of_emod_four_eq_zero {D : ℤ} (hD : D % 4 = 0) : discrParity D = 0 := by
  rw [discrParity_def, ite_eq_left hD]

/-- When `D % 4 ≠ 0`, `discrParity D = 1`. -/
theorem discrParity_of_emod_four_ne_zero {D : ℤ} (hD : D % 4 ≠ 0) : discrParity D = 1 := by
  rw [discrParity_def, ite_eq_right hD]

/-- The Euclidean discriminant parameter `a_D = (D - b_D) / 4`. -/
def discrParam (D : ℤ) : ℤ := (D - discrParity D) / 4

/-- Defining formula for `discrParam`. -/
theorem discrParam_def (D : ℤ) : discrParam D = (D - discrParity D) / 4 := by rfl

/-- The discriminant parameter of `0` is `0`. -/
@[simp, grind =] theorem discrParam_zero : discrParam 0 = 0 := by rfl

/-- The discriminant parameter of `4 * k` is `k`. -/
@[simp, grind =] theorem discrParam_four_mul (k : ℤ) : discrParam (4 * k) = k := by
  rw [discrParam_def, discrParity_four_mul, sub_zero]; omega

/-- For `D ≡ 0, 1 (mod 4)`, `4 * discrParam D = D - discrParity D`. -/
theorem four_mul_discrParam {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    4 * discrParam D = D - discrParity D := by
  rw [discrParam_def, discrParity_def]; rcases hD with h | h <;> simp [h] <;> omega

/-- The norm polynomial `f_D(r) = r ^ 2 + b_D * r - a_D`. -/
def normPoly (D r : ℤ) : ℤ := r ^ 2 + discrParity D * r - discrParam D

/-- Defining formula for `normPoly`. -/
theorem normPoly_def (D r : ℤ) : normPoly D r = r ^ 2 + discrParity D * r - discrParam D := by rfl

/-- Evaluating `normPoly D` at `0` gives `-discrParam D`. -/
@[simp, grind =] theorem normPoly_zero_right (D : ℤ) : normPoly D 0 = -discrParam D := by
  simp [normPoly_def]

/-- Evaluating `normPoly 0` at `r` gives `r ^ 2`. -/
@[simp, grind =] theorem normPoly_zero_left (r : ℤ) : normPoly 0 r = r ^ 2 := by
  simp [normPoly_def]

/-- For `D ≡ 0, 1 (mod 4)`, `4 * normPoly D r = (2 * r + discrParity D) ^ 2 - D`. -/
theorem four_mul_normPoly {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (r : ℤ) :
    4 * normPoly D r = (2 * r + discrParity D) ^ 2 - D := by
  rw [normPoly_def]; linear_combination -four_mul_discrParam hD - discrParity_sq D

/-- The modular root finset `Z_D(p) = {r ∈ {0, ..., p - 1} | p ∣ f_D(r)}`. -/
def modRootFinset (D : ℤ) (p : ℕ) : Finset ℕ :=
  Finset.filter (fun r : ℕ ↦ (p : ℤ) ∣ normPoly D r) (range p)

/-- Defining formula for `modRootFinset`. -/
theorem modRootFinset_def (D : ℤ) (p : ℕ) :
    modRootFinset D p =
      Finset.filter (fun r : ℕ ↦ (p : ℤ) ∣ normPoly D r) (range p) := by rfl

/-- Membership in `modRootFinset D p` means `r < p` and `(p : ℤ) ∣ normPoly D r`. -/
@[simp, grind =] theorem mem_modRootFinset {D : ℤ} {p r : ℕ} :
    r ∈ modRootFinset D p ↔ r < p ∧ (p : ℤ) ∣ normPoly D r := by simp [modRootFinset_def]

/-- At `p = 0`, `modRootFinset D 0` is empty. -/
@[simp, grind =] theorem modRootFinset_zero (D : ℤ) : modRootFinset D 0 = ∅ := by
  simp [modRootFinset_def]

/-- At `p = 1`, `modRootFinset D 1` is `{0}`. -/
@[simp, grind =] theorem modRootFinset_one (D : ℤ) : modRootFinset D 1 = {0} := by ext r; simp

/-- The prime-norm binary quadratic form `P_{D, p, r} = ⟨p, 2 * r + b_D, f_D(r) / p⟩`. -/
def primeNormForm (D : ℤ) (p : ℕ) (r : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨(p : ℤ), 2 * r + discrParity D, normPoly D r / (p : ℤ)⟩

/-- Defining formula for `primeNormForm`. -/
theorem primeNormForm_def (D : ℤ) (p : ℕ) (r : ℤ) :
    primeNormForm D p r = ⟨(p : ℤ), 2 * r + discrParity D, normPoly D r / (p : ℤ)⟩ := by rfl

/-- The leading coefficient of `primeNormForm D p r` is `(p : ℤ)`. -/
@[simp, grind =] theorem primeNormForm_a (D : ℤ) (p : ℕ) (r : ℤ) :
    (primeNormForm D p r).a = (p : ℤ) := by rfl

/-- The middle coefficient of `primeNormForm D p r` is `2 * r + discrParity D`. -/
@[simp, grind =] theorem primeNormForm_b (D : ℤ) (p : ℕ) (r : ℤ) :
    (primeNormForm D p r).b = 2 * r + discrParity D := by rfl

/-- The third coefficient of `primeNormForm D p r` is `normPoly D r / (p : ℤ)`. -/
@[simp, grind =] theorem primeNormForm_c (D : ℤ) (p : ℕ) (r : ℤ) :
    (primeNormForm D p r).c = normPoly D r / (p : ℤ) := by rfl

/-- Evaluating `primeNormForm D 0 r` yields `⟨0, 2 * r + discrParity D, 0⟩`. -/
@[simp, grind =] theorem primeNormForm_zero (D : ℤ) (r : ℤ) :
    primeNormForm D 0 r = ⟨0, 2 * r + discrParity D, 0⟩ := by simp [primeNormForm_def]

/-- The subset `Z_f^{eq}(p)` of modular roots `r ∈ modRootFinset f.discrim p` whose prime-norm
form `primeNormForm f.discrim p r` is properly `SL(2, ℤ)`-equivalent to `f`. -/
noncomputable def equivModRootFinset (f : BinaryQuadraticForm ℤ) (p : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun r ↦ ∃ γ : SL(2, ℤ), γ • f = primeNormForm f.discrim p r)
    (Classical.decPred _) (modRootFinset f.discrim p)

/-- Defining formula for `equivModRootFinset`. -/
theorem equivModRootFinset_def (f : BinaryQuadraticForm ℤ) (p : ℕ) :
    f.equivModRootFinset p =
      @Finset.filter ℕ (fun r ↦ ∃ γ : SL(2, ℤ), γ • f = primeNormForm f.discrim p r)
        (Classical.decPred _) (modRootFinset f.discrim p) := by rfl

/-- Membership in `f.equivModRootFinset p` means `r ∈ modRootFinset f.discrim p` and `f` is
properly `SL(2, ℤ)`-equivalent to `primeNormForm f.discrim p r`. -/
@[simp, grind =] theorem mem_equivModRootFinset {f : BinaryQuadraticForm ℤ} {p r : ℕ} :
    r ∈ f.equivModRootFinset p ↔
      r ∈ modRootFinset f.discrim p ∧
        ∃ γ : SL(2, ℤ), γ • f = primeNormForm f.discrim p r := by
  rw [equivModRootFinset_def]; exact @Finset.mem_filter ℕ _ (Classical.decPred _) _ _

/-- At `p = 0`, `f.equivModRootFinset 0` is empty. -/
@[simp, grind =] theorem equivModRootFinset_zero (f : BinaryQuadraticForm ℤ) :
    f.equivModRootFinset 0 = ∅ := by ext r; simp

/-- `f.equivModRootFinset p` is contained in `modRootFinset f.discrim p`. -/
theorem equivModRootFinset_subset_modRootFinset (f : BinaryQuadraticForm ℤ) (p : ℕ) :
    f.equivModRootFinset p ⊆ modRootFinset f.discrim p :=
  fun _ hr ↦ (mem_equivModRootFinset.mp hr).1

/-- Proper `SL(2, ℤ)`-equivalence preserves `equivModRootFinset`. -/
@[simp, grind =] theorem equivModRootFinset_smul (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ)
    (p : ℕ) : (γ • f).equivModRootFinset p = f.equivModRootFinset p := by
  ext r; simp only [mem_equivModRootFinset, discrim_smul]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ * γ, by rwa [mul_smul]⟩,
      fun ⟨δ, hδ⟩ ↦ ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

/-- The unit count `w(D)` of an imaginary quadratic order (`6` at `-3`, `4` at `-4`, else `2`). -/
def orderUnitCount (D : ℤ) : ℕ := if D = -3 then 6 else if D = -4 then 4 else 2

/-- Defining formula for `orderUnitCount`. -/
theorem orderUnitCount_def (D : ℤ) :
    orderUnitCount D = if D = -3 then 6 else if D = -4 then 4 else 2 := by rfl

/-- The unit count at discriminant `-3` is `6`. -/
@[simp, grind =] theorem orderUnitCount_neg_three : orderUnitCount (-3) = 6 := by rfl

/-- The unit count at discriminant `-4` is `4`. -/
@[simp, grind =] theorem orderUnitCount_neg_four : orderUnitCount (-4) = 4 := by rfl

/-- Away from `D = -3` and `D = -4`, `orderUnitCount D = 2`. -/
theorem orderUnitCount_of_ne {D : ℤ} (h3 : D ≠ -3) (h4 : D ≠ -4) : orderUnitCount D = 2 := by
  simp [orderUnitCount_def, h3, h4]

/-- For `D < -4`, `orderUnitCount D = 2`. -/
theorem orderUnitCount_of_lt_neg_four {D : ℤ} (hD : D < -4) : orderUnitCount D = 2 :=
  orderUnitCount_of_ne (by omega) (by omega)

/-- `2 ≤ orderUnitCount D` for all `D : ℤ`. -/
theorem two_le_orderUnitCount (D : ℤ) : 2 ≤ orderUnitCount D := by
  rw [orderUnitCount_def]; split_ifs <;> omega

/-- `orderUnitCount D ≤ 6` for all `D : ℤ`. -/
theorem orderUnitCount_le_six (D : ℤ) : orderUnitCount D ≤ 6 := by
  rw [orderUnitCount_def]; split_ifs <;> omega

/-- `orderUnitCount D` equals `Nat.card (QuadraticOrder.toSubalgebra D hD)ˣ` for `D < 0`. -/
theorem card_units_toSubalgebra_eq_orderUnitCount {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hneg : D < 0) : Nat.card (QuadraticOrder.toSubalgebra D hD)ˣ = orderUnitCount D := by
  rw [orderUnitCount_def]; exact QuadraticOrder.card_units_of_neg D hD hneg

/-- `orderUnitCount D` equals `Nat.card (QuadraticOrder.normOneUnits D hD)` for `D < 0`. -/
theorem card_normOneUnits_eq_orderUnitCount {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hneg : D < 0) : Nat.card (QuadraticOrder.normOneUnits D hD) = orderUnitCount D := by
  rw [orderUnitCount_def]; exact QuadraticOrder.card_normOneUnits_of_neg D hD hneg

/-- For primitive `f` with `f.discrim < 0`,
`Nat.card (stabilizer SL(2, ℤ) f) = orderUnitCount f.discrim`. -/
theorem card_stabilizer_of_isPrimitive {f : BinaryQuadraticForm ℤ} (hf : f.IsPrimitive)
    (hD : f.discrim < 0) : Nat.card (stabilizer SL(2, ℤ) f) = orderUnitCount f.discrim :=
  (Nat.card_congr (stabilizerEquivNormOneUnits hf rfl).toEquiv).trans
    (card_normOneUnits_eq_orderUnitCount f.discrim_emod_four_eq_zero_or_one hD)

private theorem ne_zero_of_discrim_lt_zero {f : BinaryQuadraticForm ℤ} (hD : f.discrim < 0) :
    f ≠ 0 := by rintro rfl; simp [discrim_def, _root_.discrim] at hD

private theorem primPart_discrim_lt_zero {f : BinaryQuadraticForm ℤ} (hD : f.discrim < 0) :
    f.primPart.discrim < 0 := by
  have hc : 0 < (f.content : ℤ) ^ 2 :=
    pow_pos (Int.natCast_pos.mpr (f.content_pos_iff.mpr (ne_zero_of_discrim_lt_zero hD))) 2
  nlinarith [f.discrim_eq_content_sq_mul]

/-- For `f.discrim < 0`, `MulAction.stabilizer SL(2, ℤ) f` is finite. -/
theorem finite_stabilizer_of_discrim_lt_zero {f : BinaryQuadraticForm ℤ} (hD : f.discrim < 0) :
    Finite (stabilizer SL(2, ℤ) f) := by
  rw [← stabilizer_primPart f]
  have hprim := f.isPrimitive_primPart (ne_zero_of_discrim_lt_zero hD)
  have : Finite (QuadraticOrder.normOneUnits f.primPart.discrim
      f.primPart.discrim_emod_four_eq_zero_or_one) :=
    QuadraticOrder.finite_normOneUnits_of_neg _ _ (primPart_discrim_lt_zero hD)
  exact Finite.of_equiv _ (stabilizerEquivNormOneUnits hprim rfl).symm.toEquiv

/-- For `f.discrim < 0`,
`Nat.card (stabilizer SL(2, ℤ) f) = orderUnitCount f.primPart.discrim`. -/
theorem card_stabilizer_eq_orderUnitCount_primPart {f : BinaryQuadraticForm ℤ}
    (hD : f.discrim < 0) :
    Nat.card (stabilizer SL(2, ℤ) f) = orderUnitCount f.primPart.discrim := by
  rw [← stabilizer_primPart f]
  exact card_stabilizer_of_isPrimitive (f.isPrimitive_primPart (ne_zero_of_discrim_lt_zero hD))
    (primPart_discrim_lt_zero hD)

/-- For `f.discrim < 0`, `Nat.card (stabilizer SL(2, ℤ) f) ≤ 6`. -/
theorem card_stabilizer_le_six {f : BinaryQuadraticForm ℤ} (hD : f.discrim < 0) :
    Nat.card (stabilizer SL(2, ℤ) f) ≤ 6 := by
  rw [card_stabilizer_eq_orderUnitCount_primPart hD]; exact orderUnitCount_le_six _

/-! ### Bounding-box completeness and modular invariance -/

private theorem four_mul_a_mul_eval (f : BinaryQuadraticForm ℤ) (x y : ℤ) :
    4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 := by
  simp only [eval_def, discrim_def, _root_.discrim]; ring

/-- Every integer representation `f.eval x y = n` by positive definite `f` lies in `f.searchBox n`.
-/
theorem mem_searchBox_of_eval_eq {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {x y : ℤ} {n : ℕ} (hxy : f.eval x y = (n : ℤ)) : (x, y) ∈ f.searchBox n := by
  have h4 := four_mul_a_mul_eval f x y; rw [hxy] at h4
  have hD3 : f.discrim ≤ -3 := by have := f.discrim_emod_four_eq_zero_or_one; omega
  have hy_bound : 3 * y ^ 2 ≤ 4 * f.a * (n : ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_right (by omega : (3 : ℤ) ≤ -f.discrim) (sq_nonneg y),
      sq_nonneg (2 * f.a * x + f.b * y)]
  have hy_sq : y ^ 2 ≤ (f.a * (n : ℤ)) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, mul_zero] at hy_bound ⊢; nlinarith [sq_nonneg y]
    · by_cases han1 : f.a * (n : ℤ) = 1
      · rw [han1]; have : 3 * y ^ 2 ≤ 4 := by nlinarith
        omega
      · have : 1 ≤ f.a * (n : ℤ) := mul_pos ha (by omega)
        have : 2 ≤ f.a * (n : ℤ) := by omega
        nlinarith
  have hy_abs : |y| ≤ f.a * (n : ℤ) := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ f.a * (n : ℤ))] using sq_le_sq.mp hy_sq
  have ha_abs : |f.a| = f.a := abs_of_pos ha
  have hy_le : |y| ≤ f.reprBound n := by
    calc |y| ≤ f.a * (1 * (n : ℤ)) := by simpa using hy_abs
      _ ≤ f.a * ((1 + |f.b|) * (n : ℤ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg f.b]) (Nat.cast_nonneg n)) ha.le
      _ = f.reprBound n := by rw [reprBound_def, ha_abs]; ring
  have hlin_sq : (2 * f.a * x + f.b * y) ^ 2 ≤ (2 * f.a * (n : ℤ)) ^ 2 := by
    have hle1 : (2 * f.a * x + f.b * y) ^ 2 ≤ 4 * f.a * (n : ℤ) := by
      nlinarith [mul_nonneg (by omega : 0 ≤ -f.discrim) (sq_nonneg y)]
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hle1
    · have : 1 ≤ f.a * (n : ℤ) := mul_pos ha (by omega)
      nlinarith
  have hlin_abs : |2 * f.a * x + f.b * y| ≤ 2 * f.a * (n : ℤ) := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ 2 * f.a * (n : ℤ))] using sq_le_sq.mp hlin_sq
  have htri : 2 * f.a * |x| ≤ |2 * f.a * x + f.b * y| + |f.b| * |y| := by
    calc 2 * f.a * |x| = |2 * f.a * x| := by rw [abs_mul, abs_of_pos (by omega : 0 < 2 * f.a)]
      _ = |(2 * f.a * x + f.b * y) - f.b * y| := by ring_nf
      _ ≤ |2 * f.a * x + f.b * y| + |f.b * y| := abs_sub _ _
      _ = |2 * f.a * x + f.b * y| + |f.b| * |y| := by rw [abs_mul]
  have hby := mul_le_mul_of_nonneg_left hy_abs (abs_nonneg f.b)
  have h2x : 2 * |x| ≤ (2 + |f.b|) * (n : ℤ) :=
    le_of_mul_le_mul_left (by linarith : f.a * (2 * |x|) ≤ f.a * ((2 + |f.b|) * (n : ℤ))) ha
  have h2B : (2 + |f.b|) * (n : ℤ) ≤ 2 * f.reprBound n := by
    calc (2 + |f.b|) * (n : ℤ) ≤ 1 * (2 * (1 + |f.b|) * (n : ℤ)) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (by linarith [abs_nonneg f.b]) (Nat.cast_nonneg n)
      _ ≤ f.a * (2 * (1 + |f.b|) * (n : ℤ)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 2 * f.reprBound n := by rw [reprBound_def, ha_abs]; ring
  have hx_le : |x| ≤ f.reprBound n := by omega
  exact mem_searchBox.mpr ⟨hx_le, hy_le⟩

/-- **Bounding-box completeness**: for positive definite `f`,
`v ∈ f.reprShell n ↔ f.eval v.1 v.2 = n`. -/
theorem mem_reprShell_iff_of_posDef {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {n : ℕ} {v : ℤ × ℤ} :
    v ∈ f.reprShell n ↔ f.eval v.1 v.2 = (n : ℤ) :=
  ⟨fun hv ↦ (mem_reprShell.mp hv).2,
    fun hv ↦ mem_reprShell.mpr ⟨mem_searchBox_of_eval_eq ha hD hv, hv⟩⟩

/-- Positive definite `f` vanishes at `(x, y)` if and only if `x = 0 ∧ y = 0`. -/
theorem eval_eq_zero_iff_of_posDef {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {x y : ℤ} : f.eval x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [reprShell_zero_right] using (mem_reprShell_iff_of_posDef ha hD (n := 0) (v := (x, y))).symm

/-- For positive definite `f`, `f.reprCount 0 = 1`. -/
theorem reprCount_zero_of_posDef {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0) :
    f.reprCount 0 = 1 := by
  have heq : f.reprShell 0 = {(0, 0)} := by
    ext ⟨x, y⟩
    rw [mem_reprShell_iff_of_posDef ha hD, Nat.cast_zero, eval_eq_zero_iff_of_posDef ha hD,
      mem_singleton, Prod.mk.injEq]
  simp [reprCount_def, heq]

/-- For positive definite `f`, `0 < f.reprCount n ↔ ∃ x y : ℤ, f.eval x y = n`. -/
theorem reprCount_pos_iff_of_posDef {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {n : ℕ} :
    0 < f.reprCount n ↔ ∃ x y : ℤ, f.eval x y = (n : ℤ) := by
  rw [reprCount_def, card_pos, Finset.Nonempty]
  simp only [Prod.exists, mem_reprShell_iff_of_posDef ha hD]

/-- For positive definite `f`, `f.reprCount n = 0 ↔ ∀ x y : ℤ, f.eval x y ≠ n`. -/
theorem reprCount_eq_zero_iff_of_posDef {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {n : ℕ} :
    f.reprCount n = 0 ↔ ∀ x y : ℤ, f.eval x y ≠ (n : ℤ) := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, reprCount_pos_iff_of_posDef ha hD]
  push Not; rfl

private def smulCoord (γ : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (γ 1 1 * v.1 - γ 0 1 * v.2, -γ 1 0 * v.1 + γ 0 0 * v.2)

private theorem smulCoord_inv_smulCoord (γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    smulCoord γ⁻¹ (smulCoord γ v) = v := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  ext <;>
    simp only [smulCoord, Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_zero_one, Matrix.SpecialLinearGroup.inv_apply_one_zero,
      Matrix.SpecialLinearGroup.inv_apply_one_one]
  · linear_combination v.1 * hdet
  · linear_combination v.2 * hdet

/-- **Modular invariance**: for positive definite `f` and `γ ∈ SL(2, ℤ)`,
`(γ • f).reprCount n = f.reprCount n`. -/
theorem reprCount_smul {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    (γ : SL(2, ℤ)) (n : ℕ) : (γ • f).reprCount n = f.reprCount n := by
  set N : ℕ := (-f.discrim).toNat; have : NeZero N := ⟨by omega⟩
  have ha' : 0 < (γ • f).a :=
    (mem_posDef.mp ((posDef N).smul_mem γ (mem_posDef.mpr ⟨by omega, ha⟩))).2
  have hD' : (γ • f).discrim < 0 := by simpa using hD
  rw [reprCount_def, reprCount_def]
  refine card_nbij' (smulCoord γ) (smulCoord γ⁻¹) ?_ ?_
    (fun v _ ↦ smulCoord_inv_smulCoord γ v)
    (fun v _ ↦ by simpa using smulCoord_inv_smulCoord γ⁻¹ v)
  · intro v hv; rw [mem_coe, mem_reprShell_iff_of_posDef ha' hD', eval_smul] at hv
    exact mem_coe.mpr ((mem_reprShell_iff_of_posDef ha hD).mpr hv)
  · intro v hv; rw [mem_coe, mem_reprShell_iff_of_posDef ha hD] at hv
    rw [mem_coe, mem_reprShell_iff_of_posDef ha' hD', eval_smul]
    have hinv := smulCoord_inv_smulCoord γ⁻¹ v; rw [inv_inv] at hinv
    simpa [smulCoord] using (congrArg (fun w : ℤ × ℤ ↦ f.eval w.1 w.2) hinv).trans hv

end TauCeti.BinaryQuadraticForm
