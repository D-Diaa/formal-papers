/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Schur–Ostrowski Characterization and Box-Constrained Simplex Extrema

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.MajorizedBy`, `TauCeti.incSort`,
`TauCeti.decSort`, `TauCeti.robinHood`, `TauCeti.exists_antitone_robinHood_chain_of_majorizedBy`)
and `PaperLib.Analysis.Convex.SchurConvex` (`Majorization.IsSchurConvexOn`), this module
develops the full Schur–Ostrowski characterization and box-constrained simplex extrema on
`Fin n → ℝ`:

1. **Symmetry, Schur-convexity, and Schur-concavity**: `Majorization.IsSymmetricOn`,
   `Majorization.IsSchurConcaveOn`, algebraic closure properties, negation duality, implied
   permutation symmetry on permutation-invariant domains, monotone/antitone postcomposition, and
   separable convex/concave sums via Karamata's inequality.
2. **Coordinate partial derivatives and the Schur–Ostrowski criterion (Marshall–Olkin 3.A.4)**:
   `Majorization.coordDeriv`, its bridge to `fderiv ℝ h x (Pi.single i 1)`, the full `iff`
   characterization `Majorization.isSchurConvexOn_pi_iff` and
   `Majorization.isSchurConcaveOn_pi_iff` for differentiable (and `C^1`) functions on open convex
   product domains `J^n`, and sufficient conditions on arbitrary convex product domains `J^n`
   (not necessarily open).
3. **Box-constrained simplex extremal majorization**: for `a < b` and `c ∈ [n a, n b)`, the
   uniform center `Majorization.boxSimplexCenter` is majorized by every point of
   `Majorization.boxSimplexSet n a b c`, while `Majorization.boxSimplexExtreme` majorizes every
   point of `Majorization.boxSimplexSet n a b c`, yielding explicit global extrema for all
   Schur-convex and Schur-concave functions on the box-constrained simplex.
4. **Non-vacuity and separation witnesses**: the non-separable Schur-concave product `x 0 * x 1`
   on `Fin 2 → ℝ`, and a smooth symmetric function on `(0, ∞)^3` that is neither Schur-convex nor
   Schur-concave because its Schur–Ostrowski expression takes both positive and negative signs.

## Main declarations

* `Majorization.IsSymmetricOn`, `Majorization.IsSchurConcaveOn`,
  `Majorization.isSchurConcaveOn_iff_neg`, `Majorization.IsSchurConvexOn.isSymmetricOn`,
  `Majorization.IsSchurConcaveOn.isSymmetricOn`, `Majorization.IsSchurConvexOn.comp_monotoneOn`,
  `Majorization.IsSchurConvexOn.comp_antitoneOn`, `Majorization.isSchurConvexOn_sum_of_convexOn`,
  `Majorization.isSchurConcaveOn_sum_of_concaveOn`
* `Majorization.coordDeriv`, `Majorization.HasDerivAt.coordDeriv_eq`,
  `Majorization.coordDeriv_eq_fderiv_single`, `Majorization.isSchurConvexOn_pi_iff`,
  `Majorization.isSchurConcaveOn_pi_iff`, `Majorization.isSchurConvexOn_pi_iff_of_contDiffOn`,
  `Majorization.isSchurConcaveOn_pi_iff_of_contDiffOn`,
  `Majorization.isSchurConvexOn_pi_of_coordDeriv`,
  `Majorization.isSchurConcaveOn_pi_of_coordDeriv`,
  `Majorization.isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior`,
  `Majorization.isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior`
* `Majorization.boxSimplexSet`, `Majorization.boxSimplexCenter`,
  `Majorization.boxSimplexUpperCount`, `Majorization.boxSimplexMidVal`,
  `Majorization.boxSimplexExtreme`, `Majorization.boxSimplexUpperCount_lt`,
  `Majorization.boxSimplexMidVal_mem_Ico`, `Majorization.monotone_boxSimplexExtreme`,
  `Majorization.boxSimplexCenter_mem`, `Majorization.boxSimplexExtreme_mem`,
  `Majorization.majorizedBy_of_sum_eq`, `Majorization.majorizedBy_boxSimplexCenter`,
  `Majorization.majorizedBy_boxSimplexExtreme`,
  `Majorization.IsSchurConvexOn.le_boxSimplexExtreme`,
  `Majorization.IsSchurConvexOn.boxSimplexCenter_le`,
  `Majorization.IsSchurConcaveOn.boxSimplexExtreme_le`,
  `Majorization.IsSchurConcaveOn.le_boxSimplexCenter`
* `Majorization.isSchurConcaveOn_mul_fin2`,
  `Majorization.exists_symmetric_smooth_neither_schurConvex_nor_schurConcave`
-/

public section

open Finset Function Filter Topology TauCeti

namespace Majorization

/-! ### 1. Symmetry, Schur-convexity, and Schur-concavity -/

section BasicDefinitions

variable {n : ℕ} {s t : Set (Fin n → ℝ)} {h h₁ h₂ : (Fin n → ℝ) → ℝ}

/-- A function `h : (Fin n → ℝ) → ℝ` is *symmetric on `s`* if `h (x ∘ σ) = h x` for every
`x ∈ s` and every permutation `σ : Equiv.Perm (Fin n)`. -/
def IsSymmetricOn (s : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), h (x ∘ σ) = h x

theorem isSymmetricOn_def :
    IsSymmetricOn s h ↔ ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), h (x ∘ σ) = h x := by
  rw [IsSymmetricOn]

@[simp, grind =]
theorem isSymmetricOn_iff :
    IsSymmetricOn s h ↔ ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), h (x ∘ σ) = h x :=
  isSymmetricOn_def

/-- A function `h : (Fin n → ℝ) → ℝ` is *Schur-concave on `s`* if `x ≺ y` (`MajorizedBy x y`)
implies `h y ≤ h x` for all `x, y ∈ s`. -/
def IsSchurConcaveOn (s : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → MajorizedBy x y → h y ≤ h x

theorem isSchurConcaveOn_def :
    IsSchurConcaveOn s h ↔ ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → MajorizedBy x y → h y ≤ h x := by
  rw [IsSchurConcaveOn]

@[simp, grind =]
theorem isSchurConcaveOn_iff :
    IsSchurConcaveOn s h ↔ ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → MajorizedBy x y → h y ≤ h x :=
  isSchurConcaveOn_def

namespace IsSymmetricOn

theorem mono (hh : IsSymmetricOn s h) (hts : t ⊆ s) : IsSymmetricOn t h :=
  isSymmetricOn_def.mpr fun _ hx σ ↦ isSymmetricOn_def.mp hh (hts hx) σ

theorem add (hh₁ : IsSymmetricOn s h₁) (hh₂ : IsSymmetricOn s h₂) : IsSymmetricOn s (h₁ + h₂) :=
  isSymmetricOn_def.mpr fun _ hx σ ↦ by
    simp only [Pi.add_apply, isSymmetricOn_def.mp hh₁ hx σ, isSymmetricOn_def.mp hh₂ hx σ]

theorem neg (hh : IsSymmetricOn s h) : IsSymmetricOn s (-h) :=
  isSymmetricOn_def.mpr fun _ hx σ ↦ by
    simp only [Pi.neg_apply, isSymmetricOn_def.mp hh hx σ]

theorem sub (hh₁ : IsSymmetricOn s h₁) (hh₂ : IsSymmetricOn s h₂) : IsSymmetricOn s (h₁ - h₂) :=
  isSymmetricOn_def.mpr fun _ hx σ ↦ by
    simp only [Pi.sub_apply, isSymmetricOn_def.mp hh₁ hx σ, isSymmetricOn_def.mp hh₂ hx σ]

theorem const_smul (hh : IsSymmetricOn s h) (c : ℝ) : IsSymmetricOn s (c • h) :=
  isSymmetricOn_def.mpr fun _ hx σ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, isSymmetricOn_def.mp hh hx σ]

theorem comp (hh : IsSymmetricOn s h) (g : ℝ → ℝ) : IsSymmetricOn s (g ∘ h) :=
  isSymmetricOn_def.mpr fun _ hx σ ↦ by
    simp only [Function.comp_apply, isSymmetricOn_def.mp hh hx σ]

theorem const (c : ℝ) : IsSymmetricOn s (fun _ ↦ c) :=
  isSymmetricOn_def.mpr fun _ _ _ ↦ rfl

end IsSymmetricOn

/-- `h` is Schur-concave on `s` if and only if `-h` is Schur-convex on `s`. -/
theorem isSchurConcaveOn_iff_neg : IsSchurConcaveOn s h ↔ IsSchurConvexOn s (-h) := by
  simp only [isSchurConcaveOn_iff, isSchurConvexOn_iff, Pi.neg_apply, neg_le_neg_iff]

/-- `h` is Schur-convex on `s` if and only if `-h` is Schur-concave on `s`. -/
theorem isSchurConvexOn_iff_neg : IsSchurConvexOn s h ↔ IsSchurConcaveOn s (-h) := by
  simp only [isSchurConcaveOn_iff, isSchurConvexOn_iff, Pi.neg_apply, neg_le_neg_iff]

namespace IsSchurConvexOn

theorem mono (hh : IsSchurConvexOn s h) (hts : t ⊆ s) : IsSchurConvexOn t h :=
  (isSchurConvexOn_def _ _).mpr fun _ _ hx hy hxy ↦
    (isSchurConvexOn_def _ _).mp hh (hts hx) (hts hy) hxy

theorem neg (hh : IsSchurConvexOn s h) : IsSchurConcaveOn s (-h) :=
  isSchurConvexOn_iff_neg.mp hh

theorem add (hh₁ : IsSchurConvexOn s h₁) (hh₂ : IsSchurConvexOn s h₂) :
    IsSchurConvexOn s (h₁ + h₂) :=
  (isSchurConvexOn_def _ _).mpr fun _ _ hx hy hxy ↦
    add_le_add ((isSchurConvexOn_def _ _).mp hh₁ hx hy hxy)
      ((isSchurConvexOn_def _ _).mp hh₂ hx hy hxy)

theorem const_smul (hh : IsSchurConvexOn s h) {c : ℝ} (hc : 0 ≤ c) :
    IsSchurConvexOn s (c • h) :=
  (isSchurConvexOn_def _ _).mpr fun _ _ hx hy hxy ↦
    mul_le_mul_of_nonneg_left ((isSchurConvexOn_def _ _).mp hh hx hy hxy) hc

theorem const (c : ℝ) : IsSchurConvexOn s (fun _ ↦ c) :=
  (isSchurConvexOn_def _ _).mpr fun _ _ _ _ _ ↦ le_rfl

/-- Every Schur-convex function on a permutation-invariant set is symmetric on that set. -/
theorem isSymmetricOn (hh : IsSchurConvexOn s h)
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s) :
    IsSymmetricOn s h :=
  isSymmetricOn_def.mpr fun x hx σ ↦ le_antisymm
    ((isSchurConvexOn_def _ _).mp hh (hperm hx σ) hx ((MajorizedBy.refl x).comp_perm_left σ))
    ((isSchurConvexOn_def _ _).mp hh hx (hperm hx σ) ((MajorizedBy.refl x).comp_perm_right σ))

/-- Postcomposing a Schur-convex function with a nondecreasing function preserves
Schur-convexity. -/
theorem comp_monotoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConvexOn s h)
    (hg : MonotoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConvexOn s (g ∘ h) :=
  (isSchurConvexOn_def _ _).mpr fun _ _ hx hy hxy ↦
    hg (hmap hx) (hmap hy) ((isSchurConvexOn_def _ _).mp hh hx hy hxy)

/-- Postcomposing a Schur-convex function with a nonincreasing function yields a Schur-concave
function. -/
theorem comp_antitoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConvexOn s h)
    (hg : AntitoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConcaveOn s (g ∘ h) :=
  isSchurConcaveOn_def.mpr fun _ _ hx hy hxy ↦
    hg (hmap hx) (hmap hy) ((isSchurConvexOn_def _ _).mp hh hx hy hxy)

end IsSchurConvexOn

namespace IsSchurConcaveOn

theorem mono (hh : IsSchurConcaveOn s h) (hts : t ⊆ s) : IsSchurConcaveOn t h :=
  isSchurConcaveOn_def.mpr fun _ _ hx hy hxy ↦ isSchurConcaveOn_def.mp hh (hts hx) (hts hy) hxy

theorem neg (hh : IsSchurConcaveOn s h) : IsSchurConvexOn s (-h) :=
  isSchurConcaveOn_iff_neg.mp hh

theorem add (hh₁ : IsSchurConcaveOn s h₁) (hh₂ : IsSchurConcaveOn s h₂) :
    IsSchurConcaveOn s (h₁ + h₂) :=
  isSchurConcaveOn_def.mpr fun _ _ hx hy hxy ↦
    add_le_add (isSchurConcaveOn_def.mp hh₁ hx hy hxy) (isSchurConcaveOn_def.mp hh₂ hx hy hxy)

theorem const_smul (hh : IsSchurConcaveOn s h) {c : ℝ} (hc : 0 ≤ c) :
    IsSchurConcaveOn s (c • h) :=
  isSchurConcaveOn_def.mpr fun _ _ hx hy hxy ↦
    mul_le_mul_of_nonneg_left (isSchurConcaveOn_def.mp hh hx hy hxy) hc

theorem const (c : ℝ) : IsSchurConcaveOn s (fun _ ↦ c) :=
  isSchurConcaveOn_def.mpr fun _ _ _ _ _ ↦ le_rfl

/-- Every Schur-concave function on a permutation-invariant set is symmetric on that set. -/
theorem isSymmetricOn (hh : IsSchurConcaveOn s h)
    (hperm : ∀ ⦃x : Fin n → ℝ⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s) :
    IsSymmetricOn s h := by
  have hsym := hh.neg.isSymmetricOn hperm
  simpa [neg_neg] using hsym.neg

/-- Postcomposing a Schur-concave function with a nondecreasing function preserves
Schur-concavity. -/
theorem comp_monotoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConcaveOn s h)
    (hg : MonotoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConcaveOn s (g ∘ h) :=
  isSchurConcaveOn_def.mpr fun _ _ hx hy hxy ↦
    hg (hmap hy) (hmap hx) (isSchurConcaveOn_def.mp hh hx hy hxy)

/-- Postcomposing a Schur-concave function with a nonincreasing function yields a Schur-convex
function. -/
theorem comp_antitoneOn {u : Set ℝ} {g : ℝ → ℝ} (hh : IsSchurConcaveOn s h)
    (hg : AntitoneOn g u) (hmap : Set.MapsTo h s u) : IsSchurConvexOn s (g ∘ h) :=
  (isSchurConvexOn_def _ _).mpr fun _ _ hx hy hxy ↦
    hg (hmap hy) (hmap hx) (isSchurConcaveOn_def.mp hh hx hy hxy)

end IsSchurConcaveOn

/-- Separable sums of a convex function on `J` are Schur-convex on `J^n` (Karamata's inequality). -/
theorem isSchurConvexOn_sum_of_convexOn {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) (fun x ↦ ∑ i, f (x i)) :=
  (isSchurConvexOn_def _ _).mpr fun _ _ _ hy hxy ↦
    hxy.sum_comp_le_of_convexOn hf fun i ↦ hy i (Set.mem_univ i)

/-- Separable sums of a concave function on `J` are Schur-concave on `J^n`. -/
theorem isSchurConcaveOn_sum_of_concaveOn {J : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ J f) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) (fun x ↦ ∑ i, f (x i)) :=
  isSchurConcaveOn_def.mpr fun _ _ _ hy hxy ↦
    hxy.sum_comp_ge_of_concaveOn hf fun i ↦ hy i (Set.mem_univ i)

end BasicDefinitions

/-! ### 2. Coordinate partial derivatives and the Schur–Ostrowski criterion -/

section SchurOstrowski

variable {n : ℕ}

/-- The `i`-th coordinate partial derivative of `h : (Fin n → ℝ) → ℝ` at `x`, defined as the
one-dimensional derivative `deriv (fun t ↦ h (Function.update x i t)) (x i)`. -/
noncomputable def coordDeriv (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i)

theorem coordDeriv_def (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordDeriv h i x = deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) := by
  rw [coordDeriv]

@[simp]
theorem coordDeriv_apply (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordDeriv h i x = deriv (fun t : ℝ ↦ h (Function.update x i t)) (x i) :=
  coordDeriv_def h i x

/-- If `t ↦ h (Function.update x i t)` has derivative `d` at `x i`, then `coordDeriv h i x = d`. -/
theorem HasDerivAt.coordDeriv_eq {h : (Fin n → ℝ) → ℝ} {i : Fin n} {x : Fin n → ℝ} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ h (Function.update x i t)) d (x i)) :
    coordDeriv h i x = d := by
  rw [coordDeriv_def, hd.deriv]

/-- For a Fréchet-differentiable function `h` at `x`, the `i`-th coordinate partial derivative
equals `fderiv ℝ h x (Pi.single i 1)`. -/
theorem coordDeriv_eq_fderiv_single {h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordDeriv h i x = fderiv ℝ h x (Pi.single i 1) := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ h (Function.update x i t))
      (fderiv ℝ h x (Pi.single i 1)) (x i) := by
    have hupd : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) :=
      hasDerivAt_update x i (x i)
    have hf : HasFDerivAt h (fderiv ℝ h x) (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using hh.hasFDerivAt
    exact hf.comp_hasDerivAt (x i) hupd
  exact HasDerivAt.coordDeriv_eq hcomp

theorem coordDeriv_neg (h : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordDeriv (-h) i x = -coordDeriv h i x := by
  rw [coordDeriv_def, coordDeriv_def]
  exact deriv.neg

private lemma card_filter_lt_eq {m : ℕ} (hm : m ≤ n) :
    #(univ.filter fun i : Fin n ↦ (i : ℕ) < m) = m := by
  have hbij : (univ.filter fun i : Fin n ↦ (i : ℕ) < m) = univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma mem_pi_univ_perm {J : Set ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin n ↦ J) (σ : Equiv.Perm (Fin n)) :
    x ∘ σ ∈ Set.pi Set.univ fun _ : Fin n ↦ J := fun i _ ↦ hx (σ i) (Set.mem_univ _)

private lemma convex_pi_univ {J : Set ℝ} (hJ : Convex ℝ J) :
    Convex ℝ (Set.pi Set.univ fun _ : Fin n ↦ J) :=
  convex_pi fun _ _ ↦ hJ

private lemma isOpen_pi_univ {J : Set ℝ} (hJ : IsOpen J) :
    IsOpen (Set.pi Set.univ fun _ : Fin n ↦ J) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ hJ

private lemma hasDerivAt_robinHood_curve (u : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ robinHood u i j s)
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ))
      ((1 : ℝ) • Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) t :=
    (hasDerivAt_id t).smul_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ s • Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ))
      ((1 : ℝ) • Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) t :=
    (hasDerivAt_id t).smul_const _
  have h3 := ((hasDerivAt_const t u).sub h2).add h1
  have hfun : (fun s : ℝ ↦ robinHood u i j s) =
      ((fun _ : ℝ ↦ u) - fun s : ℝ ↦ s • Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) +
        fun s : ℝ ↦ s • Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) := by
    ext s k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · rw [robinHood_self]
      ring
    · by_cases hki : k = i
      · subst hki
        rw [robinHood_apply_left u hij, Pi.single_eq_same, Pi.single_eq_of_ne hij]
        ring
      · by_cases hkj : k = j
        · subst hkj
          rw [robinHood_apply_right u hij, Pi.single_eq_same, Pi.single_eq_of_ne hki]
          ring
        · rw [robinHood_apply_of_ne u hki hkj, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
          ring
  rw [hfun]
  convert h3 using 1
  simp [sub_eq_add_neg, add_comm]

private lemma hasDerivAt_comp_robinHood {h : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ}
    {i j : Fin n} {t : ℝ} (hh : DifferentiableAt ℝ h (robinHood u i j t)) :
    HasDerivAt (fun s : ℝ ↦ h (robinHood u i j s))
      (coordDeriv h j (robinHood u i j t) - coordDeriv h i (robinHood u i j t)) t := by
  have hcomp := hh.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_robinHood_curve u i j t)
  rw [map_sub, ← coordDeriv_eq_fderiv_single hh j, ← coordDeriv_eq_fderiv_single hh i] at hcomp
  exact hcomp

private lemma robinHood_swap_symm (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    robinHood u i j δ = robinHood u i j (u i - u j - δ) ∘ Equiv.swap i j := by
  ext k
  simp only [Function.comp_apply]
  by_cases hki : k = i
  · subst hki
    rw [robinHood_apply_left u hij, Equiv.swap_apply_left, robinHood_apply_right u hij]
    ring
  · by_cases hkj : k = j
    · subst hkj
      rw [robinHood_apply_right u hij, Equiv.swap_apply_right, robinHood_apply_left u hij]
      ring
    · rw [robinHood_apply_of_ne u hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj,
        robinHood_apply_of_ne u hki hkj]

private lemma robinHood_zero_eq (u : Fin n → ℝ) (i j : Fin n) : robinHood u i j 0 = u := by
  rcases eq_or_ne i j with rfl | hij
  · exact robinHood_self u i 0
  · ext k
    by_cases hki : k = i
    · subst hki; simp [robinHood_apply_left u hij]
    · by_cases hkj : k = j
      · subst hkj; simp [robinHood_apply_right u hij]
      · simp [robinHood_apply_of_ne u hki hkj]

private lemma robinHood_majorizedBy {u : Fin n → ℝ} {i j : Fin n} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ u i - u j) : MajorizedBy (robinHood u i j δ) u := by
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, sum_robinHood u i j δ⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [robinHood_self]
  · rcases (sub_nonneg.mp (hδ0.trans hδ1)).eq_or_lt with heq | hlt
    · have hδeq : δ = 0 := le_antisymm (by linarith) hδ0
      rw [hδeq, robinHood_zero_eq]
    · set t : ℝ := 1 - δ / (u i - u j)
      have hpos : 0 < u i - u j := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := sub_nonneg.mpr (div_le_one_of_le₀ hδ1 hpos.le)
      have h1t0 : 0 ≤ 1 - t := by simp only [t, sub_sub_cancel]; exact div_nonneg hδ0 hpos.le
      have hconv : robinHood u i j δ = t • u + (1 - t) • (u ∘ Equiv.swap i j) := by
        ext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        by_cases hri : r = i
        · subst hri; rw [robinHood_apply_left u hij, Equiv.swap_apply_left]; simp only [t]
          field_simp; ring
        · by_cases hrj : r = j
          · subst hrj; rw [robinHood_apply_right u hij, Equiv.swap_apply_right]; simp only [t]
            field_simp; ring
          · rw [robinHood_apply_of_ne u hri hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]; ring
      rw [← prefixSum_min k, ← prefixSum_min k (decSort u)]
      have hcard : min k n ≤ n := min_le_right k n
      set S : Finset (Fin n) :=
        (univ.filter fun r : Fin n ↦ r.val < min k n).map
          (Tuple.sortDesc (robinHood u i j δ)).toEmbedding
      have hScard : S.card = min k n := by
        rw [card_map, card_filter_lt_eq hcard]
      have hps : prefixSum (min k n) (decSort (robinHood u i j δ)) =
          ∑ r ∈ S, robinHood u i j δ r := by
        rw [prefixSum_def, sum_map]
        exact sum_congr rfl fun r _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl
      rw [hps, hconv]
      calc ∑ r ∈ S, (t • u + (1 - t) • (u ∘ Equiv.swap i j)) r
          = t * (∑ r ∈ S, u r) + (1 - t) * (∑ r ∈ S, (u ∘ Equiv.swap i j) r) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        _ ≤ t * prefixSum (min k n) (decSort u) +
              (1 - t) * prefixSum (min k n) (decSort (u ∘ Equiv.swap i j)) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (hScard ▸ sum_le_prefixSum_decSort u S) ht0)
              (mul_le_mul_of_nonneg_left
                (hScard ▸ sum_le_prefixSum_decSort (u ∘ Equiv.swap i j) S) h1t0)
        _ = prefixSum (min k n) (decSort u) := by
            rw [decSort_comp_perm]; ring

private lemma deriv_nonpos_of_eventually_le_right {φ : ℝ → ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d 0) (hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ s ≤ φ 0) : d ≤ 0 := by
  have htend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    hφ.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  refine le_of_tendsto htend ?_
  filter_upwards [hle, self_mem_nhdsWithin] with s hs hpos
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (le_of_lt hpos)

private lemma robinHood_le_of_schurOstrowski_on_set {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x))
    {u : Fin n → ℝ} (hu : u ∈ Set.pi Set.univ fun _ : Fin n ↦ J)
    {i j : Fin n} (hij : i ≠ j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ u i - u j) :
    h (robinHood u i j δ) ≤ h u := by
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ J
  have hSconv : Convex ℝ S := convex_pi_univ hJ
  have hSmem : ∀ s ∈ Set.Icc (0 : ℝ) (u i - u j), robinHood u i j s ∈ S := fun s hs ↦
    hSconv.robinHood_mem hu (mem_pi_univ_perm hu (Equiv.swap i j)) hs.1 hs.2
  have hcont : ContinuousOn h S := fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hhalf_le : ∀ s ∈ Set.Icc (0 : ℝ) ((u i - u j) / 2), h (robinHood u i j s) ≤ h u := by
    intro s hs
    have hDconv : Convex ℝ (Set.Icc (0 : ℝ) ((u i - u j) / 2)) := convex_Icc _ _
    have hcur_cont : Continuous (fun t : ℝ ↦ robinHood u i j t) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_robinHood_curve u i j t).continuousAt
    have hφ_cont : ContinuousOn (fun t : ℝ ↦ h (robinHood u i j t))
        (Set.Icc (0 : ℝ) ((u i - u j) / 2)) :=
      hcont.comp hcur_cont.continuousOn fun t ht ↦ hSmem t ⟨ht.1, by linarith [ht.2, hs.1, hs.2]⟩
    have hint_eq : interior (Set.Icc (0 : ℝ) ((u i - u j) / 2)) =
        Set.Ioo (0 : ℝ) ((u i - u j) / 2) := interior_Icc
    have hanti : AntitoneOn (fun t : ℝ ↦ h (robinHood u i j t))
        (Set.Icc (0 : ℝ) ((u i - u j) / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos hDconv hφ_cont
        (f' := fun t ↦ coordDeriv h j (robinHood u i j t) -
          coordDeriv h i (robinHood u i j t))
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [hint_eq] at ht
        have htS : robinHood u i j t ∈ S := hSmem t ⟨ht.1.le, by linarith [ht.2, hs.1, hs.2]⟩
        exact (hasDerivAt_comp_robinHood (hdiff _ htS)).hasDerivWithinAt
      · rw [hint_eq] at ht
        have htS : robinHood u i j t ∈ S := hSmem t ⟨ht.1.le, by linarith [ht.2, hs.1, hs.2]⟩
        have hpos : 0 < robinHood u i j t i - robinHood u i j t j := by
          rw [robinHood_apply_left u hij, robinHood_apply_right u hij]
          linarith [ht.2]
        have hprod := hso i j hij (robinHood u i j t) htS
        have hsub : 0 ≤ coordDeriv h i (robinHood u i j t) - coordDeriv h j (robinHood u i j t) :=
          nonneg_of_mul_nonneg_right hprod hpos
        linarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((u i - u j) / 2) := ⟨le_rfl, hs.1.trans hs.2⟩
    simpa [robinHood_zero_eq] using hanti h0mem hs hs.1
  rcases le_total δ ((u i - u j) / 2) with hle | hge
  · exact hhalf_le δ ⟨hδ0, hle⟩
  · have hsym_eq : h (robinHood u i j δ) = h (robinHood u i j (u i - u j - δ)) := by
      rw [robinHood_swap_symm u hij δ]
      exact isSymmetricOn_def.mp hsym (hSmem _ ⟨by linarith, by linarith⟩) (Equiv.swap i j)
    rw [hsym_eq]
    exact hhalf_le (u i - u j - δ) ⟨by linarith, by linarith⟩

private lemma isSchurConvexOn_pi_of_robinHood_step {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hstep : ∀ ⦃u : Fin n → ℝ⦄, u ∈ Set.pi Set.univ (fun _ : Fin n ↦ J) →
      ∀ ⦃i j : Fin n⦄, i ≠ j → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ u i - u j →
        h (robinHood u i j δ) ≤ h u) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ J
  refine (isSchurConvexOn_def _ _).mpr fun x y hx hy hxy ↦ ?_
  have hx_dec_eq : h (decSort x) = h x := by
    rw [decSort_eq_comp_sortDesc]
    exact isSymmetricOn_def.mp hsym hx _
  have hy_dec_eq : h (decSort y) = h y := by
    rw [decSort_eq_comp_sortDesc]
    exact isSymmetricOn_def.mp hsym hy _
  rw [← hx_dec_eq, ← hy_dec_eq]
  have hy_dec_mem : decSort y ∈ S := by
    rw [decSort_eq_comp_sortDesc]
    exact mem_pi_univ_perm hy _
  have hxy_dec : MajorizedBy (decSort x) (decSort y) := by
    rw [decSort_eq_comp_sortDesc, decSort_eq_comp_sortDesc]
    exact (hxy.comp_perm_left _).comp_perm_right _
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    exists_antitone_robinHood_chain_of_majorizedBy
      (decSort_antitone x) (decSort_antitone y) hxy_dec
  have hu_mem_nat : ∀ k : ℕ, (hk : k ≤ m) → u ⟨k, Nat.lt_succ_of_le hk⟩ ∈ S := by
    intro k
    induction k with
    | zero => intro _; simpa [hu0] using hy_dec_mem
    | succ k ih =>
      intro hk
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      exact fun r _ ↦ (hustep ⟨k, hk⟩).majorizedBy.mem_of_convex hJ
        (fun s ↦ ih hk_le s (Set.mem_univ _)) r
  have hchain : ∀ k : ℕ, (hk : k ≤ m) → h (u ⟨k, Nat.lt_succ_of_le hk⟩) ≤ h (u 0) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      rcases isAntitoneRobinHoodStep_iff.mp (hustep ⟨k, hk⟩) with
        ⟨_, _, i, j, δ, hij, hδ0, hδ1, heq⟩
      calc h (u ⟨k + 1, Nat.lt_succ_of_le hk⟩)
          = h (u (Fin.succ ⟨k, hk⟩)) := rfl
        _ = h (robinHood (u (Fin.castSucc ⟨k, hk⟩)) i j δ) := by rw [heq]
        _ ≤ h (u (Fin.castSucc ⟨k, hk⟩)) :=
            hstep (hu_mem_nat k hk_le) hij.ne hδ0 hδ1
        _ = h (u ⟨k, Nat.lt_succ_of_le hk_le⟩) := rfl
        _ ≤ h (u 0) := ih hk_le
  have hfinal := hchain m le_rfl
  change h (u (Fin.last m)) ≤ h (u 0) at hfinal
  rwa [hu0, hulast] at hfinal

/-- **Sufficient Schur–Ostrowski condition on an arbitrary convex product domain `J^n`:**
if `J ⊆ ℝ` is convex, `h` is symmetric on `J^n`, Fréchet-differentiable at every point of `J^n`,
and satisfies `(x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≥ 0` on `J^n`, then `h` is
Schur-convex on `J^n`. -/
theorem isSchurConvexOn_pi_of_coordDeriv {J : Set ℝ} (hJ : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h :=
  isSchurConvexOn_pi_of_robinHood_step hJ hsym fun _ hu _ _ hij _ hδ0 hδ1 ↦
    robinHood_le_of_schurOstrowski_on_set hJ hsym hdiff hso hu hij hδ0 hδ1

/-- **Sufficient Schur–Ostrowski condition for Schur-concavity on an arbitrary convex product
domain `J^n`:** if `J ⊆ ℝ` is convex, `h` is symmetric on `J^n`, Fréchet-differentiable at every
point of `J^n`, and satisfies `(x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0` on `J^n`,
then `h` is Schur-concave on `J^n`. -/
theorem isSchurConcaveOn_pi_of_coordDeriv {J : Set ℝ} (hJ : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hdiff : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J), DifferentiableAt ℝ h x)
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
      (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  rw [isSchurConcaveOn_iff_neg]
  refine isSchurConvexOn_pi_of_coordDeriv hJ hsym.neg (fun x hx ↦ (hdiff x hx).neg) ?_
  intro i j hij x hx
  rw [coordDeriv_neg, coordDeriv_neg]
  have := hso i j hij x hx
  linarith

/-- **Schur–Ostrowski sufficient condition with interior differentiability:** if `J ⊆ ℝ` is convex,
`h` is symmetric and continuous on `J^n`, differentiable on `(interior J)^n`, and satisfies the
Schur–Ostrowski inequality on `(interior J)^n`, then `h` is Schur-convex on `J^n`. -/
theorem isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hcont : ContinuousOn h (Set.pi Set.univ fun _ : Fin n ↦ J))
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ interior J))
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ interior J),
      0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ J
  set Sint : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ interior J
  have hSint_open : IsOpen Sint := isOpen_pi_univ isOpen_interior
  have hSint_sub : Sint ⊆ S := fun x hx i _ ↦ interior_subset (hx i (Set.mem_univ _))
  have hSint_schur : IsSchurConvexOn Sint h :=
    isSchurConvexOn_pi_of_coordDeriv hJ.interior (hsym.mono hSint_sub)
      (fun x hx ↦ hdiff.differentiableAt (hSint_open.mem_nhds hx)) hso
  rcases Set.eq_empty_or_nonempty (interior J) with hint_empty | ⟨c, hc⟩
  · have hsub : J.Subsingleton := by
      intro a ha b hb
      by_contra hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hsub_Ioo : Set.Ioo a b ⊆ J := fun t ht ↦ hJ.ordConnected.out ha hb ⟨ht.1.le, ht.2.le⟩
        have hmid : (a + b) / 2 ∈ interior J :=
          interior_maximal hsub_Ioo isOpen_Ioo ⟨by linarith, by linarith⟩
        rw [hint_empty] at hmid
        exact hmid
      · have hsub_Ioo : Set.Ioo b a ⊆ J := fun t ht ↦ hJ.ordConnected.out hb ha ⟨ht.1.le, ht.2.le⟩
        have hmid : (a + b) / 2 ∈ interior J :=
          interior_maximal hsub_Ioo isOpen_Ioo ⟨by linarith, by linarith⟩
        rw [hint_empty] at hmid
        exact hmid
    refine (isSchurConvexOn_def _ _).mpr fun x y hx hy _ ↦ ?_
    have hxy_eq : x = y := funext fun i ↦ hsub (hx i (Set.mem_univ _)) (hy i (Set.mem_univ _))
    rw [hxy_eq]
  · refine (isSchurConvexOn_def _ _).mpr fun x y hx hy hxy ↦ ?_
    set cvec : Fin n → ℝ := fun _ ↦ c
    have hline_int : ∀ (z : Fin n → ℝ), z ∈ S → ∀ t : ℝ, 0 < t → t ≤ 1 →
        ((1 - t) • z + t • cvec) ∈ Sint := fun z hz t ht0 ht1 i _ ↦ by
      have hmem : (1 - t) • z i + t • c ∈ interior J :=
        hJ.combo_self_interior_mem_interior (hz i (Set.mem_univ _)) hc (sub_nonneg.mpr ht1) ht0
          (by ring)
      simpa [cvec] using hmem
    have hseq : ∀ k : ℕ, h ((1 - (1 / ((k : ℝ) + 1))) • x + (1 / ((k : ℝ) + 1)) • cvec) ≤
        h ((1 - (1 / ((k : ℝ) + 1))) • y + (1 / ((k : ℝ) + 1)) • cvec) := by
      intro k
      set t : ℝ := 1 / ((k : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)
      have hx_t : (1 - t) • x + t • cvec ∈ Sint := hline_int x hx t ht_pos ht_le
      have hy_t : (1 - t) • y + t • cvec ∈ Sint := hline_int y hy t ht_pos ht_le
      have hmaj_t : MajorizedBy ((1 - t) • x + t • cvec) ((1 - t) • y + t • cvec) := by
        have h1 : MajorizedBy ((1 - t) • x) ((1 - t) • y) := hxy.smul (1 - t)
        have h2 : MajorizedBy (t • cvec) (t • cvec) := MajorizedBy.refl _
        have h1' : MajorizedBy ((1 - t) • x) (decSort ((1 - t) • y)) := by
          rw [decSort_eq_comp_sortDesc]; exact h1.comp_perm_right _
        have hadd := h1'.add_of_antitone (decSort_antitone _)
          (fun _ _ _ ↦ le_rfl) h2
        have hperm : decSort ((1 - t) • y) + t • cvec =
            ((1 - t) • y + t • cvec) ∘ Tuple.sortDesc ((1 - t) • y) := by
          ext i; simp [decSort_eq_comp_sortDesc, cvec]
        rw [hperm] at hadd
        simpa [Function.comp_assoc] using hadd.comp_perm_right (Tuple.sortDesc ((1 - t) • y))⁻¹
      exact (isSchurConvexOn_def _ _).mp hSint_schur hx_t hy_t hmaj_t
    have ht_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcurve_tendsto : ∀ (z : Fin n → ℝ), z ∈ S →
        Tendsto (fun k : ℕ ↦ h ((1 - (1 / ((k : ℝ) + 1))) • z + (1 / ((k : ℝ) + 1)) • cvec))
          atTop (𝓝 (h z)) := fun z hz ↦ by
      have harg : Tendsto
          (fun k : ℕ ↦ (1 - (1 / ((k : ℝ) + 1))) • z + (1 / ((k : ℝ) + 1)) • cvec)
          atTop (𝓝 z) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 / ((k : ℝ) + 1))) • z) atTop
            (𝓝 (((1 : ℝ) - 0) • z)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_zero).smul_const z
        have h2 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • cvec) atTop (𝓝 ((0 : ℝ) • cvec)) :=
          ht_zero.smul_const cvec
        simpa using h1.add h2
      have hwithin : Tendsto
          (fun k : ℕ ↦ (1 - (1 / ((k : ℝ) + 1))) • z + (1 / ((k : ℝ) + 1)) • cvec)
          atTop (𝓝[S] z) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg <|
          Eventually.of_forall fun k ↦ hSint_sub <| hline_int z hz _ (by positivity)
            (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      exact (hcont z hz).tendsto.comp hwithin
    exact le_of_tendsto_of_tendsto (hcurve_tendsto x hx) (hcurve_tendsto y hy)
      (Eventually.of_forall hseq)

/-- **Schur–Ostrowski sufficient condition for Schur-concavity with interior differentiability:**
if `J ⊆ ℝ` is convex, `h` is symmetric and continuous on `J^n`, differentiable on `(interior J)^n`,
and satisfies `(x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0` on `(interior J)^n`,
then `h` is Schur-concave on `J^n`. -/
theorem isSchurConcaveOn_pi_of_continuousOn_differentiableOn_interior {J : Set ℝ} (hJ : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hsym : IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h)
    (hcont : ContinuousOn h (Set.pi Set.univ fun _ : Fin n ↦ J))
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ interior J))
    (hso : ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ interior J),
      (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h := by
  rw [isSchurConcaveOn_iff_neg]
  refine isSchurConvexOn_pi_of_continuousOn_differentiableOn_interior hJ hsym.neg hcont.neg
    hdiff.neg ?_
  intro i j hij x hx
  rw [coordDeriv_neg, coordDeriv_neg]
  have := hso i j hij x hx
  linarith

/-- **Schur–Ostrowski Criterion:** for an open convex set `J ⊆ ℝ` and a function `h`
differentiable on `J^n`, `h` is Schur-convex on `J^n` if and only if `h` is symmetric on `J^n`
and `(x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≥ 0` for all `i ≠ j` and `x ∈ J^n`. -/
theorem isSchurConvexOn_pi_iff {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x) := by
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ J
  have hS_open : IsOpen S := isOpen_pi_univ hJ_open
  have hS_conv : Convex ℝ S := convex_pi_univ hJ_conv
  constructor
  · intro hsc
    refine ⟨hsc.isSymmetricOn (fun _ hx σ ↦ mem_pi_univ_perm hx σ), ?_⟩
    have hgt : ∀ (a b : Fin n), a ≠ b → ∀ x ∈ S, x b < x a →
        0 ≤ coordDeriv h a x - coordDeriv h b x := by
      intro a b hab x hx hlt
      have hx_diff : DifferentiableAt ℝ h x := hdiff.differentiableAt (hS_open.mem_nhds hx)
      have hφ : HasDerivAt (fun s : ℝ ↦ h (robinHood x a b s))
          (coordDeriv h b x - coordDeriv h a x) 0 := by
        simpa [robinHood_zero_eq] using hasDerivAt_comp_robinHood
          (u := x) (i := a) (j := b) (t := 0) (by simpa [robinHood_zero_eq] using hx_diff)
      have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), h (robinHood x a b s) ≤ h (robinHood x a b 0) := by
        have hIoo : Set.Ioo (0 : ℝ) (x a - x b) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (sub_pos.mpr hlt)
        filter_upwards [hIoo] with s hs
        rw [robinHood_zero_eq]
        have hs_mem : robinHood x a b s ∈ S :=
          hS_conv.robinHood_mem hx (mem_pi_univ_perm hx (Equiv.swap a b)) hs.1.le hs.2.le
        exact (isSchurConvexOn_def _ _).mp hsc hs_mem hx (robinHood_majorizedBy hs.1.le hs.2.le)
      have hd : coordDeriv h b x - coordDeriv h a x ≤ 0 :=
        deriv_nonpos_of_eventually_le_right hφ hle
      linarith
    intro i j hij x hx
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt'
    · have h1 := hgt j i hij.symm x hx hlt
      have h2 : x i - x j < 0 := sub_neg.mpr hlt
      have h3 : coordDeriv h i x - coordDeriv h j x ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h2.le h3
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr hgt'.le) (hgt i j hij x hx hgt')
  · rintro ⟨hsym, hso⟩
    exact isSchurConvexOn_pi_of_coordDeriv hJ_conv hsym
      (fun x hx ↦ hdiff.differentiableAt (hS_open.mem_nhds hx)) hso

/-- **Schur–Ostrowski Criterion for Schur-concavity:** for an open convex set `J ⊆ ℝ` and a
function `h` differentiable on `J^n`, `h` is Schur-concave on `J^n` if and only if `h` is
symmetric on `J^n` and `(x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0` for all `i ≠ j`
and `x ∈ J^n`. -/
theorem isSchurConcaveOn_pi_iff {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J)
    {h : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0 := by
  rw [isSchurConcaveOn_iff_neg, isSchurConvexOn_pi_iff hJ_open hJ_conv hdiff.neg]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩ ?_
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  rw [coordDeriv_neg, coordDeriv_neg]
  constructor <;> intro hle <;> linarith

/-- **Schur–Ostrowski Criterion for `C^1` functions on open convex product domains `J^n`.** -/
theorem isSchurConvexOn_pi_iff_of_contDiffOn {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (x i - x j) * (coordDeriv h i x - coordDeriv h j x) :=
  isSchurConvexOn_pi_iff hJ_open hJ_conv hcd.differentiableOn_one

/-- **Schur–Ostrowski Criterion for Schur-concavity of `C^1` functions on open convex product
domains `J^n`.** -/
theorem isSchurConcaveOn_pi_iff_of_contDiffOn {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ x ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (x i - x j) * (coordDeriv h i x - coordDeriv h j x) ≤ 0 :=
  isSchurConcaveOn_pi_iff hJ_open hJ_conv hcd.differentiableOn_one

end SchurOstrowski

/-! ### 3. Box-constrained simplex extremal majorization -/

section BoxSimplex

/-- The box-constrained simplex `{x : Fin n → ℝ | (∀ i, x i ∈ [a, b]) ∧ ∑ i, x i = c}`. -/
def boxSimplexSet (n : ℕ) (a b c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = c}

theorem boxSimplexSet_def (n : ℕ) (a b c : ℝ) :
    boxSimplexSet n a b c = {x | (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = c} := by
  rw [boxSimplexSet]

@[simp, grind =]
theorem mem_boxSimplexSet_iff {n : ℕ} {a b c : ℝ} {x : Fin n → ℝ} :
    x ∈ boxSimplexSet n a b c ↔ (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = c := by
  rw [boxSimplexSet_def]; rfl

/-- The uniform center `(c / n, ..., c / n)` of the box-constrained simplex. -/
noncomputable def boxSimplexCenter (n : ℕ) (c : ℝ) : Fin n → ℝ :=
  fun _ ↦ c / n

theorem boxSimplexCenter_def (n : ℕ) (c : ℝ) :
    boxSimplexCenter n c = fun _ ↦ c / n := by rfl

@[simp, grind =]
theorem boxSimplexCenter_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    boxSimplexCenter n c i = c / n := by rfl

/-- The number `k = ⌊(c - n a) / (b - a)⌋₊` of coordinates equal to the upper endpoint `b` in the
extremal tuple `boxSimplexExtreme n a b c`. -/
noncomputable def boxSimplexUpperCount (n : ℕ) (a b c : ℝ) : ℕ :=
  ⌊(c - n * a) / (b - a)⌋₊

theorem boxSimplexUpperCount_def (n : ℕ) (a b c : ℝ) :
    boxSimplexUpperCount n a b c = ⌊(c - n * a) / (b - a)⌋₊ := by
  rw [boxSimplexUpperCount]

/-- The single intermediate coordinate value `c - k * b - (n - k - 1) * a ∈ [a, b)` in the
extremal tuple `boxSimplexExtreme n a b c`. -/
noncomputable def boxSimplexMidVal (n : ℕ) (a b c : ℝ) : ℝ :=
  c - (boxSimplexUpperCount n a b c : ℝ) * b -
    ((n : ℝ) - boxSimplexUpperCount n a b c - 1) * a

theorem boxSimplexMidVal_def (n : ℕ) (a b c : ℝ) :
    boxSimplexMidVal n a b c =
      c - (boxSimplexUpperCount n a b c : ℝ) * b -
        ((n : ℝ) - boxSimplexUpperCount n a b c - 1) * a := by
  rw [boxSimplexMidVal]

/-- The monotone extremal tuple `(a, ..., a, m, b, ..., b)` in `boxSimplexSet n a b c` with
`n - 1 - k` copies of `a`, one intermediate value `m = boxSimplexMidVal n a b c`, and
`k = boxSimplexUpperCount n a b c` copies of `b`. -/
noncomputable def boxSimplexExtreme (n : ℕ) (a b c : ℝ) : Fin n → ℝ :=
  fun i ↦
    if (i : ℕ) < n - 1 - boxSimplexUpperCount n a b c then a
    else if (i : ℕ) = n - 1 - boxSimplexUpperCount n a b c then boxSimplexMidVal n a b c
    else b

theorem boxSimplexExtreme_def (n : ℕ) (a b c : ℝ) :
    boxSimplexExtreme n a b c =
      fun i : Fin n ↦
        if (i : ℕ) < n - 1 - boxSimplexUpperCount n a b c then a
        else if (i : ℕ) = n - 1 - boxSimplexUpperCount n a b c then boxSimplexMidVal n a b c
        else b := by rfl

@[simp]
theorem boxSimplexExtreme_apply (n : ℕ) (a b c : ℝ) (i : Fin n) :
    boxSimplexExtreme n a b c i =
      if (i : ℕ) < n - 1 - boxSimplexUpperCount n a b c then a
      else if (i : ℕ) = n - 1 - boxSimplexUpperCount n a b c then boxSimplexMidVal n a b c
      else b := by rfl

/-- For `a < b` and `c ∈ [n a, n b)`, the upper count `boxSimplexUpperCount n a b c` is strictly
less than `n`. -/
theorem boxSimplexUpperCount_lt {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexUpperCount n a b c < n := by
  rw [boxSimplexUpperCount_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq_nonneg : 0 ≤ (c - (n : ℝ) * a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hc.1) hba.le
  have hq_lt : (c - (n : ℝ) * a) / (b - a) < n := by
    rw [div_lt_iff₀ hba]
    linarith [hc.2]
  exact Nat.floor_lt hq_nonneg |>.mpr hq_lt

/-- For `a < b` and `c ∈ [n a, n b)`, the intermediate value `boxSimplexMidVal n a b c` lies in
`[a, b)`. -/
theorem boxSimplexMidVal_mem_Ico {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexMidVal n a b c ∈ Set.Ico a b := by
  rw [boxSimplexMidVal_def, boxSimplexUpperCount_def]
  set q : ℝ := (c - (n : ℝ) * a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hc.1) hba.le
  have hfloor_le : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hlt_floor : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  have hq_mul : q * (b - a) = c - (n : ℝ) * a := div_mul_cancel₀ _ hba.ne'
  have hlo : (⌊q⌋₊ : ℝ) * (b - a) ≤ c - (n : ℝ) * a := by
    nlinarith
  have hhi : c - (n : ℝ) * a < ((⌊q⌋₊ : ℝ) + 1) * (b - a) := by
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- The extremal tuple `boxSimplexExtreme n a b c` is monotone (nondecreasing). -/
theorem monotone_boxSimplexExtreme {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    Monotone (boxSimplexExtreme n a b c) := by
  have hmid := boxSimplexMidVal_mem_Ico hab hc
  intro i j hij
  have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
  simp only [boxSimplexExtreme_apply]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact hmid.1
  · exact hab.le
  · omega
  · exact le_rfl
  · exact hmid.2.le
  · omega
  · omega
  · exact le_rfl

/-- The uniform center `boxSimplexCenter n c` belongs to `boxSimplexSet n a b c`. -/
theorem boxSimplexCenter_mem {n : ℕ} [NeZero n] {a b c : ℝ}
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexCenter n c ∈ boxSimplexSet n a b c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mem_boxSimplexSet_iff]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [boxSimplexCenter_apply]
    exact ⟨(le_div_iff₀ hn_pos).mpr (by linarith [hc.1]),
      (div_le_iff₀ hn_pos).mpr (by linarith [hc.2])⟩
  · simp only [boxSimplexCenter_apply, sum_const, card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ c hn_pos.ne'

/-- The extremal tuple `boxSimplexExtreme n a b c` belongs to `boxSimplexSet n a b c`. -/
theorem boxSimplexExtreme_mem {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b)) :
    boxSimplexExtreme n a b c ∈ boxSimplexSet n a b c := by
  have hk_lt : boxSimplexUpperCount n a b c < n := boxSimplexUpperCount_lt hab hc
  have hmid : boxSimplexMidVal n a b c ∈ Set.Ico a b := boxSimplexMidVal_mem_Ico hab hc
  set k : ℕ := boxSimplexUpperCount n a b c
  set p : ℕ := n - 1 - k
  have hp_lt : p < n := by omega
  have hkn : k + p + 1 = n := by omega
  rw [mem_boxSimplexSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [boxSimplexExtreme_apply]
    split_ifs
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hmid.1, hmid.2.le⟩
    · exact ⟨hab.le, le_rfl⟩
  · set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < p
    set B : Finset (Fin n) := univ.filter fun i : Fin n ↦ p < (i : ℕ)
    set pFin : Fin n := ⟨p, hp_lt⟩
    have hA_card : A.card = p := card_filter_lt_eq (by omega : p ≤ n)
    have hdisj : Disjoint A B := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ B = univ.erase pFin := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase, ne_eq, Fin.ext_iff, pFin]
      omega
    have hB_card : B.card = k := by
      have hsum_card := card_union_of_disjoint hdisj
      rw [hunion, card_erase_of_mem (Finset.mem_univ pFin), card_fin, hA_card] at hsum_card
      omega
    have hsum_split : ∑ i : Fin n, boxSimplexExtreme n a b c i =
        boxSimplexExtreme n a b c pFin + (∑ i ∈ A, boxSimplexExtreme n a b c i) +
          (∑ i ∈ B, boxSimplexExtreme n a b c i) := by
      rw [← add_sum_erase univ _ (Finset.mem_univ pFin), ← hunion, sum_union hdisj, add_assoc]
    have hval_p : boxSimplexExtreme n a b c pFin = boxSimplexMidVal n a b c := by
      simp [boxSimplexExtreme_apply, pFin, p, k]
    have hsum_A : ∑ i ∈ A, boxSimplexExtreme n a b c i = (p : ℝ) * a := by
      have hcongr : ∑ i ∈ A, boxSimplexExtreme n a b c i = ∑ _i ∈ A, a :=
        sum_congr rfl fun i hi ↦ by
          have hi_lt : (i : ℕ) < p := (Finset.mem_filter.mp hi).2
          simp [boxSimplexExtreme_apply, hi_lt, p, k]
      rw [hcongr, sum_const, hA_card, nsmul_eq_mul]
    have hsum_B : ∑ i ∈ B, boxSimplexExtreme n a b c i = (k : ℝ) * b := by
      have hcongr : ∑ i ∈ B, boxSimplexExtreme n a b c i = ∑ _i ∈ B, b :=
        sum_congr rfl fun i hi ↦ by
          have hi_gt : p < (i : ℕ) := (Finset.mem_filter.mp hi).2
          have h1 : ¬ (i : ℕ) < p := by omega
          have h2 : (i : ℕ) ≠ p := by omega
          simp [boxSimplexExtreme_apply, h1, h2, p, k]
      rw [hcongr, sum_const, hB_card, nsmul_eq_mul]
    rw [hsum_split, hval_p, hsum_A, hsum_B, boxSimplexMidVal_def]
    have hp_cast : (p : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
      have : (k : ℝ) + (p : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkn
      linarith
    rw [hp_cast]
    ring

/-- The constant mean vector `(∑ i, x i) / n` is majorized by `x`. -/
theorem majorizedBy_of_sum_eq {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    MajorizedBy (fun _ : Fin n ↦ (∑ i, x i) / n) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq, weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hconst_mono : Monotone (fun _ : Fin n ↦ (∑ i, x i) / n) := fun _ _ _ ↦ le_rfl
    rw [incSort_eq_self_of_monotone hconst_mono]
    rw [← prefixSum_min k (incSort x), ← prefixSum_min k (fun _ : Fin n ↦ (∑ i, x i) / n)]
    set m : ℕ := min k n
    have hm_le : m ≤ n := min_le_right k n
    have hcard : #(univ.filter fun i : Fin n ↦ (i : ℕ) < m) = m := card_filter_lt_eq hm_le
    have hps_const :
        prefixSum m (fun _ : Fin n ↦ (∑ i, x i) / n) = (m : ℝ) * ((∑ i, x i) / n) := by
      rw [prefixSum_def, sum_const, hcard, nsmul_eq_mul]
    rw [hps_const]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0]; simp
    · rcases eq_or_lt_of_le hm_le with hmn | hmlt
      · rw [hmn, prefixSum_of_le le_rfl, sum_incSort, mul_div_cancel₀ _ hn_pos.ne']
      · set tail : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < m
        have htail_card : tail.card = n - m := by
          have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (p := fun i : Fin n ↦ (i : ℕ) < m)
          rw [hcard, card_fin] at htot
          exact Nat.eq_sub_of_add_eq' htot
        set pivot : ℝ := incSort x ⟨m - 1, by omega⟩
        have hhead_le : prefixSum m (incSort x) ≤ (m : ℝ) * pivot := by
          rw [prefixSum_def]
          calc ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), incSort x i
              ≤ ∑ _i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), pivot :=
                sum_le_sum fun i hi ↦ incSort_monotone x <| Fin.le_def.mpr <| by
                  have hi_lt : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
                  change (i : ℕ) ≤ m - 1
                  omega
            _ = (m : ℝ) * pivot := by rw [sum_const, hcard, nsmul_eq_mul]
        have htail_ge : ((n - m : ℕ) : ℝ) * pivot ≤ ∑ i ∈ tail, incSort x i := by
          calc ((n - m : ℕ) : ℝ) * pivot
              = ∑ _i ∈ tail, pivot := by rw [sum_const, htail_card, nsmul_eq_mul]
            _ ≤ ∑ i ∈ tail, incSort x i :=
                sum_le_sum fun i hi ↦ incSort_monotone x <| Fin.le_def.mpr <| by
                  have hi_ge : ¬ (i : ℕ) < m := (Finset.mem_filter.mp hi).2
                  change m - 1 ≤ (i : ℕ)
                  omega
        have hsplit : prefixSum m (incSort x) + ∑ i ∈ tail, incSort x i = ∑ i, x i := by
          rw [prefixSum_def, sum_filter_add_sum_filter_not, sum_incSort]
        have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
        rw [hnm_cast] at htail_ge
        have hcross : (n : ℝ) * prefixSum m (incSort x) ≤ (m : ℝ) * ∑ i, x i := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) by
            exact_mod_cast Nat.zero_le (n - m)]
        rw [mul_div_assoc', le_div_iff₀ hn_pos]
        linarith
  · simp only [sum_const, card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'

/-- Every point `x ∈ boxSimplexSet n a b c` majorizes the uniform center `boxSimplexCenter n c`. -/
theorem majorizedBy_boxSimplexCenter {n : ℕ} [NeZero n] {a b c : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    MajorizedBy (boxSimplexCenter n c) x := by
  have hsum : ∑ i, x i = c := (mem_boxSimplexSet_iff.mp hx).2
  rw [boxSimplexCenter_def, ← hsum]
  exact majorizedBy_of_sum_eq x

/-- Every point `x ∈ boxSimplexSet n a b c` is majorized by the extremal tuple
`boxSimplexExtreme n a b c`. -/
theorem majorizedBy_boxSimplexExtreme {n : ℕ} {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    MajorizedBy x (boxSimplexExtreme n a b c) := by
  have hx_mem := mem_boxSimplexSet_iff.mp hx
  have hext_mem := mem_boxSimplexSet_iff.mp (boxSimplexExtreme_mem hab hc)
  have hext_mono := monotone_boxSimplexExtreme hab hc
  have hk_lt : boxSimplexUpperCount n a b c < n := boxSimplexUpperCount_lt hab hc
  set k : ℕ := boxSimplexUpperCount n a b c
  set p : ℕ := n - 1 - k
  rw [majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq, weaklySupermajorizedBy_def]
  refine ⟨fun r ↦ ?_, hx_mem.2.trans hext_mem.2.symm⟩
  rw [incSort_eq_self_of_monotone hext_mono]
  rw [← prefixSum_min r (boxSimplexExtreme n a b c), ← prefixSum_min r (incSort x)]
  set m : ℕ := min r n
  have hm_le : m ≤ n := min_le_right r n
  have hcard : #(univ.filter fun i : Fin n ↦ (i : ℕ) < m) = m := card_filter_lt_eq hm_le
  rcases le_or_gt m p with hmp | hpm
  · have hlhs : prefixSum m (boxSimplexExtreme n a b c) = (m : ℝ) * a := by
      rw [prefixSum_def]
      have hcongr : ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
          boxSimplexExtreme n a b c i =
          ∑ _i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), a :=
        sum_congr rfl fun i hi ↦ by
          have hi_lt : (i : ℕ) < p := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hmp
          simp [boxSimplexExtreme_apply, hi_lt, p, k]
      rw [hcongr, sum_const, hcard, nsmul_eq_mul]
    have hrhs : (m : ℝ) * a ≤ prefixSum m (incSort x) := by
      rw [prefixSum_def]
      calc (m : ℝ) * a = ∑ _i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), a := by
              rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < m), incSort x i :=
              sum_le_sum fun i _ ↦ by
                rw [incSort_def]; exact (hx_mem.1 _).1
    linarith
  · set tail : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < m
    have htail_card : tail.card = n - m := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ (i : ℕ) < m)
      rw [hcard, card_fin] at htot
      exact Nat.eq_sub_of_add_eq' htot
    have htail_ext : ∑ i ∈ tail, boxSimplexExtreme n a b c i = ((n - m : ℕ) : ℝ) * b := by
      have hcongr : ∑ i ∈ tail, boxSimplexExtreme n a b c i = ∑ _i ∈ tail, b :=
        sum_congr rfl fun i hi ↦ by
          have hi_ge : m ≤ (i : ℕ) := not_lt.mp (Finset.mem_filter.mp hi).2
          have h1 : ¬ (i : ℕ) < p := by omega
          have h2 : (i : ℕ) ≠ p := by omega
          simp [boxSimplexExtreme_apply, h1, h2, p, k]
      rw [hcongr, sum_const, htail_card, nsmul_eq_mul]
    have htail_x : ∑ i ∈ tail, incSort x i ≤ ((n - m : ℕ) : ℝ) * b := by
      calc ∑ i ∈ tail, incSort x i
          ≤ ∑ _i ∈ tail, b := sum_le_sum fun i _ ↦ by
              rw [incSort_def]; exact (hx_mem.1 _).2
        _ = ((n - m : ℕ) : ℝ) * b := by rw [sum_const, htail_card, nsmul_eq_mul]
    have hsplit_ext : prefixSum m (boxSimplexExtreme n a b c) +
        ∑ i ∈ tail, boxSimplexExtreme n a b c i = c := by
      rw [prefixSum_def, sum_filter_add_sum_filter_not, hext_mem.2]
    have hsplit_x : prefixSum m (incSort x) + ∑ i ∈ tail, incSort x i = c := by
      rw [prefixSum_def, sum_filter_add_sum_filter_not, sum_incSort, hx_mem.2]
    linarith

/-- A Schur-convex function on `boxSimplexSet n a b c` is bounded below by its value at
`boxSimplexCenter n c`. -/
theorem IsSchurConvexOn.boxSimplexCenter_le {n : ℕ} [NeZero n] {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConvexOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h (boxSimplexCenter n c) ≤ h x :=
  (isSchurConvexOn_def _ _).mp hh (hsub (boxSimplexCenter_mem hc)) (hsub hx)
    (majorizedBy_boxSimplexCenter hx)

/-- A Schur-convex function on `boxSimplexSet n a b c` is bounded above by its value at
`boxSimplexExtreme n a b c`. -/
theorem IsSchurConvexOn.le_boxSimplexExtreme {n : ℕ} {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConvexOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hab : a < b) (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h x ≤ h (boxSimplexExtreme n a b c) :=
  (isSchurConvexOn_def _ _).mp hh (hsub hx) (hsub (boxSimplexExtreme_mem hab hc))
    (majorizedBy_boxSimplexExtreme hab hc hx)

/-- A Schur-concave function on `boxSimplexSet n a b c` is bounded above by its value at
`boxSimplexCenter n c`. -/
theorem IsSchurConcaveOn.le_boxSimplexCenter {n : ℕ} [NeZero n] {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConcaveOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h x ≤ h (boxSimplexCenter n c) :=
  isSchurConcaveOn_def.mp hh (hsub (boxSimplexCenter_mem hc)) (hsub hx)
    (majorizedBy_boxSimplexCenter hx)

/-- A Schur-concave function on `boxSimplexSet n a b c` is bounded below by its value at
`boxSimplexExtreme n a b c`. -/
theorem IsSchurConcaveOn.boxSimplexExtreme_le {n : ℕ} {a b c : ℝ}
    {s : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hh : IsSchurConcaveOn s h) (hsub : boxSimplexSet n a b c ⊆ s)
    (hab : a < b) (hc : c ∈ Set.Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {x : Fin n → ℝ} (hx : x ∈ boxSimplexSet n a b c) :
    h (boxSimplexExtreme n a b c) ≤ h x :=
  isSchurConcaveOn_def.mp hh (hsub hx) (hsub (boxSimplexExtreme_mem hab hc))
    (majorizedBy_boxSimplexExtreme hab hc hx)

end BoxSimplex

/-! ### 4. Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete non-separable Schur-concave witness: `x ↦ x 0 * x 1` is Schur-concave on `Fin 2 → ℝ`
(via the Schur–Ostrowski criterion on `ℝ^2`). -/
theorem isSchurConcaveOn_mul_fin2 :
    IsSchurConcaveOn (Set.univ : Set (Fin 2 → ℝ)) (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := by
  have hpi : (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) = Set.univ := by
    ext x; simp
  rw [← hpi]
  refine isSchurConcaveOn_pi_of_coordDeriv convex_univ ?_ ?_ ?_
  · refine isSymmetricOn_def.mpr fun x _ σ ↦ ?_
    have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [h0, h1]
    · simp [h0, h1, mul_comm]
  · intro x _
    exact (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) x).mul
      (differentiableAt_apply (𝕜 := ℝ) (1 : Fin 2) x)
  · intro i j hij x _
    have h0 : coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 x = x 1 := by
      refine HasDerivAt.coordDeriv_eq ?_
      have heq : (fun t : ℝ ↦ Function.update x 0 t 0 * Function.update x 0 t 1) =
          fun t : ℝ ↦ t * x 1 := by ext t; simp
      rw [heq]
      simpa using (hasDerivAt_id (x 0)).mul_const (x 1)
    have h1 : coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 x = x 0 := by
      refine HasDerivAt.coordDeriv_eq ?_
      have heq : (fun t : ℝ ↦ Function.update x 1 t 0 * Function.update x 1 t 1) =
          fun t : ℝ ↦ x 0 * t := by ext t; simp
      rw [heq]
      simpa using (hasDerivAt_id (x 1)).const_mul (x 0)
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    · exact absurd rfl hij
    · change (x 0 - x 1) * (coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 x -
        coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 x) ≤ 0
      rw [h0, h1]; nlinarith [sq_nonneg (x 0 - x 1)]
    · change (x 1 - x 0) * (coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 1 x -
        coordDeriv (fun y : Fin 2 → ℝ ↦ y 0 * y 1) 0 x) ≤ 0
      rw [h0, h1]; nlinarith [sq_nonneg (x 0 - x 1)]
    · exact absurd rfl hij

/-- Separation witness on `(0, ∞)^3`: there exists a symmetric `C^1` function on `(0, ∞)^3`
(namely `h(x) = x₀ x₁ x₂ + (x₀² + x₁² + x₂²)`) that is neither Schur-convex nor Schur-concave
because its Schur–Ostrowski expression `(x₀ - x₁)² (2 - x₂)` takes opposite signs. -/
theorem exists_symmetric_smooth_neither_schurConvex_nor_schurConcave :
    ∃ h : (Fin 3 → ℝ) → ℝ,
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) h ∧
        ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) ∧
        ¬ IsSchurConvexOn (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) h ∧
        ¬ IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)) h := by
  set h : (Fin 3 → ℝ) → ℝ := fun x ↦ (∏ i : Fin 3, x i) + ∑ i : Fin 3, x i ^ 2
  set S : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)
  have hsym : IsSymmetricOn S h := isSymmetricOn_def.mpr fun x _ σ ↦ by
    dsimp only [h, Function.comp_apply]
    rw [Equiv.prod_comp σ x, Equiv.sum_comp σ (fun i ↦ x i ^ 2)]
  have hcd : ContDiffOn ℝ 1 h S := by
    have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x i) := fun i ↦
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
    have hprod : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, x i) := by
      have heq : (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, x i) =
          fun x ↦ x 0 * x 1 * x 2 := by
        ext x; simp [Fin.prod_univ_three, mul_assoc]
      rw [heq]
      exact ((hc 0).mul (hc 1)).mul (hc 2)
    have hsum : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, x i ^ 2) :=
      ContDiff.sum fun i _ ↦ (hc i).pow 2
    exact (hprod.add hsum).contDiffOn
  have hd0 : ∀ x : Fin 3 → ℝ, coordDeriv h 0 x = x 1 * x 2 + 2 * x 0 := fun x ↦ by
    refine HasDerivAt.coordDeriv_eq ?_
    have heq : (fun t : ℝ ↦ h (Function.update x 0 t)) =
        fun t : ℝ ↦ t * (x 1 * x 2) + (t ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      ext t
      simp only [h, Fin.prod_univ_three, Fin.sum_univ_three, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (x 1 * x 2)) (1 * (x 1 * x 2)) (x 0) :=
      (hasDerivAt_id' (x 0)).mul_const (x 1 * x 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + x 1 ^ 2 + x 2 ^ 2)
        ((2 : ℕ) * x 0 ^ (2 - 1)) (x 0) :=
      ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).add_const (x 2 ^ 2)
    exact (h1.add h2).congr_deriv (by norm_num)
  have hd1 : ∀ x : Fin 3 → ℝ, coordDeriv h 1 x = x 0 * x 2 + 2 * x 1 := fun x ↦ by
    refine HasDerivAt.coordDeriv_eq ?_
    have heq : (fun t : ℝ ↦ h (Function.update x 1 t)) =
        fun t : ℝ ↦ t * (x 0 * x 2) + (x 0 ^ 2 + t ^ 2 + x 2 ^ 2) := by
      ext t
      simp only [h, Fin.prod_univ_three, Fin.sum_univ_three, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (x 0 * x 2)) (1 * (x 0 * x 2)) (x 1) :=
      (hasDerivAt_id' (x 1)).mul_const (x 0 * x 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + t ^ 2 + x 2 ^ 2)
        ((2 : ℕ) * x 1 ^ (2 - 1)) (x 1) :=
      ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).add_const (x 2 ^ 2)
    exact (h1.add h2).congr_deriv (by norm_num)
  refine ⟨h, hsym, hcd, ?_, ?_⟩
  · -- Not Schur-convex: at `x = ![2, 1, 3] ∈ (0, ∞)^3`, `(x 0 - x 1) * (∂₀ h - ∂₁ h) = -1 < 0`.
    intro hsc
    have hso := (isSchurConvexOn_pi_iff_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hcd).mp hsc
    set x : Fin 3 → ℝ := ![2, 1, 3]
    have hx : x ∈ S := fun i _ ↦ by fin_cases i <;> norm_num [x]
    have hineq := hso.2 0 1 (by decide) x hx
    rw [hd0 x, hd1 x] at hineq
    norm_num [x] at hineq
  · -- Not Schur-concave: at `y = ![2, 1, 1] ∈ (0, ∞)^3`, `(y 0 - y 1) * (∂₀ h - ∂₁ h) = 1 > 0`.
    intro hsc
    have hso := (isSchurConcaveOn_pi_iff_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hcd).mp hsc
    set y : Fin 3 → ℝ := ![2, 1, 1]
    have hy : y ∈ S := fun i _ ↦ by fin_cases i <;> norm_num [y]
    have hineq := hso.2 0 1 (by decide) y hy
    rw [hd0 y, hd1 y] at hineq
    norm_num [y] at hineq

end Witnesses

end Majorization
