module

public import PaperLib.GroupTheory.GroupAction.MovingFrame.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cutoff

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Invariantization Contracting Homotopy and Group Cohomology Vanishing

This module develops the multiplicative inhomogeneous cochain complex attached to a group action
`MulAction G X` with values in `X → A` and proves acyclicity in positive degrees whenever a
right moving frame `ρ : X → G` (`MovingFrame.IsRightMovingFrame G ρ`) exists:

1. **Multiplicative function-cochain complex (`PaperLib.MulAction.FunctionCochain`,
   `PaperLib.MulAction.functionCoboundary`, `PaperLib.MulAction.functionCochainComplex`)**: the
   inhomogeneous multiplicative cochains `((Fin m → G) → X → A)` with degree-`0` coboundary
   `(d⁰ c) g x = c default (g 0 • x) / c default x`, positive-degree coboundaries `d^m`, and the
   simplicial identity `d^{m+1} ∘ d^m = 1`
   (`PaperLib.MulAction.functionCoboundary_comp_functionCoboundary`).
2. **Moving-frame contracting homotopy (`PaperLib.MulAction.movingFrameHomotopy`)**: in degree
   `1 → 0`, `(h¹ c) _ x = (c (fun _ ↦ ρ x) x)⁻¹`, and in higher degrees `m + 2 → m + 1`,
   `(h^{m+2} c) g x = c (Fin.cons (ρ (Fin.partialProd g (Fin.last (m + 1)) • x)) g) x`.
   Whenever `ρ` is a right moving frame, these operators satisfy
   `d^{m-1} (h^m c) * h^{m+1} (d^m c) = c` in every degree `m ≥ 1`
   (`PaperLib.MulAction.functionCoboundary_movingFrameHomotopy_zero`,
   `PaperLib.MulAction.functionCoboundary_movingFrameHomotopy_succ`), yielding the degree-`1` defect
   identity (`PaperLib.MulAction.movingFrameDefect_one`) and explicit coboundary primitives
   (`PaperLib.MulAction.exists_coboundary_eq_of_coboundary_eq_one`).
3. **Cutoff and Mathlib `groupCohomology` vanishing (`PaperLib.MulAction.movingFrameCutoff`)**: the
   indicator `x ↦ if ρ x = 1 then 1 else 0` sums along orbits to `1`
   (`PaperLib.MulAction.finsum_movingFrameCutoff_smul`), specializing
   `TauCeti.groupCohomology.cutoffHomotopy` to an explicit contracting homotopy
   `PaperLib.MulAction.movingFrameCutoffHomotopy` on
   `groupCohomology.inhomogeneousCochains (Rep.of (φ.funLeft X))` for any linear representation
   `φ : Representation k G A`, proving `Subsingleton` and `Limits.IsZero` in all degrees `n + 1`
   (`PaperLib.MulAction.subsingleton_groupCohomology_funLeft_of_isRightMovingFrame`,
   `PaperLib.MulAction.isZero_groupCohomology_funLeft_of_isRightMovingFrame`), together with an
   explicit cochain complex isomorphism
   `PaperLib.MulAction.functionCochainComplexIsoInhomogeneousCochains` and a nontrivial witness on
   `Equiv.Perm (Fin 3) × ℤ`
   (`PaperLib.MulAction.exists_nontrivial_movingFrameCohomology_vanishing`).

## Main definitions

- `PaperLib.MulAction.FunctionCochain`, `PaperLib.MulAction.functionCoboundary`,
  `PaperLib.MulAction.functionCochainComplex`.
- `PaperLib.MulAction.movingFrameHomotopy`.
- `PaperLib.MulAction.movingFrameCutoff`, `PaperLib.MulAction.movingFrameCutoffHomotopy`.
- `PaperLib.MulAction.cochainIsoLinearEquiv`,
  `PaperLib.MulAction.functionCochainComplexIsoInhomogeneousCochains`.

## Main results

- `PaperLib.MulAction.functionCoboundary_zero_apply`,
  `PaperLib.MulAction.functionCoboundary_succ_apply`,
  `PaperLib.MulAction.functionCoboundary_one_apply`,
  `PaperLib.MulAction.functionCoboundary_one_eq_one_iff`,
  `PaperLib.MulAction.functionCoboundary_comp_functionCoboundary`,
  `PaperLib.MulAction.functionCochainComplex_d_apply`,
  `PaperLib.MulAction.isZero_homology_functionCochainComplex`.
- `PaperLib.MulAction.movingFrameHomotopy_zero_apply`,
  `PaperLib.MulAction.movingFrameHomotopy_succ_apply`,
  `PaperLib.MulAction.functionCoboundary_movingFrameHomotopy_zero`,
  `PaperLib.MulAction.functionCoboundary_movingFrameHomotopy_succ`,
  `PaperLib.MulAction.movingFrameDefect_one`,
  `PaperLib.MulAction.exists_coboundary_eq_of_coboundary_eq_one`.
- `PaperLib.MulAction.finsum_movingFrameCutoff_smul`,
  `PaperLib.MulAction.subsingleton_groupCohomology_funLeft_of_isRightMovingFrame`,
  `PaperLib.MulAction.isZero_groupCohomology_funLeft_of_isRightMovingFrame`,
  `PaperLib.MulAction.exists_nontrivial_movingFrameCohomology_vanishing`.

## References

- P. J. Olver, *Equivalence, Invariants and Symmetry*, Cambridge University Press, 1995.
  DOI: `10.1017/cbo9780511609565`.
- M. Fels and P. J. Olver, *Moving Coframes: I. A Practical Algorithm*, Acta Appl. Math. 51 (1998),
  161–213. DOI: `10.1023/a:1005878210297`.
- M. Fels and P. J. Olver, *Moving Coframes: II. Regularization and Theoretical Foundations*,
  Acta Appl. Math. 55 (1999), 127–208. DOI: `10.1023/a:1006195823000`.
- N. Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Math. 1758,
  Springer, 2001. DOI: `10.1007/b80626`.
-/

public section

namespace PaperLib.MulAction

section FunctionCochainComplex

/-- Inhomogeneous multiplicative `m`-cochains `(Fin m → G) → X → A` for a group action
`MulAction G X`. -/
abbrev FunctionCochain (G X A : Type*) (m : ℕ) : Type _ :=
  (Fin m → G) → X → A

/-- The inhomogeneous multiplicative coboundary differential
`d^m : FunctionCochain G X A m →* FunctionCochain G X A (m + 1)`. -/
@[expose] def functionCoboundary (G X A : Type*) [Group G] [MulAction G X] [CommGroup A] :
    (m : ℕ) → FunctionCochain G X A m →* FunctionCochain G X A (m + 1)
  | 0 =>
    { toFun := fun c g x ↦ c default (g 0 • x) / c default x
      map_one' := by ext g x; simp
      map_mul' := fun c₁ c₂ ↦ by ext g x; simp [mul_div_mul_comm] }
  | m + 1 =>
    { toFun := fun c g x ↦
        c (Fin.tail g) x *
          (∏ j : Fin (m + 1),
            (c (Fin.contractNth j.castSucc (· * ·) g) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
          (c (Fin.init g) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2))
      map_one' := by ext g x; simp
      map_mul' := fun c₁ c₂ ↦ by
        ext g x
        simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
        ac_rfl }

variable {G X A : Type*} [Group G] [MulAction G X] [CommGroup A]

/-- Evaluation formula for `PaperLib.MulAction.functionCoboundary` in degree `0`. -/
@[simp, grind =]
theorem functionCoboundary_zero_apply (c : FunctionCochain G X A 0) (g : Fin 1 → G) (x : X) :
    functionCoboundary G X A 0 c g x = c default (g 0 • x) / c default x :=
  rfl

/-- Evaluation formula for `PaperLib.MulAction.functionCoboundary` in positive degree `m + 1`. -/
@[simp, grind =]
theorem functionCoboundary_succ_apply (m : ℕ) (c : FunctionCochain G X A (m + 1))
    (g : Fin (m + 2) → G) (x : X) :
    functionCoboundary G X A (m + 1) c g x =
      c (Fin.tail g) x *
        (∏ j : Fin (m + 1),
          (c (Fin.contractNth j.castSucc (· * ·) g) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
        (c (Fin.init g) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2)) :=
  rfl

/-- Low-degree specialization of `PaperLib.MulAction.functionCoboundary` in degree `1`. -/
theorem functionCoboundary_one_apply (c : FunctionCochain G X A 1) (g : Fin 2 → G) (x : X) :
    functionCoboundary G X A 1 c g x =
      c (Fin.tail g) x * (c (Fin.contractNth 0 (· * ·) g) x)⁻¹ * c (Fin.init g) (g 1 • x) := by
  simp [Finset.univ_unique, Fin.default_eq_zero]

end FunctionCochainComplex

section FunctionCochainComplexHelpers

private theorem tail_vecCons_two {G : Type*} (g₁ g₂ : G) :
    Fin.tail ![g₁, g₂] = fun _ : Fin 1 ↦ g₂ := by
  ext i; fin_cases i; rfl

private theorem init_vecCons_two {G : Type*} (g₁ g₂ : G) :
    Fin.init ![g₁, g₂] = fun _ : Fin 1 ↦ g₁ := by
  ext i; fin_cases i; rfl

private theorem contractNth_zero_vecCons_two {G : Type*} [Mul G] (g₁ g₂ : G) :
    Fin.contractNth 0 (· * ·) ![g₁, g₂] = fun _ : Fin 1 ↦ g₁ * g₂ := by
  ext i; fin_cases i; rfl

private theorem fun_finOne_eq {G : Type*} (g : Fin 1 → G) : g = fun _ : Fin 1 ↦ g 0 := by
  ext i; fin_cases i; rfl

end FunctionCochainComplexHelpers

private def cochainFace (G X : Type*) [Group G] [MulAction G X] (m : ℕ) (k : Fin (m + 3))
    (g : Fin (m + 2) → G) (x : X) : (Fin (m + 1) → G) × X :=
  Fin.cases (Fin.tail g, x)
    (fun k' ↦ Fin.lastCases (Fin.init g, g (Fin.last (m + 1)) • x)
      (fun j ↦ (Fin.contractNth j.castSucc (· * ·) g, x)) k') k

section FunctionCochainComplexBoundary

variable {G X A : Type*} [Group G] [MulAction G X] [CommGroup A]

/-- Characterization of `1`-cocycles for `PaperLib.MulAction.functionCoboundary`: a `1`-cochain
`c : FunctionCochain G X A 1` lies in the kernel of `d¹` if and only if
`fun g x ↦ c (fun _ ↦ g) x` satisfies `PaperLib.MulAction.IsMulActionCocycle₁`. -/
theorem functionCoboundary_one_eq_one_iff (c : FunctionCochain G X A 1) :
    functionCoboundary G X A 1 c = 1 ↔
      IsMulActionCocycle₁ (fun (g : G) (x : X) ↦ c (fun _ ↦ g) x) := by
  constructor
  · intro h g₁ g₂ x
    have hpt := congrFun (congrFun h ![g₁, g₂]) x
    rw [functionCoboundary_one_apply, tail_vecCons_two, init_vecCons_two,
      contractNth_zero_vecCons_two] at hpt
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.one_apply] at hpt
    rw [mul_assoc] at hpt
    have hmul : c (fun _ ↦ g₂) x * c (fun _ ↦ g₁) (g₂ • x) =
        c (fun _ ↦ g₁ * g₂) x := by
      have h1 := congrArg (· * c (fun _ ↦ g₁ * g₂) x) hpt
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1
    dsimp only
    rw [← hmul, mul_comm]
  · intro h
    ext g x
    simp only [functionCoboundary_one_apply, Pi.one_apply]
    have htail : Fin.tail g = fun _ : Fin 1 ↦ g 1 := fun_finOne_eq (Fin.tail g)
    have hinit : Fin.init g = fun _ : Fin 1 ↦ g 0 := fun_finOne_eq (Fin.init g)
    have hcon : Fin.contractNth 0 (· * ·) g = fun _ : Fin 1 ↦ g 0 * g 1 := by
      ext i; fin_cases i; rfl
    have h01 : c (fun _ ↦ g 0 * g 1) x = c (fun _ ↦ g 0) (g 1 • x) * c (fun _ ↦ g 1) x :=
      h (g 0) (g 1) x
    rw [htail, hinit, hcon, h01]
    group

private theorem cochainFace_zero (m : ℕ) (g : Fin (m + 2) → G) (x : X) :
    cochainFace G X m 0 g x = (Fin.tail g, x) :=
  rfl

private theorem cochainFace_succ_castSucc (m : ℕ) (j : Fin (m + 1))
    (g : Fin (m + 2) → G) (x : X) :
    cochainFace G X m j.castSucc.succ g x =
      (Fin.contractNth j.castSucc (· * ·) g, x) := by
  simp only [cochainFace, Fin.cases_succ, Fin.lastCases_castSucc]

private theorem cochainFace_succ_last (m : ℕ) (g : Fin (m + 2) → G) (x : X) :
    cochainFace G X m (Fin.last (m + 1)).succ g x =
      (Fin.init g, g (Fin.last (m + 1)) • x) := by
  simp only [cochainFace, Fin.cases_succ, Fin.lastCases_last]

private theorem cochainFace_last (m : ℕ) (g : Fin (m + 2) → G) (x : X) :
    cochainFace G X m (Fin.last (m + 2)) g x = (Fin.init g, g (Fin.last (m + 1)) • x) := by
  rw [← Fin.succ_last, cochainFace_succ_last]

private theorem functionCoboundary_succ_eq_prod (m : ℕ) (c : FunctionCochain G X A (m + 1))
    (g : Fin (m + 2) → G) (x : X) :
    functionCoboundary G X A (m + 1) c g x =
      ∏ k : Fin (m + 3),
        (c (cochainFace G X m k g x).1 (cochainFace G X m k g x).2) ^
          ((-1 : ℤ) ^ (k : ℕ)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, zpow_one, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    cochainFace_zero, cochainFace_succ_castSucc, cochainFace_succ_last,
    functionCoboundary_succ_apply, mul_assoc]

private theorem contractNth_contractNth_of_eq {m : ℕ} (j : Fin (m + 1))
    (g : Fin (m + 3) → G) :
    Fin.contractNth j.castSucc (· * ·) (Fin.contractNth j.castSucc.castSucc (· * ·) g) =
      Fin.contractNth j.castSucc (· * ·) (Fin.contractNth j.succ.castSucc (· * ·) g) := by
  ext r
  rcases lt_trichotomy (r : ℕ) (j : ℕ) with hlt | heq | hgt
  · have hL1 : Fin.contractNth j.castSucc (· * ·)
        (Fin.contractNth j.castSucc.castSucc (· * ·) g) r =
        Fin.contractNth j.castSucc.castSucc (· * ·) g r.castSucc :=
      Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hlt])
    have hL2 : Fin.contractNth j.castSucc.castSucc (· * ·) g r.castSucc =
        g r.castSucc.castSucc :=
      Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hlt])
    have hR1 : Fin.contractNth j.castSucc (· * ·)
        (Fin.contractNth j.succ.castSucc (· * ·) g) r =
        Fin.contractNth j.succ.castSucc (· * ·) g r.castSucc :=
      Fin.contractNth_apply_of_lt _ _ _ _ (by simp [hlt])
    have hR2 : Fin.contractNth j.succ.castSucc (· * ·) g r.castSucc =
        g r.castSucc.castSucc :=
      Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)
    rw [hL1, hL2, hR1, hR2]
  · have hL : Fin.contractNth j.castSucc (· * ·)
        (Fin.contractNth j.castSucc.castSucc (· * ·) g) r =
        Fin.contractNth j.castSucc.castSucc (· * ·) g r.castSucc *
          Fin.contractNth j.castSucc.castSucc (· * ·) g r.succ :=
      Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq])
    have hL1 : Fin.contractNth j.castSucc.castSucc (· * ·) g r.castSucc =
        g r.castSucc.castSucc * g r.castSucc.succ :=
      Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq])
    have hL2 : Fin.contractNth j.castSucc.castSucc (· * ·) g r.succ = g r.succ.succ :=
      Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)
    have hR : Fin.contractNth j.castSucc (· * ·)
        (Fin.contractNth j.succ.castSucc (· * ·) g) r =
        Fin.contractNth j.succ.castSucc (· * ·) g r.castSucc *
          Fin.contractNth j.succ.castSucc (· * ·) g r.succ :=
      Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq])
    have hR1 : Fin.contractNth j.succ.castSucc (· * ·) g r.castSucc = g r.castSucc.castSucc :=
      Fin.contractNth_apply_of_lt _ _ _ _ (by simp [heq])
    have hR2 : Fin.contractNth j.succ.castSucc (· * ·) g r.succ =
        g r.succ.castSucc * g r.succ.succ :=
      Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq])
    rw [hL, hL1, hL2, hR, hR1, hR2, mul_assoc, Fin.succ_castSucc]
  · have hL1 : Fin.contractNth j.castSucc (· * ·)
        (Fin.contractNth j.castSucc.castSucc (· * ·) g) r =
        Fin.contractNth j.castSucc.castSucc (· * ·) g r.succ :=
      Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hgt])
    have hL2 : Fin.contractNth j.castSucc.castSucc (· * ·) g r.succ = g r.succ.succ :=
      Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)
    have hR1 : Fin.contractNth j.castSucc (· * ·)
        (Fin.contractNth j.succ.castSucc (· * ·) g) r =
        Fin.contractNth j.succ.castSucc (· * ·) g r.succ :=
      Fin.contractNth_apply_of_gt _ _ _ _ (by simp [hgt])
    have hR2 : Fin.contractNth j.succ.castSucc (· * ·) g r.succ = g r.succ.succ :=
      Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)
    rw [hL1, hL2, hR1, hR2]

private theorem contractNth_contractNth_of_lt {m : ℕ} {a : Fin (m + 1)} {b : Fin (m + 2)}
    (hab : (a : ℕ) < (b : ℕ)) (g : Fin (m + 3) → G) :
    let b' : Fin (m + 1) := ⟨(b : ℕ) - 1, by omega⟩
    Fin.contractNth b'.castSucc (· * ·) (Fin.contractNth a.castSucc.castSucc (· * ·) g) =
      Fin.contractNth a.castSucc (· * ·) (Fin.contractNth b.castSucc (· * ·) g) := by
  intro b'
  have hb'_gt : (a : ℕ) ≤ (b' : ℕ) := by dsimp [b']; omega
  by_cases heq : (b' : ℕ) = (a : ℕ)
  · have hb_eq : b = a.succ := Fin.ext (by dsimp [b'] at heq; simp; omega)
    have hb'_eq : b' = a := Fin.ext heq
    subst hb_eq
    rw [hb'_eq]
    exact contractNth_contractNth_of_eq a g
  · have halt : (a : ℕ) < (b' : ℕ) := lt_of_le_of_ne hb'_gt (Ne.symm heq)
    ext r
    rcases lt_trichotomy (r : ℕ) (a : ℕ) with h1 | h1 | h1
    · have hL1 : Fin.contractNth b'.castSucc (· * ·)
          (Fin.contractNth a.castSucc.castSucc (· * ·) g) r =
          Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)
      have hL2 : Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc =
          g r.castSucc.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp [h1])
      have hR1 : Fin.contractNth a.castSucc (· * ·) (Fin.contractNth b.castSucc (· * ·) g) r =
          Fin.contractNth b.castSucc (· * ·) g r.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp [h1])
      have hR2 : Fin.contractNth b.castSucc (· * ·) g r.castSucc = g r.castSucc.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)
      rw [hL1, hL2, hR1, hR2]
    · have hL1 : Fin.contractNth b'.castSucc (· * ·)
          (Fin.contractNth a.castSucc.castSucc (· * ·) g) r =
          Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)
      have hL2 : Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc =
          g r.castSucc.castSucc * g r.castSucc.succ :=
        Fin.contractNth_apply_of_eq _ _ _ _ (by simp [h1])
      have hR : Fin.contractNth a.castSucc (· * ·) (Fin.contractNth b.castSucc (· * ·) g) r =
          Fin.contractNth b.castSucc (· * ·) g r.castSucc *
            Fin.contractNth b.castSucc (· * ·) g r.succ :=
        Fin.contractNth_apply_of_eq _ _ _ _ (by simp [h1])
      have hR1 : Fin.contractNth b.castSucc (· * ·) g r.castSucc = g r.castSucc.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by simp; omega)
      have hR2 : Fin.contractNth b.castSucc (· * ·) g r.succ = g r.succ.castSucc :=
        Fin.contractNth_apply_of_lt _ _ _ _ (by dsimp [b'] at halt; simp; omega)
      rw [hL1, hL2, hR, hR1, hR2, Fin.succ_castSucc]
    · rcases lt_trichotomy (r : ℕ) (b' : ℕ) with h2 | h2 | h2
      · have hL1 : Fin.contractNth b'.castSucc (· * ·)
            (Fin.contractNth a.castSucc.castSucc (· * ·) g) r =
            Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc :=
          Fin.contractNth_apply_of_lt _ _ _ _ (by simp [h2])
        have hL2 : Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc =
            g r.castSucc.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h1])
        have hR1 : Fin.contractNth a.castSucc (· * ·) (Fin.contractNth b.castSucc (· * ·) g) r =
            Fin.contractNth b.castSucc (· * ·) g r.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h1])
        have hR2 : Fin.contractNth b.castSucc (· * ·) g r.succ = g r.succ.castSucc :=
          Fin.contractNth_apply_of_lt _ _ _ _ (by dsimp [b'] at h2; simp; omega)
        rw [hL1, hL2, hR1, hR2, Fin.succ_castSucc]
      · have hL : Fin.contractNth b'.castSucc (· * ·)
            (Fin.contractNth a.castSucc.castSucc (· * ·) g) r =
            Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc *
              Fin.contractNth a.castSucc.castSucc (· * ·) g r.succ :=
          Fin.contractNth_apply_of_eq _ _ _ _ (by simp [h2])
        have hL1 : Fin.contractNth a.castSucc.castSucc (· * ·) g r.castSucc = g r.castSucc.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h1])
        have hL2 : Fin.contractNth a.castSucc.castSucc (· * ·) g r.succ = g r.succ.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)
        have hR1 : Fin.contractNth a.castSucc (· * ·) (Fin.contractNth b.castSucc (· * ·) g) r =
            Fin.contractNth b.castSucc (· * ·) g r.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h1])
        have hR2 : Fin.contractNth b.castSucc (· * ·) g r.succ =
            g r.succ.castSucc * g r.succ.succ :=
          Fin.contractNth_apply_of_eq _ _ _ _ (by dsimp [b'] at h2; simp; omega)
        rw [hL, hL1, hL2, hR1, hR2, Fin.succ_castSucc]
      · have hL1 : Fin.contractNth b'.castSucc (· * ·)
            (Fin.contractNth a.castSucc.castSucc (· * ·) g) r =
            Fin.contractNth a.castSucc.castSucc (· * ·) g r.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h2])
        have hL2 : Fin.contractNth a.castSucc.castSucc (· * ·) g r.succ = g r.succ.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp; omega)
        have hR1 : Fin.contractNth a.castSucc (· * ·) (Fin.contractNth b.castSucc (· * ·) g) r =
            Fin.contractNth b.castSucc (· * ·) g r.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h1])
        have hR2 : Fin.contractNth b.castSucc (· * ·) g r.succ = g r.succ.succ :=
          Fin.contractNth_apply_of_gt _ _ _ _ (by dsimp [b'] at h2; simp; omega)
        rw [hL1, hL2, hR1, hR2]

private theorem cochainFace_cochainFace (m : ℕ) (k : Fin (m + 4)) (l : Fin (m + 3))
    (hkl : (k : ℕ) ≤ (l : ℕ)) (g : Fin (m + 3) → G) (x : X) :
    let k' : Fin (m + 3) := ⟨k.val, by omega⟩
    cochainFace G X m l (cochainFace G X (m + 1) k g x).1 (cochainFace G X (m + 1) k g x).2 =
      cochainFace G X m k' (cochainFace G X (m + 1) l.succ g x).1
        (cochainFace G X (m + 1) l.succ g x).2 := by
  intro k'
  by_cases hk0 : k = 0
  · subst hk0
    have hk'0 : k' = 0 := Fin.ext rfl
    rw [hk'0, cochainFace_zero, cochainFace_zero]
    by_cases hl0 : l = 0
    · subst hl0
      rw [cochainFace_zero,
        show (0 : Fin (m + 3)).succ = (0 : Fin (m + 2)).castSucc.succ from rfl,
        cochainFace_succ_castSucc]
      refine Prod.ext ?_ rfl
      dsimp only
      ext i
      rw [Fin.castSucc_zero]
      exact (Fin.contractNth_apply_of_gt (0 : Fin (m + 3)) (· * ·) g i.succ
        (Fin.succ_pos i)).symm
    · by_cases hl_last : l = Fin.last (m + 2)
      · subst hl_last
        rw [Fin.succ_last, cochainFace_last, cochainFace_last]
        refine Prod.ext (by ext i; rfl) ?_
        rfl
      · have hl_le : (l : ℕ) ≤ m + 1 := by
          have := l.isLt
          have h2 : (l : ℕ) ≠ m + 2 := fun h ↦ hl_last (Fin.ext h)
          omega
        have hl_pos : 0 < (l : ℕ) := Nat.pos_of_ne_zero fun h ↦ hl0 (Fin.ext h)
        let j : Fin (m + 1) := ⟨l.val - 1, by omega⟩
        have hl_eq : l = j.castSucc.succ := Fin.ext (by simp [j]; omega)
        have hlsucc_eq : l.succ = j.succ.castSucc.succ := Fin.ext (by simp [j]; omega)
        rw [hlsucc_eq, cochainFace_succ_castSucc, hl_eq, cochainFace_succ_castSucc]
        refine Prod.ext ?_ rfl
        have htc := (Fin.tail_contractNth_succ (· * ·) j.castSucc g).symm
        rwa [Fin.succ_castSucc] at htc
  · have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    have hk_le : (k : ℕ) ≤ m + 2 := by have := l.isLt; omega
    let a : Fin (m + 2) := ⟨k.val - 1, by omega⟩
    have hk_eq : k = a.castSucc.succ := Fin.ext (by simp [a]; omega)
    rw [hk_eq, cochainFace_succ_castSucc]
    by_cases hl_last : l = Fin.last (m + 2)
    · subst hl_last
      rw [cochainFace_last, Fin.succ_last, cochainFace_last]
      by_cases hk_penult : (k : ℕ) = m + 2
      · have hk'_last : k' = Fin.last (m + 2) := Fin.ext (by dsimp [k']; exact hk_penult)
        have ha_last : a = Fin.last (m + 1) := Fin.ext (by dsimp [a]; omega)
        rw [hk'_last, cochainFace_last, ha_last]
        refine Prod.ext (Fin.init_contractNth_castSucc_last (· * ·) g) ?_
        dsimp only
        rw [Fin.contractNth_castSucc_last_apply_last, ← mul_smul]
        rfl
      · let a₀ : Fin (m + 1) := ⟨k.val - 1, by omega⟩
        have hk'_eq : k' = a₀.castSucc.succ := Fin.ext (by dsimp [k', a₀]; omega)
        have ha_eq : a = a₀.castSucc := Fin.ext rfl
        rw [hk'_eq, ha_eq, cochainFace_succ_castSucc]
        refine Prod.ext (Fin.init_contractNth_castSucc (· * ·) a₀.castSucc g) ?_
        dsimp only
        rw [Fin.contractNth_castSucc_castSucc_apply_last]
    · have hl_le : (l : ℕ) ≤ m + 1 := by
        have := l.isLt
        have h2 : (l : ℕ) ≠ m + 2 := fun h ↦ hl_last (Fin.ext h)
        omega
      let b' : Fin (m + 1) := ⟨l.val - 1, by omega⟩
      let b : Fin (m + 2) := ⟨l.val, by omega⟩
      let a₀ : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      have hl_eq : l = b'.castSucc.succ := Fin.ext (by dsimp [b']; omega)
      have hlsucc_eq : l.succ = b.castSucc.succ := Fin.ext rfl
      have hk'_eq : k' = a₀.castSucc.succ := Fin.ext (by dsimp [k', a₀]; omega)
      have ha_eq : a = a₀.castSucc := Fin.ext rfl
      rw [hlsucc_eq, cochainFace_succ_castSucc, hl_eq, hk'_eq, cochainFace_succ_castSucc,
        cochainFace_succ_castSucc, ha_eq]
      refine Prod.ext ?_ rfl
      have hab : (a₀ : ℕ) < (b : ℕ) := by dsimp [a₀, b]; omega
      simpa [a₀, b, b'] using contractNth_contractNth_of_lt hab g

/-- The coboundary differential squares to the identity (`d^{m+1} ∘ d^m = 1`) in every degree
`m : ℕ`. -/
theorem functionCoboundary_comp_functionCoboundary (m : ℕ) (c : FunctionCochain G X A m) :
    functionCoboundary G X A (m + 1) (functionCoboundary G X A m c) = 1 := by
  cases m with
  | zero =>
    ext g x
    change functionCoboundary G X A 1 (functionCoboundary G X A 0 c) g x =
      (1 : FunctionCochain G X A 2) g x
    rw [functionCoboundary_one_apply]
    simp only [Pi.one_apply, functionCoboundary_zero_apply]
    have htail0 : (Fin.tail g : Fin 1 → G) 0 = g 1 := rfl
    have hinit0 : (Fin.init g : Fin 1 → G) 0 = g 0 := rfl
    have hcon0 : (Fin.contractNth 0 (· * ·) g : Fin 1 → G) 0 = g 0 * g 1 := by
      rw [Fin.contractNth_apply_of_eq 0 _ g 0 rfl]; rfl
    rw [htail0, hinit0, hcon0, mul_smul]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    calc
      c default (g 1 • x) * (c default x)⁻¹ *
          (c default x * (c default (g 0 • g 1 • x))⁻¹) *
          (c default (g 0 • g 1 • x) * (c default (g 1 • x))⁻¹)
        = (c default (g 1 • x) * (c default (g 1 • x))⁻¹) *
            ((c default x)⁻¹ * c default x) *
            ((c default (g 0 • g 1 • x))⁻¹ * c default (g 0 • g 1 • x)) := by ac_rfl
      _ = 1 := by simp
  | succ m =>
    ext g x
    simp only [Pi.one_apply]
    rw [functionCoboundary_succ_eq_prod]
    have hinner (k : Fin (m + 4)) :
        (functionCoboundary G X A (m + 1) c
            (cochainFace G X (m + 1) k g x).1 (cochainFace G X (m + 1) k g x).2) ^
          ((-1 : ℤ) ^ (k : ℕ)) =
        ∏ l : Fin (m + 3),
          (c (cochainFace G X m l (cochainFace G X (m + 1) k g x).1
              (cochainFace G X (m + 1) k g x).2).1
            (cochainFace G X m l (cochainFace G X (m + 1) k g x).1
              (cochainFace G X (m + 1) k g x).2).2) ^
            ((-1 : ℤ) ^ ((k : ℕ) + (l : ℕ))) := by
      rw [functionCoboundary_succ_eq_prod, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← zpow_mul, ← pow_add, add_comm (l : ℕ) (k : ℕ)]
    simp_rw [hinner, ← Finset.prod_product']
    let S₁ : Finset (Fin (m + 4) × Fin (m + 3)) :=
      Finset.univ.filter fun p ↦ (p.1 : ℕ) ≤ (p.2 : ℕ)
    let S₂ : Finset (Fin (m + 4) × Fin (m + 3)) :=
      Finset.univ.filter fun p ↦ (p.2 : ℕ) < (p.1 : ℕ)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext ⟨a, b⟩
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (a : ℕ) (b : ℕ)
    rw [Finset.univ_product_univ, ← hunion, Finset.prod_union hdisj]
    have hmatch :
        ∏ p ∈ S₂,
          (c (cochainFace G X m p.2 (cochainFace G X (m + 1) p.1 g x).1
              (cochainFace G X (m + 1) p.1 g x).2).1
            (cochainFace G X m p.2 (cochainFace G X (m + 1) p.1 g x).1
              (cochainFace G X (m + 1) p.1 g x).2).2) ^
            ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) =
        (∏ p ∈ S₁,
          (c (cochainFace G X m p.2 (cochainFace G X (m + 1) p.1 g x).1
              (cochainFace G X (m + 1) p.1 g x).2).1
            (cochainFace G X m p.2 (cochainFace G X (m + 1) p.1 g x).1
              (cochainFace G X (m + 1) p.1 g x).2).2) ^
            ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_bij
        (fun (p : Fin (m + 4) × Fin (m + 3)) hp ↦
          (⟨(p.2 : ℕ), by have := p.2.isLt; omega⟩,
           ⟨(p.1 : ℕ) - 1, by
             simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
             have := p.1.isLt; omega⟩))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p hp q hq heq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        exact Prod.ext (Fin.ext (by have := congrArg Fin.val h2; simp at this; omega))
          (Fin.ext (by have := congrArg Fin.val h1; simp at this; omega))
      · intro q hq
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.2.succ, ⟨(q.1 : ℕ), by have := q.2.isLt; omega⟩), ?_, ?_⟩
        · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
          omega
        · ext <;> simp
      · intro p hp
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let k : Fin (m + 4) := ⟨p.2.val, by have := p.2.isLt; omega⟩
        let l : Fin (m + 3) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
        have hkl : (k : ℕ) ≤ (l : ℕ) := by dsimp [k, l]; omega
        have hp1 : p.1 = l.succ := Fin.ext (by dsimp [l]; omega)
        have hp2 : p.2 = ⟨k.val, by omega⟩ := Fin.ext rfl
        have hface := cochainFace_cochainFace m k l hkl g x
        conv_lhs => rw [hp1, hp2]
        rw [← hface]
        have hexp : (-1 : ℤ) ^ ((l.succ : ℕ) + (k : ℕ)) =
            -((-1 : ℤ) ^ ((k : ℕ) + (l : ℕ))) := by
          rw [Fin.val_succ, add_assoc, add_comm 1 (k : ℕ), ← add_assoc, pow_succ]
          ring
        rw [hexp, zpow_neg]
    rw [hmatch, mul_inv_cancel]

end FunctionCochainComplexBoundary

section MovingFrameHomotopy

/-- Contracting homotopy `h^{m+1} : FunctionCochain G X A (m + 1) →* FunctionCochain G X A m`
associated with a map `ρ : X → G`:
* for `m = 0` (`h¹`), `(h¹ c) _ x = (c (fun _ ↦ ρ x) x)⁻¹`;
* for `m + 1` (`h^{m+2}`),
  `(h^{m+2} c) g x = c (Fin.cons (ρ (Fin.partialProd g (Fin.last (m + 1)) • x)) g) x`. -/
@[expose] def movingFrameHomotopy (G X A : Type*) [Group G] [MulAction G X] [CommGroup A]
    (ρ : X → G) : (m : ℕ) → FunctionCochain G X A (m + 1) →* FunctionCochain G X A m
  | 0 =>
    { toFun := fun c _ x ↦ (c (fun _ ↦ ρ x) x)⁻¹
      map_one' := by ext g x; simp
      map_mul' := fun c₁ c₂ ↦ by ext g x; simp [mul_comm] }
  | m + 1 =>
    { toFun := fun c g x ↦
        c (Fin.cons (ρ (Fin.partialProd g (Fin.last (m + 1)) • x)) g) x
      map_one' := by ext g x; simp
      map_mul' := fun c₁ c₂ ↦ by ext g x; rfl }

variable {G X A : Type*} [Group G] [MulAction G X] [CommGroup A]

/-- Evaluation formula for `PaperLib.MulAction.movingFrameHomotopy` in degree `1 → 0`. -/
@[simp, grind =]
theorem movingFrameHomotopy_zero_apply (ρ : X → G) (c : FunctionCochain G X A 1)
    (g : Fin 0 → G) (x : X) :
    movingFrameHomotopy G X A ρ 0 c g x = (c (fun _ ↦ ρ x) x)⁻¹ :=
  rfl

/-- Evaluation formula for `PaperLib.MulAction.movingFrameHomotopy` in degree `m + 2 → m + 1`. -/
@[simp, grind =]
theorem movingFrameHomotopy_succ_apply (ρ : X → G) (m : ℕ) (c : FunctionCochain G X A (m + 2))
    (g : Fin (m + 1) → G) (x : X) :
    movingFrameHomotopy G X A ρ (m + 1) c g x =
      c (Fin.cons (ρ (Fin.partialProd g (Fin.last (m + 1)) • x)) g) x :=
  rfl

private theorem partialProd_finOne {G : Type*} [Monoid G] (g : Fin 1 → G) :
    Fin.partialProd g (Fin.last 1) = g 0 := by
  rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.partialProd_succ,
    Fin.castSucc_zero, Fin.partialProd_zero, one_mul]

/-- **Degree-`1` contracting homotopy identity.** For any right moving frame `ρ : X → G` and any
`1`-cochain `c : FunctionCochain G X A 1`,
`d⁰ (h¹ c) * h² (d¹ c) = c`. -/
theorem functionCoboundary_movingFrameHomotopy_zero (ρ : X → G)
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (c : FunctionCochain G X A 1) :
    functionCoboundary G X A 0 (movingFrameHomotopy G X A ρ 0 c) *
      movingFrameHomotopy G X A ρ 1 (functionCoboundary G X A 1 c) = c := by
  ext g x
  simp only [Pi.mul_apply, functionCoboundary_zero_apply, movingFrameHomotopy_zero_apply,
    movingFrameHomotopy_succ_apply, functionCoboundary_one_apply]
  rw [partialProd_finOne g, Fin.tail_cons]
  have hinit :
      Fin.init (Fin.cons (α := fun _ ↦ G) (ρ (g 0 • x)) g) = fun _ : Fin 1 ↦ ρ (g 0 • x) := by
    ext i; fin_cases i; rfl
  have hcon : Fin.contractNth 0 (· * ·) (Fin.cons (ρ (g 0 • x)) g) = fun _ : Fin 1 ↦ ρ x := by
    ext i; fin_cases i
    simp [Fin.contractNth_zero_cons, (MovingFrame.isRightMovingFrame_iff.mp hρ) (g 0) x]
  have hlast : (Fin.cons (α := fun _ ↦ G) (ρ (g 0 • x)) g) (1 : Fin 2) = g 0 := rfl
  rw [hinit, hcon, hlast]
  simp only [div_eq_mul_inv, inv_inv]
  calc
    (c (fun _ ↦ ρ (g 0 • x)) (g 0 • x))⁻¹ * c (fun _ ↦ ρ x) x *
        (c g x * (c (fun _ ↦ ρ x) x)⁻¹ * c (fun _ ↦ ρ (g 0 • x)) (g 0 • x))
      = c g x *
          ((c (fun _ ↦ ρ (g 0 • x)) (g 0 • x))⁻¹ * c (fun _ ↦ ρ (g 0 • x)) (g 0 • x)) *
          (c (fun _ ↦ ρ x) x * (c (fun _ ↦ ρ x) x)⁻¹) := by ac_rfl
    _ = c g x := by simp

/-- **Degree-`1` invariantization defect identity.** For a right moving frame `ρ` and any
`1`-cochain `c`, the coboundary of the reciprocal invariantized cochain `x ↦ (c (fun _ ↦ ρ x) x)⁻¹`
multiplied by `(d¹ c) ![ρ (g • x), g] x` equals `c ![g] x`. -/
theorem movingFrameDefect_one (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ)
    (c : FunctionCochain G X A 1) (g : G) (x : X) :
    (functionCoboundary G X A 0 (movingFrameHomotopy G X A ρ 0 c) ![g] x) *
      (functionCoboundary G X A 1 c ![ρ (g • x), g] x) = c ![g] x := by
  have h := congrFun (congrFun (functionCoboundary_movingFrameHomotopy_zero ρ hρ c) ![g]) x
  simp only [Pi.mul_apply, functionCoboundary_zero_apply, movingFrameHomotopy_zero_apply,
    movingFrameHomotopy_succ_apply, functionCoboundary_one_apply] at h ⊢
  have hprod : Fin.partialProd ![g] (Fin.last 1) = g := partialProd_finOne ![g]
  have hcons : Fin.cons (ρ (g • x)) ![g] = ![ρ (g • x), g] := by
    ext i; fin_cases i <;> rfl
  rwa [hprod, hcons] at h

/-- **Higher-degree contracting homotopy identity.** For every `m : ℕ`, every right moving frame
`ρ : X → G`, and every cochain `c : FunctionCochain G X A (m + 2)`,
`d^{m+1} (h^{m+2} c) * h^{m+3} (d^{m+2} c) = c`. -/
theorem functionCoboundary_movingFrameHomotopy_succ (ρ : X → G)
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (m : ℕ) (c : FunctionCochain G X A (m + 2)) :
    functionCoboundary G X A (m + 1) (movingFrameHomotopy G X A ρ (m + 1) c) *
      movingFrameHomotopy G X A ρ (m + 2) (functionCoboundary G X A (m + 2) c) = c := by
  ext g x
  simp only [Pi.mul_apply, functionCoboundary_succ_apply, movingFrameHomotopy_succ_apply]
  set P : G := Fin.partialProd g (Fin.last (m + 2))
  set R : G := ρ (P • x)
  have hR0 : R * g 0 = ρ (Fin.partialProd (Fin.tail g) (Fin.last (m + 1)) • x) := by
    dsimp [R, P]
    rw [Fin.partialProd_last_eq_mul_tail, mul_smul,
      (MovingFrame.isRightMovingFrame_iff.mp hρ) (g 0), inv_mul_cancel_right]
    rfl
  have hcon_eq (j : Fin (m + 1)) :
      Fin.partialProd (Fin.contractNth j.castSucc (· * ·) g) (Fin.last (m + 1)) = P :=
    Fin.partialProd_contractNth_castSucc j g
  have hinit_eq :
      P • x = Fin.partialProd (Fin.init g) (Fin.last (m + 1)) • (g (Fin.last (m + 1)) • x) := by
    dsimp [P]
    rw [Fin.partialProd_last_eq_init_mul, mul_smul]
  have hinit_cons : Fin.init (Fin.cons (α := fun _ ↦ G) R g) = Fin.cons R (Fin.init g) := by
    ext i
    cases i using Fin.cases <;> rfl
  have hlast_cons : (Fin.cons (α := fun _ ↦ G) R g) (Fin.last (m + 2)) = g (Fin.last (m + 1)) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hprod_split :
      (∏ j : Fin (m + 2),
        (c (Fin.contractNth j.castSucc (· * ·) (Fin.cons R g)) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) =
      (c (Fin.cons (R * g 0) (Fin.tail g)) x) ^ (-1 : ℤ) *
        ∏ j : Fin (m + 1),
          (c (Fin.cons R (Fin.contractNth j.castSucc (· * ·) g)) x) ^
            ((-1 : ℤ) ^ ((j : ℕ) + 2)) := by
    rw [Fin.prod_univ_succ]
    congr 1
    · rw [Fin.castSucc_zero, Fin.contractNth_zero_cons]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.castSucc_succ, Fin.contractNth_succ_cons]
      rfl
  rw [Fin.tail_cons, hinit_cons, hlast_cons, hprod_split]
  have hterm0 :
      c (Fin.cons (ρ (Fin.partialProd (Fin.tail g) (Fin.last (m + 1)) • x)) (Fin.tail g)) x *
        (c (Fin.cons (R * g 0) (Fin.tail g)) x) ^ (-1 : ℤ) = 1 := by
    rw [hR0, zpow_neg_one, mul_inv_cancel]
  have htermMid :
      (∏ j : Fin (m + 1),
        (c (Fin.cons
          (ρ (Fin.partialProd (Fin.contractNth j.castSucc (· * ·) g) (Fin.last (m + 1)) • x))
          (Fin.contractNth j.castSucc (· * ·) g)) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
      (∏ j : Fin (m + 1),
        (c (Fin.cons R (Fin.contractNth j.castSucc (· * ·) g)) x) ^
          ((-1 : ℤ) ^ ((j : ℕ) + 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [hcon_eq j]
    change (c (Fin.cons R (Fin.contractNth j.castSucc (· * ·) g)) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) *
      (c (Fin.cons R (Fin.contractNth j.castSucc (· * ·) g)) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 2)) = 1
    rw [← zpow_add, show (-1 : ℤ) ^ ((j : ℕ) + 1) + (-1 : ℤ) ^ ((j : ℕ) + 2) = 0 by
      rw [pow_succ]; ring, zpow_zero]
  have htermLast :
      (c (Fin.cons
        (ρ (Fin.partialProd (Fin.init g) (Fin.last (m + 1)) • (g (Fin.last (m + 1)) • x)))
        (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2)) *
      (c (Fin.cons R (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 3)) = 1 := by
    rw [← hinit_eq]
    change (c (Fin.cons R (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2)) *
      (c (Fin.cons R (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 3)) = 1
    rw [← zpow_add, show (-1 : ℤ) ^ (m + 2) + (-1 : ℤ) ^ (m + 3) = 0 by
      rw [pow_succ]; ring, zpow_zero]
  calc
    (c (Fin.cons (ρ (Fin.partialProd (Fin.tail g) (Fin.last (m + 1)) • x)) (Fin.tail g)) x *
        ∏ j : Fin (m + 1),
          (c (Fin.cons
            (ρ (Fin.partialProd (Fin.contractNth j.castSucc (· * ·) g) (Fin.last (m + 1)) • x))
            (Fin.contractNth j.castSucc (· * ·) g)) x) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
      (c (Fin.cons
        (ρ (Fin.partialProd (Fin.init g) (Fin.last (m + 1)) • (g (Fin.last (m + 1)) • x)))
        (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 2)) *
      ((c g x *
        ((c (Fin.cons (R * g 0) (Fin.tail g)) x) ^ (-1 : ℤ) *
          ∏ j : Fin (m + 1),
            (c (Fin.cons R (Fin.contractNth j.castSucc (· * ·) g)) x) ^
              ((-1 : ℤ) ^ ((j : ℕ) + 2)))) *
        (c (Fin.cons R (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^ ((-1 : ℤ) ^ (m + 3)))
      = c g x *
          ((c (Fin.cons (ρ (Fin.partialProd (Fin.tail g) (Fin.last (m + 1)) • x)) (Fin.tail g)) x *
              (c (Fin.cons (R * g 0) (Fin.tail g)) x) ^ (-1 : ℤ)) *
            ((∏ j : Fin (m + 1),
              (c (Fin.cons (ρ (Fin.partialProd (Fin.contractNth j.castSucc (· * ·) g)
                (Fin.last (m + 1)) • x)) (Fin.contractNth j.castSucc (· * ·) g)) x) ^
                  ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
              (∏ j : Fin (m + 1),
                (c (Fin.cons R (Fin.contractNth j.castSucc (· * ·) g)) x) ^
                  ((-1 : ℤ) ^ ((j : ℕ) + 2)))) *
            ((c (Fin.cons (ρ (Fin.partialProd (Fin.init g) (Fin.last (m + 1)) •
                (g (Fin.last (m + 1)) • x))) (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^
                  ((-1 : ℤ) ^ (m + 2)) *
              (c (Fin.cons R (Fin.init g)) (g (Fin.last (m + 1)) • x)) ^
                ((-1 : ℤ) ^ (m + 3)))) := by
        ac_rfl
    _ = c g x * (1 * 1 * 1) := by rw [hterm0, htermMid, htermLast]
    _ = c g x := by simp

/-- **Explicit cocycle primitives in all positive degrees.** Every `(m + 1)`-cocycle `c` for
`PaperLib.MulAction.functionCoboundary` is the coboundary of
`PaperLib.MulAction.movingFrameHomotopy G X A ρ m c`. -/
theorem exists_coboundary_eq_of_coboundary_eq_one (ρ : X → G)
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (m : ℕ) {c : FunctionCochain G X A (m + 1)}
    (hc : functionCoboundary G X A (m + 1) c = 1) :
    functionCoboundary G X A m (movingFrameHomotopy G X A ρ m c) = c := by
  cases m with
  | zero =>
    have h := functionCoboundary_movingFrameHomotopy_zero ρ hρ c
    rwa [hc, map_one, mul_one] at h
  | succ m =>
    have h := functionCoboundary_movingFrameHomotopy_succ ρ hρ m c
    rwa [hc, map_one, mul_one] at h

end MovingFrameHomotopy

section MathlibBridge

universe u

open CategoryTheory Limits

/-- Additive `CochainComplex (ModuleCat ℤ) ℕ` of multiplicative function cochains
`Additive (FunctionCochain G X A m)` with differential `functionCoboundary`. -/
@[expose] noncomputable def functionCochainComplex (G X A : Type*) [Group G] [MulAction G X]
    [CommGroup A] :
    CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of
    (fun m ↦ ModuleCat.of ℤ (Additive (FunctionCochain G X A m)))
    (fun m ↦ ModuleCat.ofHom
      ((AddMonoidHom.toIntLinearMap
        (MonoidHom.toAdditive (functionCoboundary G X A m)))))
    (fun m ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ Additive.toMul.injective ?_)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_ofHom,
        AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, toMul_ofMul,
        functionCoboundary_comp_functionCoboundary, ModuleCat.hom_zero, LinearMap.zero_apply]
      rfl)

/-- Evaluation of the `m`-th differential in `PaperLib.MulAction.functionCochainComplex`. -/
@[simp]
theorem functionCochainComplex_d_apply {G X A : Type*} [Group G] [MulAction G X] [CommGroup A]
    (m : ℕ) (c : Additive (FunctionCochain G X A m)) :
    ((functionCochainComplex G X A).d m (m + 1)) c =
      Additive.ofMul (functionCoboundary G X A m (Additive.toMul c)) := by
  simp only [functionCochainComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  rfl

/-- Acyclicity of `PaperLib.MulAction.functionCochainComplex` in every positive degree `m + 1`
whenever a right moving frame `ρ : X → G` exists. -/
theorem isZero_homology_functionCochainComplex {G X A : Type*} [Group G] [MulAction G X]
    [CommGroup A] (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) (m : ℕ) :
    IsZero ((functionCochainComplex G X A).homology (m + 1)) := by
  refine HomologicalComplex.ExactAt.isZero_homology ?_
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  dsimp only [functionCochainComplex] at c hc ⊢
  simp only [HomologicalComplex.shortComplexFunctor'_obj_g,
    HomologicalComplex.shortComplexFunctor'_obj_f, CochainComplex.of_d, ModuleCat.hom_ofHom] at hc ⊢
  have hc1 : functionCoboundary G X A (m + 1) (Additive.toMul c) = 1 :=
    ofMul_eq_zero.mp hc
  exact ⟨Additive.ofMul (movingFrameHomotopy G X A ρ m (Additive.toMul c)),
    congrArg Additive.ofMul (exists_coboundary_eq_of_coboundary_eq_one ρ hρ m hc1)⟩

/-- Indicator cutoff `x ↦ if ρ x = 1 then 1 else 0` attached to a moving frame `ρ : X → G`. -/
noncomputable def movingFrameCutoff (k : Type*) [Semiring k] {G X : Type*} (ρ : X → G)
    [One G] (x : X) : k := by
  classical
  exact if ρ x = 1 then 1 else 0

/-- For any right moving frame `ρ : X → G`, the orbit translates of `movingFrameCutoff k ρ`
sum finitely to `1` at every point `x : X`. -/
theorem finsum_movingFrameCutoff_smul (k : Type*) [Semiring k] {G X : Type*} [Group G]
    [MulAction G X] (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) (x : X) :
    ∑ᶠ g : G, movingFrameCutoff k ρ (g • x) = 1 := by
  classical
  have hfn : (fun g : G ↦ movingFrameCutoff k ρ (g • x)) =
      fun g : G ↦ if g = ρ x then 1 else 0 := by
    ext g
    simp only [movingFrameCutoff, (MovingFrame.isRightMovingFrame_iff.mp hρ) g x]
    have heq : ρ x * g⁻¹ = 1 ↔ g = ρ x := by
      rw [mul_inv_eq_one, eq_comm]
    simp [heq]
  rw [hfn, finsum_eq_single _ (ρ x) (fun g hg ↦ by simp [hg])]
  simp

/-- Contracting homotopy on `groupCohomology.inhomogeneousCochains (Rep.of (φ.funLeft X))`
induced by a right moving frame `ρ : X → G` for any `k`-linear `G`-representation `φ`. -/
noncomputable def movingFrameCutoffHomotopy {k G A X : Type u} [CommRing k] [Group G]
    [AddCommGroup A] [Module k A] [MulAction G X] (φ : Representation k G A)
    (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) :
    Homotopy (𝟙 (groupCohomology.inhomogeneousCochains (Rep.of (φ.funLeft X))))
      (TauCeti.groupCohomology.cutoffCochainMap φ (finsum_movingFrameCutoff_smul k ρ hρ)) :=
  TauCeti.groupCohomology.cutoffHomotopy φ (finsum_movingFrameCutoff_smul k ρ hρ)

/-- For any `k`-linear `G`-representation `φ` and any `G`-action admitting a right moving frame,
the positive-degree group cohomology `H^{n+1}(G, X → A)` is a subsingleton. -/
theorem subsingleton_groupCohomology_funLeft_of_isRightMovingFrame {k G A X : Type u}
    [CommRing k] [Group G] [AddCommGroup A] [Module k A] [MulAction G X]
    (φ : Representation k G A) (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) (n : ℕ) :
    Subsingleton (groupCohomology (Rep.of (φ.funLeft X)) (n + 1)) :=
  TauCeti.groupCohomology.subsingleton_funLeft_of_finsum_smul_eq_one φ
    (finsum_movingFrameCutoff_smul k ρ hρ) n

/-- For any `k`-linear `G`-representation `φ` and any `G`-action admitting a right moving frame,
the positive-degree group cohomology `H^{n+1}(G, X → A)` is zero in `ModuleCat k`. -/
theorem isZero_groupCohomology_funLeft_of_isRightMovingFrame {k G A X : Type u}
    [CommRing k] [Group G] [AddCommGroup A] [Module k A] [MulAction G X]
    (φ : Representation k G A) (ρ : X → G) (hρ : MovingFrame.IsRightMovingFrame G ρ) (n : ℕ) :
    IsZero (groupCohomology (Rep.of (φ.funLeft X)) (n + 1)) :=
  ModuleCat.isZero_iff_subsingleton.mpr
    (subsingleton_groupCohomology_funLeft_of_isRightMovingFrame φ ρ hρ n)

private theorem triSign_sq (m : ℕ) :
    ((-1 : ℤ) ^ ((m.pred * m.pred.pred) / 2)) *
      ((-1 : ℤ) ^ ((m.pred * m.pred.pred) / 2)) = 1 := by
  rw [← pow_add, ← two_mul]
  exact (even_two_mul _).neg_one_pow

private theorem triSign_succ_mul (n : ℕ) :
    ((-1 : ℤ) ^ (((n + 2).pred * (n + 2).pred.pred) / 2)) *
      ((-1 : ℤ) ^ (((n + 1).pred * (n + 1).pred.pred) / 2)) = (-1 : ℤ) ^ (n + 2) := by
  simp only [Nat.pred_succ, Nat.pred_eq_sub_one]
  rw [← pow_add]
  have hsum : (n + 1) * n / 2 + n * (n - 1) / 2 = n * n := by
    cases n with
    | zero => simp
    | succ k =>
      have hdvd : 2 ∣ (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (k + 1)).two_dvd
      have hdiv : ((k + 1) * k) / 2 + ((k + 1) * (k + 2)) / 2 =
          ((k + 1) * k + (k + 1) * (k + 2)) / 2 :=
        (Nat.add_div_of_dvd_right hdvd).symm
      have hnum : (k + 1) * k + (k + 1) * (k + 2) = 2 * ((k + 1) * (k + 1)) := by ring
      calc (k + 2) * (k + 1) / 2 + (k + 1) * (k + 1 - 1) / 2
          = (k + 1) * k / 2 + (k + 1) * (k + 2) / 2 := by
            rw [Nat.add_sub_cancel, Nat.mul_comm (k + 2), add_comm]
        _ = ((k + 1) * k + (k + 1) * (k + 2)) / 2 := hdiv
        _ = (2 * ((k + 1) * (k + 1))) / 2 := by rw [hnum]
        _ = (k + 1) * (k + 1) := Nat.mul_div_right _ (by decide)
  rw [hsum]
  have heq : (n * n) % 2 = (n + 2) % 2 := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : (r + r) * (r + r) = 2 * (2 * r * r) := by ring
      omega
    · have h2 : (2 * r + 1) * (2 * r + 1) = 2 * (2 * r * r + 2 * r) + 1 := by ring
      omega
  exact (neg_one_pow_eq_pow_mod_two (n * n)).trans (by
    rw [heq]
    exact (neg_one_pow_eq_pow_mod_two (n + 2)).symm)

/-- Degree-wise `ℤ`-linear equivalence between `Additive (FunctionCochain G X A m)` and the
degree-`m` inhomogeneous cochains of `Rep.of ((Representation.trivial ℤ G (Additive A)).funLeft X)`,
given by tuple reversal, coordinate inversion, and the sign `(-1)^{(m-1)(m-2)/2}`. -/
def cochainIsoLinearEquiv (G X A : Type) [Group G] [MulAction G X] [CommGroup A]
    (m : ℕ) :
    Additive (FunctionCochain G X A m) ≃ₗ[ℤ]
      ((Fin m → G) → (Rep.of ((Representation.trivial ℤ G (Additive A)).funLeft X))) where
  toFun c g x :=
    Additive.ofMul (((Additive.toMul c) (fun i ↦ (g (Fin.rev i))⁻¹) x) ^
      ((-1 : ℤ) ^ ((m.pred * m.pred.pred) / 2)))
  invFun f :=
    Additive.ofMul fun g x ↦
      (Additive.toMul (f (fun i ↦ (g (Fin.rev i))⁻¹) x)) ^
        ((-1 : ℤ) ^ ((m.pred * m.pred.pred) / 2))
  left_inv c := by
    apply Additive.toMul.injective
    funext g x
    simp only [toMul_ofMul, ← zpow_mul, Fin.rev_rev, inv_inv, triSign_sq, zpow_one]
  right_inv f := by
    funext g x
    apply Additive.toMul.injective
    simp only [toMul_ofMul, ← zpow_mul, Fin.rev_rev, inv_inv, triSign_sq, zpow_one]
  map_add' c₁ c₂ := by
    funext g x
    apply Additive.toMul.injective
    simp [mul_zpow]
  map_smul' r c := by
    funext g x
    apply Additive.toMul.injective
    simp only [toMul_ofMul, toMul_zsmul, Pi.smul_apply, RingHom.id_apply]
    have hzpow : (Additive.toMul c ^ r) (fun i ↦ (g (Fin.rev i))⁻¹) x =
        (Additive.toMul c (fun i ↦ (g (Fin.rev i))⁻¹) x) ^ r := rfl
    rw [hzpow, ← zpow_mul, ← zpow_mul, mul_comm r]

/-- Explicit cochain complex isomorphism between `PaperLib.MulAction.functionCochainComplex G X A`
and Mathlib's `groupCohomology.inhomogeneousCochains` of the contragredient representation
`Rep.of ((Representation.trivial ℤ G (Additive A)).funLeft X)`. -/
noncomputable def functionCochainComplexIsoInhomogeneousCochains (G X A : Type)
    [Group G] [MulAction G X] [CommGroup A] :
    functionCochainComplex G X A ≅
      groupCohomology.inhomogeneousCochains
        (Rep.of ((Representation.trivial ℤ G (Additive A)).funLeft X)) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ (cochainIsoLinearEquiv G X A m).toModuleIso) ?_
  rintro i j (rfl : i + 1 = j)
  dsimp only [functionCochainComplex]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ funext fun g ↦ funext fun x ↦ ?_)
  simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.coe_coe, ModuleCat.hom_ofHom, CochainComplex.of_d,
    inhomogeneousCochains.d_hom_apply, Representation.funLeft_apply,
    Representation.trivial_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  apply Additive.toMul.injective
  simp only [cochainIsoLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    toMul_ofMul, toMul_add, toMul_sum, toMul_zsmul]
  set c' : FunctionCochain G X A i := Additive.toMul c
  rw [show Additive.toMul ((MonoidHom.toAdditive (functionCoboundary G X A i)).toIntLinearMap c) =
    functionCoboundary G X A i c' from rfl]
  cases i with
  | zero =>
    have hs1 : ((-1 : ℤ) ^ (((0 + 1).pred * (0 + 1).pred.pred) / 2)) = 1 := rfl
    have hs0 : ((-1 : ℤ) ^ ((Nat.pred 0 * (Nat.pred 0).pred) / 2)) = 1 := rfl
    rw [functionCoboundary_zero_apply, hs1, hs0]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.val_zero, zero_add, pow_one,
      zpow_one, zpow_neg_one]
    have hfin0_1 : (fun i : Fin 0 ↦ (g i.rev.succ)⁻¹) = default := Subsingleton.elim _ _
    have hfin0_2 : (fun i : Fin 0 ↦ ((0 : Fin (0 + 1)).contractNth (· * ·) g i.rev)⁻¹) = default :=
      Subsingleton.elim _ _
    rw [hfin0_1, hfin0_2, Fin.rev_zero, Fin.last_zero, div_eq_mul_inv]
  | succ n =>
    set h : Fin (n + 2) → G := fun k ↦ (g (Fin.rev k))⁻¹
    rw [functionCoboundary_succ_apply]
    have hrev_tail : Fin.tail h = fun k : Fin (n + 1) ↦ (Fin.init g (Fin.rev k))⁻¹ := by
      ext k
      simp [h, Fin.tail, Fin.init, Fin.rev_succ]
    have hrev_init : Fin.init h = fun k : Fin (n + 1) ↦ (Fin.tail g (Fin.rev k))⁻¹ := by
      ext k
      simp [h, Fin.init, Fin.tail, Fin.rev_castSucc]
    have hrev_last : h (Fin.last (n + 1)) = (g 0)⁻¹ := by
      simp [h, Fin.rev_last]
    have hrev_contract (j : Fin (n + 1)) :
        Fin.contractNth j.castSucc (· * ·) h =
          fun k : Fin (n + 1) ↦ (Fin.contractNth (Fin.rev j).castSucc (· * ·) g (Fin.rev k))⁻¹ := by
      ext k
      rcases lt_trichotomy (k : ℕ) (j : ℕ) with hlt | heq | hgt
      · have hgt' : ((Fin.rev j).castSucc : Fin (n + 2)).val < (k.rev : ℕ) := by
          simp [Fin.val_rev, Fin.val_castSucc]; omega
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hlt),
          Fin.contractNth_apply_of_gt _ _ _ _ hgt']
        simp only [h]
        exact congrArg (fun i ↦ (g i)⁻¹) (Fin.ext (by simp [Fin.val_rev, Fin.val_castSucc]; omega))
      · have heq' : (k.rev : ℕ) = ((Fin.rev j).castSucc : Fin (n + 2)).val := by
          simp [Fin.val_rev, Fin.val_castSucc]; omega
        rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using heq),
          Fin.contractNth_apply_of_eq _ _ _ _ heq']
        simp only [h, mul_inv_rev]
        exact congrArg₂ (· * ·)
          (congrArg (fun i ↦ (g i)⁻¹) (Fin.ext (by simp [Fin.val_rev]; omega)))
          (congrArg (fun i ↦ (g i)⁻¹) (Fin.ext (by simp [Fin.val_rev])))
      · have hlt' : (k.rev : ℕ) < ((Fin.rev j).castSucc : Fin (n + 2)).val := by
          simp [Fin.val_rev, Fin.val_castSucc]; omega
        rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hgt),
          Fin.contractNth_apply_of_lt _ _ _ _ hlt']
        simp only [h]
        exact congrArg (fun i ↦ (g i)⁻¹) (Fin.ext (by simp [Fin.val_rev]))
    rw [hrev_tail, hrev_init, hrev_last]
    simp_rw [hrev_contract]
    set s₂ : ℤ := (-1 : ℤ) ^ ((n + 2).pred * (n + 2).pred.pred / 2)
    set s₁ : ℤ := (-1 : ℤ) ^ ((n + 1).pred * (n + 1).pred.pred / 2)
    have hpar : s₂ * s₁ = (-1 : ℤ) ^ (n + 2) := triSign_succ_mul n
    have hs₂_sq : s₂ * s₂ = 1 := triSign_sq (n + 2)
    have hneg1_sq : (-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 2) = 1 := by
      rw [← pow_add, ← two_mul]
      exact (even_two_mul _).neg_one_pow
    have hs_rel : (-1 : ℤ) ^ (n + 2) * s₂ = s₁ := by
      calc (-1 : ℤ) ^ (n + 2) * s₂ = (s₂ * s₁) * s₂ := by rw [← hpar]
      _ = (s₂ * s₂) * s₁ := by ring
      _ = s₁ := by rw [hs₂_sq, one_mul]
    have hs₂_eq : s₂ = s₁ * (-1 : ℤ) ^ (n + 2) := by
      calc s₂ = ((-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 2)) * s₂ := by rw [hneg1_sq, one_mul]
      _ = ((-1 : ℤ) ^ (n + 2) * s₂) * (-1 : ℤ) ^ (n + 2) := by ring
      _ = s₁ * (-1 : ℤ) ^ (n + 2) := by rw [hs_rel]
    rw [mul_zpow, mul_zpow, ← Finset.prod_zpow, ← zpow_mul, hs_rel]
    simp_rw [← zpow_mul]
    have hmid_prod :
        (∏ j : Fin (n + 1),
          (c' (fun k : Fin (n + 1) ↦
            (Fin.contractNth (Fin.rev j).castSucc (· * ·) g (Fin.rev k))⁻¹) x) ^
            ((-1 : ℤ) ^ ((j : ℕ) + 1) * s₂)) =
        ∏ j : Fin (n + 1),
          (c' (fun k : Fin (n + 1) ↦
            (Fin.contractNth j.castSucc (· * ·) g (Fin.rev k))⁻¹) x) ^
            (s₁ * (-1 : ℤ) ^ ((j : ℕ) + 1)) := by
      refine Fintype.prod_equiv (Fin.revPerm) _ _ fun j ↦ ?_
      simp only [Fin.revPerm_apply]
      congr 1
      have hsign : (-1 : ℤ) ^ ((j : ℕ) + 1) * s₂ = s₁ * (-1 : ℤ) ^ (((Fin.rev j) : ℕ) + 1) := by
        have h1 : (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (((Fin.rev j) : ℕ) + 1) =
            (-1 : ℤ) ^ (n + 2) := by
          rw [← pow_add, show (j : ℕ) + 1 + ((Fin.rev j : ℕ) + 1) = n + 2 by
            simp [Fin.val_rev]; omega]
        have hsq : (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ ((j : ℕ) + 1) = 1 := by
          rw [← pow_add, ← two_mul]
          exact (even_two_mul _).neg_one_pow
        calc (-1 : ℤ) ^ ((j : ℕ) + 1) * s₂
            = (-1 : ℤ) ^ ((j : ℕ) + 1) * (s₁ * (-1 : ℤ) ^ (n + 2)) := by rw [hs₂_eq]
          _ = s₁ * ((-1 : ℤ) ^ ((j : ℕ) + 1) *
                ((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (((Fin.rev j) : ℕ) + 1))) := by
                rw [h1]; ring
          _ = s₁ * (((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ ((j : ℕ) + 1)) *
                (-1 : ℤ) ^ (((Fin.rev j) : ℕ) + 1)) := by ring
          _ = s₁ * (-1 : ℤ) ^ (((Fin.rev j) : ℕ) + 1) := by rw [hsq, one_mul]
      rw [hsign]
    rw [hmid_prod, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.contractNth_last]
    rw [show s₁ * (-1 : ℤ) ^ (n + 1 + 1) = s₂ from hs₂_eq.symm]
    have htail_eq : (fun i : Fin (n + 1) ↦ (g i.rev.succ)⁻¹) =
        fun k : Fin (n + 1) ↦ (Fin.tail g k.rev)⁻¹ := rfl
    rw [htail_eq]
    ac_rfl

end MathlibBridge

section Witness

/-- Concrete nontrivial cohomology-vanishing witness: for the left translation action of
`Equiv.Perm (Fin 3)` on `Equiv.Perm (Fin 3) × ℤ` equipped with `regularProdRightFrame`, every
`2`-cocycle with values in `ℤˣ` is an explicit coboundary and `H²` vanishes. -/
theorem exists_nontrivial_movingFrameCohomology_vanishing :
    let G := Equiv.Perm (Fin 3)
    let X := G × ℤ
    let _ : MulAction G X := regularProdMulAction G ℤ
    (∀ c : FunctionCochain G X ℤˣ 2,
      functionCoboundary G X ℤˣ 2 c = 1 →
        functionCoboundary G X ℤˣ 1 (movingFrameHomotopy G X ℤˣ (regularProdRightFrame G ℤ) 1 c) =
          c) ∧
    Subsingleton (groupCohomology
      (Rep.of ((Representation.trivial ℤ G (Additive ℤˣ)).funLeft X)) 2) := by
  let G := Equiv.Perm (Fin 3)
  let X := G × ℤ
  let _ : MulAction G X := regularProdMulAction G ℤ
  have hρ := isRightMovingFrame_regularProdRightFrame G ℤ
  refine ⟨fun c hc ↦ exists_coboundary_eq_of_coboundary_eq_one
      (regularProdRightFrame G ℤ) hρ 1 hc, ?_⟩
  exact subsingleton_groupCohomology_funLeft_of_isRightMovingFrame
    (Representation.trivial ℤ G (Additive ℤˣ)) (regularProdRightFrame G ℤ) hρ 1

end Witness

end PaperLib.MulAction
