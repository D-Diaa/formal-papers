/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate-Word Multi-Index Derivatives and Integration by Parts

Euclidean multi-index words `multiIndexWord α : List (Fin n)`, iterated coordinate line
derivations `wordLineDeriv w`, exact differentiation of directional polynomial powers
`y ↦ ⟪ξ, y - y₀⟫ ^ m`, support preservation for `coordinateDeriv`, and iterated integration by
parts against the real inner product on an inner product space.

## Main declarations

- `PaperLib.Analysis.Calculus.coordBasis`, `PaperLib.Analysis.Calculus.coordBasis_apply`
- `PaperLib.Analysis.Calculus.multiIndexWord`, `PaperLib.Analysis.Calculus.length_multiIndexWord`,
  `PaperLib.Analysis.Calculus.list_prod_map_multiIndexWord`,
  `PaperLib.Analysis.Calculus.prod_get_eq_list_prod_map`,
  `PaperLib.Analysis.Calculus.multiIndexFinset`, `PaperLib.Analysis.Calculus.sum_multiIndexFinset`
- `PaperLib.Analysis.Calculus.wordLineDeriv`, `PaperLib.Analysis.Calculus.wordLineDeriv_apply`,
  `PaperLib.Analysis.Calculus.multiIndexDeriv_coordBasis_apply`
- `PaperLib.Analysis.Calculus.coordinateDeriv_inner_sub_pow`,
  `PaperLib.Analysis.Calculus.coordinateDeriv_inner_sub_pow_self`
- `PaperLib.Analysis.Calculus.tsupport_coordinateDeriv_subset`,
  `PaperLib.Analysis.Calculus.hasCompactSupport_coordinateDeriv`,
  `PaperLib.Analysis.Calculus.integral_inner_coordinateDeriv_left`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Module Set Topology TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Nat

namespace PaperLib.Analysis.Calculus

section MultiIndexTools

/-- Standard orthonormal basis of `CoordinateSpace n` as a `Module.Basis`. -/
def coordBasis (n : ℕ) : Module.Basis (Fin n) ℝ (CoordinateSpace n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

@[simp] theorem coordBasis_apply (n : ℕ) (a : Fin n) :
    coordBasis n a = EuclideanSpace.single a (1 : ℝ) := by
  simp [coordBasis, EuclideanSpace.basisFun_apply]

/-- Canonical word of coordinate indices representing a multi-index `α : Fin n → ℕ`. -/
def multiIndexWord {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun a ↦ List.replicate (α a) a

/-- The length of `multiIndexWord α` equals the total degree `∑ a, α a`. -/
theorem length_multiIndexWord {n : ℕ} (α : Fin n → ℕ) :
    (multiIndexWord α).length = ∑ a : Fin n, α a := by
  rw [multiIndexWord, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Fin.sum_univ_def]

private theorem list_prod_flatMap {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- The product of `g` along `multiIndexWord α` equals the monomial `∏ a, (g a) ^ (α a)`. -/
theorem list_prod_map_multiIndexWord {n : ℕ} {M : Type*} [CommMonoid M]
    (g : Fin n → M) (α : Fin n → ℕ) :
    ((multiIndexWord α).map g).prod = ∏ a : Fin n, (g a) ^ (α a) := by
  rw [multiIndexWord, List.map_flatMap, list_prod_flatMap]
  simp only [List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def]

/-- Indexing a product over `Fin l.length` matches `(l.map g).prod`. -/
theorem prod_get_eq_list_prod_map {α : Type*} {M : Type*} [CommMonoid M]
    (l : List α) (g : α → M) :
    (∏ j : Fin l.length, g (l.get j)) = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    change (∏ j : Fin (l.length + 1), g ((a :: l).get j)) = _
    rw [Fin.prod_univ_succ]
    simp only [List.get_cons_zero]
    exact congrArg (g a * ·) ih

/-- Finite index set of multi-indices of total order `≤ d`. -/
def multiIndexFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.range (d + 1)).biUnion fun k ↦ piAntidiag Finset.univ k

/-- Partitioning a sum over `multiIndexFinset n d` by total degree `k ≤ d`. -/
theorem sum_multiIndexFinset {n d : ℕ} {β : Type*} [AddCommMonoid β] (f : (Fin n → ℕ) → β) :
    ∑ α ∈ multiIndexFinset n d, f α =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k, f α := by
  rw [multiIndexFinset, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro α h₁ h₂
  rw [mem_piAntidiag] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

/-- Iterated product of coordinate `lineDerivation`s along a word `w`. -/
def wordLineDeriv {n : ℕ} (w : List (Fin n)) :
    Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
  (w.map fun a ↦ (lineDerivation ℝ (coordBasis n a) :
    Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)).prod

/-- Pointwise action of `wordLineDeriv w` agrees with `coordinateDeriv w`. -/
theorem wordLineDeriv_apply {n : ℕ} (w : List (Fin n))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) (y : CoordinateSpace n) :
    wordLineDeriv w f y = coordinateDeriv w f y := by
  induction w generalizing y with
  | nil => simp [wordLineDeriv]
  | cons a ws ih =>
    rw [wordLineDeriv, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      Derivation.coeFn_coe, lineDerivation_apply_apply, coordBasis_apply, coordinateDeriv_cons]
    exact congrArg (fun g ↦ fderiv ℝ g y (EuclideanSpace.single a 1)) (funext fun z ↦ ih z)

private theorem multiIndexDeriv_mask_eq_list_prod {n : ℕ}
    (d : Fin n → Derivation ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    (hd : ∀ a b, Commute
      (d a : Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
      (d b : Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯))
    (α : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    multiIndexDeriv d hd (fun a ↦ if a ∈ l then α a else 0) =
      (l.flatMap fun a ↦ List.replicate (α a)
        (d a : Module.End ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)).prod := by
  induction l with
  | nil => simp [show (fun _ : Fin n ↦ (0 : ℕ)) = 0 from rfl, multiIndexDeriv_zero]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hsplit : (fun b ↦ if b ∈ a :: l then α b else 0) =
        Pi.single a (α a) + fun b ↦ if b ∈ l then α b else 0 := by
      ext b
      by_cases hba : b = a
      · subst hba; simp [hl.1]
      · simp [hba, Pi.single_eq_of_ne]
    rw [hsplit, multiIndexDeriv_add, multiIndexDeriv_single, ih hl.2,
      List.flatMap_cons, List.prod_append, List.prod_replicate]

/-- Pointwise action of `multiIndexDeriv` along coordinate basis directions agrees with
`coordinateDeriv (multiIndexWord α)`. -/
theorem multiIndexDeriv_coordBasis_apply {n : ℕ} (α : Fin n → ℕ)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) (y : CoordinateSpace n) :
    multiIndexDeriv (fun a ↦ lineDerivation ℝ (coordBasis n a))
        (fun a b ↦ commute_lineDerivation (coordBasis n a) (coordBasis n b)) α f y =
      coordinateDeriv (multiIndexWord α) f y := by
  rw [← wordLineDeriv_apply]
  congr 2
  have hmask : (fun a : Fin n ↦ if a ∈ List.finRange n then α a else 0) = α :=
    funext fun a ↦ by simp
  conv_lhs => rw [← hmask]
  rw [multiIndexDeriv_mask_eq_list_prod _ _ α _ (List.nodup_finRange n),
    wordLineDeriv, multiIndexWord, List.map_flatMap]
  simp [List.map_replicate]

/-- Exact derivative of the polynomial `y ↦ ⟪ξ, y - y₀⟫ ^ m` along any coordinate word `w`. -/
theorem coordinateDeriv_inner_sub_pow {n : ℕ} (ξ y₀ : CoordinateSpace n) (m : ℕ)
    (w : List (Fin n)) (y : CoordinateSpace n) :
    coordinateDeriv w (fun z ↦ ⟪ξ, z - y₀⟫ ^ m) y =
      (m.descFactorial w.length : ℝ) * ((w.map fun a ↦ ξ a).prod) *
        ⟪ξ, y - y₀⟫ ^ (m - w.length) := by
  induction w generalizing y with
  | nil => simp
  | cons a ws ih =>
    rw [coordinateDeriv_cons]
    have hfun : coordinateDeriv ws (fun z ↦ ⟪ξ, z - y₀⟫ ^ m) =
        fun z ↦ (m.descFactorial ws.length : ℝ) * ((ws.map fun b ↦ ξ b).prod) *
          ⟪ξ, z - y₀⟫ ^ (m - ws.length) := funext fun z ↦ ih z
    rw [hfun]
    by_cases hle : m ≤ ws.length
    · have hsub0 : m - ws.length = 0 := Nat.sub_eq_zero_of_le hle
      simp [hsub0, List.length_cons]
    · push Not at hle
      have hpow : m - ws.length = (m - (ws.length + 1)) + 1 := by omega
      have hlin : HasFDerivAt (fun z : CoordinateSpace n ↦ ⟪ξ, z - y₀⟫) (innerSL ℝ ξ) y :=
        (innerSL ℝ ξ).hasFDerivAt.comp y
          ((hasFDerivAt_id (𝕜 := ℝ) (E := CoordinateSpace n) y).sub_const y₀)
      have hderiv : HasFDerivAt
          (fun z : CoordinateSpace n ↦ ⟪ξ, z - y₀⟫ ^ (m - ws.length))
          (((m - ws.length : ℕ) : ℝ) •
            (⟪ξ, y - y₀⟫ ^ (m - (ws.length + 1))) • innerSL ℝ ξ) y := by
        rw [hpow]
        simpa [Nat.cast_add, Nat.cast_one, smul_smul, mul_comm] using
          hlin.pow (m - (ws.length + 1) + 1)
      have hsc := hderiv.const_mul
        ((m.descFactorial ws.length : ℝ) * (ws.map fun b ↦ ξ b).prod)
      rw [hsc.fderiv]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
        List.length_cons, List.map_cons, List.prod_cons,
        Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle.le]
      ring

/-- Evaluating `coordinateDeriv (multiIndexWord α)` on `z ↦ ⟪ξ, z - y₀⟫ ^ m` at `y₀` extracts
`m! ξ^α` when `|α| = m` and `0` when `|α| < m`. -/
theorem coordinateDeriv_inner_sub_pow_self {n : ℕ} (ξ y₀ : CoordinateSpace n) (m : ℕ)
    (α : Fin n → ℕ) (hα : ∑ a : Fin n, α a ≤ m) :
    coordinateDeriv (multiIndexWord α) (fun z ↦ ⟪ξ, z - y₀⟫ ^ m) y₀ =
      if ∑ a : Fin n, α a = m then (m ! : ℝ) * ∏ a : Fin n, (ξ a) ^ (α a) else 0 := by
  rw [coordinateDeriv_inner_sub_pow, length_multiIndexWord, list_prod_map_multiIndexWord]
  split_ifs with heq
  · rw [heq, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · have hpos : 0 < m - ∑ a : Fin n, α a := by omega
    simp [zero_pow hpos.ne']

/-- Coordinate differentiation does not enlarge topological support. -/
theorem tsupport_coordinateDeriv_subset {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (w : List (Fin n)) (u : CoordinateSpace n → A) :
    tsupport (coordinateDeriv w u) ⊆ tsupport u := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    refine (closure_minimal (fun z hz ↦ ?_) isClosed_closure).trans ih
    by_contra hnot
    apply hz
    have hEv : coordinateDeriv ws u =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : (0 : CoordinateSpace n → A) = Function.const (CoordinateSpace n) 0 := rfl
    rw [coordinateDeriv_cons, hEv.fderiv_eq, h0, fderiv_const]; rfl

/-- Coordinate differentiation preserves compact support. -/
theorem hasCompactSupport_coordinateDeriv {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (w : List (Fin n)) {u : CoordinateSpace n → A} (hcs : HasCompactSupport u) :
    HasCompactSupport (coordinateDeriv w u) :=
  hcs.of_isClosed_subset isClosed_closure (tsupport_coordinateDeriv_subset w u)

/-- Iterated integration by parts for `coordinateDeriv` against the real inner product on an
inner product space. -/
theorem integral_inner_coordinateDeriv_left {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : List (Fin n)) {u v : CoordinateSpace n → E}
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    ∫ z : CoordinateSpace n, inner ℝ (coordinateDeriv w u z) (v z) =
      (-1 : ℝ) ^ w.length *
        ∫ z : CoordinateSpace n, inner ℝ (u z) (coordinateDeriv w.reverse v z) := by
  induction w generalizing v with
  | nil => simp
  | cons a ws ih =>
    have hws_cd : ContDiff ℝ ∞ (coordinateDeriv ws u) := hu.coordinateDeriv ws
    have hws_cs : HasCompactSupport (coordinateDeriv ws u) :=
      hasCompactSupport_coordinateDeriv ws hcs
    have hpair_cd : ContDiff ℝ 1 (fun z ↦ inner ℝ (coordinateDeriv ws u z) (v z)) :=
      (hws_cd.inner ℝ hv).of_le (by simp)
    have hpair_cs : HasCompactSupport (fun z ↦ inner ℝ (coordinateDeriv ws u z) (v z)) :=
      hws_cs.of_isClosed_subset isClosed_closure <| closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact subset_tsupport _ fun h0 ↦ hz (by simp [h0])) isClosed_closure
    have hzero := integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hpair_cd hpair_cs (EuclideanSpace.single a 1)
    have hprod : ∀ z : CoordinateSpace n,
        fderiv ℝ (fun y ↦ inner ℝ (coordinateDeriv ws u y) (v y)) z (EuclideanSpace.single a 1) =
          inner ℝ (coordinateDeriv (a :: ws) u z) (v z) +
            inner ℝ (coordinateDeriv ws u z) (coordinateDeriv [a] v z) := fun z ↦ by
      have h1 := ((hws_cd.differentiable (by simp) z).hasFDerivAt).inner ℝ
        ((hv.differentiable (by simp) z).hasFDerivAt)
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply]
      simp only [coordinateDeriv_cons, coordinateDeriv_nil]
      rw [add_comm]
    have haws_cs : HasCompactSupport (coordinateDeriv (a :: ws) u) :=
      hasCompactSupport_coordinateDeriv (a :: ws) hcs
    have hint1 : Integrable (fun z ↦ inner ℝ (coordinateDeriv (a :: ws) u z) (v z)) :=
      ((hu.coordinateDeriv (a :: ws)).continuous.inner
        hv.continuous).integrable_of_hasCompactSupport
        (haws_cs.of_isClosed_subset isClosed_closure <| closure_minimal (fun z hz ↦ by
          rw [Function.mem_support] at hz
          exact subset_tsupport _ fun h0 ↦ hz (by simp [h0])) isClosed_closure)
    have hint2 : Integrable (fun z ↦ inner ℝ (coordinateDeriv ws u z) (coordinateDeriv [a] v z)) :=
      (hws_cd.continuous.inner (hv.coordinateDeriv [a]).continuous).integrable_of_hasCompactSupport
        (hws_cs.of_isClosed_subset isClosed_closure <| closure_minimal (fun z hz ↦ by
          rw [Function.mem_support] at hz
          exact subset_tsupport _ fun h0 ↦ hz (by simp [h0])) isClosed_closure)
    simp_rw [hprod] at hzero
    rw [integral_add hint1 hint2] at hzero
    have hstep : ∫ z, inner ℝ (coordinateDeriv (a :: ws) u z) (v z) =
        -∫ z, inner ℝ (coordinateDeriv ws u z) (coordinateDeriv [a] v z) :=
      eq_neg_of_add_eq_zero_left hzero
    rw [hstep, ih (hv.coordinateDeriv [a]), List.reverse_cons, coordinateDeriv_append,
      List.length_cons, pow_succ]
    ring

end MultiIndexTools

end PaperLib.Analysis.Calculus
