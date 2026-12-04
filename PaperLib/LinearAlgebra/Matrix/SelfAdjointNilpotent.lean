/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Canonical Jordan-Reversal Forms for Nilpotent Self-Adjoint Operators

This module develops the orthogonal Fitting splitting for symmetric bilinear forms and proves
the canonical Jordan-reversal normal form for nilpotent endomorphisms that are self-adjoint with
respect to a nondegenerate symmetric bilinear form, together with real, algebraically closed,
and matrix congruence specializations:

1. **Self-adjoint Fitting splitting** (`LinearMap.BilinForm`): for a `B`-self-adjoint operator
   `f`, `B` pairs `ker f` and `range f` to zero, polynomial evaluation preserves self-adjointness,
   and Fitting decompositions yield `range (g ^ m) = B.orthogonal (ker (g ^ m))` with
   nondegenerate restrictions to both summands.
2. **Jordan-reversal basis theorem**: over any field of characteristic not `2`, a nilpotent
   `B`-self-adjoint endomorphism admits a Jordan-chain basis on which `f` acts as a backward
   shift and `B` takes blockwise anti-diagonal form `c i • PaperLib.Matrix.reversal (r i) K`
   (`c i ≠ 0`), normalizing to `±1` over `ℝ` and to any nonzero `α` over `[IsAlgClosed K]`.
3. **Matrix congruence normal forms**: for symmetric `B, A` with `B` invertible and `B⁻¹ * A`
   nilpotent, congruence `(Uᵀ * B * U, Uᵀ * A * U)` yields `sigmaBlockDiag` of reversal and
   `reversal * TauCeti.superdiagonalShift` blocks, with concrete `Fin 2` witnesses over `ℝ`, `ℂ`.

## Main declarations

* `LinearMap.BilinForm.apply_eq_zero_of_isSelfAdjoint_ker_range`,
  `LinearMap.BilinForm.isSelfAdjoint_aeval`,
  `LinearMap.BilinForm.IsSymm.isCompl_orthogonal_ker_pow_of_isCompl`,
  `LinearMap.BilinForm.IsSymm.isCompl_orthogonal_ker_pow_of_isSelfAdjoint`,
  `LinearMap.BilinForm.IsSymm.isCompl_orthogonal_ker_pow_aeval_of_isCompl`,
  `LinearMap.BilinForm.IsSymm.isCompl_orthogonal_ker_pow_aeval`.
* `LinearMap.BilinForm.exists_nilpotent_selfAdjoint_reversal_basis`,
  `LinearMap.BilinForm.exists_nilpotent_real_selfAdjoint_reversal_basis`,
  `LinearMap.BilinForm.exists_nilpotent_selfAdjoint_reversal_basis_of_isAlgClosed`.
* `Matrix.exists_nilpotent_selfAdjoint_congr_reversal`,
  `Matrix.exists_nilpotent_real_selfAdjoint_congr_reversal`,
  `Matrix.exists_nilpotent_complex_selfAdjoint_congr_reversal`.
* `Matrix.exists_nilpotent_real_selfAdjoint_fin_two_witness`,
  `Matrix.exists_nilpotent_complex_selfAdjoint_fin_two_witness`.
-/

public section

open LinearMap (BilinForm)
open scoped Polynomial

namespace LinearMap.BilinForm

/-! ### 1. Self-adjoint Fitting splitting -/

section FittingSplitting

/-- If `f` is `B`-self-adjoint, then `B` pairs `ker f` and `range f` to zero. -/
theorem apply_eq_zero_of_isSelfAdjoint_ker_range {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : BilinForm R M} {f : Module.End R M}
    (hf : B.IsSelfAdjoint f) {x y : M} (hx : x ∈ LinearMap.ker f) (hy : y ∈ LinearMap.range f) :
    B x y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  rw [← hf x z, LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply]

/-- Polynomial evaluation preserves self-adjointness with respect to a bilinear form. -/
theorem isSelfAdjoint_aeval {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : BilinForm R M} {f : Module.End R M} (hf : B.IsSelfAdjoint f) (p : R[X]) :
    B.IsSelfAdjoint (Polynomial.aeval f p) :=
  LinearMap.IsAdjointPair.aeval hf p

namespace IsSymm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Given a symmetric nondegenerate bilinear form `B`, a `B`-self-adjoint endomorphism `g`, and
an exponent `m` at which `ker (g ^ m)` and `range (g ^ m)` are complementary, `range (g ^ m)`
equals `B.orthogonal (ker (g ^ m))` and `B` restricts nondegenerately to both subspaces. -/
theorem isCompl_orthogonal_ker_pow_of_isCompl {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {g : Module.End K V} (hg : B.IsSelfAdjoint g) {m : ℕ}
    (hcomp : IsCompl (LinearMap.ker (g ^ m)) (LinearMap.range (g ^ m))) :
    LinearMap.range (g ^ m) = B.orthogonal (LinearMap.ker (g ^ m)) ∧
      (B.restrict (LinearMap.ker (g ^ m))).Nondegenerate ∧
      (B.restrict (LinearMap.range (g ^ m))).Nondegenerate := by
  have hgm : B.IsSelfAdjoint ⇑(g ^ m) := LinearMap.IsAdjointPair.pow hg m
  have hle : LinearMap.range (g ^ m) ≤ B.orthogonal (LinearMap.ker (g ^ m)) :=
    fun _ hy _ hx ↦ apply_eq_zero_of_isSelfAdjoint_ker_range hgm hx hy
  have hdim : Module.finrank K (B.orthogonal (LinearMap.ker (g ^ m))) ≤
      Module.finrank K (LinearMap.range (g ^ m)) := by
    rw [B.finrank_orthogonal hnd]
    have := LinearMap.finrank_range_add_finrank_ker (g ^ m); omega
  have hrange : LinearMap.range (g ^ m) = B.orthogonal (LinearMap.ker (g ^ m)) :=
    Submodule.eq_of_le_of_finrank_le hle hdim
  have hdisj_ker : Disjoint (LinearMap.ker (g ^ m)) (B.orthogonal (LinearMap.ker (g ^ m))) := by
    rw [← hrange]; exact hcomp.disjoint
  have hdisj_range :
      Disjoint (LinearMap.range (g ^ m)) (B.orthogonal (LinearMap.range (g ^ m))) := by
    rw [hrange, B.orthogonal_orthogonal hnd hB.isRefl]; exact hdisj_ker.symm
  exact ⟨hrange, B.nondegenerate_restrict_of_disjoint_orthogonal hB.isRefl hdisj_ker,
    B.nondegenerate_restrict_of_disjoint_orthogonal hB.isRefl hdisj_range⟩

/-- Fitting splitting for a `B`-self-adjoint endomorphism `f` with respect to a symmetric
nondegenerate bilinear form `B`: at sufficiently large `N`, `ker (f ^ N)` and `range (f ^ N)`
are complementary `B`-orthogonal complements on each of which `B` is nondegenerate. -/
theorem isCompl_orthogonal_ker_pow_of_isSelfAdjoint {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {f : Module.End K V} (hf : B.IsSelfAdjoint f) :
    ∃ N : ℕ, IsCompl (LinearMap.ker (f ^ N)) (LinearMap.range (f ^ N)) ∧
      LinearMap.range (f ^ N) = B.orthogonal (LinearMap.ker (f ^ N)) ∧
      (B.restrict (LinearMap.ker (f ^ N))).Nondegenerate ∧
      (B.restrict (LinearMap.range (f ^ N))).Nondegenerate := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow f)
  obtain ⟨hrange, hk, hr⟩ := hB.isCompl_orthogonal_ker_pow_of_isCompl hnd hf (hN N le_rfl)
  exact ⟨N, hN N le_rfl, hrange, hk, hr⟩

/-- Explicit-exponent polynomial variant of the self-adjoint Fitting splitting: if `p(f)^m` has
complementary kernel and range, then `range (p(f)^m) = B.orthogonal (ker (p(f)^m))` and `B`
restricts nondegenerately to both subspaces. -/
theorem isCompl_orthogonal_ker_pow_aeval_of_isCompl {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {f : Module.End K V} (hf : B.IsSelfAdjoint f) (p : K[X]) {m : ℕ}
    (hcomp : IsCompl (LinearMap.ker (Polynomial.aeval f p ^ m))
      (LinearMap.range (Polynomial.aeval f p ^ m))) :
    LinearMap.range (Polynomial.aeval f p ^ m) =
        B.orthogonal (LinearMap.ker (Polynomial.aeval f p ^ m)) ∧
      (B.restrict (LinearMap.ker (Polynomial.aeval f p ^ m))).Nondegenerate ∧
      (B.restrict (LinearMap.range (Polynomial.aeval f p ^ m))).Nondegenerate :=
  hB.isCompl_orthogonal_ker_pow_of_isCompl hnd (isSelfAdjoint_aeval hf p) hcomp

/-- Existential polynomial variant of the self-adjoint Fitting splitting for
`Polynomial.aeval f p` with respect to a symmetric nondegenerate bilinear form `B`. -/
theorem isCompl_orthogonal_ker_pow_aeval {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {f : Module.End K V} (hf : B.IsSelfAdjoint f) (p : K[X]) :
    ∃ N : ℕ, IsCompl (LinearMap.ker (Polynomial.aeval f p ^ N))
        (LinearMap.range (Polynomial.aeval f p ^ N)) ∧
      LinearMap.range (Polynomial.aeval f p ^ N) =
        B.orthogonal (LinearMap.ker (Polynomial.aeval f p ^ N)) ∧
      (B.restrict (LinearMap.ker (Polynomial.aeval f p ^ N))).Nondegenerate ∧
      (B.restrict (LinearMap.range (Polynomial.aeval f p ^ N))).Nondegenerate :=
  hB.isCompl_orthogonal_ker_pow_of_isSelfAdjoint hnd (isSelfAdjoint_aeval hf p)

end IsSymm

end FittingSplitting

/-! ### 2. Canonical Jordan-reversal basis for nilpotent self-adjoint operators -/

section ReversalBasis

private theorem bilinform_pow_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} {f : Module.End K V} (hf : B.IsSelfAdjoint f) (a b : ℕ) (u : V) :
    B ((f ^ a) u) ((f ^ b) u) = B u ((f ^ (a + b)) u) := by
  have hadj := LinearMap.IsAdjointPair.pow hf a u ((f ^ b) u)
  rwa [← mul_apply_eq_comp, ← pow_add] at hadj

private theorem pow_eq_zero_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} {k m : ℕ} (hk : f ^ k = 0) (hm : k ≤ m) : f ^ m = 0 := by
  rw [show m = k + (m - k) by omega, pow_add, hk, zero_mul]

private theorem exists_self_pair_ne_zero_of_pow_ne_zero {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {f : Module.End K V} (hf : B.IsSelfAdjoint f) {m : ℕ} (hm : f ^ m ≠ 0) :
    ∃ u₀ : V, B u₀ ((f ^ m) u₀) ≠ 0 := by
  let B' : BilinForm K V := B.compRight (f ^ m)
  have hB' : B'.IsSymm := ⟨fun x y ↦ by
    change B x ((f ^ m) y) = B y ((f ^ m) x)
    rw [← LinearMap.IsAdjointPair.pow hf m x y, hB.eq ((f ^ m) x) y]⟩
  by_contra hzero; push Not at hzero
  have hB'_diag : ∀ v : V, B' v v = 0 := hzero
  have hB'_zero : ∀ x y : V, B' x y = 0 := fun x y ↦ by
    rw [hB'.polarization x y, hB'_diag (x + y), hB'_diag x, hB'_diag y]; simp
  obtain ⟨y, hy⟩ : ∃ y : V, (f ^ m) y ≠ 0 := by
    by_contra hy; push Not at hy; exact hm (LinearMap.ext hy)
  exact hy (hnd.2 ((f ^ m) y) fun x ↦ hB'_zero x y)

private theorem exists_normalized_chain_generator {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] {B : BilinForm K V} {f : Module.End K V}
    (hf : B.IsSelfAdjoint f) {k : ℕ} (hk : 0 < k) (hk0 : f ^ k = 0) {u₀ : V}
    (hu₀ : B u₀ ((f ^ (k - 1)) u₀) ≠ 0) :
    ∃ u : V, B u ((f ^ (k - 1)) u) ≠ 0 ∧ ∀ r < k - 1, B u ((f ^ r) u) = 0 := by
  set c : K := B u₀ ((f ^ (k - 1)) u₀)
  have hstep : ∀ t : ℕ, t ≤ k - 1 → ∃ u : V, B u ((f ^ (k - 1)) u) = c ∧
      ∀ r : ℕ, k - 1 - t ≤ r → r < k - 1 → B u ((f ^ r) u) = 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨u₀, rfl, fun r hr1 hr2 ↦ by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨u, huc, hzr⟩ := ih (by omega)
      let r₀ : ℕ := k - 1 - (t + 1)
      let α : K := -B u ((f ^ r₀) u) / ((2 : K) * c)
      let u' : V := u + α • (f ^ (t + 1)) u
      have hquad : ∀ s : ℕ, B u' ((f ^ s) u') = B u ((f ^ s) u) +
          2 * α * B u ((f ^ (s + (t + 1))) u) + α ^ 2 * B u ((f ^ (s + 2 * (t + 1))) u) := by
        intro s
        simp only [u', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have hcross : B ((f ^ (t + 1)) u) ((f ^ s) u) = B u ((f ^ (s + (t + 1))) u) := by
          rw [bilinform_pow_left hf (t + 1) s u, Nat.add_comm (t + 1) s]
        have hself : B ((f ^ (t + 1)) u) ((f ^ s) ((f ^ (t + 1)) u)) =
            B u ((f ^ (s + 2 * (t + 1))) u) := by
          rw [← mul_apply_eq_comp, ← pow_add, bilinform_pow_left hf,
            show (t + 1) + (s + (t + 1)) = s + 2 * (t + 1) by omega]
        have hsym : B u ((f ^ s) ((f ^ (t + 1)) u)) = B u ((f ^ (s + (t + 1))) u) := by
          rw [← mul_apply_eq_comp, ← pow_add]
        rw [hcross, hself, hsym]; ring
      refine ⟨u', ?_, fun r hr1 hr2 ↦ ?_⟩
      · have hp1 : f ^ (k - 1 + (t + 1)) = 0 := pow_eq_zero_of_le hk0 (by omega)
        have hp2 : f ^ (k - 1 + 2 * (t + 1)) = 0 := pow_eq_zero_of_le hk0 (by omega)
        rw [hquad (k - 1), hp1, hp2, huc]; simp
      · by_cases hreq : r = r₀
        · subst hreq
          have hp2 : f ^ (r₀ + 2 * (t + 1)) = 0 := pow_eq_zero_of_le hk0 (by omega)
          rw [hquad r₀, show r₀ + (t + 1) = k - 1 by omega, huc, hp2]
          simp only [LinearMap.zero_apply, map_zero, mul_zero, add_zero]
          have h2 : (2 : K) ≠ 0 := NeZero.ne 2
          dsimp only [α]; field_simp [h2, hu₀]; ring
        · have hp1 : f ^ (r + (t + 1)) = 0 := pow_eq_zero_of_le hk0 (by omega)
          have hp2 : f ^ (r + 2 * (t + 1)) = 0 := pow_eq_zero_of_le hk0 (by omega)
          rw [hquad r, hp1, hp2, hzr r (by omega) hr2]; simp
  obtain ⟨u, huc, hzr⟩ := hstep (k - 1) le_rfl
  exact ⟨u, huc.symm ▸ hu₀, fun r hr ↦ hzr r (by omega) hr⟩

private theorem chain_sum_coeff_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} {k : ℕ} {v : Fin k → V} {c : K} (hc : c ≠ 0)
    (hpair : ∀ j₁ j₂ : Fin k,
      B (v j₁) (v j₂) = if (j₁ : ℕ) + (j₂ : ℕ) + 1 = k then c else 0)
    (a : Fin k → K) (ha : ∀ j : Fin k, B (∑ i : Fin k, a i • v i) (v j) = 0) :
    ∀ i : Fin k, a i = 0 := by
  intro i
  let i' : Fin k := ⟨k - 1 - i.1, by omega⟩
  have h0 := ha i'
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hpair] at h0
  rw [Finset.sum_eq_single i] at h0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [i']; omega) h)] at h0
    exact (mul_eq_zero.mp h0).resolve_right hc
  · intro j _ hj
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by dsimp [i'] at h; omega)) hj), mul_zero]
  · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))

private theorem chain_pairing_and_span_nondegenerate {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : BilinForm K V} (hB : B.IsSymm) {f : Module.End K V}
    (hf : B.IsSelfAdjoint f) {k : ℕ} (hk : 0 < k) (hk0 : f ^ k = 0) {u : V}
    (hc : B u ((f ^ (k - 1)) u) ≠ 0) (hzero : ∀ r < k - 1, B u ((f ^ r) u) = 0) :
    let v : Fin k → V := fun j ↦ (f ^ (k - 1 - j.1)) u
    LinearIndependent K v ∧
      (∀ j₁ j₂ : Fin k, B (v j₁) (v j₂) =
        if (j₁ : ℕ) + (j₂ : ℕ) + 1 = k then B u ((f ^ (k - 1)) u) else 0) ∧
      (∀ j : Fin k, f (v j) =
        if hj : 0 < (j : ℕ) then v ⟨(j : ℕ) - 1, by omega⟩ else 0) ∧
      (B.restrict (Submodule.span K (Set.range v))).Nondegenerate := by
  intro v
  have hpair : ∀ j₁ j₂ : Fin k, B (v j₁) (v j₂) =
      if (j₁ : ℕ) + (j₂ : ℕ) + 1 = k then B u ((f ^ (k - 1)) u) else 0 := by
    intro j₁ j₂; dsimp only [v]; rw [bilinform_pow_left hf]
    set e := (k - 1 - j₁.1) + (k - 1 - j₂.1)
    by_cases hsum : (j₁ : ℕ) + (j₂ : ℕ) + 1 = k
    · simp [hsum, show e = k - 1 by omega]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
      rcases lt_or_gt_of_ne hsum with hlt | hgt
      · rw [pow_eq_zero_of_le hk0 (by omega), LinearMap.zero_apply, map_zero]
      · exact hzero e (by omega)
  have hstep : ∀ j : Fin k, f (v j) =
      if hj : 0 < (j : ℕ) then v ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
    intro j; dsimp only [v]
    split_ifs with hj
    · rw [← mul_apply_eq_comp, ← pow_succ', show k - 1 - j.1 + 1 = k - 1 - (j.1 - 1) by omega]
    · rw [show (j : ℕ) = 0 by omega, Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ',
        show k - 1 + 1 = k by omega, hk0, LinearMap.zero_apply]
  have hli : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun a ha ↦
    chain_sum_coeff_eq_zero hc hpair a fun j ↦ by rw [ha, map_zero, LinearMap.zero_apply]
  have hndU : (B.restrict (Submodule.span K (Set.range v))).Nondegenerate := by
    let U := Submodule.span K (Set.range v)
    have hsep : ∀ x : U, (∀ y : U, (B.restrict U) x y = 0) → x = 0 := by
      intro x hx
      let bU : Module.Basis (Fin k) K U := Module.Basis.span hli
      have hbU (i : Fin k) : (bU i : V) = v i := by dsimp only [bU]; rw [Module.Basis.span_apply]
      have hcoeff : ∀ i : Fin k, bU.repr x i = 0 := chain_sum_coeff_eq_zero hc hpair
        (bU.repr x) fun j ↦ by
          have hj : B x.1 (bU j : V) = 0 := hx (bU j)
          rw [← bU.sum_repr x] at hj
          simpa only [Submodule.coe_sum, Submodule.coe_smul, hbU] using hj
      rw [← bU.sum_repr x]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, zero_smul]
    exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
      have hxy := hy x; change B x.1 y.1 = 0 at hxy; change B y.1 x.1 = 0; rwa [hB.eq]⟩
  exact ⟨hli, hpair, hstep, hndU⟩

private theorem exists_nilpotent_selfAdjoint_reversal_basis_aux {K : Type*} [Field K]
    [NeZero (2 : K)] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n → ∀ {B : BilinForm K V}, B.IsSymm → B.Nondegenerate →
        ∀ {f : Module.End K V}, B.IsSelfAdjoint f → IsNilpotent f →
        ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (_ : ∑ i, r i = Module.finrank K V)
          (c : Fin p → K) (_ : ∀ i, c i ≠ 0) (b : Module.Basis (Σ i : Fin p, Fin (r i)) K V),
          (∀ i (j : Fin (r i)), f (b ⟨i, j⟩) =
            if hj : 0 < (j : ℕ) then b ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0) ∧
          (∀ i₁ j₁ i₂ j₂, B (b ⟨i₁, j₁⟩) (b ⟨i₂, j₂⟩) =
            if i₁ = i₂ then (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then c i₁ else 0) else 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ _ hn B hB hnd f hf hnil
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hn
      have : IsEmpty (Σ i : Fin 0, Fin (Fin.elim0 i)) := ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
      refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hn], Fin.elim0,
        fun i ↦ Fin.elim0 i, Module.Basis.empty V, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have : Nontrivial V := Module.finrank_pos_iff.mp (hn.symm ▸ hn_pos)
      let k : ℕ := Nat.find hnil
      have hk0 : f ^ k = 0 := Nat.find_spec hnil
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk_z ↦
        one_ne_zero (by rwa [hk_z, pow_zero] at hk0)
      have hkm1 : f ^ (k - 1) ≠ 0 := Nat.find_min hnil (by omega)
      obtain ⟨u₀, hu₀⟩ := exists_self_pair_ne_zero_of_pow_ne_zero hB hnd hf hkm1
      obtain ⟨u, hc, hzero⟩ := exists_normalized_chain_generator hf hk_pos hk0 hu₀
      obtain ⟨hv_li, hpair, hstep, hndU⟩ :=
        chain_pairing_and_span_nondegenerate hB hf hk_pos hk0 hc hzero
      let v : Fin k → V := fun j ↦ (f ^ (k - 1 - j.1)) u
      let U : Submodule K V := Submodule.span K (Set.range v)
      let W : Submodule K V := B.orthogonal U
      let bU : Module.Basis (Fin k) K U := Module.Basis.span hv_li
      have hU_inv : ∀ x ∈ U, f x ∈ U := fun x hx ↦ by
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨j, rfl⟩
          rw [hstep j]; split_ifs
          · exact Submodule.subset_span (Set.mem_range_self _)
          · exact U.zero_mem
        | zero => simp [U.zero_mem]
        | add _ _ _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
        | smul a _ _ hx' => rw [map_smul]; exact U.smul_mem a hx'
      have hW_inv : ∀ w ∈ W, f w ∈ W := fun w hw y hy ↦ by
        rw [← hf y w]; exact hw (f y) (hU_inv y hy)
      have hcompl : IsCompl U W := B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hndU
      have hndW : (B.restrict W).Nondegenerate :=
        B.nondegenerate_restrict_of_disjoint_orthogonal hB.isRefl
          (by rw [B.orthogonal_orthogonal hnd hB.isRefl]; exact hcompl.symm.disjoint)
      let fW : Module.End K W := f.restrict hW_inv
      have hnilW : IsNilpotent fW := ⟨k, LinearMap.ext fun x ↦ Subtype.ext <| by
        change ((f.restrict hW_inv ^ k) x : V) = 0
        rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, hk0, LinearMap.zero_apply]⟩
      have hfinU : Module.finrank K U = k := by
        rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
      have hfin_add := Submodule.finrank_add_eq_of_isCompl hcompl
      obtain ⟨p', r', hr', hsum', c', hc', bW, hfW_eq, hBW_eq⟩ :=
        ih (Module.finrank K W) (by omega) rfl (hB.restrict W) hndW (fun x y ↦ hf x.1 y.1) hnilW
      let r : Fin (p' + 1) → ℕ := Fin.cases k r'
      let c : Fin (p' + 1) → K := Fin.cases (B u ((f ^ (k - 1)) u)) c'
      have hr0 : r 0 = k := Fin.cases_zero
      have hrs (i : Fin p') : r i.succ = r' i := Fin.cases_succ i
      have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁), (Fin.cast h a : ℕ) = a :=
        fun _ _ ↦ rfl
      have hsum : ∑ i : Fin (p' + 1), r i = Module.finrank K V := by
        rw [Fin.sum_univ_succ]; change k + ∑ i : Fin p', r' i = Module.finrank K V; omega
      let e : Fin k ⊕ (Σ i : Fin p', Fin (r' i)) ≃ (Σ i : Fin (p' + 1), Fin (r i)) :=
        { toFun := fun x ↦ match x with
            | Sum.inl j => ⟨0, Fin.cast hr0.symm j⟩
            | Sum.inr ⟨i, j⟩ => ⟨i.succ, Fin.cast (hrs i).symm j⟩
          invFun := fun ⟨i, j⟩ ↦ Fin.cases
            (motive := fun i ↦ Fin (r i) → Fin k ⊕ (Σ i : Fin p', Fin (r' i)))
            (fun j ↦ Sum.inl (Fin.cast hr0 j))
            (fun i j ↦ Sum.inr ⟨i, Fin.cast (hrs i) j⟩) i j
          left_inv := fun x ↦ by rcases x with j | ⟨i, j⟩ <;> simp
          right_inv := fun ⟨i, j⟩ ↦ by
            revert j; induction i using Fin.cases with
            | zero => intro j; simp | succ i => intro j; simp }
      let b : Module.Basis (Σ i : Fin (p' + 1), Fin (r i)) K V :=
        ((bU.prod bW).map (Submodule.prodEquivOfIsCompl U W hcompl)).reindex e
      have hbU (i : Fin k) : (bU i : V) = v i := by dsimp only [bU]; rw [Module.Basis.span_apply]
      have hb0 : ∀ j : Fin (r 0), b ⟨0, j⟩ = v (Fin.cast hr0 j) := fun j ↦ by
        simp [b, e, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply, hbU]
      have hbs : ∀ (i : Fin p') (j : Fin (r i.succ)),
          b ⟨i.succ, j⟩ = (bW ⟨i, Fin.cast (hrs i) j⟩ : V) := fun i j ↦ by
        simp [b, e, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
      refine ⟨p' + 1, r, Fin.cases hk_pos hr', hsum, c, Fin.cases hc hc', b, ?_, ?_⟩
      · intro i j; revert j
        induction i using Fin.cases with
        | zero =>
          intro j; rw [hb0 j, hstep]; simp only [hcast]
          split_ifs <;> [ (rw [hb0]; rfl); rfl ]
        | succ i' =>
          intro j; rw [hbs i' j]
          change (fW (bW ⟨i', Fin.cast (hrs i') j⟩) : V) = _
          rw [hfW_eq]; simp only [hcast]
          split_ifs <;> [ (rw [hbs i']; exact congrArg (fun t ↦ (bW ⟨i', t⟩ : V)) (Fin.ext rfl));
            exact Submodule.coe_zero ]
      · intro i₁ j₁ i₂ j₂; revert j₁ j₂
        induction i₁ using Fin.cases with
        | zero =>
          intro j₁; induction i₂ using Fin.cases with
          | zero => intro j₂; rw [hb0 j₁, hb0 j₂, hpair]; simp [c, hr0]
          | succ i₂' =>
            intro j₂; rw [hb0 j₁, hbs i₂' j₂]; simp only [(Fin.succ_ne_zero i₂').symm, ↓reduceIte]
            exact (bW _).2 _ (Submodule.subset_span (Set.mem_range_self _))
        | succ i₁' =>
          intro j₁; induction i₂ using Fin.cases with
          | zero =>
            intro j₂; rw [hbs i₁' j₁, hb0 j₂]; simp only [Fin.succ_ne_zero i₁', ↓reduceIte]
            rw [hB.eq]; exact (bW _).2 _ (Submodule.subset_span (Set.mem_range_self _))
          | succ i₂' =>
            intro j₂; rw [hbs i₁' j₁, hbs i₂' j₂]
            change (B.restrict W) (bW ⟨i₁', Fin.cast (hrs i₁') j₁⟩)
              (bW ⟨i₂', Fin.cast (hrs i₂') j₂⟩) = _
            rw [hBW_eq]
            by_cases hi : i₁' = i₂'
            · subst hi; simp [c, hrs]
            · have hi' : i₁'.succ ≠ i₂'.succ := fun h ↦ hi (Fin.succ_inj.mp h); simp [hi, hi']

/-- Every nilpotent `B`-self-adjoint endomorphism `f` on a finite-dimensional vector space over a
field of characteristic not `2` admits a Jordan-reversal basis partitioned into chains of lengths
`r i > 0` on which `f` acts as a backward shift and `B` has nonzero anti-diagonal blocks
`c i • PaperLib.Matrix.reversal (r i) K`. -/
theorem exists_nilpotent_selfAdjoint_reversal_basis {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {f : Module.End K V} (hf : B.IsSelfAdjoint f) (hnil : IsNilpotent f) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (_ : ∑ i, r i = Module.finrank K V)
      (c : Fin p → K) (_ : ∀ i, c i ≠ 0) (b : Module.Basis (Σ i : Fin p, Fin (r i)) K V),
      (∀ i (j : Fin (r i)), f (b ⟨i, j⟩) =
        if hj : 0 < (j : ℕ) then b ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0) ∧
      (∀ i₁ j₁ i₂ j₂, B (b ⟨i₁, j₁⟩) (b ⟨i₂, j₂⟩) =
        if i₁ = i₂ then (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then c i₁ else 0) else 0) :=
  exists_nilpotent_selfAdjoint_reversal_basis_aux (Module.finrank K V) rfl hB hnd hf hnil

private theorem scale_reversal_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : BilinForm K V} {f : Module.End K V} {p : ℕ} {r : Fin p → ℕ} {c : Fin p → K}
    (b : Module.Basis (Σ i : Fin p, Fin (r i)) K V)
    (hf : ∀ i (j : Fin (r i)), f (b ⟨i, j⟩) =
      if hj : 0 < (j : ℕ) then b ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0)
    (hB : ∀ i₁ j₁ i₂ j₂, B (b ⟨i₁, j₁⟩) (b ⟨i₂, j₂⟩) =
      if i₁ = i₂ then (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then c i₁ else 0) else 0)
    (s : Fin p → K) (hs : ∀ i, s i ≠ 0) :
    ∃ b' : Module.Basis (Σ i : Fin p, Fin (r i)) K V,
      (∀ i (j : Fin (r i)), f (b' ⟨i, j⟩) =
        if hj : 0 < (j : ℕ) then b' ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0) ∧
      (∀ i₁ j₁ i₂ j₂, B (b' ⟨i₁, j₁⟩) (b' ⟨i₂, j₂⟩) =
        if i₁ = i₂ then
          (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then s i₁ ^ 2 * c i₁ else 0)
        else 0) := by
  let w : (Σ i : Fin p, Fin (r i)) → Kˣ := fun ⟨i, _⟩ ↦ Units.mk0 (s i) (hs i)
  refine ⟨b.unitsSMul w, ?_, ?_⟩
  · intro i j; simp only [Module.Basis.unitsSMul_apply, Units.smul_def, w, Units.val_mk0,
      map_smul, hf i j]; split_ifs <;> simp
  · intro i₁ j₁ i₂ j₂; simp only [Module.Basis.unitsSMul_apply, Units.smul_def, w,
      Units.val_mk0, map_smul, LinearMap.smul_apply, smul_eq_mul, hB]
    split_ifs with hi hsum <;> [ (subst hi; ring); simp; simp ]

/-- Real Jordan-reversal basis theorem: over `ℝ`, a nilpotent `B`-self-adjoint endomorphism admits
a Jordan-reversal basis whose block scalars `ε i` belong to `{1, -1}`. -/
theorem exists_nilpotent_real_selfAdjoint_reversal_basis {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {f : Module.End ℝ V} (hf : B.IsSelfAdjoint f) (hnil : IsNilpotent f) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (_ : ∑ i, r i = Module.finrank ℝ V)
      (ε : Fin p → ℝ) (_ : ∀ i, ε i = 1 ∨ ε i = -1)
      (b : Module.Basis (Σ i : Fin p, Fin (r i)) ℝ V),
      (∀ i (j : Fin (r i)), f (b ⟨i, j⟩) =
        if hj : 0 < (j : ℕ) then b ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0) ∧
      (∀ i₁ j₁ i₂ j₂, B (b ⟨i₁, j₁⟩) (b ⟨i₂, j₂⟩) =
        if i₁ = i₂ then (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then ε i₁ else 0) else 0) := by
  obtain ⟨p, r, hr, hsum, c, hc, b, hf_b, hB_b⟩ :=
    exists_nilpotent_selfAdjoint_reversal_basis hB hnd hf hnil
  let s : Fin p → ℝ := fun i ↦ (Real.sqrt |c i|)⁻¹
  have hs : ∀ i, s i ≠ 0 := fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (hc i))).ne'
  let ε : Fin p → ℝ := fun i ↦ s i ^ 2 * c i
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by
    have hε_eq : ε i = c i / |c i| := by
      dsimp only [ε, s]; rw [inv_pow, Real.sq_sqrt (abs_nonneg (c i)), div_eq_inv_mul]
    rw [hε_eq]; rcases lt_or_gt_of_ne (hc i) with hneg | hpos
    · right; rw [abs_of_neg hneg, div_neg, div_self (hc i)]
    · left; rw [abs_of_pos hpos, div_self (hc i)]
  obtain ⟨b', hf_b', hB_b'⟩ := scale_reversal_basis b hf_b hB_b s hs
  exact ⟨p, r, hr, hsum, ε, hε, b', hf_b', hB_b'⟩

/-- Jordan-reversal basis theorem over an algebraically closed field of characteristic not `2`:
for any nonzero `α : K`, all block scalars can be normalized to `α`. -/
theorem exists_nilpotent_selfAdjoint_reversal_basis_of_isAlgClosed {K V : Type*} [Field K]
    [NeZero (2 : K)] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsSymm) (hnd : B.Nondegenerate) {f : Module.End K V}
    (hf : B.IsSelfAdjoint f) (hnil : IsNilpotent f) {α : K} (hα : α ≠ 0) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (_ : ∑ i, r i = Module.finrank K V)
      (b : Module.Basis (Σ i : Fin p, Fin (r i)) K V),
      (∀ i (j : Fin (r i)), f (b ⟨i, j⟩) =
        if hj : 0 < (j : ℕ) then b ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0) ∧
      (∀ i₁ j₁ i₂ j₂, B (b ⟨i₁, j₁⟩) (b ⟨i₂, j₂⟩) =
        if i₁ = i₂ then (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then α else 0) else 0) := by
  obtain ⟨p, r, hr, hsum, c, hc, b, hf_b, hB_b⟩ :=
    exists_nilpotent_selfAdjoint_reversal_basis hB hnd hf hnil
  have hsq : ∀ i : Fin p, ∃ t : K, t ≠ 0 ∧ t ^ 2 * c i = α := fun i ↦ by
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (α / c i)
    refine ⟨w, fun hz ↦ div_ne_zero hα (hc i) (by rwa [hz, mul_zero] at hw), ?_⟩
    rw [sq, ← hw]; field_simp [hc i]
  let s : Fin p → K := fun i ↦ (hsq i).choose
  obtain ⟨b', hf_b', hB_b'⟩ := scale_reversal_basis b hf_b hB_b s (fun i ↦ (hsq i).choose_spec.1)
  refine ⟨p, r, hr, hsum, b', hf_b', fun i₁ j₁ i₂ j₂ ↦ ?_⟩
  rw [hB_b']; split_ifs with hi <;> [ (subst hi; exact (hsq i₁).choose_spec.2); rfl; rfl ]

end ReversalBasis

end LinearMap.BilinForm

/-! ### 3. Matrix congruence normal forms -/

namespace Matrix

open PaperLib.Matrix (reversal reversal_apply reversal_mul_apply reversal_succ_apply)

section CongruenceForms

private theorem congr_reversal_of_basis {K : Type*} [Field K] {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) K} (hBu : IsUnit B)
    {p : ℕ} {r : Fin p → ℕ} (hr : ∀ i, 0 < r i)
    (hsum : ∑ i, r i = Module.finrank K (Fin n → K)) (c : Fin p → K)
    (b : Module.Basis (Σ i : Fin p, Fin (r i)) K (Fin n → K))
    (hf : ∀ i (j : Fin (r i)), (B⁻¹ * A).toLin' (b ⟨i, j⟩) =
      if hj : 0 < (j : ℕ) then b ⟨i, ⟨(j : ℕ) - 1, by omega⟩⟩ else 0)
    (hB_b : ∀ i₁ j₁ i₂ j₂, B.toBilin' (b ⟨i₁, j₁⟩) (b ⟨i₂, j₂⟩) =
      if i₁ = i₂ then (if (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ then c i₁ else 0) else 0) :
    ∃ (U : Matrix (Fin n) (Fin n) K) (hsum' : ∑ i, r i = n),
      IsUnit U ∧
      Uᵀ * B * U = sigmaBlockDiag r hsum' (fun i ↦ c i • reversal (r i) K) ∧
      Uᵀ * A * U = sigmaBlockDiag r hsum'
        (fun i ↦ c i • (reversal (r i) K * TauCeti.superdiagonalShift (r i))) := by
  have hsum' : ∑ i, r i = n := hsum.trans (Module.finrank_fin_fun K (n := n))
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum')
  let b₀ : Module.Basis (Fin n) K (Fin n → K) := Pi.basisFun K (Fin n)
  let b' : Module.Basis (Fin n) K (Fin n → K) := b.reindex e
  let U : Matrix (Fin n) (Fin n) K := b₀.toMatrix b'
  have hU : IsUnit U := ⟨⟨U, b'.toMatrix b₀, Module.Basis.toMatrix_mul_toMatrix_flip b₀ b',
    Module.Basis.toMatrix_mul_toMatrix_flip b' b₀⟩, rfl⟩
  have hB_congr : Uᵀ * B * U = LinearMap.BilinForm.toMatrix b' B.toBilin' := by
    have hmul := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₀ b' B.toBilin'
    rwa [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'] at hmul
  let Aform : LinearMap.BilinForm K (Fin n → K) := B.toBilin'.compRight (B⁻¹ * A).toLin'
  have hA_toMat : LinearMap.BilinForm.toMatrix b₀ Aform = A := by
    rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_compRight,
      LinearMap.BilinForm.toMatrix'_toBilin', LinearMap.toMatrix'_toLin']
    exact Matrix.mul_nonsing_inv_cancel_left B A ((Matrix.isUnit_iff_isUnit_det B).mp hBu)
  have hA_congr : Uᵀ * A * U = LinearMap.BilinForm.toMatrix b' Aform := by
    have hmul := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₀ b' Aform
    rwa [hA_toMat] at hmul
  refine ⟨U, hsum', hU, ?_, ?_⟩
  · ext x y
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective y
    have he₁ : e ⟨i₁, j₁⟩ = Fin.cast hsum' (finSigmaFinEquiv ⟨i₁, j₁⟩) := rfl
    have he₂ : e ⟨i₂, j₂⟩ = Fin.cast hsum' (finSigmaFinEquiv ⟨i₂, j₂⟩) := rfl
    rw [hB_congr, LinearMap.BilinForm.toMatrix_apply]
    simp only [b', Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    rw [hB_b i₁ j₁ i₂ j₂, he₁, he₂]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [sigmaBlockDiag_apply_same, Matrix.smul_apply, smul_eq_mul, reversal_apply]
      have hiff : Fin.rev j₁ = j₂ ↔ (j₁ : ℕ) + (j₂ : ℕ) + 1 = r i₁ := by
        rw [Fin.ext_iff, Fin.val_rev]; have := j₁.isLt; have := j₂.isLt; omega
      simp [hiff]
    · rw [sigmaBlockDiag_apply_ne r hsum' _ hi]; simp [hi]
  · ext x y
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective y
    have he₁ : e ⟨i₁, j₁⟩ = Fin.cast hsum' (finSigmaFinEquiv ⟨i₁, j₁⟩) := rfl
    have he₂ : e ⟨i₂, j₂⟩ = Fin.cast hsum' (finSigmaFinEquiv ⟨i₂, j₂⟩) := rfl
    rw [hA_congr, LinearMap.BilinForm.toMatrix_apply]
    simp only [b', Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      LinearMap.BilinForm.compRight_apply, Aform]
    rw [hf i₂ j₂, he₁, he₂]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [sigmaBlockDiag_apply_same, Matrix.smul_apply, smul_eq_mul, reversal_mul_apply,
        TauCeti.superdiagonalShift_apply]
      have hpos : 0 < r i₁ := hr i₁
      by_cases hj₂ : 0 < (j₂ : ℕ)
      · simp only [hj₂, ↓reduceDIte]
        rw [hB_b i₁ j₁ i₁ ⟨(j₂ : ℕ) - 1, by omega⟩]
        simp only [Fin.val_rev, ↓reduceIte]
        by_cases h_eq : (j₁ : ℕ) + ((j₂ : ℕ) - 1) + 1 = r i₁
        · have h_eq' : (j₂ : ℕ) = r i₁ - ((j₁ : ℕ) + 1) + 1 := by
            have := j₁.isLt; have := j₂.isLt; omega
          simp only [h_eq, ↓reduceIte]; simp only [h_eq', ↓reduceIte, mul_one]
        · have h_eq' : (j₂ : ℕ) ≠ r i₁ - ((j₁ : ℕ) + 1) + 1 := by
            have := j₁.isLt; have := j₂.isLt; omega
          simp only [h_eq, h_eq', ↓reduceIte, mul_zero]
      · have hfalse : (j₂ : ℕ) ≠ r i₁ - ((j₁ : ℕ) + 1) + 1 := by omega
        simp [hj₂, hfalse]
    · rw [sigmaBlockDiag_apply_ne r hsum' _ hi]
      by_cases hj₂ : 0 < (j₂ : ℕ)
      · simp only [hj₂, ↓reduceDIte]
        rw [hB_b i₁ j₁ i₂ ⟨(j₂ : ℕ) - 1, by omega⟩]; simp [hi]
      · simp [hj₂]

private theorem toBilin'_selfAdjoint_and_nilpotent {K : Type*} [Field K] {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) K} (hB : B.IsSymm) (hA : A.IsSymm) (hBu : IsUnit B)
    (hnil : IsNilpotent (B⁻¹ * A)) :
    B.toBilin'.IsSymm ∧ B.toBilin'.Nondegenerate ∧
      B.toBilin'.IsSelfAdjoint (B⁻¹ * A).toLin' ∧ IsNilpotent (B⁻¹ * A).toLin' := by
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBu
  have hadj : B.toBilin'.IsSelfAdjoint (B⁻¹ * A).toLin' := by
    change LinearMap.IsAdjointPair (Matrix.toLinearMap₂' K B) (Matrix.toLinearMap₂' K B)
      (Matrix.toLin' (B⁻¹ * A)) (Matrix.toLin' (B⁻¹ * A))
    rw [_root_.isAdjointPair_toLinearMap₂']
    change (B⁻¹ * A)ᵀ * B = B * (B⁻¹ * A)
    rw [Matrix.transpose_mul, hA.eq, Matrix.transpose_nonsing_inv, hB.eq,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBdet, Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left B A hBdet]
  obtain ⟨m, hm⟩ := hnil
  have hnil' : IsNilpotent (B⁻¹ * A).toLin' := ⟨m, by
    change ((Matrix.toLinAlgEquiv' (n := Fin n) (R := K)) (B⁻¹ * A)) ^ m = 0
    rw [← map_pow, hm, map_zero]⟩
  exact ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr hB,
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hBdet.ne_zero, hadj, hnil'⟩

/-- Canonical congruence reduction for a symmetric matrix pair `(B, A)` with `B` invertible and
`B⁻¹ * A` nilpotent over a field of characteristic not `2`. -/
theorem exists_nilpotent_selfAdjoint_congr_reversal {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} {B A : Matrix (Fin n) (Fin n) K} (hB : B.IsSymm) (hA : A.IsSymm) (hBu : IsUnit B)
    (hnil : IsNilpotent (B⁻¹ * A)) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (hsum : ∑ i, r i = n)
      (c : Fin p → K) (_ : ∀ i, c i ≠ 0) (U : Matrix (Fin n) (Fin n) K),
      IsUnit U ∧
      Uᵀ * B * U = sigmaBlockDiag r hsum (fun i ↦ c i • reversal (r i) K) ∧
      Uᵀ * A * U = sigmaBlockDiag r hsum
        (fun i ↦ c i • (reversal (r i) K * TauCeti.superdiagonalShift (r i))) := by
  obtain ⟨hsymm, hnd, hadj, hnil'⟩ := toBilin'_selfAdjoint_and_nilpotent hB hA hBu hnil
  obtain ⟨p, r, hr, hsum, c, hc, b, hf_b, hB_b⟩ :=
    LinearMap.BilinForm.exists_nilpotent_selfAdjoint_reversal_basis hsymm hnd hadj hnil'
  obtain ⟨U, hsum', hU, hBU, hAU⟩ := congr_reversal_of_basis hBu hr hsum c b hf_b hB_b
  exact ⟨p, r, hr, hsum', c, hc, U, hU, hBU, hAU⟩

/-- Real congruence reduction for a symmetric pair `(B, A)` with `B` invertible and `B⁻¹ * A`
nilpotent: the block scalars normalize to signs `ε i ∈ {1, -1}`. -/
theorem exists_nilpotent_real_selfAdjoint_congr_reversal {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hA : A.IsSymm) (hBu : IsUnit B) (hnil : IsNilpotent (B⁻¹ * A)) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (hsum : ∑ i, r i = n)
      (ε : Fin p → ℝ) (_ : ∀ i, ε i = 1 ∨ ε i = -1) (U : Matrix (Fin n) (Fin n) ℝ),
      IsUnit U ∧
      Uᵀ * B * U = sigmaBlockDiag r hsum (fun i ↦ ε i • reversal (r i) ℝ) ∧
      Uᵀ * A * U = sigmaBlockDiag r hsum
        (fun i ↦ ε i • (reversal (r i) ℝ * TauCeti.superdiagonalShift (r i))) := by
  obtain ⟨hsymm, hnd, hadj, hnil'⟩ := toBilin'_selfAdjoint_and_nilpotent hB hA hBu hnil
  obtain ⟨p, r, hr, hsum, ε, hε, b, hf_b, hB_b⟩ :=
    LinearMap.BilinForm.exists_nilpotent_real_selfAdjoint_reversal_basis hsymm hnd hadj hnil'
  obtain ⟨U, hsum', hU, hBU, hAU⟩ := congr_reversal_of_basis hBu hr hsum ε b hf_b hB_b
  exact ⟨p, r, hr, hsum', ε, hε, U, hU, hBU, hAU⟩

/-- Complex congruence reduction for a symmetric pair `(B, A)` with `B` invertible and `B⁻¹ * A`
nilpotent: all block scalars normalize to `1`. -/
theorem exists_nilpotent_complex_selfAdjoint_congr_reversal {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsSymm) (hA : A.IsSymm) (hBu : IsUnit B)
    (hnil : IsNilpotent (B⁻¹ * A)) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (_ : ∀ i, 0 < r i) (hsum : ∑ i, r i = n)
      (U : Matrix (Fin n) (Fin n) ℂ),
      IsUnit U ∧
      Uᵀ * B * U = sigmaBlockDiag r hsum (fun i ↦ reversal (r i) ℂ) ∧
      Uᵀ * A * U =
        sigmaBlockDiag r hsum (fun i ↦ reversal (r i) ℂ * TauCeti.superdiagonalShift (r i)) := by
  obtain ⟨hsymm, hnd, hadj, hnil'⟩ := toBilin'_selfAdjoint_and_nilpotent hB hA hBu hnil
  obtain ⟨p, r, hr, hsum, b, hf_b, hB_b⟩ :=
    LinearMap.BilinForm.exists_nilpotent_selfAdjoint_reversal_basis_of_isAlgClosed
      hsymm hnd hadj hnil' (α := (1 : ℂ)) one_ne_zero
  obtain ⟨U, hsum', hU, hBU, hAU⟩ :=
    congr_reversal_of_basis hBu hr hsum (fun _ ↦ (1 : ℂ)) b hf_b hB_b
  simp only [one_smul] at hBU hAU
  exact ⟨p, r, hr, hsum', U, hU, hBU, hAU⟩

end CongruenceForms

/-! ### 4. Concrete two-dimensional witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` real witness: `B = diag(1, -1)` and `A = [[1, 1], [1, 1]]` satisfy
`B⁻¹ * A ≠ 0`, `(B⁻¹ * A) ^ 2 = 0`, and congruence to `(reversal 2 ℝ, reversal 2 ℝ * S)`. -/
theorem exists_nilpotent_real_selfAdjoint_fin_two_witness :
    ∃ B A U : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ A.IsSymm ∧ IsUnit B ∧ IsUnit U ∧
      B⁻¹ * A ≠ 0 ∧ (B⁻¹ * A) ^ 2 = 0 ∧ IsNilpotent (B⁻¹ * A) ∧
      Uᵀ * B * U = reversal 2 ℝ ∧
      Uᵀ * A * U = reversal 2 ℝ * TauCeti.superdiagonalShift 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 1 / 2) else (if j = 0 then -1 else 1 / 2)
  have hBB : B * B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hBinv : B⁻¹ = B := Matrix.inv_eq_right_inv hBB
  have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr <| IsUnit.mk0 U.det (by
    rw [Matrix.det_fin_two]; simp only [U, Matrix.of_apply]; norm_num)
  have hsq : (B⁻¹ * A) ^ 2 = 0 := by
    rw [hBinv, sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : B⁻¹ * A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; rw [hBinv] at h00; simp [B, A, Matrix.mul_apply] at h00
  refine ⟨B, A, U, by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    by ext i j; simp [A], ⟨⟨B, B, hBB, hBB⟩, rfl⟩, hUu, hne, hsq, ⟨2, hsq⟩, ?_, ?_⟩
  · ext i j; rw [reversal_succ_apply]
    fin_cases i <;> fin_cases j <;>
      simp [B, U, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  · ext i j; rw [reversal_mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply,
        Function.swap]

/-- Nontrivial `Fin 2` complex witness: `B = 1` and `A = [[1, I], [I, -1]]` satisfy
`B⁻¹ * A ≠ 0`, `(B⁻¹ * A) ^ 2 = 0`, and congruence to `(reversal 2 ℂ, reversal 2 ℂ * S)`. -/
theorem exists_nilpotent_complex_selfAdjoint_fin_two_witness :
    ∃ B A U : Matrix (Fin 2) (Fin 2) ℂ,
      B.IsSymm ∧ A.IsSymm ∧ IsUnit B ∧ IsUnit U ∧
      B⁻¹ * A ≠ 0 ∧ (B⁻¹ * A) ^ 2 = 0 ∧ IsNilpotent (B⁻¹ * A) ∧
      Uᵀ * B * U = reversal 2 ℂ ∧
      Uᵀ * A * U = reversal 2 ℂ * TauCeti.superdiagonalShift 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else Complex.I
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else (1 : ℂ) / 2)
    else (if j = 0 then Complex.I else -Complex.I / 2)
  have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr <| IsUnit.mk0 U.det fun hdet ↦ by
    rw [Matrix.det_fin_two] at hdet; simp only [U, Matrix.of_apply] at hdet
    have him := congrArg Complex.im hdet; norm_num at him
  have hsq : (B⁻¹ * A) ^ 2 = 0 := by
    rw [show B⁻¹ * A = A by simp [B], sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : B⁻¹ * A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [B, A] at h00
  refine ⟨B, A, U, Matrix.isSymm_one, by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
    isUnit_one, hUu, hne, hsq, ⟨2, hsq⟩, ?_, ?_⟩
  · ext i j; rw [reversal_succ_apply]
    fin_cases i <;> fin_cases j <;>
      simp [B, U, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> ring_nf <;>
      simp [Complex.I_sq] <;> norm_num
  · ext i j; rw [reversal_mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply,
        Function.swap] <;>
      ring_nf <;> simp [Complex.I_sq]; norm_num

end Witnesses

end Matrix
