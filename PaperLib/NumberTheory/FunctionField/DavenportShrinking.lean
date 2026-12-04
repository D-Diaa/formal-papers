/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Davenport's Shrinking Lemma for Symmetric Linear Forms over `F[u]`

This module proves the function-field analogue of Davenport's shrinking lemma over $F[u]$ for
symmetric linear forms $\mathfrak{L}_i(\mathbf{t}) = \sum_{j=1}^N \gamma_{i,j} t_j$ with
$\gamma_{i,j} = \gamma_{j,i} \in F((u^{-1}))$. For $A \in \mathbb{Q}_{\ge 0}$ and
$Z \in \mathbb{Q}_{\le 0}$, let
\[
  \mathcal{N}_A(Z) = \#\bigl\{\mathbf{t} \in F[u]^N : \lvert t_i \rvert_\infty < q^{A + Z},\;
    \lvert \{\mathfrak{L}_i(\mathbf{t})\} \rvert_\infty < q^{-A + Z}
    \text{ for all } 1 \le i \le N\bigr\}.
\]
Whenever $Z_1, Z_2 \in \mathbb{Q}_{\le 0}$ satisfy $Z_1 \le Z_2$ and $A \pm Z_i \in \mathbb{N}$
for $i \in \{1, 2\}$, we establish
\[
  \frac{\mathcal{N}_A(Z_2)}{\mathcal{N}_A(Z_1)} \le q^{N(Z_2 - Z_1)}.
\]
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.LaurentSeries.davenportCount`: counting function $\mathcal{N}_A(Z)$ for symmetric
  linear forms over $F[u]$.

## Main results

- `PaperLib.LaurentSeries.davenportCount_pos`: strict positivity $0 < \mathcal{N}_A(Z)$ when
  $A \pm Z \in \mathbb{N}$.
- `PaperLib.LaurentSeries.davenportShrinking_nat_le`: integer-step shrinking inequality
  $\mathcal{N}_A(Z_2) \le q^{N(M_2 - M_1)} \mathcal{N}_A(Z_1)$.
- `PaperLib.LaurentSeries.davenportShrinking_le`: real-ratio shrinking inequality
  $\mathcal{N}_A(Z_2) / \mathcal{N}_A(Z_1) \le q^{N(Z_2 - Z_1)}$.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, *Ann. of Math.* **191**
  (2020), 893–948, Lemma 6.4.
* H. Davenport, *Cubic forms in sixteen variables*, *Proc. R. Soc. Lond. Ser. A* **272** (1963),
  285–303, DOI `10.1098/rspa.1963.0054`.
* K. Mahler, *An Analogue to Minkowski's Geometry of Numbers in a Field of Series*,
  *Ann. of Math.* **42** (1941), 488–522, DOI `10.2307/1968914`.
* M. Rosen, *Number Theory in Function Fields* (2002), Graduate Texts in Mathematics 210,
  Springer-Verlag New York, ISBN 978-0-387-95335-9.

## Tags

function fields, Laurent series, Davenport shrinking lemma, Hankel matrix, geometry of numbers
-/

public section

namespace PaperLib

open scoped Polynomial
open _root_.LaurentSeries

namespace LaurentSeries

section Definition

variable (F : Type*) [Field F]

/-- Counting function $\mathcal{N}_A(Z)$ for symmetric linear forms $\mathfrak{L}_i(\mathbf{t}) =
\sum_j \gamma_{i, j} t_j$ over $F[u]$: the number of tuples $\mathbf{t} \in F[u]^N$ satisfying
$|t_i|_\infty < q^{A + Z}$ and $|\{\mathfrak{L}_i(\mathbf{t})\}|_\infty < q^{-A + Z}$ for all
$i \in \mathrm{Fin}\,N$, where $q = |F|$. -/
@[expose]
noncomputable def davenportCount {N : ℕ} (γ : Fin N → Fin N → _root_.LaurentSeries F)
    (A Z : ℚ) : ℕ :=
  let q : ℝ := (Nat.card F : ℝ)
  Nat.card {t : Fin N → F[X] //
    (∀ i : Fin N, infNorm q (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) (t i))) <
      q ^ ((A + Z : ℚ) : ℝ)) ∧
    (∀ i : Fin N, infNorm q (infFracPart F
      (∑ j : Fin N, γ i j * RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) (t j)))) <
      q ^ ((-A + Z : ℚ) : ℝ))}

end Definition

/-! ### Truncated Hankel block linear maps and kernel identification -/

section HankelLinearAlgebra

variable (F : Type*) [Field F]

private noncomputable def truncLinearMap {N : ℕ} (γ : Fin N → Fin N → _root_.LaurentSeries F)
    (M K : ℕ) : (Fin N → Fin M → F) →ₗ[F] (Fin N → Fin K → F) where
  toFun v i r := ∑ j : Fin N, ∑ a : Fin M,
    (γ i j).coeff ((r : ℤ) + 1 + (a : ℤ)) * v j a
  map_add' _ _ := by
    ext i r
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring

private lemma coeff_mul_toLaurentInf_degreeLTEquiv_symm (g : _root_.LaurentSeries F) (M : ℕ)
    (w : Fin M → F) (n : ℤ) :
    (g * RatFunc.toLaurentInf F
      (algebraMap F[X] (RatFunc F) ((Polynomial.degreeLTEquiv F M).symm w).1)).coeff n =
      ∑ a : Fin M, g.coeff (n + (a : ℤ)) * w a := by
  set p : F[X] := ((Polynomial.degreeLTEquiv F M).symm w).1
  have hp_coeff (a : Fin M) : p.coeff a.1 = w a := by
    have h := congrFun ((Polynomial.degreeLTEquiv F M).apply_symm_apply w) a
    simpa [p, Polynomial.degreeLTEquiv] using h
  have hp_eq : p = ∑ a : Fin M, Polynomial.monomial a.1 (w a) := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m < M
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [hp_coeff ⟨m, hm⟩]
      · intro b _ hne
        have hne' : b.1 ≠ m := fun h ↦ hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, hne']
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · have hgt : p.natDegree < m ∨ p = 0 := by
        rcases eq_or_ne p 0 with hp0 | hp0
        · exact Or.inr hp0
        · left
          have hmem := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F M).symm w).2
          rw [Polynomial.degree_eq_natDegree hp0] at hmem
          have hlt : p.natDegree < M := WithBot.coe_lt_coe.mp hmem
          exact lt_of_lt_of_le hlt (Nat.not_lt.mp hm)
      have hc0 : p.coeff m = 0 := by
        rcases hgt with hlt | hp0
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · simp [hp0]
      rw [hc0, Finset.sum_eq_zero]
      intro b _
      have hne' : b.1 ≠ m := by omega
      simp [Polynomial.coeff_monomial, hne']
  rw [hp_eq, map_sum, map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RatFunc.toLaurentInf_algebraMap_monomial, HahnSeries.coeff_mul_single]
  congr 2
  ring

private lemma sum_revIndex_coeff_mul (g : _root_.LaurentSeries F) (M : ℕ) (k : ℤ)
    (w : Fin (M + 1) → F) :
    ∑ c : Fin M, g.coeff (k + (M : ℤ) - (c.1 : ℤ)) * w ⟨M - c.1, by omega⟩ =
      ∑ a : Fin M, g.coeff (k + 1 + (a.1 : ℤ)) * w a.succ := by
  refine Finset.sum_bij (fun c _ ↦ (⟨M - 1 - c.1, by omega⟩ : Fin M))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ _ c₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun a _ ↦ ⟨⟨M - 1 - a.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    fun c _ ↦ ?_
  have hidx : (⟨M - c.1, by omega⟩ : Fin (M + 1)) = (⟨M - 1 - c.1, by omega⟩ : Fin M).succ :=
    Fin.ext (by simp; omega)
  rw [hidx]
  congr 2
  simp
  omega

/-- Constant-term projection `π₀ : ker L_{M+1, K} →ₗ[F] (Fin N → F)` sending `s ↦ (s i 0)`. -/
private noncomputable def stepConstProj {N : ℕ} (γ : Fin N → Fin N → _root_.LaurentSeries F)
    (M K : ℕ) : LinearMap.ker (truncLinearMap F γ (M + 1) K) →ₗ[F] (Fin N → F) where
  toFun s i := s.1 i ⟨0, Nat.zero_lt_succ M⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def stepRevTail {N M : ℕ} (s : Fin N → Fin (M + 1) → F) : Fin N → Fin M → F :=
  fun j c ↦ s j ⟨M - c.1, by omega⟩

omit [Field F] in
private lemma stepRevTail_apply {N M : ℕ} (s : Fin N → Fin (M + 1) → F) (j : Fin N)
    (c : Fin M) : stepRevTail F s j c = s j ⟨M - c.1, by omega⟩ := rfl

/-- First-tail map `φ : ker π₀ →ₗ[F] (Fin N → F)` reading row `0` of `L_{M, K+1}` via
reversed tail coordinates. -/
private noncomputable def stepFirstTailMap {N : ℕ} (γ : Fin N → Fin N → _root_.LaurentSeries F)
    (M K : ℕ) : LinearMap.ker (stepConstProj F γ M K) →ₗ[F] (Fin N → F) where
  toFun s i := ∑ j : Fin N, ∑ c : Fin M,
    (γ i j).coeff ((M : ℤ) - (c.1 : ℤ)) * stepRevTail F s.1.1 j c
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, Submodule.coe_add, stepRevTail, mul_add, Finset.sum_add_distrib]
  map_smul' α u := by
    ext i
    simp only [Pi.smul_apply, Submodule.coe_smul, stepRevTail, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring

private noncomputable def kerStepFirstTailEquiv {N : ℕ}
    (γ : Fin N → Fin N → _root_.LaurentSeries F) (M K : ℕ) :
    LinearMap.ker (stepFirstTailMap F γ M K) ≃ₗ[F]
      LinearMap.ker (truncLinearMap F γ M (K + 1)) := by
  refine LinearEquiv.ofBijective
    { toFun := fun s ↦ ⟨fun j a ↦ s.1.1.1 j a.succ, by
        ext i r
        cases r using Fin.cases with
        | zero =>
          have h0 := congrFun s.2 i
          simp only [stepFirstTailMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            stepRevTail] at h0
          simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          rw [← h0]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simpa only [Fin.val_zero, Nat.cast_zero, zero_add] using
            (sum_revIndex_coeff_mul F (γ i j) M 0 (s.1.1.1 j)).symm
        | succ r' =>
          have hs2 := congrFun (congrFun s.1.1.2 i) r'
          have hs0 : ∀ j, s.1.1.1 j ⟨0, Nat.zero_lt_succ M⟩ = 0 := congrFun s.1.2
          simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hs2 ⊢
          rw [← hs2]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fin.sum_univ_succ]
          change ∑ a : Fin M, (γ i j).coeff ((r'.succ : ℤ) + 1 + (a : ℤ)) * s.1.1.1 j a.succ =
            (γ i j).coeff ((r' : ℤ) + 1 + 0) * s.1.1.1 j ⟨0, Nat.zero_lt_succ M⟩ +
              ∑ x : Fin M, (γ i j).coeff ((r' : ℤ) + 1 + (x.succ : ℤ)) * s.1.1.1 j x.succ
          rw [hs0 j, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 2
          simp
          omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun u v huv ↦ ?_, fun t ↦ ?_⟩
  · ext i a
    cases a using Fin.cases with
    | zero => exact (congrFun u.1.2 i).trans (congrFun v.1.2 i).symm
    | succ a' => exact congrFun (congrFun (Subtype.ext_iff.mp huv) i) a'
  · let s₀ : Fin N → Fin (M + 1) → F := fun i a ↦ Fin.cases 0 (fun a' ↦ t.1 i a') a
    have hs₀_K₂ : s₀ ∈ LinearMap.ker (truncLinearMap F γ (M + 1) K) := by
      ext i r
      have ht1 := congrFun (congrFun t.2 i) r.succ
      simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht1 ⊢
      rw [← ht1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp only [s₀, Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2
      simp
      omega
    have hs₀_π₀ : ⟨s₀, hs₀_K₂⟩ ∈ LinearMap.ker (stepConstProj F γ M K) := by
      ext
      simp [stepConstProj, s₀]
    have hs₀_φ : ⟨⟨s₀, hs₀_K₂⟩, hs₀_π₀⟩ ∈ LinearMap.ker (stepFirstTailMap F γ M K) := by
      ext i
      have ht0 := congrFun (congrFun t.2 i) ⟨0, Nat.zero_lt_succ K⟩
      simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht0
      simp only [stepFirstTailMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, stepRevTail]
      rw [← ht0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [Fin.val_zero, Nat.cast_zero, zero_add, s₀, Fin.cases_succ] using
        sum_revIndex_coeff_mul F (γ i j) M 0 (s₀ j)
    refine ⟨⟨⟨⟨s₀, hs₀_K₂⟩, hs₀_π₀⟩, hs₀_φ⟩, ?_⟩
    ext i a
    rfl

private lemma stepConstProj_dot_stepFirstTailMap_eq_zero {N : ℕ}
    {γ : Fin N → Fin N → _root_.LaurentSeries F} (hγ : ∀ i j, γ i j = γ j i)
    {M K : ℕ} (hMK : M ≤ K)
    (s : LinearMap.ker (truncLinearMap F γ (M + 1) K))
    (u : LinearMap.ker (stepConstProj F γ M K)) :
    ∑ i : Fin N, stepConstProj F γ M K s i * stepFirstTailMap F γ M K u i = 0 := by
  have hu0 : ∀ j, u.1.1 j ⟨0, Nat.zero_lt_succ M⟩ = 0 := congrFun u.2
  have h1 : (∑ i : Fin N, stepConstProj F γ M K s i * stepFirstTailMap F γ M K u i) =
      ∑ i : Fin N, ∑ a : Fin (M + 1),
        s.1 i a * ∑ j : Fin N, ∑ c : Fin M,
          (γ i j).coeff ((M : ℤ) - (c.1 : ℤ) + (a.1 : ℤ)) * stepRevTail F u.1.1 j c := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have hrest : (∑ a : Fin M, s.1 i a.succ * ∑ j : Fin N, ∑ c : Fin M,
        (γ i j).coeff ((M : ℤ) - (c.1 : ℤ) + (a.succ.1 : ℤ)) *
          stepRevTail F u.1.1 j c) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hu_row := congrFun (congrFun u.1.2 i) ⟨a.1, Nat.lt_of_lt_of_le a.2 hMK⟩
      simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hu_row
      have hmatch : (∑ j : Fin N, ∑ c : Fin M,
          (γ i j).coeff ((M : ℤ) - (c.1 : ℤ) + (a.succ.1 : ℤ)) *
            stepRevTail F u.1.1 j c) = 0 := by
        rw [← hu_row]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_succ]
        have hzero : (γ i j).coeff ((a.1 : ℤ) + 1 + 0) *
            u.1.1 j ⟨0, Nat.zero_lt_succ M⟩ = 0 := by
          rw [hu0 j, mul_zero]
        change ∑ c : Fin M,
            (γ i j).coeff ((M : ℤ) - (c.1 : ℤ) + (a.succ.1 : ℤ)) *
              stepRevTail F u.1.1 j c =
          (γ i j).coeff ((a.1 : ℤ) + 1 + 0) * u.1.1 j ⟨0, Nat.zero_lt_succ M⟩ +
            ∑ x : Fin M, (γ i j).coeff ((a.1 : ℤ) + 1 + (x.succ : ℤ)) * u.1.1 j x.succ
        rw [hzero, zero_add]
        have hrev := sum_revIndex_coeff_mul F (γ i j) M ((a.1 : ℤ) + 1) (u.1.1 j)
        refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans
          (hrev.trans (Finset.sum_congr rfl fun x _ ↦ ?_))
        · simp only [stepRevTail_apply]
          congr 2
          simp [Fin.val_succ]
          ring
        · congr 2
          simp [Fin.val_succ]
          ring
      rw [hmatch, mul_zero]
    rw [hrest, add_zero]
    dsimp [stepConstProj, stepFirstTailMap]
    simp only [add_zero]
    rfl
  have h2 : (∑ i : Fin N, ∑ a : Fin (M + 1),
      s.1 i a * ∑ j : Fin N, ∑ c : Fin M,
        (γ i j).coeff ((M : ℤ) - (c.1 : ℤ) + (a.1 : ℤ)) * stepRevTail F u.1.1 j c) =
      ∑ j : Fin N, ∑ c : Fin M,
        stepRevTail F u.1.1 j c * truncLinearMap F γ (M + 1) K s.1 j
          ⟨M - 1 - c.1, by omega⟩ := by
    simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    simp_rw [← Fintype.sum_prod_type']
    refine Fintype.sum_bijective
      (fun p : Fin N × Fin (M + 1) × Fin N × Fin M ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1))
      ⟨fun p q h ↦ by
        rcases p with ⟨i, a, j, c⟩
        rcases q with ⟨i', a', j', c'⟩
        cases h
        rfl,
       fun ⟨j, c, i, a⟩ ↦ ⟨⟨i, a, j, c⟩, rfl⟩⟩ _ _ fun p ↦ ?_
    rw [hγ p.1 p.2.2.1]
    have hexp : (M : ℤ) - (p.2.2.2.1 : ℤ) + (p.2.1.1 : ℤ) =
        (((⟨M - 1 - p.2.2.2.1, by omega⟩ : Fin M) : ℤ) + 1 + (p.2.1.1 : ℤ)) := by
      simp
      omega
    rw [hexp]
    ring
  rw [h1, h2]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  have hs_row := congrFun (congrFun s.2 j) ⟨M - 1 - c.1, by omega⟩
  rw [hs_row]
  simp

private lemma finrank_range_add_le_of_dot_eq_zero {N : ℕ} {V₁ V₂ : Type*}
    [AddCommMonoid V₁] [Module F V₁] [AddCommMonoid V₂] [Module F V₂]
    (f₁ : V₁ →ₗ[F] (Fin N → F)) (f₂ : V₂ →ₗ[F] (Fin N → F))
    (horth : ∀ (s : V₁) (u : V₂), ∑ i : Fin N, f₁ s i * f₂ u i = 0) :
    Module.finrank F (LinearMap.range f₁) + Module.finrank F (LinearMap.range f₂) ≤ N := by
  let orthDot : Submodule F (Fin N → F) :=
    { carrier := {w | ∀ v ∈ LinearMap.range f₁, ∑ i : Fin N, v i * w i = 0}
      add_mem' := fun hw₁ hw₂ v hv ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hw₁ v hv, hw₂ v hv, add_zero]
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun c w hw v hv ↦ by
        have hsum : (∑ i : Fin N, v i * (c • w) i) = c * ∑ i : Fin N, v i * w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsum, hw v hv, mul_zero] }
  have hrange_le : LinearMap.range f₂ ≤ orthDot := by
    rintro _ ⟨u, rfl⟩ _ ⟨s, rfl⟩
    exact horth s u
  let b := Module.finBasis F (LinearMap.range f₁)
  let evalBasis : (Fin N → F) →ₗ[F] (Fin (Module.finrank F (LinearMap.range f₁)) → F) :=
    { toFun := fun w k ↦ ∑ i : Fin N, (b k).1 i * w i
      map_add' := fun _ _ ↦ by ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm, Finset.mul_sum] }
  have horth_le_ker : orthDot ≤ LinearMap.ker evalBasis := fun w hw ↦ by
    ext k
    exact hw (b k).1 (b k).2
  have heval_surj : Function.Surjective evalBasis := by
    rw [← LinearMap.dualMap_injective_iff]
    refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
    have hlin : ∑ k, φ (Pi.single k 1) • b k = 0 := by
      ext i
      have h0 := LinearMap.congr_fun hφ (Pi.single i 1)
      have hvec : evalBasis (Pi.single i 1) = ∑ k, (b k).1 i • Pi.single k 1 := by
        ext k'
        simp [evalBasis, Pi.single_apply, mul_ite]
      rw [LinearMap.dualMap_apply, hvec, map_sum, LinearMap.zero_apply] at h0
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_smul] at h0 ⊢
      simpa only [mul_comm, Submodule.coe_zero, Pi.zero_apply] using h0
    have hc0 : ∀ k, φ (Pi.single k 1) = 0 :=
      Fintype.linearIndependent_iff.mp b.linearIndependent _ hlin
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ k, v k • Pi.single k 1 := by
      ext k'
      simp [Pi.single_apply]
    rw [hv, map_sum]
    simp [hc0]
  have hrk_eval : Module.finrank F (LinearMap.range f₁) +
      Module.finrank F (LinearMap.ker evalBasis) = N := by
    have h := LinearMap.finrank_range_add_finrank_ker evalBasis
    have htop := LinearEquiv.finrank_eq
      (LinearEquiv.ofTop (LinearMap.range evalBasis) (LinearMap.range_eq_top.mpr heval_surj))
    rw [htop, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
    exact h
  have hle₁ := Submodule.finrank_mono hrange_le
  have hle₂ := Submodule.finrank_mono horth_le_ker
  omega

private lemma finrank_range_stepConstProj_add_stepFirstTailMap_le {N : ℕ}
    {γ : Fin N → Fin N → _root_.LaurentSeries F} (hγ : ∀ i j, γ i j = γ j i)
    {M K : ℕ} (hMK : M ≤ K) :
    Module.finrank F (LinearMap.range (stepConstProj F γ M K)) +
      Module.finrank F (LinearMap.range (stepFirstTailMap F γ M K)) ≤ N :=
  finrank_range_add_le_of_dot_eq_zero F
    (V₁ := ↥(LinearMap.ker (truncLinearMap F γ (M + 1) K)))
    (V₂ := ↥(LinearMap.ker (stepConstProj F γ M K)))
    (stepConstProj F γ M K) (stepFirstTailMap F γ M K)
    (stepConstProj_dot_stepFirstTailMap_eq_zero F hγ hMK)

/-- Single-step (`Δ = 1`) kernel dimension inequality for symmetric Hankel block maps:
when `γ i j = γ j i` and `M ≤ K`,
`finrank (ker L_{M + 1, K}) ≤ finrank (ker L_{M, K + 1}) + N`. -/
private lemma finrank_ker_truncLinearMap_step_le {N : ℕ}
    {γ : Fin N → Fin N → _root_.LaurentSeries F} (hγ : ∀ i j, γ i j = γ j i)
    {M K : ℕ} (hMK : M ≤ K) :
    Module.finrank F (LinearMap.ker (truncLinearMap F γ (M + 1) K)) ≤
      Module.finrank F (LinearMap.ker (truncLinearMap F γ M (K + 1))) + N := by
  -- Step 1: Identify `ker (stepFirstTailMap F γ M K)` with `ker L_{M, K + 1}`.
  have hker_φ : Module.finrank F (LinearMap.ker (stepFirstTailMap F γ M K)) =
      Module.finrank F (LinearMap.ker (truncLinearMap F γ M (K + 1))) :=
    LinearEquiv.finrank_eq (kerStepFirstTailEquiv F γ M K)
  -- Step 2: Bound `finrank (range π₀) + finrank (range φ) ≤ N` via Hankel orthogonality.
  have horth_dim := finrank_range_stepConstProj_add_stepFirstTailMap_le F hγ hMK
  -- Step 3: Combine via rank-nullity on `π₀` and `φ`.
  have hrk₁ := LinearMap.finrank_range_add_finrank_ker (K := F)
    (V := ↥(LinearMap.ker (truncLinearMap F γ (M + 1) K))) (V₂ := Fin N → F)
    (stepConstProj F γ M K)
  have hrk₂ := LinearMap.finrank_range_add_finrank_ker (K := F)
    (V := ↥(LinearMap.ker (stepConstProj F γ M K))) (V₂ := Fin N → F)
    (stepFirstTailMap F γ M K)
  rw [hker_φ] at hrk₂
  omega

private lemma finrank_ker_truncLinearMap_iter_le {N : ℕ}
    {γ : Fin N → Fin N → _root_.LaurentSeries F} (hγ : ∀ i j, γ i j = γ j i) :
    ∀ (d M K : ℕ), M + d ≤ K →
      Module.finrank F (LinearMap.ker (truncLinearMap F γ (M + d) K)) ≤
        Module.finrank F (LinearMap.ker (truncLinearMap F γ M (K + d))) + N * d
  | 0, M, K, _ => by simp
  | d + 1, M, K, hMK => by
    have h1 := finrank_ker_truncLinearMap_step_le F hγ (M := M + d) (K := K) (by omega)
    have h2 := finrank_ker_truncLinearMap_iter_le hγ d M (K + 1) (by omega)
    have heq1 : M + (d + 1) = (M + d) + 1 := by omega
    have heq2 : K + (d + 1) = (K + 1) + d := by omega
    rw [heq1, heq2]
    have hmul : N * (d + 1) = N * d + N := by ring
    omega

end HankelLinearAlgebra

/-! ### Finite-field kernel counting and Davenport's shrinking lemma -/

section DavenportShrinking

variable (F : Type*) [Field F] [Finite F]

private lemma infNorm_toLaurentInf_poly_lt_pow_iff (p : F[X]) (M : ℕ) :
    infNorm (Nat.card F : ℝ) (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) p)) <
      (Nat.card F : ℝ) ^ (M : ℝ) ↔ p ∈ Polynomial.degreeLT F M := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card
  rw [Real.rpow_natCast]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [pow_pos (zero_lt_one.trans hq) M]
  · rw [infNorm_toLaurentInf_poly _ hp, pow_lt_pow_iff_right₀ hq,
      Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp]
    exact (WithBot.coe_lt_coe (α := ℕ)).symm

private lemma infNorm_infFracPart_lt_neg_pow_iff (w : _root_.LaurentSeries F) (K : ℕ) :
    infNorm (Nat.card F : ℝ) (infFracPart F w) < (Nat.card F : ℝ) ^ (-(K : ℤ) : ℝ) ↔
      infTailCoords F K w = 0 := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hpow : (Nat.card F : ℝ) ^ (-(K : ℤ) : ℝ) = (Nat.card F : ℝ) ^ (-(K : ℤ)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using
      Real.rpow_intCast (Nat.card F : ℝ) (-(K : ℤ))
  rw [hpow]
  have hlt_le :
      infNorm (Nat.card F : ℝ) (infFracPart F w) < (Nat.card F : ℝ) ^ (-(K : ℤ)) ↔
        infNorm (Nat.card F : ℝ) (infFracPart F w) ≤ (Nat.card F : ℝ) ^ (-(K : ℤ) - 1) := by
    constructor
    · intro hlt
      rw [infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
      intro n hn
      by_contra hne
      have hf0 : infFracPart F w ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hord : (infFracPart F w).order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hne
      have hdeg : -(K : ℤ) ≤ infDeg (infFracPart F w) := by
        rw [infDeg_def]
        omega
      have hge : (Nat.card F : ℝ) ^ (-(K : ℤ)) ≤
          infNorm (Nat.card F : ℝ) (infFracPart F w) := by
        rw [infNorm_of_ne_zero _ hf0]
        exact zpow_le_zpow_right₀ hq.le hdeg
      exact not_lt_of_ge hge hlt
    · intro hle
      have hlt : (Nat.card F : ℝ) ^ (-(K : ℤ) - 1) < (Nat.card F : ℝ) ^ (-(K : ℤ)) :=
        (zpow_lt_zpow_iff_right₀ hq).mpr (by omega)
      exact hle.trans_lt hlt
  exact hlt_le.trans (infTailCoords_eq_zero_iff (k := F) hq K w).symm

private lemma davenportCount_eq_natCard_ker {N : ℕ} (γ : Fin N → Fin N → _root_.LaurentSeries F)
    {A Z : ℚ} {M K : ℕ} (hAZ_add : A + Z = (M : ℚ)) (hAZ_sub : A - Z = (K : ℚ)) :
    davenportCount F γ A Z = Nat.card (LinearMap.ker (truncLinearMap F γ M K)) := by
  have hadd_real : ((A + Z : ℚ) : ℝ) = (M : ℝ) := by exact_mod_cast hAZ_add
  have hsub_real : ((-A + Z : ℚ) : ℝ) = (-(K : ℤ) : ℝ) := by
    have hq : -A + Z = (-(K : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  refine Nat.card_congr ?_
  refine
    { toFun := fun t ↦
        ⟨fun i ↦ (Polynomial.degreeLTEquiv F M) ⟨t.1 i,
          (infNorm_toLaurentInf_poly_lt_pow_iff F (t.1 i) M).mp
            (by convert t.2.1 i using 2; exact hadd_real.symm)⟩, by
          ext i r
          have ht2 : infNorm (Nat.card F : ℝ)
              (infFracPart F (∑ j : Fin N, γ i j *
                RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) (t.1 j)))) <
              (Nat.card F : ℝ) ^ (-(K : ℤ) : ℝ) := by
            convert t.2.2 i using 2
            exact hsub_real.symm
          have htail := (infNorm_infFracPart_lt_neg_pow_iff F _ K).mp ht2
          have h0 := congrFun htail r
          rw [infTailCoords_apply, Pi.zero_apply, HahnSeries.coeff_sum] at h0
          simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
          have hcoeff := coeff_mul_toLaurentInf_degreeLTEquiv_symm F (γ i j) M
            ((Polynomial.degreeLTEquiv F M) ⟨t.1 j,
              (infNorm_toLaurentInf_poly_lt_pow_iff F (t.1 j) M).mp
                (by convert t.2.1 j using 2; exact hadd_real.symm)⟩)
            ((r : ℤ) + 1)
          simp only [LinearEquiv.symm_apply_apply] at hcoeff
          exact hcoeff.symm⟩
      invFun := fun v ↦
        ⟨fun i ↦ ((Polynomial.degreeLTEquiv F M).symm (v.1 i)).1,
          ⟨fun i ↦ by
            rw [hadd_real, infNorm_toLaurentInf_poly_lt_pow_iff]
            exact ((Polynomial.degreeLTEquiv F M).symm (v.1 i)).2,
           fun i ↦ by
            rw [hsub_real, infNorm_infFracPart_lt_neg_pow_iff]
            ext r
            have hv := congrFun (congrFun v.2 i) r
            simp only [truncLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hv
            rw [infTailCoords_apply, HahnSeries.coeff_sum]
            simp_rw [coeff_mul_toLaurentInf_degreeLTEquiv_symm]
            exact hv⟩⟩
      left_inv := fun t ↦ by
        ext i
        simp
      right_inv := fun v ↦ by
        ext i a
        simp }

/-- **Positivity of `davenportCount` whenever `A ± Z ∈ ℕ`**: since `0` lies in the kernel of
`truncLinearMap F γ M K`, `1 ≤ davenportCount F γ A Z`. -/
theorem davenportCount_pos {N : ℕ} (γ : Fin N → Fin N → _root_.LaurentSeries F) {A Z : ℚ}
    {M K : ℕ} (hM : A + Z = (M : ℚ)) (hK : A - Z = (K : ℚ)) :
    0 < davenportCount F γ A Z := by
  rw [davenportCount_eq_natCard_ker F γ hM hK,
    Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker (truncLinearMap F γ M K))]
  exact pow_pos Nat.card_pos _

/-- **Davenport's shrinking lemma over $F[u]$ in integer-step form
(Browning–Sawin 2020 Lemma 6.4)**: when $\gamma_{i, j} = \gamma_{j, i}$, $Z_2 \le 0$,
$Z_1 \le Z_2$, $A \pm Z_1 \in \mathbb{N}$, and $A \pm Z_2 \in \mathbb{N}$, we have
\[
  \mathcal{N}_A(Z_2) \le q^{N(M_2 - M_1)} \, \mathcal{N}_A(Z_1).
\] -/
theorem davenportShrinking_nat_le {N : ℕ} {γ : Fin N → Fin N → _root_.LaurentSeries F}
    (hγ : ∀ i j, γ i j = γ j i) {A Z₁ Z₂ : ℚ}
    (hZ₂_nonpos : Z₂ ≤ 0) (hZ₁_le_Z₂ : Z₁ ≤ Z₂)
    {M₁ K₁ M₂ K₂ : ℕ}
    (hM₁ : A + Z₁ = (M₁ : ℚ)) (hK₁ : A - Z₁ = (K₁ : ℚ))
    (hM₂ : A + Z₂ = (M₂ : ℚ)) (hK₂ : A - Z₂ = (K₂ : ℚ)) :
    davenportCount F γ A Z₂ ≤
      (Nat.card F) ^ (N * (M₂ - M₁)) * davenportCount F γ A Z₁ := by
  rw [davenportCount_eq_natCard_ker F γ hM₂ hK₂, davenportCount_eq_natCard_ker F γ hM₁ hK₁,
    Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker (truncLinearMap F γ M₂ K₂)),
    Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker (truncLinearMap F γ M₁ K₁))]
  have hM_le : M₁ ≤ M₂ := by exact_mod_cast (by linarith : (M₁ : ℚ) ≤ (M₂ : ℚ))
  have hK_le : K₂ ≤ K₁ := by exact_mod_cast (by linarith : (K₂ : ℚ) ≤ (K₁ : ℚ))
  have hstep : M₂ - M₁ = K₁ - K₂ := by
    have hq : ((M₂ - M₁ : ℕ) : ℚ) = ((K₁ - K₂ : ℕ) : ℚ) := by
      rw [Nat.cast_sub hM_le, Nat.cast_sub hK_le]
      linarith
    exact Nat.cast_injective hq
  set d : ℕ := M₂ - M₁
  have hM₂_eq : M₂ = M₁ + d := by omega
  have hK₁_eq : K₁ = K₂ + d := by omega
  have hM₂_le_K₂ : M₂ ≤ K₂ := by exact_mod_cast (by linarith : (M₂ : ℚ) ≤ (K₂ : ℚ))
  have hMK : M₁ + d ≤ K₂ := by omega
  have hdim := finrank_ker_truncLinearMap_iter_le F hγ d M₁ K₂ hMK
  rw [← hM₂_eq, ← hK₁_eq] at hdim
  calc Nat.card F ^ Module.finrank F (LinearMap.ker (truncLinearMap F γ M₂ K₂))
      ≤ Nat.card F ^ (Module.finrank F (LinearMap.ker (truncLinearMap F γ M₁ K₁)) + N * d) :=
        Nat.pow_le_pow_right Nat.card_pos hdim
    _ = Nat.card F ^ (N * d) *
          Nat.card F ^ Module.finrank F (LinearMap.ker (truncLinearMap F γ M₁ K₁)) := by
        rw [pow_add, mul_comm]

/-- **Davenport's shrinking lemma over $F[u]$ in real ratio form
(Browning–Sawin 2020 Lemma 6.4)**:
\[
  \frac{\mathcal{N}_A(Z_2)}{\mathcal{N}_A(Z_1)} \le q^{N(Z_2 - Z_1)}.
\] -/
theorem davenportShrinking_le {N : ℕ} {γ : Fin N → Fin N → _root_.LaurentSeries F}
    (hγ : ∀ i j, γ i j = γ j i) {A Z₁ Z₂ : ℚ}
    (hZ₂_nonpos : Z₂ ≤ 0) (hZ₁_le_Z₂ : Z₁ ≤ Z₂)
    {M₁ K₁ M₂ K₂ : ℕ}
    (hM₁ : A + Z₁ = (M₁ : ℚ)) (hK₁ : A - Z₁ = (K₁ : ℚ))
    (hM₂ : A + Z₂ = (M₂ : ℚ)) (hK₂ : A - Z₂ = (K₂ : ℚ)) :
    (davenportCount F γ A Z₂ : ℝ) / (davenportCount F γ A Z₁ : ℝ) ≤
      (Nat.card F : ℝ) ^ ((N : ℝ) * ((Z₂ - Z₁ : ℚ) : ℝ)) := by
  have hnat := davenportShrinking_nat_le F hγ hZ₂_nonpos hZ₁_le_Z₂ hM₁ hK₁ hM₂ hK₂
  have hpos₁ : 0 < davenportCount F γ A Z₁ := davenportCount_pos F γ hM₁ hK₁
  have hreal : (davenportCount F γ A Z₂ : ℝ) ≤
      ((Nat.card F : ℝ) ^ (N * (M₂ - M₁))) * (davenportCount F γ A Z₁ : ℝ) := by
    exact_mod_cast hnat
  have hM_le : M₁ ≤ M₂ := by exact_mod_cast (by linarith : (M₁ : ℚ) ≤ (M₂ : ℚ))
  have hexp : ((N * (M₂ - M₁) : ℕ) : ℝ) = (N : ℝ) * ((Z₂ - Z₁ : ℚ) : ℝ) := by
    have hq : ((M₂ - M₁ : ℕ) : ℚ) = Z₂ - Z₁ := by
      rw [Nat.cast_sub hM_le]
      linarith
    have hr : ((M₂ - M₁ : ℕ) : ℝ) = ((Z₂ - Z₁ : ℚ) : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_mul, hr]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos₁)]
  refine hreal.trans_eq ?_
  rw [← Real.rpow_natCast, hexp]

end DavenportShrinking

/-! ### Non-vacuity and sharpness witness -/

-- Active witness over `ZMod 2` (`N = 1`, `A = 1`, `Z₁ = -1`, `Z₂ = 0`, `γ = 0`):
-- `davenportCount = 2` at `Z₂ = 0` and `1` at `Z₁ = -1`, attaining equality.
example :
    davenportCount (ZMod 2) (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 1 0 = 2 ∧
      davenportCount (ZMod 2)
        (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 1 (-1) = 1 := by
  have h1 : davenportCount (ZMod 2)
      (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 1 0 =
      Nat.card (LinearMap.ker
        (truncLinearMap (ZMod 2)
          (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 1 1)) :=
    davenportCount_eq_natCard_ker (ZMod 2) _ (by norm_num) (by norm_num)
  have h2 : davenportCount (ZMod 2)
      (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 1 (-1) =
      Nat.card (LinearMap.ker
        (truncLinearMap (ZMod 2)
          (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 0 2)) :=
    davenportCount_eq_natCard_ker (ZMod 2) _ (by norm_num) (by norm_num)
  have hker1 :
      truncLinearMap (ZMod 2) (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 1 1 = 0 := by
    ext v i r
    simp [truncLinearMap]
  have hker2 :
      truncLinearMap (ZMod 2) (fun _ _ : Fin 1 ↦ (0 : _root_.LaurentSeries (ZMod 2))) 0 2 = 0 := by
    ext v i r
    simp [truncLinearMap]
  rw [h1, hker1, LinearMap.ker_zero, Nat.card_congr Submodule.topEquiv.toEquiv,
    Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    h2, hker2, LinearMap.ker_zero, Nat.card_congr Submodule.topEquiv.toEquiv,
    Nat.card_fun, Nat.card_fun, Nat.card_fin]
  norm_num

end LaurentSeries

end PaperLib
