module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Mimetic Spectral Element Nodal and Edge Histopolant Bases

Construction (under standard Lean axioms) of 1D mimetic spectral element nodal Lagrange polynomials
$l_i$ and
associated edge (histopolant) polynomials $e_i$ on any injective node set (and canonically on
symmetric Gauss–Lobatto–Legendre nodes in $[-1, 1]$), together with the fundamental derivative,
histopolation Kronecker-delta, partition-of-unity, linear-independence, and discrete-incidence
identities underlying compatible mimetic finite elements.

## Main declarations

- `FiniteElement.symmGLLNodes`, `FiniteElement.strictMono_symmGLLNodes`,
  `FiniteElement.injective_symmGLLNodes`, `FiniteElement.symmGLLNodes_zero`,
  `FiniteElement.symmGLLNodes_last`, `FiniteElement.symmGLLNodes_mem_Icc`:
  Gauss–Lobatto–Legendre nodes rescaled to $[-1, 1]$ from `Quadrature.gaussLobattoUnitNodes`.
- `FiniteElement.nodalPoly`, `FiniteElement.nodalPoly_eval`,
  `FiniteElement.nodalPoly_natDegree_le`, `FiniteElement.sum_nodalPoly`,
  `FiniteElement.nodalPoly_linearIndependent`, `FiniteElement.nodalPoly_reproduce`:
  Lagrange nodal polynomials on `Fin (p + 1) → ℝ`.
- `FiniteElement.edgePoly`, `FiniteElement.edgePoly_natDegree_le`,
  `FiniteElement.edgePoly_integral`, `FiniteElement.sum_edgePoly`,
  `FiniteElement.edgePoly_linearIndependent`, `FiniteElement.edgePoly_reproduce`,
  `FiniteElement.derivative_nodalPoly_eq_edgePoly`:
  mimetic edge (histopolant) polynomials $e_i = -\sum_{k=0}^i l_k'$, their exact subinterval
  histopolation $\int_{\xi_j}^{\xi_{j+1}} e_i = \delta_{ij}$, partition-of-unity weighted sum
  $\sum_{i=0}^{p-1} (\xi_{i+1} - \xi_i) e_i = 1$, and exact derivative–incidence identity
  $l_k' = e_{k-1} - e_k$.
- `FiniteElement.incidence1D`, `FiniteElement.derivative_nodal_expansion`:
  the $p \times (p + 1)$ 1D coboundary incidence matrix $E^{(1,0)}$ and exact discrete
  differentiation $\frac{d}{d\xi}\sum_j \alpha_j l_j = \sum_i (E^{(1,0)} \alpha)_i e_i$.
- `FiniteElement.symmGLLNodes_one_edgePoly`, `FiniteElement.edgePoly_integral_offdiag_witness`:
  explicit low-order ($p = 1, 2$) non-vacuity and orthogonality witnesses.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace FiniteElement

/-! ### Symmetric Gauss–Lobatto–Legendre Nodes on `[-1, 1]` -/

/-- The `p + 1` Gauss–Lobatto–Legendre (GLL) nodes on `[-1, 1]`, obtained by affinely rescaling
`Quadrature.gaussLobattoUnitNodes p` from `[0, 1]` to `[-1, 1]`. -/
noncomputable def symmGLLNodes (p : ℕ) : Fin (p + 1) → ℝ :=
  fun i ↦ 2 * Quadrature.gaussLobattoUnitNodes p i - 1

/-- Definitional unfolding of `FiniteElement.symmGLLNodes`. -/
lemma symmGLLNodes_def (p : ℕ) :
    symmGLLNodes p = fun i ↦ 2 * Quadrature.gaussLobattoUnitNodes p i - 1 := rfl

/-- Evaluation formula for `FiniteElement.symmGLLNodes`. -/
@[grind =] lemma symmGLLNodes_apply (p : ℕ) (i : Fin (p + 1)) :
    symmGLLNodes p i = 2 * Quadrature.gaussLobattoUnitNodes p i - 1 := rfl

/-- The first GLL node on `[-1, 1]` is `-1`. -/
@[simp, grind =] theorem symmGLLNodes_zero (p : ℕ) : symmGLLNodes p 0 = -1 := by
  simp [symmGLLNodes, Quadrature.gaussLobattoUnitNodes_zero]

/-- For `p ≥ 1`, the last GLL node on `[-1, 1]` is `1`. -/
@[simp, grind =] theorem symmGLLNodes_last {p : ℕ} (hp : 1 ≤ p) :
    symmGLLNodes p (Fin.last p) = 1 := by
  simp [symmGLLNodes, Quadrature.gaussLobattoUnitNodes_last hp]
  norm_num

/-- For `p ≥ 1`, the GLL nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_symmGLLNodes {p : ℕ} (hp : 1 ≤ p) : StrictMono (symmGLLNodes p) := by
  intro i j hij
  have h := Quadrature.strictMono_gaussLobattoUnitNodes hp hij
  simp only [symmGLLNodes_apply]
  linarith

/-- For every `p : ℕ`, the GLL nodes on `[-1, 1]` are pairwise distinct. -/
theorem injective_symmGLLNodes (p : ℕ) : Function.Injective (symmGLLNodes p) := by
  intro i j hij
  simp only [symmGLLNodes_apply] at hij
  exact Quadrature.injective_gaussLobattoUnitNodes p (by linarith)

/-- Every GLL node on `[-1, 1]` lies in `[-1, 1]`. -/
theorem symmGLLNodes_mem_Icc (p : ℕ) (i : Fin (p + 1)) :
    symmGLLNodes p i ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLobattoUnitNodes_mem_Icc p i
  exact ⟨by simp [symmGLLNodes]; linarith, by simp [symmGLLNodes]; linarith⟩

/-! ### 1D Nodal (Lagrange) and Edge (Histopolant) Polynomials -/

section Bases

/-- Nodal (0-form) Lagrange basis polynomial `l_i` of degree `≤ p` attached to nodes
`ξ : Fin (p + 1) → ℝ`. -/
noncomputable def nodalPoly {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin (p + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ ξ i

/-- Definitional unfolding of `FiniteElement.nodalPoly`. -/
lemma nodalPoly_def {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    nodalPoly ξ i = Lagrange.basis Finset.univ ξ i := rfl

/-- Kronecker-delta nodal interpolation property `l_i(ξ_j) = δ_{ij}`. -/
@[simp] theorem nodalPoly_eval {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i j : Fin (p + 1)) :
    (nodalPoly ξ i).eval (ξ j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [nodalPoly, Lagrange.eval_basis_self (hξ.injOn)]
  · simp [nodalPoly, h, Lagrange.eval_basis_of_ne h]

/-- Each nodal polynomial has degree at most `p`. -/
theorem nodalPoly_natDegree_le {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin (p + 1)) :
    (nodalPoly ξ i).natDegree ≤ p := by
  have h := Lagrange.degree_basis (s := Finset.univ) (v := ξ) (i := i) hξ.injOn (Finset.mem_univ i)
  have hcard : (Finset.univ : Finset (Fin (p + 1))).card = p + 1 := by simp
  have hnat : (nodalPoly ξ i).natDegree = p := by
    rw [nodalPoly_def]
    exact Polynomial.natDegree_eq_of_degree_eq_some (by simpa [hcard] using h)
  omega

/-- Partition of unity for the nodal basis: `∑ i, l_i = 1`. -/
theorem sum_nodalPoly {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    ∑ i : Fin (p + 1), nodalPoly ξ i = 1 := by
  have h := Lagrange.sum_basis (s := Finset.univ) (v := ξ) hξ.injOn (Finset.univ_nonempty)
  simpa [nodalPoly] using h

/-- Polynomial reproduction by the nodal basis for every polynomial of degree `≤ p`. -/
theorem nodalPoly_reproduce {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ)
    (q : ℝ[X]) (hq : q.degree < ((p + 1 : ℕ) : WithBot ℕ)) :
    ∑ i : Fin (p + 1), Polynomial.C (q.eval (ξ i)) * nodalPoly ξ i = q := by
  have hcard : (Finset.univ : Finset (Fin (p + 1))).card = p + 1 := by simp
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := ξ) (f := q) hξ.injOn (by simpa [hcard])
  simpa [Lagrange.interpolate_apply, nodalPoly, mul_comm] using h.symm

/-- Linear independence of the nodal polynomials `l_0, ..., l_p`. -/
theorem nodalPoly_linearIndependent {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    LinearIndependent ℝ (nodalPoly ξ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hev := congrArg (Polynomial.evalRingHom (ξ j)) hc
  simp only [map_sum, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul,
    nodalPoly_eval hξ] at hev
  simpa using hev

/-- Mimetic edge (1-form / histopolant) polynomial `e_i` of degree `≤ p - 1` associated with
nodes `ξ : Fin (p + 1) → ℝ`, defined by Gerritsma's formula
`e_i(x) = -∑_{k=0}^i l_k'(x)`. -/
noncomputable def edgePoly {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin p) : ℝ[X] :=
  -∑ k : Fin (p + 1), if k.val ≤ i.val then (nodalPoly ξ k).derivative else 0

/-- Definitional unfolding of `FiniteElement.edgePoly`. -/
lemma edgePoly_def {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin p) :
    edgePoly ξ i = -∑ k : Fin (p + 1), if k.val ≤ i.val then (nodalPoly ξ k).derivative else 0 :=
  rfl

/-- Each edge polynomial has degree at most `p - 1` (equivalently `natDegree < p` for `p ≥ 1`). -/
theorem edgePoly_natDegree_le {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ)
    (i : Fin p) : (edgePoly ξ i).natDegree ≤ p - 1 := by
  rw [edgePoly_def, Polynomial.natDegree_neg]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
  change (if k.val ≤ i.val then (nodalPoly ξ k).derivative else 0).natDegree ≤ p - 1
  split_ifs
  · exact le_trans (Polynomial.natDegree_derivative_le _)
      (Nat.sub_le_sub_right (nodalPoly_natDegree_le hξ k) 1)
  · simp

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous (fun x : ℝ ↦ q.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

/-- Exact antiderivative evaluation of `e_i` on any interval `[a, b]`. -/
theorem edgePoly_integral_eq {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin p) (a b : ℝ) :
    ∫ x in a..b, (edgePoly ξ i).eval x =
      -(∑ k : Fin (p + 1), if k.val ≤ i.val then
        (nodalPoly ξ k).eval b - (nodalPoly ξ k).eval a else 0) := by
  have hanti : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ -(∑ k : Fin (p + 1),
        if k.val ≤ i.val then (nodalPoly ξ k).eval t else 0)) ((edgePoly ξ i).eval x) x := by
    intro x _
    have hsum : HasDerivAt (fun t ↦ ∑ k : Fin (p + 1),
        if k.val ≤ i.val then (nodalPoly ξ k).eval t else 0)
        (∑ k : Fin (p + 1), if k.val ≤ i.val then (nodalPoly ξ k).derivative.eval x else 0) x := by
      have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (p + 1))))
        (A := fun k t ↦ if k.val ≤ i.val then (nodalPoly ξ k).eval t else 0)
        (A' := fun k ↦ if k.val ≤ i.val then (nodalPoly ξ k).derivative.eval x else 0)
        (fun k _ ↦ by
          split_ifs
          · exact (nodalPoly ξ k).hasDerivAt x
          · exact hasDerivAt_const x 0)
      simpa using this
    have heval : (edgePoly ξ i).eval x =
        -(∑ k : Fin (p + 1), if k.val ≤ i.val then (nodalPoly ξ k).derivative.eval x else 0) := by
      rw [edgePoly_def, Polynomial.eval_neg, ← Polynomial.coe_evalRingHom, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [heval]
    exact hsum.neg
  have hint : IntervalIntegrable (fun x ↦ (edgePoly ξ i).eval x) MeasureTheory.volume a b :=
    (poly_eval_continuous (edgePoly ξ i)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint]
  rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Fundamental histopolation Kronecker-delta property:
`∫_{ξ_j}^{ξ_{j+1}} e_i(x) dx = δ_{ij}`. -/
@[simp] theorem edgePoly_integral {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i j : Fin p) :
    ∫ x in ξ j.castSucc..ξ j.succ, (edgePoly ξ i).eval x = if i = j then 1 else 0 := by
  rw [edgePoly_integral_eq]
  have hterm : ∀ k : Fin (p + 1),
      (if k.val ≤ i.val then (nodalPoly ξ k).eval (ξ j.succ) - (nodalPoly ξ k).eval (ξ j.castSucc)
        else 0) =
      (if k = j.succ ∧ k.val ≤ i.val then (1 : ℝ) else 0) -
      (if k = j.castSucc ∧ k.val ≤ i.val then (1 : ℝ) else 0) := by
    intro k
    rw [nodalPoly_eval hξ k j.succ, nodalPoly_eval hξ k j.castSucc]
    by_cases hle : k.val ≤ i.val
    · simp only [hle, ↓reduceIte, and_true]
    · simp [hle]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : ∑ k : Fin (p + 1), (if k = j.succ ∧ k.val ≤ i.val then (1 : ℝ) else 0) =
      if j.val + 1 ≤ i.val then 1 else 0 := by
    rw [Finset.sum_eq_single j.succ]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ k : Fin (p + 1), (if k = j.castSucc ∧ k.val ≤ i.val then (1 : ℝ) else 0) =
      if j.val ≤ i.val then 1 else 0 := by
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2]
  by_cases hij : i = j
  · subst hij
    have hlt : ¬ (i.val + 1 ≤ i.val) := by omega
    simp [hlt]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hle : j.val ≤ i.val
    · have hle1 : j.val + 1 ≤ i.val := by omega
      simp [hij, hle, hle1]
    · have hle1 : ¬ (j.val + 1 ≤ i.val) := by omega
      simp [hij, hle, hle1]

/-- Exact derivative–edge incidence identity:
`l_0' = -e_0`, `l_k' = e_{k-1} - e_k` for `0 < k < p`, and `l_p' = e_{p-1}`. -/
theorem derivative_nodalPoly_eq_edgePoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (k : Fin (p + 1)) :
    (nodalPoly ξ k).derivative =
      (if h0 : 0 < k.val then edgePoly ξ ⟨k.val - 1, by omega⟩ else 0) -
      (if hp : k.val < p then edgePoly ξ ⟨k.val, hp⟩ else 0) := by
  have hsum_deriv : ∑ m : Fin (p + 1), (nodalPoly ξ m).derivative = 0 := by
    rw [← Polynomial.derivative_sum, sum_nodalPoly hξ, Polynomial.derivative_one]
  by_cases h0 : 0 < k.val <;> by_cases hp : k.val < p
  · simp only [h0, hp, ↓reduceDIte, edgePoly_def, sub_neg_eq_add]
    rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · have hk2 : ¬ k.val ≤ k.val - 1 := by omega
      simp [hk2]
    · intro m _ hmk
      have hne : m.val ≠ k.val := fun h ↦ hmk (Fin.ext h)
      by_cases hm : m.val ≤ k.val
      · have hm' : m.val ≤ k.val - 1 := by omega
        simp [hm, hm']
      · have hm' : ¬ m.val ≤ k.val - 1 := by omega
        simp [hm, hm']
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hkp : k.val = p := by omega
    simp only [h0, hp, ↓reduceDIte, sub_zero, edgePoly_def]
    have hsum_split : (nodalPoly ξ k).derivative +
        ∑ m : Fin (p + 1), (if m.val ≤ k.val - 1 then (nodalPoly ξ m).derivative else 0) =
        ∑ m : Fin (p + 1), (nodalPoly ξ m).derivative := by
      have h1 : ∑ m : Fin (p + 1), (if m.val ≤ k.val - 1 then (nodalPoly ξ m).derivative else 0) =
          ∑ m ∈ Finset.univ.erase k, (nodalPoly ξ m).derivative := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hk_not : ¬ k.val ≤ k.val - 1 := by omega
        simp only [hk_not, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m.val ≠ k.val := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        have hle : m.val ≤ k.val - 1 := by omega
        simp [hle]
      rw [h1]
      exact Finset.add_sum_erase _ (fun m ↦ (nodalPoly ξ m).derivative) (Finset.mem_univ k)
    rw [hsum_deriv] at hsum_split
    exact eq_neg_of_add_eq_zero_left hsum_split
  · have hk0 : k.val = 0 := by omega
    simp only [h0, hp, ↓reduceDIte, zero_sub, edgePoly_def, neg_neg]
    rw [Finset.sum_eq_single k]
    · simp [hk0]
    · intro m _ hmk
      have hne : m.val ≠ 0 := by intro h; exact hmk (Fin.ext (by omega))
      have hnot : ¬ m.val ≤ 0 := by omega
      simp [hk0, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hp0 : p = 0 := by omega
    subst hp0
    simp only [h0, hp, ↓reduceDIte, sub_self]
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    simpa using hsum_deriv

/-- Linear independence of the edge (histopolant) polynomials `e_0, ..., e_{p-1}`. -/
theorem edgePoly_linearIndependent {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    LinearIndependent ℝ (edgePoly ξ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hzero : ∫ x in ξ j.castSucc..ξ j.succ, (∑ i : Fin p, c i • edgePoly ξ i).eval x = 0 := by
    rw [hc]; simp
  have hsum_eval : (fun x ↦ (∑ i : Fin p, c i • edgePoly ξ i).eval x) =
      fun x ↦ ∑ i : Fin p, c i * (edgePoly ξ i).eval x := by
    ext x
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coe_evalRingHom, Polynomial.eval_smul]
  have hint_sum : ∀ (s : Finset (Fin p)),
      ∫ x in ξ j.castSucc..ξ j.succ, (∑ i ∈ s, c i * (edgePoly ξ i).eval x) =
        ∑ i ∈ s, ∫ x in ξ j.castSucc..ξ j.succ, c i * (edgePoly ξ i).eval x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      have hcont_s : Continuous (fun x : ℝ ↦ ∑ i ∈ s, c i * (edgePoly ξ i).eval x) := by
        have heq : (fun x : ℝ ↦ ∑ i ∈ s, c i * (edgePoly ξ i).eval x) =
            fun x ↦ (∑ i ∈ s, Polynomial.C (c i) * edgePoly ξ i).eval x := by
          ext x
          rw [← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Polynomial.coe_evalRingHom]
        rw [heq]
        exact poly_eval_continuous _
      rw [intervalIntegral.integral_add
        ((poly_eval_continuous (edgePoly ξ a)).const_mul (c a) |>.intervalIntegrable _ _)
        (hcont_s.intervalIntegrable _ _), ih]
  rw [hsum_eval, hint_sum] at hzero
  simp_rw [intervalIntegral.integral_const_mul, edgePoly_integral hξ] at hzero
  simpa using hzero

/-- Formal polynomial antiderivative `Q(X) = ∑_{n} (coeff_n / (n + 1)) X^{n + 1}` with
`Q' = q` and `Q.natDegree ≤ q.natDegree + 1`. -/
private noncomputable def polyAntideriv (q : ℝ[X]) : ℝ[X] :=
  ∑ n ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff n / ((n + 1 : ℕ) : ℝ)) * Polynomial.X ^ (n + 1)

private lemma derivative_polyAntideriv (q : ℝ[X]) : (polyAntideriv q).derivative = q := by
  rw [polyAntideriv, Polynomial.derivative_sum]
  have hterm : ∀ n ∈ Finset.range (q.natDegree + 1),
      (Polynomial.C (q.coeff n / ((n + 1 : ℕ) : ℝ)) * Polynomial.X ^ (n + 1)).derivative =
      Polynomial.C (q.coeff n) * Polynomial.X ^ n := by
    intro n _
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [div_mul_cancel₀ _ hne]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow q).symm

private lemma natDegree_polyAntideriv_le (q : ℝ[X]) :
    (polyAntideriv q).natDegree ≤ q.natDegree + 1 := by
  rw [polyAntideriv]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun n hn ↦ ?_⟩
  change (Polynomial.C (q.coeff n / ((n + 1 : ℕ) : ℝ)) * Polynomial.X ^ (n + 1)).natDegree ≤
    q.natDegree + 1
  have hnle : n ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  calc (Polynomial.C (q.coeff n / ((n + 1 : ℕ) : ℝ)) * Polynomial.X ^ (n + 1)).natDegree
      ≤ (Polynomial.C (q.coeff n / ((n + 1 : ℕ) : ℝ))).natDegree +
        (Polynomial.X ^ (n + 1) : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
    _ = n + 1 := by simp
    _ ≤ q.natDegree + 1 := Nat.add_le_add_right hnle 1

/-- Histopolant polynomial reproduction: every polynomial `q` of degree `< p` is uniquely
reconstructed from its subinterval integrals `∫_{ξ_i}^{ξ_{i+1}} q`. -/
theorem edgePoly_reproduce {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ)
    (q : ℝ[X]) (hq : q.degree < (p : WithBot ℕ)) :
    ∑ i : Fin p, Polynomial.C (∫ x in ξ i.castSucc..ξ i.succ, q.eval x) * edgePoly ξ i = q := by
  let Q : ℝ[X] := polyAntideriv q
  have hQdeg : Q.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · have hQ0 : Q = 0 := by simp [Q, polyAntideriv, hq0]
      rw [hQ0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hnd : q.natDegree < p := by
        rw [Polynomial.degree_eq_natDegree hq0] at hq
        exact WithBot.coe_lt_coe.mp hq
      have hQnd : Q.natDegree ≤ p := le_trans (natDegree_polyAntideriv_le q) (by omega)
      calc Q.degree ≤ (Q.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
        _ ≤ (p : WithBot ℕ) := WithBot.coe_le_coe.mpr hQnd
        _ < ((p + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p)
  have hrep := nodalPoly_reproduce hξ Q hQdeg
  have hderiv := congrArg Polynomial.derivative hrep
  rw [derivative_polyAntideriv] at hderiv
  rw [Polynomial.derivative_sum] at hderiv
  have hterm : ∀ k : Fin (p + 1),
      (Polynomial.C (Q.eval (ξ k)) * nodalPoly ξ k).derivative =
      Polynomial.C (Q.eval (ξ k)) * (nodalPoly ξ k).derivative := by
    intro k
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  simp_rw [hterm, derivative_nodalPoly_eq_edgePoly hξ] at hderiv
  have htele : ∑ k : Fin (p + 1), Polynomial.C (Q.eval (ξ k)) *
      ((if h0 : 0 < k.val then edgePoly ξ ⟨k.val - 1, by omega⟩ else 0) -
       (if hp : k.val < p then edgePoly ξ ⟨k.val, hp⟩ else 0)) =
      ∑ i : Fin p, Polynomial.C (Q.eval (ξ i.succ) - Q.eval (ξ i.castSucc)) * edgePoly ξ i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin (p + 1), Polynomial.C (Q.eval (ξ k)) *
        (if h0 : 0 < k.val then edgePoly ξ ⟨k.val - 1, by omega⟩ else 0) =
        ∑ i : Fin p, Polynomial.C (Q.eval (ξ i.succ)) * edgePoly ξ i := by
      rw [Fin.sum_univ_succ]
      simp
    have h2 : ∑ k : Fin (p + 1), Polynomial.C (Q.eval (ξ k)) *
        (if hp : k.val < p then edgePoly ξ ⟨k.val, hp⟩ else 0) =
        ∑ i : Fin p, Polynomial.C (Q.eval (ξ i.castSucc)) * edgePoly ξ i := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, sub_mul]
  rw [htele] at hderiv
  have hftc : ∀ i : Fin p,
      ∫ x in ξ i.castSucc..ξ i.succ, q.eval x = Q.eval (ξ i.succ) - Q.eval (ξ i.castSucc) := by
    intro i
    have hd : ∀ x ∈ Set.uIcc (ξ i.castSucc) (ξ i.succ),
        HasDerivAt (fun t ↦ Q.eval t) (q.eval x) x := by
      intro x _
      simpa [Q, derivative_polyAntideriv] using Q.hasDerivAt x
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((poly_eval_continuous q).intervalIntegrable _ _)
  simp_rw [hftc]
  exact hderiv

/-- Weighted partition of unity for edge polynomials:
`∑_{i=0}^{p-1} (ξ_{i+1} - ξ_i) e_i = 1` for every `p ≥ 1`. -/
theorem sum_edgePoly {p : ℕ} (hp : 1 ≤ p) {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    ∑ i : Fin p, Polynomial.C (ξ i.succ - ξ i.castSucc) * edgePoly ξ i = 1 := by
  have hdeg : (1 : ℝ[X]).degree < (p : WithBot ℕ) := by
    rw [Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr hp
  have h := edgePoly_reproduce hξ 1 hdeg
  simpa [intervalIntegral.integral_const] using h

/-! ### 1D Discrete Coboundary Incidence Matrix -/

/-- The `p × (p + 1)` 1D mimetic coboundary (topological incidence) matrix `E^{(1,0)}`:
`(E^{(1,0)})_{i, j} = 1` if `j = i + 1`, `-1` if `j = i`, and `0` otherwise. -/
def incidence1D (p : ℕ) : Matrix (Fin p) (Fin (p + 1)) ℝ :=
  fun i j ↦ if j = i.succ then 1 else if j = i.castSucc then -1 else 0

/-- Definitional unfolding of `FiniteElement.incidence1D`. -/
lemma incidence1D_def (p : ℕ) :
    incidence1D p = fun i j ↦ if j = i.succ then 1 else if j = i.castSucc then -1 else 0 := rfl

/-- Entrywise formula for `FiniteElement.incidence1D`. -/
@[simp, grind =] lemma incidence1D_apply (p : ℕ) (i : Fin p) (j : Fin (p + 1)) :
    incidence1D p i j = if j = i.succ then 1 else if j = i.castSucc then -1 else 0 := rfl

/-- Matrix-vector action of the 1D incidence matrix is forward differencing:
`(E^{(1,0)} α)_i = α_{i+1} - α_i`. -/
@[simp, grind =] theorem incidence1D_mulVec (p : ℕ) (α : Fin (p + 1) → ℝ) (i : Fin p) :
    (incidence1D p).mulVec α i = α i.succ - α i.castSucc := by
  rw [Matrix.mulVec, dotProduct]
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hterm : ∀ j : Fin (p + 1),
      incidence1D p i j * α j =
        (if j = i.succ then α j else 0) - (if j = i.castSucc then α j else 0) := by
    intro j
    by_cases h1 : j = i.succ
    · subst h1; simp [incidence1D_apply, hne]
    · by_cases h2 : j = i.castSucc
      · subst h2; simp [incidence1D_apply, h1]
      · simp [incidence1D_apply, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Constant vectors lie in the kernel of `E^{(1,0)}`. -/
theorem incidence1D_mulVec_const (p : ℕ) (c : ℝ) :
    (incidence1D p).mulVec (fun _ ↦ c) = 0 := by
  ext i
  simp

/-- Exact kernel characterization of `E^{(1,0)}`: `E^{(1,0)} α = 0` iff `α` is constant. -/
theorem incidence1D_mulVec_eq_zero_iff (p : ℕ) (α : Fin (p + 1) → ℝ) :
    (incidence1D p).mulVec α = 0 ↔ ∀ j : Fin (p + 1), α j = α 0 := by
  constructor
  · intro h j
    have hstep : ∀ k : Fin p, α k.succ = α k.castSucc := by
      intro k
      have hk := congrFun h k
      simp only [incidence1D_mulVec, Pi.zero_apply] at hk
      linarith
    obtain ⟨n, hn⟩ := j
    induction n with
    | zero => rfl
    | succ n ih =>
      have hk : n < p := Nat.lt_of_succ_lt_succ hn
      have h1 := hstep ⟨n, hk⟩
      have h2 := ih (Nat.lt_trans (Nat.lt_succ_self n) hn)
      simpa using h1.trans h2
  · intro h
    ext i
    simp [h i.succ, h i.castSucc]

/-- Surjectivity of `E^{(1,0)}`: every `β : Fin p → ℝ` has a discrete antiderivative
`α : Fin (p + 1) → ℝ` with `E^{(1,0)} α = β` and `α 0 = 0`. -/
theorem incidence1D_mulVec_surjective (p : ℕ) :
    Function.Surjective (incidence1D p).mulVec := by
  intro β
  refine ⟨fun j ↦ ∑ i : Fin p, if i.val < j.val then β i else 0, ?_⟩
  ext k
  simp only [incidence1D_mulVec, Fin.val_succ, Fin.val_castSucc]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    by_cases h : i.val < k.val
    · have h' : i.val < k.val + 1 := Nat.lt_succ_of_lt h
      simp [h, h']
    · have h' : ¬ i.val < k.val + 1 := by omega
      simp [h, h']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact discrete-to-continuous differentiation identity for 1D mimetic spectral elements:
`d/dx (∑_j α_j l_j(x)) = ∑_i (E^{(1,0)} α)_i e_i(x)`. -/
theorem derivative_nodal_expansion {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ)
    (α : Fin (p + 1) → ℝ) :
    (∑ j : Fin (p + 1), Polynomial.C (α j) * nodalPoly ξ j).derivative =
      ∑ i : Fin p, Polynomial.C ((incidence1D p).mulVec α i) * edgePoly ξ i := by
  rw [Polynomial.derivative_sum]
  have hterm : ∀ k : Fin (p + 1),
      (Polynomial.C (α k) * nodalPoly ξ k).derivative =
      Polynomial.C (α k) * (nodalPoly ξ k).derivative := by
    intro k
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  simp_rw [hterm, derivative_nodalPoly_eq_edgePoly hξ, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin (p + 1), Polynomial.C (α k) *
      (if h0 : 0 < k.val then edgePoly ξ ⟨k.val - 1, by omega⟩ else 0) =
      ∑ i : Fin p, Polynomial.C (α i.succ) * edgePoly ξ i := by
    rw [Fin.sum_univ_succ]; simp
  have h2 : ∑ k : Fin (p + 1), Polynomial.C (α k) *
      (if hp : k.val < p then edgePoly ξ ⟨k.val, hp⟩ else 0) =
      ∑ i : Fin p, Polynomial.C (α i.castSucc) * edgePoly ξ i := by
    rw [Fin.sum_univ_castSucc]; simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [incidence1D_mulVec, map_sub, sub_mul]

/-! ### Low-Order Explicit Witnesses -/

/-- Explicit degree-1 witness on symmetric GLL nodes `[-1, 1]`: the unique edge basis polynomial
is the constant `1 / 2`, matching `∫_{-1}^1 (1 / 2) dx = 1`. -/
theorem symmGLLNodes_one_edgePoly :
    edgePoly (symmGLLNodes 1) 0 = Polynomial.C (1 / 2 : ℝ) := by
  have h1 := sum_edgePoly (p := 1) le_rfl (injective_symmGLLNodes 1)
  rw [Fin.sum_univ_one] at h1
  have h0 : symmGLLNodes 1 (0 : Fin 1).castSucc = -1 := symmGLLNodes_zero 1
  have hlast : symmGLLNodes 1 (0 : Fin 1).succ = 1 := symmGLLNodes_last (p := 1) le_rfl
  rw [hlast, h0] at h1
  have h2 : Polynomial.C (2 : ℝ) * edgePoly (symmGLLNodes 1) 0 = 1 := by
    have hsub : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    rwa [hsub] at h1
  calc edgePoly (symmGLLNodes 1) 0
      = Polynomial.C (1 / 2 : ℝ) * (Polynomial.C (2 : ℝ) * edgePoly (symmGLLNodes 1) 0) := by
        rw [← mul_assoc, ← map_mul]
        norm_num
    _ = Polynomial.C (1 / 2 : ℝ) := by rw [h2, mul_one]

/-- Non-vacuity degree-2 off-diagonal histopolation witness on `symmGLLNodes 2`:
`∫_{ξ_1}^{ξ_2} e_0(x) dx = 0` while `∫_{ξ_0}^{ξ_1} e_0(x) dx = 1`. -/
theorem edgePoly_integral_offdiag_witness :
    (∫ x in symmGLLNodes 2 0..symmGLLNodes 2 1, (edgePoly (symmGLLNodes 2) 0).eval x) = 1 ∧
    (∫ x in symmGLLNodes 2 1..symmGLLNodes 2 2, (edgePoly (symmGLLNodes 2) 0).eval x) = 0 := by
  have hinj := injective_symmGLLNodes 2
  have h0 := edgePoly_integral hinj (0 : Fin 2) (0 : Fin 2)
  have h1 := edgePoly_integral hinj (0 : Fin 2) (1 : Fin 2)
  exact ⟨by simpa using h0, by simpa using h1⟩

end Bases

end FiniteElement
