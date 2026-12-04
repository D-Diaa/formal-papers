module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.Height.NumberField

/-!
# Bombieri–Pila Determinant Method on $C^r$-Bounded Unit Cubes

Paper-independent proof, from standard Lean axioms, of the Bombieri–Pila generalized Vandermonde
interpolation determinant bound and the resulting algebraic hypersurface covering theorem for
rational points of bounded Weil height on $C^r$-bounded unit-cube parameterizations
`PaperLib.Real.IsSmoothBoundedParam`.

## Main definitions

- `PaperLib.Real.monomialSet`: the finite set of multi-indices $\alpha \in \mathbb{N}^n$ of total
  degree at most $d$.
- `PaperLib.Real.evalMonomial`: monomial evaluation $\prod_{i} x_i^{\alpha_i}$ on `Fin n → ℝ`.

## Main results

- `PaperLib.Real.card_monomialSet`, `PaperLib.Real.card_monomialSet_ge`,
  `PaperLib.Real.card_monomialSet_le`: exact binomial cardinality $\binom{n + d}{n}$ and
  elementary lower and upper bounds.
- `PaperLib.Real.exists_taylor_poly_approx`: multivariate Taylor polynomial approximation on
  `PaperLib.Real.posUnitCube m` with uniform coefficient and remainder bounds.
- `PaperLib.Real.bombieriPila_det_le`: Bombieri–Pila generalized Vandermonde determinant bound on
  $C^r$-bounded scalar functions over a $\delta$-ball inside `PaperLib.Real.posUnitCube m`.
- `PaperLib.Real.contDiffOn_evalMonomial_comp`,
  `PaperLib.Real.norm_iteratedFDeriv_evalMonomial_comp_le`: $C^r$ regularity and uniform iterated
  Fréchet derivative bounds for monomials composed with a $C^r$-bounded parameterization.
- `PaperLib.Real.abs_det_monomial_ge_of_rationalPoints`: arithmetic height lower bound for nonzero
  monomial evaluation determinants on rational points of Weil height at most $T$.
- `PaperLib.Real.exists_hypersurface_cover_rationalPoints`: Bombieri–Pila algebraic hypersurface
  covering theorem for `Real.rationalPoints (φ '' posUnitCube m) T` when $m < n$.

## References

- E. Bombieri and J. Pila, *The number of integral points on arcs and ovals*, Duke Math. J. 59
  (1989), no. 2, 337–357.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
-/

public section

open Finset Real Set

namespace PaperLib.Real

/-! ### Multi-Index Sets and Monomial Evaluation -/

/-- The finite set of multi-indices $\alpha : \mathrm{Fin}\, n \to \mathbb{N}$ of total degree
$\sum_{i} \alpha(i) \le d$. -/
def monomialSet (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun α ↦ ∑ i : Fin n, α i ≤ d

/-- Explicit filter definition of `PaperLib.Real.monomialSet`. -/
theorem monomialSet_def (n d : ℕ) :
    monomialSet n d =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
        fun α ↦ ∑ i : Fin n, α i ≤ d := by
  rfl

/-- Membership characterization for `PaperLib.Real.monomialSet`. -/
@[simp, grind =]
theorem mem_monomialSet_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialSet n d ↔ ∑ i : Fin n, α i ≤ d := by
  simp only [monomialSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_range_choose_add (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (n + k).choose n = (n + 1 + d).choose (n + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
    have h2 : n + (d + 1) = n + 1 + d := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- The number of $n$-variable monomials of total degree at most $d$ is $\binom{n + d}{n}$. -/
theorem card_monomialSet (n d : ℕ) : (monomialSet n d).card = (n + d).choose n := by
  induction n generalizing d with
  | zero =>
    have hsub : monomialSet 0 d = {fun i : Fin 0 ↦ Fin.elim0 i} := by
      ext α
      simp [funext_iff]
    rw [hsub, Finset.card_singleton]
    simp
  | succ n ih =>
    let f : (Fin (n + 1) → ℕ) → ℕ := fun α ↦ α 0
    have hmaps : ∀ α ∈ monomialSet (n + 1) d, f α ∈ Finset.range (d + 1) := by
      intro α hα
      rw [Finset.mem_range]
      have h0 : α 0 ≤ ∑ i : Fin (n + 1), α i :=
        Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      have hsum := mem_monomialSet_iff.mp hα
      dsimp only [f]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ k ∈ Finset.range (d + 1),
        ((monomialSet (n + 1) d).filter fun α ↦ f α = k).card = (monomialSet n (d - k)).card := by
      intro k hk
      rw [Finset.mem_range] at hk
      refine Finset.card_bij (fun α _ ↦ fun i : Fin n ↦ α i.succ) ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, mem_monomialSet_iff, f] at hα ⊢
        rw [Fin.sum_univ_succ, hα.2] at hα
        omega
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [Finset.mem_filter, f] at hα₁ hα₂
        ext i
        refine Fin.cases ?_ ?_ i
        · exact hα₁.2.trans hα₂.2.symm
        · intro j
          exact congrFun heq j
      · intro β hβ
        refine ⟨Fin.cons k β, ?_, by ext j; simp⟩
        simp only [Finset.mem_filter, mem_monomialSet_iff, f, Fin.cons_zero]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hβ' := mem_monomialSet_iff.mp hβ
        exact ⟨by omega, trivial⟩
    rw [Finset.sum_congr rfl hfiber]
    simp_rw [ih]
    have hrev : ∑ k ∈ Finset.range (d + 1), (n + (d - k)).choose n =
        ∑ k ∈ Finset.range (d + 1), (n + k).choose n := by
      refine Finset.sum_bij (fun k _ ↦ d - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hrev, sum_range_choose_add]

/-- Lower bound $d^n \le n! \cdot |\mathrm{monomialSet}\, n\, d|$. -/
theorem card_monomialSet_ge (n d : ℕ) : d ^ n ≤ n.factorial * (monomialSet n d).card := by
  rw [card_monomialSet, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range]
  calc
    d ^ n = ∏ _ ∈ Finset.range n, d := by simp
    _ ≤ ∏ i ∈ Finset.range n, (n + d - i) :=
      Finset.prod_le_prod fun i hi ↦ by rw [Finset.mem_range] at hi; omega

/-- Upper bound $|\mathrm{monomialSet}\, m\, (r - 1)| \le r^m$ for $r \ge 1$. -/
theorem card_monomialSet_le (m r : ℕ) (hr : 1 ≤ r) : (monomialSet m (r - 1)).card ≤ r ^ m := by
  have hsub : monomialSet m (r - 1) ⊆ Fintype.piFinset fun _ : Fin m ↦ Finset.range r := by
    intro α hα
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi : α i ≤ ∑ j : Fin m, α j :=
      Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hsum := mem_monomialSet_iff.mp hα
    omega
  calc
    (monomialSet m (r - 1)).card
        ≤ (Fintype.piFinset fun _ : Fin m ↦ Finset.range r).card := Finset.card_le_card hsub
    _ = ∏ _ : Fin m, (Finset.range r).card := Fintype.card_piFinset _
    _ = r ^ m := by simp

/-- Evaluation of the monomial $x^\alpha = \prod_{i} x_i^{\alpha_i}$ at $x \in \mathbb{R}^n$. -/
def evalMonomial {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

/-- Evaluation formula for `PaperLib.Real.evalMonomial`. -/
@[grind =]
theorem evalMonomial_eq {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) :
    evalMonomial α x = ∏ i : Fin n, (x i) ^ (α i) := by
  rfl

private lemma abs_evalMonomial_le_one {n : ℕ} (α : Fin n → ℕ) {x : Fin n → ℝ}
    (hx : ‖x‖ ≤ 1) : |evalMonomial α x| ≤ 1 := by
  rw [evalMonomial_eq, Finset.abs_prod]
  calc
    ∏ i : Fin n, |x i ^ α i| ≤ ∏ _ : Fin n, (1 : ℝ) := by
      gcongr with i _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx)
    _ = 1 := by simp

/-! ### Multivariate Taylor Polynomial Approximation on `(0, 1)^m` -/

private def freqMultiIdx {m j : ℕ} (σ : Fin j → Fin m) : Fin m → ℕ :=
  fun k ↦ (Finset.univ.filter fun p : Fin j ↦ σ p = k).card

private lemma sum_freqMultiIdx {m j : ℕ} (σ : Fin j → Fin m) :
    ∑ k : Fin m, freqMultiIdx σ k = j := by
  have h := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [freqMultiIdx] using h.symm

private lemma prod_comp_eq_evalMonomial_freqMultiIdx {m j : ℕ} (σ : Fin j → Fin m)
    (v : Fin m → ℝ) :
    ∏ p : Fin j, v (σ p) = evalMonomial (freqMultiIdx σ) v := by
  rw [evalMonomial_eq]
  have h := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := σ)
    (fun _ _ ↦ Finset.mem_univ _) (f := fun p ↦ v (σ p))
  rw [← h]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hcongr : ∏ p ∈ Finset.univ.filter (fun p : Fin j ↦ σ p = k), v (σ p) =
      ∏ _ ∈ Finset.univ.filter (fun p : Fin j ↦ σ p = k), v k :=
    Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.prod_const]
  rfl

private lemma multilinear_apply_diag_eq_sum {m j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin m → ℝ)) ℝ) (v : Fin m → ℝ) :
    A (fun _ : Fin j ↦ v) =
      ∑ σ : Fin j → Fin m,
        evalMonomial (freqMultiIdx σ) v * A (fun p ↦ Pi.single (σ p) (1 : ℝ)) := by
  have hv : v = ∑ k : Fin m, v k • Pi.single k (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : A (fun _ : Fin j ↦ v) =
      A.toMultilinearMap (fun _ : Fin j ↦ ∑ k ∈ (Finset.univ : Finset (Fin m)),
        v k • Pi.single k (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rfl
  rw [h1, MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin j ↦ (Finset.univ : Finset (Fin m))) = Finset.univ := by
    ext σ; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsmul := A.toMultilinearMap.map_smul_univ (fun p ↦ v (σ p))
    (fun p ↦ Pi.single (σ p) (1 : ℝ))
  simpa [prod_comp_eq_evalMonomial_freqMultiIdx] using hsmul

private lemma iteratedDeriv_comp_line {m r : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : ContDiffOn ℝ (r : WithTop ℕ∞) g (posUnitCube m)) {t₀ t : Fin m → ℝ}
    (ht₀ : t₀ ∈ posUnitCube m) (ht : t ∈ posUnitCube m) {j : ℕ} (hj : j ≤ r)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin j (fun u : ℝ ↦ g (t₀ + u • (t - t₀))) (Set.Icc 0 1) s =
      iteratedFDeriv ℝ j g (t₀ + s • (t - t₀)) (fun _ ↦ t - t₀) := by
  let v : Fin m → ℝ := t - t₀
  let L : ℝ →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  let gShift : (Fin m → ℝ) → ℝ := fun y ↦ g (t₀ + y)
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, t₀ + u • v ∈ posUnitCube m := by
    intro u hu
    have hcomb : t₀ + u • v = (1 - u) • t₀ + u • t := by
      ext k; simp [v]; ring
    rw [hcomb]
    exact convex_posUnitCube m ht₀ ht (by linarith [hu.2]) hu.1 (by ring)
  have hopen_cube : IsOpen (posUnitCube m) := isOpen_posUnitCube m
  have hopen_shift : IsOpen ((fun y ↦ t₀ + y) ⁻¹' posUnitCube m) :=
    hopen_cube.preimage (continuous_const.add continuous_id)
  have hgShift_cd : ContDiffOn ℝ (r : WithTop ℕ∞) gShift ((fun y ↦ t₀ + y) ⁻¹' posUnitCube m) :=
    hg.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy ↦ hy)
  have hLs_mem : L s ∈ (fun y ↦ t₀ + y) ⁻¹' posUnitCube m := by
    simpa [L, v] using hseg s hs
  have hgShift_at : ContDiffAt ℝ (j : WithTop ℕ∞) gShift (L s) :=
    (hgShift_cd.of_le (by exact_mod_cast hj)).contDiffAt (hopen_shift.mem_nhds hLs_mem)
  have hcomp_at : ContDiffAt ℝ (j : WithTop ℕ∞) (gShift ∘ L) s :=
    hgShift_at.comp s L.contDiff.contDiffAt
  have hfun_eq : (fun u : ℝ ↦ g (t₀ + u • v)) = gShift ∘ L := by
    ext u; simp [gShift, L]
  rw [hfun_eq, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcomp_at hs,
    iteratedDeriv_eq_iteratedFDeriv]
  have hLcomp :
      iteratedFDeriv ℝ j (gShift ∘ L) s =
        (iteratedFDeriv ℝ j gShift (L s)).compContinuousLinearMap (fun _ ↦ L) := by
    have hopen_pre : IsOpen (L ⁻¹' ((fun y ↦ t₀ + y) ⁻¹' posUnitCube m)) :=
      hopen_shift.preimage L.continuous
    have hwithin := L.iteratedFDerivWithin_comp_right hgShift_cd hopen_shift.uniqueDiffOn
      hopen_pre.uniqueDiffOn hLs_mem (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_of_isOpen j hopen_pre hLs_mem,
      iteratedFDerivWithin_of_isOpen j hopen_shift hLs_mem] at hwithin
    exact hwithin
  rw [hLcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hadd : iteratedFDeriv ℝ j gShift (L s) = iteratedFDeriv ℝ j g (t₀ + L s) :=
    iteratedFDeriv_comp_add_left j t₀ (L s)
  rw [hadd]
  have hL1 : L 1 = v := by simp [L]
  have hLs : L s = s • v := by simp [L]
  simp [hL1, hLs, v]

/-- **Multivariate Taylor approximation on `(0, 1)^m`.**
For any $r \ge 1$, any $C^r$ scalar function $g$ on `PaperLib.Real.posUnitCube m` whose iterated
Fréchet derivatives of orders $0 \le j \le r$ are uniformly bounded by $M \ge 0$, and any basepoint
$t_0 \in (0, 1)^m$, there exist coefficients $c_\beta$ ($\beta \in \mathrm{monomialSet}\, m\,
(r - 1)$) independent of $t$ and $\delta$, bounded in absolute value by $(m + 1)^r M$, such that
for every $\delta \in (0, 1]$ and every $t \in (0, 1)^m$ with $\|t - t_0\| \le \delta$,
\[
  \Bigl|g(t) - \sum_{\beta \in \mathrm{monomialSet}\, m\, (r - 1)}
    c_\beta \, (t - t_0)^\beta\Bigr| \le M \delta^r.
\] -/
theorem exists_taylor_poly_approx {m r : ℕ} (hr : 1 ≤ r) {g : (Fin m → ℝ) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hg_cd : ContDiffOn ℝ (r : WithTop ℕ∞) g (posUnitCube m))
    (hg_bd : ∀ j ≤ r, ∀ x ∈ posUnitCube m, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    {t₀ : Fin m → ℝ} (ht₀ : t₀ ∈ posUnitCube m) :
    ∃ c : (Fin m → ℕ) → ℝ,
      (∀ β ∈ monomialSet m (r - 1), |c β| ≤ ((m + 1 : ℝ) ^ r) * M) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ t ∈ posUnitCube m, ‖t - t₀‖ ≤ δ →
        |g t - ∑ β ∈ monomialSet m (r - 1), c β * evalMonomial β (t - t₀)| ≤ M * δ ^ r := by
  let coeff : (Fin m → ℕ) → ℝ := fun β ↦
    let j := ∑ k : Fin m, β k
    ((j.factorial : ℝ)⁻¹) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β),
        iteratedFDeriv ℝ j g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))
  refine ⟨coeff, ?_, ?_⟩
  · intro β hβ
    set j : ℕ := ∑ k : Fin m, β k
    have hj : j ≤ r := by
      have := mem_monomialSet_iff.mp hβ
      omega
    have hterm : ∀ σ : Fin j → Fin m,
        |iteratedFDeriv ℝ j g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))| ≤ M := by
      intro σ
      calc
        |iteratedFDeriv ℝ j g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))|
            = ‖iteratedFDeriv ℝ j g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))‖ := rfl
        _ ≤ ‖iteratedFDeriv ℝ j g t₀‖ * ∏ p : Fin j, ‖Pi.single (M := fun _ : Fin m ↦ ℝ)
              (σ p) (1 : ℝ)‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * ∏ _ : Fin j, (1 : ℝ) := by
              gcongr
              · exact hg_bd j hj t₀ ht₀
              · rw [Pi.norm_single]
                simp
        _ = M := by simp
    have hcard : ((Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β)).card : ℝ) ≤
        (m + 1 : ℝ) ^ r := by
      have h1 : (Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β)).card ≤
          Fintype.card (Fin j → Fin m) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      have h2 : (m : ℝ) ^ j ≤ (m + 1 : ℝ) ^ j := by
        gcongr; linarith
      have h3 : (m + 1 : ℝ) ^ j ≤ (m + 1 : ℝ) ^ r :=
        pow_le_pow_right₀ (by linarith) hj
      exact (Nat.cast_le.mpr h1).trans (by exact_mod_cast h2.trans h3)
    have hfac : ((j.factorial : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
    calc
      |coeff β|
          = (j.factorial : ℝ)⁻¹ *
              |∑ σ ∈ Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β),
                iteratedFDeriv ℝ j g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))| := by
            simp only [coeff, j, abs_mul, abs_inv, Nat.abs_cast]
      _ ≤ 1 * ∑ σ ∈ Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β),
            |iteratedFDeriv ℝ j g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β), M := by
            rw [one_mul]
            exact Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = ((Finset.univ.filter (fun σ : Fin j → Fin m ↦ freqMultiIdx σ = β)).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m + 1 : ℝ) ^ r * M := by gcongr
  · intro δ hδ _ t ht hdist
    let r' : ℕ := r - 1
    have hr' : r' + 1 = r := Nat.sub_add_cancel hr
    let h : ℝ → ℝ := fun u ↦ g (t₀ + u • (t - t₀))
    have hseg : Set.MapsTo (fun u : ℝ ↦ t₀ + u • (t - t₀)) (Set.Icc (0 : ℝ) 1) (posUnitCube m) := by
      intro u hu
      dsimp only
      have hcomb : t₀ + u • (t - t₀) = (1 - u) • t₀ + u • t := by
        ext k; simp; ring
      rw [hcomb]
      exact convex_posUnitCube m ht₀ ht (by linarith [hu.2]) hu.1 (by ring)
    have hh_cd : ContDiffOn ℝ ((r' + 1 : ℕ) : WithTop ℕ∞) h (Set.Icc (0 : ℝ) 1) := by
      rw [hr']
      exact hg_cd.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn) hseg
    have hrem_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (r' + 1) h (Set.Icc 0 1) y‖ ≤ M * δ ^ r := by
      intro y hy
      rw [iteratedDeriv_comp_line hg_cd ht₀ ht (by omega) hy, hr']
      calc
        ‖iteratedFDeriv ℝ r g (t₀ + y • (t - t₀)) (fun _ ↦ t - t₀)‖
            ≤ ‖iteratedFDeriv ℝ r g (t₀ + y • (t - t₀))‖ * ∏ _ : Fin r, ‖t - t₀‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * ∏ _ : Fin r, δ := by
              gcongr
              exact hg_bd r le_rfl _ (hseg hy)
        _ = M * δ ^ r := by simp
    have htaylor := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := 1) (x := 1) (n := r')
      (C := M * δ ^ r) hh_cd (Set.right_mem_Icc.mpr zero_le_one) hrem_bd
    have htaylor_eval :
        taylorWithinEval h r' (Set.Icc 0 1) 0 1 =
          ∑ β ∈ monomialSet m (r - 1), coeff β * evalMonomial β (t - t₀) := by
      rw [taylor_within_apply]
      simp only [sub_zero, one_pow, mul_one, smul_eq_mul, hr']
      have hterm_eq : ∀ j ∈ Finset.range r,
          (j.factorial : ℝ)⁻¹ * iteratedDerivWithin j h (Set.Icc 0 1) 0 =
            ∑ β ∈ (monomialSet m (r - 1)).filter (fun β ↦ ∑ k : Fin m, β k = j),
              coeff β * evalMonomial β (t - t₀) := by
        intro j hj
        have hj_lt : j < r := Finset.mem_range.mp hj
        rw [iteratedDeriv_comp_line hg_cd ht₀ ht (le_of_lt hj_lt)
          (Set.left_mem_Icc.mpr zero_le_one)]
        simp only [zero_smul, add_zero]
        rw [multilinear_apply_diag_eq_sum]
        have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin j → Fin m)),
            freqMultiIdx σ ∈ (monomialSet m (r - 1)).filter (fun β ↦ ∑ k : Fin m, β k = j) := by
          intro σ _
          simp only [Finset.mem_filter, mem_monomialSet_iff, sum_freqMultiIdx]
          exact ⟨by omega, trivial⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβ_sum : ∑ k : Fin m, β k = j := (Finset.mem_filter.mp hβ).2
        subst hβ_sum
        have hpull :
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin (∑ k : Fin m, β k) → Fin m ↦
              freqMultiIdx σ = β),
              evalMonomial (freqMultiIdx σ) (t - t₀) *
                iteratedFDeriv ℝ (∑ k : Fin m, β k) g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ)) =
            (∑ σ ∈ Finset.univ.filter (fun σ : Fin (∑ k : Fin m, β k) → Fin m ↦
              freqMultiIdx σ = β),
              iteratedFDeriv ℝ (∑ k : Fin m, β k) g t₀ (fun p ↦ Pi.single (σ p) (1 : ℝ))) *
              evalMonomial β (t - t₀) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [(Finset.mem_filter.mp hσ).2, mul_comm]
        rw [hpull]
        simp only [coeff, mul_assoc]
      rw [Finset.sum_congr rfl hterm_eq]
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := monomialSet m (r - 1)) (t := Finset.range r)
        (g := fun β : Fin m → ℕ ↦ ∑ k : Fin m, β k)
        (fun β hβ ↦ Finset.mem_range.mpr (by have := mem_monomialSet_iff.mp hβ; omega))
        (fun β ↦ coeff β * evalMonomial β (t - t₀))
      exact hpart
    have hh1 : h 1 = g t := by simp [h]
    rw [hh1, htaylor_eval] at htaylor
    have hfac_ge : (1 : ℝ) ≤ (r'.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos r'
    have hnum_nonneg : 0 ≤ M * δ ^ r := by positivity
    calc
      |g t - ∑ β ∈ monomialSet m (r - 1), coeff β * evalMonomial β (t - t₀)|
          = ‖g t - ∑ β ∈ monomialSet m (r - 1), coeff β * evalMonomial β (t - t₀)‖ := rfl
      _ ≤ M * δ ^ r * (1 - 0) ^ (r' + 1) / (r'.factorial : ℝ) := htaylor
      _ = M * δ ^ r / (r'.factorial : ℝ) := by simp
      _ ≤ M * δ ^ r := div_le_self hnum_nonneg hfac_ge

/-! ### Bombieri–Pila Generalized Vandermonde Determinant Bound -/

private lemma abs_det_le_factorial_mul_prod {μ : ℕ} (A : Matrix (Fin μ) (Fin μ) ℝ)
    (b : Fin μ → ℝ) (hA : ∀ a i, |A a i| ≤ b a) :
    |A.det| ≤ (μ.factorial : ℝ) * ∏ a : Fin μ, b a := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin μ), Equiv.Perm.sign σ • ∏ a : Fin μ, A (σ a) a|
        ≤ ∑ σ : Equiv.Perm (Fin μ), |Equiv.Perm.sign σ • ∏ a : Fin μ, A (σ a) a| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin μ), ∏ a : Fin μ, b a := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
          calc
            ∏ a : Fin μ, |A (σ a) a|
                ≤ ∏ a : Fin μ, b (σ a) := by
                  gcongr with a _
                  exact hA (σ a) a
            _ = ∏ a : Fin μ, b a :=
                  Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
    _ = (μ.factorial : ℝ) * ∏ a : Fin μ, b a := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Bombieri–Pila generalized Vandermonde determinant bound.**
Given $r \ge 1$, $\mu \ge 1$, $L := |\mathrm{monomialSet}\, m\, (r - 1)| \le \mu$, and $\mu$
scalar functions $\psi_a$ that are $C^r$ on $(0, 1)^m$ with iterated Fréchet derivatives up to
order $r$ bounded by $M \ge 1$, there exists $C > 0$ depending only on $m, r, \mu, M$ such that
for every $t_0 \in (0, 1)^m$, every $\delta \in (0, 1]$, and every $\mu$-tuple
$t_i \in (0, 1)^m$ with $\|t_i - t_0\| \le \delta$,
\[
  \bigl|\det\bigl(\psi_a(t_i)\bigr)_{i, a}\bigr| \le C \, \delta^{r (\mu - L)}.
\] -/
theorem bombieriPila_det_le {m r μ : ℕ} (hr : 1 ≤ r) (hL : (monomialSet m (r - 1)).card ≤ μ)
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : Fin μ → (Fin m → ℝ) → ℝ),
        (∀ a, ContDiffOn ℝ (r : WithTop ℕ∞) (ψ a) (posUnitCube m)) →
        (∀ a, ∀ j ≤ r, ∀ x ∈ posUnitCube m, ‖iteratedFDeriv ℝ j (ψ a) x‖ ≤ M) →
        ∀ {t₀ : Fin m → ℝ}, t₀ ∈ posUnitCube m →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ (t : Fin μ → (Fin m → ℝ)),
          (∀ i, t i ∈ posUnitCube m ∧ ‖t i - t₀‖ ≤ δ) →
          |(Matrix.of fun i a ↦ ψ a (t i)).det| ≤
            C * δ ^ (r * (μ - (monomialSet m (r - 1)).card)) := by
  let L : ℕ := (monomialSet m (r - 1)).card
  let B : ℝ := ((m + 1 : ℝ) ^ r) * M
  have hB_ge_M : M ≤ B := by
    have h1 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ r := one_le_pow₀ (by linarith)
    nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le (by linarith) hB_ge_M
  let C : ℝ := (((L + 1 : ℕ) ^ μ : ℕ) : ℝ) * (μ.factorial : ℝ) * B ^ μ
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < (((L + 1 : ℕ) ^ μ : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < (μ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos μ
    positivity
  refine ⟨C, hC_pos, fun ψ hψ_cd hψ_bd t₀ ht₀ δ hδ_pos hδ_le t ht ↦ ?_⟩
  have hex : ∀ a : Fin μ, ∃ c : (Fin m → ℕ) → ℝ,
      (∀ β ∈ monomialSet m (r - 1), |c β| ≤ B) ∧
      ∀ s ∈ posUnitCube m, ‖s - t₀‖ ≤ δ →
        |ψ a s - ∑ β ∈ monomialSet m (r - 1), c β * evalMonomial β (s - t₀)| ≤ M * δ ^ r := by
    intro a
    obtain ⟨c, hc_bd, hc_rem⟩ :=
      exists_taylor_poly_approx hr (by linarith) (hψ_cd a) (hψ_bd a) ht₀
    exact ⟨c, hc_bd, fun s hs hds ↦ hc_rem hδ_pos hδ_le s hs hds⟩
  choose c hc_bd hc_rem using hex
  let Idx := Option {β : Fin m → ℕ // β ∈ monomialSet m (r - 1)}
  let v : {β : Fin m → ℕ // β ∈ monomialSet m (r - 1)} → (Fin μ → ℝ) :=
    fun β i ↦ evalMonomial β.1 (t i - t₀)
  let rem : Fin μ → (Fin μ → ℝ) := fun a i ↦
    ψ a (t i) - ∑ β ∈ monomialSet m (r - 1), c a β * evalMonomial β (t i - t₀)
  let w : Fin μ → Idx → (Fin μ → ℝ) := fun a o ↦
    match o with
    | some β => c a β.1 • v β
    | none => rem a
  have hrow_eq : ∀ a : Fin μ,
      (Matrix.of fun i a ↦ ψ a (t i)).transpose a = ∑ o : Idx, w a o := by
    intro a
    ext i
    dsimp only [Idx]
    rw [Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply, Fintype.sum_option]
    simp only [w, Pi.smul_apply, smul_eq_mul, v, rem]
    rw [Finset.sum_coe_sort (monomialSet m (r - 1))
      (fun β ↦ c a β * evalMonomial β (t i - t₀))]
    ring
  have hdet_exp : (Matrix.of fun i a ↦ ψ a (t i)).det =
      ∑ f : Fin μ → Idx, Matrix.detRowAlternating (fun a ↦ w a (f a)) := by
    rw [← Matrix.det_transpose]
    change Matrix.detRowAlternating (Matrix.of fun i a ↦ ψ a (t i)).transpose = _
    have hfun : (Matrix.of fun i a ↦ ψ a (t i)).transpose =
        fun a ↦ ∑ o ∈ (Finset.univ : Finset Idx), w a o := by
      ext a i
      exact congrFun (hrow_eq a) i
    rw [hfun]
    have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum_finset
      (g := w) (A := fun _ : Fin μ ↦ (Finset.univ : Finset Idx))
    have hpi : Fintype.piFinset (fun _ : Fin μ ↦ (Finset.univ : Finset Idx)) = Finset.univ := by
      ext f; simp
    rw [hpi] at hsum
    exact hsum
  rw [hdet_exp]
  have hterm_bd : ∀ f : Fin μ → Idx,
      |Matrix.detRowAlternating (fun a ↦ w a (f a))| ≤
        (μ.factorial : ℝ) * B ^ μ * δ ^ (r * (μ - L)) := by
    intro f
    by_cases hdup : ∃ (a₁ a₂ : Fin μ) (β : {β : Fin m → ℕ // β ∈ monomialSet m (r - 1)}),
        a₁ ≠ a₂ ∧ f a₁ = some β ∧ f a₂ = some β
    · obtain ⟨a₁, a₂, β, hne, h1, h2⟩ := hdup
      have hzero : Matrix.detRowAlternating (fun a ↦ w a (f a)) = 0 := by
        let u : Fin μ → (Fin μ → ℝ) := fun a ↦
          if a = a₁ ∨ a = a₂ then v β else w a (f a)
        have hscale : (fun a ↦ w a (f a)) =
            Function.update (Function.update u a₂ (c a₂ β.1 • v β)) a₁ (c a₁ β.1 • v β) := by
          ext a i
          by_cases ha1 : a = a₁
          · subst ha1; simp [h1, w]
          · by_cases ha2 : a = a₂
            · subst ha2; simp [ha1, h2, w]
            · simp [u, ha1, ha2]
        rw [hscale, Matrix.detRowAlternating.map_update_smul, Function.update_comm hne.symm,
          Matrix.detRowAlternating.map_update_smul]
        have heq_u : Function.update (Function.update u a₁ (v β)) a₂ (v β) = u := by
          ext a i
          by_cases ha2 : a = a₂
          · subst ha2; simp [u]
          · by_cases ha1 : a = a₁
            · subst ha1; simp [u, ha2]
            · simp [ha1, ha2]
        rw [heq_u]
        have hu12 : u a₁ = u a₂ := by simp [u]
        rw [Matrix.detRowAlternating.map_eq_zero_of_eq u hu12 hne]
        simp
      rw [hzero, abs_zero]
      positivity
    · push Not at hdup
      let Ssome : Finset (Fin μ) := Finset.univ.filter fun a ↦ (f a).isSome
      let Snone : Finset (Fin μ) := Finset.univ.filter fun a ↦ f a = none
      have hSsome_le : Ssome.card ≤ L := by
        have hinj : Set.InjOn f (Ssome : Set (Fin μ)) := by
          intro a₁ ha₁ a₂ ha₂ hfa
          by_contra hne
          have hs1 : (f a₁).isSome := (Finset.mem_filter.mp ha₁).2
          cases hopt : f a₁ with
          | none => simp [hopt] at hs1
          | some β => exact hdup a₁ a₂ β hne hopt (hfa.symm.trans hopt)
        have hmaps : ∀ a ∈ Ssome, f a ∈
            Finset.univ.image (Option.some : {β : Fin m → ℕ // β ∈ monomialSet m (r - 1)} → Idx) :=
          by
            intro a ha
            have hs : (f a).isSome := (Finset.mem_filter.mp ha).2
            cases hopt : f a with
            | none => simp [hopt] at hs
            | some β => exact Finset.mem_image.mpr ⟨β, Finset.mem_univ β, rfl⟩
        calc
          Ssome.card ≤ (Finset.univ.image
              (Option.some : {β : Fin m → ℕ // β ∈ monomialSet m (r - 1)} → Idx)).card :=
            Finset.card_le_card_of_injOn f (fun a ha ↦ hmaps a ha) hinj
          _ ≤ (Finset.univ : Finset {β : Fin m → ℕ // β ∈ monomialSet m (r - 1)}).card :=
            Finset.card_image_le
          _ = L := by simp [L]
      have hdisj : Disjoint Ssome Snone := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have h1 := (Finset.mem_filter.mp ha1).2
        have h2 := (Finset.mem_filter.mp ha2).2
        simp [h2] at h1
      have hunion : Ssome ∪ Snone = Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Ssome, Snone]
        cases f a <;> simp
      have hSnone_ge : μ - L ≤ Snone.card := by
        have hsum : Ssome.card + Snone.card = μ := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
      let b : Fin μ → ℝ := fun a ↦ if f a = none then B * δ ^ r else B
      have hw_bd : ∀ a i, |w a (f a) i| ≤ b a := by
        intro a i
        dsimp only [b]
        cases hfa : f a with
        | none =>
          simp only [↓reduceIte, w]
          have hrem := hc_rem a (t i) (ht i).1 (ht i).2
          calc
            |rem a i| ≤ M * δ ^ r := hrem
            _ ≤ B * δ ^ r := by gcongr
        | some β =>
          simp only [reduceCtorEq, ↓reduceIte, w, Pi.smul_apply, smul_eq_mul, v, abs_mul]
          calc
            |c a β.1| * |evalMonomial β.1 (t i - t₀)|
                ≤ B * 1 := by
                  gcongr
                  · exact hc_bd a β.1 β.2
                  · exact abs_evalMonomial_le_one β.1 ((ht i).2.trans hδ_le)
            _ = B := mul_one B
      have hprod_b : ∏ a : Fin μ, b a = B ^ μ * (δ ^ r) ^ Snone.card := by
        have hfactor : ∀ a : Fin μ, b a = B * (if f a = none then δ ^ r else 1) := by
          intro a; dsimp only [b]; split_ifs <;> ring
        simp_rw [hfactor]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hpow_le : (δ ^ r) ^ Snone.card ≤ δ ^ (r * (μ - L)) := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hδ_pos.le hδ_le (Nat.mul_le_mul_left r hSnone_ge)
      change |(Matrix.of fun a i ↦ w a (f a) i).det| ≤ _
      calc
        |(Matrix.of fun a i ↦ w a (f a) i).det|
            ≤ (μ.factorial : ℝ) * ∏ a : Fin μ, b a :=
              abs_det_le_factorial_mul_prod (Matrix.of fun a i ↦ w a (f a) i) b hw_bd
        _ = (μ.factorial : ℝ) * B ^ μ * (δ ^ r) ^ Snone.card := by rw [hprod_b]; ring
        _ ≤ (μ.factorial : ℝ) * B ^ μ * δ ^ (r * (μ - L)) := by gcongr
  calc
    |∑ f : Fin μ → Idx, Matrix.detRowAlternating (fun a ↦ w a (f a))|
        ≤ ∑ f : Fin μ → Idx, |Matrix.detRowAlternating (fun a ↦ w a (f a))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin μ → Idx, (μ.factorial : ℝ) * B ^ μ * δ ^ (r * (μ - L)) :=
          Finset.sum_le_sum fun f _ ↦ hterm_bd f
    _ = C * δ ^ (r * (μ - L)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_option, Fintype.card_coe, nsmul_eq_mul]
          dsimp only [C, L]
          ring

/-! ### $C^r$ Derivative Bounds for Monomials Composed with Bounded Parameterizations -/

private lemma smooth_mul_bound {m r : ℕ} {f g : (Fin m → ℝ) → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_cd : ContDiffOn ℝ (r : WithTop ℕ∞) f (posUnitCube m))
    (hg_cd : ContDiffOn ℝ (r : WithTop ℕ∞) g (posUnitCube m))
    (hf_bd : ∀ j ≤ r, ∀ x ∈ posUnitCube m, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hg_bd : ∀ j ≤ r, ∀ x ∈ posUnitCube m, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (fun t ↦ f t * g t) (posUnitCube m) ∧
      ∀ j ≤ r, ∀ x ∈ posUnitCube m,
        ‖iteratedFDeriv ℝ j (fun t ↦ f t * g t) x‖ ≤ (2 : ℝ) ^ r * A * B := by
  refine ⟨hf_cd.mul hg_cd, fun j hj x hx ↦ ?_⟩
  have hopen := isOpen_posUnitCube m
  rw [← iteratedFDerivWithin_of_isOpen j hopen hx]
  have hle := norm_iteratedFDerivWithin_mul_le hf_cd hg_cd hopen.uniqueDiffOn hx
    (by exact_mod_cast hj)
  calc
    ‖iteratedFDerivWithin ℝ j (fun y ↦ f y * g y) (posUnitCube m) x‖
        ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
            ‖iteratedFDerivWithin ℝ k f (posUnitCube m) x‖ *
            ‖iteratedFDerivWithin ℝ (j - k) g (posUnitCube m) x‖ := hle
    _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * A * B := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [iteratedFDerivWithin_of_isOpen k hopen hx,
            iteratedFDerivWithin_of_isOpen (j - k) hopen hx]
          gcongr
          · exact hf_bd k (hk_le.trans hj) x hx
          · exact hg_bd (j - k) ((Nat.sub_le j k).trans hj) x hx
    _ = (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (A * B) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = (2 : ℝ) ^ j * (A * B) := by
          have hsum : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hsum]
    _ ≤ (2 : ℝ) ^ r * A * B := by
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hj
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hA hB)

private lemma smooth_evalMonomial_comp_aux {m n r : ℕ} {φ : (Fin m → ℝ) → (Fin n → ℝ)}
    (hφ : IsSmoothBoundedParam r 1 φ) :
    ∀ k : ℕ, ∀ α : Fin n → ℕ, ∑ i : Fin n, α i = k →
      ContDiffOn ℝ (r : WithTop ℕ∞) (fun t ↦ evalMonomial α (φ t)) (posUnitCube m) ∧
      ∀ j ≤ r, ∀ x ∈ posUnitCube m,
        ‖iteratedFDeriv ℝ j (fun t ↦ evalMonomial α (φ t)) x‖ ≤ (2 : ℝ) ^ (r * k) := by
  intro k
  induction k with
  | zero =>
    intro α hα
    have hα0 : ∀ i : Fin n, α i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hα.le)
    have hfun : (fun t ↦ evalMonomial α (φ t)) = fun _ ↦ (1 : ℝ) := by
      ext t; simp [evalMonomial_eq, hα0]
    rw [hfun]
    refine ⟨contDiffOn_const, fun j hj x hx ↦ ?_⟩
    simp only [mul_zero, pow_zero]
    have hconst : IsSmoothBoundedParam r 1 (fun _ : Fin m → ℝ ↦ fun _ : Fin 1 ↦ (1 : ℝ)) :=
      IsSmoothBoundedParam.const zero_le_one (fun _ ↦ by norm_num)
    exact (isSmoothBoundedParam_iff.mp hconst).2 j hj x hx 0
  | succ k ih =>
    intro α hα
    have hex : ∃ i₀ : Fin n, 0 < α i₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : Fin n, α i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let α' : Fin n → ℕ := Function.update α i₀ (α i₀ - 1)
    have hα'_sum : ∑ i : Fin n, α' i = k := by
      have h1 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)
      have herase : ∑ i ∈ Finset.univ.erase i₀, α' i = ∑ i ∈ Finset.univ.erase i₀, α i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      have hval : α' i₀ = α i₀ - 1 := Function.update_self i₀ (α i₀ - 1) α
      rw [hval, herase] at h1
      omega
    obtain ⟨hcd', hbd'⟩ := ih α' hα'_sum
    have hφ' := isSmoothBoundedParam_iff.mp hφ
    have hcoord_cd : ContDiffOn ℝ (r : WithTop ℕ∞) (fun t ↦ φ t i₀) (posUnitCube m) :=
      contDiffOn_pi.mp hφ'.1 i₀
    have hcoord_bd : ∀ j ≤ r, ∀ x ∈ posUnitCube m, ‖iteratedFDeriv ℝ j (fun t ↦ φ t i₀) x‖ ≤ 1 :=
      fun j hj x hx ↦ hφ'.2 j hj x hx i₀
    have hprod_eq : (fun t ↦ evalMonomial α (φ t)) =
        fun t ↦ evalMonomial α' (φ t) * φ t i₀ := by
      ext t
      simp only [evalMonomial_eq]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ φ t i ^ α i) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ φ t i ^ α' i) (Finset.mem_univ i₀)]
      have herase : ∏ i ∈ Finset.univ.erase i₀, φ t i ^ α' i =
          ∏ i ∈ Finset.univ.erase i₀, φ t i ^ α i :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [show α' i = α i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
      rw [herase]
      have hpow : φ t i₀ ^ α i₀ = φ t i₀ ^ (α i₀ - 1) * φ t i₀ := by
        conv_lhs => rw [← Nat.sub_add_cancel hi₀, pow_succ]
      simp only [α', Function.update_self, hpow]
      ring
    rw [hprod_eq]
    obtain ⟨hcd, hbd⟩ := smooth_mul_bound (by positivity) zero_le_one hcd' hcoord_cd hbd' hcoord_bd
    refine ⟨hcd, fun j hj x hx ↦ (hbd j hj x hx).trans ?_⟩
    rw [mul_one, ← pow_add, show r + r * k = r * (k + 1) by ring]

/-- Every monomial `evalMonomial α` composed with a $C^r$-bounded parameterization
`IsSmoothBoundedParam r 1 φ` is $C^r$ on `PaperLib.Real.posUnitCube m`. -/
theorem contDiffOn_evalMonomial_comp {m n r : ℕ} {φ : (Fin m → ℝ) → (Fin n → ℝ)}
    (hφ : IsSmoothBoundedParam r 1 φ) (α : Fin n → ℕ) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (fun t ↦ evalMonomial α (φ t)) (posUnitCube m) :=
  (smooth_evalMonomial_comp_aux hφ (∑ i : Fin n, α i) α rfl).1

/-- Uniform iterated Fréchet derivative bound for monomials of total degree at most $d$ composed
with a $C^r$-bounded parameterization `IsSmoothBoundedParam r 1 φ`. -/
theorem norm_iteratedFDeriv_evalMonomial_comp_le {m n d r : ℕ} {φ : (Fin m → ℝ) → (Fin n → ℝ)}
    (hφ : IsSmoothBoundedParam r 1 φ) {α : Fin n → ℕ} (hα : α ∈ monomialSet n d)
    {j : ℕ} (hj : j ≤ r) {x : Fin m → ℝ} (hx : x ∈ posUnitCube m) :
    ‖iteratedFDeriv ℝ j (fun t ↦ evalMonomial α (φ t)) x‖ ≤ (2 : ℝ) ^ (r * d) := by
  have h1 := (smooth_evalMonomial_comp_aux hφ (∑ i : Fin n, α i) α rfl).2 j hj x hx
  have hsum : ∑ i : Fin n, α i ≤ d := mem_monomialSet_iff.mp hα
  exact h1.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left r hsum))

/-! ### Rational Height Lower Bound on Nonzero Monomial Determinants -/

/-- **Arithmetic height lower bound for nonzero monomial determinants.**
If $x_0, \dots, x_{\mu - 1} \in \mathbb{R}^n$ are rational points of Weil height at most
$T \ge 1$, $\alpha_0, \dots, \alpha_{\mu - 1} \in \mathbb{N}^n$ have total degree at most $d$, and
the monomial evaluation matrix $(x_i^{\alpha_a})_{i, a}$ has nonzero determinant, then
\[
  T^{-(n d \mu)} \le \bigl|\det\bigl(x_i^{\alpha_a}\bigr)_{i, a}\bigr|.
\] -/
theorem abs_det_monomial_ge_of_rationalPoints {n d μ : ℕ} {T : ℝ} (hT : 1 ≤ T)
    {x : Fin μ → (Fin n → ℝ)} (hx : ∀ i : Fin μ, x i ∈ rationalPoints Set.univ T)
    {α : Fin μ → (Fin n → ℕ)} (hα : ∀ a : Fin μ, ∑ j : Fin n, α a j ≤ d)
    (hdet : (Matrix.of fun i a ↦ evalMonomial (α a) (x i)).det ≠ 0) :
    (T ^ (n * d * μ))⁻¹ ≤ |(Matrix.of fun i a ↦ evalMonomial (α a) (x i)).det| := by
  have hq_ex : ∀ i : Fin μ, ∀ j : Fin n, ∃ q : ℚ, x i j = (q : ℝ) ∧ (q.den : ℝ) ≤ T := by
    intro i j
    obtain ⟨⟨q, hq⟩, hht⟩ := (mem_rationalPoints_iff.mp (hx i)).2 j
    refine ⟨q, hq, ?_⟩
    rw [hq, NumberField.absMulHeight₁_ratCast, Rat.mulHeight₁_eq_max] at hht
    have hle : (q.den : ℝ) ≤ ((max q.num.natAbs q.den : ℕ) : ℝ) := by
      exact_mod_cast le_max_right q.num.natAbs q.den
    exact hle.trans (by exact_mod_cast hht)
  choose q hq_eq hq_den using hq_ex
  let D : Fin μ → ℕ := fun i ↦ ∏ j : Fin n, (q i j).den
  let Q : Fin μ → ℕ := fun i ↦ (D i) ^ d
  have hD_pos : ∀ i, 0 < D i := fun i ↦
    Finset.prod_pos fun j _ ↦ (q i j).den_pos
  have hQ_pos : ∀ i, 0 < Q i := fun i ↦ pow_pos (hD_pos i) d
  have hQ_le : ∀ i, (Q i : ℝ) ≤ T ^ (n * d) := by
    intro i
    have hD_le : (D i : ℝ) ≤ T ^ n := by
      dsimp only [D]
      rw [Nat.cast_prod]
      calc
        ∏ j : Fin n, ((q i j).den : ℝ) ≤ ∏ _ : Fin n, T := by
          gcongr with j _
          exact hq_den i j
        _ = T ^ n := by simp
    dsimp only [Q]
    rw [Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le d
  let Pden : Fin μ → Fin μ → ℕ := fun i a ↦ ∏ j : Fin n, (q i j).den ^ (α a j)
  have hPden_dvd : ∀ i a, Pden i a ∣ Q i := by
    intro i a
    have h1 : Pden i a ∣ ∏ j : Fin n, (D i) ^ (α a j) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦
        pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
    have h2 : ∏ j : Fin n, (D i) ^ (α a j) = (D i) ^ (∑ j : Fin n, α a j) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    exact h1.trans (h2 ▸ Nat.pow_dvd_pow (D i) (hα a))
  let B : Matrix (Fin μ) (Fin μ) ℤ :=
    Matrix.of fun i a ↦ ((Q i / Pden i a : ℕ) : ℤ) * ∏ j : Fin n, (q i j).num ^ (α a j)
  have hB_map : B.map (Int.castRingHom ℝ) =
      Matrix.diagonal (fun i ↦ (Q i : ℝ)) * Matrix.of fun i a ↦ evalMonomial (α a) (x i) := by
    ext i a
    simp only [Matrix.map_apply, Int.coe_castRingHom, B, Matrix.of_apply,
      Matrix.diagonal_mul, evalMonomial_eq, Int.cast_mul, Int.cast_natCast, Int.cast_prod,
      Int.cast_pow]
    have hdiv : (Q i : ℝ) = ((Q i / Pden i a : ℕ) : ℝ) * (Pden i a : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel (hPden_dvd i a)).symm
    rw [hdiv, mul_assoc]
    congr 1
    dsimp only [Pden]
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hq_eq i j, Rat.cast_def, div_pow, Nat.cast_pow]
    have hden_ne : (((q i j).den : ℝ) ^ (α a j)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (q i j).den_nz)
    field_simp [hden_ne]
  have hdet_eq : ((B.det : ℤ) : ℝ) =
      (∏ i : Fin μ, (Q i : ℝ)) * (Matrix.of fun i a ↦ evalMonomial (α a) (x i)).det := by
    have h1 := RingHom.map_det (Int.castRingHom ℝ) B
    change ((B.det : ℤ) : ℝ) = (B.map (Int.castRingHom ℝ)).det at h1
    rw [hB_map, Matrix.det_mul, Matrix.det_diagonal] at h1
    exact h1
  have hprod_pos : 0 < ∏ i : Fin μ, (Q i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hQ_pos i)
  have hBdet_ne : B.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet_eq
    exact mul_ne_zero hprod_pos.ne' hdet hdet_eq.symm
  have hBdet_ge : (1 : ℝ) ≤ |((B.det : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |B.det| := Int.one_le_abs hBdet_ne
    exact_mod_cast h1
  have hprod_le : ∏ i : Fin μ, (Q i : ℝ) ≤ T ^ (n * d * μ) := by
    calc
      ∏ i : Fin μ, (Q i : ℝ) ≤ ∏ _ : Fin μ, T ^ (n * d) := by
        gcongr with i _
        exact hQ_le i
      _ = (T ^ (n * d)) ^ μ := by simp
      _ = T ^ (n * d * μ) := by rw [← pow_mul]
  have hmul : (1 : ℝ) ≤ T ^ (n * d * μ) *
      |(Matrix.of fun i a ↦ evalMonomial (α a) (x i)).det| := by
    calc
      (1 : ℝ) ≤ |((B.det : ℤ) : ℝ)| := hBdet_ge
      _ = (∏ i : Fin μ, (Q i : ℝ)) *
            |(Matrix.of fun i a ↦ evalMonomial (α a) (x i)).det| := by
            rw [hdet_eq, abs_mul, abs_of_pos hprod_pos]
      _ ≤ T ^ (n * d * μ) * |(Matrix.of fun i a ↦ evalMonomial (α a) (x i)).det| := by
            gcongr
  have hTpow_pos : (0 : ℝ) < T ^ (n * d * μ) := pow_pos (by linarith) _
  exact (inv_le_iff_one_le_mul₀' hTpow_pos).mpr hmul

/-! ### Linear Algebra Kernel Extraction and Hypersurface Covering Theorem -/

private lemma exists_poly_vanishing_of_all_det_zero {n d : ℕ} (S : Finset (Fin n → ℝ))
    (hdet : ∀ (x : Fin (monomialSet n d).card → Fin n → ℝ),
      (∀ i, x i ∈ S) →
      (Matrix.of fun i (a : Fin (monomialSet n d).card) ↦
        evalMonomial (((monomialSet n d).equivFin.symm a).1) (x i)).det = 0) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ x ∈ S, MvPolynomial.eval x P = 0 := by
  classical
  let μ : ℕ := (monomialSet n d).card
  let e : {α : Fin n → ℕ // α ∈ monomialSet n d} ≃ Fin μ := (monomialSet n d).equivFin
  let row : (Fin n → ℝ) → (Fin μ → ℝ) := fun x a ↦ evalMonomial (e.symm a).1 x
  let W : Submodule ℝ (Fin μ → ℝ) := Submodule.span ℝ (row '' (S : Set (Fin n → ℝ)))
  have hW_lt : W ≠ ⊤ := by
    intro hW_top
    obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
      exists_linearIndependent ℝ (row '' (S : Set (Fin n → ℝ)))
    have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : I → Fin μ → ℝ)) := by
      rw [Subtype.range_coe_subtype]
      exact (hI_span.trans hW_top).ge
    let b : Module.Basis I ℝ (Fin μ → ℝ) := Module.Basis.mk hI_li hspan_top
    have hI_fin : Finite I := Module.Finite.finite_basis b
    let _ : Fintype I := Fintype.ofFinite I
    have hcard : Fintype.card I = μ := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let eI : Fin μ ≃ I := (Fintype.equivFinOfCardEq hcard).symm
    have hx_ex : ∀ i : Fin μ, ∃ y ∈ S, row y = (eI i).1 := by
      intro i
      obtain ⟨y, hyS, hy⟩ := hI_sub (eI i).2
      exact ⟨y, hyS, hy⟩
    choose x hxS hx_eq using hx_ex
    let M : Matrix (Fin μ) (Fin μ) ℝ := Matrix.of fun i a ↦ evalMonomial (e.symm a).1 (x i)
    have hM_zero : M.det = 0 := hdet x hxS
    have hMT_zero : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hM_zero
    obtain ⟨v, hv_ne, hv_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr hMT_zero
    have hlin : ∑ i : Fin μ, v i • (eI i).1 = 0 := by
      ext a
      have hcomp := congrFun hv_mul a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Pi.zero_apply] at hcomp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hcomp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hx_eq i, mul_comm]
    have hli_comp : LinearIndependent ℝ (fun i : Fin μ ↦ (eI i).1) :=
      hI_li.comp eI eI.injective
    have hv0 : ∀ i : Fin μ, v i = 0 := Fintype.linearIndependent_iff.mp hli_comp v hlin
    exact hv_ne (funext hv0)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    rw [hbot] at hW'
    exact hW_lt (eq_top_of_isCompl_bot hW')
  obtain ⟨v₀, hv₀W', hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin μ, v₀ a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv₀_ne (funext hall)
  let p : (Fin μ → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj a₀).comp (W'.subtype.comp (Submodule.projectionOnto W' W hW'.symm))
  have hp_vanish : ∀ w ∈ W, p w = 0 := by
    intro w hw
    have hproj : (Submodule.projectionOnto W' W hW'.symm) w = 0 :=
      Submodule.projectionOnto_apply_right hW'.symm ⟨w, hw⟩
    simp [p, hproj]
  have hp_ne : p v₀ ≠ 0 := by
    have hproj : (Submodule.projectionOnto W' W hW'.symm) v₀ = ⟨v₀, hv₀W'⟩ :=
      Submodule.projectionOnto_apply_left hW'.symm ⟨v₀, hv₀W'⟩
    simp [p, hproj, ha₀]
  let c : Fin μ → ℝ := fun a ↦ p (Pi.single a (1 : ℝ))
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hv0_eq : v₀ = ∑ a : Fin μ, v₀ a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    have hp0 : p v₀ = 0 := by
      conv_lhs => rw [hv0_eq]
      rw [map_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [map_smul, show p (Pi.single a 1) = c a from rfl, hc0, Pi.zero_apply, smul_zero]
    exact hp_ne hp0
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ a : Fin μ, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (e.symm a).1) (c a)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro hP0
    obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin μ, c a₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm (e.symm a₁).1) = c a₁ := by
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      have hsingle : ∀ a : Fin μ,
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (e.symm a).1) (c a)).coeff
            (Finsupp.equivFunOnFinite.symm (e.symm a₁).1) =
          if a = a₁ then c a₁ else 0 := by
        intro a
        rw [MvPolynomial.coeff_monomial]
        by_cases ha : a = a₁
        · subst ha; simp
        · have hne : Finsupp.equivFunOnFinite.symm (e.symm a).1 ≠
              Finsupp.equivFunOnFinite.symm (e.symm a₁).1 := by
            intro heq
            exact ha (e.symm.injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq)))
          simp [ha, hne]
      simp [hsingle]
    rw [hP0] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
    exact ha₁ hcoeff.symm
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    dsimp only [P] at hne
    rw [MvPolynomial.coeff_sum] at hne
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_monomial] at ha
    split_ifs at ha with hse
    · subst hse
      have hsum : (Finsupp.equivFunOnFinite.symm (e.symm a).1).sum (fun _ k ↦ k) =
          ∑ i : Fin n, (e.symm a).1 i := by
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
        rfl
      rw [hsum]
      exact mem_monomialSet_iff.mp (e.symm a).2
    · exact absurd rfl ha
  · intro x hxS
    have hrowW : row x ∈ W := Submodule.subset_span ⟨x, hxS, rfl⟩
    have hp0 : p (row x) = 0 := hp_vanish (row x) hrowW
    have hrow_exp : row x = ∑ a : Fin μ, row x a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    have heval : MvPolynomial.eval x P = p (row x) := by
      dsimp only [P]
      rw [map_sum]
      conv_rhs => rw [hrow_exp, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [MvPolynomial.eval_monomial, map_smul, smul_eq_mul]
      have hprod : (Finsupp.equivFunOnFinite.symm (e.symm a).1).prod (fun i k ↦ x i ^ k) =
          evalMonomial (e.symm a).1 x := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        rfl
      rw [hprod, mul_comm]
    rw [heval, hp0]

/-- **Bombieri–Pila hypersurface covering theorem on $C^r$-bounded unit cubes.**
For every $m < n$ and every $\varepsilon > 0$, there exist $d \ge 1$, $r \ge 1$, and $C > 0$ such
that for every $C^r$-bounded parameterization $\phi : (0, 1)^m \to (0, 1)^n$ with derivative bound
$1$ and every height bound $T \ge 1$, the rational points of height at most $T$ on
$\phi((0, 1)^m)$ are covered by the zero loci of at most $C T^\varepsilon$ nonzero polynomials of
total degree at most $d$ in $\mathbb{R}[X_0, \dots, X_{n - 1}]$. -/
theorem exists_hypersurface_cover_rationalPoints {m n : ℕ} (hmn : m < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d r : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ r ∧ 0 < C ∧
      ∀ (φ : (Fin m → ℝ) → (Fin n → ℝ)),
        IsSmoothBoundedParam r 1 φ →
        Set.MapsTo φ (posUnitCube m) (posUnitCube n) →
        ∀ (T : ℝ), 1 ≤ T →
          ∃ Pset : Finset (MvPolynomial (Fin n) ℝ),
            (Pset.card : ℝ) ≤ C * T ^ ε ∧
            (∀ P ∈ Pset, P ≠ 0 ∧ P.totalDegree ≤ d) ∧
            rationalPoints (φ '' posUnitCube m) T ⊆
              ⋃ P ∈ Pset, {x : Fin n → ℝ | MvPolynomial.eval x P = 0} := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, 1, 1, le_rfl, le_rfl, zero_lt_one, fun φ _ _ T hT ↦ ?_⟩
    let i0 : Fin n := ⟨0, hmn⟩
    let P : MvPolynomial (Fin n) ℝ := MvPolynomial.X i0 - MvPolynomial.C (φ 0 i0)
    refine ⟨{P}, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, one_mul]
      exact Real.one_le_rpow hT hε.le
    · intro Q hQ
      rw [Finset.mem_singleton.mp hQ]
      refine ⟨?_, ?_⟩
      · intro hP0
        have h1 : P.coeff (Finsupp.single i0 1) = 1 := by
          dsimp only [P]
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
          have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i0 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          simp [hne]
        rw [hP0] at h1
        simp only [AddMonoidAlgebra.coeff_zero] at h1
        exact zero_ne_one h1
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simp [MvPolynomial.totalDegree_X]
        · simp
    · intro x hx
      obtain ⟨⟨t, _, rfl⟩, _⟩ := mem_rationalPoints_iff.mp hx
      have ht0 : t = 0 := Subsingleton.elim t 0
      subst ht0
      simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left,
        Set.mem_ofPred_eq, P, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
  · let K : ℕ := Nat.ceil ((2 * m * n : ℝ) / ε) + 1
    have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hK_ge : (2 * m * n : ℝ) ≤ ε * (K : ℝ) := by
      have h1 : (2 * m * n : ℝ) / ε ≤ (Nat.ceil ((2 * m * n : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((2 * m * n : ℝ) / ε) : ℝ) ≤ (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      have h3 : (2 * m * n : ℝ) / ε ≤ (K : ℝ) := h1.trans h2
      rw [div_le_iff₀ hε] at h3
      linarith
    let d : ℕ := 2 * n.factorial * K ^ m + 1
    have hd_pos : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
    let r : ℕ := K * d
    have hr_pos : 1 ≤ r := Nat.mul_pos hK_pos hd_pos
    let μ : ℕ := (monomialSet n d).card
    let L : ℕ := (monomialSet m (r - 1)).card
    have h2rm_le : 2 * r ^ m ≤ μ := by
      have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
      have h1 : n.factorial * (2 * r ^ m) ≤ n.factorial * μ := by
        have hnm : 1 ≤ n - m := by omega
        have hd_pow : d ≤ d ^ (n - m) := le_self_pow₀ hd_pos (by omega)
        calc
          n.factorial * (2 * r ^ m)
              = (2 * n.factorial * K ^ m) * d ^ m := by
                dsimp only [r]; rw [mul_pow]; ring
          _ ≤ d * d ^ m := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ d ^ (n - m) * d ^ m := Nat.mul_le_mul_right _ hd_pow
          _ = d ^ n := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
          _ ≤ n.factorial * μ := card_monomialSet_ge n d
      exact Nat.le_of_mul_le_mul_left h1 hfac_pos
    have h2L_le : 2 * L ≤ μ := (Nat.mul_le_mul_left 2 (card_monomialSet_le m r hr_pos)).trans
      h2rm_le
    have hL_le : L ≤ μ := by omega
    have hμ_ge : 2 ≤ μ := by
      have hr1 : 1 ≤ r ^ m := one_le_pow₀ hr_pos
      omega
    have hμL_pos : 0 < μ - L := by omega
    have hE_pos : 0 < r * (μ - L) := Nat.mul_pos hr_pos hμL_pos
    let E : ℕ := r * (μ - L)
    let M : ℝ := (2 : ℝ) ^ (r * d)
    have hM_ge : 1 ≤ M := one_le_pow₀ (by norm_num)
    obtain ⟨C_det, hC_det_pos, hdet_bound⟩ := bombieriPila_det_le (m := m) (r := r) (μ := μ)
      hr_pos hL_le hM_ge
    let C₁ : ℝ := (max C_det 1) ^ ((E : ℝ)⁻¹) + 1
    have hC₁_pos : 0 < C₁ := by positivity
    let C : ℝ := C₁ ^ m
    have hC_pos : 0 < C := pow_pos hC₁_pos m
    refine ⟨d, r, C, hd_pos, hr_pos, hC_pos, fun φ hφ _ T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := by linarith
    have hE_posR : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE_pos
    let A : ℝ := (max C_det 1 * T ^ (n * d * μ)) ^ ((E : ℝ)⁻¹)
    let N : ℕ := Nat.floor A + 1
    have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hA_lt_N : A < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one A
    have hN_pow : C_det * T ^ (n * d * μ) < (N : ℝ) ^ E := by
      have hmax_pos : 0 < max C_det 1 * T ^ (n * d * μ) := by positivity
      have hAE : A ^ E = max C_det 1 * T ^ (n * d * μ) := by
        dsimp only [A]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmax_pos.le,
          inv_mul_cancel₀ hE_posR.ne', Real.rpow_one]
      calc
        C_det * T ^ (n * d * μ) ≤ max C_det 1 * T ^ (n * d * μ) := by
          gcongr; exact le_max_left _ _
        _ = A ^ E := hAE.symm
        _ < (N : ℝ) ^ E := pow_lt_pow_left₀ hA_lt_N (by positivity) hE_pos.ne'
    have hN_le : (N : ℝ) ≤ C₁ * T ^ ((n * d * μ : ℝ) / (E : ℝ)) := by
      have hA_nonneg : 0 ≤ A := by positivity
      have hfl : (Nat.floor A : ℝ) ≤ A := Nat.floor_le hA_nonneg
      have hA_split : A = (max C_det 1) ^ ((E : ℝ)⁻¹) * T ^ ((n * d * μ : ℝ) / (E : ℝ)) := by
        dsimp only [A]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast T (n * d * μ),
          ← Real.rpow_mul hT_pos.le, div_eq_mul_inv]
        push_cast
        rfl
      have hTrpow_ge : 1 ≤ T ^ ((n * d * μ : ℝ) / (E : ℝ)) :=
        Real.one_le_rpow hT (by positivity)
      calc
        (N : ℝ) = (Nat.floor A : ℝ) + 1 := by simp [N]
        _ ≤ A + 1 := by linarith
        _ = (max C_det 1) ^ ((E : ℝ)⁻¹) * T ^ ((n * d * μ : ℝ) / (E : ℝ)) + 1 := by
              rw [hA_split]
        _ ≤ (max C_det 1) ^ ((E : ℝ)⁻¹) * T ^ ((n * d * μ : ℝ) / (E : ℝ)) +
              1 * T ^ ((n * d * μ : ℝ) / (E : ℝ)) := by linarith
        _ = C₁ * T ^ ((n * d * μ : ℝ) / (E : ℝ)) := by dsimp only [C₁]; ring
    let cellBox : (Fin m → Fin N) → Set (Fin m → ℝ) := fun κ ↦
      {t ∈ posUnitCube m | ∀ j : Fin m,
        |t j - ((κ j : ℝ) + 1 / 2) / (N : ℝ)| ≤ 1 / (N : ℝ)}
    have hcover_cube : ∀ t ∈ posUnitCube m, ∃ κ : Fin m → Fin N, t ∈ cellBox κ := by
      intro t ht
      have hcoord : ∀ j : Fin m, ∃ k : Fin N,
          |t j - ((k : ℝ) + 1 / 2) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        intro j
        obtain ⟨ht0, ht1⟩ := (mem_posUnitCube_iff.mp ht) j
        let kNat : ℕ := Nat.floor (t j * (N : ℝ))
        have hk_lt : kNat < N := by
          have h1 : (kNat : ℝ) ≤ t j * (N : ℝ) := Nat.floor_le (by positivity)
          have h2 : t j * (N : ℝ) < (N : ℝ) := by nlinarith
          exact_mod_cast h1.trans_lt h2
        refine ⟨⟨kNat, hk_lt⟩, ?_⟩
        have hlo : (kNat : ℝ) ≤ t j * (N : ℝ) := Nat.floor_le (by positivity)
        have hhi : t j * (N : ℝ) < (kNat : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, div_eq_mul_inv, div_eq_mul_inv]
          have : (-1 + ((kNat : ℝ) + 1 / 2)) * (N : ℝ)⁻¹ ≤ t j := by
            rw [mul_inv_le_iff₀ hN_posR]
            linarith
          linarith
        · rw [sub_le_iff_le_add, div_eq_mul_inv, div_eq_mul_inv]
          have : t j ≤ (1 + ((kNat : ℝ) + 1 / 2)) * (N : ℝ)⁻¹ := by
            rw [le_mul_inv_iff₀ hN_posR]
            linarith
          linarith
      choose κ hκ using hcoord
      exact ⟨κ, ht, hκ⟩
    have hpoly_cell : ∀ κ : Fin m → Fin N,
        ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
          ∀ x ∈ rationalPoints (φ '' cellBox κ) T, MvPolynomial.eval x P = 0 := by
      intro κ
      let Sκ : Finset (Fin n → ℝ) := (finite_rationalPoints (φ '' cellBox κ) T).toFinset
      have hSκ_det : ∀ (x : Fin μ → Fin n → ℝ), (∀ i, x i ∈ Sκ) →
          (Matrix.of fun i (a : Fin μ) ↦
            evalMonomial (((monomialSet n d).equivFin.symm a).1) (x i)).det = 0 := by
        intro x hxS
        by_contra hdet_ne
        let e := (monomialSet n d).equivFin
        have hx_univ : ∀ i : Fin μ, x i ∈ rationalPoints Set.univ T := by
          intro i
          have hmem := (Set.Finite.mem_toFinset _).mp (hxS i)
          exact mem_rationalPoints_iff.mpr ⟨Set.mem_univ _, (mem_rationalPoints_iff.mp hmem).2⟩
        have hlower := abs_det_monomial_ge_of_rationalPoints hT hx_univ
          (α := fun a ↦ (e.symm a).1) (fun a ↦ mem_monomialSet_iff.mp (e.symm a).2) hdet_ne
        have ht_ex : ∀ i : Fin μ, ∃ t ∈ cellBox κ, φ t = x i := by
          intro i
          exact (mem_rationalPoints_iff.mp ((Set.Finite.mem_toFinset _).mp (hxS i))).1
        choose t ht_box ht_eq using ht_ex
        let t₀ : Fin m → ℝ := fun j ↦ ((κ j : ℝ) + 1 / 2) / (N : ℝ)
        have ht₀_mem : t₀ ∈ posUnitCube m := by
          rw [mem_posUnitCube_iff]
          intro j
          have hkj : (κ j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (κ j).isLt
          constructor
          · positivity
          · rw [div_lt_one hN_posR]; linarith
        have hδ_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
        have hδ_le : 1 / (N : ℝ) ≤ 1 := by
          rw [div_le_one hN_posR]; exact_mod_cast hN_pos
        have ht_ball : ∀ i : Fin μ, t i ∈ posUnitCube m ∧ ‖t i - t₀‖ ≤ 1 / (N : ℝ) := by
          intro i
          refine ⟨(ht_box i).1, (pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun j ↦ ?_⟩
          exact (ht_box i).2 j
        let ψ : Fin μ → (Fin m → ℝ) → ℝ := fun a u ↦ evalMonomial (e.symm a).1 (φ u)
        have hupper := hdet_bound ψ
          (fun a ↦ contDiffOn_evalMonomial_comp hφ (e.symm a).1)
          (fun a j hj u hu ↦ norm_iteratedFDeriv_evalMonomial_comp_le hφ (e.symm a).2 hj hu)
          ht₀_mem hδ_pos hδ_le t ht_ball
        have hmat_eq : (Matrix.of fun i a ↦ ψ a (t i)) =
            (Matrix.of fun i a ↦ evalMonomial (e.symm a).1 (x i)) := by
          ext i a; simp [ψ, ht_eq i]
        rw [hmat_eq] at hupper
        have hcontra : (T ^ (n * d * μ))⁻¹ ≤ C_det * (1 / (N : ℝ)) ^ E := hlower.trans hupper
        rw [one_div, inv_pow, ← div_eq_mul_inv] at hcontra
        have hTpow_pos : (0 : ℝ) < T ^ (n * d * μ) := pow_pos hT_pos _
        have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ E := pow_pos hN_posR _
        have hmul_le : (N : ℝ) ^ E ≤ C_det * T ^ (n * d * μ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ hTpow_pos hNpow_pos] at hcontra
          linarith
        linarith
      obtain ⟨P, hPne, hPdeg, hPvan⟩ := exists_poly_vanishing_of_all_det_zero (d := d) Sκ hSκ_det
      exact ⟨P, hPne, hPdeg, fun x hx ↦ hPvan x ((Set.Finite.mem_toFinset _).mpr hx)⟩
    choose Pκ hPκ_ne hPκ_deg hPκ_van using hpoly_cell
    let Pset : Finset (MvPolynomial (Fin n) ℝ) := Finset.univ.image Pκ
    refine ⟨Pset, ?_, ?_, ?_⟩
    · have hexp_le : (m : ℝ) * ((n * d * μ : ℝ) / (E : ℝ)) ≤ ε := by
        have h2μL : (μ : ℝ) ≤ 2 * ((μ - L : ℕ) : ℝ) := by
          exact_mod_cast show μ ≤ 2 * (μ - L) by omega
        have hnum : (m : ℝ) * (n * d * μ : ℝ) ≤ ε * (E : ℝ) := by
          have hE_cast : (E : ℝ) = (r : ℝ) * ((μ - L : ℕ) : ℝ) := by
            dsimp only [E]; push_cast; rfl
          have hr_cast : (r : ℝ) = (K : ℝ) * (d : ℝ) := by
            dsimp only [r]; push_cast; rfl
          have h1 : (2 * m * n : ℝ) * (d : ℝ) * ((μ - L : ℕ) : ℝ) ≤
              ε * ((K : ℝ) * (d : ℝ) * ((μ - L : ℕ) : ℝ)) := by
            have hd0 : (0 : ℝ) ≤ (d : ℝ) * ((μ - L : ℕ) : ℝ) := by positivity
            nlinarith
          have h2 : (m : ℝ) * (n * d * μ : ℝ) ≤
              (2 * m * n : ℝ) * (d : ℝ) * ((μ - L : ℕ) : ℝ) := by
            have hmnd : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) * (d : ℝ) := by positivity
            nlinarith
          rw [hE_cast, hr_cast]
          linarith
        rw [← mul_div_assoc, div_le_iff₀ hE_posR]
        exact hnum
      calc
        (Pset.card : ℝ) ≤ ((Finset.univ : Finset (Fin m → Fin N)).card : ℝ) :=
          Nat.cast_le.mpr Finset.card_image_le
        _ = (N : ℝ) ^ m := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                Nat.cast_pow]
        _ ≤ (C₁ * T ^ ((n * d * μ : ℝ) / (E : ℝ))) ^ m :=
              pow_le_pow_left₀ hN_posR.le hN_le m
        _ = C * (T ^ ((n * d * μ : ℝ) / (E : ℝ))) ^ m := by
              rw [mul_pow]
        _ = C * T ^ ((m : ℝ) * ((n * d * μ : ℝ) / (E : ℝ))) := by
              rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT_pos.le,
                mul_comm ((n * d * μ : ℝ) / (E : ℝ)) (m : ℝ)]
        _ ≤ C * T ^ ε := by
              gcongr
    · intro P hP
      obtain ⟨κ, _, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨hPκ_ne κ, hPκ_deg κ⟩
    · intro x hx
      obtain ⟨⟨t, ht, rfl⟩, hrat⟩ := mem_rationalPoints_iff.mp hx
      obtain ⟨κ, hκ⟩ := hcover_cube t ht
      refine Set.mem_iUnion₂.mpr ⟨Pκ κ, Finset.mem_image_of_mem Pκ (Finset.mem_univ κ), ?_⟩
      exact hPκ_van κ (φ t) (mem_rationalPoints_iff.mpr ⟨⟨t, hκ, rfl⟩, hrat⟩)

end PaperLib.Real
