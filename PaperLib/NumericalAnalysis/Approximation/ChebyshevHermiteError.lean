module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import PaperLib.NumericalAnalysis.Approximation.Hermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Vector-Valued Hermite Interpolation, Closed-Interval Remainder, and Chebyshev Nodal Bounds

This module extends `PaperLib.NumericalAnalysis.Approximation.Hermite` with:
1. The closed-interval scalar Hermite Cauchy remainder theorem on `[a, b]` for `C^{2k+2}` functions
   and arbitrary pairwise distinct nodes `x : Fin (k + 1) → ℝ` in `[a, b]`, proved via iterated
   Rolle multiplicity counting without requiring an open neighborhood extension.
2. Vector-valued Hermite interpolation `Lagrange.hermiteVecInterpolate` in an arbitrary real module
   `E`, together with its nodal value/derivative identities, linear-functional commutation, and the
   Hahn--Banach remainder bound in real normed spaces.
3. The monic Chebyshev nodal factorization `∏ i, (X - chebyshevZeroNode k i) = 2^(-k) * T_{k+1}`
   and sharp uniform nodal product bounds on `[-1, 1]`, `[a, b]`, and `[0, 1]`.
4. The uniform Chebyshev--Hermite remainder estimate on `[0, 1]` for normed-space-valued functions.

All results are proved under standard Lean axioms.

## Main declarations

* `Lagrange.exists_hermite_cauchy_remainder_Icc`: scalar Hermite Cauchy remainder formula on
  `[a, b]` for `ContDiffOn ℝ (2 * k + 2) f (Set.Icc a b)` and arbitrary injective nodes in `[a, b]`.
* `Lagrange.hermiteVecInterpolate`, `Lagrange.hermiteVecInterpolate_def`,
  `Lagrange.hermiteVecInterpolate_apply_node`, `Lagrange.comp_linearMap_hermiteVecInterpolate`,
  `Lagrange.hasDerivAt_hermiteVecInterpolate`, `Lagrange.deriv_hermiteVecInterpolate_node`,
  `Lagrange.norm_sub_hermiteVecInterpolate_le`: vector-valued Hermite interpolation and
  Hahn--Banach remainder estimate in arbitrary real normed spaces.
* `Polynomial.Chebyshev.prod_X_sub_chebyshevZeroNode`,
  `Polynomial.Chebyshev.abs_prod_sub_chebyshevZeroNode_le`,
  `Polynomial.Chebyshev.prod_one_sub_chebyshevZeroNode`,
  `Polynomial.Chebyshev.abs_prod_sub_affineChebyshevZeroNode_le`,
  `Polynomial.Chebyshev.abs_prod_sub_affineChebyshevZeroNode_le_Icc_zero_one`,
  `Polynomial.Chebyshev.prod_sub_affineChebyshevZeroNode_sq_le_Icc_zero_one`,
  `Polynomial.Chebyshev.prod_one_sub_affineChebyshevZeroNode_sq_Icc_zero_one`: monic Chebyshev
  nodal factorization, minimax nodal bounds, and endpoint sharpness at `1`.
* `Lagrange.norm_sub_chebyshevHermite_le_Icc_zero_one`: uniform Chebyshev--Hermite error bound on
  `[0, 1]` for normed-space-valued functions.
-/

public section

open scoped Polynomial Topology ContDiff

namespace Lagrange

/-! ### Closed-interval scalar Hermite Cauchy remainder theorem -/

private theorem exists_iteratedDerivWithin_eq_zero_of_roots {a b : ℝ} (hab : a < b) :
    ∀ (n : ℕ) {h : ℝ → ℝ} (_hh : ContDiffOn ℝ (n : ℕ∞ω) h (Set.Icc a b))
      {S : Finset ℝ} (_hS_mem : ∀ z ∈ S, z ∈ Set.Icc a b)
      {m : ℝ → ℕ} (_hm_pos : ∀ z ∈ S, 1 ≤ m z)
      (_hroots : ∀ z ∈ S, ∀ j < m z, iteratedDerivWithin j h (Set.Icc a b) z = 0)
      (_hsum : n + 1 ≤ ∑ z ∈ S, m z),
      ∃ ξ ∈ Set.Icc a b, iteratedDerivWithin n h (Set.Icc a b) ξ = 0
  | 0, h, _, S, hS_mem, m, hm_pos, hroots, hsum => by
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
      omega
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hS_mem z hz, hroots z hz 0 (hm_pos z hz)⟩
  | n + 1, h, hh, S, hS_mem, m, hm_pos, hroots, hsum => by
    have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    let h' : ℝ → ℝ := derivWithin h (Set.Icc a b)
    have hh' : ContDiffOn ℝ (n : ℕ∞ω) h' (Set.Icc a b) :=
      hh.derivWithin hs (by norm_cast)
    have hcard_pos : 0 < S.card := by
      by_contra h0
      have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hempty, Finset.sum_empty] at hsum
      omega
    obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, by omega⟩
    let z : Fin (r + 1) ↪o ℝ := S.orderEmbOfFin hr
    have hz_in_S : ∀ i : Fin (r + 1), z i ∈ S := fun i ↦ S.orderEmbOfFin_mem hr i
    have hz_zero : ∀ i : Fin (r + 1), h (z i) = 0 := fun i ↦ by
      simpa using hroots (z i) (hz_in_S i) 0 (hm_pos (z i) (hz_in_S i))
    have hrolle : ∀ ℓ : Fin r,
        ∃ c ∈ Set.Ioo (z ℓ.castSucc) (z ℓ.succ), h' c = 0 := fun ℓ ↦ by
      have hlt : z ℓ.castSucc < z ℓ.succ := z.strictMono ℓ.castSucc_lt_succ
      have hsub : Set.Icc (z ℓ.castSucc) (z ℓ.succ) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hS_mem _ (hz_in_S ℓ.castSucc)).1 (hS_mem _ (hz_in_S ℓ.succ)).2
      obtain ⟨c, hc_mem, hc_deriv⟩ :=
        exists_deriv_eq_zero hlt (hh.continuousOn.mono hsub)
          ((hz_zero ℓ.castSucc).trans (hz_zero ℓ.succ).symm)
      have ha_lt_c : a < c :=
        lt_of_le_of_lt (hS_mem _ (hz_in_S ℓ.castSucc)).1 hc_mem.1
      have hc_lt_b : c < b :=
        lt_of_lt_of_le hc_mem.2 (hS_mem _ (hz_in_S ℓ.succ)).2
      refine ⟨c, hc_mem, ?_⟩
      dsimp [h']
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ha_lt_c hc_lt_b), hc_deriv]
    choose c hc_Ioo hc_zero using hrolle
    have hc_inj : Function.Injective c := by
      intro ℓ₁ ℓ₂ h_eq
      rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
      · have hle : z ℓ₁.succ ≤ z ℓ₂.castSucc := z.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [(hc_Ioo ℓ₁).2, (hc_Ioo ℓ₂).1]
      · rfl
      · have hle : z ℓ₂.succ ≤ z ℓ₁.castSucc := z.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        linarith [(hc_Ioo ℓ₂).2, (hc_Ioo ℓ₁).1]
    have hc_not_S : ∀ ℓ : Fin r, c ℓ ∉ S := by
      intro ℓ hcS
      have hc_range : c ℓ ∈ Set.range z := by
        rw [Finset.range_orderEmbOfFin S hr]
        exact hcS
      obtain ⟨i, hi⟩ := hc_range
      by_cases hle : i ≤ ℓ.castSucc
      · have hzi : z i ≤ z ℓ.castSucc := z.monotone hle
        linarith [(hc_Ioo ℓ).1, hi]
      · have hgt : ℓ.succ ≤ i := by
          rw [Fin.le_def]
          exact Nat.succ_le_of_lt (lt_of_not_ge hle)
        have hzi : z ℓ.succ ≤ z i := z.monotone hgt
        linarith [(hc_Ioo ℓ).2, hi]
    let S₁ : Finset ℝ := S.filter fun u ↦ 2 ≤ m u
    let S₂ : Finset ℝ := Finset.univ.image c
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hu₂
      exact hc_not_S ℓ (Finset.mem_filter.mp hu₁).1
    let S' : Finset ℝ := S₁ ∪ S₂
    let m' : ℝ → ℕ := fun u ↦ if u ∈ S₁ then m u - 1 else 1
    have hS'_mem : ∀ u ∈ S', u ∈ Set.Icc a b := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · exact hS_mem u (Finset.mem_filter.mp hu₁).1
      · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hu₂
        exact ⟨le_trans (hS_mem _ (hz_in_S ℓ.castSucc)).1 (hc_Ioo ℓ).1.le,
          le_trans (hc_Ioo ℓ).2.le (hS_mem _ (hz_in_S ℓ.succ)).2⟩
    have hm'_pos : ∀ u ∈ S', 1 ≤ m' u := by
      intro u _
      dsimp [m']
      split_ifs with hu₁
      · have h2 : 2 ≤ m u := (Finset.mem_filter.mp hu₁).2
        omega
      · exact le_rfl
    have hroots' : ∀ u ∈ S', ∀ j < m' u, iteratedDerivWithin j h' (Set.Icc a b) u = 0 := by
      intro u hu j hj
      dsimp [h']
      rw [← iteratedDerivWithin_succ']
      by_cases hu₁ : u ∈ S₁
      · simp only [m', hu₁, ↓reduceIte] at hj
        have huS : u ∈ S := (Finset.mem_filter.mp hu₁).1
        have h2 : 2 ≤ m u := (Finset.mem_filter.mp hu₁).2
        exact hroots u huS (j + 1) (by omega)
      · have hu₂ : u ∈ S₂ := (Finset.mem_union.mp hu).resolve_left hu₁
        simp only [m', hu₁, ↓reduceIte] at hj
        obtain rfl : j = 0 := by omega
        obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hu₂
        simpa [h'] using hc_zero ℓ
    have hsum' : n + 1 ≤ ∑ u ∈ S', m' u := by
      have hsplit : ∑ u ∈ S', m' u = ∑ u ∈ S₁, m' u + ∑ u ∈ S₂, m' u :=
        Finset.sum_union hdisj
      have hsum₁ : ∑ u ∈ S₁, m' u = ∑ u ∈ S, (m u - 1) := by
        have h1 : ∑ u ∈ S₁, m' u = ∑ u ∈ S₁, (m u - 1) :=
          Finset.sum_congr rfl fun u hu ↦ by simp [m', hu]
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ S) fun u huS hu₁ ↦ ?_
        have hnot2 : ¬ 2 ≤ m u := fun h2 ↦ hu₁ (Finset.mem_filter.mpr ⟨huS, h2⟩)
        have h1le : 1 ≤ m u := hm_pos u huS
        omega
      have hsum₂ : ∑ u ∈ S₂, m' u = r := by
        have h2 : ∑ u ∈ S₂, m' u = ∑ u ∈ S₂, 1 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hnot₁ : u ∉ S₁ := Finset.disjoint_right.mp hdisj hu
          simp [m', hnot₁]
        rw [h2, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
      have htot : ∑ u ∈ S, (m u - 1) + S.card = ∑ u ∈ S, m u := by
        rw [Finset.card_eq_sum_ones S, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have h1le := hm_pos u hu
        omega
      omega
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_iteratedDerivWithin_eq_zero_of_roots hab n hh' hS'_mem hm'_pos hroots' hsum'
    refine ⟨ξ, hξ_mem, ?_⟩
    rwa [iteratedDerivWithin_succ']

private theorem iteratedDerivWithin_polynomial_eval {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (q : ℝ[X]) :
    ∀ (m : ℕ) {ξ : ℝ} (_hξ : ξ ∈ s),
      iteratedDerivWithin m (fun u ↦ q.eval u) s ξ = (Polynomial.derivative^[m] q).eval ξ
  | 0, _, _ => rfl
  | m + 1, ξ, hξ => by
    rw [iteratedDerivWithin_succ]
    have hcongr : Set.EqOn (iteratedDerivWithin m (fun u ↦ q.eval u) s)
        (fun u ↦ (Polynomial.derivative^[m] q).eval u) s :=
      fun u hu ↦ iteratedDerivWithin_polynomial_eval hs q m hu
    rw [derivWithin_congr hcongr (hcongr hξ),
      (Polynomial.derivative^[m] q).derivWithin (hs ξ hξ), Function.iterate_succ_apply']

private theorem iterate_derivative_monic {W : ℝ[X]} {d : ℕ} (hmon : W.Monic)
    (hdeg : W.natDegree = d) :
    Polynomial.derivative^[d] W = Polynomial.C (d.factorial : ℝ) := by
  ext m
  rw [Polynomial.coeff_iterate_derivative]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_add, Nat.descFactorial_self, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff,
      nsmul_eq_mul, mul_one, Polynomial.coeff_C_zero]
  · rw [Polynomial.coeff_C_of_ne_zero hm, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      smul_zero]

/-- **Closed-interval Hermite Cauchy remainder theorem**: for `a < b`, `k + 1` pairwise distinct
nodes `x i ∈ [a, b]`, a `C^{2k+2}` function `f : ℝ → ℝ` on `[a, b]`, and any `t ∈ [a, b]`, there
exists `ξ ∈ [a, b]` such that
$f(t) - H_{2k+1}(t) = \frac{f^{(2k+2)}(\xi)}{(2k + 2)!} \prod_{i=0}^k (t - x_i)^2$. -/
theorem exists_hermite_cauchy_remainder_Icc {a b : ℝ} (hab : a < b) {k : ℕ}
    {x : Fin (k + 1) → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hx_inj : Function.Injective x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * k + 2) f (Set.Icc a b)) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b,
      f t - (hermiteInterpolant x (fun i ↦ f (x i))
          (fun i ↦ derivWithin f (Set.Icc a b) (x i))).eval t =
        iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) ξ /
          ((2 * k + 2).factorial : ℝ) * ∏ i : Fin (k + 1), (t - x i) ^ 2 := by
  let I : Set ℝ := Set.Icc a b
  let p : ℝ[X] := hermiteInterpolant x (fun i ↦ f (x i)) (fun i ↦ derivWithin f I (x i))
  by_cases hnode : ∃ i : Fin (k + 1), t = x i
  · obtain ⟨i, rfl⟩ := hnode
    refine ⟨a, Set.left_mem_Icc.mpr hab.le, ?_⟩
    have hprod : (∏ j : Fin (k + 1), (x i - x j) ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp [eval_hermiteInterpolant_at_node hx_inj, hprod]
  · push Not at hnode
    have hs : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
    have hf_nat : ContDiffOn ℝ ((2 * k + 2 : ℕ) : ℕ∞ω) f I := by
      simpa [Nat.cast_add, Nat.cast_mul] using hf
    let W : ℝ[X] := ∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (x i)) ^ 2
    have hW_eval : ∀ u : ℝ, W.eval u = ∏ i : Fin (k + 1), (u - x i) ^ 2 := fun u ↦ by
      simp [W, Polynomial.eval_prod]
    have hWt_ne : W.eval t ≠ 0 := by
      rw [hW_eval]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hnode i))
    let c : ℝ := (f t - p.eval t) / W.eval t
    let q : ℝ[X] := p + Polynomial.C c * W
    let g : ℝ → ℝ := fun u ↦ f u - q.eval u
    have hq_smooth : ContDiff ℝ ((2 * k + 2 : ℕ) : ℕ∞ω) (fun u ↦ q.eval u) := by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => simpa only [Polynomial.eval_add] using h₁.add h₂
      | monomial m r =>
        simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow m)
    have hg_smooth : ContDiffOn ℝ ((2 * k + 2 : ℕ) : ℕ∞ω) g I :=
      hf_nat.sub hq_smooth.contDiffOn
    have hW_node : ∀ i : Fin (k + 1), W.eval (x i) = 0 ∧ W.derivative.eval (x i) = 0 := fun i ↦ by
      obtain ⟨r, hr⟩ : (Polynomial.X - Polynomial.C (x i)) ^ 2 ∣ W :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨?_, ?_⟩
      · rw [hr]
        simp
      · rw [hr, Polynomial.derivative_mul, sq, Polynomial.derivative_mul,
          Polynomial.derivative_X_sub_C]
        simp
    have hg_deriv : ∀ u ∈ I, derivWithin g I u = derivWithin f I u - q.derivative.eval u := by
      intro u hu
      have hfu : DifferentiableWithinAt ℝ f I u := by
        simpa using hf_nat.differentiableOn_iteratedDerivWithin (m := 0)
          (by norm_cast; omega) hs u hu
      exact (derivWithin_sub hfu q.differentiableWithinAt).trans
        (by rw [q.derivWithin (hs u hu)])
    let S : Finset ℝ := insert t (Finset.univ.image x)
    have ht_notin : t ∉ Finset.univ.image x := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ hnode i hi.symm
    let m : ℝ → ℕ := fun z ↦ if z = t then 1 else 2
    have hS_mem : ∀ z ∈ S, z ∈ I := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz_im
      · exact ht
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_im
        exact hx_mem i
    have hm_pos : ∀ z ∈ S, 1 ≤ m z := by
      intro z _
      dsimp [m]
      split_ifs <;> omega
    have hroots : ∀ z ∈ S, ∀ j < m z, iteratedDerivWithin j g I z = 0 := by
      intro z hz j hj
      rcases Finset.mem_insert.mp hz with rfl | hz_im
      · simp only [m, ↓reduceIte] at hj
        obtain rfl : j = 0 := by omega
        simp only [iteratedDerivWithin_zero, g, q, c, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, div_mul_cancel₀ _ hWt_ne]
        ring
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_im
        have hne : x i ≠ t := (hnode i).symm
        simp only [m, hne, ↓reduceIte] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
        · obtain rfl : j = 0 := by omega
          simp [g, q, p, eval_hermiteInterpolant_at_node hx_inj, (hW_node i).1]
        · rw [iteratedDerivWithin_one, hg_deriv (x i) (hx_mem i)]
          simp [q, p, eval_derivative_hermiteInterpolant_at_node hx_inj, (hW_node i).2]
    have hsum : (2 * k + 2) + 1 ≤ ∑ z ∈ S, m z := by
      rw [Finset.sum_insert ht_notin]
      have him : ∑ z ∈ Finset.univ.image x, m z = 2 * (k + 1) := by
        rw [Finset.sum_image fun i _ j _ hij ↦ hx_inj hij]
        have heach : ∀ i : Fin (k + 1), m (x i) = 2 := fun i ↦ by
          have hne : x i ≠ t := (hnode i).symm
          simp [m, hne]
        simp [heach]
        ring
      simp only [m, ↓reduceIte, him]
      omega
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
      exists_iteratedDerivWithin_eq_zero_of_roots hab (2 * k + 2) hg_smooth hS_mem hm_pos hroots
        hsum
    have hsub_iter :
        iteratedDerivWithin (2 * k + 2) g I ξ =
          iteratedDerivWithin (2 * k + 2) f I ξ -
            (Polynomial.derivative^[2 * k + 2] q).eval ξ := by
      change iteratedDerivWithin (2 * k + 2) (f - fun u ↦ q.eval u) I ξ = _
      rw [iteratedDerivWithin_sub hξ_mem hs (hf_nat ξ hξ_mem) (hq_smooth.contDiffOn ξ hξ_mem),
        iteratedDerivWithin_polynomial_eval hs q (2 * k + 2) hξ_mem]
    have hW_monic : W.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (x i)).pow 2
    have hW_deg : W.natDegree = 2 * k + 2 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (x i)).pow 2]
      simp
      omega
    have hp_iter : Polynomial.derivative^[2 * k + 2] p = 0 :=
      Polynomial.iterate_derivative_eq_zero
        (lt_of_le_of_lt (natDegree_hermiteInterpolant_le _ _ _) (by omega))
    have hq_iter : (Polynomial.derivative^[2 * k + 2] q).eval ξ =
        c * ((2 * k + 2).factorial : ℝ) := by
      have hadd : Polynomial.derivative^[2 * k + 2] (p + Polynomial.C c * W) =
          Polynomial.derivative^[2 * k + 2] p +
            Polynomial.derivative^[2 * k + 2] (Polynomial.C c * W) := by
        simp
      rw [hadd, hp_iter, zero_add, Polynomial.iterate_derivative_C_mul,
        iterate_derivative_monic hW_monic hW_deg]
      simp
    have hfac_ne : ((2 * k + 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc_eq : c = iteratedDerivWithin (2 * k + 2) f I ξ / ((2 * k + 2).factorial : ℝ) := by
      rw [hsub_iter, hq_iter, sub_eq_zero] at hξ_zero
      rw [hξ_zero, mul_div_cancel_right₀ _ hfac_ne]
    refine ⟨ξ, hξ_mem, ?_⟩
    calc f t - p.eval t
        = c * W.eval t := (div_mul_cancel₀ _ hWt_ne).symm
      _ = iteratedDerivWithin (2 * k + 2) f I ξ / ((2 * k + 2).factorial : ℝ) *
            ∏ i : Fin (k + 1), (t - x i) ^ 2 := by
          rw [hc_eq, hW_eval]

/-! ### Vector-valued and normed-space Hermite interpolation -/

/-- Vector-valued Hermite interpolation in an `ℝ`-module `E`, evaluated at `t : ℝ`. -/
noncomputable def hermiteVecInterpolate {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (x : Fin (k + 1) → ℝ) (y v : Fin (k + 1) → E) (t : ℝ) : E :=
  ∑ i : Fin (k + 1), (hermiteBasisVal x i).eval t • y i +
    ∑ i : Fin (k + 1), (hermiteBasisDeriv x i).eval t • v i

/-- Explicit basis expansion of `Lagrange.hermiteVecInterpolate`. -/
theorem hermiteVecInterpolate_def {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (x : Fin (k + 1) → ℝ) (y v : Fin (k + 1) → E) (t : ℝ) :
    hermiteVecInterpolate x y v t =
      ∑ i : Fin (k + 1), (hermiteBasisVal x i).eval t • y i +
        ∑ i : Fin (k + 1), (hermiteBasisDeriv x i).eval t • v i := by
  rfl

/-- At each node `x j`, `Lagrange.hermiteVecInterpolate x y v` evaluates to `y j`. -/
@[simp]
theorem hermiteVecInterpolate_apply_node {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {x : Fin (k + 1) → ℝ} (hx : Function.Injective x) (y v : Fin (k + 1) → E)
    (j : Fin (k + 1)) :
    hermiteVecInterpolate x y v (x j) = y j := by
  rw [hermiteVecInterpolate_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hother : ∑ i ∈ Finset.univ.erase j, (hermiteBasisVal x i).eval (x j) • y i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [eval_hermiteBasisVal_of_ne x (Finset.mem_erase.mp hi).1, zero_smul]
  simp [eval_hermiteBasisVal_self hx j, hother]

/-- `ℝ`-linear functionals commute with `Lagrange.hermiteVecInterpolate`, reducing vector evaluation
to scalar `Lagrange.hermiteInterpolant`. -/
theorem comp_linearMap_hermiteVecInterpolate {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (L : E →ₗ[ℝ] ℝ) (x : Fin (k + 1) → ℝ) (y v : Fin (k + 1) → E) (t : ℝ) :
    L (hermiteVecInterpolate x y v t) = (hermiteInterpolant x (L ∘ y) (L ∘ v)).eval t := by
  rw [hermiteVecInterpolate_def, hermiteInterpolant_def, map_add, map_sum, map_sum,
    Polynomial.eval_finsetSum]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_add_distrib,
    mul_comm]

/-- Explicit derivative of `Lagrange.hermiteVecInterpolate` in a real normed space `E`. -/
theorem hasDerivAt_hermiteVecInterpolate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (x : Fin (k + 1) → ℝ) (y v : Fin (k + 1) → E) (t : ℝ) :
    HasDerivAt (hermiteVecInterpolate x y v)
      (∑ i : Fin (k + 1), (hermiteBasisVal x i).derivative.eval t • y i +
        ∑ i : Fin (k + 1), (hermiteBasisDeriv x i).derivative.eval t • v i) t := by
  refine HasDerivAt.add ?_ ?_
  · exact HasDerivAt.fun_sum fun i _ ↦ ((hermiteBasisVal x i).hasDerivAt t).smul_const (y i)
  · exact HasDerivAt.fun_sum fun i _ ↦ ((hermiteBasisDeriv x i).hasDerivAt t).smul_const (v i)

/-- At each node `x j`, the derivative of `Lagrange.hermiteVecInterpolate x y v` equals `v j`. -/
@[simp]
theorem deriv_hermiteVecInterpolate_node {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {x : Fin (k + 1) → ℝ} (hx : Function.Injective x) (y v : Fin (k + 1) → E)
    (j : Fin (k + 1)) :
    deriv (hermiteVecInterpolate x y v) (x j) = v j := by
  rw [(hasDerivAt_hermiteVecInterpolate x y v (x j)).deriv,
    ← Finset.add_sum_erase (f := fun i ↦ (hermiteBasisDeriv x i).derivative.eval (x j) • v i)
      Finset.univ (Finset.mem_univ j)]
  have hother : ∑ i ∈ Finset.univ.erase j,
      (hermiteBasisDeriv x i).derivative.eval (x j) • v i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [eval_derivative_hermiteBasisDeriv_of_ne x (Finset.mem_erase.mp hi).1, zero_smul]
  simp [eval_derivative_hermiteBasisVal_at_node hx,
    eval_derivative_hermiteBasisDeriv_self hx j, hother]

private theorem continuousLinearMap_derivWithin_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : E →L[ℝ] F) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {g : ℝ → E} {u : ℝ} (hu : u ∈ s)
    (hg : DifferentiableWithinAt ℝ g s u) :
    derivWithin (ℓ ∘ g) s u = ℓ (derivWithin g s u) :=
  ((ℓ.hasFDerivAt).comp_hasDerivWithinAt u hg.hasDerivWithinAt).derivWithin (hs u hu)

private theorem continuousLinearMap_iteratedDerivWithin_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : E →L[ℝ] F) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {n : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f s) :
    ∀ (m : ℕ) (_hm : m ≤ n) {u : ℝ} (_hu : u ∈ s),
      iteratedDerivWithin m (ℓ ∘ f) s u = ℓ (iteratedDerivWithin m f s u)
  | 0, _, _, _ => rfl
  | m + 1, hm, u, hu => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hcongr : Set.EqOn (iteratedDerivWithin m (ℓ ∘ f) s)
        (ℓ ∘ iteratedDerivWithin m f s) s :=
      fun z hz ↦ continuousLinearMap_iteratedDerivWithin_comp ℓ hs hf m (by omega) hz
    rw [derivWithin_congr hcongr (hcongr hu)]
    exact continuousLinearMap_derivWithin_comp ℓ hs hu
      (hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (by omega)) hs u hu)

/-- **Normed-space Hermite remainder bound**: for a real normed space `E`, `a < b`, pairwise
distinct nodes `x i ∈ [a, b]`, and `f : ℝ → E` of class `C^{2k+2}` on `[a, b]` whose `(2k + 2)`-nd
iterated derivative is bounded in norm by `M` on `[a, b]`, the Hermite interpolation error at every
`t ∈ [a, b]` satisfies
$\|f(t) - H_{2k+1}[f](t)\| \le \frac{M}{(2k + 2)!} \prod_{i=0}^k (t - x_i)^2$. -/
theorem norm_sub_hermiteVecInterpolate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {k : ℕ} {x : Fin (k + 1) → ℝ}
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hx_inj : Function.Injective x)
    {f : ℝ → E} (hf : ContDiffOn ℝ (2 * k + 2) f (Set.Icc a b))
    {M : ℝ} (hM : ∀ ξ ∈ Set.Icc a b,
      ‖iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) ξ‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - hermiteVecInterpolate x (fun i ↦ f (x i))
        (fun i ↦ derivWithin f (Set.Icc a b) (x i)) t‖ ≤
      (M / ((2 * k + 2).factorial : ℝ)) * ∏ i : Fin (k + 1), (t - x i) ^ 2 := by
  let I : Set ℝ := Set.Icc a b
  let w : E := f t - hermiteVecInterpolate x (fun i ↦ f (x i)) (fun i ↦ derivWithin f I (x i)) t
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  have hprod_nonneg : 0 ≤ ∏ i : Fin (k + 1), (t - x i) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hw]
    positivity
  · obtain ⟨ℓ, hℓ_norm, hℓ_w⟩ := exists_dual_vector ℝ w hw
    have hℓ_w' : ℓ w = ‖w‖ := by simpa using hℓ_w
    have hs : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
    have hf_nat : ContDiffOn ℝ ((2 * k + 2 : ℕ) : ℕ∞ω) f I := by
      simpa [Nat.cast_add, Nat.cast_mul] using hf
    let φ : ℝ → ℝ := ℓ ∘ f
    have hφ_smooth : ContDiffOn ℝ (2 * k + 2) φ I := ℓ.contDiff.comp_contDiffOn hf
    have hφ_deriv_node : ∀ i : Fin (k + 1),
        derivWithin φ I (x i) = ℓ (derivWithin f I (x i)) := fun i ↦ by
      have hfxi : DifferentiableWithinAt ℝ f I (x i) := by
        simpa using hf_nat.differentiableOn_iteratedDerivWithin (m := 0)
          (by norm_cast; omega) hs (x i) (hx_mem i)
      exact continuousLinearMap_derivWithin_comp ℓ hs (hx_mem i) hfxi
    have hℓ_sub : ‖w‖ = φ t - (hermiteInterpolant x (fun i ↦ φ (x i))
        (fun i ↦ derivWithin φ I (x i))).eval t := by
      rw [← hℓ_w', map_sub]
      have hvec := comp_linearMap_hermiteVecInterpolate ℓ.toLinearMap x (fun i ↦ f (x i))
        (fun i ↦ derivWithin f I (x i)) t
      simp only [ContinuousLinearMap.coe_coe] at hvec
      have hderiv_eq : (fun i ↦ derivWithin φ I (x i)) = (ℓ ∘ fun i ↦ derivWithin f I (x i)) :=
        funext hφ_deriv_node
      rw [hvec, hderiv_eq]
      rfl
    obtain ⟨ξ, hξ_mem, hξ_rem⟩ :=
      exists_hermite_cauchy_remainder_Icc hab hx_mem hx_inj hφ_smooth ht
    have hiter_eq : iteratedDerivWithin (2 * k + 2) φ I ξ =
        ℓ (iteratedDerivWithin (2 * k + 2) f I ξ) :=
      continuousLinearMap_iteratedDerivWithin_comp ℓ hs hf_nat (2 * k + 2) le_rfl hξ_mem
    have hiter_le : iteratedDerivWithin (2 * k + 2) φ I ξ ≤ M := by
      rw [hiter_eq]
      calc ℓ (iteratedDerivWithin (2 * k + 2) f I ξ)
          ≤ |ℓ (iteratedDerivWithin (2 * k + 2) f I ξ)| := le_abs_self _
        _ = ‖ℓ (iteratedDerivWithin (2 * k + 2) f I ξ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ‖ * ‖iteratedDerivWithin (2 * k + 2) f I ξ‖ := ℓ.le_opNorm _
        _ = ‖iteratedDerivWithin (2 * k + 2) f I ξ‖ := by rw [hℓ_norm, one_mul]
        _ ≤ M := hM ξ hξ_mem
    change ‖w‖ ≤ _
    rw [hℓ_sub, hξ_rem]
    gcongr

end Lagrange

namespace Polynomial.Chebyshev

/-! ### Monic Chebyshev nodal polynomial and minimax nodal bounds -/

/-- The monic nodal polynomial whose roots are the `k + 1` first-kind Chebyshev zero nodes equals
$2^{-k} T_{k+1}(X)$. -/
theorem prod_X_sub_chebyshevZeroNode (k : ℕ) :
    (∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (chebyshevZeroNode k i))) =
      Polynomial.C ((1 / 2 : ℝ) ^ k) * T ℝ (k + 1) := by
  let P : ℝ[X] := ∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (chebyshevZeroNode k i))
  let Q : ℝ[X] := Polynomial.C ((1 / 2 : ℝ) ^ k) * T ℝ (k + 1)
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = k + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hc_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
  have hT_lc : (T ℝ (k + 1)).leadingCoeff = (2 : ℝ) ^ k := by
    have h := leadingCoeff_T (R := ℝ) ((k : ℤ) + 1)
    have hnat : ((k : ℤ) + 1).natAbs - 1 = k := by omega
    rw [hnat] at h
    exact h
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT_lc,
      ← mul_pow]
    norm_num
  have hQ_deg : Q.natDegree = k + 1 := by
    rw [Polynomial.natDegree_C_mul hc_ne]
    have h := natDegree_T (R := ℝ) ((k : ℤ) + 1)
    omega
  have hcop :
      ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).Pairwise
        (Function.onFun IsCoprime fun i ↦ Polynomial.X - Polynomial.C (chebyshevZeroNode k i)) := by
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr ((injective_chebyshevZeroNode k).ne hij)))
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime hcop fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr ?_
    simp [Q, eval_T_chebyshevZeroNode]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hdvd
    (hQ_deg.trans_le hP_deg.ge)).symm

/-- Uniform bound on $[-1, 1]$ for the Chebyshev nodal product:
$\bigl|\prod_{i=0}^k (x - x_i^{\mathrm{Cheb}})\bigr| \le 2^{-k}$. -/
theorem abs_prod_sub_chebyshevZeroNode_le (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |∏ i : Fin (k + 1), (x - chebyshevZeroNode k i)| ≤ (1 / 2 : ℝ) ^ k := by
  have heval : (∏ i : Fin (k + 1), (x - chebyshevZeroNode k i)) =
      (1 / 2 : ℝ) ^ k * (T ℝ (k + 1)).eval x := by
    have h := congr_arg (Polynomial.eval x) (prod_X_sub_chebyshevZeroNode k)
    simpa [Polynomial.eval_prod] using h
  rw [heval, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ k * |(T ℝ (k + 1)).eval x|
      ≤ (1 / 2 : ℝ) ^ k * 1 := by
        gcongr
        exact abs_eval_T_real_le_one (k + 1) (abs_le.mpr hx)
    _ = (1 / 2 : ℝ) ^ k := mul_one _

/-- Endpoint sharpness at `x = 1`: $\prod_{i=0}^k (1 - x_i^{\mathrm{Cheb}}) = 2^{-k}$. -/
theorem prod_one_sub_chebyshevZeroNode (k : ℕ) :
    (∏ i : Fin (k + 1), ((1 : ℝ) - chebyshevZeroNode k i)) = (1 / 2 : ℝ) ^ k := by
  have h := congr_arg (Polynomial.eval (1 : ℝ)) (prod_X_sub_chebyshevZeroNode k)
  simpa [Polynomial.eval_prod, T_eval_one] using h

/-- Uniform nodal product bound for the `k + 1` affine-transplanted first-kind Chebyshev zero nodes
on `[a, b]` (`a ≤ b`):
$\bigl|\prod_{i=0}^k (t - t_i)\bigr| \le 2 \bigl(\frac{b - a}{4}\bigr)^{k + 1}$. -/
theorem abs_prod_sub_affineChebyshevZeroNode_le {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |∏ i : Fin (k + 1), (t - affineChebyshevZeroNode a b k i)| ≤
      2 * ((b - a) / 4) ^ (k + 1) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have ht_eq : t = a := le_antisymm ht.2 ht.1
    subst ht_eq
    have hnode : ∀ i : Fin (k + 1), affineChebyshevZeroNode t t k i = t := fun i ↦ by
      rw [affineChebyshevZeroNode_def]
      ring
    simp [hnode]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    let x : ℝ := (2 * t - (a + b)) / (b - a)
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp [x]
      rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
      constructor <;> linarith [ht.1, ht.2]
    have hfactor : ∀ i : Fin (k + 1),
        t - affineChebyshevZeroNode a b k i = ((b - a) / 2) * (x - chebyshevZeroNode k i) :=
      fun i ↦ by
        dsimp [x]
        rw [affineChebyshevZeroNode_def]
        field_simp [hba.ne']
        ring
    have hprod :
        (∏ i : Fin (k + 1), (t - affineChebyshevZeroNode a b k i)) =
          ((b - a) / 2) ^ (k + 1) * ∏ i : Fin (k + 1), (x - chebyshevZeroNode k i) := by
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod, abs_mul, abs_of_nonneg (by positivity)]
    calc ((b - a) / 2) ^ (k + 1) * |∏ i : Fin (k + 1), (x - chebyshevZeroNode k i)|
        ≤ ((b - a) / 2) ^ (k + 1) * (1 / 2 : ℝ) ^ k := by
          gcongr
          exact abs_prod_sub_chebyshevZeroNode_le k hx_mem
      _ = 2 * ((b - a) / 4) ^ (k + 1) := by
          rw [pow_succ', pow_succ', mul_assoc, ← mul_pow]
          ring_nf

/-- Uniform nodal product bound on `[0, 1]` for `affineChebyshevZeroNode 0 1 k`:
$\bigl|\prod_{i=0}^k (t - t_i)\bigr| \le 2^{-(2k + 1)}$. -/
theorem abs_prod_sub_affineChebyshevZeroNode_le_Icc_zero_one (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i : Fin (k + 1), (t - affineChebyshevZeroNode 0 1 k i)| ≤
      1 / (2 : ℝ) ^ (2 * k + 1) := by
  refine (abs_prod_sub_affineChebyshevZeroNode_le (by norm_num : (0 : ℝ) ≤ 1) k ht).trans_eq ?_
  have h4 : ((1 - (0 : ℝ)) / 4) ^ (k + 1) = (1 / (2 : ℝ) ^ 2) ^ (k + 1) := by norm_num
  rw [h4, one_div_pow, ← pow_mul]
  have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * k + 1) := by ring
  rw [hpow]
  field_simp

/-- Squared nodal product bound on `[0, 1]` for Hermite interpolation at the affine Chebyshev zero
nodes: $\prod_{i=0}^k (t - t_i)^2 \le 2^{-(4k + 2)}$. -/
theorem prod_sub_affineChebyshevZeroNode_sq_le_Icc_zero_one (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i : Fin (k + 1), (t - affineChebyshevZeroNode 0 1 k i) ^ 2) ≤
      1 / (2 : ℝ) ^ (4 * k + 2) := by
  rw [Finset.prod_pow, ← sq_abs]
  have hle := abs_prod_sub_affineChebyshevZeroNode_le_Icc_zero_one k ht
  calc |∏ i : Fin (k + 1), (t - affineChebyshevZeroNode 0 1 k i)| ^ 2
      ≤ (1 / (2 : ℝ) ^ (2 * k + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = 1 / (2 : ℝ) ^ (4 * k + 2) := by
        rw [div_pow, one_pow, ← pow_mul]
        ring_nf

/-- Sharpness of `prod_sub_affineChebyshevZeroNode_sq_le_Icc_zero_one` at the right endpoint
`t = 1`: $\prod_{i=0}^k (1 - t_i)^2 = 2^{-(4k + 2)}$. -/
theorem prod_one_sub_affineChebyshevZeroNode_sq_Icc_zero_one (k : ℕ) :
    (∏ i : Fin (k + 1), ((1 : ℝ) - affineChebyshevZeroNode 0 1 k i) ^ 2) =
      1 / (2 : ℝ) ^ (4 * k + 2) := by
  have hfactor : ∀ i : Fin (k + 1),
      (1 : ℝ) - affineChebyshevZeroNode 0 1 k i = (1 / 2 : ℝ) * (1 - chebyshevZeroNode k i) :=
    fun i ↦ by
      rw [affineChebyshevZeroNode_def]
      ring
  rw [Finset.prod_pow]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_one_sub_chebyshevZeroNode]
  have hpow : ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k) ^ 2 = ((1 / 2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
    congr 1
    rw [← pow_add]
    ring_nf
  rw [hpow, ← pow_mul, one_div_pow]
  ring_nf

end Polynomial.Chebyshev

namespace Lagrange

/-- **Chebyshev--Hermite uniform remainder bound on `[0, 1]`**: for a real normed space `E` and
`f : ℝ → E` of class `C^{2k+2}` on `[0, 1]` with `‖iteratedDerivWithin (2 * k + 2) f [0, 1] ξ‖ ≤ M`
for all `ξ ∈ [0, 1]`, Hermite interpolation at the `k + 1` affine Chebyshev zero nodes on `[0, 1]`
satisfies
$\|f(t) - H_{2k+1}^{\mathrm{Cheb}}[f](t)\| \le \frac{M}{2^{4k + 2} (2k + 2)!}$ for all
`t ∈ [0, 1]`. -/
theorem norm_sub_chebyshevHermite_le_Icc_zero_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {f : ℝ → E} (hf : ContDiffOn ℝ (2 * k + 2) f (Set.Icc 0 1))
    {M : ℝ} (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (2 * k + 2) f (Set.Icc 0 1) ξ‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖f t - hermiteVecInterpolate
        (Polynomial.Chebyshev.affineChebyshevZeroNode 0 1 k)
        (fun i ↦ f (Polynomial.Chebyshev.affineChebyshevZeroNode 0 1 k i))
        (fun i ↦ derivWithin f (Set.Icc 0 1)
          (Polynomial.Chebyshev.affineChebyshevZeroNode 0 1 k i)) t‖ ≤
      M / ((2 : ℝ) ^ (4 * k + 2) * ((2 * k + 2).factorial : ℝ)) := by
  have hab : (0 : ℝ) < 1 := by norm_num
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.left_mem_Icc.mpr hab.le))
  refine (norm_sub_hermiteVecInterpolate_le hab
    (Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc hab.le k)
    (Polynomial.Chebyshev.injective_affineChebyshevZeroNode hab k) hf hM ht).trans ?_
  calc (M / ((2 * k + 2).factorial : ℝ)) *
        ∏ i : Fin (k + 1), (t - Polynomial.Chebyshev.affineChebyshevZeroNode 0 1 k i) ^ 2
      ≤ (M / ((2 * k + 2).factorial : ℝ)) * (1 / (2 : ℝ) ^ (4 * k + 2)) := by
        gcongr
        exact Polynomial.Chebyshev.prod_sub_affineChebyshevZeroNode_sq_le_Icc_zero_one k ht
    _ = M / ((2 : ℝ) ^ (4 * k + 2) * ((2 * k + 2).factorial : ℝ)) := by
        ring

end Lagrange
