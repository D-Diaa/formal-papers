module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Multivariate Taylor Polynomials, Hölder Smoothness, and Strong Density Measures

Taylor polynomials on `EuclideanSpace ℝ (Fin d)`, multi-index expansion, unscaled Taylor sums,
`ProbabilityTheory.IsHolderSmoothOn`, `MeasureTheory.IsRegularSet`,
`ProbabilityTheory.HasStrongDensity`, and witnesses on $[0, 1]^d$.
-/

public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped BigOperators ContDiff ENNReal

namespace EuclideanSpace
variable {d : ℕ}
/-- The $k$-th order Taylor polynomial of `f` centered at `x` evaluated at `y`. -/
def taylorPolyOrder (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (i.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ i f x (fun _ ↦ y - x)

/-- Unscaled homogeneous-differential sum $\sum_{i=0}^k D^i f(x)(y - x, \dots, y - x)$. -/
def unscaledTaylorPolyOrder (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), iteratedFDeriv ℝ i f x (fun _ ↦ y - x)

/-- Multi-index partial derivative $D_s f = \partial_0^{s_0}\cdots\partial_{d-1}^{s_{d-1}} f$. -/
def multiPartialDeriv (s : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  TauCeti.coordinateDeriv (List.flatten (List.ofFn fun j : Fin d ↦ List.replicate (s j) j)) f

/-- Finite set of all multi-indices `s : Fin d → ℕ` with total order `∑ j, s j ≤ k`. -/
def multiIndexFinset (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun s ↦ ∑ j, s j ≤ k
section ExplicitTaylor
variable (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d))
theorem taylorPolyOrder_def : taylorPolyOrder k f x y = ∑ i ∈ Finset.range (k + 1),
    (i.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ i f x (fun _ ↦ y - x) := by rfl

@[simp, grind =] theorem taylorPolyOrder_zero :
    taylorPolyOrder 0 f x y = f x := by simp [taylorPolyOrder_def]

@[simp, grind =] theorem taylorPolyOrder_self : taylorPolyOrder k f x x = f x := by
  rw [taylorPolyOrder_def, Finset.sum_range_succ']; simp [sub_self, fun i ↦
    (iteratedFDeriv ℝ (i + 1) f x).map_coord_zero (m := fun _ ↦ 0) 0 rfl]

/-- Recursive step from order `k` to `k + 1` for `EuclideanSpace.taylorPolyOrder`. -/
theorem taylorPolyOrder_succ : taylorPolyOrder (k + 1) f x y = taylorPolyOrder k f x y +
    ((k + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) f x (fun _ ↦ y - x) := by
  rw [taylorPolyOrder_def, taylorPolyOrder_def, Finset.sum_range_succ]

/-- The $k$-th order Taylor polynomial of a constant function equals that constant. -/
theorem taylorPolyOrder_const (c : ℝ) : taylorPolyOrder k (fun _ ↦ c) x y = c := by
  simp [taylorPolyOrder_def, Finset.sum_range_succ', iteratedFDeriv_const_of_ne]

/-- Negation of `EuclideanSpace.taylorPolyOrder`. -/
theorem taylorPolyOrder_neg : taylorPolyOrder k (-f) x y = -taylorPolyOrder k f x y := by
  simp [taylorPolyOrder_def, iteratedFDeriv_neg_apply, Finset.sum_neg_distrib]

theorem unscaledTaylorPolyOrder_def : unscaledTaylorPolyOrder k f x y =
    ∑ i ∈ Finset.range (k + 1), iteratedFDeriv ℝ i f x (fun _ ↦ y - x) := by rfl

@[simp, grind =] theorem unscaledTaylorPolyOrder_zero :
    unscaledTaylorPolyOrder 0 f x y = f x := by simp [unscaledTaylorPolyOrder_def]
end ExplicitTaylor

section ImplicitTaylor
variable {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
/-- Additivity of `EuclideanSpace.taylorPolyOrder` under $C^k$ regularity at `x`. -/
theorem taylorPolyOrder_add (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (y : EuclideanSpace ℝ (Fin d)) :
    taylorPolyOrder k (f + g) x y = taylorPolyOrder k f x y + taylorPolyOrder k g x y := by
  simp only [taylorPolyOrder_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedFDeriv_add_apply (hf.of_le hik) (hg.of_le hik), add_apply, mul_add]

/-- Scalar multiplication of `EuclideanSpace.taylorPolyOrder` under $C^k$ regularity at `x`. -/
theorem taylorPolyOrder_const_smul (hf : ContDiffAt ℝ k f x) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    taylorPolyOrder k (fun z ↦ c * f z) x y = c * taylorPolyOrder k f x y := by
  simp only [taylorPolyOrder_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hs := iteratedFDeriv_const_smul_apply' (a := c)
    (hf.of_le (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  simp only [smul_eq_mul] at hs; rw [hs, smul_apply, smul_eq_mul]; ring

/-- Local congruence of `EuclideanSpace.taylorPolyOrder` for functions agreeing near `x`. -/
theorem taylorPolyOrder_congr_nhds (h : f =ᶠ[𝓝 x] g) (y : EuclideanSpace ℝ (Fin d)) :
    taylorPolyOrder k f x y = taylorPolyOrder k g x y :=
  Finset.sum_congr rfl fun i _ ↦ by rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]

/-- For orders `k ≤ 1`, `unscaledTaylorPolyOrder` agrees with `taylorPolyOrder`. -/
theorem unscaledTaylorPolyOrder_eq_taylorPolyOrder_of_le_one (hk : k ≤ 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    unscaledTaylorPolyOrder k f x y = taylorPolyOrder k f x y :=
  Finset.sum_congr rfl fun i hi ↦ by
    have : i ≤ 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
    interval_cases i <;> simp
end ImplicitTaylor

/-- For `d ≥ 1` and $f(x) = x_0^2$, `taylorPolyOrder 2 f 0 e₀ = f e₀ = 1` whereas
`unscaledTaylorPolyOrder 2 f 0 e₀ = 2 ≠ 1`, separating the two operators at order `2`. -/
theorem exists_unscaledTaylorPolyOrder_ne_taylorPolyOrder {d : ℕ} (hd : 1 ≤ d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)),
      taylorPolyOrder 2 f 0 y = f y ∧ unscaledTaylorPolyOrder 2 f 0 y ≠ taylorPolyOrder 2 f 0 y ∧
        unscaledTaylorPolyOrder 2 f 0 y ≠ f y := by
  let j0 : Fin d := ⟨0, hd⟩; let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j0
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ L x * L x
  let y : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j0 1
  have hfd : fderiv ℝ f = fun x ↦ (2 * L x) • L := funext fun x ↦ by
    simpa [f, two_mul, add_smul] using ((L.hasFDerivAt (x := x)).fun_mul L.hasFDerivAt).fderiv
  have hd1 : iteratedFDeriv ℝ 1 f 0 (fun _ ↦ y) = 0 := by
    rw [iteratedFDeriv_one_apply, hfd]; simp [L]
  have hd2 : iteratedFDeriv ℝ 2 f 0 (fun _ ↦ y) = 2 := by
    rw [iteratedFDeriv_two_apply, hfd,
      (((L.hasFDerivAt (x := 0)).const_mul 2).smul_const L).fderiv]; simp [L, y, j0]
  have ⟨hf0, hfy⟩ : f 0 = 0 ∧ f y = 1 := by simp [f, L, y, j0]
  have htay : taylorPolyOrder 2 f 0 y = 1 := by
    rw [taylorPolyOrder_succ, taylorPolyOrder_succ, taylorPolyOrder_zero]
    simp only [sub_zero, hf0, hd1, hd2]; norm_num
  have hun : unscaledTaylorPolyOrder 2 f 0 y = 2 := by
    simp only [unscaledTaylorPolyOrder_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedFDeriv_zero_apply, sub_zero, hf0, hd1, hd2]
  exact ⟨f, y, htay.trans hfy.symm, by rw [hun, htay]; norm_num, by rw [hun, hfy]; norm_num⟩

theorem multiPartialDeriv_def (s : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiPartialDeriv s f = TauCeti.coordinateDeriv
      (List.flatten (List.ofFn fun j : Fin d ↦ List.replicate (s j) j)) f := by rfl

@[simp, grind =] theorem multiPartialDeriv_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiPartialDeriv (0 : Fin d → ℕ) f = f := by
  simp [multiPartialDeriv_def, Pi.zero_def, TauCeti.coordinateDeriv_nil]

theorem multiIndexFinset_def (d k : ℕ) : multiIndexFinset d k =
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun s ↦ ∑ j, s j ≤ k := by rfl

@[simp, grind =] theorem mem_multiIndexFinset {d k : ℕ} {s : Fin d → ℕ} :
    s ∈ multiIndexFinset d k ↔ ∑ j, s j ≤ k :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
    fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦
      Nat.zero_le _) (Finset.mem_univ j)).trans h)), h⟩⟩

private lemma contDiffAt_iteratedFDerivAlong {ls : List (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ ((m + ls.length : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (TauCeti.iteratedFDerivAlong ℝ ls f) x := by
  induction ls generalizing m with
  | nil => simpa using hf
  | cons _ ls ih => simpa [TauCeti.iteratedFDerivAlong_cons] using ((ih (m := m + 1) (by
      simpa [add_assoc, add_comm] using hf)).fderiv_right
      (m := (m : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const

private lemma iteratedFDerivAlong_ofFn_eq_at {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ k f x)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn v) f x = iteratedFDeriv ℝ k f x v := by
  induction k generalizing x with
  | zero => simp [Subsingleton.elim v Fin.elim0]
  | succ k ih =>
    have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin k ↦ v i.succ) f =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ k f y (fun i : Fin k ↦ v i.succ) :=
      ((hf.of_le (by exact_mod_cast Nat.le_succ k)).eventually (by simp)).mono fun _ h ↦ ih h _
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply
        (hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k))]; rfl

private lemma iteratedFDerivAlong_perm_eq_at {vs ws : List (EuclideanSpace ℝ (Fin d))}
    (hperm : vs.Perm ws) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (vs.length : ℕ) f x) :
    TauCeti.iteratedFDerivAlong ℝ vs f x = TauCeti.iteratedFDerivAlong ℝ ws f x := by
  induction hperm generalizing x with
  | nil => rfl
  | @cons _ l₁ l₂ _ ih =>
    have hev : TauCeti.iteratedFDerivAlong ℝ l₁ f =ᶠ[𝓝 x] TauCeti.iteratedFDerivAlong ℝ l₂ f :=
      ((hf.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)).mono fun _ h ↦ ih h
    simp only [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq]
  | swap v w ls =>
    have h2 : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ ls f) x :=
      contDiffAt_iteratedFDerivAlong (hf.of_le (by exact_mod_cast
        (by simp; omega : 2 + ls.length ≤ (w :: v :: ls).length)))
    have hfd (z) : fderiv ℝ (fun y ↦ fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ls f) y z) x =
        (fderiv ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ls f)) x).flip z := by
      rw [fderiv_clm_apply ((h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
        (differentiableAt_const z)]; simp [ContinuousLinearMap.flip]
    simp only [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons]
    rw [hfd v, hfd w]; exact h2.isSymmSndFDerivAt (by simp) w v
  | trans h₁₂ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ (h₁₂.length_eq ▸ hf))

private def coordCounts {i d : ℕ} (w : Fin i → Fin d) : Fin d → ℕ :=
  fun j ↦ (Finset.univ.filter fun p : Fin i ↦ w p = j).card

private lemma perm_ofFn_flatten_replicate {i d : ℕ} (w : Fin i → Fin d) : (List.ofFn w).Perm
    (List.flatten (List.ofFn fun j : Fin d ↦ List.replicate (coordCounts w j) j)) := by
  rw [List.perm_iff_count]; intro j; simp [List.count_flatten, List.map_ofFn, List.sum_ofFn,
    List.count_ofFn, List.count_replicate, coordCounts]

private lemma card_filter_counts_mul_prod_factorial {i d : ℕ} (s : Fin d → ℕ)
    (hs : ∑ j : Fin d, s j = i) : (Finset.univ.filter fun w : Fin i → Fin d ↦
      coordCounts w = s).card * ∏ j : Fin d, (s j).factorial = i.factorial := by
  induction i generalizing s with
  | zero =>
    obtain rfl : s = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hs.le)
    simp [show ∀ w : Fin 0 → Fin d, coordCounts w = 0 from fun _ ↦ rfl]
  | succ i ih =>
    let S := Finset.univ.filter fun w : Fin (i + 1) → Fin d ↦ coordCounts w = s
    have hcs (w : Fin (i + 1) → Fin d) j : coordCounts w j =
        coordCounts (w ∘ Fin.succ) j + if w 0 = j then 1 else 0 := by
      simp only [coordCounts, Function.comp_apply, Finset.card_filter, Fin.sum_univ_succ]; omega
    have hterm (j₀ : Fin d) :
        (S.filter fun w ↦ w 0 = j₀).card * ∏ j, (s j).factorial = s j₀ * i.factorial := by
      rcases Nat.eq_zero_or_pos (s j₀) with hsj | hsj
      · rw [Finset.filter_eq_empty_iff.mpr fun w hw h0 ↦ by
          have := congrFun (Finset.mem_filter.mp hw).2 j₀
          have : 0 < coordCounts w j₀ := Finset.card_pos.mpr ⟨0, by simp [h0]⟩; omega]; simp [hsj]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hsj.ne'; let s' := Function.update s j₀ m
        have hs' : ∑ j, s' j = i := by
          have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j₀)
          rw [Finset.sum_update_of_mem (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
          omega
        have hbij : (S.filter fun w ↦ w 0 = j₀).card =
            (Finset.univ.filter fun u : Fin i → Fin d ↦ coordCounts u = s').card :=
          Finset.card_bij' (fun w _ ↦ w ∘ Fin.succ) (fun u _ ↦ Fin.cons j₀ u)
            (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ by
              have hj := congrFun (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 j
              rw [hcs, (Finset.mem_filter.mp hw).2] at hj
              by_cases h : j₀ = j <;> simp_all [s', Function.update]; omega⟩)
            (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              funext fun j ↦ by
                rw [hcs, show Fin.cons j₀ u ∘ Fin.succ = u from rfl, Fin.cons_zero,
                  (Finset.mem_filter.mp hu).2]
                by_cases h : j = j₀ <;> simp [s', hm, h, Ne.symm]⟩, rfl⟩)
            (fun w hw ↦ funext <| Fin.cases (Finset.mem_filter.mp hw).2.symm fun _ ↦ rfl)
            fun _ _ ↦ rfl
        have hprod : ∏ j, (s j).factorial = (m + 1) * ∏ j, (s' j).factorial := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hm,
            show s' j₀ = m from Function.update_self _ _ _, Nat.factorial_succ,
            Finset.prod_congr rfl fun j hj ↦ congrArg Nat.factorial
              (Function.update_of_ne (Finset.mem_erase.mp hj).1 m s).symm]; ring
        rw [hbij, hprod, mul_comm (m + 1), ← mul_assoc, ih s' hs', hm, Nat.succ_eq_add_one,
          mul_comm]
    rw [show S.card = ∑ j₀, (S.filter fun w ↦ w 0 = j₀).card by
      simpa [S] using Finset.card_eq_sum_card_fiberwise (s := S) (f := fun w ↦ w 0)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.sum_mul,
      Finset.sum_congr rfl fun j₀ _ ↦ hterm j₀, ← Finset.sum_mul, hs, ← Nat.factorial_succ]

/-- Equivalence between `EuclideanSpace.taylorPolyOrder k f x y` and the multi-index partial
derivative expansion when `f` is $C^k$ at `x`. -/
theorem taylorPolyOrder_eq_sum_multiIndex {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ k f x) (y : EuclideanSpace ℝ (Fin d)) :
    taylorPolyOrder k f x y = ∑ s ∈ multiIndexFinset d k,
      ((∏ j : Fin d, ((s j).factorial : ℝ))⁻¹) * multiPartialDeriv s f x *
        ∏ j : Fin d, (y j - x j) ^ (s j) := by
  rw [taylorPolyOrder_def, ← Finset.sum_fiberwise_of_maps_to (s := multiIndexFinset d k)
    (g := fun s ↦ ∑ j : Fin d, s j) (t := Finset.range (k + 1))
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_multiIndexFinset.mp hs))) _]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfi : ContDiffAt ℝ (i : ℕ) f x := hf.of_le (by exact_mod_cast hik)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let M := (iteratedFDeriv ℝ i f x).toMultilinearMap
  have hsum_w : iteratedFDeriv ℝ i f x (fun _ ↦ y - x) = ∑ w : Fin i → Fin d,
      multiPartialDeriv (coordCounts w) f x * ∏ j : Fin d, (y j - x j) ^ (coordCounts w j) := by
    conv_lhs => rw [show (fun _ : Fin i ↦ y - x) = fun _ ↦ ∑ j : Fin d, (y j - x j) • e j from
      funext fun _ ↦ by ext j; simp [e, Finset.sum_apply, Pi.single_apply]]
    change M _ = _; rw [M.map_sum_finset, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [M.map_smul_univ, smul_eq_mul, mul_comm]; congr 1
    · change iteratedFDeriv ℝ i f x (fun p ↦ e (w p)) = _
      rw [← iteratedFDerivAlong_ofFn_eq_at hfi]
      have hp := (perm_ofFn_flatten_replicate w).map e; rw [List.map_ofFn] at hp
      simpa [Function.comp_def, multiPartialDeriv_def, e,
        TauCeti.coordinateDeriv_eq_iteratedFDerivAlong] using
          iteratedFDerivAlong_perm_eq_at hp (by simp [hfi])
    · simpa [Finset.prod_const, coordCounts] using (Finset.prod_fiberwise_of_maps_to'
        (s := (Finset.univ : Finset (Fin i))) (t := Finset.univ) (g := w)
        (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ y j - x j)).symm
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin i → Fin d)), coordCounts w ∈
      (multiIndexFinset d k).filter fun s ↦ ∑ j : Fin d, s j = i := fun w _ ↦ by
    have hcw : ∑ j : Fin d, coordCounts w j = i := by
      simp only [coordCounts, Finset.card_filter]; rw [Finset.sum_comm]; simp
    exact Finset.mem_filter.mpr ⟨mem_multiIndexFinset.mpr (hcw.le.trans hik), hcw⟩
  rw [hsum_w, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hinv : (i.factorial : ℝ)⁻¹ *
      (Finset.univ.filter fun w : Fin i → Fin d ↦ coordCounts w = s).card =
      (∏ j : Fin d, ((s j).factorial : ℝ))⁻¹ := eq_inv_of_mul_eq_one_left <| by
    have hc : ((Finset.univ.filter fun w : Fin i → Fin d ↦ coordCounts w = s).card : ℝ) *
        ∏ j : Fin d, ((s j).factorial : ℝ) = i.factorial := by
      exact_mod_cast card_filter_counts_mul_prod_factorial s (Finset.mem_filter.mp hs).2
    rw [mul_assoc, hc, inv_mul_cancel₀ (by positivity)]
  rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, hinv, ← mul_assoc]

/-- Multi-index Taylor polynomial equivalence for globally $C^k$ functions. -/
theorem taylorPolyOrder_eq_sum_multiIndex_of_contDiff {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ k f) (x y : EuclideanSpace ℝ (Fin d)) : taylorPolyOrder k f x y =
      ∑ s ∈ multiIndexFinset d k, ((∏ j : Fin d, ((s j).factorial : ℝ))⁻¹) *
        multiPartialDeriv s f x * ∏ j : Fin d, (y j - x j) ^ (s j) :=
  taylorPolyOrder_eq_sum_multiIndex hf.contDiffAt y

/-- Multi-index Taylor polynomial equivalence on an open set `U` where `f` is $C^k$. -/
theorem taylorPolyOrder_eq_sum_multiIndex_of_contDiffOn {k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ k f U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (y : EuclideanSpace ℝ (Fin d)) : taylorPolyOrder k f x y =
      ∑ s ∈ multiIndexFinset d k, ((∏ j : Fin d, ((s j).factorial : ℝ))⁻¹) *
        multiPartialDeriv s f x * ∏ j : Fin d, (y j - x j) ^ (s j) :=
  taylorPolyOrder_eq_sum_multiIndex (hf.contDiffAt (hU.mem_nhds hx)) y
end EuclideanSpace

namespace ProbabilityTheory
variable {d : ℕ}
/-- `f : EuclideanSpace ℝ (Fin d) → ℝ` is `(β, Kβ)`-Hölder smooth on `A` if `0 < β`, `0 ≤ Kβ`,
`ContDiffOn ℝ ⌊β⌋₊ f A`, and `|f y - taylorPolyOrder ⌊β⌋₊ f x y| ≤ Kβ * ‖x - y‖ ^ β`. -/
def IsHolderSmoothOn (β Kβ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < β ∧ 0 ≤ Kβ ∧ ContDiffOn ℝ ⌊β⌋₊ f A ∧
    ∀ x ∈ A, ∀ y ∈ A, |f y - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ f x y| ≤ Kβ * ‖x - y‖ ^ β

theorem isHolderSmoothOn_def (β Kβ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : IsHolderSmoothOn β Kβ f A = (0 < β ∧ 0 ≤ Kβ ∧
      ContDiffOn ℝ ⌊β⌋₊ f A ∧ ∀ x ∈ A, ∀ y ∈ A,
        |f y - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ f x y| ≤ Kβ * ‖x - y‖ ^ β) := by rfl
section HolderProps
variable {β Kβ K₁ K₂ : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
  {A B : Set (EuclideanSpace ℝ (Fin d))}
@[simp, grind =] theorem isHolderSmoothOn_iff : IsHolderSmoothOn β Kβ f A ↔ 0 < β ∧ 0 ≤ Kβ ∧
    ContDiffOn ℝ ⌊β⌋₊ f A ∧ ∀ x ∈ A, ∀ y ∈ A,
      |f y - EuclideanSpace.taylorPolyOrder ⌊β⌋₊ f x y| ≤ Kβ * ‖x - y‖ ^ β := by rfl

/-- Monotonicity of `IsHolderSmoothOn` in the Hölder constant `Kβ`. -/
theorem IsHolderSmoothOn.mono_const (h : IsHolderSmoothOn β K₁ f A) (hK : K₁ ≤ K₂) :
    IsHolderSmoothOn β K₂ f A := ⟨h.1, h.2.1.trans hK, h.2.2.1, fun _ hx _ hy ↦
  (h.2.2.2 _ hx _ hy).trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Monotonicity of `IsHolderSmoothOn` under shrinking the domain `A`. -/
theorem IsHolderSmoothOn.mono_set (h : IsHolderSmoothOn β Kβ f A) (hBA : B ⊆ A) :
    IsHolderSmoothOn β Kβ f B :=
  ⟨h.1, h.2.1, h.2.2.1.mono hBA, fun _ hx _ hy ↦ h.2.2.2 _ (hBA hx) _ (hBA hy)⟩

/-- Every constant function is `(β, Kβ)`-Hölder smooth on any set for `0 < β` and `0 ≤ Kβ`. -/
theorem isHolderSmoothOn_const (hβ : 0 < β) (hK : 0 ≤ Kβ) (c : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : IsHolderSmoothOn β Kβ (fun _ ↦ c) A :=
  ⟨hβ, hK, contDiffOn_const, fun _ _ _ _ ↦ by
    rw [EuclideanSpace.taylorPolyOrder_const, sub_self, abs_zero]; positivity⟩

/-- Negation preserves `IsHolderSmoothOn` unconditionally. -/
theorem IsHolderSmoothOn.neg (h : IsHolderSmoothOn β Kβ f A) : IsHolderSmoothOn β Kβ (-f) A :=
  ⟨h.1, h.2.1, h.2.2.1.neg, fun x hx y hy ↦ by rw [Pi.neg_apply,
    EuclideanSpace.taylorPolyOrder_neg, neg_sub_neg, abs_sub_comm]; exact h.2.2.2 x hx y hy⟩

/-- Sum of Hölder-smooth functions at points of ambient $C^{\lfloor\beta\rfloor}$ regularity. -/
theorem IsHolderSmoothOn.add (hf : IsHolderSmoothOn β K₁ f A) (hg : IsHolderSmoothOn β K₂ g A)
    (hfat : ∀ x ∈ A, ContDiffAt ℝ ⌊β⌋₊ f x) (hgat : ∀ x ∈ A, ContDiffAt ℝ ⌊β⌋₊ g x) :
    IsHolderSmoothOn β (K₁ + K₂) (f + g) A :=
  ⟨hf.1, add_nonneg hf.2.1 hg.2.1, hf.2.2.1.add hg.2.2.1, fun x hx y hy ↦ by
    rw [Pi.add_apply, EuclideanSpace.taylorPolyOrder_add (hfat x hx) (hgat x hx),
      add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.2.2.2 x hx y hy) (hg.2.2.2 x hx y hy))⟩

/-- On an open set, `IsHolderSmoothOn` is closed under addition. -/
theorem IsHolderSmoothOn.add_of_isOpen (hA : IsOpen A) (hf : IsHolderSmoothOn β K₁ f A)
    (hg : IsHolderSmoothOn β K₂ g A) : IsHolderSmoothOn β (K₁ + K₂) (f + g) A :=
  hf.add hg (fun _ hx ↦ hf.2.2.1.contDiffAt (hA.mem_nhds hx))
    (fun _ hx ↦ hg.2.2.1.contDiffAt (hA.mem_nhds hx))

/-- For `β < 1`, `IsHolderSmoothOn` is closed under addition on arbitrary sets. -/
theorem IsHolderSmoothOn.add_of_lt_one (hβ : β < 1) (hf : IsHolderSmoothOn β K₁ f A)
    (hg : IsHolderSmoothOn β K₂ g A) : IsHolderSmoothOn β (K₁ + K₂) (f + g) A :=
  ⟨hf.1, add_nonneg hf.2.1 hg.2.1, hf.2.2.1.add hg.2.2.1, fun x hx y hy ↦ by
    have h1 := hf.2.2.2 x hx y hy; have h2 := hg.2.2.2 x hx y hy
    rw [Nat.floor_eq_zero.mpr hβ, EuclideanSpace.taylorPolyOrder_zero] at h1 h2 ⊢
    simpa [add_sub_add_comm, add_mul] using (abs_add_le _ _).trans (add_le_add h1 h2)⟩

/-- Scalar multiple with ambient $C^{\lfloor\beta\rfloor}$ regularity. -/
theorem IsHolderSmoothOn.smul (hf : IsHolderSmoothOn β Kβ f A)
    (hfat : ∀ x ∈ A, ContDiffAt ℝ ⌊β⌋₊ f x) (c : ℝ) :
    IsHolderSmoothOn β (|c| * Kβ) (fun z ↦ c * f z) A :=
  ⟨hf.1, mul_nonneg (abs_nonneg c) hf.2.1, hf.2.2.1.const_smul c, fun x hx y hy ↦ by
    rw [EuclideanSpace.taylorPolyOrder_const_smul (hfat x hx), ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2.2.2 x hx y hy) (abs_nonneg c)⟩

/-- On an open set, `IsHolderSmoothOn` is closed under scalar multiplication. -/
theorem IsHolderSmoothOn.smul_of_isOpen (hA : IsOpen A) (hf : IsHolderSmoothOn β Kβ f A)
    (c : ℝ) : IsHolderSmoothOn β (|c| * Kβ) (fun z ↦ c * f z) A :=
  hf.smul (fun _ hx ↦ hf.2.2.1.contDiffAt (hA.mem_nhds hx)) c

/-- For `β < 1`, `IsHolderSmoothOn` is closed under scalar multiplication on arbitrary sets. -/
theorem IsHolderSmoothOn.smul_of_lt_one (hβ : β < 1) (hf : IsHolderSmoothOn β Kβ f A)
    (c : ℝ) : IsHolderSmoothOn β (|c| * Kβ) (fun z ↦ c * f z) A :=
  ⟨hf.1, mul_nonneg (abs_nonneg c) hf.2.1, hf.2.2.1.const_smul c, fun x hx y hy ↦ by
    have hfx := hf.2.2.2 x hx y hy; rw [Nat.floor_eq_zero.mpr hβ,
      EuclideanSpace.taylorPolyOrder_zero] at hfx ⊢
    simpa [← mul_sub, abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left hfx (abs_nonneg c)⟩
end HolderProps

/-- A function constant on open neighborhoods `U i ⊇ S i` of pairwise `δ`-separated sets `S i`
with cross-component difference bound `Kβ * δ ^ β` is `(β, Kβ)`-Hölder smooth on `⋃ i, S i`. -/
theorem IsHolderSmoothOn.piecewise_const_of_separated {ι : Type*} {β Kβ δ : ℝ}
    (hβ : 0 < β) (hKβ : 0 ≤ Kβ) (hδ : 0 ≤ δ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S U : ι → Set (EuclideanSpace ℝ (Fin d))} (hSU : ∀ i, S i ⊆ U i) (hU : ∀ i, IsOpen (U i))
    (hfc : ∀ i, ∃ c, ∀ x ∈ U i, f x = c) (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, δ ≤ ‖x - y‖)
    (hdiff : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, |f x - f y| ≤ Kβ * δ ^ β) :
    IsHolderSmoothOn β Kβ f (⋃ i, S i) := by
  refine ⟨hβ, hKβ, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; obtain ⟨c, hc⟩ := hfc i
    exact ((contDiffAt_const (c := c)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hU i).mem_nhds (hSU i hxi)) hc)).contDiffWithinAt
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ci, hci⟩ := hfc i; have hfev : f =ᶠ[𝓝 x] fun _ ↦ ci :=
      Filter.eventually_of_mem ((hU i).mem_nhds (hSU i hxi)) hci
    rw [EuclideanSpace.taylorPolyOrder_congr_nhds hfev y,
      EuclideanSpace.taylorPolyOrder_const, ← hfev.eq_of_nhds]
    by_cases hij : i = j
    · subst hij; rw [hci x (hSU i hxi), hci y (hSU i hyj), sub_self, abs_zero]; positivity
    · exact (abs_sub_comm (f y) (f x) ▸ hdiff i j hij x hxi y hyj).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ (hsep i j hij x hxi y hyj) hβ.le) hKβ)

/-- Specialization of `IsHolderSmoothOn.piecewise_const_of_separated` to closed balls
`Metric.closedBall (z i) ε` inside open balls `Metric.ball (z i) r` where `f` is constant. -/
theorem IsHolderSmoothOn.piecewise_const_of_closedBall {ι : Type*} {β Kβ δ ε r : ℝ}
    (hβ : 0 < β) (hKβ : 0 ≤ Kβ) (hδ : 0 ≤ δ) (hεr : ε < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {z : ι → EuclideanSpace ℝ (Fin d)}
    (hfc : ∀ i, ∃ c, ∀ x ∈ Metric.ball (z i) r, f x = c)
    (hsep : ∀ i j, i ≠ j → δ + 2 * ε ≤ ‖z i - z j‖)
    (hdiff : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (z i) ε,
      ∀ y ∈ Metric.closedBall (z j) ε, |f x - f y| ≤ Kβ * δ ^ β) :
    IsHolderSmoothOn β Kβ f (⋃ i, Metric.closedBall (z i) ε) :=
  IsHolderSmoothOn.piecewise_const_of_separated hβ hKβ hδ (U := fun i ↦ Metric.ball (z i) r)
    (fun i _ hx ↦ Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hεr))
    (fun _ ↦ Metric.isOpen_ball) hfc (fun i j hij x hx y hy ↦ by
      have hzx : ‖z i - x‖ ≤ ε := by simpa [dist_eq_norm, norm_sub_rev] using hx
      have hzy : ‖y - z j‖ ≤ ε := by simpa [dist_eq_norm] using hy
      linarith [hsep i j hij, norm_sub_le_norm_sub_add_norm_sub (z i) x (z j),
        norm_sub_le_norm_sub_add_norm_sub x y (z j)]) hdiff
end ProbabilityTheory

namespace MeasureTheory
variable {d : ℕ}
private lemma volume_box_pi (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ j, x j ∈ Set.Icc (a j) (b j)} =
      ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
  rw [← show (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun j ↦ Set.Icc (a j)
      (b j)) = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (a j) (b j)} by ext x; simp
        [Pi.le_def, forall_and],
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]; simp [Real.volume_Icc]

private lemma volume_symm_box_pi (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | ∀ j, y j ∈ Set.Icc (x j - s) (x j + s)} =
      ENNReal.ofReal ((2 * s) ^ d) := by
  rw [volume_box_pi, Finset.prod_congr rfl fun j _ ↦ congrArg ENNReal.ofReal
      (show x j + s - (x j - s) = 2 * s by ring), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hs)]

private lemma dist_le_sqrt_mul_of_coord_le {x y : EuclideanSpace ℝ (Fin d)}
    {s : ℝ} (hs : 0 ≤ s) (hxy : ∀ j, |y j - x j| ≤ s) : dist y x ≤ Real.sqrt d * s := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq hs, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.sqrt_le_sqrt <| by
    simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, Real.dist_eq] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ pow_le_pow_left₀ (abs_nonneg _) (hxy j) 2

private lemma closedBall_subset_symm_box (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Metric.closedBall x r ⊆ {y | ∀ j, y j ∈ Set.Icc (x j - r) (x j + r)} := fun y hy j ↦
  let h := abs_le.mp ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) j :
    |y j - x j| ≤ ‖y - x‖).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy))
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A Borel set `A ⊆ EuclideanSpace ℝ (Fin d)` is `(c₀, r₀)`-regular if `0 < c₀`, `0 < r₀`,
and `ENNReal.ofReal c₀ * volume (Metric.closedBall x r) ≤ volume (A ∩ Metric.closedBall x r)`. -/
def IsRegularSet (c₀ r₀ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < c₀ ∧ 0 < r₀ ∧ MeasurableSet A ∧ ∀ x ∈ A, ∀ r ∈ Set.Ioc 0 r₀,
    ENNReal.ofReal c₀ * volume (Metric.closedBall x r) ≤ volume (A ∩ Metric.closedBall x r)

theorem isRegularSet_def (c₀ r₀ : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsRegularSet c₀ r₀ A = (0 < c₀ ∧ 0 < r₀ ∧ MeasurableSet A ∧ ∀ x ∈ A, ∀ r ∈ Set.Ioc 0 r₀,
      ENNReal.ofReal c₀ * volume (Metric.closedBall x r) ≤
        volume (A ∩ Metric.closedBall x r)) := by rfl

section RegularProps
variable {c₀ c₀' r₀ r₀' : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
@[simp, grind =] theorem isRegularSet_iff : IsRegularSet c₀ r₀ A ↔ 0 < c₀ ∧ 0 < r₀ ∧
    MeasurableSet A ∧ ∀ x ∈ A, ∀ r ∈ Set.Ioc 0 r₀, ENNReal.ofReal c₀ *
      volume (Metric.closedBall x r) ≤ volume (A ∩ Metric.closedBall x r) := by rfl

/-- Monotonicity of `IsRegularSet` when decreasing `c₀`. -/
theorem IsRegularSet.mono_const (hA : IsRegularSet c₀ r₀ A) (hc' : 0 < c₀') (hcc' : c₀' ≤ c₀) :
    IsRegularSet c₀' r₀ A := ⟨hc', hA.2.1, hA.2.2.1, fun _ hx _ hr ↦
  (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcc') bot_le).trans (hA.2.2.2 _ hx _ hr)⟩

/-- Monotonicity of `IsRegularSet` when shrinking `r₀`. -/
theorem IsRegularSet.mono_radius (hA : IsRegularSet c₀ r₀ A) (hr' : 0 < r₀') (hrr' : r₀' ≤ r₀) :
    IsRegularSet c₀ r₀' A :=
  ⟨hA.1, hr', hA.2.2.1, fun _ hx _ hr ↦ hA.2.2.2 _ hx _ ⟨hr.1, hr.2.trans hrr'⟩⟩

private lemma volume_closedBall_pos_and_ne_top (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : 0 < volume (Metric.closedBall x r) ∧ volume (Metric.closedBall x r) ≠ ⊤ :=
  let s : ℝ := r / ((d : ℝ) + 1); have hs : 0 < s := by positivity
  ⟨lt_of_lt_of_le (by rw [volume_symm_box_pi x hs.le, ENNReal.ofReal_pos]; positivity)
    (measure_mono fun y hy ↦ Metric.mem_closedBall.mpr ((dist_le_sqrt_mul_of_coord_le hs.le
      fun j ↦ abs_le.mpr ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩).trans
        ((mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
          ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) d]⟩ :
            Real.sqrt d ≤ (d : ℝ) + 1) hs.le).trans_eq (by dsimp only [s]; field_simp)))),
    ne_top_of_le_ne_top (volume_symm_box_pi x hr.le ▸ ENNReal.ofReal_ne_top)
      (measure_mono (closedBall_subset_symm_box x r))⟩

/-- Every nonempty regular set satisfies `c₀ ≤ 1`. -/
theorem IsRegularSet.le_one_of_nonempty (hA : IsRegularSet c₀ r₀ A) (hne : A.Nonempty) :
    c₀ ≤ 1 := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨hp, ht⟩ := volume_closedBall_pos_and_ne_top x hA.2.1
  exact ENNReal.ofReal_le_one.mp ((ENNReal.mul_le_mul_iff_left hp.ne' ht).mp <|
    (hA.2.2.2 x hx r₀ ⟨hA.2.1, le_rfl⟩).trans
      (by rw [one_mul]; exact measure_mono inter_subset_right))

/-- Every nonempty regular set has strictly positive Lebesgue volume. -/
theorem IsRegularSet.volume_pos_of_nonempty (hA : IsRegularSet c₀ r₀ A) (hne : A.Nonempty) :
    0 < volume A := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨hp, _⟩ := volume_closedBall_pos_and_ne_top x hA.2.1
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hA.1).ne' hp.ne')
    ((hA.2.2.2 x hx r₀ ⟨hA.2.1, le_rfl⟩).trans (measure_mono inter_subset_left))
end RegularProps
end MeasureTheory

namespace ProbabilityTheory
variable {d : ℕ}
/-- A Borel probability measure `P` on `EuclideanSpace ℝ (Fin d)` has strong density
`(c₀, r₀, μmin, μmax)` via a compact `(c₀, r₀)`-regular set `A` and density `pX` on `A`. -/
def HasStrongDensity (c₀ r₀ μmin μmax : ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ ∃ (A : Set (EuclideanSpace ℝ (Fin d)))
    (pX : EuclideanSpace ℝ (Fin d) → ℝ), IsCompact A ∧ MeasureTheory.IsRegularSet c₀ r₀ A ∧
      (P = volume.withDensity fun x ↦ ENNReal.ofReal (pX x)) ∧ (∀ x ∉ A, pX x = 0) ∧
      (∀ x ∈ A, μmin ≤ pX x ∧ pX x ≤ μmax) ∧ Measurable pX

theorem hasStrongDensity_def (c₀ r₀ μmin μmax : ℝ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    HasStrongDensity c₀ r₀ μmin μmax P = (IsProbabilityMeasure P ∧
      ∃ (A : Set (EuclideanSpace ℝ (Fin d))) (pX : EuclideanSpace ℝ (Fin d) → ℝ),
        IsCompact A ∧ MeasureTheory.IsRegularSet c₀ r₀ A ∧
          (P = volume.withDensity fun x ↦ ENNReal.ofReal (pX x)) ∧ (∀ x ∉ A, pX x = 0) ∧
          (∀ x ∈ A, μmin ≤ pX x ∧ pX x ≤ μmax) ∧ Measurable pX) := by rfl

section StrongDensityProps
variable {c₀ c₀' r₀ r₀' μmin μmin' μmax μmax' : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))}
@[simp, grind =] theorem hasStrongDensity_iff : HasStrongDensity c₀ r₀ μmin μmax P ↔
    IsProbabilityMeasure P ∧ ∃ (A : Set (EuclideanSpace ℝ (Fin d)))
      (pX : EuclideanSpace ℝ (Fin d) → ℝ), IsCompact A ∧ MeasureTheory.IsRegularSet c₀ r₀ A ∧
        (P = volume.withDensity fun x ↦ ENNReal.ofReal (pX x)) ∧ (∀ x ∉ A, pX x = 0) ∧
        (∀ x ∈ A, μmin ≤ pX x ∧ pX x ≤ μmax) ∧ Measurable pX := by rfl

/-- Support-like properties of the compact regular witness `(A, pX)` under `HasStrongDensity`. -/
theorem HasStrongDensity.exists_support_witness (hP : HasStrongDensity c₀ r₀ μmin μmax P) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin d))) (pX : EuclideanSpace ℝ (Fin d) → ℝ),
      IsCompact A ∧ MeasureTheory.IsRegularSet c₀ r₀ A ∧
        (P = volume.withDensity fun x ↦ ENNReal.ofReal (pX x)) ∧ (∀ x ∉ A, pX x = 0) ∧
        (∀ x ∈ A, μmin ≤ pX x ∧ pX x ≤ μmax) ∧ Measurable pX ∧ P Aᶜ = 0 ∧ P A = 1 ∧
        A.Nonempty ∧ 0 < volume A ∧ volume A ≠ ⊤ ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), P S ≤ ENNReal.ofReal μmax * volume S) ∧
        (0 ≤ μmin → ∀ x ∈ A, ∀ r ∈ Set.Ioc 0 r₀,
          ENNReal.ofReal (μmin * c₀) * volume (Metric.closedBall x r) ≤
            P (Metric.closedBall x r)) := by
  rcases hP with ⟨_, A, pX, hAcomp, hAreg, hPeq, hpzero, hpbounds, hpmeas⟩
  have hP_compl : P Aᶜ = 0 := by
    rw [hPeq, withDensity_apply _ hAreg.2.2.1.compl, lintegral_eq_zero_iff hpmeas.ennreal_ofReal]
    filter_upwards [ae_restrict_mem hAreg.2.2.1.compl] with x hx; simp [hpzero x hx]
  have hPA : P A = 1 := (prob_compl_eq_zero_iff (μ := P) hAreg.2.2.1).mp hP_compl
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hPA
  refine ⟨A, pX, hAcomp, hAreg, hPeq, hpzero, hpbounds, hpmeas, hP_compl, hPA, hAne,
    hAreg.volume_pos_of_nonempty hAne, hAcomp.measure_lt_top.ne, fun S ↦ ?_,
    fun hmin x hx r hr ↦ ?_⟩
  · rw [hPeq, withDensity_apply']; classical
    exact (lintegral_mono fun x ↦ if hx : x ∈ A then
      ENNReal.ofReal_le_ofReal (hpbounds x hx).2 else by simp [hpzero x hx]).trans_eq
      (by rw [lintegral_const, Measure.restrict_apply_univ])
  · rw [ENNReal.ofReal_mul hmin, mul_assoc]
    refine ((mul_le_mul_of_nonneg_left (hAreg.2.2.2 x hx r hr) bot_le).trans ?_).trans
      (measure_mono (inter_subset_right (s := A)))
    rw [← setLIntegral_const, hPeq, withDensity_apply']
    exact setLIntegral_mono_ae' (hAreg.2.2.1.inter isClosed_closedBall.measurableSet)
      (Filter.Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal (hpbounds y hy.1).1)

/-- Under `HasStrongDensity c₀ r₀ μmin μmax P`, necessarily `μmin ≤ μmax`. -/
theorem HasStrongDensity.le_max (hP : HasStrongDensity c₀ r₀ μmin μmax P) : μmin ≤ μmax :=
  let ⟨_, _, _, _, _, _, hb, _, _, _, ⟨x, hx⟩, _⟩ := hP.exists_support_witness
  (hb x hx).1.trans (hb x hx).2

/-- Under `HasStrongDensity c₀ r₀ μmin μmax P`, necessarily `0 < μmax`. -/
theorem HasStrongDensity.max_pos (hP : HasStrongDensity c₀ r₀ μmin μmax P) : 0 < μmax := by
  obtain ⟨A, _, _, _, _, _, _, _, _, hPA, _, _, _, hu, _⟩ := hP.exists_support_witness
  by_contra hle; have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal μmax * volume A := hPA ▸ hu A
  simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] at h1

/-- Under `HasStrongDensity c₀ r₀ μmin μmax P`, the regularity constant satisfies `c₀ ≤ 1`. -/
theorem HasStrongDensity.c₀_le_one (hP : HasStrongDensity c₀ r₀ μmin μmax P) : c₀ ≤ 1 :=
  let ⟨_, _, _, hr, _, _, _, _, _, _, hne, _⟩ := hP.exists_support_witness
  hr.le_one_of_nonempty hne

/-- Monotonicity of `HasStrongDensity` in `[μmin, μmax]`. -/
theorem HasStrongDensity.mono_bounds (hP : HasStrongDensity c₀ r₀ μmin μmax P)
    (hmin : μmin' ≤ μmin) (hmax : μmax ≤ μmax') : HasStrongDensity c₀ r₀ μmin' μmax' P :=
  let ⟨h1, A, p, h2, h3, h4, h5, hb, h6⟩ := hP
  ⟨h1, A, p, h2, h3, h4, h5, fun x hx ↦ ⟨hmin.trans (hb x hx).1, (hb x hx).2.trans hmax⟩, h6⟩

/-- Monotonicity of `HasStrongDensity` in `(c₀, r₀)`. -/
theorem HasStrongDensity.mono_regularity (hP : HasStrongDensity c₀ r₀ μmin μmax P)
    (hc' : 0 < c₀') (hcc' : c₀' ≤ c₀) (hr' : 0 < r₀') (hrr' : r₀' ≤ r₀) :
    HasStrongDensity c₀' r₀' μmin μmax P := let ⟨h1, A, p, h2, h3, h4, h5, hb, h6⟩ := hP
  ⟨h1, A, p, h2, (h3.mono_const hc' hcc').mono_radius hr' hrr', h4, h5, hb, h6⟩
end StrongDensityProps
end ProbabilityTheory

namespace EuclideanSpace
/-- The closed unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

theorem closedUnitCube_def (d : ℕ) :
    closedUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_closedUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedUnitCube d ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `EuclideanSpace.closedUnitCube d` is closed. -/
theorem isClosed_closedUnitCube (d : ℕ) : IsClosed (closedUnitCube d) :=
  (show closedUnitCube d = ⋂ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Set.Icc 0 1 by
    ext x; simp) ▸ isClosed_iInter fun j ↦
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

/-- `EuclideanSpace.closedUnitCube d` is Borel measurable. -/
theorem measurableSet_closedUnitCube (d : ℕ) : MeasurableSet (closedUnitCube d) :=
  (isClosed_closedUnitCube d).measurableSet

/-- `EuclideanSpace.closedUnitCube d` is compact. -/
theorem isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedUnitCube d) (Metric.isBounded_iff.mpr
    ⟨Real.sqrt d, fun x hx y hy ↦ by
      rw [dist_comm, ← mul_one (Real.sqrt d)]
      refine MeasureTheory.dist_le_sqrt_mul_of_coord_le zero_le_one fun j ↦ ?_
      have h1 := Set.mem_Icc.mp (mem_closedUnitCube.mp hx j)
      have h2 := Set.mem_Icc.mp (mem_closedUnitCube.mp hy j)
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩)

/-- The Lebesgue volume of `EuclideanSpace.closedUnitCube d` equals `1`. -/
@[simp] theorem volume_closedUnitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (closedUnitCube d) = 1 := by
  rw [closedUnitCube_def, MeasureTheory.volume_box_pi]; simp

/-- `EuclideanSpace.closedUnitCube d` is `(((4 * Real.sqrt d)⁻¹) ^ d, 1)`-regular for `d : ℕ`. -/
theorem isRegularSet_closedUnitCube (d : ℕ) :
    MeasureTheory.IsRegularSet (((4 * Real.sqrt d)⁻¹) ^ d) 1 (closedUnitCube d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨by norm_num, one_pos, measurableSet_closedUnitCube 0, fun _ _ _ _ ↦ by
      simp [show closedUnitCube 0 = Set.univ from Set.eq_univ_of_forall fun _ j ↦ j.elim0]⟩
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hc₀ : 0 < ((4 * Real.sqrt d)⁻¹) ^ d := by positivity
  refine ⟨hc₀, one_pos, measurableSet_closedUnitCube d, fun x hx r hr ↦ ?_⟩
  have hx' := mem_closedUnitCube.mp hx; let s : ℝ := r / (2 * Real.sqrt d)
  have hs0 : 0 < s := div_pos hr.1 (by positivity)
  have hs_half : s ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr <| by
    nlinarith [hr.2, Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd)]
  let a (j : Fin d) := if x j ≤ 1 / 2 then x j else x j - s
  let b (j : Fin d) := if x j ≤ 1 / 2 then x j + s else x j
  let box : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j, y j ∈ Set.Icc (a j) (b j)}
  refine ((mul_le_mul_of_nonneg_left (measure_mono (MeasureTheory.closedBall_subset_symm_box x r))
    bot_le).trans_eq ?_).trans (measure_mono (s := box) <| subset_inter (fun y hy j ↦ ?_)
      fun y hy ↦ Metric.mem_closedBall.mpr ?_)
  · rw [MeasureTheory.volume_symm_box_pi x hr.1.le, ← ENNReal.ofReal_mul hc₀.le,
      MeasureTheory.volume_box_pi, Finset.prod_congr rfl fun j _ ↦ congrArg ENNReal.ofReal
        (by dsimp [a, b]; split_ifs <;> ring : b j - a j = s), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hs0.le]
    congr 2; dsimp only [s]; rw [← mul_pow]; congr 1; field_simp [hsd.ne']; ring
  · have h1 := hy j; dsimp only [a, b] at h1
    split_ifs at h1 <;> [exact ⟨(hx' j).1.trans h1.1, by linarith [h1.2]⟩;
      exact ⟨by linarith [h1.1], h1.2.trans (hx' j).2⟩]
  · refine (MeasureTheory.dist_le_sqrt_mul_of_coord_le hs0.le fun j ↦ ?_).trans <| by
      rw [show Real.sqrt d * s = r / 2 by dsimp only [s]; field_simp [hsd.ne']]; linarith [hr.1]
    have h1 := hy j; dsimp only [a, b] at h1
    split_ifs at h1 <;> exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- The uniform probability measure `volume.restrict (closedUnitCube d)` satisfies
`HasStrongDensity` with `c₀ = ((4 * Real.sqrt d)⁻¹) ^ d`, `r₀ = 1`, `μmin = 1`, `μmax = 1`. -/
theorem hasStrongDensity_restrict_closedUnitCube (d : ℕ) :
    ProbabilityTheory.HasStrongDensity (((4 * Real.sqrt d)⁻¹) ^ d) 1 1 1
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (closedUnitCube d)) :=
  let pX : EuclideanSpace ℝ (Fin d) → ℝ := (closedUnitCube d).indicator (fun _ ↦ 1)
  ⟨⟨by rw [Measure.restrict_apply_univ, volume_closedUnitCube]⟩, closedUnitCube d, pX,
    isCompact_closedUnitCube d, isRegularSet_closedUnitCube d, by
      rw [← withDensity_indicator_one (measurableSet_closedUnitCube d)]
      congr 1; ext x; by_cases hx : x ∈ closedUnitCube d <;> simp [pX, hx],
    fun x hx ↦ by simp [pX, hx], fun x hx ↦ by simp [pX, hx],
    measurable_const.indicator (measurableSet_closedUnitCube d)⟩
end EuclideanSpace

namespace ProbabilityTheory
/-- Nontrivial `IsHolderSmoothOn` witness: for `d ≥ 1`, $x \mapsto x_0^2$ is $(3/2, 1)$-Hölder
smooth on the closed unit cube $[0, 1]^d$. -/
theorem isHolderSmoothOn_coord_sq_closedUnitCube {d : ℕ} (hd : 1 ≤ d) :
    IsHolderSmoothOn (3 / 2) 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ (x ⟨0, hd⟩) ^ 2)
      (EuclideanSpace.closedUnitCube d) := by
  let j0 : Fin d := ⟨0, hd⟩; let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j0
  have hfl : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  refine ⟨by norm_num, zero_le_one, by simpa [pow_two, L] using
    ((L.contDiff.mul L.contDiff).of_le le_top).contDiffOn, fun x hx y hy ↦ ?_⟩
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (z j0) ^ 2) x = (2 * x j0) • L := by
    simpa [pow_two, L, two_mul, add_smul] using
      ((L.hasFDerivAt (x := x)).fun_mul L.hasFDerivAt).fderiv
  rw [hfl, EuclideanSpace.taylorPolyOrder_succ 0, EuclideanSpace.taylorPolyOrder_zero,
    iteratedFDeriv_one_apply, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hfd,
    smul_apply, smul_eq_mul, show L (y - x) = y j0 - x j0 by simp [L, PiLp.sub_apply],
    show (y j0) ^ 2 - ((x j0) ^ 2 + 2 * x j0 * (y j0 - x j0)) = (y j0 - x j0) ^ 2 by ring,
    abs_sq, one_mul]
  have h1 := Set.mem_Icc.mp (EuclideanSpace.mem_closedUnitCube.mp hx j0)
  have h2 := Set.mem_Icc.mp (EuclideanSpace.mem_closedUnitCube.mp hy j0)
  have habs : |y j0 - x j0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ((Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) habs (by norm_num)
    (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans' (by rw [Real.rpow_two, sq_abs])).trans
    (Real.rpow_le_rpow (abs_nonneg _) (by
      simpa [Real.norm_eq_abs, abs_sub_comm] using PiLp.norm_apply_le (x - y) j0) (by norm_num))
end ProbabilityTheory
end
