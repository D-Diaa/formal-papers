module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Cauchy Interpolation Remainder and Chebyshev Zero-Node Error Bounds

This module establishes the classical univariate Cauchy remainder theorem for polynomial
interpolation via iterated Rolle's theorem, extends the resulting uniform remainder bound to
functions taking values in arbitrary real normed spaces via Hahn-Banach duality, specializes the
bound to first-kind Chebyshev zero nodes via the explicit monic Chebyshev nodal identity, and
verifies polynomial exactness and sharp attainment witnesses.

## Main declarations

* `Lagrange.exists_iteratedDerivWithin_eq_zero_of_zeroOn` and
  `Lagrange.exists_iteratedDeriv_eq_zero_of_zeroOn`: iterated Rolle's theorem on finite subsets of
  `Set.Icc a b` for `ContDiffOn ℝ`.
* `Lagrange.exists_iteratedDeriv_eq_lagrange_remainder`: univariate Cauchy interpolation remainder
  `f t - (interpolate Finset.univ x (fun j ↦ f (x j))).eval t =`
  `(iteratedDeriv (N + 1) f ξ / (N + 1)!) * (nodal Finset.univ x).eval t`.
* `Lagrange.abs_sub_eval_interpolate_le`: scalar Cauchy interpolation error bound from an
  `(N + 1)`-st derivative bound on `Set.Ioo a b` (or `Set.Icc a b`).
* `Lagrange.norm_sub_interpolate_le`: normed-space vector extension for `f : ℝ → E` with
  `ContDiffOn ℝ (N + 1) f (Set.Icc a b)` and `‖iteratedDeriv (N + 1) f τ‖ ≤ M`.
* `Polynomial.Chebyshev.nodal_chebyshevZeroNode_eq`: exact algebraic identity
  `Lagrange.nodal Finset.univ (chebyshevZeroNode N) =`
  `(1 / (2 : ℝ) ^ N) • Polynomial.Chebyshev.T ℝ (N + 1)`.
* `Polynomial.Chebyshev.abs_eval_nodal_chebyshevZeroNode_le`: uniform nodal bound
  `|(Lagrange.nodal Finset.univ (chebyshevZeroNode N)).eval t| ≤ 1 / (2 : ℝ) ^ N` on `[-1, 1]`.
* `Polynomial.Chebyshev.abs_sub_eval_chebyshevZeroInterpolant_le` and
  `Polynomial.Chebyshev.norm_sub_chebyshevZeroInterpolant_le`: scalar and normed-space Chebyshev
  zero-node interpolation error bounds `M / ((2 : ℝ) ^ N * (N + 1)!)`.
* `Lagrange.eval_interpolate_id_eq` and `Polynomial.Chebyshev.chebyshevZeroInterpolant_sq_witness`:
  exact polynomial reproduction witness and sharp quadratic attainment witness at `N = 1`.
-/

public section

open scoped ContDiff Polynomial

namespace Lagrange

private lemma exists_zeroOn_deriv_finset {a b : ℝ} {s : Finset ℝ} {k : ℕ}
    (hs_sub : (s : Set ℝ) ⊆ Set.Icc a b) (hs_card : s.card = k + 2) {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Set.Icc a b)) (hg_zero : ∀ z ∈ s, g z = 0) :
    ∃ t : Finset ℝ, (t : Set ℝ) ⊆ Set.Ioo a b ∧ t.card = k + 1 ∧
      ∀ z ∈ t, deriv g z = 0 := by
  classical
  let e : Fin (k + 2) ≃o s := s.orderIsoOfFin hs_card
  let x : Fin (k + 2) → ℝ := fun i ↦ (e i).1
  have hx_strict : StrictMono x := fun i j hij ↦ by
    change (e i).1 < (e j).1
    exact e.strictMono hij
  have hx_mem : ∀ i : Fin (k + 2), x i ∈ Set.Icc a b := fun i ↦ hs_sub (e i).2
  have hx_zero : ∀ i : Fin (k + 2), g (x i) = 0 := fun i ↦ hg_zero (e i).1 (e i).2
  have hchoice : ∀ i : Fin (k + 1),
      ∃ c : ℝ, x i.castSucc < c ∧ c < x i.succ ∧ deriv g c = 0 := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_strict i.castSucc_lt_succ
    have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2
    have hcont : ContinuousOn g (Set.Icc (x i.castSucc) (x i.succ)) :=
      (hg_diff.mono hsub).continuousOn
    have heq : g (x i.castSucc) = g (x i.succ) := by
      rw [hx_zero i.castSucc, hx_zero i.succ]
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hlt hcont heq
    exact ⟨c, hc.1, hc.2, hderiv⟩
  choose c hc_gt hc_lt hc_deriv using hchoice
  have hc_strict : StrictMono c := by
    intro i j hij
    have hij_le : i.succ ≤ j.castSucc := by
      change i.1 + 1 ≤ j.1
      omega
    have h1 : c i < x i.succ := hc_lt i
    have h2 : x i.succ ≤ x j.castSucc := hx_strict.monotone hij_le
    have h3 : x j.castSucc < c j := hc_gt j
    exact h1.trans_le (h2.trans h3.le)
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    have ha : a < c i := (hx_mem i.castSucc).1.trans_lt (hc_gt i)
    have hb : c i < b := (hc_lt i).trans_le (hx_mem i.succ).2
    exact ⟨ha, hb⟩
  · rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_univ, Fintype.card_fin]
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hc_deriv i

private lemma contDiffOn_derivWithin_Icc {a b : ℝ} (hab : a < b) {k : ℕ} {h : ℝ → ℝ}
    (hh_cd : ContDiffOn ℝ (k + 1 : ℕ) h (Set.Icc a b)) :
    ContDiffOn ℝ k (derivWithin h (Set.Icc a b)) (Set.Icc a b) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
  have hk_iff := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mp hh_cd
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 := hk_iff.1 (j + 1) (by omega)
    rw [iteratedDerivWithin_succ'] at h1
    exact h1
  · have h2 := hk_iff.2 (j + 1) (by omega)
    rw [iteratedDerivWithin_succ'] at h2
    exact h2

private lemma exists_iteratedDeriv_eq_zero_of_zeroOn_Ioo {a b : ℝ} (hab : a < b) :
    ∀ (m : ℕ) (u : Finset ℝ) (h : ℝ → ℝ), (u : Set ℝ) ⊆ Set.Ioo a b → u.card = m + 1 →
      ContDiffOn ℝ m h (Set.Icc a b) → (∀ z ∈ u, h z = 0) →
      ∃ ξ ∈ Set.Ioo a b, iteratedDeriv m h ξ = 0 := by
  intro m
  induction m with
  | zero =>
    intro u h hu_ioo hu_c _ hu_z
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
    exact ⟨z, hu_ioo hz, by simpa using hu_z z hz⟩
  | succ m ih =>
    intro u h hu_ioo hu_c hh_cd hu_z
    have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hh_diff : DifferentiableOn ℝ h (Set.Icc a b) := by
      have hm0 : ((0 : ℕ) : WithTop ℕ∞) < ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.succ_pos m
      simpa using hh_cd.differentiableOn_iteratedDerivWithin hm0 hu
    obtain ⟨v, hv_ioo, hv_card, hv_deriv⟩ :=
      exists_zeroOn_deriv_finset (hu_ioo.trans Set.Ioo_subset_Icc_self) hu_c hh_diff hu_z
    let h1 : ℝ → ℝ := derivWithin h (Set.Icc a b)
    have hh1_cd : ContDiffOn ℝ m h1 (Set.Icc a b) := contDiffOn_derivWithin_Icc hab hh_cd
    have hv_h1_zero : ∀ z ∈ v, h1 z = 0 := by
      intro z hz
      have hnhds : Set.Icc a b ∈ nhds z :=
        mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hv_ioo hz⟩
      change derivWithin h (Set.Icc a b) z = 0
      rw [derivWithin_of_mem_nhds hnhds]
      exact hv_deriv z hz
    obtain ⟨ξ, hξ_ioo, hξ_eq⟩ := ih v h1 hv_ioo hv_card hh1_cd hv_h1_zero
    refine ⟨ξ, hξ_ioo, ?_⟩
    have hξ_nhds : Set.Icc a b ∈ nhds ξ :=
      mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hξ_ioo⟩
    have hev : h1 =ᶠ[nhds ξ] deriv h := by
      filter_upwards [eventually_mem_nhds_iff.mpr hξ_nhds] with y hy
      exact derivWithin_of_mem_nhds hy
    have heq_deriv := (hev.iteratedDeriv m).eq_of_nhds
    rw [iteratedDeriv_succ', ← heq_deriv]
    exact hξ_eq

/-- **Iterated Rolle's theorem on open interiors**: if `g : ℝ → ℝ` is `C^(k + 1)` on
`Set.Icc a b` and vanishes on `s ⊆ Set.Icc a b` of cardinality `k + 2` with `a < b`, then there
exists `ξ ∈ Set.Ioo a b` such that `iteratedDeriv (k + 1) g ξ = 0`. -/
theorem exists_iteratedDeriv_eq_zero_of_zeroOn {a b : ℝ} (hab : a < b) (k : ℕ) (s : Finset ℝ)
    (g : ℝ → ℝ) (hs_sub : (s : Set ℝ) ⊆ Set.Icc a b) (hs_card : s.card = k + 2)
    (hg_cd : ContDiffOn ℝ (k + 1 : ℕ) g (Set.Icc a b)) (hg_zero : ∀ z ∈ s, g z = 0) :
    ∃ ξ ∈ Set.Ioo a b, iteratedDeriv (k + 1) g ξ = 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hg_diff : DifferentiableOn ℝ g (Set.Icc a b) := by
    have hk0 : ((0 : ℕ) : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_pos k
    simpa using hg_cd.differentiableOn_iteratedDerivWithin hk0 hu
  obtain ⟨t, ht_sub, ht_card, ht_deriv⟩ :=
    exists_zeroOn_deriv_finset hs_sub hs_card hg_diff hg_zero
  let g1 : ℝ → ℝ := derivWithin g (Set.Icc a b)
  have hg1_cd : ContDiffOn ℝ k g1 (Set.Icc a b) := contDiffOn_derivWithin_Icc hab hg_cd
  have ht_g1_zero : ∀ z ∈ t, g1 z = 0 := by
    intro z hz
    have hnhds : Set.Icc a b ∈ nhds z :=
      mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht_sub hz⟩
    change derivWithin g (Set.Icc a b) z = 0
    rw [derivWithin_of_mem_nhds hnhds]
    exact ht_deriv z hz
  obtain ⟨ξ, hξ_ioo, hξ_eq⟩ :=
    exists_iteratedDeriv_eq_zero_of_zeroOn_Ioo hab k t g1 ht_sub ht_card hg1_cd ht_g1_zero
  refine ⟨ξ, hξ_ioo, ?_⟩
  have hξ_nhds : Set.Icc a b ∈ nhds ξ :=
    mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hξ_ioo⟩
  have hev : g1 =ᶠ[nhds ξ] deriv g := by
    filter_upwards [eventually_mem_nhds_iff.mpr hξ_nhds] with y hy
    exact derivWithin_of_mem_nhds hy
  have heq_deriv := (hev.iteratedDeriv k).eq_of_nhds
  rw [iteratedDeriv_succ', ← heq_deriv]
  exact hξ_eq

/-- **Iterated Rolle's theorem on compact intervals**: if `g : ℝ → ℝ` is `C^k` on `Set.Icc a b`
and vanishes on a finite subset `s ⊆ Set.Icc a b` of cardinality `k + 1` with `a < b`, then there
exists `ξ ∈ Set.Icc a b` such that `iteratedDerivWithin k g (Set.Icc a b) ξ = 0`. -/
theorem exists_iteratedDerivWithin_eq_zero_of_zeroOn {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) (s : Finset ℝ) (g : ℝ → ℝ), (s : Set ℝ) ⊆ Set.Icc a b → s.card = k + 1 →
      ContDiffOn ℝ k g (Set.Icc a b) → (∀ z ∈ s, g z = 0) →
      ∃ ξ ∈ Set.Icc a b, iteratedDerivWithin k g (Set.Icc a b) ξ = 0 := by
  intro k
  cases k with
  | zero =>
    intro s g hs_sub hs_card _ hg_zero
    classical
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact ⟨z, hs_sub hz, by simpa using hg_zero z hz⟩
  | succ k =>
    intro s g hs_sub hs_card hg_cd hg_zero
    obtain ⟨ξ, hξ_ioo, hξ_eq⟩ :=
      exists_iteratedDeriv_eq_zero_of_zeroOn hab k s g hs_sub hs_card hg_cd hg_zero
    have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hξ_nhds : Set.Icc a b ∈ nhds ξ :=
      mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hξ_ioo⟩
    have hg_at : ContDiffAt ℝ (k + 1 : ℕ) g ξ := hg_cd.contDiffAt hξ_nhds
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ_ioo, ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hg_at (Set.Ioo_subset_Icc_self hξ_ioo)]
    exact hξ_eq

private lemma iteratedDeriv_zero_of_natDegree_le (p : ℝ[X]) {k : ℕ} (hk : p.natDegree < k)
    (ξ : ℝ) : iteratedDeriv k (fun y ↦ p.eval y) ξ = 0 := by
  rw [Polynomial.iteratedDeriv, Polynomial.iterate_derivative_eq_zero hk]
  simp

private lemma iteratedDeriv_nodal_eq_factorial {N : ℕ} (x : Fin (N + 1) → ℝ) (ξ : ℝ) :
    iteratedDeriv (N + 1) (fun y ↦ (Lagrange.nodal Finset.univ x).eval y) ξ =
      ((N + 1).factorial : ℝ) := by
  let w : ℝ[X] := Lagrange.nodal Finset.univ x
  have hdeg : w.natDegree = N + 1 := by
    simp [w]
  have hmonic : w.Monic := Lagrange.nodal_monic
  have hhasse : w.hasseDeriv (N + 1) = Polynomial.C 1 := by
    have h := Polynomial.hasseDeriv_natDegree_eq_C (f := w)
    rwa [hdeg, hmonic.leadingCoeff] at h
  rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, hhasse]
  simp

/-- **Univariate Cauchy interpolation remainder theorem**: for `a < b`, pairwise distinct nodes
`x : Fin (N + 1) → ℝ` in `Set.Icc a b`, `f : ℝ → ℝ` with `ContDiffOn ℝ (N + 1) f (Set.Icc a b)`,
and any `t ∈ Set.Icc a b`, there exists `ξ ∈ Set.Ioo a b` such that
`f t - (Lagrange.interpolate Finset.univ x (fun j ↦ f (x j))).eval t =`
`(iteratedDeriv (N + 1) f ξ / ((N + 1).factorial : ℝ)) * (Lagrange.nodal Finset.univ x).eval t`.
-/
theorem exists_iteratedDeriv_eq_lagrange_remainder {a b : ℝ} (hab : a < b) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx_mem : ∀ j, x j ∈ Set.Icc a b) (hx_inj : Function.Injective x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Icc a b)) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b,
      f t - (Lagrange.interpolate Finset.univ x (fun j ↦ f (x j))).eval t =
        (iteratedDeriv (N + 1) f ξ / ((N + 1).factorial : ℝ)) *
          (Lagrange.nodal Finset.univ x).eval t := by
  classical
  let p : ℝ[X] := Lagrange.interpolate Finset.univ x (fun j ↦ f (x j))
  let w : ℝ[X] := Lagrange.nodal Finset.univ x
  by_cases ht_node : ∃ j, t = x j
  · obtain ⟨j, rfl⟩ := ht_node
    have hp_eval : p.eval (x j) = f (x j) :=
      Lagrange.eval_interpolate_at_node (fun j ↦ f (x j)) hx_inj.injOn (Finset.mem_univ j)
    have hw_eval : w.eval (x j) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ j)
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    change f (x j) - p.eval (x j) = _
    rw [hp_eval, sub_self]
    change 0 = _ * w.eval (x j)
    rw [hw_eval, mul_zero]
  · have ht_ne : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), t ≠ x j := fun j _ h ↦
      ht_node ⟨j, h⟩
    have hw_ne : w.eval t ≠ 0 := Lagrange.eval_nodal_not_at_node ht_ne
    let K : ℝ := (f t - p.eval t) / w.eval t
    let g : ℝ → ℝ := fun s ↦ f s - p.eval s - K * w.eval s
    let sNodes : Finset ℝ := Finset.univ.image x
    have hsNodes_card : sNodes.card = N + 1 := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    have ht_notMem : t ∉ sNodes := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ht_ne j (Finset.mem_univ j) hj.symm
    let sAll : Finset ℝ := insert t sNodes
    have hsAll_card : sAll.card = N + 2 := by
      rw [Finset.card_insert_of_notMem ht_notMem, hsNodes_card]
    have hsAll_sub : (sAll : Set ℝ) ⊆ Set.Icc a b := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ht
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz'
        exact hx_mem j
    have hg_zero : ∀ z ∈ sAll, g z = 0 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp [g, K, hw_ne]
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz'
        have hp_eval : p.eval (x j) = f (x j) :=
          Lagrange.eval_interpolate_at_node (fun j ↦ f (x j)) hx_inj.injOn (Finset.mem_univ j)
        have hw_eval : w.eval (x j) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ j)
        change f (x j) - p.eval (x j) - K * w.eval (x j) = 0
        rw [hp_eval, hw_eval, sub_self, mul_zero, sub_zero]
    have hp_cd : ContDiffOn ℝ (N + 1 : ℕ) (fun y ↦ p.eval y) (Set.Icc a b) :=
      (Polynomial.contDiff_aeval p (N + 1 : ℕ)).contDiffOn
    have hw_cd : ContDiffOn ℝ (N + 1 : ℕ) (fun y ↦ w.eval y) (Set.Icc a b) :=
      (Polynomial.contDiff_aeval w (N + 1 : ℕ)).contDiffOn
    have hg_cd : ContDiffOn ℝ (N + 1 : ℕ) g (Set.Icc a b) :=
      (hf.sub hp_cd).sub (hw_cd.const_smul K)
    obtain ⟨ξ, hξ_ioo, hξ_zero⟩ :=
      exists_iteratedDeriv_eq_zero_of_zeroOn hab N sAll g hsAll_sub hsAll_card hg_cd hg_zero
    have hmem_nhds : Set.Icc a b ∈ nhds ξ :=
      mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hξ_ioo⟩
    have hf_at : ContDiffAt ℝ (N + 1 : ℕ) f ξ := hf.contDiffAt hmem_nhds
    have hp_at : ContDiffAt ℝ (N + 1 : ℕ) (fun y ↦ p.eval y) ξ := hp_cd.contDiffAt hmem_nhds
    have hw_at : ContDiffAt ℝ (N + 1 : ℕ) (fun y ↦ w.eval y) ξ := hw_cd.contDiffAt hmem_nhds
    have hfp_at : ContDiffAt ℝ (N + 1 : ℕ) (fun y ↦ f y - p.eval y) ξ := hf_at.sub hp_at
    have hKw_at : ContDiffAt ℝ (N + 1 : ℕ) (fun y ↦ K * w.eval y) ξ := hw_at.const_smul K
    have hp_deg : p.natDegree < N + 1 := by
      have hdeg_lt : p.degree < ((Finset.univ : Finset (Fin (N + 1))).card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt (fun j ↦ f (x j)) hx_inj.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hdeg_lt
      by_cases hp0 : p = 0
      · simp [hp0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hdeg_lt
    have hp_deriv : iteratedDeriv (N + 1) (fun y ↦ p.eval y) ξ = 0 :=
      iteratedDeriv_zero_of_natDegree_le p hp_deg ξ
    have hw_deriv : iteratedDeriv (N + 1) (fun y ↦ w.eval y) ξ = ((N + 1).factorial : ℝ) :=
      iteratedDeriv_nodal_eq_factorial x ξ
    have hg_eval :
        iteratedDeriv (N + 1) g ξ =
          iteratedDeriv (N + 1) f ξ - K * ((N + 1).factorial : ℝ) := by
      change iteratedDeriv (N + 1) (fun y ↦ (f y - p.eval y) - K * w.eval y) ξ = _
      rw [iteratedDeriv_fun_sub hfp_at hKw_at, iteratedDeriv_fun_sub hf_at hp_at,
        iteratedDeriv_const_mul_field, hp_deriv, hw_deriv, sub_zero]
    rw [hg_eval] at hξ_zero
    have hfact_ne : ((N + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1))
    have hK_eq : K = iteratedDeriv (N + 1) f ξ / ((N + 1).factorial : ℝ) := by
      apply eq_div_of_mul_eq hfact_ne
      linarith
    refine ⟨ξ, hξ_ioo, ?_⟩
    rw [← hK_eq]
    change f t - p.eval t = K * w.eval t
    dsimp [K]
    exact (div_mul_cancel₀ _ hw_ne).symm

/-- **Scalar Cauchy interpolation error bound**: if `f : ℝ → ℝ` is `C^(N + 1)` on `Set.Icc a b`
with `|iteratedDeriv (N + 1) f τ| ≤ M` on `Set.Ioo a b` (in particular, if
`|iteratedDeriv (N + 1) f τ| ≤ M` on `Set.Icc a b`), then at every `t ∈ Set.Icc a b` the
Lagrange interpolation error satisfies
`|f t - (Lagrange.interpolate Finset.univ x (fun j ↦ f (x j))).eval t| ≤`
`(M / ((N + 1).factorial : ℝ)) * |(Lagrange.nodal Finset.univ x).eval t|`. -/
theorem abs_sub_eval_interpolate_le {a b M : ℝ} (hab : a < b) {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx_mem : ∀ j, x j ∈ Set.Icc a b) (hx_inj : Function.Injective x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Icc a b))
    (hM : ∀ τ ∈ Set.Ioo a b, |iteratedDeriv (N + 1) f τ| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - (Lagrange.interpolate Finset.univ x (fun j ↦ f (x j))).eval t| ≤
      (M / ((N + 1).factorial : ℝ)) * |(Lagrange.nodal Finset.univ x).eval t| := by
  obtain ⟨ξ, hξ_ioo, hξ_eq⟩ := exists_iteratedDeriv_eq_lagrange_remainder hab hx_mem hx_inj hf ht
  have hbound : |iteratedDeriv (N + 1) f ξ| ≤ M := hM ξ hξ_ioo
  have hfact_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
  rw [hξ_eq, abs_mul, abs_div, abs_of_pos hfact_pos]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbound hfact_pos.le) (abs_nonneg _)

/-- **Normed-space Cauchy interpolation error bound**: for any real normed space `E`, if
`f : ℝ → E` is `C^(N + 1)` on `Set.Icc a b` with `‖iteratedDeriv (N + 1) f τ‖ ≤ M` for
`τ ∈ Set.Ioo a b` (in particular on `Set.Icc a b`), then at every `t ∈ Set.Icc a b` the vector
Lagrange interpolation error satisfies
`‖f t - ∑ j : Fin (N + 1), (Lagrange.basis Finset.univ x j).eval t • f (x j)‖ ≤`
`(M / ((N + 1).factorial : ℝ)) * |(Lagrange.nodal Finset.univ x).eval t|`. -/
theorem norm_sub_interpolate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b M : ℝ}
    (hab : a < b) {N : ℕ} {x : Fin (N + 1) → ℝ} (hx_mem : ∀ j, x j ∈ Set.Icc a b)
    (hx_inj : Function.Injective x) {f : ℝ → E}
    (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Icc a b))
    (hM : ∀ τ ∈ Set.Ioo a b, ‖iteratedDeriv (N + 1) f τ‖ ≤ M) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - ∑ j : Fin (N + 1), (Lagrange.basis Finset.univ x j).eval t • f (x j)‖ ≤
      (M / ((N + 1).factorial : ℝ)) * |(Lagrange.nodal Finset.univ x).eval t| := by
  let e : E := f t - ∑ j : Fin (N + 1), (Lagrange.basis Finset.univ x j).eval t • f (x j)
  change ‖e‖ ≤ _
  by_cases he : ‖e‖ = 0
  · rw [he]
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((a + b) / 2) hmid)
    positivity
  · obtain ⟨φ, hφ_norm, hφ_eval⟩ := exists_dual_vector ℝ e he
    let fφ : ℝ → ℝ := fun τ ↦ φ (f τ)
    have hfφ_cd : ContDiffOn ℝ (N + 1 : ℕ) fφ (Set.Icc a b) :=
      φ.contDiff.comp_contDiffOn hf
    have hfφ_bound : ∀ τ ∈ Set.Ioo a b, |iteratedDeriv (N + 1) fφ τ| ≤ M := by
      intro τ hτ
      have hτ_nhds : Set.Icc a b ∈ nhds τ :=
        mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hτ⟩
      have hf_at : ContDiffAt ℝ (N + 1 : ℕ) f τ := hf.contDiffAt hτ_nhds
      rw [show iteratedDeriv (N + 1) fφ τ = φ (iteratedDeriv (N + 1) f τ) from
        ContinuousLinearMap.iteratedDeriv_comp_left φ hf_at le_rfl]
      calc |φ (iteratedDeriv (N + 1) f τ)|
          ≤ ‖φ‖ * ‖iteratedDeriv (N + 1) f τ‖ := by
              rw [← Real.norm_eq_abs]
              exact φ.le_opNorm _
        _ = ‖iteratedDeriv (N + 1) f τ‖ := by rw [hφ_norm, one_mul]
        _ ≤ M := hM τ hτ
    have hscal := abs_sub_eval_interpolate_le hab hx_mem hx_inj hfφ_cd hfφ_bound ht
    have hdiff_eq :
        fφ t - (Lagrange.interpolate Finset.univ x (fun j ↦ fφ (x j))).eval t = φ e := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp only [fφ, e, map_sub, map_sum, map_smul, Polynomial.eval_mul, Polynomial.eval_C,
        smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
    rw [hdiff_eq, hφ_eval] at hscal
    simpa [abs_of_nonneg (norm_nonneg e)] using hscal

/-- **Polynomial exactness witness**: Lagrange interpolation at any `N + 1` pairwise distinct
nodes in `Set.Icc a b` reproduces `id` exactly for `N ≥ 1`. -/
theorem eval_interpolate_id_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx_mem : ∀ j, x j ∈ Set.Icc a b) (hx_inj : Function.Injective x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (Lagrange.interpolate Finset.univ x (fun j ↦ x j)).eval t = t := by
  have hcd : ContDiffOn ℝ (N + 1 : ℕ) (id : ℝ → ℝ) (Set.Icc a b) := contDiff_id.contDiffOn
  obtain ⟨ξ, _, hξ⟩ := exists_iteratedDeriv_eq_lagrange_remainder hab hx_mem hx_inj hcd ht
  have hdeg : (Polynomial.X : ℝ[X]).natDegree < N + 1 := by
    simp only [Polynomial.natDegree_X]
    omega
  have hderiv : iteratedDeriv (N + 1) (id : ℝ → ℝ) ξ = 0 := by
    have hfun : (id : ℝ → ℝ) = fun y ↦ (Polynomial.X : ℝ[X]).eval y := by
      ext y
      simp
    rw [hfun]
    exact iteratedDeriv_zero_of_natDegree_le Polynomial.X hdeg ξ
  rw [hderiv, zero_div, zero_mul, sub_eq_zero] at hξ
  exact hξ.symm

end Lagrange

namespace Polynomial.Chebyshev

/-- **Monic Chebyshev polynomial identity for first-kind Chebyshev zero nodes**:
`Lagrange.nodal Finset.univ (chebyshevZeroNode N) =`
`(1 / (2 : ℝ) ^ N) • Polynomial.Chebyshev.T ℝ (N + 1)`. -/
theorem nodal_chebyshevZeroNode_eq (N : ℕ) :
    Lagrange.nodal Finset.univ (chebyshevZeroNode N) =
      (1 / (2 : ℝ) ^ N) • T ℝ (N + 1) := by
  let w : ℝ[X] := Lagrange.nodal Finset.univ (chebyshevZeroNode N)
  let q : ℝ[X] := (1 / (2 : ℝ) ^ N) • T ℝ (N + 1)
  have h2pow_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hT_deg : (T ℝ ((N : ℤ) + 1)).natDegree = N + 1 := by
    rw [natDegree_T]
    omega
  have hq_eq : q = Polynomial.C (1 / (2 : ℝ) ^ N) * T ℝ ((N : ℤ) + 1) := by
    dsimp [q]
    rw [Polynomial.C_mul']
  have hT_ne : T ℝ ((N : ℤ) + 1) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hT_deg
    omega
  have hC_ne : Polynomial.C (1 / (2 : ℝ) ^ N) ≠ 0 := by
    simp [h2pow_ne]
  have hq_deg : q.natDegree = N + 1 := by
    rw [hq_eq, Polynomial.natDegree_mul hC_ne hT_ne, Polynomial.natDegree_C, zero_add, hT_deg]
  have hq_ne : q ≠ 0 := by
    rw [hq_eq]
    exact mul_ne_zero hC_ne hT_ne
  have hw_deg' : w.degree = ((N + 1 : ℕ) : WithBot ℕ) := by
    simp [w]
  have hq_deg' : q.degree = ((N + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq_ne, hq_deg]
  have hq_lc : q.leadingCoeff = 1 := by
    rw [hq_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      leadingCoeff_T ℝ ((N : ℤ) + 1)]
    have hnat : ((N : ℤ) + 1).natAbs - 1 = N := by omega
    rw [hnat]
    simp [h2pow_ne]
  have hw_lc : w.leadingCoeff = 1 := Lagrange.nodal_monic.leadingCoeff
  refine Polynomial.eq_of_degree_le_of_eval_index_eq (s := Finset.univ)
    (v := chebyshevZeroNode N) (injective_chebyshevZeroNode N).injOn ?_ ?_ ?_ ?_
  · rw [hw_deg', Finset.card_univ, Fintype.card_fin]
  · rw [hw_deg', hq_deg']
  · rw [hw_lc, hq_lc]
  · intro j _
    rw [Lagrange.eval_nodal_at_node (Finset.mem_univ j)]
    change 0 = ((1 / (2 : ℝ) ^ N) • T ℝ (N + 1 : ℕ)).eval (chebyshevZeroNode N j)
    rw [Polynomial.eval_smul, smul_eq_mul]
    have hT0 : (T ℝ (N + 1)).eval (chebyshevZeroNode N j) = 0 := eval_T_chebyshevZeroNode N j
    rw [show (T ℝ (N + 1 : ℕ)).eval (chebyshevZeroNode N j) = 0 from hT0, mul_zero]

/-- **Uniform nodal polynomial bound at first-kind Chebyshev zero nodes**:
for every `t ∈ Set.Icc (-1 : ℝ) 1`,
`|(Lagrange.nodal Finset.univ (chebyshevZeroNode N)).eval t| ≤ 1 / (2 : ℝ) ^ N`. -/
theorem abs_eval_nodal_chebyshevZeroNode_le (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.nodal Finset.univ (chebyshevZeroNode N)).eval t| ≤ 1 / (2 : ℝ) ^ N := by
  rw [nodal_chebyshevZeroNode_eq, Polynomial.eval_smul, smul_eq_mul, abs_mul]
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by positivity
  rw [abs_of_nonneg hpos]
  have hT : |(T ℝ ((N + 1 : ℕ) : ℤ)).eval t| ≤ 1 :=
    abs_eval_T_real_le_one (N + 1 : ℕ) (abs_le.mpr ht)
  change (1 / (2 : ℝ) ^ N) * |(T ℝ ((N + 1 : ℕ) : ℤ)).eval t| ≤ 1 / (2 : ℝ) ^ N
  simpa using mul_le_of_le_one_right hpos hT

/-- **Scalar Chebyshev zero-node interpolation error bound**: if `f : ℝ → ℝ` is `C^(N + 1)` on
`Set.Icc (-1 : ℝ) 1` with `|iteratedDeriv (N + 1) f τ| ≤ M` on `Set.Ioo (-1 : ℝ) 1` (in
particular on `Set.Icc (-1 : ℝ) 1`), then at every `t ∈ Set.Icc (-1 : ℝ) 1`,
`|f t - (Lagrange.interpolate Finset.univ (chebyshevZeroNode N)`
`  (fun j ↦ f (chebyshevZeroNode N j))).eval t| ≤ M / ((2 : ℝ) ^ N * ((N + 1).factorial : ℝ))`. -/
theorem abs_sub_eval_chebyshevZeroInterpolant_le {M : ℝ} (N : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Icc (-1 : ℝ) 1))
    (hM : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, |iteratedDeriv (N + 1) f τ| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |f t - (Lagrange.interpolate Finset.univ (chebyshevZeroNode N)
      (fun j ↦ f (chebyshevZeroNode N j))).eval t| ≤
      M / ((2 : ℝ) ^ N * ((N + 1).factorial : ℝ)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcauchy := Lagrange.abs_sub_eval_interpolate_le hab (chebyshevZeroNode_mem_Icc N)
    (injective_chebyshevZeroNode N) hf hM ht
  have hnodal := abs_eval_nodal_chebyshevZeroNode_le N ht
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by constructor <;> norm_num))
  have hnonneg : 0 ≤ M / ((N + 1).factorial : ℝ) := by positivity
  refine hcauchy.trans ((mul_le_mul_of_nonneg_left hnodal hnonneg).trans_eq ?_)
  ring

/-- **Normed-space Chebyshev zero-node interpolation error bound**: for any real normed space `E`,
if `f : ℝ → E` is `C^(N + 1)` on `Set.Icc (-1 : ℝ) 1` with
`‖iteratedDeriv (N + 1) f τ‖ ≤ M` on `Set.Ioo (-1 : ℝ) 1` (in particular on
`Set.Icc (-1 : ℝ) 1`), then at every `t ∈ Set.Icc (-1 : ℝ) 1`,
`‖f t - ∑ j : Fin (N + 1), (Lagrange.basis Finset.univ (chebyshevZeroNode N) j).eval t •`
`  f (chebyshevZeroNode N j)‖ ≤ M / ((2 : ℝ) ^ N * ((N + 1).factorial : ℝ))`. -/
theorem norm_sub_chebyshevZeroInterpolant_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} (N : ℕ) {f : ℝ → E} (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Icc (-1 : ℝ) 1))
    (hM : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, ‖iteratedDeriv (N + 1) f τ‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f t - ∑ j : Fin (N + 1), (Lagrange.basis Finset.univ (chebyshevZeroNode N) j).eval t •
        f (chebyshevZeroNode N j)‖ ≤
      M / ((2 : ℝ) ^ N * ((N + 1).factorial : ℝ)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcauchy := Lagrange.norm_sub_interpolate_le hab (chebyshevZeroNode_mem_Icc N)
    (injective_chebyshevZeroNode N) hf hM ht
  have hnodal := abs_eval_nodal_chebyshevZeroNode_le N ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by constructor <;> norm_num))
  have hnonneg : 0 ≤ M / ((N + 1).factorial : ℝ) := by positivity
  refine hcauchy.trans ((mul_le_mul_of_nonneg_left hnodal hnonneg).trans_eq ?_)
  ring

/-- **Sharp attainment witness for Chebyshev zero-node interpolation**: for `N = 1` and
`f(t) = t ^ 2` on `[-1, 1]`, the quadratic error at `t = 0` achieves exact equality
`|0 ^ 2 - L₁ f(0)| = 1 / 2 = 2 / (2 ^ 1 * (1 + 1)!)`. -/
theorem chebyshevZeroInterpolant_sq_witness :
    |(0 : ℝ) ^ 2 - (Lagrange.interpolate Finset.univ (chebyshevZeroNode 1)
      (fun j ↦ (chebyshevZeroNode 1 j) ^ 2)).eval 0| =
      (2 : ℝ) / ((2 : ℝ) ^ 1 * ((1 + 1).factorial : ℝ)) := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ (chebyshevZeroNode 1)
    (fun j ↦ (chebyshevZeroNode 1 j) ^ 2)
  have hdeg_int : p.degree < (2 : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin 2)))
      (v := chebyshevZeroNode 1) (fun j ↦ (chebyshevZeroNode 1 j) ^ 2)
      (injective_chebyshevZeroNode 1).injOn
    simpa [p] using h
  have hdeg_x2 : (Polynomial.X ^ 2 : ℝ[X]).degree = 2 := by simp
  have hlead :
      (Polynomial.X ^ 2 : ℝ[X]) - p = Lagrange.nodal Finset.univ (chebyshevZeroNode 1) := by
    refine (Polynomial.eq_of_degree_le_of_eval_index_eq (s := Finset.univ)
      (v := chebyshevZeroNode 1) (injective_chebyshevZeroNode 1).injOn ?_ ?_ ?_ ?_).symm
    · simp
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt (hdeg_x2 ▸ hdeg_int), hdeg_x2]
      simp
    · rw [Lagrange.nodal_monic.leadingCoeff,
        Polynomial.leadingCoeff_sub_of_degree_lt (hdeg_x2 ▸ hdeg_int)]
      simp
    · intro j _
      rw [Lagrange.eval_nodal_at_node (Finset.mem_univ j), Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X,
        Lagrange.eval_interpolate_at_node (fun j ↦ (chebyshevZeroNode 1 j) ^ 2)
          (injective_chebyshevZeroNode 1).injOn (Finset.mem_univ j),
        sub_self]
  have heval0 : (0 : ℝ) ^ 2 - p.eval 0 =
      (Lagrange.nodal Finset.univ (chebyshevZeroNode 1)).eval 0 := by
    have h0 := congr_arg (Polynomial.eval (0 : ℝ)) hlead
    simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] using h0
  rw [show ((0 : ℝ) ^ 2 - p.eval 0) = (Lagrange.nodal Finset.univ (chebyshevZeroNode 1)).eval 0
    from heval0, nodal_chebyshevZeroNode_eq 1, Polynomial.eval_smul, smul_eq_mul,
    show ((1 : ℕ) : ℤ) + 1 = 2 from rfl, T_two]
  norm_num

end Polynomial.Chebyshev
