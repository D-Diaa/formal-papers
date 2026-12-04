/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.RationalParameterTeichmuller.JoukowskiDynamics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Attracting Leau–Fatou Petals and Exclusion of Multiplier-1 Cycles for Joukowski Maps

This file rules out parabolic periodic points of multiplier `1` for the Joukowski family
`joukowskiMap A u = A + u + u⁻¹` (`A ≠ 0`) when the critical point `-1` is periodic:

1. **Non-identity of Iterates** (`joukowskiMap_iter_not_eventuallyEq_id`): for `N ≥ 1`, no
   pole-free point has `(joukowskiMap A)^[N] = id` locally, using finiteness of the pole set and
   escape of `widePetal` orbits.
2. **Parabolic Normal Form & Formal Fatou Cancellation** (`exists_parabolic_normal_form`,
   `exists_formal_fatou_coeffs`): reduces a multiplier-`1` fixed point to
   `g1(z) = z (1 - z^p / p + z^(p+1) r(z))` and inductively cancels the `z^1, ..., z^p` error terms
   using `geom_sum_mul` and `dslope`.
3. **Attracting Petal Coordinate** (`exists_attracting_petal_coord`): constructs a holomorphic
   attracting Fatou coordinate `Φ` on `{v | R₁ < v.re}` in `v = z^(-p)` coordinates via
   summable `p`-series telescoping, then inverts via `exists_wedge_right_inverse_of_coord_approx`.
4. **Exclusion of Multiplier-1 Cycles** (`joukowski_no_parabolic_mult_one_periodic`): applies
   `not_exists_wedge_conj_of_disjoint_crit_orbits` to the attracting basin of a multiplier-`1`
   periodic point when `-1` is periodic (so `+1` escapes to `∞` and `-1` is superattracting).
-/

public section

namespace Dynamics

open Complex Filter Metric Set Topology
open scoped Real

/-! ### Section 1: Non-identity and Derivative Rules for Joukowski Iterates -/

private lemma tendsto_mul_nat_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ => k * m) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  exact ⟨b, fun k hk => hk.trans (Nat.le_mul_of_pos_right k (by omega))⟩

private lemma add_nat_mem_parabolicWedge {R : ℝ} {w : ℂ} (hw : w ∈ parabolicWedge R) (k : ℕ) :
    w + (k : ℂ) ∈ parabolicWedge R := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    have heq : w + ((k + 1 : ℕ) : ℂ) = (w + (k : ℂ)) + 1 := by push_cast; ring
    rw [heq]
    exact add_one_mem_parabolicWedge ih

private lemma differentiableAt_iterate_joukowski {A z : ℂ} {m : ℕ}
    (h : ∀ k < m, (joukowskiMap A)^[k] z ≠ 0) :
    DifferentiableAt ℂ ((joukowskiMap A)^[m]) z := by
  induction m with
  | zero => exact differentiableAt_id
  | succ m ih =>
    have hm := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have hstep := differentiableAt_joukowskiMap A (h m (Nat.lt_succ_self m))
    have hcomp : (joukowskiMap A)^[m + 1] = joukowskiMap A ∘ (joukowskiMap A)^[m] := by
      ext u; exact Function.iterate_succ_apply' (joukowskiMap A) m u
    rw [hcomp]
    exact hstep.comp z hm

private lemma deriv_iterate_fixed {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfix : f z = z) (k : ℕ) :
    deriv (f^[k]) z = (deriv f z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfk_diff : DifferentiableAt ℂ (f^[k]) z := by
      clear ih
      induction k with
      | zero => exact differentiableAt_id
      | succ n ihn =>
        have hcomp : f^[n + 1] = f ∘ f^[n] := by ext u; exact Function.iterate_succ_apply' f n u
        rw [hcomp]
        exact ((Function.iterate_fixed hfix n).symm ▸ hf).comp z ihn
    have hcomp : f^[k + 1] = f ∘ f^[k] := by ext u; exact Function.iterate_succ_apply' f k u
    have hfk_fix : f^[k] z = z := Function.iterate_fixed hfix k
    rw [hcomp, deriv_comp z (hfk_fix.symm ▸ hf) hfk_diff, hfk_fix, ih, pow_succ']

private lemma joukowskiMap_preimage_finite (A y : ℂ) :
    {u : ℂ | joukowskiMap A u = y}.Finite := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (A - y) * Polynomial.X + 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff 2 = 0 := by rw [h0]; simp
    have hcoeff1 : P.coeff 2 = 1 := by
      dsimp [P]
      simp [Polynomial.coeff_one]
    exact one_ne_zero (hcoeff1.symm.trans hcoeff)
  have hsub : {u : ℂ | joukowskiMap A u = y} ⊆ insert (0 : ℂ) (P.roots.toFinset : Set ℂ) := by
    intro u hu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot.def, P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      have hju : A + u + u⁻¹ = y := by simpa [joukowskiMap_apply] using hu
      have hmul : u * (A + u + u⁻¹) = u * y := congrArg (u * ·) hju
      linear_combination hmul - mul_inv_cancel₀ hu0
  exact ((P.roots.toFinset.finite_toSet).insert 0).subset hsub

private lemma not_mem_joukowskiBasinInfty_of_periodic {A u : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hper : (joukowskiMap A)^[m] u = u) :
    u ∉ joukowskiBasinInfty A := by
  intro hmem
  have htend : Tendsto (fun k : ℕ => ‖(joukowskiMap A)^[k * m] u‖) atTop atTop :=
    ((mem_joukowskiBasinInfty_iff A u).mp hmem).2.comp (tendsto_mul_nat_atTop hm)
  have hconst : ∀ k : ℕ, (joukowskiMap A)^[k * m] u = u := fun k => by
    have h1 : (joukowskiMap A)^[k * m] u = (((joukowskiMap A)^[m])^[k]) u := by
      rw [← Function.iterate_mul, mul_comm]
    rw [h1]
    exact Function.iterate_fixed hper k
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop ‖u‖).exists
  rw [hconst k] at hk
  exact lt_irrefl _ hk

private lemma joukowskiMap_iter_not_eventuallyEq_id {A : ℂ} (hA : A ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    {u₀ : ℂ} (hu_ne0 : ∀ j : ℕ, (joukowskiMap A)^[j] u₀ ≠ 0) :
    ¬ (∀ᶠ u in 𝓝 u₀, (joukowskiMap A)^[N] u = u) := by
  intro hev
  have hfin_k : ∀ k : ℕ, {u : ℂ | (joukowskiMap A)^[k] u = 0}.Finite := by
    intro k
    induction k with
    | zero =>
      have : {u : ℂ | (joukowskiMap A)^[0] u = 0} = {0} := by ext u; simp
      rw [this]; exact finite_singleton 0
    | succ k ih =>
      have heq : {u : ℂ | (joukowskiMap A)^[k + 1] u = 0} =
          ⋃ y ∈ {u : ℂ | (joukowskiMap A)^[k] u = 0}, {u : ℂ | joukowskiMap A u = y} := by
        ext u; simp [Function.iterate_succ_apply]
      rw [heq]
      exact ih.biUnion fun y _ => joukowskiMap_preimage_finite A y
  set S : Set ℂ := ⋃ k ∈ Finset.range (N + 1), {u : ℂ | (joukowskiMap A)^[k] u = 0}
  have hS_fin : S.Finite := (Finset.range (N + 1)).finite_toSet.biUnion fun k _ => hfin_k k
  have hSc_open : IsOpen Sᶜ := hS_fin.isClosed.isOpen_compl
  have hSc_conn : IsPreconnected Sᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) hS_fin.countable).2
  have hdiff : DifferentiableOn ℂ ((joukowskiMap A)^[N]) Sᶜ := fun u hu =>
    (differentiableAt_iterate_joukowski fun k hk h0 =>
      hu (mem_biUnion (Finset.mem_range.mpr (by omega)) h0)).differentiableWithinAt
  have han : AnalyticOnNhd ℂ ((joukowskiMap A)^[N]) Sᶜ := hdiff.analyticOnNhd hSc_open
  have hu_mem : u₀ ∈ Sᶜ := fun hmem => by
    simp only [S, mem_iUnion, Finset.mem_range] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    exact hu_ne0 k hk
  have heqOn : EqOn ((joukowskiMap A)^[N]) id Sᶜ :=
    han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hSc_conn hu_mem hev
  set c : ℂ := (A ^ 2)⁻¹
  set R₀ : ℝ := max 8 (16 * ‖c‖)
  set v₀ : ℂ := ((R₀ + 1 : ℝ) : ℂ)
  have hu₀_basin : A * v₀ ∈ joukowskiBasinInfty A :=
    mul_mem_joukowskiBasinInfty_of_mem_widePetal hA (le_max_left _ _) (le_max_right _ _)
      (by rw [mem_widePetal_iff]; dsimp [v₀]; simp only [abs_zero, zero_div, add_zero]
          linarith [show R₀ = max 8 (16 * ‖(A ^ 2)⁻¹‖) from rfl])
  have hu₀_mem : A * v₀ ∈ Sᶜ := fun hmem => by
    simp only [S, mem_iUnion, Finset.mem_range] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    exact ((mem_joukowskiBasinInfty_iff A (A * v₀)).mp hu₀_basin).1 k hk
  exact not_mem_joukowskiBasinInfty_of_periodic hN (heqOn hu₀_mem) hu₀_basin

/-! ### Section 2: Parabolic Normal Form and Formal Fatou Cancellation -/

private lemma analyticAt_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, hp.dslope_fslope⟩

private lemma exists_parabolic_normal_form {g : ℂ → ℂ} {u₀ : ℂ}
    (hg : AnalyticAt ℂ g u₀) (hfix : g u₀ = u₀) (hderiv : deriv g u₀ = 1)
    (hne : ¬ (∀ᶠ u in 𝓝 u₀, g u = u)) :
    ∃ (p : ℕ), 1 ≤ p ∧ ∃ α : ℂ, α ≠ 0 ∧ ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (g (u₀ + α * z) - u₀) / α =
        z * (1 - (p : ℂ)⁻¹ * z ^ p + z ^ (p + 1) * r z) := by
  let f : ℂ → ℂ := fun u => g u - u
  have hf_an : AnalyticAt ℂ f u₀ := hg.sub analyticAt_id
  have hf_ne : ¬ (∀ᶠ u in 𝓝 u₀, f u = 0) := fun h0 =>
    hne (h0.mono fun _ hu => sub_eq_zero.mp hu)
  obtain ⟨m, q, hq_an, hq_ne, hfq⟩ :=
    (hf_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hf_ne
  have hf0 : f u₀ = 0 := sub_eq_zero.mpr hfix
  have hderiv_f : deriv f u₀ = 0 := by
    have h1 : HasDerivAt f (deriv g u₀ - 1) u₀ :=
      hg.differentiableAt.hasDerivAt.sub (hasDerivAt_id u₀)
    rw [h1.deriv, hderiv, sub_self]
  have hm_ne0 : m ≠ 0 := fun hm0 => by
    have hval := hfq.self_of_nhds
    simp [hm0, hf0] at hval
    exact hq_ne hval.symm
  have hm_ne1 : m ≠ 1 := fun hm1 => by
    have hfq' : f =ᶠ[𝓝 u₀] fun u => (u - u₀) * q u := hfq.mono fun _ hu => by simpa [hm1] using hu
    have hd : HasDerivAt (fun u => (u - u₀) * q u) (1 * q u₀ + (u₀ - u₀) * deriv q u₀) u₀ :=
      ((hasDerivAt_id u₀).sub_const u₀).mul hq_an.differentiableAt.hasDerivAt
    have hder_eq : deriv f u₀ = q u₀ := by rw [hfq'.deriv_eq, hd.deriv]; ring
    exact hq_ne (hder_eq.symm.trans hderiv_f)
  set p : ℕ := m - 1
  have hp : 1 ≤ p := by omega
  have hmp : m = p + 1 := by omega
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a : ℂ := q u₀
  set c_target : ℂ := -(((p : ℂ) * a)⁻¹)
  have hc_ne : c_target ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hp_ne hq_ne))
  set α : ℂ := Complex.exp (Complex.log c_target / (p : ℂ))
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hα_pow : α ^ p = c_target := by
    dsimp [α]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp_ne, Complex.exp_log hc_ne]
  let q1 : ℂ → ℂ := fun z => α ^ p * q (u₀ + α * z)
  have hq1_an : AnalyticAt ℂ q1 0 := by
    have haff : AnalyticAt ℂ (fun z : ℂ => u₀ + α * z) 0 :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hq_at : AnalyticAt ℂ q (u₀ + α * (0 : ℂ)) := by simpa using hq_an
    exact analyticAt_const.mul (hq_at.comp (g := q) (f := fun z => u₀ + α * z) haff)
  have hq1_0 : q1 0 = -(p : ℂ)⁻¹ := by
    simp only [q1, mul_zero, add_zero, hα_pow, c_target, a]
    have hq_ne' : q u₀ ≠ 0 := hq_ne
    field_simp [hp_ne, hq_ne']
  let hshift : ℂ → ℂ := fun z => q1 z + (p : ℂ)⁻¹
  let r : ℂ → ℂ := dslope hshift 0
  have hr_an : AnalyticAt ℂ r 0 := analyticAt_dslope_zero (hq1_an.add analyticAt_const)
  have hq1_eq : ∀ z : ℂ, q1 z = -(p : ℂ)⁻¹ + z * r z := fun z => by
    have h1 := sub_smul_dslope hshift 0 z
    have h0 : hshift 0 = 0 := by simp [hshift, hq1_0]
    simp only [sub_zero, smul_eq_mul, h0] at h1
    dsimp [hshift, r] at h1 ⊢
    linear_combination h1.symm
  have hcont_aff : Tendsto (fun z : ℂ => u₀ + α * z) (𝓝 0) (𝓝 u₀) := by
    have hcont : Continuous (fun z : ℂ => u₀ + α * z) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h0 : u₀ + α * (0 : ℂ) = u₀ := by ring
    simpa [h0] using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  refine ⟨p, hp, α, hα_ne, r, hr_an, ?_⟩
  filter_upwards [hcont_aff.eventually hfq] with z hz
  have hz' : g (u₀ + α * z) - (u₀ + α * z) = (α * z) ^ (p + 1) * q (u₀ + α * z) := by
    simpa [f, hmp, smul_eq_mul] using hz
  have h1 : g (u₀ + α * z) - u₀ = α * z + α * (z ^ (p + 1) * q1 z) := by
    dsimp [q1]
    have hpow : (α * z) ^ (p + 1) = α * (z ^ (p + 1) * α ^ p) := by rw [mul_pow, pow_succ]; ring
    rw [hpow] at hz'
    linear_combination hz'
  rw [h1, hq1_eq z]
  field_simp [hα_ne]
  ring

private lemma exists_formal_fatou_coeffs {p : ℕ} (hp : 1 ≤ p) {r : ℂ → ℂ} (hr : AnalyticAt ℂ r 0) :
    let v : ℂ → ℂ := fun z => -(p : ℂ)⁻¹ + z * r z
    let u : ℂ → ℂ := fun z => 1 + z ^ p * v z
    let D : ℕ → ℂ → ℂ := fun m z =>
      z ^ (p - m) * ((-v z * ∑ k ∈ Finset.range m, (u z) ^ k) / (u z) ^ m)
    (∀ m, 1 ≤ m → m ≤ p → ∀ z : ℂ, z ≠ 0 → u z ≠ 0 →
      (z * u z)⁻¹ ^ m - z⁻¹ ^ m = D m z) ∧
    (∃ E₁ : ℂ → ℂ, AnalyticAt ℂ E₁ 0 ∧ ∀ z : ℂ, D p z - 1 = z * E₁ z) ∧
    (∃ (b : ℕ → ℂ) (b_log : ℂ) (E : ℂ → ℂ), AnalyticAt ℂ E 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        D p z - 1 + (∑ i ∈ Finset.Ico 1 p, b i * D (p - i) z) + b_log * Complex.log (u z) =
          z ^ (p + 1) * E z) := by
  intro v u D
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_an : AnalyticAt ℂ v 0 := analyticAt_const.add (analyticAt_id.mul hr)
  have hv0 : v 0 = -(p : ℂ)⁻¹ := by simp [v]
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.add ((analyticAt_id.pow p).mul hv_an)
  have hu0 : u 0 = 1 := by simp [u, zero_pow (by omega : p ≠ 0)]
  have hD_alg : ∀ m, 1 ≤ m → m ≤ p → ∀ z : ℂ, z ≠ 0 → u z ≠ 0 →
      (z * u z)⁻¹ ^ m - z⁻¹ ^ m = D m z := by
    intro m _ hm z hz huz
    have hgeom : (∑ k ∈ Finset.range m, (u z) ^ k) * (u z - 1) = (u z) ^ m - 1 :=
      geom_sum_mul (u z) m
    have hu_sub : u z - 1 = z ^ p * v z := by simp [u]
    have hnum : 1 - (u z) ^ m = z ^ p * (-v z * ∑ k ∈ Finset.range m, (u z) ^ k) := by
      linear_combination hgeom - (∑ k ∈ Finset.range m, (u z) ^ k) * hu_sub
    have hzpow : z ^ p = z ^ m * z ^ (p - m) := by rw [← pow_add, Nat.add_sub_of_le hm]
    dsimp [D]
    have hz_m : z ^ m ≠ 0 := pow_ne_zero m hz
    have huz_m : (u z) ^ m ≠ 0 := pow_ne_zero m huz
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
    field_simp [hz_m, huz_m]
    rw [hnum, hzpow]
    ring
  let q : ℕ → ℂ → ℂ := fun m z => (-v z * ∑ k ∈ Finset.range m, (u z) ^ k) / (u z) ^ m
  have hq_an : ∀ m, AnalyticAt ℂ (q m) 0 := fun m => by
    have hsum : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.range m, (u z) ^ k) 0 :=
      Finset.analyticAt_fun_sum _ fun k _ => hu_an.pow k
    exact (hv_an.neg.mul hsum).div (hu_an.pow m) (by simp [hu0])
  have hq0 : ∀ m, q m 0 = (m : ℂ) / (p : ℂ) := fun m => by
    simp [q, hv0, hu0, div_eq_mul_inv, mul_comm]
  have hDp_eq : ∀ z, D p z = q p z := fun z => by simp [D, q]
  have hDp0 : D p 0 = 1 := by rw [hDp_eq, hq0 p, div_self hp_ne]
  have hDp_an : AnalyticAt ℂ (fun z => D p z - 1) 0 := by
    have : (fun z => D p z - 1) = fun z => q p z - 1 := funext fun z => by rw [hDp_eq]
    rw [this]
    exact (hq_an p).sub analyticAt_const
  let E₁ : ℂ → ℂ := dslope (fun z => D p z - 1) 0
  have hE₁_an : AnalyticAt ℂ E₁ 0 := analyticAt_dslope_zero hDp_an
  have hE₁_eq : ∀ z : ℂ, D p z - 1 = z * E₁ z := fun z => by
    have h1 := sub_smul_dslope (fun z => D p z - 1) 0 z
    simp only [sub_zero, smul_eq_mul, hDp0, sub_self] at h1
    exact h1.symm
  -- Inductive elimination of `z^1, ..., z^(p-1)`.
  have hind : ∀ j : ℕ, j ≤ p - 1 →
      ∃ (b : ℕ → ℂ) (Ej : ℂ → ℂ), AnalyticAt ℂ Ej 0 ∧
        ∀ z : ℂ, D p z - 1 + ∑ i ∈ Finset.Ico 1 (j + 1), b i * D (p - i) z =
          z ^ (j + 1) * Ej z := by
    intro j
    induction j with
    | zero => intro _; exact ⟨fun _ => 0, E₁, hE₁_an, fun z => by simp [hE₁_eq z]⟩
    | succ j ih =>
      intro hj
      obtain ⟨b, Ej, hEj_an, hEj_eq⟩ := ih (by omega)
      set m : ℕ := p - (j + 1)
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpm : p - m = j + 1 := by omega
      set c : ℂ := -Ej 0 * (p : ℂ) / (m : ℂ)
      let b' : ℕ → ℂ := Function.update b (j + 1) c
      let G : ℂ → ℂ := fun z => Ej z + c * q m z
      have hG0 : G 0 = 0 := by simp only [G, hq0 m, c]; field_simp [hm_ne, hp_ne]; ring
      let Ej1 : ℂ → ℂ := dslope G 0
      refine ⟨b', Ej1, analyticAt_dslope_zero (hEj_an.add (analyticAt_const.mul (hq_an m))),
        fun z => ?_⟩
      have hsum_split : ∑ i ∈ Finset.Ico 1 (j + 2), b' i * D (p - i) z =
          (∑ i ∈ Finset.Ico 1 (j + 1), b i * D (p - i) z) + c * D m z := by
        have hIco : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_Ico] at hi
          simp [b', Function.update_of_ne (by omega : i ≠ j + 1)]
        · simp [b', m]
      have hG_eq : G z = z * Ej1 z := by
        have h1 := sub_smul_dslope G 0 z
        simp only [sub_zero, smul_eq_mul, hG0] at h1
        exact h1.symm
      have hDm : D m z = z ^ (j + 1) * q m z := by dsimp [D, q]; rw [hpm]
      rw [hsum_split, ← add_assoc, hEj_eq z, hDm]
      calc z ^ (j + 1) * Ej z + c * (z ^ (j + 1) * q m z)
          = z ^ (j + 1) * G z := by dsimp [G]; ring
        _ = z ^ (j + 1) * (z * Ej1 z) := by rw [hG_eq]
        _ = z ^ (j + 2) * Ej1 z := by rw [pow_succ]; ring
  obtain ⟨b, Ep, hEp_an, hEp_eq⟩ := hind (p - 1) le_rfl
  rw [show p - 1 + 1 = p by omega] at hEp_eq
  -- Eliminate `z^p` via `Complex.log (u z)`.
  have hlog1_an : AnalyticAt ℂ (fun t : ℂ => Complex.log (1 + t)) 0 := by
    have hdiff : DifferentiableOn ℂ (fun t : ℂ => Complex.log (1 + t)) (ball 0 (1 / 2)) := by
      intro t ht
      have ht' : ‖t‖ < 1 / 2 := by simpa using ht
      have hre : 0 < (1 + t).re := by
        have h2 : -(1 / 2 : ℝ) < t.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm t)).1]
        simp only [Complex.add_re, Complex.one_re]; linarith
      exact ((Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).comp t
        ((differentiableAt_const 1).add differentiableAt_id)).differentiableWithinAt
    exact hdiff.analyticAt (ball_mem_nhds 0 (by norm_num))
  let L : ℂ → ℂ := dslope (fun t : ℂ => Complex.log (1 + t)) 0
  have hL_an : AnalyticAt ℂ L 0 := analyticAt_dslope_zero hlog1_an
  have hL0 : L 0 = 1 := by
    have hadd : HasDerivAt (fun t : ℂ => (1 : ℂ) + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hasDerivAt_id (0 : ℂ))
    have hd := hadd.clog (by simp [Complex.mem_slitPlane_iff])
    dsimp [L]; rw [dslope_same, hd.deriv]; simp
  have hL_eq : ∀ t : ℂ, Complex.log (1 + t) = t * L t := fun t => by
    have h1 := sub_smul_dslope (fun s : ℂ => Complex.log (1 + s)) 0 t
    simp only [sub_zero, smul_eq_mul, add_zero, Complex.log_one] at h1
    exact h1.symm
  let q_log : ℂ → ℂ := fun z => v z * L (z ^ p * v z)
  have hq_log_an : AnalyticAt ℂ q_log 0 := by
    have hzp : AnalyticAt ℂ (fun z : ℂ => z ^ p * v z) 0 := (analyticAt_id.pow p).mul hv_an
    have hL_at : AnalyticAt ℂ L ((0 : ℂ) ^ p * v 0) := by
      simpa [zero_pow (by omega : p ≠ 0)] using hL_an
    exact hv_an.mul (hL_at.comp (g := L) (f := fun z => z ^ p * v z) hzp)
  have hq_log0 : q_log 0 = -(p : ℂ)⁻¹ := by simp [q_log, zero_pow (by omega : p ≠ 0), hv0, hL0]
  set b_log : ℂ := (p : ℂ) * Ep 0
  let G_log : ℂ → ℂ := fun z => Ep z + b_log * q_log z
  have hG_log0 : G_log 0 = 0 := by simp only [G_log, hq_log0, b_log]; field_simp [hp_ne]; ring
  let E : ℂ → ℂ := dslope G_log 0
  refine ⟨hD_alg, ⟨E₁, hE₁_an, hE₁_eq⟩,
    ⟨b, b_log, E, analyticAt_dslope_zero (hEp_an.add (analyticAt_const.mul hq_log_an)),
      Filter.Eventually.of_forall fun z => ?_⟩⟩
  have hG_log_eq : G_log z = z * E z := by
    have h1 := sub_smul_dslope G_log 0 z
    simp only [sub_zero, smul_eq_mul, hG_log0] at h1
    exact h1.symm
  have hlog_u : Complex.log (u z) = z ^ p * q_log z := by
    dsimp [u, q_log]; rw [hL_eq (z ^ p * v z)]; ring
  rw [hEp_eq z, hlog_u]
  calc z ^ p * Ep z + b_log * (z ^ p * q_log z)
      = z ^ p * G_log z := by dsimp [G_log]; ring
    _ = z ^ p * (z * E z) := by rw [hG_log_eq]
    _ = z ^ (p + 1) * E z := by rw [pow_succ]; ring

/-! ### Section 3: Attracting Fatou Coordinate and Petal Map -/

private lemma log_inv_pow_of_norm_sub_one_le {p : ℕ} (hp : 1 ≤ p) {w : ℂ}
    (hw : ‖w - 1‖ ≤ 1 / (8 * (p : ℝ))) :
    w ≠ 0 ∧ 0 < (w⁻¹ ^ p).re ∧ Complex.log (w⁻¹ ^ p) = -(p : ℂ) * Complex.log w := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hw_half : ‖w - 1‖ ≤ 1 / 2 := hw.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith)
  have hw_ne : w ≠ 0 := fun h0 => by
    rw [h0, zero_sub, norm_neg, norm_one] at hw_half; linarith
  have hlog_diff : ‖Complex.log w - (w - 1)‖ ≤ ‖w - 1‖ ^ 2 := by
    simpa [show 1 + (w - 1) = w by ring] using norm_log_one_add_sub_self_le_sq hw_half
  have hlog_norm : ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
    have htri : ‖Complex.log w‖ ≤ ‖Complex.log w - (w - 1)‖ + ‖w - 1‖ := by
      simpa using norm_add_le (Complex.log w - (w - 1)) (w - 1)
    nlinarith [norm_nonneg (w - 1)]
  set ζ : ℂ := -(p : ℂ) * Complex.log w
  have hζ_norm : ‖ζ‖ ≤ 1 / 4 := by
    dsimp [ζ]
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    have hmul : (p : ℝ) * ‖Complex.log w‖ ≤ (p : ℝ) * (2 * (1 / (8 * (p : ℝ)))) :=
      mul_le_mul_of_nonneg_left (hlog_norm.trans (by linarith)) hp_pos.le
    have hsimp : (p : ℝ) * (2 * (1 / (8 * (p : ℝ)))) = 1 / 4 := by field_simp [hp_pos.ne']; ring
    linarith
  have hζ_im : |ζ.im| ≤ 1 / 4 := (Complex.abs_im_le_norm ζ).trans hζ_norm
  have hexp_eq : Complex.exp ζ = w⁻¹ ^ p := by
    dsimp [ζ]
    rw [show -(p : ℂ) * Complex.log w = (p : ℂ) * (-Complex.log w) by ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_log hw_ne]
  have hre_pos : 0 < (w⁻¹ ^ p).re := by
    rw [← hexp_eq, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have habs := abs_le.mp hζ_im
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hlog_eq : Complex.log (w⁻¹ ^ p) = ζ := by
    rw [← hexp_eq]
    exact Complex.log_exp (by linarith [(abs_le.mp hζ_im).1, Real.pi_gt_three])
      (by linarith [(abs_le.mp hζ_im).2, Real.pi_gt_three])
  exact ⟨hw_ne, hre_pos, hlog_eq⟩

private lemma exists_attracting_petal_coord {p : ℕ} (hp : 1 ≤ p) {r g1 : ℂ → ℂ}
    (hr : AnalyticAt ℂ r 0)
    (hg1 : ∀ᶠ z in 𝓝 (0 : ℂ), g1 z = z * (1 - (p : ℂ)⁻¹ * z ^ p + z ^ (p + 1) * r z))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (R₂ : ℝ) (ζ : ℂ → ℂ),
      DifferentiableOn ℂ ζ (parabolicWedge R₂) ∧
      InjOn ζ (parabolicWedge R₂) ∧
      (∀ w ∈ parabolicWedge R₂, 0 < ‖ζ w‖ ∧ ‖ζ w‖ < ε₀) ∧
      (∀ w ∈ parabolicWedge R₂, g1 (ζ w) = ζ (w + 1)) ∧
      (∀ w ∈ parabolicWedge R₂, Tendsto (fun k : ℕ => ζ (w + (k : ℂ))) atTop (𝓝 0)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let v : ℂ → ℂ := fun z => -(p : ℂ)⁻¹ + z * r z
  let u : ℂ → ℂ := fun z => 1 + z ^ p * v z
  let D : ℕ → ℂ → ℂ := fun m z =>
    z ^ (p - m) * ((-v z * ∑ k ∈ Finset.range m, (u z) ^ k) / (u z) ^ m)
  obtain ⟨hD_alg, ⟨E₁, hE₁_an, hE₁_eq⟩, ⟨b, b_log, E, hE_an, hE_ev⟩⟩ :=
    exists_formal_fatou_coeffs hp hr
  have hv_an : AnalyticAt ℂ v 0 := analyticAt_const.add (analyticAt_id.mul hr)
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.add ((analyticAt_id.pow p).mul hv_an)
  have hu0 : u 0 = 1 := by simp [u, zero_pow (by omega : p ≠ 0)]
  have hev_all : ∀ᶠ z in 𝓝 (0 : ℂ),
      g1 z = z * u z ∧
      (D p z - 1 + (∑ i ∈ Finset.Ico 1 p, b i * D (p - i) z) + b_log * Complex.log (u z) =
        z ^ (p + 1) * E z) ∧
      ‖u z - 1‖ ≤ 1 / (8 * (p : ℝ)) ∧
      ‖E₁ z‖ ≤ ‖E₁ 0‖ + 1 ∧ ‖E z‖ ≤ ‖E 0‖ + 1 ∧ DifferentiableAt ℂ u z := by
    have hu_small : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z - 1‖ ≤ 1 / (8 * (p : ℝ)) := by
      have hc : ContinuousAt (fun z => ‖u z - 1‖) 0 :=
        (hu_an.continuousAt.sub continuousAt_const).norm
      have hcont : Tendsto (fun z => ‖u z - 1‖) (𝓝 0) (𝓝 0) := by simpa [hu0] using hc.tendsto
      exact hcont.eventually (Iic_mem_nhds (by positivity))
    filter_upwards [hg1, hE_ev, hu_small,
      hE₁_an.continuousAt.norm.tendsto.eventually
        (Iic_mem_nhds (by linarith : ‖E₁ 0‖ < ‖E₁ 0‖ + 1)),
      hE_an.continuousAt.norm.tendsto.eventually (Iic_mem_nhds (by linarith : ‖E 0‖ < ‖E 0‖ + 1)),
      hu_an.eventually_analyticAt.mono fun _ hz => hz.differentiableAt]
      with z h1 h2 h3 h4 h5 h6
    exact ⟨by simpa [u, v] using
      (by rw [h1]; ring : g1 z = z * (1 + z ^ p * (-(p : ℂ)⁻¹ + z * r z))),
      h2, h3, h4, h5, h6⟩
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev_all
  set M₁ : ℝ := ‖E₁ 0‖ + 1
  set M_E : ℝ := ‖E 0‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hME_pos : 0 < M_E := by positivity
  let zCoord : ℂ → ℂ := fun w => Complex.exp (-Complex.log w / (p : ℂ))
  have hzCoord_diff : DifferentiableOn ℂ zCoord {w : ℂ | 0 < w.re} := fun w hw =>
    (((Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).neg.div_const
        (p : ℂ)).cexp).differentiableWithinAt
  have hzCoord_ne : ∀ w : ℂ, zCoord w ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hzCoord_pow : ∀ {w : ℂ}, 0 < w.re → (zCoord w) ^ p = w⁻¹ := fun {w} hw => by
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, zero_re] at hw; exact lt_irrefl _ hw
    dsimp [zCoord]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp_ne, Complex.exp_neg, Complex.exp_log hw_ne]
  have hzCoord_norm : ∀ {w : ℂ}, 0 < w.re → ‖zCoord w‖ = ‖w‖ ^ (-(1 : ℝ) / (p : ℝ)) :=
      fun {w} hw => by
    have hw_pos : 0 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
    dsimp [zCoord]
    rw [Complex.norm_exp, show (-Complex.log w / (p : ℂ)).re = -(Real.log ‖w‖) / (p : ℝ) by
      rw [← Complex.ofReal_natCast, div_ofReal_re, neg_re, Complex.log_re],
      Real.rpow_def_of_pos hw_pos]
    congr 1; ring
  -- Summability of the `p`-series tail `M_E * ((3/4) * (k + 1)) ^ (-(1 + 1/p))`.
  set expR : ℝ := 1 + 1 / (p : ℝ)
  have hexpR_gt1 : 1 < expR := by dsimp [expR]; linarith [one_div_pos.mpr hp_pos]
  let tailTerm : ℕ → ℝ := fun k => M_E * ((3 / 4 : ℝ) * ((k : ℝ) + 1)) ^ (-expR)
  have htail_summ : Summable tailTerm := by
    have hshift : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) ^ expR)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hexpR_gt1)
    refine (hshift.mul_left (M_E * ((3 / 4 : ℝ) ^ (-expR)))).congr fun k => ?_
    dsimp [tailTerm]
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num),
      Real.rpow_neg (by positivity)]
    push_cast; ring
  have htail_tend : Tendsto (fun K : ℕ => ∑' k : ℕ, tailTerm (k + K)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun K : ℕ => (∑' k : ℕ, tailTerm k) - ∑ k ∈ Finset.range K, tailTerm k)
        atTop (𝓝 ((∑' k : ℕ, tailTerm k) - ∑' k : ℕ, tailTerm k)) :=
      tendsto_const_nhds.sub htail_summ.hasSum.tendsto_sum_nat
    rw [sub_self] at h2
    exact h2.congr fun K => by linarith [htail_summ.sum_add_tsum_nat_add K]
  obtain ⟨K₀, hK₀⟩ := (htail_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).exists
  set B_b : ℝ := ∑ i ∈ Finset.Ico 1 p, ‖b i‖
  have hBb_nonneg : 0 ≤ B_b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C_Q : ℝ := B_b + ‖b_log‖ / (p : ℝ) + 1
  have hCQ_pos : 0 < C_Q := by positivity
  set δ₀ : ℝ := min (min δ ε₀) (min (1 / (4 * M₁)) (1 / (16 * C_Q)))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ_pos hε₀) (lt_min (by positivity) (by positivity))
  set R₁ : ℝ := max (max 16 ((3 / 4 : ℝ) * ((K₀ : ℝ) + 1))) (δ₀⁻¹ ^ p + 2)
  have hR₁_16 : 16 ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_K₀ : (3 / 4 : ℝ) * ((K₀ : ℝ) + 1) ≤ R₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hR₁_δ₀ : δ₀⁻¹ ^ p + 2 ≤ R₁ := le_max_right _ _
  have hz_small : ∀ {w : ℂ}, R₁ < w.re → ‖zCoord w‖ < δ₀ := fun {w} hw => by
    have hw_pos : 0 < w.re := lt_trans hR₁_pos hw
    have hwnorm_pos : 0 < ‖w‖ := hw_pos.trans_le (Complex.re_le_norm w)
    have h1 : δ₀⁻¹ ^ p < ‖w‖ := lt_of_le_of_lt (by linarith) (hw.trans_le (Complex.re_le_norm w))
    rw [hzCoord_norm hw_pos, neg_div, Real.rpow_neg (by positivity),
      inv_lt_comm₀ (Real.rpow_pos_of_pos hwnorm_pos _) hδ₀_pos]
    have h3 : (δ₀⁻¹ ^ p) ^ ((1 : ℝ) / (p : ℝ)) = δ₀⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [← h3]
    exact Real.rpow_lt_rpow (by positivity) h1 (by positivity)
  have hz_ball : ∀ {w : ℂ}, R₁ < w.re → dist (zCoord w) 0 < δ := fun hw => by
    rw [dist_zero_right]
    exact (hz_small hw).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  -- Induced map `G w = w * (u (zCoord w))⁻¹ ^ p` on `{w | R₁ < w.re}`.
  let G : ℂ → ℂ := fun w => w * (u (zCoord w))⁻¹ ^ p
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | R₁ < w.re} := fun w hw => by
    have hw_pos : 0 < w.re := lt_trans hR₁_pos hw
    have hpz := hδ_prop (hz_ball hw)
    have hu_ne : u (zCoord w) ≠ 0 := (log_inv_pow_of_norm_sub_one_le hp hpz.2.2.1).1
    have hcomp : DifferentiableAt ℂ (fun x => u (zCoord x)) w :=
      hpz.2.2.2.2.2.comp w ((hzCoord_diff w hw_pos).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_pos))
    exact (differentiableAt_id.mul ((hcomp.inv hu_ne).pow p)).differentiableWithinAt
  have hG_re_step : ∀ {w : ℂ}, R₁ < w.re → w.re + 3 / 4 ≤ (G w).re := fun {w} hw => by
    have hw_pos : 0 < w.re := lt_trans hR₁_pos hw
    have hpz := hδ_prop (hz_ball hw)
    have hu_ne : u (zCoord w) ≠ 0 := (log_inv_pow_of_norm_sub_one_le hp hpz.2.2.1).1
    have hGw_sub : G w - w = D p (zCoord w) := by
      have h1 := hD_alg p hp le_rfl (zCoord w) (hzCoord_ne w) hu_ne
      rw [mul_inv, mul_pow, inv_pow, hzCoord_pow hw_pos, inv_inv] at h1
      exact h1
    have hbd : ‖G w - (w + 1)‖ ≤ 1 / 4 := by
      rw [show G w - (w + 1) = (G w - w) - 1 by ring, hGw_sub, hE₁_eq, norm_mul]
      have hz_le : ‖zCoord w‖ ≤ 1 / (4 * M₁) :=
        (hz_small hw).le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc ‖zCoord w‖ * ‖E₁ (zCoord w)‖
          ≤ (1 / (4 * M₁)) * M₁ := mul_le_mul hz_le hpz.2.2.2.1 (norm_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp [hM₁_pos.ne']
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbd)).1
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h2
    linarith
  have hG_conj_z : ∀ {w : ℂ}, R₁ < w.re →
      -Complex.log (G w) / (p : ℂ) = -Complex.log w / (p : ℂ) + Complex.log (u (zCoord w)) ∧
      zCoord (G w) = g1 (zCoord w) := fun {w} hw => by
    have hw_pos : 0 < w.re := lt_trans hR₁_pos hw
    have hpz := hδ_prop (hz_ball hw)
    obtain ⟨hu_ne, hre_u, hlog_u⟩ := log_inv_pow_of_norm_sub_one_le hp hpz.2.2.1
    have hlog_G : Complex.log (G w) = Complex.log w - (p : ℂ) * Complex.log (u (zCoord w)) := by
      dsimp [G]; rw [log_mul_of_re_pos hw_pos hre_u, hlog_u]; ring
    have h1 : -Complex.log (G w) / (p : ℂ) =
        -Complex.log w / (p : ℂ) + Complex.log (u (zCoord w)) := by
      rw [hlog_G]; field_simp [hp_ne]; ring
    exact ⟨h1, by dsimp [zCoord]; rw [h1, Complex.exp_add, Complex.exp_log hu_ne, hpz.1]⟩
  -- Approximate Fatou coordinate `Q`.
  let Q : ℂ → ℂ := fun w =>
    w + (∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i)) +
      b_log * (-Complex.log w / (p : ℂ))
  have hQ_diff : DifferentiableOn ℂ Q {w : ℂ | R₁ < w.re} := fun w hw => by
    have hw_pos : 0 < w.re := lt_trans hR₁_pos hw
    have hlog_at := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw_pos))
    have hz_at := (hzCoord_diff w hw_pos).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_pos)
    have hsum : DifferentiableAt ℂ
        (fun x => ∑ i ∈ Finset.Ico 1 p, b i * (zCoord x)⁻¹ ^ (p - i)) w :=
      DifferentiableAt.fun_sum fun i _ =>
        (differentiableAt_const (b i)).mul ((hz_at.inv (hzCoord_ne w)).pow (p - i))
    exact ((differentiableAt_id.add hsum).add
      ((differentiableAt_const b_log).mul (hlog_at.neg.div_const (p : ℂ)))).differentiableWithinAt
  have hQ_step : ∀ {w : ℂ}, R₁ < w.re → ‖Q (G w) - Q w - 1‖ ≤ M_E * ‖w‖ ^ (-expR) :=
      fun {w} hw => by
    have hw_pos : 0 < w.re := lt_trans hR₁_pos hw
    have hpz := hδ_prop (hz_ball hw)
    have hu_ne : u (zCoord w) ≠ 0 := (log_inv_pow_of_norm_sub_one_le hp hpz.2.2.1).1
    obtain ⟨hlog_shift, hzG⟩ := hG_conj_z hw
    have hGw_sub : G w - w = D p (zCoord w) := by
      have h1 := hD_alg p hp le_rfl (zCoord w) (hzCoord_ne w) hu_ne
      rw [mul_inv, mul_pow, inv_pow, hzCoord_pow hw_pos, inv_inv] at h1
      exact h1
    have hsum_diff : (∑ i ∈ Finset.Ico 1 p, b i * (zCoord (G w))⁻¹ ^ (p - i)) -
        (∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i)) =
        ∑ i ∈ Finset.Ico 1 p, b i * D (p - i) (zCoord w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [← mul_sub, hzG.trans hpz.1, hD_alg (p - i) (by omega) (Nat.sub_le p i)
        (zCoord w) (hzCoord_ne w) hu_ne]
    have hQ_eq : Q (G w) - Q w - 1 = (zCoord w) ^ (p + 1) * E (zCoord w) := by
      have h1 : Q (G w) - Q w - 1 = (G w - w - 1) +
          ((∑ i ∈ Finset.Ico 1 p, b i * (zCoord (G w))⁻¹ ^ (p - i)) -
            (∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i))) +
          b_log * ((-Complex.log (G w) / (p : ℂ)) - (-Complex.log w / (p : ℂ))) := by
        dsimp [Q]; ring
      rw [h1, hGw_sub, hsum_diff, hlog_shift, add_sub_cancel_left, hpz.2.1]
    rw [hQ_eq, norm_mul, norm_pow, hzCoord_norm hw_pos]
    have hpow_eq : (‖w‖ ^ (-(1 : ℝ) / (p : ℝ))) ^ (p + 1) = ‖w‖ ^ (-expR) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
      congr 1; dsimp [expR]; push_cast; field_simp [hp_pos.ne']
    rw [hpow_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hpz.2.2.2.2.1 (Real.rpow_nonneg (norm_nonneg w) _)
  have hiter_re : ∀ (k : ℕ) {w : ℂ}, R₁ < w.re → R₁ + (3 / 4 : ℝ) * k < (G^[k] w).re := by
    intro k w hw
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      have hk : R₁ < (G^[k] w).re := by linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) * k by positivity]
      rw [Function.iterate_succ_apply']
      push_cast; linarith [hG_re_step hk]
  have hiter_diff : ∀ k : ℕ, DifferentiableOn ℂ (G^[k]) {w : ℂ | R₁ < w.re} := by
    intro k
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih =>
      have hcomp : G^[k + 1] = G ∘ G^[k] := by ext w; exact Function.iterate_succ_apply' G k w
      rw [hcomp]
      exact hG_diff.comp ih fun w hw => by
        change R₁ < (G^[k] w).re
        linarith [hiter_re k hw, show (0 : ℝ) ≤ (3 / 4 : ℝ) * k by positivity]
  -- Define `Φn k w := Q (G^[k] w) - k` and extract uniform limit `Φ`.
  let Φn : ℕ → ℂ → ℂ := fun k w => Q (G^[k] w) - (k : ℂ)
  have hΦn_diff : ∀ k : ℕ, DifferentiableOn ℂ (Φn k) {w : ℂ | R₁ < w.re} := fun k =>
    (hQ_diff.comp (hiter_diff k) fun w hw => by
      change R₁ < (G^[k] w).re
      linarith [hiter_re k hw, show (0 : ℝ) ≤ (3 / 4 : ℝ) * k by positivity]).sub
      (differentiableOn_const _)
  have hΦn_step : ∀ (k : ℕ) {w : ℂ}, R₁ < w.re →
      ‖Φn (k + 1) w - Φn k w‖ ≤ tailTerm (k + K₀) := fun k {w} hw => by
    have hk_re := hiter_re k hw
    have hk : R₁ < (G^[k] w).re := by linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) * k by positivity]
    have hdiff_eq : Φn (k + 1) w - Φn k w = Q (G (G^[k] w)) - Q (G^[k] w) - 1 := by
      change Q (G^[k + 1] w) - ((k + 1 : ℕ) : ℂ) - (Q (G^[k] w) - (k : ℂ)) = _
      rw [Function.iterate_succ_apply']; push_cast; ring
    rw [hdiff_eq]
    have hnorm_ge : (3 / 4 : ℝ) * ((k + K₀ : ℕ) + 1 : ℝ) ≤ ‖G^[k] w‖ :=
      (by push_cast; linarith : (3 / 4 : ℝ) * ((k + K₀ : ℕ) + 1 : ℝ) ≤ (G^[k] w).re).trans
        (Complex.re_le_norm _)
    exact (hQ_step hk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by linarith)) hME_pos.le)
  have htail_shift_summ : Summable (fun k : ℕ => tailTerm (k + K₀)) :=
    (summable_nat_add_iff K₀).mpr htail_summ
  have hΦ_cauchy : ∀ w : ℂ, R₁ < w.re → ∃ L : ℂ, Tendsto (fun k => Φn k w) atTop (𝓝 L) :=
    fun w hw => cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (htail_shift_summ.of_nonneg_of_le (fun _ => dist_nonneg) fun k => by
        rw [dist_comm, dist_eq_norm]; exact hΦn_step k hw))
  classical
  let Φ : ℂ → ℂ := fun w => if hw : R₁ < w.re then Classical.choose (hΦ_cauchy w hw) else 0
  have hΦ_tend : ∀ {w : ℂ}, R₁ < w.re → Tendsto (fun k => Φn k w) atTop (𝓝 (Φ w)) := fun hw => by
    simp only [Φ, hw, ↓reduceDIte]; exact Classical.choose_spec (hΦ_cauchy _ hw)
  have hΦ_unif : ∀ (m : ℕ) {w : ℂ}, R₁ < w.re →
      ‖Φ w - Φn m w‖ ≤ ∑' k : ℕ, tailTerm (k + m + K₀) := fun m {w} hw => by
    have htele : ∀ n : ℕ,
        ‖Φn (m + n) w - Φn m w‖ ≤ ∑ k ∈ Finset.range n, tailTerm (k + m + K₀) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have htri : ‖Φn (m + (n + 1)) w - Φn m w‖ ≤
            ‖Φn (m + n) w - Φn m w‖ + ‖Φn (m + n + 1) w - Φn (m + n) w‖ := by
          have heq : Φn (m + (n + 1)) w - Φn m w =
              (Φn (m + n) w - Φn m w) + (Φn (m + n + 1) w - Φn (m + n) w) := by
            rw [show m + (n + 1) = m + n + 1 by omega]; ring
          rw [heq]; exact norm_add_le _ _
        have hstep := hΦn_step (m + n) hw
        rw [show m + n + K₀ = n + m + K₀ by omega] at hstep
        rw [Finset.sum_range_succ]; linarith
    have hs_m : Summable (fun k : ℕ => tailTerm (k + m + K₀)) := by
      have : (fun k : ℕ => tailTerm (k + m + K₀)) = fun k : ℕ => tailTerm (k + (m + K₀)) := by
        ext k; congr 1; omega
      rw [this]; exact (summable_nat_add_iff (m + K₀)).mpr htail_summ
    have ht1 : Tendsto (fun n => ‖Φn (m + n) w - Φn m w‖) atTop (𝓝 ‖Φ w - Φn m w‖) :=
      (((tendsto_add_atTop_iff_nat m).mpr (hΦ_tend hw)).congr
        (fun n => by congr 1; omega)).sub tendsto_const_nhds |>.norm
    exact le_of_tendsto_of_tendsto ht1 hs_m.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall htele)
  have hΦ_approx_Q : ∀ {w : ℂ}, R₁ < w.re → ‖Φ w - Q w‖ ≤ 1 / 16 := fun {w} hw => by
    have h1 := hΦ_unif 0 hw
    have h0 : Φn 0 w = Q w := by simp [Φn]
    rw [h0] at h1
    simpa using h1.trans hK₀
  have hopen_R₁ : IsOpen {w : ℂ | R₁ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | R₁ < w.re} := by
    have hunif : TendstoUniformlyOn Φn Φ atTop {w : ℂ | R₁ < w.re} := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend0 : Tendsto (fun m : ℕ => ∑' k : ℕ, tailTerm (k + m + K₀)) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat K₀).mpr htail_tend).congr
          fun m => tsum_congr fun k => by congr 1; omega
      filter_upwards [htend0.eventually (Iio_mem_nhds hε)] with m hm w hw
      rw [dist_eq_norm]
      exact (hΦ_unif m hw).trans_lt hm
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall hΦn_diff) hopen_R₁
  have hΦ_conj : ∀ {w : ℂ}, R₁ < w.re → Φ (G w) = Φ w + 1 := fun {w} hw => by
    have h1 := hΦ_tend (by linarith [hG_re_step hw] : R₁ < (G w).re)
    have h2 : Tendsto (fun k => Φn (k + 1) w + 1) atTop (𝓝 (Φ w + 1)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr (hΦ_tend hw)).add tendsto_const_nhds
    exact tendsto_nhds_unique h1 (h2.congr fun k => by
      change Q (G^[k + 1] w) - ((k + 1 : ℕ) : ℂ) + 1 = Q (G^[k] (G w)) - (k : ℂ)
      rw [Function.iterate_succ_apply]; push_cast; ring)
  -- Derivative estimate `‖deriv Φ v - 1‖ ≤ 1 / 4` on `{v | R₁ + 2 < v.re}`.
  set R₁' : ℝ := R₁ + 2
  have hΦ_deriv : ∀ v : ℂ, R₁' < v.re → ‖deriv Φ v - 1‖ ≤ 1 / 4 := fun v hv => by
    let g_err : ℂ → ℂ := fun w => Φ w - Q w
    have hsub : closedBall v 1 ⊆ {w : ℂ | R₁ < w.re} := fun w hw => by
      have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.mp hw))).1
      simp only [Complex.sub_re] at hre
      change R₁ < w.re; linarith
    have hg_diff : DifferentiableOn ℂ g_err {w : ℂ | R₁ < w.re} := hΦ_diff.sub hQ_diff
    have hg_deriv : ‖deriv g_err v‖ ≤ 1 / 16 := by
      have hg_dc : DiffContOnCl ℂ g_err (ball v 1) :=
        ⟨hg_diff.mono (ball_subset_closedBall.trans hsub),
          hg_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
      simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hg_dc
        (C := 1 / 16) fun w hw => hΦ_approx_Q (hsub (sphere_subset_closedBall hw))
    have hv_mem : v ∈ {w : ℂ | R₁ < w.re} := by change R₁ < v.re; linarith
    have hv_pos : 0 < v.re := by linarith
    have hv_norm_gt1 : 1 < ‖v‖ := (by linarith : 1 < v.re).trans_le (Complex.re_le_norm v)
    have hlog_at := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hv_pos))
    let qTerm : ℕ → ℂ := fun i =>
      b i * ((zCoord v)⁻¹ ^ (p - i) * ((((p - i : ℕ) : ℂ) / (p : ℂ)) * v⁻¹))
    have hterm_hd : ∀ i ∈ Finset.Ico 1 p,
        HasDerivAt (fun w => b i * (zCoord w)⁻¹ ^ (p - i)) (qTerm i) v := fun i _ => by
      have heq : (fun w => b i * (zCoord w)⁻¹ ^ (p - i)) =
          fun w => b i * Complex.exp (((p - i : ℕ) : ℂ) * (Complex.log w / (p : ℂ))) := by
        ext w; dsimp [zCoord]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 2; ring
      rw [heq]
      convert (((hlog_at.div_const (p : ℂ)).const_mul _).cexp).const_mul (b i) using 1
      dsimp [qTerm, zCoord]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, show -(-Complex.log v / (p : ℂ)) =
        Complex.log v / (p : ℂ) by ring]
      ring
    have hQ_hd : HasDerivAt Q (1 + (∑ i ∈ Finset.Ico 1 p, qTerm i) + b_log * (-v⁻¹ / (p : ℂ))) v :=
      ((hasDerivAt_id v).fun_add (HasDerivAt.fun_sum hterm_hd)).fun_add
        ((hlog_at.neg.div_const (p : ℂ)).const_mul b_log)
    have hΦ_at := (hΦ_diff v hv_mem).differentiableAt (hopen_R₁.mem_nhds hv_mem)
    have hg_at : HasDerivAt g_err (deriv Φ v - deriv Q v) v :=
      hΦ_at.hasDerivAt.sub hQ_hd.differentiableAt.hasDerivAt
    have hQ_deriv_bd : ‖deriv Q v - 1‖ ≤ 1 / 16 := by
      rw [hQ_hd.deriv, show 1 + (∑ i ∈ Finset.Ico 1 p, qTerm i) + b_log * (-v⁻¹ / (p : ℂ)) - 1 =
        (∑ i ∈ Finset.Ico 1 p, qTerm i) + b_log * (-v⁻¹ / (p : ℂ)) by ring]
      have hterm_bd : ∀ i ∈ Finset.Ico 1 p, ‖qTerm i‖ ≤ ‖b i‖ * ‖zCoord v‖ := fun i hi => by
        simp only [Finset.mem_Ico] at hi
        dsimp [qTerm]
        rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_mul, norm_div, Complex.norm_natCast,
          Complex.norm_natCast, norm_inv, hzCoord_norm hv_pos]
        have hfrac_le : ((p - i : ℕ) : ℝ) / (p : ℝ) ≤ 1 :=
          (div_le_one hp_pos).mpr (by exact_mod_cast Nat.sub_le p i)
        have hpow_comb : (‖v‖ ^ (-(1 : ℝ) / (p : ℝ)))⁻¹ ^ (p - i) * ‖v‖⁻¹ =
            ‖v‖ ^ (-(i : ℝ) / (p : ℝ)) := by
          rw [← Real.rpow_neg (norm_nonneg v), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg v),
            ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
          congr 1; rw [Nat.cast_sub hi.2.le]; field_simp [hp_pos.ne']; ring
        have hrpow_le : ‖v‖ ^ (-(i : ℝ) / (p : ℝ)) ≤ ‖v‖ ^ (-(1 : ℝ) / (p : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hv_norm_gt1.le
            ((div_le_div_iff_of_pos_right hp_pos).mpr (by
              have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
              linarith))
        have hmul1 :
            (‖v‖ ^ (-(1 : ℝ) / (p : ℝ)))⁻¹ ^ (p - i) * (((p - i : ℕ) : ℝ) / (p : ℝ) * ‖v‖⁻¹) ≤
              ‖v‖ ^ (-(1 : ℝ) / (p : ℝ)) := by
          calc (‖v‖ ^ (-(1 : ℝ) / (p : ℝ)))⁻¹ ^ (p - i) *
                (((p - i : ℕ) : ℝ) / (p : ℝ) * ‖v‖⁻¹)
              ≤ (‖v‖ ^ (-(1 : ℝ) / (p : ℝ)))⁻¹ ^ (p - i) * (1 * ‖v‖⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac_le (by positivity))
                  (by positivity)
            _ = ‖v‖ ^ (-(i : ℝ) / (p : ℝ)) := by rw [one_mul, hpow_comb]
            _ ≤ ‖v‖ ^ (-(1 : ℝ) / (p : ℝ)) := hrpow_le
        exact mul_le_mul_of_nonneg_left hmul1 (norm_nonneg _)
      have hsum_bd : ‖∑ i ∈ Finset.Ico 1 p, qTerm i‖ ≤ B_b * ‖zCoord v‖ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans (by rw [← Finset.sum_mul]))
      have hlog_bd : ‖b_log * (-v⁻¹ / (p : ℂ))‖ ≤ (‖b_log‖ / (p : ℝ)) * ‖zCoord v‖ := by
        rw [norm_mul, norm_div, norm_neg, norm_inv, Complex.norm_natCast, hzCoord_norm hv_pos]
        have hinv_le : ‖v‖⁻¹ ≤ ‖v‖ ^ (-(1 : ℝ) / (p : ℝ)) := by
          rw [← Real.rpow_neg_one, neg_div]
          exact Real.rpow_le_rpow_of_exponent_le hv_norm_gt1.le
            (by linarith [(div_le_one hp_pos).mpr (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℝ))])
        calc ‖b_log‖ * (‖v‖⁻¹ / (p : ℝ)) = (‖b_log‖ / (p : ℝ)) * ‖v‖⁻¹ := by ring
          _ ≤ (‖b_log‖ / (p : ℝ)) * ‖v‖ ^ (-(1 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
      have hz_le : ‖zCoord v‖ ≤ 1 / (16 * C_Q) :=
        (hz_small hv_mem).le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖(∑ i ∈ Finset.Ico 1 p, qTerm i) + b_log * (-v⁻¹ / (p : ℂ))‖
          ≤ B_b * ‖zCoord v‖ + (‖b_log‖ / (p : ℝ)) * ‖zCoord v‖ :=
            (norm_add_le _ _).trans (add_le_add hsum_bd hlog_bd)
        _ ≤ C_Q * ‖zCoord v‖ := by
            have : B_b + ‖b_log‖ / (p : ℝ) ≤ C_Q := by dsimp [C_Q]; linarith
            nlinarith [norm_nonneg (zCoord v)]
        _ ≤ C_Q * (1 / (16 * C_Q)) := mul_le_mul_of_nonneg_left hz_le hCQ_pos.le
        _ = 1 / 16 := by field_simp [hCQ_pos.ne']
    rw [show deriv Φ v - 1 = deriv g_err v + (deriv Q v - 1) by rw [hg_at.deriv]; ring]
    linarith [norm_add_le (deriv g_err v) (deriv Q v - 1)]
  -- Estimate `‖Φ w - w‖ ≤ (w.re - R₁') / 8` on `parabolicWedge R₂`.
  set θ : ℝ := 1 - 1 / (p : ℝ)
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]; linarith [(div_le_one hp_pos).mpr (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℝ))]
  have hθ_le1 : θ ≤ 1 := by dsimp [θ]; linarith [one_div_pos.mpr hp_pos]
  set α₁ : ℝ := (1 / (64 * (B_b + 1))) ^ p
  have hα₁_pos : 0 < α₁ := by positivity
  set α₂ : ℝ := (64 * (‖b_log‖ / (p : ℝ) + 1))⁻¹
  have hα₂_pos : 0 < α₂ := by positivity
  set C_const : ℝ := 1 / 16 + B_b * α₁ ^ (-θ) + (‖b_log‖ / (p : ℝ)) * (|Real.log α₂| + π)
  set R₂ : ℝ := max (R₁' + 8) (2 * R₁' + 16 * C_const + 16)
  have hR₂_ge2 : R₁' + 2 ≤ R₂ := by
    linarith [le_max_left (R₁' + 8) (2 * R₁' + 16 * C_const + 16)]
  have hR₂_gt : R₁' < R₂ := by linarith
  have hΦ_wedge : ∀ w ∈ parabolicWedge R₂, ‖Φ w - w‖ ≤ (w.re - R₁') / 8 := fun w hw => by
    have hw_re_gt : R₂ < w.re := by rw [mem_parabolicWedge_iff] at hw; linarith [abs_nonneg w.im]
    have hw_re1 : R₁ < w.re := by linarith
    have hw_pos : 0 < w.re := by linarith
    have hw_norm_ge : 1 ≤ ‖w‖ := (by linarith : (1 : ℝ) ≤ w.re).trans (Complex.re_le_norm w)
    have hw_norm_le : ‖w‖ ≤ 2 * w.re := by
      rw [mem_parabolicWedge_iff] at hw
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw_pos] at h1; linarith
    have hpow_bd : ‖w‖ ^ θ ≤ (1 / (64 * (B_b + 1))) * ‖w‖ + α₁ ^ (-θ) := by
      have ht : (α₁ * ‖w‖) ^ θ ≤ α₁ * ‖w‖ + 1 := by
        rcases le_total (α₁ * ‖w‖) 1 with hle | hge
        · exact (Real.rpow_le_one (by positivity) hle hθ_nonneg).trans
            (by linarith [mul_nonneg hα₁_pos.le (norm_nonneg w)])
        · exact (Real.rpow_le_rpow_of_exponent_le hge hθ_le1).trans
            (by rw [Real.rpow_one]; linarith)
      have hsplit : ‖w‖ ^ θ = α₁ ^ (-θ) * (α₁ * ‖w‖) ^ θ := by
        rw [Real.mul_rpow hα₁_pos.le (norm_nonneg w), ← mul_assoc,
          ← Real.rpow_add hα₁_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hα₁_pow : α₁ ^ (-θ) * α₁ = 1 / (64 * (B_b + 1)) := by
        have h1 : α₁ ^ (-θ) * α₁ = α₁ ^ (1 / (p : ℝ)) := by
          conv_rhs => rw [show (1 : ℝ) / (p : ℝ) = -θ + 1 by dsimp [θ]; ring]
          rw [Real.rpow_add hα₁_pos, Real.rpow_one]
        rw [h1]; dsimp [α₁]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      calc ‖w‖ ^ θ = α₁ ^ (-θ) * (α₁ * ‖w‖) ^ θ := hsplit
        _ ≤ α₁ ^ (-θ) * (α₁ * ‖w‖ + 1) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = (α₁ ^ (-θ) * α₁) * ‖w‖ + α₁ ^ (-θ) := by ring
        _ = (1 / (64 * (B_b + 1))) * ‖w‖ + α₁ ^ (-θ) := by rw [hα₁_pow]
    have hsum_bd : ‖∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i)‖ ≤
        w.re / 32 + B_b * α₁ ^ (-θ) := by
      have hterm : ∀ i ∈ Finset.Ico 1 p, ‖b i * (zCoord w)⁻¹ ^ (p - i)‖ ≤ ‖b i‖ * ‖w‖ ^ θ := by
        intro i hi; simp only [Finset.mem_Ico] at hi
        rw [norm_mul, norm_pow, norm_inv, hzCoord_norm hw_pos, ← Real.rpow_neg (norm_nonneg w),
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw_norm_ge ?_)
          (norm_nonneg _)
        dsimp [θ]; rw [Nat.cast_sub hi.2.le]
        rw [show -(-(1 : ℝ) / (p : ℝ)) * ((p : ℝ) - (i : ℝ)) = 1 - (i : ℝ) / (p : ℝ) by
          field_simp [hp_pos.ne']]
        linarith [div_le_div_of_nonneg_right (by exact_mod_cast hi.1 : (1 : ℝ) ≤ (i : ℝ)) hp_pos.le]
      have h1 : ‖∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i)‖ ≤ B_b * ‖w‖ ^ θ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (by rw [← Finset.sum_mul]))
      have hBb_mul : B_b * (1 / (64 * (B_b + 1))) * ‖w‖ ≤ w.re / 32 := by
        have hfrac : B_b * (1 / (64 * (B_b + 1))) ≤ 1 / 64 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc B_b * (1 / (64 * (B_b + 1))) * ‖w‖
            ≤ (1 / 64) * (2 * w.re) := mul_le_mul hfrac hw_norm_le (norm_nonneg w) (by norm_num)
          _ = w.re / 32 := by ring
      calc _ ≤ B_b * ((1 / (64 * (B_b + 1))) * ‖w‖ + α₁ ^ (-θ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hpow_bd hBb_nonneg)
        _ = B_b * (1 / (64 * (B_b + 1))) * ‖w‖ + B_b * α₁ ^ (-θ) := by ring
        _ ≤ w.re / 32 + B_b * α₁ ^ (-θ) := by linarith
    have hlog_bd : ‖b_log * (-Complex.log w / (p : ℂ))‖ ≤
        w.re / 32 + (‖b_log‖ / (p : ℝ)) * (|Real.log α₂| + π) := by
      have hlog_real : Real.log ‖w‖ ≤ 2 * α₂ * w.re + |Real.log α₂| := by
        have h1 := Real.log_le_log (by linarith) hw_norm_le
        have h2 : Real.log (2 * w.re) = Real.log (α₂ * (2 * w.re)) - Real.log α₂ := by
          rw [Real.log_mul hα₂_pos.ne' (by positivity)]; ring
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < α₂ * (2 * w.re)),
          neg_le_abs (Real.log α₂)]
      have hlog_cplx : ‖Complex.log w‖ ≤ 2 * α₂ * w.re + |Real.log α₂| + π := by
        have hsplit : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * I := by
          rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
        have hnorm : ‖Complex.log w‖ ≤ ‖(Real.log ‖w‖ : ℂ)‖ + ‖(Complex.arg w : ℂ) * I‖ := by
          rw [hsplit]; exact norm_add_le _ _
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hw_norm_ge)] at hnorm
        linarith [Complex.abs_arg_le_pi w]
      have hcoeff : (‖b_log‖ / (p : ℝ)) * (2 * α₂) ≤ 1 / 32 := by
        dsimp [α₂]
        rw [show (‖b_log‖ / (p : ℝ)) * (2 * (64 * (‖b_log‖ / (p : ℝ) + 1))⁻¹) =
          (2 * (‖b_log‖ / (p : ℝ))) / (64 * (‖b_log‖ / (p : ℝ) + 1)) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (0 : ℝ) ≤ ‖b_log‖ / (p : ℝ) by positivity]
      rw [norm_mul, norm_div, norm_neg, Complex.norm_natCast]
      calc ‖b_log‖ * (‖Complex.log w‖ / (p : ℝ)) = (‖b_log‖ / (p : ℝ)) * ‖Complex.log w‖ := by ring
        _ ≤ (‖b_log‖ / (p : ℝ)) * (2 * α₂ * w.re + (|Real.log α₂| + π)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (‖b_log‖ / (p : ℝ)) * (2 * α₂) * w.re +
              (‖b_log‖ / (p : ℝ)) * (|Real.log α₂| + π) := by ring
        _ ≤ (1 / 32) * w.re + (‖b_log‖ / (p : ℝ)) * (|Real.log α₂| + π) := by
            linarith [mul_le_mul_of_nonneg_right hcoeff hw_pos.le]
        _ = w.re / 32 + (‖b_log‖ / (p : ℝ)) * (|Real.log α₂| + π) := by ring
    have htri : ‖Φ w - w‖ ≤ ‖Φ w - Q w‖ + ‖Q w - w‖ := by
      rw [show Φ w - w = (Φ w - Q w) + (Q w - w) by ring]; exact norm_add_le _ _
    have hQ_bd : ‖Q w - w‖ ≤ w.re / 16 + B_b * α₁ ^ (-θ) +
        (‖b_log‖ / (p : ℝ)) * (|Real.log α₂| + π) := by
      rw [show Q w - w = (∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i)) +
        b_log * (-Complex.log w / (p : ℂ)) by dsimp [Q]; ring]
      linarith [norm_add_le (∑ i ∈ Finset.Ico 1 p, b i * (zCoord w)⁻¹ ^ (p - i))
        (b_log * (-Complex.log w / (p : ℂ)))]
    have hR₂_C : 2 * R₁' + 16 * C_const + 16 ≤ R₂ := le_max_right _ _
    dsimp [C_const] at hR₂_C
    linarith [hΦ_approx_Q hw_re1]
  -- Invert `Φ` on `parabolicWedge R₂` and assemble `ζ w := zCoord (γ w)`.
  obtain ⟨γ, hγ_diff, hγ_inj, hγ_maps, hγ_right, hΦ_inj⟩ :=
    exists_wedge_right_inverse_of_coord_approx hR₂_ge2
      (hΦ_diff.mono fun w hw => by change R₁ < w.re; change R₁' < w.re at hw; linarith)
      hΦ_deriv hΦ_wedge
  have hγ_approx : ∀ w ∈ parabolicWedge R₂, ‖γ w - w‖ ≤ (w.re - R₁') / 4 := fun w hw => by
    have hopen' : IsOpen {v : ℂ | R₁' < v.re} := isOpen_lt continuous_const Complex.continuous_re
    have hconv' : Convex ℝ {v : ℂ | R₁' < v.re} := fun x hx y hy a b ha hb hab => by
      change R₁' < (a • x + b • y).re
      change R₁' < x.re at hx; change R₁' < y.re at hy
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases ha.lt_or_eq with ha' | rfl
      · nlinarith
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
    have hdiff_sub : DifferentiableOn ℂ (fun z => Φ z - z) {v : ℂ | R₁' < v.re} :=
      (hΦ_diff.mono fun z hz => by change R₁ < z.re; change R₁' < z.re at hz; linarith).sub
        differentiableOn_id
    have hw_mem' : w ∈ {v : ℂ | R₁' < v.re} := by
      change R₁' < w.re; rw [mem_parabolicWedge_iff] at hw; linarith [abs_nonneg w.im]
    have hlip : ‖(Φ (γ w) - γ w) - (Φ w - w)‖ ≤ (1 / 4 : ℝ) * ‖γ w - w‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hdiff_sub z hz).differentiableAt (hopen'.mem_nhds hz))
        (fun z hz => by
          have hz1 : R₁ < z.re := by change R₁' < z.re at hz; linarith
          have hd : HasDerivAt (fun x => Φ x - x) (deriv Φ z - 1) z :=
            ((hΦ_diff z hz1).differentiableAt (hopen_R₁.mem_nhds hz1)).hasDerivAt.sub
              (hasDerivAt_id z)
          rw [hd.deriv]; exact hΦ_deriv z hz)
        hconv' hw_mem' (hγ_maps hw)
    rw [hγ_right w hw] at hlip
    have hrev : ‖γ w - w‖ ≤ ‖(w - γ w) - (Φ w - w)‖ + ‖Φ w - w‖ := by
      have heq : γ w - w = -((w - γ w) - (Φ w - w)) - (Φ w - w) := by ring
      rw [heq]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
    linarith [hΦ_wedge w hw, show R₁' < w.re from hw_mem']
  let ζ : ℂ → ℂ := fun w => zCoord (γ w)
  refine ⟨R₂, ζ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hzCoord_diff.mono fun v hv => by
      change 0 < v.re; change R₁' < v.re at hv; linarith).comp hγ_diff hγ_maps
  · intro w₁ hw₁ w₂ hw₂ heq
    have hv₁ : 0 < (γ w₁).re := by have := hγ_maps hw₁; change R₁' < (γ w₁).re at this; linarith
    have hv₂ : 0 < (γ w₂).re := by have := hγ_maps hw₂; change R₁' < (γ w₂).re at this; linarith
    dsimp [ζ] at heq
    exact hγ_inj hw₁ hw₂ (inv_injective (by rw [← hzCoord_pow hv₁, ← hzCoord_pow hv₂, heq]))
  · intro w hw
    have hγw : R₁ < (γ w).re := by have := hγ_maps hw; change R₁' < (γ w).re at this; linarith
    exact ⟨norm_pos_iff.mpr (hzCoord_ne _),
      (hz_small hγw).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  · intro w hw
    have hγw' : R₁' < (γ w).re := hγ_maps hw
    have hγw : R₁ < (γ w).re := by linarith
    have hγw1' : R₁' < (γ (w + 1)).re := hγ_maps (add_one_mem_parabolicWedge hw)
    have hGw' : R₁' < (G (γ w)).re := by linarith [hG_re_step hγw]
    have hG_eq : G (γ w) = γ (w + 1) := hΦ_inj hGw' hγw1' (by
      rw [hΦ_conj hγw, hγ_right w hw, hγ_right (w + 1) (add_one_mem_parabolicWedge hw)])
    dsimp [ζ]; rw [← (hG_conj_z hγw).2, hG_eq]
  · intro w hw
    have hnorm_tend : Tendsto (fun k : ℕ => ‖γ (w + (k : ℂ))‖) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max 0 ((4 / 3 : ℝ) * (B - R₁' / 4) - w.re)),
        fun k hk => ?_⟩
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans
        (hγ_approx (w + (k : ℂ)) (add_nat_mem_parabolicWedge hw k)))).1
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re] at h1
      have hk' : (4 / 3 : ℝ) * (B - R₁' / 4) - w.re ≤ (k : ℝ) :=
        (le_max_right _ _).trans (Nat.le_of_ceil_le hk)
      linarith [Complex.re_le_norm (γ (w + (k : ℂ)))]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop (one_div_pos.mpr hp_pos)).comp hnorm_tend).congr fun k => ?_
    have hk_pos : 0 < (γ (w + (k : ℂ))).re := by
      have := hγ_maps (add_nat_mem_parabolicWedge hw k)
      change R₁' < (γ (w + (k : ℂ))).re at this; linarith
    dsimp only [Function.comp_apply, ζ]
    rw [hzCoord_norm hk_pos, neg_div]

/-! ### Section 4: Exclusion of Multiplier-1 Periodic Points -/

/-- **Exclusion of Parabolic Multiplier-1 Cycles for Joukowski Maps**: if `A ≠ 0` and the critical
point `-1` is periodic of period `r ≥ 1` under `joukowskiMap A`, then `joukowskiMap A` has no
pole-free periodic point `u₀` of period `N ≥ 1` with multiplier `1`. -/
theorem joukowski_no_parabolic_mult_one_periodic {A : ℂ} (hA : A ≠ 0) {r N : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hm1_per : (joukowskiMap A)^[r] (-1) = -1)
    {u₀ : ℂ} (hu_ne0 : ∀ j : ℕ, (joukowskiMap A)^[j] u₀ ≠ 0)
    (hu_per : (joukowskiMap A)^[N] u₀ = u₀)
    (hu_deriv : deriv ((joukowskiMap A)^[N]) u₀ = 1) :
    False := by
  let g : ℂ → ℂ := (joukowskiMap A)^[N]
  have hg_an : AnalyticAt ℂ g u₀ := by
    have hopen_k : ∀ k : ℕ, IsOpen {u : ℂ | ∀ j < k, (joukowskiMap A)^[j] u ≠ 0} := by
      intro k
      induction k with
      | zero =>
        rw [show {u : ℂ | ∀ j < 0, (joukowskiMap A)^[j] u ≠ 0} = univ by ext; simp]
        exact isOpen_univ
      | succ k ih =>
        have heq : {u : ℂ | ∀ j < k + 1, (joukowskiMap A)^[j] u ≠ 0} =
            {u : ℂ | ∀ j < k, (joukowskiMap A)^[j] u ≠ 0} ∩ ((joukowskiMap A)^[k] ⁻¹' {0}ᶜ) := by
          ext u
          simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
          exact ⟨fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩,
            fun ⟨h1, h2⟩ j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun he => he ▸ h2)⟩
        rw [heq]
        have hcont : ContinuousOn ((joukowskiMap A)^[k])
            {u : ℂ | ∀ j < k, (joukowskiMap A)^[j] u ≠ 0} :=
          fun u hu => (differentiableAt_iterate_joukowski hu).continuousAt.continuousWithinAt
        exact hcont.isOpen_inter_preimage ih isClosed_singleton.isOpen_compl
    have hdiff : DifferentiableOn ℂ g {u : ℂ | ∀ k < N, (joukowskiMap A)^[k] u ≠ 0} :=
      fun u hu => (differentiableAt_iterate_joukowski hu).differentiableWithinAt
    exact hdiff.analyticAt ((hopen_k N).mem_nhds fun k _ => hu_ne0 k)
  obtain ⟨p, hp, α, hα_ne, r_fn, hr_an, hg_nf⟩ := exists_parabolic_normal_form hg_an hu_per hu_deriv
    (joukowskiMap_iter_not_eventuallyEq_id hA hN hu_ne0)
  have hev_nz : ∀ᶠ u in 𝓝 u₀, ∀ j < N, (joukowskiMap A)^[j] u ≠ 0 := by
    have hfin : ∀ j ∈ Finset.range N, ∀ᶠ u in 𝓝 u₀, (joukowskiMap A)^[j] u ≠ 0 := fun j _ =>
      (differentiableAt_iterate_joukowski fun k _ => hu_ne0 k).continuousAt.eventually_ne (hu_ne0 j)
    filter_upwards [(Filter.eventually_all_finset _).mpr hfin] with u hu j hj
    exact hu j (Finset.mem_range.mpr hj)
  obtain ⟨ε_nbhd, hε_nbhd_pos, hε_nbhd⟩ := Metric.eventually_nhds_iff.mp hev_nz
  let g1 : ℂ → ℂ := fun z => (g (u₀ + α * z) - u₀) / α
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  obtain ⟨R₂, ζ, hζ_diff, hζ_inj, hζ_bd, hζ_conj, hζ_tend⟩ :=
    exists_attracting_petal_coord hp hr_an hg_nf (div_pos hε_nbhd_pos hα_pos)
  -- Define the attracting basin `U` of `u₀` under `(joukowskiMap A)^[N]`.
  let U : Set ℂ := {u : ℂ | (∀ m : ℕ, (joukowskiMap A)^[m] u ≠ 0) ∧
    Tendsto (fun k : ℕ => (joukowskiMap A)^[k * N] u) atTop (𝓝 u₀)}
  have hU0 : (0 : ℂ) ∉ U := fun h => h.1 0 rfl
  have hU_ne0 : ∀ u ∈ U, ∀ m : ℕ, (joukowskiMap A)^[m] u ≠ 0 := fun _ hu => hu.1
  have hU_back : ∀ u : ℂ, (∀ j < N, (joukowskiMap A)^[j] u ≠ 0) →
      (joukowskiMap A)^[N] u ∈ U → u ∈ U := fun u hlt huN => by
    refine ⟨fun m => ?_, ?_⟩
    · by_cases hm : m < N
      · exact hlt m hm
      · rw [show m = (m - N) + N by omega, Function.iterate_add_apply]
        exact huN.1 (m - N)
    · rw [← tendsto_add_atTop_iff_nat 1]
      exact huN.2.congr fun k => by rw [show (k + 1) * N = k * N + N by ring,
        Function.iterate_add_apply]
  have h1_basin : (1 : ℂ) ∈ joukowskiBasinInfty A :=
    joukowski_one_tendsto_infty_of_neg_one_not hA
      (not_mem_joukowskiBasinInfty_of_periodic hr hm1_per)
  have hcrit1 : ∀ j : ℕ, (∀ m < j, (joukowskiMap A)^[m] 1 ≠ 0) →
      (joukowskiMap A)^[j] 1 ∉ U := fun j _ hU => by
    have hsub : Tendsto (fun k : ℕ => k * N + j) atTop atTop :=
      (tendsto_add_atTop_nat j).comp (tendsto_mul_nat_atTop hN)
    have hnorm_inf : Tendsto (fun k : ℕ => ‖(joukowskiMap A)^[k * N] ((joukowskiMap A)^[j] 1)‖)
        atTop atTop :=
      (((mem_joukowskiBasinInfty_iff A 1).mp h1_basin).2.comp hsub).congr fun k => by
        dsimp only [Function.comp_apply]; rw [Function.iterate_add_apply]
    obtain ⟨k, hk1, hk2⟩ := ((hnorm_inf.eventually_gt_atTop (‖u₀‖ + 1)).and
      (hU.2.norm.eventually (Iio_mem_nhds (by linarith : ‖u₀‖ < ‖u₀‖ + 1)))).exists
    exact lt_irrefl _ (hk1.trans hk2)
  have hcritm1 : ∀ j : ℕ, (∀ m < j, (joukowskiMap A)^[m] (-1) ≠ 0) →
      (joukowskiMap A)^[j] (-1) ∉ U := fun j _ hU => by
    have hper_seq : ∀ k : ℕ, (joukowskiMap A)^[(k * r) * N] ((joukowskiMap A)^[j] (-1)) =
        (joukowskiMap A)^[j] (-1) := fun k => by
      rw [← Function.iterate_add_apply, show (k * r) * N + j = j + (k * N) * r by ring,
        Function.iterate_add_apply]
      congr 1
      rw [show (joukowskiMap A)^[(k * N) * r] (-1) = (((joukowskiMap A)^[r])^[k * N]) (-1) by
        rw [← Function.iterate_mul, mul_comm]]
      exact Function.iterate_fixed hm1_per (k * N)
    have hu_eq : (joukowskiMap A)^[j] (-1) = u₀ :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (hper_seq k).symm)
        (hU.2.comp (tendsto_mul_nat_atTop hr))
    have hderiv_one : deriv ((joukowskiMap A)^[r * N]) u₀ = 1 := by
      rw [show (joukowskiMap A)^[r * N] = g^[r] by dsimp [g]; rw [← Function.iterate_mul, mul_comm],
        deriv_iterate_fixed hg_an.differentiableAt hu_per r, hu_deriv, one_pow]
    set m : ℕ := (r - j % r) % r
    have hm_lt : m < r := Nat.mod_lt _ (by omega)
    have hm_dvd : r ∣ m + j := Nat.dvd_of_mod_eq_zero (by
      dsimp [m]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl]
      have hlt : j % r < r := Nat.mod_lt j (by omega)
      by_cases h0 : j % r = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : r - j % r < r), show r - j % r + j % r = r by omega,
          Nat.mod_self])
    obtain ⟨q_div, hq_div⟩ := hm_dvd
    have hit_m1 : (joukowskiMap A)^[m] u₀ = -1 := by
      rw [← hu_eq, ← Function.iterate_add_apply, hq_div,
        show (joukowskiMap A)^[r * q_div] (-1) = (((joukowskiMap A)^[r])^[q_div]) (-1) by
          rw [← Function.iterate_mul]]
      exact Function.iterate_fixed hm1_per q_div
    have hm1_le : m + 1 ≤ r * N := by
      have : r ≤ r * N := Nat.le_mul_of_pos_right r (by omega); omega
    have hderiv_zero : deriv ((joukowskiMap A)^[r * N]) u₀ = 0 := by
      rw [show r * N = (r * N - (m + 1)) + (1 + m) by omega]
      have hcomp1 : (joukowskiMap A)^[(r * N - (m + 1)) + (1 + m)] =
          (joukowskiMap A)^[r * N - (m + 1)] ∘ (joukowskiMap A)^[1 + m] := by
        ext z; exact Function.iterate_add_apply (joukowskiMap A) _ _ z
      have hcomp2 : (joukowskiMap A)^[1 + m] = joukowskiMap A ∘ (joukowskiMap A)^[m] := by
        ext z; simpa [add_comm] using Function.iterate_succ_apply' (joukowskiMap A) m z
      have hd_m := differentiableAt_iterate_joukowski (A := A) (z := u₀) (m := m)
        fun k _ => hu_ne0 k
      have hd_1 : DifferentiableAt ℂ (joukowskiMap A) ((joukowskiMap A)^[m] u₀) := by
        rw [hit_m1]; exact differentiableAt_joukowskiMap A (by norm_num)
      have hd_1m : DifferentiableAt ℂ ((joukowskiMap A)^[1 + m]) u₀ := by
        rw [hcomp2]; exact hd_1.comp u₀ hd_m
      have hd_rest : DifferentiableAt ℂ ((joukowskiMap A)^[r * N - (m + 1)])
          ((joukowskiMap A)^[1 + m] u₀) :=
        differentiableAt_iterate_joukowski fun k _ => by
          rw [← Function.iterate_add_apply]; exact hu_ne0 (k + (1 + m))
      rw [hcomp1, deriv_comp u₀ hd_rest hd_1m, hcomp2, deriv_comp u₀ hd_1 hd_m, hit_m1]
      have hd_crit : deriv (joukowskiMap A) (-1) = 0 := by
        have h := (hasDerivAt_joukowskiMap A (u := -1) (by norm_num)).deriv
        norm_num at h; exact h
      rw [hd_crit, zero_mul, mul_zero]
    exact one_ne_zero (hderiv_one.symm.trans hderiv_zero)
  -- Build `β₀ w := u₀ + α * ζ w` and apply `not_exists_wedge_conj_of_disjoint_crit_orbits`.
  let β₀ : ℂ → ℂ := fun w => u₀ + α * ζ w
  have hβ₀_diff : DifferentiableOn ℂ β₀ (parabolicWedge R₂) :=
    (differentiableOn_const u₀).add ((differentiableOn_const α).mul hζ_diff)
  have hβ₀_inj : InjOn β₀ (parabolicWedge R₂) := fun _ hw₁ _ hw₂ heq =>
    hζ_inj hw₁ hw₂ (mul_left_cancel₀ hα_ne (add_left_cancel heq))
  have hβ₀_conj : ∀ w ∈ parabolicWedge R₂,
      (joukowskiMap A)^[N] (β₀ w) = β₀ (w + 1) := fun w hw => by
    have h2 : g (u₀ + α * ζ w) - u₀ = α * ζ (w + 1) := by
      have := congrArg (α * ·) (hζ_conj w hw)
      rwa [mul_div_cancel₀ _ hα_ne] at this
    dsimp [g] at h2
    dsimp [β₀]
    linear_combination h2
  have hβ₀_iter : ∀ (k : ℕ) {w : ℂ}, w ∈ parabolicWedge R₂ →
      (joukowskiMap A)^[k * N] (β₀ w) = β₀ (w + (k : ℂ)) := by
    intro k w hw
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * N = N + k * N by ring, Function.iterate_add_apply, ih,
        hβ₀_conj (w + (k : ℂ)) (add_nat_mem_parabolicWedge hw k)]
      congr 1; push_cast; ring
  have hβ₀_maps : MapsTo β₀ (parabolicWedge R₂) U := fun w hw => by
    refine ⟨fun m => ?_, ?_⟩
    · set q_nat : ℕ := m / N
      set rem : ℕ := m % N
      rw [show m = rem + q_nat * N by dsimp [rem, q_nat]; linarith [Nat.div_add_mod m N],
        Function.iterate_add_apply, hβ₀_iter q_nat hw]
      have hdist : dist (β₀ (w + (q_nat : ℂ))) u₀ < ε_nbhd := by
        rw [dist_eq_norm]; dsimp [β₀]; rw [add_sub_cancel_left, norm_mul]
        calc ‖α‖ * ‖ζ (w + (q_nat : ℂ))‖ < ‖α‖ * (ε_nbhd / ‖α‖) :=
              mul_lt_mul_of_pos_left (hζ_bd _ (add_nat_mem_parabolicWedge hw q_nat)).2 hα_pos
          _ = ε_nbhd := mul_div_cancel₀ _ hα_pos.ne'
      exact hε_nbhd hdist rem (Nat.mod_lt m (by omega))
    · have ht : Tendsto (fun k : ℕ => β₀ (w + (k : ℂ))) atTop (𝓝 u₀) := by
        simpa [β₀] using tendsto_const_nhds.add (tendsto_const_nhds.mul (hζ_tend w hw))
      exact ht.congr fun k => (hβ₀_iter k hw).symm
  exact not_exists_wedge_conj_of_disjoint_crit_orbits hU0 hU_ne0 hU_back hcrit1 hcritm1
    hβ₀_diff hβ₀_inj hβ₀_maps hβ₀_conj

end Dynamics
