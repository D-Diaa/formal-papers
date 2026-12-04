module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic

/-!
# Uniqueness of Real and Multivariate Power Series on Half-Open Intervals

Identity theorems for univariate and multivariate real power series that agree on a nondegenerate
half-open interval $[0, R)$ or hypercube $[0, R)^N$ ($R > 0$), proved under standard Lean axioms
by complexification and analytic continuation on open balls in $\mathbb{C}$.

## Main declarations

- `ProbabilityTheory.eq_of_tsum_pow_eq_on_Ico`: two real power series converging and agreeing on
  `Set.Ico 0 R` (`0 < R`) have identical coefficients.
- `ProbabilityTheory.eq_of_tsum_prod_pow_eq_on_pi`: two multivariate real power series indexed by
  `Fin N → ℕ` converging and agreeing on `[0, R)^N` (`0 < R`) have identical coefficients.
- `ProbabilityTheory.eq_of_tsum_prod_pow_eq_on_fintype`: universe-polymorphic finite-index
  corollary for multivariate real power series indexed by `ι → ℕ` with `[Fintype ι]`.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma le_radius_ofScalars_of_summable {f : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Summable fun k ↦ f k * r ^ k) :
    ENNReal.ofReal r ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (f k : ℂ))).radius := by
  obtain ⟨C, hC⟩ := hf.tendsto_atTop_zero.abs.bddAbove_range
  refine FormalMultilinearSeries.le_radius_of_bound (r := r.toNNReal) _ C fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
    Real.coe_toNNReal r hr.le]
  have hnonneg : 0 ≤ r ^ k := pow_nonneg hr.le k
  calc
    |f k| * r ^ k = |f k * r ^ k| := by rw [abs_mul, abs_of_nonneg hnonneg]
    _ ≤ C := hC ⟨k, rfl⟩

private lemma hasFPowerSeriesOnBall_ofScalars_of_summable {f : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Summable fun k ↦ f k * r ^ k) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' k, (f k : ℂ) * z ^ k)
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (f k : ℂ))) 0 (ENNReal.ofReal r) := by
  have hrad : ENNReal.ofReal r ≤
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (f k : ℂ))).radius :=
    le_radius_ofScalars_of_summable hr hf
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (f k : ℂ))).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) hrad
  have hball := (FormalMultilinearSeries.hasFPowerSeriesOnBall
    (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (f k : ℂ))) hpos).mono
    (ENNReal.ofReal_pos.mpr hr) hrad
  refine hball.congr (fun z _ ↦ ?_)
  simp [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars]

private lemma tsum_ofScalars_ofReal {f : ℕ → ℝ} {t : ℝ} :
    (∑' k, (f k : ℂ) * (t : ℂ) ^ k) = ((∑' k, f k * t ^ k : ℝ) : ℂ) := by
  have hterm : (fun k ↦ (f k : ℂ) * (t : ℂ) ^ k) = fun k ↦ ((f k * t ^ k : ℝ) : ℂ) := by
    ext k
    push_cast
    rfl
  rw [hterm, Complex.ofReal_tsum]

/-- Two real power series on `[0, R)` (`R > 0`) with equal sums have identical coefficients. -/
theorem eq_of_tsum_pow_eq_on_Ico {f g : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Set.Ico (0 : ℝ) R, Summable fun k ↦ f k * x ^ k)
    (hg : ∀ x ∈ Set.Ico (0 : ℝ) R, Summable fun k ↦ g k * x ^ k)
    (heq : ∀ x ∈ Set.Ico (0 : ℝ) R, ∑' k, f k * x ^ k = ∑' k, g k * x ^ k) :
    f = g := by
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hr_mem : r ∈ Set.Ico (0 : ℝ) R := ⟨hr.le, hrR⟩
  set pf := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (f k : ℂ))
  set pg := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (g k : ℂ))
  set F : ℂ → ℂ := fun z ↦ ∑' k, (f k : ℂ) * z ^ k
  set G : ℂ → ℂ := fun z ↦ ∑' k, (g k : ℂ) * z ^ k
  have hpf : HasFPowerSeriesOnBall F pf 0 (ENNReal.ofReal r) :=
    hasFPowerSeriesOnBall_ofScalars_of_summable hr (hf r hr_mem)
  have hpg : HasFPowerSeriesOnBall G pg 0 (ENNReal.ofReal r) :=
    hasFPowerSeriesOnBall_ofScalars_of_summable hr (hg r hr_mem)
  have hFG_real : ∀ t ∈ Set.Ioo (0 : ℝ) r, F (t : ℂ) = G (t : ℂ) := by
    intro t ht
    have ht_mem : t ∈ Set.Ico (0 : ℝ) R := ⟨ht.1.le, ht.2.trans hrR⟩
    change (∑' k, (f k : ℂ) * (t : ℂ) ^ k) = ∑' k, (g k : ℂ) * (t : ℂ) ^ k
    rw [tsum_ofScalars_ofReal, tsum_ofScalars_ofReal, heq t ht_mem]
  set z₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (half_pos hr).le, ENNReal.ofReal_lt_ofReal_iff hr]
    exact half_lt_self hr
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, F z = G z := by
    let u : ℕ → ℂ := fun n ↦ ((r / 2 + (r / 4) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu_tendsto : Tendsto u atTop (nhdsWithin z₀ {z₀}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_ ?_
      · have hlim : Tendsto (fun n : ℕ ↦ r / 2 + (r / 4) / ((n : ℝ) + 1)) atTop (𝓝 (r / 2)) := by
          have hdiv : Tendsto (fun n : ℕ ↦ (r / 4) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add hdiv
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        simp only [mem_compl_iff, mem_singleton_iff, u, z₀]
        intro h
        have h' := Complex.ofReal_injective h
        have hpos : 0 < (r / 4) / ((n : ℝ) + 1) := div_pos (by positivity) (by positivity)
        linarith
    have hev : ∀ᶠ n in atTop, F (u n) = G (u n) := by
      refine Filter.Eventually.of_forall fun n ↦ hFG_real _ ⟨?_, ?_⟩
      · have hpos : 0 < (r / 4) / ((n : ℝ) + 1) := div_pos (by positivity) (by positivity)
        linarith
      · have hle : (r / 4) / ((n : ℝ) + 1) ≤ r / 4 :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    exact hu_tendsto.frequently hev.frequently
  have hEqOn : Set.EqOn F G (Metric.eball (0 : ℂ) (ENNReal.ofReal r)) :=
    hpf.analyticOnNhd.eqOn_of_preconnected_of_frequently_eq hpg.analyticOnNhd
      (convex_eball (0 : ℂ) (ENNReal.ofReal r)).isPreconnected hz₀_mem hfreq
  have hpf' : HasFPowerSeriesOnBall G pf 0 (ENNReal.ofReal r) := hpf.congr hEqOn
  have hp_eq : pf = pg := hpf'.hasFPowerSeriesAt.eq_formalMultilinearSeries hpg.hasFPowerSeriesAt
  ext k
  have hk := congr_arg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p k (fun _ ↦ (1 : ℂ))) hp_eq
  simp only [pf, pg, FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const_one,
    smul_eq_mul, mul_one] at hk
  exact Complex.ofReal_injective hk

/-- Two multivariate real power series on `[0, R)^N` (`R > 0`) with equal sums have identical
coefficients. -/
theorem eq_of_tsum_prod_pow_eq_on_pi {N : ℕ} {f g : (Fin N → ℕ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ico (0 : ℝ) R),
      Summable fun k ↦ f k * ∏ i, x i ^ k i)
    (hg : ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ico (0 : ℝ) R),
      Summable fun k ↦ g k * ∏ i, x i ^ k i)
    (heq : ∀ x ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ico (0 : ℝ) R),
      ∑' k, f k * ∏ i, x i ^ k i = ∑' k, g k * ∏ i, x i ^ k i) :
    f = g := by
  induction N with
  | zero =>
    let x₀ : Fin 0 → ℝ := Fin.elim0
    have hx₀ : x₀ ∈ Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ico (0 : ℝ) R) := by
      intro i _
      exact Fin.elim0 i
    have h0 := heq x₀ hx₀
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    rw [tsum_fintype, tsum_fintype,
      Finset.sum_eq_single Fin.elim0
        (fun b _ hb ↦ absurd (Subsingleton.elim b Fin.elim0) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single Fin.elim0
        (fun b _ hb ↦ absurd (Subsingleton.elim b Fin.elim0) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h0
    ext k
    rw [Subsingleton.elim k Fin.elim0]
    exact h0
  | succ N ih =>
    let e : (ℕ × (Fin N → ℕ)) ≃ (Fin (N + 1) → ℕ) :=
      (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ℕ))
    have he_apply : ∀ (k₀ : ℕ) (k' : Fin N → ℕ), e (k₀, k') = Fin.cons k₀ k' :=
      fun _ _ ↦ rfl
    have hterm_eq : ∀ (h : (Fin (N + 1) → ℕ) → ℝ) (t : ℝ) (x' : Fin N → ℝ) (k₀ : ℕ)
        (k' : Fin N → ℕ),
        h (e (k₀, k')) * ∏ i, (Fin.cons t x' : Fin (N + 1) → ℝ) i ^ (e (k₀, k') i) =
          (h (Fin.cons k₀ k') * ∏ i, x' i ^ k' i) * t ^ k₀ := by
      intro h t x' k₀ k'
      rw [he_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring
    have hcons_mem : ∀ {t : ℝ} {x' : Fin N → ℝ}, t ∈ Set.Ico (0 : ℝ) R →
        x' ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ico (0 : ℝ) R) →
        (Fin.cons t x' : Fin (N + 1) → ℝ) ∈
          Set.pi Set.univ (fun _ : Fin (N + 1) ↦ Set.Ico (0 : ℝ) R) := by
      intro t x' ht hx' i _
      refine Fin.cases ?_ ?_ i
      · simpa using ht
      · intro j
        simpa using hx' j (mem_univ j)
    have hprod_sum : ∀ {h : (Fin (N + 1) → ℕ) → ℝ},
        (∀ x ∈ Set.pi Set.univ (fun _ : Fin (N + 1) ↦ Set.Ico (0 : ℝ) R),
          Summable fun k ↦ h k * ∏ i, x i ^ k i) →
        ∀ x' ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ico (0 : ℝ) R),
          (∀ k₀ : ℕ, Summable fun k' ↦ h (Fin.cons k₀ k') * ∏ i, x' i ^ k' i) ∧
          (∀ t ∈ Set.Ico (0 : ℝ) R,
            Summable (fun k₀ ↦ (∑' k', h (Fin.cons k₀ k') * ∏ i, x' i ^ k' i) * t ^ k₀) ∧
            ∑' k, h k * ∏ i, (Fin.cons t x' : Fin (N + 1) → ℝ) i ^ k i =
              ∑' k₀, (∑' k', h (Fin.cons k₀ k') * ∏ i, x' i ^ k' i) * t ^ k₀) := by
      intro h hh x' hx'
      have hpair : ∀ t ∈ Set.Ico (0 : ℝ) R,
          Summable fun p : ℕ × (Fin N → ℕ) ↦
            (h (Fin.cons p.1 p.2) * ∏ i, x' i ^ p.2 i) * t ^ p.1 := by
        intro t ht
        have hs := (e.summable_iff).mpr (hh (Fin.cons t x') (hcons_mem ht hx'))
        refine hs.congr fun ⟨k₀, k'⟩ ↦ ?_
        exact hterm_eq h t x' k₀ k'
      refine ⟨?_, ?_⟩
      · intro k₀
        have hr_mem : R / 2 ∈ Set.Ico (0 : ℝ) R := ⟨(half_pos hR).le, half_lt_self hR⟩
        have hs_k₀ := (hpair (R / 2) hr_mem).prod_factor k₀
        have hne : (R / 2) ^ k₀ ≠ 0 := pow_ne_zero k₀ (half_pos hR).ne'
        simpa [hne] using hs_k₀.mul_right ((R / 2) ^ k₀)⁻¹
      · intro t ht
        have hst := hpair t ht
        refine ⟨?_, ?_⟩
        · have hsig : Summable fun k₀ : ℕ ↦ ∑' k' : Fin N → ℕ,
              (h (Fin.cons k₀ k') * ∏ i, x' i ^ k' i) * t ^ k₀ :=
            ((Equiv.sigmaEquivProd ℕ (Fin N → ℕ)).summable_iff.mpr hst).sigma
          simpa only [tsum_mul_right] using hsig
        · rw [← e.tsum_eq]
          have hcongr : (∑' p : ℕ × (Fin N → ℕ),
              h (e p) * ∏ i, (Fin.cons t x' : Fin (N + 1) → ℝ) i ^ (e p i)) =
              ∑' p : ℕ × (Fin N → ℕ), (h (Fin.cons p.1 p.2) * ∏ i, x' i ^ p.2 i) * t ^ p.1 := by
            refine tsum_congr fun ⟨k₀, k'⟩ ↦ hterm_eq h t x' k₀ k'
          rw [hcongr, hst.tsum_prod' (fun k₀ ↦ hst.prod_factor k₀)]
          simp only [tsum_mul_right]
    have hcoeff_slice : ∀ (k₀ : ℕ) (x' : Fin N → ℝ),
        x' ∈ Set.pi Set.univ (fun _ : Fin N ↦ Set.Ico (0 : ℝ) R) →
        ∑' k', f (Fin.cons k₀ k') * ∏ i, x' i ^ k' i =
          ∑' k', g (Fin.cons k₀ k') * ∏ i, x' i ^ k' i := by
      intro k₀ x' hx'
      have h1d := eq_of_tsum_pow_eq_on_Ico hR
        (fun t ht ↦ ((hprod_sum hf x' hx').2 t ht).1)
        (fun t ht ↦ ((hprod_sum hg x' hx').2 t ht).1)
        (fun t ht ↦ by
          rw [← ((hprod_sum hf x' hx').2 t ht).2, ← ((hprod_sum hg x' hx').2 t ht).2]
          exact heq (Fin.cons t x') (hcons_mem ht hx'))
      exact congr_fun h1d k₀
    have hslice_eq : ∀ k₀ : ℕ,
        (fun k' : Fin N → ℕ ↦ f (Fin.cons k₀ k')) = fun k' ↦ g (Fin.cons k₀ k') := by
      intro k₀
      exact ih
        (fun x' hx' ↦ (hprod_sum hf x' hx').1 k₀)
        (fun x' hx' ↦ (hprod_sum hg x' hx').1 k₀)
        (fun x' hx' ↦ hcoeff_slice k₀ x' hx')
    ext k
    rw [← Fin.cons_self_tail k]
    exact congr_fun (hslice_eq (k 0)) (Fin.tail k)

/-- Two multivariate real power series indexed by a finite type `ι` on `[0, R)^ι` (`R > 0`) with
equal sums have identical coefficients. -/
theorem eq_of_tsum_prod_pow_eq_on_fintype {ι : Type*} [Fintype ι] {f g : (ι → ℕ) → ℝ}
    {R : ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) R),
      Summable fun k ↦ f k * ∏ i, x i ^ k i)
    (hg : ∀ x ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) R),
      Summable fun k ↦ g k * ∏ i, x i ^ k i)
    (heq : ∀ x ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) R),
      ∑' k, f k * ∏ i, x i ^ k i = ∑' k, g k * ∏ i, x i ^ k i) :
    f = g := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ek : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  have hprod_equiv : ∀ (y : Fin (Fintype.card ι) → ℝ) (m : Fin (Fintype.card ι) → ℕ),
      ∏ i : ι, (y (e i)) ^ (ek m i) = ∏ j : Fin (Fintype.card ι), y j ^ m j := by
    intro y m
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    simp [ek]
  have hy_mem : ∀ {y : Fin (Fintype.card ι) → ℝ},
      y ∈ Set.pi Set.univ (fun _ : Fin (Fintype.card ι) ↦ Set.Ico (0 : ℝ) R) →
      (fun i : ι ↦ y (e i)) ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) R) := by
    intro y hy i _
    exact hy (e i) (mem_univ _)
  have hpi := eq_of_tsum_prod_pow_eq_on_pi (N := Fintype.card ι)
    (f := fun m ↦ f (ek m)) (g := fun m ↦ g (ek m)) hR
    (fun y hy ↦ by
      have hs := (ek.summable_iff).mpr (hf (fun i ↦ y (e i)) (hy_mem hy))
      refine hs.congr fun m ↦ ?_
      change f (ek m) * ∏ i, y (e i) ^ ek m i = f (ek m) * ∏ j, y j ^ m j
      rw [hprod_equiv])
    (fun y hy ↦ by
      have hs := (ek.summable_iff).mpr (hg (fun i ↦ y (e i)) (hy_mem hy))
      refine hs.congr fun m ↦ ?_
      change g (ek m) * ∏ i, y (e i) ^ ek m i = g (ek m) * ∏ j, y j ^ m j
      rw [hprod_equiv])
    (fun y hy ↦ by
      have h1 : ∑' m, f (ek m) * ∏ j, y j ^ m j =
          ∑' m, f (ek m) * ∏ i, (y (e i)) ^ (ek m i) :=
        tsum_congr fun m ↦ by rw [hprod_equiv]
      have h2 : ∑' m, g (ek m) * ∏ j, y j ^ m j =
          ∑' m, g (ek m) * ∏ i, (y (e i)) ^ (ek m i) :=
        tsum_congr fun m ↦ by rw [hprod_equiv]
      have h3 : (∑' m, f (ek m) * ∏ i, (y (e i)) ^ (ek m i)) =
          ∑' k, f k * ∏ i, (y (e i)) ^ k i :=
        ek.tsum_eq (fun k ↦ f k * ∏ i, (y (e i)) ^ k i)
      have h4 : (∑' m, g (ek m) * ∏ i, (y (e i)) ^ (ek m i)) =
          ∑' k, g k * ∏ i, (y (e i)) ^ k i :=
        ek.tsum_eq (fun k ↦ g k * ∏ i, (y (e i)) ^ k i)
      rw [h1, h2, h3, h4]
      exact heq (fun i ↦ y (e i)) (hy_mem hy))
  ext k
  have hk := congr_fun hpi (ek.symm k)
  simpa using hk

end ProbabilityTheory
