module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Kronecker Density and Positive-Density Visits for Prime-Power Euler Products

This module establishes the linear independence over `ℤ` of logarithms of distinct primes, deduces
positive lower-density continuous bump approximations for visits of nonresonant linear flows on
`UnitAddTorus d` to arbitrary nonempty open sets via Weyl's equidistribution theorem
(`TauCeti.UnitAddTorus.tendsto_inv_smul_intervalIntegral`), and applies this torus factorization
to finite prime-power partial Euler products `primePowerEulerProd`.

## Main declarations

* `TauCeti.LFunctions.linearIndependent_log_primes`: logarithms of distinct prime numbers are
  linearly independent over `ℤ`.
* `TauCeti.LFunctions.nonresonant_neg_log_div_two_pi`,
  `TauCeti.LFunctions.nonresonant_pos_log_div_two_pi`: the frequency vectors
  `p ↦ ±Real.log p / (2 * Real.pi)` indexed by a finite set of primes are nonresonant.
* `TauCeti.LFunctions.exists_bump_tendsto_intervalIntegral_pos`: for any nonresonant linear flow
  on `UnitAddTorus d` and any nonempty open set `U`, there exists a continuous nonnegative bump
  function `b` bounded above by `U.indicator 1` whose Cesàro time average along the flow converges
  to a strictly positive constant.
* `TauCeti.LFunctions.primePowerEulerProd`, `TauCeti.LFunctions.primePowerEulerProd_def`,
  `TauCeti.LFunctions.primePowerEulerProd_empty`,
  `TauCeti.LFunctions.primePowerEulerProd_singleton`,
  `TauCeti.LFunctions.primePowerEulerProd_insert`,
  `TauCeti.LFunctions.primePowerEulerProd_union`,
  `TauCeti.LFunctions.primePowerEulerProd_zero`,
  `TauCeti.LFunctions.primePowerEulerProd_congr`: finite prime-power partial Euler products and
  their algebraic API.
* `TauCeti.LFunctions.differentiable_primePowerEulerProd`,
  `TauCeti.LFunctions.continuous_primePowerEulerProd`: holomorphy and continuity of finite
  Euler products with positive bases.
* `TauCeti.LFunctions.exists_pos_bump_primePowerEulerProd`,
  `TauCeti.LFunctions.exists_neg_bump_primePowerEulerProd`: existence of continuous nonnegative
  bump functions with strictly positive Cesàro mean supported inside the set of vertical shifts
  `t` (respectively `-t`) where a finite prime-power Euler product stays uniformly within `ε` of
  its unshifted values on a compact set `K ⊆ ℂ`.
-/

public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped Real

namespace TauCeti.LFunctions

section PrimeLogIndependence

/-- Logarithms of distinct prime numbers are linearly independent over `ℤ`. -/
theorem linearIndependent_log_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ k : P → ℤ, ∑ p : P, (k p : ℝ) * Real.log (p : ℝ) = 0 → k = 0 := by
  intro k hk
  classical
  let kpos : P → ℕ := fun p ↦ (k p).toNat
  let kneg : P → ℕ := fun p ↦ (-k p).toNat
  have hsplit (p : P) : (k p : ℤ) = (kpos p : ℤ) - (kneg p : ℤ) := by
    dsimp [kpos, kneg]
    omega
  have hp_pos (p : P) : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p.1 p.2).pos
  have hlog_prod (e : P → ℕ) :
      Real.log ((∏ p : P, (p : ℕ) ^ e p : ℕ) : ℝ) =
        ∑ p : P, (e p : ℝ) * Real.log (p : ℝ) := by
    push_cast
    rw [Real.log_prod fun p _ ↦ pow_ne_zero (e p) (hp_pos p).ne']
    exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (e p)
  set N₁ : ℕ := ∏ p : P, (p : ℕ) ^ kpos p
  set N₂ : ℕ := ∏ p : P, (p : ℕ) ^ kneg p
  have hN₁_pos : 0 < N₁ := Finset.prod_pos fun p _ ↦ pow_pos (hP p.1 p.2).pos _
  have hN₂_pos : 0 < N₂ := Finset.prod_pos fun p _ ↦ pow_pos (hP p.1 p.2).pos _
  have hlog_eq : Real.log (N₁ : ℝ) = Real.log (N₂ : ℝ) := by
    rw [← sub_eq_zero, hlog_prod kpos, hlog_prod kneg, ← Finset.sum_sub_distrib]
    have hterm (p : P) :
        (kpos p : ℝ) * Real.log (p : ℝ) - (kneg p : ℝ) * Real.log (p : ℝ) =
          (k p : ℝ) * Real.log (p : ℝ) := by
      have hcast : (k p : ℝ) = (kpos p : ℝ) - (kneg p : ℝ) := by exact_mod_cast hsplit p
      rw [hcast, sub_mul]
    simp_rw [hterm]
    exact hk
  have hN_eq : N₁ = N₂ := by
    have hR : (N₁ : ℝ) = (N₂ : ℝ) :=
      Real.log_injOn_pos (Nat.cast_pos.mpr hN₁_pos) (Nat.cast_pos.mpr hN₂_pos) hlog_eq
    exact Nat.cast_injective hR
  have hfact (e : P → ℕ) (q : P) :
      (∏ p : P, (p : ℕ) ^ e p).factorization q.1 = e q := by
    rw [Nat.factorization_prod_apply fun p _ ↦ (pow_pos (hP p.1 p.2).pos _).ne']
    simp_rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hsingle (p : P) :
        e p * (p : ℕ).factorization q.1 = if p = q then e p else 0 := by
      rw [(hP p.1 p.2).factorization, Finsupp.single_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
        simp [hpq, hne]
    simp_rw [hsingle]
    simp
  funext q
  have hkq : kpos q = kneg q := by
    have hq := congrArg (fun n : ℕ ↦ n.factorization q.1) hN_eq
    rwa [hfact kpos q, hfact kneg q] at hq
  rw [Pi.zero_apply, hsplit q, hkq, sub_self]

/-- Scaling the prime-logarithm vector by any nonzero real factor preserves nonresonance. -/
private theorem nonresonant_mul_log_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {c : ℝ} (hc : c ≠ 0) :
    ∀ k : P → ℤ, ∑ p : P, (k p : ℝ) * (c * Real.log (p : ℝ)) = 0 → k = 0 := by
  intro k hk
  refine linearIndependent_log_primes hP k ?_
  have hfactor : ∑ p : P, (k p : ℝ) * (c * Real.log (p : ℝ)) =
      c * ∑ p : P, (k p : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hfactor, mul_eq_zero] at hk
  exact hk.resolve_left hc

/-- The frequency vector `p ↦ -Real.log p / (2 * Real.pi)` on a finite set of primes is
nonresonant over `ℤ`. -/
theorem nonresonant_neg_log_div_two_pi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ k : P → ℤ, ∑ p : P, (k p : ℝ) * (-Real.log (p : ℝ) / (2 * Real.pi)) = 0 → k = 0 := by
  intro k hk
  refine nonresonant_mul_log_primes hP (c := -(2 * Real.pi)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))) k ?_
  convert hk using 2 with p
  ring

/-- The frequency vector `p ↦ Real.log p / (2 * Real.pi)` on a finite set of primes is
nonresonant over `ℤ`. -/
theorem nonresonant_pos_log_div_two_pi {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ k : P → ℤ, ∑ p : P, (k p : ℝ) * (Real.log (p : ℝ) / (2 * Real.pi)) = 0 → k = 0 := by
  intro k hk
  refine nonresonant_mul_log_primes hP (c := (2 * Real.pi)⁻¹)
    (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) k ?_
  convert hk using 2 with p
  ring

end PrimeLogIndependence

section WeylBump

/-- For a nonresonant linear flow `t ↦ θ + t • ν` on `UnitAddTorus d` and any nonempty open set
`U`, there exists a continuous nonnegative bump function `b` bounded above by `U.indicator 1`
whose Cesàro time averages along the flow converge to a strictly positive limit. -/
theorem exists_bump_tendsto_intervalIntegral_pos {d : Type*} [Fintype d] {ν : d → ℝ}
    (hν : ∀ k : d → ℤ, ∑ i, (k i : ℝ) * ν i = 0 → k = 0) (θ : d → ℝ)
    {U : Set (UnitAddTorus d)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ (b : C(UnitAddTorus d, ℝ)) (c : ℝ), 0 < c ∧ (∀ x, 0 ≤ b x) ∧
      (∀ x, b x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      Filter.Tendsto
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, b (fun i ↦ ((θ i + ν i * t : ℝ) : UnitAddCircle)))
        Filter.atTop (nhds c) := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen x₀ hx₀
  let b : C(UnitAddTorus d, ℝ) := ⟨fun x ↦ max 0 (1 - dist x x₀ / r), by fun_prop⟩
  have hb_nonneg (x : UnitAddTorus d) : 0 ≤ b x := le_max_left _ _
  have hb_le (x : UnitAddTorus d) : b x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have hdiv : 0 ≤ dist x x₀ / r := div_nonneg dist_nonneg hr.le
      exact max_le zero_le_one (by linarith)
    · rw [Set.indicator_of_notMem hx]
      have hdist : r ≤ dist x x₀ := by
        have hnot : x ∉ Metric.ball x₀ r := fun h ↦ hx (hball h)
        rwa [Metric.mem_ball, not_lt] at hnot
      have hdiv : 1 ≤ dist x x₀ / r := (one_le_div hr).mpr hdist
      exact max_le le_rfl (by linarith)
  have hc_pos : 0 < ∫ x, b x :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) hb_nonneg (x := x₀) (by simp [b])
  let f : C(UnitAddTorus d, ℂ) := ⟨fun x ↦ (b x : ℂ), by fun_prop⟩
  have hlimC := TauCeti.UnitAddTorus.tendsto_inv_smul_intervalIntegral hν θ f
  have hlimR : Filter.Tendsto
      (fun T : ℝ ↦ (T⁻¹ • ∫ t in (0 : ℝ)..T,
        f (fun i ↦ ((θ i + ν i * t : ℝ) : UnitAddCircle))).re)
      Filter.atTop (nhds (∫ x, f x).re) :=
    (Complex.continuous_re.tendsto _).comp hlimC
  have hmean : (∫ x, f x).re = ∫ x, b x := by
    have hofReal : ∫ x, f x = ((∫ x, b x : ℝ) : ℂ) := integral_ofReal
    rw [hofReal, Complex.ofReal_re]
  have hfun (T : ℝ) :
      (T⁻¹ • ∫ t in (0 : ℝ)..T, f (fun i ↦ ((θ i + ν i * t : ℝ) : UnitAddCircle))).re =
        T⁻¹ * ∫ t in (0 : ℝ)..T, b (fun i ↦ ((θ i + ν i * t : ℝ) : UnitAddCircle)) := by
    have hofReal :
        ∫ t in (0 : ℝ)..T, f (fun i ↦ ((θ i + ν i * t : ℝ) : UnitAddCircle)) =
          ((∫ t in (0 : ℝ)..T, b (fun i ↦ ((θ i + ν i * t : ℝ) : UnitAddCircle)) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hmean] at hlimR
  exact ⟨b, ∫ x, b x, hc_pos, hb_nonneg, hb_le, hlimR.congr hfun⟩

end WeylBump

section PrimePowerEulerProd

/-- A finite partial Euler product `∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-s))` indexed by `S` with
coefficients `a` and natural-number bases `q`. -/
noncomputable def primePowerEulerProd {ι : Type*} (S : Finset ι) (a : ι → ℂ) (q : ι → ℕ)
    (s : ℂ) : ℂ :=
  ∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-s))

/-- Defining formula for `primePowerEulerProd`. -/
theorem primePowerEulerProd_def {ι : Type*} (S : Finset ι) (a : ι → ℂ) (q : ι → ℕ) (s : ℂ) :
    primePowerEulerProd S a q s = ∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-s)) :=
  (rfl)

/-- The empty partial Euler product equals `1`. -/
@[simp]
theorem primePowerEulerProd_empty {ι : Type*} (a : ι → ℂ) (q : ι → ℕ) (s : ℂ) :
    primePowerEulerProd (∅ : Finset ι) a q s = 1 := by
  simp [primePowerEulerProd_def]

/-- A singleton partial Euler product equals its single local factor. -/
@[simp]
theorem primePowerEulerProd_singleton {ι : Type*} (i : ι) (a : ι → ℂ) (q : ι → ℕ) (s : ℂ) :
    primePowerEulerProd {i} a q s = 1 - a i * (q i : ℂ) ^ (-s) := by
  simp [primePowerEulerProd_def]

/-- Inserting a fresh index multiplies `primePowerEulerProd` by the corresponding local factor. -/
@[simp]
theorem primePowerEulerProd_insert {ι : Type*} [DecidableEq ι] {i : ι} {S : Finset ι}
    (hi : i ∉ S) (a : ι → ℂ) (q : ι → ℕ) (s : ℂ) :
    primePowerEulerProd (insert i S) a q s =
      (1 - a i * (q i : ℂ) ^ (-s)) * primePowerEulerProd S a q s := by
  simp [primePowerEulerProd_def, Finset.prod_insert hi]

/-- A disjoint union of index sets splits `primePowerEulerProd` into a product. -/
@[simp]
theorem primePowerEulerProd_union {ι : Type*} [DecidableEq ι] {S T : Finset ι}
    (h : Disjoint S T) (a : ι → ℂ) (q : ι → ℕ) (s : ℂ) :
    primePowerEulerProd (S ∪ T) a q s =
      primePowerEulerProd S a q s * primePowerEulerProd T a q s := by
  simp [primePowerEulerProd_def, Finset.prod_union h]

/-- A partial Euler product with identically zero coefficients equals `1`. -/
@[simp]
theorem primePowerEulerProd_zero {ι : Type*} (S : Finset ι) (q : ι → ℕ) (s : ℂ) :
    primePowerEulerProd S 0 q s = 1 := by
  simp [primePowerEulerProd_def]

/-- `primePowerEulerProd` depends only on the values of `a` and `q` on `S`. -/
theorem primePowerEulerProd_congr {ι : Type*} {S : Finset ι} {a₁ a₂ : ι → ℂ} {q₁ q₂ : ι → ℕ}
    (ha : ∀ i ∈ S, a₁ i = a₂ i) (hq : ∀ i ∈ S, q₁ i = q₂ i) (s : ℂ) :
    primePowerEulerProd S a₁ q₁ s = primePowerEulerProd S a₂ q₂ s := by
  simp only [primePowerEulerProd_def]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [ha i hi, hq i hi]

/-- A finite partial Euler product with strictly positive bases is entire. -/
theorem differentiable_primePowerEulerProd {ι : Type*} (S : Finset ι) (a : ι → ℂ) (q : ι → ℕ)
    (hq : ∀ i ∈ S, 0 < q i) : Differentiable ℂ (primePowerEulerProd S a q) := by
  have heq : primePowerEulerProd S a q =
      fun s ↦ ∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-s)) := funext (primePowerEulerProd_def S a q)
  rw [heq]
  refine Differentiable.fun_finsetProd fun i hi ↦ ?_
  have hne : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i hi).ne'
  exact (differentiable_const 1).sub
    ((differentiable_const (a i)).mul (differentiable_id.neg.const_cpow (Or.inl hne)))

/-- A finite partial Euler product with strictly positive bases is continuous on `ℂ`. -/
theorem continuous_primePowerEulerProd {ι : Type*} (S : Finset ι) (a : ι → ℂ) (q : ι → ℕ)
    (hq : ∀ i ∈ S, 0 < q i) : Continuous (primePowerEulerProd S a q) :=
  (differentiable_primePowerEulerProd S a q hq).continuous

/-- Compactness tube lemma for uniform closeness of a jointly continuous function `F : X × Y → ℂ`
to its slice `F · y₀` along a compact set `K ⊆ X`. -/
private lemma isOpen_uniform_sub_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Y → ℂ} (hF : Continuous fun z : X × Y ↦ F z.1 z.2) (y₀ : Y)
    {K : Set X} (hK : IsCompact K) (ε : ℝ) :
    IsOpen {y : Y | ∀ x ∈ K, ‖F x y - F x y₀‖ < ε} := by
  have hW_open : IsOpen {z : X × Y | ‖F z.1 z.2 - F z.1 y₀‖ < ε} :=
    isOpen_lt (hF.sub (hF.comp (continuous_fst.prodMk continuous_const))).norm continuous_const
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hsub : K ×ˢ ({y} : Set Y) ⊆ {z : X × Y | ‖F z.1 z.2 - F z.1 y₀‖ < ε} := by
    rintro ⟨x, y'⟩ ⟨hx, hy'⟩
    rw [Set.mem_singleton_iff] at hy'
    subst hy'
    exact hy x hx
  obtain ⟨U₁, U₂, _, hU₂open, hKU₁, hyU₂, hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW_open hsub
  refine Filter.mem_of_superset (hU₂open.mem_nhds (hyU₂ rfl)) fun y' hy' x hx ↦ ?_
  exact hprod (show (x, y') ∈ U₁ ×ˢ U₂ from ⟨hKU₁ hx, hy'⟩)

/-- Torus-factorization helper establishing a positive-density continuous bump function for
vertical shifts `t ↦ σ * t` with any nonzero real scale `σ`. -/
private theorem exists_bump_primePowerEulerProd_scale {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (q : ι → ℕ) (hq : ∀ i ∈ S, IsPrimePow (q i)) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ (g : ℝ → ℝ) (c : ℝ), Continuous g ∧ 0 < c ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, g t ≤ {t : ℝ | ∀ s ∈ K,
        ‖primePowerEulerProd S a q (s + Complex.I * ((σ * t : ℝ) : ℂ)) -
          primePowerEulerProd S a q s‖ < ε}.indicator (fun _ ↦ (1 : ℝ)) t) ∧
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c) := by
  classical
  have hdecomp (i : ι) (hi : i ∈ S) : ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ p ^ m = q i :=
    (isPrimePow_nat_iff (q i)).mp (hq i hi)
  let p : ι → ℕ := fun i ↦ if hi : i ∈ S then (hdecomp i hi).choose else 2
  let m : ι → ℕ := fun i ↦ if hi : i ∈ S then (hdecomp i hi).choose_spec.choose else 1
  have hp_prime (i : ι) (hi : i ∈ S) : (p i).Prime := by
    simpa [p, hi] using (hdecomp i hi).choose_spec.choose_spec.1
  have hp_pow (i : ι) (hi : i ∈ S) : p i ^ m i = q i := by
    simpa [p, m, hi] using (hdecomp i hi).choose_spec.choose_spec.2.2
  have hq_pos (i : ι) (hi : i ∈ S) : 0 < q i := by
    rw [← hp_pow i hi]
    exact pow_pos (hp_prime i hi).pos _
  let P : Finset ℕ := S.image p
  have hP : ∀ r ∈ P, r.Prime := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact hp_prime i hi
  let F : ℂ → UnitAddTorus P → ℂ := fun s θ ↦
    ∏ i ∈ S.attach,
      (1 - a i.1 * (q i.1 : ℂ) ^ (-s) *
        fourier (m i.1 : ℤ) (θ ⟨p i.1, Finset.mem_image_of_mem p i.2⟩))
  have hF_cont : Continuous (fun z : ℂ × UnitAddTorus P ↦ F z.1 z.2) := by
    refine continuous_finsetProd _ fun i _ ↦ ?_
    have hre : 0 < ((q i.1 : ℂ)).re := by
      simpa using Nat.cast_pos (α := ℝ).mpr (hq_pos i.1 i.2)
    have hpow : Continuous (fun z : ℂ × UnitAddTorus P ↦ (q i.1 : ℂ) ^ (-z.1)) :=
      continuous_const.cpow continuous_fst.neg fun _ ↦ Or.inl hre
    have hchar : Continuous (fun z : ℂ × UnitAddTorus P ↦
        fourier (m i.1 : ℤ) (z.2 ⟨p i.1, Finset.mem_image_of_mem p i.2⟩)) :=
      (fourier (m i.1 : ℤ)).continuous.comp ((continuous_apply _).comp continuous_snd)
    exact continuous_const.sub ((continuous_const.mul hpow).mul hchar)
  have hF_zero (s : ℂ) : F s 0 = primePowerEulerProd S a q s := by
    rw [primePowerEulerProd_def]
    simp only [F, Pi.zero_apply, fourier_eval_zero, mul_one]
    exact Finset.prod_attach S fun i ↦ 1 - a i * (q i : ℂ) ^ (-s)
  let ν : P → ℝ := fun r ↦ -(σ / (2 * Real.pi)) * Real.log (r.1 : ℝ)
  let γ : ℝ → UnitAddTorus P := fun t r ↦ (((0 : ℝ) + ν r * t : ℝ) : UnitAddCircle)
  have hF_flow (s : ℂ) (t : ℝ) :
      F s (γ t) = primePowerEulerProd S a q (s + Complex.I * ((σ * t : ℝ) : ℂ)) := by
    rw [primePowerEulerProd_def]
    have hfactor (i : {x // x ∈ S}) :
        (q i.1 : ℂ) ^ (-s) *
          fourier (m i.1 : ℤ) (γ t ⟨p i.1, Finset.mem_image_of_mem p i.2⟩) =
          (q i.1 : ℂ) ^ (-(s + Complex.I * ((σ * t : ℝ) : ℂ))) := by
      have hne : (q i.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq_pos i.1 i.2).ne'
      have hlogq : Complex.log (q i.1 : ℂ) = ((m i.1 : ℝ) * Real.log (p i.1 : ℝ) : ℂ) := by
        have hcast : (q i.1 : ℂ) = ((q i.1 : ℝ) : ℂ) := by simp
        rw [hcast, ← Complex.ofReal_log (Nat.cast_nonneg (q i.1)), ← hp_pow i.1 i.2,
          Nat.cast_pow, Real.log_pow]
        push_cast
        rfl
      have hfourier :
          fourier (m i.1 : ℤ) (γ t ⟨p i.1, Finset.mem_image_of_mem p i.2⟩) =
            Complex.exp
              (2 * Real.pi * Complex.I * (m i.1 : ℤ) *
                ((0 : ℝ) + ν ⟨p i.1, Finset.mem_image_of_mem p i.2⟩ * t : ℝ) / (1 : ℝ)) :=
        fourier_coe_apply
      rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, hfourier,
        ← Complex.exp_add]
      congr 1
      rw [hlogq]
      dsimp only [ν]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
      ring
    simp only [F, mul_assoc, hfactor]
    exact Finset.prod_attach S fun i ↦
      1 - a i * (q i : ℂ) ^ (-(s + Complex.I * ((σ * t : ℝ) : ℂ)))
  let V : Set (UnitAddTorus P) := {θ | ∀ s ∈ K, ‖F s θ - F s 0‖ < ε}
  have hV_zero : (0 : UnitAddTorus P) ∈ V := by
    intro s _
    simpa using hε
  have hV_open : IsOpen V := isOpen_uniform_sub_lt hF_cont 0 hK ε
  have hν : ∀ k : P → ℤ, ∑ r : P, (k r : ℝ) * ν r = 0 → k = 0 :=
    nonresonant_mul_log_primes hP
      (neg_ne_zero.mpr (div_ne_zero hσ (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  obtain ⟨b, c, hc, hb_nonneg, hb_le, htendsto⟩ :=
    exists_bump_tendsto_intervalIntegral_pos hν (0 : P → ℝ) hV_open ⟨0, hV_zero⟩
  refine ⟨fun t ↦ b (γ t), c, b.continuous.comp (by fun_prop), hc,
    fun t ↦ hb_nonneg (γ t), ?_, htendsto⟩
  intro t
  refine (hb_le (γ t)).trans_eq ?_
  have hmem : γ t ∈ V ↔ ∀ s ∈ K,
      ‖primePowerEulerProd S a q (s + Complex.I * ((σ * t : ℝ) : ℂ)) -
        primePowerEulerProd S a q s‖ < ε := by
    simp only [V, Set.mem_ofPred_eq, hF_flow, hF_zero]
  by_cases ht : γ t ∈ V
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hmem.mpr ht)]

/-- For a finite prime-power partial Euler product, compact `K ⊆ ℂ`, and `ε > 0`, there exists a
continuous nonnegative bump function `g` with strictly positive Cesàro mean supported inside the
set of positive vertical shifts `t` where `primePowerEulerProd S a q (s + I * t)` stays within `ε`
of `primePowerEulerProd S a q s` uniformly on `K`. -/
theorem exists_pos_bump_primePowerEulerProd {ι : Type*} (S : Finset ι) (a : ι → ℂ) (q : ι → ℕ)
    (hq : ∀ i ∈ S, IsPrimePow (q i)) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (c : ℝ), Continuous g ∧ 0 < c ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, g t ≤ {t : ℝ | ∀ s ∈ K,
        ‖primePowerEulerProd S a q (s + Complex.I * (t : ℂ)) -
          primePowerEulerProd S a q s‖ < ε}.indicator (fun _ ↦ (1 : ℝ)) t) ∧
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c) := by
  simpa only [one_mul] using
    exists_bump_primePowerEulerProd_scale S a q hq hK hε 1 one_ne_zero

/-- For a finite prime-power partial Euler product, compact `K ⊆ ℂ`, and `ε > 0`, there exists a
continuous nonnegative bump function `g` with strictly positive Cesàro mean supported inside the
set of points `t` whose negative vertical shift `-t` keeps `primePowerEulerProd S a q` within `ε`
of its unshifted values uniformly on `K`. -/
theorem exists_neg_bump_primePowerEulerProd {ι : Type*} (S : Finset ι) (a : ι → ℂ) (q : ι → ℕ)
    (hq : ∀ i ∈ S, IsPrimePow (q i)) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (c : ℝ), Continuous g ∧ 0 < c ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, g t ≤ {t : ℝ | ∀ s ∈ K,
        ‖primePowerEulerProd S a q (s + Complex.I * (t : ℂ)) -
          primePowerEulerProd S a q s‖ < ε}.indicator (fun _ ↦ (1 : ℝ)) (-t)) ∧
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds c) := by
  obtain ⟨g, c, hg, hc, hnonneg, hle, htendsto⟩ :=
    exists_bump_primePowerEulerProd_scale S a q hq hK hε (-1) (by norm_num)
  refine ⟨g, c, hg, hc, hnonneg, fun t ↦ (hle t).trans_eq ?_, htendsto⟩
  by_cases ht : ∀ s ∈ K,
      ‖primePowerEulerProd S a q (s + Complex.I * ((-t : ℝ) : ℂ)) -
        primePowerEulerProd S a q s‖ < ε
  · have ht' : ∀ s ∈ K,
        ‖primePowerEulerProd S a q (s + Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ)) -
          primePowerEulerProd S a q s‖ < ε := by
      simpa only [neg_one_mul] using ht
    rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
  · have ht' : ¬ ∀ s ∈ K,
        ‖primePowerEulerProd S a q (s + Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ)) -
          primePowerEulerProd S a q s‖ < ε := by
      simpa only [neg_one_mul] using ht
    rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]

end PrimePowerEulerProd

end TauCeti.LFunctions
