module

public import PaperLib.RingTheory.BigCohenMacaulay.AlgWeierstrass
public import PaperLib.RingTheory.BigCohenMacaulay.AlgNoetherian

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Division, Order-Valuation, and Jacobian Substitution Helpers for Artin Approximation

This file provides truncation, ideal-power evaluation congruences, total-degree order
cancellation in `MvPowerSeries`, Weierstrass quotient-remainder helpers over `MvPowerSeries`,
and lower-triangular square restriction lemmas for `TauCeti.jacobiMatrixAt`.
-/

@[expose] public section

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section TruncationAndOrder

variable {k : Type*} [Field k]

/-- For a power series `f` in `d` variables, `f - f.truncTotal N` lies in `maximalIdeal ^ N`. -/
theorem sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f - (f.truncTotal N : MvPowerSeries (Fin d) k) ∈
      maximalIdeal (MvPowerSeries (Fin d) k) ^ N := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)]
  exact MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow f N

/-- For an algebraic power series `f : AlgPowSer k d`, `f - (truncTotal N f)` lies in
`maximalIdeal (AlgPowSer k d) ^ N`. -/
theorem sub_truncTotal_mem_maximalIdeal_pow_algPowSer {d : ℕ}
    (f : AlgPowSer k d) (N : ℕ) :
    f - algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)
        ((f : MvPowerSeries (Fin d) k).truncTotal N) ∈
      maximalIdeal (AlgPowSer k d) ^ N := by
  rw [mem_maximalIdeal_pow_iff_mvPowerSeries]
  exact sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries (f : MvPowerSeries (Fin d) k) N

private lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  classical
  change (a + b).sum (fun _ (n : ℕ) ↦ n) =
    a.sum (fun _ (n : ℕ) ↦ n) + b.sum (fun _ (n : ℕ) ↦ n)
  exact Finsupp.sum_add_index' (h := fun _ (n : ℕ) ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma coeff_eq_zero_of_mem_varsIdeal_pow {σ R : Type*} [CommRing R]
    {N : ℕ} {f : MvPowerSeries σ R} (hf : f ∈ varsIdeal σ R ^ N) :
    ∀ m : σ →₀ ℕ, m.degree < N → MvPowerSeries.coeff m f = 0 := by
  classical
  induction N generalizing f with
  | zero => intro m hm; exact (Nat.not_lt_zero _ hm).elim
  | succ N ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have key : ∀ a ∈ varsIdeal σ R,
          ∀ m : σ →₀ ℕ, m.degree < N + 1 → MvPowerSeries.coeff m (a * b) = 0 := by
        intro a ha
        rw [varsIdeal_def] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨i, rfl⟩ m hm
          rw [MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 = Finsupp.single i 1
          · have hdeg1 : p.1.degree = 1 := by rw [hp1, Finsupp.degree_single]
            have hdeg_m : m.degree = p.1.degree + p.2.degree := by
              rw [← hp_sum, finsupp_degree_add]
            rw [ih hb p.2 (by omega), mul_zero]
          · rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
        · intro m _; rw [zero_mul, map_zero]
        · intro x y _ _ hx hy m hm; rw [add_mul, map_add, hx m hm, hy m hm, add_zero]
        · intro c x _ hx m hm
          rw [smul_eq_mul, mul_assoc, MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.mem_antidiagonal.mp hp
          have hdeg_m : m.degree = p.1.degree + p.2.degree := by
            rw [← hp_sum, finsupp_degree_add]
          rw [hx p.2 (by omega), mul_zero]
      exact key a ha
    · intro x y hx hy m hm
      rw [map_add, hx m hm, hy m hm, add_zero]

/-- Characterization of `(maximalIdeal (MvPowerSeries (Fin d) k)) ^ N` via total-degree
truncation. -/
theorem mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N ↔ f.truncTotal N = 0 := by
  constructor
  · intro hf
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)] at hf
    ext m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    change (if m.degree < N then MvPowerSeries.coeff m f else 0) =
      (0 : MvPolynomial (Fin d) k).coeff m
    rw [show (0 : MvPolynomial (Fin d) k).coeff m = 0 from by simp]
    split_ifs with hm
    · exact coeff_eq_zero_of_mem_varsIdeal_pow hf m hm
    · rfl
  · intro h0
    have hsub := sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries f N
    rwa [h0, MvPolynomial.coe_zero, sub_zero] at hsub

/-- Characterization of `(maximalIdeal (MvPowerSeries (Fin d) k)) ^ N` by vanishing of low-degree
coefficients. -/
theorem mem_maximalIdeal_pow_mvPowerSeries_iff_coeff {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N ↔
      ∀ m : Fin d →₀ ℕ, m.degree < N → MvPowerSeries.coeff m f = 0 := by
  rw [mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal, MvPolynomial.ext_iff]
  constructor
  · intro h m hm
    have := h m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_left_iff.mpr (fun hn ↦ (hn hm).elim)]
      at this
    simpa using this
  · intro h m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    change (if m.degree < N then MvPowerSeries.coeff m f else 0) =
      (0 : MvPolynomial (Fin d) k).coeff m
    rw [show (0 : MvPolynomial (Fin d) k).coeff m = 0 from by simp]
    split_ifs with hm
    · exact h m hm
    · rfl

/-- Any nonzero power series `g : MvPowerSeries (Fin d) k` avoids some power of `maximalIdeal`. -/
theorem exists_notMem_maximalIdeal_pow_of_ne_zero {d : ℕ}
    {g : MvPowerSeries (Fin d) k} (hg : g ≠ 0) :
    ∃ M : ℕ, g ∉ maximalIdeal (MvPowerSeries (Fin d) k) ^ M := by
  have hex : ∃ m : Fin d →₀ ℕ, MvPowerSeries.coeff m g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (MvPowerSeries.ext h)
  obtain ⟨m, hm⟩ := hex
  refine ⟨m.degree + 1, fun hmem ↦ hm ?_⟩
  exact (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff g (m.degree + 1)).mp hmem m
    (Nat.lt_succ_self _)

private lemma coeff_mul_eq_sum_homogeneousComponent {d : ℕ}
    (f g : MvPowerSeries (Fin d) k) {d₁ d₂ : ℕ}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < d₁ → MvPowerSeries.coeff m f = 0)
    (hg : ∀ m : Fin d →₀ ℕ, m.degree < d₂ → MvPowerSeries.coeff m g = 0)
    {m : Fin d →₀ ℕ} (hm : m.degree = d₁ + d₂) :
    MvPowerSeries.coeff m (f * g) =
      MvPowerSeries.coeff m (f.homogeneousComponent d₁ * g.homogeneousComponent d₂) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_sum := Finset.mem_antidiagonal.mp hp
  have hdeg_sum : p.1.degree + p.2.degree = d₁ + d₂ := by
    rw [← finsupp_degree_add, hp_sum, hm]
  by_cases hp1 : p.1.degree = d₁
  · have hp2 : p.2.degree = d₂ := by omega
    have h1 : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) =
        MvPowerSeries.coeff p.1 f := by
      rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim)]
    have h2 : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) =
        MvPowerSeries.coeff p.2 g := by
      rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim)]
    rw [h1, h2]
  · rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have h1 : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]
      rw [hf p.1 hlt, h1, zero_mul, zero_mul]
    · have hp2 : p.2.degree < d₂ := by omega
      have h2 : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_lt hp2 h).elim)]
      rw [hg p.2 hp2, h2, mul_zero, mul_zero]

/-- **Order cancellation in `MvPowerSeries`**: if `f ∉ maximalIdeal ^ (e + 1)` and
`f * g ∈ maximalIdeal ^ (c + e)`, then `g ∈ maximalIdeal ^ c`. -/
theorem mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries {d : ℕ}
    {f g : MvPowerSeries (Fin d) k} {c e : ℕ}
    (hf : f ∉ maximalIdeal (MvPowerSeries (Fin d) k) ^ (e + 1))
    (hfg : f * g ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ (c + e)) :
    g ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c := by
  by_contra hg
  have h1 : (f.truncTotal (e + 1)).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    exact fun h0 ↦ hf ((mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal f (e + 1)).mpr h0)
  have h2 : (g.truncTotal c).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    exact fun h0 ↦ hg ((mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal g c).mpr h0)
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := (f.truncTotal (e + 1)).support.exists_min_image
    Finsupp.degree h1
  obtain ⟨m₂, hm₂_mem, hm₂_min⟩ := (g.truncTotal c).support.exists_min_image
    Finsupp.degree h2
  set d₁ := m₁.degree
  set d₂ := m₂.degree
  have hd₁_le : d₁ ≤ e := by
    have hmem' := MvPolynomial.mem_support_iff.mp hm₁_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hmem'
    by_contra hgt
    exact hmem' (ite_eq_right_iff.mpr fun h ↦ (hgt (by omega)).elim)
  have hd₂_lt : d₂ < c := by
    have hmem' := MvPolynomial.mem_support_iff.mp hm₂_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hmem'
    by_contra hge
    exact hmem' (ite_eq_right_iff.mpr fun h ↦ (hge h).elim)
  have hf_below : ∀ m : Fin d →₀ ℕ, m.degree < d₁ → MvPowerSeries.coeff m f = 0 := by
    intro m hm
    by_contra hnz
    have hmem : m ∈ (f.truncTotal (e + 1)).support := by
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim)]
      exact hnz
    have := hm₁_min m hmem
    omega
  have hg_below : ∀ m : Fin d →₀ ℕ, m.degree < d₂ → MvPowerSeries.coeff m g = 0 := by
    intro m hm
    by_contra hnz
    have hmem : m ∈ (g.truncTotal c).support := by
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim)]
      exact hnz
    have := hm₂_min m hmem
    omega
  have hfc : f.homogeneousComponent d₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.coeff m₁) h0
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      map_zero] at h1
    have hmem' := MvPolynomial.mem_support_iff.mp hm₁_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)] at hmem'
    exact hmem' h1
  have hgc : g.homogeneousComponent d₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.coeff m₂) h0
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      map_zero] at h1
    have hmem' := MvPolynomial.mem_support_iff.mp hm₂_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ (h hd₂_lt).elim)] at hmem'
    exact hmem' h1
  have hprod_ne : f.homogeneousComponent d₁ * g.homogeneousComponent d₂ ≠ 0 :=
    mul_ne_zero hfc hgc
  have hex : ∃ m : Fin d →₀ ℕ,
      MvPowerSeries.coeff m (f.homogeneousComponent d₁ * g.homogeneousComponent d₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod_ne (MvPowerSeries.ext h)
  obtain ⟨m, hm_ne⟩ := hex
  have hm_deg : m.degree = d₁ + d₂ := by
    by_contra hne
    apply hm_ne
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1.degree = d₁
    · have hp2 : p.2.degree ≠ d₂ := by
        intro h2
        apply hne
        rw [← hp_sum, finsupp_degree_add, hp1, h2]
      have hz : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]
      rw [hz, mul_zero]
    · have hz : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]
      rw [hz, zero_mul]
  have hfg_m := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff (f * g) (c + e)).mp hfg m
    (by omega)
  rw [coeff_mul_eq_sum_homogeneousComponent f g hf_below hg_below hm_deg] at hfg_m
  exact hm_ne hfg_m

end TruncationAndOrder

section EvalCongruence

/-- If two evaluation points agree modulo an ideal `I`, then evaluating any `MvPolynomial` over
any base ring gives congruent values modulo `I`. -/
theorem eval₂_sub_eval₂_mem_of_sub_mem {R A σ : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (I : Ideal A) {x y : σ → A} (hxy : ∀ i, x i - y i ∈ I)
    (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ x P - MvPolynomial.eval₂ φ y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, sub_self]; exact I.zero_mem
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    have heq : MvPolynomial.eval₂ φ x p * x i - MvPolynomial.eval₂ φ y p * y i =
        (MvPolynomial.eval₂ φ x p - MvPolynomial.eval₂ φ y p) * x i +
          MvPolynomial.eval₂ φ y p * (x i - y i) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hxy i))

/-- `algShift k d` maps `maximalIdeal (AlgPowSer k d) ^ N` into
`maximalIdeal (AlgPowSer k (d + 1)) ^ N`. -/
theorem algShift_mem_maximalIdeal_pow {k : Type*} [Field k] {d N : ℕ}
    {f : AlgPowSer k d} (hf : f ∈ maximalIdeal (AlgPowSer k d) ^ N) :
    algShift k d f ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ N := by
  have hle : Ideal.map (algShift k d) (maximalIdeal (AlgPowSer k d)) ≤
      maximalIdeal (AlgPowSer k (d + 1)) := by
    rw [maximalIdeal_algPowSer_eq_span_X k d, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [algShift_algX, maximalIdeal_algPowSer_eq_span_X k (d + 1)]
    exact Ideal.subset_span ⟨i.succ, rfl⟩
  have hpow := Ideal.pow_right_mono hle N
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hf)

/-- `shiftPS k d` maps `maximalIdeal (MvPowerSeries (Fin d) k) ^ N` into
`maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ N`. -/
theorem shiftPS_mem_maximalIdeal_pow {k : Type*} [Field k] {d N : ℕ}
    {f : MvPowerSeries (Fin d) k} (hf : f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N) :
    shiftPS k d f ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ N := by
  have hle : Ideal.map (shiftPS k d) (maximalIdeal (MvPowerSeries (Fin d) k)) ≤
      maximalIdeal (MvPowerSeries (Fin (d + 1)) k) := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d), Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [shiftPS_X]
    exact MvPowerSeries.X_mem_maximalIdeal k i.succ
  have hpow := Ideal.pow_right_mono hle N
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hf)

/-- Compatibility of `evalX0Alg` and `MvPolynomial.finSuccEquiv` on `(d + 1)`-variable
polynomials. -/
theorem evalX0Alg_map_finSuccEquiv {k : Type*} [Field k] (d : ℕ)
    (u : MvPolynomial (Fin (d + 1)) k) :
    evalX0Alg k d ((MvPolynomial.finSuccEquiv k d u).map
        (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) u := by
  apply Subtype.ext
  apply (MvPowerSeries.finSuccEquiv k d).injective
  rw [coe_evalX0Alg, Polynomial.map_map]
  change ((Polynomial.map ((AlgPowSer k d).val.toRingHom.comp
      (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)))
      (MvPolynomial.finSuccEquiv k d u) : (MvPowerSeries (Fin d) k)[X]) :
      PowerSeries (MvPowerSeries (Fin d) k)) =
    MvPowerSeries.finSuccEquiv k d (u : MvPowerSeries (Fin (d + 1)) k)
  induction u using MvPolynomial.induction_on with
  | C c =>
    have hc₁ : (AlgPowSer k d).val.toRingHom
        ((algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) (MvPolynomial.C c)) =
        MvPowerSeries.C c := by
      change ((MvPolynomial.C c : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) =
        MvPowerSeries.C c
      exact MvPolynomial.coe_C c
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (MvPolynomial (Fin d) k)[X],
      Polynomial.algebraMap_eq, Polynomial.map_C, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
      hc₁, Polynomial.coe_C]
    change PowerSeries.C (MvPowerSeries.C c) =
      MvPowerSeries.finSuccEquiv k d
        ((MvPolynomial.C c : MvPolynomial (Fin (d + 1)) k) : MvPowerSeries (Fin (d + 1)) k)
    rw [MvPolynomial.coe_C, MvPowerSeries.finSuccEquiv_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.coe_add, MvPolynomial.coe_add]
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.coe_mul, MvPolynomial.coe_mul, hp]
    congr 1
    cases j using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero]
    | succ i =>
      have hx₁ : (AlgPowSer k d).val.toRingHom
          ((algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) (MvPolynomial.X i)) =
          MvPowerSeries.X i := by
        change ((MvPolynomial.X i : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) =
          MvPowerSeries.X i
        exact MvPolynomial.coe_X i
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RingHom.comp_apply, hx₁,
        Polynomial.coe_C, MvPolynomial.coe_X, MvPowerSeries.finSuccEquiv_X_succ]

end EvalCongruence

section DistinguishedModAndJacobian

/-- If a polynomial `p : A[X]` divides in `A⟦X⟧` a polynomial `g : A[X]` and `p` is
distinguished at `maximalIdeal A`, then `p ∣ g` in `A[X]`. -/
theorem polynomial_dvd_of_coe_dvd_powerSeries {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {p g : A[X]}
    (hp : p.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hdvd : (p : A⟦X⟧) ∣ (g : A⟦X⟧)) :
    p ∣ g := by
  have heq : Ideal.Quotient.mk (Ideal.span {p}) g = 0 := by
    apply hp.algEquivQuotient.injective
    rw [map_zero, Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    change Ideal.Quotient.mk (Ideal.span {(p : A⟦X⟧)}) (g : A⟦X⟧) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp heq)

/-- If `f : A[X]` has `deg f < natDegree Q` and `(Q : A⟦X⟧) ∣ (f : A⟦X⟧)` where `Q` is
distinguished at `maximalIdeal A`, then `f = 0`. -/
theorem eq_zero_of_degree_lt_of_distinguished_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {Q f : A[X]}
    (hQ : Q.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hdeg : f.degree < Q.natDegree)
    (hdvd : (Q : A⟦X⟧) ∣ (f : A⟦X⟧)) :
    f = 0 := by
  by_contra hf0
  obtain ⟨q, hq⟩ := polynomial_dvd_of_coe_dvd_powerSeries hQ hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hf0 hq
  have hle : Q.natDegree ≤ f.natDegree := by
    rw [hq, hQ.monic.natDegree_mul' hq0]
    exact Nat.le_add_right _ _
  have hlt : f.natDegree < Q.natDegree := by
    rw [Polynomial.degree_eq_natDegree hf0] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg
  omega

/-- Substitution homomorphism restricting variables `Fin n` to `Fin r` along `μ : Fin r ↪ Fin n`,
fixing remaining variables at `a₀ : Fin n → R`. -/
noncomputable def restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin r) R := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n ↦
    if h : ∃ j : Fin r, μ j = i then MvPolynomial.X (Classical.choose h)
    else MvPolynomial.C (a₀ i))

@[simp]
theorem restrictVarsHom_C {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (c : R) :
    restrictVarsHom μ a₀ (MvPolynomial.C c) = MvPolynomial.C c := by
  classical
  simp [restrictVarsHom]

theorem restrictVarsHom_X_apply {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (j : Fin r) :
    restrictVarsHom μ a₀ (MvPolynomial.X (μ j)) = MvPolynomial.X j := by
  classical
  dsimp only [restrictVarsHom]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  split_ifs with h
  · congr 1
    exact μ.injective (Classical.choose_spec h)
  · exact (h ⟨j, rfl⟩).elim

theorem restrictVarsHom_X_of_notMem {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) {i : Fin n} (hi : i ∉ Set.range μ) :
    restrictVarsHom μ a₀ (MvPolynomial.X i) = MvPolynomial.C (a₀ i) := by
  classical
  dsimp only [restrictVarsHom]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (hi ⟨j, hj⟩).elim
  · rfl

/-- Evaluating `restrictVarsHom μ a₀ p` at `b : Fin r → R` agrees with evaluating `p` at the
merged vector extending `b` by `a₀` outside `Set.range μ`. -/
theorem eval_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (b : Fin r → R) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval b (restrictVarsHom μ a₀ p) =
      MvPolynomial.eval (fun i ↦
        if h : ∃ j : Fin r, μ j = i then b (Classical.choose h) else a₀ i) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    by_cases h : ∃ j : Fin r, μ j = i
    · obtain ⟨j, rfl⟩ := h
      rw [restrictVarsHom_X_apply, MvPolynomial.eval_X, MvPolynomial.eval_X]
      split_ifs with h'
      · rw [μ.injective (Classical.choose_spec h')]
      · exact (h' ⟨j, rfl⟩).elim
    · rw [restrictVarsHom_X_of_notMem _ _ h, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp [h]

/-- Partial derivatives commute with `restrictVarsHom`. -/
theorem pderiv_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (j : Fin r) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (restrictVarsHom μ a₀ p) =
      restrictVarsHom μ a₀ (MvPolynomial.pderiv (μ j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hp, map_add, map_mul, map_mul]
    have hX : MvPolynomial.pderiv j (restrictVarsHom μ a₀ (MvPolynomial.X i)) =
        restrictVarsHom μ a₀ (MvPolynomial.pderiv (μ j) (MvPolynomial.X i)) := by
      by_cases h : ∃ j' : Fin r, μ j' = i
      · obtain ⟨j', rfl⟩ := h
        rw [restrictVarsHom_X_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
        by_cases hjj : j = j'
        · subst hjj; simp
        · have hne : μ j' ≠ μ j := fun heq ↦ hjj (μ.injective heq).symm
          simp [hjj, hne]
      · rw [restrictVarsHom_X_of_notMem _ _ h, MvPolynomial.pderiv_C]
        have hne : i ≠ μ j := fun heq ↦ h ⟨j, heq.symm⟩
        rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, map_zero]
    rw [hX]

/-- Determinant of the restricted lower-triangular square Jacobian equals the product of the
diagonal partial derivatives. -/
theorem det_jacobiMatrixAt_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (h : Fin r → MvPolynomial (Fin n) R)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0) :
    (TauCeti.jacobiMatrixAt (fun j ↦ restrictVarsHom μ a₀ (h j)) (fun j ↦ a₀ (μ j))).det =
      ∏ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv (μ j) (h j)) := by
  classical
  let M := TauCeti.jacobiMatrixAt (fun j ↦ restrictVarsHom μ a₀ (h j)) (fun j ↦ a₀ (μ j))
  have hlower : M.IsLowerTriangular := by
    intro j j' hlt
    simp only [M, TauCeti.jacobiMatrixAt_apply, pderiv_restrictVarsHom, htri j j' hlt, map_zero]
  rw [Matrix.det_of_isLowerTriangular M hlower]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [M, TauCeti.jacobiMatrixAt_apply, pderiv_restrictVarsHom, eval_restrictVarsHom]
  have heq : (fun i : Fin n ↦
      if h : ∃ j' : Fin r, μ j' = i then a₀ (μ (Classical.choose h)) else a₀ i) = a₀ := by
    funext i
    split_ifs with h
    · rw [Classical.choose_spec h]
    · rfl
  rw [heq]

end DistinguishedModAndJacobian

end BigCohenMacaulay
