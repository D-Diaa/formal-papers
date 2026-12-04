module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliUnivar

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Structure Near Harmonic Complex Lines for Bharali–Stensønes Bumping

Proves that after rotating so `u (1, 0) > 0` and shearing a harmonic complex line
`L = {z₀ = α z₁}` to `{z₀ = 0}`, the lowest `z₀`-degree homogeneous part `P_m` satisfies
`2 ≤ m < 2 * k`, is PSH, and factors as `P_m (z₀, z₁) = h (z₀ ^ a * z₁ ^ b)` where
`d = gcd m (2 * k - m) = 2 * l` is even (`1 ≤ l`), `m = 2 * p` is even, `a = m / d`,
`b = (2 * k - m) / d`, and `h : ℂ → ℝ` is a nonzero pluriharmonic-free `2 * l`-homogeneous
subharmonic polynomial with positive diagonal coefficient `(c l).re > 0`. Concludes that the set
of harmonic complex lines `{α : ℂ | u (α, 1) = 0}` is finite (`finite_harmonic_slopes`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace Complex

section HarmonicLineLocal

/-- Filter a `BivarMixedPoly` to the terms of exact `z₀`-degree `m` (`a.1 + a.2.1 = m`). -/
noncomputable def zDegPart (m : ℕ) (Q : BivarMixedPoly) : BivarMixedPoly :=
  Q.filter fun a ↦ a.1 + a.2.1 = m

theorem zDegPart_apply (m : ℕ) (Q : BivarMixedPoly) (a : ℕ × ℕ × ℕ × ℕ) :
    zDegPart m Q a = if a.1 + a.2.1 = m then Q a else 0 := by
  simp [zDegPart, Finsupp.filter_apply]

/-- Circular averaging commutes with `ℂ`-linear pullbacks on pluriharmonic-free `2k`-homogeneous
polynomials. -/
theorem hermitianPart_circAvgPoly_linearPullbackBivar {k : ℕ} (hk : 1 ≤ k)
    (a₁ a₂ b₁ b₂ : ℂ) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (circAvgPoly k (linearPullbackBivar a₁ a₂ b₁ b₂ Q)) z =
      hermitianPart (circAvgPoly k Q)
        (WithLp.toLp 2 ![a₁ * z.ofLp 0 + a₂ * z.ofLp 1, b₁ * z.ofLp 0 + b₂ * z.ofLp 1]) := by
  have hpf' := linearPullbackBivar_isPluriharmonicFree a₁ a₂ b₁ b₂ hQ_pf
  have hdeg' := linearPullbackBivar_deg a₁ a₂ b₁ b₂ hQ_deg
  rw [hermitianPart_circAvgPoly_eq_avg hk hpf' hdeg' z,
    hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hermitianPart_linearPullbackBivar]
  congr 1; ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

/-- If `P = hermitianPart Q` vanishes along `{z₀ = 0}` (`P (0, w) = 0`), then after symmetrizing
every term of `Qs = symmetrizeBivarPoly Q` has `z₀`-degree `a.1 + a.2.1 ≥ 1`. -/
theorem zDeg_pos_of_vanish_coordZero {Q : BivarMixedPoly}
    (hvan : ∀ w : ℂ, hermitianPart Q (WithLp.toLp 2 ![0, w]) = 0) :
    ∀ a ∈ (symmetrizeBivarPoly Q).support, 1 ≤ a.1 + a.2.1 := by
  set Qs := symmetrizeBivarPoly Q
  have h0 : zDegPart 0 Qs = 0 := by
    refine eq_zero_of_mixedPolyEval_eq_zero fun z ↦ ?_
    have hev : mixedPolyEval (zDegPart 0 Qs) z =
        mixedPolyEval Qs (WithLp.toLp 2 ![0, z.ofLp 1]) := by
      rw [mixedPolyEval_def, mixedPolyEval_def, Finsupp.sum, Finsupp.sum]
      have hsupp : (zDegPart 0 Qs).support = Qs.support.filter fun a ↦ a.1 + a.2.1 = 0 := by
        ext a; simp only [Finsupp.mem_support_iff, Finset.mem_filter, zDegPart_apply]
        split_ifs with h
        · exact ⟨fun ha ↦ ⟨ha, h⟩, And.left⟩
        · exact ⟨fun h0 ↦ absurd rfl h0, fun ⟨_, ha⟩ ↦ absurd ha h⟩
      rw [hsupp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h0 : a.1 + a.2.1 = 0
      · have h1 : a.1 = 0 := by omega
        have h2 : a.2.1 = 0 := by omega
        simp only [ite_true, zDegPart_apply, h1, h2]
        simp
      · simp only [h0, ite_false]
        rcases Nat.eq_zero_or_pos a.1 with ha1 | ha1
        · have ha2 : a.2.1 ≠ 0 := by omega
          simp [zero_pow ha2]
        · simp [zero_pow ha1.ne']
    rw [hev, mixedPolyEval_symmetrize, hvan (z.ofLp 1), Complex.ofReal_zero]
  intro a ha
  by_contra hlt
  have ha0 : a.1 + a.2.1 = 0 := by omega
  have h1 := congrArg (fun f : BivarMixedPoly ↦ f a) h0
  simp only [zDegPart_apply, ha0, ite_true, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact Finsupp.mem_support_iff.mp ha h1

/-- If `P = hermitianPart Q` is PSH, pluriharmonic-free, homogeneous of degree `2 * k`, vanishes
along `{z₀ = 0}`, and admits no homogeneous holomorphic harmonic level curve, then its lowest
`z₀`-degree `m` satisfies `2 ≤ m < 2 * k`, `m = 2 * p` is even, `d = gcd m (2*k - m) = 2 * l` is
even (`1 ≤ l`), `a = m / d`, `b = (2*k - m) / d`, and the lowest `z₀`-degree part `P_m` equals
`h (z₀^a * z₁^b)` where `h : ℂ → ℝ` is a nonzero `2 * l`-homogeneous subharmonic polynomial
with positive diagonal coefficient `(c l).re > 0`, with explicit remainder bounds for `P` and
its circular average `u = hermitianPart (circAvgPoly k Q)`. -/
theorem leading_term_at_coordZero {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hvan : ∀ w : ℂ, hermitianPart Q (WithLp.toLp 2 ![0, w]) = 0) :
    ∃ (p l a b : ℕ) (h : ℂ → ℝ) (c : ℕ → ℂ) (C_rem C_P : ℝ),
      1 ≤ p ∧ 2 * p < 2 * k ∧ 1 ≤ l ∧ 1 ≤ a ∧ 1 ≤ b ∧
      2 * p = 2 * l * a ∧ 2 * k - 2 * p = 2 * l * b ∧
      Nat.Coprime a b ∧ 0 < (c l).re ∧ 0 ≤ C_rem ∧ 0 ≤ C_P ∧
      (∀ ζ, h ζ = univarMixedEval (2 * l) c ζ) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2),
        hermitianPart (zDegPart (2 * p) (symmetrizeBivarPoly Q)) z =
          h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)) ∧
      (∀ j ∈ Finset.Ico 1 (2 * l), c (2 * l - j) = conj (c j)) ∧
      ContDiff ℝ ∞ h ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, h (t • ζ) = t ^ (2 * l) * h ζ) ∧
      IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h ζ : EReal)) univ ∧
      (∀ r : ℕ, r < 2 * p → zDegPart r (symmetrizeBivarPoly Q) = 0) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0‖ ≤ ‖z.ofLp 1‖ →
        |hermitianPart Q z - h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)| ≤
          C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0‖ ≤ ‖z.ofLp 1‖ →
        |hermitianPart Q z| ≤
          C_P * ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0‖ ≤ ‖z.ofLp 1‖ →
        |hermitianPart (circAvgPoly k Q) z -
          (c l).re * ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)| ≤
          C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) := by
  let Qs : BivarMixedPoly := symmetrizeBivarPoly Q
  have hQs_pf : IsPluriharmonicFreeBivarPoly Qs := symmetrizeBivarPoly_isPluriharmonicFree hQ_pf
  have hQs_deg : ∀ a ∈ Qs.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k :=
    symmetrizeBivarPoly_support_deg hQ_deg
  have hQs_ne : Qs.support.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := exists_pos_circAvgPoly_of_no_curve hk hQ_pf hQ_deg hQ_psh hQ_nc
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    have hP0 : ∀ z, hermitianPart Q z = 0 := fun z ↦ by
      rw [← hermitianPart_symmetrize Q z]
      change hermitianPart Qs z = 0
      rw [hemp, hermitianPart_zero]
    rw [hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg z₀] at hz₀
    simp only [hP0, Finset.sum_const_zero, mul_zero, lt_self_iff_false] at hz₀
  let degs : Finset ℕ := Qs.support.image fun a ↦ a.1 + a.2.1
  have hdegs_ne : degs.Nonempty := hQs_ne.image _
  let m : ℕ := degs.min' hdegs_ne
  have hm_mem : m ∈ degs := Finset.min'_mem degs hdegs_ne
  have hm_le : ∀ e ∈ Qs.support, m ≤ e.1 + e.2.1 := fun e he ↦
    Finset.min'_le degs (e.1 + e.2.1) (Finset.mem_image_of_mem _ he)
  have hm_ge1 : 1 ≤ m := by
    obtain ⟨e, he, hme⟩ := Finset.mem_image.mp hm_mem
    rw [← hme]
    exact zDeg_pos_of_vanish_coordZero hvan e he
  have hm_le_2k : m ≤ 2 * k := by
    obtain ⟨e, he, hme⟩ := Finset.mem_image.mp hm_mem
    have := hQs_deg e he; omega
  have hm_lt_2k : m < 2 * k := by
    by_contra hge
    have hmeq : m = 2 * k := by omega
    apply hQ_nc
    let ψ : ℂ → EuclideanSpace ℂ (Fin 2) :=
      fun ζ ↦ EuclideanSpace.single 0 1 + ζ • EuclideanSpace.single 1 1
    refine ⟨1, EuclideanSpace.proj (𝕜 := ℂ) 0, univ, ψ, le_rfl,
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable, fun _ _ ↦ by simp,
      isOpen_univ, fun _ _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const),
      ⟨0, mem_univ 0, ?_⟩, fun _ _ ↦ by simp [ψ], ?_⟩
    · have hd := (hasDerivAt_const (0 : ℂ) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).add
        ((hasDerivAt_id (0 : ℂ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
      change HasDerivAt ψ _ 0 at hd; rw [hd.deriv, zero_add, one_smul]
      intro h0; have h1 := congrArg (fun x ↦ x.ofLp 1) h0; simp at h1
    · have hconst : ∀ ζ : ℂ, hermitianPart Q (ψ ζ) = hermitianPart Q (ψ 0) := fun ζ ↦ by
        rw [← hermitianPart_symmetrize Q (ψ ζ), ← hermitianPart_symmetrize Q (ψ 0)]
        change (mixedPolyEval Qs (ψ ζ)).re = (mixedPolyEval Qs (ψ 0)).re
        congr 1
        rw [mixedPolyEval_def, mixedPolyEval_def, Finsupp.sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have h1 := hm_le e he
        have h2 := hQs_deg e he
        have hr0 : e.2.2.1 = 0 := by omega
        have hs0 : e.2.2.2 = 0 := by omega
        simp [ψ, hr0, hs0]
      rw [show hermitianPart Q ∘ ψ = fun _ ↦ hermitianPart Q (ψ 0) from funext hconst]
      exact InnerProductSpace.harmonicOnNhd_const _
  let Qm : BivarMixedPoly := zDegPart m Qs
  have hQm_mem : ∀ e ∈ Qm.support, e ∈ Qs.support ∧ e.1 + e.2.1 = m := fun e he ↦ by
    dsimp only [Qm] at he
    rw [Finsupp.mem_support_iff, zDegPart_apply] at he
    split_ifs at he with h
    · exact ⟨Finsupp.mem_support_iff.mpr he, h⟩
    · exact absurd rfl he
  have hQm_ne : Qm ≠ 0 := by
    obtain ⟨e, he, hme⟩ := Finset.mem_image.mp hm_mem
    intro h0
    have h1 := congrArg (fun f : BivarMixedPoly ↦ f e) h0
    simp only [Qm, zDegPart_apply, hme, ite_true, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact Finsupp.mem_support_iff.mp he h1
  have hQm_sym : ∀ e : ℕ × ℕ × ℕ × ℕ, Qm (conjSwap e) = conj (Qm e) := fun e ↦ by
    simp only [Qm, zDegPart_apply, conjSwap_def]
    have hiff : e.2.1 + e.1 = m ↔ e.1 + e.2.1 = m := by omega
    by_cases h : e.1 + e.2.1 = m
    · simp only [hiff.mpr h, h, ite_true]
      exact symmetrizeBivarPoly_conj_symm Q e
    · simp only [show ¬ (e.2.1 + e.1 = m) from fun h' ↦ h (hiff.mp h'), h, ite_false, map_zero]
  have hQm_real : ∀ z : EuclideanSpace ℂ (Fin 2),
      mixedPolyEval Qm z = ((hermitianPart Qm z : ℝ) : ℂ) := fun z ↦ by
    have hc : conj (mixedPolyEval Qm z) = mixedPolyEval Qm z := by
      rw [← mixedPolyEval_conjBivarPoly]
      congr 1
      ext e
      rw [conjBivarPoly_apply, hQm_sym e, starRingEnd_self_apply]
    exact (Complex.conj_eq_iff_re.mp hc).symm
  -- Scaling split: separate degree-`m` part from higher `z₀`-degree remainder.
  have hQs_split : ∀ (t : ℝ) (z : EuclideanSpace ℂ (Fin 2)),
      hermitianPart Q (WithLp.toLp 2 ![(t : ℂ) * z.ofLp 0, z.ofLp 1]) =
        t ^ m * hermitianPart Qm z +
          ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
            t ^ (e.1 + e.2.1) *
              (Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
                z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2).re := by
    intro t z
    rw [← hermitianPart_symmetrize, hermitianPart_apply, mixedPolyEval_def, Finsupp.sum,
      Complex.re_sum]
    have hpart : Qs.support =
        Qs.support.filter (fun e ↦ e.1 + e.2.1 = m) ∪
          Qs.support.filter (fun e ↦ m < e.1 + e.2.1) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he; have := hm_le e he; rcases eq_or_lt_of_le this with h | h
        · exact Or.inl ⟨he, h.symm⟩
        · exact Or.inr ⟨he, h⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint (Qs.support.filter fun e ↦ e.1 + e.2.1 = m)
        (Qs.support.filter fun e ↦ m < e.1 + e.2.1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    have hterm : ∀ e : ℕ × ℕ × ℕ × ℕ,
        (Qs e * ((t : ℂ) * z.ofLp 0) ^ e.1 * conj ((t : ℂ) * z.ofLp 0) ^ e.2.1 *
          z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2).re =
        t ^ (e.1 + e.2.1) * (Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
          z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2).re := fun e ↦ by
      rw [map_mul, conj_ofReal, mul_pow, mul_pow]
      have heq : Qs e * ((t : ℂ) ^ e.1 * z.ofLp 0 ^ e.1) *
            ((t : ℂ) ^ e.2.1 * conj (z.ofLp 0) ^ e.2.1) *
            z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2 =
          ((t ^ (e.1 + e.2.1) : ℝ) : ℂ) * (Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
            z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2) := by
        rw [Complex.ofReal_pow, pow_add]; ring
      rw [heq, Complex.re_ofReal_mul]
    congr 1
    · rw [hermitianPart_apply, mixedPolyEval_def, Finsupp.sum, Complex.re_sum, Finset.mul_sum]
      have hsupp : Qm.support = Qs.support.filter (fun e ↦ e.1 + e.2.1 = m) := by
        ext e; simp only [Finsupp.mem_support_iff, Finset.mem_filter, Qm, zDegPart_apply]
        split_ifs with h <;> simp [h]
      rw [hsupp]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hdeg := (Finset.mem_filter.mp he).2
      simpa [Qm, zDegPart_apply, hdeg] using hterm e
    · refine Finset.sum_congr rfl fun e _ ↦ by simpa using hterm e
  -- Step 1: `hermitianPart Qm` is PSH on `ℂ²` (limit of Levi forms as `t → 0^+`).
  have hQm_c2 : ContDiff ℝ 2 (hermitianPart Qm) := (contDiff_hermitianPart Qm).of_le (by simp)
  have hQm_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Qm z : EReal)) univ := by
    rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hQm_c2.contDiffOn]
    intro z _ v
    let ft : ℝ → EuclideanSpace ℂ (Fin 2) → ℝ := fun t w ↦
      hermitianPart Q (WithLp.toLp 2 ![(t : ℂ) * w.ofLp 0, w.ofLp 1])
    have hft_psh : ∀ t : ℝ, 0 < t → 0 ≤ (TauCeti.leviForm (ft t) z v v).re := fun t _ ↦ by
      let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        { toFun := fun w ↦ WithLp.toLp 2 ![(t : ℂ) * w.ofLp 0, w.ofLp 1]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring
          cont := (PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop) }
      have hcomp : ft t = hermitianPart Q ∘ L := rfl
      rw [hcomp, TauCeti.leviForm_comp_apply (g := L)
        ((contDiff_hermitianPart Q).of_le (by simp)).contDiffAt L.contDiff.contDiffAt]
      exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
        ((contDiff_hermitianPart Q).of_le (by simp)).contDiffOn).1 hQ_psh _ (mem_univ _) _
    have hterm_c2 : ∀ e : ℕ × ℕ × ℕ × ℕ, ContDiff ℝ 2 (fun w : EuclideanSpace ℂ (Fin 2) ↦
        (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
          w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) := fun e ↦ by
      have hp : ∀ i : Fin 2, ContDiff ℝ 2 (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp i) :=
        fun i ↦ ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff
      exact Complex.reCLM.contDiff.comp
        ((((contDiff_const.mul ((hp 0).pow e.1)).mul
          ((Complex.conjCLE.contDiff.comp (hp 0)).pow e.2.1)).mul
          ((hp 1).pow e.2.2.1)).mul
          ((Complex.conjCLE.contDiff.comp (hp 1)).pow e.2.2.2))
    have hL_split : ∀ t : ℝ, 0 < t →
        0 ≤ (TauCeti.leviForm (hermitianPart Qm) z v v).re +
          ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
            t ^ (e.1 + e.2.1 - m) *
              (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin 2) ↦
                (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                  w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re := by
      intro t ht
      have hdiv : (fun w ↦ t ^ m * hermitianPart Qm w +
          ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
            t ^ (e.1 + e.2.1) *
              (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) = ft t :=
        funext fun w ↦ (hQs_split t w).symm
      have hadd_sum : ∀ s : Finset (ℕ × ℕ × ℕ × ℕ),
          (TauCeti.leviForm (fun w ↦ ∑ e ∈ s,
            t ^ (e.1 + e.2.1) * (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
              w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re =
          ∑ e ∈ s, t ^ (e.1 + e.2.1) *
            (TauCeti.leviForm (fun w ↦ (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
              w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          have h0 : (fun w : EuclideanSpace ℂ (Fin 2) ↦
              ∑ e ∈ (∅ : Finset (ℕ × ℕ × ℕ × ℕ)), t ^ (e.1 + e.2.1) *
                (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                  w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) =
              (0 : ℝ) • fun _ ↦ (0 : ℝ) := by ext; simp
          rw [h0, TauCeti.leviForm_smul]; simp
        | cons e s he ih =>
          have h1 : ContDiffAt ℝ 2 (fun w ↦ t ^ (e.1 + e.2.1) *
              (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z :=
            contDiffAt_const.mul (hterm_c2 e).contDiffAt
          have h2 : ContDiffAt ℝ 2 (fun w ↦ ∑ e' ∈ s, t ^ (e'.1 + e'.2.1) *
              (Qs e' * w.ofLp 0 ^ e'.1 * conj (w.ofLp 0) ^ e'.2.1 *
                w.ofLp 1 ^ e'.2.2.1 * conj (w.ofLp 1) ^ e'.2.2.2).re) z :=
            ContDiffAt.sum fun e' _ ↦ contDiffAt_const.mul (hterm_c2 e').contDiffAt
          have hfun : (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∑ e' ∈ Finset.cons e s he,
              t ^ (e'.1 + e'.2.1) * (Qs e' * w.ofLp 0 ^ e'.1 * conj (w.ofLp 0) ^ e'.2.1 *
                w.ofLp 1 ^ e'.2.2.1 * conj (w.ofLp 1) ^ e'.2.2.2).re) =
              (fun w : EuclideanSpace ℂ (Fin 2) ↦ t ^ (e.1 + e.2.1) *
                (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                  w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) +
              (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∑ e' ∈ s, t ^ (e'.1 + e'.2.1) *
                (Qs e' * w.ofLp 0 ^ e'.1 * conj (w.ofLp 0) ^ e'.2.1 *
                  w.ofLp 1 ^ e'.2.2.1 * conj (w.ofLp 1) ^ e'.2.2.2).re) := by
            ext w; exact Finset.sum_cons he
          rw [hfun, TauCeti.leviForm_add h1 h2, LinearMap.add_apply, LinearMap.add_apply,
            Complex.add_re, ih, Finset.sum_cons]
          congr 1
          change (TauCeti.leviForm ((t ^ (e.1 + e.2.1)) • fun w ↦ _) z v v).re = _
          rw [TauCeti.leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
            Complex.re_ofReal_mul]
      have h1 : ContDiffAt ℝ 2 (t ^ m • hermitianPart Qm) z :=
        (hQm_c2.contDiffAt).const_smul (t ^ m)
      have h2 : ContDiffAt ℝ 2 (fun w ↦ ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
          t ^ (e.1 + e.2.1) * (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
            w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z :=
        ContDiffAt.sum fun e _ ↦ contDiffAt_const.mul (hterm_c2 e).contDiffAt
      have hnn := hft_psh t ht
      rw [← hdiv] at hnn
      have hsum_eq : (TauCeti.leviForm (t ^ m • hermitianPart Qm + fun w ↦
            ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
              t ^ (e.1 + e.2.1) * (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re =
          t ^ m * ((TauCeti.leviForm (hermitianPart Qm) z v v).re +
            ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
              t ^ (e.1 + e.2.1 - m) *
                (TauCeti.leviForm (fun w ↦ (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                  w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re) := by
        rw [TauCeti.leviForm_add h1 h2, LinearMap.add_apply, LinearMap.add_apply, Complex.add_re,
          TauCeti.leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
          Complex.re_ofReal_mul, hadd_sum, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hlt := (Finset.mem_filter.mp he).2
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
      change 0 ≤ (TauCeti.leviForm (t ^ m • hermitianPart Qm + _) z v v).re at hnn
      rw [hsum_eq] at hnn
      exact nonneg_of_mul_nonneg_right hnn (pow_pos ht m)
    have hlim : Tendsto (fun t : ℝ ↦ (TauCeti.leviForm (hermitianPart Qm) z v v).re +
        ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
          t ^ (e.1 + e.2.1 - m) *
            (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin 2) ↦
              (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re)
        (𝓝[>] (0 : ℝ)) (𝓝 ((TauCeti.leviForm (hermitianPart Qm) z v v).re)) := by
      have h0 : Tendsto (fun t : ℝ ↦
          ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
            t ^ (e.1 + e.2.1 - m) *
              (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin 2) ↦
                (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                  w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦
            ∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
              t ^ (e.1 + e.2.1 - m) *
                (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin 2) ↦
                  (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                    w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re) := by
          fun_prop
        have hzero : (∑ e ∈ Qs.support.filter (fun e ↦ m < e.1 + e.2.1),
            (0 : ℝ) ^ (e.1 + e.2.1 - m) *
              (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin 2) ↦
                (Qs e * w.ofLp 0 ^ e.1 * conj (w.ofLp 0) ^ e.2.1 *
                  w.ofLp 1 ^ e.2.2.1 * conj (w.ofLp 1) ^ e.2.2.2).re) z v v).re) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            have hlt := (Finset.mem_filter.mp he).2
            rw [zero_pow (by omega), zero_mul]
        have ht := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [hzero] at ht
      simpa [add_zero] using tendsto_const_nhds.add h0
    exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hL_split t ht)
  -- Step 2: Along `ζ ↦ (z₀ * exp((2k-m)*ζ), w₀ * exp(-m*ζ))`, `hermitianPart Qm` is independent of
  -- `Re ζ`, `2π`-periodic and convex in `Im ζ`, hence constant!
  have hrot_inv : ∀ (y : ℝ) (z : EuclideanSpace ℂ (Fin 2)),
      mixedPolyEval Qm (WithLp.toLp 2 ![
        z.ofLp 0 * Complex.exp (↑((2 * k - m : ℝ) * y) * I),
        z.ofLp 1 * Complex.exp (↑(-(m : ℝ) * y) * I)]) = mixedPolyEval Qm z := by
    intro y z
    rw [hQm_real, hQm_real]
    congr 1
    let φ : ℂ → ℝ := fun ζ ↦ hermitianPart Qm (WithLp.toLp 2 ![
      z.ofLp 0 * Complex.exp (((2 * k - m : ℕ) : ℂ) * ζ),
      z.ofLp 1 * Complex.exp (-((m : ℕ) : ℂ) * ζ)])
    let γ : ℂ → EuclideanSpace ℂ (Fin 2) := fun ζ ↦ WithLp.toLp 2 ![
      z.ofLp 0 * Complex.exp (((2 * k - m : ℕ) : ℂ) * ζ),
      z.ofLp 1 * Complex.exp (-((m : ℕ) : ℂ) * ζ)]
    have hγ_c2_all : ContDiff ℂ 2 γ := by
      have h0 : ContDiff ℂ 2 (fun ζ : ℂ ↦
          z.ofLp 0 * Complex.exp (((2 * k - m : ℕ) : ℂ) * ζ)) :=
        contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      have h1 : ContDiff ℂ 2 (fun ζ : ℂ ↦
          z.ofLp 1 * Complex.exp (-((m : ℕ) : ℂ) * ζ)) :=
        contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      exact (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1])
    have hφ_hol : ContDiff ℝ 2 φ :=
      hQm_c2.comp (hγ_c2_all.restrict_scalars ℝ)
    have hφ_ind : ∀ ζ : ℂ, φ ζ = φ (↑ζ.im * I) := fun ζ ↦ by
      dsimp only [φ]
      rw [hermitianPart_apply, hermitianPart_apply, mixedPolyEval_def, mixedPolyEval_def,
        Finsupp.sum, Finsupp.sum]
      congr 1
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨heQ, hdm⟩ := hQm_mem e he
      have hdeg := hQs_deg e heQ
      have hd2 : e.2.2.1 + e.2.2.2 = 2 * k - m := by omega
      have hsplit1 : Complex.exp (((2 * k - m : ℕ) : ℂ) * ζ) =
          ((Real.exp ((2 * k - m : ℝ) * ζ.re) : ℝ) : ℂ) *
            Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑ζ.im * I)) := by
        conv_lhs => rw [← Complex.re_add_im ζ]
        rw [mul_add, Complex.exp_add, Complex.ofReal_exp]
        congr 2; push_cast [Nat.cast_sub hm_lt_2k.le]; ring
      have hsplit2 : Complex.exp (-((m : ℕ) : ℂ) * ζ) =
          ((Real.exp (-(m : ℝ) * ζ.re) : ℝ) : ℂ) *
            Complex.exp (-((m : ℕ) : ℂ) * (↑ζ.im * I)) := by
        conv_lhs => rw [← Complex.re_add_im ζ]
        rw [mul_add, Complex.exp_add, Complex.ofReal_exp]
        congr 2; push_cast; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsplit1, hsplit2,
        map_mul, conj_ofReal, mul_pow]
      have hcan : (Real.exp ((2 * k - m : ℝ) * ζ.re) : ℂ) ^ e.1 *
          (Real.exp ((2 * k - m : ℝ) * ζ.re) : ℂ) ^ e.2.1 *
          (Real.exp (-(m : ℝ) * ζ.re) : ℂ) ^ e.2.2.1 *
          (Real.exp (-(m : ℝ) * ζ.re) : ℂ) ^ e.2.2.2 = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← pow_add, hdm,
          mul_assoc (Real.exp ((2 * k - m : ℝ) * ζ.re) ^ m), ← pow_add, hd2,
          ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        have hzero : (m : ℝ) * ((2 * k - m : ℝ) * ζ.re) +
            ((2 * k - m : ℕ) : ℝ) * (-(m : ℝ) * ζ.re) = 0 := by
          push_cast [Nat.cast_sub hm_lt_2k.le]; ring
        rw [hzero, Real.exp_zero, Complex.ofReal_one]
      calc Qm e * (z.ofLp 0 ^ e.1 * ((Real.exp ((2 * k - m : ℝ) * ζ.re) : ℂ) ^ e.1 *
            Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑ζ.im * I)) ^ e.1)) *
          (conj (z.ofLp 0) ^ e.2.1 * ((Real.exp ((2 * k - m : ℝ) * ζ.re) : ℂ) ^ e.2.1 *
            conj (Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑ζ.im * I))) ^ e.2.1)) *
          (z.ofLp 1 ^ e.2.2.1 * ((Real.exp (-(m : ℝ) * ζ.re) : ℂ) ^ e.2.2.1 *
            Complex.exp (-((m : ℕ) : ℂ) * (↑ζ.im * I)) ^ e.2.2.1)) *
          (conj (z.ofLp 1) ^ e.2.2.2 * ((Real.exp (-(m : ℝ) * ζ.re) : ℂ) ^ e.2.2.2 *
            conj (Complex.exp (-((m : ℕ) : ℂ) * (↑ζ.im * I))) ^ e.2.2.2))
          = ((Real.exp ((2 * k - m : ℝ) * ζ.re) : ℂ) ^ e.1 *
              (Real.exp ((2 * k - m : ℝ) * ζ.re) : ℂ) ^ e.2.1 *
              (Real.exp (-(m : ℝ) * ζ.re) : ℂ) ^ e.2.2.1 *
              (Real.exp (-(m : ℝ) * ζ.re) : ℂ) ^ e.2.2.2) *
            (Qm e * (z.ofLp 0 * Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑ζ.im * I))) ^ e.1 *
              conj (z.ofLp 0 * Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑ζ.im * I))) ^ e.2.1 *
              (z.ofLp 1 * Complex.exp (-((m : ℕ) : ℂ) * (↑ζ.im * I))) ^ e.2.2.1 *
              conj (z.ofLp 1 * Complex.exp (-((m : ℕ) : ℂ) * (↑ζ.im * I))) ^ e.2.2.2) := by
            simp only [map_mul, mul_pow]; ring
        _ = _ := by rw [hcan, one_mul]; simp only [map_mul, mul_pow]
    let g : ℝ → ℝ := fun t ↦ φ (↑t * I)
    have hg_c2 : ContDiff ℝ 2 g :=
      hφ_hol.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    have hg_d2_nn : ∀ t : ℝ, 0 ≤ deriv (deriv g) t := by
      intro t
      have hL_nn : 0 ≤ (TauCeti.leviForm φ (↑t * I) 1 1).re := by
        change 0 ≤ (TauCeti.leviForm (hermitianPart Qm ∘ γ) (↑t * I) 1 1).re
        rw [TauCeti.leviForm_comp_apply hQm_c2.contDiffAt hγ_c2_all.contDiffAt]
        exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hQm_c2.contDiffOn).1
          hQm_psh _ (mem_univ _) _
      have hre := TauCeti.re_leviForm_apply φ (↑t * I) 1 1
      have hx0 : (fun s : ℝ ↦ φ (↑t * I + s • (1 : ℂ))) = fun _ ↦ g t := by
        ext s; rw [hφ_ind]; simp [g, Complex.real_smul]
      have hy0 : (fun s : ℝ ↦ φ (↑t * I + s • I)) = fun s ↦ g (t + s) := by
        ext s; dsimp only [g]; congr 1; simp [Complex.real_smul]; ring
      have hdx : fderiv ℝ (fderiv ℝ φ) (↑t * I) 1 1 = 0 := by
        rw [fderiv_fderiv_eq_iteratedDeriv hφ_hol (↑t * I) 1, hx0,
          iteratedDeriv_succ, iteratedDeriv_one]
        simp [deriv_const]
      have hdy : fderiv ℝ (fderiv ℝ φ) (↑t * I) I I = deriv (deriv g) t := by
        rw [fderiv_fderiv_eq_iteratedDeriv hφ_hol (↑t * I) I, hy0,
          iteratedDeriv_succ, iteratedDeriv_one]
        have h1 : deriv (fun s : ℝ ↦ g (t + s)) = fun s ↦ deriv g (t + s) := by
          ext s; simpa [add_comm] using deriv_comp_const_add g t s
        rw [h1]; simpa [add_comm] using deriv_comp_const_add (deriv g) t 0
      rw [show (Complex.I • (1 : ℂ)) = I by simp, hdx, hdy] at hre
      linarith
    have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
      dsimp only [g, φ]
      have h1_per : Complex.exp (((2 * k - m : ℕ) : ℂ) * (2 * Real.pi * I)) = 1 := by
        rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have h2_per : Complex.exp (-((m : ℕ) : ℂ) * (2 * Real.pi * I)) = 1 := by
        rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
          inv_one]
      have h1 : Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑(t + 2 * Real.pi) * I)) =
          Complex.exp (((2 * k - m : ℕ) : ℂ) * (↑t * I)) := by
        rw [show ((2 * k - m : ℕ) : ℂ) * (↑(t + 2 * Real.pi) * I) =
          ((2 * k - m : ℕ) : ℂ) * (↑t * I) + ((2 * k - m : ℕ) : ℂ) * (2 * Real.pi * I) by
            push_cast; ring, Complex.exp_add, h1_per, mul_one]
      have h2 : Complex.exp (-((m : ℕ) : ℂ) * (↑(t + 2 * Real.pi) * I)) =
          Complex.exp (-((m : ℕ) : ℂ) * (↑t * I)) := by
        rw [show -((m : ℕ) : ℂ) * (↑(t + 2 * Real.pi) * I) =
          -((m : ℕ) : ℂ) * (↑t * I) + -((m : ℕ) : ℂ) * (2 * Real.pi * I) by
            push_cast; ring, Complex.exp_add, h2_per, mul_one]
      rw [h1, h2]
    have hg_mono : Monotone (deriv g) := monotone_of_deriv_nonneg
      ((contDiff_deriv_of_two hg_c2).differentiable (by norm_num)) hg_d2_nn
    have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := fun t ↦ by
      have := congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext hg_per)
      simpa [deriv_comp_add_const] using this
    have hg'_const : ∀ t : ℝ, deriv g t = deriv g 0 := fun t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (2 * Real.pi))
      have hlo : -((n : ℝ) * (2 * Real.pi)) ≤ t := by
        have h1 : |t| < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hn
        linarith [(abs_lt.mp h1).1]
      have hhi : t ≤ (n : ℝ) * (2 * Real.pi) := by
        have h1 : |t| < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hn
        linarith [(abs_lt.mp h1).2]
      have hper_n : ∀ s : ℤ, deriv g ((s : ℝ) * (2 * Real.pi)) = deriv g 0 := fun s ↦ by
        simpa [zero_add] using hg'_per.int_mul s 0
      have h1 : deriv g (-((n : ℝ) * (2 * Real.pi))) = deriv g 0 := by
        simpa using hper_n (-(n : ℤ))
      have h2 : deriv g ((n : ℝ) * (2 * Real.pi)) = deriv g 0 := by
        simpa using hper_n (n : ℤ)
      exact le_antisymm ((hg_mono hhi).trans_eq h2) (h1.symm.trans_le (hg_mono hlo))
    have hg'_zero : deriv g 0 = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := deriv g) (a := 0) (b := 2 * Real.pi)
        (fun t _ ↦ (hg_c2.differentiable (by norm_num) t).hasDerivAt)
        ((contDiff_deriv_of_two hg_c2).continuous.intervalIntegrable 0 (2 * Real.pi))
      have heq0 : g (2 * Real.pi) - g 0 = 0 := by
        have := hg_per 0; rw [zero_add] at this; linarith
      rw [heq0] at hftc
      have hcon : ∫ t in (0 : ℝ)..2 * Real.pi, deriv g t = 2 * Real.pi * deriv g 0 := by
        have : ∀ t, deriv g t = deriv g 0 := hg'_const
        simp_rw [this]
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hcon] at hftc
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hftc).resolve_left hpi
    have hg_eq0 : g y = g 0 := is_const_of_deriv_eq_zero (hg_c2.differentiable (by norm_num))
      (fun t ↦ (hg'_const t).trans hg'_zero) y 0
    have hlhs : g y = hermitianPart Qm (WithLp.toLp 2 ![
        z.ofLp 0 * Complex.exp (↑((2 * k - m : ℝ) * y) * I),
        z.ofLp 1 * Complex.exp (↑(-(m : ℝ) * y) * I)]) := by
      dsimp only [g, φ]
      have ha1 : ((2 * k - m : ℕ) : ℂ) * (↑y * I) = ↑((2 * k - m : ℝ) * y) * I := by
        push_cast [Nat.cast_sub hm_lt_2k.le]; ring
      have ha2 : -((m : ℕ) : ℂ) * (↑y * I) = ↑(-(m : ℝ) * y) * I := by
        push_cast; ring
      rw [ha1, ha2]
    have hrhs : g 0 = hermitianPart Qm z := by
      dsimp only [g, φ]
      congr 1; ext i; fin_cases i <;> simp
    rw [← hlhs, ← hrhs, hg_eq0]
  -- Step 3: Extract monomial relation `(e.1 - e.2.1)*(2k-m) = (e.2.2.1 - e.2.2.2)*m` by uniqueness.
  have hmon_rel : ∀ e ∈ Qm.support,
      e.1 * (2 * k - m) = e.2.2.1 * m ∧ e.2.1 * (2 * k - m) = e.2.2.2 * m := by
    intro e he
    obtain ⟨heQ, hdm⟩ := hQm_mem e he
    have hd2 : e.2.2.1 + e.2.2.2 = 2 * k - m := by have := hQs_deg e heQ; omega
    have hphase : ∀ y : ℝ,
        Complex.exp (↑(((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) * y -
          ((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ) * y) * I) = 1 := by
      intro y
      let Qrot' : BivarMixedPoly := Qm.sum fun f c ↦ Finsupp.single f
        (c * Complex.exp (↑(((f.1 : ℤ) - (f.2.1 : ℤ)) * (2 * k - m : ℤ) * y -
          ((f.2.2.1 : ℤ) - (f.2.2.2 : ℤ)) * (m : ℤ) * y) * I))
      have hQrot_eval : ∀ z : EuclideanSpace ℂ (Fin 2),
          mixedPolyEval Qrot' z = mixedPolyEval Qm z := fun z ↦ by
        rw [← hrot_inv y z]
        have hlin : ∀ (s : Finset (ℕ × ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ × ℕ) → BivarMixedPoly),
            mixedPolyEval (∑ a ∈ s, f a) z = ∑ a ∈ s, mixedPolyEval (f a) z := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mixedPolyEval_add, ih]
        dsimp only [Qrot']
        rw [Finsupp.sum, hlin, mixedPolyEval_def, Finsupp.sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [mixedPolyEval_single]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, mul_pow]
        have hc1 : conj (Complex.exp (↑((2 * k - m : ℝ) * y) * I)) =
            Complex.exp (-(↑((2 * k - m : ℝ) * y) * I)) := by
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        have hc2 : conj (Complex.exp (↑(-(m : ℝ) * y) * I)) =
            Complex.exp (-(↑(-(m : ℝ) * y) * I)) := by
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        rw [hc1, hc2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp_eq :
            Complex.exp (↑f.1 * (↑((2 * k - m : ℝ) * y) * I)) *
            Complex.exp (↑f.2.1 * -(↑((2 * k - m : ℝ) * y) * I)) *
            Complex.exp (↑f.2.2.1 * (↑(-(m : ℝ) * y) * I)) *
            Complex.exp (↑f.2.2.2 * -(↑(-(m : ℝ) * y) * I)) =
            Complex.exp (↑(((f.1 : ℤ) - (f.2.1 : ℤ)) * (2 * k - m : ℤ) * y -
              ((f.2.2.1 : ℤ) - (f.2.2.2 : ℤ)) * (m : ℤ) * y) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc Qm f * Complex.exp (↑(((f.1 : ℤ) - (f.2.1 : ℤ)) * (2 * k - m : ℤ) * y -
              ((f.2.2.1 : ℤ) - (f.2.2.2 : ℤ)) * (m : ℤ) * y) * I) *
              z.ofLp 0 ^ f.1 * conj (z.ofLp 0) ^ f.2.1 *
              z.ofLp 1 ^ f.2.2.1 * conj (z.ofLp 1) ^ f.2.2.2
            = (Qm f * z.ofLp 0 ^ f.1 * conj (z.ofLp 0) ^ f.2.1 *
                z.ofLp 1 ^ f.2.2.1 * conj (z.ofLp 1) ^ f.2.2.2) *
              (Complex.exp (↑f.1 * (↑((2 * k - m : ℝ) * y) * I)) *
              Complex.exp (↑f.2.1 * -(↑((2 * k - m : ℝ) * y) * I)) *
              Complex.exp (↑f.2.2.1 * (↑(-(m : ℝ) * y) * I)) *
              Complex.exp (↑f.2.2.2 * -(↑(-(m : ℝ) * y) * I))) := by rw [hexp_eq]; ring
          _ = _ := by ring
      have hdiff0 : Qrot' - Qm = 0 := eq_zero_of_mixedPolyEval_eq_zero fun z ↦ by
        rw [show mixedPolyEval (Qrot' - Qm) z = mixedPolyEval Qrot' z - mixedPolyEval Qm z by
          have := mixedPolyEval_add (Qrot' - Qm) Qm z
          rw [sub_add_cancel] at this; linear_combination -this]
        rw [hQrot_eval z, sub_self]
      have he_eq : Qrot' e = Qm e := sub_eq_zero.mp (congrArg (fun f : BivarMixedPoly ↦ f e) hdiff0)
      have hQrot_e : Qrot' e = Qm e *
          Complex.exp (↑(((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) * y -
            ((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ) * y) * I) := by
        dsimp only [Qrot']
        rw [Finsupp.sum, finsupp_finset_sum_apply, Finset.sum_eq_single e]
        · simp
        · intro b _ hb; exact Finsupp.single_eq_of_ne hb.symm
        · intro hnot; exact absurd he hnot
      rw [hQrot_e] at he_eq
      exact mul_left_cancel₀ (Finsupp.mem_support_iff.mp he) (he_eq.trans (mul_one _).symm)
    set M : ℤ := ((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) -
      ((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ)
    have hM0 : M = 0 := by
      by_contra hne
      have hne_r : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
      have h1 := hphase (Real.pi / (M : ℝ))
      have heq : ↑(((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) * (Real.pi / (M : ℝ)) -
          ((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ) * (Real.pi / (M : ℝ))) * I =
          Real.pi * I := by
        have hM_r : (((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) : ℝ) -
            (((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ) : ℝ) = (M : ℝ) := by
          dsimp only [M]; push_cast; ring
        have : ((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) * (Real.pi / (M : ℝ)) -
            ((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ) * (Real.pi / (M : ℝ)) = Real.pi := by
          calc _ = ((((e.1 : ℤ) - (e.2.1 : ℤ)) * (2 * k - m : ℤ) : ℝ) -
                (((e.2.2.1 : ℤ) - (e.2.2.2 : ℤ)) * (m : ℤ) : ℝ)) * (Real.pi / (M : ℝ)) := by ring
            _ = (M : ℝ) * (Real.pi / (M : ℝ)) := by rw [hM_r]
            _ = Real.pi := by field_simp
        rw [this]
      rw [heq, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    have hdm_z : (e.1 : ℤ) + (e.2.1 : ℤ) = (m : ℤ) := by exact_mod_cast hdm
    have hd2_z : (e.2.2.1 : ℤ) + (e.2.2.2 : ℤ) = (2 * k - m : ℤ) := by
      have : (e.2.2.1 : ℤ) + (e.2.2.2 : ℤ) = ((2 * k - m : ℕ) : ℤ) := by exact_mod_cast hd2
      rw [this, Int.ofNat_sub hm_lt_2k.le]; push_cast; ring
    have hz1 : (e.1 : ℤ) * (2 * k - m : ℤ) = (e.2.2.1 : ℤ) * (m : ℤ) := by
      have h1 : (e.2.1 : ℤ) = (m : ℤ) - (e.1 : ℤ) := by omega
      have h2 : (e.2.2.2 : ℤ) = (2 * k - m : ℤ) - (e.2.2.1 : ℤ) := by omega
      have hM' : M = ((e.1 : ℤ) - ((m : ℤ) - (e.1 : ℤ))) * (2 * k - m : ℤ) -
          ((e.2.2.1 : ℤ) - ((2 * k - m : ℤ) - (e.2.2.1 : ℤ))) * (m : ℤ) := by
        dsimp only [M]; rw [h1, h2]
      linarith [hM0, hM']
    have hn1 : e.1 * (2 * k - m) = e.2.2.1 * m := by
      have : ((e.1 * (2 * k - m) : ℕ) : ℤ) = ((e.2.2.1 * m : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hm_lt_2k.le]; linarith
      exact_mod_cast this
    have hn2 : e.2.1 * (2 * k - m) = e.2.2.2 * m := by
      have hsum1 : e.1 * (2 * k - m) + e.2.1 * (2 * k - m) = m * (2 * k - m) := by
        rw [← add_mul, hdm]
      have hsum2 : e.2.2.1 * m + e.2.2.2 * m = (2 * k - m) * m := by
        rw [← add_mul, hd2]
      linarith [hn1, hsum1, hsum2, mul_comm m (2 * k - m)]
    exact ⟨hn1, hn2⟩
  -- Step 4: Factor `d = gcd m (2*k - m)`, `a = m / d`, `b = (2*k - m) / d`, `Qm = h(z₀^a z₁^b)`.
  let d : ℕ := Nat.gcd m (2 * k - m)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  let a : ℕ := m / d
  let b : ℕ := (2 * k - m) / d
  have hda : d * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m (2 * k - m))
  have hdb : d * b = 2 * k - m := Nat.mul_div_cancel' (Nat.gcd_dvd_right m (2 * k - m))
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hda; omega
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdb; omega
  have hcop : Nat.Coprime a b := by
    simpa [a, b, d] using Nat.coprime_div_gcd_div_gcd hd_pos
  have hexp_fac : ∀ e ∈ Qm.support, ∃ j ∈ Finset.Ico 1 d,
      e = (j * a, (d - j) * a, j * b, (d - j) * b) := by
    intro e he
    have hrel := hmon_rel e he
    obtain ⟨heQ, hdm⟩ := hQm_mem e he
    have hd2 : e.2.2.1 + e.2.2.2 = 2 * k - m := by have := hQs_deg e heQ; omega
    have hmul : e.1 * b = e.2.2.1 * a := by
      have h1 : d * (e.1 * b) = d * (e.2.2.1 * a) := by
        calc d * (e.1 * b) = e.1 * (d * b) := by ring
          _ = e.1 * (2 * k - m) := by rw [hdb]
          _ = e.2.2.1 * m := hrel.1
          _ = e.2.2.1 * (d * a) := by rw [← hda]
          _ = d * (e.2.2.1 * a) := by ring
      exact Nat.eq_of_mul_eq_mul_left hd_pos h1
    have ha_dvd : a ∣ e.1 :=
      hcop.dvd_of_dvd_mul_right ⟨e.2.2.1, hmul.trans (mul_comm _ _)⟩
    obtain ⟨j, hj⟩ := ha_dvd
    have hj_b : e.2.2.1 = j * b := by
      have : a * (j * b) = a * e.2.2.1 := by
        rw [← mul_assoc, ← hj, hmul, mul_comm]
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) this).symm
    have hj_le : j ≤ d := by
      have : a * j ≤ a * d := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega : 0 < a)
    have hq_eq : e.2.1 = (d - j) * a := by
      have h1 : j * a + e.2.1 = d * a := by rw [mul_comm j a, ← hj, hdm, hda]
      have h2 : (d - j) * a + j * a = d * a := by rw [← add_mul, Nat.sub_add_cancel hj_le]
      omega
    have hs_eq : e.2.2.2 = (d - j) * b := by
      have h1 : j * b + e.2.2.2 = d * b := by rw [← hj_b, hd2, hdb]
      have h2 : (d - j) * b + j * b = d * b := by rw [← add_mul, Nat.sub_add_cancel hj_le]
      omega
    have hpf := hQs_pf e heQ
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      subst this; rw [zero_mul] at hj_b; simp [hj, hj_b] at hpf
    have hjd : j < d := by
      by_contra hge; have : d - j = 0 := by omega
      rw [this, zero_mul] at hq_eq hs_eq; simp [hq_eq, hs_eq] at hpf
    refine ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjd⟩, ?_⟩
    rcases e with ⟨p', q', r', s'⟩
    dsimp at hj hj_b hq_eq hs_eq
    refine Prod.ext (by rw [hj, mul_comm]) (Prod.ext hq_eq (Prod.ext hj_b hs_eq))
  let c : ℕ → ℂ := fun j ↦ Qm (j * a, (d - j) * a, j * b, (d - j) * b)
  let h : ℂ → ℝ := fun ζ ↦ univarMixedEval d c ζ
  have hc_sym : ∀ j ∈ Finset.Ico 1 d, c (d - j) = conj (c j) := fun j hj ↦ by
    have hjle : j ≤ d := (Finset.mem_Ico.mp hj).2.le
    have := hQm_sym (j * a, (d - j) * a, j * b, (d - j) * b)
    simpa [c, conjSwap_def, Nat.sub_sub_self hjle] using this
  have hQm_eq_h : ∀ z : EuclideanSpace ℂ (Fin 2),
      hermitianPart Qm z = h (z.ofLp 0 ^ a * z.ofLp 1 ^ b) := by
    intro z
    rw [hermitianPart_apply, mixedPolyEval_def, Finsupp.sum]
    dsimp only [h]
    rw [univarMixedEval_def]
    congr 1
    let emb : ℕ → ℕ × ℕ × ℕ × ℕ := fun j ↦ (j * a, (d - j) * a, j * b, (d - j) * b)
    have hinj : ∀ j₁ ∈ Finset.Ico 1 d, ∀ j₂ ∈ Finset.Ico 1 d, emb j₁ = emb j₂ → j₁ = j₂ := by
      intro j₁ _ j₂ _ heq
      have h1 : j₁ * a = j₂ * a := congrArg Prod.fst heq
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) h1
    have hsub : Qm.support ⊆ (Finset.Ico 1 d).image emb := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := hexp_fac e he
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [Finset.sum_subset hsub (fun e _ hnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hnot]; ring)]
    rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj j₁ hj₁ j₂ hj₂ heq)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [emb, c, map_mul, map_pow, mul_pow, ← pow_mul]
    ring
  -- Step 5: `h` is smooth, `d`-homogeneous, nonzero, and subharmonic on `ℂ`.
  have hh_sm : ContDiff ℝ ∞ h := contDiff_univarMixedEval d c
  have hh_hom : ∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, h (t • ζ) = t ^ d * h ζ := fun t _ ζ ↦
    univarMixedEval_real_smul d c t ζ
  have hh_c2 : ContDiff ℝ 2 h := hh_sm.of_le (by simp)
  have hh_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h ζ : EReal)) univ := by
    rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hh_c2.contDiffOn]
    intro ζ _ v
    have h1 : ∀ w : ℂ, w ≠ 0 → 0 ≤ (TauCeti.leviForm h w 1 1).re := by
      intro w hw
      let z₀ : ℂ := Complex.exp (Complex.log w / (a : ℂ))
      have hz₀_pow : z₀ ^ a = w := by
        dsimp only [z₀]
        rw [← Complex.exp_nat_mul]
        have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ ha_ne, Complex.exp_log hw]
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hw (by rw [← hz₀_pow, h0, zero_pow (by omega)])
      have ha_pow_c2 : ContDiffAt ℂ 2 (fun ξ : ℂ ↦ ξ ^ a) z₀ :=
        (contDiff_id.pow a).contDiffAt
      have hcomp_nn : 0 ≤ (TauCeti.leviForm (fun ξ : ℂ ↦ h (ξ ^ a)) z₀ 1 1).re := by
        let γ : ℂ → EuclideanSpace ℂ (Fin 2) := fun ξ ↦ WithLp.toLp 2 ![ξ, 1]
        have hγ_c2 : ContDiffAt ℂ 2 γ z₀ :=
          ((EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
            fin_cases i
            · exact contDiff_id
            · exact contDiff_const)).contDiffAt
        have heq : (fun ξ : ℂ ↦ h (ξ ^ a)) = hermitianPart Qm ∘ γ := by
          ext ξ; rw [Function.comp_apply, hQm_eq_h]; simp [γ]
        rw [heq, TauCeti.leviForm_comp_apply hQm_c2.contDiffAt hγ_c2]
        exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hQm_c2.contDiffOn).1
          hQm_psh _ (mem_univ _) _
      change 0 ≤ (TauCeti.leviForm (h ∘ fun ξ : ℂ ↦ ξ ^ a) z₀ 1 1).re at hcomp_nn
      rw [TauCeti.leviForm_comp_apply hh_c2.contDiffAt ha_pow_c2] at hcomp_nn
      have hfd : fderiv ℂ (fun ξ : ℂ ↦ ξ ^ a) z₀ 1 = (a : ℂ) * z₀ ^ (a - 1) := by
        rw [(hasDerivAt_pow a z₀).hasFDerivAt.fderiv]
        simp
      rw [hfd, hz₀_pow] at hcomp_nn
      set lam : ℂ := (a : ℂ) * z₀ ^ (a - 1)
      have hlam_ne : lam ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz₀_ne)
      have hsc : (TauCeti.leviForm h w lam lam).re =
          ‖lam‖ ^ 2 * (TauCeti.leviForm h w 1 1).re := by
        conv_lhs => rw [show lam = lam • (1 : ℂ) by simp]
        rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.re_ofReal_mul]
      rw [hsc] at hcomp_nn
      exact nonneg_of_mul_nonneg_right hcomp_nn (sq_pos_of_pos (norm_pos_iff.mpr hlam_ne))
    have hL1 : 0 ≤ (TauCeti.leviForm h ζ 1 1).re := by
      by_cases hζ : ζ = 0
      · subst hζ
        have hd2 : Continuous (fderiv ℝ (fderiv ℝ h)) :=
          (hh_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
        have hcont : Continuous (fun w : ℂ ↦ (TauCeti.leviForm h w 1 1).re) := by
          have hfeq : (fun w : ℂ ↦ (TauCeti.leviForm h w 1 1).re) = fun w ↦
              ((fderiv ℝ (fderiv ℝ h) w 1) 1 + (fderiv ℝ (fderiv ℝ h) w (I • 1)) (I • 1)) / 4 :=
            funext fun w ↦ TauCeti.re_leviForm_apply h w 1 1
          rw [hfeq]
          exact (((hd2.clm_apply continuous_const).clm_apply continuous_const).add
            ((hd2.clm_apply continuous_const).clm_apply continuous_const)).div_const 4
        have hseq : Tendsto (fun t : ℝ ↦ (TauCeti.leviForm h (t : ℂ) 1 1).re)
            (𝓝[>] (0 : ℝ)) (𝓝 ((TauCeti.leviForm h 0 1 1).re)) := by
          have ht := (hcont.comp Complex.continuous_ofReal).continuousAt (x := (0 : ℝ)) |>.tendsto
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            ht.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto hseq (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          h1 (t : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)))
      · exact h1 ζ hζ
    conv_rhs => rw [show v = v • (1 : ℂ) by simp]
    rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg ‖v‖) hL1
  have hc_ne : ∃ j ∈ Finset.Ico 1 d, c j ≠ 0 := by
    by_contra h0; push Not at h0
    have hQm0 : Qm = 0 := by
      ext e
      by_cases he : e ∈ Qm.support
      · obtain ⟨j, hj, rfl⟩ := hexp_fac e he
        exact absurd (h0 j hj) (Finsupp.mem_support_iff.mp he)
      · exact Finsupp.notMem_support_iff.mp he
    exact hQm_ne hQm0
  -- Step 6: Deduce `d = 2 * l` even and `(c l).re > 0` via `univarMixedEval_even_diag_pos`.
  obtain ⟨l, hl_pos, hd_eq, hcl_pos⟩ := univarMixedEval_even_diag_pos hd_pos hc_sym hc_ne hh_psh
  let p : ℕ := l * a
  have h2p_eq_m : 2 * p = m := by
    calc 2 * p = 2 * l * a := by dsimp only [p]; ring
      _ = d * a := by rw [← hd_eq]
      _ = m := hda
  have hp_pos : 1 ≤ p := Nat.mul_pos hl_pos ha_pos
  have h2p_lt : 2 * p < 2 * k := by omega
  have h2p_fac : 2 * p = 2 * l * a := by dsimp only [p]; ring
  have h2k_fac : 2 * k - 2 * p = 2 * l * b := by
    calc 2 * k - 2 * p = 2 * k - m := by rw [h2p_eq_m]
      _ = d * b := hdb.symm
      _ = 2 * l * b := by rw [hd_eq]
  -- Step 7: Explicit remainder, magnitude, and circular-average bounds on `‖z₀‖ ≤ ‖z₁‖`.
  let Srem : Finset (ℕ × ℕ × ℕ × ℕ) := Qs.support.filter (fun e ↦ m < e.1 + e.2.1)
  let C_rem : ℝ := ∑ e ∈ Srem, ‖Qs e‖
  let C_P : ℝ := (∑ j ∈ Finset.Ico 1 d, ‖c j‖) + C_rem
  have hC_rem_nn : 0 ≤ C_rem := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_P_nn : 0 ≤ C_P := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hC_rem_nn
  have hrem_bound : ∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0‖ ≤ ‖z.ofLp 1‖ →
      |hermitianPart Q z - h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)| ≤
        C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) := by
    intro z hz
    have hsplit1 := hQs_split 1 z
    have hz1 : WithLp.toLp 2 ![((1 : ℝ) : ℂ) * z.ofLp 0, z.ofLp 1] = z := by
      ext i; fin_cases i <;> simp
    rw [hz1, one_pow, one_mul] at hsplit1
    have hdiff : hermitianPart Q z - h (z.ofLp 0 ^ a * z.ofLp 1 ^ b) =
        ∑ e ∈ Srem, (Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
          z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2).re := by
      rw [← hQm_eq_h z, hsplit1]; simp [Srem]
    rw [hdiff]
    calc |∑ e ∈ Srem, (Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
            z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2).re|
        ≤ ∑ e ∈ Srem, |(Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
            z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Srem, ‖Qs e‖ * (‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have heQ : e ∈ Qs.support := (Finset.mem_filter.mp he).1
          have hlt : m < e.1 + e.2.1 := (Finset.mem_filter.mp he).2
          have hdeg := hQs_deg e heQ
          have hre := Complex.abs_re_le_norm (Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
            z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2)
          have hnorm : ‖Qs e * z.ofLp 0 ^ e.1 * conj (z.ofLp 0) ^ e.2.1 *
              z.ofLp 1 ^ e.2.2.1 * conj (z.ofLp 1) ^ e.2.2.2‖ =
              ‖Qs e‖ * (‖z.ofLp 0‖ ^ (e.1 + e.2.1) * ‖z.ofLp 1‖ ^ (e.2.2.1 + e.2.2.2)) := by
            simp only [norm_mul, norm_pow, Complex.norm_conj, pow_add]; ring
          refine hre.trans (hnorm ▸ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          have hr1 : 2 * p + 1 ≤ e.1 + e.2.1 := by omega
          have hr2 : (e.1 + e.2.1 - (2 * p + 1)) + (e.2.2.1 + e.2.2.2) = 2 * k - 2 * p - 1 := by
            omega
          calc ‖z.ofLp 0‖ ^ (e.1 + e.2.1) * ‖z.ofLp 1‖ ^ (e.2.2.1 + e.2.2.2)
              = ‖z.ofLp 0‖ ^ (2 * p + 1) *
                  (‖z.ofLp 0‖ ^ (e.1 + e.2.1 - (2 * p + 1)) *
                    ‖z.ofLp 1‖ ^ (e.2.2.1 + e.2.2.2)) := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr1]
            _ ≤ ‖z.ofLp 0‖ ^ (2 * p + 1) *
                  (‖z.ofLp 1‖ ^ (e.1 + e.2.1 - (2 * p + 1)) *
                    ‖z.ofLp 1‖ ^ (e.2.2.1 + e.2.2.2)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _)
                    (pow_nonneg (norm_nonneg _) _)) (pow_nonneg (norm_nonneg _) _)
            _ = ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) := by
                rw [← pow_add, hr2]
      _ = C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) := by
          rw [← Finset.sum_mul, mul_assoc]
  have hP_bound : ∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0‖ ≤ ‖z.ofLp 1‖ →
      |hermitianPart Q z| ≤ C_P * ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
    intro z hz
    have hh_b : |h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)| ≤
        (∑ j ∈ Finset.Ico 1 d, ‖c j‖) *
          ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
      dsimp only [h]
      rw [univarMixedEval_def]
      set ζ := z.ofLp 0 ^ a * z.ofLp 1 ^ b
      have hre : |(∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)).re| ≤
          ∑ j ∈ Finset.Ico 1 d, ‖c j‖ * ‖ζ‖ ^ d := by
        refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ d := (Finset.mem_Ico.mp hj).2.le
        simp only [norm_mul, norm_pow, Complex.norm_conj]
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjle]
      have hζd : ‖ζ‖ ^ d = ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
        dsimp only [ζ]
        rw [norm_mul, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm a d,
          mul_comm b d, hda, hdb, h2p_eq_m]
      calc |(∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)).re|
          ≤ ∑ j ∈ Finset.Ico 1 d, ‖c j‖ * ‖ζ‖ ^ d := hre
        _ = (∑ j ∈ Finset.Ico 1 d, ‖c j‖) * ‖ζ‖ ^ d := (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [hζd, mul_assoc]
    have hpow_le : ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) ≤
        ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
      have h1 : 2 * k - 2 * p = (2 * k - 2 * p - 1) + 1 := by omega
      rw [pow_succ, mul_assoc, h1, pow_succ]
      calc ‖z.ofLp 0‖ ^ (2 * p) * (‖z.ofLp 0‖ * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1))
          ≤ ‖z.ofLp 0‖ ^ (2 * p) * (‖z.ofLp 1‖ * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (pow_nonneg (norm_nonneg _) _))
              (pow_nonneg (norm_nonneg _) _)
        _ = ‖z.ofLp 0‖ ^ (2 * p) * (‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) * ‖z.ofLp 1‖) := by ring
    calc |hermitianPart Q z|
        = |(hermitianPart Q z - h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)) +
            h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)| := by ring_nf
      _ ≤ |hermitianPart Q z - h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)| +
            |h (z.ofLp 0 ^ a * z.ofLp 1 ^ b)| := abs_add_le _ _
      _ ≤ C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) +
            (∑ j ∈ Finset.Ico 1 d, ‖c j‖) *
              ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) :=
          add_le_add (hrem_bound z hz) hh_b
      _ ≤ C_rem * (‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)) +
            (∑ j ∈ Finset.Ico 1 d, ‖c j‖) *
              ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
          linarith [mul_le_mul_of_nonneg_left hpow_le hC_rem_nn]
      _ = C_P * ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by dsimp only [C_P]; ring
  have hu_bound : ∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0‖ ≤ ‖z.ofLp 1‖ →
      |hermitianPart (circAvgPoly k Q) z -
        (c l).re * ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)| ≤
        C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) := by
    intro z hz
    set w0 : ℂ := primRoot2k k
    have havg_h : (1 / (2 * k : ℝ)) * ∑ s ∈ Finset.range (2 * k),
        h ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) =
        (c l).re * ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
      set ζ : ℂ := z.ofLp 0 ^ a * z.ofLp 1 ^ b
      have hsum_c : ∑ s ∈ Finset.range (2 * k),
          (∑ j ∈ Finset.Ico 1 (2 * l),
            c j * ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ j *
              conj ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ (2 * l - j)) =
          ((2 * k : ℕ) : ℂ) * (c l * (((‖ζ‖ ^ (2 * l) : ℝ) : ℂ))) := by
        have hmon : ∀ (s : ℕ) (j : ℕ), j ∈ Finset.Ico 1 (2 * l) →
            c j * ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ j *
              conj ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ (2 * l - j) =
            (c j * ζ ^ j * conj ζ ^ (2 * l - j)) *
              Complex.exp ((((((2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ) : ℤ) : ℝ) *
                (2 * Real.pi / ((2 * k : ℕ) : ℝ)) : ℝ) : ℂ) * I) ^ s := by
          intro s j hj
          have hjle : j ≤ 2 * l := (Finset.mem_Ico.mp hj).2.le
          have harg : (w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b =
              w0 ^ (s * (a + b)) * ζ := by
            dsimp only [ζ]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            calc w0 ^ (s * a) * z.ofLp 0 ^ a * (w0 ^ (s * b) * z.ofLp 1 ^ b)
                = (w0 ^ (s * a) * w0 ^ (s * b)) * (z.ofLp 0 ^ a * z.ofLp 1 ^ b) := by ring
              _ = _ := by rw [← pow_add, ← mul_add]
          rw [harg, map_mul, mul_pow (w0 ^ (s * (a + b))) ζ j,
            mul_pow (conj (w0 ^ (s * (a + b)))) (conj ζ) (2 * l - j)]
          have hωc : conj w0 = Complex.exp (-(↑(2 * Real.pi / (2 * k : ℝ)) * I)) := by
            have hw1 : w0 = Complex.exp (↑(2 * Real.pi / (2 * k : ℝ)) * I) := by
              have h := primRoot2k_pow_eq_exp k 1
              rw [pow_one] at h
              exact h.trans (by congr 1; push_cast; ring)
            rw [hw1, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
            congr 1; ring
          have hphase : (w0 ^ (s * (a + b))) ^ j * conj (w0 ^ (s * (a + b))) ^ (2 * l - j) =
              Complex.exp ((((((2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ) : ℤ) : ℝ) *
                (2 * Real.pi / ((2 * k : ℕ) : ℝ)) : ℝ) : ℂ) * I) ^ s := by
            rw [map_pow, ← pow_mul, ← pow_mul, hωc,
              primRoot2k_pow_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
              ← Complex.exp_add]
            congr 1; push_cast [Nat.cast_sub hjle]; ring
          calc c j * ((w0 ^ (s * (a + b))) ^ j * ζ ^ j) *
                (conj (w0 ^ (s * (a + b))) ^ (2 * l - j) * conj ζ ^ (2 * l - j))
              = (c j * ζ ^ j * conj ζ ^ (2 * l - j)) *
                ((w0 ^ (s * (a + b))) ^ j * conj (w0 ^ (s * (a + b))) ^ (2 * l - j)) := by ring
            _ = _ := by rw [hphase]
        have hrw : ∑ s ∈ Finset.range (2 * k),
            ∑ j ∈ Finset.Ico 1 (2 * l),
              c j * ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ j *
                conj ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ (2 * l - j) =
            ∑ j ∈ Finset.Ico 1 (2 * l),
              (c j * ζ ^ j * conj ζ ^ (2 * l - j)) *
                ∑ s ∈ Finset.range (2 * k),
                  Complex.exp ((((((2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ) : ℤ) : ℝ) *
                    (2 * Real.pi / ((2 * k : ℕ) : ℝ)) : ℝ) : ℂ) * I) ^ s := by
          rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j hj ↦ hmon s j hj]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hrw]
        have hkl : 2 * l * (a + b) = 2 * k := by rw [mul_add, ← h2p_fac, ← h2k_fac]; omega
        have hgeom : ∀ j ∈ Finset.Ico 1 (2 * l),
            ∑ s ∈ Finset.range (2 * k),
              Complex.exp ((((((2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ) : ℤ) : ℝ) *
                (2 * Real.pi / ((2 * k : ℕ) : ℝ)) : ℝ) : ℂ) * I) ^ s =
            if j = l then ((2 * k : ℕ) : ℂ) else 0 := by
          intro j hj
          have hj1 := (Finset.mem_Ico.mp hj).1
          have hj2 := (Finset.mem_Ico.mp hj).2
          have habs : |(2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ)| < ((2 * k : ℕ) : ℤ) := by
            rw [abs_lt]
            have hklz : 2 * (l : ℤ) * ((a + b : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) := by
              exact_mod_cast hkl
            have hab_pos : (0 : ℤ) < ((a + b : ℕ) : ℤ) := by omega
            refine ⟨?_, ?_⟩
            · rw [← hklz, ← neg_mul]
              exact mul_lt_mul_of_pos_right (by omega) hab_pos
            · rw [← hklz]
              exact mul_lt_mul_of_pos_right (by omega) hab_pos
          rw [geom_sum_exp_root (N := 2 * k) (by omega)
            ((2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ)) habs]
          have hiff : (2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ) = 0 ↔ j = l := by
            constructor
            · intro h0
              have := (mul_eq_zero.mp h0).resolve_right (by omega : ((a + b : ℕ) : ℤ) ≠ 0)
              omega
            · intro rfl; ring
          by_cases hjl : j = l
          · simp [hjl]
          · have hne : (2 * (j : ℤ) - 2 * (l : ℤ)) * ((a + b : ℕ) : ℤ) ≠ 0 :=
              fun h0 ↦ hjl (hiff.mp h0)
            simp only [hne, hjl, ite_false]
        rw [Finset.sum_eq_single l]
        · rw [hgeom l (Finset.mem_Ico.mpr ⟨hl_pos, by omega⟩)]
          simp only [ite_true]
          have hpow : ζ ^ l * conj ζ ^ (2 * l - l) = ((‖ζ‖ ^ (2 * l) : ℝ) : ℂ) := by
            rw [show 2 * l - l = l by omega, ← mul_pow, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
          linear_combination ((2 * k : ℕ) : ℂ) * c l * hpow
        · intro j hj hjl; simp only [hgeom j hj, hjl, ite_false, mul_zero]
        · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hl_pos, by omega⟩) hnot
      have hre := congrArg Complex.re hsum_c
      rw [Complex.re_sum] at hre
      have hsum_h : ∑ s ∈ Finset.range (2 * k),
          h ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) =
          (2 * k : ℝ) * ((c l).re * ‖ζ‖ ^ (2 * l)) := by
        have hlhs : ∑ s ∈ Finset.range (2 * k),
            h ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) =
            ∑ s ∈ Finset.range (2 * k),
              (∑ j ∈ Finset.Ico 1 (2 * l),
                c j * ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ j *
                  conj ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b) ^ (2 * l - j)).re := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [h]; rw [univarMixedEval_def, hd_eq]
        rw [hlhs, hre]
        have hrhs : (((2 * k : ℕ) : ℂ) * (c l * ((‖ζ‖ ^ (2 * l) : ℝ) : ℂ))).re =
            (2 * k : ℝ) * ((c l).re * ‖ζ‖ ^ (2 * l)) := by
          have : ((2 * k : ℕ) : ℂ) * (c l * ((‖ζ‖ ^ (2 * l) : ℝ) : ℂ)) =
              (((2 * k : ℝ) * ‖ζ‖ ^ (2 * l) : ℝ) : ℂ) * c l := by push_cast; ring
          rw [this, Complex.re_ofReal_mul]; ring
        exact hrhs
      rw [hsum_h]
      have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
      have hζnorm : ‖ζ‖ ^ (2 * l) = ‖z.ofLp 0‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p) := by
        dsimp only [ζ]
        rw [norm_mul, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul,
          mul_comm a (2 * l), mul_comm b (2 * l), ← h2p_fac, ← h2k_fac]
      rw [hζnorm]; field_simp [h2k_ne]
    rw [hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg z, ← havg_h, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * k : ℝ))]
    calc (1 / (2 * k : ℝ)) * |∑ s ∈ Finset.range (2 * k),
            (hermitianPart Q (w0 ^ s • z) -
              h ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b))|
        ≤ (1 / (2 * k : ℝ)) * ∑ s ∈ Finset.range (2 * k),
            |hermitianPart Q (w0 ^ s • z) -
              h ((w0 ^ s * z.ofLp 0) ^ a * (w0 ^ s * z.ofLp 1) ^ b)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (2 * k : ℝ)) * ∑ _s ∈ Finset.range (2 * k),
            (C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
          have hnorm_w0 : ‖w0 ^ s‖ = 1 := by rw [norm_pow, norm_primRoot2k, one_pow]
          have hn0 : ‖(w0 ^ s • z).ofLp 0‖ = ‖z.ofLp 0‖ := by
            simp [PiLp.smul_apply, smul_eq_mul, hnorm_w0]
          have hn1 : ‖(w0 ^ s • z).ofLp 1‖ = ‖z.ofLp 1‖ := by
            simp [PiLp.smul_apply, smul_eq_mul, hnorm_w0]
          have hle : ‖(w0 ^ s • z).ofLp 0‖ ≤ ‖(w0 ^ s • z).ofLp 1‖ := by rw [hn0, hn1]; exact hz
          have h1 := hrem_bound (w0 ^ s • z) hle
          rw [hn0, hn1] at h1
          simpa only [PiLp.smul_apply, smul_eq_mul] using h1
      _ = C_rem * ‖z.ofLp 0‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
          push_cast; field_simp [h2k_ne]
  refine ⟨p, l, a, b, h, c, C_rem, C_P, hp_pos, h2p_lt, hl_pos, ha_pos, hb_pos,
    h2p_fac, h2k_fac, hcop, hcl_pos, hC_rem_nn, hC_P_nn,
    fun ζ ↦ by dsimp only [h]; rw [hd_eq],
    fun z ↦ by rw [h2p_eq_m]; exact hQm_eq_h z,
    fun j hj ↦ by rw [← hd_eq]; exact hc_sym j (by rwa [hd_eq]),
    hh_sm, fun t ht ζ ↦ by rw [← hd_eq]; exact hh_hom t ht ζ, hh_psh,
    fun r hr ↦ ?_, hrem_bound, hP_bound, hu_bound⟩
  ext e
  simp only [zDegPart_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hdeg
  · by_contra hne
    have hmem : e ∈ Qs.support := Finsupp.mem_support_iff.mpr hne
    have := hm_le e hmem
    omega
  · rfl

/-- Local structure theorem at any harmonic slope `α : ℂ` (`u (α, 1) = 0`), obtained by shearing
`{z₀ = α z₁}` to `{z₀ = 0}` via `linearPullbackBivar 1 α 0 1 Q`. -/
theorem leading_term_at_slope {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    {α : ℂ} (hα : hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![α, 1]) = 0) :
    ∃ (p l a b : ℕ) (h : ℂ → ℝ) (c : ℕ → ℂ) (C_rem C_P : ℝ),
      1 ≤ p ∧ 2 * p < 2 * k ∧ 1 ≤ l ∧ 1 ≤ a ∧ 1 ≤ b ∧
      2 * p = 2 * l * a ∧ 2 * k - 2 * p = 2 * l * b ∧
      Nat.Coprime a b ∧ 0 < (c l).re ∧ 0 ≤ C_rem ∧ 0 ≤ C_P ∧
      (∀ ζ, h ζ = univarMixedEval (2 * l) c ζ) ∧
      (∀ j ∈ Finset.Ico 1 (2 * l), c (2 * l - j) = conj (c j)) ∧
      ContDiff ℝ ∞ h ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, h (t • ζ) = t ^ (2 * l) * h ζ) ∧
      IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h ζ : EReal)) univ ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
        |hermitianPart Q z - h ((z.ofLp 0 - α * z.ofLp 1) ^ a * z.ofLp 1 ^ b)| ≤
          C_rem * ‖z.ofLp 0 - α * z.ofLp 1‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
        |hermitianPart Q z| ≤
          C_P * ‖z.ofLp 0 - α * z.ofLp 1‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)) ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), ‖z.ofLp 0 - α * z.ofLp 1‖ ≤ ‖z.ofLp 1‖ →
        |hermitianPart (circAvgPoly k Q) z -
          (c l).re * ‖z.ofLp 0 - α * z.ofLp 1‖ ^ (2 * p) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p)| ≤
          C_rem * ‖z.ofLp 0 - α * z.ofLp 1‖ ^ (2 * p + 1) * ‖z.ofLp 1‖ ^ (2 * k - 2 * p - 1)) := by
  let Qα : BivarMixedPoly := linearPullbackBivar 1 α 0 1 Q
  let L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0 + α * z.ofLp 1, z.ofLp 1]
      invFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0 - α * z.ofLp 1, z.ofLp 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring
      left_inv := fun z ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop) }
  have hQα_eq : hermitianPart Qα = hermitianPart Q ∘ L := by
    ext z
    rw [Function.comp_apply, hermitianPart_linearPullbackBivar]
    congr 1; ext i; fin_cases i <;> simp [L]
  have hQα_pf : IsPluriharmonicFreeBivarPoly Qα :=
    linearPullbackBivar_isPluriharmonicFree 1 α 0 1 hQ_pf
  have hQα_deg : ∀ a ∈ Qα.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k :=
    linearPullbackBivar_deg 1 α 0 1 hQ_deg
  have hQα_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Qα z : EReal)) univ := by
    have hcomp : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q (L z) : EReal)) univ :=
      (hQ_psh.comp_continuousLinearMap L.toContinuousLinearMap).mono (subset_univ _)
    exact hcomp.congr fun z _ ↦ by dsimp only; rw [hQα_eq]; rfl
  have hQα_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Qα) := by
    rw [hQα_eq]
    exact fun hc ↦ hQ_nc (hasHomogeneousHolomorphicHarmonicCurve_comp_equiv L hc)
  have hvan : ∀ w : ℂ, hermitianPart Qα (WithLp.toLp 2 ![0, w]) = 0 := by
    have hv_ne : (WithLp.toLp 2 ![α, 1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
      intro h0; have := congrArg (fun x ↦ x.ofLp 1) h0; simp at this
    have hharm : IsHarmonicOnComplexLine 2 (hermitianPart Q) (WithLp.toLp 2 ![α, 1]) :=
      (isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero hk hQ_pf hQ_deg hQ_psh hv_ne).2 hα
    intro w
    rw [hQα_eq, Function.comp_apply]
    have hLw : L (WithLp.toLp 2 ![0, w]) = w • WithLp.toLp 2 ![α, 1] := by
      ext i; fin_cases i <;> simp [L, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hLw]
    exact hermitianPart_smul_eq_zero_of_isHarmonic hk hQ_pf hQ_deg hharm w
  obtain ⟨p, l, a, b, h, c, C_rem, C_P, hp, h2p, hl, ha, hb, hf1, hf2, hcop, hcl, hCr, hCP,
    hh_def, _, hc_sym, hh_sm, hh_hom, hh_psh, _, hrem, hPb, hub⟩ :=
    leading_term_at_coordZero hk hQα_pf hQα_deg hQα_psh hQα_nc hvan
  have hLsymm0 : ∀ z : EuclideanSpace ℂ (Fin 2),
      (L.symm z).ofLp 0 = z.ofLp 0 - α * z.ofLp 1 := fun _ ↦ rfl
  have hLsymm1 : ∀ z : EuclideanSpace ℂ (Fin 2), (L.symm z).ofLp 1 = z.ofLp 1 := fun _ ↦ rfl
  have hshift : ∀ z : EuclideanSpace ℂ (Fin 2),
      hermitianPart Qα (L.symm z) = hermitianPart Q z := fun z ↦ by
    rw [hQα_eq, Function.comp_apply, L.apply_symm_apply]
  have hushift : ∀ z : EuclideanSpace ℂ (Fin 2),
      hermitianPart (circAvgPoly k Qα) (L.symm z) = hermitianPart (circAvgPoly k Q) z := fun z ↦ by
    rw [hermitianPart_circAvgPoly_linearPullbackBivar hk 1 α 0 1 hQ_pf hQ_deg]
    congr 1; ext i; fin_cases i
    · simp [hLsymm0, hLsymm1]
    · simp [hLsymm1]
  refine ⟨p, l, a, b, h, c, C_rem, C_P, hp, h2p, hl, ha, hb, hf1, hf2, hcop, hcl, hCr, hCP,
    hh_def, hc_sym, hh_sm, hh_hom, hh_psh, ?_, ?_, ?_⟩
  · intro z hz
    have hle : ‖(L.symm z).ofLp 0‖ ≤ ‖(L.symm z).ofLp 1‖ := by rw [hLsymm0, hLsymm1]; exact hz
    have h1 := hrem (L.symm z) hle
    rwa [hshift z, hLsymm0, hLsymm1] at h1
  · intro z hz
    have hle : ‖(L.symm z).ofLp 0‖ ≤ ‖(L.symm z).ofLp 1‖ := by rw [hLsymm0, hLsymm1]; exact hz
    have h1 := hPb (L.symm z) hle
    rwa [hshift z, hLsymm0, hLsymm1] at h1
  · intro z hz
    have hle : ‖(L.symm z).ofLp 0‖ ≤ ‖(L.symm z).ofLp 1‖ := by rw [hLsymm0, hLsymm1]; exact hz
    have h1 := hub (L.symm z) hle
    rwa [hushift z, hLsymm0, hLsymm1] at h1

/-- If `u (1, 0) > 0` and `P` has no homogeneous holomorphic harmonic level curve, then there are
only finitely many harmonic complex lines `{α : ℂ | u (α, 1) = 0}`. -/
theorem finite_harmonic_slopes {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q))
    (hu_pos : 0 < hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![1, 0])) :
    ∃ (r : ℕ) (α : Fin r → ℂ), Function.Injective α ∧
      ∀ w : ℂ, hermitianPart (circAvgPoly k Q) (WithLp.toLp 2 ![w, 1]) = 0 ↔
        ∃ j : Fin r, w = α j := by
  let u : EuclideanSpace ℂ (Fin 2) → ℝ := hermitianPart (circAvgPoly k Q)
  let Z : Set ℂ := {w : ℂ | u (WithLp.toLp 2 ![w, 1]) = 0}
  have hu_cont : Continuous u := (contDiff_hermitianPart (circAvgPoly k Q)).continuous
  have hZ_closed : IsClosed Z := by
    have hf : Continuous (fun w : ℂ ↦ u (WithLp.toLp 2 ![w, 1])) :=
      hu_cont.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))
    exact isClosed_singleton.preimage hf
  -- Step 1: Boundedness of `Z` from `u (1, 0) > 0`.
  have hZ_bdd : ∃ R : ℝ, Z ⊆ closedBall 0 R := by
    have hopen : IsOpen {z : EuclideanSpace ℂ (Fin 2) | 0 < u z} :=
      isOpen_Ioi.preimage hu_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (WithLp.toLp 2 ![1, 0]) hu_pos
    refine ⟨1 / ε + 1, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have h1 : 1 / ε < ‖w‖ := by linarith
    have hw_pos : 0 < ‖w‖ := lt_trans (div_pos one_pos hε) h1
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hdist : dist (WithLp.toLp 2 ![1, w⁻¹] : EuclideanSpace ℂ (Fin 2))
        (WithLp.toLp 2 ![1, 0]) < ε := by
      rw [dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 ![1, w⁻¹] : EuclideanSpace ℂ (Fin 2)) -
          WithLp.toLp 2 ![1, 0]‖ = ‖w⁻¹‖ := by
        have h1 := EuclideanSpace.norm_eq
          ((WithLp.toLp 2 ![1, w⁻¹] : EuclideanSpace ℂ (Fin 2)) - WithLp.toLp 2 ![1, 0])
        rw [h1, Fin.sum_univ_two]
        simp [Real.sqrt_sq (norm_nonneg _)]
      rw [hsq, norm_inv]
      exact (inv_lt_comm₀ hε hw_pos).mp (by simpa [one_div] using h1)
    have hpos_inv : 0 < u (WithLp.toLp 2 ![1, w⁻¹]) := hball hdist
    have hsm : (WithLp.toLp 2 ![w, 1] : EuclideanSpace ℂ (Fin 2)) =
        w • WithLp.toLp 2 ![1, w⁻¹] := by
      ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel₀ hw_ne]
    have hpos_w : 0 < u (WithLp.toLp 2 ![w, 1]) := by
      dsimp only [u] at hpos_inv ⊢
      rw [hsm, hermitianPart_circAvgPoly_smul]
      exact mul_pos (pow_pos hw_pos _) hpos_inv
    have : u (WithLp.toLp 2 ![w, 1]) = 0 := hw
    linarith
  -- Step 2: Compactness of `Z`.
  obtain ⟨R, hZR⟩ := hZ_bdd
  have hZ_cpt : IsCompact Z := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hZ_closed hZR
  -- Step 3: Isolation of every point of `Z` from `leading_term_at_slope`.
  have hZ_iso : ∀ α ∈ Z, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ball α δ, w ∈ Z → w = α := by
    intro α hα
    obtain ⟨p, l, a, b, h, c, C_rem, C_P, hp, h2p, hl, ha, hb, hf1, hf2, hcop, hcl, hCr, hCP,
      _, _, _, _, _, _, _, hub⟩ := leading_term_at_slope hk hQ_pf hQ_deg hQ_psh hQ_nc hα
    let δ : ℝ := min 1 ((c l).re / (C_rem + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hcl (by linarith))
    refine ⟨δ, hδ, fun w hw hwZ ↦ ?_⟩
    by_contra hne
    have hdist : ‖w - α‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hle1 : ‖w - α‖ ≤ 1 := (hdist.trans_le (min_le_left _ _)).le
    have hpos_d : 0 < ‖w - α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hbound := hub (WithLp.toLp 2 ![w, 1]) (by simpa using hle1)
    have hzw0 : u (WithLp.toLp 2 ![w, 1]) = 0 := hwZ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, norm_one, one_pow,
      mul_one] at hbound
    change |u (WithLp.toLp 2 ![w, 1]) - (c l).re * ‖w - α‖ ^ (2 * p)| ≤
      C_rem * ‖w - α‖ ^ (2 * p + 1) at hbound
    rw [hzw0, zero_sub, abs_neg, abs_of_pos (mul_pos hcl (pow_pos hpos_d _)), pow_succ] at hbound
    have h1 : (c l).re ≤ C_rem * ‖w - α‖ := by
      have hmul : (c l).re * ‖w - α‖ ^ (2 * p) ≤ (C_rem * ‖w - α‖) * ‖w - α‖ ^ (2 * p) := by
        linarith
      exact le_of_mul_le_mul_right hmul (pow_pos hpos_d _)
    have h2 : ‖w - α‖ < (c l).re / (C_rem + 1) := hdist.trans_le (min_le_right _ _)
    have h3 : (C_rem + 1) * ‖w - α‖ < (c l).re := by
      rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < C_rem + 1), mul_comm] at h2
    nlinarith
  -- Step 4: Compactness + isolation ⇒ `Z` is finite.
  have hZ_fin : Z.Finite := by
    choose δ hδ_pos hδ_iso using fun α : Z ↦ hZ_iso α.1 α.2
    have hcov : Z ⊆ ⋃ α : Z, ball α.1 (δ α) := fun w hw ↦
      Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hδ_pos ⟨w, hw⟩)⟩
    obtain ⟨s, hs⟩ := hZ_cpt.elim_finite_subcover (fun α : Z ↦ ball α.1 (δ α))
      (fun _ ↦ Metric.isOpen_ball) hcov
    refine Set.Finite.subset (s.image Subtype.val).finite_toSet fun w hw ↦ ?_
    obtain ⟨α, hαs, hwb⟩ := Set.mem_iUnion₂.mp (hs hw)
    have hweq : w = α.1 := hδ_iso α w hwb hw
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨α, hαs, hweq.symm⟩)
  let S : Finset ℂ := hZ_fin.toFinset
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨S.card, fun j ↦ (e.symm j).1, ?_, fun w ↦ ?_⟩
  · intro j₁ j₂ heq
    exact e.symm.injective (Subtype.ext heq)
  · constructor
    · intro hw
      have hwS : w ∈ S := hZ_fin.mem_toFinset.mpr hw
      exact ⟨e ⟨w, hwS⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact hZ_fin.mem_toFinset.mp (e.symm j).2

end HarmonicLineLocal

end Complex
