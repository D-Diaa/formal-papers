module

public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.LandauPoleSynthesis

import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Shifted `Sym¹` Continuation, `2-4-1-2` Bounds, and Level-One Theta `WeakFEPair`

This leaf establishes three analytic bridges supporting the headline Rankin edge non-vanishing
synthesis (Rankin 1939, Selberg 1940, and Iwaniec 1997, Chapters 5 and 13):

1. **Shifted `Sym¹` `LSeries` Continuation (`LSeriesSummable_and_eq_shiftedSymmOne`)**:
   Whenever `abscissaOfAbsConv (g.symmPowerCoeff 1) ≤ 1`, the vertically shifted sequence
   `n ↦ g.symmPowerCoeff 1 n * n^{-iu}` converges absolutely on `{1 < w.re}` and equals
   `ModularForm.L hk g.toCuspForm (w + iu + (k - 1) / 2)`.
2. **Deligne-Regime `2-4-1-2` Real-Axis Norm Lower Bound (`one_le_norm_scaled_twoFourOneTwo`)**:
   Under `HasDeligneGoodPrimeBound`, comparing `LSeries (auxTwoFourOneTwoLogCoeff f t) σ ≥ 0`
   termwise against the global logarithmic sum of
   `ζ(σ)^2 * L(σ + it + (k - 1)/2, f)^4 * R_f(σ) * L(σ + 2it, χ_f)^2` bounds all ramified prime
   powers uniformly by the summable `σ, t`-independent geometric tail `badPrimeTailWeight N`,
   yielding `1 ≤ ‖(C_N * ζ(σ))^2 * L(σ + it + (k - 1)/2, f)^4 * R_f(σ) * L(σ + 2it, χ_f)^2‖`
   across `1 < σ` without any meromorphic continuation of `R_f`.
3. **Sub-Exponential Cusp-Theta Decay and `levelOneThetaWeakFEPair`**:
   Balancing exponential cuspidal decay against Montgomery's Jacobi-theta tail via AM--GM proves
   `levelOneThetaIntegral f t - levelOnePeterssonSelf f = O(t ^ r)` as `t → ∞` for every `r : ℝ`,
   packaging `levelOneThetaIntegral f` into `levelOneThetaWeakFEPair f : WeakFEPair ℂ`.

## References

- R. A. Rankin (1939), *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35**, 357--372.
- A. Selberg (1940), *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der
  Modulformen nahe verbunden ist*, Arch. Math. Naturvid. **43**, 47--50.
- H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics
  **17**, American Mathematical Society, Chapters 5 and 13.
-/

@[expose] public section

open Asymptotics Complex CongruenceSubgroup Filter Finset HeckeRing.GL2
open Matrix.SpecialLinearGroup ModularSymbols.LandauDirichlet Set
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.zeta ComplexOrder LSeries.notation MatrixGroups ModularForm Topology

namespace ModularSymbols.RankinEdge.RealAsymptotic

/-! ### 1. Vertically Shifted `Sym¹` `LSeries` Identification on `1 < w.re` -/

section ShiftedSymmOne

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Whenever `0 < k` and `abscissaOfAbsConv (g.symmPowerCoeff 1) ≤ 1`, the vertically shifted
sequence `n ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * u))` is `LSeriesSummable` on `{1 < w.re}`
and sums to `ModularForm.L hk g.toCuspForm (w + I * u + ((k : ℂ) - 1) / 2)`. -/
theorem LSeriesSummable_and_eq_shiftedSymmOne (g : Newform N k) (hk : 0 < k)
    (habsc : LSeries.abscissaOfAbsConv (g.symmPowerCoeff 1) ≤ 1) (u : ℝ)
    {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun n : ℕ ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * (u : ℂ)))) w ∧
      LSeries (fun n : ℕ ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * (u : ℂ)))) w =
        ModularForm.L hk g.toCuspForm (w + I * (u : ℂ) + ((k : ℂ) - 1) / 2) := by
  have hterm_eq (n : ℕ) :
      LSeries.term (fun m : ℕ ↦ g.symmPowerCoeff 1 m * (m : ℂ) ^ (-(I * (u : ℂ)))) w n =
        LSeries.term (g.symmPowerCoeff 1) (w + I * (u : ℂ)) n :=
    TauCeti.LSeries.term_mul_natCast_cpow_neg (g.symmPowerCoeff 1) (I * (u : ℂ)) w n
  have hw_re : 1 < (w + I * (u : ℂ)).re := by
    have hi : (I * (u : ℂ)).re = 0 := by simp [Complex.I_re, Complex.I_im]
    rw [add_re, hi, add_zero]
    exact hw
  have hsum_sym : LSeriesSummable (g.symmPowerCoeff 1) (w + I * (u : ℂ)) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habsc.trans_lt (by exact_mod_cast hw_re))
  have hsum : LSeriesSummable (fun m : ℕ ↦ g.symmPowerCoeff 1 m * (m : ℂ) ^ (-(I * (u : ℂ)))) w :=
    hsum_sym.congr fun n ↦ (hterm_eq n).symm
  refine ⟨hsum, ?_⟩
  rw [LSeries, tsum_congr hterm_eq, ← LSeries,
    CuspBridge.LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one g hk habsc hw_re]
  congr 1

/-- Unconditionally (without Deligne's bound), the vertically shifted `Sym¹` sequence
`n ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * u))` is `LSeriesSummable` on `3 / 2 < w.re`. -/
theorem LSeriesSummable_shiftedSymmOne_of_three_halves_lt_re (g : Newform N k) (u : ℝ)
    {w : ℂ} (hw : (3 / 2 : ℝ) < w.re) :
    LSeriesSummable (fun n : ℕ ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * (u : ℂ)))) w := by
  have hre : (3 / 2 : ℝ) < (w + I * (u : ℂ)).re := by
    have hi : (I * (u : ℂ)).re = 0 := by simp [Complex.I_re, Complex.I_im]
    rw [add_re, hi, add_zero]
    exact hw
  have hs : LSeriesSummable (g.symmPowerCoeff 1) (w + I * (u : ℂ)) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((CuspBridge.abscissaOfAbsConv_symmPowerCoeff_one_le_three_halves g).trans_lt
        (EReal.coe_lt_coe_iff.mpr hre))
  exact hs.congr fun n ↦
    (TauCeti.LSeries.term_mul_natCast_cpow_neg (g.symmPowerCoeff 1) (I * (u : ℂ)) w n).symm

/-- Local 9-root Cauchy convolution attached to a prime `p`, shift `t : ℝ`, and Satake parameters
`{α, β}` of `f : Newform N k`. -/
noncomputable def localNineFactorCauchy (p : ℕ) (t : ℝ) (α β : ℂ) : ℕ → ℂ :=
  let q : ℂ := (p : ℂ) ^ (-(I * (t : ℂ)))
  let qb : ℂ := (p : ℂ) ^ (I * (t : ℂ))
  let g0 : ℕ → ℂ := fun i ↦ (1 : ℂ) ^ i
  let g1 : ℕ → ℂ := PoleSynthesis.localCauchyConv (fun i ↦ (q * α) ^ i) (fun i ↦ (q * β) ^ i)
  let g2 : ℕ → ℂ := PoleSynthesis.localCauchyConv (fun i ↦ (qb * starRingEnd ℂ α) ^ i)
    (fun i ↦ (qb * starRingEnd ℂ β) ^ i)
  let g3 : ℕ → ℂ := PoleSynthesis.localCauchyConv
    (PoleSynthesis.localCauchyConv
      (PoleSynthesis.localCauchyConv (fun i ↦ (α * starRingEnd ℂ α) ^ i)
        (fun i ↦ (α * starRingEnd ℂ β) ^ i))
      (fun i ↦ (β * starRingEnd ℂ α) ^ i))
    (fun i ↦ (β * starRingEnd ℂ β) ^ i)
  PoleSynthesis.localCauchyConv
    (PoleSynthesis.localCauchyConv (PoleSynthesis.localCauchyConv g0 g1) g2) g3

/-- Definitional formula for `localNineFactorCauchy`. -/
theorem localNineFactorCauchy_def (p : ℕ) (t : ℝ) (α β : ℂ) :
    localNineFactorCauchy p t α β =
      let q : ℂ := (p : ℂ) ^ (-(I * (t : ℂ)))
      let qb : ℂ := (p : ℂ) ^ (I * (t : ℂ))
      let g0 : ℕ → ℂ := fun i ↦ (1 : ℂ) ^ i
      let g1 : ℕ → ℂ := PoleSynthesis.localCauchyConv (fun i ↦ (q * α) ^ i) (fun i ↦ (q * β) ^ i)
      let g2 : ℕ → ℂ := PoleSynthesis.localCauchyConv (fun i ↦ (qb * starRingEnd ℂ α) ^ i)
        (fun i ↦ (qb * starRingEnd ℂ β) ^ i)
      let g3 : ℕ → ℂ := PoleSynthesis.localCauchyConv
        (PoleSynthesis.localCauchyConv
          (PoleSynthesis.localCauchyConv (fun i ↦ (α * starRingEnd ℂ α) ^ i)
            (fun i ↦ (α * starRingEnd ℂ β) ^ i))
          (fun i ↦ (β * starRingEnd ℂ α) ^ i))
        (fun i ↦ (β * starRingEnd ℂ β) ^ i)
      PoleSynthesis.localCauchyConv
        (PoleSynthesis.localCauchyConv (PoleSynthesis.localCauchyConv g0 g1) g2) g3 :=
  rfl

private lemma shiftedPrimePowTerm_apply (f : Newform N k) (t : ℝ) (p m : ℕ) :
    TwistedLog.shiftedPrimePowTerm f t p m =
      (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) * f.symmPowerLogDerivCoeff 1 (p ^ m) :=
  rfl

/-- **Local 9-Root Newton--Girard Recurrence**: for any prime `p` and Satake pair `hpair` of `f`,
`localNineFactorCauchy p t α β` satisfies the Newton--Girard recurrence with power sums
`‖1 + shiftedPrimePowTerm f t p (m + 1)‖ ^ 2`. -/
theorem mul_localNineFactorCauchy_succ (f : Newform N k) (t : ℝ) {p : ℕ} (hp : p.Prime)
    {α β : ℂ} (hpair : f.unitarySatakeParameters p = {α, β}) (r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * localNineFactorCauchy p t α β (r + 1) =
      ∑ m ∈ Finset.range (r + 1),
        ((‖1 + TwistedLog.shiftedPrimePowTerm f t p (m + 1)‖ ^ 2 : ℝ) : ℂ) *
          localNineFactorCauchy p t α β (r - m) := by
  set q : ℂ := (p : ℂ) ^ (-(I * (t : ℂ)))
  set qb : ℂ := (p : ℂ) ^ (I * (t : ℂ))
  set g0 : ℕ → ℂ := fun i ↦ (1 : ℂ) ^ i
  set g1 : ℕ → ℂ := PoleSynthesis.localCauchyConv (fun i ↦ (q * α) ^ i) (fun i ↦ (q * β) ^ i)
  set g2 : ℕ → ℂ := PoleSynthesis.localCauchyConv (fun i ↦ (qb * starRingEnd ℂ α) ^ i)
    (fun i ↦ (qb * starRingEnd ℂ β) ^ i)
  set g3 : ℕ → ℂ := PoleSynthesis.localCauchyConv
    (PoleSynthesis.localCauchyConv
      (PoleSynthesis.localCauchyConv (fun i ↦ (α * starRingEnd ℂ α) ^ i)
        (fun i ↦ (α * starRingEnd ℂ β) ^ i))
      (fun i ↦ (β * starRingEnd ℂ α) ^ i))
    (fun i ↦ (β * starRingEnd ℂ β) ^ i)
  have hg1 := PoleSynthesis.newtonGirard_localCauchyConv _ _
    (fun m ↦ (q * α) ^ m) (fun m ↦ (q * β) ^ m)
    (PoleSynthesis.newtonGirard_pow (q * α)) (PoleSynthesis.newtonGirard_pow (q * β))
  have hg2 := PoleSynthesis.newtonGirard_localCauchyConv _ _
    (fun m ↦ (qb * starRingEnd ℂ α) ^ m) (fun m ↦ (qb * starRingEnd ℂ β) ^ m)
    (PoleSynthesis.newtonGirard_pow (qb * starRingEnd ℂ α))
    (PoleSynthesis.newtonGirard_pow (qb * starRingEnd ℂ β))
  have hg3a := PoleSynthesis.newtonGirard_localCauchyConv _ _
    (fun m ↦ (α * starRingEnd ℂ α) ^ m) (fun m ↦ (α * starRingEnd ℂ β) ^ m)
    (PoleSynthesis.newtonGirard_pow _) (PoleSynthesis.newtonGirard_pow _)
  have hg3b := PoleSynthesis.newtonGirard_localCauchyConv _ _
    (fun m ↦ (α * starRingEnd ℂ α) ^ m + (α * starRingEnd ℂ β) ^ m)
    (fun m ↦ (β * starRingEnd ℂ α) ^ m) hg3a (PoleSynthesis.newtonGirard_pow _)
  have hg3 := PoleSynthesis.newtonGirard_localCauchyConv _ _
    (fun m ↦ ((α * starRingEnd ℂ α) ^ m + (α * starRingEnd ℂ β) ^ m) +
      (β * starRingEnd ℂ α) ^ m)
    (fun m ↦ (β * starRingEnd ℂ β) ^ m) hg3b (PoleSynthesis.newtonGirard_pow _)
  have hg01 := PoleSynthesis.newtonGirard_localCauchyConv g0 g1 (fun m ↦ (1 : ℂ) ^ m)
    (fun m ↦ (q * α) ^ m + (q * β) ^ m) (PoleSynthesis.newtonGirard_pow 1) hg1
  have hg012 := PoleSynthesis.newtonGirard_localCauchyConv
    (PoleSynthesis.localCauchyConv g0 g1) g2
    (fun m ↦ (1 : ℂ) ^ m + ((q * α) ^ m + (q * β) ^ m))
    (fun m ↦ (qb * starRingEnd ℂ α) ^ m + (qb * starRingEnd ℂ β) ^ m) hg01 hg2
  have hg_all := PoleSynthesis.newtonGirard_localCauchyConv
    (PoleSynthesis.localCauchyConv (PoleSynthesis.localCauchyConv g0 g1) g2) g3
    (fun m ↦ ((1 : ℂ) ^ m + ((q * α) ^ m + (q * β) ^ m)) +
      ((qb * starRingEnd ℂ α) ^ m + (qb * starRingEnd ℂ β) ^ m))
    (fun m ↦ (((α * starRingEnd ℂ α) ^ m + (α * starRingEnd ℂ β) ^ m) +
      (β * starRingEnd ℂ α) ^ m) + (β * starRingEnd ℂ β) ^ m)
    hg012 hg3 r
  change ((r + 1 : ℕ) : ℂ) *
      PoleSynthesis.localCauchyConv
        (PoleSynthesis.localCauchyConv (PoleSynthesis.localCauchyConv g0 g1) g2) g3 (r + 1) = _
  rw [hg_all]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hqb_conj : qb = starRingEnd ℂ q := by
    dsimp [q, qb]
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Complex.cpow_def_of_ne_zero hp_c, Complex.cpow_def_of_ne_zero hp_c,
      ← Complex.exp_conj, ← Complex.natCast_log, map_mul, Complex.conj_ofReal]
    congr 2
    simp
  have hqm : q ^ (m + 1) = (p : ℂ) ^ (-(I * (t : ℂ) * ((m + 1 : ℕ) : ℂ))) := by
    dsimp [q]
    rw [← PoleSynthesis.natCast_pow_cpow_eq hp.ne_zero (m + 1), Complex.cpow_def_of_ne_zero
      (Nat.cast_ne_zero.mpr (pow_ne_zero (m + 1) hp.ne_zero)),
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    congr 1
    ring
  have hΛ : f.symmPowerLogDerivCoeff 1 (p ^ (m + 1)) = α ^ (m + 1) + β ^ (m + 1) := by
    rw [f.symmPowerLogDerivCoeff_of_eq_pair 1 hp (Nat.succ_pos m) hpair,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.succ_eq_add_one]
    ring
  have hz_eq : (q * α) ^ (m + 1) + (q * β) ^ (m + 1) =
      TwistedLog.shiftedPrimePowTerm f t p (m + 1) := by
    rw [shiftedPrimePowTerm_apply, hΛ, ← hqm, mul_pow, mul_pow, mul_add]
  have hz_conj : (qb * starRingEnd ℂ α) ^ (m + 1) + (qb * starRingEnd ℂ β) ^ (m + 1) =
      starRingEnd ℂ (TwistedLog.shiftedPrimePowTerm f t p (m + 1)) := by
    rw [← hz_eq, hqb_conj, map_add, map_pow, map_pow, map_mul, map_mul]
  have hq_norm : ‖q‖ = 1 := by
    dsimp [q]
    rw [Complex.norm_natCast_cpow_of_pos hp.pos,
      show (-(I * (t : ℂ))).re = 0 by simp [Complex.I_re, Complex.I_im], Real.rpow_zero]
  have hq_conj : q * starRingEnd ℂ q = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq_norm, one_pow, Complex.ofReal_one]
  have hself :
      (((α * starRingEnd ℂ α) ^ (m + 1) + (α * starRingEnd ℂ β) ^ (m + 1)) +
        (β * starRingEnd ℂ α) ^ (m + 1)) + (β * starRingEnd ℂ β) ^ (m + 1) =
      TwistedLog.shiftedPrimePowTerm f t p (m + 1) *
        starRingEnd ℂ (TwistedLog.shiftedPrimePowTerm f t p (m + 1)) := by
    rw [← hz_eq]
    simp only [map_add, map_pow, map_mul, mul_pow]
    calc
      (((α ^ (m + 1) * (starRingEnd ℂ α) ^ (m + 1) +
            α ^ (m + 1) * (starRingEnd ℂ β) ^ (m + 1)) +
          β ^ (m + 1) * (starRingEnd ℂ α) ^ (m + 1)) +
        β ^ (m + 1) * (starRingEnd ℂ β) ^ (m + 1))
        = (q * starRingEnd ℂ q) ^ (m + 1) *
            ((α ^ (m + 1) + β ^ (m + 1)) *
              ((starRingEnd ℂ α) ^ (m + 1) + (starRingEnd ℂ β) ^ (m + 1))) := by
          rw [hq_conj, one_pow, one_mul]
          ring
      _ = (q ^ (m + 1) * α ^ (m + 1) + q ^ (m + 1) * β ^ (m + 1)) *
            ((starRingEnd ℂ q) ^ (m + 1) * (starRingEnd ℂ α) ^ (m + 1) +
              (starRingEnd ℂ q) ^ (m + 1) * (starRingEnd ℂ β) ^ (m + 1)) := by
          rw [mul_pow]
          ring
  rw [one_pow, hz_eq, hz_conj, hself, Satake.one_add_add_conj_add_mul_conj]

end ShiftedSymmOne

/-! ### 2. Deligne-Regime `2-4-1-2` Real-Axis Lower Bound via Bad-Prime Tail Control -/

section DeligneTwoFourOneTwoBound

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Summable geometric penalty supported on prime powers of primes dividing `N`, bounding the
bad-prime discrepancy between `auxTwoFourOneTwoLogCoeff` and the global `2-4-1-2` log-L sum. -/
noncomputable def badPrimeTailWeight (N : ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors,
    if IsPrimePow n ∧ n.minFac = p then 8 * (1 / 2 : ℝ) ^ (n.factorization p) else 0

/-- Definitional formula for `badPrimeTailWeight`. -/
theorem badPrimeTailWeight_def (N : ℕ) (n : ℕ) :
    badPrimeTailWeight N n = ∑ p ∈ N.primeFactors,
      if IsPrimePow n ∧ n.minFac = p then 8 * (1 / 2 : ℝ) ^ (n.factorization p) else 0 :=
  rfl

/-- `badPrimeTailWeight N n ≥ 0` for all `n : ℕ`. -/
theorem badPrimeTailWeight_nonneg (N : ℕ) (n : ℕ) : 0 ≤ badPrimeTailWeight N n :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · positivity
    · exact le_rfl

/-- `badPrimeTailWeight N` is summable over `ℕ` for every `N : ℕ`. -/
theorem summable_badPrimeTailWeight (N : ℕ) : Summable (badPrimeTailWeight N) := by
  refine summable_sum fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  let g : ℕ → ℝ := fun n ↦
    if IsPrimePow n ∧ n.minFac = p then 8 * (1 / 2 : ℝ) ^ (n.factorization p) else 0
  let ι : ℕ → ℕ := fun m ↦ p ^ (m + 1)
  have hι : Function.Injective ι :=
    (Nat.pow_right_injective hpp.two_le).comp Nat.succ_injective
  have hsupp : ∀ n ∉ Set.range ι, g n = 0 := by
    intro n hn
    refine ite_eq_right fun ⟨hpow, hmin⟩ ↦ hn ?_
    obtain ⟨q, m, hq, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hm0 : m ≠ 0 := by omega
    have hqp : q = p := by simpa [hq.pow_minFac hm0] using hmin
    subst hqp
    exact ⟨m - 1, by
      dsimp [ι]
      rw [show m - 1 + 1 = m by omega]⟩
  refine (hι.summable_iff hsupp).mp ?_
  have hcomp : (g ∘ ι) = fun m : ℕ ↦ 4 * (1 / 2 : ℝ) ^ m := by
    ext m
    have hpow : IsPrimePow (p ^ (m + 1)) :=
      (isPrimePow_nat_iff _).mpr ⟨p, m + 1, hpp, Nat.le_add_left 1 m, rfl⟩
    have hmin : (p ^ (m + 1)).minFac = p := hpp.pow_minFac (Nat.succ_ne_zero m)
    simp only [Function.comp_apply, g, ι, hpow, hmin, and_self, ↓reduceIte,
      hpp.factorization_pow, Finsupp.single_eq_same]
    rw [pow_succ]
    ring
  rw [hcomp]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4

private lemma badPrimeTailWeight_prime_pow_ge {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hpN : ¬ p.Coprime N) :
    8 * (1 / 2 : ℝ) ^ m ≤ badPrimeTailWeight N (p ^ m) := by
  have hp_mem : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_iff_not_coprime.mpr hpN, NeZero.ne N⟩
  have hm0 : m ≠ 0 := by omega
  have hpow : IsPrimePow (p ^ m) := (isPrimePow_nat_iff _).mpr ⟨p, m, hp, hm, rfl⟩
  have hmin : (p ^ m).minFac = p := hp.pow_minFac hm0
  have hsingle := Finset.single_le_sum
    (f := fun q ↦
      if IsPrimePow (p ^ m) ∧ (p ^ m).minFac = q then
        8 * (1 / 2 : ℝ) ^ ((p ^ m).factorization q)
      else 0)
    (fun q _ ↦ by
      split_ifs
      · positivity
      · exact le_rfl)
    hp_mem
  simpa only [badPrimeTailWeight_def, hpow, hmin, and_self, ↓reduceIte, hp.factorization_pow,
    Finsupp.single_eq_same] using hsingle

private lemma zetaLogCoeff_apply (n : ℕ) :
    TwistedLog.zetaLogCoeff n =
      if IsPrimePow n then (((1 / (n.factorization n.minFac : ℝ)) : ℝ) : ℂ) else 0 :=
  rfl

private lemma symmOneLogCoeff_apply (f : Newform N k) (n : ℕ) :
    TwistedLog.symmOneLogCoeff f n =
      if IsPrimePow n then f.symmPowerLogDerivCoeff 1 n / (n.factorization n.minFac : ℂ) else 0 :=
  rfl

private lemma rankinNormSqLogCoeff_apply (f : Newform N k) (n : ℕ) :
    TwistedLog.rankinNormSqLogCoeff f n =
      if IsPrimePow n then
        (((‖f.symmPowerLogDerivCoeff 1 n‖ ^ 2 / (n.factorization n.minFac : ℝ)) : ℝ) : ℂ)
      else 0 :=
  rfl

private lemma logZetaCoeff_apply (n : ℕ) :
    DirichletExp.logZetaCoeff n =
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ) :=
  rfl

private lemma logDirichletCoeff_apply {M : ℕ} (χ : DirichletCharacter ℂ M) (n : ℕ) :
    DirichletExp.logDirichletCoeff χ n =
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ) :=
  rfl

/-- Under `HasDeligneGoodPrimeBound`, `Convolution.rankinSelfCoeff f` has `abscissaOfAbsConv ≤ 1`.
-/
theorem abscissaOfAbsConv_rankinSelfCoeff_le_one_of_deligne (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1 := by
  have hlog_eq : Convolution.rankinSelfLogCoeff f = TwistedLog.rankinNormSqLogCoeff f := by
    ext n
    by_cases hn : IsPrimePow n
    · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      have hm0 : m ≠ 0 := by omega
      rw [Convolution.rankinSelfLogCoeff_prime_pow f hp hm]
      simp [rankinNormSqLogCoeff_apply, hn, hp.pow_minFac hm0, hp.factorization_pow]
    · rw [Convolution.rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn]
      simp [rankinNormSqLogCoeff_apply, hn]
  rw [← PoleSynthesis.dirichletExp_rankinSelfLogCoeff f]
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  refine DirichletExp.LSeriesSummable_dirichletExp (Convolution.rankinSelfLogCoeff_zero f)
    (Convolution.rankinSelfLogCoeff_one f) ?_
  rw [hlog_eq]
  exact TwistedLog.LSeriesSummable_rankinNormSqLogCoeff f hD (by simpa using hy)

/-- Under `HasDeligneGoodPrimeBound`, `exp (LSeries (symmOneLogCoeff f) w)` equals
`ModularForm.L hk f.toCuspForm (w + ((k : ℂ) - 1) / 2)` for all `1 < w.re`. -/
theorem exp_LSeries_symmOneLogCoeff_eq_L (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (LSeries (TwistedLog.symmOneLogCoeff f) w) =
      ModularForm.L hk f.toCuspForm (w + ((k : ℂ) - 1) / 2) := by
  have hb0 : TwistedLog.symmOneLogCoeff f 0 = 0 := by
    simp [symmOneLogCoeff_apply, not_isPrimePow_zero]
  have hb1 : TwistedLog.symmOneLogCoeff f 1 = 0 := by
    simp [symmOneLogCoeff_apply, not_isPrimePow_one]
  have hsum := TwistedLog.LSeriesSummable_symmOneLogCoeff f hD hw
  rw [← DirichletExp.LSeries_dirichletExp hb0 hb1 hsum,
    PoleSynthesis.dirichletExp_symmOneLogCoeff f,
    CuspBridge.LSeries_symmPowerCoeff_one_eq_L_shift_of_le_one f hk
      (CuspBridge.abscissaOfAbsConv_symmPowerCoeff_one_le_one_of_deligne f hD) hw]
  congr 1

/-- Under `HasDeligneGoodPrimeBound`, `exp (LSeries (rankinNormSqLogCoeff f) s)` equals
`LSeries (Convolution.rankinSelfCoeff f) s` for all `1 < s.re`. -/
theorem exp_LSeries_rankinNormSqLogCoeff_eq (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (TwistedLog.rankinNormSqLogCoeff f) s) =
      LSeries (Convolution.rankinSelfCoeff f) s := by
  have hlog_eq : TwistedLog.rankinNormSqLogCoeff f = Convolution.rankinSelfLogCoeff f := by
    ext n
    by_cases hn : IsPrimePow n
    · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      have hm0 : m ≠ 0 := by omega
      rw [Convolution.rankinSelfLogCoeff_prime_pow f hp hm]
      simp [rankinNormSqLogCoeff_apply, hn, hp.pow_minFac hm0, hp.factorization_pow]
    · rw [Convolution.rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn]
      simp [rankinNormSqLogCoeff_apply, hn]
  have hsum := TwistedLog.LSeriesSummable_rankinNormSqLogCoeff f hD hs
  rw [hlog_eq] at hsum ⊢
  rw [← DirichletExp.LSeries_dirichletExp (Convolution.rankinSelfLogCoeff_zero f)
    (Convolution.rankinSelfLogCoeff_one f) hsum, PoleSynthesis.dirichletExp_rankinSelfLogCoeff f]

private lemma zetaLogCoeff_eq_logZetaCoeff :
    TwistedLog.zetaLogCoeff = DirichletExp.logZetaCoeff := by
  ext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    have hlog_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    simp only [zetaLogCoeff_apply, logZetaCoeff_apply, hn, ↓reduceIte,
      hp.pow_minFac hm0, hp.factorization_pow, Finsupp.single_eq_same,
      ArithmeticFunction.vonMangoldt_apply_pow hm0, ArithmeticFunction.vonMangoldt_apply_prime hp,
      Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [hlog_ne, hm_ne]
  · simp [zetaLogCoeff_apply, logZetaCoeff_apply, hn,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

private lemma cpow_prime_pow_split {p m : ℕ} (hp : p.Prime) (σ : ℝ) (z : ℂ) :
    ((p ^ m : ℕ) : ℂ) ^ ((σ : ℂ) + z) =
      (((p ^ m : ℝ) ^ σ : ℝ) : ℂ) * (p : ℂ) ^ (z * (m : ℂ)) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpmC : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)
  have hreal : ((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) = (((p ^ m : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Nat.cast_pow, ← Complex.ofReal_natCast,
      Complex.ofReal_cpow (Nat.cast_nonneg (p ^ m)) σ]
  rw [Complex.cpow_add _ _ hpmC, hreal]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hpmC, Complex.cpow_def_of_ne_zero hpC, ← Complex.natCast_log,
    ← Complex.natCast_log, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

private lemma term_twoFourOneTwo_le_sum_add_bad (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (t : ℝ) {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    (LSeries.term (TwistedLog.auxTwoFourOneTwoLogCoeff f t) (σ : ℂ) n).re ≤
      2 * (LSeries.term DirichletExp.logZetaCoeff (σ : ℂ) n).re +
        4 * (LSeries.term (TwistedLog.symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ)) n).re +
        (LSeries.term (TwistedLog.rankinNormSqLogCoeff f) (σ : ℂ) n).re +
        2 * (LSeries.term (DirichletExp.logDirichletCoeff f.dirichletLift)
          ((σ : ℂ) + 2 * I * (t : ℂ)) n).re +
        badPrimeTailWeight N n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    have hm0 : m ≠ 0 := by omega
    have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
    have hrpow_pos : 0 < (p ^ m : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (pow_pos (by exact_mod_cast hp.pos) m) σ
    have hcpow0 : ((p ^ m : ℕ) : ℂ) ^ (σ : ℂ) = (((p ^ m : ℝ) ^ σ : ℝ) : ℂ) := by
      simpa using cpow_prime_pow_split (m := m) hp σ 0
    have ht_zeta : (LSeries.term DirichletExp.logZetaCoeff (σ : ℂ) (p ^ m)).re =
        (1 / (m : ℝ)) / (p ^ m : ℝ) ^ σ := by
      rw [← zetaLogCoeff_eq_logZetaCoeff, LSeries.term_of_ne_zero hpm0, hcpow0]
      simp only [zetaLogCoeff_apply, hn, ↓reduceIte, hp.pow_minFac hm0,
        hp.factorization_pow, Finsupp.single_eq_same, ← Complex.ofReal_div, Complex.ofReal_re]
    have ht_sym : (LSeries.term (TwistedLog.symmOneLogCoeff f)
        ((σ : ℂ) + I * (t : ℂ)) (p ^ m)).re =
        ((TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ)) / (p ^ m : ℝ) ^ σ := by
      rw [LSeries.term_of_ne_zero hpm0, cpow_prime_pow_split hp σ (I * (t : ℂ))]
      simp only [symmOneLogCoeff_apply, hn, ↓reduceIte, hp.pow_minFac hm0,
        hp.factorization_pow, Finsupp.single_eq_same]
      have hdiv : (f.symmPowerLogDerivCoeff 1 (p ^ m) / (m : ℂ)) /
          ((((p ^ m : ℝ) ^ σ : ℝ) : ℂ) * (p : ℂ) ^ (I * (t : ℂ) * (m : ℂ))) =
          (TwistedLog.shiftedPrimePowTerm f t p m / ((m : ℝ) : ℂ)) /
            (((p ^ m : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv _ ((p : ℂ) ^ (I * (t : ℂ) * (m : ℂ))),
          ← Complex.cpow_neg, shiftedPrimePowTerm_apply, Complex.ofReal_natCast]
        ring
      rw [hdiv, Complex.div_ofReal_re, Complex.div_ofReal_re]
    have ht_rk : (LSeries.term (TwistedLog.rankinNormSqLogCoeff f) (σ : ℂ) (p ^ m)).re =
        (‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 / (m : ℝ)) / (p ^ m : ℝ) ^ σ := by
      rw [LSeries.term_of_ne_zero hpm0, hcpow0]
      simp only [rankinNormSqLogCoeff_apply, hn, ↓reduceIte, hp.pow_minFac hm0,
        hp.factorization_pow, Finsupp.single_eq_same, ← Complex.ofReal_div, Complex.ofReal_re]
    by_cases hpN : p.Coprime N
    · have ht_chi : (LSeries.term (DirichletExp.logDirichletCoeff f.dirichletLift)
          ((σ : ℂ) + 2 * I * (t : ℂ)) (p ^ m)).re =
          ((((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) *
            (f.dirichletLift p) ^ m).re) / (m : ℝ)) / (p ^ m : ℝ) ^ σ := by
        have hlog_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have hc_coeff : DirichletExp.logDirichletCoeff f.dirichletLift (p ^ m) =
            (f.dirichletLift p) ^ m / ((m : ℝ) : ℂ) := by
          simp only [logDirichletCoeff_apply, Nat.cast_pow, map_pow,
            ArithmeticFunction.vonMangoldt_apply_pow hm0,
            ArithmeticFunction.vonMangoldt_apply_prime hp, Real.log_pow, Complex.ofReal_mul,
            Complex.ofReal_natCast]
          field_simp [hlog_ne, hm_ne]
        rw [LSeries.term_of_ne_zero hpm0, hc_coeff,
          cpow_prime_pow_split hp σ (2 * I * (t : ℂ))]
        have hdiv : ((f.dirichletLift p) ^ m / ((m : ℝ) : ℂ)) /
            ((((p ^ m : ℝ) ^ σ : ℝ) : ℂ) * (p : ℂ) ^ (2 * I * (t : ℂ) * (m : ℂ))) =
            (((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) * (f.dirichletLift p) ^ m) /
              ((m : ℝ) : ℂ)) / (((p ^ m : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv _ ((p : ℂ) ^ (2 * I * (t : ℂ) * (m : ℂ))),
            ← Complex.cpow_neg]
          ring
        rw [hdiv, Complex.div_ofReal_re, Complex.div_ofReal_re]
      have ht_lhs : (LSeries.term (TwistedLog.auxTwoFourOneTwoLogCoeff f t) (σ : ℂ) (p ^ m)).re =
          ((2 + 4 * (TwistedLog.shiftedPrimePowTerm f t p m).re +
            ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 +
            2 * ((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) * (f.dirichletLift p) ^ m).re) /
            (m : ℝ)) / (p ^ m : ℝ) ^ σ := by
        rw [LSeries.term_of_ne_zero hpm0, hcpow0,
          TwistedLog.auxTwoFourOneTwoLogCoeff_prime_pow_of_coprime f t hp hm hpN,
          ← Complex.ofReal_div, Complex.ofReal_re]
      rw [ht_lhs, ht_zeta, ht_sym, ht_rk, ht_chi]
      have hbw := badPrimeTailWeight_nonneg N (p ^ m)
      have heq_alg :
          ((2 + 4 * (TwistedLog.shiftedPrimePowTerm f t p m).re +
            ‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 +
            2 * ((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) * (f.dirichletLift p) ^ m).re) /
            (m : ℝ)) / (p ^ m : ℝ) ^ σ =
          2 * ((1 / (m : ℝ)) / (p ^ m : ℝ) ^ σ) +
            4 * (((TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ)) / (p ^ m : ℝ) ^ σ) +
            (‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 / (m : ℝ)) / (p ^ m : ℝ) ^ σ +
            2 * (((((p : ℂ) ^ (-(2 * I * (t : ℂ) * (m : ℂ))) *
              (f.dirichletLift p) ^ m).re) / (m : ℝ)) / (p ^ m : ℝ) ^ σ) := by ring
      linarith
    · have hpmN : ¬ (p ^ m).Coprime N := fun hc ↦ hpN (hc.coprime_dvd_left (dvd_pow_self p hm0))
      have ht_chi0 : (LSeries.term (DirichletExp.logDirichletCoeff f.dirichletLift)
          ((σ : ℂ) + 2 * I * (t : ℂ)) (p ^ m)).re = 0 := by
        rw [LSeries.term_of_ne_zero hpm0, logDirichletCoeff_apply,
          f.dirichletLift_apply_eq_zero (p ^ m) hpmN]
        simp
      have ht_lhs0 :
          (LSeries.term (TwistedLog.auxTwoFourOneTwoLogCoeff f t) (σ : ℂ) (p ^ m)).re = 0 := by
        rw [LSeries.term_of_ne_zero hpm0,
          TwistedLog.auxTwoFourOneTwoLogCoeff_prime_pow_of_not_coprime f t hp hm hpN,
          zero_div, Complex.zero_re]
      have hz_bd : -2 ≤ (TwistedLog.shiftedPrimePowTerm f t p m).re := by
        have habs : |(TwistedLog.shiftedPrimePowTerm f t p m).re| ≤ 2 :=
          (Complex.abs_re_le_norm _).trans
            ((TwistedLog.norm_shiftedPrimePowTerm f t hp.pos m).trans_le
              (TwistedLog.norm_symmPowerLogDerivCoeff_one_le_two f hD (p ^ m)))
        linarith [abs_le.mp habs]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hdiv_m : -2 ≤ (TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ) := by
        have h1 : (-2 : ℝ) / (m : ℝ) ≤ (TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ) :=
          div_le_div_of_nonneg_right hz_bd (by positivity)
        have h2 : (-2 : ℝ) ≤ (-2 : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      have hp2 : (2 : ℝ) ^ m ≤ (p ^ m : ℝ) ^ σ := by
        have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpow_ge : (2 : ℝ) ^ m ≤ (p : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hp_ge m
        have hpm_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ m :=
          one_le_pow₀ (by linarith : (1 : ℝ) ≤ (p : ℝ))
        exact hpow_ge.trans (by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hpm_ge_one hσ.le)
      have hsym_low : -8 * (1 / 2 : ℝ) ^ m ≤
          4 * (((TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ)) / (p ^ m : ℝ) ^ σ) := by
        have hneg : (-8 : ℝ) / (p ^ m : ℝ) ^ σ ≤
            4 * (((TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ)) / (p ^ m : ℝ) ^ σ) := by
          rw [show 4 * (((TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ)) /
            (p ^ m : ℝ) ^ σ) =
            (4 * ((TwistedLog.shiftedPrimePowTerm f t p m).re / (m : ℝ))) / (p ^ m : ℝ) ^ σ by
            ring]
          exact div_le_div_of_nonneg_right (by linarith) hrpow_pos.le
        have hinv_le : ((p ^ m : ℝ) ^ σ)⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
          rw [one_div, inv_pow]
          exact inv_anti₀ (by positivity) hp2
        have hneg2 : -8 * (1 / 2 : ℝ) ^ m ≤ (-8 : ℝ) / (p ^ m : ℝ) ^ σ := by
          rw [div_eq_mul_inv (-8 : ℝ)]
          linarith
        linarith
      have hzeta_nn : 0 ≤ 2 * ((1 / (m : ℝ)) / (p ^ m : ℝ) ^ σ) := by positivity
      have hrk_nn : 0 ≤ (‖f.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2 / (m : ℝ)) /
          (p ^ m : ℝ) ^ σ := by positivity
      have hbw := badPrimeTailWeight_prime_pow_ge (N := N) hp hm hpN
      rw [ht_lhs0, ht_zeta, ht_sym, ht_rk, ht_chi0]
      linarith
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [badPrimeTailWeight_nonneg N 0]
    · have hvn : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
      simp only [LSeries.term_of_ne_zero hn0,
        TwistedLog.auxTwoFourOneTwoLogCoeff_eq_zero_of_not_isPrimePow f t hn,
        logZetaCoeff_apply, symmOneLogCoeff_apply, rankinNormSqLogCoeff_apply,
        logDirichletCoeff_apply, hn, ↓reduceIte, hvn, Complex.ofReal_zero, mul_zero,
        zero_div, Complex.zero_re, add_zero]
      simpa using badPrimeTailWeight_nonneg N n

/-- **Deligne-Regime Scaled `2-4-1-2` Real-Axis Norm Lower Bound**: under
`HasDeligneGoodPrimeBound`, with `C_N = Real.exp ((∑' n, badPrimeTailWeight N n) / 2)`, for every
`σ > 1` and `t : ℝ`,
`1 ≤ ‖(C_N * riemannZeta σ) ^ 2 * L(σ + it + (k - 1)/2, f) ^ 4 * R_f(σ) *
  f.dirichletLift.LFunction (σ + 2it) ^ 2‖`. -/
theorem one_le_norm_scaled_twoFourOneTwo_of_deligne (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ ‖((Real.exp ((∑' n : ℕ, badPrimeTailWeight N n) / 2) : ℂ) * riemannZeta (σ : ℂ)) ^ 2 *
          ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2) ^ 4 *
          LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ) *
          f.dirichletLift.LFunction ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖ := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by
    simp only [add_re, ofReal_re, mul_re, Complex.I_re, zero_mul, Complex.I_im, ofReal_im,
      mul_zero, sub_self, add_zero]
    exact hσ
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by
    have h2i : (2 * I * (t : ℂ)).re = 0 := by
      rw [mul_assoc, mul_re]
      simp [Complex.I_re, Complex.I_im]
    rw [add_re, ofReal_re, h2i, add_zero]
    exact hσ
  have hS_lhs := (Complex.hasSum_re
    (TwistedLog.LSeriesSummable_auxTwoFourOneTwoLogCoeff f hD t hs0).hasSum).summable
  have hS_z := ((Complex.hasSum_re
    (DirichletExp.LSeriesSummable_logZetaCoeff hs0).hasSum).summable).mul_left 2
  have hS_f := ((Complex.hasSum_re
    (TwistedLog.LSeriesSummable_symmOneLogCoeff f hD hs1).hasSum).summable).mul_left 4
  have hS_r := (Complex.hasSum_re
    (TwistedLog.LSeriesSummable_rankinNormSqLogCoeff f hD hs0).hasSum).summable
  have hS_c0 := DirichletExp.LSeriesSummable_logDirichletCoeff f.dirichletLift hs2
  have hS_c := ((Complex.hasSum_re hS_c0.hasSum).summable).mul_left 2
  have hS_b := summable_badPrimeTailWeight N
  have hsum_le := hS_lhs.tsum_le_tsum (term_twoFourOneTwo_le_sum_add_bad f hD t hσ)
    ((((hS_z.add hS_f).add hS_r).add hS_c).add hS_b)
  rw [(((hS_z.add hS_f).add hS_r).add hS_c).tsum_add hS_b,
    ((hS_z.add hS_f).add hS_r).tsum_add hS_c,
    (hS_z.add hS_f).tsum_add hS_r, hS_z.tsum_add hS_f,
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum_le
  have hre_tsum {a : ℕ → ℂ} {z : ℂ} (ha : LSeriesSummable a z) :
      (∑' n : ℕ, (LSeries.term a z n).re) = (LSeries a z).re :=
    (Complex.re_tsum ha).symm
  rw [hre_tsum (TwistedLog.LSeriesSummable_auxTwoFourOneTwoLogCoeff f hD t hs0),
    hre_tsum (DirichletExp.LSeriesSummable_logZetaCoeff hs0),
    hre_tsum (TwistedLog.LSeriesSummable_symmOneLogCoeff f hD hs1),
    hre_tsum (TwistedLog.LSeriesSummable_rankinNormSqLogCoeff f hD hs0),
    hre_tsum hS_c0] at hsum_le
  have hnn : 0 ≤ (LSeries (TwistedLog.auxTwoFourOneTwoLogCoeff f t) (σ : ℂ)).re :=
    (Complex.nonneg_iff.mp (TwistedLog.LSeries_auxTwoFourOneTwoLogCoeff_nonneg f t σ)).1
  have hexp_ge : 1 ≤ Real.exp (
      (∑' n : ℕ, badPrimeTailWeight N n) +
        2 * (LSeries DirichletExp.logZetaCoeff (σ : ℂ)).re +
        4 * (LSeries (TwistedLog.symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))).re +
        (LSeries (TwistedLog.rankinNormSqLogCoeff f) (σ : ℂ)).re +
        2 * (LSeries (DirichletExp.logDirichletCoeff f.dirichletLift)
          ((σ : ℂ) + 2 * I * (t : ℂ))).re) :=
    Real.one_le_exp (by linarith)
  have hz_exp : Real.exp ((LSeries DirichletExp.logZetaCoeff (σ : ℂ)).re) =
      ‖riemannZeta (σ : ℂ)‖ := by
    rw [← Complex.norm_exp, ← DirichletExp.LSeries_dirichletExp DirichletExp.logZetaCoeff_zero
      DirichletExp.logZetaCoeff_one (DirichletExp.LSeriesSummable_logZetaCoeff hs0),
      DirichletExp.LSeries_dirichletExp_logZetaCoeff hs0]
  have hf_exp : Real.exp ((LSeries (TwistedLog.symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))).re) =
      ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ := by
    rw [← Complex.norm_exp, exp_LSeries_symmOneLogCoeff_eq_L f hk hD hs1]
  have hr_exp : Real.exp ((LSeries (TwistedLog.rankinNormSqLogCoeff f) (σ : ℂ)).re) =
      ‖LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)‖ := by
    rw [← Complex.norm_exp, exp_LSeries_rankinNormSqLogCoeff_eq f hD hs0]
  have hc_exp : Real.exp ((LSeries (DirichletExp.logDirichletCoeff f.dirichletLift)
      ((σ : ℂ) + 2 * I * (t : ℂ))).re) =
      ‖f.dirichletLift.LFunction ((σ : ℂ) + 2 * I * (t : ℂ))‖ := by
    rw [← Complex.norm_exp,
      ← DirichletExp.LSeries_dirichletExp (DirichletExp.logDirichletCoeff_zero f.dirichletLift)
        (DirichletExp.logDirichletCoeff_one f.dirichletLift) hS_c0,
      DirichletExp.LSeries_dirichletExp_logDirichletCoeff f.dirichletLift hs2,
      f.dirichletLift.LFunction_eq_LSeries hs2]
  set B : ℝ := ∑' n : ℕ, badPrimeTailWeight N n
  have hB_exp : Real.exp B = Real.exp (B / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz2 : Real.exp (2 * (LSeries DirichletExp.logZetaCoeff (σ : ℂ)).re) =
      ‖riemannZeta (σ : ℂ)‖ ^ 2 := by
    rw [← hz_exp, ← Real.exp_nat_mul]
    congr 1
  have hf4 : Real.exp (4 * (LSeries (TwistedLog.symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))).re) =
      ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ ^ 4 := by
    rw [← hf_exp, ← Real.exp_nat_mul]
    congr 1
  have hc2 : Real.exp (2 * (LSeries (DirichletExp.logDirichletCoeff f.dirichletLift)
      ((σ : ℂ) + 2 * I * (t : ℂ))).re) =
      ‖f.dirichletLift.LFunction ((σ : ℂ) + 2 * I * (t : ℂ))‖ ^ 2 := by
    rw [← hc_exp, ← Real.exp_nat_mul]
    congr 1
  have hsplit_exp :
      Real.exp (B + 2 * (LSeries DirichletExp.logZetaCoeff (σ : ℂ)).re +
        4 * (LSeries (TwistedLog.symmOneLogCoeff f) ((σ : ℂ) + I * (t : ℂ))).re +
        (LSeries (TwistedLog.rankinNormSqLogCoeff f) (σ : ℂ)).re +
        2 * (LSeries (DirichletExp.logDirichletCoeff f.dirichletLift)
          ((σ : ℂ) + 2 * I * (t : ℂ))).re) =
      (Real.exp (B / 2) * ‖riemannZeta (σ : ℂ)‖) ^ 2 *
        ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ ^ 4 *
        ‖LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)‖ *
        ‖f.dirichletLift.LFunction ((σ : ℂ) + 2 * I * (t : ℂ))‖ ^ 2 := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, hB_exp, hz2, hf4, hr_exp, hc2]
    ring
  rw [hsplit_exp] at hexp_ge
  have hnorm_eq :
      ‖((Real.exp (B / 2) : ℂ) * riemannZeta (σ : ℂ)) ^ 2 *
        ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2) ^ 4 *
        LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ) *
        f.dirichletLift.LFunction ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖ =
      (Real.exp (B / 2) * ‖riemannZeta (σ : ℂ)‖) ^ 2 *
        ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ ^ 4 *
        ‖LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)‖ *
        ‖f.dirichletLift.LFunction ((σ : ℂ) + 2 * I * (t : ℂ))‖ ^ 2 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rwa [hnorm_eq]

end DeligneTwoFourOneTwoBound

/-! ### 3. Level-One Rankin--Selberg Unfolding, Entire Continuation, and Positive Residue -/

section LevelOneRankinUnfolding

open MeasureTheory
open scoped NNReal ENNReal Pointwise Real

private lemma two_mul_riemannPsi_le_jacobiTheta₃_mul_exp {u : ℝ} (hu : 0 < u) :
    2 * Real.riemannPsi u ≤
      Real.jacobiTheta₃ 1 * (1 + Real.sqrt (2 / u)) * Real.exp (-Real.pi * u / 2) := by
  have hu2 : 0 < u / 2 := half_pos hu
  have hsum1 := Real.summable_exp_neg_pi_mul_sq_nat hu
  have hsum2 := (Real.summable_exp_neg_pi_mul_sq_nat hu2).mul_left (Real.exp (-Real.pi * u / 2))
  have hpsi : Real.riemannPsi u ≤ Real.exp (-Real.pi * u / 2) * Real.riemannPsi (u / 2) := by
    rw [Real.riemannPsi_def, Real.riemannPsi_def, ← tsum_mul_left]
    refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hpiu : 0 ≤ Real.pi * u * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) :=
      mul_nonneg (mul_pos Real.pi_pos hu).le (sub_nonneg.mpr hn1)
    linarith
  have h2psi : 2 * Real.riemannPsi (u / 2) ≤ Real.jacobiTheta₃ (u / 2) := by
    linarith [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu2]
  have hθ3 := PoleSynthesis.jacobiTheta₃_le_mul_one_add_sqrt_inv hu2
  rw [show 1 / (u / 2) = 2 / u by field_simp [hu.ne']] at hθ3
  calc 2 * Real.riemannPsi u
      ≤ 2 * (Real.exp (-Real.pi * u / 2) * Real.riemannPsi (u / 2)) := by linarith
    _ = (2 * Real.riemannPsi (u / 2)) * Real.exp (-Real.pi * u / 2) := by ring
    _ ≤ (Real.jacobiTheta₃ 1 * (1 + Real.sqrt (2 / u))) * Real.exp (-Real.pi * u / 2) :=
        mul_le_mul_of_nonneg_right (h2psi.trans hθ3) (Real.exp_pos _).le

private lemma levelOneTheta_sub_exp_sqrt_bound {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    ∃ (D c : ℝ), 0 ≤ D ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖PoleSynthesis.levelOneThetaIntegral f t -
          (PoleSynthesis.levelOnePeterssonSelf f : ℂ)‖ ≤
        D * Real.exp (-c * Real.sqrt t) := by
  obtain ⟨Cf, a, hCf, ha, hf_dec⟩ := PoleSynthesis.exists_petersson_self_exp_decay_levelOne f
  let c₁ : ℝ := 2 * Real.sqrt (a * Real.pi / 4)
  let c : ℝ := min c₁ (Real.pi / 8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let C₁ : ℝ := 2 * Real.jacobiTheta₃ 1 + 1
  have hC₁_pos : 0 < C₁ := by
    have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    positivity
  let C₂ : ℝ := 3 * Real.jacobiTheta₃ 1 ^ 2 * (2 + 4 / Real.pi)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let D₀ : ℝ := Cf * (C₁ * (1 + 2 / a) + C₂)
  let volFd : ℝ := (volume : Measure ℍ).real ModularGroup.fd
  refine ⟨volFd * D₀, c, by positivity, hc, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [PoleSynthesis.levelOneThetaIntegral_sub_eq_setIntegral f ht0, Complex.norm_real]
  have hpt_nn : ∀ τ ∈ ModularGroup.fd,
      0 ≤ Complex.normSq (f τ) * τ.im ^ k * (Real.latticeTheta t τ - 1) := fun τ _ ↦
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k))
      (sub_nonneg.mpr (Real.one_le_latticeTheta ht0 τ))
  have hpt_hi : ∀ τ ∈ ModularGroup.fd,
      Complex.normSq (f τ) * τ.im ^ k * (Real.latticeTheta t τ - 1) ≤
        D₀ * Real.exp (-c * Real.sqrt t) := fun τ hτ ↦ by
    have hy_lo : (1 / 2 : ℝ) ≤ τ.im := PoleSynthesis.one_half_le_im_of_mem_fd hτ
    have hsub := PoleSynthesis.latticeTheta_sub_one_le_two_psi ht0 τ
    have hθ3_nn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    have hterm1 : 2 * Real.riemannPsi (t / τ.im) ≤
        C₁ * (1 + τ.im) * Real.exp (-Real.pi * t / (2 * τ.im)) := by
      have hpsi1 := two_mul_riemannPsi_le_jacobiTheta₃_mul_exp (div_pos ht0 τ.im_pos)
      rw [show 2 / (t / τ.im) = 2 * τ.im / t by field_simp [ht0.ne', τ.im_ne_zero],
        show -Real.pi * (t / τ.im) / 2 = -Real.pi * t / (2 * τ.im) by ring] at hpsi1
      have hsq1 : 1 + Real.sqrt (2 * τ.im / t) ≤ 2 * (1 + τ.im) := by
        have h1 : 2 * τ.im / t ≤ 2 * τ.im := div_le_self (by positivity) ht
        have h2 : Real.sqrt (2 * τ.im / t) ≤ 1 + 2 * τ.im / t := by
          nlinarith [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two τ.im_pos.le) ht0.le),
            sq_nonneg (Real.sqrt (2 * τ.im / t) - 1)]
        linarith
      calc 2 * Real.riemannPsi (t / τ.im)
          ≤ (Real.jacobiTheta₃ 1 * (2 * (1 + τ.im))) * Real.exp (-Real.pi * t / (2 * τ.im)) :=
            hpsi1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq1 hθ3_nn) (Real.exp_pos _).le)
        _ ≤ C₁ * (1 + τ.im) * Real.exp (-Real.pi * t / (2 * τ.im)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            dsimp only [C₁]
            nlinarith [τ.im_pos]
    have hterm2 : 2 * Real.jacobiTheta₃ (t / τ.im) * Real.riemannPsi (t * τ.im) ≤
        C₂ * Real.exp (-c * Real.sqrt t) := by
      have hθ3_le := PoleSynthesis.jacobiTheta₃_le_mul_one_add_sqrt_inv (div_pos ht0 τ.im_pos)
      rw [one_div_div] at hθ3_le
      have hsqrt_τ : 1 + Real.sqrt (τ.im / t) ≤ 2 + τ.im := by
        have h1 : τ.im / t ≤ τ.im := div_le_self τ.im_pos.le ht
        have h2 : Real.sqrt (τ.im / t) ≤ 1 + τ.im / t := by
          nlinarith [Real.sq_sqrt (div_nonneg τ.im_pos.le ht0.le),
            sq_nonneg (Real.sqrt (τ.im / t) - 1)]
        linarith
      have hpsi2 := two_mul_riemannPsi_le_jacobiTheta₃_mul_exp (mul_pos ht0 τ.im_pos)
      have hprod_ge : (1 / 2 : ℝ) ≤ t * τ.im := by nlinarith
      have hsq2 : 1 + Real.sqrt (2 / (t * τ.im)) ≤ 3 := by
        have h4 : 2 / (t * τ.im) ≤ 4 := by
          rw [div_le_iff₀ (mul_pos ht0 τ.im_pos)]
          linarith
        have hsq4 : Real.sqrt (2 / (t * τ.im)) ≤ 2 :=
          (Real.sqrt_le_sqrt h4).trans_eq (by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
        linarith
      have hexp_split : Real.exp (-Real.pi * (t * τ.im) / 2) ≤
          Real.exp (-Real.pi * τ.im / 4) * Real.exp (-c * Real.sqrt t) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsqrt_le_t : Real.sqrt t ≤ t := by
          nlinarith [Real.sq_sqrt ht0.le, Real.one_le_sqrt.mpr ht]
        have hc_pi : c ≤ Real.pi / 8 := min_le_right _ _
        have hcsqrt : c * Real.sqrt t ≤ (Real.pi / 8) * t := by
          nlinarith [Real.sqrt_nonneg t, Real.pi_pos]
        have hty : t / 4 + τ.im / 2 ≤ t * τ.im := by nlinarith
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hty Real.pi_pos.le]
      have hy_lin : (2 + τ.im) * Real.exp (-Real.pi * τ.im / 4) ≤ 2 + 4 / Real.pi := by
        have h1 : Real.exp (-Real.pi * τ.im / 4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
        have h2 : τ.im * Real.exp (-Real.pi * τ.im / 4) ≤ 4 / Real.pi := by
          have hexp_pos_arg : Real.pi * τ.im / 4 ≤ Real.exp (Real.pi * τ.im / 4) := by
            linarith [Real.add_one_le_exp (Real.pi * τ.im / 4)]
          rw [show -Real.pi * τ.im / 4 = -(Real.pi * τ.im / 4) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          calc τ.im = (4 / Real.pi) * (Real.pi * τ.im / 4) := by field_simp [Real.pi_ne_zero]
            _ ≤ (4 / Real.pi) * Real.exp (Real.pi * τ.im / 4) :=
                mul_le_mul_of_nonneg_left hexp_pos_arg (by positivity)
        nlinarith
      calc 2 * Real.jacobiTheta₃ (t / τ.im) * Real.riemannPsi (t * τ.im)
          = Real.jacobiTheta₃ (t / τ.im) * (2 * Real.riemannPsi (t * τ.im)) := by ring
        _ ≤ (Real.jacobiTheta₃ 1 * (2 + τ.im)) *
              (Real.jacobiTheta₃ 1 * 3 * Real.exp (-Real.pi * (t * τ.im) / 2)) :=
            mul_le_mul (hθ3_le.trans (mul_le_mul_of_nonneg_left hsqrt_τ hθ3_nn))
              (hpsi2.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq2 hθ3_nn) (Real.exp_pos _).le))
              (mul_nonneg zero_le_two (Real.riemannPsi_nonneg _)) (by positivity)
        _ ≤ (Real.jacobiTheta₃ 1 * (2 + τ.im)) *
              (Real.jacobiTheta₃ 1 * 3 *
                (Real.exp (-Real.pi * τ.im / 4) * Real.exp (-c * Real.sqrt t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split (by positivity))
              (by positivity)
        _ = (3 * Real.jacobiTheta₃ 1 ^ 2) *
              ((2 + τ.im) * Real.exp (-Real.pi * τ.im / 4)) * Real.exp (-c * Real.sqrt t) := by
            ring
        _ ≤ C₂ * Real.exp (-c * Real.sqrt t) := by
            dsimp only [C₂]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy_lin (by positivity)) (Real.exp_pos _).le
    have hamgm : -(a / 2) * τ.im + (-Real.pi * t / (2 * τ.im)) ≤ -c * Real.sqrt t := by
      let u₁ : ℝ := Real.sqrt ((a / 2) * τ.im)
      let u₂ : ℝ := Real.sqrt (Real.pi * t / (2 * τ.im))
      have hu₁2 : u₁ ^ 2 = (a / 2) * τ.im := Real.sq_sqrt (by positivity)
      have hu₂2 : u₂ ^ 2 = Real.pi * t / (2 * τ.im) := Real.sq_sqrt (by positivity)
      have hprod : u₁ * u₂ = Real.sqrt (a * Real.pi / 4) * Real.sqrt t := by
        rw [← Real.sqrt_mul (by positivity),
          show ((a / 2) * τ.im) * (Real.pi * t / (2 * τ.im)) = (a * Real.pi / 4) * t by
            field_simp [τ.im_ne_zero]
            ring,
          Real.sqrt_mul (by positivity)]
      have hsq : 2 * (u₁ * u₂) ≤ u₁ ^ 2 + u₂ ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
      have hc_le : c * Real.sqrt t ≤ c₁ * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg t)
      dsimp only [c₁] at hc_le
      have hneg : -Real.pi * t / (2 * τ.im) = -(Real.pi * t / (2 * τ.im)) := by ring
      linarith
    have hlin_y : (1 + τ.im) * Real.exp (-(a / 2) * τ.im) ≤ 1 + 2 / a := by
      have h1 : Real.exp (-(a / 2) * τ.im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
      have h2 : τ.im * Real.exp (-(a / 2) * τ.im) ≤ 2 / a := by
        have hexp_pos_arg : (a / 2) * τ.im ≤ Real.exp ((a / 2) * τ.im) := by
          linarith [Real.add_one_le_exp ((a / 2) * τ.im)]
        rw [show -(a / 2) * τ.im = -((a / 2) * τ.im) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        calc τ.im = (2 / a) * ((a / 2) * τ.im) := by field_simp [ha.ne']
          _ ≤ (2 / a) * Real.exp ((a / 2) * τ.im) :=
              mul_le_mul_of_nonneg_left hexp_pos_arg (by positivity)
      nlinarith
    have hprod_term1 :
        Real.exp (-a * τ.im) * (C₁ * (1 + τ.im) * Real.exp (-Real.pi * t / (2 * τ.im))) ≤
          C₁ * (1 + 2 / a) * Real.exp (-c * Real.sqrt t) := by
      have hsplit_a : Real.exp (-a * τ.im) =
          Real.exp (-(a / 2) * τ.im) * Real.exp (-(a / 2) * τ.im) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hexp_amgm : Real.exp (-(a / 2) * τ.im) * Real.exp (-Real.pi * t / (2 * τ.im)) ≤
          Real.exp (-c * Real.sqrt t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hamgm
      calc Real.exp (-a * τ.im) * (C₁ * (1 + τ.im) * Real.exp (-Real.pi * t / (2 * τ.im)))
          = C₁ * ((1 + τ.im) * Real.exp (-(a / 2) * τ.im)) *
              (Real.exp (-(a / 2) * τ.im) * Real.exp (-Real.pi * t / (2 * τ.im))) := by
            rw [hsplit_a]
            ring
        _ ≤ C₁ * (1 + 2 / a) * Real.exp (-c * Real.sqrt t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin_y hC₁_pos.le) hexp_amgm
              (by positivity) (by positivity)
    have hprod_term2 :
        Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t)) ≤
          C₂ * Real.exp (-c * Real.sqrt t) := by
      have h1 : Real.exp (-a * τ.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
      calc Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t))
          ≤ 1 * (C₂ * Real.exp (-c * Real.sqrt t)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C₂ * Real.exp (-c * Real.sqrt t) := one_mul _
    calc Complex.normSq (f τ) * τ.im ^ k * (Real.latticeTheta t τ - 1)
        ≤ (Cf * Real.exp (-a * τ.im)) *
            (C₁ * (1 + τ.im) * Real.exp (-Real.pi * t / (2 * τ.im)) +
              C₂ * Real.exp (-c * Real.sqrt t)) :=
          mul_le_mul (hf_dec τ hτ) (hsub.trans (add_le_add hterm1 hterm2))
            (sub_nonneg.mpr (Real.one_le_latticeTheta ht0 τ)) (by positivity)
      _ = Cf * (Real.exp (-a * τ.im) * (C₁ * (1 + τ.im) * Real.exp (-Real.pi * t / (2 * τ.im))) +
            Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t))) := by ring
      _ ≤ Cf * (C₁ * (1 + 2 / a) * Real.exp (-c * Real.sqrt t) +
            C₂ * Real.exp (-c * Real.sqrt t)) :=
          mul_le_mul_of_nonneg_left (add_le_add hprod_term1 hprod_term2) hCf.le
      _ = D₀ * Real.exp (-c * Real.sqrt t) := by
          dsimp only [D₀]
          ring
  rw [Real.norm_of_nonneg
    (setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ hτ ↦ hpt_nn τ hτ)]
  have hint_const : IntegrableOn (fun _ : ℍ ↦ D₀ * Real.exp (-c * Real.sqrt t))
      ModularGroup.fd volume := integrableOn_const ModularGroup.volume_fd_lt_top.ne
  have hle := setIntegral_mono_on (PoleSynthesis.integrableOn_levelOneTheta_sub_one f ht0)
    hint_const ModularGroup.isClosed_fd.measurableSet hpt_hi
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, ← mul_assoc] at hle
  exact hle

/-- Rapid decay `(levelOneThetaIntegral f t - levelOnePeterssonSelf f) = O(t ^ r)` as `t → ∞` for
every real exponent `r : ℝ`. -/
theorem levelOneThetaIntegral_sub_isBigO_rpow {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) (r : ℝ) :
    (fun t : ℝ ↦ PoleSynthesis.levelOneThetaIntegral f t -
        (PoleSynthesis.levelOnePeterssonSelf f : ℂ)) =O[atTop]
      fun t : ℝ ↦ t ^ r := by
  obtain ⟨D, c, _, hc, hbound⟩ := levelOneTheta_sub_exp_sqrt_bound f
  have h1 : (fun t : ℝ ↦ PoleSynthesis.levelOneThetaIntegral f t -
        (PoleSynthesis.levelOnePeterssonSelf f : ℂ)) =O[atTop]
      fun t : ℝ ↦ Real.exp (-c * Real.sqrt t) := by
    refine IsBigO.of_bound D ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbound t ht
  exact h1.trans (PoleSynthesis.exp_neg_mul_sqrt_isBigO_rpow hc r)

/-- Weight-`1` Mellin `WeakFEPair` attached to `PoleSynthesis.levelOneThetaIntegral f` on
`S_k(Γ_1(1))`, with constant terms `f₀ = g₀ = (PoleSynthesis.levelOnePeterssonSelf f : ℂ)` and
root number `ε = 1`. -/
noncomputable def levelOneThetaWeakFEPair {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) : WeakFEPair ℂ where
  f := PoleSynthesis.levelOneThetaIntegral f
  g := PoleSynthesis.levelOneThetaIntegral f
  k := 1
  ε := 1
  f₀ := (PoleSynthesis.levelOnePeterssonSelf f : ℂ)
  g₀ := (PoleSynthesis.levelOnePeterssonSelf f : ℂ)
  hf_int := (PoleSynthesis.continuousOn_levelOneThetaIntegral f).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (PoleSynthesis.continuousOn_levelOneThetaIntegral f).locallyIntegrableOn
    measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq _ hx := PoleSynthesis.levelOneThetaIntegral_inv f hx
  hf_top := levelOneThetaIntegral_sub_isBigO_rpow f
  hg_top := levelOneThetaIntegral_sub_isBigO_rpow f

/-- Left transform function of `levelOneThetaWeakFEPair f`. -/
@[simp]
theorem levelOneThetaWeakFEPair_f {k : ℤ} (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    (levelOneThetaWeakFEPair f).f = PoleSynthesis.levelOneThetaIntegral f :=
  rfl

/-- Left constant term of `levelOneThetaWeakFEPair f`. -/
@[simp]
theorem levelOneThetaWeakFEPair_f₀ {k : ℤ} (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    (levelOneThetaWeakFEPair f).f₀ = (PoleSynthesis.levelOnePeterssonSelf f : ℂ) :=
  rfl

/-- Right constant term of `levelOneThetaWeakFEPair f`. -/
@[simp]
theorem levelOneThetaWeakFEPair_g₀ {k : ℤ} (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    (levelOneThetaWeakFEPair f).g₀ = (PoleSynthesis.levelOnePeterssonSelf f : ℂ) :=
  rfl

/-- Weight of `levelOneThetaWeakFEPair f`. -/
@[simp]
theorem levelOneThetaWeakFEPair_k {k : ℤ} (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    (levelOneThetaWeakFEPair f).k = 1 :=
  rfl

/-- Root number of `levelOneThetaWeakFEPair f`. -/
@[simp]
theorem levelOneThetaWeakFEPair_ε {k : ℤ} (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    (levelOneThetaWeakFEPair f).ε = 1 :=
  rfl

end LevelOneRankinUnfolding

end ModularSymbols.RankinEdge.RealAsymptotic
