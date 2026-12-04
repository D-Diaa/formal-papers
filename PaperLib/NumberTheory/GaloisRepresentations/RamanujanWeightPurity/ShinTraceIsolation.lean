module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases

/-!
# Effective Hecke-Galois Trace Isolation and Purity Inheritance in Shimura Cohomology

This module develops the unconditional theory of effective cohomological Hecke-Galois
decompositions, commutative spherical Hecke idempotent projectors, and subconstituent weight-purity
inheritance under standard Lean axioms, grounded in Kottwitz (1992), Shin (2011, *Ann. of Math.*
173, §§5–6, Theorem 6.1 and Corollary 6.2), and Caraiani (2012, *Duke Math. J.* 161, §§3, 6–7).

Once endoscopic stabilization and regular-weight vanishing outside the middle degree concentrate
étale cohomology into $H^{n-1}_{\mathrm{ét}}(X_{\overline{E}}, \mathcal{L}_\xi)$, the resulting
$\mathbb{T}^S \times G_E$-module decomposes with nonnegative multiplicities $m_a \in \mathbb{N}$.
Nonnegative archimedean moment bounds forbid inter-packet cancellation and bound each active
eigenvalue above by $q^{w/2}$. Combined with the single total Poincaré-duality determinant on
$H^{n-1}_{\mathrm{ét}}$, this forces $|\alpha_{a,i}| = q^{w/2}$ on every active constituent, while
Lagrange projectors in `MvPolynomial ι ℂ` isolate individual Frobenius traces.

## Main declarations

- `EffectiveCohomologyPacket`, `VirtualCohomologyPacket`: effective (`ℕ`) and virtual (`ℤ`) packets.
- `norm_le_of_nonneg_moment_bound`: archimedean non-cancellation bound for nonnegative moments.
- `eq_of_nonneg_le_of_prod_eq`: finite product rigidity under pointwise upper bounds.
- `pure_of_upper_bound_and_total_det`, `pure_of_effective_sum_pure`: total-determinant squeeze.
- `heckeIdempotent`, `hecke_trace_isolation`: multivariate Lagrange Hecke trace isolation.
- `isolated_trace_ramanujan_bound_and_purity`: combined Shin–Caraiani trace isolation and purity.
- `virtual_cancellation_breaks_purity`: signed Grothendieck sign-cancellation counterexample.

## Source correspondence

- Companion outline `ShinTraceIsolation.tex` (`\label{sec:ag05-sti-main}`):
  - `\label{def:ag05-sti-effective-packet}`: `EffectiveCohomologyPacket`
  - `\label{def:ag05-sti-cohomological-invariants}`: `EffectiveCohomologyPacket.totalNormMoment`
  - `\label{def:ag05-sti-purity-predicates}`: `EffectiveCohomologyPacket.IsPureOfWeight`
  - `\label{def:ag05-sti-virtual-packet}`: `VirtualCohomologyPacket`
  - `\label{lem:ag05-sti-nonneg-moment-bound}`: `norm_le_of_nonneg_moment_bound`
  - `\label{prop:ag05-sti-packet-upper-bound}`: `frobEig_norm_le_of_total_moment_bound`
  - `\label{lem:ag05-sti-prod-squeeze}`: `eq_of_nonneg_le_of_prod_eq`
  - `\label{thm:ag05-sti-total-det-squeeze}`: `pure_of_upper_bound_and_total_det`
  - `\label{thm:ag05-sti-moment-total-poincare-purity}`: `pure_of_effective_sum_pure`
  - `\label{cor:ag05-sti-component-poincare-purity}`: `pure_of_moment_bound_and_component_det`
  - `\label{def:ag05-sti-hecke-eval}`: `heckeEval`
  - `\label{lem:ag05-sti-linear-factor}`: `heckeEval_linearHeckeFactor_left`
  - `\label{def:ag05-sti-hecke-idempotent}`: `heckeIdempotent`
  - `\label{thm:ag05-sti-idempotent-kronecker}`: `heckeEval_heckeIdempotent`
  - `\label{thm:ag05-sti-hecke-trace-isolation}`: `hecke_trace_isolation`
  - `\label{cor:ag05-sti-shin-caraiani-bridge}`: `isolated_trace_ramanujan_bound_and_purity`
  - `\label{ex:ag05-sti-two-packet-q2}`: `twoPacketModCurveQ2_isolated_and_pure`
  - `\label{ex:ag05-sti-three-packet-q3}`: `threePacketShimuraQ3_isolated_and_pure`
  - `\label{thm:ag05-sti-virtual-cancellation}`: `virtual_cancellation_breaks_purity`
  - `\label{prop:ag05-sti-hypothesis-sharpness}`: `no_idempotent_of_equal_heckeChar`
-/

@[expose] public section

namespace GaloisRepresentations.RamanujanWeightPurity.ShinTraceIsolation

universe u

/-! ### Effective and Virtual Cohomological Hecke-Galois Packets -/

/-- Effective (`ℕ`-multiplicity) cohomological Hecke-Galois packet of size `k` and Galois rank `n`
over spherical Hecke operator index type `ι`. -/
@[ext]
structure EffectiveCohomologyPacket (ι : Type u) (k n : ℕ) where
  /-- Nonnegative integral multiplicity `m_a ∈ ℕ` of the `a`-th isotypic component. -/
  mult : Fin k → ℕ
  /-- Spherical Hecke character `χ_a : ι → ℂ` on the `a`-th isotypic component. -/
  heckeChar : Fin k → ι → ℂ
  /-- Tuple of `n` unramified Frobenius eigenvalues `(α_{a,1}, …, α_{a,n}) ∈ ℂ^n`. -/
  frobEig : Fin k → Fin n → ℂ

/-- Virtual (`ℤ`-multiplicity) Grothendieck cohomological Hecke-Galois packet of size `k` and
Galois rank `n` over `ι`. -/
@[ext]
structure VirtualCohomologyPacket (ι : Type u) (k n : ℕ) where
  /-- Signed Grothendieck multiplicity `μ_a ∈ ℤ` of the `a`-th isotypic component. -/
  mult : Fin k → ℤ
  /-- Spherical Hecke character `χ_a : ι → ℂ` on the `a`-th isotypic component. -/
  heckeChar : Fin k → ι → ℂ
  /-- Tuple of `n` unramified Frobenius eigenvalues `(α_{a,1}, …, α_{a,n}) ∈ ℂ^n`. -/
  frobEig : Fin k → Fin n → ℂ

namespace EffectiveCohomologyPacket

section Invariants

variable {ι : Type u} {k n : ℕ}

/-- Total isotypic multiplicity `∑ a, m_a` of an effective cohomological packet. -/
def totalMultiplicity (P : EffectiveCohomologyPacket ι k n) : ℕ := ∑ a : Fin k, P.mult a

/-- Definitional expansion of `EffectiveCohomologyPacket.totalMultiplicity`. -/
theorem totalMultiplicity_def (P : EffectiveCohomologyPacket ι k n) :
    P.totalMultiplicity = ∑ a : Fin k, P.mult a := rfl

/-- Total cohomological dimension `(∑ a, m_a) * n` of an effective cohomological packet. -/
def totalRank (P : EffectiveCohomologyPacket ι k n) : ℕ := (∑ a : Fin k, P.mult a) * n

/-- Definitional expansion of `EffectiveCohomologyPacket.totalRank`. -/
theorem totalRank_def (P : EffectiveCohomologyPacket ι k n) :
    P.totalRank = (∑ a : Fin k, P.mult a) * n := rfl

/-- Compatibility between `totalRank` and `totalMultiplicity`. -/
@[simp] theorem totalRank_eq_totalMultiplicity_mul (P : EffectiveCohomologyPacket ι k n) :
    P.totalRank = P.totalMultiplicity * n := rfl

/-- The `r`-th Frobenius power trace `∑ i, α_{a,i}^r` of the `a`-th constituent. -/
def constituentFrobTrace (P : EffectiveCohomologyPacket ι k n) (a : Fin k) (r : ℕ) : ℂ :=
  ∑ i : Fin n, (P.frobEig a i) ^ r

/-- Definitional expansion of `EffectiveCohomologyPacket.constituentFrobTrace`. -/
theorem constituentFrobTrace_def (P : EffectiveCohomologyPacket ι k n) (a : Fin k) (r : ℕ) :
    P.constituentFrobTrace a r = ∑ i : Fin n, (P.frobEig a i) ^ r := rfl

/-- At exponent `r = 0`, the constituent Frobenius trace equals the Galois rank `n`. -/
@[simp] theorem constituentFrobTrace_zero (P : EffectiveCohomologyPacket ι k n) (a : Fin k) :
    P.constituentFrobTrace a 0 = (n : ℂ) := by
  simp only [constituentFrobTrace, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Total `r`-th Frobenius trace `∑ a, m_a * ∑ i, α_{a,i}^r` on middle-degree cohomology. -/
def totalFrobTrace (P : EffectiveCohomologyPacket ι k n) (r : ℕ) : ℂ :=
  ∑ a : Fin k, (P.mult a : ℂ) * ∑ i : Fin n, (P.frobEig a i) ^ r

/-- Definitional expansion of `EffectiveCohomologyPacket.totalFrobTrace`. -/
theorem totalFrobTrace_def (P : EffectiveCohomologyPacket ι k n) (r : ℕ) :
    P.totalFrobTrace r = ∑ a : Fin k, (P.mult a : ℂ) * ∑ i : Fin n, (P.frobEig a i) ^ r := rfl

/-- Total even-power archimedean norm moment `∑ a, m_a * ∑ i, ‖α_{a,i}‖^(2 * r)`. -/
noncomputable def totalNormMoment (P : EffectiveCohomologyPacket ι k n) (r : ℕ) : ℝ :=
  ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r)

/-- Definitional expansion of `EffectiveCohomologyPacket.totalNormMoment`. -/
theorem totalNormMoment_def (P : EffectiveCohomologyPacket ι k n) (r : ℕ) :
    P.totalNormMoment r =
      ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r) := rfl

/-- Every even-power norm moment of an effective packet is nonnegative. -/
theorem totalNormMoment_nonneg (P : EffectiveCohomologyPacket ι k n) (r : ℕ) :
    0 ≤ P.totalNormMoment r := by
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg (P.mult a)) ?_
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (norm_nonneg (P.frobEig a i)) (2 * r)

/-- At `r = 0`, the total norm moment equals the total cohomological rank. -/
@[simp] theorem totalNormMoment_zero (P : EffectiveCohomologyPacket ι k n) :
    P.totalNormMoment 0 = ((∑ a : Fin k, P.mult a) * n : ℝ) := by
  simp only [totalNormMoment, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul, Nat.cast_sum]

/-- Norm of the Frobenius determinant `∏ i, ‖α_{a,i}‖` on the `a`-th constituent. -/
noncomputable def constituentDetNorm (P : EffectiveCohomologyPacket ι k n) (a : Fin k) : ℝ :=
  ∏ i : Fin n, ‖P.frobEig a i‖

/-- Definitional expansion of `EffectiveCohomologyPacket.constituentDetNorm`. -/
theorem constituentDetNorm_def (P : EffectiveCohomologyPacket ι k n) (a : Fin k) :
    P.constituentDetNorm a = ∏ i : Fin n, ‖P.frobEig a i‖ := rfl

/-- Total Frobenius determinant norm `∏ a, (∏ i, ‖α_{a,i}‖) ^ m_a` on middle-degree cohomology. -/
noncomputable def totalDetNorm (P : EffectiveCohomologyPacket ι k n) : ℝ :=
  ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a

/-- Definitional expansion of `EffectiveCohomologyPacket.totalDetNorm`. -/
theorem totalDetNorm_def (P : EffectiveCohomologyPacket ι k n) :
    P.totalDetNorm = ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a := rfl

/-- Factorization of `totalDetNorm` over `constituentDetNorm`. -/
theorem totalDetNorm_eq_prod_constituent (P : EffectiveCohomologyPacket ι k n) :
    P.totalDetNorm = ∏ a : Fin k, (P.constituentDetNorm a) ^ P.mult a := rfl

/-- The complex total determinant norm `‖∏ a, (∏ i, α_{a,i}) ^ m_a‖` equals `P.totalDetNorm`. -/
theorem norm_complexTotalDet_eq_totalDetNorm (P : EffectiveCohomologyPacket ι k n) :
    ‖∏ a : Fin k, (∏ i : Fin n, P.frobEig a i) ^ P.mult a‖ = P.totalDetNorm := by
  rw [totalDetNorm_def, norm_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [norm_pow, norm_prod]

/-- Constituent `a` of `P` is pure of weight `w` relative to `q` if `‖α_{a,i}‖ = q ^ (w / 2)`. -/
def IsConstituentPureOfWeight (P : EffectiveCohomologyPacket ι k n) (q w : ℝ) (a : Fin k) : Prop :=
  ∀ i : Fin n, ‖P.frobEig a i‖ = q ^ (w / 2)

/-- Definitional expansion of `EffectiveCohomologyPacket.IsConstituentPureOfWeight`. -/
theorem isConstituentPureOfWeight_def (P : EffectiveCohomologyPacket ι k n) (q w : ℝ) (a : Fin k) :
    P.IsConstituentPureOfWeight q w a = (∀ i : Fin n, ‖P.frobEig a i‖ = q ^ (w / 2)) := rfl

/-- Packet `P` is pure of weight `w` relative to `q` if every constituent with `0 < P.mult a` has
all Frobenius norms equal to `q ^ (w / 2)`. -/
def IsPureOfWeight (P : EffectiveCohomologyPacket ι k n) (q w : ℝ) : Prop :=
  ∀ a : Fin k, 0 < P.mult a → ∀ i : Fin n, ‖P.frobEig a i‖ = q ^ (w / 2)

/-- Definitional expansion of `EffectiveCohomologyPacket.IsPureOfWeight`. -/
theorem isPureOfWeight_def (P : EffectiveCohomologyPacket ι k n) (q w : ℝ) :
    P.IsPureOfWeight q w =
      (∀ a : Fin k, 0 < P.mult a → ∀ i : Fin n, ‖P.frobEig a i‖ = q ^ (w / 2)) := rfl

/-- Packet `P` is pairwise Hecke-separated if distinct constituents disagree at some `t : ι`. -/
def PairwiseHeckeSeparated (P : EffectiveCohomologyPacket ι k n) : Prop :=
  ∀ a b : Fin k, a ≠ b → ∃ t : ι, P.heckeChar a t ≠ P.heckeChar b t

/-- Definitional expansion of `EffectiveCohomologyPacket.PairwiseHeckeSeparated`. -/
theorem pairwiseHeckeSeparated_def (P : EffectiveCohomologyPacket ι k n) :
    P.PairwiseHeckeSeparated =
      (∀ a b : Fin k, a ≠ b → ∃ t : ι, P.heckeChar a t ≠ P.heckeChar b t) := rfl

/-- Canonical embedding of an effective packet into virtual Grothendieck cohomology packets. -/
def toVirtual (P : EffectiveCohomologyPacket ι k n) : VirtualCohomologyPacket ι k n where
  mult a := (P.mult a : ℤ)
  heckeChar := P.heckeChar
  frobEig := P.frobEig

/-- Definitional expansion of `EffectiveCohomologyPacket.toVirtual`. -/
theorem toVirtual_def (P : EffectiveCohomologyPacket ι k n) :
    P.toVirtual =
      { mult := fun a ↦ (P.mult a : ℤ), heckeChar := P.heckeChar, frobEig := P.frobEig } := rfl

/-- Multiplicity field of `P.toVirtual`. -/
@[simp] theorem toVirtual_mult (P : EffectiveCohomologyPacket ι k n) (a : Fin k) :
    P.toVirtual.mult a = (P.mult a : ℤ) := rfl

/-- Hecke character field of `P.toVirtual`. -/
@[simp] theorem toVirtual_heckeChar (P : EffectiveCohomologyPacket ι k n) :
    P.toVirtual.heckeChar = P.heckeChar := rfl

/-- Frobenius eigenvalue field of `P.toVirtual`. -/
@[simp] theorem toVirtual_frobEig (P : EffectiveCohomologyPacket ι k n) :
    P.toVirtual.frobEig = P.frobEig := rfl

end Invariants

end EffectiveCohomologyPacket

namespace VirtualCohomologyPacket

section Invariants

variable {ι : Type u} {k n : ℕ}

/-- Signed `r`-th virtual Frobenius trace `∑ a, μ_a * ∑ i, α_{a,i}^r` in the Grothendieck group. -/
def virtualFrobTrace (V : VirtualCohomologyPacket ι k n) (r : ℕ) : ℂ :=
  ∑ a : Fin k, (V.mult a : ℂ) * ∑ i : Fin n, (V.frobEig a i) ^ r

/-- Definitional expansion of `VirtualCohomologyPacket.virtualFrobTrace`. -/
theorem virtualFrobTrace_def (V : VirtualCohomologyPacket ι k n) (r : ℕ) :
    V.virtualFrobTrace r = ∑ a : Fin k, (V.mult a : ℂ) * ∑ i : Fin n, (V.frobEig a i) ^ r := rfl

/-- Signed even-power virtual norm moment `∑ a, μ_a * ∑ i, ‖α_{a,i}‖^(2 * r)`. -/
noncomputable def virtualNormMoment (V : VirtualCohomologyPacket ι k n) (r : ℕ) : ℝ :=
  ∑ a : Fin k, (V.mult a : ℝ) * ∑ i : Fin n, ‖V.frobEig a i‖ ^ (2 * r)

/-- Definitional expansion of `VirtualCohomologyPacket.virtualNormMoment`. -/
theorem virtualNormMoment_def (V : VirtualCohomologyPacket ι k n) (r : ℕ) :
    V.virtualNormMoment r =
      ∑ a : Fin k, (V.mult a : ℝ) * ∑ i : Fin n, ‖V.frobEig a i‖ ^ (2 * r) := rfl

/-- Signed virtual Frobenius determinant norm `∏ a, (∏ i, ‖α_{a,i}‖) ^ μ_a` (with `ℤ`-powers). -/
noncomputable def virtualDetNorm (V : VirtualCohomologyPacket ι k n) : ℝ :=
  ∏ a : Fin k, (∏ i : Fin n, ‖V.frobEig a i‖) ^ V.mult a

/-- Definitional expansion of `VirtualCohomologyPacket.virtualDetNorm`. -/
theorem virtualDetNorm_def (V : VirtualCohomologyPacket ι k n) :
    V.virtualDetNorm = ∏ a : Fin k, (∏ i : Fin n, ‖V.frobEig a i‖) ^ V.mult a := rfl

/-- Constituent `a` of a virtual packet `V` is pure of weight `w` relative to `q`. -/
def IsConstituentPureOfWeight (V : VirtualCohomologyPacket ι k n) (q w : ℝ) (a : Fin k) : Prop :=
  ∀ i : Fin n, ‖V.frobEig a i‖ = q ^ (w / 2)

/-- Definitional expansion of `VirtualCohomologyPacket.IsConstituentPureOfWeight`. -/
theorem isConstituentPureOfWeight_def (V : VirtualCohomologyPacket ι k n) (q w : ℝ) (a : Fin k) :
    V.IsConstituentPureOfWeight q w a = (∀ i : Fin n, ‖V.frobEig a i‖ = q ^ (w / 2)) := rfl

/-- Virtual trace of `P.toVirtual` agrees with `P.totalFrobTrace`. -/
@[simp] theorem toVirtual_virtualFrobTrace (P : EffectiveCohomologyPacket ι k n) (r : ℕ) :
    P.toVirtual.virtualFrobTrace r = P.totalFrobTrace r := by
  simp only [virtualFrobTrace, EffectiveCohomologyPacket.totalFrobTrace,
    EffectiveCohomologyPacket.toVirtual_mult, EffectiveCohomologyPacket.toVirtual_frobEig,
    Int.cast_natCast]

/-- Virtual norm moment of `P.toVirtual` agrees with `P.totalNormMoment`. -/
@[simp] theorem toVirtual_virtualNormMoment (P : EffectiveCohomologyPacket ι k n) (r : ℕ) :
    P.toVirtual.virtualNormMoment r = P.totalNormMoment r := by
  simp only [virtualNormMoment, EffectiveCohomologyPacket.totalNormMoment,
    EffectiveCohomologyPacket.toVirtual_mult, EffectiveCohomologyPacket.toVirtual_frobEig,
    Int.cast_natCast]

/-- Virtual determinant norm of `P.toVirtual` agrees with `P.totalDetNorm`. -/
@[simp] theorem toVirtual_virtualDetNorm (P : EffectiveCohomologyPacket ι k n) :
    P.toVirtual.virtualDetNorm = P.totalDetNorm := by
  simp only [virtualDetNorm, EffectiveCohomologyPacket.totalDetNorm,
    EffectiveCohomologyPacket.toVirtual_mult, EffectiveCohomologyPacket.toVirtual_frobEig,
    zpow_natCast]

end Invariants

end VirtualCohomologyPacket

/-! ### Nonnegative Moment Non-Cancellation Lemma -/

/-- Bernoulli lower bound `(1 + η) ^ r ≥ 1 + r * η` for nonnegative `η ≥ 0`. -/
private lemma one_add_mul_le_pow_of_nonneg {η : ℝ} (hη : 0 ≤ η) (r : ℕ) :
    1 + (r : ℝ) * η ≤ (1 + η) ^ r := by
  induction r with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, le_refl]
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ 1 + η := by linarith
    have hstep : (1 + (m : ℝ) * η) * (1 + η) ≤ (1 + η) ^ m * (1 + η) :=
      mul_le_mul_of_nonneg_right ih h1
    have hsq : 0 ≤ (m : ℝ) * (η * η) := mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hη hη)
    linarith

/-- Scalar archimedean bound: if `0 < c`, `0 < R`, and `c * x ^ (2 * r) ≤ M * R ^ (2 * r)` for all
`r ≥ 1`, then `x ≤ R`. -/
private lemma le_of_pos_mul_even_pow_le {c x R M : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hMom : ∀ r : ℕ, 1 ≤ r → c * x ^ (2 * r) ≤ M * R ^ (2 * r)) :
    x ≤ R := by
  by_contra hlt
  push Not at hlt
  have hdiv : 1 < x / R := (one_lt_div hR).mpr hlt
  set ρ : ℝ := (x / R) ^ 2
  have hρ : 1 < ρ := by nlinarith
  set η : ℝ := ρ - 1
  have hη : 0 < η := sub_pos.mpr hρ
  have hcη : 0 < c * η := mul_pos hc hη
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt ((M - c) / (c * η))
  set r : ℕ := max r₀ 1
  have hr_ge_one : 1 ≤ r := le_max_right r₀ 1
  have hr₀_le : (r₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_left r₀ 1)
  have hmul_gt : M - c < (r : ℝ) * (c * η) := (div_lt_iff₀ hcη).mp (lt_of_lt_of_le hr₀ hr₀_le)
  have hbern : 1 + (r : ℝ) * η ≤ ρ ^ r := by
    have hb := one_add_mul_le_pow_of_nonneg (le_of_lt hη) r
    rwa [add_sub_cancel 1 ρ] at hb
  have hpow_id : ρ ^ r * R ^ (2 * r) = x ^ (2 * r) := by
    have hxR : x / R * R = x := div_mul_cancel₀ x (ne_of_gt hR)
    calc
      ρ ^ r * R ^ (2 * r) = ((x / R) ^ 2) ^ r * (R ^ 2) ^ r := by rw [pow_mul R 2 r]
      _ = ((x / R * R) ^ 2) ^ r := by rw [← mul_pow, ← mul_pow]
      _ = x ^ (2 * r) := by rw [hxR, ← pow_mul]
  have hR2r_pos : 0 < R ^ (2 * r) := pow_pos hR (2 * r)
  have hlower : c * (1 + (r : ℝ) * η) * R ^ (2 * r) ≤ c * x ^ (2 * r) := by
    calc
      c * (1 + (r : ℝ) * η) * R ^ (2 * r) ≤ c * ρ ^ r * R ^ (2 * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern (le_of_lt hc))
          (le_of_lt hR2r_pos)
      _ = c * (ρ ^ r * R ^ (2 * r)) := by ring
      _ = c * x ^ (2 * r) := by rw [hpow_id]
  have hcancel : c * (1 + (r : ℝ) * η) ≤ M :=
    le_of_mul_le_mul_right (le_trans hlower (hMom r hr_ge_one)) hR2r_pos
  linarith

/-- **Archimedean Non-Cancellation Lemma** over `Fin m`: if nonnegative weights `0 ≤ c j` satisfy
`∑ j : Fin m, c j * ‖z j‖ ^ (2 * r) ≤ M * R ^ (2 * r)` for all `r ≥ 1` with `0 < R`, then every
constituent `j : Fin m` with strictly positive multiplicity `0 < c j` satisfies `‖z j‖ ≤ R`. -/
theorem norm_le_of_nonneg_moment_bound
    {m : ℕ} (c : Fin m → ℝ) (z : Fin m → ℂ) (R M : ℝ)
    (hc : ∀ j : Fin m, 0 ≤ c j) (hR : 0 < R)
    (hMom : ∀ r : ℕ, 1 ≤ r → ∑ j : Fin m, c j * ‖z j‖ ^ (2 * r) ≤ M * R ^ (2 * r))
    (j : Fin m) (hcj : 0 < c j) :
    ‖z j‖ ≤ R := by
  apply le_of_pos_mul_even_pow_le (M := M) hcj hR
  intro r hr
  have hsingle : c j * ‖z j‖ ^ (2 * r) ≤ ∑ i : Fin m, c i * ‖z i‖ ^ (2 * r) :=
    Finset.single_le_sum (f := fun i : Fin m ↦ c i * ‖z i‖ ^ (2 * r))
      (fun i _ ↦ mul_nonneg (hc i) (pow_nonneg (norm_nonneg (z i)) (2 * r))) (Finset.mem_univ j)
  exact le_trans hsingle (hMom r hr)

/-- Algebraic identity `(q ^ (w / 2)) ^ (2 * r) = q ^ ((r : ℝ) * w)` for `0 < q`. -/
private lemma rpow_half_pow_two_mul {q : ℝ} (hq : 0 < q) (w : ℝ) (r : ℕ) :
    (q ^ (w / 2)) ^ (2 * r) = q ^ ((r : ℝ) * w) := by
  rw [← Real.rpow_natCast (q ^ (w / 2)) (2 * r)]
  rw [← Real.rpow_mul (le_of_lt hq) (w / 2) ((2 * r : ℕ) : ℝ)]
  congr 1
  push_cast
  ring

/-- On an effective cohomological packet `P`, a total archimedean moment bound
`∑ a, m_a * ∑ i, ‖α_{a,i}‖ ^ (2 * r) ≤ M * q ^ (r * w)` (`0 < q`) forces `‖α_{a,i}‖ ≤ q ^ (w / 2)`
for every active constituent `0 < P.mult a` and every eigenvalue index `i : Fin n`. -/
theorem frobEig_norm_le_of_total_moment_bound
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w M : ℝ) (hq : 0 < q)
    (hMom : ∀ r : ℕ, 1 ≤ r →
      ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r) ≤
        M * q ^ ((r : ℝ) * w))
    (a : Fin k) (ha : 0 < P.mult a) (i : Fin n) :
    ‖P.frobEig a i‖ ≤ q ^ (w / 2) := by
  apply le_of_pos_mul_even_pow_le (M := M) (Nat.cast_pos.mpr ha) (Real.rpow_pos_of_pos hq (w / 2))
  intro r hr
  have hinner : ‖P.frobEig a i‖ ^ (2 * r) ≤ ∑ j : Fin n, ‖P.frobEig a j‖ ^ (2 * r) :=
    Finset.single_le_sum (f := fun j : Fin n ↦ ‖P.frobEig a j‖ ^ (2 * r))
      (fun j _ ↦ pow_nonneg (norm_nonneg (P.frobEig a j)) (2 * r)) (Finset.mem_univ i)
  have hterm :
      (P.mult a : ℝ) * ‖P.frobEig a i‖ ^ (2 * r) ≤
        (P.mult a : ℝ) * ∑ j : Fin n, ‖P.frobEig a j‖ ^ (2 * r) :=
    mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (P.mult a))
  have houter :
      (P.mult a : ℝ) * ∑ j : Fin n, ‖P.frobEig a j‖ ^ (2 * r) ≤
        ∑ b : Fin k, (P.mult b : ℝ) * ∑ j : Fin n, ‖P.frobEig b j‖ ^ (2 * r) :=
    Finset.single_le_sum
      (f := fun b : Fin k ↦ (P.mult b : ℝ) * ∑ j : Fin n, ‖P.frobEig b j‖ ^ (2 * r))
      (fun b _ ↦ mul_nonneg (Nat.cast_nonneg (P.mult b))
        (Finset.sum_nonneg fun j _ ↦ pow_nonneg (norm_nonneg (P.frobEig b j)) (2 * r)))
      (Finset.mem_univ a)
  have hbound : (P.mult a : ℝ) * ‖P.frobEig a i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w) :=
    le_trans hterm (le_trans houter (hMom r hr))
  rwa [← rpow_half_pow_two_mul hq w r] at hbound

/-! ### Finite Product Rigidity and Total-Determinant Purity Squeeze -/

/-- Monotonicity of finite real products with nonnegative factors. -/
private lemma prod_le_prod_of_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    have ht_sub : ∀ x ∈ t, x ∈ insert a t := fun x hx ↦ Finset.mem_insert_of_mem hx
    exact mul_le_mul (hle a ha_mem)
      (ih (fun x hx ↦ hf x (ht_sub x hx)) (fun x hx ↦ hle x (ht_sub x hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (ht_sub x hx)) (le_trans (hf a ha_mem) (hle a ha_mem))

/-- Finite product of powers with a common base `∏ x ∈ s, b ^ e x = b ^ ∑ x ∈ s, e x`. -/
private lemma prod_pow_eq_pow_sum {α : Type*} (s : Finset α) (b : ℝ) (e : α → ℕ) :
    ∏ x ∈ s, b ^ e x = b ^ (∑ x ∈ s, e x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert a t hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, pow_add, ih]

/-- **Finite Product Rigidity Lemma**: if `0 ≤ f x ≤ g x` and `0 < g x` on a finite type `α`, and
`∏ x, f x = ∏ x, g x`, then `f x = g x` for every `x : α`. -/
theorem eq_of_nonneg_le_of_prod_eq
    {α : Type*} [Fintype α] (f g : α → ℝ)
    (hf : ∀ x : α, 0 ≤ f x) (hle : ∀ x : α, f x ≤ g x) (hg : ∀ x : α, 0 < g x)
    (hprod : ∏ x : α, f x = ∏ x : α, g x) (x₀ : α) :
    f x₀ = g x₀ := by
  classical
  by_contra hne
  have hlt : f x₀ < g x₀ := lt_of_le_of_ne (hle x₀) hne
  set Pf : ℝ := ∏ x ∈ Finset.univ.erase x₀, f x
  set Pg : ℝ := ∏ x ∈ Finset.univ.erase x₀, g x
  have hPf_nonneg : 0 ≤ Pf := Finset.prod_nonneg fun x _ ↦ hf x
  have hPf_le_Pg : Pf ≤ Pg :=
    prod_le_prod_of_nonneg (Finset.univ.erase x₀) f g (fun x _ ↦ hf x) (fun x _ ↦ hle x)
  have hPg_pos : 0 < Pg := Finset.prod_pos fun x _ ↦ hg x
  have hf_split : f x₀ * Pf = ∏ x : α, f x :=
    Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x₀)
  have hg_split : g x₀ * Pg = ∏ x : α, g x :=
    Finset.mul_prod_erase Finset.univ g (Finset.mem_univ x₀)
  by_cases hPf_zero : Pf = 0
  · have hprod_f_zero : ∏ x : α, f x = 0 := by rw [← hf_split, hPf_zero, mul_zero]
    have hprod_g_pos : 0 < ∏ x : α, g x := by
      rw [← hg_split]
      exact mul_pos (hg x₀) hPg_pos
    linarith
  · have hPf_pos : 0 < Pf := lt_of_le_of_ne hPf_nonneg (Ne.symm hPf_zero)
    have hstep1 : f x₀ * Pf < g x₀ * Pf := mul_lt_mul_of_pos_right hlt hPf_pos
    have hstep2 : g x₀ * Pf ≤ g x₀ * Pg := mul_le_mul_of_nonneg_left hPf_le_Pg (le_of_lt (hg x₀))
    have hstrict : ∏ x : α, f x < ∏ x : α, g x := by
      rw [← hf_split, ← hg_split]
      exact lt_of_lt_of_le hstep1 hstep2
    linarith

/-- Algebraic identity `∏ a : Fin k, ((q ^ (w / 2)) ^ n) ^ m_a = q ^ (((∑ a, m_a) * n : ℝ) * w / 2)`
for `0 < q`. -/
private lemma prod_rpow_half_pow_mult {k n : ℕ} (m : Fin k → ℕ) {q : ℝ} (hq : 0 < q) (w : ℝ) :
    ∏ a : Fin k, ((q ^ (w / 2)) ^ n) ^ m a = q ^ (((∑ a : Fin k, m a) * n : ℝ) * w / 2) := by
  have hprod :
      ∏ a : Fin k, ((q ^ (w / 2)) ^ n) ^ m a = (q ^ (w / 2)) ^ ((∑ a : Fin k, m a) * n) := by
    calc
      ∏ a : Fin k, ((q ^ (w / 2)) ^ n) ^ m a
          = ∏ a : Fin k, (q ^ (w / 2)) ^ (m a * n) := by
            refine Finset.prod_congr rfl fun a _ ↦ ?_
            rw [← pow_mul, mul_comm]
      _ = (q ^ (w / 2)) ^ (∑ a : Fin k, m a * n) :=
            prod_pow_eq_pow_sum Finset.univ (q ^ (w / 2)) (fun a ↦ m a * n)
      _ = (q ^ (w / 2)) ^ ((∑ a : Fin k, m a) * n) := by rw [← Finset.sum_mul]
  rw [hprod, ← Real.rpow_natCast (q ^ (w / 2)) ((∑ a : Fin k, m a) * n)]
  rw [← Real.rpow_mul (le_of_lt hq) (w / 2) (((∑ a : Fin k, m a) * n : ℕ) : ℝ)]
  congr 1
  push_cast
  ring

/-- **Total Cohomological Determinant Squeeze Theorem**: if every active constituent of an
effective packet `P` satisfies `‖α_{a,i}‖ ≤ q ^ (w / 2)` (`0 < q`) and the single total
cohomological determinant equals `q ^ (((∑ a, m_a) * n : ℝ) * w / 2)`, then `P` is pure of
weight `w` relative to `q`. -/
theorem pure_of_upper_bound_and_total_det
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w : ℝ) (hq : 0 < q)
    (hUpper : ∀ a : Fin k, 0 < P.mult a → ∀ i : Fin n, ‖P.frobEig a i‖ ≤ q ^ (w / 2))
    (hDet : ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a =
      q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2)) :
    P.IsPureOfWeight q w := by
  intro a₀ ha₀ i₀
  set R : ℝ := q ^ (w / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hq (w / 2)
  set F : Fin k → ℝ := fun a ↦ (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a
  set G : Fin k → ℝ := fun a ↦ (R ^ n) ^ P.mult a
  have hF_nonneg : ∀ a : Fin k, 0 ≤ F a :=
    fun a ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg (P.frobEig a i)) (P.mult a)
  have hF_le_G : ∀ a : Fin k, F a ≤ G a := by
    intro a
    rcases Nat.eq_zero_or_pos (P.mult a) with hzero | hpos
    · simp only [F, G, hzero, pow_zero, le_refl]
    · apply pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ norm_nonneg (P.frobEig a i))
      calc
        ∏ i : Fin n, ‖P.frobEig a i‖ ≤ ∏ _i : Fin n, R :=
          prod_le_prod_of_nonneg Finset.univ _ _
            (fun i _ ↦ norm_nonneg (P.frobEig a i)) (fun i _ ↦ hUpper a hpos i)
        _ = R ^ n := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hG_pos : ∀ a : Fin k, 0 < G a := fun a ↦ pow_pos (pow_pos hR_pos n) (P.mult a)
  have hFG_prod : ∏ a : Fin k, F a = ∏ a : Fin k, G a :=
    hDet.trans (prod_rpow_half_pow_mult P.mult hq w).symm
  have hFa₀ : F a₀ = G a₀ :=
    eq_of_nonneg_le_of_prod_eq F G hF_nonneg hF_le_G hG_pos hFG_prod a₀
  have hbase_nonneg : 0 ≤ ∏ i : Fin n, ‖P.frobEig a₀ i‖ :=
    Finset.prod_nonneg fun i _ ↦ norm_nonneg (P.frobEig a₀ i)
  have hinner_prod : ∏ i : Fin n, ‖P.frobEig a₀ i‖ = ∏ _i : Fin n, R := by
    have heq_Rn : ∏ i : Fin n, ‖P.frobEig a₀ i‖ = R ^ n :=
      (pow_left_inj₀ hbase_nonneg (le_of_lt (pow_pos hR_pos n)) (Nat.ne_of_gt ha₀)).mp hFa₀
    rw [heq_Rn]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact eq_of_nonneg_le_of_prod_eq
    (fun i : Fin n ↦ ‖P.frobEig a₀ i‖) (fun _ : Fin n ↦ R)
    (fun i ↦ norm_nonneg (P.frobEig a₀ i)) (fun i ↦ hUpper a₀ ha₀ i)
    (fun _ ↦ hR_pos) hinner_prod i₀

/-- **Effective Subconstituent Purity Inheritance (`pure_of_effective_sum_pure`)**: a total
nonnegative moment bound on middle-degree étale cohomology together with the single total
cohomological Poincaré-duality determinant automatically forces exact weight-`w` purity
`‖α_{a,i}‖ = q ^ (w / 2)` for every constituent `a` occurring with positive multiplicity. -/
theorem pure_of_effective_sum_pure
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w M : ℝ) (hq : 0 < q)
    (hMom : ∀ r : ℕ, 1 ≤ r →
      ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r) ≤
        M * q ^ ((r : ℝ) * w))
    (hDet : ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a =
      q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2)) :
    P.IsPureOfWeight q w :=
  pure_of_upper_bound_and_total_det P q w hq
    (fun a ha i ↦ frobEig_norm_le_of_total_moment_bound P q w M hq hMom a ha i) hDet

/-- Componentwise Poincaré-duality variant: if `‖∏ i, α_{a,i}‖ = q ^ (n * w / 2)` for every
constituent with `0 < P.mult a`, then the total moment bound implies `P.IsPureOfWeight q w`. -/
theorem pure_of_moment_bound_and_component_det
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w M : ℝ) (hq : 0 < q)
    (hMom : ∀ r : ℕ, 1 ≤ r →
      ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r) ≤
        M * q ^ ((r : ℝ) * w))
    (hCompDet : ∀ a : Fin k, 0 < P.mult a →
      ‖∏ i : Fin n, P.frobEig a i‖ = q ^ ((n : ℝ) * w / 2)) :
    P.IsPureOfWeight q w := by
  apply pure_of_effective_sum_pure P q w M hq hMom
  calc
    ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a
        = ∏ a : Fin k, ((q ^ (w / 2)) ^ n) ^ P.mult a := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          rcases Nat.eq_zero_or_pos (P.mult a) with hzero | hpos
          · rw [hzero, pow_zero, pow_zero]
          · congr 1
            rw [← norm_prod, hCompDet a hpos, ← Real.rpow_natCast (q ^ (w / 2)) n]
            rw [← Real.rpow_mul (le_of_lt hq) (w / 2) (n : ℝ)]
            congr 1
            ring
    _ = q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2) := prod_rpow_half_pow_mult P.mult hq w

/-- Converse moment evaluation: if `P` is pure of weight `w` relative to `q > 0`, then every
even-power norm moment equals `((∑ a, m_a) * n : ℝ) * q ^ (r * w)`. -/
theorem totalNormMoment_eq_of_isPureOfWeight
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w : ℝ)
    (hq : 0 < q) (hPure : P.IsPureOfWeight q w) (r : ℕ) :
    P.totalNormMoment r = ((∑ a : Fin k, P.mult a) * n : ℝ) * q ^ ((r : ℝ) * w) := by
  rw [EffectiveCohomologyPacket.totalNormMoment_def]
  calc
    ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r)
        = ∑ a : Fin k, (P.mult a : ℝ) * ((n : ℝ) * q ^ ((r : ℝ) * w)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rcases Nat.eq_zero_or_pos (P.mult a) with hzero | hpos
          · simp only [hzero, Nat.cast_zero, zero_mul]
          · congr 1
            calc
              ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r)
                  = ∑ _i : Fin n, (q ^ (w / 2)) ^ (2 * r) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [hPure a hpos i]
              _ = (n : ℝ) * (q ^ (w / 2)) ^ (2 * r) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = (n : ℝ) * q ^ ((r : ℝ) * w) := by rw [rpow_half_pow_two_mul hq w r]
    _ = (∑ a : Fin k, (P.mult a : ℝ)) * ((n : ℝ) * q ^ ((r : ℝ) * w)) := by rw [← Finset.sum_mul]
    _ = ((∑ a : Fin k, P.mult a) * n : ℝ) * q ^ ((r : ℝ) * w) := by
          rw [Nat.cast_sum]
          ring

/-- Converse determinant evaluation: if `P` is pure of weight `w` relative to `q > 0`, then
`P.totalDetNorm = q ^ (((∑ a, m_a) * n : ℝ) * w / 2)`. -/
theorem totalDetNorm_eq_of_isPureOfWeight
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w : ℝ)
    (hq : 0 < q) (hPure : P.IsPureOfWeight q w) :
    P.totalDetNorm = q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2) := by
  rw [EffectiveCohomologyPacket.totalDetNorm_def]
  calc
    ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a
        = ∏ a : Fin k, ((q ^ (w / 2)) ^ n) ^ P.mult a := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          rcases Nat.eq_zero_or_pos (P.mult a) with hzero | hpos
          · rw [hzero, pow_zero, pow_zero]
          · congr 1
            calc
              ∏ i : Fin n, ‖P.frobEig a i‖ = ∏ _i : Fin n, q ^ (w / 2) :=
                Finset.prod_congr rfl fun i _ ↦ hPure a hpos i
              _ = (q ^ (w / 2)) ^ n := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2) := prod_rpow_half_pow_mult P.mult hq w

/-- Exact characterization of weight-`w` purity for effective cohomological packets (`0 < q`). -/
theorem isPureOfWeight_iff_moment_bound_and_totalDetNorm
    {ι : Type u} {k n : ℕ} (P : EffectiveCohomologyPacket ι k n) (q w : ℝ) (hq : 0 < q) :
    P.IsPureOfWeight q w ↔
      (∃ M : ℝ, ∀ r : ℕ, 1 ≤ r → P.totalNormMoment r ≤ M * q ^ ((r : ℝ) * w)) ∧
        P.totalDetNorm = q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2) := by
  constructor
  · intro hPure
    refine ⟨⟨((∑ a : Fin k, P.mult a) * n : ℝ), fun r _hr ↦ ?_⟩,
      totalDetNorm_eq_of_isPureOfWeight P q w hq hPure⟩
    rw [totalNormMoment_eq_of_isPureOfWeight P q w hq hPure r]
  · rintro ⟨⟨M, hMom⟩, hDet⟩
    rw [EffectiveCohomologyPacket.totalDetNorm_def] at hDet
    exact pure_of_effective_sum_pure P q w M hq hMom hDet

/-! ### Commutative Hecke Algebra Lagrange Idempotent Isolation -/

/-- Evaluation of `Q : MvPolynomial ι ℂ` on a spherical Hecke character `χ : ι → ℂ`. -/
noncomputable def heckeEval {ι : Type u} (Q : MvPolynomial ι ℂ) (χ : ι → ℂ) : ℂ :=
  MvPolynomial.eval χ Q

/-- Definitional expansion of `heckeEval`. -/
theorem heckeEval_def {ι : Type u} (Q : MvPolynomial ι ℂ) (χ : ι → ℂ) :
    heckeEval Q χ = MvPolynomial.eval χ Q := rfl

/-- `heckeEval` sends `0` to `0`. -/
@[simp] theorem heckeEval_zero {ι : Type u} (χ : ι → ℂ) :
    heckeEval (0 : MvPolynomial ι ℂ) χ = 0 := map_zero (MvPolynomial.eval χ)

/-- `heckeEval` sends `1` to `1`. -/
@[simp] theorem heckeEval_one {ι : Type u} (χ : ι → ℂ) :
    heckeEval (1 : MvPolynomial ι ℂ) χ = 1 := map_one (MvPolynomial.eval χ)

/-- `heckeEval` on a scalar `MvPolynomial.C c` returns `c`. -/
@[simp] theorem heckeEval_C {ι : Type u} (c : ℂ) (χ : ι → ℂ) :
    heckeEval (MvPolynomial.C c) χ = c := MvPolynomial.eval_C c

/-- `heckeEval` on the `t`-th spherical Hecke generator `MvPolynomial.X t` returns `χ t`. -/
@[simp] theorem heckeEval_X {ι : Type u} (t : ι) (χ : ι → ℂ) :
    heckeEval (MvPolynomial.X t) χ = χ t := MvPolynomial.eval_X t

/-- `heckeEval` preserves addition of Hecke polynomials. -/
@[simp] theorem heckeEval_add {ι : Type u} (Q₁ Q₂ : MvPolynomial ι ℂ) (χ : ι → ℂ) :
    heckeEval (Q₁ + Q₂) χ = heckeEval Q₁ χ + heckeEval Q₂ χ := map_add (MvPolynomial.eval χ) Q₁ Q₂

/-- `heckeEval` preserves subtraction of Hecke polynomials. -/
@[simp] theorem heckeEval_sub {ι : Type u} (Q₁ Q₂ : MvPolynomial ι ℂ) (χ : ι → ℂ) :
    heckeEval (Q₁ - Q₂) χ = heckeEval Q₁ χ - heckeEval Q₂ χ := map_sub (MvPolynomial.eval χ) Q₁ Q₂

/-- `heckeEval` preserves multiplication of Hecke polynomials. -/
@[simp] theorem heckeEval_mul {ι : Type u} (Q₁ Q₂ : MvPolynomial ι ℂ) (χ : ι → ℂ) :
    heckeEval (Q₁ * Q₂) χ = heckeEval Q₁ χ * heckeEval Q₂ χ := map_mul (MvPolynomial.eval χ) Q₁ Q₂

private lemma heckeEval_sum {ι : Type u} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℂ) (χ : ι → ℂ) :
    heckeEval (∑ x ∈ s, f x) χ = ∑ x ∈ s, heckeEval (f x) χ := map_sum (MvPolynomial.eval χ) f s

private lemma heckeEval_prod {ι : Type u} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℂ) (χ : ι → ℂ) :
    heckeEval (∏ x ∈ s, f x) χ = ∏ x ∈ s, heckeEval (f x) χ := map_prod (MvPolynomial.eval χ) f s

/-- Single-operator linear Lagrange factor `(c₀ - c₁)⁻¹ * (X_t - c₁)` in `MvPolynomial ι ℂ`. -/
noncomputable def linearHeckeFactor {ι : Type u} (c₀ c₁ : ℂ) (t : ι) : MvPolynomial ι ℂ :=
  MvPolynomial.C ((c₀ - c₁)⁻¹) * (MvPolynomial.X t - MvPolynomial.C c₁)

/-- Definitional expansion of `linearHeckeFactor`. -/
theorem linearHeckeFactor_def {ι : Type u} (c₀ c₁ : ℂ) (t : ι) :
    linearHeckeFactor c₀ c₁ t =
      MvPolynomial.C ((c₀ - c₁)⁻¹) * (MvPolynomial.X t - MvPolynomial.C c₁) := rfl

/-- If `χ₀ t ≠ χ₁ t`, `linearHeckeFactor (χ₀ t) (χ₁ t) t` evaluates to `1` at `χ₀`. -/
theorem heckeEval_linearHeckeFactor_left {ι : Type u} (χ₀ χ₁ : ι → ℂ) (t : ι)
    (hne : χ₀ t ≠ χ₁ t) :
    heckeEval (linearHeckeFactor (χ₀ t) (χ₁ t) t) χ₀ = 1 := by
  rw [linearHeckeFactor_def, heckeEval_mul, heckeEval_C, heckeEval_sub, heckeEval_X, heckeEval_C]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)

/-- For any `χ₀, χ₁ : ι → ℂ`, `linearHeckeFactor (χ₀ t) (χ₁ t) t` evaluates to `0` at `χ₁`. -/
@[simp]
theorem heckeEval_linearHeckeFactor_right {ι : Type u} (χ₀ χ₁ : ι → ℂ) (t : ι) :
    heckeEval (linearHeckeFactor (χ₀ t) (χ₁ t) t) χ₁ = 0 := by
  rw [linearHeckeFactor_def, heckeEval_mul, heckeEval_C, heckeEval_sub, heckeEval_X, heckeEval_C,
    sub_self, mul_zero]

/-- Separating spherical Hecke operator index chosen for `b ≠ a₀` from pairwise separation. -/
noncomputable def heckeSepOp {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t)
    (a₀ b : Fin k) (hne : b ≠ a₀) : ι := Classical.choose (hSep a₀ b (Ne.symm hne))

/-- Definitional expansion of `heckeSepOp`. -/
theorem heckeSepOp_def {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t)
    (a₀ b : Fin k) (hne : b ≠ a₀) :
    heckeSepOp χ hSep a₀ b hne = Classical.choose (hSep a₀ b (Ne.symm hne)) := rfl

/-- Character separation specification of `heckeSepOp`. -/
theorem heckeSepOp_spec {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t)
    (a₀ b : Fin k) (hne : b ≠ a₀) :
    χ a₀ (heckeSepOp χ hSep a₀ b hne) ≠ χ b (heckeSepOp χ hSep a₀ b hne) :=
  Classical.choose_spec (hSep a₀ b (Ne.symm hne))

/-- **Lagrange Hecke Idempotent Projector (`heckeIdempotent`)**: explicit polynomial in
`MvPolynomial ι ℂ` evaluating to `1` on `χ a₀` and `0` on `χ b` for `b ≠ a₀`. -/
noncomputable def heckeIdempotent {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t)
    (a₀ : Fin k) : MvPolynomial ι ℂ :=
  ∏ b ∈ (Finset.univ.erase a₀).attach,
    linearHeckeFactor (χ a₀ (heckeSepOp χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2)))
      (χ b.1 (heckeSepOp χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2)))
      (heckeSepOp χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2))

/-- Definitional expansion of `heckeIdempotent`. -/
theorem heckeIdempotent_def {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t) (a₀ : Fin k) :
    heckeIdempotent χ hSep a₀ =
      ∏ b ∈ (Finset.univ.erase a₀).attach,
        linearHeckeFactor (χ a₀ (heckeSepOp χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2)))
          (χ b.1 (heckeSepOp χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2)))
          (heckeSepOp χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2)) := rfl

/-- `heckeIdempotent χ hSep a₀` evaluates to `1` on the target character `χ a₀`. -/
@[simp]
theorem heckeEval_heckeIdempotent_self {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t) (a₀ : Fin k) :
    heckeEval (heckeIdempotent χ hSep a₀) (χ a₀) = 1 := by
  rw [heckeIdempotent_def, heckeEval_prod]
  exact Finset.prod_eq_one fun b _hb ↦
    heckeEval_linearHeckeFactor_left (χ a₀) (χ b.1) _
      (heckeSepOp_spec χ hSep a₀ b.1 (Finset.ne_of_mem_erase b.2))

/-- `heckeIdempotent χ hSep a₀` evaluates to `0` on `χ b` whenever `b ≠ a₀`. -/
theorem heckeEval_heckeIdempotent_ne {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t)
    (a₀ b : Fin k) (hb : b ≠ a₀) :
    heckeEval (heckeIdempotent χ hSep a₀) (χ b) = 0 := by
  rw [heckeIdempotent_def, heckeEval_prod]
  have hb_mem : b ∈ Finset.univ.erase a₀ := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
  exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨b, hb_mem⟩)
    (heckeEval_linearHeckeFactor_right (χ a₀) (χ b) _)

/-- **Kronecker-Delta Orthogonality of `heckeIdempotent`**: `heckeIdempotent χ hSep a₀` evaluates
at `χ b` to `1` if `b = a₀` and `0` otherwise. -/
theorem heckeEval_heckeIdempotent {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t) (a₀ b : Fin k) :
    heckeEval (heckeIdempotent χ hSep a₀) (χ b) = if b = a₀ then 1 else 0 := by
  by_cases hba : b = a₀
  · subst hba
    simp only [↓reduceIte, heckeEval_heckeIdempotent_self]
  · simp only [hba, ↓reduceIte]
    exact heckeEval_heckeIdempotent_ne χ hSep a₀ b hba

/-- Spectral idempotence: `e_{a₀} * e_{a₀}` acts as `e_{a₀}` on every character `χ b`. -/
theorem heckeEval_heckeIdempotent_mul_self {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t) (a₀ b : Fin k) :
    heckeEval (heckeIdempotent χ hSep a₀ * heckeIdempotent χ hSep a₀) (χ b) =
      heckeEval (heckeIdempotent χ hSep a₀) (χ b) := by
  rw [heckeEval_mul, heckeEval_heckeIdempotent]
  by_cases hba : b = a₀
  · simp only [hba, ↓reduceIte, mul_one]
  · simp only [hba, ↓reduceIte, mul_zero]

/-- Spectral mutual orthogonality: for `a₀ ≠ a₁`, `e_{a₀} * e_{a₁}` evaluates to `0` on `χ b`. -/
theorem heckeEval_heckeIdempotent_mul_ne {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t)
    (a₀ a₁ b : Fin k) (hne : a₀ ≠ a₁) :
    heckeEval (heckeIdempotent χ hSep a₀ * heckeIdempotent χ hSep a₁) (χ b) = 0 := by
  rw [heckeEval_mul, heckeEval_heckeIdempotent, heckeEval_heckeIdempotent]
  by_cases hba₀ : b = a₀
  · subst hba₀
    simp only [↓reduceIte, hne, mul_zero]
  · simp only [hba₀, ↓reduceIte, zero_mul]

/-- Spectral completeness (partition of unity): `∑ a, e_a` evaluates to `1` on every `χ b`. -/
theorem heckeEval_sum_heckeIdempotent {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (hSep : ∀ a b : Fin k, a ≠ b → ∃ t : ι, χ a t ≠ χ b t) (b : Fin k) :
    heckeEval (∑ a : Fin k, heckeIdempotent χ hSep a) (χ b) = 1 := by
  rw [heckeEval_sum]
  calc
    ∑ a : Fin k, heckeEval (heckeIdempotent χ hSep a) (χ b)
        = ∑ a : Fin k, (if b = a then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun a _ ↦ heckeEval_heckeIdempotent χ hSep a b
    _ = 1 := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

namespace EffectiveCohomologyPacket

/-- The Hecke-weighted cohomological Frobenius trace functional associated to `Q`. -/
noncomputable def heckeWeightedTrace {ι : Type u} {k n : ℕ}
    (P : EffectiveCohomologyPacket ι k n) (Q : MvPolynomial ι ℂ) (r : ℕ) : ℂ :=
  ∑ a : Fin k, (P.mult a : ℂ) * heckeEval Q (P.heckeChar a) * ∑ i : Fin n, (P.frobEig a i) ^ r

/-- Definitional expansion of `EffectiveCohomologyPacket.heckeWeightedTrace`. -/
theorem heckeWeightedTrace_def {ι : Type u} {k n : ℕ}
    (P : EffectiveCohomologyPacket ι k n) (Q : MvPolynomial ι ℂ) (r : ℕ) :
    P.heckeWeightedTrace Q r =
      ∑ a : Fin k,
        (P.mult a : ℂ) * heckeEval Q (P.heckeChar a) * ∑ i : Fin n, (P.frobEig a i) ^ r := rfl

/-- At `Q = 1`, the Hecke-weighted trace equals `P.totalFrobTrace r`. -/
@[simp]
theorem heckeWeightedTrace_one {ι : Type u} {k n : ℕ}
    (P : EffectiveCohomologyPacket ι k n) (r : ℕ) :
    P.heckeWeightedTrace 1 r = P.totalFrobTrace r := by
  simp only [heckeWeightedTrace, totalFrobTrace, heckeEval_one, mul_one]

end EffectiveCohomologyPacket

/-- **Exact Hecke Trace Isolation (`hecke_trace_isolation`)**: applying the Lagrange Hecke
idempotent `heckeIdempotent P.heckeChar hSep a₀` to the total cohomological trace functional
isolates `(P.mult a₀ : ℂ) * ∑ i : Fin n, (P.frobEig a₀ i) ^ r` identically for every `r : ℕ`. -/
theorem hecke_trace_isolation {ι : Type u} {k n : ℕ}
    (P : EffectiveCohomologyPacket ι k n) (hSep : P.PairwiseHeckeSeparated) (a₀ : Fin k) (r : ℕ) :
    P.heckeWeightedTrace (heckeIdempotent P.heckeChar hSep a₀) r =
      (P.mult a₀ : ℂ) * ∑ i : Fin n, (P.frobEig a₀ i) ^ r := by
  rw [EffectiveCohomologyPacket.heckeWeightedTrace_def]
  calc
    ∑ a : Fin k,
        (P.mult a : ℂ) * heckeEval (heckeIdempotent P.heckeChar hSep a₀) (P.heckeChar a) *
          ∑ i : Fin n, (P.frobEig a i) ^ r
        = ∑ a : Fin k,
            if a = a₀ then (P.mult a : ℂ) * ∑ i : Fin n, (P.frobEig a i) ^ r else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [heckeEval_heckeIdempotent P.heckeChar hSep a₀ a]
          by_cases ha : a = a₀
          · simp only [ha, ↓reduceIte, mul_one]
          · simp only [ha, ↓reduceIte, mul_zero, zero_mul]
    _ = (P.mult a₀ : ℂ) * ∑ i : Fin n, (P.frobEig a₀ i) ^ r := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Normalized Frobenius trace recovery when `1 ≤ P.mult a₀`. -/
theorem isolated_frob_trace_of_pos_mult {ι : Type u} {k n : ℕ}
    (P : EffectiveCohomologyPacket ι k n)
    (hSep : P.PairwiseHeckeSeparated) (a₀ : Fin k) (ha₀ : 1 ≤ P.mult a₀) (r : ℕ) :
    ((P.mult a₀ : ℂ))⁻¹ * P.heckeWeightedTrace (heckeIdempotent P.heckeChar hSep a₀) r =
      ∑ i : Fin n, (P.frobEig a₀ i) ^ r := by
  rw [hecke_trace_isolation P hSep a₀ r]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha₀)) _

/-- **Combined Shin–Caraiani Trace Isolation and Ramanujan Bound**: under pairwise Hecke
separation, total moment bound, total Poincaré-duality determinant, and `1 ≤ P.mult a₀`, the Hecke
projector recovers the `a₀`-th Frobenius trace, proves `‖α_{a₀,i}‖ = q ^ (w / 2)`, and bounds the
normalized isolated trace by `n * q ^ (r * w / 2)`. -/
theorem isolated_trace_ramanujan_bound_and_purity {ι : Type u} {k n : ℕ}
    (P : EffectiveCohomologyPacket ι k n) (q w M : ℝ)
    (hq : 0 < q) (hSep : P.PairwiseHeckeSeparated)
    (hMom : ∀ r : ℕ, 1 ≤ r →
      ∑ a : Fin k, (P.mult a : ℝ) * ∑ i : Fin n, ‖P.frobEig a i‖ ^ (2 * r) ≤
        M * q ^ ((r : ℝ) * w))
    (hDet : ∏ a : Fin k, (∏ i : Fin n, ‖P.frobEig a i‖) ^ P.mult a =
      q ^ (((∑ a : Fin k, P.mult a) * n : ℝ) * w / 2))
    (a₀ : Fin k) (ha₀ : 1 ≤ P.mult a₀) :
    P.IsConstituentPureOfWeight q w a₀ ∧
      (∀ r : ℕ,
        ((P.mult a₀ : ℂ))⁻¹ * P.heckeWeightedTrace (heckeIdempotent P.heckeChar hSep a₀) r =
          ∑ i : Fin n, (P.frobEig a₀ i) ^ r) ∧
      (∀ r : ℕ,
        ‖((P.mult a₀ : ℂ))⁻¹ * P.heckeWeightedTrace (heckeIdempotent P.heckeChar hSep a₀) r‖ ≤
          (n : ℝ) * q ^ ((r : ℝ) * w / 2)) := by
  have hPure : P.IsConstituentPureOfWeight q w a₀ :=
    pure_of_effective_sum_pure P q w M hq hMom hDet a₀ ha₀
  refine ⟨hPure, fun r ↦ isolated_frob_trace_of_pos_mult P hSep a₀ ha₀ r, fun r ↦ ?_⟩
  rw [isolated_frob_trace_of_pos_mult P hSep a₀ ha₀ r]
  calc
    ‖∑ i : Fin n, (P.frobEig a₀ i) ^ r‖ ≤ ∑ i : Fin n, ‖(P.frobEig a₀ i) ^ r‖ :=
      norm_sum_le Finset.univ (fun i ↦ (P.frobEig a₀ i) ^ r)
    _ = ∑ _i : Fin n, (q ^ (w / 2)) ^ r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_pow, hPure i]
    _ = (n : ℝ) * (q ^ (w / 2)) ^ r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * q ^ ((r : ℝ) * w / 2) := by
      congr 1
      rw [← Real.rpow_natCast (q ^ (w / 2)) r, ← Real.rpow_mul (le_of_lt hq) (w / 2) (r : ℝ)]
      congr 1
      ring

/-! ### Concrete Cohomological Weil Packets at `q = 2` and `q = 3` -/

private lemma norm_ofReal_add_I_mul_ofReal {a b q : ℝ} (hab : a * a + b * b = q) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = q ^ ((1 : ℝ) / 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  linarith

/-- Concrete two-constituent effective Weil packet at `q = 2, w = 1, n = 2`. -/
noncomputable def twoPacketModCurveQ2 : EffectiveCohomologyPacket Unit 2 2 where
  mult _ := 1
  heckeChar a _ := match a with | 0 => 2 | 1 => 0
  frobEig a i :=
    match a, i with
    | 0, 0 => (1 : ℂ) + Complex.I * (1 : ℂ) | 0, 1 => (1 : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)
    | 1, 0 => (0 : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
    | 1, 1 => (0 : ℂ) + Complex.I * ((-Real.sqrt 2 : ℝ) : ℂ)

/-- Definitional expansion of `twoPacketModCurveQ2`. -/
theorem twoPacketModCurveQ2_def :
    twoPacketModCurveQ2 =
      { mult := fun _ ↦ 1
        heckeChar := fun a _ ↦ match a with | 0 => 2 | 1 => 0
        frobEig := fun a i ↦
          match a, i with
          | 0, 0 => (1 : ℂ) + Complex.I * (1 : ℂ) | 0, 1 => (1 : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)
          | 1, 0 => (0 : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
          | 1, 1 => (0 : ℂ) + Complex.I * ((-Real.sqrt 2 : ℝ) : ℂ) } := rfl

/-- Concrete Producer 1 for `PairwiseHeckeSeparated`: `twoPacketModCurveQ2` is separated. -/
theorem twoPacketModCurveQ2_pairwiseHeckeSeparated :
    twoPacketModCurveQ2.PairwiseHeckeSeparated := by
  intro a b hne
  refine ⟨(), ?_⟩
  fin_cases a
  · fin_cases b
    · exact False.elim (hne rfl)
    · norm_num [twoPacketModCurveQ2]
  · fin_cases b
    · norm_num [twoPacketModCurveQ2]
    · exact False.elim (hne rfl)

/-- Concrete Producer 1 for `EffectiveCohomologyPacket.IsPureOfWeight`. -/
theorem twoPacketModCurveQ2_isPureOfWeight :
    twoPacketModCurveQ2.IsPureOfWeight 2 1 := by
  intro a _ha i
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases a
  · fin_cases i
    · exact norm_ofReal_add_I_mul_ofReal (a := 1) (b := 1) (by norm_num)
    · exact norm_ofReal_add_I_mul_ofReal (a := 1) (b := -1) (by norm_num)
  · fin_cases i
    · exact norm_ofReal_add_I_mul_ofReal (a := 0) (b := Real.sqrt 2) (by linarith)
    · exact norm_ofReal_add_I_mul_ofReal (a := 0) (b := -Real.sqrt 2) (by nlinarith)

/-- Concrete Producer 1 for `EffectiveCohomologyPacket.IsConstituentPureOfWeight`. -/
theorem twoPacketModCurveQ2_constituent_pure_zero :
    twoPacketModCurveQ2.IsConstituentPureOfWeight 2 1 0 :=
  twoPacketModCurveQ2_isPureOfWeight 0 (by decide)

/-- Concrete Producer 1 for `VirtualCohomologyPacket.IsConstituentPureOfWeight`. -/
theorem twoPacketModCurveQ2_toVirtual_constituent_pure :
    twoPacketModCurveQ2.toVirtual.IsConstituentPureOfWeight 2 1 0 :=
  twoPacketModCurveQ2_constituent_pure_zero

/-- Explicit verification of Hecke projector `(1 / 2) * X_0`, Frobenius trace isolation, and
weight-`1` purity on `twoPacketModCurveQ2` at `q = 2`. -/
theorem twoPacketModCurveQ2_isolated_and_pure :
    twoPacketModCurveQ2.IsPureOfWeight 2 1 ∧
      twoPacketModCurveQ2.totalDetNorm = 4 ∧
      (∀ r : ℕ,
        twoPacketModCurveQ2.heckeWeightedTrace
            (MvPolynomial.C ((2 : ℂ)⁻¹) * MvPolynomial.X ()) r =
          (1 + Complex.I) ^ r + (1 - Complex.I) ^ r) := by
  have hPure : twoPacketModCurveQ2.IsPureOfWeight 2 1 := twoPacketModCurveQ2_isPureOfWeight
  have hDet : twoPacketModCurveQ2.totalDetNorm = 4 := by
    rw [totalDetNorm_eq_of_isPureOfWeight twoPacketModCurveQ2 2 1 (by norm_num) hPure]
    have hsum : ∑ a : Fin 2, twoPacketModCurveQ2.mult a = 2 := by decide
    rw [hsum]
    norm_num
  refine ⟨hPure, hDet, fun r ↦ ?_⟩
  rw [EffectiveCohomologyPacket.heckeWeightedTrace_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [twoPacketModCurveQ2, Nat.cast_one, Complex.ofReal_one, Complex.ofReal_neg,
    heckeEval_mul, heckeEval_C, heckeEval_X]
  ring

/-- Concrete three-constituent multi-operator effective Weil packet at `q = 3, w = 1, n = 2`. -/
noncomputable def threePacketShimuraQ3 : EffectiveCohomologyPacket (Fin 2) 3 2 where
  mult a := match a with | 0 => 2 | 1 => 1 | 2 => 1
  heckeChar a t :=
    match a, t with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1 | 2, 0 => 2 | 2, 1 => 1
  frobEig a i :=
    match a, i with
    | 0, 0 => (0 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)
    | 0, 1 => (0 : ℂ) + Complex.I * ((-Real.sqrt 3 : ℝ) : ℂ)
    | 1, 0 => (1 : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
    | 1, 1 => (1 : ℂ) + Complex.I * ((-Real.sqrt 2 : ℝ) : ℂ)
    | 2, 0 => ((-1 : ℝ) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
    | 2, 1 => ((-1 : ℝ) : ℂ) + Complex.I * ((-Real.sqrt 2 : ℝ) : ℂ)

/-- Definitional expansion of `threePacketShimuraQ3`. -/
theorem threePacketShimuraQ3_def :
    threePacketShimuraQ3 =
      { mult := fun a ↦ match a with | 0 => 2 | 1 => 1 | 2 => 1
        heckeChar := fun a t ↦ match a, t with
          | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1 | 2, 0 => 2 | 2, 1 => 1
        frobEig := fun a i ↦ match a, i with
          | 0, 0 => (0 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)
          | 0, 1 => (0 : ℂ) + Complex.I * ((-Real.sqrt 3 : ℝ) : ℂ)
          | 1, 0 => (1 : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
          | 1, 1 => (1 : ℂ) + Complex.I * ((-Real.sqrt 2 : ℝ) : ℂ)
          | 2, 0 => ((-1 : ℝ) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
          | 2, 1 => ((-1 : ℝ) : ℂ) + Complex.I * ((-Real.sqrt 2 : ℝ) : ℂ) } := rfl

/-- Neither single Hecke generator separates constituent `0` from both other constituents. -/
theorem threePacketShimuraQ3_no_single_generator_separates :
    ∀ t : Fin 2, ∃ b : Fin 3, b ≠ 0 ∧
      threePacketShimuraQ3.heckeChar 0 t = threePacketShimuraQ3.heckeChar b t
  | 0 => ⟨1, by decide, rfl⟩
  | 1 => ⟨2, by decide, rfl⟩

/-- Concrete Producer 2 for `PairwiseHeckeSeparated`: `threePacketShimuraQ3` is separated. -/
theorem threePacketShimuraQ3_pairwiseHeckeSeparated :
    threePacketShimuraQ3.PairwiseHeckeSeparated := by
  intro a b hne
  fin_cases a
  · fin_cases b
    · exact False.elim (hne rfl)
    · exact ⟨1, by norm_num [threePacketShimuraQ3]⟩
    · exact ⟨0, by norm_num [threePacketShimuraQ3]⟩
  · fin_cases b
    · exact ⟨1, by norm_num [threePacketShimuraQ3]⟩
    · exact False.elim (hne rfl)
    · exact ⟨0, by norm_num [threePacketShimuraQ3]⟩
  · fin_cases b
    · exact ⟨0, by norm_num [threePacketShimuraQ3]⟩
    · exact ⟨0, by norm_num [threePacketShimuraQ3]⟩
    · exact False.elim (hne rfl)

/-- Concrete Producer 2 for `EffectiveCohomologyPacket.IsPureOfWeight`. -/
theorem threePacketShimuraQ3_isPureOfWeight : threePacketShimuraQ3.IsPureOfWeight 3 1 := by
  intro a _ha i
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases a
  · fin_cases i
    · exact norm_ofReal_add_I_mul_ofReal (a := 0) (b := Real.sqrt 3) (by linarith)
    · exact norm_ofReal_add_I_mul_ofReal (a := 0) (b := -Real.sqrt 3) (by nlinarith)
  · fin_cases i
    · exact norm_ofReal_add_I_mul_ofReal (a := 1) (b := Real.sqrt 2) (by linarith)
    · exact norm_ofReal_add_I_mul_ofReal (a := 1) (b := -Real.sqrt 2) (by nlinarith)
  · fin_cases i
    · exact norm_ofReal_add_I_mul_ofReal (a := -1) (b := Real.sqrt 2) (by nlinarith)
    · exact norm_ofReal_add_I_mul_ofReal (a := -1) (b := -Real.sqrt 2) (by nlinarith)

/-- Concrete Producer 2 for `EffectiveCohomologyPacket.IsConstituentPureOfWeight`. -/
theorem threePacketShimuraQ3_constituent_pure_zero :
    threePacketShimuraQ3.IsConstituentPureOfWeight 3 1 0 :=
  threePacketShimuraQ3_isPureOfWeight 0 (by decide)

/-- Concrete Producer 2 for `VirtualCohomologyPacket.IsConstituentPureOfWeight`. -/
theorem threePacketShimuraQ3_toVirtual_constituent_pure :
    threePacketShimuraQ3.toVirtual.IsConstituentPureOfWeight 3 1 0 :=
  threePacketShimuraQ3_constituent_pure_zero

/-- Explicit multivariate Hecke isolation (`-(1/4)(X_1 + 1)(X_0 - 2)`), multiplicity-`2` trace
recovery, and total determinant verification (`81 = 3 ^ 4`) on `threePacketShimuraQ3`. -/
theorem threePacketShimuraQ3_isolated_and_pure :
    threePacketShimuraQ3.IsPureOfWeight 3 1 ∧ threePacketShimuraQ3.totalDetNorm = 81 ∧
      (∀ r : ℕ, ((2 : ℂ))⁻¹ * threePacketShimuraQ3.heckeWeightedTrace
          (MvPolynomial.C (-(4 : ℂ)⁻¹) *
            (MvPolynomial.X 1 + 1) * (MvPolynomial.X 0 - MvPolynomial.C 2)) r =
        (Complex.I * (Real.sqrt 3 : ℂ)) ^ r + (-(Complex.I * (Real.sqrt 3 : ℂ))) ^ r) := by
  have hPure : threePacketShimuraQ3.IsPureOfWeight 3 1 := threePacketShimuraQ3_isPureOfWeight
  have hDet : threePacketShimuraQ3.totalDetNorm = 81 := by
    rw [totalDetNorm_eq_of_isPureOfWeight threePacketShimuraQ3 3 1 (by norm_num) hPure]
    have hsum : ∑ a : Fin 3, threePacketShimuraQ3.mult a = 4 := by decide
    rw [hsum]
    norm_num
  refine ⟨hPure, hDet, fun r ↦ ?_⟩
  rw [EffectiveCohomologyPacket.heckeWeightedTrace_def, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [threePacketShimuraQ3, Nat.cast_ofNat, Nat.cast_one, zero_add, Complex.ofReal_neg,
    heckeEval_mul, heckeEval_C, heckeEval_add, heckeEval_sub, heckeEval_X, heckeEval_one]
  ring

/-! ### Virtual Sign-Cancellation and Hypothesis-Sharpness Counterexamples -/

/-- Signed Grothendieck Euler-characteristic packet with multiplicities `(1, -1)` and impure
Frobenius pairs `(q, 1)` modeling un-concentrated alternating cohomology. -/
def eulerCancelPacket (q : ℝ) : VirtualCohomologyPacket Unit 2 2 where
  mult a := match a with | 0 => 1 | 1 => -1
  heckeChar a _ := match a with | 0 => 1 | 1 => 2
  frobEig _ i := match i with | 0 => (q : ℂ) | 1 => 1

/-- Definitional expansion of `eulerCancelPacket`. -/
theorem eulerCancelPacket_def (q : ℝ) :
    eulerCancelPacket q =
      { mult := fun a ↦ match a with | 0 => 1 | 1 => -1
        heckeChar := fun a _ ↦ match a with | 0 => 1 | 1 => 2
        frobEig := fun _ i ↦ match i with | 0 => (q : ℂ) | 1 => 1 } := rfl

private lemma ne_rpow_half_of_one_lt {q : ℝ} (hq : 1 < q) : q ≠ q ^ ((1 : ℝ) / 2) := by
  intro heq
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hsq := rpow_half_pow_two_mul hq_pos 1 1
  simp only [Nat.cast_one, mul_one, Real.rpow_one] at hsq
  have hq2 : q ^ 2 = q := by
    calc
      q ^ 2 = (q ^ ((1 : ℝ) / 2)) ^ 2 := by rw [← heq]
      _ = q := hsq
  nlinarith

/-- **Virtual Sign-Cancellation Sharpness Counterexample (`virtual_cancellation_breaks_purity`)**:
for `1 < q`, `eulerCancelPacket q` (`mult 0 = 1`, `mult 1 = -1`) has vanishing virtual trace,
moment bounded by `0 * q ^ r`, and virtual determinant `1 = q ^ 0`, yet neither constituent is
pure of weight `1`. -/
theorem virtual_cancellation_breaks_purity {q : ℝ} (hq : 1 < q) :
    (∀ r : ℕ, (eulerCancelPacket q).virtualFrobTrace r = 0) ∧
      (∀ r : ℕ, (eulerCancelPacket q).virtualNormMoment r ≤ 0 * q ^ ((r : ℝ) * 1)) ∧
      (eulerCancelPacket q).virtualDetNorm =
        q ^ (((∑ a : Fin 2, (eulerCancelPacket q).mult a) * 2 : ℝ) * 1 / 2) ∧
      ‖(eulerCancelPacket q).frobEig 0 0‖ ≠ q ^ ((1 : ℝ) / 2) ∧
      ‖(eulerCancelPacket q).frobEig 1 0‖ ≠ q ^ ((1 : ℝ) / 2) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have htrace : ∀ r : ℕ, (eulerCancelPacket q).virtualFrobTrace r = 0 := by
    intro r
    rw [VirtualCohomologyPacket.virtualFrobTrace_def, Fin.sum_univ_two]
    simp only [eulerCancelPacket, Int.cast_one, Int.cast_neg]
    ring
  have hmom : ∀ r : ℕ, (eulerCancelPacket q).virtualNormMoment r ≤ 0 * q ^ ((r : ℝ) * 1) := by
    intro r
    rw [VirtualCohomologyPacket.virtualNormMoment_def, Fin.sum_univ_two]
    simp only [eulerCancelPacket, Int.cast_one, Int.cast_neg, zero_mul]
    linarith
  have hnorm_q : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
  have hdet : (eulerCancelPacket q).virtualDetNorm =
      q ^ (((∑ a : Fin 2, (eulerCancelPacket q).mult a) * 2 : ℝ) * 1 / 2) := by
    rw [VirtualCohomologyPacket.virtualDetNorm_def, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [eulerCancelPacket, hnorm_q, norm_one, mul_one, zpow_one, zpow_neg_one]
    rw [mul_inv_cancel₀ (ne_of_gt hq_pos)]
    norm_num
  refine ⟨htrace, hmom, hdet, ?_, ?_⟩
  · simp only [eulerCancelPacket, hnorm_q]
    exact ne_rpow_half_of_one_lt hq
  · simp only [eulerCancelPacket, hnorm_q]
    exact ne_rpow_half_of_one_lt hq

/-- Negation witness for `VirtualCohomologyPacket.IsConstituentPureOfWeight` at `q = 2`. -/
theorem eulerCancelPacket_two_not_constituent_pure :
    ¬ (eulerCancelPacket 2).IsConstituentPureOfWeight 2 1 0 :=
  fun hPure ↦ (virtual_cancellation_breaks_purity (by norm_num : (1 : ℝ) < 2)).2.2.2.1 (hPure 0)

/-- Equal Hecke characters `χ a = χ b` cannot be separated by any `Q : MvPolynomial ι ℂ`. -/
theorem no_idempotent_of_equal_heckeChar {ι : Type u} {k : ℕ}
    (χ : Fin k → ι → ℂ) (a b : Fin k) (heq : χ a = χ b) :
    ¬ ∃ Q : MvPolynomial ι ℂ, heckeEval Q (χ a) = 1 ∧ heckeEval Q (χ b) = 0 := by
  rintro ⟨Q, hQa, hQb⟩
  rw [heq, hQb] at hQa
  exact zero_ne_one hQa

/-- Concrete unseparated two-constituent packet sharing the same spherical Hecke character. -/
def unseparatedTwoPacket : EffectiveCohomologyPacket Unit 2 2 :=
  { mult := fun _ ↦ 1, heckeChar := fun _ _ ↦ 1
    frobEig := fun _ i ↦ match i with | 0 => 1 + Complex.I | 1 => 1 - Complex.I }

/-- Definitional expansion of `unseparatedTwoPacket`. -/
theorem unseparatedTwoPacket_def :
    unseparatedTwoPacket =
      { mult := fun _ ↦ 1, heckeChar := fun _ _ ↦ 1
        frobEig := fun _ i ↦ match i with | 0 => 1 + Complex.I | 1 => 1 - Complex.I } := rfl

/-- Negation witness for `PairwiseHeckeSeparated`: `unseparatedTwoPacket` is not separated. -/
theorem unseparatedTwoPacket_not_pairwiseHeckeSeparated :
    ¬ unseparatedTwoPacket.PairwiseHeckeSeparated :=
  fun hSep ↦ (hSep 0 1 (by decide)).elim fun _ ht ↦ ht rfl

/-- Packet with constituent `0` pure (`mult 0 = 1`) and constituent `1` impure (`mult 1 = 0`). -/
def zeroMultImpurePacket : EffectiveCohomologyPacket Unit 2 2 where
  mult a := match a with | 0 => 1 | 1 => 0
  heckeChar a _ := match a with | 0 => 1 | 1 => 0
  frobEig a i := match a, i with
    | 0, 0 => (1 : ℂ) + Complex.I * (1 : ℂ) | 0, 1 => (1 : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)
    | 1, 0 => 2 | 1, 1 => 1

/-- Definitional expansion of `zeroMultImpurePacket`. -/
theorem zeroMultImpurePacket_def :
    zeroMultImpurePacket =
      { mult := fun a ↦ match a with | 0 => 1 | 1 => 0
        heckeChar := fun a _ ↦ match a with | 0 => 1 | 1 => 0
        frobEig := fun a i ↦ match a, i with
          | 0, 0 => (1 : ℂ) + Complex.I * (1 : ℂ) | 0, 1 => (1 : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)
          | 1, 0 => 2 | 1, 1 => 1 } := rfl

/-- Necessity of `1 ≤ P.mult a₀`: `zeroMultImpurePacket` satisfies `IsPureOfWeight 2 1`, yet its
`mult = 0` constituent is not pure. -/
theorem zeroMultImpurePacket_pure_but_zero_constituent_not_pure :
    zeroMultImpurePacket.IsPureOfWeight 2 1 ∧
      ¬ zeroMultImpurePacket.IsConstituentPureOfWeight 2 1 1 := by
  refine ⟨fun a ha i ↦ ?_, fun hPure1 ↦ ?_⟩
  · fin_cases a
    · fin_cases i
      · exact norm_ofReal_add_I_mul_ofReal (a := 1) (b := 1) (by norm_num)
      · exact norm_ofReal_add_I_mul_ofReal (a := 1) (b := -1) (by norm_num)
    · exact False.elim ((Nat.lt_irrefl 0) ha)
  · have h0 : ‖(2 : ℂ)‖ = (2 : ℝ) ^ ((1 : ℝ) / 2) := hPure1 0
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2] at h0
    exact ne_rpow_half_of_one_lt (by norm_num : (1 : ℝ) < 2) h0

/-- Sub-pure packet at `q = 2, w = 1` satisfying the moment bound without Poincaré duality. -/
def subpureMomentPacket : EffectiveCohomologyPacket Unit 1 2 :=
  { mult := fun _ ↦ 1, heckeChar := fun _ _ ↦ 1, frobEig := fun _ _ ↦ 1 }

/-- Definitional expansion of `subpureMomentPacket`. -/
theorem subpureMomentPacket_def :
    subpureMomentPacket = { mult := fun _ ↦ 1, heckeChar := fun _ _ ↦ 1, frobEig := fun _ _ ↦ 1 } :=
  rfl

/-- Necessity of total Poincaré duality: `subpureMomentPacket` satisfies the moment upper bound
`totalNormMoment r ≤ 2 * 2 ^ (r * 1)` for all `r ≥ 1`, yet `¬ IsPureOfWeight 2 1`. -/
theorem subpureMomentPacket_moment_bounded_not_isPureOfWeight :
    (∀ r : ℕ, 1 ≤ r → subpureMomentPacket.totalNormMoment r ≤ 2 * (2 : ℝ) ^ ((r : ℝ) * 1)) ∧
      ¬ subpureMomentPacket.IsPureOfWeight 2 1 := by
  refine ⟨fun r hr ↦ ?_, fun hPure ↦ ?_⟩
  · rw [EffectiveCohomologyPacket.totalNormMoment_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [subpureMomentPacket, Nat.cast_one, norm_one, one_pow, one_mul]
    have hr_real : (1 : ℝ) ≤ (r : ℝ) * 1 := by
      have hr_cast : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      linarith
    have hpow_ge := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr_real
    rw [Real.rpow_one] at hpow_ge
    linarith
  · have h1 : ‖subpureMomentPacket.frobEig 0 0‖ = (2 : ℝ) ^ ((1 : ℝ) / 2) :=
      hPure 0 (by decide) 0
    simp only [subpureMomentPacket, norm_one] at h1
    have hsq := rpow_half_pow_two_mul (by norm_num : (0 : ℝ) < 2) 1 1
    simp only [Nat.cast_one, mul_one, Real.rpow_one, ← h1] at hsq
    norm_num at hsq

end GaloisRepresentations.RamanujanWeightPurity.ShinTraceIsolation

end
