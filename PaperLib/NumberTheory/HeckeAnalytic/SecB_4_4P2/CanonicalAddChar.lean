module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.LocalField.Different.Trace
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion

/-!
# Tate's Canonical Local Additive Characters and the Local Different Exponent

This module constructs Tate's canonical additive character
$\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$ for every rational prime $p$, lifts it via the local
field trace to the canonical additive character $\alpha_{v, 0} : F_v \to \mathbb{C}^\times$ at
every finite place $v$ of a number field $F$, determines its exact conductor $-d_v$ in terms of the
local different exponent $d_v$, and establishes the global discriminant-logarithm identity
$$\sum_v d_v \log N(v) = \log |D_F|.$$

## Main declarations

* `TauCeti.padicCanonicalAddChar`: Tate's canonical $p$-adic additive character
  $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$ sending $x \in \mathbb{Q}_p$ to
  $\exp(2 \pi i r)$ for any $r \in \mathbb{Z}[1/p]$ with $\|x - r\|_p \le 1$.
* `TauCeti.padicCanonicalAddChar_eq_exp_of_sub_mem`,
  `TauCeti.padicCanonicalAddChar_apply_of_norm_le_one`,
  `TauCeti.padicCanonicalAddChar_apply_of_mem_valuationBall_zero`,
  `TauCeti.padicCanonicalAddChar_inv_p`,
  `TauCeti.padicCanonicalAddChar_inv_p_ne_one`,
  `TauCeti.padicCanonicalAddChar_eq_one_iff_norm_le_one`,
  `TauCeti.isSmoothUnitaryAddChar_padicCanonicalAddChar`,
  `TauCeti.padicCanonicalAddChar_conductor_zero`:
  evaluation, exact kernel $\mathbb{Z}_p$, smoothness, unitarity, and conductor $0$ of $\psi_p$.
* `TauCeti.GlobalNumberFields.localDifferentExponent`,
  `TauCeti.GlobalNumberFields.localDifferentExponent_eq_differentExponent`,
  `TauCeti.GlobalNumberFields.localDifferentExponent_eq_zero_of_not_dvd`,
  `TauCeti.GlobalNumberFields.hasFiniteSupport_localDifferentExponent`:
  the local different exponent $d_v$ of a number field $F$ at a finite place $v$, its agreement
  with `TauCeti.differentExponent`, and finiteness of its support.
* `TauCeti.GlobalNumberFields.localCanonicalAddChar`,
  `TauCeti.GlobalNumberFields.isSmoothUnitaryAddChar_localCanonicalAddChar`,
  `TauCeti.GlobalNumberFields.localCanonicalAddChar_trivial_on_invDifferent`,
  `TauCeti.GlobalNumberFields.localCanonicalAddChar_nontrivial_on_invMaximal_invDifferent`:
  Tate's canonical local additive character $\alpha_{v,0}$ on $F_v$, its smoothness and unitarity,
  and its exact conductor $-d_v$.
* `TauCeti.GlobalNumberFields.tsum_localDifferentExponent_mul_log_absNorm`,
  `TauCeti.GlobalNumberFields.tsum_localDifferentExponent_mul_log_natCard_residueField`,
  `TauCeti.GlobalNumberFields.localDifferentExponent_rat_eq_zero`,
  `TauCeti.GlobalNumberFields.exists_pos_localDifferentExponent_of_one_lt_natAbs_discr`:
  the global discriminant-logarithm identity and non-vacuity witnesses for $\mathbb{Q}$ and for
  every number field with $|D_F| > 1$.

## Source correspondence

Canonical local additive character and different-exponent infrastructure for number fields over
$\mathbb{Q}$, supporting local Fourier duality and explicit-formula discriminant terms.
-/

public section

open IsDedekindDomain NumberField ValuativeRel
open scoped NumberField

namespace TauCeti

/-! ### Tate's Canonical $p$-adic Additive Character -/

section PadicCanonicalAddChar

variable (p : ℕ) [Fact p.Prime]

/-- Existence of a rational tail representative $r = a / p^n \in \mathbb{Z}[1/p]$ with
$\|x - r\|_p \le 1$ for any $x \in \mathbb{Q}_p$. -/
private lemma exists_padicTailRep (x : ℚ_[p]) :
    ∃ r : ℚ, (∃ (n : ℕ) (a : ℤ), r = (a : ℚ) / (p : ℚ) ^ n) ∧ ‖x - (r : ℚ_[p])‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let n : ℕ := (-x.valuation).toNat
  have hnx : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx,
        ← zpow_add₀ hp_pos.ne']
      refine zpow_le_one_of_nonpos₀ hp_gt1.le ?_
      have hle : -x.valuation ≤ (n : ℤ) := Int.self_le_toNat (-x.valuation)
      linarith
  let y : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * x, hnx⟩
  let a : ℕ := y.appr n
  refine ⟨(a : ℚ) / (p : ℚ) ^ n, ⟨n, (a : ℤ), by simp⟩, ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
  have hsub : (p : ℚ_[p]) ^ n * x - (a : ℚ_[p]) = (p : ℚ_[p]) ^ n * (c : ℚ_[p]) := by
    have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc
    rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_natCast] at hcoe
    exact hcoe
  have hxr : x - (((a : ℚ) / (p : ℚ) ^ n : ℚ) : ℚ_[p]) = (c : ℚ_[p]) := by
    have hpn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n hp_ne
    apply mul_left_cancel₀ hpn
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ hpn, hsub]
  rw [hxr]
  exact c.2

private lemma exists_int_of_padicTailRep_norm_le_one {r : ℚ}
    (hr : ∃ (n : ℕ) (a : ℤ), r = (a : ℚ) / (p : ℚ) ^ n) (hnorm : ‖(r : ℚ_[p])‖ ≤ 1) :
    ∃ k : ℤ, r = (k : ℚ) := by
  obtain ⟨n, a, rfl⟩ := hr
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hle : ‖(a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    have h1 : ‖(a : ℚ_[p])‖ / (p : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      simpa [map_div₀, map_pow, Padic.norm_p_pow] using hnorm
    exact (div_le_one (zpow_pos hp_pos _)).mp h1
  have hdvd : ((p : ℤ) ^ n) ∣ a := by
    have h2 : ((p ^ n : ℕ) : ℤ) ∣ a := (Padic.norm_int_le_pow_iff_dvd a n).mp hle
    simpa only [Nat.cast_pow] using h2
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  rw [hk]
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n hp_ne_q)]

private lemma exp_eq_of_padicTailRep {x : ℚ_[p]} {r₁ r₂ : ℚ}
    (h₁ : (∃ (n : ℕ) (a : ℤ), r₁ = (a : ℚ) / (p : ℚ) ^ n) ∧ ‖x - (r₁ : ℚ_[p])‖ ≤ 1)
    (h₂ : (∃ (n : ℕ) (a : ℤ), r₂ = (a : ℚ) / (p : ℚ) ^ n) ∧ ‖x - (r₂ : ℚ_[p])‖ ≤ 1) :
    Complex.exp (2 * Real.pi * Complex.I * (r₁ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r₂ : ℂ)) := by
  obtain ⟨⟨n₁, a₁, hr₁⟩, hn₁⟩ := h₁
  obtain ⟨⟨n₂, a₂, hr₂⟩, hn₂⟩ := h₂
  have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hrep : ∃ (n : ℕ) (a : ℤ), r₁ - r₂ = (a : ℚ) / (p : ℚ) ^ n := by
    refine ⟨n₁ + n₂, a₁ * (p : ℤ) ^ n₂ - a₂ * (p : ℤ) ^ n₁, ?_⟩
    rw [hr₁, hr₂]
    push_cast
    rw [pow_add]
    field_simp [hp_ne_q]
  have hsub_norm : ‖((r₁ - r₂ : ℚ) : ℚ_[p])‖ ≤ 1 := by
    have hsplit : ((r₁ - r₂ : ℚ) : ℚ_[p]) = (x - (r₂ : ℚ_[p])) + (-(x - (r₁ : ℚ_[p]))) := by
      push_cast; ring
    rw [hsplit]
    exact (Padic.nonarchimedean _ _).trans (max_le hn₂ (by rwa [norm_neg]))
  obtain ⟨k, hk⟩ := exists_int_of_padicTailRep_norm_le_one p hrep hsub_norm
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  have hkc : (r₁ : ℂ) - (r₂ : ℂ) = (k : ℂ) := by
    have h := congrArg ((↑) : ℚ → ℂ) hk
    simpa only [Rat.cast_sub, Rat.cast_intCast] using h
  calc
    2 * Real.pi * Complex.I * (r₁ : ℂ) - 2 * Real.pi * Complex.I * (r₂ : ℂ) =
        2 * Real.pi * Complex.I * ((r₁ : ℂ) - (r₂ : ℂ)) := by ring
    _ = 2 * Real.pi * Complex.I * (k : ℂ) := by rw [hkc]
    _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring

/-- Tate's canonical $p$-adic additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$,
sending $x \in \mathbb{Q}_p$ to $\exp(2 \pi i r)$ for any rational $r \in \mathbb{Z}[1/p]$ with
$\|x - r\|_p \le 1$. -/
noncomputable def padicCanonicalAddChar : AddChar ℚ_[p] ℂ where
  toFun x :=
    Complex.exp (2 * Real.pi * Complex.I *
      ((Classical.choose (exists_padicTailRep p x) : ℚ) : ℂ))
  map_zero_eq_one' := by
    have h0 : (∃ (n : ℕ) (a : ℤ), (0 : ℚ) = (a : ℚ) / (p : ℚ) ^ n) ∧
        ‖(0 : ℚ_[p]) - ((0 : ℚ) : ℚ_[p])‖ ≤ 1 := ⟨⟨0, 0, by simp⟩, by simp⟩
    rw [exp_eq_of_padicTailRep p (Classical.choose_spec (exists_padicTailRep p 0)) h0]
    simp
  map_add_eq_mul' x y := by
    obtain ⟨rx, ⟨nx, ax, hrx⟩, hnx⟩ := exists_padicTailRep p x
    obtain ⟨ry, ⟨ny, ay, hry⟩, hny⟩ := exists_padicTailRep p y
    have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hxy : (∃ (n : ℕ) (a : ℤ), rx + ry = (a : ℚ) / (p : ℚ) ^ n) ∧
        ‖(x + y) - ((rx + ry : ℚ) : ℚ_[p])‖ ≤ 1 := by
      refine ⟨⟨nx + ny, ax * (p : ℤ) ^ ny + ay * (p : ℤ) ^ nx, ?_⟩, ?_⟩
      · rw [hrx, hry]
        push_cast
        rw [pow_add]
        field_simp [hp_ne_q]
      · have hsplit : (x + y) - ((rx + ry : ℚ) : ℚ_[p]) =
            (x - (rx : ℚ_[p])) + (y - (ry : ℚ_[p])) := by
          push_cast; ring
        rw [hsplit]
        exact (Padic.nonarchimedean _ _).trans (max_le hnx hny)
    rw [exp_eq_of_padicTailRep p (Classical.choose_spec (exists_padicTailRep p (x + y))) hxy,
      exp_eq_of_padicTailRep p (Classical.choose_spec (exists_padicTailRep p x))
        ⟨⟨nx, ax, hrx⟩, hnx⟩,
      exp_eq_of_padicTailRep p (Classical.choose_spec (exists_padicTailRep p y))
        ⟨⟨ny, ay, hry⟩, hny⟩,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Evaluation of `padicCanonicalAddChar` at any rational tail representative $r = a / p^n$ with
$\|x - r\|_p \le 1$. -/
theorem padicCanonicalAddChar_eq_exp_of_sub_mem {x : ℚ_[p]} {r : ℚ}
    (hr : ∃ (n : ℕ) (a : ℤ), r = (a : ℚ) / (p : ℚ) ^ n) (hx : ‖x - (r : ℚ_[p])‖ ≤ 1) :
    padicCanonicalAddChar p x = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) :=
  exp_eq_of_padicTailRep p (Classical.choose_spec (exists_padicTailRep p x)) ⟨hr, hx⟩

/-- Defining characterization of `padicCanonicalAddChar`: for every $x \in \mathbb{Q}_p$, there
exists $r = a / p^n \in \mathbb{Z}[1/p]$ with $\|x - r\|_p \le 1$ and
`padicCanonicalAddChar p x = exp (2πi r)`. -/
theorem padicCanonicalAddChar_def (x : ℚ_[p]) :
    ∃ r : ℚ, (∃ (n : ℕ) (a : ℤ), r = (a : ℚ) / (p : ℚ) ^ n) ∧
      ‖x - (r : ℚ_[p])‖ ≤ 1 ∧
      padicCanonicalAddChar p x = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
  obtain ⟨r, hr, hx⟩ := exists_padicTailRep p x
  exact ⟨r, hr, hx, padicCanonicalAddChar_eq_exp_of_sub_mem p hr hx⟩

/-- `padicCanonicalAddChar p` is trivial on the $p$-adic integers $\|x\|_p \le 1$. -/
theorem padicCanonicalAddChar_apply_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    padicCanonicalAddChar p x = 1 := by
  rw [padicCanonicalAddChar_eq_exp_of_sub_mem p (r := 0) ⟨0, 0, by simp⟩ (by simpa using hx)]
  simp

/-- `padicCanonicalAddChar p` is trivial on the depth-$0$ valuation ball $B_{\mathbb{Q}_p}(0)$. -/
theorem padicCanonicalAddChar_apply_of_mem_valuationBall_zero {x : ℚ_[p]}
    (hx : x ∈ valuationBall ℚ_[p] 0) : padicCanonicalAddChar p x = 1 := by
  rw [valuationBall_zero, Padic.integerRing_eq_subring, SetLike.mem_coe,
    PadicInt.mem_subring_iff] at hx
  exact padicCanonicalAddChar_apply_of_norm_le_one p hx

/-- Evaluation of `padicCanonicalAddChar p` at $p^{-1}$:
$\psi_p(p^{-1}) = \exp(2 \pi i / p)$. -/
@[simp]
theorem padicCanonicalAddChar_inv_p :
    padicCanonicalAddChar p ((p : ℚ_[p])⁻¹) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
  have h := padicCanonicalAddChar_eq_exp_of_sub_mem p (x := (p : ℚ_[p])⁻¹)
    (r := (1 : ℚ) / (p : ℚ)) ⟨1, 1, by simp⟩ (by simp)
  rw [h]
  congr 1
  push_cast
  ring

/-- `padicCanonicalAddChar p` is nontrivial at $p^{-1}$. -/
theorem padicCanonicalAddChar_inv_p_ne_one :
    padicCanonicalAddChar p ((p : ℚ_[p])⁻¹) ≠ 1 := by
  rw [padicCanonicalAddChar_inv_p, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : (p : ℂ)⁻¹ = (n : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc
      (p : ℂ)⁻¹ * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have h2 : (1 : ℂ) = (n : ℂ) * (p : ℂ) := by
    rw [← inv_mul_cancel₀ hp_ne, h1]
  have h3 : (1 : ℤ) = n * (p : ℤ) := by exact_mod_cast h2
  have hdvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
  exact (Fact.out : p.Prime).ne_one (Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd))

/-- Exact kernel characterization: $\psi_p(x) = 1$ if and only if $\|x\|_p \le 1$. -/
@[simp]
theorem padicCanonicalAddChar_eq_one_iff_norm_le_one {x : ℚ_[p]} :
    padicCanonicalAddChar p x = 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, padicCanonicalAddChar_apply_of_norm_le_one p⟩
  obtain ⟨r, hr_rep, hr_norm⟩ := exists_padicTailRep p x
  rw [padicCanonicalAddChar_eq_exp_of_sub_mem p hr_rep hr_norm, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrk_c : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
  have hrk : r = (k : ℚ) := by exact_mod_cast hrk_c
  have hkr_norm : ‖(r : ℚ_[p])‖ ≤ 1 := by
    rw [hrk, Rat.cast_intCast]
    exact Padic.norm_int_le_one k
  have hsplit : x = (x - (r : ℚ_[p])) + (r : ℚ_[p]) := by ring
  rw [hsplit]
  exact (Padic.nonarchimedean _ _).trans (max_le hr_norm hkr_norm)

/-- Tate's canonical $p$-adic additive character $\psi_p$ is a smooth nontrivial unitary additive
character of $\mathbb{Q}_p$. -/
theorem isSmoothUnitaryAddChar_padicCanonicalAddChar :
    IsSmoothUnitaryAddChar (padicCanonicalAddChar p) := by
  rw [isSmoothUnitaryAddChar_iff]
  refine ⟨?_, ?_, (p : ℚ_[p])⁻¹, padicCanonicalAddChar_inv_p_ne_one p⟩
  · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hball : Metric.closedBall x 1 ∈ nhds x :=
      (IsUltrametricDist.isOpen_closedBall x one_ne_zero).mem_nhds
        (Metric.mem_closedBall_self zero_le_one)
    refine ContinuousAt.congr (continuousAt_const (y := padicCanonicalAddChar p x)) ?_
    filter_upwards [hball] with y hy
    have hsub : ‖y - x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have heq : y = x + (y - x) := by ring
    rw [heq, AddChar.map_add_eq_mul, padicCanonicalAddChar_apply_of_norm_le_one p hsub, mul_one]
  · intro x
    obtain ⟨r, hr_rep, hr_norm⟩ := exists_padicTailRep p x
    rw [padicCanonicalAddChar_eq_exp_of_sub_mem p hr_rep hr_norm]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
        (((2 * Real.pi * (r : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Tate's canonical $p$-adic additive character $\psi_p$ has exact conductor $0$: it vanishes on
$B_{\mathbb{Q}_p}(0)$ and is nontrivial on $B_{\mathbb{Q}_p}(-1)$. -/
theorem padicCanonicalAddChar_conductor_zero :
    (∀ z ∈ valuationBall ℚ_[p] 0, padicCanonicalAddChar p z = 1) ∧
      ∃ x₀ ∈ valuationBall ℚ_[p] (-1), padicCanonicalAddChar p x₀ ≠ 1 := by
  refine ⟨fun _ hz ↦ padicCanonicalAddChar_apply_of_mem_valuationBall_zero p hz,
    (p : ℚ_[p])⁻¹, ?_, padicCanonicalAddChar_inv_p_ne_one p⟩
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_one,
    Padic.natCard_residueField p]
  have hcoe : (normalizedAbsoluteValue ℚ_[p] ((p : ℚ_[p])⁻¹) : ℝ) ≤ (p : ℝ) := by
    rw [show (normalizedAbsoluteValue ℚ_[p] ((p : ℚ_[p])⁻¹) : ℝ) =
        ((normalizedAbsoluteValue ℚ_[p] ((p : ℚ_[p])⁻¹) : NNReal) : ℝ) from rfl,
      Padic.normalizedAbsoluteValue_eq_nnnorm, coe_nnNorm, norm_inv, Padic.norm_p, inv_inv]
  exact_mod_cast hcoe

end PadicCanonicalAddChar

end TauCeti

/-! ### Canonical Local Additive Characters and Different Exponents of Number Fields -/

namespace TauCeti.GlobalNumberFields

section LocalDifferentAndAddChar

variable (F : Type*) [Field F] [NumberField F]

/-- The local different exponent $d_v = \mathrm{ord}_v(\mathfrak{D}_{F/\mathbb{Q}})$ of a number
field $F$ at a finite place $v$. -/
noncomputable def localDifferentExponent (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  multiplicity v.asIdeal (differentIdeal (𝓞 ℚ) (𝓞 F))

/-- Defining formula for `localDifferentExponent`. -/
theorem localDifferentExponent_def (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentExponent F v = multiplicity v.asIdeal (differentIdeal (𝓞 ℚ) (𝓞 F)) := by rfl

/-- Under the canonical completion algebra structure, `localDifferentExponent F v` equals the local
field different exponent `TauCeti.differentExponent` of $F_v / \mathbb{Q}_{v_0}$. -/
theorem localDifferentExponent_eq_differentExponent (v : HeightOneSpectrum (𝓞 F)) :
    open scoped AdicCompletionExtension in
    let _ : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
    localDifferentExponent F v =
      TauCeti.differentExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) := by
  open scoped AdicCompletionExtension in
  intro _
  rw [HeightOneSpectrum.differentExponent_adicCompletion_eq_multiplicity_differentIdeal
      (v.under (𝓞 ℚ)) v,
    HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers (K := ℚ) (L := F)
      (v.under (𝓞 ℚ)) v,
    localDifferentExponent_def]

/-- If $v$ does not divide $\mathfrak{D}_{F/\mathbb{Q}}$, then $d_v = 0$. -/
theorem localDifferentExponent_eq_zero_of_not_dvd {v : HeightOneSpectrum (𝓞 F)}
    (hv : ¬ v.asIdeal ∣ differentIdeal (𝓞 ℚ) (𝓞 F)) :
    localDifferentExponent F v = 0 := by
  rw [localDifferentExponent_def]
  exact multiplicity_eq_zero_of_not_dvd hv

/-- Only finitely many finite places $v$ of $F$ have nonzero local different exponent $d_v$. -/
theorem hasFiniteSupport_localDifferentExponent :
    Function.HasFiniteSupport (localDifferentExponent F) := by
  have hne : differentIdeal (𝓞 ℚ) (𝓞 F) ≠ 0 := by
    rw [Submodule.zero_eq_bot]
    exact differentIdeal_ne_bot
  have hmul := Ideal.hasFiniteMulSupport hne
  refine hmul.subset fun v hv ↦ ?_
  simp only [Function.mem_support, ne_eq] at hv
  simp only [Function.mem_mulSupport, ne_eq]
  intro h1
  have hmax := HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity
    (I := differentIdeal (𝓞 ℚ) (𝓞 F)) (by simpa [Submodule.zero_eq_bot] using hne) v
  rw [h1, Ideal.one_eq_top] at hmax
  have hle : v.asIdeal ^ multiplicity v.asIdeal (differentIdeal (𝓞 ℚ) (𝓞 F)) ≤ v.asIdeal :=
    Ideal.pow_le_self hv
  exact v.isPrime.ne_top (eq_top_iff.mpr (hmax.le.trans hle))

/-- Tate's canonical local additive character $\alpha_{v, 0} : F_v \to \mathbb{C}^\times$ at a
finite place $v$ of a number field $F$, obtained by composing $\psi_p$ with the completion
identification $\mathbb{Q}_{v_0} \simeq \mathbb{Q}_p$ and the local trace
$\mathrm{Tr}_{F_v / \mathbb{Q}_{v_0}}$. -/
noncomputable def localCanonicalAddChar (v : HeightOneSpectrum (𝓞 F)) :
    AddChar (v.adicCompletion F) ℂ :=
  open scoped AdicCompletionExtension in
  let v₀ := v.under (𝓞 ℚ)
  let _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
  let p := Rat.HeightOneSpectrum.primesEquiv v₀
  let _ : Fact p.1.Prime := ⟨p.2⟩
  (TauCeti.padicCanonicalAddChar p.1).compAddMonoidHom
    (((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v₀).toRingHom.toAddMonoidHom).comp
      (Algebra.trace (v₀.adicCompletion ℚ) (v.adicCompletion F)).toAddMonoidHom)

/-- Defining formula for `localCanonicalAddChar`. -/
theorem localCanonicalAddChar_def (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    open scoped AdicCompletionExtension in
    let v₀ := v.under (𝓞 ℚ)
    let _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
    let p := Rat.HeightOneSpectrum.primesEquiv v₀
    let _ : Fact p.1.Prime := ⟨p.2⟩
    localCanonicalAddChar F v x =
      TauCeti.padicCanonicalAddChar p.1
        (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v₀
          (Algebra.trace (v₀.adicCompletion ℚ) (v.adicCompletion F) x)) := by rfl

private lemma padicEquiv_mem_subring_iff (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (y : v₀.adicCompletion ℚ) :
    let p := Rat.HeightOneSpectrum.primesEquiv v₀
    let _ : Fact p.1.Prime := ⟨p.2⟩
    ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v₀ y‖ ≤ 1 ↔ y ∈ 𝒪[v₀.adicCompletion ℚ] := by
  let p := Rat.HeightOneSpectrum.primesEquiv v₀
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v₀
  have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v₀
  have hmem : y ∈ 𝒪[v₀.adicCompletion ℚ] ↔ y ∈ v₀.adicCompletionIntegers ℚ := by
    rw [HeightOneSpectrum.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  rw [hmem]
  refine ⟨fun h ↦ ?_, fun hy ↦ ?_⟩
  · have hsub : e y ∈ PadicInt.subring p.1 := h
    obtain ⟨z, hz, hzy⟩ := hbij.surjOn hsub
    have heq : z = y := by
      have h1 : e.invFun (e.toFun z) = e.invFun (e.toFun y) := congrArg e.invFun hzy
      exact (e.left_inv z).symm.trans (h1.trans (e.left_inv y))
    rwa [← heq]
  · exact hbij.mapsTo hy

private lemma localCanonicalAddChar_eq_one_iff_trace_mem (v : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal] (x : v.adicCompletion F) :
    open scoped AdicCompletionExtension in
    localCanonicalAddChar F v x = 1 ↔
      Algebra.trace ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) x ∈
        𝒪[(v.under (𝓞 ℚ)).adicCompletion ℚ] := by
  open scoped AdicCompletionExtension in
  let v₀ := v.under (𝓞 ℚ)
  let p := Rat.HeightOneSpectrum.primesEquiv v₀
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hdef := localCanonicalAddChar_def F v x
  dsimp only at hdef
  rw [hdef, TauCeti.padicCanonicalAddChar_eq_one_iff_norm_le_one]
  exact padicEquiv_mem_subring_iff v₀ _

/-- The canonical local additive character $\alpha_{v, 0}$ is trivial on the fractional inverse
different ball $B_{F_v}(-d_v)$. -/
theorem localCanonicalAddChar_trivial_on_invDifferent (v : HeightOneSpectrum (𝓞 F)) :
    ∀ z ∈ TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExponent F v : ℤ)),
      localCanonicalAddChar F v z = 1 := by
  open scoped AdicCompletionExtension in
  let v₀ := v.under (𝓞 ℚ)
  let _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
  set K₀ := v₀.adicCompletion ℚ
  set L := v.adicCompletion F
  set e : ℕ := TauCeti.ramificationIndex K₀ L
  set d : ℕ := localDifferentExponent F v
  have hd_eq : d = TauCeti.differentExponent K₀ L :=
    localDifferentExponent_eq_differentExponent F v
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos (K := K₀) (L := L)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K₀]
  have hπ_ne : (π : K₀) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  let πu : K₀ˣ := Units.mk0 (π : K₀) hπ_ne
  have hπ_val : TauCeti.normalizedValuation K₀ πu = .ofAdd 1 :=
    TauCeti.normalizedValuation_irreducible hπ
  have hπL_val : (TauCeti.normalizedValuation L
      (Units.map (algebraMap K₀ L : K₀ →* L) πu)).toAdd = (e : ℤ) := by
    rw [TauCeti.toAdd_normalizedValuation_algebraMap, hπ_val, toAdd_ofAdd, mul_one]
  intro z hz
  rw [localCanonicalAddChar_eq_one_iff_trace_mem]
  let k : ℕ := d
  have hke_ge : d ≤ k * e := Nat.le_mul_of_pos_right d he_pos
  set m : ℕ := k * e - d
  have hmem_m : algebraMap K₀ L ((π : K₀) ^ k) * z ∈ TauCeti.valuationBall L (m : ℤ) := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · rw [TauCeti.mem_valuationBall_iff] at hz ⊢
      rcases hz with rfl | hzval
      · exact absurd rfl hz0
      · right
        have hπk_ne : algebraMap K₀ L ((π : K₀) ^ k) ≠ 0 :=
          (map_ne_zero (algebraMap K₀ L)).mpr (pow_ne_zero k hπ_ne)
        let uπ : Lˣ := Units.mk0 (algebraMap K₀ L ((π : K₀) ^ k)) hπk_ne
        let uz : Lˣ := Units.mk0 z hz0
        have huπ_eq : uπ = (Units.map (algebraMap K₀ L : K₀ →* L) πu) ^ k := by
          ext; simp [uπ, πu]
        have hv_mul : TauCeti.normalizedValuationWithZero L (algebraMap K₀ L ((π : K₀) ^ k) * z) =
            WithZero.exp ((k : ℤ) * (e : ℤ) + (TauCeti.normalizedValuation L uz).toAdd) := by
          have h1 := TauCeti.normalizedValuationWithZero_coe (uπ * uz)
          rw [Units.val_mul, show (uπ : L) = algebraMap K₀ L ((π : K₀) ^ k) from rfl,
            show (uz : L) = z from rfl] at h1
          rw [h1, map_mul, huπ_eq, map_pow, WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj]
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_pow, hπL_val, toAdd_ofAdd, nsmul_eq_mul]
        have hvz : TauCeti.normalizedValuationWithZero L z =
            WithZero.exp (TauCeti.normalizedValuation L uz).toAdd := by
          have h1 := TauCeti.normalizedValuationWithZero_coe uz
          rw [show (uz : L) = z from rfl] at h1
          rw [h1, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
        rw [hvz, WithZero.exp_le_exp] at hzval
        rw [hv_mul, WithZero.exp_le_exp]
        have hm_cast : (m : ℤ) = (k : ℤ) * (e : ℤ) - (d : ℤ) := by omega
        linarith
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall m] at hmem_m
  obtain ⟨y, hy_mem, hy_eq⟩ := hmem_m
  have htr_mem : Algebra.intTrace 𝒪[K₀] 𝒪[L] y ∈ IsLocalRing.maximalIdeal 𝒪[K₀] ^ k := by
    refine TauCeti.intTrace_mem_maximalIdeal_pow_of_mem hy_mem ?_
    rw [← hd_eq]
    have hadd : m + d = k * e := Nat.sub_add_cancel hke_ge
    rw [hadd, mul_comm]
  have htr_dvd : π ^ k ∣ Algebra.intTrace 𝒪[K₀] 𝒪[L] y := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at htr_mem
    exact htr_mem
  obtain ⟨w, hw⟩ := htr_dvd
  have htr_alg : algebraMap 𝒪[K₀] K₀ (Algebra.intTrace 𝒪[K₀] 𝒪[L] y) =
      Algebra.trace K₀ L (y : L) :=
    Algebra.algebraMap_intTrace (K := K₀) (L := L) y
  have htrace_z : Algebra.trace K₀ L z = (w : K₀) := by
    apply mul_left_cancel₀ (pow_ne_zero k hπ_ne)
    have hsmul : ((π : K₀) ^ k) * Algebra.trace K₀ L z =
        Algebra.trace K₀ L (algebraMap K₀ L ((π : K₀) ^ k) * z) := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [hsmul, ← hy_eq, ← htr_alg, hw]
    simp [Algebra.algebraMap_ofSubsemiring_apply]
  rw [htrace_z]
  exact w.2

/-- The canonical local additive character $\alpha_{v, 0}$ is nontrivial on
$B_{F_v}(-d_v - 1)$, showing that its exact conductor is $-d_v$. -/
theorem localCanonicalAddChar_nontrivial_on_invMaximal_invDifferent
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x₀ ∈ TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExponent F v : ℤ) - 1),
      localCanonicalAddChar F v x₀ ≠ 1 := by
  open scoped AdicCompletionExtension in
  let v₀ := v.under (𝓞 ℚ)
  let _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
  set K₀ := v₀.adicCompletion ℚ
  set L := v.adicCompletion F
  set e : ℕ := TauCeti.ramificationIndex K₀ L
  set d : ℕ := localDifferentExponent F v
  have hd_eq : d = TauCeti.differentExponent K₀ L :=
    localDifferentExponent_eq_differentExponent F v
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos (K := K₀) (L := L)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K₀]
  have hπ_ne : (π : K₀) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  let πu : K₀ˣ := Units.mk0 (π : K₀) hπ_ne
  have hπ_val : TauCeti.normalizedValuation K₀ πu = .ofAdd 1 :=
    TauCeti.normalizedValuation_irreducible hπ
  have hπL_val : (TauCeti.normalizedValuation L
      (Units.map (algebraMap K₀ L : K₀ →* L) πu)).toAdd = (e : ℤ) := by
    rw [TauCeti.toAdd_normalizedValuation_algebraMap, hπ_val, toAdd_ofAdd, mul_one]
  let k : ℕ := d + 1
  have hke_gt : d + 1 ≤ k * e := Nat.le_mul_of_pos_right (d + 1) he_pos
  set m : ℕ := k * e - d - 1
  have hdiv : (m + TauCeti.differentExponent K₀ L) / e = k - 1 := by
    rw [← hd_eq]
    have hmd : m + d = k * e - 1 := by omega
    rw [hmd]
    have hsplit : k * e - 1 = e * (k - 1) + (e - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rw 1 [hk1]
      rw [Nat.add_mul, one_mul, mul_comm (k - 1) e, Nat.add_sub_assoc he_pos]
    rw [hsplit, Nat.mul_add_div he_pos, Nat.div_eq_of_lt (Nat.sub_lt he_pos Nat.zero_lt_one),
      add_zero]
  have hmap := TauCeti.map_intTrace_maximalIdeal_pow K₀ L m
  rw [hdiv] at hmap
  have hπ_mem : π ^ (k - 1) ∈ IsLocalRing.maximalIdeal 𝒪[K₀] ^ (k - 1) := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← hmap, Submodule.mem_map] at hπ_mem
  obtain ⟨y, hy_mem, hy_tr⟩ := hπ_mem
  have hy_mem' : y ∈ IsLocalRing.maximalIdeal 𝒪[L] ^ m := hy_mem
  let x₀ : L := algebraMap K₀ L (((π : K₀) ^ k)⁻¹) * (y : L)
  refine ⟨x₀, ?_, ?_⟩
  · have hy_ball : (y : L) ∈ TauCeti.valuationBall L (m : ℤ) := by
      rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall m]
      exact ⟨y, hy_mem', rfl⟩
    rcases eq_or_ne (y : L) 0 with hy0 | hy0
    · simp [x₀, hy0]
    · rw [TauCeti.mem_valuationBall_iff] at hy_ball ⊢
      rcases hy_ball with h0 | hyval
      · exact absurd h0 hy0
      · right
        have hπk_inv_ne : algebraMap K₀ L (((π : K₀) ^ k)⁻¹) ≠ 0 :=
          (map_ne_zero (algebraMap K₀ L)).mpr (inv_ne_zero (pow_ne_zero k hπ_ne))
        let uπ_inv : Lˣ := Units.mk0 (algebraMap K₀ L (((π : K₀) ^ k)⁻¹)) hπk_inv_ne
        let uy : Lˣ := Units.mk0 (y : L) hy0
        have huπ_eq : uπ_inv = ((Units.map (algebraMap K₀ L : K₀ →* L) πu) ^ k)⁻¹ := by
          ext; simp [uπ_inv, πu]
        have hv_mul : TauCeti.normalizedValuationWithZero L x₀ =
            WithZero.exp (-(k : ℤ) * (e : ℤ) + (TauCeti.normalizedValuation L uy).toAdd) := by
          have h1 := TauCeti.normalizedValuationWithZero_coe (uπ_inv * uy)
          rw [Units.val_mul, show (uπ_inv : L) = algebraMap K₀ L (((π : K₀) ^ k)⁻¹) from rfl,
            show (uy : L) = (y : L) from rfl] at h1
          rw [h1, map_mul, huπ_eq, map_inv, map_pow, WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj]
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_inv, toAdd_pow, hπL_val, toAdd_ofAdd, nsmul_eq_mul, neg_mul]
        have hvy : TauCeti.normalizedValuationWithZero L (y : L) =
            WithZero.exp (TauCeti.normalizedValuation L uy).toAdd := by
          have h1 := TauCeti.normalizedValuationWithZero_coe uy
          rw [show (uy : L) = (y : L) from rfl] at h1
          rw [h1, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
        rw [hvy, WithZero.exp_le_exp] at hyval
        rw [hv_mul, WithZero.exp_le_exp]
        have hm_cast : (m : ℤ) = (k : ℤ) * (e : ℤ) - (d : ℤ) - 1 := by omega
        linarith
  · rw [ne_eq, localCanonicalAddChar_eq_one_iff_trace_mem]
    have htr_x₀ : Algebra.trace K₀ L x₀ = (π : K₀)⁻¹ := by
      have htr_alg : algebraMap 𝒪[K₀] K₀ (Algebra.intTrace 𝒪[K₀] 𝒪[L] y) =
          Algebra.trace K₀ L (y : L) :=
        Algebra.algebraMap_intTrace (K := K₀) (L := L) y
      have htr_y : Algebra.trace K₀ L (y : L) = (π : K₀) ^ (k - 1) := by
        rw [← htr_alg, hy_tr]
        simp [Algebra.algebraMap_ofSubsemiring_apply]
      calc
        Algebra.trace K₀ L x₀ = (((π : K₀) ^ k)⁻¹) * Algebra.trace K₀ L (y : L) := by
          dsimp only [x₀]
          rw [← Algebra.smul_def, map_smul, smul_eq_mul]
        _ = (((π : K₀) ^ k)⁻¹) * (π : K₀) ^ (k - 1) := by rw [htr_y]
        _ = (π : K₀)⁻¹ := by
          have hk1 : k = (k - 1) + 1 := by omega
          nth_rw 1 [hk1]
          rw [pow_succ, mul_inv, mul_comm (((π : K₀) ^ (k - 1))⁻¹) ((π : K₀)⁻¹), mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hπ_ne), mul_one]
    rw [htr_x₀]
    intro hmem
    have hunit : IsUnit π := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(π : K₀)⁻¹, hmem⟩, Subtype.ext ?_⟩
      change (π : K₀) * (π : K₀)⁻¹ = 1
      exact mul_inv_cancel₀ hπ_ne
    exact hπ.not_isUnit hunit

/-- Tate's canonical local additive character $\alpha_{v, 0}$ is a smooth nontrivial unitary
additive character of $F_v$. -/
theorem isSmoothUnitaryAddChar_localCanonicalAddChar (v : HeightOneSpectrum (𝓞 F)) :
    TauCeti.IsSmoothUnitaryAddChar (localCanonicalAddChar F v) := by
  open scoped AdicCompletionExtension in
  let v₀ := v.under (𝓞 ℚ)
  let _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨HeightOneSpectrum.under_asIdeal (𝓞 ℚ) v⟩
  let p := Rat.HeightOneSpectrum.primesEquiv v₀
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [TauCeti.isSmoothUnitaryAddChar_iff]
  have hpadic := TauCeti.isSmoothUnitaryAddChar_padicCanonicalAddChar p.1
  rw [TauCeti.isSmoothUnitaryAddChar_iff] at hpadic
  obtain ⟨x₀, -, hx₀⟩ := localCanonicalAddChar_nontrivial_on_invMaximal_invDifferent F v
  refine ⟨?_, fun x ↦ ?_, x₀, hx₀⟩
  · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion F) (.ofAdd 1)
    have hopen : IsOpen (TauCeti.valuationBall (v.adicCompletion F)
        (-(localDifferentExponent F v : ℤ))) := by
      rw [TauCeti.valuationBall_eq_smul_integer hϖ]
      exact Valuation.isOpen_integer.smul₀
        ((ϖ ^ (-(localDifferentExponent F v : ℤ)) : (v.adicCompletion F)ˣ).ne_zero)
    have hnhds : (fun y : v.adicCompletion F ↦ y - x) ⁻¹'
        TauCeti.valuationBall (v.adicCompletion F) (-(localDifferentExponent F v : ℤ)) ∈
        nhds x := by
      refine (hopen.preimage (continuous_id.sub continuous_const)).mem_nhds ?_
      simp
    refine ContinuousAt.congr (continuousAt_const (y := localCanonicalAddChar F v x)) ?_
    filter_upwards [hnhds] with y hy
    have htriv : localCanonicalAddChar F v (y - x) = 1 :=
      localCanonicalAddChar_trivial_on_invDifferent F v (y - x) hy
    have heq : y = x + (y - x) := by ring
    rw [heq, AddChar.map_add_eq_mul, htriv, mul_one]
  · rw [localCanonicalAddChar_def]
    exact hpadic.2.1 _

end LocalDifferentAndAddChar

/-! ### Global Discriminant Identity and Non-Vacuity Witnesses -/

section DiscriminantIdentity

variable (F : Type*) [Field F] [NumberField F]

/-- **Global discriminant-logarithm identity:**
$$\sum_v d_v \log N(v) = \log |D_F|.$$ -/
theorem tsum_localDifferentExponent_mul_log_absNorm :
    ∑' v : HeightOneSpectrum (𝓞 F),
        (localDifferentExponent F v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      Real.log ((NumberField.discr F).natAbs : ℝ) := by
  have hD_ne : differentIdeal (𝓞 ℚ) (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hfin : (Function.support (localDifferentExponent F)).Finite :=
    hasFiniteSupport_localDifferentExponent F
  let S : Finset (HeightOneSpectrum (𝓞 F)) := hfin.toFinset
  have htsum : ∑' v : HeightOneSpectrum (𝓞 F),
      (localDifferentExponent F v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ v ∈ S, (localDifferentExponent F v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    refine tsum_eq_sum fun v hv ↦ ?_
    have hv0 : localDifferentExponent F v = 0 := by
      by_contra hne
      exact hv (hfin.mem_toFinset.mpr hne)
    simp [hv0]
  rw [htsum]
  have hfac : ∏ v ∈ S, v.asIdeal ^ localDifferentExponent F v = differentIdeal (𝓞 ℚ) (𝓞 F) := by
    have hfp := Ideal.finprod_heightOneSpectrum_pow_multiplicity hD_ne
    rw [← hfp]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv ↦ ?_
    rw [Function.mem_mulSupport] at hv
    refine hfin.mem_toFinset.mpr fun h0 ↦ hv ?_
    rw [localDifferentExponent_def] at h0
    rw [h0, pow_zero]
  have habs : (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ localDifferentExponent F v : ℕ) =
      (NumberField.discr F).natAbs := by
    have hnorm := congrArg Ideal.absNorm hfac
    rw [map_prod, TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
      NumberField.absNorm_differentIdeal F (𝓞 F)] at hnorm
    simpa only [map_pow] using hnorm
  have hlog : Real.log ((NumberField.discr F).natAbs : ℝ) =
      Real.log (∏ v ∈ S, ((Ideal.absNorm v.asIdeal : ℝ) ^ localDifferentExponent F v)) := by
    rw [← habs]
    push_cast
    rfl
  rw [hlog, Real.log_prod fun v _ ↦ pow_ne_zero _
      (Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Real.log_pow]

/-- Variant of the global discriminant-logarithm identity expressed via the local residue-field
cardinalities $\mathrm{card}(\kappa_{F_v}) = N(v)$. -/
theorem tsum_localDifferentExponent_mul_log_natCard_residueField :
    ∑' v : HeightOneSpectrum (𝓞 F),
        (localDifferentExponent F v : ℝ) * Real.log (Nat.card 𝓀[v.adicCompletion F] : ℝ) =
      Real.log ((NumberField.discr F).natAbs : ℝ) := by
  have hcongr : ∀ v : HeightOneSpectrum (𝓞 F),
      (localDifferentExponent F v : ℝ) * Real.log (Nat.card 𝓀[v.adicCompletion F] : ℝ) =
        (localDifferentExponent F v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := fun v ↦ by
    rw [v.natCard_residueField_adicCompletion_eq_absNorm (K := F)]
  simp_rw [hcongr]
  exact tsum_localDifferentExponent_mul_log_absNorm F

/-- Over $\mathbb{Q}$, every finite place $v$ has local different exponent $d_v = 0$. -/
@[simp]
theorem localDifferentExponent_rat_eq_zero (v : HeightOneSpectrum (𝓞 ℚ)) :
    localDifferentExponent ℚ v = 0 := by
  have hsum := tsum_localDifferentExponent_mul_log_absNorm ℚ
  rw [NumberField.discr_rat] at hsum
  simp only [Int.natAbs_one, Nat.cast_one, Real.log_one] at hsum
  have hfin : (Function.support (localDifferentExponent ℚ)).Finite :=
    hasFiniteSupport_localDifferentExponent ℚ
  have hnonneg : ∀ w : HeightOneSpectrum (𝓞 ℚ),
      0 ≤ (localDifferentExponent ℚ w : ℝ) * Real.log (Ideal.absNorm w.asIdeal : ℝ) := fun w ↦ by
    refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    have hgt : 1 ≤ Ideal.absNorm w.asIdeal :=
      Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
    exact_mod_cast hgt
  have hs : Summable fun w : HeightOneSpectrum (𝓞 ℚ) ↦
      (localDifferentExponent ℚ w : ℝ) * Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun w hw ↦ ?_
    have hw0 : localDifferentExponent ℚ w = 0 := by
      by_contra hne
      exact hw (hfin.mem_toFinset.mpr hne)
    simp [hw0]
  have hterm : (localDifferentExponent ℚ v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) = 0 := by
    have hle : (localDifferentExponent ℚ v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑' w : HeightOneSpectrum (𝓞 ℚ),
          (localDifferentExponent ℚ w : ℝ) * Real.log (Ideal.absNorm w.asIdeal : ℝ) :=
      hs.le_tsum v fun w _ ↦ hnonneg w
    linarith [hnonneg v]
  have hlog_pos : 0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    refine Real.log_pos ?_
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h1 ↦
      v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have hgt1 : 1 < Ideal.absNorm v.asIdeal := by omega
    exact_mod_cast hgt1
  have hzero_real : (localDifferentExponent ℚ v : ℝ) = 0 :=
    (mul_eq_zero.mp hterm).resolve_right hlog_pos.ne'
  exact_mod_cast hzero_real

/-- Whenever $|D_F| > 1$ (in particular, for every number field $F \ne \mathbb{Q}$), there exists
a finite place $v$ of $F$ with strictly positive local different exponent $d_v > 0$. -/
theorem exists_pos_localDifferentExponent_of_one_lt_natAbs_discr
    (hD : 1 < (NumberField.discr F).natAbs) :
    ∃ v : HeightOneSpectrum (𝓞 F), 0 < localDifferentExponent F v := by
  by_contra h
  push Not at h
  have hzero : ∀ v : HeightOneSpectrum (𝓞 F), localDifferentExponent F v = 0 :=
    fun v ↦ Nat.eq_zero_of_le_zero (h v)
  have hsum := tsum_localDifferentExponent_mul_log_absNorm F
  simp only [hzero, Nat.cast_zero, zero_mul, tsum_zero] at hsum
  have hpos : 0 < Real.log ((NumberField.discr F).natAbs : ℝ) :=
    Real.log_pos (by exact_mod_cast hD)
  linarith

end DiscriminantIdentity

end TauCeti.GlobalNumberFields
