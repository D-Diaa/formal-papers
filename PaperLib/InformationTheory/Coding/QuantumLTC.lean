module

public import PaperLib.InformationTheory.Coding.LocallyTestable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Open Conjectures and Bounds on Asymptotically-Good Binary Quantum LTCs

This module records the open-conjecture predicates for asymptotically-good polylogarithmic-query
and constant-query ($c^3$-qLTC) binary quantum locally testable CSS codes
(`PaperLib.InformationTheory.IsAsymptoticallyGoodBinaryQuantumLTC`,
`PaperLib.InformationTheory.AsymptoticallyGoodBinaryQuantumLTCConjecture`,
`PaperLib.InformationTheory.IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC`,
`PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`),
establishes their projection API, polylogarithmic relaxation bridge, and conditional
large-block-length tail forms, and proves base-case, single-block parameter realization, and
sharpness obstruction theorems strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Polylogarithmic-query quantum LTC conjecture and tail**:
   * `PaperLib.InformationTheory.IsAsymptoticallyGoodBinaryQuantumLTC`: predicate asserting that
     an infinite family of binary CSS codes $Q_m$ on strictly increasing block lengths $n_m \ge 2$
     achieves constant rate (`ρ * n m ≤ (Q m).logicalQubits`), linear distance
     (`δ * n m ≤ (Q m).minDist`), polylogarithmic query complexity
     (`q m ≤ C * (Real.log (n m)) ^ d`), and local testability of both $Q_m.\mathrm{codeX}$ and
     $Q_m.\mathrm{codeZ}$ with soundness $1/4$.
   * `PaperLib.InformationTheory.AsymptoticallyGoodBinaryQuantumLTCConjecture`: open-conjecture
     `Prop` asserting existence of such a family (a polylogarithmic-locality relaxation of the
     $c^3$-qLTC conjecture).
   * `PaperLib.InformationTheory.exists_asymptoticallyGood_binary_quantumLTC_tail`: passing to a
     sufficiently large block-length tail ensures `3 ≤ (Q m).minDist` and
     `q m < (Q m).minDist - 1` for every `m`.
2. **Constant-query ($c^3$-qLTC) conjecture, relaxation, and tail**:
   * `PaperLib.InformationTheory.IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC`: constant-query
     strengthening with fixed query budget `q : ℕ`.
   * `PaperLib.InformationTheory.IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.to_polylog` and
     `ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture.to_polylog`: every constant-query
     family relaxes to a degree-`0` polylogarithmic-query family.
   * `PaperLib.InformationTheory.exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail`:
     conditional tail form preserving constant query budget `q` while ensuring
     `3 ≤ (Q m).minDist` and `q < (Q m).minDist - 1` for every `m`.
3. **Concrete realizations and sharpness obstructions under standard Lean axioms**:
   * `PaperLib.InformationTheory.exists_binary_quantumLTC_minDist_three`: the Steane
     $\llbracket 7, 1, 3 \rrbracket$ binary CSS code witnesses a finite non-degenerate binary
     quantum $4$-LTC with proper check code $C_X \ne \top$, logical dimension $1$, and minimum
     distance $3$.
   * Unnamed `example` blocks verify single-block satisfaction of both the polylogarithmic-query
     and constant-query inequalities on the Steane code.
   * `not_exists_asymptoticallyGood_binary_quantumLTC_of_add_two_mul_gt_one`: by the CSS quantum
     Singleton bound, no strictly increasing family of binary CSS codes can achieve constant rate
     $\rho > 0$ and linear relative distance $\delta > 0$ with $\rho + 2\delta > 1$.
   * `PaperLib.InformationTheory.not_isLocallyTestableCSSCode_zero_of_codeX_ne_top` and
     `not_isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_zero_of_codeX_ne_top`: no binary CSS
     code with proper check code $Q.\mathrm{codeX} \ne \top$ is $0$-query locally testable for any
     positive soundness, and hence no $0$-query constant-query family can contain such a code.

## Main definitions

* `PaperLib.InformationTheory.IsAsymptoticallyGoodBinaryQuantumLTC`: predicate for
  asymptotically-good polylogarithmic-query binary quantum LTC families.
* `PaperLib.InformationTheory.AsymptoticallyGoodBinaryQuantumLTCConjecture`: open-conjecture
  `Prop` asserting existence of an asymptotically-good polylogarithmic-query binary quantum LTC
  family.
* `PaperLib.InformationTheory.IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC`: predicate for
  asymptotically-good constant-query binary quantum LTC families.
* `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`:
  open-conjecture `Prop` asserting existence of an asymptotically-good constant-query binary
  quantum LTC family.

## Main results

Inside `namespace PaperLib.InformationTheory`:
* `isAsymptoticallyGoodBinaryQuantumLTC_iff`, `asymptoticallyGoodBinaryQuantumLTCConjecture_iff`,
  and projection lemmas `IsAsymptoticallyGoodBinaryQuantumLTC.strictMono`, `two_le`, `rate_pos`,
  `dist_pos`, `queryConst_pos`, `rate_le`, `minDist_le`, `query_le`, `isLocallyTestableCSSCode`.
* `exists_asymptoticallyGood_binary_quantumLTC_tail`: conditional tail theorem for the
  polylogarithmic-query conjecture.
* `isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_iff`,
  `constantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture_iff`, projection lemmas
  `IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.strictMono`, `two_le`, `rate_pos`,
  `dist_pos`, `rate_le`, `minDist_le`, `isLocallyTestableCSSCode`, and relaxation lemmas
  `.to_polylog`.
* `exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail`: conditional tail theorem for
  the constant-query conjecture.
* `exists_binary_quantumLTC_minDist_three`,
  `not_exists_asymptoticallyGood_binary_quantumLTC_of_add_two_mul_gt_one`,
  `not_isLocallyTestableCSSCode_zero_of_codeX_ne_top`,
  `not_isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_zero_of_codeX_ne_top`: base-case witness
  and rate–distance / query-complexity sharpness obstructions proved strictly under standard Lean
  axioms.

## References

* Leverrier–Londe–Zémor (2022), *Quantum* **6**, 661.
* Panteleev–Kalachev (2022), *STOC*, 375–388.
* Leverrier–Zémor (2022), *FOCS*.
* Dinur–Hsieh–Lin–Vidick (2023), *STOC*.
* Dinur–Lin–Vidick (2024), *FOCS*, 379–385, DOI: `10.1109/FOCS62516.2024.00043`.
* Wills–Lin–Hsieh (2025), *IEEE Trans. Inf. Theory* **71**(1), 426–458,
  DOI: `10.1109/TIT.2024.3503500`.
* Kalachev–Panteleev (2025), *FOCS*, 1512–1524.
* Bafna–Li–Nguyen (2026), preprint, `arXiv:2609.26735`.
* Chen–Huang–Liu–Tang (2026), preprint, `arXiv:2609.28028`.
* Cohen–Leigh–Reiner–Ta-Shma–Tzalik (2026), preprint, `arXiv:2610.00525`.
* Gay–Jeronimo (2026), preprint, `arXiv:2609.20780`.
-/

public section

noncomputable section

open Filter InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Polylogarithmic-Query Conjecture and Projections -/

/-- An infinite family `(n, rX, rZ, q, Q)` of binary quantum CSS codes over `ZMod 2` is an
*asymptotically-good polylogarithmic-query quantum LTC family* with rate constant `ρ`, relative
distance constant `δ`, polylogarithmic query constant `C`, and degree `d` if `n` is strictly
increasing with `2 ≤ n 0`, `ρ, δ, C > 0`, and for every `m : ℕ`:
1. `ρ * n m ≤ (Q m).logicalQubits` (constant rate),
2. `δ * n m ≤ (Q m).minDist` (linear distance),
3. `q m ≤ C * (Real.log (n m)) ^ d` (polylogarithmic query complexity), and
4. `IsLocallyTestableCSSCode (Q m) (q m) (1 / 4)` ($q_m$-query local testability of both
   $Q_m.\mathrm{codeX}$ and $Q_m.\mathrm{codeZ}$ with soundness $1/4$). -/
def IsAsymptoticallyGoodBinaryQuantumLTC
    (n rX rZ q : ℕ → ℕ)
    (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
    (ρ δ C : ℝ) (d : ℕ) : Prop :=
  StrictMono n ∧ 2 ≤ n 0 ∧ 0 < ρ ∧ 0 < δ ∧ 0 < C ∧
  ∀ m : ℕ,
    ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
    δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) ∧
    (q m : ℝ) ≤ C * (Real.log (n m : ℝ)) ^ d ∧
    IsLocallyTestableCSSCode (Q m) (q m) (1 / 4)

/-- Characterization of `IsAsymptoticallyGoodBinaryQuantumLTC`. -/
@[grind =]
theorem isAsymptoticallyGoodBinaryQuantumLTC_iff
    (n rX rZ q : ℕ → ℕ)
    (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
    (ρ δ C : ℝ) (d : ℕ) :
    IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d ↔
      StrictMono n ∧ 2 ≤ n 0 ∧ 0 < ρ ∧ 0 < δ ∧ 0 < C ∧
      ∀ m : ℕ,
        ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
        δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) ∧
        (q m : ℝ) ≤ C * (Real.log (n m : ℝ)) ^ d ∧
        IsLocallyTestableCSSCode (Q m) (q m) (1 / 4) := by
  exact Iff.rfl

/-- Block lengths of an asymptotically-good polylogarithmic-query quantum LTC family are strictly
increasing. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.strictMono
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) :
    StrictMono n :=
  h.1

/-- The initial block length of an asymptotically-good polylogarithmic-query quantum LTC family is
at least `2`. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.two_le
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) :
    2 ≤ n 0 :=
  h.2.1

/-- The rate constant of an asymptotically-good polylogarithmic-query quantum LTC family is
positive. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.rate_pos
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) :
    0 < ρ :=
  h.2.2.1

/-- The relative distance constant of an asymptotically-good polylogarithmic-query quantum LTC
family is positive. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.dist_pos
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) :
    0 < δ :=
  h.2.2.2.1

/-- The polylogarithmic query-complexity constant of an asymptotically-good polylogarithmic-query
quantum LTC family is positive. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.queryConst_pos
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) :
    0 < C :=
  h.2.2.2.2.1

/-- Every code in an asymptotically-good polylogarithmic-query quantum LTC family satisfies the
linear logical-qubit lower bound `ρ * n m ≤ (Q m).logicalQubits`. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.rate_le
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) (m : ℕ) :
    ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) :=
  (h.2.2.2.2.2 m).1

/-- Every code in an asymptotically-good polylogarithmic-query quantum LTC family satisfies the
linear minimum-distance lower bound `δ * n m ≤ (Q m).minDist`. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.minDist_le
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) (m : ℕ) :
    δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) :=
  (h.2.2.2.2.2 m).2.1

/-- Every code in an asymptotically-good polylogarithmic-query quantum LTC family satisfies the
polylogarithmic query-complexity upper bound `q m ≤ C * (Real.log (n m)) ^ d`. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.query_le
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) (m : ℕ) :
    (q m : ℝ) ≤ C * (Real.log (n m : ℝ)) ^ d :=
  (h.2.2.2.2.2 m).2.2.1

/-- Every code in an asymptotically-good polylogarithmic-query quantum LTC family is `q m`-query
locally testable with soundness `1 / 4`. -/
theorem IsAsymptoticallyGoodBinaryQuantumLTC.isLocallyTestableCSSCode
    {n rX rZ q : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ C : ℝ} {d : ℕ}
    (h : IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d) (m : ℕ) :
    IsLocallyTestableCSSCode (Q m) (q m) (1 / 4) :=
  (h.2.2.2.2.2 m).2.2.2

/-- **Open Conjecture: Existence of Asymptotically-Good Polylogarithmic-Query Binary Quantum
Locally Testable CSS Codes** (polylogarithmic-locality relaxation of the $c^3$-qLTC conjecture):
there exists an infinite family of binary CSS codes $Q_m$ on strictly increasing block lengths
$n_m \ge 2$ with constant rate ($\rho n_m \le k(Q_m)$), linear distance
($\delta n_m \le d(Q_m)$), and polylogarithmic query complexity
($q_m \le C (\log n_m)^d$) such that both $Q_m.\mathrm{codeX}$ and $Q_m.\mathrm{codeZ}$ are
$q_m$-query locally testable with soundness $1/4$.

Known published constructions achieve subsets of these parameters without establishing the full
conjecture: Leverrier–Londe–Zémor (2022, *Quantum* 6, 661) construct hemicubic quantum LTCs
encoding $k = 1$ logical qubit (vanishing rate $1/n$) with $\Theta(\sqrt{n})$ distance,
$O(\log n)$ locality, and $\Omega(1/\log^2 n)$ inverse-polylogarithmic soundness;
Dinur–Lin–Vidick (*FOCS* 2024, 379–385) and Kalachev–Panteleev (*FOCS* 2025, 1512–1524) obtain
constant-rate quantum LTCs with constant locality, constant (or inverse-polylogarithmic)
soundness, and sublinear $O(\sqrt{n})$ distance; Wills–Lin–Hsieh (*IEEE Trans. Inf. Theory*
71(1), 2025, 426–458, Theorem 1.3 and Table 4) establish distance–locality–soundness tradeoffs
(giving $\tilde{\Theta}(\sqrt{n})$ symmetric distance at polylogarithmic locality and
inverse-polylogarithmic soundness with constant rate, while linear distance incurs polynomial
locality or soundness overhead); and Panteleev–Kalachev (2022), Leverrier–Zémor (2022), and
Dinur–Hsieh–Lin–Vidick (2023) construct asymptotically good quantum LDPC codes without constant
or inverse-polylogarithmic local testability soundness. -/
def AsymptoticallyGoodBinaryQuantumLTCConjecture : Prop :=
  ∃ (n rX rZ q : ℕ → ℕ)
    (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
    (ρ δ C : ℝ) (d : ℕ),
    IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d

/-- Characterization of `AsymptoticallyGoodBinaryQuantumLTCConjecture`. -/
theorem asymptoticallyGoodBinaryQuantumLTCConjecture_iff :
    AsymptoticallyGoodBinaryQuantumLTCConjecture ↔
      ∃ (n rX rZ q : ℕ → ℕ)
        (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
        (ρ δ C : ℝ) (d : ℕ),
        IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ C d := by
  exact Iff.rfl

/-- Conditional tail form of `AsymptoticallyGoodBinaryQuantumLTCConjecture`: given a witness to
the conjecture, shifting to a sufficiently large block-length tail additionally ensures
`2 ≤ n m`, `3 ≤ (Q m).minDist`, and `q m < (Q m).minDist - 1` for every `m : ℕ`. -/
theorem exists_asymptoticallyGood_binary_quantumLTC_tail
    (h : AsymptoticallyGoodBinaryQuantumLTCConjecture) :
    ∃ (n rX rZ q : ℕ → ℕ)
      (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
      (ρ δ C : ℝ) (d : ℕ),
      StrictMono n ∧ 0 < ρ ∧ 0 < δ ∧ 0 < C ∧
      ∀ m : ℕ,
        2 ≤ n m ∧
        ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
        δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) ∧
        (q m : ℝ) ≤ C * (Real.log (n m : ℝ)) ^ d ∧
        3 ≤ (Q m).minDist ∧
        q m < (Q m).minDist - 1 ∧
        IsLocallyTestableCSSCode (Q m) (q m) (1 / 4) := by
  obtain ⟨n, rX, rZ, q, Q, ρ, δ, C, d, hfam⟩ :=
    asymptoticallyGoodBinaryQuantumLTCConjecture_iff.mp h
  obtain ⟨hmono, hn0, hρ, hδ, hC, hall⟩ :=
    (isAsymptoticallyGoodBinaryQuantumLTC_iff n rX rZ q Q ρ δ C d).mp hfam
  -- Since `(log x)^d = o(x)` as `x → ∞`, for sufficiently large `x` we have
  -- `C * (log x)^d + 2 < δ * x` and `3 ≤ δ * x`.
  have hlog : (fun x : ℝ ↦ (Real.log x) ^ d) =o[atTop] (fun x : ℝ ↦ x) := by
    have h0 := isLittleO_log_rpow_rpow_atTop (d : ℝ) (show (0 : ℝ) < 1 by norm_num)
    refine h0.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
      rw [Real.rpow_natCast]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
      rw [Real.rpow_one]
  have hbound := hlog.bound (show (0 : ℝ) < δ / (2 * C) by positivity)
  rw [eventually_atTop] at hbound
  obtain ⟨X₀, hX₀⟩ := hbound
  let X₁ : ℝ := max (max X₀ 2) (max (3 / δ) (4 / δ))
  have htend : Tendsto (fun m : ℕ ↦ (n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨M₀, hM₀⟩ := htend (X₁ + 1)
  refine ⟨fun m ↦ n (m + M₀), fun m ↦ rX (m + M₀), fun m ↦ rZ (m + M₀), fun m ↦ q (m + M₀),
    fun m ↦ Q (m + M₀), ρ, δ, C, d,
    fun a b hab ↦ hmono (Nat.add_lt_add_right hab M₀), hρ, hδ, hC, fun m ↦ ?_⟩
  rcases hall (m + M₀) with ⟨hrate, hdist, hq, hltc⟩
  have hnm_ge : 2 ≤ n (m + M₀) := hn0.trans (hmono.monotone (Nat.zero_le _))
  have hnm_real : X₁ + 1 ≤ (n (m + M₀) : ℝ) := hM₀ (m + M₀) (Nat.le_add_left M₀ m)
  have hnm_gt_X0 : X₀ ≤ (n (m + M₀) : ℝ) := by
    have : X₀ ≤ X₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hnm_gt_2 : (2 : ℝ) ≤ (n (m + M₀) : ℝ) := by
    have : (2 : ℝ) ≤ X₁ := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hnm_gt_3d : 3 / δ < (n (m + M₀) : ℝ) := by
    have : 3 / δ ≤ X₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hnm_gt_4d : 4 / δ < (n (m + M₀) : ℝ) := by
    have : 4 / δ ≤ X₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hd3_real : (3 : ℝ) < ((Q (m + M₀)).minDist : ℝ) := by
    have h1 : (3 : ℝ) < δ * (n (m + M₀) : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hnm_gt_3d
    exact h1.trans_le hdist
  have hd3 : 3 ≤ (Q (m + M₀)).minDist := by
    have hlt : (3 : ℕ) < (Q (m + M₀)).minDist := by exact_mod_cast hd3_real
    omega
  have hlog_nonneg : 0 ≤ Real.log (n (m + M₀) : ℝ) :=
    Real.log_nonneg (by linarith)
  have hxb := hX₀ (n (m + M₀) : ℝ) hnm_gt_X0
  rw [Real.norm_of_nonneg (pow_nonneg hlog_nonneg d),
    Real.norm_of_nonneg (by linarith)] at hxb
  have hClog : C * (Real.log (n (m + M₀) : ℝ)) ^ d ≤ (δ / 2) * (n (m + M₀) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hxb hC.le
    have hsimp : C * (δ / (2 * C) * (n (m + M₀) : ℝ)) = (δ / 2) * (n (m + M₀) : ℝ) := by
      field_simp
    rwa [hsimp] at hmul
  have h2_lt : (2 : ℝ) < (δ / 2) * (n (m + M₀) : ℝ) := by
    have h1 : (4 : ℝ) < δ * (n (m + M₀) : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hnm_gt_4d
    linarith
  have hq_real : (q (m + M₀) : ℝ) + 1 < ((Q (m + M₀)).minDist : ℝ) := by linarith
  have hq_lt : q (m + M₀) < (Q (m + M₀)).minDist - 1 := by
    have hq_succ : q (m + M₀) + 1 < (Q (m + M₀)).minDist := by exact_mod_cast hq_real
    omega
  exact ⟨hnm_ge, hrate, hdist, hq, hd3, hq_lt, hltc⟩

/-! ### 2. Constant-Query ($c^3$-qLTC) Conjecture and Relaxation -/

/-- An infinite family `(n, rX, rZ, Q)` of binary quantum CSS codes over `ZMod 2` is an
*asymptotically-good constant-query quantum LTC family* with query budget `q`, rate constant `ρ`,
and relative distance constant `δ` if `n` is strictly increasing with `2 ≤ n 0`, `ρ, δ > 0`, and
for every `m : ℕ`:
1. `ρ * n m ≤ (Q m).logicalQubits` (constant rate),
2. `δ * n m ≤ (Q m).minDist` (linear distance), and
3. `IsLocallyTestableCSSCode (Q m) q (1 / 4)` ($q$-query local testability of both
   $Q_m.\mathrm{codeX}$ and $Q_m.\mathrm{codeZ}$ with soundness $1/4$). -/
def IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC
    (n rX rZ : ℕ → ℕ) (q : ℕ)
    (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
    (ρ δ : ℝ) : Prop :=
  StrictMono n ∧ 2 ≤ n 0 ∧ 0 < ρ ∧ 0 < δ ∧
  ∀ m : ℕ,
    ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
    δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) ∧
    IsLocallyTestableCSSCode (Q m) q (1 / 4)

/-- Characterization of `IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC`. -/
@[grind =]
theorem isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_iff
    (n rX rZ : ℕ → ℕ) (q : ℕ)
    (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
    (ρ δ : ℝ) :
    IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ ↔
      StrictMono n ∧ 2 ≤ n 0 ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ m : ℕ,
        ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
        δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) ∧
        IsLocallyTestableCSSCode (Q m) q (1 / 4) := by
  exact Iff.rfl

/-- Block lengths of an asymptotically-good constant-query quantum LTC family are strictly
increasing. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.strictMono
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) :
    StrictMono n :=
  h.1

/-- The initial block length of an asymptotically-good constant-query quantum LTC family is at
least `2`. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.two_le
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) :
    2 ≤ n 0 :=
  h.2.1

/-- The rate constant of an asymptotically-good constant-query quantum LTC family is positive. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.rate_pos
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) :
    0 < ρ :=
  h.2.2.1

/-- The relative distance constant of an asymptotically-good constant-query quantum LTC family is
positive. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.dist_pos
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) :
    0 < δ :=
  h.2.2.2.1

/-- Every code in an asymptotically-good constant-query quantum LTC family satisfies the linear
logical-qubit lower bound `ρ * n m ≤ (Q m).logicalQubits`. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.rate_le
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) (m : ℕ) :
    ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) :=
  (h.2.2.2.2 m).1

/-- Every code in an asymptotically-good constant-query quantum LTC family satisfies the linear
minimum-distance lower bound `δ * n m ≤ (Q m).minDist`. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.minDist_le
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) (m : ℕ) :
    δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) :=
  (h.2.2.2.2 m).2.1

/-- Every code in an asymptotically-good constant-query quantum LTC family is `q`-query locally
testable with soundness `1 / 4`. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.isLocallyTestableCSSCode
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) (m : ℕ) :
    IsLocallyTestableCSSCode (Q m) q (1 / 4) :=
  (h.2.2.2.2 m).2.2

/-- Every asymptotically-good constant-query quantum LTC family relaxes to a degree-`0`
asymptotically-good polylogarithmic-query quantum LTC family with query constant `max (q : ℝ) 1`. -/
theorem IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC.to_polylog
    {n rX rZ : ℕ → ℕ} {q : ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ}
    (h : IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ) :
    IsAsymptoticallyGoodBinaryQuantumLTC n rX rZ (fun _ ↦ q) Q ρ δ (max (q : ℝ) 1) 0 := by
  rw [isAsymptoticallyGoodBinaryQuantumLTC_iff]
  refine ⟨h.strictMono, h.two_le, h.rate_pos, h.dist_pos,
    lt_of_lt_of_le zero_lt_one (le_max_right (q : ℝ) 1), fun m ↦ ?_⟩
  refine ⟨h.rate_le m, h.minDist_le m, ?_, h.isLocallyTestableCSSCode m⟩
  rw [pow_zero, mul_one]
  exact le_max_left (q : ℝ) 1

/-- **Open Conjecture: Existence of Asymptotically-Good Constant-Query Binary Quantum Locally
Testable CSS Codes** (the $c^3$-qLTC conjecture): there exists an infinite family of binary CSS
codes $Q_m$ on strictly increasing block lengths $n_m \ge 2$ with constant rate
($\rho n_m \le k(Q_m)$), linear distance ($\delta n_m \le d(Q_m)$), and fixed query budget
$q \in \mathbb{N}$ such that both $Q_m.\mathrm{codeX}$ and $Q_m.\mathrm{codeZ}$ are $q$-query
locally testable with soundness $1/4$. -/
def ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture : Prop :=
  ∃ (n rX rZ : ℕ → ℕ) (q : ℕ)
    (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
    (ρ δ : ℝ),
    IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ

/-- Characterization of `ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`. -/
theorem constantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture_iff :
    ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture ↔
      ∃ (n rX rZ : ℕ → ℕ) (q : ℕ)
        (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
        (ρ δ : ℝ),
        IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ q Q ρ δ := by
  exact Iff.rfl

/-- The constant-query ($c^3$-qLTC) conjecture implies its polylogarithmic-query relaxation. -/
theorem ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture.to_polylog
    (h : ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture) :
    AsymptoticallyGoodBinaryQuantumLTCConjecture := by
  obtain ⟨n, rX, rZ, q, Q, ρ, δ, hfam⟩ :=
    constantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture_iff.mp h
  exact asymptoticallyGoodBinaryQuantumLTCConjecture_iff.mpr
    ⟨n, rX, rZ, fun _ ↦ q, Q, ρ, δ, max (q : ℝ) 1, 0, hfam.to_polylog⟩

/-- Conditional tail form of `ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`: given
a witness to the conjecture, shifting to a sufficiently large block-length tail additionally
ensures `2 ≤ n m`, `3 ≤ (Q m).minDist`, and `q < (Q m).minDist - 1` for every `m : ℕ`. -/
theorem exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail
    (h : ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture) :
    ∃ (n rX rZ : ℕ → ℕ) (q : ℕ)
      (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m)))
      (ρ δ : ℝ),
      StrictMono n ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ m : ℕ,
        2 ≤ n m ∧
        ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
        δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) ∧
        3 ≤ (Q m).minDist ∧
        q < (Q m).minDist - 1 ∧
        IsLocallyTestableCSSCode (Q m) q (1 / 4) := by
  obtain ⟨n, rX, rZ, q, Q, ρ, δ, hfam⟩ :=
    constantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture_iff.mp h
  have hmono : StrictMono n := hfam.strictMono
  have hn0 : 2 ≤ n 0 := hfam.two_le
  have hρ : 0 < ρ := hfam.rate_pos
  have hδ : 0 < δ := hfam.dist_pos
  let X₁ : ℝ := max (3 / δ) (((q : ℝ) + 2) / δ)
  have htend : Tendsto (fun m : ℕ ↦ (n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨M₀, hM₀⟩ := htend (X₁ + 1)
  refine ⟨fun m ↦ n (m + M₀), fun m ↦ rX (m + M₀), fun m ↦ rZ (m + M₀), q,
    fun m ↦ Q (m + M₀), ρ, δ,
    fun a b hab ↦ hmono (Nat.add_lt_add_right hab M₀), hρ, hδ, fun m ↦ ?_⟩
  have hrate := hfam.rate_le (m + M₀)
  have hdist := hfam.minDist_le (m + M₀)
  have hltc := hfam.isLocallyTestableCSSCode (m + M₀)
  have hnm_ge : 2 ≤ n (m + M₀) := hn0.trans (hmono.monotone (Nat.zero_le _))
  have hnm_real : X₁ + 1 ≤ (n (m + M₀) : ℝ) := hM₀ (m + M₀) (Nat.le_add_left M₀ m)
  have hnm_gt_3d : 3 / δ < (n (m + M₀) : ℝ) := by
    have : 3 / δ ≤ X₁ := le_max_left _ _
    linarith
  have hnm_gt_qd : ((q : ℝ) + 2) / δ < (n (m + M₀) : ℝ) := by
    have : ((q : ℝ) + 2) / δ ≤ X₁ := le_max_right _ _
    linarith
  have hd3_real : (3 : ℝ) < ((Q (m + M₀)).minDist : ℝ) := by
    have h1 : (3 : ℝ) < δ * (n (m + M₀) : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hnm_gt_3d
    exact h1.trans_le hdist
  have hd3 : 3 ≤ (Q (m + M₀)).minDist := by
    have hlt : (3 : ℕ) < (Q (m + M₀)).minDist := by exact_mod_cast hd3_real
    omega
  have hq_real : (q : ℝ) + 2 < ((Q (m + M₀)).minDist : ℝ) := by
    have h1 : (q : ℝ) + 2 < δ * (n (m + M₀) : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hnm_gt_qd
    exact h1.trans_le hdist
  have hq_lt : q < (Q (m + M₀)).minDist - 1 := by
    have hq_succ : q + 2 < (Q (m + M₀)).minDist := by exact_mod_cast hq_real
    omega
  exact ⟨hnm_ge, hrate, hdist, hd3, hq_lt, hltc⟩

/-! ### 3. Concrete Witnesses and Sharpness Obstructions Under Standard Lean Axioms -/

/-- Base-case witness proved strictly under standard Lean axioms: the Steane
$\llbracket 7, 1, 3 \rrbracket$ binary CSS code is a non-degenerate $4$-query locally testable
quantum CSS code with proper check code $Q.\mathrm{codeX} \ne \top$, logical dimension $1$, and
minimum distance $3$. -/
theorem exists_binary_quantumLTC_minDist_three :
    ∃ Q : TauCeti.CSSCode (ZMod 2) (Fin 7) (Fin 3) (Fin 3),
      Q.codeX ≠ ⊤ ∧ Q.logicalQubits = 1 ∧ Q.minDist = 3 ∧
      IsLocallyTestableCSSCode Q 4 (1 / 4) :=
  ⟨steaneTauCetiCSSCode, steaneTauCetiCSSCode_codeX_ne_top, logicalQubits_steaneTauCetiCSSCode,
    minDist_steaneTauCetiCSSCode, isLocallyTestableCSSCode_steaneTauCetiCSSCode⟩

-- Single-block parameter witness for the polylogarithmic-query inequalities on the Steane
-- `⟦7, 1, 3⟧` binary CSS code (`n = 7, rX = 3, rZ = 3, q = 4, ρ = 1/7, δ = 3/7, C = 8, d = 1`).
example :
    ∃ (n rX rZ q : ℕ) (Q : TauCeti.CSSCode (ZMod 2) (Fin n) (Fin rX) (Fin rZ))
      (ρ δ C : ℝ) (d : ℕ),
      2 ≤ n ∧ 0 < ρ ∧ 0 < δ ∧ 0 < C ∧ 0 < d ∧
      Q.codeX ≠ ⊤ ∧ Q.codeZ ≠ ⊤ ∧
      ρ * (n : ℝ) ≤ (Q.logicalQubits : ℝ) ∧
      δ * (n : ℝ) ≤ (Q.minDist : ℝ) ∧
      (q : ℝ) ≤ C * (Real.log (n : ℝ)) ^ d ∧
      IsLocallyTestableCSSCode Q q (1 / 4) := by
  have hexp : Real.exp (1 / 2 : ℝ) < 7 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 1 / (1 - (1 / 2 : ℝ)) :=
      Real.exp_bound_div_one_sub_of_interval' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) / (1 - (1 / 2 : ℝ)) < 7 := by norm_num
    exact h1.trans h2
  have hlog : (1 / 2 : ℝ) < Real.log 7 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 7)).mpr hexp
  have hq : ((4 : ℕ) : ℝ) ≤ (8 : ℝ) * (Real.log ((7 : ℕ) : ℝ)) ^ 1 := by
    rw [pow_one]
    simp only [Nat.cast_ofNat]
    linarith
  have hrate : (1 / 7 : ℝ) * ((7 : ℕ) : ℝ) ≤ (steaneTauCetiCSSCode.logicalQubits : ℝ) := by
    rw [logicalQubits_steaneTauCetiCSSCode]
    norm_num
  have hdist : (3 / 7 : ℝ) * ((7 : ℕ) : ℝ) ≤ (steaneTauCetiCSSCode.minDist : ℝ) := by
    rw [minDist_steaneTauCetiCSSCode]
    norm_num
  have hcodeZ : steaneTauCetiCSSCode.codeZ ≠ ⊤ := by
    rw [← steaneTauCetiCSSCode_codeX_eq_codeZ]
    exact steaneTauCetiCSSCode_codeX_ne_top
  exact ⟨7, 3, 3, 4, steaneTauCetiCSSCode, 1 / 7, 3 / 7, 8, 1,
    by decide, by norm_num, by norm_num, by norm_num, Nat.zero_lt_one,
    steaneTauCetiCSSCode_codeX_ne_top, hcodeZ, hrate, hdist, hq,
    isLocallyTestableCSSCode_steaneTauCetiCSSCode⟩

-- Single-block parameter witness for the constant-query inequalities on the Steane
-- `⟦7, 1, 3⟧` binary CSS code (`n = 7, q = 4, ρ = 1/7, δ = 3/7`).
example :
    ∃ (n rX rZ q : ℕ) (Q : TauCeti.CSSCode (ZMod 2) (Fin n) (Fin rX) (Fin rZ))
      (ρ δ : ℝ),
      2 ≤ n ∧ 0 < ρ ∧ 0 < δ ∧
      Q.codeX ≠ ⊤ ∧ Q.codeZ ≠ ⊤ ∧
      ρ * (n : ℝ) ≤ (Q.logicalQubits : ℝ) ∧
      δ * (n : ℝ) ≤ (Q.minDist : ℝ) ∧
      IsLocallyTestableCSSCode Q q (1 / 4) := by
  have hrate : (1 / 7 : ℝ) * ((7 : ℕ) : ℝ) ≤ (steaneTauCetiCSSCode.logicalQubits : ℝ) := by
    rw [logicalQubits_steaneTauCetiCSSCode]
    norm_num
  have hdist : (3 / 7 : ℝ) * ((7 : ℕ) : ℝ) ≤ (steaneTauCetiCSSCode.minDist : ℝ) := by
    rw [minDist_steaneTauCetiCSSCode]
    norm_num
  have hcodeZ : steaneTauCetiCSSCode.codeZ ≠ ⊤ := by
    rw [← steaneTauCetiCSSCode_codeX_eq_codeZ]
    exact steaneTauCetiCSSCode_codeX_ne_top
  exact ⟨7, 3, 3, 4, steaneTauCetiCSSCode, 1 / 7, 3 / 7,
    by decide, by norm_num, by norm_num,
    steaneTauCetiCSSCode_codeX_ne_top, hcodeZ, hrate, hdist,
    isLocallyTestableCSSCode_steaneTauCetiCSSCode⟩

/-- Helper bridge: every `TauCeti.CSSCode` over `ZMod 2` with positive logical dimension satisfies
the CSS quantum Singleton bound `Q.logicalQubits + 2 * Q.minDist ≤ n + 2`. -/
private theorem logicalQubits_add_two_mul_minDist_le
    {n rX rZ : ℕ} (Q : TauCeti.CSSCode (ZMod 2) (Fin n) (Fin rX) (Fin rZ))
    (hpos : 0 < Q.logicalQubits) :
    Q.logicalQubits + 2 * Q.minDist ≤ n + 2 := by
  let Q' : CSSCode (ZMod 2) (Fin rX) (Fin rZ) (Fin n) :=
    { hX := Q.checkX
      hZ := Q.checkZ
      comm := Q.comm }
  have hdim : Q'.logicalDim = Q.logicalQubits := by
    rw [CSSCode.logicalDim_eq_card_sub_rank, TauCeti.CSSCode.logicalQubits_def]
  have hpos' : 0 < Q'.logicalDim := hdim ▸ hpos
  have hdist : Q'.minDistance = Q.minDist := by
    have hX_le : Q'.minDistance ≤ Q.distX := by
      obtain ⟨x, hxC, hxS, hwt⟩ := Q.exists_logicalX_hammingNorm_eq_distX hpos
      rw [← hwt]
      exact Q'.minDistance_le (Or.inl ⟨hxC, hxS⟩)
    have hZ_le : Q'.minDistance ≤ Q.distZ := by
      obtain ⟨z, hzC, hzS, hwt⟩ := Q.exists_logicalZ_hammingNorm_eq_distZ hpos
      rw [← hwt]
      exact Q'.minDistance_le (Or.inr ⟨hzC, hzS⟩)
    have hle : Q'.minDistance ≤ Q.minDist := le_min hX_le hZ_le
    have hge : Q.minDist ≤ Q'.minDistance := by
      obtain ⟨v, hv, hwt⟩ := Q'.exists_hammingNorm_eq_minDistance hpos'
      rw [← hwt]
      rcases hv with ⟨hvZ, hvX⟩ | ⟨hvX, hvZ⟩
      · exact Q.minDist_le_of_distX (Q.distX_le hvZ hvX)
      · exact Q.minDist_le_of_distZ (Q.distZ_le hvX hvZ)
    exact le_antisymm hle hge
  have hsb := Q'.quantumSingletonBound hpos'
  rw [hdim, hdist, Fintype.card_fin] at hsb
  exact hsb

/-- Rate-distance sharpness obstruction proved strictly under standard Lean axioms: by the CSS
quantum Singleton bound, no infinite family of binary CSS codes on strictly increasing block lengths
can achieve constant rate $\rho > 0$ and linear relative distance $\delta > 0$ with
$\rho + 2\delta > 1$. -/
theorem not_exists_asymptoticallyGood_binary_quantumLTC_of_add_two_mul_gt_one
    {ρ δ : ℝ} (hρ : 0 < ρ) (hsum : 1 < ρ + 2 * δ) :
    ¬ ∃ (n rX rZ : ℕ → ℕ)
        (Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))),
        StrictMono n ∧
        ∀ m : ℕ,
          ρ * (n m : ℝ) ≤ ((Q m).logicalQubits : ℝ) ∧
          δ * (n m : ℝ) ≤ ((Q m).minDist : ℝ) := by
  rintro ⟨n, rX, rZ, Q, hmono, hall⟩
  have hdiff : 0 < ρ + 2 * δ - 1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (ρ + 2 * δ - 1))
  let m' : ℕ := max m 1
  have hm'_pos : 1 ≤ m' := le_max_right m 1
  have hm'_gt : 2 / (ρ + 2 * δ - 1) < (m' : ℝ) :=
    lt_of_lt_of_le hm (Nat.cast_le.mpr (le_max_left m 1))
  have hn_ge : m' ≤ n m' := hmono.id_le m'
  have hn_pos : (0 : ℝ) < (n m' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (hm'_pos.trans hn_ge))
  rcases hall m' with ⟨hrate, hdist⟩
  have hlog_pos : 0 < (Q m').logicalQubits := by
    have hreal : (0 : ℝ) < ((Q m').logicalQubits : ℝ) := (mul_pos hρ hn_pos).trans_le hrate
    exact Nat.cast_pos.mp hreal
  have hsb := logicalQubits_add_two_mul_minDist_le (Q m') hlog_pos
  have hsb_real : ((Q m').logicalQubits : ℝ) + 2 * ((Q m').minDist : ℝ) ≤ (n m' : ℝ) + 2 := by
    exact_mod_cast hsb
  have hcomb : (ρ + 2 * δ) * (n m' : ℝ) ≤ (n m' : ℝ) + 2 := by linarith
  have hcontra : (ρ + 2 * δ - 1) * (n m' : ℝ) ≤ 2 := by linarith
  have hn_real : 2 / (ρ + 2 * δ - 1) < (n m' : ℝ) :=
    lt_of_lt_of_le hm'_gt (Nat.cast_le.mpr hn_ge)
  have hgt : (2 : ℝ) < (ρ + 2 * δ - 1) * (n m' : ℝ) := by
    rwa [div_lt_iff₀ hdiff, mul_comm] at hn_real
  linarith

/-- Query-complexity sharpness obstruction proved strictly under standard Lean axioms: no binary
CSS code with proper check code `Q.codeX ≠ ⊤` is $0$-query locally testable for any positive
soundness $\rho > 0$. -/
theorem not_isLocallyTestableCSSCode_zero_of_codeX_ne_top
    {n rX rZ : ℕ} (Q : TauCeti.CSSCode (ZMod 2) (Fin n) (Fin rX) (Fin rZ))
    (hne : Q.codeX ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IsLocallyTestableCSSCode Q 0 ρ := by
  intro h
  rw [isLocallyTestableCSSCode_iff, isLocallyTestableCode_iff] at h
  rcases h with ⟨⟨T, hcomp, hsound⟩, _⟩
  have hex : ∃ w : Fin n → ZMod 2, w ∉ Q.codeX := by
    by_contra! hall
    apply hne
    rw [eq_top_iff]
    intro w _
    exact hall w
  obtain ⟨w, hw⟩ := hex
  have h0_mem : (0 : Fin n → ZMod 2) ∈ (Q.codeX : Set (Fin n → ZMod 2)) := Submodule.zero_mem _
  have hacc0 : T.acceptProb 0 = 1 := hcomp 0 h0_mem
  have hacc_w : T.acceptProb w = 1 := by
    rw [LocalTester.acceptProb_eq_one_iff] at hacc0 ⊢
    intro R hR
    have h0 := hacc0 R hR
    have hcomp_eq : w ∘ R.queries = (0 : Fin n → ZMod 2) ∘ R.queries := by
      ext j
      exact Fin.elim0 j
    rw [LocalQueryRule.accepts_apply, hcomp_eq, ← LocalQueryRule.accepts_apply]
    exact h0
  have hrej_w : T.rejectProb w = 0 := by
    rw [T.rejectProb_eq_one_sub_acceptProb, hacc_w, sub_self]
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hzero : n = 0 := Nat.le_zero.mp hn0
    subst hzero
    have hw0 : w = 0 := Subsingleton.elim w 0
    exact hw (hw0 ▸ Submodule.zero_mem _)
  have hdist_pos : 0 < TauCeti.hammingDistInf w (Q.codeX : Set (Fin n → ZMod 2)) := by
    have hne_set : ((hammingDist w) '' (Q.codeX : Set (Fin n → ZMod 2))).Nonempty :=
      ⟨hammingDist w 0, ⟨0, h0_mem, rfl⟩⟩
    obtain ⟨c, hc, hEq⟩ := Nat.sInf_mem hne_set
    rw [TauCeti.hammingDistInf_def, ← hEq]
    have hne_cw : w ≠ c := fun h ↦ hw (h ▸ hc)
    exact hammingDist_pos.mpr hne_cw
  have hs := hsound w hw
  rw [hrej_w, Fintype.card_fin] at hs
  have hpos_lhs : (0 : ℝ) <
      ρ * (TauCeti.hammingDistInf w (Q.codeX : Set (Fin n → ZMod 2)) : ℝ) / (n : ℝ) := by
    have hd : (0 : ℝ) < (TauCeti.hammingDistInf w (Q.codeX : Set (Fin n → ZMod 2)) : ℝ) :=
      Nat.cast_pos.mpr hdist_pos
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    positivity
  linarith

/-- Query-complexity sharpness obstruction for constant-query families proved strictly under
standard Lean axioms: no `0`-query constant-query asymptotically-good binary quantum LTC family can
contain any code `Q m` with proper check code `(Q m).codeX ≠ ⊤`. -/
theorem not_isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_zero_of_codeX_ne_top
    {n rX rZ : ℕ → ℕ}
    {Q : ∀ m, TauCeti.CSSCode (ZMod 2) (Fin (n m)) (Fin (rX m)) (Fin (rZ m))}
    {ρ δ : ℝ} {m : ℕ} (hne : (Q m).codeX ≠ ⊤) :
    ¬ IsConstantQueryAsymptoticallyGoodBinaryQuantumLTC n rX rZ 0 Q ρ δ :=
  fun h ↦ not_isLocallyTestableCSSCode_zero_of_codeX_ne_top (Q m) hne
    (show (0 : ℝ) < 1 / 4 by norm_num) (h.isLocallyTestableCSSCode m)

end PaperLib.InformationTheory
