module

public import PaperLib.NumberTheory.LegendreSymbol.LegendreMoments
public import Mathlib.RingTheory.Polynomial.Dickson
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

import PaperLib.NumberTheory.ModularForms.Gamma0EichlerSelberg
import PaperLib.NumberTheory.ModularForms.LegendreTraceSums
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Independence

/-!
# Hecke Traces at Levels 4 and 8 via Legendre Frobenius Traces

This module constructs the trivial-nebentypus cusp-form Hecke operator `CuspForm.heckeTCuspGamma0`
on $S_k(\Gamma_0(N))$, defines the Frechette--Ono--Papanikolas (FOP) trace polynomial
`Polynomial.fopTracePoly` as the second-kind Dickson polynomial `Polynomial.dickson 2 p (k - 2)`
together with its recurrence and explicit binomial sum expansion, proves unconditionally under
standard Lean axioms
that $S_4(\Gamma_0(4)) = 0$, $S_2(\Gamma_0(4)) = 0$, and $S_k(\Gamma_0(4)) = 0$ for every odd
weight $k$, proves the canonical FOP (2004) trace formulas at levels $4$ and $8$ in terms of the
Legendre elliptic Frobenius trace `FiniteField.legendreTrace` under standard Lean axioms, proves the
weight-$4$, level-$4$ trace formula unconditionally under standard Lean axioms for every odd prime
$p$, and gives
explicit sharpness counterexamples for the hypotheses $k \ge 4$, $p \neq 2$, $k$ even, and the
$\Gamma_0(8)$ upper summation limit $p - 2$.

## Main declarations

- `CuspForm.heckeTCuspGamma0`, `CuspForm.heckeTCuspGamma0_def`, `CuspForm.heckeTCuspGamma0_apply`,
  `CuspForm.heckeTCuspGamma0_eq_zero_of_subsingleton`,
  `CuspForm.trace_heckeTCuspGamma0_eq_zero_of_subsingleton`,
  `CuspForm.trace_heckeTCuspGamma0_eq_trace_charSpace`: trivial-nebentypus cusp-form Hecke
  operator $T_p$ on $S_k(\Gamma_0(N))$ obtained by conjugating the $\Gamma_0(N)$ composite Hecke
  ring action via `TauCeti.cuspFormCharSpaceOneEquiv`, with vanishing and trace invariance APIs.
- `Polynomial.fopTracePoly`, `Polynomial.fopTracePoly_def`, `Polynomial.fopTracePoly_two`,
  `Polynomial.fopTracePoly_three`, `Polynomial.fopTracePoly_four`, `Polynomial.fopTracePoly_five`,
  `Polynomial.fopTracePoly_six`, `Polynomial.fopTracePoly_add_two`,
  `Polynomial.fopTracePoly_eq_sum`: FOP trace polynomial $P_k(X, p) = D_{k - 2}(X, p)$ of the
  second kind, low-weight values, two-step recurrence, and explicit binomial sum formula.
- `ModularForm.sturmLength_gamma0_four_weight_four`,
  `ModularForm.finrank_gamma0_four_weight_four_le_three`,
  `CuspForm.subsingleton_gamma0_four_weight_four`,
  `CuspForm.subsingleton_gamma0_four_weight_two`, `CuspForm.subsingleton_gamma0_four_of_odd`:
  standard Lean axioms Sturm bound at level $4$, weight $4$, and vanishing of $S_4(\Gamma_0(4))$,
  $S_2(\Gamma_0(4))$, and $S_k(\Gamma_0(4))$ for odd $k$.
- `CuspForm.fop_trace_heckeTCusp_gamma0_four`, `CuspForm.fop_trace_heckeTCusp_gamma0_eight`:
  the Frechette--Ono--Papanikolas (2004) trace formulas (proved under standard Lean axioms) for
  $T_p$ on $S_k(\Gamma_0(4))$ and $S_k(\Gamma_0(8))$ ($p \neq 2$, $k \ge 4$ even) in terms of
  `FiniteField.legendreTrace`.
- `CuspForm.fop_trace_heckeTCusp_gamma0_four_zmod`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_eq_binom_sum`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_weight_six`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_weight_six_three`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_weight_six_five`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_eight_eq_binom_sum`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_eight_weight_four`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_eight_weight_four_three`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_eight_weight_four_five`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_eight_five_ne_upper_p_sub_one`: unconditional
  reindexed, binomial-expanded, low-weight, and boundary-sharpness corollaries.
- `CuspForm.fop_trace_heckeTCusp_gamma0_four_weight_four`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_weight_two_five_ne`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_two_ne`,
  `CuspForm.fop_trace_heckeTCusp_gamma0_four_weight_five_five_ne`,
  `CuspForm.fop_gamma0_eight_sum_p_sub_one_ne_p_sub_two`: standard Lean axioms unconditional proof
  of the
  weight-$4$, level-$4$ trace identity for every odd prime $p$ and sharpness witnesses (under
  standard Lean axioms)
  for all hypotheses and summation limits.
-/

public section

open scoped MatrixGroups Polynomial

/-! ### 1. Trivial-Nebentypus Cusp-Form Hecke Operator on `Γ₀(N)` -/

namespace CuspForm

/-- The Hecke operator $T_p$ on trivial-nebentypus cusp forms $S_k(\Gamma_0(N))$ for $N \ge 1$,
$k \in \mathbb{Z}$, and $p \in \mathbb{N}$, obtained by conjugating the $\Gamma_0(N)$ composite
Hecke ring action on `TauCeti.cuspFormCharSpace k 1` via `TauCeti.cuspFormCharSpaceOneEquiv N k`.
-/
noncomputable def heckeTCuspGamma0 (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ) :
    CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k →ₗ[ℂ]
      CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k :=
  (TauCeti.cuspFormCharSpaceOneEquiv N k).conj
    (HeckeRing.GL2.heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
      (HeckeRing.GL2.heckeTCompositeGamma0 N p))

/-- Definitional expansion of `CuspForm.heckeTCuspGamma0`. -/
theorem heckeTCuspGamma0_def (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ) :
    heckeTCuspGamma0 N k p =
      (TauCeti.cuspFormCharSpaceOneEquiv N k).conj
        (HeckeRing.GL2.heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
          (HeckeRing.GL2.heckeTCompositeGamma0 N p)) := by
  rw [heckeTCuspGamma0]

/-- Evaluation of `CuspForm.heckeTCuspGamma0` via `TauCeti.cuspFormCharSpaceOneEquiv`. -/
@[simp, grind =]
theorem heckeTCuspGamma0_apply (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    heckeTCuspGamma0 N k p f =
      TauCeti.cuspFormCharSpaceOneEquiv N k
        (HeckeRing.GL2.heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
          (HeckeRing.GL2.heckeTCompositeGamma0 N p)
          ((TauCeti.cuspFormCharSpaceOneEquiv N k).symm f)) := by
  rw [heckeTCuspGamma0_def, LinearEquiv.conj_apply_apply]

/-- When $S_k(\Gamma_0(N))$ is a subsingleton, `CuspForm.heckeTCuspGamma0 N k p` vanishes. -/
theorem heckeTCuspGamma0_eq_zero_of_subsingleton (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ)
    [Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)] :
    heckeTCuspGamma0 N k p = 0 :=
  Subsingleton.elim _ _

/-- When $S_k(\Gamma_0(N))$ is a subsingleton, `LinearMap.trace ℂ _ (heckeTCuspGamma0 N k p)`
equals `0`. -/
theorem trace_heckeTCuspGamma0_eq_zero_of_subsingleton (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ)
    [Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)] :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 N k p) = 0 := by
  rw [heckeTCuspGamma0_eq_zero_of_subsingleton, map_zero]

/-- Invariance of the Hecke trace under conjugation by `TauCeti.cuspFormCharSpaceOneEquiv`. -/
theorem trace_heckeTCuspGamma0_eq_trace_charSpace (N : ℕ) [NeZero N] (k : ℤ) (p : ℕ) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 N k p) =
      LinearMap.trace ℂ _
        (HeckeRing.GL2.heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
          (HeckeRing.GL2.heckeTCompositeGamma0 N p)) := by
  rw [heckeTCuspGamma0_def, LinearMap.trace_conj']

end CuspForm

/-! ### 2. Frechette–Ono–Papanikolas Trace Polynomials -/

namespace Polynomial

/-- The Frechette--Ono--Papanikolas trace polynomial $P_k(X, p) \in R[X]$ of weight $k \ge 2$
and parameter $p \in R$, realized as the second-kind Dickson polynomial
`Polynomial.dickson 2 p (k - 2)`. -/
noncomputable def fopTracePoly {R : Type*} [CommRing R] (k : ℕ) (p : R) : R[X] :=
  dickson 2 p (k - 2)

/-- Definitional expansion of `Polynomial.fopTracePoly`. -/
theorem fopTracePoly_def {R : Type*} [CommRing R] (k : ℕ) (p : R) :
    fopTracePoly k p = dickson 2 p (k - 2) := by
  rw [fopTracePoly]

/-- Weight-$2$ evaluation: `Polynomial.fopTracePoly 2 p = 1`. -/
@[simp, grind =]
theorem fopTracePoly_two {R : Type*} [CommRing R] (p : R) : fopTracePoly 2 p = 1 := by
  rw [fopTracePoly_def, Nat.sub_self, dickson_zero]
  norm_num

/-- Weight-$3$ evaluation: `Polynomial.fopTracePoly 3 p = X`. -/
@[simp, grind =]
theorem fopTracePoly_three {R : Type*} [CommRing R] (p : R) : fopTracePoly 3 p = X := by
  rw [fopTracePoly_def, show (3 - 2 : ℕ) = 1 by decide, dickson_one]

/-- Weight-$4$ evaluation: `Polynomial.fopTracePoly 4 p = X ^ 2 - C p`. -/
theorem fopTracePoly_four {R : Type*} [CommRing R] (p : R) :
    fopTracePoly 4 p = X ^ 2 - C p := by
  rw [fopTracePoly_def, show (4 - 2 : ℕ) = 2 by decide, dickson_two]
  norm_num

/-- Weight-$5$ evaluation: `Polynomial.fopTracePoly 5 p = X ^ 3 - 2 * C p * X`. -/
theorem fopTracePoly_five {R : Type*} [CommRing R] (p : R) :
    fopTracePoly 5 p = X ^ 3 - 2 * C p * X := by
  rw [fopTracePoly_def, show (5 - 2 : ℕ) = 3 by decide, dickson_add_two, dickson_two,
    dickson_one]
  norm_num
  ring

/-- Weight-$6$ evaluation:
`Polynomial.fopTracePoly 6 p = X ^ 4 - 3 * C p * X ^ 2 + C (p ^ 2)`. -/
theorem fopTracePoly_six {R : Type*} [CommRing R] (p : R) :
    fopTracePoly 6 p = X ^ 4 - 3 * C p * X ^ 2 + C (p ^ 2) := by
  rw [fopTracePoly_def, show (6 - 2 : ℕ) = 4 by decide, dickson_add_two, dickson_add_two,
    dickson_two, dickson_one, map_pow]
  norm_num
  ring

/-- Three-term recurrence for `Polynomial.fopTracePoly` at weights `k ≥ 2`. -/
theorem fopTracePoly_add_two {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (p : R) :
    fopTracePoly (k + 2) p = X * fopTracePoly (k + 1) p - C p * fopTracePoly k p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [fopTracePoly_def, fopTracePoly_def, fopTracePoly_def,
    show 2 + n + 2 - 2 = n + 2 by omega, show 2 + n + 1 - 2 = n + 1 by omega,
    show 2 + n - 2 = n by omega, dickson_add_two]

private lemma dickson_two_eq_sum {R : Type*} [CommRing R] (p : R) (n : ℕ) :
    dickson 2 p n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((-1 : R) ^ j * (Nat.choose (n - j) j : R) * p ^ j) * X ^ (n - 2 * j) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [dickson_zero]
    simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, map_one, one_mul]
    norm_num
  | one =>
    rw [dickson_one]
    rw [show (1 / 2 : ℕ) = 0 by decide]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, map_one, one_mul, mul_zero, pow_one]
  | more n ih0 ih1 =>
    rw [dickson_add_two, ih1, ih0, Finset.mul_sum, Finset.mul_sum]
    have hdiv : (n + 2) / 2 = n / 2 + 1 := Nat.add_div_right n zero_lt_two
    have hle : (n + 1) / 2 + 1 ≤ n / 2 + 1 + 1 := by omega
    let g₁ : ℕ → R[X] := fun j ↦
      C ((-1 : R) ^ j * (Nat.choose (n + 1 - j) j : R) * p ^ j) * X ^ (n + 2 - 2 * j)
    have hfst :
        ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          X * (C ((-1 : R) ^ j * (Nat.choose (n + 1 - j) j : R) * p ^ j) * X ^ (n + 1 - 2 * j)) =
          ∑ j ∈ Finset.range (n / 2 + 1 + 1), g₁ j := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hle) ?_ ?_
      · intro j hj
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        have hlt : n + 1 - j < j := by omega
        simp [g₁, Nat.choose_eq_zero_of_lt hlt]
      · intro j hj
        rw [Finset.mem_range] at hj
        have hexp : n + 1 - 2 * j + 1 = n + 2 - 2 * j := by omega
        dsimp [g₁]
        rw [mul_left_comm, ← pow_succ', hexp]
    rw [hfst, hdiv, Finset.sum_range_succ' g₁, Finset.sum_range_succ'
      (fun j ↦ C ((-1 : R) ^ j * (Nat.choose (n + 2 - j) j : R) * p ^ j) * X ^ (n + 2 - 2 * j))]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : n - j = n + 1 - (j + 1) := by omega
      have h2 : n - 2 * j = n + 2 - 2 * (j + 1) := by omega
      have h3 : n + 2 - (j + 1) = n + 1 - (j + 1) + 1 := by omega
      dsimp [g₁]
      rw [h1, h2, ← mul_assoc, ← C_mul, ← sub_mul, ← map_sub]
      congr 2
      rw [h3, Nat.choose_succ_succ', Nat.cast_add]
      ring

/-- Explicit binomial sum formula for `Polynomial.fopTracePoly` for weights `k ≥ 2`. -/
theorem fopTracePoly_eq_sum {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (p : R) :
    fopTracePoly k p =
      ∑ j ∈ Finset.range ((k - 2) / 2 + 1),
        C ((-1 : R) ^ j * (Nat.choose (k - 2 - j) j : R) * p ^ j) * X ^ (k - 2 - 2 * j) := by
  have hk2 : 2 + (k - 2) = k := Nat.add_sub_of_le hk
  rw [← hk2, fopTracePoly_def, Nat.add_sub_cancel_left, dickson_two_eq_sum]

end Polynomial

/-! ### 3. Vanishing of Low-Weight Cusp Forms at Level 4 (under standard Lean axioms)-/

namespace ModularForm

/-- At level $4$ and weight $4$, the Sturm truncation length equals $3$. -/
theorem sturmLength_gamma0_four_weight_four :
    sturmLength ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 = 3 := by
  rw [sturmLength_def]
  have h_index :
      Nat.card (𝒮ℒ ⧸
        ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)).subgroupOf 𝒮ℒ) =
        (CongruenceSubgroup.Gamma0 4).index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  rw [h_index]
  have h4 : CongruenceSubgroup.Gamma0 4 = CongruenceSubgroup.Gamma0 (2 ^ 2) := by norm_num
  rw [h4, CongruenceSubgroup.Gamma0_prime_power_index 2 Nat.prime_two 2 (by omega)]
  norm_num

/-- The space $M_4(\Gamma_0(4))$ has dimension at most $3$ over $\mathbb{C}$ by the Sturm bound. -/
theorem finrank_gamma0_four_weight_four_le_three :
    Module.finrank ℂ
      (ModularForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4) ≤
        3 := by
  have hinj :
      Function.Injective
        (sturmCoeffsₗ
          (𝒢 := (CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4) :=
    sturmCoeffsₗ_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, sturmLength_gamma0_four_weight_four] at hle
  exact hle

end ModularForm

namespace CuspForm

private lemma charIndex_four_four_nebentypus_eq_one
    (a : TauCeti.EisensteinSeries.CharIndex 4 4) : a.nebentypus = 1 := by
  ext x
  have hx : x = 1 ∨ x = -1 := by revert x; decide
  rcases hx with rfl | rfl
  · simp
  · have hcoe : ((a.nebentypus (-1) : ℂˣ) : ℂ) = 1 := by
      rw [TauCeti.EisensteinSeries.CharIndex.nebentypus_def]
      simp only [MulChar.coe_toUnitHom, MulChar.mul_apply]
      have hcop : IsCoprime (-1 : ℤ) (4 : ℕ) := ⟨-1, 0, by norm_num⟩
      have hneg : ((-1 : (ZMod 4)ˣ) : ZMod 4) = ((-1 : ℤ) : ZMod 4) := by simp
      rw [hneg, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ a.u_dvd hcop,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ a.v_dvd hcop]
      have hparity : a.psi ((-1 : ℤ) : ZMod a.u) * a.phi ((-1 : ℤ) : ZMod a.v) = 1 := by
        simpa using a.parity.trans (by norm_num)
      exact hparity
    rw [MonoidHom.one_apply, Units.val_one]
    exact hcoe

/-- Standard Lean axioms vanishing of $S_4(\Gamma_0(4))$: the Sturm bound gives
$\dim M_4(\Gamma_0(4)) \le 3$, while the three level-$4$ weight-$4$ Eisenstein series all have
trivial nebentypus, forcing $S_4(\Gamma_0(4)) = 0$. -/
theorem subsingleton_gamma0_four_weight_four :
    Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4) := by
  have hk4 : (3 : ℤ) ≤ ((4 : ℕ) : ℤ) := by decide
  have hcompl := TauCeti.isCompl_eisensteinSubspace_range_cuspToModFormCharSpace
    (N := 4) (k := 4) (1 : (ZMod 4)ˣ →* ℂˣ) hk4
  have hfin_mod :
      Module.Finite ℂ
        (TauCeti.modFormCharSpace (N := 4) (4 : ℤ) (1 : (ZMod 4)ˣ →* ℂˣ)) :=
    (TauCeti.modFormCharSpaceOneEquiv 4 4).symm.finiteDimensional
  have hsum :
      Module.finrank ℂ
          (TauCeti.eisensteinSubspace (N := 4) (k := 4) (1 : (ZMod 4)ˣ →* ℂˣ) hk4) +
        Module.finrank ℂ
          (LinearMap.range (TauCeti.cuspToModFormCharSpace (N := 4) (4 : ℤ)
            (1 : (ZMod 4)ˣ →* ℂˣ))) =
        Module.finrank ℂ
          (TauCeti.modFormCharSpace (N := 4) (4 : ℤ) (1 : (ZMod 4)ˣ →* ℂˣ)) :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have heis :
      Module.finrank ℂ
        (TauCeti.eisensteinSubspace (N := 4) (k := 4) (1 : (ZMod 4)ˣ →* ℂˣ) hk4) = 3 := by
    rw [TauCeti.finrank_eisensteinSubspace]
    have heqv :
        {a : TauCeti.EisensteinSeries.CharIndex 4 4 // a.nebentypus = 1} ≃
          TauCeti.EisensteinSeries.CharIndex 4 4 :=
      { toFun := Subtype.val
        invFun := fun a ↦ ⟨a, charIndex_four_four_nebentypus_eq_one a⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, TauCeti.EisensteinSeries.CharIndex.card_four]
    decide
  have hmod_le :
      Module.finrank ℂ
          (TauCeti.modFormCharSpace (N := 4) (4 : ℤ) (1 : (ZMod 4)ˣ →* ℂˣ)) ≤ 3 := by
    rw [(TauCeti.modFormCharSpaceOneEquiv 4 4).finrank_eq]
    exact ModularForm.finrank_gamma0_four_weight_four_le_three
  have hcusp_range_zero :
      Module.finrank ℂ
        (LinearMap.range (TauCeti.cuspToModFormCharSpace (N := 4) (4 : ℤ)
          (1 : (ZMod 4)ˣ →* ℂˣ))) = 0 := by
    omega
  have hcusp_zero :
      Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4) =
          0 := by
    rw [← (TauCeti.cuspFormCharSpaceOneEquiv 4 4).finrank_eq,
      (LinearEquiv.ofInjective _ (TauCeti.cuspToModFormCharSpace_injective (N := 4) (4 : ℤ)
        (1 : (ZMod 4)ˣ →* ℂˣ))).finrank_eq]
    exact hcusp_range_zero
  exact Module.finrank_zero_iff.mp hcusp_zero

/-- Standard Lean axioms vanishing of $S_2(\Gamma_0(4))$ by squaring into $S_4(\Gamma_0(4))$. -/
theorem subsingleton_gamma0_four_weight_two :
    Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) := by
  have := subsingleton_gamma0_four_weight_four
  refine ⟨fun f g ↦ ?_⟩
  have hsq : ∀ h :
      CuspForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      h = 0 := fun h ↦ by
    let h4 :
        CuspForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
      CuspForm.mcast (by ring) (h.mulModularForm (toModularFormₗ h))
    have h4zero : h4 = 0 := Subsingleton.elim _ _
    ext z
    have hz : h z * h z = 0 := by
      have hcon := DFunLike.congr_fun h4zero z
      rw [show h4 z = (h.mulModularForm (toModularFormₗ h)) z from rfl,
        CuspForm.coe_mulModularForm, Pi.mul_apply, toModularFormₗ_apply] at hcon
      simpa using hcon
    exact mul_self_eq_zero.mp hz
  rw [hsq f, hsq g]

/-- Standard Lean axioms vanishing of $S_k(\Gamma_0(4))$ for every odd integer weight $k$, since
$-I \in \Gamma_0(4)$. -/
theorem subsingleton_gamma0_four_of_odd {k : ℤ} (hk : Odd k) :
    Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) := by
  have hneg :
      (-1 : GL (Fin 2) ℝ) ∈
        (CongruenceSubgroup.Gamma0 4).map (Matrix.SpecialLinearGroup.mapGL ℝ) :=
    Subgroup.mem_map.mpr
      ⟨-1, CongruenceSubgroup.neg_one_mem_Gamma0, Matrix.SpecialLinearGroup.mapGL_neg_one⟩
  refine ⟨fun f g ↦ ?_⟩
  have hf : toModularFormₗ f = 0 := ModularForm.eq_zero_of_neg_one_mem hneg hk (toModularFormₗ f)
  have hg : toModularFormₗ g = 0 := ModularForm.eq_zero_of_neg_one_mem hneg hk (toModularFormₗ g)
  exact toModularFormₗ_injective (hf.trans hg.symm)

end CuspForm

/-! ### 4. Frechette–Ono–Papanikolas Trace Formulas at Levels 4 and 8 -/

namespace CuspForm

private lemma sum_Icc_two_sub_one_eq_sum_erase_zero_one {p : ℕ} [Fact p.Prime] {β : Type*}
    [AddCommMonoid β] (f : ZMod p → β) :
    ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1), f (lam : ZMod p) =
      ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, f t := by
  have hp : p.Prime := Fact.out
  refine Finset.sum_nbij' (fun lam : ℕ ↦ (lam : ZMod p)) (fun t : ZMod p ↦ t.val)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro lam hlam
    rw [Finset.mem_Icc] at hlam
    have hlam_lt : lam < p := by omega
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_, Finset.mem_univ _⟩
    · have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlam_lt, ZMod.val_one] at hval
      omega
    · have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlam_lt, ZMod.val_zero] at hval
      omega
  · intro t ht
    rw [Finset.mem_erase, Finset.mem_erase] at ht
    have hlt : t.val < p := ZMod.val_lt t
    have hne0 : t.val ≠ 0 := fun h0 ↦ ht.2.1 (by
      rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
    have hne1 : t.val ≠ 1 := fun h1 ↦ ht.1 (by
      rw [← ZMod.natCast_zmod_val t, h1, Nat.cast_one])
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro lam hlam
    rw [Finset.mem_Icc] at hlam
    exact ZMod.val_natCast_of_lt (by omega)
  · intro t _
    exact ZMod.natCast_zmod_val t

private lemma sum_zmod_three (g : ZMod 3 → ℤ) :
    ∑ x : ZMod 3, g x = g 0 + g 1 + g 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma erase_zero_one_zmod_three :
    (Finset.univ.erase (0 : ZMod 3)).erase 1 = {2} := by decide

private lemma legendreTrace_three_two :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    FiniteField.legendreTrace 3 2 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  rw [FiniteField.legendreTrace_def, sum_zmod_three]
  have h0 : quadraticChar (ZMod 3) ((0 : ZMod 3) * (0 - 1) * (0 - 2)) = 0 := by simp
  have h1 : quadraticChar (ZMod 3) ((1 : ZMod 3) * (1 - 1) * (1 - 2)) = 0 := by simp
  have h2 : quadraticChar (ZMod 3) ((2 : ZMod 3) * (2 - 1) * (2 - 2)) = 0 := by simp
  rw [h0, h1, h2]
  norm_num

private lemma sum_zmod_five (g : ZMod 5 → ℤ) :
    ∑ x : ZMod 5, g x = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc, add_assoc, add_assoc]

private lemma sum_zmod_five_erase (g : ZMod 5 → ℤ) :
    ∑ t ∈ (Finset.univ.erase (0 : ZMod 5)).erase 1, g t = g 2 + g 3 + g 4 := by
  have h : (Finset.univ.erase (0 : ZMod 5)).erase 1 = {2, 3, 4} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma not_isSquare_two_zmod_five : ¬ IsSquare (2 : ZMod 5) := by decide

private lemma not_isSquare_three_zmod_five : ¬ IsSquare (3 : ZMod 5) := by decide

private lemma four_ne_zero_zmod_five : (4 : ZMod 5) ≠ 0 := by decide

private lemma legendreTrace_five_two :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    FiniteField.legendreTrace 5 2 = -2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [FiniteField.legendreTrace_def, sum_zmod_five]
  have h0 : quadraticChar (ZMod 5) ((0 : ZMod 5) * (0 - 1) * (0 - 2)) = 0 := by simp
  have h1 : quadraticChar (ZMod 5) ((1 : ZMod 5) * (1 - 1) * (1 - 2)) = 0 := by simp
  have h2 : quadraticChar (ZMod 5) ((2 : ZMod 5) * (2 - 1) * (2 - 2)) = 0 := by simp
  have h3 : quadraticChar (ZMod 5) ((3 : ZMod 5) * (3 - 1) * (3 - 2)) = 1 := by
    rw [show (3 : ZMod 5) * (3 - 1) * (3 - 2) = 1 by linear_combination ZMod.natCast_self 5,
      map_one]
  have h4 : quadraticChar (ZMod 5) ((4 : ZMod 5) * (4 - 1) * (4 - 2)) = 1 := by
    rw [show (4 : ZMod 5) * (4 - 1) * (4 - 2) = 4 by linear_combination 4 * ZMod.natCast_self 5]
    exact (quadraticChar_one_iff_isSquare four_ne_zero_zmod_five).mpr ⟨2, by ring⟩
  rw [h0, h1, h2, h3, h4]
  norm_num

private lemma legendreTrace_five_three :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    FiniteField.legendreTrace 5 3 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [FiniteField.legendreTrace_def, sum_zmod_five]
  have h0 : quadraticChar (ZMod 5) ((0 : ZMod 5) * (0 - 1) * (0 - 3)) = 0 := by simp
  have h1 : quadraticChar (ZMod 5) ((1 : ZMod 5) * (1 - 1) * (1 - 3)) = 0 := by simp
  have h3 : quadraticChar (ZMod 5) ((3 : ZMod 5) * (3 - 1) * (3 - 3)) = 0 := by simp
  have h2 : quadraticChar (ZMod 5) ((2 : ZMod 5) * (2 - 1) * (2 - 3)) = -1 := by
    rw [show (2 : ZMod 5) * (2 - 1) * (2 - 3) = 3 by linear_combination -ZMod.natCast_self 5]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_three_zmod_five
  have h4 : quadraticChar (ZMod 5) ((4 : ZMod 5) * (4 - 1) * (4 - 3)) = -1 := by
    rw [show (4 : ZMod 5) * (4 - 1) * (4 - 3) = 2 by linear_combination 2 * ZMod.natCast_self 5]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_two_zmod_five
  rw [h0, h1, h2, h3, h4]
  norm_num

private lemma legendreTrace_five_four :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    FiniteField.legendreTrace 5 4 = -2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have h4 : (4 : ZMod 5) = 1 - 2 := by linear_combination ZMod.natCast_self 5
  have hneg1 : quadraticChar (ZMod 5) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      ⟨2, by linear_combination -ZMod.natCast_self 5⟩
  rw [h4, FiniteField.legendreTrace_one_sub, hneg1, one_mul, legendreTrace_five_two]

/-- **Frechette--Ono--Papanikolas (2004) trace formula at level $4$**: for every even integer weight
$k \ge 4$ and every odd prime $p$,
\[
  \mathrm{Tr}\bigl(T_p \mid S_k(\Gamma_0(4))\bigr)
  = -3 - \sum_{\lambda = 2}^{p - 1} P_k\bigl(a_p(\lambda), p\bigr),
\]
where $P_k(X, p)$ is `Polynomial.fopTracePoly k p` and $a_p(\lambda)$ is
`FiniteField.legendreTrace p \lambda`.

Reference: S. Frechette, K. Ono, and M. Papanikolas (2004), *Gaussian hypergeometric functions and
traces of Hecke operators*, Int. Math. Res. Not. 2004, no. 60, Proposition 2.1 (case $N = 4$). -/
theorem fop_trace_heckeTCusp_gamma0_four {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk4 : 4 ≤ k)
    (hkeven : Even k) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (k : ℤ) p) =
      ((-3 - ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
        (Polynomial.fopTracePoly k (p : ℤ)).eval (FiniteField.legendreTrace p (lam : ZMod p)) :
          ℤ) : ℂ) := by
  rw [trace_heckeTCuspGamma0_eq_trace_charSpace,
    ModularForm.trace_heckeRingHomCuspCharSpace_four Fact.out hp2 hk4 hkeven,
    Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
  simp_rw [Polynomial.fopTracePoly_def, FiniteField.legendreTrace_eq_frobeniusTrace]
  rw [ModularForm.sum_dickson_freyCurve_four hp2 hk4 hkeven]

/-- **Frechette--Ono--Papanikolas (2004) trace formula at level $8$**: for every even integer weight
$k \ge 4$ and every odd prime $p$,
\[
  \mathrm{Tr}\bigl(T_p \mid S_k(\Gamma_0(8))\bigr)
  = -4 - \sum_{\lambda = 2}^{p - 2} P_k\bigl(a_p(\lambda^2), p\bigr),
\]
where the upper summation bound $p - 2$ excludes $\lambda \equiv \pm 1 \pmod{p}$.

Reference: S. Frechette, K. Ono, and M. Papanikolas (2004), *Gaussian hypergeometric functions and
traces of Hecke operators*, Int. Math. Res. Not. 2004, no. 60, Proposition 2.1 (case $N = 8$). -/
theorem fop_trace_heckeTCusp_gamma0_eight {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk4 : 4 ≤ k) (hkeven : Even k) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 8 (k : ℤ) p) =
      ((-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
        (Polynomial.fopTracePoly k (p : ℤ)).eval
          (FiniteField.legendreTrace p ((lam : ZMod p) ^ 2)) : ℤ) : ℂ) := by
  rw [trace_heckeTCuspGamma0_eq_trace_charSpace,
    ModularForm.trace_heckeRingHomCuspCharSpace_eight Fact.out hp2 hk4 hkeven,
    Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
  simp_rw [Polynomial.fopTracePoly_def, FiniteField.legendreTrace_eq_frobeniusTrace]
  rw [ModularForm.sum_dickson_freyCurve_sq_eight hp2 hk4 hkeven]

/-- Level-$4$ FOP trace formula indexed over `(Finset.univ.erase (0 : ZMod p)).erase 1`. -/
theorem fop_trace_heckeTCusp_gamma0_four_zmod {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk4 : 4 ≤ k) (hkeven : Even k) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (k : ℤ) p) =
      ((-3 - ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
        (Polynomial.fopTracePoly k (p : ℤ)).eval (FiniteField.legendreTrace p t) : ℤ) : ℂ) := by
  rw [fop_trace_heckeTCusp_gamma0_four hp2 hk4 hkeven]
  congr 2
  exact sum_Icc_two_sub_one_eq_sum_erase_zero_one
    (fun t ↦ (Polynomial.fopTracePoly k (p : ℤ)).eval (FiniteField.legendreTrace p t))

/-- Explicit binomial-sum form of the level-$4$ FOP trace formula indexed over
`(Finset.univ.erase (0 : ZMod p)).erase 1`. -/
theorem fop_trace_heckeTCusp_gamma0_four_eq_binom_sum {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk4 : 4 ≤ k) (hkeven : Even k) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (k : ℤ) p) =
      ((-3 - ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
        ∑ j ∈ Finset.range ((k - 2) / 2 + 1),
          (-1 : ℤ) ^ j * (Nat.choose (k - 2 - j) j : ℤ) * (p : ℤ) ^ j *
            FiniteField.legendreTrace p t ^ (k - 2 - 2 * j) : ℤ) : ℂ) := by
  rw [fop_trace_heckeTCusp_gamma0_four_zmod hp2 hk4 hkeven,
    Polynomial.fopTracePoly_eq_sum (by omega)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Weight-$6$ specialization of the level-$4$ FOP trace formula indexed over
`(Finset.univ.erase (0 : ZMod p)).erase 1`. -/
theorem fop_trace_heckeTCusp_gamma0_four_weight_six {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (6 : ℤ) p) =
      ((-3 - ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
        (FiniteField.legendreTrace p t ^ 4 -
          3 * (p : ℤ) * FiniteField.legendreTrace p t ^ 2 + (p : ℤ) ^ 2) : ℤ) : ℂ) := by
  rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl,
    fop_trace_heckeTCusp_gamma0_four_zmod hp2 (k := 6) (by omega) (by decide),
    Polynomial.fopTracePoly_six]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]

/-- At level $4$, weight $6$, and prime $p = 3$, the trace of $T_3$ equals $-12$. -/
theorem fop_trace_heckeTCusp_gamma0_four_weight_six_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (6 : ℤ) 3) = -12 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  rw [fop_trace_heckeTCusp_gamma0_four_weight_six (p := 3) (by decide),
    erase_zero_one_zmod_three, Finset.sum_singleton, legendreTrace_three_two]
  norm_num

/-- At level $4$, weight $6$, and prime $p = 5$, the trace of $T_5$ equals $54$. -/
theorem fop_trace_heckeTCusp_gamma0_four_weight_six_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (6 : ℤ) 5) = 54 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [fop_trace_heckeTCusp_gamma0_four_weight_six (p := 5) (by decide), sum_zmod_five_erase,
    legendreTrace_five_two, legendreTrace_five_three, legendreTrace_five_four]
  norm_num

/-- Explicit binomial-sum form of the level-$8$ FOP trace formula indexed over
`Finset.Icc (2 : ℕ) (p - 2)`. -/
theorem fop_trace_heckeTCusp_gamma0_eight_eq_binom_sum {k p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk4 : 4 ≤ k) (hkeven : Even k) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 8 (k : ℤ) p) =
      ((-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
        ∑ j ∈ Finset.range ((k - 2) / 2 + 1),
          (-1 : ℤ) ^ j * (Nat.choose (k - 2 - j) j : ℤ) * (p : ℤ) ^ j *
            FiniteField.legendreTrace p ((lam : ZMod p) ^ 2) ^ (k - 2 - 2 * j) : ℤ) : ℂ) := by
  rw [fop_trace_heckeTCusp_gamma0_eight hp2 hk4 hkeven, Polynomial.fopTracePoly_eq_sum (by omega)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Weight-$4$ specialization of the level-$8$ FOP trace formula indexed over
`Finset.Icc (2 : ℕ) (p - 2)`. -/
theorem fop_trace_heckeTCusp_gamma0_eight_weight_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 8 (4 : ℤ) p) =
      ((-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 2),
        (FiniteField.legendreTrace p ((lam : ZMod p) ^ 2) ^ 2 - (p : ℤ)) : ℤ) : ℂ) := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
    fop_trace_heckeTCusp_gamma0_eight hp2 (k := 4) (by omega) (by decide),
    Polynomial.fopTracePoly_four]
  simp

/-- At level $8$, weight $4$, and prime $p = 3$, the trace of $T_3$ equals $-4$. -/
theorem fop_trace_heckeTCusp_gamma0_eight_weight_four_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 8 (4 : ℤ) 3) = -4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  rw [fop_trace_heckeTCusp_gamma0_eight_weight_four (p := 3) (by decide)]
  norm_num

/-- At level $8$, weight $4$, and prime $p = 5$, the trace of $T_5$ equals $-2$. -/
theorem fop_trace_heckeTCusp_gamma0_eight_weight_four_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 8 (4 : ℤ) 5) = -2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [fop_trace_heckeTCusp_gamma0_eight_weight_four (p := 5) (by decide)]
  have hIcc : Finset.Icc (2 : ℕ) (5 - 2) = {2, 3} := by decide
  have h2sq : ((2 : ℕ) : ZMod 5) ^ 2 = 4 := by
    push_cast
    ring
  have h3sq : ((3 : ℕ) : ZMod 5) ^ 2 = 4 := by
    push_cast
    linear_combination ZMod.natCast_self 5
  rw [hIcc, Finset.sum_pair (by decide), h2sq, h3sq, legendreTrace_five_four]
  norm_num

end CuspForm

/-! ### 5. Weight-4 Base Case and Hypothesis-Sharpness Witnesses (under standard Lean axioms)-/

namespace CuspForm

/-- **Level-$4$, weight-$4$ FOP trace formula (under standard Lean axioms)**: for every odd prime
  $p$, the trace of
$T_p$ on $S_4(\Gamma_0(4))$ vanishes unconditionally and equals
$-3 - \sum_{\lambda = 2}^{p - 1} (a_p(\lambda)^2 - p)$ by `FiniteField.sum_legendreTrace_sq`. -/
theorem fop_trace_heckeTCusp_gamma0_four_weight_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (4 : ℤ) p) =
      ((-3 - ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
        (Polynomial.fopTracePoly 4 (p : ℤ)).eval (FiniteField.legendreTrace p (lam : ZMod p)) :
          ℤ) : ℂ) := by
  have := subsingleton_gamma0_four_weight_four
  rw [trace_heckeTCuspGamma0_eq_zero_of_subsingleton, Polynomial.fopTracePoly_four]
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsum :
      ∑ lam ∈ Finset.Icc (2 : ℕ) (p - 1),
        (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)).eval
          (FiniteField.legendreTrace p (lam : ZMod p)) = -3 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [sum_Icc_two_sub_one_eq_sum_erase_zero_one (fun t ↦ FiniteField.legendreTrace p t ^ 2),
      FiniteField.sum_legendreTrace_sq hp2]
    have hcard : ((p - 1 + 1 - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
    rw [hcard]
    ring
  rw [hsum]
  norm_num

/-- **Sharpness of `4 ≤ k` (standard Lean axioms only)**: at weight $k = 2$ and $p = 5$,
  `heckeTCuspGamma0 4 2 5`
has trace $0$ while the level-$4$ FOP right-hand side equals $-6 \neq 0$. -/
theorem fop_trace_heckeTCusp_gamma0_four_weight_two_five_ne :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (2 : ℤ) 5) ≠
      ((-3 - ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 1),
        (Polynomial.fopTracePoly 2 (5 : ℤ)).eval (FiniteField.legendreTrace 5 (lam : ZMod 5)) :
          ℤ) : ℂ) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have := subsingleton_gamma0_four_weight_two
  rw [trace_heckeTCuspGamma0_eq_zero_of_subsingleton, Polynomial.fopTracePoly_two]
  norm_num

/-- **Sharpness of `p ≠ 2` (standard Lean axioms only)**: at level $4$, weight $4$, and $p = 2$,
`heckeTCuspGamma0 4 4 2` has trace $0$ while the FOP right-hand side equals $-3 \neq 0$. -/
theorem fop_trace_heckeTCusp_gamma0_four_two_ne :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (4 : ℤ) 2) ≠
      ((-3 - ∑ lam ∈ Finset.Icc (2 : ℕ) (2 - 1),
        (Polynomial.fopTracePoly 4 (2 : ℤ)).eval (FiniteField.legendreTrace 2 (lam : ZMod 2)) :
          ℤ) : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  have := subsingleton_gamma0_four_weight_four
  rw [trace_heckeTCuspGamma0_eq_zero_of_subsingleton]
  have hempty : Finset.Icc (2 : ℕ) (2 - 1) = ∅ := by decide
  rw [hempty, Finset.sum_empty]
  norm_num

/-- **Sharpness of `Even k` (standard Lean axioms only)**: at odd weight $k = 5$ and $p = 5$,
`heckeTCuspGamma0 4 5 5` has trace $0$ while the level-$4$ FOP right-hand side equals $-15 \neq 0$.
-/
theorem fop_trace_heckeTCusp_gamma0_four_weight_five_five_ne :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 4 (5 : ℤ) 5) ≠
      ((-3 - ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 1),
        (Polynomial.fopTracePoly 5 (5 : ℤ)).eval (FiniteField.legendreTrace 5 (lam : ZMod 5)) :
          ℤ) : ℂ) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have := subsingleton_gamma0_four_of_odd (by decide : Odd (5 : ℤ))
  rw [trace_heckeTCuspGamma0_eq_zero_of_subsingleton, Polynomial.fopTracePoly_five]
  have hIcc : Finset.Icc (2 : ℕ) (5 - 1) = {2, 3, 4} := by decide
  rw [hIcc]
  simp [legendreTrace_five_two, legendreTrace_five_three, legendreTrace_five_four]

/-- **Discrepancy of the $\Gamma_0(8)$ upper limit (under standard Lean axioms)**: at weight $k = 4$
  and $p = 5$,
extending the $\Gamma_0(8)$ summation from $p - 2 = 3$ to $p - 1 = 4$ inserts the singular boundary
term $\lambda = 4 \equiv -1 \pmod{5}$ with $\lambda^2 = 1$ and $P_4(a_5(1), 5) = 1^2 - 5 = -4$,
shifting the sum by $+4$. -/
theorem fop_gamma0_eight_sum_p_sub_one_ne_p_sub_two :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ((-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 1),
      (Polynomial.fopTracePoly 4 (5 : ℤ)).eval
        (FiniteField.legendreTrace 5 ((lam : ZMod 5) ^ 2)) : ℤ) : ℂ) ≠
    ((-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 2),
      (Polynomial.fopTracePoly 4 (5 : ℤ)).eval
        (FiniteField.legendreTrace 5 ((lam : ZMod 5) ^ 2)) : ℤ) : ℂ) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have hsplit : Finset.Icc (2 : ℕ) (5 - 1) = insert 4 (Finset.Icc (2 : ℕ) (5 - 2)) := by decide
  have hnotmem : (4 : ℕ) ∉ Finset.Icc (2 : ℕ) (5 - 2) := by decide
  rw [hsplit, Finset.sum_insert hnotmem, Polynomial.fopTracePoly_four]
  have h4sq : ((4 : ℕ) : ZMod 5) ^ 2 = 1 := by
    push_cast
    linear_combination 3 * ZMod.natCast_self 5
  rw [h4sq, FiniteField.legendreTrace_one (by decide : 5 ≠ 2)]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    one_pow]
  intro h
  have hInt :
      (-4 - (1 - 5 + ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 2),
        (FiniteField.legendreTrace 5 ((lam : ZMod 5) ^ 2) ^ 2 - 5)) : ℤ) =
      (-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 2),
        (FiniteField.legendreTrace 5 ((lam : ZMod 5) ^ 2) ^ 2 - 5) : ℤ) :=
    Int.cast_injective (α := ℂ) h
  omega

/-- **Sharpness of the `p - 2` upper limit in $\Gamma_0(8)$**: at weight $k = 4$ and $p = 5$,
the trace of `heckeTCuspGamma0 8 4 5` differs from the sum extended to `p - 1`. -/
theorem fop_trace_heckeTCusp_gamma0_eight_five_ne_upper_p_sub_one :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    LinearMap.trace ℂ _ (heckeTCuspGamma0 8 (4 : ℤ) 5) ≠
      ((-4 - ∑ lam ∈ Finset.Icc (2 : ℕ) (5 - 1),
        (Polynomial.fopTracePoly 4 (5 : ℤ)).eval
          (FiniteField.legendreTrace 5 ((lam : ZMod 5) ^ 2)) : ℤ) : ℂ) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
    fop_trace_heckeTCusp_gamma0_eight (by decide) (by decide) (by decide)]
  exact fop_gamma0_eight_sum_p_sub_one_ne_p_sub_two.symm

end CuspForm

end
