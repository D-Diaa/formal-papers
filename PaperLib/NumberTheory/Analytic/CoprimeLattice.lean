/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.Modular

import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Data.Nat.Log

/-!
# Coprime Lattice Counting, Stabilizer of $i$ in $\mathrm{SL}_2(\mathbb{Z})$, and Harmonic Sums

This module collects arithmetic and modular-group infrastructure relating the
$\mathrm{SL}_2(\mathbb{Z})$-orbit of $i \in \mathbb{H}$, Bézout lifts with bounded real part,
and coprime lattice point counts and harmonic-weight sums in dyadic annuli, all proved
unconditionally under standard Lean axioms:

- **Explicit action on $i$ and stabilizer of $i$**:
  `UpperHalfPlane.smul_I_eq`, `UpperHalfPlane.re_smul_I`,
  `UpperHalfPlane.im_smul_I`, and `ModularGroup.smul_I_eq_I_iff` establish the
  explicit coordinate formula
  $M \cdot i = \frac{\beta\delta + \alpha\gamma}{\gamma^2 + \delta^2} +
  \frac{i}{\gamma^2 + \delta^2}$ for $M = \begin{psmallmatrix} \alpha & \beta \\
  \gamma & \delta \end{psmallmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, classify the stabilizer of
  $i$ as $\{I, -I, S, -S\}$ of cardinality $4$, and prove that every fiber of $M \mapsto M \cdot i$
  over the $\mathrm{SL}_2(\mathbb{Z})$-orbit of $i$ has cardinality $4$
  (`ModularGroup.card_fiber_smul_I`).
- **Bézout shift into $|\mathrm{Re}(M \cdot i)| < 1$**:
  `Int.exists_bezout_two_mul_abs_dot_le_normSq` and
  `Int.exists_bezout_abs_dot_lt_normSq` lift any coprime pair $(\gamma, \delta) \in
  \mathbb{Z}^2$ to $(\alpha, \beta)$ satisfying $\alpha\delta - \beta\gamma = 1$ and
  $2|\beta\delta + \alpha\gamma| \le \gamma^2 + \delta^2$ (hence
  $|\beta\delta + \alpha\gamma| < \gamma^2 + \delta^2$). Bridging to `SL(2, ℤ)`,
  `ModularGroup.exists_smul_I_abs_re_le_half` and
  `ModularGroup.exists_smul_I_abs_re_lt_one` construct $M \in \mathrm{SL}_2(\mathbb{Z})$
  with bottom row $(\gamma, \delta)$ and $|\mathrm{Re}(M \cdot i)| \le 1/2 < 1$.
- **Dyadic coprime lattice counts and harmonic lower bounds**:
  `Nat.card_coprime_sq_sum_Icc_ge` and `Int.card_coprime_sq_sum_Icc_ge` prove
  linear-in-$X$ lower bounds for coprime pairs $(\gamma, \delta)$ with
  $X \le \gamma^2 + \delta^2 \le 2X$, using the involution $\delta \mapsto \gamma - \delta$
  (`Nat.card_filter_coprime_Icc_ge_half_totient`) and Mertens's totient asymptotic
  (`Nat.tendsto_sum_totient_div_sq`). Summing over disjoint dyadic blocks
  $4^k \le \gamma^2 + \delta^2 \le 2 \cdot 4^k$ yields the $\log X$ lower bounds
  `Nat.sum_inv_sq_add_sq_coprime_ge_log`,
  `Int.sum_inv_sq_add_sq_coprime_ge_log`, and the strip orbit-sum bound
  `ModularGroup.exists_finset_orbit_I_strip_sum_im_ge_log`.

## Main results

- `UpperHalfPlane.bottomRow_sq_add_sq_pos`,
  `UpperHalfPlane.bottomRow_sq_add_sq_real_pos`, `UpperHalfPlane.smul_I_eq`,
  `UpperHalfPlane.re_smul_I`, `UpperHalfPlane.im_smul_I`
- `ModularGroup.smul_I_eq_I_iff`, `ModularGroup.card_stabilizer_I_finset`,
  `ModularGroup.natCard_stabilizer_I`, `ModularGroup.mem_fiber_smul_I_iff`,
  `ModularGroup.card_fiber_smul_I`, `ModularGroup.natCard_fiber_smul_I`,
  `ModularGroup.finite_fiber_smul_I`, `ModularGroup.ncard_fiber_smul_I_le_four`
- `Int.exists_bezout_two_mul_abs_dot_le_normSq`,
  `Int.exists_bezout_abs_dot_lt_normSq`
- `ModularGroup.exists_smul_I_abs_re_le_half`,
  `ModularGroup.exists_smul_I_abs_re_lt_one`,
  `ModularGroup.finite_orbit_I_strip`,
  `ModularGroup.exists_finset_orbit_I_strip_sum_im_ge_log`
- `Nat.card_filter_coprime_Icc_ge_half_totient`,
  `Nat.tendsto_sum_totient_Ioc_dyadic_div`, `Nat.card_coprime_sq_sum_Icc_ge`,
  `Nat.sum_inv_sq_add_sq_coprime_ge_log`
- `Int.card_coprime_sq_sum_Icc_ge`, `Int.sum_inv_sq_add_sq_coprime_ge_log`

## References

- J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics **7**, Springer-Verlag,
  1973, Ch. VII (Modular Functions).
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications **53**, 2004, Ch. 1–2 (`doi:10.1090/coll/053`, ISBN 978-0-8218-3633-0).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University
  Press, Ch. XVIII (Mertens's Euler-totient asymptotic).

## Tags

modular group, upper half-plane, coprime lattice, Euler totient, harmonic sum
-/

public section

open scoped MatrixGroups UpperHalfPlane

private lemma one_le_sq_add_sq_of_bezout {α β γ δ : ℤ} (hdet : α * δ - β * γ = 1) :
    1 ≤ γ ^ 2 + δ ^ 2 := by
  have hnn : 0 ≤ γ ^ 2 + δ ^ 2 := by positivity
  by_contra hlt
  have hzero : γ ^ 2 + δ ^ 2 = 0 := by omega
  have hγ : γ = 0 := by nlinarith
  have hδ : δ = 0 := by nlinarith
  rw [hγ, hδ] at hdet
  norm_num at hdet

/-! ### Explicit Action on `i` and Stabilizer in `SL(2, ℤ)` -/

section UpperHalfPlaneSection

open UpperHalfPlane

namespace UpperHalfPlane

/-- For any $M \in \mathrm{SL}_2(\mathbb{Z})$, the bottom-row sum of squares $\gamma^2 + \delta^2$
is at least $1$. -/
theorem bottomRow_sq_add_sq_pos (M : SL(2, ℤ)) : 0 < M 1 0 ^ 2 + M 1 1 ^ 2 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.det_coe
  exact one_le_sq_add_sq_of_bezout hdet

/-- Real version of `UpperHalfPlane.bottomRow_sq_add_sq_pos`:
$(\gamma : \mathbb{R})^2 + (\delta : \mathbb{R})^2 > 0$. -/
theorem bottomRow_sq_add_sq_real_pos (M : SL(2, ℤ)) :
    (0 : ℝ) < ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) := by
  exact_mod_cast bottomRow_sq_add_sq_pos M

/-- Explicit formula for $M \cdot i \in \mathbb{C}$ when $M = \begin{psmallmatrix} \alpha & \beta \\
\gamma & \delta \end{psmallmatrix} \in \mathrm{SL}_2(\mathbb{Z})$:
$$M \cdot i = \frac{\beta\delta + \alpha\gamma}{\gamma^2 + \delta^2} +
\frac{i}{\gamma^2 + \delta^2}.$$ -/
theorem smul_I_eq (M : SL(2, ℤ)) :
    ((M • I : ℍ) : ℂ) =
      (((M 0 1 * M 1 1 + M 0 0 * M 1 0 : ℤ) : ℝ) /
          ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) : ℝ) +
        Complex.I * ((1 : ℝ) / ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) : ℝ) := by
  -- Step 1: Unfold the Möbius action and extract the complex entries and determinant relation.
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, coe_I]
  push_cast
  set α : ℂ := ((M 0 0 : ℤ) : ℂ)
  set β : ℂ := ((M 0 1 : ℤ) : ℂ)
  set γ : ℂ := ((M 1 0 : ℤ) : ℂ)
  set δ : ℂ := ((M 1 1 : ℤ) : ℂ)
  have hdet : α * δ - β * γ = 1 := by
    have h := congrArg (Int.cast (R := ℂ)) M.det_coe
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one] using h
  -- Step 2: Verify that both denominators γ² + δ² and γi + δ are nonzero in ℂ.
  have hden_pos : (0 : ℝ) < ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) :=
    bottomRow_sq_add_sq_real_pos M
  have hsq_ne : γ ^ 2 + δ ^ 2 ≠ 0 := by
    have hcast : γ ^ 2 + δ ^ 2 = (((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) : ℂ) := by
      push_cast [γ, δ]; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hlin_ne : γ * Complex.I + δ ≠ 0 := by
    intro h0
    have hmul : (γ * Complex.I + δ) * (-γ * Complex.I + δ) = 0 := by rw [h0, zero_mul]
    have hid : (γ * Complex.I + δ) * (-γ * Complex.I + δ) = γ ^ 2 + δ ^ 2 := by
      calc (γ * Complex.I + δ) * (-γ * Complex.I + δ)
          = -(γ ^ 2) * Complex.I ^ 2 + δ ^ 2 := by ring
        _ = -(γ ^ 2) * (-1) + δ ^ 2 := by rw [Complex.I_sq]
        _ = γ ^ 2 + δ ^ 2 := by ring
    exact hsq_ne (hid.symm.trans hmul)
  -- Step 3: Cross-multiply and simplify using i² = -1 and αδ - βγ = 1.
  rw [← mul_div_assoc, mul_one, div_add_div _ _ hsq_ne hsq_ne]
  rw [div_eq_div_iff hlin_ne (mul_ne_zero hsq_ne hsq_ne)]
  calc (α * Complex.I + β) * ((γ ^ 2 + δ ^ 2) * (γ ^ 2 + δ ^ 2))
      = (γ ^ 2 + δ ^ 2) *
          ((α * Complex.I + β) * ((γ * Complex.I + δ) * (-γ * Complex.I + δ))) := by
        calc (α * Complex.I + β) * ((γ ^ 2 + δ ^ 2) * (γ ^ 2 + δ ^ 2))
            = (γ ^ 2 + δ ^ 2) *
                ((α * Complex.I + β) * (-(γ ^ 2) * Complex.I ^ 2 + δ ^ 2)) := by
              rw [Complex.I_sq]; ring
          _ = (γ ^ 2 + δ ^ 2) * ((α * Complex.I + β) *
                ((γ * Complex.I + δ) * (-γ * Complex.I + δ))) := by ring
    _ = ((β * δ + α * γ) * (γ ^ 2 + δ ^ 2) + (γ ^ 2 + δ ^ 2) * Complex.I) *
          (γ * Complex.I + δ) := by
        calc (γ ^ 2 + δ ^ 2) * ((α * Complex.I + β) *
              ((γ * Complex.I + δ) * (-γ * Complex.I + δ)))
            = (γ ^ 2 + δ ^ 2) * (γ * Complex.I + δ) *
                (-(α * γ) * Complex.I ^ 2 + (α * δ - β * γ) * Complex.I + β * δ) := by ring
          _ = (γ ^ 2 + δ ^ 2) * (γ * Complex.I + δ) *
                (-(α * γ) * (-1) + 1 * Complex.I + β * δ) := by rw [Complex.I_sq, hdet]
          _ = ((β * δ + α * γ) * (γ ^ 2 + δ ^ 2) + (γ ^ 2 + δ ^ 2) * Complex.I) *
                (γ * Complex.I + δ) := by ring

/-- Real part of $M \cdot i$ for $M \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem re_smul_I (M : SL(2, ℤ)) :
    (M • I).re =
      ((M 0 1 * M 1 1 + M 0 0 * M 1 0 : ℤ) : ℝ) / ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) := by
  rw [← coe_re, smul_I_eq M, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Imaginary part of $M \cdot i$ for $M \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem im_smul_I (M : SL(2, ℤ)) :
    (M • I).im = 1 / ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) := by
  rw [← coe_im, smul_I_eq M, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end UpperHalfPlane

end UpperHalfPlaneSection

section ModularStabilizerSection

open ModularGroup UpperHalfPlane

namespace ModularGroup

/-- Classification of the stabilizer of $i$ in $\mathrm{SL}_2(\mathbb{Z})$:
$M \cdot i = i$ if and only if $M \in \{I, -I, S, -S\}$. -/
theorem smul_I_eq_I_iff (M : SL(2, ℤ)) :
    M • I = I ↔ M = 1 ∨ M = -1 ∨ M = S ∨ M = -S := by
  constructor
  · -- Step 1: Equate real and imaginary parts of M • i = i to get integer equations.
    intro hM
    have him : (M • I).im = 1 := by rw [hM, I_im]
    have hre : (M • I).re = 0 := by rw [hM, I_re]
    rw [UpperHalfPlane.im_smul_I] at him
    rw [UpperHalfPlane.re_smul_I] at hre
    have hden_pos : (0 : ℝ) < ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) :=
      UpperHalfPlane.bottomRow_sq_add_sq_real_pos M
    have hsq_real : ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) = 1 := by
      rwa [one_div, inv_eq_one] at him
    have hsq : M 1 0 ^ 2 + M 1 1 ^ 2 = 1 := by exact_mod_cast hsq_real
    have hdot_real : ((M 0 1 * M 1 1 + M 0 0 * M 1 0 : ℤ) : ℝ) = 0 :=
      (div_eq_zero_iff.mp hre).resolve_right hden_pos.ne'
    have hdot : M 0 1 * M 1 1 + M 0 0 * M 1 0 = 0 := by exact_mod_cast hdot_real
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using M.det_coe
    -- Step 2: Case split on M 1 0 ∈ {-1, 0, 1} from M 1 0 ^ 2 + M 1 1 ^ 2 = 1.
    have h10_sq_le : M 1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (M 1 1)]
    have h10_ge : -1 ≤ M 1 0 := by nlinarith
    have h10_le : M 1 0 ≤ 1 := by nlinarith
    have h10_cases : M 1 0 = -1 ∨ M 1 0 = 0 ∨ M 1 0 = 1 := by omega
    rcases h10_cases with hc | hc | hc
    · have hd : M 1 1 = 0 := by nlinarith
      have ha : M 0 0 = 0 := by rw [hc, hd] at hdot; linarith
      have hb : M 0 1 = 1 := by rw [hc, hd] at hdet; linarith
      right; right; right
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd, coe_S]
    · have hd_sq : M 1 1 ^ 2 = 1 := by rw [hc] at hsq; linarith
      have hd_ge : -1 ≤ M 1 1 := by nlinarith
      have hd_le : M 1 1 ≤ 1 := by nlinarith
      have hd_ne : M 1 1 ≠ 0 := by
        intro h0
        rw [h0] at hd_sq
        norm_num at hd_sq
      have hd_cases : M 1 1 = -1 ∨ M 1 1 = 1 := by omega
      rcases hd_cases with hd | hd
      · have hb : M 0 1 = 0 := by rw [hc, hd] at hdot; linarith
        have ha : M 0 0 = -1 := by rw [hc, hd] at hdet; linarith
        right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      · have hb : M 0 1 = 0 := by rw [hc, hd] at hdot; linarith
        have ha : M 0 0 = 1 := by rw [hc, hd] at hdet; linarith
        left
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · have hd : M 1 1 = 0 := by nlinarith
      have ha : M 0 0 = 0 := by rw [hc, hd] at hdot; linarith
      have hb : M 0 1 = -1 := by rw [hc, hd] at hdet; linarith
      right; right; left
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd, coe_S]
  · -- Step 3: Verify directly that 1, -1, S, -S fix i.
    rintro (rfl | rfl | rfl | rfl)
    · exact one_smul SL(2, ℤ) I
    · rw [SL_neg_smul, one_smul]
    · rw [modular_S_smul, UpperHalfPlane.ext_iff, coe_mk]
      simp
    · rw [SL_neg_smul, modular_S_smul, UpperHalfPlane.ext_iff, coe_mk]
      simp

/-- The four elements $1, -1, S, -S \in \mathrm{SL}_2(\mathbb{Z})$ are pairwise distinct, so the
finset $\{1, -1, S, -S\}$ has cardinality $4$. -/
theorem card_stabilizer_I_finset :
    ({1, -1, S, -S} : Finset SL(2, ℤ)).card = 4 := by
  decide

/-- The stabilizer of $i$ in $\mathrm{SL}_2(\mathbb{Z})$ has cardinality $4$. -/
theorem natCard_stabilizer_I :
    Nat.card (MulAction.stabilizer SL(2, ℤ) I) = 4 := by
  have heq : (MulAction.stabilizer SL(2, ℤ) I : Set SL(2, ℤ)) =
      (({1, -1, S, -S} : Finset SL(2, ℤ)) : Set SL(2, ℤ)) := by
    ext M
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_I_eq_I_iff]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [← SetLike.coe_sort_coe, heq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_stabilizer_I_finset]

/-- Characterization of the fiber $\{M \in \mathrm{SL}_2(\mathbb{Z}) : M \cdot i = M_0 \cdot i\}$
over a point $M_0 \cdot i$ in the $\mathrm{SL}_2(\mathbb{Z})$-orbit of $i$. -/
theorem mem_fiber_smul_I_iff (M₀ M : SL(2, ℤ)) :
    M • I = M₀ • I ↔ M = M₀ ∨ M = -M₀ ∨ M = M₀ * S ∨ M = -(M₀ * S) := by
  have h1 : M • I = M₀ • I ↔ (M₀⁻¹ * M) • I = I := by
    rw [mul_smul, inv_smul_eq_iff, eq_comm]
  rw [h1, smul_I_eq_I_iff]
  constructor
  · rintro (h | h | h | h)
    · left; calc M = M₀ * (M₀⁻¹ * M) := by group
        _ = M₀ := by rw [h, mul_one]
    · right; left; calc M = M₀ * (M₀⁻¹ * M) := by group
        _ = -M₀ := by rw [h, mul_neg_one]
    · right; right; left; calc M = M₀ * (M₀⁻¹ * M) := by group
        _ = M₀ * S := by rw [h]
    · right; right; right; calc M = M₀ * (M₀⁻¹ * M) := by group
        _ = -(M₀ * S) := by rw [h, mul_neg]
  · rintro (rfl | rfl | rfl | rfl)
    · left; simp
    · right; left; simp
    · right; right; left; simp
    · right; right; right; simp

private lemma fiber_smul_I_eq_finset (M₀ : SL(2, ℤ)) :
    {M : SL(2, ℤ) | M • I = M₀ • I} =
      (({M₀, -M₀, M₀ * S, -(M₀ * S)} : Finset SL(2, ℤ)) : Set SL(2, ℤ)) := by
  ext M
  rw [Set.mem_ofPred_eq, mem_fiber_smul_I_iff]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]

private lemma fiber_smul_I_eq_empty_of_notMem_orbit {τ : ℍ}
    (hτ : τ ∉ MulAction.orbit SL(2, ℤ) I) :
    {M : SL(2, ℤ) | M • I = τ} = ∅ := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ hτ ⟨M, h⟩

/-- Every point $\tau$ in the $\mathrm{SL}_2(\mathbb{Z})$-orbit of $i$ has finite fiber
$\{M \in \mathrm{SL}_2(\mathbb{Z}) : M \cdot i = \tau\}$ of cardinality $4$. -/
theorem card_fiber_smul_I {τ : ℍ} (hτ : τ ∈ MulAction.orbit SL(2, ℤ) I) :
    Set.ncard {M : SL(2, ℤ) | M • I = τ} = 4 := by
  obtain ⟨M₀, rfl⟩ := hτ
  have himg : ({M₀, -M₀, M₀ * S, -(M₀ * S)} : Finset SL(2, ℤ)) =
      ({1, -1, S, -S} : Finset SL(2, ℤ)).image (M₀ * ·) := by
    ext M
    simp [eq_comm, mul_neg]
  rw [fiber_smul_I_eq_finset M₀, Set.ncard_coe_finset, himg,
    Finset.card_image_of_injective _ (mul_right_injective M₀), card_stabilizer_I_finset]

/-- Subtype cardinality version of `ModularGroup.card_fiber_smul_I`. -/
theorem natCard_fiber_smul_I {τ : ℍ} (hτ : τ ∈ MulAction.orbit SL(2, ℤ) I) :
    Nat.card {M : SL(2, ℤ) // M • I = τ} = 4 := by
  change Nat.card ↥{M : SL(2, ℤ) | M • I = τ} = 4
  rw [Nat.card_coe_set_eq]
  exact card_fiber_smul_I hτ

/-- For every $\tau \in \mathbb{H}$, the fiber
$\{M \in \mathrm{SL}_2(\mathbb{Z}) : M \cdot i = \tau\}$ is finite. -/
theorem finite_fiber_smul_I (τ : ℍ) :
    Set.Finite {M : SL(2, ℤ) | M • I = τ} := by
  by_cases hτ : τ ∈ MulAction.orbit SL(2, ℤ) I
  · obtain ⟨M₀, rfl⟩ := hτ
    rw [fiber_smul_I_eq_finset M₀]
    exact Finset.finite_toSet _
  · rw [fiber_smul_I_eq_empty_of_notMem_orbit hτ]
    exact Set.finite_empty

/-- For every $\tau \in \mathbb{H}$, the fiber
$\{M \in \mathrm{SL}_2(\mathbb{Z}) : M \cdot i = \tau\}$ has cardinality at most $4$. -/
theorem ncard_fiber_smul_I_le_four (τ : ℍ) :
    Set.ncard {M : SL(2, ℤ) | M • I = τ} ≤ 4 := by
  by_cases hτ : τ ∈ MulAction.orbit SL(2, ℤ) I
  · exact (card_fiber_smul_I hτ).le
  · rw [fiber_smul_I_eq_empty_of_notMem_orbit hτ, Set.ncard_empty]
    omega

end ModularGroup

end ModularStabilizerSection

/-! ### Bézout Shift into $|\mathrm{Re}(M \cdot i)| < 1$ -/

section BezoutIntSection

namespace Int

/-- Given coprime integers $\gamma, \delta \in \mathbb{Z}$ (`Int.gcd γ δ = 1`), there exist
$\alpha, \beta \in \mathbb{Z}$ with $\alpha\delta - \beta\gamma = 1$ and
$2 |\beta\delta + \alpha\gamma| \le \gamma^2 + \delta^2$. -/
theorem exists_bezout_two_mul_abs_dot_le_normSq {γ δ : ℤ} (hcop : Int.gcd γ δ = 1) :
    ∃ α β : ℤ, α * δ - β * γ = 1 ∧ 2 * |β * δ + α * γ| ≤ γ ^ 2 + δ ^ 2 := by
  -- Step 1: Extract an initial Bézout pair (α₀, β₀) with α₀ δ - β₀ γ = 1.
  have hgcd : (Int.gcd γ δ : ℤ) = γ * Int.gcdA γ δ + δ * Int.gcdB γ δ :=
    Int.gcd_eq_gcd_ab γ δ
  rw [hcop, Nat.cast_one] at hgcd
  set α₀ : ℤ := Int.gcdB γ δ
  set β₀ : ℤ := -Int.gcdA γ δ
  have hdet₀ : α₀ * δ - β₀ * γ = 1 := by
    calc α₀ * δ - β₀ * γ
        = γ * Int.gcdA γ δ + δ * Int.gcdB γ δ := by dsimp only [α₀, β₀]; ring
      _ = 1 := hgcd.symm
  -- Step 2: Reduce β₀ δ + α₀ γ modulo D := γ² + δ² ≥ 1 and pick the nearest multiple of D.
  set D : ℤ := γ ^ 2 + δ ^ 2
  have hD : 1 ≤ D := one_le_sq_add_sq_of_bezout hdet₀
  set S₀ : ℤ := β₀ * δ + α₀ * γ
  set r : ℤ := S₀ % D
  have hr0 : 0 ≤ r := Int.emod_nonneg S₀ (by omega)
  have hrD : r < D := Int.emod_lt_of_pos S₀ (by omega)
  have hmod : S₀ + (-(S₀ / D)) * D = r := by
    have h := Int.emod_def S₀ D
    linarith
  by_cases hhalf : 2 * r ≤ D
  · set k : ℤ := -(S₀ / D)
    refine ⟨α₀ + k * γ, β₀ + k * δ, ?_, ?_⟩
    · calc (α₀ + k * γ) * δ - (β₀ + k * δ) * γ
          = α₀ * δ - β₀ * γ := by ring
        _ = 1 := hdet₀
    · have hsum : (β₀ + k * δ) * δ + (α₀ + k * γ) * γ = r := by
        calc (β₀ + k * δ) * δ + (α₀ + k * γ) * γ
            = S₀ + k * D := by dsimp only [S₀, D]; ring
          _ = r := hmod
      rw [hsum, abs_of_nonneg hr0]
      exact hhalf
  · set k : ℤ := -(S₀ / D) - 1
    refine ⟨α₀ + k * γ, β₀ + k * δ, ?_, ?_⟩
    · calc (α₀ + k * γ) * δ - (β₀ + k * δ) * γ
          = α₀ * δ - β₀ * γ := by ring
        _ = 1 := hdet₀
    · have hsum : (β₀ + k * δ) * δ + (α₀ + k * γ) * γ = r - D := by
        calc (β₀ + k * δ) * δ + (α₀ + k * γ) * γ
            = (S₀ + (-(S₀ / D)) * D) - D := by dsimp only [k, S₀, D]; ring
          _ = r - D := by rw [hmod]
      rw [hsum, abs_of_neg (by omega)]
      omega

/-- Given coprime integers $\gamma, \delta \in \mathbb{Z}$ (`Int.gcd γ δ = 1`), there exist
$\alpha, \beta \in \mathbb{Z}$ with $\alpha\delta - \beta\gamma = 1$ and
$|\beta\delta + \alpha\gamma| < \gamma^2 + \delta^2$. -/
theorem exists_bezout_abs_dot_lt_normSq {γ δ : ℤ} (hcop : Int.gcd γ δ = 1) :
    ∃ α β : ℤ, α * δ - β * γ = 1 ∧ |β * δ + α * γ| < γ ^ 2 + δ ^ 2 := by
  obtain ⟨α, β, hdet, hle⟩ := exists_bezout_two_mul_abs_dot_le_normSq hcop
  have hD : 1 ≤ γ ^ 2 + δ ^ 2 := one_le_sq_add_sq_of_bezout hdet
  exact ⟨α, β, hdet, by omega⟩

end Int

end BezoutIntSection

section BezoutModularSection

open UpperHalfPlane

namespace ModularGroup

/-- For any coprime integers $\gamma, \delta \in \mathbb{Z}$, there exists
$M \in \mathrm{SL}_2(\mathbb{Z})$ with bottom row $(\gamma, \delta)$ and
$|\mathrm{Re}(M \cdot i)| \le 1 / 2$. -/
theorem exists_smul_I_abs_re_le_half {γ δ : ℤ} (hcop : Int.gcd γ δ = 1) :
    ∃ M : SL(2, ℤ), M 1 0 = γ ∧ M 1 1 = δ ∧ |(M • I).re| ≤ 1 / 2 := by
  obtain ⟨α, β, hdet, hbound⟩ := Int.exists_bezout_two_mul_abs_dot_le_normSq hcop
  let M : SL(2, ℤ) :=
    ⟨Matrix.of ![![α, β], ![γ, δ]], by simpa [Matrix.det_fin_two] using hdet⟩
  refine ⟨M, rfl, rfl, ?_⟩
  rw [UpperHalfPlane.re_smul_I]
  have hden_pos : (0 : ℝ) < ((γ ^ 2 + δ ^ 2 : ℤ) : ℝ) := by
    simpa [M] using UpperHalfPlane.bottomRow_sq_add_sq_real_pos M
  have hM00 : M 0 0 = α := rfl
  have hM01 : M 0 1 = β := rfl
  have hM10 : M 1 0 = γ := rfl
  have hM11 : M 1 1 = δ := rfl
  rw [hM00, hM01, hM10, hM11, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hboundR : 2 * |((β * δ + α * γ : ℤ) : ℝ)| ≤ ((γ ^ 2 + δ ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast hbound
  linarith

/-- For any coprime integers $\gamma, \delta \in \mathbb{Z}$, there exists
$M \in \mathrm{SL}_2(\mathbb{Z})$ with bottom row $(\gamma, \delta)$ and
$|\mathrm{Re}(M \cdot i)| < 1$. -/
theorem exists_smul_I_abs_re_lt_one {γ δ : ℤ} (hcop : Int.gcd γ δ = 1) :
    ∃ M : SL(2, ℤ), M 1 0 = γ ∧ M 1 1 = δ ∧ |(M • I).re| < 1 := by
  obtain ⟨M, hγ, hδ, hhalf⟩ := exists_smul_I_abs_re_le_half hcop
  exact ⟨M, hγ, hδ, lt_of_le_of_lt hhalf (by norm_num)⟩

end ModularGroup

end BezoutModularSection

/-! ### Dyadic Coprime Lattice Counts and Harmonic-Weight Lower Bounds -/

namespace Nat

/-- By the involution $\delta \mapsto \gamma - \delta$ on coprime residues modulo $\gamma \ge 1$,
at least $\varphi(\gamma) / 2$ integers $\delta \in \{1, \dots, \gamma\}$ satisfy
$\gamma \le 2\delta$ and $\gcd(\gamma, \delta) = 1$. -/
theorem card_filter_coprime_Icc_ge_half_totient {γ : ℕ} (hγ : 1 ≤ γ) :
    γ.totient ≤ 2 * ((Finset.Icc 1 γ).filter fun δ ↦ γ ≤ 2 * δ ∧ Nat.Coprime γ δ).card := by
  rcases eq_or_lt_of_le hγ with rfl | hγ2
  · decide
  let S : Finset ℕ := (Finset.Icc 1 (γ - 1)).filter fun δ ↦ Nat.Coprime γ δ
  let A : Finset ℕ := (Finset.Icc 1 γ).filter fun δ ↦ γ ≤ 2 * δ ∧ Nat.Coprime γ δ
  let B : Finset ℕ := (Finset.Icc 1 (γ - 1)).filter fun δ ↦ 2 * δ < γ ∧ Nat.Coprime γ δ
  have hS_eq : S = (Finset.range γ).filter fun δ ↦ Nat.Coprime γ δ := by
    ext δ
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hcop⟩
      exact ⟨by omega, hcop⟩
    · rintro ⟨hlt, hcop⟩
      have hne0 : δ ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at hcop
        omega
      exact ⟨⟨by omega, by omega⟩, hcop⟩
  have hS_card : S.card = γ.totient := by
    rw [hS_eq, Nat.totient_eq_card_coprime]
  have hB_le_A : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun δ ↦ γ - δ) (fun δ hδ ↦ ?_) (fun δ₁ h₁ δ₂ h₂ h ↦ ?_)
    · simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hδ
      rcases hδ with ⟨⟨h1, _⟩, h2δ, hcop⟩
      have hcop' : Nat.Coprime γ (γ - δ) := by
        rw [Nat.coprime_comm] at hcop ⊢
        exact (Nat.coprime_self_sub_left (by omega : δ ≤ γ)).mpr hcop
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega, hcop'⟩
    · simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
      dsimp only at h
      omega
  have hS_le : S.card ≤ A.card + B.card := by
    have hsub : S ⊆ A ∪ B := by
      intro δ hδ
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hδ
      rcases hδ with ⟨⟨h1, hle⟩, hcop⟩
      by_cases h2 : γ ≤ 2 * δ
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩,
          h2, hcop⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩,
          by omega, hcop⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  rw [← hS_card]
  change S.card ≤ 2 * A.card
  omega

private lemma sum_Ioc_eq_sum_Icc_sub_real (f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ q ∈ Finset.Ioc A B, f q = ∑ q ∈ Finset.Icc 1 B, f q - ∑ q ∈ Finset.Icc 1 A, f q := by
  have hunion : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hq1 hq2
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma tendsto_floor_sqrt_mul_atTop {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun X : ℝ ↦ ⌊Real.sqrt (α * X)⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  refine ⟨(N : ℝ) ^ 2 / α, fun X hX ↦ ?_⟩
  have hle : (N : ℝ) ^ 2 ≤ α * X := (div_le_iff₀' hα).mp hX
  have hsqrt : (N : ℝ) ≤ Real.sqrt (α * X) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt hle
  exact Nat.le_floor hsqrt

private lemma tendsto_floor_sqrt_mul_sq_div {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun X : ℝ ↦ (⌊Real.sqrt (α * X)⌋₊ : ℝ) ^ 2 / X) Filter.atTop (nhds α) := by
  have hsqrt_top : Filter.Tendsto (fun X : ℝ ↦ Real.sqrt (α * X)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
  have hinv_zero : Filter.Tendsto (fun X : ℝ ↦ (Real.sqrt (α * X))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hratio : Filter.Tendsto (fun X : ℝ ↦ (⌊Real.sqrt (α * X)⌋₊ : ℝ) / Real.sqrt (α * X))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hinv_zero) tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      have hs : 0 < Real.sqrt (α * X) := Real.sqrt_pos.mpr (mul_pos hα hX)
      have hlt := Nat.lt_floor_add_one (Real.sqrt (α * X))
      rw [le_div_iff₀ hs, sub_mul, one_mul, inv_mul_cancel₀ hs.ne']
      linarith
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      have hs : 0 < Real.sqrt (α * X) := Real.sqrt_pos.mpr (mul_pos hα hX)
      exact (div_le_one hs).mpr (Nat.floor_le hs.le)
  have hsq : Filter.Tendsto (fun X : ℝ ↦ ((⌊Real.sqrt (α * X)⌋₊ : ℝ) / Real.sqrt (α * X)) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using hratio.pow 2
  have hmul : Filter.Tendsto
      (fun X : ℝ ↦ α * ((⌊Real.sqrt (α * X)⌋₊ : ℝ) / Real.sqrt (α * X)) ^ 2)
      Filter.atTop (nhds α) := by
    simpa using hsq.const_mul α
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  have hsq_eq : (Real.sqrt (α * X)) ^ 2 = α * X := Real.sq_sqrt (mul_pos hα hX).le
  rw [div_pow, hsq_eq]
  field_simp [hα.ne', hX.ne']

/-- Asymptotic limit for the Euler-totient sum over the dyadic range
$\sqrt{\frac{4}{5} X} < \gamma \le \sqrt{X}$:
$$\lim_{X \to \infty} \frac{1}{X}
\sum_{\lfloor \sqrt{4X/5} \rfloor < \gamma \le \lfloor \sqrt{X} \rfloor}
\varphi(\gamma) = \frac{3}{5\pi^2}.$$ -/
theorem tendsto_sum_totient_Ioc_dyadic_div :
    Filter.Tendsto
      (fun X : ℝ ↦
        (∑ γ ∈ Finset.Ioc ⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊ ⌊Real.sqrt X⌋₊, (γ.totient : ℝ)) / X)
      Filter.atTop (nhds (3 / (5 * Real.pi ^ 2))) := by
  -- Step 1: Compose Mertens's totient asymptotic with the upper and lower floor-sqrt endpoints.
  have hB_top : Filter.Tendsto (fun X : ℝ ↦ ⌊Real.sqrt X⌋₊) Filter.atTop Filter.atTop := by
    simpa using tendsto_floor_sqrt_mul_atTop one_pos
  have hA_top : Filter.Tendsto (fun X : ℝ ↦ ⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊)
      Filter.atTop Filter.atTop :=
    tendsto_floor_sqrt_mul_atTop (by norm_num)
  have hTB : Filter.Tendsto
      (fun X : ℝ ↦ (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (q.totient : ℝ)) /
        (⌊Real.sqrt X⌋₊ : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) :=
    Nat.tendsto_sum_totient_div_sq.comp hB_top
  have hTA : Filter.Tendsto
      (fun X : ℝ ↦ (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊, (q.totient : ℝ)) /
        (⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊ : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) :=
    Nat.tendsto_sum_totient_div_sq.comp hA_top
  have hBsq : Filter.Tendsto (fun X : ℝ ↦ (⌊Real.sqrt X⌋₊ : ℝ) ^ 2 / X) Filter.atTop (nhds 1) := by
    simpa using tendsto_floor_sqrt_mul_sq_div one_pos
  have hAsq : Filter.Tendsto (fun X : ℝ ↦ (⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊ : ℝ) ^ 2 / X)
      Filter.atTop (nhds (4 / 5 : ℝ)) :=
    tendsto_floor_sqrt_mul_sq_div (by norm_num)
  -- Step 2: Combine the two prefix limits and match with the Ioc sum for X ≥ 5/4.
  have hdiff : Filter.Tendsto
      (fun X : ℝ ↦
        ((∑ q ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (q.totient : ℝ)) / (⌊Real.sqrt X⌋₊ : ℝ) ^ 2) *
          ((⌊Real.sqrt X⌋₊ : ℝ) ^ 2 / X) -
        ((∑ q ∈ Finset.Icc 1 ⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊, (q.totient : ℝ)) /
          (⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊ : ℝ) ^ 2) *
          ((⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊ : ℝ) ^ 2 / X))
      Filter.atTop (nhds (3 / (5 * Real.pi ^ 2))) := by
    have hlim : (3 / Real.pi ^ 2) * 1 - (3 / Real.pi ^ 2) * (4 / 5 : ℝ) =
        3 / (5 * Real.pi ^ 2) := by
      ring
    rw [← hlim]
    exact (hTB.mul hBsq).sub (hTA.mul hAsq)
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (5 / 4 : ℝ)] with X hX
  set B : ℕ := ⌊Real.sqrt X⌋₊
  set A : ℕ := ⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor <| by
    rw [Nat.cast_one, Real.one_le_sqrt]; linarith
  have hA1 : 1 ≤ A := Nat.le_floor <| by
    rw [Nat.cast_one, Real.one_le_sqrt]; linarith
  have hAB : A ≤ B := Nat.floor_le_floor (Real.sqrt_le_sqrt (by linarith))
  rw [sum_Ioc_eq_sum_Icc_sub_real _ hAB]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (∑ q ∈ Finset.Icc 1 B, (q.totient : ℝ)) / (B : ℝ) ^ 2 * ((B : ℝ) ^ 2 / X) -
      (∑ q ∈ Finset.Icc 1 A, (q.totient : ℝ)) / (A : ℝ) ^ 2 * ((A : ℝ) ^ 2 / X) =
    (∑ q ∈ Finset.Icc 1 B, (q.totient : ℝ) - ∑ q ∈ Finset.Icc 1 A, (q.totient : ℝ)) / X
  field_simp

/-- Dyadic block coprime lattice count lower bound: there exist $c > 0$ and $X_0 \ge 1$ such that
for every $X \ge X_0$, the number of coprime pairs $(\gamma, \delta) \in \mathbb{N}^2$ with
$1 \le \gamma, \delta \le \lfloor \sqrt{X} \rfloor$ and $X \le \gamma^2 + \delta^2 \le 2X$ is
at least $c X$. -/
theorem card_coprime_sq_sum_Icc_ge :
    ∃ c > 0, ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      c * X ≤
        (((Finset.Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt X⌋₊).filter
          (fun p ↦ X ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ∧
            (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * X ∧ Nat.Coprime p.1 p.2)).card : ℝ) := by
  -- Step 1: Fix X₁ above which the dyadic totient sum exceeds 3 / (10 * π²) * X.
  have hlt : 3 / (10 * Real.pi ^ 2) < 3 / (5 * Real.pi ^ 2) := by
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have hev := tendsto_sum_totient_Ioc_dyadic_div.eventually (eventually_ge_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  refine ⟨3 / (20 * Real.pi ^ 2), by positivity, max 1 X₁, le_max_left _ _, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := by linarith [le_max_left (1 : ℝ) X₁]
  have htot := hX₁ X ((le_max_right (1 : ℝ) X₁).trans hX)
  -- Step 2: Embed the wedge {γ ∈ (P, Q], γ/2 ≤ δ ≤ γ, gcd(γ, δ) = 1} into the dyadic annulus B.
  set Q : ℕ := ⌊Real.sqrt X⌋₊
  set P : ℕ := ⌊Real.sqrt ((4 / 5 : ℝ) * X)⌋₊
  set B : Finset (ℕ × ℕ) := (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter
    (fun p ↦ X ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ∧
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * X ∧ Nat.Coprime p.1 p.2)
  let L : ℕ → Finset ℕ := fun γ ↦
    (Finset.Icc 1 γ).filter (fun δ ↦ γ ≤ 2 * δ ∧ Nat.Coprime γ δ)
  let F : Finset (ℕ × ℕ) :=
    (Finset.Ioc P Q).biUnion (fun γ ↦ (L γ).image (γ, ·))
  have hF_sub : F ⊆ B := by
    intro p hmem
    rcases p with ⟨γ, δ⟩
    simp only [F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioc, L, Finset.mem_filter,
      Finset.mem_Icc] at hmem
    obtain ⟨γ', ⟨hPγ, hγQ⟩, δ', ⟨⟨hδ1, hδγ⟩, h2δ, hcop⟩, h_eq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
    have hγ1 : 1 ≤ γ' := by omega
    have hδQ : δ' ≤ Q := hδγ.trans hγQ
    have hγR : (γ' : ℝ) ≤ Real.sqrt X := (Nat.le_floor_iff (Real.sqrt_nonneg X)).mp hγQ
    have hδR : (δ' : ℝ) ≤ (γ' : ℝ) := Nat.cast_le.mpr hδγ
    have hγ_low : Real.sqrt ((4 / 5 : ℝ) * X) < (γ' : ℝ) :=
      (Nat.floor_lt (Real.sqrt_nonneg _)).mp hPγ
    have hγ_sq_low : (4 / 5 : ℝ) * X < (γ' : ℝ) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((4 / 5 : ℝ) * X)]) hγ_low
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have hγ_sq_hi : (γ' : ℝ) ^ 2 ≤ X := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg γ') hγR 2
      rwa [Real.sq_sqrt hXpos.le] at hsq
    have hhalf_δ : (γ' : ℝ) ≤ 2 * (δ' : ℝ) := by exact_mod_cast h2δ
    have hsum_low : X ≤ (γ' : ℝ) ^ 2 + (δ' : ℝ) ^ 2 := by nlinarith
    have hsum_hi : (γ' : ℝ) ^ 2 + (δ' : ℝ) ^ 2 ≤ 2 * X := by nlinarith
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hγ1, hγQ⟩, ⟨hδ1, hδQ⟩⟩, hsum_low, hsum_hi, hcop⟩
  -- Step 3: Lower-bound |B| ≥ |F| = ∑ |(L γ)| ≥ (1/2) ∑ φ(γ) ≥ (3 / (20 π²)) X.
  have hF_card : F.card = ∑ γ ∈ Finset.Ioc P Q, (L γ).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun γ _ ↦ Finset.card_image_of_injective _ ?_
      intro a b hab
      exact (Prod.mk.inj hab).2
    · intro γ₁ _ γ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h_eq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj h_eq).1.symm
  have hsum_tot : ∑ γ ∈ Finset.Ioc P Q, (γ.totient : ℝ) ≤ 2 * (B.card : ℝ) := by
    calc ∑ γ ∈ Finset.Ioc P Q, (γ.totient : ℝ)
        ≤ ∑ γ ∈ Finset.Ioc P Q, (2 * ((L γ).card : ℝ)) := by
          refine Finset.sum_le_sum fun γ hγ ↦ ?_
          have hγ1 : 1 ≤ γ := by
            have := (Finset.mem_Ioc.mp hγ).1
            omega
          exact_mod_cast card_filter_coprime_Icc_ge_half_totient hγ1
      _ = 2 * (F.card : ℝ) := by
          rw [← Finset.mul_sum, hF_card, Nat.cast_sum]
      _ ≤ 2 * (B.card : ℝ) := by gcongr
  rw [le_div_iff₀ hXpos] at htot
  have hhalf : 3 / (20 * Real.pi ^ 2) * X = (3 / (10 * Real.pi ^ 2) * X) / 2 := by ring
  linarith

/-- Harmonic-weight lower bound for coprime positive integer pairs inside the quarter disk
$\gamma^2 + \delta^2 \le X$: there exist $c > 0$ and $X_0 \ge 2$ such that for all $X \ge X_0$,
$$c \log X \le \sum_{\substack{1 \le \gamma, \delta \le \lfloor\sqrt{X}\rfloor \\
\gamma^2 + \delta^2 \le X,\ \gcd(\gamma, \delta) = 1}} \frac{1}{\gamma^2 + \delta^2}.$$ -/
theorem sum_inv_sq_add_sq_coprime_ge_log :
    ∃ c > 0, ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      c * Real.log X ≤
        ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt X⌋₊).filter
            (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X ∧ Nat.Coprime p.1 p.2),
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
  -- Step 1: Choose base dyadic index K₀' with 4^{K₀'} ≥ X₁ and threshold X₀ ≥ 64.
  obtain ⟨c₁, hc₁, X₁, _, hblock⟩ := card_coprime_sq_sum_Icc_ge
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt X₁ (by norm_num : (1 : ℝ) < 4)
  set K₀' : ℕ := max K₀ 1
  have hK₀_ge : X₁ ≤ (4 : ℝ) ^ K₀' :=
    hK₀.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left K₀ 1))
  set X₀ : ℝ := max 64 (2 * (4 : ℝ) ^ (2 * K₀' + 4))
  refine ⟨c₁ / (8 * Real.log 4), by positivity, X₀, le_trans (by norm_num) (le_max_left _ _),
    fun X hX ↦ ?_⟩
  have hX64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hXpow : 2 * (4 : ℝ) ^ (2 * K₀' + 4) ≤ X := (le_max_right _ _).trans hX
  set M : ℕ := ⌊X / 2⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by linarith)
  set K : ℕ := Nat.log 4 M
  have h4K_le : 4 ^ K ≤ M := Nat.pow_log_le_self 4 (by omega : M ≠ 0)
  have hM_lt : M < 4 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h2_4K_le : 2 * (4 : ℝ) ^ K ≤ X := by
    have hR : (4 : ℝ) ^ K ≤ (M : ℝ) := by exact_mod_cast h4K_le
    have hMR : (M : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
    linarith
  have hX_lt : X < 2 * (4 : ℝ) ^ (K + 1) := by
    have hMR : X / 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
    have hR : (M : ℝ) + 1 ≤ (4 : ℝ) ^ (K + 1) := by exact_mod_cast hM_lt
    linarith
  have hK_ge : 2 * K₀' + 4 ≤ K := by
    have hlt_pow : (4 : ℝ) ^ (2 * K₀' + 4) < (4 : ℝ) ^ (K + 1) := by linarith
    have hlt_nat : 4 ^ (2 * K₀' + 4) < 4 ^ (K + 1) := by exact_mod_cast hlt_pow
    have hexp : 2 * K₀' + 4 < K + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp hlt_nat
    omega
  have hK₀K : K₀' ≤ K := by omega
  -- Step 2: Partition the quarter disk into disjoint dyadic blocks B k for K₀' ≤ k ≤ K.
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt X⌋₊).filter
      (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X ∧ Nat.Coprime p.1 p.2)
  let B : ℕ → Finset (ℕ × ℕ) := fun k ↦
    (Finset.Icc 1 ⌊Real.sqrt ((4 : ℝ) ^ k)⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt ((4 : ℝ) ^ k)⌋₊).filter
      (fun p ↦ (4 : ℝ) ^ k ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ∧
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * (4 : ℝ) ^ k ∧ Nat.Coprime p.1 p.2)
  have hB_sub : ∀ k ∈ Finset.Icc K₀' K, B k ⊆ S := by
    intro k hk p hp
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have h4k_le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hkK
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hp11, _⟩, ⟨hp21, _⟩⟩, _, hsum_hi, hcop⟩
    have hsum_X : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X := by linarith
    have hp1_X : p.1 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor <| by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]
      nlinarith
    have hp2_X : p.2 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor <| by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]
      nlinarith
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hp11, hp1_X⟩, ⟨hp21, hp2_X⟩⟩, hsum_X, hcop⟩
  have hB_disj : Set.PairwiseDisjoint (Finset.Icc K₀' K : Set ℕ) B := by
    intro k₁ hk₁ k₂ hk₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hk₂ hk₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [B, Finset.mem_filter] at hp₁ hp₂
    have hpow : (4 : ℝ) ^ (k₁ + 1) ≤ (4 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
    have h4 : 2 * (4 : ℝ) ^ k₁ < (4 : ℝ) ^ (k₁ + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 4) k₁]
    linarith [hp₁.2.2.1, hp₂.2.1]
  have hbi_sub : (Finset.Icc K₀' K).biUnion B ⊆ S := Finset.biUnion_subset.mpr hB_sub
  have hsum_ge : ∑ k ∈ Finset.Icc K₀' K, ∑ p ∈ B k, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ≤
      ∑ p ∈ S, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_biUnion hB_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun _ _ _ ↦ by positivity
  -- Step 3: Each dyadic block contributes ≥ c₁ / 2, and (K - K₀' + 1) ≥ K / 2 ≫ log X.
  have hblock_sum : ∀ k ∈ Finset.Icc K₀' K,
      c₁ / 2 ≤ ∑ p ∈ B k, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
    intro k hk
    have hk_ge : K₀' ≤ k := (Finset.mem_Icc.mp hk).1
    have h4k_ge : X₁ ≤ (4 : ℝ) ^ k :=
      hK₀_ge.trans (pow_le_pow_right₀ (by norm_num) hk_ge)
    have hcard := hblock ((4 : ℝ) ^ k) h4k_ge
    have hterm : ∀ p ∈ B k, (2 * (4 : ℝ) ^ k)⁻¹ ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp.1.1.1
      exact inv_anti₀ (by positivity) hp.2.2.1
    calc c₁ / 2
        = (c₁ * (4 : ℝ) ^ k) * (2 * (4 : ℝ) ^ k)⁻¹ := by field_simp
      _ ≤ ((B k).card : ℝ) * (2 * (4 : ℝ) ^ k)⁻¹ := by gcongr
      _ = ∑ _ ∈ B k, (2 * (4 : ℝ) ^ k)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B k, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
  have hblocks_ge : ((K - K₀' + 1 : ℕ) : ℝ) * (c₁ / 2) ≤
      ∑ p ∈ S, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
    have hcard_Icc : (Finset.Icc K₀' K).card = K - K₀' + 1 := by
      rw [Nat.card_Icc]
      omega
    calc ((K - K₀' + 1 : ℕ) : ℝ) * (c₁ / 2)
        = ∑ _ ∈ Finset.Icc K₀' K, (c₁ / 2) := by
          rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc K₀' K, ∑ p ∈ B k, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hblock_sum
      _ ≤ ∑ p ∈ S, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := hsum_ge
  have hlog_le : Real.log X ≤ 2 * (K : ℝ) * Real.log 4 := by
    have hlog_X : Real.log X ≤ Real.log (2 * (4 : ℝ) ^ (K + 1)) :=
      Real.log_le_log (by linarith) hX_lt.le
    have hle8 : 2 * (4 : ℝ) ^ (K + 1) ≤ (4 : ℝ) ^ (K + 2) := by
      rw [pow_succ _ (K + 1)]; linarith [pow_pos (by norm_num : (0 : ℝ) < 4) (K + 1)]
    have hlog_pow : Real.log (2 * (4 : ℝ) ^ (K + 1)) ≤ ((K + 2 : ℕ) : ℝ) * Real.log 4 := by
      calc Real.log (2 * (4 : ℝ) ^ (K + 1))
          ≤ Real.log ((4 : ℝ) ^ (K + 2)) := Real.log_le_log (by positivity) hle8
        _ = ((K + 2 : ℕ) : ℝ) * Real.log 4 := by rw [Real.log_pow]
    have hK2 : ((K + 2 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      have : K ≥ 4 := by omega
      exact_mod_cast (by omega : K + 2 ≤ 2 * K)
    calc Real.log X
        ≤ ((K + 2 : ℕ) : ℝ) * Real.log 4 := hlog_X.trans hlog_pow
      _ ≤ 2 * (K : ℝ) * Real.log 4 := by gcongr
  have hK_half : (K : ℝ) / 2 ≤ ((K - K₀' + 1 : ℕ) : ℝ) := by
    have hnat : K ≤ 2 * (K - K₀' + 1) := by omega
    have hreal : (K : ℝ) ≤ 2 * ((K - K₀' + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc c₁ / (8 * Real.log 4) * Real.log X
      ≤ c₁ / (8 * Real.log 4) * (2 * (K : ℝ) * Real.log 4) := by gcongr
    _ = ((K : ℝ) / 2) * (c₁ / 2) := by field_simp; ring
    _ ≤ ((K - K₀' + 1 : ℕ) : ℝ) * (c₁ / 2) := by gcongr
    _ ≤ ∑ p ∈ S, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := hblocks_ge

end Nat

namespace Int

/-- Signed-lattice version of `Nat.card_coprime_sq_sum_Icc_ge` over
$\mathbb{Z} \times \mathbb{Z}$ with `Int.gcd p.1 p.2 = 1`. -/
theorem card_coprime_sq_sum_Icc_ge :
    ∃ c > 0, ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      c * X ≤
        (((Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊ ×ˢ
            Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊).filter
          (fun p ↦ X ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ∧
            (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * X ∧ Int.gcd p.1 p.2 = 1)).card : ℝ) := by
  obtain ⟨c, hc, X₀, hX₀, hbound⟩ := Nat.card_coprime_sq_sum_Icc_ge
  refine ⟨c, hc, X₀, hX₀, fun X hX ↦ (hbound X hX).trans ?_⟩
  norm_cast
  refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1 : ℤ), (p.2 : ℤ)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hp11, hp1Q⟩, ⟨hp21, hp2Q⟩⟩, hlo, hhi, hcop⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_, ?_⟩
    · simpa using hlo
    · simpa using hhi
    · simpa [Int.gcd] using hcop
  · exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst h)) (Int.ofNat.inj (congrArg Prod.snd h))

/-- Signed-lattice version of `Nat.sum_inv_sq_add_sq_coprime_ge_log` over
$\mathbb{Z} \times \mathbb{Z}$ with `Int.gcd p.1 p.2 = 1`. -/
theorem sum_inv_sq_add_sq_coprime_ge_log :
    ∃ c > 0, ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      c * Real.log X ≤
        ∑ p ∈ (Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊ ×ˢ
            Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊).filter
            (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X ∧ Int.gcd p.1 p.2 = 1),
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := by
  obtain ⟨c, hc, X₀, hX₀, hbound⟩ := Nat.sum_inv_sq_add_sq_coprime_ge_log
  refine ⟨c, hc, X₀, hX₀, fun X hX ↦ (hbound X hX).trans ?_⟩
  let f : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hinj : Function.Injective f := fun p₁ p₂ h ↦
    Prod.ext (Int.ofNat.inj (congrArg Prod.fst h)) (Int.ofNat.inj (congrArg Prod.snd h))
  let S_nat : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ Finset.Icc 1 ⌊Real.sqrt X⌋₊).filter
      (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X ∧ Nat.Coprime p.1 p.2)
  let S_int : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊ ×ˢ
        Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊).filter
      (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X ∧ Int.gcd p.1 p.2 = 1)
  have hsub : S_nat.image f ⊆ S_int := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [S_nat, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hp11, hp1Q⟩, ⟨hp21, hp2Q⟩⟩, hle, hcop⟩
    simp only [S_int, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, f]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_⟩
    · simpa using hle
    · simpa [Int.gcd] using hcop
  calc ∑ p ∈ S_nat, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹
      = ∑ p ∈ S_nat, ((f p).1 ^ 2 + (f p).2 ^ 2 : ℝ)⁻¹ := by simp [f]
    _ = ∑ q ∈ S_nat.image f, ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun q : ℤ × ℤ ↦ ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)⁻¹)
          fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ q ∈ S_int, ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

end Int

section StripOrbitSection

open UpperHalfPlane

namespace ModularGroup

private lemma abs_le_floor_sqrt_of_sq_le {z : ℤ} {X : ℝ} (hz : (z : ℝ) ^ 2 ≤ X) :
    |z| ≤ (⌊Real.sqrt X⌋₊ : ℤ) := by
  have habs : |(z : ℝ)| ≤ Real.sqrt X := Real.abs_le_sqrt hz
  have hnat : z.natAbs ≤ ⌊Real.sqrt X⌋₊ :=
    Nat.le_floor (by simpa [← Int.cast_abs] using habs)
  simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hnat

/-- For every $X > 0$, the set of points $w$ in the $\mathrm{SL}_2(\mathbb{Z})$-orbit of $i$
satisfying $|\mathrm{Re}(w)| < 1$ and $\mathrm{Im}(w) \ge 1 / X$ is finite. -/
theorem finite_orbit_I_strip {X : ℝ} (hX : 0 < X) :
    Set.Finite {w : ℍ | w ∈ MulAction.orbit SL(2, ℤ) I ∧
      |w.re| < 1 ∧ 1 / X ≤ w.im} := by
  let N : ℤ := ⌊Real.sqrt X⌋₊
  let R : ℤ := ⌊X⌋₊
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-N) N ×ˢ (Finset.Icc (-N) N ×ˢ Finset.Icc (-R) R)
  let g : ℤ × ℤ × ℤ → ℂ := fun t ↦
    ((t.2.2 : ℝ) / ((t.1 ^ 2 + t.2.1 ^ 2 : ℤ) : ℝ) : ℝ) +
      Complex.I * ((1 : ℝ) / ((t.1 ^ 2 + t.2.1 ^ 2 : ℤ) : ℝ) : ℝ)
  have hsub : UpperHalfPlane.coe '' {w : ℍ | w ∈ MulAction.orbit SL(2, ℤ) I ∧
      |w.re| < 1 ∧ 1 / X ≤ w.im} ⊆ (B.image g : Set ℂ) := by
    rintro z ⟨w, ⟨⟨M, rfl⟩, hre, him⟩, rfl⟩
    rw [UpperHalfPlane.im_smul_I] at him
    have hden_pos : (0 : ℝ) < ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) :=
      UpperHalfPlane.bottomRow_sq_add_sq_real_pos M
    have hsq_le : ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) ≤ X := by
      rwa [one_div, one_div, inv_le_inv₀ hX hden_pos] at him
    have h10_le : |M 1 0| ≤ N := abs_le_floor_sqrt_of_sq_le <| by
      have h1 : (M 1 0 : ℝ) ^ 2 ≤ (M 1 0 : ℝ) ^ 2 + (M 1 1 : ℝ) ^ 2 := by nlinarith
      exact h1.trans (by exact_mod_cast hsq_le)
    have h11_le : |M 1 1| ≤ N := abs_le_floor_sqrt_of_sq_le <| by
      have h1 : (M 1 1 : ℝ) ^ 2 ≤ (M 1 0 : ℝ) ^ 2 + (M 1 1 : ℝ) ^ 2 := by nlinarith
      exact h1.trans (by exact_mod_cast hsq_le)
    set r : ℤ := M 0 1 * M 1 1 + M 0 0 * M 1 0
    have hr_lt : |r| < M 1 0 ^ 2 + M 1 1 ^ 2 := by
      rw [UpperHalfPlane.re_smul_I, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
        at hre
      exact_mod_cast hre
    have hr_le : |r| ≤ R := by
      have hrR : ((r.natAbs : ℕ) : ℝ) ≤ X := by
        have hlt : (|r| : ℝ) < ((M 1 0 ^ 2 + M 1 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hr_lt
        have : ((r.natAbs : ℕ) : ℝ) = (|r| : ℝ) := by simp [Int.cast_abs]
        linarith
      have hnat : r.natAbs ≤ ⌊X⌋₊ := Nat.le_floor hrR
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hnat
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(M 1 0, M 1 1, r), ?_, ?_⟩)
    · simp only [B, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.mp h10_le, abs_le.mp h11_le, abs_le.mp hr_le⟩
    · simpa [g, r] using (UpperHalfPlane.smul_I_eq M).symm
  exact ((Finset.finite_toSet (B.image g)).subset hsub).of_finite_image
    coe_injective.injOn

/-- Bridge combining the cardinality-$4$ fiber bound
(`ModularGroup.ncard_fiber_smul_I_le_four`),
the Bézout shift into $|\mathrm{Re}(M \cdot i)| < 1$
(`ModularGroup.exists_smul_I_abs_re_lt_one`),
and the coprime harmonic-sum lower bound (`Int.sum_inv_sq_add_sq_coprime_ge_log`):
there exist $c > 0$ and $X_0 \ge 2$ such that for all $X \ge X_0$, a finite subset $W$ of the
strip $\{w \in \mathrm{SL}_2(\mathbb{Z}) \cdot i : |\mathrm{Re}(w)| < 1,\
\mathrm{Im}(w) \ge 1 / X\}$ satisfies $\sum_{w \in W} \mathrm{Im}(w) \ge c \log X$. -/
theorem exists_finset_orbit_I_strip_sum_im_ge_log :
    ∃ c > 0, ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      ∃ W : Finset ℍ,
        (∀ w ∈ W, w ∈ MulAction.orbit SL(2, ℤ) I ∧
          |w.re| < 1 ∧ 1 / X ≤ w.im) ∧
        c * Real.log X ≤ ∑ w ∈ W, w.im := by
  classical
  -- Step 1: Lift each coprime pair p ∈ P to a matrix chooseM p with |Re(chooseM p • i)| < 1.
  obtain ⟨c, hc, X₀, hX₀, hsum⟩ := Int.sum_inv_sq_add_sq_coprime_ge_log
  refine ⟨c / 4, by positivity, X₀, hX₀, fun X hX ↦ ?_⟩
  let P : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊ ×ˢ
        Finset.Icc (-(⌊Real.sqrt X⌋₊ : ℤ)) ⌊Real.sqrt X⌋₊).filter
      (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ X ∧ Int.gcd p.1 p.2 = 1)
  let chooseM : ℤ × ℤ → SL(2, ℤ) := fun p ↦
    if h : Int.gcd p.1 p.2 = 1 then (exists_smul_I_abs_re_lt_one h).choose else 1
  have hM_spec : ∀ p ∈ P,
      chooseM p 1 0 = p.1 ∧ chooseM p 1 1 = p.2 ∧
        |((chooseM p) • I).re| < 1 := by
    intro p hp
    have hcop : Int.gcd p.1 p.2 = 1 := (Finset.mem_filter.mp hp).2.2
    dsimp only [chooseM]
    split_ifs
    exact (exists_smul_I_abs_re_lt_one hcop).choose_spec
  let W : Finset ℍ := P.image (fun p ↦ chooseM p • I)
  refine ⟨W, fun w hw ↦ ?_, ?_⟩
  -- Step 2: Verify every w ∈ W lies in the strip orbit with Im(w) ≥ 1 / X.
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hγ, hδ, hre⟩ := hM_spec p hp
    have hden_pos : (0 : ℝ) < ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by
      simpa [hγ, hδ] using UpperHalfPlane.bottomRow_sq_add_sq_real_pos (chooseM p)
    have hle_X : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) ≤ X := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.1
    refine ⟨⟨chooseM p, rfl⟩, hre, ?_⟩
    rw [UpperHalfPlane.im_smul_I, hγ, hδ]
    exact one_div_le_one_div_of_le hden_pos hle_X
  -- Step 3: Bound each fiber of p ↦ chooseM p • i by 4 and sum over W.
  · have hfiber_card : ∀ w ∈ W,
        (P.filter (fun p ↦ chooseM p • I = w)).card ≤ 4 := by
      intro w _
      have hinj : Set.InjOn chooseM
          ↑(P.filter (fun p ↦ chooseM p • I = w)) := by
        intro p₁ hp₁ p₂ hp₂ h_eq
        have h1 := hM_spec p₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
        have h2 := hM_spec p₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
        exact Prod.ext (by rw [← h1.1, ← h2.1, h_eq]) (by rw [← h1.2.1, ← h2.2.1, h_eq])
      have himg_sub : (P.filter (fun p ↦ chooseM p • I = w)).image chooseM ⊆
          (finite_fiber_smul_I w).toFinset := by
        intro M hM
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hM
        rw [Set.Finite.mem_toFinset]
        exact (Finset.mem_filter.mp hp).2
      calc (P.filter (fun p ↦ chooseM p • I = w)).card
          = ((P.filter (fun p ↦ chooseM p • I = w)).image chooseM).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((finite_fiber_smul_I w).toFinset).card := Finset.card_le_card himg_sub
        _ = Set.ncard {M : SL(2, ℤ) | M • I = w} := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        _ ≤ 4 := ncard_fiber_smul_I_le_four w
    have hsum_P : ∑ p ∈ P, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ≤ 4 * ∑ w ∈ W, w.im := by
      calc ∑ p ∈ P, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹
          = ∑ p ∈ P, (chooseM p • I).im := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            obtain ⟨hγ, hδ, _⟩ := hM_spec p hp
            rw [UpperHalfPlane.im_smul_I, hγ, hδ, one_div]
            push_cast
            rfl
        _ = ∑ w ∈ W, ∑ p ∈ P with chooseM p • I = w,
              (chooseM p • I).im :=
            (Finset.sum_fiberwise_of_maps_to
              (fun p hp ↦ Finset.mem_image_of_mem _ hp) _).symm
        _ = ∑ w ∈ W, ((P.filter (fun p ↦ chooseM p • I = w)).card : ℝ) * w.im := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            calc ∑ p ∈ P with chooseM p • I = w,
                  (chooseM p • I).im
                = ∑ _ ∈ P.filter (fun p ↦ chooseM p • I = w), w.im :=
                  Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
              _ = ((P.filter (fun p ↦ chooseM p • I = w)).card : ℝ) * w.im := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ W, 4 * w.im := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hle4 : ((P.filter (fun p ↦ chooseM p • I = w)).card : ℝ) ≤ 4 := by
              exact_mod_cast hfiber_card w hw
            exact mul_le_mul_of_nonneg_right hle4 w.im_pos.le
        _ = 4 * ∑ w ∈ W, w.im := by rw [← Finset.mul_sum]
    have hP_ge : c * Real.log X ≤ ∑ p ∈ P, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ := hsum X hX
    linarith

end ModularGroup

end StripOrbitSection
