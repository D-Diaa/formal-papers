/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Positivity.Cones
public import PaperLib.AlgebraicGeometry.Positivity.Volume

import TauCeti.Order.Filter.ENNReal

/-!
# Divisor-Restriction Telescoping, Numerical Invariance, and Local Lipschitz Continuity of Volume

This module establishes quantitative variation and local Lipschitz continuity for asymptotic section
volumes of Picard line-bundle classes and cone-monotone homogeneous functionals, proved
unconditionally under standard Lean axioms:

1. **Effective Cartier restriction telescoping**: upward cohomology-rank bounds and iterated
   restriction sums along an effective Cartier divisor $D = V(\mathcal{I}) \hookrightarrow X$
   for $e = [\mathcal{I}]^{-1}$, plus asymptotic volume difference bounds.
2. **Numerical invariance of volume**: equality
   $\mathrm{vol}^{\infty}_{k,d}(X, a \cdot \eta) = \mathrm{vol}^{\infty}_{k,d}(X, a)$
   (together with `HasBoundedSectionGrowth`, `volume`, and `IsBig`) on integral $k$-schemes when
   $H \cdot \eta^s$ and $a^p \cdot H^{-1}$ admit nonzero global sections.
3. **Cone-monotone local Lipschitz continuity**: interior ball sandwich and local Lipschitz bounds,
   global polynomial Lipschitz bounds and frontier vanishing under directional slice bounds, unique
   locally Lipschitz extension from dense additive subgroups (`Dense.extend`), and `[Nontrivial]`
   models on `Fin 2 → ℝ` (`PaperLib.PointedCone.quadAlgVolume`,
   `PaperLib.PointedCone.interiorJumpVolume`).

## Main definitions

* `PaperLib.PointedCone.quadAlgVolume`: quadratic volume model `(x₀, x₁) ↦ (max x₀ 0) ^ 2` on
  `Fin 2 → ℝ`.
* `PaperLib.PointedCone.interiorJumpVolume`: cone-monotone degree-`2` homogeneous model equal to
  `x₀ ^ 2 + x₁ ^ 2` on the open first quadrant and `0` elsewhere.

## Main results

Inside `namespace PaperLib.AlgebraicGeometry.LineBundleClass`:

* `finiteCohomology_zero_of_mul_inv_of_isEffectiveCartier`,
  `cohomologyFinrank_zero_mul_inv_le_add_pullback_of_isEffectiveCartier`,
  `finiteCohomology_zero_of_forall_lt_pow_succ_of_isEffectiveCartier`,
  `cohomologyFinrank_zero_mul_inv_pow_le_sum_of_isEffectiveCartier`,
  `ennrealVolume_pow_le_add_of_isEffectiveCartier`,
  `volume_pow_le_add_of_isEffectiveCartier`: effective Cartier restriction telescoping and volume
  difference bounds.
* `finiteCohomology_mul_pow_iff_of_forall_zpow_hasNonzeroSection`,
  `ennrealVolume_le_mul_of_forall_zpow_hasNonzeroSection`,
  `ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection`,
  `hasBoundedSectionGrowth_mul_iff_of_forall_zpow_hasNonzeroSection`,
  `volume_mul_eq_of_forall_zpow_hasNonzeroSection`,
  `isBig_mul_iff_of_forall_zpow_hasNonzeroSection`: numerical invariance of volume and bigness.

Inside `namespace PaperLib.PointedCone`:

* `le_and_le_of_closedBall_subset`, `abs_sub_le_pow_sub_one_of_closedBall_subset`,
  `abs_sub_le_mul_norm_of_closedBall_subset`, `locallyLipschitzOn_interior`: interior ball sandwich
  and local Lipschitz regularity on cone interiors.
* `eq_zero_of_mem_frontier`, `abs_sub_le_of_add_smul_sub_le`,
  `lipschitzOnWith_closedBall_of_add_smul_sub_le`, `locallyLipschitz_of_add_smul_sub_le`,
  `continuous_of_add_smul_sub_le`, `eq_zero_of_mem_frontier_of_add_smul_sub_le`: global polynomial
  Lipschitz bounds and frontier vanishing.
* `lipschitzOnWith_ball_extend`, `locallyLipschitz_extend`,
  `continuous_extend_of_bounded_lipschitz`, `extend_coe_eq_of_bounded_lipschitz`,
  `extend_nonneg_of_bounded_lipschitz`, `existsUnique_continuous_eq_of_bounded_lipschitz`: unique
  locally Lipschitz extension from dense additive subgroups.
* `quadAlgVolume_nonneg`, `quadAlgVolume_mono`, `quadAlgVolume_smul`,
  `closedBall_one_one_subset_positive`, `quadAlgVolume_add_smul_one_one_sub_le`,
  `locallyLipschitz_quadAlgVolume`, `continuous_quadAlgVolume`: properties of `quadAlgVolume`.
* `interiorJumpVolume_nonneg`, `interiorJumpVolume_mono`, `interiorJumpVolume_smul`,
  `locallyLipschitzOn_interior_interiorJumpVolume`, `zero_one_mem_frontier_positive`,
  `not_continuousAt_interiorJumpVolume_zero_one`: sharpness witness showing boundary discontinuity.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry. I. Classical Setting: Line Bundles and Linear
  Series*, Ergebnisse der Mathematik und ihrer Grenzgebiete. 3. Folge **48**, Springer-Verlag,
  Berlin, 2004, Ch. 2, §2.2.C (Proposition 2.2.41 and Theorem 2.2.44), ISBN 3-540-22533-1.
* [R. Hartshorne, *Algebraic Geometry*][har77], Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York-Heidelberg, 1977, ISBN 0-387-90244-9, MR463157.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011], Cambridge Tracts in Mathematics,
  Cambridge University Press, 2011, doi:10.1017/CBO9780511910135.

## Tags

algebraic geometry, line bundle, volume, Cartier divisor, local Lipschitz, pointed cone
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped ENNReal NNReal Topology

namespace PaperLib

/-! ### Part 1: Effective Cartier Restriction Telescoping and Asymptotic Volume Difference Bound -/

namespace AlgebraicGeometry.LineBundleClass

noncomputable section CartierTelescoping

universe u

private lemma ofReal_nat_mul_div_pow_aux (n f m d : ℕ) (hm : 1 ≤ m) :
    ENNReal.ofReal ((n : ℝ) * (f : ℝ) / ((m : ℝ) ^ d)) =
      (n : ℝ≥0∞) * (f : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_pow (Nat.cast_nonneg m)]
  simp only [ENNReal.ofReal_natCast]

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If `b * [I]⁻¹` has finite `0`-th cohomology over `k` for an effective Cartier ideal sheaf
`I ⊆ 𝒪_X`, then `b` has finite `0`-th cohomology over `k`. -/
theorem finiteCohomology_zero_of_mul_inv_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X}
    (hb : FiniteCohomology k 0 (b * (mk hI.toInvertibleSheaf)⁻¹)) : FiniteCohomology k 0 b := by
  simpa only [inv_mul_cancel_right] using
    finiteCohomology_zero_mul_mk_toInvertibleSheaf_of_isEffectiveCartier hI hb

/-- **Single-step upward effective Cartier restriction inequality** for `e = [I]⁻¹`: if `b * e`
and `(b * e)|_D` have finite `0`-th cohomology over `k`, then `b` has finite `0`-th cohomology over
`k` and `h⁰_k(X, b * e) ≤ h⁰_k(X, b) + h⁰_k(D, (b * e)|_D)`. -/
theorem cohomologyFinrank_zero_mul_inv_le_add_pullback_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X}
    (hb : FiniteCohomology k 0 (b * (mk hI.toInvertibleSheaf)⁻¹))
    (hbD : FiniteCohomology k 0 (pullback I.subschemeι (b * (mk hI.toInvertibleSheaf)⁻¹))) :
    FiniteCohomology k 0 b ∧
      cohomologyFinrank k 0 (b * (mk hI.toInvertibleSheaf)⁻¹) ≤
        cohomologyFinrank k 0 b +
          cohomologyFinrank k 0 (pullback I.subschemeι (b * (mk hI.toInvertibleSheaf)⁻¹)) := by
  simpa only [inv_mul_cancel_right] using
    cohomologyFinrank_zero_le_add_pullback_of_isEffectiveCartier hI hb hbD

/-- Finiteness propagation to `b` from iterated Cartier restriction hypotheses when `0 < r`. -/
theorem finiteCohomology_zero_of_forall_lt_pow_succ_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {b : LineBundleClass X} {r : ℕ} (hr : 0 < r)
    (hfin : ∀ j < r, FiniteCohomology k 0 (b * (mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1))) :
    FiniteCohomology k 0 b :=
  finiteCohomology_zero_of_mul_inv_of_isEffectiveCartier hI (by simpa using hfin 0 hr)

/-- **Iterated effective Cartier restriction inequality** for `e = [I]⁻¹`: if `b * e ^ (j + 1)`
and `(b * e ^ (j + 1))|_D` have finite `0`-th cohomology over `k` for all `j < r`, then
`h⁰_k(X, b * e ^ r) ≤ h⁰_k(X, b) + ∑ j ∈ Finset.range r, h⁰_k(D, (b * e ^ (j + 1))|_D)`. -/
theorem cohomologyFinrank_zero_mul_inv_pow_le_sum_of_isEffectiveCartier
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (b : LineBundleClass X) (r : ℕ)
    (hfin : ∀ j < r, FiniteCohomology k 0 (b * (mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1)))
    (hfinD : ∀ j < r,
      FiniteCohomology k 0
        (pullback I.subschemeι (b * (mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1)))) :
    cohomologyFinrank k 0 (b * (mk hI.toInvertibleSheaf)⁻¹ ^ r) ≤
      cohomologyFinrank k 0 b + ∑ j ∈ Finset.range r,
        cohomologyFinrank k 0
          (pullback I.subschemeι (b * (mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun j hj ↦ hfin j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hfinD j (Nat.lt_succ_of_lt hj))
    have hstep := (cohomologyFinrank_zero_mul_inv_le_add_pullback_of_isEffectiveCartier hI
      (b := b * (mk hI.toInvertibleSheaf)⁻¹ ^ r)
      (by simpa only [pow_succ, mul_assoc] using hfin r (Nat.lt_succ_self r))
      (by simpa only [pow_succ, mul_assoc] using hfinD r (Nat.lt_succ_self r))).2
    rw [mul_assoc, ← pow_succ] at hstep
    rw [Finset.sum_range_succ]
    omega

/-- **Asymptotic extended volume difference bound along an effective Cartier divisor.** For
`1 ≤ d`, `a : LineBundleClass X`, `p : ℕ`, `1 ≤ q`, and `0 ≤ C`, if `a ^ (q * m) * [I] ^ j` and
its pullback to `D = V(I)` have finite `0`-th cohomology over `k` with
`h⁰_k(D, (a ^ (q * m) * [I] ^ j)|_D) ≤ C * m ^ (d - 1)` for all `m ≥ M₀` and `j < p * m`, then
`ennrealVolume k d (a ^ q) ≤ ennrealVolume k d (a ^ q * [I] ^ p) + p * q ^ (d - 1) * d! * C`. -/
theorem ennrealVolume_pow_le_add_of_isEffectiveCartier
    {d : ℕ} (hd : 1 ≤ d) (a : LineBundleClass X) (p : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {C : ℝ} (hC : 0 ≤ C) {M₀ : ℕ}
    (hfin : ∀ m ≥ M₀, ∀ j < p * m, FiniteCohomology k 0 (a ^ (q * m) * mk hI.toInvertibleSheaf ^ j))
    (hfinD : ∀ m ≥ M₀, ∀ j < p * m,
      FiniteCohomology k 0 (pullback I.subschemeι (a ^ (q * m) * mk hI.toInvertibleSheaf ^ j)))
    (hboundD : ∀ m ≥ M₀, ∀ j < p * m, (cohomologyFinrank k 0 (pullback I.subschemeι
      (a ^ (q * m) * mk hI.toInvertibleSheaf ^ j)) : ℝ) ≤
        C * (m : ℝ) ^ (d - 1)) :
    ennrealVolume k d (a ^ q) ≤
      ennrealVolume k d (a ^ q * (mk hI.toInvertibleSheaf) ^ p) +
        ENNReal.ofReal ((p : ℝ) * (q : ℝ) ^ (d - 1) * (d.factorial : ℝ) * C) := by
  let L_I : LineBundleClass X := mk hI.toInvertibleSheaf
  let K : ℝ := (p : ℝ) * (q : ℝ) ^ (d - 1) * (d.factorial : ℝ) * C
  let v : ℕ → ℝ≥0∞ := fun m ↦
    (cohomologyFinrank k 0 ((a ^ q * L_I ^ p) ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (cohomologyFinrank k 0 ((a ^ q) ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) ≤
        v m + ENNReal.ofReal K := by
    refine (eventually_ge_atTop (max M₀ 1)).mono fun m hm ↦ ?_
    have hm0 : M₀ ≤ m := (le_max_left M₀ 1).trans hm
    have hm1 : 1 ≤ m := (le_max_right M₀ 1).trans hm
    -- Step 1: Identify `b * L_I⁻¹ ^ (j + 1)` and apply iterated Cartier restriction telescoping.
    let b : LineBundleClass X := (a ^ q * L_I ^ p) ^ m
    have hb_cancel : b * L_I⁻¹ ^ (p * m) = (a ^ q) ^ m := by
      dsimp only [b]
      rw [mul_pow, ← pow_mul L_I p m, inv_pow, mul_inv_cancel_right]
    have hb_step (j : ℕ) (hj : j < p * m) :
        b * L_I⁻¹ ^ (j + 1) = a ^ (q * m) * L_I ^ (p * m - 1 - j) := by
      have hpow_eq : L_I ^ (p * m) = L_I ^ (p * m - 1 - j) * L_I ^ (j + 1) := by
        rw [← pow_add, show p * m - 1 - j + (j + 1) = p * m by omega]
      dsimp only [b]
      rw [mul_pow, ← pow_mul a q m, ← pow_mul L_I p m, hpow_eq, inv_pow, mul_assoc,
        mul_inv_cancel_right]
    have htel := cohomologyFinrank_zero_mul_inv_pow_le_sum_of_isEffectiveCartier (k := k) hI b
      (p * m) (fun j hj ↦ hb_step j hj ▸ hfin m hm0 (p * m - 1 - j) (by omega))
      (fun j hj ↦ hb_step j hj ▸ hfinD m hm0 (p * m - 1 - j) (by omega))
    rw [hb_cancel] at htel
    -- Step 2: Sum the degree-`(d - 1)` boundary bounds and rescale by `d! / m ^ d`.
    have hrk_real : (cohomologyFinrank k 0 ((a ^ q) ^ m) : ℝ) ≤
        (cohomologyFinrank k 0 b : ℝ) + (p : ℝ) * C * (m : ℝ) ^ d := by
      have htel_real : (cohomologyFinrank k 0 ((a ^ q) ^ m) : ℝ) ≤
          (cohomologyFinrank k 0 b : ℝ) + ∑ j ∈ Finset.range (p * m),
            (cohomologyFinrank k 0 (pullback I.subschemeι (b * L_I⁻¹ ^ (j + 1))) : ℝ) := by
        exact_mod_cast htel
      have hsum_le : ∑ j ∈ Finset.range (p * m),
          (cohomologyFinrank k 0 (pullback I.subschemeι (b * L_I⁻¹ ^ (j + 1))) : ℝ) ≤
          ∑ _j ∈ Finset.range (p * m), (C * (m : ℝ) ^ (d - 1)) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hj' := Finset.mem_range.mp hj
          rw [hb_step j hj']
          exact hboundD m hm0 (p * m - 1 - j) (by omega)
      have hsum_eq : ∑ _j ∈ Finset.range (p * m), (C * (m : ℝ) ^ (d - 1)) =
          (p : ℝ) * C * (m : ℝ) ^ d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hd]]
        push_cast
        ring
      linarith
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) ^ (d - 1) :=
      one_le_pow₀ (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))
    have hK_ge : (p : ℝ) * (d.factorial : ℝ) * C ≤ K := by
      have hnonneg : 0 ≤ (p : ℝ) * (d.factorial : ℝ) * C := by positivity
      dsimp only [K]
      nlinarith
    have hm_ne : (m : ℝ) ^ d ≠ 0 := by positivity
    have hdiv_real : (cohomologyFinrank k 0 ((a ^ q) ^ m) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) ≤
        (cohomologyFinrank k 0 b : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) + K := by
      calc
        (cohomologyFinrank k 0 ((a ^ q) ^ m) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)
          ≤ ((cohomologyFinrank k 0 b : ℝ) + (p : ℝ) * C * (m : ℝ) ^ d) * (d.factorial : ℝ) /
              ((m : ℝ) ^ d) := by gcongr
        _ = (cohomologyFinrank k 0 b : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) +
              (p : ℝ) * (d.factorial : ℝ) * C := by field_simp [hm_ne]
        _ ≤ (cohomologyFinrank k 0 b : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) + K := by linarith
    rw [← ofReal_nat_mul_div_pow_aux _ _ _ _ hm1,
      show v m = ENNReal.ofReal ((cohomologyFinrank k 0 b : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
        from (ofReal_nat_mul_div_pow_aux _ _ _ _ hm1).symm,
      ← ENNReal.ofReal_add (by positivity) (by dsimp only [K]; positivity)]
    exact ENNReal.ofReal_le_ofReal hdiv_real
  -- Step 3: Pass to the `limsup` as `m → ∞`.
  rw [ennrealVolume_def, ennrealVolume_def]
  simpa only [Filter.limsup_const] using
    (Filter.limsup_le_limsup hev).trans (ENNReal.limsup_add_le' v (fun _ ↦ ENNReal.ofReal K))

/-- **Asymptotic real volume difference bound along an effective Cartier divisor** when
`ennrealVolume k d (a ^ q * [I] ^ p) ≠ ⊤`. -/
theorem volume_pow_le_add_of_isEffectiveCartier
    {d : ℕ} (hd : 1 ≤ d) (a : LineBundleClass X) (p : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {C : ℝ} (hC : 0 ≤ C) {M₀ : ℕ}
    (hfin : ∀ m ≥ M₀, ∀ j < p * m, FiniteCohomology k 0 (a ^ (q * m) * mk hI.toInvertibleSheaf ^ j))
    (hfinD : ∀ m ≥ M₀, ∀ j < p * m,
      FiniteCohomology k 0 (pullback I.subschemeι (a ^ (q * m) * mk hI.toInvertibleSheaf ^ j)))
    (hboundD : ∀ m ≥ M₀, ∀ j < p * m, (cohomologyFinrank k 0 (pullback I.subschemeι
      (a ^ (q * m) * mk hI.toInvertibleSheaf ^ j)) : ℝ) ≤
        C * (m : ℝ) ^ (d - 1))
    (htop : ennrealVolume k d (a ^ q * (mk hI.toInvertibleSheaf) ^ p) ≠ ⊤) :
    ennrealVolume k d (a ^ q) ≠ ⊤ ∧
      volume k d (a ^ q) ≤ volume k d (a ^ q * (mk hI.toInvertibleSheaf) ^ p) +
        (p : ℝ) * (q : ℝ) ^ (d - 1) * (d.factorial : ℝ) * C := by
  have hle := ennrealVolume_pow_le_add_of_isEffectiveCartier (k := k) hd a p hq hI hC hfin hfinD
    hboundD
  have hrhs := ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top (r :=
    (p : ℝ) * (q : ℝ) ^ (d - 1) * (d.factorial : ℝ) * C)⟩
  refine ⟨ne_top_of_le_ne_top hrhs hle, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs hle
  rwa [ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ← volume_def, ← volume_def] at hreal

end CartierTelescoping

/-! ### Part 2: Numerical Invariance of the Volume of Big Line Bundles -/

noncomputable section NumericalInvariance

universe u

section GroupIdentities

variable {X : Scheme.{u}}

private lemma mul_shift_decomp_aux (η H a : LineBundleClass X) (p n : ℕ) :
    a ^ n * ((H * η ^ ((n + p : ℕ) : ℤ)) * (a ^ p * H⁻¹)) = (a * η) ^ (n + p) := by
  rw [zpow_natCast, mul_pow, pow_add a n p]
  exact (by ac_rfl : a ^ n * ((H * η ^ (n + p)) * (a ^ p * H⁻¹)) =
    a ^ n * (a ^ p * (η ^ (n + p) * (H * H⁻¹)))).trans (by rw [mul_inv_cancel, mul_one, mul_assoc])

private lemma dual_zpow_hasNonzeroSection_aux {η H : LineBundleClass X}
    (hHη : ∀ s : ℤ, (H * η ^ s).HasNonzeroSection) (p : ℕ) (s : ℤ) :
    ((H * η ^ p) * η⁻¹ ^ s).HasNonzeroSection := by
  have heq : (H * η ^ p) * η⁻¹ ^ s = H * η ^ ((p : ℤ) - s) := by
    rw [inv_zpow, ← zpow_neg, ← zpow_natCast η p, mul_assoc, ← zpow_add, sub_eq_add_neg]
  exact heq ▸ hHη ((p : ℤ) - s)

private lemma dual_pow_mul_inv_hasNonzeroSection_aux {η H a : LineBundleClass X} {p : ℕ}
    (haH : (a ^ p * H⁻¹).HasNonzeroSection) : ((a * η) ^ p * (H * η ^ p)⁻¹).HasNonzeroSection := by
  have heq : (a * η) ^ p * (H * η ^ p)⁻¹ = a ^ p * H⁻¹ := by
    rw [mul_pow, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact heq ▸ haH

end GroupIdentities

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
variable {η H a : LineBundleClass X} (hHη : ∀ s : ℤ, (H * η ^ s).HasNonzeroSection)
variable {p : ℕ} (haH : (a ^ p * H⁻¹).HasNonzeroSection)

include hHη haH in
/-- On an integral `k`-scheme `X`, if `H * η ^ s` admits a nonzero global section for all `s : ℤ`
and `a ^ p * H⁻¹` admits a nonzero global section, then `(a * η) ^ n` has finite `0`-th cohomology
over `k` for all `n ≥ 1` iff `a ^ n` does. -/
theorem finiteCohomology_mul_pow_iff_of_forall_zpow_hasNonzeroSection :
    (∀ n : ℕ, 0 < n → FiniteCohomology k 0 ((a * η) ^ n)) ↔
      (∀ n : ℕ, 0 < n → FiniteCohomology k 0 (a ^ n)) := by
  have h_one_dir : ∀ {η' H' a' : LineBundleClass X},
      (∀ s : ℤ, (H' * η' ^ s).HasNonzeroSection) → (a' ^ p * H'⁻¹).HasNonzeroSection →
      (∀ n : ℕ, 0 < n → FiniteCohomology k 0 ((a' * η') ^ n)) →
      ∀ n : ℕ, 0 < n → FiniteCohomology k 0 (a' ^ n) := fun h_zpow h_pow hfin n hn ↦
    finiteCohomology_zero_of_mul_exists_ne_zero k
      (hasNonzeroSection_iff.mp ((h_zpow ((n + p : ℕ) : ℤ)).mul h_pow))
      ((mul_shift_decomp_aux _ _ _ p n).symm ▸ hfin (n + p) (Nat.add_pos_left hn p))
  refine ⟨h_one_dir hHη haH, fun ha_fin ↦ h_one_dir (dual_zpow_hasNonzeroSection_aux hHη p)
    (dual_pow_mul_inv_hasNonzeroSection_aux haH) ?_⟩
  simpa only [mul_inv_cancel_right] using ha_fin

include hHη haH in
/-- One-sided numerical volume inequality on an integral `k`-scheme: if `H * η ^ s` admits a
nonzero global section for all `s : ℤ`, `a ^ p * H⁻¹` admits a nonzero global section, and
`(a * η) ^ n` has finite `0`-th cohomology over `k` for all `n ≥ 1`, then
`ennrealVolume k d a ≤ ennrealVolume k d (a * η)`. -/
theorem ennrealVolume_le_mul_of_forall_zpow_hasNonzeroSection (d : ℕ)
    (haη_fin : ∀ n : ℕ, 0 < n → FiniteCohomology k 0 ((a * η) ^ n)) :
    ennrealVolume k d a ≤ ennrealVolume k d (a * η) := by
  let u : ℕ → ℝ≥0∞ := fun n ↦
    (cohomologyFinrank k 0 (a ^ n) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((n : ℝ≥0∞) ^ d)
  let w : ℕ → ℝ≥0∞ := fun m ↦
    (cohomologyFinrank k 0 ((a * η) ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d)
  let ρ : ℕ → ℝ≥0 := fun n ↦ (1 + (p : ℝ≥0) / (n : ℝ≥0)) ^ d
  -- Step 1: Bound `u n ≤ w (n + p) * ρ n` eventually using global-section multiplication.
  have hev : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ w (n + p) * (ρ n : ℝ≥0∞) := by
    refine (eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
    have hrk : cohomologyFinrank k 0 (a ^ n) ≤ cohomologyFinrank k 0 ((a * η) ^ (n + p)) := by
      rw [← mul_shift_decomp_aux η H a p n]
      exact cohomologyFinrank_zero_le_of_mul_exists_ne_zero k
        (hasNonzeroSection_iff.mp ((hHη ((n + p : ℕ) : ℤ)).mul haH))
        ((mul_shift_decomp_aux η H a p n).symm ▸ haη_fin (n + p) (by omega))
    have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnd_ne : (n : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d hn_ne
    have hnpd_ne : ((n + p : ℕ) : ℝ≥0) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hnn : (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) * (d.factorial : ℝ≥0) / ((n : ℝ≥0) ^ d) ≤
        ((cohomologyFinrank k 0 ((a * η) ^ (n + p)) : ℝ≥0) * (d.factorial : ℝ≥0) /
          (((n + p : ℕ) : ℝ≥0) ^ d)) * ρ n := by
      have hrk_nn : (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) ≤
          (cohomologyFinrank k 0 ((a * η) ^ (n + p)) : ℝ≥0) := by exact_mod_cast hrk
      have hratio : ((n + p : ℕ) : ℝ≥0) / (n : ℝ≥0) = 1 + (p : ℝ≥0) / (n : ℝ≥0) := by
        push_cast
        rw [add_div, div_self hn_ne]
      calc
        (cohomologyFinrank k 0 (a ^ n) : ℝ≥0) * (d.factorial : ℝ≥0) / ((n : ℝ≥0) ^ d)
          ≤ (cohomologyFinrank k 0 ((a * η) ^ (n + p)) : ℝ≥0) * (d.factorial : ℝ≥0) /
              ((n : ℝ≥0) ^ d) := by gcongr
        _ = ((cohomologyFinrank k 0 ((a * η) ^ (n + p)) : ℝ≥0) * (d.factorial : ℝ≥0) /
              (((n + p : ℕ) : ℝ≥0) ^ d)) * (((n + p : ℕ) : ℝ≥0) / (n : ℝ≥0)) ^ d := by
            rw [div_pow]
            field_simp
        _ = ((cohomologyFinrank k 0 ((a * η) ^ (n + p)) : ℝ≥0) * (d.factorial : ℝ≥0) /
              (((n + p : ℕ) : ℝ≥0) ^ d)) * ρ n := by
            dsimp only [ρ]
            rw [hratio]
    have hcoe := ENNReal.coe_le_coe.mpr hnn
    rw [ENNReal.coe_div hnd_ne, ENNReal.coe_mul _ (ρ n), ENNReal.coe_div hnpd_ne] at hcoe
    simpa only [u, w, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast] using hcoe
  -- Step 2: Evaluate `limsup ρ = 1` and pass to `limsup` along the shift `n ↦ n + p`.
  have hρ_lim : Filter.limsup (fun n : ℕ ↦ (ρ n : ℝ≥0∞)) Filter.atTop = 1 := by
    have hdiv0 : Filter.Tendsto (fun n : ℕ ↦ (p : ℝ≥0) / (n : ℝ≥0)) Filter.atTop (𝓝 0) :=
      NNReal.tendsto_coe.mp <| by
        simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_zero] using
          (tendsto_const_nhds (x := (p : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hpow : Filter.Tendsto ρ Filter.atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ≥0))).add hdiv0).pow d
    exact (by simpa only [ENNReal.coe_one] using ENNReal.tendsto_coe.mpr hpow :
      Filter.Tendsto (fun n : ℕ ↦ (ρ n : ℝ≥0∞)) Filter.atTop (𝓝 1)).limsup_eq
  have hshift_tend : Filter.Tendsto (fun n : ℕ ↦ n + p) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.add_le_add_right h p)
      fun b ↦ ⟨b, Nat.le_add_right b p⟩
  rw [ennrealVolume_def, ennrealVolume_def]
  calc
    Filter.limsup u Filter.atTop
      ≤ Filter.limsup (fun n ↦ w (n + p) * (ρ n : ℝ≥0∞)) Filter.atTop :=
        Filter.limsup_le_limsup hev
    _ ≤ Filter.limsup (fun n ↦ w (n + p)) Filter.atTop *
          Filter.limsup (fun n ↦ (ρ n : ℝ≥0∞)) Filter.atTop :=
        ENNReal.limsup_mul_le' (Or.inr (by rw [hρ_lim]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hρ_lim]; exact one_ne_zero))
    _ ≤ Filter.limsup w Filter.atTop := by
        rw [hρ_lim, mul_one]
        exact Filter.limsup_le_limsup_of_le hshift_tend

include hHη haH in
/-- **Numerical invariance of extended volume of big line bundles.** On an integral `k`-scheme `X`,
if `H * η ^ s` admits a nonzero global section for all `s : ℤ`, `a ^ p * H⁻¹` admits a nonzero
global section, and `a ^ n` has finite `0`-th cohomology over `k` for all `n ≥ 1`, then
`ennrealVolume k d (a * η) = ennrealVolume k d a`. -/
theorem ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection (d : ℕ)
    (ha_fin : ∀ n : ℕ, 0 < n → FiniteCohomology k 0 (a ^ n)) :
    ennrealVolume k d (a * η) = ennrealVolume k d a := by
  have haη_fin :=
    (finiteCohomology_mul_pow_iff_of_forall_zpow_hasNonzeroSection (k := k) hHη haH).mpr ha_fin
  refine le_antisymm ?_ (ennrealVolume_le_mul_of_forall_zpow_hasNonzeroSection hHη haH d haη_fin)
  simpa only [mul_inv_cancel_right] using ennrealVolume_le_mul_of_forall_zpow_hasNonzeroSection
    (k := k) (dual_zpow_hasNonzeroSection_aux hHη p) (dual_pow_mul_inv_hasNonzeroSection_aux haH) d
    (by simpa only [mul_inv_cancel_right] using ha_fin)

include hHη haH in
/-- Numerical invariance of `HasBoundedSectionGrowth` under two-sided absorption of `η`. -/
theorem hasBoundedSectionGrowth_mul_iff_of_forall_zpow_hasNonzeroSection (d : ℕ) :
    HasBoundedSectionGrowth k d (a * η) ↔ HasBoundedSectionGrowth k d a := by
  rw [hasBoundedSectionGrowth_iff, hasBoundedSectionGrowth_iff]
  refine ⟨fun ⟨haη_fin, htop⟩ ↦ ?_, fun ⟨ha_fin, htop⟩ ↦ ?_⟩
  · have ha_fin :=
      (finiteCohomology_mul_pow_iff_of_forall_zpow_hasNonzeroSection (k := k) hHη haH).mp haη_fin
    exact ⟨ha_fin, ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection hHη haH d ha_fin ▸ htop⟩
  · exact ⟨(finiteCohomology_mul_pow_iff_of_forall_zpow_hasNonzeroSection (k := k) hHη haH).mpr
      ha_fin, (ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection hHη haH d ha_fin).symm ▸ htop⟩

include hHη haH in
/-- **Numerical invariance of real volume of big line bundles.** -/
theorem volume_mul_eq_of_forall_zpow_hasNonzeroSection (d : ℕ)
    (ha_fin : ∀ n : ℕ, 0 < n → FiniteCohomology k 0 (a ^ n)) :
    volume k d (a * η) = volume k d a := by
  rw [volume_def, volume_def,
    ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection hHη haH d ha_fin]

include hHη haH in
/-- Numerical invariance of `IsBig` under two-sided absorption of `η`. -/
theorem isBig_mul_iff_of_forall_zpow_hasNonzeroSection (d : ℕ) :
    IsBig k d (a * η) ↔ IsBig k d a := by
  rw [isBig_iff, isBig_iff]
  refine ⟨fun ⟨haη_bg, hpos⟩ ↦ ?_, fun ⟨ha_bg, hpos⟩ ↦ ?_⟩
  · have ha_bg :=
      (hasBoundedSectionGrowth_mul_iff_of_forall_zpow_hasNonzeroSection hHη haH d).mp haη_bg
    exact ⟨ha_bg, ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection hHη haH d
      (fun _ hn ↦ ha_bg.finiteCohomology hn) ▸ hpos⟩
  · exact ⟨(hasBoundedSectionGrowth_mul_iff_of_forall_zpow_hasNonzeroSection hHη haH d).mpr ha_bg,
      (ennrealVolume_mul_eq_of_forall_zpow_hasNonzeroSection hHη haH d
        (fun _ hn ↦ ha_bg.finiteCohomology hn)).symm ▸ hpos⟩

end NumericalInvariance

end AlgebraicGeometry.LineBundleClass

/-! ### Part 3: Local Lipschitz Continuity of Cone-Monotone Homogeneous Functions -/

namespace PointedCone

section InteriorLipschitz

private lemma two_le_one_add_pow_add_one_sub_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (d : ℕ) :
    2 ≤ (1 + α) ^ d + (1 - α) ^ d := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have hdiff : 0 ≤ α * ((1 + α) ^ n - (1 - α) ^ n) :=
      mul_nonneg hα0 (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) n))
    have hid : (1 + α) ^ (n + 1) + (1 - α) ^ (n + 1) =
        ((1 + α) ^ n + (1 - α) ^ n) + α * ((1 + α) ^ n - (1 - α) ^ n) := by
      simp only [pow_succ]
      ring
    linarith

private lemma one_add_pow_sub_one_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (d : ℕ) :
    (1 + α) ^ d - 1 ≤ 2 ^ d * (d : ℝ) * α := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have hmul_step : (1 + α) * ((1 + α) ^ n - 1) ≤ 2 * (2 ^ n * (n : ℝ) * α) :=
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
    have hpow_le : α ≤ 2 ^ (n + 1) * α := le_mul_of_one_le_left hα0 (one_le_pow₀ (by norm_num))
    have hid : 2 * (2 ^ n * (n : ℝ) * α) + 2 ^ (n + 1) * α =
        2 ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * α := by
      rw [pow_succ']
      push_cast
      ring
    have hstep : (1 + α) ^ (n + 1) - 1 = (1 + α) * ((1 + α) ^ n - 1) + α := by
      rw [pow_succ]
      ring
    linarith

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable (C : _root_.PointedCone ℝ E) {d : ℕ} {V : E → ℝ}

/-- **Interior ball sandwich inequality** for `C`-monotone degree-`d` homogeneous `V : E → ℝ` when
`Metric.closedBall x r ⊆ C` (`0 < r`) and `‖u‖ ≤ r`. -/
theorem le_and_le_of_closedBall_subset (hV_mono : ∀ ⦃x y : E⦄, y - x ∈ C → V x ≤ V y)
    (hV_homog : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : E, V (t • x) = t ^ d * V x) {x : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ (C : Set E)) {u : E} (hu : ‖u‖ ≤ r) :
    (1 - ‖u‖ / r) ^ d * V x ≤ V (x + u) ∧ V (x + u) ≤ (1 + ‖u‖ / r) ^ d * V x := by
  let α : ℝ := ‖u‖ / r
  have hα0 : 0 ≤ α := div_nonneg (norm_nonneg u) hr.le
  have hα1 : α ≤ 1 := (div_le_one hr).mpr hu
  -- Step 1: Sandwich `V (x + u)` for any `t ∈ (0, 1]` with `‖t⁻¹ • u‖ ≤ r`.
  have step_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hnorm : ‖t⁻¹ • u‖ ≤ r) :
      (1 - t) ^ d * V x ≤ V (x + u) ∧ V (x + u) ≤ (1 + t) ^ d * V x := by
    have hz_add : x + t⁻¹ • u ∈ C := hball <| by
      simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hnorm
    have hz_sub : x - t⁻¹ • u ∈ C := hball <| by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm
    have hlow_mem : (x + u) - (1 - t) • x ∈ C := by
      have heq : t • (x + t⁻¹ • u) = (x + u) - (1 - t) • x := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, sub_smul, one_smul]
        abel
      exact heq ▸ C.smul_mem ht0.le hz_add
    have hhigh_mem : (1 + t) • x - (x + u) ∈ C := by
      have heq : t • (x - t⁻¹ • u) = (1 + t) • x - (x + u) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_smul, one_smul]
        abel
      exact heq ▸ C.smul_mem ht0.le hz_sub
    refine ⟨?_, ?_⟩
    · rw [← hV_homog (sub_nonneg.mpr ht1) x]
      exact hV_mono hlow_mem
    · rw [← hV_homog (by linarith) x]
      exact hV_mono hhigh_mem
  -- Step 2: Handle `α = 0` by passing `ε → 0⁺` along `(0, 1)` and `α > 0` directly at `t = α`.
  rcases hα0.eq_or_lt with hα_eq | hα_pos
  · have hu0 : ‖u‖ = 0 := (div_eq_zero_iff.mp hα_eq.symm).resolve_right hr.ne'
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
    have hbd (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :=
      step_of_pos hε.1 hε.2.le (by rw [norm_smul, hu0, mul_zero]; exact hr.le)
    have hcont_low : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) ^ d * V x) (𝓝[Set.Ioo 0 1] 0)
        (𝓝 ((1 - 0) ^ d * V x)) := (((continuous_const.sub continuous_id).pow d).mul
          continuous_const).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hcont_high : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) ^ d * V x) (𝓝[Set.Ioo 0 1] 0)
        (𝓝 ((1 + 0) ^ d * V x)) := (((continuous_const.add continuous_id).pow d).mul
          continuous_const).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    change (1 - α) ^ d * V x ≤ V (x + u) ∧ V (x + u) ≤ (1 + α) ^ d * V x
    rw [← hα_eq]
    exact ⟨le_of_tendsto hcont_low (eventually_nhdsWithin_iff.mpr (.of_forall fun ε hε ↦
        (hbd ε hε).1)),
      ge_of_tendsto hcont_high (eventually_nhdsWithin_iff.mpr (.of_forall fun ε hε ↦
        (hbd ε hε).2))⟩
  · refine step_of_pos hα_pos hα1 ?_
    have hu_pos : 0 < ‖u‖ := by
      by_contra hle
      exact hα_pos.ne' (by simp [α, le_antisymm (not_lt.mp hle) (norm_nonneg u)])
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    dsimp only [α]
    rw [inv_div, div_mul_cancel₀ r hu_pos.ne']

variable (hV_nonneg : ∀ z, 0 ≤ V z) (hV_mono : ∀ ⦃x y : E⦄, y - x ∈ C → V x ≤ V y)
variable (hV_homog : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : E, V (t • x) = t ^ d * V x)

include hV_nonneg hV_mono hV_homog in
/-- Symmetric binomial difference bound `|V (x + u) - V x| ≤ ((1 + ‖u‖ / r) ^ d - 1) * V x` inside
`Metric.closedBall x r ⊆ C`. -/
theorem abs_sub_le_pow_sub_one_of_closedBall_subset {x : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ (C : Set E)) {u : E} (hu : ‖u‖ ≤ r) :
    |V (x + u) - V x| ≤ ((1 + ‖u‖ / r) ^ d - 1) * V x := by
  obtain ⟨hlow, hhigh⟩ := le_and_le_of_closedBall_subset C hV_mono hV_homog hr hball hu
  have hsum_ge := two_le_one_add_pow_add_one_sub_pow (div_nonneg (norm_nonneg u) hr.le)
    ((div_le_one hr).mpr hu) d
  have hsymm := mul_le_mul_of_nonneg_right (by linarith : 1 - (1 - ‖u‖ / r) ^ d ≤
    (1 + ‖u‖ / r) ^ d - 1) (hV_nonneg x)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

include hV_nonneg hV_mono hV_homog in
/-- **Interior linear local Lipschitz inequality** on `Metric.closedBall x r ⊆ C` (`0 < r`). -/
theorem abs_sub_le_mul_norm_of_closedBall_subset {x : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ (C : Set E)) {u : E} (hu : ‖u‖ ≤ r) :
    |V (x + u) - V x| ≤ (2 ^ d * (d : ℝ) * V x / r) * ‖u‖ := by
  have hpow_bound := abs_sub_le_pow_sub_one_of_closedBall_subset C hV_nonneg hV_mono hV_homog
    hr hball hu
  have hpoly_bound := one_add_pow_sub_one_le (div_nonneg (norm_nonneg u) hr.le)
    ((div_le_one hr).mpr hu) d
  exact hpow_bound.trans ((mul_le_mul_of_nonneg_right hpoly_bound (hV_nonneg x)).trans_eq (by ring))

include hV_nonneg hV_mono hV_homog in
/-- Every nonnegative, `C`-monotone, degree-`d` homogeneous `V : E → ℝ` is locally Lipschitz on
`_root_.interior (C : Set E)`. -/
theorem locallyLipschitzOn_interior : LocallyLipschitzOn (_root_.interior (C : Set E)) V := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hcball₁ : Metric.closedBall x₀ r₁ ⊆ (C : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  let K_real : ℝ := 2 ^ d * (d : ℝ) * (2 ^ d * V x₀) / (2 * r₁ / 3)
  have hK_nonneg : 0 ≤ K_real := by
    have := hV_nonneg x₀
    dsimp only [K_real]
    positivity
  refine ⟨⟨K_real, hK_nonneg⟩, Metric.closedBall x₀ (r₁ / 3),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ (by positivity)),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy hz
  have hy_sub : Metric.closedBall y (2 * r₁ / 3) ⊆ (C : Set E) := fun w hw ↦ hcball₁ <| by
    rw [Metric.mem_closedBall] at hw ⊢
    exact (dist_triangle w y x₀).trans (by linarith)
  have hzy_le : ‖z - y‖ ≤ 2 * r₁ / 3 := by
    rw [← dist_eq_norm, dist_comm y x₀] at *
    exact (dist_triangle z x₀ y).trans (by linarith)
  have hyx₀_le : ‖y - x₀‖ ≤ r₁ := by
    rw [← dist_eq_norm]
    linarith
  have hVy : V y ≤ 2 ^ d * V x₀ := by
    have hupper := (le_and_le_of_closedBall_subset C hV_mono hV_homog hr₁ hcball₁ hyx₀_le).2
    rw [add_sub_cancel] at hupper
    have hadd_le : 1 + ‖y - x₀‖ / r₁ ≤ 2 := by
      have := (div_le_one hr₁).mpr hyx₀_le
      linarith
    exact hupper.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hadd_le d) (hV_nonneg x₀))
  have hstep := abs_sub_le_mul_norm_of_closedBall_subset C hV_nonneg hV_mono hV_homog
    (by positivity : 0 < 2 * r₁ / 3) hy_sub hzy_le
  rw [add_sub_cancel] at hstep
  change dist (V y) (V z) ≤ K_real * dist y z
  rw [Real.dist_eq, abs_sub_comm, dist_eq_norm, norm_sub_rev y z]
  exact hstep.trans (by dsimp only [K_real]; gcongr)

end InteriorLipschitz

/-- Any continuous `V : E → ℝ` on a topological `ℝ`-module `E` vanishing outside `C` vanishes on
`frontier (C : Set E)`. -/
theorem eq_zero_of_mem_frontier {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (C : _root_.PointedCone ℝ E) {V : E → ℝ} (hcont : Continuous V)
    (hvan : ∀ x, x ∉ (C : Set E) → V x = 0) {z : E} (hz : z ∈ frontier (C : Set E)) : V z = 0 := by
  rw [frontier_eq_closure_inter_closure] at hz
  exact (Set.EqOn.closure (fun x hx ↦ hvan x hx) hcont continuous_const) hz.2

section GlobalLipschitz

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable (C : _root_.PointedCone ℝ E) {d : ℕ} {V : E → ℝ}

variable (hV_mono : ∀ ⦃x y : E⦄, y - x ∈ C → V x ≤ V y) {h : E} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
variable (hball : Metric.closedBall h δ ⊆ (C : Set E))
variable (hslice : ∀ (ξ : E) (t : ℝ), 0 ≤ t → V (ξ + t • h) - V ξ ≤ M * t * (‖ξ‖ + t) ^ (d - 1))

include hV_mono hδ hM hball hslice in
/-- **Global polynomial Lipschitz bound** for `C`-monotone `V : E → ℝ` satisfying a directional
polynomial slice bound along `h` with `Metric.closedBall h δ ⊆ C` (`0 < δ`, `0 ≤ M`). -/
theorem abs_sub_le_of_add_smul_sub_le {ξ ξ' : E} {R : ℝ} (hR : max ‖ξ‖ ‖ξ'‖ ≤ R) :
    |V ξ - V ξ'| ≤ (M / δ) * (R + 2 * R / δ) ^ (d - 1) * ‖ξ - ξ'‖ := by
  -- Step 1: Prove the one-sided bound `V y - V x ≤ (M / δ) * (R + 2 * R / δ) ^ (d - 1) * ‖x - y‖`.
  have one_side {x y : E} (hxyR : max ‖x‖ ‖y‖ ≤ R) :
      V y - V x ≤ (M / δ) * (R + 2 * R / δ) ^ (d - 1) * ‖x - y‖ := by
    have hxR : ‖x‖ ≤ R := (le_max_left ‖x‖ ‖y‖).trans hxyR
    have hyR : ‖y‖ ≤ R := (le_max_right ‖x‖ ‖y‖).trans hxyR
    have hR0 : 0 ≤ R := (norm_nonneg x).trans hxR
    have step_bound {s : ℝ} (hs : 0 < s) (hsn : ‖s⁻¹ • (y - x)‖ ≤ δ) :
        V y - V x ≤ M * s * (‖x‖ + s) ^ (d - 1) := by
      have hz : h - s⁻¹ • (y - x) ∈ C := hball <| by
        simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hsn
      have hmem : (x + s • h) - y ∈ C := by
        have heq : s • (h - s⁻¹ • (y - x)) = (x + s • h) - y := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
          abel
        exact heq ▸ C.smul_mem hs.le hz
      exact (sub_le_sub_right (hV_mono hmem) (V x)).trans (hslice x s hs.le)
    let t : ℝ := ‖x - y‖ / δ
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg (x - y)) hδ.le
    rcases ht0.eq_or_lt with ht_eq | ht_pos
    · have hnorm0 : ‖y - x‖ = 0 := by
        rw [norm_sub_rev]
        exact (div_eq_zero_iff.mp ht_eq.symm).resolve_right hδ.ne'
      have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hbd (ε : ℝ) (hε : 0 < ε) : V y - V x ≤ M * ε * (R + ε) ^ (d - 1) :=
        (step_bound hε (by rw [norm_smul, hnorm0, mul_zero]; exact hδ.le)).trans <|
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) (d - 1))
            (mul_nonneg hM hε.le)
      have htend : Filter.Tendsto (fun ε : ℝ ↦ M * ε * (R + ε) ^ (d - 1)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous fun ε : ℝ ↦ M * ε * (R + ε) ^ (d - 1) :=
          (continuous_const.mul continuous_id).mul
            ((continuous_const.add continuous_id).pow (d - 1))
        simpa only [mul_zero, zero_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (.of_forall hbd))).trans
        (by positivity)
    · have hnorm_pos : 0 < ‖x - y‖ := by
        by_contra hle
        exact ht_pos.ne' (by simp [t, le_antisymm (not_lt.mp hle) (norm_nonneg _)])
      have hsn : ‖t⁻¹ • (y - x)‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), norm_sub_rev]
        dsimp only [t]
        rw [inv_div, div_mul_cancel₀ δ hnorm_pos.ne']
      have ht_bound : t ≤ 2 * R / δ :=
        div_le_div_of_nonneg_right ((norm_sub_le x y).trans (by linarith)) hδ.le
      calc
        V y - V x ≤ M * t * (‖x‖ + t) ^ (d - 1) := step_bound ht_pos hsn
        _ ≤ M * t * (R + 2 * R / δ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (add_le_add hxR ht_bound) (d - 1))
              (mul_nonneg hM ht_pos.le)
        _ = (M / δ) * (R + 2 * R / δ) ^ (d - 1) * ‖x - y‖ := by
            dsimp only [t]
            ring
  -- Step 2: Symmetrize `ξ` and `ξ'` to conclude `|V ξ - V ξ'|`.
  rw [abs_sub_le_iff]
  exact ⟨norm_sub_rev ξ ξ' ▸ one_side (max_comm ‖ξ'‖ ‖ξ‖ ▸ hR), one_side hR⟩

include hV_mono hδ hM hball hslice in
/-- Under the global polynomial slice bound, `V` is `LipschitzOnWith` on `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_closedBall_of_add_smul_sub_le {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨(M / δ) * (R + 2 * R / δ) ^ (d - 1), by positivity⟩ V
      (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' ↦ ?_
  change dist (V ξ) (V ξ') ≤ ((M / δ) * (R + 2 * R / δ) ^ (d - 1)) * dist ξ ξ'
  rw [Real.dist_eq, dist_eq_norm]
  refine abs_sub_le_of_add_smul_sub_le C hV_mono hδ hM hball hslice (max_le ?_ ?_)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hξ
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hξ'

include hV_mono hδ hM hball hslice in
/-- Under the global polynomial slice bound, `V` is globally locally Lipschitz on `E`. -/
theorem locallyLipschitz_of_add_smul_sub_le : LocallyLipschitz V := fun x ↦
  ⟨_, Metric.closedBall 0 (‖x‖ + 1),
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball]))
      Metric.ball_subset_closedBall,
    lipschitzOnWith_closedBall_of_add_smul_sub_le C hV_mono hδ hM hball hslice (by positivity)⟩

include hV_mono hδ hM hball hslice in
/-- Under the global polynomial slice bound, `V` is continuous on `E`. -/
theorem continuous_of_add_smul_sub_le : Continuous V :=
  (locallyLipschitz_of_add_smul_sub_le C hV_mono hδ hM hball hslice).continuous

include hV_mono hδ hM hball hslice in
/-- Under the global polynomial slice bound, if `V` vanishes outside `C`, then `V` vanishes on
`frontier (C : Set E)`. -/
theorem eq_zero_of_mem_frontier_of_add_smul_sub_le
    (hvan : ∀ x, x ∉ (C : Set E) → V x = 0) {z : E} (hz : z ∈ frontier (C : Set E)) : V z = 0 :=
  eq_zero_of_mem_frontier C
    (continuous_of_add_smul_sub_le C hV_mono hδ hM hball hslice) hvan hz

end GlobalLipschitz

/-! ### Part 4: Unique Locally Lipschitz Extension from Dense Subgroups -/

section DenseSubgroupExtension

variable {E : Type*} [SeminormedAddCommGroup E] {D : AddSubgroup E} (hD : Dense (D : Set E))
variable {V₀ : D → ℝ} {L : ℝ → ℝ≥0}
variable (hlip : ∀ R ≥ 0, ∀ x y : D, ‖(x : E)‖ ≤ R → ‖(y : E)‖ ≤ R →
  |V₀ x - V₀ y| ≤ L R * ‖(x : E) - (y : E)‖)

include hlip in
private lemma exists_global_lipschitz_agree_ball_aux {R : ℝ} (hR : 0 < R) :
    ∃ g : E → ℝ, LipschitzWith (L R) g ∧ (∀ x : D, ‖(x : E)‖ ≤ R → g x = V₀ x) ∧
      ∀ a ∈ Metric.ball (0 : E) R, hD.extend V₀ a = g a := by
  classical
  let f₀ : E → ℝ := fun z ↦ if hz : z ∈ (D : Set E) then V₀ ⟨z, hz⟩ else 0
  let S : Set E := (D : Set E) ∩ Metric.closedBall (0 : E) R
  have hf₀_lip : LipschitzOnWith (L R) f₀ S := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ ⟨hz₁D, hz₁B⟩ z₂ ⟨hz₂D, hz₂B⟩ ↦ ?_
    have hn₁ : ‖z₁‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz₁B
    have hn₂ : ‖z₂‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz₂B
    rw [Real.dist_eq, dist_eq_norm]
    simp only [f₀, hz₁D, hz₂D, ↓reduceDIte]
    exact hlip R hR.le ⟨z₁, hz₁D⟩ ⟨z₂, hz₂D⟩ hn₁ hn₂
  obtain ⟨g, hg_lip, hg_eq⟩ := hf₀_lip.extend_real
  refine ⟨g, hg_lip, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · have hxS : (x : E) ∈ S := ⟨x.2, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx⟩
    exact (hg_eq hxS).symm.trans (by simp [f₀])
  · refine hD.extend_unique_at (Filter.eventually_comap.mpr <|
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ha) fun z hz x hxz ↦ ?_)
      hg_lip.continuous.continuousAt
    subst hxz
    exact (hg_eq ⟨x.2, Metric.ball_subset_closedBall hz⟩).symm.trans (by simp [f₀])

include hlip in
/-- Under bounded-ball Lipschitz bounds on a dense additive subgroup `D ≤ E`, `hD.extend V₀` is
`LipschitzOnWith (L R)` on `Metric.ball (0 : E) R` (`0 ≤ R`). -/
theorem lipschitzOnWith_ball_extend {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (L R) (hD.extend V₀) (Metric.ball 0 R) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  · obtain ⟨g, hg_lip, _, hg_ball⟩ := exists_global_lipschitz_agree_ball_aux hD hlip hR_pos
    exact LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [hg_ball a ha, hg_ball b hb]
      exact hg_lip.dist_le_mul a b

include hlip in
/-- Under bounded-ball Lipschitz bounds on a dense additive subgroup `D ≤ E`, `hD.extend V₀` is
locally Lipschitz on `E`. -/
theorem locallyLipschitz_extend : LocallyLipschitz (hD.extend V₀) := fun ξ ↦
  ⟨L (‖ξ‖ + 1), Metric.ball 0 (‖ξ‖ + 1), Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball]),
    lipschitzOnWith_ball_extend hD hlip (by positivity)⟩

include hlip in
/-- Under bounded-ball Lipschitz bounds on a dense additive subgroup `D ≤ E`, `hD.extend V₀` is
continuous on `E`. -/
theorem continuous_extend_of_bounded_lipschitz : Continuous (hD.extend V₀) :=
  (locallyLipschitz_extend hD hlip).continuous

include hlip in
/-- Under bounded-ball Lipschitz bounds on `D`, `hD.extend V₀` agrees with `V₀` on `D`. -/
theorem extend_coe_eq_of_bounded_lipschitz (x : D) : hD.extend V₀ x = V₀ x := by
  obtain ⟨g, _, hg_D, hg_ball⟩ :=
    exists_global_lipschitz_agree_ball_aux hD hlip (R := ‖(x : E)‖ + 1) (by positivity)
  exact (hg_ball x (by simp [Metric.mem_ball])).trans (hg_D x (by linarith))

include hlip in
/-- Nonnegativity of `V₀` on `D` propagates to `hD.extend V₀` on `E`. -/
theorem extend_nonneg_of_bounded_lipschitz (hnonneg : ∀ x : D, 0 ≤ V₀ x) (ξ : E) :
    0 ≤ hD.extend V₀ ξ := by
  refine closure_minimal (fun z hz ↦ ?_)
    (isClosed_Ici.preimage (continuous_extend_of_bounded_lipschitz hD hlip)) (hD ξ)
  change 0 ≤ hD.extend V₀ (⟨z, hz⟩ : D)
  rw [extend_coe_eq_of_bounded_lipschitz hD hlip ⟨z, hz⟩]
  exact hnonneg ⟨z, hz⟩

include hD hlip in
/-- **Unique continuous extension from a dense additive subgroup** under bounded-ball Lipschitz
bounds on `D` (witnessed by `hD.extend V₀`). -/
theorem existsUnique_continuous_eq_of_bounded_lipschitz :
    ∃! V_hat : E → ℝ, Continuous V_hat ∧ ∀ x : D, V_hat x = V₀ x :=
  ⟨hD.extend V₀,
    ⟨continuous_extend_of_bounded_lipschitz hD hlip, extend_coe_eq_of_bounded_lipschitz hD hlip⟩,
    fun _ ⟨hg_cont, hg_eq⟩ ↦ Continuous.ext_on hD hg_cont
      (continuous_extend_of_bounded_lipschitz hD hlip) fun z hz ↦
        (hg_eq ⟨z, hz⟩).trans (extend_coe_eq_of_bounded_lipschitz hD hlip ⟨z, hz⟩).symm⟩

end DenseSubgroupExtension

/-! ### Part 5: Domain-Authentic Sharpness Witnesses on `Fin 2 → ℝ` -/

section QuadrantSharpnessWitnesses

/-- Quadratic volume model `(x₀, x₁) ↦ (max (x 0) 0) ^ 2` on `Fin 2 → ℝ`. -/
@[expose]
def quadAlgVolume (x : Fin 2 → ℝ) : ℝ := (max (x 0) 0) ^ 2

/-- Definitional unfolding of `PaperLib.PointedCone.quadAlgVolume`. -/
theorem quadAlgVolume_def : quadAlgVolume = fun x : Fin 2 → ℝ ↦ (max (x 0) 0) ^ 2 := rfl

/-- Evaluation of `PaperLib.PointedCone.quadAlgVolume` at `x : Fin 2 → ℝ`. -/
@[grind =]
theorem quadAlgVolume_apply (x : Fin 2 → ℝ) : quadAlgVolume x = (max (x 0) 0) ^ 2 := rfl

/-- `PaperLib.PointedCone.quadAlgVolume` is nonnegative on `Fin 2 → ℝ`. -/
theorem quadAlgVolume_nonneg (x : Fin 2 → ℝ) : 0 ≤ quadAlgVolume x := sq_nonneg _

/-- `PaperLib.PointedCone.quadAlgVolume` is monotone with respect to
`PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem quadAlgVolume_mono {x y : Fin 2 → ℝ}
    (h : y - x ∈ _root_.PointedCone.positive ℝ (Fin 2 → ℝ)) :
    quadAlgVolume x ≤ quadAlgVolume y :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_nonneg.mp (h 0))) 2

/-- `PaperLib.PointedCone.quadAlgVolume` is nonnegatively homogeneous of degree `2`. -/
theorem quadAlgVolume_smul {t : ℝ} (ht : 0 ≤ t) (x : Fin 2 → ℝ) :
    quadAlgVolume (t • x) = t ^ 2 * quadAlgVolume x := by
  rw [quadAlgVolume_apply, quadAlgVolume_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_zero t, ← mul_max_of_nonneg (x 0) 0 ht, mul_zero, mul_pow]

/-- Closed-ball inclusion `Metric.closedBall ![1, 1] 1 ⊆ PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem closedBall_one_one_subset_positive :
    Metric.closedBall (![1, 1] : Fin 2 → ℝ) 1 ⊆
      (_root_.PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := fun z hz i ↦ by
  have hdist := (dist_le_pi_dist z ![1, 1] i).trans (Metric.mem_closedBall.mp hz)
  fin_cases i
  · change 0 ≤ z 0
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.dist_eq, abs_le] at hdist
    linarith
  · change 0 ≤ z 1
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, abs_le] at hdist
    linarith

/-- Directional slice bound of degree `d = 2` for `quadAlgVolume` along `h = ![1, 1]`. -/
theorem quadAlgVolume_add_smul_one_one_sub_le (ξ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    quadAlgVolume (ξ + t • (![1, 1] : Fin 2 → ℝ)) - quadAlgVolume ξ ≤
      2 * t * (‖ξ‖ + t) ^ (2 - 1) := by
  simp only [quadAlgVolume_apply, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
    mul_one, Nat.reduceSub, pow_one]
  let a : ℝ := max (ξ 0 + t) 0
  let b : ℝ := max (ξ 0) 0
  have hdiff : a - b ≤ t := by
    dsimp only [a, b]
    rcases le_total (ξ 0 + t) 0 with ha | ha <;>
      rcases le_total (ξ 0) 0 with hb | hb <;>
      simp only [ha, hb, max_eq_left, max_eq_right] <;> linarith
  have hnorm0 : |ξ 0| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ξ 0
  have ha_le : a ≤ ‖ξ‖ + t := max_le (by linarith [le_abs_self (ξ 0)]) (by positivity)
  have hb_le : b ≤ ‖ξ‖ := max_le ((le_abs_self (ξ 0)).trans hnorm0) (norm_nonneg ξ)
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  calc
    a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    _ ≤ t * (2 * (‖ξ‖ + t)) := (mul_le_mul_of_nonneg_right hdiff (add_nonneg ha0 hb0)).trans
        (mul_le_mul_of_nonneg_left (by linarith) ht)
    _ = 2 * t * (‖ξ‖ + t) := by ring

/-- `PaperLib.PointedCone.quadAlgVolume` is globally locally Lipschitz on `Fin 2 → ℝ`. -/
theorem locallyLipschitz_quadAlgVolume : LocallyLipschitz quadAlgVolume :=
  locallyLipschitz_of_add_smul_sub_le (_root_.PointedCone.positive ℝ (Fin 2 → ℝ)) (d := 2)
    (fun _ _ h ↦ quadAlgVolume_mono h) zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    closedBall_one_one_subset_positive fun ξ _ ht ↦ quadAlgVolume_add_smul_one_one_sub_le ξ ht

/-- `PaperLib.PointedCone.quadAlgVolume` is continuous on `Fin 2 → ℝ`. -/
@[fun_prop]
theorem continuous_quadAlgVolume : Continuous quadAlgVolume :=
  locallyLipschitz_quadAlgVolume.continuous

/-- Cone-monotone degree-`2` homogeneous function on `Fin 2 → ℝ` equal to `x 0 ^ 2 + x 1 ^ 2` on
`{x | 0 < x 0 ∧ 0 < x 1}` and `0` elsewhere, witnessing sharpness of the slice hypothesis. -/
@[expose]
noncomputable def interiorJumpVolume (x : Fin 2 → ℝ) : ℝ :=
  if 0 < x 0 ∧ 0 < x 1 then x 0 ^ 2 + x 1 ^ 2 else 0

/-- Definitional unfolding of `PaperLib.PointedCone.interiorJumpVolume`. -/
theorem interiorJumpVolume_def :
    interiorJumpVolume = fun x : Fin 2 → ℝ ↦ if 0 < x 0 ∧ 0 < x 1 then x 0 ^ 2 + x 1 ^ 2 else 0 :=
  rfl

/-- Evaluation of `PaperLib.PointedCone.interiorJumpVolume` at `x : Fin 2 → ℝ`. -/
@[grind =]
theorem interiorJumpVolume_apply (x : Fin 2 → ℝ) :
    interiorJumpVolume x = if 0 < x 0 ∧ 0 < x 1 then x 0 ^ 2 + x 1 ^ 2 else 0 := rfl

/-- `PaperLib.PointedCone.interiorJumpVolume` is nonnegative on `Fin 2 → ℝ`. -/
theorem interiorJumpVolume_nonneg (x : Fin 2 → ℝ) : 0 ≤ interiorJumpVolume x := by
  rw [interiorJumpVolume_apply]
  split_ifs <;> positivity

/-- `PaperLib.PointedCone.interiorJumpVolume` is monotone on
`PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem interiorJumpVolume_mono {x y : Fin 2 → ℝ}
    (h : y - x ∈ _root_.PointedCone.positive ℝ (Fin 2 → ℝ)) :
    interiorJumpVolume x ≤ interiorJumpVolume y := by
  have h0 : x 0 ≤ y 0 := sub_nonneg.mp (h 0)
  have h1 : x 1 ≤ y 1 := sub_nonneg.mp (h 1)
  rw [interiorJumpVolume_apply, interiorJumpVolume_apply]
  by_cases hx : 0 < x 0 ∧ 0 < x 1
  · have hy : 0 < y 0 ∧ 0 < y 1 := ⟨hx.1.trans_le h0, hx.2.trans_le h1⟩
    simp only [hx, hy, and_self, ↓reduceIte]
    nlinarith
  · simp only [hx, ↓reduceIte]
    split_ifs <;> positivity

/-- `PaperLib.PointedCone.interiorJumpVolume` is nonnegatively homogeneous of degree `2`. -/
theorem interiorJumpVolume_smul {t : ℝ} (ht : 0 ≤ t) (x : Fin 2 → ℝ) :
    interiorJumpVolume (t • x) = t ^ 2 * interiorJumpVolume x := by
  rw [interiorJumpVolume_apply, interiorJumpVolume_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [if_congr (by rw [mul_pos_iff_of_pos_left ht_pos, mul_pos_iff_of_pos_left ht_pos]) rfl rfl]
    split_ifs <;> ring

/-- `PaperLib.PointedCone.interiorJumpVolume` is locally Lipschitz on the interior of the first
quadrant. -/
theorem locallyLipschitzOn_interior_interiorJumpVolume :
    LocallyLipschitzOn
      (_root_.interior (_root_.PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)))
      interiorJumpVolume :=
  locallyLipschitzOn_interior (_root_.PointedCone.positive ℝ (Fin 2 → ℝ))
    interiorJumpVolume_nonneg (fun _ _ h ↦ interiorJumpVolume_mono h)
    fun _ ht x ↦ interiorJumpVolume_smul ht x

/-- The boundary point `![0, 1]` lies in `frontier (PointedCone.positive ℝ (Fin 2 → ℝ))`. -/
theorem zero_one_mem_frontier_positive :
    (![0, 1] : Fin 2 → ℝ) ∈
      frontier (_root_.PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := by
  refine ⟨subset_closure fun i ↦ by fin_cases i <;> norm_num, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hw_ball : (![-(r / 2), 1] : Fin 2 → ℝ) ∈ Metric.ball (![0, 1] : Fin 2 → ℝ) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.dist_eq, sub_zero, abs_neg,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · simp [hr]
  have hw_pos : 0 ≤ (![-(r / 2), 1] : Fin 2 → ℝ) 0 := hball hw_ball 0
  simp only [Matrix.cons_val_zero] at hw_pos
  linarith

/-- Sharpness witness: `PaperLib.PointedCone.interiorJumpVolume` fails to be continuous at
`![0, 1]`. -/
theorem not_continuousAt_interiorJumpVolume_zero_one :
    ¬ ContinuousAt interiorJumpVolume (![0, 1] : Fin 2 → ℝ) := by
  intro hcont
  let u : ℕ → Fin 2 → ℝ := fun n ↦ ![((n : ℝ) + 1)⁻¹, 1]
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 (![0, 1] : Fin 2 → ℝ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · simpa only [Fin.zero_eta, Fin.isValue, u, Matrix.cons_val_zero, one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simpa only [Fin.mk_one, Fin.isValue, u, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (tendsto_const_nhds (x := (1 : ℝ)))
  have hval0 : interiorJumpVolume (![0, 1] : Fin 2 → ℝ) = 0 := by simp [interiorJumpVolume_apply]
  have hf_tend : Filter.Tendsto (fun n : ℕ ↦ interiorJumpVolume (u n)) Filter.atTop (𝓝 0) :=
    hval0 ▸ hcont.tendsto.comp hu_tend
  have hf_ge (n : ℕ) : 1 ≤ interiorJumpVolume (u n) := by
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [interiorJumpVolume_apply]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hpos, zero_lt_one, and_self, ↓reduceIte]
    nlinarith [sq_nonneg (((n : ℝ) + 1)⁻¹)]
  linarith [ge_of_tendsto hf_tend (.of_forall hf_ge)]

end QuadrantSharpnessWitnesses

end PointedCone

end PaperLib

end
