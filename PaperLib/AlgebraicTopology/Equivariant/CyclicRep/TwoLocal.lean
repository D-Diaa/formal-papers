/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.CyclicRep.PlaneRep
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Real Sign Representations, $2^n$-Order Decompositions, and Equivariant Spheres

This module develops the $2$-local real representation theory of cyclic groups
$C_N = \mathrm{Multiplicative}(\mathbb{Z}/N\mathbb{Z})$ in `FDRep ℝ (Multiplicative (ZMod N))`
and $RO(C_N) = \mathrm{TauCeti.repRing}\ \mathbb{R}\ (\mathrm{Multiplicative}(\mathrm{ZMod}\ N))$,
together with the corresponding equivariant representation spheres $S(\lambda(j))$, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `AlgebraicTopology.cyclicSignRepresentation`, `AlgebraicTopology.cyclicSignRep`: unbundled and
  bundled 1-dimensional real sign representation $\sigma_N$ of $C_N$ for even $N$.
- `AlgebraicTopology.CyclicPlaneSphere`, `AlgebraicTopology.CyclicPlaneSphere.toComplex`,
  `AlgebraicTopology.CyclicPlaneSphere.powerFun`: the unit circle $S(\lambda(j)) \subset
  \mathbb{R}^2$ as a compact Hausdorff $C_N$-space via planar rotation by $2\pi j x / N$, its
  complex coordinate $z(u) = u_0 + i u_1$, and its pointwise $s$-power map $z \mapsto z^s$.
- `AlgebraicTopology.spherePowerEquivariantMap`: the $C_N$-equivariant continuous map
  $S(\lambda(j)) \to S(\lambda(s j))$ given by $z \mapsto z^s$.
- `AlgebraicTopology.sphereConjEquivariantHomeomorph`: complex conjugation
  $S(\lambda(j)) \simeq_{C_N} S(\lambda(N - j))$ for $j \le N$ ($N \neq 0$).
- `AlgebraicTopology.fixedPointsHomeomorphCyclicPlaneSphereTwoPowOddMul`: coordinate-identity
  homeomorphism $S(\lambda(j))^H \simeq S(\lambda(s j))^H$ for any odd $s$ and subgroup
  $H \le C_{2^n}$.

## Main results

- `AlgebraicTopology.cyclicSignRep_character`, `AlgebraicTopology.repRingCharacter_cyclicSignRep`,
  `AlgebraicTopology.of_cyclicSignRep_sq`, `AlgebraicTopology.of_cyclicSignRep_ne_one`:
  character formulas, $[\sigma_N]^2 = 1$ for arbitrary even $N$, and $[\sigma_N] \neq 1$ for
  nonzero even $N$.
- `AlgebraicTopology.of_cyclicPlaneRep_half`,
  `AlgebraicTopology.of_cyclicRegRep_eq_triv_add_sign_add_sum_planeRep_of_even`,
  `AlgebraicTopology.of_cyclicPlaneRep_two_pow_half`,
  `AlgebraicTopology.of_cyclicPlaneRep_two_pow_full`,
  `AlgebraicTopology.of_cyclicRegRep_two_pow`: even-order and $2^n$-order regular-representation
  and half-period decompositions in $RO(C_N)$.
- `AlgebraicTopology.repRingRes_cyclicSignRep`, `AlgebraicTopology.repRingFixedDim_cyclicSignRep`,
  `AlgebraicTopology.repRingFixedDim_cyclicPlaneRep_odd_mul`: $C_{2^m}$-restriction,
  fixed-point dimension of $\sigma_{2^n}$, and odd-scaling invariance of
  $\dim(\lambda(j))^{C_{2^m}}$.
- `AlgebraicTopology.fixedPoints_cyclicPlaneSphere_two_pow_eq_univ`,
  `AlgebraicTopology.fixedPoints_cyclicPlaneSphere_two_pow_eq_empty`,
  `AlgebraicTopology.mem_fixedPoints_cyclicPlaneSphere_odd_mul_iff`,
  `AlgebraicTopology.subtype_val_image_fixedPoints_cyclicPlaneSphere_two_pow_odd_mul`,
  `AlgebraicTopology.fixedPoints_cyclicPlaneSphere_two_pow_odd_mul_eq_univ_iff`,
  `AlgebraicTopology.fixedPoints_cyclicPlaneSphere_two_pow_odd_mul_eq_empty_iff`: $C_{2^m}$- and
  $H$-fixed-point characterizations for $S(\lambda(j))$ and odd-scaled spheres.
- `AlgebraicTopology.of_cyclicRegRep_four`, `AlgebraicTopology.of_cyclicSignRep_four_ne_one`,
  `AlgebraicTopology.repRingFixedDim_c4_c8_witness`,
  `AlgebraicTopology.spherePowerEquivariantMap_eight_one_three_witness`: concrete non-vacuity and
  separation witnesses on $C_4$ and $C_8$.

## References

- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer-Verlag, New York, 1977, doi:10.1007/978-1-4684-9458-7.
- T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics **98**, Springer-Verlag, New York, 1985, doi:10.1007/978-3-662-12918-0.
- T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics **8**, Walter de
  Gruyter, Berlin, 1987, doi:10.1515/9783110858372.
- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, "On the nonexistence of elements of Kervaire
  invariant one", *Annals of Mathematics* **184** (2016), no. 1, 1–262,
  doi:10.4007/annals.2016.184.1.1.

## Tags

cyclic group, representation ring, sign representation, equivariant sphere, fixed points
-/

public section

open CategoryTheory TauCeti

namespace AlgebraicTopology

/-! ### 1. Real Sign Representation of Even-Order Cyclic Groups -/

section SignRep

/-- For `1 ≤ n`, `2 ^ n` is even. -/
theorem even_two_pow {n : ℕ} (hn : 1 ≤ n) : Even (2 ^ n) :=
  Nat.even_pow.mpr ⟨even_two, by omega⟩

private lemma two_pow_div_two {n : ℕ} (hn : 1 ≤ n) : 2 ^ n / 2 = 2 ^ (n - 1) := by
  simpa [pow_one] using Nat.pow_div hn zero_lt_two

private lemma neg_one_pow_eq_of_even_iff {a b : ℕ} (h : Even a ↔ Even b) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  by_cases ha : Even a
  · rw [ha.neg_one_pow, (h.mp ha).neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp ha).neg_one_pow,
      (Nat.not_even_iff_odd.mp fun hb ↦ ha (h.mpr hb)).neg_one_pow]

private lemma even_natAbs_iff (z : ℤ) : Even z.natAbs ↔ Even z := by
  rcases Int.natAbs_eq z with h | h
  · simpa [← Int.even_natCast] using congrArg Even h.symm
  · simpa [← Int.even_natCast, even_neg] using congrArg Even h.symm

private lemma zmod_zero_even_val_add (a b : ℤ) :
    Even (Int.natAbs (a + b)) ↔ Even (Int.natAbs a + Int.natAbs b) := by
  rw [even_natAbs_iff, Int.even_add, Nat.even_add, even_natAbs_iff, even_natAbs_iff]

private lemma neg_one_pow_zmod_val_add {N : ℕ} (hN : Even N) (x y : ZMod N) :
    (-1 : ℝ) ^ (x + y).val = (-1 : ℝ) ^ x.val * (-1 : ℝ) ^ y.val := by
  rw [← pow_add]
  apply neg_one_pow_eq_of_even_iff
  by_cases hN0 : N = 0
  · subst hN0
    exact zmod_zero_even_val_add x y
  · have : NeZero N := ⟨hN0⟩
    rw [ZMod.val_add]
    have h1 : Even ((x.val + y.val) % N + N * ((x.val + y.val) / N)) ↔
        Even (x.val + y.val) := by
      rw [Nat.mod_add_div]
    rw [Nat.even_add] at h1
    simpa [hN.mul_right _] using h1

/-- Unbundled 1D real sign representation of `Multiplicative (ZMod N)` for even `N`, sending `g`
to scalar multiplication by `(-1 : ℝ) ^ (Multiplicative.toAdd g).val`. -/
@[expose] noncomputable def cyclicSignRepresentation (N : ℕ) (hN : Even N) :
    Representation ℝ (Multiplicative (ZMod N)) ℝ where
  toFun g := ((-1 : ℝ) ^ (Multiplicative.toAdd g).val) • LinearMap.id
  map_one' := by
    simp only [toAdd_one, ZMod.val_zero, pow_zero, one_smul]
    rfl
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun v ↦ ?_
    change (-1 : ℝ) ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val * v =
      (-1 : ℝ) ^ (Multiplicative.toAdd g₁).val * ((-1 : ℝ) ^ (Multiplicative.toAdd g₂).val * v)
    rw [neg_one_pow_zmod_val_add hN, mul_assoc]

@[simp, grind =] lemma cyclicSignRepresentation_apply (N : ℕ) (hN : Even N)
    (g : Multiplicative (ZMod N)) :
    cyclicSignRepresentation N hN g =
      ((-1 : ℝ) ^ (Multiplicative.toAdd g).val) • LinearMap.id := rfl

/-- Genuine 1D real sign representation $\sigma$ of
$C_N = \mathrm{Multiplicative}(\mathbb{Z}/N\mathbb{Z})$ for even $N$. -/
@[expose] noncomputable def cyclicSignRep (N : ℕ) (hN : Even N) :
    FDRep ℝ (Multiplicative (ZMod N)) :=
  FDRep.of (cyclicSignRepresentation N hN)

lemma cyclicSignRep_def (N : ℕ) (hN : Even N) :
    cyclicSignRep N hN = FDRep.of (cyclicSignRepresentation N hN) := rfl

@[simp, grind =] theorem cyclicSignRep_character (N : ℕ) (hN : Even N)
    (g : Multiplicative (ZMod N)) :
    (cyclicSignRep N hN).character g = (-1 : ℝ) ^ (Multiplicative.toAdd g).val := by
  change LinearMap.trace ℝ ℝ (cyclicSignRepresentation N hN g) = _
  rw [cyclicSignRepresentation_apply]
  simp

@[simp] theorem repRingCharacter_cyclicSignRep (N : ℕ) (hN : Even N)
    (g : Multiplicative (ZMod N)) :
    repRingCharacter ℝ (Multiplicative (ZMod N)) (SplitK0.of (cyclicSignRep N hN)) g =
      (-1 : ℝ) ^ (Multiplicative.toAdd g).val := by
  rw [repRingCharacter_of, cyclicSignRep_character]

/-- In $RO(C_N)$ for any even $N$ (including $N = 0$), the sign representation satisfies
$[\sigma]^2 = 1$. -/
@[simp] theorem of_cyclicSignRep_sq (N : ℕ) (hN : Even N) :
    SplitK0.of (cyclicSignRep N hN) ^ 2 = 1 := by
  rw [pow_two, SplitK0.of_mul_of, SplitK0.one_def]
  refine SplitK0.of_congr (Action.mkIso (LinearEquiv.toFGModuleCatIso (TensorProduct.lid ℝ ℝ))
    fun g ↦ ?_)
  ext1
  change ((TensorProduct.lid ℝ ℝ).toLinearMap ∘ₗ
      TensorProduct.map (cyclicSignRepresentation N hN g) (cyclicSignRepresentation N hN g)) =
    LinearMap.id ∘ₗ (TensorProduct.lid ℝ ℝ).toLinearMap
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    cyclicSignRepresentation_apply, LinearMap.smul_apply, LinearMap.id_apply,
    TensorProduct.lid_tmul, smul_eq_mul]
  have hsq : (-1 : ℝ) ^ (Multiplicative.toAdd g).val *
      (-1 : ℝ) ^ (Multiplicative.toAdd g).val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc ((-1 : ℝ) ^ (Multiplicative.toAdd g).val * a) *
        ((-1 : ℝ) ^ (Multiplicative.toAdd g).val * b)
      = ((-1 : ℝ) ^ (Multiplicative.toAdd g).val *
          (-1 : ℝ) ^ (Multiplicative.toAdd g).val) * (a * b) := by ring
    _ = a * b := by rw [hsq, one_mul]

/-- For every nonzero even integer $N$, $[\sigma] \neq 1$ in $RO(C_N)$. -/
theorem of_cyclicSignRep_ne_one {N : ℕ} (hN : Even N) [NeZero N] :
    SplitK0.of (cyclicSignRep N hN) ≠ 1 := by
  intro heq
  have hchar := congrArg (fun x ↦
    repRingCharacter ℝ (Multiplicative (ZMod N)) x (Multiplicative.ofAdd (1 : ZMod N))) heq
  have h1lt : 1 < N := by
    have hN0 : N ≠ 0 := NeZero.ne N
    rcases hN with ⟨m, rfl⟩
    omega
  have hval : (1 : ZMod N).val = 1 := by
    simpa using ZMod.val_natCast_of_lt h1lt
  simp only [repRingCharacter_cyclicSignRep, toAdd_ofAdd, hval, pow_one, map_one,
    Pi.one_apply] at hchar
  norm_num at hchar

end SignRep

/-! ### 2. Even-Order and $2^n$-Order Decompositions in $RO(C_N)$ -/

section EvenDecomp

/-- For nonzero even $N$, the half-period rotation representation $\lambda(N/2)$ splits in
$RO(C_N)$ as $2 [\sigma]$. -/
theorem of_cyclicPlaneRep_half {N : ℕ} (hN : Even N) [NeZero N] :
    SplitK0.of (cyclicPlaneRep N (N / 2)) = 2 • SplitK0.of (cyclicSignRep N hN) := by
  apply repRingCharacter_injective
  ext g
  obtain ⟨x, rfl⟩ : ∃ x : ZMod N, Multiplicative.ofAdd x = g := ⟨Multiplicative.toAdd g, rfl⟩
  rw [repRingCharacter_cyclicPlaneRep, map_nsmul, Pi.smul_apply,
    repRingCharacter_cyclicSignRep, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat]
  have hN_r : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hhalf : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.mp hN)
  rw [show 2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (x.val : ℝ) / (N : ℝ) = (x.val : ℝ) * Real.pi by
      calc 2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (x.val : ℝ) / (N : ℝ)
          = ((N / 2 : ℕ) : ℝ) * 2 * (Real.pi * (x.val : ℝ)) / (N : ℝ) := by ring
        _ = (N : ℝ) * (Real.pi * (x.val : ℝ)) / (N : ℝ) := by rw [hhalf]
        _ = (x.val : ℝ) * Real.pi := by field_simp [hN_r],
    Real.cos_nat_mul_pi]

/-- Regular-representation decomposition in $RO(C_N)$ for any nonzero even integer $N$:
$[\rho_N] = [1] + [\sigma] + \sum_{j=1}^{N/2 - 1} [\lambda(j)]$. -/
theorem of_cyclicRegRep_eq_triv_add_sign_add_sum_planeRep_of_even {N : ℕ} (hN : Even N)
    [NeZero N] :
    SplitK0.of (cyclicRegRep N) =
      SplitK0.of (cyclicTrivRep N) + SplitK0.of (cyclicSignRep N hN) +
        ∑ j ∈ Finset.Icc 1 (N / 2 - 1), SplitK0.of (cyclicPlaneRep N j) := by
  rcases even_iff_two_dvd.mp hN with ⟨M, hM⟩
  have hM_pos : 1 ≤ M := by
    have hN0 : N ≠ 0 := NeZero.ne N
    omega
  have hhalf_eq : N / 2 = M := by omega
  have htwo : 2 • SplitK0.of (cyclicRegRep N) =
      2 • (SplitK0.of (cyclicTrivRep N) + SplitK0.of (cyclicSignRep N hN) +
        ∑ j ∈ Finset.Icc 1 (N / 2 - 1), SplitK0.of (cyclicPlaneRep N j)) := by
    rw [← sum_Icc_of_cyclicPlaneRep_eq_two_smul_regRep N,
      show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show Finset.Icc 1 (N - 1) =
          insert M (Finset.Icc 1 (M - 1) ∪ Finset.Icc (M + 1) (N - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega,
      Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    have hlast : SplitK0.of (cyclicPlaneRep N N) = 2 • SplitK0.of (cyclicTrivRep N) := by
      simpa using (of_cyclicPlaneRep_add_period N 0).trans (of_cyclicPlaneRep_zero N)
    have hmid : SplitK0.of (cyclicPlaneRep N M) = 2 • SplitK0.of (cyclicSignRep N hN) := by
      simpa [hhalf_eq] using of_cyclicPlaneRep_half hN
    have hupper : ∑ j ∈ Finset.Icc (M + 1) (N - 1), SplitK0.of (cyclicPlaneRep N j) =
        ∑ j ∈ Finset.Icc 1 (N / 2 - 1), SplitK0.of (cyclicPlaneRep N j) :=
      Finset.sum_bij (fun j _ ↦ N - j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun b hb ↦ ⟨N - b, by simp only [Finset.mem_Icc] at hb ⊢; omega,
          by simp only [Finset.mem_Icc] at hb; omega⟩)
        fun j hj ↦ (of_cyclicPlaneRep_sub N j
          (by simp only [Finset.mem_Icc] at hj; omega)).symm
    have hlow : Finset.Icc 1 (M - 1) = Finset.Icc 1 (N / 2 - 1) := by rw [hhalf_eq]
    rw [hlast, hmid, hupper, hlow, smul_add, smul_add]
    simp only [two_smul]
    abel
  apply repRingCharacter_injective
  ext g
  have hchar := congrFun (congrArg (repRingCharacter ℝ (Multiplicative (ZMod N))) htwo) g
  rw [map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat] at hchar
  linarith

/-- For $1 \le n$, the half-period rotation representation $\lambda(2^{n-1})$ of $C_{2^n}$ splits
in $RO(C_{2^n})$ as $2 [\sigma]$. -/
theorem of_cyclicPlaneRep_two_pow_half {n : ℕ} (hn : 1 ≤ n) :
    SplitK0.of (cyclicPlaneRep (2 ^ n) (2 ^ (n - 1))) =
      2 • SplitK0.of (cyclicSignRep (2 ^ n) (even_two_pow hn)) := by
  simpa [two_pow_div_two hn] using of_cyclicPlaneRep_half (even_two_pow hn)

/-- For every $n \in \mathbb{N}$, $[\lambda(2^n)] = 2 [1]$ in $RO(C_{2^n})$. -/
theorem of_cyclicPlaneRep_two_pow_full (n : ℕ) :
    SplitK0.of (cyclicPlaneRep (2 ^ n) (2 ^ n)) = 2 • SplitK0.of (cyclicTrivRep (2 ^ n)) := by
  simpa using (of_cyclicPlaneRep_add_period (2 ^ n) 0).trans (of_cyclicPlaneRep_zero (2 ^ n))

/-- Regular-representation decomposition in $RO(C_{2^n})$ for $1 \le n$:
$[\rho_{2^n}] = 1 + [\sigma] + \sum_{j=1}^{2^{n-1} - 1} [\lambda(j)]$. -/
theorem of_cyclicRegRep_two_pow {n : ℕ} (hn : 1 ≤ n) :
    SplitK0.of (cyclicRegRep (2 ^ n)) =
      1 + SplitK0.of (cyclicSignRep (2 ^ n) (even_two_pow hn)) +
        ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1) - 1), SplitK0.of (cyclicPlaneRep (2 ^ n) j) := by
  simpa [two_pow_div_two hn, of_cyclicTrivRep_eq_one] using
    of_cyclicRegRep_eq_triv_add_sign_add_sum_planeRep_of_even (even_two_pow hn)

end EvenDecomp

/-! ### 3. Subgroup Fixed-Point Dimensions and Restriction on $C_{2^n}$ -/

section TwoPowFixedDim

private lemma val_cyclicSubgroupHom_two_pow {m n : ℕ} (hm : m ≤ n) (x : ZMod (2 ^ m)) :
    (Multiplicative.toAdd (cyclicSubgroupHom 2 hm (Multiplicative.ofAdd x))).val =
      2 ^ (n - m) * x.val := by
  simp only [cyclicSubgroupHom_apply, toAdd_ofAdd]
  apply ZMod.val_natCast_of_lt
  calc 2 ^ (n - m) * x.val < 2 ^ (n - m) * 2 ^ m :=
        Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (pow_pos (by decide) _)
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hm]

/-- Restricting $[\sigma] \in RO(C_{2^n})$ along $C_{2^m} \hookrightarrow C_{2^n}$ ($1 \le m
\le n$) yields $[\sigma]$ on $C_{2^m}$ if $m = n$ and $1$ if $m < n$. -/
theorem repRingRes_cyclicSignRep {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) :
    repRingRes ℝ (cyclicSubgroupHom 2 hm)
        (SplitK0.of (cyclicSignRep (2 ^ n) (even_two_pow (hm_pos.trans hm)))) =
      if m = n then SplitK0.of (cyclicSignRep (2 ^ m) (even_two_pow hm_pos)) else 1 := by
  apply repRingCharacter_injective
  ext g
  obtain ⟨x, rfl⟩ : ∃ x : ZMod (2 ^ m), Multiplicative.ofAdd x = g :=
    ⟨Multiplicative.toAdd g, rfl⟩
  rw [repRingCharacter_repRingRes_apply, repRingCharacter_cyclicSignRep,
    val_cyclicSubgroupHom_two_pow hm x]
  split_ifs with hmn
  · subst hmn
    simp
  · have hlt : 1 ≤ n - m := by omega
    have heven : Even (2 ^ (n - m) * x.val) := (even_two_pow hlt).mul_right x.val
    rw [heven.neg_one_pow, map_one, Pi.one_apply]

private lemma sum_neg_one_pow_range_even {N : ℕ} (hN : Even N) :
    ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k = 0 := by
  rcases hN with ⟨M, rfl⟩
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show M + 1 + (M + 1) = (M + M) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp [pow_succ]

/-- The $C_{2^m}$-fixed-point dimension of $\sigma$ in $RO(C_{2^n})$ ($1 \le n$, $m \le n$) is
`1` when $m < n$ and `0` when $m = n$. -/
theorem repRingFixedDim_cyclicSignRep {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    repRingFixedDim 2 hm (SplitK0.of (cyclicSignRep (2 ^ n) (even_two_pow hn))) =
      if m < n then 1 else 0 := by
  by_cases hm_pos : 1 ≤ m
  · have hres := repRingRes_cyclicSignRep hm_pos hm
    apply Int.cast_injective (α := ℝ)
    rw [intCast_repRingFixedDim, hres]
    by_cases hlt : m < n
    · rw [ite_eq_left hlt, ite_eq_right hlt.ne]
      simp only [Int.cast_one, repRingPairing_apply, map_one, Pi.one_apply, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    · have heq : m = n := le_antisymm hm (not_lt.mp hlt)
      subst heq
      rw [ite_eq_right (lt_irrefl m), ite_eq_left rfl]
      simp only [Int.cast_zero, repRingPairing_apply]
      have hsum : ∑ g : Multiplicative (ZMod (2 ^ m)),
          repRingCharacter ℝ (Multiplicative (ZMod (2 ^ m)))
            (SplitK0.of (cyclicSignRep (2 ^ m) (even_two_pow hm_pos))) g *
          repRingCharacter ℝ (Multiplicative (ZMod (2 ^ m))) 1 g⁻¹ =
          ∑ k ∈ Finset.range (2 ^ m), (-1 : ℝ) ^ k := by
        refine Finset.sum_bij (fun g _ ↦ (Multiplicative.toAdd g).val)
          (fun g _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
          (fun _ _ _ _ h ↦ congrArg Multiplicative.ofAdd (ZMod.val_injective (2 ^ m) h))
          (fun k hk ↦ ⟨Multiplicative.ofAdd (k : ZMod (2 ^ m)), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
          fun g _ ↦ by
            simp only [map_one, Pi.one_apply, mul_one, repRingCharacter_cyclicSignRep]
      rw [hsum, sum_neg_one_pow_range_even (even_two_pow hn), mul_zero]
  · have hm0 : m = 0 := by omega
    subst hm0
    have hpos : 0 < n := hn
    simp only [repRingFixedDim_zero_eq_rank, repRingRank_of, hpos, ↓reduceIte]
    change (Module.finrank ℝ ℝ : ℤ) = 1
    simp

/-- Scaling the winding number of $\lambda(j)$ by any odd natural number $s$ preserves all
$C_{2^m}$-fixed-point dimensions on $RO(C_{2^n})$. -/
theorem repRingFixedDim_cyclicPlaneRep_odd_mul {m n : ℕ} (hm : m ≤ n) {s : ℕ} (hs : Odd s)
    (j : ℕ) :
    repRingFixedDim 2 hm (SplitK0.of (cyclicPlaneRep (2 ^ n) (s * j))) =
      repRingFixedDim 2 hm (SplitK0.of (cyclicPlaneRep (2 ^ n) j)) := by
  rw [repRingFixedDim_cyclicPlaneRep 2 hm, repRingFixedDim_cyclicPlaneRep 2 hm]
  have hcop : Nat.Coprime (2 ^ m) s := (Nat.coprime_two_left.mpr hs).pow_left m
  simp only [hcop.dvd_mul_left]

end TwoPowFixedDim

/-! ### 4. Equivariant Representation Spheres $S(\lambda(j))$ and Equivariant Maps -/

section CyclicPlaneSpheres

/-- The unit circle $S(\lambda(j)) = S^1 \subset \mathbb{R}^2$ carrying the $C_N$-action by
planar rotation through angle $2\pi j x / N$. -/
@[expose] def CyclicPlaneSphere (_N _j : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

lemma cyclicPlaneSphere_def (N j : ℕ) :
    CyclicPlaneSphere N j = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

namespace CyclicPlaneSphere

variable {N j : ℕ}

/-- `CyclicPlaneSphere N j` carries the subspace topology induced from
`EuclideanSpace ℝ (Fin 2)`. -/
instance instTopologicalSpace : TopologicalSpace (CyclicPlaneSphere N j) :=
  instTopologicalSpaceSubtype

/-- `CyclicPlaneSphere N j` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceSubtype : T2Space (CyclicPlaneSphere N j) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))

/-- `CyclicPlaneSphere N j` is a compact topological space. -/
instance instCompactSpaceSubtype : CompactSpace (CyclicPlaneSphere N j) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- `CyclicPlaneSphere N j` coerces into `EuclideanSpace ℝ (Fin 2)`. -/
instance instCoe : CoeOut (CyclicPlaneSphere N j) (EuclideanSpace ℝ (Fin 2)) where
  coe x := x.1

/-- The canonical inclusion `CyclicPlaneSphere N j → EuclideanSpace ℝ (Fin 2)` is continuous. -/
lemma continuous_val : Continuous (fun x : CyclicPlaneSphere N j ↦ x.1) :=
  continuous_subtype_val

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun x : CyclicPlaneSphere N j ↦ x.1 i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_val

private lemma continuous_subtype_toLp_fin2 {f : Fin 2 → CyclicPlaneSphere N j → ℝ}
    (hf : ∀ i : Fin 2, Continuous (f i))
    (hmem : ∀ x : CyclicPlaneSphere N j,
      WithLp.toLp 2 (fun i ↦ f i x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Continuous (fun x : CyclicPlaneSphere N j ↦
      (⟨WithLp.toLp 2 (fun i ↦ f i x),
        hmem x⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  apply Continuous.subtype_mk
  rw [← (EuclideanSpace.equiv (Fin 2) ℝ).comp_continuous_iff, continuous_pi_iff]
  exact hf

/-- Two points of `CyclicPlaneSphere N j` are equal if their coordinates in
`EuclideanSpace ℝ (Fin 2)` are equal. -/
@[ext] lemma ext {x y : CyclicPlaneSphere N j} (h : ∀ i : Fin 2, x.1 i = y.1 i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- A vector `v : EuclideanSpace ℝ (Fin 2)` lies on the unit circle if and only if
`(v 0) ^ 2 + (v 1) ^ 2 = 1`. -/
lemma mem_sphere_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, Fin.sum_univ_two, one_pow]

/-- Every `x : CyclicPlaneSphere N j` satisfies `(x.1 0) ^ 2 + (x.1 1) ^ 2 = 1`. -/
lemma sq_add_sq_val (x : CyclicPlaneSphere N j) : (x.1 0) ^ 2 + (x.1 1) ^ 2 = 1 :=
  (mem_sphere_iff x.1).mp x.2

/-- The canonical basepoint `(1, 0) : CyclicPlaneSphere N j`. -/
@[expose] def basePoint (N j : ℕ) : CyclicPlaneSphere N j :=
  ⟨WithLp.toLp 2 ![1, 0], by rw [mem_sphere_iff]; norm_num⟩

@[simp, grind =] lemma basePoint_zero : (basePoint N j).1 0 = 1 := rfl

@[simp, grind =] lemma basePoint_one : (basePoint N j).1 1 = 0 := rfl

/-- `CyclicPlaneSphere N j` is nonempty. -/
instance instNonempty : Nonempty (CyclicPlaneSphere N j) := ⟨basePoint N j⟩

/-- Complex coordinate `x.1 0 + x.1 1 * I` of a point `x : CyclicPlaneSphere N j`. -/
@[expose] def toComplex (x : CyclicPlaneSphere N j) : ℂ := ⟨x.1 0, x.1 1⟩

lemma toComplex_def (x : CyclicPlaneSphere N j) : toComplex x = ⟨x.1 0, x.1 1⟩ := rfl

@[simp, grind =] lemma toComplex_re (x : CyclicPlaneSphere N j) : (toComplex x).re = x.1 0 := rfl

@[simp, grind =] lemma toComplex_im (x : CyclicPlaneSphere N j) : (toComplex x).im = x.1 1 := rfl

lemma toComplex_eq_ofReal_add_mul_I (x : CyclicPlaneSphere N j) :
    toComplex x = (x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

lemma toComplex_injective : Function.Injective (toComplex (N := N) (j := j)) := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

@[simp, grind =] lemma normSq_toComplex (x : CyclicPlaneSphere N j) :
    Complex.normSq (toComplex x) = 1 := by
  simpa [Complex.normSq_apply, sq] using sq_add_sq_val x

@[simp, grind =] lemma norm_toComplex (x : CyclicPlaneSphere N j) : ‖toComplex x‖ = 1 := by
  have h := normSq_toComplex x
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (toComplex x)]

lemma toComplex_ne_zero (x : CyclicPlaneSphere N j) : toComplex x ≠ 0 := by
  intro h; have := norm_toComplex x; rw [h, norm_zero] at this; exact one_ne_zero this.symm

lemma continuous_toComplex : Continuous (toComplex (N := N) (j := j)) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_coord 0).prodMk (continuous_coord 1))

private lemma planeRotation_sq_sum (θ : ℝ) (v : Fin 2 → ℝ) (hv : (v 0) ^ 2 + (v 1) ^ 2 = 1) :
    (planeRotation θ v 0) ^ 2 + (planeRotation θ v 1) ^ 2 = 1 := by
  simp only [planeRotation_apply_zero, planeRotation_apply_one]
  calc (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, hv, mul_one]

/-- Scalar multiplication of `Multiplicative (ZMod N)` on `CyclicPlaneSphere N j` via the
rotation representation `cyclicPlaneRepresentation N j`. -/
noncomputable instance instSMul :
    SMul (Multiplicative (ZMod N)) (CyclicPlaneSphere N j) where
  smul g x :=
    ⟨WithLp.toLp 2 (cyclicPlaneRepresentation N j g x.1.ofLp), by
      rw [mem_sphere_iff]
      exact planeRotation_sq_sum _ x.1.ofLp (sq_add_sq_val x)⟩

/-- Coordinate `0` of `g • x` on `CyclicPlaneSphere N j`. -/
@[simp, grind =] lemma val_smul_zero (g : Multiplicative (ZMod N)) (x : CyclicPlaneSphere N j) :
    (g • x).1 0 =
      Real.cos (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) * x.1 0 -
        Real.sin (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) *
          x.1 1 := rfl

/-- Coordinate `1` of `g • x` on `CyclicPlaneSphere N j`. -/
@[simp, grind =] lemma val_smul_one (g : Multiplicative (ZMod N)) (x : CyclicPlaneSphere N j) :
    (g • x).1 1 =
      Real.sin (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) * x.1 0 +
        Real.cos (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) *
          x.1 1 := rfl

/-- Complex action formula on `CyclicPlaneSphere N j`: `g • x` multiplies `toComplex x` by
`exp (i * 2π j x.val / N)`. -/
@[simp, grind =] lemma toComplex_smul (g : Multiplicative (ZMod N)) (x : CyclicPlaneSphere N j) :
    toComplex (g • x) =
      Complex.exp
        ((2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ) : ℝ) * Complex.I) *
        toComplex x := by
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      val_smul_zero, val_smul_one, toComplex_re, toComplex_im] <;>
    ring

/-- `Multiplicative (ZMod N)` acts on `CyclicPlaneSphere N j` by planar rotations. -/
noncomputable instance instMulAction :
    MulAction (Multiplicative (ZMod N)) (CyclicPlaneSphere N j) where
  one_smul x := by
    ext i
    change cyclicPlaneRepresentation N j 1 x.1.ofLp i = x.1 i
    rw [map_one]
    rfl
  mul_smul g₁ g₂ x := by
    ext i
    change cyclicPlaneRepresentation N j (g₁ * g₂) x.1.ofLp i =
      cyclicPlaneRepresentation N j g₁ (cyclicPlaneRepresentation N j g₂ x.1.ofLp) i
    rw [map_mul]
    rfl

/-- For each `g : Multiplicative (ZMod N)`, scalar multiplication `fun x ↦ g • x` on
`CyclicPlaneSphere N j` is continuous. -/
lemma continuous_const_smul_sphere (g : Multiplicative (ZMod N)) :
    Continuous (fun x : CyclicPlaneSphere N j ↦ g • x) := by
  refine continuous_subtype_toLp_fin2 (N := N) (j := j) ?_ ?_
  intro i
  fin_cases i
  · exact (continuous_const.mul (continuous_coord 0)).sub
      (continuous_const.mul (continuous_coord 1))
  · exact (continuous_const.mul (continuous_coord 0)).add
      (continuous_const.mul (continuous_coord 1))

/-- `CyclicPlaneSphere N j` has continuous constant scalar multiplication by
`Multiplicative (ZMod N)`. -/
noncomputable instance instContinuousConstSMul :
    ContinuousConstSMul (Multiplicative (ZMod N)) (CyclicPlaneSphere N j) where
  continuous_const_smul := continuous_const_smul_sphere

/-- `CyclicPlaneSphere N j` has jointly continuous scalar multiplication by
`Multiplicative (ZMod N)`. -/
noncomputable instance instContinuousSMul :
    ContinuousSMul (Multiplicative (ZMod N)) (CyclicPlaneSphere N j) where
  continuous_smul := continuous_prod_of_discrete_left.mpr continuous_const_smul_sphere

/-- Pointwise complex power map $z \mapsto z^s$ from `CyclicPlaneSphere N j` to
`CyclicPlaneSphere N (s * j)`. -/
@[expose] noncomputable def powerFun (N j s : ℕ) (x : CyclicPlaneSphere N j) :
    CyclicPlaneSphere N (s * j) :=
  ⟨WithLp.toLp 2 ![(((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s).re,
      (((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s).im], by
    rw [mem_sphere_iff]
    have hnsq : Complex.normSq (((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s) = 1 := by
      rw [map_pow, ← toComplex_eq_ofReal_add_mul_I, normSq_toComplex, one_pow]
    simpa [Complex.normSq_apply, sq] using hnsq⟩

@[simp, grind =] lemma toComplex_powerFun (N j s : ℕ) (x : CyclicPlaneSphere N j) :
    toComplex (powerFun N j s x) = (toComplex x) ^ s := by
  apply Complex.ext
  · change (((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s).re = ((toComplex x) ^ s).re
    rw [toComplex_eq_ofReal_add_mul_I]
  · change (((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s).im = ((toComplex x) ^ s).im
    rw [toComplex_eq_ofReal_add_mul_I]

end CyclicPlaneSphere

/-- The `s`-power equivariant map $S(\lambda(j)) \to S(\lambda(sj))$ defined in complex
coordinates by $z \mapsto z^s = (x_0 + i x_1)^s$. -/
@[expose] noncomputable def spherePowerEquivariantMap (N j s : ℕ) :
    EquivariantMap (Multiplicative (ZMod N))
      (CyclicPlaneSphere N j) (CyclicPlaneSphere N (s * j)) where
  toContinuousMap :=
    { toFun := CyclicPlaneSphere.powerFun N j s
      continuous_toFun := by
        have hz : Continuous (fun x : CyclicPlaneSphere N j ↦
            ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s) :=
          ((Complex.continuous_ofReal.comp (CyclicPlaneSphere.continuous_coord 0)).add
            ((Complex.continuous_ofReal.comp (CyclicPlaneSphere.continuous_coord 1)).mul
              continuous_const)).pow s
        refine CyclicPlaneSphere.continuous_subtype_toLp_fin2 (N := N) (j := j) ?_ ?_
        intro i
        fin_cases i
        · exact Complex.continuous_re.comp hz
        · exact Complex.continuous_im.comp hz }
  map_smul' g x := by
    apply CyclicPlaneSphere.toComplex_injective
    change CyclicPlaneSphere.toComplex (CyclicPlaneSphere.powerFun N j s (g • x)) =
      CyclicPlaneSphere.toComplex (g • CyclicPlaneSphere.powerFun N j s x)
    rw [CyclicPlaneSphere.toComplex_powerFun, CyclicPlaneSphere.toComplex_smul, mul_pow,
      ← Complex.exp_nat_mul, CyclicPlaneSphere.toComplex_smul,
      CyclicPlaneSphere.toComplex_powerFun]
    congr 2
    push_cast
    ring

@[simp, grind =] lemma spherePowerEquivariantMap_apply_zero (N j s : ℕ)
    (x : CyclicPlaneSphere N j) :
    (spherePowerEquivariantMap N j s x).1 0 =
      (((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s).re := rfl

@[simp, grind =] lemma spherePowerEquivariantMap_apply_one (N j s : ℕ)
    (x : CyclicPlaneSphere N j) :
    (spherePowerEquivariantMap N j s x).1 1 =
      (((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) ^ s).im := rfl

@[simp, grind =] lemma toComplex_spherePowerEquivariantMap (N j s : ℕ)
    (x : CyclicPlaneSphere N j) :
    CyclicPlaneSphere.toComplex (spherePowerEquivariantMap N j s x) =
      (CyclicPlaneSphere.toComplex x) ^ s :=
  CyclicPlaneSphere.toComplex_powerFun N j s x

private lemma continuous_conj_sphere (N a : ℕ) :
    Continuous (fun x : CyclicPlaneSphere N a ↦
      (⟨WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => x.1 0 | 1 => -x.1 1, by
        rw [CyclicPlaneSphere.mem_sphere_iff]
        simpa [neg_sq] using CyclicPlaneSphere.sq_add_sq_val x⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  refine CyclicPlaneSphere.continuous_subtype_toLp_fin2 (N := N) (j := a) ?_ ?_
  intro i
  fin_cases i
  · exact CyclicPlaneSphere.continuous_coord 0
  · exact (CyclicPlaneSphere.continuous_coord 1).neg

/-- Complex conjugation `(x₀, x₁) ↦ (x₀, -x₁)` as a `C_N`-equivariant homeomorphism
`CyclicPlaneSphere N j ≃ₜ_{C_N} CyclicPlaneSphere N (N - j)` for `j ≤ N` (`[NeZero N]`). -/
@[expose] noncomputable def sphereConjEquivariantHomeomorph (N j : ℕ) [NeZero N] (hj : j ≤ N) :
    EquivariantHomeomorph (Multiplicative (ZMod N))
      (CyclicPlaneSphere N j) (CyclicPlaneSphere N (N - j)) where
  toHomeomorph :=
    { toFun := fun x ↦
        ⟨WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => x.1 0 | 1 => -x.1 1, by
          rw [CyclicPlaneSphere.mem_sphere_iff]
          simpa [neg_sq] using CyclicPlaneSphere.sq_add_sq_val x⟩
      invFun := fun x ↦
        ⟨WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => x.1 0 | 1 => -x.1 1, by
          rw [CyclicPlaneSphere.mem_sphere_iff]
          simpa [neg_sq] using CyclicPlaneSphere.sq_add_sq_val x⟩
      left_inv x := by ext i; fin_cases i <;> simp
      right_inv x := by ext i; fin_cases i <;> simp
      continuous_toFun := by exact continuous_conj_sphere N j
      continuous_invFun := by exact continuous_conj_sphere N (N - j) }
  map_smul' g x := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hang : 2 * Real.pi * ((N - j : ℕ) : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ) =
        -(2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) +
          ((Multiplicative.toAdd g).val : ℝ) * (2 * Real.pi) := by
      rw [Nat.cast_sub hj]
      field_simp [hN]
      ring
    have hcos : Real.cos (2 * Real.pi * ((N - j : ℕ) : ℝ) *
          ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) =
        Real.cos (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) := by
      rw [hang, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    have hsin : Real.sin (2 * Real.pi * ((N - j : ℕ) : ℝ) *
          ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) =
        -Real.sin (2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / (N : ℝ)) := by
      rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    let conjX : CyclicPlaneSphere N (N - j) :=
      ⟨WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => x.1 0 | 1 => -x.1 1, by
        rw [CyclicPlaneSphere.mem_sphere_iff]
        simpa [neg_sq] using CyclicPlaneSphere.sq_add_sq_val x⟩
    apply CyclicPlaneSphere.toComplex_injective
    apply Complex.ext
    · change (g • x).1 0 = (g • conjX).1 0
      rw [CyclicPlaneSphere.val_smul_zero, CyclicPlaneSphere.val_smul_zero, hcos, hsin]
      change _ = Real.cos _ * x.1 0 - -Real.sin _ * (-x.1 1)
      ring
    · change -(g • x).1 1 = (g • conjX).1 1
      rw [CyclicPlaneSphere.val_smul_one, CyclicPlaneSphere.val_smul_one, hcos, hsin]
      change -(_ + _) = -Real.sin _ * x.1 0 + Real.cos _ * (-x.1 1)
      ring

@[simp, grind =] lemma sphereConjEquivariantHomeomorph_apply_zero (N j : ℕ) [NeZero N]
    (hj : j ≤ N) (x : CyclicPlaneSphere N j) :
    (sphereConjEquivariantHomeomorph N j hj x).1 0 = x.1 0 := rfl

@[simp, grind =] lemma sphereConjEquivariantHomeomorph_apply_one (N j : ℕ) [NeZero N]
    (hj : j ≤ N) (x : CyclicPlaneSphere N j) :
    (sphereConjEquivariantHomeomorph N j hj x).1 1 = -x.1 1 := rfl

@[simp, grind =] lemma sphereConjEquivariantHomeomorph_symm_apply_zero (N j : ℕ) [NeZero N]
    (hj : j ≤ N) (x : CyclicPlaneSphere N (N - j)) :
    ((sphereConjEquivariantHomeomorph N j hj).symm x).1 0 = x.1 0 := rfl

@[simp, grind =] lemma sphereConjEquivariantHomeomorph_symm_apply_one (N j : ℕ) [NeZero N]
    (hj : j ≤ N) (x : CyclicPlaneSphere N (N - j)) :
    ((sphereConjEquivariantHomeomorph N j hj).symm x).1 1 = -x.1 1 := rfl

private lemma smul_eq_self_iff_dvd_two_pow {n j : ℕ} (g : Multiplicative (ZMod (2 ^ n)))
    (x : CyclicPlaneSphere (2 ^ n) j) :
    g • x = x ↔ 2 ^ n ∣ j * (Multiplicative.toAdd g).val := by
  rw [← CyclicPlaneSphere.toComplex_injective.eq_iff, CyclicPlaneSphere.toComplex_smul,
    mul_eq_right₀ (CyclicPlaneSphere.toComplex_ne_zero x), Complex.exp_eq_one_iff]
  have h2n_pos : 0 < 2 ^ n := pow_pos (by decide) n
  have h2n_r : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2n_pos.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have hlhs : ((2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) /
          ((2 ^ n : ℕ) : ℝ) : ℝ) * Complex.I) =
        (((j * (Multiplicative.toAdd g).val : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    have hdiv : (((j * (Multiplicative.toAdd g).val : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) = (k : ℂ) :=
      mul_right_cancel₀ h2piI (hlhs.symm.trans hk)
    have h2n_c : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2n_pos.ne'
    have hint : ((j * (Multiplicative.toAdd g).val : ℕ) : ℤ) = k * ((2 ^ n : ℕ) : ℤ) := by
      exact_mod_cast (div_eq_iff h2n_c).mp hdiv
    exact Int.natCast_dvd_natCast.mp ⟨k, by rw [hint, mul_comm]⟩
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have hcast : (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) = ((2 ^ n : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    have harg : 2 * Real.pi * (j : ℝ) * ((Multiplicative.toAdd g).val : ℝ) / ((2 ^ n : ℕ) : ℝ) =
        (k : ℝ) * (2 * Real.pi) := by
      rw [mul_assoc (2 * Real.pi) (j : ℝ), hcast]
      field_simp [h2n_r]
    rw [harg]
    push_cast
    ring

/-- If $2^m \mid j$, then every point of $S(\lambda(j))$ is fixed by the subgroup $C_{2^m} \le
C_{2^n}$ (`(cyclicSubgroupHom 2 hm).range`). -/
theorem fixedPoints_cyclicPlaneSphere_two_pow_eq_univ {m n : ℕ} (hm : m ≤ n) {j : ℕ}
    (hdvd : 2 ^ m ∣ j) :
    MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) j) =
      Set.univ := by
  ext x
  simp only [MulAction.mem_fixedPoints, Set.mem_univ, iff_true]
  rintro ⟨g, y, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a : ZMod (2 ^ m), Multiplicative.ofAdd a = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [Subgroup.smul_def, smul_eq_self_iff_dvd_two_pow, val_cyclicSubgroupHom_two_pow hm a]
  rcases hdvd with ⟨q, rfl⟩
  refine ⟨q * a.val, ?_⟩
  calc 2 ^ m * q * (2 ^ (n - m) * a.val)
      = (2 ^ m * 2 ^ (n - m)) * (q * a.val) := by ring
    _ = 2 ^ n * (q * a.val) := by rw [← pow_add, Nat.add_sub_cancel' hm]

/-- If $2^m \nmid j$, then $S(\lambda(j))$ has empty $C_{2^m}$-fixed-point set along
`cyclicSubgroupHom 2 hm`. -/
theorem fixedPoints_cyclicPlaneSphere_two_pow_eq_empty {m n : ℕ} (hm : m ≤ n) {j : ℕ}
    (hdvd : ¬ 2 ^ m ∣ j) :
    MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) j) = ∅ := by
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    exact hdvd (by simp)
  ext x
  simp only [MulAction.mem_fixedPoints, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨⟨cyclicSubgroupHom 2 hm (Multiplicative.ofAdd (1 : ZMod (2 ^ m))),
    ⟨Multiplicative.ofAdd (1 : ZMod (2 ^ m)), rfl⟩⟩, ?_⟩
  rw [Subgroup.smul_def, smul_eq_self_iff_dvd_two_pow, val_cyclicSubgroupHom_two_pow hm 1]
  have h1m : (1 : ZMod (2 ^ m)).val = 1 := by
    have hlt : 1 < 2 ^ m := one_lt_pow₀ (by decide) (by omega)
    simpa using ZMod.val_natCast_of_lt hlt
  rw [h1m, mul_one]
  intro hdiv
  apply hdvd
  rcases hdiv with ⟨q, hq⟩
  have hmul : 2 ^ m * q * 2 ^ (n - m) = j * 2 ^ (n - m) := by
    calc 2 ^ m * q * 2 ^ (n - m) = 2 ^ m * 2 ^ (n - m) * q := by ring
      _ = 2 ^ n * q := by rw [← pow_add, Nat.add_sub_cancel' hm]
      _ = j * 2 ^ (n - m) := hq.symm
  exact ⟨q, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (n - m)) hmul.symm⟩

/-- Scaling by an odd natural number $s$ preserves membership in $H$-fixed points of
`CyclicPlaneSphere (2 ^ n) j` for any subgroup `H : Subgroup (Multiplicative (ZMod (2 ^ n)))`. -/
lemma mem_fixedPoints_cyclicPlaneSphere_odd_mul_iff {n : ℕ}
    (H : Subgroup (Multiplicative (ZMod (2 ^ n)))) {s : ℕ} (hs : Odd s) (j : ℕ)
    (x : CyclicPlaneSphere (2 ^ n) j) :
    (⟨x.1, x.2⟩ : CyclicPlaneSphere (2 ^ n) (s * j)) ∈
        MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) (s * j)) ↔
      x ∈ MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) j) := by
  have hcop : Nat.Coprime (2 ^ n) s := (Nat.coprime_two_left.mpr hs).pow_left n
  let y : CyclicPlaneSphere (2 ^ n) (s * j) := ⟨x.1, x.2⟩
  refine forall_congr' fun g ↦ ?_
  change (g : Multiplicative (ZMod (2 ^ n))) • y = y ↔
    (g : Multiplicative (ZMod (2 ^ n))) • x = x
  rw [smul_eq_self_iff_dvd_two_pow, smul_eq_self_iff_dvd_two_pow, mul_assoc, hcop.dvd_mul_left]

/-- For any odd $s$ and any subgroup $H \le C_{2^n}$, the $H$-fixed-point sets of
`CyclicPlaneSphere (2 ^ n) (s * j)` and `CyclicPlaneSphere (2 ^ n) j` coincide as subsets of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem subtype_val_image_fixedPoints_cyclicPlaneSphere_two_pow_odd_mul {n : ℕ}
    (H : Subgroup (Multiplicative (ZMod (2 ^ n)))) {s : ℕ} (hs : Odd s) (j : ℕ) :
    Subtype.val '' MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) (s * j)) =
      Subtype.val '' MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) j) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, x.2⟩,
      (mem_fixedPoints_cyclicPlaneSphere_odd_mul_iff H hs j ⟨x.1, x.2⟩).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, x.2⟩,
      (mem_fixedPoints_cyclicPlaneSphere_odd_mul_iff H hs j x).mpr hx, rfl⟩

/-- Canonical coordinate-identity homeomorphism between the $H$-fixed-point subspaces of
`CyclicPlaneSphere (2 ^ n) j` and `CyclicPlaneSphere (2 ^ n) (s * j)` when `Odd s`. -/
@[expose] def fixedPointsHomeomorphCyclicPlaneSphereTwoPowOddMul {n : ℕ}
    (H : Subgroup (Multiplicative (ZMod (2 ^ n)))) {s : ℕ} (hs : Odd s) (j : ℕ) :
    MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) j) ≃ₜ
      MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) (s * j)) where
  toFun x := ⟨⟨x.1.1, x.1.2⟩,
    (mem_fixedPoints_cyclicPlaneSphere_odd_mul_iff H hs j x.1).mpr x.2⟩
  invFun x := ⟨⟨x.1.1, x.1.2⟩,
    (mem_fixedPoints_cyclicPlaneSphere_odd_mul_iff H hs j ⟨x.1.1, x.1.2⟩).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        (CyclicPlaneSphere.continuous_val.comp continuous_subtype_val) _) _
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        (CyclicPlaneSphere.continuous_val.comp continuous_subtype_val) _) _

@[simp, grind =] lemma coe_fixedPointsHomeomorphCyclicPlaneSphereTwoPowOddMul {n : ℕ}
    (H : Subgroup (Multiplicative (ZMod (2 ^ n)))) {s : ℕ} (hs : Odd s) (j : ℕ)
    (x : MulAction.fixedPoints H (CyclicPlaneSphere (2 ^ n) j)) :
    ((fixedPointsHomeomorphCyclicPlaneSphereTwoPowOddMul H hs j x :
      CyclicPlaneSphere (2 ^ n) (s * j)) : EuclideanSpace ℝ (Fin 2)) = x.1.1 := rfl

private lemma fixedPoints_cyclicPlaneSphere_two_pow_eq_iff {m n : ℕ} (hm : m ≤ n) {s : ℕ}
    (hs : Odd s) (j : ℕ) (S : Set (CyclicPlaneSphere (2 ^ n) (s * j)))
    (T : Set (CyclicPlaneSphere (2 ^ n) j))
    (huniv : S = Set.univ ↔ T = Set.univ) (hempty : S = ∅ ↔ T = ∅) :
    MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) (s * j)) =
        S ↔
      MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) j) = T := by
  have hcop : Nat.Coprime (2 ^ m) s := (Nat.coprime_two_left.mpr hs).pow_left m
  by_cases hdvd : 2 ^ m ∣ j
  · rw [fixedPoints_cyclicPlaneSphere_two_pow_eq_univ hm (hcop.dvd_mul_left.mpr hdvd),
      fixedPoints_cyclicPlaneSphere_two_pow_eq_univ hm hdvd]
    exact (eq_comm.trans (huniv.trans eq_comm))
  · rw [fixedPoints_cyclicPlaneSphere_two_pow_eq_empty hm (mt hcop.dvd_mul_left.mp hdvd),
      fixedPoints_cyclicPlaneSphere_two_pow_eq_empty hm hdvd]
    exact (eq_comm.trans (hempty.trans eq_comm))

/-- For `m ≤ n` and `Odd s`, $C_{2^m}$-fixed points of `CyclicPlaneSphere (2 ^ n) (s * j)` equal
`Set.univ` if and only if those of `CyclicPlaneSphere (2 ^ n) j` equal `Set.univ`. -/
theorem fixedPoints_cyclicPlaneSphere_two_pow_odd_mul_eq_univ_iff {m n : ℕ} (hm : m ≤ n)
    {s : ℕ} (hs : Odd s) (j : ℕ) :
    MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) (s * j)) =
        Set.univ ↔
      MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) j) =
        Set.univ :=
  fixedPoints_cyclicPlaneSphere_two_pow_eq_iff hm hs j Set.univ Set.univ Iff.rfl (by simp)

/-- For `m ≤ n` and `Odd s`, $C_{2^m}$-fixed points of `CyclicPlaneSphere (2 ^ n) (s * j)` equal
`∅` if and only if those of `CyclicPlaneSphere (2 ^ n) j` equal `∅`. -/
theorem fixedPoints_cyclicPlaneSphere_two_pow_odd_mul_eq_empty_iff {m n : ℕ} (hm : m ≤ n)
    {s : ℕ} (hs : Odd s) (j : ℕ) :
    MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) (s * j)) =
        ∅ ↔
      MulAction.fixedPoints (cyclicSubgroupHom 2 hm).range (CyclicPlaneSphere (2 ^ n) j) =
        ∅ :=
  fixedPoints_cyclicPlaneSphere_two_pow_eq_iff hm hs j ∅ ∅ Iff.rfl Iff.rfl

end CyclicPlaneSpheres

/-! ### 5. Concrete Witnesses on $C_4$ and $C_8$ -/

section Witnesses

/-- Concrete regular-representation decomposition on $C_4$:
$[\rho_4] = 1 + [\sigma_4] + [\lambda(1)]$. -/
theorem of_cyclicRegRep_four :
    SplitK0.of (cyclicRegRep 4) =
      1 + SplitK0.of (cyclicSignRep 4 (by decide)) + SplitK0.of (cyclicPlaneRep 4 1) := by
  simpa using of_cyclicRegRep_two_pow (n := 2) (by decide)

/-- The sign representation class $[\sigma_4]$ is nontrivial in $RO(C_4)$. -/
theorem of_cyclicSignRep_four_ne_one :
    SplitK0.of (cyclicSignRep 4 (by decide)) ≠ 1 :=
  of_cyclicSignRep_ne_one (by decide : Even 4)

/-- Concrete `repRingFixedDim` and `repRingRes` separation witnesses between $C_4$ and $C_8$. -/
theorem repRingFixedDim_c4_c8_witness :
    repRingFixedDim 2 (by decide : 2 ≤ 3)
        (SplitK0.of (cyclicSignRep (2 ^ 3) (even_two_pow (by decide : 1 ≤ 3)))) = 1 ∧
      repRingFixedDim 2 (by decide : 3 ≤ 3)
        (SplitK0.of (cyclicSignRep (2 ^ 3) (even_two_pow (by decide : 1 ≤ 3)))) = 0 ∧
      repRingRes ℝ (cyclicSubgroupHom 2 (by decide : 2 ≤ 3))
        (SplitK0.of (cyclicSignRep (2 ^ 3) (even_two_pow (by decide : 1 ≤ 3)))) = 1 ∧
      repRingRes ℝ (cyclicSubgroupHom 2 (by decide : 2 ≤ 2))
        (SplitK0.of (cyclicSignRep (2 ^ 2) (even_two_pow (by decide : 1 ≤ 2)))) ≠ 1 ∧
      repRingFixedDim 2 (by decide : 1 ≤ 3) (SplitK0.of (cyclicPlaneRep (2 ^ 3) 2)) = 2 ∧
      repRingFixedDim 2 (by decide : 2 ≤ 3) (SplitK0.of (cyclicPlaneRep (2 ^ 3) 2)) = 0 ∧
      repRingFixedDim 2 (by decide : 2 ≤ 3) (SplitK0.of (cyclicPlaneRep (2 ^ 3) 4)) = 2 ∧
      repRingFixedDim 2 (by decide : 3 ≤ 3) (SplitK0.of (cyclicPlaneRep (2 ^ 3) 4)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [repRingFixedDim_cyclicSignRep (by decide : 1 ≤ 3) (by decide : 2 ≤ 3)]; decide
  · rw [repRingFixedDim_cyclicSignRep (by decide : 1 ≤ 3) (by decide : 3 ≤ 3)]; decide
  · rw [repRingRes_cyclicSignRep (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)]; simp
  · rw [repRingRes_cyclicSignRep (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)]
    simp [of_cyclicSignRep_ne_one]
  · rw [repRingFixedDim_cyclicPlaneRep]; decide
  · rw [repRingFixedDim_cyclicPlaneRep]; decide
  · rw [repRingFixedDim_cyclicPlaneRep]; decide
  · rw [repRingFixedDim_cyclicPlaneRep]; decide

/-- Concrete witness for the $3$-power equivariant map
`spherePowerEquivariantMap 8 1 3 : CyclicPlaneSphere 8 1 →_{C_8} CyclicPlaneSphere 8 3`:
$C_8$-equivariance, evaluation $(0, 1) \mapsto (0, -1)$, and emptiness of $C_2$-, $C_4$-, and
$C_8$-fixed-point loci (while $C_1$-fixed points remain full). -/
theorem spherePowerEquivariantMap_eight_one_three_witness :
    (∀ (g : Multiplicative (ZMod 8)) (x : CyclicPlaneSphere 8 1),
      spherePowerEquivariantMap 8 1 3 (g • x) = g • spherePowerEquivariantMap 8 1 3 x) ∧
      (spherePowerEquivariantMap 8 1 3
        ⟨WithLp.toLp 2 ![0, 1], by rw [CyclicPlaneSphere.mem_sphere_iff]; norm_num⟩).1 0 = 0 ∧
      (spherePowerEquivariantMap 8 1 3
        ⟨WithLp.toLp 2 ![0, 1], by rw [CyclicPlaneSphere.mem_sphere_iff]; norm_num⟩).1 1 = -1 ∧
      MulAction.fixedPoints (cyclicSubgroupHom 2 (by decide : 0 ≤ 3)).range
        (CyclicPlaneSphere (2 ^ 3) (3 * 1)) = Set.univ ∧
      MulAction.fixedPoints (cyclicSubgroupHom 2 (by decide : 1 ≤ 3)).range
        (CyclicPlaneSphere (2 ^ 3) (3 * 1)) = ∅ ∧
      MulAction.fixedPoints (cyclicSubgroupHom 2 (by decide : 2 ≤ 3)).range
        (CyclicPlaneSphere (2 ^ 3) (3 * 1)) = ∅ ∧
      MulAction.fixedPoints (cyclicSubgroupHom 2 (by decide : 3 ≤ 3)).range
        (CyclicPlaneSphere (2 ^ 3) (3 * 1)) = ∅ := by
  let p : CyclicPlaneSphere 8 1 :=
    ⟨WithLp.toLp 2 ![0, 1], by rw [CyclicPlaneSphere.mem_sphere_iff]; norm_num⟩
  have hp0 : p.1 0 = 0 := rfl
  have hp1 : p.1 1 = 1 := rfl
  refine ⟨fun g x ↦ (spherePowerEquivariantMap 8 1 3).map_smul g x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (spherePowerEquivariantMap 8 1 3 p).1 0 = 0
    rw [spherePowerEquivariantMap_apply_zero, hp0, hp1]
    simp [pow_succ]
  · change (spherePowerEquivariantMap 8 1 3 p).1 1 = -1
    rw [spherePowerEquivariantMap_apply_one, hp0, hp1]
    simp [pow_succ]
  · exact fixedPoints_cyclicPlaneSphere_two_pow_eq_univ (by decide : 0 ≤ 3) (by decide)
  · exact fixedPoints_cyclicPlaneSphere_two_pow_eq_empty (by decide : 1 ≤ 3) (by decide)
  · exact fixedPoints_cyclicPlaneSphere_two_pow_eq_empty (by decide : 2 ≤ 3) (by decide)
  · exact fixedPoints_cyclicPlaneSphere_two_pow_eq_empty (by decide : 3 ≤ 3) (by decide)

end Witnesses

end AlgebraicTopology
