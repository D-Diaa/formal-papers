/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.SelfAffine.Tile

/-!
# Enclosing Integral Self-Affine Tiles and Falconer's Singular Value Function

This module develops scaled and translated $m$-ary hypercube tiles, existence of enclosing integral
self-affine tiles for arbitrary self-affine attractors, Falconer's singular value function and its
piecewise factorization and monotonicity properties, and the ambient Hausdorff dimension bound for
self-affine attractors in $\mathbb{R}^n$ (`Fin n → ℝ`), all proved under standard Lean axioms:

1. **Scaled and translated $m$-ary cube tiles and enclosing integral tiles**: the digit set
   `PaperLib.Dynamics.scaledCubeDigitSet` ($D_{n, m}(b, c_0) = \{(m - 1)b + c_0 d' \mid
   d' \in D'_{n, m}\}$), cardinality `PaperLib.Dynamics.ncard_scaledCubeDigitSet`, integral pair
   structure `PaperLib.Dynamics.isIntegralSelfAffinePair_scaledCubeDigitSet`, attractor
   identification `PaperLib.Dynamics.selfAffineAttractor_scaledCubeDigitSet`
   ($\prod_{i < n} [b_i, b_i + c_0]$), tile certification
   `PaperLib.Dynamics.isIntegralSelfAffineTile_scaledCubeDigitSet`, and existence of an enclosing
   integral self-affine tile `PaperLib.Dynamics.exists_enclosing_integralSelfAffineTile` for any
   self-affine attractor $F(T, A)$.
2. **Falconer's singular value function and dimension bounds**: the coordinate exponent
   `PaperLib.Dynamics.singularValueExp` ($\theta_i(s) = \min(1, \max(0, s - i))$), Falconer's
   singular value function `PaperLib.Dynamics.singularValueFn` ($\phi^s(\alpha)$), positivity
   `PaperLib.Dynamics.singularValueFn_pos`, piecewise factorization
   `PaperLib.Dynamics.singularValueFn_eq_prod_mul_rpow` on $[m, m + 1]$, global and interval
   antitonicity `PaperLib.Dynamics.antitone_singularValueFn` and
   `PaperLib.Dynamics.antitoneOn_singularValueFn`, product and unit bounds
   `PaperLib.Dynamics.prod_le_singularValueFn`, `PaperLib.Dynamics.singularValueFn_le_one`, and
   `PaperLib.Dynamics.singularValueFn_lt_prod`, and the ambient Hausdorff dimension bound
   `PaperLib.Dynamics.dimH_selfAffineAttractor_le` ($\dim_{\mathrm{H}} F(T, A) \le n$).

## Main definitions

- `PaperLib.Dynamics.scaledCubeDigitSet`: the scaled and translated $m$-ary hypercube digit set
  $D_{n, m}(b, c_0) = \{(m - 1)b + c_0 d' \mid d' \in D'_{n, m}\}$.
- `PaperLib.Dynamics.singularValueExp`: the coordinate exponent
  $\theta_i(s) = \min(1, \max(0, s - i))$.
- `PaperLib.Dynamics.singularValueFn`: Falconer's singular value function $\phi^s(\alpha)$.

## Main results

- `PaperLib.Dynamics.ncard_scaledCubeDigitSet`,
  `PaperLib.Dynamics.isIntegralSelfAffinePair_scaledCubeDigitSet`,
  `PaperLib.Dynamics.selfAffineAttractor_scaledCubeDigitSet`,
  `PaperLib.Dynamics.isIntegralSelfAffineTile_scaledCubeDigitSet`,
  `PaperLib.Dynamics.exists_enclosing_integralSelfAffineTile`: scaled $m$-ary cube digit sets and
  enclosing integral self-affine hypercube tiles.
- `PaperLib.Dynamics.singularValueFn_pos`,
  `PaperLib.Dynamics.singularValueFn_eq_prod_mul_rpow`,
  `PaperLib.Dynamics.antitone_singularValueFn`,
  `PaperLib.Dynamics.antitoneOn_singularValueFn`,
  `PaperLib.Dynamics.prod_le_singularValueFn`,
  `PaperLib.Dynamics.singularValueFn_le_one`,
  `PaperLib.Dynamics.singularValueFn_lt_prod`: Falconer's singular value function, piecewise
  product-power decomposition, antitonicity, and contracting bounds.
- `PaperLib.Dynamics.dimH_selfAffineAttractor_le`: ambient Hausdorff dimension upper bound
  $\dim_{\mathrm{H}} F(T, A) \le n$.

## References

- Kenneth J. Falconer, *The Hausdorff dimension of self-affine fractals*, Mathematical Proceedings
  of the Cambridge Philosophical Society 103 (1988), no. 2, 339–350, Section 3,
  doi:10.1017/S0305004100064926, MR923687.
- Kenneth J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, Chichester, 2014, Chapter 9, ISBN 978-1-119-94239-9, MR3236784.
- Jeffrey C. Lagarias and Yang Wang, *Integral self-affine tiles in $\mathbb{R}^n$ I. Standard and
  nonstandard digit sets*, Journal of the London Mathematical Society (2) 54 (1996), no. 1,
  161–179, doi:10.1112/jlms/54.1.161, MR1395075.

## Tags

self-affine tile, integral tile, Falconer singular value function, Hausdorff dimension
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

section ScaledCubeTile

open MeasureTheory Set Matrix
variable {n : ℕ}

/-- The scaled and translated $m$-ary cube digit set
$D_{n, m}(b, c_0) := \{(m - 1)b + c_0 d' \mid d' \in D'_{n, m}\} \subseteq \mathbb{R}^n$ for
$b \in \mathbb{Z}^n$ and $c_0 \in \mathbb{N}$. -/
def scaledCubeDigitSet (m : ℕ) (b : Fin n → ℤ) (c₀ : ℕ) : Set (Fin n → ℝ) :=
  (fun d' : Fin n → ℝ ↦ fun i : Fin n ↦ ((m : ℝ) - 1) * (b i : ℝ) + (c₀ : ℝ) * d' i) ''
    standardCubeDigitSet n m

/-- Membership characterization for `PaperLib.Dynamics.scaledCubeDigitSet`. -/
lemma mem_scaledCubeDigitSet_iff {m : ℕ} {b : Fin n → ℤ} {c₀ : ℕ} {d : Fin n → ℝ} :
    d ∈ scaledCubeDigitSet m b c₀ ↔
      ∃ d' ∈ standardCubeDigitSet n m,
        (fun i : Fin n ↦ ((m : ℝ) - 1) * (b i : ℝ) + (c₀ : ℝ) * d' i) = d := by rfl

/-- At $b = 0$ and $c_0 = 1$, `PaperLib.Dynamics.scaledCubeDigitSet` reduces to
`Dynamics.standardCubeDigitSet`. -/
@[simp] lemma scaledCubeDigitSet_zero_one (m : ℕ) :
    scaledCubeDigitSet m (0 : Fin n → ℤ) 1 = standardCubeDigitSet n m := by
  have hid : (fun d' : Fin n → ℝ ↦ fun i : Fin n ↦
      ((m : ℝ) - 1) * ((0 : Fin n → ℤ) i : ℝ) + ((1 : ℕ) : ℝ) * d' i) = id := by
    ext d' i; simp
  change (fun d' : Fin n → ℝ ↦ fun i : Fin n ↦
      ((m : ℝ) - 1) * ((0 : Fin n → ℤ) i : ℝ) + ((1 : ℕ) : ℝ) * d' i) ''
      standardCubeDigitSet n m = standardCubeDigitSet n m
  rw [hid, image_id]

/-- For $c_0 \ge 1$, the scaled cube digit set $D_{n, m}(b, c_0) \subseteq \mathbb{R}^n$ has
cardinality $m^n$. -/
theorem ncard_scaledCubeDigitSet (m : ℕ) (b : Fin n → ℤ) {c₀ : ℕ} (hc₀ : 1 ≤ c₀) :
    (scaledCubeDigitSet m b c₀).ncard = m ^ n := by
  have hc₀_ne : (c₀ : ℝ) ≠ 0 := by exact_mod_cast (show c₀ ≠ 0 by omega)
  change ((fun d' : Fin n → ℝ ↦ fun i : Fin n ↦
      ((m : ℝ) - 1) * (b i : ℝ) + (c₀ : ℝ) * d' i) '' standardCubeDigitSet n m).ncard = m ^ n
  rw [Set.ncard_image_of_injective, ncard_standardCubeDigitSet]
  intro d₁ d₂ hd; ext i
  exact mul_left_cancel₀ hc₀_ne (add_left_cancel (congr_fun hd i))

/-- For $m \ge 2$, $b \in \mathbb{Z}^n$, and $c_0 \in \mathbb{N}$, $(m I_n, D_{n, m}(b, c_0))$ is
an integral self-affine pair. -/
theorem isIntegralSelfAffinePair_scaledCubeDigitSet {m : ℕ} (hm : 2 ≤ m) (b : Fin n → ℤ)
    (c₀ : ℕ) :
    IsIntegralSelfAffinePair ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (scaledCubeDigitSet m b c₀) := by
  have hstd := isIntegralSelfAffinePair_standardCubeDigitSet (n := n) hm
  refine ⟨hstd.isExpandingMatrix, hstd.isIntegralMatrix, hstd.finite.image _,
    hstd.nonempty.image _, isIntegralVectorSet_iff.mpr ?_⟩
  rintro d ⟨d', hd', rfl⟩ i
  rcases isIntegralVectorSet_iff.mp hstd.isIntegralVectorSet d' hd' i with ⟨k, hk⟩
  exact ⟨((m : ℤ) - 1) * b i + (c₀ : ℤ) * k, by push_cast; rw [hk]⟩

/-- For $m \ge 2$, $b \in \mathbb{Z}^n$, and $c_0 \ge 1$, the self-affine attractor of
$(m I_n, D_{n, m}(b, c_0))$ is the closed box $\prod_{i < n} [b_i, b_i + c_0]$. -/
theorem selfAffineAttractor_scaledCubeDigitSet {m : ℕ} (hm : 2 ≤ m) (b : Fin n → ℤ)
    {c₀ : ℕ} (hc₀ : 1 ≤ c₀) :
    selfAffineAttractor ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (scaledCubeDigitSet m b c₀) =
      pi univ (fun i : Fin n ↦ Icc (b i : ℝ) ((b i : ℝ) + (c₀ : ℝ))) := by
  have hpair := isIntegralSelfAffinePair_scaledCubeDigitSet hm b c₀
  have hstd := isIntegralSelfAffinePair_standardCubeDigitSet (n := n) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast (show 0 < c₀ by omega)
  have hc₀_ne : (c₀ : ℝ) ≠ 0 := hc₀_pos.ne'
  symm
  refine eq_selfAffineAttractor_of_isCompact_fixed hpair.isExpandingMatrix hpair.finite.isBounded
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    ⟨fun i ↦ (b i : ℝ), fun i _ ↦ ⟨le_rfl, by linarith⟩⟩ ?_
  ext x; simp only [mem_univ_pi, mem_Icc, mem_iUnion, mem_image, exists_prop]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- Step 1: pull back `x` to `[0, 1]^n` and decompose via the standard cube IFS.
    have hx' : (fun i ↦ (x i - (b i : ℝ)) / (c₀ : ℝ)) ∈
        pi univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := fun i _ ↦
      ⟨div_nonneg (sub_nonneg.mpr (hx i).1) hc₀_pos.le,
        (div_le_iff₀ hc₀_pos).mpr (by linarith [(hx i).2])⟩
    rw [← selfAffineAttractor_standardCubeDigitSet hm,
      selfAffineAttractor_eq_biUnion_affineIFSMap hstd.isExpandingMatrix hstd.finite.isBounded]
      at hx'
    simp only [mem_iUnion, mem_image, exists_prop] at hx'
    rcases hx' with ⟨d', hd', y', hy', hy'_eq⟩
    rw [selfAffineAttractor_standardCubeDigitSet hm] at hy'
    refine ⟨fun i ↦ ((m : ℝ) - 1) * (b i : ℝ) + (c₀ : ℝ) * d' i, ⟨d', hd', rfl⟩,
      fun i ↦ (b i : ℝ) + (c₀ : ℝ) * y' i, fun i ↦ ?_, ?_⟩
    · have hy'i := hy' i (mem_univ i)
      exact ⟨by nlinarith [hy'i.1], by nlinarith [hy'i.2]⟩
    · ext i
      have hcoord := congr_fun hy'_eq i
      rw [affineIFSMap_smul_one_apply hm_ne] at hcoord ⊢
      have hlin : x i - (b i : ℝ) = (c₀ : ℝ) * ((m : ℝ)⁻¹ * (y' i + d' i)) := by
        rw [hcoord, mul_div_cancel₀ _ hc₀_ne]
      calc (m : ℝ)⁻¹ * ((b i : ℝ) + (c₀ : ℝ) * y' i +
            (((m : ℝ) - 1) * (b i : ℝ) + (c₀ : ℝ) * d' i))
          = (m : ℝ)⁻¹ * ((m : ℝ) * (b i : ℝ)) + (c₀ : ℝ) * ((m : ℝ)⁻¹ * (y' i + d' i)) := by ring
        _ = (b i : ℝ) + (x i - (b i : ℝ)) := by rw [inv_mul_cancel_left₀ hm_ne, hlin]
        _ = x i := by ring
  · -- Step 2: every scaled affine image of the box lands back inside the box.
    rintro ⟨_, ⟨d', hd', rfl⟩, y, hy, rfl⟩ i
    rcases mem_standardCubeDigitSet_iff.mp hd' i with ⟨k, hk_lt, hdi⟩
    have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
      have hcast : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ m - 1 by omega)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [affineIFSMap_smul_one_apply hm_ne]
    dsimp only; rw [hdi]
    exact ⟨(le_inv_mul_iff₀ hm_pos).mpr (by nlinarith [(hy i).1]),
      (inv_mul_le_iff₀ hm_pos).mpr (by nlinarith [(hy i).2])⟩

/-- For $m \ge 2$, $b \in \mathbb{Z}^n$, and $c_0 \ge 1$, $\prod_{i < n} [b_i, b_i + c_0]$ is an
integral self-affine tile generated by $(m I_n, D_{n, m}(b, c_0))$. -/
theorem isIntegralSelfAffineTile_scaledCubeDigitSet {m : ℕ} (hm : 2 ≤ m) (b : Fin n → ℤ)
    {c₀ : ℕ} (hc₀ : 1 ≤ c₀) :
    IsIntegralSelfAffineTile ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (scaledCubeDigitSet m b c₀)
      (pi univ (fun i : Fin n ↦ Icc (b i : ℝ) ((b i : ℝ) + (c₀ : ℝ)))) := by
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast (show 0 < c₀ by omega)
  exact ⟨isIntegralSelfAffinePair_scaledCubeDigitSet hm b c₀,
    (selfAffineAttractor_scaledCubeDigitSet hm b hc₀).symm,
    by rw [abs_det_natCast_smul_one, ncard_scaledCubeDigitSet m b hc₀],
    volume_univ_pi_Icc_pos fun _ ↦ by linarith⟩

/-- Enclosing integral self-affine tile: for every expanding $T \in M_n(\mathbb{R})$, finite
$A \subseteq \mathbb{R}^n$, and integer $m \ge 2$, there exist $D, \Gamma \subseteq \mathbb{R}^n$
such that $\Gamma$ is an integral self-affine tile generated by $(m I_n, D)$ with
$F(T, A) \subseteq \Gamma$. -/
theorem exists_enclosing_integralSelfAffineTile {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsExpandingMatrix T) {A : Set (Fin n → ℝ)} (hA_fin : A.Finite) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (D Γ : Set (Fin n → ℝ)),
      IsIntegralSelfAffineTile ((m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) D Γ ∧
        selfAffineAttractor T A ⊆ Γ := by
  rcases (isBounded_selfAffineAttractor hT hA_fin).exists_norm_le with ⟨B, hB⟩
  let R : ℕ := max 1 ⌈|B|⌉₊
  have hB_le_R : B ≤ (R : ℝ) :=
    (le_abs_self B).trans ((Nat.le_ceil |B|).trans (by exact_mod_cast le_max_right 1 ⌈|B|⌉₊))
  let b : Fin n → ℤ := fun _ ↦ -(R : ℤ)
  let c₀ : ℕ := 2 * R
  have hc₀ : 1 ≤ c₀ := by omega
  refine ⟨scaledCubeDigitSet m b c₀, pi univ (fun i : Fin n ↦ Icc (b i : ℝ) ((b i : ℝ) + (c₀ : ℝ))),
    isIntegralSelfAffineTile_scaledCubeDigitSet hm b hc₀, fun x hx i _ ↦ ?_⟩
  have hxi : |x i| ≤ (R : ℝ) := (norm_le_pi_norm x i).trans ((hB x hx).trans hB_le_R)
  rw [abs_le] at hxi
  simp only [b, c₀, Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨hxi.1, by linarith [hxi.2]⟩

end ScaledCubeTile

section SingularValueFunction

open Set
variable {n : ℕ}

/-- The singular-value exponent $\theta_i(s) := \min(1, \max(0, s - i)) \in [0, 1]$ at coordinate
$i \in \{0, \dots, n - 1\}$ in Falconer's singular value function. -/
def singularValueExp (s : ℝ) (i : Fin n) : ℝ :=
  min 1 (max 0 (s - (i : ℝ)))

/-- Evaluation of `PaperLib.Dynamics.singularValueExp`. -/
lemma singularValueExp_apply (s : ℝ) (i : Fin n) :
    singularValueExp s i = min 1 (max 0 (s - (i : ℝ))) := by rfl

/-- Every singular-value exponent $\theta_i(s)$ is nonnegative. -/
lemma singularValueExp_nonneg (s : ℝ) (i : Fin n) : 0 ≤ singularValueExp s i := by
  rw [singularValueExp_apply]
  exact le_min zero_le_one (le_max_left 0 _)

/-- Every singular-value exponent $\theta_i(s)$ is at most $1$. -/
lemma singularValueExp_le_one (s : ℝ) (i : Fin n) : singularValueExp s i ≤ 1 := by
  rw [singularValueExp_apply]
  exact min_le_left 1 _

/-- At $s = 0$, every singular-value exponent $\theta_i(0)$ vanishes. -/
@[simp] lemma singularValueExp_zero (i : Fin n) : singularValueExp 0 i = 0 := by
  rw [singularValueExp_apply, zero_sub, max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg i)),
    min_eq_right zero_le_one]

/-- When $s \le i$, the singular-value exponent $\theta_i(s)$ vanishes. -/
lemma singularValueExp_eq_zero_of_le {s : ℝ} {i : Fin n} (h : s ≤ (i : ℝ)) :
    singularValueExp s i = 0 := by
  rw [singularValueExp_apply, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

/-- When $i + 1 \le s$, the singular-value exponent $\theta_i(s)$ equals $1$. -/
lemma singularValueExp_eq_one_of_le {s : ℝ} {i : Fin n} (h : (i : ℝ) + 1 ≤ s) :
    singularValueExp s i = 1 := by
  rw [singularValueExp_apply, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- For each coordinate index $i$, $s \mapsto \theta_i(s)$ is monotone on $\mathbb{R}$. -/
lemma monotone_singularValueExp (i : Fin n) : Monotone (fun s : ℝ ↦ singularValueExp s i) := by
  intro s t hst
  dsimp only
  rw [singularValueExp_apply, singularValueExp_apply]
  exact min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right hst _))

/-- Monotonicity of `PaperLib.Dynamics.singularValueExp` in the exponent parameter $s$. -/
@[gcongr] lemma singularValueExp_mono {s t : ℝ} (hst : s ≤ t) (i : Fin n) :
    singularValueExp s i ≤ singularValueExp t i :=
  monotone_singularValueExp i hst

/-- Falconer's singular value function $\phi^s(\alpha) := \prod_{i < n} \alpha_i^{\theta_i(s)}$ for
$s \le n$ and $(\prod_{i < n} \alpha_i)^{s / n}$ for $s > n$, in positive dimension $n \ge 1$. -/
noncomputable def singularValueFn [NeZero n] (α : Fin n → ℝ) (s : ℝ) : ℝ :=
  if s ≤ (n : ℝ) then
    ∏ i : Fin n, (α i) ^ singularValueExp s i
  else
    (∏ i : Fin n, α i) ^ (s * ((Units.mk0 (n : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne n)))⁻¹ : ℝ))

/-- Evaluation of `PaperLib.Dynamics.singularValueFn` in the range $s \le n$. -/
@[simp] lemma singularValueFn_of_le [NeZero n] {α : Fin n → ℝ} {s : ℝ} (hs : s ≤ (n : ℝ)) :
    singularValueFn α s = ∏ i : Fin n, (α i) ^ singularValueExp s i := by
  unfold singularValueFn
  simp [hs]

/-- Evaluation of `PaperLib.Dynamics.singularValueFn` in the range $s > n$. -/
@[simp] lemma singularValueFn_of_gt [NeZero n] {α : Fin n → ℝ} {s : ℝ} (hs : (n : ℝ) < s) :
    singularValueFn α s = (∏ i : Fin n, α i) ^ (s / (n : ℝ)) := by
  unfold singularValueFn
  simp [not_le.mpr hs, div_eq_mul_inv]

/-- Piecewise formula for `PaperLib.Dynamics.singularValueFn` across the threshold $s = n$. -/
lemma singularValueFn_eq_ite [NeZero n] (α : Fin n → ℝ) (s : ℝ) :
    singularValueFn α s =
      if s ≤ (n : ℝ) then ∏ i : Fin n, (α i) ^ singularValueExp s i
      else (∏ i : Fin n, α i) ^ (s / (n : ℝ)) := by
  by_cases hs : s ≤ (n : ℝ)
  · simp [hs]
  · simp [hs, not_le.mp hs]

/-- At $s = 0$, `PaperLib.Dynamics.singularValueFn` evaluates to $1$. -/
lemma singularValueFn_zero [NeZero n] (α : Fin n → ℝ) : singularValueFn α 0 = 1 := by
  rw [singularValueFn_of_le (Nat.cast_nonneg n)]
  simp only [singularValueExp_zero, Real.rpow_zero, Finset.prod_const_one]

/-- At $s = n$, `PaperLib.Dynamics.singularValueFn` evaluates to the full product
$\prod_{i < n} \alpha_i$. -/
lemma singularValueFn_natCast [NeZero n] (α : Fin n → ℝ) :
    singularValueFn α (n : ℝ) = ∏ i : Fin n, α i := by
  rw [singularValueFn_of_le le_rfl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
  rw [singularValueExp_eq_one_of_le hi, Real.rpow_one]

/-- For strictly positive singular values $\alpha_i > 0$, $\phi^s(\alpha) > 0$ for all
$s \in \mathbb{R}$. -/
theorem singularValueFn_pos [NeZero n] {α : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (s : ℝ) :
    0 < singularValueFn α s := by
  by_cases hs : s ≤ (n : ℝ)
  · rw [singularValueFn_of_le hs]
    exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hα0 i) (singularValueExp s i)
  · rw [singularValueFn_of_gt (not_le.mp hs)]
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hα0 i) (s / (n : ℝ))

/-- Piecewise product-power decomposition: for $m \in \{0, \dots, n - 1\}$ and $m \le s \le m + 1$,
$\phi^s(\alpha) = (\prod_{i < m} \alpha_i)\, \alpha_m^{s - m}$. -/
theorem singularValueFn_eq_prod_mul_rpow [NeZero n] (α : Fin n → ℝ) (m : Fin n) {s : ℝ}
    (hsm : (m : ℝ) ≤ s) (hsm1 : s ≤ (m : ℝ) + 1) :
    singularValueFn α s =
      (∏ i ∈ Finset.univ.filter (· < m), α i) * (α m) ^ (s - (m : ℝ)) := by
  have hs_le_n : s ≤ (n : ℝ) := by
    have hcast : ((m : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.2
    linarith
  rw [singularValueFn_of_le hs_le_n]
  let S₁ : Finset (Fin n) := Finset.univ.filter (· < m)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i ↦ m ≤ i)
  have hsplit : (Finset.univ : Finset (Fin n)) = S₁ ∪ S₂ := by ext i; simp [S₁, S₂, lt_or_ge]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
  have hprod_split : (∏ i : Fin n, α i ^ singularValueExp s i) =
      (∏ i ∈ S₁, α i ^ singularValueExp s i) * (∏ i ∈ S₂, α i ^ singularValueExp s i) := by
    rw [hsplit, Finset.prod_union hdisj]
  rw [hprod_split]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show (i : ℕ) + 1 ≤ (m : ℕ) from hi.2)
    rw [singularValueExp_eq_one_of_le (by linarith), Real.rpow_one]
  · have hmem : m ∈ S₂ := by simp [S₂]
    rw [← Finset.mul_prod_erase _ _ hmem, singularValueExp_apply, max_eq_right (by linarith),
      min_eq_right (by linarith)]
    have herase : ∏ i ∈ S₂.erase m, α i ^ singularValueExp s i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hi
      have hmi : (m : ℝ) + 1 ≤ (i : ℝ) := by
        exact_mod_cast Nat.lt_of_le_of_ne hi.2.2 (Fin.ext_iff.ne.mp hi.1.symm)
      rw [singularValueExp_eq_zero_of_le (by linarith), Real.rpow_zero]
    rw [herase, mul_one]

/-- For contracting singular values $0 < \alpha_i \le 1$, $s \mapsto \phi^s(\alpha)$ is antitone on
$\mathbb{R}$. -/
theorem antitone_singularValueFn [NeZero n] {α : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i ≤ 1) :
    Antitone (singularValueFn α) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hprod_pos : 0 < ∏ i : Fin n, α i := Finset.prod_pos fun i _ ↦ hα0 i
  have hprod_le_one : ∏ i : Fin n, α i ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun i _ ↦ (hα0 i).le) fun i _ ↦ hα1 i
  have h_le : ∀ {s t : ℝ}, s ≤ t → t ≤ (n : ℝ) →
      singularValueFn α t ≤ singularValueFn α s := fun {s t} hst ht ↦ by
    rw [singularValueFn_of_le ht, singularValueFn_of_le (hst.trans ht)]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos (hα0 i) _).le) fun i _ ↦
      Real.rpow_le_rpow_of_exponent_ge (hα0 i) (hα1 i) (monotone_singularValueExp i hst)
  intro s t hst
  by_cases ht : t ≤ (n : ℝ)
  · exact h_le hst ht
  · have ht_gt : (n : ℝ) < t := not_le.mp ht
    by_cases hs : s ≤ (n : ℝ)
    · calc singularValueFn α t
          = (∏ i : Fin n, α i) ^ (t / (n : ℝ)) := singularValueFn_of_gt ht_gt
        _ ≤ ∏ i : Fin n, α i := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hprod_pos hprod_le_one ((one_lt_div hn).mpr ht_gt).le
        _ = singularValueFn α (n : ℝ) := (singularValueFn_natCast α).symm
        _ ≤ singularValueFn α s := h_le hs le_rfl
    · rw [singularValueFn_of_gt ht_gt, singularValueFn_of_gt (not_le.mp hs)]
      exact Real.rpow_le_rpow_of_exponent_ge hprod_pos hprod_le_one
        (div_le_div_of_nonneg_right hst hn.le)

/-- For contracting singular values $0 < \alpha_i \le 1$, $s \mapsto \phi^s(\alpha)$ is antitone on
$[0, n]$. -/
theorem antitoneOn_singularValueFn [NeZero n] {α : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i ≤ 1) :
    AntitoneOn (singularValueFn α) (Icc 0 (n : ℝ)) :=
  (antitone_singularValueFn hα0 hα1).antitoneOn (Icc 0 (n : ℝ))

/-- For contracting singular values $0 < \alpha_i \le 1$ and $s \le n$,
$\prod_{i < n} \alpha_i \le \phi^s(\alpha)$. -/
theorem prod_le_singularValueFn [NeZero n] {α : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i ≤ 1) {s : ℝ} (hs : s ≤ (n : ℝ)) :
    ∏ i : Fin n, α i ≤ singularValueFn α s :=
  singularValueFn_natCast α ▸ antitone_singularValueFn hα0 hα1 hs

/-- For contracting singular values $0 < \alpha_i \le 1$, $\phi^s(\alpha) \le 1$ for all
$s \in \mathbb{R}$. -/
theorem singularValueFn_le_one [NeZero n] {α : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i ≤ 1) (s : ℝ) :
    singularValueFn α s ≤ 1 := by
  rcases le_total 0 s with hs | hs
  · exact (antitone_singularValueFn hα0 hα1 hs).trans_eq (singularValueFn_zero α)
  · rw [singularValueFn_of_le (hs.trans (Nat.cast_nonneg n))]
    have h1 : ∏ i : Fin n, (α i) ^ singularValueExp s i = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [singularValueExp_eq_zero_of_le (hs.trans (Nat.cast_nonneg i)), Real.rpow_zero]
    exact h1.le

/-- For strictly contracting singular values $0 < \alpha_i < 1$ and $s > n$ ($n \ge 1$),
$\phi^s(\alpha) < \prod_{i < n} \alpha_i$. -/
theorem singularValueFn_lt_prod [NeZero n] {α : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) {s : ℝ} (hs : (n : ℝ) < s) :
    singularValueFn α s < ∏ i : Fin n, α i := by
  rw [singularValueFn_of_gt hs]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hprod_pos : 0 < ∏ i : Fin n, α i := Finset.prod_pos fun i _ ↦ hα0 i
  have hprod_lt_one : ∏ i : Fin n, α i < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ α (Finset.mem_univ (0 : Fin n))]
    have herase_le : ∏ i ∈ Finset.univ.erase (0 : Fin n), α i ≤ 1 := by
      simpa only [Finset.prod_const_one] using
        Finset.prod_le_prod₀ (fun i _ ↦ (hα0 i).le) fun i _ ↦ (hα1 i).le
    have hpos_erase : 0 < ∏ i ∈ Finset.univ.erase (0 : Fin n), α i :=
      Finset.prod_pos fun i _ ↦ hα0 i
    nlinarith [hα1 0]
  simpa only [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_gt hprod_pos hprod_lt_one ((one_lt_div hn).mpr hs)

/-- Ambient Hausdorff dimension bound: every self-affine attractor $F(T, A) \subseteq \mathbb{R}^n$
satisfies $\dim_{\mathrm{H}} F(T, A) \le n$. -/
theorem dimH_selfAffineAttractor_le (T : Matrix (Fin n) (Fin n) ℝ) (A : Set (Fin n → ℝ)) :
    dimH (selfAffineAttractor T A) ≤ n :=
  (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin n)

end SingularValueFunction

section Examples

-- Non-vacuity witness: scaled 2-ary cube tile on `ℝ²` with `b = (-1, 2)` and `c₀ = 3`.
example :
    IsIntegralSelfAffineTile ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (scaledCubeDigitSet 2 (![-1, 2]) 3)
      (Set.pi Set.univ (fun i : Fin 2 ↦
        Set.Icc ((![-1, 2] : Fin 2 → ℤ) i : ℝ) (((![-1, 2] : Fin 2 → ℤ) i : ℝ) + 3))) :=
  isIntegralSelfAffineTile_scaledCubeDigitSet (by decide) (![-1, 2]) (by decide)

-- Non-vacuity and strict decay witness for `singularValueFn` in dimension `n = 2`.
example :
    singularValueFn (n := 2) (![1 / 2, 1 / 4]) 3 < ∏ i : Fin 2, (![1 / 2, 1 / 4] : Fin 2 → ℝ) i :=
  singularValueFn_lt_prod (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)

end Examples

end PaperLib.Dynamics
