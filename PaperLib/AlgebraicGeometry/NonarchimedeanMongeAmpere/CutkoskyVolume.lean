module

public import PaperLib.AlgebraicGeometry.Positivity.Volume
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import TauCeti.AlgebraicGeometry.CartierDivisor.Picard

import PaperLib.AlgebraicGeometry.Berkovich.CutkoskyProof
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import TauCeti.AlgebraicGeometry.Cohomology.Spec

/-!
# Cutkosky's Volume-as-a-Limit Theorem, Asymptotic Ratios, and Stolz–Cesàro Corollaries

For a scheme $X$ over a field $k$, an integer dimension parameter $d \in \mathbb{N}$, and a Picard
line-bundle class $a \in \mathrm{Pic}(X)$ (`TauCeti.AlgebraicGeometry.LineBundleClass X`), this
module develops the asymptotic volume-ratio calculus, proves Cutkosky's volume-as-a-limit theorem
over arbitrary fields, derives its standard corollaries for Picard
classes, Cartier divisors, and projective varieties, and establishes (under standard Lean axioms)
base-case witnesses
and hypothesis-sharpness counterexamples:

1. **Asymptotic volume ratios and Stolz–Cesàro cumulative averages (under standard Lean axioms)**:
   the normalized section-growth ratio `LineBundleClass.volumeRatio`
   $m \mapsto d!\, h^0_k(X, a^m) / m^d$, the cumulative Stolz–Cesàro ratio
   `LineBundleClass.partialSumVolumeRatio`
   $N \mapsto (d + 1)! \bigl(\sum_{m=1}^N h^0_k(X, a^m)\bigr) / N^{d+1}$, the general
   Stolz–Cesàro power-sum convergence theorem
   `LineBundleClass.tendsto_partialSum_div_pow_of_tendsto_div_pow`, and limit-to-volume bridges
   equating the real limit with `LineBundleClass.volume`, `LineBundleClass.ennrealVolume`,
   the extended `Filter.liminf`, rescaling homogeneity for $a^p$, and bigness.
2. **Cutkosky's Volume-as-a-Limit Theorem**:
   `AlgebraicGeometry.cutkosky_volume_limit` proves that on every proper algebraic variety $X$ over
   an arbitrary field $k$ of algebraic dimension $d = \dim_k X$, every Picard class
   $a \in \mathrm{Pic}(X)$ has finite-dimensional $0$-th cohomology $H^0(X, a^m)$ for all
   $m \in \mathbb{N}$ and its volume ratio converges to a finite real limit.
3. **Standard consequences**:
   finite $0$-th cohomology, bounded section growth, convergence of `volumeRatio` and
   `partialSumVolumeRatio` to `volume`, equality of `ennrealVolume` with both `ENNReal.ofReal` of
   the real volume and `Filter.liminf`, exact degree-$d$ homogeneity of `volume` under positive
   powers $a^p$, equivalence of bigness with positive real volume, vanishing of the volume ratio
   for non-big classes, Cartier divisor specializations via `D.toLineBundleClass`, and projective
   variety specializations.
4. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   unconditional proofs under standard Lean axioms of volume-ratio and cumulative-sum convergence
   on projective
   spaces $\mathbb{P}^d_k$ ($d \ge 1$, $n \in \mathbb{Z}$, with concrete witnesses on
   $\mathbb{P}^1_{\mathbb{Q}}$) and on the $0$-dimensional proper variety $\mathrm{Spec}\, k$,
   paired with sharpness counterexamples showing failure of finite cohomology when properness is
   dropped on the affine line $\mathbb{A}^1_k = \mathrm{Spec}\, k[T]$ and divergence of the volume
   ratio when the dimension exponent is mis-specified ($d' = 0 \ne 1$) on
   $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

- `LineBundleClass.volumeRatio`, `LineBundleClass.partialSumVolumeRatio`,
  `LineBundleClass.tendsto_partialSum_div_pow_of_tendsto_div_pow`,
  `LineBundleClass.ennrealVolume_eq_ofReal_of_tendsto_volumeRatio`,
  `LineBundleClass.volume_eq_of_tendsto_volumeRatio`,
  `LineBundleClass.tendsto_volumeRatio_volume_of_exists_tendsto`,
  `LineBundleClass.ennrealVolume_eq_liminf_of_exists_tendsto_volumeRatio`,
  `LineBundleClass.tendsto_volumeRatio_pow_of_tendsto_volumeRatio`,
  `LineBundleClass.volume_pow_of_exists_tendsto_volumeRatio`,
  `LineBundleClass.tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio`,
  `LineBundleClass.isBig_iff_volume_pos_of_forall_finiteCohomology_and_exists_tendsto`.
- `AlgebraicGeometry.cutkosky_volume_limit`: Cutkosky's
  volume-as-a-limit theorem on proper varieties over arbitrary fields.
- `AlgebraicGeometry.finiteCohomology_zero_of_isProperVarietyOver`,
  `AlgebraicGeometry.hasBoundedSectionGrowth_of_isProperVarietyOver`,
  `AlgebraicGeometry.tendsto_volumeRatio_volume_of_isProperVarietyOver`,
  `AlgebraicGeometry.ennrealVolume_eq_ofReal_volume_of_isProperVarietyOver`,
  `AlgebraicGeometry.ennrealVolume_eq_liminf_of_isProperVarietyOver`,
  `AlgebraicGeometry.volume_pow_of_isProperVarietyOver`,
  `AlgebraicGeometry.tendsto_partialSumVolumeRatio_of_isProperVarietyOver`,
  `AlgebraicGeometry.isBig_iff_volume_pos_of_isProperVarietyOver`,
  `AlgebraicGeometry.tendsto_volumeRatio_zero_of_not_isBig_of_isProperVarietyOver`,
  `AlgebraicGeometry.tendsto_volumeRatio_cartierDivisor_of_isProperVarietyOver`,
  `AlgebraicGeometry.volume_nsmul_cartierDivisor_of_isProperVarietyOver`,
  `AlgebraicGeometry.tendsto_partialSumVolumeRatio_cartierDivisor_of_isProperVarietyOver`,
  `AlgebraicGeometry.tendsto_volumeRatio_volume_of_isProjectiveVarietyOver`,
  `AlgebraicGeometry.volume_pow_of_isProjectiveVarietyOver`,
  `AlgebraicGeometry.tendsto_partialSumVolumeRatio_of_isProjectiveVarietyOver`,
  `AlgebraicGeometry.isBig_iff_volume_pos_of_isProjectiveVarietyOver`.
- `AlgebraicGeometry.tendsto_volumeRatio_projTwistingClass`,
  `AlgebraicGeometry.tendsto_partialSumVolumeRatio_projTwistingClass`,
  `AlgebraicGeometry.tendsto_volumeRatio_one_spec_self`,
  `AlgebraicGeometry.not_finiteCohomology_zero_one_spec_polynomial`,
  `AlgebraicGeometry.not_exists_tendsto_volumeRatio_zero_projTwistingClass_one_projectiveLine_rat`.
-/

public section

open AlgebraicGeometry Filter
open PaperLib.AlgebraicGeometry.LineBundleClass
  (FiniteCohomology HasBoundedSectionGrowth IsBig cohomologyFinrank cohomologyFinrank_mk
    ennrealVolume ennrealVolume_def finiteCohomology_mk hasBoundedSectionGrowth_iff
    isBig_iff_volume_pos projTwistingClass projTwistingClass_def projTwistingClass_pow volume
    volume_def volume_nonneg)
open scoped ENNReal NNReal Topology

universe u

/-! ### Part 1: Asymptotic Volume Ratios and Stolz–Cesàro Infrastructure (in Lean with standard
axioms) -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

noncomputable section VolumeRatioDefs

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The $m$-th normalized degree-$d$ volume ratio $d!\, h^0_k(X, a^m) / m^d \in \mathbb{R}_{\ge 0}$
of a Picard line-bundle class $a \in \mathrm{Pic}(X)$ over a field $k$. -/
def volumeRatio (d : ℕ) (a : LineBundleClass X) (m : ℕ) : ℝ :=
  (cohomologyFinrank k 0 (a ^ m) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)

/-- Definitional expansion of `a.volumeRatio k d m`. -/
theorem volumeRatio_def (d : ℕ) (a : LineBundleClass X) (m : ℕ) :
    a.volumeRatio k d m =
      (cohomologyFinrank k 0 (a ^ m) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) := by rfl

/-- The normalized volume ratio `a.volumeRatio k d m` is always nonnegative. -/
theorem volumeRatio_nonneg (d : ℕ) (a : LineBundleClass X) (m : ℕ) :
    0 ≤ a.volumeRatio k d m := by
  rw [volumeRatio_def]; positivity

/-- In dimension $d = 0$, the normalized volume ratio `a.volumeRatio k 0 m` equals
$h^0_k(X, a^m)$. -/
@[simp, grind =]
theorem volumeRatio_zero_dim (a : LineBundleClass X) (m : ℕ) :
    a.volumeRatio k 0 m = (cohomologyFinrank k 0 (a ^ m) : ℝ) := by
  simp [volumeRatio_def]

/-- For every nonzero $m \in \mathbb{N}$, casting `a.volumeRatio k d m` into
$\mathbb{R}_{\ge 0}^{\infty}$ equals the $m$-th extended volume ratio term. -/
theorem ofReal_volumeRatio_eq_of_ne_zero (d : ℕ) (a : LineBundleClass X) {m : ℕ} (hm : m ≠ 0) :
    ENNReal.ofReal (a.volumeRatio k d m) =
      (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) d
  rw [volumeRatio_def, ENNReal.ofReal_div_of_pos hm_pos,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

/-- The $N$-th cumulative Stolz–Cesàro degree-$d$ volume ratio
$(d + 1)! \bigl(\sum_{m=1}^N h^0_k(X, a^m)\bigr) / N^{d+1} \in \mathbb{R}_{\ge 0}$ of a Picard
line-bundle class $a \in \mathrm{Pic}(X)$ over a field $k$. -/
def partialSumVolumeRatio (d : ℕ) (a : LineBundleClass X) (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 N, (cohomologyFinrank k 0 (a ^ m) : ℝ)) * ((d + 1).factorial : ℝ) /
    ((N : ℝ) ^ (d + 1))

/-- Definitional expansion of `a.partialSumVolumeRatio k d N`. -/
theorem partialSumVolumeRatio_def (d : ℕ) (a : LineBundleClass X) (N : ℕ) :
    a.partialSumVolumeRatio k d N =
      (∑ m ∈ Finset.Icc 1 N, (cohomologyFinrank k 0 (a ^ m) : ℝ)) * ((d + 1).factorial : ℝ) /
        ((N : ℝ) ^ (d + 1)) := by rfl

/-- The cumulative volume ratio `a.partialSumVolumeRatio k d N` is always nonnegative. -/
theorem partialSumVolumeRatio_nonneg (d : ℕ) (a : LineBundleClass X) (N : ℕ) :
    0 ≤ a.partialSumVolumeRatio k d N := by
  rw [partialSumVolumeRatio_def]
  exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
    (by positivity)

/-- At $N = 0$, the cumulative volume ratio `a.partialSumVolumeRatio k d 0` vanishes. -/
@[simp, grind =]
theorem partialSumVolumeRatio_zero (d : ℕ) (a : LineBundleClass X) :
    a.partialSumVolumeRatio k d 0 = 0 := by
  simp [partialSumVolumeRatio_def]

end VolumeRatioDefs

section StolzCesaroVolume

private lemma tendsto_pow_succ_sub_pow_div_pow (d : ℕ) :
    Tendsto
      (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) ^ (d + 1) - (N : ℝ) ^ (d + 1)) / (((N + 1 : ℕ) : ℝ) ^ d))
      atTop (𝓝 ((d + 1 : ℕ) : ℝ)) := by
  have hterm (j : ℕ) :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ j) atTop (𝓝 (1 : ℝ)) := by
    have hdiv : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 - (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      rw [sub_zero] at h1
      refine h1.congr fun N ↦ ?_
      have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    simpa only [one_pow] using hdiv.pow j
  have hsum : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range (d + 1), ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ j)
      atTop (𝓝 (∑ _j ∈ Finset.range (d + 1), (1 : ℝ))) :=
    tendsto_finsetSum _ fun j _ ↦ hterm j
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  refine hsum.congr fun N ↦ ?_
  clear hsum hterm
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  induction d with
  | zero =>
    simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, div_one]
    push_cast; ring
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, div_pow]
    have hpow : ((N + 1 : ℕ) : ℝ) ^ (e + 1) ≠ 0 := pow_ne_zero _ hN1
    have hsub : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    field_simp
    rw [pow_succ, pow_succ, hsub]
    ring

/-- **Stolz–Cesàro convergence for power-weighted partial sums**: if
$d!\, f(m) / m^d \to L$ as $m \to \infty$, then the cumulative average
$(d + 1)! \bigl(\sum_{m=1}^N f(m)\bigr) / N^{d+1}$ also converges to $L$ as $N \to \infty$. -/
theorem tendsto_partialSum_div_pow_of_tendsto_div_pow {f : ℕ → ℝ} {d : ℕ} {L : ℝ}
    (h : Tendsto (fun m : ℕ ↦ f m * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 L)) :
    Tendsto
      (fun N : ℕ ↦ (∑ m ∈ Finset.Icc 1 N, f m) * ((d + 1).factorial : ℝ) / ((N : ℝ) ^ (d + 1)))
      atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun N ↦ (∑ m ∈ Finset.Icc 1 N, f m) * ((d + 1).factorial : ℝ)
  let b : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (d + 1)
  have hb_mono : StrictMono b := fun m n hmn ↦
    pow_lt_pow_left₀ (Nat.cast_lt.mpr hmn) (Nat.cast_nonneg m) (Nat.succ_ne_zero d)
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero d)).comp tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun N : ℕ ↦ f (N + 1) * (d.factorial : ℝ) / (((N + 1 : ℕ) : ℝ) ^ d))
      atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hdenom := tendsto_pow_succ_sub_pow_div_pow d
  have hfactor : Tendsto
      (fun N : ℕ ↦ ((d + 1 : ℕ) : ℝ) /
        ((((N + 1 : ℕ) : ℝ) ^ (d + 1) - (N : ℝ) ^ (d + 1)) / (((N + 1 : ℕ) : ℝ) ^ d)))
      atTop (𝓝 1) := by
    have hd0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simpa only [div_eq_mul_inv, mul_inv_cancel₀ hd0] using
      (hdenom.inv₀ hd0).const_mul ((d + 1 : ℕ) : ℝ)
  have hdiff : Tendsto (fun N : ℕ ↦ (b (N + 1) - b N)⁻¹ • (a (N + 1) - a N)) atTop (𝓝 L) := by
    have hprod : Tendsto
        (fun N : ℕ ↦ (f (N + 1) * (d.factorial : ℝ) / (((N + 1 : ℕ) : ℝ) ^ d)) *
          (((d + 1 : ℕ) : ℝ) /
            ((((N + 1 : ℕ) : ℝ) ^ (d + 1) - (N : ℝ) ^ (d + 1)) / (((N + 1 : ℕ) : ℝ) ^ d))))
        atTop (𝓝 (L * 1)) := hshift.mul hfactor
    rw [mul_one] at hprod
    refine hprod.congr fun N ↦ ?_
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    have ha_sub : a (N + 1) - a N = f (N + 1) * ((d + 1).factorial : ℝ) := by
      dsimp only [a]
      rw [hIcc, Finset.sum_insert hnotmem]
      ring
    have hN1d : (((N + 1 : ℕ) : ℝ) ^ d) ≠ 0 := by positivity
    have hb_sub : b (N + 1) - b N ≠ 0 := (sub_pos.mpr (hb_mono (Nat.lt_succ_self N))).ne'
    have hfac : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [smul_eq_mul, ha_sub, hfac]
    dsimp only [b] at hb_sub ⊢
    field_simp
  have hsc := Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hdiff
  refine hsc.congr fun N ↦ ?_
  simp only [a, b, smul_eq_mul, div_eq_inv_mul]

end StolzCesaroVolume

noncomputable section LimitBridges

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If the real volume ratios `a.volumeRatio k d m` converge to $v \in \mathbb{R}$, then the
extended volume ratios in $\mathbb{R}_{\ge 0}^{\infty}$ converge to `ENNReal.ofReal v`. -/
theorem tendsto_ennrealVolumeRatio_of_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X} {v : ℝ}
    (hv : Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    Tendsto
      (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ d))
      atTop (𝓝 (ENNReal.ofReal v)) := by
  refine (ENNReal.tendsto_ofReal hv).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact ofReal_volumeRatio_eq_of_ne_zero k d a (by omega)

/-- When `a.volumeRatio k d` converges to a finite real limit $v$, the extended volume
`ennrealVolume k d a` equals `ENNReal.ofReal v`. -/
theorem ennrealVolume_eq_ofReal_of_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X} {v : ℝ}
    (hv : Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    ennrealVolume k d a = ENNReal.ofReal v := by
  rw [ennrealVolume_def]
  exact (tendsto_ennrealVolumeRatio_of_tendsto_volumeRatio hv).limsup_eq

/-- When `a.volumeRatio k d` converges to a finite real limit, the extended volume
`ennrealVolume k d a` is finite. -/
theorem ennrealVolume_ne_top_of_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X} {v : ℝ}
    (hv : Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    ennrealVolume k d a ≠ ⊤ := by
  rw [ennrealVolume_eq_ofReal_of_tendsto_volumeRatio hv]
  exact ENNReal.ofReal_ne_top

/-- When `a.volumeRatio k d` converges to $v \in \mathbb{R}$, the real volume `volume k d a`
equals $v$. -/
theorem volume_eq_of_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X} {v : ℝ}
    (hv : Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    volume k d a = v := by
  have hv0 : 0 ≤ v := ge_of_tendsto' hv (volumeRatio_nonneg k d a)
  rw [volume_def, ennrealVolume_eq_ofReal_of_tendsto_volumeRatio hv, ENNReal.toReal_ofReal hv0]

/-- Whenever `a.volumeRatio k d` converges to some real limit, its limit is `volume k d a`. -/
theorem tendsto_volumeRatio_volume_of_exists_tendsto {d : ℕ} {a : LineBundleClass X}
    (h : ∃ v : ℝ, Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    Tendsto (a.volumeRatio k d) atTop (𝓝 (volume k d a)) := by
  obtain ⟨v, hv⟩ := h
  rwa [volume_eq_of_tendsto_volumeRatio hv]

/-- Whenever `a.volumeRatio k d` converges to a finite real limit, the extended volume
`ennrealVolume k d a` ($\limsup$) coincides with the corresponding $\liminf$. -/
theorem ennrealVolume_eq_liminf_of_exists_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X}
    (h : ∃ v : ℝ, Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    ennrealVolume k d a =
      Filter.liminf
        (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ d))
        atTop := by
  obtain ⟨v, hv⟩ := h
  have ht := tendsto_ennrealVolumeRatio_of_tendsto_volumeRatio hv
  rw [ennrealVolume_def, ht.limsup_eq, ht.liminf_eq]

/-- If `a.volumeRatio k d` converges to $v$, then for every positive integer $p > 0$ the volume
ratios of $a^p$ converge to $p^d v$. -/
theorem tendsto_volumeRatio_pow_of_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X} {v : ℝ}
    (hv : Tendsto (a.volumeRatio k d) atTop (𝓝 v)) {p : ℕ} (hp : 0 < p) :
    Tendsto ((a ^ p).volumeRatio k d) atTop (𝓝 ((p : ℝ) ^ d * v)) := by
  have hsub : Tendsto (fun m : ℕ ↦ p * m) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left p h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hp⟩
  have hmul : Tendsto (fun m : ℕ ↦ (p : ℝ) ^ d * a.volumeRatio k d (p * m)) atTop
      (𝓝 ((p : ℝ) ^ d * v)) :=
    (hv.comp hsub).const_mul ((p : ℝ) ^ d)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp0 : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne')
  rw [volumeRatio_def, volumeRatio_def, ← pow_mul, Nat.cast_mul, mul_pow]
  field_simp

/-- Whenever `a.volumeRatio k d` converges to a finite real limit, the real volume satisfies exact
degree-$d$ homogeneity $\mathrm{vol}_{k,d}(X, a^p) = p^d\, \mathrm{vol}_{k,d}(X, a)$ for every
integer $p > 0$. -/
theorem volume_pow_of_exists_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X}
    (h : ∃ v : ℝ, Tendsto (a.volumeRatio k d) atTop (𝓝 v)) {p : ℕ} (hp : 0 < p) :
    volume k d (a ^ p) = (p : ℝ) ^ d * volume k d a := by
  obtain ⟨v, hv⟩ := h
  rw [volume_eq_of_tendsto_volumeRatio (tendsto_volumeRatio_pow_of_tendsto_volumeRatio hv hp),
    volume_eq_of_tendsto_volumeRatio hv]

/-- If `a.volumeRatio k d` converges to $v$, then the cumulative Stolz–Cesàro volume ratios
`a.partialSumVolumeRatio k d` also converge to $v$. -/
theorem tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio {d : ℕ} {a : LineBundleClass X}
    {v : ℝ} (hv : Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    Tendsto (a.partialSumVolumeRatio k d) atTop (𝓝 v) :=
  tendsto_partialSum_div_pow_of_tendsto_div_pow hv

/-- Under finite $0$-th cohomology of positive powers and existence of the volume limit, bigness of
$a$ is equivalent to strict positivity of its real volume `volume k d a`. -/
theorem isBig_iff_volume_pos_of_forall_finiteCohomology_and_exists_tendsto {d : ℕ}
    {a : LineBundleClass X} (hfin : ∀ m : ℕ, 0 < m → FiniteCohomology k 0 (a ^ m))
    (hlim : ∃ v : ℝ, Tendsto (a.volumeRatio k d) atTop (𝓝 v)) :
    IsBig k d a ↔ 0 < volume k d a := by
  obtain ⟨v, hv⟩ := hlim
  have hbd : HasBoundedSectionGrowth k d a :=
    (hasBoundedSectionGrowth_iff k).mpr ⟨hfin, ennrealVolume_ne_top_of_tendsto_volumeRatio hv⟩
  rw [isBig_iff_volume_pos, and_iff_right hbd]

end LimitBridges

end TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Part 2: Cutkosky's Volume-as-a-Limit Theorem -/

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-- The Picard line-bundle class of a nonnegative integer multiple $p \cdot D$ of a Cartier divisor
$D$ equals the $p$-th tensor power of `D.toLineBundleClass`. -/
@[simp]
theorem toLineBundleClass_nsmul {X : Scheme.{u}} [IsIntegral X] (p : ℕ)
    (D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X) :
    (p • D).toLineBundleClass = D.toLineBundleClass ^ p := by
  apply Additive.ofMul.injective
  rw [← TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClassHom_apply, map_nsmul,
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClassHom_apply]
  rfl

/-- **Cutkosky's Volume-as-a-Limit Theorem**: on a proper algebraic variety $X$ over an arbitrary
field $k$ of algebraic dimension $d = \mathrm{dim}_k X$, every Picard line-bundle class
$a \in \mathrm{Pic}(X)$ has finite-dimensional $0$-th cohomology $H^0(X, a^m)$ for all
$m \in \mathbb{N}$, and its normalized section-growth ratio $d!\, h^0_k(X, a^m) / m^d$ converges to
a finite real limit as $m \to \infty$. -/
theorem cutkosky_volume_limit (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k] (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    (∀ m : ℕ, FiniteCohomology k 0 (a ^ m)) ∧
      ∃ v : ℝ, Filter.Tendsto (a.volumeRatio k (X.varietyDim k)) Filter.atTop (𝓝 v) := by
  let : IsIntegral X := hX.toIsIntegral
  obtain ⟨hfin, v, hv⟩ := CutkoskyProof.cutkosky_volume_limit_proof k a
  exact ⟨hfin, v, hv.congr fun m ↦ (LineBundleClass.volumeRatio_def k (X.varietyDim k) a m).symm⟩

/-! ### Part 3: Standard Consequences -/

section ProperVarietyCorollaries

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Every Picard line-bundle class on a proper variety over a field $k$ has finite-dimensional
$0$-th cohomology over $k$. -/
theorem finiteCohomology_zero_of_isProperVarietyOver [X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    FiniteCohomology k 0 a := by
  simpa only [pow_one] using (cutkosky_volume_limit k a).1 1

/-- Every Picard line-bundle class on a proper variety $X$ over a field $k$ has bounded section
growth in dimension $\mathrm{dim}_k X$. -/
theorem hasBoundedSectionGrowth_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    HasBoundedSectionGrowth k (X.varietyDim k) a := by
  let : IsIntegral X := hX.toIsIntegral
  obtain ⟨hfin, _, hv⟩ := cutkosky_volume_limit k a
  exact (hasBoundedSectionGrowth_iff k).mpr
    ⟨fun m _ ↦ hfin m, LineBundleClass.ennrealVolume_ne_top_of_tendsto_volumeRatio hv⟩

/-- On a proper variety $X$ over a field $k$, the normalized volume ratio `a.volumeRatio` of every
Picard line-bundle class $a \in \mathrm{Pic}(X)$ converges to its real volume `volume`. -/
theorem tendsto_volumeRatio_volume_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    Tendsto (a.volumeRatio k (X.varietyDim k)) atTop (𝓝 (volume k (X.varietyDim k) a)) := by
  let : IsIntegral X := hX.toIsIntegral
  exact LineBundleClass.tendsto_volumeRatio_volume_of_exists_tendsto (cutkosky_volume_limit k a).2

/-- On a proper variety $X$ over a field $k$, the extended volume `ennrealVolume` equals
`ENNReal.ofReal` of the real volume `volume`. -/
theorem ennrealVolume_eq_ofReal_volume_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    ennrealVolume k (X.varietyDim k) a = ENNReal.ofReal (volume k (X.varietyDim k) a) := by
  let : IsIntegral X := hX.toIsIntegral
  exact (hasBoundedSectionGrowth_of_isProperVarietyOver k a).ofReal_volume_eq.symm

/-- On a proper variety $X$ over a field $k$, the extended volume ($\limsup$) of every Picard class
$a \in \mathrm{Pic}(X)$ equals the corresponding $\liminf$. -/
theorem ennrealVolume_eq_liminf_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    ennrealVolume k (X.varietyDim k) a =
      Filter.liminf
        (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) *
          ((X.varietyDim k).factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ (X.varietyDim k)))
        atTop := by
  let : IsIntegral X := hX.toIsIntegral
  exact LineBundleClass.ennrealVolume_eq_liminf_of_exists_tendsto_volumeRatio
    (cutkosky_volume_limit k a).2

/-- On a proper variety $X$ over a field $k$, the real volume satisfies exact
degree-$\mathrm{dim}_k X$ homogeneity $\mathrm{vol}(a^p) = p^{\mathrm{dim}_k X} \mathrm{vol}(a)$
for every $p > 0$. -/
theorem volume_pow_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) {p : ℕ} (hp : 0 < p) :
    have : IsIntegral X := hX.toIsIntegral
    volume k (X.varietyDim k) (a ^ p) =
      (p : ℝ) ^ (X.varietyDim k) * volume k (X.varietyDim k) a := by
  let : IsIntegral X := hX.toIsIntegral
  exact LineBundleClass.volume_pow_of_exists_tendsto_volumeRatio (cutkosky_volume_limit k a).2 hp

/-- On a proper variety $X$ over a field $k$, the cumulative Stolz–Cesàro volume ratio
`a.partialSumVolumeRatio` converges to `volume`. -/
theorem tendsto_partialSumVolumeRatio_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    Tendsto (a.partialSumVolumeRatio k (X.varietyDim k)) atTop
      (𝓝 (volume k (X.varietyDim k) a)) := by
  let : IsIntegral X := hX.toIsIntegral
  exact LineBundleClass.tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio
    (tendsto_volumeRatio_volume_of_isProperVarietyOver k a)

/-- On a proper variety $X$ over a field $k$, a Picard line-bundle class is big in dimension
$\mathrm{dim}_k X$ if and only if its real volume is strictly positive. -/
theorem isBig_iff_volume_pos_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    IsBig k (X.varietyDim k) a ↔ 0 < volume k (X.varietyDim k) a := by
  let : IsIntegral X := hX.toIsIntegral
  exact LineBundleClass.isBig_iff_volume_pos_of_forall_finiteCohomology_and_exists_tendsto
    (fun m _ ↦ (cutkosky_volume_limit k a).1 m) (cutkosky_volume_limit k a).2

/-- On a proper variety $X$ over a field $k$, every non-big Picard line-bundle class has volume
ratio converging to $0$. -/
theorem tendsto_volumeRatio_zero_of_not_isBig_of_isProperVarietyOver [hX : X.IsProperVarietyOver k]
    {a : LineBundleClass X}
    (hnb : have : IsIntegral X := hX.toIsIntegral; ¬ IsBig k (X.varietyDim k) a) :
    have : IsIntegral X := hX.toIsIntegral
    Tendsto (a.volumeRatio k (X.varietyDim k)) atTop (𝓝 0) := by
  let : IsIntegral X := hX.toIsIntegral
  have hvol0 : volume k (X.varietyDim k) a = 0 :=
    le_antisymm (not_lt.mp ((isBig_iff_volume_pos_of_isProperVarietyOver k a).not.mp hnb))
      (volume_nonneg k (X.varietyDim k) a)
  simpa only [hvol0] using tendsto_volumeRatio_volume_of_isProperVarietyOver k a

end ProperVarietyCorollaries

section CartierDivisorCorollaries

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [X.IsProperVarietyOver k]

/-- For every Cartier divisor $D$ on a proper variety $X$ over a field $k$, the normalized
global-section growth ratio $d!\, h^0_k(X, \mathcal{O}_X(mD)) / m^d$ converges to
$\mathrm{vol}(D)$ as $m \to \infty$. -/
theorem tendsto_volumeRatio_cartierDivisor_of_isProperVarietyOver
    (D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X) :
    Tendsto
      (fun m : ℕ ↦
        (cohomologyFinrank k 0 (m • D).toLineBundleClass : ℝ) *
          ((X.varietyDim k).factorial : ℝ) / ((m : ℝ) ^ (X.varietyDim k)))
      atTop (𝓝 (volume k (X.varietyDim k) D.toLineBundleClass)) := by
  refine (tendsto_volumeRatio_volume_of_isProperVarietyOver k D.toLineBundleClass).congr fun m ↦ ?_
  rw [LineBundleClass.volumeRatio_def, toLineBundleClass_nsmul]

/-- For every Cartier divisor $D$ on a proper variety $X$ over a field $k$ and every integer
$p > 0$, the real volume satisfies $\mathrm{vol}(p \cdot D) = p^{\mathrm{dim}_k X} \mathrm{vol}(D)$.
-/
theorem volume_nsmul_cartierDivisor_of_isProperVarietyOver
    (D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X) {p : ℕ} (hp : 0 < p) :
    volume k (X.varietyDim k) (p • D).toLineBundleClass =
      (p : ℝ) ^ (X.varietyDim k) * volume k (X.varietyDim k) D.toLineBundleClass := by
  rw [toLineBundleClass_nsmul]
  exact volume_pow_of_isProperVarietyOver k D.toLineBundleClass hp

/-- For every Cartier divisor $D$ on a proper variety $X$ over a field $k$, the cumulative
Stolz–Cesàro section average
$(d + 1)! \bigl(\sum_{m=1}^N h^0_k(X, \mathcal{O}_X(mD))\bigr) / N^{d+1}$ converges to
$\mathrm{vol}(D)$ as $N \to \infty$. -/
theorem tendsto_partialSumVolumeRatio_cartierDivisor_of_isProperVarietyOver
    (D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X) :
    Tendsto
      (fun N : ℕ ↦
        (∑ m ∈ Finset.Icc 1 N, (cohomologyFinrank k 0 (m • D).toLineBundleClass : ℝ)) *
          ((X.varietyDim k + 1).factorial : ℝ) / ((N : ℝ) ^ (X.varietyDim k + 1)))
      atTop (𝓝 (volume k (X.varietyDim k) D.toLineBundleClass)) := by
  refine (tendsto_partialSumVolumeRatio_of_isProperVarietyOver k
    D.toLineBundleClass).congr fun N ↦ ?_
  rw [LineBundleClass.partialSumVolumeRatio_def]
  simp_rw [toLineBundleClass_nsmul]

end CartierDivisorCorollaries

section ProjectiveVarietyCorollaries

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [hX : X.IsProjectiveVarietyOver k]

/-- On a projective variety $X$ over a field $k$, the normalized volume ratio of every Picard
line-bundle class converges to its real volume. -/
theorem tendsto_volumeRatio_volume_of_isProjectiveVarietyOver (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    Tendsto (a.volumeRatio k (X.varietyDim k)) atTop (𝓝 (volume k (X.varietyDim k) a)) :=
  tendsto_volumeRatio_volume_of_isProperVarietyOver k a

/-- On a projective variety $X$ over a field $k$, the real volume satisfies exact
degree-$\mathrm{dim}_k X$ homogeneity under positive tensor powers. -/
theorem volume_pow_of_isProjectiveVarietyOver (a : LineBundleClass X) {p : ℕ} (hp : 0 < p) :
    have : IsIntegral X := hX.toIsIntegral
    volume k (X.varietyDim k) (a ^ p) =
      (p : ℝ) ^ (X.varietyDim k) * volume k (X.varietyDim k) a :=
  volume_pow_of_isProperVarietyOver k a hp

/-- On a projective variety $X$ over a field $k$, the cumulative Stolz–Cesàro volume ratio of every
Picard line-bundle class converges to its real volume. -/
theorem tendsto_partialSumVolumeRatio_of_isProjectiveVarietyOver (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    Tendsto (a.partialSumVolumeRatio k (X.varietyDim k)) atTop
      (𝓝 (volume k (X.varietyDim k) a)) :=
  tendsto_partialSumVolumeRatio_of_isProperVarietyOver k a

/-- On a projective variety $X$ over a field $k$, a Picard line-bundle class is big if and only if
its real volume is strictly positive. -/
theorem isBig_iff_volume_pos_of_isProjectiveVarietyOver (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    IsBig k (X.varietyDim k) a ↔ 0 < volume k (X.varietyDim k) a :=
  isBig_iff_volume_pos_of_isProperVarietyOver k a

end ProjectiveVarietyCorollaries

/-! ### Part 4: Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness
Counterexamples -/

section StandardAxiomsWitnesses

private lemma multichoose_succ_mul_factorial_eq_prod (d r : ℕ) :
    (d + 1).multichoose r * d.factorial = ∏ j ∈ Finset.range d, (r + j + 1) := by
  rw [Nat.multichoose_eq, show d + 1 + r - 1 = r + d by omega,
    ← Nat.choose_symm_of_eq_add (by omega : r + d = d + r)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have hstep : (r + (d + 1)).choose (d + 1) * (d + 1) = (r + d + 1) * (r + d).choose d := by
      simpa only [Nat.add_assoc, mul_comm] using (Nat.add_one_mul_choose_eq (r + d) d).symm
    calc
      (r + (d + 1)).choose (d + 1) * ((d + 1) * d.factorial)
        = ((r + (d + 1)).choose (d + 1) * (d + 1)) * d.factorial := by ring
      _ = ((r + d + 1) * (r + d).choose d) * d.factorial := by rw [hstep]
      _ = (r + d).choose d * d.factorial * (r + d + 1) := by ring

/-- Base case (under standard Lean axioms) on projective space $\mathbb{P}^d_k =
\mathrm{Proj}(\mathrm{Sym}_k(M))$
($d \ge 1$): for every integer $n \in \mathbb{Z}$, the normalized volume ratio of $[\mathcal{O}(n)]$
converges to $(\max(n, 0))^d$. -/
theorem tendsto_volumeRatio_projTwistingClass (k : Type u) [Field k] {M : Type u}
    [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ] (b : Module.Basis κ k M)
    {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    Tendsto ((projTwistingClass k M n).volumeRatio k d) atTop
      (𝓝 ((max (n : ℝ) 0) ^ d)) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hmax : max (n : ℝ) 0 = 0 := max_eq_right (by exact_mod_cast hn.le)
    rw [hmax, zero_pow (by omega)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmn : (m : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by omega) hn
    have : Subsingleton (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)
          ((m : ℤ) * n)) 0) :=
      TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hmn b
    rw [LineBundleClass.volumeRatio_def, projTwistingClass_pow,
      projTwistingClass_def, cohomologyFinrank_mk,
      Module.finrank_zero_of_subsingleton]
    simp
  · rw [Int.cast_zero, max_self, zero_pow (by omega)]
    have ht : Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    rw [LineBundleClass.volumeRatio_def, projTwistingClass_pow, mul_zero,
      projTwistingClass_def, cohomologyFinrank_mk]
    have hrk : Module.finrank k (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (0 : ℕ)) 0) =
        1 := by
      rw [TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf 0 b, hκ,
        Nat.multichoose_eq, add_zero, Nat.add_sub_cancel, Nat.choose_zero_right]
    change (d.factorial : ℝ) / ((m : ℝ) ^ d) =
      (Module.finrank k (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (0 : ℕ)) 0) : ℝ) *
        (d.factorial : ℝ) / ((m : ℝ) ^ d)
    rw [hrk, Nat.cast_one, one_mul]
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn.le⟩
    have hmax : max ((a : ℤ) : ℝ) 0 = (a : ℝ) := by
      push_cast; exact max_eq_left (Nat.cast_nonneg a)
    rw [hmax]
    let g : ℕ → ℕ → ℝ := fun e m ↦ ∏ j ∈ Finset.range e, ((a : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ))
    have htend : ∀ e : ℕ, Tendsto (g e) atTop (𝓝 ((a : ℝ) ^ e)) := fun e ↦ by
      induction e with
      | zero => simp [g]
      | succ e ih =>
        have hfac : Tendsto (fun m : ℕ ↦ (a : ℝ) + ((e + 1 : ℕ) : ℝ) / (m : ℝ)) atTop
            (𝓝 ((a : ℝ) + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa only [g, Finset.prod_range_succ, pow_succ, add_zero] using ih.mul hfac
    refine (htend d).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [LineBundleClass.volumeRatio_def, projTwistingClass_pow,
      show (m : ℤ) * (a : ℤ) = ((m * a : ℕ) : ℤ) by push_cast; rfl,
      projTwistingClass_def, cohomologyFinrank_mk]
    have hrk := TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf (m * a) b
    rw [hκ] at hrk
    change g d m =
      (Module.finrank k (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)
          ((m * a : ℕ) : ℤ)) 0) : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)
    rw [hrk]
    have hnum : ((d + 1).multichoose (m * a) : ℝ) * (d.factorial : ℝ) =
        ∏ j ∈ Finset.range d, ((m * a + j + 1 : ℕ) : ℝ) := by
      exact_mod_cast multichoose_succ_mul_factorial_eq_prod d (m * a)
    have hden : (m : ℝ) ^ d = ∏ _j ∈ Finset.range d, (m : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; field_simp; ring

/-- standard Lean axioms Stolz–Cesàro cumulative-sum convergence on projective space
$\mathbb{P}^d_k$
($d \ge 1$): `partialSumVolumeRatio` of $[\mathcal{O}(n)]$ converges to $(\max(n, 0))^d$. -/
theorem tendsto_partialSumVolumeRatio_projTwistingClass (k : Type u) [Field k] {M : Type u}
    [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ] (b : Module.Basis κ k M)
    {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1) (n : ℤ) :
    Tendsto ((projTwistingClass k M n).partialSumVolumeRatio k d) atTop
      (𝓝 ((max (n : ℝ) 0) ^ d)) :=
  LineBundleClass.tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio
    (tendsto_volumeRatio_projTwistingClass k b hd hκ n)

/-- Concrete witness under standard Lean axioms on $\mathbb{P}^1_{\mathbb{Q}}$: the volume ratio
of
$[\mathcal{O}(1)]$ converges to $1$. -/
theorem tendsto_volumeRatio_projTwistingClass_one_projectiveLine_rat :
    Tendsto ((projTwistingClass ℚ (Fin 2 → ℚ) 1).volumeRatio ℚ 1) atTop (𝓝 1) := by
  have h := tendsto_volumeRatio_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) 1
  norm_num at h
  exact h

/-- Concrete witness under standard Lean axioms on $\mathbb{P}^1_{\mathbb{Q}}$: the cumulative
Stolz–Cesàro volume
ratio of $[\mathcal{O}(1)]$ converges to $1$. -/
theorem tendsto_partialSumVolumeRatio_projTwistingClass_one_projectiveLine_rat :
    Tendsto ((projTwistingClass ℚ (Fin 2 → ℚ) 1).partialSumVolumeRatio ℚ 1)
      atTop (𝓝 1) :=
  LineBundleClass.tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio
    tendsto_volumeRatio_projTwistingClass_one_projectiveLine_rat

/-- Concrete witness under standard Lean axioms on $\mathbb{P}^1_{\mathbb{Q}}$: the volume ratio
of
$[\mathcal{O}(-1)]$ converges to $0$. -/
theorem tendsto_volumeRatio_projTwistingClass_neg_one_projectiveLine_rat :
    Tendsto ((projTwistingClass ℚ (Fin 2 → ℚ) (-1)).volumeRatio ℚ 1) atTop
      (𝓝 0) := by
  have h := tendsto_volumeRatio_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-1)
  norm_num at h
  exact h

private lemma finiteCohomology_zero_one_spec_iff (k : Type u) [Field k] (A : Type u)
    [CommRing A] [Algebra k A] :
    FiniteCohomology k 0 (1 : LineBundleClass (Spec (.of A))) ↔ FiniteDimensional k A := by
  rw [← LineBundleClass.mk_trivial, finiteCohomology_mk]
  exact Module.Finite.equiv_iff (TauCeti.AlgebraicGeometry.cohomologyZeroTrivialSpecLinearEquiv k
    (.of A))

private lemma cohomologyFinrank_zero_one_spec (k : Type u) [Field k] (A : Type u)
    [CommRing A] [Algebra k A] :
    cohomologyFinrank k 0 (1 : LineBundleClass (Spec (.of A))) = Module.finrank k A := by
  rw [← LineBundleClass.mk_trivial, cohomologyFinrank_mk]
  exact (TauCeti.AlgebraicGeometry.cohomologyZeroTrivialSpecLinearEquiv k (.of A)).finrank_eq

/-- Base case (under standard Lean axioms) on the $0$-dimensional proper variety $\mathrm{Spec}\,
  k$:
every tensor
power of the trivial Picard class $1$ has finite-dimensional $0$-th cohomology over $k$. -/
theorem finiteCohomology_zero_pow_one_spec_self (k : Type u) [Field k] (m : ℕ) :
    FiniteCohomology k 0 ((1 : LineBundleClass (Spec (.of k))) ^ m) := by
  rw [one_pow, finiteCohomology_zero_one_spec_iff]
  infer_instance

/-- Base case (under standard Lean axioms) on the $0$-dimensional proper variety $\mathrm{Spec}\,
  k$:
the degree-$0$
volume ratio of the trivial Picard class $1$ converges to $1$. -/
theorem tendsto_volumeRatio_one_spec_self (k : Type u) [Field k] :
    Tendsto ((1 : LineBundleClass (Spec (.of k))).volumeRatio k 0) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun m ↦ ?_
  rw [LineBundleClass.volumeRatio_zero_dim, one_pow, cohomologyFinrank_zero_one_spec,
    Module.finrank_self, Nat.cast_one]

/-- Base case (under standard Lean axioms) on the $0$-dimensional proper variety $\mathrm{Spec}\,
  k$:
the cumulative
Stolz–Cesàro degree-$0$ volume ratio of the trivial Picard class $1$ converges to $1$. -/
theorem tendsto_partialSumVolumeRatio_one_spec_self (k : Type u) [Field k] :
    Tendsto ((1 : LineBundleClass (Spec (.of k))).partialSumVolumeRatio k 0) atTop (𝓝 1) :=
  LineBundleClass.tendsto_partialSumVolumeRatio_of_tendsto_volumeRatio
    (tendsto_volumeRatio_one_spec_self k)

/-- Hypothesis-sharpness counterexample (dropping properness): on the affine line
$\mathbb{A}^1_k = \mathrm{Spec}\, k[T]$, the trivial Picard class does not have finite-dimensional
$0$-th cohomology over $k$. -/
theorem not_finiteCohomology_zero_one_spec_polynomial (k : Type u) [Field k] :
    ¬ FiniteCohomology k 0 (1 : LineBundleClass (Spec (.of (Polynomial k)))) := by
  rw [finiteCohomology_zero_one_spec_iff]
  exact Polynomial.not_finite

/-- Bundled sharpness witness on $\mathbb{A}^1_k = \mathrm{Spec}\, k[T]$: the affine line is a
nontrivial affine variety over $k$ that fails properness and fails finite $0$-th cohomology for the
trivial Picard class. -/
theorem not_isProperVarietyOver_and_not_finiteCohomology_spec_polynomial (k : Type u) [Field k] :
    Nontrivial (Spec (.of (Polynomial k))) ∧
      (Spec (.of (Polynomial k))).IsAffineVarietyOver k ∧
      ¬ (Spec (.of (Polynomial k))).IsProperVarietyOver k ∧
      ¬ FiniteCohomology k 0 (1 : LineBundleClass (Spec (.of (Polynomial k)))) :=
  ⟨Scheme.instNontrivialSpecPolynomial k, Scheme.isAffineVarietyOver_spec_polynomial k,
    Scheme.not_isProperVarietyOver_spec_polynomial k,
    not_finiteCohomology_zero_one_spec_polynomial k⟩

/-- Hypothesis-sharpness counterexample (wrong dimension exponent): on $\mathbb{P}^1_{\mathbb{Q}}$,
replacing the true algebraic dimension $d = 1$ by $d' = 0$ makes the volume ratio of
$[\mathcal{O}(1)]$ diverge as $m + 1 \to \infty$. -/
theorem not_exists_tendsto_volumeRatio_zero_projTwistingClass_one_projectiveLine_rat :
    ¬ ∃ v : ℝ,
      Tendsto ((projTwistingClass ℚ (Fin 2 → ℚ) 1).volumeRatio ℚ 0) atTop
        (𝓝 v) := by
  rintro ⟨v, hv⟩
  have hval : ∀ m : ℕ,
      (projTwistingClass ℚ (Fin 2 → ℚ) 1).volumeRatio ℚ 0 m = (m : ℝ) + 1 := by
    intro m
    rw [LineBundleClass.volumeRatio_zero_dim, projTwistingClass_pow, mul_one,
      projTwistingClass_def, cohomologyFinrank_mk]
    have hrk := TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf m
      (Pi.basisFun ℚ (Fin 2))
    have hcard : (Fintype.card (Fin 2)).multichoose m = m + 1 := by
      simp only [Fintype.card_fin, Nat.multichoose_eq]
      rw [show 2 + m - 1 = m + 1 by omega, Nat.choose_succ_self_right]
    rw [hcard] at hrk
    change (Module.finrank ℚ (Scheme.Modules.Cohomology
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ))
        (m : ℕ)) 0) : ℝ) = (m : ℝ) + 1
    rw [hrk, Nat.cast_add, Nat.cast_one]
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop (𝓝 v) := hv.congr hval
  have hatTop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact not_tendsto_atTop_of_tendsto_nhds htend hatTop

end StandardAxiomsWitnesses

end AlgebraicGeometry
