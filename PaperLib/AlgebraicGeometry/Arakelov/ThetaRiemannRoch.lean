module

public import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Compactness
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.LFunctions.Theta.Inversion

/-!
# Dualizing Arakelov Divisors, Theta Invariants, and Arithmetic Riemann–Roch

Let $K$ be a number field with ring of integers $\mathcal{O}_K$, different ideal
$\mathfrak{d}_{K/\mathbb{Q}} \subseteq \mathcal{O}_K$, and discriminant $\Delta_K$. On the
compactified arithmetic curve $\overline{\mathrm{Spec}(\mathcal{O}_K)}$, the *canonical Arakelov
divisor* $K_{\mathrm{Ar}} := (\mathrm{div}(\mathfrak{d}_{K/\mathbb{Q}}), 0)$ represents the
dualizing invertible fractional ideal $\mathfrak{d}_{K/\mathbb{Q}}^{-1}$ equipped with trivial
archimedean weights, and the *arithmetic genus* is
$g_K := \frac{1}{2}\log \lvert \Delta_K \rvert \ge 0$.

Following van der Geer and Schoof, for each Arakelov divisor $D \in \mathrm{Div}_{\mathrm{Ar}}(K)$
we attach the global Euclidean norm squared
$\lVert f \rVert_D^2 = \sum_{w \in \Sigma_\infty(K)} n_w \lVert f \rVert_{D, w}^2$, the convergent
*Arakelov theta count*
$k^0(D) = \sum_{f \in \mathcal{O}_K(D)} \exp(-\pi \lVert f \rVert_D^2) > 1$, and the *arithmetic
cohomology invariants* $h^0_{\mathrm{Ar}}(D) = \log k^0(D)$ and
$h^1_{\mathrm{Ar}}(D) = h^0_{\mathrm{Ar}}(K_{\mathrm{Ar}} - D)$, and descend them along
$\mathrm{Div}_{\mathrm{Ar}}(K) \twoheadrightarrow \widehat{\mathrm{Pic}}(\mathcal{O}_K)$ to
`NumberField.ArakelovClassGroup K`.

Bridging `thetaCount` to `TauCeti.LFunctions.latticeTheta` over Minkowski's ideal lattice
$\sigma(\mathcal{O}_K(D))$, we deduce from Poisson–theta inversion (`latticeTheta_inv`) and
Euclidean-to-trace duality (`mixedDual_idealLattice`, `latticeTheta_map_traceToEuclidean`) both the
theta functional equation
\[
  k^0(D) = \frac{\exp(\widehat{\deg}(D))}{\sqrt{\lvert \Delta_K \rvert}} \, k^0(K_{\mathrm{Ar}} - D)
\]
and the arithmetic Riemann–Roch theorem
\[
  h^0_{\mathrm{Ar}}(D) - h^1_{\mathrm{Ar}}(D)
  = \widehat{\deg}(D) - \frac{1}{2}\log \lvert \Delta_K \rvert
  = \widehat{\deg}(D) - g_K
\]
both on `NumberField.ArakelovDivisor K` and on `NumberField.ArakelovClassGroup K`.

## Main declarations

- `NumberField.arakelovGenus`, `NumberField.arakelovGenus_nonneg`,
  `NumberField.arakelovGenus_rat`, `NumberField.arakelovGenus_pos_of_one_lt_finrank`: arithmetic
  genus $g_K = \frac{1}{2}\log \lvert \Delta_K \rvert$ of $\overline{\mathrm{Spec}(\mathcal{O}_K)}$.
- `NumberField.ArakelovDivisor.canonicalDivisor`,
  `NumberField.ArakelovDivisor.coe_fractionalIdeal_canonicalDivisor`,
  `NumberField.ArakelovDivisor.coe_fractionalIdeal_canonicalDivisor_sub`,
  `NumberField.ArakelovDivisor.mem_fractionalIdeal_canonicalDivisor_sub_iff`,
  `NumberField.ArakelovDivisor.isEffective_canonicalDivisor`,
  `NumberField.ArakelovDivisor.degree_canonicalDivisor`,
  `NumberField.ArakelovDivisor.degree_canonicalDivisor_eq_two_mul_arakelovGenus`: canonical
  Arakelov divisor $K_{\mathrm{Ar}}$, $\mathbb{Z}$-linear trace duality
  $\mathcal{O}_K(K_{\mathrm{Ar}} - D) = \mathcal{O}_K(D)^\vee$, effectivity, and canonical degree
  $\widehat{\deg}(K_{\mathrm{Ar}}) = \log \lvert \Delta_K \rvert = 2 g_K$.
- `NumberField.ArakelovDivisor.globalNormSq`,
  `NumberField.ArakelovDivisor.summable_exp_neg_pi_globalNormSq`,
  `NumberField.ArakelovDivisor.thetaCount`,
  `NumberField.ArakelovDivisor.ofReal_thetaCount_eq_latticeTheta`,
  `NumberField.ArakelovDivisor.h0`, `NumberField.ArakelovDivisor.h1`: global Euclidean norm
  squared, unconditional Gaussian summability on $\mathcal{O}_K(D)$, Arakelov theta count $k^0(D)$,
  bridge to `TauCeti.LFunctions.latticeTheta`, and arithmetic cohomology invariants
  $h^0_{\mathrm{Ar}}(D), h^1_{\mathrm{Ar}}(D)$.
- `NumberField.ArakelovDivisor.one_lt_thetaCount`,
  `NumberField.ArakelovDivisor.h0_pos`, `NumberField.ArakelovDivisor.h1_pos`,
  `NumberField.ArakelovDivisor.thetaCount_mono`, `NumberField.ArakelovDivisor.h0_mono`,
  `NumberField.ArakelovDivisor.h1_anti`,
  `NumberField.ArakelovDivisor.thetaCount_add_principalDivisor`,
  `NumberField.ArakelovDivisor.h0_add_principalDivisor`,
  `NumberField.ArakelovDivisor.h1_add_principalDivisor`,
  `NumberField.ArakelovDivisor.exp_neg_pi_finrank_mul_natCard_globalSections_le_thetaCount`,
  `NumberField.ArakelovDivisor.log_natCard_globalSections_sub_pi_finrank_le_h0`: positivity,
  monotonicity, principal-divisor invariance, class-group descent criteria, and discrete global
  section bounds.
- `NumberField.ArakelovDivisor.thetaCount_eq_exp_degree_div_sqrt_discr_mul`,
  `NumberField.ArakelovDivisor.h0_sub_h1_eq_degree_sub_half_log_discr`,
  `NumberField.ArakelovDivisor.h0_sub_h1`: Poisson–theta functional equation and the arithmetic
  Riemann–Roch theorem on `ArakelovDivisor K`.
- `NumberField.ArakelovClassGroup.canonicalClass`,
  `NumberField.ArakelovClassGroup.thetaCount`, `NumberField.ArakelovClassGroup.h0`,
  `NumberField.ArakelovClassGroup.h1`,
  `NumberField.ArakelovClassGroup.thetaCount_eq_exp_degree_div_sqrt_discr_mul`,
  `NumberField.ArakelovClassGroup.h0_sub_h1_eq_degree_sub_half_log_discr`,
  `NumberField.ArakelovClassGroup.h0_sub_h1`: descended canonical class and van der Geer–Schoof
  theta invariants on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$, together with Poisson–theta
  transformation and arithmetic Riemann–Roch on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$.
-/

@[expose] public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace NumberField

section ArakelovGenus

variable (K : Type*) [Field K] [NumberField K]

/-- The arithmetic genus $g_K := \frac{1}{2}\log \lvert \Delta_K \rvert$ of the compactified
arithmetic curve $\overline{\mathrm{Spec}(\mathcal{O}_K)}$ associated to a number field $K$. -/
noncomputable def arakelovGenus : ℝ :=
  (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|

/-- Definitional unfolding of `arakelovGenus K` as $\frac{1}{2}\log \lvert \Delta_K \rvert$. -/
lemma arakelovGenus_def :
    arakelovGenus K = (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := rfl

private lemma one_le_abs_discr_real :
    (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)

private lemma abs_discr_real_pos :
    0 < |(NumberField.discr K : ℝ)| :=
  zero_lt_one.trans_le (one_le_abs_discr_real K)

/-- The arithmetic genus $g_K = \frac{1}{2}\log \lvert \Delta_K \rvert$ of any number field $K$ is
nonnegative. -/
theorem arakelovGenus_nonneg : 0 ≤ arakelovGenus K :=
  mul_nonneg (by norm_num) (Real.log_nonneg (one_le_abs_discr_real K))

end ArakelovGenus

section ArakelovGenusSpecializations

/-- The arithmetic genus of $\overline{\mathrm{Spec}(\mathbb{Z})}$ over $\mathbb{Q}$ is zero. -/
@[simp, grind =] theorem arakelovGenus_rat : arakelovGenus ℚ = 0 := by
  simp [arakelovGenus]

/-- By Hermite–Minkowski's discriminant bound, every number field $K$ with $[K : \mathbb{Q}] > 1$
has strictly positive arithmetic genus $g_K > 0$. -/
theorem arakelovGenus_pos_of_one_lt_finrank {K : Type*} [Field K] [NumberField K]
    (h : 1 < Module.finrank ℚ K) : 0 < arakelovGenus K := by
  rw [arakelovGenus_def]
  have hgt : (1 : ℝ) < |(NumberField.discr K : ℝ)| := by
    have h2 : (2 : ℝ) < |(NumberField.discr K : ℝ)| := by
      exact_mod_cast NumberField.abs_discr_gt_two h
    linarith
  exact mul_pos (by norm_num) (Real.log_pos hgt)

end ArakelovGenusSpecializations

namespace ArakelovDivisor

section CanonicalDivisorDef

variable (K : Type*) [Field K] [NumberField K]

private lemma differentIdeal_ne_zero_ideal :
    differentIdeal ℤ (𝓞 K) ≠ 0 := by
  intro h
  have h0 : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by simp [h]
  exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K) ▸ h0)

/-- The canonical Arakelov divisor $K_{\mathrm{Ar}} := (\mathrm{div}(\mathfrak{d}_{K/\mathbb{Q}}),
0) \in \mathrm{Div}_{\mathrm{Ar}}(K)$ of a number field $K$, whose finite multiplicity at each
prime $\mathfrak{p}$ equals $\mathrm{ord}_{\mathfrak{p}}(\mathfrak{d}_{K/\mathbb{Q}})$ and whose
archimedean weight vanishes identically. -/
noncomputable def canonicalDivisor : ArakelovDivisor K :=
  -ofFractionalIdeal (Units.mk0 (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K) ▸
      inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)))

/-- Definitional unfolding of `canonicalDivisor K` from the different ideal
$\mathfrak{d}_{K/\mathbb{Q}}$. -/
lemma canonicalDivisor_def :
    canonicalDivisor K =
      -ofFractionalIdeal (Units.mk0 (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
        (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K) ▸
          inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero))) := rfl

end CanonicalDivisorDef

section CanonicalDivisorProperties

variable {K : Type*} [Field K] [NumberField K]

/-- The finite part of `canonicalDivisor K` at a nonzero prime $\mathfrak{p}$ equals
$\mathrm{ord}_{\mathfrak{p}}(\mathfrak{d}_{K/\mathbb{Q}})$. -/
@[simp, grind =] lemma canonicalDivisor_finPart_apply (p : HeightOneSpectrum (𝓞 K)) :
    (canonicalDivisor K).finPart p =
      FractionalIdeal.count K p (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
  simp [canonicalDivisor]

/-- The archimedean part of `canonicalDivisor K` vanishes identically. -/
@[simp, grind =] lemma canonicalDivisor_infPart :
    (canonicalDivisor K).infPart = 0 := by
  simp [canonicalDivisor]

/-- The invertible fractional ideal $\mathcal{O}_K(K_{\mathrm{Ar}})$ of the canonical Arakelov
divisor is the inverse different $\mathfrak{d}_{K/\mathbb{Q}}^{-1}$. -/
@[simp, grind =] theorem coe_fractionalIdeal_canonicalDivisor :
    ((canonicalDivisor K).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  rw [canonicalDivisor_def, fractionalIdeal_neg, fractionalIdeal_ofFractionalIdeal,
    Units.val_inv_eq_inv_val, Units.val_mk0]

/-- Factorization $\mathcal{O}_K(K_{\mathrm{Ar}} - D) = \mathfrak{d}_{K/\mathbb{Q}}^{-1}
\mathcal{O}_K(D)^{-1}$ of the residual invertible fractional ideal. -/
theorem coe_fractionalIdeal_canonicalDivisor_sub_eq_inv_mul_inv (D : ArakelovDivisor K) :
    ((canonicalDivisor K - D).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
        (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  rw [fractionalIdeal_sub, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    coe_fractionalIdeal_canonicalDivisor]

/-- Trace duality for the canonical Arakelov divisor: for every
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$, $\mathcal{O}_K(K_{\mathrm{Ar}} - D)$ coincides with the
$\mathbb{Z}$-linear trace dual
`FractionalIdeal.dual ℤ ℚ` of $\mathcal{O}_K(D)$. -/
theorem coe_fractionalIdeal_canonicalDivisor_sub (D : ArakelovDivisor K) :
    ((canonicalDivisor K - D).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [coe_fractionalIdeal_canonicalDivisor_sub_eq_inv_mul_inv, coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
    inv_inv, ← FractionalIdeal.dual_eq_mul_inv]

/-- Explicit $\mathbb{Z}$-trace membership characterization of $\mathcal{O}_K(K_{\mathrm{Ar}} - D)$:
an element $y \in K$ belongs to $\mathcal{O}_K(K_{\mathrm{Ar}} - D)$ if and only if
$\mathrm{Tr}_{K/\mathbb{Q}}(x y) \in \mathbb{Z}$ for every $x \in \mathcal{O}_K(D)$. -/
theorem mem_fractionalIdeal_canonicalDivisor_sub_iff (D : ArakelovDivisor K) (y : K) :
    y ∈ ((canonicalDivisor K - D).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∀ x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K),
        ∃ n : ℤ, Algebra.trace ℚ K (x * y) = n := by
  rw [coe_fractionalIdeal_canonicalDivisor_sub,
    FractionalIdeal.mem_dual (Units.ne_zero D.fractionalIdeal)]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Algebra.traceForm_apply, mul_comm y x, RingHom.mem_range]
  exact exists_congr fun n ↦ by rw [eq_intCast, eq_comm]

/-- The canonical Arakelov divisor $K_{\mathrm{Ar}}$ is effective ($0 \le K_{\mathrm{Ar}}$), as the
different ideal $\mathfrak{d}_{K/\mathbb{Q}} \subseteq \mathcal{O}_K$ is an integral ideal. -/
theorem isEffective_canonicalDivisor : (canonicalDivisor K).IsEffective := by
  rw [isEffective_iff]
  refine ⟨fun p ↦ ?_, fun _ ↦ by simp⟩
  rw [canonicalDivisor_finPart_apply,
    FractionalIdeal.count_coeIdeal K p (differentIdeal_ne_zero_ideal K)]
  exact Nat.cast_nonneg _

/-- Order form $0 \le K_{\mathrm{Ar}}$ of the effectivity of the canonical Arakelov divisor. -/
theorem canonicalDivisor_nonneg : (0 : ArakelovDivisor K) ≤ canonicalDivisor K :=
  (isEffective_iff_nonneg (canonicalDivisor K)).mp isEffective_canonicalDivisor

/-- The Arakelov degree of the canonical divisor equals $\log \lvert \Delta_K \rvert$. -/
@[simp, grind =] theorem degree_canonicalDivisor :
    (canonicalDivisor K).degree = Real.log |(NumberField.discr K : ℝ)| := by
  have hmul := absNorm_fractionalIdeal_mul_norm (canonicalDivisor K)
  rw [canonicalDivisor_infPart, norm_def] at hmul
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.exp_zero] at hmul
  have habs : (FractionalIdeal.absNorm
      ((canonicalDivisor K).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      |(NumberField.discr K : ℝ)|⁻¹ := by
    rw [coe_fractionalIdeal_canonicalDivisor, map_inv₀, FractionalIdeal.coeIdeal_absNorm,
      NumberField.absNorm_differentIdeal K (𝓞 K), Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_natAbs, Int.cast_abs]
  rw [habs] at hmul
  have hexp : |(NumberField.discr K : ℝ)| = Real.exp (canonicalDivisor K).degree :=
    (inv_mul_eq_one₀ (abs_discr_real_pos K).ne').mp hmul
  rw [hexp, Real.log_exp]

/-- Canonical degree in terms of the arithmetic genus:
$\widehat{\deg}(K_{\mathrm{Ar}}) = 2 g_K$. -/
theorem degree_canonicalDivisor_eq_two_mul_arakelovGenus :
    (canonicalDivisor K).degree = 2 * arakelovGenus K := by
  rw [degree_canonicalDivisor, arakelovGenus_def]; ring

end CanonicalDivisorProperties

section CanonicalDivisorRat

/-- Over $\mathbb{Q}$, the canonical Arakelov divisor vanishes identically. -/
@[simp, grind =] theorem canonicalDivisor_rat : canonicalDivisor ℚ = 0 :=
  eq_zero_of_isEffective_of_degree_eq_zero canonicalDivisor_nonneg
    (by simp [degree_canonicalDivisor])

end CanonicalDivisorRat

section ThetaDefinitions

variable {K : Type*} [Field K] [NumberField K]

/-- The global squared Euclidean norm
$\lVert f \rVert_D^2 := \sum_{w \in \Sigma_\infty(K)} n_w \lVert f \rVert_{D, w}^2$ associated to
an Arakelov divisor $D$ at an element $f \in K$. -/
noncomputable def globalNormSq (D : ArakelovDivisor K) (f : K) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * D.archNormAt w f ^ 2

/-- Definitional unfolding of `D.globalNormSq f` as
$\sum_{w \in \Sigma_\infty(K)} n_w \lVert f \rVert_{D, w}^2$. -/
lemma globalNormSq_def (D : ArakelovDivisor K) (f : K) :
    D.globalNormSq f = ∑ w : InfinitePlace K, (w.mult : ℝ) * D.archNormAt w f ^ 2 := rfl

/-- Explicit exponential expansion $\lVert f \rVert_D^2 = \sum_w n_w \exp(-2 D_\infty(w))
\lvert f \rvert_w^2$ of the global squared Euclidean norm. -/
theorem globalNormSq_eq_sum_exp (D : ArakelovDivisor K) (f : K) :
    D.globalNormSq f =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.exp (-2 * D.infPart w) * w f ^ 2 := by
  rw [globalNormSq_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [archNormAt_def, mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The global squared Euclidean norm of $0$ vanishes: $\lVert 0 \rVert_D^2 = 0$. -/
@[simp, grind =] lemma globalNormSq_zero (D : ArakelovDivisor K) : D.globalNormSq 0 = 0 := by
  simp [globalNormSq_def]

/-- Negation invariance of the global squared Euclidean norm:
$\lVert -f \rVert_D^2 = \lVert f \rVert_D^2$. -/
@[simp, grind =] lemma globalNormSq_neg (D : ArakelovDivisor K) (f : K) :
    D.globalNormSq (-f) = D.globalNormSq f := by
  rw [globalNormSq_eq_sum_exp, globalNormSq_eq_sum_exp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw : w (-f) = w f := by rw [← InfinitePlace.norm_embedding_eq, map_neg, _root_.norm_neg,
    InfinitePlace.norm_embedding_eq]
  rw [hw]

/-- The global squared Euclidean norm $\lVert f \rVert_D^2$ is nonnegative for every $f \in K$. -/
theorem globalNormSq_nonneg (D : ArakelovDivisor K) (f : K) : 0 ≤ D.globalNormSq f :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg w.mult) (sq_nonneg _)

/-- The global squared Euclidean norm $\lVert f \rVert_D^2$ is strictly positive for every nonzero
$f \in K$. -/
theorem globalNormSq_pos_of_ne_zero (D : ArakelovDivisor K) {f : K} (hf : f ≠ 0) :
    0 < D.globalNormSq f := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw₀ : 0 < (w₀.mult : ℝ) * D.archNormAt w₀ f ^ 2 := by
    rw [archNormAt_def]
    exact mul_pos (Nat.cast_pos.mpr mult_pos)
      (sq_pos_of_pos (mul_pos (InfinitePlace.pos_iff.mpr hf) (Real.exp_pos _)))
  exact hw₀.trans_le (Finset.single_le_sum
    (f := fun w : InfinitePlace K ↦ (w.mult : ℝ) * D.archNormAt w f ^ 2)
    (fun w _ ↦ mul_nonneg (Nat.cast_nonneg w.mult) (sq_nonneg _)) (Finset.mem_univ w₀))

/-- The global squared Euclidean norm $\lVert f \rVert_D^2$ vanishes if and only if $f = 0$. -/
@[simp, grind =] theorem globalNormSq_eq_zero_iff (D : ArakelovDivisor K) (f : K) :
    D.globalNormSq f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ (globalNormSq_pos_of_ne_zero D hf).ne' h,
    fun hf ↦ hf ▸ globalNormSq_zero D⟩

/-- Antitonicity of the global squared Euclidean norm: $D \le E \implies \lVert f \rVert_E^2 \le
\lVert f \rVert_D^2$. -/
theorem globalNormSq_anti {D E : ArakelovDivisor K} (h : D ≤ E) (f : K) :
    E.globalNormSq f ≤ D.globalNormSq f := by
  rw [globalNormSq_eq_sum_exp, globalNormSq_eq_sum_exp]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hw := (le_def.mp h).2 w
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))
    (sq_nonneg _)

/-- Canonical bijection between the invertible fractional ideal $\mathcal{O}_K(I)$ and its Minkowski
lattice $\sigma(\mathcal{O}_K(I)) \subseteq K_{\mathbb{R}}$. -/
private noncomputable def fractionalIdealEquivIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)} ≃ idealLattice K I where
  toFun f := ⟨mixedEmbedding K f.1, (mem_idealLattice K I).mpr ⟨f.1, f.2, rfl⟩⟩
  invFun x :=
    ⟨Classical.choose ((mem_idealLattice K I).mp x.2),
      (Classical.choose_spec ((mem_idealLattice K I).mp x.2)).1⟩
  left_inv f := Subtype.ext <| mixedEmbedding_injective K <| by
    have hmem : mixedEmbedding K f.1 ∈ idealLattice K I :=
      (mem_idealLattice K I).mpr ⟨f.1, f.2, rfl⟩
    exact (Classical.choose_spec ((mem_idealLattice K I).mp hmem)).2
  right_inv x := Subtype.ext
    (Classical.choose_spec ((mem_idealLattice K I).mp x.2)).2

private lemma archGaussian_thetaParam_apply (D : ArakelovDivisor K) (f : K) :
    TauCeti.LFunctions.archGaussian
        (fun w : InfinitePlace K ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w))
        (mixedEmbedding K f) =
      ((Real.exp (-Real.pi * D.globalNormSq f) : ℝ) : ℂ) := by
  rw [TauCeti.LFunctions.archGaussian_apply, globalNormSq_eq_sum_exp]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ by rw [normAtPlace_apply]

private lemma thetaParam_pos (D : ArakelovDivisor K) (w : InfinitePlace K) :
    0 < (w.mult : ℝ) * Real.exp (-2 * D.infPart w) :=
  mul_pos (Nat.cast_pos.mpr mult_pos) (Real.exp_pos _)

/-- Unconditional summability of the Gaussian series
$f \mapsto \exp(-\pi \lVert f \rVert_D^2)$ over the fractional ideal $\mathcal{O}_K(D)$. -/
theorem summable_exp_neg_pi_globalNormSq (D : ArakelovDivisor K) :
    Summable fun f : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) ↦
      Real.exp (-Real.pi * D.globalNormSq (f : K)) := by
  rw [← Complex.summable_ofReal]
  have hsum := (fractionalIdealEquivIdealLattice D.fractionalIdeal).summable_iff.mpr
    (TauCeti.LFunctions.summable_archGaussian (idealLattice K D.fractionalIdeal)
      (fun w ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w)) (thetaParam_pos D))
  exact hsum.congr fun f ↦ archGaussian_thetaParam_apply D f.1

/-- The Arakelov theta count $k^0(D) := \sum_{f \in \mathcal{O}_K(D)}
\exp(-\pi \lVert f \rVert_D^2)$ of an Arakelov divisor $D$. -/
noncomputable def thetaCount (D : ArakelovDivisor K) : ℝ :=
  ∑' f : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K),
    Real.exp (-Real.pi * D.globalNormSq (f : K))

/-- Definitional unfolding of `D.thetaCount` as the Gaussian series over $\mathcal{O}_K(D)$. -/
lemma thetaCount_def (D : ArakelovDivisor K) :
    D.thetaCount =
      ∑' f : (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K),
        Real.exp (-Real.pi * D.globalNormSq (f : K)) := rfl

/-- Identification of `(D.thetaCount : ℂ)` with `TauCeti.LFunctions.latticeTheta` evaluated on the
Minkowski ideal lattice $\sigma(\mathcal{O}_K(D))$ at the placewise Gaussian parameter
$w \mapsto n_w \exp(-2 D_\infty(w))$. -/
theorem ofReal_thetaCount_eq_latticeTheta (D : ArakelovDivisor K) :
    (D.thetaCount : ℂ) =
      TauCeti.LFunctions.latticeTheta (idealLattice K D.fractionalIdeal)
        (fun w ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w)) := by
  rw [thetaCount_def, Complex.ofReal_tsum, TauCeti.LFunctions.latticeTheta_def,
    ← (fractionalIdealEquivIdealLattice D.fractionalIdeal).tsum_eq]
  exact tsum_congr fun f ↦ (archGaussian_thetaParam_apply D f.1).symm

/-- Real-part form of the bridge between `thetaCount` and `TauCeti.LFunctions.latticeTheta`. -/
theorem thetaCount_eq_re_latticeTheta (D : ArakelovDivisor K) :
    D.thetaCount =
      (TauCeti.LFunctions.latticeTheta (idealLattice K D.fractionalIdeal)
        (fun w ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w))).re := by
  rw [← ofReal_thetaCount_eq_latticeTheta, Complex.ofReal_re]

/-- Van der Geer and Schoof's zeroth arithmetic cohomology invariant
$h^0_{\mathrm{Ar}}(D) := \log k^0(D)$. -/
noncomputable def h0 (D : ArakelovDivisor K) : ℝ :=
  Real.log D.thetaCount

/-- Definitional unfolding of `D.h0` as $\log k^0(D)$. -/
lemma h0_def (D : ArakelovDivisor K) : D.h0 = Real.log D.thetaCount := rfl

/-- Van der Geer and Schoof's first arithmetic cohomology invariant
$h^1_{\mathrm{Ar}}(D) := h^0_{\mathrm{Ar}}(K_{\mathrm{Ar}} - D)$. -/
noncomputable def h1 (D : ArakelovDivisor K) : ℝ :=
  (canonicalDivisor K - D).h0

/-- Definitional unfolding of `D.h1` as $h^0_{\mathrm{Ar}}(K_{\mathrm{Ar}} - D)$. -/
lemma h1_def (D : ArakelovDivisor K) : D.h1 = (canonicalDivisor K - D).h0 := rfl

/-- Serre-type duality involution for arithmetic cohomology:
$h^1_{\mathrm{Ar}}(K_{\mathrm{Ar}} - D) = h^0_{\mathrm{Ar}}(D)$. -/
@[simp, grind =] lemma h1_canonicalDivisor_sub (D : ArakelovDivisor K) :
    (canonicalDivisor K - D).h1 = D.h0 := by
  rw [h1_def, sub_sub_cancel]

end ThetaDefinitions

section MonotonicityInvarianceAndBounds

variable {K : Type*} [Field K] [NumberField K]

/-- Every Arakelov divisor $D$ satisfies $k^0(D) > 1$, since $0 \in \mathcal{O}_K(D)$ contributes
$1$ and $\mathcal{O}_K(D)$ contains a nonzero element contributing a strictly positive Gaussian
term. -/
theorem one_lt_thetaCount (D : ArakelovDivisor K) : 1 < D.thetaCount := by
  classical
  obtain ⟨a, ha0, ha_mem⟩ :=
    FractionalIdeal.exists_ne_zero_mem_isInteger (Units.ne_zero D.fractionalIdeal)
  have haK0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0
  let z₀ : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} :=
    ⟨0, (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K).zero_mem⟩
  let x₀ : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} :=
    ⟨algebraMap (𝓞 K) K a, ha_mem⟩
  have hx₀ : z₀ ≠ x₀ := fun h ↦ haK0 (congrArg Subtype.val h).symm
  have hle := (summable_exp_neg_pi_globalNormSq D).sum_le_tsum ({z₀, x₀} : Finset _)
    fun _ _ ↦ (Real.exp_pos _).le
  rw [Finset.sum_pair hx₀, show (z₀ : K) = 0 from rfl, globalNormSq_zero, mul_zero,
    Real.exp_zero, ← thetaCount_def] at hle
  linarith [Real.exp_pos (-Real.pi * D.globalNormSq (x₀ : K))]

/-- Positivity $k^0(D) > 0$ of the Arakelov theta count. -/
theorem thetaCount_pos (D : ArakelovDivisor K) : 0 < D.thetaCount :=
  zero_lt_one.trans (one_lt_thetaCount D)

/-- Strict positivity $h^0_{\mathrm{Ar}}(D) > 0$ of the zeroth arithmetic cohomology invariant. -/
theorem h0_pos (D : ArakelovDivisor K) : 0 < D.h0 :=
  Real.log_pos (one_lt_thetaCount D)

/-- Strict positivity $h^1_{\mathrm{Ar}}(D) > 0$ of the first arithmetic cohomology invariant. -/
theorem h1_pos (D : ArakelovDivisor K) : 0 < D.h1 :=
  h0_pos (canonicalDivisor K - D)

/-- Monotonicity of the Arakelov theta count: $D \le E \implies k^0(D) \le k^0(E)$. -/
theorem thetaCount_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    D.thetaCount ≤ E.thetaCount := by
  have hfin := fractionalIdeal_mono_of_finPart_le (le_def.mp h).1
  let ι : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} →
      {x : K // x ∈ (E.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} :=
    fun f ↦ ⟨f.1, hfin f.2⟩
  have hι : Function.Injective ι := fun _ _ heq ↦ Subtype.ext (congrArg (fun u ↦ u.1) heq)
  exact (summable_exp_neg_pi_globalNormSq D).tsum_le_tsum_of_inj ι hι
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun f ↦ Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonpos_left (globalNormSq_anti h (f : K)) (neg_nonpos.mpr Real.pi_pos.le))
    (summable_exp_neg_pi_globalNormSq E)

/-- Monotonicity of $h^0_{\mathrm{Ar}}$: $D \le E \implies h^0_{\mathrm{Ar}}(D) \le
h^0_{\mathrm{Ar}}(E)$. -/
theorem h0_mono {D E : ArakelovDivisor K} (h : D ≤ E) : D.h0 ≤ E.h0 :=
  Real.log_le_log (thetaCount_pos D) (thetaCount_mono h)

/-- Antitonicity of $h^1_{\mathrm{Ar}}$: $D \le E \implies h^1_{\mathrm{Ar}}(E) \le
h^1_{\mathrm{Ar}}(D)$. -/
theorem h1_anti {D E : ArakelovDivisor K} (h : D ≤ E) : E.h1 ≤ D.h1 :=
  h0_mono (sub_le_sub_left h (canonicalDivisor K))

/-- Placewise archimedean norm shift under a principal Arakelov divisor:
$\lVert f \rVert_{D + \widehat{\mathrm{div}}(g), w} = \lVert g f \rVert_{D, w}$. -/
@[simp, grind =] theorem archNormAt_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ)
    (w : InfinitePlace K) (f : K) :
    (D + principalDivisor g).archNormAt w f = D.archNormAt w ((g : K) * f) := by
  have hmul := archNormAt_add_mul D (principalDivisor g) w ((g : K) * f) ((g⁻¹ : Kˣ) : K)
  have hcancel : (g : K) * f * ((g⁻¹ : Kˣ) : K) = f := by
    rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hprin : (principalDivisor g).archNormAt w ((g⁻¹ : Kˣ) : K) = 1 := by
    rw [archNormAt_principalDivisor, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [hcancel, hprin, mul_one] at hmul
  exact hmul

/-- Global squared Euclidean norm shift under a principal Arakelov divisor:
$\lVert f \rVert_{D + \widehat{\mathrm{div}}(g)}^2 = \lVert g f \rVert_D^2$. -/
@[simp, grind =] theorem globalNormSq_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ)
    (f : K) :
    (D + principalDivisor g).globalNormSq f = D.globalNormSq ((g : K) * f) := by
  simp [globalNormSq_def]

private lemma inv_mul_mem_fractionalIdeal_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ)
    {x : K} (hx : x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    ((g⁻¹ : Kˣ) : K) * x ∈
      ((D + principalDivisor g).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [fractionalIdeal_add, Units.val_mul, coe_fractionalIdeal_principalDivisor, mul_comm]
  exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx

private lemma mul_mem_fractionalIdeal_of_mem_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ)
    {f : K} (hf : f ∈ ((D + principalDivisor g).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    (g : K) * f ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
  have hD : (D + principalDivisor g) + principalDivisor g⁻¹ = D := by
    rw [add_assoc, ← principalDivisor_mul, mul_inv_cancel, principalDivisor_one, add_zero]
  simpa [hD] using inv_mul_mem_fractionalIdeal_add_principalDivisor (D + principalDivisor g) g⁻¹ hf

private noncomputable def fractionalIdealAddPrincipalEquiv (D : ArakelovDivisor K) (g : Kˣ) :
    {x : K // x ∈ ((D + principalDivisor g).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} ≃
      {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} where
  toFun f := ⟨(g : K) * f.1, mul_mem_fractionalIdeal_of_mem_add_principalDivisor D g f.2⟩
  invFun x := ⟨((g⁻¹ : Kˣ) : K) * x.1, inv_mul_mem_fractionalIdeal_add_principalDivisor D g x.2⟩
  left_inv f := Subtype.ext <| by
    change ((g⁻¹ : Kˣ) : K) * ((g : K) * f.1) = f.1
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := Subtype.ext <| by
    change (g : K) * (((g⁻¹ : Kˣ) : K) * x.1) = x.1
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Invariance of the Arakelov theta count under principal Arakelov divisors:
$k^0(D + \widehat{\mathrm{div}}(g)) = k^0(D)$. -/
@[simp, grind =] theorem thetaCount_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).thetaCount = D.thetaCount := by
  rw [thetaCount_def, thetaCount_def, ← (fractionalIdealAddPrincipalEquiv D g).tsum_eq]
  exact tsum_congr fun f ↦ by simp [fractionalIdealAddPrincipalEquiv]

/-- Invariance of $h^0_{\mathrm{Ar}}$ under principal Arakelov divisors:
$h^0_{\mathrm{Ar}}(D + \widehat{\mathrm{div}}(g)) = h^0_{\mathrm{Ar}}(D)$. -/
@[simp, grind =] theorem h0_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).h0 = D.h0 := by
  rw [h0_def, h0_def, thetaCount_add_principalDivisor]

/-- Invariance of $h^1_{\mathrm{Ar}}$ under principal Arakelov divisors:
$h^1_{\mathrm{Ar}}(D + \widehat{\mathrm{div}}(g)) = h^1_{\mathrm{Ar}}(D)$. -/
@[simp, grind =] theorem h1_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).h1 = D.h1 := by
  have hsub : canonicalDivisor K - (D + principalDivisor g) =
      (canonicalDivisor K - D) + principalDivisor g⁻¹ := by
    rw [principalDivisor_inv, sub_add_eq_sub_sub, sub_eq_add_neg]
  rw [h1_def, h1_def, hsub, h0_add_principalDivisor]

/-- Invariance of the Arakelov theta count under subtracting a principal Arakelov divisor:
$k^0(D - \widehat{\mathrm{div}}(g)) = k^0(D)$. -/
@[simp, grind =] theorem thetaCount_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).thetaCount = D.thetaCount := by
  rw [sub_eq_add_neg, ← principalDivisor_inv, thetaCount_add_principalDivisor]

/-- Invariance of $h^0_{\mathrm{Ar}}$ under subtracting a principal Arakelov divisor:
$h^0_{\mathrm{Ar}}(D - \widehat{\mathrm{div}}(g)) = h^0_{\mathrm{Ar}}(D)$. -/
@[simp, grind =] theorem h0_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).h0 = D.h0 := by
  rw [sub_eq_add_neg, ← principalDivisor_inv, h0_add_principalDivisor]

/-- Invariance of $h^1_{\mathrm{Ar}}$ under subtracting a principal Arakelov divisor:
$h^1_{\mathrm{Ar}}(D - \widehat{\mathrm{div}}(g)) = h^1_{\mathrm{Ar}}(D)$. -/
@[simp, grind =] theorem h1_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).h1 = D.h1 := by
  rw [sub_eq_add_neg, ← principalDivisor_inv, h1_add_principalDivisor]

/-- Class-group descent criterion for `thetaCount`: linearly equivalent Arakelov divisors have equal
theta counts. -/
theorem thetaCount_eq_of_sub_mem_range {D E : ArakelovDivisor K}
    (h : D - E ∈ (principalDivisorAddHom (K := K)).range) :
    D.thetaCount = E.thetaCount := by
  rcases h with ⟨u, hu⟩
  have hDE : D = E + principalDivisor (Additive.toMul u) :=
    eq_add_of_sub_eq' (hu.symm.trans (principalDivisorAddHom_apply u))
  rw [hDE, thetaCount_add_principalDivisor]

/-- Class-group descent criterion for $h^0_{\mathrm{Ar}}$: linearly equivalent Arakelov divisors
have equal $h^0_{\mathrm{Ar}}$. -/
theorem h0_eq_of_sub_mem_range {D E : ArakelovDivisor K}
    (h : D - E ∈ (principalDivisorAddHom (K := K)).range) :
    D.h0 = E.h0 := by
  rw [h0_def, h0_def, thetaCount_eq_of_sub_mem_range h]

/-- Class-group descent criterion for $h^1_{\mathrm{Ar}}$: linearly equivalent Arakelov divisors
have equal $h^1_{\mathrm{Ar}}$. -/
theorem h1_eq_of_sub_mem_range {D E : ArakelovDivisor K}
    (h : D - E ∈ (principalDivisorAddHom (K := K)).range) :
    D.h1 = E.h1 := by
  rcases h with ⟨u, hu⟩
  have hDE : D = E + principalDivisor (Additive.toMul u) :=
    eq_add_of_sub_eq' (hu.symm.trans (principalDivisorAddHom_apply u))
  rw [hDE, h1_add_principalDivisor]

/-- Agreement of `Nat.card D.globalSections` with the finite-set cardinality of
`D.finite_globalSections.toFinset`. -/
theorem natCard_globalSections_eq_card_toFinset (D : ArakelovDivisor K) :
    Nat.card D.globalSections = D.finite_globalSections.toFinset.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card D.globalSections D.finite_globalSections]

/-- Every Arakelov divisor has at least one global section ($0 \in H^0_{\mathrm{Ar}}(D)$), so
$\lvert H^0_{\mathrm{Ar}}(D) \rvert \ge 1$. -/
theorem one_le_natCard_globalSections (D : ArakelovDivisor K) :
    1 ≤ Nat.card D.globalSections := by
  have : Finite D.globalSections := D.finite_globalSections.to_subtype
  have : Nonempty D.globalSections := ⟨⟨0, D.zero_mem_globalSections⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

/-- Every global section $f \in H^0_{\mathrm{Ar}}(D)$ has global squared Euclidean norm bounded
above by the field degree $[K : \mathbb{Q}]$. -/
theorem globalNormSq_le_finrank_of_mem_globalSections {D : ArakelovDivisor K} {f : K}
    (hf : f ∈ D.globalSections) :
    D.globalNormSq f ≤ Module.finrank ℚ K := by
  have harch := (mem_globalSections.mp hf).2
  calc D.globalNormSq f
      = ∑ w : InfinitePlace K, (w.mult : ℝ) * D.archNormAt w f ^ 2 := rfl
    _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * 1 := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [archNormAt_nonneg D w f, harch w]
    _ = Module.finrank ℚ K := by
        simp [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

/-- Discrete global section upper bound (`Finset.card` form):
$\exp(-\pi [K : \mathbb{Q}]) \cdot \lvert H^0_{\mathrm{Ar}}(D) \rvert \le k^0(D)$. -/
theorem exp_neg_pi_finrank_mul_card_toFinset_globalSections_le_thetaCount
    (D : ArakelovDivisor K) :
    Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) *
        (D.finite_globalSections.toFinset.card : ℝ) ≤ D.thetaCount := by
  let ι : D.finite_globalSections.toFinset →
      {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} :=
    fun x ↦ ⟨x.1, (mem_globalSections.mp (D.finite_globalSections.mem_toFinset.mp x.2)).1⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.1) h)
  let S : Finset {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} :=
    D.finite_globalSections.toFinset.attach.map ⟨ι, hι⟩
  have hcard : S.card = D.finite_globalSections.toFinset.card := by
    simp [S]
  calc Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) *
        (D.finite_globalSections.toFinset.card : ℝ)
      = ∑ _ ∈ S, Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, Real.exp (-Real.pi * D.globalNormSq (x : K)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
          have hy : y.1 ∈ D.globalSections := D.finite_globalSections.mem_toFinset.mp y.2
          exact Real.exp_le_exp.mpr <|
            mul_le_mul_of_nonpos_left (globalNormSq_le_finrank_of_mem_globalSections hy)
              (neg_nonpos.mpr Real.pi_pos.le)
    _ ≤ D.thetaCount :=
          (summable_exp_neg_pi_globalNormSq D).sum_le_tsum S fun _ _ ↦ (Real.exp_pos _).le

/-- Discrete global section upper bound (`Nat.card` form):
$\exp(-\pi [K : \mathbb{Q}]) \cdot \lvert H^0_{\mathrm{Ar}}(D) \rvert \le k^0(D)$. -/
theorem exp_neg_pi_finrank_mul_natCard_globalSections_le_thetaCount (D : ArakelovDivisor K) :
    Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) * (Nat.card D.globalSections : ℝ) ≤
      D.thetaCount := by
  rw [natCard_globalSections_eq_card_toFinset]
  exact exp_neg_pi_finrank_mul_card_toFinset_globalSections_le_thetaCount D

/-- Logarithmic discrete global section upper bound (`Nat.card` form):
$\log \lvert H^0_{\mathrm{Ar}}(D) \rvert - \pi [K : \mathbb{Q}] \le h^0_{\mathrm{Ar}}(D)$. -/
theorem log_natCard_globalSections_sub_pi_finrank_le_h0 (D : ArakelovDivisor K) :
    Real.log (Nat.card D.globalSections : ℝ) - Real.pi * (Module.finrank ℚ K : ℝ) ≤ D.h0 := by
  have hcard_pos : (0 : ℝ) < (Nat.card D.globalSections : ℝ) := by
    exact_mod_cast one_le_natCard_globalSections D
  have hlog := Real.log_le_log
    (mul_pos (Real.exp_pos _) hcard_pos)
    (exp_neg_pi_finrank_mul_natCard_globalSections_le_thetaCount D)
  rw [Real.log_mul (Real.exp_pos _).ne' hcard_pos.ne', Real.log_exp, ← h0_def] at hlog
  linarith

/-- Logarithmic discrete global section upper bound (`Finset.card` form):
$\log \lvert H^0_{\mathrm{Ar}}(D) \rvert - \pi [K : \mathbb{Q}] \le h^0_{\mathrm{Ar}}(D)$. -/
theorem log_card_toFinset_globalSections_sub_pi_finrank_le_h0 (D : ArakelovDivisor K) :
    Real.log (D.finite_globalSections.toFinset.card : ℝ) - Real.pi * (Module.finrank ℚ K : ℝ) ≤
      D.h0 := by
  rw [← natCard_globalSections_eq_card_toFinset]
  exact log_natCard_globalSections_sub_pi_finrank_le_h0 D

end MonotonicityInvarianceAndBounds

section RiemannRoch

variable {K : Type*} [Field K] [NumberField K]

private lemma sqrt_archNorm_thetaParam (D : ArakelovDivisor K) :
    √(TauCeti.LFunctions.archNorm
      (fun w : InfinitePlace K ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w))) =
      (2 : ℝ) ^ nrComplexPlaces K *
        Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) := by
  classical
  have hsplit : (fun w : InfinitePlace K ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w)) =
      (fun w ↦ (w.mult : ℝ)) * (fun w ↦ Real.exp (-2 * D.infPart w)) := rfl
  have hmult : TauCeti.LFunctions.archNorm (fun w : InfinitePlace K ↦ (w.mult : ℝ)) =
      ((2 : ℝ) ^ nrComplexPlaces K) ^ 2 := by
    rw [TauCeti.LFunctions.archNorm_apply, InfinitePlace.prod_eq_prod_mul_prod]
    have h1 : (∏ w : {w : InfinitePlace K // IsReal w}, (w.1.mult : ℝ) ^ w.1.mult) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by rw [mult_isReal w]; norm_num
    have h2 : (∏ w : {w : InfinitePlace K // IsComplex w}, (w.1.mult : ℝ) ^ w.1.mult) =
        ((2 : ℝ) ^ nrComplexPlaces K) ^ 2 := by
      calc (∏ w : {w : InfinitePlace K // IsComplex w}, (w.1.mult : ℝ) ^ w.1.mult)
          = ∏ _ : {w : InfinitePlace K // IsComplex w}, (4 : ℝ) :=
            Finset.prod_congr rfl fun w _ ↦ by rw [mult_isComplex w]; norm_num
        _ = (4 : ℝ) ^ nrComplexPlaces K := by
            rw [Finset.prod_const, Finset.card_univ, nrComplexPlaces]
        _ = ((2 : ℝ) ^ nrComplexPlaces K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h1, h2, one_mul]
  have hexp : TauCeti.LFunctions.archNorm
      (fun w : InfinitePlace K ↦ Real.exp (-2 * D.infPart w)) =
      (Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w)) ^ 2 := by
    rw [TauCeti.LFunctions.archNorm_apply]
    have hprod : (∏ w : InfinitePlace K, Real.exp (-2 * D.infPart w) ^ w.mult) =
        ∏ w : InfinitePlace K, Real.exp ((w.mult : ℝ) * (-2 * D.infPart w)) :=
      Finset.prod_congr rfl fun w _ ↦ (Real.exp_nat_mul _ _).symm
    rw [hprod, ← Real.exp_sum, sq, ← Real.exp_add]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hsplit, map_mul, hmult, hexp, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (by positivity) (Real.exp_nonneg _))]

/-- **Poisson–Theta Functional Equation**: for every Arakelov divisor
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$,
\[
  k^0(D) =
    \frac{\exp(\widehat{\deg}(D))}{\sqrt{\lvert \Delta_K \rvert}} \, k^0(K_{\mathrm{Ar}} - D).
\] -/
theorem thetaCount_eq_exp_degree_div_sqrt_discr_mul (D : ArakelovDivisor K) :
    D.thetaCount =
      Real.exp D.degree / Real.sqrt |(NumberField.discr K : ℝ)| *
        (canonicalDivisor K - D).thetaCount := by
  classical
  let yD : realSpace K := fun w ↦ (w.mult : ℝ) * Real.exp (-2 * D.infPart w)
  have hparam : ((fun w : InfinitePlace K ↦ (w.mult : ℝ) ^ 2) * yD⁻¹) =
      fun w ↦ (w.mult : ℝ) * Real.exp (-2 * (canonicalDivisor K - D).infPart w) := by
    ext w
    have hm : (w.mult : ℝ) ≠ 0 := mult_coe_ne_zero
    simp only [yD, Pi.mul_apply, Pi.inv_apply, mul_inv, ← Real.exp_neg, neg_mul, neg_neg,
      sub_infPart, canonicalDivisor_infPart, Pi.sub_apply, Pi.zero_apply, zero_sub, mul_neg]
    field_simp
  have hdual : TauCeti.LFunctions.latticeTheta
      (TauCeti.NumberField.mixedEmbedding.mixedDual K (idealLattice K D.fractionalIdeal)) yD⁻¹ =
      ((canonicalDivisor K - D).thetaCount : ℂ) := by
    rw [TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice
        (coe_fractionalIdeal_canonicalDivisor_sub D),
      TauCeti.LFunctions.latticeTheta_map_traceToEuclidean, hparam,
      ← ofReal_thetaCount_eq_latticeTheta]
  have hpow : (2 : ℝ)⁻¹ ^ nrComplexPlaces K * (2 : ℝ) ^ nrComplexPlaces K = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
  have hideal : (FractionalIdeal.absNorm
        (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) =
      (Real.exp D.degree)⁻¹ := by
    have hmul := absNorm_fractionalIdeal_mul_norm D
    rw [norm_def] at hmul
    apply mul_right_cancel₀ (Real.exp_pos D.degree).ne'
    rw [inv_mul_cancel₀ (Real.exp_pos D.degree).ne']
    calc (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
            Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) * Real.exp D.degree
        = ((FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
            Real.exp D.degree) *
            Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) := by ring
      _ = Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) *
            Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) := by rw [hmul]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv := TauCeti.LFunctions.latticeTheta_inv (idealLattice K D.fractionalIdeal) yD
    (thetaParam_pos D)
  rw [NumberField.mixedEmbedding.covolume_idealLattice K D.fractionalIdeal,
    sqrt_archNorm_thetaParam D, hdual, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hinv
  have hprod : ((FractionalIdeal.absNorm
          (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ *
      ((2 : ℝ) ^ nrComplexPlaces K *
        Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w))⁻¹ =
      Real.exp D.degree / Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [← mul_inv]
    have hdenom : ((FractionalIdeal.absNorm
            (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|) *
        ((2 : ℝ) ^ nrComplexPlaces K *
          Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w)) =
        Real.sqrt |(NumberField.discr K : ℝ)| / Real.exp D.degree := by
      calc ((FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
              (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|) *
            ((2 : ℝ) ^ nrComplexPlaces K *
              Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w))
          = ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (2 : ℝ) ^ nrComplexPlaces K) *
              ((FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
                Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w)) *
              Real.sqrt |(NumberField.discr K : ℝ)| := by ring
        _ = Real.sqrt |(NumberField.discr K : ℝ)| / Real.exp D.degree := by
            rw [hpow, hideal, one_mul, div_eq_inv_mul]
    rw [hdenom, inv_div]
  rw [hprod, ← Complex.ofReal_mul] at hinv
  exact Complex.ofReal_injective ((ofReal_thetaCount_eq_latticeTheta D).trans hinv)

/-- **Arithmetic Riemann–Roch Theorem** (discriminant form): for every Arakelov divisor
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$,
\[
  h^0_{\mathrm{Ar}}(D) - h^1_{\mathrm{Ar}}(D)
  = \widehat{\deg}(D) - \frac{1}{2}\log \lvert \Delta_K \rvert.
\] -/
theorem h0_sub_h1_eq_degree_sub_half_log_discr (D : ArakelovDivisor K) :
    D.h0 - D.h1 = D.degree - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  have hΔ : 0 < |(NumberField.discr K : ℝ)| := abs_discr_real_pos K
  have hsqrt : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := Real.sqrt_pos.mpr hΔ
  have hratio : 0 < Real.exp D.degree / Real.sqrt |(NumberField.discr K : ℝ)| :=
    div_pos (Real.exp_pos D.degree) hsqrt
  have hlog := congrArg Real.log (thetaCount_eq_exp_degree_div_sqrt_discr_mul D)
  rw [← h0_def, Real.log_mul hratio.ne' (thetaCount_pos _).ne',
    Real.log_div (Real.exp_pos D.degree).ne' hsqrt.ne', Real.log_exp, Real.log_sqrt hΔ.le,
    ← h0_def, ← h1_def] at hlog
  linarith

/-- **Arithmetic Riemann–Roch Theorem** (genus form): for every Arakelov divisor
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$,
\[
  h^0_{\mathrm{Ar}}(D) - h^1_{\mathrm{Ar}}(D) = \widehat{\deg}(D) - g_K.
\] -/
theorem h0_sub_h1 (D : ArakelovDivisor K) :
    D.h0 - D.h1 = D.degree - arakelovGenus K := by
  rw [h0_sub_h1_eq_degree_sub_half_log_discr, arakelovGenus_def]

end RiemannRoch

end ArakelovDivisor

namespace ArakelovClassGroup

section CanonicalClassDef

variable (K : Type*) [Field K] [NumberField K]

/-- The canonical Arakelov class $[K_{\mathrm{Ar}}] \in \widehat{\mathrm{Pic}}(\mathcal{O}_K)$ of a
number field $K$. -/
noncomputable def canonicalClass : ArakelovClassGroup K :=
  mk (ArakelovDivisor.canonicalDivisor K)

/-- Definitional unfolding of `canonicalClass K` as the class of `canonicalDivisor K`. -/
lemma canonicalClass_def :
    canonicalClass K = mk (ArakelovDivisor.canonicalDivisor K) := rfl

/-- The Arakelov degree of the canonical class $[K_{\mathrm{Ar}}]$ equals
$\log \lvert \Delta_K \rvert$. -/
@[simp, grind =]
theorem degree_canonicalClass :
    degree (canonicalClass K) = Real.log |(NumberField.discr K : ℝ)| := by
  rw [canonicalClass_def, degree_mk, ArakelovDivisor.degree_canonicalDivisor]

/-- Canonical class degree in terms of the arithmetic genus:
$\widehat{\deg}([K_{\mathrm{Ar}}]) = 2 g_K$. -/
theorem degree_canonicalClass_eq_two_mul_arakelovGenus :
    degree (canonicalClass K) = 2 * arakelovGenus K := by
  rw [canonicalClass_def, degree_mk,
    ArakelovDivisor.degree_canonicalDivisor_eq_two_mul_arakelovGenus]

/-- Over $\mathbb{Q}$, the canonical Arakelov class vanishes in
$\widehat{\mathrm{Pic}}(\mathbb{Z})$. -/
@[simp, grind =]
theorem canonicalClass_rat : canonicalClass ℚ = 0 := by
  rw [canonicalClass_def, ArakelovDivisor.canonicalDivisor_rat, map_zero]

end CanonicalClassDef

section ClassGroupThetaDescent

variable {K : Type*} [Field K] [NumberField K]

/-- The Arakelov theta count $k^0([D])$ descended to $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def thetaCount (x : ArakelovClassGroup K) : ℝ :=
  Quotient.liftOn' x ArakelovDivisor.thetaCount fun D E hDE ↦ by
    have hneg : -D + E ∈ ArakelovDivisor.principalSubgroup K :=
      (QuotientAddGroup.leftRel_apply (s := ArakelovDivisor.principalSubgroup K)).mp hDE
    have hmem : D - E ∈ ArakelovDivisor.principalSubgroup K := by
      simpa [sub_eq_add_neg, add_comm] using (ArakelovDivisor.principalSubgroup K).neg_mem hneg
    exact ArakelovDivisor.thetaCount_eq_of_sub_mem_range hmem

/-- Definitional unfolding of `ArakelovClassGroup.thetaCount` as the quotient lift of
`ArakelovDivisor.thetaCount`. -/
lemma thetaCount_def (x : ArakelovClassGroup K) :
    x.thetaCount =
      Quotient.liftOn' x ArakelovDivisor.thetaCount (fun D E hDE ↦ by
        have hneg : -D + E ∈ ArakelovDivisor.principalSubgroup K :=
          (QuotientAddGroup.leftRel_apply (s := ArakelovDivisor.principalSubgroup K)).mp hDE
        have hmem : D - E ∈ ArakelovDivisor.principalSubgroup K := by
          simpa [sub_eq_add_neg, add_comm] using
            (ArakelovDivisor.principalSubgroup K).neg_mem hneg
        exact ArakelovDivisor.thetaCount_eq_of_sub_mem_range hmem) := rfl

/-- Evaluation of the descended theta count on a divisor class: $k^0([D]) = k^0(D)$. -/
@[simp, grind =]
lemma thetaCount_mk (D : ArakelovDivisor K) : (mk D).thetaCount = D.thetaCount := rfl

/-- Van der Geer and Schoof's arithmetic cohomology invariant
$h^0_{\mathrm{Ar}}([D]) := \log k^0([D])$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def h0 (x : ArakelovClassGroup K) : ℝ :=
  Real.log x.thetaCount

/-- Definitional unfolding of `x.h0` as $\log k^0(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
lemma h0_def (x : ArakelovClassGroup K) : x.h0 = Real.log x.thetaCount := rfl

/-- Evaluation of the descended invariant $h^0_{\mathrm{Ar}}$ on a divisor class:
$h^0_{\mathrm{Ar}}([D]) = h^0_{\mathrm{Ar}}(D)$. -/
@[simp, grind =]
lemma h0_mk (D : ArakelovDivisor K) : (mk D).h0 = D.h0 := rfl

/-- Van der Geer and Schoof's dual arithmetic cohomology invariant
$h^1_{\mathrm{Ar}}([D]) := h^0_{\mathrm{Ar}}([K_{\mathrm{Ar}}] - [D])$ on
$\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def h1 (x : ArakelovClassGroup K) : ℝ :=
  (canonicalClass K - x).h0

/-- Definitional unfolding of `x.h1` as $h^0_{\mathrm{Ar}}([K_{\mathrm{Ar}}] - x)$ on
$\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
lemma h1_def (x : ArakelovClassGroup K) : x.h1 = (canonicalClass K - x).h0 := rfl

/-- Evaluation of the descended invariant $h^1_{\mathrm{Ar}}$ on a divisor class:
$h^1_{\mathrm{Ar}}([D]) = h^1_{\mathrm{Ar}}(D)$. -/
@[simp, grind =]
lemma h1_mk (D : ArakelovDivisor K) : (mk D).h1 = D.h1 := by
  rw [h1_def, canonicalClass_def, ← map_sub, h0_mk, ArakelovDivisor.h1_def]

/-- Strict lower bound $1 < k^0(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem one_lt_thetaCount (x : ArakelovClassGroup K) : 1 < x.thetaCount :=
  induction_on x fun D ↦ ArakelovDivisor.one_lt_thetaCount D

/-- Positivity $0 < k^0(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem thetaCount_pos (x : ArakelovClassGroup K) : 0 < x.thetaCount :=
  zero_lt_one.trans x.one_lt_thetaCount

/-- Positivity $0 < h^0_{\mathrm{Ar}}(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem h0_pos (x : ArakelovClassGroup K) : 0 < x.h0 :=
  induction_on x fun D ↦ ArakelovDivisor.h0_pos D

/-- Positivity $0 < h^1_{\mathrm{Ar}}(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem h1_pos (x : ArakelovClassGroup K) : 0 < x.h1 :=
  (canonicalClass K - x).h0_pos

/-- **Poisson–Theta Functional Equation** on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$:
\[
  k^0(x) =
    \frac{\exp(\widehat{\deg}(x))}{\sqrt{\lvert \Delta_K \rvert}} \, k^0([K_{\mathrm{Ar}}] - x).
\] -/
theorem thetaCount_eq_exp_degree_div_sqrt_discr_mul (x : ArakelovClassGroup K) :
    x.thetaCount =
      Real.exp x.degree / Real.sqrt |(NumberField.discr K : ℝ)| *
        (canonicalClass K - x).thetaCount := by
  refine induction_on x fun D ↦ ?_
  rw [thetaCount_mk, degree_mk, canonicalClass_def, ← map_sub, thetaCount_mk]
  exact ArakelovDivisor.thetaCount_eq_exp_degree_div_sqrt_discr_mul D

/-- **Arithmetic Riemann–Roch Theorem** on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ (discriminant
form):
\[
  h^0_{\mathrm{Ar}}(x) - h^1_{\mathrm{Ar}}(x)
  = \widehat{\deg}(x) - \frac{1}{2}\log \lvert \Delta_K \rvert.
\] -/
theorem h0_sub_h1_eq_degree_sub_half_log_discr (x : ArakelovClassGroup K) :
    x.h0 - x.h1 = x.degree - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  refine induction_on x fun D ↦ ?_
  rw [h0_mk, h1_mk, degree_mk]
  exact ArakelovDivisor.h0_sub_h1_eq_degree_sub_half_log_discr D

/-- **Arithmetic Riemann–Roch Theorem** on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ (genus form):
\[
  h^0_{\mathrm{Ar}}(x) - h^1_{\mathrm{Ar}}(x) = \widehat{\deg}(x) - g_K.
\] -/
theorem h0_sub_h1 (x : ArakelovClassGroup K) :
    x.h0 - x.h1 = x.degree - arakelovGenus K := by
  rw [h0_sub_h1_eq_degree_sub_half_log_discr, arakelovGenus_def]

end ClassGroupThetaDescent

end ArakelovClassGroup

end NumberField
