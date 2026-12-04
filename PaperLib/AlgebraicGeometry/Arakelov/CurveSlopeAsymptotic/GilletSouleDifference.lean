module

public import PaperLib.AlgebraicGeometry.Arakelov.ThetaRiemannRoch

import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Minkowski
import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting

/-!
# Gillet–Soulé Lattice-Point Cohomology and Arithmetic Riemann–Roch

Let $K$ be a number field with canonical Arakelov divisor $K_{\mathrm{Ar}}$ and arithmetic genus
$g_K = \frac{1}{2}\log \lvert \Delta_K \rvert$. Whereas van der Geer and Schoof define rank-$1$
arithmetic cohomology via the Gaussian theta series $k^0(D)$, Gillet and Soulé (1991) define
cohomology directly from discrete lattice-point counts of bounded global sections:
$h^0_{\mathrm{GS}}(D) := \log \lvert H^0_{\mathrm{Ar}}(D) \rvert$,
$h^1_{\mathrm{GS}}(D) := h^0_{\mathrm{GS}}(K_{\mathrm{Ar}} - D)$, and
$\widehat{\chi}_{\mathrm{GS}}(D) := h^0_{\mathrm{GS}}(D) - h^1_{\mathrm{GS}}(D)$.

This module proves Gillet and Soulé's Theorems 1 and 2 in rank $1$ over an arbitrary number field:
1. **Structural and descent laws**: nonnegativity, vanishing and Minkowski positivity criteria,
   monotonicity, Serre skew-symmetry, principal-divisor invariance, and `ArakelovClassGroup`
   descent.
2. **Comparison with theta cohomology** (Theorem 1): via Minkowski's lattice
   $L = \sigma(\mathcal{O}_K(D))$ and Henk's doubling bound on the convex box $B_D$,
   $h^0_{\mathrm{Ar}}(D) - \log C_{[K : \mathbb{Q}]} \le h^0_{\mathrm{GS}}(D) \le
   h^0_{\mathrm{Ar}}(D) + \pi [K : \mathbb{Q}]$.
3. **Unconditional arithmetic Riemann–Roch** (Theorem 2):
   $\lvert \widehat{\chi}_{\mathrm{GS}}(D) - (\widehat{\deg}(D) - g_K) \rvert \le
   \pi [K : \mathbb{Q}] + \log C_{[K : \mathbb{Q}]}$, with curve-slope and volume asymptotics
   $\widehat{\chi}_{\mathrm{GS}}(n D)/n \to \widehat{\deg}(D)$ and
   $h^0_{\mathrm{GS}}(n D)/n \to \max(0, \widehat{\deg}(D))$.
4. **Rational witnesses**: over $\mathbb{Q}$, $\widehat{\chi}_{\mathrm{GS}}(0) = 0$, while
   $D = (0, w \mapsto 1/4)$ gives $\widehat{\chi}_{\mathrm{GS}}(D) = \log 3 \ne 1/4 =
   \widehat{\deg}(D)$.

## Main declarations

- `NumberField.gilletSouleShellFactor`, `NumberField.gilletSouleShellConst`,
  `NumberField.gilletSouleErrorBound`: shell series $C_d$, $\log C_d$, and error bound $E_K$.
- `NumberField.ArakelovDivisor.gilletSouleH0`, `NumberField.ArakelovDivisor.gilletSouleH1`,
  `NumberField.ArakelovDivisor.gilletSouleChi`, `NumberField.ArakelovDivisor.gilletSouleBox`:
  discrete cohomology invariants, Euler characteristic, and archimedean box $B_D$.
- `NumberField.ArakelovDivisor.gilletSouleH0_le_h0_add_pi_finrank`,
  `NumberField.ArakelovDivisor.h0_sub_gilletSouleShellConst_le_gilletSouleH0`,
  `NumberField.ArakelovDivisor.abs_gilletSouleChi_sub_le`,
  `NumberField.ArakelovDivisor.abs_gilletSouleChi_sub_degree_add_genus_le`: Gillet–Soulé Theorems
  1 and 2, asymptotic curve slopes, rational witnesses, and `ArakelovClassGroup` descent.

## Source correspondence

Corresponds to `GilletSouleDifference.tex` (`\label{subsec:gillet-soule-difference}`):
- `\label{def:gillet-soule-cohomology-and-constants}`: `gilletSouleShellFactor`,
  `gilletSouleShellConst`, `gilletSouleErrorBound`, `gilletSouleBox`, `gilletSouleH0`,
  `gilletSouleH1`, `gilletSouleChi`, `ArakelovClassGroup.gilletSouleH0`,
  `ArakelovClassGroup.gilletSouleH1`, `ArakelovClassGroup.gilletSouleChi`.
- `\label{prop:gillet-soule-structural-laws}`: shell-constant bounds, positivity/vanishing,
  monotonicity, skew-symmetry, principal invariance, and class-group descent.
- `\label{thm:gillet-soule-theta-comparison}`: box convexity/symmetry, shell doubling, and
  two-sided comparison between `gilletSouleH0` and `h0`.
- `\label{thm:gillet-soule-arithmetic-riemann-roch}`: `abs_gilletSouleChi_sub_le`,
  `abs_gilletSouleChi_sub_degree_add_genus_le`, and asymptotic curve slopes.
- `\label{prop:gillet-soule-rational-witnesses}`: rational evaluations at $0$ and $(0, 1/4)$
  witnessing `gilletSouleChi ≠ degree - arakelovGenus`.

-/

@[expose] public section

open Filter IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors Pointwise Topology

namespace NumberField

section ShellConstants

private lemma summable_gilletSouleShellTerm (d : ℕ) :
    Summable fun m : ℕ ↦ (2 * ((m : ℝ) + 1)) ^ d * Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
  have hgeom : Summable fun k : ℕ ↦ (2 : ℝ) ^ d * (Real.exp (-1)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-1))
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left ((2 : ℝ) ^ d)
  have hshift : Summable fun k : ℕ ↦
      (2 * (((k + (d + 1) : ℕ) : ℝ) + 1)) ^ d *
        Real.exp (-Real.pi * ((k + (d + 1) : ℕ) : ℝ) ^ 2) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    set m : ℕ := k + (d + 1)
    have hm_ge : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left (d + 1) k
    have hm_one : (1 : ℝ) ≤ (m : ℝ) := by linarith
    have h1 : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hpow : ((m : ℝ) + 1) ^ d ≤ Real.exp ((d : ℝ) * (m : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) h1 d).trans_eq (Real.exp_nat_mul (m : ℝ) d).symm
    have hexp_le : (d : ℝ) * (m : ℝ) - Real.pi * (m : ℝ) ^ 2 ≤ -(k : ℝ) := by
      have hquad : ((d : ℝ) + 1) * (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
      have hpi_quad : 2 * (m : ℝ) ^ 2 ≤ Real.pi * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg _)
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_right k (d + 1)
      linarith
    calc (2 * ((m : ℝ) + 1)) ^ d * Real.exp (-Real.pi * (m : ℝ) ^ 2)
        = (2 : ℝ) ^ d * (((m : ℝ) + 1) ^ d * Real.exp (-Real.pi * (m : ℝ) ^ 2)) := by
            rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ d * (Real.exp ((d : ℝ) * (m : ℝ)) * Real.exp (-Real.pi * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (by positivity)
      _ = (2 : ℝ) ^ d * Real.exp ((d : ℝ) * (m : ℝ) - Real.pi * (m : ℝ) ^ 2) := by
            rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ d * Real.exp (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = (2 : ℝ) ^ d * (Real.exp (-1)) ^ k := by rw [← Real.exp_nat_mul, mul_neg_one]
  exact hshift.hasSum.sum_range_add.summable

/-- The universal $d$-dimensional Gillet–Soulé shell series
$C_d := \sum_{m = 0}^{\infty} (2(m + 1))^d \exp(-\pi m^2)$. -/
noncomputable def gilletSouleShellFactor (d : ℕ) : ℝ :=
  ∑' m : ℕ, (2 * ((m : ℝ) + 1)) ^ d * Real.exp (-Real.pi * (m : ℝ) ^ 2)

/-- Definitional series expansion of `gilletSouleShellFactor d`. -/
lemma gilletSouleShellFactor_def (d : ℕ) :
    gilletSouleShellFactor d =
      ∑' m : ℕ, (2 * ((m : ℝ) + 1)) ^ d * Real.exp (-Real.pi * (m : ℝ) ^ 2) := rfl

/-- For every dimension $d \in \mathbb{N}$, $2^d < C_d$. -/
theorem two_pow_lt_gilletSouleShellFactor (d : ℕ) : (2 : ℝ) ^ d < gilletSouleShellFactor d := by
  have hle := (summable_gilletSouleShellTerm d).sum_le_tsum ({0, 1} : Finset ℕ)
    fun _ _ ↦ by positivity
  rw [Finset.sum_pair zero_ne_one, ← gilletSouleShellFactor_def] at hle
  have hz : (2 * (((0 : ℕ) : ℝ) + 1)) ^ d * Real.exp (-Real.pi * ((0 : ℕ) : ℝ) ^ 2) =
      (2 : ℝ) ^ d := by norm_num
  have hp : 0 < (2 * (((1 : ℕ) : ℝ) + 1)) ^ d * Real.exp (-Real.pi * ((1 : ℕ) : ℝ) ^ 2) := by
    positivity
  linarith

/-- Strict lower bound $1 < C_d$ for every $d \in \mathbb{N}$. -/
theorem one_lt_gilletSouleShellFactor (d : ℕ) : 1 < gilletSouleShellFactor d :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans_lt (two_pow_lt_gilletSouleShellFactor d)

/-- Strict positivity $0 < C_d$ of the Gillet–Soulé shell factor. -/
theorem gilletSouleShellFactor_pos (d : ℕ) : 0 < gilletSouleShellFactor d :=
  zero_lt_one.trans (one_lt_gilletSouleShellFactor d)

/-- Strict monotonicity of the Gillet–Soulé shell factor $d \mapsto C_d$. -/
theorem gilletSouleShellFactor_strictMono : StrictMono gilletSouleShellFactor := by
  intro d₁ d₂ hd
  have hle : ∀ m : ℕ, (2 * ((m : ℝ) + 1)) ^ d₁ * Real.exp (-Real.pi * (m : ℝ) ^ 2) ≤
      (2 * ((m : ℝ) + 1)) ^ d₂ * Real.exp (-Real.pi * (m : ℝ) ^ 2) := fun m ↦
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1)) hd.le) (Real.exp_nonneg _)
  have hz1 : (2 * (((0 : ℕ) : ℝ) + 1)) ^ d₁ * Real.exp (-Real.pi * ((0 : ℕ) : ℝ) ^ 2) =
      (2 : ℝ) ^ d₁ := by norm_num
  have hz2 : (2 * (((0 : ℕ) : ℝ) + 1)) ^ d₂ * Real.exp (-Real.pi * ((0 : ℕ) : ℝ) ^ 2) =
      (2 : ℝ) ^ d₂ := by norm_num
  have hlt0 : (2 : ℝ) ^ d₁ < (2 : ℝ) ^ d₂ := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hd
  have hsub : (2 : ℝ) ^ d₂ - (2 : ℝ) ^ d₁ ≤
      gilletSouleShellFactor d₂ - gilletSouleShellFactor d₁ := by
    rw [← hz1, ← hz2, gilletSouleShellFactor_def, gilletSouleShellFactor_def,
      ← (summable_gilletSouleShellTerm d₂).tsum_sub (summable_gilletSouleShellTerm d₁)]
    exact ((summable_gilletSouleShellTerm d₂).sub (summable_gilletSouleShellTerm d₁)).le_tsum 0
      fun m _ ↦ sub_nonneg.mpr (hle m)
  linarith

/-- The logarithmic Gillet–Soulé shell constant $\log C_d$. -/
noncomputable def gilletSouleShellConst (d : ℕ) : ℝ := Real.log (gilletSouleShellFactor d)

/-- Definitional unfolding of `gilletSouleShellConst d`. -/
lemma gilletSouleShellConst_def (d : ℕ) :
    gilletSouleShellConst d = Real.log (gilletSouleShellFactor d) := rfl

/-- Exponential identity $\exp(\mathrm{gilletSouleShellConst}(d)) = C_d$. -/
@[simp, grind =] theorem exp_gilletSouleShellConst (d : ℕ) :
    Real.exp (gilletSouleShellConst d) = gilletSouleShellFactor d :=
  Real.exp_log (gilletSouleShellFactor_pos d)

/-- Strict positivity $0 < \log C_d$ for every $d \in \mathbb{N}$. -/
theorem gilletSouleShellConst_pos (d : ℕ) : 0 < gilletSouleShellConst d :=
  Real.log_pos (one_lt_gilletSouleShellFactor d)

/-- Strict monotonicity of $d \mapsto \log C_d$. -/
theorem gilletSouleShellConst_strictMono : StrictMono gilletSouleShellConst :=
  fun _ _ hd ↦ Real.log_lt_log (gilletSouleShellFactor_pos _) (gilletSouleShellFactor_strictMono hd)

/-- Gillet–Soulé error bound $\pi [K : \mathbb{Q}] + \log C_{[K : \mathbb{Q}]}$. -/
noncomputable def gilletSouleErrorBound (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.pi * (Module.finrank ℚ K : ℝ) + gilletSouleShellConst (Module.finrank ℚ K)

/-- Definitional unfolding of `gilletSouleErrorBound K`. -/
lemma gilletSouleErrorBound_def (K : Type*) [Field K] [NumberField K] :
    gilletSouleErrorBound K =
      Real.pi * (Module.finrank ℚ K : ℝ) + gilletSouleShellConst (Module.finrank ℚ K) := rfl

/-- Strict positivity of `gilletSouleErrorBound K` for every number field $K$. -/
theorem gilletSouleErrorBound_pos (K : Type*) [Field K] [NumberField K] :
    0 < gilletSouleErrorBound K :=
  add_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr Module.finrank_pos)) (gilletSouleShellConst_pos _)

/-- `gilletSouleErrorBound K` depends solely on $[K : \mathbb{Q}]$. -/
theorem gilletSouleErrorBound_eq_of_finrank_eq
    (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L]
    (h : Module.finrank ℚ K = Module.finrank ℚ L) :
    gilletSouleErrorBound K = gilletSouleErrorBound L := by
  rw [gilletSouleErrorBound_def, gilletSouleErrorBound_def, h]

end ShellConstants

namespace ArakelovDivisor

section CohomologyDefsAndLaws

variable {K : Type*} [Field K] [NumberField K]

/-- Zeroth cohomology $h^0_{\mathrm{GS}}(D) := \log \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
noncomputable def gilletSouleH0 (D : ArakelovDivisor K) : ℝ := Real.log (Nat.card D.globalSections)

/-- Definitional unfolding of `D.gilletSouleH0` as $\log \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
lemma gilletSouleH0_def (D : ArakelovDivisor K) :
    D.gilletSouleH0 = Real.log (Nat.card D.globalSections) := rfl

private lemma natCard_globalSections_cast_pos (D : ArakelovDivisor K) :
    (0 : ℝ) < (Nat.card D.globalSections : ℝ) := by
  exact_mod_cast one_le_natCard_globalSections D

/-- Exponential recovery $\exp(h^0_{\mathrm{GS}}(D)) = \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
@[simp, grind =] theorem exp_gilletSouleH0 (D : ArakelovDivisor K) :
    Real.exp D.gilletSouleH0 = (Nat.card D.globalSections : ℝ) :=
  Real.exp_log (natCard_globalSections_cast_pos D)

/-- Nonnegativity $0 \le h^0_{\mathrm{GS}}(D)$ for every Arakelov divisor $D$. -/
theorem gilletSouleH0_nonneg (D : ArakelovDivisor K) : 0 ≤ D.gilletSouleH0 :=
  Real.log_nonneg (by exact_mod_cast one_le_natCard_globalSections D)

/-- Vanishing criterion: $h^0_{\mathrm{GS}}(D) = 0$ iff $H^0_{\mathrm{Ar}}(D) = \{0\}$. -/
theorem gilletSouleH0_eq_zero_iff (D : ArakelovDivisor K) :
    D.gilletSouleH0 = 0 ↔ D.globalSections = {0} := by
  rw [gilletSouleH0_def, Real.log_eq_zero]
  have hone : (1 : ℝ) ≤ (Nat.card D.globalSections : ℝ) := by
    exact_mod_cast one_le_natCard_globalSections D
  constructor
  · intro h
    have hcard1 : Nat.card D.globalSections = 1 := by
      rcases h with hz | h1' | hneg
      · linarith
      · exact_mod_cast h1'
      · linarith
    rw [Nat.card_coe_set_eq] at hcard1
    exact (Set.ncard_eq_toFinset_card D.globalSections D.finite_globalSections ▸ hcard1 |>
      Finset.card_eq_one.mp).elim fun a ha ↦ by
        have h0mem : (0 : K) ∈ D.finite_globalSections.toFinset :=
          D.finite_globalSections.mem_toFinset.mpr D.zero_mem_globalSections
        rw [ha, Finset.mem_singleton] at h0mem
        subst h0mem
        ext x
        rw [← D.finite_globalSections.mem_toFinset, ha, Finset.mem_singleton,
          Set.mem_singleton_iff]
  · intro hzero
    exact Or.inr (Or.inl (by rw [hzero, Nat.card_coe_set_eq, Set.ncard_singleton, Nat.cast_one]))

/-- Positivity criterion: $0 < h^0_{\mathrm{GS}}(D)$ iff $D$ has a nonzero global section. -/
theorem gilletSouleH0_pos_iff (D : ArakelovDivisor K) :
    0 < D.gilletSouleH0 ↔ ∃ f : Kˣ, (f : K) ∈ D.globalSections := by
  rw [lt_iff_le_and_ne, and_iff_right (gilletSouleH0_nonneg D), ne_comm, Ne,
    gilletSouleH0_eq_zero_iff]
  constructor
  · intro hne
    have hex : ∃ x ∈ D.globalSections, x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
        (Set.singleton_subset_iff.mpr D.zero_mem_globalSections))
    obtain ⟨x, hx, hx0⟩ := hex
    exact ⟨Units.mk0 x hx0, hx⟩
  · rintro ⟨f, hf⟩ hzero
    rw [hzero, Set.mem_singleton_iff] at hf
    exact f.ne_zero hf

/-- Negative-degree vanishing: if $\widehat{\deg}(D) < 0$, then $h^0_{\mathrm{GS}}(D) = 0$. -/
theorem gilletSouleH0_eq_zero_of_degree_neg {D : ArakelovDivisor K} (h : D.degree < 0) :
    D.gilletSouleH0 = 0 :=
  (gilletSouleH0_eq_zero_iff D).mpr (globalSections_eq_singleton_zero_of_degree_neg h)

/-- Minkowski positivity for Gillet–Soulé cohomology above the discriminant threshold. -/
theorem gilletSouleH0_pos_of_le_degree {D : ArakelovDivisor K}
    (hdeg : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ D.degree) :
    0 < D.gilletSouleH0 :=
  (gilletSouleH0_pos_iff D).mpr (exists_unit_mem_globalSections_of_le_degree hdeg)

/-- First cohomology $h^1_{\mathrm{GS}}(D) := h^0_{\mathrm{GS}}(K_{\mathrm{Ar}} - D)$. -/
noncomputable def gilletSouleH1 (D : ArakelovDivisor K) : ℝ :=
  (canonicalDivisor K - D).gilletSouleH0

/-- Definitional unfolding of `D.gilletSouleH1` as $h^0_{\mathrm{GS}}(K_{\mathrm{Ar}} - D)$. -/
lemma gilletSouleH1_def (D : ArakelovDivisor K) :
    D.gilletSouleH1 = (canonicalDivisor K - D).gilletSouleH0 := rfl

/-- Serre-duality involution $h^1_{\mathrm{GS}}(K_{\mathrm{Ar}} - D) = h^0_{\mathrm{GS}}(D)$. -/
@[simp, grind =] lemma gilletSouleH1_canonicalDivisor_sub (D : ArakelovDivisor K) :
    (canonicalDivisor K - D).gilletSouleH1 = D.gilletSouleH0 := by
  rw [gilletSouleH1_def, sub_sub_cancel]

/-- Nonnegativity $0 \le h^1_{\mathrm{GS}}(D)$ for every Arakelov divisor $D$. -/
theorem gilletSouleH1_nonneg (D : ArakelovDivisor K) : 0 ≤ D.gilletSouleH1 :=
  gilletSouleH0_nonneg (canonicalDivisor K - D)

/-- Kodaira–Serre vanishing: if $2 g_K < \widehat{\deg}(D)$, then $h^1_{\mathrm{GS}}(D) = 0$. -/
theorem gilletSouleH1_eq_zero_of_two_mul_arakelovGenus_lt_degree {D : ArakelovDivisor K}
    (h : 2 * arakelovGenus K < D.degree) : D.gilletSouleH1 = 0 := by
  apply gilletSouleH0_eq_zero_of_degree_neg
  rw [map_sub, degree_canonicalDivisor_eq_two_mul_arakelovGenus]
  linarith

/-- Gillet–Soulé Euler characteristic $\widehat{\chi}_{\mathrm{GS}}(D) :=
h^0_{\mathrm{GS}}(D) - h^1_{\mathrm{GS}}(D)$. -/
noncomputable def gilletSouleChi (D : ArakelovDivisor K) : ℝ := D.gilletSouleH0 - D.gilletSouleH1

/-- Definitional unfolding of `D.gilletSouleChi`. -/
lemma gilletSouleChi_def (D : ArakelovDivisor K) :
    D.gilletSouleChi = D.gilletSouleH0 - D.gilletSouleH1 := rfl

/-- Ratio-of-sections formula for $\widehat{\chi}_{\mathrm{GS}}(D)$. -/
theorem gilletSouleChi_eq_log_div (D : ArakelovDivisor K) :
    D.gilletSouleChi = Real.log ((Nat.card D.globalSections : ℝ) /
      (Nat.card (canonicalDivisor K - D).globalSections : ℝ)) := by
  rw [gilletSouleChi_def, gilletSouleH1_def, gilletSouleH0_def, gilletSouleH0_def,
    Real.log_div (natCard_globalSections_cast_pos D).ne'
      (natCard_globalSections_cast_pos (canonicalDivisor K - D)).ne']

/-- Serre skew-symmetry $\widehat{\chi}_{\mathrm{GS}}(K_{\mathrm{Ar}} - D) =
-\widehat{\chi}_{\mathrm{GS}}(D)$. -/
@[simp, grind =] theorem gilletSouleChi_canonicalDivisor_sub (D : ArakelovDivisor K) :
    (canonicalDivisor K - D).gilletSouleChi = -D.gilletSouleChi := by
  rw [gilletSouleChi_def, gilletSouleH1_canonicalDivisor_sub, ← gilletSouleH1_def,
    gilletSouleChi_def, neg_sub]

/-- Monotonicity of $h^0_{\mathrm{GS}}$ with respect to $D \le E$. -/
theorem gilletSouleH0_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    D.gilletSouleH0 ≤ E.gilletSouleH0 := by
  have hcard : Nat.card D.globalSections ≤ Nat.card E.globalSections := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (globalSections_mono h) E.finite_globalSections
  exact Real.log_le_log (natCard_globalSections_cast_pos D) (by exact_mod_cast hcard)

/-- Antitonicity of $h^1_{\mathrm{GS}}$ with respect to $D \le E$. -/
theorem gilletSouleH1_anti {D E : ArakelovDivisor K} (h : D ≤ E) :
    E.gilletSouleH1 ≤ D.gilletSouleH1 :=
  gilletSouleH0_mono (sub_le_sub_left h (canonicalDivisor K))

/-- Monotonicity of $\widehat{\chi}_{\mathrm{GS}}$ with respect to $D \le E$. -/
theorem gilletSouleChi_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    D.gilletSouleChi ≤ E.gilletSouleChi :=
  sub_le_sub (gilletSouleH0_mono h) (gilletSouleH1_anti h)

private lemma inv_mul_mem_globalSections_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ)
    {x : K} (hx : x ∈ D.globalSections) :
    ((g⁻¹ : Kˣ) : K) * x ∈ (D + principalDivisor g).globalSections := by
  obtain ⟨hx_id, hx_arch⟩ := mem_globalSections.mp hx
  refine mem_globalSections.mpr ⟨?_, fun w ↦ ?_⟩
  · rw [fractionalIdeal_add, Units.val_mul, coe_fractionalIdeal_principalDivisor, mul_comm]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx_id
  · rw [archNormAt_add_principalDivisor, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
    exact hx_arch w

private lemma mul_mem_globalSections_of_mem_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ)
    {f : K} (hf : f ∈ (D + principalDivisor g).globalSections) :
    (g : K) * f ∈ D.globalSections := by
  have hD : (D + principalDivisor g) + principalDivisor g⁻¹ = D := by
    rw [add_assoc, ← principalDivisor_mul, mul_inv_cancel, principalDivisor_one, add_zero]
  simpa [hD] using
    inv_mul_mem_globalSections_add_principalDivisor (D + principalDivisor g) g⁻¹ hf

private noncomputable def globalSectionsAddPrincipalEquiv (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).globalSections ≃ D.globalSections where
  toFun f := ⟨(g : K) * f.1, mul_mem_globalSections_of_mem_add_principalDivisor D g f.2⟩
  invFun x := ⟨((g⁻¹ : Kˣ) : K) * x.1, inv_mul_mem_globalSections_add_principalDivisor D g x.2⟩
  left_inv f := Subtype.ext <| by
    change ((g⁻¹ : Kˣ) : K) * ((g : K) * f.1) = f.1
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := Subtype.ext <| by
    change (g : K) * (((g⁻¹ : Kˣ) : K) * x.1) = x.1
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Invariance of $h^0_{\mathrm{GS}}$ under adding a principal Arakelov divisor. -/
@[simp, grind =] theorem gilletSouleH0_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).gilletSouleH0 = D.gilletSouleH0 := by
  rw [gilletSouleH0_def, gilletSouleH0_def, Nat.card_congr (globalSectionsAddPrincipalEquiv D g)]

private lemma gilletSouleH0_sub_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D - principalDivisor g).gilletSouleH0 = D.gilletSouleH0 := by
  rw [sub_eq_add_neg, ← principalDivisor_inv, gilletSouleH0_add_principalDivisor]

/-- Invariance of $h^1_{\mathrm{GS}}$ under adding a principal Arakelov divisor. -/
@[simp, grind =] theorem gilletSouleH1_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).gilletSouleH1 = D.gilletSouleH1 := by
  have hsub : canonicalDivisor K - (D + principalDivisor g) =
      (canonicalDivisor K - D) + principalDivisor g⁻¹ := by
    rw [principalDivisor_inv, sub_add_eq_sub_sub, sub_eq_add_neg]
  rw [gilletSouleH1_def, gilletSouleH1_def, hsub, gilletSouleH0_add_principalDivisor]

/-- Invariance of $\widehat{\chi}_{\mathrm{GS}}$ under adding a principal Arakelov divisor. -/
@[simp, grind =] theorem gilletSouleChi_add_principalDivisor (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).gilletSouleChi = D.gilletSouleChi := by
  rw [gilletSouleChi_def, gilletSouleChi_def, gilletSouleH0_add_principalDivisor,
    gilletSouleH1_add_principalDivisor]

/-- Every principal Arakelov divisor has the same Gillet–Soulé Euler characteristic as $0$. -/
theorem gilletSouleChi_principalDivisor (g : Kˣ) :
    (principalDivisor g).gilletSouleChi = (0 : ArakelovDivisor K).gilletSouleChi := by
  rw [← zero_add (principalDivisor g), gilletSouleChi_add_principalDivisor]

private lemma gilletSouleH0_eq_of_sub_mem_range {D E : ArakelovDivisor K}
    (h : D - E ∈ (principalDivisorAddHom (K := K)).range) :
    D.gilletSouleH0 = E.gilletSouleH0 := by
  rcases h with ⟨u, hu⟩
  have hDE : D = E + principalDivisor (Additive.toMul u) :=
    eq_add_of_sub_eq' (hu.symm.trans (principalDivisorAddHom_apply u))
  rw [hDE, gilletSouleH0_add_principalDivisor]

/-- Nonpositive-degree rigidity: $\widehat{\deg}(D) \le 0 \implies h^0_{\mathrm{GS}}(D) \le
h^0_{\mathrm{GS}}(0)$. -/
theorem gilletSouleH0_le_zero_of_degree_nonpos {D : ArakelovDivisor K} (h : D.degree ≤ 0) :
    D.gilletSouleH0 ≤ (0 : ArakelovDivisor K).gilletSouleH0 := by
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [gilletSouleH0_eq_zero_of_degree_neg hlt]
    exact gilletSouleH0_nonneg 0
  · by_cases hpos : 0 < D.gilletSouleH0
    · obtain ⟨f, hf⟩ := (gilletSouleH0_pos_iff D).mp hpos
      have hD : D = 0 - principalDivisor f := by
        rw [zero_sub]
        exact eq_neg_principalDivisor_of_degree_eq_zero heq hf
      rw [hD, gilletSouleH0_sub_principalDivisor]
    · have hzero : D.gilletSouleH0 = 0 := le_antisymm (not_lt.mp hpos) (gilletSouleH0_nonneg D)
      rw [hzero]
      exact gilletSouleH0_nonneg 0

end CohomologyDefsAndLaws

section ThetaComparison

variable {K : Type*} [Field K] [NumberField K]

/-- The origin-symmetric convex archimedean box
$B_D := \{x \in K_{\mathbb{R}} \mid \forall w \in \Sigma_\infty(K),\,
\lvert x \rvert_w \le \exp(D_\infty(w))\}$ in Minkowski's mixed space `mixedSpace K`. -/
def gilletSouleBox (D : ArakelovDivisor K) : Set (mixedSpace K) :=
  {x : mixedSpace K | ∀ w : InfinitePlace K, normAtPlace w x ≤ Real.exp (D.infPart w)}

/-- Membership criterion for the archimedean box `D.gilletSouleBox`. -/
@[simp, grind =]
lemma mem_gilletSouleBox {D : ArakelovDivisor K} {x : mixedSpace K} :
    x ∈ D.gilletSouleBox ↔ ∀ w : InfinitePlace K, normAtPlace w x ≤ Real.exp (D.infPart w) :=
  Iff.rfl

/-- Zero belongs to `D.gilletSouleBox` for every Arakelov divisor $D$. -/
theorem zero_mem_gilletSouleBox (D : ArakelovDivisor K) : (0 : mixedSpace K) ∈ D.gilletSouleBox :=
  fun _ ↦ by simp [Real.exp_nonneg]

/-- Origin-symmetry of `D.gilletSouleBox`: $x \in B_D \implies -x \in B_D$. -/
theorem neg_mem_gilletSouleBox (D : ArakelovDivisor K) {x : mixedSpace K}
    (hx : x ∈ D.gilletSouleBox) : -x ∈ D.gilletSouleBox :=
  fun w ↦ (normAtPlace_neg w x).le.trans (hx w)

/-- Convexity of `D.gilletSouleBox` in the real vector space `mixedSpace K`. -/
theorem convex_gilletSouleBox (D : ArakelovDivisor K) : Convex ℝ D.gilletSouleBox := by
  intro x hx y hy a b ha hb hab w
  calc normAtPlace w (a • x + b • y)
      ≤ normAtPlace w (a • x) + normAtPlace w (b • y) := normAtPlace_add_le w _ _
    _ = a * normAtPlace w x + b * normAtPlace w y := by
          rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * Real.exp (D.infPart w) + b * Real.exp (D.infPart w) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx w) ha)
            (mul_le_mul_of_nonneg_left (hy w) hb)
    _ = Real.exp (D.infPart w) := by rw [← add_mul, hab, one_mul]

private lemma mem_smul_gilletSouleBox_iff (D : ArakelovDivisor K) {c : ℝ} (hc : 0 < c)
    (x : mixedSpace K) :
    x ∈ c • D.gilletSouleBox ↔
      ∀ w : InfinitePlace K, normAtPlace w x ≤ c * Real.exp (D.infPart w) := by
  constructor
  · rintro ⟨u, hu, rfl⟩ w
    rw [normAtPlace_smul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hu w) hc.le
  · intro hx
    refine ⟨c⁻¹ • x, fun w ↦ ?_, smul_inv_smul₀ hc.ne' x⟩
    rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left (hx w) (inv_nonneg.mpr hc.le)).trans_eq
      (inv_mul_cancel_left₀ hc.ne' _)

/-- For every $c > 0$, the intersection of Minkowski's ideal lattice $\sigma(\mathcal{O}_K(D))$ with
$c \cdot B_D$ is finite. -/
theorem finite_idealLattice_inter_smul_gilletSouleBox (D : ArakelovDivisor K) {c : ℝ}
    (hc : 0 < c) :
    (((idealLattice K D.fractionalIdeal : Submodule ℤ (mixedSpace K)) : Set (mixedSpace K)) ∩
      c • D.gilletSouleBox).Finite := by
  classical
  let R : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ c * Real.exp (D.infPart w)
  have hfin_ball : (Metric.closedBall (0 : mixedSpace K) R ∩
      (idealLattice K D.fractionalIdeal : Set (mixedSpace K))).Finite := by
    rw [← span_idealLatticeBasis]
    exact ZSpan.setFinite_inter (fractionalIdealLatticeBasis K D.fractionalIdeal)
      Metric.isBounded_closedBall
  refine hfin_ball.subset fun x ⟨hxL, hxc⟩ ↦ ⟨?_, hxL⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_eq_sup'_normAtPlace]
  exact Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦
    ((mem_smul_gilletSouleBox_iff D hc x).mp hxc w).trans
      (Finset.le_sup' (fun u : InfinitePlace K ↦ c * Real.exp (D.infPart u)) (Finset.mem_univ w))

private lemma archNormAt_le_iff_le_mul_exp (D : ArakelovDivisor K) (w : InfinitePlace K) (f : K)
    (c : ℝ) :
    D.archNormAt w f ≤ c ↔ w f ≤ c * Real.exp (D.infPart w) := by
  rw [archNormAt_def]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (D.infPart w))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-D.infPart w))
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

/-- Minkowski's embedding `mixedEmbedding K` maps `D.globalSections` bijectively onto the
lattice-box intersection $\sigma(\mathcal{O}_K(D)) \cap B_D$. -/
theorem idealLattice_inter_gilletSouleBox_eq_image_globalSections (D : ArakelovDivisor K) :
    ((idealLattice K D.fractionalIdeal : Set (mixedSpace K)) ∩ D.gilletSouleBox) =
      mixedEmbedding K '' D.globalSections := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_idealLattice, mem_gilletSouleBox,
    Set.mem_image, mem_globalSections]
  constructor
  · rintro ⟨⟨f, hf_mem, rfl⟩, hx_box⟩
    refine ⟨f, ⟨hf_mem, fun w ↦ ?_⟩, rfl⟩
    rw [archNormAt_le_iff_le_mul_exp, one_mul, ← normAtPlace_apply]
    exact hx_box w
  · rintro ⟨f, ⟨hf_mem, hf_arch⟩, rfl⟩
    refine ⟨⟨f, hf_mem, rfl⟩, fun w ↦ ?_⟩
    rw [normAtPlace_apply]
    have h1 := (archNormAt_le_iff_le_mul_exp D w f 1).mp (hf_arch w)
    rwa [one_mul] at h1

/-- Exact cardinality equality $\#(\sigma(\mathcal{O}_K(D)) \cap B_D) =
\lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
theorem gilletSouleBox_ncard_idealLattice_inter (D : ArakelovDivisor K) :
    ((idealLattice K D.fractionalIdeal : Set (mixedSpace K)) ∩ D.gilletSouleBox).ncard =
      Nat.card D.globalSections := by
  rw [idealLattice_inter_gilletSouleBox_eq_image_globalSections,
    (mixedEmbedding_injective K).injOn.ncard_image, ← Nat.card_coe_set_eq]

/-- Shell lattice-point doubling bound: for every shell index $m \in \mathbb{N}$,
$\#(\sigma(\mathcal{O}_K(D)) \cap (m + 1) B_D) \le
(2(m + 1))^{[K : \mathbb{Q}]} \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
theorem gilletSouleBox_ncard_idealLattice_inter_smul_le (D : ArakelovDivisor K) (m : ℕ) :
    ((idealLattice K D.fractionalIdeal : Set (mixedSpace K)) ∩
        ((m : ℝ) + 1) • D.gilletSouleBox).ncard ≤
      (2 * (m + 1)) ^ Module.finrank ℚ K * Nat.card D.globalSections := by
  classical
  have hm_one : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdoub := ZLattice.ncard_smul_inter_le_of_convex_symm
    (idealLattice K D.fractionalIdeal) (convex_gilletSouleBox D)
    (fun _ hx ↦ neg_mem_gilletSouleBox D hx) hm_one
    (finite_idealLattice_inter_smul_gilletSouleBox D hm_pos)
  have hceil : Nat.ceil (2 * ((m : ℝ) + 1)) = 2 * (m + 1) := by
    have hcast : (2 * ((m : ℝ) + 1)) = ((2 * (m + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Nat.ceil_natCast]
  rw [hceil, mixedEmbedding.finrank K, gilletSouleBox_ncard_idealLattice_inter] at hdoub
  exact hdoub

private lemma exists_shell_archNormAt_le (D : ArakelovDivisor K) (f : K) :
    ∃ m : ℕ, ∀ w : InfinitePlace K, D.archNormAt w f ≤ (m : ℝ) + 1 := by
  classical
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K ↦ D.archNormAt w f
  refine ⟨⌊M⌋₊, fun w ↦ ?_⟩
  exact (Finset.le_sup' (fun u : InfinitePlace K ↦ D.archNormAt u f) (Finset.mem_univ w)).trans
    (Nat.lt_floor_add_one M).le

/-- **Gillet–Soulé Shell Comparison (Multiplicative Form)**: for every Arakelov divisor
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$,
$k^0(D) \le C_{[K : \mathbb{Q}]} \cdot \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
theorem gilletSouleShellFactor_mul_natCard_ge_thetaCount (D : ArakelovDivisor K) :
    D.thetaCount ≤
      gilletSouleShellFactor (Module.finrank ℚ K) * (Nat.card D.globalSections : ℝ) := by
  classical
  let shellIdx : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} → ℕ :=
    fun f ↦ Nat.find (exists_shell_archNormAt_le D f.1)
  have hshell_spec : ∀ f : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)},
      ∀ w : InfinitePlace K, D.archNormAt w f.1 ≤ (shellIdx f : ℝ) + 1 :=
    fun f ↦ Nat.find_spec (exists_shell_archNormAt_le D f.1)
  have hshell_norm : ∀ f : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)},
      (shellIdx f : ℝ) ^ 2 ≤ D.globalNormSq f.1 := by
    intro f
    rcases Nat.eq_zero_or_pos (shellIdx f) with hzero | hpos
    · rw [hzero, Nat.cast_zero, sq, mul_zero]
      exact globalNormSq_nonneg D f.1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hk_lt : k < Nat.find (exists_shell_archNormAt_le D f.1) := by
        change k < shellIdx f
        omega
      have hnot := Nat.find_min (exists_shell_archNormAt_le D f.1) hk_lt
      push Not at hnot
      obtain ⟨w₀, hw₀⟩ := hnot
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hsq : ((shellIdx f : ℝ)) ^ 2 ≤ D.archNormAt w₀ f.1 ^ 2 := by
        rw [hk, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
        nlinarith
      have hmult1 : (1 : ℝ) ≤ (w₀.mult : ℝ) := by exact_mod_cast mult_pos
      have hterm : ((shellIdx f : ℝ)) ^ 2 ≤ (w₀.mult : ℝ) * D.archNormAt w₀ f.1 ^ 2 :=
        (one_mul ((shellIdx f : ℝ) ^ 2)).symm.le.trans
          (mul_le_mul hmult1 hsq (sq_nonneg _) (Nat.cast_nonneg _))
      exact hterm.trans (Finset.single_le_sum
        (f := fun w : InfinitePlace K ↦ (w.mult : ℝ) * D.archNormAt w f.1 ^ 2)
        (fun w _ ↦ mul_nonneg (Nat.cast_nonneg w.mult) (sq_nonneg _)) (Finset.mem_univ w₀))
  rw [thetaCount_def]
  refine (summable_exp_neg_pi_globalNormSq D).tsum_le_of_sum_le fun F ↦ ?_
  let N : ℕ := F.sup shellIdx
  have hmaps : (F : Set _).MapsTo shellIdx (Finset.range (N + 1)) := fun f hf ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := shellIdx) hf))
  have hfib_card : ∀ m : ℕ,
      (F.filter fun f ↦ shellIdx f = m).card ≤
        (2 * (m + 1)) ^ Module.finrank ℚ K * Nat.card D.globalSections := by
    intro m
    let Fm := F.filter fun f ↦ shellIdx f = m
    let Sm : Set {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} := Fm
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfin_m := finite_idealLattice_inter_smul_gilletSouleBox D hm_pos
    let emb : {x : K // x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K)} → mixedSpace K :=
      fun f ↦ mixedEmbedding K f.1
    have hemb_inj : Set.InjOn emb Sm :=
      fun _ _ _ _ h12 ↦ Subtype.ext (mixedEmbedding_injective K h12)
    have hemb_sub : emb '' Sm ⊆
        (idealLattice K D.fractionalIdeal : Set (mixedSpace K)) ∩
          ((m : ℝ) + 1) • D.gilletSouleBox := by
      rintro _ ⟨f, hf, rfl⟩
      have hfm := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      refine ⟨(mem_idealLattice K D.fractionalIdeal).mpr ⟨f.1, f.2, rfl⟩,
        (mem_smul_gilletSouleBox_iff D hm_pos _).mpr fun w ↦ ?_⟩
      rw [normAtPlace_apply, ← archNormAt_le_iff_le_mul_exp, ← hfm.2]
      exact hshell_spec f w
    calc Fm.card
        = Sm.ncard := (Set.ncard_coe_finset Fm).symm
      _ = (emb '' Sm).ncard := hemb_inj.ncard_image.symm
      _ ≤ ((idealLattice K D.fractionalIdeal : Set (mixedSpace K)) ∩
            ((m : ℝ) + 1) • D.gilletSouleBox).ncard :=
            Set.ncard_le_ncard hemb_sub hfin_m
      _ ≤ (2 * (m + 1)) ^ Module.finrank ℚ K * Nat.card D.globalSections :=
            gilletSouleBox_ncard_idealLattice_inter_smul_le D m
  calc ∑ f ∈ F, Real.exp (-Real.pi * D.globalNormSq f.1)
      ≤ ∑ f ∈ F, Real.exp (-Real.pi * (shellIdx f : ℝ) ^ 2) :=
          Finset.sum_le_sum fun f _ ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (hshell_norm f) (neg_nonpos.mpr Real.pi_pos.le))
    _ = ∑ m ∈ Finset.range (N + 1),
          ∑ f ∈ F with shellIdx f = m, Real.exp (-Real.pi * (shellIdx f : ℝ) ^ 2) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ m ∈ Finset.range (N + 1),
          ((F.filter fun f ↦ shellIdx f = m).card : ℝ) *
            Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hcongr : (∑ f ∈ F with shellIdx f = m,
              Real.exp (-Real.pi * (shellIdx f : ℝ) ^ 2)) =
              ∑ f ∈ F with shellIdx f = m, Real.exp (-Real.pi * (m : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.range (N + 1),
          (((2 * ((m : ℝ) + 1)) ^ Module.finrank ℚ K * (Nat.card D.globalSections : ℝ)) *
            Real.exp (-Real.pi * (m : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have hcast : (((2 * (m + 1)) ^ Module.finrank ℚ K * Nat.card D.globalSections : ℕ) : ℝ) =
              (2 * ((m : ℝ) + 1)) ^ Module.finrank ℚ K * (Nat.card D.globalSections : ℝ) := by
            push_cast
            ring
          rw [← hcast]
          exact_mod_cast hfib_card m
    _ = (∑ m ∈ Finset.range (N + 1),
          (2 * ((m : ℝ) + 1)) ^ Module.finrank ℚ K * Real.exp (-Real.pi * (m : ℝ) ^ 2)) *
          (Nat.card D.globalSections : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ gilletSouleShellFactor (Module.finrank ℚ K) * (Nat.card D.globalSections : ℝ) :=
          mul_le_mul_of_nonneg_right
            ((summable_gilletSouleShellTerm (Module.finrank ℚ K)).sum_le_tsum
              (Finset.range (N + 1)) fun _ _ ↦ by positivity)
            (Nat.cast_nonneg _)

/-- **Gillet–Soulé Theorem 1 (Upper Bound on $h^0_{\mathrm{GS}}$)**. -/
theorem gilletSouleH0_sub_pi_finrank_le_h0 (D : ArakelovDivisor K) :
    D.gilletSouleH0 - Real.pi * (Module.finrank ℚ K : ℝ) ≤ D.h0 :=
  log_natCard_globalSections_sub_pi_finrank_le_h0 D

/-- Rearranged upper bound
$h^0_{\mathrm{GS}}(D) \le h^0_{\mathrm{Ar}}(D) + \pi [K : \mathbb{Q}]$. -/
theorem gilletSouleH0_le_h0_add_pi_finrank (D : ArakelovDivisor K) :
    D.gilletSouleH0 ≤ D.h0 + Real.pi * (Module.finrank ℚ K : ℝ) := by
  linarith [gilletSouleH0_sub_pi_finrank_le_h0 D]

/-- **Gillet–Soulé Theorem 1 (Upper Bound on $h^0_{\mathrm{Ar}}$)**. -/
theorem h0_le_gilletSouleH0_add_gilletSouleShellConst (D : ArakelovDivisor K) :
    D.h0 ≤ D.gilletSouleH0 + gilletSouleShellConst (Module.finrank ℚ K) := by
  have hlog := Real.log_le_log (thetaCount_pos D)
    (gilletSouleShellFactor_mul_natCard_ge_thetaCount D)
  rw [Real.log_mul (gilletSouleShellFactor_pos _).ne' (natCard_globalSections_cast_pos D).ne',
    ← h0_def, ← gilletSouleShellConst_def, ← gilletSouleH0_def, add_comm] at hlog
  exact hlog

/-- **Gillet–Soulé Theorem 1 (Lower Bound on $h^0_{\mathrm{GS}}$)**. -/
theorem h0_sub_gilletSouleShellConst_le_gilletSouleH0 (D : ArakelovDivisor K) :
    D.h0 - gilletSouleShellConst (Module.finrank ℚ K) ≤ D.gilletSouleH0 := by
  linarith [h0_le_gilletSouleH0_add_gilletSouleShellConst D]

/-- Dual upper bound $h^1_{\mathrm{GS}}(D) \le h^1_{\mathrm{Ar}}(D) + \pi [K : \mathbb{Q}]$. -/
theorem gilletSouleH1_le_h1_add_pi_finrank (D : ArakelovDivisor K) :
    D.gilletSouleH1 ≤ D.h1 + Real.pi * (Module.finrank ℚ K : ℝ) :=
  gilletSouleH0_le_h0_add_pi_finrank (canonicalDivisor K - D)

/-- Dual lower bound $h^1_{\mathrm{Ar}}(D) - \log C_{[K : \mathbb{Q}]} \le h^1_{\mathrm{GS}}(D)$. -/
theorem h1_sub_gilletSouleShellConst_le_gilletSouleH1 (D : ArakelovDivisor K) :
    D.h1 - gilletSouleShellConst (Module.finrank ℚ K) ≤ D.gilletSouleH1 :=
  h0_sub_gilletSouleShellConst_le_gilletSouleH0 (canonicalDivisor K - D)

/-- Uniform absolute bound on $h^0_{\mathrm{GS}}(D) - h^0_{\mathrm{Ar}}(D)$. -/
theorem abs_gilletSouleH0_sub_h0_le (D : ArakelovDivisor K) :
    |D.gilletSouleH0 - D.h0| ≤
      max (Real.pi * (Module.finrank ℚ K : ℝ)) (gilletSouleShellConst (Module.finrank ℚ K)) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hm := le_max_right (Real.pi * (Module.finrank ℚ K : ℝ))
      (gilletSouleShellConst (Module.finrank ℚ K))
    linarith [h0_sub_gilletSouleShellConst_le_gilletSouleH0 D]
  · have hm := le_max_left (Real.pi * (Module.finrank ℚ K : ℝ))
      (gilletSouleShellConst (Module.finrank ℚ K))
    linarith [gilletSouleH0_le_h0_add_pi_finrank D]

end ThetaComparison

section ArithmeticRiemannRochAndAsymptotics

variable {K : Type*} [Field K] [NumberField K]

/-- Exact difference identity for $\widehat{\chi}_{\mathrm{GS}}(D) - (\widehat{\deg}(D) - g_K)$. -/
theorem gilletSouleChi_sub_degree_add_genus_eq_diff (D : ArakelovDivisor K) :
    D.gilletSouleChi - (D.degree - arakelovGenus K) =
      (D.gilletSouleH0 - D.h0) - (D.gilletSouleH1 - D.h1) := by
  rw [← h0_sub_h1 D, gilletSouleChi_def]
  ring

/-- Lower Gillet–Soulé arithmetic Riemann–Roch inequality. -/
theorem degree_sub_genus_sub_gilletSouleErrorBound_le_gilletSouleChi (D : ArakelovDivisor K) :
    D.degree - arakelovGenus K - gilletSouleErrorBound K ≤ D.gilletSouleChi := by
  rw [gilletSouleErrorBound_def, gilletSouleChi_def]
  linarith [h0_sub_gilletSouleShellConst_le_gilletSouleH0 D,
    gilletSouleH1_le_h1_add_pi_finrank D, h0_sub_h1 D]

/-- Upper Gillet–Soulé arithmetic Riemann–Roch inequality. -/
theorem gilletSouleChi_le_degree_sub_genus_add_gilletSouleErrorBound (D : ArakelovDivisor K) :
    D.gilletSouleChi ≤ D.degree - arakelovGenus K + gilletSouleErrorBound K := by
  rw [gilletSouleErrorBound_def, gilletSouleChi_def]
  linarith [gilletSouleH0_le_h0_add_pi_finrank D,
    h1_sub_gilletSouleShellConst_le_gilletSouleH1 D, h0_sub_h1 D]

/-- **Unconditional Rank-1 Gillet–Soulé Arithmetic Riemann–Roch Theorem** (genus form). -/
theorem abs_gilletSouleChi_sub_le (D : ArakelovDivisor K) :
    |D.gilletSouleChi - (D.degree - arakelovGenus K)| ≤ gilletSouleErrorBound K := by
  rw [abs_le]
  exact ⟨by linarith [degree_sub_genus_sub_gilletSouleErrorBound_le_gilletSouleChi D],
    by linarith [gilletSouleChi_le_degree_sub_genus_add_gilletSouleErrorBound D]⟩

/-- Expanded-sum form of the unconditional rank-$1$ Gillet–Soulé arithmetic Riemann–Roch theorem. -/
theorem abs_gilletSouleChi_sub_degree_add_genus_le (D : ArakelovDivisor K) :
    |D.gilletSouleChi - D.degree + arakelovGenus K| ≤ gilletSouleErrorBound K := by
  have h := abs_gilletSouleChi_sub_le D
  rwa [sub_sub_eq_add_sub, add_sub_right_comm] at h

/-- Discriminant form of the unconditional rank-$1$ Gillet–Soulé arithmetic Riemann–Roch theorem. -/
theorem abs_gilletSouleChi_sub_degree_sub_half_log_discr_le (D : ArakelovDivisor K) :
    |D.gilletSouleChi - (D.degree - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|)| ≤
      gilletSouleErrorBound K := by
  rw [← arakelovGenus_def]
  exact abs_gilletSouleChi_sub_le D

/-- **Asymptotic Curve-Slope Formula for $\widehat{\chi}_{\mathrm{GS}}$**: for every Arakelov
divisor $D \in \mathrm{Div}_{\mathrm{Ar}}(K)$,
$\lim_{n \to \infty} \widehat{\chi}_{\mathrm{GS}}(n D) / n = \widehat{\deg}(D)$. -/
theorem tendsto_gilletSouleChi_nsmul_div_atTop (D : ArakelovDivisor K) :
    Tendsto (fun n : ℕ ↦ (n • D).gilletSouleChi / (n : ℝ)) atTop (nhds D.degree) := by
  let B : ℝ := arakelovGenus K + gilletSouleErrorBound K
  have hB_nn : 0 ≤ B := add_nonneg (arakelovGenus_nonneg K) (gilletSouleErrorBound_pos K).le
  have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htend0 : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul htend_inv
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp htend0 ε hε, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB_nn hn_pos.le)] at hn
  rw [Real.dist_eq]
  have hrr := abs_gilletSouleChi_sub_le (n • D)
  rw [map_nsmul, nsmul_eq_mul] at hrr
  have hnum : |(n • D).gilletSouleChi - (n : ℝ) * D.degree| ≤ B := by
    have htri := abs_add_le ((n • D).gilletSouleChi - ((n : ℝ) * D.degree - arakelovGenus K))
      (-arakelovGenus K)
    rw [abs_neg, abs_of_nonneg (arakelovGenus_nonneg K)] at htri
    have heq : (n • D).gilletSouleChi - ((n : ℝ) * D.degree - arakelovGenus K) +
        -arakelovGenus K = (n • D).gilletSouleChi - (n : ℝ) * D.degree := by ring
    rw [heq] at htri
    linarith [hrr, htri]
  have hrewrite : (n • D).gilletSouleChi / (n : ℝ) - D.degree =
      ((n • D).gilletSouleChi - (n : ℝ) * D.degree) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hrewrite, abs_div, abs_of_pos hn_pos]
  exact (div_le_div_of_nonneg_right hnum hn_pos.le).trans_lt hn

/-- **Arithmetic Hilbert–Samuel Volume Formula in Rank $1$**: for every Arakelov divisor
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$,
$\lim_{n \to \infty} h^0_{\mathrm{GS}}(n D) / n = \max(0, \widehat{\deg}(D))$. -/
theorem tendsto_gilletSouleH0_nsmul_div_atTop (D : ArakelovDivisor K) :
    Tendsto (fun n : ℕ ↦ (n • D).gilletSouleH0 / (n : ℝ)) atTop (nhds (max 0 D.degree)) := by
  rcases le_or_gt D.degree 0 with hle | hpos
  · rw [max_eq_left hle]
    let C0 : ℝ := (0 : ArakelovDivisor K).gilletSouleH0
    have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have htend_top : Tendsto (fun n : ℕ ↦ C0 / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul htend_inv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_top ?_ ?_
    · filter_upwards with n
      exact div_nonneg (gilletSouleH0_nonneg _) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdeg_n : (n • D).degree ≤ 0 := by
        rw [map_nsmul, nsmul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle
      exact div_le_div_of_nonneg_right (gilletSouleH0_le_zero_of_degree_nonpos hdeg_n) hn_pos.le
  · rw [max_eq_right hpos.le]
    refine (tendsto_gilletSouleChi_nsmul_div_atTop D).congr' ?_
    let N₀ : ℕ := ⌊2 * arakelovGenus K / D.degree⌋₊ + 1
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hgt : 2 * arakelovGenus K < (n • D).degree := by
      rw [map_nsmul, nsmul_eq_mul]
      have hlt_N0 : 2 * arakelovGenus K / D.degree < (N₀ : ℝ) := by
        dsimp only [N₀]
        push_cast
        exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hpos).mp (hlt_N0.trans_le (by exact_mod_cast hn))
    rw [gilletSouleChi_def, gilletSouleH1_eq_zero_of_two_mul_arakelovGenus_lt_degree hgt, sub_zero]

end ArithmeticRiemannRochAndAsymptotics

section RationalWitnesses

private lemma mem_one_fractionalIdeal_rat_iff (q : ℚ) :
    q ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ n : ℤ, (n : ℚ) = q := by
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp hq
    exact ⟨Rat.ringOfIntegersEquiv a, (Rat.ringOfIntegersEquiv_apply_coe a).trans ha⟩
  · rintro ⟨n, rfl⟩
    exact (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr
      ⟨Rat.ringOfIntegersEquiv.symm n, Rat.ringOfIntegersEquiv_symm_apply_coe n⟩

private lemma infinitePlace_rat_intCast (w : InfinitePlace ℚ) (n : ℤ) :
    w (n : ℚ) = |(n : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

private lemma globalSections_ofInfinite_rat_eq_three_elem {c : ℝ} (hc0 : 0 ≤ c)
    (hc2 : Real.exp c < 2) :
    (ofInfinite fun _ : InfinitePlace ℚ ↦ c).globalSections =
      (({(-1 : ℚ), 0, 1} : Finset ℚ) : Set ℚ) := by
  ext q
  simp only [mem_globalSections, fractionalIdeal_ofInfinite, Units.val_one,
    mem_one_fractionalIdeal_rat_iff, archNormAt_def, ofInfinite_infPart, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, harch⟩
    have hw := harch Rat.infinitePlace
    rw [infinitePlace_rat_intCast] at hw
    have habs_le : |(n : ℝ)| ≤ Real.exp c := by
      have hmul := mul_le_mul_of_nonneg_right hw (Real.exp_nonneg c)
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    have hn_bounds : -2 < (n : ℝ) ∧ (n : ℝ) < 2 := abs_lt.mp (habs_le.trans_lt hc2)
    have hn_int : -2 < n ∧ n < 2 := ⟨by exact_mod_cast hn_bounds.1, by exact_mod_cast hn_bounds.2⟩
    have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hn_cases with rfl | rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by norm_num))
  · intro hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨⟨-1, by norm_num⟩, fun w ↦ ?_⟩
      have hw : w (-1 : ℚ) = 1 := by
        rw [← InfinitePlace.norm_embedding_eq, map_neg, _root_.norm_neg,
          InfinitePlace.norm_embedding_eq, map_one]
      rw [hw, one_mul]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · exact ⟨⟨0, by norm_num⟩, fun _ ↦ by simp⟩
    · refine ⟨⟨1, by norm_num⟩, fun w ↦ ?_⟩
      rw [map_one, one_mul]
      exact Real.exp_le_one_iff.mpr (by linarith)

private lemma natCard_globalSections_ofInfinite_rat_eq_three {c : ℝ} (hc0 : 0 ≤ c)
    (hc2 : Real.exp c < 2) :
    Nat.card (ofInfinite fun _ : InfinitePlace ℚ ↦ c).globalSections = 3 := by
  rw [Nat.card_coe_set_eq, globalSections_ofInfinite_rat_eq_three_elem hc0 hc2,
    Set.ncard_coe_finset]
  decide

private lemma exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (1 / 4 : ℝ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- Over $\mathbb{Q}$, $h^0_{\mathrm{GS}}(0) = \log 3$, as $H^0_{\mathrm{Ar}}(0) = \{-1,0,1\}$. -/
@[simp, grind =] theorem gilletSouleH0_zero_rat :
    (0 : ArakelovDivisor ℚ).gilletSouleH0 = Real.log 3 := by
  have h0eq : (0 : ArakelovDivisor ℚ) = ofInfinite fun _ : InfinitePlace ℚ ↦ (0 : ℝ) := by
    ext p
    · rfl
    · rfl
  rw [h0eq, gilletSouleH0_def, natCard_globalSections_ofInfinite_rat_eq_three le_rfl (by simp)]
  norm_num

/-- Over $\mathbb{Q}$, $h^1_{\mathrm{GS}}(0) = \log 3$. -/
@[simp, grind =] theorem gilletSouleH1_zero_rat :
    (0 : ArakelovDivisor ℚ).gilletSouleH1 = Real.log 3 := by
  rw [gilletSouleH1_def, canonicalDivisor_rat, sub_zero, gilletSouleH0_zero_rat]

/-- Over $\mathbb{Q}$, the Gillet–Soulé arithmetic Euler characteristic of $0$ vanishes. -/
@[simp, grind =] theorem gilletSouleChi_zero_rat : (0 : ArakelovDivisor ℚ).gilletSouleChi = 0 := by
  rw [gilletSouleChi_def, gilletSouleH1_def, canonicalDivisor_rat, sub_zero, sub_self]

/-- For $D = (0, w \mapsto 1/4)$ over $\mathbb{Q}$, $h^0_{\mathrm{GS}}(D) = \log 3$. -/
theorem gilletSouleH0_ofInfinite_quarter_rat :
    (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ)).gilletSouleH0 = Real.log 3 := by
  have hexp2 : Real.exp (1 / 4 : ℝ) < 2 := by linarith [exp_quarter_le_four_thirds]
  rw [gilletSouleH0_def, natCard_globalSections_ofInfinite_rat_eq_three (by norm_num) hexp2]
  norm_num

/-- For $D = (0, w \mapsto 1/4)$ over $\mathbb{Q}$, $h^1_{\mathrm{GS}}(D) = 0$. -/
theorem gilletSouleH1_ofInfinite_quarter_rat :
    (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ)).gilletSouleH1 = 0 := by
  apply gilletSouleH1_eq_zero_of_two_mul_arakelovGenus_lt_degree
  rw [arakelovGenus_rat, degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]
  norm_num

/-- For $D = (0, w \mapsto 1/4)$ over $\mathbb{Q}$, $\widehat{\chi}_{\mathrm{GS}}(D) = \log 3$. -/
theorem gilletSouleChi_ofInfinite_quarter_rat :
    (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ)).gilletSouleChi = Real.log 3 := by
  rw [gilletSouleChi_def, gilletSouleH0_ofInfinite_quarter_rat,
    gilletSouleH1_ofInfinite_quarter_rat, sub_zero]

/-- **Sharpness Witness**: for $D = (0, w \mapsto 1/4)$ over $\mathbb{Q}$,
$\widehat{\chi}_{\mathrm{GS}}(D) = \log 3 \ne 1/4 = \widehat{\deg}(D)$. -/
theorem gilletSouleChi_ofInfinite_quarter_rat_ne_degree :
    (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ)).gilletSouleChi ≠
      (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ)).degree := by
  have hdeg : (ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ)).degree = 1 / 4 := by
    rw [degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
      Module.finrank_self, Nat.cast_one, one_mul]
  rw [gilletSouleChi_ofInfinite_quarter_rat, hdeg]
  intro heq
  have hexp := congrArg Real.exp heq
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
  linarith [exp_quarter_le_four_thirds]

/-- Existence of $D \in \mathrm{Div}_{\mathrm{Ar}}(\mathbb{Q})$ with
$\widehat{\chi}_{\mathrm{GS}}(D) \ne \widehat{\deg}(D) - g_{\mathbb{Q}}$. -/
theorem exists_gilletSouleChi_ne_degree_sub_genus_rat :
    ∃ D : ArakelovDivisor ℚ, D.gilletSouleChi ≠ D.degree - arakelovGenus ℚ := by
  refine ⟨ofInfinite fun _ : InfinitePlace ℚ ↦ (1 / 4 : ℝ), ?_⟩
  rw [arakelovGenus_rat, sub_zero]
  exact gilletSouleChi_ofInfinite_quarter_rat_ne_degree

end RationalWitnesses

end ArakelovDivisor

namespace ArakelovClassGroup

section ClassGroupDescent

variable {K : Type*} [Field K] [NumberField K]

/-- Gillet–Soulé zeroth cohomology invariant on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def gilletSouleH0 (x : ArakelovClassGroup K) : ℝ :=
  Quotient.liftOn' x ArakelovDivisor.gilletSouleH0 fun D E hDE ↦ by
    have hneg : -D + E ∈ ArakelovDivisor.principalSubgroup K :=
      (QuotientAddGroup.leftRel_apply (s := ArakelovDivisor.principalSubgroup K)).mp hDE
    have hmem : D - E ∈ ArakelovDivisor.principalSubgroup K := by
      simpa [sub_eq_add_neg, add_comm] using (ArakelovDivisor.principalSubgroup K).neg_mem hneg
    exact ArakelovDivisor.gilletSouleH0_eq_of_sub_mem_range hmem

/-- Evaluation of the descended $h^0_{\mathrm{GS}}$ on a divisor class. -/
@[simp, grind =] lemma gilletSouleH0_mk (D : ArakelovDivisor K) :
    (mk D).gilletSouleH0 = D.gilletSouleH0 := rfl

/-- Gillet–Soulé first cohomology invariant on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def gilletSouleH1 (x : ArakelovClassGroup K) : ℝ :=
  (canonicalClass K - x).gilletSouleH0

/-- Definitional unfolding of `ArakelovClassGroup.gilletSouleH1`. -/
lemma gilletSouleH1_def (x : ArakelovClassGroup K) :
    x.gilletSouleH1 = (canonicalClass K - x).gilletSouleH0 := rfl

/-- Evaluation of the descended $h^1_{\mathrm{GS}}$ on a divisor class. -/
@[simp, grind =] lemma gilletSouleH1_mk (D : ArakelovDivisor K) :
    (mk D).gilletSouleH1 = D.gilletSouleH1 := by
  rw [gilletSouleH1_def, canonicalClass_def, ← map_sub, gilletSouleH0_mk,
    ArakelovDivisor.gilletSouleH1_def]

/-- Gillet–Soulé arithmetic Euler characteristic on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def gilletSouleChi (x : ArakelovClassGroup K) : ℝ := x.gilletSouleH0 - x.gilletSouleH1

/-- Definitional unfolding of `ArakelovClassGroup.gilletSouleChi`. -/
lemma gilletSouleChi_def (x : ArakelovClassGroup K) :
    x.gilletSouleChi = x.gilletSouleH0 - x.gilletSouleH1 := rfl

/-- Evaluation of the descended $\widehat{\chi}_{\mathrm{GS}}$ on a divisor class. -/
@[simp, grind =] lemma gilletSouleChi_mk (D : ArakelovDivisor K) :
    (mk D).gilletSouleChi = D.gilletSouleChi := by
  rw [gilletSouleChi_def, gilletSouleH0_mk, gilletSouleH1_mk, ArakelovDivisor.gilletSouleChi_def]

/-- Nonnegativity $0 \le h^0_{\mathrm{GS}}(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem gilletSouleH0_nonneg (x : ArakelovClassGroup K) : 0 ≤ x.gilletSouleH0 :=
  induction_on x fun D ↦ ArakelovDivisor.gilletSouleH0_nonneg D

/-- Nonnegativity $0 \le h^1_{\mathrm{GS}}(x)$ on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem gilletSouleH1_nonneg (x : ArakelovClassGroup K) : 0 ≤ x.gilletSouleH1 :=
  (canonicalClass K - x).gilletSouleH0_nonneg

/-- Serre skew-symmetry on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
@[simp, grind =] theorem gilletSouleChi_canonicalClass_sub (x : ArakelovClassGroup K) :
    (canonicalClass K - x).gilletSouleChi = -x.gilletSouleChi := by
  refine induction_on x fun D ↦ ?_
  rw [canonicalClass_def, ← map_sub, gilletSouleChi_mk, gilletSouleChi_mk,
    ArakelovDivisor.gilletSouleChi_canonicalDivisor_sub]

/-- Upper comparison $h^0_{\mathrm{GS}}(x) \le h^0_{\mathrm{Ar}}(x) + \pi [K : \mathbb{Q}]$ on
$\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem gilletSouleH0_le_h0_add_pi_finrank (x : ArakelovClassGroup K) :
    x.gilletSouleH0 ≤ x.h0 + Real.pi * (Module.finrank ℚ K : ℝ) :=
  induction_on x fun D ↦ ArakelovDivisor.gilletSouleH0_le_h0_add_pi_finrank D

/-- Lower comparison $h^0_{\mathrm{Ar}}(x) - \log C_{[K : \mathbb{Q}]} \le h^0_{\mathrm{GS}}(x)$ on
$\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem h0_sub_gilletSouleShellConst_le_gilletSouleH0 (x : ArakelovClassGroup K) :
    x.h0 - gilletSouleShellConst (Module.finrank ℚ K) ≤ x.gilletSouleH0 :=
  induction_on x fun D ↦ ArakelovDivisor.h0_sub_gilletSouleShellConst_le_gilletSouleH0 D

/-- Gillet–Soulé arithmetic Riemann–Roch on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem abs_gilletSouleChi_sub_le (x : ArakelovClassGroup K) :
    |x.gilletSouleChi - (x.degree - arakelovGenus K)| ≤ gilletSouleErrorBound K := by
  refine induction_on x fun D ↦ ?_
  rw [gilletSouleChi_mk, degree_mk]
  exact ArakelovDivisor.abs_gilletSouleChi_sub_le D

/-- Expanded-sum form of Gillet–Soulé Riemann–Roch on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem abs_gilletSouleChi_sub_degree_add_genus_le (x : ArakelovClassGroup K) :
    |x.gilletSouleChi - x.degree + arakelovGenus K| ≤ gilletSouleErrorBound K := by
  refine induction_on x fun D ↦ ?_
  rw [gilletSouleChi_mk, degree_mk]
  exact ArakelovDivisor.abs_gilletSouleChi_sub_degree_add_genus_le D

end ClassGroupDescent

section ClassGroupRationals

/-- Over $\mathbb{Q}$, $\widehat{\chi}_{\mathrm{GS}}(0) = 0$ on $\widehat{\mathrm{Pic}}$. -/
@[simp, grind =] theorem gilletSouleChi_zero_rat :
    (0 : ArakelovClassGroup ℚ).gilletSouleChi = 0 := by
  rw [← map_zero mk, gilletSouleChi_mk, ArakelovDivisor.gilletSouleChi_zero_rat]

/-- Existence of $x \in \widehat{\mathrm{Pic}}(\mathbb{Z})$ with
$\widehat{\chi}_{\mathrm{GS}}(x) \ne \widehat{\deg}(x) - g_{\mathbb{Q}}$. -/
theorem exists_gilletSouleChi_ne_degree_sub_genus_rat :
    ∃ x : ArakelovClassGroup ℚ, x.gilletSouleChi ≠ x.degree - arakelovGenus ℚ := by
  obtain ⟨D, hD⟩ := ArakelovDivisor.exists_gilletSouleChi_ne_degree_sub_genus_rat
  exact ⟨mk D, by rwa [gilletSouleChi_mk, degree_mk]⟩

end ClassGroupRationals

end ArakelovClassGroup

end NumberField
