module

public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.ArchimedeanRankOne
public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.ClassicalRootWitnesses
public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.HeisenbergUnipotent
public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.NonarchimedeanRankOne
public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.UnitaryRankOne
public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.WeylInversionCocycle

@[expose] public section

/-!
# Global Gindikin–Karpelevich Product Formula and Rank-One-to-Higher-Rank Synthesis

This headline module synthesizes the six local, root-theoretic, and global sub-pillars of the
Gindikin–Karpelevich product formula (Gindikin & Karpelevich 1962, Langlands 1971, Lai 1980,
Casselman 1980):

1. **Nonarchimedean Rank-One Haar Integrals (`Nonarchimedean`)**: Iwasawa decomposition and
   additive Haar integration on $\mathrm{SL}_2(K)$ over nonarchimedean local fields, evaluating
   to $(1 - q^{-(s + 1)}) / (1 - q^{-s})$.
2. **Archimedean Rank-One Integrals & Plancherel Measure (`Archimedean`)**: real and complex
   Bochner integrals on $\mathrm{SL}_2(\mathbb{R}) / \mathrm{SO}(2)$ and
   $\mathrm{SL}_2(\mathbb{C}) / \mathrm{SU}(2)$ evaluating to $\Gamma_{\mathbb{R}}(s) /
   \Gamma_{\mathbb{R}}(s + 1)$ and $\Gamma_{\mathbb{C}}(s) / \Gamma_{\mathbb{C}}(s + 1)$, together
   with the Harish-Chandra spherical Plancherel density on $\mathrm{Re}(s) = 0$.
3. **Quasi-Split $\mathrm{SU}(2, 1)$ Two-Step $BC_1$ Integrals (`UnitaryRankOne`)**: non-abelian
   Heisenberg unipotent radical and Lai–Shahidi two-step Euler factor product
   $(L(s, r_1) / L(s + 1, r_1)) (L(2s, r_2) / L(2s + 1, r_2))$.
4. **Weyl Inversion Combinatorics & Normalized Intertwining Cocycles (`WeylCocycle`)**: reduced-word
   multiplicative $1$-cocycle of `gkWeylProduct` and unconditional full-group cocycle of
   `normalizedIntertwining` across $s_i^2 = 1$ cancellations.
5. **Classical Root Systems & Global Euler Products (`ClassicalRoots`)**: types $A_n, B_n, C_n,
   D_n$ Gindikin–Karpelevich products and global completed zeta / Dirichlet $L$-function ratios.

## Main Synthesized Results

* `padicRankOneIntertwining` and `padicRankOneIntertwining_eq_eulerQuotient`: genuine $p$-adic
  additive
  Haar Bochner integral on $\mathrm{SL}_2(\mathbb{Q}_p)$ and its evaluation
  $(1 - p^{-(s + 1)}) / (1 - p^{-s})$ for $\mathrm{Re}(s) > 0$.
* `archimedeanRankOneIntertwining` and `adelicSL2IntertwiningScalar`: global adelic
  $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ intertwining product uniting the real Lebesgue Bochner
  integral at $\infty$ with the infinite product over all primes $p$ of the $p$-adic Haar Bochner
  integrals.
* `hasProd_padicRankOneIntertwining` and `adelicSL2IntertwiningScalar_eq_completedZeta_div`:
  for $\mathrm{Re}(s) > 1$, the infinite product of the local $p$-adic Haar integrals converges to
  $\zeta(s) / \zeta(s + 1)$ and the full adelic integral-product equals
  $\Lambda(s) / \Lambda(s + 1) \neq 0$.
* `archimedeanRankOneIntertwining_mul_shift_eq_complexBigCell`: archimedean duplication bridge
  identifying the product of shifted $\mathrm{SL}_2(\mathbb{R})$ intertwining integrals at $s$ and
  $s + 1$ with the 2D $\mathrm{SL}_2(\mathbb{C})$ big-cell integral $2\pi / s$.
* `padicWeylIntertwiningProduct_longest_eq` and `padicWeylIntertwiningProduct_mul`: root-pairing
  Weyl-inversion bridge expressing higher-rank unramified intertwining eigenvalues as products of
  genuine rank-one $\mathrm{SL}_2(\mathbb{Q}_p)$ Haar integrals over $\Phi^+(w)$.
* `su21PadicTwoStepIntegral_ne_splitRankOne`: strict separation between the quasi-split $BC_1$
  two-step $\mathrm{SU}(2, 1)(\mathbb{Q}_p)$ Haar integral and the split $A_1$ truncation.
* `adelicSL2IntertwiningScalar_two_eq` and `exists_global_gindikinKarpelevich_witness`: explicit
  special-value witness at $s = 2$ alongside compiled boundary sharpness at $s = 0$ (local Haar
  non-integrability), $s = 1$ (global Euler product divergence), and $s_0^2 = 1$ (unnormalized
  cocycle failure).
-/

open MeasureTheory Complex Filter
open scoped Topology

namespace AutomorphicForm.GindikinKarpelevich

/-! ### Section 1: Local Rank-One Archimedean and $p$-Adic Intertwining Integrals -/

/-- The real archimedean rank-one intertwining Bochner integral
$\int_{\mathbb{R}} f_\infty(w_0 n(x), s)\, \mathrm{d}x$ on
$\mathrm{SL}_2(\mathbb{R}) / \mathrm{SO}(2)$. -/
noncomputable def archimedeanRankOneIntertwining (s : ℂ) : ℂ :=
  ∫ x : ℝ,
    Archimedean.realSphericalSection s
      (Archimedean.realLongWeylSL2 * Archimedean.realUnipotentSL2 x)

/-- The complex archimedean rank-one intertwining Bochner integral
$2 \int_{\mathbb{R} \times \mathbb{R}} f_{\mathbb{C}}(w_0 n(x + i y), s)\, \mathrm{d}x\,\mathrm{d}y$
on $\mathrm{SL}_2(\mathbb{C}) / \mathrm{SU}(2)$. -/
noncomputable def complexRankOneIntertwining (s : ℂ) : ℂ :=
  2 * ∫ p : ℝ × ℝ,
    Archimedean.complexSphericalSection s
      (Archimedean.complexLongWeylSL2 *
        Archimedean.complexUnipotentSL2 (p.1 + p.2 * Complex.I))

/-- The $p$-adic rank-one intertwining Bochner integral
$\int_{\mathbb{Q}_p} f_p(w_0 n(x_p), s)\, \mathrm{d}\mu_p(x_p)$ on $\mathrm{SL}_2(\mathbb{Q}_p)$
with respect to the self-dual additive Haar measure normalized by $\mu_p(\mathbb{Z}_p) = 1$. -/
noncomputable def padicRankOneIntertwining (p : Nat.Primes) (s : ℂ) : ℂ :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  ∫ x : ℚ_[p.1],
    Nonarchimedean.sphericalSection 1 s
      (Nonarchimedean.longWeylSL2 * Nonarchimedean.unipotentSL2 x)
    ∂(TauCeti.localAddHaar ℚ_[p.1])

/-- Bochner integrability characterization for the real rank-one intertwining integral:
the big-cell spherical integrand on $\mathrm{SL}_2(\mathbb{R})$ is Lebesgue integrable if and only
if $\mathrm{Re}(s) > 0$. -/
theorem integrable_archimedeanRankOneBigCell_iff {s : ℂ} :
    Integrable
        (fun x : ℝ ↦
          Archimedean.realSphericalSection s
            (Archimedean.realLongWeylSL2 * Archimedean.realUnipotentSL2 x))
        MeasureTheory.volume ↔
      0 < s.re :=
  Archimedean.integrable_realSphericalBigCell_iff

/-- Bochner integrability of the $p$-adic rank-one spherical integrand on
$\mathrm{SL}_2(\mathbb{Q}_p)$ whenever $\mathrm{Re}(s) > 0$. -/
theorem integrable_padicRankOneBigCell (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    let _ : Fact p.1.Prime := ⟨p.2⟩
    let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
    have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
    Integrable
      (fun x : ℚ_[p.1] ↦
        Nonarchimedean.sphericalSection 1 s
          (Nonarchimedean.longWeylSL2 * Nonarchimedean.unipotentSL2 x))
      (TauCeti.localAddHaar ℚ_[p.1]) := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  exact Nonarchimedean.integrable_sphericalSection_one_longWeylSL2_mul_unipotentSL2 hs

/-- Evaluation of `archimedeanRankOneIntertwining` for $\mathrm{Re}(s) > 0$ as Deligne's
completed Gamma ratio $\Gamma_{\mathbb{R}}(s) / \Gamma_{\mathbb{R}}(s + 1)$. -/
theorem archimedeanRankOneIntertwining_eq_Gammaℝ_div {s : ℂ} (hs : 0 < s.re) :
    archimedeanRankOneIntertwining s = Complex.Gammaℝ s / Complex.Gammaℝ (s + 1) :=
  Archimedean.integral_realSphericalBigCell_eq_Gammaℝ_div hs

/-- Identification of `archimedeanRankOneIntertwining` with `Archimedean.archimedeanGKFactor`
for $\mathrm{Re}(s) > 0$. -/
theorem archimedeanRankOneIntertwining_eq_gkFactor {s : ℂ} (hs : 0 < s.re) :
    archimedeanRankOneIntertwining s = Archimedean.archimedeanGKFactor s :=
  Archimedean.integral_realSphericalBigCell_eq_archimedeanGKFactor hs

/-- Explicit value of the real rank-one intertwining Bochner integral at $s = 1$:
$\int_{\mathbb{R}} (1 + x^2)^{-1}\, \mathrm{d}x = \pi$. -/
@[simp]
theorem archimedeanRankOneIntertwining_one :
    archimedeanRankOneIntertwining 1 = Real.pi := by
  rw [archimedeanRankOneIntertwining_eq_gkFactor (by norm_num), Archimedean.archimedeanGKFactor_one]

/-- Explicit value of the real rank-one intertwining Bochner integral at $s = 2$:
$\int_{\mathbb{R}} (1 + x^2)^{-3/2}\, \mathrm{d}x = 2$. -/
@[simp]
theorem archimedeanRankOneIntertwining_two :
    archimedeanRankOneIntertwining 2 = 2 := by
  rw [archimedeanRankOneIntertwining_eq_gkFactor (by norm_num), Archimedean.archimedeanGKFactor_two]

/-- Evaluation of `complexRankOneIntertwining` for $\mathrm{Re}(s) > 0$ as both
$\Gamma_{\mathbb{C}}(s) / \Gamma_{\mathbb{C}}(s + 1)$ and $2\pi / s$. -/
theorem complexRankOneIntertwining_eq_Gammaℂ_div {s : ℂ} (hs : 0 < s.re) :
    complexRankOneIntertwining s = Complex.Gammaℂ s / Complex.Gammaℂ (s + 1) ∧
      complexRankOneIntertwining s = 2 * Real.pi / s := by
  refine ⟨Archimedean.integral_complexSphericalBigCell_eq_Gammaℂ_div hs, ?_⟩
  unfold complexRankOneIntertwining
  have hcongr :
      (fun p : ℝ × ℝ ↦
        Archimedean.complexSphericalSection s
          (Archimedean.complexLongWeylSL2 *
            Archimedean.complexUnipotentSL2 (p.1 + p.2 * Complex.I))) =
        fun p : ℝ × ℝ ↦ ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-(s + 1)) := by
    ext p
    exact Archimedean.complexSphericalSection_longWeyl_mul_unipotent s p.1 p.2
  rw [hcongr]
  exact Archimedean.integral_complexSphericalBigCell_eq_two_pi_div hs

/-- **Archimedean Duplication Bridge for Rank-One Intertwining Integrals**:
for $\mathrm{Re}(s) > 0$,
the product of the real $\mathrm{SL}_2(\mathbb{R})$ intertwining Bochner integrals at $s$ and
$s + 1$ equals the complex $\mathrm{SL}_2(\mathbb{C})$ intertwining Bochner integral $2\pi / s$. -/
theorem archimedeanRankOneIntertwining_mul_shift_eq_complexBigCell {s : ℂ} (hs : 0 < s.re) :
    archimedeanRankOneIntertwining s * archimedeanRankOneIntertwining (s + 1) =
      complexRankOneIntertwining s := by
  have hs1 : 0 < (s + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hs
    exact lt_irrefl 0 hs
  have hsn : ∀ m : ℕ, s ≠ -m := by
    intro m hm
    rw [hm, neg_re, natCast_re] at hs
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [archimedeanRankOneIntertwining_eq_gkFactor hs,
    archimedeanRankOneIntertwining_eq_gkFactor hs1,
    Archimedean.archimedeanGKFactor_mul_shift_one hs0 hsn,
    Archimedean.complexArchimedeanGKFactor_eq_two_pi_div hs0 hsn,
    (complexRankOneIntertwining_eq_Gammaℂ_div hs).2]

/-- Evaluation of the $p$-adic rank-one intertwining Bochner integral on
$\mathrm{SL}_2(\mathbb{Q}_p)$ for $\mathrm{Re}(s) > 0$ as $(1 - p^{-(s + 1)}) / (1 - p^{-s})$. -/
theorem padicRankOneIntertwining_eq_eulerQuotient (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    padicRankOneIntertwining p s =
      (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)) := by
  unfold padicRankOneIntertwining
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  exact Nonarchimedean.integral_sphericalSection_one_padic p.1 hs

/-- Agreement of the genuine $p$-adic Haar Bochner integral `padicRankOneIntertwining p s` with
`ClassicalRoots.localZetaGKFactor p s` on the local convergence half-plane $\mathrm{Re}(s) > 0$. -/
theorem padicRankOneIntertwining_eq_localZetaGKFactor (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    padicRankOneIntertwining p s = ClassicalRoots.localZetaGKFactor p s := by
  rw [padicRankOneIntertwining_eq_eulerQuotient p hs]
  rfl

/-- Explicit rational evaluation of the $2$-adic intertwining integral on
$\mathrm{SL}_2(\mathbb{Q}_2)$ at $s = 2$: $(1 - 2^{-3}) / (1 - 2^{-2}) = 7 / 6$. -/
@[simp]
theorem padicRankOneIntertwining_two_at_two :
    padicRankOneIntertwining ⟨2, Nat.prime_two⟩ 2 = (7 : ℂ) / 6 := by
  rw [padicRankOneIntertwining_eq_eulerQuotient ⟨2, Nat.prime_two⟩ (by norm_num)]
  push_cast
  rw [show -((2 : ℂ) + 1) = (-3 : ℤ) by norm_num,
    show -(2 : ℂ) = (-2 : ℤ) by norm_num,
    Complex.cpow_intCast, Complex.cpow_intCast]
  norm_num

/-! ### Section 2: Global Adelic SL(2) and GL(n) Intertwining Product -/

/-- The global adelic $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ spherical intertwining scalar,
defined
directly as the product of the real Lebesgue Bochner integral at the archimedean place and the
infinite Euler product over all primes $p$ of the $p$-adic Haar Bochner integrals. -/
noncomputable def adelicSL2IntertwiningScalar (s : ℂ) : ℂ :=
  archimedeanRankOneIntertwining s * ∏' p : Nat.Primes, padicRankOneIntertwining p s

/-- Convergence (`HasProd`) of the infinite product over all primes $p$ of the genuine $p$-adic
intertwining Haar integrals on $\mathrm{SL}_2(\mathbb{Q}_p)$ to $\zeta(s) / \zeta(s + 1)$ for
$\mathrm{Re}(s) > 1$. -/
theorem hasProd_padicRankOneIntertwining {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ padicRankOneIntertwining p s)
      (riemannZeta s / riemannZeta (s + 1)) := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hfun :
      (fun p : Nat.Primes ↦ padicRankOneIntertwining p s) =
        fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)) := by
    ext p
    exact padicRankOneIntertwining_eq_eulerQuotient p hs0
  rw [hfun]
  exact ClassicalRoots.hasProd_localZetaGKFactor hs

/-- Multipliability of the local $p$-adic intertwining Haar integrals over `Nat.Primes` for
$\mathrm{Re}(s) > 1$. -/
theorem multipliable_padicRankOneIntertwining {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : Nat.Primes ↦ padicRankOneIntertwining p s) :=
  (hasProd_padicRankOneIntertwining hs).multipliable

/-- Evaluation of the Euler product over all primes of `padicRankOneIntertwining p s` as
$\zeta(s) / \zeta(s + 1)$ for $\mathrm{Re}(s) > 1$. -/
theorem tprod_padicRankOneIntertwining {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, padicRankOneIntertwining p s) =
      riemannZeta s / riemannZeta (s + 1) :=
  (hasProd_padicRankOneIntertwining hs).tprod_eq

/-- **Global Adelic Rank-One Gindikin–Karpelevich Theorem for
$\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$**:
for $\mathrm{Re}(s) > 1$, the product of the real archimedean Bochner integral on
$\mathrm{SL}_2(\mathbb{R})$ and the convergent Euler product of $p$-adic Haar Bochner integrals on
$\mathrm{SL}_2(\mathbb{Q}_p)$ equals the completed Riemann zeta ratio
$\Lambda(s) / \Lambda(s + 1)$. -/
theorem adelicSL2IntertwiningScalar_eq_completedZeta_div {s : ℂ} (hs : 1 < s.re) :
    adelicSL2IntertwiningScalar s =
      completedRiemannZeta s / completedRiemannZeta (s + 1) := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  unfold adelicSL2IntertwiningScalar
  rw [archimedeanRankOneIntertwining_eq_Gammaℝ_div hs0]
  have hfun :
      (fun p : Nat.Primes ↦ padicRankOneIntertwining p s) =
        fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)) := by
    ext p
    exact padicRankOneIntertwining_eq_eulerQuotient p hs0
  rw [hfun]
  exact ClassicalRoots.completedRiemannZeta_ratio_eq_mul_tprod hs

/-- Non-vanishing of the global adelic $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ intertwining scalar
throughout the absolute convergence half-plane $\mathrm{Re}(s) > 1$. -/
theorem adelicSL2IntertwiningScalar_ne_zero {s : ℂ} (hs : 1 < s.re) :
    adelicSL2IntertwiningScalar s ≠ 0 := by
  have hν : ∀ i j : Fin 2, i < j → 1 < ((![s, 0] : Fin 2 → ℂ) i - (![s, 0] : Fin 2 → ℂ) j).re := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · simpa using hs
    · fin_cases j
      · exact False.elim (not_lt_of_ge (by decide) hij)
      · exact False.elim (lt_irrefl _ hij)
  rw [adelicSL2IntertwiningScalar_eq_completedZeta_div hs]
  have hgl2 := ClassicalRoots.global_typeAGKProduct_eq_completedZeta_ratio (n := 2)
    (ν := ![s, 0]) hν
  have hne2 := ClassicalRoots.global_typeAGKProduct_ne_zero (n := 2) (ν := ![s, 0]) hν
  rw [hgl2] at hne2
  have hup : ClassicalRoots.upperPairs 2 = {(0, 1)} := by decide
  rw [hup, Finset.prod_singleton] at hne2
  simpa using hne2

/-- Global minimal-parabolic $\mathrm{GL}_n(\mathbb{A}_{\mathbb{Q}})$ intertwining scalar
expressed directly as a product over positive root pairs $r = (i, j) \in \Phi^+(A_{n - 1})$ of the
adelic rank-one intertwining scalars `adelicSL2IntertwiningScalar (ν i - ν j)`. -/
noncomputable def adelicGLnMinimalIntertwining {n : ℕ} (ν : Fin n → ℂ) : ℂ :=
  ∏ r ∈ ClassicalRoots.upperPairs n, adelicSL2IntertwiningScalar (ν r.1 - ν r.2)

/-- **Higher-Rank Minimal-Parabolic Global Gindikin–Karpelevich Theorem for
$\mathrm{GL}_n(\mathbb{A}_{\mathbb{Q}})$**: in the Godement–Weyl convergence chamber
$\mathrm{Re}(\nu_i - \nu_j) > 1$ ($i < j$), the product of rank-one adelic intertwining scalars
equals both the global type-$A_{n - 1}$ Euler product and the product of completed zeta ratios, and
is non-zero. -/
theorem adelicGLnMinimalIntertwining_eq_globalTypeA {n : ℕ} {ν : Fin n → ℂ}
    (hν : ∀ i j : Fin n, i < j → 1 < (ν i - ν j).re) :
    adelicGLnMinimalIntertwining ν =
        ClassicalRoots.archimedeanTypeAGKProduct ν *
          (∏' p : Nat.Primes,
            ClassicalRoots.typeAGKProduct (p : ℂ) (fun i ↦ (p : ℂ) ^ (-ν i))) ∧
      adelicGLnMinimalIntertwining ν =
        (∏ r ∈ ClassicalRoots.upperPairs n,
          completedRiemannZeta (ν r.1 - ν r.2) /
            completedRiemannZeta (ν r.1 - ν r.2 + 1)) ∧
      adelicGLnMinimalIntertwining ν ≠ 0 := by
  have hprod :
      adelicGLnMinimalIntertwining ν =
        ∏ r ∈ ClassicalRoots.upperPairs n,
          completedRiemannZeta (ν r.1 - ν r.2) /
            completedRiemannZeta (ν r.1 - ν r.2 + 1) := by
    unfold adelicGLnMinimalIntertwining
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hij : r.1 < r.2 := (ClassicalRoots.mem_upperPairs.mp hr)
    exact adelicSL2IntertwiningScalar_eq_completedZeta_div (hν r.1 r.2 hij)
  have htypeA := ClassicalRoots.global_typeAGKProduct_eq_completedZeta_ratio hν
  have hne := ClassicalRoots.global_typeAGKProduct_ne_zero hν
  refine ⟨hprod.trans htypeA.symm, hprod, ?_⟩
  rw [hprod, ← htypeA]
  exact hne

/-! ### Section 3: Root-Pairing Weyl Cocycle Bridge and Split vs. Quasi-Split $BC_1$ Comparison -/

/-- Root-indexed $p$-adic Gindikin–Karpelevich factor feeding `WeylCocycle.unramifiedEulerQuotient`
with constant inverse residue cardinality $q_\alpha^{-1} = p^{-1}$. -/
noncomputable def padicRootEulerFactor (ι : Type*) (p : Nat.Primes) : ι → ℂ → ℂ :=
  WeylCocycle.unramifiedEulerQuotient (fun _ ↦ (p : ℂ)⁻¹)

/-- At $z = p^{-s}$ with $\mathrm{Re}(s) > 0$, the abstract root factor
`padicRootEulerFactor ι p α ((p : ℂ) ^ (-s))` coincides identically with the genuine $p$-adic
additive Haar integral `padicRankOneIntertwining p s` on $\mathrm{SL}_2(\mathbb{Q}_p)$. -/
theorem padicRootEulerFactor_cpow_eq_intertwining {ι : Type*} (p : Nat.Primes) (α : ι)
    {s : ℂ} (hs : 0 < s.re) :
    padicRootEulerFactor ι p α ((p : ℂ) ^ (-s)) = padicRankOneIntertwining p s := by
  rw [padicRankOneIntertwining_eq_eulerQuotient p hs]
  change (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)) = _
  have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr p.2.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hmul : (p : ℂ)⁻¹ * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-(s + 1)) := by
    have hinv : (p : ℂ)⁻¹ = (p : ℂ) ^ (-1 : ℂ) := (Complex.cpow_neg_one (p : ℂ)).symm
    have hp_ofReal_ne : ((p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [hinv, ← Complex.ofReal_natCast, ← Complex.cpow_add _ _ hp_ofReal_ne]
    rw [Complex.ofReal_natCast]
    exact congrArg ((p : ℂ) ^ ·) (by ring)
  rw [hmul]

/-- Weyl-inversion Gindikin–Karpelevich product over `WeylCocycle.weylInversionFinset P b w`
built from `padicRootEulerFactor ι p`. -/
noncomputable def padicWeylIntertwiningProduct {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    (p : Nat.Primes) (evalCoroot : X → ι → ℂ) (w : P.weylGroup) (χ : X) : ℂ :=
  WeylCocycle.gkWeylProduct P b (padicRootEulerFactor ι p) evalCoroot w χ

/-- Multiplicative $1$-cocycle law for `padicWeylIntertwiningProduct` across every non-cancelling
pair $(w_1, w_2)$ in `P.weylGroup`. -/
theorem padicWeylIntertwiningProduct_mul {ι R M N X : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    [MulAction P.weylGroup X] (p : Nat.Primes) (evalCoroot : X → ι → ℂ)
    (heval : ∀ (g : P.weylGroup) (θ : X) (α : ι),
      evalCoroot (g • θ) α = evalCoroot θ (P.weylGroupToPerm g⁻¹ α))
    {w₁ w₂ : P.weylGroup} (χ : X)
    (hnocancel : ∀ α ∈ WeylCocycle.weylInversionFinset P b w₂,
      ¬ b.IsPos (P.weylGroupToPerm (w₁ * w₂) α)) :
    padicWeylIntertwiningProduct P b p evalCoroot (w₁ * w₂) χ =
      padicWeylIntertwiningProduct P b p evalCoroot w₁ (w₂ • χ) *
        padicWeylIntertwiningProduct P b p evalCoroot w₂ χ := by
  exact WeylCocycle.gkWeylProduct_mul P b (padicRootEulerFactor ι p) evalCoroot heval
    (fun _ _ _ ↦ rfl) χ hnocancel

/-- **Root-Pairing-to-Haar-Integral Synthesis**: at any longest Weyl element $w_0$ inverting all
positive roots in `posRootFinset P b`, when $\mathrm{eval}(\chi, \alpha) = p^{-s_\alpha}$ with
$\mathrm{Re}(s_\alpha) > 0$, `padicWeylIntertwiningProduct` equals the product over all positive
roots $\alpha \in \Phi^+(P, b)$ of the rank-one $\mathrm{SL}_2(\mathbb{Q}_p)$ Haar Bochner integrals
`padicRankOneIntertwining p (s α)`. -/
theorem padicWeylIntertwiningProduct_longest_eq_prod_intertwining
    {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [DecidablePred b.IsPos]
    (p : Nat.Primes) {w₀ : P.weylGroup}
    (hw₀ : ∀ α ∈ WeylCocycle.posRootFinset P b, ¬ b.IsPos (P.weylGroupToPerm w₀ α))
    (s : ι → ℂ) (hs : ∀ α ∈ WeylCocycle.posRootFinset P b, 0 < (s α).re) :
    padicWeylIntertwiningProduct P b p (fun (_ : Unit) α ↦ (p : ℂ) ^ (-s α)) w₀ () =
      ∏ α ∈ WeylCocycle.posRootFinset P b, padicRankOneIntertwining p (s α) := by
  unfold padicWeylIntertwiningProduct
  rw [WeylCocycle.gkWeylProduct_of_longest P b _ _ hw₀ ()]
  refine Finset.prod_congr rfl fun α hα ↦ ?_
  exact padicRootEulerFactor_cpow_eq_intertwining p α (hs α hα)

/-- Quasi-split $\mathrm{SU}(2, 1)(\mathbb{Q}_p)$ two-step $BC_1$ Haar Bochner integral on
$\mathbb{Q}_p^2 \times \mathbb{Q}_p^1$ at Satake parameter $z$. -/
noncomputable def su21PadicIntertwiningIntegral (p : Nat.Primes) (z : ℂ) : ℂ :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  ∫ x, (-(p : ℂ) ^ (-2 : ℤ) * z) ^
      UnitaryRankOne.twoStepShellIndex ℚ_[p.1] 1 1 x
    ∂(UnitaryRankOne.twoStepHaar ℚ_[p.1] 1 1)

/-- **Split vs. Quasi-Split $BC_1$ Gindikin–Karpelevich Synthesis**: for $\|z\| < 1$, the
$\mathrm{SU}(2, 1)(\mathbb{Q}_p)$ two-step Heisenberg Haar integral evaluates to the Lai–Shahidi
$BC_1$ rational product $(1 - p^{-1} z)(1 + p^{-2} z) / (1 - z^2)$, and whenever $z \neq 0$ it is
strictly distinct from the quadratic height-$1$-only truncation $(1 - p^{-2} (-z)) / (1 - (-z))$. -/
theorem su21PadicIntertwiningIntegral_eq_and_ne_r1_only (p : Nat.Primes) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    su21PadicIntertwiningIntegral p z =
        (1 - (p : ℂ) ^ (-1 : ℤ) * z) * (1 + (p : ℂ) ^ (-2 : ℤ) * z) / (1 - z ^ 2) ∧
      su21PadicIntertwiningIntegral p z ≠
        (1 - (p : ℂ) ^ (-2 : ℤ) * (-z)) / (1 - (-z)) := by
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  have heval :
      su21PadicIntertwiningIntegral p z =
        (1 - (p : ℂ) ^ (-1 : ℤ) * z) * (1 + (p : ℂ) ^ (-2 : ℤ) * z) / (1 - z ^ 2) :=
    UnitaryRankOne.integral_su21_padic p.1 hz1
  refine ⟨heval, ?_⟩
  rw [heval]
  have hp1 : (1 : ℝ) < p.1 := by exact_mod_cast p.2.one_lt
  have hbc :
      (1 - (p : ℂ) ^ (-1 : ℤ) * z) * (1 + (p : ℂ) ^ (-2 : ℤ) * z) / (1 - z ^ 2) =
        UnitaryRankOne.bc1Factor (p.1 : ℝ) 1 1 z := by
    rw [UnitaryRankOne.bc1Factor_def, Complex.ofReal_natCast]
    norm_num
  rw [hbc]
  have hneg0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hneg1 : ‖-z‖ < 1 := by simpa using hz1
  have hne := UnitaryRankOne.not_bc1_su21_eq_r1_only hp1 hneg0 hneg1
  rw [neg_neg, Complex.ofReal_natCast] at hne
  exact hne

/-! ### Section 4: Special Values, Multi-Regime Sharpness, and Joint Synthesis Witness -/

section SpecialValues

attribute [local instance] Classical.propDecidable

/-- Exact special-value synthesis at $s = 2$:
* the real Bochner integral is `archimedeanRankOneIntertwining 2 = 2`,
* the infinite Euler product of $p$-adic Haar integrals is $\pi^2 / (6 \zeta(3))$, and
* the global adelic product is $(\pi / 6) / \Lambda(3) \neq 0$. -/
theorem adelicSL2IntertwiningScalar_two_eq :
    archimedeanRankOneIntertwining 2 = 2 ∧
      (∏' p : Nat.Primes, padicRankOneIntertwining p 2) =
        (Real.pi : ℂ) ^ 2 / (6 * riemannZeta 3) ∧
      adelicSL2IntertwiningScalar 2 =
        ((Real.pi : ℂ) / 6) / completedRiemannZeta 3 ∧
      adelicSL2IntertwiningScalar 2 ≠ 0 := by
  have hs2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hs0 : (0 : ℝ) < (2 : ℂ).re := by norm_num
  have htprod :
      (∏' p : Nat.Primes, padicRankOneIntertwining p 2) =
        (Real.pi : ℂ) ^ 2 / (6 * riemannZeta 3) := by
    have hfun :
        (fun p : Nat.Primes ↦ padicRankOneIntertwining p 2) =
          fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-3 : ℂ)) / (1 - (p : ℂ) ^ (-2 : ℂ)) := by
      ext p
      rw [padicRankOneIntertwining_eq_eulerQuotient p hs0]
      norm_num
    rw [hfun]
    exact ClassicalRoots.tprod_localZetaGKFactor_two
  refine ⟨archimedeanRankOneIntertwining_two, htprod, ?_,
    adelicSL2IntertwiningScalar_ne_zero hs2⟩
  rw [adelicSL2IntertwiningScalar_eq_completedZeta_div hs2,
    ClassicalRoots.completedRiemannZeta_two_eq]
  norm_num

/-- **Multi-Regime Boundary Sharpness for the Gindikin–Karpelevich Formula**:
1. (*Local $s = 0$ divergence*): neither the real big-cell spherical integrand on
   $\mathrm{SL}_2(\mathbb{R})$ nor the $2$-adic spherical integrand on $\mathrm{SL}_2(\mathbb{Q}_2)$
   is Bochner integrable at $s = 0$,
2. (*Global $s = 1$ Euler product divergence*): although every local factor at $s = 1$ is
   convergent ($\mathrm{Re}(1) > 0$), the infinite product `padicRankOneIntertwining · 1` is not
   multipliable over `Nat.Primes`, and $\Lambda(s) / \Lambda(s + 1)$ has no finite limit at $s = 1$,
3. (*Length-reducing reflection sharpness*): the unnormalized `gkWeylProduct` fails the
   unconditional cocycle equation on $A_1$ when $s_0^2 = 1$ cancels positive inversions. -/
theorem gindikinKarpelevich_multi_regime_sharpness :
    (¬ Integrable
        (fun x : ℝ ↦
          Archimedean.realSphericalSection 0
            (Archimedean.realLongWeylSL2 * Archimedean.realUnipotentSL2 x))
        MeasureTheory.volume) ∧
      (let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
       let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
       have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
       ¬ Integrable
          (fun x : ℚ_[2] ↦
            Nonarchimedean.sphericalSection 1 0
              (Nonarchimedean.longWeylSL2 * Nonarchimedean.unipotentSL2 x))
          (TauCeti.localAddHaar ℚ_[2])) ∧
      (¬ Multipliable (fun p : Nat.Primes ↦ padicRankOneIntertwining p 1)) ∧
      (¬ ∃ L : ℂ,
        Tendsto (fun s : ℂ ↦ completedRiemannZeta s / completedRiemannZeta (s + 1))
          (𝓝[≠] 1) (𝓝 L)) ∧
      (¬ ∀ (w₁ w₂ : WeylCocycle.sl2RootPairing.weylGroup) (χ : Fin 1 → ℤ),
        WeylCocycle.gkWeylProduct WeylCocycle.sl2RootPairing WeylCocycle.sl2Base
            (WeylCocycle.unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
            (WeylCocycle.weightZPowCorootEval WeylCocycle.sl2RootPairing (1 / 2 : ℂ))
            (w₁ * w₂) χ =
          WeylCocycle.gkWeylProduct WeylCocycle.sl2RootPairing WeylCocycle.sl2Base
              (WeylCocycle.unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
              (WeylCocycle.weightZPowCorootEval WeylCocycle.sl2RootPairing (1 / 2 : ℂ))
              w₁ (w₂ • χ) *
            WeylCocycle.gkWeylProduct WeylCocycle.sl2RootPairing WeylCocycle.sl2Base
              (WeylCocycle.unramifiedEulerQuotient (fun _ ↦ (1 / 3 : ℂ)))
              (WeylCocycle.weightZPowCorootEval WeylCocycle.sl2RootPairing (1 / 2 : ℂ))
              w₂ χ) := by
  refine ⟨Archimedean.not_integrable_realSphericalBigCell_zero, ?_, ?_,
    ClassicalRoots.not_exists_tendsto_completedZeta_ratio_one,
    WeylCocycle.not_forall_gkWeylProduct_unconditional_cocycle⟩
  · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    exact Nonarchimedean.not_integrable_sphericalSection_padic_zero 2
  · have hfun :
        (fun p : Nat.Primes ↦ padicRankOneIntertwining p 1) =
          fun p : Nat.Primes ↦ ClassicalRoots.localZetaGKFactor p 1 := by
      ext p
      exact padicRankOneIntertwining_eq_localZetaGKFactor p (by norm_num)
    rw [hfun]
    exact ClassicalRoots.not_multipliable_localZetaGKFactor_one

/-- **Unconditional Joint Synthesis Witness for the Gindikin–Karpelevich Chapter Half**:
simultaneously instantiates:
1. the global $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ intertwining product at $s = 2$ and its
   duplication to $\mathrm{SL}_2(\mathbb{C})$ ($\pi$),
2. the higher-rank $\mathrm{GL}_3(\mathbb{A}_{\mathbb{Q}})$ minimal-parabolic intertwining product
   at `ClassicalRoots.gl3WeylWitness`,
3. the $3$-adic Weyl-inversion $A_2$ longest-element evaluation $275 / 81$,
4. the $2$-adic quasi-split $\mathrm{SU}(2, 1)$ two-step $BC_1$ evaluation $9 / 8 \neq 5 / 4$, and
5. Harish-Chandra Plancherel density positivity $(2\pi)^{-1} \tanh(\pi / 2) > 0$ at $t = 1$. -/
theorem exists_global_gindikinKarpelevich_witness :
    ∃ (s₀ : ℂ) (ν₃ : Fin 3 → ℂ),
      1 < s₀.re ∧
      (∀ i j : Fin 3, i < j → 1 < (ν₃ i - ν₃ j).re) ∧
      archimedeanRankOneIntertwining s₀ = 2 ∧
      padicRankOneIntertwining ⟨2, Nat.prime_two⟩ s₀ = (7 : ℂ) / 6 ∧
      adelicSL2IntertwiningScalar s₀ =
        ((Real.pi : ℂ) / 6) / completedRiemannZeta 3 ∧
      adelicSL2IntertwiningScalar s₀ ≠ 0 ∧
      adelicGLnMinimalIntertwining ν₃ ≠ 0 ∧
      padicWeylIntertwiningProduct WeylCocycle.sl3RootPairing WeylCocycle.sl3Base
          ⟨3, Nat.prime_three⟩
          (WeylCocycle.weightZPowCorootEval WeylCocycle.sl3RootPairing (1 / 2 : ℂ))
          WeylCocycle.sl3Longest (![1, 1] : Fin 2 → ℤ) = (275 / 81 : ℂ) ∧
      su21PadicIntertwiningIntegral ⟨2, Nat.prime_two⟩ (-4⁻¹ : ℂ) = (9 / 8 : ℂ) ∧
      0 < (‖Archimedean.archimedeanGKFactor (Complex.I * (1 : ℝ))‖ ^ 2)⁻¹ := by
  refine ⟨2, ClassicalRoots.gl3WeylWitness, by norm_num, ClassicalRoots.gl3WeylWitness_dominant,
    archimedeanRankOneIntertwining_two, padicRankOneIntertwining_two_at_two,
    adelicSL2IntertwiningScalar_two_eq.2.2.1, adelicSL2IntertwiningScalar_two_eq.2.2.2,
    (adelicGLnMinimalIntertwining_eq_globalTypeA ClassicalRoots.gl3WeylWitness_dominant).2.2,
    ?_, ?_, ?_⟩
  · unfold padicWeylIntertwiningProduct padicRootEulerFactor
    have hfun : (fun _ : Fin (2 * (2 + 1)) ↦ ((⟨3, Nat.prime_three⟩ : Nat.Primes) : ℂ)⁻¹) =
        fun _ ↦ (1 / 3 : ℂ) := by
      ext _
      push_cast
      norm_num
    rw [hfun]
    exact WeylCocycle.gkWeylProduct_sl3Longest_eval
  · have hz0 : (-4⁻¹ : ℂ) ≠ 0 := by norm_num
    have hz1 : ‖(-4⁻¹ : ℂ)‖ < 1 := by norm_num
    have heval := (su21PadicIntertwiningIntegral_eq_and_ne_r1_only ⟨2, Nat.prime_two⟩ hz0 hz1).1
    push_cast at heval
    rw [heval]
    norm_num
  · exact inv_pos.mpr (Archimedean.norm_sq_archimedeanGKFactor_imag_pos one_ne_zero)

end SpecialValues

end AutomorphicForm.GindikinKarpelevich

end
