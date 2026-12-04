module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.BesovRescale
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.GrohnNicolau
import PaperLib.Analysis.InnerFunctionRegularity.GarnettCarlesonContour

/-!
# Canonical Carleson Contour and Inner Function Regularity Theorems

This leaf module discharges all three classical regularity pillars for inner functions on the open
unit disc `Metric.ball (0 : ℂ) 1` unconditionally under standard Lean axioms:

1. **Garnett–Cohn Carleson contour decomposition** (`garnett_exists_carlesonContour`): every inner
   function $\Theta$ on $\mathbb{D}$ admits, at every level $\varepsilon \in (0, 1)$, an open
   sublevel region $\Omega \subseteq \mathbb{D}$ and a countable Carleson contour of radial/circular
   subarcs covering $\partial \Omega \cap \mathbb{D}$ with separated Carleson midpoints
   (Garnett 1981; Cohn 1983, 1986), via `Complex.garnett_exists_carlesonContour_of_bounded`.
2. **Verbitskiĭ–Jevtić–Girela–González–Jevtić inner Besov rescaling**
   (`ggj_memAnalyticBesovSpace_inner_rescale_iff`): for $p, q > 0$, $1 \le \alpha < t$, and
   $1 / p - 1 < \alpha$, an inner function $\Theta$ belongs to $B_\alpha^{p,q}(\mathbb{D})$ if and
   only if $\Theta \in B_{\alpha / t}^{p t, q t}(\mathbb{D})$
   (Verbitskiĭ 1984; Jevtić 1990; Girela–González–Jevtić 2011), via
   `PaperLib.Analysis.InnerFunctionRegularity.ggj_memAnalyticBesovSpace_inner_rescale_iff`.
3. **Ahern–Clark / Gröhn–Nicolau Stolz-angle derivative Hardy characterization**
   (`grohnNicolau_memDiskHardySpace_deriv_inner_iff`): for $1 / 2 < p < 1$ and $\eta > 1$, an inner
   function $\Theta$ satisfies $\Theta' \in H^p(\mathbb{D})$ if and only if $\Theta$ is a Blaschke
   product whose zero family has finite Stolz-angle zero-sum $L^p$ integral
   (Ahern–Clark 1974; Gröhn–Nicolau 2017), via
   `PaperLib.Analysis.InnerFunctionRegularity.grohnNicolau_memDiskHardySpace_deriv_inner_iff`.

## Main declarations

- `Complex.garnett_exists_carlesonContour`
- `Complex.garnett_exists_separated_carleson_subarc_family`
- `Complex.ggj_memAnalyticBesovSpace_inner_rescale_iff`
- `Complex.ggj_memAnalyticBesovSpace_inner_unit_scale_iff`
- `Complex.grohnNicolau_memDiskHardySpace_deriv_inner_iff`
- `Complex.grohnNicolau_exists_blaschkeProduct_of_memDiskHardySpace_deriv`
- `Complex.grohnNicolau_stolzAngleZeroSumIntegral_iff_of_gt_one`
-/

public section

namespace Complex

open scoped ENNReal

/-! ### 1. Garnett–Cohn Carleson Contour Theorem and Corollary -/

/-- **Garnett–Cohn Carleson Contour Decomposition**: for every inner function $\Theta$ on the open
unit disc $\mathbb{D}$ and every level $\varepsilon \in (0, 1)$, there exist a countable index type
$\iota$, a family $I : \iota \to \mathrm{DiskCarlesonSubarc}$ of radial/circular subarcs in
$\mathbb{D}$ with pairwise disjoint open arcs and separated Carleson midpoints, and an open
sublevel region $\Omega \subseteq \mathbb{D}$ forming a Garnett–Cohn Carleson contour for $\Theta$
at level $\varepsilon$.

Proved under standard Lean axioms via `Complex.garnett_exists_carlesonContour_of_bounded`.

References: J. B. Garnett (1981; rev. 1st ed. Springer 2007), *Bounded Analytic Functions*,
Ch. VIII, §5, Theorem 5.1; W. S. Cohn (1983), On the $H^p$ classes of derivatives of functions
orthogonal to invariant subspaces, *Michigan Math. J.* 30, no. 2, 221–229; W. S. Cohn (1986),
Radial limits and star invariant subspaces of bounded mean oscillation, *Amer. J. Math.* 108,
no. 3, 719–749, Theorem 2.1. -/
theorem garnett_exists_carlesonContour {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (ι : Type) (I : ι → DiskCarlesonSubarc) (Ω : Set ℂ), IsGarnettCarlesonContour Θ ε I Ω :=
  garnett_exists_carlesonContour_of_bounded hΘ.differentiableOn (fun _ hz ↦ hΘ.norm_le_one hz)
    hε₀ hε₁

/-- **Existence of Separated Carleson Subarc Midpoints on the Sublevel Frontier**: for every inner
function $\Theta$ on $\mathbb{D}$ and every $\varepsilon \in (0, 1)$, there exist a countable
family of subarcs $(I_n)_{n \in \iota}$ in $\mathbb{D}$, an open set $\Omega \subseteq \mathbb{D}$
with $\|\Theta\| < \varepsilon$ on $\Omega$ and $\partial \Omega \cap \mathbb{D} \subseteq
\bigcup_n I_n$, and a constant $C > 0$ such that the midpoint sequence $((I_n).\mathrm{midpoint})$
is both pseudohyperbolically separated and a Carleson sequence with constant $C$. -/
theorem garnett_exists_separated_carleson_subarc_family {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (ι : Type) (_ : Countable ι) (I : ι → DiskCarlesonSubarc) (Ω : Set ℂ) (C : ℝ),
      IsOpen Ω ∧ Ω ⊆ Metric.ball 0 1 ∧ (∀ z ∈ Ω, ‖Θ z‖ < ε) ∧
        frontier Ω ∩ Metric.ball 0 1 ⊆ ⋃ n, (I n).arc ∧
        IsDiskSeparatedSequence (fun n ↦ (I n).midpoint) ∧
        0 < C ∧ IsDiskCarlesonSequence (fun n ↦ (I n).midpoint) C := by
  obtain ⟨ι, I, Ω, hΓ⟩ := garnett_exists_carlesonContour hΘ hε₀ hε₁
  rcases isGarnettCarlesonContour_iff.mp hΓ with
    ⟨hcnt, _, _, hΩ_open, hΩ_sub, _, _, ⟨_, _, hΩ_lt, _, _⟩, hfront, _, hsep, C, hC_pos, hcarl⟩
  exact ⟨ι, hcnt, I, Ω, C, hΩ_open, hΩ_sub, hΩ_lt, hfront, hsep, hC_pos, hcarl⟩

/-! ### 2. Verbitskiĭ–Jevtić–GGJ Besov Rescaling Theorem and Corollary -/

/-- **Verbitskiĭ–Jevtić–Girela–González–Jevtić Inner Besov Rescaling Theorem**: let
$0 < p, q < \infty$, $1 \le \alpha < t$, and $1 / p - 1 < \alpha$. For every inner function $\Theta$
on $\mathbb{D}$, $\Theta$ belongs to the analytic Besov space $B_\alpha^{p,q}(\mathbb{D})$ if and
only if $\Theta$ belongs to the rescaled analytic Besov space
$B_{\alpha / t}^{p t, q t}(\mathbb{D})$.

Proved under standard Lean axioms via
`PaperLib.Analysis.InnerFunctionRegularity.ggj_memAnalyticBesovSpace_inner_rescale_iff`.

References: I. È. Verbitskiĭ (1984), Inner functions, Besov spaces and multipliers, *Dokl. Akad.
Nauk SSSR* 276, no. 1, 11–14; M. Jevtić (1990), On Blaschke products in Besov spaces, *J. Math.
Anal. Appl.* 149, no. 1, 86–95; D. Girela, C. González, and M. Jevtić (2011), Inner functions
in Lipschitz, Besov, and Sobolev spaces, *Abstr. Appl. Anal.* 2011, Art. ID 626254, 26 pp.,
Lemma 3.4 and Corollary 3.6. -/
theorem ggj_memAnalyticBesovSpace_inner_rescale_iff {p q α t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα : 1 ≤ α) (ht : α < t) (hαp : 1 / p - 1 < α)
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    MemAnalyticBesovSpace Θ α p q ↔ MemAnalyticBesovSpace Θ (α / t) (p * t) (q * t) :=
  PaperLib.Analysis.InnerFunctionRegularity.ggj_memAnalyticBesovSpace_inner_rescale_iff
    hp hq hα ht hαp hΘ

/-- **Reduction of Super-Unit Inner Besov Membership to the Sub-Unit Scale $(0, 1)$**: for
$0 < p, q < \infty$, $1 \le \alpha$, $1 / p - 1 < \alpha$, and any inner function $\Theta$ on
$\mathbb{D}$, rescaling at $t = \alpha + 1$ reduces membership in $B_\alpha^{p,q}(\mathbb{D})$ to
membership in $B_{\alpha / (\alpha + 1)}^{p(\alpha + 1), q(\alpha + 1)}(\mathbb{D})$, where
$0 < \alpha / (\alpha + 1) < 1$. -/
theorem ggj_memAnalyticBesovSpace_inner_unit_scale_iff {p q α : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hα : 1 ≤ α) (hαp : 1 / p - 1 < α)
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    MemAnalyticBesovSpace Θ α p q ↔
      MemAnalyticBesovSpace Θ (α / (α + 1)) (p * (α + 1)) (q * (α + 1)) :=
  ggj_memAnalyticBesovSpace_inner_rescale_iff hp hq hα (lt_add_one α) hαp hΘ

/-! ### 3. Ahern–Clark / Gröhn–Nicolau Stolz-Angle Theorem and Corollaries -/

/-- **Ahern–Clark / Gröhn–Nicolau Derivative Hardy Characterization**: for $1 / 2 < p < 1$,
$\eta > 1$, and any inner function $\Theta$ on $\mathbb{D}$, the complex derivative $\Theta'$
belongs to the Hardy space $H^p(\mathbb{D})$ if and only if $\Theta$ is a Blaschke product on
$\mathbb{D}$ whose zero family $(z_k)_{k \in \iota}$ has finite Stolz-angle zero-sum $L^p$ integral
$\int_0^{2\pi} \left(\sum_{z_k \in \Gamma_\eta(e^{i\theta})} (1 - \|z_k\|)^{-1}\right)^p d\theta
< \infty$.

Proved under standard Lean axioms via
`PaperLib.Analysis.InnerFunctionRegularity.grohnNicolau_memDiskHardySpace_deriv_inner_iff`.

References: P. R. Ahern and D. N. Clark (1974), On inner functions with $H^p$-derivative,
*Michigan Math. J.* 21, 115–127; J. Gröhn and A. Nicolau (2017), Inner functions in certain
Hardy–Sobolev spaces, *J. Funct. Anal.* 272, 2463–2486, Theorem 1. -/
theorem grohnNicolau_memDiskHardySpace_deriv_inner_iff {p η : ℝ}
    (hp₁ : 1 / 2 < p) (hp₂ : p < 1) (hη : 1 < η)
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    MemDiskHardySpace (deriv Θ) p ↔
      ∃ (ι : Type) (z : ι → ℂ),
        IsDiskBlaschkeProductWithZeros Θ z ∧ stolzAngleZeroSumIntegral z η p < ⊤ :=
  PaperLib.Analysis.InnerFunctionRegularity.grohnNicolau_memDiskHardySpace_deriv_inner_iff
    hp₁ hp₂ hη hΘ

/-- **Ahern–Clark Blaschke-Product Deduction from $\Theta' \in H^p(\mathbb{D})$**: if
$1 / 2 < p < 1$ and $\Theta$ is an inner function on $\mathbb{D}$ whose derivative $\Theta'$
belongs to $H^p(\mathbb{D})$, then $\Theta$ has no singular inner factor and is a Blaschke product
on $\mathbb{D}$. -/
theorem grohnNicolau_exists_blaschkeProduct_of_memDiskHardySpace_deriv {p : ℝ}
    (hp₁ : 1 / 2 < p) (hp₂ : p < 1) {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ)
    (hderiv : MemDiskHardySpace (deriv Θ) p) :
    ∃ (ι : Type) (z : ι → ℂ), IsDiskBlaschkeProductWithZeros Θ z := by
  obtain ⟨ι, z, hB, _⟩ :=
    (grohnNicolau_memDiskHardySpace_deriv_inner_iff hp₁ hp₂ one_lt_two hΘ).mp hderiv
  exact ⟨ι, z, hB⟩

/-- **Aperture Independence of the Gröhn–Nicolau Stolz-Angle Condition**: for $1 / 2 < p < 1$, any
two Stolz apertures $\eta_1 > 1$ and $\eta_2 > 1$, and any inner function $\Theta$ on $\mathbb{D}$,
existence of a Blaschke zero representation of $\Theta$ with finite $\eta_1$-Stolz-angle zero-sum
$L^p$ integral is equivalent to that with aperture $\eta_2$. -/
theorem grohnNicolau_stolzAngleZeroSumIntegral_iff_of_gt_one {p η₁ η₂ : ℝ}
    (hp₁ : 1 / 2 < p) (hp₂ : p < 1) (hη₁ : 1 < η₁) (hη₂ : 1 < η₂)
    {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    (∃ (ι : Type) (z : ι → ℂ),
      IsDiskBlaschkeProductWithZeros Θ z ∧ stolzAngleZeroSumIntegral z η₁ p < ⊤) ↔
      ∃ (ι : Type) (z : ι → ℂ),
        IsDiskBlaschkeProductWithZeros Θ z ∧ stolzAngleZeroSumIntegral z η₂ p < ⊤ :=
  (grohnNicolau_memDiskHardySpace_deriv_inner_iff hp₁ hp₂ hη₁ hΘ).symm.trans
    (grohnNicolau_memDiskHardySpace_deriv_inner_iff hp₁ hp₂ hη₂ hΘ)

end Complex
