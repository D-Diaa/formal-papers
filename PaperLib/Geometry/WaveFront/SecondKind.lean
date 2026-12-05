module

public import PaperLib.Geometry.WaveFront.CuspidalEdge

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Second-Kind Adapted Wave Fronts (`WaveFront.SecondKind`)

Complete differential geometry of wave fronts in a second-kind adapted coordinate system around a
non-degenerate singular point of the second kind ($f_u + \varepsilon(u) f_v = (v - v_0) h$,
$\varepsilon(u_0) = 0$, $\det(h, f_v, \nu) > 0$):

1. **Adapted fundamental forms & Weingarten equations**:
   `WaveFront.skE`, `WaveFront.skF`, `WaveFront.skG`, `WaveFront.skDet`, `WaveFront.skL`,
   `WaveFront.skM`, `WaveFront.skN`, positivity of $\hat{E}\hat{G}-\hat{F}^2$, nonvanishing of
   $\hat{L}(p) \neq 0$ (front condition), and Weingarten equations for $\nu_u, \nu_v$ in
   $\{h, f_v\}$.
2. **Principal curvatures, Gauss identifier, and principal vector field**:
   `WaveFront.skA`, `WaveFront.skB`, `WaveFront.skSignedB`, `WaveFront.skKappa`,
   `WaveFront.skKappaHat`, `WaveFront.skKappaTilde`, `WaveFront.skGaussCurv`,
   `WaveFront.skPrincipalV`, smoothness of $\kappa, \hat{\kappa}, \bm{V}$, exact factorization
   $\Lambda = K \lambda = \kappa \hat{\kappa}$ with $\hat{\kappa}(p) \neq 0$, nonvanishing of
   $d\nu(p)$, that $\kappa$ is a smooth identifier of the Gauss map, sign change of
   $\tilde{\kappa}$, and proof that $\bm{V}$ is a smooth extended null vector field of $\nu$ along
   $S(\nu) = \{\kappa = 0\}$.
3. **First-order jets at parabolic points & extended height function 3-jet**:
   exact formulas $\kappa(p) = \hat{N}(p)/\hat{G}(p)$,
   $\partial_u \kappa(p) = \hat{N}_u(p)/\hat{G}(p)$,
   $\partial_v \kappa(p) = (\hat{L}(p)\hat{N}_v(p) - \hat{M}(p)^2)/(\hat{G}(p)\hat{L}(p))$,
   $\bm{V}\kappa(p) = (\hat{L}(p)\hat{N}_v(p) - \hat{M}(p)(\hat{N}_u(p) + \hat{M}(p)))/\hat{G}(p)$,
   and the exact 3-jet of the extended height function
   $\phi(q) = \langle f(q) - f(p), \nu(p)\rangle$ at a parabolic point
   ($\phi_{uuu} = 0$, $\phi_{uuv} = \hat{L}$, $\phi_{uvv} = 2\hat{M}$,
   $\phi_{vvv} = \hat{N}_v - \frac{\hat{M}}{\hat{L}}(\hat{N}_u - 2\hat{M})$).

## Main declarations

* `WaveFront.skE`, `WaveFront.skF`, `WaveFront.skG`, `WaveFront.skDet`, `WaveFront.skL`,
  `WaveFront.skM`, `WaveFront.skN`.
* `WaveFront.skKappa`, `WaveFront.skKappaHat`, `WaveFront.skKappaTilde`, `WaveFront.skGaussCurv`,
  `WaveFront.skPrincipalV`.
* `WaveFront.IsSecondKindAdapted.weingarten_equations`,
  `WaveFront.IsSecondKindAdapted.gaussIdentifier_eq_skKappa_mul_skKappaHat`,
  `WaveFront.IsSecondKindAdapted.fderiv_normal_ne_zero`,
  `WaveFront.IsSecondKindAdapted.isPlanarIdentifierAt_skKappa`,
  `WaveFront.IsSecondKindAdapted.skKappaTilde_sign_change`,
  `WaveFront.IsSecondKindAdapted.isPlanarNullFieldAt_skPrincipalV`,
  `WaveFront.IsSecondKindAdapted.dirDeriv_skPrincipalV_skKappa_at_parabolic`,
  `WaveFront.IsSecondKindAdapted.height_threeJet_at_parabolic`.
* `WaveFront.isStronglyAdaptedSecondKind_standardModel`, `WaveFront.not_isSecondKindAdapted_zero`:
  non-vacuity and negative witnesses.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Second-kind adapted fundamental forms -/

/-- Adapted metric coefficient $\hat{E} = |h|^2$ in a second-kind adapted system. -/
def skE (h : ℝ² → ℝ³) (q : ℝ²) : ℝ := inner ℝ (h q) (h q)

/-- Adapted metric coefficient $\hat{F} = \langle h, f_v \rangle$. -/
def skF (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ := inner ℝ (h q) (partialV f q)

/-- Adapted metric coefficient $\hat{G} = |f_v|^2$. -/
def skG (f : ℝ² → ℝ³) (q : ℝ²) : ℝ := inner ℝ (partialV f q) (partialV f q)

/-- Adapted metric discriminant $\hat{E}\hat{G} - \hat{F}^2$. -/
def skDet (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ := skE h q * skG f q - skF f h q ^ 2

/-- Adapted second fundamental form coefficient $\hat{L} = -\langle h, \nu_u \rangle$. -/
def skL (h ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := -inner ℝ (h q) (partialU ν q)

/-- Adapted second fundamental form coefficient $\hat{M} = -\langle h, \nu_v \rangle$. -/
def skM (h ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := -inner ℝ (h q) (partialV ν q)

/-- Adapted second fundamental form coefficient $\hat{N} = -\langle f_v, \nu_v \rangle$. -/
def skN (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := -inner ℝ (partialV f q) (partialV ν q)

/-- Definitional unfolding of `WaveFront.skE`. -/
@[simp, grind =] theorem skE_def (h : ℝ² → ℝ³) (q : ℝ²) : skE h q = inner ℝ (h q) (h q) := rfl

/-- Definitional unfolding of `WaveFront.skF`. -/
@[simp, grind =] theorem skF_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    skF f h q = inner ℝ (h q) (partialV f q) := rfl

/-- Definitional unfolding of `WaveFront.skG`. -/
@[simp, grind =] theorem skG_def (f : ℝ² → ℝ³) (q : ℝ²) :
    skG f q = inner ℝ (partialV f q) (partialV f q) := rfl

/-- Definitional unfolding of `WaveFront.skDet`. -/
@[simp, grind =] theorem skDet_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    skDet f h q = skE h q * skG f q - skF f h q ^ 2 := rfl

/-- Definitional unfolding of `WaveFront.skL`. -/
@[simp, grind =] theorem skL_def (h ν : ℝ² → ℝ³) (q : ℝ²) :
    skL h ν q = -inner ℝ (h q) (partialU ν q) := rfl

/-- Definitional unfolding of `WaveFront.skM`. -/
@[simp, grind =] theorem skM_def (h ν : ℝ² → ℝ³) (q : ℝ²) :
    skM h ν q = -inner ℝ (h q) (partialV ν q) := rfl

/-- Definitional unfolding of `WaveFront.skN`. -/
@[simp, grind =] theorem skN_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    skN f ν q = -inner ℝ (partialV f q) (partialV ν q) := rfl

/-! ### 2. Principal curvatures and principal vector field -/

/-- Auxiliary function $\hat{A}(q) = \hat{G}(\hat{L}+\varepsilon\hat{M}) - 2(q_1-p_1)\hat{F}\hat{M}
+ (q_1-p_1)\hat{E}\hat{N}$. -/
def skA (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  skG f q * (skL h ν q + ε (q 0) * skM h ν q) - 2 * (q 1 - p 1) * skF f h q * skM h ν q +
    (q 1 - p 1) * skE h q * skN f ν q

/-- Auxiliary discriminant square root $\hat{B}(q)$. -/
def skB (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  Real.sqrt (skA f h ν ε p q ^ 2 -
    4 * (q 1 - p 1) * skDet f h q *
      ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2))

/-- Signed discriminant $\hat{B}_\pm(q) = \mathrm{sgn}(\hat{L}(p)) \hat{B}(q)$ so that
$\hat{A}(q) + \hat{B}_\pm(q)$ never vanishes near `p` regardless of the sign of $\hat{L}(p)$. -/
def skSignedB (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  if 0 ≤ skL h ν p then skB f h ν ε p q else -skB f h ν ε p q

/-- Bounded $C^\infty$ principal curvature $\kappa(q)$ of a second-kind adapted wave front near
`p`. -/
def skKappa (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  2 * ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) /
    (skA f h ν ε p q + skSignedB f h ν ε p q)

/-- Smooth nonvanishing rescaled unbounded principal curvature $\hat{\kappa}(q) = \lambda(q)
\tilde{\kappa}(q)$ on a second-kind adapted front. -/
def skKappaHat (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  (skA f h ν ε p q + skSignedB f h ν ε p q) / (2 * Real.sqrt (skDet f h q))

/-- Unbounded principal curvature $\tilde{\kappa}(q) = \hat{\kappa}(q) / \lambda(q)$ on regular
points (`q 1 ≠ p 1`). -/
def skKappaTilde (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  skKappaHat f h ν ε p q / signedAreaDensity f ν q

/-- Gaussian curvature $K(q) = \kappa(q) \tilde{\kappa}(q)$ on regular points (`q 1 ≠ p 1`) of a
second-kind adapted front. -/
def skGaussCurv (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ :=
  ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) /
    ((q 1 - p 1) * skDet f h q)

/-- Smooth principal vector field $\bm{V} = (-\hat{M} + \kappa\hat{F})\partial_u +
(\hat{L} - \kappa((q_1-p_1)\hat{E} - \varepsilon(q_0)\hat{F}))\partial_v$. -/
def skPrincipalV (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) : ℝ² :=
  toLp 2 ![-skM h ν q + skKappa f h ν ε p q * skF f h q,
    skL h ν q - skKappa f h ν ε p q * ((q 1 - p 1) * skE h q - ε (q 0) * skF f h q)]

/-- Definitional unfolding of `WaveFront.skA`. -/
theorem skA_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skA f h ν ε p q =
      skG f q * (skL h ν q + ε (q 0) * skM h ν q) - 2 * (q 1 - p 1) * skF f h q * skM h ν q +
        (q 1 - p 1) * skE h q * skN f ν q := rfl

/-- Definitional unfolding of `WaveFront.skB`. -/
theorem skB_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skB f h ν ε p q = Real.sqrt (skA f h ν ε p q ^ 2 -
      4 * (q 1 - p 1) * skDet f h q *
        ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2)) := rfl

/-- Definitional unfolding of `WaveFront.skSignedB`. -/
theorem skSignedB_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skSignedB f h ν ε p q = if 0 ≤ skL h ν p then skB f h ν ε p q else -skB f h ν ε p q := rfl

/-- Definitional unfolding of `WaveFront.skKappa`. -/
theorem skKappa_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skKappa f h ν ε p q =
      2 * ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) /
        (skA f h ν ε p q + skSignedB f h ν ε p q) := rfl

/-- Definitional unfolding of `WaveFront.skKappaHat`. -/
theorem skKappaHat_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skKappaHat f h ν ε p q =
      (skA f h ν ε p q + skSignedB f h ν ε p q) / (2 * Real.sqrt (skDet f h q)) := rfl

/-- Definitional unfolding of `WaveFront.skKappaTilde`. -/
theorem skKappaTilde_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skKappaTilde f h ν ε p q = skKappaHat f h ν ε p q / signedAreaDensity f ν q := rfl

/-- Definitional unfolding of `WaveFront.skGaussCurv`. -/
theorem skGaussCurv_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skGaussCurv f h ν ε p q =
      ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) /
        ((q 1 - p 1) * skDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.skPrincipalV`. -/
theorem skPrincipalV_def (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skPrincipalV f h ν ε p q =
      toLp 2 ![-skM h ν q + skKappa f h ν ε p q * skF f h q,
        skL h ν q - skKappa f h ν ε p q * ((q 1 - p 1) * skE h q - ε (q 0) * skF f h q)] := rfl

/-- Coordinate evaluation of `WaveFront.skPrincipalV`. -/
@[simp] theorem skPrincipalV_apply_zero (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skPrincipalV f h ν ε p q 0 = -skM h ν q + skKappa f h ν ε p q * skF f h q := rfl

/-- Coordinate evaluation of `WaveFront.skPrincipalV`. -/
@[simp] theorem skPrincipalV_apply_one (f h ν : ℝ² → ℝ³) (ε : ℝ → ℝ) (p q : ℝ²) :
    skPrincipalV f h ν ε p q 1 =
      skL h ν q - skKappa f h ν ε p q * ((q 1 - p 1) * skE h q - ε (q 0) * skF f h q) := rfl

namespace IsSecondKindAdapted

variable {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}

/-- Positivity of `skDet f h q = E G - F^2`, `skE h q`, and `skG f q` on `U`. -/
theorem skDet_pos (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    0 < skDet f h q ∧ 0 < skE h q ∧ 0 < skG f q := by
  have htp : 0 < tripleProduct3 (h q) (partialV f q) (ν q) := ha.tripleProduct3_pos hq
  have hcr : tripleProduct3 (h q) (partialV f q) (ν q) =
      inner ℝ (cross3 (h q) (partialV f q)) (ν q) := tripleProduct3_eq_inner_cross3_left _ _ _
  have hcr_pos : 0 < ‖cross3 (h q) (partialV f q)‖ := by
    by_contra h0
    have hzero : cross3 (h q) (partialV f q) = 0 :=
      norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hcr, hzero, inner_zero_left] at htp
    exact lt_irrefl 0 htp
  have hdet_eq : skDet f h q = ‖cross3 (h q) (partialV f q)‖ ^ 2 := by
    rw [skDet_def, skE_def, skG_def, skF_def, norm_cross3_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hdet_pos : 0 < skDet f h q := by rw [hdet_eq]; exact sq_pos_of_pos hcr_pos
  have hE_pos : 0 < skE h q := by
    by_contra hE0
    have hEq : skE h q = 0 := le_antisymm (not_lt.mp hE0) real_inner_self_nonneg
    rw [skDet_def, hEq, zero_mul] at hdet_pos
    nlinarith [sq_nonneg (skF f h q)]
  have hG_pos : 0 < skG f q := by
    by_contra hG0
    have hGq : skG f q = 0 := le_antisymm (not_lt.mp hG0) real_inner_self_nonneg
    rw [skDet_def, hGq, mul_zero] at hdet_pos
    nlinarith [sq_nonneg (skF f h q)]
  exact ⟨hdet_pos, hE_pos, hG_pos⟩

/-- Exact relation `tripleProduct3 (h q) (f_v q) (ν q) = √(skDet f h q)` on `U`. -/
theorem tripleProduct3_eq_sqrt_skDet (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    tripleProduct3 (h q) (partialV f q) (ν q) = Real.sqrt (skDet f h q) := by
  have htp : 0 < tripleProduct3 (h q) (partialV f q) (ν q) := ha.tripleProduct3_pos hq
  have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
  have hfv_orth : inner ℝ (partialV f q) (ν q) = 0 :=
    ha.isFrontOn.isFrontalOn.inner_partialV_normal hq
  have hh_orth : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
  have hcn : cross3 (cross3 (h q) (partialV f q)) (ν q) = 0 := by
    rw [cross3_cross3_left, hh_orth, hfv_orth, zero_smul, zero_smul, sub_zero]
  have hsq := norm_cross3_sq (cross3 (h q) (partialV f q)) (ν q)
  rw [hcn, norm_zero, zero_pow two_ne_zero, hν1, one_pow, mul_one,
    ← tripleProduct3_eq_inner_cross3_left] at hsq
  have hdet_eq : skDet f h q = ‖cross3 (h q) (partialV f q)‖ ^ 2 := by
    rw [skDet_def, skE_def, skG_def, skF_def, norm_cross3_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have htp_sq : tripleProduct3 (h q) (partialV f q) (ν q) ^ 2 = skDet f h q := by linarith
  rw [← htp_sq, Real.sqrt_sq htp.le]

/-- Smoothness of `skE`, `skF`, `skG`, `skDet`, `skL`, `skM`, `skN` on `U`. -/
theorem contDiffOn_fundamentals (ha : IsSecondKindAdapted f ν h ε U p) :
    ContDiffOn ℝ ∞ (skE h) U ∧ ContDiffOn ℝ ∞ (skF f h) U ∧ ContDiffOn ℝ ∞ (skG f) U ∧
    ContDiffOn ℝ ∞ (skDet f h) U ∧ ContDiffOn ℝ ∞ (skL h ν) U ∧
    ContDiffOn ℝ ∞ (skM h ν) U ∧ ContDiffOn ℝ ∞ (skN f ν) U := by
  have hopen := ha.isOpen
  have hfv := ha.contDiffOn_front.partialV hopen (m := ∞) (by simp)
  have hh := ha.contDiffOn_h
  have hνu := ha.contDiffOn_normal.partialU hopen (m := ∞) (by simp)
  have hνv := ha.contDiffOn_normal.partialV hopen (m := ∞) (by simp)
  have hE : ContDiffOn ℝ ∞ (skE h) U := hh.inner ℝ hh
  have hF : ContDiffOn ℝ ∞ (skF f h) U := hh.inner ℝ hfv
  have hG : ContDiffOn ℝ ∞ (skG f) U := hfv.inner ℝ hfv
  have hD : ContDiffOn ℝ ∞ (skDet f h) U := (hE.mul hG).sub (hF.pow 2)
  have hL : ContDiffOn ℝ ∞ (skL h ν) U := (hh.inner ℝ hνu).neg
  have hM : ContDiffOn ℝ ∞ (skM h ν) U := (hh.inner ℝ hνv).neg
  have hN : ContDiffOn ℝ ∞ (skN f ν) U := (hfv.inner ℝ hνv).neg
  exact ⟨hE, hF, hG, hD, hL, hM, hN⟩

/-- Basic derivative identities on `U` for a second-kind adapted front:
1. `f_uv = h + (q 1 - p 1) • h_v - ε(q 0) • f_vv`,
2. `⟨h_u, ν⟩ = skL`, `⟨h_v, ν⟩ = skM`, `⟨f_vv, ν⟩ = skN`,
3. `⟨f_v, ν_u⟩ = -(q 1 - p 1) * skM + ε(q 0) * skN`. -/
theorem basic_deriv_identities (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    partialV (partialU f) q = h q + (q 1 - p 1) • partialV h q - ε (q 0) • partialV (partialV f) q ∧
    inner ℝ (partialU h q) (ν q) = skL h ν q ∧
    inner ℝ (partialV h q) (ν q) = skM h ν q ∧
    inner ℝ (partialV (partialV f) q) (ν q) = skN f ν q ∧
    inner ℝ (partialV f q) (partialU ν q) = -(q 1 - p 1) * skM h ν q + ε (q 0) * skN f ν q := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  have hf_at := ha.contDiffOn_front.contDiffAt hnhds
  have hν_at := ha.contDiffOn_normal.contDiffAt hnhds
  have hh_at := ha.contDiffOn_h.contDiffAt hnhds
  have hε_at := ha.contDiffOn_eps.contDiffAt hnhds
  have hfu_ev : partialU f =ᶠ[𝓝 q] fun r ↦ (r 1 - p 1) • h r - ε (r 0) • partialV f r :=
    Filter.eventually_of_mem hnhds fun r hr ↦ eq_sub_of_add_eq (ha.partialU_add_eq hr)
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) q = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) q = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  have hε_d : DifferentiableAt ℝ (fun r : ℝ² ↦ ε (r 0)) q := hε_at.differentiableAt (by simp)
  have hε_v : partialV (fun r : ℝ² ↦ ε (r 0)) q = 0 := by
    rw [partialV_eq_deriv hε_d]
    have hconst : (fun t : ℝ ↦ ε ((toLp 2 ![q 0, t] : ℝ²) 0)) = fun _ ↦ ε (q 0) := by
      funext t; simp
    rw [hconst]; simp
  have hh_d : DifferentiableAt ℝ h q := hh_at.differentiableAt (by simp)
  have hfv_d : DifferentiableAt ℝ (partialV f) q :=
    (hf_at.partialV (m := 1) (by simp)).differentiableAt one_ne_zero
  have hν_d : DifferentiableAt ℝ ν q := hν_at.differentiableAt (by simp)
  have hfuv : partialV (partialU f) q =
      h q + (q 1 - p 1) • partialV h q - ε (q 0) • partialV (partialV f) q := by
    rw [partialV_def, hfu_ev.fderiv_eq, ← partialV_def]
    have h1 := partialV_sub (hv_d.fun_smul hh_d) (hε_d.fun_smul hfv_d)
    have h2 := partialV_smul hv_d hh_d
    have h3 := partialV_smul hε_d hfv_d
    have hall : partialV (fun r ↦ (r 1 - p 1) • h r - ε (r 0) • partialV f r) q =
        (partialV (fun r : ℝ² ↦ r 1 - p 1) q • h q + (q 1 - p 1) • partialV h q) -
        (partialV (fun r : ℝ² ↦ ε (r 0)) q • partialV f q +
          ε (q 0) • partialV (partialV f) q) := by
      simpa only [Pi.sub_apply, Pi.smul_apply] using h1.trans (by rw [h2, h3])
    rw [hall, hv_v, hε_v, one_smul, zero_smul, zero_add]
  have hhν_ev : (fun r : ℝ² ↦ inner ℝ (h r) (ν r)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ ha.inner_h_normal hr
  have hfvν_ev : (fun r : ℝ² ↦ inner ℝ (partialV f r) (ν r)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ ha.isFrontOn.isFrontalOn.inner_partialV_normal hr
  have hL : inner ℝ (partialU h q) (ν q) = skL h ν q := by
    have h0 : partialU (fun r ↦ inner ℝ (h r) (ν r)) q = 0 := by
      rw [partialU_def, hhν_ev.fderiv_eq]; simp
    rw [partialU_inner hh_d hν_d] at h0; rw [skL_def]; linarith
  have hM : inner ℝ (partialV h q) (ν q) = skM h ν q := by
    have h0 : partialV (fun r ↦ inner ℝ (h r) (ν r)) q = 0 := by
      rw [partialV_def, hhν_ev.fderiv_eq]; simp
    rw [partialV_inner hh_d hν_d] at h0; rw [skM_def]; linarith
  have hN : inner ℝ (partialV (partialV f) q) (ν q) = skN f ν q := by
    have h0 : partialV (fun r ↦ inner ℝ (partialV f r) (ν r)) q = 0 := by
      rw [partialV_def, hfvν_ev.fderiv_eq]; simp
    rw [partialV_inner hfv_d hν_d] at h0; rw [skN_def]; linarith
  have hfvνu : inner ℝ (partialV f q) (partialU ν q) =
      -(q 1 - p 1) * skM h ν q + ε (q 0) * skN f ν q := by
    have h0 : partialU (fun r ↦ inner ℝ (partialV f r) (ν r)) q = 0 := by
      rw [partialU_def, hfvν_ev.fderiv_eq]; simp
    rw [partialU_inner hfv_d hν_d, partialU_partialV_eq_partialV_partialU (hf_at.of_le (by simp)),
      hfuv, inner_sub_left, inner_add_left, ha.inner_h_normal hq, zero_add, real_inner_smul_left,
      real_inner_smul_left, hM, hN] at h0
    linarith
  exact ⟨hfuv, hL, hM, hN, hfvνu⟩

/-- **Weingarten equations for a second-kind adapted front**:
$$\nu_u = \frac{\hat{F}((q_1-p_1)\hat{M}-\varepsilon\hat{N}) - \hat{G}\hat{L}}
    {\hat{E}\hat{G}-\hat{F}^2} h
  + \frac{\hat{F}\hat{L} - \hat{E}((q_1-p_1)\hat{M}-\varepsilon\hat{N})}
    {\hat{E}\hat{G}-\hat{F}^2} f_v,$$
$$\nu_v = \frac{\hat{F}\hat{N}-\hat{G}\hat{M}}{\hat{E}\hat{G}-\hat{F}^2} h
  + \frac{\hat{F}\hat{M}-\hat{E}\hat{N}}{\hat{E}\hat{G}-\hat{F}^2} f_v.$$ -/
theorem weingarten_equations (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    partialU ν q =
      ((skF f h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q) - skG f q * skL h ν q) /
        skDet f h q) • h q +
      ((skF f h q * skL h ν q - skE h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q)) /
        skDet f h q) • partialV f q ∧
    partialV ν q =
      ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) • h q +
      ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) • partialV f q := by
  have hopen := ha.isOpen
  have hdet := (ha.skDet_pos hq).1
  have hdet0 : skDet f h q ≠ 0 := hdet.ne'
  have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
  have hhν : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
  have hfvν : inner ℝ (partialV f q) (ν q) = 0 := ha.isFrontOn.isFrontalOn.inner_partialV_normal hq
  have hνd : DifferentiableAt ℝ ν q :=
    (ha.contDiffOn_normal.differentiableOn (by simp) q hq).differentiableAt (hopen.mem_nhds hq)
  have hunit : ∀ r ∈ U, ‖ν r‖ = 1 := fun r hr ↦ ha.norm_normal_eq_one hr
  have hνu_orth : inner ℝ (partialU ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit (EuclideanSpace.single 0 1)
  have hνv_orth : inner ℝ (partialV ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit (EuclideanSpace.single 1 1)
  have hfvνu := (ha.basic_deriv_identities hq).2.2.2.2
  constructor
  · have h := frame_decomp_of_orth hν1 hhν hfvν hdet (partialU ν q)
      ((skF f h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q) - skG f q * skL h ν q) /
        skDet f h q)
      ((skF f h q * skL h ν q - skE h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q)) /
        skDet f h q) 0
      (by
        change inner ℝ (partialU ν q) (h q) =
          skE h q * ((skF f h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q) -
            skG f q * skL h ν q) / skDet f h q) +
          skF f h q * ((skF f h q * skL h ν q -
            skE h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q)) / skDet f h q)
        rw [real_inner_comm]
        have hL : inner ℝ (h q) (partialU ν q) = -skL h ν q := by simp [skL_def]
        rw [hL]; field_simp [hdet0]; rw [skDet_def]; ring)
      (by
        change inner ℝ (partialU ν q) (partialV f q) =
          skF f h q * ((skF f h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q) -
            skG f q * skL h ν q) / skDet f h q) +
          skG f q * ((skF f h q * skL h ν q -
            skE h q * ((q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q)) / skDet f h q)
        rw [real_inner_comm, hfvνu]; field_simp [hdet0]; rw [skDet_def]; ring)
      hνu_orth
    simpa using h
  · have h := frame_decomp_of_orth hν1 hhν hfvν hdet (partialV ν q)
      ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q)
      ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) 0
      (by
        change inner ℝ (partialV ν q) (h q) =
          skE h q * ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) +
          skF f h q * ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q)
        rw [real_inner_comm]
        have hM : inner ℝ (h q) (partialV ν q) = -skM h ν q := by simp [skM_def]
        rw [hM]; field_simp [hdet0]; rw [skDet_def]; ring)
      (by
        change inner ℝ (partialV ν q) (partialV f q) =
          skF f h q * ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) +
          skG f q * ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q)
        rw [real_inner_comm]
        have hN : inner ℝ (partialV f q) (partialV ν q) = -skN f ν q := by simp [skN_def]
        rw [hN]; field_simp [hdet0]; rw [skDet_def]; ring)
      hνv_orth
    simpa using h

/-- **Front condition at `p`**: `skL h ν p ≠ 0` (since `f_u(p) = 0` as `ε(p 0) = 0`, the
Legendrian lift `(f, ν)` being an immersion forces `ν_u(p) ≠ 0`). -/
theorem skL_ne_zero (ha : IsSecondKindAdapted f ν h ε U p) : skL h ν p ≠ 0 := by
  intro hL0
  have hε0 : ε (p 0) = 0 := ha.eps_at_p
  have hfu0 : partialU f p = 0 := by
    have h := ha.partialU_add_eq ha.mem_domain
    simpa [hε0] using h
  have hνu0 : partialU ν p = 0 := by
    rw [(ha.weingarten_equations ha.mem_domain).1, sub_self, hε0, hL0]; simp
  have h0 :=
    ha.isFrontOn.legendrian_immersion ha.mem_domain (w := EuclideanSpace.single 0 1) hfu0 hνu0
  have h1 := congrArg (fun v : ℝ² ↦ v 0) h0
  simp at h1

/-- Exact formula for `gaussIdentifier ν q` on `U`:
`Λ(q) = ((skL + ε skM) * skN - (q 1 - p 1) * skM^2) / √(skDet)`. -/
theorem gaussIdentifier_eq (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    gaussIdentifier ν q =
      ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) /
        Real.sqrt (skDet f h q) := by
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  have hdet := (ha.skDet_pos hq).1
  have hdet0 : skDet f h q ≠ 0 := hdet.ne'
  set P := (q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q
  set a := (skF f h q * P - skG f q * skL h ν q) / skDet f h q
  set b := (skF f h q * skL h ν q - skE h q * P) / skDet f h q
  set c := (skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q
  set d := (skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q
  have htp : tripleProduct3 (partialU ν q) (partialV ν q) (ν q) =
      (a * d - b * c) * tripleProduct3 (h q) (partialV f q) (ν q) := by
    rw [hνu, hνv, tripleProduct3_add_left, tripleProduct3_add_mid, tripleProduct3_add_mid,
      tripleProduct3_smul_left, tripleProduct3_smul_mid, tripleProduct3_self_left,
      tripleProduct3_smul_left, tripleProduct3_smul_mid,
      tripleProduct3_smul_left, tripleProduct3_smul_mid,
      tripleProduct3_smul_left, tripleProduct3_smul_mid, tripleProduct3_self_left,
      tripleProduct3_swap_left (partialV f q) (h q) (ν q)]
    ring
  have hadbc : a * d - b * c =
      ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2) /
        skDet f h q := by
    simp only [a, b, c, d, P]
    have hD : skDet f h q = skE h q * skG f q - skF f h q ^ 2 := rfl
    field_simp [hdet0]; rw [hD]; ring
  rw [gaussIdentifier_def, htp, hadbc, ha.tripleProduct3_eq_sqrt_skDet hq]
  have hsq : Real.sqrt (skDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  field_simp [hdet0, hsq]
  rw [Real.sq_sqrt hdet.le]

/-- Value at `p`: `skA(p) + skSignedB(p) = 2 * skG(p) * skL(p) ≠ 0`, `skKappa(p) = skN(p)/skG(p)`,
and `skKappaHat(p) ≠ 0`. -/
theorem skKappa_at_p (ha : IsSecondKindAdapted f ν h ε U p) :
    skA f h ν ε p p + skSignedB f h ν ε p p = 2 * skG f p * skL h ν p ∧
    skA f h ν ε p p + skSignedB f h ν ε p p ≠ 0 ∧
    skKappa f h ν ε p p = skN f ν p / skG f p ∧
    skKappaHat f h ν ε p p ≠ 0 := by
  have ⟨hdet, _, hG⟩ := ha.skDet_pos ha.mem_domain
  have hL := ha.skL_ne_zero
  have hε0 : ε (p 0) = 0 := ha.eps_at_p
  have hAp : skA f h ν ε p p = skG f p * skL h ν p := by simp [skA, hε0]
  have hBp : skB f h ν ε p p = |skG f p * skL h ν p| := by
    simp [skB, hAp, Real.sqrt_sq_eq_abs]
  have hsum : skA f h ν ε p p + skSignedB f h ν ε p p = 2 * skG f p * skL h ν p := by
    rw [skSignedB, hAp, hBp]
    by_cases hpos : 0 ≤ skL h ν p
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hpos hc, abs_of_nonneg (mul_nonneg hG.le hpos)]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hpos,
        abs_of_neg (mul_neg_of_pos_of_neg hG (lt_of_not_ge hpos))]; ring
  have hden : skA f h ν ε p p + skSignedB f h ν ε p p ≠ 0 := by
    rw [hsum]; exact mul_ne_zero (mul_ne_zero two_ne_zero hG.ne') hL
  have hk : skKappa f h ν ε p p = skN f ν p / skG f p := by
    rw [skKappa, hsum, hε0, sub_self]; field_simp [hG.ne', hL]; ring
  have hkh : skKappaHat f h ν ε p p ≠ 0 := by
    rw [skKappaHat, hsum]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hG.ne') hL)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hdet).ne')
  exact ⟨hsum, hden, hk, hkh⟩

/-- Smoothness of `skKappa`, `skKappaHat`, and `skPrincipalV` at `p`. -/
theorem contDiffAt_skKappa_skKappaHat_skPrincipalV (ha : IsSecondKindAdapted f ν h ε U p) :
    ContDiffAt ℝ ∞ (skKappa f h ν ε p) p ∧
    ContDiffAt ℝ ∞ (skKappaHat f h ν ε p) p ∧
    ContDiffAt ℝ ∞ (skPrincipalV f h ν ε p) p := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  obtain ⟨hEc, hFc, hGc, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  have hE := hEc.contDiffAt hnhds; have hF := hFc.contDiffAt hnhds
  have hG := hGc.contDiffAt hnhds; have hD := hDc.contDiffAt hnhds
  have hL := hLc.contDiffAt hnhds; have hM := hMc.contDiffAt hnhds
  have hN := hNc.contDiffAt hnhds
  have hε := ha.contDiffOn_eps.contDiffAt hnhds
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ q 1 - p 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.sub contDiffAt_const
  have hA : ContDiffAt ℝ ∞ (skA f h ν ε p) p :=
    ((hG.mul (hL.add (hε.mul hM))).sub (((contDiffAt_const.mul hv).mul hF).mul hM)).add
      ((hv.mul hE).mul hN)
  have hnum_c : ContDiffAt ℝ ∞ (fun q ↦ (skL h ν q + ε (q 0) * skM h ν q) * skN f ν q -
      (q 1 - p 1) * skM h ν q ^ 2) p :=
    ((hL.add (hε.mul hM)).mul hN).sub (hv.mul (hM.pow 2))
  have hrad_c : ContDiffAt ℝ ∞ (fun q ↦ skA f h ν ε p q ^ 2 -
      4 * (q 1 - p 1) * skDet f h q *
        ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2)) p :=
    (hA.pow 2).sub (((contDiffAt_const.mul hv).mul hD).mul hnum_c)
  have hrad_ne : skA f h ν ε p p ^ 2 -
      4 * (p 1 - p 1) * skDet f h p *
        ((skL h ν p + ε (p 0) * skM h ν p) * skN f ν p - (p 1 - p 1) * skM h ν p ^ 2) ≠ 0 := by
    have hε0 : ε (p 0) = 0 := ha.eps_at_p
    rw [sub_self, mul_zero, zero_mul, zero_mul, sub_zero]
    have hAp : skA f h ν ε p p = skG f p * skL h ν p := by simp [skA, hε0]
    rw [hAp]
    exact pow_ne_zero 2 (mul_ne_zero (ha.skDet_pos ha.mem_domain).2.2.ne' ha.skL_ne_zero)
  have hB : ContDiffAt ℝ ∞ (skB f h ν ε p) p := hrad_c.sqrt hrad_ne
  have hsB : ContDiffAt ℝ ∞ (skSignedB f h ν ε p) p := by
    by_cases h0 : 0 ≤ skL h ν p
    · have : skSignedB f h ν ε p = skB f h ν ε p :=
        funext fun q ↦ by rw [skSignedB, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      rw [this]; exact hB
    · have : skSignedB f h ν ε p = fun q ↦ -skB f h ν ε p q :=
        funext fun q ↦ by rw [skSignedB, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      rw [this]; exact hB.neg
  have hden := ha.skKappa_at_p.2.1
  have hκ : ContDiffAt ℝ ∞ (skKappa f h ν ε p) p :=
    (contDiffAt_const.mul hnum_c).div (hA.add hsB) hden
  have hκh : ContDiffAt ℝ ∞ (skKappaHat f h ν ε p) p :=
    (hA.add hsB).div (contDiffAt_const.mul (hD.sqrt (ha.skDet_pos ha.mem_domain).1.ne'))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.skDet_pos ha.mem_domain).1).ne')
  have hV : ContDiffAt ℝ ∞ (skPrincipalV f h ν ε p) p := by
    let e0 : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
    have hfun : skPrincipalV f h ν ε p = fun q ↦
        (-skM h ν q + skKappa f h ν ε p q * skF f h q) • e0 +
        (skL h ν q - skKappa f h ν ε p q * ((q 1 - p 1) * skE h q - ε (q 0) * skF f h q)) • e1 := by
      funext q; ext i; fin_cases i <;> simp [e0, e1]
    rw [hfun]
    exact ((hM.neg.add (hκ.mul hF)).smul contDiffAt_const).add
      ((hL.sub (hκ.mul ((hv.mul hE).sub (hε.mul hF)))).smul contDiffAt_const)
  exact ⟨hκ, hκh, hV⟩

/-- Exact factorization `gaussIdentifier ν q = skKappa q * skKappaHat q` near `p`. -/
theorem gaussIdentifier_eq_skKappa_mul_skKappaHat (ha : IsSecondKindAdapted f ν h ε U p) :
    ∀ᶠ q in 𝓝 p, gaussIdentifier ν q = skKappa f h ν ε p q * skKappaHat f h ν ε p q ∧
      (q 1 ≠ p 1 → skGaussCurv f h ν ε p q = skKappa f h ν ε p q * skKappaTilde f h ν ε p q ∧
        gaussIdentifier ν q = skGaussCurv f h ν ε p q * signedAreaDensity f ν q) := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hD_at := (ha.contDiffOn_fundamentals).2.2.2.1.contDiffAt hnhds
  have hκh_at := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.1
  have hden_ne : ∀ᶠ q in 𝓝 p, skA f h ν ε p q + skSignedB f h ν ε p q ≠ 0 := by
    have hA_sB_cont : ContinuousAt (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) p := by
      have hmul : (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) =ᶠ[𝓝 p]
          fun q ↦ skKappaHat f h ν ε p q * (2 * Real.sqrt (skDet f h q)) :=
        Filter.eventually_of_mem hnhds fun q hq ↦ by
          dsimp only [skKappaHat]
          exact (div_mul_cancel₀ _
            (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.skDet_pos hq).1).ne')).symm
      exact (hκh_at.continuousAt.mul
        (continuousAt_const.mul (hD_at.continuousAt.sqrt))).congr hmul.symm
    exact hA_sB_cont.eventually_ne ha.skKappa_at_p.2.1
  filter_upwards [hnhds, hden_ne] with q hq hden
  have hdet := (ha.skDet_pos hq).1
  have hsq0 : Real.sqrt (skDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hΛ : gaussIdentifier ν q = skKappa f h ν ε p q * skKappaHat f h ν ε p q := by
    rw [ha.gaussIdentifier_eq hq, skKappa, skKappaHat]
    field_simp [hden, hsq0]
  refine ⟨hΛ, fun hne ↦ ?_⟩
  have hsub0 : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hne
  have hlam : signedAreaDensity f ν q = (q 1 - p 1) * Real.sqrt (skDet f h q) := by
    rw [ha.signedAreaDensity_eq hq, ha.tripleProduct3_eq_sqrt_skDet hq]
  refine ⟨?_, ?_⟩
  · rw [skGaussCurv, skKappa, skKappaTilde, skKappaHat, hlam]
    field_simp [hden, hsq0, hsub0]
    rw [Real.sq_sqrt hdet.le]
  · rw [ha.gaussIdentifier_eq hq, skGaussCurv, hlam]
    field_simp [hdet.ne', hsq0, hsub0]
    rw [Real.sq_sqrt hdet.le]

/-- At a second-kind adapted singular point `p`, the differential of the Gauss map `ν` is
nonzero (so `ν` has rank at least `1`). -/
theorem fderiv_normal_ne_zero (ha : IsSecondKindAdapted f ν h ε U p) :
    fderiv ℝ ν p ≠ 0 := by
  intro h0
  have hνu : partialU ν p = 0 := by rw [partialU_def, h0]; simp
  have hL0 : skL h ν p = 0 := by rw [skL_def, hνu, inner_zero_right, neg_zero]
  exact ha.skL_ne_zero hL0

/-- The bounded principal curvature `skKappa` is a smooth planar identifier of the Gauss chart
`gaussChart ν p` at a second-kind adapted singular point `p`. -/
theorem isPlanarIdentifierAt_skKappa (ha : IsSecondKindAdapted f ν h ε U p) :
    IsPlanarIdentifierAt (gaussChart ν p) (skKappa f h ν ε p) p := by
  obtain ⟨hκc, hκhc, _⟩ := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV
  have hfac : gaussIdentifier ν =ᶠ[𝓝 p]
      fun q ↦ skKappa f h ν ε p q * skKappaHat f h ν ε p q :=
    ha.gaussIdentifier_eq_skKappa_mul_skKappaHat.mono fun _ hq ↦ hq.1
  refine isPlanarIdentifierAt_gaussChart_of_mul ha.isOpen ha.mem_domain ha.contDiffOn_normal
    (fun r hr ↦ ha.norm_normal_eq_one hr) hκc hκhc ha.skKappa_at_p.2.2.2 ?_
  filter_upwards [hfac] with q hq; rw [hq, mul_comm]

/-- Sign change of the unbounded principal curvature $\tilde{\kappa}$ across the singular curve
on a second-kind adapted wave front. -/
theorem skKappaTilde_sign_change (ha : IsSecondKindAdapted f ν h ε U p) :
    ∃ s ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ᶠ q in 𝓝 p,
      (p 1 < q 1 → 0 < s * skKappaTilde f h ν ε p q) ∧
      (q 1 < p 1 → s * skKappaTilde f h ν ε p q < 0) := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hkh_ne := ha.skKappa_at_p.2.2.2
  have hkh_cont := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.1.continuousAt
  rcases lt_or_gt_of_ne hkh_ne with hneg | hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [hnhds, hkh_cont.eventually (gt_mem_nhds hneg)] with q hq hkhq
    obtain ⟨hposl, hnegl⟩ := ha.signedAreaDensity_sign hq
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have : 0 < -skKappaHat f h ν ε p q := neg_pos.mpr hkhq
      simpa [skKappaTilde, neg_div] using div_pos this (hposl hlt)
    · have : 0 < -skKappaHat f h ν ε p q := neg_pos.mpr hkhq
      simpa [skKappaTilde, neg_div] using div_neg_of_pos_of_neg this (hnegl hlt)
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hnhds, hkh_cont.eventually (lt_mem_nhds hpos)] with q hq hkhq
    obtain ⟨hposl, hnegl⟩ := ha.signedAreaDensity_sign hq
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · simpa [skKappaTilde] using div_pos hkhq (hposl hlt)
    · simpa [skKappaTilde] using div_neg_of_pos_of_neg hkhq (hnegl hlt)

/-- The principal vector field `skPrincipalV` is a smooth extended null vector field of `ν`
along the parabolic set `skKappa = 0` near `p`. -/
theorem isPlanarNullFieldAt_skPrincipalV (ha : IsSecondKindAdapted f ν h ε U p) :
    IsPlanarNullFieldAt (gaussChart ν p) (skKappa f h ν ε p) (skPrincipalV f h ν ε p) p := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hV_c := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.2
  have hV_ne : skPrincipalV f h ν ε p p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : ℝ² ↦ v 1) h0
    simp only [skPrincipalV_apply_one, sub_self, zero_mul, ha.eps_at_p, sub_zero, mul_zero,
      PiLp.zero_apply] at h1
    exact ha.skL_ne_zero h1
  refine isPlanarNullFieldAt_gaussChart_of_fderiv hopen ha.mem_domain ha.contDiffOn_normal
    (fun r hr ↦ ha.norm_normal_eq_one hr) hV_c hV_ne ?_
  have hD_at := (ha.contDiffOn_fundamentals).2.2.2.1.contDiffAt hnhds
  have hκh_at := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.1
  have hden_ne : ∀ᶠ q in 𝓝 p, skA f h ν ε p q + skSignedB f h ν ε p q ≠ 0 := by
    have hA_sB_cont : ContinuousAt (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) p := by
      have hmul : (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) =ᶠ[𝓝 p]
          fun q ↦ skKappaHat f h ν ε p q * (2 * Real.sqrt (skDet f h q)) :=
        Filter.eventually_of_mem hnhds fun q hq ↦ by
          dsimp only [skKappaHat]
          exact (div_mul_cancel₀ _
            (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.skDet_pos hq).1).ne')).symm
      exact (hκh_at.continuousAt.mul
        (continuousAt_const.mul (hD_at.continuousAt.sqrt))).congr hmul.symm
    exact hA_sB_cont.eventually_ne ha.skKappa_at_p.2.1
  filter_upwards [hnhds, hden_ne] with q hq hden hκ0
  have hdet0 : skDet f h q ≠ 0 := (ha.skDet_pos hq).1.ne'
  have hnum0 : (skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2 = 0 := by
    rw [skKappa, div_eq_zero_iff] at hκ0
    have h2 : 2 * ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q -
        (q 1 - p 1) * skM h ν q ^ 2) = 0 :=
      hκ0.resolve_right hden
    linarith
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  rw [fderiv_eq_partialU_add_partialV, skPrincipalV_apply_zero, skPrincipalV_apply_one, hκ0]
  simp only [zero_mul, add_zero, sub_zero]
  rw [hνu, hνv]
  set P := (q 1 - p 1) * skM h ν q - ε (q 0) * skN f ν q
  have hc1 : (-skM h ν q) * ((skF f h q * P - skG f q * skL h ν q) / skDet f h q) +
      skL h ν q * ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) = 0 := by
    field_simp [hdet0]; simp only [P]
    linear_combination skF f h q * hnum0
  have hc2 : (-skM h ν q) * ((skF f h q * skL h ν q - skE h q * P) / skDet f h q) +
      skL h ν q * ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) = 0 := by
    field_simp [hdet0]; simp only [P]
    linear_combination -skE h q * hnum0
  calc (-skM h ν q) • (((skF f h q * P - skG f q * skL h ν q) / skDet f h q) • h q +
        ((skF f h q * skL h ν q - skE h q * P) / skDet f h q) • partialV f q) +
      skL h ν q • (((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q) • h q +
        ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q) • partialV f q)
      = ((-skM h ν q) * ((skF f h q * P - skG f q * skL h ν q) / skDet f h q) +
          skL h ν q * ((skF f h q * skN f ν q - skG f q * skM h ν q) / skDet f h q)) • h q +
        ((-skM h ν q) * ((skF f h q * skL h ν q - skE h q * P) / skDet f h q) +
          skL h ν q * ((skF f h q * skM h ν q - skE h q * skN f ν q) / skDet f h q)) •
          partialV f q := by module
    _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]

/-! ### 3. Parabolic-point 1-jet of `skKappa` and 3-jet of the extended height function -/

/-- Exact partial derivatives of `skKappa` and directional derivative `V κ` at a parabolic
second-kind singular point `p` (`skN f ν p = 0`):
- `∂_u κ(p) = skN_u(p) / skG(p)`,
- `∂_v κ(p) = (skL(p) * skN_v(p) - skM(p)^2) / (skG(p) * skL(p))`,
- `V κ(p) = (skL(p) * skN_v(p) - skM(p) * (skN_u(p) + skM(p))) / skG(p)`. -/
theorem dirDeriv_skPrincipalV_skKappa_at_parabolic (ha : IsSecondKindAdapted f ν h ε U p)
    (hpar : skN f ν p = 0) :
    partialU (skKappa f h ν ε p) p = partialU (skN f ν) p / skG f p ∧
    partialV (skKappa f h ν ε p) p =
      (skL h ν p * partialV (skN f ν) p - skM h ν p ^ 2) / (skG f p * skL h ν p) ∧
    dirDeriv (skPrincipalV f h ν ε p) (skKappa f h ν ε p) p =
      (skL h ν p * partialV (skN f ν) p - skM h ν p * (partialU (skN f ν) p + skM h ν p)) /
        skG f p := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have ⟨_, _, hG⟩ := ha.skDet_pos ha.mem_domain
  have hL := ha.skL_ne_zero
  have hε0 : ε (p 0) = 0 := ha.eps_at_p
  obtain ⟨_, _, _, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  have hL_d := (hLc.contDiffAt hnhds).differentiableAt (by simp)
  have hM_d := (hMc.contDiffAt hnhds).differentiableAt (by simp)
  have hN_d := (hNc.contDiffAt hnhds).differentiableAt (by simp)
  have hε_d := (ha.contDiffOn_eps.contDiffAt hnhds).differentiableAt (by simp)
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) p :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_u : partialU (fun r : ℝ² ↦ r 1 - p 1) p = 0 := by
    change partialU (fun r : ℝ² ↦ P1 r - p 1) p = 0
    rw [partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
      partialU_def, P1.fderiv]; simp [P1]
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) p = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) p = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  set num := fun q : ℝ² ↦
    2 * ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2)
  set den := fun q : ℝ² ↦ skA f h ν ε p q + skSignedB f h ν ε p q
  have hnum0 : num p = 0 := by simp only [num, hpar, mul_zero, sub_self, zero_mul]
  have hden_eq : den p = 2 * skG f p * skL h ν p := ha.skKappa_at_p.1
  have hden0 : den p ≠ 0 := ha.skKappa_at_p.2.1
  have hκ_d : DifferentiableAt ℝ (skKappa f h ν ε p) p :=
    ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.1.differentiableAt (by simp)
  have hκp0 : skKappa f h ν ε p p = 0 := by rw [ha.skKappa_at_p.2.2.1, hpar, zero_div]
  have hden_d : DifferentiableAt ℝ den p := by
    have hD_at := hDc.contDiffAt hnhds
    have hκh_at := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.1
    have hmul : den =ᶠ[𝓝 p] fun q ↦ skKappaHat f h ν ε p q * (2 * Real.sqrt (skDet f h q)) :=
      Filter.eventually_of_mem hnhds fun q hq ↦ by
        dsimp only [den, skKappaHat]
        exact (div_mul_cancel₀ _
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.skDet_pos hq).1).ne')).symm
    exact ((hκh_at.mul (contDiffAt_const.mul
      (hD_at.sqrt (ha.skDet_pos ha.mem_domain).1.ne'))).differentiableAt
        (by simp)).congr_of_eventuallyEq hmul
  have hden_ne_ev : ∀ᶠ q in 𝓝 p, den q ≠ 0 := hden_d.continuousAt.eventually_ne hden0
  have hmul_ev : (fun q ↦ skKappa f h ν ε p q * den q) =ᶠ[𝓝 p] num :=
    Filter.eventually_of_mem hden_ne_ev fun q hq ↦ div_mul_cancel₀ _ hq
  have hM2_d : DifferentiableAt ℝ (fun q ↦ skM h ν q ^ 2) p := hM_d.pow 2
  have hLM_d := hL_d.fun_add (hε_d.fun_mul hM_d)
  have hLMN_d := hLM_d.fun_mul hN_d
  have hvM2_d := hv_d.fun_mul hM2_d
  have hku : partialU (skKappa f h ν ε p) p = partialU (skN f ν) p / skG f p := by
    have h1 : partialU (fun q ↦ skKappa f h ν ε p q * den q) p = partialU num p := by
      rw [partialU_def, hmul_ev.fderiv_eq, ← partialU_def]
    rw [partialU_mul hκ_d hden_d, hκp0, zero_mul, add_zero] at h1
    have hnum_u : partialU num p = 2 * skL h ν p * partialU (skN f ν) p := by
      have p1 := partialU_mul (differentiableAt_const (2 : ℝ)) (hLMN_d.fun_sub hvM2_d)
      have p2 := partialU_sub hLMN_d hvM2_d
      have p3 := partialU_mul hLM_d hN_d
      have p4 := partialU_mul hv_d hM2_d
      have hall : partialU num p =
          partialU (fun _ : ℝ² ↦ (2 : ℝ)) p *
            ((skL h ν p + ε (p 0) * skM h ν p) * skN f ν p - (p 1 - p 1) * skM h ν p ^ 2) +
          2 * ((partialU (fun q ↦ skL h ν q + ε (q 0) * skM h ν q) p * skN f ν p +
                (skL h ν p + ε (p 0) * skM h ν p) * partialU (skN f ν) p) -
              (partialU (fun r : ℝ² ↦ r 1 - p 1) p * skM h ν p ^ 2 +
                (p 1 - p 1) * partialU (fun r ↦ skM h ν r ^ 2) p)) := by
        simpa only [num, Pi.mul_apply, Pi.sub_apply] using p1.trans (by rw [p2, p3, p4])
      rw [hall, partialU_const, hv_u, hpar, hε0, sub_self]; ring
    rw [hnum_u, hden_eq] at h1
    field_simp [hG.ne', hL] at h1 ⊢
    exact h1
  have hkv : partialV (skKappa f h ν ε p) p =
      (skL h ν p * partialV (skN f ν) p - skM h ν p ^ 2) / (skG f p * skL h ν p) := by
    have h1 : partialV (fun q ↦ skKappa f h ν ε p q * den q) p = partialV num p := by
      rw [partialV_def, hmul_ev.fderiv_eq, ← partialV_def]
    rw [partialV_mul hκ_d hden_d, hκp0, zero_mul, add_zero] at h1
    have hnum_v : partialV num p = 2 * (skL h ν p * partialV (skN f ν) p - skM h ν p ^ 2) := by
      have p1 := partialV_mul (differentiableAt_const (2 : ℝ)) (hLMN_d.fun_sub hvM2_d)
      have p2 := partialV_sub hLMN_d hvM2_d
      have p3 := partialV_mul hLM_d hN_d
      have p4 := partialV_mul hv_d hM2_d
      have hall : partialV num p =
          partialV (fun _ : ℝ² ↦ (2 : ℝ)) p *
            ((skL h ν p + ε (p 0) * skM h ν p) * skN f ν p - (p 1 - p 1) * skM h ν p ^ 2) +
          2 * ((partialV (fun q ↦ skL h ν q + ε (q 0) * skM h ν q) p * skN f ν p +
                (skL h ν p + ε (p 0) * skM h ν p) * partialV (skN f ν) p) -
              (partialV (fun r : ℝ² ↦ r 1 - p 1) p * skM h ν p ^ 2 +
                (p 1 - p 1) * partialV (fun r ↦ skM h ν r ^ 2) p)) := by
        simpa only [num, Pi.mul_apply, Pi.sub_apply] using p1.trans (by rw [p2, p3, p4])
      rw [hall, partialV_const, hv_v, hpar, hε0, sub_self]; ring
    rw [hnum_v, hden_eq] at h1
    field_simp [hG.ne', hL] at h1 ⊢
    exact h1
  have hVk : dirDeriv (skPrincipalV f h ν ε p) (skKappa f h ν ε p) p =
      (skL h ν p * partialV (skN f ν) p - skM h ν p * (partialU (skN f ν) p + skM h ν p)) /
        skG f p := by
    rw [dirDeriv_def, fderiv_eq_partialU_add_partialV, skPrincipalV_apply_zero,
      skPrincipalV_apply_one, hκp0, hku, hkv]
    simp only [zero_mul, add_zero, sub_zero, smul_eq_mul]
    field_simp [hG.ne', hL]; ring
  exact ⟨hku, hkv, hVk⟩

private theorem height_partials_eq_inner (ha : IsSecondKindAdapted f ν h ε U p) :
    let φ : ℝ² → ℝ := fun q ↦ inner ℝ (f q) (ν p) - inner ℝ (f p) (ν p)
    partialU φ =ᶠ[𝓝 p] (fun q ↦ inner ℝ (partialU f q) (ν p)) ∧
    partialV φ =ᶠ[𝓝 p] (fun q ↦ inner ℝ (partialV f q) (ν p)) ∧
    partialU (partialU φ) =ᶠ[𝓝 p] (fun q ↦ inner ℝ (partialU (partialU f) q) (ν p)) ∧
    partialV (partialU φ) =ᶠ[𝓝 p] (fun q ↦ inner ℝ (partialV (partialU f) q) (ν p)) ∧
    partialV (partialV φ) =ᶠ[𝓝 p] (fun q ↦ inner ℝ (partialV (partialV f) q) (ν p)) := by
  intro φ
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hφ_u : partialU φ =ᶠ[𝓝 p] fun q ↦ inner ℝ (partialU f q) (ν p) := by
    filter_upwards [hnhds] with q hq
    have hfd := (ha.contDiffOn_front.differentiableOn (by simp) q hq).differentiableAt
      (hopen.mem_nhds hq)
    change partialU (fun r ↦ inner ℝ (f r) (ν p) - inner ℝ (f p) (ν p)) q = _
    rw [partialU_sub (hfd.inner ℝ (differentiableAt_const _)) (differentiableAt_const _),
      partialU_const, sub_zero, partialU_inner hfd (differentiableAt_const _),
      partialU_const, inner_zero_right, add_zero]
  have hφ_v : partialV φ =ᶠ[𝓝 p] fun q ↦ inner ℝ (partialV f q) (ν p) := by
    filter_upwards [hnhds] with q hq
    have hfd := (ha.contDiffOn_front.differentiableOn (by simp) q hq).differentiableAt
      (hopen.mem_nhds hq)
    change partialV (fun r ↦ inner ℝ (f r) (ν p) - inner ℝ (f p) (ν p)) q = _
    rw [partialV_sub (hfd.inner ℝ (differentiableAt_const _)) (differentiableAt_const _),
      partialV_const, sub_zero, partialV_inner hfd (differentiableAt_const _),
      partialV_const, inner_zero_right, add_zero]
  have hφ_uu : partialU (partialU φ) =ᶠ[𝓝 p] fun q ↦ inner ℝ (partialU (partialU f) q) (ν p) := by
    filter_upwards [hnhds, hφ_u.eventually_nhds] with q hq hev
    have hev' : partialU φ =ᶠ[𝓝 q] fun r ↦ inner ℝ (partialU f r) (ν p) := hev
    have hfud := ((ha.contDiffOn_front.partialU hopen (m := 1) (by simp)).differentiableOn
      one_ne_zero q hq).differentiableAt (hopen.mem_nhds hq)
    rw [partialU_def, hev'.fderiv_eq, ← partialU_def,
      partialU_inner hfud (differentiableAt_const _),
      partialU_const, inner_zero_right, add_zero]
  have hφ_uv : partialV (partialU φ) =ᶠ[𝓝 p] fun q ↦ inner ℝ (partialV (partialU f) q) (ν p) := by
    filter_upwards [hnhds, hφ_u.eventually_nhds] with q hq hev
    have hev' : partialU φ =ᶠ[𝓝 q] fun r ↦ inner ℝ (partialU f r) (ν p) := hev
    have hfud := ((ha.contDiffOn_front.partialU hopen (m := 1) (by simp)).differentiableOn
      one_ne_zero q hq).differentiableAt (hopen.mem_nhds hq)
    rw [partialV_def, hev'.fderiv_eq, ← partialV_def,
      partialV_inner hfud (differentiableAt_const _),
      partialV_const, inner_zero_right, add_zero]
  have hφ_vv : partialV (partialV φ) =ᶠ[𝓝 p] fun q ↦ inner ℝ (partialV (partialV f) q) (ν p) := by
    filter_upwards [hnhds, hφ_v.eventually_nhds] with q hq hev
    have hev' : partialV φ =ᶠ[𝓝 q] fun r ↦ inner ℝ (partialV f r) (ν p) := hev
    have hfvd := ((ha.contDiffOn_front.partialV hopen (m := 1) (by simp)).differentiableOn
      one_ne_zero q hq).differentiableAt (hopen.mem_nhds hq)
    rw [partialV_def, hev'.fderiv_eq, ← partialV_def,
      partialV_inner hfvd (differentiableAt_const _),
      partialV_const, inner_zero_right, add_zero]
  exact ⟨hφ_u, hφ_v, hφ_uu, hφ_uv, hφ_vv⟩

private theorem height_threeJet_uuu_uuv (ha : IsSecondKindAdapted f ν h ε U p)
    (hpar : skN f ν p = 0) :
    let φ : ℝ² → ℝ := fun q ↦ inner ℝ (f q) (ν p) - inner ℝ (f p) (ν p)
    partialU (partialU (partialU φ)) p = 0 ∧
    partialV (partialU (partialU φ)) p = skL h ν p := by
  intro φ
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hf_at := ha.contDiffOn_front.contDiffAt hnhds
  have hh_at := ha.contDiffOn_h.contDiffAt hnhds
  have hε_at := ha.contDiffOn_eps.contDiffAt hnhds
  have hε0 : ε (p 0) = 0 := ha.eps_at_p
  obtain ⟨_, _, hφ_uu, hφ_uv, _⟩ := ha.height_partials_eq_inner
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) p :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_u : partialU (fun r : ℝ² ↦ r 1 - p 1) p = 0 := by
    change partialU (fun r : ℝ² ↦ P1 r - p 1) p = 0
    rw [partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
      partialU_def, P1.fderiv]; simp [P1]
  have hfu_ev : partialU f =ᶠ[𝓝 p] fun r ↦ (r 1 - p 1) • h r - ε (r 0) • partialV f r :=
    Filter.eventually_of_mem hnhds fun r hr ↦ eq_sub_of_add_eq (ha.partialU_add_eq hr)
  have hfuv_ev : partialV (partialU f) =ᶠ[𝓝 p]
      fun r ↦ h r + (r 1 - p 1) • partialV h r - ε (r 0) • partialV (partialV f) r :=
    Filter.eventually_of_mem hnhds fun r hr ↦ (ha.basic_deriv_identities hr).1
  have hf_v_d := (hf_at.partialV (m := 1) (by simp)).differentiableAt one_ne_zero
  have hf_vv_d := ((hf_at.partialV (m := ∞) (by simp)).partialV (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have hf_uu_d := ((hf_at.partialU (m := ∞) (by simp)).partialU (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have hf_uv_d := ((hf_at.partialU (m := ∞) (by simp)).partialV (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have hh_d : DifferentiableAt ℝ h p := hh_at.differentiableAt (by simp)
  have hhv_d := (hh_at.partialV (m := 1) (by simp)).differentiableAt one_ne_zero
  have hε_d : DifferentiableAt ℝ (fun r : ℝ² ↦ ε (r 0)) p := hε_at.differentiableAt (by simp)
  have hfuv_p : partialV (partialU f) p = h p := by
    rw [(ha.basic_deriv_identities ha.mem_domain).1, sub_self, zero_smul, add_zero, hε0, zero_smul,
      sub_zero]
  have hfuu_ev : partialU (partialU f) =ᶠ[𝓝 p] fun r ↦
      (r 1 - p 1) • partialU h r - (partialU (fun s ↦ ε (s 0)) r • partialV f r +
        ε (r 0) • partialU (partialV f) r) := by
    filter_upwards [hnhds, hfu_ev.eventually_nhds] with r hr hev
    have hev' : partialU f =ᶠ[𝓝 r] fun s ↦ (s 1 - p 1) • h s - ε (s 0) • partialV f s := hev
    have hnhds_r := hopen.mem_nhds hr
    have hhr_d := (ha.contDiffOn_h.contDiffAt hnhds_r).differentiableAt (by simp)
    have hfvr_d := ((ha.contDiffOn_front.contDiffAt hnhds_r).partialV (m := 1)
      (by simp)).differentiableAt one_ne_zero
    have hεr_d := (ha.contDiffOn_eps.contDiffAt hnhds_r).differentiableAt (by simp)
    have hvr_d : DifferentiableAt ℝ (fun s : ℝ² ↦ s 1 - p 1) r :=
      P1.differentiableAt.sub (differentiableAt_const _)
    have hvr_u : partialU (fun s : ℝ² ↦ s 1 - p 1) r = 0 := by
      change partialU (fun s : ℝ² ↦ P1 s - p 1) r = 0
      rw [partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
        partialU_def, P1.fderiv]; simp [P1]
    rw [partialU_def, hev'.fderiv_eq, ← partialU_def]
    have h1 := partialU_sub (hvr_d.fun_smul hhr_d) (hεr_d.fun_smul hfvr_d)
    have h2 := partialU_smul hvr_d hhr_d
    have h3 := partialU_smul hεr_d hfvr_d
    have hall : partialU (fun s ↦ (s 1 - p 1) • h s - ε (s 0) • partialV f s) r =
        (partialU (fun s : ℝ² ↦ s 1 - p 1) r • h r + (r 1 - p 1) • partialU h r) -
        (partialU (fun s : ℝ² ↦ ε (s 0)) r • partialV f r +
          ε (r 0) • partialU (partialV f) r) := by
      simpa only [Pi.sub_apply, Pi.smul_apply] using h1.trans (by rw [h2, h3])
    rw [hall, hvr_u, zero_smul, zero_add]
  have hν_p_h : inner ℝ (h p) (ν p) = 0 := ha.inner_h_normal ha.mem_domain
  have hν_p_fv : inner ℝ (partialV f p) (ν p) = 0 :=
    ha.isFrontOn.isFrontalOn.inner_partialV_normal ha.mem_domain
  have hν_p_fvv : inner ℝ (partialV (partialV f) p) (ν p) = 0 := by
    rw [(ha.basic_deriv_identities ha.mem_domain).2.2.2.1, hpar]
  refine ⟨?_, ?_⟩
  · have h1 : partialU (partialU (partialU φ)) p =
        inner ℝ (partialU (partialU (partialU f)) p) (ν p) := by
      rw [partialU_def, hφ_uu.fderiv_eq, ← partialU_def,
        partialU_inner hf_uu_d (differentiableAt_const _), partialU_const, inner_zero_right,
        add_zero]
    have hhu_d := (hh_at.partialU (m := 1) (by simp)).differentiableAt one_ne_zero
    have hεu_d := (hε_at.partialU (m := 1) (by simp)).differentiableAt one_ne_zero
    have hfvu_d := ((hf_at.partialV (m := ∞) (by simp)).partialU (m := 1)
      (by simp)).differentiableAt one_ne_zero
    have hfuuu_eq : partialU (partialU (partialU f)) p =
        -(partialU (partialU (fun s ↦ ε (s 0))) p • partialV f p +
          (2 * partialU (fun s ↦ ε (s 0)) p) • partialU (partialV f) p) := by
      rw [partialU_def, hfuu_ev.fderiv_eq, ← partialU_def]
      have ha1 := partialU_sub (hv_d.fun_smul hhu_d)
        ((hεu_d.fun_smul hf_v_d).fun_add (hε_d.fun_smul hfvu_d))
      have ha2 := partialU_smul hv_d hhu_d
      have ha3 := partialU_add (hεu_d.fun_smul hf_v_d) (hε_d.fun_smul hfvu_d)
      have ha4 := partialU_smul hεu_d hf_v_d
      have ha5 := partialU_smul hε_d hfvu_d
      have ha_all : partialU (fun r ↦ (r 1 - p 1) • partialU h r -
          (partialU (fun s ↦ ε (s 0)) r • partialV f r +
            ε (r 0) • partialU (partialV f) r)) p =
          (partialU (fun r : ℝ² ↦ r 1 - p 1) p • partialU h p +
            (p 1 - p 1) • partialU (partialU h) p) -
          ((partialU (partialU (fun s ↦ ε (s 0))) p • partialV f p +
              partialU (fun s ↦ ε (s 0)) p • partialU (partialV f) p) +
            (partialU (fun s ↦ ε (s 0)) p • partialU (partialV f) p +
              ε (p 0) • partialU (partialU (partialV f)) p)) := by
        simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
          ha1.trans (by rw [ha2, ha3, ha4, ha5])
      rw [ha_all, hv_u, sub_self, hε0]; module
    have hfvu_p : partialU (partialV f) p = h p := by
      rw [partialU_partialV_eq_partialV_partialU (hf_at.of_le (by simp))]; exact hfuv_p
    rw [h1, hfuuu_eq, hfvu_p]
    simp only [inner_neg_left, inner_add_left, real_inner_smul_left, hν_p_fv, hν_p_h,
      mul_zero, add_zero, neg_zero]
  · have hφ_c : ContDiffAt ℝ ∞ φ p := (hf_at.inner ℝ contDiffAt_const).sub contDiffAt_const
    rw [← partialU_partialV_eq_partialV_partialU
      ((hφ_c.partialU (m := 2) (by simp)).of_le (by simp))]
    have h1 : partialU (partialV (partialU φ)) p =
        inner ℝ (partialU (partialV (partialU f)) p) (ν p) := by
      rw [partialU_def, hφ_uv.fderiv_eq, ← partialU_def,
        partialU_inner hf_uv_d (differentiableAt_const _), partialU_const, inner_zero_right,
        add_zero]
    have h2 : partialU (partialV (partialU f)) p =
        partialU h p - partialU (fun r ↦ ε (r 0)) p • partialV (partialV f) p := by
      rw [partialU_def, hfuv_ev.fderiv_eq, ← partialU_def]
      have ha1 := partialU_sub (hh_d.fun_add (hv_d.fun_smul hhv_d)) (hε_d.fun_smul hf_vv_d)
      have ha2 := partialU_add hh_d (hv_d.fun_smul hhv_d)
      have ha3 := partialU_smul hv_d hhv_d
      have ha4 := partialU_smul hε_d hf_vv_d
      have ha_all : partialU (fun r ↦ h r + (r 1 - p 1) • partialV h r -
          ε (r 0) • partialV (partialV f) r) p =
          (partialU h p + (partialU (fun r : ℝ² ↦ r 1 - p 1) p • partialV h p +
            (p 1 - p 1) • partialU (partialV h) p)) -
          (partialU (fun r ↦ ε (r 0)) p • partialV (partialV f) p +
            ε (p 0) • partialU (partialV (partialV f)) p) := by
        simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
          ha1.trans (by rw [ha2, ha3, ha4])
      rw [ha_all, hv_u, sub_self, hε0]; simp
    rw [h1, h2, inner_sub_left, real_inner_smul_left, hν_p_fvv, mul_zero, sub_zero]
    exact (ha.basic_deriv_identities ha.mem_domain).2.1

/-- **Exact 3-jet of the extended height function** $\phi(q) = \langle f(q) - f(p), \nu(p)\rangle$
at a parabolic second-kind singular point `p` (`skN f ν p = 0`):
- `φ(p) = 0`, `φ_u(p) = 0`, `φ_v(p) = 0`, `φ_uu(p) = 0`, `φ_uv(p) = 0`, `φ_vv(p) = 0`,
- `φ_uuu(p) = 0`, `φ_uuv(p) = skL(p)`, `φ_uvv(p) = 2 * skM(p)`,
  `φ_vvv(p) = skN_v(p) - (skM(p) / skL(p)) * (skN_u(p) - 2 * skM(p))`. -/
theorem height_threeJet_at_parabolic (ha : IsSecondKindAdapted f ν h ε U p)
    (hpar : skN f ν p = 0) :
    let φ : ℝ² → ℝ := fun q ↦ inner ℝ (f q) (ν p) - inner ℝ (f p) (ν p)
    φ p = 0 ∧ partialU φ p = 0 ∧ partialV φ p = 0 ∧
    partialU (partialU φ) p = 0 ∧ partialV (partialU φ) p = 0 ∧ partialV (partialV φ) p = 0 ∧
    partialU (partialU (partialU φ)) p = 0 ∧
    partialV (partialU (partialU φ)) p = skL h ν p ∧
    partialV (partialV (partialU φ)) p = 2 * skM h ν p ∧
    partialV (partialV (partialV φ)) p =
      partialV (skN f ν) p - (skM h ν p / skL h ν p) * (partialU (skN f ν) p - 2 * skM h ν p) := by
  intro φ
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hf_at := ha.contDiffOn_front.contDiffAt hnhds
  have hν_at := ha.contDiffOn_normal.contDiffAt hnhds
  have hh_at := ha.contDiffOn_h.contDiffAt hnhds
  have hε_at := ha.contDiffOn_eps.contDiffAt hnhds
  have hε0 : ε (p 0) = 0 := ha.eps_at_p
  have hL_ne : skL h ν p ≠ 0 := ha.skL_ne_zero
  obtain ⟨hφ_u, hφ_v, hφ_uu, hφ_uv, hφ_vv⟩ := ha.height_partials_eq_inner
  obtain ⟨huuu0, huuv_eq⟩ := ha.height_threeJet_uuu_uuv hpar
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) p :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) p = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) p = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  have hfuv_ev : partialV (partialU f) =ᶠ[𝓝 p]
      fun r ↦ h r + (r 1 - p 1) • partialV h r - ε (r 0) • partialV (partialV f) r :=
    Filter.eventually_of_mem hnhds fun r hr ↦ (ha.basic_deriv_identities hr).1
  have hf_vv_d := ((hf_at.partialV (m := ∞) (by simp)).partialV (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have hf_uv_d := ((hf_at.partialU (m := ∞) (by simp)).partialV (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have hh_d : DifferentiableAt ℝ h p := hh_at.differentiableAt (by simp)
  have hhv_d := (hh_at.partialV (m := 1) (by simp)).differentiableAt one_ne_zero
  have hε_d : DifferentiableAt ℝ (fun r : ℝ² ↦ ε (r 0)) p := hε_at.differentiableAt (by simp)
  have hε_v : partialV (fun r : ℝ² ↦ ε (r 0)) p = 0 := by
    rw [partialV_eq_deriv hε_d]
    have hconst : (fun t : ℝ ↦ ε ((toLp 2 ![p 0, t] : ℝ²) 0)) = fun _ ↦ ε (p 0) := by
      funext t; simp
    rw [hconst]; simp
  have hfu_p : partialU f p = 0 := by simpa [hε0] using ha.partialU_add_eq ha.mem_domain
  have hfuv_p : partialV (partialU f) p = h p := by
    rw [(ha.basic_deriv_identities ha.mem_domain).1, sub_self, zero_smul, add_zero, hε0, zero_smul,
      sub_zero]
  have hfuu_p : partialU (partialU f) p = -partialU (fun s ↦ ε (s 0)) p • partialV f p := by
    have hfu_ev : partialU f =ᶠ[𝓝 p] fun r ↦ (r 1 - p 1) • h r - ε (r 0) • partialV f r :=
      Filter.eventually_of_mem hnhds fun r hr ↦ eq_sub_of_add_eq (ha.partialU_add_eq hr)
    have hv_u : partialU (fun r : ℝ² ↦ r 1 - p 1) p = 0 := by
      change partialU (fun r : ℝ² ↦ P1 r - p 1) p = 0
      rw [partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
        partialU_def, P1.fderiv]; simp [P1]
    have hf_v_d := (hf_at.partialV (m := 1) (by simp)).differentiableAt one_ne_zero
    rw [partialU_def, hfu_ev.fderiv_eq, ← partialU_def]
    have h1 := partialU_sub (hv_d.fun_smul hh_d) (hε_d.fun_smul hf_v_d)
    have h2 := partialU_smul hv_d hh_d
    have h3 := partialU_smul hε_d hf_v_d
    have hall : partialU (fun r ↦ (r 1 - p 1) • h r - ε (r 0) • partialV f r) p =
        (partialU (fun r : ℝ² ↦ r 1 - p 1) p • h p + (p 1 - p 1) • partialU h p) -
        (partialU (fun r ↦ ε (r 0)) p • partialV f p + ε (p 0) • partialU (partialV f) p) := by
      simpa only [Pi.sub_apply, Pi.smul_apply] using h1.trans (by rw [h2, h3])
    rw [hall, hv_u, sub_self, hε0]; module
  have hν_p_h : inner ℝ (h p) (ν p) = 0 := ha.inner_h_normal ha.mem_domain
  have hν_p_fv : inner ℝ (partialV f p) (ν p) = 0 :=
    ha.isFrontOn.isFrontalOn.inner_partialV_normal ha.mem_domain
  have hν_p_fvv : inner ℝ (partialV (partialV f) p) (ν p) = 0 := by
    rw [(ha.basic_deriv_identities ha.mem_domain).2.2.2.1, hpar]
  have huvv_eq : partialV (partialV (partialU φ)) p = 2 * skM h ν p := by
    have h1 : partialV (partialV (partialU φ)) p =
        inner ℝ (partialV (partialV (partialU f)) p) (ν p) := by
      rw [partialV_def, hφ_uv.fderiv_eq, ← partialV_def,
        partialV_inner hf_uv_d (differentiableAt_const _), partialV_const, inner_zero_right,
        add_zero]
    have h2 : partialV (partialV (partialU f)) p = 2 • partialV h p := by
      rw [partialV_def, hfuv_ev.fderiv_eq, ← partialV_def]
      have ha1 := partialV_sub (hh_d.fun_add (hv_d.fun_smul hhv_d)) (hε_d.fun_smul hf_vv_d)
      have ha2 := partialV_add hh_d (hv_d.fun_smul hhv_d)
      have ha3 := partialV_smul hv_d hhv_d
      have ha4 := partialV_smul hε_d hf_vv_d
      have ha_all : partialV (fun r ↦ h r + (r 1 - p 1) • partialV h r -
          ε (r 0) • partialV (partialV f) r) p =
          (partialV h p + (partialV (fun r : ℝ² ↦ r 1 - p 1) p • partialV h p +
            (p 1 - p 1) • partialV (partialV h) p)) -
          (partialV (fun r ↦ ε (r 0)) p • partialV (partialV f) p +
            ε (p 0) • partialV (partialV (partialV f)) p) := by
        simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
          ha1.trans (by rw [ha2, ha3, ha4])
      rw [ha_all, hv_v, hε_v, sub_self, hε0]; module
    rw [h1, h2, two_smul, inner_add_left, (ha.basic_deriv_identities ha.mem_domain).2.2.1]; ring
  have hvvv_eq : partialV (partialV (partialV φ)) p =
      partialV (skN f ν) p - (skM h ν p / skL h ν p) * (partialU (skN f ν) p - 2 * skM h ν p) := by
    have h1 : partialV (partialV (partialV φ)) p =
        inner ℝ (partialV (partialV (partialV f)) p) (ν p) := by
      rw [partialV_def, hφ_vv.fderiv_eq, ← partialV_def,
        partialV_inner hf_vv_d (differentiableAt_const _), partialV_const, inner_zero_right,
        add_zero]
    have hN_ev : skN f ν =ᶠ[𝓝 p] fun r ↦ inner ℝ (partialV (partialV f) r) (ν r) :=
      Filter.eventually_of_mem hnhds fun r hr ↦ (ha.basic_deriv_identities hr).2.2.2.1.symm
    have hν_d : DifferentiableAt ℝ ν p := hν_at.differentiableAt (by simp)
    have hNu : partialU (skN f ν) p =
        inner ℝ (partialU (partialV (partialV f)) p) (ν p) +
        inner ℝ (partialV (partialV f) p) (partialU ν p) := by
      rw [partialU_def, hN_ev.fderiv_eq, ← partialU_def, partialU_inner hf_vv_d hν_d]
    have hNv : partialV (skN f ν) p =
        inner ℝ (partialV (partialV (partialV f)) p) (ν p) +
        inner ℝ (partialV (partialV f) p) (partialV ν p) := by
      rw [partialV_def, hN_ev.fderiv_eq, ← partialV_def, partialV_inner hf_vv_d hν_d]
    have hcomm : partialU (partialV (partialV f)) p = partialV (partialV (partialU f)) p := by
      have hfv_c2 : ContDiffAt ℝ 2 (partialV f) p := (hf_at.partialV (m := 2) (by simp))
      rw [partialU_partialV_eq_partialV_partialU hfv_c2]
      have hcomm_ev : partialU (partialV f) =ᶠ[𝓝 p] partialV (partialU f) :=
        Filter.eventually_of_mem hnhds fun r hr ↦
          partialU_partialV_eq_partialV_partialU
            ((ha.contDiffOn_front.contDiffAt (hopen.mem_nhds hr)).of_le (by simp))
      rw [partialV_def, hcomm_ev.fderiv_eq, ← partialV_def]
    have hfuvv_ν : inner ℝ (partialU (partialV (partialV f)) p) (ν p) = 2 * skM h ν p := by
      rw [hcomm]
      have hφ_uvv_eq : partialV (partialV (partialU φ)) p =
          inner ℝ (partialV (partialV (partialU f)) p) (ν p) := by
        rw [partialV_def, hφ_uv.fderiv_eq, ← partialV_def,
          partialV_inner hf_uv_d (differentiableAt_const _), partialV_const, inner_zero_right,
          add_zero]
      rw [← hφ_uvv_eq, huvv_eq]
    have hν_prop : partialV ν p = (skM h ν p / skL h ν p) • partialU ν p := by
      obtain ⟨hνu, hνv⟩ := ha.weingarten_equations ha.mem_domain
      rw [hνu, hνv, sub_self, hε0, hpar]
      simp only [zero_mul, sub_zero, mul_zero, zero_sub, smul_add, smul_smul]
      congr 1
      · congr 1; field_simp [hL_ne]
      · congr 1; field_simp [hL_ne]
    rw [h1]
    have hsub1 : inner ℝ (partialV (partialV f) p) (partialV ν p) =
        (skM h ν p / skL h ν p) * inner ℝ (partialV (partialV f) p) (partialU ν p) := by
      rw [hν_prop, real_inner_smul_right]
    rw [hfuvv_ν] at hNu
    linear_combination -hNv - hsub1 + (skM h ν p / skL h ν p) * hNu
  refine ⟨sub_self _, ?_, ?_, ?_, ?_, ?_, huuu0, huuv_eq, huvv_eq, hvvv_eq⟩
  · rw [hφ_u.self_of_nhds]; dsimp only; rw [hfu_p, inner_zero_left]
  · rw [hφ_v.self_of_nhds]; dsimp only; exact hν_p_fv
  · rw [hφ_uu.self_of_nhds]; dsimp only; rw [hfuu_p, real_inner_smul_left, hν_p_fv, mul_zero]
  · rw [hφ_uv.self_of_nhds]; dsimp only; rw [hfuv_p, hν_p_h]
  · rw [hφ_vv.self_of_nhds]; dsimp only; exact hν_p_fvv

end IsSecondKindAdapted

/-! ### 4. Positive and negative witnesses -/

private theorem skModel_smooth_and_partials :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0 * q 1, q 1, (1 / 2 : ℝ) * q 0 ^ 2 * q 1]
    let h : ℝ² → ℝ³ := fun q ↦ toLp 2 ![1, 0, q 0]
    let raw : ℝ² → ℝ³ := fun q ↦ toLp 2 ![-q 0, (1 / 2 : ℝ) * q 0 ^ 2, 1]
    let invDen : ℝ² → ℝ := fun q ↦ (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹
    let ν : ℝ² → ℝ³ := fun q ↦ invDen q • raw q
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ raw ∧ ContDiff ℝ ∞ invDen ∧
    ContDiff ℝ ∞ ν ∧
    (∀ q : ℝ², partialU f q = (q 1 - (0 : ℝ²) 1) • h q) ∧
    (∀ q : ℝ², partialV f q = toLp 2 ![q 0, 1, (1 / 2 : ℝ) * q 0 ^ 2]) ∧
    (∀ q : ℝ², partialU raw q = toLp 2 ![-1, q 0, 0]) ∧
    (∀ q : ℝ², partialV ν q = 0) := by
  intro f h raw invDen ν
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hden_pos : ∀ q : ℝ², 0 < 1 + (1 / 2 : ℝ) * q 0 ^ 2 := fun q ↦ by positivity
  have hf_c : ContDiff ℝ ∞ f := by
    have heq : f = fun q ↦ (P0 q * P1 q) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        P1 q • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
        ((1 / 2 : ℝ) * P0 q ^ 2 * P1 q) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext q; ext i; fin_cases i <;> simp [f, P0, P1]
    rw [heq]
    exact (((P0.contDiff.mul P1.contDiff).smul contDiff_const).add
      (P1.contDiff.smul contDiff_const)).add
      (((contDiff_const.mul (P0.contDiff.pow 2)).mul P1.contDiff).smul contDiff_const)
  have hh_c : ContDiff ℝ ∞ h := by
    have heq : h = fun q ↦ (1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        P0 q • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext q; ext i; fin_cases i <;> simp [h, P0]
    rw [heq]; exact contDiff_const.add (P0.contDiff.smul contDiff_const)
  have hraw_c : ContDiff ℝ ∞ raw := by
    have heq : raw = fun q ↦ (-P0 q) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        ((1 / 2 : ℝ) * P0 q ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
        (1 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext q; ext i; fin_cases i <;> simp [raw, P0]
    rw [heq]
    exact ((P0.contDiff.neg.smul contDiff_const).add
      ((contDiff_const.mul (P0.contDiff.pow 2)).smul contDiff_const)).add contDiff_const
  have hinv_c : ContDiff ℝ ∞ invDen :=
    (contDiff_const.add (contDiff_const.mul (P0.contDiff.pow 2))).inv fun q ↦ (hden_pos q).ne'
  have hν_c : ContDiff ℝ ∞ ν := hinv_c.smul hraw_c
  refine ⟨hf_c, hh_c, hraw_c, hinv_c, hν_c, ?_, ?_, ?_, ?_⟩
  · intro q; rw [partialU_eq_deriv (hf_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ f (toLp 2 ![t, q 1])) =
        fun t : ℝ ↦ (t * q 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          q 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * t ^ 2 * q 1) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext t; ext i; fin_cases i <;> simp [f]
    have hd0 : HasDerivAt (fun t : ℝ ↦ (t * q 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³))
        ((1 * q 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³)) (q 0) :=
      ((hasDerivAt_id (q 0)).mul_const (q 1)).smul_const _
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2 * q 1) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        (((1 / 2 : ℝ) * ((2 : ℕ) * q 0 ^ (2 - 1)) * q 1) •
          (EuclideanSpace.single 2 (1 : ℝ) : ℝ³)) (q 0) :=
      (((hasDerivAt_pow 2 (q 0)).const_mul (1 / 2 : ℝ)).mul_const (q 1)).smul_const _
    have hd : HasDerivAt (fun t : ℝ ↦ (t * q 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          q 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * t ^ 2 * q 1) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        ((1 * q 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) + 0 +
          ((1 / 2 : ℝ) * ((2 : ℕ) * q 0 ^ (2 - 1)) * q 1) •
            (EuclideanSpace.single 2 (1 : ℝ) : ℝ³)) (q 0) :=
      (hd0.add (hasDerivAt_const _ _)).add hd2
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp [h]; ring
  · intro q; rw [partialV_eq_deriv (hf_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ f (toLp 2 ![q 0, t])) =
        fun t : ℝ ↦ (q 0 * t) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          t • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * q 0 ^ 2 * t) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext t; ext i; fin_cases i <;> simp [f]
    have hd0 : HasDerivAt (fun t : ℝ ↦ (q 0 * t) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³))
        ((q 0 * 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³)) (q 1) :=
      ((hasDerivAt_id (q 1)).const_mul (q 0)).smul_const _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³))
        ((1 : ℝ) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³)) (q 1) :=
      (hasDerivAt_id (q 1)).smul_const _
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ ((1 / 2 : ℝ) * q 0 ^ 2 * t) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        (((1 / 2 : ℝ) * q 0 ^ 2 * 1) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³)) (q 1) :=
      ((hasDerivAt_id (q 1)).const_mul ((1 / 2 : ℝ) * q 0 ^ 2)).smul_const _
    have hd : HasDerivAt (fun t : ℝ ↦ (q 0 * t) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          t • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * q 0 ^ 2 * t) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        ((q 0 * 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          (1 : ℝ) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * q 0 ^ 2 * 1) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³)) (q 1) :=
      (hd0.add hd1).add hd2
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  · intro q; rw [partialU_eq_deriv (hraw_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ raw (toLp 2 ![t, q 1])) =
        fun t : ℝ ↦ (-t) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * t ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          (1 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext t; ext i; fin_cases i <;> simp [raw]
    have hd0 : HasDerivAt (fun t : ℝ ↦ (-t) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³))
        ((-1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³)) (q 0) :=
      (hasDerivAt_id (q 0)).neg.smul_const _
    have hd1 : HasDerivAt
        (fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³))
        (((1 / 2 : ℝ) * ((2 : ℕ) * q 0 ^ (2 - 1))) •
          (EuclideanSpace.single 1 (1 : ℝ) : ℝ³)) (q 0) :=
      ((hasDerivAt_pow 2 (q 0)).const_mul (1 / 2 : ℝ)).smul_const _
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * t ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          (1 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        ((-1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          (((1 / 2 : ℝ) * ((2 : ℕ) * q 0 ^ (2 - 1))) •
            (EuclideanSpace.single 1 (1 : ℝ) : ℝ³)) + 0) (q 0) :=
      (hd0.add hd1).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  · intro q; rw [partialV_eq_deriv (hν_c.differentiable (by simp) q)]
    have hconst : (fun t : ℝ ↦ ν (toLp 2 ![q 0, t])) = fun _ ↦ ν q := by
      funext t; simp [ν, invDen, raw]
    rw [hconst]; simp

/-- The standard second-kind parabolic front `f(u, v) = (u v, v, ½ u² v)` on `Set.univ` around
`0` is strongly adapted of the second kind (and hence `IsSecondKindAdapted`), with
`skN f ν 0 = 0`, proving non-vacuity of `WaveFront.IsSecondKindAdapted` and
`WaveFront.IsStronglyAdaptedSecondKind`. -/
theorem isStronglyAdaptedSecondKind_standardModel :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0 * q 1, q 1, (1 / 2 : ℝ) * q 0 ^ 2 * q 1]
    let h : ℝ² → ℝ³ := fun q ↦ toLp 2 ![1, 0, q 0]
    let raw : ℝ² → ℝ³ := fun q ↦ toLp 2 ![-q 0, (1 / 2 : ℝ) * q 0 ^ 2, 1]
    let ν : ℝ² → ℝ³ := fun q ↦ (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹ • raw q
    IsStronglyAdaptedSecondKind f ν h (fun _ ↦ 0) Set.univ 0 ∧ skN f ν 0 = 0 := by
  intro f h raw ν
  obtain ⟨hf_c, hh_c, hraw_c, hinv_c, hν_c, hfu, hfv, hraw_u, hν_v⟩ := skModel_smooth_and_partials
  have hden_pos : ∀ q : ℝ², 0 < 1 + (1 / 2 : ℝ) * q 0 ^ 2 := fun q ↦ by positivity
  have hsq : ∀ q : ℝ², ‖raw q‖ ^ 2 = (1 + (1 / 2 : ℝ) * q 0 ^ 2) ^ 2 := fun q ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, raw]; ring
  have hunit : ∀ q : ℝ², ‖ν q‖ = 1 := fun q ↦ by
    have hnr : ‖raw q‖ = 1 + (1 / 2 : ℝ) * q 0 ^ 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (raw q)), hsq q, Real.sqrt_sq (hden_pos q).le]
    rw [show ν q = (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹ • raw q from rfl, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hden_pos q), hnr, inv_mul_cancel₀ (hden_pos q).ne']
  have hraw_orth_h : ∀ q : ℝ², inner ℝ (h q) (raw q) = 0 := fun q ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [h, raw]
  have hraw_orth_fv : ∀ q : ℝ², inner ℝ (partialV f q) (raw q) = 0 := fun q ↦ by
    rw [hfv q, EuclideanSpace.inner_eq_star_dotProduct]; simp [raw]; ring
  have hsk : IsSecondKindAdapted f ν h (fun _ ↦ 0) Set.univ 0 := by
    refine ⟨⟨⟨isOpen_univ, hf_c.contDiffOn, hν_c.contDiffOn, fun q _ ↦ ⟨hunit q, ?_, ?_⟩⟩,
      fun q _ w hfw hνw ↦ ?_⟩, Set.mem_univ 0, hh_c.contDiffOn, contDiff_const.contDiffOn, rfl,
      fun q _ ↦ ?_, fun q _ ↦ ?_, fun q _ ↦ ?_⟩
    · rw [hfu q, show ν q = (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹ • raw q from rfl,
        real_inner_smul_left, real_inner_smul_right, hraw_orth_h q, mul_zero, mul_zero]
    · rw [show ν q = (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹ • raw q from rfl, real_inner_smul_right,
        hraw_orth_fv q, mul_zero]
    · rw [fderiv_eq_partialU_add_partialV, hfu q, hfv q] at hfw
      have hw1 : w 1 = 0 := by simpa [h] using congrArg (fun v : ℝ³ ↦ v 1) hfw
      have hν_u_q : w 0 • partialU ν q = 0 := by
        rw [fderiv_eq_partialU_add_partialV, hw1, hν_v q] at hνw; simpa using hνw
      rcases smul_eq_zero.mp hν_u_q with hw0 | hnu0
      · ext i; fin_cases i <;> simp [hw0, hw1]
      · exfalso
        have hpu := partialU_smul (hinv_c.differentiable (by simp) q)
          (hraw_c.differentiable (by simp) q)
        change partialU ν q = _ at hpu; rw [hnu0] at hpu
        have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ (h q) v) hpu.symm
        simp only [inner_zero_right, inner_add_right, real_inner_smul_right, hraw_u q] at hdot
        have horth : inner ℝ (h q) (toLp 2 ![-q 0, (1 / 2 : ℝ) * q 0 ^ 2, 1]) = 0 :=
          hraw_orth_h q
        have hin : inner ℝ (h q) (toLp 2 ![-1, q 0, 0]) = -1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [h]
        rw [horth, mul_zero, zero_add, hin, mul_neg_one, neg_eq_zero, inv_eq_zero] at hdot
        exact (hden_pos q).ne' hdot
    · rw [hfu q, zero_smul, add_zero]
    · rw [show ν q = (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹ • raw q from rfl, real_inner_smul_right,
        hraw_orth_h q, mul_zero]
    · rw [tripleProduct3_eq_inner_cross3_left]
      have hcr : cross3 (h q) (partialV f q) = raw q := by
        rw [hfv q]; ext i; fin_cases i
        · simp [cross3_apply_zero, raw, h]
        · simp [cross3_apply_one, raw, h]; ring
        · simp [cross3_apply_two, raw, h]
      rw [hcr, show ν q = (1 + (1 / 2 : ℝ) * q 0 ^ 2)⁻¹ • raw q from rfl,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hsq q]
      exact mul_pos (inv_pos.mpr (hden_pos q)) (sq_pos_of_pos (hden_pos q))
  refine ⟨⟨hsk, ?_⟩, ?_⟩
  · have hfv_u : partialV (partialU f) 0 = h 0 := by
      rw [(hsk.basic_deriv_identities (Set.mem_univ 0)).1]; simp
    rw [hfv_u, hfv 0, EuclideanSpace.inner_eq_star_dotProduct]; simp [h]
  · rw [skN_def, hν_v 0, inner_zero_right, neg_zero]

/-- Negative witness: the constant zero map is not a second-kind adapted wave front (violating
both the unit-normal condition and positive triple product). -/
theorem not_isSecondKindAdapted_zero (U : Set ℝ²) (p : ℝ²) :
    ¬ IsSecondKindAdapted (0 : ℝ² → ℝ³) (0 : ℝ² → ℝ³) (0 : ℝ² → ℝ³) (fun _ ↦ 0) U p := by
  intro ha
  have h1 := ha.norm_normal_eq_one ha.mem_domain
  simp at h1

end

end WaveFront
