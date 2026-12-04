module

public import PaperLib.Geometry.WaveFront.CuspidalEdge

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cuspidal-Edge Principal Curvatures and Boundedness (`WaveFront.CuspidalEdgeCurvature`)

Principal-curvature geometry, smooth extended null vector fields, first-order derivatives along the
singular locus, and rational boundedness/continuity of the Gaussian curvature near a cuspidal edge
in a first-kind adapted coordinate system ($f_v = (v - v_0) h$):

1. **Bounded principal curvature $\kappa$, Gauss identifier factorization, and sign change**:
   `WaveFront.ceA`, `WaveFront.ceB`, `WaveFront.ceSignedB`, `WaveFront.ceKappa`,
   `WaveFront.ceKappaHat`, `WaveFront.ceKappaTilde`, `WaveFront.ceGaussCurv`,
   `WaveFront.cePrincipalV`. We prove smoothness of $\kappa, \hat{\kappa}, \bm{V}$ near the
   singular curve, exact factorization $\Lambda = \kappa \hat{\kappa}$ with $\hat{\kappa} \neq 0$,
   the sign change of the unbounded principal curvature $\tilde{\kappa}$ across the singular curve,
   non-vanishing of $d\nu(p)$, that $\kappa$ is a smooth identifier of the Gauss map, and that
   $\bm{V}$ is a smooth extended null vector field of $\nu$ along $S(\nu) = \{\kappa = 0\}$.
2. **First-order derivatives along the singular locus**:
   exact formulas $\partial_v \tilde{L} = -\tilde{\Gamma}^2_{11} \tilde{N}$,
   $$\partial_v \kappa = -\frac{1}{2\kappa_c}\left(4\kappa_t^2 + \kappa_s\kappa_c^2\right)
     \left(\frac{\tilde{E}\tilde{G}-\tilde{F}^2}{\tilde{E}}\right)^{1/4},$$
   and
   $$\bm{V}\kappa = \frac{1}{2\kappa_c}\left(4\kappa_t^3 + \kappa_i\kappa_c^2\right)
     \left(\frac{(\tilde{E}\tilde{G}-\tilde{F}^2)^3}{\tilde{E}}\right)^{1/4}$$
   along the singular curve `q 1 = p 1` near `p`.
3. **Rational boundedness, rational continuity, and local boundedness of $K$**:
   complete characterization of `IsRationallyBoundedAt (ceGaussCurv f h ν p) p` ($\iff \kappa_\nu(p)
   = 0$), `IsRationallyContinuousAt (ceGaussCurv f h ν p) p` ($\iff \kappa_\nu(p) =
   \partial_u\kappa_\nu(p) = 0$), and local boundedness of $K$ near $p$ ($\iff \kappa_\nu = 0$
   along the singular curve near $p$).

## Main declarations

* `WaveFront.ceKappa`, `WaveFront.ceKappaHat`, `WaveFront.ceKappaTilde`, `WaveFront.ceGaussCurv`,
  `WaveFront.cePrincipalV`.
* `WaveFront.IsFirstKindAdapted.gaussIdentifier_eq_ceKappa_mul_ceKappaHat`,
  `WaveFront.IsFirstKindAdapted.fderiv_normal_ne_zero`,
  `WaveFront.IsFirstKindAdapted.isPlanarIdentifierAt_ceKappa`,
  `WaveFront.IsFirstKindAdapted.ceKappaTilde_sign_change`,
  `WaveFront.IsFirstKindAdapted.isPlanarNullFieldAt_cePrincipalV`.
* `WaveFront.IsFirstKindAdapted.partialV_ceKappa_on_axis`,
  `WaveFront.IsFirstKindAdapted.dirDeriv_cePrincipalV_ceKappa_on_axis`,
  `WaveFront.IsFirstKindAdapted.isRationallyBoundedAt_ceGaussCurv_iff`,
  `WaveFront.IsFirstKindAdapted.isRationallyContinuousAt_ceGaussCurv_iff`,
  `WaveFront.IsFirstKindAdapted.bounded_ceGaussCurv_iff`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Principal curvatures, Gauss identifier factorization, and principal vector field -/

/-- Auxiliary function $\tilde{A}(q) = \tilde{E}\tilde{N} - 2(v - v_0)\tilde{F}\tilde{M}
+ (v - v_0)\tilde{G}\tilde{L}$ appearing in the principal-curvature formulas on a first-kind
adapted system. -/
def ceA (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  ceE f q * ceN h ν q - 2 * (q 1 - p 1) * ceF f h q * ceM h ν q +
    (q 1 - p 1) * ceG h q * ceL f ν q

/-- Discriminant radicand $\tilde{B}(q)^2 = \tilde{A}(q)^2 - 4(v - v_0)(\tilde{E}\tilde{G}
-\tilde{F}^2)(\tilde{L}\tilde{N} - (v - v_0)\tilde{M}^2)$ (nonnegative and strictly positive on
`q 1 = p 1` where it equals $(\tilde{E}\tilde{N})^2 > 0$). -/
def ceB (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  Real.sqrt (ceA f h ν p q ^ 2 -
    4 * (q 1 - p 1) * ceDet f h q * (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2))

/-- Signed square root `sign(ceN(p)) * ceB(q)` so that `ceA + ceSignedB` equals `2 * ceE * ceN ≠ 0`
along the singular curve `q 1 = p 1` near `p`. -/
def ceSignedB (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  (if 0 < ceN h ν p then 1 else -1) * ceB f h ν p q

/-- Bounded principal curvature $\kappa$ on a first-kind adapted system:
$$\kappa(q) = \frac{2(\tilde{L}\tilde{N} - (v - v_0)\tilde{M}^2)}
  {\tilde{A}(q) + \tilde{B}_s(q)}.$$ -/
def ceKappa (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  2 * (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) /
    (ceA f h ν p q + ceSignedB f h ν p q)

/-- Smooth nonvanishing complementary factor $\hat{\kappa}$ on a first-kind adapted system:
$$\hat{\kappa}(q) = \frac{\tilde{A}(q) + \tilde{B}_s(q)}{2\sqrt{\tilde{E}\tilde{G}-\tilde{F}^2}}$$
satisfying $\Lambda(q) = \kappa(q) \hat{\kappa}(q)$ and $\hat{\kappa}(p) \neq 0$. -/
def ceKappaHat (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  (ceA f h ν p q + ceSignedB f h ν p q) / (2 * Real.sqrt (ceDet f h q))

/-- Unbounded principal curvature $\tilde{\kappa}(q) = \hat{\kappa}(q) / ((v - v_0) \sqrt{\tilde{E}
\tilde{G}-\tilde{F}^2})$ on regular points (`q 1 ≠ p 1`). -/
def ceKappaTilde (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  (ceA f h ν p q + ceSignedB f h ν p q) / (2 * (q 1 - p 1) * ceDet f h q)

/-- Gaussian curvature $K(q) = \kappa(q) \tilde{\kappa}(q) = (\tilde{L}\tilde{N} - (v - v_0)
\tilde{M}^2) / ((v - v_0)(\tilde{E}\tilde{G}-\tilde{F}^2))$ on regular points (`q 1 ≠ p 1`). -/
def ceGaussCurv (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) / ((q 1 - p 1) * ceDet f h q)

/-- Smooth principal vector field $\bm{V}$ associated to the bounded principal curvature $\kappa$
on a first-kind adapted system:
$$\bm{V}(q) = (\tilde{N}(q) - (v - v_0)\tilde{G}(q)\kappa(q),\,
  -\tilde{M}(q) + \tilde{F}(q)\kappa(q)).$$
Along `q 1 = p 1`, $\bm{V} = (\tilde{N}, -\kappa_t \sqrt{\tilde{E}\tilde{G}-\tilde{F}^2})$ and
$d\nu_q(\bm{V}(q)) = 0$ on $S(\nu) = \{\kappa = 0\}$. -/
def cePrincipalV (f h ν : ℝ² → ℝ³) (p q : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![ceN h ν q - (q 1 - p 1) * ceG h q * ceKappa f h ν p q,
    -ceM h ν q + ceF f h q * ceKappa f h ν p q]

/-- Definitional unfolding of `WaveFront.ceA`. -/
theorem ceA_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceA f h ν p q = ceE f q * ceN h ν q - 2 * (q 1 - p 1) * ceF f h q * ceM h ν q +
      (q 1 - p 1) * ceG h q * ceL f ν q := rfl

/-- Definitional unfolding of `WaveFront.ceB`. -/
theorem ceB_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceB f h ν p q = Real.sqrt (ceA f h ν p q ^ 2 -
      4 * (q 1 - p 1) * ceDet f h q * (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2)) :=
  rfl

/-- Definitional unfolding of `WaveFront.ceSignedB`. -/
theorem ceSignedB_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceSignedB f h ν p q = (if 0 < ceN h ν p then 1 else -1) * ceB f h ν p q := rfl

/-- Definitional unfolding of `WaveFront.ceKappa`. -/
theorem ceKappa_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceKappa f h ν p q = 2 * (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) /
      (ceA f h ν p q + ceSignedB f h ν p q) := rfl

/-- Definitional unfolding of `WaveFront.ceKappaHat`. -/
theorem ceKappaHat_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceKappaHat f h ν p q =
      (ceA f h ν p q + ceSignedB f h ν p q) / (2 * Real.sqrt (ceDet f h q)) := rfl

/-- Definitional unfolding of `WaveFront.ceKappaTilde`. -/
theorem ceKappaTilde_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceKappaTilde f h ν p q =
      (ceA f h ν p q + ceSignedB f h ν p q) / (2 * (q 1 - p 1) * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.ceGaussCurv`. -/
theorem ceGaussCurv_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    ceGaussCurv f h ν p q =
      (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) /
        ((q 1 - p 1) * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.cePrincipalV`. -/
theorem cePrincipalV_def (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    cePrincipalV f h ν p q =
      WithLp.toLp 2 ![ceN h ν q - (q 1 - p 1) * ceG h q * ceKappa f h ν p q,
        -ceM h ν q + ceF f h q * ceKappa f h ν p q] := rfl

/-- First coordinate of `WaveFront.cePrincipalV`. -/
@[simp] theorem cePrincipalV_apply_zero (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    cePrincipalV f h ν p q 0 = ceN h ν q - (q 1 - p 1) * ceG h q * ceKappa f h ν p q := rfl

/-- Second coordinate of `WaveFront.cePrincipalV`. -/
@[simp] theorem cePrincipalV_apply_one (f h ν : ℝ² → ℝ³) (p q : ℝ²) :
    cePrincipalV f h ν p q 1 = -ceM h ν q + ceF f h q * ceKappa f h ν p q := rfl

namespace IsFirstKindAdapted

variable {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}

/-- Values of `ceA` and `ceB` along the singular curve `q 1 = p 1`. -/
theorem ceA_ceB_on_axis {q : ℝ²} (hqv : q 1 = p 1) :
    ceA f h ν p q = ceE f q * ceN h ν q ∧
    ceB f h ν p q = |ceE f q * ceN h ν q| := by
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  constructor
  · simp [ceA, h0]
  · simp [ceB, ceA, h0, Real.sqrt_sq_eq_abs]

/-- At `q = p`, `ceA + ceSignedB = 2 * ceE(p) * ceN(p) ≠ 0`. -/
theorem ceA_add_ceSignedB_at_p (ha : IsFirstKindAdapted f ν h U p) :
    ceA f h ν p p + ceSignedB f h ν p p = 2 * ceE f p * ceN h ν p ∧
    ceA f h ν p p + ceSignedB f h ν p p ≠ 0 := by
  have hE := (ha.ceDet_pos ha.mem_domain).2.1
  have hN := ha.ceN_ne_zero_on_axis ha.mem_domain rfl
  obtain ⟨hA, hB⟩ := ceA_ceB_on_axis (f := f) (h := h) (ν := ν) (p := p) (q := p) rfl
  have hsum : ceA f h ν p p + ceSignedB f h ν p p = 2 * ceE f p * ceN h ν p := by
    rw [ceSignedB, hA, hB]
    by_cases hpos : 0 < ceN h ν p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), abs_of_pos (mul_pos hE hpos)]; ring
    · have hneg : ceN h ν p < 0 := lt_of_le_of_ne (not_lt.mp hpos) hN
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), abs_of_neg (mul_neg_of_pos_of_neg hE hneg)]
      ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hE.ne') hN

/-- Along the singular curve `q 1 = p 1` at any `q ∈ U` with `ceN(p) * ceN(q) > 0`,
`ceA + ceSignedB = 2 * ceE(q) * ceN(q)`, `ceKappa(q) = ceKappaNu(q)`, and `ceKappaHat(q) ≠ 0`. -/
theorem ceKappa_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) (hsame : 0 < ceN h ν p * ceN h ν q) :
    ceA f h ν p q + ceSignedB f h ν p q = 2 * ceE f q * ceN h ν q ∧
    ceKappa f h ν p q = ceKappaNu f ν q ∧
    ceKappaHat f h ν p q = ceE f q * ceN h ν q / Real.sqrt (ceDet f h q) ∧
    ceKappaHat f h ν p q ≠ 0 := by
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  have hN := ha.ceN_ne_zero_on_axis hq hqv
  obtain ⟨hA, hB⟩ := ceA_ceB_on_axis (f := f) (h := h) (ν := ν) (p := p) hqv
  have hsum : ceA f h ν p q + ceSignedB f h ν p q = 2 * ceE f q * ceN h ν q := by
    rw [ceSignedB, hA, hB]
    by_cases hpos : 0 < ceN h ν p
    · have hqpos : 0 < ceN h ν q := pos_of_mul_pos_right hsame hpos.le
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), abs_of_pos (mul_pos hE hqpos)]; ring
    · have hpneg : ceN h ν p < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) (ha.ceN_ne_zero_on_axis ha.mem_domain rfl)
      have hqneg : ceN h ν q < 0 := neg_of_mul_pos_right hsame hpneg.le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
        abs_of_neg (mul_neg_of_pos_of_neg hE hqneg)]; ring
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  have hsq : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  refine ⟨hsum, ?_, ?_, ?_⟩
  · rw [ceKappa, ceKappaNu_def, hsum, h0]; field_simp [hE.ne', hN]; ring
  · rw [ceKappaHat, hsum]; field_simp [hsq]
  · rw [ceKappaHat, hsum]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hE.ne') hN)
      (mul_ne_zero two_ne_zero hsq)

/-- Specialization of `ceKappa_on_axis` at `q = p`. -/
theorem ceKappa_at_p (ha : IsFirstKindAdapted f ν h U p) :
    ceKappa f h ν p p = ceKappaNu f ν p ∧
    ceKappaHat f h ν p p = ceE f p * ceN h ν p / Real.sqrt (ceDet f h p) ∧
    ceKappaHat f h ν p p ≠ 0 := by
  have hN := ha.ceN_ne_zero_on_axis ha.mem_domain rfl
  have h := ha.ceKappa_on_axis ha.mem_domain rfl (mul_self_pos.mpr hN)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Smoothness (`C^∞`) of `ceKappa`, `ceKappaHat`, and `cePrincipalV` at any `q ∈ U` with
`q 1 = p 1` and `0 < ceN h ν p * ceN h ν q` (in particular, at `q = p` and on a neighborhood of
`p` along the singular curve). -/
theorem contDiffAt_ceKappa_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) (hsame : 0 < ceN h ν p * ceN h ν q) :
    ContDiffAt ℝ ∞ (ceKappa f h ν p) q ∧
    ContDiffAt ℝ ∞ (ceKappaHat f h ν p) q ∧
    ContDiffAt ℝ ∞ (cePrincipalV f h ν p) q := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  obtain ⟨hEc, hFc, hGc, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  have hE_at := hEc.contDiffAt hnhds
  have hF_at := hFc.contDiffAt hnhds
  have hG_at := hGc.contDiffAt hnhds
  have hD_at := hDc.contDiffAt hnhds
  have hL_at := hLc.contDiffAt hnhds
  have hM_at := hMc.contDiffAt hnhds
  have hN_at := hNc.contDiffAt hnhds
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_at : ContDiffAt ℝ ∞ (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.contDiff.contDiffAt.sub contDiffAt_const
  have hA_at : ContDiffAt ℝ ∞ (ceA f h ν p) q :=
    ((hE_at.mul hN_at).sub (((contDiffAt_const.mul hv_at).mul hF_at).mul hM_at)).add
      ((hv_at.mul hG_at).mul hL_at)
  have hrad_at : ContDiffAt ℝ ∞
      (fun r ↦ ceA f h ν p r ^ 2 -
        4 * (r 1 - p 1) * ceDet f h r *
          (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2)) q :=
    (hA_at.pow 2).sub
      ((((contDiffAt_const.mul hv_at).mul hD_at).mul
        ((hL_at.mul hN_at).sub (hv_at.mul (hM_at.pow 2)))))
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  have hrad_ne : ceA f h ν p q ^ 2 -
      4 * (q 1 - p 1) * ceDet f h q *
        (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) ≠ 0 := by
    rw [h0, mul_zero, zero_mul, zero_mul, sub_zero,
      (ceA_ceB_on_axis (f := f) (h := h) (ν := ν) (p := p) hqv).1]
    exact pow_ne_zero 2 (mul_ne_zero (ha.ceDet_pos hq).2.1.ne'
      (ha.ceN_ne_zero_on_axis hq hqv))
  have hB_at : ContDiffAt ℝ ∞ (ceB f h ν p) q := hrad_at.sqrt hrad_ne
  have hsB_at : ContDiffAt ℝ ∞ (ceSignedB f h ν p) q := contDiffAt_const.mul hB_at
  have hden_at : ContDiffAt ℝ ∞ (fun r ↦ ceA f h ν p r + ceSignedB f h ν p r) q :=
    hA_at.add hsB_at
  have hden_ne : ceA f h ν p q + ceSignedB f h ν p q ≠ 0 := by
    rw [(ha.ceKappa_on_axis hq hqv hsame).1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ha.ceDet_pos hq).2.1.ne')
      (ha.ceN_ne_zero_on_axis hq hqv)
  have hnum_at : ContDiffAt ℝ ∞
      (fun r ↦ 2 * (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2)) q :=
    contDiffAt_const.mul ((hL_at.mul hN_at).sub (hv_at.mul (hM_at.pow 2)))
  have hκ_at : ContDiffAt ℝ ∞ (ceKappa f h ν p) q := hnum_at.div hden_at hden_ne
  have hsqD_at : ContDiffAt ℝ ∞ (fun r ↦ Real.sqrt (ceDet f h r)) q :=
    hD_at.sqrt (ha.ceDet_pos hq).1.ne'
  have hκhat_at : ContDiffAt ℝ ∞ (ceKappaHat f h ν p) q :=
    hden_at.div (contDiffAt_const.mul hsqD_at)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.ceDet_pos hq).1).ne')
  have hV_at : ContDiffAt ℝ ∞ (cePrincipalV f h ν p) q := by
    have h0' : ContDiffAt ℝ ∞
        (fun r ↦ ceN h ν r - (r 1 - p 1) * ceG h r * ceKappa f h ν p r) q :=
      hN_at.sub ((hv_at.mul hG_at).mul hκ_at)
    have h1' : ContDiffAt ℝ ∞ (fun r ↦ -ceM h ν r + ceF f h r * ceKappa f h ν p r) q :=
      hM_at.neg.add (hF_at.mul hκ_at)
    have hpair : ContDiffAt ℝ ∞ (fun r ↦
        ![ceN h ν r - (r 1 - p 1) * ceG h r * ceKappa f h ν p r,
          -ceM h ν r + ceF f h r * ceKappa f h ν p r]) q :=
      contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h0'; exact h1']
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp q hpair
  exact ⟨hκ_at, hκhat_at, hV_at⟩

/-- Smoothness (`C^∞`) of `ceKappa`, `ceKappaHat`, and `cePrincipalV` at `p`. -/
theorem contDiffAt_ceKappa_ceKappaHat_cePrincipalV (ha : IsFirstKindAdapted f ν h U p) :
    ContDiffAt ℝ ∞ (ceKappa f h ν p) p ∧
    ContDiffAt ℝ ∞ (ceKappaHat f h ν p) p ∧
    ContDiffAt ℝ ∞ (cePrincipalV f h ν p) p :=
  ha.contDiffAt_ceKappa_on_axis ha.mem_domain rfl
    (mul_self_pos.mpr (ha.ceN_ne_zero_on_axis ha.mem_domain rfl))

/-- Exact factorization `gaussIdentifier ν =ᶠ[𝓝 p] ceKappa * ceKappaHat`, with `ceKappaHat p ≠ 0`,
showing that `ceKappa` is a smooth identifier of the Gauss map near `p`. -/
theorem gaussIdentifier_eq_ceKappa_mul_ceKappaHat (ha : IsFirstKindAdapted f ν h U p) :
    gaussIdentifier ν =ᶠ[𝓝 p] fun q ↦ ceKappa f h ν p q * ceKappaHat f h ν p q := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hden_cont : ContinuousAt (fun q ↦ ceA f h ν p q + ceSignedB f h ν p q) p := by
    obtain ⟨_, hκhat, _⟩ := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV
    have hsqD_at : ContDiffAt ℝ ∞ (fun q ↦ Real.sqrt (ceDet f h q)) p :=
      (ha.contDiffOn_fundamentals.2.2.2.1.contDiffAt hnhds).sqrt (ha.ceDet_pos ha.mem_domain).1.ne'
    have hev : (fun q ↦ ceA f h ν p q + ceSignedB f h ν p q) =ᶠ[𝓝 p]
        fun q ↦ ceKappaHat f h ν p q * (2 * Real.sqrt (ceDet f h q)) :=
      Filter.eventually_of_mem hnhds fun q hq ↦ by
        dsimp only [ceKappaHat]
        exact (div_mul_cancel₀ _
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.ceDet_pos hq).1).ne')).symm
    exact ((hκhat.continuousAt.mul (continuousAt_const.mul hsqD_at.continuousAt)).congr hev.symm)
  have hden_ne : ∀ᶠ q in 𝓝 p, ceA f h ν p q + ceSignedB f h ν p q ≠ 0 :=
    hden_cont.eventually_ne ha.ceA_add_ceSignedB_at_p.2
  filter_upwards [hnhds, hden_ne] with q hq hden0
  rw [ha.gaussIdentifier_eq hq, ceKappa, ceKappaHat]
  have hsq : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr (ha.ceDet_pos hq).1).ne'
  field_simp [hden0, hsq]

/-- At a first-kind adapted singular point `p`, the differential of the Gauss map `ν` is
nonzero (so `ν` has rank at least `1`). -/
theorem fderiv_normal_ne_zero (ha : IsFirstKindAdapted f ν h U p) :
    fderiv ℝ ν p ≠ 0 := by
  intro h0
  have hνv : partialV ν p = 0 := by rw [partialV_def, h0]; simp
  have hN0 : ceN h ν p = 0 := by rw [ceN_def, hνv, inner_zero_right, neg_zero]
  exact ha.ceN_ne_zero_on_axis ha.mem_domain rfl hN0

/-- The bounded principal curvature `ceKappa` is a smooth planar identifier of the Gauss chart
`gaussChart ν p` at a first-kind adapted singular point `p`. -/
theorem isPlanarIdentifierAt_ceKappa (ha : IsFirstKindAdapted f ν h U p) :
    IsPlanarIdentifierAt (gaussChart ν p) (ceKappa f h ν p) p := by
  obtain ⟨hκc, hκhc, _⟩ := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV
  refine isPlanarIdentifierAt_gaussChart_of_mul ha.isOpen ha.mem_domain ha.contDiffOn_normal
    (fun r hr ↦ ha.norm_normal_eq_one hr) hκc hκhc ha.ceKappa_at_p.2.2 ?_
  filter_upwards [ha.gaussIdentifier_eq_ceKappa_mul_ceKappaHat] with q hq; rw [hq, mul_comm]

/-- Sign change of the unbounded principal curvature $\tilde{\kappa}$ on a first-kind adapted
wave front: on a neighborhood of `p`, `(q 1 - p 1) * ceN(p) * ceKappaTilde(q) > 0` for all
regular points `q 1 ≠ p 1`, so $\tilde{\kappa}$ changes sign across the singular curve
`q 1 = p 1`. -/
theorem ceKappaTilde_sign_change (ha : IsFirstKindAdapted f ν h U p) :
    ∀ᶠ q in 𝓝 p, q 1 ≠ p 1 → 0 < (q 1 - p 1) * ceN h ν p * ceKappaTilde f h ν p q := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hN := ha.ceN_ne_zero_on_axis ha.mem_domain rfl
  have hE := (ha.ceDet_pos ha.mem_domain).2.1
  have hprod_pos : 0 < ceN h ν p * (ceA f h ν p p + ceSignedB f h ν p p) := by
    rw [ha.ceA_add_ceSignedB_at_p.1]
    have : ceN h ν p * (2 * ceE f p * ceN h ν p) = 2 * ceE f p * (ceN h ν p) ^ 2 := by ring
    rw [this]; positivity
  have hden_cont : ContinuousAt (fun q ↦ ceA f h ν p q + ceSignedB f h ν p q) p := by
    obtain ⟨_, hκhat, _⟩ := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV
    have hsqD_at : ContDiffAt ℝ ∞ (fun q ↦ Real.sqrt (ceDet f h q)) p :=
      (ha.contDiffOn_fundamentals.2.2.2.1.contDiffAt hnhds).sqrt (ha.ceDet_pos ha.mem_domain).1.ne'
    have hev : (fun q ↦ ceA f h ν p q + ceSignedB f h ν p q) =ᶠ[𝓝 p]
        fun q ↦ ceKappaHat f h ν p q * (2 * Real.sqrt (ceDet f h q)) :=
      Filter.eventually_of_mem hnhds fun q hq ↦ by
        dsimp only [ceKappaHat]
        exact (div_mul_cancel₀ _
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.ceDet_pos hq).1).ne')).symm
    exact ((hκhat.continuousAt.mul (continuousAt_const.mul hsqD_at.continuousAt)).congr hev.symm)
  have hpos_ev : ∀ᶠ q in 𝓝 p, 0 < ceN h ν p * (ceA f h ν p q + ceSignedB f h ν p q) :=
    (continuousAt_const.mul hden_cont).eventually (lt_mem_nhds hprod_pos)
  filter_upwards [hnhds, hpos_ev] with q hq hpos hne
  have hdet := (ha.ceDet_pos hq).1
  have hv0 : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [ceKappaTilde]
  have heq : (q 1 - p 1) * ceN h ν p *
      ((ceA f h ν p q + ceSignedB f h ν p q) / (2 * (q 1 - p 1) * ceDet f h q)) =
      (ceN h ν p * (ceA f h ν p q + ceSignedB f h ν p q)) / (2 * ceDet f h q) := by
    field_simp [hv0, hdet.ne']
  rw [heq]
  exact div_pos hpos (by positivity)

/-- Quadratic characteristic equation satisfied by `ceKappa` on a neighborhood of any `q ∈ U`
with `q 1 = p 1` and `0 < ceN h ν p * ceN h ν q`:
`(r 1 - p 1) * ceDet * κ² - ceA * κ + (ceL * ceN - (r 1 - p 1) * ceM²) = 0`. -/
theorem ceKappa_quadratic_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) (hsame : 0 < ceN h ν p * ceN h ν q) :
    ∀ᶠ r in 𝓝 q,
      (r 1 - p 1) * ceDet f h r * ceKappa f h ν p r ^ 2 -
        ceA f h ν p r * ceKappa f h ν p r +
        (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2) = 0 := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  obtain ⟨hEc, hFc, hGc, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_c : ContinuousAt (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.continuous.continuousAt.sub continuousAt_const
  have hrad_c : ContinuousAt (fun r ↦ ceA f h ν p r ^ 2 -
      4 * (r 1 - p 1) * ceDet f h r *
        (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2)) q := by
    have hA_c : ContinuousAt (ceA f h ν p) q :=
      (((hEc.contDiffAt hnhds).continuousAt.mul (hNc.contDiffAt hnhds).continuousAt).sub
        (((continuousAt_const.mul hv_c).mul (hFc.contDiffAt hnhds).continuousAt).mul
          (hMc.contDiffAt hnhds).continuousAt)).add
        ((hv_c.mul (hGc.contDiffAt hnhds).continuousAt).mul (hLc.contDiffAt hnhds).continuousAt)
    exact (hA_c.pow 2).sub
      (((continuousAt_const.mul hv_c).mul (hDc.contDiffAt hnhds).continuousAt).mul
        (((hLc.contDiffAt hnhds).continuousAt.mul (hNc.contDiffAt hnhds).continuousAt).sub
          (hv_c.mul ((hMc.contDiffAt hnhds).continuousAt.pow 2))))
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  have hrad_pos_q : 0 < ceA f h ν p q ^ 2 -
      4 * (q 1 - p 1) * ceDet f h q *
        (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) := by
    rw [h0, mul_zero, zero_mul, zero_mul, sub_zero,
      (ceA_ceB_on_axis (f := f) (h := h) (ν := ν) (p := p) hqv).1]
    exact sq_pos_of_ne_zero (mul_ne_zero (ha.ceDet_pos hq).2.1.ne'
      (ha.ceN_ne_zero_on_axis hq hqv))
  have hrad_pos : ∀ᶠ r in 𝓝 q, 0 < ceA f h ν p r ^ 2 -
      4 * (r 1 - p 1) * ceDet f h r *
        (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2) :=
    hrad_c.eventually (lt_mem_nhds hrad_pos_q)
  have hden_cont : ContinuousAt (fun r ↦ ceA f h ν p r + ceSignedB f h ν p r) q := by
    obtain ⟨_, hκhat, _⟩ := ha.contDiffAt_ceKappa_on_axis hq hqv hsame
    have hsqD_at : ContDiffAt ℝ ∞ (fun r ↦ Real.sqrt (ceDet f h r)) q :=
      (hDc.contDiffAt hnhds).sqrt (ha.ceDet_pos hq).1.ne'
    have hev : (fun r ↦ ceA f h ν p r + ceSignedB f h ν p r) =ᶠ[𝓝 q]
        fun r ↦ ceKappaHat f h ν p r * (2 * Real.sqrt (ceDet f h r)) :=
      Filter.eventually_of_mem hnhds fun r hr ↦ by
        dsimp only [ceKappaHat]
        exact (div_mul_cancel₀ _
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.ceDet_pos hr).1).ne')).symm
    exact ((hκhat.continuousAt.mul (continuousAt_const.mul hsqD_at.continuousAt)).congr hev.symm)
  have hden_ne_q : ceA f h ν p q + ceSignedB f h ν p q ≠ 0 := by
    rw [(ha.ceKappa_on_axis hq hqv hsame).1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ha.ceDet_pos hq).2.1.ne')
      (ha.ceN_ne_zero_on_axis hq hqv)
  have hden_ne : ∀ᶠ r in 𝓝 q, ceA f h ν p r + ceSignedB f h ν p r ≠ 0 :=
    hden_cont.eventually_ne hden_ne_q
  filter_upwards [hrad_pos, hden_ne] with r hrad hden0
  have hsBsq : ceSignedB f h ν p r ^ 2 =
      ceA f h ν p r ^ 2 - 4 * (r 1 - p 1) * ceDet f h r *
        (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2) := by
    rw [ceSignedB, mul_pow, ceB, Real.sq_sqrt hrad.le]
    by_cases hpos : 0 < ceN h ν p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]; ring
  rw [ceKappa]
  field_simp [hden0]
  linear_combination
    (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2) * hsBsq

/-- The principal vector field `cePrincipalV` is a smooth extended null vector field of the Gauss
map `gaussChart ν p` relative to the identifier `ceKappa` near `p`. -/
theorem isPlanarNullFieldAt_cePrincipalV (ha : IsFirstKindAdapted f ν h U p) :
    IsPlanarNullFieldAt (gaussChart ν p) (ceKappa f h ν p) (cePrincipalV f h ν p) p := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have hν_at : ContDiffAt ℝ ∞ ν p := ha.contDiffOn_normal.contDiffAt hnhds
  obtain ⟨_, hκhat_at, hV_at⟩ := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV
  have hV_ne : cePrincipalV f h ν p p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : ℝ² ↦ v 0) h0
    simp only [cePrincipalV, PiLp.toLp_apply, Matrix.cons_val_zero, sub_self, zero_mul, sub_zero,
      PiLp.zero_apply] at h1
    exact ha.ceN_ne_zero_on_axis ha.mem_domain rfl h1
  apply isPlanarNullFieldAt_gaussChart_of_fderiv hopen ha.mem_domain ha.contDiffOn_normal
    (fun r hr ↦ ha.norm_normal_eq_one hr) hV_at hV_ne
  have hκhat_ne : ∀ᶠ q in 𝓝 p, ceKappaHat f h ν p q ≠ 0 :=
    hκhat_at.continuousAt.eventually_ne ha.ceKappa_at_p.2.2
  filter_upwards [hnhds, ha.gaussIdentifier_eq_ceKappa_mul_ceKappaHat, hκhat_ne]
    with q hq hΛ hkh hκ0
  have hdet := (ha.ceDet_pos hq).1
  have hdet0 : ceDet f h q ≠ 0 := hdet.ne'
  have hΛ0 : gaussIdentifier ν q = 0 := by rw [hΛ, hκ0, zero_mul]
  have hLN0 : ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2 = 0 := by
    have h1 := ha.gaussIdentifier_eq hq
    rw [hΛ0] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right (Real.sqrt_pos.mpr hdet).ne'
  rw [fderiv_eq_partialU_add_partialV]
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  rw [hνu, hνv]
  set v0 : ℝ := cePrincipalV f h ν p q 0
  set v1 : ℝ := cePrincipalV f h ν p q 1
  have hv0 : v0 = ceN h ν q - (q 1 - p 1) * ceG h q * ceKappa f h ν p q := rfl
  have hv1 : v1 = -ceM h ν q + ceF f h q * ceKappa f h ν p q := rfl
  rw [hκ0, mul_zero, sub_zero] at hv0
  rw [hκ0, mul_zero, add_zero] at hv1
  have hcomb :
      v0 • (((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) • partialU f q +
          ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) • h q) +
      v1 • (((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q) •
          partialU f q +
          (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) • h q) =
      ((v0 * ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) +
        v1 * ((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q)) •
        partialU f q) +
      ((v0 * ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) +
        v1 * (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q)) •
        h q) := by
    simp only [smul_add, smul_smul, add_smul]
    abel
  rw [hcomb]
  have hc1 : v0 * ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) +
      v1 * ((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q) = 0 := by
    rw [hv0, hv1]; field_simp [hdet0]
    linear_combination -ceG h q * hLN0
  have hc2 : v0 * ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) +
      v1 * (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) = 0 := by
    rw [hv0, hv1]; field_simp [hdet0]
    linear_combination ceF f h q * hLN0
  rw [hc1, hc2, zero_smul, zero_smul, add_zero]

/-- Explicit value of `cePrincipalV` along the singular curve `q 1 = p 1` (assuming `ceN(p)` and
`ceN(q)` have the same sign): `V_1 = ceN` and `V_2 = -κ_t √(ceDet)`. -/
theorem cePrincipalV_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) (hsame : 0 < ceN h ν p * ceN h ν q) :
    cePrincipalV f h ν p q 0 = ceN h ν q ∧
    cePrincipalV f h ν p q 1 = -ceKappaT f h ν q * Real.sqrt (ceDet f h q) := by
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  have hκ := (ha.ceKappa_on_axis hq hqv hsame).2.1
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  have hsq : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  constructor
  · simp [cePrincipalV, h0]
  · simp only [cePrincipalV, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hκ, ceKappaNu_def, ceKappaT_def]
    field_simp [hE.ne', hsq]
    ring

/-! ### 2. First-order derivatives of `ceKappa` along the singular curve -/

/-- Along the singular curve `q 1 = p 1`, $\partial_v \tilde{L} = -\tilde{\Gamma}^2_{11}
\tilde{N}$. -/
theorem partialV_ceL_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) :
    partialV (ceL f ν) q = -ceGamma211 f h q * ceN h ν q := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  have hf_at := ha.contDiffOn_front.contDiffAt hnhds
  have hν_at := ha.contDiffOn_normal.contDiffAt hnhds
  have hL_ev : ceL f ν =ᶠ[𝓝 q] fun r ↦ inner ℝ (partialU (partialU f) r) (ν r) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ (ha.basic_deriv_identities hr).2.2.1.symm
  have hfuu_d : DifferentiableAt ℝ (partialU (partialU f)) q :=
    ((hf_at.partialU (m := ∞) (by simp)).partialU (m := 1) (by simp)).differentiableAt one_ne_zero
  have hν_d : DifferentiableAt ℝ ν q := hν_at.differentiableAt (by simp)
  have hLv : partialV (ceL f ν) q =
      inner ℝ (partialV (partialU (partialU f)) q) (ν q) +
      inner ℝ (partialU (partialU f) q) (partialV ν q) := by
    rw [partialV_def, hL_ev.fderiv_eq, ← partialV_def, partialV_inner hfuu_d hν_d]
  have hfuuv0 : partialV (partialU (partialU f)) q = 0 := by
    have hcomm := partialU_partialV_eq_partialV_partialU
      ((hf_at.partialU (m := 2) (by simp)).of_le (by simp))
    rw [← hcomm]
    have hfuv_ev : partialV (partialU f) =ᶠ[𝓝 q] fun r ↦ (r 1 - p 1) • partialU h r :=
      Filter.eventually_of_mem hnhds fun r hr ↦ (ha.basic_deriv_identities hr).1
    let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) q :=
      P1.differentiableAt.sub (differentiableAt_const _)
    have hv_u : partialU (fun r : ℝ² ↦ r 1 - p 1) q = 0 := by
      change partialU (fun r : ℝ² ↦ P1 r - p 1) q = 0
      rw [partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
        partialU_def, P1.fderiv]; simp [P1]
    have hhu_d : DifferentiableAt ℝ (partialU h) q :=
      ((ha.contDiffOn_h.contDiffAt hnhds).partialU (m := 1) (by simp)).differentiableAt one_ne_zero
    rw [partialU_def, hfuv_ev.fderiv_eq, ← partialU_def, partialU_smul hv_d hhu_d, hv_u,
      hqv, sub_self, zero_smul, zero_smul, add_zero]
  have hfuu_νv : inner ℝ (partialU (partialU f) q) (partialV ν q) =
      -ceGamma211 f h q * ceN h ν q := by
    rw [(ha.second_partials hq).1]
    have hfuνv : inner ℝ (partialU f q) (partialV ν q) = 0 := by
      rw [(ha.basic_deriv_identities hq).2.2.2.2.2.1, hqv, sub_self, neg_zero, zero_mul]
    have hhνv : inner ℝ (h q) (partialV ν q) = -ceN h ν q := by simp [ceN_def]
    have hννv : inner ℝ (ν q) (partialV ν q) = 0 := by
      rw [real_inner_comm]
      exact inner_fderiv_unitNormal_eq_zero hopen hq hν_d
        (fun r hr ↦ ha.norm_normal_eq_one hr) (EuclideanSpace.single 1 1)
    simp only [inner_add_left, real_inner_smul_left, hfuνv, hhνv, hννv]
    ring
  rw [hLv, hfuuv0, inner_zero_left, zero_add, hfuu_νv]

private theorem partialV_ceA_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) :
    DifferentiableAt ℝ (ceA f h ν p) q ∧
    partialV (ceA f h ν p) q =
      ceE f q * partialV (ceN h ν) q - 2 * ceF f h q * ceM h ν q + ceG h q * ceL f ν q := by
  have hnhds := ha.isOpen.mem_nhds hq
  obtain ⟨hEc, hFc, hGc, _, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) q = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) q = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  have hE_d := (hEc.contDiffAt hnhds).differentiableAt (by simp)
  have hF_d := (hFc.contDiffAt hnhds).differentiableAt (by simp)
  have hG_d := (hGc.contDiffAt hnhds).differentiableAt (by simp)
  have hL_d := (hLc.contDiffAt hnhds).differentiableAt (by simp)
  have hM_d := (hMc.contDiffAt hnhds).differentiableAt (by simp)
  have hN_d := (hNc.contDiffAt hnhds).differentiableAt (by simp)
  have h1 := hE_d.fun_mul hN_d
  have h2a := (differentiableAt_const (2 : ℝ)).fun_mul hv_d
  have h2b := h2a.fun_mul hF_d
  have h2 := h2b.fun_mul hM_d
  have h3a := hv_d.fun_mul hG_d
  have h3 := h3a.fun_mul hL_d
  refine ⟨(h1.fun_sub h2).fun_add h3, ?_⟩
  have hEv0 : partialV (ceE f) q = 0 := by
    rw [(ha.basic_deriv_identities hq).2.2.2.2.2.2.2.1, h0]; ring
  have hall : partialV (ceA f h ν p) q =
      (partialV (ceE f) q * ceN h ν q + ceE f q * partialV (ceN h ν) q -
        (((partialV (fun _ : ℝ² ↦ (2 : ℝ)) q * (q 1 - p 1) +
          2 * partialV (fun r : ℝ² ↦ r 1 - p 1) q) * ceF f h q +
          2 * (q 1 - p 1) * partialV (ceF f h) q) * ceM h ν q +
          2 * (q 1 - p 1) * ceF f h q * partialV (ceM h ν) q)) +
      ((partialV (fun r : ℝ² ↦ r 1 - p 1) q * ceG h q +
          (q 1 - p 1) * partialV (ceG h) q) * ceL f ν q +
          (q 1 - p 1) * ceG h q * partialV (ceL f ν) q) := by
    change partialV (fun r ↦ ceE f r * ceN h ν r -
        2 * (r 1 - p 1) * ceF f h r * ceM h ν r + (r 1 - p 1) * ceG h r * ceL f ν r) q = _
    have hp1 := partialV_add (h1.fun_sub h2) h3
    have hp2 := partialV_sub h1 h2
    have hp3 := partialV_mul hE_d hN_d
    have hp4 := partialV_mul h2b hM_d
    have hp5 := partialV_mul h2a hF_d
    have hp6 := partialV_mul (differentiableAt_const (2 : ℝ)) hv_d
    have hp7 := partialV_mul h3a hL_d
    have hp8 := partialV_mul hv_d hG_d
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using
      hp1.trans (by rw [hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  rw [hall, partialV_const, hv_v, h0, hEv0]; ring

/-- Exact transverse derivative $\partial_v \kappa$ along the singular curve `q 1 = p 1` at every
`q ∈ U` with `0 < ceN(p) * ceN(q)`:
$$\partial_v \kappa(q) = -\frac{\tilde{\Gamma}^2_{11} \tilde{N}}{\tilde{E}}
  - \frac{(\tilde{E}\tilde{M}-\tilde{F}\tilde{L})^2}{\tilde{E}^3 \tilde{N}}
  = -\frac{1}{2\kappa_c(q)}
    \left(4\kappa_t(q)^2 + \kappa_s(q)\kappa_c(q)^2\right)
    \left(\frac{\tilde{E}(q)\tilde{G}(q)-\tilde{F}(q)^2}{\tilde{E}(q)}\right)^{1/4}.$$ -/
theorem partialV_ceKappa_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) (hsame : 0 < ceN h ν p * ceN h ν q) :
    partialV (ceKappa f h ν p) q =
      -ceGamma211 f h q * ceN h ν q / ceE f q -
        (ceE f q * ceM h ν q - ceF f h q * ceL f ν q) ^ 2 / (ceE f q ^ 3 * ceN h ν q) ∧
    partialV (ceKappa f h ν p) q =
      -(4 * ceKappaT f h ν q ^ 2 + ceKappaS f h q * ceKappaC f h ν q ^ 2) /
          (2 * ceKappaC f h ν q) *
        (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) := by
  have hnhds := ha.isOpen.mem_nhds hq
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  have hN := ha.ceN_ne_zero_on_axis hq hqv
  obtain ⟨_, _, _, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  obtain ⟨hκ_at, _, _⟩ := ha.contDiffAt_ceKappa_on_axis hq hqv hsame
  obtain ⟨hA_d, hAv⟩ := ha.partialV_ceA_on_axis hq hqv
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) q = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) q = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  have h0 : q 1 - p 1 = 0 := sub_eq_zero.mpr hqv
  have hD_d := (hDc.contDiffAt hnhds).differentiableAt (by simp)
  have hL_d := (hLc.contDiffAt hnhds).differentiableAt (by simp)
  have hM_d := (hMc.contDiffAt hnhds).differentiableAt (by simp)
  have hN_d := (hNc.contDiffAt hnhds).differentiableAt (by simp)
  have hκ_d := hκ_at.differentiableAt (by simp)
  have hquad0 : partialV (fun r ↦ (r 1 - p 1) * ceDet f h r * ceKappa f h ν p r ^ 2 -
      ceA f h ν p r * ceKappa f h ν p r +
      (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2)) q = 0 := by
    have hev : (fun r ↦ (r 1 - p 1) * ceDet f h r * ceKappa f h ν p r ^ 2 -
        ceA f h ν p r * ceKappa f h ν p r +
        (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      ha.ceKappa_quadratic_on_axis hq hqv hsame
    rw [partialV_def, hev.fderiv_eq]; simp
  have ht1a := hv_d.fun_mul hD_d
  have hκ2_d : DifferentiableAt ℝ (fun r ↦ ceKappa f h ν p r ^ 2) q := hκ_d.pow 2
  have ht1 := ht1a.fun_mul hκ2_d
  have ht2 := hA_d.fun_mul hκ_d
  have hM2_d : DifferentiableAt ℝ (fun r ↦ ceM h ν r ^ 2) q := hM_d.pow 2
  have ht3a := hL_d.fun_mul hN_d
  have ht3b := hv_d.fun_mul hM2_d
  have ht3 := ht3a.fun_sub ht3b
  have hq_exp : partialV (fun r ↦ (r 1 - p 1) * ceDet f h r * ceKappa f h ν p r ^ 2 -
      ceA f h ν p r * ceKappa f h ν p r +
      (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2)) q =
      ((partialV (fun r : ℝ² ↦ r 1 - p 1) q * ceDet f h q + (q 1 - p 1) * partialV (ceDet f h) q) *
          ceKappa f h ν p q ^ 2 +
        (q 1 - p 1) * ceDet f h q * partialV (fun r ↦ ceKappa f h ν p r ^ 2) q -
        (partialV (ceA f h ν p) q * ceKappa f h ν p q +
          ceA f h ν p q * partialV (ceKappa f h ν p) q)) +
      (partialV (ceL f ν) q * ceN h ν q + ceL f ν q * partialV (ceN h ν) q -
        (partialV (fun r : ℝ² ↦ r 1 - p 1) q * ceM h ν q ^ 2 +
          (q 1 - p 1) * partialV (fun r ↦ ceM h ν r ^ 2) q)) := by
    have qp1 := partialV_add (ht1.fun_sub ht2) ht3
    have qp2 := partialV_sub ht1 ht2
    have qp3 := partialV_mul ht1a hκ2_d
    have qp4 := partialV_mul hv_d hD_d
    have qp5 := partialV_mul hA_d hκ_d
    have qp6 := partialV_sub ht3a ht3b
    have qp7 := partialV_mul hL_d hN_d
    have qp8 := partialV_mul hv_d hM2_d
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using
      qp1.trans (by rw [qp2, qp3, qp4, qp5, qp6, qp7, qp8])
  rw [hq_exp, hv_v, h0, hAv,
    (ceA_ceB_on_axis (f := f) (h := h) (ν := ν) (p := p) hqv).1,
    (ha.ceKappa_on_axis hq hqv hsame).2.1, ceKappaNu_def, ha.partialV_ceL_on_axis hq hqv] at hquad0
  have hkv1 : partialV (ceKappa f h ν p) q =
      -ceGamma211 f h q * ceN h ν q / ceE f q -
        (ceE f q * ceM h ν q - ceF f h q * ceL f ν q) ^ 2 / (ceE f q ^ 3 * ceN h ν q) := by
    have hD_exp : ceDet f h q = ceE f q * ceG h q - ceF f h q ^ 2 := rfl
    have hE0 : ceE f q ≠ 0 := hE.ne'
    field_simp [hE0, hN] at hquad0 ⊢
    rw [hD_exp] at hquad0
    linear_combination -hquad0
  refine ⟨hkv1, ?_⟩
  rw [hkv1, ha.ceGamma211_eq_on_axis hq hqv, ceKappaC_def, ceKappaT_def]
  have hED : 0 < ceE f q / ceDet f h q := div_pos hE hdet
  have hE0 : ceE f q ≠ 0 := hE.ne'
  have hD0 : ceDet f h q ≠ 0 := hdet.ne'
  have hsqD : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hED34 : (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos hED _).ne'
  have hrpow_pos : (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) *
      (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) = Real.sqrt (ceE f q) / Real.sqrt (ceDet f h q) := by
    rw [show ceDet f h q / ceE f q = (ceE f q / ceDet f h q)⁻¹ from (inv_div _ _).symm,
      Real.inv_rpow hED.le, ← div_eq_mul_inv, ← Real.rpow_sub hED,
      show (3 : ℝ) / 4 - 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hE.le]
  have hrpow_neg : (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) /
      (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) = ceDet f h q / ceE f q := by
    rw [show ceDet f h q / ceE f q = (ceE f q / ceDet f h q)⁻¹ from (inv_div _ _).symm,
      Real.inv_rpow hED.le, div_eq_mul_inv, ← Real.rpow_neg hED.le, ← Real.rpow_neg hED.le,
      ← Real.rpow_add hED, show -((1 : ℝ) / 4) + -((3 : ℝ) / 4) = -1 by norm_num,
      Real.rpow_neg_one, inv_div]
  have hE32 : (ceE f q) ^ ((3 : ℝ) / 2) = ceE f q * Real.sqrt (ceE f q) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hE.le (by norm_num)]; norm_num
  have hsplit : -(4 * ((ceE f q * ceM h ν q - ceF f h q * ceL f ν q) /
          (ceE f q * Real.sqrt (ceDet f h q))) ^ 2 +
        ceKappaS f h q * (2 * ceN h ν q * (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4)) ^ 2) /
      (2 * (2 * ceN h ν q * (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4))) *
      (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) =
    -(ceKappaS f h q * ceN h ν q * ((ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) *
        (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4))) -
      ((ceE f q * ceM h ν q - ceF f h q * ceL f ν q) /
          (ceE f q * Real.sqrt (ceDet f h q))) ^ 2 / ceN h ν q *
        ((ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) /
          (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4)) := by
    field_simp [hE0, hsqD, hN, hED34]; ring
  rw [hsplit, hrpow_pos, hrpow_neg, hE32]
  have hsqD2 : Real.sqrt (ceDet f h q) * Real.sqrt (ceDet f h q) = ceDet f h q :=
    Real.mul_self_sqrt hdet.le
  field_simp [hE0, hD0, hsqD, hN]
  linear_combination -(ceE f q * ceM h ν q - ceF f h q * ceL f ν q) ^ 2 * hsqD2

/-- Exact directional derivative $\bm{V}\kappa$ along the singular curve `q 1 = p 1` near `p`
(at every `q ∈ U` with `q 1 = p 1` and `0 < ceN(p) * ceN(q)`):
$$\bm{V}\kappa(q) = \frac{1}{2\kappa_c(q)}
  \left(4\kappa_t(q)^3 + \kappa_i(q)\kappa_c(q)^2\right)
  \left(\frac{(\tilde{E}(q)\tilde{G}(q)-\tilde{F}(q)^2)^3}{\tilde{E}(q)}\right)^{1/4}.$$ -/
theorem dirDeriv_cePrincipalV_ceKappa_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²}
    (hq : q ∈ U) (hqv : q 1 = p 1) (hsame : 0 < ceN h ν p * ceN h ν q) :
    dirDeriv (cePrincipalV f h ν p) (ceKappa f h ν p) q =
      (4 * ceKappaT f h ν q ^ 3 + ceKappaI f q * ceKappaC f h ν q ^ 2) /
          (2 * ceKappaC f h ν q) *
        (ceDet f h q ^ 3 / ceE f q) ^ ((1 : ℝ) / 4) := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  have hN := ha.ceN_ne_zero_on_axis hq hqv
  obtain ⟨hκ_at, _, _⟩ := ha.contDiffAt_ceKappa_on_axis hq hqv hsame
  have hκ_d := hκ_at.differentiableAt (by simp)
  have hκu_eq : partialU (ceKappa f h ν p) q = partialU (ceKappaNu f ν) q := by
    have hN_cont : ContinuousAt (ceN h ν) q :=
      (ha.contDiffOn_fundamentals.2.2.2.2.2.2.contDiffAt hnhds).continuousAt
    have hsame_ev : ∀ᶠ r in 𝓝 q, 0 < ceN h ν p * ceN h ν r :=
      (continuousAt_const.mul hN_cont).eventually (lt_mem_nhds hsame)
    let γ : ℝ → ℝ² := fun t ↦ q + t • EuclideanSpace.single 0 1
    have hγ0 : γ 0 = q := by simp [γ]
    have hγ_d : HasDerivAt γ (EuclideanSpace.single 0 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single 0 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      exact h1.const_add q
    have hev_t : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ceKappa f h ν p (γ t) = ceKappaNu f ν (γ t) := by
      have hmap : ContinuousAt γ 0 := hγ_d.continuousAt
      rw [← hγ0] at hnhds hsame_ev
      filter_upwards [hmap.preimage_mem_nhds hnhds, hmap.preimage_mem_nhds hsame_ev] with t ht hst
      have htv : γ t 1 = p 1 := by simp [γ, hqv]
      exact (ha.ceKappa_on_axis ht htv hst).2.1
    have hκnu_d : DifferentiableAt ℝ (ceKappaNu f ν) q :=
      ((ha.contDiffOn_fundamentals.2.2.2.2.1.contDiffAt hnhds).div
        (ha.contDiffOn_fundamentals.1.contDiffAt hnhds) hE.ne').differentiableAt (by simp)
    have hd1 : HasDerivAt (fun t : ℝ ↦ ceKappa f h ν p (γ t))
        (partialU (ceKappa f h ν p) q) 0 := by
      have h1 := (hγ0 ▸ hκ_d.hasFDerivAt).comp_hasDerivAt 0 hγ_d
      rw [hγ0] at h1
      exact h1
    have hd2 : HasDerivAt (fun t : ℝ ↦ ceKappaNu f ν (γ t))
        (partialU (ceKappaNu f ν) q) 0 := by
      have h1 := (hγ0 ▸ hκnu_d.hasFDerivAt).comp_hasDerivAt 0 hγ_d
      rw [hγ0] at h1
      exact h1
    exact hd1.unique (hd2.congr_of_eventuallyEq hev_t)
  rw [dirDeriv_def, fderiv_eq_partialU_add_partialV, smul_eq_mul, smul_eq_mul,
    (ha.cePrincipalV_on_axis hq hqv hsame).1, (ha.cePrincipalV_on_axis hq hqv hsame).2,
    hκu_eq, (ha.partialV_ceKappa_on_axis hq hqv hsame).2]
  have hki := ha.ceKappaI_eq_mul_add_deriv hq hqv
  have hknu_u : partialU (ceKappaNu f ν) q =
      Real.sqrt (ceE f q) * (ceKappaI f q - ceKappaT f h ν q * ceKappaS f h q) := by
    have hsqE : Real.sqrt (ceE f q) ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
    field_simp [hsqE] at hki ⊢
    linarith
  rw [hknu_u]
  have hED : 0 < ceE f q / ceDet f h q := div_pos hE hdet
  have hkc_ne : ceKappaC f h ν q ≠ 0 := by
    rw [ceKappaC_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hN) (Real.rpow_pos_of_pos hED _).ne'
  have hsqD : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hD_pow : (ceDet f h q ^ 3 / ceE f q) ^ ((1 : ℝ) / 4) =
      Real.sqrt (ceDet f h q) * (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) := by
    have h1 : ceDet f h q ^ 3 / ceE f q = ceDet f h q ^ 2 * (ceDet f h q / ceE f q) := by ring
    rw [h1, Real.mul_rpow (sq_nonneg _) (div_pos hdet hE).le,
      ← Real.rpow_natCast, ← Real.rpow_mul hdet.le, Nat.cast_ofNat,
      show (2 : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hN_sqE : ceN h ν q * Real.sqrt (ceE f q) =
      ceKappaC f h ν q / 2 * (ceDet f h q ^ 3 / ceE f q) ^ ((1 : ℝ) / 4) := by
    rw [ceKappaC_def, hD_pow]
    have hrpow : (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) *
        (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4) =
        Real.sqrt (ceE f q) / Real.sqrt (ceDet f h q) := by
      rw [show ceDet f h q / ceE f q = (ceE f q / ceDet f h q)⁻¹ from (inv_div _ _).symm,
        Real.inv_rpow hED.le, ← div_eq_mul_inv, ← Real.rpow_sub hED,
        show (3 : ℝ) / 4 - 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_div hE.le]
    calc ceN h ν q * Real.sqrt (ceE f q)
        = ceN h ν q * Real.sqrt (ceDet f h q) *
            (Real.sqrt (ceE f q) / Real.sqrt (ceDet f h q)) := by
          field_simp [hsqD]
      _ = ceN h ν q * Real.sqrt (ceDet f h q) *
            ((ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) *
              (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4)) := by rw [hrpow]
      _ = 2 * ceN h ν q * (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) / 2 *
            (Real.sqrt (ceDet f h q) * (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4)) := by ring
  rw [hD_pow]
  have hN_sqE' : ceN h ν q * Real.sqrt (ceE f q) =
      ceKappaC f h ν q / 2 *
        (Real.sqrt (ceDet f h q) * (ceDet f h q / ceE f q) ^ ((1 : ℝ) / 4)) := by
    rw [← hD_pow]; exact hN_sqE
  have hlhs : ceN h ν q * (Real.sqrt (ceE f q) *
        (ceKappaI f q - ceKappaT f h ν q * ceKappaS f h q)) =
      (ceN h ν q * Real.sqrt (ceE f q)) *
        (ceKappaI f q - ceKappaT f h ν q * ceKappaS f h q) := by ring
  rw [hlhs, hN_sqE']
  field_simp [hkc_ne]
  ring

/-! ### 3. Rational boundedness, rational continuity, and boundedness of Gaussian curvature -/

/-- Helper: limit of `(g (c t)) / (c t 1 - p 1)` along a smooth curve `c : ℝ → ℝ²` with `c 0 = p`
and `c_1'(0) ≠ 0`, assuming `g p = 0`. -/
private theorem tendsto_div_vertical_of_zero {g : ℝ² → ℝ} {p : ℝ²}
    (hg : DifferentiableAt ℝ g p) (hg0 : g p = 0)
    {c : ℝ → ℝ²} (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p)
    (htr : deriv (fun t ↦ c t 1) 0 ≠ 0) :
    Tendsto (fun t ↦ g (c t) / (c t 1 - p 1)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((partialU g p * deriv (fun t ↦ c t 0) 0 +
            partialV g p * deriv (fun t ↦ c t 1) 0) / deriv (fun t ↦ c t 1) 0)) := by
  have hc_d : DifferentiableAt ℝ c 0 := hc.differentiableAt (by simp)
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hc1_d : HasDerivAt (fun t ↦ c t 1) (deriv (fun t ↦ c t 1) 0) 0 :=
    (P1.differentiableAt.comp 0 hc_d).hasDerivAt
  have hcomp_deriv : HasDerivAt (fun t ↦ g (c t))
      (partialU g p * deriv (fun t ↦ c t 0) 0 + partialV g p * deriv (fun t ↦ c t 1) 0) 0 := by
    have h1 := (hc0 ▸ hg).hasFDerivAt.comp_hasDerivAt 0 hc_d.hasDerivAt
    have hvec : deriv c 0 = WithLp.toLp 2 ![deriv (fun t ↦ c t 0) 0, deriv (fun t ↦ c t 1) 0] := by
      have hd0 : deriv (fun t ↦ c t 0) 0 = P0 (deriv c 0) :=
        (P0.hasFDerivAt.comp_hasDerivAt 0 hc_d.hasDerivAt).deriv
      have hd1 : deriv (fun t ↦ c t 1) 0 = P1 (deriv c 0) :=
        (P1.hasFDerivAt.comp_hasDerivAt 0 hc_d.hasDerivAt).deriv
      ext i; fin_cases i
      · simpa [P0] using hd0.symm
      · simpa [P1] using hd1.symm
    have hval : (fderiv ℝ g p) (deriv c 0) =
        partialU g p * deriv (fun t ↦ c t 0) 0 + partialV g p * deriv (fun t ↦ c t 1) 0 := by
      rw [fderiv_eq_partialU_add_partialV, hvec]
      simp [smul_eq_mul, mul_comm]
    rw [hc0, hval] at h1
    exact h1
  have hnum_t : Tendsto (fun t ↦ (g (c t) - g (c 0)) / t) (𝓝[≠] (0 : ℝ))
      (𝓝 (partialU g p * deriv (fun t ↦ c t 0) 0 + partialV g p * deriv (fun t ↦ c t 1) 0)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hcomp_deriv
    refine h.congr fun t ↦ ?_
    simp [slope_def_field]
  have hden_t : Tendsto (fun t ↦ (c t 1 - c 0 1) / t) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (fun t ↦ c t 1) 0)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hc1_d
    refine h.congr fun t ↦ ?_
    simp [slope_def_field]
  have hquot := hnum_t.div hden_t htr
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  dsimp only [Pi.div_apply]
  rw [hc0, hg0, sub_zero]
  field_simp [ht]

/-- Helper: if `c 0 = p` and `c_1'(0) ≠ 0`, then `c t 1 - p 1 ≠ 0` for `t ∈ 𝓝[≠] 0`. -/
private theorem eventually_vertical_ne_zero {c : ℝ → ℝ²} {p : ℝ²}
    (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p) (htr : deriv (fun t ↦ c t 1) 0 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t 1 - p 1 ≠ 0 := by
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hd : HasDerivAt (fun t ↦ c t 1) (deriv (fun t ↦ c t 1) 0) 0 :=
    (P1.differentiableAt.comp 0 (hc.differentiableAt (by simp))).hasDerivAt
  have hsl : Tendsto (fun t ↦ (c t 1 - p 1) / t) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (fun t ↦ c t 1) 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ ?_
    simp [slope_def_field, hc0]
  filter_upwards [hsl.eventually_ne htr] with t ht h0
  apply ht; rw [h0, zero_div]

/-- The Gaussian curvature `ceGaussCurv` is **rationally bounded** at `p` if and only if
$\kappa_\nu(p) = 0$. -/
theorem isRationallyBoundedAt_ceGaussCurv_iff (ha : IsFirstKindAdapted f ν h U p) :
    IsRationallyBoundedAt (ceGaussCurv f h ν p) p ↔ ceKappaNu f ν p = 0 := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos ha.mem_domain
  have hN := ha.ceN_ne_zero_on_axis ha.mem_domain rfl
  obtain ⟨_, _, _, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  constructor
  · intro hrb
    by_contra hκ_ne
    have hL_ne : ceL f ν p ≠ 0 := by
      intro hL0; apply hκ_ne; rw [ceKappaNu_def, hL0, zero_div]
    let c : ℝ → ℝ² := fun t ↦ p + t • EuclideanSpace.single 1 1
    have hc : ContDiffAt ℝ ∞ c 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hc0 : c 0 = p := by simp [c]
    have htr : deriv (fun t ↦ c t 1) 0 ≠ 0 := by
      have h1 : (fun t ↦ c t 1) = fun t ↦ p 1 + t := by funext t; simp [c]
      rw [h1]; simp
    obtain ⟨M, hM⟩ := hrb c hc hc0 htr
    have hlim : Tendsto (fun t ↦ t * ceGaussCurv f h ν p (c t)) (𝓝[≠] (0 : ℝ))
        (𝓝 (ceL f ν p * ceN h ν p / ceDet f h p)) := by
      have hcont : ContinuousAt
          (fun q ↦ (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) / ceDet f h q) p := by
        let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
        have hv : ContinuousAt (fun q : ℝ² ↦ q 1 - p 1) p :=
          P1.continuous.continuousAt.sub continuousAt_const
        exact (((hLc.contDiffAt hnhds).continuousAt.mul (hNc.contDiffAt hnhds).continuousAt).sub
          (hv.mul ((hMc.contDiffAt hnhds).continuousAt.pow 2))).div
          (hDc.contDiffAt hnhds).continuousAt hdet.ne'
      have hcomp : Tendsto
          (fun t ↦ (ceL f ν (c t) * ceN h ν (c t) -
            (c t 1 - p 1) * ceM h ν (c t) ^ 2) / ceDet f h (c t))
          (𝓝[≠] (0 : ℝ)) (𝓝 (ceL f ν p * ceN h ν p / ceDet f h p)) := by
        have hval : (ceL f ν p * ceN h ν p - (p 1 - p 1) * ceM h ν p ^ 2) / ceDet f h p =
            ceL f ν p * ceN h ν p / ceDet f h p := by simp
        rw [← hval]
        exact hcont.tendsto.comp ((hc0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hct1 : c t 1 - p 1 = t := by simp [c]
      rw [ceGaussCurv, hct1]
      field_simp [ht]
    have hlim0 : Tendsto (fun t ↦ t * ceGaussCurv f h ν p (c t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hball : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < ε / (|M| + 1) := by
        have hcont_t : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
            continuous_abs.continuousAt.tendsto
          rw [abs_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        exact hcont_t.eventually (gt_mem_nhds (div_pos hε (by positivity)))
      filter_upwards [hM, hball] with t htM htε
      rw [Real.dist_eq, sub_zero, abs_mul]
      have h1 : |ceGaussCurv f h ν p (c t)| ≤ |M| + 1 :=
        le_trans htM (le_trans (le_abs_self M) (by linarith))
      have h2 : |t| * |ceGaussCurv f h ν p (c t)| ≤ |t| * (|M| + 1) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      have h3 : |t| * (|M| + 1) < ε := by
        rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < |M| + 1)] at htε
      exact lt_of_le_of_lt h2 h3
    have h0eq : ceL f ν p * ceN h ν p / ceDet f h p = 0 := tendsto_nhds_unique hlim hlim0
    exact div_ne_zero (mul_ne_zero hL_ne hN) hdet.ne' h0eq
  · intro hκ0 c hc hc0 htr
    have hL0 : ceL f ν p = 0 := by
      rw [ceKappaNu_def] at hκ0
      exact (div_eq_zero_iff.mp hκ0).resolve_right hE.ne'
    have hLN_d : DifferentiableAt ℝ (fun q ↦ ceL f ν q * ceN h ν q) p :=
      ((hLc.contDiffAt hnhds).mul (hNc.contDiffAt hnhds)).differentiableAt (by simp)
    have hLN0 : ceL f ν p * ceN h ν p = 0 := by rw [hL0, zero_mul]
    have hquot := tendsto_div_vertical_of_zero hLN_d hLN0 hc hc0 htr
    have hM2 : Tendsto (fun t ↦ ceM h ν (c t) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (ceM h ν p ^ 2)) :=
      (((hMc.contDiffAt hnhds).continuousAt.pow 2).tendsto.comp
        ((hc0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds))
    have hD : Tendsto (fun t ↦ ceDet f h (c t)) (𝓝[≠] (0 : ℝ)) (𝓝 (ceDet f h p)) :=
      ((hDc.contDiffAt hnhds).continuousAt.tendsto.comp
        ((hc0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds))
    have hK_t : Tendsto (fun t ↦ ceGaussCurv f h ν p (c t)) (𝓝[≠] (0 : ℝ))
        (𝓝 (((partialU (fun q ↦ ceL f ν q * ceN h ν q) p * deriv (fun t ↦ c t 0) 0 +
              partialV (fun q ↦ ceL f ν q * ceN h ν q) p * deriv (fun t ↦ c t 1) 0) /
              deriv (fun t ↦ c t 1) 0 - ceM h ν p ^ 2) / ceDet f h p)) := by
      have hcomb := (hquot.sub hM2).div hD hdet.ne'
      refine hcomb.congr' ?_
      filter_upwards [eventually_vertical_ne_zero hc hc0 htr] with t hne
      dsimp only [Pi.div_apply, Pi.sub_apply]
      rw [ceGaussCurv]
      field_simp [hne]
    set Llim := ((partialU (fun q ↦ ceL f ν q * ceN h ν q) p * deriv (fun t ↦ c t 0) 0 +
        partialV (fun q ↦ ceL f ν q * ceN h ν q) p * deriv (fun t ↦ c t 1) 0) /
        deriv (fun t ↦ c t 1) 0 - ceM h ν p ^ 2) / ceDet f h p
    refine ⟨|Llim| + 1, ?_⟩
    filter_upwards [hK_t.eventually (Metric.ball_mem_nhds Llim zero_lt_one)] with t ht
    have hdist : |ceGaussCurv f h ν p (c t) - Llim| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    linarith [abs_sub_abs_le_abs_sub (ceGaussCurv f h ν p (c t)) Llim]

/-- The Gaussian curvature `ceGaussCurv` is **rationally continuous** at `p` if and only if
$\kappa_\nu(p) = 0$ and $\partial_u \kappa_\nu(p) = 0$. -/
theorem isRationallyContinuousAt_ceGaussCurv_iff (ha : IsFirstKindAdapted f ν h U p) :
    IsRationallyContinuousAt (ceGaussCurv f h ν p) p ↔
      ceKappaNu f ν p = 0 ∧ partialU (ceKappaNu f ν) p = 0 := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos ha.mem_domain
  have hN := ha.ceN_ne_zero_on_axis ha.mem_domain rfl
  obtain ⟨hEc, _, _, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  have hE_d : DifferentiableAt ℝ (ceE f) p := (hEc.contDiffAt hnhds).differentiableAt (by simp)
  have hL_d : DifferentiableAt ℝ (ceL f ν) p := (hLc.contDiffAt hnhds).differentiableAt (by simp)
  have hN_d : DifferentiableAt ℝ (ceN h ν) p := (hNc.contDiffAt hnhds).differentiableAt (by simp)
  have hLN_d : DifferentiableAt ℝ (fun q ↦ ceL f ν q * ceN h ν q) p := hL_d.mul hN_d
  have hknu_u_of_L0 (hL0 : ceL f ν p = 0) :
      partialU (ceKappaNu f ν) p = partialU (ceL f ν) p / ceE f p := by
    have hmul : partialU (fun r ↦ ceKappaNu f ν r * ceE f r) p = partialU (ceL f ν) p := by
      have hev : (fun r ↦ ceKappaNu f ν r * ceE f r) =ᶠ[𝓝 p] ceL f ν :=
        Filter.eventually_of_mem hnhds fun r hr ↦ div_mul_cancel₀ _ (ha.ceDet_pos hr).2.1.ne'
      rw [partialU_def, hev.fderiv_eq, ← partialU_def]
    have hknu_d : DifferentiableAt ℝ (ceKappaNu f ν) p :=
      ((hLc.contDiffAt hnhds).div (hEc.contDiffAt hnhds) hE.ne').differentiableAt (by simp)
    rw [partialU_mul hknu_d hE_d, ceKappaNu_def, hL0, zero_div, zero_mul, add_zero] at hmul
    rw [← hmul, mul_div_cancel_right₀ _ hE.ne']
  have hlimit_of_L0 (hL0 : ceL f ν p = 0) (c : ℝ → ℝ²) (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p)
      (htr : deriv (fun t ↦ c t 1) 0 ≠ 0) :
      Tendsto (fun t ↦ ceGaussCurv f h ν p (c t)) (𝓝[≠] (0 : ℝ))
        (𝓝 (((partialU (ceL f ν) p * ceN h ν p * deriv (fun t ↦ c t 0) 0 /
              deriv (fun t ↦ c t 1) 0) +
              partialV (fun q ↦ ceL f ν q * ceN h ν q) p - ceM h ν p ^ 2) / ceDet f h p)) := by
    have hLN0 : ceL f ν p * ceN h ν p = 0 := by rw [hL0, zero_mul]
    have hquot := tendsto_div_vertical_of_zero hLN_d hLN0 hc hc0 htr
    have hM2 : Tendsto (fun t ↦ ceM h ν (c t) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (ceM h ν p ^ 2)) :=
      (((hMc.contDiffAt hnhds).continuousAt.pow 2).tendsto.comp
        ((hc0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds))
    have hD : Tendsto (fun t ↦ ceDet f h (c t)) (𝓝[≠] (0 : ℝ)) (𝓝 (ceDet f h p)) :=
      ((hDc.contDiffAt hnhds).continuousAt.tendsto.comp
        ((hc0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds))
    have hcomb := (hquot.sub hM2).div hD hdet.ne'
    have hpu : partialU (fun q ↦ ceL f ν q * ceN h ν q) p = partialU (ceL f ν) p * ceN h ν p := by
      rw [partialU_mul hL_d hN_d, hL0, zero_mul, add_zero]
    have heq_lim :
        ((partialU (fun q ↦ ceL f ν q * ceN h ν q) p * deriv (fun t ↦ c t 0) 0 +
          partialV (fun q ↦ ceL f ν q * ceN h ν q) p * deriv (fun t ↦ c t 1) 0) /
          deriv (fun t ↦ c t 1) 0 - ceM h ν p ^ 2) / ceDet f h p =
        ((partialU (ceL f ν) p * ceN h ν p * deriv (fun t ↦ c t 0) 0 /
          deriv (fun t ↦ c t 1) 0) +
          partialV (fun q ↦ ceL f ν q * ceN h ν q) p - ceM h ν p ^ 2) / ceDet f h p := by
      rw [hpu]; field_simp [htr, hdet.ne']
    rw [heq_lim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_vertical_ne_zero hc hc0 htr] with t hne
    dsimp only [Pi.div_apply, Pi.sub_apply]
    rw [ceGaussCurv]
    field_simp [hne]
  constructor
  · intro hrc
    have hκ0 : ceKappaNu f ν p = 0 :=
      (ha.isRationallyBoundedAt_ceGaussCurv_iff).mp hrc.isRationallyBoundedAt
    have hL0 : ceL f ν p = 0 := by
      rw [ceKappaNu_def] at hκ0
      exact (div_eq_zero_iff.mp hκ0).resolve_right hE.ne'
    refine ⟨hκ0, ?_⟩
    obtain ⟨Lval, hLval⟩ := hrc
    let c₀ : ℝ → ℝ² := fun t ↦ p + t • EuclideanSpace.single 1 1
    let c₁ : ℝ → ℝ² := fun t ↦ p + t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    have hc₀ : ContDiffAt ℝ ∞ c₀ 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hc₁ : ContDiffAt ℝ ∞ c₁ 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hc₀_0 : c₀ 0 = p := by simp [c₀]
    have hc₁_0 : c₁ 0 = p := by simp [c₁]
    have hd0_0 : deriv (fun t ↦ c₀ t 0) 0 = 0 := by
      have h1 : (fun t ↦ c₀ t 0) = fun _ ↦ p 0 := by funext t; simp [c₀]
      rw [h1]; simp
    have hd0_1 : deriv (fun t ↦ c₀ t 1) 0 = 1 := by
      have h1 : (fun t ↦ c₀ t 1) = fun t ↦ p 1 + t := by funext t; simp [c₀]
      rw [h1]; simp
    have hd1_0 : deriv (fun t ↦ c₁ t 0) 0 = 1 := by
      have h1 : (fun t ↦ c₁ t 0) = fun t ↦ p 0 + t := by funext t; simp [c₁]
      rw [h1]; simp
    have hd1_1 : deriv (fun t ↦ c₁ t 1) 0 = 1 := by
      have h1 : (fun t ↦ c₁ t 1) = fun t ↦ p 1 + t := by funext t; simp [c₁]
      rw [h1]; simp
    have hlim0 := tendsto_nhds_unique (hLval c₀ hc₀ hc₀_0 (by rw [hd0_1]; exact one_ne_zero))
      (hlimit_of_L0 hL0 c₀ hc₀ hc₀_0 (by rw [hd0_1]; exact one_ne_zero))
    have hlim1 := tendsto_nhds_unique (hLval c₁ hc₁ hc₁_0 (by rw [hd1_1]; exact one_ne_zero))
      (hlimit_of_L0 hL0 c₁ hc₁ hc₁_0 (by rw [hd1_1]; exact one_ne_zero))
    rw [hd0_0, hd0_1] at hlim0
    rw [hd1_0, hd1_1] at hlim1
    have hLuN : partialU (ceL f ν) p * ceN h ν p = 0 := by
      have heq := hlim0.symm.trans hlim1
      field_simp [hdet.ne'] at heq
      linarith
    have hLu0 : partialU (ceL f ν) p = 0 := (mul_eq_zero.mp hLuN).resolve_right hN
    rw [hknu_u_of_L0 hL0, hLu0, zero_div]
  · rintro ⟨hκ0, hκu0⟩
    have hL0 : ceL f ν p = 0 := by
      rw [ceKappaNu_def] at hκ0
      exact (div_eq_zero_iff.mp hκ0).resolve_right hE.ne'
    have hLu0 : partialU (ceL f ν) p = 0 := by
      rw [hknu_u_of_L0 hL0] at hκu0
      exact (div_eq_zero_iff.mp hκu0).resolve_right hE.ne'
    refine ⟨(partialV (fun q ↦ ceL f ν q * ceN h ν q) p - ceM h ν p ^ 2) / ceDet f h p,
      fun c hc hc0 htr ↦ ?_⟩
    simpa [hLu0] using hlimit_of_L0 hL0 c hc hc0 htr

/-- **Local boundedness of Gaussian curvature near a cuspidal edge**: `ceGaussCurv` is bounded on
a punctured neighborhood of `p` off the singular curve `q 1 = p 1` if and only if $\kappa_\nu = 0$
identically along the singular curve `q 1 = p 1` near `p`. -/
theorem bounded_ceGaussCurv_iff (ha : IsFirstKindAdapted f ν h U p) :
    (∃ M : ℝ, ∀ᶠ q in 𝓝 p, q 1 ≠ p 1 → |ceGaussCurv f h ν p q| ≤ M) ↔
      ∀ᶠ u : ℝ in 𝓝 (p 0), ceKappaNu f ν (WithLp.toLp 2 ![u, p 1]) = 0 := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds ha.mem_domain
  obtain ⟨_, _, _, hDc, hLc, hMc, hNc⟩ := ha.contDiffOn_fundamentals
  have hmap : ContinuousAt (fun u : ℝ ↦ WithLp.toLp 2 ![u, p 1]) (p 0) := by
    have hpair : Continuous (fun u : ℝ ↦ ![u, p 1]) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair).continuousAt
  have hmap0 : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> simp
  constructor
  · rintro ⟨M, hM⟩
    have hM_ev : ∀ᶠ q in 𝓝 p, ∀ᶠ q' in 𝓝 q, q' 1 ≠ p 1 → |ceGaussCurv f h ν p q'| ≤ M :=
      eventually_eventually_nhds.mpr hM
    rw [← hmap0] at hnhds hM_ev
    filter_upwards [hmap.preimage_mem_nhds hnhds, hmap.preimage_mem_nhds hM_ev] with u hu hM_q
    set q := WithLp.toLp 2 ![u, p 1]
    have hqv : q 1 = p 1 := by simp [q]
    have hnhds_q := hopen.mem_nhds hu
    have ⟨hdet_q, hE_q, _⟩ := ha.ceDet_pos hu
    have hN_q := ha.ceN_ne_zero_on_axis hu hqv
    by_contra hκ_ne
    have hL_ne : ceL f ν q ≠ 0 := by
      intro hL0; apply hκ_ne; rw [ceKappaNu_def, hL0, zero_div]
    let c : ℝ → ℝ² := fun t ↦ q + t • EuclideanSpace.single 1 1
    have hc_cont : ContinuousAt c 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hc0 : c 0 = q := by simp [c]
    have hM_t : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |ceGaussCurv f h ν p (c t)| ≤ M := by
      have hct : Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 q) :=
        (hc0 ▸ hc_cont.tendsto).mono_left nhdsWithin_le_nhds
      filter_upwards [hct.eventually hM_q, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
      rw [hmap0] at ht
      apply ht
      have hct1 : c t 1 = p 1 + t := by simp [c, hqv]
      rw [hct1]; exact fun h0 ↦ ht0 (by simp at h0; linarith)
    have hlim : Tendsto (fun t ↦ t * ceGaussCurv f h ν p (c t)) (𝓝[≠] (0 : ℝ))
        (𝓝 (ceL f ν q * ceN h ν q / ceDet f h q)) := by
      let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
      have hv : ContinuousAt (fun r : ℝ² ↦ r 1 - p 1) q :=
        P1.continuous.continuousAt.sub continuousAt_const
      have hcont : ContinuousAt
          (fun r ↦ (ceL f ν r * ceN h ν r - (r 1 - p 1) * ceM h ν r ^ 2) / ceDet f h r) q :=
        (((hLc.contDiffAt hnhds_q).continuousAt.mul (hNc.contDiffAt hnhds_q).continuousAt).sub
          (hv.mul ((hMc.contDiffAt hnhds_q).continuousAt.pow 2))).div
          (hDc.contDiffAt hnhds_q).continuousAt hdet_q.ne'
      have hval : (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) / ceDet f h q =
          ceL f ν q * ceN h ν q / ceDet f h q := by simp [hqv]
      have hcomp : Tendsto
          (fun t ↦ (ceL f ν (c t) * ceN h ν (c t) -
            (c t 1 - p 1) * ceM h ν (c t) ^ 2) / ceDet f h (c t))
          (𝓝[≠] (0 : ℝ)) (𝓝 (ceL f ν q * ceN h ν q / ceDet f h q)) := by
        rw [← hval]
        exact hcont.tendsto.comp ((hc0 ▸ hc_cont.tendsto).mono_left nhdsWithin_le_nhds)
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hct1 : c t 1 - p 1 = t := by simp [c, hqv]
      rw [ceGaussCurv, hct1]
      field_simp [ht]
    have hlim0 : Tendsto (fun t ↦ t * ceGaussCurv f h ν p (c t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hball : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < ε / (|M| + 1) := by
        have hcont_t : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
            continuous_abs.continuousAt.tendsto
          rw [abs_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        exact hcont_t.eventually (gt_mem_nhds (div_pos hε (by positivity)))
      filter_upwards [hM_t, hball] with t htM htε
      rw [Real.dist_eq, sub_zero, abs_mul]
      have h1 : |ceGaussCurv f h ν p (c t)| ≤ |M| + 1 :=
        le_trans htM (le_trans (le_abs_self M) (by linarith))
      have h2 : |t| * |ceGaussCurv f h ν p (c t)| ≤ |t| * (|M| + 1) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      have h3 : |t| * (|M| + 1) < ε := by
        rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < |M| + 1)] at htε
      exact lt_of_le_of_lt h2 h3
    exact div_ne_zero (mul_ne_zero hL_ne hN_q) hdet_q.ne' (tendsto_nhds_unique hlim hlim0)
  · intro hκ_ev
    obtain ⟨r₁, hr₁, hballU⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨r₂, hr₂, hballκ⟩ := Metric.eventually_nhds_iff.mp hκ_ev
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hball_sub : Metric.ball p r ⊆ U :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hballU
    have hL_ball : ContDiffOn ℝ ∞ (ceL f ν) (Metric.ball p r) := hLc.mono hball_sub
    have hL_van : ∀ q ∈ Metric.ball p r, q 1 = p 1 → ceL f ν q = 0 := by
      intro q hq hqv
      have hu_dist : dist (q 0) (p 0) < r₂ := by
        have h1 : |q 0 - p 0| ≤ ‖q - p‖ := by
          simpa using PiLp.norm_apply_le (q - p) (0 : Fin 2)
        have h2 : ‖q - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
        rw [Real.dist_eq]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (min_le_right _ _))
      have hq_eq : WithLp.toLp 2 ![q 0, p 1] = q := by
        ext i; fin_cases i <;> simp [hqv]
      have hκ0 : ceKappaNu f ν q = 0 := by
        rw [← hq_eq]; exact hballκ hu_dist
      rw [ceKappaNu_def] at hκ0
      exact (div_eq_zero_iff.mp hκ0).resolve_right (ha.ceDet_pos (hball_sub hq)).2.1.ne'
    let g : ℝ² → ℝ := verticalFactor (ceL f ν) p
    have hg_c : ContDiffAt ℝ ∞ g p :=
      (contDiffOn_verticalFactor hL_ball).contDiffAt (Metric.ball_mem_nhds p hr)
    have hg_eq : ∀ᶠ q in 𝓝 p, ceL f ν q = (q 1 - p 1) * g q :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds p hr) fun q hq ↦ by
        simpa [g, smul_eq_mul] using verticalFactor_mul_eq (hL_ball.of_le (by simp)) hL_van hq
    have hcont : ContinuousAt (fun q ↦ (g q * ceN h ν q - ceM h ν q ^ 2) / ceDet f h q) p :=
      ((hg_c.continuousAt.mul (hNc.contDiffAt hnhds).continuousAt).sub
        ((hMc.contDiffAt hnhds).continuousAt.pow 2)).div
        (hDc.contDiffAt hnhds).continuousAt (ha.ceDet_pos ha.mem_domain).1.ne'
    set L0 := (g p * ceN h ν p - ceM h ν p ^ 2) / ceDet f h p
    refine ⟨|L0| + 1, ?_⟩
    filter_upwards [hg_eq, hcont.eventually (Metric.ball_mem_nhds L0 zero_lt_one)]
      with q hgq hball hne
    have hsub0 : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hne
    have hK_eq : ceGaussCurv f h ν p q = (g q * ceN h ν q - ceM h ν q ^ 2) / ceDet f h q := by
      rw [ceGaussCurv, hgq]
      field_simp [hsub0]
    rw [hK_eq]
    have hdist : |(g q * ceN h ν q - ceM h ν q ^ 2) / ceDet f h q - L0| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball
    linarith [abs_sub_abs_le_abs_sub ((g q * ceN h ν q - ceM h ν q ^ 2) / ceDet f h q) L0]

end IsFirstKindAdapted

end

end WaveFront

