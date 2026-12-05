module

public import PaperLib.Geometry.WaveFront.GaussChart

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# First-Kind Adapted Wave Fronts and Cuspidal Edges (`WaveFront.CuspidalEdge`)

Differential geometry of wave fronts in a first-kind adapted coordinate system around a cuspidal
edge ($f_v = (v - v_0) h$, $\det(f_u, h, \nu) > 0$):

1. **Adapted fundamental forms & modified Christoffel symbols**:
   `WaveFront.ceE`, `WaveFront.ceF`, `WaveFront.ceG`, `WaveFront.ceL`, `WaveFront.ceM`,
   `WaveFront.ceN`, `WaveFront.ceDet`, `WaveFront.ceGamma111`..`WaveFront.ceGamma222`, and
   `WaveFront.IsFirstKindAdapted.second_partials`.
2. **Weingarten equations and Gauss identifier**:
   `WaveFront.IsFirstKindAdapted.weingarten_equations` and
   `WaveFront.IsFirstKindAdapted.gaussIdentifier_eq`.
3. **Cuspidal-edge invariants and identities**:
   `WaveFront.ceKappaS`, `WaveFront.ceKappaNu`, `WaveFront.ceKappaC`, `WaveFront.ceKappaT`,
   `WaveFront.ceKappaI`, the adapted-coordinate expression
   `WaveFront.IsFirstKindAdapted.ceKappaI_eq_adapted`, and the exact identity
   $\kappa_i = \kappa_t \kappa_s + \partial_u \kappa_\nu / \sqrt{\tilde{E}}$
   (`WaveFront.IsFirstKindAdapted.ceKappaI_eq_mul_add_deriv`), plus positive and negative
   witnesses for `WaveFront.IsFirstKindAdapted`.

## Main declarations

* `WaveFront.ceE`, `WaveFront.ceF`, `WaveFront.ceG`, `WaveFront.ceL`, `WaveFront.ceM`,
  `WaveFront.ceN`, `WaveFront.ceGamma111`..`WaveFront.ceGamma222`.
* `WaveFront.IsFirstKindAdapted.second_partials`,
  `WaveFront.IsFirstKindAdapted.weingarten_equations`,
  `WaveFront.IsFirstKindAdapted.gaussIdentifier_eq`.
* `WaveFront.ceKappaS`, `WaveFront.ceKappaNu`, `WaveFront.ceKappaC`, `WaveFront.ceKappaT`,
  `WaveFront.ceKappaI`, `WaveFront.IsFirstKindAdapted.ceKappaI_eq_adapted`,
  `WaveFront.IsFirstKindAdapted.ceKappaI_eq_mul_add_deriv`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Adapted fundamental forms and modified Christoffel symbols -/

/-- First fundamental form coefficient $\tilde{E} = |f_u|^2$ in a first-kind adapted system. -/
def ceE (f : ℝ² → ℝ³) (q : ℝ²) : ℝ := inner ℝ (partialU f q) (partialU f q)

/-- First fundamental form coefficient $\tilde{F} = \langle f_u, h \rangle$. -/
def ceF (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ := inner ℝ (partialU f q) (h q)

/-- First fundamental form coefficient $\tilde{G} = |h|^2$. -/
def ceG (h : ℝ² → ℝ³) (q : ℝ²) : ℝ := inner ℝ (h q) (h q)

/-- Discriminant $\tilde{E}\tilde{G} - \tilde{F}^2$ of the adapted metric. -/
def ceDet (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ := ceE f q * ceG h q - ceF f h q ^ 2

/-- Second fundamental form coefficient $\tilde{L} = -\langle f_u, \nu_u \rangle$. -/
def ceL (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := -inner ℝ (partialU f q) (partialU ν q)

/-- Second fundamental form coefficient $\tilde{M} = -\langle h, \nu_u \rangle$. -/
def ceM (h ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := -inner ℝ (h q) (partialU ν q)

/-- Second fundamental form coefficient $\tilde{N} = -\langle h, \nu_v \rangle$. -/
def ceN (h ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := -inner ℝ (h q) (partialV ν q)

/-- Definitional unfolding of `WaveFront.ceE`. -/
@[simp, grind =] theorem ceE_def (f : ℝ² → ℝ³) (q : ℝ²) :
    ceE f q = inner ℝ (partialU f q) (partialU f q) := rfl

/-- Definitional unfolding of `WaveFront.ceF`. -/
@[simp, grind =] theorem ceF_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceF f h q = inner ℝ (partialU f q) (h q) := rfl

/-- Definitional unfolding of `WaveFront.ceG`. -/
@[simp, grind =] theorem ceG_def (h : ℝ² → ℝ³) (q : ℝ²) :
    ceG h q = inner ℝ (h q) (h q) := rfl

/-- Definitional unfolding of `WaveFront.ceDet`. -/
@[simp, grind =] theorem ceDet_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceDet f h q = ceE f q * ceG h q - ceF f h q ^ 2 := rfl

/-- Definitional unfolding of `WaveFront.ceL`. -/
@[simp, grind =] theorem ceL_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    ceL f ν q = -inner ℝ (partialU f q) (partialU ν q) := rfl

/-- Definitional unfolding of `WaveFront.ceM`. -/
@[simp, grind =] theorem ceM_def (h ν : ℝ² → ℝ³) (q : ℝ²) :
    ceM h ν q = -inner ℝ (h q) (partialU ν q) := rfl

/-- Definitional unfolding of `WaveFront.ceN`. -/
@[simp, grind =] theorem ceN_def (h ν : ℝ² → ℝ³) (q : ℝ²) :
    ceN h ν q = -inner ℝ (h q) (partialV ν q) := rfl

/-- Modified Christoffel symbol $\tilde{\Gamma}^1_{11}$ of a first-kind adapted system. -/
def ceGamma111 (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  (ceG h q * partialU (ceE f) q - 2 * ceF f h q * partialU (ceF f h) q +
    2 * ceF f h q * inner ℝ (partialU f q) (partialU h q)) / (2 * ceDet f h q)

/-- Modified Christoffel symbol $\tilde{\Gamma}^2_{11}$ of a first-kind adapted system. -/
def ceGamma211 (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  (2 * ceE f q * partialU (ceF f h) q - 2 * ceE f q * inner ℝ (partialU f q) (partialU h q) -
    ceF f h q * partialU (ceE f) q) / (2 * ceDet f h q)

/-- Modified Christoffel symbol $\tilde{\Gamma}^1_{12}$ of a first-kind adapted system. -/
def ceGamma112 (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  (2 * ceG h q * inner ℝ (partialU f q) (partialU h q) - ceF f h q * partialU (ceG h) q) /
    (2 * ceDet f h q)

/-- Modified Christoffel symbol $\tilde{\Gamma}^2_{12}$ of a first-kind adapted system. -/
def ceGamma212 (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  (ceE f q * partialU (ceG h) q - 2 * ceF f h q * inner ℝ (partialU f q) (partialU h q)) /
    (2 * ceDet f h q)

/-- Modified Christoffel symbol $\tilde{\Gamma}^1_{22}$ centered at `p`. -/
def ceGamma122 (f h : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  (2 * ceG h q * partialV (ceF f h) q - (q 1 - p 1) * ceG h q * partialU (ceG h) q -
    ceF f h q * partialV (ceG h) q) / (2 * ceDet f h q)

/-- Modified Christoffel symbol $\tilde{\Gamma}^2_{22}$ centered at `p`. -/
def ceGamma222 (f h : ℝ² → ℝ³) (p q : ℝ²) : ℝ :=
  (ceE f q * partialV (ceG h) q - 2 * ceF f h q * partialV (ceF f h) q +
    (q 1 - p 1) * ceF f h q * partialU (ceG h) q) / (2 * ceDet f h q)

/-- Definitional unfolding of `WaveFront.ceGamma111`. -/
theorem ceGamma111_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceGamma111 f h q =
      (ceG h q * partialU (ceE f) q - 2 * ceF f h q * partialU (ceF f h) q +
        2 * ceF f h q * inner ℝ (partialU f q) (partialU h q)) / (2 * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.ceGamma211`. -/
theorem ceGamma211_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceGamma211 f h q =
      (2 * ceE f q * partialU (ceF f h) q - 2 * ceE f q * inner ℝ (partialU f q) (partialU h q) -
        ceF f h q * partialU (ceE f) q) / (2 * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.ceGamma112`. -/
theorem ceGamma112_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceGamma112 f h q =
      (2 * ceG h q * inner ℝ (partialU f q) (partialU h q) - ceF f h q * partialU (ceG h) q) /
        (2 * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.ceGamma212`. -/
theorem ceGamma212_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceGamma212 f h q =
      (ceE f q * partialU (ceG h) q - 2 * ceF f h q * inner ℝ (partialU f q) (partialU h q)) /
        (2 * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.ceGamma122`. -/
theorem ceGamma122_def (f h : ℝ² → ℝ³) (p q : ℝ²) :
    ceGamma122 f h p q =
      (2 * ceG h q * partialV (ceF f h) q - (q 1 - p 1) * ceG h q * partialU (ceG h) q -
        ceF f h q * partialV (ceG h) q) / (2 * ceDet f h q) := rfl

/-- Definitional unfolding of `WaveFront.ceGamma222`. -/
theorem ceGamma222_def (f h : ℝ² → ℝ³) (p q : ℝ²) :
    ceGamma222 f h p q =
      (ceE f q * partialV (ceG h) q - 2 * ceF f h q * partialV (ceF f h) q +
        (q 1 - p 1) * ceF f h q * partialU (ceG h) q) / (2 * ceDet f h q) := rfl

/-! ### 2. Adapted-frame linear algebra and second partial derivatives -/

/-- General 3D frame decomposition helper: if `{e₁, e₂, n}` satisfies `‖n‖ = 1`, `e₁ ⊥ n`,
`e₂ ⊥ n`, and `Δ := ⟨e₁,e₁⟩⟨e₂,e₂⟩ - ⟨e₁,e₂⟩² > 0`, then any vector `w : ℝ³` equals
`c₁ • e₁ + c₂ • e₂ + ⟨w, n⟩ • n` where `(c₁, c₂)` solves the `2 × 2` Gram system. -/
theorem frame_decomp_of_orth {e₁ e₂ n : ℝ³} (hn : ‖n‖ = 1)
    (he₁ : inner ℝ e₁ n = 0) (he₂ : inner ℝ e₂ n = 0)
    (hdet : 0 < inner ℝ e₁ e₁ * inner ℝ e₂ e₂ - inner ℝ e₁ e₂ ^ 2)
    (w : ℝ³) (c₁ c₂ c₃ : ℝ)
    (h1 : inner ℝ w e₁ = inner ℝ e₁ e₁ * c₁ + inner ℝ e₁ e₂ * c₂)
    (h2 : inner ℝ w e₂ = inner ℝ e₁ e₂ * c₁ + inner ℝ e₂ e₂ * c₂)
    (h3 : inner ℝ w n = c₃) :
    w = c₁ • e₁ + c₂ • e₂ + c₃ • n := by
  set d := w - (c₁ • e₁ + c₂ • e₂ + c₃ • n)
  have hd1 : inner ℝ d e₁ = 0 := by
    have he21 : inner ℝ e₂ e₁ = inner ℝ e₁ e₂ := real_inner_comm _ _
    have hne1 : inner ℝ n e₁ = 0 := by rw [real_inner_comm]; exact he₁
    simp only [d, inner_sub_left, inner_add_left, real_inner_smul_left, he21, hne1]
    linarith
  have hd2 : inner ℝ d e₂ = 0 := by
    have hne2 : inner ℝ n e₂ = 0 := by rw [real_inner_comm]; exact he₂
    simp only [d, inner_sub_left, inner_add_left, real_inner_smul_left, hne2]
    linarith
  have hd3 : inner ℝ d n = 0 := by
    simp only [d, inner_sub_left, inner_add_left, real_inner_smul_left,
      he₁, he₂, mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    linarith
  -- cross3 e₁ e₂ is a nonzero multiple of n since e₁, e₂ ⊥ n and ‖cross3 e₁ e₂‖² = Δ > 0
  have hcr_norm : ‖cross3 e₁ e₂‖ ^ 2 = inner ℝ e₁ e₁ * inner ℝ e₂ e₂ - inner ℝ e₁ e₂ ^ 2 := by
    rw [norm_cross3_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hd_cr : cross3 d (cross3 e₁ e₂) = 0 := by
    rw [cross3_cross3_right, hd2, hd1, zero_smul, zero_smul, sub_zero]
  have hcr_col : cross3 e₁ e₂ = inner ℝ n (cross3 e₁ e₂) • n := by
    have hcn : cross3 (cross3 e₁ e₂) n = 0 := by
      rw [cross3_cross3_left, he₁, he₂, zero_smul, zero_smul, sub_zero]
    have hdiff : cross3 (cross3 e₁ e₂ - inner ℝ n (cross3 e₁ e₂) • n) n = 0 := by
      rw [cross3_sub_left, hcn, cross3_smul_left, cross3_self, smul_zero, sub_zero]
    have horth : inner ℝ (cross3 e₁ e₂ - inner ℝ n (cross3 e₁ e₂) • n) n = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
        real_inner_comm (cross3 e₁ e₂) n, sub_self]
    have hsq := norm_cross3_sq (cross3 e₁ e₂ - inner ℝ n (cross3 e₁ e₂) • n) n
    rw [hdiff, norm_zero, zero_pow two_ne_zero, hn, one_pow, mul_one, horth,
      zero_pow two_ne_zero, sub_zero] at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))
  have hd_orth_cr : inner ℝ d (cross3 e₁ e₂) = 0 := by
    rw [hcr_col, real_inner_smul_right, hd3, mul_zero]
  have hsq := norm_cross3_sq d (cross3 e₁ e₂)
  rw [hd_cr, norm_zero, zero_pow two_ne_zero, hd_orth_cr, zero_pow two_ne_zero, sub_zero] at hsq
  have hd0 : ‖d‖ ^ 2 = 0 := (mul_eq_zero.mp hsq.symm).resolve_right (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd0))

namespace IsFirstKindAdapted

variable {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}

/-- Positivity of `ceDet f h q = E G - F^2` and `ceE f q`, `ceG h q` on `U`. -/
theorem ceDet_pos (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    0 < ceDet f h q ∧ 0 < ceE f q ∧ 0 < ceG h q := by
  have htp : 0 < tripleProduct3 (partialU f q) (h q) (ν q) := ha.tripleProduct3_pos hq
  have hcr : tripleProduct3 (partialU f q) (h q) (ν q) =
      inner ℝ (cross3 (partialU f q) (h q)) (ν q) := tripleProduct3_eq_inner_cross3_left _ _ _
  have hcr_pos : 0 < ‖cross3 (partialU f q) (h q)‖ := by
    by_contra h0
    have hzero : cross3 (partialU f q) (h q) = 0 :=
      norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hcr, hzero, inner_zero_left] at htp
    exact lt_irrefl 0 htp
  have hdet_eq : ceDet f h q = ‖cross3 (partialU f q) (h q)‖ ^ 2 := by
    rw [ceDet_def, ceE_def, ceG_def, ceF_def, norm_cross3_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hdet_pos : 0 < ceDet f h q := by rw [hdet_eq]; exact sq_pos_of_pos hcr_pos
  have hE_nonneg : 0 ≤ ceE f q := real_inner_self_nonneg
  have hG_nonneg : 0 ≤ ceG h q := real_inner_self_nonneg
  have hE_pos : 0 < ceE f q := by
    by_contra hE0
    have hEq : ceE f q = 0 := le_antisymm (not_lt.mp hE0) hE_nonneg
    rw [ceDet_def, hEq, zero_mul] at hdet_pos
    nlinarith [sq_nonneg (ceF f h q)]
  have hG_pos : 0 < ceG h q := by
    by_contra hG0
    have hGq : ceG h q = 0 := le_antisymm (not_lt.mp hG0) hG_nonneg
    rw [ceDet_def, hGq, mul_zero] at hdet_pos
    nlinarith [sq_nonneg (ceF f h q)]
  exact ⟨hdet_pos, hE_pos, hG_pos⟩

/-- Exact relation `tripleProduct3 (f_u q) (h q) (ν q) = √(ceDet f h q)` on `U`. -/
theorem tripleProduct3_eq_sqrt_ceDet (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    tripleProduct3 (partialU f q) (h q) (ν q) = Real.sqrt (ceDet f h q) := by
  have htp : 0 < tripleProduct3 (partialU f q) (h q) (ν q) := ha.tripleProduct3_pos hq
  have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
  have hfu_orth : inner ℝ (partialU f q) (ν q) = 0 :=
    ha.isFrontOn.isFrontalOn.inner_partialU_normal hq
  have hh_orth : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
  have hcn : cross3 (cross3 (partialU f q) (h q)) (ν q) = 0 := by
    rw [cross3_cross3_left, hfu_orth, hh_orth, zero_smul, zero_smul, sub_zero]
  have hsq := norm_cross3_sq (cross3 (partialU f q) (h q)) (ν q)
  rw [hcn, norm_zero, zero_pow two_ne_zero, hν1, one_pow, mul_one,
    ← tripleProduct3_eq_inner_cross3_left] at hsq
  have hdet_eq : ceDet f h q = ‖cross3 (partialU f q) (h q)‖ ^ 2 := by
    rw [ceDet_def, ceE_def, ceG_def, ceF_def, norm_cross3_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have htp_sq : tripleProduct3 (partialU f q) (h q) (ν q) ^ 2 = ceDet f h q := by linarith
  rw [← htp_sq, Real.sqrt_sq htp.le]

/-- Smoothness of `ceE`, `ceF`, `ceG`, `ceDet`, `ceL`, `ceM`, `ceN` on `U`. -/
theorem contDiffOn_fundamentals (ha : IsFirstKindAdapted f ν h U p) :
    ContDiffOn ℝ ∞ (ceE f) U ∧ ContDiffOn ℝ ∞ (ceF f h) U ∧ ContDiffOn ℝ ∞ (ceG h) U ∧
    ContDiffOn ℝ ∞ (ceDet f h) U ∧ ContDiffOn ℝ ∞ (ceL f ν) U ∧
    ContDiffOn ℝ ∞ (ceM h ν) U ∧ ContDiffOn ℝ ∞ (ceN h ν) U := by
  have hopen := ha.isOpen
  have hfu := ha.contDiffOn_front.partialU hopen (m := ∞) (by simp)
  have hh := ha.contDiffOn_h
  have hνu := ha.contDiffOn_normal.partialU hopen (m := ∞) (by simp)
  have hνv := ha.contDiffOn_normal.partialV hopen (m := ∞) (by simp)
  have hE : ContDiffOn ℝ ∞ (ceE f) U := hfu.inner ℝ hfu
  have hF : ContDiffOn ℝ ∞ (ceF f h) U := hfu.inner ℝ hh
  have hG : ContDiffOn ℝ ∞ (ceG h) U := hh.inner ℝ hh
  have hD : ContDiffOn ℝ ∞ (ceDet f h) U := (hE.mul hG).sub (hF.pow 2)
  have hL : ContDiffOn ℝ ∞ (ceL f ν) U := (hfu.inner ℝ hνu).neg
  have hM : ContDiffOn ℝ ∞ (ceM h ν) U := (hh.inner ℝ hνu).neg
  have hN : ContDiffOn ℝ ∞ (ceN h ν) U := (hh.inner ℝ hνv).neg
  exact ⟨hE, hF, hG, hD, hL, hM, hN⟩

/-- Symmetry & basic partial-derivative identities on `U`:
1. `f_uv = (q 1 - p 1) • h_u`,
2. `f_vv = h + (q 1 - p 1) • h_v`,
3. `⟨f_uu, ν⟩ = ceL`, `⟨h_u, ν⟩ = ceM`, `⟨h_v, ν⟩ = ceN`, `⟨f_u, ν_v⟩ = -(q 1 - p 1) * ceM`,
4. `ceE_u = 2 ⟨f_uu, f_u⟩`, `ceE_v = 2 (q 1 - p 1) ⟨f_u, h_u⟩`,
   `ceF_u = ⟨f_uu, h⟩ + ⟨f_u, h_u⟩`, `ceG_u = 2 ⟨h_u, h⟩`, `ceG_v = 2 ⟨h_v, h⟩`,
   `ceF_v = (q 1 - p 1) ⟨h_u, h⟩ + ⟨f_u, h_v⟩`. -/
theorem basic_deriv_identities (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    partialV (partialU f) q = (q 1 - p 1) • partialU h q ∧
    partialV (partialV f) q = h q + (q 1 - p 1) • partialV h q ∧
    inner ℝ (partialU (partialU f) q) (ν q) = ceL f ν q ∧
    inner ℝ (partialU h q) (ν q) = ceM h ν q ∧
    inner ℝ (partialV h q) (ν q) = ceN h ν q ∧
    inner ℝ (partialU f q) (partialV ν q) = -(q 1 - p 1) * ceM h ν q ∧
    partialU (ceE f) q = 2 * inner ℝ (partialU (partialU f) q) (partialU f q) ∧
    partialV (ceE f) q = 2 * (q 1 - p 1) * inner ℝ (partialU f q) (partialU h q) ∧
    partialU (ceF f h) q =
      inner ℝ (partialU (partialU f) q) (h q) + inner ℝ (partialU f q) (partialU h q) ∧
    partialU (ceG h) q = 2 * inner ℝ (partialU h q) (h q) ∧
    partialV (ceG h) q = 2 * inner ℝ (partialV h q) (h q) ∧
    partialV (ceF f h) q =
      (q 1 - p 1) * inner ℝ (partialU h q) (h q) + inner ℝ (partialU f q) (partialV h q) := by
  have hopen := ha.isOpen
  have hnhds : U ∈ 𝓝 q := hopen.mem_nhds hq
  have hf_at : ContDiffAt ℝ ∞ f q := ha.contDiffOn_front.contDiffAt hnhds
  have hν_at : ContDiffAt ℝ ∞ ν q := ha.contDiffOn_normal.contDiffAt hnhds
  have hh_at : ContDiffAt ℝ ∞ h q := ha.contDiffOn_h.contDiffAt hnhds
  have hfu_d : DifferentiableAt ℝ (partialU f) q :=
    (hf_at.partialU (m := 1) (by simp)).differentiableAt one_ne_zero
  have hh_d : DifferentiableAt ℝ h q := hh_at.differentiableAt (by simp)
  have hν_d : DifferentiableAt ℝ ν q := hν_at.differentiableAt (by simp)
  have hfv_ev : partialV f =ᶠ[𝓝 q] fun r ↦ (r 1 - p 1) • h r :=
    Filter.eventually_of_mem hnhds fun r hr ↦ ha.partialV_eq hr
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hv_u : partialU (fun r : ℝ² ↦ r 1 - p 1) q = 0 := by
    change partialU (fun r : ℝ² ↦ P1 r - p 1) q = 0
    rw [partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
      partialU_def, P1.fderiv]; simp [P1]
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) q = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) q = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  have h_fvu : partialU (partialV f) q = (q 1 - p 1) • partialU h q := by
    rw [partialU_def, hfv_ev.fderiv_eq, ← partialU_def, partialU_smul hv_d hh_d, hv_u, zero_smul,
      zero_add]
  have h_fuv : partialV (partialU f) q = (q 1 - p 1) • partialU h q := by
    rw [← partialU_partialV_eq_partialV_partialU (hf_at.of_le (by simp)), h_fvu]
  have h_fvv : partialV (partialV f) q = h q + (q 1 - p 1) • partialV h q := by
    rw [partialV_def, hfv_ev.fderiv_eq, ← partialV_def, partialV_smul hv_d hh_d, hv_v, one_smul]
  have hfuν_ev : (fun r : ℝ² ↦ inner ℝ (partialU f r) (ν r)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ ha.isFrontOn.isFrontalOn.inner_partialU_normal hr
  have hhν_ev : (fun r : ℝ² ↦ inner ℝ (h r) (ν r)) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ ha.inner_h_normal hr
  have hL_eq : inner ℝ (partialU (partialU f) q) (ν q) = ceL f ν q := by
    have h0 : partialU (fun r ↦ inner ℝ (partialU f r) (ν r)) q = 0 := by
      rw [partialU_def, hfuν_ev.fderiv_eq]; simp
    rw [partialU_inner hfu_d hν_d] at h0
    rw [ceL_def]; linarith
  have hM_eq : inner ℝ (partialU h q) (ν q) = ceM h ν q := by
    have h0 : partialU (fun r ↦ inner ℝ (h r) (ν r)) q = 0 := by
      rw [partialU_def, hhν_ev.fderiv_eq]; simp
    rw [partialU_inner hh_d hν_d] at h0
    rw [ceM_def]; linarith
  have hN_eq : inner ℝ (partialV h q) (ν q) = ceN h ν q := by
    have h0 : partialV (fun r ↦ inner ℝ (h r) (ν r)) q = 0 := by
      rw [partialV_def, hhν_ev.fderiv_eq]; simp
    rw [partialV_inner hh_d hν_d] at h0
    rw [ceN_def]; linarith
  have hfuνv : inner ℝ (partialU f q) (partialV ν q) = -(q 1 - p 1) * ceM h ν q := by
    have h0 : partialV (fun r ↦ inner ℝ (partialU f r) (ν r)) q = 0 := by
      rw [partialV_def, hfuν_ev.fderiv_eq]; simp
    rw [partialV_inner hfu_d hν_d, h_fuv, real_inner_smul_left, hM_eq] at h0
    linarith
  have hEu : partialU (ceE f) q = 2 * inner ℝ (partialU (partialU f) q) (partialU f q) := by
    change partialU (fun r ↦ inner ℝ (partialU f r) (partialU f r)) q = _
    rw [partialU_inner hfu_d hfu_d, real_inner_comm (partialU f q)]; ring
  have hEv : partialV (ceE f) q = 2 * (q 1 - p 1) * inner ℝ (partialU f q) (partialU h q) := by
    change partialV (fun r ↦ inner ℝ (partialU f r) (partialU f r)) q = _
    rw [partialV_inner hfu_d hfu_d, h_fuv, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (partialU h q)]; ring
  have hFu : partialU (ceF f h) q =
      inner ℝ (partialU (partialU f) q) (h q) + inner ℝ (partialU f q) (partialU h q) := by
    change partialU (fun r ↦ inner ℝ (partialU f r) (h r)) q = _
    exact partialU_inner hfu_d hh_d
  have hGu : partialU (ceG h) q = 2 * inner ℝ (partialU h q) (h q) := by
    change partialU (fun r ↦ inner ℝ (h r) (h r)) q = _
    rw [partialU_inner hh_d hh_d, real_inner_comm (h q)]; ring
  have hGv : partialV (ceG h) q = 2 * inner ℝ (partialV h q) (h q) := by
    change partialV (fun r ↦ inner ℝ (h r) (h r)) q = _
    rw [partialV_inner hh_d hh_d, real_inner_comm (h q)]; ring
  have hFv : partialV (ceF f h) q =
      (q 1 - p 1) * inner ℝ (partialU h q) (h q) + inner ℝ (partialU f q) (partialV h q) := by
    change partialV (fun r ↦ inner ℝ (partialU f r) (h r)) q = _
    rw [partialV_inner hfu_d hh_d, h_fuv, real_inner_smul_left]
  exact ⟨h_fuv, h_fvv, hL_eq, hM_eq, hN_eq, hfuνv, hEu, hEv, hFu, hGu, hGv, hFv⟩

/-- Second partial derivatives of a first-kind adapted wave front in the moving frame
`{f_u, h, ν}` at every `q ∈ U`. -/
theorem second_partials (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    partialU (partialU f) q =
      ceGamma111 f h q • partialU f q + ceGamma211 f h q • h q + ceL f ν q • ν q ∧
    partialV (partialU f) q =
      ((q 1 - p 1) * ceGamma112 f h q) • partialU f q +
      ((q 1 - p 1) * ceGamma212 f h q) • h q + ((q 1 - p 1) * ceM h ν q) • ν q ∧
    partialV (partialV f) q =
      ((q 1 - p 1) * ceGamma122 f h p q) • partialU f q +
      (1 + (q 1 - p 1) * ceGamma222 f h p q) • h q + ((q 1 - p 1) * ceN h ν q) • ν q := by
  have hdet := (ha.ceDet_pos hq).1
  have hdet0 : ceDet f h q ≠ 0 := hdet.ne'
  have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
  have hfuν : inner ℝ (partialU f q) (ν q) = 0 := ha.isFrontOn.isFrontalOn.inner_partialU_normal hq
  have hhν : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
  obtain ⟨hfuv, hfvv, hL, hM, hN, _, hEu, _, hFu, hGu, hGv, hFv⟩ :=
    ha.basic_deriv_identities hq
  have hD_eq : ceE f q * ceG h q - ceF f h q ^ 2 ≠ 0 := hdet0
  refine ⟨?_, ?_, ?_⟩
  · apply frame_decomp_of_orth hν1 hfuν hhν hdet
    · change inner ℝ (partialU (partialU f) q) (partialU f q) =
        ceE f q * ceGamma111 f h q + ceF f h q * ceGamma211 f h q
      rw [ceGamma111, ceGamma211, hEu, hFu]; field_simp [hdet0]; rw [ceDet_def]; ring
    · change inner ℝ (partialU (partialU f) q) (h q) =
        ceF f h q * ceGamma111 f h q + ceG h q * ceGamma211 f h q
      rw [ceGamma111, ceGamma211, hEu, hFu]; field_simp [hdet0]; rw [ceDet_def]; ring
    · exact hL
  · apply frame_decomp_of_orth hν1 hfuν hhν hdet
    · change inner ℝ (partialV (partialU f) q) (partialU f q) =
        ceE f q * ((q 1 - p 1) * ceGamma112 f h q) + ceF f h q * ((q 1 - p 1) * ceGamma212 f h q)
      rw [hfuv, real_inner_smul_left, real_inner_comm (partialU f q), ceGamma112, ceGamma212,
        hGu]; field_simp [hdet0]; rw [ceDet_def]; ring
    · change inner ℝ (partialV (partialU f) q) (h q) =
        ceF f h q * ((q 1 - p 1) * ceGamma112 f h q) + ceG h q * ((q 1 - p 1) * ceGamma212 f h q)
      rw [hfuv, real_inner_smul_left, ceGamma112, ceGamma212, hGu]
      field_simp [hdet0]; rw [ceDet_def]; ring
    · rw [hfuv, real_inner_smul_left, hM]
  · apply frame_decomp_of_orth hν1 hfuν hhν hdet
    · change inner ℝ (partialV (partialV f) q) (partialU f q) =
        ceE f q * ((q 1 - p 1) * ceGamma122 f h p q) +
        ceF f h q * (1 + (q 1 - p 1) * ceGamma222 f h p q)
      rw [hfvv, inner_add_left, real_inner_smul_left, real_inner_comm (partialU f q) (h q),
        real_inner_comm (partialU f q) (partialV h q), ceGamma122, ceGamma222,
        hGu, hGv, hFv]
      have h1 : inner ℝ (partialU f q) (h q) = ceF f h q := rfl
      rw [h1]; field_simp [hdet0]; rw [ceDet_def]; ring
    · change inner ℝ (partialV (partialV f) q) (h q) =
        ceF f h q * ((q 1 - p 1) * ceGamma122 f h p q) +
        ceG h q * (1 + (q 1 - p 1) * ceGamma222 f h p q)
      rw [hfvv, inner_add_left, real_inner_smul_left, ceGamma122, ceGamma222,
        hGu, hGv, hFv]
      have h1 : inner ℝ (h q) (h q) = ceG h q := rfl
      rw [h1]; field_simp [hdet0]; rw [ceDet_def]; ring
    · rw [hfvv, inner_add_left, real_inner_smul_left, hhν, zero_add, hN]

/-- Weingarten equations for `ν_u` and `ν_v` in the frame `{f_u, h}` at every `q ∈ U`. -/
theorem weingarten_equations (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    partialU ν q =
      ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) • partialU f q +
      ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) • h q ∧
    partialV ν q =
      ((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q) • partialU f q +
      (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) • h q := by
  have hopen := ha.isOpen
  have hdet := (ha.ceDet_pos hq).1
  have hdet0 : ceDet f h q ≠ 0 := hdet.ne'
  have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
  have hfuν : inner ℝ (partialU f q) (ν q) = 0 := ha.isFrontOn.isFrontalOn.inner_partialU_normal hq
  have hhν : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
  have hνd : DifferentiableAt ℝ ν q :=
    (ha.contDiffOn_normal.differentiableOn (by simp) q hq).differentiableAt (hopen.mem_nhds hq)
  have hunit : ∀ r ∈ U, ‖ν r‖ = 1 := fun r hr ↦ ha.norm_normal_eq_one hr
  have hνu_orth : inner ℝ (partialU ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit (EuclideanSpace.single 0 1)
  have hνv_orth : inner ℝ (partialV ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit (EuclideanSpace.single 1 1)
  have hfuνv := (ha.basic_deriv_identities hq).2.2.2.2.2.1
  constructor
  · have h := frame_decomp_of_orth hν1 hfuν hhν hdet (partialU ν q)
      ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q)
      ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q) 0
      (by
        change inner ℝ (partialU ν q) (partialU f q) =
          ceE f q * ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) +
          ceF f h q * ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q)
        rw [real_inner_comm]
        have hL : inner ℝ (partialU f q) (partialU ν q) = -ceL f ν q := by simp [ceL_def]
        rw [hL]; field_simp [hdet0]; rw [ceDet_def]; ring)
      (by
        change inner ℝ (partialU ν q) (h q) =
          ceF f h q * ((ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q) +
          ceG h q * ((ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q)
        rw [real_inner_comm]
        have hM : inner ℝ (h q) (partialU ν q) = -ceM h ν q := by simp [ceM_def]
        rw [hM]; field_simp [hdet0]; rw [ceDet_def]; ring)
      hνu_orth
    simpa using h
  · have h := frame_decomp_of_orth hν1 hfuν hhν hdet (partialV ν q)
      ((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q)
      (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q) 0
      (by
        change inner ℝ (partialV ν q) (partialU f q) =
          ceE f q * ((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q) +
          ceF f h q * (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q)
        rw [real_inner_comm, hfuνv]; field_simp [hdet0]; rw [ceDet_def]; ring)
      (by
        change inner ℝ (partialV ν q) (h q) =
          ceF f h q * ((ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q) +
          ceG h q * (((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q)
        rw [real_inner_comm]
        have hN : inner ℝ (h q) (partialV ν q) = -ceN h ν q := by simp [ceN_def]
        rw [hN]; field_simp [hdet0]; rw [ceDet_def]; ring)
      hνv_orth
    simpa using h

/-- Front condition on a first-kind adapted system: `ceN h ν q ≠ 0` at every singular point
`q ∈ U` with `q 1 = p 1` (since `f_v(q) = 0`, `L_f = (f, ν)` being an immersion forces
`ν_v(q) ≠ 0`, and `ν_v(q) = (ceN / ceDet) • (ceF f_u - ceE h)`). -/
theorem ceN_ne_zero_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) : ceN h ν q ≠ 0 := by
  intro hN0
  have hfv0 : partialV f q = 0 := by rw [ha.partialV_eq hq, hqv, sub_self, zero_smul]
  have hνv0 : partialV ν q = 0 := by
    rw [(ha.weingarten_equations hq).2, hqv, sub_self, hN0]
    simp
  have h0 := ha.isFrontOn.legendrian_immersion hq (w := EuclideanSpace.single 1 1) hfv0 hνv0
  have h1 := congrArg (fun v : ℝ² ↦ v 1) h0
  simp at h1

/-- Exact formula for `gaussIdentifier ν q = det(ν_u, ν_v, ν)` on `U`:
`Λ(q) = (ceL * ceN - (q 1 - p 1) * ceM^2) / √(ceDet)`. -/
theorem gaussIdentifier_eq (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    gaussIdentifier ν q =
      (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) / Real.sqrt (ceDet f h q) := by
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  have hdet := (ha.ceDet_pos hq).1
  have hdet0 : ceDet f h q ≠ 0 := hdet.ne'
  set a := (ceF f h q * ceM h ν q - ceG h q * ceL f ν q) / ceDet f h q
  set b := (ceF f h q * ceL f ν q - ceE f q * ceM h ν q) / ceDet f h q
  set c := (ceF f h q * ceN h ν q - (q 1 - p 1) * ceG h q * ceM h ν q) / ceDet f h q
  set d := ((q 1 - p 1) * ceF f h q * ceM h ν q - ceE f q * ceN h ν q) / ceDet f h q
  have htp : tripleProduct3 (partialU ν q) (partialV ν q) (ν q) =
      (a * d - b * c) * tripleProduct3 (partialU f q) (h q) (ν q) := by
    rw [hνu, hνv, tripleProduct3_add_left, tripleProduct3_add_mid, tripleProduct3_add_mid,
      tripleProduct3_smul_left, tripleProduct3_smul_mid, tripleProduct3_self_left,
      tripleProduct3_smul_left, tripleProduct3_smul_mid,
      tripleProduct3_smul_left, tripleProduct3_smul_mid,
      tripleProduct3_smul_left, tripleProduct3_smul_mid, tripleProduct3_self_left,
      tripleProduct3_swap_left (h q) (partialU f q) (ν q)]
    ring
  have hadbc : a * d - b * c =
      (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) / ceDet f h q := by
    simp only [a, b, c, d]
    have hD : ceDet f h q = ceE f q * ceG h q - ceF f h q ^ 2 := rfl
    field_simp [hdet0]
    rw [hD]; ring
  rw [gaussIdentifier_def, htp, hadbc, ha.tripleProduct3_eq_sqrt_ceDet hq]
  have hsq : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  field_simp [hdet0, hsq]
  rw [Real.sq_sqrt hdet.le]

end IsFirstKindAdapted

/-! ### 3. Cuspidal-edge invariants and adapted-coordinate identities -/

/-- Singular curvature $\kappa_s$ along a first-kind adapted coordinate system:
$$\kappa_s = \frac{2 \tilde{F}_u \tilde{E} - \tilde{E}\tilde{E}_{vv} - \tilde{E}_u \tilde{F}}
  {2 \tilde{E}^{3/2}\sqrt{\tilde{E}\tilde{G}-\tilde{F}^2}}.$$ -/
def ceKappaS (f h : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  (2 * partialU (ceF f h) q * ceE f q - ceE f q * partialV (partialV (ceE f)) q -
    partialU (ceE f) q * ceF f h q) / (2 * (ceE f q) ^ ((3 : ℝ) / 2) * Real.sqrt (ceDet f h q))

/-- Limiting normal curvature $\kappa_\nu = \tilde{L} / \tilde{E}$. -/
def ceKappaNu (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ := ceL f ν q / ceE f q

/-- Cuspidal curvature
$\kappa_c = 2 \tilde{N} (\tilde{E} / (\tilde{E}\tilde{G}-\tilde{F}^2))^{3/4}$. -/
def ceKappaC (f h ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  2 * ceN h ν q * (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4)

/-- Cusp-directional torsion $\kappa_t = (\tilde{E}\tilde{M}-\tilde{F}\tilde{L})/
(\tilde{E}\sqrt{\tilde{E}\tilde{G}-\tilde{F}^2})$. -/
def ceKappaT (f h ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  (ceE f q * ceM h ν q - ceF f h q * ceL f ν q) / (ceE f q * Real.sqrt (ceDet f h q))

/-- Intrinsic edge inflectional curvature $\kappa_i$:
$$\kappa_i = \frac{\det(f_u, f_{vv}, f_{uuu})}{|f_u|^3 |f_u \times f_{vv}|}
  - 3 \frac{\langle f_u, f_{uu}\rangle \det(f_u, f_{vv}, f_{uu})}{|f_u|^5 |f_u \times f_{vv}|}.$$ -/
def ceKappaI (f : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  tripleProduct3 (partialU f q) (partialV (partialV f) q)
      (partialU (partialU (partialU f)) q) /
    (‖partialU f q‖ ^ 3 * ‖cross3 (partialU f q) (partialV (partialV f) q)‖) -
  3 * (inner ℝ (partialU f q) (partialU (partialU f) q) *
      tripleProduct3 (partialU f q) (partialV (partialV f) q) (partialU (partialU f) q)) /
    (‖partialU f q‖ ^ 5 * ‖cross3 (partialU f q) (partialV (partialV f) q)‖)

/-- Definitional unfolding of `WaveFront.ceKappaS`. -/
theorem ceKappaS_def (f h : ℝ² → ℝ³) (q : ℝ²) :
    ceKappaS f h q =
      (2 * partialU (ceF f h) q * ceE f q - ceE f q * partialV (partialV (ceE f)) q -
        partialU (ceE f) q * ceF f h q) /
      (2 * (ceE f q) ^ ((3 : ℝ) / 2) * Real.sqrt (ceDet f h q)) := rfl

/-- Definitional unfolding of `WaveFront.ceKappaNu`. -/
@[simp, grind =] theorem ceKappaNu_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    ceKappaNu f ν q = ceL f ν q / ceE f q := rfl

/-- Definitional unfolding of `WaveFront.ceKappaT`. -/
@[simp, grind =] theorem ceKappaT_def (f h ν : ℝ² → ℝ³) (q : ℝ²) :
    ceKappaT f h ν q =
      (ceE f q * ceM h ν q - ceF f h q * ceL f ν q) / (ceE f q * Real.sqrt (ceDet f h q)) := rfl

/-- Definitional unfolding of `WaveFront.ceKappaC`. -/
@[simp, grind =] theorem ceKappaC_def (f h ν : ℝ² → ℝ³) (q : ℝ²) :
    ceKappaC f h ν q = 2 * ceN h ν q * (ceE f q / ceDet f h q) ^ ((3 : ℝ) / 4) := rfl

/-- Definitional unfolding of `WaveFront.ceKappaI`. -/
theorem ceKappaI_def (f : ℝ² → ℝ³) (q : ℝ²) :
    ceKappaI f q =
      tripleProduct3 (partialU f q) (partialV (partialV f) q)
          (partialU (partialU (partialU f)) q) /
        (‖partialU f q‖ ^ 3 * ‖cross3 (partialU f q) (partialV (partialV f) q)‖) -
      3 * (inner ℝ (partialU f q) (partialU (partialU f) q) *
          tripleProduct3 (partialU f q) (partialV (partialV f) q) (partialU (partialU f) q)) /
        (‖partialU f q‖ ^ 5 * ‖cross3 (partialU f q) (partialV (partialV f) q)‖) := rfl

namespace IsFirstKindAdapted

variable {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}

/-- Along the singular curve `q 1 = p 1`, `∂_v²(ceE f) q = 2 ⟨f_u q, h_u q⟩`. -/
theorem partialVV_ceE_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) :
    partialV (partialV (ceE f)) q = 2 * inner ℝ (partialU f q) (partialU h q) := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  have hev : partialV (ceE f) =ᶠ[𝓝 q] fun r ↦
      (r 1 - p 1) * (2 * inner ℝ (partialU f r) (partialU h r)) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ by
      rw [(ha.basic_deriv_identities hr).2.2.2.2.2.2.2.1]; ring
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hv_d : DifferentiableAt ℝ (fun r : ℝ² ↦ r 1 - p 1) q :=
    P1.differentiableAt.sub (differentiableAt_const _)
  have hf_at := ha.contDiffOn_front.contDiffAt hnhds
  have hh_at := ha.contDiffOn_h.contDiffAt hnhds
  have h2_d : DifferentiableAt ℝ (fun r ↦ 2 * inner ℝ (partialU f r) (partialU h r)) q :=
    (differentiableAt_const (2 : ℝ)).fun_mul
      (((hf_at.partialU (m := 1) (by simp)).differentiableAt one_ne_zero).inner ℝ
        ((hh_at.partialU (m := 1) (by simp)).differentiableAt one_ne_zero))
  have hv_v : partialV (fun r : ℝ² ↦ r 1 - p 1) q = 1 := by
    change partialV (fun r : ℝ² ↦ P1 r - p 1) q = 1
    rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
      partialV_def, P1.fderiv]; simp [P1]
  rw [partialV_def, hev.fderiv_eq, ← partialV_def, partialV_mul hv_d h2_d, hv_v, hqv, sub_self,
    one_mul, zero_mul, add_zero]

/-- Relation between `ceGamma211` and `ceKappaS` along the singular curve `q 1 = p 1`. -/
theorem ceGamma211_eq_on_axis (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) :
    ceGamma211 f h q =
      (ceE f q) ^ ((3 : ℝ) / 2) / Real.sqrt (ceDet f h q) * ceKappaS f h q := by
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  have hEvv := ha.partialVV_ceE_on_axis hq hqv
  have hE32 : (ceE f q) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
  have hsq : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  rw [ceGamma211, ceKappaS, hEvv]
  field_simp [hdet.ne', hE32, hsq]
  rw [Real.sq_sqrt hdet.le]

/-- Adapted-coordinate expression for the edge inflectional curvature along the singular curve
`q 1 = p 1`:
$$\kappa_i = \frac{(\tilde{E}\tilde{M}-\tilde{F}\tilde{L})(2\tilde{F}_u\tilde{E}
  - \tilde{E}\tilde{E}_{vv}-\tilde{E}_u\tilde{F})}{2\tilde{E}^{5/2}(\tilde{E}\tilde{G}-\tilde{F}^2)}
  + \frac{\tilde{E}\tilde{L}_u - \tilde{E}_u\tilde{L}}{\tilde{E}^{5/2}}.$$ -/
theorem ceKappaI_eq_adapted (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) :
    ceKappaI f q =
      ((ceE f q * ceM h ν q - ceF f h q * ceL f ν q) *
        (2 * partialU (ceF f h) q * ceE f q - ceE f q * partialV (partialV (ceE f)) q -
          partialU (ceE f) q * ceF f h q)) /
        (2 * (ceE f q) ^ ((5 : ℝ) / 2) * ceDet f h q) +
      (ceE f q * partialU (ceL f ν) q - partialU (ceE f) q * ceL f ν q) /
        (ceE f q) ^ ((5 : ℝ) / 2) := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  have hfu_norm : ‖partialU f q‖ = Real.sqrt (ceE f q) := by
    rw [ceE_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hfvv_eq : partialV (partialV f) q = h q := by
    rw [(ha.basic_deriv_identities hq).2.1, hqv, sub_self, zero_smul, add_zero]
  have hcr_norm : ‖cross3 (partialU f q) (h q)‖ = Real.sqrt (ceDet f h q) := by
    have hdet_eq : ceDet f h q = ‖cross3 (partialU f q) (h q)‖ ^ 2 := by
      rw [ceDet_def, ceE_def, ceG_def, ceF_def, norm_cross3_sq,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [hdet_eq, Real.sqrt_sq (norm_nonneg _)]
  have htp_eq : tripleProduct3 (partialU f q) (h q) (ν q) = Real.sqrt (ceDet f h q) :=
    ha.tripleProduct3_eq_sqrt_ceDet hq
  have hfuu_ev : partialU (partialU f) =ᶠ[𝓝 q] fun r ↦
      ceGamma111 f h r • partialU f r + ceGamma211 f h r • h r + ceL f ν r • ν r :=
    Filter.eventually_of_mem hnhds fun r hr ↦ (ha.second_partials hr).1
  obtain ⟨hEc, hFc, hGc, hDc, hLc, _, _⟩ := ha.contDiffOn_fundamentals
  have hfu_at := (ha.contDiffOn_front.contDiffAt hnhds).partialU (m := ∞) (by simp)
  have hh_at := ha.contDiffOn_h.contDiffAt hnhds
  have hν_at := ha.contDiffOn_normal.contDiffAt hnhds
  have hD_ne : ceDet f h q ≠ 0 := hdet.ne'
  have hg111_d : DifferentiableAt ℝ (ceGamma111 f h) q := by
    have hE_at := hEc.contDiffAt hnhds
    have hF_at := hFc.contDiffAt hnhds
    have hG_at := hGc.contDiffAt hnhds
    have hD_at := hDc.contDiffAt hnhds
    have hhu_at := hh_at.partialU (m := ∞) (by simp)
    have hnum : ContDiffAt ℝ ∞ (fun r ↦ ceG h r * partialU (ceE f) r -
        2 * ceF f h r * partialU (ceF f h) r +
        2 * ceF f h r * inner ℝ (partialU f r) (partialU h r)) q :=
      ((hG_at.mul (hE_at.partialU (m := ∞) (by simp))).sub
        ((contDiffAt_const.mul hF_at).mul (hF_at.partialU (m := ∞) (by simp)))).add
        ((contDiffAt_const.mul hF_at).mul (hfu_at.inner ℝ hhu_at))
    exact (hnum.div (contDiffAt_const.mul hD_at) (mul_ne_zero two_ne_zero hD_ne)).differentiableAt
      (by simp)
  have hg211_d : DifferentiableAt ℝ (ceGamma211 f h) q := by
    have hE_at := hEc.contDiffAt hnhds
    have hF_at := hFc.contDiffAt hnhds
    have hD_at := hDc.contDiffAt hnhds
    have hhu_at := hh_at.partialU (m := ∞) (by simp)
    have hnum : ContDiffAt ℝ ∞ (fun r ↦ 2 * ceE f r * partialU (ceF f h) r -
        2 * ceE f r * inner ℝ (partialU f r) (partialU h r) -
        ceF f h r * partialU (ceE f) r) q :=
      (((contDiffAt_const.mul hE_at).mul (hF_at.partialU (m := ∞) (by simp))).sub
        ((contDiffAt_const.mul hE_at).mul (hfu_at.inner ℝ hhu_at))).sub
        (hF_at.mul (hE_at.partialU (m := ∞) (by simp)))
    exact (hnum.div (contDiffAt_const.mul hD_at) (mul_ne_zero two_ne_zero hD_ne)).differentiableAt
      (by simp)
  have hL_d : DifferentiableAt ℝ (ceL f ν) q := (hLc.contDiffAt hnhds).differentiableAt (by simp)
  have hfu_d : DifferentiableAt ℝ (partialU f) q := hfu_at.differentiableAt (by simp)
  have hh_d : DifferentiableAt ℝ h q := hh_at.differentiableAt (by simp)
  have hν_d : DifferentiableAt ℝ ν q := hν_at.differentiableAt (by simp)
  have hfuuu_eq : partialU (partialU (partialU f)) q =
      (partialU (ceGamma111 f h) q • partialU f q + ceGamma111 f h q • partialU (partialU f) q) +
      (partialU (ceGamma211 f h) q • h q + ceGamma211 f h q • partialU h q) +
      (partialU (ceL f ν) q • ν q + ceL f ν q • partialU ν q) := by
    rw [partialU_def, hfuu_ev.fderiv_eq, ← partialU_def]
    have h1 := partialU_add ((hg111_d.fun_smul hfu_d).fun_add (hg211_d.fun_smul hh_d))
      (hL_d.fun_smul hν_d)
    have h2 := partialU_add (hg111_d.fun_smul hfu_d) (hg211_d.fun_smul hh_d)
    have h3 := partialU_smul hg111_d hfu_d
    have h4 := partialU_smul hg211_d hh_d
    have h5 := partialU_smul hL_d hν_d
    simpa only [Pi.add_apply, Pi.smul_apply] using h1.trans (by rw [h2, h3, h4, h5])
  have hcr_orth : cross3 (partialU f q) (h q) = Real.sqrt (ceDet f h q) • ν q := by
    have hfuν : inner ℝ (partialU f q) (ν q) = 0 :=
      ha.isFrontOn.isFrontalOn.inner_partialU_normal hq
    have hhν : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
    have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
    have h := frame_decomp_of_orth hν1 hfuν hhν hdet (cross3 (partialU f q) (h q)) 0 0
      (Real.sqrt (ceDet f h q))
      (by simp [inner_cross3_left_self])
      (by simp [inner_cross3_right_self])
      (by rw [← tripleProduct3_eq_inner_cross3_left, htp_eq])
    simpa using h
  have htp_vec (w : ℝ³) : tripleProduct3 (partialU f q) (h q) w =
      Real.sqrt (ceDet f h q) * inner ℝ w (ν q) := by
    rw [tripleProduct3_eq_inner_cross3_left, hcr_orth, real_inner_smul_left, real_inner_comm]
  have hνu_ν : inner ℝ (partialU ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hν_d (fun r hr ↦ ha.norm_normal_eq_one hr)
      (EuclideanSpace.single 0 1)
  have hfuν : inner ℝ (partialU f q) (ν q) = 0 := ha.isFrontOn.isFrontalOn.inner_partialU_normal hq
  have hhν : inner ℝ (h q) (ν q) = 0 := ha.inner_h_normal hq
  have hν1 : ‖ν q‖ = 1 := ha.norm_normal_eq_one hq
  obtain ⟨_, _, hL_id, hM_id, _, _, hEu, _, _, _, _, _⟩ := ha.basic_deriv_identities hq
  have htp3 : tripleProduct3 (partialU f q) (h q) (partialU (partialU (partialU f)) q) =
      Real.sqrt (ceDet f h q) *
        (ceGamma111 f h q * ceL f ν q + ceGamma211 f h q * ceM h ν q + partialU (ceL f ν) q) := by
    rw [htp_vec, hfuuu_eq]
    simp only [inner_add_left, real_inner_smul_left, hfuν, hhν, hνu_ν, hL_id, hM_id,
      real_inner_self_eq_norm_sq, hν1, one_pow, mul_one, mul_zero, zero_add, add_zero]
  have htp2 : tripleProduct3 (partialU f q) (h q) (partialU (partialU f) q) =
      Real.sqrt (ceDet f h q) * ceL f ν q := by
    rw [htp_vec, hL_id]
  have hfu_fuu : inner ℝ (partialU f q) (partialU (partialU f) q) = partialU (ceE f) q / 2 := by
    rw [real_inner_comm, hEu]; ring
  have hsqE_pos : 0 < Real.sqrt (ceE f q) := Real.sqrt_pos.mpr hE
  have hsqD_pos : 0 < Real.sqrt (ceDet f h q) := Real.sqrt_pos.mpr hdet
  have hrpow52 : (ceE f q) ^ ((5 : ℝ) / 2) = Real.sqrt (ceE f q) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hE.le]; norm_num
  have hrpow3 : Real.sqrt (ceE f q) ^ 5 = ceE f q * Real.sqrt (ceE f q) ^ 3 := by
    have h2 : Real.sqrt (ceE f q) ^ 2 = ceE f q := Real.sq_sqrt hE.le
    calc Real.sqrt (ceE f q) ^ 5 = Real.sqrt (ceE f q) ^ 2 * Real.sqrt (ceE f q) ^ 3 := by ring
      _ = ceE f q * Real.sqrt (ceE f q) ^ 3 := by rw [h2]
  rw [ceKappaI, hfvv_eq, hfu_norm, hcr_norm, htp3, htp2, hfu_fuu, hrpow52, hrpow3,
    ha.partialVV_ceE_on_axis hq hqv, ceGamma111, ceGamma211]
  have hE0 : ceE f q ≠ 0 := hE.ne'
  have hsqE0 : Real.sqrt (ceE f q) ≠ 0 := hsqE_pos.ne'
  have hsqD0 : Real.sqrt (ceDet f h q) ≠ 0 := hsqD_pos.ne'
  have hD_exp : ceDet f h q = ceE f q * ceG h q - ceF f h q ^ 2 := rfl
  field_simp [hE0, hD_ne, hsqE0, hsqD0]
  rw [hD_exp]; ring

/-- Invariant identity along the singular curve `q 1 = p 1`:
$$\kappa_i = \kappa_t \kappa_s + \frac{\partial_u \kappa_\nu}{\sqrt{\tilde{E}}}.$$ -/
theorem ceKappaI_eq_mul_add_deriv (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U)
    (hqv : q 1 = p 1) :
    ceKappaI f q =
      ceKappaT f h ν q * ceKappaS f h q + partialU (ceKappaNu f ν) q / Real.sqrt (ceE f q) := by
  have hopen := ha.isOpen
  have hnhds := hopen.mem_nhds hq
  have ⟨hdet, hE, _⟩ := ha.ceDet_pos hq
  obtain ⟨hEc, _, _, _, hLc, _, _⟩ := ha.contDiffOn_fundamentals
  have hE_d : DifferentiableAt ℝ (ceE f) q := (hEc.contDiffAt hnhds).differentiableAt (by simp)
  have hL_d : DifferentiableAt ℝ (ceL f ν) q := (hLc.contDiffAt hnhds).differentiableAt (by simp)
  have hknu_u : partialU (ceKappaNu f ν) q =
      (partialU (ceL f ν) q * ceE f q - ceL f ν q * partialU (ceE f) q) / ceE f q ^ 2 := by
    have hmul : partialU (fun r ↦ ceKappaNu f ν r * ceE f r) q = partialU (ceL f ν) q := by
      have hev : (fun r ↦ ceKappaNu f ν r * ceE f r) =ᶠ[𝓝 q] ceL f ν :=
        Filter.eventually_of_mem hnhds fun r hr ↦ div_mul_cancel₀ _ (ha.ceDet_pos hr).2.1.ne'
      rw [partialU_def, hev.fderiv_eq, ← partialU_def]
    have hknu_d : DifferentiableAt ℝ (ceKappaNu f ν) q :=
      ((hLc.contDiffAt hnhds).div (hEc.contDiffAt hnhds) hE.ne').differentiableAt (by simp)
    rw [partialU_mul hknu_d hE_d] at hmul
    rw [ceKappaNu] at hmul
    have hE0 : ceE f q ≠ 0 := hE.ne'
    field_simp [hE0] at hmul ⊢
    linear_combination hmul
  rw [ha.ceKappaI_eq_adapted hq hqv, ceKappaT, ceKappaS, hknu_u]
  have hrpow32 : (ceE f q) ^ ((3 : ℝ) / 2) = ceE f q * Real.sqrt (ceE f q) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hE.le (by norm_num)]; norm_num
  have hrpow52 : (ceE f q) ^ ((5 : ℝ) / 2) = ceE f q ^ 2 * Real.sqrt (ceE f q) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hE]; norm_num
  rw [hrpow32, hrpow52]
  have hsqE0 : Real.sqrt (ceE f q) ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hsqD0 : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  field_simp [hE.ne', hdet.ne', hsqE0, hsqD0]
  rw [Real.sq_sqrt hdet.le]; ring

end IsFirstKindAdapted

/-! ### 4. Non-vacuity and separation witnesses for first-kind adapted fronts -/

/-- Positive witness for `IsFirstKindAdapted`: the standard cuspidal edge
`f(u, v) = (u, v² / 2, v³ / 3)` with `h(u, v) = (0, 1, v)` and unit normal
`ν(u, v) = (0, -v, 1) / √(1 + v²)` is first-kind adapted on `Set.univ` at `0`. -/
theorem isFirstKindAdapted_standardCuspidalEdge :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, (1 / 2 : ℝ) * q 1 ^ 2, (1 / 3 : ℝ) * q 1 ^ 3]
    let h : ℝ² → ℝ³ := fun q ↦ toLp 2 ![0, 1, q 1]
    let ν : ℝ² → ℝ³ := fun q ↦ (Real.sqrt (1 + q 1 ^ 2))⁻¹ • toLp 2 ![0, -q 1, 1]
    IsFirstKindAdapted f ν h Set.univ 0 := by
  intro f h ν
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf_eq : f = fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
      ((1 / 2 : ℝ) * P1 q ^ 2) • EuclideanSpace.single 1 (1 : ℝ) +
      ((1 / 3 : ℝ) * P1 q ^ 3) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [f, P0, P1]
  have hh_eq : h = fun q ↦ (1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
      P1 q • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [h, P1]
  let raw : ℝ² → ℝ³ := fun q ↦ toLp 2 ![0, -q 1, 1]
  have hraw_eq : raw = fun q ↦ (-P1 q) • EuclideanSpace.single 1 (1 : ℝ) +
      (1 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [raw, P1]
  have hf_c : ContDiff ℝ ∞ f := by
    rw [hf_eq]
    exact ((P0.contDiff.smul contDiff_const).add
      ((contDiff_const.mul (P1.contDiff.pow 2)).smul contDiff_const)).add
      ((contDiff_const.mul (P1.contDiff.pow 3)).smul contDiff_const)
  have hh_c : ContDiff ℝ ∞ h := by
    rw [hh_eq]; exact contDiff_const.add (P1.contDiff.smul contDiff_const)
  have hraw_c : ContDiff ℝ ∞ raw := by
    rw [hraw_eq]; exact (P1.contDiff.neg.smul contDiff_const).add contDiff_const
  have hden_pos : ∀ q : ℝ², 0 < 1 + q 1 ^ 2 := fun q ↦ by positivity
  have hsinv_c : ContDiff ℝ ∞ (fun q : ℝ² ↦ (Real.sqrt (1 + q 1 ^ 2))⁻¹) :=
    ((contDiff_const.add (P1.contDiff.pow 2)).sqrt fun q ↦ (hden_pos q).ne').inv
      fun q ↦ (Real.sqrt_pos.mpr (hden_pos q)).ne'
  have hν_c : ContDiff ℝ ∞ ν := hsinv_c.smul hraw_c
  have hfu : ∀ q : ℝ², partialU f q = toLp 2 ![1, 0, 0] := by
    intro q; rw [partialU_eq_deriv (hf_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ f (toLp 2 ![t, q 1])) =
        fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          toLp 2 ![0, (1 / 2 : ℝ) * q 1 ^ 2, (1 / 3 : ℝ) * q 1 ^ 3] := by
      funext t; ext i; fin_cases i <;> simp [f]
    have hd : HasDerivAt (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        toLp 2 ![0, (1 / 2 : ℝ) * q 1 ^ 2, (1 / 3 : ℝ) * q 1 ^ 3])
        ((1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) + 0) (q 0) :=
      ((hasDerivAt_id (q 0)).smul_const _).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]
    ext i; fin_cases i <;> simp
  have hfv : ∀ q : ℝ², partialV f q = (q 1 - (0 : ℝ²) 1) • h q := by
    intro q; rw [partialV_eq_deriv (hf_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ f (toLp 2 ![q 0, t])) =
        fun t : ℝ ↦ q 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          ((1 / 2 : ℝ) * t ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          ((1 / 3 : ℝ) * t ^ 3) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext t; ext i; fin_cases i <;> simp [f]
    have hd1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) •
        (EuclideanSpace.single 1 (1 : ℝ) : ℝ³))
        (((1 / 2 : ℝ) * ((2 : ℕ) * q 1 ^ (2 - 1))) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³))
        (q 1) :=
      ((hasDerivAt_pow 2 (q 1)).const_mul (1 / 2 : ℝ)).smul_const _
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 / 3 : ℝ) * t ^ 3) •
        (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        (((1 / 3 : ℝ) * ((3 : ℕ) * q 1 ^ (3 - 1))) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        (q 1) :=
      ((hasDerivAt_pow 3 (q 1)).const_mul (1 / 3 : ℝ)).smul_const _
    have hd : HasDerivAt (fun t : ℝ ↦ q 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        ((1 / 2 : ℝ) * t ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
        ((1 / 3 : ℝ) * t ^ 3) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        (0 + (((1 / 2 : ℝ) * ((2 : ℕ) * q 1 ^ (2 - 1))) •
          (EuclideanSpace.single 1 (1 : ℝ) : ℝ³)) +
          (((1 / 3 : ℝ) * ((3 : ℕ) * q 1 ^ (3 - 1))) •
          (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))) (q 1) :=
      ((hasDerivAt_const _ _).add hd1).add hd2
    rw [hline, hd.deriv]
    ext i; fin_cases i <;> simp [h]; ring
  have hrawv : ∀ q : ℝ², partialV raw q = toLp 2 ![0, -1, 0] := by
    intro q; rw [partialV_eq_deriv (hraw_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ raw (toLp 2 ![q 0, t])) =
        fun t : ℝ ↦ (-t) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
          (1 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³) := by
      funext t; ext i; fin_cases i <;> simp [raw]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) +
        (1 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))
        ((-1 : ℝ) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ³) + 0) (q 1) :=
      ((hasDerivAt_id (q 1)).neg.smul_const _).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]
    ext i; fin_cases i <;> simp
  have hunit : ∀ q : ℝ², ‖ν q‖ = 1 := by
    intro q
    have hnr : ‖raw q‖ = Real.sqrt (1 + q 1 ^ 2) := by
      have hsq : ‖raw q‖ ^ 2 = 1 + q 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, raw]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [show ν q = (Real.sqrt (1 + q 1 ^ 2))⁻¹ • raw q from rfl, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (Real.sqrt_pos.mpr (hden_pos q)), hnr,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hden_pos q)).ne']
  have hraw_orth_h : ∀ q : ℝ², inner ℝ (h q) (raw q) = 0 := fun q ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [h, raw]
  have hνv_ne : ∀ q : ℝ², partialV ν q ≠ 0 := by
    intro q h0
    have hpv := partialV_smul (hsinv_c.differentiable (by simp) q)
      (hraw_c.differentiable (by simp) q)
    change partialV ν q = _ at hpv
    rw [h0] at hpv
    have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ (h q) v) hpv.symm
    simp only [inner_zero_right, inner_add_right, real_inner_smul_right, hraw_orth_h q, mul_zero,
      zero_add, hrawv q] at hdot
    have hin : inner ℝ (h q) (toLp 2 ![0, -1, 0]) = -1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [h]
    rw [hin, mul_neg_one, neg_eq_zero, inv_eq_zero] at hdot
    exact (Real.sqrt_pos.mpr (hden_pos q)).ne' hdot
  refine ⟨⟨⟨isOpen_univ, hf_c.contDiffOn, hν_c.contDiffOn, fun q _ ↦ ⟨hunit q, ?_, ?_⟩⟩,
    fun q _ w hfw hνw ↦ ?_⟩, Set.mem_univ 0, hh_c.contDiffOn, fun q _ ↦ hfv q, fun q _ ↦ ?_,
    fun q _ ↦ ?_⟩
  · rw [hfu q, show ν q = (Real.sqrt (1 + q 1 ^ 2))⁻¹ • raw q from rfl, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]; simp [raw]
  · rw [hfv q, show ν q = (Real.sqrt (1 + q 1 ^ 2))⁻¹ • raw q from rfl, real_inner_smul_left,
      real_inner_smul_right, hraw_orth_h q, mul_zero, mul_zero]
  · rw [fderiv_eq_partialU_add_partialV, hfu q, hfv q] at hfw
    have hw0 : w 0 = 0 := by simpa [h] using congrArg (fun v : ℝ³ ↦ v 0) hfw
    rw [fderiv_eq_partialU_add_partialV, hw0, zero_smul, zero_add] at hνw
    have hw1 : w 1 = 0 := (smul_eq_zero.mp hνw).resolve_right (hνv_ne q)
    ext i; fin_cases i <;> assumption
  · rw [show ν q = (Real.sqrt (1 + q 1 ^ 2))⁻¹ • raw q from rfl, real_inner_smul_right,
      hraw_orth_h q, mul_zero]
  · rw [tripleProduct3_eq_inner_cross3_left, hfu q,
      show ν q = (Real.sqrt (1 + q 1 ^ 2))⁻¹ • raw q from rfl, real_inner_smul_right]
    have hcr : cross3 (toLp 2 ![1, 0, 0]) (h q) = raw q := by
      ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, h, raw]
    rw [hcr, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 3, ‖raw q i‖ ^ 2 = 1 + q 1 ^ 2 := by
      simp [Fin.sum_univ_three, raw]; ring
    rw [hsum]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hden_pos q))) (hden_pos q)

/-- Negative witness: the constant zero map is never first-kind adapted at any point. -/
theorem not_isFirstKindAdapted_zero (ν h : ℝ² → ℝ³) (U : Set ℝ²) (p : ℝ²) :
    ¬ IsFirstKindAdapted (fun _ ↦ (0 : ℝ³)) ν h U p := by
  intro ha
  have hpos := ha.tripleProduct3_pos ha.mem_domain
  have hfu0 : partialU (fun _ : ℝ² ↦ (0 : ℝ³)) p = 0 := partialU_const 0 p
  rw [hfu0, tripleProduct3_eq_inner_cross3_left, cross3_zero_left, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

end

end WaveFront
