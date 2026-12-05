module

public import PaperLib.Geometry.AffineDifferentialGeometry.EquiaffineFrenet
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Centro-Equiaffine and Centro-Affine Plane Curves

Centro-equiaffine ($\mathrm{SL}(2, \mathbb{R})$-invariant) and centro-affine
($\mathrm{GL}(2, \mathbb{R})$-invariant) differential geometry for curves $C : \mathbb{R} \to V$
in a real normed space $V$ with alternating two-form
$\omega : V [\bigwedge^{\mathrm{Fin}\,2}] \to_{\ell[\mathbb{R}]} \mathbb{R}$:

1. **Centro-equiaffine invariants**: `Affine.centroEquiaffineSpeed`, `Affine.IsStarShapedAt`,
   `Affine.IsRegularCentroaffineAt`, `Affine.IsCentroEquiaffineArcLengthOn`,
   `Affine.centroEquiaffineCurvature`, `Affine.centroEquiaffineArea`, scaling laws, and
   $\mu(\sigma)\,C(\sigma) + C''(\sigma) = 0$.
2. **Centro-affine invariants**: `Affine.centroaffineRatio`, `Affine.centroaffineSign`,
   `Affine.centroaffineSpeed`, `Affine.centroaffineArcLength`, `Affine.IsCentroaffineArcLengthOn`,
   `Affine.centroaffineCurvature`, reparametrization and $\mathrm{GL}(2, \mathbb{R})$ invariance,
   conversion under centro-equiaffine arc length, logarithmic density derivative identity, and
   $\int_0^T \varphi \cdot v = 0$ on periodic curves.
3. **Ellipses, classification, and isoperimetric Cauchy–Schwarz bridge**: `Affine.planarEllipse`,
   strictly super-$2\pi$ arc length of off-center ellipses enclosing the origin, classification of
   $\varphi \equiv 0$ ($\varepsilon = 1$) as centered ellipses, $L \le 2\pi$ with equality
   characterization, and separating witnesses.

## Main declarations

- `Affine.centroEquiaffineSpeed`, `Affine.IsStarShapedAt`, `Affine.IsRegularCentroaffineAt`,
  `Affine.IsCentroEquiaffineArcLengthOn`, `Affine.centroEquiaffineCurvature`,
  `Affine.centroEquiaffineArea`, `Affine.centroEquiaffineSpeed_comp`,
  `Affine.centroEquiaffineSpeed_linearMap_comp`, `Affine.alternating_self_deriv_deriv_eq_zero`,
  `Affine.deriv_deriv_add_centroEquiaffineCurvature_smul_eq_zero`,
  `Affine.centroEquiaffineArea_eq_half_sub_of_isCentroEquiaffineArcLengthOn`.
- `Affine.centroaffineRatio`, `Affine.centroaffineSign`, `Affine.centroaffineSpeed`,
  `Affine.centroaffineArcLength`, `Affine.IsCentroaffineArcLengthOn`,
  `Affine.centroaffineCurvature`, `Affine.centroaffineCurvature_of_abs_centroaffineRatio_eq_one`,
  `Affine.centroaffineRatio_comp`, `Affine.centroaffineSign_comp`,
  `Affine.centroaffineSpeed_comp`, `Affine.centroaffineArcLength_comp`,
  `Affine.centroaffineCurvature_comp`, `Affine.centroaffineCurvature_linearMap_comp`,
  `Affine.centroaffineSign_of_isCentroEquiaffineArcLengthOn`,
  `Affine.centroaffineSpeed_of_isCentroEquiaffineArcLengthOn`,
  `Affine.centroaffineCurvature_of_isCentroEquiaffineArcLengthOn`,
  `Affine.hasDerivAt_log_centroaffineDensity`,
  `Affine.integral_centroaffineCurvature_mul_centroaffineSpeed_eq_zero`,
  `Affine.integral_centroaffineCurvature_eq_zero_of_isCentroaffineArcLengthOn`.
- `Affine.planarEllipse`, `Affine.two_mul_pi_lt_centroaffineArcLength_planarEllipse`,
  `Affine.centroaffineCurvature_eq_zero_iff_eq_cos_smul_add_sin_smul`,
  `Affine.centroaffineArcLength_le_two_mul_pi_of_isCentroEquiaffineArcLengthOn`,
  `Affine.centroaffineArcLength_eq_two_mul_pi_iff_of_isCentroEquiaffineArcLengthOn`.
-/

public section

open Set MeasureTheory
open scoped Matrix Topology

namespace Affine

section PrivateHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma alt_self (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (u : V) : ω ![u, u] = 0 :=
  ω.map_eq_zero_of_eq (i := 0) (j := 1) ![u, u] rfl Fin.zero_ne_one

private lemma alt_swap (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v : V) : ω ![v, u] = -ω ![u, v] := by
  simpa using alternatingTwoForm_linear_comb ω 0 1 1 0 u v

private lemma alt_add_right (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v w : V) :
    ω ![u, v + w] = ω ![u, v] + ω ![u, w] := by
  let B := ω.toMultilinearMap.toBilinMap
  have hB : ∀ x y : V, ω ![x, y] = B x y := fun x y ↦
    (ω.toMultilinearMap.toBilinMap_apply x y).symm
  simp only [hB, map_add]

private lemma alt_smul_left (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : ℝ) (u v : V) :
    ω ![a • u, v] = a * ω ![u, v] := by
  simpa using alternatingTwoForm_linear_comb ω a 0 0 1 u v

private lemma alt_smul_right (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : ℝ) (u v : V) :
    ω ![u, a • v] = a * ω ![u, v] := by
  simpa using alternatingTwoForm_linear_comb ω 1 0 0 a u v

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma sign_mul_pos_eq {a x : ℝ} (ha : 0 < a) : Real.sign (a * x) = Real.sign x := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hn)]
  · simp
  · rw [Real.sign_of_pos hp, Real.sign_of_pos (mul_pos ha hp)]

end PrivateHelpers

section PrivateCalculusHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma deriv3_linearMap_comp [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) {C : ℝ → V} {p : ℝ}
    (hC : ContDiffAt ℝ 3 C p) :
    deriv (deriv (deriv (A ∘ C))) p = A (deriv (deriv (deriv C)) p) := by
  have hev : deriv (deriv (A ∘ C)) =ᶠ[𝓝 p] fun s ↦ A (deriv (deriv C) s) := by
    filter_upwards [hC.eventually (by simp)] with s hs
    exact deriv_deriv_affineMap_comp A.toAffineMap (hs.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  exact hev.deriv_eq.trans
    (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p
      (((hC.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma hasDerivAt_of_contDiffAt2 {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 2 C p) :
    HasDerivAt C (deriv C p) p ∧ HasDerivAt (deriv C) (deriv (deriv C) p) p :=
  ⟨((hC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero).hasDerivAt,
    ((hC.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma hasDerivAt_of_contDiffAt3 {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 3 C p) :
    HasDerivAt C (deriv C p) p ∧ HasDerivAt (deriv C) (deriv (deriv C) p) p ∧
      HasDerivAt (deriv (deriv C)) (deriv (deriv (deriv C)) p) p :=
  ⟨(hasDerivAt_of_contDiffAt2 (hC.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).1,
    (hasDerivAt_of_contDiffAt2 (hC.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).2,
    (((hC.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma continuousAt_affineWronskian_local [FiniteDimensional ℝ V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 2 C p) :
    ContinuousAt (affineWronskian ω C) p := by
  have hd1 : ContDiffAt ℝ 1 (deriv C) p := hC.derivWithin (m := 1) (by norm_num)
  rw [affineWronskian_def]; simpa only [Function.comp_apply, alternatingTwoFormToCLM_apply] using
    ((alternatingTwoFormToCLM ω).continuous.continuousAt.comp hd1.continuousAt).clm_apply
      (hd1.derivWithin (m := 0) (by norm_num)).continuousAt

private lemma hasDerivAt_affineWronskian_local [FiniteDimensional ℝ V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 3 C p) :
    HasDerivAt (affineWronskian ω C) (ω ![deriv C p, deriv (deriv (deriv C)) p]) p := by
  obtain ⟨-, hd2, hd3⟩ := hasDerivAt_of_contDiffAt3 hC
  have hB := (alternatingTwoFormToCLM ω).hasDerivAt_of_bilinear (fun _ ↦ hd2) (fun _ ↦ hd3)
  simp only [alternatingTwoFormToCLM_apply, alt_self, add_zero] at hB
  rw [affineWronskian_def]; exact hB

private lemma deriv2_comp_at {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ u) (hC : ContDiffAt ℝ 2 C (ψ u)) :
    deriv (deriv (C ∘ ψ)) u =
      deriv (deriv ψ) u • deriv C (ψ u) + (deriv ψ u) ^ 2 • deriv (deriv C) (ψ u) := by
  have hev : deriv (C ∘ ψ) =ᶠ[𝓝 u] fun s ↦ deriv ψ s • deriv C (ψ s) := by
    filter_upwards [hψ.eventually (by simp),
      hψ.continuousAt.eventually (hC.eventually (by simp))] with s hψs hCs
    exact ((((hCs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero).hasDerivAt).scomp s ((hψs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      ).differentiableAt one_ne_zero).hasDerivAt).deriv
  have hψ2 := hasDerivAt_of_contDiffAt2 hψ; have hC2 := hasDerivAt_of_contDiffAt2 hC
  rw [((hψ2.2.smul (hC2.2.scomp u hψ2.1)).congr_of_eventuallyEq hev).deriv,
    Function.comp_apply, smul_smul, ← sq, add_comm]

private lemma deriv3_comp_at {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ u) (hC : ContDiffAt ℝ 3 C (ψ u)) :
    deriv (deriv (deriv (C ∘ ψ))) u =
      deriv (deriv (deriv ψ)) u • deriv C (ψ u) +
        (3 * deriv ψ u * deriv (deriv ψ) u) • deriv (deriv C) (ψ u) +
        (deriv ψ u) ^ 3 • deriv (deriv (deriv C)) (ψ u) := by
  have hev : deriv (deriv (C ∘ ψ)) =ᶠ[𝓝 u] fun s ↦
      deriv (deriv ψ) s • deriv C (ψ s) + (deriv ψ s) ^ 2 • deriv (deriv C) (ψ s) := by
    filter_upwards [hψ.eventually (by simp),
      hψ.continuousAt.eventually (hC.eventually (by simp))] with s hψs hCs
    exact deriv2_comp_at (hψs.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      (hCs.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have hψ3 := hasDerivAt_of_contDiffAt3 hψ; have hC3 := hasDerivAt_of_contDiffAt3 hC
  have hd_t1 : HasDerivAt (fun s ↦ deriv (deriv ψ) s • deriv C (ψ s))
      (deriv (deriv (deriv ψ)) u • deriv C (ψ u) +
        deriv (deriv ψ) u • (deriv ψ u • deriv (deriv C) (ψ u))) u := by
    convert hψ3.2.2.fun_smul (hC3.2.1.scomp u hψ3.1) using 1
    · rfl
    · rw [Function.comp_apply, add_comm]
  have hd_sq : HasDerivAt (fun s ↦ (deriv ψ s) ^ 2) (2 * deriv ψ u * deriv (deriv ψ) u) u :=
    (hψ3.2.1.pow 2).congr_deriv (by simp [pow_one])
  have hd_t2 : HasDerivAt (fun s ↦ (deriv ψ s) ^ 2 • deriv (deriv C) (ψ s))
      ((2 * deriv ψ u * deriv (deriv ψ) u) • deriv (deriv C) (ψ u) +
        (deriv ψ u) ^ 2 • (deriv ψ u • deriv (deriv (deriv C)) (ψ u))) u := by
    convert hd_sq.fun_smul (hC3.2.2.scomp u hψ3.1) using 1
    · rfl
    · rw [Function.comp_apply, add_comm]
  rw [((hd_t1.fun_add hd_t2).congr_of_eventuallyEq hev).deriv]
  simp only [smul_smul, add_assoc]
  rw [← add_assoc ((_ * _) • deriv (deriv C) (ψ u)), ← add_smul,
    show deriv (deriv ψ) u * deriv ψ u + 2 * deriv ψ u * deriv (deriv ψ) u =
      3 * deriv ψ u * deriv (deriv ψ) u by ring,
    show (deriv ψ u) ^ 2 * deriv ψ u = (deriv ψ u) ^ 3 by ring]

private lemma eq_of_hasDerivAt_zero_univ {f : ℝ → V} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t : ℝ) :
    f t = f 0 :=
  convex_univ.is_const_of_fderivWithin_eq_zero
    (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ by rw [fderivWithin_univ]; ext; simp [(hf s).deriv]) (mem_univ t) (mem_univ 0)

end PrivateCalculusHelpers

section CentroEquiaffineInvariants

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *centro-equiaffine speed* $[C, C_p] := \omega(C(p), C'(p))$ at parameter $p$. -/
noncomputable def centroEquiaffineSpeed (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : ℝ :=
  ω ![C p, deriv C p]

lemma centroEquiaffineSpeed_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) :
    centroEquiaffineSpeed ω C = fun p ↦ ω ![C p, deriv C p] := by rfl

@[grind =] lemma centroEquiaffineSpeed_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    centroEquiaffineSpeed ω C p = ω ![C p, deriv C p] := by rfl

@[simp] lemma centroEquiaffineSpeed_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (p : ℝ) :
    centroEquiaffineSpeed ω (fun _ ↦ c) p = 0 := by
  rw [centroEquiaffineSpeed_apply, deriv_const]; simpa using alt_smul_right ω 0 c c

/-- A curve $C$ is *star-shaped* at $p$ with respect to $\omega$ if $C$ is $C^2$ at $p$ and
$\omega(C(p), C'(p)) \neq 0$. -/
def IsStarShapedAt (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : Prop :=
  ContDiffAt ℝ 2 C p ∧ centroEquiaffineSpeed ω C p ≠ 0

lemma isStarShapedAt_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    IsStarShapedAt ω C p = (ContDiffAt ℝ 2 C p ∧ centroEquiaffineSpeed ω C p ≠ 0) := by rfl

@[simp, grind =] lemma isStarShapedAt_iff {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ} :
    IsStarShapedAt ω C p ↔ ContDiffAt ℝ 2 C p ∧ centroEquiaffineSpeed ω C p ≠ 0 := by rfl

lemma IsStarShapedAt.contDiffAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ}
    (h : IsStarShapedAt ω C p) : ContDiffAt ℝ 2 C p := h.1

lemma IsStarShapedAt.centroEquiaffineSpeed_ne_zero {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ}
    (h : IsStarShapedAt ω C p) : centroEquiaffineSpeed ω C p ≠ 0 := h.2

/-- A curve $C$ is *regular centro-affine* at $p$ if $C$ is $C^3$ at $p$ with
$\omega(C(p), C'(p)) \neq 0$ and $\omega(C'(p), C''(p)) \neq 0$. -/
def IsRegularCentroaffineAt (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : Prop :=
  ContDiffAt ℝ 3 C p ∧ centroEquiaffineSpeed ω C p ≠ 0 ∧ affineWronskian ω C p ≠ 0

lemma isRegularCentroaffineAt_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    IsRegularCentroaffineAt ω C p =
      (ContDiffAt ℝ 3 C p ∧ centroEquiaffineSpeed ω C p ≠ 0 ∧ affineWronskian ω C p ≠ 0) := by
  rfl

@[simp, grind =] lemma isRegularCentroaffineAt_iff {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ} :
    IsRegularCentroaffineAt ω C p ↔
      ContDiffAt ℝ 3 C p ∧ centroEquiaffineSpeed ω C p ≠ 0 ∧ affineWronskian ω C p ≠ 0 := by rfl

lemma IsRegularCentroaffineAt.contDiffAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ}
    (h : IsRegularCentroaffineAt ω C p) : ContDiffAt ℝ 3 C p := h.1

lemma IsRegularCentroaffineAt.centroEquiaffineSpeed_ne_zero {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {p : ℝ} (h : IsRegularCentroaffineAt ω C p) : centroEquiaffineSpeed ω C p ≠ 0 := h.2.1

lemma IsRegularCentroaffineAt.affineWronskian_ne_zero {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {p : ℝ} (h : IsRegularCentroaffineAt ω C p) : affineWronskian ω C p ≠ 0 := h.2.2

lemma IsRegularCentroaffineAt.isStarShapedAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ}
    (h : IsRegularCentroaffineAt ω C p) : IsStarShapedAt ω C p := ⟨h.1.of_le (by norm_num), h.2.1⟩

lemma IsRegularCentroaffineAt.isNonInflectionalAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {p : ℝ}
    (h : IsRegularCentroaffineAt ω C p) : IsNonInflectionalAt ω C p :=
  isNonInflectionalAt_iff.mpr ⟨h.1.of_le (by norm_num), h.2.2⟩

/-- A curve $C$ is *parametrized by centro-equiaffine arc length* on $s \subseteq \mathbb{R}$ if
$C$ is $C^2$ and $\omega(C(\sigma), C'(\sigma)) = 1$ at every $\sigma \in s$. -/
def IsCentroEquiaffineArcLengthOn (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (s : Set ℝ) : Prop :=
  ∀ σ ∈ s, ContDiffAt ℝ 2 C σ ∧ centroEquiaffineSpeed ω C σ = 1

lemma isCentroEquiaffineArcLengthOn_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (s : Set ℝ) :
    IsCentroEquiaffineArcLengthOn ω C s =
      (∀ σ ∈ s, ContDiffAt ℝ 2 C σ ∧ centroEquiaffineSpeed ω C σ = 1) := by rfl

@[simp, grind =] lemma isCentroEquiaffineArcLengthOn_iff {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} : IsCentroEquiaffineArcLengthOn ω C s ↔
      ∀ σ ∈ s, ContDiffAt ℝ 2 C σ ∧ centroEquiaffineSpeed ω C σ = 1 := by rfl

lemma IsCentroEquiaffineArcLengthOn.contDiffAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {s : Set ℝ}
    (h : IsCentroEquiaffineArcLengthOn ω C s) {σ : ℝ} (hσ : σ ∈ s) : ContDiffAt ℝ 2 C σ :=
  (h σ hσ).1

lemma IsCentroEquiaffineArcLengthOn.centroEquiaffineSpeed_eq_one {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {C : ℝ → V} {s : Set ℝ} (h : IsCentroEquiaffineArcLengthOn ω C s) {σ : ℝ} (hσ : σ ∈ s) :
    centroEquiaffineSpeed ω C σ = 1 := (h σ hσ).2

lemma IsCentroEquiaffineArcLengthOn.mono {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {s s' : Set ℝ}
    (h : IsCentroEquiaffineArcLengthOn ω C s) (hss' : s' ⊆ s) :
    IsCentroEquiaffineArcLengthOn ω C s' := fun σ hσ ↦ h σ (hss' hσ)

lemma IsCentroEquiaffineArcLengthOn.isStarShapedAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} (h : IsCentroEquiaffineArcLengthOn ω C s) {σ : ℝ} (hσ : σ ∈ s) :
    IsStarShapedAt ω C σ := ⟨(h σ hσ).1, by rw [(h σ hσ).2]; exact one_ne_zero⟩

/-- The *centro-equiaffine curvature* $\mu(\sigma) := W_\omega(C)(\sigma) =
\omega(C'(\sigma), C''(\sigma))$. -/
noncomputable def centroEquiaffineCurvature (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (σ : ℝ) : ℝ :=
  affineWronskian ω C σ

lemma centroEquiaffineCurvature_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) :
    centroEquiaffineCurvature ω C = affineWronskian ω C := by rfl

@[grind =] lemma centroEquiaffineCurvature_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (σ : ℝ) :
    centroEquiaffineCurvature ω C σ = affineWronskian ω C σ := by rfl

@[simp] lemma centroEquiaffineCurvature_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (σ : ℝ) :
    centroEquiaffineCurvature ω (fun _ ↦ c) σ = 0 := by
  rw [centroEquiaffineCurvature_apply, affineWronskian_const]

/-- The *centro-equiaffine swept area* $A_\omega(C; a, b) := \frac{1}{2} \int_a^b
\omega(C(p), C'(p))\,\mathrm{d}p$. -/
noncomputable def centroEquiaffineArea (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p in a..b, centroEquiaffineSpeed ω C p

lemma centroEquiaffineArea_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (a b : ℝ) :
    centroEquiaffineArea ω C a b =
      (1 / 2 : ℝ) * ∫ p in a..b, centroEquiaffineSpeed ω C p := by rfl

/-- **Reparametrization law for centro-equiaffine speed**:
$[C \circ \psi, (C \circ \psi)'](u) = \psi'(u)\,[C, C'](\psi(u))$. -/
theorem centroEquiaffineSpeed_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : DifferentiableAt ℝ ψ u) (hC : DifferentiableAt ℝ C (ψ u)) :
    centroEquiaffineSpeed ω (C ∘ ψ) u = deriv ψ u * centroEquiaffineSpeed ω C (ψ u) := by
  rw [centroEquiaffineSpeed_apply, Function.comp_apply,
    (hC.hasDerivAt.scomp u hψ.hasDerivAt).deriv, alt_smul_right, centroEquiaffineSpeed_apply]

/-- **General linear covariance of centro-equiaffine speed** in dimension $2$:
$[A \circ C, (A \circ C)'](p) = (\det A)\,[C, C'](p)$. -/
theorem centroEquiaffineSpeed_linearMap_comp (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (A : V →ₗ[ℝ] V) {C : ℝ → V} {p : ℝ}
    (hC : DifferentiableAt ℝ C p) :
    centroEquiaffineSpeed ω (A ∘ C) p = LinearMap.det A * centroEquiaffineSpeed ω C p := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hL : A.toAffineMap.linear = A := rfl
  rw [centroEquiaffineSpeed_apply, Function.comp_apply,
    show (A ∘ C) = (A.toAffineMap ∘ C) from rfl, deriv_affineMap_comp A.toAffineMap hC, hL,
    alternatingTwoForm_comp_linearMap hV ω A (C p) (deriv C p), centroEquiaffineSpeed_apply]

/-- **Unimodular ($\mathrm{SL}(2, \mathbb{R})$) invariance of centro-equiaffine speed** in
dimension $2$. -/
theorem centroEquiaffineSpeed_linearMap_comp_of_det_eq_one (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ₗ[ℝ] V} (hdet : LinearMap.det A = 1) {C : ℝ → V} {p : ℝ}
    (hC : DifferentiableAt ℝ C p) :
    centroEquiaffineSpeed ω (A ∘ C) p = centroEquiaffineSpeed ω C p := by
  rw [centroEquiaffineSpeed_linearMap_comp hV ω A hC, hdet, one_mul]

/-- Derivative of the centro-equiaffine speed along a $C^2$ curve in finite dimension:
$([C, C'])'(p) = \omega(C(p), C''(p))$. -/
theorem hasDerivAt_centroEquiaffineSpeed [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 2 C p) :
    HasDerivAt (centroEquiaffineSpeed ω C) (ω ![C p, deriv (deriv C) p]) p := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_of_contDiffAt2 hC
  have hB := (alternatingTwoFormToCLM ω).hasDerivAt_of_bilinear (fun _ ↦ hd0) (fun _ ↦ hd1)
  simp only [alternatingTwoFormToCLM_apply, alt_self, add_zero] at hB
  rw [centroEquiaffineSpeed_def]; exact hB

/-- Along a $C^2$ curve in finite dimension with $[C, C'] = 1$ near $\sigma$,
$\omega(C(\sigma), C''(\sigma)) = 0$. -/
theorem alternating_self_deriv_deriv_eq_zero [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {C : ℝ → V} {σ : ℝ} (hC : ContDiffAt ℝ 2 C σ)
    (hS : ∀ᶠ s in 𝓝 σ, centroEquiaffineSpeed ω C s = 1) :
    ω ![C σ, deriv (deriv C) σ] = 0 :=
  (hasDerivAt_centroEquiaffineSpeed ω hC).unique
    ((hasDerivAt_const σ (1 : ℝ)).congr_of_eventuallyEq hS)

/-- **Centro-equiaffine Frenet equation** in dimension $2$: along a $C^2$ curve with $[C, C'] = 1$
near $\sigma$, $\mu(\sigma)\,C(\sigma) + C''(\sigma) = 0$. -/
theorem deriv_deriv_add_centroEquiaffineCurvature_smul_eq_zero (hV : Module.finrank ℝ V = 2)
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {σ : ℝ} (hC : ContDiffAt ℝ 2 C σ)
    (hS : ∀ᶠ s in 𝓝 σ, centroEquiaffineSpeed ω C s = 1) :
    centroEquiaffineCurvature ω C σ • C σ + deriv (deriv C) σ = 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hSt : ω ![C σ, deriv C σ] = 1 := by
    simpa only [centroEquiaffineSpeed_apply] using hS.self_of_nhds
  have hexp := cramer_frame_expansion hV hSt (deriv (deriv C) σ)
  rw [alternating_self_deriv_deriv_eq_zero hC hS, zero_smul, add_zero, alt_swap, neg_smul,
    ← affineWronskian_apply, ← centroEquiaffineCurvature_apply] at hexp
  rw [hexp, add_neg_cancel]

/-- Along a curve parametrized by centro-equiaffine arc length on `uIcc a b`, the swept area
equals $\frac{1}{2}(b - a)$. -/
theorem centroEquiaffineArea_eq_half_sub_of_isCentroEquiaffineArcLengthOn
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {a b : ℝ}
    (hC : IsCentroEquiaffineArcLengthOn ω C (uIcc a b)) :
    centroEquiaffineArea ω C a b = (1 / 2 : ℝ) * (b - a) := by
  rw [centroEquiaffineArea_def,
    intervalIntegral.integral_congr fun p hp ↦ hC.centroEquiaffineSpeed_eq_one hp]
  simp

end CentroEquiaffineInvariants

section CentroaffineInvariants

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *centro-affine ratio* $W_\omega(C)(p) / [C, C'](p)$. -/
noncomputable def centroaffineRatio (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : ℝ :=
  affineWronskian ω C p / centroEquiaffineSpeed ω C p

lemma centroaffineRatio_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) :
    centroaffineRatio ω C = fun p ↦ affineWronskian ω C p / centroEquiaffineSpeed ω C p := by rfl

@[grind =] lemma centroaffineRatio_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    centroaffineRatio ω C p = affineWronskian ω C p / centroEquiaffineSpeed ω C p := by rfl

@[simp] lemma centroaffineRatio_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (p : ℝ) :
    centroaffineRatio ω (fun _ ↦ c) p = 0 := by
  rw [centroaffineRatio_apply, affineWronskian_const, zero_div]

/-- The *centro-affine curvature sign* $\varepsilon(p) := \mathrm{sign}(W_\omega(C)(p) /
[C, C'](p))$. -/
noncomputable def centroaffineSign (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : ℝ :=
  Real.sign (centroaffineRatio ω C p)

lemma centroaffineSign_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) :
    centroaffineSign ω C = fun p ↦ Real.sign (centroaffineRatio ω C p) := by rfl

@[grind =] lemma centroaffineSign_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    centroaffineSign ω C p = Real.sign (centroaffineRatio ω C p) := by rfl

@[simp] lemma centroaffineSign_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (p : ℝ) :
    centroaffineSign ω (fun _ ↦ c) p = 0 := by
  rw [centroaffineSign_apply, centroaffineRatio_const, Real.sign_zero]

/-- The *centro-affine speed* $v_\omega(C)(p) := \sqrt{\lvert W_\omega(C)(p) /
[C, C'](p) \rvert}$. -/
noncomputable def centroaffineSpeed (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : ℝ :=
  Real.sqrt |centroaffineRatio ω C p|

lemma centroaffineSpeed_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) :
    centroaffineSpeed ω C = fun p ↦ Real.sqrt |centroaffineRatio ω C p| := by rfl

@[grind =] lemma centroaffineSpeed_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    centroaffineSpeed ω C p = Real.sqrt |centroaffineRatio ω C p| := by rfl

lemma centroaffineSpeed_nonneg (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    0 ≤ centroaffineSpeed ω C p := Real.sqrt_nonneg _

@[simp] lemma centroaffineSpeed_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (p : ℝ) :
    centroaffineSpeed ω (fun _ ↦ c) p = 0 := by
  rw [centroaffineSpeed_apply, centroaffineRatio_const, abs_zero, Real.sqrt_zero]

/-- At any regular centro-affine point, the centro-affine speed is strictly positive. -/
theorem IsRegularCentroaffineAt.centroaffineSpeed_pos {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {p : ℝ} (h : IsRegularCentroaffineAt ω C p) : 0 < centroaffineSpeed ω C p := by
  rw [centroaffineSpeed_apply]; exact Real.sqrt_pos.mpr (abs_pos.mpr (div_ne_zero h.2.2 h.2.1))

/-- The *centro-affine arc length* $\int_a^b v_\omega(C)(p)\,\mathrm{d}p$. -/
noncomputable def centroaffineArcLength (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ p in a..b, centroaffineSpeed ω C p

lemma centroaffineArcLength_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (a b : ℝ) :
    centroaffineArcLength ω C a b = ∫ p in a..b, centroaffineSpeed ω C p := by rfl

lemma centroaffineArcLength_nonneg (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ centroaffineArcLength ω C a b :=
  intervalIntegral.integral_nonneg hab fun p _ ↦ centroaffineSpeed_nonneg ω C p

private lemma continuousAt_centroaffineSpeed [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {C : ℝ → V} {p : ℝ} (hC : IsStarShapedAt ω C p) : ContinuousAt (centroaffineSpeed ω C) p :=
  (((continuousAt_affineWronskian_local ω hC.1).div
    (hasDerivAt_centroEquiaffineSpeed ω hC.1).continuousAt hC.2).abs).sqrt

/-- A curve $C$ is *parametrized by centro-affine arc length* on $s \subseteq \mathbb{R}$ if $C$
is $C^3$, $[C, C'] \neq 0$, and $\lvert W_\omega(C) / [C, C'] \rvert = 1$ at every point of $s$.
-/
def IsCentroaffineArcLengthOn (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (s : Set ℝ) : Prop :=
  ∀ ξ ∈ s, ContDiffAt ℝ 3 C ξ ∧ centroEquiaffineSpeed ω C ξ ≠ 0 ∧ |centroaffineRatio ω C ξ| = 1

lemma isCentroaffineArcLengthOn_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (s : Set ℝ) :
    IsCentroaffineArcLengthOn ω C s = (∀ ξ ∈ s, ContDiffAt ℝ 3 C ξ ∧
      centroEquiaffineSpeed ω C ξ ≠ 0 ∧ |centroaffineRatio ω C ξ| = 1) := by rfl

@[simp, grind =] lemma isCentroaffineArcLengthOn_iff {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} : IsCentroaffineArcLengthOn ω C s ↔ ∀ ξ ∈ s, ContDiffAt ℝ 3 C ξ ∧
      centroEquiaffineSpeed ω C ξ ≠ 0 ∧ |centroaffineRatio ω C ξ| = 1 := by rfl

lemma IsCentroaffineArcLengthOn.contDiffAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {s : Set ℝ}
    (h : IsCentroaffineArcLengthOn ω C s) {ξ : ℝ} (hξ : ξ ∈ s) : ContDiffAt ℝ 3 C ξ :=
  (h ξ hξ).1

lemma IsCentroaffineArcLengthOn.centroEquiaffineSpeed_ne_zero {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {C : ℝ → V} {s : Set ℝ} (h : IsCentroaffineArcLengthOn ω C s) {ξ : ℝ} (hξ : ξ ∈ s) :
    centroEquiaffineSpeed ω C ξ ≠ 0 := (h ξ hξ).2.1

lemma IsCentroaffineArcLengthOn.abs_centroaffineRatio_eq_one {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {C : ℝ → V} {s : Set ℝ} (h : IsCentroaffineArcLengthOn ω C s) {ξ : ℝ} (hξ : ξ ∈ s) :
    |centroaffineRatio ω C ξ| = 1 := (h ξ hξ).2.2

lemma IsCentroaffineArcLengthOn.centroaffineSpeed_eq_one {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} (h : IsCentroaffineArcLengthOn ω C s) {ξ : ℝ} (hξ : ξ ∈ s) :
    centroaffineSpeed ω C ξ = 1 := by
  rw [centroaffineSpeed_apply, h.abs_centroaffineRatio_eq_one hξ, Real.sqrt_one]

lemma IsCentroaffineArcLengthOn.affineWronskian_ne_zero {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} (h : IsCentroaffineArcLengthOn ω C s) {ξ : ℝ} (hξ : ξ ∈ s) :
    affineWronskian ω C ξ ≠ 0 := by
  have h1 := h.abs_centroaffineRatio_eq_one hξ
  intro hW; rw [centroaffineRatio_apply, hW, zero_div, abs_zero] at h1; exact zero_ne_one h1

lemma IsCentroaffineArcLengthOn.isRegularCentroaffineAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} (h : IsCentroaffineArcLengthOn ω C s) {ξ : ℝ} (hξ : ξ ∈ s) :
    IsRegularCentroaffineAt ω C ξ :=
  ⟨h.contDiffAt hξ, h.centroEquiaffineSpeed_ne_zero hξ, h.affineWronskian_ne_zero hξ⟩

lemma IsCentroaffineArcLengthOn.mono {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {s s' : Set ℝ}
    (h : IsCentroaffineArcLengthOn ω C s) (hss' : s' ⊆ s) : IsCentroaffineArcLengthOn ω C s' :=
  fun ξ hξ ↦ h ξ (hss' hξ)

/-- Along a centro-affine arc-length parametrization on `uIcc a b`, the centro-affine arc length
equals `b - a`. -/
theorem IsCentroaffineArcLengthOn.centroaffineArcLength_eq_sub {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {C : ℝ → V} {a b : ℝ} (h : IsCentroaffineArcLengthOn ω C (uIcc a b)) :
    centroaffineArcLength ω C a b = b - a := by
  rw [centroaffineArcLength_def,
    intervalIntegral.integral_congr fun ξ hξ ↦ h.centroaffineSpeed_eq_one hξ]
  simp

/-- The *centro-affine curvature*
$\varphi(p) := v_\omega(C)(p)^{-1}\left(\frac{3}{2}\frac{\omega(C(p), C''(p))}{[C, C'](p)}
- \frac{1}{2}\frac{\omega(C'(p), C'''(p))}{W_\omega(C)(p)}\right)$. -/
noncomputable def centroaffineCurvature (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) : ℝ :=
  (centroaffineSpeed ω C p)⁻¹ *
    ((3 / 2 : ℝ) * (ω ![C p, deriv (deriv C) p] / centroEquiaffineSpeed ω C p) -
      (1 / 2 : ℝ) * (ω ![deriv C p, deriv (deriv (deriv C)) p] / affineWronskian ω C p))

lemma centroaffineCurvature_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) :
    centroaffineCurvature ω C = fun p ↦ (centroaffineSpeed ω C p)⁻¹ *
      ((3 / 2 : ℝ) * (ω ![C p, deriv (deriv C) p] / centroEquiaffineSpeed ω C p) -
        (1 / 2 : ℝ) * (ω ![deriv C p, deriv (deriv (deriv C)) p] / affineWronskian ω C p)) := by
  rfl

@[grind =] lemma centroaffineCurvature_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (C : ℝ → V) (p : ℝ) :
    centroaffineCurvature ω C p = (centroaffineSpeed ω C p)⁻¹ *
      ((3 / 2 : ℝ) * (ω ![C p, deriv (deriv C) p] / centroEquiaffineSpeed ω C p) -
        (1 / 2 : ℝ) * (ω ![deriv C p, deriv (deriv (deriv C)) p] / affineWronskian ω C p)) := by
  rfl

@[simp] lemma centroaffineCurvature_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (p : ℝ) :
    centroaffineCurvature ω (fun _ ↦ c) p = 0 := by
  rw [centroaffineCurvature_apply, centroaffineSpeed_const, inv_zero, zero_mul]

/-- **Centro-affine arc-length curvature formula**: when $C$ is $C^3$ at $\xi$,
$[C, C'](\xi) \neq 0$, and $\lvert W_\omega(C) / [C, C'] \rvert = 1$ near $\xi$,
$\varphi(\xi) = \omega(C''(\xi), C(\xi)) / \omega(C'(\xi), C(\xi))$. -/
theorem centroaffineCurvature_of_abs_centroaffineRatio_eq_one [FiniteDimensional ℝ V]
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {ξ : ℝ} (hC : ContDiffAt ℝ 3 C ξ)
    (hS : centroEquiaffineSpeed ω C ξ ≠ 0) (hR : ∀ᶠ s in 𝓝 ξ, |centroaffineRatio ω C s| = 1) :
    centroaffineCurvature ω C ξ = ω ![deriv (deriv C) ξ, C ξ] / ω ![deriv C ξ, C ξ] := by
  have hC2 : ContDiffAt ℝ 2 C ξ := hC.of_le (by norm_num)
  have hS_cont := (hasDerivAt_centroEquiaffineSpeed ω hC2).continuousAt
  have hR_cont := (continuousAt_affineWronskian_local ω hC2).div hS_cont hS
  let ε : ℝ := centroaffineRatio ω C ξ
  have hε_abs : |ε| = 1 := hR.self_of_nhds
  have hε : ε ≠ 0 := by intro h0; rw [h0, abs_zero] at hε_abs; exact zero_ne_one hε_abs
  have hR_ev : ∀ᶠ s in 𝓝 ξ, centroaffineRatio ω C s = ε := by
    filter_upwards [hR, (hR_cont.tendsto.eventually (Metric.ball_mem_nhds ε zero_lt_one)).mono
      fun s hs ↦ by simpa [Real.dist_eq] using hs] with s hs hdist
    rcases (abs_eq zero_le_one).mp hs with hs1 | hs1 <;>
      rcases (abs_eq zero_le_one).mp hε_abs with hε1 | hε1
    · rw [hs1, hε1]
    · rw [← centroaffineRatio_apply, hs1, hε1] at hdist; norm_num at hdist
    · rw [← centroaffineRatio_apply, hs1, hε1] at hdist; norm_num at hdist
    · rw [hs1, hε1]
  have hW_ev : ∀ᶠ s in 𝓝 ξ, affineWronskian ω C s = ε * centroEquiaffineSpeed ω C s := by
    filter_upwards [hR_ev, hS_cont.eventually_ne hS] with s hs hSs; exact (div_eq_iff hSs).mp hs
  have hder_eq : ω ![deriv C ξ, deriv (deriv (deriv C)) ξ] = ε * ω ![C ξ, deriv (deriv C) ξ] :=
    (hasDerivAt_affineWronskian_local ω hC).unique
      (((hasDerivAt_centroEquiaffineSpeed ω hC2).const_mul ε).congr_of_eventuallyEq hW_ev)
  rw [centroaffineCurvature_apply, centroaffineSpeed_apply, hε_abs, Real.sqrt_one, inv_one,
    one_mul, hder_eq, hW_ev.self_of_nhds, mul_div_mul_left _ _ hε, centroEquiaffineSpeed_apply,
    alt_swap ω (C ξ) (deriv (deriv C) ξ), alt_swap ω (C ξ) (deriv C ξ), neg_div_neg_eq]
  ring

/-- On a neighborhood `s ∈ 𝓝 ξ` along which `C` is parametrized by centro-affine arc length,
`centroaffineCurvature ω C ξ = ω ![deriv (deriv C) ξ, C ξ] / ω ![deriv C ξ, C ξ]`. -/
theorem IsCentroaffineArcLengthOn.centroaffineCurvature_eq [FiniteDimensional ℝ V]
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {s : Set ℝ} (h : IsCentroaffineArcLengthOn ω C s)
    {ξ : ℝ} (hs : s ∈ 𝓝 ξ) :
    centroaffineCurvature ω C ξ = ω ![deriv (deriv C) ξ, C ξ] / ω ![deriv C ξ, C ξ] :=
  centroaffineCurvature_of_abs_centroaffineRatio_eq_one (h.contDiffAt (mem_of_mem_nhds hs))
    (h.centroEquiaffineSpeed_ne_zero (mem_of_mem_nhds hs))
    (Filter.eventually_of_mem hs fun _ hr ↦ h.abs_centroaffineRatio_eq_one hr)

/-- **Reparametrization scaling of the centro-affine ratio**:
`centroaffineRatio ω (C ∘ ψ) u = (deriv ψ u) ^ 2 * centroaffineRatio ω C (ψ u)`. -/
theorem centroaffineRatio_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ u) (hC : ContDiffAt ℝ 2 C (ψ u)) :
    centroaffineRatio ω (C ∘ ψ) u = (deriv ψ u) ^ 2 * centroaffineRatio ω C (ψ u) := by
  rw [centroaffineRatio_apply, centroaffineRatio_apply, affineWronskian_comp ω hψ hC,
    centroEquiaffineSpeed_comp ω
      ((hψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
      ((hC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)]
  by_cases hψ' : deriv ψ u = 0
  · simp [hψ']
  · by_cases hS : centroEquiaffineSpeed ω C (ψ u) = 0 <;> simp_all [field]

/-- **Reparametrization invariance of the centro-affine sign** when `deriv ψ u ≠ 0`. -/
theorem centroaffineSign_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ u) (hC : ContDiffAt ℝ 2 C (ψ u)) (hψ' : deriv ψ u ≠ 0) :
    centroaffineSign ω (C ∘ ψ) u = centroaffineSign ω C (ψ u) := by
  rw [centroaffineSign_apply, centroaffineSign_apply, centroaffineRatio_comp ω hψ hC]
  exact sign_mul_pos_eq (sq_pos_of_ne_zero hψ')

/-- **Reparametrization scaling of centro-affine speed**:
$v_\omega(C \circ \psi)(u) = \lvert \psi'(u) \rvert\,v_\omega(C)(\psi(u))$. -/
theorem centroaffineSpeed_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ u) (hC : ContDiffAt ℝ 2 C (ψ u)) :
    centroaffineSpeed ω (C ∘ ψ) u = |deriv ψ u| * centroaffineSpeed ω C (ψ u) := by
  rw [centroaffineSpeed_apply, centroaffineSpeed_apply, centroaffineRatio_comp ω hψ hC, abs_mul,
    abs_pow, Real.sqrt_mul (pow_nonneg (abs_nonneg _) 2), Real.sqrt_sq (abs_nonneg _)]

/-- **Reparametrization invariance of centro-affine arc length** for monotone $C^2$ maps. -/
theorem centroaffineArcLength_comp [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {C : ℝ → V} {ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hψ : ∀ u ∈ Icc a b, ContDiffAt ℝ 2 ψ u) (hψ' : ∀ u ∈ Icc a b, 0 ≤ deriv ψ u)
    (hC : ∀ s ∈ ψ '' Icc a b, IsStarShapedAt ω C s) :
    centroaffineArcLength ω (C ∘ ψ) a b = centroaffineArcLength ω C (ψ a) (ψ b) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (fun u hu' ↦ (((hψ u (hu ▸ hu')).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero).hasDerivAt)
    (by rw [hu]; exact fun u hu' ↦
      ((hψ u hu').derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
    (by rw [hu]; exact fun s hs ↦ (continuousAt_centroaffineSpeed ω (hC s hs)).continuousWithinAt)
  rw [centroaffineArcLength_def, centroaffineArcLength_def, ← hsub]
  refine intervalIntegral.integral_congr fun u hu' ↦ ?_
  rw [hu] at hu'
  rw [centroaffineSpeed_comp ω (hψ u hu') (hC (ψ u) ⟨u, hu', rfl⟩).1,
    abs_of_nonneg (hψ' u hu'), Function.comp_apply, mul_comm]

/-- **Reparametrization invariance of centro-affine curvature** under orientation-preserving $C^3$
reparametrizations (`0 < deriv ψ u`). -/
theorem centroaffineCurvature_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {C : ℝ → V} {ψ : ℝ → ℝ} {u : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ u) (hψ' : 0 < deriv ψ u) (hC : ContDiffAt ℝ 3 C (ψ u)) :
    centroaffineCurvature ω (C ∘ ψ) u = centroaffineCurvature ω C (ψ u) := by
  have hψ2 := hψ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hC2 := hC.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hψ1 := (hψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
  have hC1 := (hC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
  have hspd : centroaffineSpeed ω (C ∘ ψ) u = deriv ψ u * centroaffineSpeed ω C (ψ u) := by
    rw [centroaffineSpeed_comp ω hψ2 hC2, abs_of_pos hψ']
  by_cases h0 : centroEquiaffineSpeed ω C (ψ u) = 0 ∨ affineWronskian ω C (ψ u) = 0
  · have hsp0 : centroaffineSpeed ω C (ψ u) = 0 := by
      rcases h0 with hS | hW <;> simp [centroaffineSpeed_apply, centroaffineRatio_apply, *]
    rw [centroaffineCurvature_apply, centroaffineCurvature_apply, hspd, hsp0, mul_zero, inv_zero,
      zero_mul, zero_mul]
  · push Not at h0
    have h02 : ω ![C (ψ u), deriv (deriv (C ∘ ψ)) u] =
        deriv (deriv ψ) u * centroEquiaffineSpeed ω C (ψ u) +
          (deriv ψ u) ^ 2 * ω ![C (ψ u), deriv (deriv C) (ψ u)] := by
      rw [deriv2_comp_at hψ2 hC2, alt_add_right, alt_smul_right, alt_smul_right,
        centroEquiaffineSpeed_apply]
    have h13 : ω ![deriv (C ∘ ψ) u, deriv (deriv (deriv (C ∘ ψ))) u] =
        (3 * (deriv ψ u) ^ 2 * deriv (deriv ψ) u) * affineWronskian ω C (ψ u) +
          (deriv ψ u) ^ 4 * ω ![deriv C (ψ u), deriv (deriv (deriv C)) (ψ u)] := by
      rw [(hC1.hasDerivAt.scomp u hψ1.hasDerivAt).deriv, deriv3_comp_at hψ hC, alt_smul_left,
        alt_add_right, alt_add_right, alt_smul_right, alt_smul_right, alt_smul_right, alt_self,
        affineWronskian_apply]
      ring
    rw [centroaffineCurvature_apply, centroaffineCurvature_apply, hspd, Function.comp_apply,
      h02, h13, centroEquiaffineSpeed_comp ω hψ1 hC1, affineWronskian_comp ω hψ2 hC2]
    have hψne := hψ'.ne'; have hS := h0.1; have hW := h0.2; field_simp; ring

/-- **Full $\mathrm{GL}(2, \mathbb{R})$ invariance of the centro-affine ratio** in dimension $2$. -/
theorem centroaffineRatio_linearMap_comp (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 2 C p) :
    centroaffineRatio ω (A ∘ C) p = centroaffineRatio ω C p := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hL : A.toAffineMap.linear = A := rfl
  rw [centroaffineRatio_apply, centroaffineRatio_apply,
    show (A ∘ C) = (A.toAffineMap ∘ C) from rfl,
    affineWronskian_affineMap_comp hV ω A.toAffineMap hC, hL,
    show (A.toAffineMap ∘ C) = (A ∘ C) from rfl, centroEquiaffineSpeed_linearMap_comp hV ω A
      ((hC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)]
  exact mul_div_mul_left _ _ hA

/-- **Full $\mathrm{GL}(2, \mathbb{R})$ invariance of the centro-affine sign** in dimension $2$. -/
theorem centroaffineSign_linearMap_comp (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 2 C p) :
    centroaffineSign ω (A ∘ C) p = centroaffineSign ω C p := by
  rw [centroaffineSign_apply, centroaffineSign_apply, centroaffineRatio_linearMap_comp hV ω hA hC]

/-- **Full $\mathrm{GL}(2, \mathbb{R})$ invariance of centro-affine speed** in dimension $2$. -/
theorem centroaffineSpeed_linearMap_comp (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 2 C p) :
    centroaffineSpeed ω (A ∘ C) p = centroaffineSpeed ω C p := by
  rw [centroaffineSpeed_apply, centroaffineSpeed_apply, centroaffineRatio_linearMap_comp hV ω hA hC]

/-- **Full $\mathrm{GL}(2, \mathbb{R})$ invariance of centro-affine arc length** in dimension
$2$. -/
theorem centroaffineArcLength_linearMap_comp (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) {C : ℝ → V} {a b : ℝ}
    (hC : ∀ p ∈ uIcc a b, ContDiffAt ℝ 2 C p) :
    centroaffineArcLength ω (A ∘ C) a b = centroaffineArcLength ω C a b := by
  rw [centroaffineArcLength_def, centroaffineArcLength_def]
  exact intervalIntegral.integral_congr fun p hp ↦
    centroaffineSpeed_linearMap_comp hV ω hA (hC p hp)

/-- **Full $\mathrm{GL}(2, \mathbb{R})$ invariance of centro-affine curvature** in dimension $2$.
-/
theorem centroaffineCurvature_linearMap_comp (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) {C : ℝ → V} {p : ℝ}
    (hC : ContDiffAt ℝ 3 C p) :
    centroaffineCurvature ω (A ∘ C) p = centroaffineCurvature ω C p := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hC2 := hC.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hC1 := (hC.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
  have hL : A.toAffineMap.linear = A := rfl
  rw [centroaffineCurvature_apply, centroaffineCurvature_apply,
    centroaffineSpeed_linearMap_comp hV ω hA hC2, Function.comp_apply,
    show (A ∘ C) = (A.toAffineMap ∘ C) from rfl, deriv_affineMap_comp A.toAffineMap hC1,
    deriv_deriv_affineMap_comp A.toAffineMap hC2, hL,
    show (A.toAffineMap ∘ C) = (A ∘ C) from rfl, deriv3_linearMap_comp A hC,
    alternatingTwoForm_comp_linearMap hV ω A, alternatingTwoForm_comp_linearMap hV ω A,
    centroEquiaffineSpeed_linearMap_comp hV ω A hC1,
    show (A ∘ C) = (A.toAffineMap ∘ C) from rfl,
    affineWronskian_affineMap_comp hV ω A.toAffineMap hC2, hL,
    mul_div_mul_left _ _ hA, mul_div_mul_left _ _ hA]

/-- **Full $\mathrm{GL}(2, \mathbb{R})$ preservation of centro-affine arc-length parametrization**
in dimension $2$. -/
theorem isCentroaffineArcLengthOn_linearMap_comp (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ₗ[ℝ] V} (hA : LinearMap.det A ≠ 0) {C : ℝ → V} {s : Set ℝ}
    (hC : IsCentroaffineArcLengthOn ω C s) : IsCentroaffineArcLengthOn ω (A ∘ C) s := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  intro ξ hξ; have hC3 := hC.contDiffAt hξ
  refine ⟨A.toContinuousLinearMap.contDiff.contDiffAt.comp ξ hC3, ?_, ?_⟩
  · rw [centroEquiaffineSpeed_linearMap_comp hV ω A
      ((hC3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero)]
    exact mul_ne_zero hA (hC.centroEquiaffineSpeed_ne_zero hξ)
  · rw [centroaffineRatio_linearMap_comp hV ω hA (hC3.of_le (by norm_num))]
    exact hC.abs_centroaffineRatio_eq_one hξ

/-- Along a centro-equiaffine arc-length parametrization on `s`, the centro-affine sign equals
$\mathrm{sign}(\mu(\sigma))$. -/
theorem centroaffineSign_of_isCentroEquiaffineArcLengthOn {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} (h : IsCentroEquiaffineArcLengthOn ω C s) {σ : ℝ} (hσ : σ ∈ s) :
    centroaffineSign ω C σ = Real.sign (centroEquiaffineCurvature ω C σ) := by
  rw [centroaffineSign_apply, centroaffineRatio_apply, h.centroEquiaffineSpeed_eq_one hσ, div_one,
    centroEquiaffineCurvature_apply]

/-- Along a centro-equiaffine arc-length parametrization on `s`, the centro-affine speed equals
$\sqrt{\lvert \mu(\sigma) \rvert}$. -/
theorem centroaffineSpeed_of_isCentroEquiaffineArcLengthOn {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V}
    {s : Set ℝ} (h : IsCentroEquiaffineArcLengthOn ω C s) {σ : ℝ} (hσ : σ ∈ s) :
    centroaffineSpeed ω C σ = Real.sqrt |centroEquiaffineCurvature ω C σ| := by
  rw [centroaffineSpeed_apply, centroaffineRatio_apply, h.centroEquiaffineSpeed_eq_one hσ, div_one,
    centroEquiaffineCurvature_apply]

/-- Along a $C^3$ curve in finite dimension with $[C, C'] = 1$ near $\sigma$ and
$\mu(\sigma) \neq 0$,
$\varphi(\sigma) = -\frac{\varepsilon(\sigma)}{2}\,\lvert \mu(\sigma) \rvert^{-3/2}\,\mu'(\sigma)$.
-/
theorem centroaffineCurvature_of_eventually_centroEquiaffineSpeed_eq_one [FiniteDimensional ℝ V]
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {σ : ℝ} (hC : ContDiffAt ℝ 3 C σ)
    (hS : centroEquiaffineSpeed ω C =ᶠ[𝓝 σ] 1) (hμ : centroEquiaffineCurvature ω C σ ≠ 0) :
    centroaffineCurvature ω C σ =
      -(centroaffineSign ω C σ / 2) * |centroEquiaffineCurvature ω C σ| ^ (-(3 : ℝ) / 2) *
        deriv (centroEquiaffineCurvature ω C) σ := by
  have hS_at : centroEquiaffineSpeed ω C σ = 1 := hS.self_of_nhds
  have hμ' : affineWronskian ω C σ ≠ 0 := hμ
  have hμ_pos : 0 < |centroEquiaffineCurvature ω C σ| := abs_pos.mpr hμ
  have hrpow : |centroEquiaffineCurvature ω C σ| ^ (-(3 : ℝ) / 2) =
      (|centroEquiaffineCurvature ω C σ| * Real.sqrt |centroEquiaffineCurvature ω C σ|)⁻¹ := by
    rw [show (-(3 : ℝ) / 2) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hμ_pos.le,
      Real.rpow_add hμ_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [centroaffineCurvature_apply, centroaffineSpeed_apply, centroaffineSign_apply,
    centroaffineRatio_apply, hS_at, div_one,
    alternating_self_deriv_deriv_eq_zero (hC.of_le (by norm_num)) hS, zero_div, mul_zero, zero_sub,
    show deriv (centroEquiaffineCurvature ω C) σ = ω ![deriv C σ, deriv (deriv (deriv C)) σ] from
      (by rw [centroEquiaffineCurvature_def]; exact (hasDerivAt_affineWronskian_local ω hC).deriv),
    hrpow, centroEquiaffineCurvature_apply]
  have hsqrt_ne := (Real.sqrt_pos.mpr hμ_pos).ne'
  field_simp [hμ', hsqrt_ne]; rw [← sign_mul_self (affineWronskian ω C σ)]; ring

/-- Along a centro-equiaffine arc-length parametrization on `s ∈ 𝓝 σ` with $C^3$ regularity and
nonzero $\mu(\sigma)$, $\varphi(\sigma) = -\frac{\varepsilon(\sigma)}{2}\,
\lvert \mu(\sigma) \rvert^{-3/2}\,\mu'(\sigma)$. -/
theorem centroaffineCurvature_of_isCentroEquiaffineArcLengthOn [FiniteDimensional ℝ V]
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {s : Set ℝ} (h : IsCentroEquiaffineArcLengthOn ω C s)
    {σ : ℝ} (hs : s ∈ 𝓝 σ) (hC : ContDiffAt ℝ 3 C σ)
    (hμ : centroEquiaffineCurvature ω C σ ≠ 0) :
    centroaffineCurvature ω C σ =
      -(centroaffineSign ω C σ / 2) * |centroEquiaffineCurvature ω C σ| ^ (-(3 : ℝ) / 2) *
        deriv (centroEquiaffineCurvature ω C) σ :=
  centroaffineCurvature_of_eventually_centroEquiaffineSpeed_eq_one hC
    (Filter.eventually_of_mem hs fun _ hr ↦ h.centroEquiaffineSpeed_eq_one hr) hμ

/-- **Logarithmic density derivative identity**: at any regular centro-affine point of a $C^3$
curve in finite dimension,
$\frac{\mathrm{d}}{\mathrm{d}p}\bigl(\frac{3}{2}\log\lvert [C, C'] \rvert -
\frac{1}{2}\log\lvert W_\omega(C) \rvert\bigr) = \varphi(p)\,v(p)$. -/
theorem hasDerivAt_log_centroaffineDensity [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {C : ℝ → V} {p : ℝ} (hC : ContDiffAt ℝ 3 C p) (hS : centroEquiaffineSpeed ω C p ≠ 0)
    (hW : affineWronskian ω C p ≠ 0) :
    HasDerivAt
      (fun s ↦ (3 / 2 : ℝ) * Real.log |centroEquiaffineSpeed ω C s| -
        (1 / 2 : ℝ) * Real.log |affineWronskian ω C s|)
      (centroaffineCurvature ω C p * centroaffineSpeed ω C p) p := by
  have hlog : (fun s ↦ (3 / 2 : ℝ) * Real.log |centroEquiaffineSpeed ω C s| -
      (1 / 2 : ℝ) * Real.log |affineWronskian ω C s|) =
      fun s ↦ (3 / 2 : ℝ) * Real.log (centroEquiaffineSpeed ω C s) -
        (1 / 2 : ℝ) * Real.log (affineWronskian ω C s) := by ext s; simp only [Real.log_abs]
  have hsp := (IsRegularCentroaffineAt.centroaffineSpeed_pos ⟨hC, hS, hW⟩).ne'
  rw [hlog, centroaffineCurvature_apply, mul_assoc, mul_comm _ (centroaffineSpeed ω C p),
    ← mul_assoc, inv_mul_cancel₀ hsp, one_mul]
  exact (((hasDerivAt_centroEquiaffineSpeed ω (hC.of_le (by norm_num))).log hS).const_mul _).sub
    (((hasDerivAt_affineWronskian_local ω hC).log hW).const_mul _)

/-- **Total centro-affine curvature vanishes on closed regular curves**: for any $T$-periodic
$C^3$ curve with $[C, C'] \neq 0$ and $W_\omega(C) \neq 0$ everywhere,
$\int_0^T \varphi(p)\,v(p)\,\mathrm{d}p = 0$. -/
theorem integral_centroaffineCurvature_mul_centroaffineSpeed_eq_zero [FiniteDimensional ℝ V]
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {T : ℝ} (hper : Function.Periodic C T)
    (hC : ∀ p, ContDiffAt ℝ 3 C p) (hS : ∀ p, centroEquiaffineSpeed ω C p ≠ 0)
    (hW : ∀ p, affineWronskian ω C p ≠ 0) :
    ∫ p in (0 : ℝ)..T, centroaffineCurvature ω C p * centroaffineSpeed ω C p = 0 := by
  let F : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * Real.log |centroEquiaffineSpeed ω C s| -
    (1 / 2 : ℝ) * Real.log |affineWronskian ω C s|
  have hF_per : Function.Periodic F T := fun s ↦ by
    dsimp only [F]
    rw [centroEquiaffineSpeed_apply, centroEquiaffineSpeed_apply, affineWronskian_apply,
      affineWronskian_apply, hper s, hper.deriv s, hper.deriv.deriv s]
  have hcont : Continuous fun p ↦ centroaffineCurvature ω C p * centroaffineSpeed ω C p := by
    rw [show (fun p ↦ centroaffineCurvature ω C p * centroaffineSpeed ω C p) =
        fun p ↦ (3 / 2 : ℝ) * (ω ![C p, deriv (deriv C) p] / centroEquiaffineSpeed ω C p) -
          (1 / 2 : ℝ) * (ω ![deriv C p, deriv (deriv (deriv C)) p] / affineWronskian ω C p) from
        funext fun p ↦ by
          have hsp := (IsRegularCentroaffineAt.centroaffineSpeed_pos ⟨hC p, hS p, hW p⟩).ne'
          rw [centroaffineCurvature_apply, mul_assoc, mul_comm _ (centroaffineSpeed ω C p),
            ← mul_assoc, inv_mul_cancel₀ hsp, one_mul], continuous_iff_continuousAt]
    intro p
    have hC1 := (hC p).derivWithin (m := 2) (by norm_num)
    have hC2 := hC1.derivWithin (m := 1) (by norm_num)
    have hC3 := hC2.derivWithin (m := 0) (by norm_num)
    have h02 : ContinuousAt (fun q ↦ ω ![C q, deriv (deriv C) q]) p := by
      simpa only [Function.comp_apply, alternatingTwoFormToCLM_apply] using
        ((alternatingTwoFormToCLM ω).continuous.continuousAt.comp
          (hC p).continuousAt).clm_apply hC2.continuousAt
    have h13 : ContinuousAt (fun q ↦ ω ![deriv C q, deriv (deriv (deriv C)) q]) p := by
      simpa only [Function.comp_apply, alternatingTwoFormToCLM_apply] using
        ((alternatingTwoFormToCLM ω).continuous.continuousAt.comp
          hC1.continuousAt).clm_apply hC3.continuousAt
    exact ((h02.div (hasDerivAt_centroEquiaffineSpeed ω
      ((hC p).of_le (by norm_num))).continuousAt (hS p)).const_mul _).sub
      ((h13.div (continuousAt_affineWronskian_local ω
        ((hC p).of_le (by norm_num))) (hW p)).const_mul _)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p _ ↦ hasDerivAt_log_centroaffineDensity (hC p) (hS p) (hW p))
    (hcont.intervalIntegrable 0 T)
  have hFT : F T = F 0 := by simpa only [zero_add] using hF_per 0
  dsimp only [F] at hFT; rwa [hFT, sub_self] at hint

/-- **Arc-length form of total centro-affine curvature vanishing**: along an $L$-periodic curve
parametrized by centro-affine arc length on $\mathbb{R}$,
$\int_0^L \varphi(\xi)\,\mathrm{d}\xi = 0$. -/
theorem integral_centroaffineCurvature_eq_zero_of_isCentroaffineArcLengthOn
    [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {L : ℝ}
    (hper : Function.Periodic C L) (hL : IsCentroaffineArcLengthOn ω C univ) :
    ∫ ξ in (0 : ℝ)..L, centroaffineCurvature ω C ξ = 0 := by
  rw [show (fun ξ ↦ centroaffineCurvature ω C ξ) =
      fun ξ ↦ centroaffineCurvature ω C ξ * centroaffineSpeed ω C ξ from
      funext fun ξ ↦ by rw [hL.centroaffineSpeed_eq_one (mem_univ ξ), mul_one]]
  exact integral_centroaffineCurvature_mul_centroaffineSpeed_eq_zero hper
    (fun ξ ↦ hL.contDiffAt (mem_univ ξ)) (fun ξ ↦ hL.centroEquiaffineSpeed_ne_zero (mem_univ ξ))
    (fun ξ ↦ hL.affineWronskian_ne_zero (mem_univ ξ))

end CentroaffineInvariants

section EllipsesAndClassification

private lemma euc2_eq_smul_std (x y : ℝ) :
    WithLp.toLp 2 ![x, y] = x • WithLp.toLp 2 ![(1 : ℝ), 0] + y • WithLp.toLp 2 ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma deriv_euc2 {f g f' g' : ℝ → ℝ} (hf : ∀ p, HasDerivAt f (f' p) p)
    (hg : ∀ p, HasDerivAt g (g' p) p) :
    deriv (fun p ↦ WithLp.toLp 2 ![f p, g p]) = fun p ↦ WithLp.toLp 2 ![f' p, g' p] :=
  funext fun p ↦ by
    have h1 := ((hf p).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])).fun_add
      ((hg p).smul_const (WithLp.toLp 2 ![0, 1]))
    simp only [← euc2_eq_smul_std] at h1; exact h1.deriv

/-- The standard planar ellipse $p \mapsto (x_0 + a \cos p, y_0 + b \sin p)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarEllipse (x₀ y₀ a b : ℝ) (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀ + a * Real.cos p, y₀ + b * Real.sin p]

lemma planarEllipse_def (x₀ y₀ a b p : ℝ) :
    planarEllipse x₀ y₀ a b p = WithLp.toLp 2 ![x₀ + a * Real.cos p, y₀ + b * Real.sin p] := by
  rfl

@[simp, grind =] lemma planarEllipse_apply_zero (x₀ y₀ a b p : ℝ) :
    planarEllipse x₀ y₀ a b p 0 = x₀ + a * Real.cos p := by rfl

@[simp, grind =] lemma planarEllipse_apply_one (x₀ y₀ a b p : ℝ) :
    planarEllipse x₀ y₀ a b p 1 = y₀ + b * Real.sin p := by rfl

/-- `Affine.planarEllipse` is $C^n$ for every $n$. -/
theorem contDiff_planarEllipse (x₀ y₀ a b : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (planarEllipse x₀ y₀ a b) := by
  rw [show planarEllipse x₀ y₀ a b = fun p ↦
      (x₀ + a * Real.cos p) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (y₀ + b * Real.sin p) • WithLp.toLp 2 ![0, 1] from
      funext fun p ↦ euc2_eq_smul_std _ _]
  exact ((contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).smul contDiff_const).add
    ((contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).smul contDiff_const)

/-- `Affine.planarEllipse` is $2\pi$-periodic. -/
theorem periodic_planarEllipse (x₀ y₀ a b : ℝ) :
    Function.Periodic (planarEllipse x₀ y₀ a b) (2 * Real.pi) := fun p ↦ by
  simp only [planarEllipse_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma deriv1_planarEllipse (x₀ y₀ a b : ℝ) :
    deriv (planarEllipse x₀ y₀ a b) = fun p ↦ WithLp.toLp 2 ![-a * Real.sin p, b * Real.cos p] :=
  deriv_euc2 (fun p ↦ ((Real.hasDerivAt_cos p).const_mul a).const_add x₀ |>.congr_deriv (by ring))
    (fun p ↦ ((Real.hasDerivAt_sin p).const_mul b).const_add y₀ |>.congr_deriv (by ring))

private lemma deriv2_planarEllipse (x₀ y₀ a b : ℝ) :
    deriv (deriv (planarEllipse x₀ y₀ a b)) =
      fun p ↦ WithLp.toLp 2 ![-a * Real.cos p, -b * Real.sin p] := by
  rw [deriv1_planarEllipse]
  exact deriv_euc2 (fun p ↦ ((Real.hasDerivAt_sin p).const_mul (-a)).congr_deriv (by ring))
    (fun p ↦ ((Real.hasDerivAt_cos p).const_mul b).congr_deriv (by ring))

private lemma deriv3_planarEllipse (x₀ y₀ a b : ℝ) :
    deriv (deriv (deriv (planarEllipse x₀ y₀ a b))) =
      fun p ↦ WithLp.toLp 2 ![a * Real.sin p, -b * Real.cos p] := by
  rw [deriv2_planarEllipse]
  exact deriv_euc2 (fun p ↦ ((Real.hasDerivAt_cos p).const_mul (-a)).congr_deriv (by ring))
    (fun p ↦ ((Real.hasDerivAt_sin p).const_mul (-b)).congr_deriv (by ring))

@[simp] theorem centroEquiaffineSpeed_planarEllipse (x₀ y₀ a b p : ℝ) :
    centroEquiaffineSpeed planarDetForm (planarEllipse x₀ y₀ a b) p =
      a * b + b * x₀ * Real.cos p + a * y₀ * Real.sin p := by
  rw [centroEquiaffineSpeed_apply, deriv1_planarEllipse, planarEllipse_def, planarDetForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination a * b * Real.cos_sq_add_sin_sq p

@[simp] theorem affineWronskian_planarEllipse (x₀ y₀ a b p : ℝ) :
    affineWronskian planarDetForm (planarEllipse x₀ y₀ a b) p = a * b := by
  rw [affineWronskian_apply, deriv2_planarEllipse, deriv1_planarEllipse, planarDetForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination a * b * Real.cos_sq_add_sin_sq p

/-- Explicit centro-affine ratio of `Affine.planarEllipse`. -/
theorem centroaffineRatio_planarEllipse (x₀ y₀ a b p : ℝ) :
    centroaffineRatio planarDetForm (planarEllipse x₀ y₀ a b) p =
      (a * b) / (a * b + b * x₀ * Real.cos p + a * y₀ * Real.sin p) := by
  rw [centroaffineRatio_apply, affineWronskian_planarEllipse, centroEquiaffineSpeed_planarEllipse]

/-- Explicit centro-affine speed of `Affine.planarEllipse`. -/
theorem centroaffineSpeed_planarEllipse (x₀ y₀ a b p : ℝ) :
    centroaffineSpeed planarDetForm (planarEllipse x₀ y₀ a b) p =
      Real.sqrt |(a * b) / (a * b + b * x₀ * Real.cos p + a * y₀ * Real.sin p)| := by
  rw [centroaffineSpeed_apply, centroaffineRatio_planarEllipse]

/-- Explicit centro-affine curvature of `Affine.planarEllipse`. -/
theorem centroaffineCurvature_planarEllipse (x₀ y₀ a b p : ℝ) :
    centroaffineCurvature planarDetForm (planarEllipse x₀ y₀ a b) p =
      (centroaffineSpeed planarDetForm (planarEllipse x₀ y₀ a b) p)⁻¹ *
        ((3 / 2 : ℝ) * ((a * y₀ * Real.cos p - b * x₀ * Real.sin p) /
          (a * b + b * x₀ * Real.cos p + a * y₀ * Real.sin p))) := by
  have h02 : planarDetForm
      ![planarEllipse x₀ y₀ a b p, deriv (deriv (planarEllipse x₀ y₀ a b)) p] =
      a * y₀ * Real.cos p - b * x₀ * Real.sin p := by
    rw [planarEllipse_def, deriv2_planarEllipse, planarDetForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have h13 : planarDetForm
      ![deriv (planarEllipse x₀ y₀ a b) p, deriv (deriv (deriv (planarEllipse x₀ y₀ a b))) p] =
      0 := by
    rw [deriv3_planarEllipse, deriv1_planarEllipse, planarDetForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [centroaffineCurvature_apply, h02, h13, zero_div, mul_zero, sub_zero,
    centroEquiaffineSpeed_planarEllipse]

@[simp] theorem centroaffineSign_planarEllipse_origin {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ℝ) : centroaffineSign planarDetForm (planarEllipse 0 0 a b) p = 1 := by
  rw [centroaffineSign_apply, centroaffineRatio_planarEllipse]; simp [mul_ne_zero ha hb]

@[simp] theorem centroaffineSpeed_planarEllipse_origin {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ℝ) : centroaffineSpeed planarDetForm (planarEllipse 0 0 a b) p = 1 := by
  rw [centroaffineSpeed_planarEllipse]; simp [mul_ne_zero ha hb]

/-- Every origin-centered nondegenerate ellipse is parametrized by centro-affine arc length on
$\mathbb{R}$. -/
theorem isCentroaffineArcLengthOn_planarEllipse_origin {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCentroaffineArcLengthOn planarDetForm (planarEllipse 0 0 a b) univ := fun p _ ↦ by
  have hab := mul_ne_zero ha hb
  refine ⟨(contDiff_planarEllipse 0 0 a b 3).contDiffAt, by simp [hab], ?_⟩
  rw [centroaffineRatio_planarEllipse]; simp [hab]

@[simp] theorem centroaffineArcLength_planarEllipse_origin {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    centroaffineArcLength planarDetForm (planarEllipse 0 0 a b) 0 (2 * Real.pi) = 2 * Real.pi := by
  simpa using ((isCentroaffineArcLengthOn_planarEllipse_origin ha hb).mono
    (subset_univ (uIcc 0 (2 * Real.pi)))).centroaffineArcLength_eq_sub

@[simp] theorem centroaffineCurvature_planarEllipse_origin (a b p : ℝ) :
    centroaffineCurvature planarDetForm (planarEllipse 0 0 a b) p = 0 := by
  rw [centroaffineCurvature_planarEllipse]; simp

/-- When the origin lies strictly inside the ellipse ($(x_0 / a)^2 + (y_0 / b)^2 < 1$ with
$a, b > 0$), the centro-equiaffine speed is strictly positive everywhere. -/
theorem centroEquiaffineSpeed_planarEllipse_pos {x₀ y₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hin : (x₀ / a) ^ 2 + (y₀ / b) ^ 2 < 1) (p : ℝ) :
    0 < centroEquiaffineSpeed planarDetForm (planarEllipse x₀ y₀ a b) p := by
  rw [centroEquiaffineSpeed_planarEllipse]
  have h1 : (x₀ / a * Real.cos p + y₀ / b * Real.sin p) ^ 2 < 1 := by
    nlinarith [Real.cos_sq_add_sin_sq p, sq_nonneg (x₀ / a * Real.sin p - y₀ / b * Real.cos p)]
  have hlt : -1 < x₀ / a * Real.cos p + y₀ / b * Real.sin p := by
    nlinarith [sq_nonneg (x₀ / a * Real.cos p + y₀ / b * Real.sin p + 1)]
  rw [show a * b + b * x₀ * Real.cos p + a * y₀ * Real.sin p =
      a * b * (1 + (x₀ / a * Real.cos p + y₀ / b * Real.sin p)) by field_simp; ring]
  exact mul_pos (mul_pos ha hb) (by linarith)

/-- **Strict super-$2\pi$ arc length of off-center ellipses**: if $a, b > 0$, $(x_0 / a)^2 +
(y_0 / b)^2 < 1$, and $(x_0, y_0) \neq (0, 0)$, then $2\pi < L$. -/
theorem two_mul_pi_lt_centroaffineArcLength_planarEllipse {x₀ y₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hin : (x₀ / a) ^ 2 + (y₀ / b) ^ 2 < 1) (hne : (x₀, y₀) ≠ (0, 0)) :
    2 * Real.pi <
      centroaffineArcLength planarDetForm (planarEllipse x₀ y₀ a b) 0 (2 * Real.pi) := by
  let u : ℝ := x₀ / a; let v : ℝ := y₀ / b
  let h : ℝ → ℝ := fun p ↦ 1 + u * Real.cos p + v * Real.sin p
  let s : ℝ → ℝ := fun p ↦ Real.sqrt (h p)
  let g : ℝ → ℝ := fun p ↦ (s p - 1) ^ 2 * (s p + 2) / (2 * s p)
  have heq_ab : ∀ p, a * b + b * x₀ * Real.cos p + a * y₀ * Real.sin p = a * b * h p := fun p ↦ by
    dsimp only [h, u, v]; field_simp
  have hh_pos : ∀ p, 0 < h p := fun p ↦ by
    have hS := centroEquiaffineSpeed_planarEllipse_pos ha hb hin p
    rw [centroEquiaffineSpeed_planarEllipse, heq_ab] at hS
    exact (mul_pos_iff_of_pos_left (mul_pos ha hb)).mp hS
  have hs_pos : ∀ p, 0 < s p := fun p ↦ Real.sqrt_pos.mpr (hh_pos p)
  have hs_cont : Continuous s := ((continuous_const.add (continuous_const.mul Real.continuous_cos)
    ).add (continuous_const.mul Real.continuous_sin)).sqrt
  have hg_pos_ex : ∃ c ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < g c := by
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h0; push Not at h0
      exact hne (Prod.ext ((div_eq_zero_iff.mp h0.1).resolve_right ha.ne')
        ((div_eq_zero_iff.mp h0.2).resolve_right hb.ne'))
    have hs_ne : ∀ {p : ℝ}, h p ≠ 1 → 0 < g p := fun {p} hhp ↦ div_pos
      (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr fun h1 ↦
        hhp (by simpa [s, Real.sqrt_eq_one] using h1))) (by linarith [hs_pos p]))
      (mul_pos two_pos (hs_pos p))
    rcases huv_ne with hu | hv
    · exact ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, hs_ne (by simp [h, hu])⟩
    · exact ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        hs_ne (by simp [h, hv])⟩
  have hint_pos : 0 < ∫ p in (0 : ℝ)..(2 * Real.pi), g p :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      ((((hs_cont.sub continuous_const).pow 2).mul (hs_cont.add continuous_const)).div
        (continuous_const.mul hs_cont) fun p ↦ (mul_pos two_pos (hs_pos p)).ne').continuousOn
      (fun p _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hs_pos p]))
        (by linarith [hs_pos p])) hg_pos_ex
  have hsi : IntervalIntegrable (fun p ↦ (s p)⁻¹) volume 0 (2 * Real.pi) :=
    (hs_cont.inv₀ fun p ↦ (hs_pos p).ne').intervalIntegrable _ _
  have h1i : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hti : IntervalIntegrable (fun p ↦ (1 / 2 : ℝ) * (u * Real.cos p + v * Real.sin p))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
  have hint_sub : ∫ p in (0 : ℝ)..(2 * Real.pi), g p =
      centroaffineArcLength planarDetForm (planarEllipse x₀ y₀ a b) 0 (2 * Real.pi) -
        2 * Real.pi := by
    rw [show g = fun p ↦ (s p)⁻¹ - 1 + (1 / 2 : ℝ) * (u * Real.cos p + v * Real.sin p) from
        funext fun p ↦ by
          have hsp := (hs_pos p).ne'
          have huv : u * Real.cos p + v * Real.sin p = s p ^ 2 - 1 := by
            rw [Real.sq_sqrt (hh_pos p).le]; dsimp only [h]; ring
          rw [huv]; dsimp only [g]; field_simp; ring,
      intervalIntegral.integral_add (hsi.sub h1i) hti, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Real.continuous_cos.const_mul u |>.intervalIntegrable _ _)
        (Real.continuous_sin.const_mul v |>.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      _root_.integral_cos, _root_.integral_sin, intervalIntegral.integral_sub hsi h1i,
      centroaffineArcLength_def]
    simp_rw [show ∀ p, centroaffineSpeed planarDetForm (planarEllipse x₀ y₀ a b) p = (s p)⁻¹ from
      fun p ↦ by rw [centroaffineSpeed_planarEllipse, heq_ab, div_mul_eq_div_div,
        div_self (mul_pos ha hb).ne', one_div, abs_of_pos (inv_pos.mpr (hh_pos p)), Real.sqrt_inv]]
    simp
  linarith

/-- **Classification of vanishing centro-affine curvature ($\varphi \equiv 0$, $\varepsilon = 1$)**:
in dimension $2$, a global $C^3$ curve parametrized by centro-affine arc length with
$\mathrm{centroaffineRatio} \equiv 1$ has vanishing centro-affine curvature everywhere if and only
if $C(\xi) = \cos\xi\,C(0) + \sin\xi\,C'(0)$ for all $\xi \in \mathbb{R}$. -/
theorem centroaffineCurvature_eq_zero_iff_eq_cos_smul_add_sin_smul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hV : Module.finrank ℝ V = 2)
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} (hC : ∀ ξ, ContDiffAt ℝ 3 C ξ)
    (hS : ∀ ξ, centroEquiaffineSpeed ω C ξ ≠ 0) (hR : ∀ ξ, centroaffineRatio ω C ξ = 1) :
    (∀ ξ, centroaffineCurvature ω C ξ = 0) ↔
      ∀ ξ, C ξ = Real.cos ξ • C 0 + Real.sin ξ • deriv C 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hcurv : ∀ ξ, centroaffineCurvature ω C ξ =
      ω ![deriv (deriv C) ξ, C ξ] / ω ![deriv C ξ, C ξ] := fun ξ ↦
    centroaffineCurvature_of_abs_centroaffineRatio_eq_one (hC ξ) (hS ξ)
      (Filter.Eventually.of_forall fun s ↦ by rw [hR s, abs_one])
  refine ⟨fun hφ ↦ ?_, fun hEq ξ ↦ ?_⟩
  · have hode : ∀ ξ, deriv (deriv C) ξ + C ξ = 0 := fun ξ ↦ by
      have hden : ω ![deriv C ξ, C ξ] ≠ 0 := by rw [alt_swap, neg_ne_zero]; exact hS ξ
      have h0 := hφ ξ; rw [hcurv ξ, div_eq_zero_iff] at h0
      have hω02 : ω ![C ξ, deriv (deriv C) ξ] = 0 := by
        rw [alt_swap, neg_eq_zero]; exact h0.resolve_right hden
      have hW_eq : affineWronskian ω C ξ = centroEquiaffineSpeed ω C ξ := by
        have h := hR ξ; rwa [centroaffineRatio_apply, div_eq_one_iff_eq (hS ξ)] at h
      have hunit : ω ![C ξ, (centroEquiaffineSpeed ω C ξ)⁻¹ • deriv C ξ] = 1 := by
        rw [alt_smul_right, ← centroEquiaffineSpeed_apply]; exact inv_mul_cancel₀ (hS ξ)
      have hexp := cramer_frame_expansion hV hunit (deriv (deriv C) ξ + C ξ)
      have hc1 : ω ![deriv (deriv C) ξ + C ξ, (centroEquiaffineSpeed ω C ξ)⁻¹ • deriv C ξ] = 0 :=
        by rw [alt_swap, alt_smul_left, alt_add_right, ← affineWronskian_apply, hW_eq,
          centroEquiaffineSpeed_apply, alt_swap ω (C ξ) (deriv C ξ), add_neg_cancel, mul_zero,
          neg_zero]
      have hc2 : ω ![C ξ, deriv (deriv C) ξ + C ξ] = 0 := by
        rw [alt_add_right, hω02, alt_self, add_zero]
      rwa [hc1, hc2, zero_smul, zero_smul, add_zero] at hexp
    let U₁ : ℝ → V := fun ξ ↦ Real.cos ξ • C ξ - Real.sin ξ • deriv C ξ
    let U₂ : ℝ → V := fun ξ ↦ Real.sin ξ • C ξ + Real.cos ξ • deriv C ξ
    have hU₁ : ∀ ξ, HasDerivAt U₁ 0 ξ := fun ξ ↦ by
      obtain ⟨hd0, hd1⟩ := hasDerivAt_of_contDiffAt2 ((hC ξ).of_le (by norm_num))
      refine (((Real.hasDerivAt_cos ξ).smul hd0).sub ((Real.hasDerivAt_sin ξ).smul hd1)
        ).congr_deriv ?_
      rw [eq_neg_of_add_eq_zero_left (hode ξ), smul_neg]; simp only [neg_smul]; abel
    have hU₂ : ∀ ξ, HasDerivAt U₂ 0 ξ := fun ξ ↦ by
      obtain ⟨hd0, hd1⟩ := hasDerivAt_of_contDiffAt2 ((hC ξ).of_le (by norm_num))
      refine (((Real.hasDerivAt_sin ξ).smul hd0).add ((Real.hasDerivAt_cos ξ).smul hd1)
        ).congr_deriv (by rw [eq_neg_of_add_eq_zero_left (hode ξ), smul_neg, neg_smul]; abel)
    intro ξ
    have h1 := eq_of_hasDerivAt_zero_univ hU₁ ξ
    have h2 := eq_of_hasDerivAt_zero_univ hU₂ ξ
    dsimp only [U₁, U₂] at h1 h2
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero, zero_add] at h1 h2
    have hcomb := congrArg₂ (· + ·) (congrArg (Real.cos ξ • ·) h1) (congrArg (Real.sin ξ • ·) h2)
    simp only [smul_sub, smul_add, smul_smul] at hcomb
    have hcs : Real.cos ξ * Real.cos ξ + Real.sin ξ * Real.sin ξ = 1 := by
      simpa only [sq] using Real.cos_sq_add_sin_sq ξ
    rw [show (Real.cos ξ * Real.cos ξ) • C ξ - (Real.cos ξ * Real.sin ξ) • deriv C ξ +
        ((Real.sin ξ * Real.sin ξ) • C ξ + (Real.sin ξ * Real.cos ξ) • deriv C ξ) =
        (Real.cos ξ * Real.cos ξ + Real.sin ξ * Real.sin ξ) • C ξ by
          rw [mul_comm (Real.cos ξ) (Real.sin ξ), add_smul]; abel, hcs, one_smul] at hcomb
    exact hcomb
  · let v₀ := C 0; let v₁ := deriv C 0
    have hd1 : deriv C = fun s ↦ -Real.sin s • v₀ + Real.cos s • v₁ := funext fun s ↦ by
      rw [show C = fun t ↦ Real.cos t • v₀ + Real.sin t • v₁ from funext hEq]
      exact (((Real.hasDerivAt_cos s).smul_const v₀).fun_add
        ((Real.hasDerivAt_sin s).smul_const v₁)).deriv
    have hd2 : deriv (deriv C) ξ = -C ξ := by
      rw [hd1, hEq ξ]
      exact ((((Real.hasDerivAt_sin ξ).neg.smul_const v₀).fun_add
        ((Real.hasDerivAt_cos ξ).smul_const v₁)).deriv).trans (by simp only [neg_smul]; abel)
    rw [hcurv ξ, hd2, show (-C ξ) = (-1 : ℝ) • C ξ by simp, alt_smul_left, alt_self, mul_zero,
      zero_div]

end EllipsesAndClassification

section IsoperimetricBridgeAndWitnesses

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma eqOn_Icc_zero_of_continuousOn_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hle : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) : ∀ x ∈ Icc a b, f x = 0 := fun x hx ↦ by
  by_contra hfx
  exact (intervalIntegral.integral_pos hab hfc (fun y hy ↦ hle y (Ioc_subset_Icc_self hy))
    ⟨x, hx, lt_of_le_of_ne (hle x hx) (Ne.symm hfx)⟩).ne' hint

private lemma cs_bridge_aux [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {S : ℝ}
    (hS : 0 < S) (hcal : IsCentroEquiaffineArcLengthOn ω C (Icc 0 S))
    (hμ_nn : ∀ σ ∈ Icc 0 S, 0 ≤ centroEquiaffineCurvature ω C σ) :
    centroEquiaffineArea ω C 0 S = (1 / 2 : ℝ) * S ∧
      ContinuousOn (fun σ ↦ Real.sqrt (centroEquiaffineCurvature ω C σ)) (Icc 0 S) ∧
      centroaffineArcLength ω C 0 S =
        ∫ σ in (0 : ℝ)..S, Real.sqrt (centroEquiaffineCurvature ω C σ) ∧
      ∫ σ in (0 : ℝ)..S, (Real.sqrt (centroEquiaffineCurvature ω C σ)) ^ 2 =
        ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ := by
  have hu : uIcc 0 S = Icc 0 S := uIcc_of_le hS.le
  have hμ_cont : ContinuousOn (centroEquiaffineCurvature ω C) (Icc 0 S) := fun σ hσ ↦
    (continuousAt_affineWronskian_local ω (hcal.contDiffAt hσ)).continuousWithinAt
  refine ⟨by rw [centroEquiaffineArea_eq_half_sub_of_isCentroEquiaffineArcLengthOn
    (hu.symm ▸ hcal), sub_zero], hμ_cont.sqrt, ?_,
    intervalIntegral.integral_congr fun σ hσ ↦ Real.sq_sqrt (hμ_nn σ (hu ▸ hσ))⟩
  rw [centroaffineArcLength_def]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [hu] at hσ
  rw [centroaffineSpeed_of_isCentroEquiaffineArcLengthOn hcal hσ, abs_of_nonneg (hμ_nn σ hσ)]

/-- **Centro-affine isoperimetric Cauchy–Schwarz bridge**: if $C$ is parametrized by
centro-equiaffine arc length on $[0, S]$ ($S > 0$) with $\mu \ge 0$ and
$A_\omega(C; 0, S) \int_0^S \mu(\sigma)\,\mathrm{d}\sigma \le 2\pi^2$, then
$L_\omega(C; 0, S) \le 2\pi$. -/
theorem centroaffineArcLength_le_two_mul_pi_of_isCentroEquiaffineArcLengthOn
    [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {S : ℝ} (hS : 0 < S)
    (hcal : IsCentroEquiaffineArcLengthOn ω C (Icc 0 S))
    (hμ_nn : ∀ σ ∈ Icc 0 S, 0 ≤ centroEquiaffineCurvature ω C σ)
    (hbound : centroEquiaffineArea ω C 0 S *
      ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ ≤ 2 * Real.pi ^ 2) :
    centroaffineArcLength ω C 0 S ≤ 2 * Real.pi := by
  obtain ⟨hA, hg_cont, hL_eq, hI_eq⟩ := cs_bridge_aux hS hcal hμ_nn
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hS.le
    ((hg_cont.pow 2).intervalIntegrable_of_Icc hS.le)
  rw [sub_zero, ← hL_eq, hI_eq] at hcs
  have hmul : S * ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ ≤ (2 * Real.pi) ^ 2 := by
    rw [hA] at hbound; linarith
  calc centroaffineArcLength ω C 0 S
      ≤ Real.sqrt S * Real.sqrt (∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ) := hcs
    _ = Real.sqrt (S * ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ) :=
        (Real.sqrt_mul hS.le _).symm
    _ ≤ Real.sqrt ((2 * Real.pi) ^ 2) := Real.sqrt_le_sqrt hmul
    _ = 2 * Real.pi := Real.sqrt_sq (by positivity)

/-- **Equality characterization in the centro-affine Cauchy–Schwarz bridge**: under the same
hypotheses, $L_\omega(C; 0, S) = 2\pi$ if and only if $\mu$ is constant on $[0, S]$ and
$A_\omega(C; 0, S) \int_0^S \mu(\sigma)\,\mathrm{d}\sigma = 2\pi^2$. -/
theorem centroaffineArcLength_eq_two_mul_pi_iff_of_isCentroEquiaffineArcLengthOn
    [FiniteDimensional ℝ V] {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {C : ℝ → V} {S : ℝ} (hS : 0 < S)
    (hcal : IsCentroEquiaffineArcLengthOn ω C (Icc 0 S))
    (hμ_nn : ∀ σ ∈ Icc 0 S, 0 ≤ centroEquiaffineCurvature ω C σ)
    (hbound : centroEquiaffineArea ω C 0 S *
      ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ ≤ 2 * Real.pi ^ 2) :
    centroaffineArcLength ω C 0 S = 2 * Real.pi ↔
      (∃ c : ℝ, ∀ σ ∈ Icc 0 S, centroEquiaffineCurvature ω C σ = c) ∧
        centroEquiaffineArea ω C 0 S *
          ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ = 2 * Real.pi ^ 2 := by
  have hu : uIcc 0 S = Icc 0 S := uIcc_of_le hS.le
  obtain ⟨hA, hg_cont, hL_eq, hI_eq⟩ := cs_bridge_aux hS hcal hμ_nn
  let g : ℝ → ℝ := fun σ ↦ Real.sqrt (centroEquiaffineCurvature ω C σ)
  have hg_int : IntervalIntegrable g volume 0 S := hg_cont.intervalIntegrable_of_Icc hS.le
  have hg2_int : IntervalIntegrable (fun σ ↦ g σ ^ 2) volume 0 S :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc hS.le
  refine ⟨fun hL_pi ↦ ?_, fun ⟨⟨c, hc⟩, heq⟩ ↦ ?_⟩
  · have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hS.le hg2_int
    rw [sub_zero, ← hL_eq, hL_pi, hI_eq] at hcs
    have hmul_le : S * ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ ≤ (2 * Real.pi) ^ 2 :=
      by rw [hA] at hbound; linarith
    have hmul_ge : (2 * Real.pi) ^ 2 ≤
        S * ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ := by
      have hsq := pow_le_pow_left₀ (by positivity) hcs 2
      nth_rw 2 [mul_pow] at hsq
      rwa [Real.sq_sqrt hS.le,
        Real.sq_sqrt (intervalIntegral.integral_nonneg hS.le hμ_nn)] at hsq
    let c₀ : ℝ := (2 * Real.pi) / S
    have hc₀_int : ∫ σ in (0 : ℝ)..S, (g σ - c₀) ^ 2 = 0 := by
      have hc1 := hg_int.const_mul (2 * c₀)
      have hc2 : IntervalIntegrable (fun _ : ℝ ↦ c₀ ^ 2) volume 0 S :=
        continuous_const.intervalIntegrable _ _
      rw [show (fun σ ↦ (g σ - c₀) ^ 2) = fun σ ↦ g σ ^ 2 - (2 * c₀) * g σ + c₀ ^ 2 from
          funext fun σ ↦ by ring,
        intervalIntegral.integral_add (hg2_int.sub hc1) hc2,
        intervalIntegral.integral_sub hg2_int hc1, intervalIntegral.integral_const_mul,
        hI_eq, ← hL_eq, hL_pi]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [(eq_div_iff hS.ne').mpr (by linarith :
        (∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ) * S = (2 * Real.pi) ^ 2)]
      dsimp only [c₀]; field_simp; ring
    have hg_const := eqOn_Icc_zero_of_continuousOn_of_integral_eq_zero hS
      ((hg_cont.sub continuousOn_const).pow 2) (fun _ _ ↦ sq_nonneg _) hc₀_int
    refine ⟨⟨c₀ ^ 2, fun σ hσ ↦ ?_⟩, by rw [hA]; linarith⟩
    have hgs : g σ = c₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (hg_const σ hσ))
    dsimp only [g] at hgs
    rw [← Real.sq_sqrt (hμ_nn σ hσ), hgs]
  · have hc_nn : 0 ≤ c := by
      rw [← hc 0 (left_mem_Icc.mpr hS.le)]; exact hμ_nn 0 (left_mem_Icc.mpr hS.le)
    have hI_val : ∫ σ in (0 : ℝ)..S, centroEquiaffineCurvature ω C σ = S * c := by
      rw [intervalIntegral.integral_congr fun σ hσ ↦ hc σ (hu ▸ hσ)]; simp
    rw [hA, hI_val] at heq
    rw [hL_eq, intervalIntegral.integral_congr fun σ hσ ↦ by rw [hc σ (hu ▸ hσ)]]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (sq_eq_sq₀ (mul_nonneg hS.le (Real.sqrt_nonneg c)) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt hc_nn]; linarith)

/-- Positive witness: `planarEllipse 0 0 1 1` is parametrized by centro-affine arc length. -/
theorem isCentroaffineArcLengthOn_unitCircle :
    IsCentroaffineArcLengthOn planarDetForm (planarEllipse 0 0 1 1) univ :=
  isCentroaffineArcLengthOn_planarEllipse_origin one_ne_zero one_ne_zero

/-- Positive witness: `planarEllipse 0 0 1 1` is parametrized by centro-equiaffine arc length. -/
theorem isCentroEquiaffineArcLengthOn_unitCircle :
    IsCentroEquiaffineArcLengthOn planarDetForm (planarEllipse 0 0 1 1) univ := fun _ _ ↦
  ⟨(contDiff_planarEllipse 0 0 1 1 2).contDiffAt, by simp⟩

/-- Positive witness: `planarEllipse 0 0 2 3` is parametrized by centro-affine arc length with
total arc length $2\pi$. -/
theorem isCentroaffineArcLengthOn_ellipse23 :
    IsCentroaffineArcLengthOn planarDetForm (planarEllipse 0 0 2 3) univ ∧
      centroaffineArcLength planarDetForm (planarEllipse 0 0 2 3) 0 (2 * Real.pi) = 2 * Real.pi :=
  ⟨isCentroaffineArcLengthOn_planarEllipse_origin (by norm_num) (by norm_num),
    centroaffineArcLength_planarEllipse_origin (by norm_num) (by norm_num)⟩

/-- Negative witness: constant curves are nowhere star-shaped. -/
theorem not_isStarShapedAt_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (p : ℝ) :
    ¬ IsStarShapedAt ω (fun _ ↦ c) p := by
  rw [isStarShapedAt_iff, centroEquiaffineSpeed_const]; exact fun ⟨_, h⟩ ↦ h rfl

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: existence of a smooth curve nowhere
star-shaped. -/
theorem exists_not_isStarShapedAt :
    ∃ C : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 3 C ∧
      ∀ p, ¬ IsStarShapedAt planarDetForm C p :=
  ⟨fun _ ↦ 0, contDiff_const, not_isStarShapedAt_const planarDetForm 0⟩

/-- Separating witness: `planarEllipse (1 / 2) 0 1 1` is everywhere regular centro-affine, yet
fails centro-affine arc-length parametrization and has arc length strictly exceeding $2\pi$. -/
theorem offCenterCircle_witness :
    (∀ p, IsRegularCentroaffineAt planarDetForm (planarEllipse (1 / 2) 0 1 1) p) ∧
      ¬ IsCentroaffineArcLengthOn planarDetForm (planarEllipse (1 / 2) 0 1 1) univ ∧
      2 * Real.pi <
        centroaffineArcLength planarDetForm (planarEllipse (1 / 2) 0 1 1) 0 (2 * Real.pi) := by
  have hin : ((1 / 2 : ℝ) / 1) ^ 2 + ((0 : ℝ) / 1) ^ 2 < 1 := by norm_num
  refine ⟨fun p ↦ ?_, fun h ↦ ?_, ?_⟩
  · refine ⟨(contDiff_planarEllipse (1 / 2) 0 1 1 3).contDiffAt,
      (centroEquiaffineSpeed_planarEllipse_pos zero_lt_one zero_lt_one hin p).ne', by simp⟩
  · have h0 := h.abs_centroaffineRatio_eq_one (mem_univ (0 : ℝ))
    rw [centroaffineRatio_planarEllipse] at h0; norm_num at h0
  · exact two_mul_pi_lt_centroaffineArcLength_planarEllipse zero_lt_one zero_lt_one hin (by simp)

end IsoperimetricBridgeAndWitnesses

end Affine
