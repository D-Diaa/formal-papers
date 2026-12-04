module

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Rvachev R-Functions, Approximate Distance Functions, and R-Equivalence

Foundational theory of Rvachev R-functions, $m$-th order normalized approximate distance functions
(ADFs) on real normed and Hilbert spaces, canonical geometric primitives (affine hyperplanes,
Euclidean spheres, implicit Hilbert-space zero sets, and Biswas--Shapiro planar line segments),
and R-equivalence / R-conjunction joining operations.

## Main definitions

* `PaperLib.Rvachev.IsRFunction`: predicate for real R-functions with sign determined by inputs.
* `PaperLib.Rvachev.rConjAlpha`, `PaperLib.Rvachev.rDisjAlpha`,
  `PaperLib.Rvachev.rConjSmooth`, `PaperLib.Rvachev.rDisjSmooth`, `PaperLib.Rvachev.posRegion`:
  $R_\alpha$ and smooth $R_p$ Boolean operations and positive regions.
* `PaperLib.Rvachev.normalSlice`, `PaperLib.Rvachev.IsFirstOrderADFAt`,
  `PaperLib.Rvachev.IsFirstOrderADF`, `PaperLib.Rvachev.IsNormalizedADFOrderAt`,
  `PaperLib.Rvachev.IsNormalizedADFOrder`: normal slices and $m$-th order normalized ADFs.
* `PaperLib.Rvachev.sphereADF`, `PaperLib.Rvachev.implicitCurveADF`,
  `PaperLib.Rvachev.implicitADF`, `PaperLib.Rvachev.lineSignedDist`,
  `PaperLib.Rvachev.segmentTrim`, `PaperLib.Rvachev.segmentAuxPhi`,
  `PaperLib.Rvachev.planarSegmentADF`, `PaperLib.Rvachev.segmentUnitNormal`: canonical geometric
  ADF primitives.
* `PaperLib.Rvachev.rEquiv2`, `PaperLib.Rvachev.rEquiv2One`, `PaperLib.Rvachev.rEquivN`,
  `PaperLib.Rvachev.rConjJoin`: binary/$n$-ary R-equivalence and R-conjunction joining.

## Main results

* `PaperLib.Rvachev.isRFunction_iff_sign_determined`, `PaperLib.Rvachev.isRFunction_rConjAlpha`,
  `PaperLib.Rvachev.isRFunction_rDisjAlpha`, `PaperLib.Rvachev.posRegion_rConjAlpha`,
  `PaperLib.Rvachev.posRegion_rDisjAlpha`: sign-determination and Boolean correspondence.
* `PaperLib.Rvachev.isNormalizedADFOrderAt_inner_sub`,
  `PaperLib.Rvachev.isFirstOrderADF_sphereADF`, `PaperLib.Rvachev.isFirstOrderADFAt_implicitADF`,
  `PaperLib.Rvachev.planarSegmentADF_eq_zero_iff_mem_segment`,
  `PaperLib.Rvachev.hasDerivWithinAt_Ici_planarSegmentADF`: normalization of geometric primitives.
* `PaperLib.Rvachev.rEquiv2_assoc`, `PaperLib.Rvachev.tendsto_rEquiv2_atTop`,
  `PaperLib.Rvachev.isFirstOrderADFAt_rEquiv2`, `PaperLib.Rvachev.isFirstOrderADFAt_rConjJoin`,
  `PaperLib.Rvachev.not_isFirstOrderADFAt_mul`: R-equivalence algebra, asymptotics, and
  first-order normalization preservation (and failure of naive products).

## References

* Vadim Shapiro, *Semi-analytic geometry with R-functions*, Acta Numerica 16 (2007), 239--303,
  doi:10.1017/s096249290631001x.
* Holger Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.
-/

public section

open Filter Topology
open scoped InnerProductSpace Gradient

namespace PaperLib.Rvachev

/-! ### Section 1: R-Functions and Elementary Boolean Operations -/

section RFunctions

/-- A real-valued function $f : \mathbb{R}^q \to \mathbb{R}$ is an *R-function* if the sign of
$f(x)$ is uniquely determined by the coordinatewise signs of $x$ via a companion function
$S : \{-1, 0, 1\}^q \to \{-1, 0, 1\}$. -/
def IsRFunction {q : ℕ} (f : (Fin q → ℝ) → ℝ) : Prop :=
  ∃ S : (Fin q → SignType) → SignType,
    ∀ x : Fin q → ℝ, SignType.sign (f x) = S (fun i ↦ SignType.sign (x i))

/-- Definitional expansion of `PaperLib.Rvachev.IsRFunction`. -/
theorem isRFunction_def {q : ℕ} (f : (Fin q → ℝ) → ℝ) :
    IsRFunction f ↔
      ∃ S : (Fin q → SignType) → SignType,
        ∀ x : Fin q → ℝ, SignType.sign (f x) = S (fun i ↦ SignType.sign (x i)) := by rfl

/-- `f` is an R-function if and only if inputs with identical coordinate signs yield outputs with
identical signs. -/
theorem isRFunction_iff_sign_determined {q : ℕ} (f : (Fin q → ℝ) → ℝ) :
    IsRFunction f ↔
      ∀ x y : Fin q → ℝ, (∀ i, SignType.sign (x i) = SignType.sign (y i)) →
        SignType.sign (f x) = SignType.sign (f y) := by
  constructor
  · rintro ⟨S, hS⟩ x y hxy
    rw [hS x, hS y, funext hxy]
  · intro h
    refine ⟨fun s ↦ SignType.sign (f (fun i ↦ (s i : ℝ))), fun x ↦ h _ _ fun i ↦ ?_⟩
    dsimp only
    cases SignType.sign (x i)
    · simp
    · simp [sign_neg (by norm_num : (-1 : ℝ) < 0)]
    · simp

/-- Every constant function on $\mathbb{R}^q$ is an R-function. -/
theorem isRFunction_const {q : ℕ} (c : ℝ) : IsRFunction (fun _ : Fin q → ℝ ↦ c) :=
  ⟨fun _ ↦ SignType.sign c, fun _ ↦ rfl⟩

/-- The class of R-functions is closed under pointwise negation. -/
theorem IsRFunction.neg {q : ℕ} {f : (Fin q → ℝ) → ℝ} (hf : IsRFunction f) :
    IsRFunction (fun x ↦ -f x) := by
  rcases hf with ⟨S, hS⟩
  exact ⟨fun s ↦ -S s, fun x ↦ by rw [Left.sign_neg, hS x]⟩

/-- The class of R-functions is closed under composition. -/
theorem IsRFunction.comp {q m : ℕ} {f : (Fin q → ℝ) → ℝ} {g : Fin q → (Fin m → ℝ) → ℝ}
    (hf : IsRFunction f) (hg : ∀ i, IsRFunction (g i)) :
    IsRFunction (fun x ↦ f (fun i ↦ g i x)) := by
  rcases hf with ⟨Sf, hSf⟩
  choose Sg hSg using hg
  exact ⟨fun s ↦ Sf (fun i ↦ Sg i s), fun x ↦ by rw [hSf]; congr 1; ext i; exact hSg i x⟩

/-- Positive witness: $x \mapsto 1 + \sum_{i=1}^q x_i^2$ is an R-function. -/
theorem isRFunction_one_add_sum_sq (q : ℕ) :
    IsRFunction (fun x : Fin q → ℝ ↦ 1 + ∑ i : Fin q, (x i) ^ 2) := by
  refine ⟨fun _ ↦ 1, fun x ↦ sign_pos ?_⟩
  have hsum : 0 ≤ ∑ i : Fin q, (x i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  linarith

/-- Positive witness: binary multiplication $(x_0, x_1) \mapsto x_0 x_1$ is an R-function. -/
theorem isRFunction_mul_fin2 : IsRFunction (fun x : Fin 2 → ℝ ↦ x 0 * x 1) :=
  ⟨fun s ↦ s 0 * s 1, fun x ↦ sign_mul (x 0) (x 1)⟩

/-- Negative witness: $(x_0, x_1) \mapsto \sqrt{x_0^2 + x_1^2} - 1$ is not an R-function. -/
theorem not_isRFunction_sqrt_sum_sq_sub_one :
    ¬ IsRFunction (fun x : Fin 2 → ℝ ↦ √((x 0) ^ 2 + (x 1) ^ 2) - 1) := by
  rw [isRFunction_iff_sign_determined]
  intro h
  have hsign := h (fun _ ↦ 1 / 2) (fun _ ↦ 1) fun _ ↦ by
    rw [sign_pos (by norm_num), sign_pos one_pos]
  have hneg : √((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) - 1 < 0 := by
    have : √((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
    linarith
  have hpos : 0 < √((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) - 1 := by
    have : 1 < √((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  rw [sign_neg hneg, sign_pos hpos] at hsign
  exact absurd hsign (by decide)

/-- Negative witness: $(x_0, x_1) \mapsto \sin(x_0 x_1)$ is not an R-function. -/
theorem not_isRFunction_sin_mul :
    ¬ IsRFunction (fun x : Fin 2 → ℝ ↦ Real.sin (x 0 * x 1)) := by
  rw [isRFunction_iff_sign_determined]
  intro h
  let u : Fin 2 → ℝ := ![1, Real.pi / 2]
  let v : Fin 2 → ℝ := ![1, 3 * Real.pi / 2]
  have hsign := h u v fun i ↦ by
    fin_cases i
    · simp [u, v]
    · change SignType.sign (Real.pi / 2) = SignType.sign (3 * Real.pi / 2)
      rw [sign_pos (div_pos Real.pi_pos two_pos),
        sign_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) two_pos)]
  have hu : Real.sin (u 0 * u 1) = 1 := by simp [u, Real.sin_pi_div_two]
  have hv : Real.sin (v 0 * v 1) = -1 := by
    have h3 : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    simp [v, h3, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hu, hv, sign_pos one_pos, sign_neg (by norm_num)] at hsign
  exact absurd hsign (by decide)

/-- The $R_\alpha$-conjunction
$x \wedge_\alpha y = \frac{1}{1 + \alpha}\bigl(x + y - \sqrt{x^2 + y^2 - 2\alpha xy}\bigr)$. -/
noncomputable def rConjAlpha (α x y : ℝ) : ℝ :=
  (x + y - √(x ^ 2 + y ^ 2 - 2 * α * x * y)) / (1 + α)

/-- Definitional expansion of `PaperLib.Rvachev.rConjAlpha`. -/
theorem rConjAlpha_def (α x y : ℝ) :
    rConjAlpha α x y = (x + y - √(x ^ 2 + y ^ 2 - 2 * α * x * y)) / (1 + α) := by rfl

/-- The $R_\alpha$-disjunction
$x \vee_\alpha y = \frac{1}{1 + \alpha}\bigl(x + y + \sqrt{x^2 + y^2 - 2\alpha xy}\bigr)$. -/
noncomputable def rDisjAlpha (α x y : ℝ) : ℝ :=
  (x + y + √(x ^ 2 + y ^ 2 - 2 * α * x * y)) / (1 + α)

/-- Definitional expansion of `PaperLib.Rvachev.rDisjAlpha`. -/
theorem rDisjAlpha_def (α x y : ℝ) :
    rDisjAlpha α x y = (x + y + √(x ^ 2 + y ^ 2 - 2 * α * x * y)) / (1 + α) := by rfl

/-- For $|\alpha| \le 1$, the $R_\alpha$ discriminant $x^2 + y^2 - 2\alpha xy$ is nonnegative. -/
theorem rAlpha_discriminant_nonneg {α : ℝ} (hα : |α| ≤ 1) (x y : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 - 2 * α * x * y := by
  have ⟨h1, h2⟩ := abs_le.mp hα
  have hdecomp : x ^ 2 + y ^ 2 - 2 * α * x * y =
      (1 - α) * (x + y) ^ 2 / 2 + (1 + α) * (x - y) ^ 2 / 2 := by ring
  rw [hdecomp]
  have : 0 ≤ 1 - α := by linarith
  have : 0 ≤ 1 + α := by linarith
  positivity

/-- Commutativity of $R_\alpha$-conjunction. -/
theorem rConjAlpha_comm (α x y : ℝ) : rConjAlpha α x y = rConjAlpha α y x := by
  rw [rConjAlpha_def, rConjAlpha_def]
  have h : x ^ 2 + y ^ 2 - 2 * α * x * y = y ^ 2 + x ^ 2 - 2 * α * y * x := by ring
  rw [add_comm x y, h]

/-- Commutativity of $R_\alpha$-disjunction. -/
theorem rDisjAlpha_comm (α x y : ℝ) : rDisjAlpha α x y = rDisjAlpha α y x := by
  rw [rDisjAlpha_def, rDisjAlpha_def]
  have h : x ^ 2 + y ^ 2 - 2 * α * x * y = y ^ 2 + x ^ 2 - 2 * α * y * x := by ring
  rw [add_comm x y, h]

@[simp, grind =]
theorem rConjAlpha_zero_zero (α : ℝ) : rConjAlpha α 0 0 = 0 := by simp [rConjAlpha_def]

@[simp, grind =]
theorem rDisjAlpha_zero_zero (α : ℝ) : rDisjAlpha α 0 0 = 0 := by simp [rDisjAlpha_def]

/-- De Morgan duality relating $R_\alpha$-conjunction and $R_\alpha$-disjunction. -/
theorem neg_rConjAlpha (α x y : ℝ) : -rConjAlpha α x y = rDisjAlpha α (-x) (-y) := by
  rw [rConjAlpha_def, rDisjAlpha_def]
  have h : (-x) ^ 2 + (-y) ^ 2 - 2 * α * (-x) * (-y) = x ^ 2 + y ^ 2 - 2 * α * x * y := by ring
  rw [h]; ring

/-- De Morgan duality relating $R_\alpha$-disjunction and $R_\alpha$-conjunction. -/
theorem neg_rDisjAlpha (α x y : ℝ) : -rDisjAlpha α x y = rConjAlpha α (-x) (-y) := by
  rw [rDisjAlpha_def, rConjAlpha_def]
  have h : (-x) ^ 2 + (-y) ^ 2 - 2 * α * (-x) * (-y) = x ^ 2 + y ^ 2 - 2 * α * x * y := by ring
  rw [h]; ring

/-- At $\alpha = 1$, $R_1$-conjunction recovers $\min(x, y)$. -/
@[simp, grind =]
theorem rConjAlpha_one (x y : ℝ) : rConjAlpha 1 x y = min x y := by
  rw [rConjAlpha_def, show x ^ 2 + y ^ 2 - 2 * 1 * x * y = (x - y) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, min_def]
  split_ifs with hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hxy))]; ring

/-- At $\alpha = 1$, $R_1$-disjunction recovers $\max(x, y)$. -/
@[simp, grind =]
theorem rDisjAlpha_one (x y : ℝ) : rDisjAlpha 1 x y = max x y := by
  rw [rDisjAlpha_def, show x ^ 2 + y ^ 2 - 2 * 1 * x * y = (x - y) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, max_def]
  split_ifs with hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hxy))]; ring

/-- Positivity characterization of $R_\alpha$-conjunction for $\alpha \in (-1, 1]$. -/
theorem rConjAlpha_pos_iff {α x y : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    0 < rConjAlpha α x y ↔ 0 < x ∧ 0 < y := by
  have h1α : 0 < 1 + α := by linarith
  have hdisc : 0 ≤ x ^ 2 + y ^ 2 - 2 * α * x * y :=
    rAlpha_discriminant_nonneg (abs_le.mpr ⟨by linarith, hα₂⟩) x y
  rw [rConjAlpha_def, div_pos_iff_of_pos_right h1α, sub_pos]
  constructor
  · intro hlt
    have hsum : 0 < x + y := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
    rw [Real.sqrt_lt hdisc hsum.le] at hlt
    have hxy : 0 < x * y := by nlinarith
    rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨hx, hy⟩
    · linarith
  · rintro ⟨hx, hy⟩
    rw [Real.sqrt_lt hdisc (by linarith)]
    nlinarith [mul_pos hx hy]

/-- Zero-locus characterization of $R_\alpha$-conjunction for $\alpha \in (-1, 1]$. -/
theorem rConjAlpha_eq_zero_iff {α x y : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    rConjAlpha α x y = 0 ↔ (x = 0 ∧ 0 ≤ y) ∨ (y = 0 ∧ 0 ≤ x) := by
  have h1α : 0 < 1 + α := by linarith
  have hdisc : 0 ≤ x ^ 2 + y ^ 2 - 2 * α * x * y :=
    rAlpha_discriminant_nonneg (abs_le.mpr ⟨by linarith, hα₂⟩) x y
  rw [rConjAlpha_def, div_eq_zero_iff, or_iff_left h1α.ne', sub_eq_zero, eq_comm]
  constructor
  · intro heq
    have hsum : 0 ≤ x + y := heq ▸ Real.sqrt_nonneg _
    rw [Real.sqrt_eq_iff_eq_sq hdisc hsum] at heq
    have hmul : 2 * (1 + α) * (x * y) = 0 := by nlinarith
    have hxy : x * y = 0 := (mul_eq_zero.mp hmul).resolve_left (by linarith)
    rcases mul_eq_zero.mp hxy with rfl | rfl
    · exact Or.inl ⟨rfl, by linarith⟩
    · exact Or.inr ⟨rfl, by linarith⟩
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩) <;>
      rw [Real.sqrt_eq_iff_eq_sq hdisc (by linarith)] <;> ring

/-- Negativity characterization of $R_\alpha$-conjunction for $\alpha \in (-1, 1]$. -/
theorem rConjAlpha_neg_iff {α x y : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    rConjAlpha α x y < 0 ↔ x < 0 ∨ y < 0 := by
  constructor
  · intro hlt
    by_contra h
    push Not at h
    rcases h.1.eq_or_lt with rfl | hx
    · linarith [(rConjAlpha_eq_zero_iff hα₁ hα₂).mpr (Or.inl ⟨rfl, h.2⟩)]
    · rcases h.2.eq_or_lt with rfl | hy
      · linarith [(rConjAlpha_eq_zero_iff hα₁ hα₂).mpr (Or.inr ⟨rfl, hx.le⟩)]
      · linarith [(rConjAlpha_pos_iff hα₁ hα₂).mpr ⟨hx, hy⟩]
  · intro h
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hpos
    · rcases (rConjAlpha_eq_zero_iff hα₁ hα₂).mp heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases h with _ | _ <;> linarith
    · rcases (rConjAlpha_pos_iff hα₁ hα₂).mp hpos with ⟨_, _⟩
      rcases h with _ | _ <;> linarith

/-- Positivity characterization of $R_\alpha$-disjunction for $\alpha \in (-1, 1]$. -/
theorem rDisjAlpha_pos_iff {α x y : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    0 < rDisjAlpha α x y ↔ 0 < x ∨ 0 < y := by
  have h : rDisjAlpha α x y = -rConjAlpha α (-x) (-y) := by rw [neg_rConjAlpha, neg_neg, neg_neg]
  rw [h, neg_pos, rConjAlpha_neg_iff hα₁ hα₂]
  simp

/-- Zero-locus characterization of $R_\alpha$-disjunction for $\alpha \in (-1, 1]$. -/
theorem rDisjAlpha_eq_zero_iff {α x y : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    rDisjAlpha α x y = 0 ↔ (x = 0 ∧ y ≤ 0) ∨ (y = 0 ∧ x ≤ 0) := by
  have h : rDisjAlpha α x y = -rConjAlpha α (-x) (-y) := by rw [neg_rConjAlpha, neg_neg, neg_neg]
  rw [h, neg_eq_zero, rConjAlpha_eq_zero_iff hα₁ hα₂]
  simp

/-- For every $\alpha \in (-1, 1]$, $R_\alpha$-conjunction is an R-function. -/
theorem isRFunction_rConjAlpha {α : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    IsRFunction (fun v : Fin 2 → ℝ ↦ rConjAlpha α (v 0) (v 1)) := by
  rw [isRFunction_iff_sign_determined]
  intro u v huv
  have h0 := huv 0
  have h1 := huv 1
  have h0p : 0 < u 0 ↔ 0 < v 0 := by
    rw [← sign_eq_one_iff (a := u 0), ← sign_eq_one_iff (a := v 0), h0]
  have h1p : 0 < u 1 ↔ 0 < v 1 := by
    rw [← sign_eq_one_iff (a := u 1), ← sign_eq_one_iff (a := v 1), h1]
  have h0n : u 0 < 0 ↔ v 0 < 0 := by
    rw [← sign_eq_neg_one_iff (a := u 0), ← sign_eq_neg_one_iff (a := v 0), h0]
  have h1n : u 1 < 0 ↔ v 1 < 0 := by
    rw [← sign_eq_neg_one_iff (a := u 1), ← sign_eq_neg_one_iff (a := v 1), h1]
  have h0z : u 0 = 0 ↔ v 0 = 0 := by
    rw [← sign_eq_zero_iff (a := u 0), ← sign_eq_zero_iff (a := v 0), h0]
  have h1z : u 1 = 0 ↔ v 1 = 0 := by
    rw [← sign_eq_zero_iff (a := u 1), ← sign_eq_zero_iff (a := v 1), h1]
  have h0ge : 0 ≤ u 0 ↔ 0 ≤ v 0 := by
    rw [← sign_nonneg_iff (a := u 0), ← sign_nonneg_iff (a := v 0), h0]
  have h1ge : 0 ≤ u 1 ↔ 0 ≤ v 1 := by
    rw [← sign_nonneg_iff (a := u 1), ← sign_nonneg_iff (a := v 1), h1]
  rcases lt_trichotomy (rConjAlpha α (u 0) (u 1)) 0 with hu | hu | hu
  · have hv : rConjAlpha α (v 0) (v 1) < 0 :=
      (rConjAlpha_neg_iff hα₁ hα₂).mpr (((rConjAlpha_neg_iff hα₁ hα₂).mp hu).imp h0n.mp h1n.mp)
    rw [sign_neg hu, sign_neg hv]
  · have hv : rConjAlpha α (v 0) (v 1) = 0 :=
      (rConjAlpha_eq_zero_iff hα₁ hα₂).mpr <|
        ((rConjAlpha_eq_zero_iff hα₁ hα₂).mp hu).imp
          (fun ⟨a, b⟩ ↦ ⟨h0z.mp a, h1ge.mp b⟩) (fun ⟨a, b⟩ ↦ ⟨h1z.mp a, h0ge.mp b⟩)
    rw [hu, hv]
  · have hp := (rConjAlpha_pos_iff hα₁ hα₂).mp hu
    have hv : 0 < rConjAlpha α (v 0) (v 1) :=
      (rConjAlpha_pos_iff hα₁ hα₂).mpr ⟨h0p.mp hp.1, h1p.mp hp.2⟩
    rw [sign_pos hu, sign_pos hv]

/-- For every $\alpha \in (-1, 1]$, $R_\alpha$-disjunction is an R-function. -/
theorem isRFunction_rDisjAlpha {α : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1) :
    IsRFunction (fun v : Fin 2 → ℝ ↦ rDisjAlpha α (v 0) (v 1)) := by
  have h : (fun v : Fin 2 → ℝ ↦ rDisjAlpha α (v 0) (v 1)) =
      fun v ↦ -rConjAlpha α ((fun i (w : Fin 2 → ℝ) ↦ -w i) 0 v)
        ((fun i (w : Fin 2 → ℝ) ↦ -w i) 1 v) := by
    ext v; rw [neg_rConjAlpha, neg_neg, neg_neg]
  rw [h]
  exact ((isRFunction_rConjAlpha hα₁ hα₂).comp (g := fun i (w : Fin 2 → ℝ) ↦ -w i) fun i ↦
    IsRFunction.neg (f := fun w : Fin 2 → ℝ ↦ w i) ⟨fun s ↦ s i, fun _ ↦ rfl⟩).neg

/-- Smooth $R_p$-conjunction
$x \wedge_p^{\mathrm{sm}} y = \bigl(x + y - \sqrt{x^2 + y^2}\bigr)(x^2 + y^2)^{p/2}$. -/
noncomputable def rConjSmooth (p : ℕ) (x y : ℝ) : ℝ :=
  (x + y - √(x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) ^ ((p : ℝ) / 2)

/-- Definitional expansion of `PaperLib.Rvachev.rConjSmooth`. -/
theorem rConjSmooth_def (p : ℕ) (x y : ℝ) :
    rConjSmooth p x y = (x + y - √(x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) ^ ((p : ℝ) / 2) := by rfl

/-- Smooth $R_p$-disjunction
$x \vee_p^{\mathrm{sm}} y = \bigl(x + y + \sqrt{x^2 + y^2}\bigr)(x^2 + y^2)^{p/2}$. -/
noncomputable def rDisjSmooth (p : ℕ) (x y : ℝ) : ℝ :=
  (x + y + √(x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) ^ ((p : ℝ) / 2)

/-- Definitional expansion of `PaperLib.Rvachev.rDisjSmooth`. -/
theorem rDisjSmooth_def (p : ℕ) (x y : ℝ) :
    rDisjSmooth p x y = (x + y + √(x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) ^ ((p : ℝ) / 2) := by rfl

/-- Commutativity of smooth $R_p$-conjunction. -/
theorem rConjSmooth_comm (p : ℕ) (x y : ℝ) : rConjSmooth p x y = rConjSmooth p y x := by
  rw [rConjSmooth_def, rConjSmooth_def, add_comm x y, add_comm (x ^ 2) (y ^ 2)]

/-- Commutativity of smooth $R_p$-disjunction. -/
theorem rDisjSmooth_comm (p : ℕ) (x y : ℝ) : rDisjSmooth p x y = rDisjSmooth p y x := by
  rw [rDisjSmooth_def, rDisjSmooth_def, add_comm x y, add_comm (x ^ 2) (y ^ 2)]

/-- De Morgan duality for smooth $R_p$-conjunction. -/
theorem neg_rConjSmooth (p : ℕ) (x y : ℝ) : -rConjSmooth p x y = rDisjSmooth p (-x) (-y) := by
  rw [rConjSmooth_def, rDisjSmooth_def, neg_sq, neg_sq]; ring

/-- De Morgan duality for smooth $R_p$-disjunction. -/
theorem neg_rDisjSmooth (p : ℕ) (x y : ℝ) : -rDisjSmooth p x y = rConjSmooth p (-x) (-y) := by
  rw [rDisjSmooth_def, rConjSmooth_def, neg_sq, neg_sq]; ring

/-- Smooth $R_p$-conjunction has the exact same sign as $R_0$-conjunction everywhere. -/
theorem sign_rConjSmooth_eq_rConjAlpha_zero (p : ℕ) (x y : ℝ) :
    SignType.sign (rConjSmooth p x y) = SignType.sign (rConjAlpha 0 x y) := by
  have hr0 : rConjAlpha 0 x y = x + y - √(x ^ 2 + y ^ 2) := by simp [rConjAlpha_def]
  rw [rConjSmooth_def, hr0]
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy]
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    rw [sign_mul, sign_pos (Real.rpow_pos_of_pos hpos _), mul_one]

/-- Smooth $R_p$-disjunction has the exact same sign as $R_0$-disjunction everywhere. -/
theorem sign_rDisjSmooth_eq_rDisjAlpha_zero (p : ℕ) (x y : ℝ) :
    SignType.sign (rDisjSmooth p x y) = SignType.sign (rDisjAlpha 0 x y) := by
  have hr0 : rDisjAlpha 0 x y = x + y + √(x ^ 2 + y ^ 2) := by simp [rDisjAlpha_def]
  rw [rDisjSmooth_def, hr0]
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy]
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    rw [sign_mul, sign_pos (Real.rpow_pos_of_pos hpos _), mul_one]

/-- Every smooth $R_p$-conjunction is an R-function. -/
theorem isRFunction_rConjSmooth (p : ℕ) :
    IsRFunction (fun v : Fin 2 → ℝ ↦ rConjSmooth p (v 0) (v 1)) := by
  rcases isRFunction_rConjAlpha (α := 0) (by norm_num) (by norm_num) with ⟨S, hS⟩
  exact ⟨S, fun v ↦ (sign_rConjSmooth_eq_rConjAlpha_zero p (v 0) (v 1)).trans (hS v)⟩

/-- Every smooth $R_p$-disjunction is an R-function. -/
theorem isRFunction_rDisjSmooth (p : ℕ) :
    IsRFunction (fun v : Fin 2 → ℝ ↦ rDisjSmooth p (v 0) (v 1)) := by
  rcases isRFunction_rDisjAlpha (α := 0) (by norm_num) (by norm_num) with ⟨S, hS⟩
  exact ⟨S, fun v ↦ (sign_rDisjSmooth_eq_rDisjAlpha_zero p (v 0) (v 1)).trans (hS v)⟩

/-- The positive region $\Omega^+(\omega) = \{x \in X : \omega(x) > 0\}$. -/
def posRegion {X : Type*} (ω : X → ℝ) : Set X := {x | 0 < ω x}

/-- Definitional expansion of `PaperLib.Rvachev.posRegion`. -/
theorem posRegion_def {X : Type*} (ω : X → ℝ) : posRegion ω = {x | 0 < ω x} := by rfl

@[simp, grind =]
theorem mem_posRegion {X : Type*} {ω : X → ℝ} {x : X} : x ∈ posRegion ω ↔ 0 < ω x := by rfl

/-- Boolean correspondence: $R_\alpha$-conjunction implements intersection of positive regions. -/
theorem posRegion_rConjAlpha {X : Type*} {α : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1)
    (ω₁ ω₂ : X → ℝ) :
    posRegion (fun x ↦ rConjAlpha α (ω₁ x) (ω₂ x)) = posRegion ω₁ ∩ posRegion ω₂ :=
  Set.ext fun _ ↦ rConjAlpha_pos_iff hα₁ hα₂

/-- Boolean correspondence: $R_\alpha$-disjunction implements union of positive regions. -/
theorem posRegion_rDisjAlpha {X : Type*} {α : ℝ} (hα₁ : -1 < α) (hα₂ : α ≤ 1)
    (ω₁ ω₂ : X → ℝ) :
    posRegion (fun x ↦ rDisjAlpha α (ω₁ x) (ω₂ x)) = posRegion ω₁ ∪ posRegion ω₂ :=
  Set.ext fun _ ↦ rDisjAlpha_pos_iff hα₁ hα₂

/-- Negation maps the positive region to $\{x : \omega(x) < 0\}$. -/
theorem posRegion_neg {X : Type*} (ω : X → ℝ) :
    posRegion (fun x ↦ -ω x) = {x | ω x < 0} :=
  Set.ext fun _ ↦ neg_pos

end RFunctions

/-! ### Section 2: Normalized Approximate Distance Functions and Primitives -/

section ProductHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product-with-continuous-factor rule at a zero: if $\phi_1$ has Fréchet derivative $L$ at $x$
with $\phi_1(x) = 0$ and $\phi_2$ is continuous at $x$, then $\phi_1 \cdot \phi_2$ has Fréchet
derivative $\phi_2(x) \cdot L$ at $x$. -/
theorem hasFDerivAt_mul_of_eq_zero {φ₁ φ₂ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hφ₁ : HasFDerivAt φ₁ L x) (h0 : φ₁ x = 0) (hφ₂ : ContinuousAt φ₂ x) :
    HasFDerivAt (fun y ↦ φ₁ y * φ₂ y) (φ₂ x • L) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hφ₁ ⊢
  have hadd : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const_add x).continuousAt (x := (0 : E)).tendsto
  have ht : Tendsto (fun h : E ↦ φ₂ (x + h)) (𝓝 0) (𝓝 (φ₂ x)) := hφ₂.tendsto.comp hadd
  have h1 : (fun h : E ↦ φ₁ (x + h) - L h) =o[𝓝 0] (fun h : E ↦ ‖h‖) := by
    simpa [h0] using hφ₁.norm_right
  have h2 : (fun h : E ↦ φ₂ (x + h)) =O[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|φ₂ x| + 1) ?_
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ one_pos)] with h hh
    rw [Real.dist_eq] at hh
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    linarith [abs_sub_abs_le_abs_sub (φ₂ (x + h)) (φ₂ x)]
  have h3 : (fun h : E ↦ φ₂ (x + h) - φ₂ x) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using ht.sub_const (φ₂ x)
  have h4 : (fun h : E ↦ L h) =O[𝓝 0] (fun h : E ↦ ‖h‖) := (L.isBigO_id (𝓝 0)).norm_right
  have hA : (fun h : E ↦ (φ₁ (x + h) - L h) * φ₂ (x + h)) =o[𝓝 0] (fun h : E ↦ ‖h‖) := by
    simpa using h1.mul_isBigO h2
  have hB : (fun h : E ↦ L h * (φ₂ (x + h) - φ₂ x)) =o[𝓝 0] (fun h : E ↦ ‖h‖) := by
    simpa using h4.mul_isLittleO h3
  refine Asymptotics.isLittleO_norm_right.mp <|
    (hA.add hB).congr' (.of_forall fun h ↦ ?_) (.of_forall fun _ ↦ rfl)
  simp only [h0, zero_mul, sub_zero, smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_mul_of_eq_zero {φ₁ φ₂ : ℝ → ℝ} {d x : ℝ}
    (hφ₁ : HasDerivAt φ₁ d x) (h0 : φ₁ x = 0) (hφ₂ : ContinuousAt φ₂ x) :
    HasDerivAt (fun t ↦ φ₁ t * φ₂ t) (φ₂ x * d) x := by
  have h := hasFDerivAt_mul_of_eq_zero hφ₁.hasFDerivAt h0 hφ₂
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h using 1
  ext
  simp [mul_comm]

end ProductHelper

section ADFDefs

/-- The normal slice $\tau \mapsto \phi(x + \tau \nu)$ of $\phi$ at $x$ along $\nu$. -/
def normalSlice {E : Type*} [Add E] [SMul ℝ E] (φ : E → ℝ) (x ν : E) (τ : ℝ) : ℝ :=
  φ (x + τ • ν)

/-- Definitional expansion of `PaperLib.Rvachev.normalSlice`. -/
theorem normalSlice_def {E : Type*} [Add E] [SMul ℝ E] (φ : E → ℝ) (x ν : E) (τ : ℝ) :
    normalSlice φ x ν τ = φ (x + τ • ν) := by rfl

@[simp, grind =]
theorem normalSlice_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : E → ℝ) (x ν : E) :
    normalSlice φ x ν 0 = φ x := by simp [normalSlice_def]

private lemma continuousAt_normalSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x : E} (ν : E) (hφ : ContinuousAt φ x) :
    ContinuousAt (normalSlice φ x ν) 0 := by
  have hline : Tendsto (fun τ : ℝ ↦ x + τ • ν) (𝓝 0) (𝓝 x) := by
    have hcont : Continuous (fun τ : ℝ ↦ x + τ • ν) := by fun_prop
    simpa using hcont.continuousAt (x := (0 : ℝ)).tendsto
  have hfun : (fun τ : ℝ ↦ φ (x + τ • ν)) = normalSlice φ x ν :=
    funext fun τ ↦ (normalSlice_def φ x ν τ).symm
  simpa [ContinuousAt, Function.comp_def, hfun, normalSlice_zero] using hφ.tendsto.comp hline

/-- A function $\phi : E \to \mathbb{R}$ is a *first-order normalized approximate distance function*
at $(x, \nu)$ if $\phi(x) = 0$ and its normal slice has derivative $1$ at $0$. -/
def IsFirstOrderADFAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x ν : E) : Prop :=
  φ x = 0 ∧ HasDerivAt (normalSlice φ x ν) 1 0

/-- Definitional expansion of `PaperLib.Rvachev.IsFirstOrderADFAt`. -/
theorem isFirstOrderADFAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x ν : E) :
    IsFirstOrderADFAt φ x ν ↔ φ x = 0 ∧ HasDerivAt (normalSlice φ x ν) 1 0 := by rfl

/-- A function $\phi$ is a first-order normalized ADF on $\Gamma$ with inward normal field $\nu$
if it is first-order normalized at $(x, \nu(x))$ for every $x \in \Gamma$. -/
def IsFirstOrderADF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (Γ : Set E) (ν : E → E) : Prop :=
  ∀ x ∈ Γ, IsFirstOrderADFAt φ x (ν x)

/-- Definitional expansion of `PaperLib.Rvachev.IsFirstOrderADF`. -/
theorem isFirstOrderADF_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (Γ : Set E) (ν : E → E) :
    IsFirstOrderADF φ Γ ν ↔ ∀ x ∈ Γ, IsFirstOrderADFAt φ x (ν x) := by rfl

/-- A function $\phi : E \to \mathbb{R}$ is *$m$-th order normalized* at $(x, \nu)$ if
$\phi(x) = 0$, the first directional derivative along $\nu$ equals $1$, and for every
$2 \le k \le m$ the $(k - 1)$-st directional derivative along $\nu$ is differentiable at $0$ with
derivative $0$. -/
def IsNormalizedADFOrderAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (φ : E → ℝ) (x ν : E) : Prop :=
  φ x = 0 ∧ HasDerivAt (normalSlice φ x ν) 1 0 ∧
    ∀ k, 2 ≤ k → k ≤ m → HasDerivAt (iteratedDeriv (k - 1) (normalSlice φ x ν)) 0 0

/-- Definitional expansion of `PaperLib.Rvachev.IsNormalizedADFOrderAt`. -/
theorem isNormalizedADFOrderAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (φ : E → ℝ) (x ν : E) :
    IsNormalizedADFOrderAt m φ x ν ↔
      φ x = 0 ∧ HasDerivAt (normalSlice φ x ν) 1 0 ∧
        ∀ k, 2 ≤ k → k ≤ m →
          HasDerivAt (iteratedDeriv (k - 1) (normalSlice φ x ν)) 0 0 := by rfl

/-- Every $m$-th order normalized ADF at $(x, \nu)$ is first-order normalized at $(x, \nu)$. -/
theorem IsNormalizedADFOrderAt.isFirstOrderADFAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {φ : E → ℝ} {x ν : E} (h : IsNormalizedADFOrderAt m φ x ν) :
    IsFirstOrderADFAt φ x ν := ⟨h.1, h.2.1⟩

/-- Every $m$-th order normalized ADF has vanishing $k$-th iterated normal derivative at $0$ for
$2 \le k \le m$. -/
theorem IsNormalizedADFOrderAt.iteratedDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} {φ : E → ℝ} {x ν : E} (h : IsNormalizedADFOrderAt m φ x ν)
    (hk2 : 2 ≤ k) (hkm : k ≤ m) : iteratedDeriv k (normalSlice φ x ν) 0 = 0 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, iteratedDeriv_succ]
  exact (h.2.2 k hk2 hkm).deriv

/-- First-order normalization coincides with $m = 1$ normalization. -/
theorem isNormalizedADFOrderAt_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x ν : E) :
    IsNormalizedADFOrderAt 1 φ x ν ↔ IsFirstOrderADFAt φ x ν :=
  ⟨IsNormalizedADFOrderAt.isFirstOrderADFAt,
    fun ⟨h0, hd⟩ ↦ ⟨h0, hd, fun _ h2 h1 ↦ absurd (le_trans h2 h1) (by decide)⟩⟩

/-- A function $\phi$ is $m$-th order normalized on $\Gamma$ with inward normal field $\nu$. -/
def IsNormalizedADFOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (φ : E → ℝ) (Γ : Set E) (ν : E → E) : Prop :=
  ∀ x ∈ Γ, IsNormalizedADFOrderAt m φ x (ν x)

/-- Definitional expansion of `PaperLib.Rvachev.IsNormalizedADFOrder`. -/
theorem isNormalizedADFOrder_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (φ : E → ℝ) (Γ : Set E) (ν : E → E) :
    IsNormalizedADFOrder m φ Γ ν ↔ ∀ x ∈ Γ, IsNormalizedADFOrderAt m φ x (ν x) := by rfl

/-- If $\phi$ has Fréchet derivative $L$ at $x$, then its normal slice along $\nu$ has derivative
$L(\nu)$ at $0$. -/
theorem hasDerivAt_normalSlice_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x ν : E} (hφ : HasFDerivAt φ L x) :
    HasDerivAt (normalSlice φ x ν) (L ν) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
  have hx0 : x + (0 : ℝ) • ν = x := by simp
  exact (hx0.symm ▸ hφ).comp_hasDerivAt (0 : ℝ) hline

/-- If $\phi$ has gradient $g$ at $x$, then its normal slice along $\nu$ has derivative
$\langle g, \nu \rangle$ at $0$. -/
theorem hasDerivAt_normalSlice_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {g x ν : E}
    (hφ : HasGradientAt φ g x) :
    HasDerivAt (normalSlice φ x ν) ⟪g, ν⟫_ℝ 0 := by
  rw [hasGradientAt_iff_hasFDerivAt] at hφ
  simpa using hasDerivAt_normalSlice_of_hasFDerivAt (ν := ν) hφ

/-- A Fréchet differentiable function with $\phi(x) = 0$ and $D\phi(x)(\nu) = 1$ is first-order
normalized at $(x, \nu)$. -/
theorem isFirstOrderADFAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x ν : E} (h0 : φ x = 0) (hφ : HasFDerivAt φ L x)
    (hL : L ν = 1) : IsFirstOrderADFAt φ x ν :=
  ⟨h0, hL ▸ hasDerivAt_normalSlice_of_hasFDerivAt hφ⟩

/-- Positive witness: the affine signed distance $x \mapsto \langle \nu, x - x_0 \rangle$ with
$\|\nu\| = 1$ is $m$-th order normalized at $(x_0, \nu)$ for every $m \in \mathbb{N}$. -/
theorem isNormalizedADFOrderAt_inner_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℕ) (x₀ ν : E) (hν : ‖ν‖ = 1) :
    IsNormalizedADFOrderAt m (fun x ↦ ⟪ν, x - x₀⟫_ℝ) x₀ ν := by
  have hslice : normalSlice (fun x ↦ ⟪ν, x - x₀⟫_ℝ) x₀ ν = id := by
    ext τ; simp [normalSlice_def, inner_smul_right, hν]
  refine ⟨by simp, hslice ▸ hasDerivAt_id 0, fun k hk _ ↦ ?_⟩
  rw [hslice]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have h1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by
    ext t; rw [iteratedDeriv_one]; exact (hasDerivAt_id t).deriv
  have hrec : ∀ j : ℕ, iteratedDeriv (j + 2) (id : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := by
    intro j; induction j with
    | zero => ext t; rw [iteratedDeriv_succ, h1, deriv_const]
    | succ j ih => ext t; rw [iteratedDeriv_succ, ih, deriv_const]
  cases n with
  | zero =>
    simpa [h1] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ n =>
    have hprev : iteratedDeriv (n + 2) (id : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := hrec n
    simpa [hprev] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- Sharpness witness for the differentiability guard in `IsNormalizedADFOrderAt`:
$t \mapsto t + t |t|$ is first-order normalized at $(0, 1)$, yet is not second-order normalized
because its first derivative $t \mapsto 1 + 2 |t|$ is not differentiable at $0$. -/
theorem isFirstOrderADFAt_add_mul_abs :
    IsFirstOrderADFAt (fun t : ℝ ↦ t + t * |t|) (0 : ℝ) (1 : ℝ) := by
  have hslice : normalSlice (fun t : ℝ ↦ t + t * |t|) (0 : ℝ) (1 : ℝ) =
      fun t : ℝ ↦ t + t * |t| := by
    ext t; simp [normalSlice_def]
  refine ⟨by simp, ?_⟩
  rw [hslice, hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ t : ℝ, t ≠ 0 →
      t⁻¹ • (0 + t + (0 + t) * |0 + t| - (0 + 0 * |(0 : ℝ)|)) = 1 + |t| := by
    intro t ht; simp [smul_eq_mul]; field_simp [ht]
  have hlim : Tendsto (fun t : ℝ ↦ 1 + |t|) (𝓝[≠] 0) (𝓝 (1 + |(0 : ℝ)|)) :=
    (continuous_const.add continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [abs_zero, add_zero] at hlim
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hslope t ht).symm)

/-- Negative witness: $t \mapsto t + t |t|$ fails `IsNormalizedADFOrderAt 2` at $(0, 1)$ despite
being first-order normalized. -/
theorem not_isNormalizedADFOrderAt_two_add_mul_abs :
    ¬ IsNormalizedADFOrderAt 2 (fun t : ℝ ↦ t + t * |t|) (0 : ℝ) (1 : ℝ) := by
  intro h
  have hd2 := h.2.2 2 le_rfl le_rfl
  have hslice : normalSlice (fun t : ℝ ↦ t + t * |t|) (0 : ℝ) (1 : ℝ) =
      fun t : ℝ ↦ t + t * |t| := by
    ext t; simp [normalSlice_def]
  rw [hslice, iteratedDeriv_one] at hd2
  have hderiv : deriv (fun t : ℝ ↦ t + t * |t|) = fun t : ℝ ↦ 1 + 2 * |t| := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ s + s * |s|) =ᶠ[𝓝 t] fun s : ℝ ↦ s - s ^ 2 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        rw [abs_of_neg hs]; ring
      have hhas : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
        simpa [Pi.sub_def] using (hasDerivAt_id' t).sub (hasDerivAt_pow 2 t)
      rw [(hhas.congr_of_eventuallyEq hev).deriv, abs_of_neg ht]; ring
    · have h0 := isFirstOrderADFAt_add_mul_abs.2
      rw [hslice] at h0
      simpa [abs_zero] using h0.deriv
    · have hev : (fun s : ℝ ↦ s + s * |s|) =ᶠ[𝓝 t] fun s : ℝ ↦ s + s ^ 2 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [abs_of_pos hs]; ring
      have hhas : HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t := by
        simpa [Pi.add_def] using (hasDerivAt_id' t).add (hasDerivAt_pow 2 t)
      rw [(hhas.congr_of_eventuallyEq hev).deriv, abs_of_pos ht]
  rw [hderiv] at hd2
  have hright0 : Tendsto (slope (fun t : ℝ ↦ 1 + 2 * |t|) 0) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  have hright2 : Tendsto (slope (fun t : ℝ ↦ 1 + 2 * |t|) 0) (𝓝[>] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, sub_zero, abs_zero, mul_zero, add_zero, add_sub_cancel_left,
      abs_of_pos ht]
    field_simp [ht.ne']
  have h02 : (0 : ℝ) = 2 := tendsto_nhds_unique hright0 hright2
  norm_num at h02

/-- Negative witness: $x \mapsto 2 \langle \nu, x - x_0 \rangle$ with $\|\nu\| = 1$ is not
first-order normalized at $(x_0, \nu)$. -/
theorem not_isFirstOrderADFAt_two_mul_inner_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ ν : E) (hν : ‖ν‖ = 1) :
    ¬ IsFirstOrderADFAt (fun x ↦ 2 * ⟪ν, x - x₀⟫_ℝ) x₀ ν := by
  rintro ⟨_, hd⟩
  have hslice : normalSlice (fun x ↦ 2 * ⟪ν, x - x₀⟫_ℝ) x₀ ν = fun τ ↦ 2 * τ := by
    ext τ; simp [normalSlice_def, inner_smul_right, hν]
  rw [hslice] at hd
  have h12 : (1 : ℝ) = 2 := hd.unique (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
  norm_num at h12

end ADFDefs

section SphereADF

/-- The sphere approximate distance function
$\phi_{R, x_c}(x) = \frac{R^2 - \|x - x_c\|^2}{2R}$ on $\mathbb{R}^d$. -/
noncomputable def sphereADF {d : ℕ} (R : ℝ) (xc x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (R ^ 2 - ‖x - xc‖ ^ 2) / (2 * R)

/-- Definitional expansion of `PaperLib.Rvachev.sphereADF`. -/
theorem sphereADF_def {d : ℕ} (R : ℝ) (xc x : EuclideanSpace ℝ (Fin d)) :
    sphereADF R xc x = (R ^ 2 - ‖x - xc‖ ^ 2) / (2 * R) := by rfl

/-- The sphere ADF is positive precisely on the open ball $\|x - x_c\| < R$ when $R > 0$. -/
theorem sphereADF_pos_iff {d : ℕ} {R : ℝ} {xc x : EuclideanSpace ℝ (Fin d)} (hR : 0 < R) :
    0 < sphereADF R xc x ↔ ‖x - xc‖ < R := by
  rw [sphereADF_def, div_pos_iff_of_pos_right (by linarith : 0 < 2 * R), sub_pos]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - xc)], fun h ↦ by nlinarith [norm_nonneg (x - xc)]⟩

/-- The sphere ADF vanishes precisely on the sphere $\|x - x_c\| = R$ when $R > 0$. -/
theorem sphereADF_eq_zero_iff {d : ℕ} {R : ℝ} {xc x : EuclideanSpace ℝ (Fin d)} (hR : 0 < R) :
    sphereADF R xc x = 0 ↔ ‖x - xc‖ = R := by
  rw [sphereADF_def, div_eq_zero_iff, or_iff_left (by linarith : 2 * R ≠ 0), sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (x - xc)], fun h ↦ by rw [h]⟩

/-- The sphere ADF has gradient $-R^{-1}(x - x_c)$ everywhere when $R \ne 0$. -/
theorem hasGradientAt_sphereADF {d : ℕ} {R : ℝ} (hR : R ≠ 0)
    (xc x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sphereADF R xc) (-R⁻¹ • (x - xc)) x := by
  have hprof : HasDerivAt (fun u : ℝ ↦ (R ^ 2 - u) / (2 * R)) (-1 / (2 * R)) (‖x - xc‖ ^ 2) := by
    simpa using ((hasDerivAt_const (‖x - xc‖ ^ 2) (R ^ 2)).sub (hasDerivAt_id _)).div_const (2 * R)
  have hgrad := HasDerivAt.comp_hasGradientAt
    (f := fun u : ℝ ↦ (R ^ 2 - u) / (2 * R))
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xc‖ ^ 2)
    hprof (TauCeti.hasGradientAt_norm_sq_sub xc x)
  have heq : ((-1 / (2 * R)) • ((2 : ℝ) • (x - xc))) = (-R⁻¹ • (x - xc)) := by
    rw [smul_smul]; congr 1; field_simp [hR]
  have hfun : (fun u : ℝ ↦ (R ^ 2 - u) / (2 * R)) ∘
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xc‖ ^ 2) = sphereADF R xc :=
    funext fun y ↦ (sphereADF_def R xc y).symm
  rwa [hfun, heq] at hgrad

/-- The sphere ADF is first-order normalized at every sphere point $\|x - x_c\| = R$ ($R > 0$)
with inward unit normal $-R^{-1}(x - x_c)$. -/
theorem isFirstOrderADFAt_sphereADF {d : ℕ} {R : ℝ} {xc x : EuclideanSpace ℝ (Fin d)}
    (hR : 0 < R) (hx : ‖x - xc‖ = R) :
    IsFirstOrderADFAt (sphereADF R xc) x (-R⁻¹ • (x - xc)) := by
  refine ⟨(sphereADF_eq_zero_iff hR).mpr hx, ?_⟩
  have hgrad := hasDerivAt_normalSlice_of_hasGradientAt (ν := -R⁻¹ • (x - xc))
    (hasGradientAt_sphereADF hR.ne' xc x)
  have hinner : ⟪-R⁻¹ • (x - xc), -R⁻¹ • (x - xc)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hR), hx, inv_mul_cancel₀ hR.ne', one_pow]
  rwa [hinner] at hgrad

/-- The sphere ADF is first-order normalized on the entire sphere $\{x : \|x - x_c\| = R\}$. -/
theorem isFirstOrderADF_sphereADF {d : ℕ} {R : ℝ} (hR : 0 < R) (xc : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderADF (sphereADF R xc) {x | ‖x - xc‖ = R} (fun x ↦ -R⁻¹ • (x - xc)) :=
  fun _ hx ↦ isFirstOrderADFAt_sphereADF hR hx

end SphereADF

section ImplicitADF

/-- Algebraic implicit-curve normalization kernel $(w, g) \mapsto w / \sqrt{w^2 + g^2}$. -/
noncomputable def implicitCurveADF (w g : ℝ) : ℝ := w / √(w ^ 2 + g ^ 2)

/-- Definitional expansion of `PaperLib.Rvachev.implicitCurveADF`. -/
theorem implicitCurveADF_def (w g : ℝ) : implicitCurveADF w g = w / √(w ^ 2 + g ^ 2) := by rfl

@[simp, grind =]
theorem implicitCurveADF_zero_left (g : ℝ) : implicitCurveADF 0 g = 0 := by
  simp [implicitCurveADF_def]

/-- First-order normalized implicit function
$\phi_\omega(x) = \omega(x) / \sqrt{\omega(x)^2 + \|\nabla \omega(x)\|^2}$ on a real Hilbert
space $E$. -/
noncomputable def implicitADF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ω : E → ℝ) (x : E) : ℝ :=
  implicitCurveADF (ω x) ‖∇ ω x‖

/-- Definitional expansion of `PaperLib.Rvachev.implicitADF`. -/
theorem implicitADF_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ω : E → ℝ) (x : E) :
    implicitADF ω x = implicitCurveADF (ω x) ‖∇ ω x‖ := by rfl

/-- If $\omega$ is differentiable at $x$ with $\omega(x) = 0$, $\nabla \omega(x) \ne 0$, and
$\nabla \omega$ continuous at $x$, then `implicitADF ω` has Fréchet derivative
$\|\nabla \omega(x)\|^{-1} D\omega(x)$ at $x$. -/
theorem hasFDerivAt_implicitADF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ω : E → ℝ} {x : E} (hω : DifferentiableAt ℝ ω x) (h0 : ω x = 0)
    (hg : ∇ ω x ≠ 0) (hcont : ContinuousAt (∇ ω) x) :
    HasFDerivAt (implicitADF ω) (‖∇ ω x‖⁻¹ • fderiv ℝ ω x) x := by
  let q : E → ℝ := fun y ↦ (√(ω y ^ 2 + ‖∇ ω y‖ ^ 2))⁻¹
  have hqx : q x = ‖∇ ω x‖⁻¹ := by simp [q, h0, Real.sqrt_sq (norm_nonneg _)]
  have hqcont : ContinuousAt q x := by
    have hne : √(ω x ^ 2 + ‖∇ ω x‖ ^ 2) ≠ 0 := by
      rw [h0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
      exact norm_ne_zero_iff.mpr hg
    exact (((hω.continuousAt.pow 2).add (hcont.norm.pow 2)).sqrt).inv₀ hne
  have hmul := hasFDerivAt_mul_of_eq_zero hω.hasFDerivAt h0 hqcont
  rw [hqx] at hmul
  exact hmul.congr_of_eventuallyEq (.of_forall fun y ↦ by
    simp [implicitADF_def, implicitCurveADF_def, q, div_eq_mul_inv])

/-- On a real Hilbert space, `implicitADF ω` is first-order normalized at
$(x, \|\nabla \omega(x)\|^{-1} \nabla \omega(x))$ whenever $\omega$ is differentiable at $x$,
$\omega(x) = 0$, $\nabla \omega(x) \ne 0$, and $\nabla \omega$ is continuous at $x$. -/
theorem isFirstOrderADFAt_implicitADF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ω : E → ℝ} {x : E} (hω : DifferentiableAt ℝ ω x) (h0 : ω x = 0)
    (hg : ∇ ω x ≠ 0) (hcont : ContinuousAt (∇ ω) x) :
    IsFirstOrderADFAt (implicitADF ω) x (‖∇ ω x‖⁻¹ • ∇ ω x) := by
  refine isFirstOrderADFAt_of_hasFDerivAt (by simp [implicitADF_def, h0])
    (hasFDerivAt_implicitADF hω h0 hg hcont) ?_
  have hng : ‖∇ ω x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hgr := hω.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hgr
  have hf : fderiv ℝ ω x (∇ ω x) = ‖∇ ω x‖ ^ 2 := by
    rw [hgr.fderiv, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  simp only [smul_apply, smul_eq_mul, map_smul, hf]
  field_simp [hng]

end ImplicitADF

section PlanarSegmentADF

open EuclideanGeometry

/-- Signed distance from $x$ to the line through $p_1, p_2 \in \mathbb{R}^2$, defined via the
canonical planar area form: $f(x) = \det(x - p_1, p_2 - p_1) / \|p_2 - p_1\|$. -/
noncomputable def lineSignedDist (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stdPlaneOrientation.areaForm (x - p₁) (p₂ - p₁) / ‖p₂ - p₁‖

/-- Definitional expansion of `PaperLib.Rvachev.lineSignedDist`. -/
theorem lineSignedDist_def (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) :
    lineSignedDist p₁ p₂ x = stdPlaneOrientation.areaForm (x - p₁) (p₂ - p₁) / ‖p₂ - p₁‖ := by rfl

/-- Trimming disk function $t(x) = \bigl((L/2)^2 - \|x - x_c\|^2\bigr) / L$ for the planar segment
$\overline{p_1 p_2}$ with length $L = \|p_2 - p_1\|$ and midpoint $x_c = \frac{1}{2}(p_1 + p_2)$. -/
noncomputable def segmentTrim (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((‖p₂ - p₁‖ / 2) ^ 2 - ‖x - (2⁻¹ : ℝ) • (p₁ + p₂)‖ ^ 2) / ‖p₂ - p₁‖

/-- Definitional expansion of `PaperLib.Rvachev.segmentTrim`. -/
theorem segmentTrim_def (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) :
    segmentTrim p₁ p₂ x =
      ((‖p₂ - p₁‖ / 2) ^ 2 - ‖x - (2⁻¹ : ℝ) • (p₁ + p₂)‖ ^ 2) / ‖p₂ - p₁‖ := by rfl

/-- Auxiliary Biswas--Shapiro function $\psi(x) = \sqrt{t(x)^2 + f(x)^4}$. -/
noncomputable def segmentAuxPhi (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(segmentTrim p₁ p₂ x ^ 2 + lineSignedDist p₁ p₂ x ^ 4)

/-- Definitional expansion of `PaperLib.Rvachev.segmentAuxPhi`. -/
theorem segmentAuxPhi_def (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) :
    segmentAuxPhi p₁ p₂ x = √(segmentTrim p₁ p₂ x ^ 2 + lineSignedDist p₁ p₂ x ^ 4) := by rfl

/-- The Biswas--Shapiro line-segment approximate distance function on $\mathbb{R}^2$:
$\phi_{\overline{p_1 p_2}}(x) = \sqrt{f(x)^2 + \frac{1}{4}(\psi(x) - t(x))^2}$. -/
noncomputable def planarSegmentADF (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(lineSignedDist p₁ p₂ x ^ 2 + (segmentAuxPhi p₁ p₂ x - segmentTrim p₁ p₂ x) ^ 2 / 4)

/-- Definitional expansion of `PaperLib.Rvachev.planarSegmentADF`. -/
theorem planarSegmentADF_def (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) :
    planarSegmentADF p₁ p₂ x =
      √(lineSignedDist p₁ p₂ x ^ 2 +
        (segmentAuxPhi p₁ p₂ x - segmentTrim p₁ p₂ x) ^ 2 / 4) := by rfl

/-- Unit normal vector to the oriented planar segment $\overline{p_1 p_2}$ pointing in the
direction of increasing `lineSignedDist`. -/
noncomputable def segmentUnitNormal (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((p₂ - p₁) 1) / ‖p₂ - p₁‖, -((p₂ - p₁) 0) / ‖p₂ - p₁‖]

/-- Definitional expansion of `PaperLib.Rvachev.segmentUnitNormal`. -/
theorem segmentUnitNormal_def (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    segmentUnitNormal p₁ p₂ =
      WithLp.toLp 2 ![((p₂ - p₁) 1) / ‖p₂ - p₁‖, -((p₂ - p₁) 0) / ‖p₂ - p₁‖] := by rfl

private lemma norm_sq_euclideanFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- For distinct endpoints $p_1 \ne p_2$, `segmentUnitNormal p₁ p₂` has unit Euclidean norm. -/
theorem norm_segmentUnitNormal {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hne : p₁ ≠ p₂) :
    ‖segmentUnitNormal p₁ p₂‖ = 1 := by
  have hL : 0 < ‖p₂ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hsq : ‖segmentUnitNormal p₁ p₂‖ ^ 2 = 1 := by
    rw [norm_sq_euclideanFin2, segmentUnitNormal_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hLsq := norm_sq_euclideanFin2 (p₂ - p₁)
    field_simp [hL.ne']; linarith
  nlinarith [norm_nonneg (segmentUnitNormal p₁ p₂)]

/-- The Biswas--Shapiro planar line-segment ADF is everywhere nonnegative. -/
theorem planarSegmentADF_nonneg (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planarSegmentADF p₁ p₂ x := Real.sqrt_nonneg _

/-- The Biswas--Shapiro planar line-segment ADF vanishes if and only if $f(x) = 0$ and
$t(x) \ge 0$. -/
theorem planarSegmentADF_eq_zero_iff (p₁ p₂ x : EuclideanSpace ℝ (Fin 2)) :
    planarSegmentADF p₁ p₂ x = 0 ↔
      lineSignedDist p₁ p₂ x = 0 ∧ 0 ≤ segmentTrim p₁ p₂ x := by
  rw [planarSegmentADF_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have hf : lineSignedDist p₁ p₂ x = 0 := by
      nlinarith [sq_nonneg (lineSignedDist p₁ p₂ x),
        sq_nonneg (segmentAuxPhi p₁ p₂ x - segmentTrim p₁ p₂ x)]
    have hψ : segmentAuxPhi p₁ p₂ x = segmentTrim p₁ p₂ x := by
      nlinarith [sq_nonneg (lineSignedDist p₁ p₂ x),
        sq_nonneg (segmentAuxPhi p₁ p₂ x - segmentTrim p₁ p₂ x)]
    rw [segmentAuxPhi_def, hf] at hψ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs] at hψ
    exact ⟨hf, abs_eq_self.mp hψ⟩
  · rintro ⟨hf, ht⟩
    rw [segmentAuxPhi_def, hf]
    simp [Real.sqrt_sq ht]

/-- For distinct endpoints $p_1 \ne p_2$, `planarSegmentADF p₁ p₂ x = 0` if and only if $x$ lies on
the closed line segment $\overline{p_1 p_2}$. -/
theorem planarSegmentADF_eq_zero_iff_mem_segment {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSegmentADF p₁ p₂ x = 0 ↔ x ∈ segment ℝ p₁ p₂ := by
  rw [planarSegmentADF_eq_zero_iff]
  set u := p₂ - p₁ with hu_def
  have hL : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hLsq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := norm_sq_euclideanFin2 u
  have hcol : lineSignedDist p₁ p₂ x = 0 ↔ ∃ s : ℝ, x - p₁ = s • u := by
    rw [lineSignedDist_def, div_eq_zero_iff, or_iff_left hL.ne',
      stdPlaneOrientation_areaForm_apply]
    constructor
    · intro hdet
      rw [← hu_def] at hdet
      refine ⟨((x - p₁) 0 * u 0 + (x - p₁) 1 * u 1) / ‖u‖ ^ 2, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        field_simp [hL.ne']
        linear_combination (x - p₁) 0 * hLsq + u 1 * hdet
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        field_simp [hL.ne']
        linear_combination (x - p₁) 1 * hLsq - u 0 * hdet
    · rintro ⟨s, hs⟩
      have h0 : (x - p₁) 0 = s * u 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
      have h1 : (x - p₁) 1 = s * u 1 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
      rw [h0, h1, ← hu_def]; ring
  rw [hcol]
  constructor
  · rintro ⟨⟨s, hs⟩, ht⟩
    have hx : x = p₁ + s • u := eq_add_of_sub_eq' hs
    have hmid : x - (2⁻¹ : ℝ) • (p₁ + p₂) = (s - 2⁻¹) • u := by
      rw [hx, hu_def]; ext i; fin_cases i <;> simp <;> ring
    rw [segmentTrim_def, ← hu_def, div_nonneg_iff] at ht
    have hnum : 0 ≤ (‖u‖ / 2) ^ 2 - ‖x - (2⁻¹ : ℝ) • (p₁ + p₂)‖ ^ 2 := by
      rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    rw [hmid, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hnum
    have hsb : (s - 2⁻¹) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hL]
    refine ⟨1 - s, s, by nlinarith, by nlinarith, by ring, ?_⟩
    rw [hx, hu_def]; ext i; fin_cases i <;> simp <;> ring
  · rintro ⟨a, b, ha, hb, hab, hcomb⟩
    have ha_eq : a = 1 - b := by linarith
    have hs : x - p₁ = b • u := by
      rw [← hcomb, ha_eq, hu_def]; ext i; fin_cases i <;> simp <;> ring
    have hmid : x - (2⁻¹ : ℝ) • (p₁ + p₂) = (b - 2⁻¹) • u := by
      rw [← hcomb, ha_eq, hu_def]; ext i; fin_cases i <;> simp <;> ring
    refine ⟨⟨b, hs⟩, ?_⟩
    rw [segmentTrim_def, div_nonneg_iff]
    left
    refine ⟨?_, hL.le⟩
    rw [hmid, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have : (b - 2⁻¹) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖u‖]

private lemma lineSignedDist_add_smul_normal {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) (τ : ℝ) :
    lineSignedDist p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) = lineSignedDist p₁ p₂ x + τ := by
  have hL : 0 < ‖p₂ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hLsq : ‖p₂ - p₁‖ ^ 2 = (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 := by
    simpa [PiLp.sub_apply] using norm_sq_euclideanFin2 (p₂ - p₁)
  rw [lineSignedDist_def, lineSignedDist_def, stdPlaneOrientation_areaForm_apply,
    stdPlaneOrientation_areaForm_apply, segmentUnitNormal_def]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hL.ne']
  linear_combination -τ * hLsq

private lemma segmentTrim_add_smul_normal {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) (hf : lineSignedDist p₁ p₂ x = 0) (τ : ℝ) :
    segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) =
      segmentTrim p₁ p₂ x - τ ^ 2 / ‖p₂ - p₁‖ := by
  set u := p₂ - p₁ with hu_def
  have hL : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [lineSignedDist_def, div_eq_zero_iff, or_iff_left hL.ne',
    stdPlaneOrientation_areaForm_apply, ← hu_def] at hf
  have hdot : ⟪x - (2⁻¹ : ℝ) • (p₁ + p₂), segmentUnitNormal p₁ p₂⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, segmentUnitNormal_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← hu_def]
    rw [show x 0 - 2⁻¹ * (p₁ 0 + p₂ 0) = (x - p₁) 0 - 2⁻¹ * u 0 by simp [hu_def]; ring,
      show x 1 - 2⁻¹ * (p₁ 1 + p₂ 1) = (x - p₁) 1 - 2⁻¹ * u 1 by simp [hu_def]; ring]
    field_simp [hL.ne']
    linear_combination 2 * hf
  have hnorm : ‖x + τ • segmentUnitNormal p₁ p₂ - (2⁻¹ : ℝ) • (p₁ + p₂)‖ ^ 2 =
      ‖x - (2⁻¹ : ℝ) • (p₁ + p₂)‖ ^ 2 + τ ^ 2 := by
    have hre : x + τ • segmentUnitNormal p₁ p₂ - (2⁻¹ : ℝ) • (p₁ + p₂) =
        (x - (2⁻¹ : ℝ) • (p₁ + p₂)) + τ • segmentUnitNormal p₁ p₂ := by abel
    rw [hre, norm_add_sq_real, inner_smul_right, hdot, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, norm_segmentUnitNormal hne, mul_one, sq_abs]
  rw [segmentTrim_def, segmentTrim_def, hnorm]; ring

private lemma tendsto_segmentAux_ratio {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)} (hne : p₁ ≠ p₂)
    (hf : lineSignedDist p₁ p₂ x = 0) (ht : 0 < segmentTrim p₁ p₂ x) :
    Tendsto (fun τ : ℝ ↦
      (segmentAuxPhi p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) -
        segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) / (2 * τ)) (𝓝[≠] 0) (𝓝 0) := by
  set n := segmentUnitNormal p₁ p₂
  set t₀ := segmentTrim p₁ p₂ x
  set L := ‖p₂ - p₁‖
  have ht_cont : Continuous (fun τ : ℝ ↦ t₀ - τ ^ 2 / L) := by fun_prop
  have hψ_cont : Continuous (fun τ : ℝ ↦ √((t₀ - τ ^ 2 / L) ^ 2 + τ ^ 4)) := by fun_prop
  have hdenom_ne :
      2 * (√((t₀ - (0 : ℝ) ^ 2 / L) ^ 2 + (0 : ℝ) ^ 4) + (t₀ - (0 : ℝ) ^ 2 / L)) ≠ 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero, Real.sqrt_sq ht.le]
    linarith
  have hlim : Tendsto (fun τ : ℝ ↦
      τ ^ 3 / (2 * (√((t₀ - τ ^ 2 / L) ^ 2 + τ ^ 4) + (t₀ - τ ^ 2 / L)))) (𝓝 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ 3 /
        (2 * (√((t₀ - (0 : ℝ) ^ 2 / L) ^ 2 + (0 : ℝ) ^ 4) + (t₀ - (0 : ℝ) ^ 2 / L))) = 0 := by simp
    conv_rhs => rw [← h0]
    exact ((continuous_pow 3).continuousAt (x := (0 : ℝ)) |>.div
      (((hψ_cont.add ht_cont).continuousAt (x := (0 : ℝ))).const_mul 2) hdenom_ne).tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < t₀ - τ ^ 2 / L :=
    (ht_cont.continuousAt (x := (0 : ℝ))).eventually (Ioi_mem_nhds (by simpa using ht))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ hτpos hτne
  rw [segmentAuxPhi_def, lineSignedDist_add_smul_normal hne, hf, zero_add,
    segmentTrim_add_smul_normal hne hf]
  set tτ := t₀ - τ ^ 2 / L
  have hsum_pos : 0 < √(tτ ^ 2 + τ ^ 4) + tτ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hτpos
  have hrat : √(tτ ^ 2 + τ ^ 4) - tτ = τ ^ 4 / (√(tτ ^ 2 + τ ^ 4) + tτ) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ tτ ^ 2 + τ ^ 4)]
  rw [hrat]; field_simp [hτne, hsum_pos.ne']

/-- At an interior point of $\overline{p_1 p_2}$ ($f(x) = 0$ and $t(x) > 0$), the Biswas--Shapiro
line-segment ADF has right normal derivative $+1$ along `segmentUnitNormal p₁ p₂`. -/
theorem hasDerivWithinAt_Ici_planarSegmentADF {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) (hf : lineSignedDist p₁ p₂ x = 0) (ht : 0 < segmentTrim p₁ p₂ x) :
    HasDerivWithinAt (normalSlice (planarSegmentADF p₁ p₂) x (segmentUnitNormal p₁ p₂))
      1 (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm]]
  have h0 : normalSlice (planarSegmentADF p₁ p₂) x (segmentUnitNormal p₁ p₂) 0 = 0 := by
    rw [normalSlice_zero, (planarSegmentADF_eq_zero_iff p₁ p₂ x).mpr ⟨hf, ht.le⟩]
  have hrat := (tendsto_segmentAux_ratio hne hf ht).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ h ↦ ne_of_gt h))
  have hlim : Tendsto (fun τ : ℝ ↦ √(1 + ((segmentAuxPhi p₁ p₂
      (x + τ • segmentUnitNormal p₁ p₂) - segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) /
        (2 * τ)) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add (hrat.pow 2)).sqrt
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [slope_def_field, h0, sub_zero, sub_zero, normalSlice_def, planarSegmentADF_def,
    lineSignedDist_add_smul_normal hne, hf, zero_add,
    show √(τ ^ 2 + (segmentAuxPhi p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) -
      segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) ^ 2 / 4) / τ =
      √((τ ^ 2 + (segmentAuxPhi p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) -
        segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) ^ 2 / 4) / τ ^ 2) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hτ.le]]
  congr 1; field_simp [hτ.ne']; ring

/-- At an interior point of $\overline{p_1 p_2}$ ($f(x) = 0$ and $t(x) > 0$), the Biswas--Shapiro
line-segment ADF has left normal derivative $-1$ along `segmentUnitNormal p₁ p₂`. -/
theorem hasDerivWithinAt_Iic_planarSegmentADF {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) (hf : lineSignedDist p₁ p₂ x = 0) (ht : 0 < segmentTrim p₁ p₂ x) :
    HasDerivWithinAt (normalSlice (planarSegmentADF p₁ p₂) x (segmentUnitNormal p₁ p₂))
      (-1) (Set.Iic 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Iic (0 : ℝ) \ {0} = Set.Iio 0 by ext t; simp [lt_iff_le_and_ne]]
  have h0 : normalSlice (planarSegmentADF p₁ p₂) x (segmentUnitNormal p₁ p₂) 0 = 0 := by
    rw [normalSlice_zero, (planarSegmentADF_eq_zero_iff p₁ p₂ x).mpr ⟨hf, ht.le⟩]
  have hrat := (tendsto_segmentAux_ratio hne hf ht).mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ h ↦ ne_of_lt h))
  have hlim : Tendsto (fun τ : ℝ ↦ -√(1 + ((segmentAuxPhi p₁ p₂
      (x + τ • segmentUnitNormal p₁ p₂) - segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) /
        (2 * τ)) ^ 2)) (𝓝[<] 0) (𝓝 (-1)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add (hrat.pow 2)).sqrt).neg
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 0)
  rw [slope_def_field, h0, sub_zero, sub_zero, normalSlice_def, planarSegmentADF_def,
    lineSignedDist_add_smul_normal hne, hf, zero_add,
    show √(τ ^ 2 + (segmentAuxPhi p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) -
      segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) ^ 2 / 4) / τ =
      -√((τ ^ 2 + (segmentAuxPhi p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂) -
        segmentTrim p₁ p₂ (x + τ • segmentUnitNormal p₁ p₂)) ^ 2 / 4) / τ ^ 2) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_neg hτ]; ring]
  congr 2
  rw [add_div, div_self (pow_ne_zero 2 hτ.ne)]
  field_simp [hτ.ne]
  ring

end PlanarSegmentADF

/-! ### Section 3: R-Equivalence and R-Conjunction Joining -/

section REquivalence

/-- Binary R-equivalence of order $m$: $a \sim_m b = a b / (|a|^m + |b|^m)^{1/m}$. -/
noncomputable def rEquiv2 (m a b : ℝ) : ℝ := (a * b) / (|a| ^ m + |b| ^ m) ^ (1 / m)

/-- Definitional expansion of `PaperLib.Rvachev.rEquiv2`. -/
theorem rEquiv2_def (m a b : ℝ) :
    rEquiv2 m a b = (a * b) / (|a| ^ m + |b| ^ m) ^ (1 / m) := by rfl

/-- First-order binary R-equivalence $a \sim_1 b = \frac{ab}{a + b}$. -/
noncomputable def rEquiv2One (a b : ℝ) : ℝ := (a * b) / (a + b)

/-- Definitional expansion of `PaperLib.Rvachev.rEquiv2One`. -/
theorem rEquiv2One_def (a b : ℝ) : rEquiv2One a b = (a * b) / (a + b) := by rfl

/-- $n$-ary R-equivalence of order $m$, continuously extended by $0$ whenever some $\phi_i = 0$
and otherwise equal to $\bigl(\sum_{i \in s} \phi_i^{-m}\bigr)^{-1/m}$. -/
noncomputable def rEquivN {ι : Type*} (s : Finset ι) (m : ℝ) (φ : ι → ℝ) : ℝ :=
  @ite ℝ (∃ i ∈ s, φ i = 0) (Classical.propDecidable _) 0
    ((∑ i ∈ s, (φ i) ^ (-m)) ^ (-1 / m))

/-- Definitional expansion of `PaperLib.Rvachev.rEquivN`. -/
theorem rEquivN_def {ι : Type*} (s : Finset ι) (m : ℝ) (φ : ι → ℝ) :
    rEquivN s m φ =
      @ite ℝ (∃ i ∈ s, φ i = 0) (Classical.propDecidable _) 0
        ((∑ i ∈ s, (φ i) ^ (-m)) ^ (-1 / m)) := by rfl

/-- $n$-ary R-equivalence vanishes whenever any component in `s` vanishes. -/
theorem rEquivN_eq_zero_of_exists {ι : Type*} {s : Finset ι} {m : ℝ} {φ : ι → ℝ}
    (h : ∃ i ∈ s, φ i = 0) : rEquivN s m φ = 0 := by
  simp [rEquivN_def, h]

/-- When every component in `s` is nonzero, `rEquivN` evaluates to the inverse power mean. -/
theorem rEquivN_eq_rpow_sum {ι : Type*} {s : Finset ι} {m : ℝ} {φ : ι → ℝ}
    (h : ∀ i ∈ s, φ i ≠ 0) : rEquivN s m φ = (∑ i ∈ s, (φ i) ^ (-m)) ^ (-1 / m) := by
  have hne : ¬ ∃ i ∈ s, φ i = 0 := by
    rintro ⟨i, hi, h0⟩
    exact h i hi h0
  simp [rEquivN_def, hne]

/-- R-conjunction joining of order $s$: $a \wedge^{(s)} b = a + b - (|a|^s + |b|^s)^{1/s}$. -/
noncomputable def rConjJoin (s a b : ℝ) : ℝ := a + b - (|a| ^ s + |b| ^ s) ^ (1 / s)

/-- Definitional expansion of `PaperLib.Rvachev.rConjJoin`. -/
theorem rConjJoin_def (s a b : ℝ) :
    rConjJoin s a b = a + b - (|a| ^ s + |b| ^ s) ^ (1 / s) := by rfl

/-- For nonnegative $a, b$, `rEquiv2 1 a b` reduces to `rEquiv2One a b`. -/
theorem rEquiv2_one_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rEquiv2 1 a b = rEquiv2One a b := by
  simp [rEquiv2_def, rEquiv2One_def, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Commutativity of `rEquiv2`. -/
theorem rEquiv2_comm (m a b : ℝ) : rEquiv2 m a b = rEquiv2 m b a := by
  rw [rEquiv2_def, rEquiv2_def, mul_comm a b, add_comm (|a| ^ m)]

/-- Commutativity of `rEquiv2One`. -/
theorem rEquiv2One_comm (a b : ℝ) : rEquiv2One a b = rEquiv2One b a := by
  rw [rEquiv2One_def, rEquiv2One_def, mul_comm a b, add_comm a b]

/-- Commutativity of `rConjJoin`. -/
theorem rConjJoin_comm (s a b : ℝ) : rConjJoin s a b = rConjJoin s b a := by
  rw [rConjJoin_def, rConjJoin_def, add_comm a b, add_comm (|a| ^ s)]

/-- For positive $a, b$ and $m \ne 0$, binary R-equivalence equals $(a^{-m} + b^{-m})^{-1/m}$. -/
theorem rEquiv2_eq_rpow_sum {m a b : ℝ} (hm : m ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    rEquiv2 m a b = (a ^ (-m) + b ^ (-m)) ^ (-1 / m) := by
  rw [rEquiv2_def, abs_of_pos ha, abs_of_pos hb]
  have ham : 0 < a ^ m := Real.rpow_pos_of_pos ha m
  have hbm : 0 < b ^ m := Real.rpow_pos_of_pos hb m
  have hsum : a ^ (-m) + b ^ (-m) = (a ^ m + b ^ m) / (a ^ m * b ^ m) := by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]; field_simp [ham.ne', hbm.ne']; ring
  rw [hsum, Real.div_rpow (by positivity) (by positivity),
    show (-1 / m : ℝ) = -(1 / m) by ring, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), div_inv_eq_mul, inv_mul_eq_div, ← Real.mul_rpow ha.le hb.le,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hm, Real.rpow_one]

/-- Strict positivity of `rEquiv2 m a b` for positive $a, b$. -/
theorem rEquiv2_pos {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < rEquiv2 m a b := by
  rw [rEquiv2_def, abs_of_pos ha, abs_of_pos hb]
  exact div_pos (mul_pos ha hb)
    (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos ha m) (Real.rpow_pos_of_pos hb m)) _)

/-- Associativity of binary R-equivalence for positive arguments and $m > 0$. -/
theorem rEquiv2_assoc {m a b c : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rEquiv2 m (rEquiv2 m a b) c = rEquiv2 m a (rEquiv2 m b c) := by
  rw [rEquiv2_eq_rpow_sum hm.ne' (rEquiv2_pos ha hb) hc, rEquiv2_eq_rpow_sum hm.ne' ha hb,
    rEquiv2_eq_rpow_sum hm.ne' ha (rEquiv2_pos hb hc), rEquiv2_eq_rpow_sum hm.ne' hb hc,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show (-1 / m) * (-m) = 1 by field_simp [hm.ne'], Real.rpow_one, Real.rpow_one, add_assoc]

/-- Binary R-equivalence is strictly less than $\min(a, b)$ for positive $a, b$ and $m > 0$. -/
theorem rEquiv2_lt_min {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    rEquiv2 m a b < min a b := by
  have hlt_left : ∀ x y : ℝ, 0 < x → 0 < y → rEquiv2 m x y < x := fun x y hx hy ↦ by
    rw [rEquiv2_def, abs_of_pos hx, abs_of_pos hy, div_lt_iff₀
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hx m) (Real.rpow_pos_of_pos hy m)) _)]
    have hgt := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hy m).le
      (lt_add_of_pos_left _ (Real.rpow_pos_of_pos hx m)) (one_div_pos.mpr hm)
    rw [← Real.rpow_mul hy.le, mul_one_div_cancel hm.ne', Real.rpow_one] at hgt
    exact mul_lt_mul_of_pos_left hgt hx
  exact lt_min (hlt_left a b ha hb) (rEquiv2_comm m a b ▸ hlt_left b a hb ha)

/-- Asymptotic convergence: $\lim_{m \to \infty} (a \sim_m b) = \min(a, b)$ for $a, b > 0$. -/
theorem tendsto_rEquiv2_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun m : ℝ ↦ rEquiv2 m a b) atTop (𝓝 (min a b)) := by
  set c := min a b
  set d := max a b
  have hc : 0 < c := lt_min ha hb
  have hd : 0 < d := lt_max_of_lt_left ha
  have hlow_lim : Tendsto (fun m : ℝ ↦ c * (2 : ℝ) ^ (-(1 / m))) atTop (𝓝 c) := by
    have h1 : Tendsto (fun m : ℝ ↦ -(1 / m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).neg
    have h2 := (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h1
    simpa using h2.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hcd_eq : rEquiv2 m a b = rEquiv2 m c d := by
      rcases le_total a b with h | h
      · simp [c, d, min_eq_left h, max_eq_right h]
      · simp [c, d, min_eq_right h, max_eq_left h, rEquiv2_comm]
    rw [hcd_eq, rEquiv2_def, abs_of_pos hc, abs_of_pos hd]
    have hpow : (c ^ m + d ^ m) ^ (1 / m) ≤ (2 : ℝ) ^ (1 / m) * d := by
      calc (c ^ m + d ^ m) ^ (1 / m)
          ≤ (2 * d ^ m) ^ (1 / m) := Real.rpow_le_rpow (by positivity)
            (by linarith [Real.rpow_le_rpow hc.le (min_le_max (a := a) (b := b)) hm.le])
            (one_div_pos.mpr hm).le
        _ = (2 : ℝ) ^ (1 / m) * (d ^ m) ^ (1 / m) :=
            Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hd m).le
        _ = (2 : ℝ) ^ (1 / m) * d := by
            rw [← Real.rpow_mul hd.le, mul_one_div_cancel hm.ne', Real.rpow_one]
    have hden1 : 0 < (c ^ m + d ^ m) ^ (1 / m) :=
      Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hc m) (Real.rpow_pos_of_pos hd m)) _
    calc c * (2 : ℝ) ^ (-(1 / m))
        = (c * d) / ((2 : ℝ) ^ (1 / m) * d) := by
          rw [Real.rpow_neg two_pos.le]; field_simp [hd.ne', (Real.rpow_pos_of_pos two_pos _).ne']
      _ ≤ (c * d) / (c ^ m + d ^ m) ^ (1 / m) :=
          div_le_div_of_nonneg_left (mul_pos hc hd).le hden1 hpow
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact (rEquiv2_lt_min hm ha hb).le

/-- Singleton $n$-ary R-equivalence recovers the sole element for positive values and $m \ne 0$. -/
theorem rEquivN_singleton {ι : Type*} (i : ι) {m : ℝ} (hm : m ≠ 0) {φ : ι → ℝ} (hφ : 0 < φ i) :
    rEquivN {i} m φ = φ i := by
  have hne : ∀ j ∈ ({i} : Finset ι), φ j ≠ 0 := by
    intro j hj; rw [Finset.mem_singleton.mp hj]; exact hφ.ne'
  rw [rEquivN_eq_rpow_sum hne, Finset.sum_singleton, ← Real.rpow_mul hφ.le,
    show (-m) * (-1 / m) = 1 by field_simp [hm], Real.rpow_one]

/-- Insertion recursion for $n$-ary R-equivalence for positive values and $m > 0$. -/
theorem rEquivN_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (hs : s.Nonempty) {m : ℝ} (hm : 0 < m) {φ : ι → ℝ} (hφi : 0 < φ i)
    (hφs : ∀ j ∈ s, 0 < φ j) :
    rEquivN (insert i s) m φ = rEquiv2 m (φ i) (rEquivN s m φ) := by
  have hne_s : ∀ j ∈ s, φ j ≠ 0 := fun j hj ↦ (hφs j hj).ne'
  have hne_ins : ∀ j ∈ insert i s, φ j ≠ 0 := fun j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hφi.ne'
    · exact (hφs j hjs).ne'
  have hsum_pos : 0 < ∑ j ∈ s, (φ j) ^ (-m) :=
    Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hφs j hj) _) hs
  have hrN_pos : 0 < rEquivN s m φ := by
    rw [rEquivN_eq_rpow_sum hne_s]; exact Real.rpow_pos_of_pos hsum_pos _
  rw [rEquiv2_eq_rpow_sum hm.ne' hφi hrN_pos, rEquivN_eq_rpow_sum hne_ins,
    rEquivN_eq_rpow_sum hne_s, Finset.sum_insert hi, ← Real.rpow_mul hsum_pos.le,
    show (-1 / m) * (-m) = 1 by field_simp [hm.ne'], Real.rpow_one]

section NormalizationPreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order binary R-equivalence preserves the Fréchet derivative of $\phi_1$ at a zero of
$\phi_1$ where $\phi_2$ is continuous and positive. -/
theorem hasFDerivAt_rEquiv2One {φ₁ φ₂ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hφ₁ : HasFDerivAt φ₁ L x) (h0 : φ₁ x = 0) (hφ₂ : ContinuousAt φ₂ x) (hpos : 0 < φ₂ x) :
    HasFDerivAt (fun y ↦ rEquiv2One (φ₁ y) (φ₂ y)) L x := by
  have hq : ContinuousAt (fun y ↦ φ₂ y / (φ₁ y + φ₂ y)) x :=
    hφ₂.div (hφ₁.continuousAt.add hφ₂) (by simp [h0, hpos.ne'])
  have hmul := hasFDerivAt_mul_of_eq_zero hφ₁ h0 hq
  rw [show φ₂ x / (φ₁ x + φ₂ x) = 1 by simp [h0, div_self hpos.ne'], one_smul] at hmul
  exact hmul.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [rEquiv2One_def, mul_div_assoc])

/-- First-order binary R-equivalence preserves first-order ADF normalization at $(x, \nu)$. -/
theorem isFirstOrderADFAt_rEquiv2One {φ₁ φ₂ : E → ℝ} {x ν : E}
    (h₁ : IsFirstOrderADFAt φ₁ x ν) (hφ₂ : ContinuousAt φ₂ x) (hpos : 0 < φ₂ x) :
    IsFirstOrderADFAt (fun y ↦ rEquiv2One (φ₁ y) (φ₂ y)) x ν := by
  refine ⟨by simp [rEquiv2One_def, h₁.1], ?_⟩
  have h := hasFDerivAt_rEquiv2One h₁.2.hasFDerivAt (by simp [h₁.1])
    (continuousAt_normalSlice ν hφ₂) (by simpa using hpos)
  rwa [hasDerivAt_iff_hasFDerivAt]

/-- Binary R-equivalence of any order $m > 0$ preserves the Fréchet derivative of $\phi_1$ at a
zero of $\phi_1$ where $\phi_2$ is continuous and positive. -/
theorem hasFDerivAt_rEquiv2 {m : ℝ} (hm : 0 < m) {φ₁ φ₂ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hφ₁ : HasFDerivAt φ₁ L x) (h0 : φ₁ x = 0) (hφ₂ : ContinuousAt φ₂ x) (hpos : 0 < φ₂ x) :
    HasFDerivAt (fun y ↦ rEquiv2 m (φ₁ y) (φ₂ y)) L x := by
  have hden_val : (|φ₁ x| ^ m + |φ₂ x| ^ m) ^ (1 / m) = φ₂ x := by
    rw [h0, abs_zero, Real.zero_rpow hm.ne', zero_add, abs_of_pos hpos,
      ← Real.rpow_mul hpos.le, mul_one_div_cancel hm.ne', Real.rpow_one]
  have hden_cont : ContinuousAt (fun y ↦ (|φ₁ y| ^ m + |φ₂ y| ^ m) ^ (1 / m)) x :=
    (Real.continuous_rpow_const (one_div_pos.mpr hm).le).continuousAt.comp
      (((Real.continuous_rpow_const hm.le).continuousAt.comp hφ₁.continuousAt.abs).add
        ((Real.continuous_rpow_const hm.le).continuousAt.comp hφ₂.abs))
  have hq : ContinuousAt (fun y ↦ φ₂ y / (|φ₁ y| ^ m + |φ₂ y| ^ m) ^ (1 / m)) x :=
    hφ₂.div hden_cont (by rw [hden_val]; exact hpos.ne')
  have hmul := hasFDerivAt_mul_of_eq_zero hφ₁ h0 hq
  rw [show φ₂ x / (|φ₁ x| ^ m + |φ₂ x| ^ m) ^ (1 / m) = 1 by rw [hden_val, div_self hpos.ne'],
    one_smul] at hmul
  exact hmul.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [rEquiv2_def, mul_div_assoc])

/-- Binary R-equivalence of any order $m > 0$ preserves first-order ADF normalization at
$(x, \nu)$. -/
theorem isFirstOrderADFAt_rEquiv2 {m : ℝ} (hm : 0 < m) {φ₁ φ₂ : E → ℝ} {x ν : E}
    (h₁ : IsFirstOrderADFAt φ₁ x ν) (hφ₂ : ContinuousAt φ₂ x) (hpos : 0 < φ₂ x) :
    IsFirstOrderADFAt (fun y ↦ rEquiv2 m (φ₁ y) (φ₂ y)) x ν := by
  refine ⟨by simp [rEquiv2_def, h₁.1], ?_⟩
  have h := hasFDerivAt_rEquiv2 hm h₁.2.hasFDerivAt (by simp [h₁.1])
    (continuousAt_normalSlice ν hφ₂) (by simpa using hpos)
  rwa [hasDerivAt_iff_hasFDerivAt]

/-- R-conjunction joining of order $s > 1$ preserves the Fréchet derivative of $\phi_1$ at a zero
of $\phi_1$ where $\phi_2$ is continuous and positive. -/
theorem hasFDerivAt_rConjJoin {s : ℝ} (hs : 1 < s) {φ₁ φ₂ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hφ₁ : HasFDerivAt φ₁ L x) (h0 : φ₁ x = 0) (hφ₂ : ContinuousAt φ₂ x) (hpos : 0 < φ₂ x) :
    HasFDerivAt (fun y ↦ rConjJoin s (φ₁ y) (φ₂ y)) L x := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hinv_le : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs.le
  have hrem : HasFDerivAt (fun y ↦ φ₂ y - (|φ₁ y| ^ s + |φ₂ y| ^ s) ^ (1 / s))
      (0 : E →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem0 : φ₂ x - (|φ₁ x| ^ s + |φ₂ x| ^ s) ^ (1 / s) = 0 := by
      rw [h0, abs_zero, Real.zero_rpow hs0.ne', zero_add, abs_of_pos hpos,
        ← Real.rpow_mul hpos.le, mul_one_div_cancel hs0.ne', Real.rpow_one, sub_self]
    have hadd : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const_add x).continuousAt (x := (0 : E)).tendsto
    have hφ₁_O : (fun h : E ↦ φ₁ (x + h)) =O[𝓝 0] (fun h : E ↦ ‖h‖) := by
      simpa [Function.comp_def, h0] using (hφ₁.isBigO_sub.comp_tendsto hadd).norm_right
    have hratio_o : (fun h : E ↦ (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1)) =o[𝓝 0]
        (fun _ : E ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have h1 : Tendsto (fun h : E ↦ φ₁ (x + h)) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def, h0] using hφ₁.continuousAt.tendsto.comp hadd
      have h2 : Tendsto (fun h : E ↦ φ₂ (x + h)) (𝓝 0) (𝓝 (φ₂ x)) :=
        hφ₂.tendsto.comp hadd
      have h3 : Tendsto (fun h : E ↦ |φ₁ (x + h)| / φ₂ (x + h)) (𝓝 0) (𝓝 0) := by
        have h3' := h1.abs.div h2 hpos.ne'
        rw [abs_zero, zero_div] at h3'
        exact h3'.congr fun _ ↦ rfl
      have h4 := (Real.continuous_rpow_const hs1.le).continuousAt.tendsto.comp h3
      simpa [Function.comp_def, Real.zero_rpow hs1.ne'] using h4
    have hprod : (fun h : E ↦ φ₁ (x + h) * (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1)) =o[𝓝 0]
        (fun h : E ↦ h) :=
      Asymptotics.isLittleO_norm_right.mp (by simpa using hφ₁_O.mul_isLittleO hratio_o)
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hev_pos : ∀ᶠ h in 𝓝 (0 : E), 0 < φ₂ (x + h) :=
      (hφ₂.tendsto.comp hadd).eventually (Ioi_mem_nhds hpos)
    filter_upwards [hev_pos, hprod.bound hc] with h h2pos hbd
    simp only [hrem0, sub_zero, zero_apply]
    have hrew : (|φ₁ (x + h)| ^ s + |φ₂ (x + h)| ^ s) ^ (1 / s) =
        φ₂ (x + h) * (1 + (|φ₁ (x + h)| / φ₂ (x + h)) ^ s) ^ (1 / s) := by
      rw [abs_of_pos h2pos,
        show |φ₁ (x + h)| ^ s + φ₂ (x + h) ^ s =
          φ₂ (x + h) ^ s * (1 + (|φ₁ (x + h)| / φ₂ (x + h)) ^ s) by
          rw [Real.div_rpow (abs_nonneg _) h2pos.le]
          field_simp [(Real.rpow_pos_of_pos h2pos s).ne']; ring,
        Real.mul_rpow (Real.rpow_pos_of_pos h2pos s).le (by positivity),
        ← Real.rpow_mul h2pos.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
    have hu_nn : 0 ≤ (|φ₁ (x + h)| / φ₂ (x + h)) ^ s :=
      Real.rpow_nonneg (div_nonneg (abs_nonneg _) h2pos.le) s
    have hge1 : 1 ≤ (1 + (|φ₁ (x + h)| / φ₂ (x + h)) ^ s) ^ (1 / s) :=
      Real.one_le_rpow (by linarith) (one_div_pos.mpr hs0).le
    have hle1 : (1 + (|φ₁ (x + h)| / φ₂ (x + h)) ^ s) ^ (1 / s) ≤
        1 + (|φ₁ (x + h)| / φ₂ (x + h)) ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hinv_le
    have hdiff_nn : 0 ≤ (|φ₁ (x + h)| ^ s + |φ₂ (x + h)| ^ s) ^ (1 / s) - φ₂ (x + h) := by
      rw [hrew]; nlinarith
    have hstep2 : φ₂ (x + h) * (|φ₁ (x + h)| / φ₂ (x + h)) ^ s =
        |φ₁ (x + h)| * (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1) := by
      by_cases h10 : φ₁ (x + h) = 0
      · simp [h10, Real.zero_rpow hs0.ne', Real.zero_rpow hs1.ne']
      · have hqpos : 0 < |φ₁ (x + h)| / φ₂ (x + h) := div_pos (abs_pos.mpr h10) h2pos
        conv_lhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add hqpos, Real.rpow_one]
        field_simp [h2pos.ne']
    have habs : ‖φ₂ (x + h) - (|φ₁ (x + h)| ^ s + |φ₂ (x + h)| ^ s) ^ (1 / s)‖ =
        (|φ₁ (x + h)| ^ s + |φ₂ (x + h)| ^ s) ^ (1 / s) - φ₂ (x + h) := by
      rw [Real.norm_eq_abs, ← abs_neg, neg_sub, abs_of_nonneg hdiff_nn]
    have hpow_nn : 0 ≤ (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1) :=
      Real.rpow_nonneg (div_nonneg (abs_nonneg _) h2pos.le) (s - 1)
    have hnorm_eq : ‖φ₁ (x + h) * (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1)‖ =
        |φ₁ (x + h)| * (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
    rw [habs]
    exact (by rw [hrew]; nlinarith : _ ≤ ‖φ₁ (x + h) * (|φ₁ (x + h)| / φ₂ (x + h)) ^ (s - 1)‖).trans
      hbd
  have hadd := hφ₁.add hrem
  rw [add_zero] at hadd
  exact hadd.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [rConjJoin_def]; ring)

/-- R-conjunction joining of order $s > 1$ preserves first-order ADF normalization at $(x, \nu)$. -/
theorem isFirstOrderADFAt_rConjJoin {s : ℝ} (hs : 1 < s) {φ₁ φ₂ : E → ℝ} {x ν : E}
    (h₁ : IsFirstOrderADFAt φ₁ x ν) (hφ₂ : ContinuousAt φ₂ x) (hpos : 0 < φ₂ x) :
    IsFirstOrderADFAt (fun y ↦ rConjJoin s (φ₁ y) (φ₂ y)) x ν := by
  have hs0 : 0 < s := by linarith
  have hval : rConjJoin s (φ₁ x) (φ₂ x) = 0 := by
    rw [rConjJoin_def, h₁.1, abs_zero, Real.zero_rpow hs0.ne', zero_add, zero_add,
      abs_of_pos hpos, ← Real.rpow_mul hpos.le, mul_one_div_cancel hs0.ne', Real.rpow_one, sub_self]
  refine ⟨hval, ?_⟩
  have h := hasFDerivAt_rConjJoin hs h₁.2.hasFDerivAt (by simp [h₁.1])
    (continuousAt_normalSlice ν hφ₂) (by simpa using hpos)
  rwa [hasDerivAt_iff_hasFDerivAt]

/-- Naive product failure: if $\phi_1$ is first-order normalized at $(x, \nu)$ and $\phi_2$ is
continuous at $x$ with $\phi_2(x) \ne 1$, then $\phi_1 \cdot \phi_2$ is not first-order
normalized at $(x, \nu)$. -/
theorem not_isFirstOrderADFAt_mul {φ₁ φ₂ : E → ℝ} {x ν : E}
    (h₁ : IsFirstOrderADFAt φ₁ x ν) (hφ₂ : ContinuousAt φ₂ x) (hne : φ₂ x ≠ 1) :
    ¬ IsFirstOrderADFAt (fun y ↦ φ₁ y * φ₂ y) x ν := by
  rintro ⟨_, hd⟩
  have hmul := hasDerivAt_mul_of_eq_zero h₁.2 (by simp [h₁.1]) (continuousAt_normalSlice ν hφ₂)
  simp only [normalSlice_zero, mul_one] at hmul
  exact hne (hd.unique hmul).symm

end NormalizationPreservation

end REquivalence

end PaperLib.Rvachev
