module

public import PaperLib.Analysis.Approximation.SimplexBernstein.SphericalAngularModulus

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.MvPolynomial.SphericalKFunctional
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dai–Xu Spherical Angular Modulus Equivalence (`SphericalAngularEquiv`)

Direct Jackson–Dai–Xu spherical polynomial approximation theorem for dimension $m \ge 2$ and the
complete two-sided equivalence between uniform polynomial approximation error decay and the
Dai–Xu angular modulus of smoothness on the Euclidean unit sphere $\mathbb{S}^m \subset
\mathbb{R}^{m+1}$ (`m ≥ 1`): for every `r ≥ 1`, `0 < s < r`, and `G : C(𝕊 (m + 1), ℝ)`,
$$E_k^{\mathbb{S}^m}(G) = O(k^{-s}) \iff \omega_r(G, t)_\infty = O(t^s),$$
together with its local small-step asymptotic form ($0 < t \le \delta$).

## Main declarations

* `MvPolynomial.bestPolyError_sphere_rate_iff_sphereAngularModulus_rate`: global Dai–Xu angular
  modulus rate equivalence on `𝕊 (m + 1)` (`1 ≤ m`, `1 ≤ r`, `0 < s < r`).
* `MvPolynomial.bestPolyError_sphere_rate_iff_sphereAngularModulus_rate_small`: small-step
  (`0 < t ≤ δ`) asymptotic form of the Dai–Xu angular modulus equivalence on `𝕊 (m + 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset NNReal Real RealInnerProductSpace

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(Metric.sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Section 3: Reverse Difference Bound, Landau–Kolmogorov, and Dyadic Tail Summation -/

section OneDimTools

private def realFwdDiff {α : Type*} [AddGroup α] : ℕ → ℝ → (ℝ → α) → ℝ → α
  | 0, _, f, x => f x
  | r + 1, h, f, x => realFwdDiff r h f x - realFwdDiff r h f (x + h)

private lemma realFwdDiff_succ {α : Type*} [AddGroup α] (r : ℕ) (h : ℝ) (f : ℝ → α) (x : ℝ) :
    realFwdDiff (r + 1) h f x = realFwdDiff r h f x - realFwdDiff r h f (x + h) := rfl

private lemma realFwdDiff_ofReal (r : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ((realFwdDiff r h f x : ℝ) : ℂ) = realFwdDiff r h (fun t ↦ (f t : ℂ)) x := by
  induction r generalizing x with
  | zero => rfl
  | succ _ ih => rw [realFwdDiff_succ, realFwdDiff_succ, Complex.ofReal_sub, ih, ih]

private lemma hasDerivAt_realFwdDiff (r : ℕ) (h : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : ℝ) : HasDerivAt (realFwdDiff r h g) (realFwdDiff r h (deriv g) x) x := by
  induction r generalizing x with
  | zero => exact (hg x).hasDerivAt
  | succ _ ih => exact (ih x).sub ((ih (x + h)).comp_add_const x h)

private lemma exists_realFwdDiff_eq_iteratedDeriv (r : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ {g : ℝ → ℝ}, ContDiff ℝ r g → ∀ x : ℝ, ∃ ξ ∈ Set.Icc x (x + (r : ℝ) * θ),
      realFwdDiff r θ g x = (-θ) ^ r * iteratedDeriv r g ξ := by
  induction r with
  | zero => intro g _ x; exact ⟨x, by simp, by simp [realFwdDiff]⟩
  | succ k ih =>
    intro g hg x
    have hg_diff : Differentiable ℝ g := hg.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
    have hdiff_k : Differentiable ℝ (realFwdDiff k θ g) := fun y ↦
      (hasDerivAt_realFwdDiff k θ hg_diff y).differentiableAt
    obtain ⟨y, hy, hslope⟩ := exists_deriv_eq_slope (realFwdDiff k θ g) (lt_add_of_pos_right x hθ)
      hdiff_k.continuous.continuousOn (fun _ _ ↦ hdiff_k.differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_realFwdDiff k θ hg_diff y).deriv, add_sub_cancel_left] at hslope
    obtain ⟨ξ, hξ, hξ_eq⟩ := ih (contDiff_succ_iff_deriv.mp hg).2.2 y
    refine ⟨ξ, ⟨hy.1.le.trans hξ.1, hξ.2.trans (by push_cast; linarith [hy.2])⟩, ?_⟩
    have hmul : realFwdDiff k θ g (x + θ) - realFwdDiff k θ g x =
        θ * realFwdDiff k θ (deriv g) y := by rw [hslope]; field_simp [hθ.ne']
    rw [realFwdDiff_succ, show realFwdDiff k θ g x - realFwdDiff k θ g (x + θ) =
        -θ * realFwdDiff k θ (deriv g) y by linarith, hξ_eq, ← iteratedDeriv_succ', pow_succ']; ring

private lemma contDiff_coe_trigPoly {D : ℕ} (P : AddCircle.trigPolySubspace (2 * Real.pi) D)
    (k : ℕ) : ContDiff ℝ k
      (fun t : ℝ ↦ (P : C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi))) ∧
      ∀ t : ℝ, iteratedDeriv k
        (fun s : ℝ ↦ (P : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi))) t =
        (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) D)^[k] P :
          C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi))) := by
  induction k generalizing P with
  | zero => exact ⟨contDiff_zero.mpr (P.1.continuous.comp continuous_quotient_mk'), fun _ ↦ by simp⟩
  | succ _ ih =>
    obtain ⟨hc, hid⟩ := ih (AddCircle.trigPolyDeriv (T := 2 * Real.pi) D P)
    have hderiv_eq : deriv (fun s : ℝ ↦
        (P : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi))) =
        fun s : ℝ ↦ (AddCircle.trigPolyDeriv (T := 2 * Real.pi) D P :
          C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi)) :=
      _root_.funext fun s ↦ AddCircle.deriv_coe_trigPoly P s
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun s ↦
        (AddCircle.hasDerivAt_coe_trigPoly P s).differentiableAt, by simp, hderiv_eq ▸ hc⟩,
      fun t ↦ by rw [iteratedDeriv_succ', hderiv_eq, hid t, Function.iterate_succ_apply]⟩

private lemma iteratedDeriv_ofReal_comp {φ : ℝ → ℝ} (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (k : ℕ)
    (t : ℝ) : iteratedDeriv k (fun u : ℝ ↦ (φ u : ℂ)) t = ((iteratedDeriv k φ t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, (show iteratedDeriv j (fun u : ℝ ↦ (φ u : ℂ)) =
        fun s : ℝ ↦ ((iteratedDeriv j φ s : ℝ) : ℂ) from _root_.funext ih)]
    exact ((hφ (j + 1)).differentiable_iteratedDeriv j
      (by exact_mod_cast Nat.lt_succ_self j) t).hasDerivAt.ofReal_comp.deriv

private lemma norm_iterate_trigPolyDeriv_le_of_fwdDiff {D r : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (P : AddCircle.trigPolySubspace (2 * Real.pi) D)
    (hreal : ∀ x : AddCircle (2 * Real.pi), ((P : C(AddCircle (2 * Real.pi), ℂ)) x).im = 0)
    {M : ℝ} (hM : ∀ t : ℝ, ‖realFwdDiff r (1 / (2 * (r : ℝ) * (D : ℝ)))
      (fun s ↦ (P : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi))) t‖ ≤ M) :
    ‖(((AddCircle.trigPolyDeriv (T := 2 * Real.pi) D)^[r] P) :
      C(AddCircle (2 * Real.pi), ℂ))‖ ≤ 2 * (2 * (r : ℝ) * (D : ℝ)) ^ r * M := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  set θ : ℝ := 1 / (2 * (r : ℝ) * (D : ℝ)); have hθ_pos : 0 < θ := by positivity
  set Pr := (AddCircle.trigPolyDeriv (T := 2 * Real.pi) D)^[r] P
  set φ : ℝ → ℝ := fun t ↦ ((P : C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi))).re
  have hofReal (t : ℝ) : (φ t : ℂ) =
      (P : C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi)) :=
    Complex.ext rfl (by simp [hreal])
  have hφ_cd (n : ℕ) : ContDiff ℝ n φ := Complex.reCLM.contDiff.comp (contDiff_coe_trigPoly P n).1
  have hφ_iter (k : ℕ) (t : ℝ) : ((iteratedDeriv k φ t : ℝ) : ℂ) =
      (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) D)^[k] P :
        C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi))) := by
    rw [← iteratedDeriv_ofReal_comp hφ_cd k t, _root_.funext hofReal, (contDiff_coe_trigPoly P k).2]
  have hPr_lip (x y : ℝ) : |iteratedDeriv r φ x - iteratedDeriv r φ y| ≤
      (D : ℝ) * ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖ * |x - y| := by
    set L : ℝ≥0 := ⟨(D : ℝ) * ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖, by positivity⟩
    have hlip : LipschitzWith L (iteratedDeriv r φ) := lipschitzWith_of_nnNorm_deriv_le
      (fun s ↦ (hφ_cd (r + 1)).differentiable_iteratedDeriv r
        (by exact_mod_cast Nat.lt_succ_self r) s) fun s ↦ by
        rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnNorm, ← Complex.norm_real,
          hφ_iter (r + 1) s, Function.iterate_succ_apply']
        have hbern := AddCircle.norm_trigPolyDeriv_le D Pr
        rw [mul_div_cancel_left₀ (D : ℝ) (by positivity)] at hbern
        exact ((AddCircle.trigPolyDeriv (T := 2 * Real.pi) D Pr :
          C(AddCircle (2 * Real.pi), ℂ)).norm_coe_le_norm (s : AddCircle (2 * Real.pi))).trans hbern
    have hd := hlip.dist_le_mul x y; rwa [Real.dist_eq, Real.dist_eq] at hd
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hnorm_pt : ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖ ≤
      (θ ^ r)⁻¹ * M + (1 / 2 : ℝ) * ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖(Pr : C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi))‖ ≤ _
    rw [← hφ_iter r t, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_realFwdDiff_eq_iteratedDeriv r hθ_pos (hφ_cd r) t
    have hfwd_le : |iteratedDeriv r φ ξ| ≤ (θ ^ r)⁻¹ * M :=
      (le_inv_mul_iff₀ (pow_pos hθ_pos r)).mpr <| by
        rw [show θ ^ r * |iteratedDeriv r φ ξ| = |realFwdDiff r θ φ t| by
          rw [hξ_eq, abs_mul, abs_pow, abs_neg, abs_of_pos hθ_pos],
          ← Real.norm_eq_abs, ← Complex.norm_real, realFwdDiff_ofReal, _root_.funext hofReal]
        exact hM t
    have habs : |t - ξ| ≤ (r : ℝ) * θ :=
      abs_le.mpr ⟨by linarith [hξ.2], by linarith [hξ.1, mul_pos hr_pos hθ_pos]⟩
    have hmul : (D : ℝ) * ((r : ℝ) * θ) = 1 / 2 := by
      dsimp only [θ]; field_simp [hr_pos.ne', hD_pos.ne']
    have hdiff_le : |iteratedDeriv r φ t - iteratedDeriv r φ ξ| ≤
        (1 / 2 : ℝ) * ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖ :=
      (hPr_lip t ξ).trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq
        (by linear_combination ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖ * hmul))
    linarith [show |iteratedDeriv r φ t| ≤
      |iteratedDeriv r φ t - iteratedDeriv r φ ξ| + |iteratedDeriv r φ ξ| by
      simpa only [sub_add_cancel] using abs_add_le (iteratedDeriv r φ t - iteratedDeriv r φ ξ)
        (iteratedDeriv r φ ξ)]
  have hinv : (θ ^ r)⁻¹ = (2 * (r : ℝ) * (D : ℝ)) ^ r := by
    dsimp only [θ]; rw [one_div, inv_pow, inv_inv]
  calc ‖(Pr : C(AddCircle (2 * Real.pi), ℂ))‖ ≤ 2 * ((θ ^ r)⁻¹ * M) := by linarith
    _ = 2 * (2 * (r : ℝ) * (D : ℝ)) ^ r * M := by rw [hinv]; ring

private lemma abs_deriv_le_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M₀ M₂ : ℝ}
    (hM₀ : ∀ x, |f x| ≤ M₀) (hM₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) {h : ℝ} (hh : 0 < h)
    (x : ℝ) : |deriv f x| ≤ (2 / h) * M₀ + (h / 2) * M₂ := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hf'_diff : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2.differentiable one_ne_zero
  set A : ℝ := (f (x + h) - f x - h * deriv f x) / h ^ 2
  let g : ℝ → ℝ := fun t ↦ f (x + t) - f x - t * deriv f x - A * t ^ 2
  let g' : ℝ → ℝ := fun t ↦ deriv f (x + t) - deriv f x - 2 * A * t
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    have h1 : HasDerivAt (fun s ↦ f (x + s)) (deriv f (x + t)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf_diff (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
    have h2 : HasDerivAt (fun s ↦ s * deriv f x) (deriv f x) t := by
      simpa using (hasDerivAt_id t).mul_const (deriv f x)
    have h3 : HasDerivAt (fun s ↦ A * s ^ 2) (2 * A * t) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 t).const_mul A)
    exact ((h1.sub_const (f x)).sub h2).sub h3
  have hg0h : g 0 = g h := by
    dsimp only [g, A]; simp only [add_zero, sub_self, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; field_simp [hh.ne']; ring
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hh
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) hg0h
  rw [(hg_deriv c).deriv] at hc0
  have hg'_deriv (t : ℝ) : HasDerivAt g' (iteratedDeriv 2 f (x + t) - 2 * A) t := by
    have h1 : HasDerivAt (fun s ↦ deriv f (x + s)) (iteratedDeriv 2 f (x + t)) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; simpa only [Function.comp_def, id_eq, mul_one]
        using (hf'_diff (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
    exact ((h1.sub_const (deriv f x)).sub
      (by simpa using (hasDerivAt_id t).const_mul (2 * A)))
  have hg'0c : g' 0 = g' c := by rw [show g' 0 = 0 by simp [g'], hc0]
  obtain ⟨ξ, -, hξ0⟩ := exists_deriv_eq_zero hc.1
    (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt) hg'0c
  rw [(hg'_deriv ξ).deriv] at hξ0
  have hfx_eq : deriv f x = (f (x + h) - f x) / h - (h / 2) * iteratedDeriv 2 f (x + ξ) := by
    have h2A : 2 * A = iteratedDeriv 2 f (x + ξ) := by linarith
    dsimp only [A] at h2A; field_simp [hh.ne'] at h2A ⊢; linarith
  have h1 : |(f (x + h) - f x) / h| ≤ (2 / h) * M₀ := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact (by linarith [abs_sub (f (x + h)) (f x), hM₀ (x + h), hM₀ x] :
      |f (x + h) - f x| ≤ 2 * M₀).trans_eq (by field_simp [hh.ne'])
  have h2 : |(h / 2) * iteratedDeriv 2 f (x + ξ)| ≤ (h / 2) * M₂ := by
    rw [abs_mul, abs_of_pos (half_pos hh)]
    exact mul_le_mul_of_nonneg_left (hM₂ (x + ξ)) (half_pos hh).le
  rw [hfx_eq]; linarith [abs_sub ((f (x + h) - f x) / h) ((h / 2) * iteratedDeriv 2 f (x + ξ))]

private lemma contDiff_iteratedDeriv_nat :
    ∀ (k m : ℕ) {ψ : ℝ → ℝ}, ContDiff ℝ (k + m : ℕ) ψ → ContDiff ℝ m (iteratedDeriv k ψ) := by
  intro k; induction k with
  | zero => intro m ψ hψ; simpa using hψ
  | succ k ih =>
    intro m ψ hψ; rw [iteratedDeriv_succ']
    have heq : ((k + 1 + m : ℕ) : WithTop ℕ∞) = (k + m : ℕ) + 1 := by norm_cast; omega
    rw [heq] at hψ; exact ih m (contDiff_succ_iff_deriv.mp hψ).2.2

private lemma iteratedDeriv_comp_iteratedDeriv (a b : ℕ) (ψ : ℝ → ℝ) :
    iteratedDeriv a (iteratedDeriv b ψ) = iteratedDeriv (a + b) ψ := by
  induction a with
  | zero => simp
  | succ a ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma exists_additive_landau_kolmogorov :
    ∀ (r : ℕ), 2 ≤ r → ∀ {ε : ℝ}, 0 < ε →
      ∃ C > 0, ∀ {ψ : ℝ → ℝ}, ContDiff ℝ r ψ → (∀ l ≤ r, ∃ B, ∀ x, |iteratedDeriv l ψ x| ≤ B) →
        ∀ {M₀ Mr : ℝ}, (∀ x, |ψ x| ≤ M₀) → (∀ x, |iteratedDeriv r ψ x| ≤ Mr) →
        ∀ j, 1 ≤ j → j < r → ∀ x, |iteratedDeriv j ψ x| ≤ ε * Mr + C * M₀ := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base =>
    intro ε hε; refine ⟨1 / ε, by positivity, fun {ψ} hψ _ {M₀ Mr} hM₀ hM₂ j hj1 hj2 x ↦ ?_⟩
    obtain rfl : j = 1 := by omega
    have hb := abs_deriv_le_of_contDiff_two hψ hM₀ hM₂ (mul_pos two_pos hε) x
    rw [show 2 / (2 * ε) = 1 / ε by field_simp [hε.ne'], show (2 * ε) / 2 = ε by ring] at hb
    rw [iteratedDeriv_one]; linarith
  | succ m hm ih =>
    intro ε hε; set h₁ : ℝ := min 1 ε; have hh₁ : 0 < h₁ := lt_min zero_lt_one hε
    obtain ⟨C_ih, hC_ih_pos, h_ih⟩ := ih (show 0 < h₁ ^ 2 / 8 by positivity)
    set C_out : ℝ := max ((4 / h₁) * C_ih) ((4 / h₁ ^ 2 + 1) * C_ih + 2 / h₁)
    refine ⟨C_out, by positivity, fun {ψ} hψ hbdd {M₀ Mm1} hM₀ hMm1 j hj1 hjm x ↦ ?_⟩
    have hψ_m : ContDiff ℝ m ψ := hψ.of_le (by exact_mod_cast Nat.le_succ m)
    obtain ⟨B_m, hB_m⟩ := hbdd m (Nat.le_succ m)
    let S : Set ℝ := {|iteratedDeriv m ψ y| | y : ℝ}
    have hS_ne : S.Nonempty := ⟨|iteratedDeriv m ψ 0|, 0, rfl⟩
    have hS_bdd : BddAbove S := ⟨B_m, by rintro _ ⟨y, rfl⟩; exact hB_m y⟩
    set Km : ℝ := sSup S; have hKm_nn : 0 ≤ Km := (abs_nonneg _).trans (le_csSup hS_bdd ⟨0, rfl⟩)
    have hKm_ub (y : ℝ) : |iteratedDeriv m ψ y| ≤ Km := le_csSup hS_bdd ⟨y, rfl⟩
    have hcd_sub : ContDiff ℝ 2 (iteratedDeriv (m - 1) ψ) := contDiff_iteratedDeriv_nat (m - 1) 2
      (by simpa only [show m - 1 + 2 = m + 1 by omega] using hψ)
    have hd1 : deriv (iteratedDeriv (m - 1) ψ) = iteratedDeriv m ψ := by
      ext y; rw [← iteratedDeriv_succ, show m - 1 + 1 = m by omega]
    have hd2 : iteratedDeriv 2 (iteratedDeriv (m - 1) ψ) = iteratedDeriv (m + 1) ψ := by
      rw [iteratedDeriv_comp_iteratedDeriv, show 2 + (m - 1) = m + 1 by omega]
    have hMm1_nn : 0 ≤ Mm1 := (abs_nonneg _).trans (hMm1 0)
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
    have hKm_bound : Km ≤ (2 / h₁) * ((h₁ ^ 2 / 8) * Km + C_ih * M₀) + (h₁ / 2) * Mm1 :=
      csSup_le hS_ne <| by
        rintro _ ⟨y, rfl⟩
        have hstep := abs_deriv_le_of_contDiff_two hcd_sub
          (fun z ↦ h_ih hψ_m (fun l hl ↦ hbdd l (hl.trans (Nat.le_succ m))) hM₀ hKm_ub
            (m - 1) (by omega) (by omega) z) (fun z ↦ by rw [hd2]; exact hMm1 z) hh₁ y
        rwa [hd1] at hstep
    have hKm_le : Km ≤ (4 / h₁) * C_ih * M₀ + (2 * h₁ / 3) * Mm1 := by
      have halg : (2 / h₁) * ((h₁ ^ 2 / 8) * Km + C_ih * M₀) =
          (h₁ / 4) * Km + (2 / h₁) * C_ih * M₀ := by field_simp [hh₁.ne']; ring
      rw [halg] at hKm_bound; have hh1_le : h₁ ≤ 1 := min_le_left 1 ε
      have hsub : (3 / 4 : ℝ) * Km ≤ (1 - h₁ / 4) * Km :=
        mul_le_mul_of_nonneg_right (by linarith) hKm_nn
      have h34 : (3 / 4 : ℝ) * Km ≤ (2 / h₁) * C_ih * M₀ + (h₁ / 2) * Mm1 := by linarith
      have hdiv_le : (2 / h₁) * C_ih * M₀ ≤ (3 / 4) * ((4 / h₁) * C_ih * M₀) := by
        have h23 : (2 / h₁) * C_ih * M₀ = (2 / 3) * ((3 / 4) * ((4 / h₁) * C_ih * M₀)) := by ring
        rw [h23]; linarith [show 0 ≤ (3 / 4) * ((4 / h₁) * C_ih * M₀) by positivity]
      linarith
    have hh1_le_eps : h₁ ≤ ε := min_le_right 1 ε
    by_cases hjm_eq : j = m
    · subst hjm_eq; have hCout_left : (4 / h₁) * C_ih ≤ C_out := le_max_left _ _
      linarith [hKm_ub x, mul_le_mul_of_nonneg_right (by linarith : 2 * h₁ / 3 ≤ ε) hMm1_nn,
        mul_le_mul_of_nonneg_right hCout_left hM₀_nn]
    · have hij_x := h_ih hψ_m (fun l hl ↦ hbdd l (hl.trans (Nat.le_succ m))) hM₀ hKm_ub j hj1
        (by omega) x
      have h1 : (h₁ ^ 2 / 8) * Km + C_ih * M₀ ≤
          ((h₁ ^ 2 / 8) * (2 * h₁ / 3)) * Mm1 + ((h₁ / 2 + 1) * C_ih) * M₀ := by
        have := mul_le_mul_of_nonneg_left hKm_le (by positivity : (0 : ℝ) ≤ h₁ ^ 2 / 8)
        have heq : (h₁ ^ 2 / 8) * ((4 / h₁) * C_ih * M₀ + (2 * h₁ / 3) * Mm1) + C_ih * M₀ =
            ((h₁ ^ 2 / 8) * (2 * h₁ / 3)) * Mm1 + ((h₁ / 2 + 1) * C_ih) * M₀ := by
          field_simp [hh₁.ne']; ring
        linarith
      have h2 : (h₁ ^ 2 / 8) * (2 * h₁ / 3) ≤ ε := by
        have hh1_le1 : h₁ ≤ 1 := min_le_left 1 ε
        linarith [show h₁ ^ 3 ≤ h₁ by nlinarith [sq_nonneg h₁]]
      have h3 : (h₁ / 2 + 1) * C_ih ≤ C_out := by
        refine (?_ : (h₁ / 2 + 1) * C_ih ≤ (4 / h₁ ^ 2 + 1) * C_ih + 2 / h₁).trans
          (le_max_right _ _)
        have hh1_le1 : h₁ ≤ 1 := min_le_left 1 ε
        have : h₁ / 2 ≤ 4 / h₁ ^ 2 := by
          rw [div_le_div_iff₀ two_pos (pow_pos hh₁ 2)]; nlinarith [sq_nonneg h₁]
        linarith [mul_le_mul_of_nonneg_right (add_le_add_left this 1) hC_ih_pos.le,
          show (0 : ℝ) ≤ 2 / h₁ by positivity]
      linarith [mul_le_mul_of_nonneg_right h2 hMm1_nn, mul_le_mul_of_nonneg_right h3 hM₀_nn]

private lemma iteratedDeriv_comp_const_mul (k : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ k ψ) (a x : ℝ) :
    iteratedDeriv k (fun t ↦ ψ (a * t)) x = a ^ k * iteratedDeriv k ψ (a * x) := by
  induction k generalizing ψ x with
  | zero => simp
  | succ k ih =>
    have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
    have hderiv : deriv (fun t ↦ ψ (a * t)) = fun t ↦ a * deriv ψ (a * t) :=
      _root_.funext fun t ↦ by
        simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using
          ((hψ_diff (a * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul a)).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
      ih (contDiff_succ_iff_deriv.mp hψ).2.2, ← iteratedDeriv_succ', pow_succ']; ring

private lemma exists_landau_kolmogorov_two {r : ℕ} (hr : 2 < r) :
    ∃ C > 0, ∀ {ψ : ℝ → ℝ}, ContDiff ℝ r ψ → (∀ l ≤ r, ∃ B, ∀ x, |iteratedDeriv l ψ x| ≤ B) →
      ∀ {M₀ Mr : ℝ}, 0 ≤ M₀ → 0 ≤ Mr → (∀ x, |ψ x| ≤ M₀) → (∀ x, |iteratedDeriv r ψ x| ≤ Mr) →
      ∀ x, |iteratedDeriv 2 ψ x| ≤ C * M₀ ^ (1 - (2 : ℝ) / r) * Mr ^ ((2 : ℝ) / r) := by
  obtain ⟨C₀, hC₀_pos, h_add⟩ := exists_additive_landau_kolmogorov r (by omega) one_pos
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨1 + C₀, by positivity, fun {ψ} hψ hbdd {M₀ Mr} hM₀_nn hMr_nn hM₀ hMr x ↦ ?_⟩
  have hscaled {h : ℝ} (hh : 0 < h) (x : ℝ) :
      |iteratedDeriv 2 ψ x| ≤ h ^ ((r : ℝ) - 2) * Mr + C₀ * h ^ (-(2 : ℝ)) * M₀ := by
    let ψ_h : ℝ → ℝ := fun t ↦ ψ (h * t)
    have hcd_h : ContDiff ℝ r ψ_h := hψ.comp (contDiff_const.mul contDiff_id)
    have hbdd_h (l : ℕ) (hl : l ≤ r) : ∃ B, ∀ t, |iteratedDeriv l ψ_h t| ≤ B := by
      obtain ⟨B, hB⟩ := hbdd l hl; refine ⟨h ^ l * max B 0, fun t ↦ ?_⟩
      rw [iteratedDeriv_comp_const_mul l (hψ.of_le (by exact_mod_cast hl)) h t, abs_mul,
        abs_pow, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (by positivity)
    have hMr_h (t : ℝ) : |iteratedDeriv r ψ_h t| ≤ h ^ r * Mr := by
      rw [iteratedDeriv_comp_const_mul r hψ h t, abs_mul, abs_pow, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (hMr _) (by positivity)
    have hstep := h_add hcd_h hbdd_h (fun t ↦ hM₀ (h * t)) hMr_h 2 (by omega) hr (x / h)
    rw [iteratedDeriv_comp_const_mul 2 (hψ.of_le (by exact_mod_cast hr.le)) h (x / h),
      mul_div_cancel₀ x hh.ne', abs_mul, abs_pow, abs_of_pos hh] at hstep
    calc |iteratedDeriv 2 ψ x| ≤ (1 * (h ^ r * Mr) + C₀ * M₀) / h ^ 2 :=
          (le_div_iff₀' (pow_pos hh 2)).mpr hstep
      _ = h ^ ((r : ℝ) - 2) * Mr + C₀ * h ^ (-(2 : ℝ)) * M₀ := by
          rw [add_div, one_mul, mul_div_right_comm, ← Real.rpow_natCast h r, ← Real.rpow_ofNat h 2,
            ← Real.rpow_sub hh, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hh.le, mul_comm M₀,
            mul_assoc]
  by_cases hM0_zero : M₀ = 0
  · subst hM0_zero; simp only [mul_zero, add_zero] at hscaled
    refine (?_ : |iteratedDeriv 2 ψ x| ≤ 0).trans (by positivity)
    by_contra hpos; push Not at hpos
    by_cases hMr0 : Mr = 0
    · subst hMr0; linarith [hscaled one_pos x]
    · have hMr_pos : 0 < Mr := lt_of_le_of_ne hMr_nn (Ne.symm hMr0)
      set ε := |iteratedDeriv 2 ψ x| / (2 * Mr); have hε : 0 < ε := div_pos hpos (by positivity)
      set h : ℝ := ε ^ (1 / ((r : ℝ) - 2))
      have hle := hscaled (Real.rpow_pos_of_pos hε (1 / ((r : ℝ) - 2))) x
      rw [show h ^ ((r : ℝ) - 2) = ε by
        dsimp only [h]; rw [← Real.rpow_mul hε.le,
          one_div_mul_cancel (sub_ne_zero.mpr (by exact_mod_cast hr.ne')), Real.rpow_one],
        show ε * Mr = |iteratedDeriv 2 ψ x| / 2 by dsimp only [ε]; field_simp [hMr_pos.ne']] at hle
      linarith
  · have hM0_pos : 0 < M₀ := lt_of_le_of_ne hM₀_nn (Ne.symm hM0_zero)
    by_cases hMr_zero : Mr = 0
    · subst hMr_zero; simp only [mul_zero, zero_add] at hscaled
      refine (?_ : |iteratedDeriv 2 ψ x| ≤ 0).trans (by positivity)
      by_contra hpos; push Not at hpos
      set B := 2 * C₀ * M₀ / |iteratedDeriv 2 ψ x|; have hB : 0 < B := by positivity
      set h := Real.sqrt B + 1; have hh : 0 < h := by positivity
      have hsq : B < h ^ 2 := (Real.sq_sqrt hB.le).symm.trans_lt (by nlinarith [Real.sqrt_nonneg B])
      have hle := hscaled hh x; rw [Real.rpow_neg hh.le, Real.rpow_ofNat] at hle
      have hlt : C₀ * (h ^ 2)⁻¹ * M₀ < |iteratedDeriv 2 ψ x| / 2 := by
        rw [show C₀ * (h ^ 2)⁻¹ * M₀ = C₀ * M₀ / h ^ 2 by ring, div_lt_iff₀ (pow_pos hh 2),
          show C₀ * M₀ = (|iteratedDeriv 2 ψ x| / 2) * B by dsimp only [B]; field_simp [hpos.ne']]
        exact mul_lt_mul_of_pos_left hsq (half_pos hpos)
      linarith
    · have hMr_pos : 0 < Mr := lt_of_le_of_ne hMr_nn (Ne.symm hMr_zero)
      set h : ℝ := (M₀ / Mr) ^ (1 / (r : ℝ))
      have hh : 0 < h := Real.rpow_pos_of_pos (div_pos hM0_pos hMr_pos) _
      have ht1 : h ^ ((r : ℝ) - 2) * Mr = M₀ ^ (1 - (2 : ℝ) / r) * Mr ^ ((2 : ℝ) / r) := by
        dsimp only [h]; rw [← Real.rpow_mul (div_nonneg hM0_pos.le hMr_pos.le),
          show (1 / (r : ℝ)) * ((r : ℝ) - 2) = 1 - (2 : ℝ) / r by field_simp [hr_pos.ne'],
          Real.div_rpow hM0_pos.le hMr_pos.le, div_mul_eq_mul_div, mul_div_assoc]; congr 1
        rw [show Mr / Mr ^ (1 - (2 : ℝ) / r) = Mr ^ (1 : ℝ) / Mr ^ (1 - (2 : ℝ) / r) by
          rw [Real.rpow_one], ← Real.rpow_sub hMr_pos, sub_sub_cancel]
      have ht2 : h ^ (-(2 : ℝ)) * M₀ = M₀ ^ (1 - (2 : ℝ) / r) * Mr ^ ((2 : ℝ) / r) := by
        dsimp only [h]; rw [← Real.rpow_mul (div_nonneg hM0_pos.le hMr_pos.le),
          show (1 / (r : ℝ)) * (-(2 : ℝ)) = -((2 : ℝ) / r) by ring,
          Real.rpow_neg (div_nonneg hM0_pos.le hMr_pos.le),
          Real.div_rpow hM0_pos.le hMr_pos.le, inv_div,
          show (Mr ^ ((2 : ℝ) / r) / M₀ ^ ((2 : ℝ) / r)) * M₀ =
            (M₀ / M₀ ^ ((2 : ℝ) / r)) * Mr ^ ((2 : ℝ) / r) by ring]; congr 1
        rw [show M₀ / M₀ ^ ((2 : ℝ) / r) = M₀ ^ (1 : ℝ) / M₀ ^ ((2 : ℝ) / r) by
          rw [Real.rpow_one], ← Real.rpow_sub hM0_pos]
      calc |iteratedDeriv 2 ψ x|
          ≤ h ^ ((r : ℝ) - 2) * Mr + C₀ * (h ^ (-(2 : ℝ)) * M₀) := by linarith [hscaled hh x]
        _ = (1 + C₀) * M₀ ^ (1 - (2 : ℝ) / r) * Mr ^ ((2 : ℝ) / r) := by rw [ht1, ht2]; ring

private lemma dyadic_tail_rate_bound {m M₀ : ℕ} {s : ℝ} (hs : 0 < s) {g : C(𝕊 (m + 1), ℝ)}
    {v : ℕ → C(𝕊 (m + 1), ℝ)} (hmul : ℕ) (hhmul : 1 ≤ hmul)
    (hv_mem : ∀ k, M₀ ≤ k → v k ∈ polyRestrictionSubmodule (𝕊 (m + 1)) (hmul * 2 ^ k))
    (hv_tendsto : Tendsto v atTop (𝓝 g)) {C_b : ℝ} (hCb : 0 < C_b)
    (hblock : ∀ k, M₀ ≤ k → ‖v (k + 1) - v k‖ ≤ C_b * ((2 : ℝ) ^ (-k : ℤ)) ^ s) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → bestPolyError (𝕊 (m + 1)) n g ≤ C * (n : ℝ) ^ (-s) := by
  set q : ℝ := (2 : ℝ) ^ (-s); have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  have hq_pow (k : ℕ) : ((2 : ℝ) ^ (-k : ℤ)) ^ s = q ^ k := by
    rw [zpow_neg, zpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast q k, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have htail (k : ℕ) (hk : M₀ ≤ k) : ‖g - v k‖ ≤ (C_b / (1 - q)) * q ^ k := by
    have hblk (j : ℕ) : ‖v (k + j + 1) - v (k + j)‖ ≤ (C_b * q ^ k) * q ^ j :=
      (hblock (k + j) (by omega)).trans_eq (by rw [hq_pow (k + j), pow_add]; ring)
    have hgeom : HasSum (fun j : ℕ ↦ (C_b * q ^ k) * q ^ j) ((C_b / (1 - q)) * q ^ k) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left (C_b * q ^ k)
    have hsum : Summable fun j : ℕ ↦ v (k + j + 1) - v (k + j) :=
      Summable.of_norm_bounded hgeom.summable hblk
    have htele (J : ℕ) : v k + ∑ j ∈ Finset.range J, (v (k + j + 1) - v (k + j)) = v (k + J) := by
      induction J with
      | zero => simp
      | succ J ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
    have hlim1 : Tendsto (fun J : ℕ ↦ v (k + J)) atTop (𝓝 g) :=
      (hv_tendsto.comp (tendsto_add_atTop_nat k)).congr fun J ↦ congrArg v (add_comm J k)
    have heq := tendsto_nhds_unique hlim1
      ((tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat).congr htele)
    rw [show g - v k = ∑' j : ℕ, (v (k + j + 1) - v (k + j)) by rw [heq]; abel]
    exact tsum_of_norm_bounded hgeom hblk
  set N_cut : ℕ := hmul * 2 ^ M₀
  have hN_cut_pos : (0 : ℝ) < N_cut := by exact_mod_cast (by positivity : 0 < hmul * 2 ^ M₀)
  set C₁ : ℝ := (‖g‖ + 1) * (N_cut : ℝ) ^ s
  set C₂ : ℝ := (C_b / (1 - q)) * ((2 * hmul : ℕ) : ℝ) ^ s
  refine ⟨C₁ + C₂, by have : 0 < 1 - q := sub_pos.mpr hq_lt; positivity, fun n hn ↦ ?_⟩
  rcases le_or_gt n N_cut with hsmall | hlarge
  · have hns : (1 : ℝ) ≤ ((N_cut : ℝ) / (n : ℝ)) ^ s :=
      Real.one_le_rpow ((one_le_div (by exact_mod_cast hn)).mpr (by exact_mod_cast hsmall)) hs.le
    calc bestPolyError (𝕊 (m + 1)) n g
        ≤ (‖g‖ + 1) * ((N_cut : ℝ) / (n : ℝ)) ^ s := by
            linarith [bestPolyError_le_norm (𝕊 (m + 1)) n g,
              le_mul_of_one_le_right (by positivity : 0 ≤ ‖g‖ + 1) hns]
      _ = C₁ * (n : ℝ) ^ (-s) := by
            rw [Real.div_rpow hN_cut_pos.le (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n),
              div_eq_mul_inv, mul_assoc]
      _ ≤ (C₁ + C₂) * (n : ℝ) ^ (-s) := by
            have : 0 ≤ C₂ := by have : 0 < 1 - q := sub_pos.mpr hq_lt; positivity
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hdiv_ge : 2 ^ M₀ ≤ n / hmul :=
      (Nat.le_div_iff_mul_le hhmul).mpr (by rw [mul_comm]; exact hlarge.le)
    have hdiv_ne : n / hmul ≠ 0 :=
      Nat.ne_of_gt (lt_of_lt_of_le (Nat.one_le_pow M₀ 2 two_pos) hdiv_ge)
    set k : ℕ := Nat.log 2 (n / hmul)
    have hk_ge : M₀ ≤ k := by
      have hlog := Nat.log_mono_right (b := 2) hdiv_ge; rwa [Nat.log_pow one_lt_two] at hlog
    have hdeg_le : hmul * 2 ^ k ≤ n :=
      (Nat.mul_le_mul_left hmul (Nat.pow_log_le_self 2 hdiv_ne)).trans (Nat.mul_div_le n hmul)
    have hn_lt : (n : ℝ) < ((2 * hmul : ℕ) : ℝ) * (2 : ℝ) ^ k := by
      have h1 : n < hmul * (n / hmul + 1) := by
        have := Nat.div_add_mod n hmul; have := Nat.mod_lt n hhmul; nlinarith
      have h2 := Nat.lt_pow_succ_log_self one_lt_two (n / hmul)
      exact_mod_cast (by rw [pow_succ] at h2; nlinarith : n < 2 * hmul * 2 ^ k)
    have hpos_n : (0 : ℝ) < n := by exact_mod_cast hn
    have hqk_le : q ^ k ≤ ((2 * hmul : ℕ) : ℝ) ^ s * (n : ℝ) ^ (-s) := by
      rw [← hq_pow k, zpow_neg, zpow_natCast, Real.inv_rpow (by positivity),
        Real.rpow_neg hpos_n.le, mul_comm (((2 * hmul : ℕ) : ℝ) ^ s), ← div_eq_inv_mul,
        le_div_iff₀' (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow hpos_n.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hs.le
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos two_pos k)]; exact hn_lt.le
    calc bestPolyError (𝕊 (m + 1)) n g
        ≤ ‖g - v k‖ := (bestPolyError_antitone _ g hdeg_le).trans
            (bestPolyError_le_of_mem g (hv_mem k hk_ge))
      _ ≤ (C_b / (1 - q)) * (((2 * hmul : ℕ) : ℝ) ^ s * (n : ℝ) ^ (-s)) :=
            (htail k hk_ge).trans (mul_le_mul_of_nonneg_left hqk_le
              (by have : 0 < 1 - q := sub_pos.mpr hq_lt; positivity))
      _ = C₂ * (n : ℝ) ^ (-s) := by dsimp only [C₂]; ring
      _ ≤ (C₁ + C₂) * (n : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₁ by positivity]) (by positivity)

end OneDimTools

/-! ### Section 4: Direct Theorem for $m \ge 2$ (`3 ≤ m + 1`) and Main Equivalence -/

section DirectCaseHighDim

private lemma fin_sum_erase_two_high {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private lemma norm_toLp_top_eq {n : ℕ} (G : C(𝕊 n, ℝ)) :
    ‖ContinuousMap.toLp ∞ (σₛ n) ℝ G‖ = ‖G‖ := by
  refine le_antisymm ?_ ?_
  · simpa using Lp.norm_le_of_ae_bound (f := ContinuousMap.toLp ∞ (σₛ n) ℝ G) (C := ‖G‖)
      (norm_nonneg G) ((ContinuousMap.coeFn_toLp (p := ∞) (σₛ n) (𝕜 := ℝ) G).mono fun x hx ↦ by
        rw [hx]; exact G.norm_coe_le_norm x)
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro x
    set fLp : Lp ℝ ∞ (σₛ n) := ContinuousMap.toLp ∞ (σₛ n) ℝ G
    have hae : ∀ᵐ y ∂(σₛ n), ‖G y‖ ≤ ‖fLp‖ := by
      have htop : eLpNormEssSup (fLp : 𝕊 n → ℝ) (σₛ n) ≠ ∞ := by
        simpa only [eLpNorm_exponent_top (Lp.aestronglyMeasurable fLp)] using Lp.eLpNorm_ne_top fLp
      filter_upwards [ae_le_eLpNormEssSup (f := (fLp : 𝕊 n → ℝ)) (μ := σₛ n),
        ContinuousMap.coeFn_toLp (p := ∞) (σₛ n) (𝕜 := ℝ) G] with y hy1 hy2
      rw [← hy2, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable fLp), ← toReal_eNorm]
      exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hy1
    have : (σₛ n).IsOpenPosMeasure := instIsOpenPosMeasureToSphereVolume
    have huniv : {y : 𝕊 n | ‖G y‖ ≤ ‖fLp‖} = Set.univ := (isClosed_le G.continuous.norm
      continuous_const).ae_eq_univ_iff_eq.mp (MeasureTheory.ae_eq_univ.mpr hae)
    have hxmem : x ∈ {y : 𝕊 n | ‖G y‖ ≤ ‖fLp‖} := by rw [huniv]; trivial
    exact hxmem

private def sphereVL {n : ℕ} (N : ℕ) (hN : 1 ≤ N) (G : C(𝕊 n, ℝ)) : C(𝕊 n, ℝ) :=
  (sphereSurfaceArea n)⁻¹ •
    ⟨zonalConvFun n (zonalKernel n sphereSmoothCutoff N) (ContinuousMap.toLp ∞ (σₛ n) ℝ G),
      continuous_zonalConvFun
        (continuous_zonalKernel (B := 2) (fun _ ht ↦ sphereSmoothCutoff_eq_zero_of_two_le ht)
          hN).continuousOn (integrable_toSphere_of_lp (ContinuousMap.toLp ∞ (σₛ n) ℝ G))⟩

private lemma toLp_sphereVL {n : ℕ} (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) (G : C(𝕊 n, ℝ)) :
    ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereVL N hN G) =
      sphereDeLaValleePoussinLp n ∞ hn N hN (ContinuousMap.toLp ∞ (σₛ n) ℝ G) := by
  rw [sphereVL, map_smul, sphereDeLaValleePoussinLp_def, smul_apply, zonalConvLp_eq_toLp_continuous]

private lemma sphereVL_apply {n : ℕ} (N : ℕ) (hN : 1 ≤ N) (G : C(𝕊 n, ℝ)) (x : 𝕊 n) :
    sphereVL N hN G x = (sphereSurfaceArea n)⁻¹ *
      ∫ y : 𝕊 n, zonalKernel n sphereSmoothCutoff N ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * G y ∂(σₛ n) := by
  dsimp only [sphereVL]; rw [ContinuousMap.smul_apply, smul_eq_mul]; congr 1
  rw [ContinuousMap.coe_mk, zonalConvFun_def]
  exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := ∞) (σₛ n) (𝕜 := ℝ) G).mono
    fun y hy ↦ by dsimp only; rw [hy])

private lemma sphereVL_sub {n : ℕ} (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) (G₁ G₂ : C(𝕊 n, ℝ)) :
    sphereVL N hN (G₁ - G₂) = sphereVL N hN G₁ - sphereVL N hN G₂ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ContinuousMap.toLp_injective (p := ∞) (σₛ n) (𝕜 := ℝ) ?_
  rw [map_sub, toLp_sphereVL hn, map_sub, toLp_sphereVL hn, toLp_sphereVL hn, map_sub]

private lemma sphereVL_comm_sphereAngularDiff {m : ℕ} (hm : 2 ≤ m) (N : ℕ) (hN : 1 ≤ N)
    (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ) (G : C(𝕊 (m + 1), ℝ)) :
    sphereVL N hN (sphereAngularDiff m i j r θ G) =
      sphereAngularDiff m i j r θ (sphereVL N hN G) := by
  have hn : 3 ≤ m + 1 := by omega
  have hrot (H : C(𝕊 (m + 1), ℝ)) :
      sphereVL N hN (sphereRotOp m i j θ H) = sphereRotOp m i j θ (sphereVL N hN H) := by
    ext x; rw [sphereRotOp_apply, sphereVL_apply, sphereVL_apply]; congr 1
    have hmp := measurePreserving_spherePlaneRot (by omega : 1 ≤ m) i j θ
    rw [← hmp.integral_comp (spherePlaneRot m i j θ).measurableEmbedding
      (fun z : 𝕊 (m + 1) ↦ zonalKernel (m + 1) sphereSmoothCutoff N
        ⟪((spherePlaneRot m i j θ x) : 𝔼 (m + 1)), (z : 𝔼 (m + 1))⟫ * H z)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply]; rw [inner_spherePlaneRot, sphereRotOp_apply]
  induction r generalizing G with
  | zero => simp
  | succ k ih =>
    conv_rhs => rw [sphereAngularDiff_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply]
    rw [sphereAngularDiff_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, sphereVL_sub hn, ih, hrot, ih]

private lemma exists_poly_of_mem_spherePolyLpSubmodule {n d : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ ∞ (σₛ n)} (hf : f ∈ spherePolyLpSubmodule n ∞ d) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d ∧
      f = ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval P) ∧
      ‖weakSphereLaplaceBeltramiLinearMap n ∞ hn 1
        ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n ∞ hn d 1 hf⟩‖ ≤
        ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ‖sphereEval (angularDeriv ij.1 ij.2 (angularDeriv ij.1 ij.2 P))‖ := by
  have hdecomp : f = ∑ j ∈ Finset.range (d + 1), zonalProjectionLp n ∞ hn j f :=
    sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun k ↦ by
      rw [map_sub, map_sum, Finset.sum_congr rfl fun j _ ↦ show zonalProjectionLp n ∞ hn k
          (zonalProjectionLp n ∞ hn j f) = if j = k then zonalProjectionLp n ∞ hn k f else 0
        by rw [zonalProjectionLp_zonalProjectionLp]; simp only [eq_comm], Finset.sum_ite_eq']
      by_cases hkd : k ≤ d
      · rw [ite_eq_left (Finset.mem_range.mpr (by omega)), sub_self]
      · rw [ite_eq_right (by simp [Finset.mem_range]; omega), sub_zero]
        exact (mem_spherePolyLpSubmodule_iff hn).mp hf k (by omega)
  have hex (j : ℕ) : ∃ Pj : MvPolynomial (Fin n) ℝ, Pj ∈ harmonicSubmodule (Fin n) ℝ j ∧
      ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval Pj) = zonalProjectionLp n ∞ hn j f := by
    obtain ⟨Y, hY, hYeq⟩ := zonalProjectionLp_mem_map_sphericalHarmonicSubmodule hn j f
    obtain ⟨Pj, hPj, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY; exact ⟨Pj, hPj, hYeq⟩
  choose Pj hPj_mem hPj_eq using hex
  let P : MvPolynomial (Fin n) ℝ := ∑ j ∈ Finset.range (d + 1), Pj j
  have hP_deg : P.totalDegree ≤ d := totalDegree_finsetSum_le fun j hj ↦
    (mem_harmonicSubmodule_iff.mp (hPj_mem j)).1.totalDegree_le.trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hf_eq : f = ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval P) := by
    rw [hdecomp, map_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hPj_eq j).symm
  have hcas : (2 : ℝ) • weakSphereLaplaceBeltramiLinearMap n ∞ hn 1
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n ∞ hn d 1 hf⟩ = ∑ i : Fin n, ∑ j : Fin n,
        ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval (angularDeriv i j (angularDeriv i j P))) := by
    rw [weakSphereLaplaceBeltramiLinearMap_eq_sum_of_mem_spherePolyLpSubmodule hn hf,
      Finset.smul_sum]
    have hL2 (i j : Fin n) : ContinuousMap.toLp ∞ (σₛ n) ℝ
        (sphereEval (angularDeriv i j (angularDeriv i j P))) = ∑ k ∈ Finset.range (d + 1),
          ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval (angularDeriv i j (angularDeriv i j (Pj k)))) :=
      by dsimp only [P]; simp only [map_sum]
    simp_rw [hL2]; rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [← map_sum]
    rw [sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule (hPj_mem k), map_smul, map_smul,
      hPj_eq k, smul_smul, pow_one, Fintype.card_fin]; congr 1; push_cast; ring
  refine ⟨P, hP_deg, hf_eq, ?_⟩
  set pairs := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let f_term (ij : Fin n × Fin n) :=
    ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval (angularDeriv ij.1 ij.2 (angularDeriv ij.1 ij.2 P)))
  have hswap (i j : Fin n) :
      angularDeriv j i (angularDeriv j i P) = angularDeriv i j (angularDeriv i j P) := by
    have hneg (Q : MvPolynomial (Fin n) ℝ) : angularDeriv j i Q = -angularDeriv i j Q := by
      rw [angularDeriv_apply, angularDeriv_apply]; ring
    rw [hneg P, map_neg, hneg, neg_neg]
  have hsum_split :
      ∑ i : Fin n, ∑ j : Fin n, f_term (i, j) = (2 : ℝ) • ∑ ij ∈ pairs, f_term ij := by
    rw [← Fintype.sum_prod_type']
    have hdiag : ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), f_term ij = 0 :=
      Finset.sum_eq_zero fun ij hij ↦ by
        dsimp only [f_term]; rw [(Finset.mem_filter.mp hij).2, angularDeriv_self]; simp
    have hgt : ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), f_term ij =
        ∑ ij ∈ pairs, f_term ij := Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun p _ ↦ by dsimp only [f_term]; rw [hswap])
    have huniv : (Finset.univ : Finset (Fin n × Fin n)) = pairs ∪
        (Finset.univ.filter (fun p ↦ p.1 = p.2) ∪ Finset.univ.filter (fun p ↦ p.2 < p.1)) := by
      ext ⟨i, j⟩; simp only [pairs, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; exact lt_trichotomy i j
    have hdisj1 : Disjoint pairs
        (Finset.univ.filter (fun p ↦ p.1 = p.2) ∪ Finset.univ.filter (fun p ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with rfl | hgt' <;> omega
    have hdisj2 : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
        (Finset.univ.filter fun p ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [huniv, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hdiag, zero_add, hgt, two_smul]
  have hcas_norm := congrArg norm (hcas.trans hsum_split)
  rw [norm_smul, Real.norm_ofNat, norm_smul, Real.norm_ofNat] at hcas_norm
  rw [show ‖weakSphereLaplaceBeltramiLinearMap n ∞ hn 1
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n ∞ hn d 1 hf⟩‖ =
      ‖∑ ij ∈ pairs, f_term ij‖ by linarith]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ij _ ↦ norm_toLp_top_eq _)

private lemma sphereVL_mem_polyRestrictionSubmodule {n : ℕ} (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N)
    (G : C(𝕊 n, ℝ)) : sphereVL N hN G ∈ polyRestrictionSubmodule (𝕊 n) (2 * N) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨P, hP_deg, hP_eq, -⟩ := exists_poly_of_mem_spherePolyLpSubmodule hn
    (sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule (n := n) (p := ∞) hn N hN
      (ContinuousMap.toLp ∞ (σₛ n) ℝ G))
  rw [← toLp_sphereVL hn N hN G, ← evalOnSet_sphere_eq_sphereEval] at hP_eq
  exact mem_polyRestrictionSubmodule_iff.mpr
    ⟨P, hP_deg, (ContinuousMap.toLp_injective (p := ∞) (σₛ n) (𝕜 := ℝ) hP_eq).symm⟩

private lemma tendsto_sphereVL {n : ℕ} (hn : 3 ≤ n) (G : C(𝕊 n, ℝ)) :
    Tendsto (fun k : ℕ ↦ sphereVL (2 ^ k) (Nat.one_le_pow k 2 two_pos) G) atTop (𝓝 G) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C_V, hCV_pos, hCV⟩ := exists_opNorm_sphereDeLaValleePoussinLp_le hn
  rw [Metric.tendsto_atTop]; intro ε hε
  have hdense : G ∈ closure
      ((⨆ d : ℕ, sphericalHarmonicSubmodule (Fin n) d : Submodule ℝ _) : Set C(𝕊 n, ℝ)) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_iSup_sphericalHarmonicSubmodule]
    trivial
  obtain ⟨Y, hY, hGY⟩ := Metric.mem_closure_iff.mp hdense (ε / (2 * (1 + C_V))) (by positivity)
  rw [SetLike.mem_coe, iSup_sphericalHarmonicSubmodule_eq_range_sphereEval] at hY
  obtain ⟨P, rfl⟩ := hY
  have hGY' : ‖G - sphereEval P‖ < ε / (2 * (1 + C_V)) := by simpa [dist_eq_norm] using hGY
  have hP_mem_harm : ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval P) ∈
      spherePolyLpSubmodule n ∞ P.totalDegree := by
    have hle : (⨆ (d : ℕ) (_ : d ≤ P.totalDegree), sphericalHarmonicSubmodule (Fin n) d).map
        (ContinuousMap.toLp ∞ (σₛ n) ℝ).toLinearMap ≤ spherePolyLpSubmodule n ∞ P.totalDegree := by
      rw [Submodule.map_iSup]; refine iSup_le fun d ↦ ?_
      rw [Submodule.map_iSup]; exact iSup_le fun hd ↦ le_iSup_of_le d (le_iSup_of_le hd le_rfl)
    exact hle (Submodule.mem_map_of_mem
      (sphereEval_mem_biSup_sphericalHarmonicSubmodule (σ := Fin n) (p := P) le_rfl))
  refine ⟨P.totalDegree + 1, fun k hk ↦ ?_⟩
  have h2k : P.totalDegree ≤ 2 ^ k :=
    (Nat.le_succ _).trans (hk.trans (Nat.lt_pow_self one_lt_two).le)
  have hP_2k : ContinuousMap.toLp ∞ (σₛ n) ℝ (sphereEval P) ∈
      spherePolyLpSubmodule n ∞ (2 ^ k) := by
    rw [mem_spherePolyLpSubmodule_iff hn] at hP_mem_harm ⊢
    exact fun j hj ↦ hP_mem_harm j (h2k.trans_lt hj)
  have hrepro : sphereVL (2 ^ k) (Nat.one_le_pow k 2 two_pos) (sphereEval P) = sphereEval P :=
    ContinuousMap.toLp_injective (p := ∞) (σₛ n) (𝕜 := ℝ) <| (toLp_sphereVL hn _ _ _).trans <|
      sphereDeLaValleePoussinLp_eq_self_of_mem_spherePolyLpSubmodule hn (2 ^ k)
        (Nat.one_le_pow k 2 two_pos) hP_2k
  rw [dist_eq_norm, ← norm_toLp_top_eq, show sphereVL (2 ^ k) (Nat.one_le_pow k 2 two_pos) G - G =
      sphereVL (2 ^ k) (Nat.one_le_pow k 2 two_pos) (G - sphereEval P) - (G - sphereEval P) by
    rw [sphereVL_sub hn, hrepro]; abel, map_sub, toLp_sphereVL hn]
  have hop := (ContinuousLinearMap.le_opNorm
    (sphereDeLaValleePoussinLp n ∞ hn (2 ^ k) (Nat.one_le_pow k 2 two_pos))
    (ContinuousMap.toLp ∞ (σₛ n) ℝ (G - sphereEval P))).trans
    (mul_le_mul_of_nonneg_right (hCV ∞ (2 ^ k) (Nat.one_le_pow k 2 two_pos)) (norm_nonneg _))
  rw [norm_toLp_top_eq] at hop
  have h1 : ‖sphereDeLaValleePoussinLp n ∞ hn (2 ^ k)
      (Nat.one_le_pow k 2 two_pos) (ContinuousMap.toLp ∞ (σₛ n) ℝ (G - sphereEval P)) -
      ContinuousMap.toLp ∞ (σₛ n) ℝ (G - sphereEval P)‖ ≤ (1 + C_V) * ‖G - sphereEval P‖ := by
    have := norm_sub_le (sphereDeLaValleePoussinLp n ∞ hn (2 ^ k) (Nat.one_le_pow k 2 two_pos)
        (ContinuousMap.toLp ∞ (σₛ n) ℝ (G - sphereEval P)))
      (ContinuousMap.toLp ∞ (σₛ n) ℝ (G - sphereEval P))
    linarith [norm_toLp_top_eq (G - sphereEval P)]
  have h2 := mul_lt_mul_of_pos_left hGY' (by positivity : 0 < 1 + C_V)
  rw [show (1 + C_V) * (ε / (2 * (1 + C_V))) = ε / 2 by
    field_simp [(by positivity : 1 + C_V ≠ 0)]] at h2
  linarith

private lemma dyadic_sphereVL_block_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K₀ : ℕ) (C_J : ℝ), 1 ≤ K₀ ∧ 0 < C_J ∧ ∀ (k : ℕ), K₀ ≤ k → ∀ (G : C(𝕊 n, ℝ)),
      ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ 4 * 2 ^ k ∧
        sphereVL (2 ^ (k + 1)) (Nat.one_le_pow _ 2 two_pos) G -
          sphereVL (2 ^ k) (Nat.one_le_pow _ 2 two_pos) G = sphereEval P ∧
        ‖sphereEval P‖ ≤ C_J * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) *
          ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            ‖sphereEval (angularDeriv ij.1 ij.2 (angularDeriv ij.1 ij.2 P))‖ := by
  obtain ⟨Λ, hΛ_pos, C_DJ, hCDJ_pos, hDJ⟩ := norm_sub_sphereDeLaValleePoussinLp_le hn le_rfl
  set K₀ : ℕ := max 1 (Nat.clog 2 (⌈2 * Λ⌉₊ + 1))
  refine ⟨K₀, 2 * C_DJ * (2 * Λ) ^ 2, le_max_left _ _, by positivity, fun k hk G ↦ ?_⟩
  set M : ℕ := 2 ^ (k - 1); have hM : 1 ≤ M := Nat.one_le_pow _ 2 two_pos
  have h2M : 2 * M = 2 ^ k := by dsimp only [M]; rw [← pow_succ', show k - 1 + 1 = k by omega]
  set f₀ : Lp ℝ ∞ (σₛ n) := ContinuousMap.toLp ∞ (σₛ n) ℝ G
  let qC : C(𝕊 n, ℝ) := sphereVL (2 ^ (k + 1)) (Nat.one_le_pow _ 2 two_pos) G -
    sphereVL (2 ^ k) (Nat.one_le_pow _ 2 two_pos) G
  set qLp : Lp ℝ ∞ (σₛ n) := ContinuousMap.toLp ∞ (σₛ n) ℝ qC
  have hqLp_eq : qLp = sphereDeLaValleePoussinLp n ∞ hn (2 ^ (k + 1))
      (Nat.one_le_pow _ 2 two_pos) f₀ -
      sphereDeLaValleePoussinLp n ∞ hn (2 ^ k) (Nat.one_le_pow _ 2 two_pos) f₀ := by
    dsimp only [qLp, qC]; rw [map_sub, toLp_sphereVL hn, toLp_sphereVL hn]
  have hqLp_mem : qLp ∈ spherePolyLpSubmodule n ∞ (4 * 2 ^ k) := by
    rw [hqLp_eq]
    have h1 := sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule hn
      (2 ^ (k + 1)) (Nat.one_le_pow _ 2 two_pos) f₀
    rw [show 2 * 2 ^ (k + 1) = 4 * 2 ^ k by rw [pow_succ']; ring] at h1
    have h2 : sphereDeLaValleePoussinLp n ∞ hn (2 ^ k) (Nat.one_le_pow _ 2 two_pos) f₀ ∈
        spherePolyLpSubmodule n ∞ (4 * 2 ^ k) := by
      have h2' := sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule hn
        (2 ^ k) (Nat.one_le_pow _ 2 two_pos) f₀
      rw [mem_spherePolyLpSubmodule_iff hn] at h2' ⊢; exact fun j hj ↦ h2' j (by omega)
    exact Submodule.sub_mem _ h1 h2
  obtain ⟨P, hP_deg, hP_eq, hLap_le⟩ := exists_poly_of_mem_spherePolyLpSubmodule hn hqLp_mem
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hqC_eq : qC = sphereEval P := ContinuousMap.toLp_injective (p := ∞) (σₛ n) (𝕜 := ℝ) hP_eq
  have horth : sphereDeLaValleePoussinLp n ∞ hn M hM qLp = 0 := by
    have h1 := sphereDeLaValleePoussinLp_comp_sub_eq_zero hn hM
      (Nat.one_le_pow (k + 1) 2 two_pos) (by omega : 2 * M ≤ 2 ^ (k + 1)) f₀
    have h2 := sphereDeLaValleePoussinLp_comp_sub_eq_zero hn hM
      (Nat.one_le_pow k 2 two_pos) (by omega : 2 * M ≤ 2 ^ k) f₀
    rw [hqLp_eq, show sphereDeLaValleePoussinLp n ∞ hn (2 ^ (k + 1)) _ f₀ -
        sphereDeLaValleePoussinLp n ∞ hn (2 ^ k) _ f₀ =
        (f₀ - sphereDeLaValleePoussinLp n ∞ hn (2 ^ k) _ f₀) -
          (f₀ - sphereDeLaValleePoussinLp n ∞ hn (2 ^ (k + 1)) _ f₀) by abel,
      map_sub, h2, h1, sub_self]
  set t_k : ℝ := 2 * Λ * (2 : ℝ) ^ (-k : ℤ)
  have h2k_ge : 2 * Λ ≤ (2 : ℝ) ^ k := by
    have hpow := (Nat.le_pow_clog one_lt_two (⌈2 * Λ⌉₊ + 1)).trans
      (Nat.pow_le_pow_right two_pos ((le_max_right _ _).trans hk))
    have hcast : ((⌈2 * Λ⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow
    push_cast at hcast; linarith [Nat.le_ceil (2 * Λ)]
  have ht_k_pos : 0 < t_k := by positivity
  have ht_k_mem : t_k ∈ Set.Ioc (0 : ℝ) Real.pi := ⟨ht_k_pos, by
    have htk_le1 : t_k ≤ 1 := by
      dsimp only [t_k]; rw [zpow_neg, zpow_natCast]
      exact (mul_inv_le_iff₀ (pow_pos (two_pos : (0 : ℝ) < 2) k)).mpr (by linarith)
    linarith [Real.pi_gt_d2]⟩
  have hΛ_le_M : Λ / t_k ≤ (M : ℝ) := by
    have hM_eq : 2 * (M : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast h2M
    have hdiv_eq : Λ / t_k = (2 : ℝ) ^ k / 2 := by
      dsimp only [t_k]; rw [zpow_neg, zpow_natCast]
      field_simp [hΛ_pos.ne', (pow_pos (two_pos : (0 : ℝ) < 2) k).ne']
    linarith
  have hdjack := hDJ ∞ M hM ht_k_mem hΛ_le_M qLp; rw [horth, sub_zero] at hdjack
  have hpeetre := sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional hn 1 qLp
    ht_k_pos.le ht_k_mem.2
  have hk_bound := spherePeetreKFunctional_le_of_hasWeak hn 1 qLp ht_k_pos.le
    (hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn 1
      ⟨qLp, spherePolyLpSubmodule_le_sphereSobolevSubmodule n ∞ hn (4 * 2 ^ k) 1 hqLp_mem⟩)
  rw [sub_self, norm_zero, zero_add, mul_one] at hk_bound
  refine ⟨P, hP_deg, hqC_eq, ?_⟩; rw [← norm_toLp_top_eq, ← hP_eq]
  calc ‖qLp‖ ≤ C_DJ * ((2 : ℝ) ^ 1 * (t_k ^ 2 * ‖weakSphereLaplaceBeltramiLinearMap n ∞ hn 1
          ⟨qLp, spherePolyLpSubmodule_le_sphereSobolevSubmodule n ∞ hn (4 * 2 ^ k) 1 hqLp_mem⟩‖)) :=
        hdjack.trans (mul_le_mul_of_nonneg_left
          (hpeetre.trans (mul_le_mul_of_nonneg_left hk_bound (by positivity))) hCDJ_pos.le)
    _ ≤ 2 * C_DJ * (2 * Λ) ^ 2 * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) *
          ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            ‖sphereEval (angularDeriv ij.1 ij.2 (angularDeriv ij.1 ij.2 P))‖ := by
        rw [pow_one, show t_k ^ 2 = (2 * Λ) ^ 2 * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) by
          dsimp only [t_k]; ring]
        linarith [mul_le_mul_of_nonneg_left hLap_le
          (by positivity : 0 ≤ 2 * C_DJ * (2 * Λ) ^ 2 * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ))]

private lemma hasDerivAt_eval_spherePlaneRot {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (P : MvPolynomial (Fin (m + 1)) ℝ) (u : 𝕊 (m + 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ eval (fun k ↦ (spherePlaneRot m i j s u).1 k) P)
      (eval (fun k ↦ (spherePlaneRot m i j t u).1 k) (angularDeriv i j P)) t := by
  have hji : j ≠ i := Ne.symm hij
  have hcoord (k : Fin (m + 1)) : HasDerivAt (fun s : ℝ ↦ (spherePlaneRot m i j s u).1 k)
      (if k = i then -(spherePlaneRot m i j t u).1 j
       else if k = j then (spherePlaneRot m i j t u).1 i else 0) t := by
    simp_rw [spherePlaneRot_apply, ite_eq_right hij]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, hji]; exact (((Real.hasDerivAt_cos t).mul_const (u.1 i)).sub
        ((Real.hasDerivAt_sin t).mul_const (u.1 j))).congr_deriv (by ring)
    · by_cases hkj : k = j
      · simp only [hkj, hji, ↓reduceIte]; exact (((Real.hasDerivAt_sin t).mul_const (u.1 i)).add
          ((Real.hasDerivAt_cos t).mul_const (u.1 j))).congr_deriv (by ring)
      · simp only [hki, hkj, ↓reduceIte]; exact hasDerivAt_const t (u.1 k)
  refine ((P.hasFDerivAt_eval (fun k ↦ (spherePlaneRot m i j t u).1 k)).comp_hasDerivAt t
    (hasDerivAt_pi.mpr hcoord)).congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    angularDeriv_apply, map_sub, map_mul, eval_X]
  rw [fin_sum_erase_two_high hij, Finset.sum_eq_zero fun k hk ↦ by
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]]
  simp only [add_zero, ↓reduceIte, hji]; ring

private lemma iteratedDeriv_eval_spherePlaneRot {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) (l : ℕ)
    (P : MvPolynomial (Fin (m + 1)) ℝ) (u : 𝕊 (m + 1)) (t : ℝ) :
    iteratedDeriv l (fun s : ℝ ↦ eval (fun k ↦ (spherePlaneRot m i j s u).1 k) P) t =
      eval (fun k ↦ (spherePlaneRot m i j t u).1 k) ((angularDeriv i j)^[l] P) := by
  induction l generalizing P t with
  | zero => simp
  | succ l ih =>
    have hd : deriv (fun s : ℝ ↦ eval (fun k ↦ (spherePlaneRot m i j s u).1 k) P) =
        fun s : ℝ ↦ eval (fun k ↦ (spherePlaneRot m i j s u).1 k) (angularDeriv i j P) :=
      _root_.funext fun s ↦ (hasDerivAt_eval_spherePlaneRot hij P u s).deriv
    rw [iteratedDeriv_succ', hd, ih (angularDeriv i j P) t, Function.iterate_succ_apply]

private lemma sphereAngularDiff_eq_realFwdDiff (m : ℕ) (i j : Fin (m + 1)) (r : ℕ) (θ : ℝ)
    (G : C(𝕊 (m + 1), ℝ)) (u : 𝕊 (m + 1)) (α : ℝ) :
    sphereAngularDiff m i j r θ G (spherePlaneRot m i j α u) =
      realFwdDiff r θ (fun t ↦ G (spherePlaneRot m i j t u)) α := by
  induction r generalizing α with
  | zero => simp [realFwdDiff]
  | succ _ ih =>
    rw [sphereAngularDiff_succ, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.sub_apply, sphereRotOp_apply, realFwdDiff_succ,
      ih α, show spherePlaneRot m i j θ (spherePlaneRot m i j α u) =
        spherePlaneRot m i j (α + θ) u by rw [spherePlaneRot_add, Homeomorph.trans_apply],
      ih (α + θ)]

private lemma norm_angularDeriv_sq_le_landau {m D r' : ℕ} (hD : 1 ≤ D) (hr' : 2 < r') {C_LK : ℝ}
    (hCLK_pos : 0 < C_LK)
    (hLK : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ r' ψ → (∀ l ≤ r', ∃ B, ∀ x, |iteratedDeriv l ψ x| ≤ B) →
      ∀ {M₀ Mr : ℝ}, 0 ≤ M₀ → 0 ≤ Mr → (∀ x, |ψ x| ≤ M₀) → (∀ x, |iteratedDeriv r' ψ x| ≤ Mr) →
      ∀ x, |iteratedDeriv 2 ψ x| ≤ C_LK * M₀ ^ (1 - (2 : ℝ) / r') * Mr ^ ((2 : ℝ) / r'))
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP_deg : P.totalDegree ≤ D) {i j : Fin (m + 1)}
    (hij : i < j) {M : ℝ}
    (hM : ‖sphereAngularDiff m i j r' (1 / (2 * (r' : ℝ) * (D : ℝ))) (sphereEval P)‖ ≤ M) :
    ‖sphereEval (angularDeriv i j (angularDeriv i j P))‖ ≤ C_LK *
      ‖sphereEval P‖ ^ (1 - (2 : ℝ) / r') * (2 * (2 * (r' : ℝ) * (D : ℝ)) ^ r' * M) ^
        ((2 : ℝ) / r') := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans hM
  rw [ContinuousMap.norm_le _ (by positivity)]; intro u
  have hP_ev : sphereEval P = evalOnSet (𝕊 (m + 1)) P := evalOnSet_sphere_eq_sphereEval P ▸ rfl
  let Q_sub : AddCircle.trigPolySubspace (2 * Real.pi) D := ⟨orbitLift m i j
    (evalOnSet (𝕊 (m + 1)) P) u, orbitLift_evalOnSet_mem_trigPolySubspace i j hP_deg u⟩
  have hQ_im (x : AddCircle (2 * Real.pi)) :
      ((Q_sub : C(AddCircle (2 * Real.pi), ℂ)) x).im = 0 := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change (orbitLift m i j (evalOnSet (𝕊 (m + 1)) P) u (t : AddCircle (2 * Real.pi))).im = 0
    rw [orbitLift_coe]; exact Complex.ofReal_im _
  have hQ_fwd (t : ℝ) : ‖realFwdDiff r' (1 / (2 * (r' : ℝ) * (D : ℝ)))
      (fun s ↦ (Q_sub : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi))) t‖ ≤ M := by
    have h1 (s : ℝ) : (Q_sub : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi)) =
        (sphereEval P (spherePlaneRot m i j s u) : ℂ) := by
      change orbitLift m i j _ u (s : AddCircle (2 * Real.pi)) = _; rw [orbitLift_coe, hP_ev]
    simp_rw [h1, ← realFwdDiff_ofReal, Complex.norm_real,
      ← sphereAngularDiff_eq_realFwdDiff m i j r' _ (sphereEval P) u t]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans hM
  have hrev := norm_iterate_trigPolyDeriv_le_of_fwdDiff hD (by omega) Q_sub hQ_im hQ_fwd
  let ψ : ℝ → ℝ := fun s ↦ eval (fun k ↦ (spherePlaneRot m i j s u).1 k) P
  have hψ_ofReal (s : ℝ) : (ψ s : ℂ) =
      (Q_sub : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi)) := by
    change _ = orbitLift m i j (evalOnSet (𝕊 (m + 1)) P) u (s : AddCircle (2 * Real.pi))
    rw [orbitLift_coe, evalOnSet_apply]
  have hψ_eq : ψ = fun s : ℝ ↦
      ((Q_sub : C(AddCircle (2 * Real.pi), ℂ)) (s : AddCircle (2 * Real.pi))).re :=
    _root_.funext fun s : ℝ ↦ by rw [← hψ_ofReal s]; exact (Complex.ofReal_re _).symm
  have hψ_cd (l : ℕ) : ContDiff ℝ l ψ :=
    hψ_eq ▸ Complex.reCLM.contDiff.comp (contDiff_coe_trigPoly Q_sub l).1
  have hψ_iter_norm (l : ℕ) (s : ℝ) : |iteratedDeriv l ψ s| ≤
      ‖(((AddCircle.trigPolyDeriv (T := 2 * Real.pi) D)^[l] Q_sub :
        C(AddCircle (2 * Real.pi), ℂ)))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← iteratedDeriv_ofReal_comp hψ_cd l s,
      _root_.funext hψ_ofReal, (contDiff_coe_trigPoly Q_sub l).2 s]
    exact ContinuousMap.norm_coe_le_norm _ (s : AddCircle (2 * Real.pi))
  have hlk_at_0 := hLK (hψ_cd r') (fun l _ ↦ ⟨_, hψ_iter_norm l⟩) (norm_nonneg _) (by positivity)
    (fun s ↦ by simpa [ψ, sphereEval_apply] using
      (sphereEval P).norm_coe_le_norm (spherePlaneRot m i j s u))
    (fun s ↦ (hψ_iter_norm r' s).trans hrev) 0
  have hid2 := iteratedDeriv_eval_spherePlaneRot hij.ne 2 P u 0
  simp only [spherePlaneRot_zero, Homeomorph.refl_apply, id_eq, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply] at hid2
  rw [Real.norm_eq_abs, sphereEval_apply, ← hid2]; exact hlk_at_0

private lemma single_scale_rpow_algebra {r' k : ℕ} (hr' : 2 < r') {s C_J Np C_LK C_V C₁ X Y : ℝ}
    (hCJ : 0 < C_J) (hN : 0 ≤ Np) (hCLK : 0 < C_LK) (hCV : 0 < C_V) (hC₁ : 0 < C₁) (hX : 0 ≤ X)
    (hP_bound : X ≤ C_J * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) * Y)
    (hsum_le : Y ≤ Np * (C_LK * X ^ (1 - (2 : ℝ) / r') *
      (2 * (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)) ^ r' *
        (2 * C_V * C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s)) ^ ((2 : ℝ) / r'))) :
    X ≤ ((C_J * Np * C_LK * (2 : ℝ) ^ ((2 : ℝ) / r') * (8 * (r' : ℝ)) ^ (2 : ℕ) *
      (2 * C_V * C₁) ^ ((2 : ℝ) / r')) ^ ((r' : ℝ) / 2) + 1) * ((2 : ℝ) ^ (-k : ℤ)) ^ s := by
  have hr'_pos : (0 : ℝ) < r' := by exact_mod_cast (by omega : 0 < r')
  set A_const : ℝ := C_J * Np * C_LK *
    (2 : ℝ) ^ ((2 : ℝ) / r') * (8 * (r' : ℝ)) ^ (2 : ℕ) * (2 * C_V * C₁) ^ ((2 : ℝ) / r')
  have hA_nn : 0 ≤ A_const := by positivity
  by_cases hzero : X = 0
  · rw [hzero]; positivity
  · have hpos_norm : 0 < X := lt_of_le_of_ne hX (Ne.symm hzero)
    have hrpow_simp : ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) *
          (2 * (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)) ^ r' *
            (2 * C_V * C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s)) ^ ((2 : ℝ) / r') =
        (2 : ℝ) ^ ((2 : ℝ) / r') * (8 * (r' : ℝ)) ^ (2 : ℕ) *
          (2 * C_V * C₁) ^ ((2 : ℝ) / r') * (((2 : ℝ) ^ (-k : ℤ)) ^ s) ^ ((2 : ℝ) / r') := by
      have h1 : 2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ) = (8 * (r' : ℝ)) * (2 : ℝ) ^ k := by
        push_cast; ring
      have hexp_r : (r' : ℝ) * ((2 : ℝ) / r') = 2 := by field_simp [hr'_pos.ne']
      rw [h1, mul_assoc (2 : ℝ), Real.mul_rpow two_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (8 * (r' : ℝ) * (2 : ℝ) ^ k) r', ← Real.rpow_mul (by positivity),
        hexp_r, Real.rpow_ofNat, mul_pow, Real.mul_rpow (by positivity) (by positivity)]
      have hcancel : ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) * ((2 : ℝ) ^ k) ^ (2 : ℕ) = 1 := by
        rw [zpow_neg, zpow_natCast, inv_pow, inv_mul_cancel₀ (by positivity)]
      linear_combination (2 : ℝ) ^ ((2 : ℝ) / r') * (8 * (r' : ℝ)) ^ (2 : ℕ) *
        (2 * C_V * C₁) ^ ((2 : ℝ) / r') * (((2 : ℝ) ^ (-k : ℤ)) ^ s) ^ ((2 : ℝ) / r') * hcancel
    have hself_le : X ≤
        (A_const * (((2 : ℝ) ^ (-k : ℤ)) ^ s) ^ ((2 : ℝ) / r')) * X ^ (1 - (2 : ℝ) / r') := by
      calc X ≤ C_J * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) * (Np * (C_LK * X ^ (1 - (2 : ℝ) / r') *
                (2 * (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)) ^ r' *
                  (2 * C_V * C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s)) ^ ((2 : ℝ) / r'))) :=
            hP_bound.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        _ = C_J * Np * C_LK * (((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) *
              (2 * (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)) ^ r' *
                (2 * C_V * C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s)) ^ ((2 : ℝ) / r')) *
              X ^ (1 - (2 : ℝ) / r') := by ring
        _ = (A_const * (((2 : ℝ) ^ (-k : ℤ)) ^ s) ^ ((2 : ℝ) / r')) * X ^ (1 - (2 : ℝ) / r') := by
            rw [hrpow_simp]; dsimp only [A_const]; ring
    have hpow_div : X ^ ((2 : ℝ) / r') ≤
        A_const * (((2 : ℝ) ^ (-k : ℤ)) ^ s) ^ ((2 : ℝ) / r') :=
      le_of_mul_le_mul_right ((show X ^ ((2 : ℝ) / r') * X ^ (1 - (2 : ℝ) / r') = X by
        rw [← Real.rpow_add hpos_norm, add_sub_cancel, Real.rpow_one]).trans_le hself_le)
        (Real.rpow_pos_of_pos hpos_norm _)
    have hraise := Real.rpow_le_rpow (by positivity) hpow_div (div_nonneg hr'_pos.le zero_le_two)
    have hexp1 : ((2 : ℝ) / r') * ((r' : ℝ) / 2) = 1 := by field_simp [hr'_pos.ne']
    rw [← Real.rpow_mul hpos_norm.le, hexp1, Real.rpow_one, Real.mul_rpow hA_nn (by positivity),
      ← Real.rpow_mul (by positivity), hexp1, Real.rpow_one] at hraise
    exact hraise.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma single_scale_poly_norm_le {m r' k : ℕ} (hr' : 2 < r') {s C_J C_LK C_V C₁ : ℝ}
    (hCJ : 0 < C_J) (hCLK : 0 < C_LK) (hCV : 0 < C_V) (hC₁ : 0 < C₁)
    (hLK : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ r' ψ → (∀ l ≤ r', ∃ B, ∀ x, |iteratedDeriv l ψ x| ≤ B) →
      ∀ {M₀ Mr : ℝ}, 0 ≤ M₀ → 0 ≤ Mr → (∀ x, |ψ x| ≤ M₀) → (∀ x, |iteratedDeriv r' ψ x| ≤ Mr) →
      ∀ x, |iteratedDeriv 2 ψ x| ≤ C_LK * M₀ ^ (1 - (2 : ℝ) / r') * Mr ^ ((2 : ℝ) / r'))
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hP_deg : P.totalDegree ≤ 4 * 2 ^ k)
    (hP_bound : ‖sphereEval P‖ ≤ C_J * ((2 : ℝ) ^ (-k : ℤ)) ^ (2 : ℕ) *
      ∑ ij ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2),
        ‖sphereEval (angularDeriv ij.1 ij.2 (angularDeriv ij.1 ij.2 P))‖)
    (hdiff_P : ∀ i j : Fin (m + 1), i < j →
      ‖sphereAngularDiff m i j r' (1 / (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ))) (sphereEval P)‖ ≤
        2 * C_V * C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s) :
    ‖sphereEval P‖ ≤
      ((C_J * ((Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2).card : ℝ) *
        C_LK * (2 : ℝ) ^ ((2 : ℝ) / r') * (8 * (r' : ℝ)) ^ (2 : ℕ) *
        (2 * C_V * C₁) ^ ((2 : ℝ) / r')) ^ ((r' : ℝ) / 2) + 1) * ((2 : ℝ) ^ (-k : ℤ)) ^ s := by
  have hD : 1 ≤ 4 * 2 ^ k := by have := Nat.one_le_pow k 2 two_pos; omega
  set pairs := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2
  set B : ℝ := C_LK * ‖sphereEval P‖ ^ (1 - (2 : ℝ) / r') *
    (2 * (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ)) ^ r' *
      (2 * C_V * C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s)) ^ ((2 : ℝ) / r')
  refine single_scale_rpow_algebra hr' hCJ (Nat.cast_nonneg pairs.card) hCLK hCV hC₁
    (norm_nonneg (sphereEval P)) hP_bound ((Finset.sum_le_card_nsmul pairs
      (fun ij : Fin (m + 1) × Fin (m + 1) ↦
        ‖sphereEval (angularDeriv ij.1 ij.2 (angularDeriv ij.1 ij.2 P))‖) B fun ij hij ↦
      norm_angularDeriv_sq_le_landau (D := 4 * 2 ^ k) hD hr' hCLK hLK hP_deg
        (Finset.mem_filter.mp hij).2 (hdiff_P ij.1 ij.2 (Finset.mem_filter.mp hij).2)).trans_eq
      (nsmul_eq_mul pairs.card B))

private lemma bestPolyError_rate_of_sphereAngularModulus_rate_ge_two {m r : ℕ} (hm : 2 ≤ m)
    (hr : 1 ≤ r) {s : ℝ} (hs0 : 0 < s) (G : C(𝕊 (m + 1), ℝ))
    (hmod : ∃ C > 0, ∀ t : ℝ, 0 < t → sphereAngularModulus m r G t ≤ C * t ^ s) :
    ∃ C' > 0, ∀ n : ℕ, 1 ≤ n → bestPolyError (𝕊 (m + 1)) n G ≤ C' * (n : ℝ) ^ (-s) := by
  have hn : 3 ≤ m + 1 := by omega
  set r' : ℕ := 4 * r; have hr'_gt2 : 2 < r' := by omega
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hmod
  have hmod' (t : ℝ) (ht : 0 < t) :
      sphereAngularModulus m r' G t ≤ ((2 : ℝ) ^ (3 * r) * C₀) * t ^ s := by
    have hstep : sphereAngularModulus m (4 * r) G t ≤
        (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ r * sphereAngularModulus m r G t) := by
      rw [show 4 * r = 2 * (2 * r) by ring]
      exact (sphereAngularModulus_two_mul_le m (2 * r) G t).trans
        (mul_le_mul_of_nonneg_left (sphereAngularModulus_two_mul_le m r G t) (by positivity))
    refine hstep.trans ?_; rw [← mul_assoc, ← pow_add, show 2 * r + r = 3 * r by ring]
    exact (mul_le_mul_of_nonneg_left (hC₀ t ht) (by positivity)).trans_eq (mul_assoc _ _ _).symm
  set C₁ : ℝ := (2 : ℝ) ^ (3 * r) * C₀; have hC₁_pos : 0 < C₁ := by positivity
  obtain ⟨K₀, C_J, _, hCJ_pos, hDJ_blk⟩ := dyadic_sphereVL_block_bound hn
  obtain ⟨C_LK, hCLK_pos, hLK⟩ := exists_landau_kolmogorov_two hr'_gt2
  obtain ⟨C_V, hCV_pos, hCV⟩ := exists_opNorm_sphereDeLaValleePoussinLp_le hn
  have hVL_norm (N : ℕ) (hN : 1 ≤ N) (H : C(𝕊 (m + 1), ℝ)) : ‖sphereVL N hN H‖ ≤ C_V * ‖H‖ := by
    rw [← norm_toLp_top_eq, toLp_sphereVL hn]
    have hop := (ContinuousLinearMap.le_opNorm (sphereDeLaValleePoussinLp (m + 1) ∞ hn N hN)
      (ContinuousMap.toLp ∞ (σₛ (m + 1)) ℝ H)).trans
      (mul_le_mul_of_nonneg_right (hCV ∞ N hN) (norm_nonneg _))
    rwa [norm_toLp_top_eq] at hop
  let pairs := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2
  let C_blk : ℝ := (C_J * (pairs.card : ℝ) * C_LK * (2 : ℝ) ^ ((2 : ℝ) / r') *
    (8 * (r' : ℝ)) ^ (2 : ℕ) * (2 * C_V * C₁) ^ ((2 : ℝ) / r')) ^ ((r' : ℝ) / 2) + 1
  have hCblk_pos : 0 < C_blk := by dsimp only [C_blk]; positivity
  have hblock (k : ℕ) (hk : K₀ ≤ k) :
      ‖sphereVL (2 ^ (k + 1)) (Nat.one_le_pow (k + 1) 2 two_pos) G -
        sphereVL (2 ^ k) (Nat.one_le_pow k 2 two_pos) G‖ ≤ C_blk * ((2 : ℝ) ^ (-k : ℤ)) ^ s := by
    obtain ⟨P, hP_deg, hP_eq, hP_bound⟩ := hDJ_blk k hk G; rw [hP_eq]
    refine single_scale_poly_norm_le hr'_gt2 hCJ_pos hCLK_pos hCV_pos hC₁_pos hLK
      hP_deg hP_bound fun i j hij ↦ ?_
    set θ_k : ℝ := 1 / (2 * (r' : ℝ) * ((4 * 2 ^ k : ℕ) : ℝ))
    have hθ_k_pos : 0 < θ_k := by
      have : (0 : ℝ) < r' := by exact_mod_cast (by omega : 0 < r')
      have : (0 : ℝ) < (4 * 2 ^ k : ℕ) := by
        exact_mod_cast Nat.mul_pos (by norm_num) (Nat.one_le_pow k 2 two_pos)
      positivity
    have hθ_k_le : θ_k ≤ (2 : ℝ) ^ (-k : ℤ) := by
      dsimp only [θ_k]; rw [zpow_neg, zpow_natCast, one_div]
      have hr1 : (1 : ℝ) ≤ r' := by exact_mod_cast (by omega : 1 ≤ r')
      have hp2k : (0 : ℝ) < 2 ^ k := by positivity
      exact inv_anti₀ hp2k (by push_cast; nlinarith)
    rw [← hP_eq, map_sub, ← sphereVL_comm_sphereAngularDiff hm,
      ← sphereVL_comm_sphereAngularDiff hm]
    set ΔG := sphereAngularDiff m i j r' θ_k G
    have hΔG_le : ‖ΔG‖ ≤ C₁ * ((2 : ℝ) ^ (-k : ℤ)) ^ s :=
      (le_sphereAngularModulus (by omega) hij G ⟨by linarith, hθ_k_le⟩).trans
        (hmod' _ (by positivity))
    exact ((norm_sub_le _ _).trans (add_le_add (hVL_norm _ _ ΔG) (hVL_norm _ _ ΔG))).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hΔG_le hCV_pos.le])
  exact dyadic_tail_rate_bound (m := m) (M₀ := K₀)
    (v := fun k ↦ sphereVL (2 ^ k) (Nat.one_le_pow k 2 two_pos) G) hs0 2 (by norm_num)
    (fun k _ ↦ sphereVL_mem_polyRestrictionSubmodule hn (2 ^ k) (Nat.one_le_pow k 2 two_pos) G)
    (tendsto_sphereVL hn G) hCblk_pos hblock

/-- **Dai–Xu Angular Modulus Equivalence on the Sphere**:
for every `m ≥ 1`, `r ≥ 1`, `0 < s < r`, and `G : C(𝕊 (m + 1), ℝ)`, best uniform polynomial
approximation error on `𝕊 (m + 1)` decays as $O(k^{-s})$ if and only if the `r`-th angular modulus
of smoothness `sphereAngularModulus m r G t` decays as $O(t^s)`. -/
theorem bestPolyError_sphere_rate_iff_sphereAngularModulus_rate {m r : ℕ} (hm : 1 ≤ m)
    (hr : 1 ≤ r) {s : ℝ} (hs0 : 0 < s) (hsr : s < (r : ℝ)) (G : C(𝕊 (m + 1), ℝ)) :
    (∃ C > 0, ∀ k : ℕ, 1 ≤ k → bestPolyError (𝕊 (m + 1)) k G ≤ C * (k : ℝ) ^ (-s)) ↔
      (∃ C > 0, ∀ t : ℝ, 0 < t → sphereAngularModulus m r G t ≤ C * t ^ s) := by
  refine ⟨sphereAngularModulus_rate_of_bestPolyError_rate hs0 hsr G, fun hmod ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact bestPolyError_rate_of_sphereAngularModulus_rate_one hr G hmod
  · exact bestPolyError_rate_of_sphereAngularModulus_rate_ge_two hm2 hr hs0 G hmod

/-- **Small-Step Dai–Xu Angular Modulus Equivalence on the Sphere**:
for every `m ≥ 1`, `r ≥ 1`, `0 < s < r`, and `G : C(𝕊 (m + 1), ℝ)`, best uniform polynomial
approximation error on `𝕊 (m + 1)` decays as $O(k^{-s})$ if and only if there exist `δ > 0` and
`C > 0` such that `sphereAngularModulus m r G t ≤ C * t ^ s` for all `0 < t ≤ δ`. -/
theorem bestPolyError_sphere_rate_iff_sphereAngularModulus_rate_small {m r : ℕ} (hm : 1 ≤ m)
    (hr : 1 ≤ r) {s : ℝ} (hs0 : 0 < s) (hsr : s < (r : ℝ)) (G : C(𝕊 (m + 1), ℝ)) :
    (∃ C > 0, ∀ k : ℕ, 1 ≤ k → bestPolyError (𝕊 (m + 1)) k G ≤ C * (k : ℝ) ^ (-s)) ↔
      (∃ δ > 0, ∃ C > 0, ∀ t : ℝ, 0 < t → t ≤ δ → sphereAngularModulus m r G t ≤ C * t ^ s) := by
  rw [bestPolyError_sphere_rate_iff_sphereAngularModulus_rate hm hr hs0 hsr G]
  refine ⟨fun ⟨C, hC_pos, hC⟩ ↦ ⟨1, one_pos, C, hC_pos, fun t ht _ ↦ hC t ht⟩, ?_⟩
  rintro ⟨δ, hδ_pos, C, hC_pos, hC⟩
  set C_big : ℝ := ((2 : ℝ) ^ r * ‖G‖ + 1) / δ ^ s; have hC_big_pos : 0 < C_big := by positivity
  refine ⟨max C C_big, lt_max_of_lt_left hC_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt t δ with htδ | hδt
  · exact (hC t ht htδ).trans
      (mul_le_mul_of_nonneg_right (le_max_left C C_big) (Real.rpow_nonneg ht.le _))
  · have h1 : (1 : ℝ) ≤ (t / δ) ^ s := Real.one_le_rpow ((one_le_div hδ_pos).mpr hδt.le) hs0.le
    calc sphereAngularModulus m r G t
        ≤ (2 : ℝ) ^ r * ‖G‖ + 1 := by linarith [sphereAngularModulus_le_two_pow_mul_norm m r G t]
      _ ≤ ((2 : ℝ) ^ r * ‖G‖ + 1) * (t / δ) ^ s := le_mul_of_one_le_right (by positivity) h1
      _ = C_big * t ^ s := by dsimp only [C_big]; rw [Real.div_rpow ht.le hδ_pos.le s]; ring
      _ ≤ max C C_big * t ^ s :=
          mul_le_mul_of_nonneg_right (le_max_right C C_big) (Real.rpow_nonneg ht.le _)

end DirectCaseHighDim

end MvPolynomial
