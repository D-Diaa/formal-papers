module

public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Iterated Normalized Upper-Half-Plane Derivatives and Bol–Cohen Quasi-Modularity

On the upper half-plane $\mathbb{H} = \{\tau \in \mathbb{C} : \mathrm{Im}\,\tau > 0\}$, the
Fourier-normalized derivative $D := (2\pi i)^{-1}\frac{d}{d\tau}$ breaks weight-$k$ slash
modularity by introducing the logarithmic automorphy connection
$\eta_g(\tau) := (2\pi i)^{-1} c / (c\tau + d)$. This module develops the iterated normalized
derivatives `Derivative.iteratedNormalizedDeriv` along with their linearity, Leibniz, and cusp-decay
laws, the Riccati differential equation and affine cocycle laws of
`ModularForm.automorphyLogDeriv`, and the all-order Bol–Cohen iterated slash quasi-modularity
expansion (`ModularForm.iteratedNormalizedDeriv_slash`).

## Main declarations

- `Derivative.iteratedNormalizedDeriv`, `Derivative.iteratedNormalizedDeriv_mdifferentiable`,
  `Derivative.iteratedNormalizedDeriv_mul`,
  `Derivative.isBoundedAtImInfty_iteratedNormalizedDeriv`,
  `Derivative.isZeroAtImInfty_iteratedNormalizedDeriv`
- `ModularForm.automorphyLogDeriv`, `ModularForm.automorphyLogDeriv_mdifferentiable`,
  `ModularForm.normalizedDerivOfComplex_automorphyLogDeriv`,
  `ModularForm.normalizedDerivOfComplex_automorphyLogDeriv_pow`,
  `ModularForm.automorphyLogDeriv_mul`, `ModularForm.automorphyLogDeriv_mul_of_det_pos`
- `ModularForm.normalizedDerivOfComplex_slash_eq_automorphyLogDeriv`,
  `ModularForm.iteratedNormalizedDeriv_slash`,
  `ModularForm.iteratedNormalizedDeriv_slash_of_det_eq_one`,
  `ModularForm.iteratedNormalizedDeriv_of_slash_eq`,
  `ModularForm.iteratedNormalizedDeriv_SL_slash`
-/

@[expose] public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Polynomial OnePoint
open scoped Manifold MatrixGroups ModularForm Topology

/-! ### 1. Iterated Normalized Upper-Half-Plane Derivatives -/

namespace Derivative

/-- The `r`-fold iterate $D^r F$ of the normalized upper-half-plane derivative
$D = (2\pi i)^{-1} \frac{d}{d\tau}$ on functions $F : \mathbb{H} \to \mathbb{C}$. -/
def iteratedNormalizedDeriv (r : ℕ) (F : ℍ → ℂ) : ℍ → ℂ := D^[r] F

/-- Definitional unfolding of `iteratedNormalizedDeriv` as `D^[r]`. -/
theorem iteratedNormalizedDeriv_def (r : ℕ) (F : ℍ → ℂ) :
    iteratedNormalizedDeriv r F = D^[r] F := rfl

/-- At order `0`, `iteratedNormalizedDeriv` is the identity map. -/
@[simp, grind =]
theorem iteratedNormalizedDeriv_zero (F : ℍ → ℂ) : iteratedNormalizedDeriv 0 F = F := rfl

/-- Step recurrence `D^(r + 1) F = D (D^r F)` for `iteratedNormalizedDeriv`. -/
@[simp, grind =]
theorem iteratedNormalizedDeriv_succ (r : ℕ) (F : ℍ → ℂ) :
    iteratedNormalizedDeriv (r + 1) F = D (iteratedNormalizedDeriv r F) :=
  Function.iterate_succ_apply' D r F

/-- At order `1`, `iteratedNormalizedDeriv` coincides with `D`. -/
@[simp, grind =]
theorem iteratedNormalizedDeriv_one (F : ℍ → ℂ) : iteratedNormalizedDeriv 1 F = D F := rfl

/-- Iterated normalized differentiation preserves holomorphicity on $\mathbb{H}$. -/
theorem iteratedNormalizedDeriv_mdifferentiable {F : ℍ → ℂ} (hF : MDiff F) (r : ℕ) :
    MDiff (iteratedNormalizedDeriv r F) := by
  induction r with
  | zero => exact hF
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ]; exact normalizedDerivOfComplex_mdifferentiable ih

/-- The normalized derivative of the zero function vanishes identically. -/
@[simp]
theorem normalizedDerivOfComplex_zero : D (0 : ℍ → ℂ) = 0 := normalizedDerivOfComplex_const 0

/-- Finite-sum linearity of the normalized derivative $D$ on holomorphic summands. -/
theorem normalizedDerivOfComplex_sum {ι : Type*} (s : Finset ι) (A : ι → ℍ → ℂ)
    (hA : ∀ i ∈ s, MDiff (A i)) :
    D (∑ i ∈ s, A i) = ∑ i ∈ s, D (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat iht =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      normalizedDerivOfComplex_add _ _ (hA a (Finset.mem_insert_self a t))
        (MDifferentiable.sum fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)),
      iht (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]

/-- Every iterate `D^r 0` vanishes identically. -/
@[simp]
theorem iteratedNormalizedDeriv_zero_fun (r : ℕ) :
    iteratedNormalizedDeriv r (0 : ℍ → ℂ) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iteratedNormalizedDeriv_succ, ih, normalizedDerivOfComplex_zero]

/-- Every positive iterate `D^r c` (`1 ≤ r`) of a constant function vanishes identically. -/
theorem iteratedNormalizedDeriv_const (c : ℂ) {r : ℕ} (hr : 1 ≤ r) :
    iteratedNormalizedDeriv r (fun _ : ℍ ↦ c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m with
  | zero => simp [normalizedDerivOfComplex_const]
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, iteratedNormalizedDeriv_succ, ih,
      normalizedDerivOfComplex_zero]

/-- Additivity of `iteratedNormalizedDeriv` on holomorphic functions. -/
theorem iteratedNormalizedDeriv_add {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (r : ℕ) :
    iteratedNormalizedDeriv r (F + G) =
      iteratedNormalizedDeriv r F + iteratedNormalizedDeriv r G := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ, ih,
      normalizedDerivOfComplex_add _ _ (iteratedNormalizedDeriv_mdifferentiable hF r)
        (iteratedNormalizedDeriv_mdifferentiable hG r),
      iteratedNormalizedDeriv_succ, iteratedNormalizedDeriv_succ]

/-- Subtraction linearity of `iteratedNormalizedDeriv` on holomorphic functions. -/
theorem iteratedNormalizedDeriv_sub {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (r : ℕ) :
    iteratedNormalizedDeriv r (F - G) =
      iteratedNormalizedDeriv r F - iteratedNormalizedDeriv r G := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ, ih,
      normalizedDerivOfComplex_sub _ _ (iteratedNormalizedDeriv_mdifferentiable hF r)
        (iteratedNormalizedDeriv_mdifferentiable hG r),
      iteratedNormalizedDeriv_succ, iteratedNormalizedDeriv_succ]

/-- Complex scalar linearity of `iteratedNormalizedDeriv` on holomorphic functions. -/
theorem iteratedNormalizedDeriv_smul (c : ℂ) {F : ℍ → ℂ} (hF : MDiff F) (r : ℕ) :
    iteratedNormalizedDeriv r (c • F) = c • iteratedNormalizedDeriv r F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ, ih,
      normalizedDerivOfComplex_smul c _ (iteratedNormalizedDeriv_mdifferentiable hF r),
      iteratedNormalizedDeriv_succ]

/-- Negation linearity of `iteratedNormalizedDeriv` on holomorphic functions. -/
theorem iteratedNormalizedDeriv_neg {F : ℍ → ℂ} (hF : MDiff F) (r : ℕ) :
    iteratedNormalizedDeriv r (-F) = -iteratedNormalizedDeriv r F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ, ih,
      normalizedDerivOfComplex_neg _ (iteratedNormalizedDeriv_mdifferentiable hF r),
      iteratedNormalizedDeriv_succ]

/-- Finite-sum linearity of `iteratedNormalizedDeriv` on holomorphic summands. -/
theorem iteratedNormalizedDeriv_sum {ι : Type*} (s : Finset ι) (A : ι → ℍ → ℂ)
    (hA : ∀ i ∈ s, MDiff (A i)) (r : ℕ) :
    iteratedNormalizedDeriv r (∑ i ∈ s, A i) = ∑ i ∈ s, iteratedNormalizedDeriv r (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat iht =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      iteratedNormalizedDeriv_add (hA a (Finset.mem_insert_self a t))
        (MDifferentiable.sum fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) r,
      iht (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]

/-- Binomial Leibniz rule for iterated normalized derivatives of holomorphic functions on
$\mathbb{H}$. -/
theorem iteratedNormalizedDeriv_mul {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (r : ℕ) :
    iteratedNormalizedDeriv r (F * G) =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℂ) • (iteratedNormalizedDeriv j F * iteratedNormalizedDeriv (r - j) G) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ, ih, normalizedDerivOfComplex_sum _ _ (fun j _ ↦
      ((iteratedNormalizedDeriv_mdifferentiable hF j).mul
        (iteratedNormalizedDeriv_mdifferentiable hG (r - j))).const_smul _)]
    have hstep : ∀ j ∈ Finset.range (r + 1),
        D ((r.choose j : ℂ) • (iteratedNormalizedDeriv j F * iteratedNormalizedDeriv (r - j) G)) =
          (r.choose j : ℂ) •
            (iteratedNormalizedDeriv (j + 1) F * iteratedNormalizedDeriv (r - j) G) +
          (r.choose j : ℂ) •
            (iteratedNormalizedDeriv j F * iteratedNormalizedDeriv (r - j + 1) G) := by
      intro j _
      have hFj := iteratedNormalizedDeriv_mdifferentiable hF j
      have hGj := iteratedNormalizedDeriv_mdifferentiable hG (r - j)
      rw [normalizedDerivOfComplex_smul _ _ (hFj.mul hGj),
        normalizedDerivOfComplex_mul _ _ hFj hGj, smul_add,
        ← iteratedNormalizedDeriv_succ, ← iteratedNormalizedDeriv_succ]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    ext z
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ _ r,
      Finset.sum_range_succ' (fun k ↦ (r.choose k : ℂ) *
        (iteratedNormalizedDeriv k F z * iteratedNormalizedDeriv (r - k + 1) G z)) r,
      Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ _ r]
    have hcomb : ∀ k ∈ Finset.range r,
        (r.choose k : ℂ) *
          (iteratedNormalizedDeriv (k + 1) F z * iteratedNormalizedDeriv (r - k) G z) +
        (r.choose (k + 1) : ℂ) *
          (iteratedNormalizedDeriv (k + 1) F z * iteratedNormalizedDeriv (r - (k + 1) + 1) G z) =
        ((r + 1).choose (k + 1) : ℂ) *
          (iteratedNormalizedDeriv (k + 1) F z *
            iteratedNormalizedDeriv (r + 1 - (k + 1)) G z) := by
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      rw [show r - (k + 1) + 1 = r - k by omega, show r + 1 - (k + 1) = r - k by omega,
        Nat.choose_succ_succ r k, Nat.cast_add]; ring
    have hsum := Finset.sum_congr rfl hcomb
    rw [Finset.sum_add_distrib] at hsum
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
      Nat.sub_zero]
    linear_combination hsum

/-- Every iterate $D^r F$ of a holomorphic function $F$ bounded as $\mathrm{Im}\,\tau \to +\infty$
remains bounded as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem isBoundedAtImInfty_iteratedNormalizedDeriv {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) (r : ℕ) :
    IsBoundedAtImInfty (iteratedNormalizedDeriv r F) := by
  induction r with
  | zero => exact hb
  | succ r ih =>
    rw [iteratedNormalizedDeriv_succ]
    exact isBoundedAtImInfty_normalizedDerivOfComplex
      (iteratedNormalizedDeriv_mdifferentiable hF r) ih

/-- Every positive iterate $D^r F$ ($r \ge 1$) of a holomorphic function $F$ bounded as
$\mathrm{Im}\,\tau \to +\infty$ tends to $0$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem isZeroAtImInfty_iteratedNormalizedDeriv {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) {r : ℕ} (hr : 1 ≤ r) :
    IsZeroAtImInfty (iteratedNormalizedDeriv r F) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm 1 m, iteratedNormalizedDeriv_succ]
  exact isZeroAtImInfty_normalizedDerivOfComplex (iteratedNormalizedDeriv_mdifferentiable hF m)
    (isBoundedAtImInfty_iteratedNormalizedDeriv hF hb m)

end Derivative

/-! ### 2. Logarithmic Automorphy Connection and Riccati / Cocycle Laws -/

namespace ModularForm

open Derivative

/-- The logarithmic automorphy connection $\eta_g(\tau) := (2\pi i)^{-1} c / (c\tau + d)$ on the
upper half-plane $\mathbb{H}$ associated to $g \in \mathrm{GL}_2(\mathbb{R})$. -/
def automorphyLogDeriv (g : GL (Fin 2) ℝ) (τ : ℍ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ((g 1 0 : ℂ) / UpperHalfPlane.denom g τ)

/-- Function-level formula for `automorphyLogDeriv`. -/
theorem automorphyLogDeriv_def (g : GL (Fin 2) ℝ) :
    automorphyLogDeriv g =
      fun τ : ℍ ↦ (2 * Real.pi * Complex.I)⁻¹ * ((g 1 0 : ℂ) / UpperHalfPlane.denom g τ) := rfl

/-- Pointwise evaluation formula for `automorphyLogDeriv`. -/
@[simp, grind =]
theorem automorphyLogDeriv_apply (g : GL (Fin 2) ℝ) (τ : ℍ) :
    automorphyLogDeriv g τ =
      (2 * Real.pi * Complex.I)⁻¹ * ((g 1 0 : ℂ) / UpperHalfPlane.denom g τ) := rfl

/-- The logarithmic automorphy connection $\eta_g$ vanishes identically whenever $g_{1, 0} = 0$. -/
theorem automorphyLogDeriv_of_apply_one_zero_eq_zero {g : GL (Fin 2) ℝ} (hg : g 1 0 = 0) :
    automorphyLogDeriv g = 0 := by ext τ; simp [automorphyLogDeriv_apply, hg]

/-- At the identity matrix `1`, `automorphyLogDeriv` vanishes identically. -/
@[simp, grind =]
theorem automorphyLogDeriv_one : automorphyLogDeriv 1 = 0 :=
  automorphyLogDeriv_of_apply_one_zero_eq_zero (by simp)

/-- Invariance of `automorphyLogDeriv` under negating the matrix `g`. -/
@[simp, grind =]
theorem automorphyLogDeriv_neg (g : GL (Fin 2) ℝ) :
    automorphyLogDeriv (-g) = automorphyLogDeriv g := by
  ext τ; simp [automorphyLogDeriv_apply, neg_div_neg_eq]

/-- For every $g \in \mathrm{GL}_2(\mathbb{R})$, the logarithmic automorphy connection
$\eta_g : \mathbb{H} \to \mathbb{C}$ is holomorphic on $\mathbb{H}$. -/
theorem automorphyLogDeriv_mdifferentiable (g : GL (Fin 2) ℝ) :
    MDiff (automorphyLogDeriv g) := by
  have h : automorphyLogDeriv g =
      fun τ : ℍ ↦ ((2 * Real.pi * Complex.I)⁻¹ * (g 1 0 : ℂ)) * (UpperHalfPlane.denom g τ)⁻¹ := by
    ext τ; simp [automorphyLogDeriv_apply, div_eq_mul_inv, mul_assoc]
  rw [h]; exact mdifferentiable_const.mul (mdifferentiable_inv_denom g)

/-- Quadratic Riccati differential equation $D\eta_g = -\eta_g^2$ for the logarithmic automorphy
connection. -/
theorem normalizedDerivOfComplex_automorphyLogDeriv (g : GL (Fin 2) ℝ) :
    D (automorphyLogDeriv g) = -automorphyLogDeriv g ^ 2 := by
  ext τ
  have hd : HasDerivAt (fun w : ℂ ↦ (2 * (π : ℂ) * I)⁻¹ * ((g 1 0 : ℂ) * (denom g w)⁻¹))
      ((2 * (π : ℂ) * I)⁻¹ *
        ((g 1 0 : ℂ) * ((-1 : ℤ) * (g 1 0 : ℂ) * denom g τ ^ (-1 - 1 : ℤ)))) ↑τ := by
    simpa [zpow_neg_one] using
      ((hasDerivAt_denom_zpow g (-1) τ).const_mul (g 1 0 : ℂ)).const_mul (2 * (π : ℂ) * I)⁻¹
  have hev : (automorphyLogDeriv g ∘ ofComplex) =ᶠ[𝓝 ↑τ]
      fun w : ℂ ↦ (2 * (π : ℂ) * I)⁻¹ * ((g 1 0 : ℂ) * (denom g w)⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [automorphyLogDeriv_apply, ofComplex_apply_of_im_pos hw, div_eq_mul_inv]
  simp only [normalizedDerivOfComplex, (hd.congr_of_eventuallyEq hev).deriv,
    Pi.neg_apply, Pi.pow_apply, automorphyLogDeriv_apply]
  have hz : denom g τ ≠ 0 := denom_ne_zero g τ
  rw [show (-1 - 1 : ℤ) = -2 by norm_num, zpow_neg, zpow_two]
  field_simp [hz]; ring

/-- Power rule $D(\eta_g^j) = -j\,\eta_g^{j + 1}$ for powers of the logarithmic automorphy
connection. -/
theorem normalizedDerivOfComplex_automorphyLogDeriv_pow (g : GL (Fin 2) ℝ) (j : ℕ) :
    D (automorphyLogDeriv g ^ j) = -(j : ℂ) • automorphyLogDeriv g ^ (j + 1) := by
  cases j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, neg_zero, zero_smul]; exact normalizedDerivOfComplex_const 1
  | succ j =>
    rw [normalizedDerivOfComplex_pow _ _ (automorphyLogDeriv_mdifferentiable g),
      normalizedDerivOfComplex_automorphyLogDeriv g, Nat.add_sub_cancel]
    ext τ
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.smul_apply, Pi.natCast_apply,
      smul_eq_mul]; ring

/-- General $\sigma_h$-equivariant affine cocycle law of the logarithmic automorphy connection
across all $g, h \in \mathrm{GL}_2(\mathbb{R})$:
$\eta_{g h}(\tau) = |\det h|\,j(h, \tau)^{-2}\,\sigma_h(\eta_g(h \cdot \tau)) + \eta_h(\tau)$. -/
theorem automorphyLogDeriv_mul (g h : GL (Fin 2) ℝ) (τ : ℍ) :
    automorphyLogDeriv (g * h) τ =
      ((|h.val.det| : ℝ) : ℂ) / UpperHalfPlane.denom h τ ^ 2 *
        UpperHalfPlane.σ h (automorphyLogDeriv g (h • τ)) + automorphyLogDeriv h τ := by
  have hd_gh : denom (g * h) τ = σ h (denom g ↑(h • τ)) * denom h τ := denom_cocycle_σ g h τ
  have hd_h : denom h τ ≠ 0 := denom_ne_zero h τ
  have hd_g : σ h (denom g ↑(h • τ)) ≠ 0 := (map_ne_zero (σ h)).mpr (denom_ne_zero g (h • τ))
  have hσ : ((|h.val.det| : ℝ) : ℂ) * σ h (2 * (π : ℂ) * I)⁻¹ =
      (h.val.det : ℂ) * (2 * (π : ℂ) * I)⁻¹ := by
    have hdet_eq : h.det.val = h.val.det := Matrix.GeneralLinearGroup.val_det_apply h
    rw [σ]
    split_ifs with hpos
    · rw [hdet_eq] at hpos; rw [abs_of_pos hpos]; rfl
    · have hneg : h.val.det < 0 :=
        (hdet_eq ▸ h.det_ne_zero).lt_or_gt.resolve_right (hdet_eq ▸ hpos)
      rw [abs_of_neg hneg]
      simp only [Complex.ofReal_neg, Complex.conjCAE_apply, map_inv₀, map_mul,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hkey : ((g * h) 1 0 : ℂ) * denom h τ - (h 1 0 : ℂ) * denom (g * h) τ =
      (g 1 0 : ℂ) * (h.val.det : ℂ) := by
    simp only [denom, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]; ring
  rw [hd_gh] at hkey
  have hfrac : (g 1 0 : ℂ) * (h.val.det : ℂ) / (σ h (denom g ↑(h • τ)) * denom h τ ^ 2) +
      (h 1 0 : ℂ) / denom h τ =
      ((g * h) 1 0 : ℂ) / (σ h (denom g ↑(h • τ)) * denom h τ) := by
    field_simp [hd_h, hd_g]; linear_combination -hkey
  simp only [automorphyLogDeriv_apply, map_mul, map_div₀, σ_ofReal, hd_gh]
  symm
  calc ((|h.val.det| : ℝ) : ℂ) / denom h τ ^ 2 *
        (σ h (2 * (π : ℂ) * I)⁻¹ * ((g 1 0 : ℂ) / σ h (denom g ↑(h • τ)))) +
        (2 * (π : ℂ) * I)⁻¹ * ((h 1 0 : ℂ) / denom h τ)
    _ = (((|h.val.det| : ℝ) : ℂ) * σ h (2 * (π : ℂ) * I)⁻¹) *
        ((g 1 0 : ℂ) / (σ h (denom g ↑(h • τ)) * denom h τ ^ 2)) +
        (2 * (π : ℂ) * I)⁻¹ * ((h 1 0 : ℂ) / denom h τ) := by ring
    _ = (2 * (π : ℂ) * I)⁻¹ *
        ((g 1 0 : ℂ) * (h.val.det : ℂ) / (σ h (denom g ↑(h • τ)) * denom h τ ^ 2) +
          (h 1 0 : ℂ) / denom h τ) := by rw [hσ]; ring
    _ = (2 * (π : ℂ) * I)⁻¹ * (((g * h) 1 0 : ℂ) / (σ h (denom g ↑(h • τ)) * denom h τ)) := by
        rw [hfrac]

/-- Positive-determinant affine cocycle law of the logarithmic automorphy connection for
$g \in \mathrm{GL}_2(\mathbb{R})$ and $h \in \mathrm{GL}_2^+(\mathbb{R})$:
$\eta_{g h}(\tau) = (\det h)\,j(h, \tau)^{-2}\,\eta_g(h \cdot \tau) + \eta_h(\tau)$. -/
theorem automorphyLogDeriv_mul_of_det_pos (g : GL (Fin 2) ℝ) {h : GL (Fin 2) ℝ}
    (hh : 0 < h.val.det) (τ : ℍ) :
    automorphyLogDeriv (g * h) τ =
      (h.val.det : ℂ) / UpperHalfPlane.denom h τ ^ 2 *
        automorphyLogDeriv g (h • τ) + automorphyLogDeriv h τ := by
  have hh' : 0 < h.det.val := by rwa [Matrix.GeneralLinearGroup.val_det_apply]
  rw [automorphyLogDeriv_mul, abs_of_pos hh, σ, ite_eq_left hh', ContinuousAlgEquiv.refl_apply]

/-- Determinant-$1$ affine cocycle law of $\eta$ when $\det h = 1$. -/
theorem automorphyLogDeriv_mul_of_det_eq_one (g : GL (Fin 2) ℝ) {h : GL (Fin 2) ℝ}
    (hh : h.val.det = 1) (τ : ℍ) :
    automorphyLogDeriv (g * h) τ =
      (UpperHalfPlane.denom h τ ^ 2)⁻¹ * automorphyLogDeriv g (h • τ) + automorphyLogDeriv h τ := by
  have hpos : 0 < h.val.det := by rw [hh]; exact one_pos
  rw [automorphyLogDeriv_mul_of_det_pos g hpos τ, hh, Complex.ofReal_one, one_div]

/-- Affine cocycle law of $\eta$ for elements of $\mathrm{SL}_2(R)$ mapped into
$\mathrm{GL}_2(\mathbb{R})$. -/
theorem automorphyLogDeriv_mapGL_mul {R : Type*} [CommRing R] [Algebra R ℝ]
    (g h : SL(2, R)) (τ : ℍ) :
    automorphyLogDeriv (Matrix.SpecialLinearGroup.mapGL ℝ (g * h)) τ =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ h) τ ^ 2)⁻¹ *
        automorphyLogDeriv (Matrix.SpecialLinearGroup.mapGL ℝ g) (h • τ) +
        automorphyLogDeriv (Matrix.SpecialLinearGroup.mapGL ℝ h) τ := by
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ h).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  rw [map_mul, automorphyLogDeriv_mul_of_det_eq_one _ hdet]; rfl

/-! ### 3. Bol–Cohen Iterated Slash Quasi-Modularity Expansion -/

/-- First-order slash transformation law of $D$ written in terms of `automorphyLogDeriv`. -/
theorem normalizedDerivOfComplex_slash_eq_automorphyLogDeriv {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) :
    D (F ∣[k] g) = (g.val.det : ℂ)⁻¹ • (D F ∣[k + 2] g) -
      (k : ℂ) • (automorphyLogDeriv g * (F ∣[k] g)) := by
  rw [normalizedDerivOfComplex_slash hF hg]; ext τ
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, automorphyLogDeriv_apply]; ring

/-- **Bol–Cohen iterated slash quasi-modularity expansion**: for holomorphic
$F : \mathbb{H} \to \mathbb{C}$, weight $k \in \mathbb{Z}$, $g \in \mathrm{GL}_2^+(\mathbb{R})$,
and order $r \in \mathbb{N}$, $D^r(F \mid_k g)$ expands as the $\eta_g$-polynomial combination of
$(D^{r - j} F) \mid_{k + 2(r - j)} g$ ($0 \le j \le r$). -/
theorem iteratedNormalizedDeriv_slash {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (r : ℕ) :
    iteratedNormalizedDeriv r (F ∣[k] g) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) *
          (ascPochhammer ℂ j).eval ((k : ℂ) + r - j) *
          (g.val.det : ℂ) ^ (-(r - j : ℤ))) •
          (automorphyLogDeriv g ^ j *
            (iteratedNormalizedDeriv (r - j) F ∣[k + 2 * (r - j : ℤ)] g)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdet : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
    have hη := automorphyLogDeriv_mdifferentiable g
    rw [iteratedNormalizedDeriv_succ, ih]
    let c (j : ℕ) : ℂ := (-1 : ℂ) ^ j * (r.choose j : ℂ) *
      (ascPochhammer ℂ j).eval ((k : ℂ) + r - j) * (g.val.det : ℂ) ^ (-(r - j : ℤ))
    let H (m : ℕ) : ℍ → ℂ := iteratedNormalizedDeriv m F ∣[k + 2 * (m : ℤ)] g
    have hH (m : ℕ) : MDiff (H m) := (iteratedNormalizedDeriv_mdifferentiable hF m).slash _ g
    have hlhs : (∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) * (ascPochhammer ℂ j).eval ((k : ℂ) + r - j) *
          (g.val.det : ℂ) ^ (-(r - j : ℤ))) •
          (automorphyLogDeriv g ^ j *
            (iteratedNormalizedDeriv (r - j) F ∣[k + 2 * (r - j : ℤ)] g))) =
        ∑ j ∈ Finset.range (r + 1), c j • (automorphyLogDeriv g ^ j * H (r - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [c, H]; rw [(Int.ofNat_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).symm]
    rw [hlhs, normalizedDerivOfComplex_sum _ _
      (fun j _ ↦ ((hη.pow j).mul (hH (r - j))).const_smul _)]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        D (c j • (automorphyLogDeriv g ^ j * H (r - j))) =
          (c j * (g.val.det : ℂ)⁻¹) • (automorphyLogDeriv g ^ j * H (r + 1 - j)) +
          (-c j * ((k : ℂ) + 2 * (r : ℂ) - (j : ℂ))) •
            (automorphyLogDeriv g ^ (j + 1) * H (r - j)) := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [normalizedDerivOfComplex_smul _ _ ((hη.pow j).mul (hH (r - j))),
        normalizedDerivOfComplex_mul _ _ (hη.pow j) (hH (r - j)),
        normalizedDerivOfComplex_automorphyLogDeriv_pow g j]
      have hDH : D (H (r - j)) = (g.val.det : ℂ)⁻¹ • H (r + 1 - j) -
          ((k + 2 * ((r - j : ℕ) : ℤ) : ℤ) : ℂ) • (automorphyLogDeriv g * H (r - j)) := by
        have hstep := normalizedDerivOfComplex_slash_eq_automorphyLogDeriv
          (k := k + 2 * ((r - j : ℕ) : ℤ))
          (iteratedNormalizedDeriv_mdifferentiable hF (r - j)) hg
        dsimp only [H]
        rw [hstep, show k + 2 * ((r - j : ℕ) : ℤ) + 2 = k + 2 * ((r + 1 - j : ℕ) : ℤ) by omega,
          show r + 1 - j = r - j + 1 by omega, iteratedNormalizedDeriv_succ]
      rw [hDH]
      have hcast : ((k + 2 * ((r - j : ℕ) : ℤ) : ℤ) : ℂ) =
          (k : ℂ) + 2 * (r : ℂ) - 2 * (j : ℂ) := by push_cast; rw [Nat.cast_sub hjr]; ring
      ext τ
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.pow_apply, smul_eq_mul, hcast, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hrhs : (∑ j ∈ Finset.range (r + 1 + 1),
        ((-1 : ℂ) ^ j * ((r + 1).choose j : ℂ) *
          (ascPochhammer ℂ j).eval ((k : ℂ) + ↑(r + 1) - (j : ℂ)) *
          (g.val.det : ℂ) ^ (-((r + 1 : ℕ) - (j : ℤ)))) •
          (automorphyLogDeriv g ^ j *
            (iteratedNormalizedDeriv (r + 1 - j) F ∣[k + 2 * ((r + 1 : ℕ) - (j : ℤ))] g))) =
        ∑ j ∈ Finset.range (r + 1 + 1),
        ((-1 : ℂ) ^ j * ((r + 1).choose j : ℂ) *
          (ascPochhammer ℂ j).eval ((k : ℂ) + ↑(r + 1) - (j : ℂ)) *
          (g.val.det : ℂ) ^ (-((r + 1 - j : ℕ) : ℤ))) •
          (automorphyLogDeriv g ^ j * H (r + 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [H]; rw [(Int.ofNat_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).symm]
    rw [hrhs]
    ext τ
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ' _ r,
      Finset.sum_range_succ (fun x ↦ -c x * ((k : ℂ) + 2 * (r : ℂ) - (x : ℂ)) *
        ((automorphyLogDeriv g ^ (x + 1)) τ * H (r - x) τ)) r,
      Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ _ r]
    have h0 : c 0 * (g.val.det : ℂ)⁻¹ =
        (-1 : ℂ) ^ 0 * ((r + 1).choose 0 : ℂ) *
          (ascPochhammer ℂ 0).eval ((k : ℂ) + ↑(r + 1) - ↑(0 : ℕ)) *
          (g.val.det : ℂ) ^ (-((r + 1 - 0 : ℕ) : ℤ)) := by
      simp only [c, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero,
        eval_one, Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.cast_add, neg_add, zpow_add₀ hdet,
        zpow_neg_one]
    have hlast : -c r * ((k : ℂ) + 2 * (r : ℂ) - (r : ℂ)) =
        (-1 : ℂ) ^ (r + 1) * ((r + 1).choose (r + 1) : ℂ) *
          (ascPochhammer ℂ (r + 1)).eval ((k : ℂ) + ↑(r + 1) - ↑(r + 1)) *
          (g.val.det : ℂ) ^ (-((r + 1 - (r + 1) : ℕ) : ℤ)) := by
      simp only [c, Nat.choose_self, Nat.cast_one, mul_one, sub_self, zpow_zero, Nat.sub_self,
        Nat.cast_zero, neg_zero, add_sub_cancel_right, ascPochhammer_succ_eval, pow_succ]; ring
    have hmid : ∀ m ∈ Finset.range r,
        c (m + 1) * (g.val.det : ℂ)⁻¹ *
          ((automorphyLogDeriv g ^ (m + 1)) τ * H (r + 1 - (m + 1)) τ) +
        (-c m * ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ))) *
          ((automorphyLogDeriv g ^ (m + 1)) τ * H (r - m) τ) =
        (-1 : ℂ) ^ (m + 1) * ((r + 1).choose (m + 1) : ℂ) *
          (ascPochhammer ℂ (m + 1)).eval ((k : ℂ) + ↑(r + 1) - ↑(m + 1)) *
          (g.val.det : ℂ) ^ (-((r + 1 - (m + 1) : ℕ) : ℤ)) *
          ((automorphyLogDeriv g ^ (m + 1)) τ * H (r + 1 - (m + 1)) τ) := by
      intro m hm
      have hmr : m < r := Finset.mem_range.mp hm
      rw [show r + 1 - (m + 1) = r - m by omega, ← add_mul]
      congr 1
      have hdet_pow : (g.val.det : ℂ) ^ (-((r : ℤ) - ↑(m + 1))) * (g.val.det : ℂ)⁻¹ =
          (g.val.det : ℂ) ^ (-((r - m : ℕ) : ℤ)) := by
        rw [show -((r - m : ℕ) : ℤ) = -((r : ℤ) - ↑(m + 1)) + (-1 : ℤ) by omega,
          zpow_add₀ hdet, zpow_neg_one]
      have hp1 : (ascPochhammer ℂ (m + 1)).eval ((k : ℂ) + (r : ℂ) - ↑(m + 1)) =
          ((k : ℂ) + (r : ℂ) - ↑(m + 1)) *
            (ascPochhammer ℂ m).eval ((k : ℂ) + (r : ℂ) - (m : ℂ)) := by
        rw [ascPochhammer_succ_left, eval_mul, eval_X,
          show (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) by simp,
          ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_one, Nat.cast_succ]; congr 2; ring
      have hp2 : (ascPochhammer ℂ (m + 1)).eval ((k : ℂ) + ↑(r + 1) - ↑(m + 1)) =
          (ascPochhammer ℂ m).eval ((k : ℂ) + (r : ℂ) - (m : ℂ)) * ((k : ℂ) + (r : ℂ)) := by
        rw [show (k : ℂ) + ↑(r + 1) - ↑(m + 1) = (k : ℂ) + (r : ℂ) - (m : ℂ) by push_cast; ring,
          ascPochhammer_succ_eval]; congr 1; ring
      have hch : (r.choose (m + 1) : ℂ) * ((k : ℂ) + (r : ℂ) - ↑(m + 1)) +
          (r.choose m : ℂ) * ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ)) =
          ((r + 1).choose (m + 1) : ℂ) * ((k : ℂ) + (r : ℂ)) := by
        have hfac1 : (r.choose (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) =
            (r.choose m : ℂ) * ((r - m : ℕ) : ℂ) := by exact_mod_cast Nat.choose_succ_right_eq r m
        have hfac2 : ((r + 1).choose (m + 1) : ℂ) =
            (r.choose m : ℂ) + (r.choose (m + 1) : ℂ) := by rw [Nat.choose_succ_succ, Nat.cast_add]
        apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℂ) ≠ 0)
        have hrsub : ((r - m : ℕ) : ℂ) = (r : ℂ) - (m : ℂ) := Nat.cast_sub hmr.le
        calc ((r.choose (m + 1) : ℂ) * ((k : ℂ) + (r : ℂ) - ↑(m + 1)) +
              (r.choose m : ℂ) * ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ))) * ((m + 1 : ℕ) : ℂ)
          _ = ((r.choose (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ)) * ((k : ℂ) + (r : ℂ) - ↑(m + 1)) +
              (r.choose m : ℂ) * ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ)) * ((m + 1 : ℕ) : ℂ) := by ring
          _ = (r.choose m : ℂ) * (((r : ℂ) - (m : ℂ)) * ((k : ℂ) + (r : ℂ) - ((m : ℂ) + 1)) +
              ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ)) * ((m : ℂ) + 1)) := by
              rw [hfac1, hrsub, Nat.cast_succ]; ring
          _ = ((r.choose m : ℂ) * ((m + 1 : ℕ) : ℂ) +
              (r.choose m : ℂ) * ((r - m : ℕ) : ℂ)) * ((k : ℂ) + (r : ℂ)) := by
              rw [hrsub, Nat.cast_succ]; ring
          _ = ((r + 1).choose (m + 1) : ℂ) * ((k : ℂ) + (r : ℂ)) * ((m + 1 : ℕ) : ℂ) := by
              rw [← hfac1, hfac2]; ring
      have hdet_m : (g.val.det : ℂ) ^ (-((r : ℤ) - (m : ℤ))) =
          (g.val.det : ℂ) ^ (-((r - m : ℕ) : ℤ)) := by congr 1; omega
      dsimp only [c]
      rw [mul_assoc _ _ (g.val.det : ℂ)⁻¹, hdet_pow, hdet_m, hp1, hp2]
      calc (-1 : ℂ) ^ (m + 1) * (r.choose (m + 1) : ℂ) *
            (((k : ℂ) + (r : ℂ) - ↑(m + 1)) *
              (ascPochhammer ℂ m).eval ((k : ℂ) + (r : ℂ) - (m : ℂ))) *
            (g.val.det : ℂ) ^ (-((r - m : ℕ) : ℤ)) +
          -((-1 : ℂ) ^ m * (r.choose m : ℂ) *
            (ascPochhammer ℂ m).eval ((k : ℂ) + (r : ℂ) - (m : ℂ)) *
            (g.val.det : ℂ) ^ (-((r - m : ℕ) : ℤ))) * ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ))
        _ = (-1 : ℂ) ^ (m + 1) *
            ((r.choose (m + 1) : ℂ) * ((k : ℂ) + (r : ℂ) - ↑(m + 1)) +
              (r.choose m : ℂ) * ((k : ℂ) + 2 * (r : ℂ) - (m : ℂ))) *
            (ascPochhammer ℂ m).eval ((k : ℂ) + (r : ℂ) - (m : ℂ)) *
            (g.val.det : ℂ) ^ (-((r - m : ℕ) : ℤ)) := by rw [pow_succ]; ring
        _ = (-1 : ℂ) ^ (m + 1) * ((r + 1).choose (m + 1) : ℂ) *
            ((ascPochhammer ℂ m).eval ((k : ℂ) + (r : ℂ) - (m : ℂ)) * ((k : ℂ) + (r : ℂ))) *
            (g.val.det : ℂ) ^ (-((r - m : ℕ) : ℤ)) := by rw [hch]; ring
    have hsum_mid := Finset.sum_congr rfl hmid
    rw [Finset.sum_add_distrib] at hsum_mid
    have hr0 : H (r - r) τ = H (r + 1 - (r + 1)) τ := by simp
    rw [h0, hlast, hr0]; dsimp only [H] at hsum_mid ⊢; linear_combination hsum_mid

/-- Specialization of `iteratedNormalizedDeriv_slash` to matrices of determinant $1$. -/
theorem iteratedNormalizedDeriv_slash_of_det_eq_one {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {g : GL (Fin 2) ℝ} (hg : g.val.det = 1) (r : ℕ) :
    iteratedNormalizedDeriv r (F ∣[k] g) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) * (ascPochhammer ℂ j).eval ((k : ℂ) + r - j)) •
          (automorphyLogDeriv g ^ j *
            (iteratedNormalizedDeriv (r - j) F ∣[k + 2 * (r - j : ℤ)] g)) := by
  have hpos : 0 < g.val.det := by rw [hg]; exact one_pos
  rw [iteratedNormalizedDeriv_slash hF hpos r]; simp [hg]

/-- Quasi-modular expansion of $D^r F$ when $F$ is weight-$k$ slash-invariant under a
determinant-$1$ matrix $g \in \mathrm{GL}_2(\mathbb{R})$. -/
theorem iteratedNormalizedDeriv_of_slash_eq {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {g : GL (Fin 2) ℝ} (hg : g.val.det = 1) (hinv : F ∣[k] g = F) (r : ℕ) :
    iteratedNormalizedDeriv r F =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) * (ascPochhammer ℂ j).eval ((k : ℂ) + r - j)) •
          (automorphyLogDeriv g ^ j *
            (iteratedNormalizedDeriv (r - j) F ∣[k + 2 * (r - j : ℤ)] g)) := by
  conv_lhs => rw [← hinv]
  exact iteratedNormalizedDeriv_slash_of_det_eq_one hF hg r

/-- `SL(2, ℤ)` specialization of the Bol–Cohen iterated slash expansion. -/
theorem iteratedNormalizedDeriv_SL_slash {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    (γ : SL(2, ℤ)) (r : ℕ) :
    iteratedNormalizedDeriv r (F ∣[k] γ) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) * (ascPochhammer ℂ j).eval ((k : ℂ) + r - j)) •
          (automorphyLogDeriv (γ : GL (Fin 2) ℝ) ^ j *
            (iteratedNormalizedDeriv (r - j) F ∣[k + 2 * (r - j : ℤ)] γ)) := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  simpa only [SL_slash] using iteratedNormalizedDeriv_slash_of_det_eq_one hF hdet r

end ModularForm

end
