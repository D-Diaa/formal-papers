module

public import PaperLib.NumberTheory.Automorphic.SL3Maass.SpectralTest
public import PaperLib.NumberTheory.Automorphic.SL3Maass.WhittakerForm

/-!
# Unitary Kim–Sarnak Bounds, Local Factor Polynomials, and Prime-Power Hecke Series

This module develops the unitary Kim–Sarnak local Satake parameterization
`PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt` ($\theta_3 = 5/14$) and self-dual real
coefficient bounds, reusable odd-prime polynomial positivity and lower bounds for $\mathrm{GL}_3$
twisted first-moment local factors, and exact closed-form evaluations of even and odd prime-power
Hecke coefficient series for self-dual $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp forms.

## Main definitions

- `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt`: unitary local Satake parameterization
  of $\phi$ at $p$ with Kim–Sarnak bound $\|\alpha_i\| \le p^{\theta_3}$.

## Main results

- `PaperLib.AutomorphicForm.exists_satisfiesUnitaryKimSarnakAt`,
  `PaperLib.AutomorphicForm.exists_not_satisfiesUnitaryKimSarnakAt`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.one_le`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.norm_coeff_one_le`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.star_coeff_eq`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.prod_one_sub_eq_zero_of_dual_eq`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.one_mem_of_dual_eq`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.coeff_im_eq_zero_of_dual_eq`,
  `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt.coeff_re_bounds_of_dual_eq`: unitary
  Kim–Sarnak Satake parameters, conjugation symmetry, and self-dual real interval bounds.
- `PaperLib.AutomorphicForm.gl3LocalFactorQ_pos`,
  `PaperLib.AutomorphicForm.gl3LocalFactorR_pos`,
  `PaperLib.AutomorphicForm.gl3LocalFactor_shared_bounds`: reusable odd-prime polynomial
  positivity and lower bounds on the self-dual Kim–Sarnak interval.
- `PaperLib.AutomorphicForm.tsum_coeff_even_prime_pow`,
  `PaperLib.AutomorphicForm.tsum_coeff_odd_prime_pow`: exact closed-form evaluations of
  $\sum_{i \ge 0} \lambda(p^{2i}, 1) p^{-i}$ and
  $\sum_{i \ge 0} \lambda(p^{2i+1}, 1) p^{-i-1}$.

## References

- H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth
  of $\mathrm{GL}_2$*, with Appendix 2 by H. H. Kim and P. Sarnak, J. Amer. Math. Soc. **16**
  (2003), 139–183, doi:10.1090/s0894-0347-02-00410-1.
- D. Goldfeld, *Automorphic Forms and $L$-Functions for the Group $\mathrm{GL}(n, \mathbb{R})$*,
  Cambridge Studies in Advanced Mathematics **99**, Cambridge University Press, 2006.
- S. Hua and B. Huang, *Determination of $\mathrm{GL}(3)$ cusp forms by central values of
  quadratic twisted $L$-functions*, Int. Math. Res. Not. IMRN **2023**, no. 15, 12961–12994,
  doi:10.1093/imrn/rnac077.

## Tags

SL(3, Z), Hecke-Maass cusp forms, Kim-Sarnak bound, Satake parameters, Hecke recurrence
-/

public section

namespace PaperLib.AutomorphicForm

open scoped Topology

/-! ### 1. Unitary Kim–Sarnak Satake Parameters and Self-Dual Real Coefficient Bounds -/

section UnitaryKimSarnak

/-- Unitary local Satake parameterization of $\phi$ at $p$ with Kim–Sarnak bound
$\|\alpha_i\| \le p^{\theta_3}$. -/
@[expose] def SatisfiesUnitaryKimSarnakAt (ϕ : HeckeWhittakerForm) (p : ℕ) : Prop :=
  ∃ α₁ α₂ α₃ : ℂ,
    α₁ * α₂ * α₃ = 1 ∧
    ({star α₁, star α₂, star α₃} : Multiset ℂ) = {α₁⁻¹, α₂⁻¹, α₃⁻¹} ∧
    (∀ α ∈ ({α₁, α₂, α₃} : Multiset ℂ), ‖α‖ ≤ (p : ℝ) ^ theta3) ∧
    ϕ.coeff p 1 = α₁ + α₂ + α₃ ∧
    ϕ.coeff 1 p = α₁ * α₂ + α₁ * α₃ + α₂ * α₃

/-- Definitional equation for `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt`. -/
lemma satisfiesUnitaryKimSarnakAt_def (ϕ : HeckeWhittakerForm) (p : ℕ) :
    SatisfiesUnitaryKimSarnakAt ϕ p =
      ∃ α₁ α₂ α₃ : ℂ,
        α₁ * α₂ * α₃ = 1 ∧
        ({star α₁, star α₂, star α₃} : Multiset ℂ) = {α₁⁻¹, α₂⁻¹, α₃⁻¹} ∧
        (∀ α ∈ ({α₁, α₂, α₃} : Multiset ℂ), ‖α‖ ≤ (p : ℝ) ^ theta3) ∧
        ϕ.coeff p 1 = α₁ + α₂ + α₃ ∧
        ϕ.coeff 1 p = α₁ * α₂ + α₁ * α₃ + α₂ * α₃ := rfl

/-- Characterization of `PaperLib.AutomorphicForm.SatisfiesUnitaryKimSarnakAt`. -/
@[grind =] lemma satisfiesUnitaryKimSarnakAt_iff (ϕ : HeckeWhittakerForm) (p : ℕ) :
    SatisfiesUnitaryKimSarnakAt ϕ p ↔
      ∃ α₁ α₂ α₃ : ℂ,
        α₁ * α₂ * α₃ = 1 ∧
        ({star α₁, star α₂, star α₃} : Multiset ℂ) = {α₁⁻¹, α₂⁻¹, α₃⁻¹} ∧
        (∀ α ∈ ({α₁, α₂, α₃} : Multiset ℂ), ‖α‖ ≤ (p : ℝ) ^ theta3) ∧
        ϕ.coeff p 1 = α₁ + α₂ + α₃ ∧
        ϕ.coeff 1 p = α₁ * α₂ + α₁ * α₃ + α₂ * α₃ := Iff.rfl

/-- Positive witness for `SatisfiesUnitaryKimSarnakAt` at every $p \ge 1$. -/
theorem exists_satisfiesUnitaryKimSarnakAt {p : ℕ} (hp : 1 ≤ p) :
    ∃ ϕ : HeckeWhittakerForm, SatisfiesUnitaryKimSarnakAt ϕ p := by
  refine ⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl, 0, 0, fun _ _ ↦ 3⟩, 1, 1, 1, by norm_num, by simp, ?_,
    by norm_num, by norm_num⟩
  intro α hα
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl <;>
    simpa using Real.one_le_rpow (by exact_mod_cast hp) theta3_pos.le

private lemma dual_coeff_comm {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ) (m n : ℕ) :
    ϕ.coeff m n = ϕ.coeff n m := by
  have h := congr_fun₂ (congr_arg HeckeWhittakerForm.coeff hdual) n m
  simp only [HeckeWhittakerForm.dual_coeff] at h
  exact h

namespace SatisfiesUnitaryKimSarnakAt

/-- Any index $p$ satisfying `SatisfiesUnitaryKimSarnakAt ϕ p` obeys $1 \le p$. -/
theorem one_le {ϕ : HeckeWhittakerForm} {p : ℕ} (h : SatisfiesUnitaryKimSarnakAt ϕ p) :
    1 ≤ p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨α₁, α₂, α₃, hprod, -, hbd, -, -⟩ := h
    have h1 : ‖α₁‖ ≤ 0 := by
      simpa [Real.zero_rpow theta3_pos.ne'] using hbd α₁ (by simp)
    have hα₁ : α₁ = 0 := norm_le_zero_iff.mp h1
    rw [hα₁, zero_mul, zero_mul] at hprod
    exact absurd hprod zero_ne_one
  · exact Nat.one_le_iff_ne_zero.mpr hp0

/-- Kim–Sarnak bound $\|\lambda(p, 1)\| \le 3 p^{\theta_3}$ under `SatisfiesUnitaryKimSarnakAt`. -/
theorem norm_coeff_one_le {ϕ : HeckeWhittakerForm} {p : ℕ}
    (h : SatisfiesUnitaryKimSarnakAt ϕ p) : ‖ϕ.coeff p 1‖ ≤ 3 * (p : ℝ) ^ theta3 := by
  obtain ⟨α₁, α₂, α₃, -, -, hbd, hc1, -⟩ := h
  have h1 : ‖α₁‖ ≤ (p : ℝ) ^ theta3 := hbd α₁ (by simp)
  have h2 : ‖α₂‖ ≤ (p : ℝ) ^ theta3 := hbd α₂ (by simp)
  have h3 : ‖α₃‖ ≤ (p : ℝ) ^ theta3 := hbd α₃ (by simp)
  rw [hc1]
  calc ‖α₁ + α₂ + α₃‖ ≤ ‖α₁ + α₂‖ + ‖α₃‖ := norm_add_le _ _
    _ ≤ ‖α₁‖ + ‖α₂‖ + ‖α₃‖ := by linarith [norm_add_le α₁ α₂]
    _ ≤ 3 * (p : ℝ) ^ theta3 := by linarith

/-- Unitarity yields the conjugation relation $\overline{\lambda(p, 1)} = \lambda(1, p)$. -/
theorem star_coeff_eq {ϕ : HeckeWhittakerForm} {p : ℕ}
    (h : SatisfiesUnitaryKimSarnakAt ϕ p) : star (ϕ.coeff p 1) = ϕ.coeff 1 p := by
  obtain ⟨α₁, α₂, α₃, hprod, hunit, -, hc1, hc2⟩ := h
  have hsum := congr_arg Multiset.sum hunit
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  have hi₁ : α₁⁻¹ = α₂ * α₃ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
  have hi₂ : α₂⁻¹ = α₁ * α₃ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
  have hi₃ : α₃⁻¹ = α₁ * α₂ := inv_eq_of_mul_eq_one_right (by linear_combination hprod)
  rw [hi₁, hi₂, hi₃] at hsum
  rw [hc1, star_add, star_add, hc2]
  linear_combination hsum

/-- For self-dual $\phi$ ($\tilde{\phi} = \phi$), any Satake triple with $\alpha_1 \alpha_2 \alpha_3
= 1$, $\lambda(p, 1) = \alpha_1 + \alpha_2 + \alpha_3$, and $\lambda(1, p) = \alpha_1 \alpha_2 +
\alpha_1 \alpha_3 + \alpha_2 \alpha_3$ satisfies $(1 - \alpha_1)(1 - \alpha_2)(1 - \alpha_3) = 0$.
-/
theorem prod_one_sub_eq_zero_of_dual_eq {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ) {p : ℕ}
    {α₁ α₂ α₃ : ℂ} (hprod : α₁ * α₂ * α₃ = 1) (hc1 : ϕ.coeff p 1 = α₁ + α₂ + α₃)
    (hc2 : ϕ.coeff 1 p = α₁ * α₂ + α₁ * α₃ + α₂ * α₃) :
    (1 - α₁) * (1 - α₂) * (1 - α₃) = 0 := by
  have hcomm := dual_coeff_comm hdual p 1
  rw [hc1, hc2] at hcomm
  linear_combination -hcomm - hprod

/-- For self-dual $\phi$ ($\tilde{\phi} = \phi$), $1$ lies in the Satake multiset
$\{\alpha_1, \alpha_2, \alpha_3\}$. -/
theorem one_mem_of_dual_eq {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ) {p : ℕ}
    {α₁ α₂ α₃ : ℂ} (hprod : α₁ * α₂ * α₃ = 1) (hc1 : ϕ.coeff p 1 = α₁ + α₂ + α₃)
    (hc2 : ϕ.coeff 1 p = α₁ * α₂ + α₁ * α₃ + α₂ * α₃) :
    (1 : ℂ) ∈ ({α₁, α₂, α₃} : Multiset ℂ) := by
  have hz := prod_one_sub_eq_zero_of_dual_eq hdual hprod hc1 hc2
  rcases mul_eq_zero.mp hz with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · simp [sub_eq_zero.mp h1]
    · simp [sub_eq_zero.mp h2]
  · simp [sub_eq_zero.mp h3]

/-- For self-dual $\phi$ ($\tilde{\phi} = \phi$), `SatisfiesUnitaryKimSarnakAt ϕ p` forces
$\lambda(p, 1) \in \mathbb{R}$ ($\mathrm{Im}\,\lambda(p, 1) = 0$). -/
theorem coeff_im_eq_zero_of_dual_eq {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ) {p : ℕ}
    (h : SatisfiesUnitaryKimSarnakAt ϕ p) : (ϕ.coeff p 1).im = 0 := by
  have hst := h.star_coeff_eq
  rw [← dual_coeff_comm hdual p 1, Complex.star_def] at hst
  exact Complex.conj_eq_iff_im.mp hst

private lemma add_inv_le_of_bounds {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (hlo : R⁻¹ ≤ t)
    (hhi : t ≤ R) : t + t⁻¹ ≤ R + R⁻¹ := by
  have h1 : 1 ≤ t * R := by
    have := mul_le_mul_of_nonneg_right hlo hR.le
    rwa [inv_mul_cancel₀ hR.ne'] at this
  have hdiff : R + R⁻¹ - (t + t⁻¹) = (R - t) * (t * R - 1) / (t * R) := by
    field_simp [ht.ne', hR.ne']; ring
  have hnonneg : 0 ≤ (R - t) * (t * R - 1) / (t * R) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h1)) (mul_pos ht hR).le
  linarith

private lemma pair_re_le_rpow {β γ : ℂ} {R : ℝ} (hR : 0 < R) (hbg : β * γ = 1)
    (hb : ‖β‖ ≤ R) (hg : ‖γ‖ ≤ R) : |(β + γ).re| ≤ R + R⁻¹ := by
  have hb0 : β ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hbg; exact zero_ne_one hbg
  have ht : 0 < ‖β‖ := norm_pos_iff.mpr hb0
  have hginv : γ = β⁻¹ := (inv_eq_of_mul_eq_one_right hbg).symm
  have hgnorm : ‖γ‖ = ‖β‖⁻¹ := by rw [hginv, norm_inv]
  have hlo : R⁻¹ ≤ ‖β‖ := by
    rw [← inv_inv ‖β‖]
    exact inv_anti₀ (inv_pos.mpr ht) (hgnorm ▸ hg)
  calc |(β + γ).re| ≤ ‖β + γ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖β‖ + ‖γ‖ := norm_add_le _ _
    _ = ‖β‖ + ‖β‖⁻¹ := by rw [hgnorm]
    _ ≤ R + R⁻¹ := add_inv_le_of_bounds ht hR hlo hb

/-- For self-dual $\phi$ ($\tilde{\phi} = \phi$), `SatisfiesUnitaryKimSarnakAt ϕ p` yields the
sharp real interval bound $1 - p^{\theta_3} - p^{-\theta_3} \le \mathrm{Re}\,\lambda(p, 1) \le
1 + p^{\theta_3} + p^{-\theta_3}$. -/
theorem coeff_re_bounds_of_dual_eq {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ) {p : ℕ}
    (h : SatisfiesUnitaryKimSarnakAt ϕ p) :
    1 - (p : ℝ) ^ theta3 - (p : ℝ) ^ (-theta3) ≤ (ϕ.coeff p 1).re ∧
      (ϕ.coeff p 1).re ≤ 1 + (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3) := by
  have hp1 : 1 ≤ p := h.one_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
  set R : ℝ := (p : ℝ) ^ theta3
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hp_pos theta3
  have hR_inv : R⁻¹ = (p : ℝ) ^ (-theta3) := (Real.rpow_neg hp_pos.le theta3).symm
  obtain ⟨α₁, α₂, α₃, hprod, -, hbd, hc1, hc2⟩ := h
  have h1 : ‖α₁‖ ≤ R := hbd α₁ (by simp)
  have h2 : ‖α₂‖ ≤ R := hbd α₂ (by simp)
  have h3 : ‖α₃‖ ≤ R := hbd α₃ (by simp)
  have hmem := one_mem_of_dual_eq hdual hprod hc1 hc2
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have habs : |(ϕ.coeff p 1).re - 1| ≤ R + R⁻¹ := by
    rcases hmem with hα₁ | hα₂ | hα₃
    · subst hα₁
      rw [hc1, show (1 + α₂ + α₃).re - 1 = (α₂ + α₃).re by simp [add_assoc]]
      exact pair_re_le_rpow hR_pos (by simpa using hprod) h2 h3
    · subst hα₂
      rw [hc1, show (α₁ + 1 + α₃).re - 1 = (α₁ + α₃).re by simp [add_assoc]; ring]
      exact pair_re_le_rpow hR_pos (by linear_combination hprod) h1 h3
    · subst hα₃
      rw [hc1, show (α₁ + α₂ + 1).re - 1 = (α₁ + α₂).re by simp]
      exact pair_re_le_rpow hR_pos (by simpa using hprod) h1 h2
  rw [← hR_inv]
  exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

end SatisfiesUnitaryKimSarnakAt

/-- Negative witness for `SatisfiesUnitaryKimSarnakAt` at every $p$. -/
theorem exists_not_satisfiesUnitaryKimSarnakAt (p : ℕ) :
    ∃ ϕ : HeckeWhittakerForm, ¬ SatisfiesUnitaryKimSarnakAt ϕ p := by
  refine ⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl, 0, 0, fun _ _ ↦ Complex.I⟩, fun h ↦ ?_⟩
  have hst := h.star_coeff_eq
  simp [Complex.ext_iff] at hst; norm_num at hst

end UnitaryKimSarnak

/-! ### 2. Odd-Prime Local Factor Polynomial Positivity and Lower Bounds -/

section OddPrimeLocalPolynomials

private lemma prime_setup_aux {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    3 ≤ p ∧ (0 : ℝ) < p ∧ (1 : ℝ) < p ∧ (0 : ℝ) < (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 / 3 ∧
      0 < 1 + (1 : ℝ) / p ∧ 1 ≤ (p : ℝ) ^ theta3 := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hx0 : (0 : ℝ) < (1 : ℝ) / p := by positivity
  have hx3 : (1 : ℝ) / p ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
  exact ⟨hp3, hp_pos, hp1, hx0, hx3, by linarith, Real.one_le_rpow hp1.le theta3_pos.le⟩

private lemma rpow_div_lt {a b : ℝ} {m n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n)
    (h : a ^ n < b ^ m) : a < b ^ ((m : ℝ) / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_lt_rpow_iff ha (Real.rpow_nonneg hb _) hn', ← Real.rpow_mul hb,
    div_mul_cancel₀ _ hn'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h

private lemma rpow_div_le {a b : ℝ} {m n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n)
    (h : a ^ n ≤ b ^ m) : a ≤ b ^ ((m : ℝ) / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_le_rpow_iff ha (Real.rpow_nonneg hb _) hn', ← Real.rpow_mul hb,
    div_mul_cancel₀ _ hn'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h

private lemma odd_prime_rpow_bounds_aux {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℝ) ^ (-theta3) ≤ 1 ∧ (p : ℝ) ^ theta3 * (1 / (p : ℝ)) ≤ 1 / 2 ∧
      2 < ((p : ℝ) ^ theta3) ^ 2 ∧ ((p : ℝ) ^ theta3) ^ 2 * (1 / (p : ℝ)) < 3 / 4 := by
  obtain ⟨hp3, hp_pos, -, -, -, -, hR1⟩ := prime_setup_aux hp hp2
  have h3p : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hRinv : (p : ℝ) ^ (-theta3) ≤ 1 := by
    rw [Real.rpow_neg hp_pos.le]; exact inv_le_one_of_one_le₀ hR1
  have hRx : (p : ℝ) ^ theta3 * (1 / (p : ℝ)) ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ ((9 : ℕ) / (14 : ℕ) : ℝ) :=
      rpow_div_le (by norm_num) hp_pos.le (by norm_num)
        ((by norm_num : (2 : ℝ) ^ 14 ≤ (3 : ℝ) ^ 9).trans (pow_le_pow_left₀ (by norm_num) h3p 9))
    rw [mul_one_div, div_le_iff₀ hp_pos, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (p : ℝ) ^ theta3 / (1 / 2 : ℝ) = (p : ℝ) ^ theta3 * 2 := by ring
      _ ≤ (p : ℝ) ^ theta3 * (p : ℝ) ^ ((9 : ℕ) / (14 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (theta3 + (9 : ℕ) / (14 : ℕ)) := (Real.rpow_add hp_pos _ _).symm
      _ = p := by rw [theta3_def]; norm_num
  have h2ltR2 : 2 < ((p : ℝ) ^ theta3) ^ 2 := by
    have hpow : (2 : ℝ) < (p : ℝ) ^ ((5 : ℕ) / (7 : ℕ) : ℝ) :=
      rpow_div_lt (by norm_num) hp_pos.le (by norm_num)
        ((by norm_num : (2 : ℝ) ^ 7 < (3 : ℝ) ^ 5).trans_le (pow_le_pow_left₀ (by norm_num) h3p 5))
    have hsq : ((p : ℝ) ^ theta3) ^ 2 = (p : ℝ) ^ ((5 : ℕ) / (7 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, theta3_def]; norm_num
    rwa [hsq]
  have hr2x : ((p : ℝ) ^ theta3) ^ 2 * (1 / (p : ℝ)) < 3 / 4 := by
    have hpow : (4 / 3 : ℝ) < (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) : ℝ) :=
      rpow_div_lt (by norm_num) hp_pos.le (by norm_num)
        ((by norm_num : (4 / 3 : ℝ) ^ 7 < (3 : ℝ) ^ 2).trans_le
          (pow_le_pow_left₀ (by norm_num) h3p 2))
    rw [mul_one_div, div_lt_iff₀ hp_pos, ← div_lt_iff₀' (by norm_num : (0 : ℝ) < 3 / 4)]
    calc ((p : ℝ) ^ theta3) ^ 2 / (3 / 4 : ℝ) = (4 / 3 : ℝ) * ((p : ℝ) ^ theta3) ^ 2 := by ring
      _ < (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) : ℝ) * ((p : ℝ) ^ theta3) ^ 2 :=
          mul_lt_mul_of_pos_right hpow (pow_pos (Real.rpow_pos_of_pos hp_pos theta3) 2)
      _ = (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) : ℝ) * (p : ℝ) ^ (2 * theta3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
      _ = (p : ℝ) ^ ((2 : ℕ) / (7 : ℕ) + 2 * theta3) := (Real.rpow_add hp_pos _ _).symm
      _ = p := by rw [theta3_def]; norm_num
  exact ⟨hRinv, hRx, h2ltR2, hr2x⟩

/-- Positivity of the odd-prime quadratic local factor polynomial
$Q_p(S) = 1 - (S^2 - 2S) p^{-1} + (S^2 - 2S) p^{-2} - p^{-3}$ on the self-dual Kim–Sarnak interval
$[1 - p^{\theta_3} - p^{-\theta_3},\, 1 + p^{\theta_3} + p^{-\theta_3}]$. -/
theorem gl3LocalFactorQ_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {S : ℝ}
    (hlo : 1 - (p : ℝ) ^ theta3 - (p : ℝ) ^ (-theta3) ≤ S)
    (hhi : S ≤ 1 + (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3)) :
    0 < 1 - (S ^ 2 - 2 * S) * (1 / (p : ℝ)) +
      (S ^ 2 - 2 * S) * (1 / (p : ℝ)) ^ 2 - (1 / (p : ℝ)) ^ 3 := by
  obtain ⟨-, hp_pos, -, hx0, hx3, -, -⟩ := prime_setup_aux hp hp2
  obtain ⟨-, -, h2ltR2, hr2x⟩ := odd_prime_rpow_bounds_aux hp hp2
  set x : ℝ := 1 / (p : ℝ)
  have hx_lt1 : x < 1 := hx3.trans_lt (by norm_num)
  have hT_abs : |S - 1| ≤ (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hTsq : (S - 1) ^ 2 ≤ ((p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3)) ^ 2 := by
    rw [← sq_abs (S - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hT_abs 2
  have hmulR : (p : ℝ) ^ theta3 * (p : ℝ) ^ (-theta3) = 1 := by
    rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
  have hbound :
      ((S - 1) ^ 2 - 2) * x ≤ (((p : ℝ) ^ theta3) ^ 2 + ((p : ℝ) ^ (-theta3)) ^ 2) * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx0.le
    calc (S - 1) ^ 2 - 2 ≤ ((p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3)) ^ 2 - 2 := by linarith
      _ = ((p : ℝ) ^ theta3) ^ 2 + ((p : ℝ) ^ (-theta3)) ^ 2 := by linear_combination 2 * hmulR
  have hRinv_sq : ((p : ℝ) ^ (-theta3)) ^ 2 < 1 / 2 := by
    have hinv : ((p : ℝ) ^ (-theta3)) ^ 2 = (((p : ℝ) ^ theta3) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hp_pos.le, inv_pow]
    rw [hinv, one_div]
    exact inv_strictAnti₀ (by norm_num) h2ltR2
  have hr2invx : ((p : ℝ) ^ (-theta3)) ^ 2 * x ≤ 1 / 6 := by
    calc ((p : ℝ) ^ (-theta3)) ^ 2 * x ≤ (1 / 2) * (1 / 3) :=
          mul_le_mul hRinv_sq.le hx3 hx0.le (by norm_num)
      _ = 1 / 6 := by norm_num
  have hfac : 1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3 =
      (1 - x) * (1 + x ^ 2 - ((S - 1) ^ 2 - 2) * x) := by ring
  rw [hfac]
  exact mul_pos (sub_pos.mpr hx_lt1) (by nlinarith [sq_nonneg x])

/-- Positivity of the odd-prime cubic local factor polynomial
$R_p(S) = 1 - S p^{-1} + S p^{-2} - p^{-3}$ for $S \le 1 + p^{\theta_3} + p^{-\theta_3}$. -/
theorem gl3LocalFactorR_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {S : ℝ}
    (hhi : S ≤ 1 + (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3)) :
    0 < 1 - S * (1 / (p : ℝ)) + S * (1 / (p : ℝ)) ^ 2 - (1 / (p : ℝ)) ^ 3 := by
  obtain ⟨-, -, -, hx0, hx3, -, -⟩ := prime_setup_aux hp hp2
  obtain ⟨hRinv, hRx, -, -⟩ := odd_prime_rpow_bounds_aux hp hp2
  set x : ℝ := 1 / (p : ℝ)
  have hfac : 1 - S * x + S * x ^ 2 - x ^ 3 = (1 - x) * (1 + x ^ 2 - (S - 1) * x) := by ring
  rw [hfac]
  have hT_le : (S - 1) * x ≤ ((p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3)) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have hRinvx : (p : ℝ) ^ (-theta3) * x ≤ 1 / 3 := by
    calc (p : ℝ) ^ (-theta3) * x ≤ 1 * (1 / 3) := mul_le_mul hRinv hx3 hx0.le zero_le_one
      _ = 1 / 3 := one_mul _
  exact mul_pos (by linarith) (by nlinarith [sq_nonneg x])

private lemma quad_convex_lower_bound {a b c u M : ℝ} (hM : 0 < M) (hu1 : -M ≤ u) (hu2 : u ≤ M)
    (hL1 : c ≤ (a + M) * (b - M)) (hL2 : c ≤ (a - M) * (b + M)) :
    c ≤ (a + u) * (b - u) := by
  have hpoly : (a + u) * (b - u) =
      ((u + M) / (2 * M)) * ((a + M) * (b - M)) +
      ((M - u) / (2 * M)) * ((a - M) * (b + M)) + (M ^ 2 - u ^ 2) := by
    field_simp [hM.ne']; ring
  have hw1 : 0 ≤ (u + M) / (2 * M) := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ (M - u) / (2 * M) := div_nonneg (by linarith) (by linarith)
  have hcomb : c ≤ ((u + M) / (2 * M)) * ((a + M) * (b - M)) +
      ((M - u) / (2 * M)) * ((a - M) * (b + M)) := by
    calc c = ((u + M) / (2 * M) + (M - u) / (2 * M)) * c := by field_simp [hM.ne']; ring
      _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hL1 hw1) (mul_le_mul_of_nonneg_left hL2 hw2)
  have husq : 0 ≤ M ^ 2 - u ^ 2 := by nlinarith
  linarith

/-- Shared odd-prime Kim–Sarnak inequalities and uniform lower bound
$\frac{2}{5}(1 + p^{-1}) \le (1 + S p^{-1})(1 - S p^{-1} + S p^{-2} - p^{-3})$. -/
theorem gl3LocalFactor_shared_bounds {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {S : ℝ}
    (hlo : 1 - (p : ℝ) ^ theta3 - (p : ℝ) ^ (-theta3) ≤ S)
    (hhi : S ≤ 1 + (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3)) :
    (p : ℝ) ^ (-theta3) ≤ 1 ∧ (p : ℝ) ^ theta3 * (1 / (p : ℝ)) ≤ 1 / 2 ∧
      |S - 1| ≤ 2 * (p : ℝ) ^ theta3 ∧
      (2 : ℝ) / 5 * (1 + 1 / (p : ℝ)) ≤
        (1 + S * (1 / (p : ℝ))) *
          (1 - S * (1 / (p : ℝ)) + S * (1 / (p : ℝ)) ^ 2 - (1 / (p : ℝ)) ^ 3) := by
  obtain ⟨hp3, hp_pos, -, hx0, -, -, hR1⟩ := prime_setup_aux hp hp2
  obtain ⟨hRinv, hRx, -, -⟩ := odd_prime_rpow_bounds_aux hp hp2
  have hT_abs : |S - 1| ≤ 2 * (p : ℝ) ^ theta3 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hRinv, hRx, hT_abs, ?_⟩
  set x : ℝ := 1 / (p : ℝ)
  set T : ℝ := S - 1
  have hid : (1 + S * x) * (1 - S * x + S * x ^ 2 - x ^ 3) =
      (1 - x) * ((1 + x + T * x) * (1 + x ^ 2 - T * x)) := by
    dsimp only [T]; ring
  rw [hid]
  have hp_cases : p = 3 ∨ 5 ≤ p := by
    have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
    omega
  rcases hp_cases with rfl | hp5
  · have hR_hi : (3 : ℝ) ^ theta3 < 1482 / 1000 := by
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        (by norm_num : (0 : ℝ) < (14 : ℕ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        theta3_def, show (5 / 14 : ℝ) * (14 : ℕ) = (5 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]; norm_num
    have hRi_hi : (3 : ℝ) ^ (-theta3) < 678 / 1000 := by
      have h1 : (1000 / 678 : ℝ) < (3 : ℝ) ^ theta3 := by
        rw [theta3_def]
        exact rpow_div_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← one_div]
      exact ((one_div_lt_one_div (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num)).mpr h1).trans_eq (by norm_num)
    have hx_eq : x = 1 / 3 := by norm_num [x]
    have hT_le : |T| ≤ 216 / 100 := by
      have hlo3 : 1 - (3 : ℝ) ^ theta3 - (3 : ℝ) ^ (-theta3) ≤ S := by simpa using hlo
      have hhi3 : S ≤ 1 + (3 : ℝ) ^ theta3 + (3 : ℝ) ^ (-theta3) := by simpa using hhi
      have hT3 : |T| ≤ (3 : ℝ) ^ theta3 + (3 : ℝ) ^ (-theta3) :=
        abs_le.mpr ⟨by dsimp only [T]; linarith, by dsimp only [T]; linarith⟩
      linarith
    have hTx : |T * (1 / 3)| ≤ 18 / 25 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; linarith
    obtain ⟨hu1, hu2⟩ := abs_le.mp hTx
    rw [hx_eq]
    have hquad : (4 / 5 : ℝ) ≤ (1 + 1 / 3 + T * (1 / 3)) * (1 + (1 / 3) ^ 2 - T * (1 / 3)) :=
      quad_convex_lower_bound (by norm_num) hu1 hu2 (by norm_num) (by norm_num)
    linarith
  · have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hx5 : x ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp5r
    have hRx5 : (p : ℝ) ^ theta3 * x ≤ 2 / 5 := by
      have hp914 : (5 / 2 : ℝ) < (p : ℝ) ^ ((9 : ℕ) / (14 : ℕ) : ℝ) :=
        (rpow_div_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num : (5 / 2 : ℝ) ^ 14 < (5 : ℝ) ^ 9)).trans_le
          (Real.rpow_le_rpow (by norm_num) hp5r (by norm_num))
      dsimp only [x]
      rw [mul_one_div, div_le_iff₀ hp_pos, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 2 / 5)]
      calc (p : ℝ) ^ theta3 / (2 / 5 : ℝ) = (p : ℝ) ^ theta3 * (5 / 2 : ℝ) := by ring
        _ ≤ (p : ℝ) ^ theta3 * (p : ℝ) ^ ((9 : ℕ) / (14 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hp914.le (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (theta3 + (9 : ℕ) / (14 : ℕ)) := (Real.rpow_add hp_pos _ _).symm
        _ = p := by rw [theta3_def]; norm_num
    have hTx : |T * x| ≤ 3 / 5 := by
      rw [abs_mul, abs_of_pos hx0]
      have hTabs' : |T| ≤ (p : ℝ) ^ theta3 + (p : ℝ) ^ (-theta3) :=
        abs_le.mpr ⟨by dsimp only [T]; linarith, by dsimp only [T]; linarith⟩
      have h1 : |T| * x ≤ (p : ℝ) ^ theta3 * x + (p : ℝ) ^ (-theta3) * x :=
        (mul_le_mul_of_nonneg_right hTabs' hx0.le).trans_eq (by ring)
      have h2 : (p : ℝ) ^ (-theta3) * x ≤ 1 / 5 :=
        (mul_le_mul hRinv hx5 hx0.le zero_le_one).trans_eq (one_mul _)
      linarith
    obtain ⟨hu1, hu2⟩ := abs_le.mp hTx
    have hquad : (16 / 25 : ℝ) ≤ (1 + x + T * x) * (1 + x ^ 2 - T * x) :=
      quad_convex_lower_bound (by norm_num) hu1 hu2 (by nlinarith) (by nlinarith)
    exact (by linarith : (2 : ℝ) / 5 * (1 + x) ≤ (1 - x) * (16 / 25)).trans
      (mul_le_mul_of_nonneg_left hquad (by linarith))

end OddPrimeLocalPolynomials

/-! ### 3. Exact Closed-Form Prime-Power Hecke Series -/

section PrimePowerHeckeSeries

private lemma selfDual_prime_pow_recurrence {ϕ : HeckeWhittakerForm}
    [hcusp : IsSL3HeckeMaassCuspForm ϕ] (hdual : ϕ.dual = ϕ)
    (hrec : HasExactPrimeHeckeRecurrence ϕ) {p : ℕ} (hp : p.Prime) :
    ϕ.coeff 1 1 = 1 ∧
      ϕ.coeff (p ^ 2) 1 = ϕ.coeff p 1 ^ 2 - ϕ.coeff p 1 ∧
      ∀ m : ℕ, ϕ.coeff (p ^ (m + 3)) 1 =
        ϕ.coeff p 1 * ϕ.coeff (p ^ (m + 2)) 1 - ϕ.coeff p 1 * ϕ.coeff (p ^ (m + 1)) 1 +
          ϕ.coeff (p ^ m) 1 := by
  have hcomm := dual_coeff_comm hdual
  refine ⟨hcusp.coeff_one_one, ?_, fun m ↦ ?_⟩
  · have h1 := (hasExactPrimeHeckeRecurrence_iff ϕ).mp hrec p 1 hp
    have hndvd1 : ¬ p ∣ 1 := hp.not_dvd_one
    simp only [dvd_refl, ↓reduceIte, hndvd1, add_zero, Nat.div_self hp.pos, mul_one] at h1
    rw [show p * p = p ^ 2 by ring, hcomm 1 p, hcomm 1 (p ^ 2), hcomm p 1] at h1
    rw [hcomm p 1]; linear_combination -h1
  · have hb := (hasExactPrimeHeckeRecurrence_iff ϕ).mp hrec (p ^ (m + 2)) 1 hp
    have hdvd_b : p ∣ p ^ (m + 2) := dvd_pow_self p (by omega)
    have hdiv_b : p ^ (m + 2) / p = p ^ (m + 1) := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    simp only [hdvd_b, ↓reduceIte, hp.not_dvd_one, add_zero, mul_one, hdiv_b] at hb
    have ha := (hasExactPrimeHeckeRecurrence_iff ϕ).mp hrec 1 (p ^ (m + 1)) hp
    have hdvd_a : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
    have hdiv_a : p ^ (m + 1) / p = p ^ m := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    simp only [hp.not_dvd_one, ↓reduceIte, hdvd_a, add_zero, mul_one, hdiv_a] at ha
    rw [← pow_succ'] at hb
    rw [hcomm 1 (p ^ (m + 2)), hcomm 1 p, hcomm 1 (p ^ (m + 3)), hcomm p (p ^ (m + 1))] at hb
    rw [hcomm 1 p] at ha
    linear_combination -hb + ha

private noncomputable def satakeHomogSum (β γ : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), β ^ j * γ ^ (k - j)

private lemma satakeHomogInner_rec {β γ : ℂ} (hbg : β * γ = 1) (k : ℕ) :
    let h := fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), β ^ j * γ ^ (n - j)
    h (k + 2) = (β + γ) * h (k + 1) - h k := by
  intro h
  have step (n : ℕ) : h (n + 1) = γ * h n + β ^ (n + 1) := by
    dsimp only [h]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ]; ring
  have h1 := step (k + 1)
  have h2 := step k
  have hpow : β ^ (k + 1 + 1) = β * β ^ (k + 1) := pow_succ' β (k + 1)
  linear_combination h1 - β * h2 - hpow - h k * hbg

private lemma coeff_prime_pow_eq_satakeHomogSum {ϕ : HeckeWhittakerForm}
    [IsSL3HeckeMaassCuspForm ϕ] (hdual : ϕ.dual = ϕ) (hrec : HasExactPrimeHeckeRecurrence ϕ)
    {p : ℕ} (hp : p.Prime) {β γ : ℂ} (hbg : β * γ = 1) (hc1 : ϕ.coeff p 1 = 1 + β + γ) :
    ∀ m : ℕ, ϕ.coeff (p ^ m) 1 = satakeHomogSum β γ m := by
  obtain ⟨h0, h2, hstep⟩ := selfDual_prime_pow_recurrence hdual hrec hp
  have hrecH : ∀ m : ℕ, satakeHomogSum β γ (m + 3) =
      (1 + β + γ) * satakeHomogSum β γ (m + 2) - (1 + β + γ) * satakeHomogSum β γ (m + 1) +
        satakeHomogSum β γ m := by
    intro m
    let inner := fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), β ^ j * γ ^ (n - j)
    have hs (n : ℕ) : satakeHomogSum β γ (n + 1) = satakeHomogSum β γ n + inner (n + 1) :=
      Finset.sum_range_succ _ (n + 1)
    have hir : inner (m + 3) = (β + γ) * inner (m + 2) - inner (m + 1) :=
      satakeHomogInner_rec hbg (m + 1)
    rw [hs (m + 2), hs (m + 1), hs m]
    linear_combination hir
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · simpa [satakeHomogSum] using h0
    · simp [satakeHomogSum, Finset.sum_range_succ, hc1]; ring
    · rw [h2, hc1]; simp [satakeHomogSum, Finset.sum_range_succ]
      linear_combination hbg
    · rw [hstep k, hc1, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega), hrecH k]

private lemma norm_satakeHomogSum_le {β γ : ℂ} {R : ℝ} (hR1 : 1 ≤ R) (hb : ‖β‖ ≤ R)
    (hg : ‖γ‖ ≤ R) (m : ℕ) :
    ‖satakeHomogSum β γ m‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ m := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  rw [satakeHomogSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (m + 1), ‖∑ j ∈ Finset.range (k + 1), β ^ j * γ ^ (k - j)‖
      ≤ ∑ _k ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * R ^ m := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j ∈ Finset.range (k + 1), ‖β ^ j * γ ^ (k - j)‖
            ≤ ∑ _j ∈ Finset.range (k + 1), R ^ m := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_mul, norm_pow, norm_pow]
              calc ‖β‖ ^ j * ‖γ‖ ^ (k - j) ≤ R ^ j * R ^ (k - j) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb _)
                      (pow_le_pow_left₀ (norm_nonneg _) hg _) (pow_nonneg (norm_nonneg _) _)
                      (pow_nonneg hR0 _)
                _ = R ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
                _ ≤ R ^ m := pow_le_pow_right₀ hR1 hkm
          _ = ((k + 1 : ℕ) : ℝ) * R ^ m := by simp
          _ ≤ ((m + 1 : ℕ) : ℝ) * R ^ m :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hkm 1)
              (pow_nonneg hR0 _)
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * R ^ m := by simp [sq, mul_assoc]

private lemma three_step_tsum_eval {u : ℕ → ℝ} {B x : ℝ}
    (hsum : Summable (fun k : ℕ ↦ u k * x ^ k))
    (hrec : ∀ k : ℕ, u (k + 3) - B * u (k + 2) + B * u (k + 1) - u k = 0) :
    (1 - B * x + B * x ^ 2 - x ^ 3) * (∑' k : ℕ, u k * x ^ k) =
      u 0 + (u 1 - B * u 0) * x + (u 2 - B * u 1 + B * u 0) * x ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ u k * x ^ k
  have hs1 : Summable (fun k : ℕ ↦ f (k + 1)) := hsum.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun k : ℕ ↦ f (k + 2)) := hsum.comp_injective (add_left_injective 2)
  have hs3 : Summable (fun k : ℕ ↦ f (k + 3)) := hsum.comp_injective (add_left_injective 3)
  have ht0 : (∑' k : ℕ, f k) = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
    rw [hsum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    dsimp [f]; ring
  have ht1 : (∑' k : ℕ, f k) = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
    rw [hsum.tsum_eq_zero_add, hs1.tsum_eq_zero_add]; dsimp [f]; ring
  have ht2 : (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := hsum.tsum_eq_zero_add
  have hcomb : (∑' k : ℕ, f (k + 3)) - B * x * (∑' k : ℕ, f (k + 2)) +
      B * x ^ 2 * (∑' k : ℕ, f (k + 1)) - x ^ 3 * (∑' k : ℕ, f k) = 0 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hs3.tsum_sub (hs2.mul_left (B * x)),
      ← (hs3.sub (hs2.mul_left (B * x))).tsum_add (hs1.mul_left (B * x ^ 2)),
      ← ((hs3.sub (hs2.mul_left (B * x))).add (hs1.mul_left (B * x ^ 2))).tsum_sub
        (hsum.mul_left (x ^ 3))]
    convert tsum_zero with k
    dsimp [f]
    linear_combination x ^ (k + 3) * hrec k
  change (1 - B * x + B * x ^ 2 - x ^ 3) * (∑' k : ℕ, f k) = _
  have hbase : u 0 + (u 1 - B * u 0) * x + (u 2 - B * u 1 + B * u 0) * x ^ 2 =
      f 0 + f 1 + f 2 - B * x * (f 0 + f 1) + B * x ^ 2 * f 0 := by dsimp [f]; ring
  rw [hbase]
  linear_combination ht0 - B * x * ht1 + B * x ^ 2 * ht2 + hcomb

private lemma satake_pair_of_selfDual_kimSarnak {ϕ : HeckeWhittakerForm} (hdual : ϕ.dual = ϕ)
    {p : ℕ} (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    ∃ β γ : ℂ, β * γ = 1 ∧ ‖β‖ ≤ (p : ℝ) ^ theta3 ∧ ‖γ‖ ≤ (p : ℝ) ^ theta3 ∧
      ϕ.coeff p 1 = 1 + β + γ := by
  obtain ⟨α₁, α₂, α₃, hprod, -, hbd, hc1, hc2⟩ := hks
  have h1 : ‖α₁‖ ≤ (p : ℝ) ^ theta3 := hbd α₁ (by simp)
  have h2 : ‖α₂‖ ≤ (p : ℝ) ^ theta3 := hbd α₂ (by simp)
  have h3 : ‖α₃‖ ≤ (p : ℝ) ^ theta3 := hbd α₃ (by simp)
  have hmem := SatisfiesUnitaryKimSarnakAt.one_mem_of_dual_eq hdual hprod hc1 hc2
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨α₂, α₃, by simpa using hprod, h2, h3, hc1⟩
  · exact ⟨α₁, α₃, by linear_combination hprod, h1, h3, by rw [hc1]; ring⟩
  · exact ⟨α₁, α₂, by simpa using hprod, h1, h2, by rw [hc1]; ring⟩

private lemma summable_prime_pow_re_aux {ϕ : HeckeWhittakerForm} [IsSL3HeckeMaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) (hrec : HasExactPrimeHeckeRecurrence ϕ) {p : ℕ} (hp : p.Prime)
    (hks : SatisfiesUnitaryKimSarnakAt ϕ p) (a b : ℕ) :
    Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i + a)) 1).re / (p : ℝ) ^ (i + b)) := by
  obtain ⟨β, γ, hbg, hb, hg, hc1⟩ := satake_pair_of_selfDual_kimSarnak hdual hks
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set R : ℝ := (p : ℝ) ^ theta3
  have hR1 : 1 ≤ R := Real.one_le_rpow hp1.le theta3_pos.le
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hr2x : R ^ 2 * x < 1 := by
    dsimp only [R, x]
    rw [mul_one_div, div_lt_iff₀ hp_pos, one_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le]
    calc (p : ℝ) ^ (theta3 * (2 : ℕ)) < (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hp1 (by rw [theta3_def]; norm_num)
      _ = p := Real.rpow_one _
  obtain ⟨r, hr_lt1, hr_gt⟩ : ∃ r : ℝ, r < 1 ∧ R ^ 2 * x < r :=
    ⟨(R ^ 2 * x + 1) / 2, by linarith, by linarith⟩
  have hr0 : 0 < r := (mul_nonneg (sq_nonneg R) hx0).trans_lt hr_gt
  have hratio : R ^ 2 * x / r < 1 := (div_lt_one hr0).mpr hr_gt
  have htend : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i) Filter.atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2
      (div_nonneg (mul_nonneg (sq_nonneg R) hx0) hr0.le) hratio
  have htend' : Filter.Tendsto
      (fun i : ℕ ↦ (R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i)
      Filter.atTop (𝓝 0) := by
    have hrat : Filter.Tendsto
        (fun i : ℕ ↦ (R ^ a * x ^ b) * ((2 * (i : ℝ) + a + 1) ^ 2 / (i : ℝ) ^ 2))
        Filter.atTop (𝓝 (R ^ a * x ^ b * 4)) := by
      have h1 : Filter.Tendsto (fun i : ℕ ↦ (2 + ((a : ℝ) + 1) / (i : ℝ)) ^ 2)
          Filter.atTop (𝓝 4) := by
        have hdiv : Filter.Tendsto (fun i : ℕ ↦ ((a : ℝ) + 1) / (i : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [add_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] using (hdiv.const_add (2 : ℝ)).pow 2
      refine tendsto_const_nhds.mul (h1.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop 1] with i hi
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hi0]; ring
    have hev : (fun i : ℕ ↦ (R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i)
        =ᶠ[Filter.atTop]
        fun i : ℕ ↦ ((R ^ a * x ^ b) * ((2 * (i : ℝ) + a + 1) ^ 2 / (i : ℝ) ^ 2)) *
          ((i : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with i hi
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hi0]
    simpa [mul_zero] using (hrat.mul htend).congr' hev.symm
  obtain ⟨N, hN⟩ := (htend'.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let C : ℝ := max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun i ↦ (R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0.le hr_lt1).mul_left C) fun i ↦ ?_
  have hterm : ‖(ϕ.coeff (p ^ (2 * i + a)) 1).re / (p : ℝ) ^ (i + b)‖ ≤
      (R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x) ^ i := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hp_pos.le (i + b))]
    calc |(ϕ.coeff (p ^ (2 * i + a)) 1).re| / (p : ℝ) ^ (i + b)
        ≤ ‖ϕ.coeff (p ^ (2 * i + a)) 1‖ / (p : ℝ) ^ (i + b) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hp_pos.le _)
      _ ≤ (((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * R ^ (2 * i + a)) / (p : ℝ) ^ (i + b) := by
          rw [coeff_prime_pow_eq_satakeHomogSum hdual hrec hp hbg hc1]
          exact div_le_div_of_nonneg_right (norm_satakeHomogSum_le hR1 hb hg (2 * i + a))
            (pow_nonneg hp_pos.le _)
      _ = (R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x) ^ i := by
          rw [pow_add, pow_add, pow_mul, mul_pow]
          dsimp [x]; rw [one_div, inv_pow, inv_pow]; ring
  have hcoeff_le : (R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i ≤ C := by
    by_cases hi : i ≤ N
    · exact le_trans (Finset.le_sup' (fun k ↦ (R ^ a * x ^ b) * ((2 * k + a + 1 : ℕ) : ℝ) ^ 2 *
        (R ^ 2 * x / r) ^ k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (le_max_right _ _)
    · exact (hN i (by omega)).le.trans (le_max_left _ _)
  calc ‖(ϕ.coeff (p ^ (2 * i + a)) 1).re / (p : ℝ) ^ (i + b)‖
      ≤ ((R ^ a * x ^ b) * ((2 * i + a + 1 : ℕ) : ℝ) ^ 2 * (R ^ 2 * x / r) ^ i) * r ^ i := by
        refine hterm.trans_eq ?_
        rw [mul_assoc _ _ (r ^ i), ← mul_pow, div_mul_cancel₀ _ hr0.ne']
    _ ≤ C * r ^ i := mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hr0.le i)

private lemma selfDual_re_recurrence_aux {ϕ : HeckeWhittakerForm} [IsSL3HeckeMaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) (hrec : HasExactPrimeHeckeRecurrence ϕ) {p : ℕ} (hp : p.Prime)
    (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    let S : ℝ := (ϕ.coeff p 1).re
    (ϕ.coeff 1 1).re = 1 ∧ (ϕ.coeff (p ^ 2) 1).re = S ^ 2 - S ∧
      (ϕ.coeff (p ^ 3) 1).re = S ^ 3 - 2 * S ^ 2 + 1 ∧
      (ϕ.coeff (p ^ 4) 1).re = S ^ 4 - 3 * S ^ 3 + S ^ 2 + 2 * S ∧
      (ϕ.coeff (p ^ 5) 1).re = S ^ 5 - 4 * S ^ 4 + 3 * S ^ 3 + 3 * S ^ 2 - 2 * S ∧
      ∀ m : ℕ, (ϕ.coeff (p ^ (m + 3)) 1).re =
        S * (ϕ.coeff (p ^ (m + 2)) 1).re - S * (ϕ.coeff (p ^ (m + 1)) 1).re +
          (ϕ.coeff (p ^ m) 1).re := by
  intro S
  have him : (ϕ.coeff p 1).im = 0 := hks.coeff_im_eq_zero_of_dual_eq hdual
  obtain ⟨h0, h2, hstep⟩ := selfDual_prime_pow_recurrence hdual hrec hp
  have hre_step : ∀ m : ℕ, (ϕ.coeff (p ^ (m + 3)) 1).re =
      S * (ϕ.coeff (p ^ (m + 2)) 1).re - S * (ϕ.coeff (p ^ (m + 1)) 1).re +
        (ϕ.coeff (p ^ m) 1).re := by
    intro m
    have h := congr_arg Complex.re (hstep m)
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, him, zero_mul, sub_zero] at h
    exact h
  have h0re : (ϕ.coeff 1 1).re = 1 := by rw [h0]; simp
  have h1re : (ϕ.coeff p 1).re = S := rfl
  have h2re : (ϕ.coeff (p ^ 2) 1).re = S ^ 2 - S := by
    rw [h2, pow_two, Complex.sub_re, Complex.mul_re, him, mul_zero, sub_zero]
    dsimp only [S]; ring
  have h3re : (ϕ.coeff (p ^ 3) 1).re = S ^ 3 - 2 * S ^ 2 + 1 := by
    have h := hre_step 0
    simp only [zero_add, pow_zero, pow_one] at h
    rw [h, h2re, h1re, h0re]; ring
  have h4re : (ϕ.coeff (p ^ 4) 1).re = S ^ 4 - 3 * S ^ 3 + S ^ 2 + 2 * S := by
    have h := hre_step 1
    simp only [pow_one] at h
    rw [h, h3re, h2re, h1re]; ring
  have h5re : (ϕ.coeff (p ^ 5) 1).re = S ^ 5 - 4 * S ^ 4 + 3 * S ^ 3 + 3 * S ^ 2 - 2 * S := by
    have h := hre_step 2
    rw [h, h4re, h3re, h2re]; ring
  exact ⟨h0re, h2re, h3re, h4re, h5re, hre_step⟩

/-- Exact closed-form evaluation of the even prime-power series $\sum_{i=0}^\infty
\frac{\lambda(p^{2i}, 1)}{p^i}$ for a self-dual Hecke–Maass cusp form satisfying
`SatisfiesUnitaryKimSarnakAt`. -/
theorem tsum_coeff_even_prime_pow {ϕ : HeckeWhittakerForm} [IsSL3HeckeMaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) (hrec : HasExactPrimeHeckeRecurrence ϕ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i)) 1).re / (p : ℝ) ^ i) ∧
      (∑' i : ℕ, (ϕ.coeff (p ^ (2 * i)) 1).re / (p : ℝ) ^ i) =
        let S : ℝ := (ϕ.coeff p 1).re
        let x : ℝ := (1 : ℝ) / (p : ℝ)
        (1 + S * x) / (1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3) := by
  have hsumm : Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i)) 1).re / (p : ℝ) ^ i) := by
    simpa only [add_zero] using summable_prime_pow_re_aux hdual hrec hp hks 0 0
  refine ⟨hsumm, ?_⟩
  set S : ℝ := (ϕ.coeff p 1).re
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  have hsum_x : Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i)) 1).re * x ^ i) :=
    hsumm.congr fun i ↦ by dsimp [x]; rw [one_div, inv_pow, div_eq_mul_inv]
  obtain ⟨h0re, h2re, -, h4re, -, hre_step⟩ := selfDual_re_recurrence_aux hdual hrec hp hks
  have hre_even : ∀ k : ℕ, (ϕ.coeff (p ^ (2 * (k + 3))) 1).re -
      (S ^ 2 - 2 * S) * (ϕ.coeff (p ^ (2 * (k + 2))) 1).re +
      (S ^ 2 - 2 * S) * (ϕ.coeff (p ^ (2 * (k + 1))) 1).re -
      (ϕ.coeff (p ^ (2 * k)) 1).re = 0 := by
    intro k
    have h2k3 := hre_step (2 * k + 3)
    have h2k2 := hre_step (2 * k + 2)
    have h2k1 := hre_step (2 * k + 1)
    have h2k0 := hre_step (2 * k)
    rw [show 2 * (k + 3) = 2 * k + 6 by ring, show 2 * (k + 2) = 2 * k + 4 by ring,
      show 2 * (k + 1) = 2 * k + 2 by ring, h2k3, h2k2, h2k1, h2k0]
    ring
  have heval := three_step_tsum_eval hsum_x hre_even
  have hu0 : (ϕ.coeff (p ^ (2 * 0)) 1).re = 1 := by simpa using h0re
  have hu1 : (ϕ.coeff (p ^ (2 * 1)) 1).re = S ^ 2 - S := by simpa using h2re
  have hu2 : (ϕ.coeff (p ^ (2 * 2)) 1).re = S ^ 4 - 3 * S ^ 3 + S ^ 2 + 2 * S := by
    simpa using h4re
  rw [hu0, hu1, hu2] at heval
  have hQp_pos := gl3LocalFactorQ_pos hp hp2 (hks.coeff_re_bounds_of_dual_eq hdual).1
    (hks.coeff_re_bounds_of_dual_eq hdual).2
  have heq : (1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3) *
      (∑' i : ℕ, (ϕ.coeff (p ^ (2 * i)) 1).re / (p : ℝ) ^ i) = 1 + S * x := by
    have hsum_eq : (∑' i : ℕ, (ϕ.coeff (p ^ (2 * i)) 1).re / (p : ℝ) ^ i) =
        ∑' i : ℕ, (ϕ.coeff (p ^ (2 * i)) 1).re * x ^ i := by
      congr 1 with i; dsimp [x]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hsum_eq, heval]; ring
  exact eq_div_of_mul_eq hQp_pos.ne' (by rw [mul_comm]; exact heq)

/-- Exact closed-form evaluation of the odd prime-power series $\sum_{i=0}^\infty
\frac{\lambda(p^{2i+1}, 1)}{p^{i+1}}$ for a self-dual Hecke–Maass cusp form satisfying
`SatisfiesUnitaryKimSarnakAt`. -/
theorem tsum_coeff_odd_prime_pow {ϕ : HeckeWhittakerForm} [IsSL3HeckeMaassCuspForm ϕ]
    (hdual : ϕ.dual = ϕ) (hrec : HasExactPrimeHeckeRecurrence ϕ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hks : SatisfiesUnitaryKimSarnakAt ϕ p) :
    Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i + 1)) 1).re / (p : ℝ) ^ (i + 1)) ∧
      (∑' i : ℕ, (ϕ.coeff (p ^ (2 * i + 1)) 1).re / (p : ℝ) ^ (i + 1)) =
        let S : ℝ := (ϕ.coeff p 1).re
        let x : ℝ := (1 : ℝ) / (p : ℝ)
        (S * x + x ^ 2) / (1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3) := by
  have hsumm : Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i + 1)) 1).re / (p : ℝ) ^ (i + 1)) :=
    summable_prime_pow_re_aux hdual hrec hp hks 1 1
  refine ⟨hsumm, ?_⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set S : ℝ := (ϕ.coeff p 1).re
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  have hsum_x : Summable (fun i : ℕ ↦ (ϕ.coeff (p ^ (2 * i + 1)) 1).re * x ^ i) := by
    refine (hsumm.mul_left (p : ℝ)).congr fun i ↦ ?_
    dsimp only [x]
    rw [one_div, inv_pow, div_eq_mul_inv, pow_succ (p : ℝ) i, mul_inv]
    field_simp [hp_pos.ne']
  obtain ⟨-, -, h3re, -, h5re, hre_step⟩ := selfDual_re_recurrence_aux hdual hrec hp hks
  have hre_odd : ∀ k : ℕ, (ϕ.coeff (p ^ (2 * (k + 3) + 1)) 1).re -
      (S ^ 2 - 2 * S) * (ϕ.coeff (p ^ (2 * (k + 2) + 1)) 1).re +
      (S ^ 2 - 2 * S) * (ϕ.coeff (p ^ (2 * (k + 1) + 1)) 1).re -
      (ϕ.coeff (p ^ (2 * k + 1)) 1).re = 0 := by
    intro k
    have h2k4 := hre_step (2 * k + 4)
    have h2k3 := hre_step (2 * k + 3)
    have h2k2 := hre_step (2 * k + 2)
    have h2k1 := hre_step (2 * k + 1)
    rw [show 2 * (k + 3) + 1 = 2 * k + 7 by ring, show 2 * (k + 2) + 1 = 2 * k + 5 by ring,
      show 2 * (k + 1) + 1 = 2 * k + 3 by ring, h2k4, h2k3, h2k2, h2k1]
    ring
  have heval := three_step_tsum_eval hsum_x hre_odd
  have hu0 : (ϕ.coeff (p ^ (2 * 0 + 1)) 1).re = S := by simp [S]
  have hu1 : (ϕ.coeff (p ^ (2 * 1 + 1)) 1).re = S ^ 3 - 2 * S ^ 2 + 1 := by simpa using h3re
  have hu2 :
      (ϕ.coeff (p ^ (2 * 2 + 1)) 1).re = S ^ 5 - 4 * S ^ 4 + 3 * S ^ 3 + 3 * S ^ 2 - 2 * S := by
    simpa using h5re
  rw [hu0, hu1, hu2] at heval
  have hQp_pos := gl3LocalFactorQ_pos hp hp2 (hks.coeff_re_bounds_of_dual_eq hdual).1
    (hks.coeff_re_bounds_of_dual_eq hdual).2
  have hsum_eq : (∑' i : ℕ, (ϕ.coeff (p ^ (2 * i + 1)) 1).re / (p : ℝ) ^ (i + 1)) =
      x * ∑' i : ℕ, (ϕ.coeff (p ^ (2 * i + 1)) 1).re * x ^ i := by
    rw [← tsum_mul_left]
    congr 1 with i
    dsimp only [x]
    rw [div_eq_mul_inv, one_div, inv_pow, pow_succ (p : ℝ) i, mul_inv]
    ring
  rw [hsum_eq]
  have heq : (1 - (S ^ 2 - 2 * S) * x + (S ^ 2 - 2 * S) * x ^ 2 - x ^ 3) *
      (x * ∑' i : ℕ, (ϕ.coeff (p ^ (2 * i + 1)) 1).re * x ^ i) = S * x + x ^ 2 := by
    rw [← mul_assoc, mul_comm _ x, mul_assoc, heval]; ring
  exact eq_div_of_mul_eq hQp_pos.ne' (by rw [mul_comm]; exact heq)

end PrimePowerHeckeSeries

end PaperLib.AutomorphicForm
