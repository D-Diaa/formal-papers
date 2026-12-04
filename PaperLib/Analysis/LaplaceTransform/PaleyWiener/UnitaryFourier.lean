module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.GelfandShilovZ
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.BromwichInversion
import TauCeti.Analysis.Fourier.Inversion

/-!
# Unitary Fourier Paley--Wiener Isomorphism on $\mathcal{Z}(\mathbb{R})$ and Strict Inclusions

This module establishes the full unitary Fourier Paley--Wiener characterization of the
Gel'fand--Shilov space $\mathcal{Z}(\mathbb{R})$, its $\mathbb{C}$-linear and sequential
isomorphism with compactly supported smooth test functions `𝓓((⊤ : Opens ℝ), ℂ)` on $\mathbb{R}$,
and explicit strict-inclusion witnesses separating $\mathcal{Z}(\mathbb{R})$,
$\mathcal{D}(\mathbb{R}, \mathbb{C})$, and $\mathcal{S}(\mathbb{R}, \mathbb{C})$, following:
1. Smoothness, compact support in $[-B, B]$, and mutual inversion of `PaleyWiener.unitaryFourierInv`
   and `PaleyWiener.unitaryFourier` between compactly supported smooth functions and
   `PaleyWiener.IsGelfandShilovZOn B`, yielding
   `PaleyWiener.isGelfandShilovZOn_iff_exists_unitaryFourier`.
2. The canonical $\mathbb{C}$-linear isomorphism `PaleyWiener.unitaryFourierGelfandShilovEquiv`
   between `𝓓((⊤ : Opens ℝ), ℂ)` and `PaleyWiener.GelfandShilovZ`, sequential convergence predicates
   `PaleyWiener.IsSeqTendstoCompactTest` and `PaleyWiener.IsSeqTendstoGelfandShilovZ`, and the
   sequential homeomorphism `PaleyWiener.isSeqTendstoGelfandShilovZ_unitaryFourierEquiv_iff`.
3. Explicit separation witnesses `PaleyWiener.not_isGelfandShilovZ_posBump12` and
   `PaleyWiener.not_hasCompactSupport_unitaryFourier_posBump12`.

## Main declarations

- `PaleyWiener.contDiff_unitaryFourierInv`, `PaleyWiener.isSupportedInIcc_unitaryFourierInv`,
  `PaleyWiener.unitaryFourier_unitaryFourierInv`,
  `PaleyWiener.unitaryFourierInv_unitaryFourier_of_isSupportedInIcc`,
  `PaleyWiener.isGelfandShilovZOn_iff_exists_unitaryFourier`
- `PaleyWiener.unitaryFourierGelfandShilovEquiv`, `PaleyWiener.IsSeqTendstoCompactTest`,
  `PaleyWiener.IsSeqTendstoGelfandShilovZ`,
  `PaleyWiener.isSeqTendstoGelfandShilovZ_unitaryFourierEquiv_iff`
- `PaleyWiener.posBump12TopTest`, `PaleyWiener.not_isGelfandShilovZ_posBump12`,
  `PaleyWiener.not_hasCompactSupport_unitaryFourier_posBump12`
-/

@[expose] public section

section UnitaryFourier

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology FourierTransform SchwartzMap

namespace PaleyWiener

/-- Rescaling by $2\pi$ sends `IsGelfandShilovEntireOn B F` to
`IsRapidPaleyWiener B (fun ζ ↦ F (2 * π * ζ))`. -/
lemma isRapidPaleyWiener_comp_two_pi {B : ℝ} {F : ℂ → ℂ} (hF : IsGelfandShilovEntireOn B F) :
    IsRapidPaleyWiener B (fun ζ : ℂ ↦ F (2 * (Real.pi : ℂ) * ζ)) := by
  let F_sc : ℂ → ℂ := fun ζ ↦ F (2 * (Real.pi : ℂ) * ζ)
  have hF_sc_gs : IsGelfandShilovEntireOn (2 * Real.pi * B) F_sc := by
    refine ⟨hF.1.comp (differentiable_id.const_mul _), fun k ↦ ?_⟩
    obtain ⟨C, hC, hb⟩ := hF.2 k
    refine ⟨(2 * Real.pi)⁻¹ ^ k * C, by positivity, fun ζ ↦ ?_⟩
    have hb_z := hb (2 * (Real.pi : ℂ) * ζ)
    have hnorm_z : ‖2 * (Real.pi : ℂ) * ζ‖ = 2 * Real.pi * ‖ζ‖ := by
      simp [abs_of_pos Real.pi_pos]
    have him_z : |(2 * (Real.pi : ℂ) * ζ).im| = 2 * Real.pi * |ζ.im| := by
      have him : (2 * (Real.pi : ℂ) * ζ).im = 2 * Real.pi * ζ.im := by simp
      rw [him, abs_mul, abs_of_pos Real.two_pi_pos]
    rw [hnorm_z, mul_pow, him_z, ← mul_assoc B, mul_comm B (2 * Real.pi), mul_assoc] at hb_z
    have hm := mul_le_mul_of_nonneg_left hb_z (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ k)
    have hlhs : (2 * Real.pi)⁻¹ ^ k *
        ((2 * Real.pi) ^ k * (‖ζ‖ ^ k * ‖F (2 * (Real.pi : ℂ) * ζ)‖)) = ‖ζ‖ ^ k * ‖F_sc ζ‖ := by
      dsimp only [F_sc]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.two_pi_pos.ne', one_pow, one_mul]
    rw [← hlhs]
    linarith
  have h := isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mp hF_sc_gs
  rwa [mul_div_cancel_left₀ B Real.two_pi_pos.ne'] at h

/-- Expressing `unitaryFourierInv φ` as $\sqrt{2\pi}$ times the Schwartz inverse Fourier transform
of the $2\pi$-rescaled entire extension `F` when $B \ge 0$, `IsGelfandShilovEntireOn B F`, and
$F|_{\mathbb{R}} = \varphi$. -/
lemma unitaryFourierInv_eq_sqrt_two_pi_mul_fourierInv_schwartz {B : ℝ} (hB : 0 ≤ B)
    {F : ℂ → ℂ} {φ : ℝ → ℂ} (hF : IsGelfandShilovEntireOn B F)
    (hF_eq : ∀ x : ℝ, F x = φ x) :
    unitaryFourierInv φ = fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
      (𝓕⁻ (schwartzOfRapidPaleyWiener hB (isRapidPaleyWiener_comp_two_pi hF)) : 𝓢(ℝ, ℂ)) x := by
  ext x
  rw [unitaryFourierInv_eq_fourierInv]
  congr 1
  have hfn : (fun η : ℝ ↦ φ (2 * Real.pi * η)) =
      (schwartzOfRapidPaleyWiener hB (isRapidPaleyWiener_comp_two_pi hF) : ℝ → ℂ) := by
    ext η
    rw [schwartzOfRapidPaleyWiener_apply]
    have hc : 2 * (Real.pi : ℂ) * (η : ℂ) = ((2 * Real.pi * η : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, hF_eq]
  rw [hfn, SchwartzMap.fourierInv_coe]

/-- Smoothness of `unitaryFourierInv φ` for `IsGelfandShilovZOn B φ` ($B \ge 0$). -/
theorem contDiff_unitaryFourierInv {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℂ}
    (hφ : IsGelfandShilovZOn B φ) : ContDiff ℝ ∞ (unitaryFourierInv φ) := by
  obtain ⟨F, hF, hF_eq⟩ := hφ
  rw [unitaryFourierInv_eq_sqrt_two_pi_mul_fourierInv_schwartz hB hF hF_eq]
  exact contDiff_const.mul
    (𝓕⁻ (schwartzOfRapidPaleyWiener hB (isRapidPaleyWiener_comp_two_pi hF)) : 𝓢(ℝ, ℂ)).smooth'

/-- Compact support in $[-B, B]$ of `unitaryFourierInv φ` for `IsGelfandShilovZOn B φ`
($B \ge 0$). -/
theorem isSupportedInIcc_unitaryFourierInv {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℂ}
    (hφ : IsGelfandShilovZOn B φ) : IsSupportedInIcc B (unitaryFourierInv φ) := by
  obtain ⟨F, hF, hF_eq⟩ := hφ
  rw [unitaryFourierInv_eq_sqrt_two_pi_mul_fourierInv_schwartz hB hF hF_eq]
  intro x hx
  dsimp only
  rw [isSupportedInIcc_fourierInv_schwartz hB (isRapidPaleyWiener_comp_two_pi hF) x hx, mul_zero]

/-- Fourier inversion recovery `unitaryFourier (unitaryFourierInv φ) = φ` for
`IsGelfandShilovZOn B φ` ($B \ge 0$). -/
theorem unitaryFourier_unitaryFourierInv {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℂ}
    (hφ : IsGelfandShilovZOn B φ) : unitaryFourier (unitaryFourierInv φ) = φ := by
  have hsupp := isSupportedInIcc_unitaryFourierInv hB hφ
  obtain ⟨F, hF, hF_eq⟩ := hφ
  let g_sch : 𝓢(ℝ, ℂ) := 𝓕⁻ (schwartzOfRapidPaleyWiener hB (isRapidPaleyWiener_comp_two_pi hF))
  ext ξ
  rw [unitaryFourier_eq_fourier, ← fourierLaplaceInterval_ofReal_eq_fourier hsupp,
    unitaryFourierInv_eq_sqrt_two_pi_mul_fourierInv_schwartz hB hF hF_eq]
  have hfl_smul : fourierLaplaceInterval B (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g_sch x)
      ((ξ / (2 * Real.pi) : ℝ) : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        fourierLaplaceInterval B g_sch ((ξ / (2 * Real.pi) : ℝ) : ℂ) :=
    fourierLaplaceInterval_smul B (Real.sqrt (2 * Real.pi) : ℂ) g_sch _
  rw [hfl_smul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'), one_mul,
    fourierLaplaceInterval_fourierInv_schwartz hB (isRapidPaleyWiener_comp_two_pi hF)]
  dsimp only
  have hxi : 2 * (Real.pi : ℂ) * ((ξ / (2 * Real.pi) : ℝ) : ℂ) = (ξ : ℂ) := by
    push_cast; field_simp [Real.two_pi_pos.ne']
  rw [hxi, hF_eq]

/-- Left-inverse identity on compactly supported smooth functions:
`unitaryFourierInv (unitaryFourier ψ) = ψ`. -/
theorem unitaryFourierInv_unitaryFourier_of_isSupportedInIcc {B : ℝ} (hB : 0 ≤ B) {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : IsSupportedInIcc B ψ) :
    unitaryFourierInv (unitaryFourier ψ) = ψ := by
  have hz := isGelfandShilovZOn_unitaryFourier hB hψ_smooth hψ_supp
  have hinv_smooth := contDiff_unitaryFourierInv hB hz
  have hinv_supp := isSupportedInIcc_unitaryFourierInv hB hz
  have hrec := unitaryFourier_unitaryFourierInv hB hz
  let d : ℝ → ℂ := unitaryFourierInv (unitaryFourier ψ) - ψ
  have hd_supp : IsSupportedInIcc B d := fun x hx ↦ by
    dsimp only [d, Pi.sub_apply]; rw [hinv_supp x hx, hψ_supp x hx, sub_zero]
  have hd_cont : Continuous d := hinv_smooth.continuous.sub hψ_smooth.continuous
  have hfour_zero : ∀ η : ℝ, 𝓕 d η = 0 := fun η ↦ by
    have hu : unitaryFourier (unitaryFourierInv (unitaryFourier ψ)) (2 * Real.pi * η) =
        unitaryFourier ψ (2 * Real.pi * η) := congr_fun hrec (2 * Real.pi * η)
    rw [unitaryFourier_eq_fourier, unitaryFourier_eq_fourier] at hu
    have hne : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
    have hfeq := mul_left_cancel₀ hne hu
    have hdiv : 2 * Real.pi * η / (2 * Real.pi) = η :=
      mul_div_cancel_left₀ η Real.two_pi_pos.ne'
    rw [hdiv] at hfeq
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul] at hfeq
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hint1 : Integrable (fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * η) * Complex.I) •
          unitaryFourierInv (unitaryFourier ψ) x) volume :=
      (Real.fourierIntegral_convergent_iff η).mpr
        (hinv_smooth.continuous.integrable_of_hasCompactSupport hinv_supp.hasCompactSupport) |>
        fun h ↦ h.congr (Eventually.of_forall fun x ↦ by
          simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
          push_cast; ring_nf)
    have hint2 : Integrable (fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * η) * Complex.I) • ψ x) volume :=
      (Real.fourierIntegral_convergent_iff η).mpr
        (hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_supp.hasCompactSupport) |>
        fun h ↦ h.congr (Eventually.of_forall fun x ↦ by
          simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
          push_cast; ring_nf)
    have h0 : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * η) * Complex.I) • d x) =
        ∫ x : ℝ, (Complex.exp (↑(-2 * Real.pi * x * η) * Complex.I) •
          unitaryFourierInv (unitaryFourier ψ) x -
          Complex.exp (↑(-2 * Real.pi * x * η) * Complex.I) • ψ x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [d]; simp [mul_sub])
    rw [h0, integral_sub hint1 hint2, hfeq, sub_self]
  have hd_zero : d = 0 :=
    hd_cont.eq_zero_of_fourier_eq_zero
      (hd_cont.integrable_of_hasCompactSupport hd_supp.hasCompactSupport)
      (funext hfour_zero)
  ext x
  exact sub_eq_zero.mp (congr_fun hd_zero x)

/-- Fixed-bandwidth Gel'fand--Shilov characterization ($B \ge 0$):
$\varphi \in \mathcal{Z}_B(\mathbb{R})$ if and only if $\varphi = \mathcal{F}_{\mathrm{u}} \psi$
for a smooth function $\psi$ supported in $[-B, B]$. -/
theorem isGelfandShilovZOn_iff_exists_unitaryFourier {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℂ} :
    IsGelfandShilovZOn B φ ↔
      ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ IsSupportedInIcc B ψ ∧ φ = unitaryFourier ψ := by
  constructor
  · intro hφ
    exact ⟨unitaryFourierInv φ, contDiff_unitaryFourierInv hB hφ,
      isSupportedInIcc_unitaryFourierInv hB hφ, (unitaryFourier_unitaryFourierInv hB hφ).symm⟩
  · rintro ⟨ψ, hs, hsupp, rfl⟩
    exact isGelfandShilovZOn_unitaryFourier hB hs hsupp

/-- Every compactly supported test function $\psi \in \mathcal{D}(\mathbb{R}, \mathbb{C})$ is
supported in $[-B, B]$ for some $B \ge 0$. -/
lemma exists_isSupportedInIcc_of_topTest (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    ∃ B ≥ 0, IsSupportedInIcc B ψ := by
  obtain ⟨B, hsub⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
    ψ.hasCompactSupport.isCompact.isBounded
  refine ⟨max B 0, le_max_right _ _, fun x hx ↦ by_contra fun hψx ↦ ?_⟩
  have hmem := hsub (subset_tsupport ψ hψx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hx.not_ge (hmem.trans (le_max_left B 0))

/-- Canonical $\mathbb{C}$-linear Paley--Wiener isomorphism
$\mathcal{F}_{\mathrm{u}} : \mathcal{D}(\mathbb{R}, \mathbb{C}) \simeq_{\mathbb{C}}
\mathcal{Z}(\mathbb{R})$. -/
noncomputable def unitaryFourierGelfandShilovEquiv :
    𝓓((⊤ : Opens ℝ), ℂ) ≃ₗ[ℂ] GelfandShilovZ where
  toFun ψ :=
    let h := exists_isSupportedInIcc_of_topTest ψ
    ⟨unitaryFourier ψ, h.choose, h.choose_spec.1,
      isGelfandShilovZOn_unitaryFourier h.choose_spec.1 ψ.contDiff h.choose_spec.2⟩
  map_add' ψ₁ ψ₂ := by
    ext ξ
    simp only [Submodule.coe_add, Pi.add_apply, unitaryFourier_def, ← mul_add]
    congr 1
    simp only [FunLike.coe_add, Pi.add_apply, mul_add]
    exact integral_add
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (ψ₁.hasCompactSupport.mul_left))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (ψ₂.hasCompactSupport.mul_left))
  map_smul' c ψ := by
    ext ξ
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, unitaryFourier_def,
      FunLike.coe_smul]
    have heq : (fun x : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (c * ψ x)) =
        fun x : ℝ ↦ c * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * ψ x) := by
      ext x; ring
    rw [heq, integral_const_mul]; simp only [RingHom.id_apply]; ring
  invFun φ :=
    let hB := φ.2.choose_spec.1
    let hz := φ.2.choose_spec.2
    ⟨unitaryFourierInv φ, contDiff_unitaryFourierInv hB hz,
      (isSupportedInIcc_unitaryFourierInv hB hz).hasCompactSupport, subset_univ _⟩
  left_inv ψ := by
    ext x
    obtain ⟨B, hB, hsupp⟩ := exists_isSupportedInIcc_of_topTest ψ
    exact congr_fun (unitaryFourierInv_unitaryFourier_of_isSupportedInIcc hB ψ.contDiff hsupp) x
  right_inv φ := by
    ext ξ
    exact congr_fun (unitaryFourier_unitaryFourierInv φ.2.choose_spec.1 φ.2.choose_spec.2) ξ

/-- Evaluating `unitaryFourierGelfandShilovEquiv ψ` at $\xi \in \mathbb{R}$ gives
`unitaryFourier ψ ξ`. -/
@[simp, grind =]
theorem unitaryFourierGelfandShilovEquiv_apply (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) (ξ : ℝ) :
    (unitaryFourierGelfandShilovEquiv ψ : ℝ → ℂ) ξ = unitaryFourier ψ ξ := rfl

/-- Evaluating `unitaryFourierGelfandShilovEquiv.symm φ` at $x \in \mathbb{R}$ gives
`unitaryFourierInv φ x`. -/
@[simp, grind =]
theorem unitaryFourierGelfandShilovEquiv_symm_apply (φ : GelfandShilovZ) (x : ℝ) :
    unitaryFourierGelfandShilovEquiv.symm φ x = unitaryFourierInv φ x := rfl

/-- `posBump12` bundled as a test function on all of $\mathbb{R}$ (`𝓓((⊤ : Opens ℝ), ℂ)`). -/
noncomputable def posBump12TopTest : 𝓓((⊤ : Opens ℝ), ℂ) :=
  ⟨posBump12, contDiff_posBump12, isSupportedOnIcc_posBump12.hasCompactSupport, subset_univ _⟩

/-- Evaluating `posBump12TopTest` at $x \in \mathbb{R}$ gives `posBump12 x`. -/
@[simp, grind =]
theorem posBump12TopTest_apply (x : ℝ) : posBump12TopTest x = posBump12 x := rfl

/-- Definitional unfolding of `posBump12TopTest`. -/
lemma posBump12TopTest_def :
    posBump12TopTest =
      ⟨posBump12, contDiff_posBump12, isSupportedOnIcc_posBump12.hasCompactSupport,
        subset_univ _⟩ := rfl

/-- Sequential convergence in `𝓓((⊤ : Opens ℝ), ℂ)`: uniform support in $[-B, B]$ ($B \ge 0$) and
uniform convergence of all derivatives to $0$. -/
def IsSeqTendstoCompactTest (u : ℕ → 𝓓((⊤ : Opens ℝ), ℂ))
    (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) : Prop :=
  ∃ B ≥ 0, (∀ k : ℕ, IsSupportedInIcc B (u k)) ∧ IsSupportedInIcc B ψ ∧
    ∀ n : ℕ, Tendsto (fun k ↦ derivSupSeminorm n ⇑(u k - ψ)) atTop (𝓝 0)

/-- Unfolding characterization of `IsSeqTendstoCompactTest`. -/
@[simp, grind =]
theorem isSeqTendstoCompactTest_iff {u : ℕ → 𝓓((⊤ : Opens ℝ), ℂ)}
    {ψ : 𝓓((⊤ : Opens ℝ), ℂ)} :
    IsSeqTendstoCompactTest u ψ ↔
      ∃ B ≥ 0, (∀ k : ℕ, IsSupportedInIcc B (u k)) ∧ IsSupportedInIcc B ψ ∧
        ∀ n : ℕ, Tendsto (fun k ↦ derivSupSeminorm n ⇑(u k - ψ)) atTop (𝓝 0) := Iff.rfl

/-- Every constant sequence in `𝓓((⊤ : Opens ℝ), ℂ)` converges to its value in
`IsSeqTendstoCompactTest`. -/
theorem isSeqTendstoCompactTest_const (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) :
    IsSeqTendstoCompactTest (fun _ ↦ ψ) ψ := by
  obtain ⟨B, hB, hsupp⟩ := exists_isSupportedInIcc_of_topTest ψ
  exact ⟨B, hB, fun _ ↦ hsupp, hsupp, fun _ ↦ by simp⟩

/-- The constant sequence at `posBump12TopTest` does not converge to `0` in
`IsSeqTendstoCompactTest`. -/
theorem not_isSeqTendstoCompactTest_const_posBump12TopTest_zero :
    ¬ IsSeqTendstoCompactTest (fun _ ↦ posBump12TopTest) 0 := by
  rintro ⟨_, _, _, _, hlim⟩
  have hpt : Tendsto (fun _ : ℕ ↦ ‖(posBump12TopTest - 0 : 𝓓((⊤ : Opens ℝ), ℂ)) (3 / 2)‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ by
      simpa using norm_iteratedDeriv_le_derivSupSeminorm
        (posBump12TopTest - 0).contDiff (posBump12TopTest - 0).hasCompactSupport 0 (3 / 2)) (hlim 0)
  simp only [sub_zero, posBump12TopTest_apply, posBump12_three_halves, norm_one] at hpt
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hpt)

/-- Sequential convergence in `GelfandShilovZ`: uniform entire extensions in
`IsGelfandShilovEntireOn B` ($B \ge 0$) whose weighted norms on $\mathbb{C}$ tend uniformly to
$0$ for every polynomial weight $N \in \mathbb{N}$. -/
def IsSeqTendstoGelfandShilovZ (φ : ℕ → GelfandShilovZ) (φ₀ : GelfandShilovZ) : Prop :=
  ∃ B ≥ 0, ∃ (F : ℕ → ℂ → ℂ) (F₀ : ℂ → ℂ),
    (∀ k : ℕ, IsGelfandShilovEntireOn B (F k) ∧ ∀ x : ℝ, F k x = (φ k : ℝ → ℂ) x) ∧
    (IsGelfandShilovEntireOn B F₀ ∧ ∀ x : ℝ, F₀ x = (φ₀ : ℝ → ℂ) x) ∧
    ∀ N : ℕ, ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ z : ℂ, ‖z‖ ^ N * ‖F k z - F₀ z‖ ≤ ε * Real.exp (B * |z.im|)

/-- Unfolding characterization of `IsSeqTendstoGelfandShilovZ`. -/
@[simp, grind =]
theorem isSeqTendstoGelfandShilovZ_iff {φ : ℕ → GelfandShilovZ} {φ₀ : GelfandShilovZ} :
    IsSeqTendstoGelfandShilovZ φ φ₀ ↔
      ∃ B ≥ 0, ∃ (F : ℕ → ℂ → ℂ) (F₀ : ℂ → ℂ),
        (∀ k : ℕ, IsGelfandShilovEntireOn B (F k) ∧ ∀ x : ℝ, F k x = (φ k : ℝ → ℂ) x) ∧
        (IsGelfandShilovEntireOn B F₀ ∧ ∀ x : ℝ, F₀ x = (φ₀ : ℝ → ℂ) x) ∧
        ∀ N : ℕ, ∀ ε > 0, ∀ᶠ k in atTop,
          ∀ z : ℂ, ‖z‖ ^ N * ‖F k z - F₀ z‖ ≤ ε * Real.exp (B * |z.im|) := Iff.rfl

/-- Every constant sequence in `GelfandShilovZ` converges to its value in
`IsSeqTendstoGelfandShilovZ`. -/
theorem isSeqTendstoGelfandShilovZ_const (φ₀ : GelfandShilovZ) :
    IsSeqTendstoGelfandShilovZ (fun _ ↦ φ₀) φ₀ := by
  obtain ⟨B, hB, F₀, hF₀, heq₀⟩ := φ₀.2
  refine ⟨B, hB, fun _ ↦ F₀, F₀, fun _ ↦ ⟨hF₀, heq₀⟩, ⟨hF₀, heq₀⟩,
    fun _ _ hε ↦ Eventually.of_forall fun _ z ↦ ?_⟩
  simp only [sub_self, norm_zero, mul_zero]
  exact mul_nonneg hε.le (Real.exp_nonneg _)

/-- Sequential continuity of `unitaryFourierGelfandShilovEquiv.symm`: convergence of
$\mathcal{F}_{\mathrm{u}} u_k \to \mathcal{F}_{\mathrm{u}} \psi$ in `IsSeqTendstoGelfandShilovZ`
implies $u_k \to \psi$ in `IsSeqTendstoCompactTest`. -/
lemma isSeqTendstoCompactTest_of_isSeqTendstoGelfandShilovZ
    {u : ℕ → 𝓓((⊤ : Opens ℝ), ℂ)} {ψ : 𝓓((⊤ : Opens ℝ), ℂ)}
    (h : IsSeqTendstoGelfandShilovZ (fun k ↦ unitaryFourierGelfandShilovEquiv (u k))
      (unitaryFourierGelfandShilovEquiv ψ)) :
    IsSeqTendstoCompactTest u ψ := by
  obtain ⟨B, hB, F, F₀, hFk, ⟨hF₀, heq₀⟩, hlim⟩ := h
  have hψ_supp : IsSupportedInIcc B ψ := by
    have hp := isSupportedInIcc_unitaryFourierInv hB
      ⟨F₀, hF₀, fun x ↦ (heq₀ x).trans (unitaryFourierGelfandShilovEquiv_apply ψ x)⟩
    have heq_ψ : ⇑ψ = unitaryFourierInv (unitaryFourier ψ) := by
      ext x
      exact (congr_fun (congr_arg DFunLike.coe
        (unitaryFourierGelfandShilovEquiv.symm_apply_apply ψ)) x).symm
    rwa [heq_ψ]
  have huk_supp : ∀ k : ℕ, IsSupportedInIcc B (u k) := fun k ↦ by
    have hp := isSupportedInIcc_unitaryFourierInv hB
      ⟨F k, (hFk k).1, fun x ↦ ((hFk k).2 x).trans
        (unitaryFourierGelfandShilovEquiv_apply (u k) x)⟩
    have heq_uk : ⇑(u k) = unitaryFourierInv (unitaryFourier (u k)) := by
      ext x
      exact (congr_fun (congr_arg DFunLike.coe
        (unitaryFourierGelfandShilovEquiv.symm_apply_apply (u k))) x).symm
    rwa [heq_uk]
  refine ⟨B, hB, huk_supp, hψ_supp, fun n ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let I_val : ℝ := ∫ ξ : ℝ, ((1 + |ξ|) ^ 2)⁻¹
  have hI_nn : 0 ≤ I_val := integral_nonneg fun _ ↦ by positivity
  let δ : ℝ := (ε / 2) / ((Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ (n + 3) * (I_val + 1))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [hlim 0 δ hδ_pos, hlim (n + 2) δ hδ_pos] with k hk0 hkn
  rw [dist_zero_right, Real.norm_of_nonneg (derivSupSeminorm_nonneg (u k - ψ).contDiff
    (u k - ψ).hasCompactSupport n)]
  let d : ℝ → ℂ := ⇑(u k - ψ)
  let d_pos : ℝ → ℂ := fun t ↦ d (t - (B + 1))
  have hd_smooth : ContDiff ℝ ∞ d_pos :=
    (u k - ψ).contDiff.comp (contDiff_id.sub contDiff_const)
  have hd_supp : IsSupportedOnIcc d_pos 1 (2 * B + 1) := fun t ht ↦ by
    dsimp only [d_pos, d]
    have hnot : |t - (B + 1)| > B := by
      by_contra hle; rw [not_lt, abs_le] at hle
      exact ht ⟨by linarith [hle.1], by linarith [hle.2]⟩
    simp [huk_supp k (t - (B + 1)) hnot, hψ_supp (t - (B + 1)) hnot]
  have hlap_d : ∀ ξ : ℝ, oneSidedLaplace d_pos ((ξ : ℂ) * Complex.I) =
      Complex.exp (-Complex.I * (ξ : ℂ) * ((B + 1 : ℝ) : ℂ)) *
        (Real.sqrt (2 * Real.pi) : ℂ) * (F k ξ - F₀ ξ) := fun ξ ↦ by
    rw [oneSidedLaplace_eq_integral_of_isSupportedOnIcc zero_lt_one hd_supp]
    have heq_int : (∫ t : ℝ, Complex.exp (-((ξ : ℂ) * Complex.I) * (t : ℂ)) * d_pos t) =
        Complex.exp (-Complex.I * (ξ : ℂ) * ((B + 1 : ℝ) : ℂ)) *
          ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * d x := by
      rw [← integral_const_mul, ← integral_add_right_eq_self
        (fun t : ℝ ↦ Complex.exp (-((ξ : ℂ) * Complex.I) * (t : ℂ)) * d_pos t) (B + 1)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [d_pos]
      rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    rw [heq_int]
    have huf : (F k ξ - F₀ ξ) = unitaryFourier d ξ := by
      rw [(hFk k).2 ξ, heq₀ ξ]
      have hm := congr_fun (congr_arg Subtype.val
        (map_sub unitaryFourierGelfandShilovEquiv (u k) ψ)) ξ
      exact hm.symm
    rw [huf, unitaryFourier_def]
    have hs_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    field_simp [hs_ne]
  have hseminorm_eq : derivSupSeminorm n d = derivSupSeminorm n d_pos :=
    (derivSupSeminorm_comp_sub_right n d (B + 1)).symm
  rw [hseminorm_eq,
    (bromwichInversion_zero_oneSidedLaplace zero_lt_one (by linarith) hd_smooth hd_supp).symm]
  have hle := derivSupSeminorm_bromwichInversion_zero_le
    (M := (2 : ℝ) ^ (n + 3) * Real.sqrt (2 * Real.pi) * δ) zero_lt_one (by linarith)
    (isOneSidedPaleyWienerOn_oneSidedLaplace zero_lt_one (by linarith) hd_smooth hd_supp) n
    fun ξ ↦ ?_
  · have hconst : (2 * Real.pi)⁻¹ * ((2 : ℝ) ^ (n + 3) * Real.sqrt (2 * Real.pi) * δ) *
        I_val = (Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ (n + 3) * δ * I_val := by
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt Real.two_pi_pos.le
      have hs_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
      field_simp [Real.two_pi_pos.ne', hs_pos.ne']
      nlinarith [hsq]
    rw [hconst] at hle
    calc derivSupSeminorm n (bromwichInversion 0 (oneSidedLaplace d_pos))
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ (n + 3) * δ * I_val := hle
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ (n + 3) * δ * (I_val + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by
        dsimp [δ]
        have hne : (Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ (n + 3) * (I_val + 1) ≠ 0 := by
          positivity
        field_simp [hne]
      _ < ε := half_lt_self hε
  · rw [hlap_d ξ, norm_mul, norm_mul, Complex.norm_exp]
    have hre0 : (-Complex.I * (ξ : ℂ) * ((B + 1 : ℝ) : ℂ)).re = 0 := by simp
    rw [hre0, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h0_xi := hk0 ξ; simp only [pow_zero, one_mul, Complex.ofReal_im, abs_zero,
      mul_zero, Real.exp_zero, mul_one] at h0_xi
    have hn_xi := hkn ξ; simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im,
      abs_zero, mul_zero, Real.exp_zero, mul_one] at hn_xi
    have hp_bound : (1 + |ξ|) ^ (n + 2) ≤ (2 : ℝ) ^ (n + 2) * (1 + |ξ| ^ (n + 2)) := by
      have h1 : 1 + |ξ| ≤ 2 * max 1 |ξ| := by linarith [le_max_left 1 |ξ|, le_max_right 1 |ξ|]
      calc (1 + |ξ|) ^ (n + 2)
        _ ≤ (2 * max 1 |ξ|) ^ (n + 2) := pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ (n + 2) * (max 1 |ξ|) ^ (n + 2) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (n + 2) * (1 + |ξ| ^ (n + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases (1 : ℝ) |ξ| with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm, one_pow]; exact le_add_of_nonneg_right (by positivity)
          · rw [hm]; exact le_add_of_nonneg_left zero_le_one
    calc (1 + |ξ|) ^ (n + 2) * (Real.sqrt (2 * Real.pi) * ‖F k ξ - F₀ ξ‖)
      _ ≤ (2 : ℝ) ^ (n + 2) * (1 + |ξ| ^ (n + 2)) *
            (Real.sqrt (2 * Real.pi) * ‖F k ξ - F₀ ξ‖) :=
        mul_le_mul_of_nonneg_right hp_bound (by positivity)
      _ = (2 : ℝ) ^ (n + 2) * Real.sqrt (2 * Real.pi) *
            (‖F k ξ - F₀ ξ‖ + |ξ| ^ (n + 2) * ‖F k ξ - F₀ ξ‖) := by ring
      _ ≤ (2 : ℝ) ^ (n + 2) * Real.sqrt (2 * Real.pi) * (δ + δ) :=
        mul_le_mul_of_nonneg_left (add_le_add h0_xi hn_xi) (by positivity)
      _ = (2 : ℝ) ^ (n + 3) * Real.sqrt (2 * Real.pi) * δ := by rw [pow_succ]; ring

/-- Sequential continuity of `unitaryFourierGelfandShilovEquiv`: convergence $u_k \to \psi$ in
`IsSeqTendstoCompactTest` implies $\mathcal{F}_{\mathrm{u}} u_k \to \mathcal{F}_{\mathrm{u}} \psi$
in `IsSeqTendstoGelfandShilovZ`. -/
lemma isSeqTendstoGelfandShilovZ_of_isSeqTendstoCompactTest
    {u : ℕ → 𝓓((⊤ : Opens ℝ), ℂ)} {ψ : 𝓓((⊤ : Opens ℝ), ℂ)}
    (hu : IsSeqTendstoCompactTest u ψ) :
    IsSeqTendstoGelfandShilovZ (fun k ↦ unitaryFourierGelfandShilovEquiv (u k))
      (unitaryFourierGelfandShilovEquiv ψ) := by
  obtain ⟨B, hB, huk_supp, hψ_supp, hlim⟩ := hu
  refine ⟨B, hB, fun k ↦ unitaryFourierEntire B (u k), unitaryFourierEntire B ψ,
    fun k ↦ ⟨isGelfandShilovEntireOn_unitaryFourierEntire hB (u k).contDiff (huk_supp k),
      unitaryFourierEntire_ofReal (huk_supp k)⟩,
    ⟨isGelfandShilovEntireOn_unitaryFourierEntire hB ψ.contDiff hψ_supp,
      unitaryFourierEntire_ofReal hψ_supp⟩,
    fun N ε hε ↦ ?_⟩
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.pi) ^ N * (2 * B + 1)
  have hlim_comb : Tendsto (fun k ↦ K *
      (derivSupSeminorm 0 ⇑(u k - ψ) + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ⇑(u k - ψ)))
      atTop (𝓝 0) := by
    simpa using ((hlim 0).add ((hlim N).const_mul ((2 * Real.pi)⁻¹ ^ N))).const_mul K
  filter_upwards [(tendsto_order.mp hlim_comb).2 ε hε] with k hk z
  have hdk_supp : IsSupportedInIcc B ⇑(u k - ψ) :=
    fun x hx ↦ by simp [huk_supp k x hx, hψ_supp x hx]
  have hsub_F : unitaryFourierEntire B (u k) z - unitaryFourierEntire B ψ z =
      unitaryFourierEntire B ⇑(u k - ψ) z := by
    rw [unitaryFourierEntire_def, unitaryFourierEntire_def, unitaryFourierEntire_def, ← mul_sub]
    congr 1
    rw [fourierLaplaceInterval_eq_integral (huk_supp k),
      fourierLaplaceInterval_eq_integral hψ_supp,
      fourierLaplaceInterval_eq_integral hdk_supp]
    have hphase_cont : Continuous (fourierLaplacePhase (z / (2 * Real.pi))) := by
      rw [fourierLaplacePhase_def]; fun_prop
    have hint1 : Integrable (fun x : ℝ ↦
        (u k : ℝ → ℂ) x * fourierLaplacePhase (z / (2 * Real.pi)) x) volume :=
      ((u k).continuous.mul hphase_cont).integrable_of_hasCompactSupport
        (u k).hasCompactSupport.mul_right
    have hint2 : Integrable (fun x : ℝ ↦
        (ψ : ℝ → ℂ) x * fourierLaplacePhase (z / (2 * Real.pi)) x) volume :=
      (ψ.continuous.mul hphase_cont).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [FunLike.coe_sub, Pi.sub_apply, sub_mul]
  rw [hsub_F]
  have h0_nn := derivSupSeminorm_nonneg (u k - ψ).contDiff (u k - ψ).hasCompactSupport 0
  have hN_nn := derivSupSeminorm_nonneg (u k - ψ).contDiff (u k - ψ).hasCompactSupport N
  calc ‖z‖ ^ N * ‖unitaryFourierEntire B ⇑(u k - ψ) z‖
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.pi) ^ N * (2 * B) *
          (derivSupSeminorm 0 ⇑(u k - ψ) +
            (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ⇑(u k - ψ)) *
          Real.exp (B * |z.im|) :=
      norm_pow_mul_unitaryFourierEntire_le hB (u k - ψ).contDiff hdk_supp N z
    _ ≤ K * (derivSupSeminorm 0 ⇑(u k - ψ) +
          (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N ⇑(u k - ψ)) *
          Real.exp (B * |z.im|) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (Real.exp_nonneg _)
      dsimp [K]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ε * Real.exp (B * |z.im|) :=
      mul_le_mul_of_nonneg_right hk.le (Real.exp_nonneg _)

/-- `unitaryFourierGelfandShilovEquiv` is a sequential homeomorphism between
`IsSeqTendstoCompactTest` and `IsSeqTendstoGelfandShilovZ`. -/
theorem isSeqTendstoGelfandShilovZ_unitaryFourierEquiv_iff
    {u : ℕ → 𝓓((⊤ : Opens ℝ), ℂ)} {ψ : 𝓓((⊤ : Opens ℝ), ℂ)} :
    IsSeqTendstoGelfandShilovZ (fun k ↦ unitaryFourierGelfandShilovEquiv (u k))
      (unitaryFourierGelfandShilovEquiv ψ) ↔ IsSeqTendstoCompactTest u ψ :=
  ⟨isSeqTendstoCompactTest_of_isSeqTendstoGelfandShilovZ,
   isSeqTendstoGelfandShilovZ_of_isSeqTendstoCompactTest⟩

/-- The constant sequence at `unitaryFourierGelfandShilovEquiv posBump12TopTest` does not converge
to `0` in `IsSeqTendstoGelfandShilovZ`. -/
theorem not_isSeqTendstoGelfandShilovZ_const_posBump12_zero :
    ¬ IsSeqTendstoGelfandShilovZ
      (fun _ ↦ unitaryFourierGelfandShilovEquiv posBump12TopTest) 0 := by
  intro h
  rw [← map_zero unitaryFourierGelfandShilovEquiv,
    isSeqTendstoGelfandShilovZ_unitaryFourierEquiv_iff] at h
  exact not_isSeqTendstoCompactTest_const_posBump12TopTest_zero h

/-- Strict inclusion $\mathcal{Z}(\mathbb{R}) \subsetneq \mathcal{S}(\mathbb{R}, \mathbb{C})$ and
$\mathcal{D}(\mathbb{R}, \mathbb{C}) \not\subseteq \mathcal{Z}(\mathbb{R})$: the nonzero bump
function `posBump12` belongs to both `𝓓((⊤ : Opens ℝ), ℂ)` and `𝓢(ℝ, ℂ)` (via
`TestFunction.toSchwartzMapCLM`), yet does not belong to `IsGelfandShilovZ`. -/
theorem not_isGelfandShilovZ_posBump12 : ¬ IsGelfandShilovZ posBump12 := by
  rintro ⟨B, _, F, hF, heq⟩
  have hpw : IsPaleyWienerEntire (B / (2 * Real.pi)) F := by
    simpa using (isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mp hF) 0
  have hzero_Ioo : ∀ x ∈ Ioo (2 : ℝ) 3, F x = 0 := fun x hx ↦ by
    rw [heq x]
    exact isSupportedOnIcc_posBump12 x fun hmem ↦ by linarith [hx.1, hmem.2]
  have hF0 : F = 0 := hpw.eq_zero_of_eqOn_Ioo (by norm_num : (2 : ℝ) < 3) hzero_Ioo
  have h32 : F ((3 / 2 : ℝ) : ℂ) = 1 := (heq (3 / 2)).trans posBump12_three_halves
  rw [hF0, Pi.zero_apply] at h32
  exact zero_ne_one h32

/-- Strict non-inclusion
$\mathcal{Z}(\mathbb{R}) \not\subseteq \mathcal{D}(\mathbb{R}, \mathbb{C})$:
`unitaryFourier posBump12` belongs to `IsGelfandShilovZ` (via `posBump12TopTest`) yet does not have
compact support. -/
theorem not_hasCompactSupport_unitaryFourier_posBump12 :
    ¬ HasCompactSupport (unitaryFourier posBump12) := by
  intro hcpt
  obtain ⟨M, hsub⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
    hcpt.isCompact.isBounded
  obtain ⟨F, hF, heq⟩ := isGelfandShilovZOn_two_unitaryFourier_posBump12
  have hpw : IsPaleyWienerEntire (2 / (2 * Real.pi)) F := by
    simpa using (isGelfandShilovEntireOn_iff_isRapidPaleyWiener.mp hF) 0
  let R : ℝ := max M 0 + 1
  have hzero_Ioo : ∀ x ∈ Ioo R (R + 1), F x = 0 := fun x hx ↦ by
    rw [heq x]
    by_contra hne
    have hmem := hsub (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hle : x ≤ max M 0 := (le_abs_self x).trans (hmem.trans (le_max_left M 0))
    linarith [hx.1]
  have hF0 : F = 0 := hpw.eq_zero_of_eqOn_Ioo (by linarith : R < R + 1) hzero_Ioo
  have h0 : F (0 : ℂ) = unitaryFourier posBump12 0 := by simpa using heq 0
  rw [hF0, Pi.zero_apply] at h0
  exact unitaryFourier_posBump12_zero_ne_zero h0.symm

end PaleyWiener

end UnitaryFourier
