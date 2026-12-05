module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.SLocalIdeles
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P2.SchwartzTensor
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Local and $S$-Local Tate Zeta Functionals and Tensor Factorization

Constructs the concrete local Tate zeta functionals $Z_w(\cdot, \chi_w \lvert\cdot\rvert_w^s)$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ (`realTateZetaCLM`) and $\mathcal{S}(\mathbb{C}, \mathbb{C})$
(`complexTateZetaCLM`), the Archimedean $S_\infty$-local Tate zeta functional on
$\mathcal{S}(\mathrm{mixedSpace}\;F, \mathbb{C})$ (`archTateZetaCLM`), the nonarchimedean local
Tate zeta functionals for arbitrary unitary characters (`nonarchTateZetaCharLinearMap` and
`nonarchPiTateZetaLinearMap`), and the combined $S$-local Tate zeta linear functional on
`SLocalSchwartz F S_f` (`sLocalTateZetaLinearMap`) in $\mathrm{Re}(s) > 0$.

Proves by Fubini's theorem and `eq_sLocalCompletedTensorFunctional_of_pureTensor` that
`archTateZetaCLM` coincides with the completed projective tensor product functional
`mixedCompletedTensorFunctional` of its real and complex local factors, and
`sLocalTateZetaLinearMap` coincides with `sLocalTensorFunctional` of its Archimedean and $S_f$-local
factors, together with the Gaussian evaluation
`realTateZetaCLM 1 _ hs realGaussianSchwartz = Gammaℝ s` and a concrete non-vanishing $S$-local
instantiation on $\mathbb{Q}$ at $S_f = \{2\}$.

## Main declarations

* `NumberField.IdelicZeta.realTateZetaCLM`, `NumberField.IdelicZeta.realGaussianSchwartz`,
  `NumberField.IdelicZeta.realTateZetaCLM_one_realGaussianSchwartz`: continuous real Tate zeta
  functional and Gaussian evaluation to $\Gamma_{\mathbb{R}}(s)$.
* `NumberField.IdelicZeta.complexTateZetaCLM`: continuous complex Tate zeta functional.
* `NumberField.IdelicZeta.archTateZetaCLM`,
  `NumberField.IdelicZeta.archTateZetaCLM_eq_mixedCompletedTensorFunctional`: Archimedean Tate
  zeta functional and completed tensor-product factorization.
* `NumberField.IdelicZeta.nonarchTateZetaCharLinearMap`,
  `NumberField.IdelicZeta.nonarchPiTateZetaLinearMap`,
  `NumberField.IdelicZeta.sLocalTateZetaLinearMap`,
  `NumberField.IdelicZeta.sLocalTateZetaLinearMap_eq_sLocalTensorFunctional`,
  `NumberField.IdelicZeta.ratPrimeTwoTateZetaLinearMap_eval`: $S$-local Tate zeta functional,
  full tensor-product factorization on `SLocalSchwartz F S_f`, and concrete evaluation on
  $\mathbb{Q}$.
-/

public section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti Topology ValuativeRel
open scoped BigOperators NNReal NumberField SchwartzMap TensorProduct

namespace NumberField.IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Real Local Tate Zeta Functional on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ -/

section RealTateZeta

private noncomputable def realUnitsMk0On : ↥(({0} : Set ℝ)ᶜ) → ℝˣ := fun x ↦ Units.mk0 x.1 x.2

private lemma continuous_realUnitsMk0On : Continuous realUnitsMk0On :=
  Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_subtype_val.inv₀ fun x ↦ x.2⟩

/-- Multiplicative integrand weight $\chi(x)\lvert x \rvert^{s - 1}$ ($0$ at $x = 0$) for the real
local Tate zeta integral. -/
noncomputable def realTateWeight (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) (x : ℝ) : ℂ :=
  if hx : x = 0 then 0 else
    ((twistRealChar χ s (Units.mk0 x hx) : ℂˣ) : ℂ) * ((|x| : ℝ) : ℂ)⁻¹

private lemma norm_realTateWeight {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ u : ℝˣ, ‖(χ u : ℂ)‖ = 1)
    (s : ℂ) {x : ℝ} (hx : x ≠ 0) : ‖realTateWeight χ s x‖ = |x| ^ (s.re - 1) := by
  rw [realTateWeight, dite_eq_right hx, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_abs, twistRealChar_apply, Units.val_mul, norm_mul, hχ _, one_mul,
    norm_coe_normCpowCharacter_apply]
  change |x| ^ s.re * |x|⁻¹ = |x| ^ (s.re - 1)
  exact (Real.rpow_sub_one (abs_pos.mpr hx).ne' s.re).symm

private lemma measurable_realTateWeight (χ : ℝˣ →ₜ* ℂˣ) (s : ℂ) :
    Measurable (realTateWeight χ s) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℝ) ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hfn : Set.domRestrict ({0} : Set ℝ)ᶜ (realTateWeight χ s) = fun x : ↥(({0} : Set ℝ)ᶜ) ↦
      ((twistRealChar χ s (realUnitsMk0On x) : ℂˣ) : ℂ) * ((|x.1| : ℝ) : ℂ)⁻¹ :=
    funext fun x ↦ by
      have hx : (x : ℝ) ≠ 0 := x.2
      dsimp only [Set.domRestrict, realTateWeight, realUnitsMk0On]
      rw [dite_eq_right hx]
  rw [hfn]
  have h1 : Continuous fun x : ↥(({0} : Set ℝ)ᶜ) ↦
      ((twistRealChar χ s (realUnitsMk0On x) : ℂˣ) : ℂ) :=
    Units.continuous_val.comp ((twistRealChar χ s).continuous.comp continuous_realUnitsMk0On)
  have h2 : Continuous fun x : ↥(({0} : Set ℝ)ᶜ) ↦ ((|x.1| : ℝ) : ℂ)⁻¹ :=
    Continuous.inv₀ (continuous_ofReal.comp (continuous_abs.comp continuous_subtype_val))
      fun x ↦ ofReal_ne_zero.mpr (abs_ne_zero.mpr x.2)
  exact h1.mul h2

private noncomputable def localRealMajorant (σ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else if |x| < 1 then |x| ^ (σ - 1) else |x| ^ (σ - 1 - (k : ℝ))

private lemma localRealMajorant_nonneg (σ : ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ localRealMajorant σ k x := by
  dsimp only [localRealMajorant]; split_ifs <;> positivity

private lemma localRealMajorant_neg (σ : ℝ) (k : ℕ) (x : ℝ) :
    localRealMajorant σ k (-x) = localRealMajorant σ k x := by
  simp [localRealMajorant, neg_eq_zero, abs_neg]

private lemma integrable_localRealMajorant {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : σ < k) :
    Integrable (localRealMajorant σ k) (volume : Measure ℝ) := by
  have hint_pos : IntegrableOn (localRealMajorant σ k) (Ioi 0) volume := by
    have h01 : IntegrableOn (localRealMajorant σ k) (Ioo 0 1) volume := by
      refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := σ - 1) zero_lt_one).mpr
        (by linarith)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      simp [localRealMajorant, hx.1.ne', abs_of_pos hx.1, hx.2]
    have h1inf : IntegrableOn (localRealMajorant σ k) (Ioi 1) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (a := σ - 1 - (k : ℝ))
        (by linarith) zero_lt_one).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx1
      have hlt : ¬ x < 1 := not_lt.mpr hx1.le
      simp [localRealMajorant, hx0.ne', abs_of_pos hx0, hlt]
    have h1 : IntegrableOn (localRealMajorant σ k) ({1} : Set ℝ) volume := by simp
    have huni : Ioi (0 : ℝ) = (Ioo 0 1 ∪ {1}) ∪ Ioi 1 := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]; constructor
      · intro hx; rcases lt_trichotomy x 1 with h | rfl | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h
      · rintro ((⟨hx, _⟩ | rfl) | h); exacts [hx, zero_lt_one, lt_trans zero_lt_one h]
    rw [huni]
    exact (h01.union h1).union h1inf
  have hint_neg : IntegrableOn (localRealMajorant σ k) (Iic 0) volume := by
    rw [← Measure.measurePreserving_neg (volume : Measure ℝ) |>.integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    have hpre : (Neg.neg ⁻¹' Iic (0 : ℝ)) = Ici 0 := by ext x; simp
    rw [hpre]
    have hcon : IntegrableOn (fun x ↦ localRealMajorant σ k (-x)) (Ioi 0) volume :=
      hint_pos.congr_fun (fun x _ ↦ (localRealMajorant_neg σ k x).symm) measurableSet_Ioi
    have h0 : IntegrableOn (fun x ↦ localRealMajorant σ k (-x)) ({0} : Set ℝ) volume := by simp
    rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq, eq_comm]]
    exact hcon.union h0
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext x; simp]
  exact hint_neg.union hint_pos

private lemma one_add_abs_neg_cpow_mul_norm_realTateWeight_le
    {χ : ℝˣ →ₜ* ℂˣ} (hχ : ∀ u : ℝˣ, ‖(χ u : ℂ)‖ = 1) (s : ℂ) (k : ℕ) (x : ℝ) :
    (1 + |x|) ^ (-(k : ℝ)) * ‖realTateWeight χ s x‖ ≤ localRealMajorant s.re k x := by
  by_cases hx : x = 0
  · subst hx; simp [realTateWeight, localRealMajorant]
  · rw [norm_realTateWeight hχ s hx]
    dsimp only [localRealMajorant]; rw [ite_eq_right hx]
    split_ifs with h1
    · have hle : (1 + |x|) ^ (-(k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by simp)
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (one_mul _)
    · have hge1 : 1 ≤ |x| := le_of_not_gt h1
      have hle : (1 + |x|) ^ (-(k : ℝ)) ≤ |x| ^ (-(k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp)
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
        (by rw [← Real.rpow_add (by linarith), neg_add_eq_sub])

/-- Integrability of `x ↦ f x * realTateWeight χ s x` on `ℝ` for every Schwartz function `f`,
unitary character `χ`, and `0 < s.re`. -/
theorem integrable_schwartz_mul_realTateWeight {χ : ℝˣ →ₜ* ℂˣ}
    (hχ : ∀ u : ℝˣ, ‖(χ u : ℂ)‖ = 1) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ f x * realTateWeight χ s x) (volume : Measure ℝ) := by
  set k : ℕ := Nat.ceil (s.re + 1)
  have hk : s.re < k := by
    have : s.re + 1 ≤ k := Nat.le_ceil _
    linarith
  set M : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  have hmaj : Integrable (fun x : ℝ ↦ M * localRealMajorant s.re k x) volume :=
    (integrable_localRealMajorant hs hk).const_mul M
  refine hmaj.mono' ((f.continuous.aestronglyMeasurable).mul
    (measurable_realTateWeight χ s).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  have hsn := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsn
  have h1 : (0 : ℝ) < 1 + |x| := by positivity
  have hfn : ‖f x‖ ≤ M * (1 + |x|) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos h1 k)]
    simpa [M, mul_comm] using hsn
  calc ‖f x * realTateWeight χ s x‖ = ‖f x‖ * ‖realTateWeight χ s x‖ := norm_mul _ _
    _ ≤ (M * (1 + |x|) ^ (-(k : ℝ))) * ‖realTateWeight χ s x‖ :=
        mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
    _ = M * ((1 + |x|) ^ (-(k : ℝ)) * ‖realTateWeight χ s x‖) := mul_assoc _ _ _
    _ ≤ M * localRealMajorant s.re k x :=
        mul_le_mul_of_nonneg_left (one_add_abs_neg_cpow_mul_norm_realTateWeight_le hχ s k x)
          (by positivity)

/-- **Real local Tate zeta continuous linear functional** on $\mathcal{S}(\mathbb{R}, \mathbb{C})$
for unitary $\chi : \mathbb{R}^\times \to \mathbb{C}^\times$ and $\mathrm{Re}(s) > 0$:
$Z_{\mathbb{R}}(f, \chi\lvert\cdot\rvert^s) = \int_{\mathbb{R}^\times} f(x)\chi(x)\lvert x\rvert^s\,
\frac{dx}{\lvert x\rvert}$. -/
noncomputable def realTateZetaCLM (χ : ℝˣ →ₜ* ℂˣ) (hχ : ∀ u : ℝˣ, ‖(χ u : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := by
  set k : ℕ := Nat.ceil (s.re + 1)
  have hk : s.re < k := by have : s.re + 1 ≤ k := Nat.le_ceil _; linarith
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ x : ℝ, f x * realTateWeight χ s x
      map_add' := fun f g ↦ by
        simp only [_root_.add_apply, add_mul]
        exact integral_add (integrable_schwartz_mul_realTateWeight hχ hs f)
          (integrable_schwartz_mul_realTateWeight hχ hs g)
      map_smul' := fun c f ↦ by
        simp only [_root_.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  refine ContinuousLinearMap.mk L <| WithSeminorms.continuous_of_isBounded
    (schwartz_withSeminorms ℂ ℝ ℂ) (norm_withSeminorms ℂ ℂ) L fun _ ↦ ?_
  set I0 : ℝ := ∫ x : ℝ, localRealMajorant s.re k x
  have hI0 : 0 ≤ I0 := integral_nonneg (localRealMajorant_nonneg s.re k)
  refine ⟨Finset.Iic (k, 0), ⟨2 ^ k * I0, by positivity⟩, Seminorm.le_def.2 fun f ↦ ?_⟩
  set S : ℝ := (Finset.Iic (k, 0)).sup (fun m ↦ schwartzSeminormFamily ℂ ℝ ℂ m) f
  have hS : 0 ≤ S := apply_nonneg _ f
  have hle (x : ℝ) : ‖f x * realTateWeight χ s x‖ ≤ 2 ^ k * S * localRealMajorant s.re k x := by
    have hsn := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl f x
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsn
    have hseq : (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) =
        fun m ↦ schwartzSeminormFamily ℂ ℝ ℂ m :=
      funext fun m ↦
        (SchwartzMap.schwartzSeminormFamily_apply (𝕜 := ℂ) (E := ℝ) (F := ℂ) m.1 m.2).symm
    rw [hseq] at hsn
    have h1 : (0 : ℝ) < 1 + |x| := by positivity
    have hfn : ‖f x‖ ≤ 2 ^ k * S * (1 + |x|) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg h1.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos h1 k)]
      calc ‖f x‖ * (1 + |x|) ^ k = (1 + |x|) ^ k * ‖f x‖ := mul_comm _ _
        _ ≤ 2 ^ k * S := hsn
    calc ‖f x * realTateWeight χ s x‖ = ‖f x‖ * ‖realTateWeight χ s x‖ := norm_mul _ _
      _ ≤ 2 ^ k * S * ((1 + |x|) ^ (-(k : ℝ)) * ‖realTateWeight χ s x‖) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
      _ ≤ 2 ^ k * S * localRealMajorant s.re k x :=
          mul_le_mul_of_nonneg_left (one_add_abs_neg_cpow_mul_norm_realTateWeight_le hχ s k x)
            (by positivity)
  calc ‖L f‖ ≤ ∫ x : ℝ, ‖f x * realTateWeight χ s x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, 2 ^ k * S * localRealMajorant s.re k x :=
        integral_mono (integrable_schwartz_mul_realTateWeight hχ hs f).norm
          ((integrable_localRealMajorant hs hk).const_mul _) hle
    _ = 2 ^ k * I0 * S := by rw [integral_const_mul]; simp only [I0]; ring

/-- Evaluation formula for `realTateZetaCLM`. -/
theorem realTateZetaCLM_apply (χ : ℝˣ →ₜ* ℂˣ) (hχ : ∀ u : ℝˣ, ‖(χ u : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℝ, ℂ)) :
    realTateZetaCLM χ hχ hs f = ∫ x : ℝ, f x * realTateWeight χ s x := by rfl

/-- The normalized real Gaussian $x \mapsto e^{-\pi x^2}$ in
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def realGaussianSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

@[simp]
theorem realGaussianSchwartz_apply (x : ℝ) :
    realGaussianSchwartz x = (Real.exp (-Real.pi * x ^ 2) : ℂ) := by
  simp only [realGaussianSchwartz, SchwartzMap.gaussian_apply, Real.norm_eq_abs, sq_abs,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]

/-- **Real Gaussian Tate integral**: evaluating `realTateZetaCLM 1` on $e^{-\pi x^2}$ yields
$\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$ for every $\mathrm{Re}(s) > 0$. -/
theorem realTateZetaCLM_one_realGaussianSchwartz {s : ℂ} (hs : 0 < s.re) :
    realTateZetaCLM (1 : ℝˣ →ₜ* ℂˣ) (fun _ ↦ by simp) hs realGaussianSchwartz = Gammaℝ s := by
  rw [realTateZetaCLM_apply]
  let g : ℝ → ℂ := fun x ↦ (Real.exp (-Real.pi * x ^ 2) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1)
  have hae : (fun x : ℝ ↦ realGaussianSchwartz x * realTateWeight 1 s x) =ᵐ[volume] g := by
    have h0 : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 :=
      ae_iff.mpr (by simp)
    filter_upwards [h0] with x hx
    rw [realGaussianSchwartz_apply, realTateWeight, dite_eq_right hx]
    simp only [g, twistRealChar_apply, ContinuousMonoidHom.coe_one, Pi.one_apply, one_mul,
      coe_normCpowCharacter_apply, Real.norm_eq_abs, Units.val_mk0]
    have hpos : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)
    rw [sub_eq_add_neg, cpow_add _ _ hpos, cpow_neg_one]
  have hint : Integrable g (volume : Measure ℝ) :=
    (integrable_schwartz_mul_realTateWeight (χ := 1) (fun _ ↦ by simp) hs
      realGaussianSchwartz).congr hae
  rw [integral_congr_ae hae]
  have heven : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
    rw [show Iic (0 : ℝ) = Iic (-(0 : ℝ)) by simp, ← integral_comp_neg_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [g]
  have hsplit : ∫ x : ℝ, g x = (2 : ℂ) * ∫ x in Ioi (0 : ℝ), g x := by
    rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint, compl_Ioi, heven,
      add_comm, two_mul]
  rw [hsplit]
  have hpos_eq : ∫ x in Ioi (0 : ℝ), g x =
      ∫ x in Ioi (0 : ℝ), ((x : ℂ) ^ (s - 1)) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simp [g, abs_of_pos hx, Complex.ofReal_exp]; ring
  rw [hpos_eq, ← integral_const_mul]
  let h : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (s / 2 - 1) * Complex.exp (-(Real.pi : ℂ) * (u : ℂ))
  have hrpow : ∫ x in Ioi (0 : ℝ), (2 : ℂ) * ((x : ℂ) ^ (s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) = ∫ y in Ioi (0 : ℝ), h y := by
    convert integral_comp_rpow_Ioi_of_pos (g := h) zero_lt_two using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [h]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      show (2 * x) • (((x ^ 2 : ℝ) : ℂ) ^ (s / 2 - 1) *
        Complex.exp (-(Real.pi : ℂ) * ((x ^ 2 : ℝ) : ℂ))) =
        ((2 : ℂ) * (x : ℂ)) * (((x : ℂ) ^ (2 : ℂ)) ^ (s / 2 - 1) *
          Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) by
        simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
          Complex.cpow_two]]
    have hpow : (x : ℂ) * ((x : ℂ) ^ (2 : ℂ)) ^ (s / 2 - 1) = (x : ℂ) ^ (s - 1) := by
      have hxpos : (0 : ℝ) < x := hx
      have him : -Real.pi < (Complex.log (x : ℂ) * (2 : ℂ)).im ∧
          (Complex.log (x : ℂ) * (2 : ℂ)).im ≤ Real.pi := by
        rw [← Complex.ofReal_log hxpos.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          Complex.ofReal_im]
        exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      rw [← Complex.cpow_mul (x := (x : ℂ)) (y := (2 : ℂ)) (z := s / 2 - 1) him.1 him.2]
      conv_lhs => lhs; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hxpos.ne')]
      congr 1; ring
    rw [← hpow]; ring
  rw [hrpow]
  have hs2 : 0 < (s / 2).re := by simp [hs]
  have hpi := integral_cpow_mul_exp_neg_mul_Ioi hs2 Real.pi_pos
  rw [Gammaℝ_def]
  convert hpi using 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [h]
  · rw [one_div, inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne),
      ← cpow_neg, neg_div]

end RealTateZeta

/-! ### Part 2: Complex Local Tate Zeta Functional on $\mathcal{S}(\mathbb{C}, \mathbb{C})$ -/

section ComplexTateZeta

private noncomputable def complexUnitsMk0On : ↥(({0} : Set ℂ)ᶜ) → ℂˣ := fun z ↦ Units.mk0 z.1 z.2

private lemma continuous_complexUnitsMk0On : Continuous complexUnitsMk0On :=
  Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_subtype_val.inv₀ fun z ↦ z.2⟩

/-- Multiplicative integrand weight $\chi(z)\lVert z \rVert^{2s - 2}$ ($0$ at $z = 0$) for the
complex local Tate zeta integral. -/
noncomputable def complexTateWeight (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0 else
    ((twistComplexChar χ s (Units.mk0 z hz) : ℂˣ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹

private lemma norm_complexTateWeight {χ : ℂˣ →ₜ* ℂˣ} (hχ : ∀ u : ℂˣ, ‖(χ u : ℂ)‖ = 1)
    (s : ℂ) {z : ℂ} (hz : z ≠ 0) : ‖complexTateWeight χ s z‖ = ‖z‖ ^ (2 * s.re - 2) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [complexTateWeight, dite_eq_right hz, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), twistComplexChar_apply, Units.val_mul, norm_mul,
    hχ _, one_mul, coe_normCpowCharacter_apply, Units.val_mk0,
    norm_cpow_eq_rpow_re_of_pos hpos, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  rw [← Real.rpow_natCast ‖z‖ 2, Nat.cast_ofNat, ← Real.rpow_neg hpos.le,
    ← Real.rpow_add hpos, ← sub_eq_add_neg]

private lemma measurable_complexTateWeight (χ : ℂˣ →ₜ* ℂˣ) (s : ℂ) :
    Measurable (complexTateWeight χ s) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℂ) ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hfn : Set.domRestrict ({0} : Set ℂ)ᶜ (complexTateWeight χ s) = fun z : ↥(({0} : Set ℂ)ᶜ) ↦
      ((twistComplexChar χ s (complexUnitsMk0On z) : ℂˣ) : ℂ) * ((‖z.1‖ ^ 2 : ℝ) : ℂ)⁻¹ :=
    funext fun z ↦ by
      have hz : (z : ℂ) ≠ 0 := z.2
      dsimp only [Set.domRestrict, complexTateWeight, complexUnitsMk0On]
      rw [dite_eq_right hz]
  rw [hfn]
  have h1 : Continuous fun z : ↥(({0} : Set ℂ)ᶜ) ↦
      ((twistComplexChar χ s (complexUnitsMk0On z) : ℂˣ) : ℂ) :=
    Units.continuous_val.comp ((twistComplexChar χ s).continuous.comp continuous_complexUnitsMk0On)
  have h2 : Continuous fun z : ↥(({0} : Set ℂ)ᶜ) ↦ ((‖z.1‖ ^ 2 : ℝ) : ℂ)⁻¹ :=
    Continuous.inv₀ (continuous_ofReal.comp ((continuous_norm.comp continuous_subtype_val).pow 2))
      fun z ↦ ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr z.2))
  exact h1.mul h2

private noncomputable def localCplxMajorant (σ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else if ‖z‖ < 1 then ‖z‖ ^ (2 * σ - 2) else ‖z‖ ^ (2 * σ - 2 - (k : ℝ))

private lemma localCplxMajorant_nonneg (σ : ℝ) (k : ℕ) (z : ℂ) :
    0 ≤ localCplxMajorant σ k z := by
  dsimp only [localCplxMajorant]; split_ifs <;> positivity

private lemma measurable_localCplxMajorant (σ : ℝ) (k : ℕ) :
    Measurable (localCplxMajorant σ k) := by
  have hnorm : Measurable fun z : ℂ ↦ ‖z‖ := continuous_norm.measurable
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (hnorm measurableSet_Iio) (hnorm.pow_const _) (hnorm.pow_const _))

private lemma integrable_localCplxMajorant {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 2 * σ < k) :
    Integrable (localCplxMajorant σ k) (volume : Measure ℂ) := by
  let h : ℝ → ℝ := fun r ↦
    if r ≤ 0 then 0 else if r < 1 then r ^ (2 * σ - 1) else r ^ (2 * σ - 1 - (k : ℝ))
  have hh_nn (r : ℝ) : 0 ≤ h r := by
    dsimp only [h]
    by_cases hr0 : r ≤ 0
    · simp [hr0]
    · have : 0 < r := lt_of_not_ge hr0
      split_ifs <;> positivity
  have hh_int : IntegrableOn h (Ioi 0) volume := by
    have h01 : IntegrableOn h (Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * σ - 1) zero_lt_one).mpr
        (by linarith)).congr_fun
        (fun r hr ↦ by simp [h, not_le.mpr hr.1, hr.2]) measurableSet_Ioo
    have h1inf : IntegrableOn h (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := 2 * σ - 1 - (k : ℝ)) (by linarith) zero_lt_one).congr_fun
        (fun r hr ↦ by
          have hr0 : 0 < r := lt_trans zero_lt_one hr
          simp [h, not_le.mpr hr0, not_lt.mpr (le_of_lt hr)]) measurableSet_Ioi
    have h1 : IntegrableOn h ({1} : Set ℝ) volume := by simp
    have huni : Ioi (0 : ℝ) = (Ioo 0 1 ∪ {1}) ∪ Ioi 1 := by
      ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]; constructor
      · intro hr; rcases lt_trichotomy r 1 with h1 | rfl | h1
        · exact Or.inl (Or.inl ⟨hr, h1⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h1
      · rintro ((⟨hr, _⟩ | rfl) | h1); exacts [hr, zero_lt_one, lt_trans zero_lt_one h1]
    rw [huni]
    exact (h01.union h1).union h1inf
  have hmeas := measurable_localCplxMajorant σ k
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (localCplxMajorant_nonneg σ k)),
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpolar_eq : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal (localCplxMajorant σ k (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (h p.1) * (1 : ENNReal) := by
    rw [polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    have hzp : Complex.polarCoord.symm p ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hr.ne')
    have hnz : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    rw [smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hr.le]
    congr 1
    dsimp only [localCplxMajorant, h]
    rw [ite_eq_right hzp, ite_eq_right (not_le.mpr hr), hnz]
    split_ifs with hlt
    · conv_lhs => lhs; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr]; congr 1; ring
    · conv_lhs => lhs; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr]; congr 1; ring
  rw [hpolar_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hh_meas : Measurable h := Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio (measurable_id.pow_const _) (measurable_id.pow_const _))
  rw [lintegral_prod_mul (f := fun r ↦ ENNReal.ofReal (h r)) (g := fun _ ↦ (1 : ENNReal))
    hh_meas.ennreal_ofReal.aemeasurable aemeasurable_const]
  refine ENNReal.mul_lt_top ?_ ?_
  · rw [← hasFiniteIntegral_iff_ofReal (.of_forall fun r ↦ hh_nn r)]
    exact hh_int.hasFiniteIntegral
  · simp [Real.volume_Ioo]

private lemma one_add_norm_neg_cpow_mul_norm_complexTateWeight_le
    {χ : ℂˣ →ₜ* ℂˣ} (hχ : ∀ u : ℂˣ, ‖(χ u : ℂ)‖ = 1) (s : ℂ) (k : ℕ) (z : ℂ) :
    (1 + ‖z‖) ^ (-(k : ℝ)) * ‖complexTateWeight χ s z‖ ≤ localCplxMajorant s.re k z := by
  by_cases hz : z = 0
  · subst hz; simp [complexTateWeight, localCplxMajorant]
  · rw [norm_complexTateWeight hχ s hz]
    dsimp only [localCplxMajorant]; rw [ite_eq_right hz]
    split_ifs with h1
    · have hle : (1 + ‖z‖) ^ (-(k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by simp)
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (one_mul _)
    · have hge1 : 1 ≤ ‖z‖ := le_of_not_gt h1
      have hle : (1 + ‖z‖) ^ (-(k : ℝ)) ≤ ‖z‖ ^ (-(k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp)
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
        (by rw [← Real.rpow_add (by linarith), neg_add_eq_sub])

/-- Integrability of `z ↦ f z * complexTateWeight χ s z` on `ℂ` for every Schwartz function `f`,
unitary character `χ`, and `0 < s.re`. -/
theorem integrable_schwartz_mul_complexTateWeight {χ : ℂˣ →ₜ* ℂˣ}
    (hχ : ∀ u : ℂˣ, ‖(χ u : ℂ)‖ = 1) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun z : ℂ ↦ f z * complexTateWeight χ s z) (volume : Measure ℂ) := by
  set k : ℕ := Nat.ceil (2 * s.re + 1)
  have hk : 2 * s.re < k := by have : 2 * s.re + 1 ≤ k := Nat.le_ceil _; linarith
  set M : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  have hmaj : Integrable (fun z : ℂ ↦ M * localCplxMajorant s.re k z) volume :=
    (integrable_localCplxMajorant hs hk).const_mul M
  refine hmaj.mono' ((f.continuous.aestronglyMeasurable).mul
    (measurable_complexTateWeight χ s).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  have hsn := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl f z
  simp only [norm_iteratedFDeriv_zero] at hsn
  have h1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have hfn : ‖f z‖ ≤ M * (1 + ‖z‖) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos h1 k)]
    simpa [M, mul_comm] using hsn
  calc ‖f z * complexTateWeight χ s z‖ = ‖f z‖ * ‖complexTateWeight χ s z‖ := norm_mul _ _
    _ ≤ (M * (1 + ‖z‖) ^ (-(k : ℝ))) * ‖complexTateWeight χ s z‖ :=
        mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
    _ = M * ((1 + ‖z‖) ^ (-(k : ℝ)) * ‖complexTateWeight χ s z‖) := mul_assoc _ _ _
    _ ≤ M * localCplxMajorant s.re k z :=
        mul_le_mul_of_nonneg_left (one_add_norm_neg_cpow_mul_norm_complexTateWeight_le hχ s k z)
          (by positivity)

/-- **Complex local Tate zeta continuous linear functional** on
$\mathcal{S}(\mathbb{C}, \mathbb{C})$ for unitary $\chi : \mathbb{C}^\times \to \mathbb{C}^\times$
and $\mathrm{Re}(s) > 0$, using the self-dual measure $2\,dx\,dy$:
$Z_{\mathbb{C}}(f, \chi\lvert\cdot\rvert_{\mathbb{C}}^s) =
2 \int_{\mathbb{C}^\times} f(z)\chi(z)\lVert z\rVert^{2s-2}\,d\mathrm{vol}_{\mathbb{C}}(z)$. -/
noncomputable def complexTateZetaCLM (χ : ℂˣ →ₜ* ℂˣ) (hχ : ∀ u : ℂˣ, ‖(χ u : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ := by
  set k : ℕ := Nat.ceil (2 * s.re + 1)
  have hk : 2 * s.re < k := by have : 2 * s.re + 1 ≤ k := Nat.le_ceil _; linarith
  let L : 𝓢(ℂ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (2 : ℂ) * ∫ z : ℂ, f z * complexTateWeight χ s z
      map_add' := fun f g ↦ by
        simp only [_root_.add_apply, add_mul]
        rw [integral_add (integrable_schwartz_mul_complexTateWeight hχ hs f)
          (integrable_schwartz_mul_complexTateWeight hχ hs g), mul_add]
      map_smul' := fun c f ↦ by
        simp only [_root_.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        rw [integral_const_mul c]; ring }
  refine ContinuousLinearMap.mk L <| WithSeminorms.continuous_of_isBounded
    (schwartz_withSeminorms ℂ ℂ ℂ) (norm_withSeminorms ℂ ℂ) L fun _ ↦ ?_
  set I0 : ℝ := ∫ z : ℂ, localCplxMajorant s.re k z
  have hI0 : 0 ≤ I0 := integral_nonneg (localCplxMajorant_nonneg s.re k)
  refine ⟨Finset.Iic (k, 0), ⟨2 * 2 ^ k * I0, by positivity⟩, Seminorm.le_def.2 fun f ↦ ?_⟩
  set S : ℝ := (Finset.Iic (k, 0)).sup (fun m ↦ schwartzSeminormFamily ℂ ℂ ℂ m) f
  have hS : 0 ≤ S := apply_nonneg _ f
  have hle (z : ℂ) : ‖f z * complexTateWeight χ s z‖ ≤ 2 ^ k * S * localCplxMajorant s.re k z := by
    have hsn := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl f z
    simp only [norm_iteratedFDeriv_zero] at hsn
    have hseq : (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) =
        fun m ↦ schwartzSeminormFamily ℂ ℂ ℂ m :=
      funext fun m ↦
        (SchwartzMap.schwartzSeminormFamily_apply (𝕜 := ℂ) (E := ℂ) (F := ℂ) m.1 m.2).symm
    rw [hseq] at hsn
    have h1 : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hfn : ‖f z‖ ≤ 2 ^ k * S * (1 + ‖z‖) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg h1.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos h1 k)]
      calc ‖f z‖ * (1 + ‖z‖) ^ k = (1 + ‖z‖) ^ k * ‖f z‖ := mul_comm _ _
        _ ≤ 2 ^ k * S := hsn
    calc ‖f z * complexTateWeight χ s z‖ = ‖f z‖ * ‖complexTateWeight χ s z‖ := norm_mul _ _
      _ ≤ 2 ^ k * S * ((1 + ‖z‖) ^ (-(k : ℝ)) * ‖complexTateWeight χ s z‖) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
      _ ≤ 2 ^ k * S * localCplxMajorant s.re k z :=
          mul_le_mul_of_nonneg_left
            (one_add_norm_neg_cpow_mul_norm_complexTateWeight_le hχ s k z) (by positivity)
  have hint_le : ‖∫ z : ℂ, f z * complexTateWeight χ s z‖ ≤ 2 ^ k * I0 * S := by
    calc ‖∫ z : ℂ, f z * complexTateWeight χ s z‖
        ≤ ∫ z : ℂ, ‖f z * complexTateWeight χ s z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℂ, 2 ^ k * S * localCplxMajorant s.re k z :=
          integral_mono (integrable_schwartz_mul_complexTateWeight hχ hs f).norm
            ((integrable_localCplxMajorant hs hk).const_mul _) hle
      _ = 2 ^ k * I0 * S := by rw [integral_const_mul]; simp only [I0]; ring
  calc ‖L f‖ = 2 * ‖∫ z : ℂ, f z * complexTateWeight χ s z‖ := by
        change ‖(2 : ℂ) * _‖ = _; rw [norm_mul, Complex.norm_ofNat]
    _ ≤ 2 * (2 ^ k * I0 * S) := mul_le_mul_of_nonneg_left hint_le zero_le_two
    _ = (2 * 2 ^ k * I0) * S := by ring

/-- Evaluation formula for `complexTateZetaCLM`. -/
theorem complexTateZetaCLM_apply (χ : ℂˣ →ₜ* ℂˣ) (hχ : ∀ u : ℂˣ, ‖(χ u : ℂ)‖ = 1)
    {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    complexTateZetaCLM χ hχ hs f = (2 : ℂ) * ∫ z : ℂ, f z * complexTateWeight χ s z := by rfl

end ComplexTateZeta

/-! ### Part 3: Archimedean $S_\infty$ Tate Zeta Functional & Completed Tensor Factorization -/

section ArchTateZeta

private noncomputable def archMajorant (F : Type*) [Field F] [NumberField F]
    (σ : ℝ) (k : ℕ) (x : mixedSpace F) : ℝ :=
  (∏ w : {w : InfinitePlace F // w.IsReal}, localRealMajorant σ k (x.1 w)) *
    ∏ w : {w : InfinitePlace F // w.IsComplex}, (2 * localCplxMajorant σ k (x.2 w))

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-- Product multiplicative weight on `mixedSpace F` for the Archimedean $S_\infty$ Tate zeta
integral. -/
noncomputable def archTateWeight (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) (x : mixedSpace F) : ℂ :=
  (∏ w : {w : InfinitePlace F // w.IsReal},
      realTateWeight (sLocalRealComp χ w) s (x.1 w)) *
    ∏ w : {w : InfinitePlace F // w.IsComplex},
      (2 : ℂ) * complexTateWeight (sLocalComplexComp χ w) s (x.2 w)

private lemma measurable_archTateWeight (χ : SLocalIdeles F S_f →ₜ* ℂˣ) (s : ℂ) :
    Measurable (archTateWeight χ s) := by
  have hm1 : Measurable fun x : mixedSpace F ↦
      ∏ w : {w : InfinitePlace F // w.IsReal}, realTateWeight (sLocalRealComp χ w) s (x.1 w) :=
    Finset.measurable_prod _ fun w _ ↦
      (measurable_realTateWeight _ _).comp ((measurable_pi_apply w).comp measurable_fst)
  have hm2 : Measurable fun x : mixedSpace F ↦
      ∏ w : {w : InfinitePlace F // w.IsComplex},
        (2 : ℂ) * complexTateWeight (sLocalComplexComp χ w) s (x.2 w) :=
    Finset.measurable_prod _ fun w _ ↦ measurable_const.mul
      ((measurable_complexTateWeight _ _).comp ((measurable_pi_apply w).comp measurable_snd))
  exact hm1.mul hm2

private lemma archMajorant_nonneg (σ : ℝ) (k : ℕ) (x : mixedSpace F) :
    0 ≤ archMajorant F σ k x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ localRealMajorant_nonneg _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg zero_le_two (localCplxMajorant_nonneg _ _ _))

private lemma integrable_archMajorant {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 2 * σ < k) :
    Integrable (archMajorant F σ k) (volume : Measure (mixedSpace F)) := by
  have hk_real : σ < k := by linarith
  have hr : Integrable (fun y : {w : InfinitePlace F // w.IsReal} → ℝ ↦
      ∏ w, localRealMajorant σ k (y w)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ x ↦ localRealMajorant σ k x)
      (μ := fun _ ↦ (volume : Measure ℝ)) fun _ ↦ integrable_localRealMajorant hσ hk_real
  have hc : Integrable (fun y : {w : InfinitePlace F // w.IsComplex} → ℂ ↦
      ∏ w, (2 * localCplxMajorant σ k (y w))) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ z ↦ 2 * localCplxMajorant σ k z)
      (μ := fun _ ↦ (volume : Measure ℂ)) fun _ ↦ (integrable_localCplxMajorant hσ hk).const_mul 2
  rw [Measure.volume_eq_prod]
  exact hr.mul_prod hc

private lemma prod_one_add_norm_le_one_add_norm_pow (k : ℕ) (x : mixedSpace F) :
    ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (k : ℝ)) *
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (k : ℝ)) ≤
      (1 + ‖x‖) ^ (Fintype.card (InfinitePlace F) * k) := by
  have hr_le (w : {w : InfinitePlace F // w.IsReal}) : 1 + |x.1 w| ≤ 1 + ‖x‖ := by
    have := (norm_le_pi_norm x.1 w).trans (norm_fst_le x)
    simpa [Real.norm_eq_abs] using this
  have hc_le (w : {w : InfinitePlace F // w.IsComplex}) : 1 + ‖x.2 w‖ ≤ 1 + ‖x‖ :=
    add_le_add_right ((norm_le_pi_norm x.2 w).trans (norm_snd_le x)) 1
  have hr_prod : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (k : ℝ)) ≤
      (1 + ‖x‖) ^ (nrRealPlaces F * k) := by
    calc (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (k : ℝ))
        ≤ ∏ _w : {w : InfinitePlace F // w.IsReal}, (1 + ‖x‖) ^ (k : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦
            Real.rpow_le_rpow (by positivity) (hr_le w) (Nat.cast_nonneg k)
      _ = ((1 + ‖x‖) ^ k) ^ (nrRealPlaces F) := by
          simp [nrRealPlaces, Real.rpow_natCast, Finset.prod_const]
      _ = (1 + ‖x‖) ^ (nrRealPlaces F * k) := by rw [← pow_mul, mul_comm k]
  have hc_prod : (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (k : ℝ)) ≤
      (1 + ‖x‖) ^ (nrComplexPlaces F * k) := by
    calc (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (k : ℝ))
        ≤ ∏ _w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x‖) ^ (k : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦
            Real.rpow_le_rpow (by positivity) (hc_le w) (Nat.cast_nonneg k)
      _ = ((1 + ‖x‖) ^ k) ^ (nrComplexPlaces F) := by
          simp [nrComplexPlaces, Real.rpow_natCast, Finset.prod_const]
      _ = (1 + ‖x‖) ^ (nrComplexPlaces F * k) := by rw [← pow_mul, mul_comm k]
  have hsum : nrRealPlaces F * k + nrComplexPlaces F * k ≤
      Fintype.card (InfinitePlace F) * k := by
    rw [← add_mul, ← card_eq_nrRealPlaces_add_nrComplexPlaces]
  calc _ ≤ (1 + ‖x‖) ^ (nrRealPlaces F * k) * (1 + ‖x‖) ^ (nrComplexPlaces F * k) :=
        mul_le_mul hr_prod hc_prod (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = (1 + ‖x‖) ^ (nrRealPlaces F * k + nrComplexPlaces F * k) := (pow_add _ _ _).symm
    _ ≤ (1 + ‖x‖) ^ (Fintype.card (InfinitePlace F) * k) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg x]) hsum

private lemma prod_neg_cpow_mul_norm_archTateWeight_le
    {χ : SLocalIdeles F S_f →ₜ* ℂˣ} (hχ : IsUnitarySLocalChar χ) (s : ℂ) (k : ℕ)
    (x : mixedSpace F) :
    ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(k : ℝ))) *
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(k : ℝ))) *
      ‖archTateWeight χ s x‖ ≤ archMajorant F s.re k x := by
  dsimp only [archTateWeight, archMajorant]
  rw [norm_mul, norm_prod, norm_prod]
  have hr : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(k : ℝ))) *
      (∏ w : {w : InfinitePlace F // w.IsReal},
        ‖realTateWeight (sLocalRealComp χ w) s (x.1 w)‖) ≤
      ∏ w : {w : InfinitePlace F // w.IsReal}, localRealMajorant s.re k (x.1 w) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)) fun w _ ↦
      one_add_abs_neg_cpow_mul_norm_realTateWeight_le (hχ.norm_realComp w) s k (x.1 w)
  have hc : (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(k : ℝ))) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        ‖(2 : ℂ) * complexTateWeight (sLocalComplexComp χ w) s (x.2 w)‖) ≤
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (2 * localCplxMajorant s.re k (x.2 w)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)) fun w _ ↦ ?_
    rw [norm_mul, Complex.norm_ofNat, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (one_add_norm_neg_cpow_mul_norm_complexTateWeight_le (hχ.norm_complexComp w) s k (x.2 w))
      zero_le_two
  calc _ = ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(k : ℝ))) *
              ∏ w : {w : InfinitePlace F // w.IsReal},
                ‖realTateWeight (sLocalRealComp χ w) s (x.1 w)‖) *
            ((∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(k : ℝ))) *
              ∏ w : {w : InfinitePlace F // w.IsComplex},
                ‖(2 : ℂ) * complexTateWeight (sLocalComplexComp χ w) s (x.2 w)‖) := by ring
    _ ≤ _ := mul_le_mul hr hc (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ localRealMajorant_nonneg _ _ _)

private lemma norm_mul_archTateWeight_le {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (k : ℕ) (f : 𝓢(mixedSpace F, ℂ)) (x : mixedSpace F) :
    ‖f x * archTateWeight χ s x‖ ≤
      2 ^ (Fintype.card (InfinitePlace F) * k) *
        ((Finset.Iic (Fintype.card (InfinitePlace F) * k, 0)).sup
          (fun m ↦ schwartzSeminormFamily ℂ (mixedSpace F) ℂ m) f) *
        archMajorant F s.re k x := by
  set N : ℕ := Fintype.card (InfinitePlace F) * k
  set S : ℝ := (Finset.Iic (N, 0)).sup (fun m ↦ schwartzSeminormFamily ℂ (mixedSpace F) ℂ m) f
  have hS : 0 ≤ S := apply_nonneg _ f
  have hsn := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero] at hsn
  have hseq : (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) =
      fun m ↦ schwartzSeminormFamily ℂ (mixedSpace F) ℂ m :=
    funext fun m ↦
      (SchwartzMap.schwartzSeminormFamily_apply
        (𝕜 := ℂ) (E := mixedSpace F) (F := ℂ) m.1 m.2).symm
  rw [hseq] at hsn
  let Pneg : ℝ :=
    (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(k : ℝ))) *
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(k : ℝ))
  let Ppos : ℝ :=
    (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (k : ℝ)) *
      ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (k : ℝ)
  have hP_pos : 0 < Ppos := mul_pos (Finset.prod_pos fun _ _ ↦ by positivity)
    (Finset.prod_pos fun _ _ ↦ by positivity)
  have hPinv : Pneg = Ppos⁻¹ := by
    simp only [Pneg, Ppos,
      Real.rpow_neg (add_nonneg zero_le_one (abs_nonneg _)),
      Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)),
      Finset.prod_inv_distrib, mul_inv]
  have hfn : ‖f x‖ ≤ 2 ^ N * S * Pneg := by
    rw [hPinv, le_mul_inv_iff₀ hP_pos]
    calc ‖f x‖ * Ppos = Ppos * ‖f x‖ := mul_comm _ _
      _ ≤ (1 + ‖x‖) ^ N * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (prod_one_add_norm_le_one_add_norm_pow k x) (norm_nonneg _)
      _ ≤ 2 ^ N * S := hsn
  calc ‖f x * archTateWeight χ s x‖ = ‖f x‖ * ‖archTateWeight χ s x‖ := norm_mul _ _
    _ ≤ (2 ^ N * S * Pneg) * ‖archTateWeight χ s x‖ :=
        mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
    _ = 2 ^ N * S * (Pneg * ‖archTateWeight χ s x‖) := mul_assoc _ _ _
    _ ≤ 2 ^ N * S * archMajorant F s.re k x :=
        mul_le_mul_of_nonneg_left (prod_neg_cpow_mul_norm_archTateWeight_le hχ s k x)
          (by positivity)

/-- Integrability of `x ↦ f x * archTateWeight χ s x` on `mixedSpace F` for any `f`, unitary `χ`,
and `0 < s.re`. -/
theorem integrable_schwartz_mul_archTateWeight {χ : SLocalIdeles F S_f →ₜ* ℂˣ}
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(mixedSpace F, ℂ)) :
    Integrable (fun x : mixedSpace F ↦ f x * archTateWeight χ s x)
      (volume : Measure (mixedSpace F)) := by
  set k : ℕ := Nat.ceil (2 * s.re + 1)
  have hk : 2 * s.re < k := by have : 2 * s.re + 1 ≤ k := Nat.le_ceil _; linarith
  refine ((integrable_archMajorant hs hk).const_mul _).mono'
    ((f.continuous.aestronglyMeasurable).mul (measurable_archTateWeight χ s).aestronglyMeasurable)
    (.of_forall fun x ↦ norm_mul_archTateWeight_le hχ s k f x)

/-- **Archimedean $S_\infty$-local Tate zeta continuous linear functional** on
$\mathcal{S}(\mathrm{mixedSpace}\;F, \mathbb{C})$ for unitary $\chi$ and $\mathrm{Re}(s) > 0$. -/
noncomputable def archTateZetaCLM (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs : 0 < s.re) : 𝓢(mixedSpace F, ℂ) →L[ℂ] ℂ := by
  set k : ℕ := Nat.ceil (2 * s.re + 1)
  have hk : 2 * s.re < k := by have : 2 * s.re + 1 ≤ k := Nat.le_ceil _; linarith
  set N : ℕ := Fintype.card (InfinitePlace F) * k
  let L : 𝓢(mixedSpace F, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ x : mixedSpace F, f x * archTateWeight χ s x
      map_add' := fun f g ↦ by
        simp only [_root_.add_apply, add_mul]
        exact integral_add (integrable_schwartz_mul_archTateWeight hχ hs f)
          (integrable_schwartz_mul_archTateWeight hχ hs g)
      map_smul' := fun c f ↦ by
        simp only [_root_.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  refine ContinuousLinearMap.mk L <| WithSeminorms.continuous_of_isBounded
    (schwartz_withSeminorms ℂ (mixedSpace F) ℂ) (norm_withSeminorms ℂ ℂ) L fun _ ↦ ?_
  set I0 : ℝ := ∫ x : mixedSpace F, archMajorant F s.re k x
  have hI0 : 0 ≤ I0 := integral_nonneg (archMajorant_nonneg s.re k)
  refine ⟨Finset.Iic (N, 0), ⟨2 ^ N * I0, by positivity⟩, Seminorm.le_def.2 fun f ↦ ?_⟩
  set S : ℝ := (Finset.Iic (N, 0)).sup (fun m ↦ schwartzSeminormFamily ℂ (mixedSpace F) ℂ m) f
  calc ‖L f‖ ≤ ∫ x : mixedSpace F, ‖f x * archTateWeight χ s x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : mixedSpace F, 2 ^ N * S * archMajorant F s.re k x :=
        integral_mono (integrable_schwartz_mul_archTateWeight hχ hs f).norm
          ((integrable_archMajorant hs hk).const_mul _)
          (fun x ↦ norm_mul_archTateWeight_le hχ s k f x)
    _ = 2 ^ N * I0 * S := by rw [integral_const_mul]; simp only [I0]; ring

/-- Evaluation formula for `archTateZetaCLM`. -/
theorem archTateZetaCLM_apply (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(mixedSpace F, ℂ)) :
    archTateZetaCLM χ hχ hs f = ∫ x : mixedSpace F, f x * archTateWeight χ s x := by rfl

/-- On an Archimedean pure tensor `mixedPureTensor fReal fCplx`, `archTateZetaCLM` factors via
Fubini into the product of `realTateZetaCLM` and `complexTateZetaCLM` over all infinite places. -/
theorem archTateZetaCLM_mixedPureTensor (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs : 0 < s.re)
    (fReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) :
    archTateZetaCLM χ hχ hs (mixedPureTensor fReal fCplx) =
      (∏ᶠ w, realTateZetaCLM (sLocalRealComp χ w) (hχ.norm_realComp w) hs (fReal w)) *
        (∏ᶠ w, complexTateZetaCLM (sLocalComplexComp χ w) (hχ.norm_complexComp w) hs
          (fCplx w)) := by
  rw [archTateZetaCLM_apply]
  have heq : (fun x : mixedSpace F ↦ mixedPureTensor fReal fCplx x * archTateWeight χ s x) =
      fun x : mixedSpace F ↦
        (∏ w : {w : InfinitePlace F // w.IsReal},
          fReal w (x.1 w) * realTateWeight (sLocalRealComp χ w) s (x.1 w)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex},
          (2 : ℂ) * (fCplx w (x.2 w) * complexTateWeight (sLocalComplexComp χ w) s (x.2 w))) :=
    funext fun x ↦ by
      rw [mixedPureTensor_apply, archTateWeight, finprod_eq_prod_of_fintype,
        finprod_eq_prod_of_fintype, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun w _ ↦ by ring
  rw [heq, Measure.volume_eq_prod,
    integral_prod_mul
      (fun y : {w : InfinitePlace F // w.IsReal} → ℝ ↦
        ∏ w, fReal w (y w) * realTateWeight (sLocalRealComp χ w) s (y w))
      (fun y : {w : InfinitePlace F // w.IsComplex} → ℂ ↦
        ∏ w, (2 : ℂ) * (fCplx w (y w) * complexTateWeight (sLocalComplexComp χ w) s (y w))),
    integral_fintype_prod_volume_eq_prod
      (fun w x ↦ fReal w x * realTateWeight (sLocalRealComp χ w) s x),
    integral_fintype_prod_volume_eq_prod
      (fun w z ↦ (2 : ℂ) * (fCplx w z * complexTateWeight (sLocalComplexComp χ w) s z)),
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  congr 1
  exact Finset.prod_congr rfl fun w _ ↦ by
    rw [integral_const_mul, complexTateZetaCLM_apply]

/-- **Archimedean completed tensor-product factorization theorem**: `archTateZetaCLM χ hχ hs`
equals the completed projective tensor-product functional of its real and complex local Tate zeta
functionals. -/
theorem archTateZetaCLM_eq_mixedCompletedTensorFunctional (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs : 0 < s.re) :
    archTateZetaCLM χ hχ hs =
      mixedCompletedTensorFunctional
        (fun w ↦ realTateZetaCLM (sLocalRealComp χ w) (hχ.norm_realComp w) hs)
        (fun w ↦ complexTateZetaCLM (sLocalComplexComp χ w) (hχ.norm_complexComp w) hs) :=
  eq_mixedCompletedTensorFunctional_of_pureTensor fun fReal fCplx ↦
    archTateZetaCLM_mixedPureTensor χ hχ hs fReal fCplx

end ArchTateZeta

/-! ### Part 4: Nonarchimedean Character-Twisted & Combined $S$-Local Tate Zeta Functionals -/

section NonarchAndSLocalTateZeta

section NonarchChar

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Every $f \in C_c^\infty(K)$ makes $u \mapsto f(u)\,\chi(u)\,\lvert u\rvert_K^s$ integrable on
$K^\times$ wrt `TauCeti.localMulHaar K` for unitary $\chi$ and $\mathrm{Re}(s) > 0$. -/
theorem integrable_localSchwartz_mul_twistNonarchChar [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ u : Kˣ, ‖(χ u : ℂ)‖ = 1) {s : ℂ} (hs : 0 < s.re)
    (f : TauCeti.localSchwartz K) :
    Integrable (fun u : Kˣ ↦ (f : K → ℂ) (u : K) * (twistNonarchChar χ s u : ℂ))
      (TauCeti.localMulHaar K) := by
  have hint := integrable_localSchwartz_mul_cpow_normalizedAbsoluteValue K hs f
  have hmeas : AEStronglyMeasurable (fun u : Kˣ ↦
      (f : K → ℂ) (u : K) * (twistNonarchChar χ s u : ℂ)) (TauCeti.localMulHaar K) :=
    (f.2.1.continuous.comp Units.continuous_val).aestronglyMeasurable.mul
      (Units.continuous_val.comp (twistNonarchChar χ s).continuous).aestronglyMeasurable
  refine hint.mono hmeas (.of_forall fun u ↦ ?_)
  simp only [twistNonarchChar_apply, Units.val_mul, coe_nonarchNormCpow_apply, norm_mul, hχ u,
    one_mul]
  exact le_rfl

/-- **Character-twisted nonarchimedean local Tate zeta linear functional** on $C_c^\infty(K)$
for unitary $\chi : K^\times \to \mathbb{C}^\times$ and $\mathrm{Re}(s) > 0$:
$Z_K(f, \chi\lvert\cdot\rvert_K^s) =
\int_{K^\times} f(u)\,\chi(u)\,\lvert u\rvert_K^s\,d\mu_K^\times(u)$. -/
@[expose] noncomputable def nonarchTateZetaCharLinearMap [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ u : Kˣ, ‖(χ u : ℂ)‖ = 1) (s : ℂ) (hs : 0 < s.re) :
    TauCeti.localSchwartz K →ₗ[ℂ] ℂ where
  toFun f := ∫ u : Kˣ, (f : K → ℂ) (u : K) * (twistNonarchChar χ s u : ℂ)
    ∂(TauCeti.localMulHaar K)
  map_add' f g := by
    change ∫ u : Kˣ, ((f : K → ℂ) (u : K) + (g : K → ℂ) (u : K)) * _ ∂_ = _
    simp_rw [add_mul]
    exact integral_add (integrable_localSchwartz_mul_twistNonarchChar K χ hχ hs f)
      (integrable_localSchwartz_mul_twistNonarchChar K χ hχ hs g)
  map_smul' c f := by
    change ∫ u : Kˣ, (c * (f : K → ℂ) (u : K)) * _ ∂_ = _
    simp_rw [mul_assoc]
    exact integral_const_mul c _

/-- Evaluation formula for `nonarchTateZetaCharLinearMap`. -/
theorem nonarchTateZetaCharLinearMap_apply [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ u : Kˣ, ‖(χ u : ℂ)‖ = 1) (s : ℂ) (hs : 0 < s.re)
    (f : TauCeti.localSchwartz K) :
    nonarchTateZetaCharLinearMap K χ hχ s hs f =
      ∫ u : Kˣ, (f : K → ℂ) (u : K) * (twistNonarchChar χ s u : ℂ) ∂(TauCeti.localMulHaar K) := rfl

/-- For the trivial character $\chi = 1$, `nonarchTateZetaCharLinearMap` coincides with
`nonarchTateZetaLinearMap`. -/
theorem nonarchTateZetaCharLinearMap_one_eq [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (s : ℂ) (hs : 0 < s.re) :
    nonarchTateZetaCharLinearMap K (1 : Kˣ →ₜ* ℂˣ) (fun _ ↦ by simp) s hs =
      nonarchTateZetaLinearMap K s hs := by
  ext f; simp [nonarchTateZetaCharLinearMap_apply, nonarchTateZetaLinearMap_apply]

/-- Evaluating `nonarchTateZetaCharLinearMap K 1` on $\mathbf{1}_{\mathcal{O}_K}$ yields
$\zeta_K(s) = (1 - q_K^{-s})^{-1}$. -/
theorem nonarchTateZetaCharLinearMap_one_integerIndicator [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    {s : ℂ} (hs : 0 < s.re) :
    nonarchTateZetaCharLinearMap K (1 : Kˣ →ₜ* ℂˣ) (fun _ ↦ by simp) s hs
        (nonarchIntegerIndicator K) = TauCeti.localEulerFactor K s := by
  rw [LinearMap.congr_fun (nonarchTateZetaCharLinearMap_one_eq K s hs),
    nonarchTateZetaLinearMap_integerIndicator]

end NonarchChar

section SLocalTateZeta

private local instance {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

/-- Product multiplicative Haar measure on $\prod_{v \in S_f} F_v^\times$. -/
@[expose] noncomputable def nonarchPiHaar (F : Type*) [Field F] [NumberField F]
    (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] :
    Measure (∀ v : S_f, (v.1.adicCompletion F)ˣ) :=
  Measure.pi fun v ↦ TauCeti.localMulHaar (v.1.adicCompletion F)

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}
  [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
  [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]

/-- Every `g : TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F)` yields an integrable
Tate integrand on `∀ v : S_f, (v.1.adicCompletion F)ˣ` wrt product multiplicative Haar measure. -/
theorem integrable_nonarchPi_tateIntegrand (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) {s : ℂ} (hs : 0 < s.re)
    (g : TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F)) :
    Integrable (fun u : ∀ v : S_f, (v.1.adicCompletion F)ˣ ↦
        (g : (∀ v : S_f, v.1.adicCompletion F) → ℂ) (fun v ↦ (u v : v.1.adicCompletion F)) *
          ∏ v : S_f, (twistNonarchChar (sLocalFiniteComp χ v) s (u v) : ℂ))
      (nonarchPiHaar F S_f) := by
  have hg : g ∈ Submodule.span ℂ (Set.range (nonarchPiTensor (K := fun v : S_f ↦
      v.1.adicCompletion F))) :=
    span_range_nonarchPiTensor_eq_top (K := fun v : S_f ↦ v.1.adicCompletion F) ▸ Submodule.mem_top
  induction hg using Submodule.span_induction with
  | mem _ hf =>
      rcases hf with ⟨f, rfl⟩
      have heq : (fun u : ∀ v : S_f, (v.1.adicCompletion F)ˣ ↦
            (nonarchPiTensor f : (∀ v : S_f, v.1.adicCompletion F) → ℂ)
              (fun v ↦ (u v : v.1.adicCompletion F)) *
              ∏ v : S_f, (twistNonarchChar (sLocalFiniteComp χ v) s (u v) : ℂ)) =
          fun u : ∀ v : S_f, (v.1.adicCompletion F)ˣ ↦ ∏ v : S_f,
            ((f v : v.1.adicCompletion F → ℂ) (u v : v.1.adicCompletion F) *
              (twistNonarchChar (sLocalFiniteComp χ v) s (u v) : ℂ)) :=
        funext fun u ↦ by simp only [nonarchPiTensor_apply, Finset.prod_mul_distrib]
      rw [heq]
      exact Integrable.fintype_prod_dep fun v ↦
        integrable_localSchwartz_mul_twistNonarchChar (v.1.adicCompletion F)
          (sLocalFiniteComp χ v) (hχ.norm_finiteComp v) hs (f v)
  | zero => simp
  | add _ _ _ _ hu hv =>
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact hu.add hv
  | smul c _ _ hu =>
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact hu.const_mul c

/-- **Multi-place nonarchimedean Tate zeta linear functional** on
$C_c^\infty(\prod_{v \in S_f} F_v)$ for unitary $\chi$ and $\mathrm{Re}(s) > 0$. -/
@[expose] noncomputable def nonarchPiTateZetaLinearMap (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (hs : 0 < s.re) :
    TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F) →ₗ[ℂ] ℂ where
  toFun g := ∫ u : ∀ v : S_f, (v.1.adicCompletion F)ˣ,
    (g : (∀ v : S_f, v.1.adicCompletion F) → ℂ) (fun v ↦ (u v : v.1.adicCompletion F)) *
      ∏ v : S_f, (twistNonarchChar (sLocalFiniteComp χ v) s (u v) : ℂ)
    ∂(nonarchPiHaar F S_f)
  map_add' g₁ g₂ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_nonarchPi_tateIntegrand χ hχ hs g₁)
      (integrable_nonarchPi_tateIntegrand χ hχ hs g₂)
  map_smul' c g := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul c _

/-- Evaluation formula for `nonarchPiTateZetaLinearMap`. -/
theorem nonarchPiTateZetaLinearMap_apply (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (hs : 0 < s.re)
    (g : TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F)) :
    nonarchPiTateZetaLinearMap χ hχ s hs g =
      ∫ u : ∀ v : S_f, (v.1.adicCompletion F)ˣ,
        (g : (∀ v : S_f, v.1.adicCompletion F) → ℂ) (fun v ↦ (u v : v.1.adicCompletion F)) *
          ∏ v : S_f, (twistNonarchChar (sLocalFiniteComp χ v) s (u v) : ℂ)
        ∂(nonarchPiHaar F S_f) := rfl

/-- On a pure tensor `nonarchPiTensor f`, `nonarchPiTateZetaLinearMap` factors into the product of
local `nonarchTateZetaCharLinearMap` values via Fubini's theorem. -/
theorem nonarchPiTateZetaLinearMap_nonarchPiTensor (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (hs : 0 < s.re)
    (f : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F)) :
    nonarchPiTateZetaLinearMap χ hχ s hs (nonarchPiTensor f) =
      ∏ v : S_f, nonarchTateZetaCharLinearMap (v.1.adicCompletion F) (sLocalFiniteComp χ v)
        (hχ.norm_finiteComp v) s hs (f v) := by
  rw [nonarchPiTateZetaLinearMap_apply]
  dsimp only [nonarchPiHaar]
  simp_rw [nonarchTateZetaCharLinearMap_apply, nonarchPiTensor_apply, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun v (u : (v.1.adicCompletion F)ˣ) ↦
    (f v : v.1.adicCompletion F → ℂ) (u : v.1.adicCompletion F) *
      (twistNonarchChar (sLocalFiniteComp χ v) s u : ℂ))

/-- **$S$-local Tate zeta linear functional** $Z_S(\cdot, \chi \lvert\cdot\rvert_{F,S}^s)$ on
`SLocalSchwartz F S_f` for unitary $\chi$ and $\mathrm{Re}(s) > 0$. -/
@[expose] noncomputable def sLocalTateZetaLinearMap (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (hs : 0 < s.re) :
    SLocalSchwartz F S_f →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (archTateZetaCLM χ hχ hs).toLinearMap (nonarchPiTateZetaLinearMap χ hχ s hs))

/-- Evaluation of `sLocalTateZetaLinearMap` on an elementary tensor `f_inf ⊗ₜ f_fin`. -/
@[simp]
theorem sLocalTateZetaLinearMap_tmul (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (hs : 0 < s.re)
    (f_inf : 𝓢(mixedSpace F, ℂ)) (f_fin : TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F)) :
    sLocalTateZetaLinearMap χ hχ s hs (f_inf ⊗ₜ[ℂ] f_fin) =
      archTateZetaCLM χ hχ hs f_inf * nonarchPiTateZetaLinearMap χ hχ s hs f_fin := by
  simp [sLocalTateZetaLinearMap]

/-- **Main concrete $S$-local Tate zeta tensor-product factorization theorem**:
for every number field $F$, finite set $S_f$ of finite places, unitary character
$\chi \in \widehat{J_{F,S}}$, and $\mathrm{Re}(s) > 0$, `sLocalTateZetaLinearMap χ hχ s hs` agrees
on `SLocalSchwartz F S_f` with the tensor-product functional of the completed Archimedean tensor
product of local real and complex Tate zeta functionals and the finite-place Tate zeta
functionals. -/
theorem sLocalTateZetaLinearMap_eq_sLocalTensorFunctional (χ : SLocalIdeles F S_f →ₜ* ℂˣ)
    (hχ : IsUnitarySLocalChar χ) (s : ℂ) (hs : 0 < s.re) :
    sLocalTateZetaLinearMap χ hχ s hs = sLocalTensorFunctional
      (mixedCompletedTensorFunctional
        (fun w ↦ realTateZetaCLM (sLocalRealComp χ w) (hχ.norm_realComp w) hs)
        (fun w ↦ complexTateZetaCLM (sLocalComplexComp χ w) (hχ.norm_complexComp w) hs)
      ).toLinearMap
      (fun v ↦ nonarchTateZetaCharLinearMap (v.1.adicCompletion F) (sLocalFiniteComp χ v)
        (hχ.norm_finiteComp v) s hs) :=
  eq_sLocalCompletedTensorFunctional_of_pureTensor
    (fun f_inf f_fin ↦ by
      rw [sLocalTateZetaLinearMap_tmul, nonarchPiTateZetaLinearMap_nonarchPiTensor])
    (fun fReal fCplx ↦ archTateZetaCLM_mixedPureTensor χ hχ hs fReal fCplx)

end SLocalTateZeta

end NonarchAndSLocalTateZeta

/-! ### Part 5: Concrete $S$-Local Tate Zeta Evaluation on $\mathbb{Q}$ at $S_f = \{2\}$ -/

section ConcreteRatTateWitness

private instance (v : HeightOneSpectrum (𝓞 ℚ)) : Finite (𝓞 ℚ ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

private noncomputable instance (v : HeightOneSpectrum (𝓞 ℚ)) :
    MeasurableSpace (v.adicCompletion ℚ)ˣ := borel _

private instance (v : HeightOneSpectrum (𝓞 ℚ)) : BorelSpace (v.adicCompletion ℚ)ˣ := ⟨rfl⟩

/-- Canonical Gaussian-indicator $S$-local test tensor in `SLocalSchwartz ℚ {ratPrimeTwo}`:
$e^{-\pi x_\infty^2} \otimes \mathbf{1}_{\mathbb{Z}_2}$. -/
noncomputable def ratPrimeTwoGaussianTestTensor : SLocalSchwartz ℚ {ratPrimeTwo} :=
  mixedPureTensor (F := ℚ) (fun _ ↦ realGaussianSchwartz) (fun _ ↦ 0) ⊗ₜ[ℂ]
    nonarchPiTensor (fun v : ({ratPrimeTwo} : Finset _) ↦
      nonarchIntegerIndicator (v.1.adicCompletion ℚ))

/-- Borel-equipped concrete $S$-local Tate zeta linear functional on $\mathbb{Q}$ at $S_f = \{2\}$
for the trivial character and $\mathrm{Re}(s) > 0$. -/
noncomputable def ratPrimeTwoTateZetaLinearMap (s : ℂ) (hs : 0 < s.re) :
    SLocalSchwartz ℚ {ratPrimeTwo} →ₗ[ℂ] ℂ :=
  sLocalTateZetaLinearMap (1 : SLocalIdeles ℚ {ratPrimeTwo} →ₜ* ℂˣ)
    isUnitarySLocalChar_one s hs

/-- **Concrete intended-domain Tate zeta evaluation on $\mathbb{Q}$ at $S_f = \{2\}$**:
evaluating `ratPrimeTwoTateZetaLinearMap` at $\mathrm{Re}(s) > 0$ on
`ratPrimeTwoGaussianTestTensor` yields the Euler-completed factor
$\Gamma_{\mathbb{R}}(s)\,(1 - 2^{-s})^{-1} \ne 0$. -/
theorem ratPrimeTwoTateZetaLinearMap_eval {s : ℂ} (hs : 0 < s.re) :
    ratPrimeTwoTateZetaLinearMap s hs ratPrimeTwoGaussianTestTensor =
      Gammaℝ s * (1 - (2 : ℂ) ^ (-s))⁻¹ ∧
      Gammaℝ s * (1 - (2 : ℂ) ^ (-s))⁻¹ ≠ 0 := by
  classical
  have : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} := ⟨fun ⟨w, hw⟩ ↦
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw)
      (NumberField.InfinitePlace.isReal_iff.mpr
        (NumberField.ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _)))⟩
  let _ : Unique {w : InfinitePlace ℚ // w.IsReal} :=
    { default := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
      uniq := fun ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim w Rat.infinitePlace) }
  dsimp only [ratPrimeTwoTateZetaLinearMap]
  rw [sLocalTateZetaLinearMap_eq_sLocalTensorFunctional]
  dsimp only [ratPrimeTwoGaussianTestTensor]
  rw [sLocalTensorFunctional_tmul_nonarchPiTensor]
  change (mixedCompletedTensorFunctional _ _ (mixedPureTensor _ _)) * _ = _ ∧ _
  rw [mixedCompletedTensorFunctional_mixedPureTensor, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype,
    Finset.univ_eq_empty (α := {w : InfinitePlace ℚ // w.IsComplex}), Finset.prod_empty, mul_one,
    Finset.univ_unique (α := {w : InfinitePlace ℚ // w.IsReal}), Finset.prod_singleton,
    Finset.univ_unique (α := ({ratPrimeTwo} : Finset _)), Finset.prod_singleton]
  have hinf : realTateZetaCLM (sLocalRealComp (1 : SLocalIdeles ℚ {ratPrimeTwo} →ₜ* ℂˣ) default)
      (isUnitarySLocalChar_one.norm_realComp default) hs realGaussianSchwartz = Gammaℝ s := by
    simpa [sLocalRealComp_one] using realTateZetaCLM_one_realGaussianSchwartz hs
  have hfin : nonarchTateZetaCharLinearMap
      ((default : ({ratPrimeTwo} : Finset _)).1.adicCompletion ℚ)
      (sLocalFiniteComp (1 : SLocalIdeles ℚ {ratPrimeTwo} →ₜ* ℂˣ) default)
      (isUnitarySLocalChar_one.norm_finiteComp default) s hs
      (nonarchIntegerIndicator _) = (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    have hdef : ((default : ({ratPrimeTwo} : Finset _)) : HeightOneSpectrum (𝓞 ℚ)) = ratPrimeTwo :=
      Finset.mem_singleton.mp (default : ({ratPrimeTwo} : Finset _)).2
    have heul : TauCeti.localEulerFactor (ratPrimeTwo.adicCompletion ℚ) s =
        (1 - (2 : ℂ) ^ (-s))⁻¹ := by
      rw [TauCeti.localEulerFactor_def, natCard_residueField_ratPrimeTwo]; norm_cast
    simpa [sLocalFiniteComp_one, hdef, heul] using
      nonarchTateZetaCharLinearMap_one_integerIndicator (ratPrimeTwo.adicCompletion ℚ) hs
  rw [hinf, hfin]
  have hnz : (1 - (2 : ℂ) ^ (-s))⁻¹ ≠ 0 := by
    have heul : TauCeti.localEulerFactor (ratPrimeTwo.adicCompletion ℚ) s =
        (1 - (2 : ℂ) ^ (-s))⁻¹ := by
      rw [TauCeti.localEulerFactor_def, natCard_residueField_ratPrimeTwo]; norm_cast
    exact heul ▸ TauCeti.localEulerFactor_ne_zero (ratPrimeTwo.adicCompletion ℚ) hs
  exact ⟨rfl, mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) hnz⟩

end ConcreteRatTateWitness

end NumberField.IdelicZeta
