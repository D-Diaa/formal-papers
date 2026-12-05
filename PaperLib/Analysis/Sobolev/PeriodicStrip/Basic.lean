module

public import PaperLib.Analysis.Fourier.StripBasis.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Periodic Strip Sobolev Spaces via Fourier-Trigonometric Modes

This module constructs the Dirichlet, Neumann, and velocity Sobolev Hilbert spaces
$X^s(\Omega_k)$, $Y^s(\Omega_k)$, and $\mathbb{X}^s(\Omega_k)$ on the horizontally periodic strip
$\Omega_k = \mathbb{T}^k \times [-1, 1]$ for arbitrary real regularity order $s \in \mathbb{R}$,
together with modal weights, boundary-compatibility indices, Hilbert space isometries, continuous
embeddings, homogeneous seminorms, and positive/negative carrier witnesses.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Sobolev weights and boundary-compatibility indices:
  `PeriodicStrip.sobolevWeight`, `PeriodicStrip.dirichletNormWeight`,
  `PeriodicStrip.neumannNormWeight`, `PeriodicStrip.evenCompatMax`,
  `PeriodicStrip.oddCompatMax`.
* Dirichlet strip Sobolev Hilbert space $X^s(\Omega_k)$:
  `PeriodicStrip.DirichletStripSobolev`, `PeriodicStrip.DirichletStripSobolev.toℓ2ₗᵢ`,
  `PeriodicStrip.DirichletStripSobolev.norm_sq_eq_tsum`,
  `PeriodicStrip.DirichletStripSobolev.single`,
  `PeriodicStrip.DirichletStripSobolev.inclusion`,
  `PeriodicStrip.DirichletStripSobolev.IsRealValued`,
  `PeriodicStrip.DirichletStripSobolev.homNormSq`,
  `PeriodicStrip.DirichletStripSobolev.homNorm`.
* Neumann strip Sobolev Hilbert space $Y^s(\Omega_k)$:
  `PeriodicStrip.NeumannStripSobolev`, `PeriodicStrip.NeumannStripSobolev.toℓ2ₗᵢ`,
  `PeriodicStrip.NeumannStripSobolev.norm_sq_eq_tsum`,
  `PeriodicStrip.NeumannStripSobolev.single`,
  `PeriodicStrip.NeumannStripSobolev.inclusion`,
  `PeriodicStrip.NeumannStripSobolev.IsRealValued`,
  `PeriodicStrip.NeumannStripSobolev.homNormSq`,
  `PeriodicStrip.NeumannStripSobolev.homNorm`.
* Velocity strip Sobolev space $\mathbb{X}^s(\Omega_k)$ and carrier witnesses:
  `PeriodicStrip.VelocityStripSobolev`, `PeriodicStrip.IsModalDivFree`,
  `PeriodicStrip.HasZeroMeanVelocity`,
  `PeriodicStrip.DirichletStripSobolev.exists_nonzero_isRealValued`,
  `PeriodicStrip.NeumannStripSobolev.exists_nonzero_isRealValued`,
  `PeriodicStrip.exists_nonzero_divFree_zeroMean_velocity`,
  `PeriodicStrip.exists_not_modalDivFree_velocity`,
  `PeriodicStrip.exists_not_zeroMean_velocity`.
-/

open scoped BigOperators ENNReal InnerProductSpace

public section

namespace PeriodicStrip

/-! ### Section 1: Sobolev Weights and Boundary-Compatibility Indices -/

section Weights

/-- The Sobolev modal weight $(1 + \lambda_{n, q}^2)^{s / 2}$ of order $s \in \mathbb{R}$ at
strip mode $(n, q)$. -/
noncomputable def sobolevWeight {k : ℕ} (s : ℝ) (n : Fin k → ℤ) (q : ℕ) : ℝ :=
  (1 + StripFourier.modeFreqSq n q) ^ (s / 2)

theorem sobolevWeight_def {k : ℕ} (s : ℝ) (n : Fin k → ℤ) (q : ℕ) :
    sobolevWeight s n q = (1 + StripFourier.modeFreqSq n q) ^ (s / 2) := by rfl

private theorem one_le_one_add_modeFreqSq {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    1 ≤ 1 + StripFourier.modeFreqSq n q :=
  le_add_of_nonneg_right (StripFourier.modeFreqSq_nonneg n q)

theorem sobolevWeight_pos {k : ℕ} (s : ℝ) (n : Fin k → ℤ) (q : ℕ) :
    0 < sobolevWeight s n q :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_modeFreqSq n q)) (s / 2)

theorem sobolevWeight_nonneg {k : ℕ} (s : ℝ) (n : Fin k → ℤ) (q : ℕ) :
    0 ≤ sobolevWeight s n q := (sobolevWeight_pos s n q).le

@[simp] theorem sobolevWeight_zero_left {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    sobolevWeight 0 n q = 1 := by simp [sobolevWeight_def]

@[simp] theorem sobolevWeight_neg_left {k : ℕ} (s : ℝ) (n : Fin k → ℤ) (q : ℕ) :
    sobolevWeight s (-n) q = sobolevWeight s n q := by simp [sobolevWeight_def]

theorem sobolevWeight_add {k : ℕ} (s t : ℝ) (n : Fin k → ℤ) (q : ℕ) :
    sobolevWeight (s + t) n q = sobolevWeight s n q * sobolevWeight t n q := by
  rw [sobolevWeight_def, sobolevWeight_def, sobolevWeight_def, add_div,
    Real.rpow_add (zero_lt_one.trans_le (one_le_one_add_modeFreqSq n q))]

theorem sobolevWeight_le_of_le {k : ℕ} {t s : ℝ} (h : t ≤ s) (n : Fin k → ℤ) (q : ℕ) :
    sobolevWeight t n q ≤ sobolevWeight s n q :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_modeFreqSq n q) (by linarith)

theorem one_le_sobolevWeight {k : ℕ} {s : ℝ} (hs : 0 ≤ s) (n : Fin k → ℤ) (q : ℕ) :
    1 ≤ sobolevWeight s n q :=
  Real.one_le_rpow (one_le_one_add_modeFreqSq n q) (by linarith)

theorem sobolevWeight_sq {k : ℕ} (s : ℝ) (n : Fin k → ℤ) (q : ℕ) :
    sobolevWeight s n q ^ 2 = (1 + StripFourier.modeFreqSq n q) ^ s := by
  rw [sobolevWeight_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_modeFreqSq n q))]
  norm_num

/-- Modal norm weight on the Dirichlet index set $\mathcal{I}_k^D$. -/
noncomputable def dirichletNormWeight {k : ℕ} (s : ℝ) (η : StripFourier.DirichletMode k) : ℝ :=
  sobolevWeight s η.1 η.2.1

theorem dirichletNormWeight_def {k : ℕ} (s : ℝ) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η = sobolevWeight s η.1 η.2.1 := by rfl

theorem dirichletNormWeight_pos {k : ℕ} (s : ℝ) (η : StripFourier.DirichletMode k) :
    0 < dirichletNormWeight s η := sobolevWeight_pos s η.1 η.2.1

theorem dirichletNormWeight_nonneg {k : ℕ} (s : ℝ) (η : StripFourier.DirichletMode k) :
    0 ≤ dirichletNormWeight s η := (dirichletNormWeight_pos s η).le

theorem dirichletNormWeight_sq {k : ℕ} (s : ℝ) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η ^ 2 = (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ s :=
  sobolevWeight_sq s η.1 η.2.1

theorem dirichletNormWeight_le_of_le {k : ℕ} {t s : ℝ} (h : t ≤ s)
    (η : StripFourier.DirichletMode k) : dirichletNormWeight t η ≤ dirichletNormWeight s η :=
  sobolevWeight_le_of_le h η.1 η.2.1

theorem dirichletNormWeight_add {k : ℕ} (s t : ℝ) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight (s + t) η = dirichletNormWeight s η * sobolevWeight t η.1 η.2.1 :=
  sobolevWeight_add s t η.1 η.2.1

private theorem norm_dirichletNormWeight {k : ℕ} (s : ℝ) (η : StripFourier.DirichletMode k) :
    ‖(dirichletNormWeight s η : ℂ)‖ = dirichletNormWeight s η := by
  rw [Complex.norm_real, Real.norm_of_nonneg (dirichletNormWeight_nonneg s η)]

/-- Modal norm weight on the Neumann index set $\mathcal{I}_k^N$, incorporating the vertical
$L^2([-1, 1])$ normalization factor $\sqrt{w_q}$. -/
noncomputable def neumannNormWeight {k : ℕ} (s : ℝ) (η : StripFourier.NeumannMode k) : ℝ :=
  Real.sqrt (StripFourier.neumannWeight η.2) * sobolevWeight s η.1 η.2

theorem neumannNormWeight_def {k : ℕ} (s : ℝ) (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η =
      Real.sqrt (StripFourier.neumannWeight η.2) * sobolevWeight s η.1 η.2 := by rfl

theorem neumannNormWeight_pos {k : ℕ} (s : ℝ) (η : StripFourier.NeumannMode k) :
    0 < neumannNormWeight s η :=
  mul_pos (Real.sqrt_pos.2 (StripFourier.neumannWeight_pos η.2)) (sobolevWeight_pos s η.1 η.2)

theorem neumannNormWeight_nonneg {k : ℕ} (s : ℝ) (η : StripFourier.NeumannMode k) :
    0 ≤ neumannNormWeight s η := (neumannNormWeight_pos s η).le

theorem neumannNormWeight_sq {k : ℕ} (s : ℝ) (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η ^ 2 =
      StripFourier.neumannWeight η.2 * (1 + StripFourier.modeFreqSq η.1 η.2) ^ s := by
  rw [neumannNormWeight_def, mul_pow,
    Real.sq_sqrt (StripFourier.neumannWeight_pos η.2).le, sobolevWeight_sq]

theorem neumannNormWeight_zero_sq {k : ℕ} (η : StripFourier.NeumannMode k) :
    neumannNormWeight 0 η ^ 2 = StripFourier.neumannWeight η.2 := by
  rw [neumannNormWeight_sq, Real.rpow_zero, mul_one]

theorem neumannNormWeight_le_of_le {k : ℕ} {t s : ℝ} (h : t ≤ s)
    (η : StripFourier.NeumannMode k) : neumannNormWeight t η ≤ neumannNormWeight s η :=
  mul_le_mul_of_nonneg_left (sobolevWeight_le_of_le h η.1 η.2) (Real.sqrt_nonneg _)

theorem neumannNormWeight_add {k : ℕ} (s t : ℝ) (η : StripFourier.NeumannMode k) :
    neumannNormWeight (s + t) η = neumannNormWeight s η * sobolevWeight t η.1 η.2 := by
  rw [neumannNormWeight_def, neumannNormWeight_def, sobolevWeight_add, mul_assoc]

private theorem norm_neumannNormWeight {k : ℕ} (s : ℝ) (η : StripFourier.NeumannMode k) :
    ‖(neumannNormWeight s η : ℂ)‖ = neumannNormWeight s η := by
  rw [Complex.norm_real, Real.norm_of_nonneg (neumannNormWeight_nonneg s η)]

/-- Maximum even boundary-compatibility derivative order $m^*$ strictly below $m$. -/
def evenCompatMax (m : ℕ) : ℕ := if Even m then m - 2 else m - 1

theorem evenCompatMax_def (m : ℕ) :
    evenCompatMax m = if Even m then m - 2 else m - 1 := by rfl

theorem evenCompatMax_even {m : ℕ} (hm : Even m) : evenCompatMax m = m - 2 := by
  rw [evenCompatMax_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm))]

theorem evenCompatMax_odd {m : ℕ} (hm : Odd m) : evenCompatMax m = m - 1 := by
  rw [evenCompatMax_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hm h))]

/-- Maximum odd boundary-compatibility derivative order $m_*$ strictly below $m$. -/
def oddCompatMax (m : ℕ) : ℕ := if Even m then m - 1 else m - 2

theorem oddCompatMax_def (m : ℕ) :
    oddCompatMax m = if Even m then m - 1 else m - 2 := by rfl

theorem oddCompatMax_even {m : ℕ} (hm : Even m) : oddCompatMax m = m - 1 := by
  rw [oddCompatMax_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm))]

theorem oddCompatMax_odd {m : ℕ} (hm : Odd m) : oddCompatMax m = m - 2 := by
  rw [oddCompatMax_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hm h))]

end Weights

/-! ### Section 2: Dirichlet Strip Sobolev Space $X^s(\Omega_k)$ -/

/-- The Dirichlet strip Sobolev space $X^s(\Omega_k)$ of real order $s \in \mathbb{R}$,
represented by Dirichlet modal coefficient sequences with finite weighted $\ell^2$ norm. -/
@[ext]
structure DirichletStripSobolev (k : ℕ) (s : ℝ) where
  /-- The Dirichlet modal coefficient at $\eta = (n, q) \in \mathbb{Z}^k \times \mathbb{N}_+$. -/
  coeff : StripFourier.DirichletMode k → ℂ
  /-- Square-summability of the Sobolev-weighted modal coefficients. -/
  mem_l2 : Memℓp (fun η ↦ (dirichletNormWeight s η : ℂ) * coeff η) 2

namespace DirichletStripSobolev

variable {k : ℕ} {s t : ℝ}

theorem coeff_injective : Function.Injective (DirichletStripSobolev.coeff (k := k) (s := s)) :=
  fun _ _ ↦ DirichletStripSobolev.ext

instance : Zero (DirichletStripSobolev k s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, mul_zero]; exact zero_memℓp⟩⟩

instance : Add (DirichletStripSobolev k s) :=
  ⟨fun f g ↦ ⟨f.coeff + g.coeff, by convert f.mem_l2.add g.mem_l2 using 1; ext η; simp [mul_add]⟩⟩

instance : Neg (DirichletStripSobolev k s) :=
  ⟨fun f ↦ ⟨-f.coeff, by convert f.mem_l2.neg using 1; ext η; simp⟩⟩

instance : Sub (DirichletStripSobolev k s) :=
  ⟨fun f g ↦ ⟨f.coeff - g.coeff, by convert f.mem_l2.sub g.mem_l2 using 1; ext η; simp [mul_sub]⟩⟩

instance : SMul ℂ (DirichletStripSobolev k s) :=
  ⟨fun c f ↦ ⟨c • f.coeff, by
    convert f.mem_l2.const_smul c using 1; ext η; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩⟩

instance : SMul ℕ (DirichletStripSobolev k s) := ⟨fun n f ↦ (n : ℂ) • f⟩

instance : SMul ℤ (DirichletStripSobolev k s) := ⟨fun n f ↦ (n : ℂ) • f⟩

@[simp] theorem zero_coeff (η : StripFourier.DirichletMode k) :
    (0 : DirichletStripSobolev k s).coeff η = 0 := by rfl

@[simp] theorem add_coeff (f g : DirichletStripSobolev k s) (η : StripFourier.DirichletMode k) :
    (f + g).coeff η = f.coeff η + g.coeff η := by rfl

@[simp] theorem neg_coeff (f : DirichletStripSobolev k s) (η : StripFourier.DirichletMode k) :
    (-f).coeff η = -f.coeff η := by rfl

@[simp] theorem sub_coeff (f g : DirichletStripSobolev k s) (η : StripFourier.DirichletMode k) :
    (f - g).coeff η = f.coeff η - g.coeff η := by rfl

@[simp] theorem smul_coeff (c : ℂ) (f : DirichletStripSobolev k s)
    (η : StripFourier.DirichletMode k) : (c • f).coeff η = c * f.coeff η := by rfl

instance : AddCommGroup (DirichletStripSobolev k s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance : Module ℂ (DirichletStripSobolev k s) :=
  coeff_injective.module ℂ ⟨⟨DirichletStripSobolev.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Weighted sequence map $X^s(\Omega_k) \to \ell^2(\mathcal{I}_k^D, \mathbb{C})$. -/
noncomputable def toℓ2 (f : DirichletStripSobolev k s) :
    lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2 :=
  ⟨fun η ↦ (dirichletNormWeight s η : ℂ) * f.coeff η, f.mem_l2⟩

theorem toℓ2_def (f : DirichletStripSobolev k s) :
    toℓ2 f = ⟨fun η ↦ (dirichletNormWeight s η : ℂ) * f.coeff η, f.mem_l2⟩ := by rfl

@[simp] theorem toℓ2_apply (f : DirichletStripSobolev k s) (η : StripFourier.DirichletMode k) :
    toℓ2 f η = (dirichletNormWeight s η : ℂ) * f.coeff η := by rfl

/-- Inverse of `toℓ2`, dividing each $\ell^2$ entry by `dirichletNormWeight s η`. -/
noncomputable def ofℓ2 (x : lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2) :
    DirichletStripSobolev k s where
  coeff η := ((dirichletNormWeight s η)⁻¹ : ℂ) * x η
  mem_l2 := by
    convert lp.memℓp x using 1
    ext η
    simp only [← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (dirichletNormWeight_pos s η).ne'), one_mul]

theorem ofℓ2_def (x : lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2) :
    (ofℓ2 (k := k) (s := s) x).coeff = fun η ↦ ((dirichletNormWeight s η)⁻¹ : ℂ) * x η := by rfl

@[simp] theorem ofℓ2_coeff (x : lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2)
    (η : StripFourier.DirichletMode k) :
    (ofℓ2 (k := k) (s := s) x).coeff η = ((dirichletNormWeight s η)⁻¹ : ℂ) * x η := by rfl

/-- Linear equivalence between $X^s(\Omega_k)$ and $\ell^2(\mathcal{I}_k^D, \mathbb{C})$. -/
noncomputable def toℓ2Equiv :
    DirichletStripSobolev k s ≃ₗ[ℂ] lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2 where
  toFun := toℓ2
  map_add' _ _ := by ext η; simp [mul_add]
  map_smul' _ _ := by ext η; simp [mul_left_comm]
  invFun := ofℓ2
  left_inv f := by
    ext η; simp only [ofℓ2_coeff, toℓ2_apply, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (dirichletNormWeight_pos s η).ne'), one_mul]
  right_inv x := by
    ext η; simp only [toℓ2_apply, ofℓ2_coeff, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (dirichletNormWeight_pos s η).ne'), one_mul]

@[simp] theorem toℓ2Equiv_apply (f : DirichletStripSobolev k s) : toℓ2Equiv f = toℓ2 f := by rfl

@[simp] theorem toℓ2Equiv_symm_apply (x : lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2) :
    (toℓ2Equiv (k := k) (s := s)).symm x = ofℓ2 x := by rfl

noncomputable instance : NormedAddCommGroup (DirichletStripSobolev k s) :=
  NormedAddCommGroup.induced _ _
    (toℓ2Equiv : DirichletStripSobolev k s ≃ₗ[ℂ] _) toℓ2Equiv.injective

noncomputable instance : NormedSpace ℂ (DirichletStripSobolev k s) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : DirichletStripSobolev k s ≃ₗ[ℂ] _)

noncomputable instance : InnerProductSpace ℂ (DirichletStripSobolev k s) :=
  InnerProductSpace.induced (toℓ2Equiv : DirichletStripSobolev k s ≃ₗ[ℂ] _)

@[simp] theorem norm_toℓ2 (f : DirichletStripSobolev k s) : ‖toℓ2 f‖ = ‖f‖ := by rfl

@[simp] theorem inner_toℓ2 (f g : DirichletStripSobolev k s) :
    ⟪toℓ2 f, toℓ2 g⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

/-- Isometric linear equivalence $X^s(\Omega_k) \simeq_{\mathrm{li}} \ell^2(\mathcal{I}_k^D)$. -/
noncomputable def toℓ2ₗᵢ :
    DirichletStripSobolev k s ≃ₗᵢ[ℂ] lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2 :=
  { toℓ2Equiv with norm_map' := norm_toℓ2 }

@[simp] theorem toℓ2ₗᵢ_apply (f : DirichletStripSobolev k s) : toℓ2ₗᵢ f = toℓ2 f := by rfl

@[simp] theorem toℓ2ₗᵢ_symm_apply (x : lp (fun _ : StripFourier.DirichletMode k ↦ ℂ) 2) :
    (toℓ2ₗᵢ (k := k) (s := s)).symm x = ofℓ2 x := by rfl

instance : CompleteSpace (DirichletStripSobolev k s) :=
  (toℓ2ₗᵢ (k := k) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Parseval identity in terms of `dirichletNormWeight`. -/
theorem hasSum_sq_weight_mul_norm (f : DirichletStripSobolev k s) :
    HasSum (fun η ↦ (dirichletNormWeight s η * ‖f.coeff η‖) ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul,
    norm_dirichletNormWeight, norm_toℓ2] using h

/-- Parseval identity for the squared norm on $X^s(\Omega_k)$. -/
theorem hasSum_norm_sq (f : DirichletStripSobolev k s) :
    HasSum (fun η : StripFourier.DirichletMode k ↦
      (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ s * ‖f.coeff η‖ ^ 2) (‖f‖ ^ 2) := by
  convert hasSum_sq_weight_mul_norm f using 2 with η
  rw [mul_pow, dirichletNormWeight_sq]

/-- Explicit series formula for $\|f\|_{X^s}^2$. -/
theorem norm_sq_eq_tsum (f : DirichletStripSobolev k s) :
    ‖f‖ ^ 2 = ∑' η : StripFourier.DirichletMode k,
      (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ s * ‖f.coeff η‖ ^ 2 :=
  (hasSum_norm_sq f).tsum_eq.symm

/-- Parseval identity for the inner product on $X^s(\Omega_k)$. -/
theorem hasSum_inner (f g : DirichletStripSobolev k s) :
    HasSum (fun η : StripFourier.DirichletMode k ↦
      (((1 + StripFourier.modeFreqSq η.1 η.2.1) ^ s : ℝ) : ℂ) *
        starRingEnd ℂ (f.coeff η) * g.coeff η) ⟪f, g⟫_ℂ := by
  rw [← inner_toℓ2 f g]
  convert lp.hasSum_inner (toℓ2 f) (toℓ2 g) using 1
  ext η
  rw [toℓ2_apply, toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    ← dirichletNormWeight_sq, Complex.ofReal_pow]
  ring

theorem norm_coeff_le (f : DirichletStripSobolev k s) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η * ‖f.coeff η‖ ≤ ‖f‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 f) η
  simpa only [toℓ2_apply, norm_mul, norm_dirichletNormWeight, norm_toℓ2] using h

/-- Norm comparison on $X^s(\Omega_k)$ from a uniform modewise bound. -/
theorem norm_le_of_forall_le {f : DirichletStripSobolev k s}
    {g : DirichletStripSobolev k t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η, dirichletNormWeight t η * ‖g.coeff η‖ ≤
      C * (dirichletNormWeight s η * ‖f.coeff η‖)) : ‖g‖ ≤ C * ‖f‖ := by
  have hle : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun η ↦ ?_) (hasSum_sq_weight_mul_norm g)
      ((hasSum_sq_weight_mul_norm f).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (dirichletNormWeight_nonneg t η) (norm_nonneg _)) (h η) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- Weighted $\ell^2$ membership on Dirichlet modes from a uniform modewise bound. -/
theorem mem_l2_of_forall_le {f : DirichletStripSobolev k s}
    {c : StripFourier.DirichletMode k → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η, dirichletNormWeight t η * ‖c η‖ ≤
      C * (dirichletNormWeight s η * ‖f.coeff η‖)) :
    Memℓp (fun η ↦ (dirichletNormWeight t η : ℂ) * c η) 2 := by
  refine (f.mem_l2.const_smul C).mono' fun η ↦ ?_
  rw [Pi.smul_apply, norm_mul, norm_dirichletNormWeight, norm_smul, norm_mul,
    norm_dirichletNormWeight, Real.norm_of_nonneg hC]
  exact h η

private theorem weight_mul_piSingle (s : ℝ) (η μ : StripFourier.DirichletMode k) (c : ℂ) :
    (dirichletNormWeight s μ : ℂ) *
      Pi.single (M := fun _ : StripFourier.DirichletMode k ↦ ℂ) η c μ =
      lp.single (E := fun _ : StripFourier.DirichletMode k ↦ ℂ) 2 η
        ((dirichletNormWeight s η : ℂ) * c) μ := by
  rcases eq_or_ne μ η with rfl | hμ <;> simp [*]

/-- Single-mode element of $X^s(\Omega_k)$ supported at Dirichlet mode $\eta$ with amplitude $c$. -/
noncomputable def single (η : StripFourier.DirichletMode k) (c : ℂ) :
    DirichletStripSobolev k s where
  coeff := Pi.single η c
  mem_l2 := by
    convert lp.memℓp (lp.single (E := fun _ : StripFourier.DirichletMode k ↦ ℂ) 2 η
      ((dirichletNormWeight s η : ℂ) * c)) using 1
    exact funext fun μ ↦ weight_mul_piSingle s η μ c

theorem single_def (η : StripFourier.DirichletMode k) (c : ℂ) :
    (single (k := k) (s := s) η c).coeff = Pi.single η c := by rfl

@[simp] theorem single_coeff (η μ : StripFourier.DirichletMode k) (c : ℂ) :
    (single (k := k) (s := s) η c).coeff μ = if μ = η then c else 0 := by
  simp [single_def, Pi.single_apply]

@[simp] theorem toℓ2_single (η : StripFourier.DirichletMode k) (c : ℂ) :
    toℓ2 (single (k := k) (s := s) η c) =
      lp.single 2 η ((dirichletNormWeight s η : ℂ) * c) :=
  lp.ext (funext fun μ ↦ weight_mul_piSingle s η μ c)

@[simp] theorem norm_single (η : StripFourier.DirichletMode k) (c : ℂ) :
    ‖single (k := k) (s := s) η c‖ = dirichletNormWeight s η * ‖c‖ := by
  rw [← norm_toℓ2, toℓ2_single, lp.norm_single (by norm_num), norm_mul, norm_dirichletNormWeight]

instance : Nontrivial (DirichletStripSobolev k s) :=
  ⟨⟨single (0, ⟨1, Nat.one_pos⟩) 1, 0, fun h ↦ by
    have h0 := congrArg (fun f : DirichletStripSobolev k s ↦ f.coeff (0, ⟨1, Nat.one_pos⟩)) h
    simp at h0⟩⟩

private theorem weight_mul_norm_le_of_le (h : t ≤ s) (f : DirichletStripSobolev k s)
    (η : StripFourier.DirichletMode k) :
    dirichletNormWeight t η * ‖f.coeff η‖ ≤ 1 * (dirichletNormWeight s η * ‖f.coeff η‖) := by
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (dirichletNormWeight_le_of_le h η) (norm_nonneg _)

/-- Continuous embedding $X^s(\Omega_k) \hookrightarrow X^t(\Omega_k)$ for $t \le s$. -/
noncomputable def inclusion (h : t ≤ s) :
    DirichletStripSobolev k s →L[ℂ] DirichletStripSobolev k t :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.coeff, mem_l2_of_forall_le zero_le_one (weight_mul_norm_le_of_le h f)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ norm_le_of_forall_le zero_le_one (weight_mul_norm_le_of_le h f)

theorem inclusion_def (h : t ≤ s) (f : DirichletStripSobolev k s) :
    (inclusion h f).coeff = f.coeff := by rfl

@[simp] theorem inclusion_coeff (h : t ≤ s) (f : DirichletStripSobolev k s)
    (η : StripFourier.DirichletMode k) : (inclusion h f).coeff η = f.coeff η := by rfl

theorem norm_inclusion_le (h : t ≤ s) (f : DirichletStripSobolev k s) :
    ‖inclusion h f‖ ≤ ‖f‖ := by
  simpa using norm_le_of_forall_le (f := f) (g := inclusion h f) zero_le_one
    (weight_mul_norm_le_of_le h f)

theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (k := k) h) :=
  fun _ _ hfg ↦ DirichletStripSobolev.ext <| funext fun η ↦ by
    simpa only [inclusion_coeff] using
      congrArg (fun w : DirichletStripSobolev k t ↦ w.coeff η) hfg

/-- Reality condition on Dirichlet modal coefficients:
$\hat{f}(-n, q) = \overline{\hat{f}(n, q)}$. -/
def IsRealValued (f : DirichletStripSobolev k s) : Prop :=
  ∀ (n : Fin k → ℤ) (q : ℕ+), f.coeff (-n, q) = star (f.coeff (n, q))

theorem isRealValued_def (f : DirichletStripSobolev k s) :
    f.IsRealValued ↔ ∀ (n : Fin k → ℤ) (q : ℕ+), f.coeff (-n, q) = star (f.coeff (n, q)) :=
  Iff.rfl

/-- Squared homogeneous Sobolev seminorm on $X^s(\Omega_k)$:
$\|f\|_{\dot{X}^{s'}}^2 = \sum_{\eta \in \mathcal{I}_k^D} \lambda_\eta^{2 s'} |\hat{f}(\eta)|^2$. -/
noncomputable def homNormSq (s' : ℝ) (f : DirichletStripSobolev k s) : ℝ :=
  ∑' η : StripFourier.DirichletMode k,
    (StripFourier.modeFreqSq η.1 η.2.1) ^ s' * ‖f.coeff η‖ ^ 2

theorem homNormSq_def (s' : ℝ) (f : DirichletStripSobolev k s) :
    homNormSq s' f = ∑' η : StripFourier.DirichletMode k,
      (StripFourier.modeFreqSq η.1 η.2.1) ^ s' * ‖f.coeff η‖ ^ 2 := by rfl

/-- Homogeneous Sobolev seminorm $\|f\|_{\dot{X}^{s'}} = \sqrt{\|f\|_{\dot{X}^{s'}}^2}$. -/
noncomputable def homNorm (s' : ℝ) (f : DirichletStripSobolev k s) : ℝ :=
  Real.sqrt (homNormSq s' f)

theorem homNorm_def (s' : ℝ) (f : DirichletStripSobolev k s) :
    homNorm s' f = Real.sqrt (homNormSq s' f) := by rfl

theorem homNormSq_nonneg (s' : ℝ) (f : DirichletStripSobolev k s) : 0 ≤ homNormSq s' f := by
  rw [homNormSq_def]
  exact tsum_nonneg fun η ↦
    mul_nonneg (Real.rpow_nonneg (StripFourier.modeFreqSq_nonneg η.1 η.2.1) s') (sq_nonneg _)

theorem homNorm_nonneg (s' : ℝ) (f : DirichletStripSobolev k s) : 0 ≤ homNorm s' f := by
  rw [homNorm_def]; exact Real.sqrt_nonneg _

theorem homNormSq_le_norm_sq {s' : ℝ} (hs' : 0 ≤ s') (hss' : s' ≤ s)
    (f : DirichletStripSobolev k s) : homNormSq s' f ≤ ‖f‖ ^ 2 := by
  rw [homNormSq_def, norm_sq_eq_tsum]
  have hterm : ∀ η : StripFourier.DirichletMode k,
      (StripFourier.modeFreqSq η.1 η.2.1) ^ s' * ‖f.coeff η‖ ^ 2 ≤
        (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ s * ‖f.coeff η‖ ^ 2 := fun η ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (Real.rpow_le_rpow (StripFourier.modeFreqSq_nonneg _ _)
      (le_add_of_nonneg_left zero_le_one) hs').trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_modeFreqSq _ _) hss')
  have hsum_rhs := (hasSum_norm_sq f).summable
  have hsum_lhs : Summable (fun η : StripFourier.DirichletMode k ↦
      (StripFourier.modeFreqSq η.1 η.2.1) ^ s' * ‖f.coeff η‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun η ↦ mul_nonneg (Real.rpow_nonneg (StripFourier.modeFreqSq_nonneg _ _) _) (sq_nonneg _))
      hterm hsum_rhs
  exact hsum_lhs.tsum_le_tsum hterm hsum_rhs

end DirichletStripSobolev

/-! ### Section 3: Neumann Strip Sobolev Space $Y^s(\Omega_k)$ -/

/-- The Neumann strip Sobolev space $Y^s(\Omega_k)$ of real order $s \in \mathbb{R}$,
represented by Neumann modal coefficient sequences with finite weighted $\ell^2$ norm. -/
@[ext]
structure NeumannStripSobolev (k : ℕ) (s : ℝ) where
  /-- The Neumann modal coefficient at $\eta = (n, q) \in \mathbb{Z}^k \times \mathbb{N}$. -/
  coeff : StripFourier.NeumannMode k → ℂ
  /-- Square-summability of the Sobolev- and $L^2$-weighted modal coefficients. -/
  mem_l2 : Memℓp (fun η ↦ (neumannNormWeight s η : ℂ) * coeff η) 2

namespace NeumannStripSobolev

variable {k : ℕ} {s t : ℝ}

theorem coeff_injective : Function.Injective (NeumannStripSobolev.coeff (k := k) (s := s)) :=
  fun _ _ ↦ NeumannStripSobolev.ext

instance : Zero (NeumannStripSobolev k s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, mul_zero]; exact zero_memℓp⟩⟩

instance : Add (NeumannStripSobolev k s) :=
  ⟨fun f g ↦ ⟨f.coeff + g.coeff, by convert f.mem_l2.add g.mem_l2 using 1; ext η; simp [mul_add]⟩⟩

instance : Neg (NeumannStripSobolev k s) :=
  ⟨fun f ↦ ⟨-f.coeff, by convert f.mem_l2.neg using 1; ext η; simp⟩⟩

instance : Sub (NeumannStripSobolev k s) :=
  ⟨fun f g ↦ ⟨f.coeff - g.coeff, by convert f.mem_l2.sub g.mem_l2 using 1; ext η; simp [mul_sub]⟩⟩

instance : SMul ℂ (NeumannStripSobolev k s) :=
  ⟨fun c f ↦ ⟨c • f.coeff, by
    convert f.mem_l2.const_smul c using 1; ext η; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩⟩

instance : SMul ℕ (NeumannStripSobolev k s) := ⟨fun n f ↦ (n : ℂ) • f⟩

instance : SMul ℤ (NeumannStripSobolev k s) := ⟨fun n f ↦ (n : ℂ) • f⟩

@[simp] theorem zero_coeff (η : StripFourier.NeumannMode k) :
    (0 : NeumannStripSobolev k s).coeff η = 0 := by rfl

@[simp] theorem add_coeff (f g : NeumannStripSobolev k s) (η : StripFourier.NeumannMode k) :
    (f + g).coeff η = f.coeff η + g.coeff η := by rfl

@[simp] theorem neg_coeff (f : NeumannStripSobolev k s) (η : StripFourier.NeumannMode k) :
    (-f).coeff η = -f.coeff η := by rfl

@[simp] theorem sub_coeff (f g : NeumannStripSobolev k s) (η : StripFourier.NeumannMode k) :
    (f - g).coeff η = f.coeff η - g.coeff η := by rfl

@[simp] theorem smul_coeff (c : ℂ) (f : NeumannStripSobolev k s)
    (η : StripFourier.NeumannMode k) : (c • f).coeff η = c * f.coeff η := by rfl

instance : AddCommGroup (NeumannStripSobolev k s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance : Module ℂ (NeumannStripSobolev k s) :=
  coeff_injective.module ℂ ⟨⟨NeumannStripSobolev.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Weighted sequence map $Y^s(\Omega_k) \to \ell^2(\mathcal{I}_k^N, \mathbb{C})$. -/
noncomputable def toℓ2 (g : NeumannStripSobolev k s) :
    lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2 :=
  ⟨fun η ↦ (neumannNormWeight s η : ℂ) * g.coeff η, g.mem_l2⟩

theorem toℓ2_def (g : NeumannStripSobolev k s) :
    toℓ2 g = ⟨fun η ↦ (neumannNormWeight s η : ℂ) * g.coeff η, g.mem_l2⟩ := by rfl

@[simp] theorem toℓ2_apply (g : NeumannStripSobolev k s) (η : StripFourier.NeumannMode k) :
    toℓ2 g η = (neumannNormWeight s η : ℂ) * g.coeff η := by rfl

/-- Inverse of `toℓ2`, dividing each $\ell^2$ entry by `neumannNormWeight s η`. -/
noncomputable def ofℓ2 (x : lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2) :
    NeumannStripSobolev k s where
  coeff η := ((neumannNormWeight s η)⁻¹ : ℂ) * x η
  mem_l2 := by
    convert lp.memℓp x using 1
    ext η
    simp only [← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (neumannNormWeight_pos s η).ne'), one_mul]

theorem ofℓ2_def (x : lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2) :
    (ofℓ2 (k := k) (s := s) x).coeff = fun η ↦ ((neumannNormWeight s η)⁻¹ : ℂ) * x η := by rfl

@[simp] theorem ofℓ2_coeff (x : lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2)
    (η : StripFourier.NeumannMode k) :
    (ofℓ2 (k := k) (s := s) x).coeff η = ((neumannNormWeight s η)⁻¹ : ℂ) * x η := by rfl

/-- Linear equivalence between $Y^s(\Omega_k)$ and $\ell^2(\mathcal{I}_k^N, \mathbb{C})$. -/
noncomputable def toℓ2Equiv :
    NeumannStripSobolev k s ≃ₗ[ℂ] lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2 where
  toFun := toℓ2
  map_add' _ _ := by ext η; simp [mul_add]
  map_smul' _ _ := by ext η; simp [mul_left_comm]
  invFun := ofℓ2
  left_inv g := by
    ext η; simp only [ofℓ2_coeff, toℓ2_apply, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (neumannNormWeight_pos s η).ne'), one_mul]
  right_inv x := by
    ext η; simp only [toℓ2_apply, ofℓ2_coeff, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (neumannNormWeight_pos s η).ne'), one_mul]

@[simp] theorem toℓ2Equiv_apply (g : NeumannStripSobolev k s) : toℓ2Equiv g = toℓ2 g := by rfl

@[simp] theorem toℓ2Equiv_symm_apply (x : lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2) :
    (toℓ2Equiv (k := k) (s := s)).symm x = ofℓ2 x := by rfl

noncomputable instance : NormedAddCommGroup (NeumannStripSobolev k s) :=
  NormedAddCommGroup.induced _ _
    (toℓ2Equiv : NeumannStripSobolev k s ≃ₗ[ℂ] _) toℓ2Equiv.injective

noncomputable instance : NormedSpace ℂ (NeumannStripSobolev k s) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : NeumannStripSobolev k s ≃ₗ[ℂ] _)

noncomputable instance : InnerProductSpace ℂ (NeumannStripSobolev k s) :=
  InnerProductSpace.induced (toℓ2Equiv : NeumannStripSobolev k s ≃ₗ[ℂ] _)

@[simp] theorem norm_toℓ2 (g : NeumannStripSobolev k s) : ‖toℓ2 g‖ = ‖g‖ := by rfl

@[simp] theorem inner_toℓ2 (f g : NeumannStripSobolev k s) :
    ⟪toℓ2 f, toℓ2 g⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

/-- Isometric linear equivalence $Y^s(\Omega_k) \simeq_{\mathrm{li}} \ell^2(\mathcal{I}_k^N)$. -/
noncomputable def toℓ2ₗᵢ :
    NeumannStripSobolev k s ≃ₗᵢ[ℂ] lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2 :=
  { toℓ2Equiv with norm_map' := norm_toℓ2 }

@[simp] theorem toℓ2ₗᵢ_apply (g : NeumannStripSobolev k s) : toℓ2ₗᵢ g = toℓ2 g := by rfl

@[simp] theorem toℓ2ₗᵢ_symm_apply (x : lp (fun _ : StripFourier.NeumannMode k ↦ ℂ) 2) :
    (toℓ2ₗᵢ (k := k) (s := s)).symm x = ofℓ2 x := by rfl

instance : CompleteSpace (NeumannStripSobolev k s) :=
  (toℓ2ₗᵢ (k := k) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Parseval identity in terms of `neumannNormWeight`. -/
theorem hasSum_sq_weight_mul_norm (g : NeumannStripSobolev k s) :
    HasSum (fun η ↦ (neumannNormWeight s η * ‖g.coeff η‖) ^ 2) (‖g‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 g)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul,
    norm_neumannNormWeight, norm_toℓ2] using h

/-- Parseval identity for the squared norm on $Y^s(\Omega_k)$. -/
theorem hasSum_norm_sq (g : NeumannStripSobolev k s) :
    HasSum (fun η : StripFourier.NeumannMode k ↦
      StripFourier.neumannWeight η.2 * (1 + StripFourier.modeFreqSq η.1 η.2) ^ s *
        ‖g.coeff η‖ ^ 2) (‖g‖ ^ 2) := by
  convert hasSum_sq_weight_mul_norm g using 2 with η
  rw [mul_pow, neumannNormWeight_sq]

/-- Explicit series formula for $\|g\|_{Y^s}^2$. -/
theorem norm_sq_eq_tsum (g : NeumannStripSobolev k s) :
    ‖g‖ ^ 2 = ∑' η : StripFourier.NeumannMode k,
      StripFourier.neumannWeight η.2 * (1 + StripFourier.modeFreqSq η.1 η.2) ^ s *
        ‖g.coeff η‖ ^ 2 :=
  (hasSum_norm_sq g).tsum_eq.symm

/-- Parseval identity for the inner product on $Y^s(\Omega_k)$. -/
theorem hasSum_inner (f g : NeumannStripSobolev k s) :
    HasSum (fun η : StripFourier.NeumannMode k ↦
      ((StripFourier.neumannWeight η.2 * (1 + StripFourier.modeFreqSq η.1 η.2) ^ s : ℝ) : ℂ) *
        starRingEnd ℂ (f.coeff η) * g.coeff η) ⟪f, g⟫_ℂ := by
  rw [← inner_toℓ2 f g]
  convert lp.hasSum_inner (toℓ2 f) (toℓ2 g) using 1
  ext η
  rw [toℓ2_apply, toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    ← neumannNormWeight_sq, Complex.ofReal_pow]
  ring

theorem norm_coeff_le (g : NeumannStripSobolev k s) (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η * ‖g.coeff η‖ ≤ ‖g‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2 g) η
  simpa only [toℓ2_apply, norm_mul, norm_neumannNormWeight, norm_toℓ2] using h

/-- Norm comparison on $Y^s(\Omega_k)$ from a uniform modewise bound. -/
theorem norm_le_of_forall_le {f : NeumannStripSobolev k s}
    {g : NeumannStripSobolev k t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η, neumannNormWeight t η * ‖g.coeff η‖ ≤
      C * (neumannNormWeight s η * ‖f.coeff η‖)) : ‖g‖ ≤ C * ‖f‖ := by
  have hle : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun η ↦ ?_) (hasSum_sq_weight_mul_norm g)
      ((hasSum_sq_weight_mul_norm f).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (neumannNormWeight_nonneg t η) (norm_nonneg _)) (h η) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- Weighted $\ell^2$ membership on Neumann modes from a uniform modewise bound. -/
theorem mem_l2_of_forall_le {f : NeumannStripSobolev k s}
    {c : StripFourier.NeumannMode k → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η, neumannNormWeight t η * ‖c η‖ ≤
      C * (neumannNormWeight s η * ‖f.coeff η‖)) :
    Memℓp (fun η ↦ (neumannNormWeight t η : ℂ) * c η) 2 := by
  refine (f.mem_l2.const_smul C).mono' fun η ↦ ?_
  rw [Pi.smul_apply, norm_mul, norm_neumannNormWeight, norm_smul, norm_mul,
    norm_neumannNormWeight, Real.norm_of_nonneg hC]
  exact h η

private theorem weight_mul_piSingle (s : ℝ) (η μ : StripFourier.NeumannMode k) (c : ℂ) :
    (neumannNormWeight s μ : ℂ) * Pi.single (M := fun _ : StripFourier.NeumannMode k ↦ ℂ) η c μ =
      lp.single (E := fun _ : StripFourier.NeumannMode k ↦ ℂ) 2 η
        ((neumannNormWeight s η : ℂ) * c) μ := by
  rcases eq_or_ne μ η with rfl | hμ <;> simp [*]

/-- Single-mode element of $Y^s(\Omega_k)$ supported at Neumann mode $\eta$ with amplitude $c$. -/
noncomputable def single (η : StripFourier.NeumannMode k) (c : ℂ) :
    NeumannStripSobolev k s where
  coeff := Pi.single η c
  mem_l2 := by
    convert lp.memℓp (lp.single (E := fun _ : StripFourier.NeumannMode k ↦ ℂ) 2 η
      ((neumannNormWeight s η : ℂ) * c)) using 1
    exact funext fun μ ↦ weight_mul_piSingle s η μ c

theorem single_def (η : StripFourier.NeumannMode k) (c : ℂ) :
    (single (k := k) (s := s) η c).coeff = Pi.single η c := by rfl

@[simp] theorem single_coeff (η μ : StripFourier.NeumannMode k) (c : ℂ) :
    (single (k := k) (s := s) η c).coeff μ = if μ = η then c else 0 := by
  simp [single_def, Pi.single_apply]

@[simp] theorem toℓ2_single (η : StripFourier.NeumannMode k) (c : ℂ) :
    toℓ2 (single (k := k) (s := s) η c) =
      lp.single 2 η ((neumannNormWeight s η : ℂ) * c) :=
  lp.ext (funext fun μ ↦ weight_mul_piSingle s η μ c)

@[simp] theorem norm_single (η : StripFourier.NeumannMode k) (c : ℂ) :
    ‖single (k := k) (s := s) η c‖ = neumannNormWeight s η * ‖c‖ := by
  rw [← norm_toℓ2, toℓ2_single, lp.norm_single (by norm_num), norm_mul, norm_neumannNormWeight]

instance : Nontrivial (NeumannStripSobolev k s) :=
  ⟨⟨single (0, 0) 1, 0, fun h ↦ by
    have h0 := congrArg (fun g : NeumannStripSobolev k s ↦ g.coeff (0, 0)) h
    simp at h0⟩⟩

private theorem weight_mul_norm_le_of_le (h : t ≤ s) (g : NeumannStripSobolev k s)
    (η : StripFourier.NeumannMode k) :
    neumannNormWeight t η * ‖g.coeff η‖ ≤ 1 * (neumannNormWeight s η * ‖g.coeff η‖) := by
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (neumannNormWeight_le_of_le h η) (norm_nonneg _)

/-- Continuous embedding $Y^s(\Omega_k) \hookrightarrow Y^t(\Omega_k)$ for $t \le s$. -/
noncomputable def inclusion (h : t ≤ s) :
    NeumannStripSobolev k s →L[ℂ] NeumannStripSobolev k t :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨g.coeff, mem_l2_of_forall_le zero_le_one (weight_mul_norm_le_of_le h g)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ norm_le_of_forall_le zero_le_one (weight_mul_norm_le_of_le h g)

theorem inclusion_def (h : t ≤ s) (g : NeumannStripSobolev k s) :
    (inclusion h g).coeff = g.coeff := by rfl

@[simp] theorem inclusion_coeff (h : t ≤ s) (g : NeumannStripSobolev k s)
    (η : StripFourier.NeumannMode k) : (inclusion h g).coeff η = g.coeff η := by rfl

theorem norm_inclusion_le (h : t ≤ s) (g : NeumannStripSobolev k s) :
    ‖inclusion h g‖ ≤ ‖g‖ := by
  simpa using norm_le_of_forall_le (f := g) (g := inclusion h g) zero_le_one
    (weight_mul_norm_le_of_le h g)

theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (k := k) h) :=
  fun _ _ hfg ↦ NeumannStripSobolev.ext <| funext fun η ↦ by
    simpa only [inclusion_coeff] using
      congrArg (fun w : NeumannStripSobolev k t ↦ w.coeff η) hfg

/-- Reality condition on Neumann modal coefficients:
$\hat{g}(-n, q) = \overline{\hat{g}(n, q)}$. -/
def IsRealValued (g : NeumannStripSobolev k s) : Prop :=
  ∀ (n : Fin k → ℤ) (q : ℕ), g.coeff (-n, q) = star (g.coeff (n, q))

theorem isRealValued_def (g : NeumannStripSobolev k s) :
    g.IsRealValued ↔ ∀ (n : Fin k → ℤ) (q : ℕ), g.coeff (-n, q) = star (g.coeff (n, q)) :=
  Iff.rfl

/-- Squared homogeneous Sobolev seminorm on $Y^s(\Omega_k)$:
$\sum_{\eta \in \mathcal{I}_k^N} w_q \lambda_\eta^{2 s'} |\hat{g}(\eta)|^2$. -/
noncomputable def homNormSq (s' : ℝ) (g : NeumannStripSobolev k s) : ℝ :=
  ∑' η : StripFourier.NeumannMode k,
    StripFourier.neumannWeight η.2 * (StripFourier.modeFreqSq η.1 η.2) ^ s' * ‖g.coeff η‖ ^ 2

theorem homNormSq_def (s' : ℝ) (g : NeumannStripSobolev k s) :
    homNormSq s' g = ∑' η : StripFourier.NeumannMode k,
      StripFourier.neumannWeight η.2 * (StripFourier.modeFreqSq η.1 η.2) ^ s' * ‖g.coeff η‖ ^ 2 :=
  by rfl

/-- Homogeneous Sobolev seminorm $\|g\|_{\dot{Y}^{s'}} = \sqrt{\|g\|_{\dot{Y}^{s'}}^2}$. -/
noncomputable def homNorm (s' : ℝ) (g : NeumannStripSobolev k s) : ℝ :=
  Real.sqrt (homNormSq s' g)

theorem homNorm_def (s' : ℝ) (g : NeumannStripSobolev k s) :
    homNorm s' g = Real.sqrt (homNormSq s' g) := by rfl

theorem homNormSq_nonneg (s' : ℝ) (g : NeumannStripSobolev k s) : 0 ≤ homNormSq s' g := by
  rw [homNormSq_def]
  exact tsum_nonneg fun η ↦ mul_nonneg
    (mul_nonneg (StripFourier.neumannWeight_pos η.2).le
      (Real.rpow_nonneg (StripFourier.modeFreqSq_nonneg η.1 η.2) s'))
    (sq_nonneg _)

theorem homNorm_nonneg (s' : ℝ) (g : NeumannStripSobolev k s) : 0 ≤ homNorm s' g := by
  rw [homNorm_def]; exact Real.sqrt_nonneg _

theorem homNormSq_le_norm_sq {s' : ℝ} (hs' : 0 ≤ s') (hss' : s' ≤ s)
    (g : NeumannStripSobolev k s) : homNormSq s' g ≤ ‖g‖ ^ 2 := by
  rw [homNormSq_def, norm_sq_eq_tsum]
  have hterm : ∀ η : StripFourier.NeumannMode k,
      StripFourier.neumannWeight η.2 * (StripFourier.modeFreqSq η.1 η.2) ^ s' * ‖g.coeff η‖ ^ 2 ≤
        StripFourier.neumannWeight η.2 * (1 + StripFourier.modeFreqSq η.1 η.2) ^ s *
          ‖g.coeff η‖ ^ 2 := fun η ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (StripFourier.neumannWeight_pos η.2).le
    exact (Real.rpow_le_rpow (StripFourier.modeFreqSq_nonneg _ _)
      (le_add_of_nonneg_left zero_le_one) hs').trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_modeFreqSq _ _) hss')
  have hsum_rhs := (hasSum_norm_sq g).summable
  have hsum_lhs : Summable (fun η : StripFourier.NeumannMode k ↦
      StripFourier.neumannWeight η.2 * (StripFourier.modeFreqSq η.1 η.2) ^ s' *
        ‖g.coeff η‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun η ↦ mul_nonneg (mul_nonneg (StripFourier.neumannWeight_pos η.2).le
        (Real.rpow_nonneg (StripFourier.modeFreqSq_nonneg _ _) _)) (sq_nonneg _))
      hterm hsum_rhs
  exact hsum_lhs.tsum_le_tsum hterm hsum_rhs

end NeumannStripSobolev

/-! ### Section 4: Velocity Strip Sobolev Space $\mathbb{X}^s(\Omega_k)$ -/

/-- The velocity strip Sobolev space
$\mathbb{X}^s(\Omega_k) = Y^s(\Omega_k)^k \times X^s(\Omega_k)$. -/
abbrev VelocityStripSobolev (k : ℕ) (s : ℝ) :=
  (Fin k → NeumannStripSobolev k s) × DirichletStripSobolev k s

/-- Modal divergence-free condition for $v = (v_h, v_z) \in \mathbb{X}^s(\Omega_k)$:
$\sum_{j} i \xi_j(n) \hat{v}_{h, j}(n, q) + \omega_q \hat{v}_z(n, q) = 0$. -/
def IsModalDivFree {k : ℕ} {s : ℝ} (v : VelocityStripSobolev k s) : Prop :=
  ∀ (n : Fin k → ℤ) (q : ℕ),
    (∑ j : Fin k, Complex.I * (StripFourier.horizFreq n j : ℂ) * (v.1 j).coeff (n, q)) +
      (if hq : 0 < q then (StripFourier.vertFreq q : ℂ) * v.2.coeff (n, ⟨q, hq⟩) else 0) = 0

theorem isModalDivFree_def {k : ℕ} {s : ℝ} (v : VelocityStripSobolev k s) :
    IsModalDivFree v ↔
      ∀ (n : Fin k → ℤ) (q : ℕ),
        (∑ j : Fin k, Complex.I * (StripFourier.horizFreq n j : ℂ) * (v.1 j).coeff (n, q)) +
          (if hq : 0 < q then (StripFourier.vertFreq q : ℂ) * v.2.coeff (n, ⟨q, hq⟩) else 0) = 0 :=
  Iff.rfl

/-- Zero horizontal mean velocity condition: $\hat{v}_{h, j}(0, 0) = 0$ for all $j$. -/
def HasZeroMeanVelocity {k : ℕ} {s : ℝ} (v : VelocityStripSobolev k s) : Prop :=
  ∀ j : Fin k, (v.1 j).coeff (0, 0) = 0

theorem hasZeroMeanVelocity_def {k : ℕ} {s : ℝ} (v : VelocityStripSobolev k s) :
    HasZeroMeanVelocity v ↔ ∀ j : Fin k, (v.1 j).coeff (0, 0) = 0 :=
  Iff.rfl

/-! ### Section 5: Positive and Negative Carrier Witnesses -/

section Witnesses

/-- Nontrivial real-valued witness in $X^s(\Omega_k)$. -/
theorem DirichletStripSobolev.exists_nonzero_isRealValued (k : ℕ) (s : ℝ) :
    ∃ f : DirichletStripSobolev k s, f ≠ 0 ∧ f.IsRealValued := by
  refine ⟨DirichletStripSobolev.single (0, ⟨1, Nat.one_pos⟩) 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun f : DirichletStripSobolev k s ↦ f.coeff (0, ⟨1, Nat.one_pos⟩)) h
    simp at h0
  · rw [DirichletStripSobolev.isRealValued_def]
    intro n q
    have heq : ((-n, q) = (0, ⟨1, Nat.one_pos⟩)) ↔ ((n, q) = (0, ⟨1, Nat.one_pos⟩)) := by simp
    simp only [DirichletStripSobolev.single_coeff, heq]
    split_ifs <;> simp

/-- Nontrivial real-valued witness in $Y^s(\Omega_k)$. -/
theorem NeumannStripSobolev.exists_nonzero_isRealValued (k : ℕ) (s : ℝ) :
    ∃ g : NeumannStripSobolev k s, g ≠ 0 ∧ g.IsRealValued := by
  refine ⟨NeumannStripSobolev.single (0, 1) 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun g : NeumannStripSobolev k s ↦ g.coeff (0, 1)) h
    simp at h0
  · rw [NeumannStripSobolev.isRealValued_def]
    intro n q
    have heq : ((-n, q) = (0, 1)) ↔ ((n, q) = (0, 1)) := by simp
    simp only [NeumannStripSobolev.single_coeff, heq]
    split_ifs <;> simp

/-- Nontrivial nonzero modally divergence-free, zero-mean velocity witness in
$\mathbb{X}^s(\Omega_1)$. -/
theorem exists_nonzero_divFree_zeroMean_velocity (s : ℝ) :
    ∃ v : VelocityStripSobolev 1 s,
      v ≠ 0 ∧ IsModalDivFree v ∧ HasZeroMeanVelocity v := by
  let n₀ : Fin 1 → ℤ := fun _ ↦ 1
  let q₀ : ℕ+ := ⟨1, Nat.one_pos⟩
  let vh : Fin 1 → NeumannStripSobolev 1 s :=
    fun _ ↦ NeumannStripSobolev.single (n₀, 1) (Complex.I * (StripFourier.vertFreq 1 : ℂ))
  let vz : DirichletStripSobolev 1 s :=
    DirichletStripSobolev.single (n₀, q₀) (StripFourier.horizFreq n₀ 0 : ℂ)
  refine ⟨(vh, vz), ?_, ?_, ?_⟩
  · intro h
    have h2 : vz.coeff (n₀, q₀) = 0 := by
      have hpair := congrArg Prod.snd h
      simpa using congrArg (fun f : DirichletStripSobolev 1 s ↦ f.coeff (n₀, q₀)) hpair
    simp only [vz, DirichletStripSobolev.single_coeff, ↓reduceIte] at h2
    have hfreq : StripFourier.horizFreq n₀ 0 = 2 * Real.pi := by
      simp [n₀, StripFourier.horizFreq_def]
    rw [hfreq] at h2
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero (Complex.ofReal_eq_zero.1 h2)
  · rw [isModalDivFree_def]
    intro n q
    rw [Fin.sum_univ_one]
    by_cases hnq : n = n₀ ∧ q = 1
    · rcases hnq with ⟨rfl, rfl⟩
      simp only [vh, vz, NeumannStripSobolev.single_coeff, DirichletStripSobolev.single_coeff,
        Nat.one_pos, ↓reduceDIte, ↓reduceIte, q₀]
      calc Complex.I * (StripFourier.horizFreq n₀ 0 : ℂ) *
              (Complex.I * (StripFourier.vertFreq 1 : ℂ)) +
            (StripFourier.vertFreq 1 : ℂ) * (StripFourier.horizFreq n₀ 0 : ℂ)
        _ = (Complex.I * Complex.I) * (StripFourier.horizFreq n₀ 0 : ℂ) *
              (StripFourier.vertFreq 1 : ℂ) +
            (StripFourier.vertFreq 1 : ℂ) * (StripFourier.horizFreq n₀ 0 : ℂ) := by ring
        _ = 0 := by rw [Complex.I_mul_I]; ring
    · have hneN : (n, q) ≠ (n₀, 1) := fun h ↦ hnq (Prod.mk.inj h)
      simp only [vh, NeumannStripSobolev.single_coeff, hneN, ↓reduceIte, mul_zero, zero_add]
      split_ifs with hq
      · have hneD : (n, ⟨q, hq⟩) ≠ (n₀, q₀) := fun h ↦ by
          rcases Prod.mk.inj h with ⟨rfl, hq'⟩
          exact hnq ⟨rfl, congrArg Subtype.val hq'⟩
        simp [vz, hneD]
      · rfl
  · rw [hasZeroMeanVelocity_def]
    intro j
    have hne : ((0 : Fin 1 → ℤ), (0 : ℕ)) ≠ (n₀, 1) := fun h ↦ Nat.zero_ne_one (Prod.mk.inj h).2
    simp [vh, hne]

/-- Negative witness showing `IsModalDivFree` is a genuine constraint on
$\mathbb{X}^s(\Omega_1)$. -/
theorem exists_not_modalDivFree_velocity (s : ℝ) :
    ∃ v : VelocityStripSobolev 1 s, ¬IsModalDivFree v := by
  let vz : DirichletStripSobolev 1 s := DirichletStripSobolev.single (0, ⟨1, Nat.one_pos⟩) 1
  refine ⟨(0, vz), fun hdiv ↦ ?_⟩
  rw [isModalDivFree_def] at hdiv
  have h := hdiv 0 1
  simp only [Pi.zero_apply, NeumannStripSobolev.zero_coeff, mul_zero, Finset.sum_const_zero,
    zero_add, Nat.one_pos, ↓reduceDIte, vz, DirichletStripSobolev.single_coeff, ↓reduceIte,
    mul_one] at h
  exact (StripFourier.vertFreq_pos Nat.one_pos).ne' (Complex.ofReal_eq_zero.1 h)

/-- Negative witness showing `HasZeroMeanVelocity` is independent of `IsModalDivFree` on
$\mathbb{X}^s(\Omega_1)$. -/
theorem exists_not_zeroMean_velocity (s : ℝ) :
    ∃ v : VelocityStripSobolev 1 s, IsModalDivFree v ∧ ¬HasZeroMeanVelocity v := by
  let vh : Fin 1 → NeumannStripSobolev 1 s := fun _ ↦ NeumannStripSobolev.single (0, 0) 1
  refine ⟨(vh, 0), ?_, ?_⟩
  · rw [isModalDivFree_def]
    intro n q
    rw [Fin.sum_univ_one]
    by_cases hnq : (n, q) = (0, 0)
    · rcases Prod.mk.inj hnq with ⟨rfl, rfl⟩
      simp [vh, StripFourier.horizFreq_zero]
    · simp [vh, hnq]
  · rw [hasZeroMeanVelocity_def]
    intro hzm
    have h0 := hzm 0
    simp [vh] at h0

end Witnesses

end PeriodicStrip
