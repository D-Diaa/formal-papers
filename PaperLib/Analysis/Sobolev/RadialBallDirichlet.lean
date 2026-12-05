/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RadialBallDirichlet

/-!
# Radial Dirichlet Sobolev Scale and Littlewood--Paley Projectors on Three-Balls

This module constructs the radial Dirichlet Sobolev Hilbert scale $H^s_{\mathrm{rad}}(B_a)$
(`MeasureTheory.RadialBallSobolev a s`) associated with the orthonormal radial Dirichlet basis
$\{e_{a, k+1}\}_{k \in \mathbb{N}}$ from `PaperLib.Analysis.PDE.RadialBallDirichlet`, equipped
with Japanese-bracket frequency weights $\langle n\pi / a_+ \rangle^s$ (specializing at $a = \pi$ to
$\langle n \rangle^s$), isometric $\ell^2(\mathbb{N}; \mathbb{C})$ equivalence, continuous Sobolev
inclusions, finite-rank Dirichlet spectral projectors $\Pi_N$, and dyadic Littlewood--Paley
projectors $\mathbf{P}_N = \Pi_N - \Pi_{\lfloor N / 2 \rfloor}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.radialBallFreqWeight`, `MeasureTheory.radialBallFreqWeight_pi`,
  `MeasureTheory.radialBallFreqWeight_mono`
* `MeasureTheory.RadialBallSobolev`, `MeasureTheory.RadialBallSobolev.modeCoeff`,
  `MeasureTheory.RadialBallSobolev.toℓ2`, `MeasureTheory.RadialBallSobolev.toℓ2ₗᵢ`,
  `MeasureTheory.RadialBallSobolev.single`, `MeasureTheory.RadialBallSobolev.hasSum_single`,
  `MeasureTheory.RadialBallSobolev.hasSum_norm_sq`,
  `MeasureTheory.RadialBallSobolev.norm_sq_eq_tsum`
* `MeasureTheory.RadialBallSobolev.inclusion`, `MeasureTheory.RadialBallSobolev.spectralProj`,
  `MeasureTheory.RadialBallSobolev.dyadicProj`,
  `MeasureTheory.RadialBallSobolev.sum_dyadicProj_pow_two`
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal

/-- Radial Dirichlet Sobolev weight $\langle n\pi / a_+ \rangle^s$ on mode index $n \in \mathbb{N}$
(specializing at $a = \pi$ to $\langle n \rangle^s$). -/
@[expose] def radialBallFreqWeight (a s : ℝ) (n : ℕ) : ℝ :=
  japBracket ((n : ℝ) * Real.pi / posScale a) ^ s

/-- Unfolding formula for `MeasureTheory.radialBallFreqWeight`. -/
theorem radialBallFreqWeight_def (a s : ℝ) (n : ℕ) :
    radialBallFreqWeight a s n = japBracket ((n : ℝ) * Real.pi / posScale a) ^ s := rfl

/-- At radius $a = \pi$, `radialBallFreqWeight π s n = japBracket n ^ s`. -/
@[simp, grind =]
theorem radialBallFreqWeight_pi (s : ℝ) (n : ℕ) :
    radialBallFreqWeight Real.pi s n = japBracket (n : ℝ) ^ s := by
  rw [radialBallFreqWeight_def, posScale_of_pos Real.pi_pos,
    mul_div_cancel_right₀ _ Real.pi_pos.ne']

/-- Positivity of `radialBallFreqWeight`. -/
theorem radialBallFreqWeight_pos (a s : ℝ) (n : ℕ) : 0 < radialBallFreqWeight a s n :=
  japBracket_rpow_pos _ _

/-- Nonnegativity of `radialBallFreqWeight`. -/
theorem radialBallFreqWeight_nonneg (a s : ℝ) (n : ℕ) : 0 ≤ radialBallFreqWeight a s n :=
  (radialBallFreqWeight_pos a s n).le

/-- Monotonicity of `radialBallFreqWeight` in the regularity exponent $s$. -/
theorem radialBallFreqWeight_mono (a : ℝ) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    radialBallFreqWeight a s n ≤ radialBallFreqWeight a t n :=
  japBracket_rpow_mono _ hst

/-- Exponent additivity for `radialBallFreqWeight`. -/
theorem radialBallFreqWeight_add_exp (a s t : ℝ) (n : ℕ) :
    radialBallFreqWeight a (s + t) n =
      radialBallFreqWeight a s n * radialBallFreqWeight a t n :=
  Real.rpow_add (japBracket_pos _) s t

private theorem radialBallFreqWeight_sq (a s : ℝ) (n : ℕ) :
    radialBallFreqWeight a s n ^ 2 = radialBallFreqWeight a (2 * s) n := by
  rw [sq, ← radialBallFreqWeight_add_exp, show s + s = 2 * s by ring]

/-- Radial Dirichlet Sobolev space $H^s_{\mathrm{rad}}(B_{a_+})$ represented in the orthonormal
basis $\{e_{a, k+1}\}_{k \in \mathbb{N}}$ (`coeff k` is the coefficient of $e_{a, k+1}$, i.e. mode
$n = k + 1 \ge 1$). -/
@[ext]
structure RadialBallSobolev (a s : ℝ) where
  /-- Mode coefficient sequence indexed by $k \in \mathbb{N}$ corresponding to eigenmode
  $e_{a, k+1}$ (frequency $n = k + 1 \ge 1$). -/
  coeff : ℕ → ℂ
  /-- Square-summability of the Sobolev-weighted mode coefficients. -/
  memℓ2 : Memℓp (fun k : ℕ ↦ (radialBallFreqWeight a s (k + 1) : ℝ) • coeff k) 2

namespace RadialBallSobolev

variable {a s t : ℝ}

/-- Injectivity of `RadialBallSobolev.coeff`. -/
theorem coeff_injective : Function.Injective (coeff : RadialBallSobolev a s → ℕ → ℂ) :=
  fun _ _ ↦ RadialBallSobolev.ext

/-- Mode-indexed coefficient $\hat u(n)$ for $n \in \mathbb{N}$ (vanishing at $n = 0$ and equal to
`u.coeff (n - 1)` for $n \ge 1$). -/
@[expose] def modeCoeff (u : RadialBallSobolev a s) (n : ℕ) : ℂ :=
  if n = 0 then 0 else u.coeff (n - 1)

/-- Mode $0$ coefficient vanishes. -/
@[simp, grind =]
theorem modeCoeff_zero (u : RadialBallSobolev a s) : u.modeCoeff 0 = 0 := rfl

/-- Mode $k + 1$ coefficient equals `u.coeff k`. -/
@[simp, grind =]
theorem modeCoeff_succ (u : RadialBallSobolev a s) (k : ℕ) :
    u.modeCoeff (k + 1) = u.coeff k := rfl

instance instZero : Zero (RadialBallSobolev a s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

instance instAdd : Add (RadialBallSobolev a s) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
    convert u.memℓ2.add v.memℓ2 using 1; ext k; simp [smul_add]⟩⟩

instance instNeg : Neg (RadialBallSobolev a s) :=
  ⟨fun u ↦ ⟨-u.coeff, by convert u.memℓ2.neg using 1; ext k; simp⟩⟩

instance instSub : Sub (RadialBallSobolev a s) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
    convert u.memℓ2.sub v.memℓ2 using 1; ext k; simp [smul_sub]⟩⟩

instance instSMulComplex : SMul ℂ (RadialBallSobolev a s) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by
    convert u.memℓ2.const_smul c using 1
    ext k; simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring⟩⟩

instance instSMulNat : SMul ℕ (RadialBallSobolev a s) := ⟨fun n u ↦ (n : ℂ) • u⟩

instance instSMulInt : SMul ℤ (RadialBallSobolev a s) := ⟨fun z u ↦ (z : ℂ) • u⟩

@[simp] theorem coeff_zero : (0 : RadialBallSobolev a s).coeff = 0 := rfl

@[simp] theorem coeff_add (u v : RadialBallSobolev a s) : (u + v).coeff = u.coeff + v.coeff := rfl

@[simp] theorem coeff_neg (u : RadialBallSobolev a s) : (-u).coeff = -u.coeff := rfl

@[simp] theorem coeff_sub (u v : RadialBallSobolev a s) : (u - v).coeff = u.coeff - v.coeff := rfl

@[simp] theorem coeff_smul (c : ℂ) (u : RadialBallSobolev a s) : (c • u).coeff = c • u.coeff := rfl

instance instAddCommGroup : AddCommGroup (RadialBallSobolev a s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance instModuleComplex : Module ℂ (RadialBallSobolev a s) :=
  coeff_injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Construct an element of `RadialBallSobolev a s` from a weighted $\ell^2(\mathbb{N}; \mathbb{C})$
sequence. -/
@[expose] def ofℓ2 (w : lp (fun _ : ℕ ↦ ℂ) 2) : RadialBallSobolev a s where
  coeff k := (radialBallFreqWeight a s (k + 1))⁻¹ • w k
  memℓ2 := by
    convert lp.memℓp w using 1; ext k
    change radialBallFreqWeight a s (k + 1) • (radialBallFreqWeight a s (k + 1))⁻¹ • w k = w k
    rw [smul_smul, mul_inv_cancel₀ (radialBallFreqWeight_pos a s (k + 1)).ne', one_smul]

/-- Canonical $\mathbb{C}$-linear equivalence between `RadialBallSobolev a s` and
$\ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] def toℓ2 : RadialBallSobolev a s ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ (radialBallFreqWeight a s (k + 1) : ℝ) • u.coeff k, u.memℓ2⟩
  map_add' _ _ := by ext k; exact smul_add _ _ _
  map_smul' c u := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, coeff_smul, smul_eq_mul,
      Complex.real_smul]; ring
  invFun := ofℓ2
  left_inv u := by
    ext k
    change (radialBallFreqWeight a s (k + 1))⁻¹ • radialBallFreqWeight a s (k + 1) • u.coeff k =
      u.coeff k
    rw [smul_smul, inv_mul_cancel₀ (radialBallFreqWeight_pos a s (k + 1)).ne', one_smul]
  right_inv w := by
    ext k
    change radialBallFreqWeight a s (k + 1) • (radialBallFreqWeight a s (k + 1))⁻¹ • w k = w k
    rw [smul_smul, mul_inv_cancel₀ (radialBallFreqWeight_pos a s (k + 1)).ne', one_smul]

@[simp] theorem toℓ2_apply (u : RadialBallSobolev a s) (k : ℕ) :
    toℓ2 u k = (radialBallFreqWeight a s (k + 1) : ℝ) • u.coeff k := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (RadialBallSobolev a s) :=
  NormedAddCommGroup.induced _ _ (toℓ2 : RadialBallSobolev a s ≃ₗ[ℂ] _) toℓ2.injective

@[simp] theorem norm_toℓ2 (u : RadialBallSobolev a s) : ‖toℓ2 u‖ = ‖u‖ := rfl

instance instNormedSpace : NormedSpace ℂ (RadialBallSobolev a s) :=
  NormedSpace.induced ℂ _ _ (toℓ2 : RadialBallSobolev a s ≃ₗ[ℂ] _)

instance instInnerProductSpace : InnerProductSpace ℂ (RadialBallSobolev a s) :=
  InnerProductSpace.induced (toℓ2 : RadialBallSobolev a s ≃ₗ[ℂ] _)

/-- Canonical $\mathbb{C}$-linear isometric equivalence `RadialBallSobolev a s ≃ₗᵢ[ℂ] ℓ²(ℕ; ℂ)`. -/
@[expose] def toℓ2ₗᵢ : RadialBallSobolev a s ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  { toℓ2 with norm_map' := fun _ ↦ rfl }

instance instCompleteSpace : CompleteSpace (RadialBallSobolev a s) :=
  (toℓ2ₗᵢ (a := a) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

instance instMeasurableSpace : MeasurableSpace (RadialBallSobolev a s) :=
  borel (RadialBallSobolev a s)

instance instBorelSpace : BorelSpace (RadialBallSobolev a s) := ⟨rfl⟩

private theorem weight_smul_piSingle (k m : ℕ) (c : ℂ) :
    (radialBallFreqWeight a s (m + 1) : ℝ) • Pi.single (M := fun _ : ℕ ↦ ℂ) k c m =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k ((radialBallFreqWeight a s (k + 1) : ℝ) • c) m := by
  by_cases hm : m = k <;> simp [hm]

private theorem memℓ2_single (k : ℕ) (c : ℂ) :
    Memℓp (fun m : ℕ ↦ (radialBallFreqWeight a s (m + 1) : ℝ) •
      Pi.single (M := fun _ : ℕ ↦ ℂ) k c m) 2 := by
  convert lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k
    ((radialBallFreqWeight a s (k + 1) : ℝ) • c)) using 1
  exact funext fun m ↦ weight_smul_piSingle k m c

/-- Continuous $\mathbb{C}$-linear embedding of the $k$-th mode monomial into
`RadialBallSobolev a s`. -/
def single (k : ℕ) : ℂ →L[ℂ] RadialBallSobolev a s :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨Pi.single k c, memℓ2_single k c⟩
      map_add' := fun x y ↦ RadialBallSobolev.ext (Pi.single_add (f := fun _ : ℕ ↦ ℂ) k x y)
      map_smul' := fun r x ↦ RadialBallSobolev.ext (Pi.single_smul' k r x) }
    (radialBallFreqWeight a s (k + 1)) fun c ↦ by
      have h : toℓ2 (⟨Pi.single k c, memℓ2_single k c⟩ : RadialBallSobolev a s) =
          lp.single 2 k ((radialBallFreqWeight a s (k + 1) : ℝ) • c) :=
        lp.ext (funext fun m ↦ weight_smul_piSingle k m c)
      change ‖toℓ2 (⟨Pi.single k c, memℓ2_single k c⟩ : RadialBallSobolev a s)‖ ≤ _
      rw [h, lp.norm_single (by norm_num), norm_smul,
        Real.norm_of_nonneg (radialBallFreqWeight_nonneg a s (k + 1))]

@[simp]
theorem coeff_single (k : ℕ) (c : ℂ) :
    (single (a := a) (s := s) k c).coeff = Pi.single k c := by rfl

/-- Unconditional mode expansion $u = \sum_{k=0}^\infty \mathrm{single}_k(u_k)$ in
`RadialBallSobolev a s`. -/
theorem hasSum_single (u : RadialBallSobolev a s) :
    HasSum (fun k : ℕ ↦ single k (u.coeff k)) u := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 u)).mapL
    ((toℓ2ₗᵢ (a := a) (s := s)).symm.toContinuousLinearEquiv : _ →L[ℂ] RadialBallSobolev a s)
  convert h using 1
  · funext k; apply toℓ2.injective
    have hs : toℓ2 (single (a := a) (s := s) k (u.coeff k)) =
        lp.single 2 k ((radialBallFreqWeight a s (k + 1) : ℝ) • u.coeff k) :=
      lp.ext (funext fun m ↦ weight_smul_piSingle k m (u.coeff k))
    rw [hs]; exact (toℓ2.apply_symm_apply _).symm
  · exact (toℓ2.symm_apply_apply u).symm

private theorem hasSum_sq_weight_mul_norm (u : RadialBallSobolev a s) :
    HasSum (fun k : ℕ ↦ (radialBallFreqWeight a s (k + 1) * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_toℓ2] at h
  convert h using 2 with k
  rw [toℓ2_apply, norm_smul, Real.norm_of_nonneg (radialBallFreqWeight_nonneg a s (k + 1))]

/-- `HasSum` identity for the squared norm on `RadialBallSobolev a s`. -/
theorem hasSum_norm_sq (u : RadialBallSobolev a s) :
    HasSum (fun k : ℕ ↦ radialBallFreqWeight a (2 * s) (k + 1) * ‖u.coeff k‖ ^ 2)
      (‖u‖ ^ 2) := by
  convert hasSum_sq_weight_mul_norm u using 2 with k
  rw [mul_pow, radialBallFreqWeight_sq]

/-- Squared Sobolev norm equals $\sum'_{k : \mathbb{N}} \langle (k+1)\pi/a_+ \rangle^{2s}
\|u_k\|^2$. -/
theorem norm_sq_eq_tsum (u : RadialBallSobolev a s) :
    ‖u‖ ^ 2 = ∑' k : ℕ, radialBallFreqWeight a (2 * s) (k + 1) * ‖u.coeff k‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

private theorem norm_le_of_forall_le {s₁ s₂ : ℝ} {u : RadialBallSobolev a s₁}
    {v : RadialBallSobolev a s₂} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, radialBallFreqWeight a s₂ (k + 1) * ‖v.coeff k‖ ≤
      C * (radialBallFreqWeight a s₁ (k + 1) * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  refine hasSum_le (fun k ↦ ?_) (hasSum_sq_weight_mul_norm v)
    ((hasSum_sq_weight_mul_norm u).mul_left (C ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (radialBallFreqWeight_nonneg _ _ _) (norm_nonneg _)) (h k) 2

private theorem memℓ2_of_forall_le {s₁ s₂ : ℝ} {u : RadialBallSobolev a s₁} {c : ℕ → ℂ}
    {C : ℝ} (h : ∀ k : ℕ, radialBallFreqWeight a s₂ (k + 1) * ‖c k‖ ≤
      C * (radialBallFreqWeight a s₁ (k + 1) * ‖u.coeff k‖)) :
    Memℓp (fun k : ℕ ↦ (radialBallFreqWeight a s₂ (k + 1) : ℝ) • c k) 2 := by
  refine (u.memℓ2.const_smul C).mono' fun k ↦ ?_
  change ‖(radialBallFreqWeight a s₂ (k + 1) : ℝ) • c k‖ ≤
    ‖C • ((radialBallFreqWeight a s₁ (k + 1) : ℝ) • u.coeff k)‖
  rw [norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (radialBallFreqWeight_nonneg _ _ _),
    Real.norm_of_nonneg (radialBallFreqWeight_nonneg _ _ _), Real.norm_eq_abs]
  exact (h k).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (radialBallFreqWeight_nonneg _ _ _) (norm_nonneg _)))

private theorem weight_mul_le_of_le (hst : s ≤ t) (u : RadialBallSobolev a t) (k : ℕ) :
    radialBallFreqWeight a s (k + 1) * ‖u.coeff k‖ ≤
      1 * (radialBallFreqWeight a t (k + 1) * ‖u.coeff k‖) := by
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (radialBallFreqWeight_mono a hst (k + 1)) (norm_nonneg _)

/-- Continuous Sobolev inclusion $H^t_{\mathrm{rad}}(B_{a_+}) \hookrightarrow
H^s_{\mathrm{rad}}(B_{a_+})$ for $s \le t$ (operator norm $\le 1$). -/
def inclusion (hst : s ≤ t) : RadialBallSobolev a t →L[ℂ] RadialBallSobolev a s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, memℓ2_of_forall_le (weight_mul_le_of_le hst u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (weight_mul_le_of_le hst u)

@[simp]
theorem coeff_inclusion (hst : s ≤ t) (u : RadialBallSobolev a t) :
    (inclusion hst u).coeff = u.coeff := by rfl

private def cutoffBound (a s t : ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
    fun k ↦ radialBallFreqWeight a (t - s) (k + 1)

private theorem cutoffBound_nonneg (a s t : ℝ) (N : ℕ) : 0 ≤ cutoffBound a s t N :=
  le_trans (radialBallFreqWeight_nonneg a (t - s) 1)
    (Finset.le_sup' (f := fun k ↦ radialBallFreqWeight a (t - s) (k + 1))
      (Finset.mem_range.2 (Nat.zero_lt_succ N)))

private theorem weight_cutoff_le (N : ℕ) (u : RadialBallSobolev a s) (k : ℕ) :
    radialBallFreqWeight a t (k + 1) * ‖if k < N then u.coeff k else 0‖ ≤
      cutoffBound a s t N * (radialBallFreqWeight a s (k + 1) * ‖u.coeff k‖) := by
  split_ifs with hk
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hle : radialBallFreqWeight a (t - s) (k + 1) ≤ cutoffBound a s t N :=
      Finset.le_sup' (f := fun j ↦ radialBallFreqWeight a (t - s) (j + 1))
        (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))
    have hmul : radialBallFreqWeight a t (k + 1) =
        radialBallFreqWeight a (t - s) (k + 1) * radialBallFreqWeight a s (k + 1) := by
      rw [← radialBallFreqWeight_add_exp, sub_add_cancel]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hle (radialBallFreqWeight_nonneg _ _ _)
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (cutoffBound_nonneg a s t N)
      (mul_nonneg (radialBallFreqWeight_nonneg _ _ _) (norm_nonneg _))

/-- Finite-rank Dirichlet spectral projector $\Pi_N \colon H^s_{\mathrm{rad}} \to
H^t_{\mathrm{rad}}$ retaining modes $1 \le n \le N$ ($0 \le k < N$) for arbitrary
$s, t \in \mathbb{R}$. -/
def spectralProj (N : ℕ) : RadialBallSobolev a s →L[ℂ] RadialBallSobolev a t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ if k < N then u.coeff k else 0,
        memℓ2_of_forall_le (weight_cutoff_le (t := t) N u)⟩
      map_add' := fun u v ↦ by ext k; dsimp; split_ifs <;> simp
      map_smul' := fun c u ↦ by ext k; dsimp; split_ifs <;> simp }
    (cutoffBound a s t N)
    fun u ↦ norm_le_of_forall_le (cutoffBound_nonneg a s t N) (weight_cutoff_le (t := t) N u)

@[simp, grind =]
theorem coeff_spectralProj (N : ℕ) (u : RadialBallSobolev a s) (k : ℕ) :
    (spectralProj (t := t) N u).coeff k = if k < N then u.coeff k else 0 := by rfl

@[simp, grind =]
theorem modeCoeff_spectralProj (N : ℕ) (u : RadialBallSobolev a s) (n : ℕ) :
    (spectralProj (t := t) N u).modeCoeff n = if n ≤ N then u.modeCoeff n else 0 := by
  rcases n with _ | k
  · simp
  · simp only [modeCoeff_succ, coeff_spectralProj, Nat.succ_le_iff]

@[simp]
theorem spectralProj_zero : spectralProj (a := a) (s := s) (t := t) 0 = 0 := by
  ext u k
  simp [coeff_spectralProj]

/-- Littlewood--Paley projector $\mathbf{P}_N := \Pi_N - \Pi_{N / 2}$ onto frequencies
$N / 2 < n \le N$. -/
@[expose] def dyadicProj (N : ℕ) : RadialBallSobolev a s →L[ℂ] RadialBallSobolev a t :=
  spectralProj N - spectralProj (N / 2)

/-- Definitional identity $\mathbf{P}_N = \Pi_N - \Pi_{N / 2}$. -/
theorem dyadicProj_eq_sub (N : ℕ) :
    dyadicProj (a := a) (s := s) (t := t) N = spectralProj N - spectralProj (N / 2) := rfl

@[simp, grind =]
theorem modeCoeff_dyadicProj (N : ℕ) (u : RadialBallSobolev a s) (n : ℕ) :
    (dyadicProj (t := t) N u).modeCoeff n =
      if N / 2 < n ∧ n ≤ N then u.modeCoeff n else 0 := by
  rcases n with _ | k
  · simp [dyadicProj]
  · change (spectralProj (t := t) N u).coeff k - (spectralProj (t := t) (N / 2) u).coeff k = _
    simp only [coeff_spectralProj, modeCoeff_succ]
    by_cases h1 : k < N <;> by_cases h2 : k < N / 2
    · simp [h1, h2]
    · have hcond : N / 2 < k + 1 ∧ k + 1 ≤ N := by omega
      simp [h1, h2, hcond]
    · exfalso; omega
    · simp [h1, h2]

/-- Dyadic Littlewood--Paley telescoping identity:
$\sum_{j = 0}^K \mathbf{P}_{2^j} u = \Pi_{2^K} u$. -/
theorem sum_dyadicProj_pow_two (K : ℕ) (u : RadialBallSobolev a s) :
    ∑ j ∈ Finset.range (K + 1), dyadicProj (a := a) (s := s) (t := t) (2 ^ j) u =
      spectralProj (a := a) (s := s) (t := t) (2 ^ K) u := by
  induction K with
  | zero =>
    simp [dyadicProj]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, dyadicProj_eq_sub, FunLike.coe_sub, Pi.sub_apply,
      show 2 ^ (K + 1) / 2 = 2 ^ K by rw [pow_succ, Nat.mul_div_cancel _ zero_lt_two]]
    abel

end RadialBallSobolev

end MeasureTheory
