module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Capped Conjugate Gradient for Indefinite Symmetric Linear Systems

Given a real symmetric matrix $H \in M_{I \times I}(\mathbb{R})$, a nonzero vector
$g \in \mathbb{R}^I$, $\varepsilon > 0$, and $\zeta \in (0, 1)$, the Capped Conjugate Gradient
method (Royer, O'Neill, and Wright, *Mathematical Programming* 180:451--488, 2020) applies
Conjugate Gradient to $(H + 2\varepsilon I) d = -g$ while monitoring curvature and residual-decay
thresholds via a running norm bound $U$. All declarations are proved under standard Lean axioms.
-/

public section
namespace Matrix
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-- Direction classification returned by Capped Conjugate Gradient (`sol` or `nc`). -/
inductive CappedCGDirType
  /-- Approximate solution to $(H + 2\varepsilon I) d = -g$. -/
  | sol
  /-- Certificate direction of negative curvature with $d^\top H d \le -\varepsilon \|d\|^2$. -/
  | nc
  deriving DecidableEq, Repr

instance instMeasurableSpaceCappedCGDirType : MeasurableSpace CappedCGDirType := ⊤

instance instDiscreteMeasurableSpaceCappedCGDirType :
    DiscreteMeasurableSpace CappedCGDirType :=
  ⟨fun _ ↦ trivial⟩

/-- Output bundle of Capped Conjugate Gradient over a finite index type `I`. -/
structure CappedCGOutput (I : Type*) [Fintype I] where
  /-- Returned search or negative-curvature direction in $\mathbb{R}^I$. -/
  d : EuclideanSpace ℝ I
  /-- Classification tag (`sol` or `nc`) of the returned direction. -/
  dtype : CappedCGDirType
  /-- Number of CG iterations performed prior to termination. -/
  iters : ℕ
  /-- Final running lower bound on the spectral norm $\|H\|$. -/
  uOut : ℝ

/-- Effective condition-number proxy $\kappa(U, \varepsilon) = (U + 2\varepsilon)/\varepsilon$. -/
noncomputable def cappedCGKappa (U ε : ℝ) : ℝ := (U + 2 * ε) / ε

theorem cappedCGKappa_def : cappedCGKappa = fun U ε ↦ (U + 2 * ε) / ε := by rfl

@[simp, grind =] theorem cappedCGKappa_apply (U ε : ℝ) :
    cappedCGKappa U ε = (U + 2 * ε) / ε := by rfl

/-- Rescaled relative residual threshold $\hat{\zeta} = \zeta / (3\kappa)$. -/
noncomputable def cappedCGZetaHat (U ε ζ : ℝ) : ℝ := ζ / (3 * cappedCGKappa U ε)

theorem cappedCGZetaHat_def :
    cappedCGZetaHat = fun U ε ζ ↦ ζ / (3 * cappedCGKappa U ε) := by rfl

@[simp, grind =] theorem cappedCGZetaHat_apply (U ε ζ : ℝ) :
    cappedCGZetaHat U ε ζ = ζ / (3 * cappedCGKappa U ε) := by rfl

/-- Asymptotic contraction factor $\tau(U, \varepsilon) = \sqrt{\kappa}/(\sqrt{\kappa} + 1)$. -/
noncomputable def cappedCGTau (U ε : ℝ) : ℝ :=
  Real.sqrt (cappedCGKappa U ε) / (Real.sqrt (cappedCGKappa U ε) + 1)

theorem cappedCGTau_def : cappedCGTau = fun U ε ↦
    Real.sqrt (cappedCGKappa U ε) / (Real.sqrt (cappedCGKappa U ε) + 1) := by rfl

@[simp, grind =] theorem cappedCGTau_apply (U ε : ℝ) : cappedCGTau U ε =
    Real.sqrt (cappedCGKappa U ε) / (Real.sqrt (cappedCGKappa U ε) + 1) := by rfl

/-- Residual-growth cap parameter $T(U, \varepsilon) = 4\kappa^4 / (1 - \sqrt{\tau})^2$. -/
noncomputable def cappedCGT (U ε : ℝ) : ℝ :=
  4 * cappedCGKappa U ε ^ 4 / (1 - Real.sqrt (cappedCGTau U ε)) ^ 2

theorem cappedCGT_def : cappedCGT = fun U ε ↦
    4 * cappedCGKappa U ε ^ 4 / (1 - Real.sqrt (cappedCGTau U ε)) ^ 2 := by rfl

@[simp, grind =] theorem cappedCGT_apply (U ε : ℝ) : cappedCGT U ε =
    4 * cappedCGKappa U ε ^ 4 / (1 - Real.sqrt (cappedCGTau U ε)) ^ 2 := by rfl

/-- Logarithmic factor $\psi(\zeta, t) = \log(144(\sqrt{t + 2} + 1)^2 (t + 2)^6 / \zeta^2)$. -/
noncomputable def cappedCGPsi (ζ t : ℝ) : ℝ :=
  Real.log (144 * (Real.sqrt (t + 2) + 1) ^ 2 * (t + 2) ^ 6 / ζ ^ 2)

theorem cappedCGPsi_def : cappedCGPsi = fun ζ t ↦
    Real.log (144 * (Real.sqrt (t + 2) + 1) ^ 2 * (t + 2) ^ 6 / ζ ^ 2) := by rfl

@[simp, grind =] theorem cappedCGPsi_apply (ζ t : ℝ) : cappedCGPsi ζ t =
    Real.log (144 * (Real.sqrt (t + 2) + 1) ^ 2 * (t + 2) ^ 6 / ζ ^ 2) := by rfl

/-- Worst-case iteration bound $\min(n, \lceil(\sqrt{M/\varepsilon} + 2)\psi\rceil)$. -/
noncomputable def cappedCGIterBound (n : ℕ) (normH ε ζ : ℝ) : ℕ :=
  min n (Nat.ceil ((Real.sqrt (normH / ε) + 2) * cappedCGPsi ζ (normH / ε)))

theorem cappedCGIterBound_def : cappedCGIterBound = fun n normH ε ζ ↦
    min n (Nat.ceil ((Real.sqrt (normH / ε) + 2) * cappedCGPsi ζ (normH / ε))) := by rfl

@[simp, grind =] theorem cappedCGIterBound_apply (n : ℕ) (normH ε ζ : ℝ) :
    cappedCGIterBound n normH ε ζ =
      min n (Nat.ceil ((Real.sqrt (normH / ε) + 2) * cappedCGPsi ζ (normH / ε))) := by rfl

/-- `Matrix.cappedCGPsi` is monotone in $t \ge 0$ for $\zeta > 0$. -/
theorem cappedCGPsi_mono {ζ t₁ t₂ : ℝ} (hζ : 0 < ζ) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    cappedCGPsi ζ t₁ ≤ cappedCGPsi ζ t₂ := by
  rw [cappedCGPsi_apply, cappedCGPsi_apply]
  refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity))
  have hs : Real.sqrt (t₁ + 2) + 1 ≤ Real.sqrt (t₂ + 2) + 1 := by
    linarith [Real.sqrt_le_sqrt (show t₁ + 2 ≤ t₂ + 2 by linarith)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
      (by norm_num))
    (pow_le_pow_left₀ (by linarith) (by linarith : t₁ + 2 ≤ t₂ + 2) 6) (by positivity)
    (by positivity)

private lemma psi_pos {ζ t : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 < cappedCGPsi ζ t := by
  rw [cappedCGPsi_apply, Real.log_pos_iff (by positivity), lt_div_iff₀ (pow_pos hζ.1 2)]
  have h1 : (1 : ℝ) ≤ (Real.sqrt (t + 2) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (t + 2)]
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ t + 2) 6
  norm_num at h2; nlinarith [hζ.1, hζ.2]

/-- `Matrix.cappedCGIterBound` is monotone in the matrix-norm bound for $\varepsilon > 0$ and
$\zeta \in (0, 1)$. -/
theorem cappedCGIterBound_mono_norm (n : ℕ) {normH₁ normH₂ ε ζ : ℝ} (h0 : 0 ≤ normH₁)
    (h12 : normH₁ ≤ normH₂) (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) :
    cappedCGIterBound n normH₁ ε ζ ≤ cappedCGIterBound n normH₂ ε ζ := by
  rw [cappedCGIterBound_apply, cappedCGIterBound_apply]
  have ht0 := div_nonneg h0 hε.le; have ht12 := div_le_div_of_nonneg_right h12 hε.le
  exact min_le_min_left n (Nat.ceil_mono (mul_le_mul (by linarith [Real.sqrt_le_sqrt ht12])
    (cappedCGPsi_mono hζ.1 ht0 ht12) (psi_pos hζ ht0).le (by positivity)))
open Real (sqrt log)
private abbrev E (I : Type*) := EuclideanSpace ℝ I
section AlgoDefs
variable {I : Type*} [Fintype I] [DecidableEq I]
private noncomputable def hb (H : Matrix I I ℝ) (ε : ℝ) : E I →ₗ[ℝ] E I :=
  (H + (2 * ε) • 1).toEuclideanLin

private noncomputable def cSt (H : Matrix I I ℝ) (g : E I) (ε : ℝ) : ℕ → E I × E I × E I
  | 0 => (0, g, -g)
  | k + 1 =>
    let (yk, rk, pk) := cSt H g ε k; let αk := ‖rk‖ ^ 2 / ⟪pk, hb H ε pk⟫_ℝ
    let rn := rk + αk • hb H ε pk; (yk + αk • pk, rn, -rn + (‖rn‖ ^ 2 / ‖rk‖ ^ 2) • pk)

private noncomputable def cy (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) := (cSt H g ε k).1

private noncomputable def cr (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) := (cSt H g ε k).2.1

private noncomputable def cp (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) := (cSt H g ε k).2.2

private noncomputable def uUpd (H : Matrix I I ℝ) (U : ℝ) (v : E I) : ℝ :=
  if ‖H.toEuclideanLin v‖ > U * ‖v‖ then ‖H.toEuclideanLin v‖ / ‖v‖ else U

private noncomputable def cu (H : Matrix I I ℝ) (g : E I) (ε U₀ : ℝ) : ℕ → ℝ
  | 0 => uUpd H U₀ (cp H g ε 0)
  | j + 1 => uUpd H (uUpd H (uUpd H (cu H g ε U₀ j) (cp H g ε (j + 1)))
      (cy H g ε (j + 1))) (cr H g ε (j + 1))

private noncomputable def sHalt (H : Matrix I I ℝ) (g : E I)
    (ε ζ U₀ : ℝ) (m : ℕ) : Option (CappedCGOutput I) := by
  classical
  exact let U := cu H g ε U₀ m; let ym := cy H g ε m; let rm := cr H g ε m
    let pm := cp H g ε m; let r0 := cr H g ε 0
    if ⟪ym, hb H ε ym⟫_ℝ < ε * ‖ym‖ ^ 2 then some ⟨ym, .nc, m, U⟩
    else if ‖rm‖ ≤ cappedCGZetaHat U ε ζ * ‖r0‖ then some ⟨ym, .sol, m, U⟩
    else if ⟪pm, hb H ε pm⟫_ℝ < ε * ‖pm‖ ^ 2 then some ⟨pm, .nc, m, U⟩
    else if ‖rm‖ > sqrt (cappedCGT U ε) * cappedCGTau U ε ^ ((m : ℝ) / 2) * ‖r0‖ then
      let yn := cy H g ε (m + 1)
      let i := if h : ∃ i < m, ⟪yn - cy H g ε i, hb H ε (yn - cy H g ε i)⟫_ℝ <
          ε * ‖yn - cy H g ε i‖ ^ 2 then Nat.find h else 0
      some ⟨yn - cy H g ε i, .nc, m, U⟩
    else none
end AlgoDefs
/-- Capped Conjugate Gradient algorithm of Royer, O'Neill, and Wright for
$(H + 2\varepsilon I)d = -g$, returning an approximate solution or negative-curvature step. -/
noncomputable def cappedCG {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (g : EuclideanSpace ℝ I) (ε ζ U₀ : ℝ) : CappedCGOutput I := by
  classical
  exact let p0 := cp H g ε 0
    if ⟪p0, hb H ε p0⟫_ℝ < ε * ‖p0‖ ^ 2 then ⟨p0, .nc, 0, U₀⟩
    else if h : ∃ m, 1 ≤ m ∧ (sHalt H g ε ζ U₀ m).isSome then
      (sHalt H g ε ζ U₀ (Nat.find h)).get (Nat.find_spec h).2
    else ⟨0, .sol, 0, U₀⟩

private noncomputable abbrev K := cappedCGKappa

private noncomputable abbrev Zh := cappedCGZetaHat

private noncomputable abbrev τ₀ := cappedCGTau

private noncomputable abbrev T₀ := cappedCGT

private lemma kt_props {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) : 2 ≤ K U ε ∧ 0 < τ₀ U ε ∧
    τ₀ U ε < 1 ∧ 1 / 2 < sqrt (τ₀ U ε) ∧ sqrt (τ₀ U ε) < 1 ∧
    sqrt (T₀ U ε) = 2 * K U ε ^ 2 / (1 - sqrt (τ₀ U ε)) := by
  set κ := K U ε; set τ := τ₀ U ε
  have hκ : 2 ≤ κ := (le_div_iff₀ hε).mpr (by linarith)
  have hτ0 : 0 < τ := div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  have hτq : 1 / 4 < τ := by
    rw [show τ = sqrt κ / (sqrt κ + 1) from rfl, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [(Real.lt_sqrt zero_le_one).mpr (show 1 ^ 2 < κ by linarith)]
  have hτ1 : τ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hsτh : 1 / 2 < sqrt τ := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hτq)
  have hsτ1 : sqrt τ < 1 := by nlinarith [Real.sq_sqrt hτ0.le, Real.sqrt_nonneg τ]
  refine ⟨hκ, hτ0, hτ1, hsτh, hsτ1, ?_⟩
  rw [show T₀ U ε = (2 * κ ^ 2 / (1 - sqrt τ)) ^ 2 by
    rw [T₀, cappedCGT_apply, show cappedCGKappa U ε = κ from rfl,
      show cappedCGTau U ε = τ from rfl]
    field_simp [(show 0 < 1 - sqrt τ by linarith).ne']; ring]
  exact Real.sqrt_sq (by positivity)

private lemma sqrtT_rpow_le_zh {U ε ζ : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    {J : ℕ} (hJ : (sqrt (U / ε) + 2) * cappedCGPsi ζ (U / ε) ≤ (J : ℝ)) :
    sqrt (T₀ U ε) * τ₀ U ε ^ ((J : ℝ) / 2) ≤ Zh U ε ζ := by
  obtain ⟨hκ, hτ0, hτ1, _, hsτ1, hsT⟩ := kt_props hU hε
  set t := U / ε; set κ := K U ε; set τ := τ₀ U ε; have ht := div_nonneg hU hε.le
  have hκt : κ = t + 2 := by simp only [κ, t, cappedCGKappa_apply]; field_simp [hε.ne']
  have hsκ : 0 < sqrt κ := by positivity
  have hsT_le : sqrt (T₀ U ε) ≤ 4 * (sqrt κ + 1) * κ ^ 2 := by
    have hdiff : (1 - sqrt τ) * (1 + sqrt τ) * (sqrt κ + 1) = 1 := by
      rw [show (1 - sqrt τ) * (1 + sqrt τ) = 1 - τ by nlinarith [Real.sq_sqrt hτ0.le],
        show τ = sqrt κ / (sqrt κ + 1) from rfl]; field_simp; ring
    rw [hsT, div_le_iff₀ (by linarith)]; nlinarith [hdiff, hsτ1, sq_nonneg κ]
  set zh := Zh U ε ζ; have hzh : 0 < zh := div_pos hζ.1 (by positivity)
  set R := sqrt (T₀ U ε) / zh
  have hR0 : 0 < R := div_pos (by simp only [T₀, cappedCGT_apply]; positivity) hzh
  have hR_le : R ≤ 12 * (sqrt (t + 2) + 1) * (t + 2) ^ 3 / ζ := by
    have hz : R = sqrt (T₀ U ε) * (3 * κ) / ζ := by
      simp only [R, zh, cappedCGZetaHat_apply]
      field_simp [hζ.1.ne', (show K U ε ≠ 0 by linarith)]; rfl
    rw [hz, div_le_div_iff_of_pos_right hζ.1, ← hκt]; nlinarith [hsT_le, hκ]
  have h2logR : 2 * log R ≤ cappedCGPsi ζ t := by
    have hsqR : R ^ 2 ≤ 144 * (sqrt (t + 2) + 1) ^ 2 * (t + 2) ^ 6 / ζ ^ 2 :=
      (pow_le_pow_left₀ hR0.le hR_le 2).trans_eq (by ring)
    have hlog := Real.log_le_log (pow_pos hR0 2) hsqR
    rwa [Real.log_pow, Nat.cast_ofNat, ← cappedCGPsi_apply] at hlog
  have hlogτ : 1 ≤ (sqrt t + 2) * (-log τ) := by
    have hinv : τ⁻¹ = 1 + (sqrt κ)⁻¹ := by
      rw [show τ = sqrt κ / (sqrt κ + 1) from rfl, inv_div]; field_simp [hsκ.ne']
    have hlb := Real.le_log_one_add_of_nonneg (inv_nonneg.mpr hsκ.le)
    rw [← hinv, Real.log_inv, show 2 * (sqrt κ)⁻¹ / ((sqrt κ)⁻¹ + 2) = 1 / (sqrt κ + 1 / 2) by
      field_simp [hsκ.ne']; ring] at hlb
    have hsκt : sqrt κ + 1 / 2 ≤ sqrt t + 2 := by
      linarith [Real.sqrt_le_iff.mpr ⟨by positivity, show κ ≤ (sqrt t + 3 / 2) ^ 2 by
        rw [hκt]; nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]⟩]
    linarith [(div_le_iff₀ (show 0 < sqrt t + 2 by positivity)).mp
      ((one_div_le_one_div_of_le (by positivity) hsκt).trans hlb)]
  have ha := mul_le_mul_of_nonneg_left hlogτ (psi_pos hζ ht).le
  have hb := mul_le_mul_of_nonneg_right hJ (neg_pos.mpr (Real.log_neg hτ0 hτ1)).le
  have hexp : R * τ ^ ((J : ℝ) / 2) ≤ 1 := by
    rw [← Real.exp_log hR0, Real.rpow_def_of_pos hτ0, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  have hlhs : R * τ ^ ((J : ℝ) / 2) * zh = sqrt (T₀ U ε) * τ ^ ((J : ℝ) / 2) := by
    simp only [R]; field_simp [hzh.ne']
  linarith [mul_le_mul_of_nonneg_right hexp hzh.le]

private lemma symm_hb {I : Type*} [DecidableEq I] {H : Matrix I I ℝ} (hH : H.IsSymm) (ε : ℝ) :
    (H + (2 * ε) • (1 : Matrix I I ℝ)).IsSymm := by
  rw [IsSymm, transpose_add, transpose_smul, transpose_one, hH.eq]

private lemma norm_sq_cvx {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (a b : F)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ‖(1 - α) • a + α • b‖ ^ 2 ≤ (1 - α) * ‖a‖ ^ 2 + α * ‖b‖ ^ 2 := by
  have hid : (1 - α) * ‖a‖ ^ 2 + α * ‖b‖ ^ 2 - ‖(1 - α) • a + α • b‖ ^ 2 =
      α * (1 - α) * ‖a - b‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm b a]
    ring
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg ‖a - b‖)]
section Helpers
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma cy_succ (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) : cy H g ε (k + 1) =
    cy H g ε k + (‖cr H g ε k‖ ^ 2 / ⟪cp H g ε k, hb H ε (cp H g ε k)⟫_ℝ) • cp H g ε k := rfl

private lemma cr_succ (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) : cr H g ε (k + 1) =
    cr H g ε k +
      (‖cr H g ε k‖ ^ 2 / ⟪cp H g ε k, hb H ε (cp H g ε k)⟫_ℝ) • hb H ε (cp H g ε k) := rfl

private lemma cp_succ (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) : cp H g ε (k + 1) =
    -cr H g ε (k + 1) + (‖cr H g ε (k + 1)‖ ^ 2 / ‖cr H g ε k‖ ^ 2) • cp H g ε k := rfl

private lemma cr_eq_P (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (k : ℕ) : cr H g ε (k + 1) =
    -cp H g ε (k + 1) + (‖cr H g ε (k + 1)‖ ^ 2 / ‖cr H g ε k‖ ^ 2) • cp H g ε k := by
  rw [cp_succ]; abel

private lemma u_props (H : Matrix I I ℝ) (U : ℝ) (v : E I) : U ≤ uUpd H U v ∧
    ‖H.toEuclideanLin v‖ ≤ uUpd H U v * ‖v‖ ∧ (U ≤ ‖H‖ → uUpd H U v ≤ ‖H‖) := by
  dsimp only [uUpd]; split_ifs with h
  · have hv : 0 < ‖v‖ := norm_pos_iff.mpr fun hvz ↦ by simp [hvz] at h
    exact ⟨((lt_div_iff₀ hv).mpr h).le, (div_mul_cancel₀ _ hv.ne').symm.le,
      fun _ ↦ (div_le_iff₀ hv).mpr (H.l2_opNorm_mulVec v)⟩
  · exact ⟨le_rfl, not_lt.mp h, id⟩

private lemma cu_mono (H : Matrix I I ℝ) (g : E I) (ε U₀ : ℝ) : Monotone (cu H g ε U₀) :=
  monotone_nat_of_le_succ fun _ ↦
    (u_props H _ _).1.trans ((u_props H _ _).1.trans (u_props H _ _).1)

private lemma u0_cu (H : Matrix I I ℝ) (g : E I) (ε U₀ : ℝ) (m : ℕ) : U₀ ≤ cu H g ε U₀ m :=
  (u_props H U₀ _).1.trans (cu_mono H g ε U₀ (Nat.zero_le m))

private lemma cu_norm (H : Matrix I I ℝ) (g : E I) (ε : ℝ) {U₀ : ℝ} (hU₀ : U₀ ≤ ‖H‖) :
    ∀ m, cu H g ε U₀ m ≤ ‖H‖
  | 0 => (u_props H U₀ _).2.2 hU₀
  | j + 1 => (u_props H _ _).2.2 ((u_props H _ _).2.2 ((u_props H _ _).2.2 (cu_norm H g ε hU₀ j)))

private lemma nH_le_cu (H : Matrix I I ℝ) (g : E I) (ε U₀ : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    ‖H.toEuclideanLin (cp H g ε k)‖ ≤ cu H g ε U₀ m * ‖cp H g ε k‖ ∧
    ‖H.toEuclideanLin (cy H g ε k)‖ ≤ cu H g ε U₀ m * ‖cy H g ε k‖ ∧
    ‖H.toEuclideanLin (cr H g ε k)‖ ≤ cu H g ε U₀ m * ‖cr H g ε k‖ := by
  have hm := cu_mono H g ε U₀ hkm
  have h : ‖H.toEuclideanLin (cp H g ε k)‖ ≤ cu H g ε U₀ k * ‖cp H g ε k‖ ∧
      ‖H.toEuclideanLin (cy H g ε k)‖ ≤ cu H g ε U₀ k * ‖cy H g ε k‖ ∧
      ‖H.toEuclideanLin (cr H g ε k)‖ ≤ cu H g ε U₀ k * ‖cr H g ε k‖ := by
    cases k with
    | zero =>
      refine ⟨(u_props H U₀ _).2.1, by simp [cy, cSt], ?_⟩
      simpa only [cu, cr, cSt, cp, map_neg, norm_neg] using (u_props H U₀ (-g)).2.1
    | succ j =>
      dsimp only [cu]; set U₁ := uUpd H (cu H g ε U₀ j) (cp H g ε (j + 1))
      set U₂ := uUpd H U₁ (cy H g ε (j + 1))
      exact ⟨(u_props H _ _).2.1.trans (mul_le_mul_of_nonneg_right
          ((u_props H U₁ _).1.trans (u_props H U₂ _).1) (norm_nonneg _)),
        (u_props H U₁ _).2.1.trans (mul_le_mul_of_nonneg_right (u_props H U₂ _).1 (norm_nonneg _)),
        (u_props H U₂ _).2.1⟩
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),
    h.2.1.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),
    h.2.2.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

private lemma nhb_le {H : Matrix I I ℝ} {ε U : ℝ} (hε : 0 < ε) {v : E I}
    (hv : ‖H.toEuclideanLin v‖ ≤ U * ‖v‖) : ‖hb H ε v‖ ≤ K U ε * ε * ‖v‖ := by
  have heq : hb H ε v = H.toEuclideanLin v + (2 * ε) • v := by simp [hb, map_add, map_smul]
  rw [heq, K, cappedCGKappa_apply, div_mul_cancel₀ _ hε.ne']
  have h1 := norm_add_le (H.toEuclideanLin v) ((2 * ε) • v)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1; linarith

private lemma hb_comm {H : Matrix I I ℝ} (hH : H.IsSymm) (ε : ℝ) (u v : E I) : ⟪u, hb H ε v⟫_ℝ =
    ⟪v, hb H ε u⟫_ℝ := by
  dsimp only [hb];
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial, (symm_hb hH ε).eq, real_inner_comm]

private lemma quad_hb {H : Matrix I I ℝ} (hH : H.IsSymm) (ε a b : ℝ) (u v : E I) : ⟪a • u + b • v,
    hb H ε (a • u + b • v)⟫_ℝ = a ^ 2 * ⟪u, hb H ε u⟫_ℝ + 2 * a * b * ⟪u, hb H ε v⟫_ℝ + b ^ 2 *
    ⟪v, hb H ε v⟫_ℝ := by
  simp only [LinearMap.map_add, LinearMap.map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hb_comm hH ε v u]; ring

private lemma cr_eq_hb_g (H : Matrix I I ℝ) (g : E I) (ε : ℝ) :
    ∀ k, cr H g ε k = hb H ε (cy H g ε k) + g
  | 0 => by simp [cr, cy, cSt]
  | k + 1 => by
    rw [cr_succ, cy_succ, LinearMap.map_add, LinearMap.map_smul, cr_eq_hb_g H g ε k]; abel

private def cAct (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (m : ℕ) : Prop := ∀ k < m, cr H g ε k ≠ 0 ∧
    0 < ⟪cp H g ε k, hb H ε (cp H g ε k)⟫_ℝ

private def cInv (H : Matrix I I ℝ) (g : E I) (ε : ℝ) (m : ℕ) : Prop := (∀ a b, a < b → b ≤ m →
    ⟪cr H g ε a, cr H g ε b⟫_ℝ = 0) ∧ (∀ a b, a < b → b ≤ m → ⟪cp H g ε a, hb H ε (cp H g ε b)⟫_ℝ
    = 0) ∧ (∀ a b, a < b → b ≤ m → ⟪cr H g ε b, cp H g ε a⟫_ℝ = 0) ∧ (∀ a ≤ m, ⟪cr H g ε a, cp H g
    ε a⟫_ℝ = -‖cr H g ε a‖ ^ 2)

private lemma inv_of_act {H : Matrix I I ℝ} (hH : H.IsSymm) (g : E I) (ε : ℝ) :
    ∀ m, cAct H g ε m → cInv H g ε m
  | 0, _ => ⟨fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega,
      fun a ha ↦ by
        obtain rfl : a = 0 := (by omega); change ⟪g, -g⟫_ℝ = -‖g‖ ^ 2;
        rw [inner_neg_right, real_inner_self_eq_norm_sq]⟩
  | m + 1, hAct => by
    have ih := inv_of_act hH g ε m fun k hk ↦ hAct k (by omega)
    have hr_s := cr_succ H g ε; have hp_s := cp_succ H g ε; have hr_p := cr_eq_P H g ε;
    have hcomm := hb_comm hH ε; dsimp only [cAct, cInv] at ih hAct ⊢; set r := cr H g ε;
    set p := cp H g ε; set A := hb H ε; obtain ⟨hrm_ne, hpm_pos⟩ := hAct m (by omega);
    have hrm_sq := pow_ne_zero 2 (norm_ne_zero_iff.mpr hrm_ne);
    have hαm := div_mul_cancel₀ (‖r m‖ ^ 2) hpm_pos.ne';
    have hrHp : ∀ a ≤ m, ⟪r a, A (p m)⟫_ℝ = -⟪p a, A (p m)⟫_ℝ := fun a ha ↦ (by
      cases a with
      | zero => change ⟪g, _⟫_ℝ = -⟪-g, _⟫_ℝ; simp [inner_neg_left]
      | succ k => rw [hr_p, inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
          ih.2.1 k m (by omega) le_rfl]; ring);
    have hr_new : ∀ a ≤ m, ⟪r a, r (m + 1)⟫_ℝ = 0 := fun a ha ↦ (by
      rw [hr_s, inner_add_right, inner_smul_right, hrHp a ha]
      rcases eq_or_lt_of_le ha with rfl | hlt
      · rw [real_inner_self_eq_norm_sq]; linarith
      · rw [ih.1 a m hlt le_rfl, ih.2.1 a m hlt le_rfl]; ring);
    have hrp_new : ∀ a ≤ m, ⟪r (m + 1), p a⟫_ℝ = 0 := fun a ha ↦ (by
      rw [hr_s, inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm (p a) (A (p
        m))]
      rcases eq_or_lt_of_le ha with ha_eq | hlt
      · subst a; rw [ih.2.2.2 m le_rfl]; linarith
      · rw [ih.2.2.1 a m hlt le_rfl, ih.2.1 a m hlt le_rfl]; ring);
    have hp_new : ∀ a ≤ m, ⟪p a, A (p (m + 1))⟫_ℝ = 0 := fun a ha ↦ (by
      rw [hcomm (p a) (p (m + 1)), hp_s, inner_add_left, inner_neg_left, inner_smul_left,
        RCLike.conj_to_real, hcomm (p m) (p a)]; obtain ⟨hra_ne, hpa_pos⟩ := hAct a (by omega);
      set αa := ‖r a‖ ^ 2 / ⟪p a, A (p a)⟫_ℝ;
      have hHpa : A (p a) = αa⁻¹ • (r (a + 1) - r a) := (by
        rw [hr_s, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (div_pos (pow_pos
          (norm_pos_iff.mpr hra_ne) 2) hpa_pos).ne', one_smul]);
      rw [hHpa, inner_smul_right, inner_sub_right]
      rcases eq_or_lt_of_le ha with ha_eq | hlt
      · subst a; rw [real_inner_self_eq_norm_sq, real_inner_comm (r m), hr_new m le_rfl, sub_zero,
          inv_div]; field_simp [hrm_sq, hpm_pos.ne']; ring
      · rw [real_inner_comm (r (a + 1)), hr_new (a + 1) (by omega), real_inner_comm (r a),
          hr_new a (by omega), ih.2.1 a m hlt le_rfl]; ring);
    refine ⟨fun a b hab hb ↦ (eq_or_lt_of_le hb).elim (· ▸ hr_new a (by omega)) fun _ ↦ ih.1 a b
      hab (by omega), fun a b hab hb ↦ (eq_or_lt_of_le hb).elim (· ▸ hp_new a (by omega)) fun _ ↦
      ih.2.1 a b hab (by omega), fun a b hab hb ↦ (eq_or_lt_of_le hb).elim (· ▸ hrp_new a
      (by omega)) fun _ ↦ ih.2.2.1 a b hab (by omega), fun a ha ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [hp_s, inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hrp_new m le_rfl]; ring
    · exact ih.2.2.2 a (by omega)

private lemma in_cp_g {H : Matrix I I ℝ} {g : E I} {ε : ℝ} {m : ℕ} (hAct : cAct H g ε m)
    (hInv : cInv H g ε m) : ∀ k ≤ m, ⟪cp H g ε k, g⟫_ℝ = -‖cr H g ε k‖ ^ 2
  | 0, _ => by change ⟪-g, g⟫_ℝ = -‖g‖ ^ 2; rw [inner_neg_left, real_inner_self_eq_norm_sq]
  | k + 1, hk => by
    have hr0 : ⟪cr H g ε (k + 1), g⟫_ℝ = 0 := (by
      rw [show g = cr H g ε 0 from rfl, real_inner_comm]; exact hInv.1 0 (k + 1) k.succ_pos hk);
    rw [cp_succ, inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real, hr0,
      in_cp_g hAct hInv k (by omega)];
    linear_combination -div_mul_cancel₀ (‖cr H g ε (k + 1)‖ ^ 2) (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (hAct k (by omega)).1))

private lemma cy_sum (H : Matrix I I ℝ) (g : E I) (ε : ℝ) {i k : ℕ} (h : i ≤ k) : cy H g ε k - cy
    H g ε i = ∑ j ∈ Finset.Ico i k, (‖cr H g ε j‖ ^ 2 / ⟪cp H g ε j, hb H ε (cp H g ε j)⟫_ℝ) • cp
    H g ε j := by
  induction h with
  | refl => simp
  | @step k hik ih => rw [Finset.sum_Ico_succ_top hik, cy_succ, add_sub_right_comm, ih]

private lemma in_cy_cr {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} {ε : ℝ} {i a m : ℕ} (hia : i ≤
    a) (ham : a ≤ m) (hAct : cAct H g ε m) : ⟪cy H g ε i, cr H g ε a⟫_ℝ = 0 := by
  have hInv := inv_of_act hH g ε m hAct;
  rw [(show cy H g ε i = cy H g ε i - cy H g ε 0 by simp [cy, cSt]), cy_sum H g ε i.zero_le,
    sum_inner]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [inner_smul_left, real_inner_comm (cr H g ε a), hInv.2.2.1 j a (lt_of_lt_of_le
      (Finset.mem_Ico.mp hj).2 hia) ham, mul_zero]

private lemma sub_cy_g {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} {ε : ℝ} {i m : ℕ} (him : i <
    m) (hAct : cAct H g ε m) : ⟪cy H g ε m - cy H g ε i, g⟫_ℝ < 0 := by
  have hInv := inv_of_act hH g ε m hAct; rw [cy_sum H g ε him.le, sum_inner];
  refine Finset.sum_neg (fun j hj ↦ ?_) (Finset.nonempty_Ico.mpr him)
  have hjm : j < m := (Finset.mem_Ico.mp hj).2; obtain ⟨hrj, hpj⟩ := hAct j hjm;
  rw [inner_smul_left, RCLike.conj_to_real, in_cp_g hAct hInv j hjm.le];
  exact mul_neg_of_pos_of_neg (div_pos (pow_pos (norm_pos_iff.mpr hrj) 2) hpj) (neg_neg_of_pos
    (pow_pos (norm_pos_iff.mpr hrj) 2))

private lemma phi_succ {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} {ε U₀ : ℝ} (hε : 0 < ε) {i m :
    ℕ} (him : i ≤ m) (hAct : cAct H g ε (m + 1)) : ⟪cy H g ε (i + 1) - cy H g ε (m + 1), hb H ε
    (cy H g ε (i + 1) - cy H g ε (m + 1))⟫_ℝ ≤ ⟪cy H g ε i - cy H g ε (m + 1), hb H ε (cy H g ε i
    - cy H g ε (m + 1))⟫_ℝ - (K (cu H g ε U₀ m) ε * ε)⁻¹ * ‖cr H g ε i‖ ^ 2 := by
  set yStar := cy H g ε (m + 1); set U := cu H g ε U₀ m;
  have hInv := inv_of_act hH g ε (m + 1) hAct; have hU_ri := (nH_le_cu H g ε U₀ him).2.2;
  have hy_s := cy_succ H g ε; have hr_p := cr_eq_P H g ε; have hr_g := cr_eq_hb_g H g ε;
  have hquad_fn := quad_hb hH ε; have hcomm := hb_comm hH ε; dsimp only [cAct, cInv] at hAct hInv;
  set y := cy H g ε; set r := cr H g ε; set p := cp H g ε; set A := hb H ε;
  have hκ_pos : 0 < K U ε * ε := (by
    have hU0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hU_ri) (norm_pos_iff.mpr (hAct i
      (by omega)).1); rw [K, cappedCGKappa_apply, div_mul_cancel₀ _ hε.ne']; linarith);
  set η := (K U ε * ε)⁻¹; set w := y i - η • r i; set z := w - y (i + 1);
  have hz_props : 0 ≤ ⟪z, A z⟫_ℝ ∧ ∀ k, i < k → k ≤ m + 1 → ⟪z, A (p k)⟫_ℝ = 0 := (by
    set αi := ‖r i‖ ^ 2 / ⟪p i, A (p i)⟫_ℝ;
    have hz_eq : z = -αi • p i - η • r i := (by dsimp [z, w]; rw [hy_s]; module)
    cases i with
    | zero =>
      have hz0 : z = (η - αi) • p 0 + (0 : ℝ) • 0 :=
        (by rw [hz_eq]; change -αi • (-g) - η • g = (η - αi) • (-g) + (0 : ℝ) • 0; module)
      refine ⟨by rw [hz0, hquad_fn]; nlinarith [(hAct 0 (by omega)).2, sq_nonneg (η - αi)],
        fun k hk hkm ↦ by rw [hz0, smul_zero, add_zero, inner_smul_left, hInv.2.1 0 k hk hkm,
          mul_zero]⟩
    | succ l =>
      set β := ‖r (l + 1)‖ ^ 2 / ‖r l‖ ^ 2;
      have hzl : z = (η - αi) • p (l + 1) + (-η * β) • p l := (by rw [hz_eq, hr_p]; module);
      refine ⟨?_, fun k hk hkm ↦ ?_⟩
      · rw [hzl, hquad_fn, hcomm (p (l + 1)) (p l), hInv.2.1 l (l + 1) (by omega) (by omega)]
        nlinarith [(hAct (l + 1) (by omega)).2, (hAct l (by omega)).2, sq_nonneg (η - αi),
          sq_nonneg (-η * β)]
      · rw [hzl, inner_add_left, inner_smul_left, inner_smul_left, hInv.2.1 (l + 1) k hk hkm,
          hInv.2.1 l k (by omega) hkm]; simp);
  have hz_orth : ⟪z, A (y (i + 1) - yStar)⟫_ℝ = 0 := (by
    rw [(show y (i + 1) - yStar = -(y (m + 1) - y (i + 1)) by dsimp [yStar]; abel),
      LinearMap.map_neg, inner_neg_right, neg_eq_zero, cy_sum H g ε (Nat.succ_le_succ him),
      map_sum, inner_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [LinearMap.map_smul, inner_smul_right, hz_props.2 k (Finset.mem_Ico.mp hk).1
        (Finset.mem_Ico.mp hk).2.le, mul_zero]);
  have hquad : ⟪w - yStar, A (w - yStar)⟫_ℝ = ⟪z, A z⟫_ℝ + ⟪y (i + 1) - yStar, A (y (i + 1) -
    yStar)⟫_ℝ := (by
    rw [(show w - yStar = (1 : ℝ) • z + (1 : ℝ) • (y (i + 1) - yStar) by simp [z]), hquad_fn,
      hz_orth]; ring)
  have hinner_ri : ⟪r i, A (y i - yStar)⟫_ℝ = ‖r i‖ ^ 2 := by
    have hd : A (y i - yStar) = r i - r (m + 1) :=
      (by dsimp [yStar]; rw [LinearMap.map_sub, hr_g i, hr_g (m + 1)]; abel);
    rw [hd, inner_sub_right, real_inner_self_eq_norm_sq, hInv.1 i (m + 1) (by omega) le_rfl]; ring
  have hquad_ri : ⟪r i, A (r i)⟫_ℝ ≤ K U ε * ε * ‖r i‖ ^ 2 := (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (nhb_le hε hU_ri) (norm_nonneg _)).trans_eq (by ring));
  have hw_exp : ⟪w - yStar, A (w - yStar)⟫_ℝ = ⟪y i - yStar, A (y i - yStar)⟫_ℝ - 2 * η * ‖r i‖ ^
    2 + η ^ 2 * ⟪r i, A (r i)⟫_ℝ := (by
    rw [(show w - yStar = (1 : ℝ) • (y i - yStar) + (-η) • r i by simp [w]; abel), hquad_fn, hcomm
      (y i - yStar) (r i), hinner_ri]; ring);
  have hη_sq : η ^ 2 * (K U ε * ε * ‖r i‖ ^ 2) = η * ‖r i‖ ^ 2 :=
    (by simp only [η]; field_simp [hκ_pos.ne']); nlinarith [hz_props.1, sq_nonneg η]

private lemma nc_branch4 {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} {ε U₀ : ℝ} (hε : 0 < ε) (hU₀
    : 0 ≤ U₀) {m : ℕ} (hm : 1 ≤ m) (hAct : cAct H g ε (m + 1)) (hpm_curv : ε * ‖cp H g ε m‖ ^ 2 ≤
    ⟪cp H g ε m, hb H ε (cp H g ε m)⟫_ℝ) (hBr4 : ‖cr H g ε m‖ > sqrt (T₀ (cu H g ε U₀ m) ε) * (τ₀
    (cu H g ε U₀ m) ε) ^ ((m : ℝ) / 2) * ‖cr H g ε 0‖) : ∃ i < m, ⟪cy H g ε (m + 1) - cy H g ε i,
    hb H ε (cy H g ε (m + 1) - cy H g ε i)⟫_ℝ < ε * ‖cy H g ε (m + 1) - cy H g ε i‖ ^ 2 := by
  by_contra hno; push Not at hno; have hInv := inv_of_act hH g ε (m + 1) hAct;
  set U := cu H g ε U₀ m; have hU : 0 ≤ U := hU₀.trans (u0_cu H g ε U₀ m);
  obtain ⟨hκ, hτ0, _, hsτh, hsτ1, hsT⟩ := kt_props hU hε; set κ := K U ε; set τ := τ₀ U ε;
  set α := 1 / sqrt κ; have hα0 : 0 < α := (by positivity);
  have hα1 : α < 1 := (div_lt_one (by positivity)).mpr ((Real.lt_sqrt zero_le_one).mpr
    (by linarith))
  have hcy_cr : ∀ {i a}, i ≤ a → a ≤ m + 1 → ⟪cy H g ε i, cr H g ε a⟫_ℝ = 0 := fun h1 h2 ↦
    in_cy_cr hH h1 h2 hAct
  have hy_s := cy_succ H g ε; have hr_g := cr_eq_hb_g H g ε; have hr_orth := hInv.1;
  have hp_m1 := (nH_le_cu H g ε U₀ (show m - 1 ≤ m by omega)).1; set y := cy H g ε;
  set r := cr H g ε; set p := cp H g ε; set A := hb H ε
  set γ := α / ε; set yStar := y (m + 1);
  let Φ : ℕ → ℝ := fun i ↦ ⟪y i - yStar, A (y i - yStar)⟫_ℝ
  have hΦ_curv : ∀ i ≤ m, ε * ‖y i - yStar‖ ^ 2 ≤ Φ i := fun i hi ↦ (by
    rcases lt_or_eq_of_le hi with hlt | hi_eq
    · simpa only [Φ, show y i - yStar = -(yStar - y i) by abel, LinearMap.map_neg,
        inner_neg_left, inner_neg_right, neg_neg, norm_neg] using hno i hlt
    · subst i; set αm := ‖r m‖ ^ 2 / ⟪p m, A (p m)⟫_ℝ
      have hs : y m - yStar = (-αm) • p m := (by dsimp [yStar]; rw [hy_s]; module);
      dsimp only [Φ];
      rw [hs, LinearMap.map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; nlinarith [sq_nonneg αm, hpm_curv]);
  have hΦ_eq : ∀ i ≤ m, Φ i = -⟪yStar, r i⟫_ℝ := fun i hi ↦ (by
    have hd : A (y i - yStar) = r i - r (m + 1) :=
      (by dsimp [yStar]; rw [LinearMap.map_sub, hr_g i, hr_g (m + 1)]; abel); dsimp only [Φ];
    rw [hd, inner_sub_right, inner_sub_left, inner_sub_left, hcy_cr le_rfl (by omega), hcy_cr
      (by omega) le_rfl, hcy_cr le_rfl le_rfl]; ring)
  let v : ℕ → E I := Nat.rec 0 fun i vi ↦ (1 - α) • vi + α • y i - γ • r i
  have hv_orth : ∀ i a, i ≤ a → a ≤ m + 1 → ⟪v i, r a⟫_ℝ = 0 := fun i ↦ by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      intro a hia ham; change ⟪(1 - α) • v i + α • y i - γ • r i, r a⟫_ℝ = 0;
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, ih a
        (by omega) ham, hcy_cr (by omega) ham, hr_orth i a (by omega) ham]; simp
  let Ψ : ℕ → ℝ := fun i ↦ Φ i + ε * ‖v i - yStar‖ ^ 2
  have h1ατ : 1 - α ≤ τ := (by
    have hs : 0 < sqrt κ := (by positivity);
    rw [show α = 1 / sqrt κ from rfl, show τ = sqrt κ / (sqrt κ + 1) from rfl, one_sub_div hs.ne',
      div_le_div_iff₀ hs (by positivity)]; nlinarith [Real.sq_sqrt (show 0 ≤ κ by linarith)]);
  have hΨ_step : ∀ i ≤ m, Ψ (i + 1) ≤ τ * Ψ i := fun i hi ↦ (by
    set u := (1 - α) • (v i - yStar) + α • (y i - yStar);
    have hvs : v (i + 1) - yStar = u - γ • r i := (by
      change ((1 - α) • v i + α • y i - γ • r i) - yStar = _; simp only [u, smul_sub]; module);
    have huri : ⟪u, r i⟫_ℝ = Φ i := (by
      rw [(show u = (1 - α) • v i + α • y i - yStar by simp only [u, smul_sub]; module),
        inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        hv_orth i i le_rfl (by omega), hcy_cr le_rfl (by omega), hΦ_eq i hi]; ring);
    have hvn : ‖v (i + 1) - yStar‖ ^ 2 = ‖u‖ ^ 2 - 2 * γ * Φ i + γ ^ 2 * ‖r i‖ ^ 2 := (by
      rw [hvs, norm_sub_sq_real, inner_smul_right, huri, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring);
    have hcvx : ε * ‖u‖ ^ 2 ≤ (1 - α) * (ε * ‖v i - yStar‖ ^ 2) + α * (ε * ‖y i - yStar‖ ^ 2) :=
      (by linear_combination ε * norm_sq_cvx (v i - yStar) (y i - yStar) hα0.le hα1.le);
    have hΦ_s := phi_succ (U₀ := U₀) hH hε hi hAct;
    have hεγ : ε * γ = α := (by simp only [γ]; field_simp [hε.ne']);
    have hεγ2 : ε * γ ^ 2 = (κ * ε)⁻¹ := (by
      simp only [γ, α];
      field_simp [hε.ne', (show sqrt κ ≠ 0 by positivity), (show κ ≠ 0 by linarith)];
      linarith [Real.sq_sqrt (show 0 ≤ κ by linarith)]);
    have hc2 := mul_le_mul_of_nonneg_left (hΦ_curv i hi) hα0.le;
    have hc3 : ε * ‖v (i + 1) - yStar‖ ^ 2 = ε * ‖u‖ ^ 2 - 2 * α * Φ i + (κ * ε)⁻¹ * ‖r i‖ ^ 2 :=
      (by linear_combination ε * hvn - 2 * Φ i * hεγ + ‖r i‖ ^ 2 * hεγ2);
    have hΨ1 : Ψ (i + 1) ≤ (1 - α) * Ψ i := (by dsimp only [Ψ]; linarith);
    exact hΨ1.trans (mul_le_mul_of_nonneg_right h1ατ (add_nonneg ((mul_nonneg hε.le (sq_nonneg
      _)).trans (hΦ_curv i hi)) (by positivity))));
  have hΨ_pow : ∀ j ≤ m, Ψ j ≤ τ ^ j * Ψ 0 := fun j hj ↦ (by
    induction j with
    | zero => simp
    | succ j ih =>
      exact (hΨ_step j (by omega)).trans ((mul_le_mul_of_nonneg_left (ih (by omega))
        hτ0.le).trans_eq (by ring))); have hεΨ0 : ε * Ψ 0 ≤ 2 * ‖r 0‖ ^ 2 := (by
    have h0 : Φ 0 ≤ ‖yStar‖ * ‖r 0‖ := (by
      rw [hΦ_eq 0 m.zero_le, ← inner_neg_left, ← norm_neg yStar]; exact real_inner_le_norm _ _);
    have hc0 : ε * ‖yStar‖ ^ 2 ≤ Φ 0 :=
      (by simpa only [show y 0 = 0 from rfl, zero_sub, norm_neg] using hΦ_curv 0 m.zero_le);
    have hΨ0 : Ψ 0 = Φ 0 + ε * ‖yStar‖ ^ 2 :=
      (by dsimp only [Ψ]; rw [show v 0 = 0 from rfl, zero_sub, norm_neg]);
    nlinarith [sq_nonneg (ε * ‖yStar‖ - ‖r 0‖), h0, hc0, hΨ0]);
  have hy_d : ∀ j ≤ m, ε * ‖y j - yStar‖ ≤ 2 * sqrt τ ^ j * ‖r 0‖ := fun j hj ↦ (by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hΦΨ : Φ j ≤ Ψ j :=
      (by dsimp only [Ψ]; linarith [mul_nonneg hε.le (sq_nonneg ‖v j - yStar‖)]);
    have h1 := mul_le_mul_of_nonneg_left (((hΦ_curv j hj).trans hΦΨ).trans (hΨ_pow j hj)) hε.le;
    have h2 := mul_le_mul_of_nonneg_left hεΨ0 (pow_nonneg hτ0.le j);
    have h3 : (2 * sqrt τ ^ j * ‖r 0‖) ^ 2 = 4 * τ ^ j * ‖r 0‖ ^ 2 :=
      (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hτ0.le]; ring);
    nlinarith [pow_nonneg hτ0.le j]); have hrm_le : ‖r m‖ ≤ κ * (ε * ‖y m - y (m - 1)‖) := (by
    have ho : ⟪r m, r (m - 1)⟫_ℝ = 0 :=
      (by rw [real_inner_comm]; exact hr_orth (m - 1) m (by omega) (by omega));
    have h1 : ‖r m‖ ≤ ‖r m - r (m - 1)‖ := le_of_sq_le_sq
      (by rw [norm_sub_sq_real, ho]; nlinarith [sq_nonneg ‖r (m - 1)‖]) (norm_nonneg _);
    have hd : r m - r (m - 1) = A (y m - y (m - 1)) :=
      (by rw [LinearMap.map_sub, hr_g m, hr_g (m - 1)]; abel);
    have hys : y m - y (m - 1) = (‖r (m - 1)‖ ^ 2 / ⟪p (m - 1), A (p (m - 1))⟫_ℝ) • p (m - 1) :=
      (by
      conv_lhs => rw [(show m = m - 1 + 1 by omega), hy_s]; exact add_sub_cancel_left _ _);
    have hHp : ‖H.toEuclideanLin (y m - y (m - 1))‖ ≤ U * ‖y m - y (m - 1)‖ := (by
      rw [hys, LinearMap.map_smul, norm_smul, norm_smul];
      nlinarith [hp_m1, norm_nonneg (‖r (m - 1)‖ ^ 2 / ⟪p (m - 1), A (p (m - 1))⟫_ℝ)]);
    exact h1.trans (by rw [hd, ← mul_assoc]; exact nhb_le hε hHp));
  have hpow : sqrt τ ^ (m - 1) ≤ 2 * sqrt τ ^ m := (by
    conv_rhs => rw [(show m = m - 1 + 1 by omega), pow_succ]
    nlinarith [pow_nonneg (Real.sqrt_nonneg τ) (m - 1), hsτh]);
  have hyd : ε * ‖y m - y (m - 1)‖ ≤ 6 * sqrt τ ^ m * ‖r 0‖ := (by
    have htri : ‖y m - y (m - 1)‖ ≤ ‖y m - yStar‖ + ‖y (m - 1) - yStar‖ := (by
      rw [show y m - y (m - 1) = (y m - yStar) - (y (m - 1) - yStar) by abel];
      exact norm_sub_le _ _);
    nlinarith [hy_d m le_rfl, hy_d (m - 1) (by omega), norm_nonneg (r 0), hpow]);
  have h6κ : 6 * κ ≤ sqrt (T₀ U ε) :=
    (by rw [hsT, le_div_iff₀ (by linarith)]; nlinarith [hκ, hsτh]);
  have hrp : sqrt τ ^ m = τ ^ ((m : ℝ) / 2) :=
    (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; ring_nf)
  have hfinal : ‖r m‖ ≤ sqrt (T₀ U ε) * τ ^ ((m : ℝ) / 2) * ‖r 0‖ :=
    calc ‖r m‖ ≤ κ * (6 * sqrt τ ^ m * ‖r 0‖) := hrm_le.trans (mul_le_mul_of_nonneg_left hyd
      (by linarith))
      _ = 6 * κ * sqrt τ ^ m * ‖r 0‖ := by ring
      _ ≤ sqrt (T₀ U ε) * sqrt τ ^ m * ‖r 0‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h6κ (pow_nonneg (Real.sqrt_nonneg τ) m)) (norm_nonneg _)
      _ = sqrt (T₀ U ε) * τ ^ ((m : ℝ) / 2) * ‖r 0‖ := by rw [hrp]
  exact absurd hfinal (not_le.mpr hBr4)

private lemma act_succ {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} {ε : ℝ} (hε : 0 < ε) {j : ℕ}
    (hAct : cAct H g ε j) (hr : cr H g ε j ≠ 0) (hp : ε * ‖cp H g ε j‖ ^ 2 ≤ ⟪cp H g ε j, hb H ε
    (cp H g ε j)⟫_ℝ) : cAct H g ε (j + 1) := fun k hk ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp
    hk)).elim (hAct k) fun h ↦ h ▸ by
    have hp_ne : cp H g ε j ≠ 0 := fun hp0 ↦ (by
      have hd := (inv_of_act hH g ε j hAct).2.2.2 j le_rfl; rw [hp0, inner_zero_right] at hd;
      exact hr (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))));
    exact ⟨hr, (mul_pos hε (pow_pos (norm_pos_iff.mpr hp_ne) 2)).trans_le hp⟩

private lemma act_no_halt {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} (hg : g ≠ 0) {ε ζ U₀ : ℝ}
    (hε : 0 < ε) (hζ0 : 0 ≤ ζ) (hU₀ : 0 ≤ U₀) (hpre : ¬ ⟪cp H g ε 0, hb H ε (cp H g ε 0)⟫_ℝ < ε *
    ‖cp H g ε 0‖ ^ 2) {m : ℕ} (hno : ∀ k, 1 ≤ k → k < m → sHalt H g ε ζ U₀ k = none) : cAct H g ε
    m := by
  induction m with
  | zero => intro k hk; omega
  | succ j ih =>
    have hact_j := ih fun k hk1 hkj ↦ hno k hk1 (by omega)
    cases j with
    | zero => exact act_succ hH hε hact_j hg (not_lt.mp hpre)
    | succ l =>
      have hnone := hno (l + 1) (by omega) (Nat.lt_succ_self _)
      dsimp only [sHalt] at hnone; split_ifs at hnone with h1 h2 h3
      refine act_succ hH hε hact_j (fun hr0 ↦ h2 ?_) (not_lt.mp h3); rw [hr0, norm_zero]
      have hκ := (kt_props (hU₀.trans (u0_cu H g ε U₀ (l + 1))) hε).1;
      exact mul_nonneg (div_nonneg hζ0 (by linarith)) (norm_nonneg _)

private lemma halt_le_bound {H : Matrix I I ℝ} (hH : H.IsSymm) {g : E I} (hg : g ≠ 0) {ε ζ : ℝ}
    (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) (hpre : ¬ ⟪cp H g ε 0, hb H ε (cp H g ε 0)⟫_ℝ < ε *
    ‖cp H g ε 0‖ ^ 2) : ∃ k, 1 ≤ k ∧ k ≤ cappedCGIterBound (Fintype.card I) ‖H‖ ε ζ ∧ (sHalt H g ε
    ζ 0 k).isSome := by
  set n := Fintype.card I; set J := Nat.ceil ((sqrt (‖H‖ / ε) + 2) * cappedCGPsi ζ (‖H‖ / ε));
  set B := cappedCGIterBound n ‖H‖ ε ζ; have hn_pos : 1 ≤ n := (by
    have : Nonempty I :=
      (by by_contra he; rw [not_nonempty_iff] at he; exact hg (Subsingleton.elim g 0));
    exact Fintype.card_pos);
  have hJ_pos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (by positivity)
    (psi_pos hζ (div_nonneg (norm_nonneg H) hε.le)))).ne'; by_contra hno; push Not at hno
  have hnone_all : ∀ k, 1 ≤ k → k ≤ B → sHalt H g ε ζ 0 k = none := fun k hk1 hkB ↦
    Option.not_isSome_iff_eq_none.mp (hno k hk1 hkB)
  rcases le_total n J with hnJ | hJn
  · have hBn : B = n := min_eq_left hnJ
    have hAct := act_no_halt hH hg hε hζ.1.le le_rfl hpre fun k hk1 hkn ↦ hnone_all k hk1 (hBn ▸
      hkn.le)
    have hInv := inv_of_act hH g ε n hAct; have hrn0 : cr H g ε n = 0 := (by
      by_contra hrn_ne; let fam : Fin (n + 1) → E I := fun i ↦ cr H g ε i
      have hne_fam : ∀ i, fam i ≠ 0 := fun i ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt)).elim
        (fun h ↦ (hAct i h).1) (fun h ↦ by simpa only [fam, h] using hrn_ne)
      have horth : Pairwise fun i j ↦ ⟪fam i, fam j⟫_ℝ = 0 := fun i j hij ↦ (by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact hInv.1 i j h (by omega)
        · rw [real_inner_comm]; exact hInv.1 j i h (by omega));
      have hcard := (linearIndependent_of_ne_zero_of_inner_eq_zero hne_fam
        horth).fintype_card_le_finrank; rw [Fintype.card_fin, finrank_euclideanSpace] at hcard;
      omega); have hnone_n := hnone_all n hn_pos (hBn ▸ le_rfl)
    dsimp only [sHalt] at hnone_n; split_ifs at hnone_n with h1 h2; apply h2
    rw [hrn0, norm_zero]; have hκ := (kt_props (u0_cu H g ε 0 n) hε).1;
    exact mul_nonneg (div_nonneg hζ.1.le (by linarith)) (norm_nonneg _)
  · have hBJ : B = J := min_eq_right hJn; have hnone_J := hnone_all J hJ_pos (hBJ ▸ le_rfl)
    set U := cu H g ε 0 J; have hU0 := u0_cu H g ε 0 J;
    have ht_le := div_le_div_of_nonneg_right (cu_norm H g ε (norm_nonneg H) J) hε.le;
    have hJ_ge : (sqrt (U / ε) + 2) * cappedCGPsi ζ (U / ε) ≤ (J : ℝ) := (mul_le_mul
      (by linarith [Real.sqrt_le_sqrt ht_le]) (cappedCGPsi_mono hζ.1 (div_nonneg hU0 hε.le) ht_le)
      (psi_pos hζ (div_nonneg hU0 hε.le)).le (by positivity)).trans (Nat.le_ceil _);
    have hcap := sqrtT_rpow_le_zh hU0 hε hζ hJ_ge
    dsimp only [sHalt] at hnone_J; split_ifs at hnone_J with h1 h2 h3 h4
    exact h4 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcap (norm_nonneg _)) (not_le.mp h2))

private lemma nc_lt {H : Matrix I I ℝ} {g d : E I} {ε : ℝ} (hd_g : ⟪d, g⟫_ℝ < 0) (hcurv : ⟪d, hb H
    ε d⟫_ℝ < ε * ‖d‖ ^ 2) : d ≠ 0 ∧ ⟪d, g⟫_ℝ ≤ 0 ∧ ⟪d, H.toEuclideanLin d⟫_ℝ / ‖d‖ ^ 2 ≤ -ε := by
  have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_g
  have hd_sq : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.mpr hd_ne) 2;
  have hd_lin : hb H ε d = H.toEuclideanLin d + (2 * ε) • d := (by simp [hb, map_add, map_smul]);
  rw [hd_lin, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hcurv;
  exact ⟨hd_ne, hd_g.le, (div_le_iff₀ hd_sq).mpr (by linarith)⟩
end Helpers
/-- **Output and complexity specification of Capped Conjugate Gradient**: for symmetric $H$,
$g \neq 0$, $\varepsilon > 0$, $\zeta \in (0, 1)$, and $U_0 = 0$, `Matrix.cappedCG H g ε ζ 0`
terminates within `Matrix.cappedCGIterBound (Fintype.card I) ‖H‖ ε ζ` iterations with
$0 \le U_{\mathrm{out}} \le \|H\|$, returning an approximate regularized Newton step (`sol`) or
a negative-curvature certificate (`nc`). -/
theorem cappedCG_spec {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.IsSymm) {g : EuclideanSpace ℝ I} (hg : g ≠ 0)
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) :
    let out := cappedCG H g ε ζ 0
    out.iters ≤ cappedCGIterBound (Fintype.card I) ‖H‖ ε ζ ∧ (0 ≤ out.uOut ∧ out.uOut ≤ ‖H‖) ∧
      (out.dtype = .sol → out.d ≠ 0 ∧ ε * ‖out.d‖ ^ 2 ≤ ⟪out.d, (H + (2 * ε) • 1).toEuclideanLin
        out.d⟫_ℝ ∧ ‖out.d‖ ≤ (11 / 10 : ℝ) * ε⁻¹ * ‖g‖ ∧ ⟪out.d, g⟫_ℝ = -⟪out.d, (H + (2 * ε) •
        1).toEuclideanLin out.d⟫_ℝ ∧ ‖(H + (2 * ε) • 1).toEuclideanLin out.d + g‖ ≤ ζ * ε *
        ‖out.d‖ / 2) ∧
      (out.dtype = .nc →
        out.d ≠ 0 ∧ ⟪out.d, g⟫_ℝ ≤ 0 ∧ ⟪out.d, H.toEuclideanLin out.d⟫_ℝ / ‖out.d‖ ^ 2 ≤ -ε) := by
  classical
  dsimp only [cappedCG]; split_ifs with hpre hex
  · refine ⟨Nat.zero_le _, ⟨le_rfl, norm_nonneg H⟩, (fun h ↦ by simp at h), fun _ ↦ nc_lt ?_ hpre⟩
    change ⟪-g, g⟫_ℝ < 0; rw [inner_neg_left, real_inner_self_eq_norm_sq];
    exact neg_neg_of_pos (pow_pos (norm_pos_iff.mpr hg) 2)
  · obtain ⟨k₀, hk₀1, hk₀B, hk₀_s⟩ := halt_le_bound hH hg hε hζ hpre
    set m := Nat.find hex; obtain ⟨hm1, hm_s⟩ := Nat.find_spec hex;
    have hm_B := (Nat.find_min' hex ⟨hk₀1, hk₀_s⟩).trans hk₀B
    have hAct := act_no_halt hH hg hε hζ.1.le le_rfl hpre fun k hk1 hkm ↦
      Option.not_isSome_iff_eq_none.mp fun hs ↦ Nat.find_min hex hkm ⟨hk1, hs⟩
    have hInv := inv_of_act hH g ε m hAct; set U := cu H g ε 0 m; have hU0 := u0_cu H g ε 0 m;
    have hUb : 0 ≤ U ∧ U ≤ ‖H‖ := ⟨hU0, cu_norm H g ε (norm_nonneg H) m⟩;
    have hym_g : ⟪cy H g ε m, g⟫_ℝ < 0 :=
      (by simpa only [show cy H g ε 0 = 0 from rfl, sub_zero] using sub_cy_g hH hm1 hAct);
    generalize hv : (sHalt H g ε ζ 0 m).get hm_s = v;
    have hst : sHalt H g ε ζ 0 m = some v := hv ▸ (Option.some_get hm_s).symm
    have hm_br4 (h4 : ‖cr H g ε m‖ > sqrt (cappedCGT U ε) * cappedCGTau U ε ^ ((m : ℝ) / 2) * ‖cr
      H g ε 0‖) (h3 : ¬ ⟪cp H g ε m, hb H ε (cp H g ε m)⟫_ℝ < ε * ‖cp H g ε m‖ ^ 2) : cAct H g ε
      (m + 1) := act_succ hH hε hAct (fun hr0 ↦ by
      rw [hr0, norm_zero] at h4; have hτ0 := (kt_props hU0 hε).2.1.le; linarith [show 0 ≤
        sqrt (cappedCGT U ε) * cappedCGTau U ε ^ ((m : ℝ) / 2) * ‖cr H g ε 0‖ by positivity])
      (not_lt.mp h3)
    dsimp only [sHalt] at hst; split_ifs at hst with h1 h2 h3 h4 h5
    · injection hst with hv; subst hv
      exact ⟨hm_B, hUb, (fun h ↦ by simp at h), fun _ ↦ nc_lt hym_g h1⟩
    · injection hst with hv; subst hv; refine ⟨hm_B, hUb, fun _ ↦ ?_, (fun h ↦ by simp at h)⟩
      set ym := cy H g ε m; set rm := cr H g ε m
      have hym_ne : ym ≠ 0 := fun h0 ↦ by simp [ym, h0] at hym_g
      have hcurv : ε * ‖ym‖ ^ 2 ≤ ⟪ym, hb H ε ym⟫_ℝ := not_lt.mp h1;
      have hrm_eq : rm = hb H ε ym + g := cr_eq_hb_g H g ε m;
      have hineq : ⟪ym, g⟫_ℝ = -⟪ym, hb H ε ym⟫_ℝ := (by
        have : ⟪ym, hb H ε ym⟫_ℝ + ⟪ym, g⟫_ℝ = 0 :=
          (by rw [← inner_add_right, ← hrm_eq, in_cy_cr hH le_rfl le_rfl hAct]); linarith);
      have hnorm : ‖ym‖ ≤ (11 / 10 : ℝ) * ε⁻¹ * ‖g‖ := (by
        have hcs : ⟪ym, hb H ε ym⟫_ℝ ≤ ‖ym‖ * ‖g‖ := (by
          rw [(show ⟪ym, hb H ε ym⟫_ℝ = ⟪-ym, g⟫_ℝ by rw [inner_neg_left]; linarith), ← norm_neg
            ym]; exact real_inner_le_norm (-ym) g);
        have h1_le : ε * ‖ym‖ ≤ ‖g‖ := (by nlinarith [hcurv, hcs, norm_pos_iff.mpr hym_ne]);
        have := (inv_mul_cancel_left₀ hε.ne' ‖ym‖) ▸ mul_le_mul_of_nonneg_left h1_le
          (inv_nonneg.mpr hε.le); linarith [show 0 ≤ ε⁻¹ * ‖g‖ by positivity]);
      have hres : ‖hb H ε ym + g‖ ≤ ζ * ε * ‖ym‖ / 2 := (by
        rw [← hrm_eq]; set κ := cappedCGKappa U ε; have hκ := (kt_props hU0 hε).1;
        have hζ0 := hζ.1; have hrm_le : ‖rm‖ ≤ (ζ / (3 * κ)) * ‖g‖ := h2;
        have hHb := nhb_le hε (nH_le_cu H g ε 0 (le_refl m)).2.1;
        have htri : ‖g‖ ≤ ‖rm‖ + ‖hb H ε ym‖ :=
          (by rw [show g = rm - hb H ε ym by rw [hrm_eq]; abel]; exact norm_sub_le _ _);
        have hfr : ζ / (3 * κ) ≤ 1 / 6 :=
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hζ.2, hκ]);
        have h6 : ‖rm‖ ≤ ‖g‖ / 6 := hrm_le.trans ((mul_le_mul_of_nonneg_right hfr (norm_nonneg
          g)).trans_eq (by ring)); have hg_le : ‖g‖ ≤ (6 / 5 : ℝ) * κ * ε * ‖ym‖ := (by linarith);
        have hmul : (ζ / (3 * κ)) * ((6 / 5 : ℝ) * κ * ε * ‖ym‖) = (2 / 5 : ℝ) * ζ * ε * ‖ym‖ :=
          (by field_simp [(show κ ≠ 0 by linarith)]; ring);
        have := hrm_le.trans ((mul_le_mul_of_nonneg_left hg_le (by positivity)).trans_eq hmul);
        linarith [show 0 ≤ ζ * ε * ‖ym‖ by positivity]); exact ⟨hym_ne, hcurv, hnorm, hineq, hres⟩
    · injection hst with hv; subst hv; refine ⟨hm_B, hUb, (fun h ↦ by simp at h), fun _ ↦ ?_⟩
      have hκ := (kt_props hU0 hε).1;
      have hrp := (mul_pos (div_pos hζ.1 (by linarith)) (norm_pos_iff.mpr hg)).trans (not_le.mp
        h2);
      exact nc_lt (by rw [in_cp_g hAct hInv m le_rfl]; exact neg_neg_of_pos (pow_pos hrp 2)) h3
    · injection hst with hv; subst hv; refine ⟨hm_B, hUb, (fun h ↦ by simp at h), fun _ ↦ ?_⟩
      have hs := Nat.find_spec h5;
      exact nc_lt (sub_cy_g hH (Nat.lt_succ_of_lt hs.1) (hm_br4 h4 h3)) hs.2
    · exact absurd (nc_branch4 hH hε le_rfl hm1 (hm_br4 h4 h3) (not_lt.mp h3) h4) h5
  · obtain ⟨k₀, hk₀1, _, hk₀_s⟩ := halt_le_bound hH hg hε hζ hpre
    exact absurd ⟨k₀, hk₀1, hk₀_s⟩ hex

/-- Concrete $2 \times 2$ witnesses demonstrating that `Matrix.cappedCG` produces `.sol` on a
positive definite matrix and `.nc` on an indefinite matrix. -/
theorem exists_cappedCG_sol_and_nc_fin_two : (∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace
    ℝ (Fin 2)), H.PosDef ∧ g ≠ 0 ∧ (cappedCG H g 1 (1 / 2) 0).dtype = .sol) ∧ (∃ (H : Matrix (Fin
    2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)), H.IsSymm ∧ g ≠ 0 ∧ (cappedCG H g 1 (1 / 2)
    0).dtype = .nc) := by
  have hne : ∀ b : ℝ, (WithLp.toLp 2 ![1, b] : E (Fin 2)) ≠ 0 := fun b h0 ↦ (by
    have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this);
  have hquad : ∀ (a b : ℝ) (x : E (Fin 2)), ⟪x, (diagonal ![a, b]).toEuclideanLin x⟫_ℝ = a *
    (x.ofLp 0) ^ 2 + b * (x.ofLp 1) ^ 2 := (by
    intro a b x;
    change star ((diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) ⬝ᵥ x.ofLp = _;
    simp only [star_trivial, Fin.sum_univ_two, dotProduct, mulVec, diagonal_apply, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_mul, add_zero, zero_add, cons_val_zero,
      cons_val_one]; ring)
  constructor
  · have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    refine ⟨diagonal ![2, 4], WithLp.toLp 2 ![1, 1], PosDef.diagonal
      (fun i ↦ by fin_cases i <;> norm_num), hne 1, ?_⟩
    have hsp := cappedCG_spec (isSymm_diagonal ![2, 4]) (hne 1) zero_lt_one (⟨(by norm_num),
      (by norm_num)⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1);
    set out := cappedCG (diagonal ![2, 4]) (WithLp.toLp 2 ![1, 1]) 1 (1 / 2) 0
    cases hdt : out.dtype with
    | sol => rfl
    | nc =>
      obtain ⟨hd0, _, hnc⟩ := hsp.2.2.2 hdt; have hsq := pow_pos (norm_pos_iff.mpr hd0) 2;
      linarith [(div_le_iff₀ hsq).mp hnc, hquad 2 4 out.d, sq_nonneg (out.d.ofLp 0), sq_nonneg
        (out.d.ofLp 1)]
  · set H₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(-4 : ℝ), 2]
    set g₂ : E (Fin 2) := WithLp.toLp 2 ![1, 0]; refine ⟨H₂, g₂, isSymm_diagonal _, hne 0, ?_⟩
    have hcurv : ⟪cp H₂ g₂ 1 0, hb H₂ 1 (cp H₂ g₂ 1 0)⟫_ℝ < 1 * ‖cp H₂ g₂ 1 0‖ ^ 2 := (by
      change ⟪-g₂, (H₂ + (2 * (1 : ℝ)) • 1).toEuclideanLin (-g₂)⟫_ℝ < (1 : ℝ) * ‖-g₂‖ ^ 2
      have hlin : (H₂ + (2 * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (-g₂) =
          -(H₂.toEuclideanLin g₂ + (2 : ℝ) • g₂) := by simp [map_add, map_smul]; abel
      rw [norm_neg, ← real_inner_self_eq_norm_sq, hlin, inner_neg_left, inner_neg_right, neg_neg,
        inner_add_right, inner_smul_right];
      have hg2 : ⟪g₂, g₂⟫_ℝ = 1 :=
        (by change star g₂.ofLp ⬝ᵥ g₂.ofLp = 1; simp [g₂, Fin.sum_univ_two, dotProduct]);
      have hH2 : ⟪g₂, H₂.toEuclideanLin g₂⟫_ℝ = -4 :=
        (by rw [show H₂ = diagonal ![(-4 : ℝ), 2] from rfl, hquad]; simp [g₂]); linarith);
    dsimp only [cappedCG]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcurv h]

section Measurability

private lemma measurable_natFind_ite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : α → ℕ → Prop) [∀ a n, Decidable (P a n)] [∀ a, Decidable (∃ n, P a n)]
    (hP : ∀ n, MeasurableSet {a | P a n})
    (f : ℕ → α → β) (hf : ∀ n, Measurable (f n))
    (d : α → β) (hd : Measurable d) :
    Measurable (fun a ↦ if h : ∃ n, P a n then f (Nat.find h) a else d a) := by
  intro s hs
  have hdisj : (fun a ↦ if h : ∃ n, P a n then f (Nat.find h) a else d a) ⁻¹' s =
      (⋃ n : ℕ, ({a | P a n} ∩ ⋂ k < n, {a | ¬ P a k}) ∩ f n ⁻¹' s) ∪
        (d ⁻¹' s ∩ (⋃ n : ℕ, {a | P a n})ᶜ) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_exists]
    by_cases hex : ∃ n, P a n
    · have hspec : P a (Nat.find hex) := Nat.find_spec hex
      have hmin : ∀ k < Nat.find hex, ¬ P a k := fun k hk ↦ Nat.find_min hex hk
      split_ifs
      constructor
      · intro hfa
        exact Or.inl ⟨Nat.find hex, ⟨hspec, hmin⟩, hfa⟩
      · rintro (⟨n, ⟨hn, hnk⟩, hfa⟩ | ⟨_, hnone⟩)
        · obtain rfl : n = Nat.find hex := le_antisymm
            (not_lt.mp fun hlt ↦ hnk _ hlt hspec) (Nat.find_min' hex hn)
          exact hfa
        · exact absurd hex (not_exists.mpr hnone)
    · split_ifs
      have hnone : ∀ n, ¬ P a n := not_exists.mp hex
      constructor
      · intro hda
        exact Or.inr ⟨hda, hnone⟩
      · rintro (⟨n, ⟨hn, _⟩, _⟩ | ⟨hda, _⟩)
        · exact absurd hn (hnone n)
        · exact hda
  rw [hdisj]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n ↦ ?_) ?_
  · exact ((hP n).inter (MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ (hP k).compl)).inter (hf n hs)
  · exact (hd hs).inter (MeasurableSet.iUnion hP).compl

private lemma measurable_ite' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p : α → Prop} (dp : DecidablePred p) {f g : α → β}
    (hp : MeasurableSet {a | p a}) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ @ite β (p a) (dp a) (f a) (g a)) := by
  intro s hs
  have hpre : (fun a ↦ @ite β (p a) (dp a) (f a) (g a)) ⁻¹' s =
      ({a | p a} ∩ f ⁻¹' s) ∪ ({a | p a}ᶜ ∩ g ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    by_cases hpa : p a
    · simp only [hpa, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    · simp only [hpa, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  rw [hpre]
  exact (hp.inter (hf hs)).union (hp.compl.inter (hg hs))

private lemma option_get_eq_elim {α β : Type*} (o : Option α) (h : o.isSome) (fb : β)
    (φ : α → β) : φ (o.get h) = o.elim fb φ := by
  cases o <;> simp at h ⊢

private lemma natFind_eq_of_dec {p : ℕ → Prop} (d₁ d₂ : DecidablePred p) (h : ∃ n, p n) :
    @Nat.find p d₁ h = @Nat.find p d₂ h :=
  le_antisymm (@Nat.find_min' p d₁ h _ (@Nat.find_spec p d₂ h))
    (@Nat.find_min' p d₂ h _ (@Nat.find_spec p d₁ h))

private lemma measurable_ofLp_apply {α I : Type*} [MeasurableSpace α]
    {v : α → E I} (hv : Measurable v) (j : I) :
    Measurable (fun a ↦ (v a).ofLp j) :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (I → ℝ)).comp hv)

private lemma measurable_toLp_fun {α I : Type*} [MeasurableSpace α]
    {f : α → I → ℝ} (hf : ∀ i, Measurable (fun a ↦ f a i)) :
    Measurable (fun a ↦ WithLp.toLp 2 (f a)) :=
  (WithLp.measurable_toLp 2 (I → ℝ)).comp (measurable_pi_iff.mpr hf)

private lemma measurable_norm' {α I : Type*} [MeasurableSpace α] [Fintype I]
    {v : α → E I} (hv : Measurable v) :
    Measurable (fun a ↦ ‖v a‖) :=
  continuous_norm.measurable.comp hv

private lemma measurable_toEuclideanLin_eval {α I : Type*} [MeasurableSpace α]
    [Fintype I] [DecidableEq I] {H : α → Matrix I I ℝ} {v : α → E I}
    (hH : Measurable H) (hv : Measurable v) :
    Measurable (fun a ↦ (H a).toEuclideanLin (v a)) := by
  have heq : (fun a ↦ (H a).toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun i ↦ ∑ j : I, H a i j * (v a).ofLp j) := by
    ext a i
    rfl
  rw [heq]
  refine measurable_toLp_fun fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (hH.eval_matrix (i := i) (j := j)).mul (measurable_ofLp_apply hv j)

private lemma measurable_hb_eval {α I : Type*} [MeasurableSpace α]
    [Fintype I] [DecidableEq I] (ε : ℝ) {H : α → Matrix I I ℝ} {v : α → E I}
    (hH : Measurable H) (hv : Measurable v) :
    Measurable (fun a ↦ hb (H a) ε (v a)) := by
  have heq : (fun a ↦ hb (H a) ε (v a)) = fun a ↦ (H a).toEuclideanLin (v a) + (2 * ε) • v a := by
    ext a i
    simp [hb, map_add, map_smul]
  rw [heq]
  exact (measurable_toEuclideanLin_eval hH hv).add (hv.const_smul (2 * ε))

private lemma measurable_inner_eval {α I : Type*} [MeasurableSpace α] [Fintype I]
    {u v : α → E I} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ ⟪u a, v a⟫_ℝ) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp (hu.prodMk hv)

private lemma measurable_cSt {I : Type*} [Fintype I] [DecidableEq I] (ε : ℝ) :
    ∀ k : ℕ, Measurable (fun p : Matrix I I ℝ × E I ↦ cSt p.1 p.2 ε k)
  | 0 => measurable_const.prodMk (measurable_snd.prodMk measurable_snd.neg)
  | k + 1 => by
      have ih := measurable_cSt (I := I) ε k
      have hy : Measurable (fun p : Matrix I I ℝ × E I ↦ (cSt p.1 p.2 ε k).1) := ih.fst
      have hr : Measurable (fun p : Matrix I I ℝ × E I ↦ (cSt p.1 p.2 ε k).2.1) := ih.snd.fst
      have hp : Measurable (fun p : Matrix I I ℝ × E I ↦ (cSt p.1 p.2 ε k).2.2) := ih.snd.snd
      have hHp : Measurable (fun p : Matrix I I ℝ × E I ↦
          hb p.1 ε (cSt p.1 p.2 ε k).2.2) := measurable_hb_eval ε measurable_fst hp
      have hα : Measurable (fun p : Matrix I I ℝ × E I ↦
          ‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
            hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) :=
        ((measurable_norm' hr).pow_const 2).div (measurable_inner_eval hp hHp)
      have hrn : Measurable (fun p : Matrix I I ℝ × E I ↦
          (cSt p.1 p.2 ε k).2.1 +
            (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
              hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • hb p.1 ε (cSt p.1 p.2 ε k).2.2) :=
        hr.add (hα.smul hHp)
      have hyn : Measurable (fun p : Matrix I I ℝ × E I ↦
          (cSt p.1 p.2 ε k).1 +
            (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
              hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • (cSt p.1 p.2 ε k).2.2) :=
        hy.add (hα.smul hp)
      have hpn_pre : Measurable (fun p : Matrix I I ℝ × E I ↦
          -((cSt p.1 p.2 ε k).2.1 +
            (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
              hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • hb p.1 ε (cSt p.1 p.2 ε k).2.2) +
            (‖(cSt p.1 p.2 ε k).2.1 +
              (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
                hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • hb p.1 ε (cSt p.1 p.2 ε k).2.2‖ ^ 2 /
              ‖(cSt p.1 p.2 ε k).2.1‖ ^ 2) • (cSt p.1 p.2 ε k).2.2) :=
        hrn.neg.add ((((measurable_norm' hrn).pow_const 2).div
          ((measurable_norm' hr).pow_const 2)).smul hp)
      have heq : (fun p : Matrix I I ℝ × E I ↦ cSt p.1 p.2 ε (k + 1)) =
          fun p ↦ (
            (cSt p.1 p.2 ε k).1 +
              (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
                hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • (cSt p.1 p.2 ε k).2.2,
            (cSt p.1 p.2 ε k).2.1 +
              (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
                hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • hb p.1 ε (cSt p.1 p.2 ε k).2.2,
            -((cSt p.1 p.2 ε k).2.1 +
              (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
                hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • hb p.1 ε (cSt p.1 p.2 ε k).2.2) +
              (‖(cSt p.1 p.2 ε k).2.1 +
                (‖(cSt p.1 p.2 ε k).2.1‖ ^ 2 / ⟪(cSt p.1 p.2 ε k).2.2,
                  hb p.1 ε (cSt p.1 p.2 ε k).2.2⟫_ℝ) • hb p.1 ε (cSt p.1 p.2 ε k).2.2‖ ^ 2 /
                ‖(cSt p.1 p.2 ε k).2.1‖ ^ 2) • (cSt p.1 p.2 ε k).2.2) := by
        funext p
        dsimp only [cSt]
      rw [heq]
      exact hyn.prodMk (hrn.prodMk hpn_pre)

private lemma measurable_cy {I : Type*} [Fintype I] [DecidableEq I] (ε : ℝ) (k : ℕ) :
    Measurable (fun p : Matrix I I ℝ × E I ↦ cy p.1 p.2 ε k) :=
  (measurable_cSt (I := I) ε k).fst

private lemma measurable_cr {I : Type*} [Fintype I] [DecidableEq I] (ε : ℝ) (k : ℕ) :
    Measurable (fun p : Matrix I I ℝ × E I ↦ cr p.1 p.2 ε k) :=
  (measurable_cSt (I := I) ε k).snd.fst

private lemma measurable_cp {I : Type*} [Fintype I] [DecidableEq I] (ε : ℝ) (k : ℕ) :
    Measurable (fun p : Matrix I I ℝ × E I ↦ cp p.1 p.2 ε k) :=
  (measurable_cSt (I := I) ε k).snd.snd

private lemma measurable_uUpd {α I : Type*} [MeasurableSpace α] [Fintype I] [DecidableEq I]
    {H : α → Matrix I I ℝ} {U : α → ℝ} {v : α → E I}
    (hH : Measurable H) (hU : Measurable U) (hv : Measurable v) :
    Measurable (fun a ↦ uUpd (H a) (U a) (v a)) := by
  have hHv := measurable_norm' (measurable_toEuclideanLin_eval hH hv)
  have hvn := measurable_norm' hv
  have hcond : MeasurableSet {a | ‖(H a).toEuclideanLin (v a)‖ > U a * ‖v a‖} :=
    measurableSet_lt (hU.mul hvn) hHv
  exact Measurable.ite hcond (hHv.div hvn) hU

private lemma measurable_cu {I : Type*} [Fintype I] [DecidableEq I] (ε U₀ : ℝ) :
    ∀ m : ℕ, Measurable (fun p : Matrix I I ℝ × E I ↦ cu p.1 p.2 ε U₀ m)
  | 0 => measurable_uUpd measurable_fst measurable_const (measurable_cp (I := I) ε 0)
  | j + 1 =>
      measurable_uUpd measurable_fst
        (measurable_uUpd measurable_fst
          (measurable_uUpd measurable_fst (measurable_cu (I := I) ε U₀ j)
            (measurable_cp (I := I) ε (j + 1)))
          (measurable_cy (I := I) ε (j + 1)))
        (measurable_cr (I := I) ε (j + 1))

private lemma measurable_sHalt_elim {I β : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace β] (ε ζ U₀ : ℝ) (m : ℕ) (φ : CappedCGOutput I → β)
    (hφ : Measurable (fun q : E I × CappedCGDirType × ℕ × ℝ ↦
      φ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩)) (fb : β) :
    Measurable (fun p : Matrix I I ℝ × E I ↦ (sHalt p.1 p.2 ε ζ U₀ m).elim fb φ) := by
  classical
  have hU : Measurable (fun p : Matrix I I ℝ × E I ↦ cu p.1 p.2 ε U₀ m) :=
    measurable_cu (I := I) ε U₀ m
  have hym : Measurable (fun p : Matrix I I ℝ × E I ↦ cy p.1 p.2 ε m) :=
    measurable_cy (I := I) ε m
  have hrm : Measurable (fun p : Matrix I I ℝ × E I ↦ cr p.1 p.2 ε m) :=
    measurable_cr (I := I) ε m
  have hpm : Measurable (fun p : Matrix I I ℝ × E I ↦ cp p.1 p.2 ε m) :=
    measurable_cp (I := I) ε m
  have hr0 : Measurable (fun p : Matrix I I ℝ × E I ↦ cr p.1 p.2 ε 0) :=
    measurable_cr (I := I) ε 0
  have hyn : Measurable (fun p : Matrix I I ℝ × E I ↦ cy p.1 p.2 ε (m + 1)) :=
    measurable_cy (I := I) ε (m + 1)
  have hHym := measurable_hb_eval ε measurable_fst hym
  have hHpm := measurable_hb_eval ε measurable_fst hpm
  have hc1 : MeasurableSet {p : Matrix I I ℝ × E I |
      ⟪cy p.1 p.2 ε m, hb p.1 ε (cy p.1 p.2 ε m)⟫_ℝ < ε * ‖cy p.1 p.2 ε m‖ ^ 2} :=
    measurableSet_lt (measurable_inner_eval hym hHym)
      (measurable_const.mul ((measurable_norm' hym).pow_const 2))
  have hZ : Measurable (fun p : Matrix I I ℝ × E I ↦
      cappedCGZetaHat (cu p.1 p.2 ε U₀ m) ε ζ) :=
    measurable_const.div (measurable_const.mul ((hU.add measurable_const).div_const ε))
  have hc2 : MeasurableSet {p : Matrix I I ℝ × E I |
      ‖cr p.1 p.2 ε m‖ ≤ cappedCGZetaHat (cu p.1 p.2 ε U₀ m) ε ζ * ‖cr p.1 p.2 ε 0‖} :=
    measurableSet_le (measurable_norm' hrm) (hZ.mul (measurable_norm' hr0))
  have hc3 : MeasurableSet {p : Matrix I I ℝ × E I |
      ⟪cp p.1 p.2 ε m, hb p.1 ε (cp p.1 p.2 ε m)⟫_ℝ < ε * ‖cp p.1 p.2 ε m‖ ^ 2} :=
    measurableSet_lt (measurable_inner_eval hpm hHpm)
      (measurable_const.mul ((measurable_norm' hpm).pow_const 2))
  have hK : Measurable (fun p : Matrix I I ℝ × E I ↦ cappedCGKappa (cu p.1 p.2 ε U₀ m) ε) :=
    (hU.add measurable_const).div_const ε
  have hτ : Measurable (fun p : Matrix I I ℝ × E I ↦ cappedCGTau (cu p.1 p.2 ε U₀ m) ε) :=
    (Real.continuous_sqrt.measurable.comp hK).div
      ((Real.continuous_sqrt.measurable.comp hK).add measurable_const)
  have hT : Measurable (fun p : Matrix I I ℝ × E I ↦ cappedCGT (cu p.1 p.2 ε U₀ m) ε) :=
    (measurable_const.mul (hK.pow_const 4)).div
      ((measurable_const.sub (Real.continuous_sqrt.measurable.comp hτ)).pow_const 2)
  have hτp : Measurable (fun p : Matrix I I ℝ × E I ↦
      (cappedCGTau (cu p.1 p.2 ε U₀ m) ε) ^ ((m : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).measurable.comp hτ
  have hc4 : MeasurableSet {p : Matrix I I ℝ × E I |
      ‖cr p.1 p.2 ε m‖ > Real.sqrt (cappedCGT (cu p.1 p.2 ε U₀ m) ε) *
        (cappedCGTau (cu p.1 p.2 ε U₀ m) ε) ^ ((m : ℝ) / 2) * ‖cr p.1 p.2 ε 0‖} :=
    measurableSet_lt (((Real.continuous_sqrt.measurable.comp hT).mul hτp).mul
      (measurable_norm' hr0)) (measurable_norm' hrm)
  have hbr4_pred : ∀ i : ℕ, MeasurableSet {p : Matrix I I ℝ × E I |
      i < m ∧ ⟪cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i,
        hb p.1 ε (cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)⟫_ℝ <
        ε * ‖cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i‖ ^ 2} := fun i ↦ by
    have hdiff : Measurable (fun p : Matrix I I ℝ × E I ↦
        cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i) := hyn.sub (measurable_cy (I := I) ε i)
    have hHdiff := measurable_hb_eval ε measurable_fst hdiff
    have hm_ineq : MeasurableSet {p : Matrix I I ℝ × E I |
        ⟪cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i,
          hb p.1 ε (cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)⟫_ℝ <
          ε * ‖cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i‖ ^ 2} :=
      measurableSet_lt (measurable_inner_eval hdiff hHdiff)
        (measurable_const.mul ((measurable_norm' hdiff).pow_const 2))
    by_cases him : i < m
    · have hset : {p : Matrix I I ℝ × E I |
          i < m ∧ ⟪cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i,
            hb p.1 ε (cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)⟫_ℝ <
            ε * ‖cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i‖ ^ 2} =
          {p : Matrix I I ℝ × E I |
            ⟪cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i,
              hb p.1 ε (cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)⟫_ℝ <
              ε * ‖cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i‖ ^ 2} := by
        ext p; simp [him]
      rw [hset]
      exact hm_ineq
    · have hset : {p : Matrix I I ℝ × E I |
          i < m ∧ ⟪cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i,
            hb p.1 ε (cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)⟫_ℝ <
            ε * ‖cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i‖ ^ 2} = ∅ := by
        ext p; simp [him]
      rw [hset]
      exact MeasurableSet.empty
  have hbr4_vec : Measurable (fun p : Matrix I I ℝ × E I ↦
      let yn := cy p.1 p.2 ε (m + 1)
      let idx := if h : ∃ i < m, ⟪yn - cy p.1 p.2 ε i, hb p.1 ε (yn - cy p.1 p.2 ε i)⟫_ℝ <
          ε * ‖yn - cy p.1 p.2 ε i‖ ^ 2 then Nat.find h else 0
      yn - cy p.1 p.2 ε idx) := by
    have hfind := measurable_natFind_ite _ hbr4_pred
      (fun i p ↦ cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)
      (fun i ↦ hyn.sub (measurable_cy (I := I) ε i))
      (fun p ↦ cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε 0)
      (hyn.sub (measurable_cy (I := I) ε 0))
    have heq : (fun p : Matrix I I ℝ × E I ↦
        let yn := cy p.1 p.2 ε (m + 1)
        let idx := if h : ∃ i < m, ⟪yn - cy p.1 p.2 ε i, hb p.1 ε (yn - cy p.1 p.2 ε i)⟫_ℝ <
            ε * ‖yn - cy p.1 p.2 ε i‖ ^ 2 then Nat.find h else 0
        yn - cy p.1 p.2 ε idx) =
        fun p ↦ if h : ∃ i, i < m ∧ ⟪cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i,
            hb p.1 ε (cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i)⟫_ℝ <
            ε * ‖cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε i‖ ^ 2 then
          cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε (Nat.find h)
        else cy p.1 p.2 ε (m + 1) - cy p.1 p.2 ε 0 := by
      funext p
      dsimp only
      split_ifs <;> rfl
    rw [heq]
    exact hfind
  have hf1 : Measurable (fun p : Matrix I I ℝ × E I ↦
      φ ⟨cy p.1 p.2 ε m, .nc, m, cu p.1 p.2 ε U₀ m⟩) :=
    hφ.comp (hym.prodMk (measurable_const.prodMk (measurable_const.prodMk hU)))
  have hf2 : Measurable (fun p : Matrix I I ℝ × E I ↦
      φ ⟨cy p.1 p.2 ε m, .sol, m, cu p.1 p.2 ε U₀ m⟩) :=
    hφ.comp (hym.prodMk (measurable_const.prodMk (measurable_const.prodMk hU)))
  have hf3 : Measurable (fun p : Matrix I I ℝ × E I ↦
      φ ⟨cp p.1 p.2 ε m, .nc, m, cu p.1 p.2 ε U₀ m⟩) :=
    hφ.comp (hpm.prodMk (measurable_const.prodMk (measurable_const.prodMk hU)))
  have hf4 : Measurable (fun p : Matrix I I ℝ × E I ↦
      φ ⟨let yn := cy p.1 p.2 ε (m + 1)
        let idx := if h : ∃ i < m, ⟪yn - cy p.1 p.2 ε i, hb p.1 ε (yn - cy p.1 p.2 ε i)⟫_ℝ <
            ε * ‖yn - cy p.1 p.2 ε i‖ ^ 2 then Nat.find h else 0
        yn - cy p.1 p.2 ε idx, .nc, m, cu p.1 p.2 ε U₀ m⟩) :=
    hφ.comp (hbr4_vec.prodMk (measurable_const.prodMk (measurable_const.prodMk hU)))
  have hite := measurable_ite' (Classical.decPred _) hc1 hf1
    (measurable_ite' (Classical.decPred _) hc2 hf2
      (measurable_ite' (Classical.decPred _) hc3 hf3
        (measurable_ite' (Classical.decPred _) hc4 hf4 (measurable_const (a := fb)))))
  refine Eq.subst (motive := Measurable) (?_ : _ = fun p : Matrix I I ℝ × E I ↦
      (sHalt p.1 p.2 ε ζ U₀ m).elim fb φ) hite
  funext p
  dsimp only [sHalt]
  split_ifs <;> rfl

private lemma cappedCG_elim_eq {I β : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (g : E I) (ε ζ U₀ : ℝ) (φ : CappedCGOutput I → β)
    (d₀ : Decidable (⟪cp H g ε 0, hb H ε (cp H g ε 0)⟫_ℝ < ε * ‖cp H g ε 0‖ ^ 2))
    (d_ex : Decidable (∃ n, 1 ≤ n ∧ (sHalt H g ε ζ U₀ n).isSome))
    (d_n : ∀ n, Decidable (1 ≤ n ∧ (sHalt H g ε ζ U₀ n).isSome)) :
    φ (cappedCG H g ε ζ U₀) =
      @ite β (⟪cp H g ε 0, hb H ε (cp H g ε 0)⟫_ℝ < ε * ‖cp H g ε 0‖ ^ 2) d₀
        (φ ⟨cp H g ε 0, .nc, 0, U₀⟩)
        (@dite β (∃ n, 1 ≤ n ∧ (sHalt H g ε ζ U₀ n).isSome) d_ex
          (fun h ↦ (sHalt H g ε ζ U₀ (@Nat.find _ d_n h)).elim (φ ⟨0, .sol, 0, U₀⟩) φ)
          (fun _ ↦ φ ⟨0, .sol, 0, U₀⟩)) := by
  dsimp only [cappedCG]
  by_cases h0 : ⟪cp H g ε 0, hb H ε (cp H g ε 0)⟫_ℝ < ε * ‖cp H g ε 0‖ ^ 2
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases hex : ∃ n, 1 ≤ n ∧ (sHalt H g ε ζ U₀ n).isSome
    · simp only [hex, ↓reduceDIte]
      generalize_proofs hp1
      rw [option_get_eq_elim _ hp1 (φ ⟨0, .sol, 0, U₀⟩) φ, natFind_eq_of_dec _ _ hex]
    · simp only [hex, ↓reduceDIte]

private lemma measurableSet_sHalt_isSome {I : Type*} [Fintype I] [DecidableEq I]
    (ε ζ U₀ : ℝ) (m : ℕ) :
    MeasurableSet {p : Matrix I I ℝ × E I | 1 ≤ m ∧ (sHalt p.1 p.2 ε ζ U₀ m).isSome} := by
  have hm_elim : Measurable (fun p : Matrix I I ℝ × E I ↦
      (sHalt p.1 p.2 ε ζ U₀ m).elim false (fun _ ↦ true)) :=
    measurable_sHalt_elim ε ζ U₀ m (fun _ ↦ true) measurable_const false
  have hm : Measurable (fun p : Matrix I I ℝ × E I ↦ (sHalt p.1 p.2 ε ζ U₀ m).isSome) := by
    refine Eq.subst (motive := Measurable) (?_ : _ =
        fun p : Matrix I I ℝ × E I ↦ (sHalt p.1 p.2 ε ζ U₀ m).isSome) hm_elim
    funext p
    cases sHalt p.1 p.2 ε ζ U₀ m <;> rfl
  by_cases h1m : 1 ≤ m
  · have hset : {p : Matrix I I ℝ × E I | 1 ≤ m ∧ (sHalt p.1 p.2 ε ζ U₀ m).isSome} =
        (fun p : Matrix I I ℝ × E I ↦ (sHalt p.1 p.2 ε ζ U₀ m).isSome) ⁻¹' {true} := by
      ext p; simp [h1m]
    rw [hset]
    exact hm (measurableSet_singleton true)
  · have hset : {p : Matrix I I ℝ × E I | 1 ≤ m ∧ (sHalt p.1 p.2 ε ζ U₀ m).isSome} = ∅ := by
      ext p; simp [h1m]
    rw [hset]
    exact MeasurableSet.empty

private lemma measurable_cappedCG_map {I β : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace β] (ε ζ U₀ : ℝ) (φ : CappedCGOutput I → β)
    (hφ : Measurable (fun q : E I × CappedCGDirType × ℕ × ℝ ↦
      φ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩)) :
    Measurable (fun p : Matrix I I ℝ × E I ↦ φ (cappedCG p.1 p.2 ε ζ U₀)) := by
  let p0Pred : Matrix I I ℝ × E I → Prop :=
    fun p ↦ ⟪cp p.1 p.2 ε 0, hb p.1 ε (cp p.1 p.2 ε 0)⟫_ℝ < ε * ‖cp p.1 p.2 ε 0‖ ^ 2
  let d0 : DecidablePred p0Pred := Classical.decPred p0Pred
  let P_halt : Matrix I I ℝ × E I → ℕ → Prop :=
    fun p m ↦ 1 ≤ m ∧ (sHalt p.1 p.2 ε ζ U₀ m).isSome
  let dP : ∀ p m, Decidable (P_halt p m) := fun p ↦ Classical.decPred (P_halt p)
  let dEx : ∀ p, Decidable (∃ m, P_halt p m) := fun p ↦ Classical.dec (∃ m, P_halt p m)
  have hp0 := measurable_cp (I := I) ε 0
  have hHp0 := measurable_hb_eval ε measurable_fst hp0
  have hc0 : MeasurableSet {p : Matrix I I ℝ × E I | p0Pred p} :=
    measurableSet_lt (measurable_inner_eval hp0 hHp0)
      (measurable_const.mul ((measurable_norm' hp0).pow_const 2))
  let fb : β := φ ⟨0, .sol, 0, U₀⟩
  have hf_m : ∀ m : ℕ, Measurable (fun p : Matrix I I ℝ × E I ↦
      (sHalt p.1 p.2 ε ζ U₀ m).elim fb φ) :=
    fun m ↦ measurable_sHalt_elim ε ζ U₀ m φ hφ fb
  have hf0 : Measurable (fun p : Matrix I I ℝ × E I ↦ φ ⟨cp p.1 p.2 ε 0, .nc, 0, U₀⟩) :=
    hφ.comp (hp0.prodMk (measurable_const (a := (CappedCGDirType.nc, 0, U₀))))
  have hfind : Measurable (fun p : Matrix I I ℝ × E I ↦
      @dite β (∃ n, P_halt p n) (dEx p)
        (fun h ↦ (sHalt p.1 p.2 ε ζ U₀ (@Nat.find (P_halt p) (dP p) h)).elim fb φ)
        (fun _ ↦ fb)) :=
    @measurable_natFind_ite (Matrix I I ℝ × E I) β _ _ P_halt dP dEx
      (measurableSet_sHalt_isSome ε ζ U₀)
      (fun m p ↦ (sHalt p.1 p.2 ε ζ U₀ m).elim fb φ) hf_m (fun _ ↦ fb) measurable_const
  have hite : Measurable (fun p : Matrix I I ℝ × E I ↦
      @ite β (p0Pred p) (d0 p) (φ ⟨cp p.1 p.2 ε 0, .nc, 0, U₀⟩)
        (@dite β (∃ n, P_halt p n) (dEx p)
          (fun h ↦ (sHalt p.1 p.2 ε ζ U₀ (@Nat.find (P_halt p) (dP p) h)).elim fb φ)
          (fun _ ↦ fb))) :=
    measurable_ite' d0 hc0 hf0 hfind
  have heq : (fun p : Matrix I I ℝ × E I ↦
      @ite β (p0Pred p) (d0 p) (φ ⟨cp p.1 p.2 ε 0, .nc, 0, U₀⟩)
        (@dite β (∃ n, P_halt p n) (dEx p)
          (fun h ↦ (sHalt p.1 p.2 ε ζ U₀ (@Nat.find (P_halt p) (dP p) h)).elim fb φ)
          (fun _ ↦ fb))) =
      fun p : Matrix I I ℝ × E I ↦ φ (cappedCG p.1 p.2 ε ζ U₀) := by
    funext p
    exact (cappedCG_elim_eq p.1 p.2 ε ζ U₀ φ (d0 p) (dEx p) (dP p)).symm
  exact heq ▸ hite

/-- Joint Borel measurability of `(H, g) ↦ (Matrix.cappedCG H g ε ζ U₀).d`. -/
theorem measurable_cappedCG_d {I : Type*} [Fintype I] [DecidableEq I] (ε ζ U₀ : ℝ) :
    Measurable (fun p : Matrix I I ℝ × EuclideanSpace ℝ I ↦ (cappedCG p.1 p.2 ε ζ U₀).d) :=
  measurable_cappedCG_map ε ζ U₀ (·.d) measurable_fst

/-- Joint Borel measurability of `(H, g) ↦ (Matrix.cappedCG H g ε ζ U₀).dtype`. -/
theorem measurable_cappedCG_dtype {I : Type*} [Fintype I] [DecidableEq I] (ε ζ U₀ : ℝ) :
    Measurable (fun p : Matrix I I ℝ × EuclideanSpace ℝ I ↦
      (cappedCG p.1 p.2 ε ζ U₀).dtype) :=
  measurable_cappedCG_map ε ζ U₀ (·.dtype) measurable_snd.fst

/-- Joint Borel measurability of `(H, g) ↦ (Matrix.cappedCG H g ε ζ U₀).iters`. -/
theorem measurable_cappedCG_iters {I : Type*} [Fintype I] [DecidableEq I] (ε ζ U₀ : ℝ) :
    Measurable (fun p : Matrix I I ℝ × EuclideanSpace ℝ I ↦
      (cappedCG p.1 p.2 ε ζ U₀).iters) :=
  measurable_cappedCG_map ε ζ U₀ (·.iters) measurable_snd.snd.fst

/-- Joint Borel measurability of `(H, g) ↦ (Matrix.cappedCG H g ε ζ U₀).uOut`. -/
theorem measurable_cappedCG_uOut {I : Type*} [Fintype I] [DecidableEq I] (ε ζ U₀ : ℝ) :
    Measurable (fun p : Matrix I I ℝ × EuclideanSpace ℝ I ↦
      (cappedCG p.1 p.2 ε ζ U₀).uOut) :=
  measurable_cappedCG_map ε ζ U₀ (·.uOut) measurable_snd.snd.snd

end Measurability

end Matrix
