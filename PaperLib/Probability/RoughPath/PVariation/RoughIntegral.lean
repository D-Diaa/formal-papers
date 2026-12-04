module

public import PaperLib.Probability.RoughPath.PVariation.Controlled
public import PaperLib.Probability.RoughPath.Sewing

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# $p$-Variation Rough Integration

This module establishes the $p$-variation rough integration theorem for $(p, q)$-controlled
integrands against step-two continuous $p$-variation rough paths ($2 \le p < 3$, $q \ge p / 2$,
$1 / p + 1 / q > 1$) via Gubinelli sewing (`RoughPath.sewingMap`), together with positive and
negative witnesses.

## Main declarations

- `RoughPath.pRoughGerm`, `RoughPath.pRoughIntegral`, `RoughPath.pRoughIntegralPath`,
  `RoughPath.pRoughSewingConst`, `RoughPath.pRoughIntegralLipConst`: enhanced rough germ,
  $p$-variation rough integral, basepoint-anchored rough integral trajectory, and explicit
  sewing and Lipschitz constants.
- `RoughPath.germCoboundary_pRoughGerm`: exact coboundary cancellation under Chen multiplicativity
  and contraction compatibility $\Lambda(\Phi)(B(u, v)) = \Phi(u)(v)$.
- `RoughPath.tendsto_partitionGermSum_pRoughIntegral`,
  `RoughPath.isChaslesAdditiveOn_pRoughIntegral`, `RoughPath.pRoughIntegral_add`,
  `RoughPath.pRoughIntegral_sub`, `RoughPath.pRoughIntegral_smul`:
  vanishing-mesh convergence, Chasles additivity, and linearity.
- `RoughPath.norm_pRoughIntegral_sub_germ_le`: quantitative local remainder bound.
- `RoughPath.isPQControlledPathOn_pRoughIntegralPath`,
  `RoughPath.pqControlledSeminorm_pRoughIntegralPath_le`,
  `RoughPath.pqControlledNorm_pRoughIntegralPath_le`,
  `RoughPath.pqControlledNorm_pRoughIntegralPath_sub_le`: $(p, q)$-controlled closure, seminorm
  estimate, and Lipschitz continuity in `pqControlledNorm`.
- `RoughPath.exists_isPRoughPathOn_ne_zero`, `RoughPath.exists_not_isPRoughPathOn`,
  `RoughPath.exists_isPQControlledPathOn_ne_zero`, `RoughPath.exists_not_isPQControlledPathOn`,
  `RoughPath.exists_critical_exponent_not_tendsto`: positive and negative witnesses.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### Private analytic helpers for controls and convex powers -/

private lemma add_rpow_le_two_rpow_mul_add_rpow {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hθ : 1 ≤ θ) : (x + y) ^ θ ≤ (2 : ℝ) ^ (θ - 1) * (x ^ θ + y ^ θ) := by
  have hconv := (convexOn_rpow hθ).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
    Real.div_rpow (add_nonneg hx hy) zero_le_two] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos zero_lt_two θ
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
  have hpow : (2 : ℝ) ^ θ * (1 / 2 : ℝ) = (2 : ℝ) ^ (θ - 1) := by
    rw [mul_one_div, Real.rpow_sub zero_lt_two, Real.rpow_one]
  exact hmul.trans_eq (by rw [← mul_add, ← mul_assoc, hpow])

private lemma rpow_add_rpow_le_add_rpow {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 1 ≤ θ) :
    x ^ θ + y ^ θ ≤ (x + y) ^ θ := by
  have hreal : ((Real.toNNReal x : ℝ) ^ θ + (Real.toNNReal y : ℝ) ^ θ) ≤
      ((Real.toNNReal x : ℝ) + (Real.toNNReal y : ℝ)) ^ θ := by
    exact_mod_cast NNReal.add_rpow_le_rpow_add (Real.toNNReal x) (Real.toNNReal y) hθ
  rwa [Real.coe_toNNReal x hx, Real.coe_toNNReal y hy] at hreal

private lemma prod_control_properties {ω₁ ω₂ : ℝ × ℝ → ℝ≥0} {a b r₁ r₂ : ℝ}
    (hω₁ : IsControlOn ω₁ (Icc a b)) (hc₁ : ContinuousOn ω₁ (Icc a b ×ˢ Icc a b))
    (hω₂ : IsControlOn ω₂ (Icc a b)) (hc₂ : ContinuousOn ω₂ (Icc a b ×ˢ Icc a b))
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let θ := r₁ + r₂; let α := r₁ / θ
    let ω : ℝ × ℝ → ℝ≥0 := fun st ↦ ω₁ st ^ α * ω₂ st ^ (1 - α)
    IsControlOn ω (Icc a b) ∧ ContinuousOn ω (Icc a b ×ˢ Icc a b) ∧
      ∀ st : ℝ × ℝ, (ω st : ℝ) ^ θ = (ω₁ st : ℝ) ^ r₁ * (ω₂ st : ℝ) ^ r₂ := by
  intro θ α ω
  have hθ : 0 < θ := add_pos hr₁ hr₂
  have hα0 : 0 < α := div_pos hr₁ hθ
  have hα1 : α < 1 := (div_lt_one hθ).mpr (by dsimp [θ]; linarith)
  refine ⟨hω₁.rpow_mul_rpow hω₂ hα0 hα1,
    ((NNReal.continuous_rpow_const hα0.le).comp_continuousOn hc₁).mul
      ((NNReal.continuous_rpow_const (sub_pos.mpr hα1).le).comp_continuousOn hc₂), fun st ↦ ?_⟩
  simp only [ω, NNReal.coe_mul, NNReal.coe_rpow]
  rw [Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ← Real.rpow_mul (NNReal.coe_nonneg _), ← Real.rpow_mul (NNReal.coe_nonneg _),
    div_mul_cancel₀ r₁ hθ.ne',
    show (1 - α) * θ = r₂ by dsimp only [α, θ]; field_simp [hθ.ne']; ring]

private lemma norm_contraction_apply_le' {V W F : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (Φ : V →L[ℝ] V →L[ℝ] F) (w : W) :
    ‖Λ Φ w‖ ≤ ‖Λ‖ * ‖Φ‖ * ‖w‖ :=
  ((Λ Φ).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm Λ Φ) (norm_nonneg w))

private lemma sewingMap_add_of_dyadic {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {Ξ₁ Ξ₂ : ℝ × ℝ → E}
    (h₁ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      Tendsto (fun n ↦ dyadicGermSum n Ξ₁ (u, v)) atTop (𝓝 (sewingMap Ξ₁ (u, v))))
    (h₂ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      Tendsto (fun n ↦ dyadicGermSum n Ξ₂ (u, v)) atTop (𝓝 (sewingMap Ξ₂ (u, v))))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    sewingMap (Ξ₁ + Ξ₂) (s, t) = sewingMap Ξ₁ (s, t) + sewingMap Ξ₂ (s, t) := by
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      sewingMap (Ξ₁ + Ξ₂) (u, v) = sewingMap Ξ₁ (u, v) + sewingMap Ξ₂ (u, v) :=
    fun u v hu hv huv ↦ sewingMap_of_tendsto_of_le huv (by
      simp_rw [dyadicGermSum_add]; exact (h₁ hu hv huv).add (h₂ hu hv huv))
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts,
      hle ht hs hts.le]; abel

private lemma sum_rpow_control_le {ω : ℝ × ℝ → ℝ≥0} {a b c q : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (hω : IsControlOn ω (Icc a b)) {n : ℕ} {u : ℕ → ℝ} (hu : MonotoneOn u (Iic n))
    (hus : ∀ i ≤ n, u i ∈ Icc a b) :
    (∑ i ∈ Finset.range n, (c * (ω (u i, u (i + 1)) : ℝ) ^ (1 / q)) ^ q) ^ (1 / q) ≤
      c * (ω (a, b) : ℝ) ^ (1 / q) := by
  have hsum_ctrl : ∑ i ∈ Finset.range n, (ω (u i, u (i + 1)) : ℝ) ≤ (ω (a, b) : ℝ) := by
    have hs1 := hω.sum_range_le hus fun i hi ↦ hu hi.le hi (Nat.le_succ i)
    have h0 := hus 0 (Nat.zero_le n); have hn := hus n le_rfl
    have hab : a ≤ b := h0.1.trans h0.2
    have hs2 := hω.mono_endpoints (left_mem_Icc.mpr hab) h0 hn (right_mem_Icc.mpr hab) h0.1
      (hu (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr le_rfl) (Nat.zero_le n)) hn.2
    exact_mod_cast hs1.trans hs2
  have hq_le : ∑ i ∈ Finset.range n, (c * (ω (u i, u (i + 1)) : ℝ) ^ (1 / q)) ^ q ≤
      (c * (ω (a, b) : ℝ) ^ (1 / q)) ^ q := by
    calc ∑ i ∈ Finset.range n, (c * (ω (u i, u (i + 1)) : ℝ) ^ (1 / q)) ^ q
        = c ^ q * ∑ i ∈ Finset.range n, (ω (u i, u (i + 1)) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Real.mul_rpow hc (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
            ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hq.ne', Real.rpow_one]
      _ ≤ c ^ q * (ω (a, b) : ℝ) := mul_le_mul_of_nonneg_left hsum_ctrl (Real.rpow_nonneg hc q)
      _ = (c * (ω (a, b) : ℝ) ^ (1 / q)) ^ q := by
          rw [Real.mul_rpow hc (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
            ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hq.ne', Real.rpow_one]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (mul_nonneg hc (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) _) hq_le
    (one_div_nonneg.mpr hq.le)).trans_eq (by
      rw [← Real.rpow_mul (mul_nonneg hc (Real.rpow_nonneg (NNReal.coe_nonneg _) _)),
        mul_one_div_cancel hq.ne', Real.rpow_one])

/-! ### $p$-Variation rough integration theorem -/

section PRoughIntegration

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Enhanced step-two $p$-variation rough germ
$\Xi(s, t) = Y(s)(X(t) - X(s)) + \Lambda(Y'(s))(\mathbb{X}(s, t))$. -/
def pRoughGerm (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (st : ℝ × ℝ) : F :=
  Y st.1 (X st.2 - X st.1) + Λ (Y' st.1) (𝕏 st)

/-- Explicit equational unfolding of `RoughPath.pRoughGerm`. -/
theorem pRoughGerm_def (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) :
    pRoughGerm X 𝕏 Λ Y Y' = fun st ↦ Y st.1 (X st.2 - X st.1) + Λ (Y' st.1) (𝕏 st) := rfl

@[simp, grind =]
theorem pRoughGerm_apply (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (st : ℝ × ℝ) :
    pRoughGerm X 𝕏 Λ Y Y' st = Y st.1 (X st.2 - X st.1) + Λ (Y' st.1) (𝕏 st) := rfl

@[simp, grind =]
theorem pRoughGerm_zero (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) : pRoughGerm X 𝕏 Λ 0 0 = 0 := by
  ext st; simp [pRoughGerm_apply]

theorem pRoughGerm_add (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y₁ Y₂ : ℝ → V →L[ℝ] F) (Y'₁ Y'₂ : ℝ → V →L[ℝ] V →L[ℝ] F) :
    pRoughGerm X 𝕏 Λ (Y₁ + Y₂) (Y'₁ + Y'₂) =
      pRoughGerm X 𝕏 Λ Y₁ Y'₁ + pRoughGerm X 𝕏 Λ Y₂ Y'₂ := by
  ext st; simp only [pRoughGerm_apply, Pi.add_apply, map_add, add_apply]; abel

theorem pRoughGerm_sub (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y₁ Y₂ : ℝ → V →L[ℝ] F) (Y'₁ Y'₂ : ℝ → V →L[ℝ] V →L[ℝ] F) :
    pRoughGerm X 𝕏 Λ (Y₁ - Y₂) (Y'₁ - Y'₂) =
      pRoughGerm X 𝕏 Λ Y₁ Y'₁ - pRoughGerm X 𝕏 Λ Y₂ Y'₂ := by
  ext st; simp only [pRoughGerm_apply, Pi.sub_apply, map_sub, sub_apply]; abel

theorem pRoughGerm_smul (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (c : ℝ) (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) :
    pRoughGerm X 𝕏 Λ (c • Y) (c • Y') = c • pRoughGerm X 𝕏 Λ Y Y' := by
  ext st; simp only [pRoughGerm_apply, Pi.smul_apply, map_smul, smul_apply, smul_add]

/-- The $p$-variation rough integral increment $\int_s^t Y\,\mathrm{d}\mathbf{X}$, defined as
Gubinelli's sewing map applied to `RoughPath.pRoughGerm`. -/
noncomputable def pRoughIntegral (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (st : ℝ × ℝ) : F :=
  sewingMap (pRoughGerm X 𝕏 Λ Y Y') st

/-- Explicit equational unfolding of `RoughPath.pRoughIntegral`. -/
theorem pRoughIntegral_def (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) :
    pRoughIntegral X 𝕏 Λ Y Y' = sewingMap (pRoughGerm X 𝕏 Λ Y Y') := rfl

@[simp, grind =]
theorem pRoughIntegral_apply (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (st : ℝ × ℝ) :
    pRoughIntegral X 𝕏 Λ Y Y' st = sewingMap (pRoughGerm X 𝕏 Λ Y Y') st := rfl

/-- Basepoint-anchored $p$-variation rough integral trajectory
$t \mapsto \int_a^t Y\,\mathrm{d}\mathbf{X}$. -/
noncomputable def pRoughIntegralPath (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (a t : ℝ) : F :=
  pRoughIntegral X 𝕏 Λ Y Y' (a, t)

/-- Explicit equational unfolding of `RoughPath.pRoughIntegralPath`. -/
theorem pRoughIntegralPath_def (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (a : ℝ) :
    pRoughIntegralPath X 𝕏 Λ Y Y' a = fun t ↦ pRoughIntegral X 𝕏 Λ Y Y' (a, t) := rfl

@[simp, grind =]
theorem pRoughIntegralPath_apply (X : ℝ → V) (𝕏 : ℝ × ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (a t : ℝ) :
    pRoughIntegralPath X 𝕏 Λ Y Y' a t = pRoughIntegral X 𝕏 Λ Y Y' (a, t) := rfl

/-- Explicit sewing constant $C_{p, q} = 2^{1/p + 1/q - 1} C_{\mathrm{sew}}(1/p + 1/q)$ for
$p$-variation rough integration. -/
noncomputable def pRoughSewingConst (p q : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / p + 1 / q - 1) * sewingConst (1 / p + 1 / q)

/-- Explicit equational unfolding of `RoughPath.pRoughSewingConst`. -/
theorem pRoughSewingConst_def (p q : ℝ) :
    pRoughSewingConst p q = (2 : ℝ) ^ (1 / p + 1 / q - 1) * sewingConst (1 / p + 1 / q) := rfl

/-- Positivity of `RoughPath.pRoughSewingConst` whenever $1 < 1 / p + 1 / q$. -/
theorem pRoughSewingConst_pos {p q : ℝ} (hpq : 1 < 1 / p + 1 / q) : 0 < pRoughSewingConst p q :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (sewingConst_pos hpq)

/-- Explicit Lipschitz constant for $p$-variation rough integration in `pqControlledNorm`. -/
noncomputable def pRoughIntegralLipConst {B : V →L[ℝ] V →L[ℝ] W} {p a b : ℝ}
    (Xrp : PRoughPathOn B p a b) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (q : ℝ) : ℝ :=
  1 + pVariationSeminorm p Xrp.path (Icc a b) + 1 + ‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b +
    pRoughSewingConst p q *
      (pVariationSeminorm p Xrp.path (Icc a b) + ‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b)

/-- Explicit equational unfolding of `RoughPath.pRoughIntegralLipConst`. -/
theorem pRoughIntegralLipConst_def {B : V →L[ℝ] V →L[ℝ] W} {p a b : ℝ}
    (Xrp : PRoughPathOn B p a b) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F)) (q : ℝ) :
    pRoughIntegralLipConst Xrp Λ q =
      1 + pVariationSeminorm p Xrp.path (Icc a b) + 1 + ‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b +
        pRoughSewingConst p q *
          (pVariationSeminorm p Xrp.path (Icc a b) + ‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b) := rfl

/-- Exact coboundary cancellation for `RoughPath.pRoughGerm` under Chen multiplicativity and
contraction compatibility $\Lambda(\Phi)(B(u, v)) = \Phi(u)(v)$. -/
theorem germCoboundary_pRoughGerm {B : V →L[ℝ] V →L[ℝ] W} {p a b : ℝ} (Xrp : PRoughPathOn B p a b)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F)
    {s u t : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    germCoboundary (pRoughGerm Xrp.path Xrp.area Λ Y Y') (s, u, t) =
      -(controlledRemainder (chordalIncrement Xrp.path) Y Y' (s, u)) (Xrp.path t - Xrp.path u) -
        Λ (Y' u - Y' s) (Xrp.area (u, t)) := by
  have hXsplit : Xrp.path t - Xrp.path s = (Xrp.path u - Xrp.path s) + (Xrp.path t - Xrp.path u) :=
    by abel
  rw [germCoboundary_apply, pRoughGerm_apply, pRoughGerm_apply, pRoughGerm_apply, hXsplit,
    Xrp.area_chen hs hu ht, map_add, map_add, map_add,
    hΛ (Y' s) (Xrp.path u - Xrp.path s) (Xrp.path t - Xrp.path u),
    controlledRemainder_apply, chordalIncrement_apply, map_sub,
    ContinuousLinearMap.map_sub Λ (Y' u) (Y' s)]
  simp only [sub_apply]; abel

private lemma pRoughGerm_control_coboundary {B : V →L[ℝ] V →L[ℝ] W} {p q a b : ℝ}
    (Xrp : PRoughPathOn B p a b) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)
    (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b) :
    ∃ ω : ℝ × ℝ → ℝ≥0, IsControlOn ω (Icc a b) ∧ ContinuousOn ω (Icc a b ×ˢ Icc a b) ∧
      (∀ ⦃s t : ℝ⦄, s ≤ t → (ω (s, t) : ℝ) ^ (1 / p + 1 / q) ≤
        (2 : ℝ) ^ (1 / p + 1 / q - 1) *
          (twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Y Y') s t *
            pVariationSeminorm p Xrp.path (Icc s t) +
          ‖Λ‖ * pVariationSeminorm p Y' (Icc s t) * twoParamPVar (p / 2) Xrp.area s t)) ∧
      (∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b → s ≤ u → u ≤ t →
        ‖germCoboundary (pRoughGerm Xrp.path Xrp.area Λ Y Y') (s, u, t)‖ ≤
          1 * (ω (s, t) : ℝ) ^ (1 / p + 1 / q)) := by
  have hp0 := Xrp.p_pos; have hp2 := Xrp.half_p_pos; have hq0 : 0 < q := hp2.trans_le hqp2
  let θ₁ : ℝ := 1 / p + 1 / q; let θ₂ : ℝ := 1 / p + 1 / (p / 2)
  have hθ₁_pos : 0 < θ₁ := zero_lt_one.trans hpq
  have hratio_ge : 1 ≤ θ₂ / θ₁ :=
    (one_le_div hθ₁_pos).mpr (add_le_add_right (one_div_le_one_div_of_le hp2 hqp2) (1 / p))
  let R := controlledRemainder (chordalIncrement Xrp.path) Y Y'
  have hR_cont := continuousOn_controlledRemainder Xrp.continuousOn_path hY.1 hY.2.1
  have hR_diag : ∀ t ∈ Icc a b, R (t, t) = 0 := fun t _ ↦
    controlledRemainder_chordalIncrement_diag Xrp.path Y Y' t
  obtain ⟨hωA, hcA, hpowA⟩ := prod_control_properties
    (isControlOn_twoParamPVarControl hq0 hR_diag hY.2.2.2.2)
    (continuousOn_twoParamPVarControl hq0 hR_cont hR_diag hY.2.2.2.2)
    (isControlOn_pVariationControl hp0 Xrp.hasFinitePVariationOn_path)
    (continuousOn_pVariationControl hp0 Xrp.continuousOn_path Xrp.hasFinitePVariationOn_path)
    (one_div_pos.mpr hq0) (one_div_pos.mpr hp0)
  obtain ⟨hωB0, hcB0, hpowB0⟩ := prod_control_properties
    (isControlOn_pVariationControl hp0 hY.2.2.2.1)
    (continuousOn_pVariationControl hp0 hY.2.1 hY.2.2.2.1)
    (isControlOn_twoParamPVarControl hp2 (fun _ ht ↦ Xrp.area_diag ht)
      Xrp.hasFiniteTwoParamPVar_area)
    (continuousOn_twoParamPVarControl hp2 Xrp.continuousOn_area (fun _ ht ↦ Xrp.area_diag ht)
      Xrp.hasFiniteTwoParamPVar_area)
    (one_div_pos.mpr hp0) (one_div_pos.mpr hp2)
  set ωA : ℝ × ℝ → ℝ≥0 := fun st ↦
    twoParamPVarControl q R st ^ ((1 / q) / (1 / q + 1 / p)) *
      pVariationControl p Xrp.path st ^ (1 - (1 / q) / (1 / q + 1 / p))
  set ωB0 : ℝ × ℝ → ℝ≥0 := fun st ↦
    pVariationControl p Y' st ^ ((1 / p) / θ₂) *
      twoParamPVarControl (p / 2) Xrp.area st ^ (1 - (1 / p) / θ₂)
  set cΛ : ℝ≥0 := Real.toNNReal ‖Λ‖ ^ (1 / θ₁)
  let ωB : ℝ × ℝ → ℝ≥0 := fun st ↦ cΛ * ωB0 st ^ (θ₂ / θ₁)
  let ω : ℝ × ℝ → ℝ≥0 := ωA + ωB
  have hωA_val : ∀ ⦃s t : ℝ⦄, s ≤ t →
      (ωA (s, t) : ℝ) ^ θ₁ = twoParamPVar q R s t * pVariationSeminorm p Xrp.path (Icc s t) :=
    fun s t hst ↦ by
      rw [show θ₁ = 1 / q + 1 / p from add_comm _ _, hpowA (s, t),
        twoParamPVarControl_rpow_one_div hq0 R hst, pVariationControl_rpow_one_div hp0 Xrp.path hst]
  have hωB_val : ∀ ⦃s t : ℝ⦄, s ≤ t → (ωB (s, t) : ℝ) ^ θ₁ =
      ‖Λ‖ * pVariationSeminorm p Y' (Icc s t) * twoParamPVar (p / 2) Xrp.area s t :=
    fun s t hst ↦ by
      simp only [ωB, cΛ, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal ‖Λ‖ (norm_nonneg Λ)]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg Λ) _)
          (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg Λ), one_div_mul_cancel hθ₁_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (NNReal.coe_nonneg _), div_mul_cancel₀ θ₂ hθ₁_pos.ne', hpowB0 (s, t),
        pVariationControl_rpow_one_div hp0 Y' hst,
        twoParamPVarControl_rpow_one_div hp2 Xrp.area hst, mul_assoc]
  refine ⟨ω, hωA.add ((hωB0.rpow hratio_ge).smul cΛ),
    hcA.add (continuousOn_const.mul
      ((NNReal.continuous_rpow_const (zero_le_one.trans hratio_ge)).comp_continuousOn hcB0)),
    fun s t hst ↦ ?_, fun s u t hs hu ht hsu hut ↦ ?_⟩
  · simp only [ω, Pi.add_apply, NNReal.coe_add]
    exact (add_rpow_le_two_rpow_mul_add_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      hpq.le).trans_eq (by rw [hωA_val hst, hωB_val hst])
  · rw [one_mul, germCoboundary_pRoughGerm Xrp Λ hΛ Y Y' hs hu ht]
    have hst : s ≤ t := hsu.trans hut
    have hR_le : ‖R (s, u)‖ ≤ twoParamPVar q R s t :=
      norm_le_twoParamPVar hq0 (hY.2.2.2.2.mono_Icc hs.1 ht.2) (left_mem_Icc.mpr hst) ⟨hsu, hut⟩ hsu
    have hX_le : ‖Xrp.path t - Xrp.path u‖ ≤ pVariationSeminorm p Xrp.path (Icc s t) := by
      rw [← dist_eq_norm]
      exact (Xrp.hasFinitePVariationOn_path.mono
        (Icc_subset_Icc hs.1 ht.2)).dist_le_pVariationSeminorm
        hp0 (right_mem_Icc.mpr hst) ⟨hsu, hut⟩
    have hY'_le : ‖Y' u - Y' s‖ ≤ pVariationSeminorm p Y' (Icc s t) := by
      rw [← dist_eq_norm]
      exact (hY.2.2.2.1.mono (Icc_subset_Icc hs.1 ht.2)).dist_le_pVariationSeminorm
        hp0 ⟨hsu, hut⟩ (left_mem_Icc.mpr hst)
    have hA_le : ‖Xrp.area (u, t)‖ ≤ twoParamPVar (p / 2) Xrp.area s t :=
      norm_le_twoParamPVar hp2 (Xrp.hasFiniteTwoParamPVar_area.mono_Icc hs.1 ht.2)
        ⟨hsu, hut⟩ (right_mem_Icc.mpr hst) hut
    have ht1 : ‖R (s, u) (Xrp.path t - Xrp.path u)‖ ≤ (ωA (s, t) : ℝ) ^ θ₁ := by
      rw [hωA_val hst]
      exact ((R (s, u)).le_opNorm _).trans
        (mul_le_mul hR_le hX_le (norm_nonneg _) (twoParamPVar_nonneg _ _ _ _))
    have ht2 : ‖Λ (Y' u - Y' s) (Xrp.area (u, t))‖ ≤ (ωB (s, t) : ℝ) ^ θ₁ := by
      rw [hωB_val hst]
      exact (norm_contraction_apply_le' Λ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hY'_le (norm_nonneg Λ)) hA_le (norm_nonneg _)
          (mul_nonneg (norm_nonneg Λ) (pVariationSeminorm_nonneg _ _ _)))
    rw [show -(R (s, u)) (Xrp.path t - Xrp.path u) - Λ (Y' u - Y' s) (Xrp.area (u, t)) =
      -(R (s, u) (Xrp.path t - Xrp.path u) + Λ (Y' u - Y' s) (Xrp.area (u, t))) by abel, norm_neg]
    exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans
      (rpow_add_rpow_le_add_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hpq.le)

section CompleteRoughIntegral

variable [CompleteSpace F] {B : V →L[ℝ] V →L[ℝ] W} {p q a b : ℝ}
  (Xrp : PRoughPathOn B p a b) (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
  (hΛ : ∀ (Φ : V →L[ℝ] V →L[ℝ] F) (u v : V), Λ Φ (B u v) = Φ u v)

include hΛ

/-- Existence of the $p$-variation rough integral as a vanishing-mesh partition limit. -/
theorem tendsto_partitionGermSum_pRoughIntegral (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {π : ∀ k : ι, Fin (m k + 1) → ℝ}
    (hmono : ∀ k, Monotone (π k)) (h0 : ∀ k, π k 0 = s) (hlast : ∀ k, π k (Fin.last (m k)) = t)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ i : Fin (m k), π k i.succ - π k i.castSucc ≤ δ) :
    Tendsto (fun k ↦ partitionGermSum (pRoughGerm Xrp.path Xrp.area Λ Y Y') (π k)) l
      (𝓝 (pRoughIntegral Xrp.path Xrp.area Λ Y Y' (s, t))) := by
  obtain ⟨ω, hω, hcω, _, hcob⟩ := pRoughGerm_control_coboundary Xrp Λ hΛ hqp2 hpq hY
  exact tendsto_partitionGermSum_sewingMap hω hcω hpq zero_le_one hcob hs ht hst
    hmono h0 hlast hmesh

/-- Full Chasles additivity of `RoughPath.pRoughIntegral` across $[a, b]$. -/
theorem isChaslesAdditiveOn_pRoughIntegral (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b) :
    IsChaslesAdditiveOn (pRoughIntegral Xrp.path Xrp.area Λ Y Y') (Icc a b) := by
  obtain ⟨ω, hω, hcω, _, hcob⟩ := pRoughGerm_control_coboundary Xrp Λ hΛ hqp2 hpq hY
  exact isChaslesAdditiveOn_sewingMap hω hcω hpq zero_le_one hcob

/-- Additivity of `RoughPath.pRoughIntegral` in the controlled integrand $(Y, Y')$. -/
theorem pRoughIntegral_add (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y₁ Y₂ : ℝ → V →L[ℝ] F} {Y'₁ Y'₂ : ℝ → V →L[ℝ] V →L[ℝ] F}
    (h₁ : IsPQControlledPathOn p q Xrp.path Y₁ Y'₁ a b)
    (h₂ : IsPQControlledPathOn p q Xrp.path Y₂ Y'₂ a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    pRoughIntegral Xrp.path Xrp.area Λ (Y₁ + Y₂) (Y'₁ + Y'₂) (s, t) =
      pRoughIntegral Xrp.path Xrp.area Λ Y₁ Y'₁ (s, t) +
        pRoughIntegral Xrp.path Xrp.area Λ Y₂ Y'₂ (s, t) := by
  obtain ⟨ω₁, hω₁, hc₁, _, hcob₁⟩ := pRoughGerm_control_coboundary Xrp Λ hΛ hqp2 hpq h₁
  obtain ⟨ω₂, hω₂, hc₂, _, hcob₂⟩ := pRoughGerm_control_coboundary Xrp Λ hΛ hqp2 hpq h₂
  rw [pRoughIntegral_apply, pRoughIntegral_apply, pRoughIntegral_apply, pRoughGerm_add]
  exact sewingMap_add_of_dyadic
    (fun _ _ hu hv huv ↦ tendsto_dyadicGermSum_sewingMap hω₁ hc₁ hpq zero_le_one hcob₁ hu hv huv)
    (fun _ _ hu hv huv ↦ tendsto_dyadicGermSum_sewingMap hω₂ hc₂ hpq zero_le_one hcob₂ hu hv huv)
    hs ht

/-- Subtraction linearity of `RoughPath.pRoughIntegral` in the controlled integrand $(Y, Y')$. -/
theorem pRoughIntegral_sub (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y₁ Y₂ : ℝ → V →L[ℝ] F} {Y'₁ Y'₂ : ℝ → V →L[ℝ] V →L[ℝ] F}
    (h₁ : IsPQControlledPathOn p q Xrp.path Y₁ Y'₁ a b)
    (h₂ : IsPQControlledPathOn p q Xrp.path Y₂ Y'₂ a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    pRoughIntegral Xrp.path Xrp.area Λ (Y₁ - Y₂) (Y'₁ - Y'₂) (s, t) =
      pRoughIntegral Xrp.path Xrp.area Λ Y₁ Y'₁ (s, t) -
        pRoughIntegral Xrp.path Xrp.area Λ Y₂ Y'₂ (s, t) := by
  have hsum := pRoughIntegral_add Xrp Λ hΛ hqp2 hpq
    (h₁.sub (by linarith [Xrp.two_le_p]) (by linarith [Xrp.two_le_p, hqp2]) h₂) h₂ hs ht
  rw [sub_add_cancel, sub_add_cancel] at hsum
  exact eq_sub_of_add_eq hsum.symm

/-- Scalar linearity of `RoughPath.pRoughIntegral` in the controlled integrand $(Y, Y')$. -/
theorem pRoughIntegral_smul (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b)
    (c : ℝ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    pRoughIntegral Xrp.path Xrp.area Λ (c • Y) (c • Y') (s, t) =
      c • pRoughIntegral Xrp.path Xrp.area Λ Y Y' (s, t) := by
  obtain ⟨ω, hω, hcω, _, hcob⟩ := pRoughGerm_control_coboundary Xrp Λ hΛ hqp2 hpq hY
  rw [pRoughIntegral_apply, pRoughIntegral_apply, pRoughGerm_smul]
  exact sewingMap_smul hω hcω hpq zero_le_one hcob c hs ht

/-- Local remainder bound for $p$-variation rough integration. -/
theorem norm_pRoughIntegral_sub_germ_le (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖pRoughIntegral Xrp.path Xrp.area Λ Y Y' (s, t) - Y s (Xrp.path t - Xrp.path s) -
        Λ (Y' s) (Xrp.area (s, t))‖ ≤
      pRoughSewingConst p q *
        (twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Y Y') s t *
          pVariationSeminorm p Xrp.path (Icc s t) +
        ‖Λ‖ * pVariationSeminorm p Y' (Icc s t) * twoParamPVar (p / 2) Xrp.area s t) := by
  obtain ⟨ω, hω, hcω, hpow, hcob⟩ := pRoughGerm_control_coboundary Xrp Λ hΛ hqp2 hpq hY
  have hb := norm_sewingMap_sub_le_of_control hω hcω hpq zero_le_one hcob hs ht hst
  rw [one_mul, ← pRoughIntegral_apply] at hb
  rw [show pRoughIntegral Xrp.path Xrp.area Λ Y Y' (s, t) - Y s (Xrp.path t - Xrp.path s) -
      Λ (Y' s) (Xrp.area (s, t)) =
    pRoughIntegral Xrp.path Xrp.area Λ Y Y' (s, t) - pRoughGerm Xrp.path Xrp.area Λ Y Y' (s, t) by
    rw [pRoughGerm_apply]; abel]
  exact (hb.trans (mul_le_mul_of_nonneg_left (hpow hst) (sewingConst_pos hpq).le)).trans_eq
    (by rw [pRoughSewingConst_def]; ring)

private lemma twoParamPVar_q_pRoughRemainder_le (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b) :
    let Z := pRoughIntegralPath Xrp.path Xrp.area Λ Y Y' a
    let M_Y' := ‖Y' a‖ + pVariationSeminorm p Y' (Icc a b)
    HasFiniteTwoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Z Y) a b ∧
      twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Z Y) a b ≤
        ‖Λ‖ * M_Y' * twoParamPVar (p / 2) Xrp.area a b +
          pRoughSewingConst p q *
            (pVariationSeminorm p Xrp.path (Icc a b) *
              twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Y Y') a b +
            ‖Λ‖ * pVariationSeminorm p Y' (Icc a b) * twoParamPVar (p / 2) Xrp.area a b) := by
  intro Z M_Y'
  have hp0 := Xrp.p_pos; have hp2 := Xrp.half_p_pos
  have hq1 : 1 ≤ q := by linarith [Xrp.two_le_p, hqp2]
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hC0 : 0 ≤ pRoughSewingConst p q := (pRoughSewingConst_pos hpq).le
  have hM0 : 0 ≤ M_Y' := add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _)
  have hchasles := isChaslesAdditiveOn_pRoughIntegral Xrp Λ hΛ hqp2 hpq hY
  let R := controlledRemainder (chordalIncrement Xrp.path) Y Y'
  let RZ := controlledRemainder (chordalIncrement Xrp.path) Z Y
  have hωR : IsControlOn (twoParamPVarControl q R) (Icc a b) :=
    isControlOn_twoParamPVarControl hq0
      (fun t _ ↦ controlledRemainder_chordalIncrement_diag _ _ _ t) hY.2.2.2.2
  have hωA_q : IsControlOn (fun st ↦ twoParamPVarControl (p / 2) Xrp.area st ^ (q / (p / 2)))
      (Icc a b) :=
    (isControlOn_twoParamPVarControl hp2 (fun _ ht ↦ Xrp.area_diag ht)
      Xrp.hasFiniteTwoParamPVar_area).rpow ((one_le_div hp2).mpr hqp2)
  set c₁ : ℝ := pRoughSewingConst p q * pVariationSeminorm p Xrp.path (Icc a b)
  set c₂ : ℝ := ‖Λ‖ * M_Y' + pRoughSewingConst p q * (‖Λ‖ * pVariationSeminorm p Y' (Icc a b))
  have hc₁ : 0 ≤ c₁ := mul_nonneg hC0 (pVariationSeminorm_nonneg _ _ _)
  have hc₂ : 0 ≤ c₂ := add_nonneg (mul_nonneg (norm_nonneg Λ) hM0)
    (mul_nonneg hC0 (mul_nonneg (norm_nonneg Λ) (pVariationSeminorm_nonneg _ _ _)))
  have hRZ_pt : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖RZ (u, v)‖ ≤ c₁ * (twoParamPVarControl q R (u, v) : ℝ) ^ (1 / q) +
        c₂ * (((twoParamPVarControl (p / 2) Xrp.area (u, v) ^ (q / (p / 2)) : ℝ≥0) : ℝ) ^
          (1 / q)) := by
    intro u v hu hv huv
    have hZsub : Z v - Z u = pRoughIntegral Xrp.path Xrp.area Λ Y Y' (u, v) := by
      dsimp only [Z]
      rw [pRoughIntegralPath_apply, pRoughIntegralPath_apply,
        hchasles (left_mem_Icc.mpr (hu.1.trans hu.2)) hu hv]; abel
    rw [show RZ (u, v) = (pRoughIntegral Xrp.path Xrp.area Λ Y Y' (u, v) -
        Y u (Xrp.path v - Xrp.path u) - Λ (Y' u) (Xrp.area (u, v))) +
        Λ (Y' u) (Xrp.area (u, v)) by
      dsimp only [RZ]; rw [controlledRemainder_apply, chordalIncrement_apply, hZsub]; abel]
    have hsew := (norm_pRoughIntegral_sub_germ_le Xrp Λ hΛ hqp2 hpq hY hu hv huv).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left
          (pVariationSeminorm_mono hp0 (Icc_subset_Icc hu.1 hv.2) Xrp.hasFinitePVariationOn_path)
          (twoParamPVar_nonneg _ _ _ _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pVariationSeminorm_mono hp0 (Icc_subset_Icc hu.1 hv.2) hY.2.2.2.1) (norm_nonneg Λ))
          (twoParamPVar_nonneg _ _ _ _))) hC0)
    have hA_pt : ‖Λ (Y' u) (Xrp.area (u, v))‖ ≤
        ‖Λ‖ * M_Y' * twoParamPVar (p / 2) Xrp.area u v :=
      (norm_contraction_apply_le' Λ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_apply_le_of_hasFinitePVariationOn hp0 hY.2.2.2.1 hu)
          (norm_nonneg Λ))
        (norm_le_twoParamPVar hp2 (Xrp.hasFiniteTwoParamPVar_area.mono_Icc hu.1 hv.2)
          (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv)
        (norm_nonneg _) (mul_nonneg (norm_nonneg Λ) hM0))
    have hpowA : (((twoParamPVarControl (p / 2) Xrp.area (u, v) ^ (q / (p / 2)) : ℝ≥0) : ℝ)) ^
        (1 / q) = twoParamPVar (p / 2) Xrp.area u v := by
      rw [NNReal.coe_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _),
        show q / (p / 2) * (1 / q) = 1 / (p / 2) by field_simp [hq0.ne'],
        twoParamPVarControl_rpow_one_div hp2 Xrp.area huv]
    rw [twoParamPVarControl_rpow_one_div hq0 R huv, hpowA]
    exact ((norm_add_le _ _).trans (add_le_add hsew hA_pt)).trans_eq (by dsimp [c₁, c₂]; ring)
  set B_tot : ℝ := c₁ * twoParamPVar q R a b + c₂ * twoParamPVar (p / 2) Xrp.area a b
  have hB0 : 0 ≤ B_tot := add_nonneg (mul_nonneg hc₁ (twoParamPVar_nonneg _ _ _ _))
    (mul_nonneg hc₂ (twoParamPVar_nonneg _ _ _ _))
  have hchain : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc a b) →
      ∑ i ∈ Finset.range n, ‖RZ (u i, u (i + 1))‖ ^ q ≤ B_tot ^ q := by
    intro n u hu hus
    have hab : a ≤ b := (hus 0 (Nat.zero_le n)).1.trans (hus 0 (Nat.zero_le n)).2
    let f₁ : ℕ → ℝ := fun i ↦ c₁ * (twoParamPVarControl q R (u i, u (i + 1)) : ℝ) ^ (1 / q)
    let f₂ : ℕ → ℝ := fun i ↦
      c₂ * (((twoParamPVarControl (p / 2) Xrp.area (u i, u (i + 1)) ^ (q / (p / 2)) : ℝ≥0) : ℝ) ^
        (1 / q))
    have hf₁_nn : ∀ i, 0 ≤ f₁ i := fun _ ↦ mul_nonneg hc₁ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    have hf₂_nn : ∀ i, 0 ≤ f₂ i := fun _ ↦ mul_nonneg hc₂ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    have hlp' : (∑ i ∈ Finset.range n, (f₁ i + f₂ i) ^ q) ^ (1 / q) ≤
        (∑ i ∈ Finset.range n, f₁ i ^ q) ^ (1 / q) +
          (∑ i ∈ Finset.range n, f₂ i ^ q) ^ (1 / q) := by
      simpa only [abs_of_nonneg (add_nonneg (hf₁_nn _) (hf₂_nn _)),
        abs_of_nonneg (hf₁_nn _), abs_of_nonneg (hf₂_nn _)] using
        Real.Lp_add_le (Finset.range n) f₁ f₂ hq1
    have h1 := sum_rpow_control_le hq0 hc₁ hωR hu hus
    rw [twoParamPVarControl_rpow_one_div hq0 R hab] at h1
    have h2 := sum_rpow_control_le hq0 hc₂ hωA_q hu hus
    rw [NNReal.coe_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _),
      show q / (p / 2) * (1 / q) = 1 / (p / 2) by field_simp [hq0.ne'],
      twoParamPVarControl_rpow_one_div hp2 Xrp.area hab] at h2
    have hMink : (∑ i ∈ Finset.range n, ‖RZ (u i, u (i + 1))‖ ^ q) ^ (1 / q) ≤ B_tot :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum fun i hi ↦ by
          have hi' : i < n := Finset.mem_range.mp hi
          exact Real.rpow_le_rpow (norm_nonneg _)
            (hRZ_pt (hus i hi'.le) (hus (i + 1) hi') (hu hi'.le hi' (Nat.le_succ i))) hq0.le)
        (one_div_nonneg.mpr hq0.le)).trans (hlp'.trans (add_le_add h1 h2))
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      hMink hq0.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  exact ⟨hasFiniteTwoParamPVar_of_sum_norm_rpow_le hq0 hchain,
    (twoParamPVar_le_of_sum_norm_rpow_le hq0 hB0 hchain).trans_eq (by dsimp [B_tot, c₁, c₂]; ring)⟩

/-- Controlled closure of $p$-variation rough integration: $(Z, Y)$ is $(p, q)$-controlled
over $X$ on $[a, b]$. -/
theorem isPQControlledPathOn_pRoughIntegralPath (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b) :
    IsPQControlledPathOn p q Xrp.path (pRoughIntegralPath Xrp.path Xrp.area Λ Y Y' a) Y a b := by
  have hp0 := Xrp.p_pos; have hp1 : 1 ≤ p := by linarith [Xrp.two_le_p]
  have hp2 := Xrp.half_p_pos; have hq0 : 0 < q := hp2.trans_le hqp2
  have hqp : q ≤ p := by
    have h1p : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two Xrp.two_le_p
    have hq2 : q < 2 := (one_div_lt_one_div zero_lt_two hq0).mp (by linarith)
    linarith [Xrp.two_le_p]
  let Z := pRoughIntegralPath Xrp.path Xrp.area Λ Y Y' a
  have hRZ_fin := (twoParamPVar_q_pRoughRemainder_le Xrp Λ hΛ hqp2 hpq hY).1
  have hchasles := isChaslesAdditiveOn_pRoughIntegral Xrp Λ hΛ hqp2 hpq hY
  have hZ_cont : ContinuousOn Z (Icc a b) := by
    let M_Y := ‖Y a‖ + pVariationSeminorm p Y (Icc a b)
    let M_Y' := ‖Y' a‖ + pVariationSeminorm p Y' (Icc a b)
    let R := controlledRemainder (chordalIncrement Xrp.path) Y Y'
    have hR_diag : ∀ t ∈ Icc a b, R (t, t) = 0 := fun t _ ↦
      controlledRemainder_chordalIncrement_diag Xrp.path Y Y' t
    let ψ : ℝ × ℝ → ℝ := fun uv ↦
      M_Y * (pVariationControl p Xrp.path uv : ℝ) ^ (1 / p) +
        ‖Λ‖ * M_Y' * (twoParamPVarControl (p / 2) Xrp.area uv : ℝ) ^ (1 / (p / 2)) +
        pRoughSewingConst p q *
          ((twoParamPVarControl q R uv : ℝ) ^ (1 / q) *
              (pVariationControl p Xrp.path uv : ℝ) ^ (1 / p) +
            ‖Λ‖ * (pVariationControl p Y' uv : ℝ) ^ (1 / p) *
              (twoParamPVarControl (p / 2) Xrp.area uv : ℝ) ^ (1 / (p / 2)))
    have hψ_cont : ContinuousOn ψ (Icc a b ×ˢ Icc a b) := by
      have hcX := (NNReal.continuous_coe.comp_continuousOn
        (continuousOn_pVariationControl hp0 Xrp.continuousOn_path
          Xrp.hasFinitePVariationOn_path)).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
      have hcA := (NNReal.continuous_coe.comp_continuousOn
        (continuousOn_twoParamPVarControl hp2 Xrp.continuousOn_area (fun _ ht ↦ Xrp.area_diag ht)
          Xrp.hasFiniteTwoParamPVar_area)).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp2.le)
      have hcR := (NNReal.continuous_coe.comp_continuousOn
        (continuousOn_twoParamPVarControl hq0
          (continuousOn_controlledRemainder Xrp.continuousOn_path hY.1 hY.2.1) hR_diag
          hY.2.2.2.2)).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hq0.le)
      have hcY' := (NNReal.continuous_coe.comp_continuousOn
        (continuousOn_pVariationControl hp0 hY.2.1 hY.2.2.2.1)).rpow_const fun _ _ ↦
          Or.inr (one_div_nonneg.mpr hp0.le)
      exact ((continuousOn_const.mul hcX).add (continuousOn_const.mul hcA)).add
        (continuousOn_const.mul ((hcR.mul hcX).add ((continuousOn_const.mul hcY').mul hcA)))
    have hψ_diag : ∀ t ∈ Icc a b, ψ (t, t) = 0 := fun t ht ↦ by
      dsimp only [ψ]
      rw [(isControlOn_pVariationControl hp0 Xrp.hasFinitePVariationOn_path).diag_eq_zero ht,
        (isControlOn_twoParamPVarControl hp2 (fun _ hu ↦ Xrp.area_diag hu)
          Xrp.hasFiniteTwoParamPVar_area).diag_eq_zero ht,
        (isControlOn_twoParamPVarControl hq0 hR_diag hY.2.2.2.2).diag_eq_zero ht,
        (isControlOn_pVariationControl hp0 hY.2.2.2.1).diag_eq_zero ht,
        NNReal.coe_zero, Real.zero_rpow (one_div_ne_zero hp0.ne'),
        Real.zero_rpow (one_div_ne_zero hp2.ne'),
        Real.zero_rpow (one_div_ne_zero hq0.ne')]
      ring
    have hord : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v → ‖Z v - Z u‖ ≤ ψ (u, v) := by
      intro u v hu hv huv
      have hZsub : Z v - Z u = pRoughIntegral Xrp.path Xrp.area Λ Y Y' (u, v) := by
        dsimp only [Z]
        rw [pRoughIntegralPath_apply, pRoughIntegralPath_apply,
          hchasles (left_mem_Icc.mpr (hu.1.trans hu.2)) hu hv]; abel
      have h1 : ‖Y u (Xrp.path v - Xrp.path u)‖ ≤ M_Y * pVariationSeminorm p Xrp.path (Icc u v) :=
        ((Y u).le_opNorm _).trans (mul_le_mul
          (norm_apply_le_of_hasFinitePVariationOn hp0 hY.2.2.1 hu)
          (by rw [← dist_eq_norm]
              exact (Xrp.hasFinitePVariationOn_path.mono
                (Icc_subset_Icc hu.1 hv.2)).dist_le_pVariationSeminorm
                hp0 (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv))
          (norm_nonneg _) (add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _)))
      have h2 : ‖Λ (Y' u) (Xrp.area (u, v))‖ ≤
          ‖Λ‖ * M_Y' * twoParamPVar (p / 2) Xrp.area u v :=
        (norm_contraction_apply_le' Λ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_apply_le_of_hasFinitePVariationOn hp0 hY.2.2.2.1 hu)
            (norm_nonneg Λ))
          (norm_le_twoParamPVar hp2 (Xrp.hasFiniteTwoParamPVar_area.mono_Icc hu.1 hv.2)
            (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv)
          (norm_nonneg _) (mul_nonneg (norm_nonneg Λ)
            (add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _))))
      have h3 := norm_pRoughIntegral_sub_germ_le Xrp Λ hΛ hqp2 hpq hY hu hv huv
      dsimp only [ψ]
      rw [pVariationControl_rpow_one_div hp0 Xrp.path huv,
        twoParamPVarControl_rpow_one_div hp2 Xrp.area huv,
        twoParamPVarControl_rpow_one_div hq0 R huv, pVariationControl_rpow_one_div hp0 Y' huv,
        hZsub, show pRoughIntegral Xrp.path Xrp.area Λ Y Y' (u, v) =
          (pRoughIntegral Xrp.path Xrp.area Λ Y Y' (u, v) - Y u (Xrp.path v - Xrp.path u) -
            Λ (Y' u) (Xrp.area (u, v))) + Y u (Xrp.path v - Xrp.path u) +
            Λ (Y' u) (Xrp.area (u, v)) by abel]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h1))
        h2)).trans_eq (by ring)
    intro t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    let m : ℝ → ℝ × ℝ := fun s ↦ (min s t₀, max s t₀)
    have hm_maps : MapsTo m (Icc a b) (Icc a b ×ˢ Icc a b) := fun s hs ↦
      ⟨by rcases min_choice s t₀ with h | h <;> simp only [m, h] <;> assumption,
       by rcases max_choice s t₀ with h | h <;> simp only [m, h] <;> assumption⟩
    have hψm : Tendsto (fun s ↦ ψ (m s)) (𝓝[Icc a b] t₀) (𝓝 0) := by
      have hm_cont : Continuous m :=
        (continuous_id.min continuous_const).prodMk (continuous_id.max continuous_const)
      have hm_tend : Tendsto m (𝓝[Icc a b] t₀) (𝓝[Icc a b ×ˢ Icc a b] (t₀, t₀)) := by
        simpa only [m, min_self, max_self] using
          (hm_cont.continuousWithinAt (s := Icc a b) (x := t₀)).tendsto_nhdsWithin hm_maps
      simpa only [Function.comp_def, hψ_diag t₀ ht₀] using
        (hψ_cont (t₀, t₀) ⟨ht₀, ht₀⟩).tendsto.comp hm_tend
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hψm
    filter_upwards [self_mem_nhdsWithin] with s hs
    rcases le_total s t₀ with hst | hts
    · rw [norm_sub_rev]; simpa only [m, min_eq_left hst, max_eq_right hst] using hord hs ht₀ hst
    · simpa only [m, min_eq_right hts, max_eq_left hts] using hord ht₀ hs hts
  have hZ_pvar : HasFinitePVariationOn p Z (Icc a b) := by
    let R₁ : ℝ × ℝ → F := fun st ↦ Y st.1 (Xrp.path st.2 - Xrp.path st.1)
    have hR₁_fin : HasFiniteTwoParamPVar p R₁ a b :=
      (twoParamPVar_le_of_norm_le_mul (R₁ := R₁) (R₂ := chordalIncrement Xrp.path) hp0
        (add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _))
        ((hasFiniteTwoParamPVar_chordalIncrement_iff p Xrp.path a b).mpr
          Xrp.hasFinitePVariationOn_path)
        fun u hu _ _ _ ↦ ((Y u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (norm_apply_le_of_hasFinitePVariationOn hp0 hY.2.2.1 hu) (norm_nonneg _))).1
    have hsplit :
        chordalIncrement Z = R₁ + controlledRemainder (chordalIncrement Xrp.path) Z Y := by
      ext st; simp only [chordalIncrement_apply, Pi.add_apply, R₁, controlledRemainder_apply]; abel
    rw [← hasFiniteTwoParamPVar_chordalIncrement_iff p, hsplit]
    exact hR₁_fin.add (hRZ_fin.of_le hq0 hqp) hp1
  exact ⟨hZ_cont, hY.1, hZ_pvar, hY.2.2.1, hRZ_fin⟩

/-- Controlled seminorm bound for the $p$-variation rough integral $(Z, Y)$. -/
theorem pqControlledSeminorm_pRoughIntegralPath_le (hqp2 : p / 2 ≤ q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b) :
    pqControlledSeminorm p q Xrp.path (pRoughIntegralPath Xrp.path Xrp.area Λ Y Y' a) Y a b ≤
      pVariationSeminorm p Y (Icc a b) +
        ‖Λ‖ * (‖Y' a‖ + pVariationSeminorm p Y' (Icc a b)) * twoParamPVar (p / 2) Xrp.area a b +
        pRoughSewingConst p q *
          (pVariationSeminorm p Xrp.path (Icc a b) *
            twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Y Y') a b +
          ‖Λ‖ * pVariationSeminorm p Y' (Icc a b) * twoParamPVar (p / 2) Xrp.area a b) := by
  rw [pqControlledSeminorm_def, add_assoc]
  exact add_le_add_right (twoParamPVar_q_pRoughRemainder_le Xrp Λ hΛ hqp2 hpq hY).2 _

/-- Boundedness of $p$-variation rough integration in `pqControlledNorm`. -/
theorem pqControlledNorm_pRoughIntegralPath_le (hab : a ≤ b) (hqp2 : p / 2 ≤ q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {Y' : ℝ → V →L[ℝ] V →L[ℝ] F}
    (hY : IsPQControlledPathOn p q Xrp.path Y Y' a b) :
    pqControlledNorm p q Xrp.path (pRoughIntegralPath Xrp.path Xrp.area Λ Y Y' a) Y a b ≤
      pRoughIntegralLipConst Xrp Λ q * pqControlledNorm p q Xrp.path Y Y' a b := by
  have hq1 : 1 ≤ q := by linarith [Xrp.two_le_p, hqp2]
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqp : q ≤ p := by
    have h1p : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two Xrp.two_le_p
    have hq2 : q < 2 := (one_div_lt_one_div zero_lt_two hq0).mp (by linarith)
    linarith [Xrp.two_le_p]
  have hZ_a : pRoughIntegralPath Xrp.path Xrp.area Λ Y Y' a a = 0 :=
    (isChaslesAdditiveOn_pRoughIntegral Xrp Λ hΛ hqp2 hpq hY).diag_eq_zero (left_mem_Icc.mpr hab)
  set N := pqControlledNorm p q Xrp.path Y Y' a b
  have hN_unfold : N = ‖Y a‖ + ‖Y' a‖ + (pVariationSeminorm p Y' (Icc a b) +
      twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Y Y') a b) := rfl
  have hYa_le : ‖Y a‖ ≤ N := by
    linarith [hN_unfold, norm_nonneg (Y' a), pVariationSeminorm_nonneg p Y' (Icc a b),
      twoParamPVar_nonneg q (controlledRemainder (chordalIncrement Xrp.path) Y Y') a b]
  have hY'a_sum_le : ‖Y' a‖ + pVariationSeminorm p Y' (Icc a b) ≤ N := by
    linarith [hN_unfold, norm_nonneg (Y a),
      twoParamPVar_nonneg q (controlledRemainder (chordalIncrement Xrp.path) Y Y') a b]
  have hY'_le : pVariationSeminorm p Y' (Icc a b) ≤ N := by
    linarith [norm_nonneg (Y' a), hY'a_sum_le]
  have hR_le : twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path) Y Y') a b ≤ N := by
    linarith [hN_unfold, norm_nonneg (Y a), norm_nonneg (Y' a),
      pVariationSeminorm_nonneg p Y' (Icc a b)]
  have hYvar_le : pVariationSeminorm p Y (Icc a b) ≤
      (pVariationSeminorm p Xrp.path (Icc a b) + 1) * N := by
    have h1 := pVariationSeminorm_le_of_isPQControlledPathOn hq1 hqp
      Xrp.hasFinitePVariationOn_path hY
    have h2 := mul_le_mul_of_nonneg_right hY'a_sum_le
      (pVariationSeminorm_nonneg p Xrp.path (Icc a b))
    linarith
  have hsemi := pqControlledSeminorm_pRoughIntegralPath_le Xrp Λ hΛ hqp2 hpq hY
  have hC0 : 0 ≤ pRoughSewingConst p q := (pRoughSewingConst_pos hpq).le
  have hA0 : 0 ≤ twoParamPVar (p / 2) Xrp.area a b := twoParamPVar_nonneg _ _ _ _
  have hX0 : 0 ≤ pVariationSeminorm p Xrp.path (Icc a b) := pVariationSeminorm_nonneg _ _ _
  have hΛA : 0 ≤ ‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b := mul_nonneg (norm_nonneg Λ) hA0
  have ht1 : ‖Λ‖ * (‖Y' a‖ + pVariationSeminorm p Y' (Icc a b)) *
      twoParamPVar (p / 2) Xrp.area a b ≤ (‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b) * N := by
    linarith [mul_le_mul_of_nonneg_left hY'a_sum_le hΛA]
  have ht2 := mul_le_mul_of_nonneg_left hR_le hX0
  have ht3 : ‖Λ‖ * pVariationSeminorm p Y' (Icc a b) * twoParamPVar (p / 2) Xrp.area a b ≤
      (‖Λ‖ * twoParamPVar (p / 2) Xrp.area a b) * N := by
    linarith [mul_le_mul_of_nonneg_left hY'_le hΛA]
  have hsew_le := mul_le_mul_of_nonneg_left (add_le_add ht2 ht3) hC0
  rw [pqControlledNorm_def, hZ_a, norm_zero, zero_add, pRoughIntegralLipConst_def]
  linarith

/-- Lipschitz continuity of $p$-variation rough integration in the $(p, q)$-controlled norm. -/
theorem pqControlledNorm_pRoughIntegralPath_sub_le (hab : a ≤ b) (hqp2 : p / 2 ≤ q)
    (hpq : 1 < 1 / p + 1 / q)
    {Y₁ Y₂ : ℝ → V →L[ℝ] F} {Y'₁ Y'₂ : ℝ → V →L[ℝ] V →L[ℝ] F}
    (h₁ : IsPQControlledPathOn p q Xrp.path Y₁ Y'₁ a b)
    (h₂ : IsPQControlledPathOn p q Xrp.path Y₂ Y'₂ a b) :
    pqControlledNorm p q Xrp.path
        (pRoughIntegralPath Xrp.path Xrp.area Λ Y₁ Y'₁ a -
          pRoughIntegralPath Xrp.path Xrp.area Λ Y₂ Y'₂ a) (Y₁ - Y₂) a b ≤
      pRoughIntegralLipConst Xrp Λ q *
        pqControlledNorm p q Xrp.path (Y₁ - Y₂) (Y'₁ - Y'₂) a b := by
  have hdiff_eq : EqOn (pRoughIntegralPath Xrp.path Xrp.area Λ Y₁ Y'₁ a -
        pRoughIntegralPath Xrp.path Xrp.area Λ Y₂ Y'₂ a)
      (pRoughIntegralPath Xrp.path Xrp.area Λ (Y₁ - Y₂) (Y'₁ - Y'₂) a) (Icc a b) := fun t ht ↦ by
    simp only [Pi.sub_apply, pRoughIntegralPath_apply]
    exact (pRoughIntegral_sub Xrp Λ hΛ hqp2 hpq h₁ h₂ (left_mem_Icc.mpr hab) ht).symm
  have hvar_eq : twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path)
        (pRoughIntegralPath Xrp.path Xrp.area Λ Y₁ Y'₁ a -
          pRoughIntegralPath Xrp.path Xrp.area Λ Y₂ Y'₂ a) (Y₁ - Y₂)) a b =
      twoParamPVar q (controlledRemainder (chordalIncrement Xrp.path)
        (pRoughIntegralPath Xrp.path Xrp.area Λ (Y₁ - Y₂) (Y'₁ - Y'₂) a) (Y₁ - Y₂)) a b := by
    rw [twoParamPVar_def, twoParamPVar_def]; congr 2; rw [twoParamEPVar_def, twoParamEPVar_def]
    exact iSup_congr fun ⟨n, u, _, hus⟩ ↦ Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i < n := Finset.mem_range.mp hi
      simp only [controlledRemainder_apply, hdiff_eq (hus i hi'.le), hdiff_eq (hus (i + 1) hi')]
  rw [pqControlledNorm_def, pqControlledSeminorm_def, hdiff_eq (left_mem_Icc.mpr hab), hvar_eq,
    ← pqControlledSeminorm_def, ← pqControlledNorm_def]
  exact pqControlledNorm_pRoughIntegralPath_le Xrp Λ hΛ hab hqp2 hpq
    (h₁.sub (by linarith [Xrp.two_le_p]) (by linarith [Xrp.two_le_p, hqp2]) h₂)

end CompleteRoughIntegral

end PRoughIntegration

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Positive witness: for every $p \in [2, 3)$, the smooth geometric lift
$(X(t) = t, \mathbb{X}(s, t) = (t - s)^2 / 2)$ is a nontrivial step-two $p$-rough path on $[0, 1]$
over $(\mathbb{R}, \mathbb{R}, \mathrm{mul})$. -/
theorem exists_isPRoughPathOn_ne_zero {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p < 3) :
    ∃ (X : ℝ → ℝ) (𝕏 : ℝ × ℝ → ℝ),
      IsPRoughPathOn (ContinuousLinearMap.mul ℝ ℝ) p X 𝕏 0 1 ∧
        X 1 - X 0 ≠ 0 ∧ 𝕏 (0, 1) ≠ 0 := by
  let X : ℝ → ℝ := id
  let 𝕏 : ℝ × ℝ → ℝ := fun st ↦ (st.2 - st.1) ^ 2 / 2
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_half : 0 < p / 2 := half_pos hp0
  have hmulB : ∀ x y : ℝ, (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂ x y = x * y := fun _ _ ↦ rfl
  have hchen : IsChenMultiplicativeOn (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂
      (fun st ↦ (chordalIncrement X st, 𝕏 st)) (Icc 0 1) := fun s u t _ _ _ ↦ by
    ext
    · simp [chenMul_def, chordalIncrement_apply, X]
    · simp only [chenMul_def, chordalIncrement_apply, X, 𝕏, id_eq, hmulB]; ring
  have hX_pvar : HasFinitePVariationOn p X (Icc 0 1) := by
    rw [← hasFiniteTwoParamPVar_chordalIncrement_iff p]
    refine (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control hp0 zero_le_one
      (isControlOn_timeControl (Icc 0 1)) (R := chordalIncrement X) fun u v hu hv huv ↦ ?_).1
    simp only [one_mul, timeControl_of_le huv, chordalIncrement_apply, X, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    have hr := Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr huv) (by linarith [hu.1, hv.2])
      (one_div_nonneg.mpr hp0.le) ((one_div_le hp0 zero_lt_one).mpr (by simpa using hp1))
    rwa [Real.rpow_one] at hr
  have h𝕏_pvar : HasFiniteTwoParamPVar (p / 2) 𝕏 0 1 := by
    refine (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control hp_half (by positivity)
      (isControlOn_timeControl (Icc 0 1)) (R := 𝕏) (C := (1 / 2 : ℝ)) fun u v hu hv huv ↦ ?_).1
    simp only [timeControl_of_le huv, 𝕏, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg (v - u)) zero_le_two)]
    have hr := Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr huv) (by linarith [hu.1, hv.2])
      (one_div_nonneg.mpr hp_half.le) ((one_div_le hp_half zero_lt_two).mpr (by linarith))
    rw [Real.rpow_two] at hr; linarith
  refine ⟨X, 𝕏, ⟨hp2, hp3, hchen, continuousOn_id,
    (((continuous_snd.sub continuous_fst).pow 2).div_const 2).continuousOn, hX_pvar, h𝕏_pvar⟩,
    by norm_num [X], by norm_num [𝕏]⟩

/-- Negative witness: a trivial zero area lift over $X(t) = t$ violates Chen multiplicativity and
hence fails `IsPRoughPathOn`. -/
theorem exists_not_isPRoughPathOn {p : ℝ} :
    ∃ (X : ℝ → ℝ) (𝕏 : ℝ × ℝ → ℝ), ¬ IsPRoughPathOn (ContinuousLinearMap.mul ℝ ℝ) p X 𝕏 0 1 := by
  refine ⟨id, 0, fun h ↦ ?_⟩
  have hmulB : ∀ x y : ℝ, (ContinuousLinearMap.mul ℝ ℝ).toLinearMap₁₂ x y = x * y := fun _ _ ↦ rfl
  have hchen := h.2.2.1.snd_eq (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simp only [Pi.zero_apply, chordalIncrement_apply, id_eq, zero_add, hmulB] at hchen
  norm_num at hchen

/-- Positive witness: $(Y(t) = t, Y'(t) = \mathrm{id})$ is a nontrivial $(2, 1)$-controlled rough
path over $X(t) = t$ on $[0, 1]$. -/
theorem exists_isPQControlledPathOn_ne_zero :
    ∃ (Y : ℝ → ℝ →L[ℝ] ℝ) (Y' : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ),
      IsPQControlledPathOn 2 1 id Y Y' 0 1 ∧ Y 1 1 ≠ 0 := by
  let Y : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  let Y' : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    fun _ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hrem0 : controlledRemainder (chordalIncrement id) Y Y' = 0 := by
    funext ⟨s, t⟩; ext
    simp [controlledRemainder_apply, chordalIncrement_apply, Y, Y']
  have hY_pvar : HasFinitePVariationOn 2 Y (Icc 0 1) := by
    rw [← hasFiniteTwoParamPVar_chordalIncrement_iff 2]
    refine (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control zero_lt_two zero_le_one
      (isControlOn_timeControl (Icc 0 1)) (R := chordalIncrement Y) fun u v hu hv huv ↦ ?_).1
    have hsub : Y v - Y u = (v - u) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [Y]
    simp only [one_mul, timeControl_of_le huv, chordalIncrement_apply, hsub, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr huv), ContinuousLinearMap.norm_id, mul_one]
    have hr := Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr huv) (by linarith [hu.1, hv.2])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at hr
  have hY'_pvar : HasFinitePVariationOn 2 Y' (Icc 0 1) := by
    rw [hasFinitePVariationOn_iff, ePVariationOn_const (by norm_num)]; exact ENNReal.zero_ne_top
  have hrem_fin : HasFiniteTwoParamPVar 1 (controlledRemainder (chordalIncrement id) Y Y') 0 1 := by
    rw [hrem0, hasFiniteTwoParamPVar_iff, twoParamEPVar_zero zero_lt_one]; exact ENNReal.zero_ne_top
  exact ⟨Y, Y', ⟨(continuous_id.smul continuous_const).continuousOn, continuousOn_const,
    hY_pvar, hY'_pvar, hrem_fin⟩, by simp [Y]⟩

/-- Negative witness: $(Y(t) = t, Y' = 0)$ over $X = 0$ on $[0, 1]$ fails to be
$(2, 1/2)$-controlled because the identity path has infinite $(1/2)$-variation on $[0, 1]$. -/
theorem exists_not_isPQControlledPathOn :
    ∃ (Y : ℝ → ℝ) (Y' : ℝ → ℝ →L[ℝ] ℝ), ¬ IsPQControlledPathOn 2 (1 / 2) 0 Y Y' 0 1 := by
  refine ⟨id, 0, fun h ↦ ?_⟩
  have hfin : HasFiniteTwoParamPVar (1 / 2) (chordalIncrement (id : ℝ → ℝ)) 0 1 := by
    have heq : controlledRemainder (chordalIncrement (0 : ℝ → ℝ)) id (0 : ℝ → ℝ →L[ℝ] ℝ) =
        chordalIncrement id := by ext st; simp [controlledRemainder_apply, chordalIncrement_apply]
    exact heq ▸ h.2.2.2.2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (twoParamPVar (1 / 2) (chordalIncrement (id : ℝ → ℝ)) 0 1 ^ (1 / 2 : ℝ))
  let n : ℕ := max 1 (N ^ 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hu_mono : MonotoneOn u (Iic n) := fun i _ j _ hij ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn_pos.le
  have hu_mem : ∀ i ≤ n, u i ∈ Icc 0 1 := fun i hi ↦
    ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi)⟩
  have hsum := hfin.sum_norm_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num) hu_mono hu_mem
  have heval : ∑ i ∈ Finset.range n,
      ‖chordalIncrement (id : ℝ → ℝ) (u i, u (i + 1))‖ ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hstep : ∀ i ∈ Finset.range n,
        ‖chordalIncrement (id : ℝ → ℝ) (u i, u (i + 1))‖ ^ (1 / 2 : ℝ) =
          ((1 : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := fun i _ ↦ by
      simp only [chordalIncrement_apply, id_eq, u, Real.norm_eq_abs]
      rw [show ((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ) = 1 / (n : ℝ) by push_cast; ring,
        abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.div_rpow zero_le_one hn_pos.le, Real.one_rpow, mul_one_div,
      div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]
    norm_num
  rw [heval] at hsum
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((N : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) (by exact_mod_cast le_max_right 1 (N ^ 2)) (by norm_num)
    rwa [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg N),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
  linarith

/-- Sharpness of the sewing threshold $1 / p + 1 / q > 1$: at the critical exponent
$1 / 2 + 1 / 2 = 1$, the continuous germ `RoughPath.criticalLogGerm` satisfies a linear
time-control coboundary bound of order $1 / 2 + 1 / 2$, yet its dyadic sums diverge on $[0, 1]$. -/
theorem exists_critical_exponent_not_tendsto :
    ∃ Ξ : ℝ × ℝ → ℝ, Continuous Ξ ∧
      (∀ ⦃s u t : ℝ⦄, s ≤ u → u ≤ t →
        ‖germCoboundary Ξ (s, u, t)‖ ≤ 2 * (timeControl (s, t) : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2)) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n ↦ dyadicGermSum n Ξ (0, 1)) atTop (𝓝 L) := by
  refine ⟨criticalLogGerm, continuous_criticalLogGerm, fun s u t hsu hut ↦ ?_,
    not_exists_tendsto_dyadicGermSum_criticalLogGerm⟩
  rw [timeControl_of_le (hsu.trans hut), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hb := germCoboundary_criticalLogGerm_bounds hsu hut
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

end Witnesses

end RoughPath
