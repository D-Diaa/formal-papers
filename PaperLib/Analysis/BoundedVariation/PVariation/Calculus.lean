module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Wiener $p$-Variation: Scale Interpolation, Banach-Space Calculus, and Hölder Embedding

Exponent monotonicity, oscillation interpolation, Lipschitz and continuous linear postcomposition
bounds, algebraic invariance and Minkowski subadditivity (`1 ≤ p`), quantitative Hölder
embeddings, exact evaluations on `id`, and non-vacuity / non-tautology witnesses.

## Main declarations

- `ePVariationOn_le_rpow_of_le`, `HasFinitePVariationOn.of_le`, `pVariationSeminorm_le_of_le`,
  `ePVariationOn_le_mul_of_edist_le`, `pVariationSeminorm_le_of_dist_le`: exponent monotonicity
  and multiplicative oscillation interpolation (`p ≤ q`).
- `LipschitzOnWith.ePVariationOn_comp_le`, `LipschitzWith.ePVariationOn_comp_le`,
  `ContinuousLinearMap.ePVariationOn_comp_le`, `ePVariationOn_const_smul`: Lipschitz, continuous
  linear, and scalar-homogeneity bounds.
- `ePVariationOn_add_rpow_one_div_le`, `HasFinitePVariationOn.add`, `HasFinitePVariationOn.sub`,
  `pVariationSeminorm_add_le`, `pVariationSeminorm_sub_le`: Minkowski subadditivity (`1 ≤ p`).
- `HolderOnWith.ePVariationOn_one_div_le`, `HolderOnWith.hasFinitePVariationOn_Icc`,
  `HolderOnWith.pVariationSeminorm_Icc_le`: quantitative embedding of `r`-Hölder maps (`0 < r`)
  on `[a, b]` into finite `(1 / r)`-variation with seminorm bound `C * (b - a) ^ r`.
- `ePVariationOn_id_Icc`, `pVariationSeminorm_id_Icc`,
  `exists_hasFinitePVariationOn_and_pVariationSeminorm_pos`,
  `exists_not_hasFinitePVariationOn_nat`: exact `id` evaluations and positive/negative witnesses.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Scale interpolation, Banach-space calculus, and Hölder embedding -/

section Calculus
variable {α : Type*} [LinearOrder α]
variable {M N : Type*} [PseudoEMetricSpace M] [PseudoEMetricSpace N]
variable {E : Type*} [PseudoMetricSpace E]
variable {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

private lemma sum_rpow_le_rpow_sum_ennreal {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) : (∑ i ∈ s, g i ^ r) ≤ (∑ i ∈ s, g i) ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
  | cons _ _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

/-- Exponent comparison in `ℝ≥0∞` (`0 < p ≤ q`): `V_q(f, s) ≤ V_p(f, s) ^ (q / p)`. -/
theorem ePVariationOn_le_rpow_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : α → M) (s : Set α) :
    ePVariationOn q f s ≤ ePVariationOn p f s ^ (q / p) := by
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  rw [ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hcongr : (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ q) =
      ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) ^ p) ^ (q / p) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
  rw [hcongr]
  exact (sum_rpow_le_rpow_sum_ennreal _ _ hqp).trans
    (ENNReal.rpow_le_rpow (ePVariationOn.sum_le hu hus) (zero_le_one.trans hqp))

/-- Exponent monotonicity of `HasFinitePVariationOn` (`0 < p ≤ q`). -/
theorem HasFinitePVariationOn.of_le {p q : ℝ} {f : α → M} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hp : 0 < p) (hpq : p ≤ q) :
    HasFinitePVariationOn q f s :=
  hasFinitePVariationOn_iff_lt_top.mpr <| (ePVariationOn_le_rpow_of_le hp hpq f s).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (hp.le.trans hpq) hp.le)
      (hasFinitePVariationOn_iff.mp hf))

/-- Exponent monotonicity of `pVariationSeminorm` (`0 < p ≤ q`, `HasFinitePVariationOn p f s`). -/
theorem pVariationSeminorm_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : α → M} {s : Set α}
    (hf : HasFinitePVariationOn p f s) :
    pVariationSeminorm q f s ≤ pVariationSeminorm p f s := by
  have hq : 0 < q := hp.trans_le hpq
  rw [← ENNReal.ofReal_le_ofReal_iff (pVariationSeminorm_nonneg p f s),
    ofReal_pVariationSeminorm hq (hf.of_le hp hpq), ofReal_pVariationSeminorm hp hf]
  have hle := ENNReal.rpow_le_rpow (ePVariationOn_le_rpow_of_le hp hpq f s)
    (one_div_nonneg.mpr hq.le)
  have hexp : q / p * (1 / q) = 1 / p := by have := hq.ne'; field_simp
  rwa [← ENNReal.rpow_mul, hexp] at hle

/-- Multiplicative oscillation interpolation in `ℝ≥0∞` (`0 ≤ p ≤ q`). -/
theorem ePVariationOn_le_mul_of_edist_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) {f : α → M}
    {s : Set α} {D : ℝ≥0∞} (hD : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ D) :
    ePVariationOn q f s ≤ D ^ (q - p) * ePVariationOn p f s := by
  have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
  rw [ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ q
      = ∑ i ∈ Finset.range n,
          edist (f (u (i + 1))) (f (u i)) ^ (q - p) * edist (f (u (i + 1))) (f (u i)) ^ p :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hqp hp, sub_add_cancel]
    _ ≤ ∑ i ∈ Finset.range n, D ^ (q - p) * edist (f (u (i + 1))) (f (u i)) ^ p :=
        Finset.sum_le_sum fun i _ ↦ by gcongr; exact hD _ (hus (i + 1)) _ (hus i)
    _ = D ^ (q - p) * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ D ^ (q - p) * ePVariationOn p f s := by gcongr; exact ePVariationOn.sum_le hu hus

/-- Real multiplicative oscillation interpolation (`0 < p ≤ q`): if `dist (f x) (f y) ≤ C` on `s`,
then `pVariationSeminorm q f s ≤ C ^ (1 - p / q) * pVariationSeminorm p f s ^ (p / q)`. -/
theorem pVariationSeminorm_le_of_dist_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : α → E}
    {s : Set α} (hf : HasFinitePVariationOn p f s) {C : ℝ}
    (hC : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C) :
    pVariationSeminorm q f s ≤ C ^ (1 - p / q) * pVariationSeminorm p f s ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [pVariationSeminorm_empty hp, pVariationSeminorm_empty hq,
      Real.zero_rpow (div_ne_zero hp.ne' hq.ne')]
  have hC0 : 0 ≤ C := by simpa only [dist_self] using hC x₀ hx₀ x₀ hx₀
  have hle := ePVariationOn_le_mul_of_edist_le hp.le hpq fun x hx y hy ↦
    edist_dist (f x) (f y) ▸ ENNReal.ofReal_le_ofReal (hC x hx y hy)
  have htop : ENNReal.ofReal C ^ (q - p) * ePVariationOn p f s ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hpq) ENNReal.ofReal_ne_top)
      (hasFinitePVariationOn_iff.mp hf)
  have htoReal : (ePVariationOn q f s).toReal ≤ C ^ (q - p) * (ePVariationOn p f s).toReal := by
    have h1 := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC0] at h1
  calc pVariationSeminorm q f s
      ≤ (C ^ (q - p) * (ePVariationOn p f s).toReal) ^ (1 / q) := by
        rw [pVariationSeminorm_def]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hq.le)
    _ = C ^ (1 - p / q) * pVariationSeminorm p f s ^ (p / q) := by
        have hexp : 1 / p * (p / q) = 1 / q := by have := hp.ne'; field_simp
        rw [Real.mul_rpow (Real.rpow_nonneg hC0 _) ENNReal.toReal_nonneg, ← Real.rpow_mul hC0,
          sub_mul, mul_one_div_cancel hq.ne', mul_one_div, pVariationSeminorm_def,
          ← Real.rpow_mul ENNReal.toReal_nonneg, hexp]

/-- Postcomposition with a `K`-Lipschitz map on `t` scales `ePVariationOn` by at most `K ^ p`. -/
theorem LipschitzOnWith.ePVariationOn_comp_le {K : ℝ≥0} {g : M → N} {t : Set M}
    (hg : LipschitzOnWith K g t) {f : α → M} {s : Set α} (hf : MapsTo f s t) {p : ℝ} (hp : 0 ≤ p) :
    ePVariationOn p (g ∘ f) s ≤ (K : ℝ≥0∞) ^ p * ePVariationOn p f s := by
  rw [ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (g (f (u (i + 1)))) (g (f (u i))) ^ p
      ≤ ∑ i ∈ Finset.range n, ((K : ℝ≥0∞) * edist (f (u (i + 1))) (f (u i))) ^ p :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hg (hf (hus (i + 1))) (hf (hus i))) hp
    _ = (K : ℝ≥0∞) ^ p * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (K : ℝ≥0∞) ^ p * ePVariationOn p f s := by gcongr; exact ePVariationOn.sum_le hu hus

/-- Postcomposition with a `K`-Lipschitz map on `t` preserves `HasFinitePVariationOn` (`0 ≤ p`). -/
theorem LipschitzOnWith.hasFinitePVariationOn_comp {K : ℝ≥0} {g : M → N} {t : Set M}
    (hg : LipschitzOnWith K g t) {f : α → M} {s : Set α} (hf : MapsTo f s t) {p : ℝ} (hp : 0 ≤ p)
    (hfv : HasFinitePVariationOn p f s) : HasFinitePVariationOn p (g ∘ f) s :=
  hasFinitePVariationOn_iff.mpr <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.coe_ne_top)
      (hasFinitePVariationOn_iff.mp hfv))
    (hg.ePVariationOn_comp_le hf hp)

/-- Postcomposition with a `K`-Lipschitz map on `t` scales `pVariationSeminorm` by at most `K`. -/
theorem LipschitzOnWith.pVariationSeminorm_comp_le {K : ℝ≥0} {g : M → N} {t : Set M}
    (hg : LipschitzOnWith K g t) {f : α → M} {s : Set α} (hf : MapsTo f s t) {p : ℝ} (hp : 0 < p)
    (hfv : HasFinitePVariationOn p f s) :
    pVariationSeminorm p (g ∘ f) s ≤ K * pVariationSeminorm p f s := by
  have htop : (K : ℝ≥0∞) ^ p * ePVariationOn p f s ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top)
      (hasFinitePVariationOn_iff.mp hfv)
  have htoReal :
      (ePVariationOn p (g ∘ f) s).toReal ≤ (K : ℝ) ^ p * (ePVariationOn p f s).toReal := by
    have h1 := ENNReal.toReal_mono htop (hg.ePVariationOn_comp_le hf hp.le)
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at h1
  calc pVariationSeminorm p (g ∘ f) s
      ≤ ((K : ℝ) ^ p * (ePVariationOn p f s).toReal) ^ (1 / p) := by
        rw [pVariationSeminorm_def]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)
    _ = K * pVariationSeminorm p f s := by
        rw [Real.mul_rpow (Real.rpow_nonneg K.coe_nonneg _) ENNReal.toReal_nonneg,
          ← Real.rpow_mul K.coe_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
          pVariationSeminorm_def]

/-- Postcomposition with a globally `K`-Lipschitz map scales `ePVariationOn` by at most `K ^ p`. -/
theorem LipschitzWith.ePVariationOn_comp_le {K : ℝ≥0} {g : M → N} (hg : LipschitzWith K g)
    (f : α → M) (s : Set α) {p : ℝ} (hp : 0 ≤ p) :
    ePVariationOn p (g ∘ f) s ≤ (K : ℝ≥0∞) ^ p * ePVariationOn p f s :=
  hg.lipschitzOnWith.ePVariationOn_comp_le (mapsTo_univ f s) hp

/-- Postcomposition with a globally `K`-Lipschitz map preserves finite $p$-variation (`0 ≤ p`). -/
theorem LipschitzWith.hasFinitePVariationOn_comp {K : ℝ≥0} {g : M → N} (hg : LipschitzWith K g)
    {f : α → M} {s : Set α} {p : ℝ} (hp : 0 ≤ p) (hfv : HasFinitePVariationOn p f s) :
    HasFinitePVariationOn p (g ∘ f) s :=
  hg.lipschitzOnWith.hasFinitePVariationOn_comp (mapsTo_univ f s) hp hfv

/-- Postcomposition with a globally `K`-Lipschitz map scales `pVariationSeminorm` by at most `K`. -/
theorem LipschitzWith.pVariationSeminorm_comp_le {K : ℝ≥0} {g : M → N} (hg : LipschitzWith K g)
    {f : α → M} {s : Set α} {p : ℝ} (hp : 0 < p) (hfv : HasFinitePVariationOn p f s) :
    pVariationSeminorm p (g ∘ f) s ≤ K * pVariationSeminorm p f s :=
  hg.lipschitzOnWith.pVariationSeminorm_comp_le (mapsTo_univ f s) hp hfv

section ContinuousLinearMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
/-- Postcomposition with `L : F →L[𝕜] G` scales `ePVariationOn` by at most `‖L‖ₑ ^ p` (`0 ≤ p`). -/
theorem ContinuousLinearMap.ePVariationOn_comp_le (L : F →L[𝕜] G) (f : α → F) (s : Set α)
    {p : ℝ} (hp : 0 ≤ p) : ePVariationOn p (L ∘ f) s ≤ ‖L‖ₑ ^ p * ePVariationOn p f s := by
  rw [eNorm_eq_nnNorm]; exact L.lipschitzWith.ePVariationOn_comp_le f s hp

/-- Postcomposition with `L : F →L[𝕜] G` preserves `HasFinitePVariationOn` (`0 ≤ p`). -/
theorem ContinuousLinearMap.hasFinitePVariationOn_comp (L : F →L[𝕜] G) {f : α → F} {s : Set α}
    {p : ℝ} (hp : 0 ≤ p) (hf : HasFinitePVariationOn p f s) : HasFinitePVariationOn p (L ∘ f) s :=
  L.lipschitzWith.hasFinitePVariationOn_comp hp hf

/-- Postcomposition with `L : F →L[𝕜] G` scales `pVariationSeminorm` by at most `‖L‖` (`0 < p`). -/
theorem ContinuousLinearMap.pVariationSeminorm_comp_le (L : F →L[𝕜] G) {f : α → F} {s : Set α}
    {p : ℝ} (hp : 0 < p) (hf : HasFinitePVariationOn p f s) :
    pVariationSeminorm p (L ∘ f) s ≤ ‖L‖ * pVariationSeminorm p f s := by
  simpa only [coe_nnNorm] using L.lipschitzWith.pVariationSeminorm_comp_le hp hf
end ContinuousLinearMap

/-- Pointwise negation leaves `ePVariationOn` invariant. -/
@[simp, grind =] theorem ePVariationOn_neg (p : ℝ) (f : α → F) (s : Set α) :
    ePVariationOn p (-f) s = ePVariationOn p f s := by
  rw [ePVariationOn_def, ePVariationOn_def]
  exact iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, edist_neg_neg]

/-- Pointwise negation leaves `pVariationSeminorm` invariant. -/
@[simp, grind =] theorem pVariationSeminorm_neg (p : ℝ) (f : α → F) (s : Set α) :
    pVariationSeminorm p (-f) s = pVariationSeminorm p f s := by simp [pVariationSeminorm_def]

/-- Pointwise negation preserves `HasFinitePVariationOn`. -/
theorem HasFinitePVariationOn.neg {p : ℝ} {f : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) : HasFinitePVariationOn p (-f) s := by simpa using hf

/-- Right translation by a constant vector leaves `ePVariationOn` invariant. -/
@[simp] theorem ePVariationOn_add_const (p : ℝ) (f : α → F) (c : F) (s : Set α) :
    ePVariationOn p (fun x ↦ f x + c) s = ePVariationOn p f s := by
  rw [ePVariationOn_def, ePVariationOn_def]
  exact iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [edist_add_right]

/-- Subtracting a constant vector leaves `ePVariationOn` invariant. -/
@[simp] theorem ePVariationOn_sub_const (p : ℝ) (f : α → F) (c : F) (s : Set α) :
    ePVariationOn p (fun x ↦ f x - c) s = ePVariationOn p f s := by
  simpa only [sub_eq_add_neg] using ePVariationOn_add_const p f (-c) s

/-- Right translation by a constant vector leaves `pVariationSeminorm` invariant. -/
@[simp] theorem pVariationSeminorm_add_const (p : ℝ) (f : α → F) (c : F) (s : Set α) :
    pVariationSeminorm p (fun x ↦ f x + c) s = pVariationSeminorm p f s := by
  simp [pVariationSeminorm_def]

/-- Subtracting a constant vector leaves `pVariationSeminorm` invariant. -/
@[simp] theorem pVariationSeminorm_sub_const (p : ℝ) (f : α → F) (c : F) (s : Set α) :
    pVariationSeminorm p (fun x ↦ f x - c) s = pVariationSeminorm p f s := by
  simp [pVariationSeminorm_def]

/-- Right translation by a constant vector preserves `HasFinitePVariationOn`. -/
theorem HasFinitePVariationOn.add_const {p : ℝ} {f : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (c : F) : HasFinitePVariationOn p (fun x ↦ f x + c) s := by
  simpa using hf

/-- Subtracting a constant vector preserves `HasFinitePVariationOn`. -/
theorem HasFinitePVariationOn.sub_const {p : ℝ} {f : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (c : F) : HasFinitePVariationOn p (fun x ↦ f x - c) s := by
  simpa using hf

section ConstSMul
variable {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
/-- Scalar multiplication scales `ePVariationOn` by `‖c‖ₑ ^ p` (`0 ≤ p`). -/
theorem ePVariationOn_const_smul {p : ℝ} (hp : 0 ≤ p) (c : 𝕜) (f : α → F) (s : Set α) :
    ePVariationOn p (c • f) s = ‖c‖ₑ ^ p * ePVariationOn p f s := by
  rw [ePVariationOn_def, ePVariationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← smul_sub,
      eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]

/-- Positive homogeneity of `pVariationSeminorm` under scalar multiplication (`0 < p`). -/
theorem pVariationSeminorm_const_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (f : α → F) (s : Set α) :
    pVariationSeminorm p (c • f) s = ‖c‖ * pVariationSeminorm p f s := by
  rw [pVariationSeminorm_def, ePVariationOn_const_smul hp.le, ENNReal.toReal_mul,
    Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← pVariationSeminorm_def]
  congr 1
  rw [← ENNReal.toReal_rpow, toReal_eNorm, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Scalar multiplication preserves `HasFinitePVariationOn` (`0 ≤ p`). -/
theorem HasFinitePVariationOn.const_smul {p : ℝ} {f : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hp : 0 ≤ p) (c : 𝕜) :
    HasFinitePVariationOn p (c • f) s := by
  rw [hasFinitePVariationOn_iff, ePVariationOn_const_smul hp]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top)
    (hasFinitePVariationOn_iff.mp hf)
end ConstSMul

/-- Extended Minkowski inequality for `ePVariationOn` (`1 ≤ p`). -/
theorem ePVariationOn_add_rpow_one_div_le {p : ℝ} (hp : 1 ≤ p) (f g : α → F) (s : Set α) :
    ePVariationOn p (f + g) s ^ (1 / p) ≤
      ePVariationOn p f s ^ (1 / p) + ePVariationOn p g s ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, ← one_div, ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have htri : ∀ i, edist ((f + g) (u (i + 1))) ((f + g) (u i)) ≤
      edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i)) := fun _ ↦ by
    simp only [Pi.add_apply, eDist_eq_eNorm_sub, add_sub_add_comm]; exact eNorm_add_le _ _
  have hle : (∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i)) ^ p) ^ (1 / p) ≤
      ePVariationOn p f s ^ (1 / p) + ePVariationOn p g s ^ (1 / p) :=
    calc (∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i)) ^ p) ^ (1 / p)
        ≤ (∑ i ∈ Finset.range n,
            (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow
            (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (htri i) hp0.le)
            (one_div_nonneg.mpr hp0.le)
      _ ≤ (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p) ^ (1 / p) +
          (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p) ^ (1 / p) :=
          ENNReal.Lp_add_le _ _ _ hp
      _ ≤ ePVariationOn p f s ^ (1 / p) + ePVariationOn p g s ^ (1 / p) :=
          add_le_add
            (ENNReal.rpow_le_rpow (ePVariationOn.sum_le hu hus) (one_div_nonneg.mpr hp0.le))
            (ENNReal.rpow_le_rpow (ePVariationOn.sum_le hu hus) (one_div_nonneg.mpr hp0.le))
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Pointwise addition preserves `HasFinitePVariationOn` (`1 ≤ p`). -/
theorem HasFinitePVariationOn.add {p : ℝ} {f g : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hg : HasFinitePVariationOn p g s) (hp : 1 ≤ p) :
    HasFinitePVariationOn p (f + g) s := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htop : ePVariationOn p (f + g) s ^ (1 / p) < ⊤ :=
    (ePVariationOn_add_rpow_one_div_le hp f g s).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) (hasFinitePVariationOn_iff.mp hf),
        ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
          (hasFinitePVariationOn_iff.mp hg)⟩)
  rw [hasFinitePVariationOn_iff_lt_top]
  have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le htop.ne
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Pointwise subtraction preserves `HasFinitePVariationOn` (`1 ≤ p`). -/
theorem HasFinitePVariationOn.sub {p : ℝ} {f g : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hg : HasFinitePVariationOn p g s) (hp : 1 ≤ p) :
    HasFinitePVariationOn p (f - g) s :=
  sub_eq_add_neg f g ▸ hf.add hg.neg hp

/-- Minkowski subadditivity of `pVariationSeminorm` under addition (`1 ≤ p`). -/
theorem pVariationSeminorm_add_le {p : ℝ} (hp : 1 ≤ p) {f g : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hg : HasFinitePVariationOn p g s) :
    pVariationSeminorm p (f + g) s ≤ pVariationSeminorm p f s + pVariationSeminorm p g s := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (pVariationSeminorm_nonneg p f s) (pVariationSeminorm_nonneg p g s)),
    ENNReal.ofReal_add (pVariationSeminorm_nonneg p f s) (pVariationSeminorm_nonneg p g s),
    ofReal_pVariationSeminorm hp0 (hf.add hg hp), ofReal_pVariationSeminorm hp0 hf,
    ofReal_pVariationSeminorm hp0 hg]
  exact ePVariationOn_add_rpow_one_div_le hp f g s

/-- Minkowski subadditivity of `pVariationSeminorm` under subtraction (`1 ≤ p`). -/
theorem pVariationSeminorm_sub_le {p : ℝ} (hp : 1 ≤ p) {f g : α → F} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hg : HasFinitePVariationOn p g s) :
    pVariationSeminorm p (f - g) s ≤ pVariationSeminorm p f s + pVariationSeminorm p g s := by
  rw [sub_eq_add_neg, ← pVariationSeminorm_neg p g s]
  exact pVariationSeminorm_add_le hp hf hg.neg

section HolderEmbedding
/-- General Hölder-to-$p$-variation bound on a linearly ordered extended pseudometric domain:
`HolderOnWith C r f s` (`0 < r`) gives `ePVariationOn (1 / r) f s ≤ C ^ (1 / r) * V_1(id, s)`. -/
theorem HolderOnWith.ePVariationOn_one_div_le {γ : Type*} [LinearOrder γ] [PseudoEMetricSpace γ]
    {C r : ℝ≥0} {f : γ → M} {s : Set γ} (hf : HolderOnWith C r f s) (hr : 0 < r) :
    ePVariationOn (1 / (r : ℝ)) f s ≤ (C : ℝ≥0∞) ^ (1 / (r : ℝ)) * eVariationOn id s := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hp_nonneg : 0 ≤ 1 / (r : ℝ) := (one_div_pos.mpr hr_pos).le
  rw [ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (1 / (r : ℝ))
      ≤ ∑ i ∈ Finset.range n,
          ((C : ℝ≥0∞) * edist (u (i + 1)) (u i) ^ (r : ℝ)) ^ (1 / (r : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          ENNReal.rpow_le_rpow (hf.edist_le (hus (i + 1)) (hus i)) hp_nonneg
    _ = (C : ℝ≥0∞) ^ (1 / (r : ℝ)) * ∑ i ∈ Finset.range n, edist (u (i + 1)) (u i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_nonneg, ← ENNReal.rpow_mul,
            mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    _ ≤ (C : ℝ≥0∞) ^ (1 / (r : ℝ)) * eVariationOn id s := by
        gcongr; exact eVariationOn.sum_le (f := id) hu hus

/-- Every `(C, r)`-Hölder map (`0 < r`) on `s ⊆ Icc a b` in `ℝ` has finite `(1 / r)`-variation. -/
theorem HolderOnWith.hasFinitePVariationOn_of_subset_Icc {C r : ℝ≥0} {f : ℝ → M} {s : Set ℝ}
    {a b : ℝ} (hf : HolderOnWith C r f s) (hr : 0 < r) (hs : s ⊆ Icc a b) :
    HasFinitePVariationOn (1 / (r : ℝ)) f s := by
  have hp_nonneg : 0 ≤ 1 / (r : ℝ) := (one_div_pos.mpr (NNReal.coe_pos.mpr hr)).le
  have hle : ePVariationOn (1 / (r : ℝ)) f s ≤
      (C : ℝ≥0∞) ^ (1 / (r : ℝ)) * ENNReal.ofReal (b - a) :=
    (hf.ePVariationOn_one_div_le hr).trans <| by
      rw [← eVariationOn_id_Icc a b]; gcongr; exact eVariationOn.mono id hs
  exact hasFinitePVariationOn_iff.mpr <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_nonneg ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) hle

/-- Quantitative `(1 / r)`-variation seminorm bound on `s ⊆ Icc a b` (`a ≤ b`, `0 < r`). -/
theorem HolderOnWith.pVariationSeminorm_le_of_subset_Icc {C r : ℝ≥0} {f : ℝ → M} {s : Set ℝ}
    {a b : ℝ} (hf : HolderOnWith C r f s) (hr : 0 < r) (hab : a ≤ b) (hs : s ⊆ Icc a b) :
    pVariationSeminorm (1 / (r : ℝ)) f s ≤ (C : ℝ) * (b - a) ^ (r : ℝ) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hp_pos : 0 < 1 / (r : ℝ) := one_div_pos.mpr hr_pos
  have hle : ePVariationOn (1 / (r : ℝ)) f s ≤
      (C : ℝ≥0∞) ^ (1 / (r : ℝ)) * ENNReal.ofReal (b - a) :=
    (hf.ePVariationOn_one_div_le hr).trans <| by
      rw [← eVariationOn_id_Icc a b]; gcongr; exact eVariationOn.mono id hs
  have htop : (C : ℝ≥0∞) ^ (1 / (r : ℝ)) * ENNReal.ofReal (b - a) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top
  have htoReal :
      (ePVariationOn (1 / (r : ℝ)) f s).toReal ≤ (C : ℝ) ^ (1 / (r : ℝ)) * (b - a) := by
    have h1 := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h1
  calc pVariationSeminorm (1 / (r : ℝ)) f s
      ≤ ((C : ℝ) ^ (1 / (r : ℝ)) * (b - a)) ^ (1 / (1 / (r : ℝ))) := by
        rw [pVariationSeminorm_def]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp_pos.le)
    _ = (C : ℝ) * (b - a) ^ (r : ℝ) := by
        rw [one_div_one_div, Real.mul_rpow (Real.rpow_nonneg C.coe_nonneg _) (sub_nonneg.mpr hab),
          ← Real.rpow_mul C.coe_nonneg, one_div_mul_cancel hr_pos.ne', Real.rpow_one]

/-- Every `(C, r)`-Hölder map (`0 < r`) on `Icc a b ⊆ ℝ` has finite `(1 / r)`-variation. -/
theorem HolderOnWith.hasFinitePVariationOn_Icc {C r : ℝ≥0} {f : ℝ → M} {a b : ℝ}
    (hf : HolderOnWith C r f (Icc a b)) (hr : 0 < r) :
    HasFinitePVariationOn (1 / (r : ℝ)) f (Icc a b) :=
  hf.hasFinitePVariationOn_of_subset_Icc hr Subset.rfl

/-- Quantitative Hölder-to-$p$-variation embedding on `[a, b]` (`a ≤ b`, `0 < r`). -/
theorem HolderOnWith.pVariationSeminorm_Icc_le {C r : ℝ≥0} {f : ℝ → M} {a b : ℝ}
    (hf : HolderOnWith C r f (Icc a b)) (hr : 0 < r) (hab : a ≤ b) :
    pVariationSeminorm (1 / (r : ℝ)) f (Icc a b) ≤ (C : ℝ) * (b - a) ^ (r : ℝ) :=
  hf.pVariationSeminorm_le_of_subset_Icc hr hab Subset.rfl
end HolderEmbedding

/-- Exact extended $p$-variation of `id : ℝ → ℝ` on `Icc a b` (`1 ≤ p`, `a ≤ b`). -/
@[simp] theorem ePVariationOn_id_Icc {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b) :
    ePVariationOn p (id : ℝ → ℝ) (Icc a b) = ENNReal.ofReal (b - a) ^ p := by
  refine le_antisymm ?_ ?_
  · simpa only [ePVariationOn_one, eVariationOn_id_Icc, div_one] using
      ePVariationOn_le_rpow_of_le zero_lt_one hp id (Icc a b)
  · have h := edist_rpow_le_ePVariationOn (p := p) (f := (id : ℝ → ℝ))
      (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
    simpa only [id_eq, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- Exact real $p$-variation seminorm of `id : ℝ → ℝ` on `Icc a b` (`1 ≤ p`, `a ≤ b`). -/
@[simp] theorem pVariationSeminorm_id_Icc {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b) :
    pVariationSeminorm p (id : ℝ → ℝ) (Icc a b) = b - a := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [pVariationSeminorm_def, ePVariationOn_id_Icc hp hab, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← Real.rpow_mul (sub_nonneg.mpr hab),
    mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Non-vacuity witness on any nontrivial real normed space `V` (`a < b`, `1 ≤ p`). -/
theorem exists_hasFinitePVariationOn_and_pVariationSeminorm_pos
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) :
    ∃ f : ℝ → V, Continuous f ∧ HasFinitePVariationOn p f (Icc a b) ∧
      0 < pVariationSeminorm p f (Icc a b) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hid : HasFinitePVariationOn p (id : ℝ → ℝ) (Icc a b) :=
    ((hasFinitePVariationOn_one_iff id (Icc a b)).mpr (BoundedVariationOn.id_Icc a b)).of_le
      zero_lt_one hp
  have hf : HasFinitePVariationOn p (L ∘ id) (Icc a b) :=
    L.hasFinitePVariationOn_comp (zero_le_one.trans hp) hid
  refine ⟨L ∘ id, L.continuous, hf, lt_of_lt_of_le ?_
    (hf.dist_le_pVariationSeminorm (zero_lt_one.trans_le hp)
      (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le))⟩
  simp only [Function.comp_apply, id_eq, L, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hab.ne')) (norm_pos_iff.mpr hv)

/-- Non-tautology witness on `ℕ` into any nontrivial metric space `Z` (`0 < p`). -/
theorem exists_not_hasFinitePVariationOn_nat {Z : Type*} [MetricSpace Z] [Nontrivial Z]
    {p : ℝ} (hp : 0 < p) : ∃ f : ℕ → Z, ¬ HasFinitePVariationOn p f univ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  let f : ℕ → Z := fun n ↦ if n % 2 = 0 then x else y
  refine ⟨f, ?_⟩
  rw [hasFinitePVariationOn_iff, not_not, eq_top_iff]
  have hd : 0 < edist x y ^ p := ENNReal.rpow_pos (edist_pos.mpr hxy) (edist_ne_top x y)
  have hbound : ∀ n : ℕ, (n : ℝ≥0∞) * edist x y ^ p ≤ ePVariationOn p f univ := fun n ↦ by
    have hterm : ∀ i : ℕ, edist (f (i + 1)) (f i) ^ p = edist x y ^ p := fun i ↦ by
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · simp [f, h0, show (i + 1) % 2 = 1 by omega, edist_comm]
      · simp [f, h1, show (i + 1) % 2 = 0 by omega]
    simpa [hterm] using ePVariationOn.sum_le (p := p) (f := f) (n := n) (u := id) monotone_id
      fun _ ↦ mem_univ _
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * edist x y ^ p) atTop (𝓝 (⊤ * edist x y ^ p)) :=
    ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp.le (edist_ne_top x y)))
  rw [ENNReal.top_mul hd.ne'] at htend
  exact le_of_tendsto htend (Eventually.of_forall hbound)
end Calculus
