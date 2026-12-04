module

public import PaperLib.Analysis.CompressibleNavierStokes.BreschDesjardins
public import PaperLib.Analysis.CompressibleNavierStokes.SpatialStep

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint `C^∞` Slab Regularity and Smooth Slab Gluing

This module upgrades the all-order spatial regularity sequences constructed in
`SpatialStep.lean` to joint spacetime smoothness `ContDiffOn ℝ ∞` on closed slabs
`[t₀, t₁] × ℝ`, verifies the physical divergence-form 1D Lagrangian compressible
Navier–Stokes equations, and establishes smooth gluing of compatible slab solutions
across shared time slices `[a, b] ∪ [b, c] = [a, c]`.

## Main declarations

- `CompressibleNavierStokes.IsSmoothSlabSolution`: classical smooth bounded positive
  unit-viscosity solution on a closed slab `[a, b] × ℝ`.
- `CompressibleNavierStokes.exists_smooth_slab_solution`: uniform-time local smooth
  well-posedness from smooth bounded positive initial data.
- `CompressibleNavierStokes.glue_smooth_slab_solutions`: smooth gluing of two compatible
  slab solutions on `[a, b]` and `[b, c]`.
- `CompressibleNavierStokes.isSmoothSlabSolution_mono`: restriction of a smooth slab
  solution to any sub-slab `[c, d] ⊆ [a, b]`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped ContDiff NNReal

section SlabCalculus

private lemma hasFDerivWithinAt_of_partials {a b : ℝ} {f ft fx : ℝ × ℝ → ℝ}
    {t x : ℝ}
    (hfx_cont : ContinuousWithinAt fx (Icc a b ×ˢ univ) (t, x))
    (hdt : HasDerivWithinAt (fun s ↦ f (s, x)) (ft (t, x)) (Icc a b) t)
    (hdx : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (fun z ↦ f (s, z)) (fx (s, y)) y) :
    HasFDerivWithinAt f
      (ft (t, x) • ContinuousLinearMap.fst ℝ ℝ ℝ + fx (t, x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc a b ×ˢ univ) (t, x) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  have hdt_o := Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 hdt) hc2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdt_o
  obtain ⟨δ₁, hδ₁, hdt_bd⟩ := hdt_o
  rw [Metric.continuousWithinAt_iff] at hfx_cont
  obtain ⟨δ₂, hδ₂, hfx_bd⟩ := hfx_cont (c / 2) hc2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, y⟩ hdist hp ↦ ?_⟩
  have hs : s ∈ Icc a b := hp.1
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdist_s : dist s t < min δ₁ δ₂ := hdist.1
  have hdist_y : dist y x < min δ₁ δ₂ := hdist.2
  have hterm2 : |f (s, x) - f (t, x) - ft (t, x) * (s - t)| ≤ (c / 2) * |s - t| := by
    have h := hdt_bd (hdist_s.trans_le (min_le_left _ _)) hs
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h
  have hterm1 : |f (s, y) - f (s, x) - fx (t, x) * (y - x)| ≤ (c / 2) * |y - x| := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hcont_z : ContinuousOn (fun z ↦ f (s, z)) (Icc x y) :=
        fun z _ ↦ (hdx s hs z).continuousAt.continuousWithinAt
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ f (s, z))
        (fun z ↦ fx (s, z)) hxy hcont_z (fun z _ ↦ hdx s hs z)
      have hsub : f (s, y) - f (s, x) = fx (s, z) * (y - x) := by
        have hne : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
        exact ((eq_div_iff hne).1 hslope).symm
      have hdz : dist (s, z) (t, x) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdist_s.trans_le (min_le_right _ _), ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]
        have hdy : y - x < δ₂ := by
          have := hdist_y.trans_le (min_le_right _ _)
          rwa [Real.dist_eq, abs_of_pos (sub_pos.2 hxy)] at this
        linarith [hz.2]
      have hfxz : |fx (s, z) - fx (t, x)| ≤ c / 2 := by
        simpa [Real.dist_eq] using (hfx_bd ⟨hs, mem_univ z⟩ hdz).le
      rw [hsub, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hfxz (abs_nonneg _)
    · simp
    · have hcont_z : ContinuousOn (fun z ↦ f (s, z)) (Icc y x) :=
        fun z _ ↦ (hdx s hs z).continuousAt.continuousWithinAt
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ f (s, z))
        (fun z ↦ fx (s, z)) hyx hcont_z (fun z _ ↦ hdx s hs z)
      have hsub : f (s, y) - f (s, x) = fx (s, z) * (y - x) := by
        have hne : x - y ≠ 0 := sub_ne_zero.2 hyx.ne'
        have h1 : f (s, x) - f (s, y) = fx (s, z) * (x - y) := ((eq_div_iff hne).1 hslope).symm
        linarith
      have hdz : dist (s, z) (t, x) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdist_s.trans_le (min_le_right _ _), ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hz.2)]
        have hdy : x - y < δ₂ := by
          have := hdist_y.trans_le (min_le_right _ _)
          rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hyx)] at this
        linarith [hz.1]
      have hfxz : |fx (s, z) - fx (t, x)| ≤ c / 2 := by
        simpa [Real.dist_eq] using (hfx_bd ⟨hs, mem_univ z⟩ hdz).le
      rw [hsub, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hfxz (abs_nonneg _)
  have hnorm_s : |s - t| ≤ ‖(s, y) - (t, x)‖ := by
    simp [Real.norm_eq_abs]
  have hnorm_y : |y - x| ≤ ‖(s, y) - (t, x)‖ := by
    simp [Real.norm_eq_abs]
  have hsplit : f (s, y) - f (t, x) - (ft (t, x) * (s - t) + fx (t, x) * (y - x)) =
      (f (s, y) - f (s, x) - fx (t, x) * (y - x)) +
      (f (s, x) - f (t, x) - ft (t, x) * (s - t)) := by ring
  have hmain : |f (s, y) - f (t, x) - (ft (t, x) * (s - t) + fx (t, x) * (y - x))| ≤
      c * ‖(s, y) - (t, x)‖ := by
    rw [hsplit]
    calc |(f (s, y) - f (s, x) - fx (t, x) * (y - x)) +
          (f (s, x) - f (t, x) - ft (t, x) * (s - t))|
        ≤ |f (s, y) - f (s, x) - fx (t, x) * (y - x)| +
          |f (s, x) - f (t, x) - ft (t, x) * (s - t)| := abs_add_le _ _
      _ ≤ (c / 2) * |y - x| + (c / 2) * |s - t| := add_le_add hterm1 hterm2
      _ ≤ (c / 2) * ‖(s, y) - (t, x)‖ + (c / 2) * ‖(s, y) - (t, x)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hnorm_y hc2.le)
            (mul_le_mul_of_nonneg_left hnorm_s hc2.le)
      _ = c * ‖(s, y) - (t, x)‖ := by ring
  simpa [Real.norm_eq_abs, _root_.add_apply, _root_.smul_apply, smul_eq_mul] using hmain

private lemma contDiffOn_succ_of_partials {a b : ℝ} (hab : a < b) {n : ℕ}
    {f ft fx : ℝ × ℝ → ℝ}
    (hdt : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s ↦ f (s, x)) (ft (t, x)) (Icc a b) t)
    (hdx : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (fun y ↦ f (t, y)) (fx (t, x)) x)
    (hft_cd : ContDiffOn ℝ n ft (Icc a b ×ˢ univ))
    (hfx_cd : ContDiffOn ℝ n fx (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  refine ⟨fun h ↦ by simp at h,
    fun p ↦ ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + fx p • ContinuousLinearMap.snd ℝ ℝ ℝ,
    (hft_cd.smul contDiffOn_const).add (hfx_cd.smul contDiffOn_const), fun ⟨t, x⟩ hp ↦ ?_⟩
  exact hasFDerivWithinAt_of_partials (hfx_cd.continuousOn (t, x) hp) (hdt t hp.1 x) hdx

private lemma hasDerivWithinAt_Icc_union {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {g₁ g₂ d₁ d₂ : ℝ → ℝ}
    (h₁ : ∀ t ∈ Icc a b, HasDerivWithinAt g₁ (d₁ t) (Icc a b) t)
    (h₂ : ∀ t ∈ Icc b c, HasDerivWithinAt g₂ (d₂ t) (Icc b c) t)
    (hg_eq : g₁ b = g₂ b) (hd_eq : d₁ b = d₂ b) :
    ∀ t ∈ Icc a c,
      HasDerivWithinAt (fun s ↦ if s ≤ b then g₁ s else g₂ s)
        (if t ≤ b then d₁ t else d₂ t) (Icc a c) t := by
  intro t ht
  let g := fun s ↦ if s ≤ b then g₁ s else g₂ s
  rcases lt_trichotomy t b with htb | htb | hbt
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t := by
      refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
    have hev : g =ᶠ[𝓝[Icc a c] t] g₁ := by
      filter_upwards [hmem] with s hs
      simp [g, hs.2]
    have hd1 : HasDerivWithinAt g₁ (d₁ t) (Icc a c) t :=
      (h₁ t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem
    simpa [htb.le] using hd1.congr_of_eventuallyEq hev (by simp [g, htb.le])
  · subst htb
    simp only [le_rfl, ite_true]
    rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    have hL : HasDerivWithinAt g (d₁ t) (Icc a t) t :=
      (h₁ t ⟨hab.le, le_rfl⟩).congr (fun s hs ↦ by simp [g, hs.2]) (by simp [g])
    have hR : HasDerivWithinAt g (d₁ t) (Icc t c) t := by
      rw [hd_eq]
      refine (h₂ t ⟨le_rfl, hbc.le⟩).congr (fun s hs ↦ ?_) (by simp [g, hg_eq])
      by_cases hst : s ≤ t
      · have hst_eq : s = t := le_antisymm hst hs.1
        simp [g, hst_eq, hg_eq]
      · simp [g, hst]
    exact hL.union hR
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t := by
      refine mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, hbt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.2⟩⟩
    have hev : g =ᶠ[𝓝[Icc a c] t] g₂ := by
      filter_upwards [mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, hbt, fun s hs ↦ hs.1⟩] with s hs
      simp [g, not_le.2 hs]
    have hd2 : HasDerivWithinAt g₂ (d₂ t) (Icc a c) t :=
      (h₂ t ⟨hbt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
    simpa [not_le.2 hbt] using hd2.congr_of_eventuallyEq hev (by simp [g, not_le.2 hbt])

private def SpatialContDiffUpTo (n k : ℕ) (a b : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x ↦ f (t, x))) ∧
  (∀ j ≤ k, ContDiffOn ℝ n (fun p ↦ iteratedDeriv j (fun y ↦ f (p.1, y)) p.2) (Icc a b ×ˢ univ))

private lemma SpatialContDiffUpTo.mono {n k m : ℕ} {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (h : SpatialContDiffUpTo n k a b f) (hm : m ≤ k) : SpatialContDiffUpTo n m a b f :=
  ⟨h.1, fun j hj ↦ h.2 j (hj.trans hm)⟩

private lemma SpatialContDiffUpTo.spatialDeriv {n k : ℕ} {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (h : SpatialContDiffUpTo n (k + 1) a b f) :
    SpatialContDiffUpTo n k a b (fun p ↦ deriv (fun y ↦ f (p.1, y)) p.2) := by
  refine ⟨fun t ht ↦ (contDiff_infty_iff_deriv.1 (h.1 t ht)).2, fun j hj ↦ ?_⟩
  refine (h.2 (j + 1) (Nat.succ_le_succ hj)).congr fun p _ ↦ ?_
  rw [iteratedDeriv_succ']

private lemma SpatialContDiffUpTo.add {n k : ℕ} {a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : SpatialContDiffUpTo n k a b f) (hg : SpatialContDiffUpTo n k a b g) :
    SpatialContDiffUpTo n k a b (fun p ↦ f p + g p) := by
  refine ⟨fun t ht ↦ (hf.1 t ht).add (hg.1 t ht), fun j hj ↦ ?_⟩
  refine ((hf.2 j hj).add (hg.2 j hj)).congr fun p hp ↦ ?_
  exact iteratedDeriv_fun_add ((hf.1 p.1 hp.1).of_le (by simp)).contDiffAt
    ((hg.1 p.1 hp.1).of_le (by simp)).contDiffAt

private lemma SpatialContDiffUpTo.sub {n k : ℕ} {a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : SpatialContDiffUpTo n k a b f) (hg : SpatialContDiffUpTo n k a b g) :
    SpatialContDiffUpTo n k a b (fun p ↦ f p - g p) := by
  refine ⟨fun t ht ↦ (hf.1 t ht).sub (hg.1 t ht), fun j hj ↦ ?_⟩
  refine ((hf.2 j hj).sub (hg.2 j hj)).congr fun p hp ↦ ?_
  exact iteratedDeriv_fun_sub ((hf.1 p.1 hp.1).of_le (by simp)).contDiffAt
    ((hg.1 p.1 hp.1).of_le (by simp)).contDiffAt

private lemma SpatialContDiffUpTo.const_mul {n k : ℕ} {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (c : ℝ) (hf : SpatialContDiffUpTo n k a b f) :
    SpatialContDiffUpTo n k a b (fun p ↦ c * f p) := by
  refine ⟨fun t ht ↦ contDiff_const.mul (hf.1 t ht), fun j hj ↦ ?_⟩
  refine ((contDiffOn_const (c := c)).mul (hf.2 j hj)).congr fun p hp ↦ ?_
  exact iteratedDeriv_const_mul c ((hf.1 p.1 hp.1).of_le (by simp)).contDiffAt

private lemma SpatialContDiffUpTo.mul {n k : ℕ} {a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : SpatialContDiffUpTo n k a b f) (hg : SpatialContDiffUpTo n k a b g) :
    SpatialContDiffUpTo n k a b (fun p ↦ f p * g p) := by
  induction k generalizing f g with
  | zero =>
    refine ⟨fun t ht ↦ (hf.1 t ht).mul (hg.1 t ht), fun j hj ↦ ?_⟩
    rw [Nat.le_zero.1 hj]
    refine ((hf.2 0 le_rfl).mul (hg.2 0 le_rfl)).congr fun p _ ↦ ?_
    simp [iteratedDeriv_zero]
  | succ k ih =>
    refine ⟨fun t ht ↦ (hf.1 t ht).mul (hg.1 t ht), fun j hj ↦ ?_⟩
    cases j with
    | zero =>
      refine ((hf.2 0 (Nat.zero_le _)).mul (hg.2 0 (Nat.zero_le _))).congr fun p _ ↦ ?_
      simp [iteratedDeriv_zero]
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      have h1 := ih hf.spatialDeriv (hg.mono (Nat.le_succ k))
      have h2 := ih (hf.mono (Nat.le_succ k)) hg.spatialDeriv
      refine ((h1.add h2).2 m hm).congr fun p hp ↦ ?_
      have hfd : ∀ y, DifferentiableAt ℝ (fun z ↦ f (p.1, z)) y :=
        fun y ↦ (hf.1 p.1 hp.1).differentiable (by simp) y
      have hgd : ∀ y, DifferentiableAt ℝ (fun z ↦ g (p.1, z)) y :=
        fun y ↦ (hg.1 p.1 hp.1).differentiable (by simp) y
      have hderiv : deriv (fun y ↦ f (p.1, y) * g (p.1, y)) =
          fun y ↦ deriv (fun z ↦ f (p.1, z)) y * g (p.1, y) +
            f (p.1, y) * deriv (fun z ↦ g (p.1, z)) y := by
        ext y; exact deriv_fun_mul (hfd y) (hgd y)
      rw [iteratedDeriv_succ', hderiv]

private lemma SpatialContDiffUpTo.rpow {n k : ℕ} {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : SpatialContDiffUpTo n k a b f) (hpos : ∀ p ∈ Icc a b ×ˢ univ, 0 < f p) (r : ℝ) :
    SpatialContDiffUpTo n k a b (fun p ↦ f p ^ r) := by
  have hslice : ∀ t ∈ Icc a b, ∀ q : ℝ, ContDiff ℝ ∞ (fun x ↦ f (t, x) ^ q) := fun t ht q ↦
    contDiffOn_univ.1 (contDiffOn_rpow_of_pos (contDiffOn_univ.2 (hf.1 t ht))
      (fun x _ ↦ hpos (t, x) ⟨ht, mem_univ x⟩) q)
  induction k generalizing r with
  | zero =>
    refine ⟨fun t ht ↦ hslice t ht r, fun j hj ↦ ?_⟩
    rw [Nat.le_zero.1 hj]
    refine (contDiffOn_rpow_of_pos (hf.2 0 le_rfl) hpos r).congr fun p _ ↦ ?_
    simp [iteratedDeriv_zero]
  | succ k ih =>
    refine ⟨fun t ht ↦ hslice t ht r, fun j hj ↦ ?_⟩
    cases j with
    | zero =>
      refine (contDiffOn_rpow_of_pos (hf.2 0 (Nat.zero_le _)) hpos r).congr fun p _ ↦ ?_
      simp [iteratedDeriv_zero]
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      have hprev := ih (hf.mono (Nat.le_succ k)) (r - 1)
      have hprod := (hprev.mul hf.spatialDeriv).const_mul r
      refine (hprod.2 m hm).congr fun p hp ↦ ?_
      have hderiv : deriv (fun y ↦ f (p.1, y) ^ r) =
          fun y ↦ r * (f (p.1, y) ^ (r - 1) * deriv (fun z ↦ f (p.1, z)) y) := by
        ext y
        have hfy := (hf.1 p.1 hp.1).differentiable (by simp) y
        have hdy := (Real.hasDerivAt_rpow_const (p := r)
          (Or.inl (hpos (p.1, y) ⟨hp.1, mem_univ y⟩).ne')).comp y hfy.hasDerivAt
        rw [show (fun y ↦ f (p.1, y) ^ r) = (fun z : ℝ ↦ z ^ r) ∘ (fun y ↦ f (p.1, y)) from rfl,
          hdy.deriv]
        ring
      rw [iteratedDeriv_succ', hderiv]

private def expandedMomentumRhs (γ α : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  γ * v p ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2 +
    (γ * v p ^ (-γ - 1) -
      (γ * (α + 1)) * (v p ^ (-α - 2) * deriv (fun y ↦ u (p.1, y)) p.2)) *
      deriv (fun y ↦ v (p.1, y)) p.2

private lemma expandedMomentumRhs_eq_divergence {γ α : ℝ} {v u : ℝ × ℝ → ℝ}
    {t x : ℝ} (hv_cd : ContDiff ℝ ∞ (fun y ↦ v (t, y))) (hu_cd : ContDiff ℝ ∞ (fun y ↦ u (t, y)))
    (hv_pos : ∀ y, 0 < v (t, y)) :
    expandedMomentumRhs γ α v u (t, x) =
      deriv (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) x -
      deriv (fun y ↦ polytropicPressure γ (v (t, y))) x := by
  have hv_diff : DifferentiableAt ℝ (fun y ↦ v (t, y)) x := hv_cd.differentiable (by simp) x
  have hdu_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u (t, z)) y) x :=
    ((contDiff_infty_iff_deriv.1 hu_cd).2).differentiable (by simp) x
  have hdp : HasDerivAt (fun y ↦ polytropicPressure γ (v (t, y)))
      (-γ * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x) x :=
    show HasDerivAt (polytropicPressure γ ∘ fun y ↦ v (t, y)) _ x from
      (hasDerivAt_polytropicPressure γ (hv_pos x)).comp x hv_diff.hasDerivAt
  have hcoeff_d : HasDerivAt (fun y ↦ γ * v (t, y) ^ (-α - 1))
      (γ * ((-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x)) x :=
    ((show HasDerivAt ((fun z : ℝ ↦ z ^ (-α - 1)) ∘ fun y ↦ v (t, y)) _ x from
      (Real.hasDerivAt_rpow_const (Or.inl (hv_pos x).ne')).comp x hv_diff.hasDerivAt)).const_mul γ
  have hfun : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
      deriv (fun z ↦ u (t, z)) y) =
      fun y ↦ (γ * v (t, y) ^ (-α - 1)) * deriv (fun z ↦ u (t, z)) y := by
    ext y; rw [polytropicViscosity_div_self γ α (hv_pos y)]
  have hvisc_d : HasDerivAt (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
      deriv (fun z ↦ u (t, z)) y)
      ((γ * ((-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x)) *
        deriv (fun z ↦ u (t, z)) x +
        (γ * v (t, x) ^ (-α - 1)) * deriv (fun y ↦ deriv (fun z ↦ u (t, z)) y) x) x := by
    rw [hfun]; exact hcoeff_d.mul hdu_diff.hasDerivAt
  rw [hvisc_d.deriv, hdp.deriv]
  have h2 : iteratedDeriv 2 (fun y ↦ u (t, y)) x =
      deriv (fun y ↦ deriv (fun z ↦ u (t, z)) y) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hexp : (-α - 1 - 1 : ℝ) = -α - 2 := by ring
  rw [expandedMomentumRhs, h2, hexp]
  ring

private lemma allSpatialContDiff_infty_of_pde {γ α a b : ℝ} (hab : a < b) {v u : ℝ × ℝ → ℝ}
    (hv_pos : ∀ p ∈ Icc a b ×ˢ univ, 0 < v p)
    (hv0 : ∀ k, SpatialContDiffUpTo 0 k a b v)
    (hu0 : ∀ k, SpatialContDiffUpTo 0 k a b u)
    (hdt_v : ∀ k, ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ v (s, y)) x)
        (iteratedDeriv (k + 1) (fun y ↦ u (t, y)) x) (Icc a b) t)
    (hdt_u : ∀ k, ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ u (s, y)) x)
        (iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v u (t, y)) x) (Icc a b) t) :
    ContDiffOn ℝ ∞ v (Icc a b ×ˢ univ) ∧ ContDiffOn ℝ ∞ u (Icc a b ×ˢ univ) := by
  have hall : ∀ n : ℕ, (∀ k, SpatialContDiffUpTo n k a b v) ∧
      (∀ k, SpatialContDiffUpTo n k a b u) := by
    intro n
    induction n with
    | zero => exact ⟨hv0, hu0⟩
    | succ n ih =>
      obtain ⟨ihv, ihu⟩ := ih
      have hrhs : ∀ k, SpatialContDiffUpTo n k a b (expandedMomentumRhs γ α v u) := fun k ↦ by
        have hv_k1 := ihv (k + 1)
        have hu_k2 := ihu (k + 2)
        have h1 : SpatialContDiffUpTo n k a b
            (fun p ↦ γ * v p ^ (-α - 1) * iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2) := by
          have hu2 : SpatialContDiffUpTo n k a b
              (fun p ↦ iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2) := by
            have hd2 := hu_k2.spatialDeriv.spatialDeriv
            have heq : ∀ t, (fun y ↦ iteratedDeriv 2 (fun z ↦ u (t, z)) y) =
                fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u (t, w)) z) y := fun t ↦ by
              ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
            refine ⟨fun t ht ↦ by rw [heq t]; exact hd2.1 t ht, fun j hj ↦ ?_⟩
            exact (hd2.2 j hj).congr fun p _ ↦ by rw [heq p.1]
          exact (((ihv k).rpow hv_pos (-α - 1)).const_mul γ).mul hu2
        have h2 : SpatialContDiffUpTo n k a b
            (fun p ↦ (γ * v p ^ (-γ - 1) -
              (γ * (α + 1)) * (v p ^ (-α - 2) * deriv (fun y ↦ u (p.1, y)) p.2)) *
              deriv (fun y ↦ v (p.1, y)) p.2) :=
          ((((ihv k).rpow hv_pos (-γ - 1)).const_mul γ).sub
            ((((ihv k).rpow hv_pos (-α - 2)).mul (ihu (k + 1)).spatialDeriv).const_mul
              (γ * (α + 1)))).mul hv_k1.spatialDeriv
        exact h1.add h2
      refine ⟨fun k ↦ ⟨(ihv k).1, fun j _ ↦ ?_⟩, fun k ↦ ⟨(ihu k).1, fun j _ ↦ ?_⟩⟩
      · exact contDiffOn_succ_of_partials hab (hdt_v j)
          (fun t ht x ↦ by
            have h := (((ihv j).1 t ht).differentiable_iteratedDeriv j
              (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j)) x).hasDerivAt
            rwa [← iteratedDeriv_succ] at h)
          ((ihu (j + 1)).2 (j + 1) le_rfl) ((ihv (j + 1)).2 (j + 1) le_rfl)
      · exact contDiffOn_succ_of_partials hab (hdt_u j)
          (fun t ht x ↦ by
            have h := (((ihu j).1 t ht).differentiable_iteratedDeriv j
              (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j)) x).hasDerivAt
            rwa [← iteratedDeriv_succ] at h)
          ((hrhs j).2 j le_rfl) ((ihu (j + 1)).2 (j + 1) le_rfl)
  refine ⟨contDiffOn_infty.2 fun n ↦ ?_, contDiffOn_infty.2 fun n ↦ ?_⟩
  · simpa [iteratedDeriv_zero] using (hall n).1 0 |>.2 0 le_rfl
  · simpa [iteratedDeriv_zero] using (hall n).2 0 |>.2 0 le_rfl

private lemma hasDerivWithinAt_deriv_snd_of_contDiffOn {a b : ℝ} (hab : a < b)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w (Icc a b ×ˢ univ)) :
    ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s ↦ deriv (fun y ↦ w (s, y)) x)
        (deriv (fun y ↦ derivWithin (fun s ↦ w (s, y)) (Icc a b) t) x) (Icc a b) t := by
  have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  let wt : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ w (Icc a b ×ˢ univ) p (1, 0)
  let wx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ w (Icc a b ×ˢ univ) p (0, 1)
  have hwt_cd : ContDiffOn ℝ ∞ wt (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hw.fderivWithin hu (by simp))
  have hwx_cd : ContDiffOn ℝ ∞ wx (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hw.fderivWithin hu (by simp))
  have hwt_eq : ∀ t ∈ Icc a b, ∀ x, wt (t, x) = derivWithin (fun s ↦ w (s, x)) (Icc a b) t := by
    intro t ht x
    have hfd := (hw.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
    have hsl : HasDerivWithinAt (fun s ↦ (s, x)) (1, 0) (Icc a b) t :=
      (hasDerivWithinAt_id t (Icc a b)).prodMk (hasDerivWithinAt_const t (Icc a b) x)
    have hcomp : HasDerivWithinAt (fun s ↦ w (s, x)) (wt (t, x)) (Icc a b) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt t hfd hsl (fun s hs ↦ ⟨hs, mem_univ x⟩)
    exact (hcomp.derivWithin (uniqueDiffOn_Icc hab t ht)).symm
  have hwx_eq : ∀ t ∈ Icc a b, ∀ x, wx (t, x) = deriv (fun y ↦ w (t, y)) x := by
    intro t ht x
    have hfd := (hw.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
    have hsl : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have hcomp : HasDerivAt (fun y ↦ w (t, y)) (wx (t, x)) x :=
      HasFDerivWithinAt.comp_hasDerivAt x hfd hsl (Eventually.of_forall fun y ↦ ⟨ht, mem_univ y⟩)
    exact hcomp.deriv.symm
  let wtx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ wt (Icc a b ×ˢ univ) p (0, 1)
  have hwtx_cd : ContDiffOn ℝ ∞ wtx (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hwt_cd.fderivWithin hu (by simp))
  have hwtx_eq : ∀ t ∈ Icc a b, ∀ x,
      wtx (t, x) = deriv (fun y ↦ derivWithin (fun s ↦ w (s, y)) (Icc a b) t) x := by
    intro t ht x
    have hfd := (hwt_cd.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
    have hsl : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have hcomp : HasDerivAt (fun y ↦ wt (t, y)) (wtx (t, x)) x :=
      HasFDerivWithinAt.comp_hasDerivAt x hfd hsl (Eventually.of_forall fun y ↦ ⟨ht, mem_univ y⟩)
    have hfun : (fun y ↦ wt (t, y)) = fun y ↦ derivWithin (fun s ↦ w (s, y)) (Icc a b) t :=
      funext (hwt_eq t ht)
    rw [← hfun]; exact hcomp.deriv.symm
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hsymm : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r ↦ wx (r, x)) (wtx (s, x)) s := by
    intro s hs x
    have hmem : Icc a b ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, x) :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨hs, mem_univ x⟩)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hcd : ContDiffAt ℝ ∞ w (s, x) := hw.contDiffAt hmem
    have hfd2 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (s, x)) (s, x) :=
      ((hcd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have hev_wx : (fun r ↦ wx (r, x)) =ᶠ[𝓝 s] fun r ↦ fderiv ℝ w (r, x) (0, 1) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hrmem : Icc a b ×ˢ (univ : Set ℝ) ∈ 𝓝 (r, x) :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨hr, mem_univ x⟩)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)
      simp only [wx, fderivWithin_eq_fderiv (hu.uniqueDiffWithinAt ⟨Ioo_subset_Icc_self hr,
        mem_univ x⟩) ((hw.contDiffAt hrmem).differentiableAt (by simp))]
    have hev_wt : (fun y ↦ wt (s, y)) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ w (s, y) (1, 0) := by
      refine Eventually.of_forall fun y ↦ ?_
      have hymem : Icc a b ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, y) :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨hs, mem_univ y⟩)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)
      simp only [wt, fderivWithin_eq_fderiv (hu.uniqueDiffWithinAt ⟨Ioo_subset_Icc_self hs,
        mem_univ y⟩) ((hw.contDiffAt hymem).differentiableAt (by simp))]
    have hsl_s : HasDerivAt (fun r ↦ (r, x)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hsl_x : HasDerivAt (fun y ↦ (s, y)) (0, 1) x :=
      (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
    have hdt_wx := (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (s, x)
      hfd2).comp_hasDerivAt s hsl_s).congr_of_eventuallyEq hev_wx
    have hdy_wt := (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (s, x)
      hfd2).comp_hasDerivAt x hsl_x).congr_of_eventuallyEq hev_wt
    have hwtx_val : wtx (s, x) = fderiv ℝ (fderiv ℝ w) (s, x) (0, 1) (1, 0) := by
      rw [hwtx_eq s (Ioo_subset_Icc_self hs) x]
      have hfun : (fun y ↦ derivWithin (fun r ↦ w (r, y)) (Icc a b) s) = fun y ↦ wt (s, y) :=
        funext fun y ↦ (hwt_eq s (Ioo_subset_Icc_self hs) y).symm
      rw [hfun]; exact hdy_wt.deriv
    rw [hwtx_val, (hcd.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)]
    exact hdt_wx
  intro t ht x
  have hcont_wtx : ContinuousOn (fun s ↦ wtx (s, x)) (Icc a b) :=
    hwtx_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs ↦ ⟨hs, mem_univ x⟩)
  have hcont_wx : ContinuousOn (fun s ↦ wx (s, x)) (Icc a b) :=
    hwx_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs ↦ ⟨hs, mem_univ x⟩)
  let ext_wtx : ℝ → ℝ := fun r ↦ wtx ((projIcc a b hab.le r : ℝ), x)
  have hext_cont : Continuous ext_wtx :=
    hcont_wtx.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab.le)))
      (fun r ↦ (projIcc a b hab.le r).2)
  have hftc : ∀ s ∈ Icc a b, wx (s, x) = wx (a, x) + ∫ r in a..s, ext_wtx r := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hcont_wx.mono hsub) (fun r hr ↦ hsymm r ⟨hr.1, hr.2.trans_le hs.2⟩ x)
      ((hcont_wtx.mono hsub).intervalIntegrable_of_Icc hs.1)
    have heq_int : ∫ r in a..s, ext_wtx r = ∫ r in a..s, wtx (r, x) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs.1] at hr
      simp [ext_wtx, projIcc_of_mem hab.le (hsub hr)]
    linarith
  have hd_int : HasDerivAt (fun s ↦ wx (a, x) + ∫ r in a..s, ext_wtx r) (ext_wtx t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hext_cont.intervalIntegrable a t)
      (hext_cont.stronglyMeasurableAtFilter _ _) hext_cont.continuousAt).const_add (wx (a, x))
  have hext_t : ext_wtx t = wtx (t, x) := by simp [ext_wtx, projIcc_of_mem hab.le ht]
  rw [← hwtx_eq t ht x, ← hext_t]
  refine hd_int.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
  · rw [← hwx_eq s hs x, hftc s hs]
  · rw [← hwx_eq t ht x, hftc t ht]

/-- Spatial slices of a `C^∞` function on a closed slab `[a, b] × ℝ` are globally `C^∞`. -/
theorem contDiff_snd_slice_slab {a b : ℝ} {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Icc a b ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun y ↦ w (t, y)) :=
  hw.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩

/-- Every iterated spatial derivative of a `C^∞` function on a closed slab `[a, b] × ℝ` is again
jointly `C^∞` on `[a, b] × ℝ`. -/
theorem contDiffOn_iteratedDeriv_snd_of_contDiffOn {a b : ℝ} (hab : a < b)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w (Icc a b ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p ↦ iteratedDeriv k (fun y ↦ w (p.1, y)) p.2) (Icc a b ×ˢ univ) := by
  induction k generalizing w with
  | zero => simpa only [iteratedDeriv_zero] using hw
  | succ k ih =>
    have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
      (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    let wx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ w (p.1, y)) p.2
    have hwx_cd : ContDiffOn ℝ ∞ wx (Icc a b ×ˢ univ) := by
      have hfd_cd : ContDiffOn ℝ ∞ (fun p ↦ fderivWithin ℝ w (Icc a b ×ˢ univ) p (0, 1))
          (Icc a b ×ˢ univ) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
          (hw.fderivWithin hu (by simp))
      refine hfd_cd.congr fun p hp ↦ ?_
      have hfd := (hw.differentiableOn (by simp) p hp).hasFDerivWithinAt
      have hsl : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hcomp : HasDerivAt (fun y ↦ w (p.1, y))
          (fderivWithin ℝ w (Icc a b ×ˢ univ) p (0, 1)) p.2 :=
        HasFDerivWithinAt.comp_hasDerivAt p.2 hfd hsl
          (Eventually.of_forall fun y ↦ ⟨hp.1, mem_univ y⟩)
      exact hcomp.deriv
    simpa only [wx, ← iteratedDeriv_succ'] using ih hwx_cd

/-- Time derivative of iterated spatial derivatives on a closed slab `[a, b] × ℝ`: for `w ∈ C^∞`,
`∂_t (∂_x^k w) = ∂_x^k (∂_t w)` everywhere on `[a, b] × ℝ`. -/
theorem hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn {a b : ℝ} (hab : a < b)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w (Icc a b ×ˢ univ)) (k : ℕ) :
    ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ w (s, y)) x)
        (iteratedDeriv k (fun y ↦ derivWithin (fun s ↦ w (s, y)) (Icc a b) t) x) (Icc a b) t := by
  induction k generalizing w with
  | zero =>
    intro t ht x
    simp only [iteratedDeriv_zero]
    have hfd := (hw.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
    have hsl : HasDerivWithinAt (fun s ↦ (s, x)) (1, 0) (Icc a b) t :=
      (hasDerivWithinAt_id t (Icc a b)).prodMk (hasDerivWithinAt_const t (Icc a b) x)
    have hcomp : HasDerivWithinAt (fun s ↦ w (s, x))
        (fderivWithin ℝ w (Icc a b ×ˢ univ) (t, x) (1, 0)) (Icc a b) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt t hfd hsl (fun s hs ↦ ⟨hs, mem_univ x⟩)
    rwa [hcomp.derivWithin (uniqueDiffOn_Icc hab t ht)]
  | succ k ih =>
    let wx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ w (p.1, y)) p.2
    have hwx_cd : ContDiffOn ℝ ∞ wx (Icc a b ×ˢ univ) := by
      simpa only [wx, iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn hab hw 1
    intro t ht x
    have hstep := ih hwx_cd t ht x
    have hdt_wx : ∀ y, derivWithin (fun s ↦ wx (s, y)) (Icc a b) t =
        deriv (fun z ↦ derivWithin (fun s ↦ w (s, z)) (Icc a b) t) y := fun y ↦
      (hasDerivWithinAt_deriv_snd_of_contDiffOn hab hw t ht y).derivWithin
        (uniqueDiffOn_Icc hab t ht)
    have hrhs_eq : (fun y ↦ derivWithin (fun s ↦ wx (s, y)) (Icc a b) t) =
        deriv (fun z ↦ derivWithin (fun s ↦ w (s, z)) (Icc a b) t) := funext hdt_wx
    rw [hrhs_eq, ← iteratedDeriv_succ'] at hstep
    simpa only [wx, ← iteratedDeriv_succ'] using hstep

end SlabCalculus

section SmoothSlabDefinition

/-- Classical smooth bounded positive solution of the unit-viscosity 1D Lagrangian compressible
Navier–Stokes system on a closed time slab `[a, b] × ℝ`. -/
@[expose] def IsSmoothSlabSolution (γ α a b : ℝ) (v u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v (Icc a b ×ˢ univ) ∧
  ContDiffOn ℝ ∞ u (Icc a b ×ˢ univ) ∧
  (∃ c > 0, ∃ C > 0, ∀ t ∈ Icc a b, ∀ x, c ≤ v (t, x) ∧ v (t, x) ≤ C) ∧
  (∀ k : ℕ, ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ x,
    |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M ∧
    |iteratedDeriv k (fun y ↦ u (t, y)) x| ≤ M) ∧
  (∀ t ∈ Icc a b, ∀ x,
    derivWithin (fun s ↦ v (s, x)) (Icc a b) t = deriv (fun y ↦ u (t, y)) x) ∧
  (∀ t ∈ Icc a b, ∀ x,
    derivWithin (fun s ↦ u (s, x)) (Icc a b) t +
      deriv (fun y ↦ polytropicPressure γ (v (t, y))) x =
    deriv (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
      deriv (fun z ↦ u (t, z)) y) x)

/-- Restriction of a smooth slab solution from `[a, b]` to any sub-slab `[c, d] ⊆ [a, b]`
with `c < d`. -/
theorem isSmoothSlabSolution_mono {γ α a b c d : ℝ} (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) {v u : ℝ × ℝ → ℝ}
    (hsol : IsSmoothSlabSolution γ α a b v u) :
    IsSmoothSlabSolution γ α c d v u := by
  rcases hsol with ⟨hv_cd, hu_cd, ⟨cl, hcl, Ch, hCh, hv_bd⟩, hM, hmass, hmom⟩
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hpsub : Icc c d ×ˢ (univ : Set ℝ) ⊆ Icc a b ×ˢ univ := prod_mono hsub Subset.rfl
  have hd_eq : ∀ {w : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ w (Icc a b ×ˢ univ) →
      ∀ t ∈ Icc c d, ∀ x,
        derivWithin (fun s ↦ w (s, x)) (Icc c d) t =
          derivWithin (fun s ↦ w (s, x)) (Icc a b) t := by
    intro w hw t ht x
    have hfd := (hw.differentiableOn (by simp) (t, x) ⟨hsub ht, mem_univ x⟩).hasFDerivWithinAt
    have hsl : HasDerivWithinAt (fun s ↦ (s, x)) (1, 0) (Icc a b) t :=
      (hasDerivWithinAt_id t (Icc a b)).prodMk (hasDerivWithinAt_const t (Icc a b) x)
    have hcomp : HasDerivWithinAt (fun s ↦ w (s, x))
        (fderivWithin ℝ w (Icc a b ×ˢ univ) (t, x) (1, 0)) (Icc a b) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt t hfd hsl (fun s hs ↦ ⟨hs, mem_univ x⟩)
    rw [(hcomp.mono hsub).derivWithin (uniqueDiffOn_Icc hcd t ht),
      hcomp.derivWithin (uniqueDiffOn_Icc (hac.trans_lt (hcd.trans_le hdb)) t (hsub ht))]
  refine ⟨hv_cd.mono hpsub, hu_cd.mono hpsub,
    ⟨cl, hcl, Ch, hCh, fun t ht x ↦ hv_bd t (hsub ht) x⟩,
    fun k ↦ let ⟨M, hM0, hMk⟩ := hM k; ⟨M, hM0, fun t ht x ↦ hMk t (hsub ht) x⟩,
    fun t ht x ↦ by rw [hd_eq hv_cd t ht x]; exact hmass t (hsub ht) x,
    fun t ht x ↦ by rw [hd_eq hu_cd t ht x]; exact hmom t (hsub ht) x⟩

/-- Smooth gluing of two compatible slab solutions on `[a, b]` and `[b, c]` (`a < b < c`). -/
theorem glue_smooth_slab_solutions {γ α a b c : ℝ} (hab : a < b) (hbc : b < c)
    {v₁ u₁ v₂ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsSmoothSlabSolution γ α a b v₁ u₁)
    (h₂ : IsSmoothSlabSolution γ α b c v₂ u₂)
    (hv_match : ∀ x, v₁ (b, x) = v₂ (b, x))
    (hu_match : ∀ x, u₁ (b, x) = u₂ (b, x)) :
    IsSmoothSlabSolution γ α a c
      (fun p ↦ if p.1 ≤ b then v₁ p else v₂ p)
      (fun p ↦ if p.1 ≤ b then u₁ p else u₂ p) := by
  let v : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ b then v₁ p else v₂ p
  let u : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ b then u₁ p else u₂ p
  rcases h₁ with ⟨hv₁_cd, hu₁_cd, ⟨c₁, hc₁, C₁, hC₁, hv₁_bd⟩, hM₁, hmass₁, hmom₁⟩
  rcases h₂ with ⟨hv₂_cd, hu₂_cd, ⟨c₂, hc₂, C₂, hC₂, hv₂_bd⟩, hM₂, hmass₂, hmom₂⟩
  have hv_slice_le : ∀ t ≤ b, (fun y ↦ v (t, y)) = fun y ↦ v₁ (t, y) :=
    fun t ht ↦ funext fun y ↦ by simp [v, ht]
  have hv_slice_gt : ∀ t, b < t → (fun y ↦ v (t, y)) = fun y ↦ v₂ (t, y) :=
    fun t ht ↦ funext fun y ↦ by simp [v, not_le.2 ht]
  have hu_slice_le : ∀ t ≤ b, (fun y ↦ u (t, y)) = fun y ↦ u₁ (t, y) :=
    fun t ht ↦ funext fun y ↦ by simp [u, ht]
  have hu_slice_gt : ∀ t, b < t → (fun y ↦ u (t, y)) = fun y ↦ u₂ (t, y) :=
    fun t ht ↦ funext fun y ↦ by simp [u, not_le.2 ht]
  have hv_k_eq : ∀ k t x, iteratedDeriv k (fun y ↦ v (t, y)) x =
      if t ≤ b then iteratedDeriv k (fun y ↦ v₁ (t, y)) x
      else iteratedDeriv k (fun y ↦ v₂ (t, y)) x := fun k t x ↦ by
    by_cases ht : t ≤ b
    · simp [ht, hv_slice_le t ht]
    · simp [ht, hv_slice_gt t (lt_of_not_ge ht)]
  have hu_k_eq : ∀ k t x, iteratedDeriv k (fun y ↦ u (t, y)) x =
      if t ≤ b then iteratedDeriv k (fun y ↦ u₁ (t, y)) x
      else iteratedDeriv k (fun y ↦ u₂ (t, y)) x := fun k t x ↦ by
    by_cases ht : t ≤ b
    · simp [ht, hu_slice_le t ht]
    · simp [ht, hu_slice_gt t (lt_of_not_ge ht)]
  have hv_k_match : ∀ k x, iteratedDeriv k (fun y ↦ v₁ (b, y)) x =
      iteratedDeriv k (fun y ↦ v₂ (b, y)) x := fun k x ↦ by
    rw [show (fun y ↦ v₁ (b, y)) = fun y ↦ v₂ (b, y) from funext hv_match]
  have hu_k_match : ∀ k x, iteratedDeriv k (fun y ↦ u₁ (b, y)) x =
      iteratedDeriv k (fun y ↦ u₂ (b, y)) x := fun k x ↦ by
    rw [show (fun y ↦ u₁ (b, y)) = fun y ↦ u₂ (b, y) from funext hu_match]
  have hcont_iter : ∀ {w : ℝ × ℝ → ℝ} {s₀ s₁ : ℝ}, s₀ < s₁ →
      ContDiffOn ℝ ∞ w (Icc s₀ s₁ ×ˢ univ) →
      ∀ k, ContinuousOn (fun p ↦ iteratedDeriv k (fun y ↦ w (p.1, y)) p.2) (Icc s₀ s₁ ×ˢ univ) := by
    intro w s₀ s₁ hs hw k
    induction k generalizing w with
    | zero => simpa [iteratedDeriv_zero] using hw.continuousOn
    | succ k ih =>
      have hu : UniqueDiffOn ℝ (Icc s₀ s₁ ×ˢ (univ : Set ℝ)) :=
        (uniqueDiffOn_Icc hs).prod uniqueDiffOn_univ
      let wx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ w (p.1, y)) p.2
      have hwx_cd : ContDiffOn ℝ ∞ wx (Icc s₀ s₁ ×ˢ univ) := by
        have hfd_cd : ContDiffOn ℝ ∞ (fun p ↦ fderivWithin ℝ w (Icc s₀ s₁ ×ˢ univ) p (0, 1))
            (Icc s₀ s₁ ×ˢ univ) :=
          (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
            (hw.fderivWithin hu (by simp))
        refine hfd_cd.congr fun p hp ↦ ?_
        have hfd := (hw.differentiableOn (by simp) p hp).hasFDerivWithinAt
        have hsl : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        have hcomp : HasDerivAt (fun y ↦ w (p.1, y))
            (fderivWithin ℝ w (Icc s₀ s₁ ×ˢ univ) p (0, 1)) p.2 :=
          HasFDerivWithinAt.comp_hasDerivAt p.2 hfd hsl
            (Eventually.of_forall fun y ↦ ⟨hp.1, mem_univ y⟩)
        exact hcomp.deriv
      simpa only [wx, ← iteratedDeriv_succ'] using ih hwx_cd
  have hglue_cont : ∀ {g₁ g₂ : ℝ × ℝ → ℝ},
      ContinuousOn g₁ (Icc a b ×ˢ univ) → ContinuousOn g₂ (Icc b c ×ˢ univ) →
      (∀ x, g₁ (b, x) = g₂ (b, x)) →
      ContinuousOn (fun p ↦ if p.1 ≤ b then g₁ p else g₂ p) (Icc a c ×ˢ univ) := by
    intro g₁ g₂ hg₁ hg₂ hm
    have hunion : Icc a c ×ˢ (univ : Set ℝ) = (Icc a b ×ˢ univ) ∪ (Icc b c ×ˢ univ) := by
      rw [← union_prod, Icc_union_Icc_eq_Icc hab.le hbc.le]
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    · exact hg₁.congr fun p hp ↦ by simp [hp.1.2]
    · refine hg₂.congr fun p hp ↦ ?_
      by_cases hpb : p.1 ≤ b
      · have heq : p.1 = b := le_antisymm hpb hp.1.1
        have hp_eq : p = (b, p.2) := Prod.ext heq rfl
        simp only [hpb, ite_true]
        rw [hp_eq, hm p.2]
      · simp [hpb]
  have hv_cd_slice : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (fun x ↦ v (t, x)) := fun t ht ↦ by
    by_cases htb : t ≤ b
    · rw [hv_slice_le t htb]
      exact hv₁_cd.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ ↦ ⟨⟨ht.1, htb⟩, mem_univ _⟩
    · rw [hv_slice_gt t (lt_of_not_ge htb)]
      exact hv₂_cd.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ ↦ ⟨⟨(lt_of_not_ge htb).le, ht.2⟩, mem_univ _⟩
  have hu_cd_slice : ∀ t ∈ Icc a c, ContDiff ℝ ∞ (fun x ↦ u (t, x)) := fun t ht ↦ by
    by_cases htb : t ≤ b
    · rw [hu_slice_le t htb]
      exact hu₁_cd.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ ↦ ⟨⟨ht.1, htb⟩, mem_univ _⟩
    · rw [hu_slice_gt t (lt_of_not_ge htb)]
      exact hu₂_cd.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ ↦ ⟨⟨(lt_of_not_ge htb).le, ht.2⟩, mem_univ _⟩
  have hv_bd_ac : ∀ t ∈ Icc a c, ∀ x, min c₁ c₂ ≤ v (t, x) ∧ v (t, x) ≤ max C₁ C₂ := fun t ht x ↦ by
    by_cases htb : t ≤ b
    · have h := hv₁_bd t ⟨ht.1, htb⟩ x
      simp only [v, htb, ite_true]
      exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
    · have h := hv₂_bd t ⟨(lt_of_not_ge htb).le, ht.2⟩ x
      simp only [v, htb, ite_false]
      exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  have hv_pos : ∀ p ∈ Icc a c ×ˢ univ, 0 < v p := fun p hp ↦
    (lt_min hc₁ hc₂).trans_le (hv_bd_ac p.1 hp.1 p.2).1
  have hv0 : ∀ k, SpatialContDiffUpTo 0 k a c v := fun k ↦
    ⟨hv_cd_slice, fun j _ ↦ contDiffOn_zero.2 <|
      (hglue_cont (hcont_iter hab hv₁_cd j) (hcont_iter hbc hv₂_cd j) (hv_k_match j)).congr
        fun p _ ↦ hv_k_eq j p.1 p.2⟩
  have hu0 : ∀ k, SpatialContDiffUpTo 0 k a c u := fun k ↦
    ⟨hu_cd_slice, fun j _ ↦ contDiffOn_zero.2 <|
      (hglue_cont (hcont_iter hab hu₁_cd j) (hcont_iter hbc hu₂_cd j) (hu_k_match j)).congr
        fun p _ ↦ hu_k_eq j p.1 p.2⟩
  have hrhs₁_eq : ∀ t ∈ Icc a b,
      (fun y ↦ derivWithin (fun s ↦ u₁ (s, y)) (Icc a b) t) =
        fun y ↦ expandedMomentumRhs γ α v₁ u₁ (t, y) := fun t ht ↦ funext fun y ↦ by
    have h := expandedMomentumRhs_eq_divergence (γ := γ) (α := α)
      (hv₁_cd.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩)
      (hu₁_cd.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩)
      (fun z ↦ hc₁.trans_le (hv₁_bd t ht z).1) (x := y)
    linarith [hmom₁ t ht y]
  have hrhs₂_eq : ∀ t ∈ Icc b c,
      (fun y ↦ derivWithin (fun s ↦ u₂ (s, y)) (Icc b c) t) =
        fun y ↦ expandedMomentumRhs γ α v₂ u₂ (t, y) := fun t ht ↦ funext fun y ↦ by
    have h := expandedMomentumRhs_eq_divergence (γ := γ) (α := α)
      (hv₂_cd.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩)
      (hu₂_cd.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩)
      (fun z ↦ hc₂.trans_le (hv₂_bd t ht z).1) (x := y)
    linarith [hmom₂ t ht y]
  have hrhs_match : ∀ k x,
      iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v₁ u₁ (b, y)) x =
      iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v₂ u₂ (b, y)) x := fun k x ↦ by
    have hfun : (fun y ↦ expandedMomentumRhs γ α v₁ u₁ (b, y)) =
        fun y ↦ expandedMomentumRhs γ α v₂ u₂ (b, y) := by
      ext y
      simp only [expandedMomentumRhs, hv_match y,
        show (fun z ↦ v₁ (b, z)) = fun z ↦ v₂ (b, z) from funext hv_match,
        show (fun z ↦ u₁ (b, z)) = fun z ↦ u₂ (b, z) from funext hu_match]
    rw [hfun]
  have hdt_v : ∀ k, ∀ t ∈ Icc a c, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ v (s, y)) x)
        (iteratedDeriv (k + 1) (fun y ↦ u (t, y)) x) (Icc a c) t := by
    intro k t ht x
    have h1 : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r ↦ iteratedDeriv k (fun y ↦ v₁ (r, y)) x)
        (iteratedDeriv (k + 1) (fun y ↦ u₁ (s, y)) x) (Icc a b) s := fun s hs ↦ by
      have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hab hv₁_cd k s hs x
      have hf : (fun y ↦ derivWithin (fun r ↦ v₁ (r, y)) (Icc a b) s) =
          deriv (fun y ↦ u₁ (s, y)) := funext (hmass₁ s hs)
      rwa [hf, ← iteratedDeriv_succ'] at hd
    have h2 : ∀ s ∈ Icc b c, HasDerivWithinAt (fun r ↦ iteratedDeriv k (fun y ↦ v₂ (r, y)) x)
        (iteratedDeriv (k + 1) (fun y ↦ u₂ (s, y)) x) (Icc b c) s := fun s hs ↦ by
      have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hbc hv₂_cd k s hs x
      have hf : (fun y ↦ derivWithin (fun r ↦ v₂ (r, y)) (Icc b c) s) =
          deriv (fun y ↦ u₂ (s, y)) := funext (hmass₂ s hs)
      rwa [hf, ← iteratedDeriv_succ'] at hd
    have hu_u := hasDerivWithinAt_Icc_union hab hbc h1 h2
      (hv_k_match k x) (hu_k_match (k + 1) x) t ht
    rw [← hu_k_eq (k + 1) t x] at hu_u
    exact hu_u.congr (fun s _ ↦ hv_k_eq k s x) (hv_k_eq k t x)
  have hdt_u : ∀ k, ∀ t ∈ Icc a c, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ u (s, y)) x)
        (iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v u (t, y)) x) (Icc a c) t := by
    intro k t ht x
    have h1 : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r ↦ iteratedDeriv k (fun y ↦ u₁ (r, y)) x)
        (iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v₁ u₁ (s, y)) x) (Icc a b) s :=
      fun s hs ↦ by
        have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hab hu₁_cd k s hs x
        rwa [hrhs₁_eq s hs] at hd
    have h2 : ∀ s ∈ Icc b c, HasDerivWithinAt (fun r ↦ iteratedDeriv k (fun y ↦ u₂ (r, y)) x)
        (iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v₂ u₂ (s, y)) x) (Icc b c) s :=
      fun s hs ↦ by
        have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hbc hu₂_cd k s hs x
        rwa [hrhs₂_eq s hs] at hd
    have hu_u := hasDerivWithinAt_Icc_union hab hbc h1 h2 (hu_k_match k x) (hrhs_match k x) t ht
    have hrhs_at_t : (if t ≤ b then iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v₁ u₁ (t, y)) x
        else iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v₂ u₂ (t, y)) x) =
        iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v u (t, y)) x := by
      by_cases htb : t ≤ b
      · simp only [htb, ite_true]
        have hfun : (fun y ↦ expandedMomentumRhs γ α v₁ u₁ (t, y)) =
            fun y ↦ expandedMomentumRhs γ α v u (t, y) := by
          ext y; simp [expandedMomentumRhs, v, htb, hu_slice_le t htb]
        rw [hfun]
      · simp only [htb, ite_false]
        have hfun : (fun y ↦ expandedMomentumRhs γ α v₂ u₂ (t, y)) =
            fun y ↦ expandedMomentumRhs γ α v u (t, y) := by
          ext y; simp [expandedMomentumRhs, v, htb, hu_slice_gt t (lt_of_not_ge htb)]
        rw [hfun]
    rw [hrhs_at_t] at hu_u
    exact hu_u.congr (fun s _ ↦ hu_k_eq k s x) (hu_k_eq k t x)
  obtain ⟨hv_cd, hu_cd⟩ :=
    allSpatialContDiff_infty_of_pde (hab.trans hbc) hv_pos hv0 hu0 hdt_v hdt_u
  refine ⟨hv_cd, hu_cd, ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, hC₁.trans_le (le_max_left _ _),
    hv_bd_ac⟩, fun k ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hM₁ k
    obtain ⟨M₂, hM₂_nn, hM₂_bd⟩ := hM₂ k
    refine ⟨max M₁ M₂, hM₁_nn.trans (le_max_left _ _), fun t ht x ↦ ?_⟩
    rw [hv_k_eq k t x, hu_k_eq k t x]
    by_cases htb : t ≤ b
    · have h := hM₁_bd t ⟨ht.1, htb⟩ x
      simp only [htb, ite_true]
      exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _)⟩
    · have h := hM₂_bd t ⟨(lt_of_not_ge htb).le, ht.2⟩ x
      simp only [htb, ite_false]
      exact ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩
  · have h := (hdt_v 0 t ht x).derivWithin (uniqueDiffOn_Icc (hab.trans hbc) t ht)
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using h
  · have h := (hdt_u 0 t ht x).derivWithin (uniqueDiffOn_Icc (hab.trans hbc) t ht)
    simp only [iteratedDeriv_zero] at h
    have hdiv := expandedMomentumRhs_eq_divergence (γ := γ) (α := α)
      (hv_cd_slice t ht) (hu_cd_slice t ht) (fun z ↦ hv_pos (t, z) ⟨ht, mem_univ z⟩) (x := x)
    linarith

end SmoothSlabDefinition

section LocalSmoothExistence

private def slabToFun {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ) (p : ℝ × ℝ) : ℝ :=
  timeExtension ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm p.2) p.1

private lemma continuous_slabToFun {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ) :
    Continuous (slabToFun ht f) :=
  (continuous_timeExtension ht.le f.continuous).comp
    (continuous_fst.prodMk (coord1.symm.continuous.comp continuous_snd))

private lemma slabToFun_apply_mem {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ) {t : ℝ} (ht_mem : t ∈ Icc t₀ t₁) (x : ℝ) :
    slabToFun ht f (t, x) = f (slabMk (coord1.symm x) ⟨t, ht_mem⟩) :=
  timeExtension_of_mem ht.le (f : slab (E := E1) t₀ t₁ → ℝ) (coord1.symm x) ⟨t, ht_mem⟩

private lemma hasDerivAt_slabToFun_of_hasSpatialDeriv {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {f f' : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ} (h : HasSpatialDeriv f f')
    {t : ℝ} (ht_mem : t ∈ Icc t₀ t₁) (x : ℝ) :
    HasDerivAt (fun y ↦ slabToFun ht f (t, y)) (slabToFun ht f' (t, x)) x := by
  rw [slabToFun_apply_mem ht f' ht_mem x]
  exact (h ⟨t, ht_mem⟩ x).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ slabToFun_apply_mem ht f ht_mem y)

private lemma contDiff_and_iteratedDeriv_of_hasSpatialDeriv_seq {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (F : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (hsd : ∀ k, HasSpatialDeriv (F k) (F (k + 1))) {t : ℝ} (ht_mem : t ∈ Icc t₀ t₁) :
    ContDiff ℝ ∞ (fun y ↦ slabToFun ht (F 0) (t, y)) ∧
      ∀ k x, iteratedDeriv k (fun y ↦ slabToFun ht (F 0) (t, y)) x = slabToFun ht (F k) (t, x) := by
  have hcd : ContDiff ℝ ∞ (fun y ↦ slabToFun ht (F 0) (t, y)) := by
    refine contDiff_infty.2 fun n ↦ ?_
    induction n generalizing F with
    | zero =>
      exact contDiff_zero.2
        ((continuous_slabToFun ht (F 0)).comp (continuous_const.prodMk continuous_id))
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦
          (hasDerivAt_slabToFun_of_hasSpatialDeriv ht (hsd 0) ht_mem x).differentiableAt,
        by simp, ?_⟩
      have hdeq : deriv (fun y ↦ slabToFun ht (F 0) (t, y)) = fun y ↦ slabToFun ht (F 1) (t, y) :=
        funext fun x ↦ (hasDerivAt_slabToFun_of_hasSpatialDeriv ht (hsd 0) ht_mem x).deriv
      rw [hdeq]
      exact ih (fun k ↦ F (k + 1)) (fun k ↦ hsd (k + 1))
  refine ⟨hcd, fun k ↦ ?_⟩
  induction k with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun y ↦ slabToFun ht (F 0) (t, y)) =
      fun y ↦ slabToFun ht (F k) (t, y) from funext ih]
    exact (hasDerivAt_slabToFun_of_hasSpatialDeriv ht (hsd k) ht_mem x).deriv

/-- **Uniform-time local smooth well-posedness**: for `γ > 0`, `α > 0`, and initial bounds
`(c_low, C_high, M_v, M_u)` on derivatives of orders `≤ 2` (`v₀`) and `≤ 3` (`u₀`), there is a
uniform step size `δ ∈ (0, 1]` such that any smooth initial data `(v₀, u₀)` with bounded
derivatives of all orders admits a smooth bounded positive solution `(v, u)` on `[t₀, t₁] × ℝ`
whenever `0 < t₁ - t₀ ≤ δ`, satisfying `c_low / 2 ≤ v ≤ 2 * C_high` throughout `[t₀, t₁] × ℝ`. -/
theorem exists_smooth_slab_solution
    {γ α c_low C_high M_v M_u : ℝ}
    (hγ : 0 < γ) (hα : 0 < α)
    (hc : 0 < c_low) (hcC : c_low ≤ C_high)
    (hMv : 0 ≤ M_v) (hMu : 0 ≤ M_u) :
    ∃ δ > 0, δ ≤ 1 ∧
      ∀ (t₀ : ℝ) (v₀ u₀ : ℝ → ℝ),
        ContDiff ℝ ∞ v₀ → ContDiff ℝ ∞ u₀ →
        (∀ x, c_low ≤ v₀ x ∧ v₀ x ≤ C_high) →
        (∀ i ≤ 2, ∀ x, |iteratedDeriv i v₀ x| ≤ M_v) →
        (∀ i ≤ 3, ∀ x, |iteratedDeriv i u₀ x| ≤ M_u) →
        (∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k v₀ x| ≤ M ∧ |iteratedDeriv k u₀ x| ≤ M) →
        ∀ {t₁ : ℝ}, t₀ < t₁ → t₁ - t₀ ≤ δ →
          ∃ v u : ℝ × ℝ → ℝ,
            IsSmoothSlabSolution γ α t₀ t₁ v u ∧
            (∀ x, v (t₀, x) = v₀ x) ∧
            (∀ x, u (t₀, x) = u₀ x) ∧
            (∀ t ∈ Icc t₀ t₁, ∀ x, c_low / 2 ≤ v (t, x) ∧ v (t, x) ≤ 2 * C_high) := by
  obtain ⟨δ, hδ_pos, hδ1, R, _, hloc⟩ :=
    exists_local_parabolic_solution hγ hα hc hcC hMv hMu
  refine ⟨δ, hδ_pos, hδ1, fun t₀ v₀ u₀ hv₀ hu₀ hv₀_bd hv₀_M hu₀_M hall {t₁} ht htδ ↦ ?_⟩
  obtain ⟨uH, vH, v₁H, hv_bd, _, hu_init, hv_eq, hv₁_eq, hvv₁, hpde,
    ⟨C_half, hChalf_pos, hChalf, hcontr_half⟩, ⟨C_qtr, hCqtr_pos, hCqtr, hcontr_qtr⟩⟩ :=
    hloc t₀ v₀ u₀ (hv₀.of_le (by simp)) (hu₀.of_le (by simp)) hv₀_bd hv₀_M hu₀_M ht htδ
  have hc2 : 0 < c_low / 2 := half_pos hc
  have hlam : 0 < γ * (2 * C_high) ^ (-α - 1) :=
    mul_pos hγ (Real.rpow_pos_of_pos (mul_pos two_pos (hc.trans_le hcC)) _)
  have ha_low : ∀ p, γ * (2 * C_high) ^ (-α - 1) ≤
      (γ • holderRpow (-α - 1) vH hc2 hv_bd) p := fun p ↦ by
    simp only [HolderSpace.smul_apply, smul_eq_mul, holderRpow_apply]
    have hvp : 0 < vH p := hc2.trans_le (hv_bd p).1
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hvp (hv_bd p).2 (by linarith)) hγ.le
  have hv₀_all : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k v₀ x| ≤ M := fun k ↦
    let ⟨M, hM, h⟩ := hall k; ⟨M, hM, fun x ↦ (h x).1⟩
  have hu₀_all : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k u₀ x| ≤ M := fun k ↦
    let ⟨M, hM, h⟩ := hall k; ⟨M, hM, fun x ↦ (h x).2⟩
  obtain ⟨U_seq, V_seq, hU0, hV0, hV1, hU_init, hV_eq, hV_sd, hU_val_sd, hU_dx1_sd, hU_dx2_sd,
    hU_dt_sd, hU_val_eq, hU_dx1_eq⟩ :=
    allOrder_spatial_regularity_of_local_solution ht hc2 hlam hChalf_pos hCqtr_pos
      uH vH v₁H hv_bd v₀ u₀ hv₀ hu₀ hv₀_all hu₀_all hu_init hv_eq hv₁_eq hvv₁ ha_low hpde
      (fun f g ↦ le_trans (le_of_eq (by congr 1)) (hChalf _ f g)) hcontr_half
      (fun f g ↦ le_trans (le_of_eq (by congr 1)) (hCqtr _ f g)) hcontr_qtr
  let v : ℝ × ℝ → ℝ := slabToFun ht (V_seq 0)
  let u : ℝ × ℝ → ℝ := slabToFun ht (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq 0))
  have hv_iter : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ ∞ (fun y ↦ v (t, y)) ∧
      ∀ k x, iteratedDeriv k (fun y ↦ v (t, y)) x = slabToFun ht (V_seq k) (t, x) :=
    fun t ht_m ↦ contDiff_and_iteratedDeriv_of_hasSpatialDeriv_seq ht V_seq hV_sd ht_m
  have hu_iter : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ ∞ (fun y ↦ u (t, y)) ∧
      ∀ k x, iteratedDeriv k (fun y ↦ u (t, y)) x =
        slabToFun ht (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq k)) (t, x) :=
    fun t ht_m ↦ contDiff_and_iteratedDeriv_of_hasSpatialDeriv_seq ht
      (fun k ↦ ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq k)) hU_val_sd ht_m
  have hdt_iter : ∀ t ∈ Icc t₀ t₁, ∀ k x,
      iteratedDeriv k (fun y ↦ slabToFun ht (timeDerivL (U_seq 0)) (t, y)) x =
        slabToFun ht (timeDerivL (U_seq k)) (t, x) :=
    fun t ht_m ↦ (contDiff_and_iteratedDeriv_of_hasSpatialDeriv_seq ht
      (fun k ↦ timeDerivL (U_seq k)) hU_dt_sd ht_m).2
  have hv_bd_fun : ∀ t ∈ Icc t₀ t₁, ∀ x, c_low / 2 ≤ v (t, x) ∧ v (t, x) ≤ 2 * C_high :=
    fun t ht_m x ↦ by
      simp only [v, hV0, slabToFun_apply_mem ht vH ht_m x]
      exact hv_bd (slabMk (coord1.symm x) ⟨t, ht_m⟩)
  have hv_pos : ∀ p ∈ Icc t₀ t₁ ×ˢ univ, 0 < v p := fun p hp ↦
    hc2.trans_le (hv_bd_fun p.1 hp.1 p.2).1
  have hv0_sc : ∀ k, SpatialContDiffUpTo 0 k t₀ t₁ v := fun k ↦
    ⟨fun t ht_m ↦ (hv_iter t ht_m).1, fun j _ ↦ contDiffOn_zero.2 <|
      (continuous_slabToFun ht (V_seq j)).continuousOn.congr fun p hp ↦
        (hv_iter p.1 hp.1).2 j p.2⟩
  have hu0_sc : ∀ k, SpatialContDiffUpTo 0 k t₀ t₁ u := fun k ↦
    ⟨fun t ht_m ↦ (hu_iter t ht_m).1, fun j _ ↦ contDiffOn_zero.2 <|
      (continuous_slabToFun ht
        (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq j))).continuousOn.congr
        fun p hp ↦ (hu_iter p.1 hp.1).2 j p.2⟩
  have hdt_v : ∀ k, ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ v (s, y)) x)
        (iteratedDeriv (k + 1) (fun y ↦ u (t, y)) x) (Icc t₀ t₁) t := by
    intro k t ht_m x
    have hti := hasDerivWithinAt_timeIntL ht one_half_le_one (dx1L one_half_le_one (U_seq k))
      (coord1.symm x) ⟨t, ht_m⟩
    have hadd := (hasDerivWithinAt_const t (Icc t₀ t₁) (iteratedDeriv k v₀ x)).add hti
    have hderiv_val : 0 + dx1L one_half_le_one (U_seq k) (slabMk (coord1.symm x) ⟨t, ht_m⟩) =
        iteratedDeriv (k + 1) (fun y ↦ u (t, y)) x := by
      rw [zero_add, (hu_iter t ht_m).2 (k + 1) x,
        slabToFun_apply_mem ht _ ht_m x, hU_val_eq k]
    rw [hderiv_val] at hadd
    refine hadd.congr (fun s hs ↦ ?_) ?_
    · simp only [Pi.add_apply]
      rw [(hv_iter s hs).2 k x, slabToFun_apply_mem ht _ hs x, hV_eq k,
        timeExtension_of_mem ht.le
          (timeIntL ht one_half_le_one (dx1L one_half_le_one (U_seq k)) :
            slab (E := E1) t₀ t₁ → ℝ)
          (coord1.symm x) ⟨s, hs⟩]
      simp
    · simp only [Pi.add_apply]
      rw [(hv_iter t ht_m).2 k x, slabToFun_apply_mem ht _ ht_m x, hV_eq k,
        timeExtension_of_mem ht.le
          (timeIntL ht one_half_le_one (dx1L one_half_le_one (U_seq k)) :
            slab (E := E1) t₀ t₁ → ℝ)
          (coord1.symm x) ⟨t, ht_m⟩]
      simp
  have hdt0_eq : ∀ t ∈ Icc t₀ t₁, ∀ y,
      slabToFun ht (timeDerivL (U_seq 0)) (t, y) = expandedMomentumRhs γ α v u (t, y) := by
    intro t ht_m y
    let p : slab (E := E1) t₀ t₁ := slabMk (coord1.symm y) ⟨t, ht_m⟩
    have hpe := congrArg (fun f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ ↦ f p) hpde
    rw [euclideanParabolicOperatorL_oneD_zero_apply] at hpe
    have hv_p : vH p = v (t, y) := by
      simp [v, hV0, slabToFun_apply_mem ht vH ht_m y, p]
    have hv1_p : v₁H p = deriv (fun z ↦ v (t, z)) y := by
      rw [← iteratedDeriv_one, (hv_iter t ht_m).2 1 y, hV1,
        slabToFun_apply_mem ht v₁H ht_m y]
    have hdx1_p : dx1L one_half_le_one uH p = deriv (fun z ↦ u (t, z)) y := by
      rw [← iteratedDeriv_one, (hu_iter t ht_m).2 1 y, slabToFun_apply_mem ht _ ht_m y,
        hU_val_eq 0, hU0]
    have hdx2_p : dx2L uH p = iteratedDeriv 2 (fun z ↦ u (t, z)) y := by
      rw [(hu_iter t ht_m).2 2 y, slabToFun_apply_mem ht _ ht_m y,
        hU_val_eq 1, hU_dx1_eq 0, hU0]
    have hdt_p : slabToFun ht (timeDerivL (U_seq 0)) (t, y) = timeDerivL uH p := by
      rw [hU0, slabToFun_apply_mem ht _ ht_m y]
    simp only [HolderSpace.sub_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
      smul_eq_mul, holderRpow_apply] at hpe
    rw [hdt_p, expandedMomentumRhs, ← hv_p, ← hv1_p, ← hdx1_p, ← hdx2_p]
    linarith
  have hdt_u : ∀ k, ∀ t ∈ Icc t₀ t₁, ∀ x,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (fun y ↦ u (s, y)) x)
        (iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v u (t, y)) x) (Icc t₀ t₁) t := by
    intro k t ht_m x
    have htd := (U_seq k).hasTimeDerivWithinAt (coord1.symm x) ⟨t, ht_m⟩
    have hval : timeDerivL (U_seq k) (slabMk (coord1.symm x) ⟨t, ht_m⟩) =
        iteratedDeriv k (fun y ↦ expandedMomentumRhs γ α v u (t, y)) x := by
      rw [← slabToFun_apply_mem ht (timeDerivL (U_seq k)) ht_m x, ← hdt_iter t ht_m k x,
        show (fun y ↦ slabToFun ht (timeDerivL (U_seq 0)) (t, y)) =
          fun y ↦ expandedMomentumRhs γ α v u (t, y) from funext (hdt0_eq t ht_m)]
    rw [hval] at htd
    refine htd.congr (fun s hs ↦ ?_) ?_
    · rw [(hu_iter s hs).2 k x, slabToFun_apply_mem ht _ hs x,
        timeExtension_of_mem ht.le (⇑(ParabolicC2HolderSpace.valueL (U_seq k)))
          (coord1.symm x) ⟨s, hs⟩,
        valueHolderL_apply]
    · rw [(hu_iter t ht_m).2 k x, slabToFun_apply_mem ht _ ht_m x,
        timeExtension_of_mem ht.le (⇑(ParabolicC2HolderSpace.valueL (U_seq k)))
          (coord1.symm x) ⟨t, ht_m⟩,
        valueHolderL_apply]
  obtain ⟨hv_cd, hu_cd⟩ := allSpatialContDiff_infty_of_pde ht hv_pos hv0_sc hu0_sc hdt_v hdt_u
  refine ⟨v, u, ⟨hv_cd, hu_cd, ⟨c_low / 2, hc2, 2 * C_high,
    mul_pos two_pos (hc.trans_le hcC), hv_bd_fun⟩,
    fun k ↦ ?_, fun t ht_m x ↦ ?_, fun t ht_m x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_, hv_bd_fun⟩
  · refine ⟨max ‖V_seq k‖ ‖ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq k)‖,
      (norm_nonneg _).trans (le_max_left _ _), fun t ht_m x ↦ ?_⟩
    rw [(hv_iter t ht_m).2 k x, (hu_iter t ht_m).2 k x]
    have h1 := norm_timeExtension_holderSpace_le ht.le (V_seq k) t (coord1.symm x)
    have h2 := norm_timeExtension_holderSpace_le ht.le
      (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq k)) t (coord1.symm x)
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · have h := (hdt_v 0 t ht_m x).derivWithin (uniqueDiffOn_Icc ht t ht_m)
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using h
  · have h := (hdt_u 0 t ht_m x).derivWithin (uniqueDiffOn_Icc ht t ht_m)
    simp only [iteratedDeriv_zero] at h
    have hdiv := expandedMomentumRhs_eq_divergence (γ := γ) (α := α)
      (hv_iter t ht_m).1 (hu_iter t ht_m).1 (fun z ↦ hv_pos (t, z) ⟨ht_m, mem_univ z⟩) (x := x)
    linarith
  · rw [show v (t₀, x) = vH (slabMk (coord1.symm x) ⟨t₀, left_mem_Icc.2 ht.le⟩) by
      simp [v, hV0, slabToFun_apply_mem ht vH (left_mem_Icc.2 ht.le) x]]
    rw [hv_eq, timeIntL_initial, add_zero]
    simp
  · rw [show u (t₀, x) = uH (slabMk (coord1.symm x) ⟨t₀, left_mem_Icc.2 ht.le⟩) by
      simp [u, hU0, slabToFun_apply_mem ht _ (left_mem_Icc.2 ht.le) x, valueHolderL_apply]]
    have htr := hu_init (coord1.symm x)
    simpa [coord1.apply_symm_apply] using htr

end LocalSmoothExistence

end CompressibleNavierStokes

end
