module

public import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Topology.ConstrainedRoughPaths.Control
public import Mathlib.Topology.MetricSpace.HolderNorm

import PaperLib.Probability.RoughPath.PVariation.Young
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Simplex Controls, $p$-Variation & Hölder Seminorms, Gubinelli Sewing, and Young Integration

Foundational analytic framework for Young $p$-variation integration and Gubinelli's sewing lemma in
`PaperLib.ProbabilityTheory.RoughPathSewing`, extending the canonical `PaperLib` carriers
(`_root_.pVariationSeminorm`, `RoughPath.IsControlOn`, `RoughPath.sewingMap`, and
`RoughPath.youngIntegral`) with real-valued simplex controls, subset-indexed $\alpha$-Hölder path
seminorms, the quantitative $\zeta$-constant sewing theorem, the sharp Young–Loewner–Love estimate,
bilinear continuity, and Young integration by parts.

## Main declarations

- `IsControlFunction`: real-valued superadditive simplex controls on a preordered subset, with
  `RoughPath.IsControlOn` bridges, algebraic/power closure, and concrete examples.
- `pVariationSeminorm`, `nnHolderSeminormOn`, `holderSeminormOn`: canonical $p$-variation and
  subset $\alpha$-Hölder path seminorms with attainment and $p$-variation embedding.
- `sewingZeta`, `norm_partitionGermSum_sub_le_zeta`, `gubinelli_sewing_existsUnique`: Riemann
  $\zeta(\theta)$ constant ($\theta > 1$), partition-deletion remainder estimate, and sewing map
  existence/uniqueness.
- `youngIntegral`, `youngIntegral_loewnerLove_bound`, `youngIntegral_bilinear_sub_le`,
  `tendsto_youngIntegral_bilinear`, `youngIntegral_integrationByParts`: sharp Young–Loewner–Love
  estimate, bilinear stability/continuity, and Young integration by parts for $1/p + 1/q > 1$.

## References

- M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. 216 (2004), 86–140,
  doi:10.1016/j.jfa.2004.01.002.
- L. C. Young, *An inequality of the Hölder type, connected with Stieltjes integration*, Acta
  Math. 67 (1936), 251–282, doi:10.1007/bf02401743.
- P. K. Friz and M. Hairer, *A Course on Rough Paths*, Springer, 2014,
  doi:10.1007/978-3-319-08332-2.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory.RoughPathSewing

/-! ### 1. Superadditive simplex controls -/

section

variable {α : Type*} [Preorder α]

/-- A real-valued superadditive simplex control on `S : Set α`: `ω` vanishes on the diagonal of
`S`, is nonnegative on ordered pairs in `S`, and satisfies `ω (s, u) + ω (u, t) ≤ ω (s, t)` for
all `s ≤ u ≤ t` in `S`. -/
@[expose] def IsControlFunction (ω : α × α → ℝ) (S : Set α) : Prop :=
  (∀ t ∈ S, ω (t, t) = 0) ∧
    (∀ ⦃s t : α⦄, s ∈ S → t ∈ S → s ≤ t → 0 ≤ ω (s, t)) ∧
      ∀ ⦃s u t : α⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
        ω (s, u) + ω (u, t) ≤ ω (s, t)

/-- Equational unfolding of `IsControlFunction`. -/
theorem isControlFunction_def (ω : α × α → ℝ) (S : Set α) :
    IsControlFunction ω S =
      ((∀ t ∈ S, ω (t, t) = 0) ∧
        (∀ ⦃s t : α⦄, s ∈ S → t ∈ S → s ≤ t → 0 ≤ ω (s, t)) ∧
          ∀ ⦃s u t : α⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
            ω (s, u) + ω (u, t) ≤ ω (s, t)) := rfl

/-- Characterization of `IsControlFunction`. -/
@[grind =] theorem isControlFunction_iff {ω : α × α → ℝ} {S : Set α} :
    IsControlFunction ω S ↔
      (∀ t ∈ S, ω (t, t) = 0) ∧
        (∀ ⦃s t : α⦄, s ∈ S → t ∈ S → s ≤ t → 0 ≤ ω (s, t)) ∧
          ∀ ⦃s u t : α⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t →
            ω (s, u) + ω (u, t) ≤ ω (s, t) := Iff.rfl

theorem IsControlFunction.diag_eq_zero {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {t : α} (ht : t ∈ S) : ω (t, t) = 0 := hω.1 t ht

theorem IsControlFunction.nonneg {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {s t : α} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t) :
    0 ≤ ω (s, t) := hω.2.1 hs ht hst

theorem IsControlFunction.superadditive {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {s u t : α}
    (hs : s ∈ S) (hu : u ∈ S) (ht : t ∈ S) (hsu : s ≤ u) (hut : u ≤ t) :
    ω (s, u) + ω (u, t) ≤ ω (s, t) := hω.2.2 hs hu ht hsu hut

/-- Restriction of a simplex control to a subset `S' ⊆ S`. -/
theorem IsControlFunction.mono {ω : α × α → ℝ} {S S' : Set α}
    (hω : IsControlFunction ω S) (hS : S' ⊆ S) : IsControlFunction ω S' :=
  ⟨fun _ ht ↦ hω.diag_eq_zero (hS ht),
    fun _ _ hs ht hst ↦ hω.nonneg (hS hs) (hS ht) hst,
    fun _ _ _ hs hu ht hsu hut ↦ hω.superadditive (hS hs) (hS hu) (hS ht) hsu hut⟩

/-- Monotonicity of a superadditive control under subinterval inclusion `[s', t'] ⊆ [s, t]`. -/
theorem IsControlFunction.mono_endpoints {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {s s' t' t : α}
    (hs : s ∈ S) (hs' : s' ∈ S) (ht' : t' ∈ S) (ht : t ∈ S)
    (hss' : s ≤ s') (hs't' : s' ≤ t') (ht't : t' ≤ t) :
    ω (s', t') ≤ ω (s, t) := by
  have h1 := hω.superadditive hs hs' ht' hss' hs't'
  have h2 := hω.superadditive hs ht' ht (hss'.trans hs't') ht't
  linarith [hω.nonneg hs hs' hss', hω.nonneg ht' ht ht't]

/-- Superadditivity across an arbitrary monotone finite partition `u : Fin (m + 1) → α` in `S`. -/
theorem IsControlFunction.sum_fin_le {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {m : ℕ} {u : Fin (m + 1) → α}
    (hu : Monotone u) (huS : ∀ i, u i ∈ S) :
    ∑ i : Fin m, ω (u i.castSucc, u i.succ) ≤ ω (u 0, u (Fin.last m)) := by
  induction m with
  | zero => simp [hω.diag_eq_zero (huS 0)]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun _ _ hij ↦ hu (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun i ↦ huS i.castSucc)
    have hsup := hω.superadditive (huS 0) (huS (Fin.last m).castSucc)
      (huS (Fin.last (m + 1))) (hu (Fin.zero_le _)) (hu (Fin.castSucc_le_succ _))
    have hsum_eq : ∑ i : Fin m, ω (u i.castSucc.castSucc, u i.castSucc.succ) =
        ∑ i : Fin m, ω (u i.castSucc.castSucc, u i.succ.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hsum_eq, Fin.succ_last]
    exact (add_le_add hih le_rfl).trans hsup

/-- Equivalence between `IsControlFunction ω S` and `RoughPath.IsControlOn` for nonnegative
maps via `Real.toNNReal`. -/
theorem isControlFunction_iff_isControlOn_toNNReal {ω : α × α → ℝ} {S : Set α}
    (hnn : ∀ ⦃s t : α⦄, s ∈ S → t ∈ S → s ≤ t → 0 ≤ ω (s, t)) :
    IsControlFunction ω S ↔ RoughPath.IsControlOn (fun st ↦ Real.toNNReal (ω st)) S := by
  constructor
  · intro hω
    refine (RoughPath.isControlOn_iff).mpr ⟨fun t ht ↦ by simp [hω.diag_eq_zero ht],
      fun s u t hs hu ht hsu hut ↦ ?_⟩
    simpa only [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (hω.nonneg hs hu hsu),
      Real.coe_toNNReal _ (hω.nonneg hu ht hut),
      Real.coe_toNNReal _ (hω.nonneg hs ht (hsu.trans hut))] using
      hω.superadditive hs hu ht hsu hut
  · intro hω; refine ⟨fun t ht ↦ ?_, hnn, fun s u t hs hu ht hsu hut ↦ ?_⟩
    · have h0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (hω.diag_eq_zero ht)
      simpa [Real.coe_toNNReal _ (hnn ht ht le_rfl)] using h0
    · simpa only [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (hnn hs hu hsu),
        Real.coe_toNNReal _ (hnn hu ht hut),
        Real.coe_toNNReal _ (hnn hs ht (hsu.trans hut))] using
        hω.superadditive hs hu ht hsu hut

/-- Any `RoughPath.IsControlOn` coerces to a real-valued `IsControlFunction`. -/
theorem isControlFunction_of_isControlOn {ω : α × α → ℝ≥0} {S : Set α}
    (hω : RoughPath.IsControlOn ω S) : IsControlFunction (fun st ↦ (ω st : ℝ)) S :=
  ⟨fun t ht ↦ by simp [hω.diag_eq_zero ht], fun _ _ _ _ _ ↦ NNReal.coe_nonneg _,
    fun s u t hs hu ht hsu hut ↦ by exact_mod_cast hω.superadditive hs hu ht hsu hut⟩

/-- Extracting `RoughPath.IsControlOn` from `IsControlFunction` via `Real.toNNReal`. -/
theorem IsControlFunction.isControlOn_toNNReal {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) : RoughPath.IsControlOn (fun st ↦ Real.toNNReal (ω st)) S :=
  (isControlFunction_iff_isControlOn_toNNReal hω.2.1).mp hω

theorem isControlFunction_zero (S : Set α) : IsControlFunction (0 : α × α → ℝ) S :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

theorem IsControlFunction.add {ω₁ ω₂ : α × α → ℝ} {S : Set α}
    (h₁ : IsControlFunction ω₁ S) (h₂ : IsControlFunction ω₂ S) :
    IsControlFunction (ω₁ + ω₂) S :=
  ⟨fun t ht ↦ by simp [h₁.diag_eq_zero ht, h₂.diag_eq_zero ht],
    fun _ _ hs ht hst ↦ add_nonneg (h₁.nonneg hs ht hst) (h₂.nonneg hs ht hst),
    fun _ _ _ hs hu ht hsu hut ↦ by
      simpa [Pi.add_apply, add_assoc, add_left_comm, add_comm] using
        add_le_add (h₁.superadditive hs hu ht hsu hut) (h₂.superadditive hs hu ht hsu hut)⟩

theorem IsControlFunction.smul {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {c : ℝ} (hc : 0 ≤ c) :
    IsControlFunction (c • ω) S :=
  ⟨fun t ht ↦ by simp [hω.diag_eq_zero ht],
    fun _ _ hs ht hst ↦ mul_nonneg hc (hω.nonneg hs ht hst),
    fun _ _ _ hs hu ht hsu hut ↦ by
      simpa [Pi.smul_apply, smul_eq_mul, mul_add] using
        mul_le_mul_of_nonneg_left (hω.superadditive hs hu ht hsu hut) hc⟩

/-- Raising a simplex control to power `p ≥ 1` preserves `IsControlFunction`. -/
theorem IsControlFunction.rpow {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {p : ℝ} (hp : 1 ≤ p) :
    IsControlFunction (fun st ↦ ω st ^ p) S :=
  ⟨fun t ht ↦ by simp [hω.diag_eq_zero ht, Real.zero_rpow (zero_lt_one.trans_le hp).ne'],
    fun _ _ hs ht hst ↦ Real.rpow_nonneg (hω.nonneg hs ht hst) p, fun s u t hs hu ht hsu hut ↦ by
      simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_rpow,
        Real.coe_toNNReal _ (hω.nonneg hs hu hsu), Real.coe_toNNReal _ (hω.nonneg hu ht hut),
        Real.coe_toNNReal _ (hω.nonneg hs ht (hsu.trans hut))] using
        (hω.isControlOn_toNNReal.rpow hp).superadditive hs hu ht hsu hut⟩

/-- Weighted geometric interpolation `ω₁^θ * ω₂^(1 - θ)` (`0 < θ < 1`) of two simplex
controls is a simplex control. -/
theorem IsControlFunction.rpow_mul_rpow {ω₁ ω₂ : α × α → ℝ} {S : Set α}
    (h₁ : IsControlFunction ω₁ S) (h₂ : IsControlFunction ω₂ S)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsControlFunction (fun st ↦ ω₁ st ^ θ * ω₂ st ^ (1 - θ)) S :=
  ⟨fun t ht ↦ by simp [h₁.diag_eq_zero ht, Real.zero_rpow hθ0.ne'],
    fun _ _ hs ht hst ↦ mul_nonneg (Real.rpow_nonneg (h₁.nonneg hs ht hst) θ)
      (Real.rpow_nonneg (h₂.nonneg hs ht hst) (1 - θ)), fun s u t hs hu ht hsu hut ↦ by
      simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
        Real.coe_toNNReal _ (h₁.nonneg hs hu hsu), Real.coe_toNNReal _ (h₂.nonneg hs hu hsu),
        Real.coe_toNNReal _ (h₁.nonneg hu ht hut), Real.coe_toNNReal _ (h₂.nonneg hu ht hut),
        Real.coe_toNNReal _ (h₁.nonneg hs ht (hsu.trans hut)),
        Real.coe_toNNReal _ (h₂.nonneg hs ht (hsu.trans hut))] using
        (h₁.isControlOn_toNNReal.rpow_mul_rpow h₂.isControlOn_toNNReal hθ0 hθ1).superadditive
          hs hu ht hsu hut⟩

/-- The canonical real-time simplex control `(s, t) ↦ max (t - s) 0` on any subset `S ⊆ ℝ`. -/
theorem isControlFunction_timeSub (S : Set ℝ) :
    IsControlFunction (fun st : ℝ × ℝ ↦ max (st.2 - st.1) 0) S := by
  refine ⟨fun t _ ↦ by simp, fun _ _ _ _ _ ↦ le_max_right _ _, fun s u t _ _ _ hsu hut ↦ ?_⟩
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr hsu), max_eq_left (sub_nonneg.mpr hut),
    max_eq_left (sub_nonneg.mpr (hsu.trans hut))]; linarith

/-- Non-degenerate positive witness of `IsControlFunction` on `[0, 1]`. -/
theorem exists_isControlFunction_ne_zero :
    ∃ ω : ℝ × ℝ → ℝ, IsControlFunction ω (Icc (0 : ℝ) 1) ∧ ω (0, 1) ≠ 0 :=
  ⟨fun st ↦ max (st.2 - st.1) 0, isControlFunction_timeSub _, by norm_num⟩

/-- Negative sharpness witness showing a constant positive map fails `IsControlFunction`. -/
theorem exists_not_isControlFunction :
    ∃ ω : ℝ × ℝ → ℝ, ¬ IsControlFunction ω (Icc (0 : ℝ) 1) :=
  ⟨fun _ ↦ 1, fun h ↦ by simpa using h.diag_eq_zero (left_mem_Icc.mpr zero_le_one)⟩

end

/-! ### 2. $p$-Variation and $\alpha$-Hölder path seminorms -/

section

/-- The real $p$-variation seminorm of `f : α → M` on `s : Set α`, canonically reusing
`_root_.pVariationSeminorm`. -/
noncomputable abbrev pVariationSeminorm {α M : Type*}
    [LinearOrder α] [PseudoEMetricSpace M] (p : ℝ) (f : α → M) (s : Set α) : ℝ :=
  _root_.pVariationSeminorm p f s

/-- Unfolding of `pVariationSeminorm` in terms of `ePVariationOn`. -/
theorem pVariationSeminorm_eq_ePVariationOn {α M : Type*} [LinearOrder α] [PseudoEMetricSpace M]
    (p : ℝ) (f : α → M) (s : Set α) :
    pVariationSeminorm p f s = (ePVariationOn p f s).toReal ^ (1 / p) :=
  _root_.pVariationSeminorm_def p f s

/-- Superadditivity of `pVariationSeminorm p f (Icc · ·) ^ p` across any finite monotone
partition inside `[a, b]`. -/
theorem pVariationSeminorm_rpow_sum_le {α M : Type*} [LinearOrder α] [PseudoEMetricSpace M]
    {p : ℝ} (hp : 0 < p) {f : α → M} {a b : α} (hf : HasFinitePVariationOn p f (Icc a b))
    {m : ℕ} {u : Fin (m + 1) → α} (hu : Monotone u) (huI : ∀ i, u i ∈ Icc a b) :
    ∑ i : Fin m, pVariationSeminorm p f (Icc (u i.castSucc) (u i.succ)) ^ p ≤
      pVariationSeminorm p f (Icc a b) ^ p := by
  have hchain : ∀ (k : ℕ) (v : Fin (k + 1) → α), Monotone v → (∀ i, v i ∈ Icc a b) →
      ∑ i : Fin k, pVariationSeminorm p f (Icc (v i.castSucc) (v i.succ)) ^ p ≤
        pVariationSeminorm p f (Icc (v 0) (v (Fin.last k))) ^ p := by
    intro k; induction k with
    | zero =>
      intro v _ _
      simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        Real.rpow_nonneg (pVariationSeminorm_nonneg p f (Icc (v 0) (v (Fin.last 0)))) p
    | succ k ih =>
      intro v hv hvI; rw [Fin.sum_univ_castSucc]
      have hih := ih (fun i ↦ v i.castSucc)
        (fun _ _ hij ↦ hv (Fin.castSucc_le_castSucc_iff.mpr hij)) (fun i ↦ hvI i.castSucc)
      have hadd := pVariationSeminorm_rpow_Icc_add_Icc_le hp (hv (Fin.zero_le _))
        (hv (Fin.castSucc_le_succ _))
        (hf.mono (Icc_subset_Icc (hvI 0).1 (hvI (Fin.last k).succ).2))
      have hsum_eq : ∑ i : Fin k, pVariationSeminorm p f
            (Icc (v i.castSucc.castSucc) (v i.castSucc.succ)) ^ p =
          ∑ i : Fin k, pVariationSeminorm p f
            (Icc (v i.castSucc.castSucc) (v i.succ.castSucc)) ^ p :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hsum_eq, ← Fin.succ_last k]
      exact (add_le_add hih le_rfl).trans hadd
  rcases eq_or_ne m 0 with rfl | _
  · simp [Real.rpow_nonneg (pVariationSeminorm_nonneg p f (Icc a b)) p]
  · exact (hchain m u hu huI).trans (Real.rpow_le_rpow (pVariationSeminorm_nonneg _ _ _)
      (pVariationSeminorm_mono hp (Icc_subset_Icc (huI 0).1 (huI (Fin.last m)).2) hf) hp.le)

/-- `pVariationSeminorm p f (Icc st.1 st.2) ^ p` defines a real-valued `IsControlFunction` on
`Icc a b` whenever `f` has finite `p`-variation on `[a, b]` (`0 < p`). -/
theorem isControlFunction_pVariation_rpow {α M : Type*} [LinearOrder α] [PseudoEMetricSpace M]
    {p : ℝ} (hp : 0 < p) {f : α → M} {a b : α} (hf : HasFinitePVariationOn p f (Icc a b)) :
    IsControlFunction (fun st ↦ pVariationSeminorm p f (Icc st.1 st.2) ^ p) (Icc a b) :=
  ⟨fun x _ ↦ by
      change _root_.pVariationSeminorm p f (Icc x x) ^ p = 0
      rw [Set.Icc_self, pVariationSeminorm_subsingleton hp f Set.subsingleton_singleton,
        Real.zero_rpow hp.ne'],
    fun _ _ _ _ _ ↦ Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) p,
    fun _ _ _ hs _ ht hsu hut ↦
      pVariationSeminorm_rpow_Icc_add_Icc_le hp hsu hut (hf.mono (Icc_subset_Icc hs.1 ht.2))⟩

private lemma hasFinitePVariationOn_and_add_rpow_le {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f g : α → E} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hg : HasFinitePVariationOn p g s) :
    HasFinitePVariationOn p (f + g) s ∧
      pVariationSeminorm p (f + g) s ^ p ≤
        pVariationSeminorm p f s ^ p + pVariationSeminorm p g s ^ p := by
  have hsum_bd : ∀ (n : ℕ) (u : ℕ → α), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ s) →
      ∑ i ∈ Finset.range n, dist ((f + g) (u (i + 1))) ((f + g) (u i)) ^ p ≤
        pVariationSeminorm p f s ^ p + pVariationSeminorm p g s ^ p := fun n u hu hus ↦ by
    have hpt : ∀ i, dist ((f + g) (u (i + 1))) ((f + g) (u i)) ^ p ≤
        dist (f (u (i + 1))) (f (u i)) ^ p + dist (g (u (i + 1))) (g (u i)) ^ p := fun i ↦ by
      have htri : dist ((f + g) (u (i + 1))) ((f + g) (u i)) ≤
          dist (f (u (i + 1))) (f (u i)) + dist (g (u (i + 1))) (g (u i)) := by
        simp only [dist_eq_norm, Pi.add_apply]
        rw [show f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i)) =
          (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) by abel]
        exact norm_add_le _ _
      exact (Real.rpow_le_rpow dist_nonneg htri hp0.le).trans
        (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hp0.le hp1)
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans (by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hf.sum_dist_rpow_le hp0 hu hus) (hg.sum_dist_rpow_le hp0 hu hus))
  refine ⟨hasFinitePVariationOn_of_sum_dist_rpow_le hp0 hsum_bd, ?_⟩
  let C : ℝ := (pVariationSeminorm p f s ^ p + pVariationSeminorm p g s ^ p) ^ (1 / p)
  have hnn : 0 ≤ pVariationSeminorm p f s ^ p + pVariationSeminorm p g s ^ p :=
    add_nonneg (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
      (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
  have hC0 : 0 ≤ C := Real.rpow_nonneg hnn _
  have hCp : C ^ p = pVariationSeminorm p f s ^ p + pVariationSeminorm p g s ^ p := by
    dsimp [C]; rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  exact (Real.rpow_le_rpow (pVariationSeminorm_nonneg _ _ _)
    (pVariationSeminorm_le_of_sum_dist_rpow_le hp0 hC0 fun n u hu hus ↦
      (hsum_bd n u hu hus).trans_eq hCp.symm) hp0.le).trans_eq hCp

private lemma hasFinitePVariationOn_add_pos {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) {f g : α → E} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hg : HasFinitePVariationOn p g s) :
    HasFinitePVariationOn p (f + g) s :=
  (le_total 1 p).elim (fun hp1 ↦ hf.add hg hp1)
    (fun hp1 ↦ (hasFinitePVariationOn_and_add_rpow_le hp hp1 hf hg).1)

section

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Optimal `ℝ≥0`-valued `α`-Hölder constant of `f : X → Y` on a subset `s : Set X`. -/
@[expose] noncomputable def nnHolderSeminormOn (α : ℝ≥0) (f : X → Y) (s : Set X) : ℝ≥0 :=
  sInf {C : ℝ≥0 | HolderOnWith C α f s}

theorem nnHolderSeminormOn_def (α : ℝ≥0) (f : X → Y) (s : Set X) :
    nnHolderSeminormOn α f s = sInf {C : ℝ≥0 | HolderOnWith C α f s} := rfl

/-- Real-valued `α`-Hölder seminorm of `f : X → Y` on `s : Set X`. -/
@[expose] noncomputable def holderSeminormOn (α : ℝ≥0) (f : X → Y) (s : Set X) : ℝ :=
  (nnHolderSeminormOn α f s : ℝ)

theorem holderSeminormOn_def (α : ℝ≥0) (f : X → Y) (s : Set X) :
    holderSeminormOn α f s = (nnHolderSeminormOn α f s : ℝ) := rfl

theorem holderSeminormOn_nonneg (α : ℝ≥0) (f : X → Y) (s : Set X) :
    0 ≤ holderSeminormOn α f s := NNReal.coe_nonneg _

/-- Any admissible `HolderOnWith` constant bounds `nnHolderSeminormOn` from above. -/
theorem HolderOnWith.nnHolderSeminormOn_le {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C α f s) : nnHolderSeminormOn α f s ≤ C :=
  csInf_le (OrderBot.bddBelow _) hf

/-- Sharp attainment: every map that is `α`-Hölder on `s` satisfies `HolderOnWith` with its
optimal seminorm `nnHolderSeminormOn α f s`. -/
theorem holderOnWith_nnHolderSeminormOn {α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) :
    HolderOnWith (nnHolderSeminormOn α f s) α f s := by
  intro x hx y hy; set d : ℝ := dist x y ^ (α : ℝ)
  have hd_nn : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
  have hed : edist x y ^ (α : ℝ) = ENNReal.ofReal d := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  by_cases hd : d = 0
  · obtain ⟨C, hC⟩ := hf; have hxy := hC x hx y hy
    rw [hed, hd, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero] at hxy
    simp [hed, hd, hxy]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd)
    let q : ℝ≥0 := ⟨dist (f x) (f y) / d, div_nonneg dist_nonneg hd_pos.le⟩
    have hq_le : q ≤ nnHolderSeminormOn α f s := by
      refine le_csInf hf fun C hC ↦ ?_; have hxy := hC x hx y hy
      rw [edist_dist, hed, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hd_nn)] at hxy
      exact (div_le_iff₀ hd_pos).mpr hxy
    have hdist : dist (f x) (f y) ≤ (nnHolderSeminormOn α f s : ℝ) * d :=
      (div_le_iff₀ hd_pos).mp (NNReal.coe_le_coe.mpr hq_le)
    rw [edist_dist, hed, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hdist

/-- Exact threshold characterization of `nnHolderSeminormOn`. -/
theorem nnHolderSeminormOn_le_iff {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∃ C₀ : ℝ≥0, HolderOnWith C₀ α f s) :
    nnHolderSeminormOn α f s ≤ C ↔ HolderOnWith C α f s :=
  ⟨fun hle ↦ (holderOnWith_nnHolderSeminormOn hf).mono_const hle,
    HolderOnWith.nnHolderSeminormOn_le⟩

/-- Pointwise distance bound `dist (f x) (f y) ≤ holderSeminormOn α f s * dist x y ^ α`. -/
theorem dist_le_holderSeminormOn_mul {α : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ holderSeminormOn α f s * dist x y ^ (α : ℝ) := by
  have hxy := holderOnWith_nnHolderSeminormOn hf x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
      (Real.rpow_nonneg dist_nonneg _))] at hxy
  exact hxy

/-- Agreement with Mathlib's `nnHolderNorm` on `Set.univ` for metric spaces. -/
theorem nnHolderSeminormOn_univ_eq_nnHolderNorm {X' Y' : Type*}
    [MetricSpace X'] [MetricSpace Y'] {α : ℝ≥0} {f : X' → Y'} (hf : MemHolder α f) :
    nnHolderSeminormOn α f univ = nnHolderNorm α f := by
  have h_on : HolderOnWith (nnHolderNorm α f) α f univ := holderOnWith_univ.mpr hf.holderWith
  have hge_w : HolderWith (nnHolderSeminormOn α f univ) α f :=
    holderOnWith_univ.mp (holderOnWith_nnHolderSeminormOn ⟨nnHolderNorm α f, h_on⟩)
  exact le_antisymm (HolderOnWith.nnHolderSeminormOn_le h_on) hge_w.nnholderNorm_le

theorem holderSeminormOn_const (α : ℝ≥0) (c : Y) (s : Set X) :
    holderSeminormOn α (fun _ ↦ c) s = 0 := by
  rw [holderSeminormOn_def]
  have h0 : nnHolderSeminormOn α (fun _ ↦ c) s ≤ 0 :=
    HolderOnWith.nnHolderSeminormOn_le fun _ _ _ _ ↦ by simp
  simp [nonpos_iff_eq_zero.mp h0]

theorem holderSeminormOn_mono {α : ℝ≥0} {f : X → Y} {s t : Set X} (hst : s ⊆ t)
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f t) :
    holderSeminormOn α f s ≤ holderSeminormOn α f t :=
  NNReal.coe_le_coe.mpr
    (HolderOnWith.nnHolderSeminormOn_le ((holderOnWith_nnHolderSeminormOn hf).mono hst))

theorem holderSeminormOn_add_le {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0}
    {f g : X → E} {s : Set X}
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) (hg : ∃ C : ℝ≥0, HolderOnWith C α g s) :
    holderSeminormOn α (f + g) s ≤ holderSeminormOn α f s + holderSeminormOn α g s := by
  have hadd : HolderOnWith (nnHolderSeminormOn α f s + nnHolderSeminormOn α g s) α (f + g) s := by
    intro x hx y hy
    have hfx := dist_le_holderSeminormOn_mul hf hx hy; rw [dist_eq_norm] at hfx
    have hgx := dist_le_holderSeminormOn_mul hg hx hy; rw [dist_eq_norm] at hgx
    rw [edist_dist, dist_eq_norm, Pi.add_apply, Pi.add_apply, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖f x + g x - (f y + g y)‖
        = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
      _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hfx hgx
      _ = ((nnHolderSeminormOn α f s + nnHolderSeminormOn α g s : ℝ≥0) : ℝ) *
            dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_add, add_mul, ← holderSeminormOn_def, ← holderSeminormOn_def]
  rw [holderSeminormOn_def, holderSeminormOn_def, holderSeminormOn_def]
  exact_mod_cast HolderOnWith.nnHolderSeminormOn_le hadd

theorem holderSeminormOn_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (c : ℝ) {f : X → E} {s : Set X} (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) :
    holderSeminormOn α (c • f) s ≤ |c| * holderSeminormOn α f s := by
  have hsmul : HolderOnWith (‖c‖₊ * nnHolderSeminormOn α f s) α (c • f) s := by
    intro x hx y hy
    have hfx := dist_le_holderSeminormOn_mul hf hx hy; rw [dist_eq_norm] at hfx
    rw [edist_dist, dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |c| * ‖f x - f y‖ ≤ |c| * (holderSeminormOn α f s * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hfx (abs_nonneg c)
      _ = ((‖c‖₊ * nnHolderSeminormOn α f s : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          simp [holderSeminormOn_def, Real.norm_eq_abs, mul_assoc]
  rw [holderSeminormOn_def, holderSeminormOn_def]
  simpa [Real.norm_eq_abs] using
    (NNReal.coe_le_coe.mpr (HolderOnWith.nnHolderSeminormOn_le hsmul))

/-- Every `α`-Hölder path (`0 < α`) on `[a, b]` has finite `(1 / α)`-variation on `[a, b]`. -/
theorem hasFinitePVariationOn_one_div_of_holderOnWith {α : ℝ≥0} (hα : 0 < α)
    {f : ℝ → Y} {a b : ℝ} (hf : ∃ C : ℝ≥0, HolderOnWith C α f (Icc a b)) :
    HasFinitePVariationOn (1 / (α : ℝ)) f (Icc a b) :=
  (holderOnWith_nnHolderSeminormOn hf).hasFinitePVariationOn_Icc hα

/-- Quantitative `p`-variation bound for `α`-Hölder paths:
`pVariationSeminorm (1 / α) f (Icc a b) ≤ holderSeminormOn α f (Icc a b) * (b - a) ^ α`. -/
theorem pVariationSeminorm_one_div_le_holderSeminormOn {α : ℝ≥0} (hα : 0 < α)
    {f : ℝ → Y} {a b : ℝ} (hab : a ≤ b) (hf : ∃ C : ℝ≥0, HolderOnWith C α f (Icc a b)) :
    pVariationSeminorm (1 / (α : ℝ)) f (Icc a b) ≤
      holderSeminormOn α f (Icc a b) * (b - a) ^ (α : ℝ) :=
  (holderOnWith_nnHolderSeminormOn hf).pVariationSeminorm_Icc_le hα hab

/-- Non-degenerate witness: `id : ℝ → ℝ` on `[0, 1]` has positive `1`-Hölder and
`1`-variation seminorms. -/
theorem exists_holderSeminormOn_pos_and_pVar_pos :
    ∃ f : ℝ → ℝ,
      0 < holderSeminormOn 1 f (Icc (0 : ℝ) 1) ∧ 0 < pVariationSeminorm 1 f (Icc (0 : ℝ) 1) := by
  refine ⟨id, ?_, ?_⟩
  · have hid : ∃ C : ℝ≥0, HolderOnWith C 1 (id : ℝ → ℝ) (Icc (0 : ℝ) 1) :=
      ⟨1, holderOnWith_one.mpr LipschitzWith.id.lipschitzOnWith⟩
    have h1 := dist_le_holderSeminormOn_mul hid (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simp at h1; linarith
  · change 0 < _root_.pVariationSeminorm 1 id (Icc (0 : ℝ) 1)
    rw [pVariationSeminorm_id_Icc le_rfl zero_le_one]; norm_num

end

end

/-! ### 3. Quantitative $\zeta$-constant Gubinelli sewing lemma -/

section

/-- Real Riemann zeta factor $\zeta(\theta) = \sum_{n=0}^{\infty} (n + 1)^{-\theta}$ governing
the sharp Young–Gubinelli partition-deletion constant for $\theta > 1$. -/
@[expose] noncomputable def sewingZeta (θ : ℝ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ θ

theorem sewingZeta_def (θ : ℝ) :
    sewingZeta θ = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ θ := rfl

/-- Summability criterion for the `sewingZeta` series: convergent iff `1 < θ`. -/
theorem summable_one_div_nat_add_one_rpow {θ : ℝ} :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ θ) ↔ 1 < θ := by
  have habs : ∀ n : ℕ, |(n : ℝ) + 1| = (n : ℝ) + 1 := fun n ↦ abs_of_nonneg (by positivity)
  simpa only [habs] using Real.summable_one_div_nat_add_rpow 1 θ

theorem sewingZeta_nonneg (θ : ℝ) : 0 ≤ sewingZeta θ :=
  tsum_nonneg fun _ ↦ by positivity

theorem one_le_sewingZeta {θ : ℝ} (hθ : 1 < θ) : 1 ≤ sewingZeta θ := by
  simpa [sewingZeta_def] using
    (summable_one_div_nat_add_one_rpow.mpr hθ).le_tsum 0 (fun _ _ ↦ by positivity)

theorem sewingZeta_pos {θ : ℝ} (hθ : 1 < θ) : 0 < sewingZeta θ :=
  lt_of_lt_of_le zero_lt_one (one_le_sewingZeta hθ)

/-- Every partial sum $\sum_{n=1}^{N-1} n^{-\theta}$ is bounded above by `sewingZeta θ`. -/
theorem partialSum_one_div_rpow_le_sewingZeta {θ : ℝ} (hθ : 1 < θ) (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 N, (1 : ℝ) / (n : ℝ) ^ θ ≤ sewingZeta θ := by
  rcases le_or_gt N 1 with hN | _
  · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty]; exact sewingZeta_nonneg θ
  · have hshift : ∑ n ∈ Finset.Ico 1 N, (1 : ℝ) / (n : ℝ) ^ θ =
        ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k : ℝ) + 1) ^ θ := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, Nat.cast_add, Nat.cast_one]
    rw [hshift]
    exact (summable_one_div_nat_add_one_rpow.mpr hθ).sum_le_tsum _ (fun _ _ ↦ by positivity)

private lemma sum_skip_control_le {α : Type*} [Preorder α] {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) :
    ∀ (m : ℕ) (π : ℕ → α), MonotoneOn π (Iic (m + 1)) → (∀ i ≤ m + 1, π i ∈ S) →
      ∑ j ∈ Finset.range m, ω (π j, π (j + 2)) ≤ ω (π 0, π m) + ω (π 0, π (m + 1)) := by
  intro m; induction m using Nat.twoStepInduction with
  | zero =>
    intro π hmono hS; simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (hω.nonneg (hS 0 (by omega)) (hS 0 (by omega)) le_rfl)
      (hω.nonneg (hS 0 (by omega)) (hS 1 (by omega))
        (hmono (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)))
  | one =>
    intro π hmono hS; simp only [Finset.range_one, Finset.sum_singleton, zero_add]
    exact le_add_of_nonneg_left (hω.nonneg (hS 0 (by omega)) (hS 1 (by omega))
      (hmono (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)))
  | more m ih _ =>
    intro π hmono hS
    have hm : ∀ i ≤ m + 3, i ∈ Iic (m + 3) := fun _ hi ↦ mem_Iic.mpr hi
    have hih := ih π (fun _ hi _ hj hij ↦ hmono (hm _ (by have := mem_Iic.mp hi; omega))
      (hm _ (by have := mem_Iic.mp hj; omega)) hij) (fun i hi ↦ hS i (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsup1 := hω.superadditive (hS 0 (by omega)) (hS m (by omega)) (hS (m + 2) (by omega))
      (hmono (hm _ (by omega)) (hm _ (by omega)) (by omega))
      (hmono (hm _ (by omega)) (hm _ (by omega)) (by omega))
    have hsup2 := hω.superadditive (hS 0 (by omega)) (hS (m + 1) (by omega))
      (hS (m + 3) (by omega)) (hmono (hm _ (by omega)) (hm _ (by omega)) (by omega))
      (hmono (hm _ (by omega)) (hm _ (by omega)) (by omega))
    linarith

private lemma sum_skip_control_le_two_mul {α : Type*} [Preorder α] {ω : α × α → ℝ} {S : Set α}
    (hω : IsControlFunction ω S) {m : ℕ} (π : Fin (m + 2) → α)
    (hmono : Monotone π) (hS : ∀ i, π i ∈ S) :
    ∑ j : Fin m, ω (π ⟨j.1, by omega⟩, π ⟨j.1 + 2, by omega⟩) ≤
      2 * ω (π 0, π (Fin.last (m + 1))) := by
  let π' : ℕ → α := fun i ↦ if hi : i ≤ m + 1 then π ⟨i, by omega⟩ else π (Fin.last (m + 1))
  have hmono' : MonotoneOn π' (Iic (m + 1)) := fun _ hi _ hj hij ↦ by
    simp only [π', mem_Iic.mp hi, mem_Iic.mp hj, ↓reduceDIte]; exact hmono hij
  have hS' : ∀ i ≤ m + 1, π' i ∈ S := fun i hi ↦ by simp only [π', hi, ↓reduceDIte]; exact hS _
  have h2 := sum_skip_control_le hω m π' hmono' hS'
  have hsum : ∑ j : Fin m, ω (π ⟨j.1, by omega⟩, π ⟨j.1 + 2, by omega⟩) =
      ∑ j ∈ Finset.range m, ω (π' j, π' (j + 2)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [π', show j.1 ≤ m + 1 by omega, show j.1 + 2 ≤ m + 1 by omega]
  have hmon1 := hω.mono_endpoints (hS' 0 (by omega)) (hS' 0 (by omega)) (hS' m (by omega))
    (hS' (m + 1) (by omega)) le_rfl
    (hmono' (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega))
    (hmono' (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega))
  rw [hsum, show π' 0 = π 0 by simp [π'],
    show π' (m + 1) = π (Fin.last (m + 1)) by simp [π', Fin.last]] at *
  linarith

private lemma partitionGermSum_sub_delete {T E : Type*} [AddCommGroup E] (Ξ : T × T → E)
    {m : ℕ} (π : Fin (m + 2) → T) (j₀ : Fin m) :
    let π' : Fin (m + 1) → T :=
      fun i ↦ if i.1 ≤ j₀.1 then π ⟨i.1, by omega⟩ else π ⟨i.1 + 1, by omega⟩
    RoughPath.partitionGermSum Ξ π - RoughPath.partitionGermSum Ξ π' =
      -RoughPath.germCoboundary Ξ
        (π ⟨j₀.1, by omega⟩, π ⟨j₀.1 + 1, by omega⟩, π ⟨j₀.1 + 2, by omega⟩) := by
  intro π'
  let F : ℕ → E := fun i ↦ if hi : i ≤ m then Ξ (π ⟨i, by omega⟩, π ⟨i + 1, by omega⟩) else 0
  let G : ℕ → E := fun i ↦ if hi : i < m then Ξ (π' ⟨i, by omega⟩, π' ⟨i + 1, by omega⟩) else 0
  have hF : RoughPath.partitionGermSum Ξ π = ∑ i ∈ Finset.range (m + 1), F i := by
    rw [RoughPath.partitionGermSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [F, Nat.lt_succ_iff.mp i.isLt, ↓reduceDIte]; rfl
  have hG : RoughPath.partitionGermSum Ξ π' = ∑ i ∈ Finset.range m, G i := by
    rw [RoughPath.partitionGermSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [G, i.isLt, ↓reduceDIte]; rfl
  have hL : ∑ i ∈ Finset.range (m + 1), F i = (∑ i ∈ Finset.range j₀.1, F i) +
      Ξ (π ⟨j₀.1, by omega⟩, π ⟨j₀.1 + 1, by omega⟩) +
      Ξ (π ⟨j₀.1 + 1, by omega⟩, π ⟨j₀.1 + 2, by omega⟩) +
      ∑ r ∈ Finset.range (m - 1 - j₀.1), F (j₀.1 + 2 + r) := by
    conv_lhs => rw [show m + 1 = j₀.1 + 2 + (m - 1 - j₀.1) by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [F, add_assoc, Nat.add_zero, show j₀.1 ≤ m by omega,
      show j₀.1 + 1 ≤ m by omega, ↓reduceDIte]
  have hR : ∑ i ∈ Finset.range m, G i = (∑ i ∈ Finset.range j₀.1, F i) +
      Ξ (π ⟨j₀.1, by omega⟩, π ⟨j₀.1 + 2, by omega⟩) +
      ∑ r ∈ Finset.range (m - 1 - j₀.1), F (j₀.1 + 2 + r) := by
    have hj := j₀.isLt
    conv_lhs => rw [show m = j₀.1 + 1 + (m - 1 - j₀.1) by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, Nat.add_zero]
    have hp1 : ∑ i ∈ Finset.range j₀.1, G i = ∑ i ∈ Finset.range j₀.1, F i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi
        simp only [F, G, π', show i < m by omega, show i ≤ m by omega,
          show i ≤ j₀.1 by omega, show i + 1 ≤ j₀.1 by omega, ↓reduceDIte, ↓reduceIte]
    have hp2 : G j₀.1 = Ξ (π ⟨j₀.1, by omega⟩, π ⟨j₀.1 + 2, by omega⟩) := by
      simp only [G, π', hj, show j₀.1 ≤ j₀.1 by omega,
        show ¬ (j₀.1 + 1 ≤ j₀.1) by omega, ↓reduceDIte, ↓reduceIte]
    have hp3 : ∑ r ∈ Finset.range (m - 1 - j₀.1), G (j₀.1 + 1 + r) =
        ∑ r ∈ Finset.range (m - 1 - j₀.1), F (j₀.1 + 2 + r) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have := Finset.mem_range.mp hr
        simp only [F, G, π', show j₀.1 + 1 + r < m by omega, show j₀.1 + 2 + r ≤ m by omega,
          show ¬ (j₀.1 + 1 + r ≤ j₀.1) by omega, show ¬ (j₀.1 + 1 + r + 1 ≤ j₀.1) by omega,
          ↓reduceDIte, ↓reduceIte]
        refine congrArg Ξ (Prod.ext (congrArg π (Fin.ext (by dsimp; omega)))
          (congrArg π (Fin.ext (by dsimp; omega))))
    rw [hp1, hp2, hp3]
  rw [hF, hG, hL, hR, RoughPath.germCoboundary_apply]; abel

private lemma norm_partitionGermSum_sub_zeta_of_step {E : Type*} [NormedAddCommGroup E]
    {a b θ : ℝ} (Ξ : ℝ × ℝ → E) (M : ℝ → ℝ → ℝ)
    (hstep : ∀ (m : ℕ), 1 ≤ m → ∀ (π : Fin (m + 2) → ℝ), Monotone π → (∀ i, π i ∈ Icc a b) →
      ∃ j₀ : Fin m, ‖RoughPath.germCoboundary Ξ
        (π ⟨j₀.1, by omega⟩, π ⟨j₀.1 + 1, by omega⟩, π ⟨j₀.1 + 2, by omega⟩)‖ ≤
        (1 / (m : ℝ) ^ θ) * M (π 0) (π (Fin.last (m + 1))))
    {m : ℕ} (hm : 1 ≤ m) {π : Fin (m + 1) → ℝ} (hmono : Monotone π) (hS : ∀ i, π i ∈ Icc a b) :
    ‖RoughPath.partitionGermSum Ξ π - Ξ (π 0, π (Fin.last m))‖ ≤
      (∑ n ∈ Finset.Ico 1 m, (1 : ℝ) / (n : ℝ) ^ θ) * M (π 0) (π (Fin.last m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [RoughPath.partitionGermSum_one]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      obtain ⟨j₀, hj₀⟩ := hstep m hm1 π hmono hS
      let π' : Fin (m + 1) → ℝ :=
        fun i ↦ if i.1 ≤ j₀.1 then π ⟨i.1, by omega⟩ else π ⟨i.1 + 1, by omega⟩
      have hmono' : Monotone π' := fun i k hik ↦ by
        dsimp [π']; split_ifs with hi hk hk
        · exact hmono hik
        · exact hmono (Fin.mk_le_mk.mpr (by simp only [Fin.le_def] at hik; omega))
        · exact absurd (le_trans (Fin.le_def.mp hik) hk) hi
        · exact hmono (Fin.mk_le_mk.mpr (by simp only [Fin.le_def] at hik; omega))
      have hih := ih hm1 hmono' (fun i ↦ by dsimp [π']; split_ifs <;> exact hS _)
      rw [show π' 0 = π 0 by simp [π'], show π' (Fin.last m) = π (Fin.last (m + 1)) by
        simp [π', show ¬ (m ≤ j₀.1) by omega, Fin.last]] at hih
      have hdiff := partitionGermSum_sub_delete Ξ π j₀
      change RoughPath.partitionGermSum Ξ π - RoughPath.partitionGermSum Ξ π' = _ at hdiff
      have hcob_step : ‖RoughPath.partitionGermSum Ξ π - RoughPath.partitionGermSum Ξ π'‖ ≤
          (1 / (m : ℝ) ^ θ) * M (π 0) (π (Fin.last (m + 1))) := by
        rw [hdiff, norm_neg]; exact hj₀
      exact (norm_sub_le_norm_sub_add_norm_sub _ (RoughPath.partitionGermSum Ξ π') _).trans
        ((add_le_add hcob_step hih).trans_eq (by rw [Finset.sum_Ico_succ_top hm1]; ring))

/-- Quantitative `ζ`-constant partition-deletion estimate: for any simplex control `ω` on
`Icc a b`, `θ > 1`, and germ `Ξ` with `‖δΞ(s, u, t)‖ ≤ K * ω(s, t)^θ`, every monotone
partition `π` of length `m ≥ 1` satisfies
`‖S(Ξ, π) - Ξ(π 0, π m)‖ ≤ K * 2^θ * (∑_{n=1}^{m-1} n^{-θ}) * ω(π 0, π m)^θ`. -/
theorem norm_partitionGermSum_sub_le_zeta {E : Type*} [NormedAddCommGroup E]
    {a b K θ : ℝ} {ω : ℝ × ℝ → ℝ} {Ξ : ℝ × ℝ → E}
    (hω : IsControlFunction ω (Icc a b)) (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b → s ≤ u → u ≤ t →
      ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ K * ω (s, t) ^ θ)
    {m : ℕ} (hm : 1 ≤ m) {π : Fin (m + 1) → ℝ} (hmono : Monotone π)
    (hS : ∀ i, π i ∈ Icc a b) :
    ‖RoughPath.partitionGermSum Ξ π - Ξ (π 0, π (Fin.last m))‖ ≤
      K * (2 : ℝ) ^ θ * (∑ n ∈ Finset.Ico 1 m, (1 : ℝ) / (n : ℝ) ^ θ) *
        ω (π 0, π (Fin.last m)) ^ θ := by
  let M : ℝ → ℝ → ℝ := fun s t ↦ K * (2 : ℝ) ^ θ * (max (ω (s, t)) 0) ^ θ
  have hstep : ∀ (k : ℕ), 1 ≤ k → ∀ (σ : Fin (k + 2) → ℝ), Monotone σ → (∀ i, σ i ∈ Icc a b) →
      ∃ j₀ : Fin k, ‖RoughPath.germCoboundary Ξ
        (σ ⟨j₀.1, by omega⟩, σ ⟨j₀.1 + 1, by omega⟩, σ ⟨j₀.1 + 2, by omega⟩)‖ ≤
        (1 / (k : ℝ) ^ θ) * M (σ 0) (σ (Fin.last (k + 1))) := by
    intro k hk σ hmono_σ hS_σ
    have havg : (∑ j : Fin k, ω (σ ⟨j.1, by omega⟩, σ ⟨j.1 + 2, by omega⟩)) ≤
        ∑ _j : Fin k, (2 / (k : ℝ)) * ω (σ 0, σ (Fin.last (k + 1))) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      exact (sum_skip_control_le_two_mul hω σ hmono_σ hS_σ).trans_eq (by field_simp)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) havg
    refine ⟨j₀, ?_⟩
    have hω_nn := hω.nonneg (hS_σ 0) (hS_σ (Fin.last (k + 1))) (hmono_σ (Fin.zero_le _))
    have hfj₀_nn := hω.nonneg (hS_σ ⟨j₀.1, by omega⟩) (hS_σ ⟨j₀.1 + 2, by omega⟩)
      (hmono_σ (Fin.mk_le_mk.mpr (by omega)))
    have hrpow := Real.rpow_le_rpow hfj₀_nn hj₀ (zero_lt_one.trans hθ).le
    rw [Real.mul_rpow (by positivity) hω_nn, Real.div_rpow zero_le_two (Nat.cast_nonneg k)] at hrpow
    have h1 := hcob (hS_σ ⟨j₀.1, by omega⟩) (hS_σ ⟨j₀.1 + 1, by omega⟩)
      (hS_σ ⟨j₀.1 + 2, by omega⟩) (hmono_σ (Fin.mk_le_mk.mpr (by omega)))
      (hmono_σ (Fin.mk_le_mk.mpr (by omega)))
    refine h1.trans ((mul_le_mul_of_nonneg_left hrpow hK).trans_eq ?_)
    dsimp [M]; rw [max_eq_left hω_nn]; ring
  have hω_nn := hω.nonneg (hS 0) (hS (Fin.last m)) (hmono (Fin.zero_le _))
  refine (norm_partitionGermSum_sub_zeta_of_step Ξ M hstep hm hmono hS).trans_eq ?_
  dsimp [M]; rw [max_eq_left hω_nn]; ring

/-- Quantitative `ζ`-constant estimate for `RoughPath.sewingMap` under a continuous simplex
control on `[a, b]`. -/
theorem norm_sewingMap_sub_le_zeta {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a b K θ : ℝ} {ω : ℝ × ℝ → ℝ} {Ξ : ℝ × ℝ → E}
    (hω : IsControlFunction ω (Icc a b)) (hcont : ContinuousOn ω (Icc a b ×ˢ Icc a b))
    (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b → s ≤ u → u ≤ t →
      ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ K * ω (s, t) ^ θ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖RoughPath.sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤
      K * (2 : ℝ) ^ θ * sewingZeta θ * ω (s, t) ^ θ := by
  let ω' : ℝ × ℝ → ℝ≥0 := fun st ↦ Real.toNNReal (ω st)
  have htend := RoughPath.tendsto_dyadicGermSum_sewingMap hω.isControlOn_toNNReal
    (continuous_real_toNNReal.comp_continuousOn hcont) hθ hK
    (fun u v w hu hv hw huv hvw ↦ by
      simpa only [ω', Real.coe_toNNReal _ (hω.nonneg hu hw (huv.trans hvw))] using
        hcob hu hv hw huv hvw) hs ht hst
  have hbound : ∀ n : ℕ, ‖RoughPath.dyadicGermSum n Ξ (s, t) - Ξ (s, t)‖ ≤
      K * (2 : ℝ) ^ θ * sewingZeta θ * ω (s, t) ^ θ := fun n ↦ by
    rw [RoughPath.dyadicGermSum_apply]
    have hpi := norm_partitionGermSum_sub_le_zeta hω hθ hK hcob
      (Nat.one_le_two_pow (n := n)) (RoughPath.monotone_dyadicInterpNode n hst)
      (fun k ↦ (Icc_subset_Icc hs.1 ht.2) (RoughPath.dyadicInterpNode_mem_Icc n hst k))
    rw [RoughPath.dyadicInterpNode_zero, RoughPath.dyadicInterpNode_last] at hpi
    have hzeta := partialSum_one_div_rpow_le_sewingZeta hθ (2 ^ n)
    exact hpi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hzeta (by positivity))
      (Real.rpow_nonneg (hω.nonneg hs ht hst) θ))
  exact le_of_tendsto (htend.sub tendsto_const_nhds).norm (Eventually.of_forall hbound)

/-- Uniqueness of any ordered-additive map within `O(ω^θ)` (`θ > 1`) of `Ξ` under a continuous
simplex control `ω` on `[a, b]`. -/
theorem gubinelli_sewing_unique_of_bigO {E : Type*} [NormedAddCommGroup E]
    {a b θ C₁ C₂ : ℝ} {ω : ℝ × ℝ → ℝ} {Ξ I₁ I₂ : ℝ × ℝ → E}
    (hω : IsControlFunction ω (Icc a b)) (hcont : ContinuousOn ω (Icc a b ×ˢ Icc a b))
    (hθ : 1 < θ)
    (hI₁ : RoughPath.IsOrderedAdditiveOn I₁ (Icc a b))
    (hI₂ : RoughPath.IsOrderedAdditiveOn I₂ (Icc a b))
    (hb₁ : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      ‖I₁ (s, t) - Ξ (s, t)‖ ≤ C₁ * ω (s, t) ^ θ)
    (hb₂ : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      ‖I₂ (s, t) - Ξ (s, t)‖ ≤ C₂ * ω (s, t) ^ θ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → I₁ (s, t) = I₂ (s, t) := by
  refine RoughPath.eq_of_isOrderedAdditiveOn_of_continuousOn_control (C₁ := C₁) (C₂ := C₂)
    (Ξ := Ξ) hω.isControlOn_toNNReal
    (continuous_real_toNNReal.comp_continuousOn hcont) hθ hI₁ hI₂ ?_ ?_
  · intro s t hs ht hst
    simpa only [Real.coe_toNNReal _ (hω.nonneg hs ht hst)] using hb₁ hs ht hst
  · intro s t hs ht hst
    simpa only [Real.coe_toNNReal _ (hω.nonneg hs ht hst)] using hb₂ hs ht hst

/-- Gubinelli's sewing lemma (existence, uniqueness, and quantitative `ζ`-constant estimate):
under a continuous simplex control `ω` on `[a, b]`, any germ `Ξ` with `‖δΞ(s, u, t)‖ ≤ K ω(s, t)^θ`
(`θ > 1`) admits a unique Chasles-additive map `I : ℝ × ℝ → E` supported on `[a, b]^2` satisfying
`‖I(s, t) - Ξ(s, t)‖ ≤ K * 2^θ * ζ(θ) * ω(s, t)^θ` on `a ≤ s ≤ t ≤ b`. -/
theorem gubinelli_sewing_existsUnique {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a b K θ : ℝ} {ω : ℝ × ℝ → ℝ} {Ξ : ℝ × ℝ → E}
    (hω : IsControlFunction ω (Icc a b)) (hcont : ContinuousOn ω (Icc a b ×ˢ Icc a b))
    (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b → s ≤ u → u ≤ t →
      ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ K * ω (s, t) ^ θ) :
    ∃! I : ℝ × ℝ → E,
      (∀ s t, (s ∉ Icc a b ∨ t ∉ Icc a b) → I (s, t) = 0) ∧
      RoughPath.IsChaslesAdditiveOn I (Icc a b) ∧
      (∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        ‖I (s, t) - Ξ (s, t)‖ ≤ K * (2 : ℝ) ^ θ * sewingZeta θ * ω (s, t) ^ θ) := by
  classical
  let ω' : ℝ × ℝ → ℝ≥0 := fun st ↦ Real.toNNReal (ω st)
  have hω' := hω.isControlOn_toNNReal
  have hcont' : ContinuousOn ω' (Icc a b ×ˢ Icc a b) :=
    continuous_real_toNNReal.comp_continuousOn hcont
  have hcob' : ∀ ⦃u v w : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → w ∈ Icc a b → u ≤ v → v ≤ w →
      ‖RoughPath.germCoboundary Ξ (u, v, w)‖ ≤ K * (ω' (u, w) : ℝ) ^ θ :=
    fun u v w hu hv hw huv hvw ↦ by
      simpa only [ω', Real.coe_toNNReal _ (hω.nonneg hu hw (huv.trans hvw))] using
        hcob hu hv hw huv hvw
  let I₀ : ℝ × ℝ → E :=
    fun st ↦ if st.1 ∈ Icc a b ∧ st.2 ∈ Icc a b then RoughPath.sewingMap Ξ st else 0
  have hI₀_mem : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b →
      I₀ (u, v) = RoughPath.sewingMap Ξ (u, v) := fun u v hu hv ↦ by
    simp only [I₀, hu, hv, and_self, ↓reduceIte]
  refine ⟨I₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s t hst; simp only [I₀]; split_ifs with h
    · exact absurd h (fun h' ↦ hst.elim (· h'.1) (· h'.2))
    · rfl
  · intro s u t hs hu ht
    rw [hI₀_mem hs ht, hI₀_mem hs hu, hI₀_mem hu ht]
    exact RoughPath.isChaslesAdditiveOn_sewingMap hω' hcont' hθ hK hcob' hs hu ht
  · intro s t hs ht hst
    rw [hI₀_mem hs ht]
    exact norm_sewingMap_sub_le_zeta hω hcont hθ hK hcob hs ht hst
  · rintro J ⟨hJ_out, hJ_add, hJ_bd⟩
    ext ⟨s, t⟩
    by_cases hst : s ∈ Icc a b ∧ t ∈ Icc a b
    · have hI₀_ord : RoughPath.IsOrderedAdditiveOn I₀ (Icc a b) :=
        fun u v w hu hv hw _ _ ↦ by
          rw [hI₀_mem hu hw, hI₀_mem hu hv, hI₀_mem hv hw]
          exact RoughPath.isChaslesAdditiveOn_sewingMap hω' hcont' hθ hK hcob' hu hv hw
      have heq_le := gubinelli_sewing_unique_of_bigO hω hcont hθ hJ_add.isOrderedAdditiveOn hI₀_ord
        hJ_bd (fun u v hu hv huv ↦ by
          rw [hI₀_mem hu hv]; exact norm_sewingMap_sub_le_zeta hω hcont hθ hK hcob hu hv huv)
      rcases le_or_gt s t with hle | hlt
      · exact heq_le hst.1 hst.2 hle
      · have hI₀_swap : I₀ (s, t) = -I₀ (t, s) := by
          have hch := RoughPath.isChaslesAdditiveOn_sewingMap hω' hcont' hθ hK hcob'
          rw [hI₀_mem hst.1 hst.2, hI₀_mem hst.2 hst.1]
          exact hch.swap_eq_neg hst.2 hst.1
        rw [hJ_add.swap_eq_neg hst.2 hst.1, hI₀_swap, heq_le hst.2 hst.1 hlt.le]
    · simp only [I₀, hst, ↓reduceIte, hJ_out s t (by tauto)]

/-- Non-degenerate sewing witness: `Ξ(s, t) = (t - s) + (t - s)^2` has coboundary
`2 (u - s)(t - u)` and sews uniquely on `[0, 1]` to
`RoughPath.sewingMap Ξ (0, 1) = 1 ≠ Ξ (0, 1)`. -/
theorem exists_gubinelli_sewing_nontrivial :
    ∃ (Ξ : ℝ × ℝ → ℝ),
      (∀ ⦃s u t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        s ≤ u → u ≤ t →
        ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ 2 * max (t - s) 0 ^ (2 : ℝ)) ∧
      RoughPath.sewingMap Ξ (0, 1) = 1 ∧ Ξ (0, 1) ≠ RoughPath.sewingMap Ξ (0, 1) := by
  let Ξ : ℝ × ℝ → ℝ := fun st ↦ (st.2 - st.1) + (st.2 - st.1) ^ 2
  let ω : ℝ × ℝ → ℝ := fun st ↦ max (st.2 - st.1) 0
  have hω := isControlFunction_timeSub (Icc (0 : ℝ) 1)
  have hcont : ContinuousOn ω (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((continuous_snd.sub continuous_fst).max continuous_const).continuousOn
  have hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ 2 * ω (s, t) ^ (2 : ℝ) := by
    intro s u t _ _ _ hsu hut
    have hc : RoughPath.germCoboundary Ξ (s, u, t) = 2 * ((u - s) * (t - u)) := by
      rw [RoughPath.germCoboundary_apply]; dsimp [Ξ]; ring
    rw [hc, Real.norm_eq_abs, abs_mul, abs_of_nonneg two_pos.le, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hsu), abs_of_nonneg (sub_nonneg.mpr hut)]
    dsimp [ω]; rw [max_eq_left (sub_nonneg.mpr (hsu.trans hut)), Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hut) (sub_nonneg.mpr (hsu.trans hut)))
      two_pos.le
  let I₁ : ℝ × ℝ → ℝ := fun st ↦ st.2 - st.1
  have hI₁ : RoughPath.IsOrderedAdditiveOn I₁ (Icc (0 : ℝ) 1) := fun _ _ _ _ _ _ _ _ ↦ by
    dsimp [I₁]; ring
  have hb₁ : ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      ‖I₁ (s, t) - Ξ (s, t)‖ ≤ 1 * ω (s, t) ^ (2 : ℝ) := fun s t _ _ hst ↦ by
    have hdiff : I₁ (s, t) - Ξ (s, t) = -(t - s) ^ 2 := by dsimp [I₁, Ξ]; ring
    rw [hdiff, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
    dsimp [ω]; rw [max_eq_left (sub_nonneg.mpr hst), one_mul]; simp
  have hI₂ : RoughPath.IsOrderedAdditiveOn (RoughPath.sewingMap Ξ) (Icc (0 : ℝ) 1) :=
    RoughPath.isOrderedAdditiveOn_sewingMap hω.isControlOn_toNNReal
      (continuous_real_toNNReal.comp_continuousOn hcont)
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 2)
      fun s u t hs hu ht hsu hut ↦ by
        simpa only [Real.coe_toNNReal _ (hω.nonneg hs ht (hsu.trans hut))] using
          hcob hs hu ht hsu hut
  have hb₂ : ∀ ⦃s t : ℝ⦄, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      ‖RoughPath.sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤
        (2 * (2 : ℝ) ^ (2 : ℝ) * sewingZeta 2) * ω (s, t) ^ (2 : ℝ) :=
    fun s t hs ht hst ↦
      norm_sewingMap_sub_le_zeta hω hcont (by norm_num) (by norm_num) hcob hs ht hst
  have heq := gubinelli_sewing_unique_of_bigO hω hcont (by norm_num) hI₁ hI₂ hb₁ hb₂
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  refine ⟨Ξ, hcob, ?_, ?_⟩
  · simpa [I₁] using heq.symm
  · rw [← heq]; dsimp [Ξ, I₁]; norm_num

end

/-! ### 4. Young $p$-variation integral: Loewner–Love bound, bilinear continuity, and IBP -/

section

/-- Young integral increment $\int_s^t Y\,\mathrm{d}X$ defined canonically via
`RoughPath.youngIntegral`. -/
noncomputable abbrev youngIntegral {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) : F :=
  RoughPath.youngIntegral Y X st

private lemma young_partition_step_pVar {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hY : HasFinitePVariationOn q Y (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {m : ℕ} (hm : 1 ≤ m) {π : Fin (m + 2) → ℝ} (hmono : Monotone π) (hS : ∀ i, π i ∈ Icc a b) :
    ∃ j₀ : Fin m,
      ‖RoughPath.germCoboundary (RoughPath.youngGerm Y X)
        (π ⟨j₀.1, by omega⟩, π ⟨j₀.1 + 1, by omega⟩, π ⟨j₀.1 + 2, by omega⟩)‖ ≤
      (1 : ℝ) / (m : ℝ) ^ (1 / p + 1 / q) *
        pVariationSeminorm q Y (Icc (π 0) (π (Fin.last (m + 1)))) *
        pVariationSeminorm p X (Icc (π 0) (π (Fin.last (m + 1)))) := by
  let s := π 0; let t := π (Fin.last (m + 1))
  let VY := pVariationSeminorm q Y (Icc s t); let VX := pVariationSeminorm p X (Icc s t)
  have hVY0 := pVariationSeminorm_nonneg q Y (Icc s t)
  have hVX0 := pVariationSeminorm_nonneg p X (Icc s t)
  have hYst := hY.mono (Icc_subset_Icc (hS 0).1 (hS (Fin.last (m + 1))).2)
  have hXst := hX.mono (Icc_subset_Icc (hS 0).1 (hS (Fin.last (m + 1))).2)
  by_cases hVY_zero : VY = 0
  · refine ⟨⟨0, hm⟩, ?_⟩
    have heq : Y (π ⟨0 + 1, by omega⟩) = Y (π ⟨0, by omega⟩) := by
      rw [← dist_eq_zero]
      exact le_antisymm ((hYst.dist_le_pVariationSeminorm hq
        ⟨hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩
        ⟨hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩).trans hVY_zero.le) dist_nonneg
    rw [RoughPath.germCoboundary_youngGerm, heq, sub_self, zero_apply, neg_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hVY0) hVX0
  · by_cases hVX_zero : VX = 0
    · refine ⟨⟨0, hm⟩, ?_⟩
      have heq : X (π ⟨0 + 2, by omega⟩) = X (π ⟨0 + 1, by omega⟩) := by
        rw [← dist_eq_zero]
        exact le_antisymm ((hXst.dist_le_pVariationSeminorm hp
          ⟨hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩
          ⟨hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩).trans hVX_zero.le) dist_nonneg
      rw [RoughPath.germCoboundary_youngGerm, heq, sub_self, map_zero, neg_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hVY0) hVX0
    · have hVY_pos := lt_of_le_of_ne hVY0 (Ne.symm hVY_zero)
      have hVX_pos := lt_of_le_of_ne hVX0 (Ne.symm hVX_zero)
      let θ := 1 / p + 1 / q; let α := (1 / q) / θ; let β := (1 / p) / θ
      have hθ : 0 < θ := lt_trans zero_lt_one hpq
      have hα0 : 0 ≤ α := by positivity
      have hβ0 : 0 ≤ β := by positivity
      have hαβ : α + β = 1 := by dsimp [α, β, θ]; field_simp; ring
      let u : Fin m → ℝ := fun j ↦
        (pVariationSeminorm q Y (Icc (π ⟨j.1, by omega⟩) (π ⟨j.1 + 1, by omega⟩)) / VY) ^ q
      let v : Fin m → ℝ := fun j ↦
        (pVariationSeminorm p X (Icc (π ⟨j.1 + 1, by omega⟩) (π ⟨j.1 + 2, by omega⟩)) / VX) ^ p
      have hu_nn : ∀ j, 0 ≤ u j := fun _ ↦ Real.rpow_nonneg
        (div_nonneg (pVariationSeminorm_nonneg _ _ _) hVY0) q
      have hv_nn : ∀ j, 0 ≤ v j := fun _ ↦ Real.rpow_nonneg
        (div_nonneg (pVariationSeminorm_nonneg _ _ _) hVX0) p
      have hsum_u : ∑ j : Fin m, u j ≤ 1 := by
        have hchain := pVariationSeminorm_rpow_sum_le hq hYst
          (u := fun i : Fin (m + 1) ↦ π ⟨i.1, by omega⟩)
          (fun _ _ hij ↦ hmono hij) (fun _ ↦ ⟨hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩)
        rw [show ∑ j : Fin m, u j = (∑ j : Fin m, pVariationSeminorm q Y
              (Icc (π ⟨j.1, by omega⟩) (π ⟨j.1 + 1, by omega⟩)) ^ q) / VY ^ q by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [u, VY]; rw [Real.div_rpow (pVariationSeminorm_nonneg _ _ _) hVY0],
          div_le_one (Real.rpow_pos_of_pos hVY_pos q)]
        simpa [VY, s, t] using hchain
      have hsum_v : ∑ j : Fin m, v j ≤ 1 := by
        have hchain := pVariationSeminorm_rpow_sum_le hp hXst
          (u := fun i : Fin (m + 1) ↦ π ⟨i.1 + 1, by omega⟩)
          (fun _ _ hij ↦ hmono (Fin.mk_le_mk.mpr (by simp only [Fin.le_def] at hij; omega)))
          (fun _ ↦ ⟨hmono (Fin.zero_le _), hmono (Fin.le_last _)⟩)
        rw [show ∑ j : Fin m, v j = (∑ j : Fin m, pVariationSeminorm p X
              (Icc (π ⟨j.1 + 1, by omega⟩) (π ⟨j.1 + 2, by omega⟩)) ^ p) / VX ^ p by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [v, VX]; rw [Real.div_rpow (pVariationSeminorm_nonneg _ _ _) hVX0],
          div_le_one (Real.rpow_pos_of_pos hVX_pos p)]
        simpa [VX, s, t] using hchain
      let w : Fin m → ℝ := fun j ↦ u j ^ α * v j ^ β
      have hsum_w : ∑ j : Fin m, w j ≤ 1 := calc
        ∑ j : Fin m, w j ≤ ∑ j : Fin m, (α * u j + β * v j) := Finset.sum_le_sum fun j _ ↦
          Real.geom_mean_le_arith_mean2_weighted hα0 hβ0 (hu_nn j) (hv_nn j) hαβ
        _ = α * (∑ j : Fin m, u j) + β * (∑ j : Fin m, v j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hsum_u hα0)
          (mul_le_mul_of_nonneg_left hsum_v hβ0)
        _ = 1 := by linarith
      have havg : ∑ j : Fin m, w j ≤ ∑ _j : Fin m, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        exact hsum_w.trans_eq (by field_simp)
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_le_of_sum_le
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) havg
      refine ⟨j₀, ?_⟩
      have hw_rpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hu_nn j₀) _)
        (Real.rpow_nonneg (hv_nn j₀) _)) hj₀ hθ.le
      have hw_eq : (w j₀) ^ θ =
          (pVariationSeminorm q Y (Icc (π ⟨j₀.1, by omega⟩) (π ⟨j₀.1 + 1, by omega⟩)) / VY) *
          (pVariationSeminorm p X
            (Icc (π ⟨j₀.1 + 1, by omega⟩) (π ⟨j₀.1 + 2, by omega⟩)) / VX) := by
        have hqα : q * (α * θ) = 1 := by dsimp [α]; field_simp
        have hpβ : p * (β * θ) = 1 := by dsimp [β]; field_simp
        change ((u j₀ ^ α * v j₀ ^ β) ^ θ) = _
        rw [Real.mul_rpow (Real.rpow_nonneg (hu_nn j₀) _) (Real.rpow_nonneg (hv_nn j₀) _),
          ← Real.rpow_mul (hu_nn j₀), ← Real.rpow_mul (hv_nn j₀),
          ← Real.rpow_mul (div_nonneg (pVariationSeminorm_nonneg _ _ _) hVY0),
          ← Real.rpow_mul (div_nonneg (pVariationSeminorm_nonneg _ _ _) hVX0),
          hqα, hpβ, Real.rpow_one, Real.rpow_one]
      have hY_inc : ‖Y (π ⟨j₀.1 + 1, by omega⟩) - Y (π ⟨j₀.1, by omega⟩)‖ ≤
          pVariationSeminorm q Y (Icc (π ⟨j₀.1, by omega⟩) (π ⟨j₀.1 + 1, by omega⟩)) := by
        rw [← dist_eq_norm]
        exact (hY.mono (Icc_subset_Icc (hS _).1 (hS _).2)).dist_le_pVariationSeminorm
          hq (right_mem_Icc.mpr (hmono (Fin.mk_le_mk.mpr (by omega))))
          (left_mem_Icc.mpr (hmono (Fin.mk_le_mk.mpr (by omega))))
      have hX_inc : ‖X (π ⟨j₀.1 + 2, by omega⟩) - X (π ⟨j₀.1 + 1, by omega⟩)‖ ≤
          pVariationSeminorm p X (Icc (π ⟨j₀.1 + 1, by omega⟩) (π ⟨j₀.1 + 2, by omega⟩)) := by
        rw [← dist_eq_norm]
        exact (hX.mono (Icc_subset_Icc (hS _).1 (hS _).2)).dist_le_pVariationSeminorm
          hp (right_mem_Icc.mpr (hmono (Fin.mk_le_mk.mpr (by omega))))
          (left_mem_Icc.mpr (hmono (Fin.mk_le_mk.mpr (by omega))))
      rw [RoughPath.germCoboundary_youngGerm, norm_neg]
      calc ‖(Y (π ⟨j₀.1 + 1, by omega⟩) - Y (π ⟨j₀.1, by omega⟩))
              (X (π ⟨j₀.1 + 2, by omega⟩) - X (π ⟨j₀.1 + 1, by omega⟩))‖
          ≤ ‖Y (π ⟨j₀.1 + 1, by omega⟩) - Y (π ⟨j₀.1, by omega⟩)‖ *
              ‖X (π ⟨j₀.1 + 2, by omega⟩) - X (π ⟨j₀.1 + 1, by omega⟩)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ pVariationSeminorm q Y (Icc (π ⟨j₀.1, by omega⟩) (π ⟨j₀.1 + 1, by omega⟩)) *
              pVariationSeminorm p X (Icc (π ⟨j₀.1 + 1, by omega⟩) (π ⟨j₀.1 + 2, by omega⟩)) :=
              mul_le_mul hY_inc hX_inc (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _)
        _ = (w j₀) ^ θ * VY * VX := by rw [hw_eq]; field_simp
        _ ≤ ((1 : ℝ) / (m : ℝ)) ^ θ * VY * VX :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_rpow hVY0) hVX0
        _ = (1 : ℝ) / (m : ℝ) ^ θ * VY * VX := by
            rw [Real.div_rpow zero_le_one (Nat.cast_nonneg m), Real.one_rpow]

/-- **Young–Loewner–Love inequality**: for `0 < p, q` with `1 / p + 1 / q > 1` and continuous
paths `Y` (`q`-variation) and `X` (`p`-variation) on `[a, b]`,
`‖∫_s^t Y dX - Y s (X t - X s)‖ ≤ ζ(1 / p + 1 / q) * ‖Y‖_{q-var;[s,t]} * ‖X‖_{p-var;[s,t]}`. -/
theorem youngIntegral_loewnerLove_bound {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ ≤
      sewingZeta (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t) *
        pVariationSeminorm p X (Icc s t) := by
  have htend : Tendsto (fun n : ℕ ↦
      RoughPath.partitionGermSum (RoughPath.youngGerm Y X) (RoughPath.dyadicInterpNode n s t))
      atTop (𝓝 (youngIntegral Y X (s, t))) := by
    refine RoughPath.tendsto_partitionGermSum_youngIntegral_of_pVar hp hq hpq hcontY hY hcontX hX
      hs ht hst (fun n ↦ RoughPath.monotone_dyadicInterpNode n hst)
      (fun n ↦ RoughPath.dyadicInterpNode_zero n s t)
      (fun n ↦ RoughPath.dyadicInterpNode_last n s t) fun δ hδ ↦ ?_
    rcases le_or_gt (t - s) 0 with hts0 | hts_pos
    · exact eventually_atTop.mpr ⟨0, fun n _ _ ↦ by
        rw [RoughPath.dyadicInterpNode_succ_sub_castSucc]
        exact (div_nonpos_of_nonpos_of_nonneg hts0 (by positivity)).trans hδ.le⟩
    · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hδ hts_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine eventually_atTop.mpr ⟨M, fun n hn _ ↦ ?_⟩
      have hlt := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hM
      rw [div_pow, one_pow, one_div] at hlt
      rw [RoughPath.dyadicInterpNode_succ_sub_castSucc, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hlt.le hts_pos.le).trans_eq (mul_div_cancel₀ δ hts_pos.ne')
  let M : ℝ → ℝ → ℝ := fun u v ↦ pVariationSeminorm q Y (Icc u v) * pVariationSeminorm p X (Icc u v)
  have hbound : ∀ n : ℕ, ‖RoughPath.partitionGermSum (RoughPath.youngGerm Y X)
        (RoughPath.dyadicInterpNode n s t) - Y s (X t - X s)‖ ≤
      sewingZeta (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t) *
        pVariationSeminorm p X (Icc s t) := fun n ↦ by
    have hpi := norm_partitionGermSum_sub_zeta_of_step (RoughPath.youngGerm Y X) M
      (fun k hk π hmono hS ↦ by
        simpa only [M, mul_assoc] using young_partition_step_pVar hp hq hpq hY hX hk hmono hS)
      (Nat.one_le_two_pow (n := n)) (RoughPath.monotone_dyadicInterpNode n hst)
      (fun k ↦ (Icc_subset_Icc hs.1 ht.2) (RoughPath.dyadicInterpNode_mem_Icc n hst k))
    rw [RoughPath.dyadicInterpNode_zero, RoughPath.dyadicInterpNode_last,
      RoughPath.youngGerm_apply] at hpi
    refine hpi.trans ?_; dsimp [M]; rw [← mul_assoc]
    gcongr; exacts [pVariationSeminorm_nonneg _ _ _, pVariationSeminorm_nonneg _ _ _,
      partialSum_one_div_rpow_le_sewingZeta hpq (2 ^ n)]
  exact le_of_tendsto (htend.sub tendsto_const_nhds).norm (Eventually.of_forall hbound)

/-- Sharp total Young integral estimate with the `sewingZeta (1 / p + 1 / q)` constant. -/
theorem youngIntegral_loewnerLove_total_bound {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t)‖ ≤
      (‖Y s‖ + sewingZeta (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t)) *
        pVariationSeminorm p X (Icc s t) := by
  have hX_inc : ‖X t - X s‖ ≤ pVariationSeminorm p X (Icc s t) := by
    rw [← dist_eq_norm]; exact (hX.mono (Icc_subset_Icc hs.1 ht.2)).dist_le_pVariationSeminorm hp
      (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
  have hgerm := ((Y s).le_opNorm _).trans (mul_le_mul_of_nonneg_left hX_inc (norm_nonneg _))
  have hrem := youngIntegral_loewnerLove_bound hp hq hpq hcontY hY hcontX hX hs ht hst
  calc ‖youngIntegral Y X (s, t)‖
      = ‖Y s (X t - X s) + (youngIntegral Y X (s, t) - Y s (X t - X s))‖ := by congr 1; abel
    _ ≤ ‖Y s (X t - X s)‖ + ‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hgerm hrem
    _ = _ := by ring

private lemma youngGerm_add_right {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Y : ℝ → V →L[ℝ] F) (X₁ X₂ : ℝ → V) :
    RoughPath.youngGerm Y (X₁ + X₂) = RoughPath.youngGerm Y X₁ + RoughPath.youngGerm Y X₂ := by
  ext ⟨s, t⟩; simp [RoughPath.youngGerm_apply, sub_add_sub_comm]

private lemma youngGerm_smul_right {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) :
    RoughPath.youngGerm Y (c • X) = c • RoughPath.youngGerm Y X := by
  ext ⟨s, t⟩; simp [RoughPath.youngGerm_apply, smul_sub]

/-- Additivity of `youngIntegral` in the integrator path `X` in the `p`-variation Young regime. -/
theorem youngIntegral_add_right_of_pVar {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {X₁ X₂ : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX₁ : ContinuousOn X₁ (Icc a b)) (hX₁ : HasFinitePVariationOn p X₁ (Icc a b))
    (hcontX₂ : ContinuousOn X₂ (Icc a b)) (hX₂ : HasFinitePVariationOn p X₂ (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral Y (X₁ + X₂) (s, t) = youngIntegral Y X₁ (s, t) + youngIntegral Y X₂ (s, t) := by
  have hcont₁₂ := hcontX₁.add hcontX₂; have hX₁₂ := hasFinitePVariationOn_add_pos hp hX₁ hX₂
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      youngIntegral Y (X₁ + X₂) (u, v) =
        youngIntegral Y X₁ (u, v) + youngIntegral Y X₂ (u, v) := fun u v hu hv huv ↦ by
    have htend : ∀ (Z : ℝ → V), ContinuousOn Z (Icc a b) → HasFinitePVariationOn p Z (Icc a b) →
        Tendsto (fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y Z) (u, v))
          atTop (𝓝 (youngIntegral Y Z (u, v))) := fun Z hcZ hZ ↦
      RoughPath.tendsto_dyadicGermSum_sewingMap (RoughPath.isControlOn_youngVarControl hp hq hY hZ)
        (RoughPath.continuousOn_youngVarControl hp hq hcontY hY hcZ hZ)
        hpq zero_le_one (RoughPath.norm_germCoboundary_youngGerm_le_pVar hp hq hY hZ) hu hv huv
    have hsum : (fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y (X₁ + X₂)) (u, v)) =
        fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y X₁) (u, v) +
          RoughPath.dyadicGermSum n (RoughPath.youngGerm Y X₂) (u, v) := by
      funext n; rw [youngGerm_add_right, RoughPath.dyadicGermSum_add]
    exact tendsto_nhds_unique (htend _ hcont₁₂ hX₁₂)
      (by simpa [hsum] using (htend _ hcontX₁ hX₁).add (htend _ hcontX₂ hX₂))
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · change RoughPath.youngIntegral Y (X₁ + X₂) (s, t) =
      RoughPath.youngIntegral Y X₁ (s, t) + RoughPath.youngIntegral Y X₂ (s, t)
    rw [RoughPath.youngIntegral_swap_of_pVar hp hq hpq hcontY hY hcont₁₂ hX₁₂ ht hs,
      RoughPath.youngIntegral_swap_of_pVar hp hq hpq hcontY hY hcontX₁ hX₁ ht hs,
      RoughPath.youngIntegral_swap_of_pVar hp hq hpq hcontY hY hcontX₂ hX₂ ht hs]
    change -youngIntegral Y (X₁ + X₂) (t, s) =
      -(youngIntegral Y X₁ (t, s)) + -youngIntegral Y X₂ (t, s)
    rw [hle ht hs hts.le, neg_add]

/-- Scalar homogeneity of `youngIntegral` in the integrator path `X`. -/
theorem youngIntegral_smul_right_of_pVar {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q) (c : ℝ)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral Y (c • X) (s, t) = c • youngIntegral Y X (s, t) := by
  have hcont_c : ContinuousOn (c • X) (Icc a b) := continuousOn_const.smul hcontX
  have hX_c := hX.const_smul hp.le c
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      youngIntegral Y (c • X) (u, v) = c • youngIntegral Y X (u, v) := fun u v hu hv huv ↦ by
    have htend : ∀ (Z : ℝ → V), ContinuousOn Z (Icc a b) → HasFinitePVariationOn p Z (Icc a b) →
        Tendsto (fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y Z) (u, v))
          atTop (𝓝 (youngIntegral Y Z (u, v))) := fun Z hcZ hZ ↦
      RoughPath.tendsto_dyadicGermSum_sewingMap (RoughPath.isControlOn_youngVarControl hp hq hY hZ)
        (RoughPath.continuousOn_youngVarControl hp hq hcontY hY hcZ hZ)
        hpq zero_le_one (RoughPath.norm_germCoboundary_youngGerm_le_pVar hp hq hY hZ) hu hv huv
    have hsm : (fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y (c • X)) (u, v)) =
        fun n ↦ c • RoughPath.dyadicGermSum n (RoughPath.youngGerm Y X) (u, v) := by
      funext n; rw [youngGerm_smul_right, RoughPath.dyadicGermSum_smul]
    exact tendsto_nhds_unique (htend _ hcont_c hX_c)
      (by simpa only [hsm] using tendsto_const_nhds.smul (htend _ hcontX hX))
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · change RoughPath.youngIntegral Y (c • X) (s, t) = c • RoughPath.youngIntegral Y X (s, t)
    rw [RoughPath.youngIntegral_swap_of_pVar hp hq hpq hcontY hY hcont_c hX_c ht hs,
      RoughPath.youngIntegral_swap_of_pVar hp hq hpq hcontY hY hcontX hX ht hs]
    change -youngIntegral Y (c • X) (t, s) = c • -youngIntegral Y X (t, s)
    rw [hle ht hs hts.le, smul_neg]

/-- Subtraction linearity of `youngIntegral` in the integrator path `X`. -/
theorem youngIntegral_sub_right_of_pVar {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    {Y : ℝ → V →L[ℝ] F} {X₁ X₂ : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX₁ : ContinuousOn X₁ (Icc a b)) (hX₁ : HasFinitePVariationOn p X₁ (Icc a b))
    (hcontX₂ : ContinuousOn X₂ (Icc a b)) (hX₂ : HasFinitePVariationOn p X₂ (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral Y (X₁ - X₂) (s, t) = youngIntegral Y X₁ (s, t) - youngIntegral Y X₂ (s, t) := by
  have heq : X₁ - X₂ = X₁ + (-1 : ℝ) • X₂ := by ext r; simp [sub_eq_add_neg]
  rw [heq, youngIntegral_add_right_of_pVar hp hq hpq hcontY hY hcontX₁ hX₁
      (hcontX₂.const_smul (-1 : ℝ)) (hX₂.const_smul hp.le (-1 : ℝ)) hs ht,
    youngIntegral_smul_right_of_pVar hp hq hpq (-1 : ℝ) hcontY hY hcontX₂ hX₂ hs ht,
    neg_one_smul, sub_eq_add_neg]

/-- Bilinear stability bound for Young's integral under a continuous bilinear map
`B : E₁ →L[ℝ] E₂ →L[ℝ] F`. -/
theorem youngIntegral_bilinear_sub_le {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {f₁ f₂ : ℝ → E₁} {g₁ g₂ : ℝ → E₂} {a b : ℝ}
    (hcf₁ : ContinuousOn f₁ (Icc a b)) (hf₁ : HasFinitePVariationOn q f₁ (Icc a b))
    (hcf₂ : ContinuousOn f₂ (Icc a b)) (hf₂ : HasFinitePVariationOn q f₂ (Icc a b))
    (hcg₁ : ContinuousOn g₁ (Icc a b)) (hg₁ : HasFinitePVariationOn p g₁ (Icc a b))
    (hcg₂ : ContinuousOn g₂ (Icc a b)) (hg₂ : HasFinitePVariationOn p g₂ (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖youngIntegral (B ∘ f₁) g₁ (s, t) - youngIntegral (B ∘ f₂) g₂ (s, t)‖ ≤
      ‖B‖ * (‖f₁ s - f₂ s‖ +
        sewingZeta (1 / p + 1 / q) * pVariationSeminorm q (f₁ - f₂) (Icc s t)) *
        pVariationSeminorm p g₁ (Icc s t) +
      ‖B‖ * (‖f₂ s‖ + sewingZeta (1 / p + 1 / q) * pVariationSeminorm q f₂ (Icc s t)) *
        pVariationSeminorm p (g₁ - g₂) (Icc s t) := by
  have hf₁₂ : HasFinitePVariationOn q (f₁ - f₂) (Icc a b) :=
    (show f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ by ext r; simp [sub_eq_add_neg]) ▸
      hasFinitePVariationOn_add_pos hq hf₁ (hf₂.const_smul hq.le (-1 : ℝ))
  have hg₁₂ : HasFinitePVariationOn p (g₁ - g₂) (Icc a b) :=
    (show g₁ - g₂ = g₁ + (-1 : ℝ) • g₂ by ext r; simp [sub_eq_add_neg]) ▸
      hasFinitePVariationOn_add_pos hp hg₁ (hg₂.const_smul hp.le (-1 : ℝ))
  have hcBf₂ := B.continuous.comp_continuousOn hcf₂
  have hcBf₁₂ := B.continuous.comp_continuousOn (hcf₁.sub hcf₂)
  have hBf₂ := B.hasFinitePVariationOn_comp hq.le hf₂
  have hBf₁₂ := B.hasFinitePVariationOn_comp hq.le hf₁₂
  have hsplit_fun : (B ∘ f₁) = (B ∘ (f₁ - f₂)) + (B ∘ f₂) := by
    funext r; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, map_sub]; abel
  have hsplit1 : youngIntegral (B ∘ f₁) g₁ (s, t) - youngIntegral (B ∘ f₂) g₁ (s, t) =
      youngIntegral (B ∘ (f₁ - f₂)) g₁ (s, t) := by
    change RoughPath.youngIntegral (B ∘ f₁) g₁ (s, t) - RoughPath.youngIntegral (B ∘ f₂) g₁ (s, t) =
      RoughPath.youngIntegral (B ∘ (f₁ - f₂)) g₁ (s, t)
    rw [hsplit_fun, RoughPath.youngIntegral_add_left_of_pVar hp hq hpq hcBf₁₂ hBf₁₂ hcBf₂ hBf₂
      hcg₁ hg₁ hs ht]; abel
  have hsplit2 : youngIntegral (B ∘ f₂) g₁ (s, t) - youngIntegral (B ∘ f₂) g₂ (s, t) =
      youngIntegral (B ∘ f₂) (g₁ - g₂) (s, t) :=
    (youngIntegral_sub_right_of_pVar hp hq hpq hcBf₂ hBf₂ hcg₁ hg₁ hcg₂ hg₂ hs ht).symm
  have hb1 := youngIntegral_loewnerLove_total_bound hp hq hpq hcBf₁₂ hBf₁₂ hcg₁ hg₁ hs ht hst
  have hb2 := youngIntegral_loewnerLove_total_bound hp hq hpq hcBf₂ hBf₂
    (hcg₁.sub hcg₂) hg₁₂ hs ht hst
  have hzeta0 := sewingZeta_nonneg (1 / p + 1 / q)
  have hterm1 : ‖youngIntegral (B ∘ (f₁ - f₂)) g₁ (s, t)‖ ≤
      ‖B‖ * (‖f₁ s - f₂ s‖ +
        sewingZeta (1 / p + 1 / q) * pVariationSeminorm q (f₁ - f₂) (Icc s t)) *
        pVariationSeminorm p g₁ (Icc s t) := by
    refine hb1.trans (mul_le_mul_of_nonneg_right ?_ (pVariationSeminorm_nonneg _ _ _))
    have hn1 : ‖(B ∘ (f₁ - f₂)) s‖ ≤ ‖B‖ * ‖f₁ s - f₂ s‖ := B.le_opNorm _
    linarith [mul_le_mul_of_nonneg_left
      (B.pVariationSeminorm_comp_le hq (hf₁₂.mono (Icc_subset_Icc hs.1 ht.2))) hzeta0]
  have hterm2 : ‖youngIntegral (B ∘ f₂) (g₁ - g₂) (s, t)‖ ≤
      ‖B‖ * (‖f₂ s‖ + sewingZeta (1 / p + 1 / q) * pVariationSeminorm q f₂ (Icc s t)) *
        pVariationSeminorm p (g₁ - g₂) (Icc s t) := by
    refine hb2.trans (mul_le_mul_of_nonneg_right ?_ (pVariationSeminorm_nonneg _ _ _))
    have hn2 : ‖(B ∘ f₂) s‖ ≤ ‖B‖ * ‖f₂ s‖ := B.le_opNorm _
    linarith [mul_le_mul_of_nonneg_left
      (B.pVariationSeminorm_comp_le hq (hf₂.mono (Icc_subset_Icc hs.1 ht.2))) hzeta0]
  rw [show youngIntegral (B ∘ f₁) g₁ (s, t) - youngIntegral (B ∘ f₂) g₂ (s, t) =
    youngIntegral (B ∘ (f₁ - f₂)) g₁ (s, t) + youngIntegral (B ∘ f₂) (g₁ - g₂) (s, t) by
      rw [← hsplit1, ← hsplit2]; abel]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Continuity of the Young integral in `(f, g)` under `q`-variation / endpoint convergence of
`f_n → f` and `p`-variation convergence of `g_n → g`. -/
theorem tendsto_youngIntegral_bilinear {ι : Type*} {l : Filter ι}
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F)
    {fn : ι → ℝ → E₁} {f : ℝ → E₁} {gn : ι → ℝ → E₂} {g : ℝ → E₂} {a b : ℝ}
    (hcfn : ∀ k, ContinuousOn (fn k) (Icc a b))
    (hfn : ∀ k, HasFinitePVariationOn q (fn k) (Icc a b))
    (hcf : ContinuousOn f (Icc a b)) (hf : HasFinitePVariationOn q f (Icc a b))
    (hcgn : ∀ k, ContinuousOn (gn k) (Icc a b))
    (hgn : ∀ k, HasFinitePVariationOn p (gn k) (Icc a b))
    (hcg : ContinuousOn g (Icc a b)) (hg : HasFinitePVariationOn p g (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hfs : Tendsto (fun k ↦ fn k s) l (𝓝 (f s)))
    (hf_var : Tendsto (fun k ↦ pVariationSeminorm q (fn k - f) (Icc a b)) l (𝓝 0))
    (hg_var : Tendsto (fun k ↦ pVariationSeminorm p (gn k - g) (Icc a b)) l (𝓝 0)) :
    Tendsto (fun k ↦ youngIntegral (B ∘ fn k) (gn k) (s, t)) l
      (𝓝 (youngIntegral (B ∘ f) g (s, t))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let Cg : ℝ := max (1 + pVariationSeminorm p g (Icc a b))
    ((1 + pVariationSeminorm p g (Icc a b) ^ p) ^ (1 / p))
  have hst_sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hev_one : ∀ᶠ k in l, pVariationSeminorm p (gn k - g) (Icc a b) ≤ 1 :=
    hg_var.eventually (Iic_mem_nhds zero_lt_one)
  have hbd : ∀ᶠ k in l,
      ‖youngIntegral (B ∘ fn k) (gn k) (s, t) - youngIntegral (B ∘ f) g (s, t)‖ ≤
        ‖B‖ * (‖fn k s - f s‖ +
          sewingZeta (1 / p + 1 / q) * pVariationSeminorm q (fn k - f) (Icc a b)) * Cg +
        ‖B‖ * (‖f s‖ + sewingZeta (1 / p + 1 / q) * pVariationSeminorm q f (Icc a b)) *
          pVariationSeminorm p (gn k - g) (Icc a b) := by
    refine hev_one.mono fun k hk1 ↦ ?_
    have h1 := youngIntegral_bilinear_sub_le hp hq hpq B (hcfn k) (hfn k) hcf hf
      (hcgn k) (hgn k) hcg hg hs ht hst
    have hf_sub : HasFinitePVariationOn q (fn k - f) (Icc a b) :=
      (show fn k - f = fn k + (-1 : ℝ) • f by ext r; simp [sub_eq_add_neg]) ▸
        hasFinitePVariationOn_add_pos hq (hfn k) (hf.const_smul hq.le (-1 : ℝ))
    have hg_sub : HasFinitePVariationOn p (gn k - g) (Icc a b) :=
      (show gn k - g = gn k + (-1 : ℝ) • g by ext r; simp [sub_eq_add_neg]) ▸
        hasFinitePVariationOn_add_pos hp (hgn k) (hg.const_smul hp.le (-1 : ℝ))
    have hgn_le : pVariationSeminorm p (gn k) (Icc s t) ≤ Cg := by
      have hmono := pVariationSeminorm_mono hp hst_sub (hgn k)
      have heq : gn k = (gn k - g) + g := by ext r; simp
      rcases le_total 1 p with hp1 | hp1
      · have hadd := pVariationSeminorm_add_le hp1 (s := Icc a b) hg_sub hg; rw [← heq] at hadd
        exact hmono.trans ((hadd.trans (add_le_add hk1 le_rfl)).trans (le_max_left _ _))
      · have hrpow := (hasFinitePVariationOn_and_add_rpow_le hp hp1 hg_sub hg).2
        rw [← heq] at hrpow
        have h1p : pVariationSeminorm p (gn k - g) (Icc a b) ^ p ≤ 1 := by
          simpa using Real.rpow_le_rpow (pVariationSeminorm_nonneg _ _ _) hk1 hp.le
        have hsum : pVariationSeminorm p (gn k) (Icc a b) ^ p ≤
            1 + pVariationSeminorm p g (Icc a b) ^ p := by linarith
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) p) hsum
          (one_div_nonneg.mpr hp.le)
        rw [← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _), mul_one_div_cancel hp.ne',
          Real.rpow_one] at hroot
        exact hmono.trans (hroot.trans (le_max_right _ _))
    have hzeta0 := sewingZeta_nonneg (1 / p + 1 / q)
    have hnn1 := mul_nonneg (norm_nonneg B) (add_nonneg (norm_nonneg (fn k s - f s))
      (mul_nonneg hzeta0 (pVariationSeminorm_nonneg q (fn k - f) (Icc a b))))
    have hnn2 := mul_nonneg (norm_nonneg B) (add_nonneg (norm_nonneg (f s))
      (mul_nonneg hzeta0 (pVariationSeminorm_nonneg q f (Icc a b))))
    refine h1.trans (add_le_add ?_ ?_)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pVariationSeminorm_mono hq hst_sub hf_sub) hzeta0))
        (norm_nonneg B)) hgn_le (pVariationSeminorm_nonneg _ _ _) hnn1
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pVariationSeminorm_mono hq hst_sub hf) hzeta0))
        (norm_nonneg B)) (pVariationSeminorm_mono hp hst_sub hg_sub)
        (pVariationSeminorm_nonneg _ _ _) hnn2
  have hlim : Tendsto (fun k ↦ ‖B‖ * (‖fn k s - f s‖ +
        sewingZeta (1 / p + 1 / q) * pVariationSeminorm q (fn k - f) (Icc a b)) * Cg +
      ‖B‖ * (‖f s‖ + sewingZeta (1 / p + 1 / q) * pVariationSeminorm q f (Icc a b)) *
        pVariationSeminorm p (gn k - g) (Icc a b)) l (𝓝 0) := by
    have ht1 := ((tendsto_const_nhds (x := ‖B‖)).mul
      ((tendsto_iff_norm_sub_tendsto_zero.mp hfs).add
        ((tendsto_const_nhds (x := sewingZeta (1 / p + 1 / q))).mul hf_var))).mul
      (tendsto_const_nhds (x := Cg))
    have ht2 := (tendsto_const_nhds (x := ‖B‖ * (‖f s‖ +
      sewingZeta (1 / p + 1 / q) * pVariationSeminorm q f (Icc a b)))).mul hg_var
    simpa only [add_zero, mul_zero, zero_mul] using ht1.add ht2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim

/-- **Young integration by parts**: for any continuous bilinear map `B : E₁ →L[ℝ] E₂ →L[ℝ] F`
into a Banach space `F` and continuous paths `f, g` of finite `q`- and `p`-variation on `[a, b]`
with `1 / p + 1 / q > 1`,
`∫_s^t B(f) dg + ∫_s^t B.flip(g) df = B(f t)(g t) - B(f s)(g s)` for all `s, t ∈ [a, b]`. -/
theorem youngIntegral_integrationByParts {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {f : ℝ → E₁} {g : ℝ → E₂} {a b : ℝ}
    (hcf : ContinuousOn f (Icc a b)) (hf : HasFinitePVariationOn q f (Icc a b))
    (hcg : ContinuousOn g (Icc a b)) (hg : HasFinitePVariationOn p g (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral (B ∘ f) g (s, t) + youngIntegral (B.flip ∘ g) f (s, t) =
      B (f t) (g t) - B (f s) (g s) := by
  let θ := 1 / p + 1 / q; have hθ_pos : 0 < θ := lt_trans zero_lt_one hpq
  let α := (1 / q) / θ; have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [div_lt_one hθ_pos]; linarith [one_div_pos.mpr hp]
  have h1α : 1 - α = (1 / p) / θ := by dsimp [α, θ]; field_simp; ring
  let ω : ℝ × ℝ → ℝ≥0 :=
    fun st ↦ RoughPath.pVariationControl q f st ^ α * RoughPath.pVariationControl p g st ^ (1 - α)
  have hω := (RoughPath.isControlOn_pVariationControl hq hf).rpow_mul_rpow
    (RoughPath.isControlOn_pVariationControl hp hg) hα0 hα1
  have hcont_ω : ContinuousOn ω (Icc a b ×ˢ Icc a b) :=
    ((NNReal.continuous_rpow_const hα0.le).comp_continuousOn
        (RoughPath.continuousOn_pVariationControl hq hcf hf)).mul
      ((NNReal.continuous_rpow_const (sub_pos.mpr hα1).le).comp_continuousOn
        (RoughPath.continuousOn_pVariationControl hp hcg hg))
  have hω_rpow : ∀ {u v : ℝ}, u ≤ v →
      (ω (u, v) : ℝ) ^ θ = pVariationSeminorm q f (Icc u v) * pVariationSeminorm p g (Icc u v) := by
    intro u v huv; simp only [ω, NNReal.coe_mul, NNReal.coe_rpow]
    rw [Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
      ← Real.rpow_mul (NNReal.coe_nonneg _), ← Real.rpow_mul (NNReal.coe_nonneg _),
      show α * θ = 1 / q by dsimp [α]; field_simp,
      show (1 - α) * θ = 1 / p by rw [h1α]; field_simp,
      RoughPath.pVariationControl_rpow_one_div hq f huv,
      RoughPath.pVariationControl_rpow_one_div hp g huv]
  have hcBf := B.continuous.comp_continuousOn hcf; have hBf := B.hasFinitePVariationOn_comp hq.le hf
  have hcBg := B.flip.continuous.comp_continuousOn hcg
  have hBg := B.flip.hasFinitePVariationOn_comp hp.le hg
  let I : ℝ × ℝ → F := fun uv ↦ youngIntegral (B ∘ f) g uv + youngIntegral (B.flip ∘ g) f uv
  let J : ℝ × ℝ → F := fun uv ↦ B (f uv.2) (g uv.2) - B (f uv.1) (g uv.1)
  let Ξ : ℝ × ℝ → F := fun uv ↦ B (f uv.1) (g uv.2 - g uv.1) + B (f uv.2 - f uv.1) (g uv.1)
  have hI_chas : RoughPath.IsChaslesAdditiveOn I (Icc a b) := fun x y z hx hy hz ↦ by
    have h1 :=
      RoughPath.isChaslesAdditiveOn_youngIntegral_of_pVar hp hq hpq hcBf hBf hcg hg hx hy hz
    have h2 := RoughPath.isChaslesAdditiveOn_youngIntegral_of_pVar hq hp
      (by simpa [add_comm] using hpq) hcBg hBg hcf hf hx hy hz
    change RoughPath.youngIntegral (B ∘ f) g (x, z) +
        RoughPath.youngIntegral (B.flip ∘ g) f (x, z) =
      (RoughPath.youngIntegral (B ∘ f) g (x, y) + RoughPath.youngIntegral (B.flip ∘ g) f (x, y)) +
      (RoughPath.youngIntegral (B ∘ f) g (y, z) + RoughPath.youngIntegral (B.flip ∘ g) f (y, z))
    rw [h1, h2]; abel
  have hJ_ord : RoughPath.IsOrderedAdditiveOn J (Icc a b) := fun _ _ _ _ _ _ _ _ ↦ by
    dsimp [J]; abel
  have hbI : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖I (u, v) - Ξ (u, v)‖ ≤ (2 * sewingZeta θ * ‖B‖) * (ω (u, v) : ℝ) ^ θ := by
    intro u v hu hv huv
    have h1 := youngIntegral_loewnerLove_bound hp hq hpq hcBf hBf hcg hg hu hv huv
    have h2 := youngIntegral_loewnerLove_bound hq hp (by simpa [add_comm] using hpq)
      hcBg hBg hcf hf hu hv huv
    have hpv1 := B.pVariationSeminorm_comp_le hq (hf.mono (Icc_subset_Icc hu.1 hv.2))
    have hpv2 : pVariationSeminorm p (B.flip ∘ g) (Icc u v) ≤
        ‖B‖ * pVariationSeminorm p g (Icc u v) := by
      simpa [ContinuousLinearMap.opNorm_flip B] using B.flip.pVariationSeminorm_comp_le hp
        (hg.mono (Icc_subset_Icc hu.1 hv.2))
    have hI_diff : I (u, v) - Ξ (u, v) =
        (youngIntegral (B ∘ f) g (u, v) - (B ∘ f) u (g v - g u)) +
        (youngIntegral (B.flip ∘ g) f (u, v) - (B.flip ∘ g) u (f v - f u)) := by
      dsimp only [I, Ξ, Function.comp_apply]; rw [ContinuousLinearMap.flip_apply]; abel
    have h1m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpv1 (sewingZeta_nonneg θ))
      (pVariationSeminorm_nonneg p g (Icc u v))
    have h2m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpv2 (sewingZeta_nonneg θ))
      (pVariationSeminorm_nonneg q f (Icc u v))
    rw [show sewingZeta (1 / q + 1 / p) = sewingZeta θ by simp [θ, add_comm]] at h2
    calc ‖I (u, v) - Ξ (u, v)‖
        ≤ ‖youngIntegral (B ∘ f) g (u, v) - (B ∘ f) u (g v - g u)‖ +
            ‖youngIntegral (B.flip ∘ g) f (u, v) - (B.flip ∘ g) u (f v - f u)‖ := by
          rw [hI_diff]; exact norm_add_le _ _
      _ ≤ sewingZeta θ * (‖B‖ * pVariationSeminorm q f (Icc u v)) *
            pVariationSeminorm p g (Icc u v) +
          sewingZeta θ * (‖B‖ * pVariationSeminorm p g (Icc u v)) *
            pVariationSeminorm q f (Icc u v) := add_le_add (h1.trans h1m) (h2.trans h2m)
      _ = 2 * sewingZeta θ * ‖B‖ * (ω (u, v) : ℝ) ^ θ := by rw [hω_rpow huv]; ring
  have hbJ : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖J (u, v) - Ξ (u, v)‖ ≤ ‖B‖ * (ω (u, v) : ℝ) ^ θ := by
    intro u v hu hv huv
    have hJ_diff : J (u, v) - Ξ (u, v) = B (f v - f u) (g v - g u) := by
      dsimp [J, Ξ]; simp only [map_sub, sub_apply]; abel
    have hf_inc : ‖f v - f u‖ ≤ pVariationSeminorm q f (Icc u v) := by
      rw [← dist_eq_norm]; exact (hf.mono (Icc_subset_Icc hu.1 hv.2)).dist_le_pVariationSeminorm hq
        (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv)
    have hg_inc : ‖g v - g u‖ ≤ pVariationSeminorm p g (Icc u v) := by
      rw [← dist_eq_norm]; exact (hg.mono (Icc_subset_Icc hu.1 hv.2)).dist_le_pVariationSeminorm hp
        (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv)
    rw [hJ_diff, hω_rpow huv]
    calc ‖B (f v - f u) (g v - g u)‖
        ≤ ‖B (f v - f u)‖ * ‖g v - g u‖ := (B _).le_opNorm _
      _ ≤ (‖B‖ * ‖f v - f u‖) * ‖g v - g u‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖B‖ * pVariationSeminorm q f (Icc u v)) * pVariationSeminorm p g (Icc u v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf_inc (norm_nonneg B)) hg_inc
            (norm_nonneg _) (mul_nonneg (norm_nonneg B) (pVariationSeminorm_nonneg _ _ _))
      _ = _ := by ring
  have heq_le := RoughPath.eq_of_isOrderedAdditiveOn_of_continuousOn_control hω hcont_ω hpq
    hI_chas.isOrderedAdditiveOn hJ_ord hbI hbJ
  change I (s, t) = J (s, t)
  rcases le_or_gt s t with hst | hts
  · exact heq_le hs ht hst
  · have hswapJ : J (s, t) = -J (t, s) := by dsimp [J]; abel
    rw [hI_chas.swap_eq_neg ht hs, hswapJ, heq_le ht hs hts.le]

/-- Non-degenerate Loewner–Love and integration-by-parts witness on `[0, 1]`. -/
theorem exists_youngIntegral_loewnerLove_nontrivial :
    ∃ (Y : ℝ → ℝ →L[ℝ] ℝ) (X : ℝ → ℝ),
      youngIntegral Y X (0, 1) = (1 / 2 : ℝ) ∧
      ‖youngIntegral Y X (0, 1) - Y 0 (X 1 - X 0)‖ ≤
        sewingZeta 2 * pVariationSeminorm 1 Y (Icc (0 : ℝ) 1) *
          pVariationSeminorm 1 X (Icc (0 : ℝ) 1) := by
  let Y : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ; let X : ℝ → ℝ := id
  have hY : HasFinitePVariationOn 1 (⇑Y) (Icc (0 : ℝ) 1) := by
    simpa only [NNReal.coe_one, div_one] using
      (holderOnWith_one.mpr Y.lipschitzWith.lipschitzOnWith).hasFinitePVariationOn_Icc
        (a := (0 : ℝ)) (b := 1) one_pos
  have hX : HasFinitePVariationOn 1 X (Icc (0 : ℝ) 1) := by
    simpa only [NNReal.coe_one, div_one] using
      (holderOnWith_one.mpr LipschitzWith.id.lipschitzOnWith).hasFinitePVariationOn_Icc
        (a := (0 : ℝ)) (b := 1) one_pos
  have hibp := youngIntegral_integrationByParts one_pos one_pos (by norm_num)
    Y continuousOn_id hX continuousOn_id hX
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hflip : Y.flip = Y :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
  have heq : youngIntegral Y X (0, 1) = (1 / 2 : ℝ) := by
    have hmul : youngIntegral (Y ∘ id) id (0, 1) = youngIntegral Y X (0, 1) := rfl
    rw [hflip, hmul] at hibp
    have h1 : Y (id (1 : ℝ)) (id (1 : ℝ)) - Y (id (0 : ℝ)) (id (0 : ℝ)) = 1 := by simp [Y]
    linarith
  have hll := youngIntegral_loewnerLove_bound one_pos one_pos (by norm_num)
    Y.continuous.continuousOn hY continuousOn_id hX
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [show (1 : ℝ) / 1 + 1 / 1 = 2 by norm_num] at hll; exact ⟨Y, X, heq, hll⟩

end

end PaperLib.ProbabilityTheory.RoughPathSewing
