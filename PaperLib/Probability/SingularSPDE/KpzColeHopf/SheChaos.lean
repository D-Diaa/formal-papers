module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.HeatFlow
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WienerChaos
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.KolmogorovField

/-!
# Wiener Chaos Kernels for the 1D Periodic Multiplicative SHE

This module constructs and analyzes the deterministic ordered Wiener chaos kernels
`sheChaosKernel w₀ t x n` of the mild solution to the 1D periodic multiplicative stochastic heat
equation $\partial_t w = \partial_{xx} w + w\,\xi$ on $[0, T] \times \mathbb{T}^1$ with continuous
initial datum $w_0$.

Main results:

* `sheChaosKernel`: recursive ordered-simplex Duhamel kernel $f_n(t, x)$ satisfying
  $f_0(t, x) = (P_t w_0)(x)$ and
  $f_{n+1}(t, x)(\mathrm{snoc}\, w\, u) = \mathbf{1}_{(0, t)}(u_1)\,p_{t - u_1}(x - u_2)\,
  f_n(u_1, u_2)(w)$.
* `memLp_and_integral_sheChaosKernel_sq_le`: super-exponential $L^2(\Delta_n)$ norm bound
  $\|f_n(t, x)\|_{L^2(\Delta_n)}^2 \le \|w_0\|_\infty^2 (C_T \sqrt{t})^n / \sqrt{n!}$ via an
  elementary Beta-split estimate (without Gamma functions).
* `integral_sheChaosKernel_sub_space_sq_le` and `integral_sheChaosKernel_sub_time_sq_le`:
  spatial and temporal $L^2(\Delta_{n+1})$ increment bounds for all $n \ge 0$, unified in
  `norm_toLp_sheChaosKernel_sub_squareMap_le` on `[0, Δ] × 𝕋¹` for both global Kolmogorov
  continuity ($\Delta = T$) and small-slab Mueller deviation estimates ($\Delta \le \min(1, T)$).
-/

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section KernelDefinition

/-- Recursive ordered-simplex Wiener chaos kernel $f_n(t, x)$ for the 1D periodic multiplicative
stochastic heat equation with initial datum $w_0$. -/
public noncomputable def sheChaosKernel (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) :
    (n : ℕ) → (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ
  | 0, _ => torusHeatFlow1D w₀ t x
  | n + 1, z =>
      let u := z (Fin.last n)
      if 0 < u.1 ∧ u.1 < t then
        torusHeatKernel1D (t - u.1) (x - u.2) * sheChaosKernel w₀ u.1 u.2 n (Fin.init z)
      else 0

@[simp] public lemma sheChaosKernel_zero (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) (z : Fin 0 → ℝ × UnitAddTorus (Fin 1)) :
    sheChaosKernel w₀ t x 0 z = torusHeatFlow1D w₀ t x := by
  unfold sheChaosKernel; rfl

@[simp] public lemma sheChaosKernel_succ_snoc (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) (w : Fin n → ℝ × UnitAddTorus (Fin 1))
    (u : ℝ × UnitAddTorus (Fin 1)) :
    sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) =
      if 0 < u.1 ∧ u.1 < t then
        torusHeatKernel1D (t - u.1) (x - u.2) * sheChaosKernel w₀ u.1 u.2 n w
      else 0 := by
  simp only [sheChaosKernel, Fin.snoc_last, Fin.init_snoc]

@[simp] public lemma sheChaosKernel_of_nonpos (w₀ : UnitAddTorus (Fin 1) → ℝ) {t : ℝ}
    (ht : t ≤ 0) (x : UnitAddTorus (Fin 1)) (n : ℕ)
    (z : Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) :
    sheChaosKernel w₀ t x (n + 1) z = 0 := by
  have hnot : ¬ (0 < (z (Fin.last n)).1 ∧ (z (Fin.last n)).1 < t) := fun h ↦ by linarith
  simp only [sheChaosKernel, hnot, ↓reduceIte]

public lemma sheChaosKernel_time_bounds {w₀ : UnitAddTorus (Fin 1) → ℝ} {t : ℝ}
    {x : UnitAddTorus (Fin 1)} {n : ℕ} {z : Fin n → ℝ × UnitAddTorus (Fin 1)}
    (hne : sheChaosKernel w₀ t x n z ≠ 0) :
    ∀ k : Fin n, 0 < (z k).1 ∧ (z k).1 < t := by
  induction n generalizing t x with
  | zero => intro k; exact k.elim0
  | succ n ih =>
    simp only [sheChaosKernel] at hne
    split_ifs at hne with hu
    · have hinit_ne : sheChaosKernel w₀ (z (Fin.last n)).1 (z (Fin.last n)).2 n (Fin.init z) ≠ 0 :=
        right_ne_zero_of_mul hne
      have hih := ih hinit_ne
      intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · exact hu
      · have hj := hih j
        simp only [Fin.init_def] at hj
        exact ⟨hj.1, hj.2.trans hu.2⟩
    · exact absurd rfl hne

public lemma sheChaosKernel_eq_zero_of_notMem_Ioo {w₀ : UnitAddTorus (Fin 1) → ℝ} {t T : ℝ}
    (htT : t ≤ T) (x : UnitAddTorus (Fin 1)) (n : ℕ)
    {z : Fin n → ℝ × UnitAddTorus (Fin 1)}
    (h : ∃ k : Fin n, ¬ (0 < (z k).1 ∧ (z k).1 < T)) :
    sheChaosKernel w₀ t x n z = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := h
  have hbd := sheChaosKernel_time_bounds hne k
  exact hk ⟨hbd.1, hbd.2.trans_le htT⟩

public lemma sheChaosKernel_eq_zero_of_notMem_Ioc {w₀ : UnitAddTorus (Fin 1) → ℝ} {t T : ℝ}
    (htT : t ≤ T) (x : UnitAddTorus (Fin 1)) (n : ℕ)
    {z : Fin n → ℝ × UnitAddTorus (Fin 1)}
    (h : ∃ k : Fin n, ¬ (0 < (z k).1 ∧ (z k).1 ≤ T)) :
    sheChaosKernel w₀ t x n z = 0 := by
  refine sheChaosKernel_eq_zero_of_notMem_Ioo htT x n ?_
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun h1 ↦ hk ⟨h1.1, h1.2.le⟩⟩

public lemma sheChaosKernel_succ_snoc_ite (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) (w : Fin n → ℝ × UnitAddTorus (Fin 1))
    (u : ℝ × UnitAddTorus (Fin 1)) :
    (if ∀ k : Fin n, (w k).1 < u.1 then sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) else 0) =
      sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) := by
  split_ifs with h
  · rfl
  · rw [sheChaosKernel_succ_snoc]
    split_ifs with hu
    · push Not at h
      obtain ⟨k, hk⟩ := h
      have h0 : sheChaosKernel w₀ u.1 u.2 n w = 0 := by
        by_contra hne
        exact not_lt_of_ge hk (sheChaosKernel_time_bounds hne k).2
      rw [h0, mul_zero]
    · rfl

public lemma sheChaosKernel_sub_succ_snoc_ite (w₀ : UnitAddTorus (Fin 1) → ℝ) (t₁ t₂ : ℝ)
    (x₁ x₂ : UnitAddTorus (Fin 1)) (n : ℕ) (w : Fin n → ℝ × UnitAddTorus (Fin 1))
    (u : ℝ × UnitAddTorus (Fin 1)) :
    (if ∀ k : Fin n, (w k).1 < u.1 then
        (sheChaosKernel w₀ t₁ x₁ (n + 1) (Fin.snoc w u) -
          sheChaosKernel w₀ t₂ x₂ (n + 1) (Fin.snoc w u)) ^ 2
      else 0) =
      (sheChaosKernel w₀ t₁ x₁ (n + 1) (Fin.snoc w u) -
        sheChaosKernel w₀ t₂ x₂ (n + 1) (Fin.snoc w u)) ^ 2 := by
  split_ifs with h
  · rfl
  · have h1 := sheChaosKernel_succ_snoc_ite w₀ t₁ x₁ n w u
    have h2 := sheChaosKernel_succ_snoc_ite w₀ t₂ x₂ n w u
    split_ifs at h1 h2
    rw [← h1, ← h2, sub_self, zero_pow two_ne_zero]

public lemma measurable_torusHeatKernel1D_joint :
    Measurable fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D p.1 p.2 := by
  have hcont_pos : ContinuousOn
      (fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    intro p hp
    obtain ⟨y, hy⟩ := hq.surjective p
    have hy_mem : y ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 1 → ℝ)) := by
      refine ⟨?_, mem_univ _⟩
      have h1 : y.1 = p.1 := congrArg Prod.fst hy
      rw [h1]; exact hp.1
    have hcat : ContinuousAt
        (fun z : ℝ × (Fin 1 → ℝ) ↦ torusHeatKernel1D z.1 (torusQuotient 1 z.2)) y :=
      torusHeatKernel1D_contDiffOn.continuousOn.continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hy_mem)
    have hcat_p : ContinuousAt
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D z.1 z.2) p := by
      rw [ContinuousAt, ← hy, ← hq.map_nhds_eq y, Filter.tendsto_map'_iff]
      exact hcat
    exact hcat_p.continuousWithinAt
  have hs_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hpw := hcont_pos.measurable_piecewise continuous_zero.continuousOn hs_meas
  have heq : (Ioi (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))).piecewise
      (fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D p.1 p.2) 0 =
      fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D p.1 p.2 := funext fun p ↦ by
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
    · simp [Set.piecewise_eq_of_mem _ _ _ hp]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hp, Pi.zero_apply]
      have hle : p.1 ≤ 0 := by
        rw [Set.mem_prod] at hp
        exact not_lt.mp fun hlt ↦ hp ⟨hlt, mem_univ _⟩
      exact (torusHeatKernel1D_of_nonpos hle p.2).symm
  rwa [← heq]

public lemma measurable_torusHeatFlow1D_joint {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) :
    Measurable fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ p.1 p.2 := by
  have hs_meas : MeasurableSet (Ici (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hpw := (continuousOn_torusHeatFlow1D hw₀).measurable_piecewise
    (hw₀.comp continuous_snd).continuousOn hs_meas
  have heq : (Ici (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))).piecewise
      (fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ p.1 p.2) (w₀ ∘ Prod.snd) =
      fun p : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ p.1 p.2 := funext fun p ↦ by
    by_cases hp : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
    · simp [Set.piecewise_eq_of_mem _ _ _ hp]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hp, Function.comp_apply]
      have hle : p.1 ≤ 0 := by
        rw [Set.mem_prod] at hp
        exact le_of_not_ge fun hge ↦ hp ⟨hge, mem_univ _⟩
      exact (torusHeatFlow1D_of_nonpos w₀ hle p.2).symm
  rwa [← heq]

public lemma measurable_sheChaosKernel_joint {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) (n : ℕ) :
    Measurable fun p : (ℝ × UnitAddTorus (Fin 1)) × (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦
      sheChaosKernel w₀ p.1.1 p.1.2 n p.2 := by
  induction n with
  | zero =>
    exact (measurable_torusHeatFlow1D_joint hw₀).comp measurable_fst
  | succ n ih =>
    have hu_meas : Measurable fun p : (ℝ × UnitAddTorus (Fin 1)) ×
        (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) ↦ p.2 (Fin.last n) :=
      (measurable_pi_apply (Fin.last n)).comp measurable_snd
    have hcond : MeasurableSet {p : (ℝ × UnitAddTorus (Fin 1)) ×
        (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) |
        0 < (p.2 (Fin.last n)).1 ∧ (p.2 (Fin.last n)).1 < p.1.1} :=
      (measurableSet_lt measurable_const (measurable_fst.comp hu_meas)).inter
        (measurableSet_lt (measurable_fst.comp hu_meas) (measurable_fst.comp measurable_fst))
    have hinit_meas : Measurable fun p : (ℝ × UnitAddTorus (Fin 1)) ×
        (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) ↦ Fin.init p.2 :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd
    have hker : Measurable fun p : (ℝ × UnitAddTorus (Fin 1)) ×
        (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) ↦
        torusHeatKernel1D (p.1.1 - (p.2 (Fin.last n)).1) (p.1.2 - (p.2 (Fin.last n)).2) :=
      measurable_torusHeatKernel1D_joint.comp
        (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp hu_meas)).prodMk
          ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp hu_meas)))
    have hrec : Measurable fun p : (ℝ × UnitAddTorus (Fin 1)) ×
        (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) ↦
        sheChaosKernel w₀ (p.2 (Fin.last n)).1 (p.2 (Fin.last n)).2 n (Fin.init p.2) :=
      ih.comp (hu_meas.prodMk hinit_meas)
    exact Measurable.ite hcond (hker.mul hrec) measurable_const

public lemma measurable_sheChaosKernel {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) (t : ℝ) (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    Measurable (sheChaosKernel w₀ t x n) :=
  (measurable_sheChaosKernel_joint hw₀ n).comp
    ((measurable_const (a := (t, x))).prodMk measurable_id)

end KernelDefinition

section ElementaryEstimates

private lemma integrableOn_sub_rpow {a b c p : ℝ} (hp : -(1 : ℝ) < p) :
    IntegrableOn (fun s : ℝ ↦ (c - s) ^ p) (Ioo a b) := by
  have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := c - b) (b := c - a)
    hp).comp_sub_left c).symm
  rw [sub_sub_cancel, sub_sub_cancel] at h1
  exact h1.1.mono_set Ioo_subset_Ioc_self

/-- Elementary Beta-split bound avoiding Gamma functions:
$\int_0^t (t - u)^{-1/2} u^{m/2}\,\mathrm{d}u \le \frac{4}{\sqrt{m + 2}}\,t^{(m+1)/2}$. -/
public lemma integral_rpow_neg_half_mul_pow_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Ioo (0 : ℝ) t, (t - u) ^ (-(1 / 2 : ℝ)) * u ^ ((m : ℝ) / 2) ≤
      (4 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure]
    positivity
  let a : ℝ := t * (1 - 1 / ((m : ℝ) + 2))
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h1_lt : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one hm2_pos).mpr (by linarith)
  have ha_pos : 0 < a := mul_pos ht_pos (sub_pos.mpr h1_lt)
  have ha_lt : a < t := by
    dsimp only [a]
    nlinarith [div_pos zero_lt_one hm2_pos]
  have hta : t - a = t / ((m : ℝ) + 2) := by dsimp only [a]; ring
  let g : ℝ → ℝ := fun u ↦ (t - u) ^ (-(1 / 2 : ℝ)) * u ^ ((m : ℝ) / 2)
  have hg_nn : ∀ u ∈ Ioo (0 : ℝ) t, 0 ≤ g u := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) (Real.rpow_nonneg hu.1.le _)
  have hg_int_right : IntegrableOn (fun u : ℝ ↦ (t - u) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
    integrableOn_sub_rpow (by norm_num)
  have hg_int : IntegrableOn g (Ioo 0 t) := by
    refine (hg_int_right.const_mul (t ^ ((m : ℝ) / 2))).mono' ?_ ?_
    · exact ((measurable_const.sub measurable_id).pow_const _).mul
        (measurable_id.pow_const _) |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (hg_nn u hu)]
      dsimp only [g]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hu.1.le hu.2.le (by positivity))
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  have hsplit : ∫ u in Ioo (0 : ℝ) t, g u =
      (∫ u in Ioo (0 : ℝ) a, g u) + (∫ u in Ioc a t, g u) := by
    have hunion : Ioc (0 : ℝ) a ∪ Ioc a t = Ioc (0 : ℝ) t :=
      Ioc_union_Ioc_eq_Ioc ha_pos.le ha_lt.le
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a t) :=
      disjoint_left.mpr fun u h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hioo_int1 : IntegrableOn g (Ioc 0 a) := by
      rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
      exact hg_int.mono_set (Ioo_subset_Ioo le_rfl ha_lt.le)
    have hioo_int2 : IntegrableOn g (Ioc a t) := by
      rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
      exact hg_int.mono_set (Ioo_subset_Ioo ha_pos.le le_rfl)
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← hunion,
      setIntegral_union hdisj measurableSet_Ioc hioo_int1 hioo_int2,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  -- Part 1: integral over (0, a)
  have hpart1 : ∫ u in Ioo (0 : ℝ) a, g u ≤
      (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by
    have hbd1 : ∀ u ∈ Ioo (0 : ℝ) a,
        g u ≤ (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * u ^ ((m : ℝ) / 2) := fun u hu ↦ by
      dsimp only [g]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.1.le _)
      have hsub_ge : t / ((m : ℝ) + 2) ≤ t - u := by linarith [hu.2, hta]
      exact Real.rpow_le_rpow_of_nonpos (div_pos ht_pos hm2_pos) hsub_ge (by norm_num)
    have hrhs1 : IntegrableOn
        (fun u : ℝ ↦ (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * u ^ ((m : ℝ) / 2)) (Ioo 0 a) := by
      have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : -(1 : ℝ) < (m : ℝ) / 2)
      exact (h0.1.mono_set Ioo_subset_Ioc_self).const_mul _
    have hle1 : ∫ u in Ioo (0 : ℝ) a, g u ≤
        ∫ u in Ioo (0 : ℝ) a, (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * u ^ ((m : ℝ) / 2) :=
      setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo le_rfl ha_lt.le)) hrhs1
        measurableSet_Ioo hbd1
    have heval1 : ∫ u in Ioo (0 : ℝ) a, (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * u ^ ((m : ℝ) / 2) =
        (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * (a ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1)) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le ha_pos.le,
        integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) m])),
        Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]), sub_zero]
    rw [heval1] at hle1
    refine hle1.trans ?_
    have hapow : a ^ ((m : ℝ) / 2 + 1) ≤ t ^ ((m : ℝ) / 2 + 1) :=
      Real.rpow_le_rpow ha_pos.le ha_lt.le (by positivity)
    calc (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * (a ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1))
        ≤ (t / ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) * (t ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hapow (by positivity)) (by positivity)
      _ = (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by
          rw [Real.div_rpow ht_pos.le hm2_pos.le, Real.rpow_neg hm2_pos.le, div_inv_eq_mul,
            ← Real.sqrt_eq_rpow]
          have htexp : t ^ (-(1 / 2 : ℝ)) * t ^ ((m : ℝ) / 2 + 1) = t ^ (((m : ℝ) + 1) / 2) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          have hsq : Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) = (m : ℝ) + 2 :=
            Real.mul_self_sqrt hm2_pos.le
          have hsqrt_ne : Real.sqrt ((m : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr hm2_pos).ne'
          calc t ^ (-(1 / 2 : ℝ)) * Real.sqrt ((m : ℝ) + 2) *
                (t ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1))
              = (2 * Real.sqrt ((m : ℝ) + 2) / ((m : ℝ) + 2)) *
                  (t ^ (-(1 / 2 : ℝ)) * t ^ ((m : ℝ) / 2 + 1)) := by
                have hne1 : (m : ℝ) / 2 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
                field_simp [hne1, hm2_pos.ne']
            _ = (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by
                rw [htexp]; congr 1
                rw [div_eq_div_iff hm2_pos.ne' hsqrt_ne]
                linarith [hsq]
  -- Part 2: integral over (a, t]
  have hpart2 : ∫ u in Ioc a t, g u ≤
      (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by
    have hbd2 : ∀ u ∈ Ioo a t, g u ≤ t ^ ((m : ℝ) / 2) * (t - u) ^ (-(1 / 2 : ℝ)) :=
      fun u hu ↦ by
        dsimp only [g]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ha_pos.trans hu.1).le hu.2.le (by positivity))
          (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    have hrhs2 : IntegrableOn (fun u : ℝ ↦ t ^ ((m : ℝ) / 2) * (t - u) ^ (-(1 / 2 : ℝ)))
        (Ioo a t) :=
      (hg_int_right.mono_set (Ioo_subset_Ioo ha_pos.le le_rfl)).const_mul _
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hle2 : ∫ u in Ioo a t, g u ≤
        ∫ u in Ioo a t, t ^ ((m : ℝ) / 2) * (t - u) ^ (-(1 / 2 : ℝ)) :=
      setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo ha_pos.le le_rfl)) hrhs2
        measurableSet_Ioo hbd2
    have heval2 : ∫ u in Ioo a t, t ^ ((m : ℝ) / 2) * (t - u) ^ (-(1 / 2 : ℝ)) =
        t ^ ((m : ℝ) / 2) * (2 * (t - a) ^ (1 / 2 : ℝ)) := by
      have hexp1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le ha_lt.le,
        intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) t,
        sub_self, integral_rpow (Or.inl (by norm_num)),
        hexp1, Real.zero_rpow (by norm_num), sub_zero]
      ring
    rw [heval2, hta] at hle2
    refine hle2.trans_eq ?_
    rw [Real.div_rpow ht_pos.le hm2_pos.le, ← Real.sqrt_eq_rpow ((m : ℝ) + 2)]
    have htexp : t ^ ((m : ℝ) / 2) * t ^ (1 / 2 : ℝ) = t ^ (((m : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc t ^ ((m : ℝ) / 2) * (2 * (t ^ (1 / 2 : ℝ) / Real.sqrt ((m : ℝ) + 2)))
        = (2 / Real.sqrt ((m : ℝ) + 2)) * (t ^ ((m : ℝ) / 2) * t ^ (1 / 2 : ℝ)) := by ring
      _ = (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by rw [htexp]
  rw [hsplit]
  calc (∫ u in Ioo (0 : ℝ) a, g u) + ∫ u in Ioc a t, g u
      ≤ (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) +
          (2 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := add_le_add hpart1 hpart2
    _ = (4 / Real.sqrt ((m : ℝ) + 2)) * t ^ (((m : ℝ) + 1) / 2) := by ring

/-- Super-exponential summability of $R^n / (n!)^{1/4}$ for every $R \in \mathbb{R}$. -/
public lemma summable_pow_div_rpow_factorial (R : ℝ) :
    Summable fun n : ℕ ↦ R ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((2 * |R|) ^ 4) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial ((2 * |R|) ^ 4)).tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in atTop, ((2 * |R|) ^ 4) ^ n / (n.factorial : ℝ) ≤ 1 :=
    h0.eventually (ge_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    (summable_geometric_two) ?_
  filter_upwards [hev] with n hn
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hfact_pos _)]
  have h4 : (2 * |R|) ^ n ≤ (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    have hmul : ((2 * |R|) ^ n) ^ 4 ≤ (n.factorial : ℝ) := by
      rw [← pow_mul, mul_comm n 4, pow_mul]
      exact (div_le_one hfact_pos).mp hn
    have hr := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h41 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
    rwa [← Real.rpow_natCast ((2 * |R|) ^ n) 4, ← Real.rpow_mul (by positivity),
      h41, Real.rpow_one] at hr
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hfact_pos _), mul_pow] at *
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc |R| ^ n = (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * |R| ^ n) := by
        rw [one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ h2n.ne', one_mul]
    _ ≤ (1 / 2 : ℝ) ^ n * (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

private lemma integral_torusHeatKernel1D_sq_le_rpow {T s : ℝ} (hs0 : 0 < s) (hsT : s ≤ T) :
    ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D s y ^ 2 ≤
      (Real.sqrt T + 1) * s ^ (-(1 / 2 : ℝ)) := by
  rw [integral_torusHeatKernel1D_sq hs0]
  have hle := torusHeatKernel1D_le (by linarith : 0 < 2 * s) 0
  have hge : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hsq_inv : (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le]
  have h1le : (1 : ℝ) ≤ Real.sqrt T * s ^ (-(1 / 2 : ℝ)) := by
    rw [← hsq_inv]
    exact (le_mul_inv_iff₀ (Real.sqrt_pos.mpr hs0)).mpr (by simpa using Real.sqrt_le_sqrt hsT)
  have h2le : (2 * Real.sqrt (Real.pi * (2 * s)))⁻¹ ≤ s ^ (-(1 / 2 : ℝ)) := by
    rw [show Real.pi * (2 * s) = (2 * Real.pi) * s by ring, Real.sqrt_mul (by positivity),
      mul_inv, mul_inv, hsq_inv]
    have hinv : (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      linarith [inv_le_one_of_one_le₀ hge]
    nlinarith [Real.rpow_nonneg hs0.le (-(1 / 2 : ℝ))]
  linarith

end ElementaryEstimates

section L2Bounds

/-- Growth base constant $C_T = 4(\sqrt{T} + 1)$ for the super-exponential $L^2(\Delta_n)$ bound on
`sheChaosKernel`. -/
public noncomputable def sheChaosBase (T : ℝ) : ℝ := 4 * (Real.sqrt T + 1)

public lemma sheChaosBase_pos (T : ℝ) : 0 < sheChaosBase T := by unfold sheChaosBase; positivity

public theorem sheChaosBase_eq (T : ℝ) : sheChaosBase T = 4 * (Real.sqrt T + 1) := by rfl

/-- Truncation-and-Fatou peeling lemma on `orderedSimplexMeasure (n + 1)`: if a nonnegative
measurable function $F$ supported in $(0, T)^{n+1}$ has integrable inner slices whose integrals are
dominated by an integrable space-time function $g$, then $F$ is integrable on $\Delta_{n+1}$ with
$\int_{\Delta_{n+1}} F \le \int g$. -/
private lemma integrable_and_integral_le_of_orderedSimplex_succ {n : ℕ} {T : ℝ} (_hT : 0 < T)
    {F : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ}
    (hF_meas : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_supp : ∀ z, (∃ k : Fin (n + 1), ¬ (0 < (z k).1 ∧ (z k).1 < T)) → F z = 0)
    {g : ℝ × UnitAddTorus (Fin 1) → ℝ} (hg_int : Integrable g (torusSpaceTimeMeasure 1))
    (hg_nn : ∀ u, 0 ≤ g u)
    (hslice : ∀ u : ℝ × UnitAddTorus (Fin 1),
      Integrable (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
        if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0) (orderedSimplexMeasure n) ∧
      ∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0)
        ∂orderedSimplexMeasure n ≤ g u) :
    Integrable F (orderedSimplexMeasure (n + 1)) ∧
      ∫ z, F z ∂orderedSimplexMeasure (n + 1) ≤ ∫ u, g u ∂torusSpaceTimeMeasure 1 := by
  let sbox : Set (ℝ × UnitAddTorus (Fin 1)) := Ioo 0 T ×ˢ univ
  have hsbox_meas : MeasurableSet sbox := measurableSet_Ioo.prod MeasurableSet.univ
  have hsbox_vol : torusSpaceTimeMeasure 1 sbox = ENNReal.ofReal T := by
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) sbox = _
    rw [Measure.prod_prod, Real.volume_Ioo, sub_zero, measure_univ, mul_one]
  let boxInd : ℝ × UnitAddTorus (Fin 1) → ℝ := sbox.indicator fun _ ↦ (1 : ℝ)
  have hbox_mem : MemLp boxInd 2 (torusSpaceTimeMeasure 1) :=
    memLp_indicator_const 2 hsbox_meas.nullMeasurableSet 1 (Or.inr (by simp [hsbox_vol]))
  have hprod_int : Integrable (fun z : Fin (n + 1) → ℝ × UnitAddTorus (Fin 1) ↦
      ∏ k : Fin (n + 1), boxInd (z k)) (orderedSimplexMeasure (n + 1)) := by
    have hsq := (memLp_two_orderedSimplex_prod (n + 1) hbox_mem).integrable_sq
    refine hsq.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [boxInd]
    by_cases hk : z k ∈ sbox <;> simp [hk]
  let B : ℝ := ∫ u, g u ∂torusSpaceTimeMeasure 1
  have hB_nn : 0 ≤ B := integral_nonneg hg_nn
  have htrunc_le : ∀ R : ℕ,
      ∫⁻ z, ENNReal.ofReal (min (F z) (R : ℝ)) ∂orderedSimplexMeasure (n + 1) ≤
        ENNReal.ofReal B := fun R ↦ by
    let FR : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ := fun z ↦ min (F z) (R : ℝ)
    have hFR_nn : ∀ z, 0 ≤ FR z := fun z ↦ le_min (hF_nn z) (Nat.cast_nonneg R)
    have hFR_int : Integrable FR (orderedSimplexMeasure (n + 1)) := by
      refine (hprod_int.const_mul (R : ℝ)).mono'
        (hF_meas.min measurable_const).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hFR_nn z)]
      by_cases hall : ∀ k : Fin (n + 1), 0 < (z k).1 ∧ (z k).1 < T
      · have hprod1 : (∏ k : Fin (n + 1), boxInd (z k)) = 1 :=
          Finset.prod_eq_one fun k _ ↦
            Set.indicator_of_mem (Set.mem_prod.mpr ⟨hall k, mem_univ _⟩) _
        rw [hprod1, mul_one]
        exact min_le_right _ _
      · rw [not_forall] at hall
        have hF0 : F z = 0 := hF_supp z hall
        have hFR0 : FR z = 0 := by
          dsimp only [FR]; rw [hF0]; exact min_eq_left (Nat.cast_nonneg R)
        rw [hFR0]
        refine mul_nonneg (Nat.cast_nonneg R) (Finset.prod_nonneg fun k _ ↦ ?_)
        dsimp only [boxInd]
        by_cases hk : z k ∈ sbox <;> simp [hk]
    have hFR_eq := integral_orderedSimplex_succ n hFR_int
    have hFR_le : ∫ z, FR z ∂orderedSimplexMeasure (n + 1) ≤ B := by
      rw [hFR_eq]
      refine integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun w ↦ by
        split_ifs <;> [exact hFR_nn _; exact le_rfl]) hg_int (.of_forall fun u ↦ ?_)
      have hinner : ∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then FR (Fin.snoc w u) else 0)
            ∂orderedSimplexMeasure n ≤
          ∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0)
            ∂orderedSimplexMeasure n := by
        refine integral_mono_of_nonneg (.of_forall fun w ↦ by
          dsimp only; split_ifs <;> [exact hFR_nn _; exact le_rfl]) (hslice u).1
          (.of_forall fun w ↦ ?_)
        dsimp only
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      exact hinner.trans (hslice u).2
    rw [← ofReal_integral_eq_lintegral_ofReal hFR_int (.of_forall hFR_nn)]
    exact ENNReal.ofReal_le_ofReal hFR_le
  have hlim_pt : ∀ z, Tendsto (fun R : ℕ ↦ ENNReal.ofReal (min (F z) (R : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (F z))) := fun z ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (F z)) fun R hR ↦ ?_
    have hle : F z ≤ (R : ℝ) := (Nat.le_ceil (F z)).trans (by exact_mod_cast hR)
    rw [min_eq_left hle]
  have hfatou : ∫⁻ z, ENNReal.ofReal (F z) ∂orderedSimplexMeasure (n + 1) ≤ ENNReal.ofReal B := by
    have hcongr : ∫⁻ z, ENNReal.ofReal (F z) ∂orderedSimplexMeasure (n + 1) =
        ∫⁻ z, liminf (fun R : ℕ ↦ ENNReal.ofReal (min (F z) (R : ℝ))) atTop
          ∂orderedSimplexMeasure (n + 1) :=
      lintegral_congr fun z ↦ (hlim_pt z).liminf_eq.symm
    rw [hcongr]
    refine (lintegral_liminf_le' fun R ↦
      (hF_meas.min measurable_const).ennreal_ofReal.aemeasurable).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨R, hR⟩ := hb.exists
      exact hR.trans (htrunc_le R)
  have hF_int : Integrable F (orderedSimplexMeasure (n + 1)) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (fun z ↦ ‖F z‖ₑ) = fun z ↦ ENNReal.ofReal (F z) :=
      funext fun z ↦ Real.eNorm_eq_ofReal (hF_nn z)
    rw [hen]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hfatou

/-- Space-time integrability and integral bound for a nonnegative measurable function on
$\mathbb{R} \times \mathbb{T}^1$ supported in $(0, t) \times \mathbb{T}^1$ whose spatial slices
are integrable and dominated by an integrable time function. -/
private lemma integrable_spacetime_of_slices {g : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    {h : ℝ → ℝ} (hh_int : Integrable h volume) (hh_nn : ∀ s, 0 ≤ h s)
    (hslice : ∀ s : ℝ, Integrable (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) volume ∧
      ∫ y : UnitAddTorus (Fin 1), g (s, y) ≤ h s) :
    Integrable g (torusSpaceTimeMeasure 1) ∧
      ∫ u, g u ∂torusSpaceTimeMeasure 1 ≤ ∫ s : ℝ, h s := by
  have hlint : ∫⁻ u, ENNReal.ofReal (g u) ∂torusSpaceTimeMeasure 1 ≤
      ENNReal.ofReal (∫ s : ℝ, h s) := by
    change ∫⁻ u, ENNReal.ofReal (g u) ∂((volume : Measure ℝ).prod volume) ≤ _
    rw [lintegral_prod _ hg_meas.ennreal_ofReal.aemeasurable]
    have hle : ∫⁻ s : ℝ, ∫⁻ y : UnitAddTorus (Fin 1), ENNReal.ofReal (g (s, y)) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (h s) := by
      refine lintegral_mono fun s ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hslice s).1 (.of_forall fun y ↦ hg_nn (s, y))]
      exact ENNReal.ofReal_le_ofReal (hslice s).2
    refine hle.trans_eq ?_
    exact (ofReal_integral_eq_lintegral_ofReal hh_int (.of_forall hh_nn)).symm
  have hg_int : Integrable g (torusSpaceTimeMeasure 1) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (fun u ↦ ‖g u‖ₑ) = fun u ↦ ENNReal.ofReal (g u) :=
      funext fun u ↦ Real.eNorm_eq_ofReal (hg_nn u)
    rw [hen]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hh_nn)).mp hlint

/-- Super-exponential $L^2(\Delta_n)$ membership and bound for `sheChaosKernel`:
$\|f_n(t, x)\|_{L^2(\Delta_n)}^2 \le M^2 (C_T \sqrt{t})^n / \sqrt{n!}$ for all $n \ge 0$ and
$0 \le t \le T$. -/
public theorem memLp_and_integral_sheChaosKernel_sq_le {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {T : ℝ} (_hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    MemLp (sheChaosKernel w₀ t x n) 2 (orderedSimplexMeasure n) ∧
      ∫ z, (sheChaosKernel w₀ t x n z) ^ 2 ∂orderedSimplexMeasure n ≤
        M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ) := by
  have hw₀_int : Integrable w₀ volume :=
    hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction n generalizing t x with
  | zero =>
    have hconst_mem : MemLp (fun _ : Fin 0 → ℝ × UnitAddTorus (Fin 1) ↦ (1 : ℝ)) 2
        (orderedSimplexMeasure 0) := by
      simpa using memLp_two_orderedSimplex_prod 0 (f := 0) MemLp.zero
    have hmem : MemLp (sheChaosKernel w₀ t x 0) 2 (orderedSimplexMeasure 0) := by
      have heq : sheChaosKernel w₀ t x 0 =
          (torusHeatFlow1D w₀ t x) • (fun _ : Fin 0 → ℝ × UnitAddTorus (Fin 1) ↦ (1 : ℝ)) := by
        ext z; simp [sheChaosKernel_zero]
      rw [heq]; exact hconst_mem.const_smul _
    have hvol1 : ∫ _ : Fin 0 → ℝ × UnitAddTorus (Fin 1), (1 : ℝ) ∂orderedSimplexMeasure 0 = 1 := by
      simpa using integral_orderedSimplex_prod_eq_div_factorial 0
        (f := 0) (integrable_zero _ _ _)
    refine ⟨hmem, ?_⟩
    have hint_eq : ∫ z, (sheChaosKernel w₀ t x 0 z) ^ 2 ∂orderedSimplexMeasure 0 =
        (torusHeatFlow1D w₀ t x) ^ 2 := by
      have heq : (fun z : Fin 0 → ℝ × UnitAddTorus (Fin 1) ↦ (sheChaosKernel w₀ t x 0 z) ^ 2) =
          fun _ ↦ (torusHeatFlow1D w₀ t x) ^ 2 * (1 : ℝ) := funext fun _ ↦ by
        simp [sheChaosKernel_zero]
      rw [heq, integral_const_mul, hvol1, mul_one]
    rw [hint_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    have habs := abs_torusHeatFlow1D_le hw₀_int hM t x
    nlinarith [sq_abs (torusHeatFlow1D w₀ t x), abs_nonneg (torusHeatFlow1D w₀ t x)]
  | succ n ih =>
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have hzero : sheChaosKernel w₀ 0 x (n + 1) = 0 := funext fun z ↦
        sheChaosKernel_of_nonpos w₀ le_rfl x n z
      rw [hzero]
      refine ⟨MemLp.zero, ?_⟩
      simp only [Pi.zero_apply, zero_pow two_ne_zero, integral_zero]
      have := sheChaosBase_pos T; positivity
    let F : (Fin (n + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ :=
      fun z ↦ (sheChaosKernel w₀ t x (n + 1) z) ^ 2
    have hF_meas : Measurable F := (measurable_sheChaosKernel hw₀ t x (n + 1)).pow_const 2
    have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ sq_nonneg _
    have hF_supp : ∀ z, (∃ k : Fin (n + 1), ¬ (0 < (z k).1 ∧ (z k).1 < t)) → F z = 0 := fun z h ↦ by
      dsimp only [F]
      rw [sheChaosKernel_eq_zero_of_notMem_Ioo le_rfl x (n + 1) h, zero_pow two_ne_zero]
    let c_n : ℝ := M ^ 2 * (sheChaosBase T) ^ n / Real.sqrt (n.factorial : ℝ)
    have hcn_nn : 0 ≤ c_n := by dsimp only [c_n]; have := sheChaosBase_pos T; positivity
    let g : ℝ × UnitAddTorus (Fin 1) → ℝ := fun u ↦
      if 0 < u.1 ∧ u.1 < t then
        torusHeatKernel1D (t - u.1) (x - u.2) ^ 2 * (c_n * u.1 ^ ((n : ℝ) / 2))
      else 0
    have hg_meas : Measurable g := by
      have hcond : MeasurableSet {u : ℝ × UnitAddTorus (Fin 1) | 0 < u.1 ∧ u.1 < t} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
      refine Measurable.ite hcond ?_ measurable_const
      have hk_m : Measurable fun u : ℝ × UnitAddTorus (Fin 1) ↦
          torusHeatKernel1D (t - u.1) (x - u.2) :=
        measurable_torusHeatKernel1D_joint.comp
          ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
      exact (hk_m.pow_const 2).mul (measurable_const.mul (measurable_fst.pow_const _))
    have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
      dsimp only [g]
      split_ifs with hu
      · exact mul_nonneg (sq_nonneg _) (mul_nonneg hcn_nn (Real.rpow_nonneg hu.1.le _))
      · exact le_rfl
    let h : ℝ → ℝ := fun s ↦
      if 0 < s ∧ s < t then
        c_n * (Real.sqrt T + 1) * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2))
      else 0
    have hh_nn : ∀ s, 0 ≤ h s := fun s ↦ by
      dsimp only [h]
      split_ifs with hs
      · exact mul_nonneg (mul_nonneg hcn_nn (by positivity))
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _))
      · exact le_rfl
    have hh_int : Integrable h volume := by
      have hind : h = (Ioo (0 : ℝ) t).indicator
          (fun s ↦ c_n * (Real.sqrt T + 1) * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2))) := by
        ext s; by_cases hs : 0 < s ∧ s < t <;> simp [h, hs, Set.mem_Ioo]
      rw [hind, integrable_indicator_iff measurableSet_Ioo]
      have hbase : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
        integrableOn_sub_rpow (by norm_num)
      have hmul_int : IntegrableOn
          (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2)) (Ioo 0 t) := by
        refine (hbase.const_mul (t ^ ((n : ℝ) / 2))).mono' ?_ ?_
        · exact ((measurable_const.sub measurable_id).pow_const _).mul
            (measurable_id.pow_const _) |>.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
          rw [Real.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg hts _) (Real.rpow_nonneg hs.1.le _)), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hs.1.le hs.2.le (by positivity)) (Real.rpow_nonneg hts _)
      exact hmul_int.const_mul _
    have hg_slices : ∀ s : ℝ, Integrable (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) volume ∧
        ∫ y : UnitAddTorus (Fin 1), g (s, y) ≤ h s := fun s ↦ by
      by_cases hs : 0 < s ∧ s < t
      · have hts : 0 < t - s := sub_pos.mpr hs.2
        have hcont : Continuous fun y : UnitAddTorus (Fin 1) ↦ g (s, y) := by
          have heq : (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) =
              fun y ↦ torusHeatKernel1D (t - s) (x - y) ^ 2 * (c_n * s ^ ((n : ℝ) / 2)) :=
            funext fun y ↦ by simp [g, hs]
          rw [heq]
          exact (((continuous_torusHeatKernel1D hts).comp
            (continuous_const.sub continuous_id)).pow 2).mul continuous_const
        refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
        have heq_int : ∫ y : UnitAddTorus (Fin 1), g (s, y) =
            (∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) y ^ 2) *
              (c_n * s ^ ((n : ℝ) / 2)) := by
          have h1 : (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) =
              fun y ↦ torusHeatKernel1D (t - s) (x - y) ^ 2 * (c_n * s ^ ((n : ℝ) / 2)) :=
            funext fun y ↦ by simp [g, hs]
          rw [h1, integral_mul_const]
          congr 1
          have hshift : (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t - s) (x - y) ^ 2) =
              fun y ↦ torusHeatKernel1D (t - s) (y + -x) ^ 2 := funext fun y ↦ by
            rw [← torusHeatKernel1D_neg (t - s) (x - y), neg_sub, sub_eq_add_neg y x]
          rw [hshift, integral_add_right_eq_self (fun y ↦ torusHeatKernel1D (t - s) y ^ 2) (-x)]
        rw [heq_int]
        simp only [h, hs, and_self, ↓reduceIte]
        have hker_le := integral_torusHeatKernel1D_sq_le_rpow hts (by linarith : t - s ≤ T)
        calc (∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) y ^ 2) *
              (c_n * s ^ ((n : ℝ) / 2))
            ≤ ((Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ))) * (c_n * s ^ ((n : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hker_le (mul_nonneg hcn_nn (Real.rpow_nonneg hs.1.le _))
          _ = c_n * (Real.sqrt T + 1) * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2)) := by ring
      · have h0 : (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) = 0 := funext fun y ↦ by
          simp [g, hs]
        rw [h0]
        simp [h, hs]
    obtain ⟨hg_int, hg_bd⟩ := integrable_spacetime_of_slices hg_meas hg_nn hh_int hh_nn hg_slices
    have hF_slices : ∀ u : ℝ × UnitAddTorus (Fin 1),
        Integrable (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
          if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0) (orderedSimplexMeasure n) ∧
        ∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0)
          ∂orderedSimplexMeasure n ≤ g u := fun u ↦ by
      have heq_ite : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
          if ∀ k : Fin n, (w k).1 < u.1 then F (Fin.snoc w u) else 0) =
          fun w ↦ if 0 < u.1 ∧ u.1 < t then
            torusHeatKernel1D (t - u.1) (x - u.2) ^ 2 * (sheChaosKernel w₀ u.1 u.2 n w) ^ 2
          else 0 := funext fun w ↦ by
        dsimp only [F]
        have hite := sheChaosKernel_succ_snoc_ite w₀ t x n w u
        by_cases hall : ∀ k : Fin n, (w k).1 < u.1
        · simp only [hall, sheChaosKernel_succ_snoc]
          by_cases hu : 0 < u.1 ∧ u.1 < t <;> simp [hu, mul_pow]
        · simp only [hall, ↓reduceIte] at hite ⊢
          rw [sheChaosKernel_succ_snoc] at hite
          by_cases hu : 0 < u.1 ∧ u.1 < t
          · simp only [hu, and_self, ↓reduceIte] at hite ⊢
            rw [← mul_pow, ← hite, zero_pow two_ne_zero]
          · simp only [hu, ↓reduceIte]
      rw [heq_ite]
      by_cases hu : 0 < u.1 ∧ u.1 < t
      · simp only [hu, and_self, ↓reduceIte, g]
        obtain ⟨hih_mem, hih_bd⟩ := ih hu.1.le (hu.2.le.trans htT) u.2
        refine ⟨hih_mem.integrable_sq.const_mul _, ?_⟩
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (hih_bd.trans_eq ?_) (sq_nonneg _)
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (u.1 ^ (1 / 2 : ℝ)) n,
          ← Real.rpow_mul hu.1.le]
        dsimp only [c_n]
        have hexp : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
        rw [hexp]; ring
      · simp only [hu, ↓reduceIte, g]
        exact ⟨integrable_zero _ _ _, by simp⟩
    obtain ⟨hF_int, hF_bd⟩ := integrable_and_integral_le_of_orderedSimplex_succ ht_pos hF_meas hF_nn
      hF_supp hg_int hg_nn hF_slices
    have hmem : MemLp (sheChaosKernel w₀ t x (n + 1)) 2 (orderedSimplexMeasure (n + 1)) :=
      (memLp_two_iff_integrable_sq
        (measurable_sheChaosKernel hw₀ t x (n + 1)).aestronglyMeasurable).mpr hF_int
    refine ⟨hmem, hF_bd.trans (hg_bd.trans ?_)⟩
    have hh_eval : ∫ s : ℝ, h s =
        c_n * (Real.sqrt T + 1) *
          ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2) := by
      have hind : h = (Ioo (0 : ℝ) t).indicator
          (fun s ↦ c_n * (Real.sqrt T + 1) * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2))) := by
        ext s; by_cases hs : 0 < s ∧ s < t <;> simp [h, hs, Set.mem_Ioo]
      rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]
    rw [hh_eval]
    have hbeta := integral_rpow_neg_half_mul_pow_le n ht_pos.le
    have hle_beta : c_n * (Real.sqrt T + 1) *
        ∫ s in Ioo (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((n : ℝ) / 2) ≤
        c_n * (Real.sqrt T + 1) *
          ((4 / Real.sqrt ((n : ℝ) + 2)) * t ^ (((n : ℝ) + 1) / 2)) :=
      mul_le_mul_of_nonneg_left hbeta (mul_nonneg hcn_nn (by positivity))
    refine hle_beta.trans ?_
    have hsqrt_le : Real.sqrt (((n + 1).factorial : ℝ)) ≤
        Real.sqrt (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 2) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) (by positivity)
    have hfact1_pos : 0 < Real.sqrt (((n + 1).factorial : ℝ)) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (n + 1))
    have hfact2_pos : 0 < Real.sqrt (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 2) :=
      mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n))
        (Real.sqrt_pos.mpr (by positivity))
    have hinv_le : (Real.sqrt (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 2))⁻¹ ≤
        (Real.sqrt (((n + 1).factorial : ℝ)))⁻¹ :=
      inv_anti₀ hfact1_pos hsqrt_le
    have htp : t ^ (((n : ℝ) + 1) / 2) = Real.sqrt t ^ (n + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) (n + 1),
        ← Real.rpow_mul ht_pos.le]
      congr 1; push_cast; ring
    have hbase : 4 * (Real.sqrt T + 1) = sheChaosBase T := rfl
    calc c_n * (Real.sqrt T + 1) *
          ((4 / Real.sqrt ((n : ℝ) + 2)) * t ^ (((n : ℝ) + 1) / 2))
        = (M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ (n + 1)) *
            (Real.sqrt (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 2))⁻¹ := by
          dsimp only [c_n]
          rw [htp, mul_pow, pow_succ (sheChaosBase T) n, ← hbase]
          ring
      _ ≤ (M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ (n + 1)) *
            (Real.sqrt (((n + 1).factorial : ℝ)))⁻¹ := by
          refine mul_le_mul_of_nonneg_left hinv_le ?_
          have := sheChaosBase_pos T; positivity
      _ = M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ (n + 1) /
            Real.sqrt (((n + 1).factorial : ℝ)) := by
          rw [div_eq_mul_inv]

/-- $L^2(\Delta_n)$ membership of `sheChaosKernel` for continuous initial data $w_0$. -/
public lemma memLp_sheChaosKernel {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    MemLp (sheChaosKernel w₀ t x n) 2 (orderedSimplexMeasure n) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  exact (memLp_and_integral_sheChaosKernel_sq_le hw₀ (le_max_left 0 M₀)
    (fun y ↦ (Real.norm_eq_abs _ ▸ hM₀ y (mem_univ y)).trans (le_max_right 0 M₀))
    hT ht0 htT x n).1

/-- $L^2(\Delta_n)$ norm upper bound for `(memLp_sheChaosKernel ...).toLp`:
$\|f_n(t, x)\|_{L^2(\Delta_n)} \le M (C_T \sqrt{t})^{n/2} / (n!)^{1/4}$. -/
public theorem norm_toLp_sheChaosKernel_le {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    ‖(memLp_sheChaosKernel hw₀ hT ht0 htT x n).toLp (sheChaosKernel w₀ t x n)‖ ≤
      M * (sheChaosBase T * Real.sqrt t) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  have hmem := memLp_sheChaosKernel hw₀ hT ht0 htT x n
  have hbd := (memLp_and_integral_sheChaosKernel_sq_le hw₀ hM_nn hM hT ht0 htT x n).2
  have hsq : ‖hmem.toLp (sheChaosKernel w₀ t x n)‖ ^ 2 =
      ∫ z, (sheChaosKernel w₀ t x n z) ^ 2 ∂orderedSimplexMeasure n :=
    norm_sq_toLp_eq_integral_sq hmem
  have hrhs_nn : 0 ≤ M * (sheChaosBase T * Real.sqrt t) ^ ((n : ℝ) / 2) /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    have := sheChaosBase_pos T; positivity
  have hsq_rhs : (M * (sheChaosBase T * Real.sqrt t) ^ ((n : ℝ) / 2) /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
      M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ) := by
    have hbase_nn : 0 ≤ sheChaosBase T * Real.sqrt t := by
      have := sheChaosBase_pos T; positivity
    have hfact_nn : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    have hexp1 : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
    have hexp2 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [div_pow, mul_pow, ← Real.rpow_natCast (_ ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul hbase_nn, hexp1,
      Real.rpow_natCast, ← Real.rpow_natCast ((n.factorial : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hfact_nn, hexp2, ← Real.sqrt_eq_rpow]
  nlinarith [sq_nonneg ‖hmem.toLp (sheChaosKernel w₀ t x n)‖, norm_nonneg (hmem.toLp _),
    hsq, hbd, hsq_rhs]

end L2Bounds

section IncrementBounds

/-- Spatial $L^2(\Delta_{n+1})$ increment bound for `sheChaosKernel`: for every $n \ge 0$,
$0 \le t \le T$, $x \in \mathbb{T}^1$, and $r \in \mathbb{R}$,
$\|f_{n+1}(t, x) - f_{n+1}(t, x - [r])\|_{L^2(\Delta_{n+1})}^2
\le 32 M^2 \frac{(C_T \sqrt{t})^n}{\sqrt{n!}}\, t^{1/4} |r|^{1/2}$. -/
public theorem integral_sheChaosKernel_sub_space_sq_le {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (r : ℝ) (n : ℕ) :
    ∫ z, (sheChaosKernel w₀ t x (n + 1) z -
          sheChaosKernel w₀ t (x - torusQuotient 1 (fun _ ↦ r)) (n + 1) z) ^ 2
        ∂orderedSimplexMeasure (n + 1) ≤
      32 * M ^ 2 * ((sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ)) *
        t ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by
  let x' : UnitAddTorus (Fin 1) := x - torusQuotient 1 (fun _ ↦ r)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [sheChaosKernel_of_nonpos w₀ le_rfl, sub_self, zero_pow two_ne_zero, integral_zero]
    have := sheChaosBase_pos T; positivity
  have hmem1 := memLp_sheChaosKernel hw₀ hT ht0 htT x (n + 1)
  have hmem2 := memLp_sheChaosKernel hw₀ hT ht0 htT x' (n + 1)
  have hint_sq : Integrable (fun z ↦ (sheChaosKernel w₀ t x (n + 1) z -
      sheChaosKernel w₀ t x' (n + 1) z) ^ 2) (orderedSimplexMeasure (n + 1)) :=
    (hmem1.sub hmem2).integrable_sq
  rw [integral_orderedSimplex_succ n hint_sq]
  let B_n : ℝ := M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ)
  have hBn_nn : 0 ≤ B_n := by dsimp only [B_n]; have := sheChaosBase_pos T; positivity
  let g : ℝ × UnitAddTorus (Fin 1) → ℝ := fun u ↦
    if 0 < u.1 ∧ u.1 < t then
      B_n * (torusHeatKernel1D (t - u.1) (x - u.2) -
        torusHeatKernel1D (t - u.1) (x' - u.2)) ^ 2
    else 0
  have hg_meas : Measurable g := by
    have hcond : MeasurableSet {u : ℝ × UnitAddTorus (Fin 1) | 0 < u.1 ∧ u.1 < t} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    refine Measurable.ite hcond ?_ measurable_const
    have hk1 : Measurable fun u : ℝ × UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t - u.1) (x - u.2) :=
      measurable_torusHeatKernel1D_joint.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
    have hk2 : Measurable fun u : ℝ × UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t - u.1) (x' - u.2) :=
      measurable_torusHeatKernel1D_joint.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
    exact measurable_const.mul ((hk1.sub hk2).pow_const 2)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
    dsimp only [g]; split_ifs <;> [exact mul_nonneg hBn_nn (sq_nonneg _); exact le_rfl]
  let h : ℝ → ℝ := fun s ↦
    if 0 < s ∧ s < t then
      B_n * ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D (t - s) y -
          torusHeatKernel1D (t - s) (y - torusQuotient 1 (fun _ ↦ r))) ^ 2
    else 0
  have hh_nn : ∀ s, 0 ≤ h s := fun s ↦ by
    dsimp only [h]; split_ifs <;> [exact mul_nonneg hBn_nn (integral_nonneg fun _ ↦ sq_nonneg _);
      exact le_rfl]
  have hh_int : Integrable h volume := by
    have hind : h = (Ioo (0 : ℝ) t).indicator (fun s ↦ B_n * ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D (t - s) y -
          torusHeatKernel1D (t - s) (y - torusQuotient 1 (fun _ ↦ r))) ^ 2) := by
      ext s; by_cases hs : 0 < s ∧ s < t <;> simp [h, hs, Set.mem_Ioo]
    rw [hind, integrable_indicator_iff measurableSet_Ioo]
    have hrhs_int : IntegrableOn (fun s : ℝ ↦ B_n * (8 * |r| ^ (1 / 2 : ℝ) *
        (t - s) ^ (-(3 / 4 : ℝ)))) (Ioo 0 t) :=
      ((integrableOn_sub_rpow (by norm_num)).const_mul _).const_mul _
    refine hrhs_int.mono' ?_ ?_
    · have hpm : Measurable fun p : ℝ × UnitAddTorus (Fin 1) ↦
          (torusHeatKernel1D (t - p.1) p.2 -
            torusHeatKernel1D (t - p.1) (p.2 - torusQuotient 1 (fun _ ↦ r))) ^ 2 :=
        ((measurable_torusHeatKernel1D_joint.comp
            ((measurable_const.sub measurable_fst).prodMk measurable_snd)).sub
          (measurable_torusHeatKernel1D_joint.comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_snd.sub measurable_const)))).pow_const 2
      exact (hpm.stronglyMeasurable.integral_prod_right'.const_mul B_n).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_of_nonneg (mul_nonneg hBn_nn (integral_nonneg fun _ ↦ sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hBn_nn
      rw [integral_torusHeatKernel1D_sub_sq hts]
      have hsub := torusHeatKernel1D_sub_le (t := 2 * (t - s)) (by linarith) 0 r
      rw [zero_sub, torusHeatKernel1D_neg] at hsub
      have hle := (le_abs_self _).trans hsub
      have h2 : (2 * (t - s)) ^ (-(3 / 4 : ℝ)) ≤ (t - s) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.mul_rpow zero_le_two hts.le]
        exact mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num))
      calc 2 * (torusHeatKernel1D (2 * (t - s)) 0 -
              torusHeatKernel1D (2 * (t - s)) (torusQuotient 1 (fun _ ↦ r)))
          ≤ 2 * (4 * |r| ^ (1 / 2 : ℝ) * (2 * (t - s)) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hle zero_le_two
        _ ≤ 2 * (4 * |r| ^ (1 / 2 : ℝ) * (t - s) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) zero_le_two
        _ = 8 * |r| ^ (1 / 2 : ℝ) * (t - s) ^ (-(3 / 4 : ℝ)) := by ring
  have hg_slices : ∀ s : ℝ, Integrable (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) volume ∧
      ∫ y : UnitAddTorus (Fin 1), g (s, y) ≤ h s := fun s ↦ by
    by_cases hs : 0 < s ∧ s < t
    · have hts : 0 < t - s := sub_pos.mpr hs.2
      have hcont : Continuous fun y : UnitAddTorus (Fin 1) ↦ g (s, y) := by
        have heq : (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) =
            fun y ↦ B_n * (torusHeatKernel1D (t - s) (x - y) -
              torusHeatKernel1D (t - s) (x' - y)) ^ 2 := funext fun y ↦ by simp [g, hs]
        rw [heq]
        exact continuous_const.mul ((((continuous_torusHeatKernel1D hts).comp
          (continuous_const.sub continuous_id)).sub ((continuous_torusHeatKernel1D hts).comp
            (continuous_const.sub continuous_id))).pow 2)
      refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
      simp only [h, hs, and_self, ↓reduceIte]
      have h1 : (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) =
          fun y ↦ B_n * (torusHeatKernel1D (t - s) (x - y) -
            torusHeatKernel1D (t - s) (x' - y)) ^ 2 := funext fun y ↦ by simp [g, hs]
      rw [h1, integral_const_mul]
      refine le_of_eq (congrArg (B_n * ·) ?_)
      have hsub_eq : (fun y : UnitAddTorus (Fin 1) ↦
          (torusHeatKernel1D (t - s) (x - y) - torusHeatKernel1D (t - s) (x' - y)) ^ 2) =
          fun y ↦ (torusHeatKernel1D (t - s) (y + -x') -
            torusHeatKernel1D (t - s) ((y + -x') - torusQuotient 1 (fun _ ↦ r))) ^ 2 :=
        funext fun y ↦ by
          have ha : torusHeatKernel1D (t - s) (x' - y) =
              torusHeatKernel1D (t - s) (y + -x') := by
            rw [← torusHeatKernel1D_neg (t - s) (x' - y), neg_sub, sub_eq_add_neg y x']
          have hb : torusHeatKernel1D (t - s) (x - y) =
              torusHeatKernel1D (t - s) ((y + -x') - torusQuotient 1 (fun _ ↦ r)) := by
            rw [← torusHeatKernel1D_neg (t - s) (x - y), neg_sub]
            congr 1; dsimp only [x']; abel
          rw [ha, hb]; ring
      rw [hsub_eq]
      exact integral_add_right_eq_self (fun y : UnitAddTorus (Fin 1) ↦
        (torusHeatKernel1D (t - s) y -
          torusHeatKernel1D (t - s) (y - torusQuotient 1 (fun _ ↦ r))) ^ 2) (-x')
    · have h0 : (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) = 0 := funext fun y ↦ by simp [g, hs]
      rw [h0]; simp [h, hs]
  obtain ⟨hg_int, hg_bd⟩ := integrable_spacetime_of_slices hg_meas hg_nn hh_int hh_nn hg_slices
  have houter : ∫ u, (∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then
        (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
          sheChaosKernel w₀ t x' (n + 1) (Fin.snoc w u)) ^ 2 else 0)
        ∂orderedSimplexMeasure n) ∂torusSpaceTimeMeasure 1 ≤
      ∫ u, g u ∂torusSpaceTimeMeasure 1 := by
    refine integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun w ↦ by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hg_int (.of_forall fun u ↦ ?_)
    have hite_eq : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
        if ∀ k : Fin n, (w k).1 < u.1 then
          (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
            sheChaosKernel w₀ t x' (n + 1) (Fin.snoc w u)) ^ 2 else 0) =
        fun w ↦ if 0 < u.1 ∧ u.1 < t then
          (torusHeatKernel1D (t - u.1) (x - u.2) - torusHeatKernel1D (t - u.1) (x' - u.2)) ^ 2 *
            (sheChaosKernel w₀ u.1 u.2 n w) ^ 2
        else 0 := funext fun w ↦ by
      rw [sheChaosKernel_sub_succ_snoc_ite, sheChaosKernel_succ_snoc, sheChaosKernel_succ_snoc]
      split_ifs with hu
      · ring
      · simp
    dsimp only
    rw [hite_eq]
    by_cases hu : 0 < u.1 ∧ u.1 < t
    · simp only [hu, and_self, ↓reduceIte, g, integral_const_mul]
      have hih := (memLp_and_integral_sheChaosKernel_sq_le hw₀ hM_nn hM hT hu.1.le
        (hu.2.le.trans htT) u.2 n).2
      have hmono : M ^ 2 * (sheChaosBase T * Real.sqrt u.1) ^ n / Real.sqrt (n.factorial : ℝ) ≤
          B_n := by
        dsimp only [B_n]
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := sheChaosBase_pos T; positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2.le) (sheChaosBase_pos T).le) n)
            (sq_nonneg M)) (by positivity)
      rw [mul_comm B_n]
      exact mul_le_mul_of_nonneg_left (hih.trans hmono) (sq_nonneg _)
    · simp [hu, g]
  refine houter.trans (hg_bd.trans ?_)
  have hh_eval : ∫ s : ℝ, h s = B_n * ∫ u in Ioc (0 : ℝ) t, ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D u y -
        torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2 := by
    have hind : h = (Ioo (0 : ℝ) t).indicator (fun s ↦ B_n * ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D (t - s) y -
          torusHeatKernel1D (t - s) (y - torusQuotient 1 (fun _ ↦ r))) ^ 2) := by
      ext s; by_cases hs : 0 < s ∧ s < t <;> simp [h, hs, Set.mem_Ioo]
    rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht_pos.le,
      intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ ∫ y : UnitAddTorus (Fin 1), (torusHeatKernel1D u y -
          torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2) t,
      sub_self, sub_zero, intervalIntegral.integral_of_le ht_pos.le]
  rw [hh_eval]
  have hsp := integral_torusHeatKernel1D_sub_sq_space ht_pos r
  calc B_n * ∫ u in Ioc (0 : ℝ) t, ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D u y - torusHeatKernel1D u (y - torusQuotient 1 (fun _ ↦ r))) ^ 2
      ≤ B_n * (32 * t ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsp hBn_nn
    _ = 32 * M ^ 2 * ((sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ)) *
          t ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by dsimp only [B_n]; ring

/-- Temporal $L^2(\Delta_{n+1})$ increment bound for `sheChaosKernel`: for every $n \ge 0$,
$0 \le t' \le t \le T$, and $x \in \mathbb{T}^1$,
$\|f_{n+1}(t, x) - f_{n+1}(t', x)\|_{L^2(\Delta_{n+1})}^2
\le (3 + \sqrt{T}) M^2 \frac{(C_T \sqrt{t})^n}{\sqrt{n!}}\, (t - t')^{1/2}$. -/
public theorem integral_sheChaosKernel_sub_time_sq_le {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {t' t : ℝ} (ht'0 : 0 ≤ t') (htt : t' ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    ∫ z, (sheChaosKernel w₀ t x (n + 1) z - sheChaosKernel w₀ t' x (n + 1) z) ^ 2
        ∂orderedSimplexMeasure (n + 1) ≤
      (3 + Real.sqrt T) * M ^ 2 *
        ((sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ)) *
        (t - t') ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le htt with rfl | hlt
  · simp only [sub_self, zero_pow two_ne_zero, integral_zero]
    have := sheChaosBase_pos T; positivity
  have ht0 : 0 ≤ t := ht'0.trans htt
  have hmem1 := memLp_sheChaosKernel hw₀ hT ht0 htT x (n + 1)
  have hmem2 := memLp_sheChaosKernel hw₀ hT ht'0 (htt.trans htT) x (n + 1)
  have hint_sq : Integrable (fun z ↦ (sheChaosKernel w₀ t x (n + 1) z -
      sheChaosKernel w₀ t' x (n + 1) z) ^ 2) (orderedSimplexMeasure (n + 1)) :=
    (hmem1.sub hmem2).integrable_sq
  rw [integral_orderedSimplex_succ n hint_sq]
  let B_n : ℝ := M ^ 2 * (sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ)
  have hBn_nn : 0 ≤ B_n := by dsimp only [B_n]; have := sheChaosBase_pos T; positivity
  -- Past part (0, t') and tail part [t', t)
  let g₁ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun u ↦
    if 0 < u.1 ∧ u.1 < t' then
      B_n * (torusHeatKernel1D (t - u.1) (x - u.2) - torusHeatKernel1D (t' - u.1) (x - u.2)) ^ 2
    else 0
  let g₂ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun u ↦
    if t' ≤ u.1 ∧ u.1 < t then
      B_n * torusHeatKernel1D (t - u.1) (x - u.2) ^ 2
    else 0
  have hg₁_meas : Measurable g₁ := by
    have hcond : MeasurableSet {u : ℝ × UnitAddTorus (Fin 1) | 0 < u.1 ∧ u.1 < t'} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    refine Measurable.ite hcond ?_ measurable_const
    have hk1 : Measurable fun u : ℝ × UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t - u.1) (x - u.2) :=
      measurable_torusHeatKernel1D_joint.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
    have hk2 : Measurable fun u : ℝ × UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t' - u.1) (x - u.2) :=
      measurable_torusHeatKernel1D_joint.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
    exact measurable_const.mul ((hk1.sub hk2).pow_const 2)
  have hg₂_meas : Measurable g₂ := by
    have hcond : MeasurableSet {u : ℝ × UnitAddTorus (Fin 1) | t' ≤ u.1 ∧ u.1 < t} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    refine Measurable.ite hcond ?_ measurable_const
    have hk1 : Measurable fun u : ℝ × UnitAddTorus (Fin 1) ↦
        torusHeatKernel1D (t - u.1) (x - u.2) :=
      measurable_torusHeatKernel1D_joint.comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
    exact measurable_const.mul (hk1.pow_const 2)
  have hg₁_nn : ∀ u, 0 ≤ g₁ u := fun u ↦ by
    dsimp only [g₁]; split_ifs <;> [exact mul_nonneg hBn_nn (sq_nonneg _); exact le_rfl]
  have hg₂_nn : ∀ u, 0 ≤ g₂ u := fun u ↦ by
    dsimp only [g₂]; split_ifs <;> [exact mul_nonneg hBn_nn (sq_nonneg _); exact le_rfl]
  let h₁ : ℝ → ℝ := fun s ↦
    if 0 < s ∧ s < t' then
      B_n * ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2
    else 0
  let h₂ : ℝ → ℝ := fun s ↦
    if t' ≤ s ∧ s < t then
      B_n * ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) y ^ 2
    else 0
  have hh₁_nn : ∀ s, 0 ≤ h₁ s := fun s ↦ by
    dsimp only [h₁]; split_ifs <;> [exact mul_nonneg hBn_nn (integral_nonneg fun _ ↦ sq_nonneg _);
      exact le_rfl]
  have hh₂_nn : ∀ s, 0 ≤ h₂ s := fun s ↦ by
    dsimp only [h₂]; split_ifs <;> [exact mul_nonneg hBn_nn (integral_nonneg fun _ ↦ sq_nonneg _);
      exact le_rfl]
  have hh₁_int : Integrable h₁ volume := by
    have hind : h₁ = (Ioo (0 : ℝ) t').indicator (fun s ↦
        B_n * ∫ y : UnitAddTorus (Fin 1),
          (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2) := by
      ext s; by_cases hs : 0 < s ∧ s < t' <;> simp [h₁, hs, Set.mem_Ioo]
    rw [hind, integrable_indicator_iff measurableSet_Ioo]
    have hdom : IntegrableOn (fun s : ℝ ↦
        B_n * (2 * (Real.sqrt T + 1) * ((t - s) ^ (-(1 / 2 : ℝ)) + (t' - s) ^ (-(1 / 2 : ℝ)))))
        (Ioo 0 t') :=
      (((integrableOn_sub_rpow (by norm_num)).add (integrableOn_sub_rpow (by norm_num))).const_mul
        _).const_mul _
    refine hdom.mono' ?_ ?_
    · have hprod_meas : Measurable fun p : ℝ × UnitAddTorus (Fin 1) ↦
          (torusHeatKernel1D (t - p.1) p.2 - torusHeatKernel1D (t' - p.1) p.2) ^ 2 :=
        ((measurable_torusHeatKernel1D_joint.comp
            ((measurable_const.sub measurable_fst).prodMk measurable_snd)).sub
          (measurable_torusHeatKernel1D_joint.comp
            ((measurable_const.sub measurable_fst).prodMk measurable_snd))).pow_const 2
      exact (hprod_meas.stronglyMeasurable.integral_prod_right'.const_mul B_n).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1 : 0 < t - s := by linarith [hs.2]
      have h2 : 0 < t' - s := sub_pos.mpr hs.2
      rw [Real.norm_of_nonneg (mul_nonneg hBn_nn (integral_nonneg fun _ ↦ sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hBn_nn
      have hi1 : Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t - s) y ^ 2) :=
        ((continuous_torusHeatKernel1D h1).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t' - s) y ^ 2) :=
        ((continuous_torusHeatKernel1D h2).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : ∀ y : UnitAddTorus (Fin 1),
          (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2 ≤
            2 * (torusHeatKernel1D (t - s) y ^ 2 + torusHeatKernel1D (t' - s) y ^ 2) := fun y ↦ by
        nlinarith [sq_nonneg (torusHeatKernel1D (t - s) y + torusHeatKernel1D (t' - s) y)]
      have hmono := integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        ((hi1.add hi2).const_mul 2) (.of_forall hpt)
      simp only [Pi.add_apply] at hmono
      rw [integral_const_mul, integral_add hi1 hi2] at hmono
      have hb1 := integral_torusHeatKernel1D_sq_le_rpow h1 (by linarith [hs.1] : t - s ≤ T)
      have hb2 := integral_torusHeatKernel1D_sq_le_rpow h2 (by linarith [hs.1] : t' - s ≤ T)
      linarith
  have hh₂_int : Integrable h₂ volume := by
    have hind : h₂ = (Ico t' t).indicator
        (fun s ↦ B_n * ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) y ^ 2) := by
      ext s; by_cases hs : t' ≤ s ∧ s < t <;> simp [h₂, hs, Set.mem_Ico]
    rw [hind, integrable_indicator_iff measurableSet_Ico,
      integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm]
    have hdom : IntegrableOn (fun s : ℝ ↦
        B_n * ((Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ)))) (Ioo t' t) :=
      ((integrableOn_sub_rpow (by norm_num)).const_mul _).const_mul _
    refine hdom.mono' ?_ ?_
    · have hm : Measurable fun s : ℝ ↦ B_n * torusHeatKernel1D (2 * (t - s)) 0 :=
        measurable_const.mul (measurable_torusHeatKernel1D_joint.comp
          ((measurable_const.mul (measurable_const.sub measurable_id)).prodMk measurable_const))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [integral_torusHeatKernel1D_sq (sub_pos.mpr hs.2)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [Real.norm_of_nonneg (mul_nonneg hBn_nn (integral_nonneg fun _ ↦ sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (integral_torusHeatKernel1D_sq_le_rpow hts (by linarith [hs.1] : t - s ≤ T)) hBn_nn
  have hg₁_slices : ∀ s : ℝ, Integrable (fun y : UnitAddTorus (Fin 1) ↦ g₁ (s, y)) volume ∧
      ∫ y : UnitAddTorus (Fin 1), g₁ (s, y) ≤ h₁ s := fun s ↦ by
    by_cases hs : 0 < s ∧ s < t'
    · have h1 : 0 < t - s := by linarith [hs.2]
      have h2 : 0 < t' - s := sub_pos.mpr hs.2
      have hcont : Continuous fun y : UnitAddTorus (Fin 1) ↦ g₁ (s, y) := by
        have heq : (fun y : UnitAddTorus (Fin 1) ↦ g₁ (s, y)) =
            fun y ↦ B_n * (torusHeatKernel1D (t - s) (x - y) -
              torusHeatKernel1D (t' - s) (x - y)) ^ 2 := funext fun y ↦ by simp [g₁, hs]
        rw [heq]
        exact continuous_const.mul ((((continuous_torusHeatKernel1D h1).comp
          (continuous_const.sub continuous_id)).sub ((continuous_torusHeatKernel1D h2).comp
            (continuous_const.sub continuous_id))).pow 2)
      refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
      simp only [h₁, hs, and_self, ↓reduceIte]
      have heq : (fun y : UnitAddTorus (Fin 1) ↦ g₁ (s, y)) =
          fun y ↦ B_n * (torusHeatKernel1D (t - s) (y + -x) -
            torusHeatKernel1D (t' - s) (y + -x)) ^ 2 := funext fun y ↦ by
        simp only [g₁, hs, and_self, ↓reduceIte]
        rw [← torusHeatKernel1D_neg (t - s) (x - y), ← torusHeatKernel1D_neg (t' - s) (x - y),
          neg_sub, sub_eq_add_neg y x]
      rw [heq, integral_const_mul]
      exact le_of_eq (congrArg (B_n * ·) (integral_add_right_eq_self
        (fun y : UnitAddTorus (Fin 1) ↦
          (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2) (-x)))
    · have h0 : (fun y : UnitAddTorus (Fin 1) ↦ g₁ (s, y)) = 0 := funext fun y ↦ by simp [g₁, hs]
      rw [h0]; simp [h₁, hs]
  have hg₂_slices : ∀ s : ℝ, Integrable (fun y : UnitAddTorus (Fin 1) ↦ g₂ (s, y)) volume ∧
      ∫ y : UnitAddTorus (Fin 1), g₂ (s, y) ≤ h₂ s := fun s ↦ by
    by_cases hs : t' ≤ s ∧ s < t
    · have hts : 0 < t - s := sub_pos.mpr hs.2
      have hcont : Continuous fun y : UnitAddTorus (Fin 1) ↦ g₂ (s, y) := by
        have heq : (fun y : UnitAddTorus (Fin 1) ↦ g₂ (s, y)) =
            fun y ↦ B_n * torusHeatKernel1D (t - s) (x - y) ^ 2 := funext fun y ↦ by simp [g₂, hs]
        rw [heq]
        exact continuous_const.mul (((continuous_torusHeatKernel1D hts).comp
          (continuous_const.sub continuous_id)).pow 2)
      refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
      simp only [h₂, hs, and_self, ↓reduceIte]
      have heq : (fun y : UnitAddTorus (Fin 1) ↦ g₂ (s, y)) =
          fun y ↦ B_n * torusHeatKernel1D (t - s) (y + -x) ^ 2 := funext fun y ↦ by
        simp only [g₂, hs, and_self, ↓reduceIte]
        rw [← torusHeatKernel1D_neg (t - s) (x - y), neg_sub, sub_eq_add_neg y x]
      rw [heq, integral_const_mul]
      exact le_of_eq (congrArg (B_n * ·) (integral_add_right_eq_self
        (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t - s) y ^ 2) (-x)))
    · have h0 : (fun y : UnitAddTorus (Fin 1) ↦ g₂ (s, y)) = 0 := funext fun y ↦ by simp [g₂, hs]
      rw [h0]; simp [h₂, hs]
  obtain ⟨hg₁_int, hg₁_bd⟩ :=
    integrable_spacetime_of_slices hg₁_meas hg₁_nn hh₁_int hh₁_nn hg₁_slices
  obtain ⟨hg₂_int, hg₂_bd⟩ :=
    integrable_spacetime_of_slices hg₂_meas hg₂_nn hh₂_int hh₂_nn hg₂_slices
  have houter : ∫ u, (∫ w, (if ∀ k : Fin n, (w k).1 < u.1 then
        (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
          sheChaosKernel w₀ t' x (n + 1) (Fin.snoc w u)) ^ 2 else 0)
        ∂orderedSimplexMeasure n) ∂torusSpaceTimeMeasure 1 ≤
      ∫ u, (g₁ u + g₂ u) ∂torusSpaceTimeMeasure 1 := by
    refine integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun w ↦ by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (hg₁_int.add hg₂_int) (.of_forall fun u ↦ ?_)
    have hite_eq : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
        if ∀ k : Fin n, (w k).1 < u.1 then
          (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
            sheChaosKernel w₀ t' x (n + 1) (Fin.snoc w u)) ^ 2 else 0) =
        fun w ↦ (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
          sheChaosKernel w₀ t' x (n + 1) (Fin.snoc w u)) ^ 2 :=
      funext fun w ↦ sheChaosKernel_sub_succ_snoc_ite w₀ t t' x x n w u
    dsimp only
    rw [hite_eq]
    by_cases hu1 : 0 < u.1 ∧ u.1 < t'
    · have hu_t : 0 < u.1 ∧ u.1 < t := ⟨hu1.1, hu1.2.trans hlt⟩
      have hnot2 : ¬ (t' ≤ u.1 ∧ u.1 < t) := fun h ↦ not_le_of_gt hu1.2 h.1
      have hfun : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
          (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
            sheChaosKernel w₀ t' x (n + 1) (Fin.snoc w u)) ^ 2) =
          fun w ↦ (torusHeatKernel1D (t - u.1) (x - u.2) -
            torusHeatKernel1D (t' - u.1) (x - u.2)) ^ 2 *
            (sheChaosKernel w₀ u.1 u.2 n w) ^ 2 := funext fun w ↦ by
        simp only [sheChaosKernel_succ_snoc, hu_t, hu1, and_self, ↓reduceIte]; ring
      rw [hfun, integral_const_mul]
      simp only [g₁, g₂, hu1, hnot2, and_self, ↓reduceIte, add_zero]
      have hih := (memLp_and_integral_sheChaosKernel_sq_le hw₀ hM_nn hM hT hu1.1.le
        (hu_t.2.le.trans htT) u.2 n).2
      have hmono : M ^ 2 * (sheChaosBase T * Real.sqrt u.1) ^ n / Real.sqrt (n.factorial : ℝ) ≤
          B_n := by
        dsimp only [B_n]
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := sheChaosBase_pos T; positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_t.2.le) (sheChaosBase_pos T).le) n)
            (sq_nonneg M)) (by positivity)
      rw [mul_comm B_n]
      exact mul_le_mul_of_nonneg_left (hih.trans hmono) (sq_nonneg _)
    · by_cases hu2 : 0 < u.1 ∧ t' ≤ u.1 ∧ u.1 < t
      · have hu_t : 0 < u.1 ∧ u.1 < t := ⟨hu2.1, hu2.2.2⟩
        have hnot1 : ¬ (0 < u.1 ∧ u.1 < t') := fun h ↦ not_lt_of_ge hu2.2.1 h.2
        have hnot_lt' : ¬ u.1 < t' := not_lt.mpr hu2.2.1
        have hfun : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
              sheChaosKernel w₀ t' x (n + 1) (Fin.snoc w u)) ^ 2) =
            fun w ↦ torusHeatKernel1D (t - u.1) (x - u.2) ^ 2 *
              (sheChaosKernel w₀ u.1 u.2 n w) ^ 2 := funext fun w ↦ by
          simp only [sheChaosKernel_succ_snoc, hu_t, hnot_lt', and_false, and_self, ↓reduceIte,
            sub_zero, mul_pow]
        rw [hfun, integral_const_mul]
        simp only [g₁, g₂, hnot1, hu2.2.1, hu2.2.2, and_self, ↓reduceIte, zero_add]
        have hih := (memLp_and_integral_sheChaosKernel_sq_le hw₀ hM_nn hM hT hu2.1.le
          (hu2.2.2.le.trans htT) u.2 n).2
        have hmono : M ^ 2 * (sheChaosBase T * Real.sqrt u.1) ^ n / Real.sqrt (n.factorial : ℝ) ≤
            B_n := by
          dsimp only [B_n]
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := sheChaosBase_pos T; positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu2.2.2.le) (sheChaosBase_pos T).le) n)
              (sq_nonneg M)) (by positivity)
        rw [mul_comm B_n]
        exact mul_le_mul_of_nonneg_left (hih.trans hmono) (sq_nonneg _)
      · have hnot_t : ¬ (0 < u.1 ∧ u.1 < t) := fun h ↦ by
          by_cases hlt' : u.1 < t'
          · exact hu1 ⟨h.1, hlt'⟩
          · exact hu2 ⟨h.1, not_lt.mp hlt', h.2⟩
        have hnot_t' : ¬ (0 < u.1 ∧ u.1 < t') := hu1
        have hfun : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            (sheChaosKernel w₀ t x (n + 1) (Fin.snoc w u) -
              sheChaosKernel w₀ t' x (n + 1) (Fin.snoc w u)) ^ 2) = fun _ ↦ 0 := funext fun w ↦ by
          simp [sheChaosKernel_succ_snoc, hnot_t, hnot_t']
        rw [hfun, integral_zero]
        exact add_nonneg (hg₁_nn u) (hg₂_nn u)
  rw [integral_add hg₁_int hg₂_int] at houter
  refine houter.trans ((add_le_add hg₁_bd hg₂_bd).trans ?_)
  have hh₁_eval : ∫ s : ℝ, h₁ s = B_n * ∫ s in Ioc (0 : ℝ) t', ∫ y : UnitAddTorus (Fin 1),
      (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2 := by
    have hind : h₁ = (Ioo (0 : ℝ) t').indicator (fun s ↦ B_n * ∫ y : UnitAddTorus (Fin 1),
        (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2) := by
      ext s; by_cases hs : 0 < s ∧ s < t' <;> simp [h₁, hs, Set.mem_Ioo]
    rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hh₂_eval : ∫ s : ℝ, h₂ s = B_n * ∫ s in Ioc t' t, ∫ y : UnitAddTorus (Fin 1),
      torusHeatKernel1D (t - s) y ^ 2 := by
    have hind : h₂ = (Ico t' t).indicator (fun s ↦ B_n * ∫ y : UnitAddTorus (Fin 1),
        torusHeatKernel1D (t - s) y ^ 2) := by
      ext s; by_cases hs : t' ≤ s ∧ s < t <;> simp [h₂, hs, Set.mem_Ico]
    rw [hind, integral_indicator measurableSet_Ico, integral_const_mul,
      setIntegral_congr_set (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc)]
  rw [hh₁_eval, hh₂_eval]
  have hb1 := integral_torusHeatKernel1D_sub_sq_time ht'0 htt
  have hb2 := integral_torusHeatKernel1D_sq_tail htt
  have hdiff_le : t - t' ≤ Real.sqrt T * (t - t') ^ (1 / 2 : ℝ) := by
    have hdiff_nn : 0 ≤ t - t' := sub_nonneg.mpr htt
    have hsq : Real.sqrt (t - t') ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
    calc t - t' = Real.sqrt (t - t') * Real.sqrt (t - t') := (Real.mul_self_sqrt hdiff_nn).symm
      _ ≤ Real.sqrt T * Real.sqrt (t - t') := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      _ = Real.sqrt T * (t - t') ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow (t - t')]
  calc B_n * (∫ s in Ioc (0 : ℝ) t', ∫ y : UnitAddTorus (Fin 1),
          (torusHeatKernel1D (t - s) y - torusHeatKernel1D (t' - s) y) ^ 2) +
        B_n * (∫ s in Ioc t' t, ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) y ^ 2)
      ≤ B_n * (2 * (t - t') ^ (1 / 2 : ℝ)) + B_n * ((t - t') + (t - t') ^ (1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 hBn_nn) (mul_le_mul_of_nonneg_left hb2 hBn_nn)
    _ ≤ B_n * (2 * (t - t') ^ (1 / 2 : ℝ)) +
          B_n * (Real.sqrt T * (t - t') ^ (1 / 2 : ℝ) + (t - t') ^ (1 / 2 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hdiff_le le_rfl) hBn_nn)
    _ = (3 + Real.sqrt T) * M ^ 2 *
          ((sheChaosBase T * Real.sqrt t) ^ n / Real.sqrt (n.factorial : ℝ)) *
          (t - t') ^ (1 / 2 : ℝ) := by dsimp only [B_n]; ring

/-- Unified space-time $L^2(\Delta_{n+1})$ increment norm bound along `squareMap Δ hΔ.le` for
any $0 < \Delta \le T$: covers both global Kolmogorov regularity ($\Delta = T$) and small-slab
deviation scaling ($\Delta \le \min(1, T)$). -/
public theorem norm_toLp_sheChaosKernel_sub_squareMap_le {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {Δ T : ℝ} (hΔ : 0 < Δ) (hΔT : Δ ≤ T)
    (a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (n : ℕ) :
    let za := squareMap Δ hΔ.le a
    let zb := squareMap Δ hΔ.le b
    ‖(memLp_sheChaosKernel hw₀ (hΔ.le.trans hΔT) za.1.2.1 (za.1.2.2.trans hΔT) za.2
        (n + 1)).toLp _ -
      (memLp_sheChaosKernel hw₀ (hΔ.le.trans hΔT) zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2
        (n + 1)).toLp _‖ ≤
      M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
        ((sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) *
        squareDist a b ^ (1 / 4 : ℝ) := by
  intro za zb
  have hT : 0 ≤ T := hΔ.le.trans hΔT
  let ha := memLp_sheChaosKernel hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) za.2 (n + 1)
  let hmid := memLp_sheChaosKernel hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) zb.2 (n + 1)
  let hb := memLp_sheChaosKernel hw₀ hT zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2 (n + 1)
  have htri : ‖ha.toLp _ - hb.toLp _‖ ≤ ‖ha.toLp _ - hmid.toLp _‖ + ‖hmid.toLp _ - hb.toLp _‖ := by
    have h1 := norm_add_le (ha.toLp _ - hmid.toLp _) (hmid.toLp _ - hb.toLp _)
    rwa [sub_add_sub_cancel] at h1
  let F_n : ℝ := (sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)
  have hFn_nn : 0 ≤ F_n := by dsimp only [F_n]; have := sheChaosBase_pos T; positivity
  have hFn_sq : F_n ^ 2 = (sheChaosBase T * Real.sqrt Δ) ^ n / Real.sqrt (n.factorial : ℝ) := by
    dsimp only [F_n]
    have hbase_nn : 0 ≤ sheChaosBase T * Real.sqrt Δ := by
      have := sheChaosBase_pos T; positivity
    have hfact_nn : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    have hexp1 : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
    have hexp2 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [div_pow, ← Real.rpow_natCast (_ ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hbase_nn, hexp1,
      Real.rpow_natCast, ← Real.rpow_natCast ((n.factorial : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hfact_nn, hexp2, ← Real.sqrt_eq_rpow]
  have hsp_norm : ‖ha.toLp _ - hmid.toLp _‖ ≤
      M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ)) * F_n * squareDist a b ^ (1 / 4 : ℝ) := by
    have hsq : ‖ha.toLp _ - hmid.toLp _‖ ^ 2 =
        ∫ z, (sheChaosKernel w₀ za.1.1 za.2 (n + 1) z -
          sheChaosKernel w₀ za.1.1 zb.2 (n + 1) z) ^ 2 ∂orderedSimplexMeasure (n + 1) := by
      rw [← MemLp.toLp_sub ha hmid, norm_sq_toLp_eq_integral_sq (ha.sub hmid)]; rfl
    have hzb_eq : zb.2 = za.2 - torusQuotient 1 (fun _ ↦ a.2.1 - b.2.1) := by
      ext i
      rw [Pi.sub_apply, show za.2 i = (a.2.1 : AddCircle (1 : ℝ)) by simp [za, torusQuotient_apply],
        show zb.2 i = (b.2.1 : AddCircle (1 : ℝ)) by simp [zb, torusQuotient_apply],
        torusQuotient_apply, QuotientAddGroup.mk_sub]; abel
    have hbd_sp := integral_sheChaosKernel_sub_space_sq_le hw₀ hM_nn hM hT za.1.2.1
      (za.1.2.2.trans hΔT) za.2 (a.2.1 - b.2.1) n
    rw [← hzb_eq] at hbd_sp
    have hmono1 : (sheChaosBase T * Real.sqrt za.1.1) ^ n ≤ (sheChaosBase T * Real.sqrt Δ) ^ n :=
      pow_le_pow_left₀ (by have := sheChaosBase_pos T; positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt za.1.2.2) (sheChaosBase_pos T).le) n
    have hmono2 : za.1.1 ^ (1 / 4 : ℝ) ≤ Δ ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow za.1.2.1 za.1.2.2 (by positivity)
    have hmono3 : |a.2.1 - b.2.1| ^ (1 / 2 : ℝ) ≤ squareDist a b ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [squareDist_eq]; exact le_max_right _ _) (by positivity)
    have hsq_le : ‖ha.toLp _ - hmid.toLp _‖ ^ 2 ≤
        (M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ)) * F_n * squareDist a b ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [hsq]; refine hbd_sp.trans ?_
      have hle1 : 32 * M ^ 2 * ((sheChaosBase T * Real.sqrt za.1.1) ^ n /
            Real.sqrt (n.factorial : ℝ)) * za.1.1 ^ (1 / 4 : ℝ) * |a.2.1 - b.2.1| ^ (1 / 2 : ℝ) ≤
          32 * M ^ 2 * ((sheChaosBase T * Real.sqrt Δ) ^ n / Real.sqrt (n.factorial : ℝ)) *
            Δ ^ (1 / 4 : ℝ) * squareDist a b ^ (1 / 2 : ℝ) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hmono1 (by positivity)) (by positivity))
          hmono2 (by have := za.1.2.1; positivity) (by have := sheChaosBase_pos T; positivity))
          hmono3 (by positivity) (by have := sheChaosBase_pos T; positivity)
      refine hle1.trans_eq ?_
      have hexp_d : (1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 4 : ℝ) := by norm_num
      have hexp_s : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      conv_rhs =>
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          ← Real.rpow_natCast (Δ ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hΔ.le, hexp_d,
          ← Real.rpow_natCast (squareDist a b ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul (squareDist_nonneg a b), hexp_s, hFn_sq]
      ring
    have hrhs_nn : 0 ≤ M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ)) * F_n *
        squareDist a b ^ (1 / 4 : ℝ) := by have := squareDist_nonneg a b; positivity
    nlinarith [norm_nonneg (ha.toLp _ - hmid.toLp _), hsq_le, hrhs_nn]
  have htm_norm : ‖hmid.toLp _ - hb.toLp _‖ ≤
      M * (Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) * F_n * squareDist a b ^ (1 / 4 : ℝ) := by
    have hsq : ‖hmid.toLp _ - hb.toLp _‖ ^ 2 =
        ∫ z, (sheChaosKernel w₀ za.1.1 zb.2 (n + 1) z -
          sheChaosKernel w₀ zb.1.1 zb.2 (n + 1) z) ^ 2 ∂orderedSimplexMeasure (n + 1) := by
      rw [← MemLp.toLp_sub hmid hb, norm_sq_toLp_eq_integral_sq (hmid.sub hb)]; rfl
    have habs_time : |za.1.1 - zb.1.1| = Δ * |a.1.1 - b.1.1| := by
      rw [show za.1.1 = Δ * a.1.1 from squareMap_fst Δ hΔ.le a,
        show zb.1.1 = Δ * b.1.1 from squareMap_fst Δ hΔ.le b, ← mul_sub, abs_mul, abs_of_pos hΔ]
    have hmono_t : ∀ {t : ℝ}, t ≤ Δ →
        (sheChaosBase T * Real.sqrt t) ^ n ≤ (sheChaosBase T * Real.sqrt Δ) ^ n := fun ht ↦
      pow_le_pow_left₀ (by have := sheChaosBase_pos T; positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (sheChaosBase_pos T).le) n
    have hbd_tm : ∫ z, (sheChaosKernel w₀ za.1.1 zb.2 (n + 1) z -
          sheChaosKernel w₀ zb.1.1 zb.2 (n + 1) z) ^ 2 ∂orderedSimplexMeasure (n + 1) ≤
        (3 + Real.sqrt T) * M ^ 2 *
          ((sheChaosBase T * Real.sqrt Δ) ^ n / Real.sqrt (n.factorial : ℝ)) *
          |za.1.1 - zb.1.1| ^ (1 / 2 : ℝ) := by
      rcases le_total zb.1.1 za.1.1 with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (integral_sheChaosKernel_sub_time_sq_le hw₀ hM_nn hM hT zb.1.2.1 hle
          (za.1.2.2.trans hΔT) zb.2 n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hmono_t za.1.2.2) (by positivity))
          (by positivity)) (by positivity))
      · have hswap : (fun z ↦ (sheChaosKernel w₀ za.1.1 zb.2 (n + 1) z -
            sheChaosKernel w₀ zb.1.1 zb.2 (n + 1) z) ^ 2) = fun z ↦
            (sheChaosKernel w₀ zb.1.1 zb.2 (n + 1) z -
              sheChaosKernel w₀ za.1.1 zb.2 (n + 1) z) ^ 2 := funext fun z ↦ by ring
        rw [hswap, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (integral_sheChaosKernel_sub_time_sq_le hw₀ hM_nn hM hT za.1.2.1 hle
          (zb.1.2.2.trans hΔT) zb.2 n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hmono_t zb.1.2.2) (by positivity))
          (by positivity)) (by positivity))
    have hsq_le : ‖hmid.toLp _ - hb.toLp _‖ ^ 2 ≤
        (M * (Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) * F_n *
          squareDist a b ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [hsq]; refine hbd_tm.trans ?_
      rw [habs_time, Real.mul_rpow hΔ.le (abs_nonneg _)]
      have hmono3 : |a.1.1 - b.1.1| ^ (1 / 2 : ℝ) ≤ squareDist a b ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _)
          (by rw [squareDist_eq]; exact le_max_left _ _) (by positivity)
      have hle1 : (3 + Real.sqrt T) * M ^ 2 * ((sheChaosBase T * Real.sqrt Δ) ^ n /
            Real.sqrt (n.factorial : ℝ)) * (Δ ^ (1 / 2 : ℝ) * |a.1.1 - b.1.1| ^ (1 / 2 : ℝ)) ≤
          (3 + Real.sqrt T) * M ^ 2 * ((sheChaosBase T * Real.sqrt Δ) ^ n /
            Real.sqrt (n.factorial : ℝ)) * (Δ ^ (1 / 2 : ℝ) * squareDist a b ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono3 (by positivity))
          (by have := sheChaosBase_pos T; positivity)
      refine hle1.trans_eq ?_
      have hexp_d : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      conv_rhs =>
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (Δ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hΔ.le, hexp_d,
          ← Real.rpow_natCast (squareDist a b ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul (squareDist_nonneg a b), hexp_d, hFn_sq]
      ring
    have hrhs_nn : 0 ≤ M * (Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) * F_n *
        squareDist a b ^ (1 / 4 : ℝ) := by have := squareDist_nonneg a b; positivity
    nlinarith [norm_nonneg (hmid.toLp _ - hb.toLp _), hsq_le, hrhs_nn]
  calc ‖ha.toLp _ - hb.toLp _‖
      ≤ ‖ha.toLp _ - hmid.toLp _‖ + ‖hmid.toLp _ - hb.toLp _‖ := htri
    _ ≤ M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ)) * F_n * squareDist a b ^ (1 / 4 : ℝ) +
          M * (Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) * F_n *
            squareDist a b ^ (1 / 4 : ℝ) := add_le_add hsp_norm htm_norm
    _ = M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
          F_n * squareDist a b ^ (1 / 4 : ℝ) := by ring

end IncrementBounds

end ProbabilityTheory.KpzColeHopf
