module

public import PaperLib.Probability.RandomMatrixUniversality.GueBulkMean

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Bulk GUE Half-Line Counting Variance Asymptotic

Pure-proof under standard Lean axioms of the Costin--Lebowitz / Gustavsson logarithmic
counting-variance asymptotic
`Var(N_{[t, ∞)}(W_N)) = log N / (2 π²) + O(1)` uniformly on compact bulk intervals
`[-2 + δ, 2 - δ] ⊂ (-2, 2)`, together with the ratio limit
`Var(N_{[t_n, ∞)}(W_{n+1})) / (log (n + 1) / (2 π²)) → 1`.

The double integral `∫_{X ≥ T} ∫_{Y < T} K_N(X, Y)² dY dX` (`T = √(N / 2) t`) is split into:
1. **Far-away region** `X - Y ≥ √(N / 2) δ₀`: bounded by `4 / δ₀² = O(1)` via
   `far_hermiteKernel_sq_integral_le` (Christoffel--Darboux + `∫ ψ_n² = 1`, zero edge asymptotics).
2. **Near-diagonal region** `X - Y ≤ 1 / √(2 N)`: area `1 / (2 N)` and `K_N(X, Y)² ≤ O(N)` via
   `hermiteKernel_sq_le_mul_diag` + `exists_abs_hermiteKernel_diag_sub_semicircle_le`, contributing
   `O(1)`.
3. **Mesoscopic bulk triangle** `1 / N ≤ u + v ≤ δ₀` (`X = √(N / 2)(t + u)`,
   `Y = √(N / 2)(t - v)`): both `t + u` and `t - v` stay strictly in the bulk, where
   `exists_abs_hermiteKernel_offDiag_sub_sin_le`, `leading_log_double_integral`,
   `inv_sum_double_integral_le`, and `abs_oscillatory_double_integral_le` yield
   `log N / (2 π²) + O(1)`.

## Main declarations

* `ProbabilityTheory.exists_abs_variance_hermiteKernel_Ici_sub_log_le`: uniform `O(1)` error bound
  for the half-line Hermite counting variance on `[-2 + δ, 2 - δ]`.
* `ProbabilityTheory.tendsto_variance_hermiteKernel_Ici_div_log`: ratio convergence
  `Var(N_{[t_n, ∞)}) / (log (n + 1) / (2 π²)) → 1` along any bulk sequence `t_n → u ∈ (-2, 2)`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped BigOperators

namespace ProbabilityTheory

private lemma rescaled_inner_y_integral_eq {N : ℕ} {s t δ₀ u : ℝ} (hs_pos : 0 < s) :
    ∫ Y in (s * u + s * t - s * δ₀)..(min (s * t) (s * u + s * t - s / (N : ℝ))),
      hermiteKernel N (s * (t + u)) Y ^ 2 =
      s * ∫ v in (max (0 : ℝ) (1 / (N : ℝ) - u))..(δ₀ - u),
        hermiteKernel N (s * (t + u)) (s * (t - v)) ^ 2 := by
  have hcov_v := intervalIntegral.integral_comp_mul_add
    (f := fun Y : ℝ ↦ hermiteKernel N (s * (t + u)) Y ^ 2) (neg_ne_zero.mpr hs_pos.ne') (s * t)
    (a := max (0 : ℝ) (1 / (N : ℝ) - u)) (b := δ₀ - u)
  have hlim1 : -s * max (0 : ℝ) (1 / (N : ℝ) - u) + s * t =
      min (s * t) (s * u + s * t - s / (N : ℝ)) := by
    rcases le_total (0 : ℝ) (1 / (N : ℝ) - u) with h | h
    · rw [max_eq_right h, min_eq_right (by
        have hsu : s * u ≤ s / (N : ℝ) := by
          calc s * u ≤ s * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
            _ = s / (N : ℝ) := by ring
        linarith)]
      ring
    · rw [max_eq_left h, min_eq_left (by
        have hsu : s / (N : ℝ) ≤ s * u := by
          calc s / (N : ℝ) = s * (1 / (N : ℝ)) := by ring
            _ ≤ s * u := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        linarith)]
      ring
  have hlim2 : -s * (δ₀ - u) + s * t = s * u + s * t - s * δ₀ := by ring
  rw [hlim1, hlim2, intervalIntegral.integral_symm (s * u + s * t - s * δ₀)
    (min (s * t) (s * u + s * t - s / (N : ℝ)))] at hcov_v
  have harg_v : ∀ v : ℝ, -s * v + s * t = s * (t - v) := fun v ↦ by ring
  simp_rw [harg_v] at hcov_v
  rw [smul_eq_mul, inv_neg, neg_mul, mul_neg, neg_neg] at hcov_v
  rw [hcov_v, mul_inv_cancel_left₀ hs_pos.ne']

private lemma split_Ici_at_right (T R : ℝ) (hR : 0 ≤ R) :
    Ici T = Icc T (T + R) ∪ Ioi (T + R) ∧ Disjoint (Icc T (T + R)) (Ioi (T + R)) := by
  refine ⟨?_, Set.disjoint_left.mpr fun X h1 h2 ↦ not_lt.mpr h1.2 h2⟩
  ext X; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
  constructor
  · intro hX; rcases le_or_gt X (T + R) with h | h <;> [exact Or.inl ⟨hX, h⟩; exact Or.inr h]
  · rintro (⟨hX, _⟩ | hX) <;> linarith

private lemma continuous_intervalIntegral_hermiteKernel_sq (N : ℕ) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun X : ℝ ↦ ∫ Y in (a X)..(b X), hermiteKernel N X Y ^ 2) := by
  have hIoc_cont : ∀ j k : ℕ, Continuous (fun p : ℝ × ℝ ↦
      ∫ Y in p.1..p.2, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) := fun j k ↦ by
    have hf_int : Integrable (fun Y : ℝ ↦
        TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) volume :=
      (TauCeti.memLp_two_hermiteFunction j).integrable_mul (TauCeti.memLp_two_hermiteFunction k)
    have hsplit : (fun p : ℝ × ℝ ↦
        ∫ Y in p.1..p.2, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) =
        fun p ↦ (∫ Y in (0 : ℝ)..p.2,
            TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) -
          ∫ Y in (0 : ℝ)..p.1, TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y := by
      funext p
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hf_int.intervalIntegrable (a := (0 : ℝ)) (b := p.1))
        (hf_int.intervalIntegrable (a := p.1) (b := p.2))
      linarith
    rw [hsplit]
    have hprim := intervalIntegral.continuous_primitive (fun a b ↦ hf_int.intervalIntegrable) 0
    exact (hprim.comp continuous_snd).sub (hprim.comp continuous_fst)
  simp_rw [intervalIntegral_hermiteKernel_sq_eq_sum]
  have hterm : ∀ j k : ℕ, Continuous (fun X : ℝ ↦
      (TauCeti.hermiteFunction j X * TauCeti.hermiteFunction k X) *
        ∫ Y in (a X)..(b X),
          TauCeti.hermiteFunction j Y * TauCeti.hermiteFunction k Y) := fun j k ↦
    ((TauCeti.continuous_hermiteFunction j).mul (TauCeti.continuous_hermiteFunction k)).mul
      ((hIoc_cont j k).comp (ha.prodMk hb))
  fun_prop

/-- Three-region decomposition of `∫_{X ≥ T} ∫_{Y < T} K_N(X, Y)² dY dX` into far-away,
mesoscopic (rescaled into `(u, v)` coordinates), and near-diagonal integrals. -/
private lemma split_variance_integral {N : ℕ} (hN1 : 1 ≤ N) {t δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hε_le_δ₀ : 1 / (N : ℝ) ≤ δ₀) :
    let s := Real.sqrt ((N : ℝ) / 2)
    let T := s * t
    let R_far := s * δ₀
    let R_near := s / (N : ℝ)
    (∫ X in Ici T, ∫ Y in (Ici T)ᶜ, hermiteKernel N X Y ^ 2) =
      (∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2) +
      (∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (1 / (N : ℝ) - u))..(δ₀ - u),
        (s * hermiteKernel N (s * (t + u)) (s * (t - v))) ^ 2) +
      (∫ X in T..(T + R_near), ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2) := by
  intro s T R_far R_near
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs_pos : 0 < s := by positivity
  have hR_near_pos : 0 < R_near := by positivity
  have hR_far_pos : 0 < R_far := by positivity
  have hR_near_le_far : R_near ≤ R_far := by
    simp only [R_near, R_far]; rw [div_le_iff₀ hNpos]
    nlinarith [(div_le_iff₀ hNpos).mp hε_le_δ₀]
  have hsplit_inner : ∀ X : ℝ,
      ∫ Y in (Ici T)ᶜ, hermiteKernel N X Y ^ 2 =
        (∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2) +
        (∫ Y in (Iio T ∩ Ioc (X - R_far) (X - R_near)), hermiteKernel N X Y ^ 2) +
        (∫ Y in (Iio T ∩ Ioi (X - R_near)), hermiteKernel N X Y ^ 2) := fun X ↦ by
    rw [Set.compl_Ici]
    have hint : ∀ S : Set ℝ, IntegrableOn (fun Y ↦ hermiteKernel N X Y ^ 2) S volume :=
      fun S ↦ (hermiteKernel_sq_integrable_snd N X).integrableOn
    have hS1 : Iio T = (Iio T ∩ Iic (X - R_far)) ∪ (Iio T ∩ Ioi (X - R_far)) := by
      ext Y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun hY ↦ (le_or_gt Y (X - R_far)).elim (fun h ↦ Or.inl ⟨hY, h⟩)
        (fun h ↦ Or.inr ⟨hY, h⟩), fun h ↦ h.elim And.left And.left⟩
    have hS2 : Iio T ∩ Ioi (X - R_far) =
        (Iio T ∩ Ioc (X - R_far) (X - R_near)) ∪ (Iio T ∩ Ioi (X - R_near)) := by
      ext Y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      refine ⟨fun ⟨hY, hgt⟩ ↦ (le_or_gt Y (X - R_near)).elim
        (fun h ↦ Or.inl ⟨hY, hgt, h⟩) (fun h ↦ Or.inr ⟨hY, h⟩), ?_⟩
      rintro (⟨hY, hgt, _⟩ | ⟨hY, hgt⟩)
      · exact ⟨hY, hgt⟩
      · exact ⟨hY, lt_of_le_of_lt (by linarith) hgt⟩
    have hd1 : Disjoint (Iio T ∩ Iic (X - R_far)) (Iio T ∩ Ioi (X - R_far)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.2
    have hd2 : Disjoint (Iio T ∩ Ioc (X - R_far) (X - R_near)) (Iio T ∩ Ioi (X - R_near)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.2 h2.2
    conv_lhs =>
      rw [hS1, setIntegral_union hd1 (measurableSet_Iio.inter measurableSet_Ioi) (hint _) (hint _),
        hS2, setIntegral_union hd2 (measurableSet_Iio.inter measurableSet_Ioi) (hint _) (hint _),
        ← add_assoc]
  let f_far : ℝ → ℝ := fun X ↦ ∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2
  let f_meso : ℝ → ℝ :=
    fun X ↦ ∫ Y in (Iio T ∩ Ioc (X - R_far) (X - R_near)), hermiteKernel N X Y ^ 2
  let f_near : ℝ → ℝ := fun X ↦ ∫ Y in (Iio T ∩ Ioi (X - R_near)), hermiteKernel N X Y ^ 2
  have hf_tot_int :
      IntegrableOn (fun X ↦ ∫ Y in (Ici T)ᶜ, hermiteKernel N X Y ^ 2) (Ici T) volume :=
    (integrable_setIntegral_hermiteKernel_sq N (Ici T)ᶜ).integrableOn
  have hf_meso_zero : ∀ X : ℝ, T + R_far ≤ X → f_meso X = 0 := fun X hX ↦ by
    have hemp : Iio T ∩ Ioc (X - R_far) (X - R_near) = ∅ := by
      ext Y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    simp [f_meso, hemp]
  have hf_near_zero : ∀ X : ℝ, T + R_near ≤ X → f_near X = 0 := fun X hX ↦ by
    have hemp : Iio T ∩ Ioi (X - R_near) = ∅ := by
      ext Y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2⟩; linarith
    simp [f_near, hemp]
  have hf_meso_eq_int : ∀ X ∈ Icc T (T + R_far),
      f_meso X = ∫ Y in (X - R_far)..(min T (X - R_near)), hermiteKernel N X Y ^ 2 := fun X hX ↦ by
    have hle : X - R_far ≤ min T (X - R_near) := le_min (by linarith [hX.2]) (by linarith)
    rw [intervalIntegral.integral_of_le hle]
    have hset : Iio T ∩ Ioc (X - R_far) (X - R_near) =ᵐ[volume]
        Ioc (X - R_far) (min T (X - R_near)) := by
      have hdiff : ∀ᵐ Y : ℝ ∂volume, Y ≠ T := by rw [ae_iff]; simp
      filter_upwards [hdiff] with Y hYT
      rcases le_or_gt (X - R_near) T with h | h
      · rw [min_eq_right h]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (h2.trans h) hYT, h1, h2⟩⟩
      · rw [min_eq_left h.le]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1.le⟩,
          fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h2 hYT, h1, h2.trans h.le⟩⟩
    exact setIntegral_congr_set hset
  have hf_near_eq_int : ∀ X ∈ Icc T (T + R_near),
      f_near X = ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2 := fun X hX ↦ by
    rw [intervalIntegral.integral_of_le (by linarith [hX.2])]
    have hset : Iio T ∩ Ioi (X - R_near) =ᵐ[volume] Ioc (X - R_near) T := by
      have hdiff : ∀ᵐ Y : ℝ ∂volume, Y ≠ T := by rw [ae_iff]; simp
      filter_upwards [hdiff] with Y hYT
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h2 hYT, h1⟩⟩
    exact setIntegral_congr_set hset
  have hf_meso_int : IntegrableOn f_meso (Ici T) volume := by
    have hcont := continuous_intervalIntegral_hermiteKernel_sq N
      (a := fun X ↦ X - R_far) (b := fun X ↦ min T (X - R_near))
      (continuous_id.sub continuous_const)
      (continuous_const.min (continuous_id.sub continuous_const))
    have hsub_int := (hcont.integrableOn_Icc (μ := volume)).congr_fun
      (fun X hX ↦ (hf_meso_eq_int X hX).symm) measurableSet_Icc
    rw [(split_Ici_at_right T R_far hR_far_pos.le).1]
    exact hsub_int.union ((integrableOn_zero (μ := volume) (s := Ioi (T + R_far))).congr_fun
      (fun X hX ↦ (hf_meso_zero X (le_of_lt hX)).symm) measurableSet_Ioi)
  have hf_near_int : IntegrableOn f_near (Ici T) volume := by
    have hcont := continuous_intervalIntegral_hermiteKernel_sq N
      (a := fun X ↦ X - R_near) (b := fun _ ↦ T)
      (continuous_id.sub continuous_const) continuous_const
    have hsub_int := (hcont.integrableOn_Icc (μ := volume)).congr_fun
      (fun X hX ↦ (hf_near_eq_int X hX).symm) measurableSet_Icc
    rw [(split_Ici_at_right T R_near hR_near_pos.le).1]
    exact hsub_int.union ((integrableOn_zero (μ := volume) (s := Ioi (T + R_near))).congr_fun
      (fun X hX ↦ (hf_near_zero X (le_of_lt hX)).symm) measurableSet_Ioi)
  have hf_far_int : IntegrableOn f_far (Ici T) volume := by
    have heq : ∀ X, f_far X = (∫ Y in (Ici T)ᶜ, hermiteKernel N X Y ^ 2) - (f_meso X + f_near X) :=
      fun X ↦ by linarith [hsplit_inner X]
    exact (hf_tot_int.sub (hf_meso_int.add hf_near_int)).congr_fun
      (fun X _ ↦ (heq X).symm) measurableSet_Ici
  have hsplit_outer :
      (∫ X in Ici T, ∫ Y in (Ici T)ᶜ, hermiteKernel N X Y ^ 2) =
        (∫ X in Ici T, f_far X) + (∫ X in Ici T, f_meso X) + (∫ X in Ici T, f_near X) := by
    have heq : EqOn (fun X ↦ ∫ Y in (Ici T)ᶜ, hermiteKernel N X Y ^ 2)
        (fun X ↦ (f_far X + f_meso X) + f_near X) (Ici T) := fun X _ ↦ hsplit_inner X
    rw [setIntegral_congr_fun measurableSet_Ici heq,
      integral_add (f := fun X ↦ f_far X + f_meso X) (g := f_near)
        (hf_far_int.add hf_meso_int) hf_near_int,
      integral_add (f := f_far) (g := f_meso) hf_far_int hf_meso_int]
  have hnear_eq :
      ∫ X in Ici T, f_near X =
        ∫ X in T..(T + R_near), ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2 := by
    have hsp := split_Ici_at_right T R_near hR_near_pos.le
    have hzero_tail : ∫ X in Ioi (T + R_near), f_near X = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ hf_near_zero X (le_of_lt hX)
    have hsub1 : Icc T (T + R_near) ⊆ Ici T := fun X hX ↦ hX.1
    have hsub2 : Ioi (T + R_near) ⊆ Ici T := fun X (hX : T + R_near < X) ↦ by
      change T ≤ X; linarith
    rw [hsp.1, setIntegral_union hsp.2 measurableSet_Ioi
      (hf_near_int.mono_set hsub1) (hf_near_int.mono_set hsub2),
      hzero_tail, add_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : T ≤ T + R_near)]
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    rw [Set.uIcc_of_le (by linarith : T ≤ T + R_near)] at hX
    exact hf_near_eq_int X hX
  have hmeso_eq :
      ∫ X in Ici T, f_meso X =
        ∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (1 / (N : ℝ) - u))..(δ₀ - u),
          (s * hermiteKernel N (s * (t + u)) (s * (t - v))) ^ 2 := by
    have hsp := split_Ici_at_right T R_far hR_far_pos.le
    have hzero_tail : ∫ X in Ioi (T + R_far), f_meso X = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ hf_meso_zero X (le_of_lt hX)
    have hsub1 : Icc T (T + R_far) ⊆ Ici T := fun X hX ↦ hX.1
    have hsub2 : Ioi (T + R_far) ⊆ Ici T := fun X (hX : T + R_far < X) ↦ by
      change T ≤ X; linarith
    rw [hsp.1, setIntegral_union hsp.2 measurableSet_Ioi
      (hf_meso_int.mono_set hsub1) (hf_meso_int.mono_set hsub2),
      hzero_tail, add_zero, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : T ≤ T + R_far)]
    have hcov_u := intervalIntegral.integral_comp_mul_add (f := f_meso) hs_pos.ne' T
      (a := (0 : ℝ)) (b := δ₀)
    have hTu : s * 0 + T = T ∧ s * δ₀ + T = T + R_far := ⟨by ring, by simp only [R_far]; ring⟩
    rw [hTu.1, hTu.2] at hcov_u
    have hrew_u : ∫ X in T..(T + R_far), f_meso X =
        ∫ u in (0 : ℝ)..δ₀, s * f_meso (s * u + T) := by
      rw [intervalIntegral.integral_const_mul, hcov_u, smul_eq_mul,
        mul_inv_cancel_left₀ hs_pos.ne']
    rw [hrew_u]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hδ₀_pos.le] at hu
    have hX_mem : s * u + T ∈ Icc T (T + R_far) :=
      ⟨by nlinarith [hu.1], by simp only [R_far]; nlinarith [hu.2]⟩
    rw [hf_meso_eq_int (s * u + T) hX_mem]
    have hX_eq : s * u + s * t = s * (t + u) := by ring
    dsimp only [T, R_far, R_near]
    rw [show hermiteKernel N (s * u + s * t) = hermiteKernel N (s * (t + u)) by rw [hX_eq],
      rescaled_inner_y_integral_eq hs_pos, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by ring
  rw [hsplit_outer, hmeso_eq, hnear_eq]

/-- Pointwise off-diagonal comparison on `{u ≥ 0, v ≥ 0, 1/N ≤ u + v ≤ δ₀}` between the rescaled
squared Hermite kernel and `sin(Φ_N(θ₁) - Φ_N(θ₂))² / (π² (u + v)²)`. -/
private lemma mesoscopic_kernel_sq_sub_sin_sq_le {N : ℕ} (hN1 : 1 ≤ N) {δ₀ δθ Co t : ℝ}
    (hδ₀_pos : 0 < δ₀) (hCo_pos : 0 < Co)
    (hoff : ∀ θ₁ ∈ Icc δθ (Real.pi - δθ), ∀ θ₂ ∈ Icc δθ (Real.pi - δθ), θ₁ ≠ θ₂ →
      |hermiteKernel N (Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁)
          (Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂) -
        Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
          (Real.pi * (Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁ -
            Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂))| ≤
      Co * (1 / ((N : ℝ) * |Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁ -
          Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂|) + 1 / Real.sqrt (N : ℝ)))
    (hbulk_z : ∀ z ∈ Icc (t - δ₀) (t + δ₀),
      |z / 2| ≤ 1 - δ₀ / 2 ∧ Real.arccos (z / 2) ∈ Icc δθ (Real.pi - δθ))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) δ₀)
    (hv : v ∈ Icc (max (0 : ℝ) (1 / (N : ℝ) - u)) (δ₀ - u)) :
    let s := Real.sqrt ((N : ℝ) / 2)
    |(s * hermiteKernel N (s * (t + u)) (s * (t - v))) ^ 2 -
        Real.sin (hermiteBulkPhase N (Real.arccos ((t + u) / 2)) -
          hermiteBulkPhase N (Real.arccos ((t - v) / 2))) ^ 2 /
          (Real.pi ^ 2 * (u + v) ^ 2)| ≤
      (2 * Co / Real.pi + 2 * Co ^ 2) * (1 / ((N : ℝ) * (u + v) ^ 2)) +
      (2 * Co / Real.pi + 2 * Co ^ 2) * (1 / (u + v)) +
      2 * Co ^ 2 := by
  intro s
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hs_pos : 0 < s := by positivity
  have hv_lo : max (0 : ℝ) (1 / (N : ℝ) - u) ≤ v := hv.1
  have hv_hi : v ≤ δ₀ - u := hv.2
  have hv0 : 0 ≤ v := (le_max_left _ _).trans hv_lo
  have huv_ge : 1 / (N : ℝ) ≤ u + v := by linarith [le_max_right (0 : ℝ) (1 / (N : ℝ) - u)]
  have huv_pos : 0 < u + v := lt_of_lt_of_le (by positivity) huv_ge
  have huv_le : u + v ≤ δ₀ := by linarith
  have hu_lo : 0 ≤ u := hu.1
  have hu_hi : u ≤ δ₀ := hu.2
  have hu_mem : t + u ∈ Icc (t - δ₀) (t + δ₀) := ⟨by linarith, by linarith⟩
  have hv_mem : t - v ∈ Icc (t - δ₀) (t + δ₀) := ⟨by linarith, by linarith⟩
  set θ₁ : ℝ := Real.arccos ((t + u) / 2)
  set θ₂ : ℝ := Real.arccos ((t - v) / 2)
  have hθ₁_mem : θ₁ ∈ Icc δθ (Real.pi - δθ) := (hbulk_z (t + u) hu_mem).2
  have hθ₂_mem : θ₂ ∈ Icc δθ (Real.pi - δθ) := (hbulk_z (t - v) hv_mem).2
  have hcos₁ : Real.cos θ₁ = (t + u) / 2 :=
    Real.cos_arccos (by linarith [(abs_le.mp (hbulk_z (t + u) hu_mem).1).1])
      (by linarith [(abs_le.mp (hbulk_z (t + u) hu_mem).1).2])
  have hcos₂ : Real.cos θ₂ = (t - v) / 2 :=
    Real.cos_arccos (by linarith [(abs_le.mp (hbulk_z (t - v) hv_mem).1).1])
      (by linarith [(abs_le.mp (hbulk_z (t - v) hv_mem).1).2])
  have hθ_ne : θ₁ ≠ θ₂ := fun heq ↦ by
    have : Real.cos θ₁ = Real.cos θ₂ := congrArg Real.cos heq
    rw [hcos₁, hcos₂] at this; linarith
  have hs2N_eq : Real.sqrt (2 * (N : ℝ)) = 2 * s := by
    simp only [s]; rw [Real.sqrt_mul two_pos.le, Real.sqrt_div hNpos.le]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    calc Real.sqrt 2 * Real.sqrt (N : ℝ)
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt 2) := by
          field_simp [hs2_ne]
      _ = 2 * (Real.sqrt (N : ℝ) / Real.sqrt 2) := by rw [hs2]
  have hx₁_eq : Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁ = s * (t + u) := by
    rw [hs2N_eq, hcos₁]; ring
  have hx₂_eq : Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂ = s * (t - v) := by
    rw [hs2N_eq, hcos₂]; ring
  have hoff_uv := hoff θ₁ hθ₁_mem θ₂ hθ₂_mem hθ_ne
  rw [hx₁_eq, hx₂_eq, show s * (t + u) - s * (t - v) = s * (u + v) by ring,
    abs_of_pos (mul_pos hs_pos huv_pos)] at hoff_uv
  set M : ℝ := Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) / (Real.pi * (u + v))
  set E : ℝ := s * hermiteKernel N (s * (t + u)) (s * (t - v)) - M
  have hE_bd : |E| ≤ Co * (1 / ((N : ℝ) * (u + v)) + 1) := by
    have hfac : E = s * (hermiteKernel N (s * (t + u)) (s * (t - v)) -
        Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
          (Real.pi * (s * (u + v)))) := by
      simp only [E, M]; field_simp [hs_pos.ne', Real.pi_ne_zero, huv_pos.ne']
    rw [hfac, abs_mul, abs_of_pos hs_pos]
    have hs_le : s ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc s * |hermiteKernel N (s * (t + u)) (s * (t - v)) -
            Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
              (Real.pi * (s * (u + v)))|
        ≤ s * (Co * (1 / ((N : ℝ) * (s * (u + v))) + 1 / Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hoff_uv hs_pos.le
      _ = Co * (s / ((N : ℝ) * (s * (u + v))) + s / Real.sqrt (N : ℝ)) := by ring
      _ ≤ Co * (1 / ((N : ℝ) * (u + v)) + 1) := by
          have h1 : s / ((N : ℝ) * (s * (u + v))) = 1 / ((N : ℝ) * (u + v)) := by
            field_simp [hs_pos.ne', hNpos.ne', huv_pos.ne']
          have h2 : s / Real.sqrt (N : ℝ) ≤ 1 :=
            (div_le_one (Real.sqrt_pos.mpr hNpos)).mpr hs_le
          rw [h1]; gcongr
  have hM_bd : |M| ≤ 1 / (Real.pi * (u + v)) := by
    simp only [M]; rw [abs_div, abs_of_pos (mul_pos Real.pi_pos huv_pos)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hM2 : M ^ 2 =
      Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) ^ 2 /
        (Real.pi ^ 2 * (u + v) ^ 2) := by
    simp only [M, div_pow, mul_pow]
  have hsq_decomp : (s * hermiteKernel N (s * (t + u)) (s * (t - v))) ^ 2 -
      Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) ^ 2 /
        (Real.pi ^ 2 * (u + v) ^ 2) = 2 * M * E + E ^ 2 := by
    have hK_eq : s * hermiteKernel N (s * (t + u)) (s * (t - v)) = M + E := by
      simp only [E]; ring
    rw [hK_eq, ← hM2]; ring
  rw [hsq_decomp]
  set r : ℝ := 1 / ((N : ℝ) * (u + v))
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 ≤ 1 / ((N : ℝ) * (u + v) ^ 2) := by
    simp only [r, div_pow, one_pow, mul_pow]
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [hNge1]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right hN_sq (sq_nonneg (u + v)))
  have hE2_bd : E ^ 2 ≤ 2 * Co ^ 2 * (1 / ((N : ℝ) * (u + v) ^ 2) + 1) := by
    have h1 : E ^ 2 ≤ (Co * (r + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE_bd 2
    have h2 : (r + 1) ^ 2 ≤ 2 * (r ^ 2 + 1) := by nlinarith [sq_nonneg (r - 1)]
    calc E ^ 2 ≤ Co ^ 2 * (r + 1) ^ 2 := by rw [← mul_pow]; exact h1
      _ ≤ Co ^ 2 * (2 * (r ^ 2 + 1)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg Co)
      _ ≤ Co ^ 2 * (2 * (1 / ((N : ℝ) * (u + v) ^ 2) + 1)) := by gcongr
      _ = 2 * Co ^ 2 * (1 / ((N : ℝ) * (u + v) ^ 2) + 1) := by ring
  have h2ME_bd : |2 * M * E| ≤
      (2 * Co / Real.pi) * (1 / ((N : ℝ) * (u + v) ^ 2)) +
        (2 * Co / Real.pi) * (1 / (u + v)) := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    calc 2 * |M| * |E|
        ≤ 2 * (1 / (Real.pi * (u + v))) * (Co * (1 / ((N : ℝ) * (u + v)) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_bd two_pos.le) hE_bd
            (abs_nonneg _) (by positivity)
      _ = (2 * Co / Real.pi) * (1 / ((N : ℝ) * (u + v) ^ 2)) +
            (2 * Co / Real.pi) * (1 / (u + v)) := by
          field_simp [Real.pi_ne_zero, hNpos.ne', huv_pos.ne']
  calc |2 * M * E + E ^ 2| ≤ |2 * M * E| + |E ^ 2| := abs_add_le _ _
    _ = |2 * M * E| + E ^ 2 := by rw [abs_of_nonneg (sq_nonneg E)]
    _ ≤ ((2 * Co / Real.pi) * (1 / ((N : ℝ) * (u + v) ^ 2)) +
          (2 * Co / Real.pi) * (1 / (u + v))) +
        2 * Co ^ 2 * (1 / ((N : ℝ) * (u + v) ^ 2) + 1) := add_le_add h2ME_bd hE2_bd
    _ ≤ (2 * Co / Real.pi + 2 * Co ^ 2) * (1 / ((N : ℝ) * (u + v) ^ 2)) +
        (2 * Co / Real.pi + 2 * Co ^ 2) * (1 / (u + v)) + 2 * Co ^ 2 := by
        have : 0 ≤ 2 * Co ^ 2 * (1 / (u + v)) := by positivity
        linarith

/-- **Uniform bulk half-line counting-variance asymptotic**: for any `0 < δ < 2`, there exist
`C > 0` and `N₀ ≥ 5` such that for all `N ≥ N₀` and all `t ∈ [-2 + δ, 2 - δ]`,
`|(∫ X in Ici (√(N / 2) * t), ∫ Y in (Ici (√(N / 2) * t))ᶜ, hermiteKernel N X Y ^ 2) -
  Real.log N / (2 * Real.pi ^ 2)| ≤ C`. -/
theorem exists_abs_variance_hermiteKernel_Ici_sub_log_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ C > 0, ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc (-2 + δ) (2 - δ),
      |(∫ X in Ici (Real.sqrt ((N : ℝ) / 2) * t),
          ∫ Y in (Ici (Real.sqrt ((N : ℝ) / 2) * t))ᶜ, hermiteKernel N X Y ^ 2) -
        Real.log (N : ℝ) / (2 * Real.pi ^ 2)| ≤ C := by
  set δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := by simp only [δ₀]; linarith
  have hδ₀_lt2 : δ₀ < 2 := by simp only [δ₀]; linarith
  set δθ : ℝ := Real.arccos (1 - δ₀ / 2)
  have hδθ0 : 0 < δθ := by
    have hlt : 1 - δ₀ / 2 < 1 := by linarith
    simpa [δθ, Real.arccos_one] using
      Real.strictAntiOn_arccos ⟨by linarith, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  have hδθpi : δθ < Real.pi / 2 := by
    have hpos : (0 : ℝ) < 1 - δ₀ / 2 := by linarith
    simpa [δθ, Real.arccos_zero] using
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hpos
  have hsinδθ : 0 < Real.sin δθ := Real.sin_pos_of_pos_of_lt_pi hδθ0 (by linarith)
  obtain ⟨Cd, hCd, Nd, _, hdiag⟩ :=
    exists_abs_hermiteKernel_diag_sub_semicircle_le (show 0 < δ₀ / 2 by positivity) (by linarith)
  obtain ⟨Co, hCo, No, _, hoff⟩ :=
    exists_abs_hermiteKernel_offDiag_sub_sin_le hδθ0 hδθpi
  obtain ⟨Nδ, hNδ⟩ := exists_nat_gt (1 / δ₀)
  set M_diag : ℝ := 2 / Real.pi + Cd
  set Kosc : ℝ := (2 + Real.pi) / Real.sin δθ ^ 2
  set C_far : ℝ := 4 / δ₀ ^ 2
  set C_near : ℝ := M_diag ^ 2 / 2
  set C_log : ℝ := |Real.log δ₀| / (2 * Real.pi ^ 2)
  set C_osc : ℝ := Kosc / Real.pi ^ 2
  set C_err : ℝ := (2 * Co / Real.pi + 2 * Co ^ 2) * (1 + |Real.log δ₀|) +
    (2 * Co / Real.pi + 2 * Co ^ 2) * δ₀ + 2 * Co ^ 2 * δ₀ ^ 2
  set C : ℝ := C_far + C_near + C_log + C_osc + C_err + 1
  refine ⟨C, by positivity, max 5 (max (max Nd No) (max Nδ 2)), le_max_left _ _, fun N hN t ht ↦ ?_⟩
  have hN1 : 1 ≤ N := by have : 5 ≤ N := (le_max_left 5 _).trans hN; omega
  have hN_Nd : Nd ≤ N :=
    (((le_max_left Nd No).trans (le_max_left _ _)).trans (le_max_right 5 _)).trans hN
  have hN_No : No ≤ N :=
    (((le_max_right Nd No).trans (le_max_left _ _)).trans (le_max_right 5 _)).trans hN
  have hN_Nδ : Nδ ≤ N :=
    (((le_max_left Nδ 2).trans (le_max_right _ _)).trans (le_max_right 5 _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hε_le_δ₀ : 1 / (N : ℝ) ≤ δ₀ := by
    have h1 : 1 / δ₀ < (N : ℝ) := lt_of_lt_of_le hNδ (by exact_mod_cast hN_Nδ)
    rw [div_le_iff₀ hNpos]; linarith [(div_lt_iff₀ hδ₀_pos).mp h1]
  set s : ℝ := Real.sqrt ((N : ℝ) / 2)
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = (N : ℝ) / 2 := Real.sq_sqrt (by positivity)
  set T : ℝ := s * t
  set R_far : ℝ := s * δ₀
  set R_near : ℝ := s / (N : ℝ)
  have hR_far_pos : 0 < R_far := by positivity
  have hR_near_pos : 0 < R_near := by positivity
  have hbulk_z : ∀ z ∈ Icc (t - δ₀) (t + δ₀),
      |z / 2| ≤ 1 - δ₀ / 2 ∧ Real.arccos (z / 2) ∈ Icc δθ (Real.pi - δθ) := fun z hz ↦ by
    have h1 : |z / 2| ≤ 1 - δ₀ / 2 := by
      rw [abs_le]; constructor <;> simp only [δ₀] at * <;> linarith [ht.1, ht.2, hz.1, hz.2]
    have hab := abs_le.mp h1
    exact ⟨h1, Real.arccos_le_arccos hab.2,
      by rw [← Real.arccos_neg (1 - δ₀ / 2)]; exact Real.arccos_le_arccos hab.1⟩
  -- (a) Far-away bound.
  have hfar_bd :
      0 ≤ (∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2) ∧
        (∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2) ≤ C_far := by
    refine ⟨setIntegral_nonneg measurableSet_Ici fun X _ ↦
      setIntegral_nonneg (measurableSet_Iio.inter measurableSet_Iic) fun _ _ ↦ sq_nonneg _, ?_⟩
    calc ∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2
        ≤ 2 * (N : ℝ) / R_far ^ 2 := far_hermiteKernel_sq_integral_le hN1 hR_far_pos
      _ = C_far := by
          simp only [R_far, C_far, mul_pow, hs_sq]; field_simp [hNpos.ne', hδ₀_pos.ne']; ring
  -- (b) Near-diagonal bound.
  have hKdiag_bulk : ∀ z ∈ Icc (t - δ₀) (t + δ₀),
      hermiteKernel N (s * z) (s * z) ≤ M_diag * Real.sqrt (N : ℝ) := fun z hz ↦ by
    have hratio : s * z / Real.sqrt (2 * (N : ℝ)) = z / 2 := by
      rw [Real.sqrt_mul two_pos.le]; simp only [s]; rw [Real.sqrt_div hNpos.le]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      calc Real.sqrt (N : ℝ) / Real.sqrt 2 * z / (Real.sqrt 2 * Real.sqrt (N : ℝ))
          = z / (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) := by
            field_simp [hs2_ne, hsN_ne]
        _ = z / 2 := by rw [hs2, div_self hsN_ne, mul_one]
    have hbd := hdiag N hN_Nd (s * z) (by rw [hratio]; exact (hbulk_z z hz).1)
    have hsem_le : stdSemicircleDensity (s * z / Real.sqrt ((N : ℝ) / 2)) ≤ 1 / Real.pi := by
      simpa [one_div] using stdSemicircleDensity_le_inv_pi (s * z / Real.sqrt ((N : ℝ) / 2))
    have hmain : Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity (s * z / Real.sqrt ((N : ℝ) / 2)) ≤
        (2 / Real.pi) * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul two_pos.le]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      calc Real.sqrt 2 * Real.sqrt (N : ℝ) *
              stdSemicircleDensity (s * z / Real.sqrt ((N : ℝ) / 2))
          ≤ 2 * Real.sqrt (N : ℝ) * (1 / Real.pi) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)) hsem_le
              (stdSemicircleDensity_nonneg _) (by positivity)
        _ = (2 / Real.pi) * Real.sqrt (N : ℝ) := by ring
    have herr : Cd / Real.sqrt (N : ℝ) ≤ Cd * Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos), mul_assoc, Real.mul_self_sqrt hNpos.le]
      exact le_mul_of_one_le_right hCd.le hNge1
    have hab := (abs_le.mp hbd).2
    have hM : M_diag * Real.sqrt (N : ℝ) =
        (2 / Real.pi) * Real.sqrt (N : ℝ) + Cd * Real.sqrt (N : ℝ) := by simp only [M_diag]; ring
    linarith
  have hnear_bd :
      0 ≤ (∫ X in T..(T + R_near), ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2) ∧
        (∫ X in T..(T + R_near), ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2) ≤ C_near := by
    refine ⟨intervalIntegral.integral_nonneg (by linarith) fun X hX ↦
      intervalIntegral.integral_nonneg (by linarith [hX.2]) fun _ _ ↦ sq_nonneg _, ?_⟩
    have hpt_near : ∀ X ∈ Icc T (T + R_near),
        (∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2) ≤ M_diag ^ 2 * (N : ℝ) * R_near :=
      fun X hX ↦ by
        have h1 : T / s = t := mul_div_cancel_left₀ t hs_pos.ne'
        have h2 : R_near / s = 1 / (N : ℝ) := by
          simp only [R_near]; field_simp [hs_pos.ne', hNpos.ne']
        have hX_z : X / s ∈ Icc (t - δ₀) (t + δ₀) := by
          refine ⟨?_, ?_⟩
          · have : t ≤ X / s := by rw [← h1]; exact div_le_div_of_nonneg_right hX.1 hs_pos.le
            linarith
          · have : X / s ≤ t + 1 / (N : ℝ) := by
              calc X / s ≤ (T + R_near) / s := div_le_div_of_nonneg_right hX.2 hs_pos.le
                _ = T / s + R_near / s := add_div _ _ _
                _ = t + 1 / (N : ℝ) := by rw [h1, h2]
            linarith
        have hK_X : hermiteKernel N X X ≤ M_diag * Real.sqrt (N : ℝ) := by
          simpa only [mul_div_cancel₀ X hs_pos.ne'] using hKdiag_bulk (X / s) hX_z
        have hptY : ∀ Y ∈ Icc (X - R_near) T, hermiteKernel N X Y ^ 2 ≤ M_diag ^ 2 * (N : ℝ) :=
          fun Y hY ↦ by
            have hY_z : Y / s ∈ Icc (t - δ₀) (t + δ₀) := by
              refine ⟨?_, ?_⟩
              · have : t - 1 / (N : ℝ) ≤ Y / s := by
                  calc t - 1 / (N : ℝ) = (T - R_near) / s := by rw [sub_div, h1, h2]
                    _ ≤ (X - R_near) / s :=
                        div_le_div_of_nonneg_right (by linarith [hX.1]) hs_pos.le
                    _ ≤ Y / s := div_le_div_of_nonneg_right hY.1 hs_pos.le
                linarith
              · have : Y / s ≤ t := by rw [← h1]; exact div_le_div_of_nonneg_right hY.2 hs_pos.le
                linarith
            have hK_Y : hermiteKernel N Y Y ≤ M_diag * Real.sqrt (N : ℝ) := by
              simpa only [mul_div_cancel₀ Y hs_pos.ne'] using hKdiag_bulk (Y / s) hY_z
            have hKnn : 0 ≤ hermiteKernel N Y Y := by
              rw [hermiteKernel_def]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
            calc hermiteKernel N X Y ^ 2 ≤ hermiteKernel N X X * hermiteKernel N Y Y :=
                  hermiteKernel_sq_le_mul_diag N X Y
              _ ≤ (M_diag * Real.sqrt (N : ℝ)) * (M_diag * Real.sqrt (N : ℝ)) :=
                  mul_le_mul hK_X hK_Y hKnn (by positivity)
              _ = M_diag ^ 2 * (N : ℝ) := by
                  linear_combination M_diag ^ 2 * Real.mul_self_sqrt hNpos.le
        have hintY : IntervalIntegrable (fun Y ↦ hermiteKernel N X Y ^ 2) volume (X - R_near) T :=
          ((continuous_hermiteKernel_snd N X).pow 2).intervalIntegrable _ _
        calc ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2
            ≤ ∫ _Y in (X - R_near)..T, (M_diag ^ 2 * (N : ℝ)) :=
              intervalIntegral.integral_mono_on (by linarith [hX.2]) hintY intervalIntegrable_const
                fun Y hY ↦ hptY Y hY
          _ = (T - (X - R_near)) * (M_diag ^ 2 * (N : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ R_near * (M_diag ^ 2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith [hX.1]) (by positivity)
          _ = M_diag ^ 2 * (N : ℝ) * R_near := by ring
    have hf_near_iv : IntervalIntegrable
        (fun X ↦ ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2) volume T (T + R_near) :=
      (continuous_intervalIntegral_hermiteKernel_sq N
        (a := fun X ↦ X - R_near) (b := fun _ ↦ T)
        (continuous_id.sub continuous_const) continuous_const).intervalIntegrable _ _
    calc ∫ X in T..(T + R_near), (∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2)
        ≤ ∫ _X in T..(T + R_near), (M_diag ^ 2 * (N : ℝ) * R_near) :=
          intervalIntegral.integral_mono_on (by linarith) hf_near_iv intervalIntegrable_const
            fun X hX ↦ hpt_near X hX
      _ = M_diag ^ 2 * (N : ℝ) * R_near ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = C_near := by
          have hR2 : R_near ^ 2 = 1 / (2 * (N : ℝ)) := by
            simp only [R_near, div_pow, hs_sq]; field_simp [hNpos.ne']
          rw [hR2]; simp only [C_near]; field_simp [hNpos.ne']
  -- (c) Mesoscopic integral.
  set ε : ℝ := 1 / (N : ℝ)
  have hε_pos : 0 < ε := by positivity
  let f_ker : ℝ → ℝ → ℝ := fun u v ↦ (s * hermiteKernel N (s * (t + u)) (s * (t - v))) ^ 2
  let Φx : ℝ → ℝ := fun u ↦ hermiteBulkPhase N (Real.arccos ((t + u) / 2))
  let Φy : ℝ → ℝ := fun v ↦ hermiteBulkPhase N (Real.arccos ((t - v) / 2))
  let f_sin : ℝ → ℝ → ℝ := fun u v ↦ Real.sin (Φx u - Φy v) ^ 2 / (Real.pi ^ 2 * (u + v) ^ 2)
  let f_const : ℝ → ℝ → ℝ := fun u v ↦ (1 / (2 * Real.pi ^ 2)) * ((u + v) ^ 2)⁻¹
  let f_osc : ℝ → ℝ → ℝ := fun u v ↦ Real.cos (2 * (Φx u - Φy v)) / (u + v) ^ 2
  have hsin_sq_id : ∀ u v : ℝ,
      f_sin u v = f_const u v - (1 / (2 * Real.pi ^ 2)) * f_osc u v := fun u v ↦ by
    simp only [f_sin, f_const, f_osc, div_eq_mul_inv, mul_inv_rev]
    have hcos2 : Real.cos (2 * (Φx u - Φy v)) = 1 - 2 * Real.sin (Φx u - Φy v) ^ 2 := by
      rw [Real.cos_two_mul']
      linear_combination Real.cos_sq_add_sin_sq (Φx u - Φy v)
    rw [hcos2]; ring
  have hΦ_cont : Continuous (hermiteBulkPhase N) := by
    have heq : hermiteBulkPhase N = fun θ : ℝ ↦
        ((N : ℝ) / 2) * Real.sin (2 * θ) - ((N : ℝ) + 1 / 2) * θ + Real.pi / 4 :=
      funext fun θ ↦ hermiteBulkPhase_def N θ
    rw [heq]; fun_prop
  have hΦx_cont : Continuous Φx := hΦ_cont.comp (Real.continuous_arccos.comp
    ((continuous_const.add continuous_id).div_const 2))
  have hΦy_cont : Continuous Φy := hΦ_cont.comp (Real.continuous_arccos.comp
    ((continuous_const.sub continuous_id).div_const 2))
  have hf_osc_cont : ContinuousOn (Function.uncurry f_osc)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 δ₀ ∧ p.2 ∈ Icc 0 δ₀ ∧ ε ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ δ₀} := by
    refine ContinuousOn.div ?_ ?_ fun p hp ↦ ?_
    · exact (Real.continuous_cos.comp (continuous_const.mul
        ((hΦx_cont.comp continuous_fst).sub (hΦy_cont.comp continuous_snd)))).continuousOn
    · exact ((continuous_fst.add continuous_snd).pow 2).continuousOn
    · exact pow_ne_zero 2 (lt_of_lt_of_le hε_pos hp.2.2.1).ne'
  have hfub_osc := mesoscopic_fubini_swap hε_pos hε_le_δ₀ hf_osc_cont
  have hint_outer_inv2 : IntervalIntegrable
      (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), ((u + v) ^ 2)⁻¹) volume 0 δ₀ := by
    have hcont : Continuous (fun u : ℝ ↦ (max u ε)⁻¹ - δ₀⁻¹) :=
      ((continuous_id.max continuous_const).inv₀ fun u ↦
        (lt_of_lt_of_le hε_pos (le_max_right u ε)).ne').sub continuous_const
    refine (hcont.intervalIntegrable 0 δ₀).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le hδ₀_pos.le] at hu
    exact (inner_inv_sq_integral hε_pos hε_le_δ₀ ⟨hu.1.le, hu.2⟩).symm
  have hint_outer_inv1 : IntervalIntegrable
      (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), (u + v)⁻¹) volume 0 δ₀ := by
    have hcont : Continuous (fun u : ℝ ↦ Real.log (δ₀ / max u ε)) :=
      (continuous_const.div (continuous_id.max continuous_const) fun u ↦
        (lt_of_lt_of_le hε_pos (le_max_right u ε)).ne').log fun u ↦
        (div_pos hδ₀_pos (lt_of_lt_of_le hε_pos (le_max_right u ε))).ne'
    refine (hcont.intervalIntegrable 0 δ₀).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le hδ₀_pos.le] at hu
    exact (inner_inv_integral hε_pos hε_le_δ₀ ⟨hu.1.le, hu.2⟩).symm
  have hlog_sub : (∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_const u v)) =
      Real.log (N : ℝ) / (2 * Real.pi ^ 2) + Real.log δ₀ / (2 * Real.pi ^ 2) := by
    have heq : ∀ u : ℝ,
        (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_const u v) =
        (1 / (2 * Real.pi ^ 2)) * ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), ((u + v) ^ 2)⁻¹ :=
      fun u ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, leading_log_double_integral hε_pos hε_le_δ₀]
    have hdiv : δ₀ / ε = (N : ℝ) * δ₀ := by simp only [ε]; field_simp [hNpos.ne']
    rw [hdiv, Real.log_mul hNpos.ne' hδ₀_pos.ne']; ring
  have hosc_bd :
      |(1 / (2 * Real.pi ^ 2)) *
        ∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_osc u v)| ≤ C_osc := by
    rw [hfub_osc.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi ^ 2))]
    have hosc := abs_oscillatory_double_integral_le hδ₀_pos hδθ0 hδθpi hN1
      (fun z hz ↦ ⟨(hbulk_z z hz).1.trans (by linarith), (hbulk_z z hz).2⟩) hε_le_δ₀
    calc (1 / (2 * Real.pi ^ 2)) * _ ≤ (1 / (2 * Real.pi ^ 2)) * (2 * Kosc) :=
          mul_le_mul_of_nonneg_left hosc (by positivity)
      _ = C_osc := by simp only [C_osc]; ring
  have hsin_inner_decomp : ∀ u ∈ Set.uIoc (0 : ℝ) δ₀,
      (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_sin u v) =
      (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_const u v) -
      (1 / (2 * Real.pi ^ 2)) * (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_osc u v) := fun u hu ↦ by
    rw [Set.uIoc_of_le hδ₀_pos.le] at hu
    set a := max (0 : ℝ) (ε - u)
    set b := δ₀ - u
    have hab : a ≤ b := max_le (by linarith [hu.2]) (by linarith)
    have ha_ge : ε ≤ u + a := by simp only [a]; linarith [le_max_right (0 : ℝ) (ε - u)]
    have hi1 : IntervalIntegrable (f_const u) volume a b := by
      refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
      rw [Set.uIcc_of_le hab] at hv
      have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
      exact (continuousAt_const.mul (((continuous_const.add continuous_id).pow 2).continuousAt.inv₀
        (pow_ne_zero 2 hpos.ne'))).continuousWithinAt
    have hi2 : IntervalIntegrable (fun v ↦ (1 / (2 * Real.pi ^ 2)) * f_osc u v) volume a b := by
      refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
      rw [Set.uIcc_of_le hab] at hv
      have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
      exact (continuousAt_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul
          (continuous_const.sub hΦy_cont))).continuousAt.div
          ((continuous_const.add continuous_id).pow 2).continuousAt
          (pow_ne_zero 2 hpos.ne'))).continuousWithinAt
    simp_rw [hsin_sq_id u]
    rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul (1 / (2 * Real.pi ^ 2)) (f_osc u)]
  have hint_outer_const : IntervalIntegrable
      (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_const u v) volume 0 δ₀ := by
    refine (hint_outer_inv2.const_mul (1 / (2 * Real.pi ^ 2))).congr fun u _ ↦ ?_
    exact (intervalIntegral.integral_const_mul _ _).symm
  have hint_outer_sin : IntervalIntegrable
      (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_sin u v) volume 0 δ₀ :=
    (hint_outer_const.sub (hfub_osc.1.const_mul _)).congr fun u hu ↦
      (hsin_inner_decomp u hu).symm
  set A1 : ℝ := 2 * Co / Real.pi + 2 * Co ^ 2
  set A3 : ℝ := 2 * Co ^ 2
  have hmeso_err_bd :
      |(∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_ker u v)) -
        (∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_sin u v))| ≤ C_err := by
    have hinner_diff : ∀ u ∈ Icc (0 : ℝ) δ₀,
        |(∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_ker u v) -
          (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_sin u v)| ≤
          (A1 / (N : ℝ)) * (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), ((u + v) ^ 2)⁻¹) +
          A1 * (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), (u + v)⁻¹) +
          A3 * δ₀ := fun u hu ↦ by
      set a := max (0 : ℝ) (ε - u)
      set b := δ₀ - u
      have hab : a ≤ b := max_le (by linarith [hu.2]) (by linarith)
      have ha_ge : ε ≤ u + a := by simp only [a]; linarith [le_max_right (0 : ℝ) (ε - u)]
      have hint_ker : IntervalIntegrable (f_ker u) volume a b := by
        have hc : Continuous (f_ker u) :=
          (continuous_const.mul ((continuous_hermiteKernel_snd N (s * (t + u))).comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).pow 2
        exact hc.intervalIntegrable a b
      have hint_sin : IntervalIntegrable (f_sin u) volume a b := by
        refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
        rw [Set.uIcc_of_le hab] at hv
        have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
        exact (((Real.continuous_sin.comp (continuous_const.sub hΦy_cont)).pow 2).continuousAt.div
          (continuousAt_const.mul ((continuous_const.add continuous_id).pow 2).continuousAt)
          (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hpos.ne'))).continuousWithinAt
      have hint_inv2 : IntervalIntegrable (fun v ↦ ((u + v) ^ 2)⁻¹) volume a b := by
        refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
        rw [Set.uIcc_of_le hab] at hv
        have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
        exact (((continuous_const.add continuous_id).pow 2).continuousAt.inv₀
          (pow_ne_zero 2 hpos.ne')).continuousWithinAt
      have hint_inv1 : IntervalIntegrable (fun v ↦ (u + v)⁻¹) volume a b := by
        refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
        rw [Set.uIcc_of_le hab] at hv
        have hpos : 0 < u + v := by linarith [hv.1, ha_ge]
        exact ((continuous_const.add continuous_id).continuousAt.inv₀ hpos.ne').continuousWithinAt
      rw [← intervalIntegral.integral_sub hint_ker hint_sin]
      have hdom : IntervalIntegrable (fun v ↦
          (A1 / (N : ℝ)) * ((u + v) ^ 2)⁻¹ + A1 * (u + v)⁻¹ + A3) volume a b :=
        ((hint_inv2.const_mul _).add (hint_inv1.const_mul _)).add intervalIntegrable_const
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hab
        (ae_of_all _ fun v hv ↦ by
          rw [Real.norm_eq_abs]
          have hm := mesoscopic_kernel_sq_sub_sin_sq_le hN1 hδ₀_pos hCo (hoff N hN_No)
            hbulk_z hu ⟨hv.1.le, hv.2⟩
          have heq : A1 * (1 / ((N : ℝ) * (u + v) ^ 2)) + A1 * (1 / (u + v)) + A3 =
              (A1 / (N : ℝ)) * ((u + v) ^ 2)⁻¹ + A1 * (u + v)⁻¹ + A3 := by
            simp only [div_eq_mul_inv, one_mul, mul_inv_rev]; ring
          exact heq ▸ hm)
        hdom
      rw [Real.norm_eq_abs,
        intervalIntegral.integral_add ((hint_inv2.const_mul _).add (hint_inv1.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_add (hint_inv2.const_mul _) (hint_inv1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at hnorm
      have hlen : b - a ≤ δ₀ := by simp only [a, b]; linarith [le_max_left (0 : ℝ) (ε - u), hu.1]
      have hA3_nn : 0 ≤ A3 := by positivity
      linarith [mul_le_mul_of_nonneg_right hlen hA3_nn]
    have hint_outer_ker : IntervalIntegrable
        (fun u ↦ ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_ker u v) volume 0 δ₀ := by
      have hcont_m := continuous_intervalIntegral_hermiteKernel_sq N
        (a := fun X ↦ X - R_far) (b := fun X ↦ min T (X - R_near))
        (continuous_id.sub continuous_const)
        (continuous_const.min (continuous_id.sub continuous_const))
      have hcomp_c : Continuous (fun u : ℝ ↦
          s * ∫ Y in ((s * u + T) - R_far)..(min T ((s * u + T) - R_near)),
            hermiteKernel N (s * u + T) Y ^ 2) :=
        continuous_const.mul
          (hcont_m.comp ((continuous_const.mul continuous_id).add continuous_const))
      refine (hcomp_c.intervalIntegrable 0 δ₀).congr fun u _ ↦ ?_
      have hX_eq : s * u + s * t = s * (t + u) := by ring
      dsimp only [T, R_far, R_near, ε]
      rw [show hermiteKernel N (s * u + s * t) = hermiteKernel N (s * (t + u)) by rw [hX_eq],
        rescaled_inner_y_integral_eq hs_pos, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by simp only [f_ker]; ring
    rw [← intervalIntegral.integral_sub hint_outer_ker hint_outer_sin]
    have hdom_outer : IntervalIntegrable (fun u ↦
        (A1 / (N : ℝ)) * (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), ((u + v) ^ 2)⁻¹) +
        A1 * (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), (u + v)⁻¹) + A3 * δ₀) volume 0 δ₀ :=
      ((hint_outer_inv2.const_mul _).add (hint_outer_inv1.const_mul _)).add intervalIntegrable_const
    have hbd := intervalIntegral.norm_integral_le_of_norm_le hδ₀_pos.le
      (ae_of_all _ fun u hu ↦ by rw [Real.norm_eq_abs]; exact hinner_diff u ⟨hu.1.le, hu.2⟩)
      hdom_outer
    rw [Real.norm_eq_abs,
      intervalIntegral.integral_add
        ((hint_outer_inv2.const_mul _).add (hint_outer_inv1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hint_outer_inv2.const_mul _) (hint_outer_inv1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      leading_log_double_integral hε_pos hε_le_δ₀] at hbd
    have hinv1 := inv_sum_double_integral_le hε_pos hε_le_δ₀
    have hlog_div_N : Real.log (δ₀ / ε) / (N : ℝ) ≤ 1 + |Real.log δ₀| := by
      have hdiv : δ₀ / ε = (N : ℝ) * δ₀ := by simp only [ε]; field_simp [hNpos.ne']
      rw [hdiv, Real.log_mul hNpos.ne' hδ₀_pos.ne', add_div]
      have hlogN : Real.log (N : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; linarith [Real.log_le_sub_one_of_pos hNpos]
      have hlogδ : Real.log δ₀ / (N : ℝ) ≤ |Real.log δ₀| :=
        (le_abs_self _).trans (by
          rw [abs_div, abs_of_pos hNpos]; exact div_le_self (abs_nonneg _) hNge1)
      linarith
    have hA1_nn : 0 ≤ A1 := by positivity
    calc _ ≤ (A1 / (N : ℝ)) * Real.log (δ₀ / ε) +
              A1 * (∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), (u + v)⁻¹) +
              δ₀ * (A3 * δ₀) := hbd
      _ = A1 * (Real.log (δ₀ / ε) / (N : ℝ)) +
            A1 * (∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), (u + v)⁻¹) +
            A3 * δ₀ ^ 2 := by ring
      _ ≤ A1 * (1 + |Real.log δ₀|) + A1 * δ₀ + A3 * δ₀ ^ 2 := by gcongr
      _ = C_err := by simp only [C_err, A1, A3]
  have hsin_eq_sub :
      (∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_sin u v)) =
      (∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_const u v)) -
      (1 / (2 * Real.pi ^ 2)) *
        (∫ u in (0 : ℝ)..δ₀, (∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_osc u v)) := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ hsin_inner_decomp u hu),
      intervalIntegral.integral_sub hint_outer_const (hfub_osc.1.const_mul _),
      intervalIntegral.integral_const_mul]
  have hsplit_tot := split_variance_integral hN1 (t := t) hδ₀_pos hε_le_δ₀
  dsimp only at hsplit_tot
  rw [hsplit_tot]
  have hlog_abs : |Real.log δ₀ / (2 * Real.pi ^ 2)| = C_log := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2)]
  set Ifar := ∫ X in Ici T, ∫ Y in (Iio T ∩ Iic (X - R_far)), hermiteKernel N X Y ^ 2
  set Inear := ∫ X in T..(T + R_near), ∫ Y in (X - R_near)..T, hermiteKernel N X Y ^ 2
  set Iker := ∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_ker u v
  set Isin := ∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_sin u v
  set Iosc := ∫ u in (0 : ℝ)..δ₀, ∫ v in (max (0 : ℝ) (ε - u))..(δ₀ - u), f_osc u v
  have hdecomp :
      Ifar + Iker + Inear - Real.log (N : ℝ) / (2 * Real.pi ^ 2) =
        (Ifar + Inear + Real.log δ₀ / (2 * Real.pi ^ 2) -
          (1 / (2 * Real.pi ^ 2)) * Iosc) + (Iker - Isin) := by
    linarith [hsin_eq_sub, hlog_sub]
  change |Ifar + Iker + Inear - Real.log (N : ℝ) / (2 * Real.pi ^ 2)| ≤ C
  rw [hdecomp]
  have hfar_abs : |Ifar| ≤ C_far := by rw [abs_of_nonneg hfar_bd.1]; exact hfar_bd.2
  have hnear_abs : |Inear| ≤ C_near := by rw [abs_of_nonneg hnear_bd.1]; exact hnear_bd.2
  have htri1 := abs_add_le
    (Ifar + Inear + Real.log δ₀ / (2 * Real.pi ^ 2) - (1 / (2 * Real.pi ^ 2)) * Iosc)
    (Iker - Isin)
  have htri2 := abs_sub
    (Ifar + Inear + Real.log δ₀ / (2 * Real.pi ^ 2)) ((1 / (2 * Real.pi ^ 2)) * Iosc)
  have htri3 := abs_add_le (Ifar + Inear) (Real.log δ₀ / (2 * Real.pi ^ 2))
  have htri4 := abs_add_le Ifar Inear
  linarith [show C = C_far + C_near + C_log + C_osc + C_err + 1 from rfl]

/-- **Logarithmic bulk variance ratio convergence**: for any `u ∈ (-2, 2)` and any sequence
`t : ℕ → ℝ` converging to `u`,
`Var(N_{[t_n, ∞)}) / (log (n + 1) / (2 π²)) → 1`. -/
theorem tendsto_variance_hermiteKernel_Ici_div_log {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto
      (fun n : ℕ ↦
        (∫ X in Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n),
          ∫ Y in (Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n))ᶜ,
            hermiteKernel (n + 1) X Y ^ 2) /
          (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)))
      atTop (𝓝 1) := by
  set δ : ℝ := min ((u + 2) / 2) ((2 - u) / 2)
  have hδ0 : 0 < δ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have hδ2 : δ < 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hu.2])
  obtain ⟨C, hC, N₀, _, hvar⟩ := exists_abs_variance_hermiteKernel_Ici_sub_log_le hδ0 hδ2
  have ht_ev : ∀ᶠ n in atTop, t n ∈ Icc (-2 + δ) (2 - δ) :=
    ht.eventually (Icc_mem_nhds
      (by simp only [δ]; linarith [min_le_left ((u + 2) / 2) ((2 - u) / 2), hu.1])
      (by simp only [δ]; linarith [min_le_right ((u + 2) / 2) ((2 - u) / 2), hu.2]))
  have hlog_top :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_div_const (by positivity)
  have hC_zero : Tendsto (fun n : ℕ ↦ C / (Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hC_zero ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ht_ev
  refine ⟨max (max N₀ N₁) (max N₂ 2), fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n + 1 := by
    have : N₀ ≤ n := ((le_max_left N₀ N₁).trans (le_max_left _ _)).trans hn; omega
  have hn₁ : N₁ ≤ n := ((le_max_right N₀ N₁).trans (le_max_left _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_left N₂ 2).trans (le_max_right _ _)).trans hn
  have hn_ge2 : 2 ≤ n := ((le_max_right N₂ 2).trans (le_max_right _ _)).trans hn
  set L : ℝ := Real.log ((n + 1 : ℕ) : ℝ) / (2 * Real.pi ^ 2)
  have hL_pos : 0 < L := by
    have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    exact div_pos (Real.log_pos hgt1) (by positivity)
  set V : ℝ := ∫ X in Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n),
    ∫ Y in (Ici (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * t n))ᶜ,
      hermiteKernel (n + 1) X Y ^ 2
  have hbd : |V - L| ≤ C := hvar (n + 1) hn₀ (t n) (hN₂ n hn₂)
  have hC_lt : C / L < ε := by
    have h := hN₁ n hn₁
    rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos hC hL_pos)] at h
  change dist (V / L) 1 < ε
  rw [Real.dist_eq, div_sub_one hL_pos.ne', abs_div, abs_of_pos hL_pos]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hbd hL_pos.le) hC_lt

end ProbabilityTheory

end
