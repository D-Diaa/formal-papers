module

public import PaperLib.Probability.RandomMatrix.GapGreenComparison

import PaperLib.Probability.RandomMatrixUniversality.DeformedGueRigidity
import PaperLib.Probability.RandomMatrixUniversality.DysonBlockAveraging
import PaperLib.Probability.RandomMatrixUniversality.DysonGapTransfer
import PaperLib.Probability.RandomMatrixUniversality.DysonOuterTail

/-!
# Bourgade--Erdős--Yau Fixed-Index Bulk Gap Universality (`β = 2`)

This module proves `bourgade_erdos_yau_bulk_gap_universality_gue_aux`, establishing the
parameter-uniform polynomial rate `C * N ^ (-c)` comparison of rescaled bulk `m`-gap expectations
between any complex Hermitian asymptotic generalized Wigner ensemble `(H, P)` with uniform moments
`μ` and `GUE(N)`:

1. **Green function comparison** (`gap_green_comparison_gaussianDivisible`): replaces `H` by its
   variance-matched Gaussian-divisible matrix at time `t_gc = N ^ (-1 + 1 / 20)` with error
   `N ^ (-1 / 250)`.
2. **OU time split & diagonal reduction** (`ou_time_split_identities`): splits `t_gc` into
   `t_pre` followed by the short Dyson flow time `t_flow = 1 - exp(-h_tot) ≤ N ^ (-1 + 1 / 80)`,
   reducing both ensembles to expectations of the diagonal flow functional `Φ(d)`.
3. **Two-stage deterministic comparison** (`dyson_pairwise_good_bound`): on high-probability good
   initial configurations `(d_W, d_G)`, interpolates via `d_mid = beyClmpV d_W d_G U_max` using
   `outer_tail_comparison` (`d_W → d_mid`) and `dyson_short_range_gap_comparison`
   (`d_G → d_mid`), driven by `prob_dysonProp_oscillation_decay_compl_le`,
   `two_scale_block_averaging`, and `prob_dysonChain_noncollision_compl_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

section DysonBulkUniversality

/-- Elementary power-growth threshold: for `C > 0` and `δ > 0`, `C ≤ N ^ δ` for all large `N`. -/
private lemma exists_nat_rpow_ge_bu {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (C ^ (1 / δ))
  refine ⟨max 1 N₁, le_max_left _ _, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) := hN₁.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have h1 := Real.rpow_le_rpow (by positivity) hle hδ.le
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  exact h1

/-- Stretched-exponential tail domination `10 * N^2 * exp(-c * N^(3/2000)) ≤ N^(-10)`. -/
private lemma exp_tail_le_neg_ten {c_exp : ℝ} (hc : 0 < c_exp) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      10 * (N : ℝ) ^ 2 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) ≤
        (N : ℝ) ^ (-(10 : ℝ)) := by
  let k : ℕ := 10000
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let C₀ : ℝ := 10 * (Nat.factorial k : ℝ) / c_exp ^ k
  have hC₀_pos : 0 < C₀ := by positivity
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_nat_rpow_ge_bu hC₀_pos (show (0 : ℝ) < 3 by norm_num)
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀1.trans hN)
  set x : ℝ := c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)
  have hx_pos : 0 < x := by positivity
  have hexp : Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
    have h1 := Real.pow_div_factorial_le_exp x hx_pos.le k
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos k), one_mul]
    exact ((div_le_iff₀ hfac_pos).mp h1).trans_eq (mul_comm _ _)
  have hxk : x ^ k = c_exp ^ k * (N : ℝ) ^ (15 : ℝ) := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 2000)) k,
      ← Real.rpow_mul hN_pos.le]
    congr 2; dsimp only [k]; norm_num
  have hN15 : (0 : ℝ) < (N : ℝ) ^ (15 : ℝ) := Real.rpow_pos_of_pos hN_pos 15
  have h1 : 10 * (N : ℝ) ^ 2 * Real.exp (-x) ≤ C₀ * (N : ℝ) ^ (-(13 : ℝ)) := by
    calc 10 * (N : ℝ) ^ 2 * Real.exp (-x)
        ≤ 10 * (N : ℝ) ^ 2 * ((Nat.factorial k : ℝ) / x ^ k) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 10 * (N : ℝ) ^ (2 : ℝ) * ((Nat.factorial k : ℝ) / (c_exp ^ k * (N : ℝ) ^ (15 : ℝ))) := by
          rw [hxk, Real.rpow_two]
      _ = C₀ * ((N : ℝ) ^ (2 : ℝ) * ((N : ℝ) ^ (15 : ℝ))⁻¹) := by
          dsimp only [C₀]; field_simp [hc.ne', hN15.ne']
      _ = C₀ * (N : ℝ) ^ (-(13 : ℝ)) := by
          congr 1; rw [← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; norm_num
  have hC_le : C₀ ≤ (N : ℝ) ^ (3 : ℝ) := hN₀ N hN
  calc 10 * (N : ℝ) ^ 2 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000))
      = 10 * (N : ℝ) ^ 2 * Real.exp (-x) := by congr 2; dsimp only [x]; ring
    _ ≤ C₀ * (N : ℝ) ^ (-(13 : ℝ)) := h1
    _ ≤ (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(13 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (-(10 : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num

/-- Hermitian symmetrization `((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)` of a complex matrix. -/
private noncomputable def symPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)

private lemma isHermitian_symPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (symPart A).IsHermitian := by
  ext a b
  simp only [symPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

private lemma symPart_eq_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    symPart A = A := by
  ext a b
  have hab : Aᴴ a b = A a b := congr_fun (congr_fun hA a) b
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hab]
  push_cast; ring

private lemma measurable_symPart {N : ℕ} : Measurable (symPart (N := N)) := by
  change Measurable fun A : Matrix (Fin N) (Fin N) ℂ ↦ fun a b ↦ symPart A a b
  rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
  have heq : (fun A : Matrix (Fin N) (Fin N) ℂ ↦ symPart A a b) =
      fun A ↦ ((1 / 2 : ℝ) : ℂ) * (A a b + star (A b a)) := by
    ext A; simp [symPart, Matrix.conjTranspose_apply]
  rw [heq]
  have h1 : Measurable fun A : Matrix (Fin N) (Fin N) ℂ ↦ A a b :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have h2 : Measurable fun A : Matrix (Fin N) (Fin N) ℂ ↦ A b a :=
    (measurable_pi_apply a).comp (measurable_pi_apply b)
  exact measurable_const.mul (h1.add (Complex.continuous_conj.measurable.comp h2))

private lemma measurable_O_vecGapTuple {N m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_meas : Measurable O) (i : Fin N) :
    Measurable fun x : Fin N → ℝ ↦ O (vecGapTuple x i m) := by
  refine hO_meas.comp (measurable_pi_iff.mpr fun r ↦ ?_)
  change Measurable fun x : Fin N → ℝ ↦
    (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
      (if h : i.val + (r.val + 1) < N then x ⟨i.val + (r.val + 1), h⟩ - x i else 0)
  by_cases h : i.val + (r.val + 1) < N
  · simp only [h, ↓reduceDIte]
    exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  · simp only [h, ↓reduceDIte]; exact measurable_const

private lemma measurable_matrixOUMix_prod {α : Type*} [MeasurableSpace α] {N : ℕ} (s : ℝ)
    {A : α → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ a b : Fin N, Measurable fun x ↦ A x a b) :
    Measurable fun p : α × (Fin N × Fin N → ℝ) ↦ matrixOUMix s (A p.1) p.2 := by
  change Measurable fun p : α × (Fin N × Fin N → ℝ) ↦ fun a b ↦ matrixOUMix s (A p.1) p.2 a b
  rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
  simp_rw [matrixOUMix_apply]
  exact (measurable_const.mul ((hA a b).comp measurable_fst)).add
    (measurable_const.mul ((measurable_gaussianEnsemble_two_apply N a b).comp measurable_snd))

private lemma measurable_diagReal_bu {N : ℕ} : Measurable (diagReal (N := N)) := by
  change Measurable fun d : Fin N → ℝ ↦ fun a b ↦ diagReal d a b
  rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
  by_cases hab : a = b
  · subst hab
    have heq : (fun d : Fin N → ℝ ↦ diagReal d a a) = fun d ↦ (d a : ℂ) := by
      ext d; simp [diagReal_apply]
    rw [heq]; exact Complex.continuous_ofReal.measurable.comp (measurable_pi_apply a)
  · have heq : (fun d : Fin N → ℝ ↦ diagReal d a b) = fun _ ↦ (0 : ℂ) := by
      ext d; simp [diagReal_apply, hab]
    rw [heq]; exact measurable_const

private lemma measurable_eigAsc_of_entrywise {α : Type*} [MeasurableSpace α] {N : ℕ}
    {A : α → Matrix (Fin N) (Fin N) ℂ} (hA_meas : ∀ a b : Fin N, Measurable fun x ↦ A x a b)
    (hA_herm : ∀ x, (A x).IsHermitian) :
    Measurable fun x ↦ eigAsc (A x) (hA_herm x) := by
  refine measurable_eigAsc_of_measurable ?_ hA_herm
  change Measurable fun x ↦ fun a b ↦ A x a b
  rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
  exact hA_meas a b

private lemma bulkGapTuple_congr {N m : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) (i : Fin N) :
    bulkGapTuple A hA i m = bulkGapTuple B hB i m := by
  subst hAB; rfl

private lemma eigAsc_congr {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    eigAsc A hA = eigAsc B hB := by
  subst hAB; rfl

/-- **OU time split, diagonal reduction, and a.s. spectral simplicity**: splitting
`t_gc = 1 - (1 - t_pre) * (1 - t_flow)` rewrites both `matrixOUMix t_gc H₀` and `GUE(N)` bulk gap
expectations as expectations of the diagonal flow functional `Φ` applied to ascending eigenvalues
of `H_pre = matrixOUMix t_pre H₀` and `GUE(N)`, both of which are a.s. strictly increasing. -/
private lemma ou_time_split_identities.{u} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N m : ℕ} (hN : 1 ≤ N)
    {H₀ : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH₀_herm : ∀ s, (H₀ s).IsHermitian)
    (hH₀_meas : ∀ a b : Fin N, Measurable fun s ↦ H₀ s a b)
    {t_gc t_flow B_O : ℝ} (ht_flow0 : 0 < t_flow) (ht_lt : t_flow < t_gc) (ht_gc1 : t_gc ≤ 1 / 2)
    (i : Fin N) {O : (Fin m → ℝ) → ℝ}
    (hO_meas : Measurable O) (hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O) :
    let t_pre : ℝ := (t_gc - t_flow) / (1 - t_flow)
    let H_pre : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
      fun p ↦ matrixOUMix t_pre (H₀ p.1) p.2
    let P_pre : Measure (Ω × (Fin N × Fin N → ℝ)) := P.prod (gaussianMatrixMeasure N)
    let Φ : (Fin N → ℝ) → ℝ := fun d ↦
      ∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d) g)
        (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g) i m)
        ∂gaussianMatrixMeasure N
    0 < t_pre ∧ t_pre ≤ t_gc ∧ t_pre ≤ 1 ∧ 1 - (1 - t_pre) * (1 - t_flow) = t_gc ∧
    Measurable Φ ∧ (∀ d, |Φ d| ≤ B_O) ∧
    (∫ ωg, O (bulkGapTuple (matrixOUMix t_gc (H₀ ωg.1) ωg.2)
          (isHermitian_matrixOUMix t_gc (hH₀_herm ωg.1) ωg.2) i m)
        ∂(P.prod (gaussianMatrixMeasure N)) =
      ∫ p, Φ (eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2)) ∂P_pre) ∧
    (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
          (isHermitian_gaussianEnsemble 2 N g) i m) ∂gaussianMatrixMeasure N =
      ∫ g₁, Φ (eigAsc (gaussianEnsemble 2 N g₁) (isHermitian_gaussianEnsemble 2 N g₁))
        ∂gaussianMatrixMeasure N) ∧
    (∀ᵐ p ∂P_pre, StrictMono (eigAsc (H_pre p)
      (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2))) ∧
    (∀ᵐ g₁ ∂gaussianMatrixMeasure N, StrictMono (eigAsc (gaussianEnsemble 2 N g₁)
      (isHermitian_gaussianEnsemble 2 N g₁))) := by
  intro t_pre H_pre P_pre Φ
  have h1mf : 0 < 1 - t_flow := by linarith
  have ht_pre_pos : 0 < t_pre := div_pos (by linarith) h1mf
  have ht_pre_le_gc : t_pre ≤ t_gc := by
    dsimp only [t_pre]
    rw [div_le_iff₀ h1mf]
    nlinarith
  have ht_pre_le1 : t_pre ≤ 1 := ht_pre_le_gc.trans (by linarith)
  have hsplit : 1 - (1 - t_pre) * (1 - t_flow) = t_gc := by
    dsimp only [t_pre]; field_simp [h1mf.ne']; ring
  let ψ : Matrix (Fin N) (Fin N) ℂ → ℝ := fun A ↦
    O (bulkGapTuple (symPart A) (isHermitian_symPart A) i m)
  have hψ_meas : Measurable ψ := by
    have heq : ψ = (fun x : Fin N → ℝ ↦ O (vecGapTuple x i m)) ∘
        (fun A ↦ eigAsc (symPart A) (isHermitian_symPart A)) := by
      ext A; simp only [ψ, Function.comp_apply, vecGapTuple_eigAsc]
    rw [heq]
    exact (measurable_O_vecGapTuple hO_meas i).comp
      (measurable_eigAsc_of_measurable measurable_symPart isHermitian_symPart)
  have hψ_herm : ∀ {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian),
      ψ A = O (bulkGapTuple A hA i m) := fun {A} hA ↦ by
    dsimp only [ψ]; congr 1; exact bulkGapTuple_congr _ hA (symPart_eq_self hA) i
  have hψ_bd : ∀ A, |ψ A| ≤ B_O := fun A ↦ hO_bd _
  have hm_Ovec : Measurable fun x : Fin N → ℝ ↦ O (vecGapTuple x i m) :=
    measurable_O_vecGapTuple hO_meas i
  have hΦ_meas : Measurable Φ := by
    have hm2 : Measurable fun q : (Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        ψ (matrixOUMix t_flow (diagReal q.1) q.2) := by
      refine hψ_meas.comp (measurable_matrixOUMix_prod t_flow fun a b ↦ ?_)
      exact ((measurable_pi_apply b).comp (measurable_pi_apply a)).comp measurable_diagReal_bu
    have heq : Φ = fun d ↦
        ∫ g, ψ (matrixOUMix t_flow (diagReal d) g) ∂gaussianMatrixMeasure N :=
      funext fun d ↦ integral_congr_ae (ae_of_all _ fun g ↦
        (hψ_herm (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g)).symm)
    rw [heq]
    exact (hm2.stronglyMeasurable.integral_prod_right' (ν := gaussianMatrixMeasure N)).measurable
  have hΦ_bd : ∀ d, |Φ d| ≤ B_O := fun d ↦ by
    calc |Φ d| ≤ ∫ g, |O (bulkGapTuple (matrixOUMix t_flow (diagReal d) g)
            (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g) i m)|
            ∂gaussianMatrixMeasure N := abs_integral_le_integral_abs
      _ ≤ ∫ _g, B_O ∂gaussianMatrixMeasure N := by
          refine integral_mono ?_ (integrable_const B_O) (fun g ↦ hO_bd _)
          have hm : Measurable fun g ↦ |ψ (matrixOUMix t_flow (diagReal d) g)| :=
            continuous_abs.measurable.comp (hψ_meas.comp (by
              have h1 := measurable_matrixOUMix_prod (α := Unit) t_flow
                (A := fun _ ↦ diagReal d) (fun _ _ ↦ measurable_const)
              exact h1.comp ((measurable_const (a := ())).prodMk measurable_id)))
          have heq : (fun g ↦ |O (bulkGapTuple (matrixOUMix t_flow (diagReal d) g)
                (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g) i m)|) =
              fun g ↦ |ψ (matrixOUMix t_flow (diagReal d) g)| := by
            ext g; rw [hψ_herm]
          rw [heq]
          exact Integrable.of_bound hm.aestronglyMeasurable B_O
            (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hψ_bd _)
      _ = B_O := by rw [integral_const, probReal_univ, one_smul]
  have hdiag_step : ∀ {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian),
      ∫ g, O (bulkGapTuple (matrixOUMix t_flow A g) (isHermitian_matrixOUMix t_flow hA g) i m)
          ∂gaussianMatrixMeasure N =
        Φ (eigAsc A hA) := fun {A} hA ↦ by
    have hm_ou : ∀ {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian),
        Measurable fun g : Fin N × Fin N → ℝ ↦
          eigAsc (matrixOUMix t_flow B g) (isHermitian_matrixOUMix t_flow hB g) := fun {B} hB ↦ by
      refine measurable_eigAsc_of_measurable ?_ _
      have h1 := measurable_matrixOUMix_prod (α := Unit) t_flow
        (A := fun _ ↦ B) (fun _ _ ↦ measurable_const)
      exact h1.comp ((measurable_const (a := ())).prodMk measurable_id)
    have h1 := integral_map (μ := gaussianMatrixMeasure N)
      (hm_ou hA).aemeasurable hm_Ovec.aestronglyMeasurable
    have h2 := integral_map (μ := gaussianMatrixMeasure N)
      (hm_ou (isHermitian_diagReal (eigAsc A hA))).aemeasurable hm_Ovec.aestronglyMeasurable
    rw [map_eigAsc_matrixOUMix_eq_diag t_flow hA] at h1
    have h3 := h1.symm.trans h2
    simpa only [Φ, vecGapTuple_eigAsc] using h3
  have hW_id : ∫ ωg, O (bulkGapTuple (matrixOUMix t_gc (H₀ ωg.1) ωg.2)
        (isHermitian_matrixOUMix t_gc (hH₀_herm ωg.1) ωg.2) i m)
      ∂(P.prod (gaussianMatrixMeasure N)) =
      ∫ p, Φ (eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2)) ∂P_pre := by
    have hm_lhs : Measurable fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ψ (matrixOUMix t_gc (H₀ ωg.1) ωg.2) :=
      hψ_meas.comp (measurable_matrixOUMix_prod t_gc hH₀_meas)
    have hint_lhs : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ψ (matrixOUMix t_gc (H₀ ωg.1) ωg.2)) (P.prod (gaussianMatrixMeasure N)) :=
      Integrable.of_bound hm_lhs.aestronglyMeasurable B_O
        (ae_of_all _ fun ωg ↦ by rw [Real.norm_eq_abs]; exact hψ_bd _)
    have hm_rhs : Measurable fun p : Ω × (Fin N × Fin N → ℝ) ↦
        Φ (eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2)) :=
      hΦ_meas.comp (measurable_eigAsc_of_measurable (measurable_matrixOUMix_prod t_pre hH₀_meas) _)
    have hint_rhs : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        Φ (eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2))) P_pre :=
      Integrable.of_bound hm_rhs.aestronglyMeasurable B_O
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd _)
    have hrew_l : (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        O (bulkGapTuple (matrixOUMix t_gc (H₀ ωg.1) ωg.2)
          (isHermitian_matrixOUMix t_gc (hH₀_herm ωg.1) ωg.2) i m)) =
        fun ωg ↦ ψ (matrixOUMix t_gc (H₀ ωg.1) ωg.2) :=
      funext fun ωg ↦ (hψ_herm _).symm
    rw [hrew_l, integral_prod _ hint_lhs, integral_prod _ hint_rhs]
    refine integral_congr_ae (ae_of_all P fun s ↦ ?_)
    dsimp only
    have hm_g : Measurable fun g : Fin N × Fin N → ℝ ↦ matrixOUMix t_gc (H₀ s) g :=
      (measurable_matrixOUMix_prod (α := Unit) t_gc (A := fun _ ↦ H₀ s)
        (fun _ _ ↦ measurable_const)).comp ((measurable_const (a := ())).prodMk measurable_id)
    have hm_q : Measurable fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) q.1) q.2 := by
      refine measurable_matrixOUMix_prod t_flow fun a b ↦ ?_
      exact ((measurable_pi_apply b).comp (measurable_pi_apply a)).comp
        ((measurable_matrixOUMix_prod (α := Unit) t_pre (A := fun _ ↦ H₀ s)
          (fun _ _ ↦ measurable_const)).comp ((measurable_const (a := ())).prodMk measurable_id))
    have hint_q : Integrable (fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        ψ (matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) q.1) q.2))
        ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
      Integrable.of_bound (hψ_meas.comp hm_q).aestronglyMeasurable B_O
        (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hψ_bd _)
    have hmap := map_matrixOUMix_comp ht_pre_pos.le ht_pre_le1 ht_flow0.le (by linarith) (H₀ s)
    rw [hsplit] at hmap
    calc ∫ g, ψ (matrixOUMix t_gc (H₀ s) g) ∂gaussianMatrixMeasure N
        = ∫ A, ψ A ∂((gaussianMatrixMeasure N).map (fun g ↦ matrixOUMix t_gc (H₀ s) g)) :=
          (integral_map hm_g.aemeasurable hψ_meas.aestronglyMeasurable).symm
      _ = ∫ A, ψ A ∂(((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
            (fun q ↦ matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) q.1) q.2)) := by rw [← hmap]
      _ = ∫ q, ψ (matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) q.1) q.2)
            ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
          integral_map hm_q.aemeasurable hψ_meas.aestronglyMeasurable
      _ = ∫ g₁, ∫ g₂, ψ (matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) g₁) g₂)
            ∂gaussianMatrixMeasure N ∂gaussianMatrixMeasure N := integral_prod _ hint_q
      _ = ∫ g₁, Φ (eigAsc (H_pre (s, g₁))
            (isHermitian_matrixOUMix t_pre (hH₀_herm s) g₁)) ∂gaussianMatrixMeasure N := by
          refine integral_congr_ae (ae_of_all _ fun g₁ ↦ ?_)
          have heq : (fun g₂ ↦ ψ (matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) g₁) g₂)) =
              fun g₂ ↦ O (bulkGapTuple (matrixOUMix t_flow (matrixOUMix t_pre (H₀ s) g₁) g₂)
                (isHermitian_matrixOUMix t_flow
                  (isHermitian_matrixOUMix t_pre (hH₀_herm s) g₁) g₂) i m) :=
            funext fun g₂ ↦ hψ_herm _
          dsimp only
          rw [heq]; exact hdiag_step (isHermitian_matrixOUMix t_pre (hH₀_herm s) g₁)
  have hG_id : ∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
        (isHermitian_gaussianEnsemble 2 N g) i m) ∂gaussianMatrixMeasure N =
      ∫ g₁, Φ (eigAsc (gaussianEnsemble 2 N g₁) (isHermitian_gaussianEnsemble 2 N g₁))
        ∂gaussianMatrixMeasure N := by
    have hm_g : Measurable (gaussianEnsemble 2 N) := measurable_gaussianEnsemble_two N
    have hm_q : Measurable fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        matrixOUMix t_flow (gaussianEnsemble 2 N q.1) q.2 :=
      measurable_matrixOUMix_prod t_flow (fun a b ↦ measurable_gaussianEnsemble_two_apply N a b)
    have hint_q : Integrable (fun q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        ψ (matrixOUMix t_flow (gaussianEnsemble 2 N q.1) q.2))
        ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
      Integrable.of_bound (hψ_meas.comp hm_q).aestronglyMeasurable B_O
        (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hψ_bd _)
    have hmap := map_matrixOUMix_gaussianEnsemble_two (N := N) ht_flow0.le (by linarith)
    have hrew : (fun g ↦ O (bulkGapTuple (gaussianEnsemble 2 N g)
          (isHermitian_gaussianEnsemble 2 N g) i m)) =
        fun g ↦ ψ (gaussianEnsemble 2 N g) := funext fun g ↦ (hψ_herm _).symm
    rw [hrew]
    calc ∫ g, ψ (gaussianEnsemble 2 N g) ∂gaussianMatrixMeasure N
        = ∫ A, ψ A ∂((gaussianMatrixMeasure N).map (gaussianEnsemble 2 N)) :=
          (integral_map hm_g.aemeasurable hψ_meas.aestronglyMeasurable).symm
      _ = ∫ A, ψ A ∂(((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
            (fun q ↦ matrixOUMix t_flow (gaussianEnsemble 2 N q.1) q.2)) := by rw [← hmap]
      _ = ∫ q, ψ (matrixOUMix t_flow (gaussianEnsemble 2 N q.1) q.2)
            ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
          integral_map hm_q.aemeasurable hψ_meas.aestronglyMeasurable
      _ = ∫ g₁, ∫ g₂, ψ (matrixOUMix t_flow (gaussianEnsemble 2 N g₁) g₂)
            ∂gaussianMatrixMeasure N ∂gaussianMatrixMeasure N := integral_prod _ hint_q
      _ = ∫ g₁, Φ (eigAsc (gaussianEnsemble 2 N g₁) (isHermitian_gaussianEnsemble 2 N g₁))
            ∂gaussianMatrixMeasure N := by
          refine integral_congr_ae (ae_of_all _ fun g₁ ↦ ?_)
          have heq : (fun g₂ ↦ ψ (matrixOUMix t_flow (gaussianEnsemble 2 N g₁) g₂)) =
              fun g₂ ↦ O (bulkGapTuple (matrixOUMix t_flow (gaussianEnsemble 2 N g₁) g₂)
                (isHermitian_matrixOUMix t_flow (isHermitian_gaussianEnsemble 2 N g₁) g₂) i m) :=
            funext fun g₂ ↦ hψ_herm _
          dsimp only
          rw [heq]; exact hdiag_step (isHermitian_gaussianEnsemble 2 N g₁)
  have hsm_W : ∀ᵐ p ∂P_pre,
      StrictMono (eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2)) := by
    let S : Set (Ω × (Fin N × Fin N → ℝ)) :=
      {p | ¬ StrictMono (eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2))}
    have hS_meas : MeasurableSet S := by
      have hm_e : Measurable fun p : Ω × (Fin N × Fin N → ℝ) ↦
          eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2) :=
        measurable_eigAsc_of_measurable (measurable_matrixOUMix_prod t_pre hH₀_meas) _
      have heq : S = ⋃ a : Fin N, ⋃ b : Fin N, ⋃ (_ : a < b),
          {p : Ω × (Fin N × Fin N → ℝ) |
            eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2) b ≤
              eigAsc (H_pre p) (isHermitian_matrixOUMix t_pre (hH₀_herm p.1) p.2) a} := by
        ext p; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, StrictMono]
        push Not; exact ⟨fun ⟨a, b, hab, hle⟩ ↦ ⟨a, b, hab, hle⟩,
          fun ⟨a, b, hab, hle⟩ ↦ ⟨a, b, hab, hle⟩⟩
      rw [heq]
      exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
        MeasurableSet.iUnion fun _ ↦
          measurableSet_le ((measurable_pi_apply b).comp hm_e) ((measurable_pi_apply a).comp hm_e)
    rw [ae_iff]
    change P_pre S = 0
    rw [Measure.prod_apply hS_meas]
    have hsec : ∀ s : Ω, gaussianMatrixMeasure N (Prod.mk s ⁻¹' S) = 0 := fun s ↦ ae_iff.mp <| by
      filter_upwards [PaperLib.Probability.ae_strictMono_eigAsc_smul_add_smul_gaussianEnsemble
        hN (α := Real.sqrt (1 - t_pre)) (Real.sqrt_pos.mpr ht_pre_pos) (hH₀_herm s)] with g hg
      rwa [eigAsc_congr (isHermitian_matrixOUMix t_pre (hH₀_herm s) g) _
        (matrixOUMix_def t_pre (H₀ s) g)]
    simp_rw [hsec]; exact lintegral_zero
  have hsm_G : ∀ᵐ g₁ ∂gaussianMatrixMeasure N,
      StrictMono (eigAsc (gaussianEnsemble 2 N g₁) (isHermitian_gaussianEnsemble 2 N g₁)) := by
    filter_upwards [PaperLib.Probability.ae_strictMono_eigAsc_smul_add_smul_gaussianEnsemble
      hN (α := Real.sqrt (1 - 1)) (Real.sqrt_pos.mpr zero_lt_one)
      (Matrix.isHermitian_zero (n := Fin N))] with g₁ hg₁
    have heq : (↑(Real.sqrt (1 - 1)) : ℂ) • (0 : Matrix (Fin N) (Fin N) ℂ) +
        (↑(Real.sqrt 1) : ℂ) • gaussianEnsemble 2 N g₁ = gaussianEnsemble 2 N g₁ := by
      simp [Real.sqrt_one]
    rwa [eigAsc_congr ((Matrix.isHermitian_zero.smul (Complex.conj_ofReal _)).add
      ((isHermitian_gaussianEnsemble 2 N g₁).smul (Complex.conj_ofReal _)))
      (isHermitian_gaussianEnsemble 2 N g₁) heq] at hg₁
  exact ⟨ht_pre_pos, ht_pre_le_gc, ht_pre_le1, hsplit, hΦ_meas, hΦ_bd, hW_id, hG_id, hsm_W, hsm_G⟩

/-- **Product-coupling expectation difference bound** using arbitrary (not necessarily measurable)
good sets `G₁, G₂` of small complement probability. -/
private lemma abs_integral_sub_le_of_good_sets.{u, v}
    {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} {g : β → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {B ε p₁ p₂ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf_bd : ∀ x, |f x| ≤ B) (hg_bd : ∀ y, |g y| ≤ B)
    {G₁ : Set α} {G₂ : Set β} (hp₁ : μ.real G₁ᶜ ≤ p₁) (hp₂ : ν.real G₂ᶜ ≤ p₂)
    (hgood : ∀ x ∈ G₁, ∀ y ∈ G₂, |f x - g y| ≤ ε) :
    |(∫ x, f x ∂μ) - (∫ y, g y ∂ν)| ≤ ε + 2 * B * (p₁ + p₂) := by
  have hint_f1 : Integrable (fun p : α × β ↦ f p.1) (μ.prod ν) :=
    Integrable.of_bound (hf_meas.comp measurable_fst).aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hf_bd p.1)
  have hint_g2 : Integrable (fun p : α × β ↦ g p.2) (μ.prod ν) :=
    Integrable.of_bound (hg_meas.comp measurable_snd).aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hg_bd p.2)
  have hdiff_eq : (∫ x, f x ∂μ) - (∫ y, g y ∂ν) =
      ∫ p : α × β, (f p.1 - g p.2) ∂(μ.prod ν) := by
    rw [integral_sub hint_f1 hint_g2, integral_prod _ hint_f1, integral_prod _ hint_g2]
    simp only [integral_const, probReal_univ, one_smul]
  let E : Set (α × β) := {p : α × β | ε < |f p.1 - g p.2|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((hf_meas.comp measurable_fst).sub (hg_meas.comp measurable_snd)))
  have hE_sub : E ⊆ (G₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ G₂ᶜ) := fun p hp ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : p.1 ∈ G₁ := by
      by_contra h1c; exact hnot.1 ⟨h1c, Set.mem_univ p.2⟩
    have h2 : p.2 ∈ G₂ := by
      by_contra h2c; exact hnot.2 ⟨Set.mem_univ p.1, h2c⟩
    exact hp.not_ge (hgood p.1 h1 p.2 h2)
  have hE_prob : (μ.prod ν).real E ≤ p₁ + p₂ := by
    have h1 : (μ.prod ν).real (G₁ᶜ ×ˢ Set.univ) = μ.real G₁ᶜ := by
      rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl
    have h2 : (μ.prod ν).real (Set.univ ×ˢ G₂ᶜ) = ν.real G₂ᶜ := by
      rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]; rfl
    calc (μ.prod ν).real E
        ≤ (μ.prod ν).real ((G₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ G₂ᶜ)) := measureReal_mono hE_sub
      _ ≤ (μ.prod ν).real (G₁ᶜ ×ˢ Set.univ) + (μ.prod ν).real (Set.univ ×ˢ G₂ᶜ) :=
          measureReal_union_le _ _
      _ = μ.real G₁ᶜ + ν.real G₂ᶜ := by rw [h1, h2]
      _ ≤ p₁ + p₂ := add_le_add hp₁ hp₂
  have hpt : ∀ p : α × β,
      |f p.1 - g p.2| ≤ ε + 2 * B * E.indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, mul_one]
      have htri : |f p.1 - g p.2| ≤ |f p.1| + |g p.2| := abs_sub _ _
      linarith only [htri, hf_bd p.1, hg_bd p.2, hε]
    · rw [Set.indicator_of_notMem hp, mul_zero, add_zero]
      exact le_of_not_gt hp
  have hint_ind : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  calc |(∫ x, f x ∂μ) - (∫ y, g y ∂ν)|
      = |∫ p : α × β, (f p.1 - g p.2) ∂(μ.prod ν)| := by rw [hdiff_eq]
    _ ≤ ∫ p : α × β, |f p.1 - g p.2| ∂(μ.prod ν) := abs_integral_le_integral_abs
    _ ≤ ∫ p : α × β, (ε + 2 * B * E.indicator (fun _ ↦ (1 : ℝ)) p) ∂(μ.prod ν) :=
        integral_mono (hint_f1.sub hint_g2).abs
          ((integrable_const ε).add (hint_ind.const_mul (2 * B))) hpt
    _ = ε + 2 * B * (μ.prod ν).real E := by
        rw [integral_add (integrable_const ε) (hint_ind.const_mul (2 * B)),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        change ε + 2 * B * ∫ a, E.indicator 1 a ∂(μ.prod ν) = _
        rw [integral_indicator_one hE_meas]
    _ ≤ ε + 2 * B * (p₁ + p₂) := by nlinarith only [hE_prob, hB]

/-- **Pairwise good-configuration comparison**: for any good pair `(d_W, d_G)` of monotone initial
eigenvalue vectors, inserting `d_mid = beyClmpV d_W d_G (2 * N^(-1 + ε_rig))` and combining
`outer_tail_comparison` with `dyson_short_range_gap_comparison` yields the deterministic
rate `(C_A + 2 * L_O * m * C_osc + 32 * L_O * m) * N ^ (-c_final)`. -/
private lemma dyson_pairwise_good_bound {N m J B : ℕ}
    (hN : 1 ≤ N) (hJ : 1 ≤ J) (hB : 1 ≤ B)
    {κ' h_tot δ₀ r_gap R_G ε_rig C_A C_osc c_osc c_final L_O B_O : ℝ}
    (hht0 : 0 < h_tot) (hht1 : h_tot ≤ 1 / 2)
    (hht_80 : h_tot ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80))
    (hε_rig0 : 0 < ε_rig) (hε_400 : ε_rig ≤ 1 / 400) (hε_osc : ε_rig ≤ c_osc / 2)
    (hc_180 : c_final ≤ 7 / 180) (hc_osc2 : c_final ≤ c_osc / 2) (hc_9 : c_final ≤ 9)
    (hCA : 0 < C_A) (hCosc : 0 < C_osc) (hLO : 0 ≤ L_O)
    (hU1 : 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤ 1)
    (hU_rig : (N : ℝ) ^ (-(1 : ℝ) + 1 / 400) + 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤
      (N : ℝ) ^ (-(1 : ℝ) + 1 / 200))
    {i : Fin N} (him : i.val + 1 + m ≤ N)
    {O : (Fin m → ℝ) → ℝ} (hO_meas : Measurable O)
    (hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O)
    (hO_lip : ∀ u v : Fin m → ℝ, |O u - O v| ≤ L_O * ∑ r : Fin m, |u r - v r|)
    {d_W d_G : Fin N → ℝ}
    (hdW_mono : Monotone d_W) (hdG_mono : Monotone d_G)
    (hdW_bd : ∀ a : Fin N, |d_W a| ≤ 3) (hdG_bd : ∀ a : Fin N, |d_G a| ≤ 3)
    (hdW_gap : ∀ a b : Fin N, a < b → δ₀ ≤ d_W b - d_W a)
    (hdG_gap : ∀ a b : Fin N, a < b → δ₀ ≤ d_G b - d_G a)
    (hdW_rig : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |d_W b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_rig))
    (hdG_rig : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |d_G b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_rig))
    (hdW_w1 : (N : ℝ)⁻¹ * ∑ b : Fin N,
      |d_W b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) / 12))
    (hdG_w1 : (N : ℝ)⁻¹ * ∑ b : Fin N,
      |d_G b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) / 12))
    (hstepA : ∀ (d₀ d₁ : Fin N → ℝ),
      Monotone d₀ → Monotone d₁ → (∀ b, |d₀ b| ≤ 3) → (∀ b, |d₁ b| ≤ 3) →
      (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
        (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |d₀ b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) →
      (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
        (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) → d₀ b = d₁ b) →
      (N : ℝ)⁻¹ * ∑ b : Fin N, |d₀ b - d₁ b| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 12) →
      ∀ u : ℝ, 0 < u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) →
        |(∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₁) g)
              (isHermitian_matrixOUMix u (isHermitian_diagReal d₁) g) i m)
            ∂gaussianMatrixMeasure N) -
         (∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₀) g)
              (isHermitian_matrixOUMix u (isHermitian_diagReal d₀) g) i m)
            ∂gaussianMatrixMeasure N)| ≤ C_A * (N : ℝ) ^ (-(7 : ℝ) / 180))
    (hba_all : ∀ x₀ : Fin N → ℝ, Monotone x₀ → (∀ a : Fin N, |x₀ a| ≤ 3) →
      let h : ℝ := h_tot / (J : ℝ)
      let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
      let Good : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
        {g | ∀ k ≤ J * B, ∀ p q : Fin N, p < q →
          r_gap ≤ dysonChain δ_micro (extendNoise g) x₀ k q -
            dysonChain δ_micro (extendNoise g) x₀ k p}
      ∫ g, (if g ∈ Good then
        ∑ a : Fin N, ∑ b : Fin N,
          |dysonTangentProp δ_micro (extendNoise g) x₀ 0 (J * B) a b -
           dysonProp (fun j ↦ dysonRate (dysonChain δ_micro (extendNoise g) x₀ (j * B)))
             h 0 J a b|
        else 0) ∂dysonChainMeasure N (J * B) ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hnc_all : ∀ (K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 / 2 →
      ∀ x₀ : Fin N → ℝ, Monotone x₀ → (∑ a : Fin N, (x₀ a) ^ 2 ≤ 9 * (N : ℝ)) →
      (∀ a b : Fin N, a < b → δ₀ ≤ x₀ b - x₀ a) →
      (dysonChainMeasure N K).real
        {g | ¬ ∀ k ≤ K, ∀ p q : Fin N, p < q →
          r_gap < dysonChain δ (extendNoise g) x₀ k q -
            dysonChain δ (extendNoise g) x₀ k p} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hosc_all : ∀ (x₀ u₀ : Fin N → ℝ),
      (∀ a, |u₀ a| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) →
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      ∃ Bad : Set (Fin J → Fin N × Fin N → ℝ),
        (dysonChainMeasure N J).real Bad ≤ 2 * (N : ℝ) ^ (-(10 : ℝ)) ∧
        ∀ g, g ∉ Bad →
          dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro x₀ κ'
            ((N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) r_gap R_G g →
          ∀ r : Fin m,
            |(dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) x₀ j))
                h 0 J *ᵥ u₀) ⟨i.val + (r.val + 1), by omega⟩ -
             (dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) x₀ j))
                h 0 J *ᵥ u₀) i| ≤
              C_osc * (2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) * (N : ℝ) ^ (-c_osc))
    (hrig_dG :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      (dysonChainMeasure N J).real
        {g | ¬ ∀ k ≤ J, ∀ a : Fin N,
          (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
          |dysonChain δ_macro (extendNoise g) d_G k a - semicircleClassicalLocation N a.rev| ≤
            (N : ℝ) ^ (-(1 : ℝ) + 1 / 400)} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hedge_dG :
      let h : ℝ := h_tot / (J : ℝ)
      let δ_macro : ℝ := 1 - Real.exp (-h)
      (dysonChainMeasure N J).real
        {g | ¬ ∀ k ≤ J, ∀ a : Fin N,
          |dysonChain δ_macro (extendNoise g) d_G k a| ≤ 4} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hop : (dysonChainMeasure N J).real
      {g | ∃ j : Fin J, R_G < ‖gaussianEnsemble 2 N (g j)‖} ≤ (N : ℝ) ^ (-(10 : ℝ))) :
    let t_flow : ℝ := 1 - Real.exp (-h_tot)
    |(∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d_W) g)
          (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d_W) g) i m)
        ∂gaussianMatrixMeasure N) -
     (∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d_G) g)
          (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d_G) g) i m)
        ∂gaussianMatrixMeasure N)| ≤
      (C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) := by
  intro t_flow
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  let U_max : ℝ := 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)
  have hU0 : 0 ≤ U_max := by dsimp only [U_max]; positivity
  let d_mid : Fin N → ℝ := beyClmpV d_W d_G U_max
  have hdm_mono : Monotone d_mid := monotone_clampVec hdW_mono hdG_mono U_max
  have hdm_bd : ∀ a : Fin N, |d_mid a| ≤ 3 := fun a ↦
    (abs_clampVec_le_max d_W d_G hU0 a).trans (max_le (hdW_bd a) (hdG_bd a))
  have hdm_gap : ∀ a b : Fin N, a < b → δ₀ ≤ d_mid b - d_mid a := fun a b hab ↦
    clampVec_gap_ge (hdW_gap a b hab) (hdG_gap a b hab)
  have hdm_diff : ∀ a : Fin N, |d_mid a - d_G a| ≤ U_max := fun a ↦
    abs_clampVec_sub_le d_W d_G hU0 a
  have hdm_eq_W : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) → d_W b = d_mid b := fun b hb1 hb2 ↦ by
    have htri : |d_W b - d_G b| ≤ U_max := by
      have h1 : |d_W b - d_G b| ≤ |d_W b - semicircleClassicalLocation N b.rev| +
          |d_G b - semicircleClassicalLocation N b.rev| := by
        simpa only [abs_sub_comm (d_G b)] using
          abs_sub_le (d_W b) (semicircleClassicalLocation N b.rev) (d_G b)
      linarith only [h1, hdW_rig b hb1 hb2, hdG_rig b hb1 hb2]
    exact (clampVec_eq_left htri).symm
  have hdW_rig200 : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |d_W b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) :=
    fun b hb1 hb2 ↦ (hdW_rig b hb1 hb2).trans
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
  have hL1 : (N : ℝ)⁻¹ * ∑ b : Fin N, |d_W b - d_mid b| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 12) := by
    have hsum : ∑ b : Fin N, |d_W b - d_mid b| ≤
        ∑ b : Fin N, |d_W b - semicircleClassicalLocation N b.rev| +
        ∑ b : Fin N, |d_G b - semicircleClassicalLocation N b.rev| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ ↦ (abs_sub_clampVec_le d_W d_G hU0 b).trans ?_
      simpa only [abs_sub_comm (d_G b)] using
        abs_sub_le (d_W b) (semicircleClassicalLocation N b.rev) (d_G b)
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
    rw [mul_add] at hmul
    linarith only [hmul, hdW_w1, hdG_w1]
  have htflow_pos : 0 < t_flow := by
    dsimp only [t_flow]; linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hht0)]
  have htflow_le80 : t_flow ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) := by
    have h1 : t_flow ≤ h_tot := by
      dsimp only [t_flow]; linarith only [Real.add_one_le_exp (-h_tot)]
    exact h1.trans hht_80
  have hA := hstepA d_W d_mid hdW_mono hdm_mono hdW_bd hdm_bd hdW_rig200 hdm_eq_W hL1
    t_flow htflow_pos htflow_le80
  have hB_cmp := dyson_short_range_gap_comparison hN hJ hB hht0 hht1 hU0 hU1 hU_rig hCosc.le him
    hLO hO_meas hO_bd hO_lip hdG_mono hdm_mono hdG_bd hdm_bd hdG_gap hdm_gap hdm_diff
    hba_all hnc_all (fun x₀ ↦ hosc_all x₀ (fun a ↦ d_mid a - d_G a) hdm_diff)
    hrig_dG hedge_dG hop
  have hA_cf : C_A * (N : ℝ) ^ (-(7 : ℝ) / 180) ≤ C_A * (N : ℝ) ^ (-c_final) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hc_180])) hCA.le
  have hB_cf : L_O * (N : ℝ) * (m : ℝ) *
      (C_osc * U_max * (N : ℝ) ^ (-c_osc) +
        2 * U_max * ((N : ℝ) ^ (-(10 : ℝ)) + 2 * (N : ℝ) ^ (-(10 : ℝ)) +
          2 * (N : ℝ) ^ (-(10 : ℝ)) + (N : ℝ) ^ (-(10 : ℝ)) +
          (N : ℝ) ^ (-(10 : ℝ)) + (N : ℝ) ^ (-(10 : ℝ)))) ≤
      (2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) := by
    have hterm1 : (N : ℝ) * U_max * (N : ℝ) ^ (-c_osc) ≤ 2 * (N : ℝ) ^ (-c_final) := by
      have heq : (N : ℝ) * U_max * (N : ℝ) ^ (-c_osc) = 2 * (N : ℝ) ^ (ε_rig - c_osc) := by
        dsimp only [U_max]
        calc (N : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) * (N : ℝ) ^ (-c_osc)
            = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε_rig) * (N : ℝ) ^ (-c_osc)) := by
              rw [Real.rpow_one]; ring
          _ = 2 * (N : ℝ) ^ (ε_rig - c_osc) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε_osc, hc_osc2]))
        (by norm_num)
    have hterm2 : (N : ℝ) * (2 * U_max * (8 * (N : ℝ) ^ (-(10 : ℝ)))) ≤
        32 * (N : ℝ) ^ (-c_final) := by
      have heq : (N : ℝ) * (2 * U_max * (8 * (N : ℝ) ^ (-(10 : ℝ)))) =
          32 * (N : ℝ) ^ (-(10 : ℝ) + ε_rig) := by
        dsimp only [U_max]
        calc (N : ℝ) * (2 * (2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) * (8 * (N : ℝ) ^ (-(10 : ℝ))))
            = 32 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε_rig) *
                (N : ℝ) ^ (-(10 : ℝ))) := by rw [Real.rpow_one]; ring
          _ = 32 * (N : ℝ) ^ (-(10 : ℝ) + ε_rig) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε_400, hc_9]))
        (by norm_num)
    have h8 : (N : ℝ) ^ (-(10 : ℝ)) + 2 * (N : ℝ) ^ (-(10 : ℝ)) +
        2 * (N : ℝ) ^ (-(10 : ℝ)) + (N : ℝ) ^ (-(10 : ℝ)) +
        (N : ℝ) ^ (-(10 : ℝ)) + (N : ℝ) ^ (-(10 : ℝ)) = 8 * (N : ℝ) ^ (-(10 : ℝ)) := by ring
    rw [h8]
    have hsplit_l : L_O * (N : ℝ) * (m : ℝ) *
        (C_osc * U_max * (N : ℝ) ^ (-c_osc) + 2 * U_max * (8 * (N : ℝ) ^ (-(10 : ℝ)))) =
        L_O * (m : ℝ) * (C_osc * ((N : ℝ) * U_max * (N : ℝ) ^ (-c_osc)) +
          (N : ℝ) * (2 * U_max * (8 * (N : ℝ) ^ (-(10 : ℝ))))) := by ring
    rw [hsplit_l]
    calc L_O * (m : ℝ) * (C_osc * ((N : ℝ) * U_max * (N : ℝ) ^ (-c_osc)) +
            (N : ℝ) * (2 * U_max * (8 * (N : ℝ) ^ (-(10 : ℝ)))))
        ≤ L_O * (m : ℝ) * (C_osc * (2 * (N : ℝ) ^ (-c_final)) +
            32 * (N : ℝ) ^ (-c_final)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hterm1 hCosc.le) hterm2) (by positivity)
      _ = (2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) := by ring
  let I_W := ∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d_W) g)
      (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d_W) g) i m) ∂gaussianMatrixMeasure N
  let I_mid := ∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d_mid) g)
      (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d_mid) g) i m) ∂gaussianMatrixMeasure N
  let I_G := ∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d_G) g)
      (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d_G) g) i m) ∂gaussianMatrixMeasure N
  have htri : |I_W - I_G| ≤ |I_mid - I_W| + |I_mid - I_G| := by
    simpa only [abs_sub_comm I_mid I_W] using abs_sub_le I_W I_mid I_G
  have hB' : |I_mid - I_G| ≤ (2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) *
      (N : ℝ) ^ (-c_final) := hB_cmp.trans hB_cf
  have hA' : |I_mid - I_W| ≤ C_A * (N : ℝ) ^ (-c_final) := hA.trans hA_cf
  change |I_W - I_G| ≤ _
  linarith only [htri, hA', hB']

/-- **Large-`N` comparison assembly**: for fixed `N` above all quantitative thresholds, combines
Green function comparison (`t_gc`), OU time splitting (`t_pre + t_flow`), high-probability good
events `GoodW` and `GoodG` on `H_pre` and `GUE(N)`, and `dyson_pairwise_good_bound`. -/
private lemma dyson_large_N_comparison.{u}
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N m : ℕ} (hN : 1 ≤ N)
    {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hMom : ∀ p : ℕ, 1 ≤ p → ∀ a b : Fin N,
      MemLp (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * H s a b) p P ∧
      ∫ s, ‖((Real.sqrt N : ℝ) : ℂ) * H s a b‖ ^ p ∂P ≤ μ p)
    {κ' C_A C_osc c_osc c_exp C_h Γ ε_rig c_final B_O L_O : ℝ}
    (hCA : 0 < C_A) (hCosc : 0 < C_osc) (hCh : 0 < C_h)
    (hε_rig0 : 0 < ε_rig) (hε_400 : ε_rig ≤ 1 / 400) (hε_osc : ε_rig ≤ c_osc / 2)
    (hc_250 : c_final ≤ 1 / 250) (hc_180 : c_final ≤ 7 / 180) (hc_osc2 : c_final ≤ c_osc / 2)
    (hBO : 0 < B_O) (hLO : 0 ≤ L_O)
    {i : Fin N} (hi_lo : κ' * (N : ℝ) ≤ (i.val + 1 : ℝ))
    (hi_hi : (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ)) (him : i.val + 1 + m ≤ N)
    {O : (Fin m → ℝ) → ℝ} (hO_meas : Measurable O)
    (hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O)
    (hO_lip : ∀ u v : Fin m → ℝ, |O u - O v| ≤ L_O * ∑ r : Fin m, |u r - v r|)
    (ht_gc0 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 20))
    (ht_gc1 : (N : ℝ) ^ (-(1 : ℝ) + 1 / 20) ≤ min (c₁ / 2) (1 / 2))
    (hgc_N :
      let t_gc : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 20)
      |(∫ s, O (bulkGapTuple (H s) (hW.isHermitian s) i m) ∂P) -
       (∫ ωg, O (bulkGapTuple (gaussianDivisibleMatrix H P t_gc ωg)
           (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t_gc ωg) i m)
         ∂(P.prod (gaussianMatrixMeasure N)))| ≤ (N : ℝ) ^ (-(1 : ℝ) / 250))
    (hht0 : 0 < 3 * ((2 / bulkMinDensity κ') *
      (Γ ^ (Nat.floor (((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ) - 1) *
        (N : ℝ) ^ ((3 : ℝ) / 400) / (N : ℝ))))
    (hht_80 : 3 * ((2 / bulkMinDensity κ') *
      (Γ ^ (Nat.floor (((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ) - 1) *
        (N : ℝ) ^ ((3 : ℝ) / 400) / (N : ℝ))) ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80))
    (hosc_J :
      let R_min' : ℝ := (N : ℝ) ^ ((3 : ℝ) / 400)
      let M : ℕ := Nat.floor (((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ)
      let R₁ : ℝ := Γ ^ (M - 1) * R_min'
      let h_tot : ℝ := 3 * ((2 / bulkMinDensity κ') * (R₁ / (N : ℝ)))
      ∀ (J : ℕ), 3 * Γ ^ M ≤ (J : ℝ) →
        let h : ℝ := h_tot / (J : ℝ)
        let δ : ℝ := 1 - Real.exp (-h)
        h ≤ 1 / 2 →
        ∀ {δ_rig r_gap R_G U_max : ℝ},
          0 ≤ δ_rig → δ_rig ≤ (N : ℝ) ^ (-(1 : ℝ) + (1 : ℝ) / 200) →
          0 < r_gap → 0 ≤ R_G → 0 ≤ U_max →
          Real.sqrt δ * R_G ≤ Real.sqrt (1 - δ) * r_gap / 8 →
          let err_h : ℝ :=
            C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6
          err_h ≤ 1 →
          ∀ (x₀ u₀ : Fin N → ℝ) (i : Fin N),
            (∀ x, |u₀ x| ≤ U_max) →
            κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
            ∃ Bad : Set (Fin J → Fin N × Fin N → ℝ),
              (dysonChainMeasure N J).real Bad ≤
                10 * (N : ℝ) ^ 2 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) + err_h ∧
              ∀ g, g ∉ Bad →
                dysonGoodTraj 0 J (Nat.zero_add J).le δ x₀ κ' δ_rig r_gap R_G g →
                ∀ x ∈ idxBall i R_min', ∀ y ∈ idxBall i R_min',
                  |(dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                      h 0 J *ᵥ u₀) x -
                   (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                      h 0 J *ᵥ u₀) y| ≤ C_osc * U_max * (N : ℝ) ^ (-c_osc))
    (hstepA : ∀ (d₀ d₁ : Fin N → ℝ),
      Monotone d₀ → Monotone d₁ → (∀ b, |d₀ b| ≤ 3) → (∀ b, |d₁ b| ≤ 3) →
      (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
        (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |d₀ b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) →
      (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
        (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) → d₀ b = d₁ b) →
      (N : ℝ)⁻¹ * ∑ b : Fin N, |d₀ b - d₁ b| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 12) →
      ∀ u : ℝ, 0 < u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) →
        |(∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₁) g)
              (isHermitian_matrixOUMix u (isHermitian_diagReal d₁) g) i m)
            ∂gaussianMatrixMeasure N) -
         (∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₀) g)
              (isHermitian_matrixOUMix u (isHermitian_diagReal d₀) g) i m)
            ∂gaussianMatrixMeasure N)| ≤ C_A * (N : ℝ) ^ (-(7 : ℝ) / 180))
    (hexp_N : 10 * (N : ℝ) ^ 2 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) ≤
      (N : ℝ) ^ (-(10 : ℝ)))
    (h4_79 : (4 : ℝ) ≤ (N : ℝ) ^ ((79 : ℝ) / 80))
    (h2_380 : (2 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 80))
    (h2_34 : (2 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4))
    (h3_400 : (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 400))
    (hm_3400 : (m : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 400))
    (heW_N : ∀ {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (H' : Ω' → Matrix (Fin N) (Fin N) ℂ)
      (hW' : IsAsymptoticWignerMatrix H' P' (min (c₁ / 2) 1) (max (2 * c₂) 1) (2 * (c₃ + c₂ + 1))),
      (∀ p : ℕ, 1 ≤ p → ∀ a b : Fin N,
        MemLp (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * H' s a b) p P' ∧
        ∫ s, ‖((Real.sqrt N : ℝ) : ℂ) * H' s a b‖ ^ p ∂P' ≤ divisibleMomentBound μ p) →
      P'.real {s : Ω' | ∃ j : Fin (Fintype.card (Fin N)),
        (3 : ℝ) < |(hW'.isHermitian s).eigenvalues₀ j|} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hwW_N : ∀ {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (H' : Ω' → Matrix (Fin N) (Fin N) ℂ)
      (hW' : IsAsymptoticWignerMatrix H' P' (min (c₁ / 2) 1) (max (2 * c₂) 1) (2 * (c₃ + c₂ + 1))),
      (∀ p : ℕ, 1 ≤ p → ∀ a b : Fin N,
        MemLp (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * H' s a b) p P' ∧
        ∫ s, ‖((Real.sqrt N : ℝ) : ℂ) * H' s a b‖ ^ p ∂P' ≤ divisibleMomentBound μ p) →
      P'.real {s : Ω' | ¬ ((N : ℝ)⁻¹ * ∑ a : Fin N,
        |eigAsc (H' s) (hW'.isHermitian s) a - semicircleClassicalLocation N a.rev| ≤
          (N : ℝ) ^ (-(1 / 12 : ℝ)))} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hrW_N : ∀ {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (H' : Ω' → Matrix (Fin N) (Fin N) ℂ)
      (hW' : IsAsymptoticWignerMatrix H' P' (min (c₁ / 2) 1) (max (2 * c₂) 1) (2 * (c₃ + c₂ + 1))),
      (∀ p : ℕ, 1 ≤ p → ∀ a b : Fin N,
        MemLp (fun s ↦ ((Real.sqrt N : ℝ) : ℂ) * H' s a b) p P' ∧
        ∫ s, ‖((Real.sqrt N : ℝ) : ℂ) * H' s a b‖ ^ p ∂P' ≤ divisibleMomentBound μ p) →
      P'.real {s : Ω' | ¬ ∀ a : Fin N,
        (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
        |(hW'.isHermitian s).eigenvalues₀ (a.rev.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε_rig)} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (heG_N : (gaussianMatrixMeasure N).real {g | ∃ j : Fin (Fintype.card (Fin N)),
      (3 : ℝ) < |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j|} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hwG_N : (gaussianMatrixMeasure N).real {g | ¬ ((N : ℝ)⁻¹ * ∑ a : Fin N,
      |eigAsc (gaussianEnsemble 2 N g)
        ((isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isHermitian g) a -
        semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)))} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (hrG_N : (gaussianMatrixMeasure N).real {g | ¬ ∀ a : Fin N,
      (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
      |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (a.rev.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε_rig)} ≤ (N : ℝ) ^ (-(10 : ℝ)))
    (htr_rig_N : ∀ (K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 →
      (gaussianMatrixMeasure N).real {g₀ | (N : ℝ) ^ (-(10 : ℝ)) < (dysonChainMeasure N K).real
        {g | ¬ ∀ k ≤ K, ∀ a : Fin N,
          (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
          |dysonChain δ (extendNoise g)
              (eigAsc (gaussianEnsemble 2 N g₀) (isHermitian_gaussianEnsemble 2 N g₀)) k a -
            semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + (1 : ℝ) / 400)}} ≤
        (N : ℝ) ^ (-(10 : ℝ)))
    (htr_edge_N : ∀ (K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 →
      (gaussianMatrixMeasure N).real {g₀ | (N : ℝ) ^ (-(10 : ℝ)) < (dysonChainMeasure N K).real
        {g | ¬ ∀ k ≤ K, ∀ a : Fin N,
          |dysonChain δ (extendNoise g)
            (eigAsc (gaussianEnsemble 2 N g₀) (isHermitian_gaussianEnsemble 2 N g₀)) k a| ≤ 4}} ≤
        (N : ℝ) ^ (-(10 : ℝ))) :
    |(∫ s, O (bulkGapTuple (H s) (hW.isHermitian s) i m) ∂P) -
     (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
         (isHermitian_gaussianEnsemble 2 N g) i m) ∂gaussianMatrixMeasure N)| ≤
      (1 + C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ) + 20 * B_O) *
        (N : ℝ) ^ (-c_final) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  let t_gc : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 20)
  let R_min' : ℝ := (N : ℝ) ^ ((3 : ℝ) / 400)
  let M : ℕ := Nat.floor (((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ)
  let R₁ : ℝ := Γ ^ (M - 1) * R_min'
  let h_tot : ℝ := 3 * ((2 / bulkMinDensity κ') * (R₁ / (N : ℝ)))
  let t_flow : ℝ := 1 - Real.exp (-h_tot)
  have hht_le4 : h_tot ≤ 1 / 4 := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) ≤ 1 / 4 := by
      rw [show (-(1 : ℝ) + 1 / 80) = -((79 : ℝ) / 80) by norm_num, Real.rpow_neg hN_pos.le,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h4_79
    exact hht_80.trans h1
  have hht_half : h_tot ≤ 1 / 2 := hht_le4.trans (by norm_num)
  have htflow_pos : 0 < t_flow := by
    dsimp only [t_flow]; linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hht0)]
  have htflow_le_htot : t_flow ≤ h_tot := by
    dsimp only [t_flow]; linarith only [Real.add_one_le_exp (-h_tot)]
  have htflow_le4 : t_flow ≤ 1 / 4 := htflow_le_htot.trans hht_le4
  have htflow_lt_gc : t_flow < t_gc := by
    have h80_pos : (0 : ℝ) < (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) := Real.rpow_pos_of_pos hN_pos _
    have hsplit : t_gc = (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) * (N : ℝ) ^ ((3 : ℝ) / 80) := by
      dsimp only [t_gc]; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have h2le : 2 * (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) ≤ t_gc := by
      rw [hsplit, mul_comm 2]
      exact mul_le_mul_of_nonneg_left h2_380 h80_pos.le
    linarith only [htflow_le_htot, hht_80, h80_pos, h2le]
  have hU1 : 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤ 1 := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤ (N : ℝ) ^ (-((3 : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε_400])
    have h2 : (N : ℝ) ^ (-((3 : ℝ) / 4)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hN_pos.le, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h2_34
    linarith only [h1, h2]
  have hU_rig : (N : ℝ) ^ (-(1 : ℝ) + 1 / 400) + 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤
      (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 400) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε_400])
    have h2 : 3 * (N : ℝ) ^ (-(1 : ℝ) + 1 / 400) ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) := by
      calc 3 * (N : ℝ) ^ (-(1 : ℝ) + 1 / 400)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 400) :=
            mul_le_mul_of_nonneg_right h3_400 (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    linarith only [h1, h2]
  -- OU time split on `H₀ = bulkDivBase H P t_gc`
  let H₀ : Ω → Matrix (Fin N) (Fin N) ℂ := bulkDivBase H P t_gc
  have hW_base : IsAsymptoticWignerMatrix H₀ P (c₁ / 2) (2 * c₂) (2 * (c₃ + c₂ + 1)) :=
    isAsymptoticWignerMatrix_divisibleBase hN hW ht_gc0 ht_gc1
  have hH₀_meas : ∀ a b : Fin N, Measurable fun s ↦ H₀ s a b :=
    ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW_base).2.2.2.2.1
  have hMom_base := uniformMoments_divisibleBase hN hW ht_gc0 ht_gc1 hMom
  obtain ⟨ht_pre_pos, _, ht_pre_le1, _, hΦ_meas, hΦ_bd, hW_id, hG_id, hsm_W, hsm_G⟩ :=
    ou_time_split_identities.{u} P hN hW_base.isHermitian hH₀_meas htflow_pos htflow_lt_gc
      (ht_gc1.trans (min_le_right _ _)) i hO_meas hO_bd
  let t_pre : ℝ := (t_gc - t_flow) / (1 - t_flow)
  let H_pre : Ω × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun p ↦ matrixOUMix t_pre (H₀ p.1) p.2
  let P_pre : Measure (Ω × (Fin N × Fin N → ℝ)) := P.prod (gaussianMatrixMeasure N)
  let Φ : (Fin N → ℝ) → ℝ := fun d ↦
    ∫ g, O (bulkGapTuple (matrixOUMix t_flow (diagReal d) g)
      (isHermitian_matrixOUMix t_flow (isHermitian_diagReal d) g) i m) ∂gaussianMatrixMeasure N
  have hW_pre : IsAsymptoticWignerMatrix H_pre P_pre
      (min (c₁ / 2) 1) (max (2 * c₂) 1) (2 * (c₃ + c₂ + 1)) :=
    isAsymptoticWignerMatrix_matrixOUMix hN hW_base ht_pre_pos.le ht_pre_le1
  have hMom_pre := uniformMoments_matrixOUMix hN ht_pre_pos.le ht_pre_le1 hMom_base
  let dW : Ω × (Fin N × Fin N → ℝ) → Fin N → ℝ := fun p ↦ eigAsc (H_pre p) (hW_pre.isHermitian p)
  let dG : (Fin N × Fin N → ℝ) → Fin N → ℝ :=
    fun g₁ ↦ eigAsc (gaussianEnsemble 2 N g₁) (isHermitian_gaussianEnsemble 2 N g₁)
  have hdW_meas : Measurable dW :=
    measurable_eigAsc_of_measurable (measurable_matrixOUMix_prod t_pre hH₀_meas) _
  have hdG_meas : Measurable dG :=
    measurable_eigAsc_of_measurable (measurable_gaussianEnsemble_two N) _
  -- Initial minimum gaps `δ_W, δ_G` and noncollision floor `r_gap`
  have hN10_pos : (0 : ℝ) < (N : ℝ) ^ (-(10 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  obtain ⟨δ_W, hδW_pos, hδW_prob⟩ := exists_min_gap_of_ae_strictMono P_pre
    (fun a ↦ (measurable_pi_apply a).comp hdW_meas) hsm_W hN10_pos
  obtain ⟨δ_G, hδG_pos, hδG_prob⟩ := exists_min_gap_of_ae_strictMono (gaussianMatrixMeasure N)
    (fun a ↦ (measurable_pi_apply a).comp hdG_meas) hsm_G hN10_pos
  let δ₀ : ℝ := min δ_W δ_G
  have hδ₀_pos : 0 < δ₀ := lt_min hδW_pos hδG_pos
  obtain ⟨C_nc, hCnc_pos, hnc_thm⟩ :=
    prob_dysonChain_noncollision_compl_le (N := N) hδ₀_pos (by positivity : (0 : ℝ) ≤ 9 * (N : ℝ))
  let r_gap : ℝ := min 1 (((N : ℝ) ^ (-(10 : ℝ)) / C_nc) ^ (4 : ℕ))
  have hr_gap_pos : 0 < r_gap := lt_min zero_lt_one (by positivity)
  have hCnc_rgap : C_nc * r_gap ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(10 : ℝ)) := by
    have hr_le : r_gap ≤ ((N : ℝ) ^ (-(10 : ℝ)) / C_nc) ^ (4 : ℕ) := min_le_right _ _
    have hpow : r_gap ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(10 : ℝ)) / C_nc := by
      calc r_gap ^ ((1 : ℝ) / 4)
          ≤ (((N : ℝ) ^ (-(10 : ℝ)) / C_nc) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hr_gap_pos.le hr_le (by norm_num)
        _ = (N : ℝ) ^ (-(10 : ℝ)) / C_nc := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc C_nc * r_gap ^ ((1 : ℝ) / 4)
        ≤ C_nc * ((N : ℝ) ^ (-(10 : ℝ)) / C_nc) := mul_le_mul_of_nonneg_left hpow hCnc_pos.le
      _ = (N : ℝ) ^ (-(10 : ℝ)) := by field_simp [hCnc_pos.ne']
  -- Two-scale step counts `J` and `B`
  obtain ⟨J₀, _, hba_J⟩ := two_scale_block_averaging hN htflow_pos htflow_le4 hr_gap_pos hN10_pos
    (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨J, hJ_ge, hh_half, hδm_pos, hδm_half, hJδm_le, hsmall, herr_J, hop_J⟩ :=
    exists_macro_step_params hN hht0 hht_half hr_gap_pos hCh hN10_pos
      (max J₀ (Nat.ceil (3 * Γ ^ M) + 1))
  have hJ1 : 1 ≤ J := le_trans (le_max_left _ _) hJ_ge
  have hJ_J₀ : J₀ ≤ J := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hJ_ge)
  have hJ_Γ : 3 * Γ ^ M ≤ (J : ℝ) := by
    have h1 : (Nat.ceil (3 * Γ ^ M) : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hJ_ge))
    exact (Nat.le_ceil _).trans h1
  obtain ⟨B, hB1, hba_B⟩ := hba_J J hJ_J₀
  let h : ℝ := h_tot / (J : ℝ)
  let δ_macro : ℝ := 1 - Real.exp (-h)
  let R_G : ℝ := (J : ℝ) ^ ((1 : ℝ) / 40)
  have hRG_nn : 0 ≤ R_G := by dsimp only [R_G]; positivity
  have hJδm_le1 : (J : ℝ) * δ_macro ≤ 1 := hJδm_le.trans (by linarith only [hht_half])
  have hlog_tf : -Real.log (1 - t_flow) = h_tot := by
    dsimp only [t_flow]; rw [sub_sub_cancel, Real.log_exp, neg_neg]
  have hba_all := hba_B B le_rfl
  dsimp only at hba_all
  rw [hlog_tf] at hba_all
  have hnc_all : ∀ (K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 / 2 →
      ∀ x₀ : Fin N → ℝ, Monotone x₀ → (∑ a : Fin N, (x₀ a) ^ 2 ≤ 9 * (N : ℝ)) →
      (∀ a b : Fin N, a < b → δ₀ ≤ x₀ b - x₀ a) →
      (dysonChainMeasure N K).real
        {g | ¬ ∀ k ≤ K, ∀ p q : Fin N, p < q →
          r_gap < dysonChain δ (extendNoise g) x₀ k q -
            dysonChain δ (extendNoise g) x₀ k p} ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
    fun K δ hδ0 hδ1 hKδ x₀ hx₀_m hx₀_l2 hx₀_g ↦
      (hnc_thm x₀ hx₀_m hx₀_l2 hx₀_g K δ hδ0 hδ1 hKδ r_gap ⟨hr_gap_pos, min_le_left _ _⟩).trans
        hCnc_rgap
  have hosc_all : ∀ (x₀ u₀ : Fin N → ℝ),
      (∀ a, |u₀ a| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) →
      ∃ Bad : Set (Fin J → Fin N × Fin N → ℝ),
        (dysonChainMeasure N J).real Bad ≤ 2 * (N : ℝ) ^ (-(10 : ℝ)) ∧
        ∀ g, g ∉ Bad →
          dysonGoodTraj 0 J (Nat.zero_add J).le δ_macro x₀ κ'
            ((N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) r_gap R_G g →
          ∀ r : Fin m,
            |(dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) x₀ j))
                h 0 J *ᵥ u₀) ⟨i.val + (r.val + 1), by omega⟩ -
             (dysonProp (fun j ↦ dysonRate (dysonChain δ_macro (extendNoise g) x₀ j))
                h 0 J *ᵥ u₀) i| ≤
              C_osc * (2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) * (N : ℝ) ^ (-c_osc) := by
    intro x₀ u₀ hu₀
    have herr_le1 : C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6 ≤ 1 :=
      herr_J.trans (Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num))
    obtain ⟨Bad, hBad_p, hBad_g⟩ := hosc_J J hJ_Γ hh_half
      (δ_rig := (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) (r_gap := r_gap) (R_G := R_G)
      (U_max := 2 * (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) (by positivity) le_rfl hr_gap_pos hRG_nn
      (by positivity) hsmall herr_le1 x₀ u₀ i hu₀ hi_lo hi_hi
    refine ⟨Bad, hBad_p.trans (by linarith only [hexp_N, herr_J]), fun g hg htraj r ↦ ?_⟩
    have hi_mem : i ∈ idxBall i R_min' :=
      mem_idxBall.mpr (by rw [idxDist_def, sub_self, abs_zero]; dsimp only [R_min']; positivity)
    have hr_mem : ⟨i.val + (r.val + 1), by omega⟩ ∈ idxBall i R_min' :=
      mem_idxBall.mpr (by
        rw [idxDist_def]; push_cast
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        have hr_le : (r.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast r.isLt
        dsimp only [R_min']; linarith only [hr_le, hm_3400])
    exact hBad_g g hg htraj ⟨i.val + (r.val + 1), by omega⟩ hr_mem i hi_mem
  have hop : (dysonChainMeasure N J).real
      {g | ∃ j : Fin J, R_G < ‖gaussianEnsemble 2 N (g j)‖} ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
    (prob_exists_opNorm_gaussianEnsemble_gt_le (K := J) hN hRG_nn).trans hop_J
  -- High-probability good sets `GoodW` (complement `≤ 4 * N^(-10)`) and `GoodG` (`≤ 6 * N^(-10)`)
  let BadW₁ : Set (Ω × (Fin N × Fin N → ℝ)) :=
    {p | ∃ j : Fin (Fintype.card (Fin N)), (3 : ℝ) < |(hW_pre.isHermitian p).eigenvalues₀ j|}
  let BadW₂ : Set (Ω × (Fin N × Fin N → ℝ)) :=
    {p | ¬ ((N : ℝ)⁻¹ * ∑ a : Fin N, |dW p a - semicircleClassicalLocation N a.rev| ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)))}
  let BadW₃ : Set (Ω × (Fin N × Fin N → ℝ)) :=
    {p | ¬ ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) →
      (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
      |(hW_pre.isHermitian p).eigenvalues₀ (a.rev.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε_rig)}
  let BadW₄ : Set (Ω × (Fin N × Fin N → ℝ)) :=
    {p | ¬ ∀ a b : Fin N, a < b → δ_W ≤ dW p b - dW p a}
  let GoodW : Set (Ω × (Fin N × Fin N → ℝ)) := (BadW₁ ∪ BadW₂ ∪ BadW₃ ∪ BadW₄)ᶜ
  have hGoodW_prob : P_pre.real GoodWᶜ ≤ 4 * (N : ℝ) ^ (-(10 : ℝ)) := by
    rw [show GoodWᶜ = BadW₁ ∪ BadW₂ ∪ BadW₃ ∪ BadW₄ from compl_compl _]
    have h1 : P_pre.real BadW₁ ≤ (N : ℝ) ^ (-(10 : ℝ)) := heW_N P_pre H_pre hW_pre hMom_pre
    have h2 : P_pre.real BadW₂ ≤ (N : ℝ) ^ (-(10 : ℝ)) := hwW_N P_pre H_pre hW_pre hMom_pre
    have h3 : P_pre.real BadW₃ ≤ (N : ℝ) ^ (-(10 : ℝ)) := hrW_N P_pre H_pre hW_pre hMom_pre
    have h4 : P_pre.real BadW₄ ≤ (N : ℝ) ^ (-(10 : ℝ)) := hδW_prob
    have hu1 := measureReal_union_le (μ := P_pre) (BadW₁ ∪ BadW₂ ∪ BadW₃) BadW₄
    have hu2 := measureReal_union_le (μ := P_pre) (BadW₁ ∪ BadW₂) BadW₃
    have hu3 := measureReal_union_le (μ := P_pre) BadW₁ BadW₂
    linarith only [h1, h2, h3, h4, hu1, hu2, hu3]
  let BadG₁ : Set (Fin N × Fin N → ℝ) :=
    {g | ∃ j : Fin (Fintype.card (Fin N)),
      (3 : ℝ) < |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j|}
  let BadG₂ : Set (Fin N × Fin N → ℝ) :=
    {g | ¬ ((N : ℝ)⁻¹ * ∑ a : Fin N, |dG g a - semicircleClassicalLocation N a.rev| ≤
      (N : ℝ) ^ (-(1 / 12 : ℝ)))}
  let BadG₃ : Set (Fin N × Fin N → ℝ) :=
    {g | ¬ ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) →
      (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
      |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (a.rev.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-1 + ε_rig)}
  let BadG₄ : Set (Fin N × Fin N → ℝ) := {g | ¬ ∀ a b : Fin N, a < b → δ_G ≤ dG g b - dG g a}
  let BadG₅ : Set (Fin N × Fin N → ℝ) :=
    {g₀ | (N : ℝ) ^ (-(10 : ℝ)) < (dysonChainMeasure N J).real
      {g | ¬ ∀ k ≤ J, ∀ a : Fin N,
        (κ' / 4) * (N : ℝ) ≤ (a.val + 1 : ℝ) → (a.val + 1 : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) →
        |dysonChain δ_macro (extendNoise g) (dG g₀) k a - semicircleClassicalLocation N a.rev| ≤
          (N : ℝ) ^ (-1 + (1 : ℝ) / 400)}}
  let BadG₆ : Set (Fin N × Fin N → ℝ) :=
    {g₀ | (N : ℝ) ^ (-(10 : ℝ)) < (dysonChainMeasure N J).real
      {g | ¬ ∀ k ≤ J, ∀ a : Fin N, |dysonChain δ_macro (extendNoise g) (dG g₀) k a| ≤ 4}}
  let GoodG : Set (Fin N × Fin N → ℝ) := (BadG₁ ∪ BadG₂ ∪ BadG₃ ∪ BadG₄ ∪ BadG₅ ∪ BadG₆)ᶜ
  have hGoodG_prob : (gaussianMatrixMeasure N).real GoodGᶜ ≤ 6 * (N : ℝ) ^ (-(10 : ℝ)) := by
    rw [show GoodGᶜ = BadG₁ ∪ BadG₂ ∪ BadG₃ ∪ BadG₄ ∪ BadG₅ ∪ BadG₆ from compl_compl _]
    have h1 : (gaussianMatrixMeasure N).real BadG₁ ≤ (N : ℝ) ^ (-(10 : ℝ)) := heG_N
    have h2 : (gaussianMatrixMeasure N).real BadG₂ ≤ (N : ℝ) ^ (-(10 : ℝ)) := hwG_N
    have h3 : (gaussianMatrixMeasure N).real BadG₃ ≤ (N : ℝ) ^ (-(10 : ℝ)) := hrG_N
    have h4 : (gaussianMatrixMeasure N).real BadG₄ ≤ (N : ℝ) ^ (-(10 : ℝ)) := hδG_prob
    have h5 : (gaussianMatrixMeasure N).real BadG₅ ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
      htr_rig_N J δ_macro hδm_pos hδm_half hJδm_le1
    have h6 : (gaussianMatrixMeasure N).real BadG₆ ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
      htr_edge_N J δ_macro hδm_pos hδm_half hJδm_le1
    have hu1 := measureReal_union_le (μ := gaussianMatrixMeasure N)
      (BadG₁ ∪ BadG₂ ∪ BadG₃ ∪ BadG₄ ∪ BadG₅) BadG₆
    have hu2 := measureReal_union_le (μ := gaussianMatrixMeasure N)
      (BadG₁ ∪ BadG₂ ∪ BadG₃ ∪ BadG₄) BadG₅
    have hu3 := measureReal_union_le (μ := gaussianMatrixMeasure N) (BadG₁ ∪ BadG₂ ∪ BadG₃) BadG₄
    have hu4 := measureReal_union_le (μ := gaussianMatrixMeasure N) (BadG₁ ∪ BadG₂) BadG₃
    have hu5 := measureReal_union_le (μ := gaussianMatrixMeasure N) BadG₁ BadG₂
    linarith only [h1, h2, h3, h4, h5, h6, hu1, hu2, hu3, hu4, hu5]
  -- Product coupling on `GoodW × GoodG`
  have hpair_good : ∀ p ∈ GoodW, ∀ g₁ ∈ GoodG,
      |Φ (dW p) - Φ (dG g₁)| ≤
        (C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) := by
    intro p hp g₁ hg₁
    have hp1 : p ∉ BadW₁ := fun h ↦ hp (Or.inl (Or.inl (Or.inl h)))
    have hp2 : p ∉ BadW₂ := fun h ↦ hp (Or.inl (Or.inl (Or.inr h)))
    have hp3 : p ∉ BadW₃ := fun h ↦ hp (Or.inl (Or.inr h))
    have hp4 : p ∉ BadW₄ := fun h ↦ hp (Or.inr h)
    have hg1 : g₁ ∉ BadG₁ := fun h ↦ hg₁ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    have hg2 : g₁ ∉ BadG₂ := fun h ↦ hg₁ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hg3 : g₁ ∉ BadG₃ := fun h ↦ hg₁ (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hg4 : g₁ ∉ BadG₄ := fun h ↦ hg₁ (Or.inl (Or.inl (Or.inr h)))
    have hg5 : g₁ ∉ BadG₅ := fun h ↦ hg₁ (Or.inl (Or.inr h))
    have hg6 : g₁ ∉ BadG₆ := fun h ↦ hg₁ (Or.inr h)
    have hdW_bd : ∀ a : Fin N, |dW p a| ≤ 3 := fun a ↦
      not_lt.mp fun hlt ↦ hp1 ⟨a.rev.cast (Fintype.card_fin N).symm, hlt⟩
    have hdG_bd : ∀ a : Fin N, |dG g₁ a| ≤ 3 := fun a ↦
      not_lt.mp fun hlt ↦ hg1 ⟨a.rev.cast (Fintype.card_fin N).symm, hlt⟩
    have hdW_gap : ∀ a b : Fin N, a < b → δ₀ ≤ dW p b - dW p a := fun a b hab ↦
      (min_le_left _ _).trans (not_not.mp hp4 a b hab)
    have hdG_gap : ∀ a b : Fin N, a < b → δ₀ ≤ dG g₁ b - dG g₁ a := fun a b hab ↦
      (min_le_right _ _).trans (not_not.mp hg4 a b hab)
    have hdW_w1 : (N : ℝ)⁻¹ * ∑ b : Fin N, |dW p b - semicircleClassicalLocation N b.rev| ≤
        (N : ℝ) ^ (-(1 : ℝ) / 12) := by
      have h' := not_not.mp hp2
      rwa [show -(1 / 12 : ℝ) = -(1 : ℝ) / 12 by ring] at h'
    have hdG_w1 : (N : ℝ)⁻¹ * ∑ b : Fin N, |dG g₁ b - semicircleClassicalLocation N b.rev| ≤
        (N : ℝ) ^ (-(1 : ℝ) / 12) := by
      have h' := not_not.mp hg2
      rwa [show -(1 / 12 : ℝ) = -(1 : ℝ) / 12 by ring] at h'
    exact dyson_pairwise_good_bound hN hJ1 hB1 hht0 hht_half hht_80 hε_rig0 hε_400 hε_osc
      hc_180 hc_osc2 (by linarith only [hc_250]) hCA hCosc hLO hU1 hU_rig him hO_meas hO_bd hO_lip
      (monotone_eigAsc _ _) (monotone_eigAsc _ _) hdW_bd hdG_bd hdW_gap hdG_gap
      (not_not.mp hp3) (not_not.mp hg3) hdW_w1 hdG_w1 hstepA hba_all hnc_all hosc_all
      (not_lt.mp hg5) (not_lt.mp hg6) hop
  have hΦ_diff := abs_integral_sub_le_of_good_sets.{u, 0} P_pre (gaussianMatrixMeasure N)
    (hΦ_meas.comp hdW_meas) (hΦ_meas.comp hdG_meas) hBO.le (by positivity)
    (fun p ↦ hΦ_bd (dW p)) (fun g₁ ↦ hΦ_bd (dG g₁)) hGoodW_prob hGoodG_prob hpair_good
  -- Combine Green function comparison with the OU-split comparison
  have hN250 : (N : ℝ) ^ (-(1 : ℝ) / 250) ≤ (N : ℝ) ^ (-c_final) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hc_250])
  have hN10 : (N : ℝ) ^ (-(10 : ℝ)) ≤ (N : ℝ) ^ (-c_final) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hc_250])
  have htri : |(∫ s, O (bulkGapTuple (H s) (hW.isHermitian s) i m) ∂P) -
      (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
          (isHermitian_gaussianEnsemble 2 N g) i m) ∂gaussianMatrixMeasure N)| ≤
      |(∫ s, O (bulkGapTuple (H s) (hW.isHermitian s) i m) ∂P) -
        (∫ ωg, O (bulkGapTuple (gaussianDivisibleMatrix H P t_gc ωg)
            (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t_gc ωg) i m)
          ∂(P.prod (gaussianMatrixMeasure N)))| +
      |(∫ ωg, O (bulkGapTuple (gaussianDivisibleMatrix H P t_gc ωg)
            (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t_gc ωg) i m)
          ∂(P.prod (gaussianMatrixMeasure N))) -
        (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
            (isHermitian_gaussianEnsemble 2 N g) i m) ∂gaussianMatrixMeasure N)| :=
    abs_sub_le _ _ _
  have hdiv_diff : |(∫ ωg, O (bulkGapTuple (gaussianDivisibleMatrix H P t_gc ωg)
        (isHermitian_gaussianDivisibleMatrix hW.isHermitian P t_gc ωg) i m)
      ∂(P.prod (gaussianMatrixMeasure N))) -
      (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
        (isHermitian_gaussianEnsemble 2 N g) i m) ∂gaussianMatrixMeasure N)| ≤
      (C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) +
        20 * B_O * (N : ℝ) ^ (-(10 : ℝ)) := by
    change |(∫ ωg, O (bulkGapTuple (matrixOUMix t_gc (H₀ ωg.1) ωg.2)
          (isHermitian_matrixOUMix t_gc (hW_base.isHermitian ωg.1) ωg.2) i m)
        ∂(P.prod (gaussianMatrixMeasure N))) - _| ≤ _
    rw [hW_id, hG_id]
    have hΦ_eq : |(∫ p, Φ (dW p) ∂P_pre) - (∫ g₁, Φ (dG g₁) ∂gaussianMatrixMeasure N)| ≤
        (C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) +
          20 * B_O * (N : ℝ) ^ (-(10 : ℝ)) := by
      have h1 : |(∫ p, Φ (dW p) ∂P_pre) - (∫ g₁, Φ (dG g₁) ∂gaussianMatrixMeasure N)| ≤
          (C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_final) +
            2 * B_O * (4 * (N : ℝ) ^ (-(10 : ℝ)) + 6 * (N : ℝ) ^ (-(10 : ℝ))) := hΦ_diff
      linarith only [h1]
    exact hΦ_eq
  have h20 : 20 * B_O * (N : ℝ) ^ (-(10 : ℝ)) ≤ 20 * B_O * (N : ℝ) ^ (-c_final) :=
    mul_le_mul_of_nonneg_left hN10 (by positivity)
  linarith only [htri, hgc_N, hdiv_diff, hN250, h20]

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {B : ℝ} (hB : 0 ≤ B)
    (f : α → ℝ) (hf_bd : ∀ x, |f x| ≤ B) : |∫ x, f x ∂ν| ≤ B := by
  by_cases hf : Integrable f ν
  · calc |∫ x, f x ∂ν| ≤ ∫ x, |f x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _x, B ∂ν := integral_mono hf.abs (integrable_const B) hf_bd
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hf, abs_zero]; exact hB

/-- **Bourgade--Erdős--Yau fixed-index bulk gap universality (`β = 2`, complex Hermitian)**
expressed in terms of `bulkGapTuple`. -/
theorem bourgade_erdos_yau_bulk_gap_universality_gue_aux.{u}
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ : ℕ → ℝ) (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    (κ' : ℝ) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m)
    (O : (Fin m → ℝ) → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          i.val + 1 + m ≤ N →
          |(∫ s, O (bulkGapTuple (H N s) ((hW N hN).isHermitian s) i m) ∂(P N)) -
           (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
               (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N))| ≤
            C * (N : ℝ) ^ (-c) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hO_meas : Measurable O := hO_smooth.continuous.measurable
  obtain ⟨CO, LO, hCO0, hLO0, hCO_bd, hLO_lip⟩ :=
    exists_bound_and_lipschitz_of_hasCompactSupport hO_smooth hO_supp
  let B_O : ℝ := max 1 CO
  let L_O : ℝ := max 1 LO
  have hBO_pos : 0 < B_O := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLO_pos : 0 < L_O := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O := fun w ↦ (hCO_bd w).trans (le_max_right _ _)
  have hO_lip : ∀ u v : Fin m → ℝ, |O u - O v| ≤ L_O * ∑ r : Fin m, |u r - v r| := fun u v ↦ by
    have hnorm : ‖u - v‖ ≤ ∑ r : Fin m, |u r - v r| := by
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      intro r
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun s : Fin m ↦ |u s - v s|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
    calc |O u - O v| ≤ LO * ‖u - v‖ := hLO_lip u v
      _ ≤ L_O * ‖u - v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ L_O * ∑ r : Fin m, |u r - v r| := mul_le_mul_of_nonneg_left hnorm hLO_pos.le
  obtain ⟨N_gc, hNgc1, hgc⟩ := PaperLib.ProbabilityTheory.gap_green_comparison_gaussianDivisible.{u}
    c₁ c₂ c₃ hc₁ hc₂ hc₃ μ hμ κ' hκ' m hm O hO_smooth hO_supp
    (1 / 20) (1 / 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c_osc, hcosc_pos, C_osc, hCosc_pos, c_exp, hcexp_pos, C_h, hCh_pos,
    Γ, hΓ8, N_osc, hNosc1, hosc_thm⟩ := prob_dysonProp_oscillation_decay_compl_le hκ'
  have hloc_A : ∃ N₁ : ℕ, ∃ C_b : ℝ, 1 ≤ N₁ ∧ 0 ≤ C_b ∧ ∀ (N : ℕ), N₁ ≤ N →
      ∀ (d : Fin N → ℝ), Monotone d → (∀ b : Fin N, |d b| ≤ 3) →
        (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
          (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |d b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) →
        ∀ (u : ℝ), 0 ≤ u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) →
          (gaussianMatrixMeasure N).real {g | ¬ (
            (∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
              (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
              |eigAsc (matrixOUMix u (diagReal d) g)
                  (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) a -
                semicircleClassicalLocation N a.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 45)) ∧
            (∀ z : ℂ, |z.re| ≤ -semicircleQuantile (5 * κ' / 16) →
              z.im = (N : ℝ) ^ (-(1 : ℝ) + 1 / 45) →
              ‖((N : ℂ)⁻¹) * ∑ a : Fin N,
                (matrixOUMix u (diagReal d) g - z • 1)⁻¹ a a‖ ≤ C_b))} ≤
            (N : ℝ) ^ (-(10 : ℝ)) := by
    obtain ⟨N₁, C_b, hN1, hCb, hrig⟩ :=
      deformed_gue_local_law_and_rigidity hκ' (D := 10) (by norm_num)
    refine ⟨N₁, C_b, hN1, by linarith only [hCb], fun N hN d hdm hdb hdr u hu0 hu1 ↦ ?_⟩
    have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (hN1.trans hN)
    refine (measureReal_mono fun g hg ↦ ?_).trans (hrig N hN d hdm hdb hdr u hu0 hu1)
    intro hgood; apply hg
    refine ⟨hgood.2.1, fun z hz_re hz_im ↦ hgood.2.2 z hz_re ?_ ?_⟩
    · rw [hz_im]; exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    · rw [hz_im]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1_real (by norm_num)
  obtain ⟨N_A, C_A, hNA1, hCA_pos, hstepA_thm⟩ :=
    PaperLib.Probability.RandomMatrixUniversality.outer_tail_comparison hκ' hm hLO_pos.le
      hO_meas hO_bd hO_lip (B_d := 3) (C_W := 2) (ε_rig := 1 / 200) (ε_u := 1 / 80)
      (ε_a := 1 / 45) (ε_ld := 1 / 400) (ε_w := 1 / 12) (D_tail := 10)
      (θ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hloc_A
  let c₁' : ℝ := min (c₁ / 2) 1
  let c₂' : ℝ := max (2 * c₂) 1
  let c₃' : ℝ := 2 * (c₃ + c₂ + 1)
  have hc₁' : 0 < c₁' := by dsimp only [c₁']; positivity
  have hc₂' : c₁' ≤ c₂' := le_trans (min_le_right _ _) (le_max_right _ _)
  have hc₃' : 0 ≤ c₃' := by dsimp only [c₃']; positivity
  let μ' : ℕ → ℝ := divisibleMomentBound μ
  let κ4 : ℝ := κ' / 4
  have hκ4 : κ4 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by dsimp only [κ4]; linarith [hκ'.1],
    by dsimp only [κ4]; linarith [hκ'.2]⟩
  let ε_rig : ℝ := min (1 / 400 : ℝ) (c_osc / 2)
  have hε_rig0 : 0 < ε_rig := lt_min (by norm_num) (by positivity)
  have hε_400 : ε_rig ≤ 1 / 400 := min_le_left _ _
  have hε_osc : ε_rig ≤ c_osc / 2 := min_le_right _ _
  let c_final : ℝ := min (1 / 250 : ℝ) (min (7 / 180 : ℝ) (c_osc / 2))
  have hc_final_pos : 0 < c_final := lt_min (by norm_num) (lt_min (by norm_num) (by positivity))
  have hc_250 : c_final ≤ 1 / 250 := min_le_left _ _
  have hc_180 : c_final ≤ 7 / 180 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_osc2 : c_final ≤ c_osc / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N_eW, hNeW1, heW⟩ :=
    prob_exists_eigenvalue_gt_three_le.{u} hc₁' hc₂' hc₃' μ' (D := 10) (by norm_num)
  obtain ⟨N_eG, hNeG1, heG⟩ := prob_exists_eigenvalue_gt_three_le_gue (D := 10) (by norm_num)
  obtain ⟨N_wW, hNwW1, hwW⟩ :=
    global_wasserstein1_uniform.{u} hc₁' hc₂' hc₃' μ' (D := 10) (by norm_num)
  obtain ⟨N_wG, hNwG1, hwG⟩ := global_wasserstein1_gue (D := 10) (by norm_num)
  obtain ⟨N_rW, hNrW1, hrW⟩ :=
    bulk_eigenvalue_rigidity_uniform.{u} hc₁' hc₂' hc₃' μ' hκ4 hε_rig0 (D := 10) (by norm_num)
  obtain ⟨N_rG, hNrG1, hrG⟩ :=
    bulk_eigenvalue_rigidity_gue hκ4 hε_rig0 (D := 10) (by norm_num)
  obtain ⟨N_tr, hNtr1, htr_rig⟩ :=
    prob_dysonChain_gue_fine_rigidity_conditioned hκ4 (ε := 1 / 400) (D := 10)
      (by norm_num) (by norm_num)
  obtain ⟨N_te, hNte1, htr_edge⟩ :=
    prob_dysonChain_gue_edge_bound_conditioned (D := 10) (by norm_num)
  obtain ⟨N_exp, hNexp1, hexp_tail⟩ := exp_tail_le_neg_ten hcexp_pos
  obtain ⟨N_t, hNt_1, hNt⟩ := exists_nat_rpow_ge_bu (C := (min (c₁ / 2) (1 / 2))⁻¹) (δ := 19 / 20)
    (by positivity) (by norm_num)
  obtain ⟨N_t1, hNt1_1, hNt1⟩ := exists_nat_rpow_ge_bu (C := 4) (δ := 79 / 80)
    (by norm_num) (by norm_num)
  obtain ⟨N_t2, hNt2_1, hNt2⟩ := exists_nat_rpow_ge_bu (C := 2) (δ := 3 / 80)
    (by norm_num) (by norm_num)
  obtain ⟨N_u1, hNu1_1, hNu1⟩ := exists_nat_rpow_ge_bu (C := 2) (δ := 3 / 4)
    (by norm_num) (by norm_num)
  obtain ⟨N_u2, hNu2_1, hNu2⟩ := exists_nat_rpow_ge_bu (C := 3) (δ := 1 / 400)
    (by norm_num) (by norm_num)
  obtain ⟨N_m, hNm_1, hNm⟩ := exists_nat_rpow_ge_bu (C := (m : ℝ)) (δ := 3 / 400)
    (Nat.cast_pos.mpr hm) (by norm_num)
  let N_L1 : ℕ := max (max N_gc N_osc) (max N_A N_exp)
  let N_L2 : ℕ := max (max N_eW N_eG) (max N_wW N_wG)
  let N_R1 : ℕ := max (max N_rW N_rG) (max N_tr N_te)
  let N_R2 : ℕ := max (max (max N_t N_t1) N_t2) (max (max N_u1 N_u2) N_m)
  let N_tot : ℕ := max (max N_L1 N_L2) (max N_R1 N_R2)
  let C_big : ℝ := max (1 + C_A + 2 * L_O * (m : ℝ) * C_osc + 32 * L_O * (m : ℝ) + 20 * B_O)
    (2 * B_O * (N_tot : ℝ) ^ c_final)
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c_final, hc_final_pos, C_big, hCbig_pos, ?_⟩
  intro Ω _ P _ H hW hC_ens hM N hN i hi_lo hi_hi him
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hN_small : N < N_tot
  · have h1 := abs_integral_le_of_bound (P N) hBO_pos.le
      (fun s ↦ O (bulkGapTuple (H N s) ((hW N hN).isHermitian s) i m)) (fun _ ↦ hO_bd _)
    have h2 := abs_integral_le_of_bound (gaussianMatrixMeasure N) hBO_pos.le
      (fun g ↦ O (bulkGapTuple (gaussianEnsemble 2 N g) (isHermitian_gaussianEnsemble 2 N g) i m))
      (fun _ ↦ hO_bd _)
    have hdiff : |(∫ s, O (bulkGapTuple (H N s) ((hW N hN).isHermitian s) i m) ∂(P N)) -
        (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
          (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N))| ≤ 2 * B_O := by
      have htri := abs_sub (∫ s, O (bulkGapTuple (H N s) ((hW N hN).isHermitian s) i m) ∂(P N))
        (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
          (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N))
      linarith only [htri, h1, h2]
    have hpow_le : (N : ℝ) ^ c_final ≤ (N_tot : ℝ) ^ c_final :=
      Real.rpow_le_rpow hN_pos.le (Nat.cast_le.mpr (Nat.le_of_lt hN_small)) hc_final_pos.le
    have h1_le : 1 ≤ (N_tot : ℝ) ^ c_final * (N : ℝ) ^ (-c_final) := by
      calc (1 : ℝ) = (N : ℝ) ^ c_final * (N : ℝ) ^ (-c_final) := by
            rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (N_tot : ℝ) ^ c_final * (N : ℝ) ^ (-c_final) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hN_pos.le _)
    calc |(∫ s, O (bulkGapTuple (H N s) ((hW N hN).isHermitian s) i m) ∂(P N)) -
            (∫ g, O (bulkGapTuple (gaussianEnsemble 2 N g)
              (isHermitian_gaussianEnsemble 2 N g) i m) ∂(gaussianMatrixMeasure N))|
        ≤ 2 * B_O := hdiff
      _ ≤ (2 * B_O) * ((N_tot : ℝ) ^ c_final * (N : ℝ) ^ (-c_final)) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (2 * B_O * (N_tot : ℝ) ^ c_final) * (N : ℝ) ^ (-c_final) := by ring
      _ ≤ C_big * (N : ℝ) ^ (-c_final) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
  · have hN_ge : N_tot ≤ N := Nat.le_of_not_lt hN_small
    have hL1 : N_L1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge
    have hL2 : N_L2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge
    have hR1 : N_R1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
    have hR2 : N_R2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
    have hN_gc : N_gc ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hL1
    have hN_osc : N_osc ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hL1
    have hN_A : N_A ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hL1
    have hN_exp : N_exp ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hL1
    have hN_eW : N_eW ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hL2
    have hN_eG : N_eG ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hL2
    have hN_wW : N_wW ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2
    have hN_wG : N_wG ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hL2
    have hN_rW : N_rW ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hR1
    have hN_rG : N_rG ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hR1
    have hN_tr : N_tr ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hR1
    have hN_te : N_te ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hR1
    have hN_t : N_t ≤ N :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hR2
    have hN_t1 : N_t1 ≤ N :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hR2
    have hN_t2 : N_t2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hR2
    have hN_u1 : N_u1 ≤ N :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hR2
    have hN_u2 : N_u2 ≤ N :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hR2
    have hN_m : N_m ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hR2
    let t_gc : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 20)
    have ht_gc0 : 0 ≤ t_gc := Real.rpow_nonneg hN_pos.le _
    have ht_gc1 : t_gc ≤ min (c₁ / 2) (1 / 2) := by
      have h1 := hNt N hN_t
      have hmin_pos : 0 < min (c₁ / 2) (1 / 2) := by positivity
      rw [show t_gc = ((N : ℝ) ^ (19 / 20 : ℝ))⁻¹ by
        dsimp only [t_gc]; rw [← Real.rpow_neg hN_pos.le]; congr 1; norm_num]
      exact (inv_anti₀ (by positivity) h1).trans_eq (inv_inv _)
    obtain ⟨_, hht0, hht_80, hosc_J⟩ := hosc_thm N hN_osc
    have hMom_N := fun p hp ↦ ((hasUniformMoments_def _ _ _).mp hM p hp).2 N hN
    have hgc_N := (hgc N hN_gc ht_gc0 ht_gc1 le_rfl (P N) (H N) (hW N hN) (hC_ens N hN)
      hMom_N i hi_lo hi_hi him).trans_eq
      (show (N : ℝ) ^ (-(1 / 250 : ℝ)) = (N : ℝ) ^ (-(1 : ℝ) / 250) by rw [neg_div])
    have hstepA : ∀ (d₀ d₁ : Fin N → ℝ),
        Monotone d₀ → Monotone d₁ → (∀ b, |d₀ b| ≤ 3) → (∀ b, |d₁ b| ≤ 3) →
        (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
          (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |d₀ b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) →
        (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
          (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) → d₀ b = d₁ b) →
        (N : ℝ)⁻¹ * ∑ b : Fin N, |d₀ b - d₁ b| ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 12) →
        ∀ u : ℝ, 0 < u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) →
          |(∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₁) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal d₁) g) i m)
              ∂gaussianMatrixMeasure N) -
           (∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₀) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal d₀) g) i m)
              ∂gaussianMatrixMeasure N)| ≤ C_A * (N : ℝ) ^ (-(7 : ℝ) / 180) :=
      fun d₀ d₁ hm0 hm1 hb0 hb1 hr0 heq hw1 u hu0 hu1 ↦ by
        have hres := hstepA_thm N hN_A d₀ d₁ hm0 hm1 hb0 hb1 hr0 heq
          (by simpa only [neg_div] using hw1) u hu0 hu1 i hi_lo hi_hi him
        have hexp : -min ((1 : ℝ) / 12 - 2 * (1 / 45)) ((10 : ℝ) - 1) = -(7 : ℝ) / 180 := by
          norm_num
        rwa [hexp] at hres
    have hmain := dyson_large_N_comparison.{u} (P N) hN (hW N hN) hMom_N hCA_pos hCosc_pos
      hCh_pos hε_rig0 hε_400 hε_osc hc_250 hc_180 hc_osc2 hBO_pos hLO_pos.le hi_lo hi_hi him
      hO_meas hO_bd hO_lip ht_gc0 ht_gc1 hgc_N hht0 hht_80 hosc_J hstepA
      (hexp_tail N hN_exp) (hNt1 N hN_t1) (hNt2 N hN_t2) (hNu1 N hN_u1)
      (hNu2 N hN_u2) (hNm N hN_m) (heW N hN_eW) (hwW N hN_wW)
      (hrW N hN_rW) (heG N hN_eG) (hwG N hN hN_wG) (hrG N hN_rG)
      (htr_rig N hN_tr) (htr_edge N hN_te)
    exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hN_pos.le _))

end DysonBulkUniversality

end ProbabilityTheory
